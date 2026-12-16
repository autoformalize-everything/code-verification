/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process
public import ProofLib.Core.Dfrac
public import ProofLib.BV.Regs
public import ProofLib.Core.SyscallDefs
public import ProofLib.Core.SyscallFsDefs
public import ProofLib.Core.GroundDefs
import ProofLib.Logic.CoreGeneric
import ProofLib.Core.Model
import ProofLib.Core.ModelProg
import ProofLib.Core.ModelEffects
import ProofLib.Core.GroundBridge
import ProofLib.Core.ModelVmRemap
import ProofLib.Core.ModelVmBrkMadvise
import ProofLib.Core.ModelAtomics
import ProofLib.Core.ModelOracleSyscalls
import ProofLib.Core.ModelFileSyscalls
import ProofLib.Core.ModelDirOpenSyscalls
import ProofLib.Core.ModelInteractiveSyscalls
import ProofLib.Core.ModelInteractiveDiverge

/-!
# Sealed Separation Logic & Operational Hoare Core (`ProofLib.Logic.Core`)

- **Layer / Role**: Sealed public logic boundary (`ProofLib:Proof`).
- **Purpose**: Wraps the ISA-neutral separation logic (`ProofLib.Logic.CoreGeneric`) and AArch64
  operational model (`ProofLib.Core.Model`, both imported privately) behind an opaque proposition
  type `SepProp` (`private mk ::`), exposing algebraic propositional equalities, persistent
  assertions, basic updates (`|==>`), dynamic ghost state, machine resource assertions,
  continuation-passing operational judgments (`Reaches`, `ReachesEff`), and AArch64 instruction
  and syscall step rules with zero public `Iris` exposure.
-/

public section

local stepindex Nat

namespace AtomSep

open Arm64 Arm64.Process

/-! ## Internal `Qp` / `Dfrac` → Iris Conversions -/

private abbrev Qp.toIris := CoreGeneric.qpToIris
private abbrev Dfrac.toIris := CoreGeneric.dfracToIris

@[simp] private theorem Dfrac.toIris_full : Dfrac.full.toIris = .own 1 :=
  CoreGeneric.dfracToIris_full

@[simp] private theorem Dfrac.toIris_discarded : Dfrac.discarded.toIris = .discard :=
  CoreGeneric.dfracToIris_discarded

/-! ## Sealed `SepProp` & Separation-Logic Connectives -/

/-- Sealed separation-logic assertion over the ARM64 Linux user-space machine and ghost state. -/
structure SepProp where
  private mk ::
  private raw : CoreGeneric.SepPropCore arm64LinuxCpuView RegWidth

private def SepProp.toU (P : SepProp) : Iris.UPred WorldUR := P.raw.toU
private def SepProp.ofU (u : Iris.UPred WorldUR) : SepProp := ⟨CoreGeneric.SepPropCore.ofU u⟩

@[simp] private theorem SepProp.toU_ofU (u : Iris.UPred WorldUR) :
    (SepProp.ofU u).toU = u := CoreGeneric.SepPropCore.toU_ofU u

@[simp] private theorem SepProp.ofU_toU (P : SepProp) :
    SepProp.ofU P.toU = P := by
  cases P; exact congrArg SepProp.mk (CoreGeneric.SepPropCore.ofU_toU _)

private theorem SepProp.ext {P Q : SepProp} (h : P.raw = Q.raw) : P = Q := by
  cases P; cases Q; exact congrArg SepProp.mk h

/-- Empty separation-logic assertion. -/
def emp : SepProp := ⟨CoreGeneric.emp⟩
instance : Inhabited SepProp := ⟨emp⟩
/-- Pure Lean proposition lifted into `SepProp` (affine). -/
def pure (φ : Prop) : SepProp := ⟨CoreGeneric.pure φ⟩
/-- Separating conjunction (`P ∗ Q`). -/
def sepConj (P Q : SepProp) : SepProp := ⟨CoreGeneric.sepConj P.raw Q.raw⟩
/-- Separating implication / magic wand (`P -∗ Q`). -/
def sepImp (P Q : SepProp) : SepProp := ⟨CoreGeneric.sepImp P.raw Q.raw⟩
/-- Logical conjunction in `SepProp` (`P ∧ₛ Q`). -/
def sepAnd (P Q : SepProp) : SepProp := ⟨CoreGeneric.sepAnd P.raw Q.raw⟩
/-- Logical disjunction in `SepProp` (`P ∨ₛ Q`). -/
def sepOr (P Q : SepProp) : SepProp := ⟨CoreGeneric.sepOr P.raw Q.raw⟩
/-- Existential quantification in `SepProp` (`∃ₛ x, Φ x`). -/
def sepExists.{u} {α : Sort u} (Φ : α → SepProp) : SepProp :=
  ⟨CoreGeneric.sepExists (fun x => (Φ x).raw)⟩
/-- Universal quantification in `SepProp` (`∀ₛ x, Φ x`). -/
def sepForall.{u} {α : Sort u} (Φ : α → SepProp) : SepProp :=
  ⟨CoreGeneric.sepForall (fun x => (Φ x).raw)⟩
/-- Persistence modality (`□ P`). -/
def pers (P : SepProp) : SepProp := ⟨CoreGeneric.pers P.raw⟩
/-- Frame-preserving basic update modality (`|==> P`). -/
def bupd (P : SepProp) : SepProp := ⟨CoreGeneric.bupd P.raw⟩
/-- Separation-logic entailment (`P ⊢ Q`). -/
def Entails (P Q : SepProp) : Prop := CoreGeneric.Entails P.raw Q.raw

@[simp] private theorem emp_toU : emp.toU = Iris.BI.BIBase.emp := CoreGeneric.emp_toU
@[simp] private theorem pure_toU (φ : Prop) : (pure φ).toU = Iris.BI.BIBase.pure φ := CoreGeneric.pure_toU φ
@[simp] private theorem sepConj_toU (P Q : SepProp) :
    (sepConj P Q).toU = Iris.BI.BIBase.sep P.toU Q.toU := CoreGeneric.sepConj_toU P.raw Q.raw
@[simp] private theorem sepImp_toU (P Q : SepProp) :
    (sepImp P Q).toU = Iris.BI.BIBase.wand P.toU Q.toU := CoreGeneric.sepImp_toU P.raw Q.raw
@[simp] private theorem sepAnd_toU (P Q : SepProp) :
    (sepAnd P Q).toU = Iris.BI.BIBase.and P.toU Q.toU := CoreGeneric.sepAnd_toU P.raw Q.raw
@[simp] private theorem sepOr_toU (P Q : SepProp) :
    (sepOr P Q).toU = Iris.BI.BIBase.or P.toU Q.toU := CoreGeneric.sepOr_toU P.raw Q.raw
@[simp] private theorem sepExists_toU.{u} {α : Sort u} (Φ : α → SepProp) :
    (sepExists Φ).toU = Iris.BI.BIBase.exists (fun x => (Φ x).toU) :=
  CoreGeneric.sepExists_toU (fun x => (Φ x).raw)
@[simp] private theorem sepForall_toU.{u} {α : Sort u} (Φ : α → SepProp) :
    (sepForall Φ).toU = Iris.BI.BIBase.forall (fun x => (Φ x).toU) :=
  CoreGeneric.sepForall_toU (fun x => (Φ x).raw)
@[simp] private theorem pers_toU (P : SepProp) :
    (pers P).toU = Iris.BI.BIBase.persistently P.toU := CoreGeneric.pers_toU P.raw
@[simp] private theorem bupd_toU (P : SepProp) :
    (bupd P).toU = Iris.BUpd.bupd P.toU := CoreGeneric.bupd_toU P.raw
@[simp] private theorem Entails_unseal (P Q : SepProp) :
    Entails P Q = Iris.BI.BIBase.Entails P.toU Q.toU := CoreGeneric.Entails_eq_raw P.raw Q.raw

infixr:60 " ∗ " => sepConj
infixr:55 " -∗ " => sepImp
infixr:62 " ∧ₛ " => sepAnd
infixr:58 " ∨ₛ " => sepOr
notation "⌜" φ "⌝" => pure φ
notation:max "□ " P:75 => pers P
prefix:70 "|==> " => bupd
infix:50 " ⊢ " => Entails

macro "∃ₛ " xs:Lean.explicitBinders ", " b:term : term => do
  return ⟨← Lean.expandExplicitBinders ``sepExists xs b⟩

macro "∀ₛ " xs:Lean.explicitBinders ", " b:term : term => do
  return ⟨← Lean.expandExplicitBinders ``sepForall xs b⟩

/-! ## Entailment Preorder, Antisymmetry, & Propositional Equality Laws -/

namespace Entails
theorem refl (P : SepProp) : P ⊢ P := CoreGeneric.Entails.refl P.raw
theorem rfl {P : SepProp} : P ⊢ P := CoreGeneric.Entails.rfl
theorem trans {P Q R : SepProp} (hpq : P ⊢ Q) (hqr : Q ⊢ R) : P ⊢ R :=
  CoreGeneric.Entails.trans hpq hqr
theorem antisymm {P Q : SepProp} (hpq : P ⊢ Q) (hqp : Q ⊢ P) : P = Q :=
  SepProp.ext (CoreGeneric.Entails.antisymm hpq hqp)
theorem of_eq {P Q : SepProp} (h : P = Q) : P ⊢ Q := by subst h; exact rfl
end Entails

theorem sepConj_assoc (P Q R : SepProp) : ((P ∗ Q) ∗ R) = (P ∗ (Q ∗ R)) :=
  SepProp.ext (CoreGeneric.sepConj_assoc P.raw Q.raw R.raw)
theorem sepConj_comm (P Q : SepProp) : (P ∗ Q) = (Q ∗ P) :=
  SepProp.ext (CoreGeneric.sepConj_comm P.raw Q.raw)
theorem sepConj_left_comm (P Q R : SepProp) : (P ∗ (Q ∗ R)) = (Q ∗ (P ∗ R)) :=
  SepProp.ext (CoreGeneric.sepConj_left_comm P.raw Q.raw R.raw)
theorem sepConj_right_comm (P Q R : SepProp) : ((P ∗ Q) ∗ R) = ((P ∗ R) ∗ Q) :=
  SepProp.ext (CoreGeneric.sepConj_right_comm P.raw Q.raw R.raw)
@[simp] theorem emp_sepConj (P : SepProp) : (emp ∗ P) = P :=
  SepProp.ext (CoreGeneric.emp_sepConj P.raw)
@[simp] theorem sepConj_emp (P : SepProp) : (P ∗ emp) = P :=
  SepProp.ext (CoreGeneric.sepConj_emp P.raw)

instance : Std.Associative sepConj := ⟨sepConj_assoc⟩
instance : Std.Commutative sepConj := ⟨sepConj_comm⟩

@[simp] theorem pure_true : (⌜True⌝ : SepProp) = emp := SepProp.ext CoreGeneric.pure_true
theorem affine_elim (P : SepProp) : P ⊢ emp := CoreGeneric.affine_elim P.raw
theorem sepConj_elim_left (P Q : SepProp) : (P ∗ Q) ⊢ P := CoreGeneric.sepConj_elim_left P.raw Q.raw
theorem sepConj_elim_right (P Q : SepProp) : (P ∗ Q) ⊢ Q := CoreGeneric.sepConj_elim_right P.raw Q.raw
theorem sepConj_mono {P1 P2 Q1 Q2 : SepProp} (hp : P1 ⊢ P2) (hq : Q1 ⊢ Q2) :
    (P1 ∗ Q1) ⊢ (P2 ∗ Q2) := CoreGeneric.sepConj_mono hp hq
theorem sepConj_mono_left {P1 P2 : SepProp} (Q : SepProp) (hp : P1 ⊢ P2) :
    (P1 ∗ Q) ⊢ (P2 ∗ Q) := CoreGeneric.sepConj_mono_left Q.raw hp
theorem sepConj_mono_right (P : SepProp) {Q1 Q2 : SepProp} (hq : Q1 ⊢ Q2) :
    (P ∗ Q1) ⊢ (P ∗ Q2) := CoreGeneric.sepConj_mono_right P.raw hq
theorem pure_intro {P : SepProp} {φ : Prop} (hφ : φ) : P ⊢ ⌜φ⌝ := CoreGeneric.pure_intro hφ
theorem pure_elim {φ : Prop} {P : SepProp} (h : φ → (emp ⊢ P)) : (⌜φ⌝ : SepProp) ⊢ P :=
  CoreGeneric.pure_elim h
theorem false_elim (P : SepProp) : (⌜False⌝ : SepProp) ⊢ P := CoreGeneric.false_elim P.raw
theorem pure_sepConj_intro_left {φ : Prop} {P Q : SepProp} (hφ : φ) (h : P ⊢ Q) :
    P ⊢ (⌜φ⌝ ∗ Q) := CoreGeneric.pure_sepConj_intro_left hφ h
theorem pure_sepConj_elim_left {φ : Prop} {P Q : SepProp} (h : φ → (P ⊢ Q)) :
    (⌜φ⌝ ∗ P) ⊢ Q := CoreGeneric.pure_sepConj_elim_left h
theorem pure_sepConj_left_iff {φ : Prop} {P Q : SepProp} :
    ((⌜φ⌝ ∗ P) ⊢ Q) ↔ (φ → (P ⊢ Q)) := CoreGeneric.pure_sepConj_left_iff
theorem pure_sepConj_pure (φ ψ : Prop) : ((⌜φ⌝ : SepProp) ∗ ⌜ψ⌝) = ⌜φ ∧ ψ⌝ :=
  SepProp.ext (CoreGeneric.pure_sepConj_pure φ ψ)
@[simp] theorem pure_false_sepConj (P : SepProp) : ((⌜False⌝ : SepProp) ∗ P) = ⌜False⌝ :=
  SepProp.ext (CoreGeneric.pure_false_sepConj P.raw)
@[simp] theorem sepConj_pure_false (P : SepProp) : (P ∗ (⌜False⌝ : SepProp)) = ⌜False⌝ :=
  SepProp.ext (CoreGeneric.sepConj_pure_false P.raw)
@[simp] theorem pers_idem (P : SepProp) : (□ □ P) = (□ P) := SepProp.ext (CoreGeneric.pers_idem P.raw)
@[simp] theorem pers_emp : (□ emp) = emp := SepProp.ext CoreGeneric.pers_emp
@[simp] theorem pers_pure (φ : Prop) : (□ (⌜φ⌝ : SepProp)) = ⌜φ⌝ :=
  SepProp.ext (CoreGeneric.pers_pure φ)
theorem pers_sepConj (P Q : SepProp) : (□ (P ∗ Q)) = ((□ P) ∗ (□ Q)) :=
  SepProp.ext (CoreGeneric.pers_sepConj P.raw Q.raw)
theorem sepExists_sepConj_left {α : Sort _} (Φ : α → SepProp) (Q : SepProp) :
    ((∃ₛ x, Φ x) ∗ Q) = (∃ₛ x, Φ x ∗ Q) :=
  SepProp.ext (CoreGeneric.sepExists_sepConj_left (fun x => (Φ x).raw) Q.raw)
theorem sepExists_sepConj_right {α : Sort _} (P : SepProp) (Φ : α → SepProp) :
    (P ∗ (∃ₛ x, Φ x)) = (∃ₛ x, P ∗ Φ x) :=
  SepProp.ext (CoreGeneric.sepExists_sepConj_right P.raw (fun x => (Φ x).raw))
theorem sepOr_sepConj_left (P Q R : SepProp) : ((P ∨ₛ Q) ∗ R) = ((P ∗ R) ∨ₛ (Q ∗ R)) :=
  SepProp.ext (CoreGeneric.sepOr_sepConj_left P.raw Q.raw R.raw)
theorem sepOr_sepConj_right (P Q R : SepProp) : (P ∗ (Q ∨ₛ R)) = ((P ∗ Q) ∨ₛ (P ∗ R)) :=
  SepProp.ext (CoreGeneric.sepOr_sepConj_right P.raw Q.raw R.raw)
theorem assert_pure_left {φ : Prop} {P : SepProp} (h : P ⊢ ⌜φ⌝) : P ⊢ (⌜φ⌝ ∗ P) :=
  CoreGeneric.assert_pure_left h
/-- Introduction rule (currying) for magic wand (`-∗` / `sepImp`): derive `P ⊢ (Q -∗ R)` from `(P ∗ Q) ⊢ R`. -/
theorem sepImp_intro {P Q R : SepProp} (h : (P ∗ Q) ⊢ R) : P ⊢ (Q -∗ R) := CoreGeneric.sepImp_intro h
/-- Elimination rule (uncurrying) for magic wand (`-∗` / `sepImp`): derive `(P ∗ Q) ⊢ R` from `P ⊢ (Q -∗ R)`. -/
theorem sepImp_elim {P Q R : SepProp} (h : P ⊢ (Q -∗ R)) : (P ∗ Q) ⊢ R := CoreGeneric.sepImp_elim h
/-- Modus ponens for magic wand (`-∗` / `sepImp`) with the wand on the left: `((P -∗ Q) ∗ P) ⊢ Q`. -/
theorem sepImp_mp (P Q : SepProp) : ((P -∗ Q) ∗ P) ⊢ Q := CoreGeneric.sepImp_mp P.raw Q.raw
/-- Modus ponens for magic wand (`-∗` / `sepImp`) with the wand on the right: `(P ∗ (P -∗ Q)) ⊢ Q`. -/
theorem sepImp_mp_symm (P Q : SepProp) : (P ∗ (P -∗ Q)) ⊢ Q := CoreGeneric.sepImp_mp_symm P.raw Q.raw
/-- Variance / monotonicity of magic wand (`-∗` / `sepImp`): contravariant on the left, covariant on the right. -/
theorem sepImp_mono {P1 P2 Q1 Q2 : SepProp} (hp : P2 ⊢ P1) (hq : Q1 ⊢ Q2) :
    (P1 -∗ Q1) ⊢ (P2 -∗ Q2) := CoreGeneric.sepImp_mono hp hq
theorem sepExists_intro {α : Sort _} (Φ : α → SepProp) (x : α) : Φ x ⊢ (∃ₛ y, Φ y) :=
  CoreGeneric.sepExists_intro (fun y => (Φ y).raw) x
theorem sepExists_elim {α : Sort _} {Φ : α → SepProp} {Q : SepProp}
    (h : ∀ x, Φ x ⊢ Q) : (∃ₛ x, Φ x) ⊢ Q := CoreGeneric.sepExists_elim h
theorem sepForall_intro {α : Sort _} {P : SepProp} {Φ : α → SepProp}
    (h : ∀ x, P ⊢ Φ x) : P ⊢ (∀ₛ x, Φ x) := CoreGeneric.sepForall_intro h
theorem sepForall_elim {α : Sort _} (Φ : α → SepProp) (x : α) : (∀ₛ y, Φ y) ⊢ Φ x :=
  CoreGeneric.sepForall_elim (fun y => (Φ y).raw) x
theorem sepAnd_intro {P Q R : SepProp} (hq : P ⊢ Q) (hr : P ⊢ R) : P ⊢ (Q ∧ₛ R) :=
  CoreGeneric.sepAnd_intro hq hr
theorem sepAnd_elim_left (P Q : SepProp) : (P ∧ₛ Q) ⊢ P := CoreGeneric.sepAnd_elim_left P.raw Q.raw
theorem sepAnd_elim_right (P Q : SepProp) : (P ∧ₛ Q) ⊢ Q := CoreGeneric.sepAnd_elim_right P.raw Q.raw
theorem sepOr_intro_left (P Q : SepProp) : P ⊢ (P ∨ₛ Q) := CoreGeneric.sepOr_intro_left P.raw Q.raw
theorem sepOr_intro_right (P Q : SepProp) : Q ⊢ (P ∨ₛ Q) := CoreGeneric.sepOr_intro_right P.raw Q.raw
theorem sepOr_elim {P Q R : SepProp} (hp : P ⊢ R) (hq : Q ⊢ R) : (P ∨ₛ Q) ⊢ R :=
  CoreGeneric.sepOr_elim hp hq
theorem pers_elim (P : SepProp) : (□ P) ⊢ P := CoreGeneric.pers_elim P.raw
theorem pers_mono {P Q : SepProp} (h : P ⊢ Q) : (□ P) ⊢ (□ Q) := CoreGeneric.pers_mono h
theorem pers_dup_box (P : SepProp) : (□ P) = ((□ P) ∗ (□ P)) :=
  SepProp.ext (CoreGeneric.pers_dup_box P.raw)

/-! ## Public Persistence Typeclass (`SepPersistent`) -/

/-- Assertion `P` is persistent (`P ⊢ □ P`), and therefore freely duplicable (`P = P ∗ P`) in the
    affine separation logic. -/
class SepPersistent (P : SepProp) : Prop where
  persistent : P ⊢ □ P

private theorem SepPersistent.ofCore {P : SepProp} (h : CoreGeneric.SepPersistent P.raw) :
    SepPersistent P := ⟨h.persistent⟩

instance sepPersistent_emp : SepPersistent emp := SepPersistent.ofCore CoreGeneric.sepPersistent_emp
instance sepPersistent_pure (φ : Prop) : SepPersistent ⌜φ⌝ :=
  SepPersistent.ofCore (CoreGeneric.sepPersistent_pure φ)
instance sepPersistent_pers (P : SepProp) : SepPersistent (□ P) :=
  SepPersistent.ofCore (CoreGeneric.sepPersistent_pers P.raw)
instance sepPersistent_sepConj (P Q : SepProp) [hp : SepPersistent P] [hq : SepPersistent Q] :
    SepPersistent (P ∗ Q) :=
  letI : CoreGeneric.SepPersistent P.raw := ⟨hp.persistent⟩
  letI : CoreGeneric.SepPersistent Q.raw := ⟨hq.persistent⟩
  SepPersistent.ofCore (CoreGeneric.sepPersistent_sepConj P.raw Q.raw)
instance sepPersistent_sepAnd (P Q : SepProp) [hp : SepPersistent P] [hq : SepPersistent Q] :
    SepPersistent (P ∧ₛ Q) :=
  letI : CoreGeneric.SepPersistent P.raw := ⟨hp.persistent⟩
  letI : CoreGeneric.SepPersistent Q.raw := ⟨hq.persistent⟩
  SepPersistent.ofCore (CoreGeneric.sepPersistent_sepAnd P.raw Q.raw)
instance sepPersistent_sepOr (P Q : SepProp) [hp : SepPersistent P] [hq : SepPersistent Q] :
    SepPersistent (P ∨ₛ Q) :=
  letI : CoreGeneric.SepPersistent P.raw := ⟨hp.persistent⟩
  letI : CoreGeneric.SepPersistent Q.raw := ⟨hq.persistent⟩
  SepPersistent.ofCore (CoreGeneric.sepPersistent_sepOr P.raw Q.raw)
instance sepPersistent_sepExists {α : Sort _} (Φ : α → SepProp) [h : ∀ x, SepPersistent (Φ x)] :
    SepPersistent (∃ₛ x, Φ x) :=
  letI : ∀ x, CoreGeneric.SepPersistent (Φ x).raw := fun x => ⟨(h x).persistent⟩
  SepPersistent.ofCore (CoreGeneric.sepPersistent_sepExists (fun x => (Φ x).raw))
instance sepPersistent_sepForall {α : Sort _} (Φ : α → SepProp) [h : ∀ x, SepPersistent (Φ x)] :
    SepPersistent (∀ₛ x, Φ x) :=
  letI : ∀ x, CoreGeneric.SepPersistent (Φ x).raw := fun x => ⟨(h x).persistent⟩
  SepPersistent.ofCore (CoreGeneric.sepPersistent_sepForall (fun x => (Φ x).raw))

@[simp] theorem pers_eq_self (P : SepProp) [hp : SepPersistent P] : (□ P) = P :=
  letI : CoreGeneric.SepPersistent P.raw := ⟨hp.persistent⟩
  SepProp.ext (CoreGeneric.pers_eq_self P.raw)

/-- Any persistent assertion is propositionally equal to its separating-conjunction square. -/
theorem pers_dup (P : SepProp) [hp : SepPersistent P] : P = (P ∗ P) :=
  letI : CoreGeneric.SepPersistent P.raw := ⟨hp.persistent⟩
  SepProp.ext (CoreGeneric.pers_dup P.raw)

theorem pers_and_eq_sepConj (P Q : SepProp) [hp : SepPersistent P] : (P ∧ₛ Q) = (P ∗ Q) :=
  letI : CoreGeneric.SepPersistent P.raw := ⟨hp.persistent⟩
  SepProp.ext (CoreGeneric.pers_and_eq_sepConj P.raw Q.raw)

/-! ## Frame-Preserving Basic Update (`bupd`, `|==>`) Laws -/

/-- Monadic return / introduction for basic update / view shift (`|==>` / `bupd`): `P ⊢ |==> P`. -/
theorem bupd_intro (P : SepProp) : P ⊢ |==> P := CoreGeneric.bupd_intro P.raw
/-- Monotonicity of basic update / view shift (`|==>` / `bupd`) under entailment. -/
theorem bupd_mono {P Q : SepProp} (h : P ⊢ Q) : (|==> P) ⊢ (|==> Q) := CoreGeneric.bupd_mono h
/-- Idempotence / flattening of nested basic updates / view shifts (`|==> |==> P = |==> P`). -/
@[simp] theorem bupd_trans (P : SepProp) : (|==> |==> P) = (|==> P) :=
  SepProp.ext (CoreGeneric.bupd_trans P.raw)
/-- Frame a right-hand resource `R` into a basic update / view shift (`|==>` / `bupd`). -/
theorem bupd_frame_r (P R : SepProp) : ((|==> P) ∗ R) ⊢ |==> (P ∗ R) :=
  CoreGeneric.bupd_frame_r P.raw R.raw
/-- Frame a left-hand resource `P` into a basic update / view shift (`|==>` / `bupd`). -/
theorem bupd_frame_l (P Q : SepProp) : (P ∗ (|==> Q)) ⊢ |==> (P ∗ Q) :=
  CoreGeneric.bupd_frame_l P.raw Q.raw
/-- Combine two separating basic updates / view shifts (`|==>` / `bupd`) into one. -/
theorem bupd_sepConj (P Q : SepProp) : ((|==> P) ∗ (|==> Q)) ⊢ |==> (P ∗ Q) :=
  CoreGeneric.bupd_sepConj P.raw Q.raw
/-- Pull a basic update / view shift (`|==>` / `bupd`) out of an existential quantifier (`∃ₛ`). -/
theorem bupd_sepExists {α : Sort _} (Φ : α → SepProp) : (∃ₛ x, |==> Φ x) ⊢ |==> (∃ₛ x, Φ x) :=
  CoreGeneric.bupd_sepExists (fun x => (Φ x).raw)
/-- Eliminate a basic update / view shift (`|==>` / `bupd`) around a pure proposition (`⌜φ⌝`). -/
theorem bupd_pure_elim_sep {φ : Prop} : (|==> (⌜φ⌝ : SepProp)) ⊢ ⌜φ⌝ :=
  CoreGeneric.bupd_pure_elim_sep
/-- A basic update / view shift (`|==>` / `bupd`) over a pure proposition (`⌜φ⌝`) simplifies to `⌜φ⌝`. -/
@[simp] theorem bupd_pure (φ : Prop) : (|==> (⌜φ⌝ : SepProp)) = ⌜φ⌝ :=
  SepProp.ext (CoreGeneric.bupd_pure φ)
/-- Strip a basic update / view shift (`|==>` / `bupd`) from a leading pure conjunct (`⌜φ⌝`). -/
theorem bupd_pure_left {φ : Prop} {P : SepProp} : ((|==> (⌜φ⌝ : SepProp)) ∗ P) ⊢ (⌜φ⌝ ∗ P) :=
  CoreGeneric.bupd_pure_left

/-! ## Dynamic Ghost Heap Assertions & Updates (`GName := Nat`) -/

private def ownGhostSep (s : GhostSchemaRaw) (γ : GName) (x : GhostSlotCMRA s) : SepProp :=
  ⟨CoreGeneric.ownGhostSep s γ x⟩

@[simp] private theorem ownGhostSep_toU (s : GhostSchemaRaw) (γ : GName) (x : GhostSlotCMRA s) :
    (ownGhostSep s γ x).toU = ownGhostSlot s γ x := CoreGeneric.ownGhostSep_toU s γ x

/-- Exclusive `Nat` ghost token. -/
def ghostExclNat (γ : GName) (v : Nat) : SepProp := ⟨CoreGeneric.ghostExclNat γ v⟩
/-- Exclusive byte-list ghost token. -/
def ghostExclBytes (γ : GName) (bs : List (BitVec 8)) : SepProp := ⟨CoreGeneric.ghostExclBytes γ bs⟩
/-- Persistent agreement byte-list ghost token. -/
def ghostAgreeBytes (γ : GName) (bs : List (BitVec 8)) : SepProp := ⟨CoreGeneric.ghostAgreeBytes γ bs⟩
/-- Discardable-fraction `Nat` ghost token. -/
def ghostDfracNat (γ : GName) (dq : Dfrac) (v : Nat) : SepProp := ⟨CoreGeneric.ghostDfracNat γ dq v⟩
/-- Discardable-fraction byte-list ghost token. -/
def ghostDfracBytes (γ : GName) (dq : Dfrac) (bs : List (BitVec 8)) : SepProp :=
  ⟨CoreGeneric.ghostDfracBytes γ dq bs⟩
/-- Authoritative `Nat → Option (List (BitVec 8))` ghost map ownership. -/
def ghostNatMapAuth (γ : GName) (m : Nat → Option (List (BitVec 8))) : SepProp :=
  ⟨CoreGeneric.ghostNatMapAuth γ m⟩
/-- Per-key fragment of a `Nat → Option (List (BitVec 8))` ghost map. -/
def ghostNatMapFrag (γ : GName) (k : Nat) (dq : Dfrac) (bs : List (BitVec 8)) : SepProp :=
  ⟨CoreGeneric.ghostNatMapFrag γ k dq bs⟩

@[simp] private theorem ghostExclNat_toU (γ : GName) (v : Nat) :
    (ghostExclNat γ v).toU = ownGhostSlot .exclNat γ (.excl ⟨v⟩) := CoreGeneric.ghostExclNat_toU γ v
@[simp] private theorem ghostExclBytes_toU (γ : GName) (bs : List (BitVec 8)) :
    (ghostExclBytes γ bs).toU = ownGhostSlot .exclBytes γ (.excl ⟨bs⟩) := CoreGeneric.ghostExclBytes_toU γ bs
@[simp] private theorem ghostAgreeBytes_toU (γ : GName) (bs : List (BitVec 8)) :
    (ghostAgreeBytes γ bs).toU = ownGhostSlot .agreeBytes γ (Iris.toAgree ⟨bs⟩) := CoreGeneric.ghostAgreeBytes_toU γ bs
@[simp] private theorem ghostDfracNat_toU (γ : GName) (dq : Dfrac) (v : Nat) :
    (ghostDfracNat γ dq v).toU = ownGhostSlot .dfracNat γ (dq.toIris, Iris.toAgree ⟨v⟩) := CoreGeneric.ghostDfracNat_toU γ dq v
@[simp] private theorem ghostDfracBytes_toU (γ : GName) (dq : Dfrac) (bs : List (BitVec 8)) :
    (ghostDfracBytes γ dq bs).toU = ownGhostSlot .dfracBytes γ (dq.toIris, Iris.toAgree ⟨bs⟩) := CoreGeneric.ghostDfracBytes_toU γ dq bs
@[simp] private theorem ghostNatMapAuth_toU (γ : GName) (m : Nat → Option (List (BitVec 8))) :
    (ghostNatMapAuth γ m).toU = ownGhostSlot .authNatMap γ (Iris.View.Auth (.own 1) ⟨m⟩) := CoreGeneric.ghostNatMapAuth_toU γ m
@[simp] private theorem ghostNatMapFrag_toU (γ : GName) (k : Nat) (dq : Dfrac) (bs : List (BitVec 8)) :
    (ghostNatMapFrag γ k dq bs).toU = ownGhostSlot .authNatMap γ (Iris.View.Frag (Iris.GenMap.singleton k (dq.toIris, Iris.toAgree ⟨bs⟩))) :=
  CoreGeneric.ghostNatMapFrag_toU γ k dq bs

instance sepPersistent_ghostAgreeBytes (γ : GName) (bs : List (BitVec 8)) :
    SepPersistent (ghostAgreeBytes γ bs) :=
  SepPersistent.ofCore (CoreGeneric.sepPersistent_ghostAgreeBytes γ bs)
instance sepPersistent_ghostDfracNat_discarded (γ : GName) (v : Nat) :
    SepPersistent (ghostDfracNat γ .discarded v) :=
  SepPersistent.ofCore (CoreGeneric.sepPersistent_ghostDfracNat_discarded γ v)
instance sepPersistent_ghostDfracBytes_discarded (γ : GName) (bs : List (BitVec 8)) :
    SepPersistent (ghostDfracBytes γ .discarded bs) :=
  SepPersistent.ofCore (CoreGeneric.sepPersistent_ghostDfracBytes_discarded γ bs)
instance sepPersistent_ghostNatMapFrag_discarded (γ : GName) (k : Nat) (bs : List (BitVec 8)) :
    SepPersistent (ghostNatMapFrag γ k .discarded bs) :=
  SepPersistent.ofCore (CoreGeneric.sepPersistent_ghostNatMapFrag_discarded γ k bs)

theorem ghostExclNat_alloc (v : Nat) : emp ⊢ |==> ∃ₛ γ, ghostExclNat γ v := CoreGeneric.ghostExclNat_alloc v
theorem ghostExclNat_update (γ : GName) (v v' : Nat) : ghostExclNat γ v ⊢ |==> ghostExclNat γ v' :=
  CoreGeneric.ghostExclNat_update γ v v'
theorem ghostExclNat_disjoint (γ : GName) (v1 v2 : Nat) :
    (ghostExclNat γ v1 ∗ ghostExclNat γ v2) ⊢ ⌜False⌝ := CoreGeneric.ghostExclNat_disjoint γ v1 v2
theorem ghostExclBytes_alloc (bs : List (BitVec 8)) : emp ⊢ |==> ∃ₛ γ, ghostExclBytes γ bs :=
  CoreGeneric.ghostExclBytes_alloc bs
theorem ghostExclBytes_update (γ : GName) (bs bs' : List (BitVec 8)) :
    ghostExclBytes γ bs ⊢ |==> ghostExclBytes γ bs' := CoreGeneric.ghostExclBytes_update γ bs bs'
theorem ghostExclBytes_disjoint (γ : GName) (bs1 bs2 : List (BitVec 8)) :
    (ghostExclBytes γ bs1 ∗ ghostExclBytes γ bs2) ⊢ ⌜False⌝ := CoreGeneric.ghostExclBytes_disjoint γ bs1 bs2
theorem ghostAgreeBytes_alloc (bs : List (BitVec 8)) : emp ⊢ |==> ∃ₛ γ, ghostAgreeBytes γ bs :=
  CoreGeneric.ghostAgreeBytes_alloc bs
theorem ghostAgreeBytes_agree (γ : GName) (bs1 bs2 : List (BitVec 8)) :
    (ghostAgreeBytes γ bs1 ∗ ghostAgreeBytes γ bs2) ⊢ ⌜bs1 = bs2⌝ :=
  CoreGeneric.ghostAgreeBytes_agree γ bs1 bs2
theorem ghostDfracNat_alloc (v : Nat) : emp ⊢ |==> ∃ₛ γ, ghostDfracNat γ .full v :=
  CoreGeneric.ghostDfracNat_alloc v
theorem ghostDfracNat_split_own (γ : GName) (q1 q2 : Qp) (v : Nat) :
    ghostDfracNat γ (.own (q1 + q2)) v = (ghostDfracNat γ (.own q1) v ∗ ghostDfracNat γ (.own q2) v) :=
  SepProp.ext (CoreGeneric.ghostDfracNat_split_own γ q1 q2 v)
theorem ghostDfracNat_persist (γ : GName) (dq : Dfrac) (v : Nat) :
    ghostDfracNat γ dq v ⊢ |==> ghostDfracNat γ .discarded v := CoreGeneric.ghostDfracNat_persist γ dq v
theorem ghostDfracNat_update (γ : GName) (v v' : Nat) :
    ghostDfracNat γ .full v ⊢ |==> ghostDfracNat γ .full v' := CoreGeneric.ghostDfracNat_update γ v v'
theorem ghostDfracNat_agree (γ : GName) (dq1 dq2 : Dfrac) (v1 v2 : Nat) :
    (ghostDfracNat γ dq1 v1 ∗ ghostDfracNat γ dq2 v2) ⊢ ⌜v1 = v2⌝ :=
  CoreGeneric.ghostDfracNat_agree γ dq1 dq2 v1 v2
theorem ghostDfracBytes_alloc (bs : List (BitVec 8)) : emp ⊢ |==> ∃ₛ γ, ghostDfracBytes γ .full bs :=
  CoreGeneric.ghostDfracBytes_alloc bs
theorem ghostDfracBytes_split_own (γ : GName) (q1 q2 : Qp) (bs : List (BitVec 8)) :
    ghostDfracBytes γ (.own (q1 + q2)) bs = (ghostDfracBytes γ (.own q1) bs ∗ ghostDfracBytes γ (.own q2) bs) :=
  SepProp.ext (CoreGeneric.ghostDfracBytes_split_own γ q1 q2 bs)
theorem ghostDfracBytes_persist (γ : GName) (dq : Dfrac) (bs : List (BitVec 8)) :
    ghostDfracBytes γ dq bs ⊢ |==> ghostDfracBytes γ .discarded bs :=
  CoreGeneric.ghostDfracBytes_persist γ dq bs
theorem ghostDfracBytes_update (γ : GName) (bs bs' : List (BitVec 8)) :
    ghostDfracBytes γ .full bs ⊢ |==> ghostDfracBytes γ .full bs' :=
  CoreGeneric.ghostDfracBytes_update γ bs bs'
theorem ghostDfracBytes_agree (γ : GName) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    (ghostDfracBytes γ dq1 bs1 ∗ ghostDfracBytes γ dq2 bs2) ⊢ ⌜bs1 = bs2⌝ :=
  CoreGeneric.ghostDfracBytes_agree γ dq1 dq2 bs1 bs2
theorem ghostNatMap_alloc_empty : emp ⊢ |==> ∃ₛ γ, ghostNatMapAuth γ (fun _ => none) :=
  CoreGeneric.ghostNatMap_alloc_empty
theorem ghostNatMap_insert {γ : GName} {m : Nat → Option (List (BitVec 8))}
    {k : Nat} (bs : List (BitVec 8)) (hfresh : m k = none) :
    ghostNatMapAuth γ m ⊢
      |==> (ghostNatMapAuth γ (fun k' => if k' = k then some bs else m k') ∗
            ghostNatMapFrag γ k .full bs) := CoreGeneric.ghostNatMap_insert bs hfresh
theorem ghostNatMap_update {γ : GName} {m : Nat → Option (List (BitVec 8))}
    {k : Nat} (bs bs' : List (BitVec 8)) :
    (ghostNatMapAuth γ m ∗ ghostNatMapFrag γ k .full bs) ⊢
      |==> (ghostNatMapAuth γ (fun k' => if k' = k then some bs' else m k') ∗
            ghostNatMapFrag γ k .full bs') := CoreGeneric.ghostNatMap_update bs bs'
theorem ghostNatMap_lookup {γ : GName} {m : Nat → Option (List (BitVec 8))}
    {k : Nat} {dq : Dfrac} {bs : List (BitVec 8)} :
    (ghostNatMapAuth γ m ∗ ghostNatMapFrag γ k dq bs) ⊢ ⌜m k = some bs⌝ :=
  CoreGeneric.ghostNatMap_lookup
theorem ghostNatMapFrag_persist (γ : GName) (k : Nat) (dq : Dfrac) (bs : List (BitVec 8)) :
    ghostNatMapFrag γ k dq bs ⊢ |==> ghostNatMapFrag γ k .discarded bs :=
  CoreGeneric.ghostNatMapFrag_persist γ k dq bs
theorem ghostNatMapFrag_split_own (γ : GName) (k : Nat) (q1 q2 : Qp) (bs : List (BitVec 8)) :
    ghostNatMapFrag γ k (.own (q1 + q2)) bs =
      (ghostNatMapFrag γ k (.own q1) bs ∗ ghostNatMapFrag γ k (.own q2) bs) :=
  SepProp.ext (CoreGeneric.ghostNatMapFrag_split_own γ k q1 q2 bs)

/-! ## Machine Resource Assertions & Splitting / Freezing / Agreement Laws -/

private def ownFragSep (f : MachineFrag) : SepProp := ⟨CoreGeneric.ownFragSep f⟩
@[simp] private theorem ownFragSep_toU (f : MachineFrag) : (ownFragSep f).toU = ownFrag f :=
  CoreGeneric.ownFragSep_toU f
private theorem ownFragSep_unit : ownFragSep ({} : MachineFrag) = emp :=
  SepProp.ext CoreGeneric.ownFragSep_unit
private theorem ownFragSep_op (f1 f2 : MachineFrag) :
    ownFragSep (f1 • f2) = (ownFragSep f1 ∗ ownFragSep f2) :=
  SepProp.ext (CoreGeneric.ownFragSep_op f1 f2)

/-- Count of completely unmapped virtual-address slots at granularity `g`. -/
noncomputable def countFreeVaSlotsAt (g : VaGranularity) (m : Memory) : Nat :=
  CoreGeneric.countFreeVaSlotsAt arm64VaSlotConfig g m

/-- Count of completely unmapped 64 GiB virtual-address slots in `[2^36, 2^48 - 2^36)`. -/
noncomputable def countFreeVaSlots (m : Memory) : Nat :=
  countFreeVaSlotsAt .gib64 m

@[simp] theorem countFreeVaSlotsAt_gib64 (m : Memory) :
    countFreeVaSlotsAt .gib64 m = countFreeVaSlots m := by unfold countFreeVaSlots; rfl

/-- If every virtual address `≥ 2 ^ 38` outside a contiguous window `[wLo, wLo + wLen)` of length
    `wLen ≤ 2 * g.slotBytes` is unmapped (`m.perm a = none`), then at least `g.initSupply` VA slots
    at granularity `g` are free. -/
theorem countFreeVaSlotsAt_ge_initSupply_of_window2 (g : VaGranularity) {m : Memory}
    {wLo wLen : Nat} (hwLen : wLen ≤ 2 * g.slotBytes)
    (hunm : ∀ a : BitVec 64, 2 ^ 38 ≤ a.toNat →
      (a.toNat < wLo ∨ wLo + wLen ≤ a.toNat) → m.perm a = none) :
    g.initSupply ≤ countFreeVaSlotsAt g m :=
  CoreGeneric.countFreeVaSlotsAt_ge_initSupply_of_window2 arm64VaSlotConfig g hwLen hunm

/-- If every virtual address `≥ 2 ^ 38` outside a contiguous window `[wLo, wLo + wLen)` of length
    `wLen ≤ g.slotBytes` is unmapped (`m.perm a = none`), then at least `g.initSupply` VA slots at
    granularity `g` are free (`3998` at `.gib64`, `130800` at `.gib2`). -/
theorem countFreeVaSlotsAt_ge_initSupply_of_window (g : VaGranularity) {m : Memory}
    {wLo wLen : Nat} (hwLen : wLen ≤ g.slotBytes)
    (hunm : ∀ a : BitVec 64, 2 ^ 38 ≤ a.toNat →
      (a.toNat < wLo ∨ wLo + wLen ≤ a.toNat) → m.perm a = none) :
    g.initSupply ≤ countFreeVaSlotsAt g m :=
  CoreGeneric.countFreeVaSlotsAt_ge_initSupply_of_window arm64VaSlotConfig g hwLen hunm

/-- If every virtual address `≥ 2 ^ 38` outside a contiguous window `[wLo, wLo + wLen)` of length
    `wLen ≤ 2 ^ 36` is unmapped (`m.perm a = none`), then at least `3998` 64 GiB VA slots are free. -/
theorem countFreeVaSlots_ge_3998_of_window {m : Memory} {wLo wLen : Nat}
    (hwLen : wLen ≤ 2 ^ 36)
    (hunm : ∀ a : BitVec 64, 2 ^ 38 ≤ a.toNat →
      (a.toNat < wLo ∨ wLo + wLen ≤ a.toNat) → m.perm a = none) :
    3998 ≤ countFreeVaSlots m :=
  countFreeVaSlotsAt_ge_initSupply_of_window .gib64 hwLen hunm

/-- Canonical 32-bit machine encoding of `SVC #0` (`0xd4000001`). -/
@[expose] def svc0InstrWord : BitVec 32 := 0xd4000001#32

/-- Half-open virtual-address range predicate `[addr, addr + len)` modulo `2 ^ 64`. -/
@[expose] def addrRangeDom (addr : BitVec 64) (len : Nat) : BitVec 64 → Bool :=
  fun a => decide ((a - addr).toNat < len)

/-- Exclusive ownership of the architectural GPR/SIMD/NZCV/FPSR register bank `rb`. -/
def regsOwn (rb : MachineRegs) : SepProp := ⟨CoreGeneric.regsOwn rb⟩
/-- Discardable-fraction ownership of `TPIDR_EL0`. -/
def tpidrOwn (dq : Dfrac) (tp : BitVec 64) : SepProp := ⟨CoreGeneric.tpidrOwn dq tp⟩
/-- Initialized byte-granular memory slice `[addr, addr + bs.length)` with fraction `dq`. -/
def ptsTo (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : SepProp :=
  ⟨CoreGeneric.ptsTo addr dq bs⟩
/-- Uninitialized writable byte-granular memory slice `[addr, addr + len)` (`Perm.rw`, arbitrary
    byte contents and `lazyFree` state). -/
def ptsToUninit (addr : BitVec 64) (len : Nat) : SepProp := ⟨CoreGeneric.ptsToUninit addr len⟩
/-- Persistent executable code slice `[addr, addr + bs.length)` (`Perm.rx`). -/
def codeAt (addr : BitVec 64) (bs : List (BitVec 8)) : SepProp := ⟨CoreGeneric.codeAt addr bs⟩
/-- Exclusive `PROT_NONE` guard/reservation slice `[addr, addr + len)` (`Perm.protNone`, non-frozen). -/
def protNoneRange (addr : BitVec 64) (len : Nat) : SepProp := ⟨CoreGeneric.protNoneRange addr len⟩
/-- Exclusive witness that `[addr, addr + len)` consists of anonymous VM pages (`isAnon = true`). -/
def anonRange (addr : BitVec 64) (len : Nat) : SepProp := ⟨CoreGeneric.anonRange addr len⟩
/-- Additive credit for unmapped virtual-address space at granularity `g`. -/
def vaSlotsAt (g : VaGranularity) (k : Nat) : SepProp := ⟨CoreGeneric.vaSlotsAt g k⟩
/-- Additive credit for unmapped 64 GiB virtual-address slots (`VaSlotUnmapped`). -/
def vaSlots (k : Nat) : SepProp := vaSlotsAt .gib64 k
/-- Specializing `vaSlotsAt` to 64 GiB granularity (`.gib64`) equals `vaSlots`. -/
@[simp] theorem vaSlotsAt_gib64 (k : Nat) : vaSlotsAt .gib64 k = vaSlots k := by rfl
/-- Redeemable VA-slot accounting token at granularity `g` for `[addr, addr + size)` (`size ≤ g.slotBytes`). -/
def vmaTokenAt (g : VaGranularity) (addr : BitVec 64) (size : Nat) : SepProp :=
  ⟨CoreGeneric.vmaTokenAt g addr size⟩
/-- Redeemable VA-slot accounting token for `[addr, addr + size)` (`size ≤ 2 ^ 36`). -/
def vmaToken (addr : BitVec 64) (size : Nat) : SepProp := vmaTokenAt .gib64 addr size
/-- Specializing `vmaTokenAt` to 64 GiB granularity (`.gib64`) equals `vmaToken`. -/
@[simp] theorem vmaTokenAt_gib64 (addr : BitVec 64) (size : Nat) :
    vmaTokenAt .gib64 addr size = vmaToken addr size := by rfl
/-- Exclusive ownership of the Linux signal-disposition table (`s.sigActions`). -/
def sigActionsOwn (acts : BitVec 32 → SigAction) : SepProp := ⟨CoreGeneric.sigActionsOwn acts⟩
/-- Exclusive ownership of the Linux `sigaltstack` state (`s.sigAltStack`). -/
def sigAltStackOwn (sas : SigAltStack) : SepProp := ⟨CoreGeneric.sigAltStackOwn sas⟩
/-- Exclusive ownership of the per-thread blocked signal mask (`s.sigMask`). -/
def sigMaskOwn (mask : BitVec 64) : SepProp := ⟨CoreGeneric.sigMaskOwn mask⟩
/-- Exclusive ownership of the per-thread pending blocked signals bitmask (`s.sigPending`). -/
def sigPendingOwn (pend : BitVec 64) : SepProp := ⟨CoreGeneric.sigPendingOwn pend⟩
/-- Persistent upper-bound token on remaining `STXR`/`STLXR` exclusive-monitor failures. -/
def exclFuel (k : Nat) : SepProp := ⟨CoreGeneric.exclFuel k⟩
/-- Exclusive ownership of `(brkStart, brk)`. -/
def brkOwn (brkStart : BitVec 64) (brk : BitVec 64) : SepProp := ⟨CoreGeneric.brkOwn brkStart brk⟩
/-- Additive physical-memory byte budget credit (`≤ s.physMemAvail`). -/
def physMem (bytes : Nat) : SepProp := ⟨CoreGeneric.physMem bytes⟩
/-- Discardable-fraction ownership of non-stdin file descriptor `fd` (`fd ≠ 0#64`). -/
def fdOwn (fd : BitVec 64) (dq : Dfrac) (entry : FdEntry) : SepProp := ⟨CoreGeneric.fdOwn fd dq entry⟩
/-- Additive credit for closed dynamic file-descriptor slots in `[3, 1024)`. -/
def fdCredit (k : Nat) : SepProp := ⟨CoreGeneric.fdCredit k⟩
/-- Exclusive ownership of remaining unread `stdin` bytes. -/
def stdinStream (bs : List (BitVec 8)) : SepProp := ⟨CoreGeneric.stdinStream bs⟩
/-- Exclusive ownership of interactive `stdin` state (current unread chunk bytes, queued arrival
    chunks, stdio descriptor kinds, closed-stdio bitmask, and optional tracked full byte history). -/
def stdinInteractive (pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3)
    (allBytes : Option (List (BitVec 8)) := none) : SepProp :=
  ⟨CoreGeneric.stdinInteractive pos avail queue kIn kOut kErr closed allBytes⟩
/-- Exclusive ownership of the individual-byte visible standard-channel trace
    (`stdin`/`stdout`/`stderr`). -/
def channelTrace (evs : List StdioChannelEvent) : SepProp := ⟨CoreGeneric.channelTrace evs⟩
/-- Exclusive ownership of accumulated `stdout` trace bytes. -/
def stdoutStream (bs : List (BitVec 8)) : SepProp := ⟨CoreGeneric.stdoutStream bs⟩
/-- Exclusive ownership of accumulated `stderr` trace bytes. -/
def stderrStream (bs : List (BitVec 8)) : SepProp := ⟨CoreGeneric.stderrStream bs⟩
/-- Discardable-fraction ownership of working-directory filesystem entries. -/
def fsEntries (dq : Dfrac) (entries : FsPath → Option FsEntry) : SepProp :=
  ⟨CoreGeneric.fsEntries dq entries⟩
/-- Domain-filtered initial memory pool over `m : Memory`. -/
def memPool (m : Memory) (dom : BitVec 64 → Bool) : SepProp := ⟨CoreGeneric.memPool m dom⟩
/-- Unconditional initial separation-logic world for `s : State` at VA slot granularity `g` (excluding `fds 0/1/2`). -/
noncomputable def stateBaseWorldAt (g : VaGranularity) (s : State) : SepProp :=
  ⟨CoreGeneric.stateBaseWorldAt g s⟩
/-- Unconditional initial separation-logic world for `s : State` (excluding `fds 0/1/2`). -/
noncomputable def stateBaseWorld (s : State) : SepProp := stateBaseWorldAt .gib64 s
@[simp] theorem stateBaseWorldAt_gib64 (s : State) : stateBaseWorldAt .gib64 s = stateBaseWorld s := by rfl
/-- Full initial separation-logic world at VA slot granularity `g` for a freshly loaded process state `s : State`. -/
noncomputable def fullStateWorldAt (g : VaGranularity) (s : State) : SepProp :=
  ⟨CoreGeneric.fullStateWorldAt g s⟩
/-- Full initial separation-logic world for a freshly loaded process state `s : State`. -/
noncomputable def fullStateWorld (s : State) : SepProp := fullStateWorldAt .gib64 s
@[simp] theorem fullStateWorldAt_gib64 (s : State) : fullStateWorldAt .gib64 s = fullStateWorld s := by rfl
/-- Full initial interactive-mode separation-logic world at VA slot granularity `g` for a freshly
    loaded process state `s : State` (owning `stdinInteractive` and `channelTrace`). -/
noncomputable def fullStateWorldInteractiveAt (g : VaGranularity) (s : State) : SepProp :=
  ⟨CoreGeneric.fullStateWorldInteractiveAt g s⟩
/-- Full initial interactive-mode separation-logic world for a freshly loaded process state. -/
noncomputable def fullStateWorldInteractive (s : State) : SepProp :=
  fullStateWorldInteractiveAt .gib64 s
@[simp] theorem fullStateWorldInteractiveAt_gib64 (s : State) :
    fullStateWorldInteractiveAt .gib64 s = fullStateWorldInteractive s := by rfl
/-- Persistent permission to stop execution cleanly at any `.Running` state `u` satisfying `onStop u`. -/
def stopAllowed (onStop : State → Prop) : SepProp := ⟨CoreGeneric.stopAllowed onStop⟩
/-- Persistent OOM-mode token witnessing that `ExecStatus.OutOfMemory` termination is permitted.
    In OOM mode, physical memory and `.gib64` virtual address slots are unbounded and can be
    minted on demand (`oomAllowed_mint_physMem`, `oomAllowed_mint_vaSlots`). -/
def oomAllowed : SepProp := ⟨CoreGeneric.oomAllowed⟩

private theorem tpidrOwn_unseal (dq : Dfrac) (tp : BitVec 64) :
    tpidrOwn dq tp = ownFragSep (fragTpidr dq.toIris tp) :=
  SepProp.ext (CoreGeneric.SepPropCore.ext ((CoreGeneric.tpidrOwn_toU dq tp).trans (CoreGeneric.ownFragSep_toU _).symm))
private theorem ptsTo_unseal (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    ptsTo addr dq bs = ownFragSep (fragPtsTo addr dq.toIris bs) :=
  SepProp.ext (CoreGeneric.SepPropCore.ext ((CoreGeneric.ptsTo_toU addr dq bs).trans (CoreGeneric.ownFragSep_toU _).symm))
private theorem ptsToUninit_unseal (addr : BitVec 64) (len : Nat) :
    ptsToUninit addr len = ownFragSep (fragPtsToUninit addr len) :=
  SepProp.ext (CoreGeneric.SepPropCore.ext ((CoreGeneric.ptsToUninit_toU addr len).trans (CoreGeneric.ownFragSep_toU _).symm))
private theorem protNoneRange_unseal (addr : BitVec 64) (len : Nat) :
    protNoneRange addr len = ownFragSep (fragProtNone addr len) :=
  SepProp.ext (CoreGeneric.SepPropCore.ext ((CoreGeneric.protNoneRange_toU addr len).trans (CoreGeneric.ownFragSep_toU _).symm))
private theorem fdOwn_unseal (fd : BitVec 64) (dq : Dfrac) (entry : FdEntry) :
    fdOwn fd dq entry = ownFragSep (fragFdOwn fd dq.toIris entry) :=
  SepProp.ext (CoreGeneric.SepPropCore.ext ((CoreGeneric.fdOwn_toU fd dq entry).trans (CoreGeneric.ownFragSep_toU _).symm))
private theorem fsEntries_unseal (dq : Dfrac) (entries : FsPath → Option FsEntry) :
    fsEntries dq entries = ownFragSep (fragFsEntries dq.toIris entries) :=
  SepProp.ext (CoreGeneric.SepPropCore.ext ((CoreGeneric.fsEntries_toU dq entries).trans (CoreGeneric.ownFragSep_toU _).symm))

@[simp] private theorem regsOwn_toU (rb : MachineRegs) : (regsOwn rb).toU = ownFrag (fragRegs rb) := CoreGeneric.regsOwn_toU rb
@[simp] private theorem tpidrOwn_toU (dq : Dfrac) (tp : BitVec 64) : (tpidrOwn dq tp).toU = ownFrag (fragTpidr dq.toIris tp) := CoreGeneric.tpidrOwn_toU dq tp
@[simp] private theorem ptsTo_toU (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : (ptsTo addr dq bs).toU = ownFrag (fragPtsTo addr dq.toIris bs) := CoreGeneric.ptsTo_toU addr dq bs
@[simp] private theorem ptsToUninit_toU (addr : BitVec 64) (len : Nat) : (ptsToUninit addr len).toU = ownFrag (fragPtsToUninit addr len) := CoreGeneric.ptsToUninit_toU addr len
@[simp] private theorem codeAt_toU (addr : BitVec 64) (bs : List (BitVec 8)) : (codeAt addr bs).toU = ownFrag (fragCodeAt addr bs) := CoreGeneric.codeAt_toU addr bs
@[simp] private theorem protNoneRange_toU (addr : BitVec 64) (len : Nat) : (protNoneRange addr len).toU = ownFrag (fragProtNone addr len) := CoreGeneric.protNoneRange_toU addr len
@[simp] private theorem anonRange_toU (addr : BitVec 64) (len : Nat) : (anonRange addr len).toU = ownFrag (fragAnonRange addr len) := CoreGeneric.anonRange_toU addr len
@[simp] private theorem vaSlotsAt_toU (g : VaGranularity) (k : Nat) : (vaSlotsAt g k).toU = ownFrag (fragVaSlotsAt g k) := CoreGeneric.vaSlotsAt_toU g k
@[simp] private theorem vaSlots_toU (k : Nat) : (vaSlots k).toU = ownFrag (fragVaSlots k) := CoreGeneric.vaSlots_toU k
@[simp] private theorem vmaTokenAt_toU (g : VaGranularity) (addr : BitVec 64) (size : Nat) : (vmaTokenAt g addr size).toU = ownFrag (fragVmaTokenAt g addr size) := CoreGeneric.vmaTokenAt_toU g addr size
@[simp] private theorem vmaToken_toU (addr : BitVec 64) (size : Nat) : (vmaToken addr size).toU = ownFrag (fragVmaToken addr size) := CoreGeneric.vmaToken_toU addr size
@[simp] private theorem sigActionsOwn_toU (acts : BitVec 32 → SigAction) : (sigActionsOwn acts).toU = ownFrag (fragSigActions acts) := CoreGeneric.sigActionsOwn_toU acts
@[simp] private theorem sigAltStackOwn_toU (sas : SigAltStack) : (sigAltStackOwn sas).toU = ownFrag (fragSigAltStack sas) := CoreGeneric.sigAltStackOwn_toU sas
@[simp] private theorem sigMaskOwn_toU (mask : BitVec 64) : (sigMaskOwn mask).toU = ownFrag (fragSigMask mask) := CoreGeneric.sigMaskOwn_toU mask
@[simp] private theorem sigPendingOwn_toU (pend : BitVec 64) : (sigPendingOwn pend).toU = ownFrag (fragSigPending pend) := CoreGeneric.sigPendingOwn_toU pend
@[simp] private theorem exclFuel_toU (k : Nat) : (exclFuel k).toU = ownFrag (fragExclFuel k) := CoreGeneric.exclFuel_toU k
@[simp] private theorem brkOwn_toU (brkStart brk : BitVec 64) : (brkOwn brkStart brk).toU = ownFrag (fragBrk brkStart brk) := CoreGeneric.brkOwn_toU brkStart brk
@[simp] private theorem physMem_toU (bytes : Nat) : (physMem bytes).toU = ownFrag (fragPhysMem bytes) := CoreGeneric.physMem_toU bytes
@[simp] private theorem fdOwn_toU (fd : BitVec 64) (dq : Dfrac) (entry : FdEntry) : (fdOwn fd dq entry).toU = ownFrag (fragFdOwn fd dq.toIris entry) := CoreGeneric.fdOwn_toU fd dq entry
@[simp] private theorem fdCredit_toU (k : Nat) : (fdCredit k).toU = ownFrag (fragFdCredit k) := CoreGeneric.fdCredit_toU k
@[simp] private theorem stdinStream_toU (bs : List (BitVec 8)) : (stdinStream bs).toU = ownFrag (fragStdin bs) := CoreGeneric.stdinStream_toU bs
@[simp] private theorem stdinInteractive_toU (pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3)
    (allBytes : Option (List (BitVec 8)) := none) :
    (stdinInteractive pos avail queue kIn kOut kErr closed allBytes).toU =
      ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes) :=
  CoreGeneric.stdinInteractive_toU pos avail queue kIn kOut kErr closed allBytes
@[simp] private theorem channelTrace_toU (evs : List StdioChannelEvent) :
    (channelTrace evs).toU = ownFrag (fragChannelTrace evs) := CoreGeneric.channelTrace_toU evs
@[simp] private theorem stdoutStream_toU (bs : List (BitVec 8)) : (stdoutStream bs).toU = ownFrag (fragStdout bs) := CoreGeneric.stdoutStream_toU bs
@[simp] private theorem stderrStream_toU (bs : List (BitVec 8)) : (stderrStream bs).toU = ownFrag (fragStderr bs) := CoreGeneric.stderrStream_toU bs
@[simp] private theorem fsEntries_toU (dq : Dfrac) (entries : FsPath → Option FsEntry) : (fsEntries dq entries).toU = ownFrag (fragFsEntries dq.toIris entries) := CoreGeneric.fsEntries_toU dq entries
@[simp] private theorem memPool_toU (m : Memory) (dom : BitVec 64 → Bool) : (memPool m dom).toU = ownFrag (memPoolFrag m dom) := CoreGeneric.memPool_toU m dom
@[simp] private theorem stateBaseWorldAt_toU (g : VaGranularity) (s : State) : (stateBaseWorldAt g s).toU = ownFrag (stateBaseFragAt g s) := CoreGeneric.stateBaseWorldAt_toU g s
@[simp] private theorem stateBaseWorld_toU (s : State) : (stateBaseWorld s).toU = ownFrag (stateBaseFrag s) := CoreGeneric.stateBaseWorld_toU s
@[simp] private theorem fullStateWorldAt_toU (g : VaGranularity) (s : State) : (fullStateWorldAt g s).toU = ownFrag (fullStateFragAt g s) := CoreGeneric.fullStateWorldAt_toU g s
@[simp] private theorem fullStateWorld_toU (s : State) : (fullStateWorld s).toU = ownFrag (fullStateFrag s) := CoreGeneric.fullStateWorld_toU s
@[simp] private theorem fullStateWorldInteractiveAt_toU (g : VaGranularity) (s : State) :
    (fullStateWorldInteractiveAt g s).toU = ownFrag (fullStateInteractiveFragAt g s) :=
  CoreGeneric.fullStateWorldInteractiveAt_toU g s
@[simp] private theorem fullStateWorldInteractive_toU (s : State) :
    (fullStateWorldInteractive s).toU = ownFrag (fullStateInteractiveFrag s) :=
  CoreGeneric.fullStateWorldInteractive_toU s
@[simp] private theorem stopAllowed_toU (onStop : State → Prop) : (stopAllowed onStop).toU = ownStopAllowed onStop := CoreGeneric.stopAllowed_toU onStop
@[simp] private theorem oomAllowed_toU : oomAllowed.toU = ownFrag fragOomAllowed := CoreGeneric.oomAllowed_toU

instance sepPersistent_codeAt (addr : BitVec 64) (bs : List (BitVec 8)) : SepPersistent (codeAt addr bs) :=
  SepPersistent.ofCore (CoreGeneric.sepPersistent_codeAt addr bs)
instance sepPersistent_ptsTo_discarded (addr : BitVec 64) (bs : List (BitVec 8)) : SepPersistent (ptsTo addr .discarded bs) :=
  SepPersistent.ofCore (CoreGeneric.sepPersistent_ptsTo_discarded addr bs)
instance sepPersistent_tpidrOwn_discarded (tp : BitVec 64) : SepPersistent (tpidrOwn .discarded tp) :=
  SepPersistent.ofCore (CoreGeneric.sepPersistent_tpidrOwn_discarded tp)
instance sepPersistent_fdOwn_discarded (fd : BitVec 64) (entry : FdEntry) : SepPersistent (fdOwn fd .discarded entry) :=
  SepPersistent.ofCore (CoreGeneric.sepPersistent_fdOwn_discarded fd entry)
instance sepPersistent_fsEntries_discarded (entries : FsPath → Option FsEntry) : SepPersistent (fsEntries .discarded entries) :=
  SepPersistent.ofCore (CoreGeneric.sepPersistent_fsEntries_discarded entries)
instance sepPersistent_exclFuel (k : Nat) : SepPersistent (exclFuel k) :=
  SepPersistent.ofCore (CoreGeneric.sepPersistent_exclFuel k)
instance sepPersistent_anonRange (addr : BitVec 64) (len : Nat) : SepPersistent (anonRange addr len) :=
  SepPersistent.ofCore (CoreGeneric.sepPersistent_anonRange addr len)
/-- `SepPersistent` instance for `stopAllowed`. -/
instance sepPersistent_stopAllowed (onStop : State → Prop) : SepPersistent (stopAllowed onStop) :=
  SepPersistent.ofCore (CoreGeneric.sepPersistent_stopAllowed onStop)
/-- `SepPersistent` instance for `oomAllowed`. -/
instance sepPersistent_oomAllowed : SepPersistent oomAllowed :=
  SepPersistent.ofCore CoreGeneric.sepPersistent_oomAllowed

/-- Typeclass witnessing that `P : SepProp` does not depend on `stopAllowed` (satisfied by all
    machine ownership atoms, dynamic ghost state, and logical connectives). -/
class SepNoStop (P : SepProp) : Prop where
  private noStop : NoStopUPred P.toU

private theorem SepNoStop.ofCore {P : SepProp} (h : CoreGeneric.SepNoStop P.raw) : SepNoStop P := ⟨h.noStop⟩

/-- Transport `SepNoStop` across bi-entailment (`P ⊢ Q` and `Q ⊢ P`). -/
theorem SepNoStop.of_bientails {P Q : SepProp} (h1 : P ⊢ Q) (h2 : Q ⊢ P) [hq : SepNoStop Q] :
    SepNoStop P :=
  letI : CoreGeneric.SepNoStop Q.raw := ⟨hq.noStop⟩
  SepNoStop.ofCore (CoreGeneric.SepNoStop.of_bientails h1 h2)

/-- Transport `SepNoStop` across propositional equality `P = Q`. -/
theorem SepNoStop.of_eq {P Q : SepProp} (heq : P = Q) [hq : SepNoStop Q] : SepNoStop P := heq ▸ hq

instance sepNoStop_emp : SepNoStop emp := SepNoStop.ofCore CoreGeneric.sepNoStop_emp
instance sepNoStop_pure (φ : Prop) : SepNoStop ⌜φ⌝ := SepNoStop.ofCore (CoreGeneric.sepNoStop_pure φ)
instance sepNoStop_pers (P : SepProp) [hp : SepNoStop P] : SepNoStop (□ P) :=
  letI : CoreGeneric.SepNoStop P.raw := ⟨hp.noStop⟩
  SepNoStop.ofCore (CoreGeneric.sepNoStop_pers P.raw)
instance sepNoStop_sepConj (P Q : SepProp) [hp : SepNoStop P] [hq : SepNoStop Q] : SepNoStop (P ∗ Q) :=
  letI : CoreGeneric.SepNoStop P.raw := ⟨hp.noStop⟩
  letI : CoreGeneric.SepNoStop Q.raw := ⟨hq.noStop⟩
  SepNoStop.ofCore (CoreGeneric.sepNoStop_sepConj P.raw Q.raw)
instance sepNoStop_sepAnd (P Q : SepProp) [hp : SepNoStop P] [hq : SepNoStop Q] : SepNoStop (P ∧ₛ Q) :=
  letI : CoreGeneric.SepNoStop P.raw := ⟨hp.noStop⟩
  letI : CoreGeneric.SepNoStop Q.raw := ⟨hq.noStop⟩
  SepNoStop.ofCore (CoreGeneric.sepNoStop_sepAnd P.raw Q.raw)
instance sepNoStop_sepOr (P Q : SepProp) [hp : SepNoStop P] [hq : SepNoStop Q] : SepNoStop (P ∨ₛ Q) :=
  letI : CoreGeneric.SepNoStop P.raw := ⟨hp.noStop⟩
  letI : CoreGeneric.SepNoStop Q.raw := ⟨hq.noStop⟩
  SepNoStop.ofCore (CoreGeneric.sepNoStop_sepOr P.raw Q.raw)
instance sepNoStop_sepExists {α : Sort _} (Φ : α → SepProp) [h : ∀ x, SepNoStop (Φ x)] : SepNoStop (∃ₛ x, Φ x) :=
  letI : ∀ x, CoreGeneric.SepNoStop (Φ x).raw := fun x => ⟨(h x).noStop⟩
  SepNoStop.ofCore (CoreGeneric.sepNoStop_sepExists (fun x => (Φ x).raw))
instance sepNoStop_sepForall {α : Sort _} (Φ : α → SepProp) [h : ∀ x, SepNoStop (Φ x)] : SepNoStop (∀ₛ x, Φ x) :=
  letI : ∀ x, CoreGeneric.SepNoStop (Φ x).raw := fun x => ⟨(h x).noStop⟩
  SepNoStop.ofCore (CoreGeneric.sepNoStop_sepForall (fun x => (Φ x).raw))
instance sepNoStop_ghostExclNat (γ : GName) (v : Nat) : SepNoStop (ghostExclNat γ v) :=
  SepNoStop.ofCore (CoreGeneric.sepNoStop_ghostExclNat γ v)
instance sepNoStop_ghostExclBytes (γ : GName) (bs : List (BitVec 8)) : SepNoStop (ghostExclBytes γ bs) :=
  SepNoStop.ofCore (CoreGeneric.sepNoStop_ghostExclBytes γ bs)
instance sepNoStop_ghostAgreeBytes (γ : GName) (bs : List (BitVec 8)) : SepNoStop (ghostAgreeBytes γ bs) :=
  SepNoStop.ofCore (CoreGeneric.sepNoStop_ghostAgreeBytes γ bs)
instance sepNoStop_ghostDfracNat (γ : GName) (dq : Dfrac) (v : Nat) : SepNoStop (ghostDfracNat γ dq v) :=
  SepNoStop.ofCore (CoreGeneric.sepNoStop_ghostDfracNat γ dq v)
instance sepNoStop_ghostDfracBytes (γ : GName) (dq : Dfrac) (bs : List (BitVec 8)) : SepNoStop (ghostDfracBytes γ dq bs) :=
  SepNoStop.ofCore (CoreGeneric.sepNoStop_ghostDfracBytes γ dq bs)
instance sepNoStop_ghostNatMapAuth (γ : GName) (m : Nat → Option (List (BitVec 8))) : SepNoStop (ghostNatMapAuth γ m) :=
  SepNoStop.ofCore (CoreGeneric.sepNoStop_ghostNatMapAuth γ m)
instance sepNoStop_ghostNatMapFrag (γ : GName) (k : Nat) (dq : Dfrac) (bs : List (BitVec 8)) : SepNoStop (ghostNatMapFrag γ k dq bs) :=
  SepNoStop.ofCore (CoreGeneric.sepNoStop_ghostNatMapFrag γ k dq bs)
instance sepNoStop_regsOwn (rb : MachineRegs) : SepNoStop (regsOwn rb) := SepNoStop.ofCore (CoreGeneric.sepNoStop_regsOwn rb)
instance sepNoStop_tpidrOwn (dq : Dfrac) (tp : BitVec 64) : SepNoStop (tpidrOwn dq tp) := SepNoStop.ofCore (CoreGeneric.sepNoStop_tpidrOwn dq tp)
instance sepNoStop_ptsTo (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : SepNoStop (ptsTo addr dq bs) := SepNoStop.ofCore (CoreGeneric.sepNoStop_ptsTo addr dq bs)
instance sepNoStop_ptsToUninit (addr : BitVec 64) (len : Nat) : SepNoStop (ptsToUninit addr len) := SepNoStop.ofCore (CoreGeneric.sepNoStop_ptsToUninit addr len)
instance sepNoStop_codeAt (addr : BitVec 64) (bs : List (BitVec 8)) : SepNoStop (codeAt addr bs) := SepNoStop.ofCore (CoreGeneric.sepNoStop_codeAt addr bs)
instance sepNoStop_protNoneRange (addr : BitVec 64) (len : Nat) : SepNoStop (protNoneRange addr len) := SepNoStop.ofCore (CoreGeneric.sepNoStop_protNoneRange addr len)
instance sepNoStop_anonRange (addr : BitVec 64) (len : Nat) : SepNoStop (anonRange addr len) := SepNoStop.ofCore (CoreGeneric.sepNoStop_anonRange addr len)
instance sepNoStop_vaSlotsAt (g : VaGranularity) (n : Nat) : SepNoStop (vaSlotsAt g n) := SepNoStop.ofCore (CoreGeneric.sepNoStop_vaSlotsAt g n)
instance sepNoStop_vaSlots (n : Nat) : SepNoStop (vaSlots n) := SepNoStop.ofCore (CoreGeneric.sepNoStop_vaSlots n)
instance sepNoStop_vmaTokenAt (g : VaGranularity) (base : BitVec 64) (len : Nat) : SepNoStop (vmaTokenAt g base len) := SepNoStop.ofCore (CoreGeneric.sepNoStop_vmaTokenAt g base len)
instance sepNoStop_vmaToken (base : BitVec 64) (len : Nat) : SepNoStop (vmaToken base len) := SepNoStop.ofCore (CoreGeneric.sepNoStop_vmaToken base len)
instance sepNoStop_sigActionsOwn (acts : BitVec 32 → SigAction) : SepNoStop (sigActionsOwn acts) := SepNoStop.ofCore (CoreGeneric.sepNoStop_sigActionsOwn acts)
instance sepNoStop_sigAltStackOwn (stk : SigAltStack) : SepNoStop (sigAltStackOwn stk) := SepNoStop.ofCore (CoreGeneric.sepNoStop_sigAltStackOwn stk)
instance sepNoStop_sigMaskOwn (mask : BitVec 64) : SepNoStop (sigMaskOwn mask) := SepNoStop.ofCore (CoreGeneric.sepNoStop_sigMaskOwn mask)
instance sepNoStop_sigPendingOwn (pend : BitVec 64) : SepNoStop (sigPendingOwn pend) := SepNoStop.ofCore (CoreGeneric.sepNoStop_sigPendingOwn pend)
instance sepNoStop_exclFuel (k : Nat) : SepNoStop (exclFuel k) := SepNoStop.ofCore (CoreGeneric.sepNoStop_exclFuel k)
instance sepNoStop_brkOwn (brkStart brk : BitVec 64) : SepNoStop (brkOwn brkStart brk) := SepNoStop.ofCore (CoreGeneric.sepNoStop_brkOwn brkStart brk)
instance sepNoStop_physMem (avail : Nat) : SepNoStop (physMem avail) := SepNoStop.ofCore (CoreGeneric.sepNoStop_physMem avail)
instance sepNoStop_fdOwn (fd : BitVec 64) (dq : Dfrac) (entry : FdEntry) : SepNoStop (fdOwn fd dq entry) := SepNoStop.ofCore (CoreGeneric.sepNoStop_fdOwn fd dq entry)
instance sepNoStop_fdCredit (n : Nat) : SepNoStop (fdCredit n) := SepNoStop.ofCore (CoreGeneric.sepNoStop_fdCredit n)
instance sepNoStop_stdinStream (rem : List (BitVec 8)) : SepNoStop (stdinStream rem) := SepNoStop.ofCore (CoreGeneric.sepNoStop_stdinStream rem)
instance sepNoStop_stdinInteractive (pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3) (allBytes : Option (List (BitVec 8))) :
    SepNoStop (stdinInteractive pos avail queue kIn kOut kErr closed allBytes) :=
  SepNoStop.ofCore (CoreGeneric.sepNoStop_stdinInteractive pos avail queue kIn kOut kErr closed allBytes)
instance sepNoStop_channelTrace (evs : List StdioChannelEvent) :
    SepNoStop (channelTrace evs) := SepNoStop.ofCore (CoreGeneric.sepNoStop_channelTrace evs)
instance sepNoStop_stdoutStream (bs : List (BitVec 8)) : SepNoStop (stdoutStream bs) := SepNoStop.ofCore (CoreGeneric.sepNoStop_stdoutStream bs)
instance sepNoStop_stderrStream (bs : List (BitVec 8)) : SepNoStop (stderrStream bs) := SepNoStop.ofCore (CoreGeneric.sepNoStop_stderrStream bs)
instance sepNoStop_fsEntries (dq : Dfrac) (entries : FsPath → Option FsEntry) : SepNoStop (fsEntries dq entries) := SepNoStop.ofCore (CoreGeneric.sepNoStop_fsEntries dq entries)
instance sepNoStop_memPool (m : Memory) (dom : BitVec 64 → Bool) : SepNoStop (memPool m dom) := SepNoStop.ofCore (CoreGeneric.sepNoStop_memPool m dom)
instance sepNoStop_stateBaseWorldAt (g : VaGranularity) (s : State) : SepNoStop (stateBaseWorldAt g s) := SepNoStop.ofCore (CoreGeneric.sepNoStop_stateBaseWorldAt g s)
instance sepNoStop_stateBaseWorld (s : State) : SepNoStop (stateBaseWorld s) := SepNoStop.ofCore (CoreGeneric.sepNoStop_stateBaseWorld s)
instance sepNoStop_fullStateWorldAt (g : VaGranularity) (s : State) : SepNoStop (fullStateWorldAt g s) := SepNoStop.ofCore (CoreGeneric.sepNoStop_fullStateWorldAt g s)
instance sepNoStop_fullStateWorld (s : State) : SepNoStop (fullStateWorld s) := SepNoStop.ofCore (CoreGeneric.sepNoStop_fullStateWorld s)
instance sepNoStop_fullStateWorldInteractiveAt (g : VaGranularity) (s : State) :
    SepNoStop (fullStateWorldInteractiveAt g s) := SepNoStop.ofCore (CoreGeneric.sepNoStop_fullStateWorldInteractiveAt g s)
instance sepNoStop_fullStateWorldInteractive (s : State) :
    SepNoStop (fullStateWorldInteractive s) := SepNoStop.ofCore (CoreGeneric.sepNoStop_fullStateWorldInteractive s)
instance sepNoStop_oomAllowed : SepNoStop oomAllowed :=
  SepNoStop.ofCore CoreGeneric.sepNoStop_oomAllowed

@[simp] theorem ptsTo_nil (addr : BitVec 64) (dq : Dfrac) : ptsTo addr dq [] = emp := SepProp.ext (CoreGeneric.ptsTo_nil addr dq)
@[simp] theorem ptsToUninit_zero (addr : BitVec 64) : ptsToUninit addr 0 = emp := SepProp.ext (CoreGeneric.ptsToUninit_zero addr)
@[simp] theorem protNoneRange_zero (addr : BitVec 64) : protNoneRange addr 0 = emp := SepProp.ext (CoreGeneric.protNoneRange_zero addr)
@[simp] theorem anonRange_zero (addr : BitVec 64) : anonRange addr 0 = emp := SepProp.ext (CoreGeneric.anonRange_zero addr)
@[simp] theorem codeAt_nil (addr : BitVec 64) : codeAt addr [] = emp := SepProp.ext (CoreGeneric.codeAt_nil addr)
@[simp] theorem vaSlotsAt_zero (g : VaGranularity) : vaSlotsAt g 0 = emp := SepProp.ext (CoreGeneric.vaSlotsAt_zero g)
@[simp] theorem vaSlots_zero : vaSlots 0 = emp := SepProp.ext CoreGeneric.vaSlots_zero
@[simp] theorem vmaTokenAt_zero (g : VaGranularity) (addr : BitVec 64) : vmaTokenAt g addr 0 = emp := SepProp.ext (CoreGeneric.vmaTokenAt_zero g addr)
@[simp] theorem vmaToken_zero (addr : BitVec 64) : vmaToken addr 0 = emp := SepProp.ext (CoreGeneric.vmaToken_zero addr)
@[simp] theorem physMem_zero : physMem 0 = emp := SepProp.ext CoreGeneric.physMem_zero
@[simp] theorem fdCredit_zero : fdCredit 0 = emp := SepProp.ext CoreGeneric.fdCredit_zero

theorem oomAllowed_mint_physMem (k : Nat) :
    oomAllowed ⊢ |==> (oomAllowed ∗ physMem k) :=
  CoreGeneric.oomAllowed_mint_physMem k
theorem oomAllowed_mint_vaSlots {k : Nat} (hk : 0 < k) (n : Nat) :
    (oomAllowed ∗ vaSlots k) ⊢ |==> (oomAllowed ∗ vaSlots (k + n)) :=
  CoreGeneric.oomAllowed_mint_vaSlots hk n

theorem vaSlotsAt_add (g : VaGranularity) (m n : Nat) : vaSlotsAt g (m + n) = (vaSlotsAt g m ∗ vaSlotsAt g n) :=
  SepProp.ext (CoreGeneric.vaSlotsAt_add g m n)
theorem vaSlotsAt_le_numSlots (g : VaGranularity) (k : Nat) (hg : g ≠ .gib64 := by decide) :
    vaSlotsAt g k ⊢ ⌜k ≤ g.numSlots⌝ :=
  CoreGeneric.vaSlotsAt_le_numSlots g k hg
theorem vaSlotsAt_with_le_numSlots (g : VaGranularity) (k : Nat) (hg : g ≠ .gib64 := by decide) :
    vaSlotsAt g k ⊢ ⌜k ≤ g.numSlots⌝ ∗ vaSlotsAt g k :=
  CoreGeneric.vaSlotsAt_with_le_numSlots g k hg
theorem vaSlotsAt_disjoint {g1 g2 : VaGranularity} {k1 k2 : Nat}
    (hne : g1 ≠ g2) (h1 : 0 < k1) (h2 : 0 < k2) : (vaSlotsAt g1 k1 ∗ vaSlotsAt g2 k2) ⊢ ⌜False⌝ :=
  CoreGeneric.vaSlotsAt_disjoint hne h1 h2
theorem vaSlots_add (m n : Nat) : vaSlots (m + n) = (vaSlots m ∗ vaSlots n) :=
  SepProp.ext (CoreGeneric.vaSlots_add m n)
theorem physMem_add (m n : Nat) : physMem (m + n) = (physMem m ∗ physMem n) :=
  SepProp.ext (CoreGeneric.physMem_add m n)
theorem fdCredit_add (m n : Nat) : fdCredit (m + n) = (fdCredit m ∗ fdCredit n) :=
  SepProp.ext (CoreGeneric.fdCredit_add m n)
theorem ptsTo_append {addr : BitVec 64} {dq : Dfrac} {bs1 bs2 : List (BitVec 8)}
    (h : bs1.length + bs2.length ≤ 2 ^ 64) :
    ptsTo addr dq (bs1 ++ bs2) = (ptsTo addr dq bs1 ∗ ptsTo (addr + BitVec.ofNat 64 bs1.length) dq bs2) :=
  SepProp.ext (CoreGeneric.ptsTo_append h)
theorem ptsToUninit_add {addr : BitVec 64} {m n : Nat} (h : m + n ≤ 2 ^ 64) :
    ptsToUninit addr (m + n) = (ptsToUninit addr m ∗ ptsToUninit (addr + BitVec.ofNat 64 m) n) :=
  SepProp.ext (CoreGeneric.ptsToUninit_add h)
theorem protNoneRange_add {addr : BitVec 64} {m n : Nat} (h : m + n ≤ 2 ^ 64) :
    protNoneRange addr (m + n) = (protNoneRange addr m ∗ protNoneRange (addr + BitVec.ofNat 64 m) n) :=
  SepProp.ext (CoreGeneric.protNoneRange_add h)
theorem anonRange_add {addr : BitVec 64} {m n : Nat} (h : m + n ≤ 2 ^ 64) :
    anonRange addr (m + n) = (anonRange addr m ∗ anonRange (addr + BitVec.ofNat 64 m) n) :=
  SepProp.ext (CoreGeneric.anonRange_add h)
theorem codeAt_append {addr : BitVec 64} {bs1 bs2 : List (BitVec 8)}
    (h : bs1.length + bs2.length ≤ 2 ^ 64) :
    codeAt addr (bs1 ++ bs2) = (codeAt addr bs1 ∗ codeAt (addr + BitVec.ofNat 64 bs1.length) bs2) :=
  SepProp.ext (CoreGeneric.codeAt_append h)
theorem ptsTo_split_own (addr : BitVec 64) (q1 q2 : Qp) (bs : List (BitVec 8)) :
    ptsTo addr (.own (q1 + q2)) bs = (ptsTo addr (.own q1) bs ∗ ptsTo addr (.own q2) bs) :=
  SepProp.ext (CoreGeneric.ptsTo_split_own addr q1 q2 bs)
theorem ptsTo_halve (addr : BitVec 64) (q : Qp) (bs : List (BitVec 8)) :
    ptsTo addr (.own q) bs = (ptsTo addr (.own q.div2) bs ∗ ptsTo addr (.own q.div2) bs) :=
  SepProp.ext (CoreGeneric.ptsTo_halve addr q bs)
theorem tpidrOwn_split_own (q1 q2 : Qp) (tp : BitVec 64) :
    tpidrOwn (.own (q1 + q2)) tp = (tpidrOwn (.own q1) tp ∗ tpidrOwn (.own q2) tp) :=
  SepProp.ext (CoreGeneric.tpidrOwn_split_own q1 q2 tp)
theorem fdOwn_split_own (fd : BitVec 64) (q1 q2 : Qp) (entry : FdEntry) :
    fdOwn fd (.own (q1 + q2)) entry = (fdOwn fd (.own q1) entry ∗ fdOwn fd (.own q2) entry) :=
  SepProp.ext (CoreGeneric.fdOwn_split_own fd q1 q2 entry)
theorem fsEntries_split_own (q1 q2 : Qp) (entries : FsPath → Option FsEntry) :
    fsEntries (.own (q1 + q2)) entries = (fsEntries (.own q1) entries ∗ fsEntries (.own q2) entries) :=
  SepProp.ext (CoreGeneric.fsEntries_split_own q1 q2 entries)
theorem ptsTo_length_le (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    ptsTo addr dq bs ⊢ ⌜bs.length ≤ 2 ^ 64⌝ := CoreGeneric.ptsTo_length_le addr dq bs
theorem ptsToUninit_length_le (addr : BitVec 64) (len : Nat) :
    ptsToUninit addr len ⊢ ⌜len ≤ 2 ^ 64⌝ := CoreGeneric.ptsToUninit_length_le addr len
theorem ptsTo_va_bound {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} (hne : bs ≠ []) :
    ptsTo addr dq bs ⊢ ⌜addr.toNat + bs.length ≤ USER_VA_LIMIT⌝ := CoreGeneric.ptsTo_va_bound hne
theorem ptsToUninit_va_bound {addr : BitVec 64} {len : Nat} (hpos : 0 < len) :
    ptsToUninit addr len ⊢ ⌜addr.toNat + len ≤ USER_VA_LIMIT⌝ := CoreGeneric.ptsToUninit_va_bound hpos
theorem ptsTo_persist (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    ptsTo addr dq bs ⊢ |==> ptsTo addr .discarded bs := CoreGeneric.ptsTo_persist addr dq bs
theorem ptsTo_uninit_of_full (addr : BitVec 64) (bs : List (BitVec 8)) :
    ptsTo addr .full bs ⊢ |==> ptsToUninit addr bs.length := CoreGeneric.ptsTo_uninit_of_full addr bs
theorem codeAt_to_ptsTo_discarded (addr : BitVec 64) (bs : List (BitVec 8)) :
    codeAt addr bs ⊢ |==> ptsTo addr .discarded bs := CoreGeneric.codeAt_to_ptsTo_discarded addr bs
theorem tpidrOwn_persist (dq : Dfrac) (tp : BitVec 64) :
    tpidrOwn dq tp ⊢ |==> tpidrOwn .discarded tp := CoreGeneric.tpidrOwn_persist dq tp
theorem fdOwn_persist (fd : BitVec 64) (dq : Dfrac) (entry : FdEntry) :
    fdOwn fd dq entry ⊢ |==> fdOwn fd .discarded entry := CoreGeneric.fdOwn_persist fd dq entry
theorem fsEntries_persist (dq : Dfrac) (entries : FsPath → Option FsEntry) :
    fsEntries dq entries ⊢ |==> fsEntries .discarded entries := CoreGeneric.fsEntries_persist dq entries
/-- Start tracking the full cumulative `stdin` byte stream (`some (avail ++ queue.flatten)`)
    from initial offset `0` in interactive mode. -/
theorem stdinInteractive_start_track (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3) :
    stdinInteractive 0 avail queue kIn kOut kErr closed none ⊢
      |==> stdinInteractive 0 avail queue kIn kOut kErr closed (some (avail ++ queue.flatten)) :=
  CoreGeneric.stdinInteractive_start_track avail queue kIn kOut kErr closed
/-- Drop tracked full-stream history (`some allBytes → none`) when `fd 0` is closed or
    at end-of-stream (`pos = allBytes.length`). -/
theorem stdinInteractive_forget_track {pos : Nat} {avail allBytes : List (BitVec 8)}
    {queue : List (List (BitVec 8))} {kIn kOut kErr : StdioKind} {closed : BitVec 3}
    (hbound : (closed &&& 1#3) = 1#3 ∨ pos = allBytes.length) :
    stdinInteractive pos avail queue kIn kOut kErr closed (some allBytes) ⊢
      |==> stdinInteractive pos avail queue kIn kOut kErr closed none :=
  CoreGeneric.stdinInteractive_forget_track hbound
/-- Reconstruct `allBytes.drop (pos - n)` after rewinding `n` bytes from `pos` when the
    preceding `n` bytes equal `buf` and the remaining suffix equals `avail ++ queue.flatten`. -/
theorem allBytes_drop_sub_eq_of_take {n pos : Nat}
    {allBytes avail buf : List (BitVec 8)} {queue : List (List (BitVec 8))}
    (hn : n ≤ pos) (hpos : pos ≤ allBytes.length)
    (hdrop : allBytes.drop pos = avail ++ queue.flatten)
    (htake : (allBytes.drop (pos - n)).take n = buf) :
    allBytes.drop (pos - n) = buf ++ avail ++ queue.flatten := by
  let _ := hpos
  have hsplit := (List.take_append_drop n (allBytes.drop (pos - n))).symm
  rw [htake, List.drop_drop, show pos - n + n = pos by omega, hdrop] at hsplit
  simpa [List.append_assoc] using hsplit
theorem ptsTo_agree {addr : BitVec 64} {dq1 dq2 : Dfrac} {bs1 bs2 : List (BitVec 8)}
    (hlen : bs1.length = bs2.length) : (ptsTo addr dq1 bs1 ∗ ptsTo addr dq2 bs2) ⊢ ⌜bs1 = bs2⌝ :=
  CoreGeneric.ptsTo_agree hlen
theorem ptsTo_disjoint_full {addr : BitVec 64} {dq : Dfrac} {bs1 bs2 : List (BitVec 8)}
    (h1 : 0 < bs1.length) (h2 : 0 < bs2.length) : (ptsTo addr .full bs1 ∗ ptsTo addr dq bs2) ⊢ ⌜False⌝ :=
  CoreGeneric.ptsTo_disjoint_full h1 h2
theorem ptsToUninit_disjoint_ptsTo {a1 a2 : BitVec 64} {n1 : Nat} {dq : Dfrac} {bs : List (BitVec 8)} :
    (ptsToUninit a1 n1 ∗ ptsTo a2 dq bs) ⊢
      ⌜n1 = 0 ∨ bs.length = 0 ∨ a1.toNat + n1 ≤ a2.toNat ∨ a2.toNat + bs.length ≤ a1.toNat⌝ :=
  CoreGeneric.ptsToUninit_disjoint_ptsTo
theorem protNoneRange_disjoint {a1 a2 : BitVec 64} {n1 n2 : Nat} :
    (protNoneRange a1 n1 ∗ protNoneRange a2 n2) ⊢
      ⌜n1 = 0 ∨ n2 = 0 ∨ a1.toNat + n1 ≤ a2.toNat ∨ a2.toNat + n2 ≤ a1.toNat⌝ :=
  CoreGeneric.protNoneRange_disjoint
theorem ptsToUninit_disjoint_protNone {a1 a2 : BitVec 64} {n1 n2 : Nat} :
    (ptsToUninit a1 n1 ∗ protNoneRange a2 n2) ⊢
      ⌜n1 = 0 ∨ n2 = 0 ∨ a1.toNat + n1 ≤ a2.toNat ∨ a2.toNat + n2 ≤ a1.toNat⌝ :=
  CoreGeneric.ptsToUninit_disjoint_protNone
theorem ptsTo_disjoint_protNone {a1 a2 : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {n2 : Nat} :
    (ptsTo a1 dq bs ∗ protNoneRange a2 n2) ⊢
      ⌜bs.length = 0 ∨ n2 = 0 ∨ a1.toNat + bs.length ≤ a2.toNat ∨ a2.toNat + n2 ≤ a1.toNat⌝ :=
  CoreGeneric.ptsTo_disjoint_protNone
theorem ptsToUninit_disjoint_uninit {a1 a2 : BitVec 64} {n1 n2 : Nat} :
    (ptsToUninit a1 n1 ∗ ptsToUninit a2 n2) ⊢
      ⌜n1 = 0 ∨ n2 = 0 ∨ a1.toNat + n1 ≤ a2.toNat ∨ a2.toNat + n2 ≤ a1.toNat⌝ :=
  CoreGeneric.ptsToUninit_disjoint_uninit
theorem codeAt_disjoint_ptsTo_own {addr : BitVec 64} {q : Qp} {bs1 bs2 : List (BitVec 8)}
    (h1 : 0 < bs1.length) (h2 : 0 < bs2.length) : (codeAt addr bs1 ∗ ptsTo addr (.own q) bs2) ⊢ ⌜False⌝ :=
  CoreGeneric.codeAt_disjoint_ptsTo_own h1 h2
theorem anonRange_drop (addr : BitVec 64) (len : Nat) : anonRange addr len ⊢ |==> emp :=
  CoreGeneric.anonRange_drop addr len
theorem codeAt_disjoint_uninit {addr : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (h1 : 0 < bs.length) (h2 : 0 < n) : (codeAt addr bs ∗ ptsToUninit addr n) ⊢ ⌜False⌝ :=
  CoreGeneric.codeAt_disjoint_uninit h1 h2
theorem codeAt_disjoint_protNone {addr : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (h1 : 0 < bs.length) (h2 : 0 < n) : (codeAt addr bs ∗ protNoneRange addr n) ⊢ ⌜False⌝ :=
  CoreGeneric.codeAt_disjoint_protNone h1 h2
theorem tpidrOwn_agree {dq1 dq2 : Dfrac} {tp1 tp2 : BitVec 64} :
    (tpidrOwn dq1 tp1 ∗ tpidrOwn dq2 tp2) ⊢ ⌜tp1 = tp2⌝ := CoreGeneric.tpidrOwn_agree
theorem fdOwn_agree {fd : BitVec 64} {dq1 dq2 : Dfrac} {e1 e2 : FdEntry} :
    (fdOwn fd dq1 e1 ∗ fdOwn fd dq2 e2) ⊢ ⌜e1 = e2⌝ := CoreGeneric.fdOwn_agree
theorem fsEntries_agree {dq1 dq2 : Dfrac} {e1 e2 : FsPath → Option FsEntry} :
    (fsEntries dq1 e1 ∗ fsEntries dq2 e2) ⊢ ⌜e1 = e2⌝ := CoreGeneric.fsEntries_agree
theorem sigActionsOwn_disjoint {a1 a2 : BitVec 32 → SigAction} :
    (sigActionsOwn a1 ∗ sigActionsOwn a2) ⊢ ⌜False⌝ := CoreGeneric.sigActionsOwn_disjoint
theorem sigAltStackOwn_disjoint {s1 s2 : SigAltStack} :
    (sigAltStackOwn s1 ∗ sigAltStackOwn s2) ⊢ ⌜False⌝ := CoreGeneric.sigAltStackOwn_disjoint
theorem sigMaskOwn_disjoint {m1 m2 : BitVec 64} :
    (sigMaskOwn m1 ∗ sigMaskOwn m2) ⊢ ⌜False⌝ := CoreGeneric.sigMaskOwn_disjoint
theorem sigPendingOwn_disjoint {p1 p2 : BitVec 64} :
    (sigPendingOwn p1 ∗ sigPendingOwn p2) ⊢ ⌜False⌝ := CoreGeneric.sigPendingOwn_disjoint
theorem memPool_false (m : Memory) : memPool m (fun _ => false) = emp :=
  SepProp.ext (CoreGeneric.memPool_false m)
theorem memPool_disjoint (m : Memory) {dom1 dom2 : BitVec 64 → Bool}
    (hdisj : ∀ a, !(dom1 a && dom2 a) = true) :
    memPool m (fun a => dom1 a || dom2 a) = (memPool m dom1 ∗ memPool m dom2) :=
  SepProp.ext (CoreGeneric.memPool_disjoint m hdisj)
theorem memPool_carve (m : Memory) {dom sub : BitVec 64 → Bool}
    (hsub : ∀ a, sub a = true → dom a = true) :
    memPool m dom = (memPool m sub ∗ memPool m (fun a => dom a && !sub a)) :=
  SepProp.ext (CoreGeneric.memPool_carve m hsub)
theorem memPool_range_rx (m : Memory) (addr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length ≤ 2 ^ 64)
    (hrx : ∀ i (hi : i < bs.length),
      m.perm (addr + BitVec.ofNat 64 i) = some Perm.rx ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :
    memPool m (addrRangeDom addr bs.length) = (codeAt addr bs ∗ ptsTo addr .discarded bs) :=
  SepProp.ext (CoreGeneric.memPool_range_rx m addr bs hlen hrx)
theorem memPool_range_ro (m : Memory) (addr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length ≤ 2 ^ 64)
    (hro : ∀ i (hi : i < bs.length),
      m.perm (addr + BitVec.ofNat 64 i) = some Perm.ro ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :
    memPool m (addrRangeDom addr bs.length) = ptsTo addr .discarded bs :=
  SepProp.ext (CoreGeneric.memPool_range_ro m addr bs hlen hro)
theorem memPool_range_rw (m : Memory) (addr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length ≤ 2 ^ 64)
    (hrw : ∀ i (hi : i < bs.length),
      m.perm (addr + BitVec.ofNat 64 i) = some Perm.rw ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :
    memPool m (addrRangeDom addr bs.length) = ptsTo addr .full bs :=
  SepProp.ext (CoreGeneric.memPool_range_rw m addr bs hlen hrw)
theorem stateBaseWorldAt_eq (g : VaGranularity) (s : State) :
    stateBaseWorldAt g s =
      (regsOwn (MachineRegs.ofState s) ∗
       tpidrOwn .full s.tpidrEl0 ∗
       brkOwn s.brkStart s.brk ∗
       physMem s.physMemAvail ∗
       fdCredit (countFreeDynamicFds s.fs) ∗
       vaSlotsAt g (countFreeVaSlotsAt g s.mem) ∗
       sigActionsOwn s.sigActions ∗
       sigAltStackOwn s.sigAltStack ∗
       sigMaskOwn s.sigMask ∗
       sigPendingOwn s.sigPending ∗
       stdoutStream (ProcessOutcome.traceStreamBytes .stdout s.trace) ∗
       stderrStream (ProcessOutcome.traceStreamBytes .stderr s.trace) ∗
       fsEntries .full s.fs.entries ∗
       memPool s.mem (fun _ => true)) :=
  SepProp.ext (CoreGeneric.stateBaseWorldAt_eq g s)
theorem stateBaseWorld_eq (s : State) :
    stateBaseWorld s =
      (regsOwn (MachineRegs.ofState s) ∗
       tpidrOwn .full s.tpidrEl0 ∗
       brkOwn s.brkStart s.brk ∗
       physMem s.physMemAvail ∗
       fdCredit (countFreeDynamicFds s.fs) ∗
       vaSlots (countFreeVaSlots s.mem) ∗
       sigActionsOwn s.sigActions ∗
       sigAltStackOwn s.sigAltStack ∗
       sigMaskOwn s.sigMask ∗
       sigPendingOwn s.sigPending ∗
       stdoutStream (ProcessOutcome.traceStreamBytes .stdout s.trace) ∗
       stderrStream (ProcessOutcome.traceStreamBytes .stderr s.trace) ∗
       fsEntries .full s.fs.entries ∗
       memPool s.mem (fun _ => true)) :=
  SepProp.ext (CoreGeneric.stateBaseWorld_eq s)
theorem fullStateWorldAt_eq (g : VaGranularity) (s : State) :
    fullStateWorldAt g s =
      (stdinStream s.fs.stdin ∗
       fdOwn 1#64 .full stdioOutFdEntry ∗
       fdOwn 2#64 .full stdioOutFdEntry ∗
       stateBaseWorldAt g s) :=
  SepProp.ext (CoreGeneric.fullStateWorldAt_eq g s)
theorem fullStateWorld_eq (s : State) :
    fullStateWorld s =
      (stdinStream s.fs.stdin ∗
       fdOwn 1#64 .full stdioOutFdEntry ∗
       fdOwn 2#64 .full stdioOutFdEntry ∗
       stateBaseWorld s) :=
  SepProp.ext (CoreGeneric.fullStateWorld_eq s)
theorem fullStateWorldInteractiveAt_eq (g : VaGranularity) (s : State) :
    fullStateWorldInteractiveAt g s =
      (stdinInteractive 0 s.fs.stdin s.fs.stdinQueue
        s.fs.stdinKind s.fs.stdoutKind s.fs.stderrKind s.fs.stdioClosed ∗
       channelTrace (stdioChannelTrace s.trace) ∗
       fdOwn 1#64 .full stdioOutFdEntry ∗
       fdOwn 2#64 .full stdioOutFdEntry ∗
       regsOwn (MachineRegs.ofState s) ∗
       tpidrOwn .full s.tpidrEl0 ∗
       brkOwn s.brkStart s.brk ∗
       physMem s.physMemAvail ∗
       fdCredit (countFreeDynamicFds s.fs) ∗
       vaSlotsAt g (countFreeVaSlotsAt g s.mem) ∗
       sigActionsOwn s.sigActions ∗
       sigAltStackOwn s.sigAltStack ∗
       sigMaskOwn s.sigMask ∗
       sigPendingOwn s.sigPending ∗
       fsEntries .full s.fs.entries ∗
       memPool s.mem (fun _ => true)) :=
  SepProp.ext (CoreGeneric.fullStateWorldInteractiveAt_eq g s)
theorem fullStateWorldInteractive_eq (s : State) :
    fullStateWorldInteractive s =
      (stdinInteractive 0 s.fs.stdin s.fs.stdinQueue
        s.fs.stdinKind s.fs.stdoutKind s.fs.stderrKind s.fs.stdioClosed ∗
       channelTrace (stdioChannelTrace s.trace) ∗
       fdOwn 1#64 .full stdioOutFdEntry ∗
       fdOwn 2#64 .full stdioOutFdEntry ∗
       regsOwn (MachineRegs.ofState s) ∗
       tpidrOwn .full s.tpidrEl0 ∗
       brkOwn s.brkStart s.brk ∗
       physMem s.physMemAvail ∗
       fdCredit (countFreeDynamicFds s.fs) ∗
       vaSlots (countFreeVaSlots s.mem) ∗
       sigActionsOwn s.sigActions ∗
       sigAltStackOwn s.sigAltStack ∗
       sigMaskOwn s.sigMask ∗
       sigPendingOwn s.sigPending ∗
       fsEntries .full s.fs.entries ∗
       memPool s.mem (fun _ => true)) :=
  SepProp.ext (CoreGeneric.fullStateWorldInteractive_eq s)

/-! ## Operational Execution Anchor `ExecAt` & CPS Hoare Judgment `Reaches` -/

/-- Continuation-passing operational execution anchor at `pc`. -/
def ExecAt (onExit : ProcessOutcome → Prop) (pc : BitVec 64) : SepProp :=
  ⟨CoreGeneric.ExecAt arm64ModelArch onExit pc⟩

@[simp] private theorem ExecAt_toU (onExit : ProcessOutcome → Prop) (pc : BitVec 64) :
    (ExecAt onExit pc).toU = ExecAtRaw onExit pc :=
  CoreGeneric.ExecAt_toU arm64ModelArch onExit pc

/-- Continuation-passing total-correctness Hoare judgment: starting from `pc` in any machine state
    satisfying `P`, execution under `Program.pureMem` either terminates cleanly satisfying `onExit`
    or reaches some `pc'` satisfying `post pc'` with all framed resources preserved. -/
def Reaches (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (P : SepProp) (post : BitVec 64 → SepProp) : Prop :=
  CoreGeneric.Reaches arm64ModelArch onExit pc P.raw (fun pc' => (post pc').raw)

private theorem Reaches_unseal (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (P : SepProp) (post : BitVec 64 → SepProp) :
    Reaches onExit pc P post = ((P ∗ (∀ₛ pc', post pc' -∗ ExecAt onExit pc')) ⊢ ExecAt onExit pc) :=
  CoreGeneric.Reaches_eq_raw arm64ModelArch onExit pc P.raw (fun pc' => (post pc').raw)

local macro "unseal_exec" : tactic =>
  `(tactic| simp +zetaDelta only [Entails_unseal, emp_toU, pure_toU, sepConj_toU, sepImp_toU, sepAnd_toU, sepOr_toU, sepExists_toU, sepForall_toU, pers_toU, bupd_toU, SepProp.toU_ofU, Dfrac.toIris_full, Dfrac.toIris_discarded, ownGhostSep_toU, ghostExclNat_toU, ghostExclBytes_toU, ghostAgreeBytes_toU, ghostDfracNat_toU, ghostDfracBytes_toU, ghostNatMapAuth_toU, ghostNatMapFrag_toU, ownFragSep_toU, regsOwn_toU, tpidrOwn_toU, ptsTo_toU, ptsToUninit_toU, codeAt_toU, protNoneRange_toU, anonRange_toU, vaSlotsAt_toU, vaSlots_toU, vmaTokenAt_toU, vmaToken_toU, sigActionsOwn_toU, sigAltStackOwn_toU, sigMaskOwn_toU, sigPendingOwn_toU, exclFuel_toU, brkOwn_toU, physMem_toU, fdOwn_toU, fdCredit_toU, stdinStream_toU, stdoutStream_toU, stderrStream_toU, fsEntries_toU, memPool_toU, stateBaseWorldAt_toU, stateBaseWorld_toU, fullStateWorldAt_toU, fullStateWorld_toU, stopAllowed_toU, ExecAt_toU, AtomSep.Reaches_unseal] at *)

namespace ExecAt

theorem bupd {onExit : ProcessOutcome → Prop} {pc : BitVec 64} : (|==> ExecAt onExit pc) ⊢ ExecAt onExit pc :=
  CoreGeneric.ExecAt.bupd (A := arm64ModelArch)
theorem intro_exclFuel {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P : SepProp}
    (h : ∀ k : Nat, (exclFuel k ∗ P) ⊢ ExecAt onExit pc) : P ⊢ ExecAt onExit pc :=
  CoreGeneric.ExecAt.intro_exclFuel (A := arm64ModelArch) h
theorem materialize_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P : SepProp}
    (addr : BitVec 64) (len : Nat)
    (h : ∀ bs : List (BitVec 8), bs.length = len → (ptsTo addr .full bs ∗ P) ⊢ ExecAt onExit pc) :
    (ptsToUninit addr len ∗ P) ⊢ ExecAt onExit pc :=
  CoreGeneric.ExecAt.materialize_uninit (A := arm64ModelArch) addr len h
theorem bupd_left {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P Q : SepProp}
    (hupd : P ⊢ |==> Q) (hexec : Q ⊢ ExecAt onExit pc) : P ⊢ ExecAt onExit pc :=
  CoreGeneric.ExecAt.bupd_left (A := arm64ModelArch) hupd hexec
theorem bupd_in_pre {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P Pre A B : SepProp}
    (hpull : P ⊢ Pre ∗ A) (hupd : A ⊢ |==> B) (hcont : (Pre ∗ B) ⊢ ExecAt onExit pc) : P ⊢ ExecAt onExit pc :=
  CoreGeneric.ExecAt.bupd_in_pre (A := arm64ModelArch) hpull hupd hcont
theorem bupd_in_pre_left {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P Pre A B : SepProp}
    (hpull : P ⊢ A ∗ Pre) (hupd : A ⊢ |==> B) (hcont : (B ∗ Pre) ⊢ ExecAt onExit pc) : P ⊢ ExecAt onExit pc :=
  CoreGeneric.ExecAt.bupd_in_pre_left (A := arm64ModelArch) hpull hupd hcont
theorem bupd_elim {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P : SepProp}
    (h : P ⊢ ExecAt onExit pc) : (|==> P) ⊢ ExecAt onExit pc := CoreGeneric.ExecAt.bupd_elim (A := arm64ModelArch) h
theorem bupd_elim_pre {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp}
    (h : (P ∗ R) ⊢ ExecAt onExit pc) : ((|==> P) ∗ R) ⊢ ExecAt onExit pc := CoreGeneric.ExecAt.bupd_elim_pre (A := arm64ModelArch) h
theorem bupd_elim_pre_right {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {R P : SepProp}
    (h : (R ∗ P) ⊢ ExecAt onExit pc) : (R ∗ (|==> P)) ⊢ ExecAt onExit pc := CoreGeneric.ExecAt.bupd_elim_pre_right (A := arm64ModelArch) h
theorem mono {onExit1 onExit2 : ProcessOutcome → Prop} (himp : ∀ out, onExit1 out → onExit2 out) (pc : BitVec 64) :
    ExecAt onExit1 pc ⊢ ExecAt onExit2 pc := CoreGeneric.ExecAt.mono (A := arm64ModelArch) himp pc
theorem pure_left {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {φ : Prop} {P : SepProp}
    (h : φ → (P ⊢ ExecAt onExit pc)) : (⌜φ⌝ ∗ P) ⊢ ExecAt onExit pc := CoreGeneric.ExecAt.pure_left (A := arm64ModelArch) h
theorem exists_left {α : Sort _} {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {Φ : α → SepProp}
    (h : ∀ x, Φ x ⊢ ExecAt onExit pc) : (∃ₛ x, Φ x) ⊢ ExecAt onExit pc := CoreGeneric.ExecAt.exists_left (A := arm64ModelArch) h
theorem frame_drop {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P : SepProp} (R : SepProp)
    (h : P ⊢ ExecAt onExit pc) : (P ∗ R) ⊢ ExecAt onExit pc := CoreGeneric.ExecAt.frame_drop (A := arm64ModelArch) R.raw h

/-- `SYS_exit` (`93`) and `SYS_exit_group` (`94`) terminate execution immediately with
    `exitCode = rb.x0`. -/
theorem step_sys_exit {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {rb : MachineRegs}
    {outBytes errBytes : List (BitVec 8)} {dq : Dfrac} {entries : FsPath → Option FsEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_EXIT ∨ rb.x8 = SYS_EXIT_GROUP)
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := rb.x0 &&& 0xff#64, signal := none, stdout := outBytes, stderr := errBytes, fs := fs }) :
    (codeAt pc (leBytes32 svc0InstrWord) ∗
     regsOwn rb ∗
     stdoutStream outBytes ∗
     stderrStream errBytes ∗
     fsEntries dq entries) ⊢ ExecAt onExit pc := by
  try (unseal_exec)
  first | done | exact (AtomSep.step_sys_exit halign hnr hexit)

/-- `SYS_tkill` (`130`) sending unblocked `SIGABRT` (`6`) under `SIG_DFL` terminates immediately
    with `.Signaled 6#7` (`exitCode = 134#64`, `signal = some 6`). -/
theorem step_sys_tkill_sigabrt_deliver {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {acts : BitVec 32 → SigAction} {mask : BitVec 64}
    {outBytes errBytes : List (BitVec 8)} {dq : Dfrac} {entries : FsPath → Option FsEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_TKILL)
    (htid : rb.x0.truncate 32 = 1#32)
    (hsig : rb.x1.truncate 32 = LINUX_SIGABRT)
    (hdfl : (acts LINUX_SIGABRT).handler = SIG_DFL)
    (hunblk : (mask &&& SIGABRT_BIT) = 0#64)
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := 134#64, signal := some 6, stdout := outBytes, stderr := errBytes, fs := fs }) :
    (codeAt pc (leBytes32 svc0InstrWord) ∗
     regsOwn rb ∗
     sigActionsOwn acts ∗
     sigMaskOwn mask ∗
     stdoutStream outBytes ∗
     stderrStream errBytes ∗
     fsEntries dq entries) ⊢ ExecAt onExit pc := by
  try (unseal_exec)
  first | done | exact (AtomSep.step_sys_tkill_sigabrt_deliver (dq := dq.toIris) halign (Or.inl ⟨hnr, htid, hsig⟩)
    hdfl hunblk hexit)

/-- `SYS_rt_sigprocmask` (`135`, `oldset = 0`) unblocking a pending `SIGABRT` under `SIG_DFL`
    terminates immediately with `.Signaled 6#7`. -/
theorem step_sys_rt_sigprocmask_deliver_sigabrt {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dqSet dqFs : Dfrac} {setBs : List (BitVec 8)}
    {acts : BitVec 32 → SigAction} {mask pend : BitVec 64}
    {outBytes errBytes : List (BitVec 8)} {entries : FsPath → Option FsEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGPROCMASK)
    (hhow : ValidRtSigprocmaskHow (rb.x0.truncate 32))
    (hset_ne : rb.x1 ≠ 0#64)
    (hset_len : setBs.length = 8)
    (hold : rb.x2 = 0#64)
    (hsz : rb.x3 = 8#64)
    (hdeliv : (pend &&& ~~~evalRtSigprocmaskUpdate (rb.x0.truncate 32) mask setBs) = SIGABRT_BIT)
    (hdfl : (acts LINUX_SIGABRT).handler = SIG_DFL)
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := 134#64, signal := some 6, stdout := outBytes, stderr := errBytes, fs := fs }) :
    (codeAt pc (leBytes32 svc0InstrWord) ∗
     regsOwn rb ∗
     ptsTo rb.x1 dqSet setBs ∗
     sigActionsOwn acts ∗
     sigMaskOwn mask ∗
     sigPendingOwn pend ∗
     stdoutStream outBytes ∗
     stderrStream errBytes ∗
     fsEntries dqFs entries) ⊢ ExecAt onExit pc := by
  try (unseal_exec)
  first | done | exact (AtomSep.step_sys_rt_sigprocmask_deliver_sigabrt (dqSet := dqSet.toIris) (dqFs := dqFs.toIris)
    halign hnr hhow hset_ne hset_len hold hsz hdeliv hdfl hexit)

/-- `SYS_rt_sigprocmask` (`135`, `oldset ≠ 0`) unblocking a pending `SIGABRT` under `SIG_DFL`
    writes `leBytes64 mask` and terminates immediately with `.Signaled 6#7`. -/
theorem step_sys_rt_sigprocmask_deliver_sigabrt_old {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dqSet dqFs : Dfrac} {setBs : List (BitVec 8)}
    {acts : BitVec 32 → SigAction} {mask pend : BitVec 64}
    {outBytes errBytes : List (BitVec 8)} {entries : FsPath → Option FsEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGPROCMASK)
    (hhow : ValidRtSigprocmaskHow (rb.x0.truncate 32))
    (hset_ne : rb.x1 ≠ 0#64)
    (hset_len : setBs.length = 8)
    (hold_ne : rb.x2 ≠ 0#64)
    (hsz : rb.x3 = 8#64)
    (hdeliv : (pend &&& ~~~evalRtSigprocmaskUpdate (rb.x0.truncate 32) mask setBs) = SIGABRT_BIT)
    (hdfl : (acts LINUX_SIGABRT).handler = SIG_DFL)
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := 134#64, signal := some 6, stdout := outBytes, stderr := errBytes, fs := fs }) :
    (codeAt pc (leBytes32 svc0InstrWord) ∗
     regsOwn rb ∗
     ptsTo rb.x1 dqSet setBs ∗
     ptsToUninit rb.x2 8 ∗
     sigActionsOwn acts ∗
     sigMaskOwn mask ∗
     sigPendingOwn pend ∗
     stdoutStream outBytes ∗
     stderrStream errBytes ∗
     fsEntries dqFs entries) ⊢ ExecAt onExit pc := by
  try (unseal_exec)
  first | done | exact (AtomSep.step_sys_rt_sigprocmask_deliver_sigabrt_old (dqSet := dqSet.toIris) (dqFs := dqFs.toIris)
    halign hnr hhow hset_ne hset_len hold_ne hsz hdeliv hdfl hexit)

theorem stop_here {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {onStop : State → Prop}
    (hstop : ∀ u : State, u.status = .Running → u.pc = pc → onStop u) :
    stopAllowed onStop ⊢ ExecAt onExit pc := CoreGeneric.ExecAt.stop_here (A := arm64ModelArch) hstop
theorem stop_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {onStop : State → Prop} {rb : MachineRegs}
    (hstop : ∀ u : State, u.status = .Running → u.pc = pc → MachineRegs.ofState u = rb → onStop u) :
    (stopAllowed onStop ∗ regsOwn rb) ⊢ ExecAt onExit pc := CoreGeneric.ExecAt.stop_regs (A := arm64ModelArch) hstop
theorem stop_ptsTo {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {onStop : State → Prop} {rb : MachineRegs}
    {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hstop : ∀ u : State, u.status = .Running → u.pc = pc →
      MachineRegs.ofState u = rb → u.mem.readBytes ptr bs.length = bs → onStop u) :
    (stopAllowed onStop ∗ regsOwn rb ∗ ptsTo ptr dq bs) ⊢ ExecAt onExit pc :=
  CoreGeneric.ExecAt.stop_ptsTo (A := arm64ModelArch) hstop
theorem stop_ptsTo2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {onStop : State → Prop} {rb : MachineRegs}
    {ptr1 : BitVec 64} {dq1 : Dfrac} {bs1 : List (BitVec 8)}
    {ptr2 : BitVec 64} {dq2 : Dfrac} {bs2 : List (BitVec 8)}
    (hstop : ∀ u : State, u.status = .Running → u.pc = pc →
      MachineRegs.ofState u = rb → u.mem.readBytes ptr1 bs1.length = bs1 →
      u.mem.readBytes ptr2 bs2.length = bs2 → onStop u) :
    (stopAllowed onStop ∗ regsOwn rb ∗ ptsTo ptr1 dq1 bs1 ∗ ptsTo ptr2 dq2 bs2) ⊢ ExecAt onExit pc :=
  CoreGeneric.ExecAt.stop_ptsTo2 (A := arm64ModelArch) hstop
theorem stop_interactive_exit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {onStop : State → Prop} {rb : MachineRegs} {word : BitVec 32}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3}
    {allBytes : Option (List (BitVec 8))}
    {evs : List StdioChannelEvent} {dq : Dfrac} {entries : FsPath → Option FsEntry}
    (hstop : ∀ u : State, u.status = .Running → u.pc = pc →
      MachineRegs.ofState u = rb →
      u.mem.canExec pc 4 = true →
      u.mem.read32 pc = word →
      u.fs.unreadStdin = avail ++ queue.flatten →
      stdioChannelTrace u.trace = evs →
      u.fs.entries = entries →
      onStop u) :
    (stopAllowed onStop ∗ regsOwn rb ∗ codeAt pc (leBytes32 word) ∗
      stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗
      channelTrace evs ∗ fsEntries dq entries) ⊢ ExecAt onExit pc :=
  CoreGeneric.ExecAt.stop_interactive_exit (A := arm64ModelArch) hstop
theorem stop_diverge_loop_here {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {pc_entry pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {P_entry : SepProp} [hp : SepNoStop P_entry] {Inv Mid : Nat → SepProp}
    (hEntry : Reaches (fun _ => False) pc_entry P_entry (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv 0))
    (hMid : ∀ r, Reaches (fun _ => False) pc_hdr (Inv r) (fun pc => ⌜pc = pc_mid r⌝ ∗ Mid r))
    (hBack : ∀ r, Reaches (fun _ => False) (pc_mid r) (Mid r) (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv (r + 1)))
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (hstop : ∀ u : State, u.status = .Running → u.pc = pc_entry →
      (∀ sf, Steps Program.pureMem u sf → sf.status = .Running) → onStop u) :
    (stopAllowed onStop ∗ P_entry) ⊢ ExecAt onExit pc_entry :=
  CoreGeneric.ExecAt.stop_diverge_loop_here (A := arm64ModelArch)
    (hp := ⟨hp.noStop⟩) (Inv := fun r => (Inv r).raw) (Mid := fun r => (Mid r).raw) hEntry hMid hBack hne hstop
theorem stop_diverge_loop_regs {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {pc_entry pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {P_entry : SepProp} [hp : SepNoStop P_entry] {Inv Mid : Nat → SepProp} {rb : MachineRegs}
    (hobs : P_entry ⊢ regsOwn rb)
    (hEntry : Reaches (fun _ => False) pc_entry P_entry (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv 0))
    (hMid : ∀ r, Reaches (fun _ => False) pc_hdr (Inv r) (fun pc => ⌜pc = pc_mid r⌝ ∗ Mid r))
    (hBack : ∀ r, Reaches (fun _ => False) (pc_mid r) (Mid r) (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv (r + 1)))
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (hstop : ∀ u : State, u.status = .Running → u.pc = pc_entry → MachineRegs.ofState u = rb →
      (∀ sf, Steps Program.pureMem u sf → sf.status = .Running) → onStop u) :
    (stopAllowed onStop ∗ P_entry) ⊢ ExecAt onExit pc_entry :=
  CoreGeneric.ExecAt.stop_diverge_loop_regs (A := arm64ModelArch)
    (hp := ⟨hp.noStop⟩) (Inv := fun r => (Inv r).raw) (Mid := fun r => (Mid r).raw) hobs hEntry hMid hBack hne hstop
theorem stop_diverge_loop {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {pc_entry pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {P_entry : SepProp} [hp : SepNoStop P_entry] {Inv Mid : Nat → SepProp}
    {rb : MachineRegs} {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hobs : P_entry ⊢ regsOwn rb ∗ ptsTo ptr dq bs)
    (hEntry : Reaches (fun _ => False) pc_entry P_entry (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv 0))
    (hMid : ∀ r, Reaches (fun _ => False) pc_hdr (Inv r) (fun pc => ⌜pc = pc_mid r⌝ ∗ Mid r))
    (hBack : ∀ r, Reaches (fun _ => False) (pc_mid r) (Mid r) (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv (r + 1)))
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (hstop : ∀ u : State, u.status = .Running → u.pc = pc_entry →
      MachineRegs.ofState u = rb → u.mem.readBytes ptr bs.length = bs →
      (∀ sf, Steps Program.pureMem u sf → sf.status = .Running) → onStop u) :
    (stopAllowed onStop ∗ P_entry) ⊢ ExecAt onExit pc_entry :=
  CoreGeneric.ExecAt.stop_diverge_loop (A := arm64ModelArch)
    (hp := ⟨hp.noStop⟩) (Inv := fun r => (Inv r).raw) (Mid := fun r => (Mid r).raw) hobs hEntry hMid hBack hne hstop
theorem stop_diverge_loop_ptsTo2 {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {pc_entry pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {P_entry : SepProp} [hp : SepNoStop P_entry] {Inv Mid : Nat → SepProp}
    {rb : MachineRegs} {ptr1 : BitVec 64} {dq1 : Dfrac} {bs1 : List (BitVec 8)}
    {ptr2 : BitVec 64} {dq2 : Dfrac} {bs2 : List (BitVec 8)}
    (hobs : P_entry ⊢ regsOwn rb ∗ ptsTo ptr1 dq1 bs1 ∗ ptsTo ptr2 dq2 bs2)
    (hEntry : Reaches (fun _ => False) pc_entry P_entry (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv 0))
    (hMid : ∀ r, Reaches (fun _ => False) pc_hdr (Inv r) (fun pc => ⌜pc = pc_mid r⌝ ∗ Mid r))
    (hBack : ∀ r, Reaches (fun _ => False) (pc_mid r) (Mid r) (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv (r + 1)))
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (hstop : ∀ u : State, u.status = .Running → u.pc = pc_entry →
      MachineRegs.ofState u = rb → u.mem.readBytes ptr1 bs1.length = bs1 →
      u.mem.readBytes ptr2 bs2.length = bs2 →
      (∀ sf, Steps Program.pureMem u sf → sf.status = .Running) → onStop u) :
    (stopAllowed onStop ∗ P_entry) ⊢ ExecAt onExit pc_entry :=
  CoreGeneric.ExecAt.stop_diverge_loop_ptsTo2 (A := arm64ModelArch)
    (hp := ⟨hp.noStop⟩) (Inv := fun r => (Inv r).raw) (Mid := fun r => (Mid r).raw) hobs hEntry hMid hBack hne hstop
theorem stop_diverge_loop_step {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {pc_entry pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {P_entry : SepProp} [hp : SepNoStop P_entry] {Inv Mid : Nat → SepProp}
    (hEntry : Reaches (fun _ => False) pc_entry P_entry (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv 0))
    (hMid : ∀ r, Reaches (fun _ => False) pc_hdr (Inv r) (fun pc => ⌜pc = pc_mid r⌝ ∗ Mid r))
    (hBack : ∀ r, Reaches (fun _ => False) (pc_mid r) (Mid r) (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv (r + 1)))
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (hstop : ∀ u : State, u.status = .Running → u.pc = pc_entry →
      (∀ sf, Steps Program.pureMem u sf → sf.status = .Running ∧ ∃ sf', Step Program.pureMem sf sf') → onStop u) :
    (stopAllowed onStop ∗ P_entry) ⊢ ExecAt onExit pc_entry :=
  CoreGeneric.ExecAt.stop_diverge_loop_step (A := arm64ModelArch)
    (hp := ⟨hp.noStop⟩) (Inv := fun r => (Inv r).raw) (Mid := fun r => (Mid r).raw) hEntry hMid hBack hne hstop

end ExecAt

namespace Reaches

theorem iff_execAt {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P : SepProp} {post : BitVec 64 → SepProp} :
    Reaches onExit pc P post ↔ ((P ∗ (∀ₛ pc', post pc' -∗ ExecAt onExit pc')) ⊢ ExecAt onExit pc) :=
  CoreGeneric.Reaches.iff_execAt (A := arm64ModelArch)
theorem refl (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (P : SepProp) :
    Reaches onExit pc P (fun pc' => ⌜pc' = pc⌝ ∗ P) := CoreGeneric.Reaches.refl (A := arm64ModelArch) onExit pc P.raw
theorem refl_post (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (post : BitVec 64 → SepProp) :
    Reaches onExit pc (post pc) post := CoreGeneric.Reaches.refl_post (A := arm64ModelArch) onExit pc (fun pc' => (post pc').raw)
theorem conseq {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P P' : SepProp} {post post' : BitVec 64 → SepProp}
    (hpre : P ⊢ P') (hpost : ∀ pc', post' pc' ⊢ post pc') (h : Reaches onExit pc P' post') : Reaches onExit pc P post :=
  CoreGeneric.Reaches.conseq (A := arm64ModelArch) hpre hpost h
theorem mono_pre {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P P' : SepProp} {post : BitVec 64 → SepProp}
    (hpre : P ⊢ P') (h : Reaches onExit pc P' post) : Reaches onExit pc P post := CoreGeneric.Reaches.mono_pre (A := arm64ModelArch) hpre h
theorem mono_post {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P : SepProp} {post post' : BitVec 64 → SepProp}
    (hpost : ∀ pc', post' pc' ⊢ post pc') (h : Reaches onExit pc P post') : Reaches onExit pc P post :=
  CoreGeneric.Reaches.mono_post (A := arm64ModelArch) hpost h
theorem frame {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P : SepProp} {post : BitVec 64 → SepProp}
    (R : SepProp) (h : Reaches onExit pc P post) : Reaches onExit pc (P ∗ R) (fun pc' => post pc' ∗ R) :=
  CoreGeneric.Reaches.frame (A := arm64ModelArch) R.raw h
theorem frame_left {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P : SepProp} {post : BitVec 64 → SepProp}
    (L : SepProp) (h : Reaches onExit pc P post) : Reaches onExit pc (L ∗ P) (fun pc' => L ∗ post pc') :=
  CoreGeneric.Reaches.frame_left (A := arm64ModelArch) L.raw h
theorem trans {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P : SepProp} {mid post : BitVec 64 → SepProp}
    (h1 : Reaches onExit pc P mid) (h2 : ∀ pc1, Reaches onExit pc1 (mid pc1) post) : Reaches onExit pc P post :=
  CoreGeneric.Reaches.trans (A := arm64ModelArch) h1 h2
theorem bind {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P : SepProp} {mid post : BitVec 64 → SepProp}
    (h1 : Reaches onExit pc P mid) (h2 : ∀ pc1, Reaches onExit pc1 (mid pc1) post) : Reaches onExit pc P post :=
  CoreGeneric.Reaches.bind (A := arm64ModelArch) h1 h2
theorem pure_left {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {φ : Prop} {P : SepProp}
    {post : BitVec 64 → SepProp} (h : φ → Reaches onExit pc P post) : Reaches onExit pc (⌜φ⌝ ∗ P) post :=
  CoreGeneric.Reaches.pure_left (A := arm64ModelArch) h
theorem assert_pure {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {φ : Prop} {P : SepProp}
    {post : BitVec 64 → SepProp} (hφ : P ⊢ ⌜φ⌝) (h : φ → Reaches onExit pc P post) : Reaches onExit pc P post :=
  CoreGeneric.Reaches.assert_pure (A := arm64ModelArch) hφ h
theorem exists_left {α : Sort _} {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {Φ : α → SepProp}
    {post : BitVec 64 → SepProp} (h : ∀ x, Reaches onExit pc (Φ x) post) : Reaches onExit pc (∃ₛ x, Φ x) post :=
  CoreGeneric.Reaches.exists_left (A := arm64ModelArch) h
theorem false_left (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (post : BitVec 64 → SepProp) :
    Reaches onExit pc ⌜False⌝ post := CoreGeneric.Reaches.false_left (A := arm64ModelArch) onExit pc (fun pc' => (post pc').raw)
theorem dupl_pers {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {C P : SepProp} [hc : SepPersistent C]
    {post : BitVec 64 → SepProp} (h : Reaches onExit pc (C ∗ C ∗ P) post) : Reaches onExit pc (C ∗ P) post :=
  @CoreGeneric.Reaches.dupl_pers _ _ _ arm64ModelArch _ _ C.raw P.raw ⟨hc.persistent⟩ _ h
theorem bupd_left {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P Q : SepProp} {post : BitVec 64 → SepProp}
    (hupd : P ⊢ |==> Q) (h : Reaches onExit pc Q post) : Reaches onExit pc P post := CoreGeneric.Reaches.bupd_left (A := arm64ModelArch) hupd h
theorem bupd_in_pre {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P Pre A B : SepProp}
    {post : BitVec 64 → SepProp} (hpull : P ⊢ Pre ∗ A) (hupd : A ⊢ |==> B) (hcont : Reaches onExit pc (Pre ∗ B) post) :
    Reaches onExit pc P post := CoreGeneric.Reaches.bupd_in_pre (A := arm64ModelArch) hpull hupd hcont
theorem bupd_in_pre_left {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P Pre A B : SepProp}
    {post : BitVec 64 → SepProp} (hpull : P ⊢ A ∗ Pre) (hupd : A ⊢ |==> B) (hcont : Reaches onExit pc (B ∗ Pre) post) :
    Reaches onExit pc P post := CoreGeneric.Reaches.bupd_in_pre_left (A := arm64ModelArch) hpull hupd hcont
theorem bupd_elim {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc P post) : Reaches onExit pc (|==> P) post := CoreGeneric.Reaches.bupd_elim (A := arm64ModelArch) h
theorem bupd_elim_pre {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc (P ∗ R) post) : Reaches onExit pc ((|==> P) ∗ R) post := CoreGeneric.Reaches.bupd_elim_pre (A := arm64ModelArch) h
theorem bupd_elim_pre_right {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {R P : SepProp}
    {post : BitVec 64 → SepProp} (h : Reaches onExit pc (R ∗ P) post) : Reaches onExit pc (R ∗ (|==> P)) post :=
  CoreGeneric.Reaches.bupd_elim_pre_right (A := arm64ModelArch) h
theorem materialize_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {R : SepProp}
    {post : BitVec 64 → SepProp} (addr : BitVec 64) (len : Nat)
    (h : ∀ bs : List (BitVec 8), bs.length = len → Reaches onExit pc (ptsTo addr .full bs ∗ R) post) :
    Reaches onExit pc (ptsToUninit addr len ∗ R) post := CoreGeneric.Reaches.materialize_uninit (A := arm64ModelArch) addr len h
theorem bupd_post {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc P (fun pc' => |==> post pc')) : Reaches onExit pc P post := CoreGeneric.Reaches.bupd_post (A := arm64ModelArch) h
theorem of_execAt {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P : SepProp} (post : BitVec 64 → SepProp)
    (h : P ⊢ ExecAt onExit pc) : Reaches onExit pc P post := CoreGeneric.Reaches.of_execAt (A := arm64ModelArch) (fun pc' => (post pc').raw) h
theorem vaSlots_le_or_oom {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {k : Nat} {P : SepProp} {post : BitVec 64 → SepProp}
    (hStrict : k ≤ VaGranularity.gib64.numSlots → Reaches onExit pc (vaSlots k ∗ P) post)
    (hOom : Reaches onExit pc (oomAllowed ∗ vaSlots k ∗ P) post) :
    Reaches onExit pc (vaSlots k ∗ P) post :=
  CoreGeneric.Reaches.vaSlots_le_or_oom (A := arm64ModelArch) hStrict hOom
theorem to_execAt {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P : SepProp} {post : BitVec 64 → SepProp}
    (h : Reaches onExit pc P post) (hcont : ∀ pc', post pc' ⊢ ExecAt onExit pc') : P ⊢ ExecAt onExit pc :=
  CoreGeneric.Reaches.to_execAt (A := arm64ModelArch) h hcont
theorem loop_wf {α : Type _} {r : α → α → Prop} (hwf : WellFounded r)
    {onExit : ProcessOutcome → Prop} {inv : α → BitVec 64 → SepProp} {post : BitVec 64 → SepProp}
    (hstep : ∀ a pc, Reaches onExit pc (inv a pc) (fun pc' => post pc' ∨ₛ ∃ₛ a', ⌜r a' a⌝ ∗ inv a' pc'))
    (a0 : α) (pc0 : BitVec 64) : Reaches onExit pc0 (inv a0 pc0) post :=
  CoreGeneric.Reaches.loop_wf (A := arm64ModelArch) hwf (inv := fun a pc => (inv a pc).raw) (post := fun pc => (post pc).raw) hstep a0 pc0
theorem loop {α : Type _} (measure : α → Nat)
    {onExit : ProcessOutcome → Prop} {inv : α → BitVec 64 → SepProp} {post : BitVec 64 → SepProp}
    (hstep : ∀ a pc, Reaches onExit pc (inv a pc) (fun pc' => post pc' ∨ₛ ∃ₛ a', ⌜measure a' < measure a⌝ ∗ inv a' pc'))
    (a0 : α) (pc0 : BitVec 64) : Reaches onExit pc0 (inv a0 pc0) post :=
  CoreGeneric.Reaches.loop (A := arm64ModelArch) measure (inv := fun a pc => (inv a pc).raw) (post := fun pc => (post pc).raw) hstep a0 pc0
theorem stop_here {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {onStop : State → Prop}
    (post : BitVec 64 → SepProp) (hstop : ∀ u : State, u.status = .Running → u.pc = pc → onStop u) :
    Reaches onExit pc (stopAllowed onStop) post :=
  CoreGeneric.Reaches.stop_here (A := arm64ModelArch) (fun pc' => (post pc').raw) hstop
theorem stop_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {onStop : State → Prop} {rb : MachineRegs}
    (post : BitVec 64 → SepProp)
    (hstop : ∀ u : State, u.status = .Running → u.pc = pc → MachineRegs.ofState u = rb → onStop u) :
    Reaches onExit pc (stopAllowed onStop ∗ regsOwn rb) post :=
  CoreGeneric.Reaches.stop_regs (A := arm64ModelArch) (fun pc' => (post pc').raw) hstop
theorem stop_ptsTo {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {onStop : State → Prop} {rb : MachineRegs}
    {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} (post : BitVec 64 → SepProp)
    (hstop : ∀ u : State, u.status = .Running → u.pc = pc →
      MachineRegs.ofState u = rb → u.mem.readBytes ptr bs.length = bs → onStop u) :
    Reaches onExit pc (stopAllowed onStop ∗ regsOwn rb ∗ ptsTo ptr dq bs) post :=
  CoreGeneric.Reaches.stop_ptsTo (A := arm64ModelArch) (fun pc' => (post pc').raw) hstop
theorem stop_ptsTo2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {onStop : State → Prop} {rb : MachineRegs}
    {ptr1 : BitVec 64} {dq1 : Dfrac} {bs1 : List (BitVec 8)}
    {ptr2 : BitVec 64} {dq2 : Dfrac} {bs2 : List (BitVec 8)} (post : BitVec 64 → SepProp)
    (hstop : ∀ u : State, u.status = .Running → u.pc = pc → MachineRegs.ofState u = rb →
      u.mem.readBytes ptr1 bs1.length = bs1 → u.mem.readBytes ptr2 bs2.length = bs2 → onStop u) :
    Reaches onExit pc (stopAllowed onStop ∗ regsOwn rb ∗ ptsTo ptr1 dq1 bs1 ∗ ptsTo ptr2 dq2 bs2) post :=
  CoreGeneric.Reaches.stop_ptsTo2 (A := arm64ModelArch) (fun pc' => (post pc').raw) hstop
theorem stop_interactive_exit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {onStop : State → Prop} {rb : MachineRegs} {word : BitVec 32}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3}
    {allBytes : Option (List (BitVec 8))}
    {evs : List StdioChannelEvent} {dq : Dfrac} {entries : FsPath → Option FsEntry}
    (post : BitVec 64 → SepProp)
    (hstop : ∀ u : State, u.status = .Running → u.pc = pc →
      MachineRegs.ofState u = rb →
      u.mem.canExec pc 4 = true →
      u.mem.read32 pc = word →
      u.fs.unreadStdin = avail ++ queue.flatten →
      stdioChannelTrace u.trace = evs →
      u.fs.entries = entries →
      onStop u) :
    Reaches onExit pc
      (stopAllowed onStop ∗ regsOwn rb ∗ codeAt pc (leBytes32 word) ∗
        stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗
        channelTrace evs ∗ fsEntries dq entries) post :=
  CoreGeneric.Reaches.stop_interactive_exit (A := arm64ModelArch) (fun pc' => (post pc').raw) hstop
theorem stop_diverge_loop_here {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {pc_entry pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {P_entry : SepProp} [hp : SepNoStop P_entry] {Inv Mid : Nat → SepProp} (post : BitVec 64 → SepProp)
    (hEntry : Reaches (fun _ => False) pc_entry P_entry (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv 0))
    (hMid : ∀ r, Reaches (fun _ => False) pc_hdr (Inv r) (fun pc => ⌜pc = pc_mid r⌝ ∗ Mid r))
    (hBack : ∀ r, Reaches (fun _ => False) (pc_mid r) (Mid r) (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv (r + 1)))
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (hstop : ∀ u : State, u.status = .Running → u.pc = pc_entry →
      (∀ sf, Steps Program.pureMem u sf → sf.status = .Running) → onStop u) :
    Reaches onExit pc_entry (stopAllowed onStop ∗ P_entry) post :=
  of_execAt post (ExecAt.stop_diverge_loop_here hEntry hMid hBack hne hstop)
theorem stop_diverge_loop_step {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {pc_entry pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {P_entry : SepProp} [hp : SepNoStop P_entry] {Inv Mid : Nat → SepProp} (post : BitVec 64 → SepProp)
    (hEntry : Reaches (fun _ => False) pc_entry P_entry (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv 0))
    (hMid : ∀ r, Reaches (fun _ => False) pc_hdr (Inv r) (fun pc => ⌜pc = pc_mid r⌝ ∗ Mid r))
    (hBack : ∀ r, Reaches (fun _ => False) (pc_mid r) (Mid r) (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv (r + 1)))
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (hstop : ∀ u : State, u.status = .Running → u.pc = pc_entry →
      (∀ sf, Steps Program.pureMem u sf → sf.status = .Running ∧ ∃ sf', Step Program.pureMem sf sf') → onStop u) :
    Reaches onExit pc_entry (stopAllowed onStop ∗ P_entry) post :=
  of_execAt post (ExecAt.stop_diverge_loop_step hEntry hMid hBack hne hstop)
theorem stop_diverge_loop_regs {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {pc_entry pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {P_entry : SepProp} [hp : SepNoStop P_entry] {Inv Mid : Nat → SepProp} {rb : MachineRegs}
    (post : BitVec 64 → SepProp) (hobs : P_entry ⊢ regsOwn rb)
    (hEntry : Reaches (fun _ => False) pc_entry P_entry (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv 0))
    (hMid : ∀ r, Reaches (fun _ => False) pc_hdr (Inv r) (fun pc => ⌜pc = pc_mid r⌝ ∗ Mid r))
    (hBack : ∀ r, Reaches (fun _ => False) (pc_mid r) (Mid r) (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv (r + 1)))
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (hstop : ∀ u : State, u.status = .Running → u.pc = pc_entry → MachineRegs.ofState u = rb →
      (∀ sf, Steps Program.pureMem u sf → sf.status = .Running) → onStop u) :
    Reaches onExit pc_entry (stopAllowed onStop ∗ P_entry) post :=
  of_execAt post (ExecAt.stop_diverge_loop_regs hobs hEntry hMid hBack hne hstop)
theorem stop_diverge_loop {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {pc_entry pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {P_entry : SepProp} [hp : SepNoStop P_entry] {Inv Mid : Nat → SepProp}
    {rb : MachineRegs} {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (post : BitVec 64 → SepProp) (hobs : P_entry ⊢ regsOwn rb ∗ ptsTo ptr dq bs)
    (hEntry : Reaches (fun _ => False) pc_entry P_entry (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv 0))
    (hMid : ∀ r, Reaches (fun _ => False) pc_hdr (Inv r) (fun pc => ⌜pc = pc_mid r⌝ ∗ Mid r))
    (hBack : ∀ r, Reaches (fun _ => False) (pc_mid r) (Mid r) (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv (r + 1)))
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (hstop : ∀ u : State, u.status = .Running → u.pc = pc_entry →
      MachineRegs.ofState u = rb → u.mem.readBytes ptr bs.length = bs →
      (∀ sf, Steps Program.pureMem u sf → sf.status = .Running) → onStop u) :
    Reaches onExit pc_entry (stopAllowed onStop ∗ P_entry) post :=
  of_execAt post (ExecAt.stop_diverge_loop hobs hEntry hMid hBack hne hstop)
theorem stop_diverge_loop_ptsTo2 {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {pc_entry pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {P_entry : SepProp} [hp : SepNoStop P_entry] {Inv Mid : Nat → SepProp}
    {rb : MachineRegs} {ptr1 : BitVec 64} {dq1 : Dfrac} {bs1 : List (BitVec 8)}
    {ptr2 : BitVec 64} {dq2 : Dfrac} {bs2 : List (BitVec 8)}
    (post : BitVec 64 → SepProp) (hobs : P_entry ⊢ regsOwn rb ∗ ptsTo ptr1 dq1 bs1 ∗ ptsTo ptr2 dq2 bs2)
    (hEntry : Reaches (fun _ => False) pc_entry P_entry (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv 0))
    (hMid : ∀ r, Reaches (fun _ => False) pc_hdr (Inv r) (fun pc => ⌜pc = pc_mid r⌝ ∗ Mid r))
    (hBack : ∀ r, Reaches (fun _ => False) (pc_mid r) (Mid r) (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv (r + 1)))
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (hstop : ∀ u : State, u.status = .Running → u.pc = pc_entry →
      MachineRegs.ofState u = rb → u.mem.readBytes ptr1 bs1.length = bs1 →
      u.mem.readBytes ptr2 bs2.length = bs2 →
      (∀ sf, Steps Program.pureMem u sf → sf.status = .Running) → onStop u) :
    Reaches onExit pc_entry (stopAllowed onStop ∗ P_entry) post :=
  of_execAt post (ExecAt.stop_diverge_loop_ptsTo2 hobs hEntry hMid hBack hne hstop)
theorem partial_loop_here
    {onExit : ProcessOutcome → Prop} {onStop : State → Prop} {pc_hdr pc_mid : BitVec 64}
    {Inv Mid : SepProp} {post : BitVec 64 → SepProp} (hne : pc_mid ≠ pc_hdr)
    (hMid : Reaches onExit pc_hdr Inv (fun pc => (⌜pc = pc_mid⌝ ∗ Mid) ∨ₛ post pc))
    (hBack : Reaches onExit pc_mid Mid (fun pc => (⌜pc = pc_hdr⌝ ∗ Inv) ∨ₛ post pc))
    (hstop_elim : ∀ u : State, u.status = .Running → onStop u → ProcessPartialRunsTo Program.pureMem u onExit (fun _ => False))
    (hstop_intro : ∀ u : State, u.status = .Running → u.pc = pc_hdr → ProcessPartialRunsTo Program.pureMem u onExit (fun _ => False) → onStop u) :
    Reaches onExit pc_hdr (stopAllowed onStop ∗ Inv) post :=
  CoreGeneric.Reaches.partial_loop_here (A := arm64ModelArch) hne hMid hBack hstop_elim hstop_intro
theorem partial_loop_here_multi
    {onExit : ProcessOutcome → Prop} {onStop : State → Prop} {pc_hdr : BitVec 64}
    {Inv : SepProp} {Mid post : BitVec 64 → SepProp}
    (hMid : Reaches onExit pc_hdr Inv (fun pc => (⌜pc ≠ pc_hdr⌝ ∗ Mid pc) ∨ₛ post pc))
    (hBack : ∀ pc_mid, pc_mid ≠ pc_hdr → Reaches onExit pc_mid (Mid pc_mid) (fun pc => (⌜pc = pc_hdr⌝ ∗ Inv) ∨ₛ post pc))
    (hstop_elim : ∀ u : State, u.status = .Running → onStop u → ProcessPartialRunsTo Program.pureMem u onExit (fun _ => False))
    (hstop_intro : ∀ u : State, u.status = .Running → u.pc = pc_hdr → ProcessPartialRunsTo Program.pureMem u onExit (fun _ => False) → onStop u) :
    Reaches onExit pc_hdr (stopAllowed onStop ∗ Inv) post :=
  CoreGeneric.Reaches.partial_loop_here_multi (A := arm64ModelArch) hMid hBack hstop_elim hstop_intro

private theorem cont_spec_at {onExit : ProcessOutcome → Prop} {nextPc : BitVec 64} {R : SepProp} :
    (∀ₛ pc', (⌜pc' = nextPc⌝ ∗ R) -∗ ExecAt onExit pc') ⊢ (R -∗ ExecAt onExit nextPc) :=
  CoreGeneric.Reaches.cont_spec_at (A := arm64ModelArch)

/-! ### Primitive Instruction & Syscall Step Rules (`Reaches`) -/

/-- Introduce persistent `STXR`/`STLXR` exclusive-monitor failure fuel `exclFuel k` on demand
    without adding any precondition to callers. -/
theorem intro_exclFuel {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ k : Nat, Reaches onExit pc (exclFuel k ∗ P) post) :
    Reaches onExit pc P post := CoreGeneric.Reaches.intro_exclFuel (A := arm64ModelArch) h

/-- Pure/branching register-only instruction step (`ADD`, `SUB`, `MOV`, `ADR`, `ADRP`, `CMP`,
    `B`, `B.cond`, `CBZ`, `CBNZ`, `TBZ`, `TBNZ`, `BL`, `BLR`, `BR`, `RET`, SIMD ALU, etc.). -/
theorem step_pure_instr {onExit : ProcessOutcome → Prop} {pc nextPc : BitVec 64}
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    Reaches onExit pc
      (codeAt pc (leBytes32 word) ∗ regsOwn rb)
      (fun pc' => ⌜pc' = nextPc⌝ ∗ regsOwn rb') := by
  simp only [AtomSep.Reaches_unseal] at *
  rw [sepConj_assoc]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ cont_spec_at)) ?_
  try (unseal_exec)
  exact AtomSep.step_pure_instr halign hdec heval h_not_svc

/-- Memory load instruction step over `ptsTo ea dq bs` for ANY `dq : Dfrac` (including
    `.discarded`). -/
theorem step_mem_read {onExit : ProcessOutcome → Prop} {pc nextPc ea : BitVec 64}
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dq : Dfrac} {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.mem.canRead ea bs.length = true →
      s.mem.readBytes ea bs.length = bs →
      (∀ (i : Nat) (hi : i < bs.length), s.mem.read8 (ea + BitVec.ofNat 64 i) = bs[i]'hi) →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    Reaches onExit pc
      (codeAt pc (leBytes32 word) ∗ regsOwn rb ∗ ptsTo ea dq bs)
      (fun pc' => ⌜pc' = nextPc⌝ ∗ regsOwn rb' ∗ ptsTo ea dq bs) := by
  simp only [AtomSep.Reaches_unseal] at *
  rw [sepConj_assoc]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ cont_spec_at)) ?_
  try (unseal_exec)
  exact (AtomSep.step_mem_read (dq := dq.toIris) halign hdec heval h_not_svc)

/-- Memory store instruction step onto uninitialized writable bytes `ptsToUninit ea newBs.length`,
    initializing them to `ptsTo ea .full newBs`. -/
theorem step_mem_write_uninit {onExit : ProcessOutcome → Prop} {pc nextPc ea : BitVec 64}
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {newBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.mem.canWrite ea newBs.length = true →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem.writeBytes ea newBs ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    Reaches onExit pc
      (codeAt pc (leBytes32 word) ∗ regsOwn rb ∗ ptsToUninit ea newBs.length)
      (fun pc' => ⌜pc' = nextPc⌝ ∗ regsOwn rb' ∗ ptsTo ea .full newBs) := by
  simp only [AtomSep.Reaches_unseal, ptsTo_unseal] at *
  rw [Dfrac.toIris_full, sepConj_assoc]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ cont_spec_at)) ?_
  try (unseal_exec)
  exact (AtomSep.step_mem_write_uninit halign hdec heval h_not_svc)

/-- Memory store instruction step overwriting `ptsTo ea .full oldBs` (`oldBs.length = newBs.length`). -/
theorem step_mem_write_ptsTo {onExit : ProcessOutcome → Prop} {pc nextPc ea : BitVec 64}
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {oldBs newBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hlen : oldBs.length = newBs.length)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.mem.canWrite ea newBs.length = true →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem.writeBytes ea newBs ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    Reaches onExit pc
      (codeAt pc (leBytes32 word) ∗ regsOwn rb ∗ ptsTo ea .full oldBs)
      (fun pc' => ⌜pc' = nextPc⌝ ∗ regsOwn rb' ∗ ptsTo ea .full newBs) := by
  simp only [AtomSep.Reaches_unseal, ptsTo_unseal] at *
  rw [Dfrac.toIris_full, sepConj_assoc]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ cont_spec_at)) ?_
  try (unseal_exec)
  exact (AtomSep.step_mem_write_ptsTo halign hdec hlen heval h_not_svc)

/-- `MRS Xt, TPIDR_EL0` (`Instr.sysReg true 0x5e82#15 rt`) step for ANY `dq : Dfrac`. -/
theorem step_mrs_tpidr {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {word : BitVec 32}
    {rt : Reg} {rb : MachineRegs} {dq : Dfrac} {tp : BitVec 64}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.sysReg true 0x5e82#15 rt)) :
    Reaches onExit pc
      (codeAt pc (leBytes32 word) ∗ regsOwn rb ∗ tpidrOwn dq tp)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn (rb.writeReg64 rt tp) ∗ tpidrOwn dq tp) := by
  simp only [AtomSep.Reaches_unseal] at *
  rw [sepConj_assoc]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ cont_spec_at)) ?_
  try (unseal_exec)
  exact (AtomSep.step_mrs_tpidr (rb := rb) (dq := dq.toIris) (tp := tp) halign hdec)

/-- `MSR TPIDR_EL0, Xt` (`Instr.sysReg false 0x5e82#15 rt`) step over `tpidrOwn .full oldTp`. -/
theorem step_msr_tpidr {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {word : BitVec 32}
    {rt : Reg} {rb : MachineRegs} {oldTp : BitVec 64}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.sysReg false 0x5e82#15 rt)) :
    Reaches onExit pc
      (codeAt pc (leBytes32 word) ∗ regsOwn rb ∗ tpidrOwn .full oldTp)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn rb ∗ tpidrOwn .full (rb.readReg64 rt)) := by
  simp only [AtomSep.Reaches_unseal, tpidrOwn_unseal] at *
  rw [Dfrac.toIris_full, sepConj_assoc]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ cont_spec_at)) ?_
  try (unseal_exec)
  exact (AtomSep.step_msr_tpidr (rb := rb) (oldTp := oldTp) halign hdec)

/-- `SYS_exit` / `SYS_exit_group` in `Reaches` form (satisfies any postcondition `post` because
    execution exits cleanly satisfying `onExit`). -/
theorem step_sys_exit {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {rb : MachineRegs}
    {outBytes errBytes : List (BitVec 8)} {dq : Dfrac} {entries : FsPath → Option FsEntry}
    (post : BitVec 64 → SepProp)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_EXIT ∨ rb.x8 = SYS_EXIT_GROUP)
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := rb.x0 &&& 0xff#64, signal := none, stdout := outBytes, stderr := errBytes, fs := fs }) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
       regsOwn rb ∗
       stdoutStream outBytes ∗
       stderrStream errBytes ∗
       fsEntries dq entries) post :=
  of_execAt post (ExecAt.step_sys_exit halign hnr hexit)

/-- `SYS_set_tid_address` (`96`), `SYS_getpid` (`172`), and `SYS_gettid` (`178`) return `SIM_TID`. -/
theorem step_sys_tid {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_SET_TID_ADDRESS ∨ rb.x8 = SYS_GETPID ∨ rb.x8 = SYS_GETTID) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn { rb with x0 := SIM_TID }) := by
  simp only [AtomSep.Reaches_unseal] at *
  rw [sepConj_assoc]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ cont_spec_at)) ?_
  try (unseal_exec)
  exact AtomSep.step_sys_tid halign hnr

/-- `SYS_futex` (`98`) with `FUTEX_WAKE_PRIVATE` (`129`) on a 4-byte-aligned user address
    (`uaddr + 4 ≤ USER_VA_LIMIT`) returns `0` without touching memory. -/
theorem step_sys_futex_wake_private {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FUTEX)
    (hop : rb.x1.truncate 32 = FUTEX_WAKE_PRIVATE)
    (haddr_align : rb.x0.toNat % 4 = 0)
    (haddr_va : rb.x0.toNat + 4 ≤ USER_VA_LIMIT := by omega) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn { rb with x0 := 0#64 }) := by
  simp only [AtomSep.Reaches_unseal] at *
  rw [sepConj_assoc]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ cont_spec_at)) ?_
  try (unseal_exec)
  exact AtomSep.step_sys_futex_wake_private halign hnr hop haddr_align haddr_va

/-- `SYS_write` (`64`) on `stdout` (`W0 = 1`) for ANY fraction `dq : Dfrac`. -/
theorem step_sys_write_stdout {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dq : Dfrac} {bs outBytes : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITE)
    (hfd : rb.x0.truncate 32 = 1#32)
    (hlen : rb.x2.toNat = bs.length)
    (hmax : bs.length ≤ MAX_RW_COUNT := by omega)
    (hzero : bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
       regsOwn rb ∗ ptsTo rb.x1 dq bs ∗ stdoutStream outBytes)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        regsOwn { rb with x0 := rb.x2 } ∗ ptsTo rb.x1 dq bs ∗ stdoutStream (outBytes ++ bs)) := by
  simp only [AtomSep.Reaches_unseal] at *
  rw [sepConj_assoc]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ cont_spec_at)) ?_
  try (unseal_exec)
  exact (AtomSep.step_sys_write_stdout (dq := dq.toIris) (outBytes := outBytes) halign hnr hfd hlen hmax hzero)

/-- `SYS_write` (`64`) on `stdout` (`W0 = 1`), clamped to `MAX_RW_COUNT`, for ANY fraction `dq : Dfrac`. -/
theorem step_sys_write_stdout_clamped {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dq : Dfrac} {bs outBytes : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITE)
    (hfd : rb.x0.truncate 32 = 1#32)
    (hlen : rb.x2.toNat = bs.length)
    (hzero : bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let n := min bs.length MAX_RW_COUNT
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
       regsOwn rb ∗ ptsTo rb.x1 dq bs ∗ stdoutStream outBytes)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        regsOwn { rb with x0 := BitVec.ofNat 64 n } ∗
        ptsTo rb.x1 dq bs ∗
        stdoutStream (outBytes ++ bs.take n)) := by
  intro n
  simp only [AtomSep.Reaches_unseal] at *
  rw [sepConj_assoc]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ cont_spec_at)) ?_
  try (unseal_exec)
  exact (AtomSep.step_sys_write_stdout_clamped (dq := dq.toIris) (outBytes := outBytes) halign hnr hfd hlen hzero)

/-- `SYS_write` (`64`) on `stderr` (`W0 = 2`) for ANY fraction `dq : Dfrac`. -/
theorem step_sys_write_stderr {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dq : Dfrac} {bs errBytes : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITE)
    (hfd : rb.x0.truncate 32 = 2#32)
    (hlen : rb.x2.toNat = bs.length)
    (hmax : bs.length ≤ MAX_RW_COUNT := by omega)
    (hzero : bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
       regsOwn rb ∗ ptsTo rb.x1 dq bs ∗ stderrStream errBytes)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        regsOwn { rb with x0 := rb.x2 } ∗ ptsTo rb.x1 dq bs ∗ stderrStream (errBytes ++ bs)) := by
  simp only [AtomSep.Reaches_unseal] at *
  rw [sepConj_assoc]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ cont_spec_at)) ?_
  try (unseal_exec)
  exact (AtomSep.step_sys_write_stderr (dq := dq.toIris) (errBytes := errBytes) halign hnr hfd hlen hmax hzero)

/-- `SYS_write` (`64`) on `stderr` (`W0 = 2`), clamped to `MAX_RW_COUNT`, for ANY fraction `dq : Dfrac`. -/
theorem step_sys_write_stderr_clamped {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dq : Dfrac} {bs errBytes : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITE)
    (hfd : rb.x0.truncate 32 = 2#32)
    (hlen : rb.x2.toNat = bs.length)
    (hzero : bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let n := min bs.length MAX_RW_COUNT
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
       regsOwn rb ∗ ptsTo rb.x1 dq bs ∗ stderrStream errBytes)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        regsOwn { rb with x0 := BitVec.ofNat 64 n } ∗
        ptsTo rb.x1 dq bs ∗
        stderrStream (errBytes ++ bs.take n)) := by
  intro n
  simp only [AtomSep.Reaches_unseal] at *
  rw [sepConj_assoc]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ cont_spec_at)) ?_
  try (unseal_exec)
  exact (AtomSep.step_sys_write_stderr_clamped (dq := dq.toIris) (errBytes := errBytes) halign hnr hfd hlen hzero)

/-- `SYS_read` (`63`) on `stdin` (`W0 = 0`) into `ptsToUninit rb.x1 rb.x2.toNat`. -/
theorem step_sys_read_stdin {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {rem : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : rb.x0.truncate 32 = 0#32)
    (hmax : rb.x2.toNat ≤ MAX_RW_COUNT := by omega)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let chunk := rem.take rb.x2.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
       regsOwn rb ∗ ptsToUninit rb.x1 rb.x2.toNat ∗ stdinStream rem)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
        ptsTo rb.x1 .full chunk ∗
        ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length) ∗
        stdinStream (rem.drop rb.x2.toNat)) := by
  intro chunk
  simp only [AtomSep.Reaches_unseal, ptsTo_unseal] at *
  rw [Dfrac.toIris_full, sepConj_assoc]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ cont_spec_at)) ?_
  try (unseal_exec)
  exact (AtomSep.step_sys_read_stdin (rem := rem) halign hnr hfd hmax hzero)

/-- `SYS_read` (`63`) on `stdin` (`W0 = 0`) into initialized `ptsTo rb.x1 .full oldBs`. -/
theorem step_sys_read_stdin_ptsTo {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {oldBs rem : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : rb.x0.truncate 32 = 0#32)
    (hlen : oldBs.length = rb.x2.toNat)
    (hmax : rb.x2.toNat ≤ MAX_RW_COUNT := by omega)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let chunk := rem.take rb.x2.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
       regsOwn rb ∗ ptsTo rb.x1 .full oldBs ∗ stdinStream rem)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
        ptsTo rb.x1 .full chunk ∗
        ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length) ∗
        stdinStream (rem.drop rb.x2.toNat)) := by
  intro chunk
  refine bupd_left ?_ (step_sys_read_stdin halign hnr hfd hmax hzero)
  rw [← hlen]
  have h1 : (ptsTo rb.x1 .full oldBs ∗ stdinStream rem) ⊢
      |==> (ptsToUninit rb.x1 oldBs.length ∗ stdinStream rem) :=
    Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full rb.x1 oldBs)) (bupd_frame_r _ _)
  have h2 : (regsOwn rb ∗ ptsTo rb.x1 .full oldBs ∗ stdinStream rem) ⊢
      |==> (regsOwn rb ∗ ptsToUninit rb.x1 oldBs.length ∗ stdinStream rem) :=
    Entails.trans (sepConj_mono_right _ h1) (bupd_frame_l _ _)
  exact Entails.trans (sepConj_mono_right _ h2) (bupd_frame_l _ _)

/-- `SYS_read` (`63`) on `stdin` (`W0 = 0`), clamped to `MAX_RW_COUNT`, into `ptsToUninit rb.x1 rb.x2.toNat`. -/
theorem step_sys_read_stdin_clamped {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {rem : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : rb.x0.truncate 32 = 0#32)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let n := min rb.x2.toNat MAX_RW_COUNT
    let chunk := rem.take n
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
       regsOwn rb ∗ ptsToUninit rb.x1 rb.x2.toNat ∗ stdinStream rem)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
        ptsTo rb.x1 .full chunk ∗
        ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length) ∗
        stdinStream (rem.drop n)) := by
  intro n chunk
  simp only [AtomSep.Reaches_unseal, ptsTo_unseal] at *
  rw [Dfrac.toIris_full, sepConj_assoc]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ cont_spec_at)) ?_
  try (unseal_exec)
  exact (AtomSep.step_sys_read_stdin_clamped (rem := rem) halign hnr hfd hzero)

/-- `SYS_read` (`63`) on `stdin` (`W0 = 0`), clamped to `MAX_RW_COUNT`, into initialized `ptsTo rb.x1 .full oldBs`. -/
theorem step_sys_read_stdin_clamped_ptsTo {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {oldBs rem : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : rb.x0.truncate 32 = 0#32)
    (hlen : oldBs.length = rb.x2.toNat)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let n := min rb.x2.toNat MAX_RW_COUNT
    let chunk := rem.take n
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
       regsOwn rb ∗ ptsTo rb.x1 .full oldBs ∗ stdinStream rem)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
        ptsTo rb.x1 .full chunk ∗
        ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length) ∗
        stdinStream (rem.drop n)) := by
  intro n chunk
  refine bupd_left ?_ (step_sys_read_stdin_clamped halign hnr hfd hzero)
  rw [← hlen]
  have h1 : (ptsTo rb.x1 .full oldBs ∗ stdinStream rem) ⊢
      |==> (ptsToUninit rb.x1 oldBs.length ∗ stdinStream rem) :=
    Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full rb.x1 oldBs)) (bupd_frame_r _ _)
  have h2 : (regsOwn rb ∗ ptsTo rb.x1 .full oldBs ∗ stdinStream rem) ⊢
      |==> (regsOwn rb ∗ ptsToUninit rb.x1 oldBs.length ∗ stdinStream rem) :=
    Entails.trans (sepConj_mono_right _ h1) (bupd_frame_l _ _)
  exact Entails.trans (sepConj_mono_right _ h2) (bupd_frame_l _ _)

/-- `SYS_rt_sigprocmask` (`135`) with `set = 0` and `oldset = 0` (`sigsetsize = 8`). -/
theorem step_sys_rt_sigprocmask_null {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGPROCMASK)
    (hset : rb.x1 = 0#64)
    (hold : rb.x2 = 0#64)
    (hsz : rb.x3 = 8#64) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn { rb with x0 := 0#64 }) := by
  simp only [AtomSep.Reaches_unseal] at *
  rw [sepConj_assoc]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ cont_spec_at)) ?_
  try (unseal_exec)
  exact AtomSep.step_sys_rt_sigprocmask_null halign hnr hset hold hsz

/-- `SYS_ioctl` (`29`) on an open `.localFile` descriptor (`fdOwn fd dq entry`) returns `-ENOTTY`. -/
theorem step_sys_ioctl_file {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {dq : Dfrac} {entry : FdEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_IOCTL)
    (hnonneg : (rb.x0.truncate 32).slt 0#32 = false)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hkind : entry.kind = .localFile)
    (hcmd : isTtyOnlyIoctl (rb.x1.truncate 32) = true := by decide +revert) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ regsOwn rb ∗ fdOwn fd dq entry)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn { rb with x0 := -ENOTTY } ∗ fdOwn fd dq entry) := by
  simp only [AtomSep.Reaches_unseal] at *
  rw [sepConj_assoc]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ cont_spec_at)) ?_
  try (unseal_exec)
  exact (AtomSep.step_sys_ioctl_file (dq := dq.toIris) halign hnr hnonneg hfd hkind hcmd)

/-- `SYS_close` (`57`) on an exclusive open dynamic descriptor `fdOwn fd .full entry`
    (`3 ≤ fd.toNat < 1024`, `.localFile` or `.localDir`) restores `fdCredit 1` and returns `0`. -/
theorem step_sys_close {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {entry : FdEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_CLOSE)
    (hnonneg : (rb.x0.truncate 32).slt 0#32 = false)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hrange : 3 ≤ fd.toNat ∧ fd.toNat < FsState.maxOpenFds)
    (hkind : entry.kind = .localFile ∨ entry.kind = .localDir) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ regsOwn rb ∗ fdOwn fd .full entry)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn { rb with x0 := 0#64 } ∗ fdCredit 1) := by
  simp only [AtomSep.Reaches_unseal, fdOwn_unseal] at *
  rw [Dfrac.toIris_full, sepConj_assoc]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ cont_spec_at)) ?_
  try (unseal_exec)
  exact (AtomSep.step_sys_close halign hnr hnonneg hfd hrange hkind)

end Reaches

theorem Reaches_ptsTo_va_bound {onExit : ProcessOutcome → Prop} {pc ptr : BitVec 64}
    {dq : Dfrac} {bs : List (BitVec 8)} {R : SepProp} {Q : BitVec 64 → SepProp}
    (hne : bs ≠ [])
    (h : ptr.toNat + bs.length ≤ USER_VA_LIMIT → Reaches onExit pc (ptsTo ptr dq bs ∗ R) Q) :
    Reaches onExit pc (ptsTo ptr dq bs ∗ R) Q :=
  CoreGeneric.Reaches_ptsTo_va_bound (A := arm64ModelArch) hne h

theorem Reaches_ptsToUninit_va_bound {onExit : ProcessOutcome → Prop} {pc ptr : BitVec 64}
    {len : Nat} {R : SepProp} {Q : BitVec 64 → SepProp}
    (hpos : 0 < len)
    (h : ptr.toNat + len ≤ USER_VA_LIMIT → Reaches onExit pc (ptsToUninit ptr len ∗ R) Q) :
    Reaches onExit pc (ptsToUninit ptr len ∗ R) Q :=
  CoreGeneric.Reaches_ptsToUninit_va_bound (A := arm64ModelArch) hpos h

/-! ### Composable `MunmapRegion` & Wave 0 Syscall Step Rules (`Reaches`) -/

/-- Exclusive writable byte range `[addr, addr + len)` marked `MADV_FREE` (or lazy-free capable). -/
def ptsToLazyFree (addr : BitVec 64) (len : Nat) : SepProp := ⟨CoreGeneric.ptsToLazyFree addr len⟩

private theorem ptsToLazyFree_unseal (addr : BitVec 64) (len : Nat) :
    ptsToLazyFree addr len = ownFragSep (fragLazyFree addr len) :=
  SepProp.ext (CoreGeneric.SepPropCore.ext ((CoreGeneric.ptsToLazyFree_toU addr len).trans (CoreGeneric.ownFragSep_toU _).symm))

@[simp] private theorem ptsToLazyFree_toU (addr : BitVec 64) (len : Nat) :
    (ptsToLazyFree addr len).toU = ownFrag (fragLazyFree addr len) :=
  CoreGeneric.ptsToLazyFree_toU addr len

local macro "unseal_late" : tactic =>
  `(tactic| simp +zetaDelta only [Entails_unseal, emp_toU, pure_toU, sepConj_toU, sepImp_toU, sepAnd_toU, sepOr_toU, sepExists_toU, sepForall_toU, pers_toU, bupd_toU, SepProp.toU_ofU, Dfrac.toIris_full, Dfrac.toIris_discarded, ownGhostSep_toU, ghostExclNat_toU, ghostExclBytes_toU, ghostAgreeBytes_toU, ghostDfracNat_toU, ghostDfracBytes_toU, ghostNatMapAuth_toU, ghostNatMapFrag_toU, ownFragSep_toU, regsOwn_toU, tpidrOwn_toU, ptsTo_toU, ptsToUninit_toU, codeAt_toU, protNoneRange_toU, anonRange_toU, vaSlotsAt_toU, vaSlots_toU, vmaTokenAt_toU, vmaToken_toU, sigActionsOwn_toU, sigAltStackOwn_toU, sigMaskOwn_toU, sigPendingOwn_toU, exclFuel_toU, brkOwn_toU, physMem_toU, fdOwn_toU, fdCredit_toU, stdinStream_toU, stdoutStream_toU, stderrStream_toU, fsEntries_toU, memPool_toU, stateBaseWorldAt_toU, stateBaseWorld_toU, fullStateWorldAt_toU, fullStateWorld_toU, stopAllowed_toU, oomAllowed_toU, ExecAt_toU, AtomSep.Reaches_unseal, ptsToLazyFree_toU] at *)

/-- Composable contiguous non-frozen mapped region `[addr, addr + size)` with physical-memory
    writable byte count `refund`, accepted by `step_sys_munmap`, `step_sys_mmap_fixed_protNone`,
    `step_sys_mmap_fixed_rw`, `step_sys_mmap_fixed_rw_zero`, and `step_sys_madvise_*`. -/
inductive MunmapRegion : SepProp → BitVec 64 → Nat → Nat → Prop where
  | emp (addr : BitVec 64) :
      MunmapRegion emp addr 0 0
  | uninit (addr : BitVec 64) (len : Nat) (hlen : len ≤ 2 ^ 64) :
      MunmapRegion (ptsToUninit addr len) addr len len
  | lazyFree (addr : BitVec 64) (len : Nat) (hlen : len ≤ 2 ^ 64) :
      MunmapRegion (ptsToLazyFree addr len) addr len len
  | protNone (addr : BitVec 64) (len : Nat) (hlen : len ≤ 2 ^ 64) :
      MunmapRegion (protNoneRange addr len) addr len 0
  | ptsTo (addr : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length ≤ 2 ^ 64) :
      MunmapRegion (ptsTo addr .full bs) addr bs.length bs.length
  | sep {P1 P2 : SepProp} {addr : BitVec 64} {n1 n2 r1 r2 : Nat}
      (h1 : MunmapRegion P1 addr n1 r1)
      (h2 : MunmapRegion P2 (addr + BitVec.ofNat 64 n1) n2 r2)
      (hsum : n1 + n2 ≤ 2 ^ 64) :
      MunmapRegion (P1 ∗ P2) addr (n1 + n2) (r1 + r2)

private theorem munmapRegion_to_raw {P : SepProp} {addr : BitVec 64} {size refund : Nat}
    (h : MunmapRegion P addr size refund) :
    ∃ f : MachineFrag, RawMunmapRegion f addr size refund ∧ P = ownFragSep f := by
  induction h with
  | emp addr => exact ⟨{}, .zero addr, ownFragSep_unit.symm⟩
  | uninit addr len hlen => exact ⟨fragPtsToUninit addr len, .uninit addr len hlen, ptsToUninit_unseal addr len⟩
  | lazyFree addr len hlen => exact ⟨fragLazyFree addr len, .lazyFree addr len hlen, ptsToLazyFree_unseal addr len⟩
  | protNone addr len hlen => exact ⟨fragProtNone addr len, .protNone addr len hlen, protNoneRange_unseal addr len⟩
  | ptsTo addr bs hlen =>
    exact ⟨fragPtsTo addr (.own 1) bs, .ptsTo addr bs hlen, by simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]⟩
  | sep _ _ hsum ih1 ih2 =>
    obtain ⟨f1, hr1, he1⟩ := ih1
    obtain ⟨f2, hr2, he2⟩ := ih2
    exact ⟨f1 • f2, .sep hr1 hr2 hsum, by rw [ownFragSep_op, ← he1, ← he2]⟩

private theorem rawMunmapRegion_oomNeutral {f : MachineFrag} {addr : BitVec 64} {size refund : Nat}
    (h : RawMunmapRegion f addr size refund) : FragOomNeutral f := by
  induction h with
  | zero _ => exact inferInstance
  | uninit _ _ _ => exact inferInstance
  | lazyFree _ _ _ => exact inferInstance
  | protNone _ _ _ => exact inferInstance
  | ptsTo _ _ _ => exact inferInstance
  | sep _ _ _ ih1 ih2 => exact @instFragOomNeutral_op _ _ _ ih1 ih2

theorem MunmapRegion.bounds {P : SepProp} {addr : BitVec 64} {size refund : Nat}
    (h : MunmapRegion P addr size refund) :
    size ≤ 2 ^ 64 ∧ refund ≤ size := by
  obtain ⟨_, hr, _⟩ := munmapRegion_to_raw h
  exact rawMunmapRegion_bounds hr

/-- Composable readable segment-buffer bundle `P` backing `segs` for `SYS_writev` (`66`). -/
inductive IovecReadable : SepProp → List (BitVec 64 × List (BitVec 8)) → Prop where
  | nil_emp :
      IovecReadable emp []
  | single (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
      (hva : addr.toNat + bs.length ≤ USER_VA_LIMIT) :
      IovecReadable (ptsTo addr dq bs) [(addr, bs)]
  | cons {P : SepProp} {rest : List (BitVec 64 × List (BitVec 8))}
      (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
      (hva : addr.toNat + bs.length ≤ USER_VA_LIMIT)
      (hrest : IovecReadable P rest) :
      IovecReadable (ptsTo addr dq bs ∗ P) ((addr, bs) :: rest)
  | append {P1 P2 : SepProp} {s1 s2 : List (BitVec 64 × List (BitVec 8))}
      (h1 : IovecReadable P1 s1)
      (h2 : IovecReadable P2 s2) :
      IovecReadable (P1 ∗ P2) (s1 ++ s2)
  | frame_ptsTo {P : SepProp} {segs : List (BitVec 64 × List (BitVec 8))}
      (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
      (h : IovecReadable P segs) :
      IovecReadable (ptsTo addr dq bs ∗ P) segs
  | eq {P P' : SepProp} {segs : List (BitVec 64 × List (BitVec 8))}
      (heq : P' = P) (h : IovecReadable P segs) :
      IovecReadable P' segs

private theorem iovecReadable_to_raw {P : SepProp} {segs : List (BitVec 64 × List (BitVec 8))}
    (h : IovecReadable P segs) :
    ∃ f : MachineFrag, RawIovecReadable f segs ∧ FragOomNeutral f ∧ P = ownFragSep f := by
  induction h with
  | nil_emp => exact ⟨{}, .nil {}, inferInstance, ownFragSep_unit.symm⟩
  | single addr dq bs hva =>
    refine ⟨fragPtsTo addr dq.toIris bs, ?_, inferInstance, ptsTo_unseal addr dq bs⟩
    have hc := RawIovecReadable.cons (fRest := Iris.UORA.unit) (dq := dq.toIris) hva
      (.nil Iris.UORA.unit)
    rwa [Iris.ORA.comm, Iris.UORA.unit_left_id] at hc
  | cons addr dq bs hva _ ih =>
    obtain ⟨fRest, hrRest, hnRest, heRest⟩ := ih
    exact ⟨fragPtsTo addr dq.toIris bs • fRest, .cons hva hrRest,
      @instFragOomNeutral_op _ _ _ inferInstance hnRest,
      by simp only [ptsTo_unseal]; rw [ownFragSep_op, ← heRest]⟩
  | append _ _ ih1 ih2 =>
    obtain ⟨f1, hr1, hn1, he1⟩ := ih1
    obtain ⟨f2, hr2, hn2, he2⟩ := ih2
    exact ⟨f1 • f2, .append hr1 hr2, @instFragOomNeutral_op _ _ _ hn1 hn2,
      by rw [ownFragSep_op, ← he1, ← he2]⟩
  | frame_ptsTo addr dq bs _ ih =>
    obtain ⟨f, hr, hn, he⟩ := ih
    exact ⟨fragPtsTo addr dq.toIris bs • f, .frame_left _ hr,
      @instFragOomNeutral_op _ _ _ inferInstance hn,
      by simp only [ptsTo_unseal]; rw [ownFragSep_op, ← he]⟩
  | eq heq _ ih =>
    obtain ⟨f, hr, hn, he⟩ := ih
    exact ⟨f, hr, hn, heq.trans he⟩

namespace Reaches

local macro "unseal_late_step" : tactic =>
  `(tactic| simp +zetaDelta only [Entails_unseal, emp_toU, pure_toU, sepConj_toU, sepImp_toU, sepAnd_toU, sepOr_toU, sepExists_toU, sepForall_toU, pers_toU, bupd_toU, SepProp.toU_ofU, Dfrac.toIris_full, Dfrac.toIris_discarded, ownGhostSep_toU, ghostExclNat_toU, ghostExclBytes_toU, ghostAgreeBytes_toU, ghostDfracNat_toU, ghostDfracBytes_toU, ghostNatMapAuth_toU, ghostNatMapFrag_toU, ownFragSep_toU, regsOwn_toU, tpidrOwn_toU, ptsTo_toU, ptsToUninit_toU, codeAt_toU, protNoneRange_toU, anonRange_toU, vaSlotsAt_toU, vaSlots_toU, vmaTokenAt_toU, vmaToken_toU, sigActionsOwn_toU, sigAltStackOwn_toU, sigMaskOwn_toU, sigPendingOwn_toU, exclFuel_toU, brkOwn_toU, physMem_toU, fdOwn_toU, fdCredit_toU, stdinStream_toU, stdinInteractive_toU, channelTrace_toU, stdoutStream_toU, stderrStream_toU, fsEntries_toU, memPool_toU, stateBaseWorldAt_toU, stateBaseWorld_toU, fullStateWorldAt_toU, fullStateWorld_toU, fullStateWorldInteractiveAt_toU, fullStateWorldInteractive_toU, stopAllowed_toU, oomAllowed_toU, ExecAt_toU, AtomSep.Reaches_unseal, ptsToLazyFree_toU])

private theorem of_rawStepAt4 {onExit : ProcessOutcome → Prop}
    {word : BitVec 32} {pc : BitVec 64} {P Q : SepProp}
    {Pu Qu : Iris.UPred WorldUR}
    [NoOomUPredCore arm64LinuxCpuView RegWidth Pu]
    [NoOomUPredCore arm64LinuxCpuView RegWidth Qu]
    (h : RawStepAt4 word pc Pu Qu)
    (hP : P.toU = Pu := by (try unseal_late_step); (try rfl); (try (simp +zetaDelta; try rfl)))
    (hQ : Q.toU = Qu := by (try unseal_late_step); (try rfl); (try (simp +zetaDelta; try rfl))) :
    Reaches onExit pc (codeAt pc (leBytes32 word) ∗ P)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ Q) := by
  obtain ⟨halign, inst, hdec, hstep⟩ := h
  rw [AtomSep.Reaches_unseal, sepConj_assoc, Entails_unseal]
  simp only [sepConj_toU, codeAt_toU, sepForall_toU, sepImp_toU, pure_toU, ExecAt_toU, hP, hQ]
  exact step_exec_rel_raw halign hdec hstep

private theorem of_rawStepAt4Oom {onExit : ProcessOutcome → Prop}
    {word : BitVec 32} {pc : BitVec 64} {P Q : SepProp}
    {Pu Qu : Iris.UPred WorldUR}
    (h : RawStepAt4Oom word pc Pu Qu)
    (hP : P.toU = Pu := by (try unseal_late_step); (try rfl); (try (simp +zetaDelta; try rfl)))
    (hQ : Q.toU = Qu := by (try unseal_late_step); (try rfl); (try (simp +zetaDelta; try rfl))) :
    Reaches onExit pc (codeAt pc (leBytes32 word) ∗ P)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ Q) := by
  obtain ⟨halign, inst, hdec, hstep⟩ := h
  rw [AtomSep.Reaches_unseal, sepConj_assoc, Entails_unseal]
  simp only [sepConj_toU, codeAt_toU, sepForall_toU, sepImp_toU, pure_toU, ExecAt_toU, hP, hQ]
  exact step_exec_rel_oom_raw halign hdec hstep

/-- `SYS_write` (`64`) on open `stdout` (`W0 = 1`) in interactive channel mode, clamped to
    `MAX_RW_COUNT`: appends `(bs.take n).map .stdoutByte` to `channelTrace evs`. -/
theorem step_sys_write_stdout_channel_clamped {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dq : Dfrac} {pos : Nat} {bs avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {evs : List StdioChannelEvent}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITE)
    (hfd : rb.x0.truncate 32 = 1#32)
    (hlen : rb.x2.toNat = bs.length)
    (hopen : (closed &&& 2#3) = 0#3 := by decide)
    (hzero : bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT := by omega)
    (allBytes : Option (List (BitVec 8)) := none) :
    let n := min bs.length MAX_RW_COUNT
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ ptsTo rb.x1 dq bs ∗
          stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ channelTrace evs))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := BitVec.ofNat 64 n } ∗ ptsTo rb.x1 dq bs ∗
          stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗
          channelTrace (evs ++ (bs.take n).map .stdoutByte))) := by
  intro n
  exact of_rawStepAt4
    (step_sys_write_stdout_channel_clamped_raw (dq := dq.toIris) (pos := pos) (bs := bs) (avail := avail)
      (queue := queue) (kIn := kIn) (kOut := kOut) (kErr := kErr) (closed := closed) (evs := evs)
      (allBytes := allBytes) halign hnr hfd hlen hopen hzero)

/-- `SYS_write` (`64`) on open `stdout` (`W0 = 1`) in interactive channel mode (`bs.length ≤ MAX_RW_COUNT`). -/
theorem step_sys_write_stdout_channel {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dq : Dfrac} {pos : Nat} {bs avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {evs : List StdioChannelEvent}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITE)
    (hfd : rb.x0.truncate 32 = 1#32)
    (hlen : rb.x2.toNat = bs.length)
    (hmax : bs.length ≤ MAX_RW_COUNT := by omega)
    (hopen : (closed &&& 2#3) = 0#3 := by decide)
    (hzero : bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT := by omega)
    (allBytes : Option (List (BitVec 8)) := none) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ ptsTo rb.x1 dq bs ∗
          stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ channelTrace evs))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := rb.x2 } ∗ ptsTo rb.x1 dq bs ∗
          stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗
          channelTrace (evs ++ bs.map .stdoutByte))) := by
  have hcl := step_sys_write_stdout_channel_clamped (onExit := onExit) (dq := dq) (pos := pos) (bs := bs)
    (avail := avail) (queue := queue) (kIn := kIn) (kOut := kOut) (kErr := kErr)
    (closed := closed) (evs := evs) (allBytes := allBytes) halign hnr hfd hlen hopen hzero
  dsimp only at hcl
  have hn : min bs.length MAX_RW_COUNT = bs.length := Nat.min_eq_left hmax
  have htake : bs.take (min bs.length MAX_RW_COUNT) = bs := by rw [hn, List.take_length]
  have hx2 : BitVec.ofNat 64 (min bs.length MAX_RW_COUNT) = rb.x2 := by
    rw [hn, ← hlen, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rwa [htake, hx2] at hcl

/-- `SYS_write` (`64`) on open `stderr` (`W0 = 2`) in interactive channel mode, clamped to
    `MAX_RW_COUNT`: appends `(bs.take n).map .stderrByte` to `channelTrace evs`. -/
theorem step_sys_write_stderr_channel_clamped {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dq : Dfrac} {pos : Nat} {bs avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {evs : List StdioChannelEvent}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITE)
    (hfd : rb.x0.truncate 32 = 2#32)
    (hlen : rb.x2.toNat = bs.length)
    (hopen : (closed &&& 4#3) = 0#3 := by decide)
    (hzero : bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT := by omega)
    (allBytes : Option (List (BitVec 8)) := none) :
    let n := min bs.length MAX_RW_COUNT
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ ptsTo rb.x1 dq bs ∗
          stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ channelTrace evs))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := BitVec.ofNat 64 n } ∗ ptsTo rb.x1 dq bs ∗
          stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗
          channelTrace (evs ++ (bs.take n).map .stderrByte))) := by
  intro n
  exact of_rawStepAt4
    (step_sys_write_stderr_channel_clamped_raw (dq := dq.toIris) (pos := pos) (bs := bs) (avail := avail)
      (queue := queue) (kIn := kIn) (kOut := kOut) (kErr := kErr) (closed := closed) (evs := evs)
      (allBytes := allBytes) halign hnr hfd hlen hopen hzero)

/-- `SYS_write` (`64`) on open `stderr` (`W0 = 2`) in interactive channel mode (`bs.length ≤ MAX_RW_COUNT`). -/
theorem step_sys_write_stderr_channel {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dq : Dfrac} {pos : Nat} {bs avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {evs : List StdioChannelEvent}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITE)
    (hfd : rb.x0.truncate 32 = 2#32)
    (hlen : rb.x2.toNat = bs.length)
    (hmax : bs.length ≤ MAX_RW_COUNT := by omega)
    (hopen : (closed &&& 4#3) = 0#3 := by decide)
    (hzero : bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT := by omega)
    (allBytes : Option (List (BitVec 8)) := none) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ ptsTo rb.x1 dq bs ∗
          stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ channelTrace evs))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := rb.x2 } ∗ ptsTo rb.x1 dq bs ∗
          stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗
          channelTrace (evs ++ bs.map .stderrByte))) := by
  have hcl := step_sys_write_stderr_channel_clamped (onExit := onExit) (dq := dq) (pos := pos) (bs := bs)
    (avail := avail) (queue := queue) (kIn := kIn) (kOut := kOut) (kErr := kErr)
    (closed := closed) (evs := evs) (allBytes := allBytes) halign hnr hfd hlen hopen hzero
  dsimp only at hcl
  have hn : min bs.length MAX_RW_COUNT = bs.length := Nat.min_eq_left hmax
  have htake : bs.take (min bs.length MAX_RW_COUNT) = bs := by rw [hn, List.take_length]
  have hx2 : BitVec.ofNat 64 (min bs.length MAX_RW_COUNT) = rb.x2 := by
    rw [hn, ← hlen, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rwa [htake, hx2] at hcl

/-- `SYS_read` (`63`) on open `stdin` (`W0 = 0`) in interactive channel mode, clamped to
    `MAX_RW_COUNT`, into `ptsToUninit rb.x1 rb.x2.toNat`. -/
theorem step_sys_read_stdin_interactive_clamped {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {evs : List StdioChannelEvent}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : rb.x0.truncate 32 = 0#32)
    (hopen : (closed &&& 1#3) = 0#3 := by decide)
    (hzero : rb.x2.toNat = 0 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega)
    (allBytes : Option (List (BitVec 8)) := none) :
    let n := min rb.x2.toNat MAX_RW_COUNT
    let res := interactiveReadStep avail queue n
    let chunk := res.1
    let avail' := res.2.1
    let queue' := res.2.2
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ ptsToUninit rb.x1 rb.x2.toNat ∗
          stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ channelTrace evs))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
          ptsTo rb.x1 .full chunk ∗
          ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length) ∗
          stdinInteractive (pos + chunk.length) avail' queue' kIn kOut kErr closed allBytes ∗
          channelTrace (evs ++ chunk.map .stdinByte))) := by
  intro n res chunk avail' queue'
  simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_read_stdin_interactive_clamped_raw (pos := pos) (avail := avail) (queue := queue)
      (kIn := kIn) (kOut := kOut) (kErr := kErr) (closed := closed) (evs := evs)
      (allBytes := allBytes) halign hnr hfd hopen hzero)

/-- `SYS_read` (`63`) on open `stdin` (`W0 = 0`) in interactive channel mode (`rb.x2.toNat ≤ MAX_RW_COUNT`),
    into `ptsToUninit rb.x1 rb.x2.toNat`. -/
theorem step_sys_read_stdin_interactive {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {evs : List StdioChannelEvent}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : rb.x0.truncate 32 = 0#32)
    (hmax : rb.x2.toNat ≤ MAX_RW_COUNT := by omega)
    (hopen : (closed &&& 1#3) = 0#3 := by decide)
    (hzero : rb.x2.toNat = 0 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega)
    (allBytes : Option (List (BitVec 8)) := none) :
    let res := interactiveReadStep avail queue rb.x2.toNat
    let chunk := res.1
    let avail' := res.2.1
    let queue' := res.2.2
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ ptsToUninit rb.x1 rb.x2.toNat ∗
          stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ channelTrace evs))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
          ptsTo rb.x1 .full chunk ∗
          ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length) ∗
          stdinInteractive (pos + chunk.length) avail' queue' kIn kOut kErr closed allBytes ∗
          channelTrace (evs ++ chunk.map .stdinByte))) := by
  have hcl := step_sys_read_stdin_interactive_clamped (onExit := onExit) (pos := pos) (avail := avail)
    (queue := queue) (kIn := kIn) (kOut := kOut) (kErr := kErr) (closed := closed) (evs := evs)
    (allBytes := allBytes) halign hnr hfd hopen hzero
  dsimp only at hcl ⊢
  rwa [Nat.min_eq_left hmax] at hcl

/-- `SYS_read` (`63`) on open `stdin` (`W0 = 0`) in interactive channel mode, clamped to
    `MAX_RW_COUNT`, into initialized `ptsTo rb.x1 .full oldBs`. -/
theorem step_sys_read_stdin_interactive_clamped_ptsTo {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {pos : Nat} {oldBs avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {evs : List StdioChannelEvent}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : rb.x0.truncate 32 = 0#32)
    (hlen : oldBs.length = rb.x2.toNat)
    (hopen : (closed &&& 1#3) = 0#3 := by decide)
    (hzero : rb.x2.toNat = 0 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega)
    (allBytes : Option (List (BitVec 8)) := none) :
    let n := min rb.x2.toNat MAX_RW_COUNT
    let res := interactiveReadStep avail queue n
    let chunk := res.1
    let avail' := res.2.1
    let queue' := res.2.2
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ ptsTo rb.x1 .full oldBs ∗
          stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ channelTrace evs))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
          ptsTo rb.x1 .full chunk ∗
          ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length) ∗
          stdinInteractive (pos + chunk.length) avail' queue' kIn kOut kErr closed allBytes ∗
          channelTrace (evs ++ chunk.map .stdinByte))) := by
  intro n res chunk avail' queue'
  refine bupd_left ?_ (step_sys_read_stdin_interactive_clamped halign hnr hfd hopen hzero (allBytes := allBytes))
  rw [← hlen]
  have h1 : (ptsTo rb.x1 .full oldBs ∗
      stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ channelTrace evs) ⊢
      |==> (ptsToUninit rb.x1 oldBs.length ∗
        stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ channelTrace evs) :=
    Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full rb.x1 oldBs)) (bupd_frame_r _ _)
  have h2 : (regsOwn rb ∗ ptsTo rb.x1 .full oldBs ∗
      stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ channelTrace evs) ⊢
      |==> (regsOwn rb ∗ ptsToUninit rb.x1 oldBs.length ∗
        stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ channelTrace evs) :=
    Entails.trans (sepConj_mono_right _ h1) (bupd_frame_l _ _)
  exact Entails.trans (sepConj_mono_right _ h2) (bupd_frame_l _ _)

/-- `SYS_read` (`63`) on open `stdin` (`W0 = 0`) in interactive channel mode (`rb.x2.toNat ≤ MAX_RW_COUNT`),
    into initialized `ptsTo rb.x1 .full oldBs`. -/
theorem step_sys_read_stdin_interactive_ptsTo {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {pos : Nat} {oldBs avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {evs : List StdioChannelEvent}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : rb.x0.truncate 32 = 0#32)
    (hlen : oldBs.length = rb.x2.toNat)
    (hmax : rb.x2.toNat ≤ MAX_RW_COUNT := by omega)
    (hopen : (closed &&& 1#3) = 0#3 := by decide)
    (hzero : rb.x2.toNat = 0 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega)
    (allBytes : Option (List (BitVec 8)) := none) :
    let res := interactiveReadStep avail queue rb.x2.toNat
    let chunk := res.1
    let avail' := res.2.1
    let queue' := res.2.2
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ ptsTo rb.x1 .full oldBs ∗
          stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ channelTrace evs))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
          ptsTo rb.x1 .full chunk ∗
          ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length) ∗
          stdinInteractive (pos + chunk.length) avail' queue' kIn kOut kErr closed allBytes ∗
          channelTrace (evs ++ chunk.map .stdinByte))) := by
  have hcl := step_sys_read_stdin_interactive_clamped_ptsTo (onExit := onExit) (pos := pos) (oldBs := oldBs)
    (avail := avail) (queue := queue) (kIn := kIn) (kOut := kOut) (kErr := kErr)
    (closed := closed) (evs := evs) (allBytes := allBytes) halign hnr hfd hlen hopen hzero
  dsimp only at hcl ⊢
  rwa [Nat.min_eq_left hmax] at hcl

/-- `SYS_ioctl` (`29`) terminal-only command on open non-TTY `stdin` (`W0 = 0`) returns `-ENOTTY`. -/
theorem step_sys_ioctl_stdio_non_tty_0 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_IOCTL) (hfd : rb.x0.truncate 32 = 0#32)
    (hopen : (closed &&& 1#3) = 0#3 := by decide)
    (hnot_tty : kIn = .pipe ∨ kIn = .regFile)
    (hcmd : AsmCore.isTtyOnlyIoctl (rb.x1.truncate 32) = true)
    (allBytes : Option (List (BitVec 8)) := none) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ stdinInteractive pos avail queue kIn kOut kErr closed allBytes))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := -ENOTTY } ∗ stdinInteractive pos avail queue kIn kOut kErr closed allBytes)) :=
  of_rawStepAt4 (step_sys_ioctl_stdio_non_tty_0_raw halign hnr hfd hopen hnot_tty hcmd)

/-- `SYS_ioctl` (`29`, `TIOCGWINSZ`) on open `.tty` `stdin` (`W0 = 0`). -/
theorem step_sys_ioctl_stdio_tty_winsize_0 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kOut kErr : StdioKind} {closed : BitVec 3}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_IOCTL) (hfd : rb.x0.truncate 32 = 0#32)
    (hopen : (closed &&& 1#3) = 0#3 := by decide)
    (hcmd : rb.x1.truncate 32 = AsmCore.TIOCGWINSZ_W32)
    (allBytes : Option (List (BitVec 8)) := none) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ stdinInteractive pos avail queue .tty kOut kErr closed allBytes ∗ ptsToUninit rb.x2 8))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ w : AsmCore.TtyWinsize,
          regsOwn { rb with x0 := 0#64 } ∗
          stdinInteractive pos avail queue .tty kOut kErr closed allBytes ∗
          ptsTo rb.x2 .full w.toBytes)) :=
  of_rawStepAt4 (step_sys_ioctl_stdio_tty_winsize_0_raw halign hnr hfd hopen hcmd)

/-- `SYS_ioctl` (`29`, `TCGETS`) on open `.tty` `stdin` (`W0 = 0`). -/
theorem step_sys_ioctl_stdio_tty_tcgets_0 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kOut kErr : StdioKind} {closed : BitVec 3}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_IOCTL) (hfd : rb.x0.truncate 32 = 0#32)
    (hopen : (closed &&& 1#3) = 0#3 := by decide)
    (hcmd : rb.x1.truncate 32 = AsmCore.TCGETS_W32)
    (allBytes : Option (List (BitVec 8)) := none) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ stdinInteractive pos avail queue .tty kOut kErr closed allBytes ∗ ptsToUninit rb.x2 36))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ t : AsmCore.TtyTermios,
          regsOwn { rb with x0 := 0#64 } ∗
          stdinInteractive pos avail queue .tty kOut kErr closed allBytes ∗
          ptsTo rb.x2 .full t.toBytes)) :=
  of_rawStepAt4 (step_sys_ioctl_stdio_tty_tcgets_0_raw halign hnr hfd hopen hcmd)

/-- `SYS_ioctl` (`29`) terminal-only command on open non-TTY `.stdio` `fd ≥ 1` returns `-ENOTTY`. -/
theorem step_sys_ioctl_stdio_non_tty_fd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {dq : Dfrac} {desc : FdEntry}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_IOCTL)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd) (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .stdio)
    (hnot_tty : (if desc.accMode.canRead then kIn else if fd == 2#64 then kErr else kOut) = .pipe ∨
      (if desc.accMode.canRead then kIn else if fd == 2#64 then kErr else kOut) = .regFile)
    (hcmd : AsmCore.isTtyOnlyIoctl (rb.x1.truncate 32) = true)
    (allBytes : Option (List (BitVec 8)) := none) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ fdOwn fd dq desc ∗ stdinInteractive pos avail queue kIn kOut kErr closed allBytes))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := -ENOTTY } ∗ fdOwn fd dq desc ∗
          stdinInteractive pos avail queue kIn kOut kErr closed allBytes)) :=
  of_rawStepAt4 (step_sys_ioctl_stdio_non_tty_fd_raw (dq := dq.toIris) halign hnr hfd hfd_lt hkind hnot_tty hcmd)

/-- `SYS_ioctl` (`29`, `TIOCGWINSZ`) on open `.tty` `.stdio` `fd ≥ 1`. -/
theorem step_sys_ioctl_stdio_tty_winsize_fd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {dq : Dfrac} {desc : FdEntry}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_IOCTL)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd) (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .stdio)
    (htty : (if desc.accMode.canRead then kIn else if fd == 2#64 then kErr else kOut) = .tty)
    (hcmd : rb.x1.truncate 32 = AsmCore.TIOCGWINSZ_W32)
    (allBytes : Option (List (BitVec 8)) := none) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ fdOwn fd dq desc ∗
          stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ ptsToUninit rb.x2 8))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ w : AsmCore.TtyWinsize,
          regsOwn { rb with x0 := 0#64 } ∗ fdOwn fd dq desc ∗
          stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗
          ptsTo rb.x2 .full w.toBytes)) :=
  of_rawStepAt4 (step_sys_ioctl_stdio_tty_winsize_fd_raw (dq := dq.toIris) halign hnr hfd hfd_lt hkind htty hcmd)

/-- `SYS_ioctl` (`29`, `TCGETS`) on open `.tty` `.stdio` `fd ≥ 1`. -/
theorem step_sys_ioctl_stdio_tty_tcgets_fd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {dq : Dfrac} {desc : FdEntry}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_IOCTL)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd) (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .stdio)
    (htty : (if desc.accMode.canRead then kIn else if fd == 2#64 then kErr else kOut) = .tty)
    (hcmd : rb.x1.truncate 32 = AsmCore.TCGETS_W32)
    (allBytes : Option (List (BitVec 8)) := none) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ fdOwn fd dq desc ∗
          stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ ptsToUninit rb.x2 36))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ t : AsmCore.TtyTermios,
          regsOwn { rb with x0 := 0#64 } ∗ fdOwn fd dq desc ∗
          stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗
          ptsTo rb.x2 .full t.toBytes)) :=
  of_rawStepAt4 (step_sys_ioctl_stdio_tty_tcgets_fd_raw (dq := dq.toIris) halign hnr hfd hfd_lt hkind htty hcmd)

/-- `SYS_fstat` (`80`) on open `stdin` (`W0 = 0`) into uninitialized 128-byte buffer. -/
theorem step_sys_fstat_stdio_0_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_FSTAT) (hfd : rb.x0.truncate 32 = 0#32)
    (hopen : (closed &&& 1#3) = 0#3 := by decide)
    (allBytes : Option (List (BitVec 8)) := none) :
    let statBytes := match kIn with
      | .regFile => encodeLinuxStat (.file (List.replicate (pos + avail.length + queue.flatten.length) 0#8))
      | k => AsmCore.encodeGenericStdioStat k
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ ptsToUninit rb.x1 128))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗
          stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ ptsTo rb.x1 .full statBytes)) :=
  of_rawStepAt4 (step_sys_fstat_stdio_0_uninit_raw halign hnr hfd hopen)

/-- `SYS_fstat` (`80`) on open `.stdio` `fd ≥ 1` into uninitialized 128-byte buffer. -/
theorem step_sys_fstat_stdio_fd_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {dq : Dfrac} {desc : FdEntry}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_FSTAT)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd) (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .stdio)
    (allBytes : Option (List (BitVec 8)) := none) :
    let k := if desc.accMode.canRead then kIn else if fd == 2#64 then kErr else kOut
    let statBytes := match k with
      | .regFile => encodeLinuxStat (.file (List.replicate (pos + avail.length + queue.flatten.length) 0#8))
      | k' => AsmCore.encodeGenericStdioStat k'
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ fdOwn fd dq desc ∗
          stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ ptsToUninit rb.x1 128))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗ fdOwn fd dq desc ∗
          stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ ptsTo rb.x1 .full statBytes)) :=
  of_rawStepAt4 (step_sys_fstat_stdio_fd_uninit_raw (dq := dq.toIris) halign hnr hfd hfd_lt hkind)

/-- `SYS_lseek` (`62`) on non-seekable `stdin` (`W0 = 0`, `.pipe` or `.tty`) returns `-ESPIPE`. -/
theorem step_sys_lseek_stdio_espipe_0 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_LSEEK) (hfd : rb.x0.truncate 32 = 0#32)
    (hopen : (closed &&& 1#3) = 0#3 := by decide) (hnot_reg : kIn = .pipe ∨ kIn = .tty)
    (allBytes : Option (List (BitVec 8)) := none) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ stdinInteractive pos avail queue kIn kOut kErr closed allBytes))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := -ESPIPE } ∗ stdinInteractive pos avail queue kIn kOut kErr closed allBytes)) :=
  of_rawStepAt4 (step_sys_lseek_stdio_espipe_0_raw halign hnr hfd hopen hnot_reg)

/-- `SYS_lseek` (`62`) on non-seekable `.stdio` `fd ≥ 1` (`.pipe` or `.tty`) returns `-ESPIPE`. -/
theorem step_sys_lseek_stdio_espipe_fd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {dq : Dfrac} {desc : FdEntry}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_LSEEK)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd) (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .stdio)
    (hnot_reg : (if desc.accMode.canRead then kIn else if fd == 2#64 then kErr else kOut) = .pipe ∨
      (if desc.accMode.canRead then kIn else if fd == 2#64 then kErr else kOut) = .tty)
    (allBytes : Option (List (BitVec 8)) := none) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ fdOwn fd dq desc ∗ stdinInteractive pos avail queue kIn kOut kErr closed allBytes))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := -ESPIPE } ∗ fdOwn fd dq desc ∗
          stdinInteractive pos avail queue kIn kOut kErr closed allBytes)) :=
  of_rawStepAt4 (step_sys_lseek_stdio_espipe_fd_raw (dq := dq.toIris) halign hnr hfd hfd_lt hkind hnot_reg)

/-- Forward in-bounds `SYS_lseek` (`SEEK_CUR`) on `.regFile` `stdin` (`W0 = 0`). -/
theorem step_sys_lseek_stdio_regfile_cur_0 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {pos off : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kOut kErr : StdioKind} {closed : BitVec 3}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_LSEEK) (hfd : rb.x0.truncate 32 = 0#32)
    (hopen : (closed &&& 1#3) = 0#3 := by decide)
    (hwhence : rb.x2.truncate 32 = SEEK_CUR_W32) (hoff : rb.x1.toInt = (off : Int))
    (hin_bounds : off ≤ avail.length + queue.flatten.length)
    (hsafe : pos + off < FS_SAFE_MAX_FILESIZE)
    (allBytes : Option (List (BitVec 8)) := none) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ stdinInteractive pos avail queue .regFile kOut kErr closed allBytes))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := BitVec.ofNat 64 (pos + off) } ∗
          stdinInteractive (pos + off) ((avail ++ queue.flatten).drop off) [] .regFile kOut kErr closed allBytes)) :=
  of_rawStepAt4 (step_sys_lseek_stdio_regfile_cur_0_raw halign hnr hfd hopen hwhence hoff hin_bounds hsafe)

/-- Forward in-bounds `SYS_lseek` (`SEEK_CUR`) on dup'd `.regFile` `.stdio` `fd ≥ 3`. -/
theorem step_sys_lseek_stdio_regfile_cur_dup {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {desc : FdEntry}
    {pos off : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kOut kErr : StdioKind} {closed : BitVec 3}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_LSEEK)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_3 : 3 ≤ fd.toNat) (hfd_lt : fd.toNat < FsState.maxOpenFds)
    (hkind : desc.kind = .stdio) (hread : desc.accMode.canRead = true)
    (hwhence : rb.x2.truncate 32 = SEEK_CUR_W32) (hoff : rb.x1.toInt = (off : Int))
    (hin_bounds : off ≤ avail.length + queue.flatten.length)
    (hsafe : pos + off < FS_SAFE_MAX_FILESIZE)
    (allBytes : Option (List (BitVec 8)) := none) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ fdOwn fd .full desc ∗ stdinInteractive pos avail queue .regFile kOut kErr closed allBytes))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := BitVec.ofNat 64 (pos + off) } ∗
          fdOwn fd .full { desc with offset := pos + off } ∗
          stdinInteractive (pos + off) ((avail ++ queue.flatten).drop off) [] .regFile kOut kErr closed allBytes)) :=
  of_rawStepAt4 (step_sys_lseek_stdio_regfile_cur_dup_raw halign hnr hfd hfd_3 hfd_lt hkind hread hwhence hoff hin_bounds hsafe)

/-- Backward in-bounds `SYS_lseek` (`SEEK_CUR`) on `.regFile` `stdin` (`W0 = 0`) with tracked
    full byte history `some allBytes`. -/
theorem step_sys_lseek_stdio_regfile_cur_0_back {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {pos off : Nat} {avail allBytes : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kOut kErr : StdioKind} {closed : BitVec 3}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_LSEEK) (hfd : rb.x0.truncate 32 = 0#32)
    (hopen : (closed &&& 1#3) = 0#3 := by decide)
    (hwhence : rb.x2.truncate 32 = SEEK_CUR_W32) (hoff : rb.x1.toInt = -(off : Int))
    (hin_bounds : off ≤ pos)
    (hsafe : pos < FS_SAFE_MAX_FILESIZE) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ stdinInteractive pos avail queue .regFile kOut kErr closed (some allBytes)))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := BitVec.ofNat 64 (pos - off) } ∗
          stdinInteractive (pos - off) (allBytes.drop (pos - off)) [] .regFile kOut kErr closed (some allBytes))) :=
  of_rawStepAt4 (step_sys_lseek_stdio_regfile_cur_0_back_raw halign hnr hfd hopen hwhence hoff hin_bounds hsafe)

/-- Backward in-bounds `SYS_lseek` (`SEEK_CUR`) on dup'd `.regFile` `.stdio` `fd ≥ 3` with
    tracked full byte history `some allBytes`. -/
theorem step_sys_lseek_stdio_regfile_cur_dup_back {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {desc : FdEntry}
    {pos off : Nat} {avail allBytes : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kOut kErr : StdioKind} {closed : BitVec 3}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_LSEEK)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_3 : 3 ≤ fd.toNat) (hfd_lt : fd.toNat < FsState.maxOpenFds)
    (hkind : desc.kind = .stdio) (hread : desc.accMode.canRead = true)
    (hwhence : rb.x2.truncate 32 = SEEK_CUR_W32) (hoff : rb.x1.toInt = -(off : Int))
    (hin_bounds : off ≤ pos)
    (hsafe : pos < FS_SAFE_MAX_FILESIZE) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ fdOwn fd .full desc ∗ stdinInteractive pos avail queue .regFile kOut kErr closed (some allBytes)))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := BitVec.ofNat 64 (pos - off) } ∗
          fdOwn fd .full { desc with offset := pos - off } ∗
          stdinInteractive (pos - off) (allBytes.drop (pos - off)) [] .regFile kOut kErr closed (some allBytes))) :=
  of_rawStepAt4 (step_sys_lseek_stdio_regfile_cur_dup_back_raw halign hnr hfd hfd_3 hfd_lt hkind hread hwhence hoff hin_bounds hsafe)

/-- `SYS_close` (`57`) on open interactive `stdin` (`W0 = 0`). -/
theorem step_sys_close_stdio_0 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_CLOSE) (hfd : rb.x0.truncate 32 = 0#32)
    (hopen : (closed &&& 1#3) = 0#3 := by decide)
    (allBytes : Option (List (BitVec 8)) := none) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ stdinInteractive pos avail queue kIn kOut kErr closed allBytes))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗
          stdinInteractive pos avail queue kIn kOut kErr (closed ||| 1#3) allBytes)) :=
  of_rawStepAt4 (step_sys_close_stdio_0_raw halign hnr hfd hopen)

/-- `SYS_close` (`57`) on open `stdout`/`stderr` (`fd ∈ {1, 2}`) in interactive channel mode. -/
theorem step_sys_close_stdio_12 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {desc : FdEntry}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {evs : List StdioChannelEvent}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_CLOSE)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd) (hfd12 : fd = 1#64 ∨ fd = 2#64)
    (hkind : desc.kind = .stdio) (hnot_read : desc.accMode.canRead = false)
    (allBytes : Option (List (BitVec 8)) := none) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ fdOwn fd .full desc ∗
          stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ channelTrace evs))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗
          stdinInteractive pos avail queue kIn kOut kErr (closed ||| (1#3 <<< fd.toNat)) allBytes ∗
          channelTrace evs)) :=
  of_rawStepAt4 (step_sys_close_stdio_12_raw halign hnr hfd hfd12 hkind hnot_read)

/-- `SYS_close` (`57`) on dup'd `.stdio` `fd ≥ 3`, restoring `fdCredit 1`. -/
theorem step_sys_close_stdio_dup {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {desc : FdEntry}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_CLOSE)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hrange : 3 ≤ fd.toNat ∧ fd.toNat < FsState.maxOpenFds)
    (hkind : desc.kind = .stdio)
    (allBytes : Option (List (BitVec 8)) := none) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ fdOwn fd .full desc ∗ stdinInteractive pos avail queue kIn kOut kErr closed allBytes))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗ fdCredit 1 ∗
          stdinInteractive pos avail queue kIn kOut kErr closed allBytes)) :=
  of_rawStepAt4 (step_sys_close_stdio_dup_raw halign hnr hfd hrange hkind)

/-- `SYS_fcntl` (`25`, `F_GETFD`) on `.stdio` `fd ≥ 1`. -/
theorem step_sys_fcntl_stdio_getfd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {dq : Dfrac} {desc : FdEntry}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_FCNTL)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd) (hfd_lt : fd.toNat < 2 ^ 31)
    (hcmd : rb.x1.truncate 32 = AsmCore.F_GETFD_W32) (hkind : desc.kind = .stdio) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ fdOwn fd dq desc))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := if desc.cloexec then 1#64 else 0#64 } ∗ fdOwn fd dq desc)) :=
  of_rawStepAt4 (step_sys_fcntl_stdio_getfd_raw (dq := dq.toIris) halign hnr hfd hfd_lt hcmd hkind)

/-- `SYS_fcntl` (`25`, `F_SETFD`) on `.stdio` `fd ≥ 1`. -/
theorem step_sys_fcntl_stdio_setfd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {desc : FdEntry}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_FCNTL)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd) (hfd_lt : fd.toNat < 2 ^ 31)
    (hcmd : rb.x1.truncate 32 = AsmCore.F_SETFD_W32) (hkind : desc.kind = .stdio) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ fdOwn fd .full desc))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗
          fdOwn fd .full { desc with cloexec := (rb.x2 &&& 1#64) != 0#64 })) :=
  of_rawStepAt4 (step_sys_fcntl_stdio_setfd_raw halign hnr hfd hfd_lt hcmd hkind)

/-- `SYS_fcntl` (`25`, `F_DUPFD`/`F_DUPFD_CLOEXEC`, `minFd = 3`) on open `stdin` (`W0 = 0`). -/
theorem step_sys_fcntl_dupfd_stdin_from3 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_FCNTL) (hfd : rb.x0.truncate 32 = 0#32)
    (hopen : (closed &&& 1#3) = 0#3 := by decide)
    (hcmd : rb.x1.truncate 32 = AsmCore.F_DUPFD_W32 ∨ rb.x1.truncate 32 = AsmCore.F_DUPFD_CLOEXEC_W32)
    (harg : rb.x2 = 3#64)
    (allBytes : Option (List (BitVec 8)) := none) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ fdCredit 1 ∗ stdinInteractive pos avail queue kIn kOut kErr closed allBytes))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ newFd : BitVec 64, ∃ₛ off0 : Nat,
          ⌜3 ≤ newFd.toNat ∧ newFd.toNat < FsState.maxOpenFds ∧ off0 ≤ allBytes.elim pos List.length⌝ ∗
          regsOwn { rb with x0 := newFd } ∗
          fdOwn newFd .full
            { path := "", accMode := .rdonly, append := false,
              cloexec := rb.x1.truncate 32 == AsmCore.F_DUPFD_CLOEXEC_W32,
              offset := off0, kind := .stdio } ∗
          stdinInteractive pos avail queue kIn kOut kErr closed allBytes)) :=
  of_rawStepAt4 (step_sys_fcntl_dupfd_stdin_from3_raw halign hnr hfd hopen hcmd harg)

/-- Clamped `SYS_read` (`63`) on a dup'd `.stdio` `stdin` descriptor `fd ≥ 3` in interactive mode. -/
theorem step_sys_read_stdio_dup_interactive_clamped {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {desc : FdEntry}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {evs : List StdioChannelEvent}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_READ)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd) (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .stdio) (hread : desc.accMode.canRead = true)
    (hzero : rb.x2.toNat = 0 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega)
    (allBytes : Option (List (BitVec 8)) := none) :
    let n := min rb.x2.toNat MAX_RW_COUNT
    let res := interactiveReadStep avail queue n
    let chunk := res.1
    let avail' := res.2.1
    let queue' := res.2.2
    let newOff := if (avail.isEmpty && decide (n > 0)) && queue.isEmpty then desc.offset else pos + chunk.length
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ ptsToUninit rb.x1 rb.x2.toNat ∗ fdOwn fd .full desc ∗
          stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ channelTrace evs))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
          ptsTo rb.x1 .full chunk ∗
          ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length) ∗
          fdOwn fd .full { desc with offset := newOff } ∗
          stdinInteractive (pos + chunk.length) avail' queue' kIn kOut kErr closed allBytes ∗
          channelTrace (evs ++ chunk.map .stdinByte))) :=
  of_rawStepAt4 (step_sys_read_stdio_dup_interactive_clamped_raw halign hnr hfd hfd_lt hkind hread hzero)

/-- Unclamped `SYS_read` (`63`, `rb.x2.toNat ≤ MAX_RW_COUNT`) on dup'd `.stdio` `stdin` `fd ≥ 3`. -/
theorem step_sys_read_stdio_dup_interactive {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {desc : FdEntry}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {evs : List StdioChannelEvent}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_READ)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd) (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .stdio) (hread : desc.accMode.canRead = true)
    (hmax : rb.x2.toNat ≤ MAX_RW_COUNT := by omega)
    (hzero : rb.x2.toNat = 0 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega)
    (allBytes : Option (List (BitVec 8)) := none) :
    let res := interactiveReadStep avail queue rb.x2.toNat
    let chunk := res.1
    let avail' := res.2.1
    let queue' := res.2.2
    let newOff := if (avail.isEmpty && decide (rb.x2.toNat > 0)) && queue.isEmpty then desc.offset else pos + chunk.length
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ ptsToUninit rb.x1 rb.x2.toNat ∗ fdOwn fd .full desc ∗
          stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ channelTrace evs))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
          ptsTo rb.x1 .full chunk ∗
          ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length) ∗
          fdOwn fd .full { desc with offset := newOff } ∗
          stdinInteractive (pos + chunk.length) avail' queue' kIn kOut kErr closed allBytes ∗
          channelTrace (evs ++ chunk.map .stdinByte))) := by
  have hcl := step_sys_read_stdio_dup_interactive_clamped (onExit := onExit) (fd := fd) (desc := desc)
    (pos := pos) (avail := avail) (queue := queue) (kIn := kIn) (kOut := kOut) (kErr := kErr)
    (closed := closed) (evs := evs) (allBytes := allBytes) halign hnr hfd hfd_lt hkind hread hzero
  dsimp only at hcl ⊢
  rwa [Nat.min_eq_left hmax] at hcl

/-- Two-segment `SYS_readv` (`65`) on open interactive `stdin` (`W0 = 0`). -/
theorem step_sys_readv2_stdin_interactive {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dqIov : Dfrac} {b0 b1 : BitVec 64} {l0 l1 : Nat}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {evs : List StdioChannelEvent}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_READV) (hfd : rb.x0.truncate 32 = 0#32)
    (hopen : (closed &&& 1#3) = 0#3 := by decide)
    (hvlen : (rb.x2.truncate 32).toNat = 2)
    (hvec_va : rb.x1.toNat + 32 ≤ USER_VA_LIMIT)
    (htotal : l0 + l1 ≤ MAX_RW_COUNT)
    (hz0 : l0 = 0 → b0.toNat ≤ USER_VA_LIMIT := by omega)
    (hz1 : l1 = 0 → b1.toNat ≤ USER_VA_LIMIT := by omega)
    (allBytes : Option (List (BitVec 8)) := none) :
    let res := interactiveReadv2Step avail queue l0 l1
    let c0 := res.1
    let c1 := res.2.1
    let avail' := res.2.2.1
    let queue' := res.2.2.2
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ ptsTo rb.x1 dqIov (encodeIovecLens [(b0, l0), (b1, l1)]) ∗
          ptsToUninit b0 l0 ∗ ptsToUninit b1 l1 ∗
          stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ channelTrace evs))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := BitVec.ofNat 64 (c0.length + c1.length) } ∗
          ptsTo rb.x1 dqIov (encodeIovecLens [(b0, l0), (b1, l1)]) ∗
          ptsTo b0 .full c0 ∗ ptsToUninit (b0 + BitVec.ofNat 64 c0.length) (l0 - c0.length) ∗
          ptsTo b1 .full c1 ∗ ptsToUninit (b1 + BitVec.ofNat 64 c1.length) (l1 - c1.length) ∗
          stdinInteractive (pos + c0.length + c1.length) avail' queue' kIn kOut kErr closed allBytes ∗
          channelTrace (evs ++ (c0 ++ c1).map .stdinByte))) :=
  of_rawStepAt4 (step_sys_readv2_stdin_interactive_raw (dqIov := dqIov.toIris)
    halign hnr hfd hopen hvlen hvec_va htotal hz0 hz1)

/-- Two-segment `SYS_readv` (`65`) on a dup'd `.stdio` `stdin` descriptor `fd ≥ 3`. -/
theorem step_sys_readv2_stdio_dup_interactive {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {desc : FdEntry}
    {dqIov : Dfrac} {b0 b1 : BitVec 64} {l0 l1 : Nat}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {evs : List StdioChannelEvent}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_READV)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd) (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .stdio) (hread : desc.accMode.canRead = true)
    (hvlen : (rb.x2.truncate 32).toNat = 2)
    (hvec_va : rb.x1.toNat + 32 ≤ USER_VA_LIMIT)
    (htotal : l0 + l1 ≤ MAX_RW_COUNT)
    (hz0 : l0 = 0 → b0.toNat ≤ USER_VA_LIMIT := by omega)
    (hz1 : l1 = 0 → b1.toNat ≤ USER_VA_LIMIT := by omega)
    (allBytes : Option (List (BitVec 8)) := none) :
    let res := interactiveReadv2Step avail queue l0 l1
    let c0 := res.1
    let c1 := res.2.1
    let avail' := res.2.2.1
    let queue' := res.2.2.2
    let newOff := if decide (l0 + l1 = 0) || ((avail.isEmpty && decide (l0 > 0)) && queue.isEmpty)
                  then desc.offset else pos + c0.length + c1.length
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ ptsTo rb.x1 dqIov (encodeIovecLens [(b0, l0), (b1, l1)]) ∗
          ptsToUninit b0 l0 ∗ ptsToUninit b1 l1 ∗ fdOwn fd .full desc ∗
          stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ channelTrace evs))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := BitVec.ofNat 64 (c0.length + c1.length) } ∗
          ptsTo rb.x1 dqIov (encodeIovecLens [(b0, l0), (b1, l1)]) ∗
          ptsTo b0 .full c0 ∗ ptsToUninit (b0 + BitVec.ofNat 64 c0.length) (l0 - c0.length) ∗
          ptsTo b1 .full c1 ∗ ptsToUninit (b1 + BitVec.ofNat 64 c1.length) (l1 - c1.length) ∗
          fdOwn fd .full { desc with offset := newOff } ∗
          stdinInteractive (pos + c0.length + c1.length) avail' queue' kIn kOut kErr closed allBytes ∗
          channelTrace (evs ++ (c0 ++ c1).map .stdinByte))) :=
  of_rawStepAt4 (step_sys_readv2_stdio_dup_interactive_raw (dqIov := dqIov.toIris)
    halign hnr hfd hfd_lt hkind hread hvlen hvec_va htotal hz0 hz1)

/-- Two-segment `SYS_readv` (`65`) on an open readable `.localFile` descriptor `fd ≥ 3`. -/
theorem step_sys_readv2_file {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {dqFs dqIov : Dfrac} {desc : FdEntry}
    {entries : FsPath → Option FsEntry} {content : List (BitVec 8)}
    {b0 b1 : BitVec 64} {l0 l1 : Nat}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_READV)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_3 : 3 ≤ fd.toNat) (hfd_lt : fd.toNat < FsState.maxOpenFds)
    (hkind : desc.kind = .localFile) (hread : desc.accMode.canRead = true)
    (hpath : (normalizePath desc.path).isEmpty = false)
    (hfile : entries (normalizePath desc.path) = some (.file content))
    (hvlen : (rb.x2.truncate 32).toNat = 2)
    (hvec_va : rb.x1.toNat + 32 ≤ USER_VA_LIMIT)
    (htotal : l0 + l1 ≤ MAX_RW_COUNT)
    (hlfs : desc.offset + (l0 + l1) ≤ MAX_LFS_FILESIZE)
    (hz0 : l0 = 0 → b0.toNat ≤ USER_VA_LIMIT := by omega)
    (hz1 : l1 = 0 → b1.toNat ≤ USER_VA_LIMIT := by omega) :
    let c0 := (content.drop desc.offset).take l0
    let c1 := (content.drop (desc.offset + c0.length)).take l1
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ ptsTo rb.x1 dqIov (encodeIovecLens [(b0, l0), (b1, l1)]) ∗
          ptsToUninit b0 l0 ∗ ptsToUninit b1 l1 ∗ fdOwn fd .full desc ∗ fsEntries dqFs entries))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := BitVec.ofNat 64 (c0.length + c1.length) } ∗
          ptsTo rb.x1 dqIov (encodeIovecLens [(b0, l0), (b1, l1)]) ∗
          ptsTo b0 .full c0 ∗ ptsToUninit (b0 + BitVec.ofNat 64 c0.length) (l0 - c0.length) ∗
          ptsTo b1 .full c1 ∗ ptsToUninit (b1 + BitVec.ofNat 64 c1.length) (l1 - c1.length) ∗
          fdOwn fd .full { desc with offset := desc.offset + c0.length + c1.length } ∗
          fsEntries dqFs entries)) :=
  of_rawStepAt4 (step_sys_readv2_file_raw (dqFs := dqFs.toIris) (dqIov := dqIov.toIris)
    halign hnr hfd hfd_3 hfd_lt hkind hread hpath hfile hvlen hvec_va htotal hlfs hz0 hz1)

/-- `SYS_ppoll` (`73`) with `nfds = 0`, zero `timespec`, and `sigmask = 0`. -/
theorem step_sys_ppoll_zero {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dqTsp : Dfrac} {tspBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_PPOLL)
    (hnfds0 : (rb.x1.truncate 32).toNat = 0)
    (htsp_ne : rb.x2 ≠ 0#64)
    (htsp_nowrap : rb.x2.toNat + 16 ≤ 2 ^ 64)
    (htsp_len : tspBs.length = 16)
    (htsp_sec : word64OfBytesLE tspBs 0 = 0#64)
    (htsp_nsec : word64OfBytesLE tspBs 8 = 0#64)
    (hsigmask : rb.x3 = 0#64)
    (hufds_va : rb.x0.toNat ≤ USER_VA_LIMIT := by omega) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ regsOwn rb ∗ ptsTo rb.x2 dqTsp tspBs)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn { rb with x0 := 0#64 } ∗ ptsTo rb.x2 dqTsp tspBs) :=
  of_rawStepAt4 (step_sys_ppoll_zero_raw (dqTsp := dqTsp.toIris)
    halign hnr hnfds0 htsp_ne htsp_nowrap htsp_len htsp_sec htsp_nsec hsigmask hufds_va)

/-- `SYS_ppoll` (`73`) on open stdio descriptors `{0, 1, 2}` with zero `timespec` and `sigmask = 0`
    (clearing `revents` in `ufdsBs` via `ppollClearRevents` when no readiness bits are requested). -/
theorem step_sys_ppoll_stdio {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {ufdsBs tspBs rem : List (BitVec 8)}
    {dqTsp dq1 dq2 : Dfrac} {e1 e2 : FdEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_PPOLL)
    (hnfds_pos : 0 < (rb.x1.truncate 32).toNat)
    (hnfds_max : (rb.x1.truncate 32).toNat ≤ FsState.maxOpenFds)
    (hufds_nowrap : rb.x0.toNat + (rb.x1.truncate 32).toNat * 8 ≤ 2 ^ 64)
    (hufds_valid : ValidPpollStdioBuf (rb.x1.truncate 32).toNat ufdsBs)
    (htsp_ne : rb.x2 ≠ 0#64)
    (htsp_nowrap : rb.x2.toNat + 16 ≤ 2 ^ 64)
    (htsp_len : tspBs.length = 16)
    (htsp_sec : word64OfBytesLE tspBs 0 = 0#64)
    (htsp_nsec : word64OfBytesLE tspBs 8 = 0#64)
    (hsigmask : rb.x3 = 0#64)
    (he1 : e1.kind = .stdio ∨ e1.kind = .localFile)
    (he2 : e2.kind = .stdio ∨ e2.kind = .localFile) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ ptsTo rb.x0 .full ufdsBs ∗ ptsTo rb.x2 dqTsp tspBs ∗
         stdinStream rem ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗ ptsTo rb.x0 .full (ppollClearRevents ufdsBs) ∗
         ptsTo rb.x2 dqTsp tspBs ∗ stdinStream rem ∗ fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2)) := by
  simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_ppoll_stdio_raw (dqTsp := dqTsp.toIris) (dq1 := dq1.toIris) (dq2 := dq2.toIris)
      halign hnr hnfds_pos hnfds_max hufds_nowrap hufds_valid
      htsp_ne htsp_nowrap htsp_len htsp_sec htsp_nsec hsigmask he1 he2)

/-- `SYS_ppoll` (`73`) probing `nfds` (`1 ≤ nfds ≤ 1024`) open standard descriptors `{0, 1, 2}`
    in interactive mode (`stdinInteractive` with `(closed &&& 1#3) = 0#3`), with `events = 0`,
    zero 16-byte `timespec` at `tsp ≠ 0`, and `sigmask = 0`: clears every entry's `revents` to
    `0#16` (`ppollClearRevents ufdsBs`), returns `x0 = 0#64`, and preserves `stdinInteractive`. -/
theorem step_sys_ppoll_stdio_interactive {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {ufdsBs tspBs : List (BitVec 8)}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3}
    {dqTsp dq1 dq2 : Dfrac} {e1 e2 : FdEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_PPOLL)
    (hnfds_pos : 0 < (rb.x1.truncate 32).toNat)
    (hnfds_max : (rb.x1.truncate 32).toNat ≤ FsState.maxOpenFds)
    (hufds_nowrap : rb.x0.toNat + (rb.x1.truncate 32).toNat * 8 ≤ 2 ^ 64)
    (hufds_valid : ValidPpollStdioBuf (rb.x1.truncate 32).toNat ufdsBs)
    (htsp_ne : rb.x2 ≠ 0#64)
    (htsp_nowrap : rb.x2.toNat + 16 ≤ 2 ^ 64)
    (htsp_len : tspBs.length = 16)
    (htsp_sec : word64OfBytesLE tspBs 0 = 0#64)
    (htsp_nsec : word64OfBytesLE tspBs 8 = 0#64)
    (hsigmask : rb.x3 = 0#64)
    (hopen0 : (closed &&& 1#3) = 0#3)
    (he1 : e1.kind = .stdio ∨ e1.kind = .localFile)
    (he2 : e2.kind = .stdio ∨ e2.kind = .localFile)
    (allBytes : Option (List (BitVec 8)) := none) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ ptsTo rb.x0 .full ufdsBs ∗ ptsTo rb.x2 dqTsp tspBs ∗
         stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗
         fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗ ptsTo rb.x0 .full (ppollClearRevents ufdsBs) ∗
         ptsTo rb.x2 dqTsp tspBs ∗
         stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗
         fdOwn 1#64 dq1 e1 ∗ fdOwn 2#64 dq2 e2)) := by
  simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_ppoll_stdio_interactive_raw (dqTsp := dqTsp.toIris) (dq1 := dq1.toIris) (dq2 := dq2.toIris)
      halign hnr hnfds_pos hnfds_max hufds_nowrap hufds_valid
      htsp_ne htsp_nowrap htsp_len htsp_sec htsp_nsec hsigmask hopen0 he1 he2)

/-- `SYS_rt_sigaction` (`134`) query with `act = 0` and `oldact = 0` (`sigsetsize = 8`). -/
theorem step_sys_rt_sigaction_query_null {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGACTION)
    (hsig_pos : (rb.x0.truncate 32).sle 0#32 = false)
    (hsig_le : (rb.x0.truncate 32).toNat ≤ 64)
    (hact : rb.x1 = 0#64)
    (hold : rb.x2 = 0#64)
    (hsz : rb.x3 = 8#64) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn { rb with x0 := 0#64 }) :=
  of_rawStepAt4 (step_sys_rt_sigaction_query_null_raw halign hnr hsig_pos hsig_le hact hold hsz)

/-- `SYS_rt_sigaction` (`134`) installing `actBs` with `oldact = 0` (`sigsetsize = 8`). -/
theorem step_sys_rt_sigaction_set_null {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {acts : BitVec 32 → SigAction} {dq : Dfrac} {actBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGACTION)
    (hact_ne : rb.x1 ≠ 0#64)
    (hact_nowrap : rb.x1.toNat + 32 ≤ 2 ^ 64)
    (hvalid : ValidRtSigactionSet (rb.x0.truncate 32) actBs)
    (hold : rb.x2 = 0#64)
    (hsz : rb.x3 = 8#64)
    (hnoflush : rb.x0.truncate 32 ≠ LINUX_SIGABRT ∨ word64OfBytesLE actBs 0 ≠ SIG_IGN := by
      first | exact Or.inl (by decide) | exact Or.inr (by decide) | assumption) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ sigActionsOwn acts ∗ ptsTo rb.x1 dq actBs))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗
         sigActionsOwn (updateSigActions acts (rb.x0.truncate 32) (evalRtSigactionUpdate actBs)) ∗
         ptsTo rb.x1 dq actBs)) :=
  of_rawStepAt4 (step_sys_rt_sigaction_set_null_raw (dq := dq.toIris)
    halign hnr hact_ne hact_nowrap hvalid hold hsz hnoflush)

/-- `SYS_rt_sigaction` (`134`) installing `actBs` and writing previous `acts (rb.x0.truncate 32)`
    into `oldact` (`32` B). -/
theorem step_sys_rt_sigaction_set_old {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {acts : BitVec 32 → SigAction} {dq : Dfrac} {actBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGACTION)
    (hact_ne : rb.x1 ≠ 0#64)
    (hact_nowrap : rb.x1.toNat + 32 ≤ 2 ^ 64)
    (hvalid : ValidRtSigactionSet (rb.x0.truncate 32) actBs)
    (hold_ne : rb.x2 ≠ 0#64)
    (hold_nowrap : rb.x2.toNat + 32 ≤ 2 ^ 64)
    (hsz : rb.x3 = 8#64)
    (hnoflush : rb.x0.truncate 32 ≠ LINUX_SIGABRT ∨ word64OfBytesLE actBs 0 ≠ SIG_IGN := by
      first | exact Or.inl (by decide) | exact Or.inr (by decide) | assumption) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ sigActionsOwn acts ∗ ptsTo rb.x1 dq actBs ∗ ptsToUninit rb.x2 32))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗
         sigActionsOwn (updateSigActions acts (rb.x0.truncate 32) (evalRtSigactionUpdate actBs)) ∗
         ptsTo rb.x1 dq actBs ∗
         ptsTo rb.x2 .full (SigAction.toBytes (acts (rb.x0.truncate 32))))) := by
  simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_rt_sigaction_set_old_raw (dq := dq.toIris)
      halign hnr hact_ne hact_nowrap hvalid hold_ne hold_nowrap hsz hnoflush)

/-- `SYS_rt_sigaction` (`134`) querying previous action (`act = 0`) into `oldact` (`32` B). -/
theorem step_sys_rt_sigaction_query_old {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGACTION)
    (hsig_pos : (rb.x0.truncate 32).sle 0#32 = false)
    (hsig_le : (rb.x0.truncate 32).toNat ≤ 64)
    (hact : rb.x1 = 0#64)
    (hold_ne : rb.x2 ≠ 0#64)
    (hold_nowrap : rb.x2.toNat + 32 ≤ 2 ^ 64)
    (hsz : rb.x3 = 8#64) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ ptsToUninit rb.x2 32))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ oldSa : SigAction,
          regsOwn { rb with x0 := 0#64 } ∗ ptsTo rb.x2 .full (SigAction.toBytes oldSa))) := by
  simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_rt_sigaction_query_old_raw halign hnr hsig_pos hsig_le hact hold_ne hold_nowrap hsz)

/-- `SYS_rt_sigaction` (`134`) querying `acts (rb.x0.truncate 32)` (`act = 0`) into `oldact` (`32` B)
    under `sigActionsOwn acts`. -/
theorem step_sys_rt_sigaction_query_old_own {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {acts : BitVec 32 → SigAction}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGACTION)
    (hsig_pos : (rb.x0.truncate 32).sle 0#32 = false)
    (hsig_le : (rb.x0.truncate 32).toNat ≤ 64)
    (hact : rb.x1 = 0#64)
    (hold_ne : rb.x2 ≠ 0#64)
    (hold_nowrap : rb.x2.toNat + 32 ≤ 2 ^ 64)
    (hsz : rb.x3 = 8#64) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ sigActionsOwn acts ∗ ptsToUninit rb.x2 32))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗ sigActionsOwn acts ∗
         ptsTo rb.x2 .full (SigAction.toBytes (acts (rb.x0.truncate 32))))) := by
  simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_rt_sigaction_query_old_own_raw halign hnr hsig_pos hsig_le hact hold_ne hold_nowrap hsz)

/-- `SYS_sigaltstack` (`132`) query with `uss = 0` and `uoss = 0`. -/
theorem step_sys_sigaltstack_query_null {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {sas : SigAltStack}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_SIGALTSTACK)
    (huss : rb.x0 = 0#64)
    (huoss : rb.x1 = 0#64) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ sigAltStackOwn sas))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ (regsOwn { rb with x0 := 0#64 } ∗ sigAltStackOwn sas)) :=
  of_rawStepAt4 (step_sys_sigaltstack_query_null_raw halign hnr huss huoss)

/-- `SYS_sigaltstack` (`132`) query with `uss = 0` writing `sas.toBytes rb.sp` into `uoss` (`24` B). -/
theorem step_sys_sigaltstack_query_uoss {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {sas : SigAltStack}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_SIGALTSTACK)
    (huss : rb.x0 = 0#64)
    (huoss_ne : rb.x1 ≠ 0#64)
    (huoss_nowrap : rb.x1.toNat + 24 ≤ 2 ^ 64) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ sigAltStackOwn sas ∗ ptsToUninit rb.x1 24))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗ sigAltStackOwn sas ∗
         ptsTo rb.x1 .full (sas.toBytes rb.sp))) := by
  simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_sigaltstack_query_uoss_raw halign hnr huss huoss_ne huoss_nowrap)

/-- `SYS_sigaltstack` (`132`) installing `ussBs` with `uoss = 0`. -/
theorem step_sys_sigaltstack_set_null {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {sas : SigAltStack} {dq : Dfrac} {ussBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_SIGALTSTACK)
    (huss_ne : rb.x0 ≠ 0#64)
    (huss_nowrap : rb.x0.toNat + 24 ≤ 2 ^ 64)
    (hvalid : ValidSigAltStackSet sas rb.sp ussBs)
    (huoss : rb.x1 = 0#64) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ sigAltStackOwn sas ∗ ptsTo rb.x0 dq ussBs))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗
         sigAltStackOwn (evalSigAltStackUpdate ussBs) ∗ ptsTo rb.x0 dq ussBs)) :=
  of_rawStepAt4 (step_sys_sigaltstack_set_null_raw (dq := dq.toIris)
    halign hnr huss_ne huss_nowrap hvalid huoss)

/-- `SYS_sigaltstack` (`132`) installing `ussBs` and writing previous `sas.toBytes rb.sp` into `uoss`. -/
theorem step_sys_sigaltstack_set_uoss {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {sas : SigAltStack} {dq : Dfrac} {ussBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_SIGALTSTACK)
    (huss_ne : rb.x0 ≠ 0#64)
    (huss_nowrap : rb.x0.toNat + 24 ≤ 2 ^ 64)
    (hvalid : ValidSigAltStackSet sas rb.sp ussBs)
    (huoss_ne : rb.x1 ≠ 0#64)
    (huoss_nowrap : rb.x1.toNat + 24 ≤ 2 ^ 64) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ sigAltStackOwn sas ∗ ptsTo rb.x0 dq ussBs ∗ ptsToUninit rb.x1 24))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗
         sigAltStackOwn (evalSigAltStackUpdate ussBs) ∗
         ptsTo rb.x0 dq ussBs ∗ ptsTo rb.x1 .full (sas.toBytes rb.sp))) := by
  simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_sigaltstack_set_uoss_raw (dq := dq.toIris)
      halign hnr huss_ne huss_nowrap hvalid huoss_ne huoss_nowrap)

/-- `SYS_brk` (`214`) query (`rb.x0 = 0` or `rb.x0 < brkStart`): returns `curBrk`. -/
theorem step_sys_brk_query {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {brkStart curBrk : BitVec 64}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_BRK)
    (hq : rb.x0 = 0#64 ∨ rb.x0.ult brkStart = true) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ brkOwn brkStart curBrk))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ (regsOwn { rb with x0 := curBrk } ∗ brkOwn brkStart curBrk)) :=
  of_rawStepAt4Oom (step_sys_brk_query_raw halign hnr hq)

/-- `SYS_brk` (`214`) same-page or grow at VA granularity `g`: consumes `physMem growBytes` and `vaSlotsAt g 2`, producing `ptsToUninit ∗ anonRange` on success or preserving inputs on failure. -/
theorem step_sys_brk_at (g : VaGranularity) {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {brkStart curBrk : BitVec 64}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_BRK)
    (hne0 : rb.x0 ≠ 0#64)
    (hge_start : rb.x0.ult brkStart = false)
    (hnosh : Arm64.pageAlignUp curBrk.toNat ≤ Arm64.pageAlignUp rb.x0.toNat)
    (hgrow_slot : Arm64.pageAlignUp rb.x0.toNat - Arm64.pageAlignUp curBrk.toNat ≤ g.slotBytes) :
    let oldPage := Arm64.pageAlignUp curBrk.toNat
    let newPage := Arm64.pageAlignUp rb.x0.toNat
    let growBytes := newPage - oldPage
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ brkOwn brkStart curBrk ∗ physMem growBytes ∗ vaSlotsAt g 2))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        ((regsOwn { rb with x0 := rb.x0 } ∗ brkOwn brkStart rb.x0 ∗
          ptsToUninit (BitVec.ofNat 64 oldPage) growBytes ∗
          anonRange (BitVec.ofNat 64 oldPage) growBytes) ∨ₛ
         (regsOwn { rb with x0 := curBrk } ∗ brkOwn brkStart curBrk ∗
          physMem growBytes ∗ vaSlotsAt g 2))) :=
  of_rawStepAt4Oom (step_sys_brk_raw_at g halign hnr hne0 hge_start hnosh hgrow_slot)

/-- `SYS_brk` (`214`) same-page or grow (`brkStart ≤ rb.x0`, `oldPage ≤ newPage`,
    `newPage - oldPage ≤ 2 ^ 36`): disjunctively either succeeds (mapping `[oldPage, newPage)` as
    `ptsToUninit ∗ anonRange`) or fails on VMA collision (preserving `brkOwn`, `physMem`, `vaSlots`
    and returning `curBrk`). -/
theorem step_sys_brk {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {brkStart curBrk : BitVec 64}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_BRK)
    (hne0 : rb.x0 ≠ 0#64)
    (hge_start : rb.x0.ult brkStart = false)
    (hnosh : Arm64.pageAlignUp curBrk.toNat ≤ Arm64.pageAlignUp rb.x0.toNat)
    (hgrow36 : Arm64.pageAlignUp rb.x0.toNat - Arm64.pageAlignUp curBrk.toNat ≤ 2 ^ 36) :
    let oldPage := Arm64.pageAlignUp curBrk.toNat
    let newPage := Arm64.pageAlignUp rb.x0.toNat
    let growBytes := newPage - oldPage
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ brkOwn brkStart curBrk ∗ physMem growBytes ∗ vaSlots 2))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        ((regsOwn { rb with x0 := rb.x0 } ∗ brkOwn brkStart rb.x0 ∗
          ptsToUninit (BitVec.ofNat 64 oldPage) growBytes ∗
          anonRange (BitVec.ofNat 64 oldPage) growBytes) ∨ₛ
         (regsOwn { rb with x0 := curBrk } ∗ brkOwn brkStart curBrk ∗
          physMem growBytes ∗ vaSlots 2))) := by
  simpa only [vaSlotsAt_gib64] using step_sys_brk_at .gib64 halign hnr hne0 hge_start hnosh hgrow36

/-- Anonymous `SYS_mmap` (`222`) with `PROT_NONE` at VA granularity `g`: consumes `vaSlotsAt g 2` (zero `physMem`), producing `protNoneRange base size ∗ anonRange base size`. -/
theorem step_sys_mmap_anon_protNone_at (g : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat)
    (hsize_slot : Arm64.pageAlignUp rb.x1.toNat ≤ g.slotBytes)
    (hprot : rb.x2 = MMAP_PROT_NONE)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ vaSlotsAt g 2))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ base : BitVec 64,
          ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
           base.toNat + size ≤ USER_VA_LIMIT⌝ ∗
          regsOwn { rb with x0 := base } ∗
          protNoneRange base size ∗
          anonRange base size)) :=
  of_rawStepAt4Oom (step_sys_mmap_anon_protNone_raw_at g halign hnr hlen_pos
    (Nat.le_trans hsize_slot g.slotBytes_le_maxVmaBytes) hprot hflags hoff0)

/-- Anonymous `SYS_mmap` (`222`) with `PROT_NONE`: consumes `0` `physMem` and `vaSlots 2`,
    producing `protNoneRange base size ∗ anonRange base size`. -/
theorem step_sys_mmap_anon_protNone {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat)
    (hsize36 : Arm64.pageAlignUp rb.x1.toNat ≤ 2 ^ 36)
    (hprot : rb.x2 = MMAP_PROT_NONE)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ vaSlots 2))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ base : BitVec 64,
          ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
           base.toNat + size ≤ USER_VA_LIMIT⌝ ∗
          regsOwn { rb with x0 := base } ∗
          protNoneRange base size ∗
          anonRange base size)) := by
  simpa only [vaSlotsAt_gib64] using
    step_sys_mmap_anon_protNone_at .gib64 halign hnr hlen_pos hsize36 hprot hflags hoff0

/-- Unlimited-size OOM-mode anonymous `SYS_mmap` (`222`) with `PROT_NONE`: requires
    `oomAllowed ∗ vaSlots 1` (zero physical memory, zero VA slot consumption, no upper bound on
    `rb.x1.toNat`), returning `oomAllowed ∗ vaSlots 1 ∗ protNoneRange base size ∗ anonRange base size`
    on success or transitioning to `.OutOfMemory` on virtual-address exhaustion. -/
theorem step_sys_mmap_anon_protNone_oom {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat)
    (hprot : rb.x2 = MMAP_PROT_NONE)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ oomAllowed ∗ vaSlots 1))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ base : BitVec 64,
          ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
           base.toNat + size ≤ USER_VA_LIMIT⌝ ∗
          regsOwn { rb with x0 := base } ∗
          oomAllowed ∗
          vaSlots 1 ∗
          protNoneRange base size ∗
          anonRange base size)) :=
  of_rawStepAt4Oom (step_sys_mmap_anon_protNone_oom_raw halign hnr hlen_pos hprot hflags hoff0)

/-- Anonymous `SYS_mmap` (`222`) with `PROT_READ | PROT_WRITE` at VA granularity `g`: consumes `physMem size` and `vaSlotsAt g 2`, producing `ptsToUninit base size ∗ anonRange base size`. -/
theorem step_sys_mmap_anon_rw_at (g : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat)
    (hsize_slot : Arm64.pageAlignUp rb.x1.toNat ≤ g.slotBytes)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ physMem size ∗ vaSlotsAt g 2))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ base : BitVec 64,
          ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
           base.toNat + size ≤ USER_VA_LIMIT⌝ ∗
          regsOwn { rb with x0 := base } ∗
          ptsToUninit base size ∗
          anonRange base size)) :=
  of_rawStepAt4Oom (step_sys_mmap_anon_rw_raw_at g halign hnr hlen_pos
    (Nat.le_trans hsize_slot g.slotBytes_le_maxVmaBytes) hprot hflags hoff0)

/-- Anonymous `SYS_mmap` (`222`) with `PROT_READ | PROT_WRITE`: consumes `physMem size` and
    `vaSlots 2`, producing `ptsToUninit base size ∗ anonRange base size`. -/
theorem step_sys_mmap_anon_rw {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat)
    (hsize36 : Arm64.pageAlignUp rb.x1.toNat ≤ 2 ^ 36)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ physMem size ∗ vaSlots 2))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ base : BitVec 64,
          ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
           base.toNat + size ≤ USER_VA_LIMIT⌝ ∗
          regsOwn { rb with x0 := base } ∗
          ptsToUninit base size ∗
          anonRange base size)) := by
  simpa only [vaSlotsAt_gib64] using
    step_sys_mmap_anon_rw_at .gib64 halign hnr hlen_pos hsize36 hprot hflags hoff0

/-- Zero-filled anonymous `SYS_mmap` (`222`, `PROT_READ | PROT_WRITE`) at VA granularity `g`: consumes `physMem size` and `vaSlotsAt g 2`, producing zeroed `ptsTo base .full` and `anonRange`. -/
theorem step_sys_mmap_anon_rw_zero_at (g : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat)
    (hsize_slot : Arm64.pageAlignUp rb.x1.toNat ≤ g.slotBytes)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ physMem size ∗ vaSlotsAt g 2))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ base : BitVec 64,
          ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
           base.toNat + size ≤ USER_VA_LIMIT⌝ ∗
          regsOwn { rb with x0 := base } ∗
          ptsTo base .full (List.replicate size 0#8) ∗
          anonRange base size)) := by
  intro size
  simp only [ptsTo_unseal]; simp only [Dfrac.toIris_full]
  exact of_rawStepAt4Oom (step_sys_mmap_anon_rw_zero_raw_at g halign hnr hlen_pos
    (Nat.le_trans hsize_slot g.slotBytes_le_maxVmaBytes) hprot hflags hoff0)

/-- Anonymous `SYS_mmap` (`222`) with `PROT_READ | PROT_WRITE`: consumes `physMem size` and
    `vaSlots 2`, producing zero-filled `ptsTo base .full (List.replicate size 0#8) ∗ anonRange base size`. -/
theorem step_sys_mmap_anon_rw_zero {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat)
    (hsize36 : Arm64.pageAlignUp rb.x1.toNat ≤ 2 ^ 36)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ physMem size ∗ vaSlots 2))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ base : BitVec 64,
          ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
           base.toNat + size ≤ USER_VA_LIMIT⌝ ∗
          regsOwn { rb with x0 := base } ∗
          ptsTo base .full (List.replicate size 0#8) ∗
          anonRange base size)) := by
  simpa only [vaSlotsAt_gib64] using
    step_sys_mmap_anon_rw_zero_at .gib64 halign hnr hlen_pos hsize36 hprot hflags hoff0

/-- Anonymous `SYS_mmap` (`222`) with `PROT_READ | PROT_WRITE` up to `3 * VaGranularity.gib2.slotBytes`
    (`6 GiB`) under `87,380`-slot `.gib2` pigeonhole reserve (`87380 ≤ k + 4`): consumes `physMem size`
    and `4` `.gib2` VA slots (`vaSlotsAt .gib2 (k + 4)` → `vaSlotsAt .gib2 k`), producing
    `ptsToUninit base size ∗ anonRange base size`. -/
theorem step_sys_mmap_anon_rw_gib2_triple {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {k : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat)
    (hsize : Arm64.pageAlignUp rb.x1.toNat ≤ 3 * VaGranularity.gib2.slotBytes)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64)
    (hk : 87380 ≤ k + 4 := by omega) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ physMem size ∗ vaSlotsAt .gib2 (k + 4)))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ base : BitVec 64,
          ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
           base.toNat + size ≤ USER_VA_LIMIT⌝ ∗
          regsOwn { rb with x0 := base } ∗
          ptsToUninit base size ∗
          anonRange base size ∗
          vaSlotsAt .gib2 k)) :=
  of_rawStepAt4Oom
    (step_sys_mmap_anon_rw_gib2_triple_raw halign hnr hlen_pos hsize hprot hflags hoff0 hk)

/-- Anonymous `SYS_mmap` (`222`) with `PROT_READ | PROT_WRITE` up to `3 * VaGranularity.gib2.slotBytes`
    (`6 GiB`) under `87,380`-slot `.gib2` pigeonhole reserve (`87380 ≤ k + 4`): consumes `physMem size`
    and `4` `.gib2` VA slots (`vaSlotsAt .gib2 (k + 4)` → `vaSlotsAt .gib2 k`), producing zero-filled
    `ptsTo base .full (List.replicate size 0#8) ∗ anonRange base size`. -/
theorem step_sys_mmap_anon_rw_zero_gib2_triple {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {k : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat)
    (hsize : Arm64.pageAlignUp rb.x1.toNat ≤ 3 * VaGranularity.gib2.slotBytes)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64)
    (hk : 87380 ≤ k + 4 := by omega) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ physMem size ∗ vaSlotsAt .gib2 (k + 4)))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ base : BitVec 64,
          ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
           base.toNat + size ≤ USER_VA_LIMIT⌝ ∗
          regsOwn { rb with x0 := base } ∗
          ptsTo base .full (List.replicate size 0#8) ∗
          anonRange base size ∗
          vaSlotsAt .gib2 k)) := by
  intro size
  simp only [ptsTo_unseal]; simp only [Dfrac.toIris_full]
  exact of_rawStepAt4Oom
    (step_sys_mmap_anon_rw_zero_gib2_triple_raw halign hnr hlen_pos hsize hprot hflags hoff0 hk)

/-- Anonymous `SYS_mmap` (`222`, `PROT_READ | PROT_WRITE`) up to `g.maxVmaBytes` with redeemable
    `vmaTokenAt g`. -/
theorem step_sys_mmap_anon_rw_vma_max_at (g : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat)
    (hsize_max : Arm64.pageAlignUp rb.x1.toNat ≤ g.maxVmaBytes)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ physMem size ∗ vaSlotsAt g 2))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ base : BitVec 64,
          ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
           base.toNat + size ≤ USER_VA_LIMIT⌝ ∗
          regsOwn { rb with x0 := base } ∗
          ptsToUninit base size ∗
          anonRange base size ∗
          vmaTokenAt g base size)) :=
  of_rawStepAt4Oom (step_sys_mmap_anon_rw_vma_raw_at g halign hnr hlen_pos hsize_max hprot hflags hoff0)

/-- Anonymous `SYS_mmap` (`222`, `PROT_READ | PROT_WRITE`) up to `g.maxLargeVmaBytes` with
    redeemable `vmaTokenAt g` and multi-slot VA accounting (`vmaTokenSlotCost g size` consumed
    from `k + vmaTokenSlotCost g size`). -/
theorem step_sys_mmap_anon_rw_vma_large_at (g : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {k : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat)
    (hsize : Arm64.pageAlignUp rb.x1.toNat ≤ g.maxLargeVmaBytes)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64)
    (hk_res : g.largeMmapReserve (Arm64.pageAlignUp rb.x1.toNat) ≤
      k + vmaTokenSlotCost g (Arm64.pageAlignUp rb.x1.toNat)) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ physMem size ∗ vaSlotsAt g (k + vmaTokenSlotCost g size)))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ base : BitVec 64,
          ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
           base.toNat + size ≤ USER_VA_LIMIT⌝ ∗
          regsOwn { rb with x0 := base } ∗
          ptsToUninit base size ∗
          anonRange base size ∗
          vmaTokenAt g base size ∗
          vaSlotsAt g k)) :=
  of_rawStepAt4Oom
    (step_sys_mmap_anon_rw_vma_large_raw_at g halign hnr hlen_pos hsize hprot hflags hoff0 hk_res)

/-- Anonymous `SYS_mmap` (`222`, `PROT_READ | PROT_WRITE`) at VA granularity `g` minting a redeemable `vmaTokenAt g base size` in exchange for `vaSlotsAt g 2`. -/
theorem step_sys_mmap_anon_rw_vma_at (g : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat)
    (hsize_slot : Arm64.pageAlignUp rb.x1.toNat ≤ g.slotBytes)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ physMem size ∗ vaSlotsAt g 2))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ base : BitVec 64,
          ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
           base.toNat + size ≤ USER_VA_LIMIT⌝ ∗
          regsOwn { rb with x0 := base } ∗
          ptsToUninit base size ∗
          anonRange base size ∗
          vmaTokenAt g base size)) :=
  step_sys_mmap_anon_rw_vma_max_at g halign hnr hlen_pos
    (Nat.le_trans hsize_slot g.slotBytes_le_maxVmaBytes) hprot hflags hoff0

/-- Anonymous `SYS_mmap` (`222`, `PROT_READ | PROT_WRITE`) with redeemable `vmaToken`:
    exchanges `vaSlots 2` for `vmaToken base size`, redeemable back into `vaSlots 2` upon
    `step_sys_munmap_vma`. -/
theorem step_sys_mmap_anon_rw_vma {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat)
    (hsize36 : Arm64.pageAlignUp rb.x1.toNat ≤ 2 ^ 36)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ physMem size ∗ vaSlots 2))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ base : BitVec 64,
          ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
           base.toNat + size ≤ USER_VA_LIMIT⌝ ∗
          regsOwn { rb with x0 := base } ∗
          ptsToUninit base size ∗
          anonRange base size ∗
          vmaToken base size)) := by
  simpa only [vaSlotsAt_gib64, vmaTokenAt_gib64] using
    step_sys_mmap_anon_rw_vma_at .gib64 halign hnr hlen_pos hsize36 hprot hflags hoff0

/-- Zero-filled anonymous `SYS_mmap` (`222`, `PROT_READ | PROT_WRITE`) up to `g.maxVmaBytes` with
    redeemable `vmaTokenAt g`. -/
theorem step_sys_mmap_anon_rw_zero_vma_max_at (g : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat)
    (hsize_max : Arm64.pageAlignUp rb.x1.toNat ≤ g.maxVmaBytes)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ physMem size ∗ vaSlotsAt g 2))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ base : BitVec 64,
          ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
           base.toNat + size ≤ USER_VA_LIMIT⌝ ∗
          regsOwn { rb with x0 := base } ∗
          ptsTo base .full (List.replicate size 0#8) ∗
          anonRange base size ∗
          vmaTokenAt g base size)) := by
  intro size
  simp only [ptsTo_unseal]; simp only [Dfrac.toIris_full]
  exact of_rawStepAt4Oom (step_sys_mmap_anon_rw_zero_vma_raw_at g halign hnr hlen_pos hsize_max hprot hflags hoff0)

/-- Zero-filled anonymous `SYS_mmap` (`222`, `PROT_READ | PROT_WRITE`) up to `g.maxLargeVmaBytes`
    with redeemable `vmaTokenAt g` and multi-slot VA accounting (`vmaTokenSlotCost g size`
    consumed from `k + vmaTokenSlotCost g size`). -/
theorem step_sys_mmap_anon_rw_zero_vma_large_at (g : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {k : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat)
    (hsize : Arm64.pageAlignUp rb.x1.toNat ≤ g.maxLargeVmaBytes)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64)
    (hk_res : g.largeMmapReserve (Arm64.pageAlignUp rb.x1.toNat) ≤
      k + vmaTokenSlotCost g (Arm64.pageAlignUp rb.x1.toNat)) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ physMem size ∗ vaSlotsAt g (k + vmaTokenSlotCost g size)))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ base : BitVec 64,
          ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
           base.toNat + size ≤ USER_VA_LIMIT⌝ ∗
          regsOwn { rb with x0 := base } ∗
          ptsTo base .full (List.replicate size 0#8) ∗
          anonRange base size ∗
          vmaTokenAt g base size ∗
          vaSlotsAt g k)) := by
  intro size
  simp only [ptsTo_unseal]; simp only [Dfrac.toIris_full]
  exact of_rawStepAt4Oom
    (step_sys_mmap_anon_rw_zero_vma_large_raw_at g halign hnr hlen_pos hsize hprot hflags hoff0 hk_res)

/-- Zero-filled anonymous `SYS_mmap` (`222`, `PROT_READ | PROT_WRITE`) at VA granularity `g` minting a redeemable `vmaTokenAt g base size` in exchange for `vaSlotsAt g 2`. -/
theorem step_sys_mmap_anon_rw_zero_vma_at (g : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat)
    (hsize_slot : Arm64.pageAlignUp rb.x1.toNat ≤ g.slotBytes)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ physMem size ∗ vaSlotsAt g 2))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ base : BitVec 64,
          ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
           base.toNat + size ≤ USER_VA_LIMIT⌝ ∗
          regsOwn { rb with x0 := base } ∗
          ptsTo base .full (List.replicate size 0#8) ∗
          anonRange base size ∗
          vmaTokenAt g base size)) :=
  step_sys_mmap_anon_rw_zero_vma_max_at g halign hnr hlen_pos
    (Nat.le_trans hsize_slot g.slotBytes_le_maxVmaBytes) hprot hflags hoff0

/-- Zero-filled anonymous `SYS_mmap` (`222`, `PROT_READ | PROT_WRITE`) with redeemable `vmaToken`:
    exchanges `vaSlots 2` for `vmaToken base size`, redeemable back into `vaSlots 2` upon
    `step_sys_munmap_vma`. -/
theorem step_sys_mmap_anon_rw_zero_vma {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hlen_pos : 0 < rb.x1.toNat)
    (hsize36 : Arm64.pageAlignUp rb.x1.toNat ≤ 2 ^ 36)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON ∨ rb.x3 = MMAP_FLAGS_PRIVATE_ANON_STACK)
    (hoff0 : rb.x5 = 0#64) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ physMem size ∗ vaSlots 2))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ base : BitVec 64,
          ⌜MMAP_MIN_ADDR ≤ base.toNat ∧ base.toNat % PAGE_SIZE = 0 ∧
           base.toNat + size ≤ USER_VA_LIMIT⌝ ∗
          regsOwn { rb with x0 := base } ∗
          ptsTo base .full (List.replicate size 0#8) ∗
          anonRange base size ∗
          vmaToken base size)) := by
  simpa only [vaSlotsAt_gib64, vmaTokenAt_gib64] using
    step_sys_mmap_anon_rw_zero_vma_at .gib64 halign hnr hlen_pos hsize36 hprot hflags hoff0

/-- `MAP_FIXED` anonymous `SYS_mmap` (`222`) with `PROT_NONE` overwriting `MunmapRegion P`:
    consumes `0` `vaSlots`, refunds `physMem refund`, and produces `protNoneRange ∗ anonRange`. -/
theorem step_sys_mmap_fixed_protNone {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {P : SepProp} {refund : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hprot : rb.x2 = MMAP_PROT_NONE)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON_FIXED)
    (hoff0 : rb.x5 = 0#64)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hmin : MMAP_MIN_ADDR ≤ rb.x0.toNat)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hreg : MunmapRegion P rb.x0 (Arm64.pageAlignUp rb.x1.toNat) refund) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ P))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := rb.x0 } ∗ protNoneRange rb.x0 size ∗
         anonRange rb.x0 size ∗ physMem refund)) := by
  obtain ⟨f, hraw, rfl⟩ := munmapRegion_to_raw hreg
  exact of_rawStepAt4Oom
    (step_sys_mmap_fixed_protNone_raw halign hnr hprot hflags hoff0 hpg hmin hlen_pos hlim hraw)

/-- `MAP_FIXED` anonymous `SYS_mmap` (`222`) with `PROT_READ | PROT_WRITE` overwriting
    `MunmapRegion P`: consumes `0` `vaSlots` and net `physMem (size - refund)`, producing
    `ptsToUninit ∗ anonRange`. -/
theorem step_sys_mmap_fixed_rw {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {P : SepProp} {refund : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON_FIXED)
    (hoff0 : rb.x5 = 0#64)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hmin : MMAP_MIN_ADDR ≤ rb.x0.toNat)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hreg : MunmapRegion P rb.x0 (Arm64.pageAlignUp rb.x1.toNat) refund) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ P ∗ physMem (size - refund)))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := rb.x0 } ∗ ptsToUninit rb.x0 size ∗ anonRange rb.x0 size)) := by
  obtain ⟨f, hraw, rfl⟩ := munmapRegion_to_raw hreg
  exact of_rawStepAt4Oom
    (step_sys_mmap_fixed_rw_raw halign hnr hprot hflags hoff0 hpg hmin hlen_pos hlim hraw)

/-- `SYS_mprotect` (`226`) with `len = 0`: returns `0` without modifying memory. -/
theorem step_sys_mprotect_zero {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MPROTECT)
    (hprot : rb.x2 = MMAP_PROT_NONE ∨ rb.x2 = MMAP_PROT_RW)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen0 : rb.x1 = 0#64)
    (hlim : rb.x0.toNat ≤ USER_VA_LIMIT) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn { rb with x0 := 0#64 }) :=
  of_rawStepAt4Oom (step_sys_mprotect_zero_raw halign hnr hprot hpg hlen0 hlim)

/-- `SYS_mprotect` (`226`) setting `PROT_NONE` on `ptsToUninit`: `0` charge, `0` refund,
    produces `protNoneRange`. -/
theorem step_sys_mprotect_uninit_to_protNone {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MPROTECT)
    (hprot : rb.x2 = MMAP_PROT_NONE)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ ptsToUninit rb.x0 size))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗ protNoneRange rb.x0 size)) :=
  of_rawStepAt4Oom (step_sys_mprotect_uninit_to_protNone_raw halign hnr hprot hpg hlen_pos hlim)

/-- `SYS_mprotect` (`226`) setting `PROT_READ | PROT_WRITE` on `protNoneRange`: charges
    `physMem size` and produces `ptsToUninit`. -/
theorem step_sys_mprotect_protNone_to_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MPROTECT)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ protNoneRange rb.x0 size ∗ physMem size))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗ ptsToUninit rb.x0 size)) :=
  of_rawStepAt4Oom (step_sys_mprotect_protNone_to_uninit_raw halign hnr hprot hpg hlen_pos hlim)

/-- `SYS_mprotect` (`226`) setting `PROT_READ | PROT_WRITE` on `ptsToUninit`: `0` charge,
    preserves `ptsToUninit`. -/
theorem step_sys_mprotect_uninit_to_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MPROTECT)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ ptsToUninit rb.x0 size))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗ ptsToUninit rb.x0 size)) :=
  of_rawStepAt4Oom (step_sys_mprotect_uninit_to_uninit_raw halign hnr hprot hpg hlen_pos hlim)

/-- `SYS_mprotect` (`226`) with `PROT_READ | PROT_EXEC` (`0x5`) on `codeAt rb.x0 bs`
    (`bs.length = Arm64.pageAlignUp rb.x1.toNat`): returns `0` without modifying memory or
    charging `physMem` (handles both `rb.x1 = 0` and `0 < rb.x1.toNat`). -/
theorem step_sys_mprotect_rx {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MPROTECT)
    (hprot : rb.x2 = MMAP_PROT_RX)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hbs_len : bs.length = Arm64.pageAlignUp rb.x1.toNat) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ codeAt rb.x0 bs))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗ codeAt rb.x0 bs)) :=
  of_rawStepAt4Oom (step_sys_mprotect_rx_raw halign hnr hprot hpg hlim hbs_len)

/-- `SYS_munmap` (`215`) on any composable `MunmapRegion P rb.x0 (Arm64.pageAlignUp rb.x1.toNat) refund`:
    unmaps the region, refunds `physMem refund`, and returns `0`. -/
theorem step_sys_munmap {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {P : SepProp} {refund : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MUNMAP)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hreg : MunmapRegion P rb.x0 (Arm64.pageAlignUp rb.x1.toNat) refund) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ P))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ (regsOwn { rb with x0 := 0#64 } ∗ physMem refund)) := by
  obtain ⟨f, hraw, rfl⟩ := munmapRegion_to_raw hreg
  exact of_rawStepAt4Oom (step_sys_munmap_raw halign hnr hpg hlen_pos hlim hraw)

/-- `SYS_mremap` (`216`, `MREMAP_MAYMOVE`) growing a mapping up to `g.slotBytes` at VA granularity `g`: moves or grows `ptsTo` + `ptsToUninit` + `anonRange`, or fails with `-ENOMEM` / `EFAULT_RET`. -/
theorem step_sys_mremap_maymove_at (g : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MREMAP)
    (hflags : rb.x3 = MREMAP_MAYMOVE)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hold_pos : 0 < rb.x1.toNat)
    (hnew_pos : 0 < rb.x2.toNat)
    (hgrow : Arm64.pageAlignUp rb.x1.toNat ≤ Arm64.pageAlignUp rb.x2.toNat)
    (hnew_slot : Arm64.pageAlignUp rb.x2.toNat ≤ g.slotBytes)
    (hold_lim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hbs_le : bs.length ≤ Arm64.pageAlignUp rb.x1.toNat) :
    let oldAligned := Arm64.pageAlignUp rb.x1.toNat
    let newAligned := Arm64.pageAlignUp rb.x2.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ ptsTo rb.x0 .full bs ∗
         ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
         anonRange rb.x0 oldAligned ∗ physMem (newAligned - oldAligned) ∗ vaSlotsAt g 2))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        ((∃ₛ newBase : BitVec 64,
            ⌜MMAP_MIN_ADDR ≤ newBase.toNat ∧ newBase.toNat % PAGE_SIZE = 0 ∧
             newBase.toNat + newAligned ≤ USER_VA_LIMIT⌝ ∗
            regsOwn { rb with x0 := newBase } ∗
            ptsTo newBase .full bs ∗
            ptsToUninit (newBase + BitVec.ofNat 64 bs.length) (newAligned - bs.length) ∗
            anonRange newBase newAligned) ∨ₛ
         (∃ₛ errRet : BitVec 64,
            ⌜errRet = -ENOMEM ∨ errRet = EFAULT_RET⌝ ∗
            regsOwn { rb with x0 := errRet } ∗
            ptsTo rb.x0 .full bs ∗
            ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
            anonRange rb.x0 oldAligned ∗ physMem (newAligned - oldAligned) ∗ vaSlotsAt g 2))) := by
  intro oldAligned newAligned
  simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4Oom
    (step_sys_mremap_maymove_raw_at g halign hnr hflags hpg hold_pos hnew_pos hgrow
      (Nat.le_trans hnew_slot g.slotBytes_le_maxVmaBytes) hold_lim hbs_le)

/-- `SYS_mremap` (`216`, `MREMAP_MAYMOVE`) growing `[rb.x0, rb.x0 + oldAligned)` (`ptsTo` prefix +
    `ptsToUninit` tail + `anonRange`) to `newAligned ≤ 2 ^ 36`: disjunctively either succeeds at
    `newBase` (preserving `bs` and zero-initializing the grown tail) or fails with `-ENOMEM` /
    `EFAULT_RET` leaving the old mapping, `physMem`, and `vaSlots 2` intact. -/
theorem step_sys_mremap_maymove {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MREMAP)
    (hflags : rb.x3 = MREMAP_MAYMOVE)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hold_pos : 0 < rb.x1.toNat)
    (hnew_pos : 0 < rb.x2.toNat)
    (hgrow : Arm64.pageAlignUp rb.x1.toNat ≤ Arm64.pageAlignUp rb.x2.toNat)
    (hnew36 : Arm64.pageAlignUp rb.x2.toNat ≤ 2 ^ 36)
    (hold_lim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hbs_le : bs.length ≤ Arm64.pageAlignUp rb.x1.toNat) :
    let oldAligned := Arm64.pageAlignUp rb.x1.toNat
    let newAligned := Arm64.pageAlignUp rb.x2.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ ptsTo rb.x0 .full bs ∗
         ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
         anonRange rb.x0 oldAligned ∗ physMem (newAligned - oldAligned) ∗ vaSlots 2))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        ((∃ₛ newBase : BitVec 64,
            ⌜MMAP_MIN_ADDR ≤ newBase.toNat ∧ newBase.toNat % PAGE_SIZE = 0 ∧
             newBase.toNat + newAligned ≤ USER_VA_LIMIT⌝ ∗
            regsOwn { rb with x0 := newBase } ∗
            ptsTo newBase .full bs ∗
            ptsToUninit (newBase + BitVec.ofNat 64 bs.length) (newAligned - bs.length) ∗
            anonRange newBase newAligned) ∨ₛ
         (∃ₛ errRet : BitVec 64,
            ⌜errRet = -ENOMEM ∨ errRet = EFAULT_RET⌝ ∗
            regsOwn { rb with x0 := errRet } ∗
            ptsTo rb.x0 .full bs ∗
            ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
            anonRange rb.x0 oldAligned ∗ physMem (newAligned - oldAligned) ∗ vaSlots 2))) := by
  simpa only [vaSlotsAt_gib64] using
    step_sys_mremap_maymove_at .gib64 halign hnr hflags hpg hold_pos hnew_pos hgrow hnew36 hold_lim hbs_le

/-- `SYS_munmap` (`215`) at VA granularity `g` redeeming `vmaTokenAt g` alongside `MunmapRegion P`: refunds both `physMem refund` and `vaSlotsAt g 2`. -/
theorem step_sys_munmap_vma_at (g : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {P : SepProp} {refund : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MUNMAP)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hreg : MunmapRegion P rb.x0 (Arm64.pageAlignUp rb.x1.toNat) refund) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ P ∗ vmaTokenAt g rb.x0 size))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗ physMem refund ∗ vaSlotsAt g 2)) := by
  intro size
  obtain ⟨f, hraw, rfl⟩ := munmapRegion_to_raw hreg
  exact of_rawStepAt4Oom (step_sys_munmap_vma_raw_at g halign hnr hpg hlen_pos hlim hraw)

/-- `SYS_munmap` (`215`) redeeming `vmaTokenAt g` into its exact `vmaTokenSlotCost g size`
    `vaSlotsAt g` credits (`2` everywhere except `.mib64` multi-slot mappings `> 64 MiB`, where
    it refunds `6`). -/
theorem step_sys_munmap_vma_exact_at (g : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {P : SepProp} {refund : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MUNMAP)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hreg : MunmapRegion P rb.x0 (Arm64.pageAlignUp rb.x1.toNat) refund) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ P ∗ vmaTokenAt g rb.x0 size))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗ physMem refund ∗
          vaSlotsAt g (vmaTokenSlotCost g size))) := by
  intro size
  obtain ⟨f, hraw, rfl⟩ := munmapRegion_to_raw hreg
  exact of_rawStepAt4Oom (step_sys_munmap_vma_exact_raw_at g halign hnr hpg hlen_pos hlim hraw)

/-- `SYS_munmap` (`215`) redeeming `vmaToken rb.x0 (Arm64.pageAlignUp rb.x1.toNat)` alongside
    `MunmapRegion P`: refunds both `physMem refund` and `vaSlots 2`. -/
theorem step_sys_munmap_vma {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {P : SepProp} {refund : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MUNMAP)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hreg : MunmapRegion P rb.x0 (Arm64.pageAlignUp rb.x1.toNat) refund) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ P ∗ vmaToken rb.x0 size))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗ physMem refund ∗ vaSlots 2)) := by
  simpa only [vaSlotsAt_gib64, vmaTokenAt_gib64] using
    step_sys_munmap_vma_at .gib64 halign hnr hpg hlen_pos hlim hreg

/-- `SYS_mremap` (`216`, `MREMAP_MAYMOVE`) up to `g.maxVmaBytes` with redeemable `vmaTokenAt g`. -/
theorem step_sys_mremap_maymove_vma_max_at (g : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MREMAP)
    (hflags : rb.x3 = MREMAP_MAYMOVE)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hold_pos : 0 < rb.x1.toNat)
    (hnew_pos : 0 < rb.x2.toNat)
    (hgrow : Arm64.pageAlignUp rb.x1.toNat ≤ Arm64.pageAlignUp rb.x2.toNat)
    (hnew_max : Arm64.pageAlignUp rb.x2.toNat ≤ g.maxVmaBytes)
    (hold_lim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hbs_le : bs.length ≤ Arm64.pageAlignUp rb.x1.toNat) :
    let oldAligned := Arm64.pageAlignUp rb.x1.toNat
    let newAligned := Arm64.pageAlignUp rb.x2.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ ptsTo rb.x0 .full bs ∗
         ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
         anonRange rb.x0 oldAligned ∗ vmaTokenAt g rb.x0 oldAligned ∗
         physMem (newAligned - oldAligned) ∗ vaSlotsAt g 2))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        ((∃ₛ newBase : BitVec 64,
            ⌜MMAP_MIN_ADDR ≤ newBase.toNat ∧ newBase.toNat % PAGE_SIZE = 0 ∧
             newBase.toNat + newAligned ≤ USER_VA_LIMIT⌝ ∗
            regsOwn { rb with x0 := newBase } ∗
            ptsTo newBase .full bs ∗
            ptsToUninit (newBase + BitVec.ofNat 64 bs.length) (newAligned - bs.length) ∗
            anonRange newBase newAligned ∗ vmaTokenAt g newBase newAligned ∗ vaSlotsAt g 2) ∨ₛ
         (∃ₛ errRet : BitVec 64,
            ⌜errRet = -ENOMEM ∨ errRet = EFAULT_RET⌝ ∗
            regsOwn { rb with x0 := errRet } ∗
            ptsTo rb.x0 .full bs ∗
            ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
            anonRange rb.x0 oldAligned ∗ vmaTokenAt g rb.x0 oldAligned ∗
            physMem (newAligned - oldAligned) ∗ vaSlotsAt g 2))) := by
  intro oldAligned newAligned
  simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4Oom
    (step_sys_mremap_maymove_vma_raw_at g halign hnr hflags hpg hold_pos hnew_pos hgrow hnew_max hold_lim hbs_le)

/-- `SYS_mremap` (`216`, `MREMAP_MAYMOVE`) up to `g.maxLargeVmaBytes` with redeemable
    `vmaTokenAt g` and multi-slot VA accounting (`delta := vmaTokenSlotCost g newAligned -
    vmaTokenSlotCost g oldAligned` slots consumed from `k + delta`). -/
theorem step_sys_mremap_maymove_vma_large_at (g : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {bs : List (BitVec 8)} {k : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MREMAP)
    (hflags : rb.x3 = MREMAP_MAYMOVE)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hold_pos : 0 < rb.x1.toNat)
    (hnew_pos : 0 < rb.x2.toNat)
    (hgrow : Arm64.pageAlignUp rb.x1.toNat ≤ Arm64.pageAlignUp rb.x2.toNat)
    (hnew : Arm64.pageAlignUp rb.x2.toNat ≤ g.maxLargeVmaBytes)
    (hk_pos : 0 < k + (vmaTokenSlotCost g (Arm64.pageAlignUp rb.x2.toNat) -
      vmaTokenSlotCost g (Arm64.pageAlignUp rb.x1.toNat)))
    (hk_res : g.largeMmapReserve (Arm64.pageAlignUp rb.x2.toNat) ≤
      k + (vmaTokenSlotCost g (Arm64.pageAlignUp rb.x2.toNat) -
        vmaTokenSlotCost g (Arm64.pageAlignUp rb.x1.toNat)))
    (hold_lim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hbs_le : bs.length ≤ Arm64.pageAlignUp rb.x1.toNat) :
    let oldAligned := Arm64.pageAlignUp rb.x1.toNat
    let newAligned := Arm64.pageAlignUp rb.x2.toNat
    let delta := vmaTokenSlotCost g newAligned - vmaTokenSlotCost g oldAligned
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ ptsTo rb.x0 .full bs ∗
         ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
         anonRange rb.x0 oldAligned ∗ vmaTokenAt g rb.x0 oldAligned ∗
         physMem (newAligned - oldAligned) ∗ vaSlotsAt g (k + delta)))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        ((∃ₛ newBase : BitVec 64,
            ⌜MMAP_MIN_ADDR ≤ newBase.toNat ∧ newBase.toNat % PAGE_SIZE = 0 ∧
             newBase.toNat + newAligned ≤ USER_VA_LIMIT⌝ ∗
            regsOwn { rb with x0 := newBase } ∗
            ptsTo newBase .full bs ∗
            ptsToUninit (newBase + BitVec.ofNat 64 bs.length) (newAligned - bs.length) ∗
            anonRange newBase newAligned ∗ vmaTokenAt g newBase newAligned ∗ vaSlotsAt g k) ∨ₛ
         (∃ₛ errRet : BitVec 64,
            ⌜errRet = -ENOMEM ∨ errRet = EFAULT_RET⌝ ∗
            regsOwn { rb with x0 := errRet } ∗
            ptsTo rb.x0 .full bs ∗
            ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
            anonRange rb.x0 oldAligned ∗ vmaTokenAt g rb.x0 oldAligned ∗
            physMem (newAligned - oldAligned) ∗ vaSlotsAt g (k + delta)))) := by
  intro oldAligned newAligned delta
  simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4Oom
    (step_sys_mremap_maymove_vma_large_raw_at g halign hnr hflags hpg hold_pos hnew_pos hgrow
      hnew hk_pos hk_res hold_lim hbs_le)

/-- `SYS_mremap` (`216`, `MREMAP_MAYMOVE`) up to `g.slotBytes` with redeemable `vmaTokenAt g`: moves the token on success returning `vaSlotsAt g 2`, or preserves all resources on failure. -/
theorem step_sys_mremap_maymove_vma_at (g : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MREMAP)
    (hflags : rb.x3 = MREMAP_MAYMOVE)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hold_pos : 0 < rb.x1.toNat)
    (hnew_pos : 0 < rb.x2.toNat)
    (hgrow : Arm64.pageAlignUp rb.x1.toNat ≤ Arm64.pageAlignUp rb.x2.toNat)
    (hnew_slot : Arm64.pageAlignUp rb.x2.toNat ≤ g.slotBytes)
    (hold_lim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hbs_le : bs.length ≤ Arm64.pageAlignUp rb.x1.toNat) :
    let oldAligned := Arm64.pageAlignUp rb.x1.toNat
    let newAligned := Arm64.pageAlignUp rb.x2.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ ptsTo rb.x0 .full bs ∗
         ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
         anonRange rb.x0 oldAligned ∗ vmaTokenAt g rb.x0 oldAligned ∗
         physMem (newAligned - oldAligned) ∗ vaSlotsAt g 2))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        ((∃ₛ newBase : BitVec 64,
            ⌜MMAP_MIN_ADDR ≤ newBase.toNat ∧ newBase.toNat % PAGE_SIZE = 0 ∧
             newBase.toNat + newAligned ≤ USER_VA_LIMIT⌝ ∗
            regsOwn { rb with x0 := newBase } ∗
            ptsTo newBase .full bs ∗
            ptsToUninit (newBase + BitVec.ofNat 64 bs.length) (newAligned - bs.length) ∗
            anonRange newBase newAligned ∗ vmaTokenAt g newBase newAligned ∗ vaSlotsAt g 2) ∨ₛ
         (∃ₛ errRet : BitVec 64,
            ⌜errRet = -ENOMEM ∨ errRet = EFAULT_RET⌝ ∗
            regsOwn { rb with x0 := errRet } ∗
            ptsTo rb.x0 .full bs ∗
            ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
            anonRange rb.x0 oldAligned ∗ vmaTokenAt g rb.x0 oldAligned ∗
            physMem (newAligned - oldAligned) ∗ vaSlotsAt g 2))) :=
  step_sys_mremap_maymove_vma_max_at g halign hnr hflags hpg hold_pos hnew_pos hgrow
    (Nat.le_trans hnew_slot g.slotBytes_le_maxVmaBytes) hold_lim hbs_le

/-- `SYS_mremap` (`216`, `MREMAP_MAYMOVE`) with redeemable `vmaToken`: moves
    `vmaToken rb.x0 oldAligned` onto `vmaToken newBase newAligned` on success while returning
    `vaSlots 2` (`0` net `vaSlots` consumed), and preserves all input resources on refusal
    (`-ENOMEM` or `EFAULT_RET`). -/
theorem step_sys_mremap_maymove_vma {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MREMAP)
    (hflags : rb.x3 = MREMAP_MAYMOVE)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hold_pos : 0 < rb.x1.toNat)
    (hnew_pos : 0 < rb.x2.toNat)
    (hgrow : Arm64.pageAlignUp rb.x1.toNat ≤ Arm64.pageAlignUp rb.x2.toNat)
    (hnew36 : Arm64.pageAlignUp rb.x2.toNat ≤ 2 ^ 36)
    (hold_lim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hbs_le : bs.length ≤ Arm64.pageAlignUp rb.x1.toNat) :
    let oldAligned := Arm64.pageAlignUp rb.x1.toNat
    let newAligned := Arm64.pageAlignUp rb.x2.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ ptsTo rb.x0 .full bs ∗
         ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
         anonRange rb.x0 oldAligned ∗ vmaToken rb.x0 oldAligned ∗
         physMem (newAligned - oldAligned) ∗ vaSlots 2))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        ((∃ₛ newBase : BitVec 64,
            ⌜MMAP_MIN_ADDR ≤ newBase.toNat ∧ newBase.toNat % PAGE_SIZE = 0 ∧
             newBase.toNat + newAligned ≤ USER_VA_LIMIT⌝ ∗
            regsOwn { rb with x0 := newBase } ∗
            ptsTo newBase .full bs ∗
            ptsToUninit (newBase + BitVec.ofNat 64 bs.length) (newAligned - bs.length) ∗
            anonRange newBase newAligned ∗ vmaToken newBase newAligned ∗ vaSlots 2) ∨ₛ
         (∃ₛ errRet : BitVec 64,
            ⌜errRet = -ENOMEM ∨ errRet = EFAULT_RET⌝ ∗
            regsOwn { rb with x0 := errRet } ∗
            ptsTo rb.x0 .full bs ∗
            ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
            anonRange rb.x0 oldAligned ∗ vmaToken rb.x0 oldAligned ∗
            physMem (newAligned - oldAligned) ∗ vaSlots 2))) := by
  simpa only [vaSlotsAt_gib64, vmaTokenAt_gib64] using
    step_sys_mremap_maymove_vma_at .gib64 halign hnr hflags hpg hold_pos hnew_pos hgrow hnew36 hold_lim hbs_le

/-- `SYS_mremap` (`216`, `MREMAP_MAYMOVE`) shrinking an anonymous writable allocation
    (`newAligned ≤ oldAligned`, `bs.length ≤ oldAligned`) with redeemable `vmaTokenAt g`:
    moves `vmaTokenAt g rb.x0 oldAligned` onto `vmaTokenAt g newBase newAligned`, truncates `bs` to
    `bs.take newAligned`, refunds `physMem (oldAligned - newAligned)`, and returns `vaSlotsAt g 2`
    on success, while preserving all input resources (including full `bs`) on refusal
    (`-ENOMEM` or `EFAULT_RET`). -/
theorem step_sys_mremap_maymove_shrink_vma_at (g : VaGranularity) {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MREMAP)
    (hflags : rb.x3 = MREMAP_MAYMOVE)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hold_pos : 0 < rb.x1.toNat)
    (hnew_pos : 0 < rb.x2.toNat)
    (hshrink : Arm64.pageAlignUp rb.x2.toNat ≤ Arm64.pageAlignUp rb.x1.toNat)
    (hnew_slot : Arm64.pageAlignUp rb.x2.toNat ≤ g.slotBytes)
    (hold_lim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hbs_le : bs.length ≤ Arm64.pageAlignUp rb.x1.toNat) :
    let oldAligned := Arm64.pageAlignUp rb.x1.toNat
    let newAligned := Arm64.pageAlignUp rb.x2.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ ptsTo rb.x0 .full bs ∗
         ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
         anonRange rb.x0 oldAligned ∗ vmaTokenAt g rb.x0 oldAligned ∗ vaSlotsAt g 2))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        ((∃ₛ newBase : BitVec 64,
            ⌜MMAP_MIN_ADDR ≤ newBase.toNat ∧ newBase.toNat % PAGE_SIZE = 0 ∧
             newBase.toNat + newAligned ≤ USER_VA_LIMIT⌝ ∗
            regsOwn { rb with x0 := newBase } ∗
            ptsTo newBase .full (bs.take newAligned) ∗
            ptsToUninit (newBase + BitVec.ofNat 64 (bs.take newAligned).length)
              (newAligned - (bs.take newAligned).length) ∗
            anonRange newBase newAligned ∗ vmaTokenAt g newBase newAligned ∗
            physMem (oldAligned - newAligned) ∗ vaSlotsAt g 2) ∨ₛ
         (∃ₛ errRet : BitVec 64,
            ⌜errRet = -ENOMEM ∨ errRet = EFAULT_RET⌝ ∗
            regsOwn { rb with x0 := errRet } ∗
            ptsTo rb.x0 .full bs ∗
            ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
            anonRange rb.x0 oldAligned ∗ vmaTokenAt g rb.x0 oldAligned ∗ vaSlotsAt g 2))) := by
  intro oldAligned newAligned
  simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4Oom
    (step_sys_mremap_maymove_shrink_vma_raw_at g halign hnr hflags hpg hold_pos hnew_pos hshrink
      (Nat.le_trans hnew_slot g.slotBytes_le_maxVmaBytes) hold_lim hbs_le)

/-- `.gib64` specialization of `step_sys_mremap_maymove_shrink_vma_at`. -/
theorem step_sys_mremap_maymove_shrink_vma {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MREMAP)
    (hflags : rb.x3 = MREMAP_MAYMOVE)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hold_pos : 0 < rb.x1.toNat)
    (hnew_pos : 0 < rb.x2.toNat)
    (hshrink : Arm64.pageAlignUp rb.x2.toNat ≤ Arm64.pageAlignUp rb.x1.toNat)
    (hnew36 : Arm64.pageAlignUp rb.x2.toNat ≤ 2 ^ 36)
    (hold_lim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hbs_le : bs.length ≤ Arm64.pageAlignUp rb.x1.toNat) :
    let oldAligned := Arm64.pageAlignUp rb.x1.toNat
    let newAligned := Arm64.pageAlignUp rb.x2.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ ptsTo rb.x0 .full bs ∗
         ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
         anonRange rb.x0 oldAligned ∗ vmaToken rb.x0 oldAligned ∗ vaSlots 2))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        ((∃ₛ newBase : BitVec 64,
            ⌜MMAP_MIN_ADDR ≤ newBase.toNat ∧ newBase.toNat % PAGE_SIZE = 0 ∧
             newBase.toNat + newAligned ≤ USER_VA_LIMIT⌝ ∗
            regsOwn { rb with x0 := newBase } ∗
            ptsTo newBase .full (bs.take newAligned) ∗
            ptsToUninit (newBase + BitVec.ofNat 64 (bs.take newAligned).length)
              (newAligned - (bs.take newAligned).length) ∗
            anonRange newBase newAligned ∗ vmaToken newBase newAligned ∗
            physMem (oldAligned - newAligned) ∗ vaSlots 2) ∨ₛ
         (∃ₛ errRet : BitVec 64,
            ⌜errRet = -ENOMEM ∨ errRet = EFAULT_RET⌝ ∗
            regsOwn { rb with x0 := errRet } ∗
            ptsTo rb.x0 .full bs ∗
            ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
            anonRange rb.x0 oldAligned ∗ vmaToken rb.x0 oldAligned ∗ vaSlots 2))) := by
  simpa only [vaSlotsAt_gib64, vmaTokenAt_gib64] using
    step_sys_mremap_maymove_shrink_vma_at .gib64 halign hnr hflags hpg hold_pos hnew_pos hshrink
      hnew36 hold_lim hbs_le

/-- `SYS_mremap` (`216`, `flags = 0`) shrinking an anonymous writable allocation
    `[rb.x0, rb.x0 + oldAligned)` in-place (`newAligned ≤ oldAligned`, `bs.length ≤ oldAligned`):
    truncates `bs` to `bs.take newAligned` at `rb.x0` and refunds `physMem (oldAligned - newAligned)`
    with `0` `vaSlots` / `vmaToken` needed on success, or fails with `-ENOMEM` / `EFAULT_RET`
    leaving the old mapping (including full `bs`) intact. -/
theorem step_sys_mremap_shrink_zero {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MREMAP)
    (hflags : rb.x3 = 0#64)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hold_pos : 0 < rb.x1.toNat)
    (hnew_pos : 0 < rb.x2.toNat)
    (hshrink : Arm64.pageAlignUp rb.x2.toNat ≤ Arm64.pageAlignUp rb.x1.toNat)
    (hold_lim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hbs_le : bs.length ≤ Arm64.pageAlignUp rb.x1.toNat) :
    let oldAligned := Arm64.pageAlignUp rb.x1.toNat
    let newAligned := Arm64.pageAlignUp rb.x2.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ ptsTo rb.x0 .full bs ∗
         ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
         anonRange rb.x0 oldAligned))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        ((regsOwn { rb with x0 := rb.x0 } ∗
          ptsTo rb.x0 .full (bs.take newAligned) ∗
          ptsToUninit (rb.x0 + BitVec.ofNat 64 (bs.take newAligned).length)
            (newAligned - (bs.take newAligned).length) ∗
          anonRange rb.x0 newAligned ∗
          physMem (oldAligned - newAligned)) ∨ₛ
         (∃ₛ errRet : BitVec 64,
            ⌜errRet = -ENOMEM ∨ errRet = EFAULT_RET⌝ ∗
            regsOwn { rb with x0 := errRet } ∗
            ptsTo rb.x0 .full bs ∗
            ptsToUninit (rb.x0 + BitVec.ofNat 64 bs.length) (oldAligned - bs.length) ∗
            anonRange rb.x0 oldAligned))) := by
  intro oldAligned newAligned
  simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4Oom
    (step_sys_mremap_shrink_zero_raw halign hnr hflags hpg hold_pos hnew_pos hshrink hold_lim hbs_le)

/-! ### Atomic Read-Modify-Write & Exclusive Store (`STXR*`/`STLXR*`) Rules -/

/-- Generic sealed `Reaches` step for any deterministic atomic read-modify-write instruction
    (`CAS*`, `SWP*`, `LD<op>*`, `ST<op>*`) at `pc -> pc + 4#64` over `ptsTo ea .full oldBs`. -/
theorem step_mem_rmw_ptsTo {onExit : ProcessOutcome → Prop} {pc ea : BitVec 64}
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {oldBs newBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hlen : oldBs.length = newBs.length)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.mem.canRead ea oldBs.length = true →
      s.mem.canWrite ea oldBs.length = true →
      (∀ (i : Nat) (hi : i < oldBs.length), s.mem.read8 (ea + BitVec.ofNat 64 i) = oldBs[i]'hi) →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = pc + 4#64 ∧
      MachineRegs.ofState s' = rb' ∧
      ((s'.mem = s.mem ∧ newBs = oldBs) ∨ s'.mem = s.mem.writeBytes ea newBs) ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    Reaches onExit pc
      (codeAt pc (leBytes32 word) ∗ (regsOwn rb ∗ ptsTo ea .full oldBs))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ (regsOwn rb' ∗ ptsTo ea .full newBs)) := by
  simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4 (step_mem_rmw_ptsTo_raw halign hdec hlen heval h_not_svc)

/-- `STXR*` / `STLXR*` step on uninitialized writable memory `ptsToUninit ea sz.bytes`
    with persistent `exclFuel k`. -/
theorem step_stxr_uninit {onExit : ProcessOutcome → Prop} {pc ea : BitVec 64}
    {word : BitVec 32} {sz : MemWidth} {rel : Bool} {rs rn rt : Reg}
    {rb : MachineRegs} {newBs : List (BitVec 8)} {k : Nat}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.stxr sz rel rs rn rt))
    (hea : rb.readReg64 rn = ea)
    (hsp : (match rn with | .sp => rb.spAligned | _ => true) = true)
    (hal : sz.isAligned ea = true)
    (hlen_new : newBs.length = sz.bytes)
    (hwrite : ∀ m : Memory, m.writeSized sz ea (rb.readReg64 rt) = m.writeBytes ea newBs) :
    Reaches onExit pc
      (codeAt pc (leBytes32 word) ∗ (regsOwn rb ∗ ptsToUninit ea sz.bytes ∗ exclFuel k))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        ((regsOwn (rb.writeReg .W32 rs 0#64) ∗ ptsTo ea .full newBs ∗ exclFuel k) ∨ₛ
         (⌜0 < k⌝ ∗ regsOwn (rb.writeReg .W32 rs 1#64) ∗
          ptsToUninit ea sz.bytes ∗ exclFuel (k - 1)))) := by
  simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4 (step_stxr_uninit_raw halign hdec hea hsp hal hlen_new hwrite)

/-- `STXR*` / `STLXR*` step on initialized writable memory `ptsTo ea .full oldBs`
    (`oldBs.length = sz.bytes`) with persistent `exclFuel k`. -/
theorem step_stxr_ptsTo {onExit : ProcessOutcome → Prop} {pc ea : BitVec 64}
    {word : BitVec 32} {sz : MemWidth} {rel : Bool} {rs rn rt : Reg}
    {rb : MachineRegs} {oldBs newBs : List (BitVec 8)} {k : Nat}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.stxr sz rel rs rn rt))
    (hea : rb.readReg64 rn = ea)
    (hsp : (match rn with | .sp => rb.spAligned | _ => true) = true)
    (hal : sz.isAligned ea = true)
    (hlen_old : oldBs.length = sz.bytes)
    (hlen_new : newBs.length = sz.bytes)
    (hwrite : ∀ m : Memory, m.writeSized sz ea (rb.readReg64 rt) = m.writeBytes ea newBs) :
    Reaches onExit pc
      (codeAt pc (leBytes32 word) ∗ (regsOwn rb ∗ ptsTo ea .full oldBs ∗ exclFuel k))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        ((regsOwn (rb.writeReg .W32 rs 0#64) ∗ ptsTo ea .full newBs ∗ exclFuel k) ∨ₛ
         (⌜0 < k⌝ ∗ regsOwn (rb.writeReg .W32 rs 1#64) ∗
          ptsTo ea .full oldBs ∗ exclFuel (k - 1)))) := by
  simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4 (step_stxr_ptsTo_raw halign hdec hea hsp hal hlen_old hlen_new hwrite)

/-! ### Non-Deterministic, Descriptor-Control, Metadata, & Seek Syscalls -/

/-- `SYS_getrandom` (`278`) into uninitialized `ptsToUninit rb.x0 rb.x1.toNat`. -/
theorem step_sys_getrandom_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_GETRANDOM)
    (hflags_mask : rb.x2.truncate 32 &&& ~~~GRND_KNOWN_MASK = 0#32)
    (hflags_excl :
      rb.x2.truncate 32 &&& (GRND_RANDOM ||| GRND_INSECURE) ≠ (GRND_RANDOM ||| GRND_INSECURE))
    (hcount : rb.x1.toNat ≤ MAX_RW_COUNT)
    (hpos : 0 < rb.x1.toNat := by omega) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ ptsToUninit rb.x0 rb.x1.toNat))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ bytes : List (BitVec 8),
          ⌜bytes.length = rb.x1.toNat⌝ ∗
          regsOwn { rb with x0 := rb.x1 } ∗
          ptsTo rb.x0 .full bytes)) := by
  simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_getrandom_uninit_raw halign hnr hflags_mask hflags_excl hcount hpos)

/-- `SYS_getrandom` (`278`) overwriting initialized `ptsTo rb.x0 .full oldBytes`. -/
theorem step_sys_getrandom {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {oldBytes : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_GETRANDOM)
    (hflags_mask : rb.x2.truncate 32 &&& ~~~GRND_KNOWN_MASK = 0#32)
    (hflags_excl :
      rb.x2.truncate 32 &&& (GRND_RANDOM ||| GRND_INSECURE) ≠ (GRND_RANDOM ||| GRND_INSECURE))
    (hcount : rb.x1.toNat ≤ MAX_RW_COUNT)
    (hlen : oldBytes.length = rb.x1.toNat)
    (hpos : 0 < rb.x1.toNat := by omega) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ ptsTo rb.x0 .full oldBytes))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ bytes : List (BitVec 8),
          ⌜bytes.length = rb.x1.toNat⌝ ∗
          regsOwn { rb with x0 := rb.x1 } ∗
          ptsTo rb.x0 .full bytes)) := by
  simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_getrandom_raw halign hnr hflags_mask hflags_excl hcount hlen hpos)

/-- `SYS_getrandom` (`278`) with `count = 0` (`rb.x1 = 0#64`) and `rb.x0.toNat ≤ USER_VA_LIMIT`,
    returning `0#64` in `x0` without touching memory. -/
theorem step_sys_getrandom_zero {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_GETRANDOM)
    (hflags_mask : rb.x2.truncate 32 &&& ~~~GRND_KNOWN_MASK = 0#32)
    (hflags_excl :
      rb.x2.truncate 32 &&& (GRND_RANDOM ||| GRND_INSECURE) ≠ (GRND_RANDOM ||| GRND_INSECURE))
    (hcount0 : rb.x1 = 0#64)
    (hva : rb.x0.toNat ≤ USER_VA_LIMIT := by omega) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn { rb with x0 := 0#64 }) :=
  of_rawStepAt4 (step_sys_getrandom_zero_raw halign hnr hflags_mask hflags_excl hcount0 hva)

/-- `SYS_clock_gettime` (`113`) into uninitialized `ptsToUninit rb.x1 16` (`W0 ≤ 7`). -/
theorem step_sys_clock_gettime_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_CLOCK_GETTIME)
    (hclk : (rb.x0.truncate 32).toNat ≤ 7) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ ptsToUninit rb.x1 16))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ ts : Timespec,
          regsOwn { rb with x0 := 0#64 } ∗
          ptsTo rb.x1 .full (encodeTimespec ts))) := by
  simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4 (step_sys_clock_gettime_uninit_raw halign hnr hclk)

/-- `SYS_clock_gettime` (`113`) overwriting initialized 16-byte `ptsTo rb.x1 .full oldBytes`. -/
theorem step_sys_clock_gettime {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {oldBytes : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_CLOCK_GETTIME)
    (hclk : (rb.x0.truncate 32).toNat ≤ 7)
    (hlen : oldBytes.length = 16) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ ptsTo rb.x1 .full oldBytes))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ ts : Timespec,
          regsOwn { rb with x0 := 0#64 } ∗
          ptsTo rb.x1 .full (encodeTimespec ts))) := by
  simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4 (step_sys_clock_gettime_raw halign hnr hclk hlen)

/-- `SYS_fcntl` (`25`) `F_GETFD` (`1`) on an open `.localFile` or `.localDir` descriptor. -/
theorem step_sys_fcntl_getfd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {dq : Dfrac} {desc : FdEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FCNTL)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_pos : 0 < fd.toNat)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hcmd : rb.x1.truncate 32 = F_GETFD_W32)
    (hkind : desc.kind = .localFile ∨ desc.kind = .localDir) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ fdOwn fd dq desc))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := if desc.cloexec then 1#64 else 0#64 } ∗ fdOwn fd dq desc)) :=
  of_rawStepAt4 (step_sys_fcntl_getfd_raw (dq := dq.toIris) halign hnr hfd hfd_pos hfd_lt hcmd hkind)

/-- `SYS_fcntl` (`25`) `F_SETFD` (`2`) on an open `.localFile` or `.localDir` descriptor. -/
theorem step_sys_fcntl_setfd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {desc : FdEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FCNTL)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_pos : 0 < fd.toNat)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hcmd : rb.x1.truncate 32 = F_SETFD_W32)
    (hkind : desc.kind = .localFile ∨ desc.kind = .localDir) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ fdOwn fd .full desc))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗
         fdOwn fd .full { desc with cloexec := (rb.x2 &&& 1#64) != 0#64 })) := by
  simp only [fdOwn_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4 (step_sys_fcntl_setfd_raw halign hnr hfd hfd_pos hfd_lt hcmd hkind)

/-- `SYS_fcntl` (`25`) `F_GETFL` (`3`) on an open `.localFile` or `.localDir`
    descriptor (`fd ≠ 0#64`). -/
theorem step_sys_fcntl_getfl {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {dq : Dfrac} {desc : FdEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FCNTL)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hcmd : rb.x1.truncate 32 = AsmCore.F_GETFL_W32)
    (hkind : desc.kind = .localFile ∨ desc.kind = .localDir) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ fdOwn fd dq desc))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := AsmCore.fdStatusFlags arm64Abi desc } ∗ fdOwn fd dq desc)) :=
  of_rawStepAt4 (step_sys_fcntl_getfl_raw (dq := dq.toIris) halign hnr hfd hfd_lt hcmd hkind)

/-- `SYS_fcntl` (`25`) `F_GETFL` (`3`) on an open `.stdio` descriptor (`fd ≠ 0#64`),
    returning a non-negative 32-bit status flags word (`ret.toNat < 2 ^ 31`, `msb = false`). -/
theorem step_sys_fcntl_getfl_stdio_fd {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {dq : Dfrac} {desc : FdEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FCNTL)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hcmd : rb.x1.truncate 32 = AsmCore.F_GETFL_W32)
    (hkind : desc.kind = .stdio) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ fdOwn fd dq desc))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ ret : BitVec 64, ⌜ret.toNat < 2 ^ 31 ∧ (ret.truncate 32).msb = false⌝ ∗
          regsOwn { rb with x0 := ret } ∗ fdOwn fd dq desc)) :=
  of_rawStepAt4 (step_sys_fcntl_getfl_stdio_fd_raw (dq := dq.toIris) halign hnr hfd hfd_lt hcmd hkind)

/-- `SYS_fcntl` (`25`) `F_GETFL` (`3`) on open interactive `stdin` (`W0 = 0`), returning a
    non-negative 32-bit status flags word (`ret.toNat < 2 ^ 31`, `msb = false`). -/
theorem step_sys_fcntl_getfl_stdio {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FCNTL)
    (hfd : rb.x0.truncate 32 = 0#32)
    (hopen : (closed &&& 1#3) = 0#3 := by decide)
    (hcmd : rb.x1.truncate 32 = AsmCore.F_GETFL_W32)
    (allBytes : Option (List (BitVec 8)) := none) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ stdinInteractive pos avail queue kIn kOut kErr closed allBytes))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ ret : BitVec 64, ⌜ret.toNat < 2 ^ 31 ∧ (ret.truncate 32).msb = false⌝ ∗
          regsOwn { rb with x0 := ret } ∗
          stdinInteractive pos avail queue kIn kOut kErr closed allBytes)) :=
  of_rawStepAt4 (step_sys_fcntl_getfl_stdio_raw halign hnr hfd hopen hcmd)

/-- `SYS_fcntl` (`25`) `F_GETFL` (`3`) on open interactive `.pipe` `stdin` (`W0 = 0`), returning `0#64`. -/
theorem step_sys_fcntl_getfl_stdio_pipe {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kOut kErr : StdioKind} {closed : BitVec 3}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FCNTL)
    (hfd : rb.x0.truncate 32 = 0#32)
    (hopen : (closed &&& 1#3) = 0#3 := by decide)
    (hcmd : rb.x1.truncate 32 = AsmCore.F_GETFL_W32)
    (allBytes : Option (List (BitVec 8)) := none) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ stdinInteractive pos avail queue .pipe kOut kErr closed allBytes))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗
          stdinInteractive pos avail queue .pipe kOut kErr closed allBytes)) :=
  of_rawStepAt4 (step_sys_fcntl_getfl_stdio_pipe_raw halign hnr hfd hopen hcmd)

/-- `SYS_fcntl` (`25`) on a negative 32-bit descriptor (`W0 <s 0`), returning `-EBADF`. -/
theorem step_sys_fcntl_neg_ebadf {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FCNTL)
    (hneg : (rb.x0.truncate 32).slt 0#32 = true) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn { rb with x0 := -EBADF }) :=
  of_rawStepAt4 (step_sys_fcntl_neg_ebadf_raw halign hnr hneg)

/-- `SYS_fstat` (`80`) on an open `.localFile` or `.localDir` descriptor into `ptsToUninit rb.x1 128`. -/
theorem step_sys_fstat_file_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {dqFd dqFs : Dfrac} {desc : FdEntry}
    {entries : FsPath → Option FsEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FSTAT)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_pos : 0 < fd.toNat)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localFile ∨ desc.kind = .localDir) :
    let entry :=
      if desc.kind == .localDir then FsEntry.dir
      else (({ entries := entries } : FsState).files desc.path).getD (.file [])
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ fdOwn fd dqFd desc ∗ fsEntries dqFs entries ∗ ptsToUninit rb.x1 128))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗ fdOwn fd dqFd desc ∗ fsEntries dqFs entries ∗
         ptsTo rb.x1 .full (encodeLinuxStat entry))) := by
  intro entry
  simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_fstat_file_uninit_raw (dqFd := dqFd.toIris) (dqFs := dqFs.toIris)
      halign hnr hfd hfd_pos hfd_lt hkind)

/-- `SYS_fstat` (`80`) overwriting initialized 128-byte `ptsTo rb.x1 .full oldBytes`. -/
theorem step_sys_fstat_file {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {dqFd dqFs : Dfrac} {desc : FdEntry}
    {entries : FsPath → Option FsEntry} {oldBytes : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FSTAT)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_pos : 0 < fd.toNat)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localFile ∨ desc.kind = .localDir)
    (hlen : oldBytes.length = 128) :
    let entry :=
      if desc.kind == .localDir then FsEntry.dir
      else (({ entries := entries } : FsState).files desc.path).getD (.file [])
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ fdOwn fd dqFd desc ∗ fsEntries dqFs entries ∗ ptsTo rb.x1 .full oldBytes))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗ fdOwn fd dqFd desc ∗ fsEntries dqFs entries ∗
         ptsTo rb.x1 .full (encodeLinuxStat entry))) := by
  intro entry
  simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_fstat_file_raw (dqFd := dqFd.toIris) (dqFs := dqFs.toIris)
      halign hnr hfd hfd_pos hfd_lt hkind hlen)

/-- `SYS_fstat` (`80`) on a negative 32-bit descriptor (`W0 <s 0`), returning `-EBADF`. -/
theorem step_sys_fstat_neg_ebadf {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_FSTAT)
    (hneg : (rb.x0.truncate 32).slt 0#32 = true) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn { rb with x0 := -EBADF }) :=
  of_rawStepAt4 (step_sys_fstat_neg_ebadf_raw halign hnr hneg)

/-- `SYS_lseek` (`62`) `SEEK_SET` (`0`) on an open `.localFile` descriptor. -/
theorem step_sys_lseek_set {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {desc : FdEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_LSEEK)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_pos : 0 < fd.toNat)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localFile)
    (hwhence : rb.x2.truncate 32 = SEEK_SET_W32)
    (hoff : rb.x1.toNat < FS_SAFE_MAX_FILESIZE) :
    let newPos := rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ fdOwn fd .full desc))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := BitVec.ofNat 64 newPos } ∗
         fdOwn fd .full { desc with offset := newPos })) := by
  intro newPos
  simp only [fdOwn_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4 (step_sys_lseek_set_raw halign hnr hfd hfd_pos hfd_lt hkind hwhence hoff)

/-- `SYS_lseek` (`62`) `SEEK_CUR` (`1`) on an open `.localFile` descriptor. -/
theorem step_sys_lseek_cur {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {desc : FdEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_LSEEK)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_pos : 0 < fd.toNat)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localFile)
    (hwhence : rb.x2.truncate 32 = SEEK_CUR_W32)
    (hnew_nonneg : 0 ≤ (desc.offset : Int) + rb.x1.toInt)
    (hnew_lt : (desc.offset : Int) + rb.x1.toInt < (FS_SAFE_MAX_FILESIZE : Int)) :
    let newPos := ((desc.offset : Int) + rb.x1.toInt).toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ fdOwn fd .full desc))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := BitVec.ofNat 64 newPos } ∗
         fdOwn fd .full { desc with offset := newPos })) := by
  intro newPos
  simp only [fdOwn_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_lseek_cur_raw halign hnr hfd hfd_pos hfd_lt hkind hwhence hnew_nonneg hnew_lt)

/-- Unified `SYS_lseek` (`62`) (`SEEK_SET` / `SEEK_CUR` / `SEEK_END`) on `.localFile`. -/
theorem step_sys_lseek_file {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {dqFs : Dfrac} {desc : FdEntry}
    {entries : FsPath → Option FsEntry} {base : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_LSEEK)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_pos : 0 < fd.toNat)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localFile)
    (hbase : lseekBaseOffset entries desc (rb.x2.truncate 32) = some base)
    (hnew_nonneg : 0 ≤ (base : Int) + rb.x1.toInt)
    (hnew_lt : (base : Int) + rb.x1.toInt < (FS_SAFE_MAX_FILESIZE : Int)) :
    let newPos := ((base : Int) + rb.x1.toInt).toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ fdOwn fd .full desc ∗ fsEntries dqFs entries))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := BitVec.ofNat 64 newPos } ∗
         fdOwn fd .full { desc with offset := newPos } ∗
         fsEntries dqFs entries)) := by
  intro newPos
  simp only [fdOwn_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_lseek_file_raw (dqFs := dqFs.toIris)
      halign hnr hfd hfd_pos hfd_lt hkind hbase hnew_nonneg hnew_lt)

/-- `SYS_lseek` (`62`) `SEEK_END` (`2`) on an open `.localFile` descriptor. -/
theorem step_sys_lseek_end {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {dqFs : Dfrac} {desc : FdEntry}
    {entries : FsPath → Option FsEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_LSEEK)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_pos : 0 < fd.toNat)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localFile)
    (hwhence : rb.x2.truncate 32 = SEEK_END_W32)
    (hnew_nonneg :
      0 ≤ ((({ entries := entries } : FsState).fileBytes desc.path).length : Int) + rb.x1.toInt)
    (hnew_lt :
      ((({ entries := entries } : FsState).fileBytes desc.path).length : Int) + rb.x1.toInt <
        (FS_SAFE_MAX_FILESIZE : Int)) :
    let fileLen := (({ entries := entries } : FsState).fileBytes desc.path).length
    let newPos := ((fileLen : Int) + rb.x1.toInt).toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ fdOwn fd .full desc ∗ fsEntries dqFs entries))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := BitVec.ofNat 64 newPos } ∗
         fdOwn fd .full { desc with offset := newPos } ∗
         fsEntries dqFs entries)) := by
  intro fileLen newPos
  simp only [fdOwn_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_lseek_end_raw (dqFs := dqFs.toIris)
      halign hnr hfd hfd_pos hfd_lt hkind hwhence hnew_nonneg hnew_lt)

/-- `SYS_lseek` (`62`) on a negative 32-bit descriptor (`W0 <s 0`), returning `-EBADF`. -/
theorem step_sys_lseek_neg_ebadf {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_LSEEK)
    (hneg : (rb.x0.truncate 32).slt 0#32 = true) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn { rb with x0 := -EBADF }) :=
  of_rawStepAt4 (step_sys_lseek_neg_ebadf_raw halign hnr hneg)

/-- `SYS_lseek` (`62`) `SEEK_SET` (`0`) on an open `.localDir` descriptor (`0 ≤ off < 2 ^ 63`). -/
theorem step_sys_lseek_dir_set {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {desc : FdEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_LSEEK)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localDir)
    (hwhence : rb.x2.truncate 32 = SEEK_SET_W32)
    (hoff : rb.x1.toNat < 2 ^ 63) :
    let newPos := rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ fdOwn fd .full desc))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := BitVec.ofNat 64 newPos } ∗
         fdOwn fd .full { desc with offset := newPos })) := by
  intro newPos
  simp only [fdOwn_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4 (step_sys_lseek_dir_set_raw halign hnr hfd hfd_lt hkind hwhence hoff)

/-- `SYS_lseek` (`62`) `SEEK_CUR` (`1`) on an open `.localDir` descriptor (`0 ≤ newOff < 2 ^ 63`). -/
theorem step_sys_lseek_dir_cur {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {desc : FdEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_LSEEK)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localDir)
    (hwhence : rb.x2.truncate 32 = SEEK_CUR_W32)
    (hnew_nonneg : 0 ≤ (desc.offset : Int) + rb.x1.toInt)
    (hnew_lt : (desc.offset : Int) + rb.x1.toInt < 2 ^ 63) :
    let newPos := ((desc.offset : Int) + rb.x1.toInt).toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ fdOwn fd .full desc))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := BitVec.ofNat 64 newPos } ∗
         fdOwn fd .full { desc with offset := newPos })) := by
  intro newPos
  simp only [fdOwn_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_lseek_dir_cur_raw halign hnr hfd hfd_lt hkind hwhence hnew_nonneg hnew_lt)

/-- `SYS_lseek` (`62`) returning `-EINVAL` on an open `.localDir` descriptor (negative `SEEK_SET`,
    negative/overflow `SEEK_CUR`, or unknown `whence ∉ 0..4`), preserving `fdOwn fd dq desc`. -/
theorem step_sys_lseek_dir_einval {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {dq : Dfrac} {desc : FdEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_LSEEK)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localDir)
    (hbad :
      (rb.x2.truncate 32 = SEEK_SET_W32 ∧ rb.x1.toInt < 0) ∨
      (rb.x2.truncate 32 = SEEK_CUR_W32 ∧
        ((desc.offset : Int) + rb.x1.toInt < 0 ∨ (desc.offset : Int) + rb.x1.toInt ≥ 2 ^ 63)) ∨
      (rb.x2.truncate 32 ≠ 0#32 ∧ rb.x2.truncate 32 ≠ 1#32 ∧
       rb.x2.truncate 32 ≠ 2#32 ∧ rb.x2.truncate 32 ≠ 3#32 ∧
       rb.x2.truncate 32 ≠ 4#32)) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ fdOwn fd dq desc))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := -EINVAL } ∗ fdOwn fd dq desc)) := by
  simp only [fdOwn_unseal]
  exact of_rawStepAt4
    (step_sys_lseek_dir_einval_raw (dq := dq.toIris) halign hnr hfd hfd_lt hkind hbad)

/-- `SYS_lseek` (`62`) `SEEK_SET` (`0`) on an open `.localFile` or `.localDir` descriptor. -/
theorem step_sys_lseek_set_or_dir {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {desc : FdEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_LSEEK)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localFile ∨ desc.kind = .localDir)
    (hwhence : rb.x2.truncate 32 = SEEK_SET_W32)
    (hoff : rb.x1.toNat < FS_SAFE_MAX_FILESIZE) :
    let newPos := rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ fdOwn fd .full desc))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := BitVec.ofNat 64 newPos } ∗
         fdOwn fd .full { desc with offset := newPos })) := by
  intro newPos
  simp only [fdOwn_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4 (step_sys_lseek_set_or_dir_raw halign hnr hfd hfd_lt hkind hwhence hoff)

/-- `SYS_lseek` (`62`) `SEEK_CUR` (`1`) on an open `.localFile` or `.localDir` descriptor. -/
theorem step_sys_lseek_cur_or_dir {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {desc : FdEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_LSEEK)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localFile ∨ desc.kind = .localDir)
    (hwhence : rb.x2.truncate 32 = SEEK_CUR_W32)
    (hnew_nonneg : 0 ≤ (desc.offset : Int) + rb.x1.toInt)
    (hnew_lt : (desc.offset : Int) + rb.x1.toInt < (FS_SAFE_MAX_FILESIZE : Int)) :
    let newPos := ((desc.offset : Int) + rb.x1.toInt).toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ fdOwn fd .full desc))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := BitVec.ofNat 64 newPos } ∗
         fdOwn fd .full { desc with offset := newPos })) := by
  intro newPos
  simp only [fdOwn_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_lseek_cur_or_dir_raw halign hnr hfd hfd_lt hkind hwhence hnew_nonneg hnew_lt)

/-! ### Working-Directory `SYS_openat`, `.localFile` `read`/`write`, & `SYS_writev` -/

/-- `SYS_openat` (`56`, `AT_FDCWD`) `O_RDONLY` on an existing regular file. -/
theorem step_sys_openat_rdonly {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dqFs dqPath : Dfrac}
    {entries : FsPath → Option FsEntry} {pathBytes rem content : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_OPENAT)
    (hdfd : rb.x0.truncate 32 = AT_FDCWD_W32)
    (hflags : rb.x2.truncate 32 &&& ~~~OPEN_AUX_MASK = 0#32)
    (hnul : 0#8 ∉ pathBytes)
    (hplen : pathBytes.length < PATH_MAX)
    (hpath : ValidRelFilePath (cStringOfBytes pathBytes))
    (hfile : entries (normalizePath (cStringOfBytes pathBytes)) = some (.file content))
    (hanc : ancestorWalkErrno? { entries := entries } (cStringOfBytes pathBytes) = none := by rfl) :
    let rawPath := cStringOfBytes pathBytes
    let cloexec := (rb.x2.truncate 32 &&& O_CLOEXEC_W32) != 0#32
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ stdinStream rem ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗
         ptsTo rb.x1 dqPath (pathBytes ++ [0#8])))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ fd : Nat,
          ⌜3 ≤ fd ∧ fd < FsState.maxOpenFds⌝ ∗
          regsOwn { rb with x0 := BitVec.ofNat 64 fd } ∗
          stdinStream rem ∗
          fdOwn (BitVec.ofNat 64 fd) .full
            { path := rawPath, accMode := .rdonly, append := false,
              cloexec := cloexec, offset := 0 } ∗
          fsEntries dqFs entries ∗
          ptsTo rb.x1 dqPath (pathBytes ++ [0#8]))) := by
  intro rawPath cloexec
  simp only [fdOwn_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_openat_rdonly_raw (dqFs := dqFs.toIris) (dqPath := dqPath.toIris) (rem := rem)
      halign hnr hdfd hflags hnul hplen hpath hfile hanc)

/-- `SYS_openat` (`56`, `AT_FDCWD`) without `O_CREAT` on a missing path, returning `-ENOENT`. -/
theorem step_sys_openat_enoent {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dqFs dqPath : Dfrac}
    {entries : FsPath → Option FsEntry} {pathBytes rem : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_OPENAT)
    (hdfd : rb.x0.truncate 32 = AT_FDCWD_W32)
    (hflags_ok : checkOpenFlags (rb.x2.truncate 32) = none)
    (hnocreat : rb.x2.truncate 32 &&& O_CREAT_W32 = 0#32)
    (hnul : 0#8 ∉ pathBytes)
    (hplen : pathBytes.length < PATH_MAX)
    (hpath : ValidRelFilePath (cStringOfBytes pathBytes))
    (hmiss : entries (normalizePath (cStringOfBytes pathBytes)) = none)
    (hanc : ancestorWalkErrno? { entries := entries } (cStringOfBytes pathBytes) = none := by rfl) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ stdinStream rem ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗
         ptsTo rb.x1 dqPath (pathBytes ++ [0#8])))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := -ENOENT } ∗ stdinStream rem ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗
         ptsTo rb.x1 dqPath (pathBytes ++ [0#8]))) :=
  of_rawStepAt4
    (step_sys_openat_enoent_raw (dqFs := dqFs.toIris) (dqPath := dqPath.toIris) (rem := rem)
      halign hnr hdfd hflags_ok hnocreat hnul hplen hpath hmiss hanc)

/-- `SYS_read` (`63`) on an open readable `.localDir` descriptor (`-EINVAL` on `MAX_LFS_FILESIZE`
    overflow, `-EISDIR` otherwise). -/
theorem step_sys_read_dir {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {dq : Dfrac} {desc : FdEntry}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_READ)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_3 : 3 ≤ fd.toNat) (hfd_lt : fd.toNat < FsState.maxOpenFds)
    (hkind : desc.kind = .localDir) (hread : desc.accMode.canRead = true)
    (hva : rb.x1.toNat + rb.x2.toNat ≤ USER_VA_LIMIT) :
    let retVal := if desc.offset + rb.x2.toNat > MAX_LFS_FILESIZE then -EINVAL else -EISDIR
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ fdOwn fd dq desc))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := retVal } ∗ fdOwn fd dq desc)) := by
  intro retVal
  simp only [fdOwn_unseal]
  exact of_rawStepAt4
    (step_sys_read_dir_raw (dq := dq.toIris) halign hnr hfd hfd_3 hfd_lt hkind hread hva)

/-- Two-segment `SYS_readv` (`65`) on an open readable `.localDir` descriptor (`-EINVAL` on
    `MAX_LFS_FILESIZE` overflow of total length `l0 + l1`, `-EISDIR` otherwise). -/
theorem step_sys_readv2_dir {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {dqIov dqFd : Dfrac} {desc : FdEntry}
    {b0 b1 : BitVec 64} {l0 l1 : Nat}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_READV)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_3 : 3 ≤ fd.toNat) (hfd_lt : fd.toNat < FsState.maxOpenFds)
    (hkind : desc.kind = .localDir) (hread : desc.accMode.canRead = true)
    (hoff : desc.offset ≤ MAX_LFS_FILESIZE)
    (hvlen : (rb.x2.truncate 32).toNat = 2)
    (hvec_va : rb.x1.toNat + 32 ≤ USER_VA_LIMIT)
    (htot_pos : 0 < l0 + l1) (htot_max : l0 + l1 ≤ MAX_RW_COUNT)
    (hva0 : b0.toNat + l0 ≤ USER_VA_LIMIT) (hva1 : b1.toNat + l1 ≤ USER_VA_LIMIT) :
    let retVal := if desc.offset + (l0 + l1) > MAX_LFS_FILESIZE then -EINVAL else -EISDIR
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ ptsTo rb.x1 dqIov (encodeIovecLens [(b0, l0), (b1, l1)]) ∗ fdOwn fd dqFd desc))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := retVal } ∗
          ptsTo rb.x1 dqIov (encodeIovecLens [(b0, l0), (b1, l1)]) ∗ fdOwn fd dqFd desc)) := by
  intro retVal
  simp only [fdOwn_unseal]
  exact of_rawStepAt4
    (step_sys_readv2_dir_raw (dqIov := dqIov.toIris) (dqFd := dqFd.toIris)
      halign hnr hfd hfd_3 hfd_lt hkind hread hoff hvlen hvec_va htot_pos htot_max hva0 hva1)

/-- General `SYS_openat` (`56`, `AT_FDCWD`, `O_RDONLY` + auxiliary flags) opening an existing
    regular file matching `openatRdonlyLookup entries pathBytes = .ok (some bs)` (batch `stdinStream`). -/
theorem step_sys_openat_rdonly_gen_file {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dqFs dqPath : Dfrac}
    {entries : FsPath → Option FsEntry} {pathBytes bs rem : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_OPENAT)
    (hdfd : rb.x0.truncate 32 = AT_FDCWD_W32)
    (hflags : rb.x2.truncate 32 &&& ~~~OPEN_AUX_MASK = 0#32)
    (hnul : 0#8 ∉ pathBytes)
    (hopen : openatRdonlyLookup entries pathBytes = .ok (some bs)) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ stdinStream rem ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗
         ptsTo rb.x1 dqPath (pathBytes ++ [0#8])))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ fd : Nat, ∃ₛ desc : FdEntry,
          ⌜3 ≤ fd ∧ fd < FsState.maxOpenFds ∧ desc.kind = .localFile ∧ desc.offset = 0 ∧
           desc.accMode.canRead = true ∧ (AsmCore.normalizePath desc.path).isEmpty = false ∧
           ({ entries := entries } : FsState).files desc.path = some (.file bs)⌝ ∗
          regsOwn { rb with x0 := BitVec.ofNat 64 fd } ∗
          stdinStream rem ∗
          fdOwn (BitVec.ofNat 64 fd) .full desc ∗
          fsEntries dqFs entries ∗
          ptsTo rb.x1 dqPath (pathBytes ++ [0#8]))) := by
  simp only [fdOwn_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_openat_rdonly_gen_file_raw (dqFs := dqFs.toIris) (dqPath := dqPath.toIris) (rem := rem)
      halign hnr hdfd hflags hnul hopen)

/-- General `SYS_openat` (`56`, `AT_FDCWD`, `O_RDONLY` + auxiliary flags) opening an existing
    directory matching `openatRdonlyLookup entries pathBytes = .ok none` (batch `stdinStream`). -/
theorem step_sys_openat_rdonly_gen_dir {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dqFs dqPath : Dfrac}
    {entries : FsPath → Option FsEntry} {pathBytes rem : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_OPENAT)
    (hdfd : rb.x0.truncate 32 = AT_FDCWD_W32)
    (hflags : rb.x2.truncate 32 &&& ~~~OPEN_AUX_MASK = 0#32)
    (hnul : 0#8 ∉ pathBytes)
    (hopen : openatRdonlyLookup entries pathBytes = .ok none) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ stdinStream rem ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗
         ptsTo rb.x1 dqPath (pathBytes ++ [0#8])))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ fd : Nat, ∃ₛ desc : FdEntry,
          ⌜3 ≤ fd ∧ fd < FsState.maxOpenFds ∧ desc.kind = .localDir ∧ desc.offset = 0 ∧
           desc.accMode.canRead = true ∧ ({ entries := entries } : FsState).files desc.path = some .dir⌝ ∗
          regsOwn { rb with x0 := BitVec.ofNat 64 fd } ∗
          stdinStream rem ∗
          fdOwn (BitVec.ofNat 64 fd) .full desc ∗
          fsEntries dqFs entries ∗
          ptsTo rb.x1 dqPath (pathBytes ++ [0#8]))) := by
  simp only [fdOwn_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_openat_rdonly_gen_dir_raw (dqFs := dqFs.toIris) (dqPath := dqPath.toIris) (rem := rem)
      halign hnr hdfd hflags hnul hopen)

/-- General `SYS_openat` (`56`, `AT_FDCWD`, `!O_CREAT` + auxiliary flags) returning `-err` on
    any lookup error matching `openatRdonlyLookup entries pathBytes = .errno err` (batch `stdinStream`). -/
theorem step_sys_openat_rdonly_gen_err {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dqFs dqPath : Dfrac}
    {entries : FsPath → Option FsEntry} {pathBytes rem : List (BitVec 8)} {err : BitVec 64}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_OPENAT)
    (hdfd : rb.x0.truncate 32 = AT_FDCWD_W32)
    (hflags : rb.x2.truncate 32 &&& ~~~OPEN_AUX_MASK = 0#32)
    (hnul : 0#8 ∉ pathBytes)
    (hopen : openatRdonlyLookup entries pathBytes = .errno err) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ stdinStream rem ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗
         ptsTo rb.x1 dqPath (pathBytes ++ [0#8])))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := -err } ∗ stdinStream rem ∗ fdCredit 1 ∗ fsEntries dqFs entries ∗
         ptsTo rb.x1 dqPath (pathBytes ++ [0#8]))) :=
  of_rawStepAt4
    (step_sys_openat_rdonly_gen_err_raw (dqFs := dqFs.toIris) (dqPath := dqPath.toIris) (rem := rem)
      halign hnr hdfd hflags hnul hopen)

/-- Interactive-stdio variant of `step_sys_openat_rdonly_gen_file` (with all stdio slots open,
    `closed = 0#3`). -/
theorem step_sys_openat_rdonly_gen_file_interactive {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dqFs dqPath : Dfrac}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind}
    {entries : FsPath → Option FsEntry} {pathBytes bs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_OPENAT)
    (hdfd : rb.x0.truncate 32 = AT_FDCWD_W32)
    (hflags : rb.x2.truncate 32 &&& ~~~OPEN_AUX_MASK = 0#32)
    (hnul : 0#8 ∉ pathBytes)
    (hopen : openatRdonlyLookup entries pathBytes = .ok (some bs))
    (allBytes : Option (List (BitVec 8)) := none) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ stdinInteractive pos avail queue kIn kOut kErr 0#3 allBytes ∗
         fdCredit 1 ∗ fsEntries dqFs entries ∗ ptsTo rb.x1 dqPath (pathBytes ++ [0#8])))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ fd : Nat, ∃ₛ desc : FdEntry,
          ⌜3 ≤ fd ∧ fd < FsState.maxOpenFds ∧ desc.kind = .localFile ∧ desc.offset = 0 ∧
           desc.accMode.canRead = true ∧ (AsmCore.normalizePath desc.path).isEmpty = false ∧
           ({ entries := entries } : FsState).files desc.path = some (.file bs)⌝ ∗
          regsOwn { rb with x0 := BitVec.ofNat 64 fd } ∗
          stdinInteractive pos avail queue kIn kOut kErr 0#3 allBytes ∗
          fdOwn (BitVec.ofNat 64 fd) .full desc ∗
          fsEntries dqFs entries ∗
          ptsTo rb.x1 dqPath (pathBytes ++ [0#8]))) := by
  simp only [fdOwn_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_openat_rdonly_gen_file_interactive_raw (dqFs := dqFs.toIris) (dqPath := dqPath.toIris)
      (allBytes := allBytes) halign hnr hdfd hflags hnul hopen)

/-- Interactive-stdio variant of `step_sys_openat_rdonly_gen_dir` (with all stdio slots open,
    `closed = 0#3`). -/
theorem step_sys_openat_rdonly_gen_dir_interactive {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dqFs dqPath : Dfrac}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind}
    {entries : FsPath → Option FsEntry} {pathBytes : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_OPENAT)
    (hdfd : rb.x0.truncate 32 = AT_FDCWD_W32)
    (hflags : rb.x2.truncate 32 &&& ~~~OPEN_AUX_MASK = 0#32)
    (hnul : 0#8 ∉ pathBytes)
    (hopen : openatRdonlyLookup entries pathBytes = .ok none)
    (allBytes : Option (List (BitVec 8)) := none) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ stdinInteractive pos avail queue kIn kOut kErr 0#3 allBytes ∗
         fdCredit 1 ∗ fsEntries dqFs entries ∗ ptsTo rb.x1 dqPath (pathBytes ++ [0#8])))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ fd : Nat, ∃ₛ desc : FdEntry,
          ⌜3 ≤ fd ∧ fd < FsState.maxOpenFds ∧ desc.kind = .localDir ∧ desc.offset = 0 ∧
           desc.accMode.canRead = true ∧ ({ entries := entries } : FsState).files desc.path = some .dir⌝ ∗
          regsOwn { rb with x0 := BitVec.ofNat 64 fd } ∗
          stdinInteractive pos avail queue kIn kOut kErr 0#3 allBytes ∗
          fdOwn (BitVec.ofNat 64 fd) .full desc ∗
          fsEntries dqFs entries ∗
          ptsTo rb.x1 dqPath (pathBytes ++ [0#8]))) := by
  simp only [fdOwn_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_openat_rdonly_gen_dir_interactive_raw (dqFs := dqFs.toIris) (dqPath := dqPath.toIris)
      (allBytes := allBytes) halign hnr hdfd hflags hnul hopen)

/-- Interactive-stdio variant of `step_sys_openat_rdonly_gen_err` (with all stdio slots open,
    `closed = 0#3`). -/
theorem step_sys_openat_rdonly_gen_err_interactive {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dqFs dqPath : Dfrac}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind}
    {entries : FsPath → Option FsEntry} {pathBytes : List (BitVec 8)} {err : BitVec 64}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_OPENAT)
    (hdfd : rb.x0.truncate 32 = AT_FDCWD_W32)
    (hflags : rb.x2.truncate 32 &&& ~~~OPEN_AUX_MASK = 0#32)
    (hnul : 0#8 ∉ pathBytes)
    (hopen : openatRdonlyLookup entries pathBytes = .errno err)
    (allBytes : Option (List (BitVec 8)) := none) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ stdinInteractive pos avail queue kIn kOut kErr 0#3 allBytes ∗
         fdCredit 1 ∗ fsEntries dqFs entries ∗ ptsTo rb.x1 dqPath (pathBytes ++ [0#8])))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := -err } ∗
         stdinInteractive pos avail queue kIn kOut kErr 0#3 allBytes ∗
         fdCredit 1 ∗ fsEntries dqFs entries ∗ ptsTo rb.x1 dqPath (pathBytes ++ [0#8]))) :=
  of_rawStepAt4
    (step_sys_openat_rdonly_gen_err_interactive_raw (dqFs := dqFs.toIris) (dqPath := dqPath.toIris)
      (allBytes := allBytes) halign hnr hdfd hflags hnul hopen)

/-- `SYS_openat` (`56`, `AT_FDCWD`) `O_WRONLY | O_CREAT | O_TRUNC`, creating or truncating to `[]`. -/
theorem step_sys_openat_wronly_creat_trunc {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dqPath : Dfrac}
    {entries : FsPath → Option FsEntry} {pathBytes rem : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_OPENAT)
    (hdfd : rb.x0.truncate 32 = AT_FDCWD_W32)
    (hflags : rb.x2.truncate 32 &&& ~~~OPEN_AUX_MASK = OPEN_WRONLY_CREAT_TRUNC_BASE)
    (hnul : 0#8 ∉ pathBytes)
    (hplen : pathBytes.length < PATH_MAX)
    (hpath : ValidRelFilePath (cStringOfBytes pathBytes))
    (hnotdir : entries (normalizePath (cStringOfBytes pathBytes)) ≠ some .dir)
    (hanc : ancestorWalkErrno? { entries := entries } (cStringOfBytes pathBytes) = none := by rfl)
    (hmode : rb.x3.truncate 32 &&& O_CREAT_OWNER_RW_MASK = O_CREAT_OWNER_RW_MASK := by decide +revert) :
    let rawPath := cStringOfBytes pathBytes
    let normPath := normalizePath rawPath
    let cloexec := (rb.x2.truncate 32 &&& O_CLOEXEC_W32) != 0#32
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ stdinStream rem ∗ fdCredit 1 ∗ fsEntries .full entries ∗
         ptsTo rb.x1 dqPath (pathBytes ++ [0#8])))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ fd : Nat,
          ⌜3 ≤ fd ∧ fd < FsState.maxOpenFds⌝ ∗
          regsOwn { rb with x0 := BitVec.ofNat 64 fd } ∗
          stdinStream rem ∗
          fdOwn (BitVec.ofNat 64 fd) .full
            { path := rawPath, accMode := .wronly, append := false,
              cloexec := cloexec, offset := 0 } ∗
          fsEntries .full (updateFsEntries entries normPath (some (.file []))) ∗
          ptsTo rb.x1 dqPath (pathBytes ++ [0#8]))) := by
  intro rawPath normPath cloexec
  simp only [fdOwn_unseal, fsEntries_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_openat_wronly_creat_trunc_raw (dqPath := dqPath.toIris) (rem := rem)
      halign hnr hdfd hflags hnul hplen hpath hnotdir hanc hmode)

/-- `SYS_read` (`63`) on an open readable `.localFile` descriptor into `ptsToUninit rb.x1 rb.x2.toNat`. -/
theorem step_sys_read_file_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {dqFs : Dfrac}
    {desc : FdEntry} {entries : FsPath → Option FsEntry} {content : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_3 : 3 ≤ fd.toNat)
    (hfd_lt : fd.toNat < FsState.maxOpenFds)
    (hkind : desc.kind = .localFile)
    (hreadable : desc.accMode.canRead = true)
    (hpath : (normalizePath desc.path).isEmpty = false)
    (hfile : entries (normalizePath desc.path) = some (.file content))
    (hlfs : desc.offset + rb.x2.toNat ≤ MAX_LFS_FILESIZE := by omega)
    (hmax : rb.x2.toNat ≤ MAX_RW_COUNT := by omega)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let chunk := (content.drop desc.offset).take rb.x2.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ fdOwn fd .full desc ∗ fsEntries dqFs entries ∗
         ptsToUninit rb.x1 rb.x2.toNat))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
         fdOwn fd .full { desc with offset := desc.offset + chunk.length } ∗
         fsEntries dqFs entries ∗
         ptsTo rb.x1 .full chunk ∗
         ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length))) := by
  intro chunk
  simp only [fdOwn_unseal, ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_read_file_uninit_raw (dqFs := dqFs.toIris)
      halign hnr hfd hfd_3 hfd_lt hkind hreadable hpath hfile hlfs hmax hzero)

/-- `SYS_read` (`63`) on an open readable `.localFile` descriptor into initialized `ptsTo rb.x1 .full oldBuf`. -/
theorem step_sys_read_file {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {dqFs : Dfrac}
    {desc : FdEntry} {entries : FsPath → Option FsEntry} {content oldBuf : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_3 : 3 ≤ fd.toNat)
    (hfd_lt : fd.toNat < FsState.maxOpenFds)
    (hkind : desc.kind = .localFile)
    (hreadable : desc.accMode.canRead = true)
    (hpath : (normalizePath desc.path).isEmpty = false)
    (hfile : entries (normalizePath desc.path) = some (.file content))
    (hlen : oldBuf.length = rb.x2.toNat)
    (hlfs : desc.offset + rb.x2.toNat ≤ MAX_LFS_FILESIZE := by omega)
    (hmax : rb.x2.toNat ≤ MAX_RW_COUNT := by omega)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let chunk := (content.drop desc.offset).take rb.x2.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ fdOwn fd .full desc ∗ fsEntries dqFs entries ∗
         ptsTo rb.x1 .full oldBuf))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
         fdOwn fd .full { desc with offset := desc.offset + chunk.length } ∗
         fsEntries dqFs entries ∗
         ptsTo rb.x1 .full chunk ∗
         ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length))) := by
  intro chunk
  simp only [fdOwn_unseal, ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_read_file_raw (dqFs := dqFs.toIris)
      halign hnr hfd hfd_3 hfd_lt hkind hreadable hpath hfile hlen hlfs hmax hzero)

/-- `SYS_write` (`64`) on an open writable non-append `.localFile` descriptor. -/
theorem step_sys_write_file {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {dqBuf : Dfrac} {desc : FdEntry}
    {entries : FsPath → Option FsEntry} {content writeBytes : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITE)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_3 : 3 ≤ fd.toNat)
    (hfd_lt : fd.toNat < FsState.maxOpenFds)
    (hkind : desc.kind = .localFile)
    (hwritable : desc.accMode.canWrite = true)
    (happend : desc.append = false)
    (hpath : (normalizePath desc.path).isEmpty = false)
    (hfile : entries (normalizePath desc.path) = some (.file content))
    (hlen : writeBytes.length = rb.x2.toNat)
    (hsafe : desc.offset + writeBytes.length ≤ FS_SAFE_MAX_FILESIZE := by omega)
    (hmax : writeBytes.length ≤ MAX_RW_COUNT := by omega)
    (hzero : writeBytes = [] → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let normPath := normalizePath desc.path
    let newContent := spliceFileWrite content desc.offset writeBytes
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ fdOwn fd .full desc ∗ fsEntries .full entries ∗
         ptsTo rb.x1 dqBuf writeBytes))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := rb.x2 } ∗
         fdOwn fd .full { desc with offset := desc.offset + writeBytes.length } ∗
         fsEntries .full (updateFsEntries entries normPath (some (.file newContent))) ∗
         ptsTo rb.x1 dqBuf writeBytes)) := by
  intro normPath newContent
  simp only [fdOwn_unseal, fsEntries_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_write_file_raw (dqBuf := dqBuf.toIris)
      halign hnr hfd hfd_3 hfd_lt hkind hwritable happend hpath hfile hlen hsafe hmax hzero)

/-- `SYS_writev` (`66`) on `stdout` (`W0 = 1`) over `segs` backed by `IovecReadable Pbufs segs`. -/
theorem step_sys_writev_stdout {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dqFd dqIov : Dfrac} {desc : FdEntry}
    {outBytes : List (BitVec 8)} {segs : List (BitVec 64 × List (BitVec 8))} {Pbufs : SepProp}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITEV)
    (hfd : rb.x0.truncate 32 = 1#32)
    (hiovcnt : (rb.x2.truncate 32).toNat = segs.length)
    (hmax_iov : segs.length ≤ UIO_MAXIOV)
    (hvec_va : segs ≠ [] → rb.x1.toNat + 16 * segs.length ≤ USER_VA_LIMIT)
    (htotal : (concatIovecBytes segs).length ≤ MAX_RW_COUNT)
    (hbufs : IovecReadable Pbufs segs)
    (hdesc : desc.kind ≠ .localFile ∨ desc.offset + (concatIovecBytes segs).length ≤ MAX_LFS_FILESIZE := by decide) :
    let written := concatIovecBytes segs
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ fdOwn 1#64 dqFd desc ∗ stdoutStream outBytes ∗
         ptsTo rb.x1 dqIov (encodeIovecs segs) ∗ Pbufs))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := BitVec.ofNat 64 written.length } ∗
         fdOwn 1#64 dqFd desc ∗ stdoutStream (outBytes ++ written) ∗
         ptsTo rb.x1 dqIov (encodeIovecs segs) ∗ Pbufs)) := by
  intro written
  obtain ⟨fBufs, hraw, hneut, rfl⟩ := iovecReadable_to_raw hbufs
  haveI := hneut
  exact of_rawStepAt4
    (step_sys_writev_stdout_raw (dqFd := dqFd.toIris) (dqIov := dqIov.toIris)
      halign hnr hfd hiovcnt hmax_iov hvec_va htotal hraw hdesc)

/-- `SYS_writev` (`66`) on `stderr` (`W0 = 2`) over `segs` backed by `IovecReadable Pbufs segs`. -/
theorem step_sys_writev_stderr {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dqFd dqIov : Dfrac} {desc : FdEntry}
    {errBytes : List (BitVec 8)} {segs : List (BitVec 64 × List (BitVec 8))} {Pbufs : SepProp}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITEV)
    (hfd : rb.x0.truncate 32 = 2#32)
    (hiovcnt : (rb.x2.truncate 32).toNat = segs.length)
    (hmax_iov : segs.length ≤ UIO_MAXIOV)
    (hvec_va : segs ≠ [] → rb.x1.toNat + 16 * segs.length ≤ USER_VA_LIMIT)
    (htotal : (concatIovecBytes segs).length ≤ MAX_RW_COUNT)
    (hbufs : IovecReadable Pbufs segs)
    (hdesc : desc.kind ≠ .localFile ∨ desc.offset + (concatIovecBytes segs).length ≤ MAX_LFS_FILESIZE := by decide) :
    let written := concatIovecBytes segs
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ fdOwn 2#64 dqFd desc ∗ stderrStream errBytes ∗
         ptsTo rb.x1 dqIov (encodeIovecs segs) ∗ Pbufs))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := BitVec.ofNat 64 written.length } ∗
         fdOwn 2#64 dqFd desc ∗ stderrStream (errBytes ++ written) ∗
         ptsTo rb.x1 dqIov (encodeIovecs segs) ∗ Pbufs)) := by
  intro written
  obtain ⟨fBufs, hraw, hneut, rfl⟩ := iovecReadable_to_raw hbufs
  haveI := hneut
  exact of_rawStepAt4
    (step_sys_writev_stderr_raw (dqFd := dqFd.toIris) (dqIov := dqIov.toIris)
      halign hnr hfd hiovcnt hmax_iov hvec_va htotal hraw hdesc)

/-- `SYS_writev` (`66`) on open `stdout` (`W0 = 1`) in interactive channel mode over `segs`
    backed by `IovecReadable Pbufs segs`. -/
theorem step_sys_writev_stdout_channel {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dqFd dqIov : Dfrac} {desc : FdEntry}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {evs : List StdioChannelEvent}
    {segs : List (BitVec 64 × List (BitVec 8))} {Pbufs : SepProp}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_WRITEV) (hfd : rb.x0.truncate 32 = 1#32)
    (hopen : (closed &&& 2#3) = 0#3 := by decide)
    (hiovcnt : (rb.x2.truncate 32).toNat = segs.length) (hmax_iov : segs.length ≤ UIO_MAXIOV)
    (hvec_va : segs ≠ [] → rb.x1.toNat + 16 * segs.length ≤ USER_VA_LIMIT)
    (htotal : (concatIovecBytes segs).length ≤ MAX_RW_COUNT)
    (hbufs : IovecReadable Pbufs segs)
    (hdesc : desc.kind ≠ .localFile ∨ desc.offset + (concatIovecBytes segs).length ≤ MAX_LFS_FILESIZE := by decide)
    (allBytes : Option (List (BitVec 8)) := none) :
    let written := concatIovecBytes segs
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ fdOwn 1#64 dqFd desc ∗
         stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ channelTrace evs ∗
         ptsTo rb.x1 dqIov (encodeIovecs segs) ∗ Pbufs))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := BitVec.ofNat 64 written.length } ∗
         fdOwn 1#64 dqFd desc ∗
         stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗
         channelTrace (evs ++ written.map .stdoutByte) ∗
         ptsTo rb.x1 dqIov (encodeIovecs segs) ∗ Pbufs)) := by
  intro written
  obtain ⟨fBufs, hraw, hneut, rfl⟩ := iovecReadable_to_raw hbufs
  haveI := hneut
  exact of_rawStepAt4
    (step_sys_writev_stdout_channel_raw (dqFd := dqFd.toIris) (dqIov := dqIov.toIris)
      halign hnr hfd hopen hiovcnt hmax_iov hvec_va htotal hraw hdesc)

/-- `SYS_writev` (`66`) on open `stderr` (`W0 = 2`) in interactive channel mode over `segs`
    backed by `IovecReadable Pbufs segs`. -/
theorem step_sys_writev_stderr_channel {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dqFd dqIov : Dfrac} {desc : FdEntry}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {evs : List StdioChannelEvent}
    {segs : List (BitVec 64 × List (BitVec 8))} {Pbufs : SepProp}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_WRITEV) (hfd : rb.x0.truncate 32 = 2#32)
    (hopen : (closed &&& 4#3) = 0#3 := by decide)
    (hiovcnt : (rb.x2.truncate 32).toNat = segs.length) (hmax_iov : segs.length ≤ UIO_MAXIOV)
    (hvec_va : segs ≠ [] → rb.x1.toNat + 16 * segs.length ≤ USER_VA_LIMIT)
    (htotal : (concatIovecBytes segs).length ≤ MAX_RW_COUNT)
    (hbufs : IovecReadable Pbufs segs)
    (hdesc : desc.kind ≠ .localFile ∨ desc.offset + (concatIovecBytes segs).length ≤ MAX_LFS_FILESIZE := by decide)
    (allBytes : Option (List (BitVec 8)) := none) :
    let written := concatIovecBytes segs
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ fdOwn 2#64 dqFd desc ∗
         stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ channelTrace evs ∗
         ptsTo rb.x1 dqIov (encodeIovecs segs) ∗ Pbufs))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := BitVec.ofNat 64 written.length } ∗
         fdOwn 2#64 dqFd desc ∗
         stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗
         channelTrace (evs ++ written.map .stderrByte) ∗
         ptsTo rb.x1 dqIov (encodeIovecs segs) ∗ Pbufs)) := by
  intro written
  obtain ⟨fBufs, hraw, hneut, rfl⟩ := iovecReadable_to_raw hbufs
  haveI := hneut
  exact of_rawStepAt4
    (step_sys_writev_stderr_channel_raw (dqFd := dqFd.toIris) (dqIov := dqIov.toIris)
      halign hnr hfd hopen hiovcnt hmax_iov hvec_va htotal hraw hdesc)

/-- `SYS_writev` (`66`) on an open writable non-append `.localFile` descriptor. -/
theorem step_sys_writev_file {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {fd : BitVec 64} {dqIov : Dfrac} {desc : FdEntry}
    {entries : FsPath → Option FsEntry} {content : List (BitVec 8)}
    {segs : List (BitVec 64 × List (BitVec 8))} {Pbufs : SepProp}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITEV)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_3 : 3 ≤ fd.toNat)
    (hfd_lt : fd.toNat < FsState.maxOpenFds)
    (hkind : desc.kind = .localFile)
    (hwritable : desc.accMode.canWrite = true)
    (happend : desc.append = false)
    (hpath : (normalizePath desc.path).isEmpty = false)
    (hfile : entries (normalizePath desc.path) = some (.file content))
    (hiovcnt : (rb.x2.truncate 32).toNat = segs.length)
    (hmax_iov : segs.length ≤ UIO_MAXIOV)
    (hvec_va : segs ≠ [] → rb.x1.toNat + 16 * segs.length ≤ USER_VA_LIMIT)
    (htotal : (concatIovecBytes segs).length ≤ MAX_RW_COUNT)
    (hsafe : desc.offset + (concatIovecBytes segs).length ≤ FS_SAFE_MAX_FILESIZE)
    (hbufs : IovecReadable Pbufs segs) :
    let written := concatIovecBytes segs
    let normPath := normalizePath desc.path
    let newContent := spliceFileWrite content desc.offset written
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ fdOwn fd .full desc ∗ fsEntries .full entries ∗
         ptsTo rb.x1 dqIov (encodeIovecs segs) ∗ Pbufs))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := BitVec.ofNat 64 written.length } ∗
         fdOwn fd .full { desc with offset := desc.offset + written.length } ∗
         fsEntries .full (updateFsEntries entries normPath (some (.file newContent))) ∗
         ptsTo rb.x1 dqIov (encodeIovecs segs) ∗ Pbufs)) := by
  intro written normPath newContent
  obtain ⟨fBufs, hraw, hneut, rfl⟩ := iovecReadable_to_raw hbufs
  haveI := hneut
  simp only [fdOwn_unseal, fsEntries_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_writev_file_raw (dqIov := dqIov.toIris)
      halign hnr hfd hfd_3 hfd_lt hkind hwritable happend hpath hfile
      hiovcnt hmax_iov hvec_va htotal hsafe hraw)

end Reaches

/-! ## Initial-State & ELF Process Adequacy -/

/-- Canonical 48-bit user virtual-address mapping invariant: every mapped byte in `m` lies strictly
    below `USER_VA_LIMIT` (`2 ^ 48`). -/
@[expose] def UserVaMappedMem (m : Memory) : Prop :=
  ∀ a : BitVec 64, (m.perm a).mapped = true → a.toNat < USER_VA_LIMIT

/-- Pending-signal invariant: every pending bit in `s.sigPending` is currently blocked in
    `s.sigMask` and at most `SIGABRT_BIT` (`0x20#64`) is ever pending. -/
@[expose] def SigStateInvState (s : State) : Prop :=
  (s.sigPending &&& ~~~s.sigMask) = 0#64 ∧
  (s.sigPending &&& ~~~SIGABRT_BIT) = 0#64 ∧
  s.os.rlimits = {}

theorem elf_loadState_userVaMapped {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hload : img.loadState inputs = .ok s0) : UserVaMappedMem s0.mem :=
  loadState_userVaMapped htop hload

/-- Any state preserving `fs.stdioClosed` from an `ElfImage.loadState` result starts with all
    standard streams open (`stdioClosed = 0#3`). -/
theorem loadState_stdioClosed_of_eq {img : ElfImage} {inputs : ProcessInputs}
    {s_load s : State}
    (hload : img.loadState inputs = .ok s_load)
    (hcl : s.fs.stdioClosed = s_load.fs.stdioClosed) :
    s.fs.stdioClosed = 0#3 := by
  rw [hcl, (loadState_status_and_fs hload).2.2.1]
  rfl

/-- Any state preserving `fs.stdioClosed` from an `initFsState` equality starts with all
    standard streams open (`stdioClosed = 0#3`). -/
theorem fs_stdioClosed_of_initFsState {inputs : ProcessInputs}
    {s_load s : State}
    (hfs : s_load.fs = initFsState inputs)
    (hcl : s.fs.stdioClosed = s_load.fs.stdioClosed) :
    s.fs.stdioClosed = 0#3 := by
  rw [hcl, hfs]
  rfl

/-- Any state preserving `fs.fds 1#64` from an `ElfImage.loadState` result starts with a
    writable `.stdio` descriptor on `fd = 1`. -/
theorem loadState_stdioFd1_of_eq {img : ElfImage} {inputs : ProcessInputs}
    {s_load s : State}
    (hload : img.loadState inputs = .ok s_load)
    (hfd : s.fs.fds 1#64 = s_load.fs.fds 1#64) :
    ∃ d, s.fs.fds 1#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
  refine ⟨stdioOutFd, ?_, rfl, rfl⟩
  rw [hfd, (loadState_status_and_fs hload).2.2.1]; rfl

/-- Any state preserving `fs.fds 1#64` from an `initFsState` equality starts with a
    writable `.stdio` descriptor on `fd = 1`. -/
theorem fs_stdioFd1_of_initFsState {inputs : ProcessInputs}
    {s_load s : State}
    (hfs : s_load.fs = initFsState inputs)
    (hfd : s.fs.fds 1#64 = s_load.fs.fds 1#64) :
    ∃ d, s.fs.fds 1#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
  refine ⟨stdioOutFd, ?_, rfl, rfl⟩
  rw [hfd, hfs]; rfl

/-- Any state preserving `fs.fds 2#64` from an `ElfImage.loadState` result starts with a
    writable `.stdio` descriptor on `fd = 2`. -/
theorem loadState_stdioFd2_of_eq {img : ElfImage} {inputs : ProcessInputs}
    {s_load s : State}
    (hload : img.loadState inputs = .ok s_load)
    (hfd : s.fs.fds 2#64 = s_load.fs.fds 2#64) :
    ∃ d, s.fs.fds 2#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
  refine ⟨stdioOutFd, ?_, rfl, rfl⟩
  rw [hfd, (loadState_status_and_fs hload).2.2.1]; rfl

/-- Any state preserving `fs.fds 2#64` from an `initFsState` equality starts with a
    writable `.stdio` descriptor on `fd = 2`. -/
theorem fs_stdioFd2_of_initFsState {inputs : ProcessInputs}
    {s_load s : State}
    (hfs : s_load.fs = initFsState inputs)
    (hfd : s.fs.fds 2#64 = s_load.fs.fds 2#64) :
    ∃ d, s.fs.fds 2#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
  refine ⟨stdioOutFd, ?_, rfl, rfl⟩
  rw [hfd, hfs]; rfl

theorem stateBaseWorldAt_adequacy (g : VaGranularity) {onExit : ProcessOutcome → Prop}
    {oom : State → Prop} {s0 : State} {entryPc : BitVec 64}
    (hrun : s0.status = .Running) (hpc : s0.pc = entryPc) (hva : UserVaMappedMem s0.mem)
    (hexec : stateBaseWorldAt g s0 ⊢ ExecAt onExit entryPc)
    (hsig : SigStateInvState s0 := by decide)
    (hstd : s0.fs.stdioClosed = 0#3 := by
      first
      | rfl
      | (with_reducible assumption)
      | (apply _root_.AtomSep.loadState_stdioClosed_of_eq; (with_reducible assumption); rfl)
      | (apply _root_.AtomSep.fs_stdioClosed_of_initFsState; (with_reducible assumption); rfl))
    (hfd1 : ∃ d, s0.fs.fds 1#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      first
      | exact ⟨stdioOutFd, rfl, rfl, rfl⟩
      | (with_reducible assumption)
      | (apply _root_.AtomSep.loadState_stdioFd1_of_eq; (with_reducible assumption); rfl)
      | (apply _root_.AtomSep.fs_stdioFd1_of_initFsState; (with_reducible assumption); rfl))
    (hfd2 : ∃ d, s0.fs.fds 2#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      first
      | exact ⟨stdioOutFd, rfl, rfl, rfl⟩
      | (with_reducible assumption)
      | (apply _root_.AtomSep.loadState_stdioFd2_of_eq; (with_reducible assumption); rfl)
      | (apply _root_.AtomSep.fs_stdioFd2_of_initFsState; (with_reducible assumption); rfl)) :
    ProcessRunsTo Program.pureMem s0 onExit oom :=
  CoreGeneric.stateBaseWorldAt_adequacy arm64ModelArch g hrun hpc hva hexec hsig hstd hfd1 hfd2

theorem stateBaseWorld_adequacy {onExit : ProcessOutcome → Prop} {oom : State → Prop}
    {s0 : State} {entryPc : BitVec 64}
    (hrun : s0.status = .Running) (hpc : s0.pc = entryPc) (hva : UserVaMappedMem s0.mem)
    (hexec : stateBaseWorld s0 ⊢ ExecAt onExit entryPc)
    (hsig : SigStateInvState s0 := by decide)
    (hstd : s0.fs.stdioClosed = 0#3 := by
      first
      | rfl
      | (with_reducible assumption)
      | (apply _root_.AtomSep.loadState_stdioClosed_of_eq; (with_reducible assumption); rfl)
      | (apply _root_.AtomSep.fs_stdioClosed_of_initFsState; (with_reducible assumption); rfl))
    (hfd1 : ∃ d, s0.fs.fds 1#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      first
      | exact ⟨stdioOutFd, rfl, rfl, rfl⟩
      | (with_reducible assumption)
      | (apply _root_.AtomSep.loadState_stdioFd1_of_eq; (with_reducible assumption); rfl)
      | (apply _root_.AtomSep.fs_stdioFd1_of_initFsState; (with_reducible assumption); rfl))
    (hfd2 : ∃ d, s0.fs.fds 2#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      first
      | exact ⟨stdioOutFd, rfl, rfl, rfl⟩
      | (with_reducible assumption)
      | (apply _root_.AtomSep.loadState_stdioFd2_of_eq; (with_reducible assumption); rfl)
      | (apply _root_.AtomSep.fs_stdioFd2_of_initFsState; (with_reducible assumption); rfl)) :
    ProcessRunsTo Program.pureMem s0 onExit oom :=
  CoreGeneric.stateBaseWorld_adequacy arm64ModelArch hrun hpc hva hexec hsig hstd hfd1 hfd2

theorem elf_loadState_adequacy_at (g : VaGranularity) {img : ElfImage} {inputs : ProcessInputs}
    {s0 : State} {onExit : ProcessOutcome → Prop} {oom : State → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs = .ok s0)
    (hexec : fullStateWorldAt g s0 ⊢ ExecAt onExit img.entry) :
    ProcessRunsTo Program.pureMem s0 onExit oom := by
  try (unseal_late)
  first | done | exact (elf_loadState_adequacy_raw_at g htop hrlim hload hexec)

theorem elf_loadState_adequacy {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    {onExit : ProcessOutcome → Prop} {oom : State → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs = .ok s0)
    (hexec : fullStateWorld s0 ⊢ ExecAt onExit img.entry) :
    ProcessRunsTo Program.pureMem s0 onExit oom :=
  elf_loadState_adequacy_at .gib64 htop hrlim hload hexec

/-- Direct OOM-mode adequacy from `oomAllowed ∗ stateBaseWorldAt g s0`: permits
    `ExecStatus.OutOfMemory` termination (`oom := fun _ => True`) with unbounded physical memory
    and `.gib64` VA slots. -/
theorem stateBaseWorldAt_adequacy_oom (g : VaGranularity) {onExit : ProcessOutcome → Prop}
    {s0 : State} {entryPc : BitVec 64}
    (hrun : s0.status = .Running) (hpc : s0.pc = entryPc) (hva : UserVaMappedMem s0.mem)
    (hexec : (oomAllowed ∗ stateBaseWorldAt g s0) ⊢ ExecAt onExit entryPc)
    (hsig : SigStateInvState s0 := by decide)
    (hstd : s0.fs.stdioClosed = 0#3 := by
      first
      | rfl
      | (with_reducible assumption)
      | (apply _root_.AtomSep.loadState_stdioClosed_of_eq; (with_reducible assumption); rfl)
      | (apply _root_.AtomSep.fs_stdioClosed_of_initFsState; (with_reducible assumption); rfl))
    (hfd1 : ∃ d, s0.fs.fds 1#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      first
      | exact ⟨stdioOutFd, rfl, rfl, rfl⟩
      | (with_reducible assumption)
      | (apply _root_.AtomSep.loadState_stdioFd1_of_eq; (with_reducible assumption); rfl)
      | (apply _root_.AtomSep.fs_stdioFd1_of_initFsState; (with_reducible assumption); rfl))
    (hfd2 : ∃ d, s0.fs.fds 2#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      first
      | exact ⟨stdioOutFd, rfl, rfl, rfl⟩
      | (with_reducible assumption)
      | (apply _root_.AtomSep.loadState_stdioFd2_of_eq; (with_reducible assumption); rfl)
      | (apply _root_.AtomSep.fs_stdioFd2_of_initFsState; (with_reducible assumption); rfl)) :
    ProcessRunsTo Program.pureMem s0 onExit (fun _ => True) :=
  CoreGeneric.stateBaseWorldAt_adequacy_oom arm64ModelArch g hrun hpc hva hexec hsig hstd hfd1 hfd2

/-- Direct OOM-mode adequacy from `oomAllowed ∗ fullStateWorldAt g s0`. -/
theorem fullStateWorldAt_adequacy_oom (g : VaGranularity) {onExit : ProcessOutcome → Prop}
    {s0 : State} {entryPc : BitVec 64}
    (hrun : s0.status = .Running) (hpc : s0.pc = entryPc) (hva : UserVaMappedMem s0.mem)
    (hexec : (oomAllowed ∗ fullStateWorldAt g s0) ⊢ ExecAt onExit entryPc)
    (hsig : SigStateInvState s0)
    (hfd0 : s0.fs.fds 0#64 = some { path := "", accMode := .rdonly, append := false, cloexec := false, offset := 0, kind := .stdio })
    (hfd1 : s0.fs.fds 1#64 = some stdioOutFdEntry)
    (hfd2 : s0.fs.fds 2#64 = some stdioOutFdEntry)
    (hstd : s0.fs.stdioClosed = 0#3 := by rfl)
    (hpos : s0.fs.stdinPos = 0 := by rfl)
    (hq : s0.fs.stdinQueue = [] := by rfl) :
    ProcessRunsTo Program.pureMem s0 onExit (fun _ => True) :=
  CoreGeneric.fullStateWorldAt_adequacy_oom arm64ModelArch g hrun hpc hva hexec hsig
    hfd0 hfd1 hfd2 hstd hpos hq

/-- Direct OOM-mode `ElfImage.loadState` adequacy at VA slot granularity `g`: discharges
    `ProcessRunsTo Program.pureMem s0 onExit (fun _ => True)` directly from
    `oomAllowed ∗ fullStateWorldAt g s0 ⊢ ExecAt onExit img.entry`. -/
theorem elf_loadState_adequacy_oom_at (g : VaGranularity) {img : ElfImage} {inputs : ProcessInputs}
    {s0 : State} {onExit : ProcessOutcome → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs = .ok s0)
    (hexec : (oomAllowed ∗ fullStateWorldAt g s0) ⊢ ExecAt onExit img.entry) :
    ProcessRunsTo Program.pureMem s0 onExit (fun _ => True) := by
  obtain ⟨hrun, hpc, hfs, _⟩ := loadState_status_and_fs hload
  exact fullStateWorldAt_adequacy_oom g hrun hpc (loadState_userVaMapped htop hload) hexec
    (loadState_sigStateInv hrlim hload)
    (by rw [hfs, initFsState_fds]; rfl)
    (by rw [hfs, initFsState_fds]; rfl)
    (by rw [hfs, initFsState_fds]; rfl)
    (by rw [hfs]; rfl)
    (by rw [hfs]; rfl)
    (by rw [hfs]; rfl)

/-- Direct OOM-mode `ElfImage.loadState` adequacy at `.gib64` granularity. -/
theorem elf_loadState_adequacy_oom {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    {onExit : ProcessOutcome → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs = .ok s0)
    (hexec : (oomAllowed ∗ fullStateWorld s0) ⊢ ExecAt onExit img.entry) :
    ProcessRunsTo Program.pureMem s0 onExit (fun _ => True) :=
  elf_loadState_adequacy_oom_at .gib64 htop hrlim hload hexec

/-- Direct OOM-mode partial adequacy from
    `oomAllowed ∗ stateBaseWorldAt g s0 ∗ stopAllowed onStop`, permitting simultaneous
    `oomAllowed` and `stopAllowed onStop` (e.g. `stopAllowed (partialStop onExit)`). -/
theorem stateBaseWorldAt_partial_adequacy_oom (g : VaGranularity)
    {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {s0 : State} {entryPc : BitVec 64}
    (hrun : s0.status = .Running) (hpc : s0.pc = entryPc) (hva : UserVaMappedMem s0.mem)
    (hexec : (oomAllowed ∗ stateBaseWorldAt g s0 ∗ stopAllowed onStop) ⊢ ExecAt onExit entryPc)
    (hstop_part : ∀ u, u.status = .Running → onStop u →
      ProcessPartialRunsTo Program.pureMem u onExit (fun _ => True))
    (hsig : SigStateInvState s0 := by decide)
    (hstd : s0.fs.stdioClosed = 0#3 := by
      first
      | rfl
      | (with_reducible assumption)
      | (apply _root_.AtomSep.loadState_stdioClosed_of_eq; (with_reducible assumption); rfl)
      | (apply _root_.AtomSep.fs_stdioClosed_of_initFsState; (with_reducible assumption); rfl))
    (hfd1 : ∃ d, s0.fs.fds 1#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      first
      | exact ⟨stdioOutFd, rfl, rfl, rfl⟩
      | (with_reducible assumption)
      | (apply _root_.AtomSep.loadState_stdioFd1_of_eq; (with_reducible assumption); rfl)
      | (apply _root_.AtomSep.fs_stdioFd1_of_initFsState; (with_reducible assumption); rfl))
    (hfd2 : ∃ d, s0.fs.fds 2#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      first
      | exact ⟨stdioOutFd, rfl, rfl, rfl⟩
      | (with_reducible assumption)
      | (apply _root_.AtomSep.loadState_stdioFd2_of_eq; (with_reducible assumption); rfl)
      | (apply _root_.AtomSep.fs_stdioFd2_of_initFsState; (with_reducible assumption); rfl)) :
    ProcessPartialRunsTo Program.pureMem s0 onExit (fun _ => True) :=
  CoreGeneric.stateBaseWorldAt_partial_adequacy_oom arm64ModelArch g hrun hpc hva hexec hstop_part
    hsig hstd hfd1 hfd2

/-- Direct OOM-mode partial adequacy from
    `oomAllowed ∗ stateBaseWorld s0 ∗ stopAllowed onStop` at `.gib64` granularity. -/
theorem stateBaseWorld_partial_adequacy_oom
    {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {s0 : State} {entryPc : BitVec 64}
    (hrun : s0.status = .Running) (hpc : s0.pc = entryPc) (hva : UserVaMappedMem s0.mem)
    (hexec : (oomAllowed ∗ stateBaseWorld s0 ∗ stopAllowed onStop) ⊢ ExecAt onExit entryPc)
    (hstop_part : ∀ u, u.status = .Running → onStop u →
      ProcessPartialRunsTo Program.pureMem u onExit (fun _ => True))
    (hsig : SigStateInvState s0 := by decide)
    (hstd : s0.fs.stdioClosed = 0#3 := by
      first
      | rfl
      | (with_reducible assumption)
      | (apply _root_.AtomSep.loadState_stdioClosed_of_eq; (with_reducible assumption); rfl)
      | (apply _root_.AtomSep.fs_stdioClosed_of_initFsState; (with_reducible assumption); rfl))
    (hfd1 : ∃ d, s0.fs.fds 1#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      first
      | exact ⟨stdioOutFd, rfl, rfl, rfl⟩
      | (with_reducible assumption)
      | (apply _root_.AtomSep.loadState_stdioFd1_of_eq; (with_reducible assumption); rfl)
      | (apply _root_.AtomSep.fs_stdioFd1_of_initFsState; (with_reducible assumption); rfl))
    (hfd2 : ∃ d, s0.fs.fds 2#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      first
      | exact ⟨stdioOutFd, rfl, rfl, rfl⟩
      | (with_reducible assumption)
      | (apply _root_.AtomSep.loadState_stdioFd2_of_eq; (with_reducible assumption); rfl)
      | (apply _root_.AtomSep.fs_stdioFd2_of_initFsState; (with_reducible assumption); rfl)) :
    ProcessPartialRunsTo Program.pureMem s0 onExit (fun _ => True) :=
  CoreGeneric.stateBaseWorld_partial_adequacy_oom arm64ModelArch hrun hpc hva hexec hstop_part
    hsig hstd hfd1 hfd2

/-- Direct OOM-mode partial adequacy from
    `oomAllowed ∗ fullStateWorldAt g s0 ∗ stopAllowed onStop`. -/
theorem fullStateWorldAt_partial_adequacy_oom (g : VaGranularity)
    {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    {s0 : State} {entryPc : BitVec 64}
    (hrun : s0.status = .Running) (hpc : s0.pc = entryPc) (hva : UserVaMappedMem s0.mem)
    (hexec : (oomAllowed ∗ fullStateWorldAt g s0 ∗ stopAllowed onStop) ⊢ ExecAt onExit entryPc)
    (hstop_part : ∀ u, u.status = .Running → onStop u →
      ProcessPartialRunsTo Program.pureMem u onExit (fun _ => True))
    (hsig : SigStateInvState s0)
    (hfd0 : s0.fs.fds 0#64 = some { path := "", accMode := .rdonly, append := false, cloexec := false, offset := 0, kind := .stdio })
    (hfd1 : s0.fs.fds 1#64 = some stdioOutFdEntry)
    (hfd2 : s0.fs.fds 2#64 = some stdioOutFdEntry)
    (hstd : s0.fs.stdioClosed = 0#3 := by rfl)
    (hpos : s0.fs.stdinPos = 0 := by rfl)
    (hq : s0.fs.stdinQueue = [] := by rfl) :
    ProcessPartialRunsTo Program.pureMem s0 onExit (fun _ => True) :=
  CoreGeneric.fullStateWorldAt_partial_adequacy_oom arm64ModelArch g hrun hpc hva hexec hstop_part
    hsig hfd0 hfd1 hfd2 hstd hpos hq

/-- Direct OOM-mode `ElfImage.loadState` partial adequacy at VA slot granularity `g`: discharges
    `ProcessPartialRunsTo Program.pureMem s0 onExit (fun _ => True)` directly from
    `oomAllowed ∗ fullStateWorldAt g s0 ∗ stopAllowed onStop ⊢ ExecAt onExit img.entry`. -/
theorem elf_loadState_partial_adequacy_oom_at (g : VaGranularity) {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State} {onExit : ProcessOutcome → Prop}
    {onStop : State → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs = .ok s0)
    (hexec : (oomAllowed ∗ fullStateWorldAt g s0 ∗ stopAllowed onStop) ⊢ ExecAt onExit img.entry)
    (hstop_part : ∀ u, u.status = .Running → onStop u →
      ProcessPartialRunsTo Program.pureMem u onExit (fun _ => True)) :
    ProcessPartialRunsTo Program.pureMem s0 onExit (fun _ => True) := by
  obtain ⟨hrun, hpc, hfs, _⟩ := loadState_status_and_fs hload
  exact fullStateWorldAt_partial_adequacy_oom g hrun hpc (loadState_userVaMapped htop hload)
    hexec hstop_part (loadState_sigStateInv hrlim hload)
    (by rw [hfs, initFsState_fds]; rfl)
    (by rw [hfs, initFsState_fds]; rfl)
    (by rw [hfs, initFsState_fds]; rfl)
    (by rw [hfs]; rfl)
    (by rw [hfs]; rfl)
    (by rw [hfs]; rfl)

/-- Direct OOM-mode `ElfImage.loadState` partial adequacy at `.gib64` granularity. -/
theorem elf_loadState_partial_adequacy_oom {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    {onExit : ProcessOutcome → Prop} {onStop : State → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs = .ok s0)
    (hexec : (oomAllowed ∗ fullStateWorld s0 ∗ stopAllowed onStop) ⊢ ExecAt onExit img.entry)
    (hstop_part : ∀ u, u.status = .Running → onStop u →
      ProcessPartialRunsTo Program.pureMem u onExit (fun _ => True)) :
    ProcessPartialRunsTo Program.pureMem s0 onExit (fun _ => True) :=
  elf_loadState_partial_adequacy_oom_at .gib64 htop hrlim hload hexec hstop_part

theorem stateBaseWorldAt_adequacy_or_stop (g : VaGranularity) {onExit : ProcessOutcome → Prop}
    {onStop : State → Prop} {oom : State → Prop} {s0 : State} {entryPc : BitVec 64}
    (hrun : s0.status = .Running) (hpc : s0.pc = entryPc) (hva : UserVaMappedMem s0.mem)
    (hexec : (stateBaseWorldAt g s0 ∗ stopAllowed onStop) ⊢ ExecAt onExit entryPc)
    (hsig : SigStateInvState s0 := by decide)
    (hstd : s0.fs.stdioClosed = 0#3 := by
      first
      | rfl
      | (with_reducible assumption)
      | (apply _root_.AtomSep.loadState_stdioClosed_of_eq; (with_reducible assumption); rfl)
      | (apply _root_.AtomSep.fs_stdioClosed_of_initFsState; (with_reducible assumption); rfl))
    (hfd1 : ∃ d, s0.fs.fds 1#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      first
      | exact ⟨stdioOutFd, rfl, rfl, rfl⟩
      | (with_reducible assumption)
      | (apply _root_.AtomSep.loadState_stdioFd1_of_eq; (with_reducible assumption); rfl)
      | (apply _root_.AtomSep.fs_stdioFd1_of_initFsState; (with_reducible assumption); rfl))
    (hfd2 : ∃ d, s0.fs.fds 2#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      first
      | exact ⟨stdioOutFd, rfl, rfl, rfl⟩
      | (with_reducible assumption)
      | (apply _root_.AtomSep.loadState_stdioFd2_of_eq; (with_reducible assumption); rfl)
      | (apply _root_.AtomSep.fs_stdioFd2_of_initFsState; (with_reducible assumption); rfl)) :
    ProcessRunsTo Program.pureMem s0 onExit oom ∨
      (∃ u, Steps Program.pureMem s0 u ∧ u.status = .Running ∧ onStop u) :=
  CoreGeneric.stateBaseWorldAt_adequacy_or_stop arm64ModelArch g hrun hpc hva hexec hsig hstd hfd1 hfd2

theorem stateBaseWorld_adequacy_or_stop {onExit : ProcessOutcome → Prop}
    {onStop : State → Prop} {oom : State → Prop} {s0 : State} {entryPc : BitVec 64}
    (hrun : s0.status = .Running) (hpc : s0.pc = entryPc) (hva : UserVaMappedMem s0.mem)
    (hexec : (stateBaseWorld s0 ∗ stopAllowed onStop) ⊢ ExecAt onExit entryPc)
    (hsig : SigStateInvState s0 := by decide)
    (hstd : s0.fs.stdioClosed = 0#3 := by
      first
      | rfl
      | (with_reducible assumption)
      | (apply _root_.AtomSep.loadState_stdioClosed_of_eq; (with_reducible assumption); rfl)
      | (apply _root_.AtomSep.fs_stdioClosed_of_initFsState; (with_reducible assumption); rfl))
    (hfd1 : ∃ d, s0.fs.fds 1#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      first
      | exact ⟨stdioOutFd, rfl, rfl, rfl⟩
      | (with_reducible assumption)
      | (apply _root_.AtomSep.loadState_stdioFd1_of_eq; (with_reducible assumption); rfl)
      | (apply _root_.AtomSep.fs_stdioFd1_of_initFsState; (with_reducible assumption); rfl))
    (hfd2 : ∃ d, s0.fs.fds 2#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      first
      | exact ⟨stdioOutFd, rfl, rfl, rfl⟩
      | (with_reducible assumption)
      | (apply _root_.AtomSep.loadState_stdioFd2_of_eq; (with_reducible assumption); rfl)
      | (apply _root_.AtomSep.fs_stdioFd2_of_initFsState; (with_reducible assumption); rfl)) :
    ProcessRunsTo Program.pureMem s0 onExit oom ∨
      (∃ u, Steps Program.pureMem s0 u ∧ u.status = .Running ∧ onStop u) :=
  CoreGeneric.stateBaseWorld_adequacy_or_stop arm64ModelArch hrun hpc hva hexec hsig hstd hfd1 hfd2

theorem elf_loadState_adequacy_or_stop_at (g : VaGranularity) {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State} {onExit : ProcessOutcome → Prop}
    {onStop : State → Prop} {oom : State → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs = .ok s0)
    (hexec : (fullStateWorldAt g s0 ∗ stopAllowed onStop) ⊢ ExecAt onExit img.entry) :
    ProcessRunsTo Program.pureMem s0 onExit oom ∨
      (∃ u, Steps Program.pureMem s0 u ∧ u.status = .Running ∧ onStop u) := by
  try (unseal_late)
  first | done | exact (elf_loadState_adequacy_or_stop_raw_at g htop hrlim hload hexec)

theorem elf_loadState_adequacy_or_stop {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    {onExit : ProcessOutcome → Prop} {onStop : State → Prop} {oom : State → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs = .ok s0)
    (hexec : (fullStateWorld s0 ∗ stopAllowed onStop) ⊢ ExecAt onExit img.entry) :
    ProcessRunsTo Program.pureMem s0 onExit oom ∨
      (∃ u, Steps Program.pureMem s0 u ∧ u.status = .Running ∧ onStop u) :=
  elf_loadState_adequacy_or_stop_at .gib64 htop hrlim hload hexec

/-- Interactive-mode whole-state adequacy with a 1-step terminal continuation from `onStop`. -/
theorem fullStateWorldInteractiveAt_adequacy_stop_cont (g : VaGranularity)
    {onStop : State → Prop} {P : State → ProcessOutcome → Prop}
    {s0 : State} {entryPc : BitVec 64}
    (hrun : s0.status = .Running)
    (hpc : s0.pc = entryPc)
    (hva : UserVaMappedMem s0.mem)
    (hfd0 : s0.fs.fds 0#64 = some { path := "", accMode := .rdonly, append := false, cloexec := false, offset := 0, kind := .stdio })
    (hfd1 : s0.fs.fds 1#64 = some stdioOutFdEntry)
    (hfd2 : s0.fs.fds 2#64 = some stdioOutFdEntry)
    (hexec : (fullStateWorldInteractiveAt g s0 ∗ stopAllowed onStop) ⊢
      ExecAt (fun _ => False) entryPc)
    (hstop_step : ∀ u, u.status = .Running → onStop u →
      (∃ s', Step Program.pureMem u s') ∧
      (∀ s', Step Program.pureMem u s' → ∃ out, ProcessTerminatedOutcome s' out ∧ P s' out))
    (hsig : SigStateInvState s0 := by decide)
    (hpos : s0.fs.stdinPos = 0 := by rfl)
    (hstd : s0.fs.stdioClosed = 0#3 := by
      first
      | rfl
      | (with_reducible assumption)
      | (apply _root_.AtomSep.loadState_stdioClosed_of_eq; (with_reducible assumption); rfl)
      | (apply _root_.AtomSep.fs_stdioClosed_of_initFsState; (with_reducible assumption); rfl)) :
    ProcessRunsTo Program.pureMem s0 (fun _ => True) (fun _ => False) ∧
      (∀ sf out, Steps Program.pureMem s0 sf → ProcessTerminatedOutcome sf out → P sf out) :=
  CoreGeneric.fullStateWorldInteractiveAt_adequacy_stop_cont arm64ModelArch g
    hrun hpc hva hfd0 hfd1 hfd2 hexec hstop_step hsig hpos hstd

/-- Interactive-mode whole-ELF adequacy at VA granularity `g` for `img.loadState inputs = .ok s0`
    extended with interactive `stdinQueue := queue`. -/
theorem elf_loadState_setStdinQueue_adequacy_interactive_stop_at (g : VaGranularity)
    {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    {queue : List (List (BitVec 8))}
    {onStop : State → Prop} {P : State → ProcessOutcome → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs = .ok s0)
    (hexec :
      let s0' : State := { s0 with os := s0.os.setFs { s0.os.fs with stdinQueue := queue } }
      (fullStateWorldInteractiveAt g s0' ∗ stopAllowed onStop) ⊢ ExecAt (fun _ => False) img.entry)
    (hstop_step : ∀ u, u.status = .Running → onStop u →
      (∃ s', Step Program.pureMem u s') ∧
      (∀ s', Step Program.pureMem u s' → ∃ out, ProcessTerminatedOutcome s' out ∧ P s' out)) :
    let s0' : State := { s0 with os := s0.os.setFs { s0.os.fs with stdinQueue := queue } }
    ProcessRunsTo Program.pureMem s0' (fun _ => True) (fun _ => False) ∧
      (∀ sf out, Steps Program.pureMem s0' sf → ProcessTerminatedOutcome sf out → P sf out) := by
  try (unseal_late)
  simp only [fullStateWorldInteractiveAt_toU] at hexec
  first | done | exact (elf_loadState_setStdinQueue_adequacy_interactive_stop_raw_at g htop hrlim hload hexec hstop_step)

/-- Interactive-mode whole-ELF adequacy at default `64 GiB` VA granularity. -/
theorem elf_loadState_setStdinQueue_adequacy_interactive_stop
    {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    {queue : List (List (BitVec 8))}
    {onStop : State → Prop} {P : State → ProcessOutcome → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs = .ok s0)
    (hexec :
      let s0' : State := { s0 with os := s0.os.setFs { s0.os.fs with stdinQueue := queue } }
      (fullStateWorldInteractive s0' ∗ stopAllowed onStop) ⊢ ExecAt (fun _ => False) img.entry)
    (hstop_step : ∀ u, u.status = .Running → onStop u →
      (∃ s', Step Program.pureMem u s') ∧
      (∀ s', Step Program.pureMem u s' → ∃ out, ProcessTerminatedOutcome s' out ∧ P s' out)) :
    let s0' : State := { s0 with os := s0.os.setFs { s0.os.fs with stdinQueue := queue } }
    ProcessRunsTo Program.pureMem s0' (fun _ => True) (fun _ => False) ∧
      (∀ sf out, Steps Program.pureMem s0' sf → ProcessTerminatedOutcome sf out → P sf out) :=
  elf_loadState_setStdinQueue_adequacy_interactive_stop_at .gib64 htop hrlim hload hexec hstop_step

private theorem stepReachesTrace_to_stepReaches {prog : Program} {P : State → Prop}
    {s : State} {tr : List Effect}
    (h : StepReachesTrace prog (fun u _ => P u) s tr) :
    StepReaches prog P s := by
  induction h with
  | here hp => exact StepReaches.here hp
  | step hrun hprog _ ih => exact StepReaches.step hrun hprog ih

/-- Interactive-mode whole-ELF demonic diverging-loop adequacy at VA granularity `g` for
    `img.loadState inputs = .ok s0` extended with interactive `stdinQueue := queue`.
    Given an entry derivation into loop header `pc_hdr` with invariant `Inv 0`, and strictly
    progressing loop iterations `pc_hdr → pc_mid r ≠ pc_hdr → pc_hdr` maintaining
    `channelTrace (evsAt r)`, concludes step safety (`ProcessPartialRunsTo`), perpetual execution,
    finite-prefix channel-trace soundness, and **demonic** channel-trace progress
    (`∀ n, StepReaches Program.pureMem (fun u => stdioChannelTrace u.trace = evsAt n) s0'`). -/
theorem elf_loadState_setStdinQueue_adequacy_interactive_diverge_demonic_at (g : VaGranularity)
    {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    {queue : List (List (BitVec 8))}
    {pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {Inv Mid : Nat → SepProp}
    {evsAt : Nat → List StdioChannelEvent}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs = .ok s0)
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (hEntry :
      let s0' : State := { s0 with os := s0.os.setFs { s0.os.fs with stdinQueue := queue } }
      Reaches (fun _ => False) img.entry (fullStateWorldInteractiveAt g s0')
        (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv 0))
    (hMid : ∀ r, Reaches (fun _ => False) pc_hdr (Inv r)
      (fun pc => ⌜pc = pc_mid r⌝ ∗ Mid r))
    (hBack : ∀ r, Reaches (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv (r + 1)))
    (hInvTrace : ∀ r, Inv r ⊢ channelTrace (evsAt r)) :
    let s0' : State := { s0 with os := s0.os.setFs { s0.os.fs with stdinQueue := queue } }
    ProcessPartialRunsTo Program.pureMem s0' (fun _ => True) (fun _ => False) ∧
    (∀ sf, Steps Program.pureMem s0' sf → sf.status = .Running) ∧
    (∀ sf, Steps Program.pureMem s0' sf →
      ∃ n u, Steps Program.pureMem sf u ∧ stdioChannelTrace u.trace = evsAt n) ∧
    (∀ n, StepReaches Program.pureMem (fun u => stdioChannelTrace u.trace = evsAt n) s0') := by
  let s0' : State := { s0 with os := s0.os.setFs { s0.os.fs with stdinQueue := queue } }
  obtain ⟨hrun0, hpc0, hfs0, _htr0⟩ := loadState_status_and_fs hload
  have hva0 : UserVaMapped s0.mem := loadState_userVaMapped htop hload
  have hsig0 : SigStateInv s0 := loadState_sigStateInv hrlim hload
  have hfd0 : s0'.fs.fds 0#64 = some (stdioStdinFd 0) := by
    change s0.fs.fds 0#64 = _; rw [hfs0]; rfl
  have hfd1 : s0'.fs.fds 1#64 = some stdioOutFd := by
    change s0.fs.fds 1#64 = _; rw [hfs0]; rfl
  have hfd2 : s0'.fs.fds 2#64 = some stdioOutFd := by
    change s0.fs.fds 2#64 = _; rw [hfs0]; rfl
  have hpos0 : s0'.fs.stdinPos = 0 := by
    change s0.fs.stdinPos = 0; rw [hfs0]; rfl
  have hclosed0 : s0'.fs.stdioClosed = 0#3 := by
    change s0.fs.stdioClosed = 0#3; rw [hfs0]; rfl
  change Reaches (fun _ => False) img.entry (fullStateWorldInteractiveAt g s0')
    (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv 0) at hEntry
  unseal_late
  simp only [fullStateWorldInteractiveAt_toU, channelTrace_toU] at hEntry hInvTrace
  obtain ⟨hpart, hdiv, hsound, hdem⟩ :=
    fullStateInteractive_diverge_loop_adequacy_demonic_core arm64ModelArch g
      (s0 := s0') (Inv := fun r => (Inv r).toU) (Mid := fun r => (Mid r).toU)
      hrun0 hpc0 hva0 hsig0 hfd0 hfd1 hfd2 hpos0 hclosed0 hne
      hEntry hMid hBack hInvTrace
  exact ⟨hpart, hdiv, hsound, fun n => stepReachesTrace_to_stepReaches (hdem n)⟩

/-- Shifted-index variant of `elf_loadState_setStdinQueue_adequacy_interactive_diverge_demonic_at`
    for loops whose entry enters header `pc_hdr` at iteration index `r0` (`Inv r0`) and iterates
    `r → r + 1` for `r ≥ r0`, achieving demonic `StepReaches` to `evsAt (r0 + n)` for every `n`. -/
theorem elf_loadState_setStdinQueue_adequacy_interactive_diverge_demonic_at_shifted (g : VaGranularity)
    {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    {queue : List (List (BitVec 8))}
    {r0 : Nat} {pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {Inv Mid : Nat → SepProp}
    {evsAt : Nat → List StdioChannelEvent}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs = .ok s0)
    (hne : ∀ r, r0 ≤ r → pc_mid r ≠ pc_hdr)
    (hEntry :
      let s0' : State := { s0 with os := s0.os.setFs { s0.os.fs with stdinQueue := queue } }
      Reaches (fun _ => False) img.entry (fullStateWorldInteractiveAt g s0')
        (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv r0))
    (hMid : ∀ r, r0 ≤ r → Reaches (fun _ => False) pc_hdr (Inv r)
      (fun pc => ⌜pc = pc_mid r⌝ ∗ Mid r))
    (hBack : ∀ r, r0 ≤ r → Reaches (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv (r + 1)))
    (hInvTrace : ∀ r, r0 ≤ r → Inv r ⊢ channelTrace (evsAt r)) :
    let s0' : State := { s0 with os := s0.os.setFs { s0.os.fs with stdinQueue := queue } }
    ProcessPartialRunsTo Program.pureMem s0' (fun _ => True) (fun _ => False) ∧
    (∀ sf, Steps Program.pureMem s0' sf → sf.status = .Running) ∧
    (∀ sf, Steps Program.pureMem s0' sf →
      ∃ n u, Steps Program.pureMem sf u ∧ stdioChannelTrace u.trace = evsAt (r0 + n)) ∧
    (∀ n, StepReaches Program.pureMem (fun u => stdioChannelTrace u.trace = evsAt (r0 + n)) s0') :=
  elf_loadState_setStdinQueue_adequacy_interactive_diverge_demonic_at g
    (pc_mid := fun r => pc_mid (r0 + r))
    (Inv := fun r => Inv (r0 + r))
    (Mid := fun r => Mid (r0 + r))
    (evsAt := fun r => evsAt (r0 + r))
    htop hrlim hload
    (fun r => hne (r0 + r) (Nat.le_add_right r0 r))
    hEntry
    (fun r => hMid (r0 + r) (Nat.le_add_right r0 r))
    (fun r => by simpa [Nat.add_assoc] using hBack (r0 + r) (Nat.le_add_right r0 r))
    (fun r => hInvTrace (r0 + r) (Nat.le_add_right r0 r))

/-- Interactive-mode whole-ELF diverging-loop adequacy at VA granularity `g` for
    `img.loadState inputs = .ok s0` extended with interactive `stdinQueue := queue`.
    Given an entry derivation into loop header `pc_hdr` with invariant `Inv 0`, and strictly
    progressing loop iterations `pc_hdr → pc_mid r ≠ pc_hdr → pc_hdr` maintaining
    `channelTrace (evsAt r)`, concludes step safety (`ProcessPartialRunsTo`), perpetual execution,
    finite-prefix channel-trace soundness, and channel-trace progress. -/
theorem elf_loadState_setStdinQueue_adequacy_interactive_diverge_at (g : VaGranularity)
    {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    {queue : List (List (BitVec 8))}
    {pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {Inv Mid : Nat → SepProp}
    {evsAt : Nat → List StdioChannelEvent}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs = .ok s0)
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (hEntry :
      let s0' : State := { s0 with os := s0.os.setFs { s0.os.fs with stdinQueue := queue } }
      Reaches (fun _ => False) img.entry (fullStateWorldInteractiveAt g s0')
        (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv 0))
    (hMid : ∀ r, Reaches (fun _ => False) pc_hdr (Inv r)
      (fun pc => ⌜pc = pc_mid r⌝ ∗ Mid r))
    (hBack : ∀ r, Reaches (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv (r + 1)))
    (hInvTrace : ∀ r, Inv r ⊢ channelTrace (evsAt r)) :
    let s0' : State := { s0 with os := s0.os.setFs { s0.os.fs with stdinQueue := queue } }
    ProcessPartialRunsTo Program.pureMem s0' (fun _ => True) (fun _ => False) ∧
    (∀ sf, Steps Program.pureMem s0' sf → sf.status = .Running) ∧
    (∀ sf, Steps Program.pureMem s0' sf →
      ∃ n u, Steps Program.pureMem sf u ∧ stdioChannelTrace u.trace = evsAt n) ∧
    (∀ n, ∃ u, Steps Program.pureMem s0' u ∧ stdioChannelTrace u.trace = evsAt n) := by
  let s0' : State := { s0 with os := s0.os.setFs { s0.os.fs with stdinQueue := queue } }
  obtain ⟨hrun0, hpc0, hfs0, _htr0⟩ := loadState_status_and_fs hload
  have hva0 : UserVaMapped s0.mem := loadState_userVaMapped htop hload
  have hsig0 : SigStateInv s0 := loadState_sigStateInv hrlim hload
  have hfd0 : s0'.fs.fds 0#64 = some (stdioStdinFd 0) := by
    change s0.fs.fds 0#64 = _; rw [hfs0]; rfl
  have hfd1 : s0'.fs.fds 1#64 = some stdioOutFd := by
    change s0.fs.fds 1#64 = _; rw [hfs0]; rfl
  have hfd2 : s0'.fs.fds 2#64 = some stdioOutFd := by
    change s0.fs.fds 2#64 = _; rw [hfs0]; rfl
  have hpos0 : s0'.fs.stdinPos = 0 := by
    change s0.fs.stdinPos = 0; rw [hfs0]; rfl
  have hclosed0 : s0'.fs.stdioClosed = 0#3 := by
    change s0.fs.stdioClosed = 0#3; rw [hfs0]; rfl
  change Reaches (fun _ => False) img.entry (fullStateWorldInteractiveAt g s0')
    (fun pc => ⌜pc = pc_hdr⌝ ∗ Inv 0) at hEntry
  unseal_late
  simp only [fullStateWorldInteractiveAt_toU, channelTrace_toU] at hEntry hInvTrace
  exact fullStateInteractive_diverge_loop_adequacy_core arm64ModelArch g
    (Inv := fun r => (Inv r).toU) (Mid := fun r => (Mid r).toU)
    hrun0 hpc0 hva0 hsig0 hfd0 hfd1 hfd2 hpos0 hclosed0 hne
    hEntry hMid hBack hInvTrace

theorem pureMem_not_processRunsTo_of_steps_diverges {s0 u : State}
    {onExit : ProcessOutcome → Prop} {oom : State → Prop}
    (hsteps : Steps Program.pureMem s0 u)
    (hdiv : ∀ sf, Steps Program.pureMem u sf → sf.status = .Running) :
    ¬ ProcessRunsTo Program.pureMem s0 onExit oom :=
  not_processRunsTo_of_steps_diverges hsteps hdiv

theorem stateBaseWorldAt_partial_adequacy (g : VaGranularity) {onExit : ProcessOutcome → Prop}
    {onStop : State → Prop} {oom : State → Prop} {s0 : State} {entryPc : BitVec 64}
    (hrun : s0.status = .Running) (hpc : s0.pc = entryPc) (hva : UserVaMappedMem s0.mem)
    (hexec : (stateBaseWorldAt g s0 ∗ stopAllowed onStop) ⊢ ExecAt onExit entryPc)
    (hstop_part : ∀ u, u.status = .Running → onStop u → ProcessPartialRunsTo Program.pureMem u onExit oom)
    (hsig : SigStateInvState s0 := by decide)
    (hstd : s0.fs.stdioClosed = 0#3 := by
      first
      | rfl
      | (with_reducible assumption)
      | (apply _root_.AtomSep.loadState_stdioClosed_of_eq; (with_reducible assumption); rfl)
      | (apply _root_.AtomSep.fs_stdioClosed_of_initFsState; (with_reducible assumption); rfl))
    (hfd1 : ∃ d, s0.fs.fds 1#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      first
      | exact ⟨stdioOutFd, rfl, rfl, rfl⟩
      | (with_reducible assumption)
      | (apply _root_.AtomSep.loadState_stdioFd1_of_eq; (with_reducible assumption); rfl)
      | (apply _root_.AtomSep.fs_stdioFd1_of_initFsState; (with_reducible assumption); rfl))
    (hfd2 : ∃ d, s0.fs.fds 2#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      first
      | exact ⟨stdioOutFd, rfl, rfl, rfl⟩
      | (with_reducible assumption)
      | (apply _root_.AtomSep.loadState_stdioFd2_of_eq; (with_reducible assumption); rfl)
      | (apply _root_.AtomSep.fs_stdioFd2_of_initFsState; (with_reducible assumption); rfl)) :
    ProcessPartialRunsTo Program.pureMem s0 onExit oom :=
  CoreGeneric.stateBaseWorldAt_partial_adequacy arm64ModelArch g hrun hpc hva hexec hstop_part hsig hstd hfd1 hfd2

theorem stateBaseWorld_partial_adequacy {onExit : ProcessOutcome → Prop}
    {onStop : State → Prop} {oom : State → Prop} {s0 : State} {entryPc : BitVec 64}
    (hrun : s0.status = .Running) (hpc : s0.pc = entryPc) (hva : UserVaMappedMem s0.mem)
    (hexec : (stateBaseWorld s0 ∗ stopAllowed onStop) ⊢ ExecAt onExit entryPc)
    (hstop_part : ∀ u, u.status = .Running → onStop u → ProcessPartialRunsTo Program.pureMem u onExit oom)
    (hsig : SigStateInvState s0 := by decide)
    (hstd : s0.fs.stdioClosed = 0#3 := by
      first
      | rfl
      | (with_reducible assumption)
      | (apply _root_.AtomSep.loadState_stdioClosed_of_eq; (with_reducible assumption); rfl)
      | (apply _root_.AtomSep.fs_stdioClosed_of_initFsState; (with_reducible assumption); rfl))
    (hfd1 : ∃ d, s0.fs.fds 1#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      first
      | exact ⟨stdioOutFd, rfl, rfl, rfl⟩
      | (with_reducible assumption)
      | (apply _root_.AtomSep.loadState_stdioFd1_of_eq; (with_reducible assumption); rfl)
      | (apply _root_.AtomSep.fs_stdioFd1_of_initFsState; (with_reducible assumption); rfl))
    (hfd2 : ∃ d, s0.fs.fds 2#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      first
      | exact ⟨stdioOutFd, rfl, rfl, rfl⟩
      | (with_reducible assumption)
      | (apply _root_.AtomSep.loadState_stdioFd2_of_eq; (with_reducible assumption); rfl)
      | (apply _root_.AtomSep.fs_stdioFd2_of_initFsState; (with_reducible assumption); rfl)) :
    ProcessPartialRunsTo Program.pureMem s0 onExit oom :=
  CoreGeneric.stateBaseWorld_partial_adequacy arm64ModelArch hrun hpc hva hexec hstop_part hsig hstd hfd1 hfd2

theorem elf_loadState_partial_adequacy_at (g : VaGranularity) {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State} {onExit : ProcessOutcome → Prop}
    {onStop : State → Prop} {oom : State → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs = .ok s0)
    (hexec : (fullStateWorldAt g s0 ∗ stopAllowed onStop) ⊢ ExecAt onExit img.entry)
    (hstop_part : ∀ u, u.status = .Running → onStop u → ProcessPartialRunsTo Program.pureMem u onExit oom) :
    ProcessPartialRunsTo Program.pureMem s0 onExit oom := by
  try (unseal_late)
  first | done | exact (elf_loadState_partial_adequacy_raw_at g htop hrlim hload hexec hstop_part)

/-- Canonical partial-correctness stop predicate for `Program.pureMem`. -/
@[expose] def partialStop (onExit : ProcessOutcome → Prop) : State → Prop :=
  fun u => ProcessPartialRunsTo Program.pureMem u onExit (fun _ => False)

theorem partialStop_of_diverging {onExit : ProcessOutcome → Prop} {u : State}
    (hdiv : ∀ sf, Steps Program.pureMem u sf → sf.status = .Running) :
    partialStop onExit u :=
  CoreGeneric.partialStop_of_diverging arm64ModelArch hdiv

theorem partialStop_to_processPartialRunsTo {onExit : ProcessOutcome → Prop}
    {oom : State → Prop} {u : State} (h : partialStop onExit u) :
    ProcessPartialRunsTo Program.pureMem u onExit oom :=
  CoreGeneric.partialStop_to_processPartialRunsTo (M := arm64Machine) h

theorem Reaches.partial_loop_here_partialStop
    {onExit : ProcessOutcome → Prop} {pc_hdr pc_mid : BitVec 64}
    {Inv Mid : SepProp} {post : BitVec 64 → SepProp} (hne : pc_mid ≠ pc_hdr)
    (hMid : Reaches onExit pc_hdr Inv (fun pc => (⌜pc = pc_mid⌝ ∗ Mid) ∨ₛ post pc))
    (hBack : Reaches onExit pc_mid Mid (fun pc => (⌜pc = pc_hdr⌝ ∗ Inv) ∨ₛ post pc)) :
    Reaches onExit pc_hdr (stopAllowed (partialStop onExit) ∗ Inv) post :=
  CoreGeneric.Reaches.partial_loop_here_partialStop (A := arm64ModelArch) hne hMid hBack

theorem Reaches.partial_loop_multi
    {onExit : ProcessOutcome → Prop} {pc_hdr : BitVec 64}
    {Inv : SepProp} {Mid post : BitVec 64 → SepProp}
    (hMid : Reaches onExit pc_hdr (stopAllowed (partialStop onExit) ∗ Inv)
      (fun pc => (⌜pc ≠ pc_hdr⌝ ∗ Mid pc) ∨ₛ post pc))
    (hBack : ∀ pc_mid, pc_mid ≠ pc_hdr →
      Reaches onExit pc_mid (stopAllowed (partialStop onExit) ∗ Mid pc_mid)
        (fun pc => (⌜pc = pc_hdr⌝ ∗ Inv) ∨ₛ post pc)) :
    Reaches onExit pc_hdr (stopAllowed (partialStop onExit) ∗ Inv) post :=
  CoreGeneric.Reaches.partial_loop_multi (A := arm64ModelArch) hMid hBack

theorem Reaches.partial_loop
    {onExit : ProcessOutcome → Prop} {pc_hdr pc_mid : BitVec 64}
    {Inv Mid : SepProp} {post : BitVec 64 → SepProp} (hne : pc_mid ≠ pc_hdr)
    (hMid : Reaches onExit pc_hdr (stopAllowed (partialStop onExit) ∗ Inv)
      (fun pc => (⌜pc = pc_mid⌝ ∗ Mid) ∨ₛ post pc))
    (hBack : Reaches onExit pc_mid (stopAllowed (partialStop onExit) ∗ Mid)
      (fun pc => (⌜pc = pc_hdr⌝ ∗ Inv) ∨ₛ post pc)) :
    Reaches onExit pc_hdr (stopAllowed (partialStop onExit) ∗ Inv) post :=
  CoreGeneric.Reaches.partial_loop (A := arm64ModelArch) hne hMid hBack

theorem elf_loadState_partial_adequacy {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    {onExit : ProcessOutcome → Prop} {onStop : State → Prop} {oom : State → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs = .ok s0)
    (hexec : (fullStateWorld s0 ∗ stopAllowed onStop) ⊢ ExecAt onExit img.entry)
    (hstop_part : ∀ u, u.status = .Running → onStop u → ProcessPartialRunsTo Program.pureMem u onExit oom) :
    ProcessPartialRunsTo Program.pureMem s0 onExit oom :=
  elf_loadState_partial_adequacy_at .gib64 htop hrlim hload hexec hstop_part

theorem elf_loadState_props {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    (hload : img.loadState inputs = .ok s0) :
    s0.status = .Running ∧ s0.pc = img.entry ∧ s0.fs = initFsState inputs ∧ s0.trace = [] :=
  loadState_status_and_fs hload

theorem mem_write16_eq_writeBytes (m : Memory) (addr : BitVec 64) (v : BitVec 16) :
    m.write16 addr v = m.writeBytes addr (leBytes16 v) := write16_eq_writeBytes m addr v
theorem mem_write32_eq_writeBytes (m : Memory) (addr : BitVec 64) (v : BitVec 32) :
    m.write32 addr v = m.writeBytes addr (leBytes32 v) := write32_eq_writeBytes m addr v
theorem mem_write64_eq_writeBytes (m : Memory) (addr : BitVec 64) (v : BitVec 64) :
    m.write64 addr v = m.writeBytes addr (leBytes64 v) := write64_eq_writeBytes m addr v
theorem mem_write128_eq_writeBytes (m : Memory) (addr : BitVec 64) (v : BitVec 128) :
    m.write128 addr v = m.writeBytes addr (leBytes128 v) := write128_eq_writeBytes m addr v
theorem mem_writeBytes_append (m : Memory) (addr : BitVec 64) (bs1 bs2 : List (BitVec 8)) :
    (m.writeBytes addr bs1).writeBytes (addr + BitVec.ofNat 64 bs1.length) bs2 =
      m.writeBytes addr (bs1 ++ bs2) := writeBytes_append m addr bs1 bs2

/-! ## Exclusive `SYS_brk` Window, `MADV_FREE` Ownership, & `MAP_FIXED` / `madvise` Base Rules -/

/-- Exclusive witness that virtual-address window `[lo, hi)` (`hi ≤ USER_VA_LIMIT`) is unmapped
    and reserved for deterministic `SYS_brk` growth (mutually exclusive with `vaSlots` / `vmaToken`). -/
def brkUnmapped (lo : Nat) (hi : Nat) : SepProp := ⟨CoreGeneric.brkUnmapped lo hi⟩

@[simp] private theorem brkUnmapped_toU (lo : Nat) (hi : Nat) :
    (brkUnmapped lo hi).toU = ownFrag (fragBrkUnmapped lo hi) := CoreGeneric.brkUnmapped_toU lo hi

/-- Convenience alias for `brkUnmapped lo.toNat hi` starting at a 64-bit address `lo`. -/
abbrev brkUnmappedTo (lo : BitVec 64) (hi : Nat) : SepProp := brkUnmapped lo.toNat hi

theorem brkUnmapped_shrink {lo hi lo' hi' : Nat}
    (hlo : lo ≤ lo') (hmid : lo' ≤ hi') (hhi : hi' ≤ hi) :
    brkUnmapped lo hi ⊢ |==> brkUnmapped lo' hi' := CoreGeneric.brkUnmapped_shrink hlo hmid hhi
theorem brkUnmapped_bounds (lo hi : Nat) : brkUnmapped lo hi ⊢ ⌜lo ≤ hi ∧ hi ≤ USER_VA_LIMIT⌝ :=
  CoreGeneric.brkUnmapped_bounds lo hi
@[simp] theorem ptsToLazyFree_zero (addr : BitVec 64) : ptsToLazyFree addr 0 = emp :=
  SepProp.ext (CoreGeneric.ptsToLazyFree_zero addr)
theorem ptsToLazyFree_add {addr : BitVec 64} {m n : Nat} (h : m + n ≤ 2 ^ 64) :
    ptsToLazyFree addr (m + n) = (ptsToLazyFree addr m ∗ ptsToLazyFree (addr + BitVec.ofNat 64 m) n) :=
  SepProp.ext (CoreGeneric.ptsToLazyFree_add h)
theorem ptsToLazyFree_length_le (addr : BitVec 64) (len : Nat) : ptsToLazyFree addr len ⊢ ⌜len ≤ 2 ^ 64⌝ :=
  CoreGeneric.ptsToLazyFree_length_le addr len
theorem ptsToUninit_lazyFree (addr : BitVec 64) (len : Nat) : ptsToUninit addr len ⊢ |==> ptsToLazyFree addr len :=
  CoreGeneric.ptsToUninit_lazyFree addr len
theorem ptsTo_lazyFree_of_full (addr : BitVec 64) (bs : List (BitVec 8)) :
    ptsTo addr .full bs ⊢ |==> ptsToLazyFree addr bs.length := CoreGeneric.ptsTo_lazyFree_of_full addr bs

/-- Initial separation-logic world for `s : State` (excluding `fds 0/1/2`) seeded with `brkUnmapped lo hi`. -/
noncomputable def stateBaseWorldBrk (lo : Nat) (hi : Nat) (s : State) : SepProp :=
  ⟨CoreGeneric.stateBaseWorldBrk lo hi s⟩
/-- Full initial separation-logic world for `s : State` seeded with `brkUnmapped lo hi`. -/
noncomputable def fullStateWorldBrk (lo : Nat) (hi : Nat) (s : State) : SepProp :=
  ⟨CoreGeneric.fullStateWorldBrk lo hi s⟩

@[simp] private theorem stateBaseWorldBrk_toU (lo : Nat) (hi : Nat) (s : State) :
    (stateBaseWorldBrk lo hi s).toU = ownFrag (stateBaseFragBrk lo hi s) := CoreGeneric.stateBaseWorldBrk_toU lo hi s
@[simp] private theorem fullStateWorldBrk_toU (lo : Nat) (hi : Nat) (s : State) :
    (fullStateWorldBrk lo hi s).toU = ownFrag (fullStateFragBrk lo hi s) := CoreGeneric.fullStateWorldBrk_toU lo hi s

local macro "unseal_brk" : tactic =>
  `(tactic| simp +zetaDelta only [Entails_unseal, emp_toU, pure_toU, sepConj_toU, sepImp_toU, sepAnd_toU, sepOr_toU, sepExists_toU, sepForall_toU, pers_toU, bupd_toU, SepProp.toU_ofU, Dfrac.toIris_full, Dfrac.toIris_discarded, ownGhostSep_toU, ghostExclNat_toU, ghostExclBytes_toU, ghostAgreeBytes_toU, ghostDfracNat_toU, ghostDfracBytes_toU, ghostNatMapAuth_toU, ghostNatMapFrag_toU, ownFragSep_toU, regsOwn_toU, tpidrOwn_toU, ptsTo_toU, ptsToUninit_toU, codeAt_toU, protNoneRange_toU, anonRange_toU, vaSlotsAt_toU, vaSlots_toU, vmaTokenAt_toU, vmaToken_toU, sigActionsOwn_toU, sigAltStackOwn_toU, sigMaskOwn_toU, sigPendingOwn_toU, exclFuel_toU, brkOwn_toU, physMem_toU, fdOwn_toU, fdCredit_toU, stdinStream_toU, stdoutStream_toU, stderrStream_toU, fsEntries_toU, memPool_toU, stateBaseWorldAt_toU, stateBaseWorld_toU, fullStateWorldAt_toU, fullStateWorld_toU, stopAllowed_toU, ExecAt_toU, AtomSep.Reaches_unseal, ptsToLazyFree_toU, brkUnmapped_toU, brkUnmappedTo, stateBaseWorldBrk_toU, fullStateWorldBrk_toU] at *)

instance sepNoStop_ptsToLazyFree (addr : BitVec 64) (len : Nat) : SepNoStop (ptsToLazyFree addr len) :=
  SepNoStop.ofCore (CoreGeneric.sepNoStop_ptsToLazyFree addr len)
instance sepNoStop_brkUnmapped (lo hi : Nat) : SepNoStop (brkUnmapped lo hi) :=
  SepNoStop.ofCore (CoreGeneric.sepNoStop_brkUnmapped lo hi)
instance sepNoStop_stateBaseWorldBrk (lo hi : Nat) (s : State) : SepNoStop (stateBaseWorldBrk lo hi s) :=
  SepNoStop.ofCore (CoreGeneric.sepNoStop_stateBaseWorldBrk lo hi s)
instance sepNoStop_fullStateWorldBrk (lo hi : Nat) (s : State) : SepNoStop (fullStateWorldBrk lo hi s) :=
  SepNoStop.ofCore (CoreGeneric.sepNoStop_fullStateWorldBrk lo hi s)

theorem stateBaseWorldBrk_eq (lo hi : Nat) (s : State) :
    stateBaseWorldBrk lo hi s =
      (regsOwn (MachineRegs.ofState s) ∗
       tpidrOwn .full s.tpidrEl0 ∗
       brkOwn s.brkStart s.brk ∗
       physMem s.physMemAvail ∗
       fdCredit (countFreeDynamicFds s.fs) ∗
       brkUnmapped lo hi ∗
       sigActionsOwn s.sigActions ∗
       sigAltStackOwn s.sigAltStack ∗
       sigMaskOwn s.sigMask ∗
       sigPendingOwn s.sigPending ∗
       stdoutStream (ProcessOutcome.traceStreamBytes .stdout s.trace) ∗
       stderrStream (ProcessOutcome.traceStreamBytes .stderr s.trace) ∗
       fsEntries .full s.fs.entries ∗
       memPool s.mem (fun _ => true)) :=
  SepProp.ext (CoreGeneric.stateBaseWorldBrk_eq lo hi s)

theorem fullStateWorldBrk_eq (lo hi : Nat) (s : State) :
    fullStateWorldBrk lo hi s =
      (stdinStream s.fs.stdin ∗
       fdOwn 1#64 .full stdioOutFdEntry ∗
       fdOwn 2#64 .full stdioOutFdEntry ∗
       stateBaseWorldBrk lo hi s) :=
  SepProp.ext (CoreGeneric.fullStateWorldBrk_eq lo hi s)

theorem stateBaseWorldBrk_adequacy {lo hi : Nat} {onExit : ProcessOutcome → Prop}
    {oom : State → Prop} {s0 : State} {entryPc : BitVec 64}
    (hrun : s0.status = .Running) (hpc : s0.pc = entryPc) (hva : UserVaMappedMem s0.mem)
    (hlo : lo ≤ hi) (hhi : hi ≤ USER_VA_LIMIT)
    (hun : ∀ a : BitVec 64, lo ≤ a.toNat → a.toNat < hi → s0.mem.perm a = none)
    (hexec : stateBaseWorldBrk lo hi s0 ⊢ ExecAt onExit entryPc)
    (hsig : SigStateInvState s0 := by decide)
    (hstd : s0.fs.stdioClosed = 0#3 := by
      first
      | rfl
      | (with_reducible assumption)
      | (apply _root_.AtomSep.loadState_stdioClosed_of_eq; (with_reducible assumption); rfl)
      | (apply _root_.AtomSep.fs_stdioClosed_of_initFsState; (with_reducible assumption); rfl))
    (hfd1 : ∃ d, s0.fs.fds 1#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      first
      | exact ⟨stdioOutFd, rfl, rfl, rfl⟩
      | (with_reducible assumption)
      | (apply _root_.AtomSep.loadState_stdioFd1_of_eq; (with_reducible assumption); rfl)
      | (apply _root_.AtomSep.fs_stdioFd1_of_initFsState; (with_reducible assumption); rfl))
    (hfd2 : ∃ d, s0.fs.fds 2#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      first
      | exact ⟨stdioOutFd, rfl, rfl, rfl⟩
      | (with_reducible assumption)
      | (apply _root_.AtomSep.loadState_stdioFd2_of_eq; (with_reducible assumption); rfl)
      | (apply _root_.AtomSep.fs_stdioFd2_of_initFsState; (with_reducible assumption); rfl)) :
    ProcessRunsTo Program.pureMem s0 onExit oom :=
  CoreGeneric.stateBaseWorldBrk_adequacy arm64ModelArch hrun hpc hva hlo hhi hun hexec hsig hstd hfd1 hfd2

theorem elf_loadState_adequacy_brk {lo hi : Nat} {img : ElfImage} {inputs : ProcessInputs}
    {s0 : State} {onExit : ProcessOutcome → Prop} {oom : State → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs = .ok s0)
    (hlo : lo ≤ hi) (hhi : hi ≤ USER_VA_LIMIT)
    (hun : ∀ a : BitVec 64, lo ≤ a.toNat → a.toNat < hi → s0.mem.perm a = none)
    (hexec : fullStateWorldBrk lo hi s0 ⊢ ExecAt onExit img.entry) :
    ProcessRunsTo Program.pureMem s0 onExit oom := by
  try (unseal_brk)
  first | done | exact (elf_loadState_adequacy_raw_brk htop hrlim hload hlo hhi hun hexec)

namespace Reaches

/-- Memory store instruction step onto `MADV_FREE` writable bytes `ptsToLazyFree ea newBs.length`,
    dirtying the PTE (`lazyFree := false`) and initializing them to `ptsTo ea .full newBs`. -/
theorem step_mem_write_lazyFree {onExit : ProcessOutcome → Prop} {pc nextPc ea : BitVec 64}
    {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {newBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      s.mem.canWrite ea newBs.length = true →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      s'.mem = s.mem.writeBytes ea newBs ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    Reaches onExit pc
      (codeAt pc (leBytes32 word) ∗ regsOwn rb ∗ ptsToLazyFree ea newBs.length)
      (fun pc' => ⌜pc' = nextPc⌝ ∗ regsOwn rb' ∗ ptsTo ea .full newBs) := by
  simp only [AtomSep.Reaches_unseal, ptsTo_unseal] at *
  rw [Dfrac.toIris_full, sepConj_assoc]
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ cont_spec_at)) ?_
  try (unseal_brk)
  exact (AtomSep.execAtRaw_of_bupd_nextPc halign hdec (AtomSep.step_mem_write_lazyFree_bupd heval) h_not_svc)

/-- Deterministic same-page `SYS_brk` (`214`) adjustment (`rb.x0 ≠ 0#64`, `rb.x0 ≥ brkStart`,
    `pageAlignUp rb.x0.toNat = pageAlignUp curBrk.toNat`): updates `brkOwn` to `rb.x0` and returns
    `x0 = rb.x0` with `0` physical-memory or VA-slot cost. -/
theorem step_sys_brk_same_det {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {brkStart curBrk : BitVec 64}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_BRK)
    (hne0 : rb.x0 ≠ 0#64)
    (hge_start : rb.x0.ult brkStart = false)
    (hsame_pg : Arm64.pageAlignUp rb.x0.toNat = Arm64.pageAlignUp curBrk.toNat) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ brkOwn brkStart curBrk))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := rb.x0 } ∗ brkOwn brkStart rb.x0)) :=
  of_rawStepAt4Oom (step_sys_brk_same_det_raw halign hnr hne0 hge_start hsame_pg)

/-- Exclusive deterministic zero-filled `SYS_brk` (`214`) growth: when `lo ≤ oldPage`,
    `oldPage < newPage`, and `newPage + BRK_GUARD_GAP ≤ hi` inside `brkUnmapped lo hi`,
    `SYS_brk(rb.x0)` deterministically updates `brkOwn` to `rb.x0`, advances `brkUnmapped` to
    `[newPage, hi)`, consumes `physMem growBytes` (`0` `vaSlots`), returns `x0 = rb.x0`, and yields
    exclusive zero-initialized RW memory `ptsTo (BitVec.ofNat 64 oldPage) .full (List.replicate growBytes 0#8)`
    paired with `anonRange`. -/
theorem step_sys_brk_grow_zero_det {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {brkStart curBrk : BitVec 64} {lo hi : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_BRK)
    (hne0 : rb.x0 ≠ 0#64)
    (hge_start : rb.x0.ult brkStart = false)
    (hlo : lo ≤ Arm64.pageAlignUp curBrk.toNat)
    (hgrow : Arm64.pageAlignUp curBrk.toNat < Arm64.pageAlignUp rb.x0.toNat)
    (hhi : Arm64.pageAlignUp rb.x0.toNat + BRK_GUARD_GAP ≤ hi) :
    let oldPage := Arm64.pageAlignUp curBrk.toNat
    let newPage := Arm64.pageAlignUp rb.x0.toNat
    let growBytes := newPage - oldPage
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ brkOwn brkStart curBrk ∗ brkUnmapped lo hi ∗ physMem growBytes))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := rb.x0 } ∗
         brkOwn brkStart rb.x0 ∗
         brkUnmapped newPage hi ∗
         ptsTo (BitVec.ofNat 64 oldPage) .full (List.replicate growBytes 0#8) ∗
         anonRange (BitVec.ofNat 64 oldPage) growBytes)) :=
  of_rawStepAt4Oom (step_sys_brk_grow_zero_det_raw halign hnr hne0 hge_start hlo hgrow hhi)

/-- `MAP_FIXED` anonymous `SYS_mmap` (`222`) with `PROT_READ | PROT_WRITE` overwriting
    `MunmapRegion P`: consumes `0` `vaSlots` and net `physMem (size - refund)`, producing
    zero-initialized `ptsTo rb.x0 .full (List.replicate size 0#8) ∗ anonRange rb.x0 size`. -/
theorem step_sys_mmap_fixed_rw_zero {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {P : SepProp} {refund : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MMAP)
    (hprot : rb.x2 = MMAP_PROT_RW)
    (hflags : rb.x3 = MMAP_FLAGS_PRIVATE_ANON_FIXED)
    (hoff0 : rb.x5 = 0#64)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hmin : MMAP_MIN_ADDR ≤ rb.x0.toNat)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hreg : MunmapRegion P rb.x0 (Arm64.pageAlignUp rb.x1.toNat) refund) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ P ∗ physMem (size - refund)))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := rb.x0 } ∗
         ptsTo rb.x0 .full (List.replicate size 0#8) ∗
         anonRange rb.x0 size)) := by
  obtain ⟨f, hraw, rfl⟩ := munmapRegion_to_raw hreg
  exact of_rawStepAt4Oom
    (step_sys_mmap_fixed_rw_zero_raw halign hnr hprot hflags hoff0 hpg hmin hlen_pos hlim hraw)

/-- `SYS_madvise` (`233`) with any `advice` whose sign-extended 32-bit `W2` value fails Linux `7.3`'s
    upfront `madvise_behavior_valid` check (`isMadviseBehaviorValid ((rb.x2.truncate 32).signExtend 64) = false`):
    returns `-EINVAL` immediately before alignment, length, or VMA checks, preserving memory and `physMem`. -/
theorem step_sys_madvise_invalid_advice {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MADVISE)
    (hinv : isMadviseBehaviorValid ((rb.x2.truncate 32).signExtend 64) = false) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn { rb with x0 := -EINVAL }) :=
  of_rawStepAt4 (step_sys_madvise_invalid_advice_raw halign hnr hinv)

/-- `SYS_madvise` (`233`) with `len = 0` (`rb.x1 = 0#64`) and any modeled `advice`: returns `0`
    without modifying memory or `physMem`. -/
theorem step_sys_madvise_zero {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MADVISE)
    (hadv : rb.x2 = MADV_DONTNEED ∨ rb.x2 = MADV_FREE ∨ rb.x2 = MADV_WIPEONFORK ∨
      isMadviseNoopHint rb.x2 = true)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen0 : rb.x1 = 0#64)
    (hlim : rb.x0.toNat ≤ USER_VA_LIMIT) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ regsOwn { rb with x0 := 0#64 }) :=
  of_rawStepAt4 (step_sys_madvise_zero_raw halign hnr hadv hpg hlen0 hlim)

/-- `SYS_madvise` (`233`) with any behavioral, transparent-hugepage (`MADV_HUGEPAGE = 14`,
    `MADV_NOHUGEPAGE = 15`), coredump, or `MADV_KEEPONFORK = 19` hint
    (`isMadviseNoopHint rb.x2 = true`) on `MunmapRegion P`: returns `0` preserving `P` and `physMem`. -/
theorem step_sys_madvise_noop {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {P : SepProp} {refund : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MADVISE)
    (hadv : isMadviseNoopHint rb.x2 = true)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hreg : MunmapRegion P rb.x0 (Arm64.pageAlignUp rb.x1.toNat) refund) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ P))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ (regsOwn { rb with x0 := 0#64 } ∗ P)) := by
  obtain ⟨f, hraw, rfl⟩ := munmapRegion_to_raw hreg
  haveI := rawMunmapRegion_oomNeutral hraw
  exact of_rawStepAt4 (step_sys_madvise_noop_raw halign hnr hadv hpg hlen_pos hlim hraw)

/-- `SYS_madvise` (`233`) with `MADV_WIPEONFORK` (`18`) on an owned anonymous mapped region
    `MunmapRegion P rb.x0 size refund ∗ anonRange rb.x0 size`: returns `0` preserving `P`,
    `anonRange`, and `physMem`. -/
theorem step_sys_madvise_wipeonfork {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {P : SepProp} {refund : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MADVISE)
    (hadv : rb.x2 = MADV_WIPEONFORK)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hreg : MunmapRegion P rb.x0 (Arm64.pageAlignUp rb.x1.toNat) refund) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ P ∗ anonRange rb.x0 size))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗ P ∗ anonRange rb.x0 size)) := by
  obtain ⟨f, hraw, rfl⟩ := munmapRegion_to_raw hreg
  haveI := rawMunmapRegion_oomNeutral hraw
  exact of_rawStepAt4 (step_sys_madvise_wipeonfork_raw halign hnr hadv hpg hlen_pos hlim hraw)

/-- `SYS_madvise` (`233`) with `MADV_DONTNEED` (`4`) on an owned RW anonymous region
    `MunmapRegion P rb.x0 size size ∗ anonRange rb.x0 size`: zeroes `[rb.x0, rb.x0 + size)` to
    `ptsTo rb.x0 .full (List.replicate size 0#8)`, preserves `anonRange` and `physMem`, and returns `0`. -/
theorem step_sys_madvise_dontneed {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {P : SepProp}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MADVISE)
    (hadv : rb.x2 = MADV_DONTNEED)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hreg : MunmapRegion P rb.x0 (Arm64.pageAlignUp rb.x1.toNat) (Arm64.pageAlignUp rb.x1.toNat)) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ P ∗ anonRange rb.x0 size))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗
         ptsTo rb.x0 .full (List.replicate size 0#8) ∗
         anonRange rb.x0 size)) := by
  obtain ⟨f, hraw, rfl⟩ := munmapRegion_to_raw hreg
  haveI := rawMunmapRegion_oomNeutral hraw
  exact of_rawStepAt4 (step_sys_madvise_dontneed_raw halign hnr hadv hpg hlen_pos hlim hraw)

/-- `SYS_madvise` (`233`) with `MADV_FREE` (`8`) on an owned RW anonymous region
    `MunmapRegion P rb.x0 size size ∗ anonRange rb.x0 size`: transitions `P` to
    `ptsToLazyFree rb.x0 size`, preserves `anonRange` and `physMem`, and returns `0`. -/
theorem step_sys_madvise_free {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {P : SepProp}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_MADVISE)
    (hadv : rb.x2 = MADV_FREE)
    (hpg : rb.x0.toNat % PAGE_SIZE = 0)
    (hlen_pos : 0 < rb.x1.toNat)
    (hlim : rb.x0.toNat + Arm64.pageAlignUp rb.x1.toNat ≤ USER_VA_LIMIT)
    (hreg : MunmapRegion P rb.x0 (Arm64.pageAlignUp rb.x1.toNat) (Arm64.pageAlignUp rb.x1.toNat)) :
    let size := Arm64.pageAlignUp rb.x1.toNat
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ P ∗ anonRange rb.x0 size))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗
         ptsToLazyFree rb.x0 size ∗
         anonRange rb.x0 size)) := by
  obtain ⟨f, hraw, rfl⟩ := munmapRegion_to_raw hreg
  haveI := rawMunmapRegion_oomNeutral hraw
  exact of_rawStepAt4 (step_sys_madvise_free_raw halign hnr hadv hpg hlen_pos hlim hraw)

/-! ### Blocked Signal Mask, Pending Flush, & `SIGABRT` Delivery Rules (`Reaches`) -/

/-- `SYS_rt_sigaction` (`134`) installing `actBs` (`oldact = 0`) with `sigPendingOwn pend`
    (flushing any pending bit for `signum` when `SIG_IGN` is installed). -/
theorem step_sys_rt_sigaction_set_null_pending {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {acts : BitVec 32 → SigAction} {pend : BitVec 64}
    {dq : Dfrac} {actBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGACTION)
    (hact_ne : rb.x1 ≠ 0#64)
    (hact_nowrap : rb.x1.toNat + 32 ≤ 2 ^ 64)
    (hvalid : ValidRtSigactionSet (rb.x0.truncate 32) actBs)
    (hold : rb.x2 = 0#64)
    (hsz : rb.x3 = 8#64) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ sigActionsOwn acts ∗ sigPendingOwn pend ∗ ptsTo rb.x1 dq actBs))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗
         sigActionsOwn (updateSigActions acts (rb.x0.truncate 32) (evalRtSigactionUpdate actBs)) ∗
         sigPendingOwn (evalRtSigactionPending (rb.x0.truncate 32) pend actBs) ∗
         ptsTo rb.x1 dq actBs)) :=
  of_rawStepAt4 (step_sys_rt_sigaction_set_null_pending_raw (dq := dq.toIris)
    halign hnr hact_ne hact_nowrap hvalid hold hsz)

/-- `SYS_rt_sigaction` (`134`) installing `actBs` and writing `oldact` (`32` B) with `sigPendingOwn pend`. -/
theorem step_sys_rt_sigaction_set_old_pending {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {acts : BitVec 32 → SigAction} {pend : BitVec 64}
    {dq : Dfrac} {actBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGACTION)
    (hact_ne : rb.x1 ≠ 0#64)
    (hact_nowrap : rb.x1.toNat + 32 ≤ 2 ^ 64)
    (hvalid : ValidRtSigactionSet (rb.x0.truncate 32) actBs)
    (hold_ne : rb.x2 ≠ 0#64)
    (hold_nowrap : rb.x2.toNat + 32 ≤ 2 ^ 64)
    (hsz : rb.x3 = 8#64) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ sigActionsOwn acts ∗ sigPendingOwn pend ∗
         ptsTo rb.x1 dq actBs ∗ ptsToUninit rb.x2 32))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗
         sigActionsOwn (updateSigActions acts (rb.x0.truncate 32) (evalRtSigactionUpdate actBs)) ∗
         sigPendingOwn (evalRtSigactionPending (rb.x0.truncate 32) pend actBs) ∗
         ptsTo rb.x1 dq actBs ∗
         ptsTo rb.x2 .full (SigAction.toBytes (acts (rb.x0.truncate 32))))) := by
  simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4
    (step_sys_rt_sigaction_set_old_pending_raw (dq := dq.toIris)
      halign hnr hact_ne hact_nowrap hvalid hold_ne hold_nowrap hsz)

/-- `SYS_rt_sigprocmask` (`135`) query (`set = 0`, `oldset ≠ 0`) without signal ownership. -/
theorem step_sys_rt_sigprocmask_query_old {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGPROCMASK)
    (hset : rb.x1 = 0#64)
    (hold_ne : rb.x2 ≠ 0#64)
    (hsz : rb.x3 = 8#64) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ (regsOwn rb ∗ ptsToUninit rb.x2 8))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (∃ₛ mask : BitVec 64,
          regsOwn { rb with x0 := 0#64 } ∗ ptsTo rb.x2 .full (leBytes64 mask))) := by
  simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4 (step_sys_rt_sigprocmask_query_old_raw halign hnr hset hold_ne hsz)

/-- `SYS_rt_sigprocmask` (`135`) query (`set = 0`, `oldset ≠ 0`) under `sigMaskOwn mask`. -/
theorem step_sys_rt_sigprocmask_query_old_own {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {mask : BitVec 64}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGPROCMASK)
    (hset : rb.x1 = 0#64)
    (hold_ne : rb.x2 ≠ 0#64)
    (hsz : rb.x3 = 8#64) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ sigMaskOwn mask ∗ ptsToUninit rb.x2 8))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗ sigMaskOwn mask ∗
         ptsTo rb.x2 .full (leBytes64 mask))) := by
  simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4 (step_sys_rt_sigprocmask_query_old_own_raw halign hnr hset hold_ne hsz)

/-- `SYS_rt_sigprocmask` (`135`, `oldset = 0`) updating `sigMaskOwn mask` when `(pend &&& ~~~newMask) = 0#64`. -/
theorem step_sys_rt_sigprocmask_set_mask {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {mask pend : BitVec 64} {dq : Dfrac} {setBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGPROCMASK)
    (hhow : ValidRtSigprocmaskHow (rb.x0.truncate 32))
    (hset_ne : rb.x1 ≠ 0#64)
    (hset_len : setBs.length = 8)
    (hold : rb.x2 = 0#64)
    (hsz : rb.x3 = 8#64)
    (hnodeliv : (pend &&& ~~~evalRtSigprocmaskUpdate (rb.x0.truncate 32) mask setBs) = 0#64 := by
      first | simp | decide | assumption) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ sigMaskOwn mask ∗ sigPendingOwn pend ∗ ptsTo rb.x1 dq setBs))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗
         sigMaskOwn (evalRtSigprocmaskUpdate (rb.x0.truncate 32) mask setBs) ∗
         sigPendingOwn pend ∗ ptsTo rb.x1 dq setBs)) :=
  of_rawStepAt4 (step_sys_rt_sigprocmask_set_mask_raw (dq := dq.toIris)
    halign hnr hhow hset_ne hset_len hold hsz hnodeliv)

/-- Zero-pending corollary of `step_sys_rt_sigprocmask_set_mask` (`pend = 0#64`). -/
theorem step_sys_rt_sigprocmask_set_mask_zero {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {mask : BitVec 64} {dq : Dfrac} {setBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGPROCMASK)
    (hhow : ValidRtSigprocmaskHow (rb.x0.truncate 32))
    (hset_ne : rb.x1 ≠ 0#64)
    (hset_len : setBs.length = 8)
    (hold : rb.x2 = 0#64)
    (hsz : rb.x3 = 8#64) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ sigMaskOwn mask ∗ sigPendingOwn 0#64 ∗ ptsTo rb.x1 dq setBs))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗
         sigMaskOwn (evalRtSigprocmaskUpdate (rb.x0.truncate 32) mask setBs) ∗
         sigPendingOwn 0#64 ∗ ptsTo rb.x1 dq setBs)) :=
  step_sys_rt_sigprocmask_set_mask halign hnr hhow hset_ne hset_len hold hsz (by simp)

/-- `SYS_rt_sigprocmask` (`135`, `oldset ≠ 0`) writing `leBytes64 mask` to `rb.x2` and updating `sigMaskOwn`. -/
theorem step_sys_rt_sigprocmask_set_mask_old {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {mask pend : BitVec 64} {dq : Dfrac} {setBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGPROCMASK)
    (hhow : ValidRtSigprocmaskHow (rb.x0.truncate 32))
    (hset_ne : rb.x1 ≠ 0#64)
    (hset_len : setBs.length = 8)
    (hold_ne : rb.x2 ≠ 0#64)
    (hsz : rb.x3 = 8#64)
    (hnodeliv : (pend &&& ~~~evalRtSigprocmaskUpdate (rb.x0.truncate 32) mask setBs) = 0#64 := by
      first | simp | decide | assumption) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ sigMaskOwn mask ∗ sigPendingOwn pend ∗
         ptsTo rb.x1 dq setBs ∗ ptsToUninit rb.x2 8))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗
         sigMaskOwn (evalRtSigprocmaskUpdate (rb.x0.truncate 32) mask setBs) ∗
         sigPendingOwn pend ∗ ptsTo rb.x1 dq setBs ∗
         ptsTo rb.x2 .full (leBytes64 mask))) := by
  simp only [ptsTo_unseal]; rw [Dfrac.toIris_full]
  exact of_rawStepAt4 (step_sys_rt_sigprocmask_set_mask_old_raw (dq := dq.toIris)
    halign hnr hhow hset_ne hset_len hold_ne hsz hnodeliv)

/-- Zero-pending corollary of `step_sys_rt_sigprocmask_set_mask_old` (`pend = 0#64`). -/
theorem step_sys_rt_sigprocmask_set_mask_old_zero {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {mask : BitVec 64} {dq : Dfrac} {setBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGPROCMASK)
    (hhow : ValidRtSigprocmaskHow (rb.x0.truncate 32))
    (hset_ne : rb.x1 ≠ 0#64)
    (hset_len : setBs.length = 8)
    (hold_ne : rb.x2 ≠ 0#64)
    (hsz : rb.x3 = 8#64) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ sigMaskOwn mask ∗ sigPendingOwn 0#64 ∗
         ptsTo rb.x1 dq setBs ∗ ptsToUninit rb.x2 8))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗
         sigMaskOwn (evalRtSigprocmaskUpdate (rb.x0.truncate 32) mask setBs) ∗
         sigPendingOwn 0#64 ∗ ptsTo rb.x1 dq setBs ∗
         ptsTo rb.x2 .full (leBytes64 mask))) :=
  step_sys_rt_sigprocmask_set_mask_old halign hnr hhow hset_ne hset_len hold_ne hsz (by simp)

/-- `SYS_rt_sigprocmask` (`135`) `SIG_UNBLOCK` (`how = 1#32`, `oldset = 0`) not clearing `SIGABRT_BIT`
    (requires `sigMaskOwn` without `sigPendingOwn`). -/
theorem step_sys_rt_sigprocmask_unblock_nonabrt {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {mask : BitVec 64} {dq : Dfrac} {setBs : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGPROCMASK)
    (hhow : rb.x0.truncate 32 = 1#32)
    (hset_ne : rb.x1 ≠ 0#64)
    (hset_len : setBs.length = 8)
    (hold : rb.x2 = 0#64)
    (hsz : rb.x3 = 8#64)
    (hnoabrt : (word64OfBytesLE setBs 0 &&& SIGABRT_BIT) = 0#64 := by decide) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ sigMaskOwn mask ∗ ptsTo rb.x1 dq setBs))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗
         sigMaskOwn ((mask &&& ~~~word64OfBytesLE setBs 0) &&& ~~~SIG_UNBLOCKABLE_MASK) ∗
         ptsTo rb.x1 dq setBs)) :=
  of_rawStepAt4 (step_sys_rt_sigprocmask_unblock_nonabrt_raw (dq := dq.toIris)
    halign hnr hhow hset_ne hset_len hold hsz hnoabrt)

/-- `SYS_rt_sigprocmask` (`135`, `oldset = 0`) unblocking a pending `SIGABRT` under `SIG_DFL`
    in `Reaches` form (satisfies any `post`). -/
theorem step_sys_rt_sigprocmask_deliver_sigabrt {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dqSet dqFs : Dfrac} {setBs : List (BitVec 8)}
    {acts : BitVec 32 → SigAction} {mask pend : BitVec 64}
    {outBytes errBytes : List (BitVec 8)} {entries : FsPath → Option FsEntry}
    (post : BitVec 64 → SepProp)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGPROCMASK)
    (hhow : ValidRtSigprocmaskHow (rb.x0.truncate 32))
    (hset_ne : rb.x1 ≠ 0#64)
    (hset_len : setBs.length = 8)
    (hold : rb.x2 = 0#64)
    (hsz : rb.x3 = 8#64)
    (hdeliv : (pend &&& ~~~evalRtSigprocmaskUpdate (rb.x0.truncate 32) mask setBs) = SIGABRT_BIT)
    (hdfl : (acts LINUX_SIGABRT).handler = SIG_DFL)
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := 134#64, signal := some 6, stdout := outBytes, stderr := errBytes, fs := fs }) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
       regsOwn rb ∗
       ptsTo rb.x1 dqSet setBs ∗
       sigActionsOwn acts ∗
       sigMaskOwn mask ∗
       sigPendingOwn pend ∗
       stdoutStream outBytes ∗
       stderrStream errBytes ∗
       fsEntries dqFs entries) post :=
  of_execAt post (ExecAt.step_sys_rt_sigprocmask_deliver_sigabrt
    halign hnr hhow hset_ne hset_len hold hsz hdeliv hdfl hexit)

/-- `SYS_rt_sigprocmask` (`135`, `oldset ≠ 0`) unblocking a pending `SIGABRT` under `SIG_DFL`
    in `Reaches` form (satisfies any `post`). -/
theorem step_sys_rt_sigprocmask_deliver_sigabrt_old {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dqSet dqFs : Dfrac} {setBs : List (BitVec 8)}
    {acts : BitVec 32 → SigAction} {mask pend : BitVec 64}
    {outBytes errBytes : List (BitVec 8)} {entries : FsPath → Option FsEntry}
    (post : BitVec 64 → SepProp)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_RT_SIGPROCMASK)
    (hhow : ValidRtSigprocmaskHow (rb.x0.truncate 32))
    (hset_ne : rb.x1 ≠ 0#64)
    (hset_len : setBs.length = 8)
    (hold_ne : rb.x2 ≠ 0#64)
    (hsz : rb.x3 = 8#64)
    (hdeliv : (pend &&& ~~~evalRtSigprocmaskUpdate (rb.x0.truncate 32) mask setBs) = SIGABRT_BIT)
    (hdfl : (acts LINUX_SIGABRT).handler = SIG_DFL)
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := 134#64, signal := some 6, stdout := outBytes, stderr := errBytes, fs := fs }) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
       regsOwn rb ∗
       ptsTo rb.x1 dqSet setBs ∗
       ptsToUninit rb.x2 8 ∗
       sigActionsOwn acts ∗
       sigMaskOwn mask ∗
       sigPendingOwn pend ∗
       stdoutStream outBytes ∗
       stderrStream errBytes ∗
       fsEntries dqFs entries) post :=
  of_execAt post (ExecAt.step_sys_rt_sigprocmask_deliver_sigabrt_old
    halign hnr hhow hset_ne hset_len hold_ne hsz hdeliv hdfl hexit)

/-- `SYS_tkill` (`130`) queuing blocked `SIGABRT` (`6`) on `tid = 1` under `SIG_DFL`. -/
theorem step_sys_tkill_sigabrt_blocked {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {acts : BitVec 32 → SigAction} {mask pend : BitVec 64}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_TKILL)
    (htid : rb.x0.truncate 32 = 1#32)
    (hsig : rb.x1.truncate 32 = LINUX_SIGABRT)
    (hdfl : (acts LINUX_SIGABRT).handler = SIG_DFL)
    (hblk : (mask &&& SIGABRT_BIT) ≠ 0#64) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ sigActionsOwn acts ∗ sigMaskOwn mask ∗ sigPendingOwn pend))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗ sigActionsOwn acts ∗
         sigMaskOwn mask ∗ sigPendingOwn (pend ||| SIGABRT_BIT))) :=
  of_rawStepAt4 (step_sys_tkill_sigabrt_blocked_raw halign hnr htid hsig hdfl hblk)

/-- `SYS_tgkill` (`131`) queuing blocked `SIGABRT` (`6`) on `(tgid, tid) = (1, 1)` under `SIG_DFL`. -/
theorem step_sys_tgkill_sigabrt_blocked {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {acts : BitVec 32 → SigAction} {mask pend : BitVec 64}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_TGKILL)
    (htgid : rb.x0.truncate 32 = 1#32)
    (htid : rb.x1.truncate 32 = 1#32)
    (hsig : rb.x2.truncate 32 = LINUX_SIGABRT)
    (hdfl : (acts LINUX_SIGABRT).handler = SIG_DFL)
    (hblk : (mask &&& SIGABRT_BIT) ≠ 0#64) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (regsOwn rb ∗ sigActionsOwn acts ∗ sigMaskOwn mask ∗ sigPendingOwn pend))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (regsOwn { rb with x0 := 0#64 } ∗ sigActionsOwn acts ∗
         sigMaskOwn mask ∗ sigPendingOwn (pend ||| SIGABRT_BIT))) :=
  of_rawStepAt4 (step_sys_tgkill_sigabrt_blocked_raw halign hnr htgid htid hsig hdfl hblk)

/-- `SYS_tkill` (`130`) delivering unblocked `SIGABRT` (`6`) on `tid = 1` under `SIG_DFL`
    in `Reaches` form (satisfies any `post`). -/
theorem step_sys_tkill_sigabrt_deliver {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {acts : BitVec 32 → SigAction} {mask : BitVec 64}
    {outBytes errBytes : List (BitVec 8)} {dq : Dfrac} {entries : FsPath → Option FsEntry}
    (post : BitVec 64 → SepProp)
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_TKILL)
    (htid : rb.x0.truncate 32 = 1#32)
    (hsig : rb.x1.truncate 32 = LINUX_SIGABRT)
    (hdfl : (acts LINUX_SIGABRT).handler = SIG_DFL)
    (hunblk : (mask &&& SIGABRT_BIT) = 0#64)
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := 134#64, signal := some 6, stdout := outBytes, stderr := errBytes, fs := fs }) :
    Reaches onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
       regsOwn rb ∗
       sigActionsOwn acts ∗
       sigMaskOwn mask ∗
       stdoutStream outBytes ∗
       stderrStream errBytes ∗
       fsEntries dq entries) post :=
  of_execAt post (ExecAt.step_sys_tkill_sigabrt_deliver halign hnr htid hsig hdfl hunblk hexit)

end Reaches

/-! ## Sealed Ground Partial-Heap Bridge (`GroundHoldsExact`, `GroundHoldsAt`, `Reaches.ground_adequacy`) -/

/-- Sealed state-independent exact ground-heap satisfaction (`P` holds directly at `groundWorld h`). -/
def GroundHoldsExact (h : GroundHeap) (P : SepProp) : Prop :=
  CoreGeneric.GroundHoldsExact h P.raw

/-- Sealed state-indexed ground-heap satisfaction (`P` holds at some valid `(f, g)` matching `s`
    and projecting to `h` with `f.regs = none`). -/
def GroundHoldsAt (s : State) (h : GroundHeap) (P : SepProp) : Prop :=
  CoreGeneric.GroundHoldsAt s h P.raw

namespace GroundHoldsExact
theorem ghostValid {h : GroundHeap} {P : SepProp} (hp : GroundHoldsExact h P) : h.GhostValid :=
  CoreGeneric.GroundHoldsExact.ghostValid hp
theorem entails {h : GroundHeap} {P Q : SepProp} (hent : P ⊢ Q) (hp : GroundHoldsExact h P) :
    GroundHoldsExact h Q := CoreGeneric.GroundHoldsExact.entails hent hp
theorem emp : GroundHoldsExact GroundHeap.empty AtomSep.emp := CoreGeneric.GroundHoldsExact.emp
theorem pure {φ : Prop} (hφ : φ) : GroundHoldsExact GroundHeap.empty ⌜φ⌝ := CoreGeneric.GroundHoldsExact.pure hφ
theorem sep {h1 h2 : GroundHeap} {P1 P2 : SepProp} (hd : h1.Disjoint h2)
    (hp1 : GroundHoldsExact h1 P1) (hp2 : GroundHoldsExact h2 P2) :
    GroundHoldsExact (h1.union h2) (P1 ∗ P2) := CoreGeneric.GroundHoldsExact.sep hd hp1 hp2
theorem exists_intro {α : Sort _} {h : GroundHeap} {Φ : α → SepProp}
    (x : α) (hp : GroundHoldsExact h (Φ x)) : GroundHoldsExact h (∃ₛ y, Φ y) :=
  CoreGeneric.GroundHoldsExact.exists_intro x hp
theorem or_intro_left {h : GroundHeap} {P Q : SepProp} (hp : GroundHoldsExact h P) :
    GroundHoldsExact h (P ∨ₛ Q) := CoreGeneric.GroundHoldsExact.or_intro_left hp
theorem or_intro_right {h : GroundHeap} {P Q : SepProp} (hq : GroundHoldsExact h Q) :
    GroundHoldsExact h (P ∨ₛ Q) := CoreGeneric.GroundHoldsExact.or_intro_right hq
theorem to_holdsAt {s : State} {h : GroundHeap} {P : SepProp}
    (hva : UserVaMappedMem s.mem) (hsig : SigStateInvState s) (hm : h.Matches s.mem)
    (hp : GroundHoldsExact h P) : GroundHoldsAt s h P :=
  CoreGeneric.GroundHoldsExact.to_holdsAt hva hsig hm hp
theorem sep_holdsAt {s : State} {h1 h2 : GroundHeap} {P1 P2 : SepProp}
    (hd : h1.Disjoint h2) (hm1 : h1.Matches s.mem)
    (hp1 : GroundHoldsExact h1 P1) (hp2 : GroundHoldsAt s h2 P2) :
    GroundHoldsAt s (h1.union h2) (P1 ∗ P2) :=
  CoreGeneric.GroundHoldsExact.sep_holdsAt hd hm1 hp1 hp2
theorem ptsTo_full (addr : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length ≤ 2 ^ 64) :
    GroundHoldsExact
      { phys := fun a => if h : (a - addr).toNat < bs.length then some (.rw (bs[(a - addr).toNat]'h)) else none }
      (ptsTo addr .full bs) := CoreGeneric.GroundHoldsExact.ptsTo_full addr bs hlen
theorem ptsTo_discarded (addr : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length ≤ 2 ^ 64) :
    GroundHoldsExact
      { phys := fun a => if h : (a - addr).toNat < bs.length then some (.ro (bs[(a - addr).toNat]'h)) else none }
      (ptsTo addr .discarded bs) := CoreGeneric.GroundHoldsExact.ptsTo_discarded addr bs hlen
theorem protNoneRange (addr : BitVec 64) (len : Nat) (hlen : len ≤ 2 ^ 64) :
    GroundHoldsExact
      { phys := fun a => if (a - addr).toNat < len then some .protNone else none }
      (AtomSep.protNoneRange addr len) := CoreGeneric.GroundHoldsExact.protNoneRange addr len hlen
theorem ptsToLazyFree (addr : BitVec 64) (len : Nat) (hlen : len ≤ 2 ^ 64) :
    GroundHoldsExact
      { phys := fun a => if (a - addr).toNat < len then some .lazy else none }
      (AtomSep.ptsToLazyFree addr len) := CoreGeneric.GroundHoldsExact.ptsToLazyFree addr len hlen
theorem ghostNatMapFrag_full (γ : GName) (k : Nat) (bs : List (BitVec 8)) :
    GroundHoldsExact
      { frag := fun γ' k' => if γ' = γ ∧ k' = k then some bs else none }
      (AtomSep.ghostNatMapFrag γ k .full bs) := CoreGeneric.GroundHoldsExact.ghostNatMapFrag_full γ k bs
theorem ghostNatMapAuth (γ : GName) (m : Nat → Option (List (BitVec 8))) :
    GroundHoldsExact
      { auth := fun γ' => if γ' = γ then some m else none }
      (AtomSep.ghostNatMapAuth γ m) := CoreGeneric.GroundHoldsExact.ghostNatMapAuth γ m
end GroundHoldsExact

namespace GroundHoldsAt
theorem matches_mem {s : State} {h : GroundHeap} {P : SepProp} (hp : GroundHoldsAt s h P) :
    h.Matches s.mem := CoreGeneric.GroundHoldsAt.matches_mem hp
theorem entails {s : State} {h : GroundHeap} {P Q : SepProp} (hent : P ⊢ Q) (hp : GroundHoldsAt s h P) :
    GroundHoldsAt s h Q := CoreGeneric.GroundHoldsAt.entails hent hp
theorem exists_elim {α : Sort _} {s : State} {h : GroundHeap} {Φ : α → SepProp}
    (hp : GroundHoldsAt s h (∃ₛ x, Φ x)) : ∃ x : α, GroundHoldsAt s h (Φ x) :=
  CoreGeneric.GroundHoldsAt.exists_elim hp
theorem or_elim {s : State} {h : GroundHeap} {P Q : SepProp} (hp : GroundHoldsAt s h (P ∨ₛ Q)) :
    GroundHoldsAt s h P ∨ GroundHoldsAt s h Q := CoreGeneric.GroundHoldsAt.or_elim hp
theorem pure_elim {s : State} {h : GroundHeap} {φ : Prop} (hp : GroundHoldsAt s h ⌜φ⌝) : φ :=
  CoreGeneric.GroundHoldsAt.pure_elim hp
theorem pure_sep_elim {s : State} {h : GroundHeap} {φ : Prop} {P : SepProp}
    (hp : GroundHoldsAt s h (⌜φ⌝ ∗ P)) : φ ∧ GroundHoldsAt s h P :=
  CoreGeneric.GroundHoldsAt.pure_sep_elim hp
theorem peel_ptsTo_full {s : State} {h : GroundHeap} {addr : BitVec 64} {bs : List (BitVec 8)}
    {P2 : SepProp} (hp : GroundHoldsAt s h (ptsTo addr .full bs ∗ P2)) :
    let h1 : GroundHeap :=
      { phys := fun a => if h : (a - addr).toNat < bs.length then some (.rw (bs[(a - addr).toNat]'h)) else none }
    bs.length ≤ 2 ^ 64 ∧ ∃ h2, h1.Disjoint h2 ∧ (h1.union h2).Sub h ∧ GroundHoldsAt s h2 P2 :=
  CoreGeneric.GroundHoldsAt.peel_ptsTo_full hp
theorem peel_ptsTo_discarded {s : State} {h : GroundHeap} {addr : BitVec 64} {bs : List (BitVec 8)}
    {P2 : SepProp} (hp : GroundHoldsAt s h (ptsTo addr .discarded bs ∗ P2)) :
    let h1 : GroundHeap :=
      { phys := fun a => if h : (a - addr).toNat < bs.length then some (.ro (bs[(a - addr).toNat]'h)) else none }
    bs.length ≤ 2 ^ 64 ∧ ∃ h2, h1.Disjoint h2 ∧ (h1.union h2).Sub h ∧ GroundHoldsAt s h2 P2 :=
  CoreGeneric.GroundHoldsAt.peel_ptsTo_discarded hp
theorem peel_ptsToUninit {s : State} {h : GroundHeap} {addr : BitVec 64} {len : Nat}
    {P2 : SepProp} (hp : GroundHoldsAt s h (ptsToUninit addr len ∗ P2)) :
    let h1 : GroundHeap :=
      { phys := fun a => if (a - addr).toNat < len then some (.rw (s.mem.read8 a)) else none }
    len ≤ 2 ^ 64 ∧ ∃ h2, h1.Disjoint h2 ∧ (h1.union h2).Sub h ∧ GroundHoldsAt s h2 P2 :=
  CoreGeneric.GroundHoldsAt.peel_ptsToUninit hp
theorem peel_protNoneRange {s : State} {h : GroundHeap} {addr : BitVec 64} {len : Nat}
    {P2 : SepProp} (hp : GroundHoldsAt s h (protNoneRange addr len ∗ P2)) :
    let h1 : GroundHeap :=
      { phys := fun a => if (a - addr).toNat < len then some .protNone else none }
    len ≤ 2 ^ 64 ∧ ∃ h2, h1.Disjoint h2 ∧ (h1.union h2).Sub h ∧ GroundHoldsAt s h2 P2 :=
  CoreGeneric.GroundHoldsAt.peel_protNoneRange hp
theorem peel_ptsToLazyFree {s : State} {h : GroundHeap} {addr : BitVec 64} {len : Nat}
    {P2 : SepProp} (hp : GroundHoldsAt s h (ptsToLazyFree addr len ∗ P2)) :
    let h1 : GroundHeap :=
      { phys := fun a => if (a - addr).toNat < len then some .lazy else none }
    len ≤ 2 ^ 64 ∧ ∃ h2, h1.Disjoint h2 ∧ (h1.union h2).Sub h ∧ GroundHoldsAt s h2 P2 :=
  CoreGeneric.GroundHoldsAt.peel_ptsToLazyFree hp
theorem peel_ghostNatMapFrag_full {s : State} {h : GroundHeap} {γ : GName} {k : Nat}
    {bs : List (BitVec 8)} {P2 : SepProp}
    (hp : GroundHoldsAt s h (ghostNatMapFrag γ k .full bs ∗ P2)) :
    let h1 : GroundHeap := { frag := fun γ' k' => if γ' = γ ∧ k' = k then some bs else none }
    ∃ h2, h1.Disjoint h2 ∧ (h1.union h2).Sub h ∧ GroundHoldsAt s h2 P2 :=
  CoreGeneric.GroundHoldsAt.peel_ghostNatMapFrag_full hp
theorem of_stateBaseWorldAt_bupd (g : VaGranularity) {s0 : State} {rb : MachineRegs}
    {P : SepProp} [hns : SepNoStop P]
    (hva : UserVaMappedMem s0.mem) (hsig : SigStateInvState s0)
    (hupd : stateBaseWorldAt g s0 ⊢ |==> (regsOwn rb ∗ P))
    (hstd : s0.fs.stdioClosed = 0#3 := by
      first
      | rfl
      | (with_reducible assumption)
      | (apply _root_.AtomSep.loadState_stdioClosed_of_eq; (with_reducible assumption); rfl)
      | (apply _root_.AtomSep.fs_stdioClosed_of_initFsState; (with_reducible assumption); rfl))
    (hfd1 : ∃ d, s0.fs.fds 1#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      first
      | exact ⟨stdioOutFd, rfl, rfl, rfl⟩
      | (with_reducible assumption)
      | (apply _root_.AtomSep.loadState_stdioFd1_of_eq; (with_reducible assumption); rfl)
      | (apply _root_.AtomSep.fs_stdioFd1_of_initFsState; (with_reducible assumption); rfl))
    (hfd2 : ∃ d, s0.fs.fds 2#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      first
      | exact ⟨stdioOutFd, rfl, rfl, rfl⟩
      | (with_reducible assumption)
      | (apply _root_.AtomSep.loadState_stdioFd2_of_eq; (with_reducible assumption); rfl)
      | (apply _root_.AtomSep.fs_stdioFd2_of_initFsState; (with_reducible assumption); rfl)) :
    rb = MachineRegs.ofState s0 ∧ ∃ h, h.Matches s0.mem ∧ GroundHoldsAt s0 h P :=
  CoreGeneric.GroundHoldsAt.of_stateBaseWorldAt_bupd (V := arm64LinuxCpuView) (DivW := RegWidth)
    (hns := ⟨hns.noStop⟩) g hva hsig hupd hstd hfd1 hfd2
theorem of_memPool_bupd {s0 : State} {dom : BitVec 64 → Bool}
    {P : SepProp} [hns : SepNoStop P]
    (hva : UserVaMappedMem s0.mem) (hsig : SigStateInvState s0)
    (hupd : memPool s0.mem dom ⊢ |==> P) :
    ∃ h, h.Matches s0.mem ∧ GroundHoldsAt s0 h P :=
  CoreGeneric.GroundHoldsAt.of_memPool_bupd (V := arm64LinuxCpuView) (DivW := RegWidth)
    (hns := ⟨hns.noStop⟩) hva hsig hupd
theorem codeAt_sound {s : State} {h : GroundHeap} {addr : BitVec 64} {bs : List (BitVec 8)}
    (hp : GroundHoldsAt s h (codeAt addr bs)) :
    bs.length ≤ 2 ^ 64 ∧
    ∀ i (hi : i < bs.length),
      s.mem.perm (addr + BitVec.ofNat 64 i) = some Perm.rx ∧
      s.mem.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      s.mem.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi :=
  CoreGeneric.GroundHoldsAt.codeAt_sound hp
theorem ptsTo_discarded_sound {s : State} {h : GroundHeap} {addr : BitVec 64} {bs : List (BitVec 8)}
    (hp : GroundHoldsAt s h (ptsTo addr .discarded bs)) :
    bs.length ≤ 2 ^ 64 ∧
    ∀ i (hi : i < bs.length),
      (s.mem.perm (addr + BitVec.ofNat 64 i)).r = true ∧
      s.mem.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      s.mem.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi :=
  CoreGeneric.GroundHoldsAt.ptsTo_discarded_sound hp
theorem tpidrOwn_sound {s : State} {h : GroundHeap} {dq : Dfrac} {tp : BitVec 64}
    (hp : GroundHoldsAt s h (tpidrOwn dq tp)) : s.tpidrEl0 = tp :=
  CoreGeneric.GroundHoldsAt.tpidrOwn_sound hp
theorem tpidrOwn_full_holdsAt {s : State} (hva : UserVaMappedMem s.mem) (hsig : SigStateInvState s) :
    GroundHoldsAt s GroundHeap.empty (tpidrOwn .full s.tpidrEl0) :=
  CoreGeneric.GroundHoldsAt.tpidrOwn_full_holdsAt hva hsig
end GroundHoldsAt

theorem memPool_frozen_dup (m : Memory) {frozenDom : BitVec 64 → Bool}
    (hfrozen : ∀ a, frozenDom a = true →
      (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧ m.isLazyFree a = false) :
    memPool m frozenDom = (memPool m frozenDom ∗ memPool m frozenDom) :=
  SepProp.ext (CoreGeneric.memPool_frozen_dup m hfrozen)

theorem memPool_sub (m : Memory) {dom sub : BitVec 64 → Bool}
    (hsub : ∀ a, sub a = true → dom a = true) : memPool m dom ⊢ memPool m sub :=
  CoreGeneric.memPool_sub m hsub

theorem Reaches.ground_adequacy_stepReaches {s0 : State} {entryPc : BitVec 64}
    {h_pre h_frame : GroundHeap} {frozenDom : BitVec 64 → Bool}
    {ctx P_pre : SepProp} {P_reg : BitVec 64 → MachineRegs → Prop}
    {R_post : BitVec 64 → MachineRegs → SepProp}
    [hns : ∀ pc' rb', SepNoStop (R_post pc' rb')]
    (hrun : s0.status = .Running) (hpc : s0.pc = entryPc)
    (hva : UserVaMappedMem s0.mem) (hsig : SigStateInvState s0)
    (hd : h_pre.Disjoint h_frame) (hm : (h_pre.union h_frame).Matches s0.mem)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧ s0.mem.isLazyFree a = false)
    (hctx : memPool s0.mem frozenDom ⊢ |==> ctx)
    (hpre : GroundHoldsAt s0 h_pre P_pre)
    (hreaches :
      Reaches (fun _ => False) entryPc
        (ctx ∗ regsOwn (MachineRegs.ofState s0) ∗ P_pre)
        (fun pc' => ∃ₛ rb', ⌜P_reg pc' rb'⌝ ∗ regsOwn rb' ∗ R_post pc' rb')) :
    StepReaches Program.pureMem (fun sf =>
      ∃ h_post : GroundHeap,
        sf.status = .Running ∧
        P_reg sf.pc (MachineRegs.ofState sf) ∧
        h_post.Disjoint h_frame ∧
        (h_post.union h_frame).Matches sf.mem ∧
        GroundHoldsAt sf h_post (R_post sf.pc (MachineRegs.ofState sf))) s0 := by
  have hsafe := CoreGeneric.Reaches.ground_adequacy_safeRunOr (A := arm64ModelArch)
    (R_post := fun p r => (R_post p r).raw) (hns := fun p r => ⟨(hns p r).noStop⟩)
    rfl hrun hpc hva hsig hd hm hfrozen hctx hpre hreaches
  have hto : ∀ s, SafeRunOrCore (fun st : State => st.status) (fun st : State => st.os)
      (Step Program.pureMem) (fun _ => False)
      (fun sf =>
        ∃ h_post : GroundHeap,
          P_reg sf.pc (MachineRegs.ofState sf) ∧
          h_post.Disjoint h_frame ∧
          (h_post.union h_frame).Matches sf.mem ∧
          GroundHoldsAt sf h_post (R_post sf.pc (MachineRegs.ofState sf))) s →
      StepReaches Program.pureMem (fun sf =>
        ∃ h_post : GroundHeap,
          sf.status = .Running ∧
          P_reg sf.pc (MachineRegs.ofState sf) ∧
          h_post.Disjoint h_frame ∧
          (h_post.union h_frame).Matches sf.mem ∧
          GroundHoldsAt sf h_post (R_post sf.pc (MachineRegs.ofState sf))) s := by
    intro s hs
    induction hs with
    | exited _ hout => exact False.elim hout
    | signaled _ hout => exact False.elim hout
    | stop hsf_run hstop =>
      obtain ⟨h_post, hPreg, hd_post, hm_post, hRPost⟩ := hstop
      exact .here ⟨h_post, hsf_run, hPreg, hd_post, hm_post, hRPost⟩
    | step hrun' hprog _ ih => exact .step hrun' hprog ih
  exact hto s0 hsafe

theorem Reaches.ground_adequacy {s0 : State} {entryPc : BitVec 64}
    {h_pre h_frame : GroundHeap} {frozenDom : BitVec 64 → Bool}
    {ctx P_pre : SepProp} {P_reg : BitVec 64 → MachineRegs → Prop}
    {R_post : BitVec 64 → MachineRegs → SepProp}
    [hns : ∀ pc' rb', SepNoStop (R_post pc' rb')]
    (hrun : s0.status = .Running) (hpc : s0.pc = entryPc)
    (hva : UserVaMappedMem s0.mem) (hsig : SigStateInvState s0)
    (hd : h_pre.Disjoint h_frame) (hm : (h_pre.union h_frame).Matches s0.mem)
    (hfrozen : ∀ a, frozenDom a = true →
      (s0.mem.perm a = some Perm.rx ∨ s0.mem.perm a = some Perm.ro) ∧ s0.mem.isLazyFree a = false)
    (hctx : memPool s0.mem frozenDom ⊢ |==> ctx)
    (hpre : GroundHoldsAt s0 h_pre P_pre)
    (hreaches :
      Reaches (fun _ => False) entryPc
        (ctx ∗ regsOwn (MachineRegs.ofState s0) ∗ P_pre)
        (fun pc' => ∃ₛ rb', ⌜P_reg pc' rb'⌝ ∗ regsOwn rb' ∗ R_post pc' rb')) :
    ∃ (sf : State) (h_post : GroundHeap),
      Steps Program.pureMem s0 sf ∧
      sf.status = .Running ∧
      P_reg sf.pc (MachineRegs.ofState sf) ∧
      h_post.Disjoint h_frame ∧
      (h_post.union h_frame).Matches sf.mem ∧
      GroundHoldsAt sf h_post (R_post sf.pc (MachineRegs.ofState sf)) :=
  CoreGeneric.Reaches.ground_adequacy (A := arm64ModelArch)
    (R_post := fun p r => (R_post p r).raw) (hns := fun p r => ⟨(hns p r).noStop⟩)
    rfl hrun hpc hva hsig hd hm hfrozen hctx hpre hreaches

/-! ## Effect-Trace Ownership, Orthogonal Channels, Traced Anchor (`ExecAtEff`), & Judgment (`ReachesEff`) -/

/-- Exclusive ownership of the accumulated raw execution effect trace `eff : List Effect`. -/
def effectsOwn (eff : List Effect) : SepProp := ⟨CoreGeneric.effectsOwn eff⟩
/-- Persistent witness that the raw `effectsOwn` channel has been permanently discarded. -/
def effectsIgnored : SepProp := ⟨CoreGeneric.effectsIgnored⟩
/-- Exclusive ownership of the projected constant-time trace `ct : List Effect`. -/
def ctTraceOwn (ct : List Effect) : SepProp := ⟨CoreGeneric.ctTraceOwn ct⟩
/-- Persistent witness that the `ctTraceOwn` channel has been permanently discarded. -/
def ctTraceIgnored : SepProp := ⟨CoreGeneric.ctTraceIgnored⟩
/-- Exclusive ownership of the projected logical syscall trace `st : List SyscallEvent`. -/
def syscallTraceOwn (st : List SyscallEvent) : SepProp := ⟨CoreGeneric.syscallTraceOwn st⟩
/-- Persistent witness that the `syscallTraceOwn` channel has been permanently discarded. -/
def syscallTraceIgnored : SepProp := ⟨CoreGeneric.syscallTraceIgnored⟩
/-- Discardable-fraction ownership of `PSTATE.DIT` during traced execution (`ExecAtEff` / `ReachesEff`). -/
def ditOwn (dq : Dfrac) (d : Bool) : SepProp := ⟨CoreGeneric.ditOwn dq d⟩
/-- Persistent witness that the whole-run memory-access budget cap is `B` bytes. -/
def memBoundCap (B : Nat) : SepProp := ⟨CoreGeneric.memBoundCap B⟩
/-- Additive splittable memory-access byte credits. -/
def memCredits (k : Nat) : SepProp := ⟨CoreGeneric.memCredits k⟩
/-- Persistent unbounded memory-access credit token. -/
def memCreditsUnbounded : SepProp := ⟨CoreGeneric.memCreditsUnbounded⟩
/-- Additive receipt of `k` memory-access bytes already spent. -/
def memSpent (k : Nat) : SepProp := ⟨CoreGeneric.memSpent k⟩
/-- Persistent erased-effect mode token bridging untracked `Reaches` and traced `ReachesEff`. -/
def effErased : SepProp := ⟨CoreGeneric.effErased⟩

@[simp] private theorem effectsOwn_toU (eff : List Effect) : (effectsOwn eff).toU = ownEffects eff := CoreGeneric.effectsOwn_toU eff
@[simp] private theorem effectsIgnored_toU : effectsIgnored.toU = ownEffectsIgnored := CoreGeneric.effectsIgnored_toU
@[simp] private theorem ctTraceOwn_toU (ct : List Effect) : (ctTraceOwn ct).toU = ownCtTrace ct := CoreGeneric.ctTraceOwn_toU ct
@[simp] private theorem ctTraceIgnored_toU : ctTraceIgnored.toU = ownCtTraceIgnored := CoreGeneric.ctTraceIgnored_toU
@[simp] private theorem syscallTraceOwn_toU (st : List SyscallEvent) : (syscallTraceOwn st).toU = ownSyscallTrace st := CoreGeneric.syscallTraceOwn_toU st
@[simp] private theorem syscallTraceIgnored_toU : syscallTraceIgnored.toU = ownSyscallTraceIgnored := CoreGeneric.syscallTraceIgnored_toU
@[simp] private theorem ditOwn_toU (dq : Dfrac) (d : Bool) : (ditOwn dq d).toU = ownDit dq.toIris d := CoreGeneric.ditOwn_toU dq d
@[simp] private theorem memBoundCap_toU (B : Nat) : (memBoundCap B).toU = ownMemCap (some B) := CoreGeneric.memBoundCap_toU B
@[simp] private theorem memCredits_toU (k : Nat) : (memCredits k).toU = ownMemCredits k := CoreGeneric.memCredits_toU k
@[simp] private theorem memCreditsUnbounded_toU : memCreditsUnbounded.toU = ownMemCreditsUnbounded := CoreGeneric.memCreditsUnbounded_toU
@[simp] private theorem memSpent_toU (k : Nat) : (memSpent k).toU = ownMemSpent k := CoreGeneric.memSpent_toU k
@[simp] private theorem effErased_toU : effErased.toU = ownEffErased := CoreGeneric.effErased_toU

instance sepPersistent_effectsIgnored : SepPersistent effectsIgnored :=
  SepPersistent.ofCore CoreGeneric.sepPersistent_effectsIgnored
instance sepPersistent_ctTraceIgnored : SepPersistent ctTraceIgnored :=
  SepPersistent.ofCore CoreGeneric.sepPersistent_ctTraceIgnored
instance sepPersistent_syscallTraceIgnored : SepPersistent syscallTraceIgnored :=
  SepPersistent.ofCore CoreGeneric.sepPersistent_syscallTraceIgnored
instance sepPersistent_ditOwn_discarded (d : Bool) : SepPersistent (ditOwn .discarded d) :=
  SepPersistent.ofCore (CoreGeneric.sepPersistent_ditOwn_discarded d)
instance sepPersistent_memBoundCap (B : Nat) : SepPersistent (memBoundCap B) :=
  SepPersistent.ofCore (CoreGeneric.sepPersistent_memBoundCap B)
instance sepPersistent_memCreditsUnbounded : SepPersistent memCreditsUnbounded :=
  SepPersistent.ofCore CoreGeneric.sepPersistent_memCreditsUnbounded
instance sepPersistent_effErased : SepPersistent effErased :=
  SepPersistent.ofCore CoreGeneric.sepPersistent_effErased

theorem effErased_to_channels :
    effErased ⊢ (effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ memCreditsUnbounded) :=
  CoreGeneric.effErased_to_channels

theorem effErased_elim_execAt {onExit : ProcessOutcome → Prop} {pc : BitVec 64} :
    (effErased -∗ ExecAt onExit pc) ⊢ ExecAt onExit pc :=
  CoreGeneric.effErased_elim_execAt arm64ModelArch

theorem effectsOwn_discard (eff : List Effect) : effectsOwn eff ⊢ |==> effectsIgnored := CoreGeneric.effectsOwn_discard eff
theorem ctTraceOwn_discard (ct : List Effect) : ctTraceOwn ct ⊢ |==> ctTraceIgnored := CoreGeneric.ctTraceOwn_discard ct
theorem syscallTraceOwn_discard (st : List SyscallEvent) : syscallTraceOwn st ⊢ |==> syscallTraceIgnored := CoreGeneric.syscallTraceOwn_discard st
theorem effectsOwn_ignored_false (eff : List Effect) : (effectsOwn eff ∗ effectsIgnored) ⊢ ⌜False⌝ := CoreGeneric.effectsOwn_ignored_false eff
theorem ctTraceOwn_ignored_false (ct : List Effect) : (ctTraceOwn ct ∗ ctTraceIgnored) ⊢ ⌜False⌝ := CoreGeneric.ctTraceOwn_ignored_false ct
theorem syscallTraceOwn_ignored_false (st : List SyscallEvent) : (syscallTraceOwn st ∗ syscallTraceIgnored) ⊢ ⌜False⌝ := CoreGeneric.syscallTraceOwn_ignored_false st
theorem ditOwn_persist (dq : Dfrac) (d : Bool) : ditOwn dq d ⊢ |==> ditOwn .discarded d := CoreGeneric.ditOwn_persist dq d
theorem ditOwn_agree {dq1 dq2 : Dfrac} {d1 d2 : Bool} : (ditOwn dq1 d1 ∗ ditOwn dq2 d2) ⊢ ⌜d1 = d2⌝ := CoreGeneric.ditOwn_agree
theorem ditOwn_split_own (q1 q2 : Qp) (d : Bool) :
    ditOwn (.own (q1 + q2)) d = (ditOwn (.own q1) d ∗ ditOwn (.own q2) d) :=
  SepProp.ext (CoreGeneric.ditOwn_split_own q1 q2 d)
theorem memBoundCap_agree {B1 B2 : Nat} : (memBoundCap B1 ∗ memBoundCap B2) ⊢ ⌜B1 = B2⌝ := CoreGeneric.memBoundCap_agree
theorem memBoundCap_unbounded_false (B : Nat) : (memBoundCap B ∗ memCreditsUnbounded) ⊢ ⌜False⌝ := CoreGeneric.memBoundCap_unbounded_false B
theorem memCredits_zero : memCredits 0 = emp := SepProp.ext CoreGeneric.memCredits_zero
theorem memCredits_add (a b : Nat) : memCredits (a + b) = (memCredits a ∗ memCredits b) := SepProp.ext (CoreGeneric.memCredits_add a b)
theorem memCredits_mono {a b : Nat} (h : a ≤ b) : memCredits b ⊢ memCredits a := CoreGeneric.memCredits_mono h
theorem memCreditsUnbounded_split (k : Nat) : memCreditsUnbounded = (memCreditsUnbounded ∗ memCredits k) := SepProp.ext (CoreGeneric.memCreditsUnbounded_split k)
theorem memCreditsUnbounded_mint (k : Nat) : memCreditsUnbounded ⊢ memCredits k := CoreGeneric.memCreditsUnbounded_mint k
theorem memSpent_zero : memSpent 0 = emp := SepProp.ext CoreGeneric.memSpent_zero
theorem memSpent_add (a b : Nat) : memSpent (a + b) = (memSpent a ∗ memSpent b) := SepProp.ext (CoreGeneric.memSpent_add a b)
theorem memSpent_mono {a b : Nat} (h : a ≤ b) : memSpent b ⊢ memSpent a := CoreGeneric.memSpent_mono h

/-- Continuation-passing traced operational execution anchor at `pc`. -/
def ExecAtEff (onExit : ProcessOutcome → List Effect → Prop) (pc : BitVec 64) : SepProp :=
  ⟨CoreGeneric.ExecAtEff arm64EffArch onExit pc⟩

@[simp] private theorem ExecAtEff_toU (onExit : ProcessOutcome → List Effect → Prop) (pc : BitVec 64) :
    (ExecAtEff onExit pc).toU = ExecAtEffRaw onExit pc :=
  CoreGeneric.ExecAtEff_toU arm64EffArch onExit pc

/-- Continuation-passing traced Hoare judgment over `SepProp` and orthogonal effect channels. -/
def ReachesEff (onExit : ProcessOutcome → List Effect → Prop) (pc : BitVec 64)
    (P : SepProp) (post : BitVec 64 → SepProp) : Prop :=
  CoreGeneric.ReachesEff arm64EffArch onExit pc P.raw (fun pc' => (post pc').raw)

private theorem ReachesEff_unseal (onExit : ProcessOutcome → List Effect → Prop) (pc : BitVec 64)
    (P : SepProp) (post : BitVec 64 → SepProp) :
    ReachesEff onExit pc P post =
      ((P ∗ (∀ₛ pc', post pc' -∗ ExecAtEff onExit pc')) ⊢ ExecAtEff onExit pc) :=
  CoreGeneric.ReachesEff_eq_raw arm64EffArch onExit pc P.raw (fun pc' => (post pc').raw)

theorem effErased_execAt_to_execAtEff {onExit : ProcessOutcome → Prop} {pc : BitVec 64} :
    (effErased ∗ ExecAt onExit pc) ⊢ ExecAtEff (fun out _ => onExit out) pc :=
  CoreGeneric.effErased_execAt_to_execAtEff arm64ModelArch (Arm64.stepEffects Program.pureMem) rfl rfl

theorem execAtEff_to_execAt {onExit : ProcessOutcome → Prop} {pc : BitVec 64} :
    ExecAtEff (fun out _ => onExit out) pc ⊢ ExecAt onExit pc :=
  CoreGeneric.execAtEff_to_execAt arm64ModelArch (Arm64.stepEffects Program.pureMem) rfl rfl

/-- Exact equivalence between untracked `Reaches` and erased-effect `ReachesEff`. -/
theorem reaches_iff_reachesEff_erased {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp} :
    Reaches onExit pc P post ↔
      ReachesEff (fun out _ => onExit out) pc (effErased ∗ P) post :=
  CoreGeneric.reaches_iff_reachesEff_erased arm64ModelArch (Arm64.stepEffects Program.pureMem) rfl rfl

/-- Sealed single-step effect-channel transition specification. -/
def EffStep (Pdelta : List Effect → Prop) (Pdit : Bool → Prop) (ditNext : Bool → Bool)
    (Rpre Rpost : SepProp) : Prop :=
  CoreGeneric.EffStep Pdelta Pdit ditNext Rpre.raw Rpost.raw

private theorem EffStep_unseal (Pdelta : List Effect → Prop) (Pdit : Bool → Prop)
    (ditNext : Bool → Bool) (Rpre Rpost : SepProp) :
    EffStep Pdelta Pdit ditNext Rpre Rpost =
      ∃ fPre fPost : EffFrag,
        (Rpre ⊢ SepProp.ofU (ownEffFrag fPre)) ∧
        (SepProp.ofU (ownEffFrag fPost) ⊢ Rpost) ∧
        EffFragStep Pdelta Pdit ditNext fPre fPost :=
  CoreGeneric.EffStep_eq_raw Pdelta Pdit ditNext Rpre.raw Rpost.raw

/-- Sealed exit-time effect observation extracting a pure predicate `Pobs eff`. -/
def EffExitObs (Robs : SepProp) (Pobs : List Effect → Prop) : Prop :=
  CoreGeneric.EffExitObs Robs.raw Pobs

private theorem EffExitObs_unseal (Robs : SepProp) (Pobs : List Effect → Prop) :
    EffExitObs Robs Pobs =
      ∃ fObs : EffFrag,
        (Robs ⊢ SepProp.ofU (ownEffFrag fObs)) ∧
        EffExitObsRaw fObs Pobs :=
  CoreGeneric.EffExitObs_eq_raw Robs.raw Pobs

local macro "unseal_eff" : tactic =>
  `(tactic| simp +zetaDelta only [Entails_unseal, emp_toU, pure_toU, sepConj_toU, sepImp_toU,
    sepAnd_toU, sepOr_toU, sepExists_toU, sepForall_toU, pers_toU, bupd_toU, SepProp.toU_ofU,
    Dfrac.toIris_full, Dfrac.toIris_discarded, ownFragSep_toU, regsOwn_toU, tpidrOwn_toU,
    ptsTo_toU, ptsToUninit_toU, codeAt_toU, stdinStream_toU, stdoutStream_toU, stderrStream_toU,
    fsEntries_toU, fullStateWorldAt_toU, fullStateWorld_toU,
    effectsOwn_toU, effectsIgnored_toU, ctTraceOwn_toU, ctTraceIgnored_toU,
    syscallTraceOwn_toU, syscallTraceIgnored_toU, ditOwn_toU,
    memBoundCap_toU, memCredits_toU, memCreditsUnbounded_toU, memSpent_toU,
    ExecAtEff_toU, ReachesEff_unseal] at *)

namespace EffStep

theorem conseq {Pdelta1 Pdelta2 : List Effect → Prop} {Pdit1 Pdit2 : Bool → Prop}
    {ditNext : Bool → Bool} {Rpre1 Rpre2 Rpost1 Rpost2 : SepProp}
    (hpre : Rpre2 ⊢ Rpre1) (hpost : Rpost1 ⊢ Rpost2)
    (hpd : ∀ d, Pdelta2 d → Pdelta1 d) (hdit : ∀ d, Pdit1 d → Pdit2 d)
    (h : EffStep Pdelta1 Pdit1 ditNext Rpre1 Rpost1) :
    EffStep Pdelta2 Pdit2 ditNext Rpre2 Rpost2 :=
  CoreGeneric.EffStep.conseq hpre hpost hpd hdit h

/-- Raw-trace channel mode for `EffStep.ofChannels`. -/
inductive RawMode (Pdelta : List Effect → Prop) : SepProp → SepProp → Prop where
  | own (eff0 d0 : List Effect) (heq : ∀ d, Pdelta d → d = d0) :
      RawMode Pdelta (effectsOwn eff0) (effectsOwn (eff0 ++ d0))
  | ignored : RawMode Pdelta effectsIgnored effectsIgnored

/-- Constant-time trace channel mode for `EffStep.ofChannels`. -/
inductive CtMode (Pdelta : List Effect → Prop) : SepProp → SepProp → Prop where
  | own (ct0 ctD : List Effect) (hct : ∀ d, Pdelta d → ctTrace? d = some ctD) :
      CtMode Pdelta (ctTraceOwn ct0) (ctTraceOwn (ct0 ++ ctD))
  | ignored : CtMode Pdelta ctTraceIgnored ctTraceIgnored

/-- Syscall-trace channel mode for `EffStep.ofChannels`. -/
inductive SyscMode (Pdelta : List Effect → Prop) : SepProp → SepProp → Prop where
  | own (st0 stD : List SyscallEvent) (hsy : ∀ d, Pdelta d → syscallTrace d = stD) :
      SyscMode Pdelta (syscallTraceOwn st0) (syscallTraceOwn (st0 ++ stD))
  | ignored : SyscMode Pdelta syscallTraceIgnored syscallTraceIgnored
  | unchanged (hnil : ∀ d, Pdelta d → syscallTrace d = []) : SyscMode Pdelta emp emp

/-- Memory-access credit/spent channel mode for `EffStep.ofChannels`. -/
inductive MemMode (Pdelta : List Effect → Prop) : SepProp → SepProp → Prop where
  | spend (k : Nat) (hk : ∀ d, Pdelta d → memAccessBytes d = k) : MemMode Pdelta (memCredits k) (memSpent k)
  | spendLe (k : Nat) (hle : ∀ d, Pdelta d → memAccessBytes d ≤ k) : MemMode Pdelta (memCredits k) emp
  | unbounded : MemMode Pdelta memCreditsUnbounded memCreditsUnbounded
  | zero (hz : ∀ d, Pdelta d → memAccessBytes d = 0) : MemMode Pdelta emp emp

/-- `PSTATE.DIT` channel mode for `EffStep.ofChannels`. -/
inductive DitMode : (Bool → Prop) → (Bool → Bool) → SepProp → SepProp → Prop where
  | any : DitMode (fun _ => True) id emp emp
  | read (dq : Dfrac) (d : Bool) : DitMode (fun dit => dit = d) id (ditOwn dq d) (ditOwn dq d)
  | write (oldDit newDit : Bool) :
      DitMode (fun dit => dit = oldDit) (fun _ => newDit) (ditOwn .full oldDit) (ditOwn .full newDit)

theorem ofChannels {Pdelta : List Effect → Prop} {Pdit : Bool → Prop} {ditNext : Bool → Bool}
    {Rr1 Rr2 Rc1 Rc2 Rs1 Rs2 Rd1 Rd2 Rm1 Rm2 : SepProp}
    (hr : RawMode Pdelta Rr1 Rr2) (hc : CtMode Pdelta Rc1 Rc2) (hs : SyscMode Pdelta Rs1 Rs2)
    (hd : DitMode Pdit ditNext Rd1 Rd2) (hm : MemMode Pdelta Rm1 Rm2) :
    EffStep Pdelta Pdit ditNext (Rr1 ∗ Rc1 ∗ Rs1 ∗ Rd1 ∗ Rm1) (Rr2 ∗ Rc2 ∗ Rs2 ∗ Rd2 ∗ Rm2) := by
  have hr' : CoreGeneric.EffStep.RawMode Pdelta Rr1.raw Rr2.raw := by cases hr with | own e d h => exact .own e d h | ignored => exact .ignored
  have hc' : CoreGeneric.EffStep.CtMode Pdelta Rc1.raw Rc2.raw := by cases hc with | own c d h => exact .own c d h | ignored => exact .ignored
  have hs' : CoreGeneric.EffStep.SyscMode Pdelta Rs1.raw Rs2.raw := by cases hs with | own s d h => exact .own s d h | ignored => exact .ignored | unchanged h => exact .unchanged h
  have hd' : CoreGeneric.EffStep.DitMode Pdit ditNext Rd1.raw Rd2.raw := by cases hd with | any => exact .any | read dq d => exact .read dq d | write o n => exact .write o n
  have hm' : CoreGeneric.EffStep.MemMode Pdelta Rm1.raw Rm2.raw := by cases hm with | spend k h => exact .spend k h | spendLe k h => exact .spendLe k h | unbounded => exact .unbounded | zero h => exact .zero h
  exact CoreGeneric.EffStep.ofChannels hr' hc' hs' hd' hm'

theorem ct_spend {Pdelta : List Effect → Prop} {ct0 ctD : List Effect} {dq : Dfrac} {dit : Bool} {k : Nat}
    (hct : ∀ d, Pdelta d → ctTrace? d = some ctD) (hsy : ∀ d, Pdelta d → syscallTrace d = [])
    (hmem : ∀ d, Pdelta d → memAccessBytes d = k) :
    EffStep Pdelta (fun d => d = dit) id
      (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dq dit ∗ memCredits k)
      (effectsIgnored ∗ ctTraceOwn (ct0 ++ ctD) ∗ ditOwn dq dit ∗ memSpent k) :=
  CoreGeneric.EffStep.ct_spend hct hsy hmem
theorem ct_zero {Pdelta : List Effect → Prop} {ct0 ctD : List Effect} {dq : Dfrac} {dit : Bool}
    (hct : ∀ d, Pdelta d → ctTrace? d = some ctD) (hsy : ∀ d, Pdelta d → syscallTrace d = [])
    (hmem : ∀ d, Pdelta d → memAccessBytes d = 0) :
    EffStep Pdelta (fun d => d = dit) id
      (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dq dit)
      (effectsIgnored ∗ ctTraceOwn (ct0 ++ ctD) ∗ ditOwn dq dit) :=
  CoreGeneric.EffStep.ct_zero hct hsy hmem
theorem ct_unbounded {Pdelta : List Effect → Prop} {ct0 ctD : List Effect} {dq : Dfrac} {dit : Bool}
    (hct : ∀ d, Pdelta d → ctTrace? d = some ctD) (hsy : ∀ d, Pdelta d → syscallTrace d = []) :
    EffStep Pdelta (fun d => d = dit) id
      (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn dq dit ∗ memCreditsUnbounded)
      (effectsIgnored ∗ ctTraceOwn (ct0 ++ ctD) ∗ ditOwn dq dit ∗ memCreditsUnbounded) :=
  CoreGeneric.EffStep.ct_unbounded hct hsy
theorem ct_svc_spend {Pdelta : List Effect → Prop} {ct0 ctD : List Effect} {k : Nat}
    (hct : ∀ d, Pdelta d → ctTrace? d = some ctD) (hmem : ∀ d, Pdelta d → memAccessBytes d = k) :
    EffStep Pdelta (fun _ => True) id
      (effectsIgnored ∗ ctTraceOwn ct0 ∗ syscallTraceIgnored ∗ memCredits k)
      (effectsIgnored ∗ ctTraceOwn (ct0 ++ ctD) ∗ syscallTraceIgnored ∗ memSpent k) :=
  CoreGeneric.EffStep.ct_svc_spend hct hmem
theorem ct_svc_unbounded {Pdelta : List Effect → Prop} {ct0 ctD : List Effect}
    (hct : ∀ d, Pdelta d → ctTrace? d = some ctD) :
    EffStep Pdelta (fun _ => True) id
      (effectsIgnored ∗ ctTraceOwn ct0 ∗ syscallTraceIgnored ∗ memCreditsUnbounded)
      (effectsIgnored ∗ ctTraceOwn (ct0 ++ ctD) ∗ syscallTraceIgnored ∗ memCreditsUnbounded) :=
  CoreGeneric.EffStep.ct_svc_unbounded hct
theorem mem_spend {Pdelta : List Effect → Prop} {k : Nat}
    (hsy : ∀ d, Pdelta d → syscallTrace d = []) (hmem : ∀ d, Pdelta d → memAccessBytes d = k) :
    EffStep Pdelta (fun _ => True) id
      (effectsIgnored ∗ ctTraceIgnored ∗ memCredits k)
      (effectsIgnored ∗ ctTraceIgnored ∗ memSpent k) :=
  CoreGeneric.EffStep.mem_spend hsy hmem
theorem mem_zero {Pdelta : List Effect → Prop}
    (hsy : ∀ d, Pdelta d → syscallTrace d = []) (hmem : ∀ d, Pdelta d → memAccessBytes d = 0) :
    EffStep Pdelta (fun _ => True) id
      (effectsIgnored ∗ ctTraceIgnored) (effectsIgnored ∗ ctTraceIgnored) :=
  CoreGeneric.EffStep.mem_zero hsy hmem
theorem mem_svc_spend {Pdelta : List Effect → Prop} {k : Nat}
    (hmem : ∀ d, Pdelta d → memAccessBytes d = k) :
    EffStep Pdelta (fun _ => True) id
      (effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ memCredits k)
      (effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ memSpent k) :=
  CoreGeneric.EffStep.mem_svc_spend hmem
theorem sysc_unchanged {Pdelta : List Effect → Prop} (hsy : ∀ d, Pdelta d → syscallTrace d = []) :
    EffStep Pdelta (fun _ => True) id
      (effectsIgnored ∗ ctTraceIgnored ∗ memCreditsUnbounded)
      (effectsIgnored ∗ ctTraceIgnored ∗ memCreditsUnbounded) :=
  CoreGeneric.EffStep.sysc_unchanged hsy
theorem sysc_svc {Pdelta : List Effect → Prop} {st0 stD : List SyscallEvent}
    (hsy : ∀ d, Pdelta d → syscallTrace d = stD) :
    EffStep Pdelta (fun _ => True) id
      (effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceOwn st0 ∗ memCreditsUnbounded)
      (effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceOwn (st0 ++ stD) ∗ memCreditsUnbounded) :=
  CoreGeneric.EffStep.sysc_svc hsy
theorem dit_write_ct {Pdelta : List Effect → Prop} {ct0 ctD : List Effect} {oldDit newDit : Bool}
    (hct : ∀ d, Pdelta d → ctTrace? d = some ctD) (hsy : ∀ d, Pdelta d → syscallTrace d = [])
    (hmem : ∀ d, Pdelta d → memAccessBytes d = 0) :
    EffStep Pdelta (fun d => d = oldDit) (fun _ => newDit)
      (effectsIgnored ∗ ctTraceOwn ct0 ∗ ditOwn .full oldDit)
      (effectsIgnored ∗ ctTraceOwn (ct0 ++ ctD) ∗ ditOwn .full newDit) :=
  CoreGeneric.EffStep.dit_write_ct hct hsy hmem
theorem dit_write_ignored {Pdelta : List Effect → Prop} {oldDit newDit : Bool}
    (hsy : ∀ d, Pdelta d → syscallTrace d = []) (hmem : ∀ d, Pdelta d → memAccessBytes d = 0) :
    EffStep Pdelta (fun d => d = oldDit) (fun _ => newDit)
      (effectsIgnored ∗ ctTraceIgnored ∗ ditOwn .full oldDit)
      (effectsIgnored ∗ ctTraceIgnored ∗ ditOwn .full newDit) :=
  CoreGeneric.EffStep.dit_write_ignored hsy hmem

end EffStep

namespace EffExitObs
theorem emp : EffExitObs AtomSep.emp (fun _ => True) := CoreGeneric.EffExitObs.emp
theorem raw (eff : List Effect) : EffExitObs (effectsOwn eff) (fun e => e = eff) := CoreGeneric.EffExitObs.raw eff
theorem ct (ct : List Effect) : EffExitObs (ctTraceOwn ct) (fun e => ctTrace? e = some ct) := CoreGeneric.EffExitObs.ct ct
theorem sysc (st : List SyscallEvent) : EffExitObs (syscallTraceOwn st) (fun e => syscallTrace e = st) := CoreGeneric.EffExitObs.sysc st
theorem memBound (B : Nat) : EffExitObs (memBoundCap B) (fun e => memAccessBytes e ≤ B) := CoreGeneric.EffExitObs.memBound B
theorem memBoundCredits (B r : Nat) : EffExitObs (memBoundCap B ∗ memCredits r) (fun e => memAccessBytes e + r ≤ B) := CoreGeneric.EffExitObs.memBoundCredits B r
theorem memSpent (k : Nat) : EffExitObs (AtomSep.memSpent k) (fun e => k ≤ memAccessBytes e) := CoreGeneric.EffExitObs.memSpent k
theorem sep {R1 R2 : SepProp} {P1 P2 : List Effect → Prop} (h1 : EffExitObs R1 P1) (h2 : EffExitObs R2 P2) :
    EffExitObs (R1 ∗ R2) (fun e => P1 e ∧ P2 e) := CoreGeneric.EffExitObs.sep h1 h2
theorem conseq {R1 R2 : SepProp} {P1 P2 : List Effect → Prop} (hR : R2 ⊢ R1) (hP : ∀ e, P1 e → P2 e) (h : EffExitObs R1 P1) :
    EffExitObs R2 P2 := CoreGeneric.EffExitObs.conseq hR hP h
theorem memExact (B : Nat) : EffExitObs (memBoundCap B ∗ AtomSep.memSpent B) (fun e => memAccessBytes e = B) := CoreGeneric.EffExitObs.memExact B
end EffExitObs

private theorem cont_spec_at_eff {onExit : ProcessOutcome → List Effect → Prop}
    {nextPc : BitVec 64} {Q : SepProp} :
    (∀ₛ pc', (⌜pc' = nextPc⌝ ∗ Q) -∗ ExecAtEff onExit pc') ⊢ (Q -∗ ExecAtEff onExit nextPc) :=
  CoreGeneric.cont_spec_at_eff (A := arm64EffArch)

namespace ExecAtEff

theorem bupd {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64} :
    (|==> ExecAtEff onExit pc) ⊢ ExecAtEff onExit pc := CoreGeneric.ExecAtEff.bupd (A := arm64EffArch)
/-- Materialize `ptsToUninit addr len` into `ptsTo addr .full bs` (for some `bs` of length `len`)
    on demand under `ExecAtEff`. -/
theorem materialize_uninit {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {P : SepProp} (addr : BitVec 64) (len : Nat)
    (h : ∀ bs : List (BitVec 8), bs.length = len → (ptsTo addr .full bs ∗ P) ⊢ ExecAtEff onExit pc) :
    (ptsToUninit addr len ∗ P) ⊢ ExecAtEff onExit pc := by
  unseal_eff
  exact execAtEffRaw_materialize_uninit addr len h
theorem bupd_left {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {P Q : SepProp} (hupd : P ⊢ |==> Q) (hexec : Q ⊢ ExecAtEff onExit pc) : P ⊢ ExecAtEff onExit pc :=
  CoreGeneric.ExecAtEff.bupd_left (A := arm64EffArch) hupd hexec
theorem mono {onExit1 onExit2 : ProcessOutcome → List Effect → Prop}
    (himp : ∀ out tr, onExit1 out tr → onExit2 out tr) (pc : BitVec 64) :
    ExecAtEff onExit1 pc ⊢ ExecAtEff onExit2 pc := CoreGeneric.ExecAtEff.mono (A := arm64EffArch) himp pc
theorem pure_left {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {φ : Prop} {P : SepProp} (h : φ → (P ⊢ ExecAtEff onExit pc)) : (⌜φ⌝ ∗ P) ⊢ ExecAtEff onExit pc :=
  CoreGeneric.ExecAtEff.pure_left (A := arm64EffArch) h
theorem exists_left {α : Sort _} {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {Φ : α → SepProp} (h : ∀ x, Φ x ⊢ ExecAtEff onExit pc) : (∃ₛ x, Φ x) ⊢ ExecAtEff onExit pc :=
  CoreGeneric.ExecAtEff.exists_left (A := arm64EffArch) h
theorem frame_drop {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {P : SepProp} (R : SepProp) (h : P ⊢ ExecAtEff onExit pc) : (P ∗ R) ⊢ ExecAtEff onExit pc :=
  CoreGeneric.ExecAtEff.frame_drop (A := arm64EffArch) R.raw h

/-- General traced `SYS_exit` (`93`) and `SYS_exit_group` (`94`) using any `EffExitObs Robs Pobs`,
    appending `[.pc pc, .svcObs rb.x8 [rb.x0], .syscall (.exit rb.x0)]` to the final effect trace. -/
theorem step_sys_exit_obs {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {Robs : SepProp} {Pobs : List Effect → Prop}
    {outBytes errBytes : List (BitVec 8)} {dq : Dfrac} {entries : FsPath → Option FsEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_EXIT ∨ rb.x8 = SYS_EXIT_GROUP)
    (hobs : EffExitObs Robs Pobs)
    (hexit : ∀ eff (fs : FsState), Pobs eff → fs.entries = entries →
      onExit { exitCode := rb.x0 &&& 0xff#64, signal := none, stdout := outBytes, stderr := errBytes, fs := fs }
        (eff ++ [.pc pc, .svcObs rb.x8 [rb.x0], .syscall (.exit (rb.x0 &&& 0xff#64))])) :
    (codeAt pc (leBytes32 svc0InstrWord) ∗
     Robs ∗
     regsOwn rb ∗
     stdoutStream outBytes ∗
     stderrStream errBytes ∗
     fsEntries dq entries) ⊢ ExecAtEff onExit pc := by
  rw [EffExitObs_unseal] at hobs
  rcases hobs with ⟨fObs, hfObs, hraw⟩
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ hfObs)) ?_
  unseal_eff
  exact AtomSep.step_sys_exit_eff_obs halign hnr hraw (fun fs eff hfs hp => hexit eff fs hp hfs)

/-- Backward-compatible traced `SYS_exit`/`SYS_exit_group` directly over `effectsOwn eff`. -/
theorem step_sys_exit {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {eff : List Effect}
    {outBytes errBytes : List (BitVec 8)} {dq : Dfrac} {entries : FsPath → Option FsEntry}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_EXIT ∨ rb.x8 = SYS_EXIT_GROUP)
    (hexit : ∀ fs : FsState, fs.entries = entries →
      onExit { exitCode := rb.x0 &&& 0xff#64, signal := none, stdout := outBytes, stderr := errBytes, fs := fs }
        (eff ++ [.pc pc, .svcObs rb.x8 [rb.x0], .syscall (.exit (rb.x0 &&& 0xff#64))])) :
    (codeAt pc (leBytes32 svc0InstrWord) ∗
     effectsOwn eff ∗
     regsOwn rb ∗
     stdoutStream outBytes ∗
     stderrStream errBytes ∗
     fsEntries dq entries) ⊢ ExecAtEff onExit pc :=
  step_sys_exit_obs halign hnr (EffExitObs.raw eff) (fun _ fs heq hfs => heq ▸ hexit fs hfs)

end ExecAtEff

namespace ReachesEff

theorem iff_execAtEff {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp} :
    ReachesEff onExit pc P post ↔ ((P ∗ (∀ₛ pc', post pc' -∗ ExecAtEff onExit pc')) ⊢ ExecAtEff onExit pc) :=
  CoreGeneric.ReachesEff.iff_execAtEff (A := arm64EffArch)
theorem of_exec {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp} (h : P ⊢ ExecAtEff onExit pc) : ReachesEff onExit pc P post :=
  CoreGeneric.ReachesEff.of_exec (A := arm64EffArch) h
theorem to_exec {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp}
    (hr : ReachesEff onExit pc P post) (hcont : ∀ pc', post pc' ⊢ ExecAtEff onExit pc') : P ⊢ ExecAtEff onExit pc :=
  CoreGeneric.ReachesEff.to_exec (A := arm64EffArch) hr hcont
theorem refl {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64} {P : SepProp} :
    ReachesEff onExit pc P (fun pc' => ⌜pc' = pc⌝ ∗ P) := CoreGeneric.ReachesEff.refl (A := arm64EffArch)
theorem conseq {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {P P' : SepProp} {post post' : BitVec 64 → SepProp}
    (hpre : P' ⊢ P) (hr : ReachesEff onExit pc P post) (hpost : ∀ pc', post pc' ⊢ post' pc') :
    ReachesEff onExit pc P' post' := CoreGeneric.ReachesEff.conseq (A := arm64EffArch) hpre hr hpost
theorem frame {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp} (R : SepProp) (hr : ReachesEff onExit pc P post) :
    ReachesEff onExit pc (P ∗ R) (fun pc' => post pc' ∗ R) := CoreGeneric.ReachesEff.frame (A := arm64EffArch) R.raw hr
theorem frame_l {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp} (R : SepProp) (hr : ReachesEff onExit pc P post) :
    ReachesEff onExit pc (R ∗ P) (fun pc' => R ∗ post pc') := CoreGeneric.ReachesEff.frame_l (A := arm64EffArch) R.raw hr
theorem bind {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {P : SepProp} {mid post : BitVec 64 → SepProp}
    (h1 : ReachesEff onExit pc P mid) (h2 : ∀ pc', ReachesEff onExit pc' (mid pc') post) :
    ReachesEff onExit pc P post := CoreGeneric.ReachesEff.bind (A := arm64EffArch) h1 h2
theorem bind_at {onExit : ProcessOutcome → List Effect → Prop} {pc pc1 : BitVec 64}
    {P Q : SepProp} {post : BitVec 64 → SepProp}
    (h1 : ReachesEff onExit pc P (fun pc' => ⌜pc' = pc1⌝ ∗ Q)) (h2 : ReachesEff onExit pc1 Q post) :
    ReachesEff onExit pc P post := CoreGeneric.ReachesEff.bind_at (A := arm64EffArch) h1 h2
theorem pure_left {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {φ : Prop} {P : SepProp} {post : BitVec 64 → SepProp}
    (h : φ → ReachesEff onExit pc P post) : ReachesEff onExit pc (⌜φ⌝ ∗ P) post :=
  CoreGeneric.ReachesEff.pure_left (A := arm64EffArch) h
theorem exists_left {α : Sort _} {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {Φ : α → SepProp} {post : BitVec 64 → SepProp}
    (h : ∀ x, ReachesEff onExit pc (Φ x) post) : ReachesEff onExit pc (∃ₛ x, Φ x) post :=
  CoreGeneric.ReachesEff.exists_left (A := arm64EffArch) h
theorem bupd_left {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {P Q : SepProp} {post : BitVec 64 → SepProp}
    (hupd : P ⊢ |==> Q) (hr : ReachesEff onExit pc Q post) : ReachesEff onExit pc P post :=
  CoreGeneric.ReachesEff.bupd_left (A := arm64EffArch) hupd hr

/-- Generalized traced `MSR DIT, #<imm4>` (`Instr.msrDitImm imm4`) step over any `EffStep`. -/
theorem step_msr_dit_imm_eff {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {word : BitVec 32} {imm4 : BitVec 4}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {Rpre Rpost : SepProp}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.msrDitImm imm4))
    (heff : EffStep Pdelta Pdit (fun _ => imm4.getLsbD 0) Rpre Rpost)
    (hpd : Pdelta [.pc pc]) :
    ReachesEff onExit pc
      (codeAt pc (leBytes32 word) ∗ Rpre)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ Rpost) := by
  rw [EffStep_unseal] at heff
  rcases heff with ⟨fPre, fPost, h1, h2, hstep⟩
  rw [ReachesEff_unseal]
  rw [sepConj_assoc]
  refine Entails.trans
    (sepConj_mono_right _ (sepConj_mono h1 (Entails.trans cont_spec_at_eff
      (sepImp_intro (Entails.trans (sepConj_mono_right _ h2) (sepImp_elim Entails.rfl)))))) ?_
  unseal_eff
  exact AtomSep.step_msr_dit_imm_eff_frag halign hdec hstep hpd

/-- Generalized traced pure/branching register-only instruction step over any `EffStep`. -/
theorem step_pure_instr_eff {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {Rpre Rpost : SepProp}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heff : EffStep Pdelta Pdit id Rpre Rpost)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      Pdit s.dit →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      Pdelta (.pc pc :: instEffects s s' inst) ∧
      s'.mem = s.mem ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails ∧
      s'.dit = s.dit)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    ReachesEff onExit pc
      (codeAt pc (leBytes32 word) ∗ Rpre ∗ regsOwn rb)
      (fun pc' => ⌜pc' = nextPc⌝ ∗ (Rpost ∗ regsOwn rb')) := by
  rw [EffStep_unseal] at heff
  rcases heff with ⟨fPre, fPost, h1, h2, hstep⟩
  rw [ReachesEff_unseal]
  rw [sepConj_assoc, sepConj_assoc]
  refine Entails.trans
    (sepConj_mono_right _ (sepConj_mono h1 (sepConj_mono_right _
      (Entails.trans cont_spec_at_eff
        (sepImp_intro (Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ h2))
          (sepImp_elim Entails.rfl))))))) ?_
  unseal_eff
  exact AtomSep.step_pure_instr_eff_frag halign hdec hstep heval h_not_svc

/-- Value observed in destination register `rt` after writing `v` via `MRS`. -/
def mrsWriteVal (rt : Reg) (v : BitVec 64) : BitVec 64 :=
  match rt with
  | .xzr => 0#64
  | .gpr idx => if idx == 31#5 then 0#64 else v
  | .sp => v

/-- Generalized traced `MRS Xt, TPIDR_EL0` step over `tpidrOwn dqTp tp` and any `EffStep`. -/
theorem step_mrs_tpidr_eff {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {word : BitVec 32} {rt : Reg} {rb : MachineRegs}
    {dqTp : Dfrac} {tp : BitVec 64}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {Rpre Rpost : SepProp}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.sysReg true 0x5e82#15 rt))
    (heff : EffStep Pdelta Pdit id Rpre Rpost)
    (hpd : ∀ d, Pdit d →
      Pdelta [.pc pc, .nonDit [tp]]) :
    let rb' := rb.writeReg64 rt tp
    ReachesEff onExit pc
      (codeAt pc (leBytes32 word) ∗ Rpre ∗ (regsOwn rb ∗ tpidrOwn dqTp tp))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ (Rpost ∗ (regsOwn rb' ∗ tpidrOwn dqTp tp))) := by
  intro rb'
  rw [EffStep_unseal] at heff
  rcases heff with ⟨fPre, fPost, h1, h2, hstep⟩
  rw [ReachesEff_unseal]
  rw [sepConj_assoc, sepConj_assoc]
  refine Entails.trans
    (sepConj_mono_right _ (sepConj_mono h1 (sepConj_mono_right _
      (Entails.trans cont_spec_at_eff
        (sepImp_intro (Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ h2))
          (sepImp_elim Entails.rfl))))))) ?_
  unseal_eff
  exact AtomSep.step_mrs_tpidr_eff_frag halign hdec hstep hpd

/-- Generalized traced memory load instruction step over `ptsTo ea dq bs` and any `EffStep`. -/
theorem step_mem_read_eff {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dq : Dfrac} {bs : List (BitVec 8)}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {Rpre Rpost : SepProp}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heff : EffStep Pdelta Pdit id Rpre Rpost)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      Pdit s.dit →
      s.mem.canRead ea bs.length = true →
      s.mem.readBytes ea bs.length = bs →
      (∀ (i : Nat) (hi : i < bs.length), s.mem.read8 (ea + BitVec.ofNat 64 i) = bs[i]'hi) →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      Pdelta (.pc pc :: instEffects s s' inst) ∧
      s'.mem = s.mem ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails ∧
      s'.dit = s.dit)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    ReachesEff onExit pc
      (codeAt pc (leBytes32 word) ∗ Rpre ∗ (regsOwn rb ∗ ptsTo ea dq bs))
      (fun pc' => ⌜pc' = nextPc⌝ ∗ (Rpost ∗ (regsOwn rb' ∗ ptsTo ea dq bs))) := by
  rw [EffStep_unseal] at heff
  rcases heff with ⟨fPre, fPost, h1, h2, hstep⟩
  rw [ReachesEff_unseal]
  rw [sepConj_assoc, sepConj_assoc]
  refine Entails.trans
    (sepConj_mono_right _ (sepConj_mono h1 (sepConj_mono_right _
      (Entails.trans cont_spec_at_eff
        (sepImp_intro (Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ h2))
          (sepImp_elim Entails.rfl))))))) ?_
  unseal_eff
  exact AtomSep.step_mem_read_eff_frag halign hdec hstep heval h_not_svc

/-- Generalized traced pair-load instruction step over two adjacent byte ranges with independent
    fractional permissions `dq1` and `dq2`, over any `EffStep`. -/
theorem step_mem_read_pair_eff {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dq1 dq2 : Dfrac} {bs1 bs2 : List (BitVec 8)}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {Rpre Rpost : SepProp}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heff : EffStep Pdelta Pdit id Rpre Rpost)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      Pdit s.dit →
      s.mem.canRead ea (bs1 ++ bs2).length = true →
      s.mem.readBytes ea (bs1 ++ bs2).length = bs1 ++ bs2 →
      (∀ (i : Nat) (hi : i < (bs1 ++ bs2).length),
        s.mem.read8 (ea + BitVec.ofNat 64 i) = (bs1 ++ bs2)[i]'hi) →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      Pdelta (.pc pc :: instEffects s s' inst) ∧
      s'.mem = s.mem ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails ∧
      s'.dit = s.dit)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    ReachesEff onExit pc
      (codeAt pc (leBytes32 word) ∗ Rpre ∗ (regsOwn rb ∗ ptsTo ea dq1 bs1 ∗
        ptsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2))
      (fun pc' => ⌜pc' = nextPc⌝ ∗ (Rpost ∗ (regsOwn rb' ∗ ptsTo ea dq1 bs1 ∗
        ptsTo (ea + BitVec.ofNat 64 bs1.length) dq2 bs2))) := by
  rw [EffStep_unseal] at heff
  rcases heff with ⟨fPre, fPost, h1, h2, hstep⟩
  rw [ReachesEff_unseal]
  rw [sepConj_assoc, sepConj_assoc]
  refine Entails.trans
    (sepConj_mono_right _ (sepConj_mono h1 (sepConj_mono_right _
      (Entails.trans cont_spec_at_eff
        (sepImp_intro (Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ h2))
          (sepImp_elim Entails.rfl))))))) ?_
  unseal_eff
  exact AtomSep.step_mem_read_pair_eff_frag halign hdec hstep heval h_not_svc

/-- Generalized traced quad-load instruction step over four adjacent byte ranges with independent
    fractional permissions `dq0`..`dq3`, over any `EffStep`. -/
theorem step_mem_read_quad_eff {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {dq0 dq1 dq2 dq3 : Dfrac} {bs0 bs1 bs2 bs3 : List (BitVec 8)}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {Rpre Rpost : SepProp}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heff : EffStep Pdelta Pdit id Rpre Rpost)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      Pdit s.dit →
      s.mem.canRead ea (bs0 ++ bs1 ++ bs2 ++ bs3).length = true →
      s.mem.readBytes ea (bs0 ++ bs1 ++ bs2 ++ bs3).length = bs0 ++ bs1 ++ bs2 ++ bs3 →
      (∀ (i : Nat) (hi : i < (bs0 ++ bs1 ++ bs2 ++ bs3).length),
        s.mem.read8 (ea + BitVec.ofNat 64 i) = (bs0 ++ bs1 ++ bs2 ++ bs3)[i]'hi) →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      Pdelta (.pc pc :: instEffects s s' inst) ∧
      s'.mem = s.mem ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails ∧
      s'.dit = s.dit)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    ReachesEff onExit pc
      (codeAt pc (leBytes32 word) ∗ Rpre ∗ (regsOwn rb ∗ ptsTo ea dq0 bs0 ∗
        ptsTo (ea + BitVec.ofNat 64 bs0.length) dq1 bs1 ∗
        ptsTo (ea + BitVec.ofNat 64 (bs0.length + bs1.length)) dq2 bs2 ∗
        ptsTo (ea + BitVec.ofNat 64 (bs0.length + bs1.length + bs2.length)) dq3 bs3))
      (fun pc' => ⌜pc' = nextPc⌝ ∗ (Rpost ∗ (regsOwn rb' ∗ ptsTo ea dq0 bs0 ∗
        ptsTo (ea + BitVec.ofNat 64 bs0.length) dq1 bs1 ∗
        ptsTo (ea + BitVec.ofNat 64 (bs0.length + bs1.length)) dq2 bs2 ∗
        ptsTo (ea + BitVec.ofNat 64 (bs0.length + bs1.length + bs2.length)) dq3 bs3))) := by
  rw [EffStep_unseal] at heff
  rcases heff with ⟨fPre, fPost, h1, h2, hstep⟩
  rw [ReachesEff_unseal]
  rw [sepConj_assoc, sepConj_assoc]
  refine Entails.trans
    (sepConj_mono_right _ (sepConj_mono h1 (sepConj_mono_right _
      (Entails.trans cont_spec_at_eff
        (sepImp_intro (Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ h2))
          (sepImp_elim Entails.rfl))))))) ?_
  unseal_eff
  exact AtomSep.step_mem_read_quad_eff_frag halign hdec hstep heval h_not_svc

/-- Generalized traced memory store instruction step initializing uninitialized writable bytes
    `ptsToUninit ea newBs.length` into `ptsTo ea .full newBs`, over any `EffStep`. -/
theorem step_mem_write_uninit_eff {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {newBs : List (BitVec 8)}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {Rpre Rpost : SepProp}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (heff : EffStep Pdelta Pdit id Rpre Rpost)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      Pdit s.dit →
      s.mem.canWrite ea newBs.length = true →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      Pdelta (.pc pc :: instEffects s s' inst) ∧
      s'.mem = s.mem.writeBytes ea newBs ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails ∧
      s'.dit = s.dit)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    ReachesEff onExit pc
      (codeAt pc (leBytes32 word) ∗ Rpre ∗ (regsOwn rb ∗ ptsToUninit ea newBs.length))
      (fun pc' => ⌜pc' = nextPc⌝ ∗ (Rpost ∗ (regsOwn rb' ∗ ptsTo ea .full newBs))) := by
  rw [EffStep_unseal] at heff
  rcases heff with ⟨fPre, fPost, h1, h2, hstep⟩
  rw [ReachesEff_unseal]
  rw [sepConj_assoc, sepConj_assoc]
  refine Entails.trans
    (sepConj_mono_right _ (sepConj_mono h1 (sepConj_mono_right _
      (Entails.trans cont_spec_at_eff
        (sepImp_intro (Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ h2))
          (sepImp_elim Entails.rfl))))))) ?_
  unseal_eff
  exact AtomSep.step_mem_write_uninit_eff_frag halign hdec hstep heval h_not_svc

/-- Generalized traced memory store instruction step overwriting initialized writable bytes
    `ptsTo ea .full oldBs` over any `EffStep`. -/
theorem step_mem_write_eff {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {oldBs newBs : List (BitVec 8)}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {Rpre Rpost : SepProp}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hlen : oldBs.length = newBs.length)
    (heff : EffStep Pdelta Pdit id Rpre Rpost)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      Pdit s.dit →
      s.mem.canWrite ea newBs.length = true →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      Pdelta (.pc pc :: instEffects s s' inst) ∧
      s'.mem = s.mem.writeBytes ea newBs ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails ∧
      s'.dit = s.dit)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    ReachesEff onExit pc
      (codeAt pc (leBytes32 word) ∗ Rpre ∗ (regsOwn rb ∗ ptsTo ea .full oldBs))
      (fun pc' => ⌜pc' = nextPc⌝ ∗ (Rpost ∗ (regsOwn rb' ∗ ptsTo ea .full newBs))) := by
  rw [EffStep_unseal] at heff
  rcases heff with ⟨fPre, fPost, h1, h2, hstep⟩
  rw [ReachesEff_unseal]
  rw [sepConj_assoc, sepConj_assoc]
  refine Entails.trans
    (sepConj_mono_right _ (sepConj_mono h1 (sepConj_mono_right _
      (Entails.trans cont_spec_at_eff
        (sepImp_intro (Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ h2))
          (sepImp_elim Entails.rfl))))))) ?_
  unseal_eff
  exact AtomSep.step_mem_write_eff_frag halign hdec hlen hstep heval h_not_svc

/-- Generalized traced atomic read-modify-write instruction step (`CAS*`, `SWP*`, `LD<op>*`,
    `ST<op>*`) over `ptsTo ea .full oldBs` and any `EffStep`. -/
theorem step_mem_rmw_ptsTo_eff {onExit : ProcessOutcome → List Effect → Prop}
    {pc nextPc ea : BitVec 64} {word : BitVec 32} {inst : Instr} {rb rb' : MachineRegs}
    {oldBs newBs : List (BitVec 8)}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {Rpre Rpost : SepProp}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some inst)
    (hlen : oldBs.length = newBs.length)
    (heff : EffStep Pdelta Pdit id Rpre Rpost)
    (heval : ∀ s : State, s.status = .Running → s.pc = pc → MachineRegs.ofState s = rb →
      Pdit s.dit →
      s.mem.canRead ea oldBs.length = true →
      s.mem.canWrite ea oldBs.length = true →
      (∀ (i : Nat) (hi : i < oldBs.length), s.mem.read8 (ea + BitVec.ofNat 64 i) = oldBs[i]'hi) →
      let s' := execInstPure inst s
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      Pdelta (.pc pc :: instEffects s s' inst) ∧
      ((s'.mem = s.mem ∧ newBs = oldBs) ∨ s'.mem = s.mem.writeBytes ea newBs) ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.brkStart = s.brkStart ∧
      s'.brk = s.brk ∧
      s'.physMemAvail = s.physMemAvail ∧
      s'.fs = s.fs ∧
      s'.trace = s.trace ∧
      s'.sigActions = s.sigActions ∧
      s'.sigAltStack = s.sigAltStack ∧
      s'.sigMask = s.sigMask ∧
      s'.sigPending = s.sigPending ∧
      s'.exclFails = s.exclFails ∧
      s'.dit = s.dit)
    (h_not_svc : inst ≠ .system false 0#16 := by intro h; cases h) :
    ReachesEff onExit pc
      (codeAt pc (leBytes32 word) ∗ Rpre ∗ (regsOwn rb ∗ ptsTo ea .full oldBs))
      (fun pc' => ⌜pc' = nextPc⌝ ∗ (Rpost ∗ (regsOwn rb' ∗ ptsTo ea .full newBs))) := by
  rw [EffStep_unseal] at heff
  rcases heff with ⟨fPre, fPost, h1, h2, hstep⟩
  rw [ReachesEff_unseal]
  rw [sepConj_assoc, sepConj_assoc]
  refine Entails.trans
    (sepConj_mono_right _ (sepConj_mono h1 (sepConj_mono_right _
      (Entails.trans cont_spec_at_eff
        (sepImp_intro (Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ h2))
          (sepImp_elim Entails.rfl))))))) ?_
  unseal_eff
  exact AtomSep.step_mem_rmw_ptsTo_eff_frag halign hdec hlen hstep heval h_not_svc

/-- Generalized traced `STXR*` / `STLXR*` step on uninitialized writable memory
    `ptsToUninit ea sz.bytes` with persistent `exclFuel k`, with separate `EffStep` transitions for
    commit (`.memWrite ea sz.bytes`) and spurious failure (`.memWrite ea 0`). -/
theorem step_stxr_uninit_eff {onExit : ProcessOutcome → List Effect → Prop}
    {pc ea : BitVec 64} {word : BitVec 32}
    {sz : MemWidth} {rel : Bool} {rs rn rt : Reg}
    {rb : MachineRegs} {newBs : List (BitVec 8)} {k : Nat}
    {PdeltaOk PdeltaFail : List Effect → Prop} {Pdit : Bool → Prop}
    {Rpre RpostOk RpostFail : SepProp}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.stxr sz rel rs rn rt))
    (hea : rb.readReg64 rn = ea)
    (hsp : (match rn with | .sp => rb.spAligned | _ => true) = true)
    (hal : sz.isAligned ea = true)
    (hlen_new : newBs.length = sz.bytes)
    (hwrite : ∀ m : Memory, m.writeSized sz ea (rb.readReg64 rt) = m.writeBytes ea newBs)
    (heffOk : EffStep PdeltaOk Pdit id Rpre RpostOk)
    (heffFail : EffStep PdeltaFail Pdit id Rpre RpostFail)
    (hpdOk : ∀ d, Pdit d →
      if d then PdeltaOk [.pc pc, .memWrite ea sz.bytes]
      else ∀ vals : List (BitVec 64), PdeltaOk [.pc pc, .memWrite ea sz.bytes, .nonDit vals])
    (hpdFail : ∀ d, Pdit d →
      if d then PdeltaFail [.pc pc, .memWrite ea 0]
      else ∀ vals : List (BitVec 64), PdeltaFail [.pc pc, .memWrite ea 0, .nonDit vals]) :
    ReachesEff onExit pc
      (codeAt pc (leBytes32 word) ∗ Rpre ∗ (regsOwn rb ∗ ptsToUninit ea sz.bytes ∗ exclFuel k))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        ((RpostOk ∗ (regsOwn (rb.writeReg .W32 rs 0#64) ∗ ptsTo ea .full newBs ∗ exclFuel k)) ∨ₛ
         (RpostFail ∗ (⌜0 < k⌝ ∗ regsOwn (rb.writeReg .W32 rs 1#64) ∗
           ptsToUninit ea sz.bytes ∗ exclFuel (k - 1))))) := by
  rw [EffStep_unseal] at heffOk heffFail
  rcases heffOk with ⟨fPreOk, fPostOk, h1Ok, h2Ok, hstepOk⟩
  rcases heffFail with ⟨fPreFail, fPostFail, h1Fail, h2Fail, hstepFail⟩
  rw [ReachesEff_unseal]
  rw [sepConj_assoc, sepConj_assoc]
  have hpost :
      ((SepProp.ofU (ownEffFrag fPostOk) ∗
          (regsOwn (rb.writeReg .W32 rs 0#64) ∗ ptsTo ea .full newBs ∗ exclFuel k)) ∨ₛ
       (SepProp.ofU (ownEffFrag fPostFail) ∗
          (⌜0 < k⌝ ∗ regsOwn (rb.writeReg .W32 rs 1#64) ∗
            ptsToUninit ea sz.bytes ∗ exclFuel (k - 1)))) ⊢
      ((RpostOk ∗ (regsOwn (rb.writeReg .W32 rs 0#64) ∗ ptsTo ea .full newBs ∗ exclFuel k)) ∨ₛ
       (RpostFail ∗ (⌜0 < k⌝ ∗ regsOwn (rb.writeReg .W32 rs 1#64) ∗
         ptsToUninit ea sz.bytes ∗ exclFuel (k - 1)))) :=
    sepOr_elim
      (Entails.trans (sepConj_mono_left _ h2Ok) (sepOr_intro_left _ _))
      (Entails.trans (sepConj_mono_left _ h2Fail) (sepOr_intro_right _ _))
  refine Entails.trans
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (Entails.trans cont_spec_at_eff
        (sepImp_intro (Entails.trans (sepConj_mono_right _ hpost) (sepImp_elim Entails.rfl))))))) ?_
  unseal_eff
  simp only [exclFuel_toU]
  exact AtomSep.step_stxr_uninit_eff_frag halign hdec hea hsp hal hlen_new hwrite
    h1Ok hstepOk h1Fail hstepFail hpdOk hpdFail

/-- Generalized traced `STXR*` / `STLXR*` step on initialized writable memory
    `ptsTo ea .full oldBs` (`oldBs.length = sz.bytes`) with persistent `exclFuel k`, with separate
    `EffStep` transitions for commit (`.memWrite ea sz.bytes`) and spurious failure
    (`.memWrite ea 0`). -/
theorem step_stxr_ptsTo_eff {onExit : ProcessOutcome → List Effect → Prop}
    {pc ea : BitVec 64} {word : BitVec 32}
    {sz : MemWidth} {rel : Bool} {rs rn rt : Reg}
    {rb : MachineRegs} {oldBs newBs : List (BitVec 8)} {k : Nat}
    {PdeltaOk PdeltaFail : List Effect → Prop} {Pdit : Bool → Prop}
    {Rpre RpostOk RpostFail : SepProp}
    (halign : pc.toNat % 4 = 0)
    (hdec : Arm64.decode word = some (.stxr sz rel rs rn rt))
    (hea : rb.readReg64 rn = ea)
    (hsp : (match rn with | .sp => rb.spAligned | _ => true) = true)
    (hal : sz.isAligned ea = true)
    (hlen_old : oldBs.length = sz.bytes)
    (hlen_new : newBs.length = sz.bytes)
    (hwrite : ∀ m : Memory, m.writeSized sz ea (rb.readReg64 rt) = m.writeBytes ea newBs)
    (heffOk : EffStep PdeltaOk Pdit id Rpre RpostOk)
    (heffFail : EffStep PdeltaFail Pdit id Rpre RpostFail)
    (hpdOk : ∀ d, Pdit d →
      if d then PdeltaOk [.pc pc, .memWrite ea sz.bytes]
      else ∀ vals : List (BitVec 64), PdeltaOk [.pc pc, .memWrite ea sz.bytes, .nonDit vals])
    (hpdFail : ∀ d, Pdit d →
      if d then PdeltaFail [.pc pc, .memWrite ea 0]
      else ∀ vals : List (BitVec 64), PdeltaFail [.pc pc, .memWrite ea 0, .nonDit vals]) :
    ReachesEff onExit pc
      (codeAt pc (leBytes32 word) ∗ Rpre ∗ (regsOwn rb ∗ ptsTo ea .full oldBs ∗ exclFuel k))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        ((RpostOk ∗ (regsOwn (rb.writeReg .W32 rs 0#64) ∗ ptsTo ea .full newBs ∗ exclFuel k)) ∨ₛ
         (RpostFail ∗ (⌜0 < k⌝ ∗ regsOwn (rb.writeReg .W32 rs 1#64) ∗
           ptsTo ea .full oldBs ∗ exclFuel (k - 1))))) := by
  rw [EffStep_unseal] at heffOk heffFail
  rcases heffOk with ⟨fPreOk, fPostOk, h1Ok, h2Ok, hstepOk⟩
  rcases heffFail with ⟨fPreFail, fPostFail, h1Fail, h2Fail, hstepFail⟩
  rw [ReachesEff_unseal]
  rw [sepConj_assoc, sepConj_assoc]
  have hpost :
      ((SepProp.ofU (ownEffFrag fPostOk) ∗
          (regsOwn (rb.writeReg .W32 rs 0#64) ∗ ptsTo ea .full newBs ∗ exclFuel k)) ∨ₛ
       (SepProp.ofU (ownEffFrag fPostFail) ∗
          (⌜0 < k⌝ ∗ regsOwn (rb.writeReg .W32 rs 1#64) ∗
            ptsTo ea .full oldBs ∗ exclFuel (k - 1)))) ⊢
      ((RpostOk ∗ (regsOwn (rb.writeReg .W32 rs 0#64) ∗ ptsTo ea .full newBs ∗ exclFuel k)) ∨ₛ
       (RpostFail ∗ (⌜0 < k⌝ ∗ regsOwn (rb.writeReg .W32 rs 1#64) ∗
         ptsTo ea .full oldBs ∗ exclFuel (k - 1)))) :=
    sepOr_elim
      (Entails.trans (sepConj_mono_left _ h2Ok) (sepOr_intro_left _ _))
      (Entails.trans (sepConj_mono_left _ h2Fail) (sepOr_intro_right _ _))
  refine Entails.trans
    (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
      (Entails.trans cont_spec_at_eff
        (sepImp_intro (Entails.trans (sepConj_mono_right _ hpost) (sepImp_elim Entails.rfl))))))) ?_
  unseal_eff
  simp only [exclFuel_toU]
  exact AtomSep.step_stxr_ptsTo_eff_frag halign hdec hea hsp hal hlen_old hlen_new hwrite
    h1Ok hstepOk h1Fail hstepFail hpdOk hpdFail

/-- Generalized traced `SYS_write` (`64`) on `stdout` (`W0 = 1`), clamped to `MAX_RW_COUNT`,
    over any `EffStep`. -/
theorem step_sys_write_stdout_clamped_eff {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {dq : Dfrac} {bs outBytes : List (BitVec 8)}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {Rpre Rpost : SepProp}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITE)
    (hfd : rb.x0.truncate 32 = 1#32)
    (hlen : rb.x2.toNat = bs.length)
    (heff : EffStep Pdelta Pdit id Rpre Rpost)
    (hpd :
      let n := min bs.length MAX_RW_COUNT
      Pdelta
        (.pc pc :: .svcObs rb.x8 [rb.x0, rb.x1, rb.x2] ::
          ((if n > 0 then [.memRead rb.x1 n] else []) ++
           [.syscall (.write 1#32 (some (bs.take n)) (BitVec.ofNat 64 n))])))
    (hzero : bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let n := min bs.length MAX_RW_COUNT
    ReachesEff onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ Rpre ∗
        (regsOwn rb ∗ ptsTo rb.x1 dq bs ∗ stdoutStream outBytes))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (Rpost ∗
          (regsOwn { rb with x0 := BitVec.ofNat 64 n } ∗
           ptsTo rb.x1 dq bs ∗
           stdoutStream (outBytes ++ bs.take n)))) := by
  intro n
  rw [EffStep_unseal] at heff
  rcases heff with ⟨fPre, fPost, h1, h2, hstep⟩
  rw [ReachesEff_unseal]
  rw [sepConj_assoc, sepConj_assoc]
  refine Entails.trans
    (sepConj_mono_right _ (sepConj_mono h1 (sepConj_mono_right _
      (Entails.trans cont_spec_at_eff
        (sepImp_intro (Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ h2))
          (sepImp_elim Entails.rfl))))))) ?_
  unseal_eff
  exact AtomSep.step_sys_write_stdout_clamped_eff_frag halign hnr hfd hlen hstep hpd hzero

/-- Generalized traced `SYS_write` (`64`) on `stdout` (`W0 = 1`) over any `EffStep`. -/
theorem step_sys_write_stdout_eff {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {dq : Dfrac} {bs outBytes : List (BitVec 8)}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {Rpre Rpost : SepProp}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_WRITE)
    (hfd : rb.x0.truncate 32 = 1#32)
    (hlen : rb.x2.toNat = bs.length)
    (heff : EffStep Pdelta Pdit id Rpre Rpost)
    (hpd : Pdelta
      (.pc pc :: .svcObs rb.x8 [rb.x0, rb.x1, rb.x2] ::
        ((if bs.length > 0 then [.memRead rb.x1 bs.length] else []) ++
         [.syscall (.write 1#32 (some bs) (BitVec.ofNat 64 bs.length))])))
    (hmax : bs.length ≤ MAX_RW_COUNT := by omega)
    (hzero : bs = [] → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    ReachesEff onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ Rpre ∗
        (regsOwn rb ∗ ptsTo rb.x1 dq bs ∗ stdoutStream outBytes))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (Rpost ∗
          (regsOwn { rb with x0 := BitVec.ofNat 64 bs.length } ∗
           ptsTo rb.x1 dq bs ∗
           stdoutStream (outBytes ++ bs)))) := by
  rw [EffStep_unseal] at heff
  rcases heff with ⟨fPre, fPost, h1, h2, hstep⟩
  rw [ReachesEff_unseal]
  rw [sepConj_assoc, sepConj_assoc]
  refine Entails.trans
    (sepConj_mono_right _ (sepConj_mono h1 (sepConj_mono_right _
      (Entails.trans cont_spec_at_eff
        (sepImp_intro (Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ h2))
          (sepImp_elim Entails.rfl))))))) ?_
  unseal_eff
  exact AtomSep.step_sys_write_stdout_eff_frag halign hnr hfd hlen hstep hpd hmax hzero

/-- Generalized traced `SYS_read` (`63`) on `stdin` (`W0 = 0`), clamped to `MAX_RW_COUNT`,
    over `ptsToUninit` and any `EffStep`. -/
theorem step_sys_read_stdin_clamped_eff {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {rem : List (BitVec 8)}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {Rpre Rpost : SepProp}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : rb.x0.truncate 32 = 0#32)
    (heff : EffStep Pdelta Pdit id Rpre Rpost)
    (hpd :
      let n := min rb.x2.toNat MAX_RW_COUNT
      let chunk := rem.take n
      Pdelta
        (.pc pc :: .svcObs rb.x8 [rb.x0, rb.x1, rb.x2] ::
          ((if chunk.length > 0 then [.memWrite rb.x1 chunk.length] else []) ++
           [.syscall (.read 0#32 rb.x2.toNat (BitVec.ofNat 64 chunk.length))])))
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let n := min rb.x2.toNat MAX_RW_COUNT
    let chunk := rem.take n
    ReachesEff onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ Rpre ∗
        (regsOwn rb ∗ ptsToUninit rb.x1 rb.x2.toNat ∗ stdinStream rem))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (Rpost ∗
          (regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
           ptsTo rb.x1 .full chunk ∗
           ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length) ∗
           stdinStream (rem.drop n)))) := by
  intro n chunk
  rw [EffStep_unseal] at heff
  rcases heff with ⟨fPre, fPost, h1, h2, hstep⟩
  rw [ReachesEff_unseal]
  rw [sepConj_assoc, sepConj_assoc]
  refine Entails.trans
    (sepConj_mono_right _ (sepConj_mono h1 (sepConj_mono_right _
      (Entails.trans cont_spec_at_eff
        (sepImp_intro (Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ h2))
          (sepImp_elim Entails.rfl))))))) ?_
  unseal_eff
  exact AtomSep.step_sys_read_stdin_clamped_eff_frag halign hnr hfd hstep hpd hzero

/-- Generalized traced `SYS_read` (`63`) on `stdin` (`W0 = 0`) over `ptsToUninit` and any `EffStep`. -/
theorem step_sys_read_stdin_eff {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {rem : List (BitVec 8)}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {Rpre Rpost : SepProp}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : rb.x0.truncate 32 = 0#32)
    (heff : EffStep Pdelta Pdit id Rpre Rpost)
    (hpd :
      let chunk := rem.take rb.x2.toNat
      Pdelta
        (.pc pc :: .svcObs rb.x8 [rb.x0, rb.x1, rb.x2] ::
          ((if chunk.length > 0 then [.memWrite rb.x1 chunk.length] else []) ++
           [.syscall (.read 0#32 rb.x2.toNat (BitVec.ofNat 64 chunk.length))])))
    (hmax : rb.x2.toNat ≤ MAX_RW_COUNT := by omega)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let chunk := rem.take rb.x2.toNat
    ReachesEff onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ Rpre ∗
        (regsOwn rb ∗ ptsToUninit rb.x1 rb.x2.toNat ∗ stdinStream rem))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (Rpost ∗
          (regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
           ptsTo rb.x1 .full chunk ∗
           ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length) ∗
           stdinStream (rem.drop rb.x2.toNat)))) := by
  intro chunk
  rw [EffStep_unseal] at heff
  rcases heff with ⟨fPre, fPost, h1, h2, hstep⟩
  rw [ReachesEff_unseal]
  rw [sepConj_assoc, sepConj_assoc]
  refine Entails.trans
    (sepConj_mono_right _ (sepConj_mono h1 (sepConj_mono_right _
      (Entails.trans cont_spec_at_eff
        (sepImp_intro (Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ h2))
          (sepImp_elim Entails.rfl))))))) ?_
  unseal_eff
  exact AtomSep.step_sys_read_stdin_eff_frag halign hnr hfd hstep hpd hmax hzero

/-- Generalized traced `SYS_read` (`63`) on `stdin` (`W0 = 0`) over initialized writable `ptsTo`
    and any `EffStep`. -/
theorem step_sys_read_stdin_ptsTo_eff {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {oldBs rem : List (BitVec 8)}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {Rpre Rpost : SepProp}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_READ)
    (hfd : rb.x0.truncate 32 = 0#32)
    (hlen : oldBs.length = rb.x2.toNat)
    (heff : EffStep Pdelta Pdit id Rpre Rpost)
    (hpd :
      let chunk := rem.take rb.x2.toNat
      Pdelta
        (.pc pc :: .svcObs rb.x8 [rb.x0, rb.x1, rb.x2] ::
          ((if chunk.length > 0 then [.memWrite rb.x1 chunk.length] else []) ++
           [.syscall (.read 0#32 rb.x2.toNat (BitVec.ofNat 64 chunk.length))])))
    (hmax : rb.x2.toNat ≤ MAX_RW_COUNT := by omega)
    (hzero : rb.x2 = 0#64 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let chunk := rem.take rb.x2.toNat
    ReachesEff onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ Rpre ∗
        (regsOwn rb ∗ ptsTo rb.x1 .full oldBs ∗ stdinStream rem))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        (Rpost ∗
          (regsOwn { rb with x0 := BitVec.ofNat 64 chunk.length } ∗
           ptsTo rb.x1 .full chunk ∗
           ptsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length) ∗
           stdinStream (rem.drop rb.x2.toNat)))) := by
  intro chunk
  rw [EffStep_unseal] at heff
  rcases heff with ⟨fPre, fPost, h1, h2, hstep⟩
  rw [ReachesEff_unseal]
  rw [sepConj_assoc, sepConj_assoc]
  refine Entails.trans
    (sepConj_mono_right _ (sepConj_mono h1 (sepConj_mono_right _
      (Entails.trans cont_spec_at_eff
        (sepImp_intro (Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ h2))
          (sepImp_elim Entails.rfl))))))) ?_
  unseal_eff
  exact AtomSep.step_sys_read_stdin_ptsTo_eff_frag halign hnr hfd hlen hstep hpd hmax hzero

private theorem of_rawStepAt4_svc_erased {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {P Q : SepProp}
    {Pu Qu : Iris.UPred WorldUR}
    [NoOomUPredCore arm64LinuxCpuView RegWidth Pu]
    [NoOomUPredCore arm64LinuxCpuView RegWidth Qu]
    (h : RawStepAt4 svc0InstrWord pc (Iris.BI.BIBase.sep (ownFrag (fragRegs rb)) Pu) Qu)
    (hdit : ∀ s sRaw : State, MachineRegs.ofState s = rb →
      Syscall.standard s sRaw → sRaw.dit = s.dit)
    (hP : P.toU = Pu := by
      simp +zetaDelta only [sepConj_toU, sepOr_toU, Dfrac.toIris_full, regsOwn_toU, brkOwn_toU,
        brkUnmapped_toU, physMem_toU, vaSlotsAt_toU, vaSlots_toU, ptsTo_toU, ptsToUninit_toU,
        anonRange_toU]; try rfl)
    (hQ : Q.toU = Qu := by
      simp +zetaDelta only [sepConj_toU, sepOr_toU, Dfrac.toIris_full, regsOwn_toU, brkOwn_toU,
        brkUnmapped_toU, physMem_toU, vaSlotsAt_toU, vaSlots_toU, ptsTo_toU, ptsToUninit_toU,
        anonRange_toU]; try rfl) :
    ReachesEff onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ memCreditsUnbounded) ∗
        (regsOwn rb ∗ P))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        ((effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ memCreditsUnbounded) ∗ Q)) := by
  have heff : EffStep (fun _ => True) (fun _ => True) id
      (effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ memCreditsUnbounded)
      (effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ memCreditsUnbounded) := by
    simpa only [emp_sepConj] using
      EffStep.ofChannels (Pdelta := fun _ => True) .ignored .ignored .ignored .any .unbounded
  rw [EffStep_unseal] at heff
  rcases heff with ⟨fPre, fPost, h1, h2, hstep_eff⟩
  obtain ⟨halign, inst, hdec, hstep⟩ := h
  have hinst : inst = .system false 0#16 := by
    have heq : some (.system false 0#16) = some inst := decode_svc0Word.symm.trans hdec
    exact (Option.some.inj heq).symm
  subst hinst
  rw [ReachesEff_unseal]
  rw [sepConj_assoc, sepConj_assoc]
  have hcont :
      (∀ₛ pc', (⌜pc' = pc + 4#64⌝ ∗
          ((effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ memCreditsUnbounded) ∗ Q)) -∗
        ExecAtEff onExit pc') ⊢
      (∀ₛ pc', (SepProp.ofU (ownEffFrag fPost) ∗ (⌜pc' = pc + 4#64⌝ ∗ Q)) -∗
        ExecAtEff onExit pc') := by
    refine sepForall_intro fun pc' => sepImp_intro ?_
    refine Entails.trans (sepConj_mono_left _ (sepForall_elim _ pc')) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ h2)) ?_
    have hsw :
        ((effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ memCreditsUnbounded) ∗
          (⌜pc' = pc + 4#64⌝ ∗ Q)) ⊢
        (⌜pc' = pc + 4#64⌝ ∗
          ((effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ memCreditsUnbounded) ∗ Q)) := by
      rw [← sepConj_assoc, sepConj_comm _ ⌜pc' = pc + 4#64⌝, sepConj_assoc]
      exact Entails.rfl
    exact Entails.trans (sepConj_mono_right _ hsw) (sepImp_elim Entails.rfl)
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono h1 (sepConj_mono_right _ hcont))) ?_
  unseal_eff
  rw [hP, hQ]
  refine AtomSep.step_exec_eff_frag_raw halign decode_svc0Word hstep_eff
    (Q := fun nextPc => Iris.BI.BIBase.sep (Iris.BI.BIBase.pure (nextPc = pc + 4#64)) Qu) ?_
  intro s hrun hpc _ hfetch s' hmstep
  have hdit_pre :
      Iris.BI.BIBase.Entails
        (Iris.BI.BIBase.sep (StateInterp s)
          (Iris.BI.BIBase.sep (ownFrag (fragCodeAt pc (leBytes32 svc0InstrWord)))
            (Iris.BI.BIBase.sep (ownFrag (fragRegs rb)) Pu)))
        (Iris.BI.BIBase.sep (Iris.BI.BIBase.pure (s'.dit = s.dit))
          (Iris.BI.BIBase.sep (StateInterp s)
            (Iris.BI.BIBase.sep (ownFrag (fragCodeAt pc (leBytes32 svc0InstrWord)))
              (Iris.BI.BIBase.sep (ownFrag (fragRegs rb)) Pu)))) := by
    refine assert_pure_l ?_
    have hreg :
        Iris.BI.BIBase.Entails
          (Iris.BI.BIBase.sep (StateInterp s)
            (Iris.BI.BIBase.sep (ownFrag (fragCodeAt pc (leBytes32 svc0InstrWord)))
              (Iris.BI.BIBase.sep (ownFrag (fragRegs rb)) Pu)))
          (Iris.BI.BIBase.sep (StateInterp s) (ownFrag (fragRegs rb))) := by
      refine Iris.BI.sep_mono .rfl ?_
      exact Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_left
    refine hreg.trans ((stateInterp_ownFrag_rel s (fragRegs rb)).trans ?_)
    refine Iris.BI.pure_elim' fun hrel => Iris.BI.pure_intro ?_
    have hrb : MachineRegs.ofState s = rb := hrel.1
    obtain ⟨sRaw, sve', hsRaw, _, rfl⟩ := (step_pureMem_svc_iff hrun hfetch).mp hmstep
    exact hdit s sRaw hrb hsRaw
  refine hdit_pre.trans (pure_sep_elim_l fun hdit_eq => ?_)
  refine (hstep s hrun hpc hfetch s' hmstep).trans (Iris.BIUpdate.mono ?_)
  refine Iris.BI.exists_elim fun nextPc => ?_
  refine pure_sep_elim_l fun ⟨hrun', hpc'⟩ => ?_
  refine Iris.BI.exists_intro_trans nextPc ?_
  exact pure_sep_intro_l ⟨hrun', hpc', hdit_eq, trivial⟩ .rfl

private theorem of_rawStepAt4Oom_svc_erased {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {P Q : SepProp}
    {Pu Qu : Iris.UPred WorldUR}
    (h : RawStepAt4Oom svc0InstrWord pc (Iris.BI.BIBase.sep (ownFrag (fragRegs rb)) Pu) Qu)
    (hdit : ∀ s sRaw : State, MachineRegs.ofState s = rb →
      Syscall.standard s sRaw → sRaw.dit = s.dit)
    (hP : P.toU = Pu := by
      simp +zetaDelta only [sepConj_toU, sepOr_toU, Dfrac.toIris_full, regsOwn_toU, brkOwn_toU,
        brkUnmapped_toU, physMem_toU, vaSlotsAt_toU, vaSlots_toU, oomAllowed_toU, ptsTo_toU,
        ptsToUninit_toU, anonRange_toU]; try rfl)
    (hQ : Q.toU = Qu := by
      simp +zetaDelta only [sepConj_toU, sepOr_toU, Dfrac.toIris_full, regsOwn_toU, brkOwn_toU,
        brkUnmapped_toU, physMem_toU, vaSlotsAt_toU, vaSlots_toU, oomAllowed_toU, ptsTo_toU,
        ptsToUninit_toU, anonRange_toU]; try rfl) :
    ReachesEff onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ memCreditsUnbounded) ∗
        (regsOwn rb ∗ P))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        ((effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ memCreditsUnbounded) ∗ Q)) := by
  have heff : EffStep (fun _ => True) (fun _ => True) id
      (effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ memCreditsUnbounded)
      (effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ memCreditsUnbounded) := by
    simpa only [emp_sepConj] using
      EffStep.ofChannels (Pdelta := fun _ => True) .ignored .ignored .ignored .any .unbounded
  rw [EffStep_unseal] at heff
  rcases heff with ⟨fPre, fPost, h1, h2, hstep_eff⟩
  obtain ⟨halign, inst, hdec, hstep⟩ := h
  have hinst : inst = .system false 0#16 := by
    have heq : some (.system false 0#16) = some inst := decode_svc0Word.symm.trans hdec
    exact (Option.some.inj heq).symm
  subst hinst
  rw [ReachesEff_unseal]
  rw [sepConj_assoc, sepConj_assoc]
  have hcont :
      (∀ₛ pc', (⌜pc' = pc + 4#64⌝ ∗
          ((effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ memCreditsUnbounded) ∗ Q)) -∗
        ExecAtEff onExit pc') ⊢
      (∀ₛ pc', (SepProp.ofU (ownEffFrag fPost) ∗ (⌜pc' = pc + 4#64⌝ ∗ Q)) -∗
        ExecAtEff onExit pc') := by
    refine sepForall_intro fun pc' => sepImp_intro ?_
    refine Entails.trans (sepConj_mono_left _ (sepForall_elim _ pc')) ?_
    refine Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ h2)) ?_
    have hsw :
        ((effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ memCreditsUnbounded) ∗
          (⌜pc' = pc + 4#64⌝ ∗ Q)) ⊢
        (⌜pc' = pc + 4#64⌝ ∗
          ((effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ memCreditsUnbounded) ∗ Q)) := by
      rw [← sepConj_assoc, sepConj_comm _ ⌜pc' = pc + 4#64⌝, sepConj_assoc]
      exact Entails.rfl
    exact Entails.trans (sepConj_mono_right _ hsw) (sepImp_elim Entails.rfl)
  refine Entails.trans (sepConj_mono_right _ (sepConj_mono h1 (sepConj_mono_right _ hcont))) ?_
  unseal_eff
  rw [hP, hQ]
  refine AtomSep.step_exec_eff_frag_oom_raw halign decode_svc0Word hstep_eff
    (Q := fun nextPc => Iris.BI.BIBase.sep (Iris.BI.BIBase.pure (nextPc = pc + 4#64)) Qu) ?_
  intro allowOom s hrun hpc _ hfetch s' hmstep
  have hdit_pre :
      Iris.BI.BIBase.Entails
        (Iris.BI.BIBase.sep (StateInterpOom allowOom s)
          (Iris.BI.BIBase.sep (ownFrag (fragCodeAt pc (leBytes32 svc0InstrWord)))
            (Iris.BI.BIBase.sep (ownFrag (fragRegs rb)) Pu)))
        (Iris.BI.BIBase.sep (Iris.BI.BIBase.pure (s'.dit = s.dit))
          (Iris.BI.BIBase.sep (StateInterpOom allowOom s)
            (Iris.BI.BIBase.sep (ownFrag (fragCodeAt pc (leBytes32 svc0InstrWord)))
              (Iris.BI.BIBase.sep (ownFrag (fragRegs rb)) Pu)))) := by
    refine assert_pure_l ?_
    have hreg :
        Iris.BI.BIBase.Entails
          (Iris.BI.BIBase.sep (StateInterpOom allowOom s)
            (Iris.BI.BIBase.sep (ownFrag (fragCodeAt pc (leBytes32 svc0InstrWord)))
              (Iris.BI.BIBase.sep (ownFrag (fragRegs rb)) Pu)))
          (Iris.BI.BIBase.sep (StateInterpOom allowOom s) (ownFrag (fragRegs rb))) := by
      refine Iris.BI.sep_mono .rfl ?_
      exact Iris.BI.sep_elim_right.trans Iris.BI.sep_elim_left
    refine hreg.trans ((stateInterpOom_ownFrag_rel_va_sig (allowOom := allowOom) s (fragRegs rb)).trans ?_)
    refine Iris.BI.pure_elim' fun ⟨_, _, hrel⟩ => Iris.BI.pure_intro ?_
    have hrb : MachineRegs.ofState s = rb := hrel.1
    obtain ⟨sRaw, sve', hsRaw, _, rfl⟩ := (step_pureMem_svc_iff hrun hfetch).mp hmstep
    exact hdit s sRaw hrb hsRaw
  refine hdit_pre.trans (pure_sep_elim_l fun hdit_eq => ?_)
  refine (hstep allowOom s hrun hpc hfetch s' hmstep).trans (Iris.BIUpdate.mono ?_)
  refine Iris.BI.or_elim Iris.BI.or_intro_l ?_
  refine Iris.BI.exists_elim fun nextPc => pure_sep_elim_l fun ⟨hrun', hpc'⟩ => ?_
  exact (Iris.BI.exists_intro_trans nextPc
    (pure_sep_intro_l ⟨hrun', hpc', hdit_eq, trivial⟩ .rfl)).trans Iris.BI.or_intro_r

private theorem brk_preserves_dit {rb : MachineRegs} (hnr : rb.x8 = SYS_BRK)
    (s sRaw : State) (hrb : MachineRegs.ofState s = rb) (hsRaw : Syscall.standard s sRaw) :
    sRaw.dit = s.dit := by
  have hx8 : s.readReg64 .x8 = SYS_BRK := by
    have h8 := congrArg MachineRegs.x8 hrb
    exact h8.trans hnr
  have hbrk := syscall_standard_brk_dispatch s sRaw hx8 hsRaw
  rw [hbrk]

/-- Erased-effect `SYS_brk` (`214`) query (`rb.x0 = 0` or `rb.x0 < brkStart`) polymorphic in
    `onExit : ProcessOutcome → List Effect → Prop`: returns `curBrk` in `X0`. -/
theorem step_sys_brk_query_eff {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {brkStart curBrk : BitVec 64}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_BRK)
    (hq : rb.x0 = 0#64 ∨ rb.x0.ult brkStart = true) :
    ReachesEff onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ memCreditsUnbounded) ∗
        (regsOwn rb ∗ brkOwn brkStart curBrk))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        ((effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ memCreditsUnbounded) ∗
          (regsOwn { rb with x0 := curBrk } ∗ brkOwn brkStart curBrk))) :=
  of_rawStepAt4Oom_svc_erased (step_sys_brk_query_raw halign hnr hq) (brk_preserves_dit hnr)

/-- Erased-effect `SYS_brk` (`214`) same-page or grow at VA granularity `g` polymorphic in
    `onExit : ProcessOutcome → List Effect → Prop`. -/
theorem step_sys_brk_at_eff (g : VaGranularity) {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {brkStart curBrk : BitVec 64}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_BRK)
    (hne0 : rb.x0 ≠ 0#64)
    (hge_start : rb.x0.ult brkStart = false)
    (hnosh : Arm64.pageAlignUp curBrk.toNat ≤ Arm64.pageAlignUp rb.x0.toNat)
    (hgrow_slot : Arm64.pageAlignUp rb.x0.toNat - Arm64.pageAlignUp curBrk.toNat ≤ g.slotBytes) :
    let oldPage := Arm64.pageAlignUp curBrk.toNat
    let newPage := Arm64.pageAlignUp rb.x0.toNat
    let growBytes := newPage - oldPage
    ReachesEff onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ memCreditsUnbounded) ∗
        (regsOwn rb ∗ brkOwn brkStart curBrk ∗ physMem growBytes ∗ vaSlotsAt g 2))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        ((effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ memCreditsUnbounded) ∗
          ((regsOwn { rb with x0 := rb.x0 } ∗ brkOwn brkStart rb.x0 ∗
            ptsToUninit (BitVec.ofNat 64 oldPage) growBytes ∗
            anonRange (BitVec.ofNat 64 oldPage) growBytes) ∨ₛ
           (regsOwn { rb with x0 := curBrk } ∗ brkOwn brkStart curBrk ∗
            physMem growBytes ∗ vaSlotsAt g 2)))) :=
  of_rawStepAt4Oom_svc_erased
    (step_sys_brk_raw_at g halign hnr hne0 hge_start hnosh hgrow_slot)
    (brk_preserves_dit hnr)

/-- Erased-effect deterministic same-page `SYS_brk` (`214`) adjustment polymorphic in
    `onExit : ProcessOutcome → List Effect → Prop`. -/
theorem step_sys_brk_same_det_eff {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {rb : MachineRegs} {brkStart curBrk : BitVec 64}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_BRK)
    (hne0 : rb.x0 ≠ 0#64)
    (hge_start : rb.x0.ult brkStart = false)
    (hsame_pg : Arm64.pageAlignUp rb.x0.toNat = Arm64.pageAlignUp curBrk.toNat) :
    ReachesEff onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ memCreditsUnbounded) ∗
        (regsOwn rb ∗ brkOwn brkStart curBrk))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        ((effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ memCreditsUnbounded) ∗
          (regsOwn { rb with x0 := rb.x0 } ∗ brkOwn brkStart rb.x0))) :=
  of_rawStepAt4Oom_svc_erased
    (step_sys_brk_same_det_raw halign hnr hne0 hge_start hsame_pg)
    (brk_preserves_dit hnr)

/-- Erased-effect exclusive deterministic zero-filled `SYS_brk` (`214`) growth polymorphic in
    `onExit : ProcessOutcome → List Effect → Prop`. -/
theorem step_sys_brk_grow_zero_det_eff {onExit : ProcessOutcome → List Effect → Prop}
    {pc : BitVec 64} {rb : MachineRegs} {brkStart curBrk : BitVec 64} {lo hi : Nat}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_BRK)
    (hne0 : rb.x0 ≠ 0#64)
    (hge_start : rb.x0.ult brkStart = false)
    (hlo : lo ≤ Arm64.pageAlignUp curBrk.toNat)
    (hgrow : Arm64.pageAlignUp curBrk.toNat < Arm64.pageAlignUp rb.x0.toNat)
    (hhi : Arm64.pageAlignUp rb.x0.toNat + BRK_GUARD_GAP ≤ hi) :
    let oldPage := Arm64.pageAlignUp curBrk.toNat
    let newPage := Arm64.pageAlignUp rb.x0.toNat
    let growBytes := newPage - oldPage
    ReachesEff onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗
        (effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ memCreditsUnbounded) ∗
        (regsOwn rb ∗ brkOwn brkStart curBrk ∗ brkUnmapped lo hi ∗ physMem growBytes))
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗
        ((effectsIgnored ∗ ctTraceIgnored ∗ syscallTraceIgnored ∗ memCreditsUnbounded) ∗
          (regsOwn { rb with x0 := rb.x0 } ∗
           brkOwn brkStart rb.x0 ∗
           brkUnmapped newPage hi ∗
           ptsTo (BitVec.ofNat 64 oldPage) .full (List.replicate growBytes 0#8) ∗
           anonRange (BitVec.ofNat 64 oldPage) growBytes))) :=
  of_rawStepAt4Oom_svc_erased
    (step_sys_brk_grow_zero_det_raw halign hnr hne0 hge_start hlo hgrow hhi)
    (brk_preserves_dit hnr)

/-- Generalized traced `SYS_set_tid_address` (`96`), `SYS_getpid` (`172`), and `SYS_gettid` (`178`)
    returning `SIM_TID` over any `EffStep`. -/
theorem step_sys_tid_eff {onExit : ProcessOutcome → List Effect → Prop} {pc : BitVec 64}
    {rb : MachineRegs}
    {Pdelta : List Effect → Prop} {Pdit : Bool → Prop}
    {Rpre Rpost : SepProp}
    (halign : pc.toNat % 4 = 0)
    (hnr : rb.x8 = SYS_SET_TID_ADDRESS ∨ rb.x8 = SYS_GETPID ∨ rb.x8 = SYS_GETTID)
    (heff : EffStep Pdelta Pdit id Rpre Rpost)
    (hpd : Pdelta
      [.pc pc, .svcObs rb.x8 (if rb.x8 = SYS_SET_TID_ADDRESS then [rb.x0, SIM_TID] else [SIM_TID])]) :
    ReachesEff onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ Rpre ∗ regsOwn rb)
      (fun pc' => ⌜pc' = pc + 4#64⌝ ∗ (Rpost ∗ regsOwn { rb with x0 := SIM_TID })) := by
  rw [EffStep_unseal] at heff
  rcases heff with ⟨fPre, fPost, h1, h2, hstep⟩
  rw [ReachesEff_unseal]
  rw [sepConj_assoc, sepConj_assoc]
  refine Entails.trans
    (sepConj_mono_right _ (sepConj_mono h1 (sepConj_mono_right _
      (Entails.trans cont_spec_at_eff
        (sepImp_intro (Entails.trans (sepConj_mono_right _ (sepConj_mono_left _ h2))
          (sepImp_elim Entails.rfl))))))) ?_
  unseal_eff
  exact AtomSep.step_sys_tid_eff_frag halign hnr hstep hpd

end ReachesEff

/-- Unified traced ELF process adequacy with finite memory-access budget `B` at VA granularity `g`:
    seeds all orthogonal effect channels (`effectsOwn []`, `ctTraceOwn []`, `syscallTraceOwn []`,
    `ditOwn .full false`, `memBoundCap B`, and `memCredits B`). -/
theorem elf_loadState_adequacy_eff_budget_at (g : VaGranularity) (B : Nat) {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {onExit : ProcessOutcome → Prop} {oom : State → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs = .ok s0)
    (hexec :
      (fullStateWorldAt g s0 ∗
        (effectsOwn [] ∗ ctTraceOwn [] ∗ syscallTraceOwn [] ∗
          ditOwn .full false ∗ memBoundCap B ∗ memCredits B)) ⊢
      ExecAtEff (fun out tr => onExit out ∧ tracePost out tr) img.entry) :
    ProcessRunsTo Program.pureMem s0 onExit oom tracePost := by
  unseal_eff
  obtain ⟨hrun, hpc, hfs, _⟩ := loadState_status_and_fs hload
  have hdit : s0.dit = false := loadState_dit hload
  refine adequacy_processRunsTo_eff_raw_budget (f0 := fullStateFragAt g s0) (memCap := some B)
    hrun hpc (loadState_userVaMapped htop hload) ?_ ?_ (loadState_sigStateInv hrlim hload)
  · refine machineRelProp_fullStateFragAt g ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hfs, initFsState_fds]; rfl
    · rw [hfs, initFsState_fds]; rfl
    · rw [hfs, initFsState_fds]; rfl
    · rw [hfs]; rfl
    · rw [hfs]; rfl
    · rw [hfs]; rfl
  · rw [ownEffFrag_initEffFrag, hdit]
    exact hexec

/-- Unified traced ELF process adequacy with unbounded memory credits at VA granularity `g`:
    seeds all orthogonal effect channels (`effectsOwn []`, `ctTraceOwn []`, `syscallTraceOwn []`,
    `ditOwn .full false`, and persistent `memCreditsUnbounded`). -/
theorem elf_loadState_adequacy_eff_unbounded_at (g : VaGranularity) {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {onExit : ProcessOutcome → Prop} {oom : State → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs = .ok s0)
    (hexec :
      (fullStateWorldAt g s0 ∗
        (effectsOwn [] ∗ ctTraceOwn [] ∗ syscallTraceOwn [] ∗
          ditOwn .full false ∗ memCreditsUnbounded)) ⊢
      ExecAtEff (fun out tr => onExit out ∧ tracePost out tr) img.entry) :
    ProcessRunsTo Program.pureMem s0 onExit oom tracePost := by
  unseal_eff
  obtain ⟨hrun, hpc, hfs, _⟩ := loadState_status_and_fs hload
  have hdit : s0.dit = false := loadState_dit hload
  refine adequacy_processRunsTo_eff_raw_budget (f0 := fullStateFragAt g s0) (memCap := none)
    hrun hpc (loadState_userVaMapped htop hload) ?_ ?_ (loadState_sigStateInv hrlim hload)
  · refine machineRelProp_fullStateFragAt g ?_ ?_ ?_ ?_ ?_ ?_
    · rw [hfs, initFsState_fds]; rfl
    · rw [hfs, initFsState_fds]; rfl
    · rw [hfs, initFsState_fds]; rfl
    · rw [hfs]; rfl
    · rw [hfs]; rfl
    · rw [hfs]; rfl
  · rw [ownEffFrag_initEffFrag, hdit]
    exact (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl
      (Iris.BI.sep_mono .rfl (Iris.BI.sep_mono .rfl Iris.BI.sep_elim_right))))).trans hexec

/-- Unified traced ELF process adequacy with finite memory-access budget `B` (default `.gib64`). -/
theorem elf_loadState_adequacy_eff_budget (B : Nat) {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {onExit : ProcessOutcome → Prop} {oom : State → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs = .ok s0)
    (hexec :
      (fullStateWorld s0 ∗
        (effectsOwn [] ∗ ctTraceOwn [] ∗ syscallTraceOwn [] ∗
          ditOwn .full false ∗ memBoundCap B ∗ memCredits B)) ⊢
      ExecAtEff (fun out tr => onExit out ∧ tracePost out tr) img.entry) :
    ProcessRunsTo Program.pureMem s0 onExit oom tracePost := by
  apply elf_loadState_adequacy_eff_budget_at .gib64 B htop hrlim hload
  rwa [fullStateWorldAt_gib64]

/-- Unified traced ELF process adequacy with unbounded memory credits (default `.gib64`). -/
theorem elf_loadState_adequacy_eff_unbounded {img : ElfImage}
    {inputs : ProcessInputs} {s0 : State}
    {onExit : ProcessOutcome → Prop} {oom : State → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs = .ok s0)
    (hexec :
      (fullStateWorld s0 ∗
        (effectsOwn [] ∗ ctTraceOwn [] ∗ syscallTraceOwn [] ∗
          ditOwn .full false ∗ memCreditsUnbounded)) ⊢
      ExecAtEff (fun out tr => onExit out ∧ tracePost out tr) img.entry) :
    ProcessRunsTo Program.pureMem s0 onExit oom tracePost := by
  apply elf_loadState_adequacy_eff_unbounded_at .gib64 htop hrlim hload
  rwa [fullStateWorldAt_gib64]

/-! ## Discarded-`tpidr` Elimination & Disjoint-Range Memory Wand Extraction -/

/-- Typeclass witnessing that `P : SepProp` does not depend on any `tpidr` ownership. -/
class SepNoTpidr (P : SepProp) : Prop where
  private noTpidr : CoreGeneric.SepNoTpidr P.raw

/-- Typeclass witnessing that `P : SepProp` does not require `.own` ownership on `tpidr`
    (automatically satisfied by all `SepPersistent` and `SepNoTpidr` propositions). -/
class SepNoTpidrOwn (P : SepProp) : Prop where
  private noTpidrOwn : CoreGeneric.SepNoTpidrOwn P.raw

theorem SepNoTpidr.of_bientails {P Q : SepProp} (h1 : P ⊢ Q) (h2 : Q ⊢ P)
    [hq : SepNoTpidr Q] : SepNoTpidr P :=
  ⟨@CoreGeneric.SepNoTpidr.of_bientails _ _ _ _ _ _ h1 h2 hq.noTpidr⟩

theorem SepNoTpidrOwn.of_bientails {P Q : SepProp} (h1 : P ⊢ Q) (h2 : Q ⊢ P)
    [hq : SepNoTpidrOwn Q] : SepNoTpidrOwn P :=
  ⟨@CoreGeneric.SepNoTpidrOwn.of_bientails _ _ _ _ _ _ h1 h2 hq.noTpidrOwn⟩

instance sepNoTpidrOwn_of_sepNoTpidr (P : SepProp) [h : SepNoTpidr P] : SepNoTpidrOwn P :=
  ⟨@CoreGeneric.sepNoTpidrOwn_of_sepNoTpidr _ _ _ _ _ h.noTpidr⟩

instance sepNoTpidrOwn_of_sepPersistent (P : SepProp) [h : SepPersistent P] : SepNoTpidrOwn P :=
  ⟨@CoreGeneric.sepNoTpidrOwn_of_sepPersistent _ _ _ _ _ ⟨h.persistent⟩⟩

instance sepNoTpidr_emp : SepNoTpidr emp := ⟨CoreGeneric.sepNoTpidr_emp⟩
instance sepNoTpidr_pure (φ : Prop) : SepNoTpidr ⌜φ⌝ := ⟨CoreGeneric.sepNoTpidr_pure φ⟩
instance sepNoTpidr_regsOwn (rb : MachineRegs) : SepNoTpidr (regsOwn rb) := ⟨CoreGeneric.sepNoTpidr_regsOwn rb⟩
instance sepNoTpidr_ptsTo (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    SepNoTpidr (ptsTo addr dq bs) := ⟨CoreGeneric.sepNoTpidr_ptsTo addr dq bs⟩
instance sepNoTpidr_ptsToUninit (addr : BitVec 64) (len : Nat) :
    SepNoTpidr (ptsToUninit addr len) := ⟨CoreGeneric.sepNoTpidr_ptsToUninit addr len⟩
instance sepNoTpidr_codeAt (addr : BitVec 64) (bs : List (BitVec 8)) :
    SepNoTpidr (codeAt addr bs) := ⟨CoreGeneric.sepNoTpidr_codeAt addr bs⟩
instance sepNoTpidr_vaSlotsAt (g : VaGranularity) (k : Nat) :
    SepNoTpidr (vaSlotsAt g k) := ⟨CoreGeneric.sepNoTpidr_vaSlotsAt g k⟩
instance sepNoTpidr_brkOwn (brkStart brk : BitVec 64) :
    SepNoTpidr (brkOwn brkStart brk) := ⟨CoreGeneric.sepNoTpidr_brkOwn brkStart brk⟩
instance sepNoTpidr_brkUnmapped (lo hi : Nat) :
    SepNoTpidr (brkUnmapped lo hi) := ⟨CoreGeneric.sepNoTpidr_brkUnmapped lo hi⟩
instance sepNoTpidr_physMem (bytes : Nat) :
    SepNoTpidr (physMem bytes) := ⟨CoreGeneric.sepNoTpidr_physMem bytes⟩
instance sepNoTpidr_fdOwn (fd : BitVec 64) (dq : Dfrac) (entry : FdEntry) :
    SepNoTpidr (fdOwn fd dq entry) := ⟨CoreGeneric.sepNoTpidr_fdOwn fd dq entry⟩
instance sepNoTpidr_fdCredit (k : Nat) :
    SepNoTpidr (fdCredit k) := ⟨CoreGeneric.sepNoTpidr_fdCredit k⟩
instance sepNoTpidr_stdinStream (bs : List (BitVec 8)) :
    SepNoTpidr (stdinStream bs) := ⟨CoreGeneric.sepNoTpidr_stdinStream bs⟩
instance sepNoTpidr_stdinInteractive (pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3) (allBytes : Option (List (BitVec 8))) :
    SepNoTpidr (stdinInteractive pos avail queue kIn kOut kErr closed allBytes) :=
  ⟨CoreGeneric.sepNoTpidr_stdinInteractive pos avail queue kIn kOut kErr closed allBytes⟩
instance sepNoTpidr_channelTrace (evs : List StdioChannelEvent) :
    SepNoTpidr (channelTrace evs) := ⟨CoreGeneric.sepNoTpidr_channelTrace evs⟩
instance sepNoTpidr_stdoutStream (bs : List (BitVec 8)) :
    SepNoTpidr (stdoutStream bs) := ⟨CoreGeneric.sepNoTpidr_stdoutStream bs⟩
instance sepNoTpidr_stderrStream (bs : List (BitVec 8)) :
    SepNoTpidr (stderrStream bs) := ⟨CoreGeneric.sepNoTpidr_stderrStream bs⟩
instance sepNoTpidr_fsEntries (dq : Dfrac) (entries : FsPath → Option FsEntry) :
    SepNoTpidr (fsEntries dq entries) := ⟨CoreGeneric.sepNoTpidr_fsEntries dq entries⟩
instance sepNoTpidr_ptsToLazyFree (addr : BitVec 64) (len : Nat) :
    SepNoTpidr (ptsToLazyFree addr len) := ⟨CoreGeneric.sepNoTpidr_ptsToLazyFree addr len⟩
instance sepNoTpidr_protNoneRange (addr : BitVec 64) (len : Nat) :
    SepNoTpidr (protNoneRange addr len) := ⟨CoreGeneric.sepNoTpidr_protNoneRange addr len⟩
instance sepNoTpidr_anonRange (addr : BitVec 64) (len : Nat) :
    SepNoTpidr (anonRange addr len) := ⟨CoreGeneric.sepNoTpidr_anonRange addr len⟩
instance sepNoTpidr_vaSlots (k : Nat) :
    SepNoTpidr (vaSlots k) := ⟨CoreGeneric.sepNoTpidr_vaSlotsAt .gib64 k⟩
instance sepNoTpidr_vmaTokenAt (g : VaGranularity) (addr : BitVec 64) (size : Nat) :
    SepNoTpidr (vmaTokenAt g addr size) := ⟨CoreGeneric.sepNoTpidr_vmaTokenAt g addr size⟩
instance sepNoTpidr_vmaToken (addr : BitVec 64) (size : Nat) :
    SepNoTpidr (vmaToken addr size) := ⟨CoreGeneric.sepNoTpidr_vmaTokenAt .gib64 addr size⟩
instance sepNoTpidr_sigActionsOwn (acts : BitVec 32 → SigAction) :
    SepNoTpidr (sigActionsOwn acts) := ⟨CoreGeneric.sepNoTpidr_sigActionsOwn acts⟩
instance sepNoTpidr_sigAltStackOwn (sas : SigAltStack) :
    SepNoTpidr (sigAltStackOwn sas) := ⟨CoreGeneric.sepNoTpidr_sigAltStackOwn sas⟩
instance sepNoTpidr_sigMaskOwn (mask : BitVec 64) :
    SepNoTpidr (sigMaskOwn mask) := ⟨CoreGeneric.sepNoTpidr_sigMaskOwn mask⟩
instance sepNoTpidr_sigPendingOwn (pend : BitVec 64) :
    SepNoTpidr (sigPendingOwn pend) := ⟨CoreGeneric.sepNoTpidr_sigPendingOwn pend⟩
instance sepNoTpidr_exclFuel (k : Nat) :
    SepNoTpidr (exclFuel k) := ⟨CoreGeneric.sepNoTpidr_exclFuel k⟩
instance sepNoTpidr_sepConj (P Q : SepProp) [hP : SepNoTpidr P] [hQ : SepNoTpidr Q] :
    SepNoTpidr (P ∗ Q) := ⟨@CoreGeneric.sepNoTpidr_sepConj _ _ _ _ _ _ hP.noTpidr hQ.noTpidr⟩
instance sepNoTpidrOwn_sepConj (P Q : SepProp) [hP : SepNoTpidrOwn P] [hQ : SepNoTpidrOwn Q] :
    SepNoTpidrOwn (P ∗ Q) := ⟨@CoreGeneric.sepNoTpidrOwn_sepConj _ _ _ _ _ _ hP.noTpidrOwn hQ.noTpidrOwn⟩
instance sepNoTpidr_sepOr (P Q : SepProp) [hP : SepNoTpidr P] [hQ : SepNoTpidr Q] :
    SepNoTpidr (P ∨ₛ Q) := ⟨@CoreGeneric.sepNoTpidr_sepOr _ _ _ _ _ _ hP.noTpidr hQ.noTpidr⟩
instance sepNoTpidrOwn_sepOr (P Q : SepProp) [hP : SepNoTpidrOwn P] [hQ : SepNoTpidrOwn Q] :
    SepNoTpidrOwn (P ∨ₛ Q) := ⟨@CoreGeneric.sepNoTpidrOwn_sepOr _ _ _ _ _ _ hP.noTpidrOwn hQ.noTpidrOwn⟩
instance sepNoTpidr_sepAnd (P Q : SepProp) [hP : SepNoTpidr P] [hQ : SepNoTpidr Q] :
    SepNoTpidr (P ∧ₛ Q) := ⟨@CoreGeneric.sepNoTpidr_sepAnd _ _ _ _ _ _ hP.noTpidr hQ.noTpidr⟩
instance sepNoTpidrOwn_sepAnd (P Q : SepProp) [hP : SepNoTpidrOwn P] [hQ : SepNoTpidrOwn Q] :
    SepNoTpidrOwn (P ∧ₛ Q) := ⟨@CoreGeneric.sepNoTpidrOwn_sepAnd _ _ _ _ _ _ hP.noTpidrOwn hQ.noTpidrOwn⟩
instance sepNoTpidr_sepExists {α : Type} (Φ : α → SepProp) [hΦ : ∀ x, SepNoTpidr (Φ x)] :
    SepNoTpidr (sepExists Φ) := ⟨@CoreGeneric.sepNoTpidr_sepExists _ _ _ _ _ (fun x => (Φ x).raw) (fun x => (hΦ x).noTpidr)⟩
instance sepNoTpidrOwn_sepExists {α : Type} (Φ : α → SepProp) [hΦ : ∀ x, SepNoTpidrOwn (Φ x)] :
    SepNoTpidrOwn (sepExists Φ) := ⟨@CoreGeneric.sepNoTpidrOwn_sepExists _ _ _ _ _ (fun x => (Φ x).raw) (fun x => (hΦ x).noTpidrOwn)⟩
instance sepNoTpidr_sepForall {α : Type} (Φ : α → SepProp) [hΦ : ∀ x, SepNoTpidr (Φ x)] :
    SepNoTpidr (sepForall Φ) := ⟨@CoreGeneric.sepNoTpidr_sepForall _ _ _ _ _ (fun x => (Φ x).raw) (fun x => (hΦ x).noTpidr)⟩
instance sepNoTpidrOwn_sepForall {α : Type} (Φ : α → SepProp) [hΦ : ∀ x, SepNoTpidrOwn (Φ x)] :
    SepNoTpidrOwn (sepForall Φ) := ⟨@CoreGeneric.sepNoTpidrOwn_sepForall _ _ _ _ _ (fun x => (Φ x).raw) (fun x => (hΦ x).noTpidrOwn)⟩
instance sepNoTpidr_pers (P : SepProp) [hP : SepNoTpidr P] :
    SepNoTpidr (□ P) := ⟨@CoreGeneric.sepNoTpidr_pers _ _ _ _ _ hP.noTpidr⟩

/-- Eliminate a universally quantified `tpidrOwn .discarded tp` threaded through `Reaches` when
    `P` does not require `.own` on `tpidr` and `post` does not depend on `tpidr`. -/
theorem reaches_elim_tpidr_discarded {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp}
    [hP : SepNoTpidrOwn P] [hQ : ∀ pc', SepNoTpidr (post pc')]
    (h : ∀ tp : BitVec 64,
      Reaches onExit pc (P ∗ tpidrOwn .discarded tp)
        (fun pc' => post pc' ∗ tpidrOwn .discarded tp)) :
    Reaches onExit pc P post :=
  @CoreGeneric.reaches_elim_tpidr_discarded _ _ _ arm64ModelArch onExit pc P.raw (fun pc' => (post pc').raw)
    hP.noTpidrOwn (fun pc' => (hQ pc').noTpidr) h

/-- Typeclass witnessing that `R : SepProp` is a pure effect-channel assertion (`emp`,
    `memCredits k`, `ditOwn dq d`, and separating conjunctions thereof). -/
class SepEffFrag (R : SepProp) : Prop where
  private effFrag : CoreGeneric.SepEffFrag R.raw

instance sepEffFrag_emp : SepEffFrag emp := ⟨CoreGeneric.sepEffFrag_emp⟩
instance sepEffFrag_memCredits (k : Nat) : SepEffFrag (memCredits k) := ⟨CoreGeneric.sepEffFrag_memCredits k⟩
instance sepEffFrag_ditOwn (dq : Dfrac) (d : Bool) : SepEffFrag (ditOwn dq d) := ⟨CoreGeneric.sepEffFrag_ditOwn dq d⟩
instance sepEffFrag_sepConj (R1 R2 : SepProp) [h1 : SepEffFrag R1] [h2 : SepEffFrag R2] :
    SepEffFrag (R1 ∗ R2) := ⟨@CoreGeneric.sepEffFrag_sepConj _ _ _ _ _ _ h1.effFrag h2.effFrag⟩

/-- Writable byte range (either uninitialized `ptsToUninit` or initialized exclusive `ptsTo .full`). -/
@[expose] def ptsToWritable (addr : BitVec 64) (len : Nat) : SepProp :=
  ptsToUninit addr len ∨ₛ ∃ₛ bs : List (BitVec 8), ⌜bs.length = len⌝ ∗ ptsTo addr .full bs

/-- Extract a disjoint byte-range `ptsTo` (plus effect bundle `R2`) out of a read-continuation wand. -/
theorem ptsTo_disjoint_wand_extract_exists
    {ea1 ea2 : BitVec 64} {dq1 : Dfrac} {bs1 : List (BitVec 8)} {len2 : Nat}
    {R2 : SepProp} [hR2 : SepEffFrag R2]
    {Q : Dfrac → List (BitVec 8) → SepProp}
    (hlen1_le : bs1.length ≤ 2 ^ 64) (hlen2_le : len2 ≤ 2 ^ 64)
    (hdisj : ∀ a : BitVec 64, (a - ea1).toNat < bs1.length → ¬ (a - ea2).toNat < len2) :
    (ptsTo ea1 dq1 bs1 ∗
      (ptsTo ea1 dq1 bs1 -∗
        (R2 ∗ ∃ₛ dq2 : Dfrac, ∃ₛ bs2 : List (BitVec 8),
          ⌜bs2.length = len2⌝ ∗ ptsTo ea2 dq2 bs2 ∗ Q dq2 bs2))) ⊢
    (ptsTo ea1 dq1 bs1 ∗ R2 ∗ ∃ₛ dq2 : Dfrac, ∃ₛ bs2 : List (BitVec 8),
      ⌜bs2.length = len2⌝ ∗ ptsTo ea2 dq2 bs2 ∗ (ptsTo ea1 dq1 bs1 -∗ Q dq2 bs2)) :=
  @CoreGeneric.ptsTo_disjoint_wand_extract_exists _ _ _ arm64LinuxCpuView
    ea1 ea2 dq1 bs1 len2 R2.raw hR2.effFrag (fun dq2 bs2 => (Q dq2 bs2).raw) hlen1_le hlen2_le hdisj

/-- Distribute `ptsTo ea1 dq1 bs1` and its continuation wand over a disjunction `A ∨ₛ B`. -/
theorem ptsTo_wand_sepOr {ea1 : BitVec 64} {dq1 : Dfrac} {bs1 : List (BitVec 8)}
    {A B : SepProp} :
    (ptsTo ea1 dq1 bs1 ∗ (ptsTo ea1 dq1 bs1 -∗ (A ∨ₛ B))) ⊢
      ((ptsTo ea1 dq1 bs1 ∗ (ptsTo ea1 dq1 bs1 -∗ A)) ∨ₛ
        (ptsTo ea1 dq1 bs1 ∗ (ptsTo ea1 dq1 bs1 -∗ B))) :=
  @CoreGeneric.ptsTo_wand_sepOr _ _ _ arm64LinuxCpuView ea1 dq1 bs1 A.raw B.raw

/-- Extract a disjoint uninitialized byte-range `ptsToUninit ea2 len2` (plus effect bundle `R2`)
    out of a read-continuation wand. -/
theorem ptsTo_disjoint_wand_extract_uninit
    {ea1 ea2 : BitVec 64} {dq1 : Dfrac} {bs1 : List (BitVec 8)} {len2 : Nat}
    {R2 : SepProp} [hR2 : SepEffFrag R2]
    {Q : SepProp}
    (hlen1_le : bs1.length ≤ 2 ^ 64) (hlen2_le : len2 ≤ 2 ^ 64)
    (hdisj : ∀ a : BitVec 64, (a - ea1).toNat < bs1.length → ¬ (a - ea2).toNat < len2) :
    (ptsTo ea1 dq1 bs1 ∗
      (ptsTo ea1 dq1 bs1 -∗ (R2 ∗ ptsToUninit ea2 len2 ∗ Q))) ⊢
    (ptsTo ea1 dq1 bs1 ∗ R2 ∗ ptsToUninit ea2 len2 ∗ (ptsTo ea1 dq1 bs1 -∗ Q)) :=
  @CoreGeneric.ptsTo_disjoint_wand_extract_uninit _ _ _ arm64LinuxCpuView
    ea1 ea2 dq1 bs1 len2 R2.raw hR2.effFrag Q.raw hlen1_le hlen2_le hdisj

private theorem arm64_machineRelPropOom_ptsTo_to_uninit {allowOom : Bool} {s : State} {ea : BitVec 64}
    {bs : List (BitVec 8)} {f : MachineFrag} (hlen : bs.length ≤ 2 ^ 64)
    (hrel : MachineRelPropOom allowOom s (fragPtsTo ea (.own 1) bs • f)) :
    MachineRelPropOom allowOom s (fragPtsToUninit ea bs.length • f) := by
  rcases hrel with ⟨hregs, htpidr, hdata, hcode, hanon, hbrk, hphys, hfds, hfdc, hstdin, hstdout, hstderr, hfs, hva, hsa, hsas, hexcl, hsm, hsp, hoom⟩
  refine ⟨hregs, htpidr, ?_, hcode, hanon, hbrk, hphys, hfds, hfdc, hstdin, hstdout, hstderr, hfs, hva, hsa, hsas, hexcl, hsm, hsp, hoom⟩
  intro a c hc
  change ((fragPtsToUninit ea bs.length).dataMem a) • (f.dataMem a) = some c at hc
  by_cases hidx : (a - ea).toNat < bs.length
  · let b := bs[(a - ea).toNat]'hidx
    have hfrag_q : (fragPtsTo ea (.own 1) bs).dataMem a =
        some (.inr (.own 1, Iris.toAgree (DiscreteVal.mk b))) := by
      simp only [fragPtsTo, hlen, hidx, ↓reduceIte, ↓reduceDIte, b]
    have hcell : ∀ c0,
        Iris.ORA.op (some (.inr (.own 1, Iris.toAgree (DiscreteVal.mk b)) : DataCellUR))
          (f.dataMem a) = some c0 → DataCellRel s.mem a c0 := by
      intro c0 hc0
      apply hdata a c0
      change (fragPtsTo ea (.own 1) bs).dataMem a • f.dataMem a = some c0
      rw [hfrag_q]; exact hc0
    obtain ⟨hbfa, hperm, hnlf, _⟩ := dataCellRel_op_own_one_frame_none hcell
    have hfrag_u : (fragPtsToUninit ea bs.length).dataMem a =
        some (.inl (.excl (DiscreteVal.mk .uninit))) := by
      simp only [fragPtsToUninit, hlen, hidx, ↓reduceIte]
    rw [hfrag_u, hbfa] at hc
    injection hc with hc_eq
    subst hc_eq
    exact ⟨hperm, hnlf⟩
  · have hfrag_u : (fragPtsToUninit ea bs.length).dataMem a = none := by
      simp only [fragPtsToUninit, hlen, hidx, ↓reduceIte]
    have hfrag_q : (fragPtsTo ea (.own 1) bs).dataMem a = none := by
      simp only [fragPtsTo, hlen, hidx, ↓reduceIte, ↓reduceDIte]
    apply hdata a c
    change (fragPtsTo ea (.own 1) bs).dataMem a • f.dataMem a = some c
    rw [hfrag_q]; rw [hfrag_u] at hc; exact hc

private theorem arm64_machineRelPropOom_setMem_writeBytes_uninit {allowOom : Bool}
    {s : State} {ea : BitVec 64} {newBs : List (BitVec 8)} {f : MachineFrag}
    (hrel : MachineRelPropOom allowOom s (fragPtsToUninit ea newBs.length • f)) :
    MachineRelPropOom allowOom (s.setMem (s.mem.writeBytes ea newBs))
      (fragPtsTo ea (.own 1) newBs • f) :=
  machineRelPropOomCore_of_strict_upd arm64LinuxCpuView rfl rfl rfl rfl rfl
    (fun a ha => by
      change (s.mem.writeBytes ea newBs).perm a = none
      rw [AtomSep.LinuxMem.writeBytes_perm]; exact ha)
    (fun _ hr => machineRelProp_setMem_writeBytes_uninit hr) hrel

private theorem linuxMemRelOom_of_mem_same_perm {cfg : VaSlotConfig} {allowOom : Bool}
    {m m' : Memory} {os : LinuxOsState} {f f' : LinuxMemFrag}
    (hperm : ∀ a, m'.perm a = m.perm a) (hanon : ∀ a, m'.isAnon a = m.isAnon a)
    (hfr : KeepsFrozen m m') (hcode : f'.codeMem = f.codeMem) (hos : f'.os = f.os)
    (hdata : ∀ a c, f'.dataMem a = some c → DataCellRel m' a c)
    (hrel : LinuxMemRelOom cfg allowOom m os f) :
    LinuxMemRelOom cfg allowOom m' os f' := by
  cases allowOom with
  | false => exact linuxMemRel_of_mem_same_perm hperm hanon hfr hcode hos hdata hrel
  | true =>
    rcases hrel with ⟨_, hc, ha, hbrkR, _, hfdsR, hfdcR, hsiR, hsoR, hseR, hfsR, hvaR, hsaR, hsasR, hsmR, hspR, hoomR⟩
    exact ⟨hdata, hcode ▸ AtomSep.LinuxMem.codeMem_rel_of_keepsFrozen hfr hc,
      hos ▸ fun a ag hag => let ⟨heq, han⟩ := ha a ag hag; ⟨heq, fun hmp => by rw [hanon]; exact han (by rwa [← hperm])⟩,
      hos ▸ hbrkR, trivial, hos ▸ hfdsR, hos ▸ hfdcR, hos ▸ hsiR, hos ▸ hsoR, hos ▸ hseR, hos ▸ hfsR,
      hos ▸ vaSlotsRelOomCore_mono_perm hvaR (fun a h => by rw [hperm]; exact h),
      hos ▸ hsaR, hos ▸ hsasR, hos ▸ hsmR, hos ▸ hspR, hos ▸ hoomR⟩

/-- Extract a disjoint byte-range `ptsToWritable ea2 len2` (plus effect bundle `R2`) out of a
    store-continuation wand inside `ExecAtEff`. -/
theorem execAtEff_ptsToWritable_disjoint_wand_extract
    {onExit : ProcessOutcome → List Effect → Prop}
    {pc ea1 ea2 : BitVec 64} {len1 len2 : Nat} {newBs1 : List (BitVec 8)}
    {R2 Q : SepProp} [hR2 : SepEffFrag R2]
    (hlen1 : newBs1.length = len1) (hlen1_le : len1 ≤ 2 ^ 64) (hlen2_le : len2 ≤ 2 ^ 64)
    (hdisj : ∀ a : BitVec 64, (a - ea1).toNat < len1 → ¬ (a - ea2).toNat < len2) :
    (ptsToWritable ea1 len1 ∗
      (ptsTo ea1 .full newBs1 -∗ (R2 ∗ ptsToWritable ea2 len2 ∗ Q)) ∗
      ((ptsToWritable ea1 len1 ∗ R2 ∗ ptsToWritable ea2 len2 ∗ (ptsTo ea1 .full newBs1 -∗ Q)) -∗
        ExecAtEff onExit pc)) ⊢
      ExecAtEff onExit pc := by
  refine @CoreGeneric.execAtEff_ptsToWritable_disjoint_wand_extract _ _ _ arm64EffArch onExit
    pc ea1 ea2 len1 len2 newBs1 R2.raw Q.raw hR2.effFrag hlen1 hlen1_le hlen2_le hdisj ?_
  intro allowOom s0 f hva hsig hrel
  have hUninit : MachineRelPropOom allowOom s0 (fragPtsToUninit ea1 newBs1.length • f) := by
    rw [hlen1]
    rcases hrel with hu | ⟨bsOld, hlenOld, hp⟩
    · exact hu
    · rw [← hlenOld]
      exact arm64_machineRelPropOom_ptsTo_to_uninit (hlenOld ▸ hlen1_le) hp
  exact ⟨s0.setMem (s0.mem.writeBytes ea1 newBs1),
    AtomSep.LinuxMem.writeBytes_userVaMapped hva ea1 newBs1,
    hsig,
    arm64_machineRelPropOom_setMem_writeBytes_uninit hUninit⟩

/-- Outer-`bupd` variant of `execAtEff_ptsToWritable_disjoint_wand_extract`: extracts a disjoint
    byte-range `ptsToWritable ea2 len2` (plus effect bundle `R2`) across an outer `|==>` update
    inside a store-continuation wand inside `ExecAtEff`. -/
theorem execAtEff_ptsToWritable_disjoint_wand_extract_bupd_outer
    {onExit : ProcessOutcome → List Effect → Prop}
    {pc ea1 ea2 : BitVec 64} {len1 len2 : Nat} {newBs1 : List (BitVec 8)}
    {R2 Q : SepProp} [hR2 : SepEffFrag R2]
    (hlen1 : newBs1.length = len1) (hlen1_le : len1 ≤ 2 ^ 64) (hlen2_le : len2 ≤ 2 ^ 64)
    (hdisj : ∀ a : BitVec 64, (a - ea1).toNat < len1 → ¬ (a - ea2).toNat < len2) :
    (ptsToWritable ea1 len1 ∗
      (ptsTo ea1 .full newBs1 -∗ |==> (R2 ∗ ptsToWritable ea2 len2 ∗ Q)) ∗
      ((ptsToWritable ea1 len1 ∗ R2 ∗ ptsToWritable ea2 len2 ∗ (ptsTo ea1 .full newBs1 -∗ |==> Q)) -∗
        ExecAtEff onExit pc)) ⊢
      ExecAtEff onExit pc := by
  refine @CoreGeneric.execAtEff_ptsToWritable_disjoint_wand_extract_bupd_outer _ _ _ arm64EffArch onExit
    pc ea1 ea2 len1 len2 newBs1 R2.raw Q.raw hR2.effFrag hlen1 hlen1_le hlen2_le hdisj ?_
  intro allowOom s0 f hva hsig hrel
  have hUninit : MachineRelPropOom allowOom s0 (fragPtsToUninit ea1 newBs1.length • f) := by
    rw [hlen1]
    rcases hrel with hu | ⟨bsOld, hlenOld, hp⟩
    · exact hu
    · rw [← hlenOld]
      exact arm64_machineRelPropOom_ptsTo_to_uninit (hlenOld ▸ hlen1_le) hp
  refine ⟨s0.setMem (s0.mem.writeBytes ea1 newBs1),
    AtomSep.LinuxMem.writeBytes_userVaMapped hva ea1 newBs1,
    hsig,
    arm64_machineRelPropOom_setMem_writeBytes_uninit hUninit,
    ?_⟩
  intro f1_old fOut hf1Cases hfOutNone hRel1 hRelOut
  have hlen64 : newBs1.length ≤ 2 ^ 64 := hlen1.symm ▸ hlen1_le
  have hRel1Data : ∀ a c, f1_old.dataMem a = some c → DataCellRel s0.mem a c :=
    hRel1.2.2.1
  have hPermRw : ∀ a, (a - ea1).toNat < newBs1.length → s0.mem.perm a = some Perm.rw := by
    intro a ha
    have ha1 : (a - ea1).toNat < len1 := hlen1 ▸ ha
    rcases hf1Cases with rfl | ⟨bsOld, hlenOld, rfl⟩
    · obtain ⟨hperm, _⟩ := hRel1Data a (.inl (.excl ⟨.uninit⟩)) (by
        dsimp only [fragPtsToUninitCore]; simp only [hlen1_le, ha1, ↓reduceIte])
      exact hperm
    · have hlt : (a - ea1).toNat < bsOld.length := hlenOld.symm ▸ ha1
      have hle : bsOld.length ≤ 2 ^ 64 := hlenOld.symm ▸ hlen1_le
      obtain ⟨_, _, _, _, _, hperm⟩ := hRel1Data a (.inr (.own 1, Iris.toAgree ⟨bsOld[(a - ea1).toNat]'hlt⟩)) (by
        dsimp only [fragPtsToCore]; simp only [hle, hlt, ↓reduceIte, ↓reduceDIte])
      exact hperm
  have hF1NonData : f1_old.regs = none ∧ f1_old.tpidr = none ∧
      f1_old.codeMem = (fun _ => none) ∧ f1_old.exclBound = Iris.UORA.unit ∧ f1_old.os = {} := by
    rcases hf1Cases with rfl | ⟨bsOld, _, rfl⟩ <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hF1OutData : ∀ a, ¬ (a - ea1).toNat < len1 → f1_old.dataMem a = none := by
    intro a hout
    rcases hf1Cases with rfl | ⟨bsOld, hlenOld, rfl⟩
    · dsimp only [fragPtsToUninitCore]; simp only [hlen1_le, hout, ↓reduceIte]
    · dsimp only [fragPtsToCore]
      have hle : bsOld.length ≤ 2 ^ 64 := hlenOld.symm ▸ hlen1_le
      have hlt : ¬ (a - ea1).toNat < bsOld.length := by rw [hlenOld]; exact hout
      simp only [hle, hlt, ↓reduceIte, ↓reduceDIte]
  rw [machineRelPropOomCore_iff_linux] at hRelOut ⊢
  rcases hRelOut with ⟨hRegs, hTpidr, hExcl, hLin⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · change ExclOptRel (fun rb => MachineRegs.ofState s0 = rb) (Iris.ORA.op f1_old.regs fOut.regs)
    rw [hF1NonData.1]
    change ExclOptRel (fun rb => MachineRegs.ofState s0 = rb) fOut.regs
    simpa [arm64EffArch, arm64LinuxCpuView, MachineRegs.ofState_setMem] using hRegs
  · change DfracAgreeOptRel s0.tpidrEl0 (Iris.ORA.op f1_old.tpidr fOut.tpidr)
    rw [hF1NonData.2.1]; exact hTpidr
  · intro k hk
    change (f1_old.exclBound • fOut.exclBound).bound = some k at hk
    rw [hF1NonData.2.2.2.1, Iris.UORA.unit_left_id] at hk
    exact hExcl k hk
  · refine linuxMemRelOom_of_mem_same_perm
      (fun a => (AtomSep.LinuxMem.writeBytes_perm s0.mem ea1 newBs1 a).symm)
      (fun a => (AtomSep.LinuxMem.writeBytes_anon s0.mem ea1 newBs1 a).symm)
      ?_ ?_ ?_ ?_ hLin
    · intro a hfr
      rw [AtomSep.LinuxMem.writeBytes_perm] at hfr
      have hout : ¬ (a - ea1).toNat < newBs1.length := by
        intro hin
        have hrw := hPermRw a hin
        rw [hrw] at hfr; cases hfr
      exact (AtomSep.LinuxMem.writeBytes_cells_out s0.mem ea1 newBs1 hlen64 hout).symm
    · funext a; change f1_old.codeMem a • fOut.codeMem a = fOut.codeMem a
      rw [hF1NonData.2.2.1]; rfl
    · change f1_old.os • fOut.os = fOut.os
      rw [hF1NonData.2.2.2.2]; exact Iris.UORA.unit_left_id
    · intro a c hc
      change f1_old.dataMem a • fOut.dataMem a = some c at hc
      by_cases hIn : (a - ea1).toNat < len1
      · rw [hfOutNone a hIn] at hc
        have h1 : f1_old.dataMem a = some c := by
          cases hf : f1_old.dataMem a with
          | none => rw [hf] at hc; cases hc
          | some c' => rw [hf] at hc; exact hc
        exact hRel1Data a c h1
      · rw [hF1OutData a hIn] at hc
        have hOut : fOut.dataMem a = some c := hc
        have hout' : ¬ (a - ea1).toNat < newBs1.length := by rw [hlen1]; exact hIn
        have hLinData : ∀ a c, fOut.dataMem a = some c → DataCellRel (s0.mem.writeBytes ea1 newBs1) a c :=
          by rcases hLin with ⟨hd, _⟩; exact hd
        exact AtomSep.LinuxMem.dataCellRel_congr_cells
          (AtomSep.LinuxMem.writeBytes_cells_out s0.mem ea1 newBs1 hlen64 hout').symm
          (hLinData a c hOut)

/-- Basic-update variant of `execAtEff_ptsToWritable_disjoint_wand_extract`: extracts a disjoint
    byte-range `ptsToWritable ea2 len2` (plus effect bundle `R2`) across a `|==>` update inside a
    store-continuation wand inside `ExecAtEff`. -/
theorem execAtEff_ptsToWritable_disjoint_wand_extract_bupd
    {onExit : ProcessOutcome → List Effect → Prop}
    {pc ea1 ea2 : BitVec 64} {len1 len2 : Nat} {newBs1 : List (BitVec 8)}
    {R2 Q : SepProp} [hR2 : SepEffFrag R2]
    (hlen1 : newBs1.length = len1) (hlen1_le : len1 ≤ 2 ^ 64) (hlen2_le : len2 ≤ 2 ^ 64)
    (hdisj : ∀ a : BitVec 64, (a - ea1).toNat < len1 → ¬ (a - ea2).toNat < len2) :
    (ptsToWritable ea1 len1 ∗
      (ptsTo ea1 .full newBs1 -∗ (R2 ∗ |==> (ptsToWritable ea2 len2 ∗ Q))) ∗
      ((ptsToWritable ea1 len1 ∗ R2 ∗ ptsToWritable ea2 len2 ∗ (ptsTo ea1 .full newBs1 -∗ |==> Q)) -∗
        ExecAtEff onExit pc)) ⊢
      ExecAtEff onExit pc := by
  refine Entails.trans ?_
    (execAtEff_ptsToWritable_disjoint_wand_extract_bupd_outer (R2 := R2) (Q := Q)
      hlen1 hlen1_le hlen2_le hdisj)
  refine sepConj_mono_right _ (sepConj_mono_left _ (sepImp_mono (Entails.refl _) ?_))
  exact bupd_frame_l R2 (ptsToWritable ea2 len2 ∗ Q)

/-! ## Generic `Arm64.Program` Operational Anchor (`ExecAtProg`, `ReachesProg`) & Lifting -/

/-- Every machine state admits at least one `Syscall.standard` transition (useful when proving
    step totality for custom `Program`s extending `Syscall.standard`). -/
theorem syscall_standard_exists (s : State) : ∃ sRaw, Syscall.standard s sRaw :=
  syscall_standard_total s

/-- Every `.Running` state admits at least one `Step Program.pureMem` transition. -/
theorem step_pureMem_total {s : State} (hrun : s.status = .Running) :
    ∃ s', Step Program.pureMem s s' :=
  step_pureMem_exists_of_running hrun

/-- Continuation-passing operational execution anchor at `pc` over an arbitrary `prog : Program`,
    sharing the exact same sealed `SepProp` carrier as `ExecAt`. -/
def ExecAtProg (prog : Program) (hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s')
    (onExit : ProcessOutcome → Prop) (pc : BitVec 64) : SepProp :=
  ⟨CoreGeneric.ExecAt (arm64ModelArchProg prog hstep) onExit pc⟩

@[simp] private theorem ExecAtProg_toU (prog : Program)
    (hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s')
    (onExit : ProcessOutcome → Prop) (pc : BitVec 64) :
    (ExecAtProg prog hstep onExit pc).toU = ExecAtRawProg prog hstep onExit pc :=
  CoreGeneric.ExecAt_toU (arm64ModelArchProg prog hstep) onExit pc

/-- Continuation-passing total-correctness Hoare judgment over an arbitrary `prog : Program`. -/
def ReachesProg (prog : Program) (hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s')
    (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (P : SepProp) (post : BitVec 64 → SepProp) :
    Prop :=
  CoreGeneric.Reaches (arm64ModelArchProg prog hstep) onExit pc P.raw (fun pc' => (post pc').raw)

private theorem ReachesProg_eq_raw (prog : Program)
    (hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s')
    (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (P : SepProp) (post : BitVec 64 → SepProp) :
    ReachesProg prog hstep onExit pc P post =
      ReachesRawCore (arm64ModelArchProg prog hstep) onExit pc P.toU (fun pc' => (post pc').toU) := by
  have h1 : ReachesProg prog hstep onExit pc P post =
      ((P ∗ (∀ₛ pc', post pc' -∗ ExecAtProg prog hstep onExit pc')) ⊢ ExecAtProg prog hstep onExit pc) :=
    CoreGeneric.Reaches_eq_raw (arm64ModelArchProg prog hstep) onExit pc P.raw (fun pc' => (post pc').raw)
  rw [h1, Entails_unseal, sepConj_toU, sepForall_toU]
  simp only [sepImp_toU, ExecAtProg_toU]
  rfl

private theorem Reaches_eq_raw_core (onExit : ProcessOutcome → Prop) (pc : BitVec 64)
    (P : SepProp) (post : BitVec 64 → SepProp) :
    Reaches onExit pc P post =
      ReachesRawCore arm64ModelArch onExit pc P.toU (fun pc' => (post pc').toU) := by
  rw [Reaches_unseal, Entails_unseal, sepConj_toU, sepForall_toU]
  simp only [sepImp_toU, ExecAt_toU]
  rfl

namespace ExecAtProg

theorem bupd {prog : Program} {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} :
    (|==> ExecAtProg prog hstep onExit pc) ⊢ ExecAtProg prog hstep onExit pc :=
  CoreGeneric.ExecAt.bupd (A := arm64ModelArchProg prog hstep)

theorem intro_exclFuel {prog : Program} {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P : SepProp}
    (h : ∀ k : Nat, (exclFuel k ∗ P) ⊢ ExecAtProg prog hstep onExit pc) :
    P ⊢ ExecAtProg prog hstep onExit pc :=
  CoreGeneric.ExecAt.intro_exclFuel (A := arm64ModelArchProg prog hstep) h

theorem materialize_uninit {prog : Program} {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P : SepProp}
    (addr : BitVec 64) (len : Nat)
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      (ptsTo addr .full bs ∗ P) ⊢ ExecAtProg prog hstep onExit pc) :
    (ptsToUninit addr len ∗ P) ⊢ ExecAtProg prog hstep onExit pc :=
  CoreGeneric.ExecAt.materialize_uninit (A := arm64ModelArchProg prog hstep) addr len h

theorem bupd_left {prog : Program} {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P Q : SepProp}
    (hupd : P ⊢ |==> Q) (hexec : Q ⊢ ExecAtProg prog hstep onExit pc) :
    P ⊢ ExecAtProg prog hstep onExit pc :=
  CoreGeneric.ExecAt.bupd_left (A := arm64ModelArchProg prog hstep) hupd hexec

theorem bupd_in_pre {prog : Program} {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P Pre A B : SepProp}
    (hpull : P ⊢ Pre ∗ A) (hupd : A ⊢ |==> B)
    (hcont : (Pre ∗ B) ⊢ ExecAtProg prog hstep onExit pc) :
    P ⊢ ExecAtProg prog hstep onExit pc :=
  CoreGeneric.ExecAt.bupd_in_pre (A := arm64ModelArchProg prog hstep) hpull hupd hcont

theorem bupd_in_pre_left {prog : Program} {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P Pre A B : SepProp}
    (hpull : P ⊢ A ∗ Pre) (hupd : A ⊢ |==> B)
    (hcont : (B ∗ Pre) ⊢ ExecAtProg prog hstep onExit pc) :
    P ⊢ ExecAtProg prog hstep onExit pc :=
  CoreGeneric.ExecAt.bupd_in_pre_left (A := arm64ModelArchProg prog hstep) hpull hupd hcont

theorem bupd_elim {prog : Program} {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P : SepProp}
    (h : P ⊢ ExecAtProg prog hstep onExit pc) :
    (|==> P) ⊢ ExecAtProg prog hstep onExit pc :=
  CoreGeneric.ExecAt.bupd_elim (A := arm64ModelArchProg prog hstep) h

theorem bupd_elim_pre {prog : Program} {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp}
    (h : (P ∗ R) ⊢ ExecAtProg prog hstep onExit pc) :
    ((|==> P) ∗ R) ⊢ ExecAtProg prog hstep onExit pc :=
  CoreGeneric.ExecAt.bupd_elim_pre (A := arm64ModelArchProg prog hstep) h

theorem bupd_elim_pre_right {prog : Program} {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {R P : SepProp}
    (h : (R ∗ P) ⊢ ExecAtProg prog hstep onExit pc) :
    (R ∗ (|==> P)) ⊢ ExecAtProg prog hstep onExit pc :=
  CoreGeneric.ExecAt.bupd_elim_pre_right (A := arm64ModelArchProg prog hstep) h

theorem mono {prog : Program} {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    {onExit1 onExit2 : ProcessOutcome → Prop}
    (himp : ∀ out, onExit1 out → onExit2 out) (pc : BitVec 64) :
    ExecAtProg prog hstep onExit1 pc ⊢ ExecAtProg prog hstep onExit2 pc :=
  CoreGeneric.ExecAt.mono (A := arm64ModelArchProg prog hstep) himp pc

theorem pure_left {prog : Program} {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {φ : Prop} {P : SepProp}
    (h : φ → (P ⊢ ExecAtProg prog hstep onExit pc)) :
    (⌜φ⌝ ∗ P) ⊢ ExecAtProg prog hstep onExit pc :=
  CoreGeneric.ExecAt.pure_left (A := arm64ModelArchProg prog hstep) h

theorem exists_left {α : Sort _} {prog : Program}
    {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {Φ : α → SepProp}
    (h : ∀ x, Φ x ⊢ ExecAtProg prog hstep onExit pc) :
    (∃ₛ x, Φ x) ⊢ ExecAtProg prog hstep onExit pc :=
  CoreGeneric.ExecAt.exists_left (A := arm64ModelArchProg prog hstep) h

theorem frame_drop {prog : Program} {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P : SepProp} (R : SepProp)
    (h : P ⊢ ExecAtProg prog hstep onExit pc) :
    (P ∗ R) ⊢ ExecAtProg prog hstep onExit pc :=
  CoreGeneric.ExecAt.frame_drop (A := arm64ModelArchProg prog hstep) R.raw h

end ExecAtProg

namespace ReachesProg

theorem iff_execAt {prog : Program} {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P : SepProp}
    {post : BitVec 64 → SepProp} :
    ReachesProg prog hstep onExit pc P post ↔
      ((P ∗ (∀ₛ pc', post pc' -∗ ExecAtProg prog hstep onExit pc')) ⊢
        ExecAtProg prog hstep onExit pc) :=
  CoreGeneric.Reaches.iff_execAt (A := arm64ModelArchProg prog hstep)

theorem refl {prog : Program} {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (P : SepProp) :
    ReachesProg prog hstep onExit pc P (fun pc' => ⌜pc' = pc⌝ ∗ P) :=
  CoreGeneric.Reaches.refl (A := arm64ModelArchProg prog hstep) onExit pc P.raw

theorem refl_post {prog : Program} {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (post : BitVec 64 → SepProp) :
    ReachesProg prog hstep onExit pc (post pc) post :=
  CoreGeneric.Reaches.refl_post (A := arm64ModelArchProg prog hstep) onExit pc (fun pc' => (post pc').raw)

theorem conseq {prog : Program} {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P P' : SepProp}
    {post post' : BitVec 64 → SepProp}
    (hpre : P ⊢ P') (hpost : ∀ pc', post' pc' ⊢ post pc')
    (h : ReachesProg prog hstep onExit pc P' post') :
    ReachesProg prog hstep onExit pc P post :=
  CoreGeneric.Reaches.conseq (A := arm64ModelArchProg prog hstep) hpre hpost h

theorem mono_pre {prog : Program} {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P P' : SepProp}
    {post : BitVec 64 → SepProp}
    (hpre : P ⊢ P') (h : ReachesProg prog hstep onExit pc P' post) :
    ReachesProg prog hstep onExit pc P post :=
  CoreGeneric.Reaches.mono_pre (A := arm64ModelArchProg prog hstep) hpre h

theorem mono_post {prog : Program} {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P : SepProp}
    {post post' : BitVec 64 → SepProp}
    (hpost : ∀ pc', post' pc' ⊢ post pc') (h : ReachesProg prog hstep onExit pc P post') :
    ReachesProg prog hstep onExit pc P post :=
  CoreGeneric.Reaches.mono_post (A := arm64ModelArchProg prog hstep) hpost h

theorem frame {prog : Program} {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P : SepProp}
    {post : BitVec 64 → SepProp} (R : SepProp)
    (h : ReachesProg prog hstep onExit pc P post) :
    ReachesProg prog hstep onExit pc (P ∗ R) (fun pc' => post pc' ∗ R) :=
  CoreGeneric.Reaches.frame (A := arm64ModelArchProg prog hstep) R.raw h

theorem frame_left {prog : Program} {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P : SepProp}
    {post : BitVec 64 → SepProp} (L : SepProp)
    (h : ReachesProg prog hstep onExit pc P post) :
    ReachesProg prog hstep onExit pc (L ∗ P) (fun pc' => L ∗ post pc') :=
  CoreGeneric.Reaches.frame_left (A := arm64ModelArchProg prog hstep) L.raw h

theorem trans {prog : Program} {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P : SepProp}
    {mid post : BitVec 64 → SepProp}
    (h1 : ReachesProg prog hstep onExit pc P mid)
    (h2 : ∀ pc1, ReachesProg prog hstep onExit pc1 (mid pc1) post) :
    ReachesProg prog hstep onExit pc P post :=
  CoreGeneric.Reaches.trans (A := arm64ModelArchProg prog hstep) h1 h2

theorem bind {prog : Program} {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P : SepProp}
    {mid post : BitVec 64 → SepProp}
    (h1 : ReachesProg prog hstep onExit pc P mid)
    (h2 : ∀ pc1, ReachesProg prog hstep onExit pc1 (mid pc1) post) :
    ReachesProg prog hstep onExit pc P post :=
  CoreGeneric.Reaches.bind (A := arm64ModelArchProg prog hstep) h1 h2

theorem pure_left {prog : Program} {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {φ : Prop} {P : SepProp}
    {post : BitVec 64 → SepProp} (h : φ → ReachesProg prog hstep onExit pc P post) :
    ReachesProg prog hstep onExit pc (⌜φ⌝ ∗ P) post :=
  CoreGeneric.Reaches.pure_left (A := arm64ModelArchProg prog hstep) h

theorem assert_pure {prog : Program} {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {φ : Prop} {P : SepProp}
    {post : BitVec 64 → SepProp} (hφ : P ⊢ ⌜φ⌝)
    (h : φ → ReachesProg prog hstep onExit pc P post) :
    ReachesProg prog hstep onExit pc P post :=
  CoreGeneric.Reaches.assert_pure (A := arm64ModelArchProg prog hstep) hφ h

theorem exists_left {α : Sort _} {prog : Program}
    {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {Φ : α → SepProp}
    {post : BitVec 64 → SepProp} (h : ∀ x, ReachesProg prog hstep onExit pc (Φ x) post) :
    ReachesProg prog hstep onExit pc (∃ₛ x, Φ x) post :=
  CoreGeneric.Reaches.exists_left (A := arm64ModelArchProg prog hstep) h

theorem false_left {prog : Program} {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (post : BitVec 64 → SepProp) :
    ReachesProg prog hstep onExit pc ⌜False⌝ post :=
  CoreGeneric.Reaches.false_left (A := arm64ModelArchProg prog hstep) onExit pc (fun pc' => (post pc').raw)

theorem dupl_pers {prog : Program} {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {C P : SepProp} [hc : SepPersistent C]
    {post : BitVec 64 → SepProp} (h : ReachesProg prog hstep onExit pc (C ∗ C ∗ P) post) :
    ReachesProg prog hstep onExit pc (C ∗ P) post :=
  @CoreGeneric.Reaches.dupl_pers _ _ _ (arm64ModelArchProg prog hstep) _ _ C.raw P.raw ⟨hc.persistent⟩ _ h

theorem bupd_left {prog : Program} {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P Q : SepProp} {post : BitVec 64 → SepProp}
    (hupd : P ⊢ |==> Q) (h : ReachesProg prog hstep onExit pc Q post) :
    ReachesProg prog hstep onExit pc P post :=
  CoreGeneric.Reaches.bupd_left (A := arm64ModelArchProg prog hstep) hupd h

theorem bupd_in_pre {prog : Program} {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P Pre A B : SepProp}
    {post : BitVec 64 → SepProp} (hpull : P ⊢ Pre ∗ A) (hupd : A ⊢ |==> B)
    (hcont : ReachesProg prog hstep onExit pc (Pre ∗ B) post) :
    ReachesProg prog hstep onExit pc P post :=
  CoreGeneric.Reaches.bupd_in_pre (A := arm64ModelArchProg prog hstep) hpull hupd hcont

theorem bupd_in_pre_left {prog : Program} {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P Pre A B : SepProp}
    {post : BitVec 64 → SepProp} (hpull : P ⊢ A ∗ Pre) (hupd : A ⊢ |==> B)
    (hcont : ReachesProg prog hstep onExit pc (B ∗ Pre) post) :
    ReachesProg prog hstep onExit pc P post :=
  CoreGeneric.Reaches.bupd_in_pre_left (A := arm64ModelArchProg prog hstep) hpull hupd hcont

theorem bupd_elim {prog : Program} {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P : SepProp} {post : BitVec 64 → SepProp}
    (h : ReachesProg prog hstep onExit pc P post) :
    ReachesProg prog hstep onExit pc (|==> P) post :=
  CoreGeneric.Reaches.bupd_elim (A := arm64ModelArchProg prog hstep) h

theorem bupd_elim_pre {prog : Program} {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P R : SepProp} {post : BitVec 64 → SepProp}
    (h : ReachesProg prog hstep onExit pc (P ∗ R) post) :
    ReachesProg prog hstep onExit pc ((|==> P) ∗ R) post :=
  CoreGeneric.Reaches.bupd_elim_pre (A := arm64ModelArchProg prog hstep) h

theorem bupd_elim_pre_right {prog : Program} {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {R P : SepProp} {post : BitVec 64 → SepProp}
    (h : ReachesProg prog hstep onExit pc (R ∗ P) post) :
    ReachesProg prog hstep onExit pc (R ∗ (|==> P)) post :=
  CoreGeneric.Reaches.bupd_elim_pre_right (A := arm64ModelArchProg prog hstep) h

theorem materialize_uninit {prog : Program} {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {R : SepProp} {post : BitVec 64 → SepProp}
    (addr : BitVec 64) (len : Nat)
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      ReachesProg prog hstep onExit pc (ptsTo addr .full bs ∗ R) post) :
    ReachesProg prog hstep onExit pc (ptsToUninit addr len ∗ R) post :=
  CoreGeneric.Reaches.materialize_uninit (A := arm64ModelArchProg prog hstep) addr len h

theorem bupd_post {prog : Program} {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P : SepProp} {post : BitVec 64 → SepProp}
    (h : ReachesProg prog hstep onExit pc P (fun pc' => |==> post pc')) :
    ReachesProg prog hstep onExit pc P post :=
  CoreGeneric.Reaches.bupd_post (A := arm64ModelArchProg prog hstep) h

theorem of_execAt {prog : Program} {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P : SepProp} (post : BitVec 64 → SepProp)
    (h : P ⊢ ExecAtProg prog hstep onExit pc) :
    ReachesProg prog hstep onExit pc P post :=
  CoreGeneric.Reaches.of_execAt (A := arm64ModelArchProg prog hstep) (fun pc' => (post pc').raw) h

theorem to_execAt {prog : Program} {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {P : SepProp} {post : BitVec 64 → SepProp}
    (h : ReachesProg prog hstep onExit pc P post)
    (hcont : ∀ pc', post pc' ⊢ ExecAtProg prog hstep onExit pc') :
    P ⊢ ExecAtProg prog hstep onExit pc :=
  CoreGeneric.Reaches.to_execAt (A := arm64ModelArchProg prog hstep) h hcont

theorem loop_wf {α : Type _} {r : α → α → Prop} (hwf : WellFounded r)
    {prog : Program} {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    {onExit : ProcessOutcome → Prop} {inv : α → BitVec 64 → SepProp} {post : BitVec 64 → SepProp}
    (hstep_body : ∀ a pc,
      ReachesProg prog hstep onExit pc (inv a pc)
        (fun pc' => post pc' ∨ₛ ∃ₛ a', ⌜r a' a⌝ ∗ inv a' pc'))
    (a0 : α) (pc0 : BitVec 64) :
    ReachesProg prog hstep onExit pc0 (inv a0 pc0) post :=
  CoreGeneric.Reaches.loop_wf (A := arm64ModelArchProg prog hstep) hwf
    (inv := fun a pc => (inv a pc).raw) (post := fun pc => (post pc).raw) hstep_body a0 pc0

theorem loop {α : Type _} (measure : α → Nat)
    {prog : Program} {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    {onExit : ProcessOutcome → Prop} {inv : α → BitVec 64 → SepProp} {post : BitVec 64 → SepProp}
    (hstep_body : ∀ a pc,
      ReachesProg prog hstep onExit pc (inv a pc)
        (fun pc' => post pc' ∨ₛ ∃ₛ a', ⌜measure a' < measure a⌝ ∗ inv a' pc'))
    (a0 : α) (pc0 : BitVec 64) :
    ReachesProg prog hstep onExit pc0 (inv a0 pc0) post :=
  CoreGeneric.Reaches.loop (A := arm64ModelArchProg prog hstep) measure
    (inv := fun a pc => (inv a pc).raw) (post := fun pc => (post pc).raw) hstep_body a0 pc0

/-- Weaken the exit postcondition of a `ReachesProg` judgment (requires `SepNoStop` on `P` and `post`). -/
theorem mono_exit {prog : Program} {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    {onExit1 onExit2 : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp}
    [hp : SepNoStop P] [hpost : ∀ pc', SepNoStop (post pc')]
    (himp : ∀ out, onExit1 out → onExit2 out)
    (h : ReachesProg prog hstep onExit1 pc P post) :
    ReachesProg prog hstep onExit2 pc P post := by
  rw [ReachesProg_eq_raw] at h ⊢
  exact reachesRaw_prog_lift (prog1 := prog) (prog2 := prog) (hstep1 := hstep) (hstep2 := hstep)
    hp.noStop (fun pc' => (hpost pc').noStop) himp (fun _ _ _ hs => hs) h

end ReachesProg

/-- Lift `ExecAt` (`Program.pureMem`) to `ExecAtProg prog` whenever `Step prog` agrees with
    `Step Program.pureMem` on all states whose `Program.pureMem`-successors are non-`.Exception`. -/
theorem execAt_lift_prog (prog : Program)
    (hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s')
    (hagree : ∀ s,
      (∀ s1, Step Program.pureMem s s1 → ∀ msg, s1.status ≠ .Exception msg) →
      ∀ s', Step prog s s' → Step Program.pureMem s s')
    (onExit : ProcessOutcome → Prop) (pc : BitVec 64) :
    ExecAt onExit pc ⊢ ExecAtProg prog hstep onExit pc := by
  rw [Entails_unseal, ExecAt_toU, ExecAtProg_toU]
  exact execAtRaw_prog_lift (prog1 := Program.pureMem)
    (hstep1 := fun _ h => step_pureMem_exists_of_running h) (fun _ h => h) hagree pc

/-- Lift any `Reaches` judgment under `Program.pureMem` (with `[SepNoStop P]` and
    `[∀ pc', SepNoStop (post pc')]`) to `ReachesProg prog` whenever `Step prog` agrees with
    `Step Program.pureMem` on all states whose `Program.pureMem`-successors are non-`.Exception`. -/
theorem reaches_lift_prog (prog : Program)
    (hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s')
    (hagree : ∀ s,
      (∀ s1, Step Program.pureMem s s1 → ∀ msg, s1.status ≠ .Exception msg) →
      ∀ s', Step prog s s' → Step Program.pureMem s s')
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp}
    [hp : SepNoStop P] [hpost : ∀ pc', SepNoStop (post pc')]
    (h : Reaches onExit pc P post) :
    ReachesProg prog hstep onExit pc P post := by
  rw [Reaches_eq_raw_core] at h
  rw [ReachesProg_eq_raw]
  exact reachesRaw_prog_lift (prog1 := Program.pureMem)
    (hstep1 := fun _ h => step_pureMem_exists_of_running h)
    hp.noStop (fun pc' => (hpost pc').noStop) (fun _ h => h) hagree h

/-- Weaken the exit postcondition of a `Reaches` judgment under `Program.pureMem`. -/
theorem Reaches.mono_exit {onExit1 onExit2 : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepProp} {post : BitVec 64 → SepProp}
    [hp : SepNoStop P] [hpost : ∀ pc', SepNoStop (post pc')]
    (himp : ∀ out, onExit1 out → onExit2 out)
    (h : Reaches onExit1 pc P post) :
    Reaches onExit2 pc P post := by
  rw [Reaches_eq_raw_core] at h ⊢
  exact reachesRaw_prog_lift (prog1 := Program.pureMem) (prog2 := Program.pureMem)
    (hstep1 := fun _ h => step_pureMem_exists_of_running h)
    (hstep2 := fun _ h => step_pureMem_exists_of_running h)
    hp.noStop (fun pc' => (hpost pc').noStop) himp (fun _ _ _ hs => hs) h

/-! ### Initial-State & ELF Process Adequacy for Arbitrary `prog : Program` -/

theorem stateBaseWorldAt_adequacy_prog (prog : Program)
    (hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s')
    (g : VaGranularity) {onExit : ProcessOutcome → Prop} {oom : State → Prop}
    {s0 : State} {entryPc : BitVec 64}
    (hrun : s0.status = .Running) (hpc : s0.pc = entryPc) (hva : UserVaMappedMem s0.mem)
    (hexec : stateBaseWorldAt g s0 ⊢ ExecAtProg prog hstep onExit entryPc)
    (hsig : SigStateInvState s0 := by decide)
    (hstd : s0.fs.stdioClosed = 0#3 := by
      first
      | rfl
      | (with_reducible assumption)
      | (apply _root_.AtomSep.loadState_stdioClosed_of_eq; (with_reducible assumption); rfl)
      | (apply _root_.AtomSep.fs_stdioClosed_of_initFsState; (with_reducible assumption); rfl))
    (hfd1 : ∃ d, s0.fs.fds 1#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      first
      | exact ⟨stdioOutFd, rfl, rfl, rfl⟩
      | (with_reducible assumption)
      | (apply _root_.AtomSep.loadState_stdioFd1_of_eq; (with_reducible assumption); rfl)
      | (apply _root_.AtomSep.fs_stdioFd1_of_initFsState; (with_reducible assumption); rfl))
    (hfd2 : ∃ d, s0.fs.fds 2#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      first
      | exact ⟨stdioOutFd, rfl, rfl, rfl⟩
      | (with_reducible assumption)
      | (apply _root_.AtomSep.loadState_stdioFd2_of_eq; (with_reducible assumption); rfl)
      | (apply _root_.AtomSep.fs_stdioFd2_of_initFsState; (with_reducible assumption); rfl)) :
    ProcessRunsTo prog s0 onExit oom :=
  CoreGeneric.stateBaseWorldAt_adequacy (arm64ModelArchProg prog hstep) g hrun hpc hva hexec hsig hstd hfd1 hfd2

theorem stateBaseWorld_adequacy_prog (prog : Program)
    (hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s')
    {onExit : ProcessOutcome → Prop} {oom : State → Prop} {s0 : State} {entryPc : BitVec 64}
    (hrun : s0.status = .Running) (hpc : s0.pc = entryPc) (hva : UserVaMappedMem s0.mem)
    (hexec : stateBaseWorld s0 ⊢ ExecAtProg prog hstep onExit entryPc)
    (hsig : SigStateInvState s0 := by decide)
    (hstd : s0.fs.stdioClosed = 0#3 := by
      first
      | rfl
      | (with_reducible assumption)
      | (apply _root_.AtomSep.loadState_stdioClosed_of_eq; (with_reducible assumption); rfl)
      | (apply _root_.AtomSep.fs_stdioClosed_of_initFsState; (with_reducible assumption); rfl))
    (hfd1 : ∃ d, s0.fs.fds 1#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      first
      | exact ⟨stdioOutFd, rfl, rfl, rfl⟩
      | (with_reducible assumption)
      | (apply _root_.AtomSep.loadState_stdioFd1_of_eq; (with_reducible assumption); rfl)
      | (apply _root_.AtomSep.fs_stdioFd1_of_initFsState; (with_reducible assumption); rfl))
    (hfd2 : ∃ d, s0.fs.fds 2#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      first
      | exact ⟨stdioOutFd, rfl, rfl, rfl⟩
      | (with_reducible assumption)
      | (apply _root_.AtomSep.loadState_stdioFd2_of_eq; (with_reducible assumption); rfl)
      | (apply _root_.AtomSep.fs_stdioFd2_of_initFsState; (with_reducible assumption); rfl)) :
    ProcessRunsTo prog s0 onExit oom :=
  stateBaseWorldAt_adequacy_prog prog hstep .gib64 hrun hpc hva hexec hsig hstd hfd1 hfd2

theorem elf_loadState_adequacy_prog_at (prog : Program)
    (hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s')
    (g : VaGranularity) {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    {onExit : ProcessOutcome → Prop} {oom : State → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs = .ok s0)
    (hexec : fullStateWorldAt g s0 ⊢ ExecAtProg prog hstep onExit img.entry) :
    ProcessRunsTo prog s0 onExit oom := by
  rw [Entails_unseal, fullStateWorldAt_toU, ExecAtProg_toU] at hexec
  exact elf_loadState_adequacy_prog_raw_at prog hstep g htop hrlim hload hexec

theorem elf_loadState_adequacy_prog (prog : Program)
    (hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s')
    {img : ElfImage} {inputs : ProcessInputs} {s0 : State}
    {onExit : ProcessOutcome → Prop} {oom : State → Prop}
    (htop : inputs.init.stackTop.toNat ≤ USER_VA_LIMIT)
    (hrlim : inputs.init.rlimits = {})
    (hload : img.loadState inputs = .ok s0)
    (hexec : fullStateWorld s0 ⊢ ExecAtProg prog hstep onExit img.entry) :
    ProcessRunsTo prog s0 onExit oom :=
  elf_loadState_adequacy_prog_at prog hstep .gib64 htop hrlim hload hexec

/-! ### Lifting Raw `StepReaches prog` Transitions (`mprotect(RW → RX)` & Pure Zero-Syscall Calls) -/

/-- Separating conjunction of executable code slices (`codeAt`). -/
def codeRangesSep : List (BitVec 64 × List (BitVec 8)) → SepProp
  | [] => emp
  | (addr, bs) :: rest => codeAt addr bs ∗ codeRangesSep rest

@[simp] theorem codeRangesSep_nil : codeRangesSep [] = emp := by rfl
@[simp] theorem codeRangesSep_cons (addr : BitVec 64) (bs : List (BitVec 8))
    (rest : List (BitVec 64 × List (BitVec 8))) :
    codeRangesSep ((addr, bs) :: rest) = (codeAt addr bs ∗ codeRangesSep rest) := by rfl

/-- Separating conjunction of read-only/shared data slices (`ptsTo`). -/
def roRangesSep : List (BitVec 64 × Dfrac × List (BitVec 8)) → SepProp
  | [] => emp
  | (addr, dq, bs) :: rest => ptsTo addr dq bs ∗ roRangesSep rest

@[simp] theorem roRangesSep_nil : roRangesSep [] = emp := by rfl
@[simp] theorem roRangesSep_cons (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (rest : List (BitVec 64 × Dfrac × List (BitVec 8))) :
    roRangesSep ((addr, dq, bs) :: rest) = (ptsTo addr dq bs ∗ roRangesSep rest) := by rfl

/-- Separating conjunction of exclusive writable data slices (`ptsTo .full`). -/
def rwRangesSep : List (BitVec 64 × List (BitVec 8)) → SepProp
  | [] => emp
  | (addr, bs) :: rest => ptsTo addr .full bs ∗ rwRangesSep rest

@[simp] theorem rwRangesSep_nil : rwRangesSep [] = emp := by rfl
@[simp] theorem rwRangesSep_cons (addr : BitVec 64) (bs : List (BitVec 8))
    (rest : List (BitVec 64 × List (BitVec 8))) :
    rwRangesSep ((addr, bs) :: rest) = (ptsTo addr .full bs ∗ rwRangesSep rest) := by rfl

/-- Separating conjunction of newly-frozen RX code + discarded-read slices. -/
def frozenCodeRangesSep : List (BitVec 64 × List (BitVec 8)) → SepProp
  | [] => emp
  | (addr, bs) :: rest => (codeAt addr bs ∗ ptsTo addr .discarded bs) ∗ frozenCodeRangesSep rest

@[simp] theorem frozenCodeRangesSep_nil : frozenCodeRangesSep [] = emp := by rfl
@[simp] theorem frozenCodeRangesSep_cons (addr : BitVec 64) (bs : List (BitVec 8))
    (rest : List (BitVec 64 × List (BitVec 8))) :
    frozenCodeRangesSep ((addr, bs) :: rest) =
      ((codeAt addr bs ∗ ptsTo addr .discarded bs) ∗ frozenCodeRangesSep rest) := by rfl

instance sepNoStop_codeRangesSep : ∀ codes, SepNoStop (codeRangesSep codes)
  | [] => sepNoStop_emp
  | (_, _) :: rest => letI := sepNoStop_codeRangesSep rest; sepNoStop_sepConj _ _

instance sepNoStop_roRangesSep : ∀ ros, SepNoStop (roRangesSep ros)
  | [] => sepNoStop_emp
  | (_, _, _) :: rest => letI := sepNoStop_roRangesSep rest; sepNoStop_sepConj _ _

instance sepNoStop_rwRangesSep : ∀ rws, SepNoStop (rwRangesSep rws)
  | [] => sepNoStop_emp
  | (_, _) :: rest => letI := sepNoStop_rwRangesSep rest; sepNoStop_sepConj _ _

instance sepNoStop_frozenCodeRangesSep : ∀ fzs, SepNoStop (frozenCodeRangesSep fzs)
  | [] => sepNoStop_emp
  | (_, _) :: rest => letI := sepNoStop_frozenCodeRangesSep rest; sepNoStop_sepConj _ _

/-- Address `a` lies inside one of the ranges in `rws`. -/
@[expose] def inByteRanges (rws : List (BitVec 64 × List (BitVec 8))) (a : BitVec 64) : Prop :=
  ∃ r ∈ rws, (a - r.1).toNat < r.2.length

/-- Every code slice in `codes` matches executable memory `m`. -/
@[expose] def memMatchesCodeRanges (m : Memory) (codes : List (BitVec 64 × List (BitVec 8))) : Prop :=
  ∀ r ∈ codes, ∀ i (hi : i < r.2.length),
    let a := r.1 + BitVec.ofNat 64 i
    m.perm a = some Perm.rx ∧ m.isLazyFree a = false ∧ m.read8 a = r.2[i]

/-- Every data slice in `ros` matches readable memory `m`. -/
@[expose] def memMatchesRoRanges (m : Memory) (ros : List (BitVec 64 × Dfrac × List (BitVec 8))) : Prop :=
  ∀ r ∈ ros, ∀ i (hi : i < r.2.2.length),
    let a := r.1 + BitVec.ofNat 64 i
    m.isLazyFree a = false ∧ m.read8 a = r.2.2[i] ∧ (m.perm a).r = true

/-- Every writable slice in `rws` matches writable memory `m`. -/
@[expose] def memMatchesRwRanges (m : Memory) (rws : List (BitVec 64 × List (BitVec 8))) : Prop :=
  ∀ r ∈ rws, ∀ i (hi : i < r.2.length),
    let a := r.1 + BitVec.ofNat 64 i
    m.perm a = some Perm.rw ∧ m.isLazyFree a = false ∧ m.read8 a = r.2[i]

private theorem codeRangesSep_toU (codes : List (BitVec 64 × List (BitVec 8))) :
    (codeRangesSep codes).toU = ownFrag (fragCodeRanges codes) := by
  induction codes with
  | nil => exact emp_toU.trans ownFrag_unit.symm
  | cons hd tl ih =>
    rcases hd with ⟨addr, bs⟩
    simp only [codeRangesSep, fragCodeRanges, sepConj_toU, codeAt_toU, ih, ← ownFrag_op]

private theorem roRangesSep_toU (ros : List (BitVec 64 × Dfrac × List (BitVec 8))) :
    (roRangesSep ros).toU = ownFrag (fragRoRanges ros) := by
  induction ros with
  | nil => exact emp_toU.trans ownFrag_unit.symm
  | cons hd tl ih =>
    rcases hd with ⟨addr, dq, bs⟩
    simp only [roRangesSep, fragRoRanges, sepConj_toU, ptsTo_toU, ih, ← ownFrag_op]

private theorem rwRangesSep_toU (rws : List (BitVec 64 × List (BitVec 8))) :
    (rwRangesSep rws).toU = ownFrag (fragRwRanges rws) := by
  induction rws with
  | nil => exact emp_toU.trans ownFrag_unit.symm
  | cons hd tl ih =>
    rcases hd with ⟨addr, bs⟩
    simp only [rwRangesSep, fragRwRanges, sepConj_toU, ptsTo_toU, Dfrac.toIris_full, ih, ← ownFrag_op]

private theorem frozenCodeRangesSep_toU (fzs : List (BitVec 64 × List (BitVec 8))) :
    (frozenCodeRangesSep fzs).toU = ownFrag (fragFrozenCodeRanges fzs) := by
  induction fzs with
  | nil => exact emp_toU.trans ownFrag_unit.symm
  | cons hd tl ih =>
    rcases hd with ⟨addr, bs⟩
    simp only [frozenCodeRangesSep, fragFrozenCodeRanges, sepConj_toU, codeAt_toU, ptsTo_toU,
      Dfrac.toIris_discarded, ih, ← ownFrag_op]

/-- Lift a raw `StepReaches prog` transition over explicit read-only (`codes`, `ros`), mutable
    (`rws`), and RW→RX-frozen (`freezeRws`) memory footprints into `ReachesProg prog`, followed by
    an arbitrary basic update `|==> post s'.pc`. -/
theorem reachesProg_of_stepReaches_bupd {prog : Program}
    {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {rb : MachineRegs}
    {codes : List (BitVec 64 × List (BitVec 8))}
    {ros : List (BitVec 64 × Dfrac × List (BitVec 8))}
    {rws freezeRws : List (BitVec 64 × List (BitVec 8))}
    {done : State → Prop} {post : BitVec 64 → SepProp}
    (hstepReaches : ∀ s : State,
      s.status = .Running →
      s.pc = pc →
      MachineRegs.ofState s = rb →
      UserVaMappedMem s.mem →
      SigStateInvState s →
      memMatchesCodeRanges s.mem codes →
      memMatchesRoRanges s.mem ros →
      memMatchesRwRanges s.mem rws →
      memMatchesRwRanges s.mem freezeRws →
      StepReaches prog (fun s' =>
        done s' ∧
        s'.status = .Running ∧
        s'.tpidrEl0 = s.tpidrEl0 ∧
        s'.os = s.os ∧
        s'.exclFails = s.exclFails ∧
        (∀ a, inByteRanges rws a →
          s'.mem.perm a = some Perm.rw ∧ s'.mem.isLazyFree a = false ∧
          s'.mem.isAnon a = s.mem.isAnon a) ∧
        (∀ a, inByteRanges freezeRws a →
          s'.mem.perm a = some Perm.rx ∧ s'.mem.isLazyFree a = false ∧
          s'.mem.read8 a = s.mem.read8 a ∧ s'.mem.isAnon a = s.mem.isAnon a) ∧
        (∀ a, ¬ inByteRanges rws a → ¬ inByteRanges freezeRws a →
          s'.mem.perm a = s.mem.perm a ∧ s'.mem.isLazyFree a = s.mem.isLazyFree a ∧
          s'.mem.read8 a = s.mem.read8 a ∧ s'.mem.isAnon a = s.mem.isAnon a)) s)
    (hbupd : ∀ s', done s' →
      (codeRangesSep codes ∗ roRangesSep ros ∗
       regsOwn (MachineRegs.ofState s') ∗
       rwRangesSep (rws.map fun r => (r.1, s'.mem.readBytes r.1 r.2.length)) ∗
       frozenCodeRangesSep freezeRws) ⊢ |==> post s'.pc) :
    ReachesProg prog hstep onExit pc
      (codeRangesSep codes ∗ roRangesSep ros ∗
       regsOwn rb ∗ rwRangesSep rws ∗ rwRangesSep freezeRws)
      post := by
  rw [ReachesProg_eq_raw]
  have hpre_eq :
      (codeRangesSep codes ∗ roRangesSep ros ∗ regsOwn rb ∗ rwRangesSep rws ∗ rwRangesSep freezeRws).toU =
      ownFrag (Iris.ORA.op (fragCodeRanges codes)
        (Iris.ORA.op (fragRoRanges ros)
          (Iris.ORA.op (fragRegs rb)
            (Iris.ORA.op (fragRwRanges rws) (fragRwRanges freezeRws))))) := by
    simp only [sepConj_toU, codeRangesSep_toU, roRangesSep_toU, regsOwn_toU, rwRangesSep_toU, ← ownFrag_op]
  rw [hpre_eq]
  refine reachesRaw_prog_of_stepReaches_bupd (prog := prog) (hstep := hstep)
    (onExit := onExit) (pc := pc) (rb := rb) (codes := codes) (ros := ros)
    (rws := rws) (freezeRws := freezeRws) (done := done) (post := fun pc' => (post pc').toU)
    hstepReaches fun s' hd => ?_
  have hb := hbupd s' hd
  rw [Entails_unseal, bupd_toU] at hb
  have hpost_eq :
      (codeRangesSep codes ∗ roRangesSep ros ∗ regsOwn (MachineRegs.ofState s') ∗
       rwRangesSep (rws.map fun r => (r.1, s'.mem.readBytes r.1 r.2.length)) ∗
       frozenCodeRangesSep freezeRws).toU =
      ownFrag (Iris.ORA.op (fragCodeRanges codes)
        (Iris.ORA.op (fragRoRanges ros)
          (Iris.ORA.op (fragRegs (MachineRegs.ofState s'))
            (Iris.ORA.op (fragRwRanges (rws.map fun r => (r.1, s'.mem.readBytes r.1 r.2.length)))
              (fragFrozenCodeRanges freezeRws))))) := by
    simp only [sepConj_toU, codeRangesSep_toU, roRangesSep_toU, regsOwn_toU, rwRangesSep_toU,
      frozenCodeRangesSep_toU, ← ownFrag_op]
  rwa [hpost_eq] at hb

/-- Single-step `mprotect(RW → RX)` rule for custom `prog : Program`: transitions `ptsTo base .full bs`
    into persistent `codeAt base bs ∗ ptsTo base .discarded bs` while framing all disjoint resources. -/
theorem ReachesProg.step_mprotect_rw_to_rx {prog : Program}
    {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    {onExit : ProcessOutcome → Prop}
    {pc nextPc base : BitVec 64} {rb rb' : MachineRegs} {bs : List (BitVec 8)}
    (hstep_mprot : ∀ s s' : State,
      s.status = .Running →
      s.pc = pc →
      MachineRegs.ofState s = rb →
      UserVaMappedMem s.mem →
      SigStateInvState s →
      (∀ i (hi : i < 4),
        let a := pc + BitVec.ofNat 64 i
        s.mem.perm a = some Perm.rx ∧ s.mem.isLazyFree a = false ∧
        s.mem.read8 a = (leBytes32 svc0InstrWord)[i]'(by simp [leBytes32]; omega)) →
      (∀ i (hi : i < bs.length),
        let a := base + BitVec.ofNat 64 i
        s.mem.perm a = some Perm.rw ∧ s.mem.isLazyFree a = false ∧ s.mem.read8 a = bs[i]) →
      Step prog s s' →
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.os = s.os ∧
      s'.exclFails = s.exclFails ∧
      (∀ a, (a - base).toNat < bs.length →
        s'.mem.perm a = some Perm.rx ∧ s'.mem.isLazyFree a = false ∧
        s'.mem.read8 a = s.mem.read8 a ∧ s'.mem.isAnon a = s.mem.isAnon a) ∧
      (∀ a, ¬ (a - base).toNat < bs.length →
        s'.mem.perm a = s.mem.perm a ∧ s'.mem.isLazyFree a = s.mem.isLazyFree a ∧
        s'.mem.read8 a = s.mem.read8 a ∧ s'.mem.isAnon a = s.mem.isAnon a)) :
    ReachesProg prog hstep onExit pc
      (codeAt pc (leBytes32 svc0InstrWord) ∗ regsOwn rb ∗ ptsTo base .full bs)
      (fun pc' => ⌜pc' = nextPc⌝ ∗ codeAt pc (leBytes32 svc0InstrWord) ∗
        regsOwn rb' ∗ codeAt base bs ∗ ptsTo base .discarded bs) := by
  have hmain := reachesProg_of_stepReaches_bupd (prog := prog) (hstep := hstep)
    (onExit := onExit) (pc := pc) (rb := rb)
    (codes := [(pc, leBytes32 svc0InstrWord)]) (ros := []) (rws := []) (freezeRws := [(base, bs)])
    (done := fun s' => s'.pc = nextPc ∧ MachineRegs.ofState s' = rb')
    (post := fun pc' => ⌜pc' = nextPc⌝ ∗ codeAt pc (leBytes32 svc0InstrWord) ∗
      regsOwn rb' ∗ codeAt base bs ∗ ptsTo base .discarded bs)
    (fun s hrun hpc hrb hva hsig hcodes _ _ hfzs => by
      refine StepReaches.step hrun (hstep s hrun) fun s' hs' => StepReaches.here ?_
      have hcode_svc : ∀ i (hi : i < 4),
          let a := pc + BitVec.ofNat 64 i
          s.mem.perm a = some Perm.rx ∧ s.mem.isLazyFree a = false ∧
          s.mem.read8 a = (leBytes32 svc0InstrWord)[i]'(by simp [leBytes32]; omega) := fun i hi =>
        hcodes (pc, leBytes32 svc0InstrWord) (List.mem_cons_self ..) i (by simpa [leBytes32] using hi)
      have hfz_bs : ∀ i (hi : i < bs.length),
          let a := base + BitVec.ofNat 64 i
          s.mem.perm a = some Perm.rw ∧ s.mem.isLazyFree a = false ∧ s.mem.read8 a = bs[i] :=
        hfzs (base, bs) (List.mem_cons_self ..)
      obtain ⟨hrun', hpc', hrb', htpidr, hos, hexcl, hin, hout⟩ :=
        hstep_mprot s s' hrun hpc hrb hva hsig hcode_svc hfz_bs hs'
      refine ⟨⟨hpc', hrb'⟩, hrun', htpidr, hos, hexcl, (fun _ h => by rcases h with ⟨_, hm, _⟩; exact nomatch hm), ?_, ?_⟩
      · intro a ha
        rcases ha with ⟨r, hr, hlt⟩
        rcases List.mem_cons.mp hr with rfl | hm
        · exact hin a hlt
        · exact nomatch hm
      · intro a _ hnot
        exact hout a fun hlt => hnot ⟨(base, bs), List.mem_cons_self .., hlt⟩)
    (fun s' ⟨hpc', hrb'⟩ => by
      dsimp only [codeRangesSep, roRangesSep, rwRangesSep, frozenCodeRangesSep, List.map]
      rw [hrb', hpc']
      refine Entails.trans ?_ (bupd_intro _)
      refine pure_sepConj_intro_left rfl ?_
      have heq :
          ((codeAt pc (leBytes32 svc0InstrWord) ∗ emp) ∗ emp ∗ regsOwn rb' ∗ emp ∗
            ((codeAt base bs ∗ ptsTo base .discarded bs) ∗ emp)) =
          (codeAt pc (leBytes32 svc0InstrWord) ∗ regsOwn rb' ∗ codeAt base bs ∗ ptsTo base .discarded bs) := by
        simp only [sepConj_emp, emp_sepConj]
      exact Entails.of_eq heq)
  refine ReachesProg.mono_pre ?_ hmain
  dsimp only [codeRangesSep, roRangesSep, rwRangesSep]
  have heq :
      (codeAt pc (leBytes32 svc0InstrWord) ∗ regsOwn rb ∗ ptsTo base .full bs) =
      ((codeAt pc (leBytes32 svc0InstrWord) ∗ emp) ∗ emp ∗ regsOwn rb ∗ emp ∗ (ptsTo base .full bs ∗ emp)) := by
    simp only [sepConj_emp, emp_sepConj]
  exact Entails.of_eq heq

/-- Continuation-passing `ExecAtProg` form of `ReachesProg.step_mprotect_rw_to_rx`. -/
theorem execAtProg_step_mprotect_rw_to_rx {prog : Program}
    {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    {onExit : ProcessOutcome → Prop}
    {pc nextPc base : BitVec 64} {rb rb' : MachineRegs} {bs : List (BitVec 8)} {R : SepProp}
    (hstep_mprot : ∀ s s' : State,
      s.status = .Running →
      s.pc = pc →
      MachineRegs.ofState s = rb →
      UserVaMappedMem s.mem →
      SigStateInvState s →
      (∀ i (hi : i < 4),
        let a := pc + BitVec.ofNat 64 i
        s.mem.perm a = some Perm.rx ∧ s.mem.isLazyFree a = false ∧
        s.mem.read8 a = (leBytes32 svc0InstrWord)[i]'(by simp [leBytes32]; omega)) →
      (∀ i (hi : i < bs.length),
        let a := base + BitVec.ofNat 64 i
        s.mem.perm a = some Perm.rw ∧ s.mem.isLazyFree a = false ∧ s.mem.read8 a = bs[i]) →
      Step prog s s' →
      s'.status = .Running ∧
      s'.pc = nextPc ∧
      MachineRegs.ofState s' = rb' ∧
      s'.tpidrEl0 = s.tpidrEl0 ∧
      s'.os = s.os ∧
      s'.exclFails = s.exclFails ∧
      (∀ a, (a - base).toNat < bs.length →
        s'.mem.perm a = some Perm.rx ∧ s'.mem.isLazyFree a = false ∧
        s'.mem.read8 a = s.mem.read8 a ∧ s'.mem.isAnon a = s.mem.isAnon a) ∧
      (∀ a, ¬ (a - base).toNat < bs.length →
        s'.mem.perm a = s.mem.perm a ∧ s'.mem.isLazyFree a = s.mem.isLazyFree a ∧
        s'.mem.read8 a = s.mem.read8 a ∧ s'.mem.isAnon a = s.mem.isAnon a))
    (hcont : (codeAt pc (leBytes32 svc0InstrWord) ∗ regsOwn rb' ∗
      codeAt base bs ∗ ptsTo base .discarded bs ∗ R) ⊢ ExecAtProg prog hstep onExit nextPc) :
    (codeAt pc (leBytes32 svc0InstrWord) ∗ regsOwn rb ∗ ptsTo base .full bs ∗ R) ⊢
      ExecAtProg prog hstep onExit pc := by
  have h1 := ReachesProg.frame R (ReachesProg.step_mprotect_rw_to_rx (hstep := hstep) (onExit := onExit) hstep_mprot)
  have hpre :
      (codeAt pc (leBytes32 svc0InstrWord) ∗ regsOwn rb ∗ ptsTo base .full bs ∗ R) =
      ((codeAt pc (leBytes32 svc0InstrWord) ∗ regsOwn rb ∗ ptsTo base .full bs) ∗ R) := by ac_rfl
  rw [hpre]
  refine h1.to_execAt fun pc' => ?_
  rw [sepConj_assoc]
  refine ExecAtProg.pure_left fun hpc' => ?_
  subst hpc'
  have hpost :
      ((codeAt pc (leBytes32 svc0InstrWord) ∗ regsOwn rb' ∗ codeAt base bs ∗ ptsTo base .discarded bs) ∗ R) =
      (codeAt pc (leBytes32 svc0InstrWord) ∗ regsOwn rb' ∗ codeAt base bs ∗ ptsTo base .discarded bs ∗ R) := by
    ac_rfl
  rw [hpost]
  exact hcont

/-- Lift a pure zero-syscall `StepReaches prog` function call (observing `codes` and `ros`, updating
    `rws` in-place, and framing all disjoint memory and OS state) into `ReachesProg prog`. -/
theorem ReachesProg.of_pure_stepReaches {prog : Program}
    {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {rb : MachineRegs}
    {codes : List (BitVec 64 × List (BitVec 8))}
    {ros : List (BitVec 64 × Dfrac × List (BitVec 8))}
    {rws : List (BitVec 64 × List (BitVec 8))}
    {done : State → Prop} {post : BitVec 64 → SepProp}
    (hstepReaches : ∀ s : State,
      s.status = .Running →
      s.pc = pc →
      MachineRegs.ofState s = rb →
      UserVaMappedMem s.mem →
      SigStateInvState s →
      memMatchesCodeRanges s.mem codes →
      memMatchesRoRanges s.mem ros →
      memMatchesRwRanges s.mem rws →
      StepReaches prog (fun s' =>
        done s' ∧
        s'.status = .Running ∧
        s'.tpidrEl0 = s.tpidrEl0 ∧
        s'.os = s.os ∧
        s'.exclFails = s.exclFails ∧
        (∀ a, inByteRanges rws a →
          s'.mem.perm a = some Perm.rw ∧ s'.mem.isLazyFree a = false ∧
          s'.mem.isAnon a = s.mem.isAnon a) ∧
        (∀ a, ¬ inByteRanges rws a →
          s'.mem.perm a = s.mem.perm a ∧ s'.mem.isLazyFree a = s.mem.isLazyFree a ∧
          s'.mem.read8 a = s.mem.read8 a ∧ s'.mem.isAnon a = s.mem.isAnon a)) s)
    (hpost : ∀ s', done s' →
      (codeRangesSep codes ∗ roRangesSep ros ∗ regsOwn (MachineRegs.ofState s') ∗
       rwRangesSep (rws.map fun r => (r.1, s'.mem.readBytes r.1 r.2.length))) ⊢ |==> post s'.pc) :
    ReachesProg prog hstep onExit pc
      (codeRangesSep codes ∗ roRangesSep ros ∗ regsOwn rb ∗ rwRangesSep rws)
      post := by
  have hmain := reachesProg_of_stepReaches_bupd (prog := prog) (hstep := hstep)
    (onExit := onExit) (pc := pc) (rb := rb)
    (codes := codes) (ros := ros) (rws := rws) (freezeRws := [])
    (done := done) (post := post)
    (fun s hrun hpc hrb hva hsig hcodes hros hrws _ => by
      have hsr := hstepReaches s hrun hpc hrb hva hsig hcodes hros hrws
      have hmono : ∀ u, StepReaches prog (fun s' =>
          done s' ∧ s'.status = .Running ∧ s'.tpidrEl0 = s.tpidrEl0 ∧ s'.os = s.os ∧
          s'.exclFails = s.exclFails ∧
          (∀ a, inByteRanges rws a →
            s'.mem.perm a = some Perm.rw ∧ s'.mem.isLazyFree a = false ∧ s'.mem.isAnon a = s.mem.isAnon a) ∧
          (∀ a, ¬ inByteRanges rws a →
            s'.mem.perm a = s.mem.perm a ∧ s'.mem.isLazyFree a = s.mem.isLazyFree a ∧
            s'.mem.read8 a = s.mem.read8 a ∧ s'.mem.isAnon a = s.mem.isAnon a)) u →
        StepReaches prog (fun s' =>
          done s' ∧ s'.status = .Running ∧ s'.tpidrEl0 = s.tpidrEl0 ∧ s'.os = s.os ∧
          s'.exclFails = s.exclFails ∧
          (∀ a, inByteRanges rws a →
            s'.mem.perm a = some Perm.rw ∧ s'.mem.isLazyFree a = false ∧ s'.mem.isAnon a = s.mem.isAnon a) ∧
          (∀ a, inByteRanges [] a →
            s'.mem.perm a = some Perm.rx ∧ s'.mem.isLazyFree a = false ∧
            s'.mem.read8 a = s.mem.read8 a ∧ s'.mem.isAnon a = s.mem.isAnon a) ∧
          (∀ a, ¬ inByteRanges rws a → ¬ inByteRanges [] a →
            s'.mem.perm a = s.mem.perm a ∧ s'.mem.isLazyFree a = s.mem.isLazyFree a ∧
            s'.mem.read8 a = s.mem.read8 a ∧ s'.mem.isAnon a = s.mem.isAnon a)) u := by
        intro u hu
        induction hu with
        | step hr hp _ ih => exact .step hr hp ih
        | here h =>
          rcases h with ⟨hd, hrun', htpidr, hos, hexcl, hin, hout⟩
          exact .here ⟨hd, hrun', htpidr, hos, hexcl, hin,
            (fun _ h => by rcases h with ⟨_, hm, _⟩; exact nomatch hm),
            fun a hnot _ => hout a hnot⟩
      exact hmono s hsr)
    (fun s' hd => by
      dsimp only [frozenCodeRangesSep]
      simp only [sepConj_emp]
      exact hpost s' hd)
  refine ReachesProg.mono_pre ?_ hmain
  dsimp only [rwRangesSep]
  simp only [sepConj_emp]
  exact Entails.rfl

/-- Continuation-passing `ExecAtProg` form of `ReachesProg.of_pure_stepReaches`. -/
theorem execAtProg_of_pure_stepReaches {prog : Program}
    {hstep : ∀ s, s.status = .Running → ∃ s', Step prog s s'}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {rb : MachineRegs}
    {codes : List (BitVec 64 × List (BitVec 8))}
    {ros : List (BitVec 64 × Dfrac × List (BitVec 8))}
    {rws : List (BitVec 64 × List (BitVec 8))}
    {done : State → Prop} {R : SepProp}
    (hstepReaches : ∀ s : State,
      s.status = .Running →
      s.pc = pc →
      MachineRegs.ofState s = rb →
      UserVaMappedMem s.mem →
      SigStateInvState s →
      memMatchesCodeRanges s.mem codes →
      memMatchesRoRanges s.mem ros →
      memMatchesRwRanges s.mem rws →
      StepReaches prog (fun s' =>
        done s' ∧
        s'.status = .Running ∧
        s'.tpidrEl0 = s.tpidrEl0 ∧
        s'.os = s.os ∧
        s'.exclFails = s.exclFails ∧
        (∀ a, inByteRanges rws a →
          s'.mem.perm a = some Perm.rw ∧ s'.mem.isLazyFree a = false ∧
          s'.mem.isAnon a = s.mem.isAnon a) ∧
        (∀ a, ¬ inByteRanges rws a →
          s'.mem.perm a = s.mem.perm a ∧ s'.mem.isLazyFree a = s.mem.isLazyFree a ∧
          s'.mem.read8 a = s.mem.read8 a ∧ s'.mem.isAnon a = s.mem.isAnon a)) s)
    (hcont : ∀ s', done s' →
      (codeRangesSep codes ∗ roRangesSep ros ∗ regsOwn (MachineRegs.ofState s') ∗
       rwRangesSep (rws.map fun r => (r.1, s'.mem.readBytes r.1 r.2.length)) ∗ R) ⊢
        ExecAtProg prog hstep onExit s'.pc) :
    (codeRangesSep codes ∗ roRangesSep ros ∗ regsOwn rb ∗ rwRangesSep rws ∗ R) ⊢
      ExecAtProg prog hstep onExit pc := by
  let post : BitVec 64 → SepProp := fun pc' =>
    ∃ₛ s', ⌜done s' ∧ s'.pc = pc'⌝ ∗
      codeRangesSep codes ∗ roRangesSep ros ∗ regsOwn (MachineRegs.ofState s') ∗
      rwRangesSep (rws.map fun r => (r.1, s'.mem.readBytes r.1 r.2.length))
  have h1 := ReachesProg.frame R (ReachesProg.of_pure_stepReaches (hstep := hstep) (onExit := onExit) (post := post)
    hstepReaches fun s' hd => by
      refine Entails.trans ?_ (bupd_intro _)
      refine Entails.trans (pure_sepConj_intro_left (φ := done s' ∧ s'.pc = s'.pc) ⟨hd, rfl⟩ Entails.rfl) ?_
      exact sepExists_intro (fun st => ⌜done st ∧ st.pc = s'.pc⌝ ∗
        codeRangesSep codes ∗ roRangesSep ros ∗ regsOwn (MachineRegs.ofState st) ∗
        rwRangesSep (rws.map fun r => (r.1, st.mem.readBytes r.1 r.2.length))) s')
  have hpre :
      (codeRangesSep codes ∗ roRangesSep ros ∗ regsOwn rb ∗ rwRangesSep rws ∗ R) =
      ((codeRangesSep codes ∗ roRangesSep ros ∗ regsOwn rb ∗ rwRangesSep rws) ∗ R) := by ac_rfl
  rw [hpre]
  refine h1.to_execAt fun pc' => ?_
  dsimp only [post]
  rw [sepExists_sepConj_left]
  refine ExecAtProg.exists_left fun s' => ?_
  rw [sepConj_assoc]
  refine ExecAtProg.pure_left fun ⟨hd, hpc'⟩ => ?_
  subst hpc'
  have hpost' :
      ((codeRangesSep codes ∗ roRangesSep ros ∗ regsOwn (MachineRegs.ofState s') ∗
        rwRangesSep (rws.map fun r => (r.1, s'.mem.readBytes r.1 r.2.length))) ∗ R) =
      (codeRangesSep codes ∗ roRangesSep ros ∗ regsOwn (MachineRegs.ofState s') ∗
        rwRangesSep (rws.map fun r => (r.1, s'.mem.readBytes r.1 r.2.length)) ∗ R) := by ac_rfl
  rw [hpost']
  exact hcont s' hd

end AtomSep
