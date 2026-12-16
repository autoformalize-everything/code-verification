/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Process.Semantics
public import ProofLib.Core.Dfrac
public import ProofLib.Core.GroundDefs
public import ProofLib.Core.SyscallDefsCore
public import ProofLib.Core.SyscallFsDefsCore
public import ProofLib.Effects.TheoryCore
public import ProofLib.Core.VaSlotsCore
public import ProofLib.Core.WorldCore
public import ProofLib.Core.ModelCore
public import ProofLib.Core.ModelEffectsCore
public import ProofLib.Core.GroundBridgeCore
import Iris.BI.DerivedLaws

/-!
# ISA-Neutral Sealed Separation Logic & Operational Hoare Core (`ProofLib.Logic.CoreGeneric`)

- **Layer / Role**: Internal generic logic foundation (`ProofLib:Core`, zero ISA-specific imports,
  imported **privately** by ISA-specific sealed logic boundaries such as `ProofLib.Logic.Core`).
- **Purpose**: Factors the architecture-independent separation-logic connectives, persistence,
  basic updates, dynamic ghost heap, machine/Linux resource assertions, operational execution
  anchors (`ExecAt`, `Reaches`, `ExecAtEff`, `ReachesEff`), loop/divergence/adequacy rules,
  ground partial-heap bridge, and orthogonal effect channels over any `LinuxCpuView State Regs`,
  `LinuxModelArch M Regs DivW`, and `LinuxEffArch State Regs DivW`.
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace AtomSep.CoreGeneric

open AsmCore AsmCore.Process AtomSep

/-! ## 1. `Qp` / `Dfrac` → Iris Conversions -/

def qpToIris (q : Qp) : Iris.Qp := ⟨q.val, q.pos⟩

theorem qpToIris_full : qpToIris Qp.full = (1 : Iris.Qp) :=
  Subtype.ext rfl

theorem qpToIris_add (q1 q2 : Qp) : qpToIris (q1 + q2) = qpToIris q1 + qpToIris q2 :=
  Subtype.ext rfl

def dfracToIris : Dfrac → Iris.DFrac
  | .own q => .own (qpToIris q)
  | .discarded => .discard

@[simp] theorem dfracToIris_full : dfracToIris Dfrac.full = .own 1 :=
  congrArg Iris.DFrac.own qpToIris_full

theorem dfracToIris_own_add (q1 q2 : Qp) :
    dfracToIris (Dfrac.own (q1 + q2)) = dfracToIris (Dfrac.own q1) • dfracToIris (Dfrac.own q2) :=
  congrArg Iris.DFrac.own (qpToIris_add q1 q2)

@[simp] theorem dfracToIris_discarded : dfracToIris Dfrac.discarded = .discard := by rfl

/-! ## 2. Generic `SepPropCore` Carrier & BI Connectives -/

/-- Generic separation-logic proposition carrier parameterized by a Linux user-space CPU view
    `V : LinuxCpuView State Regs` and division-width tag `DivW`. Intended to be wrapped behind a
    private newtype at each concrete ISA's sealed `Logic/Core.lean` boundary. -/
structure SepPropCore {State Regs : Type} (V : LinuxCpuView State Regs) (DivW : Type) where
  toU : Iris.UPred (WorldURCore V DivW)

section CoreLogic

variable {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}

def SepPropCore.ofU (u : Iris.UPred (WorldURCore V DivW)) : SepPropCore V DivW := ⟨u⟩

@[simp] theorem SepPropCore.toU_ofU (u : Iris.UPred (WorldURCore V DivW)) :
    (SepPropCore.ofU u).toU = u := by rfl

@[simp] theorem SepPropCore.ofU_toU (P : SepPropCore V DivW) :
    SepPropCore.ofU P.toU = P := by rfl

theorem SepPropCore.ext {P Q : SepPropCore V DivW} (h : P.toU = Q.toU) : P = Q := by
  cases P; cases Q; exact congrArg SepPropCore.mk h

theorem sepPropCore_eq_of_bientails {P Q : SepPropCore V DivW}
    (h : Iris.BI.BIBase.BiEntails P.toU Q.toU) : P = Q :=
  SepPropCore.ext h.to_eq

def emp : SepPropCore V DivW := ⟨Iris.BI.BIBase.emp⟩
instance : Inhabited (SepPropCore V DivW) := ⟨emp⟩

def pure (φ : Prop) : SepPropCore V DivW := ⟨Iris.BI.BIBase.pure φ⟩
def sepConj (P Q : SepPropCore V DivW) : SepPropCore V DivW := ⟨Iris.BI.BIBase.sep P.toU Q.toU⟩
def sepImp (P Q : SepPropCore V DivW) : SepPropCore V DivW := ⟨Iris.BI.BIBase.wand P.toU Q.toU⟩
def sepAnd (P Q : SepPropCore V DivW) : SepPropCore V DivW := ⟨Iris.BI.BIBase.and P.toU Q.toU⟩
def sepOr (P Q : SepPropCore V DivW) : SepPropCore V DivW := ⟨Iris.BI.BIBase.or P.toU Q.toU⟩
def sepExists.{u} {α : Sort u} (Φ : α → SepPropCore V DivW) : SepPropCore V DivW :=
  ⟨Iris.BI.BIBase.exists (fun x => (Φ x).toU)⟩
def sepForall.{u} {α : Sort u} (Φ : α → SepPropCore V DivW) : SepPropCore V DivW :=
  ⟨Iris.BI.BIBase.forall (fun x => (Φ x).toU)⟩
def pers (P : SepPropCore V DivW) : SepPropCore V DivW := ⟨Iris.BI.BIBase.persistently P.toU⟩
def bupd (P : SepPropCore V DivW) : SepPropCore V DivW := ⟨Iris.BUpd.bupd P.toU⟩
def Entails (P Q : SepPropCore V DivW) : Prop := Iris.BI.BIBase.Entails P.toU Q.toU

@[simp] theorem emp_toU : (emp (V := V) (DivW := DivW)).toU = Iris.BI.BIBase.emp := by rfl
@[simp] theorem pure_toU (φ : Prop) : (pure (V := V) (DivW := DivW) φ).toU = Iris.BI.BIBase.pure φ := by rfl
@[simp] theorem sepConj_toU (P Q : SepPropCore V DivW) :
    (sepConj P Q).toU = Iris.BI.BIBase.sep P.toU Q.toU := by rfl
@[simp] theorem sepImp_toU (P Q : SepPropCore V DivW) :
    (sepImp P Q).toU = Iris.BI.BIBase.wand P.toU Q.toU := by rfl
@[simp] theorem sepAnd_toU (P Q : SepPropCore V DivW) :
    (sepAnd P Q).toU = Iris.BI.BIBase.and P.toU Q.toU := by rfl
@[simp] theorem sepOr_toU (P Q : SepPropCore V DivW) :
    (sepOr P Q).toU = Iris.BI.BIBase.or P.toU Q.toU := by rfl
@[simp] theorem sepExists_toU.{u} {α : Sort u} (Φ : α → SepPropCore V DivW) :
    (sepExists Φ).toU = Iris.BI.BIBase.exists (fun x => (Φ x).toU) := by rfl
@[simp] theorem sepForall_toU.{u} {α : Sort u} (Φ : α → SepPropCore V DivW) :
    (sepForall Φ).toU = Iris.BI.BIBase.forall (fun x => (Φ x).toU) := by rfl
@[simp] theorem pers_toU (P : SepPropCore V DivW) :
    (pers P).toU = Iris.BI.BIBase.persistently P.toU := by rfl
@[simp] theorem bupd_toU (P : SepPropCore V DivW) :
    (bupd P).toU = Iris.BUpd.bupd P.toU := by rfl
@[simp] theorem Entails_eq_raw (P Q : SepPropCore V DivW) :
    Entails P Q = Iris.BI.BIBase.Entails P.toU Q.toU := by rfl

local infixr:60 " ∗ₛ " => sepConj
local infixr:55 " -∗ₛ " => sepImp
local infixr:62 " ∧ₛ " => sepAnd
local infixr:58 " ∨ₛ " => sepOr
local notation "⌜" φ "⌝ₛ" => pure φ
local notation:max "□ₛ " P:75 => pers P
local prefix:70 "|==>ₛ " => bupd
local infix:50 " ⊢ₛ " => Entails

local macro "∃ₛ " xs:Lean.explicitBinders ", " b:term : term => do
  return ⟨← Lean.expandExplicitBinders ``sepExists xs b⟩

local macro "∀ₛ " xs:Lean.explicitBinders ", " b:term : term => do
  return ⟨← Lean.expandExplicitBinders ``sepForall xs b⟩

/-! ## 3. Entailment Preorder, Antisymmetry, & Propositional Equality Laws -/

namespace Entails

theorem refl (P : SepPropCore V DivW) : P ⊢ₛ P :=
  Iris.BI.BIBase.Entails.refl P.toU

theorem rfl {P : SepPropCore V DivW} : P ⊢ₛ P :=
  Iris.BI.BIBase.Entails.refl P.toU

theorem trans {P Q R : SepPropCore V DivW} (hpq : P ⊢ₛ Q) (hqr : Q ⊢ₛ R) : P ⊢ₛ R :=
  Iris.BI.BIBase.Entails.trans hpq hqr

theorem antisymm {P Q : SepPropCore V DivW} (hpq : P ⊢ₛ Q) (hqp : Q ⊢ₛ P) : P = Q :=
  sepPropCore_eq_of_bientails ⟨hpq, hqp⟩

theorem of_eq {P Q : SepPropCore V DivW} (h : P = Q) : P ⊢ₛ Q := by
  subst h; exact rfl

end Entails

theorem sepConj_assoc (P Q R : SepPropCore V DivW) : ((P ∗ₛ Q) ∗ₛ R) = (P ∗ₛ (Q ∗ₛ R)) :=
  sepPropCore_eq_of_bientails Iris.BI.sep_assoc

theorem sepConj_comm (P Q : SepPropCore V DivW) : (P ∗ₛ Q) = (Q ∗ₛ P) :=
  sepPropCore_eq_of_bientails Iris.BI.sep_comm

theorem sepConj_left_comm (P Q R : SepPropCore V DivW) : (P ∗ₛ (Q ∗ₛ R)) = (Q ∗ₛ (P ∗ₛ R)) := by
  rw [← sepConj_assoc, sepConj_comm P Q, sepConj_assoc]

theorem sepConj_right_comm (P Q R : SepPropCore V DivW) : ((P ∗ₛ Q) ∗ₛ R) = ((P ∗ₛ R) ∗ₛ Q) := by
  rw [sepConj_assoc, sepConj_comm Q R, ← sepConj_assoc]

@[simp] theorem emp_sepConj (P : SepPropCore V DivW) : (emp ∗ₛ P) = P :=
  sepPropCore_eq_of_bientails Iris.BI.emp_sep

@[simp] theorem sepConj_emp (P : SepPropCore V DivW) : (P ∗ₛ emp) = P :=
  sepPropCore_eq_of_bientails Iris.BI.sep_emp

instance : Std.Associative (sepConj (V := V) (DivW := DivW)) := ⟨sepConj_assoc⟩
instance : Std.Commutative (sepConj (V := V) (DivW := DivW)) := ⟨sepConj_comm⟩

@[simp] theorem pure_true : (⌜True⌝ₛ : SepPropCore V DivW) = emp :=
  sepPropCore_eq_of_bientails Iris.BI.true_emp

theorem affine_elim (P : SepPropCore V DivW) : P ⊢ₛ emp :=
  Iris.BI.Affine.affine

theorem sepConj_elim_left (P Q : SepPropCore V DivW) : (P ∗ₛ Q) ⊢ₛ P :=
  Iris.BI.sep_elim_left

theorem sepConj_elim_right (P Q : SepPropCore V DivW) : (P ∗ₛ Q) ⊢ₛ Q :=
  Iris.BI.sep_elim_right

theorem sepConj_mono {P1 P2 Q1 Q2 : SepPropCore V DivW} (hp : P1 ⊢ₛ P2) (hq : Q1 ⊢ₛ Q2) :
    (P1 ∗ₛ Q1) ⊢ₛ (P2 ∗ₛ Q2) :=
  Iris.BI.sep_mono hp hq

theorem sepConj_mono_left {P1 P2 : SepPropCore V DivW} (Q : SepPropCore V DivW) (hp : P1 ⊢ₛ P2) :
    (P1 ∗ₛ Q) ⊢ₛ (P2 ∗ₛ Q) :=
  Iris.BI.sep_mono_left hp

theorem sepConj_mono_right (P : SepPropCore V DivW) {Q1 Q2 : SepPropCore V DivW} (hq : Q1 ⊢ₛ Q2) :
    (P ∗ₛ Q1) ⊢ₛ (P ∗ₛ Q2) :=
  Iris.BI.sep_mono_right hq

theorem pure_intro {P : SepPropCore V DivW} {φ : Prop} (hφ : φ) : P ⊢ₛ ⌜φ⌝ₛ :=
  Iris.BI.pure_intro hφ

theorem pure_elim {φ : Prop} {P : SepPropCore V DivW} (h : φ → (emp ⊢ₛ P)) :
    (⌜φ⌝ₛ : SepPropCore V DivW) ⊢ₛ P :=
  Iris.BI.pure_elim' fun hφ => Iris.BI.true_emp.mp.trans (h hφ)

theorem false_elim (P : SepPropCore V DivW) : (⌜False⌝ₛ : SepPropCore V DivW) ⊢ₛ P :=
  pure_elim False.elim

theorem pure_sepConj_intro_left {φ : Prop} {P Q : SepPropCore V DivW} (hφ : φ) (h : P ⊢ₛ Q) :
    P ⊢ₛ (⌜φ⌝ₛ ∗ₛ Q) :=
  pure_sep_intro_l_core hφ h

theorem pure_sepConj_elim_left {φ : Prop} {P Q : SepPropCore V DivW} (h : φ → (P ⊢ₛ Q)) :
    (⌜φ⌝ₛ ∗ₛ P) ⊢ₛ Q :=
  pure_sep_elim_l_core h

theorem pure_sepConj_left_iff {φ : Prop} {P Q : SepPropCore V DivW} :
    ((⌜φ⌝ₛ ∗ₛ P) ⊢ₛ Q) ↔ (φ → (P ⊢ₛ Q)) :=
  ⟨fun h hφ => Entails.trans (pure_sepConj_intro_left hφ Entails.rfl) h,
   pure_sepConj_elim_left⟩

theorem pure_sepConj_pure (φ ψ : Prop) :
    ((⌜φ⌝ₛ : SepPropCore V DivW) ∗ₛ ⌜ψ⌝ₛ) = ⌜φ ∧ ψ⌝ₛ := by
  apply Entails.antisymm
  · exact pure_sepConj_elim_left fun hφ => pure_elim fun hψ => pure_intro ⟨hφ, hψ⟩
  · exact pure_elim fun ⟨hφ, hψ⟩ => pure_sepConj_intro_left hφ (pure_intro hψ)

@[simp] theorem pure_false_sepConj (P : SepPropCore V DivW) :
    ((⌜False⌝ₛ : SepPropCore V DivW) ∗ₛ P) = ⌜False⌝ₛ :=
  Entails.antisymm (pure_sepConj_elim_left False.elim) (false_elim _)

@[simp] theorem sepConj_pure_false (P : SepPropCore V DivW) :
    (P ∗ₛ (⌜False⌝ₛ : SepPropCore V DivW)) = ⌜False⌝ₛ := by
  rw [sepConj_comm, pure_false_sepConj]

@[simp] theorem pers_idem (P : SepPropCore V DivW) : (□ₛ □ₛ P) = (□ₛ P) :=
  sepPropCore_eq_of_bientails Iris.BI.persistently_idem

@[simp] theorem pers_emp : (□ₛ (emp (V := V) (DivW := DivW))) = emp :=
  sepPropCore_eq_of_bientails Iris.BI.persistently_emp_affine

@[simp] theorem pers_pure (φ : Prop) : (□ₛ (⌜φ⌝ₛ : SepPropCore V DivW)) = ⌜φ⌝ₛ :=
  sepPropCore_eq_of_bientails Iris.BI.persistently_pure

theorem pers_sepConj (P Q : SepPropCore V DivW) : (□ₛ (P ∗ₛ Q)) = ((□ₛ P) ∗ₛ (□ₛ Q)) :=
  sepPropCore_eq_of_bientails Iris.BI.persistently_sep

theorem sepExists_sepConj_left {α : Sort _} (Φ : α → SepPropCore V DivW) (Q : SepPropCore V DivW) :
    ((∃ₛ x, Φ x) ∗ₛ Q) = (∃ₛ x, Φ x ∗ₛ Q) :=
  sepPropCore_eq_of_bientails Iris.BI.sep_exists_right

theorem sepExists_sepConj_right {α : Sort _} (P : SepPropCore V DivW) (Φ : α → SepPropCore V DivW) :
    (P ∗ₛ (∃ₛ x, Φ x)) = (∃ₛ x, P ∗ₛ Φ x) :=
  sepPropCore_eq_of_bientails Iris.BI.sep_exists_left

theorem sepOr_sepConj_left (P Q R : SepPropCore V DivW) :
    ((P ∨ₛ Q) ∗ₛ R) = ((P ∗ₛ R) ∨ₛ (Q ∗ₛ R)) :=
  sepPropCore_eq_of_bientails Iris.BI.sep_or_right

theorem sepOr_sepConj_right (P Q R : SepPropCore V DivW) :
    (P ∗ₛ (Q ∨ₛ R)) = ((P ∗ₛ Q) ∨ₛ (P ∗ₛ R)) :=
  sepPropCore_eq_of_bientails Iris.BI.sep_or_left

theorem assert_pure_left {φ : Prop} {P : SepPropCore V DivW} (h : P ⊢ₛ ⌜φ⌝ₛ) :
    P ⊢ₛ (⌜φ⌝ₛ ∗ₛ P) :=
  assert_pure_l_core h

theorem sepImp_intro {P Q R : SepPropCore V DivW} (h : (P ∗ₛ Q) ⊢ₛ R) : P ⊢ₛ (Q -∗ₛ R) :=
  Iris.BI.wand_intro h

theorem sepImp_elim {P Q R : SepPropCore V DivW} (h : P ⊢ₛ (Q -∗ₛ R)) : (P ∗ₛ Q) ⊢ₛ R :=
  Iris.BI.wand_elim h

theorem sepImp_mp (P Q : SepPropCore V DivW) : ((P -∗ₛ Q) ∗ₛ P) ⊢ₛ Q :=
  Iris.BI.wand_elim_left

theorem sepImp_mp_symm (P Q : SepPropCore V DivW) : (P ∗ₛ (P -∗ₛ Q)) ⊢ₛ Q :=
  Iris.BI.wand_elim_right

theorem sepImp_mono {P1 P2 Q1 Q2 : SepPropCore V DivW} (hp : P2 ⊢ₛ P1) (hq : Q1 ⊢ₛ Q2) :
    (P1 -∗ₛ Q1) ⊢ₛ (P2 -∗ₛ Q2) :=
  Iris.BI.wand_mono hp hq

theorem sepExists_intro {α : Sort _} (Φ : α → SepPropCore V DivW) (x : α) :
    Φ x ⊢ₛ (∃ₛ y, Φ y) :=
  Iris.BI.exists_intro (Ψ := fun y => (Φ y).toU) x

theorem sepExists_elim {α : Sort _} {Φ : α → SepPropCore V DivW} {Q : SepPropCore V DivW}
    (h : ∀ x, Φ x ⊢ₛ Q) : (∃ₛ x, Φ x) ⊢ₛ Q :=
  Iris.BI.exists_elim h

theorem sepForall_intro {α : Sort _} {P : SepPropCore V DivW} {Φ : α → SepPropCore V DivW}
    (h : ∀ x, P ⊢ₛ Φ x) : P ⊢ₛ (∀ₛ x, Φ x) :=
  Iris.BI.forall_intro h

theorem sepForall_elim {α : Sort _} (Φ : α → SepPropCore V DivW) (x : α) :
    (∀ₛ y, Φ y) ⊢ₛ Φ x :=
  Iris.BI.forall_elim x

theorem sepAnd_intro {P Q R : SepPropCore V DivW} (hq : P ⊢ₛ Q) (hr : P ⊢ₛ R) : P ⊢ₛ (Q ∧ₛ R) :=
  Iris.BI.and_intro hq hr

theorem sepAnd_elim_left (P Q : SepPropCore V DivW) : (P ∧ₛ Q) ⊢ₛ P :=
  Iris.BI.and_elim_l

theorem sepAnd_elim_right (P Q : SepPropCore V DivW) : (P ∧ₛ Q) ⊢ₛ Q :=
  Iris.BI.and_elim_r

theorem sepOr_intro_left (P Q : SepPropCore V DivW) : P ⊢ₛ (P ∨ₛ Q) :=
  Iris.BI.or_intro_l

theorem sepOr_intro_right (P Q : SepPropCore V DivW) : Q ⊢ₛ (P ∨ₛ Q) :=
  Iris.BI.or_intro_r

theorem sepOr_elim {P Q R : SepPropCore V DivW} (hp : P ⊢ₛ R) (hq : Q ⊢ₛ R) : (P ∨ₛ Q) ⊢ₛ R :=
  Iris.BI.or_elim hp hq

theorem pers_elim (P : SepPropCore V DivW) : (□ₛ P) ⊢ₛ P :=
  Iris.BI.persistently_elim

theorem pers_mono {P Q : SepPropCore V DivW} (h : P ⊢ₛ Q) : (□ₛ P) ⊢ₛ (□ₛ Q) :=
  Iris.BI.persistently_mono h

theorem pers_dup_box (P : SepPropCore V DivW) : (□ₛ P) = ((□ₛ P) ∗ₛ (□ₛ P)) :=
  sepPropCore_eq_of_bientails Iris.BI.persistently_sep_persistently.symm

/-! ## 4. Persistence Typeclass (`SepPersistent`) & Basic Update (`bupd`) Laws -/

class SepPersistent (P : SepPropCore V DivW) : Prop where
  persistent : P ⊢ₛ □ₛ P

theorem sepPersistent_of_coreId {P : SepPropCore V DivW} {a : WorldURCore V DivW}
    (hc : Iris.ORA.CoreId a) (hP : P.toU = UPred.ownM a := by rfl) :
    SepPersistent P where
  persistent := by
    have : Iris.ORA.CoreId a := hc
    rw [Entails_eq_raw, pers_toU, hP]
    exact Iris.BI.Persistent.persistent

instance sepPersistent_emp : SepPersistent (emp (V := V) (DivW := DivW)) where
  persistent := Entails.of_eq pers_emp.symm

instance sepPersistent_pure (φ : Prop) : SepPersistent (⌜φ⌝ₛ : SepPropCore V DivW) where
  persistent := Entails.of_eq (pers_pure φ).symm

instance sepPersistent_pers (P : SepPropCore V DivW) : SepPersistent (□ₛ P) where
  persistent := Entails.of_eq (pers_idem P).symm

instance sepPersistent_sepConj (P Q : SepPropCore V DivW)
    [hp : SepPersistent P] [hq : SepPersistent Q] :
    SepPersistent (P ∗ₛ Q) where
  persistent := by
    rw [pers_sepConj]
    exact sepConj_mono hp.persistent hq.persistent

instance sepPersistent_sepAnd (P Q : SepPropCore V DivW)
    [hp : SepPersistent P] [hq : SepPersistent Q] :
    SepPersistent (P ∧ₛ Q) where
  persistent :=
    (Iris.BI.and_mono hp.persistent hq.persistent).trans Iris.BI.persistently_and.mpr

instance sepPersistent_sepOr (P Q : SepPropCore V DivW)
    [hp : SepPersistent P] [hq : SepPersistent Q] :
    SepPersistent (P ∨ₛ Q) where
  persistent :=
    (Iris.BI.or_mono hp.persistent hq.persistent).trans Iris.BI.persistently_or.mpr

instance sepPersistent_sepExists {α : Sort _} (Φ : α → SepPropCore V DivW)
    [h : ∀ x, SepPersistent (Φ x)] : SepPersistent (∃ₛ x, Φ x) where
  persistent :=
    sepExists_elim fun x =>
      Entails.trans (h x).persistent (pers_mono (sepExists_intro Φ x))

instance sepPersistent_sepForall {α : Sort _} (Φ : α → SepPropCore V DivW)
    [h : ∀ x, SepPersistent (Φ x)] : SepPersistent (∀ₛ x, Φ x) where
  persistent :=
    (Iris.BI.forall_mono fun x => (h x).persistent).trans Iris.BI.persistently_forall.mpr

@[simp] theorem pers_eq_self (P : SepPropCore V DivW) [hp : SepPersistent P] : (□ₛ P) = P :=
  Entails.antisymm (pers_elim P) hp.persistent

theorem pers_dup (P : SepPropCore V DivW) [SepPersistent P] : P = (P ∗ₛ P) := by
  have hbox := pers_dup_box P
  rwa [pers_eq_self P] at hbox

theorem pers_and_eq_sepConj (P Q : SepPropCore V DivW) [hp : SepPersistent P] :
    (P ∧ₛ Q) = (P ∗ₛ Q) := by
  apply Entails.antisymm
  · exact (Iris.BI.and_mono_left hp.persistent).trans
      (Iris.BI.persistently_and_imp_sep.trans (Iris.BI.sep_mono_left Iris.BI.persistently_elim))
  · exact sepAnd_intro (sepConj_elim_left P Q) (sepConj_elim_right P Q)

theorem bupd_intro (P : SepPropCore V DivW) : P ⊢ₛ |==>ₛ P := Iris.bupd_intro

theorem bupd_mono {P Q : SepPropCore V DivW} (h : P ⊢ₛ Q) : (|==>ₛ P) ⊢ₛ (|==>ₛ Q) :=
  Iris.bupd_mono h

@[simp] theorem bupd_trans (P : SepPropCore V DivW) : (|==>ₛ |==>ₛ P) = (|==>ₛ P) :=
  sepPropCore_eq_of_bientails Iris.bupd_idem

theorem bupd_frame_r (P R : SepPropCore V DivW) : ((|==>ₛ P) ∗ₛ R) ⊢ₛ |==>ₛ (P ∗ₛ R) :=
  Iris.bupd_frame_right

theorem bupd_frame_l (P Q : SepPropCore V DivW) : (P ∗ₛ (|==>ₛ Q)) ⊢ₛ |==>ₛ (P ∗ₛ Q) :=
  Iris.bupd_frame_left

theorem bupd_sepConj (P Q : SepPropCore V DivW) : ((|==>ₛ P) ∗ₛ (|==>ₛ Q)) ⊢ₛ |==>ₛ (P ∗ₛ Q) :=
  Iris.bupd_sep

theorem bupd_sepExists {α : Sort _} (Φ : α → SepPropCore V DivW) :
    (∃ₛ x, |==>ₛ Φ x) ⊢ₛ |==>ₛ (∃ₛ x, Φ x) :=
  Iris.bupd_exist

theorem bupd_pure_elim_sep {φ : Prop} :
    (|==>ₛ (⌜φ⌝ₛ : SepPropCore V DivW)) ⊢ₛ ⌜φ⌝ₛ :=
  bupd_pure_elim_core

@[simp] theorem bupd_pure (φ : Prop) :
    (|==>ₛ (⌜φ⌝ₛ : SepPropCore V DivW)) = ⌜φ⌝ₛ :=
  Entails.antisymm bupd_pure_elim_sep (bupd_intro ⌜φ⌝ₛ)

theorem bupd_pure_left {φ : Prop} {P : SepPropCore V DivW} :
    ((|==>ₛ (⌜φ⌝ₛ : SepPropCore V DivW)) ∗ₛ P) ⊢ₛ (⌜φ⌝ₛ ∗ₛ P) := by
  rw [bupd_pure]; exact Entails.rfl

/-! ## 5. Dynamic Ghost Heap Assertions & Updates (`GName := Nat`) -/

def ownGhostSep (s : GhostSchemaRaw) (γ : GName) (x : GhostSlotCMRA s) : SepPropCore V DivW :=
  ⟨ownGhostSlotCore V DivW s γ x⟩

@[simp] theorem ownGhostSep_toU (s : GhostSchemaRaw) (γ : GName) (x : GhostSlotCMRA s) :
    (ownGhostSep (V := V) (DivW := DivW) s γ x).toU = ownGhostSlotCore V DivW s γ x := by rfl

theorem ownGhostSep_op (s : GhostSchemaRaw) (γ : GName) (x y : GhostSlotCMRA s) :
    ownGhostSep (V := V) (DivW := DivW) s γ (x • y) =
      (ownGhostSep s γ x ∗ₛ ownGhostSep s γ y) :=
  SepPropCore.ext (ownGhostSlotCore_op V DivW s γ x y)

theorem ownGhostSep_validN_zero {s : GhostSchemaRaw} {γ : GName} {x : GhostSlotCMRA s} :
    ownGhostSep (V := V) (DivW := DivW) s γ x ⊢ₛ ⌜✓{0} x⌝ₛ :=
  ownGhostSlotCore_validN_zero V DivW

def ghostExclNat (γ : GName) (v : Nat) : SepPropCore V DivW :=
  ownGhostSep .exclNat γ (.excl ⟨v⟩)

def ghostExclBytes (γ : GName) (bs : List (BitVec 8)) : SepPropCore V DivW :=
  ownGhostSep .exclBytes γ (.excl ⟨bs⟩)

def ghostAgreeBytes (γ : GName) (bs : List (BitVec 8)) : SepPropCore V DivW :=
  ownGhostSep .agreeBytes γ (Iris.toAgree ⟨bs⟩)

def ghostDfracNat (γ : GName) (dq : Dfrac) (v : Nat) : SepPropCore V DivW :=
  ownGhostSep .dfracNat γ (dfracToIris dq, Iris.toAgree ⟨v⟩)

def ghostDfracBytes (γ : GName) (dq : Dfrac) (bs : List (BitVec 8)) : SepPropCore V DivW :=
  ownGhostSep .dfracBytes γ (dfracToIris dq, Iris.toAgree ⟨bs⟩)

def ghostNatMapAuth (γ : GName) (m : Nat → Option (List (BitVec 8))) : SepPropCore V DivW :=
  ownGhostSep .authNatMap γ (Iris.View.Auth (.own 1) ⟨m⟩)

def ghostNatMapFrag (γ : GName) (k : Nat) (dq : Dfrac) (bs : List (BitVec 8)) : SepPropCore V DivW :=
  ownGhostSep .authNatMap γ (Iris.View.Frag (Iris.GenMap.singleton k (dfracToIris dq, Iris.toAgree ⟨bs⟩)))

@[simp] theorem ghostExclNat_toU (γ : GName) (v : Nat) :
    (ghostExclNat (V := V) (DivW := DivW) γ v).toU = ownGhostSlotCore V DivW .exclNat γ (.excl ⟨v⟩) := by rfl
@[simp] theorem ghostExclBytes_toU (γ : GName) (bs : List (BitVec 8)) :
    (ghostExclBytes (V := V) (DivW := DivW) γ bs).toU = ownGhostSlotCore V DivW .exclBytes γ (.excl ⟨bs⟩) := by rfl
@[simp] theorem ghostAgreeBytes_toU (γ : GName) (bs : List (BitVec 8)) :
    (ghostAgreeBytes (V := V) (DivW := DivW) γ bs).toU = ownGhostSlotCore V DivW .agreeBytes γ (Iris.toAgree ⟨bs⟩) := by rfl
@[simp] theorem ghostDfracNat_toU (γ : GName) (dq : Dfrac) (v : Nat) :
    (ghostDfracNat (V := V) (DivW := DivW) γ dq v).toU = ownGhostSlotCore V DivW .dfracNat γ (dfracToIris dq, Iris.toAgree ⟨v⟩) := by rfl
@[simp] theorem ghostDfracBytes_toU (γ : GName) (dq : Dfrac) (bs : List (BitVec 8)) :
    (ghostDfracBytes (V := V) (DivW := DivW) γ dq bs).toU = ownGhostSlotCore V DivW .dfracBytes γ (dfracToIris dq, Iris.toAgree ⟨bs⟩) := by rfl
@[simp] theorem ghostNatMapAuth_toU (γ : GName) (m : Nat → Option (List (BitVec 8))) :
    (ghostNatMapAuth (V := V) (DivW := DivW) γ m).toU = ownGhostSlotCore V DivW .authNatMap γ (Iris.View.Auth (.own 1) ⟨m⟩) := by rfl
@[simp] theorem ghostNatMapFrag_toU (γ : GName) (k : Nat) (dq : Dfrac) (bs : List (BitVec 8)) :
    (ghostNatMapFrag (V := V) (DivW := DivW) γ k dq bs).toU =
      ownGhostSlotCore V DivW .authNatMap γ (Iris.View.Frag (Iris.GenMap.singleton k (dfracToIris dq, Iris.toAgree ⟨bs⟩))) := by rfl

instance sepPersistent_ghostAgreeBytes (γ : GName) (bs : List (BitVec 8)) :
    SepPersistent (ghostAgreeBytes (V := V) (DivW := DivW) γ bs) :=
  sepPersistent_of_coreId (coreId_ownGhostSlotCore V DivW (s := .agreeBytes) (γ := γ)
    (x := Iris.toAgree ⟨bs⟩))

instance sepPersistent_ghostDfracNat_discarded (γ : GName) (v : Nat) :
    SepPersistent (ghostDfracNat (V := V) (DivW := DivW) γ .discarded v) :=
  sepPersistent_of_coreId (coreId_ownGhostSlotCore V DivW (s := .dfracNat) (γ := γ)
    (x := (.discard, Iris.toAgree ⟨v⟩)))

instance sepPersistent_ghostDfracBytes_discarded (γ : GName) (bs : List (BitVec 8)) :
    SepPersistent (ghostDfracBytes (V := V) (DivW := DivW) γ .discarded bs) :=
  sepPersistent_of_coreId (coreId_ownGhostSlotCore V DivW (s := .dfracBytes) (γ := γ)
    (x := (.discard, Iris.toAgree ⟨bs⟩)))

instance sepPersistent_ghostNatMapFrag_discarded (γ : GName) (k : Nat) (bs : List (BitVec 8)) :
    SepPersistent (ghostNatMapFrag (V := V) (DivW := DivW) γ k .discarded bs) := by
  refine sepPersistent_of_coreId ?_
  have hfrag : Iris.ORA.CoreId
      (Iris.View.Frag (Iris.GenMap.singleton k ((.discard : Iris.DFrac), Iris.toAgree (DiscreteVal.mk bs))) :
        Iris.View NatMapViewRel) := by
    refine ⟨congrArg Option.some (congrArg Iris.View.Frag ?_)⟩
    apply Iris.GenMap.ext; funext k'
    change ((Iris.GenMap.singleton k ((.discard : Iris.DFrac), Iris.toAgree (DiscreteVal.mk bs))).car k').bind
      Iris.ORA.pcore = _
    by_cases hk : k' = k
    · subst hk; rw [Iris.GenMap.singleton_map_in]; rfl
    · rw [Iris.GenMap.singleton_map_none hk]; rfl
  exact coreId_ownGhostSlotCore V DivW (s := .authNatMap) (γ := γ) (hx := hfrag)

theorem ghostExclNat_alloc (v : Nat) :
    (emp (V := V) (DivW := DivW)) ⊢ₛ |==>ₛ ∃ₛ γ, ghostExclNat γ v :=
  ownGhostSlotCore_alloc V DivW .exclNat (.excl ⟨v⟩) trivial

theorem ghostExclNat_update (γ : GName) (v v' : Nat) :
    ghostExclNat (V := V) (DivW := DivW) γ v ⊢ₛ |==>ₛ ghostExclNat γ v' :=
  ownGhostSlotCore_bupd_update V DivW (excl_update v v')

theorem ghostExclNat_disjoint (γ : GName) (v1 v2 : Nat) :
    (ghostExclNat (V := V) (DivW := DivW) γ v1 ∗ₛ ghostExclNat γ v2) ⊢ₛ ⌜False⌝ₛ := by
  unfold ghostExclNat
  rw [← ownGhostSep_op]
  exact Entails.trans ownGhostSep_validN_zero (pure_elim fun hv => False.elim hv)

theorem ghostExclBytes_alloc (bs : List (BitVec 8)) :
    (emp (V := V) (DivW := DivW)) ⊢ₛ |==>ₛ ∃ₛ γ, ghostExclBytes γ bs :=
  ownGhostSlotCore_alloc V DivW .exclBytes (.excl ⟨bs⟩) trivial

theorem ghostExclBytes_update (γ : GName) (bs bs' : List (BitVec 8)) :
    ghostExclBytes (V := V) (DivW := DivW) γ bs ⊢ₛ |==>ₛ ghostExclBytes γ bs' :=
  ownGhostSlotCore_bupd_update V DivW (excl_update bs bs')

theorem ghostExclBytes_disjoint (γ : GName) (bs1 bs2 : List (BitVec 8)) :
    (ghostExclBytes (V := V) (DivW := DivW) γ bs1 ∗ₛ ghostExclBytes γ bs2) ⊢ₛ ⌜False⌝ₛ := by
  unfold ghostExclBytes
  rw [← ownGhostSep_op]
  exact Entails.trans ownGhostSep_validN_zero (pure_elim fun hv => False.elim hv)

theorem ghostAgreeBytes_alloc (bs : List (BitVec 8)) :
    (emp (V := V) (DivW := DivW)) ⊢ₛ |==>ₛ ∃ₛ γ, ghostAgreeBytes γ bs :=
  ownGhostSlotCore_alloc V DivW .agreeBytes (Iris.toAgree ⟨bs⟩) Iris.Agree.toAgree_valid

theorem ghostAgreeBytes_agree (γ : GName) (bs1 bs2 : List (BitVec 8)) :
    (ghostAgreeBytes (V := V) (DivW := DivW) γ bs1 ∗ₛ ghostAgreeBytes γ bs2) ⊢ₛ ⌜bs1 = bs2⌝ₛ := by
  unfold ghostAgreeBytes
  rw [← ownGhostSep_op]
  refine Entails.trans ownGhostSep_validN_zero (pure_elim fun hv => pure_intro ?_)
  exact congrArg DiscreteVal.val (Iris.toAgree.inj (Iris.Agree.op_invN hv))

theorem ghostDfracNat_alloc (v : Nat) :
    (emp (V := V) (DivW := DivW)) ⊢ₛ |==>ₛ ∃ₛ γ, ghostDfracNat γ .full v := by
  unfold ghostDfracNat
  simp only [dfracToIris_full]
  exact ownGhostSlotCore_alloc V DivW .dfracNat (.own 1, Iris.toAgree ⟨v⟩)
    ⟨Iris.DFrac.valid_own_one, Iris.Agree.toAgree_valid⟩

theorem ghostDfracNat_split_own (γ : GName) (q1 q2 : Qp) (v : Nat) :
    ghostDfracNat (V := V) (DivW := DivW) γ (.own (q1 + q2)) v =
      (ghostDfracNat γ (.own q1) v ∗ₛ ghostDfracNat γ (.own q2) v) := by
  unfold ghostDfracNat
  rw [← ownGhostSep_op]
  exact congrArg (ownGhostSep .dfracNat γ)
    (Prod.ext (dfracToIris_own_add q1 q2) (Iris.Agree.idemp (x := Iris.toAgree (DiscreteVal.mk v))).symm)

theorem ghostDfracNat_persist (γ : GName) (dq : Dfrac) (v : Nat) :
    ghostDfracNat (V := V) (DivW := DivW) γ dq v ⊢ₛ |==>ₛ ghostDfracNat γ .discarded v :=
  ownGhostSlotCore_bupd_update V DivW (dfrac_agree_persist_update (dfracToIris dq) v)

theorem ghostDfracNat_update (γ : GName) (v v' : Nat) :
    ghostDfracNat (V := V) (DivW := DivW) γ .full v ⊢ₛ |==>ₛ ghostDfracNat γ .full v' := by
  unfold ghostDfracNat
  rw [dfracToIris_full]
  exact ownGhostSlotCore_bupd_update V DivW (dfrac_agree_own_one_update v v')

theorem ghostDfracNat_agree (γ : GName) (dq1 dq2 : Dfrac) (v1 v2 : Nat) :
    (ghostDfracNat (V := V) (DivW := DivW) γ dq1 v1 ∗ₛ ghostDfracNat γ dq2 v2) ⊢ₛ ⌜v1 = v2⌝ₛ := by
  unfold ghostDfracNat
  rw [← ownGhostSep_op]
  refine Entails.trans ownGhostSep_validN_zero (pure_elim fun hv => pure_intro ?_)
  exact congrArg DiscreteVal.val (Iris.toAgree.inj (Iris.Agree.op_invN hv.2))

theorem ghostDfracBytes_alloc (bs : List (BitVec 8)) :
    (emp (V := V) (DivW := DivW)) ⊢ₛ |==>ₛ ∃ₛ γ, ghostDfracBytes γ .full bs := by
  unfold ghostDfracBytes
  simp only [dfracToIris_full]
  exact ownGhostSlotCore_alloc V DivW .dfracBytes (.own 1, Iris.toAgree ⟨bs⟩)
    ⟨Iris.DFrac.valid_own_one, Iris.Agree.toAgree_valid⟩

theorem ghostDfracBytes_split_own (γ : GName) (q1 q2 : Qp) (bs : List (BitVec 8)) :
    ghostDfracBytes (V := V) (DivW := DivW) γ (.own (q1 + q2)) bs =
      (ghostDfracBytes γ (.own q1) bs ∗ₛ ghostDfracBytes γ (.own q2) bs) := by
  unfold ghostDfracBytes
  rw [← ownGhostSep_op]
  exact congrArg (ownGhostSep .dfracBytes γ)
    (Prod.ext (dfracToIris_own_add q1 q2) (Iris.Agree.idemp (x := Iris.toAgree (DiscreteVal.mk bs))).symm)

theorem ghostDfracBytes_persist (γ : GName) (dq : Dfrac) (bs : List (BitVec 8)) :
    ghostDfracBytes (V := V) (DivW := DivW) γ dq bs ⊢ₛ |==>ₛ ghostDfracBytes γ .discarded bs :=
  ownGhostSlotCore_bupd_update V DivW (dfrac_agree_persist_update (dfracToIris dq) bs)

theorem ghostDfracBytes_update (γ : GName) (bs bs' : List (BitVec 8)) :
    ghostDfracBytes (V := V) (DivW := DivW) γ .full bs ⊢ₛ |==>ₛ ghostDfracBytes γ .full bs' := by
  unfold ghostDfracBytes
  rw [dfracToIris_full]
  exact ownGhostSlotCore_bupd_update V DivW (dfrac_agree_own_one_update bs bs')

theorem ghostDfracBytes_agree (γ : GName) (dq1 dq2 : Dfrac) (bs1 bs2 : List (BitVec 8)) :
    (ghostDfracBytes (V := V) (DivW := DivW) γ dq1 bs1 ∗ₛ ghostDfracBytes γ dq2 bs2) ⊢ₛ
      ⌜bs1 = bs2⌝ₛ := by
  unfold ghostDfracBytes
  rw [← ownGhostSep_op]
  refine Entails.trans ownGhostSep_validN_zero (pure_elim fun hv => pure_intro ?_)
  exact congrArg DiscreteVal.val (Iris.toAgree.inj (Iris.Agree.op_invN hv.2))

theorem ghostNatMap_alloc_empty :
    (emp (V := V) (DivW := DivW)) ⊢ₛ |==>ₛ ∃ₛ γ, ghostNatMapAuth γ (fun _ => none) :=
  ownGhostSlotCore_alloc V DivW .authNatMap (Iris.View.Auth (.own 1) ⟨fun _ => none⟩)
    natMap_auth_empty_valid

theorem ghostNatMap_insert {γ : GName} {m : Nat → Option (List (BitVec 8))}
    {k : Nat} (bs : List (BitVec 8)) (hfresh : m k = none) :
    ghostNatMapAuth (V := V) (DivW := DivW) γ m ⊢ₛ
      |==>ₛ (ghostNatMapAuth γ (fun k' => if k' = k then some bs else m k') ∗ₛ
             ghostNatMapFrag γ k .full bs) := by
  unfold ghostNatMapAuth ghostNatMapFrag
  rw [dfracToIris_full, ← ownGhostSep_op]
  exact ownGhostSlotCore_bupd_update V DivW (natMap_insert_update m k bs hfresh)

theorem ghostNatMap_update {γ : GName} {m : Nat → Option (List (BitVec 8))}
    {k : Nat} (bs bs' : List (BitVec 8)) :
    (ghostNatMapAuth (V := V) (DivW := DivW) γ m ∗ₛ ghostNatMapFrag γ k .full bs) ⊢ₛ
      |==>ₛ (ghostNatMapAuth γ (fun k' => if k' = k then some bs' else m k') ∗ₛ
             ghostNatMapFrag γ k .full bs') := by
  unfold ghostNatMapAuth ghostNatMapFrag
  rw [dfracToIris_full, ← ownGhostSep_op, ← ownGhostSep_op]
  exact ownGhostSlotCore_bupd_update V DivW (natMap_update_key m k bs bs')

theorem ghostNatMap_lookup {γ : GName} {m : Nat → Option (List (BitVec 8))}
    {k : Nat} {dq : Dfrac} {bs : List (BitVec 8)} :
    (ghostNatMapAuth (V := V) (DivW := DivW) γ m ∗ₛ ghostNatMapFrag γ k dq bs) ⊢ₛ
      ⌜m k = some bs⌝ₛ := by
  unfold ghostNatMapAuth ghostNatMapFrag
  rw [← ownGhostSep_op]
  exact Entails.trans ownGhostSep_validN_zero (pure_elim fun hv => pure_intro (natMap_lookup_validN_zero hv))

theorem ghostNatMapFrag_persist (γ : GName) (k : Nat) (dq : Dfrac) (bs : List (BitVec 8)) :
    ghostNatMapFrag (V := V) (DivW := DivW) γ k dq bs ⊢ₛ |==>ₛ ghostNatMapFrag γ k .discarded bs :=
  ownGhostSlotCore_bupd_update V DivW (natMap_frag_persist_update k (dfracToIris dq) bs)

theorem ghostNatMapFrag_split_own (γ : GName) (k : Nat) (q1 q2 : Qp) (bs : List (BitVec 8)) :
    ghostNatMapFrag (V := V) (DivW := DivW) γ k (.own (q1 + q2)) bs =
      (ghostNatMapFrag γ k (.own q1) bs ∗ₛ ghostNatMapFrag γ k (.own q2) bs) := by
  unfold ghostNatMapFrag
  rw [← ownGhostSep_op]
  apply congrArg (ownGhostSep .authNatMap γ)
  apply congrArg Iris.View.Frag
  rw [Iris.GenMap.singleton_map_op]
  exact congrArg (Iris.GenMap.singleton k)
    (Prod.ext (dfracToIris_own_add q1 q2) (Iris.Agree.idemp (x := Iris.toAgree (DiscreteVal.mk bs))).symm)

/-! ## 6. Machine Resource Assertions, `SepNoStop`, & Algebraic Laws -/

def ownFragSep (f : MachineFragCore Regs LinuxUR) : SepPropCore V DivW :=
  ⟨ownFragCore V DivW f⟩

@[simp] theorem ownFragSep_toU (f : MachineFragCore Regs LinuxUR) :
    (ownFragSep (V := V) (DivW := DivW) f).toU = ownFragCore V DivW f := by rfl

theorem ownFragSep_unit : ownFragSep (V := V) (DivW := DivW) ({} : MachineFragCore Regs LinuxUR) = emp :=
  SepPropCore.ext (ownFragCore_unit V DivW)

theorem ownFragSep_op (f1 f2 : MachineFragCore Regs LinuxUR) :
    ownFragSep (V := V) (DivW := DivW) (f1 • f2) = (ownFragSep f1 ∗ₛ ownFragSep f2) :=
  SepPropCore.ext (ownFragCore_op V DivW f1 f2)

noncomputable def countFreeVaSlotsAt (cfg : VaSlotConfig) (g : VaGranularity) (m : Memory) : Nat :=
  freeVaSlotsAtCore cfg g m

noncomputable abbrev countFreeVaSlots (cfg : VaSlotConfig) (m : Memory) : Nat :=
  countFreeVaSlotsAt cfg .gib64 m

@[simp] theorem countFreeVaSlotsAt_gib64 (cfg : VaSlotConfig) (m : Memory) :
    countFreeVaSlotsAt cfg .gib64 m = countFreeVaSlots cfg m := by rfl

theorem countFreeVaSlotsAt_ge_initSupply_of_window2 (cfg : VaSlotConfig) (g : VaGranularity)
    {m : Memory} {wLo wLen : Nat}
    (hwLen : wLen ≤ 2 * g.slotBytes)
    (hunm : ∀ a : BitVec 64, 2 ^ 38 ≤ a.toNat →
      (a.toNat < wLo ∨ wLo + wLen ≤ a.toNat) → m.perm a = none) :
    cfg.initSupply g ≤ countFreeVaSlotsAt cfg g m :=
  freeVaSlotsAtCore_ge_initSupply_of_window2 cfg g hwLen hunm

theorem countFreeVaSlotsAt_ge_initSupply_of_window (cfg : VaSlotConfig) (g : VaGranularity)
    {m : Memory} {wLo wLen : Nat}
    (hwLen : wLen ≤ g.slotBytes)
    (hunm : ∀ a : BitVec 64, 2 ^ 38 ≤ a.toNat →
      (a.toNat < wLo ∨ wLo + wLen ≤ a.toNat) → m.perm a = none) :
    cfg.initSupply g ≤ countFreeVaSlotsAt cfg g m :=
  freeVaSlotsAtCore_ge_initSupply_of_window cfg g hwLen hunm

def regsOwn (rb : Regs) : SepPropCore V DivW := ownFragSep (fragRegsCore rb)
def tpidrOwn (dq : Dfrac) (tp : BitVec 64) : SepPropCore V DivW := ownFragSep (fragTpidrCore (dfracToIris dq) tp)
def ptsTo (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : SepPropCore V DivW :=
  ownFragSep (fragPtsToCore addr (dfracToIris dq) bs)
def ptsToUninit (addr : BitVec 64) (len : Nat) : SepPropCore V DivW :=
  ownFragSep (fragPtsToUninitCore addr len)
def ptsToLazyFree (addr : BitVec 64) (len : Nat) : SepPropCore V DivW :=
  ownFragSep (fragLazyFreeCore addr len)
def codeAt (addr : BitVec 64) (bs : List (BitVec 8)) : SepPropCore V DivW :=
  ownFragSep (fragCodeAtCore addr bs)
def protNoneRange (addr : BitVec 64) (len : Nat) : SepPropCore V DivW :=
  ownFragSep (fragProtNoneCore addr len)
def anonRange (addr : BitVec 64) (len : Nat) : SepPropCore V DivW :=
  ownFragSep (fragAnonRangeCore addr len)
def vaSlotsAt (g : VaGranularity) (k : Nat) : SepPropCore V DivW :=
  ownFragSep (fragVaSlotsAtCore g k)
abbrev vaSlots (k : Nat) : SepPropCore V DivW := vaSlotsAt .gib64 k
def vmaTokenAt (g : VaGranularity) (addr : BitVec 64) (size : Nat) : SepPropCore V DivW :=
  ownFragSep (fragVmaTokenAtCore g addr size)
abbrev vmaToken (addr : BitVec 64) (size : Nat) : SepPropCore V DivW := vmaTokenAt .gib64 addr size
def sigActionsOwn (acts : BitVec 32 → SigAction) : SepPropCore V DivW :=
  ownFragSep (fragSigActionsCore acts)
def sigAltStackOwn (sas : SigAltStack) : SepPropCore V DivW :=
  ownFragSep (fragSigAltStackCore sas)
def sigMaskOwn (mask : BitVec 64) : SepPropCore V DivW :=
  ownFragSep (fragSigMaskCore mask)
def sigPendingOwn (pend : BitVec 64) : SepPropCore V DivW :=
  ownFragSep (fragSigPendingCore pend)
def exclFuel (k : Nat) : SepPropCore V DivW := ownFragSep (fragExclFuelCore k)
def brkOwn (brkStart brk : BitVec 64) : SepPropCore V DivW :=
  ownFragSep (fragBrkCore brkStart brk)
def brkUnmapped (lo hi : Nat) : SepPropCore V DivW :=
  ownFragSep (fragBrkUnmappedCore lo hi)
abbrev brkUnmappedTo (lo : BitVec 64) (hi : Nat) : SepPropCore V DivW :=
  brkUnmapped lo.toNat hi
def physMem (bytes : Nat) : SepPropCore V DivW := ownFragSep (fragPhysMemCore bytes)
def fdOwn (fd : BitVec 64) (dq : Dfrac) (entry : FdEntry) : SepPropCore V DivW :=
  ownFragSep (fragFdOwnCore fd (dfracToIris dq) entry)
def fdCredit (k : Nat) : SepPropCore V DivW := ownFragSep (fragFdCreditCore k)
def stdinStream (bs : List (BitVec 8)) : SepPropCore V DivW := ownFragSep (fragStdinCore bs)
def stdinInteractive (pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3)
    (allBytes : Option (List (BitVec 8)) := none) : SepPropCore V DivW :=
  ownFragSep (fragStdinInteractiveCore pos avail queue kIn kOut kErr closed allBytes)
def channelTrace (evs : List StdioChannelEvent) : SepPropCore V DivW :=
  ownFragSep (fragChannelTraceCore evs)
def stdoutStream (bs : List (BitVec 8)) : SepPropCore V DivW := ownFragSep (fragStdoutCore bs)
def stderrStream (bs : List (BitVec 8)) : SepPropCore V DivW := ownFragSep (fragStderrCore bs)
def fsEntries (dq : Dfrac) (entries : FsPath → Option FsEntry) : SepPropCore V DivW :=
  ownFragSep (fragFsEntriesCore (dfracToIris dq) entries)
def memPool (m : Memory) (dom : BitVec 64 → Bool) : SepPropCore V DivW :=
  ownFragSep (memPoolFragCore m dom)
noncomputable def stateBaseWorldAt (g : VaGranularity) (s : State) : SepPropCore V DivW :=
  ownFragSep (stateBaseFragAtCore V g s)
noncomputable abbrev stateBaseWorld (s : State) : SepPropCore V DivW :=
  stateBaseWorldAt .gib64 s
noncomputable def fullStateWorldAt (g : VaGranularity) (s : State) : SepPropCore V DivW :=
  ownFragSep (fullStateFragAtCore V g s)
noncomputable abbrev fullStateWorld (s : State) : SepPropCore V DivW :=
  fullStateWorldAt .gib64 s
noncomputable def fullStateWorldInteractiveAt (g : VaGranularity) (s : State) : SepPropCore V DivW :=
  ownFragSep (fullStateInteractiveFragAtCore V g s)
noncomputable abbrev fullStateWorldInteractive (s : State) : SepPropCore V DivW :=
  fullStateWorldInteractiveAt .gib64 s
noncomputable def stateBaseWorldBrk (lo hi : Nat) (s : State) : SepPropCore V DivW :=
  ownFragSep (stateBaseFragBrkCore V lo hi s)
noncomputable def fullStateWorldBrk (lo hi : Nat) (s : State) : SepPropCore V DivW :=
  ownFragSep (fullStateFragBrkCore V lo hi s)
def stopAllowed (onStop : State → Prop) : SepPropCore V DivW :=
  ⟨ownStopAllowedCore V DivW onStop⟩

@[simp] theorem vaSlotsAt_gib64 (k : Nat) :
    vaSlotsAt (V := V) (DivW := DivW) .gib64 k = vaSlots k := by rfl
@[simp] theorem vmaTokenAt_gib64 (addr : BitVec 64) (size : Nat) :
    vmaTokenAt (V := V) (DivW := DivW) .gib64 addr size = vmaToken addr size := by rfl
@[simp] theorem stateBaseWorldAt_gib64 (s : State) :
    stateBaseWorldAt (V := V) (DivW := DivW) .gib64 s = stateBaseWorld s := by rfl
@[simp] theorem fullStateWorldAt_gib64 (s : State) :
    fullStateWorldAt (V := V) (DivW := DivW) .gib64 s = fullStateWorld s := by rfl
@[simp] theorem fullStateWorldInteractiveAt_gib64 (s : State) :
    fullStateWorldInteractiveAt (V := V) (DivW := DivW) .gib64 s = fullStateWorldInteractive s := by rfl

@[simp] theorem regsOwn_toU (rb : Regs) :
    (regsOwn (V := V) (DivW := DivW) rb).toU = ownFragCore V DivW (fragRegsCore rb) := by rfl
@[simp] theorem tpidrOwn_toU (dq : Dfrac) (tp : BitVec 64) :
    (tpidrOwn (V := V) (DivW := DivW) dq tp).toU = ownFragCore V DivW (fragTpidrCore (dfracToIris dq) tp) := by rfl
@[simp] theorem ptsTo_toU (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    (ptsTo (V := V) (DivW := DivW) addr dq bs).toU = ownFragCore V DivW (fragPtsToCore addr (dfracToIris dq) bs) := by rfl
@[simp] theorem ptsToUninit_toU (addr : BitVec 64) (len : Nat) :
    (ptsToUninit (V := V) (DivW := DivW) addr len).toU = ownFragCore V DivW (fragPtsToUninitCore addr len) := by rfl
@[simp] theorem ptsToLazyFree_toU (addr : BitVec 64) (len : Nat) :
    (ptsToLazyFree (V := V) (DivW := DivW) addr len).toU = ownFragCore V DivW (fragLazyFreeCore addr len) := by rfl
@[simp] theorem codeAt_toU (addr : BitVec 64) (bs : List (BitVec 8)) :
    (codeAt (V := V) (DivW := DivW) addr bs).toU = ownFragCore V DivW (fragCodeAtCore addr bs) := by rfl
@[simp] theorem protNoneRange_toU (addr : BitVec 64) (len : Nat) :
    (protNoneRange (V := V) (DivW := DivW) addr len).toU = ownFragCore V DivW (fragProtNoneCore addr len) := by rfl
@[simp] theorem anonRange_toU (addr : BitVec 64) (len : Nat) :
    (anonRange (V := V) (DivW := DivW) addr len).toU = ownFragCore V DivW (fragAnonRangeCore addr len) := by rfl
@[simp] theorem vaSlotsAt_toU (g : VaGranularity) (k : Nat) :
    (vaSlotsAt (V := V) (DivW := DivW) g k).toU = ownFragCore V DivW (fragVaSlotsAtCore g k) := by rfl
@[simp] theorem vaSlots_toU (k : Nat) :
    (vaSlots (V := V) (DivW := DivW) k).toU = ownFragCore V DivW (fragVaSlotsCore k) := by rfl
@[simp] theorem vmaTokenAt_toU (g : VaGranularity) (addr : BitVec 64) (size : Nat) :
    (vmaTokenAt (V := V) (DivW := DivW) g addr size).toU = ownFragCore V DivW (fragVmaTokenAtCore g addr size) := by rfl
@[simp] theorem vmaToken_toU (addr : BitVec 64) (size : Nat) :
    (vmaToken (V := V) (DivW := DivW) addr size).toU = ownFragCore V DivW (fragVmaTokenCore addr size) := by rfl
@[simp] theorem sigActionsOwn_toU (acts : BitVec 32 → SigAction) :
    (sigActionsOwn (V := V) (DivW := DivW) acts).toU = ownFragCore V DivW (fragSigActionsCore acts) := by rfl
@[simp] theorem sigAltStackOwn_toU (sas : SigAltStack) :
    (sigAltStackOwn (V := V) (DivW := DivW) sas).toU = ownFragCore V DivW (fragSigAltStackCore sas) := by rfl
@[simp] theorem sigMaskOwn_toU (mask : BitVec 64) :
    (sigMaskOwn (V := V) (DivW := DivW) mask).toU = ownFragCore V DivW (fragSigMaskCore mask) := by rfl
@[simp] theorem sigPendingOwn_toU (pend : BitVec 64) :
    (sigPendingOwn (V := V) (DivW := DivW) pend).toU = ownFragCore V DivW (fragSigPendingCore pend) := by rfl
@[simp] theorem exclFuel_toU (k : Nat) :
    (exclFuel (V := V) (DivW := DivW) k).toU = ownFragCore V DivW (fragExclFuelCore k) := by rfl
@[simp] theorem brkOwn_toU (brkStart brk : BitVec 64) :
    (brkOwn (V := V) (DivW := DivW) brkStart brk).toU = ownFragCore V DivW (fragBrkCore brkStart brk) := by rfl
@[simp] theorem brkUnmapped_toU (lo hi : Nat) :
    (brkUnmapped (V := V) (DivW := DivW) lo hi).toU = ownFragCore V DivW (fragBrkUnmappedCore lo hi) := by rfl
@[simp] theorem physMem_toU (bytes : Nat) :
    (physMem (V := V) (DivW := DivW) bytes).toU = ownFragCore V DivW (fragPhysMemCore bytes) := by rfl
@[simp] theorem fdOwn_toU (fd : BitVec 64) (dq : Dfrac) (entry : FdEntry) :
    (fdOwn (V := V) (DivW := DivW) fd dq entry).toU = ownFragCore V DivW (fragFdOwnCore fd (dfracToIris dq) entry) := by rfl
@[simp] theorem fdCredit_toU (k : Nat) :
    (fdCredit (V := V) (DivW := DivW) k).toU = ownFragCore V DivW (fragFdCreditCore k) := by rfl
@[simp] theorem stdinStream_toU (bs : List (BitVec 8)) :
    (stdinStream (V := V) (DivW := DivW) bs).toU = ownFragCore V DivW (fragStdinCore bs) := by rfl
@[simp] theorem stdinInteractive_toU (pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3)
    (allBytes : Option (List (BitVec 8)) := none) :
    (stdinInteractive (V := V) (DivW := DivW) pos avail queue kIn kOut kErr closed allBytes).toU =
      ownFragCore V DivW (fragStdinInteractiveCore pos avail queue kIn kOut kErr closed allBytes) := by rfl
@[simp] theorem channelTrace_toU (evs : List StdioChannelEvent) :
    (channelTrace (V := V) (DivW := DivW) evs).toU = ownFragCore V DivW (fragChannelTraceCore evs) := by rfl
@[simp] theorem stdoutStream_toU (bs : List (BitVec 8)) :
    (stdoutStream (V := V) (DivW := DivW) bs).toU = ownFragCore V DivW (fragStdoutCore bs) := by rfl
@[simp] theorem stderrStream_toU (bs : List (BitVec 8)) :
    (stderrStream (V := V) (DivW := DivW) bs).toU = ownFragCore V DivW (fragStderrCore bs) := by rfl
@[simp] theorem fsEntries_toU (dq : Dfrac) (entries : FsPath → Option FsEntry) :
    (fsEntries (V := V) (DivW := DivW) dq entries).toU = ownFragCore V DivW (fragFsEntriesCore (dfracToIris dq) entries) := by rfl
@[simp] theorem memPool_toU (m : Memory) (dom : BitVec 64 → Bool) :
    (memPool (V := V) (DivW := DivW) m dom).toU = ownFragCore V DivW (memPoolFragCore m dom) := by rfl
@[simp] theorem stateBaseWorldAt_toU (g : VaGranularity) (s : State) :
    (stateBaseWorldAt (V := V) (DivW := DivW) g s).toU = ownFragCore V DivW (stateBaseFragAtCore V g s) := by rfl
@[simp] theorem stateBaseWorld_toU (s : State) :
    (stateBaseWorld (V := V) (DivW := DivW) s).toU = ownFragCore V DivW (stateBaseFragAtCore V .gib64 s) := by rfl
@[simp] theorem fullStateWorldAt_toU (g : VaGranularity) (s : State) :
    (fullStateWorldAt (V := V) (DivW := DivW) g s).toU = ownFragCore V DivW (fullStateFragAtCore V g s) := by rfl
@[simp] theorem fullStateWorld_toU (s : State) :
    (fullStateWorld (V := V) (DivW := DivW) s).toU = ownFragCore V DivW (fullStateFragAtCore V .gib64 s) := by rfl
@[simp] theorem fullStateWorldInteractiveAt_toU (g : VaGranularity) (s : State) :
    (fullStateWorldInteractiveAt (V := V) (DivW := DivW) g s).toU = ownFragCore V DivW (fullStateInteractiveFragAtCore V g s) := by rfl
@[simp] theorem fullStateWorldInteractive_toU (s : State) :
    (fullStateWorldInteractive (V := V) (DivW := DivW) s).toU = ownFragCore V DivW (fullStateInteractiveFragAtCore V .gib64 s) := by rfl
@[simp] theorem stateBaseWorldBrk_toU (lo hi : Nat) (s : State) :
    (stateBaseWorldBrk (V := V) (DivW := DivW) lo hi s).toU = ownFragCore V DivW (stateBaseFragBrkCore V lo hi s) := by rfl
@[simp] theorem fullStateWorldBrk_toU (lo hi : Nat) (s : State) :
    (fullStateWorldBrk (V := V) (DivW := DivW) lo hi s).toU = ownFragCore V DivW (fullStateFragBrkCore V lo hi s) := by rfl
@[simp] theorem stopAllowed_toU (onStop : State → Prop) :
    (stopAllowed (V := V) (DivW := DivW) onStop).toU = ownStopAllowedCore V DivW onStop := by rfl

instance sepPersistent_codeAt (addr : BitVec 64) (bs : List (BitVec 8)) :
    SepPersistent (codeAt (V := V) (DivW := DivW) addr bs) :=
  sepPersistent_of_coreId (coreId_fragCodeAtCore V DivW addr bs)

instance sepPersistent_ptsTo_discarded (addr : BitVec 64) (bs : List (BitVec 8)) :
    SepPersistent (ptsTo (V := V) (DivW := DivW) addr .discarded bs) :=
  sepPersistent_of_coreId (coreId_fragPtsToCore_discard V DivW addr bs)

instance sepPersistent_tpidrOwn_discarded (tp : BitVec 64) :
    SepPersistent (tpidrOwn (V := V) (DivW := DivW) .discarded tp) :=
  sepPersistent_of_coreId (coreId_fragTpidrCore_discard V DivW tp)

instance sepPersistent_fdOwn_discarded (fd : BitVec 64) (entry : FdEntry) :
    SepPersistent (fdOwn (V := V) (DivW := DivW) fd .discarded entry) :=
  sepPersistent_of_coreId (coreId_fragFdOwnCore_discard V DivW fd entry)

instance sepPersistent_fsEntries_discarded (entries : FsPath → Option FsEntry) :
    SepPersistent (fsEntries (V := V) (DivW := DivW) .discarded entries) :=
  sepPersistent_of_coreId (coreId_fragFsEntriesCore_discard V DivW entries)

instance sepPersistent_exclFuel (k : Nat) :
    SepPersistent (exclFuel (V := V) (DivW := DivW) k) :=
  sepPersistent_of_coreId (coreId_fragExclFuelCore V DivW k)

instance sepPersistent_anonRange (addr : BitVec 64) (len : Nat) :
    SepPersistent (anonRange (V := V) (DivW := DivW) addr len) :=
  sepPersistent_of_coreId (coreId_fragAnonRangeCore V DivW addr len)

instance sepPersistent_stopAllowed (onStop : State → Prop) :
    SepPersistent (stopAllowed (V := V) (DivW := DivW) onStop) :=
  sepPersistent_of_coreId (coreId_stopTraceWorldCore_fragStopAllowed V DivW onStop)

/-- Typeclass witnessing that `P : SepPropCore V DivW` does not depend on `stopAllowed`. -/
class SepNoStop (P : SepPropCore V DivW) : Prop where
  noStop : NoStopUPredCore V DivW P.toU

theorem SepNoStop.of_bientails {P Q : SepPropCore V DivW} (h1 : P ⊢ₛ Q) (h2 : Q ⊢ₛ P)
    [hq : SepNoStop Q] : SepNoStop P where
  noStop n w hv hp :=
    h2 n ⟨stripStopCore V DivW w, stripStopCore_validN V DivW hv⟩ (hq.noStop n w hv (h1 n ⟨w, hv⟩ hp))

theorem SepNoStop.of_eq {P Q : SepPropCore V DivW} (heq : P = Q) [hq : SepNoStop Q] :
    SepNoStop P := heq ▸ hq

instance sepNoStop_ownFragSep (f : MachineFragCore Regs LinuxUR) :
    SepNoStop (ownFragSep (V := V) (DivW := DivW) f) :=
  ⟨noStopUPredCore_ownFrag V DivW f⟩

instance sepNoStop_ownGhostSep (s : GhostSchemaRaw) (γ : GName) (x : GhostSlotCMRA s) :
    SepNoStop (ownGhostSep (V := V) (DivW := DivW) s γ x) :=
  ⟨noStopUPredCore_ownGhostSlot V DivW s γ x⟩

instance sepNoStop_emp : SepNoStop (emp (V := V) (DivW := DivW)) := ⟨noStopUPredCore_emp V DivW⟩
instance sepNoStop_pure (φ : Prop) : SepNoStop (⌜φ⌝ₛ : SepPropCore V DivW) := ⟨noStopUPredCore_pure V DivW φ⟩
instance sepNoStop_pers (P : SepPropCore V DivW) [hp : SepNoStop P] : SepNoStop (□ₛ P) :=
  ⟨noStopUPredCore_pers V DivW hp.noStop⟩
instance sepNoStop_sepConj (P Q : SepPropCore V DivW) [hp : SepNoStop P] [hq : SepNoStop Q] :
    SepNoStop (P ∗ₛ Q) := ⟨noStopUPredCore_sep V DivW hp.noStop hq.noStop⟩
instance sepNoStop_sepAnd (P Q : SepPropCore V DivW) [hp : SepNoStop P] [hq : SepNoStop Q] :
    SepNoStop (P ∧ₛ Q) := ⟨noStopUPredCore_and V DivW hp.noStop hq.noStop⟩
instance sepNoStop_sepOr (P Q : SepPropCore V DivW) [hp : SepNoStop P] [hq : SepNoStop Q] :
    SepNoStop (P ∨ₛ Q) := ⟨noStopUPredCore_or V DivW hp.noStop hq.noStop⟩
instance sepNoStop_sepExists {α : Sort _} (Φ : α → SepPropCore V DivW) [h : ∀ x, SepNoStop (Φ x)] :
    SepNoStop (∃ₛ x, Φ x) := ⟨noStopUPredCore_exist V DivW fun x => (h x).noStop⟩
instance sepNoStop_sepForall {α : Sort _} (Φ : α → SepPropCore V DivW) [h : ∀ x, SepNoStop (Φ x)] :
    SepNoStop (∀ₛ x, Φ x) := ⟨noStopUPredCore_forall V DivW fun x => (h x).noStop⟩

instance sepNoStop_ghostExclNat (γ : GName) (v : Nat) :
    SepNoStop (ghostExclNat (V := V) (DivW := DivW) γ v) := sepNoStop_ownGhostSep _ _ _
instance sepNoStop_ghostExclBytes (γ : GName) (bs : List (BitVec 8)) :
    SepNoStop (ghostExclBytes (V := V) (DivW := DivW) γ bs) := sepNoStop_ownGhostSep _ _ _
instance sepNoStop_ghostAgreeBytes (γ : GName) (bs : List (BitVec 8)) :
    SepNoStop (ghostAgreeBytes (V := V) (DivW := DivW) γ bs) := sepNoStop_ownGhostSep _ _ _
instance sepNoStop_ghostDfracNat (γ : GName) (dq : Dfrac) (v : Nat) :
    SepNoStop (ghostDfracNat (V := V) (DivW := DivW) γ dq v) := sepNoStop_ownGhostSep _ _ _
instance sepNoStop_ghostDfracBytes (γ : GName) (dq : Dfrac) (bs : List (BitVec 8)) :
    SepNoStop (ghostDfracBytes (V := V) (DivW := DivW) γ dq bs) := sepNoStop_ownGhostSep _ _ _
instance sepNoStop_ghostNatMapAuth (γ : GName) (m : Nat → Option (List (BitVec 8))) :
    SepNoStop (ghostNatMapAuth (V := V) (DivW := DivW) γ m) := sepNoStop_ownGhostSep _ _ _
instance sepNoStop_ghostNatMapFrag (γ : GName) (k : Nat) (dq : Dfrac) (bs : List (BitVec 8)) :
    SepNoStop (ghostNatMapFrag (V := V) (DivW := DivW) γ k dq bs) := sepNoStop_ownGhostSep _ _ _

instance sepNoStop_regsOwn (rb : Regs) : SepNoStop (regsOwn (V := V) (DivW := DivW) rb) := sepNoStop_ownFragSep _
instance sepNoStop_tpidrOwn (dq : Dfrac) (tp : BitVec 64) : SepNoStop (tpidrOwn (V := V) (DivW := DivW) dq tp) := sepNoStop_ownFragSep _
instance sepNoStop_ptsTo (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) : SepNoStop (ptsTo (V := V) (DivW := DivW) addr dq bs) := sepNoStop_ownFragSep _
instance sepNoStop_ptsToUninit (addr : BitVec 64) (len : Nat) : SepNoStop (ptsToUninit (V := V) (DivW := DivW) addr len) := sepNoStop_ownFragSep _
instance sepNoStop_ptsToLazyFree (addr : BitVec 64) (len : Nat) : SepNoStop (ptsToLazyFree (V := V) (DivW := DivW) addr len) := sepNoStop_ownFragSep _
instance sepNoStop_codeAt (addr : BitVec 64) (bs : List (BitVec 8)) : SepNoStop (codeAt (V := V) (DivW := DivW) addr bs) := sepNoStop_ownFragSep _
instance sepNoStop_protNoneRange (addr : BitVec 64) (len : Nat) : SepNoStop (protNoneRange (V := V) (DivW := DivW) addr len) := sepNoStop_ownFragSep _
instance sepNoStop_anonRange (addr : BitVec 64) (len : Nat) : SepNoStop (anonRange (V := V) (DivW := DivW) addr len) := sepNoStop_ownFragSep _
instance sepNoStop_vaSlotsAt (g : VaGranularity) (n : Nat) : SepNoStop (vaSlotsAt (V := V) (DivW := DivW) g n) := sepNoStop_ownFragSep _
instance sepNoStop_vaSlots (n : Nat) : SepNoStop (vaSlots (V := V) (DivW := DivW) n) := sepNoStop_ownFragSep _
instance sepNoStop_vmaTokenAt (g : VaGranularity) (base : BitVec 64) (len : Nat) : SepNoStop (vmaTokenAt (V := V) (DivW := DivW) g base len) := sepNoStop_ownFragSep _
instance sepNoStop_vmaToken (base : BitVec 64) (len : Nat) : SepNoStop (vmaToken (V := V) (DivW := DivW) base len) := sepNoStop_ownFragSep _
instance sepNoStop_sigActionsOwn (acts : BitVec 32 → SigAction) : SepNoStop (sigActionsOwn (V := V) (DivW := DivW) acts) := sepNoStop_ownFragSep _
instance sepNoStop_sigAltStackOwn (stk : SigAltStack) : SepNoStop (sigAltStackOwn (V := V) (DivW := DivW) stk) := sepNoStop_ownFragSep _
instance sepNoStop_sigMaskOwn (mask : BitVec 64) : SepNoStop (sigMaskOwn (V := V) (DivW := DivW) mask) := sepNoStop_ownFragSep _
instance sepNoStop_sigPendingOwn (pend : BitVec 64) : SepNoStop (sigPendingOwn (V := V) (DivW := DivW) pend) := sepNoStop_ownFragSep _
instance sepNoStop_exclFuel (k : Nat) : SepNoStop (exclFuel (V := V) (DivW := DivW) k) := sepNoStop_ownFragSep _
instance sepNoStop_brkOwn (brkStart brk : BitVec 64) : SepNoStop (brkOwn (V := V) (DivW := DivW) brkStart brk) := sepNoStop_ownFragSep _
instance sepNoStop_brkUnmapped (lo hi : Nat) : SepNoStop (brkUnmapped (V := V) (DivW := DivW) lo hi) := sepNoStop_ownFragSep _
instance sepNoStop_physMem (avail : Nat) : SepNoStop (physMem (V := V) (DivW := DivW) avail) := sepNoStop_ownFragSep _
instance sepNoStop_fdOwn (fd : BitVec 64) (dq : Dfrac) (entry : FdEntry) : SepNoStop (fdOwn (V := V) (DivW := DivW) fd dq entry) := sepNoStop_ownFragSep _
instance sepNoStop_fdCredit (n : Nat) : SepNoStop (fdCredit (V := V) (DivW := DivW) n) := sepNoStop_ownFragSep _
instance sepNoStop_stdinStream (rem : List (BitVec 8)) : SepNoStop (stdinStream (V := V) (DivW := DivW) rem) := sepNoStop_ownFragSep _
instance sepNoStop_stdinInteractive (pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3) (allBytes : Option (List (BitVec 8))) :
    SepNoStop (stdinInteractive (V := V) (DivW := DivW) pos avail queue kIn kOut kErr closed allBytes) :=
  sepNoStop_ownFragSep _
instance sepNoStop_channelTrace (evs : List StdioChannelEvent) :
    SepNoStop (channelTrace (V := V) (DivW := DivW) evs) := sepNoStop_ownFragSep _
instance sepNoStop_stdoutStream (bs : List (BitVec 8)) : SepNoStop (stdoutStream (V := V) (DivW := DivW) bs) := sepNoStop_ownFragSep _
instance sepNoStop_stderrStream (bs : List (BitVec 8)) : SepNoStop (stderrStream (V := V) (DivW := DivW) bs) := sepNoStop_ownFragSep _
instance sepNoStop_fsEntries (dq : Dfrac) (entries : FsPath → Option FsEntry) : SepNoStop (fsEntries (V := V) (DivW := DivW) dq entries) := sepNoStop_ownFragSep _
instance sepNoStop_memPool (m : Memory) (dom : BitVec 64 → Bool) : SepNoStop (memPool (V := V) (DivW := DivW) m dom) := sepNoStop_ownFragSep _
instance sepNoStop_stateBaseWorldAt (g : VaGranularity) (s : State) : SepNoStop (stateBaseWorldAt (V := V) (DivW := DivW) g s) := sepNoStop_ownFragSep _
instance sepNoStop_stateBaseWorld (s : State) : SepNoStop (stateBaseWorld (V := V) (DivW := DivW) s) := sepNoStop_ownFragSep _
instance sepNoStop_fullStateWorldAt (g : VaGranularity) (s : State) : SepNoStop (fullStateWorldAt (V := V) (DivW := DivW) g s) := sepNoStop_ownFragSep _
instance sepNoStop_fullStateWorld (s : State) : SepNoStop (fullStateWorld (V := V) (DivW := DivW) s) := sepNoStop_ownFragSep _
instance sepNoStop_fullStateWorldInteractiveAt (g : VaGranularity) (s : State) : SepNoStop (fullStateWorldInteractiveAt (V := V) (DivW := DivW) g s) := sepNoStop_ownFragSep _
instance sepNoStop_fullStateWorldInteractive (s : State) : SepNoStop (fullStateWorldInteractive (V := V) (DivW := DivW) s) := sepNoStop_ownFragSep _
instance sepNoStop_stateBaseWorldBrk (lo hi : Nat) (s : State) : SepNoStop (stateBaseWorldBrk (V := V) (DivW := DivW) lo hi s) := sepNoStop_ownFragSep _
instance sepNoStop_fullStateWorldBrk (lo hi : Nat) (s : State) : SepNoStop (fullStateWorldBrk (V := V) (DivW := DivW) lo hi s) := sepNoStop_ownFragSep _

@[simp] theorem ptsTo_nil (addr : BitVec 64) (dq : Dfrac) :
    ptsTo (V := V) (DivW := DivW) addr dq [] = emp := by
  unfold ptsTo; rw [fragPtsToCore_nil, ownFragSep_unit]

@[simp] theorem ptsToUninit_zero (addr : BitVec 64) :
    ptsToUninit (V := V) (DivW := DivW) addr 0 = emp := by
  unfold ptsToUninit; rw [fragPtsToUninitCore_zero, ownFragSep_unit]

@[simp] theorem ptsToLazyFree_zero (addr : BitVec 64) :
    ptsToLazyFree (V := V) (DivW := DivW) addr 0 = emp := by
  unfold ptsToLazyFree; rw [fragLazyFreeCore_zero, ownFragSep_unit]

@[simp] theorem protNoneRange_zero (addr : BitVec 64) :
    protNoneRange (V := V) (DivW := DivW) addr 0 = emp := by
  unfold protNoneRange; rw [fragProtNoneCore_zero, ownFragSep_unit]

@[simp] theorem anonRange_zero (addr : BitVec 64) :
    anonRange (V := V) (DivW := DivW) addr 0 = emp := by
  unfold anonRange; rw [fragAnonRangeCore_zero, ownFragSep_unit]

@[simp] theorem codeAt_nil (addr : BitVec 64) :
    codeAt (V := V) (DivW := DivW) addr [] = emp := by
  unfold codeAt; rw [fragCodeAtCore_nil, ownFragSep_unit]

@[simp] theorem vaSlotsAt_zero (g : VaGranularity) :
    vaSlotsAt (V := V) (DivW := DivW) g 0 = emp := by
  unfold vaSlotsAt; rw [fragVaSlotsAtCore_zero, ownFragSep_unit]

@[simp] theorem vaSlots_zero : vaSlots (V := V) (DivW := DivW) 0 = emp :=
  vaSlotsAt_zero .gib64

@[simp] theorem vmaTokenAt_zero (g : VaGranularity) (addr : BitVec 64) :
    vmaTokenAt (V := V) (DivW := DivW) g addr 0 = emp := by
  unfold vmaTokenAt; rw [fragVmaTokenAtCore_zero, ownFragSep_unit]

@[simp] theorem vmaToken_zero (addr : BitVec 64) :
    vmaToken (V := V) (DivW := DivW) addr 0 = emp :=
  vmaTokenAt_zero .gib64 addr

@[simp] theorem physMem_zero : physMem (V := V) (DivW := DivW) 0 = emp := by
  unfold physMem; rw [fragPhysMemCore_zero, ownFragSep_unit]

@[simp] theorem fdCredit_zero : fdCredit (V := V) (DivW := DivW) 0 = emp := by
  unfold fdCredit; rw [fragFdCreditCore_zero, ownFragSep_unit]

/-- Persistent OOM-mode token witnessing that `ExecStatus.OutOfMemory` termination is permitted.
    In OOM mode, physical memory and `.gib64` virtual address slots are unbounded and can be
    minted on demand (`oomAllowed_mint_physMem`, `oomAllowed_mint_vaSlots`). -/
def oomAllowed : SepPropCore V DivW :=
  ownFragSep fragOomAllowedCore

@[simp] theorem oomAllowed_toU :
    (oomAllowed (V := V) (DivW := DivW)).toU = ownFragCore V DivW fragOomAllowedCore := by rfl

instance sepNoStop_oomAllowed : SepNoStop (oomAllowed (V := V) (DivW := DivW)) :=
  sepNoStop_ownFragSep _

instance sepPersistent_oomAllowed : SepPersistent (oomAllowed (V := V) (DivW := DivW)) :=
  sepPersistent_of_coreId (coreValCore_eq_self_of_fields V DivW
    rfl rfl (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) rfl rfl (fun _ => rfl)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)

theorem oomAllowed_mint_physMem (n : Nat) :
    (oomAllowed (V := V) (DivW := DivW)) ⊢ₛ |==>ₛ (oomAllowed ∗ₛ physMem n) :=
  ownFragCore_oomAllowed_mint_physMem V DivW n

theorem oomAllowed_mint_vaSlots {k : Nat} (hk : 0 < k) (n : Nat) :
    (oomAllowed (V := V) (DivW := DivW) ∗ₛ vaSlots k) ⊢ₛ |==>ₛ (oomAllowed ∗ₛ vaSlots (k + n)) :=
  ownFragCore_oomAllowed_mint_vaSlots V DivW hk n

theorem vaSlotsAt_add (g : VaGranularity) (m n : Nat) :
    vaSlotsAt (V := V) (DivW := DivW) g (m + n) = (vaSlotsAt g m ∗ₛ vaSlotsAt g n) := by
  unfold vaSlotsAt; rw [fragVaSlotsAtCore_add, ownFragSep_op]

theorem vaSlotsAt_le_numSlots (g : VaGranularity) (k : Nat) (hg : g ≠ .gib64 := by decide) :
    vaSlotsAt (V := V) (DivW := DivW) g k ⊢ₛ ⌜k ≤ g.numSlots⌝ₛ :=
  ownFragCore_pure_of_rel_oom V DivW fun _ allowOom hrel => by
    cases allowOom
    · exact vaSlotsRelCore_le_numSlots V.vaCfg g hrel.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact vaSlotsRelOomCore_le_numSlots V.vaCfg g hg hrel.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem vaSlotsAt_with_le_numSlots (g : VaGranularity) (k : Nat) (hg : g ≠ .gib64 := by decide) :
    vaSlotsAt (V := V) (DivW := DivW) g k ⊢ₛ ⌜k ≤ g.numSlots⌝ₛ ∗ₛ vaSlotsAt g k :=
  (sepAnd_intro (vaSlotsAt_le_numSlots g k hg) (Entails.refl _)).trans
    (Entails.of_eq (pers_and_eq_sepConj (⌜k ≤ g.numSlots⌝ₛ : SepPropCore V DivW) (vaSlotsAt g k)))

theorem vaSlotsAt_disjoint {g1 g2 : VaGranularity} {k1 k2 : Nat}
    (hne : g1 ≠ g2) (h1 : 0 < k1) (h2 : 0 < k2) :
    (vaSlotsAt (V := V) (DivW := DivW) g1 k1 ∗ₛ vaSlotsAt g2 k2) ⊢ₛ ⌜False⌝ₛ := by
  unfold vaSlotsAt; rw [← ownFragSep_op]
  exact ownFragCore_pure_of_rel_oom V DivW fun _ allowOom hrel => by
    cases allowOom
    · exact vaSlotsRelCore_disjoint_granularity V.vaCfg hne h1 h2 hrel.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    · exact vaSlotsRelOomCore_disjoint_granularity V.vaCfg hne h1 h2 hrel.2.2.2.2.2.2.2.2.2.2.2.2.2.1

theorem vaSlots_add (m n : Nat) :
    vaSlots (V := V) (DivW := DivW) (m + n) = (vaSlots m ∗ₛ vaSlots n) :=
  vaSlotsAt_add .gib64 m n

theorem physMem_add (m n : Nat) :
    physMem (V := V) (DivW := DivW) (m + n) = (physMem m ∗ₛ physMem n) := by
  unfold physMem; rw [fragPhysMemCore_add, ownFragSep_op]

theorem fdCredit_add (m n : Nat) :
    fdCredit (V := V) (DivW := DivW) (m + n) = (fdCredit m ∗ₛ fdCredit n) := by
  unfold fdCredit; rw [fragFdCreditCore_add, ownFragSep_op]

theorem ptsTo_append {addr : BitVec 64} {dq : Dfrac} {bs1 bs2 : List (BitVec 8)}
    (h : bs1.length + bs2.length ≤ 2 ^ 64) :
    ptsTo (V := V) (DivW := DivW) addr dq (bs1 ++ bs2) =
      (ptsTo addr dq bs1 ∗ₛ ptsTo (addr + BitVec.ofNat 64 bs1.length) dq bs2) := by
  unfold ptsTo; rw [fragPtsToCore_append h, ownFragSep_op]

theorem ptsToUninit_add {addr : BitVec 64} {m n : Nat} (h : m + n ≤ 2 ^ 64) :
    ptsToUninit (V := V) (DivW := DivW) addr (m + n) =
      (ptsToUninit addr m ∗ₛ ptsToUninit (addr + BitVec.ofNat 64 m) n) := by
  unfold ptsToUninit; rw [fragPtsToUninitCore_add h, ownFragSep_op]

theorem ptsToLazyFree_add {addr : BitVec 64} {m n : Nat} (h : m + n ≤ 2 ^ 64) :
    ptsToLazyFree (V := V) (DivW := DivW) addr (m + n) =
      (ptsToLazyFree addr m ∗ₛ ptsToLazyFree (addr + BitVec.ofNat 64 m) n) := by
  unfold ptsToLazyFree; rw [fragLazyFreeCore_add h, ownFragSep_op]

theorem protNoneRange_add {addr : BitVec 64} {m n : Nat} (h : m + n ≤ 2 ^ 64) :
    protNoneRange (V := V) (DivW := DivW) addr (m + n) =
      (protNoneRange addr m ∗ₛ protNoneRange (addr + BitVec.ofNat 64 m) n) := by
  unfold protNoneRange; rw [fragProtNoneCore_add h, ownFragSep_op]

theorem anonRange_add {addr : BitVec 64} {m n : Nat} (h : m + n ≤ 2 ^ 64) :
    anonRange (V := V) (DivW := DivW) addr (m + n) =
      (anonRange addr m ∗ₛ anonRange (addr + BitVec.ofNat 64 m) n) := by
  unfold anonRange; rw [fragAnonRangeCore_add h, ownFragSep_op]

theorem codeAt_append {addr : BitVec 64} {bs1 bs2 : List (BitVec 8)}
    (h : bs1.length + bs2.length ≤ 2 ^ 64) :
    codeAt (V := V) (DivW := DivW) addr (bs1 ++ bs2) =
      (codeAt addr bs1 ∗ₛ codeAt (addr + BitVec.ofNat 64 bs1.length) bs2) := by
  unfold codeAt; rw [fragCodeAtCore_append h, ownFragSep_op]

theorem ptsTo_split_own (addr : BitVec 64) (q1 q2 : Qp) (bs : List (BitVec 8)) :
    ptsTo (V := V) (DivW := DivW) addr (.own (q1 + q2)) bs =
      (ptsTo addr (.own q1) bs ∗ₛ ptsTo addr (.own q2) bs) := by
  unfold ptsTo; rw [dfracToIris_own_add, fragPtsToCore_op_dfrac, ownFragSep_op]

theorem ptsTo_halve (addr : BitVec 64) (q : Qp) (bs : List (BitVec 8)) :
    ptsTo (V := V) (DivW := DivW) addr (.own q) bs =
      (ptsTo addr (.own q.div2) bs ∗ₛ ptsTo addr (.own q.div2) bs) := by
  conv => lhs; rw [Qp.eq_div2_add_div2 q]
  exact ptsTo_split_own addr q.div2 q.div2 bs

theorem tpidrOwn_split_own (q1 q2 : Qp) (tp : BitVec 64) :
    tpidrOwn (V := V) (DivW := DivW) (.own (q1 + q2)) tp =
      (tpidrOwn (.own q1) tp ∗ₛ tpidrOwn (.own q2) tp) := by
  unfold tpidrOwn; rw [dfracToIris_own_add, fragTpidrCore_op_dfrac, ownFragSep_op]

theorem fdOwn_split_own (fd : BitVec 64) (q1 q2 : Qp) (entry : FdEntry) :
    fdOwn (V := V) (DivW := DivW) fd (.own (q1 + q2)) entry =
      (fdOwn fd (.own q1) entry ∗ₛ fdOwn fd (.own q2) entry) := by
  unfold fdOwn; rw [dfracToIris_own_add, fragFdOwnCore_op_dfrac, ownFragSep_op]

theorem fsEntries_split_own (q1 q2 : Qp) (entries : FsPath → Option FsEntry) :
    fsEntries (V := V) (DivW := DivW) (.own (q1 + q2)) entries =
      (fsEntries (.own q1) entries ∗ₛ fsEntries (.own q2) entries) := by
  unfold fsEntries; rw [dfracToIris_own_add, fragFsEntriesCore_op_dfrac, ownFragSep_op]

theorem ptsTo_length_le (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    ptsTo (V := V) (DivW := DivW) addr dq bs ⊢ₛ ⌜bs.length ≤ 2 ^ 64⌝ₛ :=
  ownFragCore_pure_of_rel V DivW fun _ hrel => (machineRelPropCore_fragPtsTo_read8 V hrel).1

theorem ptsToUninit_length_le (addr : BitVec 64) (len : Nat) :
    ptsToUninit (V := V) (DivW := DivW) addr len ⊢ₛ ⌜len ≤ 2 ^ 64⌝ₛ :=
  ownFragCore_pure_of_rel V DivW fun s hrel => by
    have hrel' : MachineRelPropCore V s (fragPtsToUninitCore addr len • Iris.UORA.unit) := by
      rwa [Iris.ORA.comm, Iris.UORA.unit_left_id]
    exact (canWrite_of_fragPtsToUninitCore V hrel').1

theorem ptsToLazyFree_length_le (addr : BitVec 64) (len : Nat) :
    ptsToLazyFree (V := V) (DivW := DivW) addr len ⊢ₛ ⌜len ≤ 2 ^ 64⌝ₛ :=
  ownFragCore_pure_of_rel V DivW fun _ hrel =>
    Classical.byContradiction fun hgt => by
      have hc0 : (fragLazyFreeCore (Regs := Regs) addr len).dataMem 0#64 = some .invalid := by
        simp [fragLazyFreeCore, hgt]
      exact hrel.2.2.1 0#64 .invalid hc0

theorem ptsTo_va_bound {addr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hne : bs ≠ []) :
    ptsTo (V := V) (DivW := DivW) addr dq bs ⊢ₛ ⌜addr.toNat + bs.length ≤ V.vaCfg.vaLimit⌝ₛ :=
  ownFragCore_pure_of_rel_va V DivW fun s hva hrel => by
    have hrel' : MachineRelPropCore V s (fragPtsToCore addr (dfracToIris dq) bs • Iris.UORA.unit) := by
      rwa [Iris.ORA.comm, Iris.UORA.unit_left_id]
    obtain ⟨hlen, hcr, _, _⟩ := canRead_and_readBytes_of_fragPtsToCore V hrel'
    exact va_bound_of_canReadCore V.vaCfg.vaLimit_le hva (by cases bs <;> simp_all) hlen hcr

theorem ptsToUninit_va_bound {addr : BitVec 64} {len : Nat} (hpos : 0 < len) :
    ptsToUninit (V := V) (DivW := DivW) addr len ⊢ₛ ⌜addr.toNat + len ≤ V.vaCfg.vaLimit⌝ₛ :=
  ownFragCore_pure_of_rel_va V DivW fun s hva hrel => by
    have hrel' : MachineRelPropCore V s (fragPtsToUninitCore addr len • Iris.UORA.unit) := by
      rwa [Iris.ORA.comm, Iris.UORA.unit_left_id]
    obtain ⟨hlen, hcw⟩ := canWrite_of_fragPtsToUninitCore V hrel'
    exact va_bound_of_canWriteCore V.vaCfg.vaLimit_le hva hpos hlen hcw

theorem ptsTo_persist (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    ptsTo (V := V) (DivW := DivW) addr dq bs ⊢ₛ |==>ₛ ptsTo addr .discarded bs :=
  ownFragCore_fragPtsTo_persist V DivW addr (dfracToIris dq) bs

theorem ptsTo_uninit_of_full (addr : BitVec 64) (bs : List (BitVec 8)) :
    ptsTo (V := V) (DivW := DivW) addr .full bs ⊢ₛ |==>ₛ ptsToUninit addr bs.length := by
  unfold ptsTo ptsToUninit; rw [dfracToIris_full]
  exact ownFragCore_fragPtsTo_uninit_of_full V DivW addr bs

theorem ptsToUninit_lazyFree (addr : BitVec 64) (len : Nat) :
    ptsToUninit (V := V) (DivW := DivW) addr len ⊢ₛ |==>ₛ ptsToLazyFree addr len :=
  ownFragCore_fragPtsToUninit_lazyFree V DivW addr len

theorem ptsTo_lazyFree_of_full (addr : BitVec 64) (bs : List (BitVec 8)) :
    ptsTo (V := V) (DivW := DivW) addr .full bs ⊢ₛ |==>ₛ ptsToLazyFree addr bs.length := by
  unfold ptsTo ptsToLazyFree; rw [dfracToIris_full]
  exact ownFragCore_fragPtsTo_lazyFree_of_full V DivW addr bs

theorem codeAt_to_ptsTo_discarded (addr : BitVec 64) (bs : List (BitVec 8)) :
    codeAt (V := V) (DivW := DivW) addr bs ⊢ₛ |==>ₛ ptsTo addr .discarded bs :=
  ownFragCore_fragCodeAt_to_fragPtsTo_discard V DivW addr bs

theorem tpidrOwn_persist (dq : Dfrac) (tp : BitVec 64) :
    tpidrOwn (V := V) (DivW := DivW) dq tp ⊢ₛ |==>ₛ tpidrOwn .discarded tp :=
  ownFragCore_fragTpidr_persist V DivW (dfracToIris dq) tp

theorem fdOwn_persist (fd : BitVec 64) (dq : Dfrac) (entry : FdEntry) :
    fdOwn (V := V) (DivW := DivW) fd dq entry ⊢ₛ |==>ₛ fdOwn fd .discarded entry :=
  ownFragCore_fragFdOwn_persist V DivW fd (dfracToIris dq) entry

theorem fsEntries_persist (dq : Dfrac) (entries : FsPath → Option FsEntry) :
    fsEntries (V := V) (DivW := DivW) dq entries ⊢ₛ |==>ₛ fsEntries .discarded entries :=
  ownFragCore_fragFsEntries_persist V DivW (dfracToIris dq) entries

theorem stdinInteractive_start_track (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3) :
    stdinInteractive (V := V) (DivW := DivW) 0 avail queue kIn kOut kErr closed none ⊢ₛ
      |==>ₛ stdinInteractive 0 avail queue kIn kOut kErr closed (some (avail ++ queue.flatten)) :=
  stdinInteractive_start_track_core V DivW avail queue kIn kOut kErr closed

theorem stdinInteractive_forget_track {pos : Nat} {avail allBytes : List (BitVec 8)}
    {queue : List (List (BitVec 8))} {kIn kOut kErr : StdioKind} {closed : BitVec 3}
    (hbound : (closed &&& 1#3) = 1#3 ∨ pos = allBytes.length) :
    stdinInteractive (V := V) (DivW := DivW) pos avail queue kIn kOut kErr closed (some allBytes) ⊢ₛ
      |==>ₛ stdinInteractive pos avail queue kIn kOut kErr closed none :=
  stdinInteractive_forget_track_core V DivW pos avail queue kIn kOut kErr closed allBytes hbound

theorem brkUnmapped_shrink {lo hi lo' hi' : Nat}
    (hlo : lo ≤ lo') (hmid : lo' ≤ hi') (hhi : hi' ≤ hi) :
    brkUnmapped (V := V) (DivW := DivW) lo hi ⊢ₛ |==>ₛ brkUnmapped lo' hi' :=
  ownFragCore_fragBrkUnmapped_shrink V DivW hlo hmid hhi

theorem brkUnmapped_bounds (lo hi : Nat) :
    brkUnmapped (V := V) (DivW := DivW) lo hi ⊢ₛ ⌜lo ≤ hi ∧ hi ≤ V.vaCfg.vaLimit⌝ₛ :=
  ownFragCore_pure_of_rel_oom V DivW fun _ allowOom hrel => by
    rcases hrel with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hr_vas, _, _, _, _, _, _⟩
    cases allowOom
    · exact ⟨hr_vas.2.1, hr_vas.2.2.1⟩
    · exact ⟨hr_vas.2.1, hr_vas.2.2.1⟩

theorem ptsTo_agree {addr : BitVec 64} {dq1 dq2 : Dfrac} {bs1 bs2 : List (BitVec 8)}
    (hlen : bs1.length = bs2.length) :
    (ptsTo (V := V) (DivW := DivW) addr dq1 bs1 ∗ₛ ptsTo addr dq2 bs2) ⊢ₛ ⌜bs1 = bs2⌝ₛ :=
  ownFragCore_fragPtsTo_agree V DivW hlen

theorem ptsTo_disjoint_full {addr : BitVec 64} {dq : Dfrac} {bs1 bs2 : List (BitVec 8)}
    (h1 : 0 < bs1.length) (h2 : 0 < bs2.length) :
    (ptsTo (V := V) (DivW := DivW) addr .full bs1 ∗ₛ ptsTo addr dq bs2) ⊢ₛ ⌜False⌝ₛ := by
  unfold ptsTo; rw [dfracToIris_full]
  exact ownFragCore_fragPtsTo_disjoint_full V DivW h1 h2

theorem ptsToUninit_disjoint_ptsTo {a1 a2 : BitVec 64} {n1 : Nat} {dq : Dfrac}
    {bs : List (BitVec 8)} :
    (ptsToUninit (V := V) (DivW := DivW) a1 n1 ∗ₛ ptsTo a2 dq bs) ⊢ₛ
      ⌜n1 = 0 ∨ bs.length = 0 ∨ a1.toNat + n1 ≤ a2.toNat ∨ a2.toNat + bs.length ≤ a1.toNat⌝ₛ :=
  ownFragCore_fragPtsToUninit_disjoint_ptsTo V DivW

private theorem bv64_toNat_sub_of_le {a b : BitVec 64} (h : b.toNat ≤ a.toNat) :
    (a - b).toNat = a.toNat - b.toNat := by
  rw [BitVec.toNat_sub]
  have ha : a.toNat < 2 ^ 64 := a.isLt
  have hb : b.toNat < 2 ^ 64 := b.isLt
  omega

private def fragDataExclCore {Regs : Type} (isProtNone : Bool) (a : BitVec 64) (n : Nat) :
    MachineFragCore Regs LinuxUR :=
  if isProtNone then fragProtNoneCore a n else fragPtsToUninitCore a n

private def dataExclTagOfBool (isProtNone : Bool) : DataExclTag :=
  if isProtNone then .protNone else .uninit

private theorem ownFragCore_fragDataExcl_disjoint {tag1 tag2 : Bool}
    {a1 a2 : BitVec 64} {n1 n2 : Nat} :
    (ownFragSep (V := V) (DivW := DivW) (fragDataExclCore tag1 a1 n1) ∗ₛ
     ownFragSep (fragDataExclCore tag2 a2 n2)) ⊢ₛ
      ⌜n1 = 0 ∨ n2 = 0 ∨ a1.toNat + n1 ≤ a2.toNat ∨ a2.toNat + n2 ≤ a1.toNat⌝ₛ := by
  rw [← ownFragSep_op]
  refine ownFragCore_pure_of_rel_oom V DivW fun s allowOom hrel => ?_
  by_cases hn1 : n1 = 0
  · exact Or.inl hn1
  · by_cases hn2 : n2 = 0
    · exact Or.inr (Or.inl hn2)
    · by_cases h12 : a1.toNat + n1 ≤ a2.toNat
      · exact Or.inr (Or.inr (Or.inl h12))
      · by_cases h21 : a2.toNat + n2 ≤ a1.toNat
        · exact Or.inr (Or.inr (Or.inr h21))
        · exfalso
          have hr1 : MachineRelPropOomCore V allowOom s (fragDataExclCore tag1 a1 n1) :=
            machineRelPropOomCore_mono V hrel ⟨_, rfl⟩
          have hr2 : MachineRelPropOomCore V allowOom s (fragDataExclCore tag2 a2 n2) :=
            machineRelPropOomCore_mono V hrel ⟨_, Iris.ORA.comm⟩
          by_cases hlen1 : n1 ≤ 2 ^ 64
          · by_cases hlen2 : n2 ≤ 2 ^ 64
            · let a : BitVec 64 := if a1.toNat ≤ a2.toNat then a2 else a1
              have hidx1 : (a - a1).toNat < n1 := by
                dsimp only [a]
                by_cases hle : a1.toNat ≤ a2.toNat
                · simp only [hle, ↓reduceIte]; rw [bv64_toNat_sub_of_le hle]; omega
                · simp only [hle, ↓reduceIte, BitVec.sub_self]; change 0 < n1; omega
              have hidx2 : (a - a2).toNat < n2 := by
                dsimp only [a]
                by_cases hle : a1.toNat ≤ a2.toNat
                · simp only [hle, ↓reduceIte, BitVec.sub_self]; change 0 < n2; omega
                · simp only [hle, ↓reduceIte]; rw [bv64_toNat_sub_of_le (by omega)]; omega
              have hf1 : (fragDataExclCore (Regs := Regs) tag1 a1 n1).dataMem a =
                  some (.inl (.excl ⟨dataExclTagOfBool tag1⟩)) := by
                cases tag1 <;>
                  simp only [fragDataExclCore, dataExclTagOfBool, fragProtNoneCore,
                    fragPtsToUninitCore, Bool.false_eq_true, hlen1, hidx1, ↓reduceIte]
              have hf2 : (fragDataExclCore (Regs := Regs) tag2 a2 n2).dataMem a =
                  some (.inl (.excl ⟨dataExclTagOfBool tag2⟩)) := by
                cases tag2 <;>
                  simp only [fragDataExclCore, dataExclTagOfBool, fragProtNoneCore,
                    fragPtsToUninitCore, Bool.false_eq_true, hlen2, hidx2, ↓reduceIte]
              have hv : ✓ ((fragDataExclCore (Regs := Regs) tag1 a1 n1 •
                  fragDataExclCore tag2 a2 n2).dataMem a) :=
                (machineRelPropOomCore_valid V hrel).2.2.1 a
              change ✓ ((fragDataExclCore (Regs := Regs) tag1 a1 n1).dataMem a •
                (fragDataExclCore tag2 a2 n2).dataMem a) at hv
              rw [hf1, hf2] at hv
              exact hv
            · have hd0 : (fragDataExclCore (Regs := Regs) tag2 a2 n2).dataMem 0#64 = some .invalid := by
                cases tag2 <;> simp [fragDataExclCore, fragProtNoneCore, fragPtsToUninitCore, hlen2]
              exact hr2.2.2.1 0#64 .invalid hd0
          · have hd0 : (fragDataExclCore (Regs := Regs) tag1 a1 n1).dataMem 0#64 = some .invalid := by
              cases tag1 <;> simp [fragDataExclCore, fragProtNoneCore, fragPtsToUninitCore, hlen1]
            exact hr1.2.2.1 0#64 .invalid hd0

theorem protNoneRange_disjoint {a1 a2 : BitVec 64} {n1 n2 : Nat} :
    (protNoneRange (V := V) (DivW := DivW) a1 n1 ∗ₛ protNoneRange a2 n2) ⊢ₛ
      ⌜n1 = 0 ∨ n2 = 0 ∨ a1.toNat + n1 ≤ a2.toNat ∨ a2.toNat + n2 ≤ a1.toNat⌝ₛ :=
  ownFragCore_fragDataExcl_disjoint (tag1 := true) (tag2 := true)

theorem ptsToUninit_disjoint_protNone {a1 a2 : BitVec 64} {n1 n2 : Nat} :
    (ptsToUninit (V := V) (DivW := DivW) a1 n1 ∗ₛ protNoneRange a2 n2) ⊢ₛ
      ⌜n1 = 0 ∨ n2 = 0 ∨ a1.toNat + n1 ≤ a2.toNat ∨ a2.toNat + n2 ≤ a1.toNat⌝ₛ :=
  ownFragCore_fragDataExcl_disjoint (tag1 := false) (tag2 := true)

theorem ptsToUninit_disjoint_uninit {a1 a2 : BitVec 64} {n1 n2 : Nat} :
    (ptsToUninit (V := V) (DivW := DivW) a1 n1 ∗ₛ ptsToUninit a2 n2) ⊢ₛ
      ⌜n1 = 0 ∨ n2 = 0 ∨ a1.toNat + n1 ≤ a2.toNat ∨ a2.toNat + n2 ≤ a1.toNat⌝ₛ :=
  ownFragCore_fragDataExcl_disjoint (tag1 := false) (tag2 := false)

theorem ptsTo_disjoint_protNone {a1 a2 : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)} {n2 : Nat} :
    (ptsTo (V := V) (DivW := DivW) a1 dq bs ∗ₛ protNoneRange a2 n2) ⊢ₛ
      ⌜bs.length = 0 ∨ n2 = 0 ∨ a1.toNat + bs.length ≤ a2.toNat ∨ a2.toNat + n2 ≤ a1.toNat⌝ₛ := by
  unfold ptsTo protNoneRange
  rw [← ownFragSep_op]
  refine ownFragCore_pure_of_rel V DivW fun s hrel => ?_
  by_cases hbs : bs.length = 0
  · exact Or.inl hbs
  · by_cases hn2 : n2 = 0
    · exact Or.inr (Or.inl hn2)
    · by_cases h12 : a1.toNat + bs.length ≤ a2.toNat
      · exact Or.inr (Or.inr (Or.inl h12))
      · by_cases h21 : a2.toNat + n2 ≤ a1.toNat
        · exact Or.inr (Or.inr (Or.inr h21))
        · exfalso
          have hr1 : MachineRelPropCore V s (fragPtsToCore a1 (dfracToIris dq) bs) :=
            machineRelPropCore_mono V hrel ⟨_, rfl⟩
          have hr2 : MachineRelPropCore V s (fragProtNoneCore a2 n2) :=
            machineRelPropCore_mono V hrel ⟨_, Iris.ORA.comm⟩
          obtain ⟨hlen1, _⟩ := machineRelPropCore_fragPtsTo_read8 V hr1
          by_cases hlen2 : n2 ≤ 2 ^ 64
          · let a : BitVec 64 := if a1.toNat ≤ a2.toNat then a2 else a1
            have hidx1 : (a - a1).toNat < bs.length := by
              dsimp only [a]
              by_cases hle : a1.toNat ≤ a2.toNat
              · simp only [hle, ↓reduceIte]; rw [bv64_toNat_sub_of_le hle]; omega
              · simp only [hle, ↓reduceIte, BitVec.sub_self]; change 0 < bs.length; omega
            have hidx2 : (a - a2).toNat < n2 := by
              dsimp only [a]
              by_cases hle : a1.toNat ≤ a2.toNat
              · simp only [hle, ↓reduceIte, BitVec.sub_self]; change 0 < n2; omega
              · simp only [hle, ↓reduceIte]; rw [bv64_toNat_sub_of_le (by omega)]; omega
            have hf1 : (fragPtsToCore (Regs := Regs) a1 (dfracToIris dq) bs).dataMem a =
                some (.inr (dfracToIris dq, Iris.toAgree (DiscreteVal.mk (bs[(a - a1).toNat]'hidx1)))) := by
              simp only [fragPtsToCore, hlen1, hidx1, ↓reduceIte, ↓reduceDIte]
            have hf2 : (fragProtNoneCore (Regs := Regs) a2 n2).dataMem a =
                some (.inl (.excl (DiscreteVal.mk .protNone))) := by
              simp only [fragProtNoneCore, hlen2, hidx2, ↓reduceIte]
            have hv : ✓ ((fragPtsToCore (Regs := Regs) a1 (dfracToIris dq) bs •
                fragProtNoneCore a2 n2).dataMem a) :=
              (machineRelPropCore_valid V hrel).2.2.1 a
            change ✓ ((fragPtsToCore (Regs := Regs) a1 (dfracToIris dq) bs).dataMem a •
              (fragProtNoneCore a2 n2).dataMem a) at hv
            rw [hf1, hf2] at hv
            exact hv
          · have hd0 : (fragProtNoneCore (Regs := Regs) a2 n2).dataMem 0#64 = some .invalid := by
              simp [fragProtNoneCore, hlen2]
            exact hr2.2.2.1 0#64 .invalid hd0

theorem codeAt_disjoint_ptsTo_own {addr : BitVec 64} {q : Qp} {bs1 bs2 : List (BitVec 8)}
    (h1 : 0 < bs1.length) (h2 : 0 < bs2.length) :
    (codeAt (V := V) (DivW := DivW) addr bs1 ∗ₛ ptsTo addr (.own q) bs2) ⊢ₛ ⌜False⌝ₛ :=
  ownFragCore_fragCodeAt_disjoint_ptsTo_own V DivW (q := qpToIris q) h1 h2

theorem anonRange_drop (addr : BitVec 64) (len : Nat) :
    anonRange (V := V) (DivW := DivW) addr len ⊢ₛ |==>ₛ emp := by
  unfold anonRange; rw [← ownFragSep_unit]
  exact ownFragCore_fragAnonRange_drop V DivW addr len

theorem codeAt_disjoint_uninit {addr : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (h1 : 0 < bs.length) (h2 : 0 < n) :
    (codeAt (V := V) (DivW := DivW) addr bs ∗ₛ ptsToUninit addr n) ⊢ₛ ⌜False⌝ₛ :=
  ownFragCore_fragCodeAt_disjoint_uninit V DivW h1 h2

theorem codeAt_disjoint_protNone {addr : BitVec 64} {bs : List (BitVec 8)} {n : Nat}
    (h1 : 0 < bs.length) (h2 : 0 < n) :
    (codeAt (V := V) (DivW := DivW) addr bs ∗ₛ protNoneRange addr n) ⊢ₛ ⌜False⌝ₛ :=
  ownFragCore_fragCodeAt_disjoint_protNone V DivW h1 h2

theorem tpidrOwn_agree {dq1 dq2 : Dfrac} {tp1 tp2 : BitVec 64} :
    (tpidrOwn (V := V) (DivW := DivW) dq1 tp1 ∗ₛ tpidrOwn dq2 tp2) ⊢ₛ ⌜tp1 = tp2⌝ₛ :=
  ownFragCore_fragTpidr_agree V DivW

theorem fdOwn_agree {fd : BitVec 64} {dq1 dq2 : Dfrac} {e1 e2 : FdEntry} :
    (fdOwn (V := V) (DivW := DivW) fd dq1 e1 ∗ₛ fdOwn fd dq2 e2) ⊢ₛ ⌜e1 = e2⌝ₛ :=
  ownFragCore_fragFdOwn_agree V DivW

theorem fsEntries_agree {dq1 dq2 : Dfrac} {e1 e2 : FsPath → Option FsEntry} :
    (fsEntries (V := V) (DivW := DivW) dq1 e1 ∗ₛ fsEntries dq2 e2) ⊢ₛ ⌜e1 = e2⌝ₛ :=
  ownFragCore_fragFsEntries_agree V DivW

theorem sigActionsOwn_disjoint {a1 a2 : BitVec 32 → SigAction} :
    (sigActionsOwn (V := V) (DivW := DivW) a1 ∗ₛ sigActionsOwn a2) ⊢ₛ ⌜False⌝ₛ :=
  ownFragCore_fragSigActions_disjoint V DivW

theorem sigAltStackOwn_disjoint {s1 s2 : SigAltStack} :
    (sigAltStackOwn (V := V) (DivW := DivW) s1 ∗ₛ sigAltStackOwn s2) ⊢ₛ ⌜False⌝ₛ :=
  ownFragCore_fragSigAltStack_disjoint V DivW

theorem sigMaskOwn_disjoint {m1 m2 : BitVec 64} :
    (sigMaskOwn (V := V) (DivW := DivW) m1 ∗ₛ sigMaskOwn m2) ⊢ₛ ⌜False⌝ₛ :=
  ownFragCore_fragSigMask_disjoint V DivW

theorem sigPendingOwn_disjoint {p1 p2 : BitVec 64} :
    (sigPendingOwn (V := V) (DivW := DivW) p1 ∗ₛ sigPendingOwn p2) ⊢ₛ ⌜False⌝ₛ :=
  ownFragCore_fragSigPending_disjoint V DivW

theorem memPool_false (m : Memory) :
    memPool (V := V) (DivW := DivW) m (fun _ => false) = emp := by
  unfold memPool; rw [memPoolFragCore_false]; exact ownFragSep_unit

theorem memPool_disjoint (m : Memory) {dom1 dom2 : BitVec 64 → Bool}
    (hdisj : ∀ a, !(dom1 a && dom2 a) = true) :
    memPool (V := V) (DivW := DivW) m (fun a => dom1 a || dom2 a) =
      (memPool m dom1 ∗ₛ memPool m dom2) := by
  unfold memPool; rw [memPoolFragCore_disjoint m hdisj, ownFragSep_op]

theorem memPool_carve (m : Memory) {dom sub : BitVec 64 → Bool}
    (hsub : ∀ a, sub a = true → dom a = true) :
    memPool (V := V) (DivW := DivW) m dom =
      (memPool m sub ∗ₛ memPool m (fun a => dom a && !sub a)) := by
  unfold memPool; rw [memPoolFragCore_carve m hsub, ownFragSep_op]

theorem memPool_sub (m : Memory) {dom sub : BitVec 64 → Bool}
    (hsub : ∀ a, sub a = true → dom a = true) :
    memPool (V := V) (DivW := DivW) m dom ⊢ₛ memPool m sub := by
  rw [memPool_carve m hsub]
  exact sepConj_elim_left _ _

theorem memPool_range_rx (m : Memory) (addr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length ≤ 2 ^ 64)
    (hrx : ∀ i (hi : i < bs.length),
      m.perm (addr + BitVec.ofNat 64 i) = some Perm.rx ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :
    memPool (V := V) (DivW := DivW) m (fun a => decide ((a - addr).toNat < bs.length)) =
      (codeAt addr bs ∗ₛ ptsTo addr .discarded bs) := by
  unfold memPool codeAt ptsTo
  change ownFragSep (memPoolFragCore m (rangeDomCore addr bs.length)) = _
  rw [memPoolFragCore_range_rx m addr bs hlen hrx, ownFragSep_op]; rfl

theorem memPool_range_ro (m : Memory) (addr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length ≤ 2 ^ 64)
    (hro : ∀ i (hi : i < bs.length),
      m.perm (addr + BitVec.ofNat 64 i) = some Perm.ro ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :
    memPool (V := V) (DivW := DivW) m (fun a => decide ((a - addr).toNat < bs.length)) =
      ptsTo addr .discarded bs := by
  unfold memPool ptsTo
  change ownFragSep (memPoolFragCore m (rangeDomCore addr bs.length)) = _
  rw [memPoolFragCore_range_ro m addr bs hlen hro]; rfl

theorem memPool_range_rw (m : Memory) (addr : BitVec 64) (bs : List (BitVec 8))
    (hlen : bs.length ≤ 2 ^ 64)
    (hrw : ∀ i (hi : i < bs.length),
      m.perm (addr + BitVec.ofNat 64 i) = some Perm.rw ∧
      m.isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      m.read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi) :
    memPool (V := V) (DivW := DivW) m (fun a => decide ((a - addr).toNat < bs.length)) =
      ptsTo addr .full bs := by
  unfold memPool ptsTo
  change ownFragSep (memPoolFragCore m (rangeDomCore addr bs.length)) = _
  rw [dfracToIris_full, memPoolFragCore_range_rw m addr bs hlen hrw]

theorem stateBaseWorldAt_eq (g : VaGranularity) (s : State) :
    stateBaseWorldAt (V := V) (DivW := DivW) g s =
      (regsOwn (V.stateRegs s) ∗ₛ
       tpidrOwn .full (V.stateTpidr s) ∗ₛ
       brkOwn (V.stateOs s).brkStart (V.stateOs s).brk ∗ₛ
       physMem (V.stateOs s).physMemAvail ∗ₛ
       fdCredit (countFreeDynamicFds (V.stateOs s).fs) ∗ₛ
       vaSlotsAt g (countFreeVaSlotsAt V.vaCfg g (V.stateMem s)) ∗ₛ
       sigActionsOwn (V.stateOs s).sigActions ∗ₛ
       sigAltStackOwn (V.stateOs s).sigAltStack ∗ₛ
       sigMaskOwn (V.stateOs s).sigMask ∗ₛ
       sigPendingOwn (V.stateOs s).sigPending ∗ₛ
       stdoutStream (ProcessOutcome.traceStreamBytes .stdout (V.stateOs s).trace) ∗ₛ
       stderrStream (ProcessOutcome.traceStreamBytes .stderr (V.stateOs s).trace) ∗ₛ
       fsEntries .full (V.stateOs s).fs.entries ∗ₛ
       memPool (V.stateMem s) (fun _ => true)) := by
  unfold stateBaseWorldAt stateBaseFragAtCore regsOwn tpidrOwn brkOwn physMem fdCredit vaSlotsAt
    sigActionsOwn sigAltStackOwn sigMaskOwn sigPendingOwn stdoutStream stderrStream
    fsEntries memPool countFreeDynamicFds countFreeVaSlotsAt
  simp only [dfracToIris_full, ownFragSep_op]; rfl

theorem stateBaseWorld_eq (s : State) :
    stateBaseWorld (V := V) (DivW := DivW) s =
      (regsOwn (V.stateRegs s) ∗ₛ
       tpidrOwn .full (V.stateTpidr s) ∗ₛ
       brkOwn (V.stateOs s).brkStart (V.stateOs s).brk ∗ₛ
       physMem (V.stateOs s).physMemAvail ∗ₛ
       fdCredit (countFreeDynamicFds (V.stateOs s).fs) ∗ₛ
       vaSlots (countFreeVaSlots V.vaCfg (V.stateMem s)) ∗ₛ
       sigActionsOwn (V.stateOs s).sigActions ∗ₛ
       sigAltStackOwn (V.stateOs s).sigAltStack ∗ₛ
       sigMaskOwn (V.stateOs s).sigMask ∗ₛ
       sigPendingOwn (V.stateOs s).sigPending ∗ₛ
       stdoutStream (ProcessOutcome.traceStreamBytes .stdout (V.stateOs s).trace) ∗ₛ
       stderrStream (ProcessOutcome.traceStreamBytes .stderr (V.stateOs s).trace) ∗ₛ
       fsEntries .full (V.stateOs s).fs.entries ∗ₛ
       memPool (V.stateMem s) (fun _ => true)) :=
  stateBaseWorldAt_eq .gib64 s

theorem fullStateWorldAt_eq (g : VaGranularity) (s : State) :
    fullStateWorldAt (V := V) (DivW := DivW) g s =
      (stdinStream (V.stateOs s).fs.stdin ∗ₛ
       fdOwn 1#64 .full stdioOutFdEntry ∗ₛ
       fdOwn 2#64 .full stdioOutFdEntry ∗ₛ
       stateBaseWorldAt g s) := by
  unfold fullStateWorldAt fullStateFragAtCore stdinStream fdOwn stdioOutFdEntry stateBaseWorldAt
  simp only [dfracToIris_full, ownFragSep_op]; rfl

theorem fullStateWorld_eq (s : State) :
    fullStateWorld (V := V) (DivW := DivW) s =
      (stdinStream (V.stateOs s).fs.stdin ∗ₛ
       fdOwn 1#64 .full stdioOutFdEntry ∗ₛ
       fdOwn 2#64 .full stdioOutFdEntry ∗ₛ
       stateBaseWorld s) :=
  fullStateWorldAt_eq .gib64 s

theorem fullStateWorldInteractiveAt_eq (g : VaGranularity) (s : State) :
    fullStateWorldInteractiveAt (V := V) (DivW := DivW) g s =
      (stdinInteractive 0 (V.stateOs s).fs.stdin (V.stateOs s).fs.stdinQueue
        (V.stateOs s).fs.stdinKind (V.stateOs s).fs.stdoutKind (V.stateOs s).fs.stderrKind
        (V.stateOs s).fs.stdioClosed ∗ₛ
       channelTrace (stdioChannelTrace (V.stateOs s).trace) ∗ₛ
       fdOwn 1#64 .full stdioOutFdEntry ∗ₛ
       fdOwn 2#64 .full stdioOutFdEntry ∗ₛ
       regsOwn (V.stateRegs s) ∗ₛ
       tpidrOwn .full (V.stateTpidr s) ∗ₛ
       brkOwn (V.stateOs s).brkStart (V.stateOs s).brk ∗ₛ
       physMem (V.stateOs s).physMemAvail ∗ₛ
       fdCredit (countFreeDynamicFds (V.stateOs s).fs) ∗ₛ
       vaSlotsAt g (countFreeVaSlotsAt V.vaCfg g (V.stateMem s)) ∗ₛ
       sigActionsOwn (V.stateOs s).sigActions ∗ₛ
       sigAltStackOwn (V.stateOs s).sigAltStack ∗ₛ
       sigMaskOwn (V.stateOs s).sigMask ∗ₛ
       sigPendingOwn (V.stateOs s).sigPending ∗ₛ
       fsEntries .full (V.stateOs s).fs.entries ∗ₛ
       memPool (V.stateMem s) (fun _ => true)) := by
  unfold fullStateWorldInteractiveAt fullStateInteractiveFragAtCore
    stdinInteractive channelTrace fdOwn stdioOutFdEntry
    regsOwn tpidrOwn brkOwn physMem fdCredit countFreeDynamicFds vaSlotsAt countFreeVaSlotsAt
    sigActionsOwn sigAltStackOwn sigMaskOwn sigPendingOwn fsEntries memPool
  simp only [dfracToIris_full, ownFragSep_op]; rfl

theorem fullStateWorldInteractive_eq (s : State) :
    fullStateWorldInteractive (V := V) (DivW := DivW) s =
      (stdinInteractive 0 (V.stateOs s).fs.stdin (V.stateOs s).fs.stdinQueue
        (V.stateOs s).fs.stdinKind (V.stateOs s).fs.stdoutKind (V.stateOs s).fs.stderrKind
        (V.stateOs s).fs.stdioClosed ∗ₛ
       channelTrace (stdioChannelTrace (V.stateOs s).trace) ∗ₛ
       fdOwn 1#64 .full stdioOutFdEntry ∗ₛ
       fdOwn 2#64 .full stdioOutFdEntry ∗ₛ
       regsOwn (V.stateRegs s) ∗ₛ
       tpidrOwn .full (V.stateTpidr s) ∗ₛ
       brkOwn (V.stateOs s).brkStart (V.stateOs s).brk ∗ₛ
       physMem (V.stateOs s).physMemAvail ∗ₛ
       fdCredit (countFreeDynamicFds (V.stateOs s).fs) ∗ₛ
       vaSlots (countFreeVaSlotsAt V.vaCfg .gib64 (V.stateMem s)) ∗ₛ
       sigActionsOwn (V.stateOs s).sigActions ∗ₛ
       sigAltStackOwn (V.stateOs s).sigAltStack ∗ₛ
       sigMaskOwn (V.stateOs s).sigMask ∗ₛ
       sigPendingOwn (V.stateOs s).sigPending ∗ₛ
       fsEntries .full (V.stateOs s).fs.entries ∗ₛ
       memPool (V.stateMem s) (fun _ => true)) :=
  fullStateWorldInteractiveAt_eq .gib64 s

theorem stateBaseWorldBrk_eq (lo hi : Nat) (s : State) :
    stateBaseWorldBrk (V := V) (DivW := DivW) lo hi s =
      (regsOwn (V.stateRegs s) ∗ₛ
       tpidrOwn .full (V.stateTpidr s) ∗ₛ
       brkOwn (V.stateOs s).brkStart (V.stateOs s).brk ∗ₛ
       physMem (V.stateOs s).physMemAvail ∗ₛ
       fdCredit (countFreeDynamicFds (V.stateOs s).fs) ∗ₛ
       brkUnmapped lo hi ∗ₛ
       sigActionsOwn (V.stateOs s).sigActions ∗ₛ
       sigAltStackOwn (V.stateOs s).sigAltStack ∗ₛ
       sigMaskOwn (V.stateOs s).sigMask ∗ₛ
       sigPendingOwn (V.stateOs s).sigPending ∗ₛ
       stdoutStream (ProcessOutcome.traceStreamBytes .stdout (V.stateOs s).trace) ∗ₛ
       stderrStream (ProcessOutcome.traceStreamBytes .stderr (V.stateOs s).trace) ∗ₛ
       fsEntries .full (V.stateOs s).fs.entries ∗ₛ
       memPool (V.stateMem s) (fun _ => true)) := by
  unfold stateBaseWorldBrk stateBaseFragBrkCore regsOwn tpidrOwn brkOwn physMem fdCredit brkUnmapped
    sigActionsOwn sigAltStackOwn sigMaskOwn sigPendingOwn stdoutStream stderrStream
    fsEntries memPool countFreeDynamicFds
  simp only [dfracToIris_full, ownFragSep_op]; rfl

theorem fullStateWorldBrk_eq (lo hi : Nat) (s : State) :
    fullStateWorldBrk (V := V) (DivW := DivW) lo hi s =
      (stdinStream (V.stateOs s).fs.stdin ∗ₛ
       fdOwn 1#64 .full stdioOutFdEntry ∗ₛ
       fdOwn 2#64 .full stdioOutFdEntry ∗ₛ
       stateBaseWorldBrk lo hi s) := by
  unfold fullStateWorldBrk fullStateFragBrkCore stdinStream fdOwn stdioOutFdEntry stateBaseWorldBrk
  simp only [dfracToIris_full, ownFragSep_op]; rfl

theorem memPoolFragCore_eq_frozenPoolFragCore {m : Memory} {frozenDom : BitVec 64 → Bool}
    (hfrozen : ∀ a, frozenDom a = true →
      (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧ m.isLazyFree a = false) :
    memPoolFragCore (Regs := Regs) m frozenDom = frozenPoolFragCore m frozenDom := by
  refine MachineFragCore.ext rfl rfl ?_ rfl rfl rfl
  funext a
  dsimp only [memPoolFragCore, frozenPoolFragCore]
  cases hdom : frozenDom a with
  | false => rfl
  | true =>
    obtain ⟨hperm, hnlf⟩ := hfrozen a hdom
    have hrw_f : (m.perm a == some Perm.rw) = false := by
      rcases hperm with h | h <;> rw [h] <;> decide
    have hro_t : (m.perm a == some Perm.ro || m.perm a == some Perm.rx) = true := by
      rcases hperm with h | h <;> rw [h] <;> decide
    simp [hrw_f, hro_t, hnlf]

theorem memPool_frozen_dup (m : Memory) {frozenDom : BitVec 64 → Bool}
    (hfrozen : ∀ a, frozenDom a = true →
      (m.perm a = some Perm.rx ∨ m.perm a = some Perm.ro) ∧ m.isLazyFree a = false) :
    memPool (V := V) (DivW := DivW) m frozenDom =
      (memPool m frozenDom ∗ₛ memPool m frozenDom) := by
  unfold memPool
  rw [← ownFragSep_op, memPoolFragCore_eq_frozenPoolFragCore hfrozen, frozenPoolFragCore_idemp]

end CoreLogic

/-! ## 7. Operational Execution Anchor `ExecAt`, CPS Hoare Judgment `Reaches`, & Adequacy -/

section CoreExec

variable {M : Machine} {Regs DivW : Type}

local infixr:60 " ∗ₛ " => sepConj
local infixr:55 " -∗ₛ " => sepImp
local infixr:62 " ∧ₛ " => sepAnd
local infixr:58 " ∨ₛ " => sepOr
local notation "⌜" φ "⌝ₛ" => pure φ
local notation:max "□ₛ " P:75 => pers P
local prefix:70 "|==>ₛ " => bupd
local infix:50 " ⊢ₛ " => Entails

local macro "∃ₛ " xs:Lean.explicitBinders ", " b:term : term => do
  return ⟨← Lean.expandExplicitBinders ``sepExists xs b⟩

local macro "∀ₛ " xs:Lean.explicitBinders ", " b:term : term => do
  return ⟨← Lean.expandExplicitBinders ``sepForall xs b⟩

def ExecAt (A : LinuxModelArch M Regs DivW) (onExit : ProcessOutcome → Prop) (pc : BitVec 64) :
    SepPropCore A.view DivW :=
  ⟨ExecAtRawCore A onExit pc⟩

@[simp] theorem ExecAt_toU (A : LinuxModelArch M Regs DivW) (onExit : ProcessOutcome → Prop)
    (pc : BitVec 64) :
    (ExecAt A onExit pc).toU = ExecAtRawCore A onExit pc := by rfl

def Reaches (A : LinuxModelArch M Regs DivW) (onExit : ProcessOutcome → Prop) (pc : BitVec 64)
    (P : SepPropCore A.view DivW) (post : BitVec 64 → SepPropCore A.view DivW) : Prop :=
  (P ∗ₛ (∀ₛ pc', post pc' -∗ₛ ExecAt A onExit pc')) ⊢ₛ ExecAt A onExit pc

theorem Reaches_eq_raw (A : LinuxModelArch M Regs DivW) (onExit : ProcessOutcome → Prop)
    (pc : BitVec 64) (P : SepPropCore A.view DivW) (post : BitVec 64 → SepPropCore A.view DivW) :
    Reaches A onExit pc P post =
      ((P ∗ₛ (∀ₛ pc', post pc' -∗ₛ ExecAt A onExit pc')) ⊢ₛ ExecAt A onExit pc) := by rfl

namespace ExecAt

variable {A : LinuxModelArch M Regs DivW}

theorem bupd {onExit : ProcessOutcome → Prop} {pc : BitVec 64} :
    (|==>ₛ ExecAt A onExit pc) ⊢ₛ ExecAt A onExit pc :=
  bupd_execAtRawCore A

theorem intro_exclFuel {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepPropCore A.view DivW}
    (h : ∀ k : Nat, (exclFuel k ∗ₛ P) ⊢ₛ ExecAt A onExit pc) :
    P ⊢ₛ ExecAt A onExit pc :=
  execAtRawCore_intro_exclFuel A h

theorem materialize_uninit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepPropCore A.view DivW} (addr : BitVec 64) (len : Nat)
    (h : ∀ bs : List (BitVec 8), bs.length = len → (ptsTo addr .full bs ∗ₛ P) ⊢ₛ ExecAt A onExit pc) :
    (ptsToUninit addr len ∗ₛ P) ⊢ₛ ExecAt A onExit pc :=
  execAtRawCore_materialize_uninit A addr len fun bs hbs => by
    have h' := h bs hbs
    simpa [Entails, sepConj, ptsTo, ownFragSep, dfracToIris_full] using h'

theorem bupd_left {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Q : SepPropCore A.view DivW}
    (hupd : P ⊢ₛ |==>ₛ Q) (hexec : Q ⊢ₛ ExecAt A onExit pc) :
    P ⊢ₛ ExecAt A onExit pc :=
  Entails.trans hupd (Entails.trans (bupd_mono hexec) bupd)

theorem bupd_in_pre {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Pre B A' : SepPropCore A.view DivW}
    (hpull : P ⊢ₛ Pre ∗ₛ A') (hupd : A' ⊢ₛ |==>ₛ B) (hcont : (Pre ∗ₛ B) ⊢ₛ ExecAt A onExit pc) :
    P ⊢ₛ ExecAt A onExit pc :=
  bupd_left
    (Entails.trans hpull (Entails.trans (sepConj_mono_right Pre hupd) (bupd_frame_l Pre B)))
    hcont

theorem bupd_in_pre_left {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Pre B A' : SepPropCore A.view DivW}
    (hpull : P ⊢ₛ A' ∗ₛ Pre) (hupd : A' ⊢ₛ |==>ₛ B) (hcont : (B ∗ₛ Pre) ⊢ₛ ExecAt A onExit pc) :
    P ⊢ₛ ExecAt A onExit pc :=
  bupd_left
    (Entails.trans hpull (Entails.trans (sepConj_mono_left Pre hupd) (bupd_frame_r B Pre)))
    hcont

theorem bupd_elim {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepPropCore A.view DivW} (h : P ⊢ₛ ExecAt A onExit pc) :
    (|==>ₛ P) ⊢ₛ ExecAt A onExit pc :=
  bupd_left Entails.rfl h

theorem bupd_elim_pre {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepPropCore A.view DivW} (h : (P ∗ₛ R) ⊢ₛ ExecAt A onExit pc) :
    ((|==>ₛ P) ∗ₛ R) ⊢ₛ ExecAt A onExit pc :=
  bupd_left (bupd_frame_r P R) h

theorem bupd_elim_pre_right {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {R P : SepPropCore A.view DivW} (h : (R ∗ₛ P) ⊢ₛ ExecAt A onExit pc) :
    (R ∗ₛ (|==>ₛ P)) ⊢ₛ ExecAt A onExit pc :=
  bupd_left (bupd_frame_l R P) h

theorem mono {onExit1 onExit2 : ProcessOutcome → Prop}
    (himp : ∀ out, onExit1 out → onExit2 out) (pc : BitVec 64) :
    ExecAt A onExit1 pc ⊢ₛ ExecAt A onExit2 pc :=
  execAtRawCore_mono A himp pc

theorem pure_left {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {φ : Prop}
    {P : SepPropCore A.view DivW} (h : φ → (P ⊢ₛ ExecAt A onExit pc)) :
    (⌜φ⌝ₛ ∗ₛ P) ⊢ₛ ExecAt A onExit pc :=
  pure_sepConj_elim_left h

theorem exists_left {α : Sort _} {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Φ : α → SepPropCore A.view DivW} (h : ∀ x, Φ x ⊢ₛ ExecAt A onExit pc) :
    (∃ₛ x, Φ x) ⊢ₛ ExecAt A onExit pc :=
  sepExists_elim h

theorem frame_drop {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepPropCore A.view DivW} (R : SepPropCore A.view DivW)
    (h : P ⊢ₛ ExecAt A onExit pc) :
    (P ∗ₛ R) ⊢ₛ ExecAt A onExit pc :=
  Entails.trans (sepConj_elim_left P R) h

theorem stop_here {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {onStop : M.State → Prop}
    (hstop : ∀ u : M.State, M.statusOf u = .Running → A.statePc u = pc → onStop u) :
    stopAllowed (V := A.view) (DivW := DivW) onStop ⊢ₛ ExecAt A onExit pc :=
  execAtRawCore_stop_here A hstop

theorem stop_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {onStop : M.State → Prop} {rb : Regs}
    (hstop : ∀ u : M.State, M.statusOf u = .Running → A.statePc u = pc →
      A.view.stateRegs u = rb → onStop u) :
    (stopAllowed (V := A.view) (DivW := DivW) onStop ∗ₛ regsOwn rb) ⊢ₛ ExecAt A onExit pc :=
  execAtRawCore_stop_regs A hstop

theorem stop_ptsTo {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {onStop : M.State → Prop} {rb : Regs}
    {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hstop : ∀ u : M.State, M.statusOf u = .Running → A.statePc u = pc →
      A.view.stateRegs u = rb → (A.view.stateMem u).readBytes ptr bs.length = bs → onStop u) :
    (stopAllowed (V := A.view) (DivW := DivW) onStop ∗ₛ regsOwn rb ∗ₛ ptsTo ptr dq bs) ⊢ₛ
      ExecAt A onExit pc :=
  execAtRawCore_stop_ptsTo A (dq := dfracToIris dq) hstop

theorem stop_ptsTo2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {onStop : M.State → Prop} {rb : Regs}
    {ptr1 : BitVec 64} {dq1 : Dfrac} {bs1 : List (BitVec 8)}
    {ptr2 : BitVec 64} {dq2 : Dfrac} {bs2 : List (BitVec 8)}
    (hstop : ∀ u : M.State, M.statusOf u = .Running → A.statePc u = pc →
      A.view.stateRegs u = rb →
      (A.view.stateMem u).readBytes ptr1 bs1.length = bs1 →
      (A.view.stateMem u).readBytes ptr2 bs2.length = bs2 → onStop u) :
    (stopAllowed (V := A.view) (DivW := DivW) onStop ∗ₛ
      regsOwn rb ∗ₛ ptsTo ptr1 dq1 bs1 ∗ₛ ptsTo ptr2 dq2 bs2) ⊢ₛ ExecAt A onExit pc :=
  execAtRawCore_stop_ptsTo2 A (dq1 := dfracToIris dq1) (dq2 := dfracToIris dq2) hstop

theorem stop_interactive_exit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {onStop : M.State → Prop} {rb : Regs} {word : BitVec 32}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3}
    {allBytes : Option (List (BitVec 8))}
    {evs : List StdioChannelEvent} {dq : Dfrac} {entries : FsPath → Option FsEntry}
    (hstop : ∀ u : M.State, M.statusOf u = .Running → A.statePc u = pc →
      A.view.stateRegs u = rb →
      (A.view.stateMem u).canExec pc 4 = true →
      (A.view.stateMem u).read32 pc = word →
      (A.view.stateOs u).fs.unreadStdin = avail ++ queue.flatten →
      stdioChannelTrace (A.view.stateOs u).trace = evs →
      (A.view.stateOs u).fs.entries = entries →
      onStop u) :
    (stopAllowed (V := A.view) (DivW := DivW) onStop ∗ₛ
      regsOwn rb ∗ₛ codeAt pc (leBytes32 word) ∗ₛ
      stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ₛ
      channelTrace evs ∗ₛ fsEntries dq entries) ⊢ₛ ExecAt A onExit pc :=
  execAtRawCore_stop_interactive_exit A (dq := dfracToIris dq) hstop

theorem stop_diverge_loop_here {onExit : ProcessOutcome → Prop} {onStop : M.State → Prop}
    {pc_entry pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {P_entry : SepPropCore A.view DivW} [hp : SepNoStop P_entry]
    {Inv Mid : Nat → SepPropCore A.view DivW}
    (hEntry : Reaches A (fun _ => False) pc_entry P_entry (fun pc => ⌜pc = pc_hdr⌝ₛ ∗ₛ Inv 0))
    (hMid : ∀ r, Reaches A (fun _ => False) pc_hdr (Inv r) (fun pc => ⌜pc = pc_mid r⌝ₛ ∗ₛ Mid r))
    (hBack : ∀ r, Reaches A (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => ⌜pc = pc_hdr⌝ₛ ∗ₛ Inv (r + 1)))
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (hstop : ∀ u : M.State,
      M.statusOf u = .Running → A.statePc u = pc_entry →
      (∀ sf, M.Steps M.defaultProg u sf → M.statusOf sf = .Running) → onStop u) :
    (stopAllowed onStop ∗ₛ P_entry) ⊢ₛ ExecAt A onExit pc_entry :=
  execAtRawCore_stop_diverge_loop_of_obs A
    (pc_hdr := pc_hdr) (pc_mid := pc_mid)
    (Inv := fun r => (Inv r).toU) (Mid := fun r => (Mid r).toU)
    (onStopCore := fun _ => True) hp.noStop
    (fun _ _ _ => Iris.BI.pure_intro trivial)
    hEntry hMid hBack hne
    (fun u hrun hpc _ hdiv => hstop u hrun hpc hdiv)

theorem stop_diverge_loop_regs {onExit : ProcessOutcome → Prop} {onStop : M.State → Prop}
    {pc_entry pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {P_entry : SepPropCore A.view DivW} [hp : SepNoStop P_entry]
    {Inv Mid : Nat → SepPropCore A.view DivW} {rb : Regs}
    (hobs : P_entry ⊢ₛ regsOwn rb)
    (hEntry : Reaches A (fun _ => False) pc_entry P_entry (fun pc => ⌜pc = pc_hdr⌝ₛ ∗ₛ Inv 0))
    (hMid : ∀ r, Reaches A (fun _ => False) pc_hdr (Inv r) (fun pc => ⌜pc = pc_mid r⌝ₛ ∗ₛ Mid r))
    (hBack : ∀ r, Reaches A (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => ⌜pc = pc_hdr⌝ₛ ∗ₛ Inv (r + 1)))
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (hstop : ∀ u : M.State,
      M.statusOf u = .Running → A.statePc u = pc_entry →
      A.view.stateRegs u = rb →
      (∀ sf, M.Steps M.defaultProg u sf → M.statusOf sf = .Running) → onStop u) :
    (stopAllowed onStop ∗ₛ P_entry) ⊢ₛ ExecAt A onExit pc_entry :=
  execAtRawCore_stop_diverge_loop_of_obs A
    (pc_hdr := pc_hdr) (pc_mid := pc_mid)
    (Inv := fun r => (Inv r).toU) (Mid := fun r => (Mid r).toU)
    (onStopCore := fun u => A.view.stateRegs u = rb) hp.noStop
    (fun u _ _ =>
      (Iris.BI.sep_mono .rfl hobs).trans
        ((stateInterpCore_ownFragCore_rel A.view DivW u (fragRegsCore rb)).trans
          (Iris.BI.pure_mono fun hr => hr.1)))
    hEntry hMid hBack hne
    (fun u hrun hpc hrb hdiv => hstop u hrun hpc hrb hdiv)

theorem stop_diverge_loop {onExit : ProcessOutcome → Prop} {onStop : M.State → Prop}
    {pc_entry pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {P_entry : SepPropCore A.view DivW} [hp : SepNoStop P_entry]
    {Inv Mid : Nat → SepPropCore A.view DivW}
    {rb : Regs} {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hobs : P_entry ⊢ₛ regsOwn rb ∗ₛ ptsTo ptr dq bs)
    (hEntry : Reaches A (fun _ => False) pc_entry P_entry (fun pc => ⌜pc = pc_hdr⌝ₛ ∗ₛ Inv 0))
    (hMid : ∀ r, Reaches A (fun _ => False) pc_hdr (Inv r) (fun pc => ⌜pc = pc_mid r⌝ₛ ∗ₛ Mid r))
    (hBack : ∀ r, Reaches A (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => ⌜pc = pc_hdr⌝ₛ ∗ₛ Inv (r + 1)))
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (hstop : ∀ u : M.State,
      M.statusOf u = .Running → A.statePc u = pc_entry →
      A.view.stateRegs u = rb →
      (A.view.stateMem u).readBytes ptr bs.length = bs →
      (∀ sf, M.Steps M.defaultProg u sf → M.statusOf sf = .Running) → onStop u) :
    (stopAllowed onStop ∗ₛ P_entry) ⊢ₛ ExecAt A onExit pc_entry :=
  execAtRawCore_stop_diverge_loop_of_obs A
    (pc_hdr := pc_hdr) (pc_mid := pc_mid)
    (Inv := fun r => (Inv r).toU) (Mid := fun r => (Mid r).toU)
    (onStopCore := fun u => A.view.stateRegs u = rb ∧ (A.view.stateMem u).readBytes ptr bs.length = bs)
    hp.noStop
    (fun u _ _ =>
      (Iris.BI.sep_mono .rfl hobs).trans
        (stateInterpCore_regs_ptsTo_obs A.view DivW u rb ptr (dfracToIris dq) bs))
    hEntry hMid hBack hne
    (fun u hrun hpc ⟨hrb, hbs⟩ hdiv => hstop u hrun hpc hrb hbs hdiv)

theorem stop_diverge_loop_ptsTo2 {onExit : ProcessOutcome → Prop} {onStop : M.State → Prop}
    {pc_entry pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {P_entry : SepPropCore A.view DivW} [hp : SepNoStop P_entry]
    {Inv Mid : Nat → SepPropCore A.view DivW}
    {rb : Regs}
    {ptr1 : BitVec 64} {dq1 : Dfrac} {bs1 : List (BitVec 8)}
    {ptr2 : BitVec 64} {dq2 : Dfrac} {bs2 : List (BitVec 8)}
    (hobs : P_entry ⊢ₛ regsOwn rb ∗ₛ ptsTo ptr1 dq1 bs1 ∗ₛ ptsTo ptr2 dq2 bs2)
    (hEntry : Reaches A (fun _ => False) pc_entry P_entry (fun pc => ⌜pc = pc_hdr⌝ₛ ∗ₛ Inv 0))
    (hMid : ∀ r, Reaches A (fun _ => False) pc_hdr (Inv r) (fun pc => ⌜pc = pc_mid r⌝ₛ ∗ₛ Mid r))
    (hBack : ∀ r, Reaches A (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => ⌜pc = pc_hdr⌝ₛ ∗ₛ Inv (r + 1)))
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (hstop : ∀ u : M.State,
      M.statusOf u = .Running → A.statePc u = pc_entry →
      A.view.stateRegs u = rb →
      (A.view.stateMem u).readBytes ptr1 bs1.length = bs1 →
      (A.view.stateMem u).readBytes ptr2 bs2.length = bs2 →
      (∀ sf, M.Steps M.defaultProg u sf → M.statusOf sf = .Running) → onStop u) :
    (stopAllowed onStop ∗ₛ P_entry) ⊢ₛ ExecAt A onExit pc_entry :=
  execAtRawCore_stop_diverge_loop_of_obs A
    (pc_hdr := pc_hdr) (pc_mid := pc_mid)
    (Inv := fun r => (Inv r).toU) (Mid := fun r => (Mid r).toU)
    (onStopCore := fun u => A.view.stateRegs u = rb ∧
      (A.view.stateMem u).readBytes ptr1 bs1.length = bs1 ∧
      (A.view.stateMem u).readBytes ptr2 bs2.length = bs2)
    hp.noStop
    (fun u _ _ =>
      (Iris.BI.sep_mono .rfl hobs).trans
        (stateInterpCore_regs_ptsTo2_obs A.view DivW u rb ptr1 (dfracToIris dq1) bs1 ptr2 (dfracToIris dq2) bs2))
    hEntry hMid hBack hne
    (fun u hrun hpc ⟨hrb, hbs1, hbs2⟩ hdiv => hstop u hrun hpc hrb hbs1 hbs2 hdiv)

theorem stop_diverge_loop_step {onExit : ProcessOutcome → Prop} {onStop : M.State → Prop}
    {pc_entry pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {P_entry : SepPropCore A.view DivW} [hp : SepNoStop P_entry]
    {Inv Mid : Nat → SepPropCore A.view DivW}
    (hEntry : Reaches A (fun _ => False) pc_entry P_entry (fun pc => ⌜pc = pc_hdr⌝ₛ ∗ₛ Inv 0))
    (hMid : ∀ r, Reaches A (fun _ => False) pc_hdr (Inv r) (fun pc => ⌜pc = pc_mid r⌝ₛ ∗ₛ Mid r))
    (hBack : ∀ r, Reaches A (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => ⌜pc = pc_hdr⌝ₛ ∗ₛ Inv (r + 1)))
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (hstop : ∀ u : M.State,
      M.statusOf u = .Running → A.statePc u = pc_entry →
      (∀ sf, M.Steps M.defaultProg u sf →
        M.statusOf sf = .Running ∧ ∃ sf', M.Step M.defaultProg sf sf') → onStop u) :
    (stopAllowed onStop ∗ₛ P_entry) ⊢ₛ ExecAt A onExit pc_entry :=
  execAtRawCore_stop_diverge_loop_step_of_obs A
    (pc_hdr := pc_hdr) (pc_mid := pc_mid)
    (Inv := fun r => (Inv r).toU) (Mid := fun r => (Mid r).toU)
    (onStopCore := fun _ => True) hp.noStop
    (fun _ _ _ => Iris.BI.pure_intro trivial)
    hEntry hMid hBack hne
    (fun u hrun hpc _ hdiv => hstop u hrun hpc hdiv)

end ExecAt

namespace Reaches

variable {A : LinuxModelArch M Regs DivW}

theorem iff_execAt {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepPropCore A.view DivW} {post : BitVec 64 → SepPropCore A.view DivW} :
    Reaches A onExit pc P post ↔
      ((P ∗ₛ (∀ₛ pc', post pc' -∗ₛ ExecAt A onExit pc')) ⊢ₛ ExecAt A onExit pc) :=
  Iff.rfl

theorem refl (onExit : ProcessOutcome → Prop) (pc : BitVec 64) (P : SepPropCore A.view DivW) :
    Reaches A onExit pc P (fun pc' => ⌜pc' = pc⌝ₛ ∗ₛ P) := by
  unfold Reaches
  refine Entails.trans (sepConj_mono_right P (sepForall_elim _ pc)) ?_
  rw [sepConj_comm]
  exact Entails.trans
    (sepConj_mono_right _ (pure_sepConj_intro_left rfl Entails.rfl))
    (sepImp_mp (⌜pc = pc⌝ₛ ∗ₛ P) (ExecAt A onExit pc))

theorem refl_post (onExit : ProcessOutcome → Prop) (pc : BitVec 64)
    (post : BitVec 64 → SepPropCore A.view DivW) :
    Reaches A onExit pc (post pc) post := by
  unfold Reaches
  refine Entails.trans (sepConj_mono_right (post pc) (sepForall_elim _ pc)) ?_
  exact sepImp_mp_symm _ _

theorem conseq {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P P' : SepPropCore A.view DivW} {post post' : BitVec 64 → SepPropCore A.view DivW}
    (hpre : P ⊢ₛ P') (hpost : ∀ pc', post' pc' ⊢ₛ post pc')
    (h : Reaches A onExit pc P' post') :
    Reaches A onExit pc P post := by
  unfold Reaches at h ⊢
  refine Entails.trans (sepConj_mono hpre ?_) h
  apply sepForall_intro; intro pc'
  exact Entails.trans (sepForall_elim _ pc') (sepImp_mono (hpost pc') Entails.rfl)

theorem mono_pre {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P P' : SepPropCore A.view DivW} {post : BitVec 64 → SepPropCore A.view DivW}
    (hpre : P ⊢ₛ P') (h : Reaches A onExit pc P' post) :
    Reaches A onExit pc P post :=
  conseq hpre (fun _ => Entails.rfl) h

theorem mono_post {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepPropCore A.view DivW} {post post' : BitVec 64 → SepPropCore A.view DivW}
    (hpost : ∀ pc', post' pc' ⊢ₛ post pc') (h : Reaches A onExit pc P post') :
    Reaches A onExit pc P post :=
  conseq Entails.rfl hpost h

theorem frame {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepPropCore A.view DivW} {post : BitVec 64 → SepPropCore A.view DivW}
    (R : SepPropCore A.view DivW) (h : Reaches A onExit pc P post) :
    Reaches A onExit pc (P ∗ₛ R) (fun pc' => post pc' ∗ₛ R) := by
  unfold Reaches at h ⊢
  rw [sepConj_assoc]
  refine Entails.trans (sepConj_mono_right P ?_) h
  apply sepForall_intro; intro pc'
  apply sepImp_intro
  rw [sepConj_comm R _, sepConj_assoc]
  refine Entails.trans (sepConj_mono_left _ (sepForall_elim _ pc')) ?_
  rw [sepConj_comm R (post pc')]
  exact sepImp_mp _ _

theorem frame_left {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepPropCore A.view DivW} {post : BitVec 64 → SepPropCore A.view DivW}
    (L : SepPropCore A.view DivW) (h : Reaches A onExit pc P post) :
    Reaches A onExit pc (L ∗ₛ P) (fun pc' => L ∗ₛ post pc') := by
  rw [sepConj_comm L P]
  exact mono_post (fun pc' => Entails.of_eq (sepConj_comm (post pc') L)) (frame L h)

theorem trans {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepPropCore A.view DivW} {mid post : BitVec 64 → SepPropCore A.view DivW}
    (h1 : Reaches A onExit pc P mid) (h2 : ∀ pc1, Reaches A onExit pc1 (mid pc1) post) :
    Reaches A onExit pc P post := by
  unfold Reaches at h1 h2 ⊢
  refine Entails.trans (sepConj_mono_right P ?_) h1
  apply sepForall_intro; intro pc1
  apply sepImp_intro
  rw [sepConj_comm]
  exact h2 pc1

theorem bind {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepPropCore A.view DivW} {mid post : BitVec 64 → SepPropCore A.view DivW}
    (h1 : Reaches A onExit pc P mid) (h2 : ∀ pc1, Reaches A onExit pc1 (mid pc1) post) :
    Reaches A onExit pc P post :=
  trans h1 h2

theorem pure_left {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {φ : Prop} {P : SepPropCore A.view DivW} {post : BitVec 64 → SepPropCore A.view DivW}
    (h : φ → Reaches A onExit pc P post) :
    Reaches A onExit pc (⌜φ⌝ₛ ∗ₛ P) post := by
  unfold Reaches at *
  rw [sepConj_assoc]
  exact pure_sepConj_elim_left h

theorem assert_pure {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {φ : Prop} {P : SepPropCore A.view DivW} {post : BitVec 64 → SepPropCore A.view DivW}
    (hφ : P ⊢ₛ ⌜φ⌝ₛ) (h : φ → Reaches A onExit pc P post) :
    Reaches A onExit pc P post :=
  mono_pre (assert_pure_left hφ) (pure_left h)

theorem exists_left {α : Sort _} {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {Φ : α → SepPropCore A.view DivW} {post : BitVec 64 → SepPropCore A.view DivW}
    (h : ∀ x, Reaches A onExit pc (Φ x) post) :
    Reaches A onExit pc (∃ₛ x, Φ x) post := by
  unfold Reaches at *
  rw [sepExists_sepConj_left]
  exact sepExists_elim h

theorem false_left (onExit : ProcessOutcome → Prop) (pc : BitVec 64)
    (post : BitVec 64 → SepPropCore A.view DivW) :
    Reaches A onExit pc ⌜False⌝ₛ post := by
  unfold Reaches at *
  rw [pure_false_sepConj]
  exact false_elim _

theorem dupl_pers {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {C P : SepPropCore A.view DivW} [SepPersistent C]
    {post : BitVec 64 → SepPropCore A.view DivW}
    (h : Reaches A onExit pc (C ∗ₛ C ∗ₛ P) post) :
    Reaches A onExit pc (C ∗ₛ P) post := by
  rw [pers_dup C, sepConj_assoc]
  exact h

theorem bupd_left {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Q : SepPropCore A.view DivW} {post : BitVec 64 → SepPropCore A.view DivW}
    (hupd : P ⊢ₛ |==>ₛ Q) (h : Reaches A onExit pc Q post) :
    Reaches A onExit pc P post := by
  unfold Reaches at h ⊢
  exact ExecAt.bupd_left (Entails.trans (sepConj_mono_left _ hupd) (bupd_frame_r _ _)) h

theorem bupd_in_pre {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Pre A' B : SepPropCore A.view DivW} {post : BitVec 64 → SepPropCore A.view DivW}
    (hpull : P ⊢ₛ Pre ∗ₛ A') (hupd : A' ⊢ₛ |==>ₛ B) (hcont : Reaches A onExit pc (Pre ∗ₛ B) post) :
    Reaches A onExit pc P post :=
  bupd_left
    (Entails.trans hpull (Entails.trans (sepConj_mono_right Pre hupd) (bupd_frame_l Pre B)))
    hcont

theorem bupd_in_pre_left {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P Pre A' B : SepPropCore A.view DivW} {post : BitVec 64 → SepPropCore A.view DivW}
    (hpull : P ⊢ₛ A' ∗ₛ Pre) (hupd : A' ⊢ₛ |==>ₛ B) (hcont : Reaches A onExit pc (B ∗ₛ Pre) post) :
    Reaches A onExit pc P post :=
  bupd_left
    (Entails.trans hpull (Entails.trans (sepConj_mono_left Pre hupd) (bupd_frame_r B Pre)))
    hcont

theorem bupd_elim {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepPropCore A.view DivW} {post : BitVec 64 → SepPropCore A.view DivW}
    (h : Reaches A onExit pc P post) :
    Reaches A onExit pc (|==>ₛ P) post :=
  bupd_left Entails.rfl h

theorem bupd_elim_pre {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P R : SepPropCore A.view DivW} {post : BitVec 64 → SepPropCore A.view DivW}
    (h : Reaches A onExit pc (P ∗ₛ R) post) :
    Reaches A onExit pc ((|==>ₛ P) ∗ₛ R) post :=
  bupd_left (bupd_frame_r P R) h

theorem bupd_elim_pre_right {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {R P : SepPropCore A.view DivW} {post : BitVec 64 → SepPropCore A.view DivW}
    (h : Reaches A onExit pc (R ∗ₛ P) post) :
    Reaches A onExit pc (R ∗ₛ (|==>ₛ P)) post :=
  bupd_left (bupd_frame_l R P) h

theorem materialize_uninit {onExit : ProcessOutcome → Prop}
    {pc : BitVec 64} {R : SepPropCore A.view DivW} {post : BitVec 64 → SepPropCore A.view DivW}
    (addr : BitVec 64) (len : Nat)
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      Reaches A onExit pc (ptsTo addr .full bs ∗ₛ R) post) :
    Reaches A onExit pc (ptsToUninit addr len ∗ₛ R) post := by
  unfold Reaches at *
  rw [sepConj_assoc]
  refine ExecAt.materialize_uninit addr len fun bs hbs => ?_
  rw [← sepConj_assoc]
  exact h bs hbs

theorem bupd_post {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepPropCore A.view DivW} {post : BitVec 64 → SepPropCore A.view DivW}
    (h : Reaches A onExit pc P (fun pc' => |==>ₛ post pc')) :
    Reaches A onExit pc P post := by
  unfold Reaches at h ⊢
  refine Entails.trans (sepConj_mono_right P ?_) h
  apply sepForall_intro; intro pc'
  apply sepImp_intro
  refine ExecAt.bupd_left
    (Entails.trans (sepConj_mono_left _ (sepForall_elim _ pc')) (bupd_frame_l _ _)) ?_
  exact sepImp_mp _ _

theorem of_execAt {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepPropCore A.view DivW} (post : BitVec 64 → SepPropCore A.view DivW)
    (h : P ⊢ₛ ExecAt A onExit pc) :
    Reaches A onExit pc P post :=
  ExecAt.frame_drop _ h

theorem to_execAt {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepPropCore A.view DivW} {post : BitVec 64 → SepPropCore A.view DivW}
    (h : Reaches A onExit pc P post) (hcont : ∀ pc', post pc' ⊢ₛ ExecAt A onExit pc') :
    P ⊢ₛ ExecAt A onExit pc := by
  unfold Reaches at h
  have h1 : (P ∗ₛ emp) ⊢ₛ ExecAt A onExit pc := by
    refine Entails.trans (sepConj_mono_right P (sepForall_intro fun pc' => sepImp_intro ?_)) h
    rw [emp_sepConj]
    exact hcont pc'
  rwa [sepConj_emp] at h1

theorem loop_wf {α : Type _} {r : α → α → Prop} (hwf : WellFounded r)
    {onExit : ProcessOutcome → Prop} {inv : α → BitVec 64 → SepPropCore A.view DivW}
    {post : BitVec 64 → SepPropCore A.view DivW}
    (hstep : ∀ a pc,
      Reaches A onExit pc (inv a pc) (fun pc' => post pc' ∨ₛ ∃ₛ a', ⌜r a' a⌝ₛ ∗ₛ inv a' pc'))
    (a0 : α) (pc0 : BitVec 64) :
    Reaches A onExit pc0 (inv a0 pc0) post := by
  revert pc0
  refine hwf.induction (C := fun a => ∀ pc, Reaches A onExit pc (inv a pc) post) a0 (fun a ih pc => ?_)
  unfold Reaches at ih hstep ⊢
  have hbody := hstep a pc
  refine Entails.trans (sepConj_mono_right (inv a pc) ?_) hbody
  apply sepForall_intro; intro pc'
  apply sepImp_intro
  rw [sepOr_sepConj_right]
  apply sepOr_elim
  · refine Entails.trans (sepConj_mono_left (post pc') (sepForall_elim _ pc')) ?_
    exact sepImp_mp _ _
  · rw [sepExists_sepConj_right]
    apply sepExists_elim; intro a'
    rw [sepConj_left_comm, sepConj_comm _ (inv a' pc')]
    exact pure_sepConj_elim_left fun hr => ih a' hr pc'

theorem loop {α : Type _} (measure : α → Nat)
    {onExit : ProcessOutcome → Prop} {inv : α → BitVec 64 → SepPropCore A.view DivW}
    {post : BitVec 64 → SepPropCore A.view DivW}
    (hstep : ∀ a pc,
      Reaches A onExit pc (inv a pc)
        (fun pc' => post pc' ∨ₛ ∃ₛ a', ⌜measure a' < measure a⌝ₛ ∗ₛ inv a' pc'))
    (a0 : α) (pc0 : BitVec 64) :
    Reaches A onExit pc0 (inv a0 pc0) post :=
  loop_wf (InvImage.wf measure Nat.lt_wfRel.wf) hstep a0 pc0

theorem stop_here {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {onStop : M.State → Prop}
    (post : BitVec 64 → SepPropCore A.view DivW)
    (hstop : ∀ u : M.State, M.statusOf u = .Running → A.statePc u = pc → onStop u) :
    Reaches A onExit pc (stopAllowed onStop) post :=
  of_execAt post (ExecAt.stop_here hstop)

theorem stop_regs {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {onStop : M.State → Prop} {rb : Regs}
    (post : BitVec 64 → SepPropCore A.view DivW)
    (hstop : ∀ u : M.State, M.statusOf u = .Running → A.statePc u = pc →
      A.view.stateRegs u = rb → onStop u) :
    Reaches A onExit pc (stopAllowed onStop ∗ₛ regsOwn rb) post :=
  of_execAt post (ExecAt.stop_regs hstop)

theorem stop_ptsTo {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {onStop : M.State → Prop} {rb : Regs}
    {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (post : BitVec 64 → SepPropCore A.view DivW)
    (hstop : ∀ u : M.State, M.statusOf u = .Running → A.statePc u = pc →
      A.view.stateRegs u = rb → (A.view.stateMem u).readBytes ptr bs.length = bs → onStop u) :
    Reaches A onExit pc (stopAllowed onStop ∗ₛ regsOwn rb ∗ₛ ptsTo ptr dq bs) post :=
  of_execAt post (ExecAt.stop_ptsTo hstop)

theorem stop_ptsTo2 {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {onStop : M.State → Prop} {rb : Regs}
    {ptr1 : BitVec 64} {dq1 : Dfrac} {bs1 : List (BitVec 8)}
    {ptr2 : BitVec 64} {dq2 : Dfrac} {bs2 : List (BitVec 8)}
    (post : BitVec 64 → SepPropCore A.view DivW)
    (hstop : ∀ u : M.State, M.statusOf u = .Running → A.statePc u = pc →
      A.view.stateRegs u = rb →
      (A.view.stateMem u).readBytes ptr1 bs1.length = bs1 →
      (A.view.stateMem u).readBytes ptr2 bs2.length = bs2 → onStop u) :
    Reaches A onExit pc
      (stopAllowed onStop ∗ₛ regsOwn rb ∗ₛ ptsTo ptr1 dq1 bs1 ∗ₛ ptsTo ptr2 dq2 bs2) post :=
  of_execAt post (ExecAt.stop_ptsTo2 hstop)

theorem stop_interactive_exit {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {onStop : M.State → Prop} {rb : Regs} {word : BitVec 32}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3}
    {allBytes : Option (List (BitVec 8))}
    {evs : List StdioChannelEvent} {dq : Dfrac} {entries : FsPath → Option FsEntry}
    (post : BitVec 64 → SepPropCore A.view DivW)
    (hstop : ∀ u : M.State, M.statusOf u = .Running → A.statePc u = pc →
      A.view.stateRegs u = rb →
      (A.view.stateMem u).canExec pc 4 = true →
      (A.view.stateMem u).read32 pc = word →
      (A.view.stateOs u).fs.unreadStdin = avail ++ queue.flatten →
      stdioChannelTrace (A.view.stateOs u).trace = evs →
      (A.view.stateOs u).fs.entries = entries →
      onStop u) :
    Reaches A onExit pc
      (stopAllowed onStop ∗ₛ regsOwn rb ∗ₛ codeAt pc (leBytes32 word) ∗ₛ
        stdinInteractive pos avail queue kIn kOut kErr closed allBytes ∗ₛ
        channelTrace evs ∗ₛ fsEntries dq entries) post :=
  of_execAt post (ExecAt.stop_interactive_exit hstop)

theorem stop_diverge_loop_here {onExit : ProcessOutcome → Prop} {onStop : M.State → Prop}
    {pc_entry pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {P_entry : SepPropCore A.view DivW} [SepNoStop P_entry]
    {Inv Mid : Nat → SepPropCore A.view DivW}
    (post : BitVec 64 → SepPropCore A.view DivW)
    (hEntry : Reaches A (fun _ => False) pc_entry P_entry (fun pc => ⌜pc = pc_hdr⌝ₛ ∗ₛ Inv 0))
    (hMid : ∀ r, Reaches A (fun _ => False) pc_hdr (Inv r) (fun pc => ⌜pc = pc_mid r⌝ₛ ∗ₛ Mid r))
    (hBack : ∀ r, Reaches A (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => ⌜pc = pc_hdr⌝ₛ ∗ₛ Inv (r + 1)))
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (hstop : ∀ u : M.State,
      M.statusOf u = .Running → A.statePc u = pc_entry →
      (∀ sf, M.Steps M.defaultProg u sf → M.statusOf sf = .Running) → onStop u) :
    Reaches A onExit pc_entry (stopAllowed onStop ∗ₛ P_entry) post :=
  of_execAt post (ExecAt.stop_diverge_loop_here hEntry hMid hBack hne hstop)

theorem stop_diverge_loop_step {onExit : ProcessOutcome → Prop} {onStop : M.State → Prop}
    {pc_entry pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {P_entry : SepPropCore A.view DivW} [SepNoStop P_entry]
    {Inv Mid : Nat → SepPropCore A.view DivW}
    (post : BitVec 64 → SepPropCore A.view DivW)
    (hEntry : Reaches A (fun _ => False) pc_entry P_entry (fun pc => ⌜pc = pc_hdr⌝ₛ ∗ₛ Inv 0))
    (hMid : ∀ r, Reaches A (fun _ => False) pc_hdr (Inv r) (fun pc => ⌜pc = pc_mid r⌝ₛ ∗ₛ Mid r))
    (hBack : ∀ r, Reaches A (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => ⌜pc = pc_hdr⌝ₛ ∗ₛ Inv (r + 1)))
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (hstop : ∀ u : M.State,
      M.statusOf u = .Running → A.statePc u = pc_entry →
      (∀ sf, M.Steps M.defaultProg u sf →
        M.statusOf sf = .Running ∧ ∃ sf', M.Step M.defaultProg sf sf') → onStop u) :
    Reaches A onExit pc_entry (stopAllowed onStop ∗ₛ P_entry) post :=
  of_execAt post (ExecAt.stop_diverge_loop_step hEntry hMid hBack hne hstop)

theorem stop_diverge_loop_regs {onExit : ProcessOutcome → Prop} {onStop : M.State → Prop}
    {pc_entry pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {P_entry : SepPropCore A.view DivW} [SepNoStop P_entry]
    {Inv Mid : Nat → SepPropCore A.view DivW} {rb : Regs}
    (post : BitVec 64 → SepPropCore A.view DivW)
    (hobs : P_entry ⊢ₛ regsOwn rb)
    (hEntry : Reaches A (fun _ => False) pc_entry P_entry (fun pc => ⌜pc = pc_hdr⌝ₛ ∗ₛ Inv 0))
    (hMid : ∀ r, Reaches A (fun _ => False) pc_hdr (Inv r) (fun pc => ⌜pc = pc_mid r⌝ₛ ∗ₛ Mid r))
    (hBack : ∀ r, Reaches A (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => ⌜pc = pc_hdr⌝ₛ ∗ₛ Inv (r + 1)))
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (hstop : ∀ u : M.State,
      M.statusOf u = .Running → A.statePc u = pc_entry →
      A.view.stateRegs u = rb →
      (∀ sf, M.Steps M.defaultProg u sf → M.statusOf sf = .Running) → onStop u) :
    Reaches A onExit pc_entry (stopAllowed onStop ∗ₛ P_entry) post :=
  of_execAt post (ExecAt.stop_diverge_loop_regs hobs hEntry hMid hBack hne hstop)

theorem stop_diverge_loop {onExit : ProcessOutcome → Prop} {onStop : M.State → Prop}
    {pc_entry pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {P_entry : SepPropCore A.view DivW} [SepNoStop P_entry]
    {Inv Mid : Nat → SepPropCore A.view DivW}
    {rb : Regs} {ptr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (post : BitVec 64 → SepPropCore A.view DivW)
    (hobs : P_entry ⊢ₛ regsOwn rb ∗ₛ ptsTo ptr dq bs)
    (hEntry : Reaches A (fun _ => False) pc_entry P_entry (fun pc => ⌜pc = pc_hdr⌝ₛ ∗ₛ Inv 0))
    (hMid : ∀ r, Reaches A (fun _ => False) pc_hdr (Inv r) (fun pc => ⌜pc = pc_mid r⌝ₛ ∗ₛ Mid r))
    (hBack : ∀ r, Reaches A (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => ⌜pc = pc_hdr⌝ₛ ∗ₛ Inv (r + 1)))
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (hstop : ∀ u : M.State,
      M.statusOf u = .Running → A.statePc u = pc_entry →
      A.view.stateRegs u = rb →
      (A.view.stateMem u).readBytes ptr bs.length = bs →
      (∀ sf, M.Steps M.defaultProg u sf → M.statusOf sf = .Running) → onStop u) :
    Reaches A onExit pc_entry (stopAllowed onStop ∗ₛ P_entry) post :=
  of_execAt post (ExecAt.stop_diverge_loop hobs hEntry hMid hBack hne hstop)

theorem stop_diverge_loop_ptsTo2 {onExit : ProcessOutcome → Prop} {onStop : M.State → Prop}
    {pc_entry pc_hdr : BitVec 64} {pc_mid : Nat → BitVec 64}
    {P_entry : SepPropCore A.view DivW} [SepNoStop P_entry]
    {Inv Mid : Nat → SepPropCore A.view DivW}
    {rb : Regs}
    {ptr1 : BitVec 64} {dq1 : Dfrac} {bs1 : List (BitVec 8)}
    {ptr2 : BitVec 64} {dq2 : Dfrac} {bs2 : List (BitVec 8)}
    (post : BitVec 64 → SepPropCore A.view DivW)
    (hobs : P_entry ⊢ₛ regsOwn rb ∗ₛ ptsTo ptr1 dq1 bs1 ∗ₛ ptsTo ptr2 dq2 bs2)
    (hEntry : Reaches A (fun _ => False) pc_entry P_entry (fun pc => ⌜pc = pc_hdr⌝ₛ ∗ₛ Inv 0))
    (hMid : ∀ r, Reaches A (fun _ => False) pc_hdr (Inv r) (fun pc => ⌜pc = pc_mid r⌝ₛ ∗ₛ Mid r))
    (hBack : ∀ r, Reaches A (fun _ => False) (pc_mid r) (Mid r)
      (fun pc => ⌜pc = pc_hdr⌝ₛ ∗ₛ Inv (r + 1)))
    (hne : ∀ r, pc_mid r ≠ pc_hdr)
    (hstop : ∀ u : M.State,
      M.statusOf u = .Running → A.statePc u = pc_entry →
      A.view.stateRegs u = rb →
      (A.view.stateMem u).readBytes ptr1 bs1.length = bs1 →
      (A.view.stateMem u).readBytes ptr2 bs2.length = bs2 →
      (∀ sf, M.Steps M.defaultProg u sf → M.statusOf sf = .Running) → onStop u) :
    Reaches A onExit pc_entry (stopAllowed onStop ∗ₛ P_entry) post :=
  of_execAt post (ExecAt.stop_diverge_loop_ptsTo2 hobs hEntry hMid hBack hne hstop)

theorem partial_loop_here
    {onExit : ProcessOutcome → Prop} {onStop : M.State → Prop}
    {pc_hdr pc_mid : BitVec 64}
    {Inv Mid : SepPropCore A.view DivW}
    {post : BitVec 64 → SepPropCore A.view DivW}
    (hne : pc_mid ≠ pc_hdr)
    (hMid : Reaches A onExit pc_hdr Inv (fun pc => (⌜pc = pc_mid⌝ₛ ∗ₛ Mid) ∨ₛ post pc))
    (hBack : Reaches A onExit pc_mid Mid (fun pc => (⌜pc = pc_hdr⌝ₛ ∗ₛ Inv) ∨ₛ post pc))
    (hstop_elim : ∀ u : M.State, M.statusOf u = .Running → onStop u →
      ProcessPartialRunsTo M M.defaultProg u onExit (fun _ => False))
    (hstop_intro : ∀ u : M.State, M.statusOf u = .Running → A.statePc u = pc_hdr →
      ProcessPartialRunsTo M M.defaultProg u onExit (fun _ => False) → onStop u) :
    Reaches A onExit pc_hdr (stopAllowed onStop ∗ₛ Inv) post :=
  reachesRawCore_partial_loop_here A hne hMid hBack hstop_elim hstop_intro

theorem partial_loop_here_multi
    {onExit : ProcessOutcome → Prop} {onStop : M.State → Prop}
    {pc_hdr : BitVec 64}
    {Inv : SepPropCore A.view DivW}
    {Mid post : BitVec 64 → SepPropCore A.view DivW}
    (hMid : Reaches A onExit pc_hdr Inv (fun pc => (⌜pc ≠ pc_hdr⌝ₛ ∗ₛ Mid pc) ∨ₛ post pc))
    (hBack : ∀ pc_mid, pc_mid ≠ pc_hdr →
      Reaches A onExit pc_mid (Mid pc_mid) (fun pc => (⌜pc = pc_hdr⌝ₛ ∗ₛ Inv) ∨ₛ post pc))
    (hstop_elim : ∀ u : M.State, M.statusOf u = .Running → onStop u →
      ProcessPartialRunsTo M M.defaultProg u onExit (fun _ => False))
    (hstop_intro : ∀ u : M.State, M.statusOf u = .Running → A.statePc u = pc_hdr →
      ProcessPartialRunsTo M M.defaultProg u onExit (fun _ => False) → onStop u) :
    Reaches A onExit pc_hdr (stopAllowed onStop ∗ₛ Inv) post :=
  reachesRawCore_partial_loop_multi A hMid hBack hstop_elim hstop_intro

theorem cont_spec_at {onExit : ProcessOutcome → Prop} {nextPc : BitVec 64}
    {R : SepPropCore A.view DivW} :
    (∀ₛ pc', (⌜pc' = nextPc⌝ₛ ∗ₛ R) -∗ₛ ExecAt A onExit pc') ⊢ₛ (R -∗ₛ ExecAt A onExit nextPc) := by
  apply sepImp_intro
  refine Entails.trans (sepConj_mono_left R (sepForall_elim _ nextPc)) ?_
  exact Entails.trans
    (sepConj_mono_right _ (pure_sepConj_intro_left rfl Entails.rfl))
    (sepImp_mp (⌜nextPc = nextPc⌝ₛ ∗ₛ R) (ExecAt A onExit nextPc))

theorem intro_exclFuel {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepPropCore A.view DivW} {post : BitVec 64 → SepPropCore A.view DivW}
    (h : ∀ k : Nat, Reaches A onExit pc (exclFuel k ∗ₛ P) post) :
    Reaches A onExit pc P post := by
  unfold Reaches at *
  refine ExecAt.intro_exclFuel fun k => ?_
  rw [← sepConj_assoc]
  exact h k

end Reaches

theorem Reaches_ptsTo_va_bound {A : LinuxModelArch M Regs DivW}
    {onExit : ProcessOutcome → Prop} {pc ptr : BitVec 64}
    {dq : Dfrac} {bs : List (BitVec 8)}
    {R : SepPropCore A.view DivW} {Q : BitVec 64 → SepPropCore A.view DivW}
    (hne : bs ≠ [])
    (h : ptr.toNat + bs.length ≤ A.view.vaCfg.vaLimit →
      Reaches A onExit pc (ptsTo ptr dq bs ∗ₛ R) Q) :
    Reaches A onExit pc (ptsTo ptr dq bs ∗ₛ R) Q :=
  Reaches.assert_pure (Entails.trans (sepConj_elim_left _ _) (ptsTo_va_bound hne)) h

theorem Reaches_ptsToUninit_va_bound {A : LinuxModelArch M Regs DivW}
    {onExit : ProcessOutcome → Prop} {pc ptr : BitVec 64}
    {len : Nat} {R : SepPropCore A.view DivW} {Q : BitVec 64 → SepPropCore A.view DivW}
    (hpos : 0 < len)
    (h : ptr.toNat + len ≤ A.view.vaCfg.vaLimit →
      Reaches A onExit pc (ptsToUninit ptr len ∗ₛ R) Q) :
    Reaches A onExit pc (ptsToUninit ptr len ∗ₛ R) Q :=
  Reaches.assert_pure (Entails.trans (sepConj_elim_left _ _) (ptsToUninit_va_bound hpos)) h

private theorem machineRelPropCore_to_oom_true {State Regs : Type}
    (V : LinuxCpuView State Regs) {s : State} {f : MachineFragCore Regs LinuxUR}
    (hstrict : MachineRelPropCore V s f) (hnone : f.oomMode = none) :
    MachineRelPropOomCore V true s f := by
  rcases hstrict with ⟨hr, htp, hd, hc, ha, hbrk, _, hfds, hfdc, hsi, hso, hse, hfs, hvas, hsa, hsas, hex, hsm, hsp, _⟩
  exact ⟨hr, htp, hd, hc, ha, hbrk, trivial, hfds, hfdc, hsi, hso, hse, hfs,
    vaSlotsRelCore_to_oom hvas, hsa, hsas, hex, hsm, hsp, fun ag hag => by rw [hnone] at hag; exact nomatch hag⟩

theorem stateBaseWorldAt_adequacy_oom (A : LinuxModelArch M Regs DivW) (g : VaGranularity)
    {onExit : ProcessOutcome → Prop} {s0 : M.State} {entryPc : BitVec 64}
    (hrun : M.statusOf s0 = .Running)
    (hpc : A.statePc s0 = entryPc)
    (hva : UserVaMappedCore A.view.vaCfg.vaLimit (A.view.stateMem s0))
    (hexec : (oomAllowed (V := A.view) (DivW := DivW) ∗ₛ stateBaseWorldAt g s0) ⊢ₛ
      ExecAt A onExit entryPc)
    (hsig : SigStateInvCore (A.view.stateOs s0))
    (hstd : (A.view.stateOs s0).fs.stdioClosed = 0#3 := by rfl)
    (hfd1 : ∃ d, (A.view.stateOs s0).fs.fds 1#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioOutFd, rfl, rfl, rfl⟩)
    (hfd2 : ∃ d, (A.view.stateOs s0).fs.fds 2#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioOutFd, rfl, rfl, rfl⟩) :
    ProcessRunsTo M M.defaultProg s0 onExit (fun _ => True) :=
  adequacy_processRunsTo_oom_raw_core A hrun hpc hva
    (machineRelPropCore_to_oom_true A.view
      (machineRelPropCore_stateBaseFragAt A.view g s0 hstd hfd1 hfd2)
      (by rw [stateBaseFragAtCore_eq_struct]; rfl))
    hexec hsig

theorem fullStateWorldAt_adequacy_oom (A : LinuxModelArch M Regs DivW) (g : VaGranularity)
    {onExit : ProcessOutcome → Prop} {s0 : M.State} {entryPc : BitVec 64}
    (hrun : M.statusOf s0 = .Running)
    (hpc : A.statePc s0 = entryPc)
    (hva : UserVaMappedCore A.view.vaCfg.vaLimit (A.view.stateMem s0))
    (hexec : (oomAllowed (V := A.view) (DivW := DivW) ∗ₛ fullStateWorldAt g s0) ⊢ₛ
      ExecAt A onExit entryPc)
    (hsig : SigStateInvCore (A.view.stateOs s0))
    (hfd0 : (A.view.stateOs s0).fs.fds 0#64 = some (stdioStdinFd 0))
    (hfd1 : (A.view.stateOs s0).fs.fds 1#64 = some stdioOutFd)
    (hfd2 : (A.view.stateOs s0).fs.fds 2#64 = some stdioOutFd)
    (hstd : (A.view.stateOs s0).fs.stdioClosed = 0#3 := by rfl)
    (hpos : (A.view.stateOs s0).fs.stdinPos = 0 := by rfl)
    (hq : (A.view.stateOs s0).fs.stdinQueue = [] := by rfl) :
    ProcessRunsTo M M.defaultProg s0 onExit (fun _ => True) :=
  adequacy_processRunsTo_oom_raw_core A hrun hpc hva
    (machineRelPropCore_to_oom_true A.view
      (machineRelPropCore_fullStateFragAt A.view g hfd0 hfd1 hfd2 hstd hpos hq)
      (by rw [fullStateFragAtCore_eq_struct]; rfl))
    hexec hsig

/-- Direct OOM-tolerant partial adequacy from
    `oomAllowed ∗ₛ stateBaseWorldAt g s0 ∗ₛ stopAllowed onStop`, permitting simultaneous
    `oomAllowed` and `stopAllowed onStop` (e.g. `stopAllowed (partialStop onExit)`). -/
theorem stateBaseWorldAt_partial_adequacy_oom (A : LinuxModelArch M Regs DivW) (g : VaGranularity)
    {onExit : ProcessOutcome → Prop} {onStop : M.State → Prop}
    {s0 : M.State} {entryPc : BitVec 64}
    (hrun : M.statusOf s0 = .Running)
    (hpc : A.statePc s0 = entryPc)
    (hva : UserVaMappedCore A.view.vaCfg.vaLimit (A.view.stateMem s0))
    (hexec : (oomAllowed (V := A.view) (DivW := DivW) ∗ₛ
        stateBaseWorldAt g s0 ∗ₛ stopAllowed onStop) ⊢ₛ
      ExecAt A onExit entryPc)
    (hstop_part : ∀ u, M.statusOf u = .Running → onStop u →
      ProcessPartialRunsTo M M.defaultProg u onExit (fun _ => True))
    (hsig : SigStateInvCore (A.view.stateOs s0))
    (hstd : (A.view.stateOs s0).fs.stdioClosed = 0#3 := by rfl)
    (hfd1 : ∃ d, (A.view.stateOs s0).fs.fds 1#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioOutFd, rfl, rfl, rfl⟩)
    (hfd2 : ∃ d, (A.view.stateOs s0).fs.fds 2#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioOutFd, rfl, rfl, rfl⟩) :
    ProcessPartialRunsTo M M.defaultProg s0 onExit (fun _ => True) :=
  adequacy_processPartialRunsTo_oom_or_stop_raw_core A hrun hpc hva
    (machineRelPropCore_to_oom_true A.view
      (machineRelPropCore_stateBaseFragAt A.view g s0 hstd hfd1 hfd2)
      (by rw [stateBaseFragAtCore_eq_struct]; rfl))
    hexec hstop_part hsig

/-- Direct OOM-tolerant partial adequacy from
    `oomAllowed ∗ₛ stateBaseWorld s0 ∗ₛ stopAllowed onStop` at `.gib64` granularity. -/
theorem stateBaseWorld_partial_adequacy_oom (A : LinuxModelArch M Regs DivW)
    {onExit : ProcessOutcome → Prop} {onStop : M.State → Prop}
    {s0 : M.State} {entryPc : BitVec 64}
    (hrun : M.statusOf s0 = .Running)
    (hpc : A.statePc s0 = entryPc)
    (hva : UserVaMappedCore A.view.vaCfg.vaLimit (A.view.stateMem s0))
    (hexec : (oomAllowed (V := A.view) (DivW := DivW) ∗ₛ
        stateBaseWorld s0 ∗ₛ stopAllowed onStop) ⊢ₛ
      ExecAt A onExit entryPc)
    (hstop_part : ∀ u, M.statusOf u = .Running → onStop u →
      ProcessPartialRunsTo M M.defaultProg u onExit (fun _ => True))
    (hsig : SigStateInvCore (A.view.stateOs s0))
    (hstd : (A.view.stateOs s0).fs.stdioClosed = 0#3 := by rfl)
    (hfd1 : ∃ d, (A.view.stateOs s0).fs.fds 1#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioOutFd, rfl, rfl, rfl⟩)
    (hfd2 : ∃ d, (A.view.stateOs s0).fs.fds 2#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioOutFd, rfl, rfl, rfl⟩) :
    ProcessPartialRunsTo M M.defaultProg s0 onExit (fun _ => True) :=
  stateBaseWorldAt_partial_adequacy_oom A .gib64 hrun hpc hva hexec hstop_part hsig hstd hfd1 hfd2

/-- Direct OOM-tolerant partial adequacy from
    `oomAllowed ∗ₛ fullStateWorldAt g s0 ∗ₛ stopAllowed onStop`. -/
theorem fullStateWorldAt_partial_adequacy_oom (A : LinuxModelArch M Regs DivW) (g : VaGranularity)
    {onExit : ProcessOutcome → Prop} {onStop : M.State → Prop}
    {s0 : M.State} {entryPc : BitVec 64}
    (hrun : M.statusOf s0 = .Running)
    (hpc : A.statePc s0 = entryPc)
    (hva : UserVaMappedCore A.view.vaCfg.vaLimit (A.view.stateMem s0))
    (hexec : (oomAllowed (V := A.view) (DivW := DivW) ∗ₛ
        fullStateWorldAt g s0 ∗ₛ stopAllowed onStop) ⊢ₛ
      ExecAt A onExit entryPc)
    (hstop_part : ∀ u, M.statusOf u = .Running → onStop u →
      ProcessPartialRunsTo M M.defaultProg u onExit (fun _ => True))
    (hsig : SigStateInvCore (A.view.stateOs s0))
    (hfd0 : (A.view.stateOs s0).fs.fds 0#64 = some (stdioStdinFd 0))
    (hfd1 : (A.view.stateOs s0).fs.fds 1#64 = some stdioOutFd)
    (hfd2 : (A.view.stateOs s0).fs.fds 2#64 = some stdioOutFd)
    (hstd : (A.view.stateOs s0).fs.stdioClosed = 0#3 := by rfl)
    (hpos : (A.view.stateOs s0).fs.stdinPos = 0 := by rfl)
    (hq : (A.view.stateOs s0).fs.stdinQueue = [] := by rfl) :
    ProcessPartialRunsTo M M.defaultProg s0 onExit (fun _ => True) :=
  adequacy_processPartialRunsTo_oom_or_stop_raw_core A hrun hpc hva
    (machineRelPropCore_to_oom_true A.view
      (machineRelPropCore_fullStateFragAt A.view g hfd0 hfd1 hfd2 hstd hpos hq)
      (by rw [fullStateFragAtCore_eq_struct]; rfl))
    hexec hstop_part hsig

theorem Reaches.vaSlots_le_or_oom {A : LinuxModelArch M Regs DivW}
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {k : Nat} {R : SepPropCore A.view DivW} {Q : BitVec 64 → SepPropCore A.view DivW}
    (hStrict : k ≤ VaGranularity.gib64.numSlots → Reaches A onExit pc (vaSlots k ∗ₛ R) Q)
    (hOom : Reaches A onExit pc (oomAllowed ∗ₛ vaSlots k ∗ₛ R) Q) :
    Reaches A onExit pc (vaSlots k ∗ₛ R) Q := by
  unfold Reaches at hStrict hOom ⊢
  change iprop((ownFragCore A.view DivW (fragVaSlotsCore k) ∗ R.toU) ∗
      (∀ pc' : BitVec 64, (Q pc').toU -∗ ExecAtRawCore A onExit pc')) ⊢
    ExecAtRawCore A onExit pc
  have h := execAtRawCore_vaSlots_le_or_oom A (onExit := onExit) (pc := pc) (k := k)
    (P := iprop(R.toU ∗ (∀ pc' : BitVec 64, (Q pc').toU -∗ ExecAtRawCore A onExit pc')))
    (fun hle => Iris.BI.sep_assoc.mpr.trans (hStrict hle))
    (by
      have h1 : iprop(ownFragCore A.view DivW fragOomAllowedCore ∗
          (ownFragCore A.view DivW (fragVaSlotsCore k) ∗
            (R.toU ∗ (∀ pc' : BitVec 64, (Q pc').toU -∗ ExecAtRawCore A onExit pc')))) ⊢
        iprop((ownFragCore A.view DivW fragOomAllowedCore ∗
            ownFragCore A.view DivW (fragVaSlotsCore k) ∗ R.toU) ∗
          (∀ pc' : BitVec 64, (Q pc').toU -∗ ExecAtRawCore A onExit pc')) :=
        (Iris.BI.sep_mono .rfl Iris.BI.sep_assoc.mpr).trans Iris.BI.sep_assoc.mpr
      exact h1.trans hOom)
  exact Iris.BI.sep_assoc.mp.trans h

theorem stateBaseWorldAt_adequacy (A : LinuxModelArch M Regs DivW) (g : VaGranularity)
    {onExit : ProcessOutcome → Prop} {oom : M.State → Prop} {s0 : M.State} {entryPc : BitVec 64}
    (hrun : M.statusOf s0 = .Running)
    (hpc : A.statePc s0 = entryPc)
    (hva : UserVaMappedCore A.view.vaCfg.vaLimit (A.view.stateMem s0))
    (hexec : stateBaseWorldAt (V := A.view) (DivW := DivW) g s0 ⊢ₛ ExecAt A onExit entryPc)
    (hsig : SigStateInvCore (A.view.stateOs s0))
    (hstd : (A.view.stateOs s0).fs.stdioClosed = 0#3 := by rfl)
    (hfd1 : ∃ d, (A.view.stateOs s0).fs.fds 1#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioOutFd, rfl, rfl, rfl⟩)
    (hfd2 : ∃ d, (A.view.stateOs s0).fs.fds 2#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioOutFd, rfl, rfl, rfl⟩) :
    ProcessRunsTo M M.defaultProg s0 onExit oom :=
  adequacy_processRunsTo_raw_core A hrun hpc hva
    (machineRelPropCore_stateBaseFragAt A.view g s0 hstd hfd1 hfd2) hexec hsig

theorem stateBaseWorld_adequacy (A : LinuxModelArch M Regs DivW)
    {onExit : ProcessOutcome → Prop} {oom : M.State → Prop} {s0 : M.State} {entryPc : BitVec 64}
    (hrun : M.statusOf s0 = .Running)
    (hpc : A.statePc s0 = entryPc)
    (hva : UserVaMappedCore A.view.vaCfg.vaLimit (A.view.stateMem s0))
    (hexec : stateBaseWorld (V := A.view) (DivW := DivW) s0 ⊢ₛ ExecAt A onExit entryPc)
    (hsig : SigStateInvCore (A.view.stateOs s0))
    (hstd : (A.view.stateOs s0).fs.stdioClosed = 0#3 := by rfl)
    (hfd1 : ∃ d, (A.view.stateOs s0).fs.fds 1#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioOutFd, rfl, rfl, rfl⟩)
    (hfd2 : ∃ d, (A.view.stateOs s0).fs.fds 2#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioOutFd, rfl, rfl, rfl⟩) :
    ProcessRunsTo M M.defaultProg s0 onExit oom :=
  stateBaseWorldAt_adequacy A .gib64 hrun hpc hva hexec hsig hstd hfd1 hfd2

theorem stateBaseWorldAt_adequacy_or_stop (A : LinuxModelArch M Regs DivW) (g : VaGranularity)
    {onExit : ProcessOutcome → Prop} {onStop : M.State → Prop} {oom : M.State → Prop}
    {s0 : M.State} {entryPc : BitVec 64}
    (hrun : M.statusOf s0 = .Running)
    (hpc : A.statePc s0 = entryPc)
    (hva : UserVaMappedCore A.view.vaCfg.vaLimit (A.view.stateMem s0))
    (hexec : (stateBaseWorldAt (V := A.view) (DivW := DivW) g s0 ∗ₛ stopAllowed onStop) ⊢ₛ
      ExecAt A onExit entryPc)
    (hsig : SigStateInvCore (A.view.stateOs s0))
    (hstd : (A.view.stateOs s0).fs.stdioClosed = 0#3 := by rfl)
    (hfd1 : ∃ d, (A.view.stateOs s0).fs.fds 1#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioOutFd, rfl, rfl, rfl⟩)
    (hfd2 : ∃ d, (A.view.stateOs s0).fs.fds 2#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioOutFd, rfl, rfl, rfl⟩) :
    ProcessRunsTo M M.defaultProg s0 onExit oom ∨
      (∃ u, M.Steps M.defaultProg s0 u ∧ M.statusOf u = .Running ∧ onStop u) :=
  adequacy_processRunsTo_or_stop_raw_core A hrun hpc hva
    (machineRelPropCore_stateBaseFragAt A.view g s0 hstd hfd1 hfd2) hexec hsig

theorem stateBaseWorld_adequacy_or_stop (A : LinuxModelArch M Regs DivW)
    {onExit : ProcessOutcome → Prop} {onStop : M.State → Prop} {oom : M.State → Prop}
    {s0 : M.State} {entryPc : BitVec 64}
    (hrun : M.statusOf s0 = .Running)
    (hpc : A.statePc s0 = entryPc)
    (hva : UserVaMappedCore A.view.vaCfg.vaLimit (A.view.stateMem s0))
    (hexec : (stateBaseWorld (V := A.view) (DivW := DivW) s0 ∗ₛ stopAllowed onStop) ⊢ₛ
      ExecAt A onExit entryPc)
    (hsig : SigStateInvCore (A.view.stateOs s0))
    (hstd : (A.view.stateOs s0).fs.stdioClosed = 0#3 := by rfl)
    (hfd1 : ∃ d, (A.view.stateOs s0).fs.fds 1#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioOutFd, rfl, rfl, rfl⟩)
    (hfd2 : ∃ d, (A.view.stateOs s0).fs.fds 2#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioOutFd, rfl, rfl, rfl⟩) :
    ProcessRunsTo M M.defaultProg s0 onExit oom ∨
      (∃ u, M.Steps M.defaultProg s0 u ∧ M.statusOf u = .Running ∧ onStop u) :=
  stateBaseWorldAt_adequacy_or_stop A .gib64 hrun hpc hva hexec hsig hstd hfd1 hfd2

theorem stateBaseWorldAt_partial_adequacy (A : LinuxModelArch M Regs DivW) (g : VaGranularity)
    {onExit : ProcessOutcome → Prop} {onStop : M.State → Prop} {oom : M.State → Prop}
    {s0 : M.State} {entryPc : BitVec 64}
    (hrun : M.statusOf s0 = .Running)
    (hpc : A.statePc s0 = entryPc)
    (hva : UserVaMappedCore A.view.vaCfg.vaLimit (A.view.stateMem s0))
    (hexec : (stateBaseWorldAt (V := A.view) (DivW := DivW) g s0 ∗ₛ stopAllowed onStop) ⊢ₛ
      ExecAt A onExit entryPc)
    (hstop_part : ∀ u, M.statusOf u = .Running → onStop u →
      ProcessPartialRunsTo M M.defaultProg u onExit oom)
    (hsig : SigStateInvCore (A.view.stateOs s0))
    (hstd : (A.view.stateOs s0).fs.stdioClosed = 0#3 := by rfl)
    (hfd1 : ∃ d, (A.view.stateOs s0).fs.fds 1#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioOutFd, rfl, rfl, rfl⟩)
    (hfd2 : ∃ d, (A.view.stateOs s0).fs.fds 2#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioOutFd, rfl, rfl, rfl⟩) :
    ProcessPartialRunsTo M M.defaultProg s0 onExit oom :=
  adequacy_processPartialRunsTo_or_stop_raw_core A hrun hpc hva
    (machineRelPropCore_stateBaseFragAt A.view g s0 hstd hfd1 hfd2) hexec hstop_part hsig

theorem fullStateWorldInteractiveAt_adequacy_stop_cont (A : LinuxModelArch M Regs DivW)
    (g : VaGranularity) {onStop : M.State → Prop} {P : M.State → ProcessOutcome → Prop}
    {s0 : M.State} {entryPc : BitVec 64}
    (hrun : M.statusOf s0 = .Running)
    (hpc : A.statePc s0 = entryPc)
    (hva : UserVaMappedCore A.view.vaCfg.vaLimit (A.view.stateMem s0))
    (hfd0 : (A.view.stateOs s0).fs.fds 0#64 = some (stdioStdinFd 0))
    (hfd1 : (A.view.stateOs s0).fs.fds 1#64 = some stdioOutFd)
    (hfd2 : (A.view.stateOs s0).fs.fds 2#64 = some stdioOutFd)
    (hexec : (fullStateWorldInteractiveAt (V := A.view) (DivW := DivW) g s0 ∗ₛ stopAllowed onStop) ⊢ₛ
      ExecAt A (fun _ => False) entryPc)
    (hstop_step : ∀ u, M.statusOf u = .Running → onStop u →
      (∃ s', M.Step M.defaultProg u s') ∧
      (∀ s', M.Step M.defaultProg u s' → ∃ out, ProcessTerminatedOutcome M s' out ∧ P s' out))
    (hsig : SigStateInvCore (A.view.stateOs s0))
    (hpos : (A.view.stateOs s0).fs.stdinPos = 0 := by rfl)
    (hstd : (A.view.stateOs s0).fs.stdioClosed = 0#3 := by rfl) :
    ProcessRunsTo M M.defaultProg s0 (fun _ => True) (fun _ => False) ∧
      (∀ sf out, M.Steps M.defaultProg s0 sf → ProcessTerminatedOutcome M sf out → P sf out) :=
  (adequacy_safeRunOr_raw_core A hrun hpc hva
    (machineRelPropCore_fullStateInteractiveFragAt A.view g hfd0 hfd1 hfd2 hpos hstd)
    hexec hsig).to_processRunsTo_and_terminated A.opLaws hstop_step

theorem stateBaseWorld_partial_adequacy (A : LinuxModelArch M Regs DivW)
    {onExit : ProcessOutcome → Prop} {onStop : M.State → Prop} {oom : M.State → Prop}
    {s0 : M.State} {entryPc : BitVec 64}
    (hrun : M.statusOf s0 = .Running)
    (hpc : A.statePc s0 = entryPc)
    (hva : UserVaMappedCore A.view.vaCfg.vaLimit (A.view.stateMem s0))
    (hexec : (stateBaseWorld (V := A.view) (DivW := DivW) s0 ∗ₛ stopAllowed onStop) ⊢ₛ
      ExecAt A onExit entryPc)
    (hstop_part : ∀ u, M.statusOf u = .Running → onStop u →
      ProcessPartialRunsTo M M.defaultProg u onExit oom)
    (hsig : SigStateInvCore (A.view.stateOs s0))
    (hstd : (A.view.stateOs s0).fs.stdioClosed = 0#3 := by rfl)
    (hfd1 : ∃ d, (A.view.stateOs s0).fs.fds 1#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioOutFd, rfl, rfl, rfl⟩)
    (hfd2 : ∃ d, (A.view.stateOs s0).fs.fds 2#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioOutFd, rfl, rfl, rfl⟩) :
    ProcessPartialRunsTo M M.defaultProg s0 onExit oom :=
  stateBaseWorldAt_partial_adequacy A .gib64 hrun hpc hva hexec hstop_part hsig hstd hfd1 hfd2

theorem stateBaseWorldBrk_adequacy (A : LinuxModelArch M Regs DivW)
    {lo hi : Nat} {onExit : ProcessOutcome → Prop}
    {oom : M.State → Prop} {s0 : M.State} {entryPc : BitVec 64}
    (hrun : M.statusOf s0 = .Running)
    (hpc : A.statePc s0 = entryPc)
    (hva : UserVaMappedCore A.view.vaCfg.vaLimit (A.view.stateMem s0))
    (hlo : lo ≤ hi) (hhi : hi ≤ A.view.vaCfg.vaLimit)
    (hun : ∀ a : BitVec 64, lo ≤ a.toNat → a.toNat < hi → (A.view.stateMem s0).perm a = none)
    (hexec : stateBaseWorldBrk (V := A.view) (DivW := DivW) lo hi s0 ⊢ₛ ExecAt A onExit entryPc)
    (hsig : SigStateInvCore (A.view.stateOs s0))
    (hstd : (A.view.stateOs s0).fs.stdioClosed = 0#3 := by rfl)
    (hfd1 : ∃ d, (A.view.stateOs s0).fs.fds 1#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioOutFd, rfl, rfl, rfl⟩)
    (hfd2 : ∃ d, (A.view.stateOs s0).fs.fds 2#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioOutFd, rfl, rfl, rfl⟩) :
    ProcessRunsTo M M.defaultProg s0 onExit oom :=
  adequacy_processRunsTo_raw_core A hrun hpc hva
    (machineRelPropCore_stateBaseFragBrk A.view hlo hhi hun hstd hfd1 hfd2) hexec hsig

abbrev partialStop (M : Machine) (onExit : ProcessOutcome → Prop) : M.State → Prop :=
  fun u => ProcessPartialRunsTo M M.defaultProg u onExit (fun _ => False)

theorem partialStop_of_diverging (A : LinuxModelArch M Regs DivW)
    {onExit : ProcessOutcome → Prop} {u : M.State}
    (hdiv : ∀ sf, M.Steps M.defaultProg u sf → M.statusOf sf = .Running) :
    partialStop M onExit u := by
  intro sf _ htr
  refine ⟨trivial, ?_⟩
  have hrun : M.statusOf sf = .Running := hdiv sf (stepsTrace_to_steps_core A.opLaws htr)
  exact Or.inr (Or.inr ⟨hrun, A.step_exists_of_running hrun⟩)

theorem partialStop_to_processPartialRunsTo {onExit : ProcessOutcome → Prop}
    {oom : M.State → Prop} {u : M.State} (h : partialStop M onExit u) :
    ProcessPartialRunsTo M M.defaultProg u onExit oom := by
  intro sf tr htr
  refine ⟨trivial, ?_⟩
  rcases (h sf tr htr).2 with hterm | ⟨_, hf⟩ | hrun
  · exact Or.inl hterm
  · exact False.elim hf
  · exact Or.inr (Or.inr hrun)

theorem Reaches.partial_loop_here_partialStop {A : LinuxModelArch M Regs DivW}
    {onExit : ProcessOutcome → Prop}
    {pc_hdr pc_mid : BitVec 64}
    {Inv Mid : SepPropCore A.view DivW}
    {post : BitVec 64 → SepPropCore A.view DivW}
    (hne : pc_mid ≠ pc_hdr)
    (hMid : Reaches A onExit pc_hdr Inv (fun pc => (⌜pc = pc_mid⌝ₛ ∗ₛ Mid) ∨ₛ post pc))
    (hBack : Reaches A onExit pc_mid Mid (fun pc => (⌜pc = pc_hdr⌝ₛ ∗ₛ Inv) ∨ₛ post pc)) :
    Reaches A onExit pc_hdr (stopAllowed (partialStop M onExit) ∗ₛ Inv) post :=
  Reaches.partial_loop_here hne hMid hBack (fun _ _ h => h) (fun _ _ _ h => h)

theorem Reaches.partial_loop_multi {A : LinuxModelArch M Regs DivW}
    {onExit : ProcessOutcome → Prop}
    {pc_hdr : BitVec 64}
    {Inv : SepPropCore A.view DivW}
    {Mid post : BitVec 64 → SepPropCore A.view DivW}
    (hMid : Reaches A onExit pc_hdr (stopAllowed (partialStop M onExit) ∗ₛ Inv)
      (fun pc => (⌜pc ≠ pc_hdr⌝ₛ ∗ₛ Mid pc) ∨ₛ post pc))
    (hBack : ∀ pc_mid, pc_mid ≠ pc_hdr →
      Reaches A onExit pc_mid (stopAllowed (partialStop M onExit) ∗ₛ Mid pc_mid)
        (fun pc => (⌜pc = pc_hdr⌝ₛ ∗ₛ Inv) ∨ₛ post pc)) :
    Reaches A onExit pc_hdr (stopAllowed (partialStop M onExit) ∗ₛ Inv) post := by
  let S : SepPropCore A.view DivW := stopAllowed (partialStop M onExit)
  have hdup : (S ∗ₛ Inv) ⊢ₛ (S ∗ₛ (S ∗ₛ Inv)) :=
    Entails.of_eq (by rw [← sepConj_assoc, ← pers_dup S])
  refine Reaches.mono_pre hdup ?_
  refine Reaches.partial_loop_here_multi
    (Inv := S ∗ₛ Inv) (Mid := fun pc => S ∗ₛ Mid pc) ?_ ?_ (fun _ _ h => h) (fun _ _ _ h => h)
  · refine Reaches.mono_pre hdup ?_
    refine Reaches.mono_post (fun pc => ?_) (Reaches.frame_left S hMid)
    rw [sepOr_sepConj_right]
    refine sepOr_elim ?_ (Entails.trans (sepConj_elim_right _ _) (sepOr_intro_right _ _))
    refine Entails.trans ?_ (sepOr_intro_left _ _)
    rw [← sepConj_assoc, sepConj_comm S ⌜pc ≠ pc_hdr⌝ₛ, sepConj_assoc]
    exact Entails.rfl
  · intro pc_mid hne
    have hdupM : (S ∗ₛ Mid pc_mid) ⊢ₛ (S ∗ₛ (S ∗ₛ Mid pc_mid)) :=
      Entails.of_eq (by rw [← sepConj_assoc, ← pers_dup S])
    refine Reaches.mono_pre hdupM ?_
    refine Reaches.mono_post (fun pc => ?_) (Reaches.frame_left S (hBack pc_mid hne))
    rw [sepOr_sepConj_right]
    refine sepOr_elim ?_ (Entails.trans (sepConj_elim_right _ _) (sepOr_intro_right _ _))
    refine Entails.trans ?_ (sepOr_intro_left _ _)
    rw [← sepConj_assoc, sepConj_comm S ⌜pc = pc_hdr⌝ₛ, sepConj_assoc]
    exact Entails.rfl

theorem Reaches.partial_loop {A : LinuxModelArch M Regs DivW}
    {onExit : ProcessOutcome → Prop}
    {pc_hdr pc_mid : BitVec 64}
    {Inv Mid : SepPropCore A.view DivW}
    {post : BitVec 64 → SepPropCore A.view DivW}
    (hne : pc_mid ≠ pc_hdr)
    (hMid : Reaches A onExit pc_hdr (stopAllowed (partialStop M onExit) ∗ₛ Inv)
      (fun pc => (⌜pc = pc_mid⌝ₛ ∗ₛ Mid) ∨ₛ post pc))
    (hBack : Reaches A onExit pc_mid (stopAllowed (partialStop M onExit) ∗ₛ Mid)
      (fun pc => (⌜pc = pc_hdr⌝ₛ ∗ₛ Inv) ∨ₛ post pc)) :
    Reaches A onExit pc_hdr (stopAllowed (partialStop M onExit) ∗ₛ Inv) post := by
  refine Reaches.partial_loop_multi (Mid := fun pc => ⌜pc = pc_mid⌝ₛ ∗ₛ Mid) ?_ ?_
  · refine Reaches.mono_post (fun pc => ?_) hMid
    refine sepOr_elim ?_ (sepOr_intro_right _ _)
    refine pure_sepConj_elim_left fun hpc => ?_
    refine Entails.trans ?_ (sepOr_intro_left _ _)
    exact pure_sepConj_intro_left (hpc ▸ hne) (pure_sepConj_intro_left hpc Entails.rfl)
  · intro pc' _
    refine Reaches.mono_pre
      (Entails.of_eq (by rw [← sepConj_assoc, sepConj_comm (stopAllowed _) _, sepConj_assoc])) ?_
    refine Reaches.pure_left fun hpc => ?_
    subst hpc
    exact hBack

/-! ## 8. Sealed Ground Partial-Heap Bridge -/

section GroundBridge

variable {State : Type} {V : LinuxCpuView State Regs}

def GroundHoldsExact (h : GroundHeap) (P : SepPropCore V DivW) : Prop :=
  GroundHoldsExactCore V DivW h P.toU

def GroundHoldsAt (s : State) (h : GroundHeap) (P : SepPropCore V DivW) : Prop :=
  GroundHoldsAtRawCore V DivW s h P.toU

namespace GroundHoldsExact

theorem ghostValid {h : GroundHeap} {P : SepPropCore V DivW} (hp : GroundHoldsExact h P) :
    h.GhostValid := GroundHoldsExactCore.ghostValid hp

theorem entails {h : GroundHeap} {P Q : SepPropCore V DivW}
    (hent : P ⊢ₛ Q) (hp : GroundHoldsExact h P) : GroundHoldsExact h Q :=
  GroundHoldsExactCore.entails hent hp

theorem emp : GroundHoldsExact GroundHeap.empty (CoreGeneric.emp (V := V) (DivW := DivW)) :=
  GroundHoldsExactCore.emp V DivW

theorem pure {φ : Prop} (hφ : φ) :
    GroundHoldsExact GroundHeap.empty (⌜φ⌝ₛ : SepPropCore V DivW) :=
  GroundHoldsExactCore.pure V DivW hφ

theorem sep {h1 h2 : GroundHeap} {P1 P2 : SepPropCore V DivW}
    (hd : h1.Disjoint h2) (hp1 : GroundHoldsExact h1 P1) (hp2 : GroundHoldsExact h2 P2) :
    GroundHoldsExact (h1.union h2) (P1 ∗ₛ P2) :=
  GroundHoldsExactCore.sep hd hp1 hp2

theorem exists_intro {α : Sort _} {h : GroundHeap} {Φ : α → SepPropCore V DivW}
    (x : α) (hp : GroundHoldsExact h (Φ x)) :
    GroundHoldsExact h (∃ₛ y, Φ y) :=
  GroundHoldsExactCore.exists_intro x hp

theorem or_intro_left {h : GroundHeap} {P Q : SepPropCore V DivW}
    (hp : GroundHoldsExact h P) : GroundHoldsExact h (P ∨ₛ Q) :=
  GroundHoldsExactCore.or_intro_left hp

theorem or_intro_right {h : GroundHeap} {P Q : SepPropCore V DivW}
    (hq : GroundHoldsExact h Q) : GroundHoldsExact h (P ∨ₛ Q) :=
  GroundHoldsExactCore.or_intro_right hq

theorem to_holdsAt {s : State} {h : GroundHeap} {P : SepPropCore V DivW}
    (hva : UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s))
    (hsig : SigStateInvCore (V.stateOs s))
    (hm : h.Matches (V.stateMem s))
    (hp : GroundHoldsExact h P) :
    GroundHoldsAt s h P :=
  GroundHoldsExactCore.to_holdsAt hva hsig hm hp

theorem sep_holdsAt {s : State} {h1 h2 : GroundHeap} {P1 P2 : SepPropCore V DivW}
    (hd : h1.Disjoint h2) (hm1 : h1.Matches (V.stateMem s))
    (hp1 : GroundHoldsExact h1 P1) (hp2 : GroundHoldsAt s h2 P2) :
    GroundHoldsAt s (h1.union h2) (P1 ∗ₛ P2) :=
  GroundHoldsExactCore.sep_holdsAt hd hm1 hp1 hp2

theorem ptsTo_full (addr : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length ≤ 2 ^ 64) :
    GroundHoldsExact
      { phys := fun a => if h : (a - addr).toNat < bs.length then some (.rw (bs[(a - addr).toNat]'h)) else none }
      (ptsTo (V := V) (DivW := DivW) addr .full bs) := by
  unfold GroundHoldsExact
  simp only [ptsTo_toU, dfracToIris_full]
  have hv : ({ phys := fun a => if h : (a - addr).toNat < bs.length then some (.rw (bs[(a - addr).toNat]'h)) else none } : GroundHeap).GhostValid :=
    GroundHeap.empty_ghostValid
  have heq : groundWorldCore V DivW
      { phys := fun a => if h : (a - addr).toNat < bs.length then some (.rw (bs[(a - addr).toNat]'h)) else none } hv =
      machineFragWorldCore V DivW (fragPtsToCore addr (.own 1) bs) :=
    Prod.ext (congrArg Iris.View.Frag (groundPhysFragCore_fragPtsTo_full addr bs hlen))
      (Prod.ext rfl groundGhostUR_empty)
  have hown := GroundHoldsExactCore.ownM V DivW hv
  rwa [heq] at hown

theorem ptsTo_discarded (addr : BitVec 64) (bs : List (BitVec 8)) (hlen : bs.length ≤ 2 ^ 64) :
    GroundHoldsExact
      { phys := fun a => if h : (a - addr).toNat < bs.length then some (.ro (bs[(a - addr).toNat]'h)) else none }
      (ptsTo (V := V) (DivW := DivW) addr .discarded bs) := by
  unfold GroundHoldsExact
  simp only [ptsTo_toU, dfracToIris_discarded]
  have hv : ({ phys := fun a => if h : (a - addr).toNat < bs.length then some (.ro (bs[(a - addr).toNat]'h)) else none } : GroundHeap).GhostValid :=
    GroundHeap.empty_ghostValid
  have heq : groundWorldCore V DivW
      { phys := fun a => if h : (a - addr).toNat < bs.length then some (.ro (bs[(a - addr).toNat]'h)) else none } hv =
      machineFragWorldCore V DivW (fragPtsToCore addr .discard bs) :=
    Prod.ext (congrArg Iris.View.Frag (groundPhysFragCore_fragPtsTo_discarded addr bs hlen))
      (Prod.ext rfl groundGhostUR_empty)
  have hown := GroundHoldsExactCore.ownM V DivW hv
  rwa [heq] at hown

theorem protNoneRange (addr : BitVec 64) (len : Nat) (hlen : len ≤ 2 ^ 64) :
    GroundHoldsExact
      { phys := fun a => if (a - addr).toNat < len then some .protNone else none }
      (CoreGeneric.protNoneRange (V := V) (DivW := DivW) addr len) := by
  unfold GroundHoldsExact
  simp only [protNoneRange_toU]
  have hv : ({ phys := fun a => if (a - addr).toNat < len then some .protNone else none } : GroundHeap).GhostValid :=
    GroundHeap.empty_ghostValid
  have heq : groundWorldCore V DivW
      { phys := fun a => if (a - addr).toNat < len then some .protNone else none } hv =
      machineFragWorldCore V DivW (fragProtNoneCore addr len) :=
    Prod.ext (congrArg Iris.View.Frag (groundPhysFragCore_fragProtNone addr len hlen))
      (Prod.ext rfl groundGhostUR_empty)
  have hown := GroundHoldsExactCore.ownM V DivW hv
  rwa [heq] at hown

theorem ptsToLazyFree (addr : BitVec 64) (len : Nat) (hlen : len ≤ 2 ^ 64) :
    GroundHoldsExact
      { phys := fun a => if (a - addr).toNat < len then some .lazy else none }
      (CoreGeneric.ptsToLazyFree (V := V) (DivW := DivW) addr len) := by
  unfold GroundHoldsExact
  simp only [ptsToLazyFree_toU]
  have hv : ({ phys := fun a => if (a - addr).toNat < len then some .lazy else none } : GroundHeap).GhostValid :=
    GroundHeap.empty_ghostValid
  have heq : groundWorldCore V DivW
      { phys := fun a => if (a - addr).toNat < len then some .lazy else none } hv =
      machineFragWorldCore V DivW (fragLazyFreeCore addr len) :=
    Prod.ext (congrArg Iris.View.Frag (groundPhysFragCore_fragLazyFree addr len hlen))
      (Prod.ext rfl groundGhostUR_empty)
  have hown := GroundHoldsExactCore.ownM V DivW hv
  rwa [heq] at hown

theorem ghostNatMapFrag_full (γ : GName) (k : Nat) (bs : List (BitVec 8)) :
    GroundHoldsExact
      { frag := fun γ' k' => if γ' = γ ∧ k' = k then some bs else none }
      (CoreGeneric.ghostNatMapFrag (V := V) (DivW := DivW) γ k .full bs) := by
  unfold GroundHoldsExact
  simp only [ghostNatMapFrag_toU, dfracToIris_full]
  let h : GroundHeap := { frag := fun γ' k' => if γ' = γ ∧ k' = k then some bs else none }
  have hv : h.GhostValid :=
    ⟨⟨γ + 1, fun γ' hγ' => ⟨rfl, fun k' => by simp [h]; omega⟩⟩,
     fun γ' => ⟨k + 1, fun k' hk' => by simp [h]; omega⟩,
     fun _ _ _ _ ha => nomatch ha⟩
  have heq : groundWorldCore V DivW h hv =
      ghostWorldCore V DivW (ghostSingleton .authNatMap γ
        (Iris.View.Frag (Iris.GenMap.singleton k ((.own 1 : Iris.DFrac), Iris.toAgree ⟨bs⟩)))) :=
    Prod.ext (congrArg Iris.View.Frag groundPhysFragCore_empty)
      (Prod.ext rfl (groundGhostUR_singletonFrag γ k bs))
  have hown := GroundHoldsExactCore.ownM V DivW hv
  rwa [heq] at hown

theorem ghostNatMapAuth (γ : GName) (m : Nat → Option (List (BitVec 8))) :
    GroundHoldsExact
      { auth := fun γ' => if γ' = γ then some m else none }
      (CoreGeneric.ghostNatMapAuth (V := V) (DivW := DivW) γ m) := by
  unfold GroundHoldsExact
  simp only [ghostNatMapAuth_toU]
  let h : GroundHeap := { auth := fun γ' => if γ' = γ then some m else none }
  have hv : h.GhostValid :=
    ⟨⟨γ + 1, fun γ' hγ' => ⟨by simp [h]; omega, fun _ => rfl⟩⟩,
     fun _ => ⟨0, fun _ _ => rfl⟩,
     fun _ _ _ _ _ hf => nomatch hf⟩
  have heq : groundWorldCore V DivW h hv =
      ghostWorldCore V DivW (ghostSingleton .authNatMap γ (Iris.View.Auth (.own 1) ⟨m⟩)) :=
    Prod.ext (congrArg Iris.View.Frag groundPhysFragCore_empty)
      (Prod.ext rfl (groundGhostUR_singletonAuth γ m))
  have hown := GroundHoldsExactCore.ownM V DivW hv
  rwa [heq] at hown

end GroundHoldsExact

namespace GroundHoldsAt

theorem matches_mem {s : State} {h : GroundHeap} {P : SepPropCore V DivW}
    (hp : GroundHoldsAt s h P) :
    h.Matches (V.stateMem s) := GroundHoldsAtRawCore.matches_mem hp

theorem entails {s : State} {h : GroundHeap} {P Q : SepPropCore V DivW}
    (hent : P ⊢ₛ Q) (hp : GroundHoldsAt s h P) : GroundHoldsAt s h Q :=
  GroundHoldsAtRawCore.entails hent hp

theorem exists_elim {α : Sort _} {s : State} {h : GroundHeap} {Φ : α → SepPropCore V DivW}
    (hp : GroundHoldsAt s h (∃ₛ x, Φ x)) :
    ∃ x : α, GroundHoldsAt s h (Φ x) :=
  GroundHoldsAtRawCore.exists_elim hp

theorem or_elim {s : State} {h : GroundHeap} {P Q : SepPropCore V DivW}
    (hp : GroundHoldsAt s h (P ∨ₛ Q)) :
    GroundHoldsAt s h P ∨ GroundHoldsAt s h Q :=
  GroundHoldsAtRawCore.or_elim hp

theorem pure_elim {s : State} {h : GroundHeap} {φ : Prop}
    (hp : GroundHoldsAt s h (⌜φ⌝ₛ : SepPropCore V DivW)) : φ :=
  GroundHoldsAtRawCore.pure_elim hp

theorem pure_sep_elim {s : State} {h : GroundHeap} {φ : Prop} {P : SepPropCore V DivW}
    (hp : GroundHoldsAt s h (⌜φ⌝ₛ ∗ₛ P)) : φ ∧ GroundHoldsAt s h P :=
  GroundHoldsAtRawCore.pure_sep_elim hp

theorem peel_ptsTo_full {s : State} {h : GroundHeap} {addr : BitVec 64} {bs : List (BitVec 8)}
    {P2 : SepPropCore V DivW}
    (hp : GroundHoldsAt s h (ptsTo addr .full bs ∗ₛ P2)) :
    let h1 : GroundHeap :=
      { phys := fun a => if h : (a - addr).toNat < bs.length then some (.rw (bs[(a - addr).toNat]'h)) else none }
    bs.length ≤ 2 ^ 64 ∧ ∃ h2, h1.Disjoint h2 ∧ (h1.union h2).Sub h ∧ GroundHoldsAt s h2 P2 := by
  intro h1
  unfold GroundHoldsAt at hp ⊢
  simp only [sepConj_toU, ptsTo_toU, dfracToIris_full] at hp
  have hlen : bs.length ≤ 2 ^ 64 := GroundHoldsAtRawCore.fragPtsTo_len_le hp
  have hv1 : h1.GhostValid := GroundHeap.empty_ghostValid
  have heq : machineFragWorldCore V DivW (fragPtsToCore addr (.own 1) bs) = groundWorldCore V DivW h1 hv1 :=
    Prod.ext (congrArg Iris.View.Frag (groundPhysFragCore_fragPtsTo_full addr bs hlen).symm)
      (Prod.ext rfl groundGhostUR_empty.symm)
  change GroundHoldsAtRawCore V DivW s h
    (Iris.BI.BIBase.sep (UPred.ownM (machineFragWorldCore V DivW (fragPtsToCore addr (.own 1) bs))) P2.toU) at hp
  rw [heq] at hp
  exact ⟨hlen, GroundHoldsAtRawCore.peel_ownM hp⟩

theorem peel_ptsTo_discarded {s : State} {h : GroundHeap} {addr : BitVec 64} {bs : List (BitVec 8)}
    {P2 : SepPropCore V DivW}
    (hp : GroundHoldsAt s h (ptsTo addr .discarded bs ∗ₛ P2)) :
    let h1 : GroundHeap :=
      { phys := fun a => if h : (a - addr).toNat < bs.length then some (.ro (bs[(a - addr).toNat]'h)) else none }
    bs.length ≤ 2 ^ 64 ∧ ∃ h2, h1.Disjoint h2 ∧ (h1.union h2).Sub h ∧ GroundHoldsAt s h2 P2 := by
  intro h1
  unfold GroundHoldsAt at hp ⊢
  simp only [sepConj_toU, ptsTo_toU, dfracToIris_discarded] at hp
  have hlen : bs.length ≤ 2 ^ 64 := GroundHoldsAtRawCore.fragPtsTo_len_le hp
  have hv1 : h1.GhostValid := GroundHeap.empty_ghostValid
  have heq : machineFragWorldCore V DivW (fragPtsToCore addr .discard bs) = groundWorldCore V DivW h1 hv1 :=
    Prod.ext (congrArg Iris.View.Frag (groundPhysFragCore_fragPtsTo_discarded addr bs hlen).symm)
      (Prod.ext rfl groundGhostUR_empty.symm)
  change GroundHoldsAtRawCore V DivW s h
    (Iris.BI.BIBase.sep (UPred.ownM (machineFragWorldCore V DivW (fragPtsToCore addr .discard bs))) P2.toU) at hp
  rw [heq] at hp
  exact ⟨hlen, GroundHoldsAtRawCore.peel_ownM hp⟩

theorem peel_ptsToUninit {s : State} {h : GroundHeap} {addr : BitVec 64} {len : Nat}
    {P2 : SepPropCore V DivW}
    (hp : GroundHoldsAt s h (ptsToUninit addr len ∗ₛ P2)) :
    let h1 : GroundHeap :=
      { phys := fun a => if (a - addr).toNat < len then some (.rw ((V.stateMem s).read8 a)) else none }
    len ≤ 2 ^ 64 ∧ ∃ h2, h1.Disjoint h2 ∧ (h1.union h2).Sub h ∧ GroundHoldsAt s h2 P2 := by
  unfold GroundHoldsAt at hp ⊢
  simp only [sepConj_toU, ptsToUninit_toU] at hp
  have hlen : len ≤ 2 ^ 64 := GroundHoldsAtRawCore.fragPtsToUninit_len_le hp
  exact ⟨hlen, GroundHoldsAtRawCore.peel_fragPtsToUninit hlen hp⟩

theorem peel_protNoneRange {s : State} {h : GroundHeap} {addr : BitVec 64} {len : Nat}
    {P2 : SepPropCore V DivW}
    (hp : GroundHoldsAt s h (protNoneRange addr len ∗ₛ P2)) :
    let h1 : GroundHeap :=
      { phys := fun a => if (a - addr).toNat < len then some .protNone else none }
    len ≤ 2 ^ 64 ∧ ∃ h2, h1.Disjoint h2 ∧ (h1.union h2).Sub h ∧ GroundHoldsAt s h2 P2 := by
  intro h1
  unfold GroundHoldsAt at hp ⊢
  simp only [sepConj_toU, protNoneRange_toU] at hp
  have hlen : len ≤ 2 ^ 64 := GroundHoldsAtRawCore.fragProtNone_len_le hp
  have hv1 : h1.GhostValid := GroundHeap.empty_ghostValid
  have heq : machineFragWorldCore V DivW (fragProtNoneCore addr len) = groundWorldCore V DivW h1 hv1 :=
    Prod.ext (congrArg Iris.View.Frag (groundPhysFragCore_fragProtNone addr len hlen).symm)
      (Prod.ext rfl groundGhostUR_empty.symm)
  change GroundHoldsAtRawCore V DivW s h
    (Iris.BI.BIBase.sep (UPred.ownM (machineFragWorldCore V DivW (fragProtNoneCore addr len))) P2.toU) at hp
  rw [heq] at hp
  exact ⟨hlen, GroundHoldsAtRawCore.peel_ownM hp⟩

theorem peel_ptsToLazyFree {s : State} {h : GroundHeap} {addr : BitVec 64} {len : Nat}
    {P2 : SepPropCore V DivW}
    (hp : GroundHoldsAt s h (ptsToLazyFree addr len ∗ₛ P2)) :
    let h1 : GroundHeap :=
      { phys := fun a => if (a - addr).toNat < len then some .lazy else none }
    len ≤ 2 ^ 64 ∧ ∃ h2, h1.Disjoint h2 ∧ (h1.union h2).Sub h ∧ GroundHoldsAt s h2 P2 := by
  intro h1
  unfold GroundHoldsAt at hp ⊢
  simp only [sepConj_toU, ptsToLazyFree_toU] at hp
  have hlen : len ≤ 2 ^ 64 := GroundHoldsAtRawCore.fragLazyFree_len_le hp
  have hv1 : h1.GhostValid := GroundHeap.empty_ghostValid
  have heq : machineFragWorldCore V DivW (fragLazyFreeCore addr len) = groundWorldCore V DivW h1 hv1 :=
    Prod.ext (congrArg Iris.View.Frag (groundPhysFragCore_fragLazyFree addr len hlen).symm)
      (Prod.ext rfl groundGhostUR_empty.symm)
  change GroundHoldsAtRawCore V DivW s h
    (Iris.BI.BIBase.sep (UPred.ownM (machineFragWorldCore V DivW (fragLazyFreeCore addr len))) P2.toU) at hp
  rw [heq] at hp
  exact ⟨hlen, GroundHoldsAtRawCore.peel_ownM hp⟩

theorem peel_ghostNatMapFrag_full {s : State} {h : GroundHeap} {γ : GName} {k : Nat}
    {bs : List (BitVec 8)} {P2 : SepPropCore V DivW}
    (hp : GroundHoldsAt s h (ghostNatMapFrag γ k .full bs ∗ₛ P2)) :
    let h1 : GroundHeap := { frag := fun γ' k' => if γ' = γ ∧ k' = k then some bs else none }
    ∃ h2, h1.Disjoint h2 ∧ (h1.union h2).Sub h ∧ GroundHoldsAt s h2 P2 := by
  intro h1
  unfold GroundHoldsAt at hp ⊢
  simp only [sepConj_toU, ghostNatMapFrag_toU, dfracToIris_full] at hp
  have hv1 : h1.GhostValid :=
    ⟨⟨γ + 1, fun γ' hγ' => ⟨rfl, fun k' => by simp [h1]; omega⟩⟩,
     fun γ' => ⟨k + 1, fun k' hk' => by simp [h1]; omega⟩,
     fun _ _ _ _ ha => nomatch ha⟩
  have heq : ghostWorldCore V DivW (ghostSingleton .authNatMap γ
      (Iris.View.Frag (Iris.GenMap.singleton k ((.own 1 : Iris.DFrac), Iris.toAgree ⟨bs⟩)))) =
      groundWorldCore V DivW h1 hv1 :=
    Prod.ext (congrArg Iris.View.Frag groundPhysFragCore_empty.symm)
      (Prod.ext rfl (groundGhostUR_singletonFrag γ k bs).symm)
  change GroundHoldsAtRawCore V DivW s h (Iris.BI.BIBase.sep (UPred.ownM _) P2.toU) at hp
  rw [heq] at hp
  exact GroundHoldsAtRawCore.peel_ownM hp

theorem of_stateBaseWorldAt_bupd (g : VaGranularity) {s0 : State} {rb : Regs}
    {P : SepPropCore V DivW} [hns : SepNoStop P]
    (hva : UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s0))
    (hsig : SigStateInvCore (V.stateOs s0))
    (hupd : stateBaseWorldAt (V := V) (DivW := DivW) g s0 ⊢ₛ |==>ₛ (regsOwn rb ∗ₛ P))
    (hstd : (V.stateOs s0).fs.stdioClosed = 0#3 := by rfl)
    (hfd1 : ∃ d, (V.stateOs s0).fs.fds 1#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioOutFd, rfl, rfl, rfl⟩)
    (hfd2 : ∃ d, (V.stateOs s0).fs.fds 2#64 = some d ∧ d.kind = .stdio ∧ d.accMode.canWrite = true := by
      exact ⟨stdioOutFd, rfl, rfl, rfl⟩) :
    rb = V.stateRegs s0 ∧ ∃ h, h.Matches (V.stateMem s0) ∧ GroundHoldsAt s0 h P :=
  GroundHoldsAtRawCore.of_frag_bupd hns.noStop hva hsig
    (machineRelPropCore_stateBaseFragAt V g s0 hstd hfd1 hfd2) hupd

theorem of_memPool_bupd {s0 : State} {dom : BitVec 64 → Bool}
    {P : SepPropCore V DivW} [hns : SepNoStop P]
    (hva : UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s0))
    (hsig : SigStateInvCore (V.stateOs s0))
    (hupd : memPool (V := V) (DivW := DivW) (V.stateMem s0) dom ⊢ₛ |==>ₛ P) :
    ∃ h, h.Matches (V.stateMem s0) ∧ GroundHoldsAt s0 h P := by
  have hupd' : (regsOwn (V.stateRegs s0) ∗ₛ memPool (V.stateMem s0) dom) ⊢ₛ
      |==>ₛ (regsOwn (V.stateRegs s0) ∗ₛ P) :=
    Entails.trans (sepConj_mono (Entails.refl _) hupd) (bupd_frame_l _ _)
  unfold GroundHoldsAt
  have hrel_all : MachineRelPropCore V s0 (memPoolFragCore (V.stateMem s0) (fun _ => true)) := by
    refine ⟨trivial, trivial,
      fun a c hc => memPoolFragCore_dataCellRel (V.stateMem s0) a c hc,
      fun a ag hag => memPoolFragCore_codeMem_rel (V.stateMem s0) a ag hag,
      ?_, trivial, Nat.zero_le _, ?_, Nat.zero_le _,
      trivial, trivial, trivial, trivial, ?_, trivial, trivial, ?_,
      trivial, trivial, (fun _ h => nomatch h)⟩
    · intro _ _ h; cases h
    · intro _ _ h; cases h
    · exact ⟨.gib64, fun g' _ => by cases g' <;> exact VaPool.empty_unit,
        Or.inl VaPool.empty_unit⟩
    · intro _ h; cases h
  have hrel_dom : MachineRelPropCore V s0 (memPoolFragCore (V.stateMem s0) dom) := by
    have hcarve := memPoolFragCore_carve (Regs := Regs) (V.stateMem s0) (dom := fun _ => true)
      (sub := dom) (fun _ _ => rfl)
    exact machineRelPropCore_mono V (hcarve ▸ hrel_all) ⟨_, rfl⟩
  have hrel_regs : MachineRelPropCore V s0
      (fragRegsCore (V.stateRegs s0) • memPoolFragCore (V.stateMem s0) dom) :=
    machineRelPropCore_op_regs V rfl hrel_dom
  have hupdRaw : ownFragCore V DivW (fragRegsCore (V.stateRegs s0) • memPoolFragCore (V.stateMem s0) dom) ⊢
      |==> iprop(ownFragCore V DivW (fragRegsCore (V.stateRegs s0)) ∗ P.toU) := by
    rw [ownFragCore_op]
    exact hupd'
  exact (GroundHoldsAtRawCore.of_frag_bupd hns.noStop hva hsig hrel_regs hupdRaw).2

theorem codeAt_sound {s : State} {h : GroundHeap} {addr : BitVec 64} {bs : List (BitVec 8)}
    (hp : GroundHoldsAt s h (codeAt (V := V) (DivW := DivW) addr bs)) :
    bs.length ≤ 2 ^ 64 ∧
    ∀ i (hi : i < bs.length),
      (V.stateMem s).perm (addr + BitVec.ofNat 64 i) = some Perm.rx ∧
      (V.stateMem s).isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      (V.stateMem s).read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi :=
  GroundHoldsAtRawCore.codeAt_sound hp

theorem ptsTo_discarded_sound {s : State} {h : GroundHeap} {addr : BitVec 64} {bs : List (BitVec 8)}
    (hp : GroundHoldsAt s h (ptsTo (V := V) (DivW := DivW) addr .discarded bs)) :
    bs.length ≤ 2 ^ 64 ∧
    ∀ i (hi : i < bs.length),
      ((V.stateMem s).perm (addr + BitVec.ofNat 64 i)).r = true ∧
      (V.stateMem s).isLazyFree (addr + BitVec.ofNat 64 i) = false ∧
      (V.stateMem s).read8 (addr + BitVec.ofNat 64 i) = bs[i]'hi :=
  GroundHoldsAtRawCore.ptsTo_discarded_sound hp

theorem tpidrOwn_sound {s : State} {h : GroundHeap} {dq : Dfrac} {tp : BitVec 64}
    (hp : GroundHoldsAt s h (tpidrOwn (V := V) (DivW := DivW) dq tp)) :
    V.stateTpidr s = tp :=
  GroundHoldsAtRawCore.tpidrOwn_sound hp

theorem tpidrOwn_full_holdsAt {s : State}
    (hva : UserVaMappedCore V.vaCfg.vaLimit (V.stateMem s))
    (hsig : SigStateInvCore (V.stateOs s)) :
    GroundHoldsAt s GroundHeap.empty (tpidrOwn (V := V) (DivW := DivW) .full (V.stateTpidr s)) := by
  unfold GroundHoldsAt
  simp only [tpidrOwn_toU, dfracToIris_full]
  exact GroundHoldsAtRawCore.tpidrOwn_full_holdsAt V DivW hva hsig

end GroundHoldsAt

end GroundBridge

theorem Reaches.ground_adequacy_safeRunOr {A : LinuxModelArch M Regs DivW}
    {s0 : M.State} {entryPc : BitVec 64}
    {h_pre h_frame : GroundHeap} {frozenDom : BitVec 64 → Bool}
    {ctx P_pre : SepPropCore A.view DivW}
    {P_reg : BitVec 64 → Regs → Prop}
    {R_post : BitVec 64 → Regs → SepPropCore A.view DivW}
    [hns : ∀ pc' rb', SepNoStop (R_post pc' rb')]
    (hstat : A.view.stateStatus = M.statusOf := by rfl)
    (hrun : M.statusOf s0 = .Running)
    (hpc : A.statePc s0 = entryPc)
    (hva : UserVaMappedCore A.view.vaCfg.vaLimit (A.view.stateMem s0))
    (hsig : SigStateInvCore (A.view.stateOs s0))
    (hd : h_pre.Disjoint h_frame)
    (hm : (h_pre.union h_frame).Matches (A.view.stateMem s0))
    (hfrozen : ∀ a, frozenDom a = true →
      ((A.view.stateMem s0).perm a = some Perm.rx ∨ (A.view.stateMem s0).perm a = some Perm.ro) ∧
      (A.view.stateMem s0).isLazyFree a = false)
    (hctx : memPool (A.view.stateMem s0) frozenDom ⊢ₛ |==>ₛ ctx)
    (hpre : GroundHoldsAt s0 h_pre P_pre)
    (hreaches :
      Reaches A (fun _ => False) entryPc
        (ctx ∗ₛ regsOwn (A.view.stateRegs s0) ∗ₛ P_pre)
        (fun pc' => ∃ₛ rb', ⌜P_reg pc' rb'⌝ₛ ∗ₛ regsOwn rb' ∗ₛ R_post pc' rb')) :
    SafeRunOrCore M.statusOf M.osOf (M.Step M.defaultProg) (fun _ => False)
      (fun sf =>
        ∃ h_post : GroundHeap,
          P_reg (A.statePc sf) (A.view.stateRegs sf) ∧
          h_post.Disjoint h_frame ∧
          (h_post.union h_frame).Matches (A.view.stateMem sf) ∧
          GroundHoldsAt sf h_post (R_post (A.statePc sf) (A.view.stateRegs sf))) s0 := by
  have hm_frame : h_frame.Matches (A.view.stateMem s0) := GroundHeap.matches_union_right hd hm
  let onStop : M.State → Prop := fun sf =>
    ∃ h_post : GroundHeap,
      P_reg (A.statePc sf) (A.view.stateRegs sf) ∧
      h_post.Disjoint h_frame ∧
      (h_post.union h_frame).Matches (A.view.stateMem sf) ∧
      GroundHoldsAtRawCore A.view DivW sf h_post (R_post (A.statePc sf) (A.view.stateRegs sf)).toU
  let frameW : Iris.UPred (WorldURCore A.view DivW) :=
    UPred.ownM (groundWorldCore A.view DivW h_frame hm_frame.2)
  let postU : BitVec 64 → Iris.UPred (WorldURCore A.view DivW) := fun pc' =>
    Iris.BI.BIBase.exists fun rb' =>
      Iris.BI.BIBase.sep (Iris.BI.BIBase.pure (P_reg pc' rb'))
        (Iris.BI.BIBase.sep (ownFragCore A.view DivW (fragRegsCore rb')) (R_post pc' rb').toU)
  have hcont :
      Iris.BI.Entails
        (Iris.BI.BIBase.sep (ownFragCore A.view DivW fragStrictModeCore)
          (Iris.BI.BIBase.sep (ownStopAllowedCore A.view DivW onStop) frameW))
        (Iris.BI.BIBase.forall fun pc' =>
          Iris.BI.BIBase.wand (postU pc') (ExecAtRawCore A (fun _ => False) pc')) := by
    refine Iris.BI.forall_intro fun pc' => Iris.BI.wand_intro ?_
    unfold ExecAtRawCore
    apply Iris.BI.and_intro
    · unfold ExecAtStrictRawCore
      refine Iris.BI.forall_intro fun box => Iris.BI.forall_intro fun horizon =>
        Iris.BI.forall_intro fun tr =>
        Iris.BI.forall_intro fun sf => Iris.BI.wand_intro (Iris.BI.wand_intro ?_)
      have hdrop :
          iprop((((ownFragCore A.view DivW fragStrictModeCore ∗
              (ownStopAllowedCore A.view DivW onStop ∗ frameW)) ∗ postU pc') ∗
            ⌜M.statusOf sf = .Running ∧ A.statePc sf = pc' ∧ tr.getLast? = some sf⌝) ∗
            StateInterpTraceHCore A.view DivW box.val horizon tr sf) ⊢
          iprop((((ownStopAllowedCore A.view DivW onStop ∗ frameW) ∗ postU pc') ∗
            ⌜M.statusOf sf = .Running ∧ A.statePc sf = pc' ∧ tr.getLast? = some sf⌝) ∗
            StateInterpTraceHCore A.view DivW box.val horizon tr sf) :=
        Iris.BI.sep_mono (Iris.BI.sep_mono (Iris.BI.sep_mono Iris.BI.sep_elim_right .rfl) .rfl) .rfl
      have hextr := ground_continuation_extract_core A.view DivW A.statePc
        (h_frame := h_frame) (hm_frame_ghost := hm_frame.2)
        (P_reg := P_reg) (R_post := fun p r => (R_post p r).toU)
        (fun p r => (hns p r).noStop) (pc' := pc') (box := box) (horizon := horizon) (tr := tr) (sf := sf)
      rw [hstat] at hextr
      refine ((hdrop.trans hextr).trans ?_).trans Iris.BIUpdate.intro
      exact Iris.BI.pure_elim' fun ⟨hsf_run, hbox⟩ =>
        Iris.BI.pure_intro (SafeRunTraceCore.stop hsf_run (Or.inl hbox))
    · apply Iris.BI.and_intro
      · unfold ExecAtOomRawCore
        refine Iris.BI.forall_intro fun oomBox => Iris.BI.forall_intro fun sf =>
          Iris.BI.wand_intro (Iris.BI.wand_intro (Iris.BI.wand_intro ?_))
        have hcontra :
            iprop(((((ownFragCore A.view DivW fragStrictModeCore ∗
                (ownStopAllowedCore A.view DivW onStop ∗ frameW)) ∗ postU pc') ∗
              ⌜M.statusOf sf = .Running ∧ A.statePc sf = pc'⌝) ∗
              StateInterpOomCore A.view DivW true sf) ∗ StopTraceInterpOomCore A.view DivW oomBox.val) ⊢
            iprop(StateInterpOomCore A.view DivW true sf ∗ ownFragCore A.view DivW fragStrictModeCore) := by
          refine Iris.BI.sep_elim_left.trans (Iris.BI.sep_symm.trans (Iris.BI.sep_mono .rfl ?_))
          exact Iris.BI.sep_elim_left.trans (Iris.BI.sep_elim_left.trans Iris.BI.sep_elim_left)
        exact (hcontra.trans (stateInterpOomCore_true_strictMode_false A.view DivW sf)).trans
          (Iris.BI.pure_elim' False.elim)
      · unfold ExecAtOomPartialRawCore StateInterpTraceHOomCore
        refine Iris.BI.forall_intro fun box => Iris.BI.forall_intro fun horizon =>
          Iris.BI.forall_intro fun tr => Iris.BI.forall_intro fun sf =>
          Iris.BI.wand_intro (Iris.BI.wand_intro ?_)
        have hcontra :
            iprop((((ownFragCore A.view DivW fragStrictModeCore ∗
                (ownStopAllowedCore A.view DivW onStop ∗ frameW)) ∗ postU pc') ∗
              ⌜M.statusOf sf = .Running ∧ A.statePc sf = pc' ∧ tr.getLast? = some sf⌝) ∗
              (StateInterpOomCore A.view DivW true sf ∗ StopTraceInterpHCore A.view DivW box.val horizon tr)) ⊢
            iprop(StateInterpOomCore A.view DivW true sf ∗ ownFragCore A.view DivW fragStrictModeCore) := by
          refine Iris.BI.sep_symm.trans (Iris.BI.sep_mono Iris.BI.sep_elim_left ?_)
          exact Iris.BI.sep_elim_left.trans (Iris.BI.sep_elim_left.trans Iris.BI.sep_elim_left)
        exact (hcontra.trans (stateInterpOomCore_true_strictMode_false A.view DivW sf)).trans
          (Iris.BI.pure_elim' False.elim)
  let PreAll : Iris.UPred (WorldURCore A.view DivW) :=
    Iris.BI.BIBase.sep
      (Iris.BI.BIBase.sep (ownFragCore A.view DivW (memPoolFragCore (A.view.stateMem s0) frozenDom))
        (Iris.BI.BIBase.sep (ownFragCore A.view DivW (fragRegsCore (A.view.stateRegs s0))) P_pre.toU))
      (Iris.BI.BIBase.sep (ownStopAllowedCore A.view DivW onStop) frameW)
  let PreAllStrict : Iris.UPred (WorldURCore A.view DivW) :=
    Iris.BI.BIBase.sep
      (Iris.BI.BIBase.sep (ownFragCore A.view DivW (memPoolFragCore (A.view.stateMem s0) frozenDom))
        (Iris.BI.BIBase.sep (ownFragCore A.view DivW (fragRegsCore (A.view.stateRegs s0))) P_pre.toU))
      (Iris.BI.BIBase.sep (ownFragCore A.view DivW fragStrictModeCore)
        (Iris.BI.BIBase.sep (ownStopAllowedCore A.view DivW onStop) frameW))
  have hstep : Iris.BI.Entails PreAllStrict (ExecAtRawCore A (fun _ => False) entryPc) := by
    have hbupd_pre :
        Iris.BI.Entails PreAllStrict
          (Iris.bupd
            (Iris.BI.BIBase.sep
              (Iris.BI.BIBase.sep ctx.toU
                (Iris.BI.BIBase.sep (ownFragCore A.view DivW (fragRegsCore (A.view.stateRegs s0))) P_pre.toU))
              (Iris.BI.BIBase.forall fun pc' =>
                Iris.BI.BIBase.wand (postU pc') (ExecAtRawCore A (fun _ => False) pc')))) := by
      refine (Iris.BI.sep_mono (Iris.BI.sep_mono hctx .rfl) hcont).trans ?_
      exact (Iris.BI.sep_mono Iris.BIUpdate.frame_right .rfl).trans Iris.BIUpdate.frame_right
    exact hbupd_pre.trans ((Iris.BIUpdate.mono hreaches).trans (bupd_execAtRawCore A))
  let onStopFull : StopPredCore M.State := fun _ st => onStop st
  have h1 :
      Iris.BI.Entails PreAllStrict
        (Iris.BI.BIBase.wand
          (Iris.BI.BIBase.pure (M.statusOf s0 = .Running ∧ A.statePc s0 = entryPc ∧ ([s0] : List M.State).getLast? = some s0))
          (Iris.BI.BIBase.wand
            (StateInterpTraceCore A.view DivW onStopFull [s0] s0)
            (Iris.bupd (Iris.BI.BIBase.pure
              (SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg)
                (fun _ => False) (addHorizonCore onStopFull none) [s0] s0))))) := by
    have hstep' := hstep.trans Iris.BI.and_elim_l
    unfold ExecAtStrictRawCore at hstep'
    exact ((((hstep'.trans (Iris.BI.forall_elim (DiscreteVal.mk onStopFull))).trans
      (Iris.BI.forall_elim (none : Option Nat))).trans
      (Iris.BI.forall_elim [s0])).trans (Iris.BI.forall_elim s0))
  have h3 :
      Iris.BI.Entails
        (Iris.BI.BIBase.sep (StateInterpTraceCore A.view DivW onStopFull [s0] s0) PreAll)
        (Iris.BI.BIBase.pure
          (SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg)
            (fun _ => False) onStopFull [s0] s0)) := by
    have hmint :
        iprop(StateInterpTraceCore A.view DivW onStopFull [s0] s0 ∗ PreAll) ⊢
        iprop(|==> (StateInterpTraceCore A.view DivW onStopFull [s0] s0 ∗ PreAllStrict)) := by
      have hm1 :
          iprop(StateInterpTraceCore A.view DivW onStopFull [s0] s0) ⊢
          iprop(|==> (StateInterpTraceCore A.view DivW onStopFull [s0] s0 ∗
            ownFragCore A.view DivW fragStrictModeCore)) := by
        unfold StateInterpTraceCore StateInterpTraceHCore
        refine ((Iris.BI.sep_mono (stateInterpCore_mint_strictMode A.view DivW s0) .rfl).trans
          Iris.BIUpdate.frame_right).trans (Iris.BIUpdate.mono ?_)
        exact Iris.BI.sep_assoc.mp.trans
          ((Iris.BI.sep_mono .rfl Iris.BI.sep_symm).trans Iris.BI.sep_assoc.mpr)
      refine ((Iris.BI.sep_mono hm1 .rfl).trans Iris.BIUpdate.frame_right).trans (Iris.BIUpdate.mono ?_)
      refine Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl ?_)
      dsimp only [PreAll, PreAllStrict]
      exact Iris.BI.sep_symm.trans (Iris.BI.sep_assoc.mp.trans (Iris.BI.sep_mono .rfl Iris.BI.sep_symm))
    have h1' :
        Iris.BI.Entails PreAllStrict
          (Iris.BI.BIBase.wand
            (StateInterpTraceCore A.view DivW onStopFull [s0] s0)
            (Iris.bupd (Iris.BI.BIBase.pure
              (SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg)
                (fun _ => False) (addHorizonCore onStopFull none) [s0] s0)))) :=
      (pure_sep_intro_l_core ⟨hrun, hpc, rfl⟩ h1).trans
        (Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl))
    refine ((hmint.trans ((Iris.BIUpdate.mono
      (Iris.BI.sep_symm.trans ((Iris.BI.sep_mono h1' .rfl).trans (Iris.BI.wand_elim .rfl)))).trans
      Iris.BIUpdate.trans)).trans bupd_pure_elim_core).trans ?_
    exact Iris.BI.pure_mono (SafeRunTraceCore.mono_stop fun _ _ h =>
      h.elim id fun ⟨_, hsome, _⟩ => nomatch hsome)
  obtain ⟨x0, hv0, hsat0⟩ := ground_initial_sat_core A.view DivW (onStop := onStop) hva hsig hd hm hfrozen hpre
  rw [← memPoolFragCore_eq_frozenPoolFragCore hfrozen] at hsat0
  exact SafeRunTraceCore.to_safeRunOr (h3 0 ⟨x0, hv0⟩ hsat0)

theorem Reaches.ground_adequacy {A : LinuxModelArch M Regs DivW}
    {s0 : M.State} {entryPc : BitVec 64}
    {h_pre h_frame : GroundHeap} {frozenDom : BitVec 64 → Bool}
    {ctx P_pre : SepPropCore A.view DivW}
    {P_reg : BitVec 64 → Regs → Prop}
    {R_post : BitVec 64 → Regs → SepPropCore A.view DivW}
    [hns : ∀ pc' rb', SepNoStop (R_post pc' rb')]
    (hstat : A.view.stateStatus = M.statusOf := by rfl)
    (hrun : M.statusOf s0 = .Running)
    (hpc : A.statePc s0 = entryPc)
    (hva : UserVaMappedCore A.view.vaCfg.vaLimit (A.view.stateMem s0))
    (hsig : SigStateInvCore (A.view.stateOs s0))
    (hd : h_pre.Disjoint h_frame)
    (hm : (h_pre.union h_frame).Matches (A.view.stateMem s0))
    (hfrozen : ∀ a, frozenDom a = true →
      ((A.view.stateMem s0).perm a = some Perm.rx ∨ (A.view.stateMem s0).perm a = some Perm.ro) ∧
      (A.view.stateMem s0).isLazyFree a = false)
    (hctx : memPool (A.view.stateMem s0) frozenDom ⊢ₛ |==>ₛ ctx)
    (hpre : GroundHoldsAt s0 h_pre P_pre)
    (hreaches :
      Reaches A (fun _ => False) entryPc
        (ctx ∗ₛ regsOwn (A.view.stateRegs s0) ∗ₛ P_pre)
        (fun pc' => ∃ₛ rb', ⌜P_reg pc' rb'⌝ₛ ∗ₛ regsOwn rb' ∗ₛ R_post pc' rb')) :
    ∃ (sf : M.State) (h_post : GroundHeap),
      M.Steps M.defaultProg s0 sf ∧
      M.statusOf sf = .Running ∧
      P_reg (A.statePc sf) (A.view.stateRegs sf) ∧
      h_post.Disjoint h_frame ∧
      (h_post.union h_frame).Matches (A.view.stateMem sf) ∧
      GroundHoldsAt sf h_post (R_post (A.statePc sf) (A.view.stateRegs sf)) := by
  have hsafe := Reaches.ground_adequacy_safeRunOr hstat hrun hpc hva hsig hd hm hfrozen hctx hpre hreaches
  have hto : ∀ s, SafeRunOrCore M.statusOf M.osOf (M.Step M.defaultProg) (fun _ => False)
      (fun sf =>
        ∃ h_post : GroundHeap,
          P_reg (A.statePc sf) (A.view.stateRegs sf) ∧
          h_post.Disjoint h_frame ∧
          (h_post.union h_frame).Matches (A.view.stateMem sf) ∧
          GroundHoldsAt sf h_post (R_post (A.statePc sf) (A.view.stateRegs sf))) s →
      ∃ (sf : M.State) (h_post : GroundHeap),
        M.Steps M.defaultProg s sf ∧
        M.statusOf sf = .Running ∧
        P_reg (A.statePc sf) (A.view.stateRegs sf) ∧
        h_post.Disjoint h_frame ∧
        (h_post.union h_frame).Matches (A.view.stateMem sf) ∧
        GroundHoldsAt sf h_post (R_post (A.statePc sf) (A.view.stateRegs sf)) := by
    intro s hs
    induction hs with
    | exited _ hout => exact False.elim hout
    | signaled _ hout => exact False.elim hout
    | stop hsf_run hstop =>
      obtain ⟨h_post, hPreg, hd_post, hm_post, hRPost⟩ := hstop
      exact ⟨_, h_post, A.opLaws.steps_refl _, hsf_run, hPreg, hd_post, hm_post, hRPost⟩
    | step _ hprog _ ih =>
      obtain ⟨s', hstep⟩ := hprog
      obtain ⟨sf, h_post, hsteps, rest⟩ := ih s' hstep
      exact ⟨sf, h_post, A.opLaws.steps_step hstep hsteps, rest⟩
  exact hto s0 hsafe

end CoreExec

/-! ## 9. Effect-Trace Ownership, Orthogonal Channels, `ExecAtEff`, `ReachesEff`, `EffStep`, & `EffExitObs` -/

section CoreEffects

variable {State Regs : Type} {V : LinuxCpuView State Regs} {DivW : Type}

local infixr:60 " ∗ₛ " => sepConj
local infixr:55 " -∗ₛ " => sepImp
local infixr:62 " ∧ₛ " => sepAnd
local infixr:58 " ∨ₛ " => sepOr
local notation "⌜" φ "⌝ₛ" => pure φ
local notation:max "□ₛ " P:75 => pers P
local prefix:70 "|==>ₛ " => bupd
local infix:50 " ⊢ₛ " => Entails

local macro "∃ₛ " xs:Lean.explicitBinders ", " b:term : term => do
  return ⟨← Lean.expandExplicitBinders ``sepExists xs b⟩

local macro "∀ₛ " xs:Lean.explicitBinders ", " b:term : term => do
  return ⟨← Lean.expandExplicitBinders ``sepForall xs b⟩

def effectsOwn (eff : List (AsmCore.Effect DivW)) : SepPropCore V DivW :=
  ⟨ownEffectsCore V DivW eff⟩

def effectsIgnored : SepPropCore V DivW :=
  ⟨ownEffectsIgnoredCore V DivW⟩

def ctTraceOwn (ct : List (AsmCore.Effect DivW)) : SepPropCore V DivW :=
  ⟨ownCtTraceCore V DivW ct⟩

def ctTraceIgnored : SepPropCore V DivW :=
  ⟨ownCtTraceIgnoredCore V DivW⟩

def syscallTraceOwn (st : List SyscallEvent) : SepPropCore V DivW :=
  ⟨ownSyscallTraceCore V DivW st⟩

def syscallTraceIgnored : SepPropCore V DivW :=
  ⟨ownSyscallTraceIgnoredCore V DivW⟩

def ditOwn (dq : Dfrac) (d : Bool) : SepPropCore V DivW :=
  ⟨ownDitCore V DivW (dfracToIris dq) d⟩

def memBoundCap (B : Nat) : SepPropCore V DivW :=
  ⟨ownMemCapCore V DivW (some B)⟩

def memCredits (k : Nat) : SepPropCore V DivW :=
  ⟨ownMemCreditsCore V DivW k⟩

def memCreditsUnbounded : SepPropCore V DivW :=
  ⟨ownMemCreditsUnboundedCore V DivW⟩

def memSpent (k : Nat) : SepPropCore V DivW :=
  ⟨ownMemSpentCore V DivW k⟩

def effErased : SepPropCore V DivW :=
  ⟨ownEffErasedCore V DivW⟩

@[simp] theorem effectsOwn_toU (eff : List (AsmCore.Effect DivW)) :
    (effectsOwn (V := V) eff).toU = ownEffectsCore V DivW eff := by rfl
@[simp] theorem effectsIgnored_toU :
    (effectsIgnored (V := V) (DivW := DivW)).toU = ownEffectsIgnoredCore V DivW := by rfl
@[simp] theorem ctTraceOwn_toU (ct : List (AsmCore.Effect DivW)) :
    (ctTraceOwn (V := V) ct).toU = ownCtTraceCore V DivW ct := by rfl
@[simp] theorem ctTraceIgnored_toU :
    (ctTraceIgnored (V := V) (DivW := DivW)).toU = ownCtTraceIgnoredCore V DivW := by rfl
@[simp] theorem syscallTraceOwn_toU (st : List SyscallEvent) :
    (syscallTraceOwn (V := V) (DivW := DivW) st).toU = ownSyscallTraceCore V DivW st := by rfl
@[simp] theorem syscallTraceIgnored_toU :
    (syscallTraceIgnored (V := V) (DivW := DivW)).toU = ownSyscallTraceIgnoredCore V DivW := by rfl
@[simp] theorem ditOwn_toU (dq : Dfrac) (d : Bool) :
    (ditOwn (V := V) (DivW := DivW) dq d).toU = ownDitCore V DivW (dfracToIris dq) d := by rfl
@[simp] theorem memBoundCap_toU (B : Nat) :
    (memBoundCap (V := V) (DivW := DivW) B).toU = ownMemCapCore V DivW (some B) := by rfl
@[simp] theorem memCredits_toU (k : Nat) :
    (memCredits (V := V) (DivW := DivW) k).toU = ownMemCreditsCore V DivW k := by rfl
@[simp] theorem memCreditsUnbounded_toU :
    (memCreditsUnbounded (V := V) (DivW := DivW)).toU = ownMemCreditsUnboundedCore V DivW := by rfl
@[simp] theorem memSpent_toU (k : Nat) :
    (memSpent (V := V) (DivW := DivW) k).toU = ownMemSpentCore V DivW k := by rfl
@[simp] theorem effErased_toU :
    (effErased (V := V) (DivW := DivW)).toU = ownEffErasedCore V DivW := by rfl

instance sepPersistent_effErased :
    SepPersistent (effErased (V := V) (DivW := DivW)) :=
  sepPersistent_of_coreId (coreId_stopTraceWorldCore_fragEffErased V DivW)

theorem effErased_to_channels :
    effErased (V := V) (DivW := DivW) ⊢ₛ
      (effectsIgnored ∗ₛ ctTraceIgnored ∗ₛ syscallTraceIgnored ∗ₛ memCreditsUnbounded) :=
  ownEffErasedCore_to_channels V DivW

instance sepPersistent_effectsIgnored :
    SepPersistent (effectsIgnored (V := V) (DivW := DivW)) :=
  sepPersistent_of_coreId (coreId_stopTraceWorldCore_fragEffectsIgnored V DivW)

instance sepPersistent_ctTraceIgnored :
    SepPersistent (ctTraceIgnored (V := V) (DivW := DivW)) :=
  sepPersistent_of_coreId (coreId_stopTraceWorldCore_fragCtTraceIgnored V DivW)

instance sepPersistent_syscallTraceIgnored :
    SepPersistent (syscallTraceIgnored (V := V) (DivW := DivW)) :=
  sepPersistent_of_coreId (coreId_stopTraceWorldCore_fragSyscallTraceIgnored V DivW)

instance sepPersistent_ditOwn_discarded (d : Bool) :
    SepPersistent (ditOwn (V := V) (DivW := DivW) .discarded d) :=
  sepPersistent_of_coreId (coreId_stopTraceWorldCore_fragDit_discard V DivW d)

instance sepPersistent_memBoundCap (B : Nat) :
    SepPersistent (memBoundCap (V := V) (DivW := DivW) B) :=
  sepPersistent_of_coreId (coreId_stopTraceWorldCore_fragMemCap V DivW (some B))

instance sepPersistent_memCreditsUnbounded :
    SepPersistent (memCreditsUnbounded (V := V) (DivW := DivW)) :=
  sepPersistent_of_coreId (coreId_stopTraceWorldCore_fragMemCreditsUnbounded V DivW)

theorem effectsOwn_discard (eff : List (AsmCore.Effect DivW)) :
    effectsOwn (V := V) eff ⊢ₛ |==>ₛ effectsIgnored :=
  ownEffectsCore_discard V DivW eff

theorem ctTraceOwn_discard (ct : List (AsmCore.Effect DivW)) :
    ctTraceOwn (V := V) ct ⊢ₛ |==>ₛ ctTraceIgnored :=
  ownCtTraceCore_discard V DivW ct

theorem syscallTraceOwn_discard (st : List SyscallEvent) :
    syscallTraceOwn (V := V) (DivW := DivW) st ⊢ₛ |==>ₛ syscallTraceIgnored :=
  ownSyscallTraceCore_discard V DivW st

theorem effectsOwn_ignored_false (eff : List (AsmCore.Effect DivW)) :
    (effectsOwn (V := V) eff ∗ₛ effectsIgnored) ⊢ₛ ⌜False⌝ₛ :=
  ownEffectsCore_ignored_false V DivW eff

theorem ctTraceOwn_ignored_false (ct : List (AsmCore.Effect DivW)) :
    (ctTraceOwn (V := V) ct ∗ₛ ctTraceIgnored) ⊢ₛ ⌜False⌝ₛ :=
  ownCtTraceCore_ignored_false V DivW ct

theorem syscallTraceOwn_ignored_false (st : List SyscallEvent) :
    (syscallTraceOwn (V := V) (DivW := DivW) st ∗ₛ syscallTraceIgnored) ⊢ₛ ⌜False⌝ₛ :=
  ownSyscallTraceCore_ignored_false V DivW st

theorem ditOwn_persist (dq : Dfrac) (d : Bool) :
    ditOwn (V := V) (DivW := DivW) dq d ⊢ₛ |==>ₛ ditOwn .discarded d :=
  ownDitCore_persist V DivW (dfracToIris dq) d

theorem ditOwn_agree {dq1 dq2 : Dfrac} {d1 d2 : Bool} :
    (ditOwn (V := V) (DivW := DivW) dq1 d1 ∗ₛ ditOwn dq2 d2) ⊢ₛ ⌜d1 = d2⌝ₛ :=
  ownDitCore_agree V DivW

theorem ditOwn_split_own (q1 q2 : Qp) (d : Bool) :
    ditOwn (V := V) (DivW := DivW) (.own (q1 + q2)) d =
      (ditOwn (.own q1) d ∗ₛ ditOwn (.own q2) d) := by
  apply SepPropCore.ext
  change ownDitCore V DivW (.own (qpToIris q1 + qpToIris q2)) d = _
  exact ownDitCore_split_own V DivW (qpToIris q1) (qpToIris q2) d

theorem memBoundCap_agree {B1 B2 : Nat} :
    (memBoundCap (V := V) (DivW := DivW) B1 ∗ₛ memBoundCap B2) ⊢ₛ ⌜B1 = B2⌝ₛ :=
  (ownMemCapCore_agree V DivW).trans
    (Iris.BI.pure_elim' fun h => Iris.BI.pure_intro (Option.some.inj h))

theorem memBoundCap_unbounded_false (B : Nat) :
    (memBoundCap (V := V) (DivW := DivW) B ∗ₛ memCreditsUnbounded) ⊢ₛ ⌜False⌝ₛ :=
  ownMemCapCore_unbounded_false V DivW B

theorem memCredits_zero : memCredits (V := V) (DivW := DivW) 0 = emp :=
  SepPropCore.ext (ownMemCreditsCore_zero V DivW)

theorem memCredits_add (a b : Nat) :
    memCredits (V := V) (DivW := DivW) (a + b) = (memCredits a ∗ₛ memCredits b) :=
  SepPropCore.ext (ownMemCreditsCore_add V DivW a b)

theorem memCredits_mono {a b : Nat} (h : a ≤ b) :
    memCredits (V := V) (DivW := DivW) b ⊢ₛ memCredits a := by
  have hb : b = a + (b - a) := by omega
  rw [hb, memCredits_add]
  exact sepConj_elim_left _ _

theorem memCreditsUnbounded_split (k : Nat) :
    (memCreditsUnbounded (V := V) (DivW := DivW)) = (memCreditsUnbounded ∗ₛ memCredits k) :=
  SepPropCore.ext (ownMemCreditsUnboundedCore_split V DivW k)

theorem memCreditsUnbounded_mint (k : Nat) :
    (memCreditsUnbounded (V := V) (DivW := DivW)) ⊢ₛ memCredits k := by
  rw [memCreditsUnbounded_split k]
  exact sepConj_elim_right _ _

theorem memSpent_zero : memSpent (V := V) (DivW := DivW) 0 = emp :=
  SepPropCore.ext (ownMemSpentCore_zero V DivW)

theorem memSpent_add (a b : Nat) :
    memSpent (V := V) (DivW := DivW) (a + b) = (memSpent a ∗ₛ memSpent b) :=
  SepPropCore.ext (ownMemSpentCore_add V DivW a b)

theorem memSpent_mono {a b : Nat} (h : a ≤ b) :
    memSpent (V := V) (DivW := DivW) b ⊢ₛ memSpent a := by
  have hb : b = a + (b - a) := by omega
  rw [hb, memSpent_add]
  exact sepConj_elim_left _ _

def ExecAtEff (A : LinuxEffArch State Regs DivW)
    (onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop) (pc : BitVec 64) :
    SepPropCore A.view DivW :=
  ⟨ExecAtEffRawCore A onExit pc⟩

@[simp] theorem ExecAtEff_toU (A : LinuxEffArch State Regs DivW)
    (onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop) (pc : BitVec 64) :
    (ExecAtEff A onExit pc).toU = ExecAtEffRawCore A onExit pc := by rfl

def ReachesEff (A : LinuxEffArch State Regs DivW)
    (onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop) (pc : BitVec 64)
    (P : SepPropCore A.view DivW) (post : BitVec 64 → SepPropCore A.view DivW) : Prop :=
  (P ∗ₛ (∀ₛ pc', post pc' -∗ₛ ExecAtEff A onExit pc')) ⊢ₛ ExecAtEff A onExit pc

theorem ReachesEff_eq_raw (A : LinuxEffArch State Regs DivW)
    (onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop) (pc : BitVec 64)
    (P : SepPropCore A.view DivW) (post : BitVec 64 → SepPropCore A.view DivW) :
    ReachesEff A onExit pc P post =
      ((P ∗ₛ (∀ₛ pc', post pc' -∗ₛ ExecAtEff A onExit pc')) ⊢ₛ ExecAtEff A onExit pc) := by rfl

def EffStep (Pdelta : List (AsmCore.Effect DivW) → Prop) (Pdit : Bool → Prop)
    (ditNext : Bool → Bool) (Rpre Rpost : SepPropCore V DivW) : Prop :=
  ∃ fPre fPost : EffFragCore DivW,
    (Rpre ⊢ₛ SepPropCore.ofU (ownEffFragCore V DivW fPre)) ∧
    (SepPropCore.ofU (ownEffFragCore V DivW fPost) ⊢ₛ Rpost) ∧
    EffFragStepCore Pdelta Pdit ditNext fPre fPost

theorem EffStep_eq_raw (Pdelta : List (AsmCore.Effect DivW) → Prop) (Pdit : Bool → Prop)
    (ditNext : Bool → Bool) (Rpre Rpost : SepPropCore V DivW) :
    EffStep Pdelta Pdit ditNext Rpre Rpost =
      ∃ fPre fPost : EffFragCore DivW,
        (Rpre ⊢ₛ SepPropCore.ofU (ownEffFragCore V DivW fPre)) ∧
        (SepPropCore.ofU (ownEffFragCore V DivW fPost) ⊢ₛ Rpost) ∧
        EffFragStepCore Pdelta Pdit ditNext fPre fPost := by rfl

def EffExitObs (Robs : SepPropCore V DivW) (Pobs : List (AsmCore.Effect DivW) → Prop) : Prop :=
  ∃ fObs : EffFragCore DivW,
    (Robs ⊢ₛ SepPropCore.ofU (ownEffFragCore V DivW fObs)) ∧
    EffExitObsRawCore fObs Pobs

theorem EffExitObs_eq_raw (Robs : SepPropCore V DivW)
    (Pobs : List (AsmCore.Effect DivW) → Prop) :
    EffExitObs Robs Pobs =
      ∃ fObs : EffFragCore DivW,
        (Robs ⊢ₛ SepPropCore.ofU (ownEffFragCore V DivW fObs)) ∧
        EffExitObsRawCore fObs Pobs := by rfl

private theorem ownEffFragCore_decompose_6
    (r : TrackSlot (List (AsmCore.Effect DivW)))
    (c : TrackSlot (List (AsmCore.Effect DivW)))
    (s : TrackSlot (List SyscallEvent))
    (d : Option (Iris.DFrac × Iris.Agree (DiscreteVal Bool)))
    (mc : MemCredit) (ms : NatAdd) :
    ownEffFragCore V DivW { eff := r, ct := c, sysc := s, dit := d, memCred := mc, memSpent := ms } =
      Iris.BI.BIBase.sep (ownEffFragCore V DivW { eff := r })
        (Iris.BI.BIBase.sep (ownEffFragCore V DivW { ct := c })
          (Iris.BI.BIBase.sep (ownEffFragCore V DivW { sysc := s })
            (Iris.BI.BIBase.sep (ownEffFragCore V DivW { dit := d })
              (Iris.BI.BIBase.sep (ownEffFragCore V DivW { memCred := mc })
                (ownEffFragCore V DivW { memSpent := ms }))))) := by
  have heq :
      ({ eff := r, ct := c, sysc := s, dit := d, memCred := mc, memSpent := ms } : EffFragCore DivW) =
        ({ eff := r } : EffFragCore DivW) •
        (({ ct := c } : EffFragCore DivW) •
        (({ sysc := s } : EffFragCore DivW) •
        (({ dit := d } : EffFragCore DivW) •
        (({ memCred := mc } : EffFragCore DivW) •
         ({ memSpent := ms } : EffFragCore DivW))))) := by
    apply EffFragCore.ext
    · cases r <;> rfl
    · cases c <;> rfl
    · cases s <;> rfl
    · cases d <;> rfl
    · rfl
    · cases mc with
      | finite n =>
        change MemCredit.finite n = MemCredit.finite (0 + (0 + (0 + (0 + (n + 0)))))
        exact congrArg MemCredit.finite (by omega)
      | unbounded => rfl
    · apply NatAdd.ext; change ms.val = 0 + (0 + (0 + (0 + (0 + ms.val)))); omega
    · rfl
  rw [heq]
  simp only [ownEffFragCore_op]

namespace EffStep

theorem conseq {Pdelta1 Pdelta2 : List (AsmCore.Effect DivW) → Prop} {Pdit1 Pdit2 : Bool → Prop}
    {ditNext : Bool → Bool} {Rpre1 Rpre2 Rpost1 Rpost2 : SepPropCore V DivW}
    (hpre : Rpre2 ⊢ₛ Rpre1) (hpost : Rpost1 ⊢ₛ Rpost2)
    (hpd : ∀ d, Pdelta2 d → Pdelta1 d) (hdit : ∀ d, Pdit1 d → Pdit2 d)
    (h : EffStep Pdelta1 Pdit1 ditNext Rpre1 Rpost1) :
    EffStep Pdelta2 Pdit2 ditNext Rpre2 Rpost2 := by
  rcases h with ⟨fPre, fPost, h1, h2, hstep⟩
  exact ⟨fPre, fPost, Entails.trans hpre h1, Entails.trans h2 hpost,
    { dit_ok := fun a hrel => hdit a.dit (hstep.dit_ok a hrel)
      upd := fun eff delta d cap bf hp hrel => hstep.upd eff delta d cap bf (hpd delta hp) hrel }⟩

inductive RawMode (Pdelta : List (AsmCore.Effect DivW) → Prop) :
    SepPropCore V DivW → SepPropCore V DivW → Prop where
  | own (eff0 d0 : List (AsmCore.Effect DivW)) (heq : ∀ d, Pdelta d → d = d0) :
      RawMode Pdelta (effectsOwn eff0) (effectsOwn (eff0 ++ d0))
  | ignored : RawMode Pdelta effectsIgnored effectsIgnored

inductive CtMode (Pdelta : List (AsmCore.Effect DivW) → Prop) :
    SepPropCore V DivW → SepPropCore V DivW → Prop where
  | own (ct0 ctD : List (AsmCore.Effect DivW)) (hct : ∀ d, Pdelta d → ctTrace? d = some ctD) :
      CtMode Pdelta (ctTraceOwn ct0) (ctTraceOwn (ct0 ++ ctD))
  | ignored : CtMode Pdelta ctTraceIgnored ctTraceIgnored

inductive SyscMode (Pdelta : List (AsmCore.Effect DivW) → Prop) :
    SepPropCore V DivW → SepPropCore V DivW → Prop where
  | own (st0 stD : List SyscallEvent) (hsy : ∀ d, Pdelta d → syscallTrace d = stD) :
      SyscMode Pdelta (syscallTraceOwn st0) (syscallTraceOwn (st0 ++ stD))
  | ignored : SyscMode Pdelta syscallTraceIgnored syscallTraceIgnored
  | unchanged (hnil : ∀ d, Pdelta d → syscallTrace d = []) :
      SyscMode Pdelta emp emp

inductive MemMode (Pdelta : List (AsmCore.Effect DivW) → Prop) :
    SepPropCore V DivW → SepPropCore V DivW → Prop where
  | spend (k : Nat) (hk : ∀ d, Pdelta d → memAccessBytes d = k) :
      MemMode Pdelta (memCredits k) (memSpent k)
  | spendLe (k : Nat) (hle : ∀ d, Pdelta d → memAccessBytes d ≤ k) :
      MemMode Pdelta (memCredits k) emp
  | unbounded : MemMode Pdelta memCreditsUnbounded memCreditsUnbounded
  | zero (hz : ∀ d, Pdelta d → memAccessBytes d = 0) :
      MemMode Pdelta emp emp

inductive DitMode : (Bool → Prop) → (Bool → Bool) → SepPropCore V DivW → SepPropCore V DivW → Prop where
  | any : DitMode (fun _ => True) id emp emp
  | read (dq : Dfrac) (d : Bool) : DitMode (fun dit => dit = d) id (ditOwn dq d) (ditOwn dq d)
  | write (oldDit newDit : Bool) :
      DitMode (fun dit => dit = oldDit) (fun _ => newDit)
        (ditOwn .full oldDit) (ditOwn .full newDit)

theorem ofChannels {Pdelta : List (AsmCore.Effect DivW) → Prop} {Pdit : Bool → Prop}
    {ditNext : Bool → Bool}
    {Rr1 Rr2 Rc1 Rc2 Rs1 Rs2 Rd1 Rd2 Rm1 Rm2 : SepPropCore V DivW}
    (hr : RawMode Pdelta Rr1 Rr2)
    (hc : CtMode Pdelta Rc1 Rc2)
    (hs : SyscMode Pdelta Rs1 Rs2)
    (hd : DitMode Pdit ditNext Rd1 Rd2)
    (hm : MemMode Pdelta Rm1 Rm2) :
    EffStep Pdelta Pdit ditNext
      (Rr1 ∗ₛ Rc1 ∗ₛ Rs1 ∗ₛ Rd1 ∗ₛ Rm1)
      (Rr2 ∗ₛ Rc2 ∗ₛ Rs2 ∗ₛ Rd2 ∗ₛ Rm2) := by
  have hr' : ∃ r1 r2 : TrackSlot (List (AsmCore.Effect DivW)),
      (Rr1 ⊢ₛ SepPropCore.ofU (ownEffFragCore V DivW { eff := r1 })) ∧
      (SepPropCore.ofU (ownEffFragCore V DivW { eff := r2 }) ⊢ₛ Rr2) ∧
      RawSlotSpecCore Pdelta r1 r2 := by
    cases hr with
    | own eff0 d0 heq =>
      exact ⟨.own eff0, .own (eff0 ++ d0), Entails.rfl, Entails.rfl, .own eff0 d0 heq⟩
    | ignored =>
      exact ⟨.ignored, .ignored, Entails.rfl, Entails.rfl, .ignored⟩
  have hc' : ∃ c1 c2 : TrackSlot (List (AsmCore.Effect DivW)),
      (Rc1 ⊢ₛ SepPropCore.ofU (ownEffFragCore V DivW { ct := c1 })) ∧
      (SepPropCore.ofU (ownEffFragCore V DivW { ct := c2 }) ⊢ₛ Rc2) ∧
      CtSlotSpecCore Pdelta c1 c2 := by
    cases hc with
    | own ct0 ctD hct =>
      exact ⟨.own ct0, .own (ct0 ++ ctD), Entails.rfl, Entails.rfl, .own ct0 ctD hct⟩
    | ignored =>
      exact ⟨.ignored, .ignored, Entails.rfl, Entails.rfl, .ignored⟩
  have hs' : ∃ s1 s2 : TrackSlot (List SyscallEvent),
      (Rs1 ⊢ₛ SepPropCore.ofU (ownEffFragCore V DivW { sysc := s1 })) ∧
      (SepPropCore.ofU (ownEffFragCore V DivW { sysc := s2 }) ⊢ₛ Rs2) ∧
      SyscSlotSpecCore Pdelta s1 s2 := by
    cases hs with
    | own st0 stD hsy =>
      exact ⟨.own st0, .own (st0 ++ stD), Entails.rfl, Entails.rfl, .own st0 stD hsy⟩
    | ignored =>
      exact ⟨.ignored, .ignored, Entails.rfl, Entails.rfl, .ignored⟩
    | unchanged hnil =>
      exact ⟨.none, .none,
        by change Iris.BI.BIBase.Entails Iris.BI.BIBase.emp (ownEffFragCore V DivW {})
           rw [ownEffFragCore_unit],
        by change Iris.BI.BIBase.Entails (ownEffFragCore V DivW {}) Iris.BI.BIBase.emp
           rw [ownEffFragCore_unit],
        .unchanged hnil⟩
  have hd' : ∃ d1 d2 : Option (Iris.DFrac × Iris.Agree (DiscreteVal Bool)),
      (Rd1 ⊢ₛ SepPropCore.ofU (ownEffFragCore V DivW { dit := d1 })) ∧
      (SepPropCore.ofU (ownEffFragCore V DivW { dit := d2 }) ⊢ₛ Rd2) ∧
      DitSlotSpecCore Pdit ditNext d1 d2 := by
    cases hd with
    | any =>
      exact ⟨none, none,
        by change Iris.BI.BIBase.Entails Iris.BI.BIBase.emp (ownEffFragCore V DivW {})
           rw [ownEffFragCore_unit],
        by change Iris.BI.BIBase.Entails (ownEffFragCore V DivW {}) Iris.BI.BIBase.emp
           rw [ownEffFragCore_unit],
        .any⟩
    | read dq d =>
      exact ⟨some (dfracToIris dq, Iris.toAgree ⟨d⟩), some (dfracToIris dq, Iris.toAgree ⟨d⟩),
        Entails.rfl, Entails.rfl, .read (dfracToIris dq) d⟩
    | write oldDit newDit =>
      exact ⟨some (.own 1, Iris.toAgree ⟨oldDit⟩), some (.own 1, Iris.toAgree ⟨newDit⟩),
        by change Iris.BI.BIBase.Entails (ownDitCore V DivW (dfracToIris .full) oldDit) _
           rw [dfracToIris_full]; exact .rfl,
        by change Iris.BI.BIBase.Entails _ (ownDitCore V DivW (dfracToIris .full) newDit)
           rw [dfracToIris_full]; exact .rfl,
        .write oldDit newDit⟩
  have hm' : ∃ mc1 mc2 : MemCredit, ∃ ms1 ms2 : NatAdd,
      (Rm1 ⊢ₛ SepPropCore.ofU (Iris.BI.BIBase.sep (ownEffFragCore V DivW { memCred := mc1 })
        (ownEffFragCore V DivW { memSpent := ms1 }))) ∧
      (SepPropCore.ofU (Iris.BI.BIBase.sep (ownEffFragCore V DivW { memCred := mc2 })
        (ownEffFragCore V DivW { memSpent := ms2 })) ⊢ₛ Rm2) ∧
      MemSlotSpecCore Pdelta mc1 ms1 mc2 ms2 := by
    cases hm with
    | spend k hk =>
      refine ⟨.finite k, .finite 0, ⟨0⟩, ⟨k⟩, ?_, ?_, .spend k hk⟩
      · change Iris.BI.BIBase.Entails (ownMemCreditsCore V DivW k)
          (Iris.BI.BIBase.sep (ownMemCreditsCore V DivW k) (ownEffFragCore V DivW {}))
        rw [ownEffFragCore_unit]; exact Iris.BI.sep_emp.mpr
      · change Iris.BI.BIBase.Entails
          (Iris.BI.BIBase.sep (ownEffFragCore V DivW {}) (ownMemSpentCore V DivW k))
          (ownMemSpentCore V DivW k)
        rw [ownEffFragCore_unit]; exact Iris.BI.emp_sep.mp
    | spendLe k hle =>
      refine ⟨.finite k, .finite 0, ⟨0⟩, ⟨0⟩, ?_, ?_, .spendLe k hle⟩
      · change Iris.BI.BIBase.Entails (ownMemCreditsCore V DivW k)
          (Iris.BI.BIBase.sep (ownMemCreditsCore V DivW k) (ownEffFragCore V DivW {}))
        rw [ownEffFragCore_unit]; exact Iris.BI.sep_emp.mpr
      · change Iris.BI.BIBase.Entails
          (Iris.BI.BIBase.sep (ownEffFragCore V DivW {}) (ownEffFragCore V DivW {}))
          Iris.BI.BIBase.emp
        rw [ownEffFragCore_unit]; exact Iris.BI.emp_sep.mp
    | unbounded =>
      refine ⟨.unbounded, .unbounded, ⟨0⟩, ⟨0⟩, ?_, ?_, .unbounded⟩
      · change Iris.BI.BIBase.Entails (ownMemCreditsUnboundedCore V DivW)
          (Iris.BI.BIBase.sep (ownMemCreditsUnboundedCore V DivW) (ownEffFragCore V DivW {}))
        rw [ownEffFragCore_unit]; exact Iris.BI.sep_emp.mpr
      · change Iris.BI.BIBase.Entails
          (Iris.BI.BIBase.sep (ownMemCreditsUnboundedCore V DivW) (ownEffFragCore V DivW {}))
          (ownMemCreditsUnboundedCore V DivW)
        rw [ownEffFragCore_unit]; exact Iris.BI.sep_emp.mp
    | zero hz =>
      refine ⟨.finite 0, .finite 0, ⟨0⟩, ⟨0⟩, ?_, ?_, .zero hz⟩
      · change Iris.BI.BIBase.Entails Iris.BI.BIBase.emp
          (Iris.BI.BIBase.sep (ownEffFragCore V DivW {}) (ownEffFragCore V DivW {}))
        rw [ownEffFragCore_unit]; exact Iris.BI.sep_emp.mpr
      · change Iris.BI.BIBase.Entails
          (Iris.BI.BIBase.sep (ownEffFragCore V DivW {}) (ownEffFragCore V DivW {}))
          Iris.BI.BIBase.emp
        rw [ownEffFragCore_unit]; exact Iris.BI.sep_emp.mp
  rcases hr' with ⟨r1, r2, hr1, hr2, hrs⟩
  rcases hc' with ⟨c1, c2, hc1, hc2, hcs⟩
  rcases hs' with ⟨s1, s2, hs1, hs2, hss⟩
  rcases hd' with ⟨d1, d2, hd1, hd2, hds⟩
  rcases hm' with ⟨mc1, mc2, ms1, ms2, hm1, hm2, hms⟩
  refine ⟨{ eff := r1, ct := c1, sysc := s1, dit := d1, memCred := mc1, memSpent := ms1 },
    { eff := r2, ct := c2, sysc := s2, dit := d2, memCred := mc2, memSpent := ms2 },
    ?_, ?_, EffFragStepCore.of_channels hrs hcs hss hms hds⟩
  · change Iris.BI.BIBase.Entails _ (ownEffFragCore V DivW _)
    rw [ownEffFragCore_decompose_6]
    exact Iris.BI.sep_mono hr1 (Iris.BI.sep_mono hc1 (Iris.BI.sep_mono hs1 (Iris.BI.sep_mono hd1 hm1)))
  · change Iris.BI.BIBase.Entails (ownEffFragCore V DivW _) _
    rw [ownEffFragCore_decompose_6]
    exact Iris.BI.sep_mono hr2 (Iris.BI.sep_mono hc2 (Iris.BI.sep_mono hs2 (Iris.BI.sep_mono hd2 hm2)))

theorem ct_spend {Pdelta : List (AsmCore.Effect DivW) → Prop}
    {ct0 ctD : List (AsmCore.Effect DivW)} {dq : Dfrac} {dit : Bool} {k : Nat}
    (hct : ∀ d, Pdelta d → ctTrace? d = some ctD)
    (hsy : ∀ d, Pdelta d → syscallTrace d = [])
    (hmem : ∀ d, Pdelta d → memAccessBytes d = k) :
    EffStep (V := V) Pdelta (fun d => d = dit) id
      (effectsIgnored ∗ₛ ctTraceOwn ct0 ∗ₛ ditOwn dq dit ∗ₛ memCredits k)
      (effectsIgnored ∗ₛ ctTraceOwn (ct0 ++ ctD) ∗ₛ ditOwn dq dit ∗ₛ memSpent k) := by
  refine conseq (by simp only [emp_sepConj]; exact Entails.rfl)
    (by simp only [emp_sepConj]; exact Entails.rfl)
    (fun _ h => h) (fun _ h => h)
    (ofChannels .ignored (.own ct0 ctD hct) (.unchanged hsy) (.read dq dit) (.spend k hmem))

theorem ct_zero {Pdelta : List (AsmCore.Effect DivW) → Prop}
    {ct0 ctD : List (AsmCore.Effect DivW)} {dq : Dfrac} {dit : Bool}
    (hct : ∀ d, Pdelta d → ctTrace? d = some ctD)
    (hsy : ∀ d, Pdelta d → syscallTrace d = [])
    (hmem : ∀ d, Pdelta d → memAccessBytes d = 0) :
    EffStep (V := V) Pdelta (fun d => d = dit) id
      (effectsIgnored ∗ₛ ctTraceOwn ct0 ∗ₛ ditOwn dq dit)
      (effectsIgnored ∗ₛ ctTraceOwn (ct0 ++ ctD) ∗ₛ ditOwn dq dit) := by
  refine conseq (by simp only [emp_sepConj, sepConj_emp]; exact Entails.rfl)
    (by simp only [emp_sepConj, sepConj_emp]; exact Entails.rfl)
    (fun _ h => h) (fun _ h => h)
    (ofChannels .ignored (.own ct0 ctD hct) (.unchanged hsy) (.read dq dit) (.zero hmem))

theorem ct_unbounded {Pdelta : List (AsmCore.Effect DivW) → Prop}
    {ct0 ctD : List (AsmCore.Effect DivW)} {dq : Dfrac} {dit : Bool}
    (hct : ∀ d, Pdelta d → ctTrace? d = some ctD)
    (hsy : ∀ d, Pdelta d → syscallTrace d = []) :
    EffStep (V := V) Pdelta (fun d => d = dit) id
      (effectsIgnored ∗ₛ ctTraceOwn ct0 ∗ₛ ditOwn dq dit ∗ₛ memCreditsUnbounded)
      (effectsIgnored ∗ₛ ctTraceOwn (ct0 ++ ctD) ∗ₛ ditOwn dq dit ∗ₛ memCreditsUnbounded) := by
  refine conseq (by simp only [emp_sepConj]; exact Entails.rfl)
    (by simp only [emp_sepConj]; exact Entails.rfl)
    (fun _ h => h) (fun _ h => h)
    (ofChannels .ignored (.own ct0 ctD hct) (.unchanged hsy) (.read dq dit) .unbounded)

theorem ct_svc_spend {Pdelta : List (AsmCore.Effect DivW) → Prop}
    {ct0 ctD : List (AsmCore.Effect DivW)} {k : Nat}
    (hct : ∀ d, Pdelta d → ctTrace? d = some ctD)
    (hmem : ∀ d, Pdelta d → memAccessBytes d = k) :
    EffStep (V := V) Pdelta (fun _ => True) id
      (effectsIgnored ∗ₛ ctTraceOwn ct0 ∗ₛ syscallTraceIgnored ∗ₛ memCredits k)
      (effectsIgnored ∗ₛ ctTraceOwn (ct0 ++ ctD) ∗ₛ syscallTraceIgnored ∗ₛ memSpent k) := by
  refine conseq (by simp only [emp_sepConj]; exact Entails.rfl)
    (by simp only [emp_sepConj]; exact Entails.rfl)
    (fun _ h => h) (fun _ h => h)
    (ofChannels .ignored (.own ct0 ctD hct) .ignored .any (.spend k hmem))

theorem ct_svc_unbounded {Pdelta : List (AsmCore.Effect DivW) → Prop}
    {ct0 ctD : List (AsmCore.Effect DivW)}
    (hct : ∀ d, Pdelta d → ctTrace? d = some ctD) :
    EffStep (V := V) Pdelta (fun _ => True) id
      (effectsIgnored ∗ₛ ctTraceOwn ct0 ∗ₛ syscallTraceIgnored ∗ₛ memCreditsUnbounded)
      (effectsIgnored ∗ₛ ctTraceOwn (ct0 ++ ctD) ∗ₛ syscallTraceIgnored ∗ₛ memCreditsUnbounded) := by
  refine conseq (by simp only [emp_sepConj]; exact Entails.rfl)
    (by simp only [emp_sepConj]; exact Entails.rfl)
    (fun _ h => h) (fun _ h => h)
    (ofChannels .ignored (.own ct0 ctD hct) .ignored .any .unbounded)

theorem mem_spend {Pdelta : List (AsmCore.Effect DivW) → Prop} {k : Nat}
    (hsy : ∀ d, Pdelta d → syscallTrace d = [])
    (hmem : ∀ d, Pdelta d → memAccessBytes d = k) :
    EffStep (V := V) Pdelta (fun _ => True) id
      (effectsIgnored ∗ₛ ctTraceIgnored ∗ₛ memCredits k)
      (effectsIgnored ∗ₛ ctTraceIgnored ∗ₛ memSpent k) := by
  refine conseq (by simp only [emp_sepConj]; exact Entails.rfl)
    (by simp only [emp_sepConj]; exact Entails.rfl)
    (fun _ h => h) (fun _ h => h)
    (ofChannels .ignored .ignored (.unchanged hsy) .any (.spend k hmem))

theorem mem_zero {Pdelta : List (AsmCore.Effect DivW) → Prop}
    (hsy : ∀ d, Pdelta d → syscallTrace d = [])
    (hmem : ∀ d, Pdelta d → memAccessBytes d = 0) :
    EffStep (V := V) Pdelta (fun _ => True) id
      (effectsIgnored ∗ₛ ctTraceIgnored)
      (effectsIgnored ∗ₛ ctTraceIgnored) := by
  refine conseq (by simp only [sepConj_emp]; exact Entails.rfl)
    (by simp only [sepConj_emp]; exact Entails.rfl)
    (fun _ h => h) (fun _ h => h)
    (ofChannels .ignored .ignored (.unchanged hsy) .any (.zero hmem))

theorem mem_svc_spend {Pdelta : List (AsmCore.Effect DivW) → Prop} {k : Nat}
    (hmem : ∀ d, Pdelta d → memAccessBytes d = k) :
    EffStep (V := V) Pdelta (fun _ => True) id
      (effectsIgnored ∗ₛ ctTraceIgnored ∗ₛ syscallTraceIgnored ∗ₛ memCredits k)
      (effectsIgnored ∗ₛ ctTraceIgnored ∗ₛ syscallTraceIgnored ∗ₛ memSpent k) := by
  refine conseq (by simp only [emp_sepConj]; exact Entails.rfl)
    (by simp only [emp_sepConj]; exact Entails.rfl)
    (fun _ h => h) (fun _ h => h)
    (ofChannels .ignored .ignored .ignored .any (.spend k hmem))

theorem sysc_unchanged {Pdelta : List (AsmCore.Effect DivW) → Prop}
    (hsy : ∀ d, Pdelta d → syscallTrace d = []) :
    EffStep (V := V) Pdelta (fun _ => True) id
      (effectsIgnored ∗ₛ ctTraceIgnored ∗ₛ memCreditsUnbounded)
      (effectsIgnored ∗ₛ ctTraceIgnored ∗ₛ memCreditsUnbounded) := by
  refine conseq (by simp only [emp_sepConj]; exact Entails.rfl)
    (by simp only [emp_sepConj]; exact Entails.rfl)
    (fun _ h => h) (fun _ h => h)
    (ofChannels .ignored .ignored (.unchanged hsy) .any .unbounded)

theorem sysc_svc {Pdelta : List (AsmCore.Effect DivW) → Prop} {st0 stD : List SyscallEvent}
    (hsy : ∀ d, Pdelta d → syscallTrace d = stD) :
    EffStep (V := V) Pdelta (fun _ => True) id
      (effectsIgnored ∗ₛ ctTraceIgnored ∗ₛ syscallTraceOwn st0 ∗ₛ memCreditsUnbounded)
      (effectsIgnored ∗ₛ ctTraceIgnored ∗ₛ syscallTraceOwn (st0 ++ stD) ∗ₛ memCreditsUnbounded) := by
  refine conseq (by simp only [emp_sepConj]; exact Entails.rfl)
    (by simp only [emp_sepConj]; exact Entails.rfl)
    (fun _ h => h) (fun _ h => h)
    (ofChannels .ignored .ignored (.own st0 stD hsy) .any .unbounded)

theorem dit_write_ct {Pdelta : List (AsmCore.Effect DivW) → Prop}
    {ct0 ctD : List (AsmCore.Effect DivW)} {oldDit newDit : Bool}
    (hct : ∀ d, Pdelta d → ctTrace? d = some ctD)
    (hsy : ∀ d, Pdelta d → syscallTrace d = [])
    (hmem : ∀ d, Pdelta d → memAccessBytes d = 0) :
    EffStep (V := V) Pdelta (fun d => d = oldDit) (fun _ => newDit)
      (effectsIgnored ∗ₛ ctTraceOwn ct0 ∗ₛ ditOwn .full oldDit)
      (effectsIgnored ∗ₛ ctTraceOwn (ct0 ++ ctD) ∗ₛ ditOwn .full newDit) := by
  refine conseq (by simp only [emp_sepConj, sepConj_emp]; exact Entails.rfl)
    (by simp only [emp_sepConj, sepConj_emp]; exact Entails.rfl)
    (fun _ h => h) (fun _ h => h)
    (ofChannels .ignored (.own ct0 ctD hct) (.unchanged hsy) (.write oldDit newDit) (.zero hmem))

theorem dit_write_ignored {Pdelta : List (AsmCore.Effect DivW) → Prop} {oldDit newDit : Bool}
    (hsy : ∀ d, Pdelta d → syscallTrace d = [])
    (hmem : ∀ d, Pdelta d → memAccessBytes d = 0) :
    EffStep (V := V) Pdelta (fun d => d = oldDit) (fun _ => newDit)
      (effectsIgnored ∗ₛ ctTraceIgnored ∗ₛ ditOwn .full oldDit)
      (effectsIgnored ∗ₛ ctTraceIgnored ∗ₛ ditOwn .full newDit) := by
  refine conseq (by simp only [emp_sepConj, sepConj_emp]; exact Entails.rfl)
    (by simp only [emp_sepConj, sepConj_emp]; exact Entails.rfl)
    (fun _ h => h) (fun _ h => h)
    (ofChannels .ignored .ignored (.unchanged hsy) (.write oldDit newDit) (.zero hmem))

end EffStep

namespace EffExitObs

theorem emp : EffExitObs (CoreGeneric.emp (V := V) (DivW := DivW)) (fun _ => True) :=
  ⟨{}, by change Iris.BI.BIBase.Entails Iris.BI.BIBase.emp (ownEffFragCore V DivW {})
          rw [ownEffFragCore_unit],
   EffExitObsRawCore.emp⟩

theorem raw (eff : List (AsmCore.Effect DivW)) :
    EffExitObs (effectsOwn (V := V) eff) (fun e => e = eff) :=
  ⟨{ eff := .own eff }, Entails.rfl, EffExitObsRawCore.raw eff⟩

theorem ct (ct : List (AsmCore.Effect DivW)) :
    EffExitObs (ctTraceOwn (V := V) ct) (fun e => ctTrace? e = some ct) :=
  ⟨{ ct := .own ct }, Entails.rfl, EffExitObsRawCore.ct ct⟩

theorem sysc (st : List SyscallEvent) :
    EffExitObs (syscallTraceOwn (V := V) (DivW := DivW) st) (fun e => syscallTrace e = st) :=
  ⟨{ sysc := .own st }, Entails.rfl, EffExitObsRawCore.sysc st⟩

theorem memBound (B : Nat) :
    EffExitObs (memBoundCap (V := V) (DivW := DivW) B) (fun e => memAccessBytes e ≤ B) :=
  ⟨{ memCap := some (Iris.toAgree ⟨some B⟩) }, Entails.rfl, EffExitObsRawCore.memBound B⟩

theorem memBoundCredits (B r : Nat) :
    EffExitObs (memBoundCap (V := V) (DivW := DivW) B ∗ₛ memCredits r)
      (fun e => memAccessBytes e + r ≤ B) := by
  refine ⟨{ memCap := some (Iris.toAgree ⟨some B⟩), memCred := .finite r }, ?_,
    EffExitObsRawCore.memBoundCredits B r⟩
  have heq : ({ memCap := some (Iris.toAgree ⟨some B⟩), memCred := .finite r } : EffFragCore DivW) =
      ({ memCap := some (Iris.toAgree ⟨some B⟩) } : EffFragCore DivW) •
      ({ memCred := .finite r } : EffFragCore DivW) := by
    apply EffFragCore.ext
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
    · change MemCredit.finite r = MemCredit.finite (0 + r)
      exact congrArg MemCredit.finite (Nat.zero_add r).symm
    · rfl
    · rfl
  change Iris.BI.BIBase.Entails _ (ownEffFragCore V DivW _)
  rw [heq, ownEffFragCore_op]
  exact .rfl

theorem memSpent (k : Nat) :
    EffExitObs (CoreGeneric.memSpent (V := V) (DivW := DivW) k) (fun e => k ≤ memAccessBytes e) :=
  ⟨{ memSpent := ⟨k⟩ }, Entails.rfl, EffExitObsRawCore.memSpent k⟩

theorem sep {R1 R2 : SepPropCore V DivW} {P1 P2 : List (AsmCore.Effect DivW) → Prop}
    (h1 : EffExitObs R1 P1) (h2 : EffExitObs R2 P2) :
    EffExitObs (R1 ∗ₛ R2) (fun e => P1 e ∧ P2 e) := by
  rcases h1 with ⟨f1, hf1, ho1⟩
  rcases h2 with ⟨f2, hf2, ho2⟩
  refine ⟨f1 • f2, ?_, ho1.sep ho2⟩
  change Iris.BI.BIBase.Entails _ (ownEffFragCore V DivW (f1 • f2))
  rw [ownEffFragCore_op]
  exact Iris.BI.sep_mono hf1 hf2

theorem conseq {R1 R2 : SepPropCore V DivW} {P1 P2 : List (AsmCore.Effect DivW) → Prop}
    (hR : R2 ⊢ₛ R1) (hP : ∀ e, P1 e → P2 e) (h : EffExitObs R1 P1) :
    EffExitObs R2 P2 := by
  rcases h with ⟨f, hf, ho⟩
  exact ⟨f, Entails.trans hR hf, ⟨fun e d cap hr => hP e (ho.extract e d cap hr)⟩⟩

theorem memExact (B : Nat) :
    EffExitObs (memBoundCap (V := V) (DivW := DivW) B ∗ₛ CoreGeneric.memSpent B)
      (fun e => memAccessBytes e = B) :=
  conseq Entails.rfl (fun _ ⟨hle, hge⟩ => by omega) ((memBound B).sep (memSpent B))

end EffExitObs

theorem cont_spec_at_eff {A : LinuxEffArch State Regs DivW}
    {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop}
    {nextPc : BitVec 64} {Q : SepPropCore A.view DivW} :
    (∀ₛ pc', (⌜pc' = nextPc⌝ₛ ∗ₛ Q) -∗ₛ ExecAtEff A onExit pc') ⊢ₛ
      (Q -∗ₛ ExecAtEff A onExit nextPc) := by
  refine Entails.trans (sepForall_elim _ nextPc) ?_
  apply sepImp_intro
  refine Entails.trans
    (sepConj_mono_right _ (pure_sepConj_intro_left (φ := nextPc = nextPc) rfl Entails.rfl))
    (sepImp_elim Entails.rfl)

namespace ExecAtEff

variable {A : LinuxEffArch State Regs DivW}

theorem bupd {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop} {pc : BitVec 64} :
    (|==>ₛ ExecAtEff A onExit pc) ⊢ₛ ExecAtEff A onExit pc :=
  bupd_execAtEffRawCore A

theorem bupd_left {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop} {pc : BitVec 64}
    {P Q : SepPropCore A.view DivW}
    (hupd : P ⊢ₛ |==>ₛ Q) (hexec : Q ⊢ₛ ExecAtEff A onExit pc) :
    P ⊢ₛ ExecAtEff A onExit pc :=
  Entails.trans hupd (Entails.trans (bupd_mono hexec) bupd)

theorem mono {onExit1 onExit2 : ProcessOutcome → List (AsmCore.Effect DivW) → Prop}
    (himp : ∀ out tr, onExit1 out tr → onExit2 out tr) (pc : BitVec 64) :
    ExecAtEff A onExit1 pc ⊢ₛ ExecAtEff A onExit2 pc :=
  execAtEffRawCore_mono A himp pc

theorem pure_left {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop} {pc : BitVec 64}
    {φ : Prop} {P : SepPropCore A.view DivW} (h : φ → (P ⊢ₛ ExecAtEff A onExit pc)) :
    (⌜φ⌝ₛ ∗ₛ P) ⊢ₛ ExecAtEff A onExit pc :=
  pure_sepConj_elim_left h

theorem exists_left {α : Sort _} {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop}
    {pc : BitVec 64} {Φ : α → SepPropCore A.view DivW}
    (h : ∀ x, Φ x ⊢ₛ ExecAtEff A onExit pc) :
    (∃ₛ x, Φ x) ⊢ₛ ExecAtEff A onExit pc :=
  sepExists_elim h

theorem frame_drop {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop} {pc : BitVec 64}
    {P : SepPropCore A.view DivW} (R : SepPropCore A.view DivW)
    (h : P ⊢ₛ ExecAtEff A onExit pc) :
    (P ∗ₛ R) ⊢ₛ ExecAtEff A onExit pc :=
  Entails.trans (sepConj_elim_left P R) h

end ExecAtEff

namespace ReachesEff

variable {A : LinuxEffArch State Regs DivW}

theorem iff_execAtEff {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop}
    {pc : BitVec 64} {P : SepPropCore A.view DivW} {post : BitVec 64 → SepPropCore A.view DivW} :
    ReachesEff A onExit pc P post ↔
      ((P ∗ₛ (∀ₛ pc', post pc' -∗ₛ ExecAtEff A onExit pc')) ⊢ₛ ExecAtEff A onExit pc) :=
  Iff.rfl

theorem of_exec {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop} {pc : BitVec 64}
    {P : SepPropCore A.view DivW} {post : BitVec 64 → SepPropCore A.view DivW}
    (h : P ⊢ₛ ExecAtEff A onExit pc) : ReachesEff A onExit pc P post :=
  ExecAtEff.frame_drop _ h

theorem to_exec {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop} {pc : BitVec 64}
    {P : SepPropCore A.view DivW} {post : BitVec 64 → SepPropCore A.view DivW}
    (hr : ReachesEff A onExit pc P post) (hcont : ∀ pc', post pc' ⊢ₛ ExecAtEff A onExit pc') :
    P ⊢ₛ ExecAtEff A onExit pc := by
  unfold ReachesEff at hr
  refine Entails.trans ?_ hr
  rw (occs := [1]) [← sepConj_emp P]
  refine sepConj_mono_right P ?_
  refine sepForall_intro fun pc' => sepImp_intro ?_
  exact Entails.trans (sepConj_elim_right emp (post pc')) (hcont pc')

theorem refl {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop} {pc : BitVec 64}
    {P : SepPropCore A.view DivW} :
    ReachesEff A onExit pc P (fun pc' => ⌜pc' = pc⌝ₛ ∗ₛ P) := by
  unfold ReachesEff
  refine Entails.trans (sepConj_mono_right P (sepForall_elim _ pc)) ?_
  rw [sepConj_comm P _]
  refine Entails.trans
    (sepConj_mono_right _ (pure_sepConj_intro_left (φ := pc = pc) rfl Entails.rfl))
    (sepImp_elim Entails.rfl)

theorem conseq {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop} {pc : BitVec 64}
    {P P' : SepPropCore A.view DivW} {post post' : BitVec 64 → SepPropCore A.view DivW}
    (hpre : P' ⊢ₛ P) (hr : ReachesEff A onExit pc P post)
    (hpost : ∀ pc', post pc' ⊢ₛ post' pc') :
    ReachesEff A onExit pc P' post' := by
  unfold ReachesEff at hr ⊢
  refine Entails.trans (sepConj_mono hpre ?_) hr
  refine sepForall_intro fun pc' => sepImp_intro ?_
  refine Entails.trans (sepConj_mono (sepForall_elim _ pc') (hpost pc')) ?_
  exact sepImp_elim Entails.rfl

theorem frame {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop} {pc : BitVec 64}
    {P : SepPropCore A.view DivW} {post : BitVec 64 → SepPropCore A.view DivW}
    (R : SepPropCore A.view DivW) (hr : ReachesEff A onExit pc P post) :
    ReachesEff A onExit pc (P ∗ₛ R) (fun pc' => post pc' ∗ₛ R) := by
  unfold ReachesEff at hr ⊢
  rw [sepConj_assoc]
  refine Entails.trans (sepConj_mono_right P ?_) hr
  refine sepForall_intro fun pc' => sepImp_intro ?_
  have h1 :
      ((R ∗ₛ (∀ₛ pc', (post pc' ∗ₛ R) -∗ₛ ExecAtEff A onExit pc')) ∗ₛ post pc') ⊢ₛ
      (((∀ₛ pc', (post pc' ∗ₛ R) -∗ₛ ExecAtEff A onExit pc')) ∗ₛ (post pc' ∗ₛ R)) := by
    rw [sepConj_comm R _, sepConj_assoc, sepConj_comm R (post pc')]
    exact Entails.rfl
  exact Entails.trans h1
    (Entails.trans (sepConj_mono_left _ (sepForall_elim _ pc')) (sepImp_elim Entails.rfl))

theorem frame_l {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop} {pc : BitVec 64}
    {P : SepPropCore A.view DivW} {post : BitVec 64 → SepPropCore A.view DivW}
    (R : SepPropCore A.view DivW) (hr : ReachesEff A onExit pc P post) :
    ReachesEff A onExit pc (R ∗ₛ P) (fun pc' => R ∗ₛ post pc') := by
  refine conseq (by rw [sepConj_comm]; exact Entails.rfl) (frame R hr)
    (fun pc' => by rw [sepConj_comm]; exact Entails.rfl)

theorem bind {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop} {pc : BitVec 64}
    {P : SepPropCore A.view DivW} {mid post : BitVec 64 → SepPropCore A.view DivW}
    (h1 : ReachesEff A onExit pc P mid) (h2 : ∀ pc', ReachesEff A onExit pc' (mid pc') post) :
    ReachesEff A onExit pc P post := by
  unfold ReachesEff at h1 ⊢
  refine Entails.trans (sepConj_mono_right P ?_) h1
  refine sepForall_intro fun pc' => sepImp_intro ?_
  have h2' := h2 pc'
  unfold ReachesEff at h2'
  rw [sepConj_comm]
  exact h2'

theorem bind_at {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop} {pc pc1 : BitVec 64}
    {P Q : SepPropCore A.view DivW} {post : BitVec 64 → SepPropCore A.view DivW}
    (h1 : ReachesEff A onExit pc P (fun pc' => ⌜pc' = pc1⌝ₛ ∗ₛ Q))
    (h2 : ReachesEff A onExit pc1 Q post) :
    ReachesEff A onExit pc P post := by
  refine bind h1 fun pc' => ?_
  unfold ReachesEff
  rw [sepConj_assoc]
  refine ExecAtEff.pure_left fun hpc' => ?_
  subst hpc'
  exact h2

theorem pure_left {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop} {pc : BitVec 64}
    {φ : Prop} {P : SepPropCore A.view DivW} {post : BitVec 64 → SepPropCore A.view DivW}
    (h : φ → ReachesEff A onExit pc P post) :
    ReachesEff A onExit pc (⌜φ⌝ₛ ∗ₛ P) post := by
  unfold ReachesEff
  rw [sepConj_assoc]
  exact ExecAtEff.pure_left fun hφ => h hφ

theorem exists_left {α : Sort _} {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop}
    {pc : BitVec 64} {Φ : α → SepPropCore A.view DivW} {post : BitVec 64 → SepPropCore A.view DivW}
    (h : ∀ x, ReachesEff A onExit pc (Φ x) post) :
    ReachesEff A onExit pc (∃ₛ x, Φ x) post := by
  unfold ReachesEff
  rw [sepExists_sepConj_left]
  exact ExecAtEff.exists_left fun x => h x

theorem bupd_left {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop} {pc : BitVec 64}
    {P Q : SepPropCore A.view DivW} {post : BitVec 64 → SepPropCore A.view DivW}
    (hupd : P ⊢ₛ |==>ₛ Q) (hr : ReachesEff A onExit pc Q post) :
    ReachesEff A onExit pc P post := by
  unfold ReachesEff at hr ⊢
  exact ExecAtEff.bupd_left
    (Entails.trans (sepConj_mono_left _ hupd) (bupd_frame_r Q _)) hr

end ReachesEff

/-! ### Exact Erased-Mode Equivalence (`Reaches ↔ ReachesEff`) -/

section ErasedEquiv

variable {M : Machine} {Regs DivW : Type}

theorem effErased_elim_execAt (A : LinuxModelArch M Regs DivW)
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} :
    (effErased (V := A.view) (DivW := DivW) -∗ₛ ExecAt A onExit pc) ⊢ₛ ExecAt A onExit pc :=
  effErased_elim_execAtRawCore A

theorem effErased_execAt_to_execAtEff (A : LinuxModelArch M Regs DivW)
    (stepEffects : M.State → M.State → List (AsmCore.Effect DivW))
    (hstatus : A.view.stateStatus = M.statusOf) (hos : A.view.stateOs = M.osOf)
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} :
    (effErased (V := A.view) (DivW := DivW) ∗ₛ ExecAt A onExit pc) ⊢ₛ
      ExecAtEff (A.toEffArch stepEffects) (fun out _ => onExit out) pc :=
  effErased_execAtRawCore_to_execAtEffRawCore A stepEffects hstatus hos

theorem execAtEff_to_execAt (A : LinuxModelArch M Regs DivW)
    (stepEffects : M.State → M.State → List (AsmCore.Effect DivW))
    (hstatus : A.view.stateStatus = M.statusOf) (hos : A.view.stateOs = M.osOf)
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64} :
    ExecAtEff (A.toEffArch stepEffects) (fun out _ => onExit out) pc ⊢ₛ
      ExecAt A onExit pc :=
  execAtEffRawCore_to_execAtRawCore A stepEffects hstatus hos

theorem reaches_to_reachesEff_erased (A : LinuxModelArch M Regs DivW)
    (stepEffects : M.State → M.State → List (AsmCore.Effect DivW))
    (hstatus : A.view.stateStatus = M.statusOf) (hos : A.view.stateOs = M.osOf)
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepPropCore A.view DivW} {post : BitVec 64 → SepPropCore A.view DivW}
    (h : Reaches A onExit pc P post) :
    ReachesEff (A.toEffArch stepEffects) (fun out _ => onExit out) pc
      (effErased ∗ₛ P) post := by
  unfold Reaches at h
  unfold ReachesEff
  have hcont :
      (∀ₛ pc', post pc' -∗ₛ ExecAtEff (A.toEffArch stepEffects) (fun out _ => onExit out) pc') ⊢ₛ
      (∀ₛ pc', post pc' -∗ₛ ExecAt A onExit pc') := by
    refine sepForall_intro fun pc' => sepImp_intro ?_
    exact Entails.trans (sepConj_mono_left _ (sepForall_elim _ pc'))
      (Entails.trans (sepImp_elim Entails.rfl) (execAtEff_to_execAt A stepEffects hstatus hos))
  refine Entails.trans (Entails.of_eq (sepConj_assoc effErased P _)) ?_
  refine Entails.trans (sepConj_mono_right effErased (Entails.trans (sepConj_mono_right P hcont) h)) ?_
  exact effErased_execAt_to_execAtEff A stepEffects hstatus hos

theorem reaches_of_reachesEff_erased (A : LinuxModelArch M Regs DivW)
    (stepEffects : M.State → M.State → List (AsmCore.Effect DivW))
    (hstatus : A.view.stateStatus = M.statusOf) (hos : A.view.stateOs = M.osOf)
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepPropCore A.view DivW} {post : BitVec 64 → SepPropCore A.view DivW}
    (h : ReachesEff (A.toEffArch stepEffects) (fun out _ => onExit out) pc
      (effErased ∗ₛ P) post) :
    Reaches A onExit pc P post := by
  unfold Reaches
  unfold ReachesEff at h
  refine Entails.trans ?_ (effErased_elim_execAt A)
  refine sepImp_intro ?_
  have hdup : effErased (V := A.view) (DivW := DivW) ⊢ₛ (effErased ∗ₛ effErased) :=
    Entails.of_eq (pers_dup effErased)
  have hcont :
      (effErased ∗ₛ (∀ₛ pc', post pc' -∗ₛ ExecAt A onExit pc')) ⊢ₛ
      (∀ₛ pc', post pc' -∗ₛ ExecAtEff (A.toEffArch stepEffects) (fun out _ => onExit out) pc') := by
    refine sepForall_intro fun pc' => sepImp_intro ?_
    rw [sepConj_assoc]
    refine Entails.trans (sepConj_mono_right effErased
      (Entails.trans (sepConj_mono_left _ (sepForall_elim _ pc')) (sepImp_elim Entails.rfl))) ?_
    exact effErased_execAt_to_execAtEff A stepEffects hstatus hos
  refine Entails.trans (sepConj_mono_right _ hdup) ?_
  have hrearr :
      ((P ∗ₛ (∀ₛ pc', post pc' -∗ₛ ExecAt A onExit pc')) ∗ₛ (effErased ∗ₛ effErased)) ⊢ₛ
      ((effErased ∗ₛ P) ∗ₛ (effErased ∗ₛ (∀ₛ pc', post pc' -∗ₛ ExecAt A onExit pc'))) := by
    have h1 :
        ((P ∗ₛ (∀ₛ pc', post pc' -∗ₛ ExecAt A onExit pc')) ∗ₛ (effErased ∗ₛ effErased)) ⊢ₛ
        (effErased ∗ₛ ((P ∗ₛ (∀ₛ pc', post pc' -∗ₛ ExecAt A onExit pc')) ∗ₛ effErased)) := by
      rw [sepConj_comm (P ∗ₛ _) (effErased ∗ₛ effErased), sepConj_assoc]
      exact sepConj_mono_right effErased (by rw [sepConj_comm]; exact Entails.rfl)
    refine Entails.trans h1 ?_
    rw [sepConj_assoc P]
    have h2 :
        (effErased ∗ₛ (P ∗ₛ ((∀ₛ pc', post pc' -∗ₛ ExecAt A onExit pc') ∗ₛ effErased))) ⊢ₛ
        ((effErased ∗ₛ P) ∗ₛ (effErased ∗ₛ (∀ₛ pc', post pc' -∗ₛ ExecAt A onExit pc'))) := by
      rw [← sepConj_assoc effErased P]
      exact sepConj_mono_right _ (by rw [sepConj_comm]; exact Entails.rfl)
    exact h2
  refine Entails.trans hrearr ?_
  refine Entails.trans (sepConj_mono_right _ hcont) ?_
  exact Entails.trans h (execAtEff_to_execAt A stepEffects hstatus hos)

theorem reaches_iff_reachesEff_erased (A : LinuxModelArch M Regs DivW)
    (stepEffects : M.State → M.State → List (AsmCore.Effect DivW))
    (hstatus : A.view.stateStatus = M.statusOf) (hos : A.view.stateOs = M.osOf)
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepPropCore A.view DivW} {post : BitVec 64 → SepPropCore A.view DivW} :
    Reaches A onExit pc P post ↔
      ReachesEff (A.toEffArch stepEffects) (fun out _ => onExit out) pc
        (effErased ∗ₛ P) post :=
  ⟨reaches_to_reachesEff_erased A stepEffects hstatus hos,
   reaches_of_reachesEff_erased A stepEffects hstatus hos⟩

end ErasedEquiv

end CoreEffects

/-! ## Disjoint Memory Wand Extraction & Discarded-`tpidr` Elimination -/

section TpidrAndWandExtract

local infixr:60 " ∗ₛ " => sepConj
local infixr:55 " -∗ₛ " => sepImp
local infixr:62 " ∧ₛ " => sepAnd
local infixr:58 " ∨ₛ " => sepOr
local notation "⌜" φ "⌝ₛ" => pure φ
local notation:max "□ₛ " P:75 => pers P
local prefix:70 "|==>ₛ " => bupd
local infix:50 " ⊢ₛ " => Entails

variable {State Regs DivW : Type} {V : LinuxCpuView State Regs}

private instance cmraOpAssoc {α : Type} [Iris.CMRA α] : Std.Associative (α := α) (· • ·) where
  assoc a b c := (Iris.ORA.assoc (x := a) (y := b) (z := c)).symm

private instance cmraOpComm {α : Type} [Iris.CMRA α] : Std.Commutative (α := α) (· • ·) where
  comm a b := Iris.ORA.comm (x := a) (y := b)

private theorem validN_of_inc_core {α : Type} [Iris.CMRA α] {n : Nat} {a b : α}
    (h : a ≼ b) (hv : ✓{n} b) : ✓{n} a := by
  rcases h with ⟨c, hc⟩
  exact Iris.ORA.validN_op_left (hc ▸ hv)

private abbrev machineAuthWorldOomCore (V : LinuxCpuView State Regs) (DivW : Type)
    (allowOom : Bool) (s : State) : WorldURCore V DivW :=
  (authStateOomCore V allowOom s, Iris.UORA.unit)

private abbrev machineAuthWorldCore (V : LinuxCpuView State Regs) (DivW : Type) (s : State) :
    WorldURCore V DivW :=
  machineAuthWorldOomCore V DivW false s

private theorem dfrac_not_validN_own_one_op (dq : Iris.DFrac) :
    ¬ ✓{0} (Iris.DFrac.own 1 • dq) := by
  intro hv
  have hv' : ✓ (Iris.DFrac.own 1 • dq) := Iris.ORA.Discrete.discrete_valid hv
  cases dq with
  | own q =>
    have hle : (1 : Iris.Qp).val + q.val ≤ 1 := hv'
    have hpos : 0 < q.val := q.property
    have h1 : (1 : Iris.Qp).val = 1 := rfl
    grind
  | discard =>
    have hlt : (1 : Iris.Qp).val < 1 := hv'
    have h1 : (1 : Iris.Qp).val = 1 := rfl
    grind
  | ownDiscard q =>
    have hlt : (1 : Iris.Qp).val + q.val < 1 := hv'
    have hpos : 0 < q.val := q.property
    have h1 : (1 : Iris.Qp).val = 1 := rfl
    grind

@[expose] def stripTpidrFrag (f : MachineFragCore Regs LinuxUR) : MachineFragCore Regs LinuxUR :=
  { f with tpidr := none }

@[expose] def coreTpidrFrag (f : MachineFragCore Regs LinuxUR) : MachineFragCore Regs LinuxUR :=
  { f with tpidr := Iris.ORA.core f.tpidr }

/-- Clear the `tpidr` fragment field of a `WorldURCore` element while preserving all other fields. -/
@[expose] def stripTpidrCore (V : LinuxCpuView State Regs) (DivW : Type)
    (w : WorldURCore V DivW) : WorldURCore V DivW :=
  (⟨w.1.auth, stripTpidrFrag w.1.frag⟩, w.2)

/-- Apply `CMRA.core` solely to the `tpidr` fragment field (clearing `.own` while keeping `.discarded`). -/
@[expose] def coreTpidrCore (V : LinuxCpuView State Regs) (DivW : Type)
    (w : WorldURCore V DivW) : WorldURCore V DivW :=
  (⟨w.1.auth, coreTpidrFrag w.1.frag⟩, w.2)

private theorem dfracAgreeOptRel_none (tp : BitVec 64) : DfracAgreeOptRel tp none := trivial

private theorem dfracAgreeOptRel_core {tp : BitVec 64}
    {x : Option (Iris.DFrac × Iris.Agree (DiscreteVal (BitVec 64)))}
    (h : DfracAgreeOptRel tp x) : DfracAgreeOptRel tp (Iris.ORA.core x) := by
  cases x with
  | none => trivial
  | some p =>
      rcases p with ⟨dq, ag⟩
      cases dq with
      | own q => trivial
      | discard => exact h
      | ownDiscard q => exact ⟨trivial, h.2⟩

theorem stripTpidrCore_validN {n : Nat} {w : WorldURCore V DivW} (hv : ✓{n} w) :
    ✓{n} (stripTpidrCore V DivW w) := by
  refine ⟨?_, hv.2⟩
  rcases w with ⟨⟨auth, frag⟩, rest⟩
  cases auth with
  | none =>
      rcases hv.1 with ⟨s, hva, hsig, hrel⟩
      exact ⟨s, hva, hsig, hrel.1, trivial, hrel.2.2.1, hrel.2.2.2⟩
  | some p =>
      rcases p with ⟨dq, a⟩
      rcases hv.1 with ⟨hdq, s, hdist, hva, hsig, hrel⟩
      exact ⟨hdq, s, hdist, hva, hsig, hrel.1, trivial, hrel.2.2.1, hrel.2.2.2⟩

theorem coreTpidrCore_validN {n : Nat} {w : WorldURCore V DivW} (hv : ✓{n} w) :
    ✓{n} (coreTpidrCore V DivW w) := by
  refine ⟨?_, hv.2⟩
  rcases w with ⟨⟨auth, frag⟩, rest⟩
  cases auth with
  | none =>
      rcases hv.1 with ⟨s, hva, hsig, hrel⟩
      exact ⟨s, hva, hsig, hrel.1, dfracAgreeOptRel_core hrel.2.1, hrel.2.2.1, hrel.2.2.2⟩
  | some p =>
      rcases p with ⟨dq, a⟩
      rcases hv.1 with ⟨hdq, s, hdist, hva, hsig, hrel⟩
      exact ⟨hdq, s, hdist, hva, hsig, hrel.1, dfracAgreeOptRel_core hrel.2.1, hrel.2.2.1, hrel.2.2.2⟩

private theorem stripTpidrCore_op (w1 w2 : WorldURCore V DivW) :
    stripTpidrCore V DivW (w1 • w2) = stripTpidrCore V DivW w1 • stripTpidrCore V DivW w2 := by
  rcases w1 with ⟨⟨a1, f1⟩, r1⟩
  rcases w2 with ⟨⟨a2, f2⟩, r2⟩
  apply Prod.ext
  · change (⟨a1 • a2, stripTpidrFrag (f1 • f2)⟩ : MachineURCore V) =
      ⟨a1 • a2, stripTpidrFrag f1 • stripTpidrFrag f2⟩
    rfl
  · rfl

private theorem core_tpidr_val_eq (x : Option (Iris.DFrac × Iris.Agree (DiscreteVal (BitVec 64)))) :
    Iris.ORA.core x = match x with
      | none => none
      | some (.own _, _) => none
      | some (.discard, ag) => some (.discard, ag)
      | some (.ownDiscard _, ag) => some (.discard, ag) := by
  cases x with
  | none => rfl
  | some p =>
      rcases p with ⟨dq, ag⟩
      cases dq <;> rfl

private theorem core_tpidr_op_of_rel {tp : BitVec 64}
    {a b : Option (Iris.DFrac × Iris.Agree (DiscreteVal (BitVec 64)))}
    (h : DfracAgreeOptRel tp (a • b)) :
    Iris.ORA.core (a • b) = Iris.ORA.core a • Iris.ORA.core b := by
  have ha := dfracAgreeOptRel_mono_left h
  have hb := dfracAgreeOptRel_mono_left (by rw [Iris.ORA.comm]; exact h)
  cases a with
  | none => rw [core_tpidr_val_eq none]; rfl
  | some pa =>
      cases b with
      | none =>
          rw [core_tpidr_val_eq none]
          change Iris.ORA.core (some pa) = Iris.ORA.core (some pa) • (none : Option _)
          rw [Iris.ORA.comm]; exact (Iris.UORA.unit_left_id (x := Iris.ORA.core (some pa))).symm
      | some pb =>
          rcases pa with ⟨d1, ag1⟩
          rcases pb with ⟨d2, ag2⟩
          have hag1 : ag1 = Iris.toAgree (DiscreteVal.mk tp) := ha.2
          have hag2 : ag2 = Iris.toAgree (DiscreteVal.mk tp) := hb.2
          subst hag1; subst hag2
          change Iris.ORA.core (some (d1 • d2,
            (Iris.toAgree (DiscreteVal.mk tp)) • (Iris.toAgree (DiscreteVal.mk tp)))) = _
          rw [Iris.Agree.idemp]
          cases d1 <;> cases d2 <;>
            simp [core_tpidr_val_eq, Iris.ORA.op, Iris.optionOp, Iris.DFrac.op] <;>
            exact Iris.Agree.idemp.symm

private theorem coreTpidrCore_op_of_validN {n : Nat} {w1 w2 : WorldURCore V DivW}
    (hv : ✓{n} (w1 • w2)) :
    coreTpidrCore V DivW (w1 • w2) = coreTpidrCore V DivW w1 • coreTpidrCore V DivW w2 := by
  have hrel_t : ∃ tp : BitVec 64, DfracAgreeOptRel tp (w1.1.frag.tpidr • w2.1.frag.tpidr) := by
    have hv1 : ✓{n} (w1.1 • w2.1) := hv.1
    rcases hm : (w1.1 • w2.1) with ⟨ma, mf⟩
    have hmf : mf = w1.1.frag • w2.1.frag := (congrArg Iris.View.frag hm).symm
    rw [hm] at hv1
    cases ma with
    | none =>
        rcases hv1 with ⟨s, _, _, hrel⟩
        rw [hmf] at hrel
        exact ⟨V.stateTpidr s.val.1, hrel.2.1⟩
    | some pa =>
        rcases hv1 with ⟨_, s, _, _, _, hrel⟩
        rw [hmf] at hrel
        exact ⟨V.stateTpidr s.val.1, hrel.2.1⟩
  rcases hrel_t with ⟨tp, htp⟩
  rcases w1 with ⟨⟨a1, f1⟩, r1⟩
  rcases w2 with ⟨⟨a2, f2⟩, r2⟩
  apply Prod.ext
  · change (⟨a1 • a2, coreTpidrFrag (f1 • f2)⟩ : MachineURCore V) =
      ⟨a1 • a2, coreTpidrFrag f1 • coreTpidrFrag f2⟩
    congr 1
    apply MachineFragCore.ext
    · rfl
    · exact core_tpidr_op_of_rel htp
    · rfl
    · rfl
    · rfl
    · rfl
  · rfl

private theorem stripTpidrCore_dist {n : Nat} {w1 w2 : WorldURCore V DivW}
    (h : Iris.OFE.Dist n w1 w2) :
    Iris.OFE.Dist n (stripTpidrCore V DivW w1) (stripTpidrCore V DivW w2) := by
  have heq : w1 = w2 := Iris.OFE.Discrete.discrete_0 (h.le (Nat.zero_le n))
  subst heq
  exact .rfl

private theorem coreTpidrCore_dist {n : Nat} {w1 w2 : WorldURCore V DivW}
    (h : Iris.OFE.Dist n w1 w2) :
    Iris.OFE.Dist n (coreTpidrCore V DivW w1) (coreTpidrCore V DivW w2) := by
  have heq : w1 = w2 := Iris.OFE.Discrete.discrete_0 (h.le (Nat.zero_le n))
  subst heq
  exact .rfl

private theorem stripTpidrCore_core (w : WorldURCore V DivW) :
    stripTpidrCore V DivW (Iris.ORA.core w) = Iris.ORA.core (stripTpidrCore V DivW w) := by
  rcases w with ⟨⟨a, f⟩, r⟩
  apply Prod.ext
  · change (⟨Iris.ORA.core a, stripTpidrFrag (Iris.ORA.core f)⟩ : MachineURCore V) =
      ⟨Iris.ORA.core a, Iris.ORA.core (stripTpidrFrag f)⟩
    rfl
  · rfl

private theorem coreTpidrCore_core (w : WorldURCore V DivW) :
    coreTpidrCore V DivW (Iris.ORA.core w) = Iris.ORA.core (coreTpidrCore V DivW w) := by
  rcases w with ⟨⟨a, f⟩, r⟩
  apply Prod.ext
  · change (⟨Iris.ORA.core a, coreTpidrFrag (Iris.ORA.core f)⟩ : MachineURCore V) =
      ⟨Iris.ORA.core a, Iris.ORA.core (coreTpidrFrag f)⟩
    rfl
  · rfl

private theorem core_le_coreTpidrCore (w : WorldURCore V DivW) :
    Iris.ORA.core w ≼ coreTpidrCore V DivW w := by
  refine ⟨coreTpidrCore V DivW w, ?_⟩
  rcases w with ⟨⟨a, f⟩, r⟩
  apply Prod.ext
  · change (⟨a, coreTpidrFrag f⟩ : MachineURCore V) =
      ⟨Iris.ORA.core a • a, Iris.ORA.core f • coreTpidrFrag f⟩
    congr 1
    · exact (Iris.ORA.core_op a).symm
    · apply MachineFragCore.ext
      · exact (Iris.ORA.core_op f.regs).symm
      · have h1 := Iris.ORA.core_op (Iris.ORA.core f.tpidr)
        rw [Iris.ORA.core_idem] at h1
        exact h1.symm
      · exact (Iris.ORA.core_op f.dataMem).symm
      · exact (Iris.ORA.core_op f.codeMem).symm
      · exact (Iris.ORA.core_op f.exclBound).symm
      · exact (Iris.ORA.core_op f.os).symm
  · exact (Iris.ORA.core_op r).symm

private theorem unit_right_id_core {α : Type} [Iris.UCMRA α] (x : α) : x • Iris.UORA.unit = x := by
  rw [Iris.ORA.comm]; exact Iris.UORA.unit_left_id

private theorem opt_op_none_right {α : Type} [Iris.CMRA α] (x : Option α) : x • (none : Option α) = x := by
  cases x <;> rfl

private theorem stripTpidrCore_le_coreTpidrCore (w : WorldURCore V DivW) :
    stripTpidrCore V DivW w ≼ coreTpidrCore V DivW w := by
  let fTp : MachineFragCore Regs LinuxUR := { tpidr := Iris.ORA.core w.1.frag.tpidr, os := {} }
  refine ⟨machineFragWorldCore V DivW fTp, ?_⟩
  rcases w with ⟨⟨a, f⟩, r⟩
  apply Prod.ext
  · change (⟨a, coreTpidrFrag f⟩ : MachineURCore V) =
      ⟨a • (none : Option _), stripTpidrFrag f • fTp⟩
    congr 1
    · exact (unit_right_id_core a).symm
    · apply MachineFragCore.ext
      · exact (unit_right_id_core f.regs).symm
      · exact (Iris.UORA.unit_left_id (x := Iris.ORA.core f.tpidr)).symm
      · exact (unit_right_id_core f.dataMem).symm
      · exact (unit_right_id_core f.codeMem).symm
      · exact (unit_right_id_core f.exclBound).symm
      · exact (unit_right_id_core f.os).symm
  · exact (unit_right_id_core r).symm

/-- `P` does not depend on any `tpidr` ownership (preserved by `stripTpidrCore`). -/
@[expose] def NoTpidrUPredCore (V : LinuxCpuView State Regs) (DivW : Type)
    (P : Iris.UPred (WorldURCore V DivW)) : Prop :=
  ∀ (n : Nat) (w : WorldURCore V DivW) (hv : ✓{n} w),
    P n ⟨w, hv⟩ → P n ⟨stripTpidrCore V DivW w, stripTpidrCore_validN hv⟩

/-- `P` does not require `.own` ownership on `tpidr` (preserved by `coreTpidrCore`). -/
@[expose] def NoTpidrOwnUPredCore (V : LinuxCpuView State Regs) (DivW : Type)
    (P : Iris.UPred (WorldURCore V DivW)) : Prop :=
  ∀ (n : Nat) (w : WorldURCore V DivW) (hv : ✓{n} w),
    P n ⟨w, hv⟩ → P n ⟨coreTpidrCore V DivW w, coreTpidrCore_validN hv⟩

class SepNoTpidr (P : SepPropCore V DivW) : Prop where
  noTpidr : NoTpidrUPredCore V DivW P.toU

class SepNoTpidrOwn (P : SepPropCore V DivW) : Prop where
  noTpidrOwn : NoTpidrOwnUPredCore V DivW P.toU

theorem SepNoTpidr.of_bientails {P Q : SepPropCore V DivW} (h1 : P ⊢ₛ Q) (h2 : Q ⊢ₛ P)
    [hq : SepNoTpidr Q] : SepNoTpidr P where
  noTpidr n w hv hp :=
    h2 n ⟨stripTpidrCore V DivW w, stripTpidrCore_validN hv⟩ (hq.noTpidr n w hv (h1 n ⟨w, hv⟩ hp))

theorem SepNoTpidrOwn.of_bientails {P Q : SepPropCore V DivW} (h1 : P ⊢ₛ Q) (h2 : Q ⊢ₛ P)
    [hq : SepNoTpidrOwn Q] : SepNoTpidrOwn P where
  noTpidrOwn n w hv hp :=
    h2 n ⟨coreTpidrCore V DivW w, coreTpidrCore_validN hv⟩ (hq.noTpidrOwn n w hv (h1 n ⟨w, hv⟩ hp))

private theorem sep_exact_split {M : Type} [Iris.UCMRA M] [Iris.OFE.Discrete M]
    {P Q : Iris.UPred M} {n : Nat} {w : M} {hv : ✓{n} w}
    (h : iprop(P ∗ Q) n ⟨w, hv⟩) :
    ∃ (x1 x2 : M) (heq : w = x1 • x2),
      P n ⟨x1, Iris.ORA.validN_op_left (heq ▸ hv)⟩ ∧
      Q n ⟨x2, Iris.ORA.validN_op_right (heq ▸ hv)⟩ := by
  rcases h with ⟨x1, x2, hord, hp, hq⟩
  obtain ⟨r, hr⟩ := Iris.OrdIncN.ordN_incN hord
  have heq : w = x1 • (x2 • r) :=
    (Iris.OFE.Discrete.discrete_0 (hr.le (Nat.zero_le n))).trans
      (Iris.ORA.assoc (x := x1) (y := x2) (z := r)).symm
  have hv_op : ✓{n} (x1 • (x2 • r)) := heq ▸ hv
  have hq' : Q n ⟨x2 • r, Iris.ORA.validN_op_right hv_op⟩ :=
    Iris.UPred.mono Q hq (Iris.IncOrd.incN_ordN (Iris.ORA.incN_op_left n x2 r)) (Nat.le_refl n)
  exact ⟨x1, x2 • r, heq, hp, hq'⟩

private theorem ownM_exact_split {M : Type} [Iris.UCMRA M] [Iris.OFE.Discrete M]
    {a : M} {n : Nat} {w : M} {hv : ✓{n} w}
    (h : (UPred.ownM a) n ⟨w, hv⟩) : ∃ z : M, w = a • z := by
  obtain ⟨z, hz⟩ := Iris.OrdIncN.ordN_incN h
  exact ⟨z, Iris.OFE.Discrete.discrete_0 (hz.le (Nat.zero_le n))⟩

instance sepNoTpidrOwn_of_sepNoTpidr (P : SepPropCore V DivW) [h : SepNoTpidr P] :
    SepNoTpidrOwn P where
  noTpidrOwn n w hv hp :=
    Iris.UPred.mono P.toU (h.noTpidr n w hv hp)
      (Iris.IncOrd.incN_ordN (Iris.ORA.incN_of_inc n (stripTpidrCore_le_coreTpidrCore w))) (Nat.le_refl n)

instance sepNoTpidrOwn_of_sepPersistent (P : SepPropCore V DivW) [h : SepPersistent P] :
    SepNoTpidrOwn P where
  noTpidrOwn n w hv hp := by
    have hcore : P.toU n ⟨Iris.ORA.core w, Iris.ORA.validN_core hv⟩ := h.persistent n ⟨w, hv⟩ hp
    exact Iris.UPred.mono P.toU hcore
      (Iris.IncOrd.incN_ordN (Iris.ORA.incN_of_inc n (core_le_coreTpidrCore w))) (Nat.le_refl n)

theorem sepNoTpidr_of_ownM {a : WorldURCore V DivW} (ha : stripTpidrCore V DivW a = a) :
    SepNoTpidr (⟨UPred.ownM a⟩ : SepPropCore V DivW) where
  noTpidr n w hv hord := by
    obtain ⟨z, hz⟩ := Iris.OrdIncN.ordN_incN hord
    refine Iris.IncOrd.incN_ordN ⟨stripTpidrCore V DivW z, ?_⟩
    have h1 := stripTpidrCore_dist hz
    rwa [stripTpidrCore_op, ha] at h1

theorem sepNoTpidr_of_ownFrag {f : MachineFragCore Regs LinuxUR} (hf : f.tpidr = none) :
    SepNoTpidr (ownFragSep (V := V) (DivW := DivW) f) :=
  sepNoTpidr_of_ownM (by
    apply Prod.ext
    · change (⟨none, stripTpidrFrag f⟩ : MachineURCore V) = ⟨none, f⟩
      congr 1
      apply MachineFragCore.ext <;> simp [stripTpidrFrag, hf]
    · rfl)

instance sepNoTpidr_emp : SepNoTpidr (emp (V := V) (DivW := DivW)) :=
  sepNoTpidr_of_ownM rfl

instance sepNoTpidr_pure (φ : Prop) : SepNoTpidr (pure (V := V) (DivW := DivW) φ) where
  noTpidr _ _ _ h := h

instance sepNoTpidr_regsOwn (rb : Regs) : SepNoTpidr (regsOwn (V := V) (DivW := DivW) rb) :=
  sepNoTpidr_of_ownFrag rfl

instance sepNoTpidr_ptsTo (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) :
    SepNoTpidr (ptsTo (V := V) (DivW := DivW) addr dq bs) :=
  sepNoTpidr_of_ownFrag rfl

instance sepNoTpidr_ptsToUninit (addr : BitVec 64) (len : Nat) :
    SepNoTpidr (ptsToUninit (V := V) (DivW := DivW) addr len) :=
  sepNoTpidr_of_ownFrag rfl

instance sepNoTpidr_codeAt (addr : BitVec 64) (bs : List (BitVec 8)) :
    SepNoTpidr (codeAt (V := V) (DivW := DivW) addr bs) :=
  sepNoTpidr_of_ownFrag rfl

instance sepNoTpidr_vaSlotsAt (g : VaGranularity) (k : Nat) :
    SepNoTpidr (vaSlotsAt (V := V) (DivW := DivW) g k) :=
  sepNoTpidr_of_ownFrag rfl

instance sepNoTpidr_brkOwn (brkStart brk : BitVec 64) :
    SepNoTpidr (brkOwn (V := V) (DivW := DivW) brkStart brk) :=
  sepNoTpidr_of_ownFrag rfl

instance sepNoTpidr_brkUnmapped (lo hi : Nat) :
    SepNoTpidr (brkUnmapped (V := V) (DivW := DivW) lo hi) :=
  sepNoTpidr_of_ownFrag rfl
instance sepNoTpidr_physMem (bytes : Nat) :
    SepNoTpidr (physMem (V := V) (DivW := DivW) bytes) :=
  sepNoTpidr_of_ownFrag rfl

instance sepNoTpidr_fdOwn (fd : BitVec 64) (dq : Dfrac) (entry : FdEntry) :
    SepNoTpidr (fdOwn (V := V) (DivW := DivW) fd dq entry) :=
  sepNoTpidr_of_ownFrag rfl

instance sepNoTpidr_fdCredit (k : Nat) :
    SepNoTpidr (fdCredit (V := V) (DivW := DivW) k) :=
  sepNoTpidr_of_ownFrag rfl

instance sepNoTpidr_stdinStream (bs : List (BitVec 8)) :
    SepNoTpidr (stdinStream (V := V) (DivW := DivW) bs) :=
  sepNoTpidr_of_ownFrag rfl

instance sepNoTpidr_stdinInteractive (pos : Nat) (avail : List (BitVec 8)) (queue : List (List (BitVec 8)))
    (kIn kOut kErr : StdioKind) (closed : BitVec 3) (allBytes : Option (List (BitVec 8))) :
    SepNoTpidr (stdinInteractive (V := V) (DivW := DivW) pos avail queue kIn kOut kErr closed allBytes) :=
  sepNoTpidr_of_ownFrag rfl

instance sepNoTpidr_channelTrace (evs : List StdioChannelEvent) :
    SepNoTpidr (channelTrace (V := V) (DivW := DivW) evs) :=
  sepNoTpidr_of_ownFrag rfl

instance sepNoTpidr_stdoutStream (bs : List (BitVec 8)) :
    SepNoTpidr (stdoutStream (V := V) (DivW := DivW) bs) :=
  sepNoTpidr_of_ownFrag rfl

instance sepNoTpidr_stderrStream (bs : List (BitVec 8)) :
    SepNoTpidr (stderrStream (V := V) (DivW := DivW) bs) :=
  sepNoTpidr_of_ownFrag rfl

instance sepNoTpidr_fsEntries (dq : Dfrac) (entries : FsPath → Option FsEntry) :
    SepNoTpidr (fsEntries (V := V) (DivW := DivW) dq entries) :=
  sepNoTpidr_of_ownFrag rfl

instance sepNoTpidr_ptsToLazyFree (addr : BitVec 64) (len : Nat) :
    SepNoTpidr (ptsToLazyFree (V := V) (DivW := DivW) addr len) :=
  sepNoTpidr_of_ownFrag rfl

instance sepNoTpidr_protNoneRange (addr : BitVec 64) (len : Nat) :
    SepNoTpidr (protNoneRange (V := V) (DivW := DivW) addr len) :=
  sepNoTpidr_of_ownFrag rfl

instance sepNoTpidr_anonRange (addr : BitVec 64) (len : Nat) :
    SepNoTpidr (anonRange (V := V) (DivW := DivW) addr len) :=
  sepNoTpidr_of_ownFrag rfl

instance sepNoTpidr_vmaTokenAt (g : VaGranularity) (addr : BitVec 64) (size : Nat) :
    SepNoTpidr (vmaTokenAt (V := V) (DivW := DivW) g addr size) :=
  sepNoTpidr_of_ownFrag rfl

instance sepNoTpidr_sigActionsOwn (acts : BitVec 32 → SigAction) :
    SepNoTpidr (sigActionsOwn (V := V) (DivW := DivW) acts) :=
  sepNoTpidr_of_ownFrag rfl

instance sepNoTpidr_sigAltStackOwn (sas : SigAltStack) :
    SepNoTpidr (sigAltStackOwn (V := V) (DivW := DivW) sas) :=
  sepNoTpidr_of_ownFrag rfl

instance sepNoTpidr_sigMaskOwn (mask : BitVec 64) :
    SepNoTpidr (sigMaskOwn (V := V) (DivW := DivW) mask) :=
  sepNoTpidr_of_ownFrag rfl

instance sepNoTpidr_sigPendingOwn (pend : BitVec 64) :
    SepNoTpidr (sigPendingOwn (V := V) (DivW := DivW) pend) :=
  sepNoTpidr_of_ownFrag rfl

instance sepNoTpidr_exclFuel (k : Nat) :
    SepNoTpidr (exclFuel (V := V) (DivW := DivW) k) :=
  sepNoTpidr_of_ownFrag rfl

instance sepNoTpidr_sepConj (P Q : SepPropCore V DivW) [hP : SepNoTpidr P] [hQ : SepNoTpidr Q] :
    SepNoTpidr (P ∗ₛ Q) where
  noTpidr n w hv h := by
    obtain ⟨w1, w2, heq, hp, hq⟩ := sep_exact_split h
    have hv12 : ✓{n} (w1 • w2) := heq ▸ hv
    refine ⟨stripTpidrCore V DivW w1, stripTpidrCore V DivW w2, ?_,
      hP.noTpidr n w1 (Iris.ORA.validN_op_left hv12) hp,
      hQ.noTpidr n w2 (Iris.ORA.validN_op_right hv12) hq⟩
    exact Iris.ORA.ordN_of_dist (Iris.OFE.Dist.of_eq
      ((stripTpidrCore_op w1 w2).symm.trans (congrArg (stripTpidrCore V DivW) heq.symm)))

instance sepNoTpidrOwn_sepConj (P Q : SepPropCore V DivW)
    [hP : SepNoTpidrOwn P] [hQ : SepNoTpidrOwn Q] :
    SepNoTpidrOwn (P ∗ₛ Q) where
  noTpidrOwn n w hv h := by
    obtain ⟨w1, w2, heq, hp, hq⟩ := sep_exact_split h
    have hv12 : ✓{n} (w1 • w2) := heq ▸ hv
    refine ⟨coreTpidrCore V DivW w1, coreTpidrCore V DivW w2, ?_,
      hP.noTpidrOwn n w1 (Iris.ORA.validN_op_left hv12) hp,
      hQ.noTpidrOwn n w2 (Iris.ORA.validN_op_right hv12) hq⟩
    exact Iris.ORA.ordN_of_dist (Iris.OFE.Dist.of_eq
      ((coreTpidrCore_op_of_validN hv12).symm.trans (congrArg (coreTpidrCore V DivW) heq.symm)))

instance sepNoTpidr_sepOr (P Q : SepPropCore V DivW) [hP : SepNoTpidr P] [hQ : SepNoTpidr Q] :
    SepNoTpidr (P ∨ₛ Q) where
  noTpidr n w hv h := h.elim (fun hp => Or.inl (hP.noTpidr n w hv hp)) (fun hq => Or.inr (hQ.noTpidr n w hv hq))

instance sepNoTpidrOwn_sepOr (P Q : SepPropCore V DivW) [hP : SepNoTpidrOwn P] [hQ : SepNoTpidrOwn Q] :
    SepNoTpidrOwn (P ∨ₛ Q) where
  noTpidrOwn n w hv h := h.elim (fun hp => Or.inl (hP.noTpidrOwn n w hv hp)) (fun hq => Or.inr (hQ.noTpidrOwn n w hv hq))

instance sepNoTpidr_sepAnd (P Q : SepPropCore V DivW) [hP : SepNoTpidr P] [hQ : SepNoTpidr Q] :
    SepNoTpidr (P ∧ₛ Q) where
  noTpidr n w hv h := ⟨hP.noTpidr n w hv h.1, hQ.noTpidr n w hv h.2⟩

instance sepNoTpidrOwn_sepAnd (P Q : SepPropCore V DivW) [hP : SepNoTpidrOwn P] [hQ : SepNoTpidrOwn Q] :
    SepNoTpidrOwn (P ∧ₛ Q) where
  noTpidrOwn n w hv h := ⟨hP.noTpidrOwn n w hv h.1, hQ.noTpidrOwn n w hv h.2⟩

instance sepNoTpidr_sepExists {α : Type} (Φ : α → SepPropCore V DivW) [hΦ : ∀ x, SepNoTpidr (Φ x)] :
    SepNoTpidr (sepExists Φ) where
  noTpidr n w hv := by
    rintro ⟨_, ⟨x, rfl⟩, hx⟩
    exact ⟨(Φ x).toU, ⟨x, rfl⟩, (hΦ x).noTpidr n w hv hx⟩

instance sepNoTpidrOwn_sepExists {α : Type} (Φ : α → SepPropCore V DivW) [hΦ : ∀ x, SepNoTpidrOwn (Φ x)] :
    SepNoTpidrOwn (sepExists Φ) where
  noTpidrOwn n w hv := by
    rintro ⟨_, ⟨x, rfl⟩, hx⟩
    exact ⟨(Φ x).toU, ⟨x, rfl⟩, (hΦ x).noTpidrOwn n w hv hx⟩

instance sepNoTpidr_sepForall {α : Type} (Φ : α → SepPropCore V DivW) [hΦ : ∀ x, SepNoTpidr (Φ x)] :
    SepNoTpidr (sepForall Φ) where
  noTpidr n w hv h := by
    rintro _ ⟨x, rfl⟩
    exact (hΦ x).noTpidr n w hv (h (Φ x).toU ⟨x, rfl⟩)

instance sepNoTpidrOwn_sepForall {α : Type} (Φ : α → SepPropCore V DivW) [hΦ : ∀ x, SepNoTpidrOwn (Φ x)] :
    SepNoTpidrOwn (sepForall Φ) where
  noTpidrOwn n w hv h := by
    rintro _ ⟨x, rfl⟩
    exact (hΦ x).noTpidrOwn n w hv (h (Φ x).toU ⟨x, rfl⟩)

instance sepNoTpidr_pers (P : SepPropCore V DivW) [hP : SepNoTpidr P] :
    SepNoTpidr (□ₛ P) where
  noTpidr n w hv hp := by
    have h1 : P.toU n ⟨stripTpidrCore V DivW (Iris.ORA.core w),
        stripTpidrCore_validN (Iris.ORA.validN_core hv)⟩ :=
      hP.noTpidr n (Iris.ORA.core w) (Iris.ORA.validN_core hv) hp
    exact Iris.UPred.mono P.toU h1
      (Iris.ORA.ordN_of_dist (Iris.OFE.Dist.of_eq (stripTpidrCore_core w))) (Nat.le_refl n)

private theorem dfracAgreeOptRel_core_op_discard {tp : BitVec 64}
    {x : Option (Iris.DFrac × Iris.Agree (DiscreteVal (BitVec 64)))}
    (h : DfracAgreeOptRel tp x) :
    DfracAgreeOptRel tp (Iris.ORA.core x • some (Iris.DFrac.discard, Iris.toAgree (DiscreteVal.mk tp))) := by
  cases x with
  | none =>
      exact ⟨trivial, rfl⟩
  | some p =>
      rcases p with ⟨dq, ag⟩
      cases dq with
      | own q =>
          exact ⟨trivial, rfl⟩
      | discard =>
          have hag : ag = Iris.toAgree (DiscreteVal.mk tp) := h.2
          subst hag
          change DfracAgreeOptRel tp
            (some (Iris.DFrac.discard, (Iris.toAgree (DiscreteVal.mk tp)) • (Iris.toAgree (DiscreteVal.mk tp))))
          rw [Iris.Agree.idemp]
          exact ⟨trivial, rfl⟩
      | ownDiscard q =>
          have hag : ag = Iris.toAgree (DiscreteVal.mk tp) := h.2
          subst hag
          change DfracAgreeOptRel tp
            (some (Iris.DFrac.discard, (Iris.toAgree (DiscreteVal.mk tp)) • (Iris.toAgree (DiscreteVal.mk tp))))
          rw [Iris.Agree.idemp]
          exact ⟨trivial, rfl⟩

private theorem dfracAgreeOptRel_discard_eq {tp sTp : BitVec 64}
    {x : Option (Iris.DFrac × Iris.Agree (DiscreteVal (BitVec 64)))}
    (h : DfracAgreeOptRel sTp (some (Iris.DFrac.discard, Iris.toAgree (DiscreteVal.mk tp)) • x)) :
    sTp = tp := by
  have h1 := dfracAgreeOptRel_mono_left h
  have heq : DiscreteVal.mk tp = DiscreteVal.mk sTp :=
    Iris.toAgree.inj (Iris.OFE.Dist.of_eq (n := 0) h1.2)
  exact (congrArg DiscreteVal.val heq).symm

/-- Eliminate a universally quantified discarded `tpidrOwn .discarded tp` threaded through `Reaches`
    when `P` does not require `.own` on `tpidr` (`SepNoTpidrOwn P`, automatic for `SepPersistent`
    contexts and all non-`tpidr` resources) and `post` does not depend on `tpidr` (`SepNoTpidr`). -/
private theorem reaches_elim_tpidr_strip_valid {M : Machine}
    (A : LinuxModelArch M Regs DivW) {allowOom : Bool} {tp0 : BitVec 64} {s' : M.State}
    {k3 : Nat} {x_cont y_Q y_tp z_tp y_pure z_si z_m' z_st' zm_rem : WorldURCore A.view DivW}
    (htp_cont : DfracAgreeOptRel tp0 x_cont.1.frag.tpidr)
    (hy_tp : y_tp = machineFragWorldCore A.view DivW (fragTpidrCore .discard tp0) • z_tp)
    (hz_si : z_si = z_m' • z_st')
    (hz_m' : z_m' = machineAuthWorldOomCore A.view DivW allowOom s' • zm_rem)
    (hvz3 : ✓{k3} (((stripTpidrCore A.view DivW x_cont • (y_Q • y_tp)) • y_pure) • z_si)) :
    ✓{k3} (((x_cont • stripTpidrCore A.view DivW y_Q) • stripTpidrCore A.view DivW y_pure) •
      stripTpidrCore A.view DivW z_si) := by
  let wTp : WorldURCore A.view DivW := machineFragWorldCore A.view DivW (fragTpidrCore .discard tp0)
  let x_cont' : WorldURCore A.view DivW := stripTpidrCore A.view DivW x_cont
  have hvz3_eq : ✓{k3} (((x_cont' • (y_Q • (wTp • z_tp))) • y_pure) •
      ((machineAuthWorldOomCore A.view DivW allowOom s' • zm_rem) • z_st')) := by
    rwa [hy_tp, hz_si, hz_m'] at hvz3
  have hv_s' : ✓{k3} (authStateOomCore A.view allowOom s' •
      (((x_cont'.1 • (y_Q.1 • (wTp.1 • z_tp.1))) • y_pure.1) • (zm_rem.1 • z_st'.1))) := by
    have h1 : ✓{k3} (((x_cont'.1 • (y_Q.1 • (wTp.1 • z_tp.1))) • y_pure.1) •
      ((authStateOomCore A.view allowOom s' • zm_rem.1) • z_st'.1)) := hvz3_eq.1
    have hperm :
        ((x_cont'.1 • (y_Q.1 • (wTp.1 • z_tp.1))) • y_pure.1) •
          ((authStateOomCore A.view allowOom s' • zm_rem.1) • z_st'.1) =
        authStateOomCore A.view allowOom s' •
          (((x_cont'.1 • (y_Q.1 • (wTp.1 • z_tp.1))) • y_pure.1) • (zm_rem.1 • z_st'.1)) := by ac_rfl
    exact hperm ▸ h1
  rcases hrest' : (((x_cont'.1 • (y_Q.1 • (wTp.1 • z_tp.1))) • y_pure.1) • (zm_rem.1 • z_st'.1))
    with ⟨restAuth', restFrag'⟩
  have hrestAuth' : restAuth' = none := by
    cases restAuth' with
    | none => rfl
    | some pa =>
        rcases pa with ⟨dq, _⟩
        rw [hrest'] at hv_s'
        dsimp only [Iris.ORA.ValidN, Iris.View.ValidN, Iris.ORA.op, Iris.View.Op,
          authStateOomCore, Iris.optionOp] at hv_s'
        exact False.elim (dfrac_not_validN_own_one_op dq (Iris.ORA.validN_of_le (Nat.zero_le k3) hv_s'.1))
  subst hrestAuth'
  have hview_s' : MachineViewRelCore A.view k3 (DiscreteVal.mk (s', allowOom)) restFrag' := by
    rw [hrest'] at hv_s'
    exact (Iris.View.auth_one_op_frag_validN_iff (R := MachineViewRelCore A.view) (n := k3)).mp hv_s'
  have hs'_tp : A.view.stateTpidr s' = tp0 := by
    have htp' := hview_s'.2.2.2.1
    have hfr' : restFrag' =
        (((x_cont'.1.frag • (y_Q.1.frag • (wTp.1.frag • z_tp.1.frag))) • y_pure.1.frag) •
          (zm_rem.1.frag • z_st'.1.frag)) := (congrArg Iris.View.frag hrest').symm
    rw [hfr'] at htp'
    have h1 := dfracAgreeOptRel_mono_left htp'
    have h2 := dfracAgreeOptRel_mono_left h1
    rw [Iris.ORA.comm] at h2
    have h3 := dfracAgreeOptRel_mono_left h2
    rw [Iris.ORA.comm] at h3
    have h4 := dfracAgreeOptRel_mono_left h3
    exact dfracAgreeOptRel_discard_eq h4
  let y_Q' : WorldURCore A.view DivW := stripTpidrCore A.view DivW y_Q
  let y_pure' : WorldURCore A.view DivW := stripTpidrCore A.view DivW y_pure
  let z_si' : WorldURCore A.view DivW := stripTpidrCore A.view DivW z_si
  have hv_drop : ✓{k3} (((x_cont' • y_Q) • y_pure) • z_si) :=
    validN_of_inc_core ⟨y_tp, by ac_rfl⟩ hvz3
  refine ⟨?_, hv_drop.2⟩
  have hdrop_auth : (((x_cont' • y_Q) • y_pure) • z_si).1.auth =
      some (Iris.DFrac.own 1, Iris.toAgree (DiscreteVal.mk (s', allowOom))) := by
    have hnone := congrArg Iris.View.auth hrest'
    change (((x_cont'.1.auth • (y_Q.1.auth • ((none : Option (Iris.DFrac × Iris.Agree (DiscreteVal (M.State × Bool)))) • z_tp.1.auth))) • y_pure.1.auth) •
      (zm_rem.1.auth • z_st'.1.auth)) = none at hnone
    have hopt : ∀ {α : Type} [Iris.CMRA α] {a b : Option α}, a • b = none → a = none ∧ b = none := by
      intro α _ a b h; cases a <;> cases b <;> first | exact ⟨rfl, rfl⟩ | cases h
    have ⟨hL, hzm_st⟩ := hopt hnone
    have ⟨hL1, hyp⟩ := hopt hL
    have ⟨hxc, hL2⟩ := hopt hL1
    have ⟨hyq, _⟩ := hopt hL2
    have ⟨hzr, hzs⟩ := hopt hzm_st
    rw [hz_si, hz_m']
    change (((x_cont'.1.auth • y_Q.1.auth) • y_pure.1.auth) •
      ((some (Iris.DFrac.own 1, Iris.toAgree (DiscreteVal.mk (s', allowOom))) • zm_rem.1.auth) • z_st'.1.auth)) = _
    rw [hxc, hyq, hyp, hzr, hzs]
    rfl
  have hv_drop1 := hv_drop.1
  rcases hdm : (((x_cont' • y_Q) • y_pure) • z_si).1 with ⟨da, df⟩
  have hda : da = some (Iris.DFrac.own 1, Iris.toAgree (DiscreteVal.mk (s', allowOom))) := by rw [← hdrop_auth, hdm]
  subst hda
  rw [hdm] at hv_drop1
  rcases hv_drop1 with ⟨hdq_d, sd, hdist_sd, hva_sd, hsig_sd, hrel_sd⟩
  have hsd_eq : sd = DiscreteVal.mk (s', allowOom) := Iris.Agree.toAgree_injN hdist_sd |>.symm
  subst hsd_eq
  have hnew_auth : (((x_cont • y_Q') • y_pure') • z_si').1.auth =
      some (Iris.DFrac.own 1, Iris.toAgree (DiscreteVal.mk (s', allowOom))) := hdrop_auth
  have hnew_frag : (((x_cont • y_Q') • y_pure') • z_si').1.frag = { df with tpidr := x_cont.1.frag.tpidr } := by
    have hdf : df = ((x_cont'.1.frag • y_Q.1.frag) • y_pure.1.frag) • z_si.1.frag :=
      (congrArg Iris.View.frag hdm).symm
    apply MachineFragCore.ext
    · rw [hdf]; rfl
    · change ((x_cont.1.frag.tpidr • (none : Option (Iris.DFrac × Iris.Agree (DiscreteVal (BitVec 64))))) •
        (none : Option (Iris.DFrac × Iris.Agree (DiscreteVal (BitVec 64))))) •
        (none : Option (Iris.DFrac × Iris.Agree (DiscreteVal (BitVec 64)))) = _
      rw [opt_op_none_right, opt_op_none_right, opt_op_none_right]
    · rw [hdf]; rfl
    · rw [hdf]; rfl
    · rw [hdf]; rfl
    · rw [hdf]; rfl
  rcases hnm : (((x_cont • y_Q') • y_pure') • z_si').1 with ⟨na, nf⟩
  have hna : na = some (Iris.DFrac.own 1, Iris.toAgree (DiscreteVal.mk (s', allowOom))) := by rw [← hnew_auth, hnm]
  have hnf : nf = { df with tpidr := x_cont.1.frag.tpidr } := by rw [← hnew_frag, hnm]
  subst hna; subst hnf
  refine ⟨hdq_d, DiscreteVal.mk (s', allowOom), .rfl, hva_sd, hsig_sd, hrel_sd.1, ?_, hrel_sd.2.2.1, hrel_sd.2.2.2⟩
  rw [hs'_tp]
  exact htp_cont

private theorem reaches_elim_tpidr_discarded_entry {M : Machine}
    (A : LinuxModelArch M Regs DivW) {onExit : ProcessOutcome → Prop}
    {P : SepPropCore A.view DivW} {post : BitVec 64 → SepPropCore A.view DivW}
    [hP : SepNoTpidrOwn P] [hQ : ∀ pc', SepNoTpidr (post pc')]
    {allowOom : Bool} {s : M.State} {n : Nat} {x_P x_cont x_m x_st zm : WorldURCore A.view DivW}
    (hxm_eq : x_m = machineAuthWorldOomCore A.view DivW allowOom s • zm)
    (hv_all : ✓{n} ((x_P • x_cont) • (x_m • x_st)))
    (hxP : P.toU n ⟨x_P, Iris.ORA.validN_op_left (Iris.ORA.validN_op_left hv_all)⟩)
    (hxCont : (iprop(∀ pc' : BitVec 64, (post pc').toU -∗ ExecAtRawCore A onExit pc')) n
      ⟨x_cont, Iris.ORA.validN_op_left (Iris.ORA.validN_ne (Iris.OFE.Dist.of_eq Iris.ORA.comm)
        (Iris.ORA.validN_op_left hv_all))⟩) :
    let tp0 := A.view.stateTpidr s
    let wTp := machineFragWorldCore A.view DivW (fragTpidrCore .discard tp0)
    let x_P' := coreTpidrCore A.view DivW x_P • wTp
    let x_cont' := stripTpidrCore A.view DivW x_cont
    let x_m' := stripTpidrCore A.view DivW x_m
    let x_st' := stripTpidrCore A.view DivW x_st
    ∃ hv_x' : ✓{n} ((x_P' • x_cont') • (x_m' • x_st')),
      (P ∗ₛ tpidrOwn .discarded tp0).toU n ⟨x_P', Iris.ORA.validN_op_left (Iris.ORA.validN_op_left hv_x')⟩ ∧
      (iprop(∀ pc' : BitVec 64, ((post pc' ∗ₛ tpidrOwn .discarded tp0).toU) -∗ ExecAtRawCore A onExit pc'))
        n ⟨x_cont', Iris.ORA.validN_op_left (Iris.ORA.validN_ne (Iris.OFE.Dist.of_eq Iris.ORA.comm)
          (Iris.ORA.validN_op_left hv_x'))⟩ := by
  have hv_all' : ✓{n} ((x_P • x_cont) • ((machineAuthWorldOomCore A.view DivW allowOom s • zm) • x_st)) :=
    hxm_eq ▸ hv_all
  have hv_m1 : ✓{n} (authStateOomCore A.view allowOom s • ((x_P.1 • x_cont.1) • (zm.1 • x_st.1))) := by
    have h1 : ✓{n} ((x_P.1 • x_cont.1) • ((authStateOomCore A.view allowOom s • zm.1) • x_st.1)) := hv_all'.1
    have hperm :
        (x_P.1 • x_cont.1) • ((authStateOomCore A.view allowOom s • zm.1) • x_st.1) =
        authStateOomCore A.view allowOom s • ((x_P.1 • x_cont.1) • (zm.1 • x_st.1)) := by ac_rfl
    exact hperm ▸ h1
  rcases hrest : ((x_P.1 • x_cont.1) • (zm.1 • x_st.1)) with ⟨restAuth, restFrag⟩
  have hrestAuth : restAuth = none := by
    cases restAuth with
    | none => rfl
    | some pa =>
        rcases pa with ⟨dq, _⟩
        rw [hrest] at hv_m1
        dsimp only [Iris.ORA.ValidN, Iris.View.ValidN, Iris.ORA.op, Iris.View.Op,
          authStateOomCore, Iris.optionOp] at hv_m1
        exact False.elim (dfrac_not_validN_own_one_op dq (Iris.ORA.validN_of_le (Nat.zero_le n) hv_m1.1))
  subst hrestAuth
  have hview_s : MachineViewRelCore A.view n (DiscreteVal.mk (s, allowOom)) restFrag := by
    rw [hrest] at hv_m1
    exact (Iris.View.auth_one_op_frag_validN_iff (R := MachineViewRelCore A.view) (n := n)).mp hv_m1
  have hrel_s : MachineRelPropOomCore A.view allowOom s restFrag := hview_s.2.2
  have htp_all : DfracAgreeOptRel (A.view.stateTpidr s) restFrag.tpidr := hrel_s.2.1
  have hrest_frag_eq : restFrag = (x_P.1.frag • x_cont.1.frag) • (zm.1.frag • x_st.1.frag) :=
    (congrArg Iris.View.frag hrest).symm
  have htp_P : DfracAgreeOptRel (A.view.stateTpidr s) x_P.1.frag.tpidr := by
    rw [hrest_frag_eq] at htp_all
    exact dfracAgreeOptRel_mono_left (dfracAgreeOptRel_mono_left htp_all)
  have htp_cont : DfracAgreeOptRel (A.view.stateTpidr s) x_cont.1.frag.tpidr := by
    rw [hrest_frag_eq] at htp_all
    have h1 := dfracAgreeOptRel_mono_left htp_all
    rw [Iris.ORA.comm] at h1
    exact dfracAgreeOptRel_mono_left h1
  let tp0 : BitVec 64 := A.view.stateTpidr s
  let wTp : WorldURCore A.view DivW := machineFragWorldCore A.view DivW (fragTpidrCore .discard tp0)
  let x_P' : WorldURCore A.view DivW := coreTpidrCore A.view DivW x_P • wTp
  let x_cont' : WorldURCore A.view DivW := stripTpidrCore A.view DivW x_cont
  let x_m' : WorldURCore A.view DivW := stripTpidrCore A.view DivW x_m
  let x_st' : WorldURCore A.view DivW := stripTpidrCore A.view DivW x_st
  let x' : WorldURCore A.view DivW := (x_P' • x_cont') • (x_m' • x_st')
  have hv_x' : ✓{n} x' := by
    have h2eq : x'.2 = ((x_P • x_cont) • ((machineAuthWorldOomCore A.view DivW allowOom s • zm) • x_st)).2 := by
      simp only [x', x_P', x_cont', x_m', x_st', wTp, hxm_eq,
        coreTpidrCore, stripTpidrCore, machineFragWorldCore, machineAuthWorldOomCore]
      change ((x_P.2 • Iris.UORA.unit) • x_cont.2) • ((Iris.UORA.unit • zm.2) • x_st.2) =
        (x_P.2 • x_cont.2) • ((Iris.UORA.unit • zm.2) • x_st.2)
      rw [unit_right_id_core]
    refine ⟨?_, h2eq.symm ▸ hv_all'.2⟩
    have hauth_eq : x'.1.auth = some (Iris.DFrac.own 1, Iris.toAgree (DiscreteVal.mk (s, allowOom))) := by
      have h0 : ((x_P.1 • x_cont.1) • (x_m.1 • x_st.1)).auth =
          some (Iris.DFrac.own 1, Iris.toAgree (DiscreteVal.mk (s, allowOom))) := by
        rw [hxm_eq]
        have hperm :
            (x_P.1 • x_cont.1) • ((authStateOomCore A.view allowOom s • zm.1) • x_st.1) =
            authStateOomCore A.view allowOom s • ((x_P.1 • x_cont.1) • (zm.1 • x_st.1)) := by ac_rfl
        change ((x_P.1 • x_cont.1) • ((authStateOomCore A.view allowOom s • zm.1) • x_st.1)).auth = _
        rw [hperm, hrest]
        rfl
      have h1 : x'.1.auth = (((x_P.1.auth • (none : Option (Iris.DFrac × Iris.Agree (DiscreteVal (M.State × Bool))))) • x_cont.1.auth) • (x_m.1.auth • x_st.1.auth)) := rfl
      rw [h1, opt_op_none_right]
      exact h0
    have hfrag_eq : x'.1.frag =
        { restFrag with tpidr := Iris.ORA.core x_P.1.frag.tpidr • some (Iris.DFrac.discard, Iris.toAgree (DiscreteVal.mk tp0)) } := by
      dsimp only [x', x_P', x_cont', x_m', x_st', wTp, coreTpidrCore, stripTpidrCore,
        coreTpidrFrag, stripTpidrFrag, machineFragWorldCore, fragTpidrCore]
      apply MachineFragCore.ext
      · rw [hrest_frag_eq, hxm_eq]
        change ((x_P.1.frag.regs • (none : Option (Iris.Excl (DiscreteVal Regs)))) • x_cont.1.frag.regs) •
            (((none : Option (Iris.Excl (DiscreteVal Regs))) • zm.1.frag.regs) • x_st.1.frag.regs) = _
        rw [opt_op_none_right]; rfl
      · change ((Iris.ORA.core x_P.1.frag.tpidr • some (Iris.DFrac.discard, Iris.toAgree (DiscreteVal.mk tp0))) •
            (none : Option (Iris.DFrac × Iris.Agree (DiscreteVal (BitVec 64))))) •
            ((none : Option (Iris.DFrac × Iris.Agree (DiscreteVal (BitVec 64)))) •
             (none : Option (Iris.DFrac × Iris.Agree (DiscreteVal (BitVec 64))))) = _
        rw [opt_op_none_right, opt_op_none_right, opt_op_none_right]
      · rw [hrest_frag_eq, hxm_eq]
        funext a
        change ((x_P.1.frag.dataMem a • (none : Option DataCellUR)) • x_cont.1.frag.dataMem a) •
            (((none : Option DataCellUR) • zm.1.frag.dataMem a) • x_st.1.frag.dataMem a) = _
        rw [opt_op_none_right]; rfl
      · rw [hrest_frag_eq, hxm_eq]
        funext a
        change ((x_P.1.frag.codeMem a • (none : Option CodeCellUR)) • x_cont.1.frag.codeMem a) •
            (((none : Option CodeCellUR) • zm.1.frag.codeMem a) • x_st.1.frag.codeMem a) = _
        rw [opt_op_none_right]; rfl
      · rw [hrest_frag_eq, hxm_eq]
        change ((x_P.1.frag.exclBound • (Iris.UORA.unit : ExclBound)) • x_cont.1.frag.exclBound) •
            (((Iris.UORA.unit : ExclBound) • zm.1.frag.exclBound) • x_st.1.frag.exclBound) =
          (x_P.1.frag.exclBound • x_cont.1.frag.exclBound) • (zm.1.frag.exclBound • x_st.1.frag.exclBound)
        rw [unit_right_id_core, Iris.UORA.unit_left_id]
      · rw [hrest_frag_eq, hxm_eq]
        change ((x_P.1.frag.os • (Iris.UORA.unit : LinuxUR)) • x_cont.1.frag.os) •
            (((Iris.UORA.unit : LinuxUR) • zm.1.frag.os) • x_st.1.frag.os) =
          (x_P.1.frag.os • x_cont.1.frag.os) • (zm.1.frag.os • x_st.1.frag.os)
        rw [unit_right_id_core, Iris.UORA.unit_left_id]
    rcases hx1 : x'.1 with ⟨a', f'⟩
    have ha' : a' = some (Iris.DFrac.own 1, Iris.toAgree (DiscreteVal.mk (s, allowOom))) := by rw [← hauth_eq, hx1]
    have hf' : f' = { restFrag with tpidr := Iris.ORA.core x_P.1.frag.tpidr • some (Iris.DFrac.discard, Iris.toAgree (DiscreteVal.mk tp0)) } := by
      rw [← hfrag_eq, hx1]
    subst ha'; subst hf'
    refine ⟨by change (1 : Iris.Qp).val ≤ 1; decide,
      DiscreteVal.mk (s, allowOom), .rfl, hview_s.1, hview_s.2.1,
      hrel_s.1, dfracAgreeOptRel_core_op_discard htp_P, hrel_s.2.2.1, hrel_s.2.2.2⟩
  refine ⟨hv_x', ?_, ?_⟩
  · have hv_xP : ✓{n} x_P := Iris.ORA.validN_op_left (Iris.ORA.validN_op_left hv_all)
    exact ⟨coreTpidrCore A.view DivW x_P, wTp, Iris.ORA.ordN_refl _, hP.noTpidrOwn n x_P hv_xP hxP,
      Iris.ORA.ordN_refl _⟩
  · rintro _ ⟨pc', rfl⟩ k y hk hvy hy
    refine ⟨?_, ?_⟩
    · rintro _ ⟨box', rfl⟩ _ ⟨horizon', rfl⟩ _ ⟨tr', rfl⟩ _ ⟨s', rfl⟩ k2 y_pure hk2 hvy2 hy_pure
      intro k3 z_si hk3 hvz3 hz_si
      rcases hy_pure with ⟨hrun', hpc', hlast'⟩
      have hIntro :
          (iprop(⌜SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg)
            onExit (addHorizonCore box'.val horizon') tr' s'⌝) : Iris.UPred (WorldURCore A.view DivW)) ⊢
          iprop(|==> ⌜SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg)
            onExit (addHorizonCore box'.val horizon') tr' s'⌝) := Iris.BIUpdate.intro
      refine hIntro k3 ⟨((x_cont' • y) • y_pure) • z_si, hvz3⟩ ?_
      obtain ⟨y_Q, y_tp, hy_eq, hyQ, hyTp⟩ := sep_exact_split hy
      obtain ⟨z_tp, hytp_eq⟩ := ownM_exact_split hyTp
      obtain ⟨z_m', z_st', hzsi_eq, hzm', hzst'⟩ := sep_exact_split hz_si
      obtain ⟨zm_rem, hzm'_eq⟩ := ownM_exact_split hzm'
      have hvz3_rew : ✓{k3} (((x_cont' • (y_Q • y_tp)) • y_pure) • z_si) := hy_eq ▸ hvz3
      have hsub_other := reaches_elim_tpidr_strip_valid A (allowOom := false) htp_cont hytp_eq hzsi_eq hzm'_eq hvz3_rew
      have hvy' : ✓{k} (x_cont' • y) := hvy
      have hvyQ : ✓{k} y_Q := validN_of_inc_core ⟨x_cont' • y_tp, by rw [hy_eq]; ac_rfl⟩ hvy'
      have hyQ' : (post pc').toU k ⟨stripTpidrCore A.view DivW y_Q, stripTpidrCore_validN hvyQ⟩ :=
        (hQ pc').noTpidr k y_Q hvyQ hyQ
      have hres_bupd :
          (iprop(|==> ⌜SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg)
            onExit (addHorizonCore box'.val horizon') tr' s'⌝) : Iris.UPred (WorldURCore A.view DivW))
          k3 ⟨((x_cont • stripTpidrCore A.view DivW y_Q) • stripTpidrCore A.view DivW y_pure) •
            stripTpidrCore A.view DivW z_si, hsub_other⟩ := by
        have hstep1 := (hxCont _ ⟨pc', rfl⟩ k3 (stripTpidrCore A.view DivW y_Q)
          (Nat.le_trans hk3 (Nat.le_trans hk2 hk))
          (Iris.ORA.validN_op_left (Iris.ORA.validN_op_left hsub_other))
          (Iris.UPred.mono (post pc').toU hyQ' (Iris.ORA.ordN_refl _) (Nat.le_trans hk3 hk2))).1
        have hstep2 := hstep1 _ ⟨box', rfl⟩ _ ⟨horizon', rfl⟩ _ ⟨tr', rfl⟩ _ ⟨s', rfl⟩ k3
          (stripTpidrCore A.view DivW y_pure) (Nat.le_refl k3)
          (Iris.ORA.validN_op_left hsub_other) ⟨hrun', hpc', hlast'⟩
        have hz_si'_holds :
            (iprop(StateInterpCore A.view DivW s' ∗
              StopTraceInterpHCore A.view DivW box'.val horizon' tr'))
            k3 ⟨stripTpidrCore A.view DivW z_si,
              Iris.ORA.validN_op_left (Iris.ORA.validN_ne (Iris.OFE.Dist.of_eq Iris.ORA.comm) hsub_other)⟩ := by
          refine ⟨stripTpidrCore A.view DivW z_m', stripTpidrCore A.view DivW z_st', ?_, ?_, ?_⟩
          · exact Iris.ORA.ordN_of_dist (Iris.OFE.Dist.of_eq (show stripTpidrCore A.view DivW z_m' •
              stripTpidrCore A.view DivW z_st' = stripTpidrCore A.view DivW z_si by
              rw [hzsi_eq, stripTpidrCore_op]))
          · refine Iris.IncOrd.incN_ordN ⟨stripTpidrCore A.view DivW zm_rem, ?_⟩
            have h1 : stripTpidrCore A.view DivW z_m' =
                machineAuthWorldCore A.view DivW s' • stripTpidrCore A.view DivW zm_rem := by
              rw [hzm'_eq, stripTpidrCore_op]; rfl
            exact Iris.OFE.Dist.of_eq h1
          · obtain ⟨zst_rem, hzst_rem⟩ := Iris.OrdIncN.ordN_incN hzst'
            refine Iris.IncOrd.incN_ordN ⟨stripTpidrCore A.view DivW zst_rem, ?_⟩
            have h1 := stripTpidrCore_dist hzst_rem
            rw [stripTpidrCore_op] at h1
            exact h1
        exact hstep2 k3 (stripTpidrCore A.view DivW z_si) (Nat.le_refl k3) hsub_other hz_si'_holds
      exact bupd_pure_elim_core k3 ⟨_, hsub_other⟩ hres_bupd
    · refine ⟨?_, ?_⟩
      · rintro _ ⟨oomBox, rfl⟩ _ ⟨s', rfl⟩ k2 y_pure hk2 hvy2 hy_pure
        intro k3 z_m' hk3 hvz3 hzm'
        intro k4 z_st' hk4 hvz4 hzst'
        rcases hy_pure with ⟨hrun', hpc'⟩
        have hIntro :
            (iprop(⌜SafeRunOomOrCore M.statusOf M.osOf (M.Step M.defaultProg) onExit oomBox.val s'⌝) :
              Iris.UPred (WorldURCore A.view DivW)) ⊢
            iprop(|==> ⌜SafeRunOomOrCore M.statusOf M.osOf (M.Step M.defaultProg) onExit oomBox.val s'⌝) := Iris.BIUpdate.intro
        refine hIntro k4 ⟨(((x_cont' • y) • y_pure) • z_m') • z_st', hvz4⟩ ?_
        obtain ⟨y_Q, y_tp, hy_eq, hyQ, hyTp⟩ := sep_exact_split hy
        obtain ⟨z_tp, hytp_eq⟩ := ownM_exact_split hyTp
        obtain ⟨zm_rem, hzm'_eq⟩ := ownM_exact_split hzm'
        have hvz4_rew : ✓{k4} (((x_cont' • (y_Q • y_tp)) • y_pure) • (z_m' • z_st')) := by
          rw [← hy_eq, Iris.ORA.assoc]; exact hvz4
        have hsub_other := reaches_elim_tpidr_strip_valid A (allowOom := true) htp_cont hytp_eq rfl hzm'_eq hvz4_rew
        have hsub_assoc : ✓{k4} ((((x_cont • stripTpidrCore A.view DivW y_Q) •
            stripTpidrCore A.view DivW y_pure) • stripTpidrCore A.view DivW z_m') •
            stripTpidrCore A.view DivW z_st') := by
          rw [stripTpidrCore_op] at hsub_other
          exact Iris.ORA.validN_ne (Iris.OFE.Dist.of_eq (by ac_rfl)) hsub_other
        have hvy' : ✓{k} (x_cont' • y) := hvy
        have hvyQ : ✓{k} y_Q := validN_of_inc_core ⟨x_cont' • y_tp, by rw [hy_eq]; ac_rfl⟩ hvy'
        have hyQ' : (post pc').toU k ⟨stripTpidrCore A.view DivW y_Q, stripTpidrCore_validN hvyQ⟩ :=
          (hQ pc').noTpidr k y_Q hvyQ hyQ
        have hres_bupd :
            (iprop(|==> ⌜SafeRunOomOrCore M.statusOf M.osOf (M.Step M.defaultProg) onExit oomBox.val s'⌝) :
              Iris.UPred (WorldURCore A.view DivW))
            k4 ⟨((((x_cont • stripTpidrCore A.view DivW y_Q) • stripTpidrCore A.view DivW y_pure) •
              stripTpidrCore A.view DivW z_m') • stripTpidrCore A.view DivW z_st'), hsub_assoc⟩ := by
          have hstep1 := (hxCont _ ⟨pc', rfl⟩ k4 (stripTpidrCore A.view DivW y_Q)
            (Nat.le_trans hk4 (Nat.le_trans hk3 (Nat.le_trans hk2 hk)))
            (Iris.ORA.validN_op_left (Iris.ORA.validN_op_left (Iris.ORA.validN_op_left hsub_assoc)))
            (Iris.UPred.mono (post pc').toU hyQ' (Iris.ORA.ordN_refl _)
              (Nat.le_trans hk4 (Nat.le_trans hk3 hk2)))).2.1
          have hstep2 := hstep1 _ ⟨oomBox, rfl⟩ _ ⟨s', rfl⟩ k4 (stripTpidrCore A.view DivW y_pure) (Nat.le_refl k4)
            (Iris.ORA.validN_op_left (Iris.ORA.validN_op_left hsub_assoc)) ⟨hrun', hpc'⟩
          have hzm'_holds :
              StateInterpOomCore A.view DivW true s' k4
                ⟨stripTpidrCore A.view DivW z_m',
                  Iris.ORA.validN_op_left (Iris.ORA.validN_ne (Iris.OFE.Dist.of_eq Iris.ORA.comm)
                    (Iris.ORA.validN_op_left hsub_assoc))⟩ := by
            refine Iris.IncOrd.incN_ordN ⟨stripTpidrCore A.view DivW zm_rem, ?_⟩
            have h1 : stripTpidrCore A.view DivW z_m' =
                machineAuthWorldOomCore A.view DivW true s' • stripTpidrCore A.view DivW zm_rem := by
              rw [hzm'_eq, stripTpidrCore_op]; rfl
            exact Iris.OFE.Dist.of_eq h1
          have hstep3 := hstep2 k4 (stripTpidrCore A.view DivW z_m') (Nat.le_refl k4)
            (Iris.ORA.validN_op_left hsub_assoc) hzm'_holds
          have hzst'_holds :
              StopTraceInterpOomCore A.view DivW oomBox.val k4
                ⟨stripTpidrCore A.view DivW z_st',
                  Iris.ORA.validN_op_left (Iris.ORA.validN_ne (Iris.OFE.Dist.of_eq Iris.ORA.comm) hsub_assoc)⟩ := by
            obtain ⟨zst_rem, hzst_rem⟩ := Iris.OrdIncN.ordN_incN hzst'
            refine Iris.IncOrd.incN_ordN ⟨stripTpidrCore A.view DivW zst_rem, ?_⟩
            have h1 := stripTpidrCore_dist hzst_rem
            rw [stripTpidrCore_op] at h1
            exact h1
          exact hstep3 k4 (stripTpidrCore A.view DivW z_st') (Nat.le_refl k4) hsub_assoc hzst'_holds
        exact bupd_pure_elim_core k4 ⟨_, hsub_assoc⟩ hres_bupd
      · rintro _ ⟨box', rfl⟩ _ ⟨horizon', rfl⟩ _ ⟨tr', rfl⟩ _ ⟨s', rfl⟩ k2 y_pure hk2 hvy2 hy_pure
        intro k3 z_si hk3 hvz3 hz_si
        rcases hy_pure with ⟨hrun', hpc', hlast'⟩
        have hIntro :
            (iprop(⌜SafeRunTraceOomCore M.statusOf M.osOf (M.Step M.defaultProg)
              onExit
              (addHorizonCore (oomRelaxStopCore M.statusOf M.osOf (M.Step M.defaultProg) onExit box'.val) horizon')
              tr' s'⌝) : Iris.UPred (WorldURCore A.view DivW)) ⊢
            iprop(|==> ⌜SafeRunTraceOomCore M.statusOf M.osOf (M.Step M.defaultProg)
              onExit
              (addHorizonCore (oomRelaxStopCore M.statusOf M.osOf (M.Step M.defaultProg) onExit box'.val) horizon')
              tr' s'⌝) := Iris.BIUpdate.intro
        refine hIntro k3 ⟨((x_cont' • y) • y_pure) • z_si, hvz3⟩ ?_
        obtain ⟨y_Q, y_tp, hy_eq, hyQ, hyTp⟩ := sep_exact_split hy
        obtain ⟨z_tp, hytp_eq⟩ := ownM_exact_split hyTp
        obtain ⟨z_m', z_st', hzsi_eq, hzm', hzst'⟩ := sep_exact_split hz_si
        obtain ⟨zm_rem, hzm'_eq⟩ := ownM_exact_split hzm'
        have hvz3_rew : ✓{k3} (((x_cont' • (y_Q • y_tp)) • y_pure) • z_si) := hy_eq ▸ hvz3
        have hsub_other := reaches_elim_tpidr_strip_valid A (allowOom := true) htp_cont hytp_eq hzsi_eq hzm'_eq hvz3_rew
        have hvy' : ✓{k} (x_cont' • y) := hvy
        have hvyQ : ✓{k} y_Q := validN_of_inc_core ⟨x_cont' • y_tp, by rw [hy_eq]; ac_rfl⟩ hvy'
        have hyQ' : (post pc').toU k ⟨stripTpidrCore A.view DivW y_Q, stripTpidrCore_validN hvyQ⟩ :=
          (hQ pc').noTpidr k y_Q hvyQ hyQ
        have hres_bupd :
            (iprop(|==> ⌜SafeRunTraceOomCore M.statusOf M.osOf (M.Step M.defaultProg)
              onExit
              (addHorizonCore (oomRelaxStopCore M.statusOf M.osOf (M.Step M.defaultProg) onExit box'.val) horizon')
              tr' s'⌝) : Iris.UPred (WorldURCore A.view DivW))
            k3 ⟨((x_cont • stripTpidrCore A.view DivW y_Q) • stripTpidrCore A.view DivW y_pure) •
              stripTpidrCore A.view DivW z_si, hsub_other⟩ := by
          have hstep1 := (hxCont _ ⟨pc', rfl⟩ k3 (stripTpidrCore A.view DivW y_Q)
            (Nat.le_trans hk3 (Nat.le_trans hk2 hk))
            (Iris.ORA.validN_op_left (Iris.ORA.validN_op_left hsub_other))
            (Iris.UPred.mono (post pc').toU hyQ' (Iris.ORA.ordN_refl _) (Nat.le_trans hk3 hk2))).2.2
          have hstep2 := hstep1 _ ⟨box', rfl⟩ _ ⟨horizon', rfl⟩ _ ⟨tr', rfl⟩ _ ⟨s', rfl⟩ k3
            (stripTpidrCore A.view DivW y_pure) (Nat.le_refl k3)
            (Iris.ORA.validN_op_left hsub_other) ⟨hrun', hpc', hlast'⟩
          have hz_si'_holds :
              (iprop(StateInterpOomCore A.view DivW true s' ∗
                StopTraceInterpHCore A.view DivW box'.val horizon' tr'))
              k3 ⟨stripTpidrCore A.view DivW z_si,
                Iris.ORA.validN_op_left (Iris.ORA.validN_ne (Iris.OFE.Dist.of_eq Iris.ORA.comm) hsub_other)⟩ := by
            refine ⟨stripTpidrCore A.view DivW z_m', stripTpidrCore A.view DivW z_st', ?_, ?_, ?_⟩
            · exact Iris.ORA.ordN_of_dist (Iris.OFE.Dist.of_eq (show stripTpidrCore A.view DivW z_m' •
                stripTpidrCore A.view DivW z_st' = stripTpidrCore A.view DivW z_si by
                rw [hzsi_eq, stripTpidrCore_op]))
            · refine Iris.IncOrd.incN_ordN ⟨stripTpidrCore A.view DivW zm_rem, ?_⟩
              have h1 : stripTpidrCore A.view DivW z_m' =
                  machineAuthWorldOomCore A.view DivW true s' • stripTpidrCore A.view DivW zm_rem := by
                rw [hzm'_eq, stripTpidrCore_op]; rfl
              exact Iris.OFE.Dist.of_eq h1
            · obtain ⟨zst_rem, hzst_rem⟩ := Iris.OrdIncN.ordN_incN hzst'
              refine Iris.IncOrd.incN_ordN ⟨stripTpidrCore A.view DivW zst_rem, ?_⟩
              have h1 := stripTpidrCore_dist hzst_rem
              rw [stripTpidrCore_op] at h1
              exact h1
          exact hstep2 k3 (stripTpidrCore A.view DivW z_si) (Nat.le_refl k3) hsub_other hz_si'_holds
        exact bupd_pure_elim_core k3 ⟨_, hsub_other⟩ hres_bupd

theorem reaches_elim_tpidr_discarded {M : Machine} (A : LinuxModelArch M Regs DivW)
    {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {P : SepPropCore A.view DivW} {post : BitVec 64 → SepPropCore A.view DivW}
    [hP : SepNoTpidrOwn P] [hQ : ∀ pc', SepNoTpidr (post pc')]
    (h : ∀ tp : BitVec 64,
      Reaches A onExit pc (P ∗ₛ tpidrOwn .discarded tp)
        (fun pc' => post pc' ∗ₛ tpidrOwn .discarded tp)) :
    Reaches A onExit pc P post := by
  unfold Reaches
  change iprop(P.toU ∗ (∀ pc' : BitVec 64, (post pc').toU -∗ ExecAtRawCore A onExit pc')) ⊢
    ExecAtRawCore A onExit pc
  unfold ExecAtRawCore
  apply Iris.BI.and_intro
  · unfold ExecAtStrictRawCore StateInterpTraceHCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    refine ((Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp).trans ?_
    refine pure_sep_elim_l_core fun ⟨hrun, hpc, hlast⟩ => ?_
    refine Iris.BI.Entails.trans ?_ Iris.BIUpdate.intro
    intro n x hx
    obtain ⟨x_pc, x_si, h1, hpc_res, hsi⟩ := sep_exact_split hx
    obtain ⟨x_P, x_cont, h2, hxP, hxCont⟩ := sep_exact_split hpc_res
    obtain ⟨x_m, x_st, h3, hm, hst⟩ := sep_exact_split hsi
    obtain ⟨zm, hxm_eq⟩ := ownM_exact_split hm
    have hv_all : ✓{n} ((x_P • x_cont) • (x_m • x_st)) := by rw [← h2, ← h3, ← h1]; exact x.property
    obtain ⟨hv_x', hxP'_holds, hxCont'_holds⟩ :=
      reaches_elim_tpidr_discarded_entry A (allowOom := false) hxm_eq hv_all hxP hxCont
    let tp0 := A.view.stateTpidr s
    let x_P' := coreTpidrCore A.view DivW x_P • machineFragWorldCore A.view DivW (fragTpidrCore .discard tp0)
    let x_cont' := stripTpidrCore A.view DivW x_cont
    let x_m' := stripTpidrCore A.view DivW x_m
    let x_st' := stripTpidrCore A.view DivW x_st
    have hv_si' : ✓{n} (x_m' • x_st') :=
      Iris.ORA.validN_op_left (Iris.ORA.validN_ne (Iris.OFE.Dist.of_eq Iris.ORA.comm) hv_x')
    have hsi'_holds :
        (iprop(StateInterpCore A.view DivW s ∗
          StopTraceInterpHCore A.view DivW box.val horizon tr)) n ⟨x_m' • x_st', hv_si'⟩ := by
      refine ⟨x_m', x_st', Iris.ORA.ordN_refl _, ?_, ?_⟩
      · refine Iris.IncOrd.incN_ordN ⟨stripTpidrCore A.view DivW zm, ?_⟩
        have h1 : x_m' = machineAuthWorldCore A.view DivW s • stripTpidrCore A.view DivW zm := by
          simp only [x_m', hxm_eq, stripTpidrCore_op]; rfl
        exact Iris.OFE.Dist.of_eq h1
      · obtain ⟨zst, hzst⟩ := Iris.OrdIncN.ordN_incN hst
        refine Iris.IncOrd.incN_ordN ⟨stripTpidrCore A.view DivW zst, ?_⟩
        have h1 := stripTpidrCore_dist hzst
        rw [stripTpidrCore_op] at h1
        exact h1
    have hh := h tp0
    unfold Reaches at hh
    have happ :
        iprop(((P ∗ₛ tpidrOwn .discarded tp0).toU ∗
            (∀ pc' : BitVec 64, ((post pc' ∗ₛ tpidrOwn .discarded tp0).toU) -∗ ExecAtRawCore A onExit pc')) ∗
          (StateInterpCore A.view DivW s ∗ StopTraceInterpHCore A.view DivW box.val horizon tr)) ⊢
        iprop(⌜SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg)
          onExit (addHorizonCore box.val horizon) tr s⌝) := by
      have h1 : ExecAtRawCore A onExit pc ⊢
          iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ -∗
            (StateInterpCore A.view DivW s ∗ StopTraceInterpHCore A.view DivW box.val horizon tr) -∗
            |==> ⌜SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg)
              onExit (addHorizonCore box.val horizon) tr s⌝) := by
        refine Iris.BI.and_elim_l.trans ?_
        unfold ExecAtStrictRawCore StateInterpTraceHCore
        exact (((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim horizon)).trans
          (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim s)
      have h2 :
          iprop((P ∗ₛ tpidrOwn .discarded tp0).toU ∗
            (∀ pc' : BitVec 64, ((post pc' ∗ₛ tpidrOwn .discarded tp0).toU) -∗ ExecAtRawCore A onExit pc')) ⊢
          iprop((StateInterpCore A.view DivW s ∗ StopTraceInterpHCore A.view DivW box.val horizon tr) -∗
            |==> ⌜SafeRunTraceCore M.statusOf M.osOf (M.Step M.defaultProg)
              onExit (addHorizonCore box.val horizon) tr s⌝) :=
        (pure_sep_intro_l_core ⟨hrun, hpc, hlast⟩ (hh.trans h1)).trans
          (Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl))
      exact ((Iris.BI.sep_mono h2 .rfl).trans (Iris.BI.wand_elim .rfl)).trans bupd_pure_elim_core
    exact happ n ⟨(x_P' • x_cont') • (x_m' • x_st'), hv_x'⟩
      ⟨x_P' • x_cont', x_m' • x_st', .rfl, ⟨x_P', x_cont', .rfl, hxP'_holds, hxCont'_holds⟩, hsi'_holds⟩
  · apply Iris.BI.and_intro
    · unfold ExecAtOomRawCore
      refine Iris.BI.forall_intro fun oomBox => Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      refine Iris.BI.sep_assoc.mp.trans ?_
      refine ((Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp).trans ?_
      refine pure_sep_elim_l_core fun ⟨hrun, hpc⟩ => ?_
      refine Iris.BI.Entails.trans ?_ Iris.BIUpdate.intro
      intro n x hx
      obtain ⟨x_pc, x_si, h1, hpc_res, hsi⟩ := sep_exact_split hx
      obtain ⟨x_P, x_cont, h2, hxP, hxCont⟩ := sep_exact_split hpc_res
      obtain ⟨x_m, x_st, h3, hm, hst⟩ := sep_exact_split hsi
      obtain ⟨zm, hxm_eq⟩ := ownM_exact_split hm
      have hv_all : ✓{n} ((x_P • x_cont) • (x_m • x_st)) := by rw [← h2, ← h3, ← h1]; exact x.property
      obtain ⟨hv_x', hxP'_holds, hxCont'_holds⟩ :=
        reaches_elim_tpidr_discarded_entry A (allowOom := true) hxm_eq hv_all hxP hxCont
      let tp0 := A.view.stateTpidr s
      let x_P' := coreTpidrCore A.view DivW x_P • machineFragWorldCore A.view DivW (fragTpidrCore .discard tp0)
      let x_cont' := stripTpidrCore A.view DivW x_cont
      let x_m' := stripTpidrCore A.view DivW x_m
      let x_st' := stripTpidrCore A.view DivW x_st
      have hv_si' : ✓{n} (x_m' • x_st') :=
        Iris.ORA.validN_op_left (Iris.ORA.validN_ne (Iris.OFE.Dist.of_eq Iris.ORA.comm) hv_x')
      have hsi'_holds :
          (iprop(StateInterpOomCore A.view DivW true s ∗
            StopTraceInterpOomCore A.view DivW oomBox.val)) n ⟨x_m' • x_st', hv_si'⟩ := by
        refine ⟨x_m', x_st', Iris.ORA.ordN_refl _, ?_, ?_⟩
        · refine Iris.IncOrd.incN_ordN ⟨stripTpidrCore A.view DivW zm, ?_⟩
          have h1 : x_m' = machineAuthWorldOomCore A.view DivW true s • stripTpidrCore A.view DivW zm := by
            simp only [x_m', hxm_eq, stripTpidrCore_op]; rfl
          exact Iris.OFE.Dist.of_eq h1
        · obtain ⟨zst, hzst⟩ := Iris.OrdIncN.ordN_incN hst
          refine Iris.IncOrd.incN_ordN ⟨stripTpidrCore A.view DivW zst, ?_⟩
          have h1 := stripTpidrCore_dist hzst
          rw [stripTpidrCore_op] at h1
          exact h1
      have hh := h tp0
      unfold Reaches at hh
      have happ :
          iprop(((P ∗ₛ tpidrOwn .discarded tp0).toU ∗
              (∀ pc' : BitVec 64, ((post pc' ∗ₛ tpidrOwn .discarded tp0).toU) -∗ ExecAtRawCore A onExit pc')) ∗
            (StateInterpOomCore A.view DivW true s ∗ StopTraceInterpOomCore A.view DivW oomBox.val)) ⊢
          iprop(⌜SafeRunOomOrCore M.statusOf M.osOf (M.Step M.defaultProg) onExit oomBox.val s⌝) := by
        have h1 : ExecAtRawCore A onExit pc ⊢
            iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc⌝ -∗
              StateInterpOomCore A.view DivW true s -∗
              StopTraceInterpOomCore A.view DivW oomBox.val ==∗
              ⌜SafeRunOomOrCore M.statusOf M.osOf (M.Step M.defaultProg) onExit oomBox.val s⌝) := by
          refine Iris.BI.and_elim_r.trans (Iris.BI.and_elim_l.trans ?_)
          unfold ExecAtOomRawCore
          exact (Iris.BI.forall_elim oomBox).trans (Iris.BI.forall_elim s)
        have h2 :
            iprop((P ∗ₛ tpidrOwn .discarded tp0).toU ∗
              (∀ pc' : BitVec 64, ((post pc' ∗ₛ tpidrOwn .discarded tp0).toU) -∗ ExecAtRawCore A onExit pc')) ⊢
            iprop(StateInterpOomCore A.view DivW true s -∗
              StopTraceInterpOomCore A.view DivW oomBox.val ==∗
              ⌜SafeRunOomOrCore M.statusOf M.osOf (M.Step M.defaultProg) onExit oomBox.val s⌝) :=
          (pure_sep_intro_l_core ⟨hrun, hpc⟩ (hh.trans h1)).trans
            (Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl))
        exact ((Iris.BI.sep_mono h2 .rfl).trans
          (Iris.BI.sep_assoc.mpr.trans ((Iris.BI.sep_mono (Iris.BI.wand_elim .rfl) .rfl).trans (Iris.BI.wand_elim .rfl)))).trans
            bupd_pure_elim_core
      exact happ n ⟨(x_P' • x_cont') • (x_m' • x_st'), hv_x'⟩
        ⟨x_P' • x_cont', x_m' • x_st', .rfl, ⟨x_P', x_cont', .rfl, hxP'_holds, hxCont'_holds⟩, hsi'_holds⟩
    · unfold ExecAtOomPartialRawCore StateInterpTraceHOomCore
      refine Iris.BI.forall_intro fun box => ?_
      refine Iris.BI.forall_intro fun horizon => ?_
      refine Iris.BI.forall_intro fun tr => ?_
      refine Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      refine ((Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp).trans ?_
      refine pure_sep_elim_l_core fun ⟨hrun, hpc, hlast⟩ => ?_
      refine Iris.BI.Entails.trans ?_ Iris.BIUpdate.intro
      intro n x hx
      obtain ⟨x_pc, x_si, h1, hpc_res, hsi⟩ := sep_exact_split hx
      obtain ⟨x_P, x_cont, h2, hxP, hxCont⟩ := sep_exact_split hpc_res
      obtain ⟨x_m, x_st, h3, hm, hst⟩ := sep_exact_split hsi
      obtain ⟨zm, hxm_eq⟩ := ownM_exact_split hm
      have hv_all : ✓{n} ((x_P • x_cont) • (x_m • x_st)) := by rw [← h2, ← h3, ← h1]; exact x.property
      obtain ⟨hv_x', hxP'_holds, hxCont'_holds⟩ :=
        reaches_elim_tpidr_discarded_entry A (allowOom := true) hxm_eq hv_all hxP hxCont
      let tp0 := A.view.stateTpidr s
      let x_P' := coreTpidrCore A.view DivW x_P • machineFragWorldCore A.view DivW (fragTpidrCore .discard tp0)
      let x_cont' := stripTpidrCore A.view DivW x_cont
      let x_m' := stripTpidrCore A.view DivW x_m
      let x_st' := stripTpidrCore A.view DivW x_st
      have hv_si' : ✓{n} (x_m' • x_st') :=
        Iris.ORA.validN_op_left (Iris.ORA.validN_ne (Iris.OFE.Dist.of_eq Iris.ORA.comm) hv_x')
      have hsi'_holds :
          (iprop(StateInterpOomCore A.view DivW true s ∗
            StopTraceInterpHCore A.view DivW box.val horizon tr)) n ⟨x_m' • x_st', hv_si'⟩ := by
        refine ⟨x_m', x_st', Iris.ORA.ordN_refl _, ?_, ?_⟩
        · refine Iris.IncOrd.incN_ordN ⟨stripTpidrCore A.view DivW zm, ?_⟩
          have h1 : x_m' = machineAuthWorldOomCore A.view DivW true s • stripTpidrCore A.view DivW zm := by
            simp only [x_m', hxm_eq, stripTpidrCore_op]; rfl
          exact Iris.OFE.Dist.of_eq h1
        · obtain ⟨zst, hzst⟩ := Iris.OrdIncN.ordN_incN hst
          refine Iris.IncOrd.incN_ordN ⟨stripTpidrCore A.view DivW zst, ?_⟩
          have h1 := stripTpidrCore_dist hzst
          rw [stripTpidrCore_op] at h1
          exact h1
      have hh := h tp0
      unfold Reaches at hh
      have happ :
          iprop(((P ∗ₛ tpidrOwn .discarded tp0).toU ∗
              (∀ pc' : BitVec 64, ((post pc' ∗ₛ tpidrOwn .discarded tp0).toU) -∗ ExecAtRawCore A onExit pc')) ∗
            (StateInterpOomCore A.view DivW true s ∗ StopTraceInterpHCore A.view DivW box.val horizon tr)) ⊢
          iprop(⌜SafeRunTraceOomCore M.statusOf M.osOf (M.Step M.defaultProg)
            onExit
            (addHorizonCore (oomRelaxStopCore M.statusOf M.osOf (M.Step M.defaultProg) onExit box.val) horizon)
            tr s⌝) := by
        have h1 : ExecAtRawCore A onExit pc ⊢
            iprop(⌜M.statusOf s = .Running ∧ A.statePc s = pc ∧ tr.getLast? = some s⌝ -∗
              (StateInterpOomCore A.view DivW true s ∗ StopTraceInterpHCore A.view DivW box.val horizon tr) -∗
              |==> ⌜SafeRunTraceOomCore M.statusOf M.osOf (M.Step M.defaultProg)
                onExit
                (addHorizonCore (oomRelaxStopCore M.statusOf M.osOf (M.Step M.defaultProg) onExit box.val) horizon)
                tr s⌝) := by
          refine Iris.BI.and_elim_r.trans (Iris.BI.and_elim_r.trans ?_)
          unfold ExecAtOomPartialRawCore StateInterpTraceHOomCore
          exact (((Iris.BI.forall_elim box).trans (Iris.BI.forall_elim horizon)).trans
            (Iris.BI.forall_elim tr)).trans (Iris.BI.forall_elim s)
        have h2 :
            iprop((P ∗ₛ tpidrOwn .discarded tp0).toU ∗
              (∀ pc' : BitVec 64, ((post pc' ∗ₛ tpidrOwn .discarded tp0).toU) -∗ ExecAtRawCore A onExit pc')) ⊢
            iprop((StateInterpOomCore A.view DivW true s ∗ StopTraceInterpHCore A.view DivW box.val horizon tr) -∗
              |==> ⌜SafeRunTraceOomCore M.statusOf M.osOf (M.Step M.defaultProg)
                onExit
                (addHorizonCore (oomRelaxStopCore M.statusOf M.osOf (M.Step M.defaultProg) onExit box.val) horizon)
                tr s⌝) :=
          (pure_sep_intro_l_core ⟨hrun, hpc, hlast⟩ (hh.trans h1)).trans
            (Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl))
        exact ((Iris.BI.sep_mono h2 .rfl).trans (Iris.BI.wand_elim .rfl)).trans bupd_pure_elim_core
      exact happ n ⟨(x_P' • x_cont') • (x_m' • x_st'), hv_x'⟩
        ⟨x_P' • x_cont', x_m' • x_st', .rfl, ⟨x_P', x_cont', .rfl, hxP'_holds, hxCont'_holds⟩, hsi'_holds⟩

/-! ### Disjoint-Range Memory Wand Extraction (`LDP` / `STP` 16-byte pair support) -/

/-- Typeclass witnessing that `R` is a pure effect-channel assertion (`ownEffFragCore f`). -/
class SepEffFrag (R : SepPropCore V DivW) : Prop where
  effFrag : ∃ f : EffFragCore DivW, R.toU = ownEffFragCore V DivW f

instance sepEffFrag_emp : SepEffFrag (emp (V := V) (DivW := DivW)) where
  effFrag := ⟨{}, rfl⟩

instance sepEffFrag_memCredits (k : Nat) : SepEffFrag (memCredits (V := V) (DivW := DivW) k) where
  effFrag := ⟨{ memCred := .finite k }, rfl⟩

instance sepEffFrag_ditOwn (dq : Dfrac) (d : Bool) : SepEffFrag (ditOwn (V := V) (DivW := DivW) dq d) where
  effFrag := ⟨{ dit := some (dfracToIris dq, Iris.toAgree ⟨d⟩) }, rfl⟩

instance sepEffFrag_sepConj (R1 R2 : SepPropCore V DivW) [h1 : SepEffFrag R1] [h2 : SepEffFrag R2] :
    SepEffFrag (R1 ∗ₛ R2) where
  effFrag := by
    rcases h1.effFrag with ⟨f1, hf1⟩
    rcases h2.effFrag with ⟨f2, hf2⟩
    refine ⟨f1 • f2, ?_⟩
    change iprop(R1.toU ∗ R2.toU) = ownEffFragCore V DivW (f1 • f2)
    rw [hf1, hf2]
    unfold ownEffFragCore
    have hop : stopTraceWorldCore V DivW (fragEffCore (f1 • f2)) =
        stopTraceWorldCore V DivW (fragEffCore f1) • stopTraceWorldCore V DivW (fragEffCore f2) := by
      apply Prod.ext
      · exact (Iris.UORA.unit_left_id).symm
      · apply Prod.ext
        · change (⟨none, (((none, none), fun _ => none), f1 • f2)⟩ : StopTraceURCore State DivW) =
            ⟨none • none, (((none • none, none • none), (fun _ => none) • (fun _ => none)), f1 • f2)⟩
          rfl
        · exact (Iris.UORA.unit_left_id).symm
    rw [hop]
    exact (UPred.ownM_op _ _).to_eq.symm

/-- Writable byte range (either uninitialized `ptsToUninit` or initialized exclusive `ptsTo .full`). -/
@[expose] def ptsToWritable (addr : BitVec 64) (len : Nat) : SepPropCore V DivW :=
  ptsToUninit addr len ∨ₛ sepExists (fun bs : List (BitVec 8) => pure (bs.length = len) ∗ₛ ptsTo addr .full bs)

/-- Core algebraic splitting lemma: if `f1` is a pure `dataMem` fragment supported outside `S`,
    `w2` has `auth = none` and `dataMem` zero outside `S`, and `w2 • y = machineFragWorld f1 • xw`,
    then `r` (combining `xw` outside `S` and `y` on `S` and non-`dataMem` fields) satisfies
    `w2 • r = xw` and `machineFragWorld f1 • r = y`. -/
private theorem dataMem_disjoint_split_world
    {S : BitVec 64 → Prop} [DecidablePred S]
    {f1 : MachineFragCore Regs LinuxUR}
    (hf1_regs : f1.regs = none) (hf1_tp : f1.tpidr = none)
    (hf1_code : f1.codeMem = fun _ => none) (hf1_excl : f1.exclBound = Iris.UORA.unit)
    (hf1_os : f1.os = {}) (hf1_out : ∀ a, S a → f1.dataMem a = none)
    {w2 y xw : WorldURCore V DivW}
    (hw2_auth : w2.1.auth = none)
    (hw2_in : ∀ a, ¬ S a → w2.1.frag.dataMem a = none)
    (heq : w2 • y = machineFragWorldCore V DivW f1 • xw) :
    ∃ r : WorldURCore V DivW, w2 • r = xw ∧ machineFragWorldCore V DivW f1 • r = y := by
  let rFrag : MachineFragCore Regs LinuxUR :=
    { regs := y.1.frag.regs
      tpidr := y.1.frag.tpidr
      dataMem := fun a => if S a then y.1.frag.dataMem a else xw.1.frag.dataMem a
      codeMem := y.1.frag.codeMem
      exclBound := y.1.frag.exclBound
      os := y.1.frag.os }
  let r : WorldURCore V DivW := (⟨y.1.auth, rFrag⟩, y.2)
  have h1 := congrArg Prod.fst heq
  have h2 := congrArg Prod.snd heq
  have hauth : w2.1.auth • y.1.auth = (none : Option _) • xw.1.auth := congrArg Iris.View.auth h1
  have hfrag : w2.1.frag • y.1.frag = f1 • xw.1.frag := congrArg Iris.View.frag h1
  have hy_auth : y.1.auth = xw.1.auth := by
    rw [hw2_auth] at hauth
    exact hauth
  refine ⟨r, ?_, ?_⟩
  · apply Prod.ext
    · change (⟨w2.1.auth • y.1.auth, w2.1.frag • rFrag⟩ : MachineURCore V) = xw.1
      rcases hxw1 : xw.1 with ⟨xa, xf⟩
      have hxa : w2.1.auth • y.1.auth = xa := by
        rw [hw2_auth]
        exact hy_auth.trans (congrArg Iris.View.auth hxw1)
      have hxf : w2.1.frag • rFrag = xf := by
        apply MachineFragCore.ext
        · have h := congrArg MachineFragCore.regs hfrag
          change w2.1.frag.regs • y.1.frag.regs = f1.regs • xw.1.frag.regs at h
          rw [hf1_regs] at h
          exact h.trans (by rw [hxw1]; rfl)
        · have h := congrArg MachineFragCore.tpidr hfrag
          change w2.1.frag.tpidr • y.1.frag.tpidr = f1.tpidr • xw.1.frag.tpidr at h
          rw [hf1_tp] at h
          exact h.trans (by rw [hxw1]; rfl)
        · funext a
          have ha := congrFun (congrArg MachineFragCore.dataMem hfrag) a
          change w2.1.frag.dataMem a • (if S a then y.1.frag.dataMem a else xw.1.frag.dataMem a) = xf.dataMem a
          by_cases hS : S a
          · simp only [hS, ↓reduceIte]
            change (w2.1.frag • y.1.frag).dataMem a = xf.dataMem a
            rw [ha]
            change f1.dataMem a • xw.1.frag.dataMem a = xf.dataMem a
            rw [hf1_out a hS, hxw1]; rfl
          · simp only [hS, ↓reduceIte]
            rw [hw2_in a hS, hxw1]; rfl
        · have h := congrArg MachineFragCore.codeMem hfrag
          change w2.1.frag.codeMem • y.1.frag.codeMem = f1.codeMem • xw.1.frag.codeMem at h
          rw [hf1_code] at h
          exact h.trans (by rw [hxw1]; exact Iris.UORA.unit_left_id)
        · have h := congrArg MachineFragCore.exclBound hfrag
          change w2.1.frag.exclBound • y.1.frag.exclBound = f1.exclBound • xw.1.frag.exclBound at h
          rw [hf1_excl, Iris.UORA.unit_left_id] at h
          exact h.trans (by rw [hxw1])
        · have h := congrArg MachineFragCore.os hfrag
          change w2.1.frag.os • y.1.frag.os = f1.os • xw.1.frag.os at h
          rw [hf1_os] at h
          exact h.trans (by rw [hxw1]; exact Iris.UORA.unit_left_id)
      cases hxa; cases hxf; rfl
    · change w2.2 • y.2 = xw.2
      exact h2.trans (Iris.UORA.unit_left_id (x := xw.2))
  · apply Prod.ext
    · change (⟨(none : Option _) • y.1.auth, f1 • rFrag⟩ : MachineURCore V) = y.1
      rcases hy1 : y.1 with ⟨ya, yf⟩
      have hya : (none : Option _) • y.1.auth = ya := by rw [hy1]; rfl
      have hyf : f1 • rFrag = yf := by
        apply MachineFragCore.ext
        · change f1.regs • y.1.frag.regs = yf.regs
          rw [hf1_regs, hy1]; rfl
        · change f1.tpidr • y.1.frag.tpidr = yf.tpidr
          rw [hf1_tp, hy1]; rfl
        · funext a
          have ha := congrFun (congrArg MachineFragCore.dataMem hfrag) a
          change f1.dataMem a • (if S a then y.1.frag.dataMem a else xw.1.frag.dataMem a) = yf.dataMem a
          by_cases hS : S a
          · simp only [hS, ↓reduceIte]
            rw [hf1_out a hS, hy1]; rfl
          · simp only [hS, ↓reduceIte]
            change (f1 • xw.1.frag).dataMem a = yf.dataMem a
            rw [← ha]
            change w2.1.frag.dataMem a • y.1.frag.dataMem a = yf.dataMem a
            rw [hw2_in a hS, hy1]; rfl
        · change f1.codeMem • y.1.frag.codeMem = yf.codeMem
          rw [hf1_code, hy1]; exact Iris.UORA.unit_left_id
        · change f1.exclBound • y.1.frag.exclBound = yf.exclBound
          rw [hf1_excl, hy1]; exact Iris.UORA.unit_left_id
        · change f1.os • y.1.frag.os = yf.os
          rw [hf1_os, hy1]; exact Iris.UORA.unit_left_id
      cases hya; cases hyf; rfl
    · exact Iris.UORA.unit_left_id (x := y.2)

/-- Extract a disjoint byte-range `ptsTo` (plus any effect-channel bundle `R2`) out of a
    read-continuation wand `ptsTo ea1 dq1 bs1 -∗ (R2 ∗ ∃ dq2 bs2, ptsTo ea2 dq2 bs2 ∗ Q dq2 bs2)`. -/
theorem ptsTo_disjoint_wand_extract_exists
    {ea1 ea2 : BitVec 64} {dq1 : Dfrac} {bs1 : List (BitVec 8)} {len2 : Nat}
    {R2 : SepPropCore V DivW} [hR2 : SepEffFrag R2]
    {Q : Dfrac → List (BitVec 8) → SepPropCore V DivW}
    (hlen1_le : bs1.length ≤ 2 ^ 64) (hlen2_le : len2 ≤ 2 ^ 64)
    (hdisj : ∀ a : BitVec 64, (a - ea1).toNat < bs1.length → ¬ (a - ea2).toNat < len2) :
    (ptsTo ea1 dq1 bs1 ∗ₛ
      (ptsTo ea1 dq1 bs1 -∗ₛ
        (R2 ∗ₛ sepExists (fun dq2 : Dfrac => sepExists (fun bs2 : List (BitVec 8) =>
          pure (bs2.length = len2) ∗ₛ ptsTo ea2 dq2 bs2 ∗ₛ Q dq2 bs2))))) ⊢ₛ
    (ptsTo ea1 dq1 bs1 ∗ₛ R2 ∗ₛ sepExists (fun dq2 : Dfrac => sepExists (fun bs2 : List (BitVec 8) =>
      pure (bs2.length = len2) ∗ₛ ptsTo ea2 dq2 bs2 ∗ₛ (ptsTo ea1 dq1 bs1 -∗ₛ Q dq2 bs2)))) := by
  rcases hR2.effFrag with ⟨fEff, hfEff⟩
  intro n x hx
  obtain ⟨x1, xw, hx_eq, hx1, hxw⟩ := sep_exact_split hx
  obtain ⟨z1, hx1_eq⟩ := ownM_exact_split hx1
  let f1 : MachineFragCore Regs LinuxUR := fragPtsToCore ea1 (dfracToIris dq1) bs1
  let w1 : WorldURCore V DivW := machineFragWorldCore V DivW f1
  have hv_w1xw : ✓{n} (xw • w1) := by
    have h0 : x.val = (xw • w1) • z1 := by
      rw [hx_eq, hx1_eq, Iris.ORA.comm (x := w1 • z1), ← Iris.ORA.assoc]
    exact Iris.ORA.validN_op_left (h0 ▸ x.property)
  have hw1_holds : (ptsTo ea1 dq1 bs1).toU n ⟨w1, Iris.ORA.validN_op_left (Iris.ORA.validN_ne (Iris.OFE.Dist.of_eq Iris.ORA.comm) hv_w1xw)⟩ :=
    Iris.ORA.ordN_refl _
  have hbody := hxw n w1 (Nat.le_refl n) hv_w1xw hw1_holds
  obtain ⟨xR2, xEx, hb, hxR2, hEx⟩ := sep_exact_split hbody
  rcases hEx with ⟨_, ⟨dq2, rfl⟩, _, ⟨bs2, rfl⟩, hEx2⟩
  obtain ⟨xLen, xRest, he, hlen2, hRest⟩ := sep_exact_split hEx2
  obtain ⟨x2, xq, hr, hx2, hxq⟩ := sep_exact_split hRest
  rw [hfEff] at hxR2
  obtain ⟨zR2, hzr⟩ := ownM_exact_split hxR2
  obtain ⟨z2, hz2e⟩ := ownM_exact_split hx2
  let f2 : MachineFragCore Regs LinuxUR := fragPtsToCore ea2 (dfracToIris dq2) bs2
  let w2 : WorldURCore V DivW := stopTraceWorldCore V DivW (fragEffCore fEff) • machineFragWorldCore V DivW f2
  let y : WorldURCore V DivW := ((zR2 • xLen) • z2) • xq
  have hbody_eq : w2 • y = w1 • xw := by
    rw [Iris.ORA.comm (x := w1), hb, he, hr, hzr, hz2e]
    simp only [w2, y]
    ac_rfl
  obtain ⟨rw_, hrw_xw, hrw_y⟩ := dataMem_disjoint_split_world
    (S := fun a => (a - ea2).toNat < len2)
    rfl rfl rfl rfl rfl
    (fun a ha => by
      dsimp only [f1, fragPtsToCore]
      have hlt : ¬ (a - ea1).toNat < bs1.length := fun h1 => hdisj a h1 ha
      simp only [hlen1_le, hlt, ↓reduceIte, ↓reduceDIte])
    rfl
    (fun a ha => by
      change (none : Option DataCellUR) • f2.dataMem a = none
      dsimp only [f2, fragPtsToCore]
      have hle : bs2.length ≤ 2 ^ 64 := hlen2 ▸ hlen2_le
      have hlt : ¬ (a - ea2).toNat < bs2.length := by rw [hlen2]; exact ha
      simp only [hle, hlt, ↓reduceIte, ↓reduceDIte]; rfl)
    hbody_eq
  refine ⟨x1, w2 • rw_, Iris.ORA.ordN_of_dist (Iris.OFE.Dist.of_eq (by rw [hrw_xw, hx_eq])), hx1, ?_⟩
  refine ⟨stopTraceWorldCore V DivW (fragEffCore fEff), machineFragWorldCore V DivW f2 • rw_,
      Iris.ORA.ordN_of_dist (Iris.OFE.Dist.of_eq Iris.ORA.assoc), ?_, _, ⟨dq2, rfl⟩, _, ⟨bs2, rfl⟩, ?_⟩
  · rw [hfEff]
    exact Iris.ORA.ordN_refl _
  · refine ⟨Iris.UORA.unit, machineFragWorldCore V DivW f2 • rw_,
        Iris.ORA.ordN_of_dist (Iris.OFE.Dist.of_eq Iris.UORA.unit_left_id), hlen2,
        machineFragWorldCore V DivW f2, rw_, Iris.ORA.ordN_refl _,
        Iris.ORA.ordN_refl _, ?_⟩
    intro k u hk hvu hu
    obtain ⟨zu, hu_eq⟩ := ownM_exact_split hu
    have hxq_le : xq ≼ rw_ • u := by
      refine ⟨((zR2 • xLen) • z2) • zu, ?_⟩
      rw [hu_eq]
      have : rw_ • (w1 • zu) = (w1 • rw_) • zu := by ac_rfl
      rw [this, hrw_y]
      simp only [y]
      ac_rfl
    exact Iris.UPred.mono (Q dq2 bs2).toU hxq (Iris.IncOrd.incN_ordN (Iris.ORA.incN_of_inc k hxq_le)) hk

/-- Distribute `ptsTo ea1 dq1 bs1` and its continuation wand over a disjunction `A ∨ₛ B`. -/
theorem ptsTo_wand_sepOr {ea1 : BitVec 64} {dq1 : Dfrac} {bs1 : List (BitVec 8)}
    {A B : SepPropCore V DivW} :
    (ptsTo ea1 dq1 bs1 ∗ₛ (ptsTo ea1 dq1 bs1 -∗ₛ (A ∨ₛ B))) ⊢ₛ
      ((ptsTo ea1 dq1 bs1 ∗ₛ (ptsTo ea1 dq1 bs1 -∗ₛ A)) ∨ₛ
        (ptsTo ea1 dq1 bs1 ∗ₛ (ptsTo ea1 dq1 bs1 -∗ₛ B))) := by
  intro n x hx
  obtain ⟨x1, xw, hx_eq, hx1, hxw⟩ := sep_exact_split hx
  obtain ⟨z1, hx1_eq⟩ := ownM_exact_split hx1
  let w1 : WorldURCore V DivW :=
    machineFragWorldCore V DivW (fragPtsToCore ea1 (dfracToIris dq1) bs1)
  have hv_w1xw : ✓{n} (xw • w1) := by
    have h0 : x.val = (xw • w1) • z1 := by
      rw [hx_eq, hx1_eq, Iris.ORA.comm (x := w1 • z1), ← Iris.ORA.assoc]
    exact Iris.ORA.validN_op_left (h0 ▸ x.property)
  have hw1_holds : (ptsTo ea1 dq1 bs1).toU n
      ⟨w1, Iris.ORA.validN_op_left (Iris.ORA.validN_ne (Iris.OFE.Dist.of_eq Iris.ORA.comm) hv_w1xw)⟩ :=
    Iris.ORA.ordN_refl _
  rcases hxw n w1 (Nat.le_refl n) hv_w1xw hw1_holds with hA | hB
  · left
    refine ⟨x1, xw, Iris.ORA.ordN_of_dist (Iris.OFE.Dist.of_eq hx_eq.symm), hx1, ?_⟩
    intro k u hk hvu hu
    obtain ⟨zu, hu_eq⟩ := ownM_exact_split hu
    have hle : xw • w1 ≼ xw • u := ⟨zu, by rw [hu_eq, Iris.ORA.assoc]⟩
    exact Iris.UPred.mono A.toU hA (Iris.IncOrd.incN_ordN (Iris.ORA.incN_of_inc k hle)) hk
  · right
    refine ⟨x1, xw, Iris.ORA.ordN_of_dist (Iris.OFE.Dist.of_eq hx_eq.symm), hx1, ?_⟩
    intro k u hk hvu hu
    obtain ⟨zu, hu_eq⟩ := ownM_exact_split hu
    have hle : xw • w1 ≼ xw • u := ⟨zu, by rw [hu_eq, Iris.ORA.assoc]⟩
    exact Iris.UPred.mono B.toU hB (Iris.IncOrd.incN_ordN (Iris.ORA.incN_of_inc k hle)) hk

/-- Extract a disjoint uninitialized byte-range `ptsToUninit ea2 len2` (plus any effect-channel
    bundle `R2`) out of a read-continuation wand
    `ptsTo ea1 dq1 bs1 -∗ (R2 ∗ ptsToUninit ea2 len2 ∗ Q)`. -/
theorem ptsTo_disjoint_wand_extract_uninit
    {ea1 ea2 : BitVec 64} {dq1 : Dfrac} {bs1 : List (BitVec 8)} {len2 : Nat}
    {R2 : SepPropCore V DivW} [hR2 : SepEffFrag R2]
    {Q : SepPropCore V DivW}
    (hlen1_le : bs1.length ≤ 2 ^ 64) (hlen2_le : len2 ≤ 2 ^ 64)
    (hdisj : ∀ a : BitVec 64, (a - ea1).toNat < bs1.length → ¬ (a - ea2).toNat < len2) :
    (ptsTo ea1 dq1 bs1 ∗ₛ
      (ptsTo ea1 dq1 bs1 -∗ₛ (R2 ∗ₛ ptsToUninit ea2 len2 ∗ₛ Q))) ⊢ₛ
    (ptsTo ea1 dq1 bs1 ∗ₛ R2 ∗ₛ ptsToUninit ea2 len2 ∗ₛ (ptsTo ea1 dq1 bs1 -∗ₛ Q)) := by
  rcases hR2.effFrag with ⟨fEff, hfEff⟩
  intro n x hx
  obtain ⟨x1, xw, hx_eq, hx1, hxw⟩ := sep_exact_split hx
  obtain ⟨z1, hx1_eq⟩ := ownM_exact_split hx1
  let f1 : MachineFragCore Regs LinuxUR := fragPtsToCore ea1 (dfracToIris dq1) bs1
  let w1 : WorldURCore V DivW := machineFragWorldCore V DivW f1
  have hv_w1xw : ✓{n} (xw • w1) := by
    have h0 : x.val = (xw • w1) • z1 := by
      rw [hx_eq, hx1_eq, Iris.ORA.comm (x := w1 • z1), ← Iris.ORA.assoc]
    exact Iris.ORA.validN_op_left (h0 ▸ x.property)
  have hw1_holds : (ptsTo ea1 dq1 bs1).toU n
      ⟨w1, Iris.ORA.validN_op_left (Iris.ORA.validN_ne (Iris.OFE.Dist.of_eq Iris.ORA.comm) hv_w1xw)⟩ :=
    Iris.ORA.ordN_refl _
  have hbody := hxw n w1 (Nat.le_refl n) hv_w1xw hw1_holds
  obtain ⟨xR2, xRest, hb, hxR2, hRest⟩ := sep_exact_split hbody
  obtain ⟨x2, xq, hr, hx2, hxq⟩ := sep_exact_split hRest
  rw [hfEff] at hxR2
  obtain ⟨zR2, hzr⟩ := ownM_exact_split hxR2
  obtain ⟨z2, hz2e⟩ := ownM_exact_split hx2
  let f2 : MachineFragCore Regs LinuxUR := fragPtsToUninitCore ea2 len2
  let w2 : WorldURCore V DivW := stopTraceWorldCore V DivW (fragEffCore fEff) • machineFragWorldCore V DivW f2
  let y : WorldURCore V DivW := (zR2 • z2) • xq
  have hbody_eq : w2 • y = w1 • xw := by
    rw [Iris.ORA.comm (x := w1), hb, hr, hzr, hz2e]
    simp only [w2, y]
    ac_rfl
  obtain ⟨rw_, hrw_xw, hrw_y⟩ := dataMem_disjoint_split_world
    (S := fun a => (a - ea2).toNat < len2)
    rfl rfl rfl rfl rfl
    (fun a ha => by
      dsimp only [f1, fragPtsToCore]
      have hlt : ¬ (a - ea1).toNat < bs1.length := fun h1 => hdisj a h1 ha
      simp only [hlen1_le, hlt, ↓reduceIte, ↓reduceDIte])
    rfl
    (fun a ha => by
      change (none : Option DataCellUR) • f2.dataMem a = none
      dsimp only [f2, fragPtsToUninitCore]
      simp only [hlen2_le, ha, ↓reduceIte]; rfl)
    hbody_eq
  refine ⟨x1, w2 • rw_, Iris.ORA.ordN_of_dist (Iris.OFE.Dist.of_eq (by rw [hrw_xw, hx_eq])), hx1, ?_⟩
  refine ⟨stopTraceWorldCore V DivW (fragEffCore fEff), machineFragWorldCore V DivW f2 • rw_,
      Iris.ORA.ordN_of_dist (Iris.OFE.Dist.of_eq Iris.ORA.assoc), ?_,
      machineFragWorldCore V DivW f2, rw_, Iris.ORA.ordN_refl _,
      Iris.ORA.ordN_refl _, ?_⟩
  · rw [hfEff]
    exact Iris.ORA.ordN_refl _
  · intro k u hk hvu hu
    obtain ⟨zu, hu_eq⟩ := ownM_exact_split hu
    have hxq_le : xq ≼ rw_ • u := by
      refine ⟨(zR2 • z2) • zu, ?_⟩
      rw [hu_eq]
      have : rw_ • (w1 • zu) = (w1 • rw_) • zu := by ac_rfl
      rw [this, hrw_y]
      simp only [y]
      ac_rfl
    exact Iris.UPred.mono Q.toU hxq (Iris.IncOrd.incN_ordN (Iris.ORA.incN_of_inc k hxq_le)) hk

private theorem execAtEff_ptsToWritable_disjoint_wand_extract_core
    {A : LinuxEffArch State Regs DivW}
    {ea1 ea2 : BitVec 64} {len1 len2 : Nat} {newBs1 : List (BitVec 8)}
    {R2 Q : SepPropCore A.view DivW} {fEff : EffFragCore DivW}
    (hfEff : R2.toU = ownEffFragCore A.view DivW fEff)
    (hlen1 : newBs1.length = len1) (hlen1_le : len1 ≤ 2 ^ 64) (hlen2_le : len2 ≤ 2 ^ 64)
    (hdisj : ∀ a : BitVec 64, (a - ea1).toNat < len1 → ¬ (a - ea2).toNat < len2)
    (hUpdState : ∀ (allowOom : Bool) (s0 : State) (f : MachineFragCore Regs LinuxUR),
      UserVaMappedCore A.view.vaCfg.vaLimit (A.view.stateMem s0) →
      SigStateInvCore (A.view.stateOs s0) →
      (MachineRelPropOomCore A.view allowOom s0 (fragPtsToUninitCore ea1 len1 • f) ∨
       ∃ bsOld, bsOld.length = len1 ∧
         MachineRelPropOomCore A.view allowOom s0 (fragPtsToCore ea1 (.own 1) bsOld • f)) →
      ∃ s1 : State,
        UserVaMappedCore A.view.vaCfg.vaLimit (A.view.stateMem s1) ∧
        SigStateInvCore (A.view.stateOs s1) ∧
        MachineRelPropOomCore A.view allowOom s1 (fragPtsToCore ea1 (.own 1) newBs1 • f))
    {allowOom : Bool} {s : State} {n : Nat} {x1 xw xk x_m x_st zm : WorldURCore A.view DivW}
    (hxm_eq : x_m = machineAuthWorldOomCore A.view DivW allowOom s • zm)
    (hv_x : ✓{n} ((x1 • (xw • xk)) • (x_m • x_st)))
    (hx1 : (ptsToWritable ea1 len1).toU n
      ⟨x1, Iris.ORA.validN_op_left (Iris.ORA.validN_op_left hv_x)⟩)
    (hxw : iprop((ptsTo ea1 .full newBs1).toU -∗ (R2.toU ∗ (ptsToWritable ea2 len2).toU ∗ Q.toU)) n
      ⟨xw, Iris.ORA.validN_op_left (Iris.ORA.validN_op_left
        (Iris.ORA.validN_ne (Iris.OFE.Dist.of_eq Iris.ORA.comm) (Iris.ORA.validN_op_left hv_x)))⟩) :
    ∃ (xPre : WorldURCore A.view DivW) (hv_xk_xPre : ✓{n} (xk • xPre)),
      xPre = x1 • xw ∧
      (iprop((ptsToWritable ea1 len1).toU ∗ R2.toU ∗ (ptsToWritable ea2 len2).toU ∗
        ((ptsTo ea1 .full newBs1).toU -∗ Q.toU))) n
      ⟨xPre, Iris.ORA.validN_op_left (Iris.ORA.validN_ne (Iris.OFE.Dist.of_eq Iris.ORA.comm) hv_xk_xPre)⟩ := by
  have hxw_auth : xw.1.auth = none := by
    cases ha : xw.1.auth with
    | none => rfl
    | some pa =>
        rcases pa with ⟨dq, _⟩
        have hv0_w : ✓{0} ((x1 • (xw • xk)) • (x_m • x_st)) :=
          Iris.ORA.validN_of_le (Nat.zero_le n) hv_x
        have hv0 : ✓{0} ((x1 • (xw • xk)) • (x_m • x_st)).1 := hv0_w.1
        rw [hxm_eq] at hv0
        have hv_pair : ✓{0} (authStateOomCore A.view allowOom s • xw.1) := by
          have hsub : authStateOomCore A.view allowOom s • xw.1 ≼
              ((x1.1 • (xw.1 • xk.1)) • ((authStateOomCore A.view allowOom s • zm.1) • x_st.1)) :=
            ⟨(x1.1 • xk.1) • (zm.1 • x_st.1), by ac_rfl⟩
          exact validN_of_inc_core hsub hv0
        dsimp only [Iris.ORA.ValidN, Iris.View.ValidN, Iris.ORA.op, Iris.View.Op,
          authStateOomCore, Iris.optionOp] at hv_pair
        rw [ha] at hv_pair
        exact False.elim (dfrac_not_validN_own_one_op dq hv_pair.1)
  let f1 : MachineFragCore Regs LinuxUR := fragPtsToCore ea1 (.own 1) newBs1
  let w1 : WorldURCore A.view DivW := machineFragWorldCore A.view DivW f1
  have hv_xw_w1 : ✓{n} (xw • w1) := by
    have hv_xw : ✓{n} xw :=
      validN_of_inc_core ⟨(x1 • xk) • (x_m • x_st), by ac_rfl⟩ hv_x
    refine ⟨?_, ?_⟩
    · have hOldRel : ∃ (ao0 : Bool) (s0 : State),
          UserVaMappedCore A.view.vaCfg.vaLimit (A.view.stateMem s0) ∧
          SigStateInvCore (A.view.stateOs s0) ∧
          (MachineRelPropOomCore A.view ao0 s0 (fragPtsToUninitCore (Regs := Regs) ea1 len1 • xw.1.frag) ∨
           ∃ bsOld, bsOld.length = len1 ∧
             MachineRelPropOomCore A.view ao0 s0 (fragPtsToCore (Regs := Regs) ea1 (.own 1) bsOld • xw.1.frag)) := by
        rcases hx1 with hx1_u | ⟨_, ⟨bsOld, rfl⟩, hx1_p⟩
        · obtain ⟨z1, hx1_eq⟩ := ownM_exact_split hx1_u
          have hsub : machineFragWorldCore A.view DivW (fragPtsToUninitCore ea1 len1) • xw ≼
              (x1 • (xw • xk)) • (x_m • x_st) :=
            ⟨(z1 • xk) • (x_m • x_st), by rw [hx1_eq]; ac_rfl⟩
          have hv1 := (validN_of_inc_core hsub hv_x).1
          have ha_none : (machineFragWorldCore A.view DivW (fragPtsToUninitCore ea1 len1) • xw).1.auth = none := by
            change (none : Option (Iris.DFrac × Iris.Agree (DiscreteVal (State × Bool)))) • xw.1.auth = none; rw [hxw_auth]; rfl
          rcases hv_u : (machineFragWorldCore A.view DivW (fragPtsToUninitCore ea1 len1) • xw).1 with ⟨ua, uf⟩
          have hua : ua = none := by rw [← ha_none, hv_u]
          have huf : uf = fragPtsToUninitCore (Regs := Regs) ea1 len1 • xw.1.frag := (congrArg Iris.View.frag hv_u).symm
          subst hua; subst huf; rw [hv_u] at hv1
          rcases hv1 with ⟨s0, hva, hsig, hrel⟩
          exact ⟨s0.val.2, s0.val.1, hva, hsig, Or.inl hrel⟩
        · obtain ⟨xLen, xP, hdp_eq, hlenOld, hxP⟩ := sep_exact_split hx1_p
          obtain ⟨z1, hz1_eq⟩ := ownM_exact_split hxP
          have hsub : machineFragWorldCore A.view DivW (fragPtsToCore ea1 (.own 1) bsOld) • xw ≼
              (x1 • (xw • xk)) • (x_m • x_st) :=
            ⟨((xLen • z1) • xk) • (x_m • x_st), by rw [hdp_eq, hz1_eq]; ac_rfl⟩
          have hv1 := (validN_of_inc_core hsub hv_x).1
          have ha_none : (machineFragWorldCore A.view DivW (fragPtsToCore ea1 (.own 1) bsOld) • xw).1.auth = none := by
            change (none : Option (Iris.DFrac × Iris.Agree (DiscreteVal (State × Bool)))) • xw.1.auth = none; rw [hxw_auth]; rfl
          rcases hv_u : (machineFragWorldCore A.view DivW (fragPtsToCore ea1 (.own 1) bsOld) • xw).1 with ⟨ua, uf⟩
          have hua : ua = none := by rw [← ha_none, hv_u]
          have huf : uf = fragPtsToCore (Regs := Regs) ea1 (.own 1) bsOld • xw.1.frag :=
            (congrArg Iris.View.frag hv_u).symm
          subst hua; subst huf; rw [hv_u] at hv1
          rcases hv1 with ⟨s0, hva, hsig, hrel⟩
          exact ⟨s0.val.2, s0.val.1, hva, hsig, Or.inr ⟨bsOld, hlenOld, hrel⟩⟩
      rcases hOldRel with ⟨ao0, s0, hva, hsig, hrel⟩
      obtain ⟨s1, hva1, hsig1, hrel1⟩ := hUpdState ao0 s0 xw.1.frag hva hsig hrel
      have ha_new : (xw • w1).1.auth = none := by
        change xw.1.auth • (none : Option (Iris.DFrac × Iris.Agree (DiscreteVal (State × Bool)))) = none; rw [hxw_auth]; rfl
      rcases hv_n : (xw • w1).1 with ⟨na, nf⟩
      have hna : na = none := by rw [← ha_new, hv_n]
      have hnf : nf = xw.1.frag • f1 := (congrArg Iris.View.frag hv_n).symm
      subst hna; subst hnf
      refine ⟨DiscreteVal.mk (s1, ao0), hva1, hsig1, ?_⟩
      rw [Iris.ORA.comm]
      exact hrel1
    · change ✓{n} (xw.2 • (Iris.UORA.unit : StopTraceURCore State DivW × GhostUR))
      rw [unit_right_id_core]; exact hv_xw.2
  have hw1_holds : (ptsTo ea1 .full newBs1).toU n
      ⟨w1, Iris.ORA.validN_op_left (Iris.ORA.validN_ne (Iris.OFE.Dist.of_eq Iris.ORA.comm) hv_xw_w1)⟩ :=
    Iris.ORA.ordN_refl _
  have hbody := hxw n w1 (Nat.le_refl n) hv_xw_w1 hw1_holds
  obtain ⟨xR2, xRest2, hb, hxR2, hRest2⟩ := sep_exact_split hbody
  obtain ⟨x2, xq, hr, hx2, hxq⟩ := sep_exact_split hRest2
  rw [hfEff] at hxR2
  obtain ⟨zR2, hzr⟩ := ownM_exact_split hxR2
  have hNew2Ex : ∃ (f2 : MachineFragCore Regs LinuxUR) (z2 : WorldURCore A.view DivW),
      x2 = machineFragWorldCore A.view DivW f2 • z2 ∧
      (∀ a, ¬ (a - ea2).toNat < len2 → f2.dataMem a = none) ∧
      (∀ (w : WorldURCore A.view DivW) (hw : ✓{n} w), machineFragWorldCore A.view DivW f2 = w →
        (ptsToWritable ea2 len2).toU n ⟨w, hw⟩) := by
    rcases hx2 with hx2_u | ⟨_, ⟨bs2, rfl⟩, hx2_p⟩
    · obtain ⟨z2, hz2_eq⟩ := ownM_exact_split hx2_u
      refine ⟨fragPtsToUninitCore ea2 len2, z2,
        hz2_eq,
        fun a ha => by dsimp only [fragPtsToUninitCore]; simp only [hlen2_le, ↓reduceIte, ha],
        fun w hw heq => by
          subst heq
          exact Or.inl (Iris.ORA.ordN_refl _)⟩
    · obtain ⟨xL2, xP2, hdp2_eq, hlen2, hxP2⟩ := sep_exact_split hx2_p
      obtain ⟨z2, hz2_eq⟩ := ownM_exact_split hxP2
      refine ⟨fragPtsToCore ea2 (.own 1) bs2, xL2 • z2,
        by rw [hdp2_eq, hz2_eq]; ac_rfl,
        fun a ha => by
          dsimp only [fragPtsToCore]
          have hle : bs2.length ≤ 2 ^ 64 := hlen2 ▸ hlen2_le
          have hlt : ¬ (a - ea2).toNat < bs2.length := by rw [hlen2]; exact ha
          simp only [hle, hlt, ↓reduceIte, ↓reduceDIte],
        fun w hw heq => by
          subst heq
          exact Or.inr ⟨_, ⟨bs2, rfl⟩, Iris.UORA.unit, machineFragWorldCore A.view DivW (fragPtsToCore ea2 (.own 1) bs2),
            Iris.ORA.ordN_of_dist (Iris.OFE.Dist.of_eq Iris.UORA.unit_left_id), hlen2,
            Iris.ORA.ordN_refl _⟩⟩
  rcases hNew2Ex with ⟨f2, z2, hx2_eq, hf2_out, hf2_holds⟩
  let w2 : WorldURCore A.view DivW := stopTraceWorldCore A.view DivW (fragEffCore fEff) • machineFragWorldCore A.view DivW f2
  let y : WorldURCore A.view DivW := (zR2 • z2) • xq
  have hbody_eq : w2 • y = w1 • xw := by
    rw [Iris.ORA.comm (x := w1), hb, hr, hzr, hx2_eq]
    simp only [w2, y]
    ac_rfl
  obtain ⟨rw_, hrw_xw, hrw_y⟩ := dataMem_disjoint_split_world
    (S := fun a => (a - ea2).toNat < len2)
    rfl rfl rfl rfl rfl
    (fun a ha => by
      dsimp only [f1, fragPtsToCore]
      have hle : newBs1.length ≤ 2 ^ 64 := hlen1 ▸ hlen1_le
      have hlt : ¬ (a - ea1).toNat < newBs1.length := fun h1 => hdisj a (hlen1 ▸ h1) ha
      simp only [hle, hlt, ↓reduceIte, ↓reduceDIte])
    rfl
    (fun a ha => by
      change (none : Option DataCellUR) • f2.dataMem a = none
      exact hf2_out a ha)
    hbody_eq
  let xPre : WorldURCore A.view DivW := x1 • (w2 • rw_)
  have hxPre_eq : xPre = x1 • xw := by simp only [xPre, hrw_xw]
  have hv_xk_xPre : ✓{n} (xk • xPre) :=
    validN_of_inc_core ⟨x_m • x_st, by rw [hxPre_eq]; ac_rfl⟩ hv_x
  refine ⟨xPre, hv_xk_xPre, hxPre_eq, ?_⟩
  refine ⟨x1, w2 • rw_, Iris.ORA.ordN_refl _, hx1, ?_⟩
  refine ⟨stopTraceWorldCore A.view DivW (fragEffCore fEff), machineFragWorldCore A.view DivW f2 • rw_,
    Iris.ORA.ordN_of_dist (Iris.OFE.Dist.of_eq Iris.ORA.assoc), ?_, ?_⟩
  · rw [hfEff]
    exact Iris.ORA.ordN_refl _
  · refine ⟨machineFragWorldCore A.view DivW f2, rw_, Iris.ORA.ordN_refl _, hf2_holds _ _ rfl, ?_⟩
    intro k u hk hvu hu
    obtain ⟨zu, hu_eq⟩ := ownM_exact_split hu
    have hu_eq : u = w1 • zu := hu_eq
    have hxq_le : xq ≼ rw_ • u := by
      refine ⟨(zR2 • z2) • zu, ?_⟩
      rw [hu_eq]
      have : rw_ • (w1 • zu) = (w1 • rw_) • zu := by ac_rfl
      rw [this, hrw_y]
      simp only [y]
      ac_rfl
    exact Iris.UPred.mono Q.toU hxq (Iris.IncOrd.incN_ordN (Iris.ORA.incN_of_inc k hxq_le)) hk

/-- Extract a disjoint byte-range `ptsToWritable ea2 len2` (plus effect bundle `R2`) out of a
    store-continuation wand `ptsTo ea1 .full newBs1 -∗ (R2 ∗ ptsToWritable ea2 len2 ∗ Q)`
    inside `ExecAtEff`, given a state-update witness `hUpdState` showing that overwriting the
    exclusively-owned writable range `[ea1, ea1+len1)` with `newBs1` preserves validity. -/
theorem execAtEff_ptsToWritable_disjoint_wand_extract
    {A : LinuxEffArch State Regs DivW}
    {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop}
    {pc ea1 ea2 : BitVec 64} {len1 len2 : Nat} {newBs1 : List (BitVec 8)}
    {R2 Q : SepPropCore A.view DivW} [hR2 : SepEffFrag R2]
    (hlen1 : newBs1.length = len1) (hlen1_le : len1 ≤ 2 ^ 64) (hlen2_le : len2 ≤ 2 ^ 64)
    (hdisj : ∀ a : BitVec 64, (a - ea1).toNat < len1 → ¬ (a - ea2).toNat < len2)
    (hUpdState : ∀ (allowOom : Bool) (s0 : State) (f : MachineFragCore Regs LinuxUR),
      UserVaMappedCore A.view.vaCfg.vaLimit (A.view.stateMem s0) →
      SigStateInvCore (A.view.stateOs s0) →
      (MachineRelPropOomCore A.view allowOom s0 (fragPtsToUninitCore ea1 len1 • f) ∨
       ∃ bsOld, bsOld.length = len1 ∧
         MachineRelPropOomCore A.view allowOom s0 (fragPtsToCore ea1 (.own 1) bsOld • f)) →
      ∃ s1 : State,
        UserVaMappedCore A.view.vaCfg.vaLimit (A.view.stateMem s1) ∧
        SigStateInvCore (A.view.stateOs s1) ∧
        MachineRelPropOomCore A.view allowOom s1 (fragPtsToCore ea1 (.own 1) newBs1 • f)) :
    (ptsToWritable ea1 len1 ∗ₛ
      (ptsTo ea1 .full newBs1 -∗ₛ (R2 ∗ₛ ptsToWritable ea2 len2 ∗ₛ Q)) ∗ₛ
      ((ptsToWritable ea1 len1 ∗ₛ R2 ∗ₛ ptsToWritable ea2 len2 ∗ₛ (ptsTo ea1 .full newBs1 -∗ₛ Q)) -∗ₛ
        ExecAtEff A onExit pc)) ⊢ₛ
      ExecAtEff A onExit pc := by
  rcases hR2.effFrag with ⟨fEff, hfEff⟩
  change iprop((ptsToWritable ea1 len1).toU ∗
      ((ptsTo ea1 .full newBs1).toU -∗ (R2.toU ∗ (ptsToWritable ea2 len2).toU ∗ Q.toU)) ∗
      (((ptsToWritable ea1 len1).toU ∗ R2.toU ∗ (ptsToWritable ea2 len2).toU ∗
        ((ptsTo ea1 .full newBs1).toU -∗ Q.toU)) -∗ ExecAtEffRawCore A onExit pc)) ⊢
    ExecAtEffRawCore A onExit pc
  unfold ExecAtEffRawCore
  apply Iris.BI.and_intro
  · unfold ExecAtEffStrictRawCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun eff0 => ?_
    refine Iris.BI.forall_intro fun memCap => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    refine ((Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp).trans ?_
    refine pure_sep_elim_l_core fun ⟨hrun, hpc, hlast⟩ => ?_
    intro n x hx
    obtain ⟨x_all, x_si, h1, hx_all, hx_si⟩ := sep_exact_split hx
    obtain ⟨x1, x_rest, h2, hx1, hx_rest⟩ := sep_exact_split hx_all
    obtain ⟨xw, xk, h3, hxw, hxk⟩ := sep_exact_split hx_rest
    obtain ⟨x_m, x_st, h4, hm, hst⟩ := sep_exact_split hx_si
    obtain ⟨zm, hxm_eq⟩ := ownM_exact_split hm
    have hx_eq : x.val = (x1 • (xw • xk)) • (x_m • x_st) := by rw [h1, h2, h3, h4]
    have hv_x : ✓{n} ((x1 • (xw • xk)) • (x_m • x_st)) := hx_eq ▸ x.property
    obtain ⟨xPre, hv_xk_xPre, hxPre_eq, hxPre_holds⟩ :=
      execAtEff_ptsToWritable_disjoint_wand_extract_core
        hfEff hlen1 hlen1_le hlen2_le hdisj hUpdState (allowOom := false) hxm_eq hv_x hx1 hxw
    have hexec := (hxk n xPre (Nat.le_refl n) hv_xk_xPre hxPre_holds).1
    have hstep1 := hexec _ ⟨box, rfl⟩ _ ⟨horizon, rfl⟩ _ ⟨tr, rfl⟩ _ ⟨eff0, rfl⟩ _ ⟨memCap, rfl⟩ _ ⟨s, rfl⟩
      n Iris.UORA.unit (Nat.le_refl n)
      (by rw [unit_right_id_core]; exact hv_xk_xPre) ⟨hrun, hpc, hlast⟩
    have hperm_final : ((xk • xPre) • (Iris.UORA.unit : WorldURCore A.view DivW)) • (x_m • x_st) = x.val := by
      rw [unit_right_id_core, hxPre_eq, hx_eq]; ac_rfl
    have hsi_holds :
        (iprop(StateInterpCore A.view DivW s ∗
          StopTraceEffInterpCore A.view DivW box.val tr true eff0 (A.stateDit s) memCap horizon)) n
        ⟨x_m • x_st, Iris.ORA.validN_op_left (Iris.ORA.validN_ne (Iris.OFE.Dist.of_eq (by rw [← hperm_final]; exact Iris.ORA.comm)) x.property)⟩ :=
      ⟨x_m, x_st, Iris.ORA.ordN_refl _, hm, hst⟩
    have hres := hstep1 n (x_m • x_st) (Nat.le_refl n) (hperm_final.symm ▸ x.property) hsi_holds
    exact Iris.UPred.mono _ hres (Iris.ORA.ordN_of_dist (Iris.OFE.Dist.of_eq hperm_final)) (Nat.le_refl n)
  · apply Iris.BI.and_intro
    · unfold ExecAtEffOomRawCore
      refine Iris.BI.forall_intro fun oomBox => ?_
      refine Iris.BI.forall_intro fun eff0 => ?_
      refine Iris.BI.forall_intro fun memCap => ?_
      refine Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      refine ((Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp).trans ?_
      refine pure_sep_elim_l_core fun ⟨hrun, hpc⟩ => ?_
      intro n x hx
      obtain ⟨x_all, x_si, h1, hx_all, hx_si⟩ := sep_exact_split hx
      obtain ⟨x1, x_rest, h2, hx1, hx_rest⟩ := sep_exact_split hx_all
      obtain ⟨xw, xk, h3, hxw, hxk⟩ := sep_exact_split hx_rest
      obtain ⟨x_m, x_st, h4, hm, hst⟩ := sep_exact_split hx_si
      obtain ⟨zm, hxm_eq⟩ := ownM_exact_split hm
      have hx_eq : x.val = (x1 • (xw • xk)) • (x_m • x_st) := by rw [h1, h2, h3, h4]
      have hv_x : ✓{n} ((x1 • (xw • xk)) • (x_m • x_st)) := hx_eq ▸ x.property
      obtain ⟨xPre, hv_xk_xPre, hxPre_eq, hxPre_holds⟩ :=
        execAtEff_ptsToWritable_disjoint_wand_extract_core
          hfEff hlen1 hlen1_le hlen2_le hdisj hUpdState (allowOom := true) hxm_eq hv_x hx1 hxw
      have hexec := (hxk n xPre (Nat.le_refl n) hv_xk_xPre hxPre_holds).2.1
      have hstep1 := hexec _ ⟨oomBox, rfl⟩ _ ⟨eff0, rfl⟩ _ ⟨memCap, rfl⟩ _ ⟨s, rfl⟩
        n Iris.UORA.unit (Nat.le_refl n)
        (by rw [unit_right_id_core]; exact hv_xk_xPre) ⟨hrun, hpc⟩
      have hperm_final : ((xk • xPre) • (Iris.UORA.unit : WorldURCore A.view DivW)) • (x_m • x_st) = x.val := by
        rw [unit_right_id_core, hxPre_eq, hx_eq]; ac_rfl
      have hsi_holds :
          (iprop(StateInterpOomCore A.view DivW true s ∗
            StopTraceEffInterpOomCore A.view DivW oomBox.val true eff0 (A.stateDit s) memCap)) n
          ⟨x_m • x_st, Iris.ORA.validN_op_left (Iris.ORA.validN_ne (Iris.OFE.Dist.of_eq (by rw [← hperm_final]; exact Iris.ORA.comm)) x.property)⟩ :=
        ⟨x_m, x_st, Iris.ORA.ordN_refl _, hm, hst⟩
      have hres := hstep1 n (x_m • x_st) (Nat.le_refl n) (hperm_final.symm ▸ x.property) hsi_holds
      exact Iris.UPred.mono _ hres (Iris.ORA.ordN_of_dist (Iris.OFE.Dist.of_eq hperm_final)) (Nat.le_refl n)
    · unfold ExecAtEffOomPartialRawCore
      refine Iris.BI.forall_intro fun box => ?_
      refine Iris.BI.forall_intro fun horizon => ?_
      refine Iris.BI.forall_intro fun tr => ?_
      refine Iris.BI.forall_intro fun eff0 => ?_
      refine Iris.BI.forall_intro fun memCap => ?_
      refine Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      refine ((Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp).trans ?_
      refine pure_sep_elim_l_core fun ⟨hrun, hpc, hlast⟩ => ?_
      intro n x hx
      obtain ⟨x_all, x_si, h1, hx_all, hx_si⟩ := sep_exact_split hx
      obtain ⟨x1, x_rest, h2, hx1, hx_rest⟩ := sep_exact_split hx_all
      obtain ⟨xw, xk, h3, hxw, hxk⟩ := sep_exact_split hx_rest
      obtain ⟨x_m, x_st, h4, hm, hst⟩ := sep_exact_split hx_si
      obtain ⟨zm, hxm_eq⟩ := ownM_exact_split hm
      have hx_eq : x.val = (x1 • (xw • xk)) • (x_m • x_st) := by rw [h1, h2, h3, h4]
      have hv_x : ✓{n} ((x1 • (xw • xk)) • (x_m • x_st)) := hx_eq ▸ x.property
      obtain ⟨xPre, hv_xk_xPre, hxPre_eq, hxPre_holds⟩ :=
        execAtEff_ptsToWritable_disjoint_wand_extract_core
          hfEff hlen1 hlen1_le hlen2_le hdisj hUpdState (allowOom := true) hxm_eq hv_x hx1 hxw
      have hexec := (hxk n xPre (Nat.le_refl n) hv_xk_xPre hxPre_holds).2.2
      have hstep1 := hexec _ ⟨box, rfl⟩ _ ⟨horizon, rfl⟩ _ ⟨tr, rfl⟩ _ ⟨eff0, rfl⟩ _ ⟨memCap, rfl⟩ _ ⟨s, rfl⟩
        n Iris.UORA.unit (Nat.le_refl n)
        (by rw [unit_right_id_core]; exact hv_xk_xPre) ⟨hrun, hpc, hlast⟩
      have hperm_final : ((xk • xPre) • (Iris.UORA.unit : WorldURCore A.view DivW)) • (x_m • x_st) = x.val := by
        rw [unit_right_id_core, hxPre_eq, hx_eq]; ac_rfl
      have hsi_holds :
          (iprop(StateInterpOomCore A.view DivW true s ∗
            StopTraceEffInterpCore A.view DivW box.val tr true eff0 (A.stateDit s) memCap horizon)) n
          ⟨x_m • x_st, Iris.ORA.validN_op_left (Iris.ORA.validN_ne (Iris.OFE.Dist.of_eq (by rw [← hperm_final]; exact Iris.ORA.comm)) x.property)⟩ :=
        ⟨x_m, x_st, Iris.ORA.ordN_refl _, hm, hst⟩
      have hres := hstep1 n (x_m • x_st) (Nat.le_refl n) (hperm_final.symm ▸ x.property) hsi_holds
      exact Iris.UPred.mono _ hres (Iris.ORA.ordN_of_dist (Iris.OFE.Dist.of_eq hperm_final)) (Nat.le_refl n)

private theorem dataCellRel_of_mem_eq_full {m1 m2 : Memory} {a : BitVec 64} {b : BitVec 8}
    {c : DataCellUR}
    (h1 : DataCellRel m1 a c)
    (hm1 : m1.perm a = some Perm.rw ∧ m1.isLazyFree a = false ∧ m1.read8 a = b)
    (hm2 : m2.perm a = some Perm.rw ∧ m2.isLazyFree a = false ∧ m2.read8 a = b) :
    DataCellRel m2 a c := by
  rcases c with (⟨⟨_ | _ | _⟩⟩ | _) | ⟨dq, ag⟩ | _
  · exact ⟨hm2.1, hm2.2.1⟩
  · exfalso; dsimp only [DataCellRel] at h1; rw [hm1.1] at h1; cases h1.1
  · exact hm2.1
  · exact h1.elim
  · rcases h1 with ⟨hdq, b', hag, _, hr8, _⟩
    have hbb : b' = b := hr8.symm.trans hm1.2.2
    subst hbb
    refine ⟨hdq, b', hag, hm2.2.1, hm2.2.2, ?_⟩
    cases dq with
    | own _ => exact hm2.1
    | ownDiscard _ => exact hm2.1
    | discard => rw [hm2.1]; rfl
  · exact h1.elim

private theorem dataCellRel_excl_or_own_one_frame_none {m : Memory} {a : BitVec 64}
    {f1a f2a : Option DataCellUR}
    (hf1 : f1a = some (.inl (.excl ⟨.uninit⟩)) ∨
      ∃ b : BitVec 8, f1a = some (.inr (.own 1, Iris.toAgree ⟨b⟩)))
    (hrel : ∀ c0, f1a • f2a = some c0 → DataCellRel m a c0) :
    f2a = none := by
  cases f2a with
  | none => rfl
  | some c2 =>
      exfalso
      rcases hf1 with rfl | ⟨b, rfl⟩
      · have hc := hrel _ rfl
        rcases c2 with _ | _ | _ <;> exact hc
      · have hc := hrel _ rfl
        rcases c2 with _ | ⟨dq2, ag2⟩ | _
        · exact hc
        · exact dfrac_not_validN_own_one_op dq2 (Iris.ORA.valid_iff_validN.mp hc.1 0)
        · exact hc

private def clearDataMemFrag {Regs : Type} (S : BitVec 64 → Prop) [DecidablePred S]
    (f : MachineFragCore Regs LinuxUR) : MachineFragCore Regs LinuxUR :=
  { f with dataMem := fun a => if S a then none else f.dataMem a }

private def keepDataMemFrag {Regs : Type} (S : BitVec 64 → Prop) [DecidablePred S]
    (f : MachineFragCore Regs LinuxUR) : MachineFragCore Regs LinuxUR :=
  { regs := none
    tpidr := none
    dataMem := fun a => if S a then f.dataMem a else none
    codeMem := fun _ => none
    exclBound := Iris.UORA.unit
    os := {} }

private theorem clearDataMemFrag_inc {Regs : Type} (S : BitVec 64 → Prop) [DecidablePred S]
    (f : MachineFragCore Regs LinuxUR) :
    clearDataMemFrag S f ≼ f := by
  refine ⟨keepDataMemFrag S f, ?_⟩
  apply MachineFragCore.ext
  · change f.regs = Iris.ORA.op f.regs none; cases f.regs <;> rfl
  · change f.tpidr = Iris.ORA.op f.tpidr none; cases f.tpidr <;> rfl
  · funext a
    change f.dataMem a = Iris.ORA.op (if S a then none else f.dataMem a) (if S a then f.dataMem a else none)
    by_cases hS : S a
    · simp only [hS, ↓reduceIte]; rfl
    · simp only [hS, ↓reduceIte]; cases f.dataMem a <;> rfl
  · funext a; change f.codeMem a = Iris.ORA.op (f.codeMem a) none; cases f.codeMem a <;> rfl
  · change f.exclBound = Iris.ORA.op f.exclBound Iris.UORA.unit
    rw [Iris.ORA.comm]; exact Iris.UORA.unit_left_id.symm
  · change f.os = Iris.ORA.op f.os Iris.UORA.unit
    rw [Iris.ORA.comm]; exact Iris.UORA.unit_left_id.symm

private def clearDataMemWorld (S : BitVec 64 → Prop) [DecidablePred S]
    (w : WorldURCore V DivW) : WorldURCore V DivW :=
  (⟨w.1.auth, clearDataMemFrag S w.1.frag⟩, w.2)

private theorem machineRelPropCore_transfer_range {State Regs : Type}
    (V : LinuxCpuView State Regs) {allowOom1 allowOom2 : Bool} {s1 s2 : State}
    {ea1 : BitVec 64} {len1 : Nat} {newBs1 : List (BitVec 8)}
    {fSub fBig fOut fXf : MachineFragCore Regs LinuxUR}
    (hlen1 : newBs1.length = len1) (hlen1_le : len1 ≤ 2 ^ 64)
    (hS1_s1 : MachineRelPropOomCore V allowOom1 s1 (fragPtsToCore ea1 (.own 1) newBs1))
    (hSub_s1 : MachineRelPropOomCore V allowOom1 s1 fSub)
    (hInc_base : fSub ≼ fBig)
    (hOut_eq : fOut = clearDataMemFrag (fun a => (a - ea1).toNat < len1) fBig)
    (hValid_s2 : MachineRelPropOomCore V allowOom2 s2 ((fOut • fragPtsToCore ea1 (.own 1) newBs1) • fXf)) :
    MachineRelPropOomCore V allowOom2 s2 (fSub • fXf) := by
  let f1 : MachineFragCore Regs LinuxUR := fragPtsToCore ea1 (.own 1) newBs1
  have hIncNonData :
      (fSub • fXf).regs ≼ ((fOut • f1) • fXf).regs ∧
      (fSub • fXf).tpidr ≼ ((fOut • f1) • fXf).tpidr ∧
      (fSub • fXf).codeMem ≼ ((fOut • f1) • fXf).codeMem ∧
      (fSub • fXf).exclBound ≼ ((fOut • f1) • fXf).exclBound ∧
      (fSub • fXf).os ≼ ((fOut • f1) • fXf).os := by
    rcases hInc_base with ⟨fR, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨fR.regs, ?_⟩
      change Iris.ORA.op (Iris.ORA.op fOut.regs none) fXf.regs = Iris.ORA.op (Iris.ORA.op fSub.regs fXf.regs) fR.regs
      rw [hOut_eq]
      change Iris.ORA.op (Iris.ORA.op (Iris.ORA.op fSub.regs fR.regs) none) fXf.regs = _
      have hnone : Iris.ORA.op (Iris.ORA.op fSub.regs fR.regs) none = Iris.ORA.op fSub.regs fR.regs := by
        cases Iris.ORA.op fSub.regs fR.regs <;> rfl
      rw [hnone]; ac_rfl
    · refine ⟨fR.tpidr, ?_⟩
      change Iris.ORA.op (Iris.ORA.op fOut.tpidr none) fXf.tpidr = Iris.ORA.op (Iris.ORA.op fSub.tpidr fXf.tpidr) fR.tpidr
      rw [hOut_eq]
      change Iris.ORA.op (Iris.ORA.op (Iris.ORA.op fSub.tpidr fR.tpidr) none) fXf.tpidr = _
      have hnone : Iris.ORA.op (Iris.ORA.op fSub.tpidr fR.tpidr) none = Iris.ORA.op fSub.tpidr fR.tpidr := by
        cases Iris.ORA.op fSub.tpidr fR.tpidr <;> rfl
      rw [hnone]; ac_rfl
    · refine ⟨fR.codeMem, ?_⟩
      change Iris.ORA.op (Iris.ORA.op fOut.codeMem (fun _ => none)) fXf.codeMem = Iris.ORA.op (Iris.ORA.op fSub.codeMem fXf.codeMem) fR.codeMem
      rw [hOut_eq]
      funext a
      change Iris.ORA.op (Iris.ORA.op (Iris.ORA.op (fSub.codeMem a) (fR.codeMem a)) none) (fXf.codeMem a) =
        Iris.ORA.op (Iris.ORA.op (fSub.codeMem a) (fXf.codeMem a)) (fR.codeMem a)
      have hnone : Iris.ORA.op (Iris.ORA.op (fSub.codeMem a) (fR.codeMem a)) none = Iris.ORA.op (fSub.codeMem a) (fR.codeMem a) := by
        cases Iris.ORA.op (fSub.codeMem a) (fR.codeMem a) <;> rfl
      rw [hnone]; ac_rfl
    · refine ⟨fR.exclBound, ?_⟩
      change Iris.ORA.op (Iris.ORA.op fOut.exclBound Iris.UORA.unit) fXf.exclBound = Iris.ORA.op (Iris.ORA.op fSub.exclBound fXf.exclBound) fR.exclBound
      rw [hOut_eq]
      change Iris.ORA.op (Iris.ORA.op (Iris.ORA.op fSub.exclBound fR.exclBound) Iris.UORA.unit) fXf.exclBound = _
      rw [Iris.ORA.comm (x := Iris.ORA.op fSub.exclBound fR.exclBound), Iris.UORA.unit_left_id]; ac_rfl
    · refine ⟨fR.os, ?_⟩
      change Iris.ORA.op (Iris.ORA.op fOut.os Iris.UORA.unit) fXf.os = Iris.ORA.op (Iris.ORA.op fSub.os fXf.os) fR.os
      rw [hOut_eq]
      change Iris.ORA.op (Iris.ORA.op (Iris.ORA.op fSub.os fR.os) Iris.UORA.unit) fXf.os = _
      rw [Iris.ORA.comm (x := Iris.ORA.op fSub.os fR.os), Iris.UORA.unit_left_id]; ac_rfl
  -- Split `fSub • fXf` into a non-`dataMem` piece (included in `(fOut • f1) • fXf`) plus `dataMem`
  have hNonData : MachineRelPropOomCore V allowOom2 s2 (clearDataMemFrag (fun _ => True) (fSub • fXf)) := by
    obtain ⟨⟨r1, hr1⟩, ⟨r2, hr2⟩, ⟨r3, hr3⟩, ⟨r4, hr4⟩, ⟨r5, hr5⟩⟩ := hIncNonData
    refine machineRelPropOomCore_mono V hValid_s2
      ⟨{ regs := r1, tpidr := r2, dataMem := ((fOut • f1) • fXf).dataMem,
         codeMem := r3, exclBound := r4, os := r5 }, ?_⟩
    apply MachineFragCore.ext
    · exact hr1
    · exact hr2
    · funext a; change ((fOut • f1) • fXf).dataMem a = Iris.ORA.op none (((fOut • f1) • fXf).dataMem a); rfl
    · exact hr3
    · exact hr4
    · exact hr5
  rcases hNonData with ⟨h1, h2, _, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩
  refine ⟨h1, h2, ?_, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩
  intro a c hc
  by_cases hIn : (a - ea1).toNat < len1
  · have hlt : (a - ea1).toNat < newBs1.length := hlen1.symm ▸ hIn
    have hle : newBs1.length ≤ 2 ^ 64 := hlen1.symm ▸ hlen1_le
    let b := newBs1[(a - ea1).toNat]'hlt
    have hf1a : f1.dataMem a = some (.inr (.own 1, Iris.toAgree ⟨b⟩)) := by
      dsimp only [f1, fragPtsToCore]; simp only [hle, hlt, ↓reduceIte, ↓reduceDIte, b]
    have hOutNone : fOut.dataMem a = none := by
      rw [hOut_eq]; dsimp only [clearDataMemFrag]; simp only [hIn, ↓reduceIte]
    have hXfNone : fXf.dataMem a = none := by
      apply dataCellRel_excl_or_own_one_frame_none (m := V.stateMem s2) (a := a)
        (f1a := f1.dataMem a) (Or.inr ⟨b, hf1a⟩)
      intro c0 hc0
      apply hValid_s2.2.2.1 a c0
      change Iris.ORA.op (Iris.ORA.op (fOut.dataMem a) (f1.dataMem a)) (fXf.dataMem a) = some c0
      rw [hOutNone]
      exact hc0
    have hSubC : fSub.dataMem a = some c := by
      change Iris.ORA.op (fSub.dataMem a) (fXf.dataMem a) = some c at hc
      rw [hXfNone] at hc
      cases hf : fSub.dataMem a with
      | none => rw [hf] at hc; cases hc
      | some c' => rw [hf] at hc; exact hc
    have hc_s1 : DataCellRel (V.stateMem s1) a c := hSub_s1.2.2.1 a c hSubC
    have hm1_raw : DataCellRel (V.stateMem s1) a (.inr (.own 1, Iris.toAgree ⟨b⟩)) :=
      hS1_s1.2.2.1 a _ hf1a
    have hm2_raw : DataCellRel (V.stateMem s2) a (.inr (.own 1, Iris.toAgree ⟨b⟩)) := by
      apply hValid_s2.2.2.1 a _
      change Iris.ORA.op (Iris.ORA.op (fOut.dataMem a) (f1.dataMem a)) (fXf.dataMem a) = _
      rw [hOutNone, hf1a, hXfNone]; rfl
    rcases hm1_raw with ⟨_, b1, hag1, hnlf1, hr81, hperm1⟩
    rcases hm2_raw with ⟨_, b2, hag2, hnlf2, hr82, hperm2⟩
    have hb1 : b1 = b := by
      have := Iris.Agree.toAgree_inj (Iris.OFE.Discrete.discrete_0 (Iris.OFE.Dist.of_eq hag1))
      exact (congrArg DiscreteVal.val this).symm
    have hb2 : b2 = b := by
      have := Iris.Agree.toAgree_inj (Iris.OFE.Discrete.discrete_0 (Iris.OFE.Dist.of_eq hag2))
      exact (congrArg DiscreteVal.val this).symm
    exact dataCellRel_of_mem_eq_full hc_s1
      ⟨hperm1, hnlf1, hr81.trans hb1⟩ ⟨hperm2, hnlf2, hr82.trans hb2⟩
  · rcases hInc_base with ⟨fR, rfl⟩
    have hOutA : fOut.dataMem a = Iris.ORA.op (fSub.dataMem a) (fR.dataMem a) := by
      rw [hOut_eq]; dsimp only [clearDataMemFrag]; simp only [hIn, ↓reduceIte]; rfl
    have hf1None : f1.dataMem a = none := by
      dsimp only [f1, fragPtsToCore]
      have hle : newBs1.length ≤ 2 ^ 64 := hlen1.symm ▸ hlen1_le
      have hlt : ¬ (a - ea1).toNat < newBs1.length := by rw [hlen1]; exact hIn
      simp only [hle, hlt, ↓reduceIte, ↓reduceDIte]
    have hBigRel : ∀ c0, Iris.ORA.op (Iris.ORA.op (fSub.dataMem a) (fXf.dataMem a)) (fR.dataMem a) = some c0 →
        DataCellRel (V.stateMem s2) a c0 := by
      intro c0 hc0
      apply hValid_s2.2.2.1 a c0
      change Iris.ORA.op (Iris.ORA.op (fOut.dataMem a) (f1.dataMem a)) (fXf.dataMem a) = some c0
      rw [hOutA, hf1None]
      have hnone : Iris.ORA.op (Iris.ORA.op (fSub.dataMem a) (fR.dataMem a)) none = Iris.ORA.op (fSub.dataMem a) (fR.dataMem a) := by
        cases Iris.ORA.op (fSub.dataMem a) (fR.dataMem a) <;> rfl
      rw [hnone]
      have hcomm : Iris.ORA.op (Iris.ORA.op (fSub.dataMem a) (fR.dataMem a)) (fXf.dataMem a) =
          Iris.ORA.op (Iris.ORA.op (fSub.dataMem a) (fXf.dataMem a)) (fR.dataMem a) := by ac_rfl
      rw [hcomm]; exact hc0
    change Iris.ORA.op (fSub.dataMem a) (fXf.dataMem a) = some c at hc
    cases hr : fR.dataMem a with
    | none =>
        apply hBigRel c
        rw [hc, hr]; rfl
    | some cr =>
        have hRelOp : DataCellRel (V.stateMem s2) a (c • cr) := hBigRel (c • cr) (by rw [hc, hr]; rfl)
        exact dataCellRel_mono_left hRelOp

private theorem execAtEff_ptsToWritable_disjoint_wand_extract_bupd_outer_core
    {A : LinuxEffArch State Regs DivW}
    {ea1 ea2 : BitVec 64} {len1 len2 : Nat} {newBs1 : List (BitVec 8)}
    {R2 Q : SepPropCore A.view DivW} {fEff : EffFragCore DivW}
    (hfEff : R2.toU = ownEffFragCore A.view DivW fEff)
    (hlen1 : newBs1.length = len1) (hlen1_le : len1 ≤ 2 ^ 64) (hlen2_le : len2 ≤ 2 ^ 64)
    (hdisj : ∀ a : BitVec 64, (a - ea1).toNat < len1 → ¬ (a - ea2).toNat < len2)
    (hUpdState : ∀ (allowOom : Bool) (s0 : State) (f : MachineFragCore Regs LinuxUR),
      UserVaMappedCore A.view.vaCfg.vaLimit (A.view.stateMem s0) →
      SigStateInvCore (A.view.stateOs s0) →
      (MachineRelPropOomCore A.view allowOom s0 (fragPtsToUninitCore ea1 len1 • f) ∨
       ∃ bsOld, bsOld.length = len1 ∧
         MachineRelPropOomCore A.view allowOom s0 (fragPtsToCore ea1 (.own 1) bsOld • f)) →
      ∃ s1 : State,
        UserVaMappedCore A.view.vaCfg.vaLimit (A.view.stateMem s1) ∧
        SigStateInvCore (A.view.stateOs s1) ∧
        MachineRelPropOomCore A.view allowOom s1 (fragPtsToCore ea1 (.own 1) newBs1 • f) ∧
        (∀ f1_old fOut,
          (f1_old = fragPtsToUninitCore ea1 len1 ∨
           ∃ bsOld, bsOld.length = len1 ∧ f1_old = fragPtsToCore ea1 (.own 1) bsOld) →
          (∀ a, (a - ea1).toNat < len1 → fOut.dataMem a = none) →
          MachineRelPropOomCore A.view allowOom s0 f1_old →
          MachineRelPropOomCore A.view allowOom s1 fOut →
          MachineRelPropOomCore A.view allowOom s0 (f1_old • fOut)))
    {allowOom : Bool} {s : State} {n : Nat} {x1 xw xk x_m x_st zm : WorldURCore A.view DivW}
    (hxm_eq : x_m = machineAuthWorldOomCore A.view DivW allowOom s • zm)
    (hv_x : ✓{n} ((x1 • (xw • xk)) • (x_m • x_st)))
    (hx1 : (ptsToWritable ea1 len1).toU n
      ⟨x1, Iris.ORA.validN_op_left (Iris.ORA.validN_op_left hv_x)⟩)
    (hxw : iprop((ptsTo ea1 .full newBs1).toU -∗ (|==> (R2.toU ∗ (ptsToWritable ea2 len2).toU ∗ Q.toU))) n
      ⟨xw, Iris.ORA.validN_op_left (Iris.ORA.validN_op_left
        (Iris.ORA.validN_ne (Iris.OFE.Dist.of_eq Iris.ORA.comm) (Iris.ORA.validN_op_left hv_x)))⟩) :
    ∃ (xPre : WorldURCore A.view DivW) (hv_final : ✓{n} ((xk • xPre) • (x_m • x_st))),
      (iprop((ptsToWritable ea1 len1).toU ∗ R2.toU ∗ (ptsToWritable ea2 len2).toU ∗
        ((ptsTo ea1 .full newBs1).toU -∗ |==> Q.toU))) n
      ⟨xPre, Iris.ORA.validN_op_left (Iris.ORA.validN_ne (Iris.OFE.Dist.of_eq Iris.ORA.comm)
        (Iris.ORA.validN_op_left hv_final))⟩ := by
  let xVal : WorldURCore A.view DivW := (x1 • (xw • xk)) • (x_m • x_st)
  have hAuthNone : ∀ u : WorldURCore A.view DivW,
      machineAuthWorldOomCore A.view DivW allowOom s • u ≼ xVal → u.1.auth = none := by
    intro u hsub
    cases ha : u.1.auth with
    | none => rfl
    | some pa =>
        rcases pa with ⟨dq, _⟩
        have hv0 := (validN_of_inc_core hsub (Iris.ORA.validN_of_le (Nat.zero_le n) hv_x)).1
        dsimp only [Iris.ORA.ValidN, Iris.View.ValidN, Iris.ORA.op, Iris.View.Op,
          machineAuthWorldOomCore, authStateOomCore, Iris.optionOp] at hv0
        rw [ha] at hv0
        exact False.elim (dfrac_not_validN_own_one_op dq hv0.1)
  have hx1_split : ∃ (f1_old : MachineFragCore Regs LinuxUR) (z1' : WorldURCore A.view DivW),
      x1 = machineFragWorldCore A.view DivW f1_old • z1' ∧
      (f1_old = fragPtsToUninitCore ea1 len1 ∨
       ∃ bsOld, bsOld.length = len1 ∧ f1_old = fragPtsToCore ea1 (.own 1) bsOld) ∧
      (∀ (w : WorldURCore A.view DivW) (hw : ✓{n} w), machineFragWorldCore A.view DivW f1_old = w →
        (ptsToWritable ea1 len1).toU n ⟨w, hw⟩) := by
    rcases hx1 with hx1_u | ⟨_, ⟨bsOld, rfl⟩, hx1_p⟩
    · obtain ⟨z1, hx1_eq⟩ := ownM_exact_split hx1_u
      refine ⟨fragPtsToUninitCore ea1 len1, z1,
        hx1_eq, Or.inl rfl,
        fun w hw heq => by
          subst heq
          exact Or.inl (Iris.ORA.ordN_refl _)⟩
    · obtain ⟨xLen, xP, hdp_eq, hlenOld, hxP⟩ := sep_exact_split hx1_p
      obtain ⟨z1, hz1_eq⟩ := ownM_exact_split hxP
      refine ⟨fragPtsToCore ea1 (.own 1) bsOld, xLen • z1,
        by rw [hdp_eq, hz1_eq]; ac_rfl, Or.inr ⟨bsOld, hlenOld, rfl⟩,
        fun w hw heq => by
          subst heq
          exact Or.inr ⟨_, ⟨bsOld, rfl⟩, Iris.UORA.unit,
            machineFragWorldCore A.view DivW (fragPtsToCore ea1 (.own 1) bsOld),
            Iris.ORA.ordN_of_dist (Iris.OFE.Dist.of_eq Iris.UORA.unit_left_id), hlenOld,
            Iris.ORA.ordN_refl _⟩⟩
  rcases hx1_split with ⟨f1_old, z1', hx1_eq, hf1_old_cases, hf1_old_holds⟩
  let uRest : WorldURCore A.view DivW := (z1' • (xw • xk)) • (zm • x_st)
  have hx_auth_split : xVal = machineAuthWorldOomCore A.view DivW allowOom s • (machineFragWorldCore A.view DivW f1_old • uRest) := by
    dsimp only [xVal, uRest]; rw [hx1_eq, hxm_eq]; ac_rfl
  have huRest_auth : uRest.1.auth = none :=
    hAuthNone uRest ⟨machineFragWorldCore A.view DivW f1_old, by rw [hx_auth_split]; ac_rfl⟩
  have hv_x1_s : ✓{n} xVal.1 := hv_x.1
  have hAuthS_rel : UserVaMappedCore A.view.vaCfg.vaLimit (A.view.stateMem s) ∧
      SigStateInvCore (A.view.stateOs s) ∧
      MachineRelPropOomCore A.view allowOom s (f1_old • uRest.1.frag) := by
    have hAuthEq : xVal.1.auth = some (.own 1, Iris.toAgree (DiscreteVal.mk (s, allowOom))) := by
      rw [hx_auth_split]
      change Iris.ORA.op (some (.own 1, Iris.toAgree (DiscreteVal.mk (s, allowOom)))) (Iris.ORA.op none uRest.1.auth) = _
      rw [huRest_auth]; rfl
    have hFragEq : xVal.1.frag = f1_old • uRest.1.frag := by
      rw [hx_auth_split]
      change Iris.ORA.op Iris.UORA.unit (f1_old • uRest.1.frag) = f1_old • uRest.1.frag
      exact Iris.UORA.unit_left_id
    rcases hv_x' : xVal.1 with ⟨xa, xf⟩
    have hxa : xa = some (.own 1, Iris.toAgree (DiscreteVal.mk (s, allowOom))) := by rw [← hAuthEq, hv_x']
    have hxf : xf = f1_old • uRest.1.frag := by rw [← hFragEq, hv_x']
    subst hxa; subst hxf; rw [hv_x'] at hv_x1_s
    rcases hv_x1_s with ⟨_, s', hag, hva, hsig, hrel⟩
    have hsEq : s' = DiscreteVal.mk (s, allowOom) := by
      have := Iris.Agree.toAgree_inj (Iris.OFE.Discrete.discrete_0 (hag.le (Nat.zero_le n)))
      exact this.symm
    subst hsEq; exact ⟨hva, hsig, hrel⟩
  rcases hAuthS_rel with ⟨hva_s, hsig_s, hrel_s⟩
  have hrel_s_cases :
      MachineRelPropOomCore A.view allowOom s (Iris.ORA.op (fragPtsToUninitCore ea1 len1) uRest.1.frag) ∨
      ∃ bsOld, bsOld.length = len1 ∧
        MachineRelPropOomCore A.view allowOom s (Iris.ORA.op (fragPtsToCore ea1 (.own 1) bsOld) uRest.1.frag) := by
    rcases hf1_old_cases with rfl | ⟨bsOld, hlenOld, rfl⟩
    · exact Or.inl hrel_s
    · exact Or.inr ⟨bsOld, hlenOld, hrel_s⟩
  obtain ⟨s1, hva1, hsig1, hrel1, hRestore⟩ := hUpdState allowOom s uRest.1.frag hva_s hsig_s hrel_s_cases
  let f1 : MachineFragCore Regs LinuxUR := fragPtsToCore ea1 (.own 1) newBs1
  let w1 : WorldURCore A.view DivW := machineFragWorldCore A.view DivW f1
  let x_m' : WorldURCore A.view DivW := machineAuthWorldOomCore A.view DivW allowOom s1 • zm
  let uFrame : WorldURCore A.view DivW := (xw • xk) • (zm • x_st)
  have hsub_frame : uFrame.1.frag ≼ uRest.1.frag :=
    ⟨z1'.1.frag, congrArg (fun u : WorldURCore A.view DivW => u.1.frag) (by dsimp only [uRest, uFrame]; ac_rfl : uRest = uFrame • z1')⟩
  have hsub_auth_none : uFrame.1.auth = none :=
    hAuthNone uFrame ⟨x1, by dsimp only [xVal, uFrame]; rw [hxm_eq]; ac_rfl⟩
  have hv_all_s1 : ✓{n} ((xw • w1) • (xk • (x_m' • x_st))) := by
    refine ⟨?_, ?_⟩
    · have hAuthEq : ((xw • w1) • (xk • (x_m' • x_st))).1.auth =
          some (.own 1, Iris.toAgree (DiscreteVal.mk (s1, allowOom))) := by
        have hperm : ((xw • w1) • (xk • (x_m' • x_st))) =
            machineAuthWorldOomCore A.view DivW allowOom s1 • (w1 • uFrame) := by
          dsimp only [x_m', uFrame]; ac_rfl
        rw [hperm]
        change Iris.ORA.op (some (.own 1, Iris.toAgree (DiscreteVal.mk (s1, allowOom))))
          (Iris.ORA.op none uFrame.1.auth) = _
        rw [hsub_auth_none]; rfl
      have hFragInc : ((xw • w1) • (xk • (x_m' • x_st))).1.frag ≼ f1 • uRest.1.frag := by
        rcases hsub_frame with ⟨fr, hfr⟩
        refine ⟨fr, ?_⟩
        have hperm : ((xw • w1) • (xk • (x_m' • x_st))) =
            machineAuthWorldOomCore A.view DivW allowOom s1 • (w1 • uFrame) := by
          dsimp only [x_m', uFrame]; ac_rfl
        rw [hperm]
        change f1 • uRest.1.frag = Iris.ORA.op (Iris.ORA.op Iris.UORA.unit (f1 • uFrame.1.frag)) fr
        rw [Iris.UORA.unit_left_id, hfr]; ac_rfl
      rcases hv_n : ((xw • w1) • (xk • (x_m' • x_st))).1 with ⟨na, nf⟩
      have hna : na = some (.own 1, Iris.toAgree (DiscreteVal.mk (s1, allowOom))) := by rw [← hAuthEq, hv_n]
      have hnf : nf ≼ f1 • uRest.1.frag := by
        have hfeq : nf = ((xw • w1) • (xk • (x_m' • x_st))).1.frag := (congrArg Iris.View.frag hv_n).symm
        rw [hfeq]; exact hFragInc
      subst hna
      refine ⟨Iris.DFrac.valid_own_one.validN, DiscreteVal.mk (s1, allowOom), .rfl, hva1, hsig1,
        machineRelPropOomCore_mono A.view hrel1 hnf⟩
    · have h2_inc : ((xw • w1) • (xk • (x_m' • x_st))).2 ≼ xVal.2 := by
        refine ⟨x1.2, ?_⟩
        have hperm : xVal = machineAuthWorldOomCore A.view DivW allowOom s • (x1 • uFrame) := by
          dsimp only [xVal, uFrame]; rw [hxm_eq]; ac_rfl
        have hperm' : (xw • w1) • (xk • (x_m' • x_st)) =
            machineAuthWorldOomCore A.view DivW allowOom s1 • (w1 • uFrame) := by
          dsimp only [x_m', uFrame]; ac_rfl
        rw [hperm, hperm']
        change Iris.ORA.op Iris.UORA.unit (x1.2 • uFrame.2) =
          Iris.ORA.op (Iris.ORA.op Iris.UORA.unit (Iris.ORA.op Iris.UORA.unit uFrame.2)) x1.2
        rw [Iris.UORA.unit_left_id, Iris.UORA.unit_left_id, Iris.UORA.unit_left_id, Iris.ORA.comm]
      exact validN_of_inc_core h2_inc hv_x.2
  have hv_xw_w1 : ✓{n} (xw • w1) := Iris.ORA.validN_op_left hv_all_s1
  have hw1_holds : (ptsTo ea1 .full newBs1).toU n
      ⟨w1, Iris.ORA.validN_op_left (Iris.ORA.validN_ne (Iris.OFE.Dist.of_eq Iris.ORA.comm) hv_xw_w1)⟩ :=
    Iris.ORA.ordN_refl _
  have hbody := hxw n w1 (Nat.le_refl n) hv_xw_w1 hw1_holds
  rcases hbody n (xk • (x_m' • x_st)) (Nat.le_refl n) hv_all_s1 with ⟨y_rest, hv_y_rest, hy_rest⟩
  obtain ⟨xR2, y2, h1_y, hxR2, hy2⟩ := sep_exact_split hy_rest
  obtain ⟨x2, xq, h2_y, hx2, hxq⟩ := sep_exact_split hy2
  rw [hfEff] at hxR2
  obtain ⟨zR2, hzr_eq⟩ := ownM_exact_split hxR2
  have hNew2Ex : ∃ (f2 : MachineFragCore Regs LinuxUR) (z2 : WorldURCore A.view DivW),
      x2 = machineFragWorldCore A.view DivW f2 • z2 ∧
      (∀ a, ¬ (a - ea2).toNat < len2 → f2.dataMem a = none) ∧
      (∀ (w : WorldURCore A.view DivW) (hw : ✓{n} w), machineFragWorldCore A.view DivW f2 = w →
        (ptsToWritable ea2 len2).toU n ⟨w, hw⟩) := by
    rcases hx2 with hx2_u | ⟨_, ⟨bs2, rfl⟩, hx2_p⟩
    · obtain ⟨z2, hz2_eq⟩ := ownM_exact_split hx2_u
      refine ⟨fragPtsToUninitCore ea2 len2, z2,
        hz2_eq,
        fun a ha => by dsimp only [fragPtsToUninitCore]; simp only [hlen2_le, ↓reduceIte, ha],
        fun w hw heq => by
          subst heq
          exact Or.inl (Iris.ORA.ordN_refl _)⟩
    · obtain ⟨xL2, xP2, hdp2_eq, hlen2, hxP2⟩ := sep_exact_split hx2_p
      obtain ⟨z2, hz2_eq⟩ := ownM_exact_split hxP2
      refine ⟨fragPtsToCore ea2 (.own 1) bs2, xL2 • z2,
        by rw [hdp2_eq, hz2_eq]; ac_rfl,
        fun a ha => by
          dsimp only [fragPtsToCore]
          have hle : bs2.length ≤ 2 ^ 64 := hlen2 ▸ hlen2_le
          have hlt : ¬ (a - ea2).toNat < bs2.length := by rw [hlen2]; exact ha
          simp only [hle, hlt, ↓reduceIte, ↓reduceDIte],
        fun w hw heq => by
          subst heq
          exact Or.inr ⟨_, ⟨bs2, rfl⟩, Iris.UORA.unit,
            machineFragWorldCore A.view DivW (fragPtsToCore ea2 (.own 1) bs2),
            Iris.ORA.ordN_of_dist (Iris.OFE.Dist.of_eq Iris.UORA.unit_left_id), hlen2,
            Iris.ORA.ordN_refl _⟩⟩
  rcases hNew2Ex with ⟨f2, z2, hx2_eq, hf2_out, hf2_holds⟩
  have hy_rest_eq : y_rest = xR2 • (x2 • xq) := by rw [h1_y, h2_y]
  let S1 : BitVec 64 → Prop := fun a => (a - ea1).toNat < len1
  let zAll : WorldURCore A.view DivW := (zR2 • z2) • xq
  let rw_ : WorldURCore A.view DivW := clearDataMemWorld S1 zAll
  let w2 : WorldURCore A.view DivW :=
    stopTraceWorldCore A.view DivW (fragEffCore fEff) • machineFragWorldCore A.view DivW f2
  let xPre : WorldURCore A.view DivW := machineFragWorldCore A.view DivW f1_old • (w2 • rw_)
  let uTail : WorldURCore A.view DivW := xk • (zm • x_st)
  have hY_tot_eq : y_rest • (xk • (x_m' • x_st)) =
      machineAuthWorldOomCore A.view DivW allowOom s1 • ((w2 • zAll) • uTail) := by
    rw [hy_rest_eq, hx2_eq, hzr_eq]; dsimp only [x_m', w2, zAll, uTail]; ac_rfl
  have hAuthNone_s1 : ∀ u : WorldURCore A.view DivW,
      machineAuthWorldOomCore A.view DivW allowOom s1 • u ≼ y_rest • (xk • (x_m' • x_st)) →
      u.1.auth = none := by
    intro u hsub
    cases ha : u.1.auth with
    | none => rfl
    | some pa =>
        rcases pa with ⟨dq, _⟩
        have hv0 := (validN_of_inc_core hsub (Iris.ORA.validN_of_le (Nat.zero_le n) hv_y_rest)).1
        dsimp only [Iris.ORA.ValidN, Iris.View.ValidN, Iris.ORA.op, Iris.View.Op,
          machineAuthWorldOomCore, authStateOomCore, Iris.optionOp] at hv0
        rw [ha] at hv0
        exact False.elim (dfrac_not_validN_own_one_op dq hv0.1)
  have hY_auth_none : ((w2 • zAll) • uTail).1.auth = none :=
    hAuthNone_s1 _ ⟨Iris.UORA.unit, by rw [hY_tot_eq, unit_right_id_core]⟩
  have hZAll_auth_none : zAll.1.auth = none :=
    hAuthNone_s1 zAll ⟨w2 • uTail, by rw [hY_tot_eq]; ac_rfl⟩
  have hXq_auth_none : xq.1.auth = none :=
    hAuthNone_s1 xq ⟨(w2 • (zR2 • z2)) • uTail, by rw [hY_tot_eq]; dsimp only [zAll]; ac_rfl⟩
  have hRel_y_s1 : MachineRelPropOomCore A.view allowOom s1 ((w2 • zAll) • uTail).1.frag := by
    have hv1 := hv_y_rest.1
    rw [hY_tot_eq] at hv1
    have hA : (machineAuthWorldOomCore A.view DivW allowOom s1 • ((w2 • zAll) • uTail)).1.auth =
        some (.own 1, Iris.toAgree (DiscreteVal.mk (s1, allowOom))) := by
      change Iris.ORA.op (some (.own 1, Iris.toAgree (DiscreteVal.mk (s1, allowOom)))) ((w2 • zAll) • uTail).1.auth = _
      rw [hY_auth_none]; rfl
    have hF : (machineAuthWorldOomCore A.view DivW allowOom s1 • ((w2 • zAll) • uTail)).1.frag =
        ((w2 • zAll) • uTail).1.frag := Iris.UORA.unit_left_id
    rcases hv_eq : (machineAuthWorldOomCore A.view DivW allowOom s1 • ((w2 • zAll) • uTail)).1 with ⟨ya, yf⟩
    have hya : ya = some (.own 1, Iris.toAgree (DiscreteVal.mk (s1, allowOom))) := by rw [← hA, hv_eq]
    have hyf : yf = ((w2 • zAll) • uTail).1.frag := by rw [← hF, hv_eq]
    subst hya; subst hyf; rw [hv_eq] at hv1
    rcases hv1 with ⟨_, s1', hag, _, _, hrel⟩
    have hs1Eq : s1' = DiscreteVal.mk (s1, allowOom) := by
      have := Iris.Agree.toAgree_inj (Iris.OFE.Discrete.discrete_0 (hag.le (Nat.zero_le n)))
      exact this.symm
    subst hs1Eq; exact hrel
  have hv_final : ✓{n} ((xk • xPre) • (x_m • x_st)) := by
    have hPerm : (xk • xPre) • (x_m • x_st) =
        machineAuthWorldOomCore A.view DivW allowOom s •
          (machineFragWorldCore A.view DivW f1_old • ((w2 • rw_) • uTail)) := by
      dsimp only [xPre, uTail]; rw [hxm_eq]; ac_rfl
    rw [hPerm]
    refine ⟨?_, ?_⟩
    · have hOut_auth_none : ((w2 • rw_) • uTail).1.auth = none := by
        have : ((w2 • rw_) • uTail).1.auth = ((w2 • zAll) • uTail).1.auth := rfl
        rw [this, hY_auth_none]
      have hA : (machineAuthWorldOomCore A.view DivW allowOom s •
          (machineFragWorldCore A.view DivW f1_old • ((w2 • rw_) • uTail))).1.auth =
          some (.own 1, Iris.toAgree (DiscreteVal.mk (s, allowOom))) := by
        change Iris.ORA.op (some (.own 1, Iris.toAgree (DiscreteVal.mk (s, allowOom))))
          (Iris.ORA.op none ((w2 • rw_) • uTail).1.auth) = _
        rw [hOut_auth_none]; rfl
      have hF : (machineAuthWorldOomCore A.view DivW allowOom s •
          (machineFragWorldCore A.view DivW f1_old • ((w2 • rw_) • uTail))).1.frag =
          f1_old • ((w2 • rw_) • uTail).1.frag := Iris.UORA.unit_left_id
      rcases hv_eq : (machineAuthWorldOomCore A.view DivW allowOom s •
          (machineFragWorldCore A.view DivW f1_old • ((w2 • rw_) • uTail))).1 with ⟨fa, ff⟩
      have hfa : fa = some (.own 1, Iris.toAgree (DiscreteVal.mk (s, allowOom))) := by rw [← hA, hv_eq]
      have hff : ff = f1_old • ((w2 • rw_) • uTail).1.frag := by rw [← hF, hv_eq]
      subst hfa; subst hff
      refine ⟨Iris.DFrac.valid_own_one.validN, DiscreteVal.mk (s, allowOom), .rfl, hva_s, hsig_s, ?_⟩
      apply hRestore f1_old ((w2 • rw_) • uTail).1.frag hf1_old_cases
      · intro a ha
        have hf2a : f2.dataMem a = none := hf2_out a (hdisj a ha)
        have hrwa : rw_.1.frag.dataMem a = none := by
          dsimp only [rw_, clearDataMemWorld, clearDataMemFrag, S1]; simp only [ha, ↓reduceIte]
        have hXkzma : uTail.1.frag.dataMem a = none := by
          have hf1a_cases : f1_old.dataMem a = some (.inl (.excl ⟨.uninit⟩)) ∨
              ∃ b : BitVec 8, f1_old.dataMem a = some (.inr (.own 1, Iris.toAgree ⟨b⟩)) := by
            rcases hf1_old_cases with rfl | ⟨bsOld, hlenOld, rfl⟩
            · left; dsimp only [fragPtsToUninitCore]; simp only [hlen1_le, ha, ↓reduceIte]
            · right
              have hlt : (a - ea1).toNat < bsOld.length := hlenOld.symm ▸ ha
              have hle : bsOld.length ≤ 2 ^ 64 := hlenOld.symm ▸ hlen1_le
              exact ⟨bsOld[(a - ea1).toNat]'hlt, by dsimp only [fragPtsToCore]; simp only [hle, hlt, ↓reduceIte, ↓reduceDIte]⟩
          apply dataCellRel_excl_or_own_one_frame_none (m := A.view.stateMem s) (a := a) hf1a_cases
          intro c0 hc0
          have hsub_u : f1_old • uTail.1.frag ≼ f1_old • uRest.1.frag :=
            ⟨(z1' • xw).1.frag, by
              have hu : uRest.1.frag = uTail.1.frag • (z1' • xw).1.frag :=
                congrArg (fun u : WorldURCore A.view DivW => u.1.frag)
                  (by dsimp only [uRest, uTail]; ac_rfl : uRest = uTail • (z1' • xw))
              rw [hu]; ac_rfl⟩
          exact (machineRelPropOomCore_mono A.view hrel_s hsub_u).2.2.1 a c0 hc0
        change Iris.ORA.op (Iris.ORA.op (Iris.ORA.op none (f2.dataMem a)) (rw_.1.frag.dataMem a))
            (uTail.1.frag.dataMem a) = none
        rw [hf2a, hrwa, hXkzma]; rfl
      · exact machineRelPropOomCore_mono A.view hrel_s ⟨uRest.1.frag, rfl⟩
      · have hInc : ((w2 • rw_) • uTail).1.frag ≼ ((w2 • zAll) • uTail).1.frag := by
          rcases clearDataMemFrag_inc S1 zAll.1.frag with ⟨fk, hfk⟩
          refine ⟨fk, ?_⟩
          change Iris.ORA.op (Iris.ORA.op w2.1.frag zAll.1.frag) uTail.1.frag =
            Iris.ORA.op (Iris.ORA.op (Iris.ORA.op w2.1.frag (clearDataMemFrag S1 zAll.1.frag)) uTail.1.frag) fk
          conv => lhs; rw [hfk]
          ac_rfl
        exact machineRelPropOomCore_mono A.view hRel_y_s1 hInc
    · have h2_eq : (machineAuthWorldOomCore A.view DivW allowOom s •
          (machineFragWorldCore A.view DivW f1_old • ((w2 • rw_) • uTail))).2 =
          (y_rest • (xk • (x_m' • x_st))).2 := by
        rw [hY_tot_eq]
        change Iris.ORA.op Iris.UORA.unit (Iris.ORA.op Iris.UORA.unit ((w2.2 • zAll.2) • uTail.2)) =
          Iris.ORA.op Iris.UORA.unit ((w2.2 • zAll.2) • uTail.2)
        rw [Iris.UORA.unit_left_id]
      rw [h2_eq]; exact hv_y_rest.2
  refine ⟨xPre, hv_final, ?_⟩
  refine ⟨machineFragWorldCore A.view DivW f1_old, w2 • rw_, Iris.ORA.ordN_refl _, hf1_old_holds _ _ rfl, ?_⟩
  refine ⟨stopTraceWorldCore A.view DivW (fragEffCore fEff),
    machineFragWorldCore A.view DivW f2 • rw_,
    Iris.ORA.ordN_of_dist (Iris.OFE.Dist.of_eq Iris.ORA.assoc), ?_, ?_⟩
  · rw [hfEff]
    exact Iris.ORA.ordN_refl _
  · refine ⟨machineFragWorldCore A.view DivW f2, rw_, Iris.ORA.ordN_refl _, hf2_holds _ _ rfl, ?_⟩
    intro k u hk hvu hu
    obtain ⟨zu, hu_eq⟩ := ownM_exact_split hu
    have hu_eq : u = w1 • zu := hu_eq
    intro j yf hj hvy
    have hv_rw_w1_yf : ✓{j} ((rw_ • w1) • yf) :=
      validN_of_inc_core ⟨zu, by change (rw_ • u) • yf = ((rw_ • w1) • yf) • zu; rw [hu_eq]; ac_rfl⟩ hvy
    have hv_xq_yf : ✓{j} (xq • yf) := by
      refine ⟨?_, ?_⟩
      · have hS1_s1 : MachineRelPropOomCore A.view allowOom s1 f1 :=
          machineRelPropOomCore_mono A.view hrel1 ⟨uRest.1.frag, rfl⟩
        have hXq_s1 : MachineRelPropOomCore A.view allowOom s1 xq.1.frag :=
          machineRelPropOomCore_mono A.view hRel_y_s1
            ⟨((w2 • (zR2 • z2)) • uTail).1.frag,
              congrArg (fun u : WorldURCore A.view DivW => u.1.frag)
                (by dsimp only [zAll]; ac_rfl : (w2 • zAll) • uTail = xq • ((w2 • (zR2 • z2)) • uTail))⟩
        have hXq_inc_zAll : xq.1.frag ≼ zAll.1.frag :=
          ⟨(zR2 • z2).1.frag,
            congrArg (fun u : WorldURCore A.view DivW => u.1.frag)
              (by dsimp only [zAll]; ac_rfl : zAll = xq • (zR2 • z2))⟩
        have hAuthEq : (xq • yf).1.auth = ((rw_ • w1) • yf).1.auth := by
          change Iris.ORA.op xq.1.auth yf.1.auth = Iris.ORA.op (Iris.ORA.op zAll.1.auth none) yf.1.auth
          rw [hXq_auth_none, hZAll_auth_none]; rfl
        have hv1 := hv_rw_w1_yf.1
        rcases hfa : ((rw_ • w1) • yf).1.auth with _ | ⟨dq, ag⟩
        · have hfa' : (xq • yf).1.auth = none := hAuthEq.trans hfa
          rcases h_rw : ((rw_ • w1) • yf).1 with ⟨ra, rf⟩
          have hra : ra = none := by rw [← hfa, h_rw]
          have hrf : rf = (rw_.1.frag • f1) • yf.1.frag := (congrArg Iris.View.frag h_rw).symm
          subst hra; subst hrf; rw [h_rw] at hv1
          rcases hv1 with ⟨s2, hva2, hsig2, hrel2⟩
          rcases h_xq : (xq • yf).1 with ⟨xa, xf⟩
          have hxa : xa = none := by rw [← hfa', h_xq]
          have hxf : xf = xq.1.frag • yf.1.frag := (congrArg Iris.View.frag h_xq).symm
          subst hxa; subst hxf
          exact ⟨s2, hva2, hsig2,
            machineRelPropCore_transfer_range A.view hlen1 hlen1_le hS1_s1 hXq_s1 hXq_inc_zAll rfl hrel2⟩
        · have hfa' : (xq • yf).1.auth = some (dq, ag) := hAuthEq.trans hfa
          rcases h_rw : ((rw_ • w1) • yf).1 with ⟨ra, rf⟩
          have hra : ra = some (dq, ag) := by rw [← hfa, h_rw]
          have hrf : rf = (rw_.1.frag • f1) • yf.1.frag := (congrArg Iris.View.frag h_rw).symm
          subst hra; subst hrf; rw [h_rw] at hv1
          rcases hv1 with ⟨hdq, s2, hag, hva2, hsig2, hrel2⟩
          rcases h_xq : (xq • yf).1 with ⟨xa, xf⟩
          have hxa : xa = some (dq, ag) := by rw [← hfa', h_xq]
          have hxf : xf = xq.1.frag • yf.1.frag := (congrArg Iris.View.frag h_xq).symm
          subst hxa; subst hxf
          exact ⟨hdq, s2, hag, hva2, hsig2,
            machineRelPropCore_transfer_range A.view hlen1 hlen1_le hS1_s1 hXq_s1 hXq_inc_zAll rfl hrel2⟩
      · have h2_inc : (xq • yf).2 ≼ ((rw_ • w1) • yf).2 := by
          refine ⟨(zR2 • z2).2, ?_⟩
          change Iris.ORA.op (Iris.ORA.op zAll.2 Iris.UORA.unit) yf.2 =
            Iris.ORA.op (Iris.ORA.op xq.2 yf.2) (zR2 • z2).2
          rw [Iris.ORA.comm (x := zAll.2), Iris.UORA.unit_left_id]
          change Iris.ORA.op (Iris.ORA.op (zR2 • z2).2 xq.2) yf.2 = _
          ac_rfl
        exact validN_of_inc_core h2_inc hv_rw_w1_yf.2
    exact ⟨xq, hv_xq_yf, Iris.UPred.mono Q.toU hxq (Iris.ORA.ordN_refl xq) (Nat.le_trans hj hk)⟩

/-- Outer-`bupd` variant of `execAtEff_ptsToWritable_disjoint_wand_extract`: extracts a disjoint
    byte-range `ptsToWritable ea2 len2` (plus effect bundle `R2`) across an outer `|==>` update
    inside a store-continuation wand `ptsTo ea1 .full newBs1 -∗ |==> (R2 ∗ ptsToWritable ea2 len2 ∗ Q)`,
    leaving a view-shifted continuation wand `ptsTo ea1 .full newBs1 -∗ |==> Q`. -/
theorem execAtEff_ptsToWritable_disjoint_wand_extract_bupd_outer
    {A : LinuxEffArch State Regs DivW}
    {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop}
    {pc ea1 ea2 : BitVec 64} {len1 len2 : Nat} {newBs1 : List (BitVec 8)}
    {R2 Q : SepPropCore A.view DivW} [hR2 : SepEffFrag R2]
    (hlen1 : newBs1.length = len1) (hlen1_le : len1 ≤ 2 ^ 64) (hlen2_le : len2 ≤ 2 ^ 64)
    (hdisj : ∀ a : BitVec 64, (a - ea1).toNat < len1 → ¬ (a - ea2).toNat < len2)
    (hUpdState : ∀ (allowOom : Bool) (s0 : State) (f : MachineFragCore Regs LinuxUR),
      UserVaMappedCore A.view.vaCfg.vaLimit (A.view.stateMem s0) →
      SigStateInvCore (A.view.stateOs s0) →
      (MachineRelPropOomCore A.view allowOom s0 (fragPtsToUninitCore ea1 len1 • f) ∨
       ∃ bsOld, bsOld.length = len1 ∧
         MachineRelPropOomCore A.view allowOom s0 (fragPtsToCore ea1 (.own 1) bsOld • f)) →
      ∃ s1 : State,
        UserVaMappedCore A.view.vaCfg.vaLimit (A.view.stateMem s1) ∧
        SigStateInvCore (A.view.stateOs s1) ∧
        MachineRelPropOomCore A.view allowOom s1 (fragPtsToCore ea1 (.own 1) newBs1 • f) ∧
        (∀ f1_old fOut,
          (f1_old = fragPtsToUninitCore ea1 len1 ∨
           ∃ bsOld, bsOld.length = len1 ∧ f1_old = fragPtsToCore ea1 (.own 1) bsOld) →
          (∀ a, (a - ea1).toNat < len1 → fOut.dataMem a = none) →
          MachineRelPropOomCore A.view allowOom s0 f1_old →
          MachineRelPropOomCore A.view allowOom s1 fOut →
          MachineRelPropOomCore A.view allowOom s0 (f1_old • fOut))) :
    (ptsToWritable ea1 len1 ∗ₛ
      (ptsTo ea1 .full newBs1 -∗ₛ |==>ₛ (R2 ∗ₛ ptsToWritable ea2 len2 ∗ₛ Q)) ∗ₛ
      ((ptsToWritable ea1 len1 ∗ₛ R2 ∗ₛ ptsToWritable ea2 len2 ∗ₛ (ptsTo ea1 .full newBs1 -∗ₛ |==>ₛ Q)) -∗ₛ
        ExecAtEff A onExit pc)) ⊢ₛ
      ExecAtEff A onExit pc := by
  rcases hR2.effFrag with ⟨fEff, hfEff⟩
  change iprop((ptsToWritable ea1 len1).toU ∗
      ((ptsTo ea1 .full newBs1).toU -∗ (|==> (R2.toU ∗ (ptsToWritable ea2 len2).toU ∗ Q.toU))) ∗
      (((ptsToWritable ea1 len1).toU ∗ R2.toU ∗ (ptsToWritable ea2 len2).toU ∗
        ((ptsTo ea1 .full newBs1).toU -∗ |==> Q.toU)) -∗ ExecAtEffRawCore A onExit pc)) ⊢
    ExecAtEffRawCore A onExit pc
  unfold ExecAtEffRawCore
  apply Iris.BI.and_intro
  · unfold ExecAtEffStrictRawCore
    refine Iris.BI.forall_intro fun box => ?_
    refine Iris.BI.forall_intro fun horizon => ?_
    refine Iris.BI.forall_intro fun tr => ?_
    refine Iris.BI.forall_intro fun eff0 => ?_
    refine Iris.BI.forall_intro fun memCap => ?_
    refine Iris.BI.forall_intro fun s => ?_
    apply Iris.BI.wand_intro
    apply Iris.BI.wand_intro
    refine ((Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp).trans ?_
    refine pure_sep_elim_l_core fun ⟨hrun, hpc, hlast⟩ => ?_
    intro n x hx
    obtain ⟨x_all, x_si, h1, hx_all, hx_si⟩ := sep_exact_split hx
    obtain ⟨x1, x_rest, h2, hx1, hx_rest⟩ := sep_exact_split hx_all
    obtain ⟨xw, xk, h3, hxw, hxk⟩ := sep_exact_split hx_rest
    obtain ⟨x_m, x_st, h4, hm, hst⟩ := sep_exact_split hx_si
    obtain ⟨zm, hxm_eq⟩ := ownM_exact_split hm
    have hx_eq : x.val = (x1 • (xw • xk)) • (x_m • x_st) := by rw [h1, h2, h3, h4]
    have hv_x : ✓{n} ((x1 • (xw • xk)) • (x_m • x_st)) := hx_eq ▸ x.property
    obtain ⟨xPre, hv_final, hxPre_holds⟩ :=
      execAtEff_ptsToWritable_disjoint_wand_extract_bupd_outer_core
        hfEff hlen1 hlen1_le hlen2_le hdisj hUpdState (allowOom := false) hxm_eq hv_x hx1 hxw
    have hv_xk_xPre : ✓{n} (xk • xPre) := Iris.ORA.validN_op_left hv_final
    have hexec := (hxk n xPre (Nat.le_refl n) hv_xk_xPre hxPre_holds).1
    have hstep1 := hexec _ ⟨box, rfl⟩ _ ⟨horizon, rfl⟩ _ ⟨tr, rfl⟩ _ ⟨eff0, rfl⟩ _ ⟨memCap, rfl⟩ _ ⟨s, rfl⟩
      n Iris.UORA.unit (Nat.le_refl n)
      (by rw [unit_right_id_core]; exact hv_xk_xPre) ⟨hrun, hpc, hlast⟩
    have hsi_holds :
        (iprop(StateInterpCore A.view DivW s ∗
          StopTraceEffInterpCore A.view DivW box.val tr true eff0 (A.stateDit s) memCap horizon)) n
        ⟨x_m • x_st, Iris.ORA.validN_op_left (Iris.ORA.validN_ne (Iris.OFE.Dist.of_eq Iris.ORA.comm) hv_final)⟩ :=
      ⟨x_m, x_st, Iris.ORA.ordN_refl _, hm, hst⟩
    have hv_final_unit : ✓{n} (((xk • xPre) • (Iris.UORA.unit : WorldURCore A.view DivW)) • (x_m • x_st)) := by
      rw [unit_right_id_core]; exact hv_final
    have hres := hstep1 n (x_m • x_st) (Nat.le_refl n) hv_final_unit hsi_holds
    have hSafe := bupd_pure_elim_core n
      ⟨((xk • xPre) • (Iris.UORA.unit : WorldURCore A.view DivW)) • (x_m • x_st), hv_final_unit⟩ hres
    intro k yf hk hvy
    exact ⟨x.val, hvy, hSafe⟩
  · apply Iris.BI.and_intro
    · unfold ExecAtEffOomRawCore
      refine Iris.BI.forall_intro fun oomBox => ?_
      refine Iris.BI.forall_intro fun eff0 => ?_
      refine Iris.BI.forall_intro fun memCap => ?_
      refine Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      refine ((Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp).trans ?_
      refine pure_sep_elim_l_core fun ⟨hrun, hpc⟩ => ?_
      intro n x hx
      obtain ⟨x_all, x_si, h1, hx_all, hx_si⟩ := sep_exact_split hx
      obtain ⟨x1, x_rest, h2, hx1, hx_rest⟩ := sep_exact_split hx_all
      obtain ⟨xw, xk, h3, hxw, hxk⟩ := sep_exact_split hx_rest
      obtain ⟨x_m, x_st, h4, hm, hst⟩ := sep_exact_split hx_si
      obtain ⟨zm, hxm_eq⟩ := ownM_exact_split hm
      have hx_eq : x.val = (x1 • (xw • xk)) • (x_m • x_st) := by rw [h1, h2, h3, h4]
      have hv_x : ✓{n} ((x1 • (xw • xk)) • (x_m • x_st)) := hx_eq ▸ x.property
      obtain ⟨xPre, hv_final, hxPre_holds⟩ :=
        execAtEff_ptsToWritable_disjoint_wand_extract_bupd_outer_core
          hfEff hlen1 hlen1_le hlen2_le hdisj hUpdState (allowOom := true) hxm_eq hv_x hx1 hxw
      have hv_xk_xPre : ✓{n} (xk • xPre) := Iris.ORA.validN_op_left hv_final
      have hexec := (hxk n xPre (Nat.le_refl n) hv_xk_xPre hxPre_holds).2.1
      have hstep1 := hexec _ ⟨oomBox, rfl⟩ _ ⟨eff0, rfl⟩ _ ⟨memCap, rfl⟩ _ ⟨s, rfl⟩
        n Iris.UORA.unit (Nat.le_refl n)
        (by rw [unit_right_id_core]; exact hv_xk_xPre) ⟨hrun, hpc⟩
      have hsi_holds :
          (iprop(StateInterpOomCore A.view DivW true s ∗
            StopTraceEffInterpOomCore A.view DivW oomBox.val true eff0 (A.stateDit s) memCap)) n
          ⟨x_m • x_st, Iris.ORA.validN_op_left (Iris.ORA.validN_ne (Iris.OFE.Dist.of_eq Iris.ORA.comm) hv_final)⟩ :=
        ⟨x_m, x_st, Iris.ORA.ordN_refl _, hm, hst⟩
      have hv_final_unit : ✓{n} (((xk • xPre) • (Iris.UORA.unit : WorldURCore A.view DivW)) • (x_m • x_st)) := by
        rw [unit_right_id_core]; exact hv_final
      have hres := hstep1 n (x_m • x_st) (Nat.le_refl n) hv_final_unit hsi_holds
      have hSafe := bupd_pure_elim_core n
        ⟨((xk • xPre) • (Iris.UORA.unit : WorldURCore A.view DivW)) • (x_m • x_st), hv_final_unit⟩ hres
      intro k yf hk hvy
      exact ⟨x.val, hvy, hSafe⟩
    · unfold ExecAtEffOomPartialRawCore
      refine Iris.BI.forall_intro fun box => ?_
      refine Iris.BI.forall_intro fun horizon => ?_
      refine Iris.BI.forall_intro fun tr => ?_
      refine Iris.BI.forall_intro fun eff0 => ?_
      refine Iris.BI.forall_intro fun memCap => ?_
      refine Iris.BI.forall_intro fun s => ?_
      apply Iris.BI.wand_intro
      apply Iris.BI.wand_intro
      refine ((Iris.BI.sep_mono Iris.BI.sep_symm .rfl).trans Iris.BI.sep_assoc.mp).trans ?_
      refine pure_sep_elim_l_core fun ⟨hrun, hpc, hlast⟩ => ?_
      intro n x hx
      obtain ⟨x_all, x_si, h1, hx_all, hx_si⟩ := sep_exact_split hx
      obtain ⟨x1, x_rest, h2, hx1, hx_rest⟩ := sep_exact_split hx_all
      obtain ⟨xw, xk, h3, hxw, hxk⟩ := sep_exact_split hx_rest
      obtain ⟨x_m, x_st, h4, hm, hst⟩ := sep_exact_split hx_si
      obtain ⟨zm, hxm_eq⟩ := ownM_exact_split hm
      have hx_eq : x.val = (x1 • (xw • xk)) • (x_m • x_st) := by rw [h1, h2, h3, h4]
      have hv_x : ✓{n} ((x1 • (xw • xk)) • (x_m • x_st)) := hx_eq ▸ x.property
      obtain ⟨xPre, hv_final, hxPre_holds⟩ :=
        execAtEff_ptsToWritable_disjoint_wand_extract_bupd_outer_core
          hfEff hlen1 hlen1_le hlen2_le hdisj hUpdState (allowOom := true) hxm_eq hv_x hx1 hxw
      have hv_xk_xPre : ✓{n} (xk • xPre) := Iris.ORA.validN_op_left hv_final
      have hexec := (hxk n xPre (Nat.le_refl n) hv_xk_xPre hxPre_holds).2.2
      have hstep1 := hexec _ ⟨box, rfl⟩ _ ⟨horizon, rfl⟩ _ ⟨tr, rfl⟩ _ ⟨eff0, rfl⟩ _ ⟨memCap, rfl⟩ _ ⟨s, rfl⟩
        n Iris.UORA.unit (Nat.le_refl n)
        (by rw [unit_right_id_core]; exact hv_xk_xPre) ⟨hrun, hpc, hlast⟩
      have hsi_holds :
          (iprop(StateInterpOomCore A.view DivW true s ∗
            StopTraceEffInterpCore A.view DivW box.val tr true eff0 (A.stateDit s) memCap horizon)) n
          ⟨x_m • x_st, Iris.ORA.validN_op_left (Iris.ORA.validN_ne (Iris.OFE.Dist.of_eq Iris.ORA.comm) hv_final)⟩ :=
        ⟨x_m, x_st, Iris.ORA.ordN_refl _, hm, hst⟩
      have hv_final_unit : ✓{n} (((xk • xPre) • (Iris.UORA.unit : WorldURCore A.view DivW)) • (x_m • x_st)) := by
        rw [unit_right_id_core]; exact hv_final
      have hres := hstep1 n (x_m • x_st) (Nat.le_refl n) hv_final_unit hsi_holds
      have hSafe := bupd_pure_elim_core n
        ⟨((xk • xPre) • (Iris.UORA.unit : WorldURCore A.view DivW)) • (x_m • x_st), hv_final_unit⟩ hres
      intro k yf hk hvy
      exact ⟨x.val, hvy, hSafe⟩

/-- Basic-update variant of `execAtEff_ptsToWritable_disjoint_wand_extract`: extracts a disjoint
    byte-range `ptsToWritable ea2 len2` (plus effect bundle `R2`) across a `|==>` update inside a
    store-continuation wand `ptsTo ea1 .full newBs1 -∗ (R2 ∗ |==> (ptsToWritable ea2 len2 ∗ Q))`,
    leaving a view-shifted continuation wand `ptsTo ea1 .full newBs1 -∗ |==> Q`. -/
theorem execAtEff_ptsToWritable_disjoint_wand_extract_bupd
    {A : LinuxEffArch State Regs DivW}
    {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop}
    {pc ea1 ea2 : BitVec 64} {len1 len2 : Nat} {newBs1 : List (BitVec 8)}
    {R2 Q : SepPropCore A.view DivW} [hR2 : SepEffFrag R2]
    (hlen1 : newBs1.length = len1) (hlen1_le : len1 ≤ 2 ^ 64) (hlen2_le : len2 ≤ 2 ^ 64)
    (hdisj : ∀ a : BitVec 64, (a - ea1).toNat < len1 → ¬ (a - ea2).toNat < len2)
    (hUpdState : ∀ (allowOom : Bool) (s0 : State) (f : MachineFragCore Regs LinuxUR),
      UserVaMappedCore A.view.vaCfg.vaLimit (A.view.stateMem s0) →
      SigStateInvCore (A.view.stateOs s0) →
      (MachineRelPropOomCore A.view allowOom s0 (fragPtsToUninitCore ea1 len1 • f) ∨
       ∃ bsOld, bsOld.length = len1 ∧
         MachineRelPropOomCore A.view allowOom s0 (fragPtsToCore ea1 (.own 1) bsOld • f)) →
      ∃ s1 : State,
        UserVaMappedCore A.view.vaCfg.vaLimit (A.view.stateMem s1) ∧
        SigStateInvCore (A.view.stateOs s1) ∧
        MachineRelPropOomCore A.view allowOom s1 (fragPtsToCore ea1 (.own 1) newBs1 • f) ∧
        (∀ f1_old fOut,
          (f1_old = fragPtsToUninitCore ea1 len1 ∨
           ∃ bsOld, bsOld.length = len1 ∧ f1_old = fragPtsToCore ea1 (.own 1) bsOld) →
          (∀ a, (a - ea1).toNat < len1 → fOut.dataMem a = none) →
          MachineRelPropOomCore A.view allowOom s0 f1_old →
          MachineRelPropOomCore A.view allowOom s1 fOut →
          MachineRelPropOomCore A.view allowOom s0 (f1_old • fOut))) :
    (ptsToWritable ea1 len1 ∗ₛ
      (ptsTo ea1 .full newBs1 -∗ₛ (R2 ∗ₛ |==>ₛ (ptsToWritable ea2 len2 ∗ₛ Q))) ∗ₛ
      ((ptsToWritable ea1 len1 ∗ₛ R2 ∗ₛ ptsToWritable ea2 len2 ∗ₛ (ptsTo ea1 .full newBs1 -∗ₛ |==>ₛ Q)) -∗ₛ
        ExecAtEff A onExit pc)) ⊢ₛ
      ExecAtEff A onExit pc := by
  refine Iris.BI.Entails.trans ?_
    (execAtEff_ptsToWritable_disjoint_wand_extract_bupd_outer (R2 := R2) (Q := Q)
      hlen1 hlen1_le hlen2_le hdisj hUpdState)
  refine sepConj_mono_right _ (sepConj_mono_left _ (sepImp_mono .rfl ?_))
  exact bupd_frame_l R2 (ptsToWritable ea2 len2 ∗ₛ Q)

end TpidrAndWandExtract

end AtomSep.CoreGeneric
