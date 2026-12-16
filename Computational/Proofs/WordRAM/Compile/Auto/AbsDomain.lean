/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Interface  -- proof-setup: allow-public-import

/-! # Finite Abstract Domain for Generic Reduction-DSL Static Analysis (`AbsDomain`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Auto.AbsDomain

open _root_.MainSecurity (Fits)
open _root_.ReductionDsl (Sig Ty Var Env)
open Computational.Proofs.WordRAM.Compile.Interface (ValFitsW EnvFitsW)

inductive BoolAbs where | bot | ff | tt | top deriving DecidableEq, Repr

@[expose] def BoolAbs.Sat : BoolAbs → Bool → Prop
  | .bot, _ => False | .ff, b => b = false | .tt, b => b = true | .top, _ => True

@[expose] def BoolAbs.Le : BoolAbs → BoolAbs → Prop
  | .bot, _ | _, .top | .ff, .ff | .tt, .tt => True | _, _ => False

@[expose] def BoolAbs.join : BoolAbs → BoolAbs → BoolAbs
  | .bot, y => y | x, .bot => x | .ff, .ff => .ff | .tt, .tt => .tt | _, _ => .top

@[expose] def BoolAbs.ofBool : Bool → BoolAbs | false => .ff | true => .tt

@[expose] def BoolAbs.not : BoolAbs → BoolAbs
  | .bot => .bot | .ff => .tt | .tt => .ff | .top => .top

@[expose] def BoolAbs.and : BoolAbs → BoolAbs → BoolAbs
  | .bot, _ | _, .bot => .bot | .ff, _ | _, .ff => .ff
  | .tt, y => y | x, .tt => x | .top, .top => .top

theorem BoolAbs.le_refl (a : BoolAbs) : a.Le a := by cases a <;> trivial
theorem BoolAbs.le_trans {a b c : BoolAbs} (h1 : a.Le b) (h2 : b.Le c) : a.Le c := by
  cases a <;> cases b <;> cases c <;> simp [BoolAbs.Le] at h1 h2 ⊢
theorem BoolAbs.le_join_left (a b : BoolAbs) : a.Le (a.join b) := by cases a <;> cases b <;> trivial
theorem BoolAbs.le_join_right (a b : BoolAbs) : b.Le (a.join b) := by cases a <;> cases b <;> trivial
theorem BoolAbs.sat_mono {a b : BoolAbs} {v : Bool} (h : a.Le b) (hv : a.Sat v) : b.Sat v := by
  cases a <;> cases b <;> simp [BoolAbs.Le, BoolAbs.Sat] at h hv ⊢ <;> exact hv
theorem BoolAbs.sat_ofBool (b : Bool) : (BoolAbs.ofBool b).Sat b := by cases b <;> rfl
theorem BoolAbs.sat_not {a : BoolAbs} {b : Bool} (h : a.Sat b) : a.not.Sat (!b) := by
  cases a <;> cases b <;> simp [BoolAbs.Sat, BoolAbs.not] at h ⊢
theorem BoolAbs.sat_and {a₁ a₂ : BoolAbs} {b₁ b₂ : Bool} (h₁ : a₁.Sat b₁) (h₂ : a₂.Sat b₂) :
    (a₁.and a₂).Sat (b₁ && b₂) := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp [BoolAbs.Sat, BoolAbs.and] at h₁ h₂ ⊢

inductive OptTag where | bot | none | some | any deriving DecidableEq, Repr

@[expose] def OptTag.Le : OptTag → OptTag → Prop
  | .bot, _ | _, .any | .none, .none | .some, .some => True | _, _ => False

@[expose] def OptTag.join : OptTag → OptTag → OptTag
  | .bot, y => y | x, .bot => x | .none, .none => .none | .some, .some => .some | _, _ => .any

theorem OptTag.le_refl (a : OptTag) : a.Le a := by cases a <;> trivial
theorem OptTag.le_trans {a b c : OptTag} (h1 : a.Le b) (h2 : b.Le c) : a.Le c := by
  cases a <;> cases b <;> cases c <;> simp [OptTag.Le] at h1 h2 ⊢
theorem OptTag.le_join_left (a b : OptTag) : a.Le (a.join b) := by cases a <;> cases b <;> trivial
theorem OptTag.le_join_right (a b : OptTag) : b.Le (a.join b) := by cases a <;> cases b <;> trivial

inductive SumTag where | bot | inl | inr | any deriving DecidableEq, Repr

@[expose] def SumTag.Le : SumTag → SumTag → Prop
  | .bot, _ | _, .any | .inl, .inl | .inr, .inr => True | _, _ => False

@[expose] def SumTag.join : SumTag → SumTag → SumTag
  | .bot, y => y | x, .bot => x | .inl, .inl => .inl | .inr, .inr => .inr | _, _ => .any

theorem SumTag.le_refl (a : SumTag) : a.Le a := by cases a <;> trivial
theorem SumTag.le_trans {a b c : SumTag} (h1 : a.Le b) (h2 : b.Le c) : a.Le c := by
  cases a <;> cases b <;> cases c <;> simp [SumTag.Le] at h1 h2 ⊢
theorem SumTag.le_join_left (a b : SumTag) : a.Le (a.join b) := by cases a <;> cases b <;> trivial
theorem SumTag.le_join_right (a b : SumTag) : b.Le (a.join b) := by cases a <;> cases b <;> trivial

structure NatAbs where
  cap : Nat
  short : Bool := false
  deriving DecidableEq, Repr

@[expose] def NatAbs.Le (a b : NatAbs) : Prop := a.cap ≤ b.cap ∧ (b.short = true → a.short = true)
@[expose] def NatAbs.join (a b : NatAbs) : NatAbs := ⟨max a.cap b.cap, a.short && b.short⟩
@[expose] def NatAbs.sub (a b : NatAbs) : NatAbs := ⟨a.cap - b.cap, a.short && b.short⟩
@[expose] def NatAbs.addMul (a : NatAbs) (n : Nat) (d : NatAbs) : NatAbs :=
  ⟨a.cap + n * d.cap, a.short && d.short⟩

theorem NatAbs.le_refl (a : NatAbs) : a.Le a := ⟨le_rfl, id⟩
theorem NatAbs.le_trans {a b c : NatAbs} (h1 : a.Le b) (h2 : b.Le c) : a.Le c :=
  ⟨h1.1.trans h2.1, fun hc => h1.2 (h2.2 hc)⟩
theorem NatAbs.le_join_left (a b : NatAbs) : a.Le (a.join b) :=
  ⟨le_max_left _ _, fun h => (Bool.and_eq_true _ _ |>.mp h).1⟩
theorem NatAbs.le_join_right (a b : NatAbs) : b.Le (a.join b) :=
  ⟨le_max_right _ _, fun h => (Bool.and_eq_true _ _ |>.mp h).2⟩

structure BaseAbs (S : Sig) (enc : (b : S.Base) → S.den b → List Bool) where
  Dom : S.Base → Type
  bot : (b : S.Base) → Dom b
  join : (b : S.Base) → Dom b → Dom b → Dom b
  sub : (b : S.Base) → Dom b → Dom b → Dom b
  addMul : (b : S.Base) → Dom b → Nat → Dom b → Dom b
  Le : (b : S.Base) → Dom b → Dom b → Prop
  encCap : (b : S.Base) → Dom b → Nat
  Sat : (b : S.Base) → Dom b → S.den b → Prop
  le_refl : ∀ b x, Le b x x
  le_trans : ∀ b x y z, Le b x y → Le b y z → Le b x z
  le_join_left : ∀ b x y, Le b x (join b x y)
  le_join_right : ∀ b x y, Le b y (join b x y)
  addMul_mono : ∀ b x d j n, j ≤ n → Le b (addMul b x j d) (addMul b x n d)
  le_addMul : ∀ b x d n, Le b x (addMul b x n d)
  sat_mono : ∀ b x y v, Le b x y → Sat b x v → Sat b y v
  enc_le : ∀ b x v, Sat b x v → (enc b v).length ≤ encCap b x

section AbsValSec

variable {S : Sig} {enc : (b : S.Base) → S.den b → List Bool} (B : BaseAbs S enc)

@[expose, reducible] def AbsVal : Ty S → Type
  | .base b => B.Dom b | .unit => Unit | .bool => BoolAbs | .nat => NatAbs
  | .opt t => OptTag × AbsVal t | .prod t u => AbsVal t × AbsVal u
  | .sum t u => SumTag × AbsVal t × AbsVal u | .list t => Nat × AbsVal t | .tbl t => AbsVal t

@[expose] def AbsVal.bot : (t : Ty S) → AbsVal B t
  | .base b => B.bot b | .unit => () | .bool => BoolAbs.bot | .nat => ⟨0, false⟩
  | .opt t => (.bot, AbsVal.bot t) | .prod t u => (AbsVal.bot t, AbsVal.bot u)
  | .sum t u => (.bot, AbsVal.bot t, AbsVal.bot u) | .list t => ((0 : Nat), AbsVal.bot t)
  | .tbl t => AbsVal.bot t

@[expose] def AbsVal.join : (t : Ty S) → AbsVal B t → AbsVal B t → AbsVal B t
  | .base b, a, c => B.join b a c | .unit, _, _ => ()
  | .bool, a, c => BoolAbs.join a c | .nat, a, c => NatAbs.join a c
  | .opt t, a, c => (OptTag.join a.1 c.1, AbsVal.join t a.2 c.2)
  | .prod t u, a, c => (AbsVal.join t a.1 c.1, AbsVal.join u a.2 c.2)
  | .sum t u, a, c => (SumTag.join a.1 c.1, AbsVal.join t a.2.1 c.2.1, AbsVal.join u a.2.2 c.2.2)
  | .list t, a, c => ((max (show Nat from a.1) (show Nat from c.1) : Nat), AbsVal.join t a.2 c.2)
  | .tbl t, a, c => AbsVal.join t a c

@[expose] def AbsVal.Le : (t : Ty S) → AbsVal B t → AbsVal B t → Prop
  | .base b, a, c => B.Le b a c | .unit, _, _ => True
  | .bool, a, c => BoolAbs.Le a c | .nat, a, c => NatAbs.Le a c
  | .opt t, a, c => OptTag.Le a.1 c.1 ∧ AbsVal.Le t a.2 c.2
  | .prod t u, a, c => AbsVal.Le t a.1 c.1 ∧ AbsVal.Le u a.2 c.2
  | .sum t u, a, c => SumTag.Le a.1 c.1 ∧ AbsVal.Le t a.2.1 c.2.1 ∧ AbsVal.Le u a.2.2 c.2.2
  | .list t, a, c => (show Nat from a.1) ≤ (show Nat from c.1) ∧ AbsVal.Le t a.2 c.2
  | .tbl t, a, c => AbsVal.Le t a c

@[expose] def AbsVal.Caps (w : Nat) : (t : Ty S) → AbsVal B t → Prop
  | .base b, a => Fits w (B.encCap b a) | .unit, _ | .bool, _ => True | .nat, a => Fits w a.cap
  | .opt t, a => a.1 = .bot ∨ a.1 = .none ∨ AbsVal.Caps w t a.2
  | .prod t u, a => AbsVal.Caps w t a.1 ∧ AbsVal.Caps w u a.2
  | .sum t u, a =>
      (a.1 = .bot ∨ a.1 = .inr ∨ AbsVal.Caps w t a.2.1) ∧
      (a.1 = .bot ∨ a.1 = .inl ∨ AbsVal.Caps w u a.2.2)
  | .list t, a => Fits w (show Nat from a.1) ∧ AbsVal.Caps w t a.2
  | .tbl t, a => AbsVal.Caps w t a

@[expose] def AbsVal.Sat (w : Nat) : (t : Ty S) → AbsVal B t → t.denote → Prop
  | .base b, a, v => B.Sat b a v | .unit, _, _ => True
  | .bool, a, v => BoolAbs.Sat a v | .nat, a, n => n ≤ a.cap
  | .opt _, (.bot, _), _ | .opt _, (.none, _), some _ | .opt _, (.some, _), none => False
  | .opt _, (.none, _), none | .opt _, (.any, _), none => True
  | .opt t, (.some, a), some x | .opt t, (.any, a), some x => AbsVal.Sat w t a x
  | .prod t u, a, v => AbsVal.Sat w t a.1 v.1 ∧ AbsVal.Sat w u a.2 v.2
  | .sum _ _, (.bot, _, _), _ | .sum _ _, (.inl, _, _), .inr _ | .sum _ _, (.inr, _, _), .inl _ => False
  | .sum t _, (.inl, a, _), .inl x | .sum t _, (.any, a, _), .inl x => AbsVal.Sat w t a x
  | .sum _ u, (.inr, _, b), .inr y | .sum _ u, (.any, _, b), .inr y => AbsVal.Sat w u b y
  | .list t, a, l => l.length ≤ (show Nat from a.1) ∧ ∀ x ∈ l, AbsVal.Sat w t a.2 x
  | .tbl t, a, m => ∀ i, Fits w i → AbsVal.Sat w t a (m i)

theorem AbsVal.le_refl : ∀ (t : Ty S) (a : AbsVal B t), AbsVal.Le B t a a
  | .base b, a => B.le_refl b a | .unit, _ => trivial
  | .bool, a => BoolAbs.le_refl a | .nat, a => NatAbs.le_refl a
  | .opt t, a => ⟨OptTag.le_refl a.1, AbsVal.le_refl t a.2⟩
  | .prod t u, a => ⟨AbsVal.le_refl t a.1, AbsVal.le_refl u a.2⟩
  | .sum t u, a => ⟨SumTag.le_refl a.1, AbsVal.le_refl t a.2.1, AbsVal.le_refl u a.2.2⟩
  | .list t, a => ⟨le_rfl, AbsVal.le_refl t a.2⟩ | .tbl t, a => AbsVal.le_refl t a

theorem AbsVal.le_trans : ∀ (t : Ty S) (a b c : AbsVal B t),
    AbsVal.Le B t a b → AbsVal.Le B t b c → AbsVal.Le B t a c
  | .base b₀, a, b, c, h1, h2 => B.le_trans b₀ a b c h1 h2 | .unit, _, _, _, _, _ => trivial
  | .bool, _, _, _, h1, h2 => BoolAbs.le_trans h1 h2 | .nat, _, _, _, h1, h2 => NatAbs.le_trans h1 h2
  | .opt t, _, _, _, h1, h2 => ⟨OptTag.le_trans h1.1 h2.1, AbsVal.le_trans t _ _ _ h1.2 h2.2⟩
  | .prod t u, _, _, _, h1, h2 => ⟨AbsVal.le_trans t _ _ _ h1.1 h2.1, AbsVal.le_trans u _ _ _ h1.2 h2.2⟩
  | .sum t u, _, _, _, h1, h2 =>
      ⟨SumTag.le_trans h1.1 h2.1, AbsVal.le_trans t _ _ _ h1.2.1 h2.2.1, AbsVal.le_trans u _ _ _ h1.2.2 h2.2.2⟩
  | .list t, _, _, _, h1, h2 => ⟨h1.1.trans h2.1, AbsVal.le_trans t _ _ _ h1.2 h2.2⟩
  | .tbl t, _, _, _, h1, h2 => AbsVal.le_trans t _ _ _ h1 h2

theorem AbsVal.le_join_left : ∀ (t : Ty S) (a b : AbsVal B t),
    AbsVal.Le B t a (AbsVal.join B t a b)
  | .base b₀, a, b => B.le_join_left b₀ a b | .unit, _, _ => trivial
  | .bool, a, b => BoolAbs.le_join_left a b | .nat, a, b => NatAbs.le_join_left a b
  | .opt t, a, b => ⟨OptTag.le_join_left a.1 b.1, AbsVal.le_join_left t a.2 b.2⟩
  | .prod t u, a, b => ⟨AbsVal.le_join_left t a.1 b.1, AbsVal.le_join_left u a.2 b.2⟩
  | .sum t u, a, b =>
      ⟨SumTag.le_join_left a.1 b.1, AbsVal.le_join_left t a.2.1 b.2.1, AbsVal.le_join_left u a.2.2 b.2.2⟩
  | .list t, a, b => ⟨le_max_left _ _, AbsVal.le_join_left t a.2 b.2⟩
  | .tbl t, a, b => AbsVal.le_join_left t a b

theorem AbsVal.le_join_right : ∀ (t : Ty S) (a b : AbsVal B t),
    AbsVal.Le B t b (AbsVal.join B t a b)
  | .base b₀, a, b => B.le_join_right b₀ a b | .unit, _, _ => trivial
  | .bool, a, b => BoolAbs.le_join_right a b | .nat, a, b => NatAbs.le_join_right a b
  | .opt t, a, b => ⟨OptTag.le_join_right a.1 b.1, AbsVal.le_join_right t a.2 b.2⟩
  | .prod t u, a, b => ⟨AbsVal.le_join_right t a.1 b.1, AbsVal.le_join_right u a.2 b.2⟩
  | .sum t u, a, b =>
      ⟨SumTag.le_join_right a.1 b.1, AbsVal.le_join_right t a.2.1 b.2.1, AbsVal.le_join_right u a.2.2 b.2.2⟩
  | .list t, a, b => ⟨le_max_right _ _, AbsVal.le_join_right t a.2 b.2⟩
  | .tbl t, a, b => AbsVal.le_join_right t a b

theorem AbsVal.sat_mono (w : Nat) : ∀ (t : Ty S) (a b : AbsVal B t) (v : t.denote),
    AbsVal.Le B t a b → AbsVal.Sat B w t a v → AbsVal.Sat B w t b v
  | .base b₀, a, b, v, h, hv => B.sat_mono b₀ a b v h hv | .unit, _, _, _, _, _ => trivial
  | .bool, _, _, _, h, hv => BoolAbs.sat_mono h hv | .nat, _, _, _, h, hv => Nat.le_trans hv h.1
  | .opt t, (t1, a), (t2, b), v, h, hv => by
      cases t1 <;> cases t2 <;> cases v <;> simp [AbsVal.Le, OptTag.Le, AbsVal.Sat] at h hv ⊢
      all_goals exact AbsVal.sat_mono w t a b _ h hv
  | .prod t u, a, b, v, h, hv =>
      ⟨AbsVal.sat_mono w t a.1 b.1 v.1 h.1 hv.1, AbsVal.sat_mono w u a.2 b.2 v.2 h.2 hv.2⟩
  | .sum t u, (t1, a1, a2), (t2, b1, b2), v, h, hv => by
      cases t1 <;> cases t2 <;> cases v <;> simp [AbsVal.Le, SumTag.Le, AbsVal.Sat] at h hv ⊢
      all_goals first | exact AbsVal.sat_mono w t a1 b1 _ h.1 hv | exact AbsVal.sat_mono w u a2 b2 _ h.2 hv
  | .list t, a, b, _, h, hv =>
      ⟨hv.1.trans h.1, fun x hx => AbsVal.sat_mono w t a.2 b.2 x h.2 (hv.2 x hx)⟩
  | .tbl t, a, b, m, h, hv => fun i hi => AbsVal.sat_mono w t a b (m i) h (hv i hi)

theorem valFitsW_of_sat (w : Nat) : ∀ (t : Ty S) (a : AbsVal B t) (v : t.denote),
    AbsVal.Caps B w t a → AbsVal.Sat B w t a v → ValFitsW w enc t v
  | .base b₀, a, v, hc, hv => Nat.lt_of_le_of_lt (B.enc_le b₀ a v hv) hc
  | .unit, _, _, _, _ | .bool, _, _, _, _ => trivial
  | .nat, _, _, hc, hv => Nat.lt_of_le_of_lt hv hc
  | .opt t, (tg, a), v, hc, hv => by
      cases tg <;> cases v <;> simp [AbsVal.Caps, AbsVal.Sat, ValFitsW] at hc hv ⊢
      all_goals exact valFitsW_of_sat w t a _ hc hv
  | .prod t u, a, v, hc, hv =>
      ⟨valFitsW_of_sat w t a.1 v.1 hc.1 hv.1, valFitsW_of_sat w u a.2 v.2 hc.2 hv.2⟩
  | .sum t u, (tg, a1, a2), v, hc, hv => by
      cases tg <;> cases v <;> simp [AbsVal.Caps, AbsVal.Sat, ValFitsW] at hc hv ⊢
      all_goals first | exact valFitsW_of_sat w t a1 _ hc hv | exact valFitsW_of_sat w u a2 _ hc hv
                      | exact valFitsW_of_sat w t a1 _ hc.1 hv | exact valFitsW_of_sat w u a2 _ hc.2 hv
  | .list t, a, _, hc, hv =>
      ⟨Nat.lt_of_le_of_lt hv.1 hc.1, fun x hx => valFitsW_of_sat w t a.2 x hc.2 (hv.2 x hx)⟩
  | .tbl t, a, m, hc, hv => fun i hi => valFitsW_of_sat w t a (m i) hc (hv i hi)

inductive AbsEnv : List (Ty S) → Type
  | nil : AbsEnv []
  | cons {Γ : List (Ty S)} {t : Ty S} : AbsVal B t → AbsEnv Γ → AbsEnv (t :: Γ)

@[expose] def AbsEnv.get : {Γ : List (Ty S)} → {t : Ty S} → AbsEnv B Γ → Var Γ t → AbsVal B t
  | _, _, .cons a _, .zero => a | _, _, .cons _ ε, .succ v => AbsEnv.get ε v

@[simp] theorem AbsEnv.get_zero {Γ : List (Ty S)} {t : Ty S} (a : AbsVal B t) (ε : AbsEnv B Γ) :
    AbsEnv.get B (AbsEnv.cons a ε) .zero = a := rfl

@[simp] theorem AbsEnv.get_succ {Γ : List (Ty S)} {t u : Ty S} (a : AbsVal B u) (ε : AbsEnv B Γ)
    (v : Var Γ t) : AbsEnv.get B (AbsEnv.cons a ε) (.succ v) = AbsEnv.get B ε v := rfl

@[expose] def AbsEnv.Le : {Γ : List (Ty S)} → AbsEnv B Γ → AbsEnv B Γ → Prop
  | [], .nil, .nil => True
  | t :: _, .cons a ε₁, .cons b ε₂ => AbsVal.Le B t a b ∧ AbsEnv.Le ε₁ ε₂

@[expose] def AbsEnv.Caps (w : Nat) : {Γ : List (Ty S)} → AbsEnv B Γ → Prop
  | [], .nil => True | t :: _, .cons a ε => AbsVal.Caps B w t a ∧ AbsEnv.Caps w ε

@[expose] def AbsEnv.Sat (w : Nat) : {Γ : List (Ty S)} → AbsEnv B Γ → Env Γ → Prop
  | [], .nil, .nil => True
  | t :: _, .cons a ε, .cons v ρ => AbsVal.Sat B w t a v ∧ AbsEnv.Sat w ε ρ

theorem AbsEnv.le_refl : ∀ {Γ : List (Ty S)} (ε : AbsEnv B Γ), AbsEnv.Le B ε ε
  | [], .nil => trivial | t :: _, .cons a ε => ⟨AbsVal.le_refl B t a, AbsEnv.le_refl ε⟩

theorem AbsEnv.sat_mono (w : Nat) :
    ∀ {Γ : List (Ty S)} {ε₁ ε₂ : AbsEnv B Γ} {ρ : Env Γ},
      AbsEnv.Le B ε₁ ε₂ → AbsEnv.Sat B w ε₁ ρ → AbsEnv.Sat B w ε₂ ρ
  | [], .nil, .nil, .nil, _, _ => trivial
  | t :: _, .cons a _, .cons b _, .cons v _, h, hρ =>
      ⟨AbsVal.sat_mono B w t a b v h.1 hρ.1, AbsEnv.sat_mono w h.2 hρ.2⟩

theorem AbsEnv.sat_get (w : Nat) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (ε : AbsEnv B Γ) (ρ : Env Γ) (v : Var Γ t),
      AbsEnv.Sat B w ε ρ → AbsVal.Sat B w t (AbsEnv.get B ε v) (ρ.get v)
  | _, _, .cons _ _, .cons _ _, .zero, h => h.1
  | _, _, .cons _ ε, .cons _ ρ, .succ v, h => AbsEnv.sat_get w ε ρ v h.2

theorem envFitsW_of_sat (w : Nat) :
    ∀ {Γ : List (Ty S)} (ε : AbsEnv B Γ) (ρ : Env Γ),
      AbsEnv.Caps B w ε → AbsEnv.Sat B w ε ρ → EnvFitsW w enc ρ
  | [], .nil, .nil, _, _ => trivial
  | t :: _, .cons a ε, .cons v ρ, hc, hρ =>
      ⟨valFitsW_of_sat B w t a v hc.1 hρ.1, envFitsW_of_sat w ε ρ hc.2 hρ.2⟩

end AbsValSec

end Computational.Proofs.WordRAM.Compile.Auto.AbsDomain
