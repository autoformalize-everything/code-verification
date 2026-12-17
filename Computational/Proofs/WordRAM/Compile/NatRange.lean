/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CompFitsVal  -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.GsuppFits

/-! # Value-range analysis for `compFitsW` (`NatRange`) -/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.NatRange

open _root_.MainSecurity (Fits)
open OracleComp OracleSpec
open _root_.ReductionDsl (Sig Ty Var Env Ops Expr Comp Iface iterM foldML)
open Interface (ValFitsW exprFitsW wireEval AnsPred gsupp opFitsK)
open Spec (compFitsW)
open GsuppFits (mem_gsupp_bind mem_gsupp_pure gsupp_query_inr_subset gsupp_coins_subset)

variable {S : Sig}

/-! ## 1. Shapes -/

@[expose, reducible] def Shp : Ty S → Type
  | .base _ => Nat × Nat
  | .unit | .bool => Unit
  | .nat => Nat
  | .opt t | .tbl t => Shp t
  | .prod t u | .sum t u => Shp t × Shp u
  | .list t => Nat × Shp t

@[expose] def Shp.zero : (t : Ty S) → Shp t
  | .base _ => (0, 0)
  | .unit | .bool => ()
  | .nat => 0
  | .opt t | .tbl t => Shp.zero t
  | .prod t u | .sum t u => (Shp.zero t, Shp.zero u)
  | .list t => (0, Shp.zero t)

@[expose] def Shp.max : (t : Ty S) → Shp t → Shp t → Shp t
  | .base _, a, b => ((Max.max a.1 b.1 : Nat), (Max.max a.2 b.2 : Nat))
  | .unit, _, _ | .bool, _, _ => ()
  | .nat, a, b => (Max.max a b : Nat)
  | .opt t, a, b | .tbl t, a, b => Shp.max t a b
  | .prod t u, a, b | .sum t u, a, b => (Shp.max t a.1 b.1, Shp.max u a.2 b.2)
  | .list t, a, b => ((Max.max a.1 b.1 : Nat), Shp.max t a.2 b.2)

@[expose] def Shp.sub : (t : Ty S) → Shp t → Shp t → Shp t
  | .base _, a, b => (((show Nat from a.1) - (show Nat from b.1) : Nat), ((show Nat from a.2) - (show Nat from b.2) : Nat))
  | .unit, _, _ | .bool, _, _ => ()
  | .nat, a, b => ((show Nat from a) - (show Nat from b) : Nat)
  | .opt t, a, b | .tbl t, a, b => Shp.sub t a b
  | .prod t u, a, b | .sum t u, a, b => (Shp.sub t a.1 b.1, Shp.sub u a.2 b.2)
  | .list t, a, b => (((show Nat from a.1) - (show Nat from b.1) : Nat), Shp.sub t a.2 b.2)

@[expose] def Shp.addMul : (t : Ty S) → Shp t → Nat → Shp t → Shp t
  | .base _, a, n, d => (((show Nat from a.1) + n * (show Nat from d.1) : Nat),
      ((show Nat from a.2) + n * (show Nat from d.2) : Nat))
  | .unit, _, _, _ | .bool, _, _, _ => ()
  | .nat, a, n, d => ((show Nat from a) + n * (show Nat from d) : Nat)
  | .opt t, a, n, d | .tbl t, a, n, d => Shp.addMul t a n d
  | .prod t u, a, n, d | .sum t u, a, n, d => (Shp.addMul t a.1 n d.1, Shp.addMul u a.2 n d.2)
  | .list t, a, n, d => (((show Nat from a.1) + n * (show Nat from d.1) : Nat), Shp.addMul t a.2 n d.2)

@[expose] def Shp.Le : (t : Ty S) → Shp t → Shp t → Prop
  | .base _, a, b => (show Nat from a.1) ≤ (show Nat from b.1) ∧ (show Nat from a.2) ≤ (show Nat from b.2)
  | .unit, _, _ | .bool, _, _ => True
  | .nat, a, b => (show Nat from a) ≤ (show Nat from b)
  | .opt t, a, b | .tbl t, a, b => Shp.Le t a b
  | .prod t u, a, b | .sum t u, a, b => Shp.Le t a.1 b.1 ∧ Shp.Le u a.2 b.2
  | .list t, a, b => (show Nat from a.1) ≤ (show Nat from b.1) ∧ Shp.Le t a.2 b.2

@[expose] def Caps (w : Nat) : (t : Ty S) → Shp t → Prop
  | .base _, a => Fits w (show Nat from a.2)
  | .unit, _ | .bool, _ => True
  | .nat, a => Fits w (show Nat from a)
  | .opt t, a | .tbl t, a => Caps w t a
  | .prod t u, a | .sum t u, a => Caps w t a.1 ∧ Caps w u a.2
  | .list t, a => Fits w (show Nat from a.1) ∧ Caps w t a.2

@[expose] def Sat (enc : (b : S.Base) → S.den b → List Bool) : (t : Ty S) → Shp t → t.denote → Prop
  | .base b, s, v => S.sz b v ≤ (show Nat from s.1) ∧ (enc b v).length ≤ (show Nat from s.2)
  | .unit, _, _ | .bool, _, _ | .opt _, _, none => True
  | .nat, s, n => (n : Nat) ≤ (show Nat from s)
  | .opt t, s, some a => Sat enc t s a
  | .prod t u, s, v => Sat enc t s.1 v.1 ∧ Sat enc u s.2 v.2
  | .sum t _, s, .inl a => Sat enc t s.1 a
  | .sum _ u, s, .inr b => Sat enc u s.2 b
  | .list t, s, l => l.length ≤ (show Nat from s.1) ∧ ∀ x ∈ l, Sat enc t s.2 x
  | .tbl t, s, m => ∀ i, Sat enc t s (m i)

section ShapeLemmas
variable (enc : (b : S.Base) → S.den b → List Bool)

theorem sat_mono : ∀ (t : Ty S) (s s' : Shp t) (v : t.denote), Shp.Le t s s' → Sat enc t s v → Sat enc t s' v
  | .base _, _, _, _, h, hv => ⟨Nat.le_trans hv.1 h.1, Nat.le_trans hv.2 h.2⟩
  | .unit, _, _, _, _, _ | .bool, _, _, _, _, _ | .opt _, _, _, none, _, _ => trivial
  | .nat, _, _, _, h, hv => Nat.le_trans hv h
  | .opt t, s, s', some a, h, hv => sat_mono t s s' a h hv
  | .prod t u, _, _, _, h, hv => ⟨sat_mono t _ _ _ h.1 hv.1, sat_mono u _ _ _ h.2 hv.2⟩
  | .sum t _, _, _, .inl a, h, hv => sat_mono t _ _ a h.1 hv
  | .sum _ u, _, _, .inr b, h, hv => sat_mono u _ _ b h.2 hv
  | .list t, _, _, _, h, hv => ⟨Nat.le_trans hv.1 h.1, fun x hx => sat_mono t _ _ x h.2 (hv.2 x hx)⟩
  | .tbl t, s, s', m, h, hv => fun i => sat_mono t s s' (m i) h (hv i)

theorem le_refl : ∀ (t : Ty S) (s : Shp t), Shp.Le t s s
  | .base _, (s1, s2) => ⟨Nat.le_refl s1, Nat.le_refl s2⟩
  | .unit, _ | .bool, _ => trivial
  | .nat, s => Nat.le_refl s
  | .opt t, s | .tbl t, s => le_refl t s
  | .prod t u, (s1, s2) | .sum t u, (s1, s2) => ⟨le_refl t s1, le_refl u s2⟩
  | .list t, (s1, s2) => ⟨Nat.le_refl s1, le_refl t s2⟩

theorem le_max_left : ∀ (t : Ty S) (a b : Shp t), Shp.Le t a (Shp.max t a b)
  | .base _, (a1, a2), (b1, b2) => ⟨Nat.le_max_left a1 b1, Nat.le_max_left a2 b2⟩
  | .unit, _, _ | .bool, _, _ => trivial
  | .nat, a, b => Nat.le_max_left a b
  | .opt t, a, b | .tbl t, a, b => le_max_left t a b
  | .prod t u, (a1, a2), (b1, b2) | .sum t u, (a1, a2), (b1, b2) => ⟨le_max_left t a1 b1, le_max_left u a2 b2⟩
  | .list t, (a1, a2), (b1, b2) => ⟨Nat.le_max_left a1 b1, le_max_left t a2 b2⟩

theorem le_max_right : ∀ (t : Ty S) (a b : Shp t), Shp.Le t b (Shp.max t a b)
  | .base _, (a1, a2), (b1, b2) => ⟨Nat.le_max_right a1 b1, Nat.le_max_right a2 b2⟩
  | .unit, _, _ | .bool, _, _ => trivial
  | .nat, a, b => Nat.le_max_right a b
  | .opt t, a, b | .tbl t, a, b => le_max_right t a b
  | .prod t u, (a1, a2), (b1, b2) | .sum t u, (a1, a2), (b1, b2) => ⟨le_max_right t a1 b1, le_max_right u a2 b2⟩
  | .list t, (a1, a2), (b1, b2) => ⟨Nat.le_max_right a1 b1, le_max_right t a2 b2⟩

theorem sat_max_left (t : Ty S) (a b : Shp t) (v : t.denote) (h : Sat enc t a v) :
    Sat enc t (Shp.max t a b) v := sat_mono enc t _ _ v (le_max_left t a b) h

theorem sat_max_right (t : Ty S) (a b : Shp t) (v : t.denote) (h : Sat enc t b v) :
    Sat enc t (Shp.max t a b) v := sat_mono enc t _ _ v (le_max_right t a b) h

theorem valFitsW_of_sat (w : Nat) : ∀ (t : Ty S) (s : Shp t) (v : t.denote),
    Caps w t s → Sat enc t s v → ValFitsW w enc t v
  | .base _, _, _, hc, hv => Nat.lt_of_le_of_lt hv.2 hc
  | .unit, _, _, _, _ | .bool, _, _, _, _ | .opt _, _, none, _, _ => trivial
  | .nat, _, _, hc, hv => Nat.lt_of_le_of_lt hv hc
  | .opt t, s, some a, hc, hv => valFitsW_of_sat w t s a hc hv
  | .prod t u, _, _, hc, hv => ⟨valFitsW_of_sat w t _ _ hc.1 hv.1, valFitsW_of_sat w u _ _ hc.2 hv.2⟩
  | .sum t _, _, .inl a, hc, hv => valFitsW_of_sat w t _ a hc.1 hv
  | .sum _ u, _, .inr b, hc, hv => valFitsW_of_sat w u _ b hc.2 hv
  | .list t, _, _, hc, hv => ⟨Nat.lt_of_le_of_lt hv.1 hc.1, fun x hx => valFitsW_of_sat w t _ x hc.2 (hv.2 x hx)⟩
  | .tbl t, s, m, hc, hv => fun i _ => valFitsW_of_sat w t s (m i) hc (hv i)

theorem le_trans : ∀ (t : Ty S) (a b c : Shp t), Shp.Le t a b → Shp.Le t b c → Shp.Le t a c
  | .base _, _, _, _, h₁, h₂ => ⟨Nat.le_trans h₁.1 h₂.1, Nat.le_trans h₁.2 h₂.2⟩
  | .unit, _, _, _, _, _ | .bool, _, _, _, _, _ => trivial
  | .nat, _, _, _, h₁, h₂ => Nat.le_trans h₁ h₂
  | .opt t, a, b, c, h₁, h₂ | .tbl t, a, b, c, h₁, h₂ => le_trans t a b c h₁ h₂
  | .prod t u, _, _, _, h₁, h₂ | .sum t u, _, _, _, h₁, h₂ => ⟨le_trans t _ _ _ h₁.1 h₂.1, le_trans u _ _ _ h₁.2 h₂.2⟩
  | .list t, _, _, _, h₁, h₂ => ⟨Nat.le_trans h₁.1 h₂.1, le_trans t _ _ _ h₁.2 h₂.2⟩

theorem addMul_mono : ∀ (t : Ty S) (a d : Shp t) (j n : Nat), j ≤ n →
    Shp.Le t (Shp.addMul t a j d) (Shp.addMul t a n d)
  | .base _, (_, _), (d1, d2), _, _, h =>
      ⟨Nat.add_le_add_left (Nat.mul_le_mul_right d1 h) _, Nat.add_le_add_left (Nat.mul_le_mul_right d2 h) _⟩
  | .unit, _, _, _, _, _ | .bool, _, _, _, _, _ => trivial
  | .nat, _, d, _, _, h => Nat.add_le_add_left (Nat.mul_le_mul_right d h) _
  | .opt t, a, d, j, n, h | .tbl t, a, d, j, n, h => addMul_mono t a d j n h
  | .prod t u, (a1, a2), (d1, d2), j, n, h | .sum t u, (a1, a2), (d1, d2), j, n, h =>
      ⟨addMul_mono t a1 d1 j n h, addMul_mono u a2 d2 j n h⟩
  | .list t, (_, a2), (d1, d2), j, n, h =>
      ⟨Nat.add_le_add_left (Nat.mul_le_mul_right d1 h) _, addMul_mono t a2 d2 j n h⟩

theorem le_addMul : ∀ (t : Ty S) (a d : Shp t) (n : Nat), Shp.Le t a (Shp.addMul t a n d)
  | .base _, (a1, a2), (_, _), _ => ⟨Nat.le_add_right a1 _, Nat.le_add_right a2 _⟩
  | .unit, _, _, _ | .bool, _, _, _ => trivial
  | .nat, a, _, _ => Nat.le_add_right a _
  | .opt t, a, d, n | .tbl t, a, d, n => le_addMul t a d n
  | .prod t u, (a1, a2), (d1, d2), n | .sum t u, (a1, a2), (d1, d2), n =>
      ⟨le_addMul t a1 d1 n, le_addMul u a2 d2 n⟩
  | .list t, (a1, a2), (_, d2), n => ⟨Nat.le_add_right a1 _, le_addMul t a2 d2 n⟩

end ShapeLemmas

theorem foldr_idx {α β : Type} (P : Nat → β → Prop) (Q : α → Prop) (F : α → β → β) (m : Nat)
    (z : β) (h0 : P 0 z) (hs : ∀ j x b, j < m → Q x → P j b → P (j + 1) (F x b)) :
    ∀ ys : List α, (∀ y ∈ ys, Q y) → ys.length ≤ m → P ys.length (ys.foldr F z)
  | [], _, _ => h0
  | y :: ys, hq, hl => hs _ y _ hl (hq y List.mem_cons_self)
      (foldr_idx P Q F m z h0 hs ys (fun u hu => hq u (List.mem_cons_of_mem y hu)) (Nat.le_of_lt hl))

@[expose] def loopShp (u : Ty S) (B : Shp u → Shp u × Prop) (z : Shp u) (m : Nat) : Shp u :=
  Shp.addMul u (Shp.max u z (B z).1) m (Shp.sub u (B (Shp.max u z (B z).1)).1 (Shp.max u z (B z).1))

@[expose] def loopOk (u : Ty S) (B : Shp u → Shp u × Prop) (z : Shp u) (m : Nat) (C : Shp u → Prop) : Prop :=
  (C (Shp.max u z (B z).1) ∧ (B (Shp.max u z (B z).1)).2 ∧
      Shp.Le u (B (Shp.max u z (B z).1)).1 (Shp.max u z (B z).1)) ∨
    (C (loopShp u B z m) ∧ ∀ j, j < m →
      (B (Shp.addMul u (Shp.max u z (B z).1) j
        (Shp.sub u (B (Shp.max u z (B z).1)).1 (Shp.max u z (B z).1)))).2 ∧
      Shp.Le u (B (Shp.addMul u (Shp.max u z (B z).1) j
          (Shp.sub u (B (Shp.max u z (B z).1)).1 (Shp.max u z (B z).1)))).1
        (Shp.addMul u (Shp.max u z (B z).1) (j + 1)
          (Shp.sub u (B (Shp.max u z (B z).1)).1 (Shp.max u z (B z).1))))

theorem loop_family (u : Ty S) (B : Shp u → Shp u × Prop) (z : Shp u) (m : Nat)
    (C : Shp u → Prop) (h : loopOk u B z m C) :
    ∃ (sh : Nat → Shp u) (c : Shp u), Shp.Le u z (sh 0) ∧
      (∀ j, j < m → (B (sh j)).2 ∧ Shp.Le u (B (sh j)).1 (sh (j + 1))) ∧
      (∀ j, j ≤ m → Shp.Le u (sh j) (loopShp u B z m)) ∧ C c ∧ (∀ j, j ≤ m → Shp.Le u (sh j) c) := by
  let b0 := Shp.max u z (B z).1; let d := Shp.sub u (B b0).1 b0
  rcases h with ⟨hc, hb, hle⟩ | ⟨hc, hj⟩
  · exact ⟨fun _ => b0, b0, le_max_left u _ _, fun _ _ => ⟨hb, hle⟩,
      fun _ _ => le_addMul u _ _ _, hc, fun _ _ => le_refl u _⟩
  · exact ⟨fun j => Shp.addMul u b0 j d, loopShp u B z m,
      le_trans u _ _ _ (le_max_left u _ _) (le_addMul u _ _ _), hj,
      fun j hj' => addMul_mono u _ _ j m hj', hc, fun j hj' => addMul_mono u _ _ j m hj'⟩

/-! ## 2. Abstract environments -/

inductive AEnv : List (Ty S) → Type
  | nil : AEnv []
  | cons {Γ : List (Ty S)} {t : Ty S} : Shp t → AEnv Γ → AEnv (t :: Γ)

@[expose] def AEnv.get : {Γ : List (Ty S)} → {t : Ty S} → AEnv Γ → Var Γ t → Shp t
  | _, _, .cons s _, .zero => s
  | _, _, .cons _ ε, .succ v => ε.get v

@[simp] theorem AEnv.get_zero {Γ : List (Ty S)} {t : Ty S} (s : Shp t) (ε : AEnv Γ) :
    (AEnv.cons s ε).get .zero = s := rfl

@[simp] theorem AEnv.get_succ {Γ : List (Ty S)} {t u : Ty S} (s : Shp u) (ε : AEnv Γ)
    (v : Var Γ t) : (AEnv.cons s ε).get (.succ v) = ε.get v := rfl

@[expose] def EnvSat (enc : (b : S.Base) → S.den b → List Bool) :
    {Γ : List (Ty S)} → AEnv Γ → Env Γ → Prop
  | [], .nil, .nil => True
  | t :: _, .cons s ε, .cons v ρ => Sat enc t s v ∧ EnvSat enc ε ρ

theorem envSat_get (enc : (b : S.Base) → S.den b → List Bool) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (ε : AEnv Γ) (ρ : Env Γ) (v : Var Γ t), EnvSat enc ε ρ →
      Sat enc t (ε.get v) (ρ.get v)
  | _, _, .cons _ _, .cons _ _, .zero, h => h.1
  | _, _, .cons _ ε, .cons _ ρ, .succ v, h => envSat_get enc ε ρ v h.2

theorem envSat_cons (enc : (b : S.Base) → S.den b → List Bool) {Γ : List (Ty S)} {t : Ty S}
    {s : Shp t} {ε : AEnv Γ} {v : t.denote} {ρ : Env Γ} (hv : Sat enc t s v)
    (hρ : EnvSat enc ε ρ) : EnvSat enc (.cons s ε) (.cons v ρ) := ⟨hv, hρ⟩

/-! ## 3. Expression walker -/

section ExprWalk
variable {O : Ops S}

structure OpHooks (O : Ops S) where
  opShp : (o : O.Op) → Shp (O.dom o) → Shp (O.cod o)
  opIo : (o : O.Op) → Shp (O.dom o) → Nat

@[expose] def OpHooks.Sound (enc : (b : S.Base) → S.den b → List Bool) (H : OpHooks O) : Prop :=
  ∀ (o : O.Op) (s : Shp (O.dom o)) (x : (O.dom o).denote), Sat enc _ s x →
    Sat enc _ (H.opShp o s) (O.eval o x) ∧ O.ioW o x ≤ H.opIo o s

@[expose] def aExpr (w : Nat) (H : OpHooks O) :
    {Γ : List (Ty S)} → {t : Ty S} → AEnv Γ → Expr O Γ t → Shp t × Prop
  | _, _, ε, .var v => (ε.get v, True)
  | _, _, _, .unit | _, _, _, .bool _ => ((), True)
  | _, _, _, .nat n => ((show Shp .nat from n), Fits w n)
  | _, _, ε, .add a b => let ra := aExpr w H ε a; let rb := aExpr w H ε b
      ((show Shp .nat from (show Nat from ra.1) + (show Nat from rb.1)),
        ra.2 ∧ rb.2 ∧ Fits w ((show Nat from ra.1) + (show Nat from rb.1)))
  | _, _, ε, .sub a b => let ra := aExpr w H ε a; (ra.1, ra.2 ∧ (aExpr w H ε b).2)
  | _, _, ε, .mulK k a => let ra := aExpr w H ε a
      ((show Shp .nat from k * (show Nat from ra.1)), Fits w k ∧ ra.2 ∧ Fits w (k * (show Nat from ra.1)))
  | _, _, ε, .divK k a | _, _, ε, .modK k a => let ra := aExpr w H ε a; (ra.1, Fits w k ∧ ra.2)
  | _, _, ε, .lt a b | _, _, ε, .eqN a b | _, _, ε, .and a b => ((), (aExpr w H ε a).2 ∧ (aExpr w H ε b).2)
  | _, _, ε, .not a => ((), (aExpr w H ε a).2)
  | _, t, ε, .ite c a b => let ra := aExpr w H ε a; let rb := aExpr w H ε b
      (Shp.max t ra.1 rb.1, (aExpr w H ε c).2 ∧ ra.2 ∧ rb.2)
  | _, _, ε, .pair a b => let ra := aExpr w H ε a; let rb := aExpr w H ε b; ((ra.1, rb.1), ra.2 ∧ rb.2)
  | _, _, ε, .fst a => let ra := aExpr w H ε a; (ra.1.1, ra.2)
  | _, _, ε, .snd a => let ra := aExpr w H ε a; (ra.1.2, ra.2)
  | _, .sum _ u, ε, .inl a => let ra := aExpr w H ε a; ((ra.1, Shp.zero u), ra.2)
  | _, .sum t _, ε, .inr a => let ra := aExpr w H ε a; ((Shp.zero t, ra.1), ra.2)
  | _, .opt t, _, .none => (Shp.zero t, True)
  | _, _, ε, .some a => let ra := aExpr w H ε a; (ra.1, ra.2)
  | _, u, ε, .caseOpt (t := t) e n s => let re := aExpr w H ε e; let rn := aExpr w H ε n
      let rs := aExpr w H (.cons (show Shp t from re.1) ε) s; (Shp.max u rn.1 rs.1, re.2 ∧ rn.2 ∧ rs.2)
  | _, v, ε, .caseSum e l r => let re := aExpr w H ε e
      let rl := aExpr w H (.cons re.1.1 ε) l; let rr := aExpr w H (.cons re.1.2 ε) r
      (Shp.max v rl.1 rr.1, re.2 ∧ rl.2 ∧ rr.2)
  | _, _, ε, .letE e b => let re := aExpr w H ε e; let rb := aExpr w H (.cons re.1 ε) b; (rb.1, re.2 ∧ rb.2)
  | _, _, ε, .op o a => let ra := aExpr w H ε a
      (H.opShp o ra.1, ra.2 ∧ Caps w _ (H.opShp o ra.1) ∧ Fits w (opFitsK * w * (H.opIo o ra.1 + 1)))
  | _, .list t, _, .nil => ((0, Shp.zero t), True)
  | _, .list t, ε, .cons x l => let rx := aExpr w H ε x; let rl := aExpr w H ε l
      ((rl.1.1 + 1, Shp.max t rx.1 rl.1.2), rx.2 ∧ rl.2 ∧ Fits w (rl.1.1 + 1))
  | _, _, ε, .len l => let rl := aExpr w H ε l; ((show Shp .nat from rl.1.1), rl.2)
  | _, _, ε, .take n l => let rn := aExpr w H ε n; let rl := aExpr w H ε l
      ((min (show Nat from rn.1) rl.1.1, rl.1.2), rn.2 ∧ rl.2)
  | _, .list t, ε, .appendL K a b => let ra := aExpr w H ε a; let rb := aExpr w H ε b
      ((min K (ra.1.1 + rb.1.1), Shp.max t ra.1.2 rb.1.2), Fits w K ∧ ra.2 ∧ rb.2)
  | _, _, ε, .findB K l p => let rl := aExpr w H ε l; (rl.1.2, Fits w K ∧ rl.2 ∧ (aExpr w H (.cons rl.1.2 ε) p).2)
  | _, _, ε, .anyB K l p => let rl := aExpr w H ε l; ((), Fits w K ∧ rl.2 ∧ (aExpr w H (.cons rl.1.2 ε) p).2)
  | _, _, ε, .mapB K l f => let rl := aExpr w H ε l; let rf := aExpr w H (.cons rl.1.2 ε) f
      ((min K rl.1.1, rf.1), Fits w K ∧ rl.2 ∧ rf.2)
  | _, u, ε, .foldrB K l z f => let rl := aExpr w H ε l; let rz := aExpr w H ε z
      let B := fun s => aExpr w H (.cons rl.1.2 (.cons s ε)) f
      (loopShp u B rz.1 (min K rl.1.1), Fits w K ∧ rl.2 ∧ rz.2 ∧ loopOk u B rz.1 (min K rl.1.1) (fun _ => True))
  | _, _, ε, .tconst a => let ra := aExpr w H ε a; (ra.1, ra.2)
  | _, _, ε, .tget m i => let rm := aExpr w H ε m; (rm.1, rm.2 ∧ (aExpr w H ε i).2)
  | _, .tbl t, ε, .tset m i a => let rm := aExpr w H ε m; let ra := aExpr w H ε a
      (Shp.max t rm.1 ra.1, rm.2 ∧ (aExpr w H ε i).2 ∧ ra.2)

theorem aExpr_sound (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (H : OpHooks O) (hH : H.Sound enc) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ε : AEnv Γ) (ρ : Env Γ), EnvSat enc ε ρ →
      (aExpr w H ε e).2 → exprFitsW w enc e ρ ∧ Sat enc t (aExpr w H ε e).1 (e.eval ρ) := by
  let ec := @envSat_cons S enc; let sm := sat_mono enc
  let sl := sat_max_left enc; let sr := sat_max_right enc
  intro Γ t e; induction e <;> intro ε ρ hρ hok
  case var v => exact ⟨trivial, envSat_get enc ε ρ v hρ⟩
  case unit | bool _ | none => exact ⟨trivial, trivial⟩
  case nat n => exact ⟨hok, Nat.le_refl n⟩
  case add _ _ iha ihb =>
    obtain ⟨fa, sa⟩ := iha ε ρ hρ hok.1; obtain ⟨fb, sb⟩ := ihb ε ρ hρ hok.2.1
    exact ⟨⟨fa, fb, Nat.lt_of_le_of_lt (Nat.add_le_add sa sb) hok.2.2⟩, Nat.add_le_add sa sb⟩
  case sub _ _ iha ihb =>
    obtain ⟨fa, sa⟩ := iha ε ρ hρ hok.1; obtain ⟨fb, _⟩ := ihb ε ρ hρ hok.2
    exact ⟨⟨fa, fb⟩, Nat.le_trans (Nat.sub_le _ _) sa⟩
  case mulK k _ iha =>
    obtain ⟨fa, sa⟩ := iha ε ρ hρ hok.2.1
    exact ⟨⟨hok.1, fa, Nat.lt_of_le_of_lt (Nat.mul_le_mul_left k sa) hok.2.2⟩, Nat.mul_le_mul_left k sa⟩
  case divK _ _ iha =>
    obtain ⟨fa, sa⟩ := iha ε ρ hρ hok.2; exact ⟨⟨hok.1, fa⟩, Nat.le_trans (Nat.div_le_self _ _) sa⟩
  case modK _ _ iha =>
    obtain ⟨fa, sa⟩ := iha ε ρ hρ hok.2; exact ⟨⟨hok.1, fa⟩, Nat.le_trans (Nat.mod_le _ _) sa⟩
  case lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb =>
    exact ⟨⟨(iha ε ρ hρ hok.1).1, (ihb ε ρ hρ hok.2).1⟩, trivial⟩
  case not _ iha => exact ⟨(iha ε ρ hρ hok).1, trivial⟩
  case ite _ _ _ ihc iha ihb =>
    obtain ⟨fc, _⟩ := ihc ε ρ hρ hok.1; obtain ⟨fa, sa⟩ := iha ε ρ hρ hok.2.1
    obtain ⟨fb, sb⟩ := ihb ε ρ hρ hok.2.2
    refine ⟨⟨fc, by split <;> assumption⟩, ?_⟩
    simp only [Expr.eval]; split <;> [exact sl _ _ _ _ sa; exact sr _ _ _ _ sb]
  case pair _ _ iha ihb =>
    obtain ⟨fa, sa⟩ := iha ε ρ hρ hok.1; obtain ⟨fb, sb⟩ := ihb ε ρ hρ hok.2; exact ⟨⟨fa, fb⟩, sa, sb⟩
  case fst _ iha => let ⟨fa, sa⟩ := iha ε ρ hρ hok; exact ⟨fa, sa.1⟩
  case snd _ iha => let ⟨fa, sa⟩ := iha ε ρ hρ hok; exact ⟨fa, sa.2⟩
  case inl _ iha | inr _ iha | some _ iha => exact iha ε ρ hρ hok
  case caseOpt e _ _ ihe ihn ihs =>
    obtain ⟨fe, se⟩ := ihe ε ρ hρ hok.1
    refine ⟨⟨fe, ?_⟩, ?_⟩ <;> (try simp only [Expr.eval]) <;> rcases hx : e.eval ρ with _ | x
    · exact (ihn ε ρ hρ hok.2.1).1
    · rw [hx] at se; exact (ihs (.cons _ ε) (.cons x ρ) (ec se hρ) hok.2.2).1
    · exact sl _ _ _ _ (ihn ε ρ hρ hok.2.1).2
    · rw [hx] at se; exact sr _ _ _ _ (ihs (.cons _ ε) (.cons x ρ) (ec se hρ) hok.2.2).2
  case caseSum e _ _ ihe ihl ihr =>
    obtain ⟨fe, se⟩ := ihe ε ρ hρ hok.1
    refine ⟨⟨fe, ?_⟩, ?_⟩ <;> (try simp only [Expr.eval]) <;> rcases hx : e.eval ρ with x | x <;> rw [hx] at se
    · exact (ihl (.cons _ ε) (.cons x ρ) (ec se hρ) hok.2.1).1
    · exact (ihr (.cons _ ε) (.cons x ρ) (ec se hρ) hok.2.2).1
    · exact sl _ _ _ _ (ihl (.cons _ ε) (.cons x ρ) (ec se hρ) hok.2.1).2
    · exact sr _ _ _ _ (ihr (.cons _ ε) (.cons x ρ) (ec se hρ) hok.2.2).2
  case letE _ _ ihe ihb =>
    obtain ⟨fe, se⟩ := ihe ε ρ hρ hok.1
    obtain ⟨fb, sb⟩ := ihb (.cons _ ε) (.cons _ ρ) (ec se hρ) hok.2; exact ⟨⟨fe, fb⟩, sb⟩
  case op o _ iha =>
    obtain ⟨fa, sa⟩ := iha ε ρ hρ hok.1; obtain ⟨so, hio⟩ := hH o _ _ sa
    exact ⟨⟨fa, valFitsW_of_sat enc w _ _ _ hok.2.1 so,
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.add_le_add_right hio 1)) hok.2.2⟩, so⟩
  case nil => exact ⟨trivial, Nat.zero_le _, fun _ h => absurd h List.not_mem_nil⟩
  case cons _ _ ihx ihl =>
    obtain ⟨fx, sx⟩ := ihx ε ρ hρ hok.1; obtain ⟨fl, sl'⟩ := ihl ε ρ hρ hok.2.1
    exact ⟨⟨fx, fl, Nat.lt_of_le_of_lt (Nat.add_le_add_right sl'.1 1) hok.2.2⟩, Nat.add_le_add_right sl'.1 1,
      fun y hy => (List.mem_cons.1 hy).elim (fun h => h ▸ sl _ _ _ _ sx) (fun hy => sr _ _ _ _ (sl'.2 y hy))⟩
  case len _ ihl => let ⟨fl, sl'⟩ := ihl ε ρ hρ hok; exact ⟨fl, sl'.1⟩
  case take _ _ ihn ihl =>
    obtain ⟨fn, sn⟩ := ihn ε ρ hρ hok.1; obtain ⟨fl, sl'⟩ := ihl ε ρ hρ hok.2
    exact ⟨⟨fn, fl⟩, by simp only [Expr.eval, List.length_take]; exact min_le_min sn sl'.1,
      fun y hy => sl'.2 y (List.mem_of_mem_take hy)⟩
  case appendL K _ _ iha ihb =>
    obtain ⟨fa, sa⟩ := iha ε ρ hρ hok.2.1; obtain ⟨fb, sb⟩ := ihb ε ρ hρ hok.2.2
    exact ⟨⟨hok.1, fa, fb⟩, by simp only [Expr.eval, List.length_take, List.length_append]; exact min_le_min le_rfl (Nat.add_le_add sa.1 sb.1),
      fun y hy => (List.mem_append.1 (List.mem_of_mem_take hy)).elim
        (fun h => sl _ _ _ _ (sa.2 y h)) (fun h => sr _ _ _ _ (sb.2 y h))⟩
  case findB K l p ihl ihp =>
    obtain ⟨fl, sl'⟩ := ihl ε ρ hρ hok.2.1
    refine ⟨⟨hok.1, fl, fun x hx => (ihp (.cons _ ε) (.cons x ρ) (ec (sl'.2 x (List.mem_of_mem_take hx)) hρ) hok.2.2).1⟩, ?_⟩
    simp only [Expr.eval]; rcases hf : ((l.eval ρ).take K).find? (fun x => p.eval (.cons x ρ)) with _ | v
    · trivial
    · exact sl'.2 v (List.mem_of_mem_take (List.mem_of_find?_eq_some hf))
  case anyB _ _ _ ihl ihp =>
    obtain ⟨fl, sl'⟩ := ihl ε ρ hρ hok.2.1
    exact ⟨⟨hok.1, fl, fun x hx => (ihp (.cons _ ε) (.cons x ρ) (ec (sl'.2 x (List.mem_of_mem_take hx)) hρ) hok.2.2).1⟩, trivial⟩
  case mapB K l _ ihl ihf =>
    obtain ⟨fl, sl'⟩ := ihl ε ρ hρ hok.2.1
    have hf := fun x (hx : x ∈ (l.eval ρ).take K) => ihf (.cons _ ε) (.cons x ρ) (ec (sl'.2 x (List.mem_of_mem_take hx)) hρ) hok.2.2
    refine ⟨⟨hok.1, fl, fun x hx => (hf x hx).1⟩, by simp only [Expr.eval, List.length_map, List.length_take]; exact min_le_min le_rfl sl'.1,
      fun y hy => by simp only [Expr.eval, List.mem_map] at hy; obtain ⟨x, hx, rfl⟩ := hy; exact (hf x hx).2⟩
  case foldrB K l z f ihl ihz ihf =>
    obtain ⟨fl, sl'⟩ := ihl ε ρ hρ hok.2.1; obtain ⟨fz, sz⟩ := ihz ε ρ hρ hok.2.2.1
    obtain ⟨sh, _, h0, hb, hout, _, _⟩ := loop_family _ _ _ _ _ hok.2.2.2
    have hstep : ∀ j x acc, j < min K (aExpr w H ε l).1.1 → x ∈ (l.eval ρ).take K → Sat enc _ (sh j) acc →
        exprFitsW w enc f (.cons x (.cons acc ρ)) ∧ Sat enc _ (sh (j + 1)) (f.eval (.cons x (.cons acc ρ))) :=
      fun j x acc hj hx hacc =>
        let ⟨ff, sf⟩ := ihf (.cons _ (.cons _ ε)) (.cons x (.cons acc ρ))
          (ec (sl'.2 x (List.mem_of_mem_take hx)) (ec hacc hρ)) (hb j hj).1
        ⟨ff, sm _ _ _ _ (hb j hj).2 sf⟩
    have hfold := foldr_idx (fun j b => Sat enc _ (sh j) b) (fun x => x ∈ (l.eval ρ).take K)
      (fun y acc => f.eval (.cons y (.cons acc ρ))) (min K (aExpr w H ε l).1.1) (z.eval ρ)
      (sm _ _ _ _ h0 sz) (fun j x b hj hx hb' => (hstep j x b hj hx hb').2)
    have hlen : ((l.eval ρ).take K).length ≤ min K (aExpr w H ε l).1.1 := by rw [List.length_take]; exact min_le_min le_rfl sl'.1
    refine ⟨⟨hok.1, fl, fz, fun j x hx => ?_⟩, sm _ _ _ _ (hout _ hlen) (hfold _ (fun _ hy => hy) hlen)⟩
    have hjl : j < ((l.eval ρ).take K).length := by by_contra h; rw [List.getElem?_eq_none (by omega)] at hx; cases hx
    have hdl : (((l.eval ρ).take K).drop (j + 1)).length < min K (aExpr w H ε l).1.1 := by rw [List.length_drop]; omega
    exact (hstep _ x _ hdl (List.mem_of_getElem? hx) (hfold _ (fun _ hy => List.mem_of_mem_drop hy) (Nat.le_of_lt hdl))).1
  case tconst _ iha => let ⟨fa, sa⟩ := iha ε ρ hρ hok; exact ⟨fa, fun _ => sa⟩
  case tget _ _ ihm ihi => let ⟨fm, sm'⟩ := ihm ε ρ hρ hok.1; exact ⟨⟨fm, (ihi ε ρ hρ hok.2).1⟩, sm' _⟩
  case tset _ _ _ ihm ihi iha =>
    obtain ⟨fm, sm'⟩ := ihm ε ρ hρ hok.1; obtain ⟨fa, sa⟩ := iha ε ρ hρ hok.2.2
    refine ⟨⟨fm, (ihi ε ρ hρ hok.2.1).1, fa⟩, fun j => ?_⟩
    simp only [Expr.eval]; split <;> [exact sr _ _ _ _ sa; exact sl _ _ _ _ (sm' j)]

end ExprWalk

/-! ## 4. Computation walker -/

section CompWalk
variable {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

structure IfHooks (I : Iface S T) where
  smpShp : (s : I.smp.Samp) → Shp (I.smp.sDom s) → Shp (I.smp.sTy s)
  ansShp : (g : I.Tag) → Shp (I.dom g) → Shp (I.cod g)

@[expose] def IfHooks.SmpSound (enc : (b : S.Base) → S.den b → List Bool) (G : IfHooks I) : Prop :=
  ∀ (s : I.smp.Samp) (sx : Shp (I.smp.sDom s)) (x : (I.smp.sDom s).denote), Sat enc _ sx x →
    ∀ y ∈ support (I.smp.samp s x), Sat enc _ (G.smpShp s sx) y

@[expose] def IfHooks.AnsSound (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I) (G : IfHooks I) : Prop :=
  ∀ (g : I.Tag) (sx : Shp (I.dom g)) (x : (I.dom g).denote) (y : (I.cod g).denote),
    Sat enc _ sx x → A g x y → Sat enc _ (G.ansShp g sx) y

@[expose] def aComp (w : Nat) (H : OpHooks O) (G : IfHooks I) :
    {Γ : List (Ty S)} → {t : Ty S} → AEnv Γ → Comp O I Γ t → Shp t × Prop
  | _, _, ε, .ret e => aExpr w H ε e
  | _, _, ε, .bind c k => let rc := aComp w H G ε c; let rk := aComp w H G (.cons rc.1 ε) k
      (rk.1, rc.2 ∧ Caps w _ rc.1 ∧ rk.2)
  | _, t, ε, .ite b c d => let rc := aComp w H G ε c; let rd := aComp w H G ε d
      (Shp.max t rc.1 rd.1, (aExpr w H ε b).2 ∧ rc.2 ∧ rd.2)
  | _, u, ε, .caseOpt (t := t) e n s => let re := aExpr w H ε e; let rn := aComp w H G ε n
      let rs := aComp w H G (.cons (show Shp t from re.1) ε) s; (Shp.max u rn.1 rs.1, re.2 ∧ rn.2 ∧ rs.2)
  | _, v, ε, .caseSum e l r => let re := aExpr w H ε e
      let rl := aComp w H G (.cons re.1.1 ε) l; let rr := aComp w H G (.cons re.1.2 ε) r
      (Shp.max v rl.1 rr.1, re.2 ∧ rl.2 ∧ rr.2)
  | _, _, ε, .sample s e => let re := aExpr w H ε e; (G.smpShp s re.1, re.2 ∧ Caps w _ (G.smpShp s re.1))
  | _, _, ε, .query g e => let re := aExpr w H ε e; (G.ansShp g re.1, re.2 ∧ Caps w _ (G.ansShp g re.1))
  | _, t, ε, .iter n e body => let re := aExpr w H ε e; let B := fun s => aComp w H G (.cons s ε) body
      (loopShp t B re.1 n, Fits w n ∧ re.2 ∧ loopOk t B re.1 n (Caps w t))
  | _, _, ε, .findM K l p => let rl := aExpr w H ε l; (rl.1.2, Fits w K ∧ rl.2 ∧ (aComp w H G (.cons rl.1.2 ε) p).2)
  | _, _, ε, .anyM K l p => let rl := aExpr w H ε l; ((), Fits w K ∧ rl.2 ∧ (aComp w H G (.cons rl.1.2 ε) p).2)
  | _, _, ε, .mapM K l f => let rl := aExpr w H ε l; let rf := aComp w H G (.cons rl.1.2 ε) f
      ((min K rl.1.1, rf.1), Fits w K ∧ rl.2 ∧ rf.2)
  | _, _, ε, .consumeFirstM (t := t) K l p mk => let rl := aExpr w H ε l; let rmk := aExpr w H (.cons rl.1.2 ε) mk
      (((), (min K rl.1.1, Shp.max t rl.1.2 rmk.1)), Fits w K ∧ rl.2 ∧ (aComp w H G (.cons rl.1.2 ε) p).2 ∧ rmk.2)
  | _, u, ε, .foldM K l z f => let rl := aExpr w H ε l; let rz := aExpr w H ε z
      let B := fun s => aComp w H G (.cons rl.1.2 (.cons s ε)) f
      (loopShp u B rz.1 (min K rl.1.1), Fits w K ∧ rl.2 ∧ rz.2 ∧ loopOk u B rz.1 (min K rl.1.1) (Caps w u))

theorem aComp_sound (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (A : AnsPred I)
    (H : OpHooks O) (G : IfHooks I) (hH : H.Sound enc) (hS : G.SmpSound enc) (hA : G.AnsSound enc A) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (ε : AEnv Γ) (ρ : Env Γ),
      EnvSat enc ε ρ → (aComp w H G ε c).2 →
        compFitsW w enc A c ρ ∧ ∀ y ∈ gsupp I A (wireEval c ρ), Sat enc t (aComp w H G ε c).1 y := by
  let ae := @aExpr_sound S O w enc H hH; let ec := @envSat_cons S enc; let sm := sat_mono enc
  let sl := sat_max_left enc; let sr := sat_max_right enc; let vf := valFitsW_of_sat enc w
  intro Γ t c; induction c <;> intro ε ρ hρ hok
  case ret e => obtain ⟨fe, se⟩ := ae e ε ρ hρ hok; exact ⟨fe, fun _ hy => (mem_gsupp_pure hy) ▸ se⟩
  case bind c _ ihc ihk =>
    obtain ⟨fc, sc⟩ := ihc ε ρ hρ hok.1
    have hk := fun x (hx : x ∈ gsupp I A (wireEval c ρ)) => ihk _ _ (ec (sc x hx) hρ) hok.2.2
    exact ⟨⟨fc, fun x hx => ⟨vf _ _ _ hok.2.1 (sc x hx), (hk x hx).1⟩⟩,
      fun y hy => let ⟨x, hx, hy⟩ := mem_gsupp_bind hy; (hk x hx).2 y hy⟩
  case ite b _ _ ihc ihd =>
    obtain ⟨fb, _⟩ := ae b ε ρ hρ hok.1; obtain ⟨fc, sc⟩ := ihc ε ρ hρ hok.2.1
    obtain ⟨fd, sd⟩ := ihd ε ρ hρ hok.2.2
    refine ⟨⟨fb, by split <;> assumption⟩, fun y hy => ?_⟩
    simp only [wireEval] at hy; split at hy <;> [exact sl _ _ _ _ (sc y hy); exact sr _ _ _ _ (sd y hy)]
  case caseOpt e _ _ ihn ihs =>
    obtain ⟨fe, se⟩ := ae e ε ρ hρ hok.1; refine ⟨⟨fe, ?_⟩, fun y hy => ?_⟩
    · rcases hx : e.eval ρ with _ | x
      · exact (ihn ε ρ hρ hok.2.1).1
      · rw [hx] at se; exact (ihs (.cons _ ε) (.cons x ρ) (ec se hρ) hok.2.2).1
    · simp only [wireEval] at hy; rcases hx : e.eval ρ with _ | x
      · rw [hx] at hy; exact sl _ _ _ _ ((ihn ε ρ hρ hok.2.1).2 y hy)
      · rw [hx] at se hy; exact sr _ _ _ _ ((ihs (.cons _ ε) (.cons x ρ) (ec se hρ) hok.2.2).2 y hy)
  case caseSum e _ _ ihl ihr =>
    obtain ⟨fe, se⟩ := ae e ε ρ hρ hok.1; refine ⟨⟨fe, ?_⟩, fun y hy => ?_⟩
    · rcases hx : e.eval ρ with x | x <;> rw [hx] at se
      · exact (ihl (.cons _ ε) (.cons x ρ) (ec se hρ) hok.2.1).1
      · exact (ihr (.cons _ ε) (.cons x ρ) (ec se hρ) hok.2.2).1
    · simp only [wireEval] at hy; rcases hx : e.eval ρ with x | x <;> rw [hx] at se hy
      · exact sl _ _ _ _ ((ihl (.cons _ ε) (.cons x ρ) (ec se hρ) hok.2.1).2 y hy)
      · exact sr _ _ _ _ ((ihr (.cons _ ε) (.cons x ρ) (ec se hρ) hok.2.2).2 y hy)
  case sample s e =>
    obtain ⟨fe, se⟩ := ae e ε ρ hρ hok.1
    exact ⟨⟨fe, fun x hx => vf _ _ _ hok.2 (hS s _ _ se x hx)⟩, fun y hy => hS s _ _ se y (gsupp_coins_subset A _ hy)⟩
  case query g e =>
    obtain ⟨fe, se⟩ := ae e ε ρ hρ hok.1
    exact ⟨⟨fe, fun y hy => vf _ _ _ hok.2 (hA g _ _ y se hy)⟩, fun y hy => hA g _ _ y se (gsupp_query_inr_subset A g _ hy)⟩
  case iter n e body ihb =>
    obtain ⟨fe, se⟩ := ae e ε ρ hρ hok.2.1
    obtain ⟨sh, c, h0, hb, hout, hc, hcl⟩ := loop_family _ _ _ _ _ hok.2.2
    have hstep := fun j a (hj : j < n) ha =>
      let ⟨fb, sb⟩ := ihb (.cons (sh j) ε) (.cons a ρ) (ec ha hρ) (hb j hj).1
      And.intro fb fun y hy => sm _ _ _ _ (hb j hj).2 (sb y hy)
    have hinv : ∀ j ≤ n, ∀ y ∈ gsupp I A (iterM (fun a => wireEval body (.cons a ρ)) j (e.eval ρ)), Sat enc _ (sh j) y :=
      fun j hj y hy => by
        have := GsuppFits.gsupp_iterM_fits A (fun B a => B ≤ n → Sat enc _ (sh B) a) 1
          (fun a => wireEval body (.cons a ρ))
          (fun B a ha y hy hB => (hstep B a (by omega) (ha (by omega))).2 y hy) j 0 (e.eval ρ)
          (fun _ => sm _ _ _ _ h0 se) y hy
        simpa using this (by simpa using hj)
    exact ⟨⟨hok.1, fe, fun j hj a ha => have hsa := hinv j (Nat.le_of_lt hj) a ha
        ⟨vf _ _ _ hc (sm _ _ _ _ (hcl j (Nat.le_of_lt hj)) hsa), (hstep j a hj hsa).1⟩⟩,
      fun y hy => sm _ _ _ _ (hout n le_rfl) (hinv n le_rfl y hy)⟩
  case findM K l _ ihp =>
    obtain ⟨fl, sl'⟩ := ae l ε ρ hρ hok.2.1
    refine ⟨⟨hok.1, fl, fun x hx => (ihp (.cons _ ε) (.cons x ρ) (ec (sl'.2 x (List.mem_of_mem_take hx)) hρ) hok.2.2).1⟩, fun y hy => ?_⟩
    simp only [wireEval] at hy; rcases y with _ | v
    · trivial
    · exact sl'.2 v (List.mem_of_mem_take (GsuppFits.gsupp_findML_mem A _ _ v hy))
  case anyM _ _ _ ihp =>
    obtain ⟨fl, sl'⟩ := ae _ ε ρ hρ hok.2.1
    exact ⟨⟨hok.1, fl, fun x hx => (ihp (.cons _ ε) (.cons x ρ) (ec (sl'.2 x (List.mem_of_mem_take hx)) hρ) hok.2.2).1⟩, fun _ _ => trivial⟩
  case mapM K l _ ihf =>
    obtain ⟨fl, sl'⟩ := ae l ε ρ hρ hok.2.1
    have hf := fun x (hx : x ∈ (l.eval ρ).take K) => ihf (.cons _ ε) (.cons x ρ) (ec (sl'.2 x (List.mem_of_mem_take hx)) hρ) hok.2.2
    refine ⟨⟨hok.1, fl, fun x hx => (hf x hx).1⟩, fun y hy => ?_⟩
    simp only [wireEval] at hy; obtain ⟨hlen, hm⟩ := GsuppFits.gsupp_mapML_mem A _ _ y hy
    exact ⟨by rw [hlen, List.length_take]; exact min_le_min le_rfl sl'.1, fun z hz => let ⟨x, hx, hz⟩ := hm z hz; (hf x hx).2 z hz⟩
  case consumeFirstM K l _ mk ihp =>
    obtain ⟨fl, sl'⟩ := ae l ε ρ hρ hok.2.1
    have hmk := fun x (hx : x ∈ (l.eval ρ).take K) => ae mk (.cons _ ε) (.cons x ρ) (ec (sl'.2 x (List.mem_of_mem_take hx)) hρ) hok.2.2.2
    refine ⟨⟨hok.1, fl, fun x hx => ⟨(ihp (.cons _ ε) (.cons x ρ) (ec (sl'.2 x (List.mem_of_mem_take hx)) hρ) hok.2.2.1).1, (hmk x hx).1⟩⟩, fun y hy => ?_⟩
    simp only [wireEval] at hy; obtain ⟨hlen, hm⟩ := GsuppFits.gsupp_consumeFirstML_mem A _ _ _ y hy
    exact ⟨trivial, by rw [hlen, List.length_take]; exact min_le_min le_rfl sl'.1,
      fun z hz => let ⟨x, hx, h⟩ := hm z hz; h.elim (fun h => h ▸ sl _ _ _ _ (sl'.2 _ (List.mem_of_mem_take hx)))
        (fun h => h ▸ sr _ _ _ _ (hmk x hx).2)⟩
  case foldM K l z f ihf =>
    obtain ⟨fl, sl'⟩ := ae l ε ρ hρ hok.2.1; obtain ⟨fz, sz⟩ := ae z ε ρ hρ hok.2.2.1
    obtain ⟨sh, c, h0, hb, hout, hc, hcl⟩ := loop_family _ _ _ _ _ hok.2.2.2
    have hstep := fun j x acc (hj : j < min K (aExpr w H ε l).1.1) hx hacc =>
      let ⟨ff, sf⟩ := ihf (.cons _ (.cons (sh j) ε)) (.cons x (.cons acc ρ)) (ec hx (ec hacc hρ)) (hb j hj).1
      And.intro ff fun y hy => sm _ _ _ _ (hb j hj).2 (sf y hy)
    have hinv : ∀ xs, (∀ x ∈ xs, Sat enc _ (aExpr w H ε l).1.2 x) → xs.length ≤ min K (aExpr w H ε l).1.1 →
        ∀ y ∈ gsupp I A (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ))) (z.eval ρ) xs), Sat enc _ (sh xs.length) y :=
      fun xs hxs hl' y hy => by
        have := GsuppFits.gsupp_foldML_fits A (fun B b => B ≤ min K (aExpr w H ε l).1.1 → Sat enc _ (sh B) b)
          (fun x => Sat enc _ (aExpr w H ε l).1.2 x) 1 (fun x acc => wireEval f (.cons x (.cons acc ρ)))
          (fun B x b hx hb' b' hb'' hB => (hstep B x b (by omega) hx (hb' (by omega))).2 b' hb'')
          xs 0 (z.eval ρ) hxs (fun _ => sm _ _ _ _ h0 sz) y hy
        simpa using this (by simpa using hl')
    have hsl : ∀ j, ∀ u ∈ (l.eval ρ).take j, Sat enc _ (aExpr w H ε l).1.2 u := fun _ u hu => sl'.2 u (List.mem_of_mem_take hu)
    refine ⟨⟨hok.1, fl, fz, fun j hj x hx acc hacc => ?_⟩, fun y hy => ?_⟩
    · have hjl : j < (l.eval ρ).length := by by_contra h; rw [List.getElem?_eq_none (by omega)] at hx; cases hx
      have hjm : j < min K (aExpr w H ε l).1.1 := by
        have : (l.eval ρ).length ≤ (aExpr w H ε l).1.1 := sl'.1; omega
      have hsa := hinv _ (hsl j) (by rw [List.length_take]; omega) acc hacc
      rw [List.length_take, Nat.min_eq_left (by omega)] at hsa
      exact ⟨vf _ _ _ hc (sm _ _ _ _ (hcl j (Nat.le_of_lt hjm)) hsa), (hstep j x acc hjm (sl'.2 x (List.mem_of_getElem? hx)) hsa).1⟩
    · simp only [wireEval] at hy
      have hlen : ((l.eval ρ).take K).length ≤ min K (aExpr w H ε l).1.1 := by rw [List.length_take]; exact min_le_min le_rfl sl'.1
      exact sm _ _ _ _ (hout _ hlen) (hinv _ (hsl K) hlen y hy)

end CompWalk

end Computational.Proofs.WordRAM.Compile.NatRange
