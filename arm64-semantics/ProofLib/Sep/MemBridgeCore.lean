/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.IPM.Core
public import ProofLib.Logic.SepPropCore
public import ProofLib.Logic.WorldCore
public import ProofLib.Sep.Tree
public import ProofLib.Sep.SpatialPlanner

/-!
# Architecture-Neutral Spatial Reflection, Carving, & Coalescing Bridge (`ProofLib.Sep.MemBridgeCore`)

- **Layer / Role**: Untrusted verification infrastructure (`Role::Proof`, zero ISA-specific imports).
- **Purpose**: Bridges `[AtomSep.IPM.IpmLogic Prop_]` carriers to `SepAlgebra`, `SpatialAlgebra`,
  balanced reflection trees (`SepTreeFor`), list-based `sepBigG` combinators, and contiguous byte
  memory (`ptsTo` / `ptsToUninit`) splitting, carving, re-merging, coalescing, persisting, and
  uninitialized reclamation combinators.
-/

public section

set_option autoImplicit false

namespace AtomSep

open AtomSep.IPM

/-! ## 1. `IpmLogic` → `SepAlgebra` / `SpatialAlgebra` & `SepTreeFor` Bridges -/

/-- Architecture-neutral binary spatial reflection tree over any separation-logic carrier `Prop_`. -/
abbrev SepTreeFor (Prop_ : Type) := PolySepTree Prop_

/-- Interpret a `SepTreeFor Prop_` as a `Prop_` assertion in any `[IpmLogic Prop_]`. -/
@[expose] def sepTreeEvalG {Prop_ : Type} [L : IpmLogic Prop_] : SepTreeFor Prop_ → Prop_
  | .empty => L.emp
  | .leaf P => P
  | .node l r => L.sepConj (sepTreeEvalG l) (sepTreeEvalG r)

/-- Canonical `SepAlgebra` derived from any `[IpmLogic Prop_]` carrier. -/
@[expose, reducible] def sepAlgebraOfIpm (Prop_ : Type) [L : IpmLogic Prop_] : SepAlgebra where
  Prop_ := Prop_
  Entails := L.Entails
  emp := L.emp
  pure := L.pure
  sepConj := L.sepConj
  bupd := L.bupd
  Persistent := L.Persistent
  entails_refl := L.entails_refl
  entails_trans := L.entails_trans
  entails_antisymm := L.entails_antisymm
  sepConj_assoc := L.sepConj_assoc
  sepConj_comm := L.sepConj_comm
  emp_sepConj := L.emp_sepConj
  sepConj_mono := L.sepConj_mono
  sepConj_elim_left := L.sepConj_elim_left
  pure_true := L.pure_true
  pure_false_elim := fun _ _ => L.pure_sepConj_elim_left False.elim
  pure_sepConj_elim_left := L.pure_sepConj_elim_left
  pure_sepConj_intro_left := L.pure_sepConj_intro_left
  pers_dup_left := fun C P hC => pers_dup_leftG C P hC
  bupd_intro := L.bupd_intro
  bupd_mono := L.bupd_mono
  bupd_idemp := L.bupd_idemp
  bupd_frame_r := L.bupd_frame_r

/-- Canonical `SpatialAlgebra` derived from any `[IpmLogic Prop_]` with `L.vaLimit ≤ 2 ^ 63`. -/
@[expose, reducible] def spatialAlgebraOfIpm (Prop_ : Type) [L : IpmLogic Prop_]
    (hva : L.vaLimit ≤ 2 ^ 63) : SpatialAlgebra where
  sep := sepAlgebraOfIpm Prop_
  ptsTo := L.ptsTo
  ptsToUninit := L.ptsToUninit
  vaLimit := L.vaLimit
  vaLimit_le := hva
  ptsTo_append := L.ptsTo_append
  ptsTo_length_le := L.ptsTo_length_le
  ptsTo_va_bound := L.ptsTo_va_bound
  ptsToUninit_add := L.ptsToUninit_add
  ptsToUninit_length_le := L.ptsToUninit_length_le
  ptsToUninit_va_bound := L.ptsToUninit_va_bound
  ptsTo_uninit_of_full := L.ptsTo_uninit_of_full
  ptsTo_persist := L.ptsTo_persist

section GenericMemBridge

variable {Prop_ : Type} [L : IpmLogic Prop_]

theorem sepTreeEvalG_eq_polyEval (t : SepTreeFor Prop_) :
    sepTreeEvalG (L := L) t = PolySepTree.eval (sepAlgebraOfIpm Prop_) t := by
  induction t with
  | empty => rfl
  | leaf _ => rfl
  | node l r ihl ihr =>
    dsimp only [sepTreeEvalG, PolySepTree.eval, sepAlgebraOfIpm]
    rw [ihl, ihr]

theorem sepBigG_eq_polySepBig (ps : List Prop_) :
    sepBigG (L := L) ps = polySepBig (sepAlgebraOfIpm Prop_) ps := by
  induction ps with
  | nil => rfl
  | cons P ps ih =>
    dsimp only [sepBigG, polySepBig, sepAlgebraOfIpm]
    rw [ih]

/-! ## 2. Balanced `SepTreeFor` Reflection Combinators -/

theorem sepTreeG_bal_empty (tailL : List Prop_) :
    sepBigG (L := L) tailL = L.sepConj (sepTreeEvalG (L := L) .empty) (sepBigG (L := L) tailL) :=
  (L.emp_sepConj (sepBigG tailL)).symm

theorem sepTreeG_bal_leaf (P : Prop_) (tailL : List Prop_) :
    sepBigG (L := L) (P :: tailL) = L.sepConj (sepTreeEvalG (L := L) (.leaf P)) (sepBigG (L := L) tailL) := rfl

theorem sepTreeG_bal_join (inL midL tailL : List Prop_) (l r : SepTreeFor Prop_)
    (hl : sepBigG (L := L) inL = L.sepConj (sepTreeEvalG (L := L) l) (sepBigG (L := L) midL))
    (hr : sepBigG (L := L) midL = L.sepConj (sepTreeEvalG (L := L) r) (sepBigG (L := L) tailL)) :
    sepBigG (L := L) inL = L.sepConj (sepTreeEvalG (L := L) (.node l r)) (sepBigG (L := L) tailL) := by
  simp only [sepBigG_eq_polySepBig, sepTreeEvalG_eq_polyEval] at hl hr ⊢
  exact SepAlgebra.sepTree_bal_join (sepAlgebraOfIpm Prop_) inL midL tailL l r hl hr

theorem sepTreeG_bal_list (ps : List Prop_) (t : SepTreeFor Prop_)
    (hBal : sepBigG (L := L) ps = L.sepConj (sepTreeEvalG (L := L) t) (sepBigG (L := L) [])) :
    sepBigG (L := L) ps = sepTreeEvalG (L := L) t := by
  simp only [sepBigG_eq_polySepBig, sepTreeEvalG_eq_polyEval] at hBal ⊢
  exact SepAlgebra.sepTree_bal_list (sepAlgebraOfIpm Prop_) ps t hBal

theorem sepTreeG_bal_top (e : Prop_) (ps : List Prop_) (t : SepTreeFor Prop_)
    (hFlat : e = sepBigG (L := L) ps)
    (hBal : sepBigG (L := L) ps = L.sepConj (sepTreeEvalG (L := L) t) (sepBigG (L := L) [])) :
    e = sepTreeEvalG (L := L) t :=
  hFlat.trans (sepTreeG_bal_list ps t hBal)

/-! ### Zero-`List` Direct Right-Spine `SepTreeFor` Balancing Combinators -/

theorem sepRightG_emp_l (Q out : Prop_) (hq : Q = out) :
    L.sepConj L.emp Q = out :=
  (L.emp_sepConj Q).trans hq

theorem sepRightG_emp_r (P out : Prop_) (hp : P = out) :
    L.sepConj P L.emp = out :=
  (IpmLogic.sepConj_emp P).trans hp

theorem sepRightG_assoc (A B C out : Prop_) (h : L.sepConj A (L.sepConj B C) = out) :
    L.sepConj (L.sepConj A B) C = out :=
  (L.sepConj_assoc A B C).trans h

theorem sepRightG_cons (A Q R : Prop_) (hq : Q = R) :
    L.sepConj A Q = L.sepConj A R :=
  congrArg (L.sepConj A) hq

theorem sepTreeG_bal_acc_empty (acc : Prop_) :
    acc = L.sepConj (sepTreeEvalG (L := L) .empty) acc :=
  (L.emp_sepConj acc).symm

theorem sepTreeG_bal_acc_leaf (P acc : Prop_) :
    L.sepConj P acc = L.sepConj (sepTreeEvalG (L := L) (.leaf P)) acc := rfl

theorem sepTreeG_bal_acc_last (P : Prop_) :
    P = L.sepConj (sepTreeEvalG (L := L) (.leaf P)) L.emp :=
  (IpmLogic.sepConj_emp P).symm

theorem sepTreeG_bal_acc_join (inP midP tailP : Prop_) (l r : SepTreeFor Prop_)
    (hl : inP = L.sepConj (sepTreeEvalG (L := L) l) midP)
    (hr : midP = L.sepConj (sepTreeEvalG (L := L) r) tailP) :
    inP = L.sepConj (sepTreeEvalG (L := L) (.node l r)) tailP := by
  simp only [sepTreeEvalG_eq_polyEval] at hl hr ⊢
  exact SepAlgebra.sepTree_bal_acc_join (sepAlgebraOfIpm Prop_) inP midP tailP l r hl hr

theorem sepTreeG_bal_acc_top (inP : Prop_) (t : SepTreeFor Prop_)
    (h : inP = L.sepConj (sepTreeEvalG (L := L) t) L.emp) :
    inP = sepTreeEvalG (L := L) t :=
  h.trans (IpmLogic.sepConj_emp _)

/-! ### Unflattening `SepTreeFor` to Right-Associated `Prop_` -/

theorem sepTreeG_all_empty_empty : sepTreeEvalG (L := L) .empty = L.emp := rfl

theorem sepTreeG_all_empty_node (l r : SepTreeFor Prop_)
    (hl : sepTreeEvalG (L := L) l = L.emp) (hr : sepTreeEvalG (L := L) r = L.emp) :
    sepTreeEvalG (L := L) (.node l r) = L.emp := by
  simp only [sepTreeEvalG_eq_polyEval] at hl hr ⊢
  exact SepAlgebra.sepTree_all_empty_node (sepAlgebraOfIpm Prop_) l r hl hr

theorem sepTreeG_empty_cat (acc : Prop_) :
    L.sepConj (sepTreeEvalG (L := L) .empty) acc = acc :=
  L.emp_sepConj acc

theorem sepTreeG_leaf_cat (P acc : Prop_) :
    L.sepConj (sepTreeEvalG (L := L) (.leaf P)) acc = L.sepConj P acc := rfl

theorem sepTreeG_leaf_last (P : Prop_) :
    L.sepConj (sepTreeEvalG (L := L) (.leaf P)) L.emp = P :=
  IpmLogic.sepConj_emp P

theorem sepTreeG_node_cat (l r : SepTreeFor Prop_) (acc mid out : Prop_)
    (hr : L.sepConj (sepTreeEvalG (L := L) r) acc = mid)
    (hl : L.sepConj (sepTreeEvalG (L := L) l) mid = out) :
    L.sepConj (sepTreeEvalG (L := L) (.node l r)) acc = out := by
  simp only [sepTreeEvalG_eq_polyEval] at hr hl ⊢
  exact SepAlgebra.sepTree_node_cat (sepAlgebraOfIpm Prop_) l r acc mid out hr hl

theorem sepTreeG_unflatten_top (t : SepTreeFor Prop_) (out : Prop_)
    (h : L.sepConj (sepTreeEvalG (L := L) t) L.emp = out) :
    sepTreeEvalG (L := L) t = out :=
  (IpmLogic.sepConj_emp _).symm.trans h

/-! ### `O(log n)` Leaf Extraction, Persistent Duplication, & In-Place Leftover Insertion -/

theorem sepTreeG_pull_leaf (P : Prop_) :
    sepTreeEvalG (L := L) (.leaf P) = L.sepConj P (sepTreeEvalG (L := L) .empty) :=
  (IpmLogic.sepConj_emp P).symm

theorem sepTreeG_pull_left (P : Prop_) (l l' r : SepTreeFor Prop_)
    (h : sepTreeEvalG (L := L) l = L.sepConj P (sepTreeEvalG (L := L) l')) :
    sepTreeEvalG (L := L) (.node l r) = L.sepConj P (sepTreeEvalG (L := L) (.node l' r)) := by
  simp only [sepTreeEvalG_eq_polyEval] at h ⊢
  exact SepAlgebra.sepTree_pull_left (sepAlgebraOfIpm Prop_) P l l' r h

theorem sepTreeG_pull_right (P : Prop_) (l r r' : SepTreeFor Prop_)
    (h : sepTreeEvalG (L := L) r = L.sepConj P (sepTreeEvalG (L := L) r')) :
    sepTreeEvalG (L := L) (.node l r) = L.sepConj P (sepTreeEvalG (L := L) (.node l r')) := by
  simp only [sepTreeEvalG_eq_polyEval] at h ⊢
  exact SepAlgebra.sepTree_pull_right (sepAlgebraOfIpm Prop_) P l r r' h

theorem sepTreeG_pull_cons (A B : Prop_) (t0 t1 t2 : SepTreeFor Prop_)
    (h1 : sepTreeEvalG (L := L) t0 = L.sepConj A (sepTreeEvalG (L := L) t1))
    (h2 : sepTreeEvalG (L := L) t1 = L.sepConj B (sepTreeEvalG (L := L) t2)) :
    sepTreeEvalG (L := L) t0 = L.sepConj (L.sepConj A B) (sepTreeEvalG (L := L) t2) := by
  rw [h1, h2, L.sepConj_assoc]

theorem sepTreeG_dup_of_pull (t t' : SepTreeFor Prop_) (C : Prop_) (hp : L.Persistent C)
    (h : sepTreeEvalG (L := L) t = L.sepConj C (sepTreeEvalG (L := L) t')) :
    sepTreeEvalG (L := L) t = L.sepConj C (sepTreeEvalG (L := L) t) := by
  simp only [sepTreeEvalG_eq_polyEval] at h ⊢
  exact SepAlgebra.sepTree_dup_of_pull (sepAlgebraOfIpm Prop_) t t' C hp h

theorem sepTreeG_ins_empty (R : Prop_) :
    L.sepConj R (sepTreeEvalG (L := L) .empty) = sepTreeEvalG (L := L) (.leaf R) :=
  IpmLogic.sepConj_emp R

theorem sepTreeG_ins_pair (R1 R2 : Prop_) :
    L.sepConj (L.sepConj R1 R2) (sepTreeEvalG (L := L) .empty) =
      sepTreeEvalG (L := L) (.node (.leaf R1) (.leaf R2)) :=
  IpmLogic.sepConj_emp (L.sepConj R1 R2)

theorem sepTreeG_ins_left (Rem : Prop_) (l l' r : SepTreeFor Prop_)
    (h : L.sepConj Rem (sepTreeEvalG (L := L) l) = sepTreeEvalG (L := L) l') :
    L.sepConj Rem (sepTreeEvalG (L := L) (.node l r)) = sepTreeEvalG (L := L) (.node l' r) := by
  simp only [sepTreeEvalG_eq_polyEval] at h ⊢
  exact SepAlgebra.sepTree_ins_left (sepAlgebraOfIpm Prop_) Rem l l' r h

theorem sepTreeG_ins_right (Rem : Prop_) (l r r' : SepTreeFor Prop_)
    (h : L.sepConj Rem (sepTreeEvalG (L := L) r) = sepTreeEvalG (L := L) r') :
    L.sepConj Rem (sepTreeEvalG (L := L) (.node l r)) = sepTreeEvalG (L := L) (.node l r') := by
  simp only [sepTreeEvalG_eq_polyEval] at h ⊢
  exact SepAlgebra.sepTree_ins_right (sepAlgebraOfIpm Prop_) Rem l r r' h

/-! ### Pure Extraction, Equality, Entailment, & `bupd` Composition Over `SepTreeFor` -/

theorem sepTreeG_extract_false (t t' : SepTreeFor Prop_) (FullRHS : Prop_)
    (hpull : sepTreeEvalG (L := L) t = L.sepConj (L.pure False) (sepTreeEvalG (L := L) t')) :
    L.Entails (sepTreeEvalG (L := L) t) FullRHS := by
  rw [hpull]
  exact L.pure_sepConj_elim_left False.elim

theorem sepTreeG_drop_true (t t' : SepTreeFor Prop_) (FullRHS : Prop_)
    (hpull : sepTreeEvalG (L := L) t = L.sepConj (L.pure True) (sepTreeEvalG (L := L) t'))
    (h : L.Entails (sepTreeEvalG (L := L) t') FullRHS) :
    L.Entails (sepTreeEvalG (L := L) t) FullRHS := by
  rw [hpull]
  exact L.pure_sepConj_elim_left fun _ => h

theorem sepTreeG_extract_pure (t t' : SepTreeFor Prop_) (φ : Prop) (FullRHS : Prop_)
    (hpull : sepTreeEvalG (L := L) t = L.sepConj (L.pure φ) (sepTreeEvalG (L := L) t'))
    (h : φ → L.Entails (sepTreeEvalG (L := L) t') FullRHS) :
    L.Entails (sepTreeEvalG (L := L) t) FullRHS := by
  rw [hpull]
  exact L.pure_sepConj_elim_left h

theorem sepTreeG_step_eq (P Q : Prop_) (inT outT : SepTreeFor Prop_)
    (hpull : sepTreeEvalG (L := L) inT = L.sepConj P (sepTreeEvalG (L := L) outT))
    (heq : P = Q) :
    sepTreeEvalG (L := L) inT = L.sepConj (sepTreeEvalG (L := L) (.leaf Q)) (sepTreeEvalG (L := L) outT) := by
  simp only [sepTreeEvalG_eq_polyEval] at hpull ⊢
  exact SepAlgebra.sepTree_step_eq (sepAlgebraOfIpm Prop_) P Q inT outT hpull heq

theorem sepTreeG_comp_eq (t0 t1 t2 qL qR : SepTreeFor Prop_)
    (hL : sepTreeEvalG (L := L) t0 = L.sepConj (sepTreeEvalG (L := L) qL) (sepTreeEvalG (L := L) t1))
    (hR : sepTreeEvalG (L := L) t1 = L.sepConj (sepTreeEvalG (L := L) qR) (sepTreeEvalG (L := L) t2)) :
    sepTreeEvalG (L := L) t0 = L.sepConj (sepTreeEvalG (L := L) (.node qL qR)) (sepTreeEvalG (L := L) t2) := by
  simp only [sepTreeEvalG_eq_polyEval] at hL hR ⊢
  exact SepAlgebra.sepTree_comp_eq (sepAlgebraOfIpm Prop_) t0 t1 t2 qL qR hL hR

theorem sepTreeG_close_perm_eq (t0 tOut qT : SepTreeFor Prop_)
    (hPerm : sepTreeEvalG (L := L) t0 = L.sepConj (sepTreeEvalG (L := L) qT) (sepTreeEvalG (L := L) tOut))
    (hEmpty : sepTreeEvalG (L := L) tOut = L.emp) :
    sepTreeEvalG (L := L) t0 = sepTreeEvalG (L := L) qT := by
  rw [hPerm, hEmpty, IpmLogic.sepConj_emp]

theorem sepTreeG_finish_perm_eq (lhs rhs : Prop_) (tL tR : SepTreeFor Prop_)
    (hL : lhs = sepTreeEvalG (L := L) tL) (hR : rhs = sepTreeEvalG (L := L) tR)
    (hEq : sepTreeEvalG (L := L) tL = sepTreeEvalG (L := L) tR) :
    lhs = rhs :=
  hL.trans (hEq.trans hR.symm)

theorem sepTreeG_pull_multi_empty (lhs target frameExpr : Prop_) (tL : SepTreeFor Prop_)
    (hL : lhs = sepTreeEvalG (L := L) tL)
    (hT : target = L.emp)
    (hF : sepTreeEvalG (L := L) tL = frameExpr) :
    lhs = L.sepConj target frameExpr := by
  rw [hL, hT, hF, L.emp_sepConj]

theorem sepTreeG_pull_multi_finish (lhs target frameExpr : Prop_) (tL tT tRem : SepTreeFor Prop_)
    (hL : lhs = sepTreeEvalG (L := L) tL)
    (hT : target = sepTreeEvalG (L := L) tT)
    (hF : sepTreeEvalG (L := L) tRem = frameExpr)
    (h : sepTreeEvalG (L := L) tL = L.sepConj (sepTreeEvalG (L := L) tT) (sepTreeEvalG (L := L) tRem)) :
    lhs = L.sepConj target frameExpr := by
  rw [hL, h, ← hT, ← hF]

theorem sepTreeG_bupd_of_plain (P Out : Prop_) (h : L.Entails P Out) :
    L.Entails P (L.bupd Out) :=
  L.entails_trans h (L.bupd_intro Out)

theorem sepTreeG_step_drop_true_plain (t : SepTreeFor Prop_) (Q : Prop_)
    (heqQ : L.pure True = Q) :
    L.Entails (sepTreeEvalG (L := L) t)
      (L.sepConj (sepTreeEvalG (L := L) (.leaf Q)) (sepTreeEvalG (L := L) t)) := by
  simp only [sepTreeEvalG_eq_polyEval] at ⊢
  exact SepAlgebra.sepTree_step_drop_true_plain (sepAlgebraOfIpm Prop_) t Q heqQ

theorem sepTreeG_step_pure_plain (t : SepTreeFor Prop_) (Q : Prop_) (ψ : Prop)
    (heqQ : L.pure ψ = Q) (hψ : ψ) :
    L.Entails (sepTreeEvalG (L := L) t)
      (L.sepConj (sepTreeEvalG (L := L) (.leaf Q)) (sepTreeEvalG (L := L) t)) := by
  simp only [sepTreeEvalG_eq_polyEval] at ⊢
  exact SepAlgebra.sepTree_step_pure_plain (sepAlgebraOfIpm Prop_) t Q ψ heqQ hψ

theorem sepTreeG_step_match_plain (P Q : Prop_) (inT outT : SepTreeFor Prop_)
    (hpull : sepTreeEvalG (L := L) inT = L.sepConj P (sepTreeEvalG (L := L) outT))
    (heq : P = Q) :
    L.Entails (sepTreeEvalG (L := L) inT)
      (L.sepConj (sepTreeEvalG (L := L) (.leaf Q)) (sepTreeEvalG (L := L) outT)) :=
  IpmLogic.entails_of_eq (sepTreeG_step_eq P Q inT outT hpull heq)

theorem sepTreeG_step_stack_plain (spL spR : BitVec 64) (cap need : Nat)
    (P Q : Prop_) (inT outT : SepTreeFor Prop_)
    (hpull : sepTreeEvalG (L := L) inT = L.sepConj P (sepTreeEvalG (L := L) outT))
    (heqP : P = StackBelowG (L := L) spL cap)
    (heqQ : StackBelowG (L := L) spR need = Q)
    (hsp : spL = spR)
    (hle : need ≤ cap) :
    L.Entails (sepTreeEvalG (L := L) inT)
      (L.sepConj (sepTreeEvalG (L := L) (.leaf Q)) (sepTreeEvalG (L := L) outT)) := by
  dsimp only [sepTreeEvalG]
  rw [hpull, heqP, hsp, ← heqQ]
  exact IpmLogic.sepConj_mono_left _ (stackBelowG_shrink hle)

theorem sepTreeG_step_carve_0_plain (P Q : Prop_) (inT outT : SepTreeFor Prop_)
    (hpull : sepTreeEvalG (L := L) inT = L.sepConj P (sepTreeEvalG (L := L) outT))
    (hcarve : L.Entails P Q) :
    L.Entails (sepTreeEvalG (L := L) inT)
      (L.sepConj (sepTreeEvalG (L := L) (.leaf Q)) (sepTreeEvalG (L := L) outT)) := by
  simp only [sepTreeEvalG_eq_polyEval] at hpull ⊢
  exact SepAlgebra.sepTree_step_carve_0_plain (sepAlgebraOfIpm Prop_) P Q inT outT hpull hcarve

theorem sepTreeG_step_carve_1_plain (P Q R1 : Prop_) (inT linT outT : SepTreeFor Prop_)
    (hpull : sepTreeEvalG (L := L) inT = L.sepConj P (sepTreeEvalG (L := L) linT))
    (hins : L.sepConj R1 (sepTreeEvalG (L := L) linT) = sepTreeEvalG (L := L) outT)
    (hcarve : L.Entails P (L.sepConj Q R1)) :
    L.Entails (sepTreeEvalG (L := L) inT)
      (L.sepConj (sepTreeEvalG (L := L) (.leaf Q)) (sepTreeEvalG (L := L) outT)) := by
  simp only [sepTreeEvalG_eq_polyEval] at hpull hins ⊢
  exact SepAlgebra.sepTree_step_carve_1_plain (sepAlgebraOfIpm Prop_) P Q R1 inT linT outT hpull hins hcarve

theorem sepTreeG_step_carve_2_plain (P Q R1 R2 : Prop_) (inT linT outT : SepTreeFor Prop_)
    (hpull : sepTreeEvalG (L := L) inT = L.sepConj P (sepTreeEvalG (L := L) linT))
    (hins : L.sepConj (L.sepConj R1 R2) (sepTreeEvalG (L := L) linT) = sepTreeEvalG (L := L) outT)
    (hcarve : L.Entails P (L.sepConj Q (L.sepConj R1 R2))) :
    L.Entails (sepTreeEvalG (L := L) inT)
      (L.sepConj (sepTreeEvalG (L := L) (.leaf Q)) (sepTreeEvalG (L := L) outT)) := by
  simp only [sepTreeEvalG_eq_polyEval] at hpull hins ⊢
  exact SepAlgebra.sepTree_step_carve_2_plain (sepAlgebraOfIpm Prop_) P Q R1 R2 inT linT outT hpull hins hcarve

theorem sepTreeG_comp_plain (t0 t1 t2 qL qR : SepTreeFor Prop_)
    (hL : L.Entails (sepTreeEvalG (L := L) t0)
      (L.sepConj (sepTreeEvalG (L := L) qL) (sepTreeEvalG (L := L) t1)))
    (hR : L.Entails (sepTreeEvalG (L := L) t1)
      (L.sepConj (sepTreeEvalG (L := L) qR) (sepTreeEvalG (L := L) t2))) :
    L.Entails (sepTreeEvalG (L := L) t0)
      (L.sepConj (sepTreeEvalG (L := L) (.node qL qR)) (sepTreeEvalG (L := L) t2)) := by
  simp only [sepTreeEvalG_eq_polyEval] at hL hR ⊢
  exact SepAlgebra.sepTree_comp_plain (sepAlgebraOfIpm Prop_) t0 t1 t2 qL qR hL hR

theorem sepTreeG_step_persist_bupd (addrL addrR : BitVec 64) (dq : Dfrac)
    (bsL bsR : List (BitVec 8)) (P Q : Prop_) (inT outT : SepTreeFor Prop_)
    (hpull : sepTreeEvalG (L := L) inT = L.sepConj P (sepTreeEvalG (L := L) outT))
    (heqP : P = L.ptsTo addrL dq bsL)
    (heqQ : L.ptsTo addrR .discarded bsR = Q)
    (haddr : addrL = addrR)
    (hbs : bsL = bsR) :
    L.Entails (sepTreeEvalG (L := L) inT)
      (L.bupd (L.sepConj (sepTreeEvalG (L := L) (.leaf Q)) (sepTreeEvalG (L := L) outT))) := by
  dsimp only [sepTreeEvalG]
  rw [hpull, heqP, haddr, hbs, ← heqQ]
  exact L.entails_trans (IpmLogic.sepConj_mono_left _ (L.ptsTo_persist addrR dq bsR))
    (L.bupd_frame_r _ _)

theorem sepTreeG_step_uninit_bupd (addrL addrR : BitVec 64)
    (bs : List (BitVec 8)) (len : Nat) (P Q : Prop_) (inT outT : SepTreeFor Prop_)
    (hpull : sepTreeEvalG (L := L) inT = L.sepConj P (sepTreeEvalG (L := L) outT))
    (heqP : P = L.ptsTo addrL .full bs)
    (heqQ : L.ptsToUninit addrR len = Q)
    (haddr : addrL = addrR)
    (hlen : bs.length = len) :
    L.Entails (sepTreeEvalG (L := L) inT)
      (L.bupd (L.sepConj (sepTreeEvalG (L := L) (.leaf Q)) (sepTreeEvalG (L := L) outT))) := by
  dsimp only [sepTreeEvalG]
  rw [hpull, heqP, haddr, ← heqQ, ← hlen]
  exact L.entails_trans (IpmLogic.sepConj_mono_left _ (L.ptsTo_uninit_of_full addrR bs))
    (L.bupd_frame_r _ _)

theorem sepTreeG_step_carve_0_bupd (P Q : Prop_) (inT outT : SepTreeFor Prop_)
    (hpull : sepTreeEvalG (L := L) inT = L.sepConj P (sepTreeEvalG (L := L) outT))
    (hcarve : L.Entails P (L.bupd Q)) :
    L.Entails (sepTreeEvalG (L := L) inT)
      (L.bupd (L.sepConj (sepTreeEvalG (L := L) (.leaf Q)) (sepTreeEvalG (L := L) outT))) := by
  simp only [sepTreeEvalG_eq_polyEval] at hpull ⊢
  exact SepAlgebra.sepTree_step_carve_0_bupd (sepAlgebraOfIpm Prop_) P Q inT outT hpull hcarve

theorem sepTreeG_step_carve_1_bupd (P Q R1 : Prop_) (inT linT outT : SepTreeFor Prop_)
    (hpull : sepTreeEvalG (L := L) inT = L.sepConj P (sepTreeEvalG (L := L) linT))
    (hins : L.sepConj R1 (sepTreeEvalG (L := L) linT) = sepTreeEvalG (L := L) outT)
    (hcarve : L.Entails P (L.bupd (L.sepConj Q R1))) :
    L.Entails (sepTreeEvalG (L := L) inT)
      (L.bupd (L.sepConj (sepTreeEvalG (L := L) (.leaf Q)) (sepTreeEvalG (L := L) outT))) := by
  simp only [sepTreeEvalG_eq_polyEval] at hpull hins ⊢
  exact SepAlgebra.sepTree_step_carve_1_bupd (sepAlgebraOfIpm Prop_) P Q R1 inT linT outT hpull hins hcarve

theorem sepTreeG_step_carve_2_bupd (P Q R1 R2 : Prop_) (inT linT outT : SepTreeFor Prop_)
    (hpull : sepTreeEvalG (L := L) inT = L.sepConj P (sepTreeEvalG (L := L) linT))
    (hins : L.sepConj (L.sepConj R1 R2) (sepTreeEvalG (L := L) linT) = sepTreeEvalG (L := L) outT)
    (hcarve : L.Entails P (L.bupd (L.sepConj Q (L.sepConj R1 R2)))) :
    L.Entails (sepTreeEvalG (L := L) inT)
      (L.bupd (L.sepConj (sepTreeEvalG (L := L) (.leaf Q)) (sepTreeEvalG (L := L) outT))) := by
  simp only [sepTreeEvalG_eq_polyEval] at hpull hins ⊢
  exact SepAlgebra.sepTree_step_carve_2_bupd (sepAlgebraOfIpm Prop_) P Q R1 R2 inT linT outT hpull hins hcarve

theorem sepTreeG_comp_bupd (t0 t1 t2 qL qR : SepTreeFor Prop_)
    (hL : L.Entails (sepTreeEvalG (L := L) t0)
      (L.bupd (L.sepConj (sepTreeEvalG (L := L) qL) (sepTreeEvalG (L := L) t1))))
    (hR : L.Entails (sepTreeEvalG (L := L) t1)
      (L.bupd (L.sepConj (sepTreeEvalG (L := L) qR) (sepTreeEvalG (L := L) t2)))) :
    L.Entails (sepTreeEvalG (L := L) t0)
      (L.bupd (L.sepConj (sepTreeEvalG (L := L) (.node qL qR)) (sepTreeEvalG (L := L) t2))) := by
  simp only [sepTreeEvalG_eq_polyEval] at hL hR ⊢
  exact SepAlgebra.sepTree_comp_bupd (sepAlgebraOfIpm Prop_) t0 t1 t2 qL qR hL hR

theorem sepTreeG_finish_00_plain (t0 : SepTreeFor Prop_) (rhs : Prop_)
    (hR : rhs = L.emp) :
    L.Entails (sepTreeEvalG (L := L) t0) rhs := by
  rw [hR]; exact IpmLogic.affine_elim _

theorem sepTreeG_finish_k0_plain (t0 qAct tRem : SepTreeFor Prop_) (rhs : Prop_)
    (hR : rhs = sepTreeEvalG (L := L) qAct)
    (hAct : L.Entails (sepTreeEvalG (L := L) t0)
      (L.sepConj (sepTreeEvalG (L := L) qAct) (sepTreeEvalG (L := L) tRem))) :
    L.Entails (sepTreeEvalG (L := L) t0) rhs := by
  rw [hR]; exact L.entails_trans hAct (L.sepConj_elim_left _ _)

theorem sepTreeG_finish_k0_bupd (t0 qAct tRem : SepTreeFor Prop_) (rhs : Prop_)
    (hR : rhs = sepTreeEvalG (L := L) qAct)
    (hAct : L.Entails (sepTreeEvalG (L := L) t0)
      (L.bupd (L.sepConj (sepTreeEvalG (L := L) qAct) (sepTreeEvalG (L := L) tRem)))) :
    L.Entails (sepTreeEvalG (L := L) t0) (L.bupd rhs) := by
  rw [hR]; exact L.entails_trans hAct (L.bupd_mono (L.sepConj_elim_left _ _))

theorem sepTreeG_finish_0u_plain (t0 qUnm : SepTreeFor Prop_) (lhsRem rhsRem rhs : Prop_)
    (hR : rhs = sepTreeEvalG (L := L) qUnm)
    (hUnL : sepTreeEvalG (L := L) t0 = lhsRem)
    (hUnR : sepTreeEvalG (L := L) qUnm = rhsRem)
    (hRes : L.Entails lhsRem rhsRem) :
    L.Entails (sepTreeEvalG (L := L) t0) rhs := by
  rw [hR, hUnL, hUnR]; exact hRes

theorem sepTreeG_finish_0u_bupd (t0 qUnm : SepTreeFor Prop_) (lhsRem rhsRem rhs : Prop_)
    (hR : rhs = sepTreeEvalG (L := L) qUnm)
    (hUnL : sepTreeEvalG (L := L) t0 = lhsRem)
    (hUnR : sepTreeEvalG (L := L) qUnm = rhsRem)
    (hRes : L.Entails lhsRem (L.bupd rhsRem)) :
    L.Entails (sepTreeEvalG (L := L) t0) (L.bupd rhs) := by
  rw [hR, hUnL, hUnR]; exact hRes

theorem sepTreeG_finish_ku_plain (t0 qAct tRem qUnm : SepTreeFor Prop_) (lhsRem rhsRem rhs : Prop_)
    (hR : rhs = sepTreeEvalG (L := L) (.node qAct qUnm))
    (hAct : L.Entails (sepTreeEvalG (L := L) t0)
      (L.sepConj (sepTreeEvalG (L := L) qAct) (sepTreeEvalG (L := L) tRem)))
    (hUnL : sepTreeEvalG (L := L) tRem = lhsRem)
    (hUnR : sepTreeEvalG (L := L) qUnm = rhsRem)
    (hRes : L.Entails lhsRem rhsRem) :
    L.Entails (sepTreeEvalG (L := L) t0) rhs := by
  simp only [sepTreeEvalG_eq_polyEval] at hR hAct hUnL hUnR ⊢
  exact SepAlgebra.sepTree_finish_ku_plain (sepAlgebraOfIpm Prop_) t0 qAct tRem qUnm lhsRem rhsRem rhs
    hR hAct hUnL hUnR hRes

theorem sepTreeG_finish_ku_bupd (t0 qAct tRem qUnm : SepTreeFor Prop_) (lhsRem rhsRem rhs : Prop_)
    (hR : rhs = sepTreeEvalG (L := L) (.node qAct qUnm))
    (hAct : L.Entails (sepTreeEvalG (L := L) t0)
      (L.bupd (L.sepConj (sepTreeEvalG (L := L) qAct) (sepTreeEvalG (L := L) tRem))))
    (hUnL : sepTreeEvalG (L := L) tRem = lhsRem)
    (hUnR : sepTreeEvalG (L := L) qUnm = rhsRem)
    (hRes : L.Entails lhsRem (L.bupd rhsRem)) :
    L.Entails (sepTreeEvalG (L := L) t0) (L.bupd rhs) := by
  simp only [sepTreeEvalG_eq_polyEval] at hR hAct hUnL hUnR ⊢
  exact SepAlgebra.sepTree_finish_ku_bupd (sepAlgebraOfIpm Prop_) t0 qAct tRem qUnm lhsRem rhsRem rhs
    hR hAct hUnL hUnR hRes

/-! ## 3. Contiguous Memory Coalescing, Splitting, Carving, & Re-Merging -/

theorem ptsToG_coalesce_entails {addr1 addr2 : BitVec 64} {dq : Dfrac}
    {bs1 bs2 : List (BitVec 8)}
    (hadj : addr1 + BitVec.ofNat 64 bs1.length = addr2) :
    L.Entails (L.sepConj (L.ptsTo addr1 dq bs1) (L.ptsTo addr2 dq bs2))
      (L.ptsTo addr1 dq (bs1 ++ bs2)) := by
  subst hadj
  by_cases h1 : bs1 = []
  · subst h1
    simp only [List.length_nil, L.ptsTo_nil, L.emp_sepConj, BitVec.add_zero, List.nil_append]
    exact L.entails_refl _
  · by_cases h2 : bs2 = []
    · subst h2
      simp only [L.ptsTo_nil, IpmLogic.sepConj_emp, List.append_nil]
      exact L.entails_refl _
    · refine L.entails_trans
        (L.sepConj_mono (L.assert_pure_left (L.ptsTo_va_bound h1))
          (L.assert_pure_left (L.ptsTo_va_bound h2))) ?_
      rw [L.sepConj_assoc]
      refine L.pure_sepConj_elim_left fun hva1 => ?_
      rw [IpmLogic.sepConj_left_comm (L.ptsTo addr1 dq bs1) (L.pure _) _]
      refine L.pure_sepConj_elim_left fun hva2 => ?_
      have hva : L.vaLimit < 2 ^ 64 := L.vaLimit_lt
      have hadd : (addr1 + BitVec.ofNat 64 bs1.length).toNat = addr1.toNat + bs1.length := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : bs1.length < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : addr1.toNat + bs1.length < 2 ^ 64)]
      have h64 : bs1.length + bs2.length ≤ 2 ^ 64 := by omega
      exact IpmLogic.entails_of_eq (L.ptsTo_append h64).symm

theorem ptsToG_coalesce_step_eq {P A2 : Prop_} {addr1 addr2 : BitVec 64} {dq1 dq2 : Dfrac}
    {bs1 bs2 : List (BitVec 8)}
    (h1 : L.Entails P (L.ptsTo addr1 dq1 bs1))
    (ha2 : A2 = L.ptsTo addr2 dq2 bs2)
    (hdq : dq2 = dq1)
    (hadj : addr1 + BitVec.ofNat 64 bs1.length = addr2) :
    L.Entails (L.sepConj P A2) (L.ptsTo addr1 dq1 (bs1 ++ bs2)) := by
  subst ha2; subst hdq
  exact L.entails_trans (IpmLogic.sepConj_mono_left _ h1) (ptsToG_coalesce_entails hadj)

theorem ptsToUninitG_coalesce_entails {addr1 addr2 : BitVec 64} {m n : Nat}
    (hadj : addr1 + BitVec.ofNat 64 m = addr2) :
    L.Entails (L.sepConj (L.ptsToUninit addr1 m) (L.ptsToUninit addr2 n))
      (L.ptsToUninit addr1 (m + n)) := by
  subst hadj
  by_cases hm : m = 0
  · subst hm
    simp only [L.ptsToUninit_zero, L.emp_sepConj, BitVec.add_zero, Nat.zero_add]
    exact L.entails_refl _
  · by_cases hn : n = 0
    · subst hn
      simp only [L.ptsToUninit_zero, IpmLogic.sepConj_emp, Nat.add_zero]
      exact L.entails_refl _
    · have hmPos : 0 < m := Nat.pos_of_ne_zero hm
      have hnPos : 0 < n := Nat.pos_of_ne_zero hn
      refine L.entails_trans
        (L.sepConj_mono (L.assert_pure_left (L.ptsToUninit_va_bound hmPos))
          (L.assert_pure_left (L.ptsToUninit_va_bound hnPos))) ?_
      rw [L.sepConj_assoc]
      refine L.pure_sepConj_elim_left fun hva1 => ?_
      rw [IpmLogic.sepConj_left_comm (L.ptsToUninit addr1 m) (L.pure _) _]
      refine L.pure_sepConj_elim_left fun hva2 => ?_
      have hva : L.vaLimit < 2 ^ 64 := L.vaLimit_lt
      have hadd : (addr1 + BitVec.ofNat 64 m).toNat = addr1.toNat + m := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat]
        rw [Nat.mod_eq_of_lt (by omega : m < 2 ^ 64),
            Nat.mod_eq_of_lt (by omega : addr1.toNat + m < 2 ^ 64)]
      have h64 : m + n ≤ 2 ^ 64 := by omega
      exact IpmLogic.entails_of_eq (L.ptsToUninit_add h64).symm

theorem ptsToUninitG_coalesce_step_eq {P A2 : Prop_} {addr1 addr2 : BitVec 64} {m n : Nat}
    (h1 : L.Entails P (L.ptsToUninit addr1 m))
    (ha2 : A2 = L.ptsToUninit addr2 n)
    (hadj : addr1 + BitVec.ofNat 64 m = addr2) :
    L.Entails (L.sepConj P A2) (L.ptsToUninit addr1 (m + n)) := by
  subst ha2
  exact L.entails_trans (IpmLogic.sepConj_mono_left _ h1) (ptsToUninitG_coalesce_entails hadj)

theorem ptsToG_split_at_eq {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {k : Nat}
    (hk : k ≤ bs.length) (h64 : bs.length ≤ 2 ^ 64) :
    L.ptsTo base dq bs =
      L.sepConj (L.ptsTo base dq (bs.take k))
        (L.ptsTo (base + BitVec.ofNat 64 k) dq (bs.drop k)) :=
  ptsToG_split_prefix hk h64

theorem ptsToG_split_three_eq {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off len : Nat}
    (hbnd : off + len ≤ bs.length) (h64 : bs.length ≤ 2 ^ 64) :
    L.ptsTo base dq bs =
      L.sepConj (L.ptsTo base dq (bs.take off))
        (L.sepConj (L.ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len))
          (L.ptsTo (base + BitVec.ofNat 64 (off + len)) dq (bs.drop (off + len)))) := by
  have hoff : off ≤ bs.length := by omega
  have hdrop64 : (bs.drop off).length ≤ 2 ^ 64 := by rw [List.length_drop]; omega
  have hlen_rem : len ≤ (bs.drop off).length := by rw [List.length_drop]; omega
  rw [ptsToG_split_at_eq hoff h64, ptsToG_split_at_eq hlen_rem hdrop64,
    List.drop_drop, BitVec.add_assoc, BitVec.ofNat_add]

theorem spatialG_ptsTo_whole_eq {baseL addrR : BitVec 64} {dqL dqR : Dfrac}
    {bsL bsR : List (BitVec 8)}
    (haddr : baseL = addrR) (hdq : dqL = dqR) (hbs : bsL = bsR) :
    L.Entails (L.ptsTo baseL dqL bsL) (L.ptsTo addrR dqR bsR) := by
  subst haddr; subst hdq; subst hbs
  exact L.entails_refl _

theorem spatialG_ptsTo_carve_prefix {baseL addrR sufAddr : BitVec 64} {dqL dqR : Dfrac}
    {bsL bsR : List (BitVec 8)} {len : Nat}
    (haddr : baseL = addrR) (hdq : dqL = dqR)
    (hsuf : baseL + BitVec.ofNat 64 len = sufAddr)
    (hle : len ≤ bsL.length) (hbs : bsL.take len = bsR) :
    L.Entails (L.ptsTo baseL dqL bsL)
      (L.sepConj (L.ptsTo addrR dqR bsR) (L.ptsTo sufAddr dqL (bsL.drop len))) := by
  subst haddr; subst hdq; subst hsuf; subst hbs
  refine L.entails_trans (L.assert_pure_left (L.ptsTo_length_le baseL dqL bsL)) ?_
  exact L.pure_sepConj_elim_left fun h64 => IpmLogic.entails_of_eq (ptsToG_split_at_eq hle h64)

theorem spatialG_ptsTo_carve_suffix {baseL addrR : BitVec 64} {dqL dqR : Dfrac}
    {bsL bsR : List (BitVec 8)} {off : Nat}
    (haddr : baseL + BitVec.ofNat 64 off = addrR) (hdq : dqL = dqR)
    (hle : off ≤ bsL.length) (hbs : bsL.drop off = bsR) :
    L.Entails (L.ptsTo baseL dqL bsL)
      (L.sepConj (L.ptsTo addrR dqR bsR) (L.ptsTo baseL dqL (bsL.take off))) := by
  subst haddr; subst hdq; subst hbs
  refine L.entails_trans (L.assert_pure_left (L.ptsTo_length_le baseL dqL bsL)) ?_
  exact L.pure_sepConj_elim_left fun h64 =>
    IpmLogic.entails_of_eq ((ptsToG_split_at_eq hle h64).trans (L.sepConj_comm _ _))

theorem spatialG_ptsTo_carve_mid {baseL addrR sufAddr : BitVec 64} {dqL dqR : Dfrac}
    {bsL bsR : List (BitVec 8)} {off len sufOff : Nat}
    (haddr : baseL + BitVec.ofNat 64 off = addrR) (hdq : dqL = dqR)
    (hsufOff : off + len = sufOff) (hsuf : baseL + BitVec.ofNat 64 sufOff = sufAddr)
    (hle : sufOff ≤ bsL.length) (hbs : (bsL.drop off).take len = bsR) :
    L.Entails (L.ptsTo baseL dqL bsL)
      (L.sepConj (L.ptsTo addrR dqR bsR)
        (L.sepConj (L.ptsTo baseL dqL (bsL.take off))
          (L.ptsTo sufAddr dqL (bsL.drop sufOff)))) := by
  subst haddr; subst hdq; subst hsufOff; subst hsuf; subst hbs
  refine L.entails_trans (L.assert_pure_left (L.ptsTo_length_le baseL dqL bsL)) ?_
  exact L.pure_sepConj_elim_left fun h64 =>
    IpmLogic.entails_of_eq ((ptsToG_split_three_eq hle h64).trans (IpmLogic.sepConj_left_comm _ _ _))

theorem spatialG_ptsToUninit_whole_eq {baseL addrR : BitVec 64} {capL lenR : Nat}
    (haddr : baseL = addrR) (hlen : capL = lenR) :
    L.Entails (L.ptsToUninit baseL capL) (L.ptsToUninit addrR lenR) := by
  subst haddr; subst hlen
  exact L.entails_refl _

theorem spatialG_ptsToUninit_carve_prefix {baseL addrR sufAddr : BitVec 64}
    {capL len remCap : Nat}
    (haddr : baseL = addrR) (hsuf : baseL + BitVec.ofNat 64 len = sufAddr)
    (hle : len ≤ capL) (hrem : capL - len = remCap) :
    L.Entails (L.ptsToUninit baseL capL)
      (L.sepConj (L.ptsToUninit addrR len) (L.ptsToUninit sufAddr remCap)) := by
  subst haddr; subst hsuf; subst hrem
  refine L.entails_trans (L.assert_pure_left (L.ptsToUninit_length_le baseL capL)) ?_
  refine L.pure_sepConj_elim_left fun h64 => ?_
  have hsum : len + (capL - len) = capL := Nat.add_sub_of_le hle
  have h264 : len + (capL - len) ≤ 2 ^ 64 := by omega
  have heq := L.ptsToUninit_add (addr := baseL) h264
  rw [hsum] at heq
  exact IpmLogic.entails_of_eq heq

theorem spatialG_ptsToUninit_carve_suffix {baseL addrR : BitVec 64} {capL off len : Nat}
    (haddr : baseL + BitVec.ofNat 64 off = addrR) (heq : off + len = capL) :
    L.Entails (L.ptsToUninit baseL capL)
      (L.sepConj (L.ptsToUninit addrR len) (L.ptsToUninit baseL off)) := by
  subst haddr; subst heq
  refine L.entails_trans (L.assert_pure_left (L.ptsToUninit_length_le baseL (off + len))) ?_
  exact L.pure_sepConj_elim_left fun h64 =>
    IpmLogic.entails_of_eq ((L.ptsToUninit_add h64).trans (L.sepConj_comm _ _))

theorem spatialG_ptsToUninit_carve_mid {baseL addrR sufAddr : BitVec 64}
    {capL off len sufOff remCap : Nat}
    (haddr : baseL + BitVec.ofNat 64 off = addrR)
    (hsufOff : off + len = sufOff) (hsuf : baseL + BitVec.ofNat 64 sufOff = sufAddr)
    (hle : sufOff ≤ capL) (hrem : capL - sufOff = remCap) :
    L.Entails (L.ptsToUninit baseL capL)
      (L.sepConj (L.ptsToUninit addrR len)
        (L.sepConj (L.ptsToUninit baseL off) (L.ptsToUninit sufAddr remCap))) := by
  subst haddr; subst hsufOff; subst hsuf; subst hrem
  refine L.entails_trans (L.assert_pure_left (L.ptsToUninit_length_le baseL capL)) ?_
  refine L.pure_sepConj_elim_left fun h64 => ?_
  have hsum1 : (off + len) + (capL - (off + len)) = capL := Nat.add_sub_of_le hle
  have h1 : (off + len) + (capL - (off + len)) ≤ 2 ^ 64 := by omega
  have h2 : off + len ≤ 2 ^ 64 := by omega
  have heq1 := L.ptsToUninit_add (addr := baseL) h1
  rw [hsum1] at heq1
  have heq2 : L.ptsToUninit baseL capL =
      L.sepConj (L.ptsToUninit baseL off)
        (L.sepConj (L.ptsToUninit (baseL + BitVec.ofNat 64 off) len)
          (L.ptsToUninit (baseL + BitVec.ofNat 64 (off + len)) (capL - (off + len)))) := by
    rw [heq1, L.ptsToUninit_add h2, L.sepConj_assoc]
  exact IpmLogic.entails_of_eq (heq2.trans (IpmLogic.sepConj_left_comm _ _ _))

theorem spatialG_ptsTo_bupd_uninit_0 {P Q : Prop_} {addr : BitVec 64}
    {bs : List (BitVec 8)} {len : Nat}
    (h : L.Entails P (L.ptsTo addr .full bs)) (hlen : bs.length = len)
    (heqQ : L.ptsToUninit addr len = Q) :
    L.Entails P (L.bupd Q) := by
  subst hlen; subst heqQ
  exact L.entails_trans h (L.ptsTo_uninit_of_full addr bs)

theorem spatialG_ptsTo_bupd_uninit_rem {P Q Rem : Prop_} {addr : BitVec 64}
    {bs : List (BitVec 8)} {len : Nat}
    (h : L.Entails P (L.sepConj (L.ptsTo addr .full bs) Rem)) (hlen : bs.length = len)
    (heqQ : L.ptsToUninit addr len = Q) :
    L.Entails P (L.bupd (L.sepConj Q Rem)) := by
  subst hlen; subst heqQ
  exact L.entails_trans h
    (L.entails_trans (IpmLogic.sepConj_mono_left Rem (L.ptsTo_uninit_of_full addr bs))
      (L.bupd_frame_r _ Rem))

theorem spatialG_ptsTo_bupd_persist_0 {P Q : Prop_} {addr : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)}
    (h : L.Entails P (L.ptsTo addr dq bs)) (heqQ : L.ptsTo addr .discarded bs = Q) :
    L.Entails P (L.bupd Q) := by
  subst heqQ
  exact L.entails_trans h (L.ptsTo_persist addr dq bs)

theorem spatialG_ptsTo_bupd_persist_rem {P Q Rem : Prop_} {addr : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)}
    (h : L.Entails P (L.sepConj (L.ptsTo addr dq bs) Rem))
    (heqQ : L.ptsTo addr .discarded bs = Q) :
    L.Entails P (L.bupd (L.sepConj Q Rem)) := by
  subst heqQ
  exact L.entails_trans h
    (L.entails_trans (IpmLogic.sepConj_mono_left Rem (L.ptsTo_persist addr dq bs))
      (L.bupd_frame_r _ Rem))

theorem spatialG_carve_match_0 {P mid Q : Prop_} (h : L.Entails P mid) (heq : mid = Q) :
    L.Entails P Q := by
  subst heq; exact h

theorem spatialG_carve_match_rem {P mid Q Rem : Prop_}
    (h : L.Entails P (L.sepConj mid Rem)) (heq : mid = Q) :
    L.Entails P (L.sepConj Q Rem) := by
  subst heq; exact h

theorem spatialG_carve_drop_rem_plain {P Q Rem : Prop_}
    (h : L.Entails P (L.sepConj Q Rem)) : L.Entails P Q :=
  L.entails_trans h (L.sepConj_elim_left Q Rem)

theorem spatialG_carve_drop_rem_bupd {P Q Rem : Prop_}
    (h : L.Entails P (L.bupd (L.sepConj Q Rem))) : L.Entails P (L.bupd Q) :=
  L.entails_trans h (L.bupd_mono (L.sepConj_elim_left Q Rem))

theorem ptsToG_remerge_prefix_eq {base sufAddr : BitVec 64} {dq : Dfrac}
    {bs newMid outBs : List (BitVec 8)} {len : Nat}
    (hbnd : len ≤ bs.length) (h64 : bs.length ≤ 2 ^ 64)
    (hsuf : base + BitVec.ofNat 64 len = sufAddr)
    (hlen : newMid.length = len)
    (hout : newMid ++ bs.drop len = outBs) :
    L.sepConj (L.ptsTo base dq newMid) (L.ptsTo sufAddr dq (bs.drop len)) =
      L.ptsTo base dq outBs := by
  subst hsuf; subst hout
  have h2 : newMid.length + (bs.drop len).length ≤ 2 ^ 64 := by
    rw [hlen, List.length_drop]; omega
  rw [L.ptsTo_append h2, hlen]

theorem ptsToG_remerge_suffix_eq {base addrR : BitVec 64} {dq : Dfrac}
    {bs newMid outBs : List (BitVec 8)} {off : Nat}
    (hoff : off ≤ bs.length) (h64 : bs.length ≤ 2 ^ 64)
    (haddr : base + BitVec.ofNat 64 off = addrR)
    (hlen : newMid.length = bs.length - off)
    (hout : bs.take off ++ newMid = outBs) :
    L.sepConj (L.ptsTo base dq (bs.take off)) (L.ptsTo addrR dq newMid) =
      L.ptsTo base dq outBs := by
  subst haddr; subst hout
  have h1 : (bs.take off).length = off := List.length_take_of_le hoff
  have h2 : (bs.take off).length + newMid.length ≤ 2 ^ 64 := by omega
  rw [L.ptsTo_append h2, h1]

theorem ptsToG_remerge_mid_eq {base addrR sufAddr : BitVec 64} {dq : Dfrac}
    {bs newMid outBs : List (BitVec 8)} {off len : Nat}
    (hbnd : off + len ≤ bs.length) (h64 : bs.length ≤ 2 ^ 64)
    (haddr : base + BitVec.ofNat 64 off = addrR)
    (hsuf : base + BitVec.ofNat 64 (off + len) = sufAddr)
    (hlen : newMid.length = len)
    (hout : bs.take off ++ newMid ++ bs.drop (off + len) = outBs) :
    L.sepConj (L.ptsTo base dq (bs.take off))
      (L.sepConj (L.ptsTo addrR dq newMid)
        (L.ptsTo sufAddr dq (bs.drop (off + len)))) =
      L.ptsTo base dq outBs := by
  subst haddr; subst hsuf; subst hout
  have h1 : (bs.take off).length = off := List.length_take_of_le (by omega)
  have h12_len : (bs.take off ++ newMid).length = off + len := by
    rw [List.length_append, h1, hlen]
  have h12 : (bs.take off).length + newMid.length ≤ 2 ^ 64 := by omega
  have h123 : (bs.take off ++ newMid).length + (bs.drop (off + len)).length ≤ 2 ^ 64 := by
    rw [h12_len, List.length_drop]; omega
  rw [L.ptsTo_append h123, L.ptsTo_append h12, h1, h12_len, L.sepConj_assoc]

theorem ptsToUninitG_remerge_eq {base addr2 : BitVec 64} {m n outCap : Nat}
    (h64 : outCap ≤ 2 ^ 64)
    (haddr : base + BitVec.ofNat 64 m = addr2)
    (hsum : m + n = outCap) :
    L.sepConj (L.ptsToUninit base m) (L.ptsToUninit addr2 n) = L.ptsToUninit base outCap := by
  subst haddr; subst hsum
  exact (L.ptsToUninit_add h64).symm

theorem ptsToG_carve_prefix (baseL addrR sufAddr : BitVec 64) (dqL dqR : Dfrac)
    (bsL bsR : List (BitVec 8)) (len : Nat) (P : Prop_)
    (heqP : P = L.ptsTo baseL dqL bsL)
    (haddr : baseL = addrR) (hdq : dqL = dqR)
    (hsuf : baseL + BitVec.ofNat 64 len = sufAddr)
    (hle : len ≤ bsL.length) (hbs : bsL.take len = bsR) :
    L.Entails P (L.sepConj (L.ptsTo addrR dqR bsR) (L.ptsTo sufAddr dqL (bsL.drop len))) := by
  subst heqP; exact spatialG_ptsTo_carve_prefix haddr hdq hsuf hle hbs

theorem ptsToG_carve_suffix (baseL addrR : BitVec 64) (dqL dqR : Dfrac)
    (bsL bsR : List (BitVec 8)) (off : Nat) (P : Prop_)
    (heqP : P = L.ptsTo baseL dqL bsL)
    (haddr : baseL + BitVec.ofNat 64 off = addrR) (hdq : dqL = dqR)
    (hle : off ≤ bsL.length) (hbs : bsL.drop off = bsR) :
    L.Entails P (L.sepConj (L.ptsTo addrR dqR bsR) (L.ptsTo baseL dqL (bsL.take off))) := by
  subst heqP; exact spatialG_ptsTo_carve_suffix haddr hdq hle hbs

theorem ptsToG_carve_mid (baseL addrR sufAddr : BitVec 64) (dqL dqR : Dfrac)
    (bsL bsR : List (BitVec 8)) (off len sufOff : Nat) (P : Prop_)
    (heqP : P = L.ptsTo baseL dqL bsL)
    (haddr : baseL + BitVec.ofNat 64 off = addrR) (hdq : dqL = dqR)
    (hsufOff : off + len = sufOff) (hsuf : baseL + BitVec.ofNat 64 sufOff = sufAddr)
    (hle : sufOff ≤ bsL.length) (hbs : (bsL.drop off).take len = bsR) :
    L.Entails P
      (L.sepConj (L.ptsTo addrR dqR bsR)
        (L.sepConj (L.ptsTo baseL dqL (bsL.take off))
          (L.ptsTo sufAddr dqL (bsL.drop sufOff)))) := by
  subst heqP; exact spatialG_ptsTo_carve_mid haddr hdq hsufOff hsuf hle hbs

theorem ptsToUninitG_carve_prefix (baseL addrR sufAddr : BitVec 64)
    (capL len remCap : Nat) (P : Prop_)
    (heqP : P = L.ptsToUninit baseL capL)
    (haddr : baseL = addrR) (hsuf : baseL + BitVec.ofNat 64 len = sufAddr)
    (hle : len ≤ capL) (hrem : capL - len = remCap) :
    L.Entails P (L.sepConj (L.ptsToUninit addrR len) (L.ptsToUninit sufAddr remCap)) := by
  subst heqP; exact spatialG_ptsToUninit_carve_prefix haddr hsuf hle hrem

theorem ptsToUninitG_carve_suffix (baseL addrR : BitVec 64)
    (capL off len : Nat) (P : Prop_)
    (heqP : P = L.ptsToUninit baseL capL)
    (haddr : baseL + BitVec.ofNat 64 off = addrR) (heq : off + len = capL) :
    L.Entails P (L.sepConj (L.ptsToUninit addrR len) (L.ptsToUninit baseL off)) := by
  subst heqP; exact spatialG_ptsToUninit_carve_suffix haddr heq

theorem ptsToUninitG_carve_mid (baseL addrR sufAddr : BitVec 64)
    (capL off len sufOff remCap : Nat) (P : Prop_)
    (heqP : P = L.ptsToUninit baseL capL)
    (haddr : baseL + BitVec.ofNat 64 off = addrR)
    (hsufOff : off + len = sufOff) (hsuf : baseL + BitVec.ofNat 64 sufOff = sufAddr)
    (hle : sufOff ≤ capL) (hrem : capL - sufOff = remCap) :
    L.Entails P
      (L.sepConj (L.ptsToUninit addrR len)
        (L.sepConj (L.ptsToUninit baseL off) (L.ptsToUninit sufAddr remCap))) := by
  subst heqP; exact spatialG_ptsToUninit_carve_mid haddr hsufOff hsuf hle hrem

theorem ptsToG_whole_eq (baseL addrR : BitVec 64) (dqL dqR : Dfrac)
    (bsL bsR : List (BitVec 8)) (P : Prop_)
    (heqP : P = L.ptsTo baseL dqL bsL)
    (haddr : baseL = addrR) (hdq : dqL = dqR) (hbs : bsL = bsR) :
    L.Entails P (L.ptsTo addrR dqR bsR) := by
  subst heqP; exact spatialG_ptsTo_whole_eq haddr hdq hbs

theorem ptsToUninitG_whole_eq (baseL addrR : BitVec 64)
    (capL lenR : Nat) (P : Prop_)
    (heqP : P = L.ptsToUninit baseL capL)
    (haddr : baseL = addrR) (hlen : capL = lenR) :
    L.Entails P (L.ptsToUninit addrR lenR) := by
  subst heqP; exact spatialG_ptsToUninit_whole_eq haddr hlen

/-! ## 4. `sepBigG` Flattening, Permutation, Carving, & `sep_rw` Combinators -/

theorem emp_eq_sepBigG_nil : L.emp = sepBigG (L := L) [] := rfl

theorem sepConj_eq_sepBigG_pair (P Q : Prop_) :
    L.sepConj P Q = sepBigG (L := L) [P, Q] := by
  simp [sepBigG, IpmLogic.sepConj_emp]

theorem flattenG_emp (acc : List Prop_) :
    L.sepConj L.emp (sepBigG (L := L) acc) = sepBigG (L := L) acc :=
  L.emp_sepConj _

theorem flattenG_atom (P : Prop_) (acc : List Prop_) :
    L.sepConj P (sepBigG (L := L) acc) = sepBigG (L := L) (P :: acc) := rfl

theorem flattenG_sepConj (P Q : Prop_) (acc mid out : List Prop_)
    (hq : L.sepConj Q (sepBigG (L := L) acc) = sepBigG (L := L) mid)
    (hp : L.sepConj P (sepBigG (L := L) mid) = sepBigG (L := L) out) :
    L.sepConj (L.sepConj P Q) (sepBigG (L := L) acc) = sepBigG (L := L) out := by
  rw [L.sepConj_assoc, hq, hp]

theorem flattenG_top (P : Prop_) (out : List Prop_)
    (h : L.sepConj P (sepBigG (L := L) []) = sepBigG (L := L) out) :
    P = sepBigG (L := L) out :=
  (IpmLogic.sepConj_emp P).symm.trans h

theorem unflattenG_cons (P : Prop_) (ps : List Prop_) (R : Prop_)
    (h : sepBigG (L := L) ps = R) :
    sepBigG (L := L) (P :: ps) = L.sepConj P R :=
  congrArg (L.sepConj P) h

theorem sepBigG_pull_head (P : Prop_) (ps : List Prop_) :
    sepBigG (L := L) (P :: ps) = L.sepConj P (sepBigG (L := L) ps) := rfl

theorem sepBigG_pull_tail (Q P : Prop_) (ps qs : List Prop_)
    (h : sepBigG (L := L) ps = L.sepConj P (sepBigG (L := L) qs)) :
    sepBigG (L := L) (Q :: ps) = L.sepConj P (sepBigG (L := L) (Q :: qs)) := by
  rw [sepBigG_cons, h, IpmLogic.sepConj_left_comm, ← sepBigG_cons]

/-- Pull the element at index `i` of `ps` to the front of `sepBigG ps`. -/
theorem sepBigG_eraseIdx_eq {ps : List Prop_} (i : Nat) (hi : i < ps.length) :
    sepBigG (L := L) ps = L.sepConj ps[i] (sepBigG (L := L) (ps.eraseIdx i)) := by
  induction ps generalizing i with
  | nil => cases hi
  | cons P qs ih =>
    cases i with
    | zero => rfl
    | succ j =>
      have hj : j < qs.length := Nat.lt_of_succ_lt_succ hi
      simp only [List.getElem_cons_succ, List.eraseIdx_cons_succ]
      exact sepBigG_pull_tail P qs[j] qs (qs.eraseIdx j) (ih j hj)

/-- Duplicate a persistent atom `C` pulled from `ps` without removing it from `sepBigG ps`. -/
theorem sepBigG_dup_of_pull (ps qs : List Prop_) (C : Prop_) (hp : L.Persistent C)
    (h : sepBigG (L := L) ps = L.sepConj C (sepBigG (L := L) qs)) :
    sepBigG (L := L) ps = L.sepConj C (sepBigG (L := L) ps) := by
  calc sepBigG (L := L) ps
    _ = L.sepConj C (sepBigG (L := L) qs) := h
    _ = L.sepConj C (L.sepConj C (sepBigG (L := L) qs)) := pers_dup_leftG C (sepBigG qs) hp
    _ = L.sepConj C (sepBigG (L := L) ps) := by rw [← h]

/-- Duplicate a persistent atom at index `i` of `ps` to the front of `sepBigG ps`. -/
theorem sepBigG_dupIdx_eq {ps : List Prop_} (i : Nat) (hi : i < ps.length)
    (hp : L.Persistent ps[i]) :
    sepBigG (L := L) ps = L.sepConj ps[i] (sepBigG (L := L) ps) :=
  sepBigG_dup_of_pull ps (ps.eraseIdx i) ps[i] hp (sepBigG_eraseIdx_eq i hi)

theorem sepBigG_affine_elim (ps : List Prop_) : L.Entails (sepBigG (L := L) ps) L.emp :=
  IpmLogic.affine_elim _

theorem sep_eq_of_sepBigG (LHS RHS : Prop_) (ps qs : List Prop_)
    (hL : LHS = sepBigG (L := L) ps) (hR : RHS = sepBigG (L := L) qs)
    (h : sepBigG (L := L) ps = sepBigG (L := L) qs) :
    LHS = RHS :=
  hL.trans (h.trans hR.symm)

theorem sepBigG_perm_nil : sepBigG (L := L) [] = sepBigG (L := L) [] := rfl

theorem sepBigG_perm_cons (P : Prop_) (ps ps' qs : List Prop_)
    (hpull : sepBigG (L := L) ps = L.sepConj P (sepBigG (L := L) ps'))
    (hrest : sepBigG (L := L) ps' = sepBigG (L := L) qs) :
    sepBigG (L := L) ps = sepBigG (L := L) (P :: qs) := by
  rw [hpull, hrest, sepBigG_cons]

theorem sepBigG_perm_cons_eq (P Q : Prop_) (ps ps' qs : List Prop_)
    (hpull : sepBigG (L := L) ps = L.sepConj P (sepBigG (L := L) ps'))
    (heq : P = Q)
    (hrest : sepBigG (L := L) ps' = sepBigG (L := L) qs) :
    sepBigG (L := L) ps = sepBigG (L := L) (Q :: qs) := by
  rw [hpull, heq, hrest, sepBigG_cons]

theorem entailsG_lhs_eq (LHS P FullRHS : Prop_)
    (hL : LHS = P) (h : L.Entails P FullRHS) :
    L.Entails LHS FullRHS :=
  L.entails_trans (IpmLogic.entails_of_eq hL) h

theorem entailsG_rhs_eq (P RHS Q : Prop_)
    (hR : RHS = Q) (h : L.Entails P Q) :
    L.Entails P RHS :=
  L.entails_trans h (IpmLogic.entails_of_eq hR.symm)

theorem entailsG_bupd_rhs_eq (P RHS Q : Prop_)
    (hR : RHS = Q) (h : L.Entails P (L.bupd Q)) :
    L.Entails P (L.bupd RHS) :=
  L.entails_trans h (L.bupd_mono (IpmLogic.entails_of_eq hR.symm))

theorem sepBigG_extract_false (ps ps' : List Prop_) (FullRHS : Prop_)
    (hpull : sepBigG (L := L) ps = L.sepConj (L.pure False) (sepBigG (L := L) ps')) :
    L.Entails (sepBigG (L := L) ps) FullRHS := by
  rw [hpull]; exact L.pure_sepConj_elim_left False.elim

theorem sepBigG_drop_true (ps ps' : List Prop_) (FullRHS : Prop_)
    (hpull : sepBigG (L := L) ps = L.sepConj (L.pure True) (sepBigG (L := L) ps'))
    (h : L.Entails (sepBigG (L := L) ps') FullRHS) :
    L.Entails (sepBigG (L := L) ps) FullRHS := by
  rw [hpull, L.pure_true, L.emp_sepConj]; exact h

theorem sepBigG_extract_pure (ps ps' : List Prop_) (φ : Prop) (FullRHS : Prop_)
    (hpull : sepBigG (L := L) ps = L.sepConj (L.pure φ) (sepBigG (L := L) ps'))
    (h : φ → L.Entails (sepBigG (L := L) ps') FullRHS) :
    L.Entails (sepBigG (L := L) ps) FullRHS :=
  L.entails_trans (IpmLogic.entails_of_eq hpull) (L.pure_sepConj_elim_left h)

theorem dropG_cons_true_plain (ps qs : List Prop_)
    (hrest : L.Entails (sepBigG (L := L) ps) (sepBigG (L := L) qs)) :
    L.Entails (sepBigG (L := L) ps) (sepBigG (L := L) (L.pure True :: qs)) := by
  rw [sepBigG_cons]; exact L.pure_sepConj_intro_left True.intro hrest

theorem dropG_cons_true_bupd (ps qs : List Prop_)
    (hrest : L.Entails (sepBigG (L := L) ps) (L.bupd (sepBigG (L := L) qs))) :
    L.Entails (sepBigG (L := L) ps) (L.bupd (sepBigG (L := L) (L.pure True :: qs))) := by
  rw [sepBigG_cons]
  exact L.entails_trans (L.pure_sepConj_intro_left True.intro hrest) (IpmLogic.bupd_frame_l _ _)

theorem cancelG_cons_plain (P Q : Prop_) (ps ps' qs : List Prop_)
    (hpull : sepBigG (L := L) ps = L.sepConj P (sepBigG (L := L) ps'))
    (heq : P = Q)
    (hrest : L.Entails (sepBigG (L := L) ps') (sepBigG (L := L) qs)) :
    L.Entails (sepBigG (L := L) ps) (sepBigG (L := L) (Q :: qs)) := by
  rw [hpull, heq, sepBigG_cons]; exact IpmLogic.sepConj_mono_right Q hrest

theorem cancelG_cons_bupd (P Q : Prop_) (ps ps' qs : List Prop_)
    (hpull : sepBigG (L := L) ps = L.sepConj P (sepBigG (L := L) ps'))
    (heq : P = Q)
    (hrest : L.Entails (sepBigG (L := L) ps') (L.bupd (sepBigG (L := L) qs))) :
    L.Entails (sepBigG (L := L) ps) (L.bupd (sepBigG (L := L) (Q :: qs))) := by
  rw [hpull, heq, sepBigG_cons]
  exact L.entails_trans (IpmLogic.sepConj_mono_right Q hrest) (IpmLogic.bupd_frame_l Q _)

theorem splitG_cons_pure_plain (ps qs : List Prop_) (ψ : Prop)
    (hψ : ψ) (hrest : L.Entails (sepBigG (L := L) ps) (sepBigG (L := L) qs)) :
    L.Entails (sepBigG (L := L) ps) (sepBigG (L := L) (L.pure ψ :: qs)) := by
  rw [sepBigG_cons]; exact L.pure_sepConj_intro_left hψ hrest

theorem splitG_cons_pure_bupd (ps qs : List Prop_) (ψ : Prop)
    (hψ : ψ) (hrest : L.Entails (sepBigG (L := L) ps) (L.bupd (sepBigG (L := L) qs))) :
    L.Entails (sepBigG (L := L) ps) (L.bupd (sepBigG (L := L) (L.pure ψ :: qs))) := by
  rw [sepBigG_cons]
  exact L.entails_trans (L.pure_sepConj_intro_left hψ hrest) (IpmLogic.bupd_frame_l _ _)

theorem frameG_cons_stackBelow_plain (spL spR : BitVec 64) (cap need : Nat)
    (P Q : Prop_) (ps ps' qs : List Prop_)
    (hpull : sepBigG (L := L) ps = L.sepConj P (sepBigG (L := L) ps'))
    (heqP : P = StackBelowG (L := L) spL cap)
    (heqQ : StackBelowG (L := L) spR need = Q)
    (hsp : spL = spR) (hle : need ≤ cap)
    (hrest : L.Entails (sepBigG (L := L) ps') (sepBigG (L := L) qs)) :
    L.Entails (sepBigG (L := L) ps) (sepBigG (L := L) (Q :: qs)) := by
  rw [hpull, heqP, sepBigG_cons, ← heqQ, ← hsp]
  exact L.sepConj_mono (stackBelowG_shrink hle) hrest

theorem frameG_cons_stackBelow_bupd (spL spR : BitVec 64) (cap need : Nat)
    (P Q : Prop_) (ps ps' qs : List Prop_)
    (hpull : sepBigG (L := L) ps = L.sepConj P (sepBigG (L := L) ps'))
    (heqP : P = StackBelowG (L := L) spL cap)
    (heqQ : StackBelowG (L := L) spR need = Q)
    (hsp : spL = spR) (hle : need ≤ cap)
    (hrest : L.Entails (sepBigG (L := L) ps') (L.bupd (sepBigG (L := L) qs))) :
    L.Entails (sepBigG (L := L) ps) (L.bupd (sepBigG (L := L) (Q :: qs))) := by
  rw [hpull, heqP, sepBigG_cons, ← heqQ, ← hsp]
  exact L.entails_trans (L.sepConj_mono (stackBelowG_shrink hle) hrest) (IpmLogic.bupd_frame_l _ _)

theorem frameG_cons_ptsTo_persist_bupd (addrL addrR : BitVec 64) (dq : Dfrac)
    (bsL bsR : List (BitVec 8)) (P Q : Prop_) (ps ps' qs : List Prop_)
    (hpull : sepBigG (L := L) ps = L.sepConj P (sepBigG (L := L) ps'))
    (heqP : P = L.ptsTo addrL dq bsL)
    (heqQ : L.ptsTo addrR .discarded bsR = Q)
    (haddr : addrL = addrR) (hbs : bsL = bsR)
    (hrest : L.Entails (sepBigG (L := L) ps') (L.bupd (sepBigG (L := L) qs))) :
    L.Entails (sepBigG (L := L) ps) (L.bupd (sepBigG (L := L) (Q :: qs))) := by
  rw [hpull, heqP, sepBigG_cons, ← heqQ, ← haddr, ← hbs]
  exact L.entails_trans (L.sepConj_mono (L.ptsTo_persist addrL dq bsL) hrest) (L.bupd_sepConj _ _)

theorem frameG_cons_ptsTo_uninit_bupd (addrL addrR : BitVec 64)
    (bs : List (BitVec 8)) (len : Nat) (P Q : Prop_) (ps ps' qs : List Prop_)
    (hpull : sepBigG (L := L) ps = L.sepConj P (sepBigG (L := L) ps'))
    (heqP : P = L.ptsTo addrL .full bs)
    (heqQ : L.ptsToUninit addrR len = Q)
    (haddr : addrL = addrR) (hlen : bs.length = len)
    (hrest : L.Entails (sepBigG (L := L) ps') (L.bupd (sepBigG (L := L) qs))) :
    L.Entails (sepBigG (L := L) ps) (L.bupd (sepBigG (L := L) (Q :: qs))) := by
  rw [hpull, heqP, sepBigG_cons, ← heqQ, ← haddr, ← hlen]
  exact L.entails_trans (L.sepConj_mono (L.ptsTo_uninit_of_full addrL bs) hrest) (L.bupd_sepConj _ _)

theorem carveG_cons_0_plain (P Q : Prop_) (ps lin qs : List Prop_)
    (hpull : sepBigG (L := L) ps = L.sepConj P (sepBigG (L := L) lin))
    (hcarve : L.Entails P Q)
    (hrest : L.Entails (sepBigG (L := L) lin) (sepBigG (L := L) qs)) :
    L.Entails (sepBigG (L := L) ps) (sepBigG (L := L) (Q :: qs)) := by
  rw [hpull, sepBigG_cons]; exact L.sepConj_mono hcarve hrest

theorem carveG_cons_1_plain (P Q R1 : Prop_) (ps lin qs : List Prop_)
    (hpull : sepBigG (L := L) ps = L.sepConj P (sepBigG (L := L) lin))
    (hcarve : L.Entails P (L.sepConj Q R1))
    (hrest : L.Entails (sepBigG (L := L) (R1 :: lin)) (sepBigG (L := L) qs)) :
    L.Entails (sepBigG (L := L) ps) (sepBigG (L := L) (Q :: qs)) := by
  rw [hpull, sepBigG_cons]
  rw [sepBigG_cons] at hrest
  refine L.entails_trans (IpmLogic.sepConj_mono_left _ hcarve) ?_
  rw [L.sepConj_assoc]
  exact IpmLogic.sepConj_mono_right Q hrest

theorem carveG_cons_2_plain (P Q R1 R2 : Prop_) (ps lin qs : List Prop_)
    (hpull : sepBigG (L := L) ps = L.sepConj P (sepBigG (L := L) lin))
    (hcarve : L.Entails P (L.sepConj Q (L.sepConj R1 R2)))
    (hrest : L.Entails (sepBigG (L := L) (R1 :: R2 :: lin)) (sepBigG (L := L) qs)) :
    L.Entails (sepBigG (L := L) ps) (sepBigG (L := L) (Q :: qs)) := by
  rw [hpull, sepBigG_cons]
  rw [sepBigG_cons, sepBigG_cons] at hrest
  refine L.entails_trans (IpmLogic.sepConj_mono_left _ hcarve) ?_
  rw [L.sepConj_assoc, L.sepConj_assoc]
  exact IpmLogic.sepConj_mono_right Q hrest

theorem carveG_cons_0_bupd (P Q : Prop_) (ps lin qs : List Prop_)
    (hpull : sepBigG (L := L) ps = L.sepConj P (sepBigG (L := L) lin))
    (hcarve : L.Entails P (L.bupd Q))
    (hrest : L.Entails (sepBigG (L := L) lin) (L.bupd (sepBigG (L := L) qs))) :
    L.Entails (sepBigG (L := L) ps) (L.bupd (sepBigG (L := L) (Q :: qs))) := by
  rw [hpull, sepBigG_cons]
  exact L.entails_trans (L.sepConj_mono hcarve hrest) (L.bupd_sepConj Q _)

theorem carveG_cons_1_bupd (P Q R1 : Prop_) (ps lin qs : List Prop_)
    (hpull : sepBigG (L := L) ps = L.sepConj P (sepBigG (L := L) lin))
    (hcarve : L.Entails P (L.bupd (L.sepConj Q R1)))
    (hrest : L.Entails (sepBigG (L := L) (R1 :: lin)) (L.bupd (sepBigG (L := L) qs))) :
    L.Entails (sepBigG (L := L) ps) (L.bupd (sepBigG (L := L) (Q :: qs))) := by
  rw [hpull, sepBigG_cons]
  rw [sepBigG_cons] at hrest
  refine L.entails_trans (IpmLogic.sepConj_mono_left _ hcarve) ?_
  refine L.entails_trans (L.bupd_frame_r (L.sepConj Q R1) _) ?_
  apply bupd_bindG
  rw [L.sepConj_assoc]
  exact L.entails_trans (IpmLogic.sepConj_mono_right Q hrest) (IpmLogic.bupd_frame_l Q _)

theorem carveG_cons_2_bupd (P Q R1 R2 : Prop_) (ps lin qs : List Prop_)
    (hpull : sepBigG (L := L) ps = L.sepConj P (sepBigG (L := L) lin))
    (hcarve : L.Entails P (L.bupd (L.sepConj Q (L.sepConj R1 R2))))
    (hrest : L.Entails (sepBigG (L := L) (R1 :: R2 :: lin)) (L.bupd (sepBigG (L := L) qs))) :
    L.Entails (sepBigG (L := L) ps) (L.bupd (sepBigG (L := L) (Q :: qs))) := by
  rw [hpull, sepBigG_cons]
  rw [sepBigG_cons, sepBigG_cons] at hrest
  refine L.entails_trans (IpmLogic.sepConj_mono_left _ hcarve) ?_
  refine L.entails_trans (L.bupd_frame_r (L.sepConj Q (L.sepConj R1 R2)) _) ?_
  apply bupd_bindG
  rw [L.sepConj_assoc, L.sepConj_assoc]
  exact L.entails_trans (IpmLogic.sepConj_mono_right Q hrest) (IpmLogic.bupd_frame_l Q _)

theorem finishG_bupd_emp (ps : List Prop_) :
    L.Entails (sepBigG (L := L) ps) (L.bupd (sepBigG (L := L) [])) :=
  L.entails_trans (sepBigG_affine_elim ps) (L.bupd_intro L.emp)

theorem finishG_residual_plain (ps qs : List Prop_) (LHS_rem RHS_rem : Prop_)
    (hL : sepBigG (L := L) ps = LHS_rem) (hR : sepBigG (L := L) qs = RHS_rem)
    (h : L.Entails LHS_rem RHS_rem) :
    L.Entails (sepBigG (L := L) ps) (sepBigG (L := L) qs) := by
  rw [hL, hR]; exact h

theorem finishG_residual_bupd (ps qs : List Prop_) (LHS_rem RHS_rem : Prop_)
    (hL : sepBigG (L := L) ps = LHS_rem) (hR : sepBigG (L := L) qs = RHS_rem)
    (h : L.Entails LHS_rem (L.bupd RHS_rem)) :
    L.Entails (sepBigG (L := L) ps) (L.bupd (sepBigG (L := L) qs)) := by
  rw [hL, hR]; exact h

theorem pullG_multi_nil (ps : List Prop_) :
    sepBigG (L := L) ps = L.sepConj (sepBigG (L := L) []) (sepBigG (L := L) ps) := by
  rw [sepBigG_nil, L.emp_sepConj]

theorem pullG_multi_cons (P A : Prop_) (ps ps' as_ rem : List Prop_)
    (hpull : sepBigG (L := L) ps = L.sepConj P (sepBigG (L := L) ps'))
    (heq : P = A)
    (hrest : sepBigG (L := L) ps' = L.sepConj (sepBigG (L := L) as_) (sepBigG (L := L) rem)) :
    sepBigG (L := L) ps = L.sepConj (sepBigG (L := L) (A :: as_)) (sepBigG (L := L) rem) := by
  rw [hpull, heq, hrest, sepBigG_cons, L.sepConj_assoc]

theorem pullG_multi_finish (lhs target frameExpr : Prop_) (ps as_ rem : List Prop_)
    (hLhs : lhs = sepBigG (L := L) ps)
    (hTarget : target = sepBigG (L := L) as_)
    (hFrame : sepBigG (L := L) rem = frameExpr)
    (h : sepBigG (L := L) ps = L.sepConj (sepBigG (L := L) as_) (sepBigG (L := L) rem)) :
    lhs = L.sepConj target frameExpr := by
  rw [hLhs, hTarget, ← hFrame, h]

theorem rwG_eq_step (lhs A B Frame newBig lhs' : Prop_)
    (hpull : lhs = L.sepConj A Frame)
    (hEq : A = B)
    (hFlat : L.sepConj B Frame = newBig)
    (hUn : newBig = lhs') :
    lhs = lhs' := by
  rw [hpull, hEq, hFlat, hUn]

theorem rwG_entails_step (lhs A B Frame newBig lhs' : Prop_)
    (hpull : lhs = L.sepConj A Frame)
    (hImp : L.Entails A B)
    (hFlat : L.sepConj B Frame = newBig)
    (hUn : newBig = lhs') :
    L.Entails lhs lhs' := by
  rw [hpull, ← hUn, ← hFlat]
  exact IpmLogic.sepConj_mono_left Frame hImp

theorem rwG_bupd_step (lhs A B Frame newBig lhs' : Prop_)
    (hpull : lhs = L.sepConj A Frame)
    (hUpd : L.Entails A (L.bupd B))
    (hFlat : L.sepConj B Frame = newBig)
    (hUn : newBig = lhs') :
    L.Entails lhs (L.bupd lhs') := by
  rw [hpull, ← hUn, ← hFlat]
  exact L.entails_trans (IpmLogic.sepConj_mono_left Frame hUpd) (L.bupd_frame_r B Frame)

omit L in
theorem goalG_lhs_eq_of_eq (lhs lhs' rhs : Prop_)
    (h : lhs = lhs') (g : lhs' = rhs) : lhs = rhs :=
  h.trans g

omit L in
theorem goalG_rhs_eq_of_eq (lhs rhs rhs' : Prop_)
    (h : rhs = rhs') (g : lhs = rhs') : lhs = rhs :=
  g.trans h.symm

theorem goalG_bupd_trans (lhs lhs' rhs : Prop_)
    (h1 : L.Entails lhs (L.bupd lhs')) (h2 : L.Entails lhs' (L.bupd rhs)) :
    L.Entails lhs (L.bupd rhs) :=
  L.entails_trans h1 (bupd_bindG h2)

end GenericMemBridge

end AtomSep

end
