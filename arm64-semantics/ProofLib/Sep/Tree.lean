/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Pure.Bytes
public meta import Lean
public meta import AsmCore.Pure.Bytes
public meta import ProofLib.Core.Dfrac

/-!
# Architecture-Neutral Balanced Spatial Reflection Trees & Fast Ground Disjointness (`ProofLib.Sep.Tree`)

- **Layer / Role**: Untrusted separation-logic proof automation (`ProofLib:Proof`, zero ISA-specific imports).
- **Purpose**: Provides `SepAlgebra`, `PolySepTree`, `SepOpsNames` + `sepOpsExt` multi-logic registry,
  `MetaSepTree` with `O(log n)` leaf extraction/insertion, `O(1)` ground-constant fast-rejection,
  and hash-bucketed spatial atom indexing (`AtomIndex`) for `50–120+`-atom frames.
-/

public section

namespace AtomSep

/-! ### Static Byte-List Length & `Nat.ble` Fast Proof Combinators -/

theorem byteLen_nil : ([] : List (BitVec 8)).length = 0 := rfl

theorem byteLen_cons (b : BitVec 8) (bs : List (BitVec 8)) (n : Nat) (s : Nat)
    (h : bs.length = n) (hs : n + 1 = s) :
    (b :: bs).length = s := by
  rw [List.length_cons, h, hs]

theorem byteLen_replicate (n : Nat) (b : BitVec 8) :
    (List.replicate n b).length = n :=
  List.length_replicate

theorem byteLen_append (a b : List (BitVec 8)) (m n s : Nat)
    (ha : a.length = m) (hb : b.length = n) (hs : m + n = s) :
    (a ++ b).length = s := by
  rw [List.length_append, ha, hb, hs]

theorem byteLen_take (k : Nat) (bs : List (BitVec 8)) (m r : Nat)
    (hb : bs.length = m) (hr : Nat.min k m = r) :
    (bs.take k).length = r := by
  rw [List.length_take, hb]
  exact hr

theorem byteLen_drop (k : Nat) (bs : List (BitVec 8)) (m r : Nat)
    (hb : bs.length = m) (hr : m - k = r) :
    (bs.drop k).length = r := by
  rw [List.length_drop, hb, hr]

theorem byteLen_leBytes16 (v : BitVec 16) : (AsmCore.leBytes16 v).length = 2 := rfl
theorem byteLen_leBytes32 (v : BitVec 32) : (AsmCore.leBytes32 v).length = 4 := rfl
theorem byteLen_leBytes64 (v : BitVec 64) : (AsmCore.leBytes64 v).length = 8 := rfl
theorem byteLen_leBytes128 (v : BitVec 128) : (AsmCore.leBytes128 v).length = 16 := rfl

theorem nat_le_of_ble_eq_true (a b : Nat) (h : Nat.ble a b = true) : a ≤ b :=
  Nat.le_of_ble_eq_true h

theorem nat_le_of_rhs_eq (a b c : Nat) (hEq : b = c) (hle : a ≤ c) : a ≤ b :=
  hEq ▸ hle

theorem nat_eq_of_lhs_eq (a b c : Nat) (hEq : a = b) (hbc : b = c) : a = c :=
  hEq.trans hbc

theorem byteReplicate_take_eq (n m mR : Nat) (x y : BitVec 8)
    (hm : m = mR) (hx : x = y) (hble : Nat.ble mR n = true) :
    List.take m (List.replicate n x) = List.replicate mR y := by
  subst hm; subst hx
  have hle : m ≤ n := Nat.le_of_ble_eq_true hble
  rw [List.take_replicate, Nat.min_eq_left hle]

theorem byteReplicate_drop_eq (n k mR : Nat) (x y : BitVec 8)
    (hm : n - k = mR) (hx : x = y) :
    List.drop k (List.replicate n x) = List.replicate mR y := by
  subst hm; subst hx
  exact List.drop_replicate

theorem byteReplicate_drop_take_eq (n k m mR : Nat) (x y : BitVec 8)
    (hm : m = mR) (hx : x = y) (hble : Nat.ble (k + mR) n = true) :
    List.take m (List.drop k (List.replicate n x)) = List.replicate mR y := by
  subst hm; subst hx
  have hle : k + m ≤ n := Nat.le_of_ble_eq_true hble
  have hmLe : m ≤ n - k := by omega
  rw [List.drop_replicate, List.take_replicate, Nat.min_eq_left hmLe]

/-! ### Generic Separation-Algebra Reflection Kit (`SepAlgebra`, `PolySepTree`) -/

/-- Minimal BI algebra bundle allowing any separation-logic proposition type (`Prop_`) to
    instantiate all `SepTree`, `sepBig`, and `sep_rw` kernel combinators in one line each
    for registration via `SepOpsNames`. -/
structure SepAlgebra where
  Prop_ : Type
  Entails : Prop_ → Prop_ → Prop
  emp : Prop_
  pure : Prop → Prop_
  sepConj : Prop_ → Prop_ → Prop_
  bupd : Prop_ → Prop_
  Persistent : Prop_ → Prop
  entails_refl : ∀ (P : Prop_), Entails P P
  entails_trans : ∀ {P Q R : Prop_}, Entails P Q → Entails Q R → Entails P R
  entails_antisymm : ∀ {P Q : Prop_}, Entails P Q → Entails Q P → P = Q
  sepConj_assoc : ∀ (P Q R : Prop_), sepConj (sepConj P Q) R = sepConj P (sepConj Q R)
  sepConj_comm : ∀ (P Q : Prop_), sepConj P Q = sepConj Q P
  emp_sepConj : ∀ (P : Prop_), sepConj emp P = P
  sepConj_mono : ∀ {P P' Q Q' : Prop_},
    Entails P P' → Entails Q Q' → Entails (sepConj P Q) (sepConj P' Q')
  sepConj_elim_left : ∀ (P Q : Prop_), Entails (sepConj P Q) P
  pure_true : pure True = emp
  pure_false_elim : ∀ (P Q : Prop_), Entails (sepConj (pure False) P) Q
  pure_sepConj_elim_left : ∀ {φ : Prop} {P Q : Prop_},
    (φ → Entails P Q) → Entails (sepConj (pure φ) P) Q
  pure_sepConj_intro_left : ∀ {φ : Prop} {P Q : Prop_},
    φ → Entails P Q → Entails P (sepConj (pure φ) Q)
  pers_dup_left : ∀ (C P : Prop_), Persistent C → sepConj C P = sepConj C (sepConj C P)
  bupd_intro : ∀ (P : Prop_), Entails P (bupd P)
  bupd_mono : ∀ {P Q : Prop_}, Entails P Q → Entails (bupd P) (bupd Q)
  bupd_idemp : ∀ (P : Prop_), Entails (bupd (bupd P)) (bupd P)
  bupd_frame_r : ∀ (P Q : Prop_), Entails (sepConj (bupd P) Q) (bupd (sepConj P Q))

/-- Polymorphic binary spatial reflection tree for any `SepAlgebra`. -/
inductive PolySepTree (α : Type) : Type where
  | empty : PolySepTree α
  | leaf (P : α) : PolySepTree α
  | node (l r : PolySepTree α) : PolySepTree α
  deriving Inhabited

/-- Interpret a `PolySepTree A.Prop_` as a `A.Prop_` assertion. -/
@[expose] def PolySepTree.eval (A : SepAlgebra) : PolySepTree A.Prop_ → A.Prop_
  | .empty => A.emp
  | .leaf P => P
  | .node l r => A.sepConj (l.eval A) (r.eval A)

/-- List-folded separating conjunction for any `SepAlgebra`. -/
@[expose] def polySepBig (A : SepAlgebra) : List A.Prop_ → A.Prop_
  | [] => A.emp
  | P :: rest => A.sepConj P (polySepBig A rest)

namespace SepAlgebra

theorem sepConj_emp (A : SepAlgebra) (P : A.Prop_) : A.sepConj P A.emp = P := by
  rw [A.sepConj_comm, A.emp_sepConj]

theorem sepConj_left_comm (A : SepAlgebra) (P Q R : A.Prop_) :
    A.sepConj P (A.sepConj Q R) = A.sepConj Q (A.sepConj P R) := by
  rw [← A.sepConj_assoc, A.sepConj_comm P Q, A.sepConj_assoc]

theorem entails_of_eq (A : SepAlgebra) {P Q : A.Prop_} (h : P = Q) : A.Entails P Q := by
  subst h; exact A.entails_refl P

theorem sepConj_mono_left (A : SepAlgebra) {P P' : A.Prop_} (Q : A.Prop_)
    (h : A.Entails P P') : A.Entails (A.sepConj P Q) (A.sepConj P' Q) :=
  A.sepConj_mono h (A.entails_refl Q)

theorem sepConj_mono_right (A : SepAlgebra) (P : A.Prop_) {Q Q' : A.Prop_}
    (h : A.Entails Q Q') : A.Entails (A.sepConj P Q) (A.sepConj P Q') :=
  A.sepConj_mono (A.entails_refl P) h

theorem affine_elim (A : SepAlgebra) (P : A.Prop_) : A.Entails P A.emp := by
  have h := A.sepConj_elim_left A.emp P; rwa [A.emp_sepConj] at h

theorem bupd_bind (A : SepAlgebra) {P Q : A.Prop_} (h : A.Entails P (A.bupd Q)) :
    A.Entails (A.bupd P) (A.bupd Q) :=
  A.entails_trans (A.bupd_mono h) (A.bupd_idemp Q)

theorem bupd_frame_l (A : SepAlgebra) (P Q : A.Prop_) :
    A.Entails (A.sepConj P (A.bupd Q)) (A.bupd (A.sepConj P Q)) := by
  rw [A.sepConj_comm P (A.bupd Q), A.sepConj_comm P Q]; exact A.bupd_frame_r Q P

-- Right-spine normalization
theorem sepRight_emp_l (A : SepAlgebra) (Q out : A.Prop_) (hq : Q = out) :
    A.sepConj A.emp Q = out := (A.emp_sepConj Q).trans hq

theorem sepRight_emp_r (A : SepAlgebra) (P out : A.Prop_) (hp : P = out) :
    A.sepConj P A.emp = out := (A.sepConj_emp P).trans hp

theorem sepRight_assoc (A : SepAlgebra) (a b c out : A.Prop_)
    (h : A.sepConj a (A.sepConj b c) = out) :
    A.sepConj (A.sepConj a b) c = out := (A.sepConj_assoc a b c).trans h

theorem sepRight_cons (A : SepAlgebra) (a Q R : A.Prop_) (hq : Q = R) :
    A.sepConj a Q = A.sepConj a R := congrArg (A.sepConj a) hq

-- List-based & direct balanced tree construction
theorem sepTree_bal_empty (A : SepAlgebra) (tailL : List A.Prop_) :
    polySepBig A tailL = A.sepConj (PolySepTree.empty.eval A) (polySepBig A tailL) :=
  (A.emp_sepConj (polySepBig A tailL)).symm

theorem sepTree_bal_leaf (A : SepAlgebra) (P : A.Prop_) (tailL : List A.Prop_) :
    polySepBig A (P :: tailL) = A.sepConj ((PolySepTree.leaf P).eval A) (polySepBig A tailL) := rfl

theorem sepTree_bal_join (A : SepAlgebra) (inL midL tailL : List A.Prop_)
    (l r : PolySepTree A.Prop_)
    (hl : polySepBig A inL = A.sepConj (l.eval A) (polySepBig A midL))
    (hr : polySepBig A midL = A.sepConj (r.eval A) (polySepBig A tailL)) :
    polySepBig A inL = A.sepConj ((PolySepTree.node l r).eval A) (polySepBig A tailL) := by
  dsimp only [PolySepTree.eval]; rw [hl, hr, A.sepConj_assoc]

theorem sepTree_bal_list (A : SepAlgebra) (ps : List A.Prop_) (t : PolySepTree A.Prop_)
    (hBal : polySepBig A ps = A.sepConj (t.eval A) (polySepBig A [])) :
    polySepBig A ps = t.eval A := by
  rw [hBal]; exact A.sepConj_emp (t.eval A)

theorem sepTree_bal_acc_empty (A : SepAlgebra) (acc : A.Prop_) :
    acc = A.sepConj (PolySepTree.empty.eval A) acc := (A.emp_sepConj acc).symm

theorem sepTree_bal_acc_leaf (A : SepAlgebra) (P acc : A.Prop_) :
    A.sepConj P acc = A.sepConj ((PolySepTree.leaf P).eval A) acc := rfl

theorem sepTree_bal_acc_last (A : SepAlgebra) (P : A.Prop_) :
    P = A.sepConj ((PolySepTree.leaf P).eval A) A.emp := (A.sepConj_emp P).symm

theorem sepTree_bal_acc_join (A : SepAlgebra) (inP midP tailP : A.Prop_)
    (l r : PolySepTree A.Prop_)
    (hl : inP = A.sepConj (l.eval A) midP) (hr : midP = A.sepConj (r.eval A) tailP) :
    inP = A.sepConj ((PolySepTree.node l r).eval A) tailP := by
  dsimp only [PolySepTree.eval]; rw [hl, hr, A.sepConj_assoc]

theorem sepTree_bal_acc_top (A : SepAlgebra) (inP : A.Prop_) (t : PolySepTree A.Prop_)
    (h : inP = A.sepConj (t.eval A) A.emp) : inP = t.eval A :=
  h.trans (A.sepConj_emp (t.eval A))

-- Unflattening
theorem sepTree_all_empty_empty (A : SepAlgebra) : PolySepTree.empty.eval A = A.emp := rfl

theorem sepTree_all_empty_node (A : SepAlgebra) (l r : PolySepTree A.Prop_)
    (hl : l.eval A = A.emp) (hr : r.eval A = A.emp) :
    (PolySepTree.node l r).eval A = A.emp := by
  dsimp only [PolySepTree.eval]; rw [hl, hr, A.emp_sepConj]

theorem sepTree_empty_cat (A : SepAlgebra) (acc : A.Prop_) :
    A.sepConj (PolySepTree.empty.eval A) acc = acc := A.emp_sepConj acc

theorem sepTree_leaf_cat (A : SepAlgebra) (P acc : A.Prop_) :
    A.sepConj ((PolySepTree.leaf P).eval A) acc = A.sepConj P acc := rfl

theorem sepTree_leaf_last (A : SepAlgebra) (P : A.Prop_) :
    A.sepConj ((PolySepTree.leaf P).eval A) A.emp = P := A.sepConj_emp P

theorem sepTree_node_cat (A : SepAlgebra) (l r : PolySepTree A.Prop_) (acc mid out : A.Prop_)
    (hr : A.sepConj (r.eval A) acc = mid) (hl : A.sepConj (l.eval A) mid = out) :
    A.sepConj ((PolySepTree.node l r).eval A) acc = out := by
  dsimp only [PolySepTree.eval]; rw [A.sepConj_assoc, hr, hl]

theorem sepTree_unflatten_top (A : SepAlgebra) (t : PolySepTree A.Prop_) (out : A.Prop_)
    (h : A.sepConj (t.eval A) A.emp = out) : t.eval A = out :=
  (A.sepConj_emp (t.eval A)).symm.trans h

-- Leaf extraction, duplication, & leftover insertion
theorem sepTree_pull_leaf (A : SepAlgebra) (P : A.Prop_) :
    (PolySepTree.leaf P).eval A = A.sepConj P (PolySepTree.empty.eval A) :=
  (A.sepConj_emp P).symm

theorem sepTree_pull_left (A : SepAlgebra) (P : A.Prop_) (l l' r : PolySepTree A.Prop_)
    (h : l.eval A = A.sepConj P (l'.eval A)) :
    (PolySepTree.node l r).eval A = A.sepConj P ((PolySepTree.node l' r).eval A) := by
  dsimp only [PolySepTree.eval]; rw [h, A.sepConj_assoc]

theorem sepTree_pull_right (A : SepAlgebra) (P : A.Prop_) (l r r' : PolySepTree A.Prop_)
    (h : r.eval A = A.sepConj P (r'.eval A)) :
    (PolySepTree.node l r).eval A = A.sepConj P ((PolySepTree.node l r').eval A) := by
  dsimp only [PolySepTree.eval]; rw [h, A.sepConj_left_comm]

theorem sepTree_pull_cons (A : SepAlgebra) (P Q : A.Prop_) (t0 t1 t2 : PolySepTree A.Prop_)
    (h1 : t0.eval A = A.sepConj P (t1.eval A))
    (h2 : t1.eval A = A.sepConj Q (t2.eval A)) :
    t0.eval A = A.sepConj (A.sepConj P Q) (t2.eval A) := by
  rw [h1, h2, ← A.sepConj_assoc]

theorem sepTree_dup_of_pull (A : SepAlgebra) (t t' : PolySepTree A.Prop_) (C : A.Prop_)
    (hp : A.Persistent C) (h : t.eval A = A.sepConj C (t'.eval A)) :
    t.eval A = A.sepConj C (t.eval A) :=
  h.trans ((A.pers_dup_left C (t'.eval A) hp).trans (congrArg (A.sepConj C) h.symm))

theorem sepTree_ins_empty (A : SepAlgebra) (R : A.Prop_) :
    A.sepConj R (PolySepTree.empty.eval A) = (PolySepTree.leaf R).eval A := A.sepConj_emp R

theorem sepTree_ins_pair (A : SepAlgebra) (R1 R2 : A.Prop_) :
    A.sepConj (A.sepConj R1 R2) (PolySepTree.empty.eval A) =
      (PolySepTree.node (PolySepTree.leaf R1) (PolySepTree.leaf R2)).eval A :=
  A.sepConj_emp (A.sepConj R1 R2)

theorem sepTree_ins_left (A : SepAlgebra) (Rem : A.Prop_) (l l' r : PolySepTree A.Prop_)
    (h : A.sepConj Rem (l.eval A) = l'.eval A) :
    A.sepConj Rem ((PolySepTree.node l r).eval A) = (PolySepTree.node l' r).eval A := by
  dsimp only [PolySepTree.eval]; rw [← A.sepConj_assoc, h]

theorem sepTree_ins_right (A : SepAlgebra) (Rem : A.Prop_) (l r r' : PolySepTree A.Prop_)
    (h : A.sepConj Rem (r.eval A) = r'.eval A) :
    A.sepConj Rem ((PolySepTree.node l r).eval A) = (PolySepTree.node l r').eval A := by
  dsimp only [PolySepTree.eval]; rw [A.sepConj_left_comm, h]

-- Pure extraction
theorem sepTree_extract_false (A : SepAlgebra) (t t' : PolySepTree A.Prop_) (FullRHS : A.Prop_)
    (hpull : t.eval A = A.sepConj (A.pure False) (t'.eval A)) :
    A.Entails (t.eval A) FullRHS := by
  rw [hpull]; exact A.pure_false_elim (t'.eval A) FullRHS

theorem sepTree_drop_true (A : SepAlgebra) (t t' : PolySepTree A.Prop_) (FullRHS : A.Prop_)
    (hpull : t.eval A = A.sepConj (A.pure True) (t'.eval A))
    (h : A.Entails (t'.eval A) FullRHS) :
    A.Entails (t.eval A) FullRHS := by
  rw [hpull, A.pure_true, A.emp_sepConj]; exact h

theorem sepTree_extract_pure (A : SepAlgebra) (t t' : PolySepTree A.Prop_) (φ : Prop)
    (FullRHS : A.Prop_)
    (hpull : t.eval A = A.sepConj (A.pure φ) (t'.eval A))
    (h : φ → A.Entails (t'.eval A) FullRHS) :
    A.Entails (t.eval A) FullRHS := by
  rw [hpull]; exact A.pure_sepConj_elim_left h

-- Equality permutation & multi-pull
theorem sepTree_step_eq (A : SepAlgebra) (P Q : A.Prop_) (inT outT : PolySepTree A.Prop_)
    (hpull : inT.eval A = A.sepConj P (outT.eval A)) (heq : P = Q) :
    inT.eval A = A.sepConj ((PolySepTree.leaf Q).eval A) (outT.eval A) := by
  dsimp only [PolySepTree.eval]; rw [hpull, heq]

theorem sepTree_comp_eq (A : SepAlgebra) (t0 t1 t2 qL qR : PolySepTree A.Prop_)
    (hL : t0.eval A = A.sepConj (qL.eval A) (t1.eval A))
    (hR : t1.eval A = A.sepConj (qR.eval A) (t2.eval A)) :
    t0.eval A = A.sepConj ((PolySepTree.node qL qR).eval A) (t2.eval A) := by
  dsimp only [PolySepTree.eval]; rw [hL, hR, A.sepConj_assoc]

theorem sepTree_close_perm_eq (A : SepAlgebra) (t0 tEnd qTree : PolySepTree A.Prop_)
    (hPerm : t0.eval A = A.sepConj (qTree.eval A) (tEnd.eval A))
    (hEmpty : tEnd.eval A = A.emp) :
    t0.eval A = qTree.eval A := by
  rw [hPerm, hEmpty, A.sepConj_emp]

theorem sepTree_finish_perm_eq (A : SepAlgebra) (lhs rhs : A.Prop_) (tL tR : PolySepTree A.Prop_)
    (hL : lhs = tL.eval A) (hR : rhs = tR.eval A) (hEq : tL.eval A = tR.eval A) :
    lhs = rhs := hL.trans (hEq.trans hR.symm)

theorem sepTree_pull_multi_empty (A : SepAlgebra) (lhs target frameExpr : A.Prop_)
    (tL : PolySepTree A.Prop_)
    (hL : lhs = tL.eval A) (hT : target = A.emp) (hF : tL.eval A = frameExpr) :
    lhs = A.sepConj target frameExpr := by
  rw [hL, hT, hF, A.emp_sepConj]

theorem sepTree_pull_multi_finish (A : SepAlgebra) (lhs target frameExpr : A.Prop_)
    (tL tT tRem : PolySepTree A.Prop_)
    (hL : lhs = tL.eval A) (hT : target = tT.eval A) (hF : tRem.eval A = frameExpr)
    (h : tL.eval A = A.sepConj (tT.eval A) (tRem.eval A)) :
    lhs = A.sepConj target frameExpr := by
  rw [hL, h, ← hT, ← hF]

-- Entailment & `bupd` step/comp/finish combinators
theorem sepTree_bupd_of_plain (A : SepAlgebra) (P Out : A.Prop_) (h : A.Entails P Out) :
    A.Entails P (A.bupd Out) := A.entails_trans h (A.bupd_intro Out)

theorem sepTree_step_drop_true_plain (A : SepAlgebra) (t : PolySepTree A.Prop_) (Q : A.Prop_)
    (heqQ : A.pure True = Q) :
    A.Entails (t.eval A) (A.sepConj ((PolySepTree.leaf Q).eval A) (t.eval A)) := by
  dsimp only [PolySepTree.eval]; rw [← heqQ]
  exact A.pure_sepConj_intro_left trivial (A.entails_refl _)

theorem sepTree_step_pure_plain (A : SepAlgebra) (t : PolySepTree A.Prop_) (Q : A.Prop_)
    (ψ : Prop) (heqQ : A.pure ψ = Q) (hψ : ψ) :
    A.Entails (t.eval A) (A.sepConj ((PolySepTree.leaf Q).eval A) (t.eval A)) := by
  dsimp only [PolySepTree.eval]; rw [← heqQ]
  exact A.pure_sepConj_intro_left hψ (A.entails_refl _)

theorem sepTree_step_match_plain (A : SepAlgebra) (P Q : A.Prop_) (inT outT : PolySepTree A.Prop_)
    (hpull : inT.eval A = A.sepConj P (outT.eval A)) (heq : P = Q) :
    A.Entails (inT.eval A) (A.sepConj ((PolySepTree.leaf Q).eval A) (outT.eval A)) :=
  A.entails_of_eq (A.sepTree_step_eq P Q inT outT hpull heq)

theorem sepTree_step_carve_0_plain (A : SepAlgebra) (P Q : A.Prop_) (inT outT : PolySepTree A.Prop_)
    (hpull : inT.eval A = A.sepConj P (outT.eval A)) (hcarve : A.Entails P Q) :
    A.Entails (inT.eval A) (A.sepConj ((PolySepTree.leaf Q).eval A) (outT.eval A)) := by
  dsimp only [PolySepTree.eval]; rw [hpull]; exact A.sepConj_mono_left (outT.eval A) hcarve

theorem sepTree_step_carve_1_plain (A : SepAlgebra) (P Q R1 : A.Prop_)
    (inT linT outT : PolySepTree A.Prop_)
    (hpull : inT.eval A = A.sepConj P (linT.eval A))
    (hins : A.sepConj R1 (linT.eval A) = outT.eval A)
    (hcarve : A.Entails P (A.sepConj Q R1)) :
    A.Entails (inT.eval A) (A.sepConj ((PolySepTree.leaf Q).eval A) (outT.eval A)) := by
  dsimp only [PolySepTree.eval]; rw [hpull, ← hins, ← A.sepConj_assoc]
  exact A.sepConj_mono_left (linT.eval A) hcarve

theorem sepTree_step_carve_2_plain (A : SepAlgebra) (P Q R1 R2 : A.Prop_)
    (inT linT outT : PolySepTree A.Prop_)
    (hpull : inT.eval A = A.sepConj P (linT.eval A))
    (hins : A.sepConj (A.sepConj R1 R2) (linT.eval A) = outT.eval A)
    (hcarve : A.Entails P (A.sepConj Q (A.sepConj R1 R2))) :
    A.Entails (inT.eval A) (A.sepConj ((PolySepTree.leaf Q).eval A) (outT.eval A)) := by
  dsimp only [PolySepTree.eval]; rw [hpull, ← hins, ← A.sepConj_assoc]
  exact A.sepConj_mono_left (linT.eval A) hcarve

theorem sepTree_comp_plain (A : SepAlgebra) (t0 t1 t2 qL qR : PolySepTree A.Prop_)
    (hL : A.Entails (t0.eval A) (A.sepConj (qL.eval A) (t1.eval A)))
    (hR : A.Entails (t1.eval A) (A.sepConj (qR.eval A) (t2.eval A))) :
    A.Entails (t0.eval A) (A.sepConj ((PolySepTree.node qL qR).eval A) (t2.eval A)) := by
  dsimp only [PolySepTree.eval]
  refine A.entails_trans hL ?_
  rw [A.sepConj_assoc]; exact A.sepConj_mono_right (qL.eval A) hR

theorem sepTree_step_carve_0_bupd (A : SepAlgebra) (P Q : A.Prop_) (inT outT : PolySepTree A.Prop_)
    (hpull : inT.eval A = A.sepConj P (outT.eval A)) (hcarve : A.Entails P (A.bupd Q)) :
    A.Entails (inT.eval A) (A.bupd (A.sepConj ((PolySepTree.leaf Q).eval A) (outT.eval A))) := by
  dsimp only [PolySepTree.eval]; rw [hpull]
  exact A.entails_trans (A.sepConj_mono_left (outT.eval A) hcarve) (A.bupd_frame_r Q (outT.eval A))

theorem sepTree_step_carve_1_bupd (A : SepAlgebra) (P Q R1 : A.Prop_)
    (inT linT outT : PolySepTree A.Prop_)
    (hpull : inT.eval A = A.sepConj P (linT.eval A))
    (hins : A.sepConj R1 (linT.eval A) = outT.eval A)
    (hcarve : A.Entails P (A.bupd (A.sepConj Q R1))) :
    A.Entails (inT.eval A) (A.bupd (A.sepConj ((PolySepTree.leaf Q).eval A) (outT.eval A))) := by
  dsimp only [PolySepTree.eval]; rw [hpull, ← hins]
  refine A.entails_trans (A.sepConj_mono_left (linT.eval A) hcarve) ?_
  refine A.entails_trans (A.bupd_frame_r (A.sepConj Q R1) (linT.eval A)) ?_
  exact A.bupd_mono (A.entails_of_eq (A.sepConj_assoc Q R1 (linT.eval A)))

theorem sepTree_step_carve_2_bupd (A : SepAlgebra) (P Q R1 R2 : A.Prop_)
    (inT linT outT : PolySepTree A.Prop_)
    (hpull : inT.eval A = A.sepConj P (linT.eval A))
    (hins : A.sepConj (A.sepConj R1 R2) (linT.eval A) = outT.eval A)
    (hcarve : A.Entails P (A.bupd (A.sepConj Q (A.sepConj R1 R2)))) :
    A.Entails (inT.eval A) (A.bupd (A.sepConj ((PolySepTree.leaf Q).eval A) (outT.eval A))) := by
  dsimp only [PolySepTree.eval]; rw [hpull, ← hins]
  refine A.entails_trans (A.sepConj_mono_left (linT.eval A) hcarve) ?_
  refine A.entails_trans (A.bupd_frame_r (A.sepConj Q (A.sepConj R1 R2)) (linT.eval A)) ?_
  exact A.bupd_mono (A.entails_of_eq (A.sepConj_assoc Q (A.sepConj R1 R2) (linT.eval A)))

theorem sepTree_comp_bupd (A : SepAlgebra) (t0 t1 t2 qL qR : PolySepTree A.Prop_)
    (hL : A.Entails (t0.eval A) (A.bupd (A.sepConj (qL.eval A) (t1.eval A))))
    (hR : A.Entails (t1.eval A) (A.bupd (A.sepConj (qR.eval A) (t2.eval A)))) :
    A.Entails (t0.eval A) (A.bupd (A.sepConj ((PolySepTree.node qL qR).eval A) (t2.eval A))) := by
  dsimp only [PolySepTree.eval]
  refine A.entails_trans hL (A.bupd_bind ?_)
  refine A.entails_trans (A.sepConj_mono_right (qL.eval A) hR) ?_
  refine A.entails_trans (A.bupd_frame_l (qL.eval A) (A.sepConj (qR.eval A) (t2.eval A))) ?_
  exact A.bupd_mono (A.entails_of_eq (A.sepConj_assoc (qL.eval A) (qR.eval A) (t2.eval A)).symm)

theorem sepTree_finish_00_plain (A : SepAlgebra) (t0 : PolySepTree A.Prop_) (rhs : A.Prop_)
    (hR : rhs = A.emp) : A.Entails (t0.eval A) rhs := by
  rw [hR]; exact A.affine_elim (t0.eval A)

theorem sepTree_finish_k0_plain (A : SepAlgebra) (t0 qAct tRem : PolySepTree A.Prop_) (rhs : A.Prop_)
    (hR : rhs = qAct.eval A)
    (hAct : A.Entails (t0.eval A) (A.sepConj (qAct.eval A) (tRem.eval A))) :
    A.Entails (t0.eval A) rhs := by
  rw [hR]; exact A.entails_trans hAct (A.sepConj_elim_left (qAct.eval A) (tRem.eval A))

theorem sepTree_finish_k0_bupd (A : SepAlgebra) (t0 qAct tRem : PolySepTree A.Prop_) (rhs : A.Prop_)
    (hR : rhs = qAct.eval A)
    (hAct : A.Entails (t0.eval A) (A.bupd (A.sepConj (qAct.eval A) (tRem.eval A)))) :
    A.Entails (t0.eval A) (A.bupd rhs) := by
  rw [hR]; exact A.entails_trans hAct (A.bupd_mono (A.sepConj_elim_left (qAct.eval A) (tRem.eval A)))

theorem sepTree_finish_0u_plain (A : SepAlgebra) (t0 qUnm : PolySepTree A.Prop_)
    (lhsRem rhsRem rhs : A.Prop_)
    (hR : rhs = qUnm.eval A) (hUnL : t0.eval A = lhsRem) (hUnR : qUnm.eval A = rhsRem)
    (hRes : A.Entails lhsRem rhsRem) : A.Entails (t0.eval A) rhs := by
  rw [hR, hUnL, hUnR]; exact hRes

theorem sepTree_finish_0u_bupd (A : SepAlgebra) (t0 qUnm : PolySepTree A.Prop_)
    (lhsRem rhsRem rhs : A.Prop_)
    (hR : rhs = qUnm.eval A) (hUnL : t0.eval A = lhsRem) (hUnR : qUnm.eval A = rhsRem)
    (hRes : A.Entails lhsRem (A.bupd rhsRem)) : A.Entails (t0.eval A) (A.bupd rhs) := by
  rw [hR, hUnL, hUnR]; exact hRes

theorem sepTree_finish_ku_plain (A : SepAlgebra) (t0 qAct tRem qUnm : PolySepTree A.Prop_)
    (lhsRem rhsRem rhs : A.Prop_)
    (hR : rhs = (PolySepTree.node qAct qUnm).eval A)
    (hAct : A.Entails (t0.eval A) (A.sepConj (qAct.eval A) (tRem.eval A)))
    (hUnL : tRem.eval A = lhsRem) (hUnR : qUnm.eval A = rhsRem)
    (hRes : A.Entails lhsRem rhsRem) : A.Entails (t0.eval A) rhs := by
  dsimp only [PolySepTree.eval] at hR; rw [hR]
  refine A.entails_trans hAct (A.sepConj_mono_right (qAct.eval A) ?_)
  rw [hUnL, hUnR]; exact hRes

theorem sepTree_finish_ku_bupd (A : SepAlgebra) (t0 qAct tRem qUnm : PolySepTree A.Prop_)
    (lhsRem rhsRem rhs : A.Prop_)
    (hR : rhs = (PolySepTree.node qAct qUnm).eval A)
    (hAct : A.Entails (t0.eval A) (A.bupd (A.sepConj (qAct.eval A) (tRem.eval A))))
    (hUnL : tRem.eval A = lhsRem) (hUnR : qUnm.eval A = rhsRem)
    (hRes : A.Entails lhsRem (A.bupd rhsRem)) : A.Entails (t0.eval A) (A.bupd rhs) := by
  dsimp only [PolySepTree.eval] at hR; rw [hR]
  refine A.entails_trans hAct (A.bupd_bind ?_)
  refine A.entails_trans (A.sepConj_mono_right (qAct.eval A) ?_)
    (A.bupd_frame_l (qAct.eval A) (qUnm.eval A))
  rw [hUnL, hUnR]; exact hRes

-- `sepBig` & `sep_rw` combinators
theorem sepBig_nil (A : SepAlgebra) : polySepBig A [] = A.emp := rfl

theorem sepBig_singleton (A : SepAlgebra) (P : A.Prop_) : polySepBig A [P] = P := A.sepConj_emp P

theorem flatten_emp (A : SepAlgebra) (acc : List A.Prop_) :
    A.sepConj A.emp (polySepBig A acc) = polySepBig A acc := A.emp_sepConj _

theorem flatten_atom (A : SepAlgebra) (P : A.Prop_) (acc : List A.Prop_) :
    A.sepConj P (polySepBig A acc) = polySepBig A (P :: acc) := rfl

theorem flatten_sepConj (A : SepAlgebra) (P Q : A.Prop_) (acc mid out : List A.Prop_)
    (hq : A.sepConj Q (polySepBig A acc) = polySepBig A mid)
    (hp : A.sepConj P (polySepBig A mid) = polySepBig A out) :
    A.sepConj (A.sepConj P Q) (polySepBig A acc) = polySepBig A out := by
  rw [A.sepConj_assoc, hq, hp]

theorem flatten_top (A : SepAlgebra) (P : A.Prop_) (out : List A.Prop_)
    (h : A.sepConj P (polySepBig A []) = polySepBig A out) : P = polySepBig A out :=
  (A.sepConj_emp P).symm.trans h

theorem unflatten_cons (A : SepAlgebra) (P : A.Prop_) (ps : List A.Prop_) (R : A.Prop_)
    (h : polySepBig A ps = R) : polySepBig A (P :: ps) = A.sepConj P R :=
  congrArg (A.sepConj P) h

theorem sepBig_pull_head (A : SepAlgebra) (P : A.Prop_) (ps : List A.Prop_) :
    polySepBig A (P :: ps) = A.sepConj P (polySepBig A ps) := rfl

theorem sepBig_pull_tail (A : SepAlgebra) (Q P : A.Prop_) (ps qs : List A.Prop_)
    (h : polySepBig A ps = A.sepConj P (polySepBig A qs)) :
    polySepBig A (Q :: ps) = A.sepConj P (polySepBig A (Q :: qs)) := by
  dsimp only [polySepBig]; rw [h, A.sepConj_left_comm]

theorem sepBig_dup_of_pull (A : SepAlgebra) (ps qs : List A.Prop_) (C : A.Prop_)
    (hp : A.Persistent C) (h : polySepBig A ps = A.sepConj C (polySepBig A qs)) :
    polySepBig A ps = A.sepConj C (polySepBig A ps) :=
  h.trans ((A.pers_dup_left C (polySepBig A qs) hp).trans (congrArg (A.sepConj C) h.symm))

theorem entails_lhs_eq (A : SepAlgebra) (LHS P FullRHS : A.Prop_)
    (hL : LHS = P) (h : A.Entails P FullRHS) : A.Entails LHS FullRHS :=
  A.entails_trans (A.entails_of_eq hL) h

theorem rw_eq_step (A : SepAlgebra) (lhs a b Frame newBig lhs' : A.Prop_)
    (hpull : lhs = A.sepConj a Frame) (hEq : a = b)
    (hFlat : A.sepConj b Frame = newBig) (hUn : newBig = lhs') : lhs = lhs' := by
  rw [hpull, hEq, hFlat, hUn]

theorem rw_entails_step (A : SepAlgebra) (lhs a b Frame newBig lhs' : A.Prop_)
    (hpull : lhs = A.sepConj a Frame) (hImp : A.Entails a b)
    (hFlat : A.sepConj b Frame = newBig) (hUn : newBig = lhs') : A.Entails lhs lhs' := by
  rw [hpull, ← hUn, ← hFlat]; exact A.sepConj_mono_left Frame hImp

theorem rw_bupd_step (A : SepAlgebra) (lhs a b Frame newBig lhs' : A.Prop_)
    (hpull : lhs = A.sepConj a Frame) (hUpd : A.Entails a (A.bupd b))
    (hFlat : A.sepConj b Frame = newBig) (hUn : newBig = lhs') :
    A.Entails lhs (A.bupd lhs') := by
  rw [hpull, ← hUn, ← hFlat]
  exact A.entails_trans (A.sepConj_mono_left Frame hUpd) (A.bupd_frame_r b Frame)

theorem goal_lhs_eq_of_eq (A : SepAlgebra) (lhs lhs' rhs : A.Prop_)
    (h : lhs = lhs') (g : lhs' = rhs) : lhs = rhs := h.trans g

theorem goal_rhs_eq_of_eq (A : SepAlgebra) (lhs rhs rhs' : A.Prop_)
    (h : rhs = rhs') (g : lhs = rhs') : lhs = rhs := g.trans h.symm

theorem goal_bupd_trans (A : SepAlgebra) (lhs lhs' rhs : A.Prop_)
    (h1 : A.Entails lhs (A.bupd lhs')) (h2 : A.Entails lhs' (A.bupd rhs)) :
    A.Entails lhs (A.bupd rhs) := A.entails_trans h1 (A.bupd_bind h2)

theorem sepProp_rfl (A : SepAlgebra) (P : A.Prop_) : P = P := rfl

theorem sepProp_symm (A : SepAlgebra) {P Q : A.Prop_} (h : P = Q) : Q = P := h.symm

theorem bupd_of_plain (A : SepAlgebra) (P Q : A.Prop_) (h : A.Entails P Q) :
    A.Entails P (A.bupd Q) := A.entails_trans h (A.bupd_intro Q)

end SepAlgebra

end AtomSep

end

/-! ## 2. `SepOpsNames` Registry, `MetaM` Balanced Tree Operations, Ground Fast-Reject, & `AtomIndex` -/

public meta section

namespace AtomSep

open Lean Meta

/-- Descriptor bundling the Lean constant names for an affine separation-logic proposition
    type so `sep_perm`, `sep_cancel`, `sep_frame`, `sep_frame!`, `sep_rw`, and `sep_apply`
    can dispatch automatically across multiple separation logics.

    When `alg?` is `some algConst` (pointing at a `AtomSep.SepAlgebra` definition), all core
    `SepTree`/`sepBig`/`sep_rw` combinator constants take `algConst` as their first argument
    and trees use `AtomSep.PolySepTree`. When `alg?` is `none` (the default `carbonSepOps`),
    combinator constants are applied directly with zero extra projection overhead. -/
structure SepOpsNames where
  alg? : Option Name := none
  propTy : Name
  emp : Name
  sepConj : Name
  entails : Name
  pure : Name
  bupd : Name
  persistentClass : Name
  sepExists? : Option Name := none
  sepForall? : Option Name := none
  compoundConns : Array Name := #[]
  spatialAddrPreds : Array Name := #[]
  propRfl : Name
  propSymm : Name
  entailsRefl : Name
  entailsTrans : Name
  entailsAntisymm : Name
  entailsOfEq : Name
  entailsLhsEq : Name
  bupdOfPlain : Name
  sepBig : Name
  sepBigNil : Name
  sepBigSingleton : Name
  flattenEmp : Name
  flattenAtom : Name
  flattenSepConj : Name
  flattenTop : Name
  unflattenCons : Name
  sepBigPullHead : Name
  sepBigPullTail : Name
  sepBigDupOfPull : Name
  rwEqStep : Name
  rwEntailsStep : Name
  rwBupdStep : Name
  goalLhsEqOfEq : Name
  goalRhsEqOfEq : Name
  goalBupdTrans : Name
  sepTreeEmpty : Name
  sepTreeLeaf : Name
  sepTreeNode : Name
  sepTreeEval : Name
  sepTreeBalEmpty : Name
  sepTreeBalLeaf : Name
  sepTreeBalJoin : Name
  sepTreeBalList : Name
  sepRightEmpL : Name
  sepRightEmpR : Name
  sepRightAssoc : Name
  sepRightCons : Name
  sepTreeBalAccEmpty : Name
  sepTreeBalAccLast : Name
  sepTreeBalAccLeaf : Name
  sepTreeBalAccJoin : Name
  sepTreeBalAccTop : Name
  sepTreePullLeaf : Name
  sepTreePullLeft : Name
  sepTreePullRight : Name
  sepTreePullCons : Name
  sepTreeInsEmpty : Name
  sepTreeInsPair : Name
  sepTreeInsLeft : Name
  sepTreeInsRight : Name
  sepTreeAllEmptyEmpty : Name
  sepTreeAllEmptyNode : Name
  sepTreeEmptyCat : Name
  sepTreeLeafLast : Name
  sepTreeLeafCat : Name
  sepTreeNodeCat : Name
  sepTreeUnflattenTop : Name
  sepTreeDupOfPull : Name
  sepTreeBupdOfPlain : Name
  sepTreeExtractFalse : Name
  sepTreeDropTrue : Name
  sepTreeExtractPure : Name
  sepTreeStepEq : Name
  sepTreeCompEq : Name
  sepTreeClosePermEq : Name
  sepTreeFinishPermEq : Name
  sepTreePullMultiEmpty : Name
  sepTreePullMultiFinish : Name
  sepTreeStepDropTruePlain : Name
  sepTreeStepMatchPlain : Name
  sepTreeStepPurePlain : Name
  sepTreeCompPlain : Name
  sepTreeCompBupd : Name
  sepTreeFinish00Plain : Name
  sepTreeFinishK0Plain : Name
  sepTreeFinishK0Bupd : Name
  sepTreeFinish0uPlain : Name
  sepTreeFinish0uBupd : Name
  sepTreeFinishKuPlain : Name
  sepTreeFinishKuBupd : Name
  -- Optional `Reaches` / `ExecAt` support for `sep_rw` / `sep_apply`.
  reaches? : Option Name := none
  reachesMonoPre? : Option Name := none
  reachesBupdLeft? : Option Name := none
  execAt? : Option Name := none
  execAtBupdLeft? : Option Name := none
  -- Optional `StackBelow` shrinking support for `sep_frame`.
  stackBelow? : Option Name := none
  sepTreeStepStackPlain? : Option Name := none
  -- Optional `ptsTo` / `ptsToUninit` carving, persisting, and uninit-forgetting support.
  ptsTo? : Option Name := none
  ptsToU8? : Option Name := none
  ptsToU16? : Option Name := none
  ptsToU32? : Option Name := none
  ptsToU64? : Option Name := none
  ptsToU128? : Option Name := none
  ptsToUninit? : Option Name := none
  sepTreeStepPersistBupd? : Option Name := none
  sepTreeStepUninitBupd? : Option Name := none
  sepTreeStepCarve0Plain? : Option Name := none
  sepTreeStepCarve0Bupd? : Option Name := none
  sepTreeStepCarve1Plain? : Option Name := none
  sepTreeStepCarve1Bupd? : Option Name := none
  sepTreeStepCarve2Plain? : Option Name := none
  sepTreeStepCarve2Bupd? : Option Name := none
  ptsToWholeEq? : Option Name := none
  ptsToCarvePrefix? : Option Name := none
  ptsToCarveSuffix? : Option Name := none
  ptsToCarveMid? : Option Name := none
  carveMatchHead? : Option Name := none
  carveMatchHead1? : Option Name := none
  carveMatchHead2? : Option Name := none
  carveDropRem1? : Option Name := none
  carveDropRem2? : Option Name := none
  carvePersist0? : Option Name := none
  carvePersistRem? : Option Name := none
  carveUninit0? : Option Name := none
  carveUninitRem? : Option Name := none
  ptsToUninitWholeEq? : Option Name := none
  ptsToUninitCarvePrefix? : Option Name := none
  ptsToUninitCarveSuffix? : Option Name := none
  ptsToUninitCarveMid? : Option Name := none
  codeAt? : Option Name := none
  codeWordAt? : Option Name := none
  extraPtsToAliases : Array Name := #[]
  extraKnownHeads : Array Name := #[]
  useSpatialPlanner : Bool := false
  deriving Inhabited, BEq

@[inline] def SepOpsNames.mkComb (ops : SepOpsNames) (nm : Name) : Expr :=
  match ops.alg? with
  | some algNm => mkApp (mkConst nm) (mkConst algNm)
  | none => mkConst nm

@[inline] def SepOpsNames.mkTreeEmpty (ops : SepOpsNames) : Expr :=
  match ops.alg? with
  | some _ => mkApp (mkConst ``PolySepTree.empty) (mkConst ops.propTy)
  | none => mkConst ops.sepTreeEmpty

@[inline] def SepOpsNames.mkTreeLeaf (ops : SepOpsNames) (p : Expr) : Expr :=
  match ops.alg? with
  | some _ => mkApp2 (mkConst ``PolySepTree.leaf) (mkConst ops.propTy) p
  | none => mkApp (mkConst ops.sepTreeLeaf) p

@[inline] def SepOpsNames.mkTreeNode (ops : SepOpsNames) (l r : Expr) : Expr :=
  match ops.alg? with
  | some _ => mkApp3 (mkConst ``PolySepTree.node) (mkConst ops.propTy) l r
  | none => mkApp2 (mkConst ops.sepTreeNode) l r

@[inline] def SepOpsNames.mkTreeEval (ops : SepOpsNames) (t : Expr) : Expr :=
  match ops.alg? with
  | some algNm => mkApp2 (mkConst ``PolySepTree.eval) (mkConst algNm) t
  | none => mkApp (mkConst ops.sepTreeEval) t

@[inline] def SepOpsNames.mkSepBig (ops : SepOpsNames) (ps : Expr) : Expr :=
  match ops.alg? with
  | some algNm => mkApp2 (mkConst ``polySepBig) (mkConst algNm) ps
  | none => mkApp (mkConst ops.sepBig) ps

@[inline] def SepOpsNames.extractSepBigArg? (ops : SepOpsNames) (c : Expr) : Option Expr :=
  match ops.alg? with
  | some _ =>
    if c.isAppOfArity ``polySepBig 2 then some (c.getArg! 1) else none
  | none =>
    if c.isAppOfArity ops.sepBig 1 then some (c.getArg! 0) else none

/-- Build a `SepOpsNames` descriptor backed by `SepAlgebra` and `PolySepTree` without
    requiring any per-logic reflection combinator boilerplate. -/
def SepOpsNames.ofAlgebra
    (algConst propTy emp sepConj entails pure bupd persistentClass : Name)
    (reaches? : Option Name := none)
    (reachesMonoPre? : Option Name := none)
    (reachesBupdLeft? : Option Name := none)
    (execAt? : Option Name := none)
    (execAtBupdLeft? : Option Name := none)
    (sepExists? : Option Name := none)
    (sepForall? : Option Name := none)
    (compoundConns : Array Name := #[])
    (spatialAddrPreds : Array Name := #[]) : SepOpsNames := {
  alg? := some algConst
  propTy, emp, sepConj, entails, pure, bupd, persistentClass
  sepExists?, sepForall?, compoundConns, spatialAddrPreds
  propRfl := ``SepAlgebra.sepProp_rfl
  propSymm := ``SepAlgebra.sepProp_symm
  entailsRefl := ``SepAlgebra.entails_refl
  entailsTrans := ``SepAlgebra.entails_trans
  entailsAntisymm := ``SepAlgebra.entails_antisymm
  entailsOfEq := ``SepAlgebra.entails_of_eq
  entailsLhsEq := ``SepAlgebra.entails_lhs_eq
  bupdOfPlain := ``SepAlgebra.bupd_of_plain
  sepBig := ``polySepBig
  sepBigNil := ``SepAlgebra.sepBig_nil
  sepBigSingleton := ``SepAlgebra.sepBig_singleton
  flattenEmp := ``SepAlgebra.flatten_emp
  flattenAtom := ``SepAlgebra.flatten_atom
  flattenSepConj := ``SepAlgebra.flatten_sepConj
  flattenTop := ``SepAlgebra.flatten_top
  unflattenCons := ``SepAlgebra.unflatten_cons
  sepBigPullHead := ``SepAlgebra.sepBig_pull_head
  sepBigPullTail := ``SepAlgebra.sepBig_pull_tail
  sepBigDupOfPull := ``SepAlgebra.sepBig_dup_of_pull
  rwEqStep := ``SepAlgebra.rw_eq_step
  rwEntailsStep := ``SepAlgebra.rw_entails_step
  rwBupdStep := ``SepAlgebra.rw_bupd_step
  goalLhsEqOfEq := ``SepAlgebra.goal_lhs_eq_of_eq
  goalRhsEqOfEq := ``SepAlgebra.goal_rhs_eq_of_eq
  goalBupdTrans := ``SepAlgebra.goal_bupd_trans
  sepTreeEmpty := ``PolySepTree.empty
  sepTreeLeaf := ``PolySepTree.leaf
  sepTreeNode := ``PolySepTree.node
  sepTreeEval := ``PolySepTree.eval
  sepTreeBalEmpty := ``SepAlgebra.sepTree_bal_empty
  sepTreeBalLeaf := ``SepAlgebra.sepTree_bal_leaf
  sepTreeBalJoin := ``SepAlgebra.sepTree_bal_join
  sepTreeBalList := ``SepAlgebra.sepTree_bal_list
  sepRightEmpL := ``SepAlgebra.sepRight_emp_l
  sepRightEmpR := ``SepAlgebra.sepRight_emp_r
  sepRightAssoc := ``SepAlgebra.sepRight_assoc
  sepRightCons := ``SepAlgebra.sepRight_cons
  sepTreeBalAccEmpty := ``SepAlgebra.sepTree_bal_acc_empty
  sepTreeBalAccLast := ``SepAlgebra.sepTree_bal_acc_last
  sepTreeBalAccLeaf := ``SepAlgebra.sepTree_bal_acc_leaf
  sepTreeBalAccJoin := ``SepAlgebra.sepTree_bal_acc_join
  sepTreeBalAccTop := ``SepAlgebra.sepTree_bal_acc_top
  sepTreePullLeaf := ``SepAlgebra.sepTree_pull_leaf
  sepTreePullLeft := ``SepAlgebra.sepTree_pull_left
  sepTreePullRight := ``SepAlgebra.sepTree_pull_right
  sepTreePullCons := ``SepAlgebra.sepTree_pull_cons
  sepTreeInsEmpty := ``SepAlgebra.sepTree_ins_empty
  sepTreeInsPair := ``SepAlgebra.sepTree_ins_pair
  sepTreeInsLeft := ``SepAlgebra.sepTree_ins_left
  sepTreeInsRight := ``SepAlgebra.sepTree_ins_right
  sepTreeAllEmptyEmpty := ``SepAlgebra.sepTree_all_empty_empty
  sepTreeAllEmptyNode := ``SepAlgebra.sepTree_all_empty_node
  sepTreeEmptyCat := ``SepAlgebra.sepTree_empty_cat
  sepTreeLeafLast := ``SepAlgebra.sepTree_leaf_last
  sepTreeLeafCat := ``SepAlgebra.sepTree_leaf_cat
  sepTreeNodeCat := ``SepAlgebra.sepTree_node_cat
  sepTreeUnflattenTop := ``SepAlgebra.sepTree_unflatten_top
  sepTreeDupOfPull := ``SepAlgebra.sepTree_dup_of_pull
  sepTreeBupdOfPlain := ``SepAlgebra.sepTree_bupd_of_plain
  sepTreeExtractFalse := ``SepAlgebra.sepTree_extract_false
  sepTreeDropTrue := ``SepAlgebra.sepTree_drop_true
  sepTreeExtractPure := ``SepAlgebra.sepTree_extract_pure
  sepTreeStepEq := ``SepAlgebra.sepTree_step_eq
  sepTreeCompEq := ``SepAlgebra.sepTree_comp_eq
  sepTreeClosePermEq := ``SepAlgebra.sepTree_close_perm_eq
  sepTreeFinishPermEq := ``SepAlgebra.sepTree_finish_perm_eq
  sepTreePullMultiEmpty := ``SepAlgebra.sepTree_pull_multi_empty
  sepTreePullMultiFinish := ``SepAlgebra.sepTree_pull_multi_finish
  sepTreeStepDropTruePlain := ``SepAlgebra.sepTree_step_drop_true_plain
  sepTreeStepMatchPlain := ``SepAlgebra.sepTree_step_match_plain
  sepTreeStepPurePlain := ``SepAlgebra.sepTree_step_pure_plain
  sepTreeCompPlain := ``SepAlgebra.sepTree_comp_plain
  sepTreeCompBupd := ``SepAlgebra.sepTree_comp_bupd
  sepTreeFinish00Plain := ``SepAlgebra.sepTree_finish_00_plain
  sepTreeFinishK0Plain := ``SepAlgebra.sepTree_finish_k0_plain
  sepTreeFinishK0Bupd := ``SepAlgebra.sepTree_finish_k0_bupd
  sepTreeFinish0uPlain := ``SepAlgebra.sepTree_finish_0u_plain
  sepTreeFinish0uBupd := ``SepAlgebra.sepTree_finish_0u_bupd
  sepTreeFinishKuPlain := ``SepAlgebra.sepTree_finish_ku_plain
  sepTreeFinishKuBupd := ``SepAlgebra.sepTree_finish_ku_bupd
  sepTreeStepCarve0Plain? := some ``SepAlgebra.sepTree_step_carve_0_plain
  sepTreeStepCarve0Bupd? := some ``SepAlgebra.sepTree_step_carve_0_bupd
  sepTreeStepCarve1Plain? := some ``SepAlgebra.sepTree_step_carve_1_plain
  sepTreeStepCarve1Bupd? := some ``SepAlgebra.sepTree_step_carve_1_bupd
  sepTreeStepCarve2Plain? := some ``SepAlgebra.sepTree_step_carve_2_plain
  sepTreeStepCarve2Bupd? := some ``SepAlgebra.sepTree_step_carve_2_bupd
  reaches?, reachesMonoPre?, reachesBupdLeft?, execAt?, execAtBupdLeft?
}


/-- Persistent environment extension storing registered `SepOpsNames` descriptors. -/
initialize sepOpsExt : SimplePersistentEnvExtension SepOpsNames (Array SepOpsNames) ←
  registerSimplePersistentEnvExtension {
    addImportedFn := fun arr => arr.foldl (init := #[]) fun acc entries => acc ++ entries
    addEntryFn := fun acc entry =>
      match acc.findIdx? (fun x => x.propTy == entry.propTy) with
      | some idx => acc.set! idx entry
      | none => acc.push entry
  }

/-- Register a `SepOpsNames` descriptor so `sep_perm`, `sep_cancel`, `sep_frame`, `sep_frame!`,
    `sep_rw`, and `sep_apply` dispatch automatically on goals over `ops.propTy`. -/
def registerSepOps (ops : SepOpsNames) : CoreM Unit :=
  modifyEnv (sepOpsExt.addEntry · ops)

/-- Return all registered `SepOpsNames` descriptors in registration order. -/
def getAllSepOps : CoreM (Array SepOpsNames) := do
  return sepOpsExt.getState (← getEnv)

private def matchesGoalWithOps (ops : SepOpsNames) (tgt : Expr) : Bool :=
  let c := tgt.cleanupAnnotations
  if c.isAppOfArity ops.entails 2 then true
  else if c.isAppOfArity ``Eq 3 && (c.getArg! 0).cleanupAnnotations.isConstOf ops.propTy then true
  else match ops.reaches? with
    | some rNm => c.isAppOfArity rNm 4
    | none => false

/-- Detect the `SepOpsNames` descriptor matching a goal type (`Entails`, `Eq`, or `Reaches`),
    trying syntactic head matching first and falling back to reducible WHNF. -/
def detectSepOpsForGoal? (tgt : Expr) : MetaM (Option SepOpsNames) := do
  let all ← getAllSepOps
  for ops in all do
    if matchesGoalWithOps ops tgt then
      return some ops
  let tgtWhnf ← withReducible <| whnf tgt
  if tgtWhnf != tgt then
    for ops in all do
      if matchesGoalWithOps ops tgtWhnf then
        return some ops
  return none

/-- Detect the `SepOpsNames` descriptor for a separation-logic proposition expression `e`. -/
def detectSepOpsForProp? (e : Expr) : MetaM (Option SepOpsNames) := do
  let ty := (← instantiateMVars (← inferType e)).cleanupAnnotations
  let all ← getAllSepOps
  for ops in all do
    if ty.isConstOf ops.propTy then
      return some ops
  let tyWhnf ← withReducible <| whnf ty
  if tyWhnf != ty then
    for ops in all do
      if tyWhnf.isConstOf ops.propTy then
        return some ops
  return none

end AtomSep

namespace AtomSep.SepTacImpl

open Lean Meta

/-! ### `MetaSepTree` Representation & `O(log n)` Path Operations -/

/-- Meta-level mirror of `AtomSep.SepTree` caching the reflected tree `Expr` and MVar presence. -/
inductive MetaSepTree where
  | empty : MetaSepTree
  | leaf (atom : Expr) (treeExpr : Expr) (hasMVar : Bool) : MetaSepTree
  | node (l r : MetaSepTree) (treeExpr : Expr) (hasMVar : Bool) : MetaSepTree
  deriving Inhabited

def sepTreeEmptyExpr (ops : SepOpsNames) : Expr := ops.mkTreeEmpty

def mkSepTreeLeaf (p : Expr) (ops : SepOpsNames) : MetaSepTree :=
  .leaf p (ops.mkTreeLeaf p) p.hasExprMVar

def mkSepTreeNode (l r : MetaSepTree) (ops : SepOpsNames) : MetaSepTree :=
  let hasM :=
    (match l with | .empty => false | .leaf _ _ m => m | .node _ _ _ m => m) ||
    (match r with | .empty => false | .leaf _ _ m => m | .node _ _ _ m => m)
  let empE := ops.mkTreeEmpty
  let exprL := match l with | .empty => empE | .leaf _ e _ => e | .node _ _ e _ => e
  let exprR := match r with | .empty => empE | .leaf _ e _ => e | .node _ _ e _ => e
  .node l r (ops.mkTreeNode exprL exprR) hasM

@[inline] def MetaSepTree.expr (t : MetaSepTree) (ops : SepOpsNames) : Expr :=
  match t with
  | .empty => ops.mkTreeEmpty
  | .leaf _ e _ => e
  | .node _ _ e _ => e

@[inline] def MetaSepTree.evalExpr (t : MetaSepTree) (ops : SepOpsNames) : Expr :=
  ops.mkTreeEval (t.expr ops)

@[inline] def MetaSepTree.hasMVar : MetaSepTree → Bool
  | .empty => false
  | .leaf _ _ m => m
  | .node _ _ _ m => m

@[inline] def instIfMVar (e : Expr) : MetaM Expr :=
  if e.hasExprMVar then instantiateMVars e else Pure.pure e

/-- Instantiate MVars inside `MetaSepTree` in `O(1)` when `!t.hasMVar`, or `O(log n)` per MVar leaf. -/
partial def instantiateMetaSepTree (t : MetaSepTree)
    (ops : SepOpsNames) : MetaM MetaSepTree := do
  if !t.hasMVar then
    return t
  match t with
  | .empty => return .empty
  | .leaf p _ _ =>
    let p' ← instIfMVar p
    return mkSepTreeLeaf p' ops
  | .node l r _ _ =>
    let l' ← instantiateMetaSepTree l ops
    let r' ← instantiateMetaSepTree r ops
    return mkSepTreeNode l' r' ops

private def mkSepListNil (ops : SepOpsNames) : Expr :=
  mkApp (mkConst ``List.nil [Level.zero]) (mkConst ops.propTy)

private def mkSepListCons (ops : SepOpsNames) (hd tl : Expr) : Expr :=
  mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ops.propTy) hd tl

private partial def buildBalancedRangeAux (ops : SepOpsNames)
    (atoms : Array Expr) (lo hi : Nat) (curPath : Array Bool)
    (tailList : Expr) (pathsRef : Array (Array Bool)) :
    MetaSepTree × Expr × Expr × Array (Array Bool) :=
  let len := hi - lo
  if len == 0 then
    (.empty, tailList, mkApp (ops.mkComb ops.sepTreeBalEmpty) tailList, pathsRef)
  else if len == 1 then
    let p := atoms[lo]!
    let t := mkSepTreeLeaf p ops
    let inList := mkSepListCons ops p tailList
    let prf := mkApp2 (ops.mkComb ops.sepTreeBalLeaf) p tailList
    let pathsOut := pathsRef.set! lo curPath
    (t, inList, prf, pathsOut)
  else
    let mid := lo + len / 2
    let (rTree, midList, hr, paths1) :=
      buildBalancedRangeAux ops atoms mid hi (curPath.push true) tailList pathsRef
    let (lTree, inList, hl, paths2) :=
      buildBalancedRangeAux ops atoms lo mid (curPath.push false) midList paths1
    let node := mkSepTreeNode lTree rTree ops
    let prf := mkApp7 (ops.mkComb ops.sepTreeBalJoin)
      inList midList tailList (lTree.expr ops) (rTree.expr ops) hl hr
    (node, inList, prf, paths2)

/-- Build a balanced `MetaSepTree` for `atoms[0..n)` together with per-slot paths, shared
    `listExpr`, and proof `sepBig listExpr = tree.eval` in `O(n)` nodes and `O(log n)` depth. -/
def buildBalancedSepTree (atoms : Array Expr) (ops : SepOpsNames) :
    MetaSepTree × Array (Array Bool) × Expr × Expr :=
  let initPaths := Array.replicate atoms.size #[]
  let nilL := mkSepListNil ops
  let (t, inList, hBal, paths) := buildBalancedRangeAux ops atoms 0 atoms.size #[] nilL initPaths
  (t, paths, inList, mkApp3 (ops.mkComb ops.sepTreeBalList) inList (t.expr ops) hBal)

/-- Normalize `e` to a right-associated chain `A_0 ∗ (A_1 ∗ ... ∗ A_{n-1})`,
    returning `(atoms, suffixes, rightExpr, hEq? : Option (e = rightExpr))` with zero `List`
    allocations and `hEq? = none` whenever `e` is already right-associated without `emp`. -/
private partial def normToRightSepAux (ops : SepOpsNames) (e : Expr) :
    Array Expr × Array Expr × Expr × Option Expr :=
  let ec := e.cleanupAnnotations
  let empC := mkConst ops.emp
  let sepTy := mkConst ops.propTy
  if ec.isConstOf ops.emp then
    (#[], #[empC], empC, none)
  else if ec.isAppOfArity ops.sepConj 2 then
    let lhs := ec.getArg! 0
    let rhs := ec.getArg! 1
    if lhs.cleanupAnnotations.isConstOf ops.emp then
      let (atoms, sufs, rOut, hR?) := normToRightSepAux ops rhs
      let hR := hR?.getD (mkApp2 (mkConst ``Eq.refl [Level.one]) sepTy rOut)
      (atoms, sufs, rOut, some (mkApp3 (ops.mkComb ops.sepRightEmpL) rhs rOut hR))
    else if rhs.cleanupAnnotations.isConstOf ops.emp then
      let (atoms, sufs, lOut, hL?) := normToRightSepAux ops lhs
      let hL := hL?.getD (mkApp2 (mkConst ``Eq.refl [Level.one]) sepTy lOut)
      (atoms, sufs, lOut, some (mkApp3 (ops.mkComb ops.sepRightEmpR) lhs lOut hL))
    else if lhs.cleanupAnnotations.isAppOfArity ops.sepConj 2 then
      let a := lhs.cleanupAnnotations.getArg! 0
      let b := lhs.cleanupAnnotations.getArg! 1
      let reAssoc := mkApp2 (mkConst ops.sepConj) a (mkApp2 (mkConst ops.sepConj) b rhs)
      let (atoms, sufs, out, hAssoc?) := normToRightSepAux ops reAssoc
      let hAssoc := hAssoc?.getD (mkApp2 (mkConst ``Eq.refl [Level.one]) sepTy out)
      (atoms, sufs, out, some (mkApp5 (ops.mkComb ops.sepRightAssoc) a b rhs out hAssoc))
    else
      let (rAtoms, rSufs, rOut, hR?) := normToRightSepAux ops rhs
      if rAtoms.isEmpty then
        let hR := hR?.getD (mkApp2 (mkConst ``Eq.refl [Level.one]) sepTy empC)
        let lhsEmp := mkApp2 (mkConst ops.sepConj) lhs empC
        let hCons := mkApp4 (ops.mkComb ops.sepRightCons) lhs rhs empC hR
        let hLast := mkApp3 (ops.mkComb ops.sepRightEmpR) lhs lhs
          (mkApp2 (mkConst ``Eq.refl [Level.one]) sepTy lhs)
        let hTot := mkApp6 (mkConst ``Eq.trans [Level.one]) sepTy e lhsEmp lhs hCons hLast
        (#[lhs], #[lhs, empC], lhs, some hTot)
      else match hR? with
        | none =>
          (#[lhs] ++ rAtoms, #[e] ++ rSufs, e, none)
        | some hR =>
          let newOut := mkApp2 (mkConst ops.sepConj) lhs rOut
          let hCons := mkApp4 (ops.mkComb ops.sepRightCons) lhs rhs rOut hR
          (#[lhs] ++ rAtoms, #[newOut] ++ rSufs, newOut, some hCons)
  else
    (#[e], #[e, empC], e, none)

private partial def buildBalancedAccRangeAux (ops : SepOpsNames)
    (atoms : Array Expr) (sufs : Array Expr) (lo hi : Nat)
    (curPath : Array Bool) (pathsRef : Array (Array Bool)) :
    MetaSepTree × Expr × Array (Array Bool) :=
  let len := hi - lo
  let n := atoms.size
  if len == 0 then
    let acc := sufs[lo]!
    (.empty, mkApp (ops.mkComb ops.sepTreeBalAccEmpty) acc, pathsRef)
  else if len == 1 then
    let p := atoms[lo]!
    let t := mkSepTreeLeaf p ops
    let pathsOut := pathsRef.set! lo curPath
    if lo + 1 == n then
      (t, mkApp (ops.mkComb ops.sepTreeBalAccLast) p, pathsOut)
    else
      let acc := sufs[lo + 1]!
      (t, mkApp2 (ops.mkComb ops.sepTreeBalAccLeaf) p acc, pathsOut)
  else
    let mid := lo + len / 2
    let (rTree, hr, paths1) :=
      buildBalancedAccRangeAux ops atoms sufs mid hi (curPath.push true) pathsRef
    let (lTree, hl, paths2) :=
      buildBalancedAccRangeAux ops atoms sufs lo mid (curPath.push false) paths1
    let node := mkSepTreeNode lTree rTree ops
    let prf := mkApp7 (ops.mkComb ops.sepTreeBalAccJoin)
      sufs[lo]! sufs[mid]! sufs[hi]! (lTree.expr ops) (rTree.expr ops) hl hr
    (node, prf, paths2)

/-- Build a balanced `MetaSepTree` directly from `e` without `List` or `sepBig`,
    returning `(tree, atoms, paths, hEq : e = tree.eval)` and reusing `e`'s right-associated
    subterms directly. -/
def buildDirectSepTree (e : Expr) (ops : SepOpsNames) :
    MetaSepTree × Array Expr × Array (Array Bool) × Expr :=
  let (atoms, sufs, rightExpr, hRight?) := normToRightSepAux ops e
  let sepTy := mkConst ops.propTy
  if atoms.isEmpty then
    let hEmp := hRight?.getD (mkApp2 (mkConst ``Eq.refl [Level.one]) sepTy (mkConst ops.emp))
    (.empty, #[], #[], hEmp)
  else
    let initPaths := Array.replicate atoms.size #[]
    let (t, hBalAcc, paths) := buildBalancedAccRangeAux ops atoms sufs 0 atoms.size #[] initPaths
    let hBalTop := mkApp3 (ops.mkComb ops.sepTreeBalAccTop) rightExpr (t.expr ops) hBalAcc
    let hFull := match hRight? with
      | none => hBalTop
      | some hR => mkApp6 (mkConst ``Eq.trans [Level.one]) sepTy e rightExpr (t.evalExpr ops) hR hBalTop
    (t, atoms, paths, hFull)

private partial def pullMetaSepTreeAux (ops : SepOpsNames)
    (t : MetaSepTree) (path : Array Bool) (depth : Nat) :
    Expr × MetaSepTree × Expr :=
  if depth >= path.size then
    match t with
    | .leaf p _ _ =>
      (p, .empty, mkApp (ops.mkComb ops.sepTreePullLeaf) p)
    | _ =>
      let empConst := mkConst ops.emp
      (empConst, .empty, mkApp (ops.mkComb ops.sepTreePullLeaf) empConst)
  else
    match t with
    | .node l r _ _ =>
      if !path[depth]! then
        let (p, l', hl) := pullMetaSepTreeAux ops l path (depth + 1)
        let nextT := mkSepTreeNode l' r ops
        let prf := mkApp5 (ops.mkComb ops.sepTreePullLeft) p (l.expr ops) (l'.expr ops) (r.expr ops) hl
        (p, nextT, prf)
      else
        let (p, r', hr) := pullMetaSepTreeAux ops r path (depth + 1)
        let nextT := mkSepTreeNode l r' ops
        let prf := mkApp5 (ops.mkComb ops.sepTreePullRight) p (l.expr ops) (r.expr ops) (r'.expr ops) hr
        (p, nextT, prf)
    | _ =>
      let empConst := mkConst ops.emp
      (empConst, .empty, mkApp (ops.mkComb ops.sepTreePullLeaf) empConst)

/-- Pull the leaf at `path` out of `t` (replacing it with `.empty`) in `O(log n)` steps,
    returning `(atom, holeTree, hpull : t.eval = atom ∗ holeTree.eval)`. -/
def pullMetaSepTreeAt (t : MetaSepTree) (path : Array Bool)
    (ops : SepOpsNames) :
    Expr × MetaSepTree × Expr :=
  pullMetaSepTreeAux ops t path 0

private partial def putMetaSepTreeAux (ops : SepOpsNames)
    (t : MetaSepTree) (path : Array Bool) (depth : Nat)
    (remProp : Expr) (remTree : MetaSepTree) (hBase : Expr) :
    MetaSepTree × Expr :=
  if depth >= path.size then
    (remTree, hBase)
  else
    match t with
    | .node l r _ _ =>
      if !path[depth]! then
        let (l', hl) := putMetaSepTreeAux ops l path (depth + 1) remProp remTree hBase
        let nextT := mkSepTreeNode l' r ops
        let prf := mkApp5 (ops.mkComb ops.sepTreeInsLeft) remProp (l.expr ops) (l'.expr ops) (r.expr ops) hl
        (nextT, prf)
      else
        let (r', hr) := putMetaSepTreeAux ops r path (depth + 1) remProp remTree hBase
        let nextT := mkSepTreeNode l r' ops
        let prf := mkApp5 (ops.mkComb ops.sepTreeInsRight) remProp (l.expr ops) (r.expr ops) (r'.expr ops) hr
        (nextT, prf)
    | _ => (remTree, hBase)

/-- Place 1 carved leftover `r1` at the `.empty` slot `path` of `holeTree`, returning
    `(nextTree, hins : (r1 ∗ holeTree.eval) = nextTree.eval)`. -/
def putSingleLeftoverAt (holeTree : MetaSepTree) (path : Array Bool) (r1 : Expr)
    (ops : SepOpsNames) :
    MetaSepTree × Expr :=
  let remTree := mkSepTreeLeaf r1 ops
  let hBase := mkApp (ops.mkComb ops.sepTreeInsEmpty) r1
  putMetaSepTreeAux ops holeTree path 0 r1 remTree hBase

/-- Place 2 carved leftovers `(r1, r2)` at the `.empty` slot `path` of `holeTree`, returning
    `(nextTree, hins : ((r1 ∗ r2) ∗ holeTree.eval) = nextTree.eval)`. -/
def putPairLeftoverAt (holeTree : MetaSepTree) (path : Array Bool) (r1 r2 : Expr)
    (ops : SepOpsNames) :
    MetaSepTree × Expr :=
  let remTree := mkSepTreeNode (mkSepTreeLeaf r1 ops) (mkSepTreeLeaf r2 ops) ops
  let remProp := mkApp2 (mkConst ops.sepConj) r1 r2
  let hBase := mkApp2 (ops.mkComb ops.sepTreeInsPair) r1 r2
  putMetaSepTreeAux ops holeTree path 0 remProp remTree hBase

/-- Prove `t.eval = emp` when every leaf in `t` has been consumed (`.empty`). -/
partial def proveAllEmptySepTree (t : MetaSepTree) (ops : SepOpsNames) : Expr :=
  match t with
  | .empty => ops.mkComb ops.sepTreeAllEmptyEmpty
  | .node l r _ _ =>
    mkApp4 (ops.mkComb ops.sepTreeAllEmptyNode)
      (l.expr ops) (r.expr ops) (proveAllEmptySepTree l ops) (proveAllEmptySepTree r ops)
  | .leaf p _ _ =>
    mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ops.propTy) p

private partial def hasAnyLiveLeaf : MetaSepTree → Bool
  | .empty => false
  | .leaf _ _ _ => true
  | .node l r _ _ => hasAnyLiveLeaf l || hasAnyLiveLeaf r

private partial def unflattenCatAux (ops : SepOpsNames)
    (t : MetaSepTree) (acc : Expr) (accIsEmp : Bool) :
    Expr × Bool × Expr :=
  match t with
  | .empty =>
    (acc, accIsEmp, mkApp (ops.mkComb ops.sepTreeEmptyCat) acc)
  | .leaf p _ _ =>
    if accIsEmp then
      (p, false, mkApp (ops.mkComb ops.sepTreeLeafLast) p)
    else
      (mkApp2 (mkConst ops.sepConj) p acc, false, mkApp2 (ops.mkComb ops.sepTreeLeafCat) p acc)
  | .node l r _ _ =>
    let (mid, midIsEmp, hr) := unflattenCatAux ops r acc accIsEmp
    let (out, outIsEmp, hl) := unflattenCatAux ops l mid midIsEmp
    let prf := mkApp7 (ops.mkComb ops.sepTreeNodeCat) (l.expr ops) (r.expr ops) acc mid out hr hl
    (out, outIsEmp, prf)

/-- Unflatten a (possibly sparse) `MetaSepTree` into a clean right-associated conjunction `R`
    (`emp` when empty) with proof `t.eval = R` in `O(n)` nodes and `O(log n)` depth. -/
def unflattenMetaSepTree (t : MetaSepTree) (ops : SepOpsNames) : Expr × Expr :=
  if !hasAnyLiveLeaf t then
    (mkConst ops.emp, proveAllEmptySepTree t ops)
  else
    let empC := mkConst ops.emp
    let (out, _, hCat) := unflattenCatAux ops t empC true
    (out, mkApp3 (ops.mkComb ops.sepTreeUnflattenTop) (t.expr ops) out hCat)

/-- Build a pure balanced `MetaSepTree` over `subAtoms[lo..hi)` without `List` proof overhead. -/
partial def buildPureMetaSepTree (subAtoms : Array Expr) (lo hi : Nat)
    (ops : SepOpsNames) : MetaSepTree :=
  let len := hi - lo
  if len == 0 then .empty
  else if len == 1 then mkSepTreeLeaf subAtoms[lo]! ops
  else
    let mid := lo + len / 2
    let l := buildPureMetaSepTree subAtoms lo mid ops
    let r := buildPureMetaSepTree subAtoms mid hi ops
    mkSepTreeNode l r ops

/-! ### `O(1)` Ground Value Evaluators, Byte-List Length Bounds, & Fast Disjointness -/

def asRawOrOfNatLit? (e : Expr) : Option Nat :=
  let c := e.cleanupAnnotations
  match c.nat? with
  | some n => some n
  | none => c.rawNatLit?

partial def evalGroundNat? (e : Expr) (fuel : Nat := 6) : Option Nat :=
  let c := e.cleanupAnnotations
  if let some n := asRawOrOfNatLit? c then
    some n
  else if fuel == 0 || c.hasFVar || c.hasExprMVar || c.hasLooseBVars then
    none
  else if c.isAppOfArity ``OfNat.ofNat 3 then
    asRawOrOfNatLit? (c.getArg! 1)
  else if c.isAppOfArity ``Nat.succ 1 then
    (evalGroundNat? (c.getArg! 0) (fuel - 1)).map (· + 1)
  else if c.isAppOfArity ``HAdd.hAdd 6 && (c.getArg! 0).cleanupAnnotations.isConstOf ``Nat then
    match evalGroundNat? (c.getArg! 4) (fuel - 1), evalGroundNat? (c.getArg! 5) (fuel - 1) with
    | some a, some b => some (a + b)
    | _, _ => none
  else if c.isAppOfArity ``Add.add 4 && (c.getArg! 0).cleanupAnnotations.isConstOf ``Nat then
    match evalGroundNat? (c.getArg! 2) (fuel - 1), evalGroundNat? (c.getArg! 3) (fuel - 1) with
    | some a, some b => some (a + b)
    | _, _ => none
  else if c.isAppOfArity ``Nat.add 2 then
    match evalGroundNat? (c.getArg! 0) (fuel - 1), evalGroundNat? (c.getArg! 1) (fuel - 1) with
    | some a, some b => some (a + b)
    | _, _ => none
  else if c.isAppOfArity ``HSub.hSub 6 && (c.getArg! 0).cleanupAnnotations.isConstOf ``Nat then
    match evalGroundNat? (c.getArg! 4) (fuel - 1), evalGroundNat? (c.getArg! 5) (fuel - 1) with
    | some a, some b => some (a - b)
    | _, _ => none
  else if c.isAppOfArity ``Sub.sub 4 && (c.getArg! 0).cleanupAnnotations.isConstOf ``Nat then
    match evalGroundNat? (c.getArg! 2) (fuel - 1), evalGroundNat? (c.getArg! 3) (fuel - 1) with
    | some a, some b => some (a - b)
    | _, _ => none
  else if c.isAppOfArity ``Nat.sub 2 then
    match evalGroundNat? (c.getArg! 0) (fuel - 1), evalGroundNat? (c.getArg! 1) (fuel - 1) with
    | some a, some b => some (a - b)
    | _, _ => none
  else if c.isAppOfArity ``HMul.hMul 6 && (c.getArg! 0).cleanupAnnotations.isConstOf ``Nat then
    match evalGroundNat? (c.getArg! 4) (fuel - 1), evalGroundNat? (c.getArg! 5) (fuel - 1) with
    | some a, some b => some (a * b)
    | _, _ => none
  else if c.isAppOfArity ``Mul.mul 4 && (c.getArg! 0).cleanupAnnotations.isConstOf ``Nat then
    match evalGroundNat? (c.getArg! 2) (fuel - 1), evalGroundNat? (c.getArg! 3) (fuel - 1) with
    | some a, some b => some (a * b)
    | _, _ => none
  else if c.isAppOfArity ``Nat.mul 2 then
    match evalGroundNat? (c.getArg! 0) (fuel - 1), evalGroundNat? (c.getArg! 1) (fuel - 1) with
    | some a, some b => some (a * b)
    | _, _ => none
  else if c.isAppOfArity ``HPow.hPow 6 &&
          (c.getArg! 0).cleanupAnnotations.isConstOf ``Nat &&
          (c.getArg! 1).cleanupAnnotations.isConstOf ``Nat then
    match evalGroundNat? (c.getArg! 4) (fuel - 1), evalGroundNat? (c.getArg! 5) (fuel - 1) with
    | some a, some b => if b ≤ 128 then some (a ^ b) else none
    | _, _ => none
  else
    none

private def asBitVecWidthType? (ty : Expr) : Option Nat :=
  let c := ty.cleanupAnnotations
  if c.isAppOfArity ``BitVec 1 then
    match evalGroundNat? (c.getArg! 0) 4 with
    | some w => if w ≤ 256 then some w else none
    | none => none
  else
    none

partial def evalGroundBitVec? (e : Expr) (fuel : Nat := 6) : Option (Nat × Nat) :=
  if fuel == 0 then none else
  let c := e.cleanupAnnotations
  if c.hasFVar || c.hasExprMVar || c.hasLooseBVars then
    none
  else if c.isAppOfArity ``BitVec.ofNat 2 then
    match evalGroundNat? (c.getArg! 0) 4, evalGroundNat? (c.getArg! 1) (fuel - 1) with
    | some w, some n => if w ≤ 256 then some (w, n % (2 ^ w)) else none
    | _, _ => none
  else if c.isAppOfArity ``OfNat.ofNat 3 then
    match asBitVecWidthType? (c.getArg! 0), asRawOrOfNatLit? (c.getArg! 1) with
    | some w, some n => some (w, n % (2 ^ w))
    | _, _ => none
  else if c.isAppOfArity ``HAdd.hAdd 6 then
    match asBitVecWidthType? (c.getArg! 0),
          evalGroundBitVec? (c.getArg! 4) (fuel - 1),
          evalGroundBitVec? (c.getArg! 5) (fuel - 1) with
    | some w, some (w1, v1), some (w2, v2) =>
      if w == w1 && w == w2 then some (w, (v1 + v2) % (2 ^ w)) else none
    | _, _, _ => none
  else if c.isAppOfArity ``Add.add 4 then
    match asBitVecWidthType? (c.getArg! 0),
          evalGroundBitVec? (c.getArg! 2) (fuel - 1),
          evalGroundBitVec? (c.getArg! 3) (fuel - 1) with
    | some w, some (w1, v1), some (w2, v2) =>
      if w == w1 && w == w2 then some (w, (v1 + v2) % (2 ^ w)) else none
    | _, _, _ => none
  else if c.isAppOfArity ``BitVec.add 3 then
    match evalGroundNat? (c.getArg! 0) 4,
          evalGroundBitVec? (c.getArg! 1) (fuel - 1),
          evalGroundBitVec? (c.getArg! 2) (fuel - 1) with
    | some w, some (w1, v1), some (w2, v2) =>
      if w ≤ 256 && w == w1 && w == w2 then some (w, (v1 + v2) % (2 ^ w)) else none
    | _, _, _ => none
  else if c.isAppOfArity ``HSub.hSub 6 then
    match asBitVecWidthType? (c.getArg! 0),
          evalGroundBitVec? (c.getArg! 4) (fuel - 1),
          evalGroundBitVec? (c.getArg! 5) (fuel - 1) with
    | some w, some (w1, v1), some (w2, v2) =>
      if w == w1 && w == w2 then some (w, (2 ^ w + v1 - v2) % (2 ^ w)) else none
    | _, _, _ => none
  else if c.isAppOfArity ``Sub.sub 4 then
    match asBitVecWidthType? (c.getArg! 0),
          evalGroundBitVec? (c.getArg! 2) (fuel - 1),
          evalGroundBitVec? (c.getArg! 3) (fuel - 1) with
    | some w, some (w1, v1), some (w2, v2) =>
      if w == w1 && w == w2 then some (w, (2 ^ w + v1 - v2) % (2 ^ w)) else none
    | _, _, _ => none
  else if c.isAppOfArity ``BitVec.sub 3 then
    match evalGroundNat? (c.getArg! 0) 4,
          evalGroundBitVec? (c.getArg! 1) (fuel - 1),
          evalGroundBitVec? (c.getArg! 2) (fuel - 1) with
    | some w, some (w1, v1), some (w2, v2) =>
      if w ≤ 256 && w == w1 && w == w2 then some (w, (2 ^ w + v1 - v2) % (2 ^ w)) else none
    | _, _, _ => none
  else if c.isAppOfArity ``Neg.neg 3 then
    match asBitVecWidthType? (c.getArg! 0), evalGroundBitVec? (c.getArg! 2) (fuel - 1) with
    | some w, some (w1, v1) =>
      if w == w1 then some (w, (2 ^ w - v1) % (2 ^ w)) else none
    | _, _ => none
  else
    none

private partial def retSortIsProp (e : Expr) : Bool :=
  match e.cleanupAnnotations with
  | .forallE _ _ b _ => retSortIsProp b
  | .sort .zero => true
  | _ => false

/-- Return `true` in `O(1)` when `a` and `b` are provably NOT definitionally equal because they
    evaluate to distinct ground `BitVec`/`Nat`/literal values or non-`Prop` constructor heads. -/
partial def fastDisjointGround (env : Environment) (a b : Expr) (fuel : Nat := 4) : Bool :=
  let ca := a.cleanupAnnotations
  let cb := b.cleanupAnnotations
  if ca == cb || ca.hasExprMVar || cb.hasExprMVar then
    false
  else
    match ca, cb with
    | .lit l1, .lit l2 => l1 != l2
    | _, _ =>
      if let (some (wa, va), some (wb, vb)) := (evalGroundBitVec? ca, evalGroundBitVec? cb) then
        wa == wb && va != vb
      else if let (some na, some nb) := (evalGroundNat? ca, evalGroundNat? cb) then
        na != nb
      else if fuel == 0 then
        false
      else
        let fnA := ca.getAppFn.cleanupAnnotations
        let fnB := cb.getAppFn.cleanupAnnotations
        match fnA, fnB with
        | .const nmA _, .const nmB _ =>
          match env.find? nmA, env.find? nmB with
          | some (.ctorInfo ciA), some (.ctorInfo ciB) =>
            if ciA.induct != ciB.induct then
              false
            else
              match env.find? ciA.induct with
              | some (.inductInfo ii) =>
                if retSortIsProp ii.type then
                  false
                else if nmA != nmB then
                  true
                else if ciA.induct == ``Subtype || ciA.induct == ``AtomSep.Qp then
                  false
                else
                  let argsA := ca.getAppArgs
                  let argsB := cb.getAppArgs
                  if argsA.size != argsB.size then
                    false
                  else Id.run do
                    for idx in [ciA.numParams : argsA.size] do
                      if fastDisjointGround env argsA[idx]! argsB[idx]! (fuel - 1) then
                        return true
                    return false
              | _ => false
          | _, _ => false
        | _, _ => false

private def asBv64AddFast? (e : Expr) : Option (Expr × Expr) :=
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``HAdd.hAdd 6 && asBitVecWidthType? (c.getArg! 0) == some 64 then
    some (c.getArg! 4, c.getArg! 5)
  else if c.isAppOfArity ``Add.add 4 && asBitVecWidthType? (c.getArg! 0) == some 64 then
    some (c.getArg! 2, c.getArg! 3)
  else if c.isAppOfArity ``BitVec.add 3 && evalGroundNat? (c.getArg! 0) 2 == some 64 then
    some (c.getArg! 1, c.getArg! 2)
  else
    none

private def asBv64SubFast? (e : Expr) : Option (Expr × Expr) :=
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``HSub.hSub 6 && asBitVecWidthType? (c.getArg! 0) == some 64 then
    some (c.getArg! 4, c.getArg! 5)
  else if c.isAppOfArity ``Sub.sub 4 && asBitVecWidthType? (c.getArg! 0) == some 64 then
    some (c.getArg! 2, c.getArg! 3)
  else if c.isAppOfArity ``BitVec.sub 3 && evalGroundNat? (c.getArg! 0) 2 == some 64 then
    some (c.getArg! 1, c.getArg! 2)
  else
    none

/-- Pure `O(1)` syntactic decomposition of `e : BitVec 64` as `(root, constOff, hadConstStep)`. -/
partial def splitBv64BaseOff (e : Expr) (fuel : Nat := 8) : Expr × BitVec 64 × Bool :=
  let c := e.cleanupAnnotations
  if fuel == 0 then
    (c, 0#64, false)
  else if let some (lhs, rhs) := asBv64AddFast? c then
    if let some (64, vk) := evalGroundBitVec? rhs then
      let (root, k0, _) := splitBv64BaseOff lhs (fuel - 1)
      (root, k0 + BitVec.ofNat 64 vk, true)
    else if let some (64, vk) := evalGroundBitVec? lhs then
      let (root, k0, _) := splitBv64BaseOff rhs (fuel - 1)
      (root, BitVec.ofNat 64 vk + k0, true)
    else
      (c, 0#64, false)
  else if let some (lhs, rhs) := asBv64SubFast? c then
    if let some (64, vk) := evalGroundBitVec? rhs then
      let (root, k0, _) := splitBv64BaseOff lhs (fuel - 1)
      (root, k0 - BitVec.ofNat 64 vk, true)
    else
      (c, 0#64, false)
  else
    (c, 0#64, false)

/-- Estimate static byte-list length without unfolding `List.replicate` or scalar byte encoders. -/
partial def estByteListLen? (e : Expr) (fuel : Nat := 24) : Option Nat :=
  if fuel == 0 then none else
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``List.nil 1 then
    some 0
  else if c.isAppOfArity ``List.cons 3 then
    (estByteListLen? (c.getArg! 2) (fuel - 1)).map (· + 1)
  else if c.isAppOfArity ``List.replicate 3 then
    evalGroundNat? (c.getArg! 1)
  else if c.isAppOfArity ``HAppend.hAppend 6 then
    match estByteListLen? (c.getArg! 4) (fuel - 1), estByteListLen? (c.getArg! 5) (fuel - 1) with
    | some a, some b => some (a + b)
    | _, _ => none
  else if c.isAppOfArity ``List.append 3 then
    match estByteListLen? (c.getArg! 1) (fuel - 1), estByteListLen? (c.getArg! 2) (fuel - 1) with
    | some a, some b => some (a + b)
    | _, _ => none
  else if c.isAppOfArity ``List.take 3 then
    match evalGroundNat? (c.getArg! 1), estByteListLen? (c.getArg! 2) (fuel - 1) with
    | some k, some m => some (Nat.min k m)
    | _, _ => none
  else if c.isAppOfArity ``List.drop 3 then
    match evalGroundNat? (c.getArg! 1), estByteListLen? (c.getArg! 2) (fuel - 1) with
    | some k, some m => some (m - k)
    | _, _ => none
  else if c.isAppOfArity ``AsmCore.leBytes16 1 then some 2
  else if c.isAppOfArity ``AsmCore.leBytes32 1 then some 4
  else if c.isAppOfArity ``AsmCore.leBytes64 1 then some 8
  else if c.isAppOfArity ``AsmCore.leBytes128 1 then some 16
  else none

private def isBv8Type (ty : Expr) : Bool :=
  asBitVecWidthType? ty == some 8

private def isListBv8Type (ty : Expr) : Bool :=
  let c := ty.cleanupAnnotations
  c.isAppOfArity ``List 1 && isBv8Type (c.getArg! 0)

/-- Construct a closed kernel proof of `bs.length = n` in `O(1)` without unfolding `List.replicate`. -/
partial def proveStaticByteListLen? (e : Expr) (fuel : Nat := 24) : Option (Nat × Expr) :=
  if fuel == 0 || e.hasExprMVar || e.hasLooseBVars then none else
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``List.nil 1 && isBv8Type (c.getArg! 0) then
    some (0, mkConst ``byteLen_nil)
  else if c.isAppOfArity ``List.cons 3 && isBv8Type (c.getArg! 0) then
    match proveStaticByteListLen? (c.getArg! 2) (fuel - 1) with
    | some (n, hn) =>
      let s := n + 1
      let sLit := mkNatLit s
      let hs := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) sLit
      some (s, mkApp6 (mkConst ``byteLen_cons) (c.getArg! 1) (c.getArg! 2) (mkNatLit n) sLit hn hs)
    | none => none
  else if c.isAppOfArity ``List.replicate 3 && isBv8Type (c.getArg! 0) then
    let nExpr := c.getArg! 1
    match evalGroundNat? nExpr with
    | some n =>
      if nExpr == mkNatLit n then
        some (n, mkApp2 (mkConst ``byteLen_replicate) nExpr (c.getArg! 2))
      else
        let nLit := mkNatLit n
        let hEq := mkApp2 (mkConst ``byteLen_replicate) nExpr (c.getArg! 2)
        let hLit := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) nLit
        let bsLen := mkApp2 (mkConst ``List.length [Level.zero]) (mkApp (mkConst ``BitVec) (mkNatLit 8)) e
        some (n, mkApp5 (mkConst ``nat_eq_of_lhs_eq) bsLen nExpr nLit hEq hLit)
    | none => none
  else if c.isAppOfArity ``HAppend.hAppend 6 then
    if isListBv8Type (c.getArg! 0) && isListBv8Type (c.getArg! 1) && isListBv8Type (c.getArg! 2) then
      match proveStaticByteListLen? (c.getArg! 4) (fuel - 1),
            proveStaticByteListLen? (c.getArg! 5) (fuel - 1) with
      | some (m, hm), some (n, hn) =>
        let s := m + n
        let sLit := mkNatLit s
        let hs := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) sLit
        some (s, mkApp8 (mkConst ``byteLen_append)
          (c.getArg! 4) (c.getArg! 5) (mkNatLit m) (mkNatLit n) sLit hm hn hs)
      | _, _ => none
    else none
  else if c.isAppOfArity ``List.take 3 && isBv8Type (c.getArg! 0) then
    let kExpr := c.getArg! 1
    match evalGroundNat? kExpr, proveStaticByteListLen? (c.getArg! 2) (fuel - 1) with
    | some k, some (m, hm) =>
      let r := Nat.min k m
      let rLit := mkNatLit r
      let hr := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) rLit
      some (r, mkApp6 (mkConst ``byteLen_take) kExpr (c.getArg! 2) (mkNatLit m) rLit hm hr)
    | _, _ => none
  else if c.isAppOfArity ``List.drop 3 && isBv8Type (c.getArg! 0) then
    let kExpr := c.getArg! 1
    match evalGroundNat? kExpr, proveStaticByteListLen? (c.getArg! 2) (fuel - 1) with
    | some k, some (m, hm) =>
      let r := m - k
      let rLit := mkNatLit r
      let hr := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Nat) rLit
      some (r, mkApp6 (mkConst ``byteLen_drop) kExpr (c.getArg! 2) (mkNatLit m) rLit hm hr)
    | _, _ => none
  else if c.isAppOfArity ``AsmCore.leBytes16 1 then
    some (2, mkApp (mkConst ``byteLen_leBytes16) (c.getArg! 0))
  else if c.isAppOfArity ``AsmCore.leBytes32 1 then
    some (4, mkApp (mkConst ``byteLen_leBytes32) (c.getArg! 0))
  else if c.isAppOfArity ``AsmCore.leBytes64 1 then
    some (8, mkApp (mkConst ``byteLen_leBytes64) (c.getArg! 0))
  else if c.isAppOfArity ``AsmCore.leBytes128 1 then
    some (16, mkApp (mkConst ``byteLen_leBytes128) (c.getArg! 0))
  else
    none

/-- Prove `lhsNatExpr ≤ bsExpr.length` in `O(1)` when `lhsNatExpr` is ground and `bsExpr` has
    static length `m` with `lhs ≤ m`. -/
def proveStaticNatLeByteLen? (lhsNatExpr bsExpr : Expr) : Option Expr :=
  match evalGroundNat? lhsNatExpr, proveStaticByteListLen? bsExpr with
  | some k, some (m, hm) =>
    if k ≤ m then
      let mLit := mkNatLit m
      let hBleEq := mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)
      let hle := mkApp3 (mkConst ``nat_le_of_ble_eq_true) lhsNatExpr mLit hBleEq
      let bsLen := mkApp2 (mkConst ``List.length [Level.zero])
        (mkApp (mkConst ``BitVec) (mkNatLit 8)) bsExpr
      some (mkApp5 (mkConst ``nat_le_of_rhs_eq) lhsNatExpr bsLen mLit hm hle)
    else
      none
  | _, _ => none

/-- Extract the leading byte `Expr` of a non-empty `List (BitVec 8)` without unfolding `replicate`. -/
partial def firstByteExpr? (e : Expr) (fuel : Nat := 8) : Option Expr :=
  if fuel == 0 then none else
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``List.cons 3 then
    some (c.getArg! 1)
  else if c.isAppOfArity ``List.replicate 3 then
    match evalGroundNat? (c.getArg! 1) with
    | some n => if n > 0 then some (c.getArg! 2) else none
    | none => none
  else if c.isAppOfArity ``HAppend.hAppend 6 then
    let lhs := c.getArg! 4
    match estByteListLen? lhs 8 with
    | some 0 => firstByteExpr? (c.getArg! 5) (fuel - 1)
    | some _ => firstByteExpr? lhs (fuel - 1)
    | none => firstByteExpr? lhs (fuel - 1)
  else if c.isAppOfArity ``List.append 3 then
    let lhs := c.getArg! 1
    match estByteListLen? lhs 8 with
    | some 0 => firstByteExpr? (c.getArg! 2) (fuel - 1)
    | some _ => firstByteExpr? lhs (fuel - 1)
    | none => firstByteExpr? lhs (fuel - 1)
  else if c.isAppOfArity ``List.take 3 then
    match evalGroundNat? (c.getArg! 1) with
    | some n => if n > 0 then firstByteExpr? (c.getArg! 2) (fuel - 1) else none
    | none => none
  else
    none

/-- Extract the trailing byte `Expr` of a non-empty `List (BitVec 8)` without unfolding `replicate`. -/
partial def lastByteExpr? (e : Expr) (fuel : Nat := 8) : Option Expr :=
  if fuel == 0 then none else
  let c := e.cleanupAnnotations
  if c.isAppOfArity ``List.replicate 3 then
    match evalGroundNat? (c.getArg! 1) with
    | some n => if n > 0 then some (c.getArg! 2) else none
    | none => none
  else if c.isAppOfArity ``HAppend.hAppend 6 then
    let rhs := c.getArg! 5
    match estByteListLen? rhs 8 with
    | some 0 => lastByteExpr? (c.getArg! 4) (fuel - 1)
    | some _ => lastByteExpr? rhs (fuel - 1)
    | none => none
  else if c.isAppOfArity ``List.append 3 then
    let rhs := c.getArg! 2
    match estByteListLen? rhs 8 with
    | some 0 => lastByteExpr? (c.getArg! 1) (fuel - 1)
    | some _ => lastByteExpr? rhs (fuel - 1)
    | none => none
  else if c.isAppOfArity ``List.cons 3 then
    if (c.getArg! 2).cleanupAnnotations.isAppOfArity ``List.nil 1 then
      some (c.getArg! 1)
    else
      lastByteExpr? (c.getArg! 2) (fuel - 1)
  else
    none

/-- Fast `O(1)` rejection of unequal `List` expressions by static length or boundary elements. -/
def fastDisjointByteLists (env : Environment) (a b : Expr) : Bool :=
  if a.hasExprMVar || b.hasExprMVar then
    false
  else if let (some la, some lb) := (estByteListLen? a, estByteListLen? b) then
    if la != lb then
      true
    else if la > 0 then
      let hdDisj :=
        match firstByteExpr? a, firstByteExpr? b with
        | some ba, some bb => fastDisjointGround env ba bb 2
        | _, _ => false
      if hdDisj then true
      else
        match lastByteExpr? a, lastByteExpr? b with
        | some ba, some bb => fastDisjointGround env ba bb 2
        | _, _ => false
    else
      false
  else
    false

/-! ### Two-Tier Hash-Bucketed `AtomIndex` for Near-`O(N)` Spatial Matching -/

/-- Rigid sub-bucket key within a known spatial head family. -/
inductive AddrFastKey where
  | groundConst (v : Nat)
  | rigidFVar (fid : FVarId) (off : Nat)
  | rigidStructProj (fid : FVarId) (structNm : Name) (fldIdx : Nat) (off : Nat)
  | rigidPlAtom (fid : FVarId) (unit : String) (idx : Nat) (off : Nat)
  | rigidPlSym (fid : FVarId) (sym : String) (off : Nat)
  | objAtomId (unit : String) (idx : Nat)
  | ambiguous
  deriving BEq, Hashable, Repr, Inhabited

def isRigidCDeclFVar? (lctx : LocalContext) (e : Expr) : Option FVarId :=
  match e.cleanupAnnotations.fvarId? with
  | some fid =>
    match lctx.find? fid with
    | some decl => if !decl.hasValue (allowNondep := true) then some fid else none
    | none => none
  | none => none

private def asStructFieldProj? (env : Environment) (e : Expr) : Option (Name × Nat × Expr) :=
  let c := e.cleanupAnnotations
  match c with
  | .proj structNm idx sub => some (structNm, idx, sub)
  | _ =>
    if let .const fnNm _ := c.getAppFn.cleanupAnnotations then
      if let some pInfo := env.getProjectionFnInfo? fnNm then
        if !pInfo.fromClass then
          let args := c.getAppArgs
          if args.size == pInfo.numParams + 1 then
            if let some (.ctorInfo ci) := env.find? pInfo.ctorName then
              some (ci.induct, pInfo.i, args[pInfo.numParams]!)
            else
              none
          else
            none
        else
          none
      else
        none
    else
      none

/-- Decode `AtomId.mk "<unit>" <idx>` with minimal `whnf` (never unfolding `CodeAtom.bytes`). -/
def decodeAtomIdMinimal? (idExpr : Expr) : MetaM (Option (String × Nat)) := do
  if idExpr.hasExprMVar || idExpr.hasLooseBVars then
    return none
  let c := idExpr.cleanupAnnotations
  let ew ←
    if c.isAppOfArity `AtomSep.ObjLink.AtomId.mk 2 then
      Pure.pure c
    else
      -- Guard against open projections that cannot reduce to a concrete `AtomId.mk`
      if c.hasFVar then
        return none
      else
        Pure.pure (← whnf c).cleanupAnnotations
  if !ew.isAppOfArity `AtomSep.ObjLink.AtomId.mk 2 then
    return none
  let uArg := (ew.getArg! 0).cleanupAnnotations
  let iArg := (ew.getArg! 1).cleanupAnnotations
  let uStr? ←
    match uArg with
    | .lit (.strVal s) => Pure.pure (some s)
    | _ =>
      if uArg.hasFVar then Pure.pure none
      else
        match (← whnf uArg).cleanupAnnotations with
        | .lit (.strVal s) => Pure.pure (some s)
        | _ => Pure.pure none
  let some u := uStr? | return none
  let iNat? ←
    if let some n := evalGroundNat? iArg then
      Pure.pure (some n)
    else if iArg.hasFVar then
      Pure.pure none
    else
      Pure.pure ((← whnf iArg).cleanupAnnotations.rawNatLit?)
  let some idx := iNat? | return none
  return some (u, idx)

private def decodeAtomIdFull? (idExpr : Expr) : MetaM (Option (String × Nat)) := do
  if idExpr.hasExprMVar || idExpr.hasLooseBVars || idExpr.hasFVar then
    return none
  let c := idExpr.cleanupAnnotations
  let ew ← if c.isAppOfArity `AtomSep.ObjLink.AtomId.mk 2 then Pure.pure c else whnf c
  let ew := ew.cleanupAnnotations
  if !ew.isAppOfArity `AtomSep.ObjLink.AtomId.mk 2 then
    return none
  let uE := (← whnf (ew.getArg! 0)).cleanupAnnotations
  let .lit (.strVal u) := uE | return none
  let iArg := ew.getArg! 1
  let iNat? ←
    if let some n := evalGroundNat? iArg then Pure.pure (some n)
    else Pure.pure (← whnf iArg).cleanupAnnotations.rawNatLit?
  let some idx := iNat? | return none
  return some (u, idx)

private def isIndexPrimBv64Head (nm : Name) : Bool :=
  let r := nm.getRoot
  r == `BitVec || r == `HAdd || r == `Add || r == `HSub || r == `Sub ||
  r == `Neg || r == `OfNat || r == `HMul || r == `Mul || r == `HShiftLeft ||
  r == `HShiftRight || r == `HAnd || r == `HOr || r == `HXor ||
  nm == `AtomSep.ObjLink.LinkPlacement.atomAddr ||
  nm == `AtomSep.ObjLink.LinkPlacement.symAddr

partial def isDataTypeExpr (env : Environment) (ty : Expr) (fuel : Nat := 4) : Bool :=
  if fuel == 0 then false else
  match ty.cleanupAnnotations with
  | .forallE _ _ b _ => isDataTypeExpr env b (fuel - 1)
  | .sort _ => true
  | c =>
    match c.getAppFn.cleanupAnnotations with
    | .const nm lvls =>
      match env.find? nm with
      | some ci =>
        let retSort := ci.type.instantiateLevelParams ci.levelParams lvls
        let rec checkSort : Expr → Bool
          | .forallE _ _ b _ => checkSort b
          | .sort u => u.isNeverZero
          | _ => false
        if checkSort retSort then true
        else
          match ci with
          | .defnInfo di =>
            let body := (di.value.instantiateLevelParams di.levelParams lvls).beta c.getAppArgs
            isDataTypeExpr env body (fuel - 1)
          | _ => false
      | none => false
    | _ => false

/-- Extract the bound value of a local `let` declaration (`ldecl`, including `nondep := true`
    bindings produced by `letToHave`), excluding `Prop` proof hypotheses (`have h : P := ...`). -/
def nonPropLetValueM? (decl : LocalDecl) : MetaM (Option Expr) := do
  match decl.value? (allowNondep := true) with
  | some val =>
    if decl.isImplementationDetail then
      return none
    let ty ← instantiateMVars decl.type
    let env ← getEnv
    if isDataTypeExpr env ty || !(← Meta.isProp ty) then
      return some (← instantiateMVars val)
    return none
  | none => return none

private def isSafeIndexLetVal (val : Expr) : Bool :=
  val.approxDepth.toNat < 48 &&
  (val.find? fun s =>
    s.isConstOf ``GetElem.getElem || s.isConstOf ``GetElem?.getElem?).isNone

def classifyBv64AddrKey (env : Environment) (lctx : LocalContext) (addr : Expr) :
    MetaM AddrFastKey := do
  let ac := addr.cleanupAnnotations
  if ac.hasExprMVar || ac.hasLooseBVars then
    return .ambiguous
  if let some (64, v) := evalGroundBitVec? ac then
    return .groundConst v
  let mut curRoot := ac
  let mut accOff : BitVec 64 := 0#64
  for _ in [0 : 6] do
    let (r, o, _) := splitBv64BaseOff curRoot
    curRoot := r
    accOff := accOff + o
    if let some fid := curRoot.fvarId? then
      if let some decl := lctx.find? fid then
        if let some val ← nonPropLetValueM? decl then
          if isSafeIndexLetVal val then
            curRoot := val.cleanupAnnotations
            continue
    if let some (structNm, fldIdx, sub) := asStructFieldProj? env curRoot then
      if structNm != `AtomSep.ObjLink.LinkPlacement then
        if let some fid := sub.cleanupAnnotations.fvarId? then
          if let some decl := lctx.find? fid then
            if let some val ← nonPropLetValueM? decl then
              let vc := val.cleanupAnnotations
              if let .const cNm _ := vc.getAppFn.cleanupAnnotations then
                if let some (.ctorInfo ci) := env.find? cNm then
                  if ci.induct == structNm && vc.getAppNumArgs == ci.numParams + ci.numFields then
                    curRoot := (vc.getAppArgs[ci.numParams + fldIdx]!).cleanupAnnotations
                    continue
    if let .const nm _ := curRoot.getAppFn.cleanupAnnotations then
      if !isIndexPrimBv64Head nm && !env.isConstructor nm && !env.isProjectionFn nm then
        if let some u ← unfoldDefinition? curRoot then
          curRoot := u.cleanupAnnotations
          continue
    break
  let root := curRoot
  let off := accOff.toNat
  if let some (64, v) := evalGroundBitVec? root then
    return .groundConst (BitVec.ofNat 64 v + accOff).toNat
  if let some fid := isRigidCDeclFVar? lctx root then
    return .rigidFVar fid off
  if let some (structNm, fldIdx, sub) := asStructFieldProj? env root then
    if structNm != `AtomSep.ObjLink.LinkPlacement then
      if let some fid := isRigidCDeclFVar? lctx sub then
        return .rigidStructProj fid structNm fldIdx off
  if root.isAppOfArity `AtomSep.ObjLink.LinkPlacement.atomAddr 2 then
    if let some fid := isRigidCDeclFVar? lctx (root.getArg! 0) then
      if let some (u, idx) ← decodeAtomIdFull? (root.getArg! 1) then
        return .rigidPlAtom fid u idx off
  if root.isAppOfArity `AtomSep.ObjLink.LinkPlacement.symAddr 2 then
    if let some fid := isRigidCDeclFVar? lctx (root.getArg! 0) then
      let symArg := (root.getArg! 1).cleanupAnnotations
      if let .lit (.strVal sym) := symArg then
        return .rigidPlSym fid sym off
  return .ambiguous

/-- Reduce a structure projection over a constructor or `let`-bound constructor application. -/
private def reduceStructCtorProj?
    (env : Environment) (lctx : LocalContext)
    (structNm : Name) (fldIdx : Nat) (maj : Expr) (remArgs : Array Expr) :
    MetaM (Option Expr) := do
  let mut m := maj.cleanupAnnotations
  if let some fid := m.fvarId? then
    if let some decl := lctx.find? fid then
      if let some val ← nonPropLetValueM? decl then
        if isSafeIndexLetVal val then
          m := val.cleanupAnnotations
  if let .const mNm _ := m.getAppFn.cleanupAnnotations then
    if (← isReducible mNm) && !env.isConstructor mNm then
      if let some u ← unfoldDefinition? m then
        m := u.headBeta.cleanupAnnotations
  if let .const cNm _ := m.getAppFn.cleanupAnnotations then
    if let some (.ctorInfo ci) := env.find? cNm then
      if ci.induct == structNm && m.getAppNumArgs == ci.numParams + ci.numFields &&
         fldIdx < ci.numFields then
        let fldVal := m.getAppArgs[ci.numParams + fldIdx]!
        return some ((mkAppN fldVal remArgs).headBeta.cleanupAnnotations)
  return none

/-- Unfold reducible top-level `SepProp` `abbrev` heads, projection-of-constructor applications,
    and local `let` atom aliases (up to 6 steps) for complete family bucketing. -/
def normReducibleSepHead (env : Environment) (lctx : LocalContext) (e : Expr) : MetaM Expr := do
  let mut cur := e.cleanupAnnotations
  for _ in [0 : 6] do
    if cur.isHeadBetaTarget then
      cur := cur.headBeta.cleanupAnnotations
      continue
    let fn := cur.getAppFn.cleanupAnnotations
    if let .const nm _ := fn then
      if let some pInfo := env.getProjectionFnInfo? nm then
        let args := cur.getAppArgs
        if !pInfo.fromClass && args.size > pInfo.numParams then
          if let some (.ctorInfo ci) := env.find? pInfo.ctorName then
            let maj := args[pInfo.numParams]!
            let rem := args.extract (pInfo.numParams + 1) args.size
            if let some red ← reduceStructCtorProj? env lctx ci.induct pInfo.i maj rem then
              cur := red
              continue
      if (← isReducible nm) && !env.isConstructor nm then
        if let some u ← unfoldDefinition? cur then
          cur := u.headBeta.cleanupAnnotations
          continue
    if let .proj structNm fldIdx sub := fn then
      if let some red ← reduceStructCtorProj? env lctx structNm fldIdx sub cur.getAppArgs then
        cur := red
        continue
    if let .fvar fid := fn then
      if let some decl := lctx.find? fid then
        if let some val ← nonPropLetValueM? decl then
          if isSafeIndexLetVal val then
            cur := (mkAppN val cur.getAppArgs).headBeta.cleanupAnnotations
            continue
    break
  return cur

/-- Classify an atom into `(headFamily?, subKey)` for `AtomIndex`. -/
def classifyAtomForIndex
    (env : Environment) (lctx : LocalContext)
    (expandFn : Expr → Expr)
    (knownFamFn : Name → Option Name)
    (isAddrPredFn : Name → Bool)
    (isObjPredFn : Name → Bool)
    (atom : Expr) : MetaM (Option Name × AddrFastKey) := do
  let norm ← normReducibleSepHead env lctx atom
  let fn := norm.getAppFn.cleanupAnnotations
  let fam? : Option Name :=
    match fn with
    | .const rawNm _ =>
      match env.getProjectionFnInfo? rawNm with
      | some pInfo =>
        if !pInfo.fromClass && norm.getAppNumArgs > pInfo.numParams then
          match env.find? pInfo.ctorName with
          | some (.ctorInfo ci) =>
            some (Name.num (Name.mkStr2 "_projFam" ci.induct.toString) pInfo.i)
          | _ => some ((knownFamFn rawNm).getD rawNm)
        else
          some ((knownFamFn rawNm).getD rawNm)
      | none => some ((knownFamFn rawNm).getD rawNm)
    | .proj structNm fldIdx _ =>
      some (Name.num (Name.mkStr2 "_projFam" structNm.toString) fldIdx)
    | .fvar fid =>
      match lctx.find? fid with
      | some decl => if !decl.hasValue (allowNondep := true) then some fid.name else none
      | none => none
    | _ => none
  let some fam := fam? | return (none, .ambiguous)
  let pe := expandFn norm
  if let some expNm := pe.getAppFn.cleanupAnnotations.constName? then
    if isAddrPredFn expNm && pe.getAppNumArgs > 0 then
      let aKey ← classifyBv64AddrKey env lctx (pe.getArg! 0)
      return (some fam, aKey)
    if isObjPredFn expNm && pe.getAppNumArgs >= 2 && expNm != `AtomSep.ObjLink.BssDataAtomInit then
      let atomArg := pe.getArg! 0
      let idProjNm :=
        if expNm == `AtomSep.ObjLink.CodeAtomLoaded || expNm == `AtomSep.ObjLink.CodeAtomRangeLoaded then
          `AtomSep.ObjLink.CodeAtom.id
        else
          `AtomSep.ObjLink.ObjDataAtom.id
      if env.contains idProjNm && !atomArg.hasFVar && !atomArg.hasExprMVar then
        if let some (u, idx) ← decodeAtomIdFull? (mkApp (mkConst idProjNm) atomArg) then
          return (some fam, .objAtomId u idx)
  return (some fam, .ambiguous)

structure SlotEntry where
  atom : Expr
  path : Array Bool
  alive : Bool
  fam? : Option Name
  addrKey : AddrFastKey
  deriving Inhabited

structure AtomIndex where
  slots : Array SlotEntry := #[]
  byFamKey : Std.HashMap (Name × AddrFastKey) (Array Nat) := {}
  byFamAmbig : Std.HashMap Name (Array Nat) := {}
  byFamAll : Std.HashMap Name (Array Nat) := {}
  wildcards : Array Nat := #[]
  hasAnyMVar : Bool := false
  deriving Inhabited

def AtomIndex.pushSlot
    (idx : AtomIndex) (atom : Expr) (path : Array Bool)
    (fam? : Option Name) (addrKey : AddrFastKey) : AtomIndex :=
  let slotId := idx.slots.size
  let entry : SlotEntry := {
    atom := atom
    path := path
    alive := true
    fam? := fam?
    addrKey := addrKey
  }
  let slots' := idx.slots.push entry
  let hasM' := idx.hasAnyMVar || atom.hasExprMVar
  match fam? with
  | none =>
    { idx with slots := slots', wildcards := idx.wildcards.push slotId, hasAnyMVar := hasM' }
  | some fam =>
    let allArr := (idx.byFamAll.getD fam #[]).push slotId
    let byAll' := idx.byFamAll.insert fam allArr
    match addrKey with
    | .ambiguous =>
      let ambArr := (idx.byFamAmbig.getD fam #[]).push slotId
      { idx with
        slots := slots'
        byFamAll := byAll'
        byFamAmbig := idx.byFamAmbig.insert fam ambArr
        hasAnyMVar := hasM' }
    | key =>
      let kArr := (idx.byFamKey.getD (fam, key) #[]).push slotId
      { idx with
        slots := slots'
        byFamAll := byAll'
        byFamKey := idx.byFamKey.insert (fam, key) kArr
        hasAnyMVar := hasM' }

def buildAtomIndex
    (atoms : Array Expr) (paths : Array (Array Bool))
    (expandFn : Expr → Expr)
    (knownFamFn : Name → Option Name)
    (isAddrPredFn : Name → Bool)
    (isObjPredFn : Name → Bool) : MetaM AtomIndex := do
  let env ← getEnv
  let lctx ← getLCtx
  let mut idx : AtomIndex := {}
  for i in [0 : atoms.size] do
    let a := atoms[i]!
    let (fam?, key) ← classifyAtomForIndex env lctx expandFn knownFamFn isAddrPredFn isObjPredFn a
    idx := idx.pushSlot a paths[i]! fam? key
  return idx

@[inline] def AtomIndex.consumeSlot (idx : AtomIndex) (slotId : Nat) : AtomIndex :=
  let e := idx.slots[slotId]!
  { idx with slots := idx.slots.set! slotId { e with alive := false } }

/-- Re-instantiate MVars and re-index any previously ambiguous MVar-bearing slots (`O(1)` if `!hasAnyMVar`). -/
def AtomIndex.instantiateIfMVar
    (idx : AtomIndex)
    (expandFn : Expr → Expr)
    (knownFamFn : Name → Option Name)
    (isAddrPredFn : Name → Bool)
    (isObjPredFn : Name → Bool) : MetaM AtomIndex := do
  if !idx.hasAnyMVar then
    return idx
  let env ← getEnv
  let lctx ← getLCtx
  let mut cur := { idx with hasAnyMVar := false }
  for sId in [0 : cur.slots.size] do
    let s := cur.slots[sId]!
    if s.alive then
      if s.atom.hasExprMVar then
        let a' ← instantiateMVars s.atom
        let stillM := a'.hasExprMVar
        let (fam'?, key') ←
          if a' != s.atom then
            classifyAtomForIndex env lctx expandFn knownFamFn isAddrPredFn isObjPredFn a'
          else
            Pure.pure (s.fam?, s.addrKey)
        cur := { cur with
          slots := cur.slots.set! sId { s with atom := a', fam? := fam'?, addrKey := key' }
          hasAnyMVar := cur.hasAnyMVar || stillM }
        -- Note: `sId` was originally inserted under `wildcards` or `byFamAmbig`, which are always
        -- included in candidate queries, so soundness is preserved without mutating old buckets;
        -- if it specialized to a concrete family/key, also register in the specialized bucket.
        if (fam'?, key') != (s.fam?, s.addrKey) then
          if let some fam := fam'? then
            if !(cur.byFamAll.getD fam #[]).contains sId then
              cur := { cur with byFamAll := cur.byFamAll.insert fam ((cur.byFamAll.getD fam #[]).push sId) }
            match key' with
            | .ambiguous =>
              if !(cur.byFamAmbig.getD fam #[]).contains sId then
                cur := { cur with byFamAmbig := cur.byFamAmbig.insert fam ((cur.byFamAmbig.getD fam #[]).push sId) }
            | k =>
              if !(cur.byFamKey.getD (fam, k) #[]).contains sId then
                cur := { cur with byFamKey := cur.byFamKey.insert (fam, k) ((cur.byFamKey.getD (fam, k) #[]).push sId) }
  return cur

/-- Return all live `slotId`s that could match query `q`, in strictly increasing `slotId` order. -/
def AtomIndex.candidatesFor
    (idx : AtomIndex) (q : Expr) (allowMVar : Bool)
    (expandFn : Expr → Expr)
    (knownFamFn : Name → Option Name)
    (isAddrPredFn : Name → Bool)
    (isObjPredFn : Name → Bool) : MetaM (Array Nat) := do
  let env ← getEnv
  let lctx ← getLCtx
  let (qFam?, qKey) ← classifyAtomForIndex env lctx expandFn knownFamFn isAddrPredFn isObjPredFn q
  match qFam? with
  | none =>
    let mut out : Array Nat := #[]
    for sId in [0 : idx.slots.size] do
      if idx.slots[sId]!.alive then
        out := out.push sId
    return out
  | some fam =>
    if allowMVar && (q.hasExprMVar || idx.hasAnyMVar) then
      -- Still strictly respect head family (`fam` + `wildcards`), preserving exact tie-break order.
      let famSlots := idx.byFamAll.getD fam #[]
      if idx.wildcards.isEmpty then
        return famSlots.filter fun sId => idx.slots[sId]!.alive
      else
        let mut raw : Array Nat := #[]
        for sId in famSlots do
          if idx.slots[sId]!.alive then raw := raw.push sId
        for sId in idx.wildcards do
          if idx.slots[sId]!.alive then raw := raw.push sId
        let sorted := raw.qsort (· < ·)
        let mut dedup : Array Nat := #[]
        for sId in sorted do
          if dedup.isEmpty || dedup.back! != sId then
            dedup := dedup.push sId
        return dedup
    else
      match qKey with
      | .ambiguous =>
        let famSlots := idx.byFamAll.getD fam #[]
        if idx.wildcards.isEmpty then
          return famSlots.filter fun sId => idx.slots[sId]!.alive
        else
          let mut raw : Array Nat := #[]
          for sId in famSlots do
            if idx.slots[sId]!.alive then raw := raw.push sId
          for sId in idx.wildcards do
            if idx.slots[sId]!.alive then raw := raw.push sId
          let sorted := raw.qsort (· < ·)
          let mut dedup : Array Nat := #[]
          for sId in sorted do
            if dedup.isEmpty || dedup.back! != sId then
              dedup := dedup.push sId
          return dedup
      | key =>
        let exactArr := idx.byFamKey.getD (fam, key) #[]
        let ambigArr := idx.byFamAmbig.getD fam #[]
        if ambigArr.isEmpty && idx.wildcards.isEmpty then
          return exactArr.filter fun sId => idx.slots[sId]!.alive
        else
          let mut raw : Array Nat := #[]
          for sId in exactArr do
            if idx.slots[sId]!.alive then raw := raw.push sId
          for sId in ambigArr do
            if idx.slots[sId]!.alive then raw := raw.push sId
          for sId in idx.wildcards do
            if idx.slots[sId]!.alive then raw := raw.push sId
          if raw.size ≤ 1 then
            return raw
          let sorted := raw.qsort (· < ·)
          let mut dedup : Array Nat := #[]
          for sId in sorted do
            if dedup.isEmpty || dedup.back! != sId then
              dedup := dedup.push sId
          return dedup

/-- Live slot indices in a specific head family `fam` (plus `wildcards`), ordered by `slotId`. -/
def AtomIndex.liveInFamily (idx : AtomIndex) (fam : Name) : Array Nat := Id.run do
  let famSlots := idx.byFamAll.getD fam #[]
  if idx.wildcards.isEmpty then
    return famSlots.filter fun sId => idx.slots[sId]!.alive
  let mut raw : Array Nat := #[]
  for sId in famSlots do
    if idx.slots[sId]!.alive then raw := raw.push sId
  for sId in idx.wildcards do
    if idx.slots[sId]!.alive then raw := raw.push sId
  if raw.size ≤ 1 then
    return raw
  let sorted := raw.qsort (· < ·)
  let mut dedup : Array Nat := #[]
  for sId in sorted do
    if dedup.isEmpty || dedup.back! != sId then
      dedup := dedup.push sId
  return dedup

end AtomSep.SepTacImpl

end
