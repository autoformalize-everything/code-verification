/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Logic.World
public import ProofLib.Sep.Tree
public import ProofLib.Sep.SpatialPlanner
public import ProofLib.Sep.TacticsCore
public import ProofLib.Sep.MemBridgeCore
public meta import Lean
public meta import ProofLib.Logic.World
public meta import ProofLib.Sep.Tree
public meta import ProofLib.Sep.SpatialPlanner
public meta import ProofLib.Sep.TacticsCore

/-!
# AArch64 `AtomSep.SepProp` Spatial Reflection Combinators & Registration (`ProofLib.Sep.Arm64`)

- **Layer / Role**: Untrusted AArch64 separation-logic backend (`ProofLib:Proof`).
- **Purpose**: Instantiates the architecture-neutral `SepTreeFor` / `sepBigG` / spatial carving
  and coalescing combinators from `ProofLib.Sep.MemBridgeCore` for `AtomSep.SepProp`, defines
  and registers `carbonSepOps` and `carbonSpatialOps` with the architecture-neutral
  `ProofLib.Sep.{Tree,SpatialPlanner,TacticsCore}` engine, and preserves ARM64-defaulting `MetaM`
  convenience wrappers (`flattenSepConj`, `unflattenSepBig`, `pullAtomsToFront`,
  `pullAtomToFrontProof`, `SepTacImpl.asPtsTo?`).
-/

public section

namespace AtomSep

/-- Local `IpmLogic` view of sealed AArch64 `SepProp` (kept non-instance so `ProofLib.IPM.Arm64`
    remains the sole global `IpmLogic SepProp` instance). -/
@[reducible] private def arm64SepIpm : AtomSep.IPM.IpmLogic SepProp where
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

/-! ## 1. Balanced Binary Spatial Tree (`SepTree`) & Kernel Combinators -/

/-- Binary tree of `SepProp` atoms used for `O(log n)`-depth spatial reflection. -/
inductive SepTree : Type where
  | empty : SepTree
  | leaf (P : SepProp) : SepTree
  | node (l r : SepTree) : SepTree
  deriving Inhabited

/-- Interpret a `SepTree` as a `SepProp` assertion. -/
@[expose] def SepTree.eval : SepTree → SepProp
  | .empty => emp
  | .leaf P => P
  | .node l r => l.eval ∗ r.eval

private def SepTree.toFor : SepTree → SepTreeFor SepProp
  | .empty => .empty
  | .leaf P => .leaf P
  | .node l r => .node l.toFor r.toFor

private theorem SepTree.eval_eq_for (t : SepTree) :
    t.eval = @sepTreeEvalG SepProp arm64SepIpm t.toFor := by
  induction t with
  | empty => rfl
  | leaf _ => rfl
  | node l r ihl ihr =>
    dsimp only [SepTree.eval, SepTree.toFor, sepTreeEvalG]
    rw [ihl, ihr]; rfl

private theorem sepBig_eq_G (ps : List SepProp) :
    sepBig ps = @sepBigG SepProp arm64SepIpm ps := by
  induction ps with
  | nil => rfl
  | cons P ps ih => exact congrArg (sepConj P) ih

theorem sepTree_bal_empty (tailL : List SepProp) :
    sepBig tailL = (SepTree.empty.eval ∗ sepBig tailL) := by
  simp only [sepBig_eq_G, SepTree.eval_eq_for]
  exact @sepTreeG_bal_empty SepProp arm64SepIpm tailL

theorem sepTree_bal_leaf (P : SepProp) (tailL : List SepProp) :
    sepBig (P :: tailL) = ((SepTree.leaf P).eval ∗ sepBig tailL) := rfl

theorem sepTree_bal_join (inL midL tailL : List SepProp) (l r : SepTree)
    (hl : sepBig inL = (l.eval ∗ sepBig midL))
    (hr : sepBig midL = (r.eval ∗ sepBig tailL)) :
    sepBig inL = ((SepTree.node l r).eval ∗ sepBig tailL) := by
  simp only [sepBig_eq_G, SepTree.eval_eq_for] at hl hr ⊢
  exact @sepTreeG_bal_join SepProp arm64SepIpm inL midL tailL l.toFor r.toFor hl hr

theorem sepTree_bal_list (ps : List SepProp) (t : SepTree)
    (hBal : sepBig ps = (t.eval ∗ sepBig [])) :
    sepBig ps = t.eval := by
  simp only [sepBig_eq_G, SepTree.eval_eq_for] at hBal ⊢
  exact @sepTreeG_bal_list SepProp arm64SepIpm ps t.toFor hBal

theorem sepTree_bal_top (e : SepProp) (ps : List SepProp) (t : SepTree)
    (hFlat : e = sepBig ps) (hBal : sepBig ps = (t.eval ∗ sepBig [])) :
    e = t.eval := by
  simp only [sepBig_eq_G, SepTree.eval_eq_for] at hFlat hBal ⊢
  exact @sepTreeG_bal_top SepProp arm64SepIpm e ps t.toFor hFlat hBal

/-! ### Zero-`List` Direct Right-Spine `SepTree` Balancing Combinators -/

theorem sepRight_emp_l (Q out : SepProp) (hq : Q = out) : (emp ∗ Q) = out :=
  @sepRightG_emp_l SepProp arm64SepIpm Q out hq

theorem sepRight_emp_r (P out : SepProp) (hp : P = out) : (P ∗ emp) = out :=
  @sepRightG_emp_r SepProp arm64SepIpm P out hp

theorem sepRight_assoc (A B C out : SepProp) (h : (A ∗ (B ∗ C)) = out) : ((A ∗ B) ∗ C) = out :=
  @sepRightG_assoc SepProp arm64SepIpm A B C out h

theorem sepRight_cons (A Q R : SepProp) (hq : Q = R) : (A ∗ Q) = (A ∗ R) :=
  @sepRightG_cons SepProp arm64SepIpm A Q R hq

theorem sepTree_bal_acc_empty (acc : SepProp) : acc = (SepTree.empty.eval ∗ acc) :=
  @sepTreeG_bal_acc_empty SepProp arm64SepIpm acc

theorem sepTree_bal_acc_leaf (P acc : SepProp) : (P ∗ acc) = ((SepTree.leaf P).eval ∗ acc) := rfl

theorem sepTree_bal_acc_last (P : SepProp) : P = ((SepTree.leaf P).eval ∗ emp) :=
  @sepTreeG_bal_acc_last SepProp arm64SepIpm P

theorem sepTree_bal_acc_join (inP midP tailP : SepProp) (l r : SepTree)
    (hl : inP = (l.eval ∗ midP)) (hr : midP = (r.eval ∗ tailP)) :
    inP = ((SepTree.node l r).eval ∗ tailP) := by
  simp only [SepTree.eval_eq_for] at hl hr ⊢
  exact @sepTreeG_bal_acc_join SepProp arm64SepIpm inP midP tailP l.toFor r.toFor hl hr

theorem sepTree_bal_acc_top (inP : SepProp) (t : SepTree) (h : inP = (t.eval ∗ emp)) :
    inP = t.eval := by
  simp only [SepTree.eval_eq_for] at h ⊢
  exact @sepTreeG_bal_acc_top SepProp arm64SepIpm inP t.toFor h

/-! ### Unflattening `SepTree` to Right-Associated `SepProp` -/

theorem sepTree_all_empty_empty : SepTree.empty.eval = emp := rfl

theorem sepTree_all_empty_node (l r : SepTree) (hl : l.eval = emp) (hr : r.eval = emp) :
    (SepTree.node l r).eval = emp := by
  simp only [SepTree.eval_eq_for] at hl hr ⊢
  exact @sepTreeG_all_empty_node SepProp arm64SepIpm l.toFor r.toFor hl hr

theorem sepTree_empty_cat (acc : SepProp) : (SepTree.empty.eval ∗ acc) = acc :=
  @sepTreeG_empty_cat SepProp arm64SepIpm acc

theorem sepTree_leaf_cat (P acc : SepProp) : ((SepTree.leaf P).eval ∗ acc) = (P ∗ acc) := rfl

theorem sepTree_leaf_last (P : SepProp) : ((SepTree.leaf P).eval ∗ emp) = P :=
  @sepTreeG_leaf_last SepProp arm64SepIpm P

theorem sepTree_node_cat (l r : SepTree) (acc mid out : SepProp)
    (hr : (r.eval ∗ acc) = mid) (hl : (l.eval ∗ mid) = out) :
    ((SepTree.node l r).eval ∗ acc) = out := by
  simp only [SepTree.eval_eq_for] at hr hl ⊢
  exact @sepTreeG_node_cat SepProp arm64SepIpm l.toFor r.toFor acc mid out hr hl

theorem sepTree_unflatten_top (t : SepTree) (out : SepProp) (h : (t.eval ∗ emp) = out) :
    t.eval = out := by
  simp only [SepTree.eval_eq_for] at h ⊢
  exact @sepTreeG_unflatten_top SepProp arm64SepIpm t.toFor out h

/-! ### `O(log n)` Leaf Extraction, Persistent Duplication, & In-Place Leftover Insertion -/

theorem sepTree_pull_leaf (P : SepProp) : (SepTree.leaf P).eval = (P ∗ SepTree.empty.eval) :=
  @sepTreeG_pull_leaf SepProp arm64SepIpm P

theorem sepTree_pull_left (P : SepProp) (l l' r : SepTree)
    (h : l.eval = (P ∗ l'.eval)) :
    (SepTree.node l r).eval = (P ∗ (SepTree.node l' r).eval) := by
  simp only [SepTree.eval_eq_for] at h ⊢
  exact @sepTreeG_pull_left SepProp arm64SepIpm P l.toFor l'.toFor r.toFor h

theorem sepTree_pull_right (P : SepProp) (l r r' : SepTree)
    (h : r.eval = (P ∗ r'.eval)) :
    (SepTree.node l r).eval = (P ∗ (SepTree.node l r').eval) := by
  simp only [SepTree.eval_eq_for] at h ⊢
  exact @sepTreeG_pull_right SepProp arm64SepIpm P l.toFor r.toFor r'.toFor h

theorem sepTree_dup_of_pull (t t' : SepTree) (C : SepProp) [SepPersistent C]
    (h : t.eval = (C ∗ t'.eval)) : t.eval = (C ∗ t.eval) := by
  simp only [SepTree.eval_eq_for] at h ⊢
  exact @sepTreeG_dup_of_pull SepProp arm64SepIpm t.toFor t'.toFor C inferInstance h

theorem sepTree_ins_empty (R : SepProp) : (R ∗ SepTree.empty.eval) = (SepTree.leaf R).eval :=
  @sepTreeG_ins_empty SepProp arm64SepIpm R

theorem sepTree_ins_pair (R1 R2 : SepProp) :
    ((R1 ∗ R2) ∗ SepTree.empty.eval) = (SepTree.node (.leaf R1) (.leaf R2)).eval := by
  simp only [SepTree.eval_eq_for]
  exact @sepTreeG_ins_pair SepProp arm64SepIpm R1 R2

theorem sepTree_ins_left (Rem : SepProp) (l l' r : SepTree)
    (h : (Rem ∗ l.eval) = l'.eval) :
    (Rem ∗ (SepTree.node l r).eval) = (SepTree.node l' r).eval := by
  simp only [SepTree.eval_eq_for] at h ⊢
  exact @sepTreeG_ins_left SepProp arm64SepIpm Rem l.toFor l'.toFor r.toFor h

theorem sepTree_ins_right (Rem : SepProp) (l r r' : SepTree)
    (h : (Rem ∗ r.eval) = r'.eval) :
    (Rem ∗ (SepTree.node l r).eval) = (SepTree.node l r').eval := by
  simp only [SepTree.eval_eq_for] at h ⊢
  exact @sepTreeG_ins_right SepProp arm64SepIpm Rem l.toFor r.toFor r'.toFor h

/-! ### Phase 1 Pure Extraction Over `SepTree` -/

theorem sepTree_extract_false (t t' : SepTree) (FullRHS : SepProp)
    (hpull : t.eval = (⌜False⌝ ∗ t'.eval)) : t.eval ⊢ FullRHS := by
  simp only [SepTree.eval_eq_for] at hpull ⊢
  exact @sepTreeG_extract_false SepProp arm64SepIpm t.toFor t'.toFor FullRHS hpull

theorem sepTree_drop_true (t t' : SepTree) (FullRHS : SepProp)
    (hpull : t.eval = (⌜True⌝ ∗ t'.eval)) (h : t'.eval ⊢ FullRHS) : t.eval ⊢ FullRHS := by
  simp only [SepTree.eval_eq_for] at hpull h ⊢
  exact @sepTreeG_drop_true SepProp arm64SepIpm t.toFor t'.toFor FullRHS hpull h

theorem sepTree_extract_pure (t t' : SepTree) (φ : Prop) (FullRHS : SepProp)
    (hpull : t.eval = (⌜φ⌝ ∗ t'.eval)) (h : φ → (t'.eval ⊢ FullRHS)) : t.eval ⊢ FullRHS := by
  simp only [SepTree.eval_eq_for] at hpull h ⊢
  exact @sepTreeG_extract_pure SepProp arm64SepIpm t.toFor t'.toFor φ FullRHS hpull h

/-! ### `O(log m)` Divide-and-Conquer Equality, Entailment, & `bupd` Composition -/

theorem sepTree_step_eq (P Q : SepProp) (inT outT : SepTree)
    (hpull : inT.eval = (P ∗ outT.eval)) (heq : P = Q) :
    inT.eval = ((SepTree.leaf Q).eval ∗ outT.eval) := by
  simp only [SepTree.eval_eq_for] at hpull ⊢
  exact @sepTreeG_step_eq SepProp arm64SepIpm P Q inT.toFor outT.toFor hpull heq

theorem sepTree_comp_eq (t0 t1 t2 qL qR : SepTree)
    (hL : t0.eval = (qL.eval ∗ t1.eval)) (hR : t1.eval = (qR.eval ∗ t2.eval)) :
    t0.eval = ((SepTree.node qL qR).eval ∗ t2.eval) := by
  simp only [SepTree.eval_eq_for] at hL hR ⊢
  exact @sepTreeG_comp_eq SepProp arm64SepIpm t0.toFor t1.toFor t2.toFor qL.toFor qR.toFor hL hR

theorem sepTree_close_perm_eq (t0 tOut qT : SepTree)
    (hPerm : t0.eval = (qT.eval ∗ tOut.eval)) (hEmpty : tOut.eval = emp) :
    t0.eval = qT.eval := by
  simp only [SepTree.eval_eq_for] at hPerm hEmpty ⊢
  exact @sepTreeG_close_perm_eq SepProp arm64SepIpm t0.toFor tOut.toFor qT.toFor hPerm hEmpty

theorem sepTree_finish_perm_eq (lhs rhs : SepProp) (tL tR : SepTree)
    (hL : lhs = tL.eval) (hR : rhs = tR.eval) (hEq : tL.eval = tR.eval) : lhs = rhs := by
  simp only [SepTree.eval_eq_for] at hL hR hEq
  exact @sepTreeG_finish_perm_eq SepProp arm64SepIpm lhs rhs tL.toFor tR.toFor hL hR hEq

theorem sepTree_pull_multi_empty (lhs target frameExpr : SepProp) (tL : SepTree)
    (hL : lhs = tL.eval) (hT : target = emp) (hF : tL.eval = frameExpr) :
    lhs = (target ∗ frameExpr) := by
  simp only [SepTree.eval_eq_for] at hL hF
  exact @sepTreeG_pull_multi_empty SepProp arm64SepIpm lhs target frameExpr tL.toFor hL hT hF

theorem sepTree_pull_multi_finish (lhs target frameExpr : SepProp) (tL tT tRem : SepTree)
    (hL : lhs = tL.eval) (hT : target = tT.eval) (hF : tRem.eval = frameExpr)
    (h : tL.eval = (tT.eval ∗ tRem.eval)) : lhs = (target ∗ frameExpr) := by
  simp only [SepTree.eval_eq_for] at hL hT hF h
  exact @sepTreeG_pull_multi_finish SepProp arm64SepIpm lhs target frameExpr
    tL.toFor tT.toFor tRem.toFor hL hT hF h

theorem sepTree_bupd_of_plain (P Out : SepProp) (h : P ⊢ Out) : P ⊢ |==> Out :=
  @sepTreeG_bupd_of_plain SepProp arm64SepIpm P Out h

theorem sepTree_step_drop_true_plain (t : SepTree) (Q : SepProp) (heqQ : ⌜True⌝ = Q) :
    t.eval ⊢ ((SepTree.leaf Q).eval ∗ t.eval) := by
  simp only [SepTree.eval_eq_for]
  exact @sepTreeG_step_drop_true_plain SepProp arm64SepIpm t.toFor Q heqQ

theorem sepTree_step_pure_plain (t : SepTree) (Q : SepProp) (ψ : Prop)
    (heqQ : ⌜ψ⌝ = Q) (hψ : ψ) : t.eval ⊢ ((SepTree.leaf Q).eval ∗ t.eval) := by
  simp only [SepTree.eval_eq_for]
  exact @sepTreeG_step_pure_plain SepProp arm64SepIpm t.toFor Q ψ heqQ hψ

theorem sepTree_step_match_plain (P Q : SepProp) (inT outT : SepTree)
    (hpull : inT.eval = (P ∗ outT.eval)) (heq : P = Q) :
    inT.eval ⊢ ((SepTree.leaf Q).eval ∗ outT.eval) := by
  simp only [SepTree.eval_eq_for] at hpull ⊢
  exact @sepTreeG_step_match_plain SepProp arm64SepIpm P Q inT.toFor outT.toFor hpull heq

theorem sepTree_step_stack_plain (spL spR : BitVec 64) (cap need : Nat)
    (P Q : SepProp) (inT outT : SepTree)
    (hpull : inT.eval = (P ∗ outT.eval))
    (heqP : P = StackBelow spL cap) (heqQ : StackBelow spR need = Q)
    (hsp : spL = spR) (hle : need ≤ cap) :
    inT.eval ⊢ ((SepTree.leaf Q).eval ∗ outT.eval) := by
  simp only [SepTree.eval_eq_for] at hpull ⊢
  exact @sepTreeG_step_stack_plain SepProp arm64SepIpm spL spR cap need P Q
    inT.toFor outT.toFor hpull heqP heqQ hsp hle

theorem sepTree_step_carve_0_plain (P Q : SepProp) (inT outT : SepTree)
    (hpull : inT.eval = (P ∗ outT.eval)) (hcarve : P ⊢ Q) :
    inT.eval ⊢ ((SepTree.leaf Q).eval ∗ outT.eval) := by
  simp only [SepTree.eval_eq_for] at hpull ⊢
  exact @sepTreeG_step_carve_0_plain SepProp arm64SepIpm P Q inT.toFor outT.toFor hpull hcarve

theorem sepTree_step_carve_1_plain (P Q R1 : SepProp) (inT linT outT : SepTree)
    (hpull : inT.eval = (P ∗ linT.eval)) (hins : (R1 ∗ linT.eval) = outT.eval)
    (hcarve : P ⊢ (Q ∗ R1)) :
    inT.eval ⊢ ((SepTree.leaf Q).eval ∗ outT.eval) := by
  simp only [SepTree.eval_eq_for] at hpull hins ⊢
  exact @sepTreeG_step_carve_1_plain SepProp arm64SepIpm P Q R1
    inT.toFor linT.toFor outT.toFor hpull hins hcarve

theorem sepTree_step_carve_2_plain (P Q R1 R2 : SepProp) (inT linT outT : SepTree)
    (hpull : inT.eval = (P ∗ linT.eval)) (hins : ((R1 ∗ R2) ∗ linT.eval) = outT.eval)
    (hcarve : P ⊢ (Q ∗ (R1 ∗ R2))) :
    inT.eval ⊢ ((SepTree.leaf Q).eval ∗ outT.eval) := by
  simp only [SepTree.eval_eq_for] at hpull hins ⊢
  exact @sepTreeG_step_carve_2_plain SepProp arm64SepIpm P Q R1 R2
    inT.toFor linT.toFor outT.toFor hpull hins hcarve

theorem sepTree_comp_plain (t0 t1 t2 qL qR : SepTree)
    (hL : t0.eval ⊢ (qL.eval ∗ t1.eval)) (hR : t1.eval ⊢ (qR.eval ∗ t2.eval)) :
    t0.eval ⊢ ((SepTree.node qL qR).eval ∗ t2.eval) := by
  simp only [SepTree.eval_eq_for] at hL hR ⊢
  exact @sepTreeG_comp_plain SepProp arm64SepIpm t0.toFor t1.toFor t2.toFor qL.toFor qR.toFor hL hR

theorem sepTree_step_persist_bupd (addrL addrR : BitVec 64) (dq : Dfrac)
    (bsL bsR : List (BitVec 8)) (P Q : SepProp) (inT outT : SepTree)
    (hpull : inT.eval = (P ∗ outT.eval))
    (heqP : P = ptsTo addrL dq bsL) (heqQ : ptsTo addrR .discarded bsR = Q)
    (haddr : addrL = addrR) (hbs : bsL = bsR) :
    inT.eval ⊢ |==> ((SepTree.leaf Q).eval ∗ outT.eval) := by
  simp only [SepTree.eval_eq_for] at hpull ⊢
  exact @sepTreeG_step_persist_bupd SepProp arm64SepIpm addrL addrR dq bsL bsR P Q
    inT.toFor outT.toFor hpull heqP heqQ haddr hbs

theorem sepTree_step_uninit_bupd (addrL addrR : BitVec 64)
    (bs : List (BitVec 8)) (len : Nat) (P Q : SepProp) (inT outT : SepTree)
    (hpull : inT.eval = (P ∗ outT.eval))
    (heqP : P = ptsTo addrL .full bs) (heqQ : ptsToUninit addrR len = Q)
    (haddr : addrL = addrR) (hlen : bs.length = len) :
    inT.eval ⊢ |==> ((SepTree.leaf Q).eval ∗ outT.eval) := by
  simp only [SepTree.eval_eq_for] at hpull ⊢
  exact @sepTreeG_step_uninit_bupd SepProp arm64SepIpm addrL addrR bs len P Q
    inT.toFor outT.toFor hpull heqP heqQ haddr hlen

theorem sepTree_step_carve_0_bupd (P Q : SepProp) (inT outT : SepTree)
    (hpull : inT.eval = (P ∗ outT.eval)) (hcarve : P ⊢ |==> Q) :
    inT.eval ⊢ |==> ((SepTree.leaf Q).eval ∗ outT.eval) := by
  simp only [SepTree.eval_eq_for] at hpull ⊢
  exact @sepTreeG_step_carve_0_bupd SepProp arm64SepIpm P Q inT.toFor outT.toFor hpull hcarve

theorem sepTree_step_carve_1_bupd (P Q R1 : SepProp) (inT linT outT : SepTree)
    (hpull : inT.eval = (P ∗ linT.eval)) (hins : (R1 ∗ linT.eval) = outT.eval)
    (hcarve : P ⊢ |==> (Q ∗ R1)) :
    inT.eval ⊢ |==> ((SepTree.leaf Q).eval ∗ outT.eval) := by
  simp only [SepTree.eval_eq_for] at hpull hins ⊢
  exact @sepTreeG_step_carve_1_bupd SepProp arm64SepIpm P Q R1
    inT.toFor linT.toFor outT.toFor hpull hins hcarve

theorem sepTree_step_carve_2_bupd (P Q R1 R2 : SepProp) (inT linT outT : SepTree)
    (hpull : inT.eval = (P ∗ linT.eval)) (hins : ((R1 ∗ R2) ∗ linT.eval) = outT.eval)
    (hcarve : P ⊢ |==> (Q ∗ (R1 ∗ R2))) :
    inT.eval ⊢ |==> ((SepTree.leaf Q).eval ∗ outT.eval) := by
  simp only [SepTree.eval_eq_for] at hpull hins ⊢
  exact @sepTreeG_step_carve_2_bupd SepProp arm64SepIpm P Q R1 R2
    inT.toFor linT.toFor outT.toFor hpull hins hcarve

theorem sepTree_comp_bupd (t0 t1 t2 qL qR : SepTree)
    (hL : t0.eval ⊢ |==> (qL.eval ∗ t1.eval)) (hR : t1.eval ⊢ |==> (qR.eval ∗ t2.eval)) :
    t0.eval ⊢ |==> ((SepTree.node qL qR).eval ∗ t2.eval) := by
  simp only [SepTree.eval_eq_for] at hL hR ⊢
  exact @sepTreeG_comp_bupd SepProp arm64SepIpm t0.toFor t1.toFor t2.toFor qL.toFor qR.toFor hL hR

theorem sepTree_finish_00_plain (t0 : SepTree) (rhs : SepProp) (hR : rhs = emp) :
    t0.eval ⊢ rhs := by
  simp only [SepTree.eval_eq_for]
  exact @sepTreeG_finish_00_plain SepProp arm64SepIpm t0.toFor rhs hR

theorem sepTree_finish_k0_plain (t0 qAct tRem : SepTree) (rhs : SepProp)
    (hR : rhs = qAct.eval) (hAct : t0.eval ⊢ (qAct.eval ∗ tRem.eval)) :
    t0.eval ⊢ rhs := by
  simp only [SepTree.eval_eq_for] at hR hAct ⊢
  exact @sepTreeG_finish_k0_plain SepProp arm64SepIpm t0.toFor qAct.toFor tRem.toFor rhs hR hAct

theorem sepTree_finish_k0_bupd (t0 qAct tRem : SepTree) (rhs : SepProp)
    (hR : rhs = qAct.eval) (hAct : t0.eval ⊢ |==> (qAct.eval ∗ tRem.eval)) :
    t0.eval ⊢ |==> rhs := by
  simp only [SepTree.eval_eq_for] at hR hAct ⊢
  exact @sepTreeG_finish_k0_bupd SepProp arm64SepIpm t0.toFor qAct.toFor tRem.toFor rhs hR hAct

theorem sepTree_finish_0u_plain (t0 qUnm : SepTree) (lhsRem rhsRem rhs : SepProp)
    (hR : rhs = qUnm.eval) (hUnL : t0.eval = lhsRem) (hUnR : qUnm.eval = rhsRem)
    (hRes : lhsRem ⊢ rhsRem) : t0.eval ⊢ rhs := by
  simp only [SepTree.eval_eq_for] at hR hUnL hUnR ⊢
  exact @sepTreeG_finish_0u_plain SepProp arm64SepIpm t0.toFor qUnm.toFor lhsRem rhsRem rhs
    hR hUnL hUnR hRes

theorem sepTree_finish_0u_bupd (t0 qUnm : SepTree) (lhsRem rhsRem rhs : SepProp)
    (hR : rhs = qUnm.eval) (hUnL : t0.eval = lhsRem) (hUnR : qUnm.eval = rhsRem)
    (hRes : lhsRem ⊢ |==> rhsRem) : t0.eval ⊢ |==> rhs := by
  simp only [SepTree.eval_eq_for] at hR hUnL hUnR ⊢
  exact @sepTreeG_finish_0u_bupd SepProp arm64SepIpm t0.toFor qUnm.toFor lhsRem rhsRem rhs
    hR hUnL hUnR hRes

theorem sepTree_finish_ku_plain (t0 qAct tRem qUnm : SepTree) (lhsRem rhsRem rhs : SepProp)
    (hR : rhs = (SepTree.node qAct qUnm).eval)
    (hAct : t0.eval ⊢ (qAct.eval ∗ tRem.eval))
    (hUnL : tRem.eval = lhsRem) (hUnR : qUnm.eval = rhsRem)
    (hRes : lhsRem ⊢ rhsRem) : t0.eval ⊢ rhs := by
  simp only [SepTree.eval_eq_for] at hR hAct hUnL hUnR ⊢
  exact @sepTreeG_finish_ku_plain SepProp arm64SepIpm t0.toFor qAct.toFor tRem.toFor qUnm.toFor
    lhsRem rhsRem rhs hR hAct hUnL hUnR hRes

theorem sepTree_finish_ku_bupd (t0 qAct tRem qUnm : SepTree) (lhsRem rhsRem rhs : SepProp)
    (hR : rhs = (SepTree.node qAct qUnm).eval)
    (hAct : t0.eval ⊢ |==> (qAct.eval ∗ tRem.eval))
    (hUnL : tRem.eval = lhsRem) (hUnR : qUnm.eval = rhsRem)
    (hRes : lhsRem ⊢ |==> rhsRem) : t0.eval ⊢ |==> rhs := by
  simp only [SepTree.eval_eq_for] at hR hAct hUnL hUnR ⊢
  exact @sepTreeG_finish_ku_bupd SepProp arm64SepIpm t0.toFor qAct.toFor tRem.toFor qUnm.toFor
    lhsRem rhsRem rhs hR hAct hUnL hUnR hRes

/-! ## 2. Spatial Coalescing, Carving, & Re-Merging Specializations -/

theorem ptsTo_coalesce_entails {addr1 addr2 : BitVec 64} {dq : Dfrac}
    {bs1 bs2 : List (BitVec 8)}
    (hadj : addr1 + BitVec.ofNat 64 bs1.length = addr2) :
    (ptsTo addr1 dq bs1 ∗ ptsTo addr2 dq bs2) ⊢ ptsTo addr1 dq (bs1 ++ bs2) :=
  @ptsToG_coalesce_entails SepProp arm64SepIpm addr1 addr2 dq bs1 bs2 hadj

theorem ptsTo_coalesce_step_eq {P A2 : SepProp} {addr1 addr2 : BitVec 64} {dq1 dq2 : Dfrac}
    {bs1 bs2 : List (BitVec 8)}
    (h1 : P ⊢ ptsTo addr1 dq1 bs1) (ha2 : A2 = ptsTo addr2 dq2 bs2)
    (hdq : dq2 = dq1) (hadj : addr1 + BitVec.ofNat 64 bs1.length = addr2) :
    (P ∗ A2) ⊢ ptsTo addr1 dq1 (bs1 ++ bs2) :=
  @ptsToG_coalesce_step_eq SepProp arm64SepIpm P A2 addr1 addr2 dq1 dq2 bs1 bs2 h1 ha2 hdq hadj

theorem ptsToUninit_coalesce_entails {addr1 addr2 : BitVec 64} {m n : Nat}
    (hadj : addr1 + BitVec.ofNat 64 m = addr2) :
    (ptsToUninit addr1 m ∗ ptsToUninit addr2 n) ⊢ ptsToUninit addr1 (m + n) :=
  @ptsToUninitG_coalesce_entails SepProp arm64SepIpm addr1 addr2 m n hadj

theorem ptsToUninit_coalesce_step_eq {P A2 : SepProp} {addr1 addr2 : BitVec 64} {m n : Nat}
    (h1 : P ⊢ ptsToUninit addr1 m) (ha2 : A2 = ptsToUninit addr2 n)
    (hadj : addr1 + BitVec.ofNat 64 m = addr2) :
    (P ∗ A2) ⊢ ptsToUninit addr1 (m + n) :=
  @ptsToUninitG_coalesce_step_eq SepProp arm64SepIpm P A2 addr1 addr2 m n h1 ha2 hadj

theorem sepTree_pull_cons (A B : SepProp) (t0 t1 t2 : SepTree)
    (h1 : t0.eval = (A ∗ t1.eval)) (h2 : t1.eval = (B ∗ t2.eval)) :
    t0.eval = ((A ∗ B) ∗ t2.eval) := by
  simp only [SepTree.eval_eq_for] at h1 h2 ⊢
  exact @sepTreeG_pull_cons SepProp arm64SepIpm A B t0.toFor t1.toFor t2.toFor h1 h2

theorem reaches_coalesce_ptsTo_pair_after_regs {onExit : Arm64.Process.ProcessOutcome → Prop}
    {pc : BitVec 64} {ctx R : SepProp} {rb : MachineRegs}
    {A1 A2 : SepProp} {addr1 addr2 : BitVec 64} {dq1 dq2 : Dfrac}
    {bs1 bs2 : List (BitVec 8)} {post : BitVec 64 → SepProp}
    (ha1 : A1 = ptsTo addr1 dq1 bs1) (ha2 : A2 = ptsTo addr2 dq2 bs2)
    (hdq : dq2 = dq1) (hadj : addr1 + BitVec.ofNat 64 bs1.length = addr2)
    (h : Reaches onExit pc (ctx ∗ regsOwn rb ∗ ptsTo addr1 dq1 (bs1 ++ bs2) ∗ R) post) :
    Reaches onExit pc (ctx ∗ regsOwn rb ∗ A1 ∗ A2 ∗ R) post := by
  subst ha1 ha2 hdq
  refine Reaches.mono_pre ?_ h
  refine sepConj_mono_right ctx (sepConj_mono_right (regsOwn rb) ?_)
  rw [← sepConj_assoc (ptsTo addr1 _ bs1)]
  exact sepConj_mono_left R (ptsTo_coalesce_entails hadj)

theorem spatial_ptsTo_whole_eq {baseL addrR : BitVec 64} {dqL dqR : Dfrac}
    {bsL bsR : List (BitVec 8)}
    (haddr : baseL = addrR) (hdq : dqL = dqR) (hbs : bsL = bsR) :
    ptsTo baseL dqL bsL ⊢ ptsTo addrR dqR bsR :=
  @spatialG_ptsTo_whole_eq SepProp arm64SepIpm baseL addrR dqL dqR bsL bsR haddr hdq hbs

theorem spatial_ptsTo_carve_prefix {baseL addrR sufAddr : BitVec 64} {dqL dqR : Dfrac}
    {bsL bsR : List (BitVec 8)} {len : Nat}
    (haddr : baseL = addrR) (hdq : dqL = dqR)
    (hsuf : baseL + BitVec.ofNat 64 len = sufAddr)
    (hle : len ≤ bsL.length) (hbs : bsL.take len = bsR) :
    ptsTo baseL dqL bsL ⊢ (ptsTo addrR dqR bsR ∗ ptsTo sufAddr dqL (bsL.drop len)) :=
  @spatialG_ptsTo_carve_prefix SepProp arm64SepIpm baseL addrR sufAddr dqL dqR bsL bsR len
    haddr hdq hsuf hle hbs

theorem spatial_ptsTo_carve_suffix {baseL addrR : BitVec 64} {dqL dqR : Dfrac}
    {bsL bsR : List (BitVec 8)} {off : Nat}
    (haddr : baseL + BitVec.ofNat 64 off = addrR) (hdq : dqL = dqR)
    (hle : off ≤ bsL.length) (hbs : bsL.drop off = bsR) :
    ptsTo baseL dqL bsL ⊢ (ptsTo addrR dqR bsR ∗ ptsTo baseL dqL (bsL.take off)) :=
  @spatialG_ptsTo_carve_suffix SepProp arm64SepIpm baseL addrR dqL dqR bsL bsR off
    haddr hdq hle hbs

theorem spatial_ptsTo_carve_mid {baseL addrR sufAddr : BitVec 64} {dqL dqR : Dfrac}
    {bsL bsR : List (BitVec 8)} {off len sufOff : Nat}
    (haddr : baseL + BitVec.ofNat 64 off = addrR) (hdq : dqL = dqR)
    (hsufOff : off + len = sufOff) (hsuf : baseL + BitVec.ofNat 64 sufOff = sufAddr)
    (hle : sufOff ≤ bsL.length) (hbs : (bsL.drop off).take len = bsR) :
    ptsTo baseL dqL bsL ⊢ (ptsTo addrR dqR bsR ∗
      (ptsTo baseL dqL (bsL.take off) ∗ ptsTo sufAddr dqL (bsL.drop sufOff))) :=
  @spatialG_ptsTo_carve_mid SepProp arm64SepIpm baseL addrR sufAddr dqL dqR bsL bsR off len sufOff
    haddr hdq hsufOff hsuf hle hbs

theorem spatial_ptsToUninit_whole_eq {baseL addrR : BitVec 64} {capL lenR : Nat}
    (haddr : baseL = addrR) (hlen : capL = lenR) :
    ptsToUninit baseL capL ⊢ ptsToUninit addrR lenR :=
  @spatialG_ptsToUninit_whole_eq SepProp arm64SepIpm baseL addrR capL lenR haddr hlen

theorem spatial_ptsToUninit_carve_prefix {baseL addrR sufAddr : BitVec 64}
    {capL len remCap : Nat}
    (haddr : baseL = addrR) (hsuf : baseL + BitVec.ofNat 64 len = sufAddr)
    (hle : len ≤ capL) (hrem : capL - len = remCap) :
    ptsToUninit baseL capL ⊢ (ptsToUninit addrR len ∗ ptsToUninit sufAddr remCap) :=
  @spatialG_ptsToUninit_carve_prefix SepProp arm64SepIpm baseL addrR sufAddr capL len remCap
    haddr hsuf hle hrem

theorem spatial_ptsToUninit_carve_suffix {baseL addrR : BitVec 64} {capL off len : Nat}
    (haddr : baseL + BitVec.ofNat 64 off = addrR) (heq : off + len = capL) :
    ptsToUninit baseL capL ⊢ (ptsToUninit addrR len ∗ ptsToUninit baseL off) :=
  @spatialG_ptsToUninit_carve_suffix SepProp arm64SepIpm baseL addrR capL off len haddr heq

theorem spatial_ptsToUninit_carve_mid {baseL addrR sufAddr : BitVec 64}
    {capL off len sufOff remCap : Nat}
    (haddr : baseL + BitVec.ofNat 64 off = addrR)
    (hsufOff : off + len = sufOff) (hsuf : baseL + BitVec.ofNat 64 sufOff = sufAddr)
    (hle : sufOff ≤ capL) (hrem : capL - sufOff = remCap) :
    ptsToUninit baseL capL ⊢
      (ptsToUninit addrR len ∗ (ptsToUninit baseL off ∗ ptsToUninit sufAddr remCap)) :=
  @spatialG_ptsToUninit_carve_mid SepProp arm64SepIpm baseL addrR sufAddr capL off len sufOff remCap
    haddr hsufOff hsuf hle hrem

theorem spatial_ptsTo_bupd_uninit_0 {P Q : SepProp} {addr : BitVec 64}
    {bs : List (BitVec 8)} {len : Nat}
    (h : P ⊢ ptsTo addr .full bs) (hlen : bs.length = len)
    (heqQ : ptsToUninit addr len = Q) : P ⊢ |==> Q :=
  @spatialG_ptsTo_bupd_uninit_0 SepProp arm64SepIpm P Q addr bs len h hlen heqQ

theorem spatial_ptsTo_bupd_uninit_rem {P Q Rem : SepProp} {addr : BitVec 64}
    {bs : List (BitVec 8)} {len : Nat}
    (h : P ⊢ (ptsTo addr .full bs ∗ Rem)) (hlen : bs.length = len)
    (heqQ : ptsToUninit addr len = Q) : P ⊢ |==> (Q ∗ Rem) :=
  @spatialG_ptsTo_bupd_uninit_rem SepProp arm64SepIpm P Q Rem addr bs len h hlen heqQ

theorem spatial_ptsTo_bupd_persist_0 {P Q : SepProp} {addr : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)}
    (h : P ⊢ ptsTo addr dq bs) (heqQ : ptsTo addr .discarded bs = Q) : P ⊢ |==> Q :=
  @spatialG_ptsTo_bupd_persist_0 SepProp arm64SepIpm P Q addr dq bs h heqQ

theorem spatial_ptsTo_bupd_persist_rem {P Q Rem : SepProp} {addr : BitVec 64} {dq : Dfrac}
    {bs : List (BitVec 8)}
    (h : P ⊢ (ptsTo addr dq bs ∗ Rem)) (heqQ : ptsTo addr .discarded bs = Q) :
    P ⊢ |==> (Q ∗ Rem) :=
  @spatialG_ptsTo_bupd_persist_rem SepProp arm64SepIpm P Q Rem addr dq bs h heqQ

theorem spatial_carve_match_0 {P mid Q : SepProp} (h : P ⊢ mid) (heq : mid = Q) : P ⊢ Q :=
  @spatialG_carve_match_0 SepProp arm64SepIpm P mid Q h heq

theorem spatial_carve_match_rem {P mid Q Rem : SepProp}
    (h : P ⊢ (mid ∗ Rem)) (heq : mid = Q) : P ⊢ (Q ∗ Rem) :=
  @spatialG_carve_match_rem SepProp arm64SepIpm P mid Q Rem h heq

theorem spatial_carve_drop_rem_plain {P Q Rem : SepProp} (h : P ⊢ (Q ∗ Rem)) : P ⊢ Q :=
  @spatialG_carve_drop_rem_plain SepProp arm64SepIpm P Q Rem h

theorem spatial_carve_drop_rem_bupd {P Q Rem : SepProp} (h : P ⊢ |==> (Q ∗ Rem)) : P ⊢ |==> Q :=
  @spatialG_carve_drop_rem_bupd SepProp arm64SepIpm P Q Rem h

theorem sepProp_rfl (P : SepProp) : P = P := rfl

theorem sepProp_symm {P Q : SepProp} (h : P = Q) : Q = P := h.symm

/-! ## 3. `sepBig` Flattening, Permutation, Framing, & `sep_rw` Specializations -/

theorem emp_eq_sepBig_nil : emp = sepBig [] := rfl

theorem sepConj_eq_sepBig_pair (P Q : SepProp) : (P ∗ Q) = sepBig [P, Q] := by
  rw [sepBig_eq_G]; exact @sepConj_eq_sepBigG_pair SepProp arm64SepIpm P Q

theorem flatten_emp (acc : List SepProp) : (emp ∗ sepBig acc) = sepBig acc := by
  simp only [sepBig_eq_G]; exact @flattenG_emp SepProp arm64SepIpm acc

theorem flatten_atom (P : SepProp) (acc : List SepProp) : (P ∗ sepBig acc) = sepBig (P :: acc) := rfl

theorem flatten_sepConj (P Q : SepProp) (acc mid out : List SepProp)
    (hq : (Q ∗ sepBig acc) = sepBig mid) (hp : (P ∗ sepBig mid) = sepBig out) :
    ((P ∗ Q) ∗ sepBig acc) = sepBig out := by
  simp only [sepBig_eq_G] at hq hp ⊢
  exact @flattenG_sepConj SepProp arm64SepIpm P Q acc mid out hq hp

theorem flatten_top (P : SepProp) (out : List SepProp)
    (h : (P ∗ sepBig []) = sepBig out) : P = sepBig out := by
  simp only [sepBig_eq_G] at h ⊢
  exact @flattenG_top SepProp arm64SepIpm P out h

theorem unflatten_cons (P : SepProp) (ps : List SepProp) (R : SepProp)
    (h : sepBig ps = R) : sepBig (P :: ps) = (P ∗ R) := by
  simp only [sepBig_eq_G] at h ⊢
  exact @unflattenG_cons SepProp arm64SepIpm P ps R h

theorem sepBig_pull_head (P : SepProp) (ps : List SepProp) :
    sepBig (P :: ps) = (P ∗ sepBig ps) := rfl

theorem sepBig_pull_tail (Q P : SepProp) (ps qs : List SepProp)
    (h : sepBig ps = (P ∗ sepBig qs)) : sepBig (Q :: ps) = (P ∗ sepBig (Q :: qs)) := by
  simp only [sepBig_eq_G] at h ⊢
  exact @sepBigG_pull_tail SepProp arm64SepIpm Q P ps qs h

/-- Pull the element at index `i` of `ps` to the front of `sepBig ps`. -/
theorem sepBig_eraseIdx_eq {ps : List SepProp} (i : Nat) (hi : i < ps.length) :
    sepBig ps = (ps[i] ∗ sepBig (ps.eraseIdx i)) := by
  simp only [sepBig_eq_G]
  exact @sepBigG_eraseIdx_eq SepProp arm64SepIpm ps i hi

/-- Duplicate a persistent atom `C` pulled from `ps` without removing it from `sepBig ps`. -/
theorem sepBig_dup_of_pull (ps qs : List SepProp) (C : SepProp) [SepPersistent C]
    (h : sepBig ps = (C ∗ sepBig qs)) : sepBig ps = (C ∗ sepBig ps) := by
  simp only [sepBig_eq_G] at h ⊢
  exact @sepBigG_dup_of_pull SepProp arm64SepIpm ps qs C inferInstance h

/-- Duplicate a persistent atom at index `i` of `ps` to the front of `sepBig ps`. -/
theorem sepBig_dupIdx_eq {ps : List SepProp} (i : Nat) (hi : i < ps.length)
    [SepPersistent (ps[i])] : sepBig ps = (ps[i] ∗ sepBig ps) := by
  simp only [sepBig_eq_G]
  exact @sepBigG_dupIdx_eq SepProp arm64SepIpm ps i hi inferInstance

/-- Drop any remaining affine tail `sepBig ps`. -/
theorem sepBig_affine_elim (ps : List SepProp) : sepBig ps ⊢ emp := by
  rw [sepBig_eq_G]; exact @sepBigG_affine_elim SepProp arm64SepIpm ps

theorem sep_eq_of_sepBig (LHS RHS : SepProp) (ps qs : List SepProp)
    (hL : LHS = sepBig ps) (hR : RHS = sepBig qs) (h : sepBig ps = sepBig qs) :
    LHS = RHS := by
  simp only [sepBig_eq_G] at hL hR h
  exact @sep_eq_of_sepBigG SepProp arm64SepIpm LHS RHS ps qs hL hR h

theorem sepBig_perm_nil : sepBig [] = sepBig [] := rfl

theorem sepBig_perm_cons (P : SepProp) (ps ps' qs : List SepProp)
    (hpull : sepBig ps = (P ∗ sepBig ps')) (hrest : sepBig ps' = sepBig qs) :
    sepBig ps = sepBig (P :: qs) := by
  simp only [sepBig_eq_G] at hpull hrest ⊢
  exact @sepBigG_perm_cons SepProp arm64SepIpm P ps ps' qs hpull hrest

theorem sepBig_perm_cons_eq (P Q : SepProp) (ps ps' qs : List SepProp)
    (hpull : sepBig ps = (P ∗ sepBig ps')) (heq : P = Q) (hrest : sepBig ps' = sepBig qs) :
    sepBig ps = sepBig (Q :: qs) := by
  simp only [sepBig_eq_G] at hpull hrest ⊢
  exact @sepBigG_perm_cons_eq SepProp arm64SepIpm P Q ps ps' qs hpull heq hrest

theorem entails_lhs_eq (LHS P FullRHS : SepProp) (hL : LHS = P) (h : P ⊢ FullRHS) :
    LHS ⊢ FullRHS :=
  @entailsG_lhs_eq SepProp arm64SepIpm LHS P FullRHS hL h

theorem entails_rhs_eq (P RHS Q : SepProp) (hR : RHS = Q) (h : P ⊢ Q) : P ⊢ RHS :=
  @entailsG_rhs_eq SepProp arm64SepIpm P RHS Q hR h

theorem entails_bupd_rhs_eq (P RHS Q : SepProp) (hR : RHS = Q) (h : P ⊢ |==> Q) :
    P ⊢ |==> RHS :=
  @entailsG_bupd_rhs_eq SepProp arm64SepIpm P RHS Q hR h

theorem sepBig_extract_false (ps ps' : List SepProp) (FullRHS : SepProp)
    (hpull : sepBig ps = (⌜False⌝ ∗ sepBig ps')) : sepBig ps ⊢ FullRHS := by
  simp only [sepBig_eq_G] at hpull ⊢
  exact @sepBigG_extract_false SepProp arm64SepIpm ps ps' FullRHS hpull

theorem sepBig_drop_true (ps ps' : List SepProp) (FullRHS : SepProp)
    (hpull : sepBig ps = (⌜True⌝ ∗ sepBig ps')) (h : sepBig ps' ⊢ FullRHS) :
    sepBig ps ⊢ FullRHS := by
  simp only [sepBig_eq_G] at hpull h ⊢
  exact @sepBigG_drop_true SepProp arm64SepIpm ps ps' FullRHS hpull h

theorem sepBig_extract_pure (ps ps' : List SepProp) (φ : Prop) (FullRHS : SepProp)
    (hpull : sepBig ps = (⌜φ⌝ ∗ sepBig ps')) (h : φ → (sepBig ps' ⊢ FullRHS)) :
    sepBig ps ⊢ FullRHS := by
  simp only [sepBig_eq_G] at hpull h ⊢
  exact @sepBigG_extract_pure SepProp arm64SepIpm ps ps' φ FullRHS hpull h

theorem drop_cons_true_plain (ps qs : List SepProp) (hrest : sepBig ps ⊢ sepBig qs) :
    sepBig ps ⊢ sepBig (⌜True⌝ :: qs) := by
  simp only [sepBig_eq_G] at hrest ⊢
  exact @dropG_cons_true_plain SepProp arm64SepIpm ps qs hrest

theorem drop_cons_true_bupd (ps qs : List SepProp) (hrest : sepBig ps ⊢ |==> sepBig qs) :
    sepBig ps ⊢ |==> sepBig (⌜True⌝ :: qs) := by
  simp only [sepBig_eq_G] at hrest ⊢
  exact @dropG_cons_true_bupd SepProp arm64SepIpm ps qs hrest

theorem cancel_cons_plain (P Q : SepProp) (ps ps' qs : List SepProp)
    (hpull : sepBig ps = (P ∗ sepBig ps')) (heq : P = Q) (hrest : sepBig ps' ⊢ sepBig qs) :
    sepBig ps ⊢ sepBig (Q :: qs) := by
  simp only [sepBig_eq_G] at hpull hrest ⊢
  exact @cancelG_cons_plain SepProp arm64SepIpm P Q ps ps' qs hpull heq hrest

theorem cancel_cons_bupd (P Q : SepProp) (ps ps' qs : List SepProp)
    (hpull : sepBig ps = (P ∗ sepBig ps')) (heq : P = Q)
    (hrest : sepBig ps' ⊢ |==> sepBig qs) :
    sepBig ps ⊢ |==> sepBig (Q :: qs) := by
  simp only [sepBig_eq_G] at hpull hrest ⊢
  exact @cancelG_cons_bupd SepProp arm64SepIpm P Q ps ps' qs hpull heq hrest

theorem split_cons_pure_plain (ps qs : List SepProp) (ψ : Prop)
    (hψ : ψ) (hrest : sepBig ps ⊢ sepBig qs) : sepBig ps ⊢ sepBig (⌜ψ⌝ :: qs) := by
  simp only [sepBig_eq_G] at hrest ⊢
  exact @splitG_cons_pure_plain SepProp arm64SepIpm ps qs ψ hψ hrest

theorem split_cons_pure_bupd (ps qs : List SepProp) (ψ : Prop)
    (hψ : ψ) (hrest : sepBig ps ⊢ |==> sepBig qs) : sepBig ps ⊢ |==> sepBig (⌜ψ⌝ :: qs) := by
  simp only [sepBig_eq_G] at hrest ⊢
  exact @splitG_cons_pure_bupd SepProp arm64SepIpm ps qs ψ hψ hrest

theorem frame_cons_stackBelow_plain (spL spR : BitVec 64) (cap need : Nat)
    (P Q : SepProp) (ps ps' qs : List SepProp)
    (hpull : sepBig ps = (P ∗ sepBig ps'))
    (heqP : P = StackBelow spL cap) (heqQ : StackBelow spR need = Q)
    (hsp : spL = spR) (hle : need ≤ cap) (hrest : sepBig ps' ⊢ sepBig qs) :
    sepBig ps ⊢ sepBig (Q :: qs) := by
  simp only [sepBig_eq_G] at hpull hrest ⊢
  exact @frameG_cons_stackBelow_plain SepProp arm64SepIpm spL spR cap need P Q ps ps' qs
    hpull heqP heqQ hsp hle hrest

theorem frame_cons_stackBelow_bupd (spL spR : BitVec 64) (cap need : Nat)
    (P Q : SepProp) (ps ps' qs : List SepProp)
    (hpull : sepBig ps = (P ∗ sepBig ps'))
    (heqP : P = StackBelow spL cap) (heqQ : StackBelow spR need = Q)
    (hsp : spL = spR) (hle : need ≤ cap) (hrest : sepBig ps' ⊢ |==> sepBig qs) :
    sepBig ps ⊢ |==> sepBig (Q :: qs) := by
  simp only [sepBig_eq_G] at hpull hrest ⊢
  exact @frameG_cons_stackBelow_bupd SepProp arm64SepIpm spL spR cap need P Q ps ps' qs
    hpull heqP heqQ hsp hle hrest

theorem frame_cons_ptsTo_persist_bupd (addrL addrR : BitVec 64) (dq : Dfrac)
    (bsL bsR : List (BitVec 8)) (P Q : SepProp) (ps ps' qs : List SepProp)
    (hpull : sepBig ps = (P ∗ sepBig ps'))
    (heqP : P = ptsTo addrL dq bsL) (heqQ : ptsTo addrR .discarded bsR = Q)
    (haddr : addrL = addrR) (hbs : bsL = bsR) (hrest : sepBig ps' ⊢ |==> sepBig qs) :
    sepBig ps ⊢ |==> sepBig (Q :: qs) := by
  simp only [sepBig_eq_G] at hpull hrest ⊢
  exact @frameG_cons_ptsTo_persist_bupd SepProp arm64SepIpm addrL addrR dq bsL bsR P Q ps ps' qs
    hpull heqP heqQ haddr hbs hrest

theorem frame_cons_ptsTo_uninit_bupd (addrL addrR : BitVec 64)
    (bs : List (BitVec 8)) (len : Nat) (P Q : SepProp) (ps ps' qs : List SepProp)
    (hpull : sepBig ps = (P ∗ sepBig ps'))
    (heqP : P = ptsTo addrL .full bs) (heqQ : ptsToUninit addrR len = Q)
    (haddr : addrL = addrR) (hlen : bs.length = len) (hrest : sepBig ps' ⊢ |==> sepBig qs) :
    sepBig ps ⊢ |==> sepBig (Q :: qs) := by
  simp only [sepBig_eq_G] at hpull hrest ⊢
  exact @frameG_cons_ptsTo_uninit_bupd SepProp arm64SepIpm addrL addrR bs len P Q ps ps' qs
    hpull heqP heqQ haddr hlen hrest

/-! ### Sub-Slice Carving & Re-Merging Combinators (`ptsTo` & `ptsToUninit`) -/

theorem ptsTo_split_at_eq {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {k : Nat}
    (hk : k ≤ bs.length) (h64 : bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs =
      (ptsTo base dq (bs.take k) ∗ ptsTo (base + BitVec.ofNat 64 k) dq (bs.drop k)) :=
  @ptsToG_split_at_eq SepProp arm64SepIpm base dq bs k hk h64

theorem ptsTo_split_three_eq {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    {off len : Nat} (hbnd : off + len ≤ bs.length) (h64 : bs.length ≤ 2 ^ 64) :
    ptsTo base dq bs =
      (ptsTo base dq (bs.take off) ∗
        ptsTo (base + BitVec.ofNat 64 off) dq ((bs.drop off).take len) ∗
        ptsTo (base + BitVec.ofNat 64 (off + len)) dq (bs.drop (off + len))) :=
  @ptsToG_split_three_eq SepProp arm64SepIpm base dq bs off len hbnd h64

theorem ptsTo_remerge_prefix_eq {base sufAddr : BitVec 64} {dq : Dfrac}
    {bs newMid outBs : List (BitVec 8)} {len : Nat}
    (hbnd : len ≤ bs.length) (h64 : bs.length ≤ 2 ^ 64)
    (hsuf : base + BitVec.ofNat 64 len = sufAddr)
    (hlen : newMid.length = len) (hout : newMid ++ bs.drop len = outBs) :
    (ptsTo base dq newMid ∗ ptsTo sufAddr dq (bs.drop len)) = ptsTo base dq outBs :=
  @ptsToG_remerge_prefix_eq SepProp arm64SepIpm base sufAddr dq bs newMid outBs len
    hbnd h64 hsuf hlen hout

theorem ptsTo_remerge_suffix_eq {base addrR : BitVec 64} {dq : Dfrac}
    {bs newMid outBs : List (BitVec 8)} {off : Nat}
    (hoff : off ≤ bs.length) (h64 : bs.length ≤ 2 ^ 64)
    (haddr : base + BitVec.ofNat 64 off = addrR)
    (hlen : newMid.length = bs.length - off) (hout : bs.take off ++ newMid = outBs) :
    (ptsTo base dq (bs.take off) ∗ ptsTo addrR dq newMid) = ptsTo base dq outBs :=
  @ptsToG_remerge_suffix_eq SepProp arm64SepIpm base addrR dq bs newMid outBs off
    hoff h64 haddr hlen hout

theorem ptsTo_remerge_mid_eq {base addrR sufAddr : BitVec 64} {dq : Dfrac}
    {bs newMid outBs : List (BitVec 8)} {off len : Nat}
    (hbnd : off + len ≤ bs.length) (h64 : bs.length ≤ 2 ^ 64)
    (haddr : base + BitVec.ofNat 64 off = addrR)
    (hsuf : base + BitVec.ofNat 64 (off + len) = sufAddr)
    (hlen : newMid.length = len)
    (hout : bs.take off ++ newMid ++ bs.drop (off + len) = outBs) :
    (ptsTo base dq (bs.take off) ∗ ptsTo addrR dq newMid ∗
      ptsTo sufAddr dq (bs.drop (off + len))) = ptsTo base dq outBs :=
  @ptsToG_remerge_mid_eq SepProp arm64SepIpm base addrR sufAddr dq bs newMid outBs off len
    hbnd h64 haddr hsuf hlen hout

theorem ptsToUninit_remerge_eq {base addr2 : BitVec 64} {m n outCap : Nat}
    (h64 : outCap ≤ 2 ^ 64) (haddr : base + BitVec.ofNat 64 m = addr2) (hsum : m + n = outCap) :
    (ptsToUninit base m ∗ ptsToUninit addr2 n) = ptsToUninit base outCap :=
  @ptsToUninitG_remerge_eq SepProp arm64SepIpm base addr2 m n outCap h64 haddr hsum

theorem ptsTo_carve_prefix (baseL addrR sufAddr : BitVec 64) (dqL dqR : Dfrac)
    (bsL bsR : List (BitVec 8)) (len : Nat) (P : SepProp)
    (heqP : P = ptsTo baseL dqL bsL) (haddr : baseL = addrR) (hdq : dqL = dqR)
    (hsuf : baseL + BitVec.ofNat 64 len = sufAddr)
    (hle : len ≤ bsL.length) (hbs : bsL.take len = bsR) :
    P ⊢ (ptsTo addrR dqR bsR ∗ ptsTo sufAddr dqL (bsL.drop len)) :=
  @ptsToG_carve_prefix SepProp arm64SepIpm baseL addrR sufAddr dqL dqR bsL bsR len P
    heqP haddr hdq hsuf hle hbs

theorem ptsTo_carve_suffix (baseL addrR : BitVec 64) (dqL dqR : Dfrac)
    (bsL bsR : List (BitVec 8)) (off : Nat) (P : SepProp)
    (heqP : P = ptsTo baseL dqL bsL) (haddr : baseL + BitVec.ofNat 64 off = addrR)
    (hdq : dqL = dqR) (hle : off ≤ bsL.length) (hbs : bsL.drop off = bsR) :
    P ⊢ (ptsTo addrR dqR bsR ∗ ptsTo baseL dqL (bsL.take off)) :=
  @ptsToG_carve_suffix SepProp arm64SepIpm baseL addrR dqL dqR bsL bsR off P
    heqP haddr hdq hle hbs

theorem ptsTo_carve_mid (baseL addrR sufAddr : BitVec 64) (dqL dqR : Dfrac)
    (bsL bsR : List (BitVec 8)) (off len sufOff : Nat) (P : SepProp)
    (heqP : P = ptsTo baseL dqL bsL) (haddr : baseL + BitVec.ofNat 64 off = addrR)
    (hdq : dqL = dqR) (hsufOff : off + len = sufOff)
    (hsuf : baseL + BitVec.ofNat 64 sufOff = sufAddr)
    (hle : sufOff ≤ bsL.length) (hbs : (bsL.drop off).take len = bsR) :
    P ⊢ (ptsTo addrR dqR bsR ∗
      (ptsTo baseL dqL (bsL.take off) ∗ ptsTo sufAddr dqL (bsL.drop sufOff))) :=
  @ptsToG_carve_mid SepProp arm64SepIpm baseL addrR sufAddr dqL dqR bsL bsR off len sufOff P
    heqP haddr hdq hsufOff hsuf hle hbs

theorem ptsToUninit_carve_prefix (baseL addrR sufAddr : BitVec 64)
    (capL len remCap : Nat) (P : SepProp)
    (heqP : P = ptsToUninit baseL capL) (haddr : baseL = addrR)
    (hsuf : baseL + BitVec.ofNat 64 len = sufAddr)
    (hle : len ≤ capL) (hrem : capL - len = remCap) :
    P ⊢ (ptsToUninit addrR len ∗ ptsToUninit sufAddr remCap) :=
  @ptsToUninitG_carve_prefix SepProp arm64SepIpm baseL addrR sufAddr capL len remCap P
    heqP haddr hsuf hle hrem

theorem ptsToUninit_carve_suffix (baseL addrR : BitVec 64)
    (capL off len : Nat) (P : SepProp)
    (heqP : P = ptsToUninit baseL capL) (haddr : baseL + BitVec.ofNat 64 off = addrR)
    (heq : off + len = capL) :
    P ⊢ (ptsToUninit addrR len ∗ ptsToUninit baseL off) :=
  @ptsToUninitG_carve_suffix SepProp arm64SepIpm baseL addrR capL off len P heqP haddr heq

theorem ptsToUninit_carve_mid (baseL addrR sufAddr : BitVec 64)
    (capL off len sufOff remCap : Nat) (P : SepProp)
    (heqP : P = ptsToUninit baseL capL) (haddr : baseL + BitVec.ofNat 64 off = addrR)
    (hsufOff : off + len = sufOff) (hsuf : baseL + BitVec.ofNat 64 sufOff = sufAddr)
    (hle : sufOff ≤ capL) (hrem : capL - sufOff = remCap) :
    P ⊢ (ptsToUninit addrR len ∗ (ptsToUninit baseL off ∗ ptsToUninit sufAddr remCap)) :=
  @ptsToUninitG_carve_mid SepProp arm64SepIpm baseL addrR sufAddr capL off len sufOff remCap P
    heqP haddr hsufOff hsuf hle hrem

theorem ptsTo_whole_eq (baseL addrR : BitVec 64) (dqL dqR : Dfrac)
    (bsL bsR : List (BitVec 8)) (P : SepProp)
    (heqP : P = ptsTo baseL dqL bsL) (haddr : baseL = addrR) (hdq : dqL = dqR)
    (hbs : bsL = bsR) : P ⊢ ptsTo addrR dqR bsR :=
  @ptsToG_whole_eq SepProp arm64SepIpm baseL addrR dqL dqR bsL bsR P heqP haddr hdq hbs

theorem ptsToUninit_whole_eq (baseL addrR : BitVec 64) (capL lenR : Nat) (P : SepProp)
    (heqP : P = ptsToUninit baseL capL) (haddr : baseL = addrR) (hlen : capL = lenR) :
    P ⊢ ptsToUninit addrR lenR :=
  @ptsToUninitG_whole_eq SepProp arm64SepIpm baseL addrR capL lenR P heqP haddr hlen

theorem carve_match_head (P Mid Q : SepProp) (h : P ⊢ Mid) (heqQ : Mid = Q) : P ⊢ Q :=
  @spatialG_carve_match_0 SepProp arm64SepIpm P Mid Q h heqQ

theorem carve_match_head_1 (P Mid Q R1 : SepProp) (h : P ⊢ (Mid ∗ R1)) (heqQ : Mid = Q) :
    P ⊢ (Q ∗ R1) :=
  @spatialG_carve_match_rem SepProp arm64SepIpm P Mid Q R1 h heqQ

theorem carve_match_head_2 (P Mid Q R1 R2 : SepProp)
    (h : P ⊢ (Mid ∗ (R1 ∗ R2))) (heqQ : Mid = Q) : P ⊢ (Q ∗ (R1 ∗ R2)) :=
  @spatialG_carve_match_rem SepProp arm64SepIpm P Mid Q (R1 ∗ R2) h heqQ

theorem carve_drop_rem_1 (P Q R1 : SepProp) (h : P ⊢ (Q ∗ R1)) : P ⊢ Q :=
  @spatialG_carve_drop_rem_plain SepProp arm64SepIpm P Q R1 h

theorem carve_drop_rem_2 (P Q R1 R2 : SepProp) (h : P ⊢ (Q ∗ (R1 ∗ R2))) : P ⊢ Q :=
  @spatialG_carve_drop_rem_plain SepProp arm64SepIpm P Q (R1 ∗ R2) h

theorem bupd_of_plain (P Out : SepProp) (h : P ⊢ Out) : P ⊢ |==> Out :=
  @sepTreeG_bupd_of_plain SepProp arm64SepIpm P Out h

theorem carve_persist_0 (P Q : SepProp) (addr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (h : P ⊢ ptsTo addr dq bs) (heqQ : ptsTo addr .discarded bs = Q) : P ⊢ |==> Q :=
  @spatialG_ptsTo_bupd_persist_0 SepProp arm64SepIpm P Q addr dq bs h heqQ

theorem carve_persist_rem (P Q Rem : SepProp) (addr : BitVec 64) (dq : Dfrac)
    (bs : List (BitVec 8)) (h : P ⊢ (ptsTo addr dq bs ∗ Rem))
    (heqQ : ptsTo addr .discarded bs = Q) : P ⊢ |==> (Q ∗ Rem) :=
  @spatialG_ptsTo_bupd_persist_rem SepProp arm64SepIpm P Q Rem addr dq bs h heqQ

theorem carve_uninit_0 (P Q : SepProp) (addr : BitVec 64) (bs : List (BitVec 8)) (len : Nat)
    (h : P ⊢ ptsTo addr .full bs) (hlen : bs.length = len)
    (heqQ : ptsToUninit addr len = Q) : P ⊢ |==> Q :=
  @spatialG_ptsTo_bupd_uninit_0 SepProp arm64SepIpm P Q addr bs len h hlen heqQ

theorem carve_uninit_rem (P Q Rem : SepProp) (addr : BitVec 64) (bs : List (BitVec 8)) (len : Nat)
    (h : P ⊢ (ptsTo addr .full bs ∗ Rem)) (hlen : bs.length = len)
    (heqQ : ptsToUninit addr len = Q) : P ⊢ |==> (Q ∗ Rem) :=
  @spatialG_ptsTo_bupd_uninit_rem SepProp arm64SepIpm P Q Rem addr bs len h hlen heqQ

theorem carve_cons_0_plain (P Q : SepProp) (ps lin qs : List SepProp)
    (hpull : sepBig ps = (P ∗ sepBig lin)) (hcarve : P ⊢ Q)
    (hrest : sepBig lin ⊢ sepBig qs) : sepBig ps ⊢ sepBig (Q :: qs) := by
  simp only [sepBig_eq_G] at hpull hrest ⊢
  exact @carveG_cons_0_plain SepProp arm64SepIpm P Q ps lin qs hpull hcarve hrest

theorem carve_cons_1_plain (P Q R1 : SepProp) (ps lin qs : List SepProp)
    (hpull : sepBig ps = (P ∗ sepBig lin)) (hcarve : P ⊢ (Q ∗ R1))
    (hrest : sepBig (R1 :: lin) ⊢ sepBig qs) : sepBig ps ⊢ sepBig (Q :: qs) := by
  simp only [sepBig_eq_G] at hpull hrest ⊢
  exact @carveG_cons_1_plain SepProp arm64SepIpm P Q R1 ps lin qs hpull hcarve hrest

theorem carve_cons_2_plain (P Q R1 R2 : SepProp) (ps lin qs : List SepProp)
    (hpull : sepBig ps = (P ∗ sepBig lin)) (hcarve : P ⊢ (Q ∗ (R1 ∗ R2)))
    (hrest : sepBig (R1 :: R2 :: lin) ⊢ sepBig qs) : sepBig ps ⊢ sepBig (Q :: qs) := by
  simp only [sepBig_eq_G] at hpull hrest ⊢
  exact @carveG_cons_2_plain SepProp arm64SepIpm P Q R1 R2 ps lin qs hpull hcarve hrest

theorem carve_cons_0_bupd (P Q : SepProp) (ps lin qs : List SepProp)
    (hpull : sepBig ps = (P ∗ sepBig lin)) (hcarve : P ⊢ |==> Q)
    (hrest : sepBig lin ⊢ |==> sepBig qs) : sepBig ps ⊢ |==> sepBig (Q :: qs) := by
  simp only [sepBig_eq_G] at hpull hrest ⊢
  exact @carveG_cons_0_bupd SepProp arm64SepIpm P Q ps lin qs hpull hcarve hrest

theorem carve_cons_1_bupd (P Q R1 : SepProp) (ps lin qs : List SepProp)
    (hpull : sepBig ps = (P ∗ sepBig lin)) (hcarve : P ⊢ |==> (Q ∗ R1))
    (hrest : sepBig (R1 :: lin) ⊢ |==> sepBig qs) : sepBig ps ⊢ |==> sepBig (Q :: qs) := by
  simp only [sepBig_eq_G] at hpull hrest ⊢
  exact @carveG_cons_1_bupd SepProp arm64SepIpm P Q R1 ps lin qs hpull hcarve hrest

theorem carve_cons_2_bupd (P Q R1 R2 : SepProp) (ps lin qs : List SepProp)
    (hpull : sepBig ps = (P ∗ sepBig lin)) (hcarve : P ⊢ |==> (Q ∗ (R1 ∗ R2)))
    (hrest : sepBig (R1 :: R2 :: lin) ⊢ |==> sepBig qs) : sepBig ps ⊢ |==> sepBig (Q :: qs) := by
  simp only [sepBig_eq_G] at hpull hrest ⊢
  exact @carveG_cons_2_bupd SepProp arm64SepIpm P Q R1 R2 ps lin qs hpull hcarve hrest

theorem finish_bupd_emp (ps : List SepProp) : sepBig ps ⊢ |==> sepBig [] := by
  simp only [sepBig_eq_G]; exact @finishG_bupd_emp SepProp arm64SepIpm ps

theorem finish_residual_plain (ps qs : List SepProp) (LHS_rem RHS_rem : SepProp)
    (hL : sepBig ps = LHS_rem) (hR : sepBig qs = RHS_rem) (h : LHS_rem ⊢ RHS_rem) :
    sepBig ps ⊢ sepBig qs := by
  simp only [sepBig_eq_G] at hL hR ⊢
  exact @finishG_residual_plain SepProp arm64SepIpm ps qs LHS_rem RHS_rem hL hR h

theorem finish_residual_bupd (ps qs : List SepProp) (LHS_rem RHS_rem : SepProp)
    (hL : sepBig ps = LHS_rem) (hR : sepBig qs = RHS_rem) (h : LHS_rem ⊢ |==> RHS_rem) :
    sepBig ps ⊢ |==> sepBig qs := by
  simp only [sepBig_eq_G] at hL hR ⊢
  exact @finishG_residual_bupd SepProp arm64SepIpm ps qs LHS_rem RHS_rem hL hR h

theorem pull_multi_nil (ps : List SepProp) : sepBig ps = (sepBig [] ∗ sepBig ps) := by
  simp only [sepBig_eq_G]; exact @pullG_multi_nil SepProp arm64SepIpm ps

theorem pull_multi_cons (P A : SepProp) (ps ps' as_ rem : List SepProp)
    (hpull : sepBig ps = (P ∗ sepBig ps')) (heq : P = A)
    (hrest : sepBig ps' = (sepBig as_ ∗ sepBig rem)) :
    sepBig ps = (sepBig (A :: as_) ∗ sepBig rem) := by
  simp only [sepBig_eq_G] at hpull hrest ⊢
  exact @pullG_multi_cons SepProp arm64SepIpm P A ps ps' as_ rem hpull heq hrest

theorem pull_multi_finish (lhs target frameExpr : SepProp) (ps as_ rem : List SepProp)
    (hLhs : lhs = sepBig ps) (hTarget : target = sepBig as_) (hFrame : sepBig rem = frameExpr)
    (h : sepBig ps = (sepBig as_ ∗ sepBig rem)) : lhs = (target ∗ frameExpr) := by
  simp only [sepBig_eq_G] at hLhs hTarget hFrame h
  exact @pullG_multi_finish SepProp arm64SepIpm lhs target frameExpr ps as_ rem hLhs hTarget hFrame h

theorem rw_eq_step (lhs A B Frame newBig lhs' : SepProp)
    (hpull : lhs = (A ∗ Frame)) (hEq : A = B)
    (hFlat : (B ∗ Frame) = newBig) (hUn : newBig = lhs') : lhs = lhs' :=
  @rwG_eq_step SepProp arm64SepIpm lhs A B Frame newBig lhs' hpull hEq hFlat hUn

theorem rw_entails_step (lhs A B Frame newBig lhs' : SepProp)
    (hpull : lhs = (A ∗ Frame)) (hImp : A ⊢ B)
    (hFlat : (B ∗ Frame) = newBig) (hUn : newBig = lhs') : lhs ⊢ lhs' :=
  @rwG_entails_step SepProp arm64SepIpm lhs A B Frame newBig lhs' hpull hImp hFlat hUn

theorem rw_bupd_step (lhs A B Frame newBig lhs' : SepProp)
    (hpull : lhs = (A ∗ Frame)) (hUpd : A ⊢ |==> B)
    (hFlat : (B ∗ Frame) = newBig) (hUn : newBig = lhs') : lhs ⊢ |==> lhs' :=
  @rwG_bupd_step SepProp arm64SepIpm lhs A B Frame newBig lhs' hpull hUpd hFlat hUn

theorem goal_lhs_eq_of_eq (lhs lhs' rhs : SepProp) (h : lhs = lhs') (g : lhs' = rhs) :
    lhs = rhs :=
  @goalG_lhs_eq_of_eq SepProp lhs lhs' rhs h g

theorem goal_rhs_eq_of_eq (lhs rhs rhs' : SepProp) (h : rhs = rhs') (g : lhs = rhs') :
    lhs = rhs :=
  @goalG_rhs_eq_of_eq SepProp lhs rhs rhs' h g

theorem goal_bupd_trans (lhs lhs' rhs : SepProp)
    (h1 : lhs ⊢ |==> lhs') (h2 : lhs' ⊢ |==> rhs) : lhs ⊢ |==> rhs :=
  @goalG_bupd_trans SepProp arm64SepIpm lhs lhs' rhs h1 h2

end AtomSep

end

public meta section

namespace AtomSep

open Lean Meta

/-- Default `SepOpsNames` descriptor for `AtomSep.SepProp` (zero-overhead direct combinators). -/
def carbonSepOps : SepOpsNames := {
  alg? := none
  propTy := ``SepProp
  emp := ``emp
  sepConj := ``sepConj
  entails := ``Entails
  pure := ``pure
  bupd := ``bupd
  persistentClass := ``SepPersistent
  sepExists? := some ``sepExists
  sepForall? := some ``sepForall
  compoundConns := #[``sepConj, ``sepAnd, ``sepOr, ``sepImp, ``pers, ``bupd]
  spatialAddrPreds := #[
    ``ptsTo, ``ptsToUninit, ``codeAt, ``StackBelow, ``anonRange, ``protNoneRange, ``codeWordsAt]
  propRfl := `AtomSep.sepProp_rfl
  propSymm := `AtomSep.sepProp_symm
  entailsRefl := ``Entails.refl
  entailsTrans := ``Entails.trans
  entailsAntisymm := ``Entails.antisymm
  entailsOfEq := ``Entails.of_eq
  entailsLhsEq := `AtomSep.entails_lhs_eq
  bupdOfPlain := `AtomSep.bupd_of_plain
  sepBig := ``sepBig
  sepBigNil := ``sepBig_nil
  sepBigSingleton := ``sepBig_singleton
  flattenEmp := `AtomSep.flatten_emp
  flattenAtom := `AtomSep.flatten_atom
  flattenSepConj := `AtomSep.flatten_sepConj
  flattenTop := `AtomSep.flatten_top
  unflattenCons := `AtomSep.unflatten_cons
  sepBigPullHead := `AtomSep.sepBig_pull_head
  sepBigPullTail := `AtomSep.sepBig_pull_tail
  sepBigDupOfPull := `AtomSep.sepBig_dup_of_pull
  rwEqStep := `AtomSep.rw_eq_step
  rwEntailsStep := `AtomSep.rw_entails_step
  rwBupdStep := `AtomSep.rw_bupd_step
  goalLhsEqOfEq := `AtomSep.goal_lhs_eq_of_eq
  goalRhsEqOfEq := `AtomSep.goal_rhs_eq_of_eq
  goalBupdTrans := `AtomSep.goal_bupd_trans
  sepTreeEmpty := ``SepTree.empty
  sepTreeLeaf := ``SepTree.leaf
  sepTreeNode := ``SepTree.node
  sepTreeEval := ``SepTree.eval
  sepTreeBalEmpty := ``sepTree_bal_empty
  sepTreeBalLeaf := ``sepTree_bal_leaf
  sepTreeBalJoin := ``sepTree_bal_join
  sepTreeBalList := ``sepTree_bal_list
  sepRightEmpL := ``sepRight_emp_l
  sepRightEmpR := ``sepRight_emp_r
  sepRightAssoc := ``sepRight_assoc
  sepRightCons := ``sepRight_cons
  sepTreeBalAccEmpty := ``sepTree_bal_acc_empty
  sepTreeBalAccLast := ``sepTree_bal_acc_last
  sepTreeBalAccLeaf := ``sepTree_bal_acc_leaf
  sepTreeBalAccJoin := ``sepTree_bal_acc_join
  sepTreeBalAccTop := ``sepTree_bal_acc_top
  sepTreePullLeaf := ``sepTree_pull_leaf
  sepTreePullLeft := ``sepTree_pull_left
  sepTreePullRight := ``sepTree_pull_right
  sepTreePullCons := `AtomSep.sepTree_pull_cons
  sepTreeInsEmpty := ``sepTree_ins_empty
  sepTreeInsPair := ``sepTree_ins_pair
  sepTreeInsLeft := ``sepTree_ins_left
  sepTreeInsRight := ``sepTree_ins_right
  sepTreeAllEmptyEmpty := ``sepTree_all_empty_empty
  sepTreeAllEmptyNode := ``sepTree_all_empty_node
  sepTreeEmptyCat := ``sepTree_empty_cat
  sepTreeLeafLast := ``sepTree_leaf_last
  sepTreeLeafCat := ``sepTree_leaf_cat
  sepTreeNodeCat := ``sepTree_node_cat
  sepTreeUnflattenTop := ``sepTree_unflatten_top
  sepTreeDupOfPull := ``sepTree_dup_of_pull
  sepTreeBupdOfPlain := ``sepTree_bupd_of_plain
  sepTreeExtractFalse := ``sepTree_extract_false
  sepTreeDropTrue := ``sepTree_drop_true
  sepTreeExtractPure := ``sepTree_extract_pure
  sepTreeStepEq := ``sepTree_step_eq
  sepTreeCompEq := ``sepTree_comp_eq
  sepTreeClosePermEq := ``sepTree_close_perm_eq
  sepTreeFinishPermEq := ``sepTree_finish_perm_eq
  sepTreePullMultiEmpty := ``sepTree_pull_multi_empty
  sepTreePullMultiFinish := ``sepTree_pull_multi_finish
  sepTreeStepDropTruePlain := ``sepTree_step_drop_true_plain
  sepTreeStepMatchPlain := ``sepTree_step_match_plain
  sepTreeStepPurePlain := ``sepTree_step_pure_plain
  sepTreeCompPlain := ``sepTree_comp_plain
  sepTreeCompBupd := ``sepTree_comp_bupd
  sepTreeFinish00Plain := ``sepTree_finish_00_plain
  sepTreeFinishK0Plain := ``sepTree_finish_k0_plain
  sepTreeFinishK0Bupd := ``sepTree_finish_k0_bupd
  sepTreeFinish0uPlain := ``sepTree_finish_0u_plain
  sepTreeFinish0uBupd := ``sepTree_finish_0u_bupd
  sepTreeFinishKuPlain := ``sepTree_finish_ku_plain
  sepTreeFinishKuBupd := ``sepTree_finish_ku_bupd
  reaches? := some ``Reaches
  reachesMonoPre? := some ``Reaches.mono_pre
  reachesBupdLeft? := some ``Reaches.bupd_left
  execAt? := some ``ExecAt
  execAtBupdLeft? := some ``ExecAt.bupd_left
  stackBelow? := some ``StackBelow
  sepTreeStepStackPlain? := some ``sepTree_step_stack_plain
  ptsTo? := some ``ptsTo
  ptsToU8? := some ``ptsToU8
  ptsToU16? := some ``ptsToU16
  ptsToU32? := some ``ptsToU32
  ptsToU64? := some ``ptsToU64
  ptsToU128? := some ``ptsToU128
  ptsToUninit? := some ``ptsToUninit
  sepTreeStepPersistBupd? := some ``sepTree_step_persist_bupd
  sepTreeStepUninitBupd? := some ``sepTree_step_uninit_bupd
  sepTreeStepCarve0Plain? := some ``sepTree_step_carve_0_plain
  sepTreeStepCarve0Bupd? := some ``sepTree_step_carve_0_bupd
  sepTreeStepCarve1Plain? := some ``sepTree_step_carve_1_plain
  sepTreeStepCarve1Bupd? := some ``sepTree_step_carve_1_bupd
  sepTreeStepCarve2Plain? := some ``sepTree_step_carve_2_plain
  sepTreeStepCarve2Bupd? := some ``sepTree_step_carve_2_bupd
  ptsToWholeEq? := some `AtomSep.ptsTo_whole_eq
  ptsToCarvePrefix? := some `AtomSep.ptsTo_carve_prefix
  ptsToCarveSuffix? := some `AtomSep.ptsTo_carve_suffix
  ptsToCarveMid? := some `AtomSep.ptsTo_carve_mid
  carveMatchHead? := some `AtomSep.carve_match_head
  carveMatchHead1? := some `AtomSep.carve_match_head_1
  carveMatchHead2? := some `AtomSep.carve_match_head_2
  carveDropRem1? := some `AtomSep.carve_drop_rem_1
  carveDropRem2? := some `AtomSep.carve_drop_rem_2
  carvePersist0? := some `AtomSep.carve_persist_0
  carvePersistRem? := some `AtomSep.carve_persist_rem
  carveUninit0? := some `AtomSep.carve_uninit_0
  carveUninitRem? := some `AtomSep.carve_uninit_rem
  ptsToUninitWholeEq? := some `AtomSep.ptsToUninit_whole_eq
  ptsToUninitCarvePrefix? := some `AtomSep.ptsToUninit_carve_prefix
  ptsToUninitCarveSuffix? := some `AtomSep.ptsToUninit_carve_suffix
  ptsToUninitCarveMid? := some `AtomSep.ptsToUninit_carve_mid
  codeAt? := some ``codeAt
  codeWordAt? := some ``codeWordAt
  extraPtsToAliases := #[`AtomSep.ObjLink.GotSlotFrozen, `AtomSep.ObjLink.BssDataAtomInit]
  extraKnownHeads := #[
    `AtomSep.ObjLink.CodeAtomLoaded, `AtomSep.ObjLink.CodeAtomRangeLoaded,
    `AtomSep.ObjLink.RODataAtomLoaded, `AtomSep.ObjLink.RWDataAtomInit,
    `AtomSep.ObjLink.VeneerLoaded, `Arm64.Process.ExecveStackLayout,
    ``regsOwn, ``tpidrOwn, ``protNoneRange, ``anonRange,
    ``vaSlots, ``vaSlotsAt, ``vmaToken, ``vmaTokenAt,
    ``sigActionsOwn, ``sigAltStackOwn, ``sigMaskOwn, ``sigPendingOwn, ``exclFuel,
    ``stopAllowed, ``brkOwn, ``physMem, ``fdOwn, ``fdCredit,
    ``stdinStream, ``stdoutStream, ``stderrStream, ``fsEntries, ``memPool,
    ``stateBaseWorld, ``stateBaseWorldAt, ``fullStateWorld, ``fullStateWorldAt,
    ``codeWordsAt, ``ghostExclNat, ``ghostExclBytes, ``ghostAgreeBytes,
    ``ghostDfracNat, ``ghostDfracBytes, ``ghostNatMapAuth, ``ghostNatMapFrag
  ]
  useSpatialPlanner := true
}

run_meta registerSepOps carbonSepOps

/-- Convert `atoms` into a literal `List SepProp` expression (defaults to `carbonSepOps`). -/
def mkSepListExpr (atoms : Array Expr) (ops : SepOpsNames := carbonSepOps) : Expr :=
  mkSepListExprOps atoms ops

/-- Flatten a spatial expression `e` into `atoms` and prove `e = sepBig listExpr` (defaults to `carbonSepOps`). -/
def flattenSepConj (e : Expr) (ops : SepOpsNames := carbonSepOps) : MetaM FlatSepConj :=
  flattenSepConjOps e ops

/-- Convert `atoms` back to a right-associated `∗`-conjunction `R` (defaults to `carbonSepOps`). -/
def unflattenSepBig (atoms : Array Expr) (ops : SepOpsNames := carbonSepOps) : Expr × Expr :=
  unflattenSepBigOps atoms ops

/-- Pull atom `idx` to the front of `sepBig` (defaults to `carbonSepOps`). -/
def pullAtomToFrontProof (atoms : Array Expr) (idx : Nat) (dupPersistent : Bool := false)
    (ops : SepOpsNames := carbonSepOps) : MetaM PullAtomResult :=
  pullAtomToFrontProofOps atoms idx dupPersistent ops

/-- Pull all atoms of `target` to the front of `lhs` (defaults to `carbonSepOps`). -/
def pullAtomsToFront (lhs : Expr) (target : Expr) (dupPersistent : Bool := true)
    (ops : SepOpsNames := carbonSepOps) : MetaM PullFrontResult :=
  pullAtomsToFrontOps lhs target dupPersistent ops

/-- Check if `atom` is persistent under `ops` (defaults to `carbonSepOps`). -/
def isSepPersistent (atom : Expr) (ops : SepOpsNames := carbonSepOps) : MetaM (Option Expr) :=
  isSepPersistentOps atom ops

namespace SepTacImpl

/-- Carrier type constant (defaults to `carbonSepOps`). -/
def sepPropConst (ops : SepOpsNames := carbonSepOps) : Expr :=
  sepPropConstOps ops

/-- Match two atoms without assigning metavariables (defaults to `carbonSepOps`). -/
def matchAtomsNoMVar (p q : Expr) (fuel : Nat := 3) (allowFallback : Bool := true)
    (unfoldFuel : Nat := 1) (ops : SepOpsNames := carbonSepOps) : MetaM Bool :=
  matchAtomsNoMVarOps p q fuel allowFallback unfoldFuel ops

/-- Match and unify structured atoms (defaults to `carbonSepOps`). -/
def tryUnifyStructuredAtoms (p q : Expr) (fuel : Nat := 3) (allowFallback : Bool := true)
    (unfoldFuel : Nat := 1) (ops : SepOpsNames := carbonSepOps) : MetaM Bool :=
  tryUnifyStructuredAtomsOps p q fuel allowFallback unfoldFuel ops

/-- Prove `lhs ⊢ rhs` via AC permutation (defaults to `carbonSepOps`). -/
def proveSepPermEntails (lhs rhs : Expr) (ops : SepOpsNames := carbonSepOps) :
    MetaM (Option Expr) :=
  proveSepPermEntailsOps lhs rhs ops

/-- Prove `lhs = rhs` via AC permutation (defaults to `carbonSepOps`). -/
def proveSepPermEq (lhs rhs : Expr) (ops : SepOpsNames := carbonSepOps) :
    MetaM (Option Expr) :=
  proveSepPermEqOps lhs rhs ops

/-- Candidate byte-slice lengths for carving (defaults to `carbonSepOps`). -/
def candidateSliceLengths (q bsR : Expr) (ops : SepOpsNames := carbonSepOps) : Array Expr :=
  candidateSliceLengthsOps q bsR ops

/-- Attempt to carve a `ptsTo` atom (defaults to `carbonSepOps`). -/
def tryCarvePtsToAtom? (isBupd : Bool) (p q : Expr) (ops : SepOpsNames := carbonSepOps) :
    MetaM (Option (Expr × Array Expr × Expr × Bool)) :=
  tryCarvePtsToAtomOps? isBupd p q ops

/-- Attempt to carve a `ptsToUninit` atom (defaults to `carbonSepOps`). -/
def tryCarvePtsToUninitAtom? (isBupd : Bool) (p q : Expr) (ops : SepOpsNames := carbonSepOps) :
    MetaM (Option (Expr × Array Expr × Expr × Bool)) :=
  tryCarvePtsToUninitAtomOps? isBupd p q ops

/-- View `ptsTo` or `@[expose]` scalar `ptsToU*` as `(addr, dq, bytesExpr)` (defaults to `carbonSepOps`). -/
def asPtsTo? (e : Expr) (ops : SepOpsNames := carbonSepOps) : Option (Expr × Expr × Expr) :=
  asPtsToOps? e ops

/-- Expand `@[expose]` scalar/code wrappers to canonical `ptsTo`/`codeAt` forms (defaults to `carbonSepOps`). -/
def expandExposedAtom (e : Expr) (ops : SepOpsNames := carbonSepOps) : Expr :=
  expandExposedAtomOps e ops

/-- Head-family classification of an atom (defaults to `carbonSepOps`). -/
def atomFamily? (e : Expr) (ops : SepOpsNames := carbonSepOps) : Option Name :=
  atomFamilyOps? e ops

end SepTacImpl

namespace SpatialPlanner

/-- Default `SpatialOpsNames` descriptor for `AtomSep.SepProp` (zero-overhead direct combinators). -/
def carbonSpatialOps : SpatialOpsNames := {
  sepAlg? := none
  spatialAlg? := none
  propTy := ``SepProp
  sepConj := ``sepConj
  ptsTo := ``ptsTo
  ptsToUninit := ``ptsToUninit
  entailsOfEq := ``Entails.of_eq
  entailsTrans := ``Entails.trans
  bupdOfPlain := ``sepTree_bupd_of_plain
  ptsToCoalesceStepEq := ``ptsTo_coalesce_step_eq
  ptsToUninitCoalesceStepEq := ``ptsToUninit_coalesce_step_eq
  ptsToWholeEq := ``spatial_ptsTo_whole_eq
  ptsToCarvePrefix := ``spatial_ptsTo_carve_prefix
  ptsToCarveSuffix := ``spatial_ptsTo_carve_suffix
  ptsToCarveMid := ``spatial_ptsTo_carve_mid
  ptsToUninitWholeEq := ``spatial_ptsToUninit_whole_eq
  ptsToUninitCarvePrefix := ``spatial_ptsToUninit_carve_prefix
  ptsToUninitCarveSuffix := ``spatial_ptsToUninit_carve_suffix
  ptsToUninitCarveMid := ``spatial_ptsToUninit_carve_mid
  ptsToBupdUninit0 := ``spatial_ptsTo_bupd_uninit_0
  ptsToBupdUninitRem := ``spatial_ptsTo_bupd_uninit_rem
  ptsToBupdPersist0 := ``spatial_ptsTo_bupd_persist_0
  ptsToBupdPersistRem := ``spatial_ptsTo_bupd_persist_rem
  carveMatch0 := ``spatial_carve_match_0
  carveMatchRem := ``spatial_carve_match_rem
  carveDropRemPlain := ``spatial_carve_drop_rem_plain
  carveDropRemBupd := ``spatial_carve_drop_rem_bupd
  reachesCoalescePtsToPairAfterRegs? := some ``reaches_coalesce_ptsTo_pair_after_regs
}

run_meta registerSpatialOps carbonSpatialOps

/-- Coalesce adjacent `ptsTo` chunks (defaults to `carbonSpatialOps`). -/
def coalescePtsToChain? (chunks : Array (Expr × Expr × Expr × Expr))
    (sops : SpatialOpsNames := carbonSpatialOps) :
    MetaM (Option (Expr × Expr × Expr × Expr × Expr)) :=
  coalescePtsToChainOps? chunks sops

/-- Coalesce adjacent `ptsToUninit` chunks (defaults to `carbonSpatialOps`). -/
def coalescePtsToUninitChain? (chunks : Array (Expr × Expr × Expr))
    (sops : SpatialOpsNames := carbonSpatialOps) :
    MetaM (Option (Expr × Expr × Expr × Expr)) :=
  coalescePtsToUninitChainOps? chunks sops

/-- Carve a `ptsTo` target using a `SpatialPlan` (defaults to `carbonSpatialOps`). -/
def carvePtsToWithPlan? (isBupd : Bool)
    (pChain baseL dqL bsL hCoal q addrR dqR bsR : Expr)
    (candidateLens : Array Expr) (plan : SpatialPlan) (reqLenHint? : Option Expr := none)
    (sops : SpatialOpsNames := carbonSpatialOps) :
    MetaM (Option (Expr × Array Expr × Expr)) :=
  carvePtsToWithPlanOps? isBupd pChain baseL dqL bsL hCoal q addrR dqR bsR candidateLens plan reqLenHint? sops

/-- Carve a `ptsToUninit` target using a `SpatialPlan` (defaults to `carbonSpatialOps`). -/
def carvePtsToUninitWithPlan? (isBupd : Bool)
    (pChain baseL totalLen hCoal q addrR lenR : Expr) (plan : SpatialPlan)
    (sops : SpatialOpsNames := carbonSpatialOps) :
    MetaM (Option (Expr × Array Expr × Expr)) :=
  carvePtsToUninitWithPlanOps? isBupd pChain baseL totalLen hCoal q addrR lenR plan sops

/-- Carve a `ptsToUninit` target from a `.full` `ptsTo` chain (defaults to `carbonSpatialOps`). -/
def carvePtsToUninitFromFullWithPlan?
    (pChain baseL bsL hCoal q dstAddr dstLen : Expr) (plan : SpatialPlan)
    (sops : SpatialOpsNames := carbonSpatialOps) :
    MetaM (Option (Expr × Array Expr × Expr)) :=
  carvePtsToUninitFromFullWithPlanOps? pChain baseL bsL hCoal q dstAddr dstLen plan sops

end SpatialPlanner

end AtomSep

end
