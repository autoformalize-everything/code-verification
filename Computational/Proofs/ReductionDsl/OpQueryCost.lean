/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.OpQuery

/-!
# Additive cost bounds for the op-as-query lift

Untrusted. Proves additive overhead bounds `liftE_cost_le_add`, `liftC_cost_le_add`,
`liftRed_totalCost_le_add`, and `liftRed2_totalCost_le_add` via `ovE`/`ovC` (`0` on tabled-op-free
subterms).
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.ReductionDsl.OpQuery

open OracleSpec OracleComp
open _root_.ReductionDsl

variable {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}

/-- Static cost of the post-op of a tabled op (`0` for untabled ops). -/
@[expose] def postC (tbl : OpQTbl O T') (o : O.Op) : ℕ :=
  match tbl o with
  | some io => io.post.cost
  | none => 0

theorem postC_get {tbl : OpQTbl O T'} {o : O.Op} (h : (tbl o).isSome = true) :
    postC tbl o = ((tbl o).get h).post.cost := by
  revert h; simp only [postC]; generalize tbl o = x
  cases x <;> [exact fun h => nomatch h; exact fun _ => rfl]

/-- Syntactic overhead of `liftE` on an expression (`0` when tabled-op free). -/
@[expose] def ovE (tbl : OpQTbl O T') : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => 0
  | _, _, .add a b => if qFree tbl (.add a b) then 0 else ovE tbl a + ovE tbl b + 6
  | _, _, .sub a b => if qFree tbl (.sub a b) then 0 else ovE tbl a + ovE tbl b + 6
  | _, _, .lt a b => if qFree tbl (.lt a b) then 0 else ovE tbl a + ovE tbl b + 6
  | _, _, .eqN a b => if qFree tbl (.eqN a b) then 0 else ovE tbl a + ovE tbl b + 6
  | _, _, .and a b => if qFree tbl (.and a b) then 0 else ovE tbl a + ovE tbl b + 6
  | _, _, .pair a b => if qFree tbl (.pair a b) then 0 else ovE tbl a + ovE tbl b + 6
  | _, _, .cons a b => if qFree tbl (.cons a b) then 0 else ovE tbl a + ovE tbl b + 6
  | _, _, .take a b => if qFree tbl (.take a b) then 0 else ovE tbl a + ovE tbl b + 6
  | _, _, .tget a b => if qFree tbl (.tget a b) then 0 else ovE tbl a + ovE tbl b + 6
  | _, _, .appendL K a b => if qFree tbl (.appendL K a b) then 0 else ovE tbl a + ovE tbl b + 6
  | _, _, .letE a b => if qFree tbl (.letE a b) then 0 else ovE tbl a + ovE tbl b + 1
  | _, _, .mulK k a => if qFree tbl (.mulK k a) then 0 else ovE tbl a + 3
  | _, _, .divK k a => if qFree tbl (.divK k a) then 0 else ovE tbl a + 3
  | _, _, .modK k a => if qFree tbl (.modK k a) then 0 else ovE tbl a + 3
  | _, _, .not a => if qFree tbl (.not a) then 0 else ovE tbl a + 3
  | _, _, .fst a => if qFree tbl (.fst a) then 0 else ovE tbl a + 3
  | _, _, .snd a => if qFree tbl (.snd a) then 0 else ovE tbl a + 3
  | _, _, .inl a => if qFree tbl a then 0 else ovE tbl a + 3
  | _, _, .inr a => if qFree tbl a then 0 else ovE tbl a + 3
  | _, _, .some a => if qFree tbl (.some a) then 0 else ovE tbl a + 3
  | _, _, .len a => if qFree tbl (.len a) then 0 else ovE tbl a + 3
  | _, _, .tconst a => if qFree tbl (.tconst a) then 0 else ovE tbl a + 3
  | _, _, .ite c a b =>
    if qFree tbl (.ite c a b) then 0 else ovE tbl c + ovE tbl a + ovE tbl b + 3
  | _, _, .caseOpt e n s =>
    if qFree tbl (.caseOpt e n s) then 0 else ovE tbl e + ovE tbl n + ovE tbl s + 3
  | _, _, .caseSum e l r =>
    if qFree tbl (.caseSum e l r) then 0 else ovE tbl e + ovE tbl l + ovE tbl r + 3
  | _, _, .tset m i a =>
    if qFree tbl (.tset m i a) then 0 else ovE tbl m + ovE tbl i + ovE tbl a + 9
  | _, _, .findB K l p => if qFree tbl (.findB K l p) then 0 else ovE tbl l + K * (ovE tbl p + 1) + 2
  | _, _, .anyB K l p => if qFree tbl (.anyB K l p) then 0 else ovE tbl l + K * (ovE tbl p + 1) + 2
  | _, _, .mapB K l f => if qFree tbl (.mapB K l f) then 0 else ovE tbl l + K * (ovE tbl f + 1) + 2
  | _, _, .foldrB K l z f =>
    if qFree tbl (.foldrB K l z f) then 0 else ovE tbl l + ovE tbl z + K * (ovE tbl f + 6) + 9
  | _, _, .op o a =>
    if (tbl o).isSome then ovE tbl a + postC tbl o + 4 else if qFree tbl (.op o a) then 0 else ovE tbl a + 3

/-- Overhead of a non-free scrutinee/argument at the `Comp` level. -/
@[expose] def ovG (tbl : OpQTbl O T') {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (k : ℕ) : ℕ :=
  if qFree tbl e then 0 else ovE tbl e + k

/-- Syntactic overhead of `liftC` on a computation. -/
@[expose] def ovC {I : Iface S T} (tbl : OpQTbl O T') :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret e => ovE tbl e
  | _, _, .bind c k => ovC tbl c + ovC tbl k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
    ovG tbl b 3 + ovC tbl c + ovC tbl d
  | _, _, .sample _ e | _, _, .query _ e => ovG tbl e 3
  | _, _, .iter K l p | _, _, .findM K l p | _, _, .anyM K l p | _, _, .mapM K l p =>
    ovG tbl l 3 + K * ovC tbl p
  | _, _, .consumeFirstM K l p mk =>
    if qFree tbl l && qFree tbl mk then K * ovC tbl p
    else ovE tbl l + K * (ovE tbl mk + ovC tbl p + 20) + 14
  | _, _, .foldM K l z f =>
    if qFree tbl l && qFree tbl z then K * ovC tbl f
    else ovE tbl l + ovE tbl z + K * ovC tbl f + 6

section Cost

variable {I : Iface S T} {E : TEmbed T T'} {tbl : OpQTbl O T'} {stbl : SampQTbl I T'}

theorem mul_le_add_of_le (K x y z : ℕ) (h : x ≤ y + z) : K * x ≤ K * y + K * z := by
  rw [← Nat.mul_add]; exact Nat.mul_le_mul_left K h

/-- **Additive expression lift bound.** -/
theorem liftE_cost_le_add {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    (liftE I E tbl stbl e).cost ≤ e.cost + 1 + ovE tbl e := by
  induction e with
  | op o _ _ =>
    by_cases h : (tbl o).isSome = true
    · have := postC_get (tbl := tbl) h
      simp only [liftE, ovE, h, ↓reduceDIte, ↓reduceIte, Comp.cost, Expr.cost, withOpQ_qCost_inl]
      erw [OpQ.postE_cost]; omega
    · simp only [liftE, guardQ, ovE, h, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte]
      split_ifs <;> simp only [Comp.cost, Expr.cost] <;> omega
  | findB K _ p _ _ | anyB K _ p _ _ | mapB K _ p _ _ =>
    have := mul_le_add_of_le K ((liftE I E tbl stbl p).cost + 1) (p.cost + 1) (ovE tbl p + 1) (by omega)
    simp only [liftE, guardQ, ovE]
    split_ifs <;> simp only [Comp.cost, Expr.cost, Comp.renameM_cost] at * <;> omega
  | foldrB K _ _ f _ _ _ =>
    have := mul_le_add_of_le K ((liftE I E tbl stbl f).cost + 1) (f.cost + 1) (ovE tbl f + 1) (by omega)
    have : K * (ovE tbl f + 6) = K * (ovE tbl f + 1) + 5 * K := by ring
    simp only [liftE, guardQ, ovE]
    split_ifs <;> simp only [Comp.cost, Expr.cost, Comp.renameM_cost, Comp.wk2] at * <;> omega
  | _ =>
    simp only [liftE, guardQ, ovE]; try split_ifs
    all_goals
      simp only [Comp.cost, Expr.cost, Comp.renameM_cost, Comp.wk1, Comp.wk2, bits, max_def,
        qFree] at *
    all_goals first | omega | contradiction | (split_ifs at * <;> omega)

@[simp] theorem ovE_of_qFree {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t)
    (h : qFree tbl e = true) : ovE tbl e = 0 := by
  cases e <;> simp_all [ovE, qFree]

/-- **Additive computation lift bound.** -/
theorem liftC_cost_le_add {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    (liftC I E tbl stbl c).cost ≤ c.cost + ovC tbl c := by
  have hE := fun {Γ' t'} (e : Expr O Γ' t') =>
    liftE_cost_le_add (I := I) (E := E) (tbl := tbl) (stbl := stbl) e
  induction c with
  | ret e => have := hE e; simp only [liftC, Comp.cost, ovC]; omega
  | bind _ _ _ _ => simp only [liftC, Comp.cost, ovC]; omega
  | ite b _ _ _ _ | caseOpt b _ _ _ _ | caseSum b _ _ _ _ =>
    have := hE b; simp only [liftC, ovC, ovG]
    split_ifs <;> simp only [Comp.cost, Expr.cost, Comp.renameM_cost, Comp.wk1, max_def] <;>
      split_ifs <;> omega
  | sample s e =>
    have := hE e; simp only [liftC, ovC, ovG]
    split
    · by_cases hq : qFree tbl e = true
      · simp only [hq, ↓reduceIte, Comp.cost, withOpQ_qCost_inr_inl]; exact Nat.le_add_right _ _
      · simp only [hq, ↓reduceIte, Bool.false_eq_true, Comp.cost, Expr.cost,
          withOpQ_qCost_inr_inl]; omega
    · by_cases hq : qFree tbl e = true
      · simp only [hq, ↓reduceIte, Comp.cost, withOpQ_sCost]; exact Nat.le_add_right _ _
      · simp only [hq, ↓reduceIte, Bool.false_eq_true, Comp.cost, Expr.cost, withOpQ_sCost]; omega
  | query _ e =>
    have := hE e; simp only [liftC, ovC, ovG]
    by_cases hq : qFree tbl e = true
    · simp only [hq, ↓reduceIte, Comp.cost, withOpQ_qCost_inr_inr]; exact Nat.le_add_right _ _
    · simp only [hq, ↓reduceIte, Bool.false_eq_true, Comp.cost, Expr.cost, withOpQ_qCost_inr_inr]
      omega
  | iter K l p _ | findM K l p _ | anyM K l p _ | mapM K l p _ =>
    have := hE l
    have := mul_le_add_of_le K ((liftC I E tbl stbl p).cost + 1) (p.cost + 1) (ovC tbl p) (by omega)
    simp only [liftC, ovC, ovG]
    split_ifs <;> simp only [Comp.cost, Expr.cost, Comp.renameM_cost] <;> omega
  | consumeFirstM K l p mk _ =>
    have := hE l; have := hE mk
    have := mul_le_add_of_le K ((liftC I E tbl stbl p).cost + mk.cost + 1)
      (p.cost + mk.cost + 1) (ovC tbl p) (by omega)
    have := mul_le_add_of_le K ((liftE I E tbl stbl mk).cost + 7 +
      ((liftC I E tbl stbl p).cost + 10) + 3) (p.cost + mk.cost + 1)
      (ovE tbl mk + ovC tbl p + 20) (by omega)
    simp only [liftC, ovC]
    split_ifs <;> simp only [Comp.cost, Expr.cost, Comp.renameM_cost] <;> nlinarith
  | foldM K l z f _ =>
    have := hE l; have := hE z
    have := mul_le_add_of_le K ((liftC I E tbl stbl f).cost + 1) (f.cost + 1) (ovC tbl f) (by omega)
    simp only [liftC, ovC]
    split_ifs <;> simp only [Comp.cost, Expr.cost, Comp.renameM_cost, Comp.wk1] <;> omega

end Cost

section CostRed

variable {I : Iface S T} {E : TEmbed T T'} {tbl : OpQTbl O T'} {stbl : SampQTbl I T'}
variable {κ : Type} {G : OracleSpec κ} {C : GameCodec S G} {rIn aIn aOut out ch rIn2 : Ty S}

theorem max_step_le_add (u a b c d : ℕ) (h : a ≤ b + d) :
    max u (a + c) ≤ max u (b + c) + d := by omega

/-- **Additive single-stage bound.** -/
theorem liftRed_totalCost_le_add (R : CostedReduction O I G C rIn aIn aOut out) (q : ℕ) :
    (liftRed I E tbl stbl R).totalCost q ≤
      R.totalCost q + ovC tbl R.init + q * ovC tbl R.handle + ovC tbl R.finish := by
  have := liftC_cost_le_add (E := E) (tbl := tbl) (stbl := stbl) R.init
  have := liftC_cost_le_add (E := E) (tbl := tbl) (stbl := stbl) R.finish
  have := mul_le_add_of_le q _ _ _ (max_step_le_add I.uCost _ _ C.codecCost _
    (liftC_cost_le_add (E := E) (tbl := tbl) (stbl := stbl) R.handle))
  show (liftC I E tbl stbl R.init).cost +
      q * max (withOpQ I E tbl stbl).uCost ((liftC I E tbl stbl R.handle).cost + C.codecCost) +
      (liftC I E tbl stbl R.finish).cost ≤
    (R.init.cost + q * max I.uCost (R.handle.cost + C.codecCost) + R.finish.cost) +
      ovC tbl R.init + q * ovC tbl R.handle + ovC tbl R.finish
  simp only [withOpQ_uCost]; omega

/-- **Additive two-stage bound.** -/
theorem liftRed2_totalCost_le_add (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    (q : ℕ) :
    (liftRed2 I E tbl stbl R).totalCost q ≤
      R.totalCost q + ovC tbl R.init + q * (ovC tbl R.handlePre + ovC tbl R.handlePost) +
        (ovC tbl R.chDone + ovC tbl R.resume) + ovC tbl R.finish := by
  have := liftC_cost_le_add (E := E) (tbl := tbl) (stbl := stbl) R.init
  have := liftC_cost_le_add (E := E) (tbl := tbl) (stbl := stbl) R.finish
  have := liftC_cost_le_add (E := E) (tbl := tbl) (stbl := stbl) R.handlePre
  have := liftC_cost_le_add (E := E) (tbl := tbl) (stbl := stbl) R.handlePost
  have := liftC_cost_le_add (E := E) (tbl := tbl) (stbl := stbl) R.chDone
  have := liftC_cost_le_add (E := E) (tbl := tbl) (stbl := stbl) R.resume
  have := mul_le_add_of_le q _ _ (ovC tbl R.handlePre + ovC tbl R.handlePost)
    (max_step_le_add I.uCost (max (liftC I E tbl stbl R.handlePre).cost
      (liftC I E tbl stbl R.handlePost).cost) (max R.handlePre.cost R.handlePost.cost)
      C.codecCost _ (by omega))
  simp only [TwoStageCostedReduction.totalCost, withOpQ_uCost]; omega

end CostRed

end Computational.Proofs.ReductionDsl.OpQuery
