/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.OpQueryModelSim  -- proof-setup: allow-public-import OpQTbl, withOpQ, liftC, liftRed2, MPrimG and modelCls appear in exported signatures
public import Computational.Proofs.WordRAM.Form1.ModelRunSim  -- proof-setup: allow-public-import transitive signature dependency for LiftModelCapsAtomic

/-!
# Static Op-Query Bounds of `liftC` / `liftRed2`, `fwdU`, and `ModelTblOK` (`LiftModelCaps`, SC1)

Untrusted, proofs only. Connects the static DSL cost and query bounds of `R` (before op-as-query
lifting) to:
1. `wOp` / `wOrig`, `liftC_queries_wOp_le_cost`, `liftC_queries_wOrig`, and the four
   `liftRed2_stage{1,2}_queries_*` corollaries.
2. `fwdU_withOpQ_isQueryBoundP_zero`.
3. `ModelTblOK` for composition op-tables.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.LiftModelCaps

open OracleComp OracleSpec
open _root_.ReductionDsl (Sig Ty Ops Expr Comp Iface GameCodec TwoStageCostedReduction)
open CryptoVerification.E2E.RAM (MPrimG modelCls)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed OpQ OpQTbl SampQTbl withOpQ qFree
  guardQ liftE liftC liftRed2)

/-! ## 1. Static `Comp.queries` bounds of `liftE` and `liftC` -/

section StaticQueries

variable {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
  (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')

/-- Tag weight counting `1` on tabled op-queries (`.inl _`) and `0` on samplers and original tags. -/
@[expose] def wOp : (withOpQ I Emb tbl stbl).Tag → ℕ :=
  Sum.elim (fun _ => 1) (fun _ => 0)

/-- Tag weight lifting `wT : I.Tag → ℕ` to original tags (`.inr (.inr g)`) and `0` elsewhere. -/
@[expose] def wOrig (wT : I.Tag → ℕ) : (withOpQ I Emb tbl stbl).Tag → ℕ :=
  Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) wT)

variable {I Emb tbl stbl}

@[simp] theorem wOp_inl (g : {o : O.Op // (tbl o).isSome = true}) :
    wOp I Emb tbl stbl (.inl g) = 1 := rfl

@[simp] theorem wOp_inr (g : {s : I.smp.Samp // (stbl s).isSome = true} ⊕ I.Tag) :
    wOp I Emb tbl stbl (.inr g) = 0 := rfl

@[simp] theorem wOrig_inl (wT : I.Tag → ℕ) (g : {o : O.Op // (tbl o).isSome = true}) :
    wOrig I Emb tbl stbl wT (.inl g) = 0 := rfl

@[simp] theorem wOrig_inr_inl (wT : I.Tag → ℕ) (g : {s : I.smp.Samp // (stbl s).isSome = true}) :
    wOrig I Emb tbl stbl wT (.inr (.inl g)) = 0 := rfl

@[simp] theorem wOrig_inr_inr (wT : I.Tag → ℕ) (g : I.Tag) :
    wOrig I Emb tbl stbl wT (.inr (.inr g)) = wT g := rfl

private theorem mul_le_mul_left_add1 (K a b : ℕ) (h : a ≤ b) : K * a ≤ K * (b + 1) :=
  Nat.mul_le_mul_left K (by omega)

/-- When every tabled op has `1 ≤ O.cost o`, `liftE` emits at most `e.cost` tabled op-queries. -/
private theorem liftE_queries_wOp_le_cost (hcost : ∀ o io, tbl o = some io → 1 ≤ O.cost o)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    (liftE I Emb tbl stbl e).queries (wOp I Emb tbl stbl) (fun _ => 0) ≤ e.cost := by
  induction e with
  | op o _ _ =>
    by_cases h : (tbl o).isSome = true
    · obtain ⟨io, hio⟩ := Option.isSome_iff_exists.mp h
      have hc := hcost o io hio
      simp only [liftE, h, ↓reduceDIte, Comp.queries, wOp_inl, Expr.cost]; omega
    · simp only [liftE, guardQ, h, ↓reduceDIte, Bool.false_eq_true]
      split_ifs <;> simp only [Comp.queries, Expr.cost] <;> omega
  | findB K _ _ _ ihp | anyB K _ _ _ ihp | mapB K _ _ _ ihp =>
    have hm := mul_le_mul_left_add1 K _ _ ihp
    simp only [liftE, guardQ]
    split_ifs <;> simp only [Comp.queries, Expr.cost, Comp.renameM_queries] <;> omega
  | foldrB K _ _ _ _ _ ihf =>
    have hm := mul_le_mul_left_add1 K _ _ ihf
    simp only [liftE, guardQ]
    split_ifs <;> simp only [Comp.queries, Expr.cost, Comp.wk2, Comp.renameM_queries] <;> omega
  | ite _ _ _ _ iha ihb | caseOpt _ _ _ _ iha ihb | caseSum _ _ _ _ iha ihb =>
    have hmx := max_le_max iha ihb
    simp only [liftE, guardQ]
    split_ifs <;> simp only [Comp.queries, Expr.cost, Comp.wk1, Comp.renameM_queries] <;> omega
  | _ =>
    simp only [liftE, guardQ]; try split_ifs
    all_goals simp only [Comp.queries, Expr.cost, Comp.wk1, Comp.wk2, Comp.renameM_queries,
      ReductionDsl.bits] at *
    all_goals omega

/-- When every tabled op has `1 ≤ O.cost o`, `liftC` emits at most `c.cost` tabled op-queries. -/
theorem liftC_queries_wOp_le_cost (hcost : ∀ o io, tbl o = some io → 1 ≤ O.cost o)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    (liftC I Emb tbl stbl c).queries (wOp I Emb tbl stbl) (fun _ => 0) ≤ c.cost := by
  induction c with
  | ret e =>
    have he := liftE_queries_wOp_le_cost (I := I) (Emb := Emb) (stbl := stbl) hcost e
    simp only [liftC, Comp.cost]; omega
  | bind _ _ _ _ => simp only [liftC, Comp.queries, Comp.cost]; omega
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
    have hb := liftE_queries_wOp_le_cost (I := I) (Emb := Emb) (stbl := stbl) hcost b
    have hmx := max_le_max ihc ihd
    simp only [liftC]
    split_ifs <;> simp only [Comp.queries, Comp.cost, Comp.wk1, Comp.renameM_queries] <;> omega
  | sample s e =>
    have he := liftE_queries_wOp_le_cost (I := I) (Emb := Emb) (stbl := stbl) hcost e
    simp only [liftC, Comp.cost]
    by_cases hs : (stbl s).isSome = true
    · rw [dite_eq_left_of_eq_true (eq_true hs)]
      by_cases hq : qFree tbl e = true <;>
        simp only [hq, ↓reduceIte, Bool.false_eq_true, Comp.queries, wOp_inr] <;> omega
    · rw [dite_eq_right_of_eq_false (eq_false hs)]
      by_cases hq : qFree tbl e = true <;>
        simp only [hq, ↓reduceIte, Bool.false_eq_true, Comp.queries] <;> omega
  | query _ e =>
    have he := liftE_queries_wOp_le_cost (I := I) (Emb := Emb) (stbl := stbl) hcost e
    simp only [liftC, Comp.cost]
    by_cases hq : qFree tbl e = true <;>
      simp only [hq, ↓reduceIte, Bool.false_eq_true, Comp.queries, wOp_inr] <;> omega
  | iter n e _ ih | findM n e _ ih | anyM n e _ ih | mapM n e _ ih =>
    have he := liftE_queries_wOp_le_cost (I := I) (Emb := Emb) (stbl := stbl) hcost e
    have hm := mul_le_mul_left_add1 n _ _ ih
    simp only [liftC]
    split_ifs <;> simp only [Comp.queries, Comp.cost, Comp.renameM_queries] <;> omega
  | consumeFirstM K l p mk ih =>
    have hl := liftE_queries_wOp_le_cost (I := I) (Emb := Emb) (stbl := stbl) hcost l
    have hmk := liftE_queries_wOp_le_cost (I := I) (Emb := Emb) (stbl := stbl) hcost mk
    have hm := Nat.mul_le_mul_left K
      (show (liftE I Emb tbl stbl mk).queries (wOp I Emb tbl stbl) (fun _ => 0) +
        (liftC I Emb tbl stbl p).queries (wOp I Emb tbl stbl) (fun _ => 0) ≤
        p.cost + mk.cost + 1 by omega)
    rw [Nat.mul_add] at hm
    have hm0 := Nat.mul_le_mul_left K (show (liftC I Emb tbl stbl p).queries
      (wOp I Emb tbl stbl) (fun _ => 0) ≤ p.cost + mk.cost + 1 by omega)
    simp only [liftC]
    split_ifs <;>
      simp only [Comp.queries, Comp.cost, Comp.renameM_queries, Nat.add_zero, Nat.zero_add] <;>
      omega
  | foldM K l z _ ih =>
    have hl := liftE_queries_wOp_le_cost (I := I) (Emb := Emb) (stbl := stbl) hcost l
    have hz := liftE_queries_wOp_le_cost (I := I) (Emb := Emb) (stbl := stbl) hcost z
    have hm := mul_le_mul_left_add1 K _ _ ih
    simp only [liftC]
    split_ifs <;> simp only [Comp.queries, Comp.cost, Comp.wk1, Comp.renameM_queries] <;> omega

private theorem liftE_queries_wOrig (wT : I.Tag → ℕ) {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    (liftE I Emb tbl stbl e).queries (wOrig I Emb tbl stbl wT) (fun _ => 0) = 0 := by
  induction e with
  | op o _ iha =>
    by_cases h : (tbl o).isSome = true
    · simp [liftE, h, Comp.queries, iha]
    · simp only [liftE, guardQ, h, ↓reduceDIte, Bool.false_eq_true]
      split_ifs <;> simp [Comp.queries, iha]
  | _ =>
    simp only [liftE, guardQ]; try split_ifs
    all_goals simp only [Comp.queries, Comp.wk1, Comp.wk2, Comp.renameM_queries, *]
    all_goals simp

/-- `liftC` preserves static original-tag query counts (`ws = 0`). -/
theorem liftC_queries_wOrig (wT : I.Tag → ℕ) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    (liftC I Emb tbl stbl c).queries (wOrig I Emb tbl stbl wT) (fun _ => 0) =
      c.queries wT (fun _ => 0) := by
  induction c with
  | ret _ => simp [liftC, Comp.queries, liftE_queries_wOrig]
  | bind _ _ ihc ihk => simp [liftC, Comp.queries, ihc, ihk]
  | ite _ _ _ ihc ihd | caseOpt _ _ _ ihc ihd | caseSum _ _ _ ihc ihd =>
    simp only [liftC]
    split_ifs <;>
      simp [Comp.queries, Comp.wk1, Comp.renameM_queries, liftE_queries_wOrig, ihc, ihd]
  | sample s e =>
    simp only [liftC, Comp.queries]
    by_cases hs : (stbl s).isSome = true
    · rw [dite_eq_left_of_eq_true (eq_true hs)]
      by_cases hq : qFree tbl e = true <;> simp [hq, Comp.queries, liftE_queries_wOrig]
    · rw [dite_eq_right_of_eq_false (eq_false hs)]
      by_cases hq : qFree tbl e = true <;> simp [hq, Comp.queries, liftE_queries_wOrig]
  | query _ e =>
    simp only [liftC, Comp.queries]
    by_cases hq : qFree tbl e = true <;> simp [hq, Comp.queries, liftE_queries_wOrig]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih =>
    simp only [liftC]
    split_ifs <;> simp [Comp.queries, Comp.renameM_queries, liftE_queries_wOrig, ih]
  | foldM _ _ _ _ ih =>
    simp only [liftC]
    split_ifs <;> simp [Comp.queries, Comp.wk1, Comp.renameM_queries, liftE_queries_wOrig, ih]

/-- Stage-1 tabled op-queries of `liftRed2 … R` are at most `R.totalCost q`. -/
theorem liftRed2_stage1_queries_wOp_le_totalCost {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S} (hcost : ∀ o io, tbl o = some io → 1 ≤ O.cost o)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (q : ℕ) :
    (liftRed2 I Emb tbl stbl R).init.queries (wOp I Emb tbl stbl) (fun _ => 0) +
      q * (liftRed2 I Emb tbl stbl R).handlePre.queries (wOp I Emb tbl stbl) (fun _ => 0) +
      (liftRed2 I Emb tbl stbl R).chDone.queries (wOp I Emb tbl stbl) (fun _ => 0) ≤
      R.totalCost q := by
  have hi := liftC_queries_wOp_le_cost (I := I) (Emb := Emb) (stbl := stbl) hcost R.init
  have hp := liftC_queries_wOp_le_cost (I := I) (Emb := Emb) (stbl := stbl) hcost R.handlePre
  have hc := liftC_queries_wOp_le_cost (I := I) (Emb := Emb) (stbl := stbl) hcost R.chDone
  have hqm := Nat.mul_le_mul_left q
    (show (liftC I Emb tbl stbl R.handlePre).queries (wOp I Emb tbl stbl) (fun _ => 0) ≤
      max I.uCost (max R.handlePre.cost R.handlePost.cost + Cd.codecCost) by omega)
  simp only [TwoStageCostedReduction.totalCost, liftRed2]; omega

/-- Stage-2 tabled op-queries of `liftRed2 … R` are at most `R.totalCost q`. -/
theorem liftRed2_stage2_queries_wOp_le_totalCost {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S} (hcost : ∀ o io, tbl o = some io → 1 ≤ O.cost o)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (q : ℕ) :
    (liftRed2 I Emb tbl stbl R).resume.queries (wOp I Emb tbl stbl) (fun _ => 0) +
      q * (liftRed2 I Emb tbl stbl R).handlePost.queries (wOp I Emb tbl stbl) (fun _ => 0) +
      (liftRed2 I Emb tbl stbl R).finish.queries (wOp I Emb tbl stbl) (fun _ => 0) ≤
      R.totalCost q := by
  have hr := liftC_queries_wOp_le_cost (I := I) (Emb := Emb) (stbl := stbl) hcost R.resume
  have hp := liftC_queries_wOp_le_cost (I := I) (Emb := Emb) (stbl := stbl) hcost R.handlePost
  have hf := liftC_queries_wOp_le_cost (I := I) (Emb := Emb) (stbl := stbl) hcost R.finish
  have hqm := Nat.mul_le_mul_left q
    (show (liftC I Emb tbl stbl R.handlePost).queries (wOp I Emb tbl stbl) (fun _ => 0) ≤
      max I.uCost (max R.handlePre.cost R.handlePost.cost + Cd.codecCost) by omega)
  simp only [TwoStageCostedReduction.totalCost, liftRed2]; omega

/-- Stage-1 original-tag queries of `liftRed2 … R`. -/
theorem liftRed2_stage1_queries_wOrig {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S} (wT : I.Tag → ℕ)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (q : ℕ) :
    (liftRed2 I Emb tbl stbl R).init.queries (wOrig I Emb tbl stbl wT) (fun _ => 0) +
      q * (liftRed2 I Emb tbl stbl R).handlePre.queries (wOrig I Emb tbl stbl wT) (fun _ => 0) +
      (liftRed2 I Emb tbl stbl R).chDone.queries (wOrig I Emb tbl stbl wT) (fun _ => 0) =
      R.init.queries wT (fun _ => 0) + q * R.handlePre.queries wT (fun _ => 0) +
        R.chDone.queries wT (fun _ => 0) := by
  simp only [liftRed2, liftC_queries_wOrig]

/-- Stage-2 original-tag queries of `liftRed2 … R` are at most `R.totalQueries wT 0 q`. -/
theorem liftRed2_stage2_queries_wOrig_le_totalQueries {κ : Type} {G : OracleSpec κ}
    {Cd : GameCodec S G} {rIn aIn aOut ch rIn2 out : Ty S} (wT : I.Tag → ℕ)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) (q : ℕ) :
    (liftRed2 I Emb tbl stbl R).resume.queries (wOrig I Emb tbl stbl wT) (fun _ => 0) +
      q * (liftRed2 I Emb tbl stbl R).handlePost.queries (wOrig I Emb tbl stbl wT) (fun _ => 0) +
      (liftRed2 I Emb tbl stbl R).finish.queries (wOrig I Emb tbl stbl wT) (fun _ => 0) ≤
      R.totalQueries wT (fun _ => 0) q := by
  simp only [liftRed2, liftC_queries_wOrig, TwoStageCostedReduction.totalQueries]
  have h2 := Nat.mul_le_mul_left q
    (le_max_right (R.handlePre.queries wT (fun _ => 0)) (R.handlePost.queries wT (fun _ => 0)))
  omega

end StaticQueries

/-! ## 2. `fwdU` zero-query preservation & `ModelTblOK` -/

private theorem isQueryBoundP_simulateQ_emb_zero {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} {Emb : TEmbed T T'} (P : ι' → Prop) [DecidablePred P]
    {α : Type} {X : OracleComp T α} (hX : X.IsQueryBoundP (fun i => P (Emb.emb i)) 0) :
    (simulateQ Emb.impl X).IsQueryBoundP P 0 := by
  induction X using OracleComp.inductionOn with
  | pure _ => simp
  | query_bind i _ ih =>
    rw [isQueryBoundP_query_bind_iff] at hX
    have hi : ¬ P (Emb.emb i) := hX.1.resolve_right (Nat.lt_irrefl 0)
    simp only [simulateQ_bind, simulateQ_spec_query, TEmbed.impl, map_eq_bind_pure_comp,
      Function.comp, bind_assoc, pure_bind]
    rw [isQueryBoundP_query_bind_iff]
    exact ⟨Or.inl hi, fun u => by
      simpa [hi] using ih (Emb.cast i u) (by simpa [hi] using hX.2 (Emb.cast i u))⟩

theorem fwdU_withOpQ_isQueryBoundP_zero {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} {I : Iface S T} {Emb : TEmbed T T'} {tbl : OpQTbl O T'}
    {stbl : SampQTbl I T'} (P : ι' → Prop) [DecidablePred P]
    (hU : ∀ n, (I.fwdU n).IsQueryBoundP (fun i => P (Emb.emb i)) 0) (n : ℕ) :
    ((withOpQ I Emb tbl stbl).fwdU n).IsQueryBoundP P 0 :=
  isQueryBoundP_simulateQ_emb_zero P (hU n)

/-- Table invariant for composition op-tables: every tabled op costs at least `1` and never emits a
class-`0` (`W`) query. -/
@[expose] def ModelTblOK {ℓ : ℕ} {Pt : Type} {ιW : Type} {W : OracleSpec ιW} {S : Sig} {O : Ops S}
    (tbl : OpQTbl O (unifSpec + (MPrimG ℓ Pt + W))) : Prop :=
  ∀ (o : O.Op) (io : OpQ O (unifSpec + (MPrimG ℓ Pt + W)) o), tbl o = some io →
    1 ≤ O.cost o ∧ ∀ x, modelCls ℓ Pt ιW 0 (io.q x) = false

end Computational.Proofs.WordRAM.Form1.LiftModelCaps
