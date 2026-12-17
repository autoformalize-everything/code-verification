/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import Computational.Proofs.ReductionDsl.OpQuery  -- proof-setup: allow-public-import OpQTbl/SampQTbl/qFree appear in exported exprOpCount/compOpSampCount definitions
public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth  -- proof-setup: allow-public-import ExprOps/CompOps/RedOps appear in exported tactic helpers
public import Computational.Proofs.WordRAM.Compile.LiftOpsOn  -- proof-setup: allow-public-import ExprOps/CompOps congruence helpers

/-!
# Automated `ExprOps` / `CompOps` / `RedOps` & `exprOpCount` / `compOpSampCount` Prover (`AutoSessRestOps`)

**Not trusted.** Proof-producing Lean 4 meta-tactics (`std3` axioms only; zero `native_decide`,
zero `bv_decide`, zero `unsafe`):
* `auto_ops` / `auto_ops [h₁, ...]`: head-dispatched structural prover for `ExprOps`/`CompOps`/`RedOps`.
* `exprOpCount` / `compOpSampCount` & `auto_op_count` / `auto_op_count [h₁, ...]`: DAG-memoized
  bottom-up tabled-op / tabled-sampler bound synthesizer.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Session.AutoSessRestOps

open OracleSpec
open _root_.ReductionDsl (Sig Ty Var Ops Expr Comp Iface liftRen)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl qFree)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps CompOps RedOps)

/-! ## §1. Structural `ExprOps` / `CompOps` & `exprOpCount` / `compOpSampCount` Lemmas -/

section CoreLemmas

variable {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
  {I : Iface S T}

theorem exprOps_renameM_auto (P : O.Op → Prop) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t),
      ExprOps P e → ExprOps P (e.renameM ξ)
  | _, _, _, _, .var _, _ | _, _, _, _, .unit, _ | _, _, _, _, .bool _, _
  | _, _, _, _, .nat _, _ | _, _, _, _, .none, _ | _, _, _, _, .nil, _ => trivial
  | _, _, _, ξ, .op _ a, h => ⟨h.1, exprOps_renameM_auto P ξ a h.2⟩
  | _, _, _, ξ, .mulK _ a, h | _, _, _, ξ, .divK _ a, h | _, _, _, ξ, .modK _ a, h
  | _, _, _, ξ, .not a, h | _, _, _, ξ, .fst a, h | _, _, _, ξ, .snd a, h
  | _, _, _, ξ, .inl a, h | _, _, _, ξ, .inr a, h | _, _, _, ξ, .some a, h
  | _, _, _, ξ, .len a, h | _, _, _, ξ, .tconst a, h => exprOps_renameM_auto P ξ a h
  | _, _, _, ξ, .add a b, h | _, _, _, ξ, .sub a b, h | _, _, _, ξ, .lt a b, h
  | _, _, _, ξ, .eqN a b, h | _, _, _, ξ, .and a b, h | _, _, _, ξ, .pair a b, h
  | _, _, _, ξ, .cons a b, h | _, _, _, ξ, .take a b, h | _, _, _, ξ, .appendL _ a b, h
  | _, _, _, ξ, .tget a b, h => ⟨exprOps_renameM_auto P ξ a h.1, exprOps_renameM_auto P ξ b h.2⟩
  | _, _, _, ξ, .findB _ a b, h | _, _, _, ξ, .anyB _ a b, h | _, _, _, ξ, .mapB _ a b, h
  | _, _, _, ξ, .letE a b, h =>
      ⟨exprOps_renameM_auto P ξ a h.1, exprOps_renameM_auto P (liftRen ξ) b h.2⟩
  | _, _, _, ξ, .ite a b c, h | _, _, _, ξ, .tset a b c, h =>
      ⟨exprOps_renameM_auto P ξ a h.1, exprOps_renameM_auto P ξ b h.2.1,
       exprOps_renameM_auto P ξ c h.2.2⟩
  | _, _, _, ξ, .caseOpt a b c, h =>
      ⟨exprOps_renameM_auto P ξ a h.1, exprOps_renameM_auto P ξ b h.2.1,
       exprOps_renameM_auto P (liftRen ξ) c h.2.2⟩
  | _, _, _, ξ, .caseSum a b c, h =>
      ⟨exprOps_renameM_auto P ξ a h.1, exprOps_renameM_auto P (liftRen ξ) b h.2.1,
       exprOps_renameM_auto P (liftRen ξ) c h.2.2⟩
  | _, _, _, ξ, .foldrB _ a b c, h =>
      ⟨exprOps_renameM_auto P ξ a h.1, exprOps_renameM_auto P ξ b h.2.1,
       exprOps_renameM_auto P (liftRen (liftRen ξ)) c h.2.2⟩

theorem compOps_renameM_auto (P : O.Op → Prop) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      CompOps P c → CompOps P (c.renameM ξ)
  | _, _, _, ξ, .ret e, h | _, _, _, ξ, .sample _ e, h | _, _, _, ξ, .query _ e, h =>
      exprOps_renameM_auto P ξ e h
  | _, _, _, ξ, .bind c k, h =>
      ⟨compOps_renameM_auto P ξ c h.1, compOps_renameM_auto P (liftRen ξ) k h.2⟩
  | _, _, _, ξ, .ite b c d, h =>
      ⟨exprOps_renameM_auto P ξ b h.1, compOps_renameM_auto P ξ c h.2.1,
       compOps_renameM_auto P ξ d h.2.2⟩
  | _, _, _, ξ, .caseOpt e n s, h =>
      ⟨exprOps_renameM_auto P ξ e h.1, compOps_renameM_auto P ξ n h.2.1,
       compOps_renameM_auto P (liftRen ξ) s h.2.2⟩
  | _, _, _, ξ, .caseSum e l r, h =>
      ⟨exprOps_renameM_auto P ξ e h.1, compOps_renameM_auto P (liftRen ξ) l h.2.1,
       compOps_renameM_auto P (liftRen ξ) r h.2.2⟩
  | _, _, _, ξ, .iter _ e body, h | _, _, _, ξ, .findM _ e body, h
  | _, _, _, ξ, .anyM _ e body, h | _, _, _, ξ, .mapM _ e body, h =>
      ⟨exprOps_renameM_auto P ξ e h.1, compOps_renameM_auto P (liftRen ξ) body h.2⟩
  | _, _, _, ξ, .consumeFirstM _ l p mk, h =>
      ⟨exprOps_renameM_auto P ξ l h.1, compOps_renameM_auto P (liftRen ξ) p h.2.1,
       exprOps_renameM_auto P (liftRen ξ) mk h.2.2⟩
  | _, _, _, ξ, .foldM _ l z f, h =>
      ⟨exprOps_renameM_auto P ξ l h.1, exprOps_renameM_auto P ξ z h.2.1,
       compOps_renameM_auto P (liftRen (liftRen ξ)) f h.2.2⟩

/-- Exact tabled-op count on `Expr`, zero on all `qFree` pure loops. -/
@[expose] def exprOpCount (tbl : OpQTbl O T') :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => 0
  | _, _, .op o a => (if (tbl o).isSome then 1 else 0) + exprOpCount tbl a
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a | _, _, .tconst a =>
      exprOpCount tbl a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b | _, _, .letE a b => exprOpCount tbl a + exprOpCount tbl b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b =>
      exprOpCount tbl c + max (exprOpCount tbl a) (exprOpCount tbl b)
  | _, _, .tset c a b => exprOpCount tbl c + exprOpCount tbl a + exprOpCount tbl b
  | _, _, .findB K l p | _, _, .anyB K l p | _, _, .mapB K l p =>
      exprOpCount tbl l + K * exprOpCount tbl p
  | _, _, .foldrB K l z f =>
      exprOpCount tbl l + exprOpCount tbl z + K * exprOpCount tbl f

/-- Exact tabled-op + tabled-sampler count on `Comp`. -/
@[expose] def compOpSampCount (tbl : OpQTbl O T') (stbl : SampQTbl I T') :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret e => exprOpCount tbl e
  | _, _, .bind c k => compOpSampCount tbl stbl c + compOpSampCount tbl stbl k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
      exprOpCount tbl b + max (compOpSampCount tbl stbl c) (compOpSampCount tbl stbl d)
  | _, _, .sample s e => exprOpCount tbl e + (if (stbl s).isSome then 1 else 0)
  | _, _, .query _ e => exprOpCount tbl e
  | _, _, .iter n e body | _, _, .findM n e body | _, _, .anyM n e body | _, _, .mapM n e body =>
      exprOpCount tbl e + n * compOpSampCount tbl stbl body
  | _, _, .consumeFirstM K l p mk =>
      exprOpCount tbl l + K * (compOpSampCount tbl stbl p + exprOpCount tbl mk)
  | _, _, .foldM K l z f =>
      exprOpCount tbl l + exprOpCount tbl z + K * compOpSampCount tbl stbl f

theorem exprOpCount_renameM (tbl : OpQTbl O T') {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t) :
    exprOpCount tbl (e.renameM ξ) = exprOpCount tbl e := by
  induction e generalizing Δ <;> simp only [Expr.renameM, exprOpCount, *]

theorem compOpSampCount_renameM (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t) :
    compOpSampCount tbl stbl (c.renameM ξ) = compOpSampCount tbl stbl c := by
  induction c generalizing Δ <;> simp only [Comp.renameM, compOpSampCount, exprOpCount_renameM, *]

theorem count_norm_lhs {a a' k : ℕ} (h : a' ≤ k) (heq : a = a') : a ≤ k := heq ▸ h

theorem count_expr_congr (tbl : OpQTbl O T') {Γ : List (Ty S)} {t : Ty S}
    {e₁ e₂ : Expr O Γ t} {k : ℕ} (h : exprOpCount tbl e₂ ≤ k) (heq : e₁ = e₂) :
    exprOpCount tbl e₁ ≤ k := heq ▸ h

theorem count_comp_congr (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    {Γ : List (Ty S)} {t : Ty S} {c₁ c₂ : Comp O I Γ t} {k : ℕ}
    (h : compOpSampCount tbl stbl c₂ ≤ k) (heq : c₁ = c₂) :
    compOpSampCount tbl stbl c₁ ≤ k := heq ▸ h

theorem count_norm_rhs {a b k : ℕ} (h : a ≤ b) (hb : Nat.ble b k = true) : a ≤ k :=
  h.trans (Nat.le_of_ble_eq_true hb)

theorem count_add_k {a b m n k : ℕ} (ha : a ≤ m) (hb : b ≤ n) (hk : Nat.ble (m + n) k = true) :
    a + b ≤ k := (Nat.add_le_add ha hb).trans (Nat.le_of_ble_eq_true hk)

theorem count_add3_k {a b c m n p k : ℕ} (ha : a ≤ m) (hb : b ≤ n) (hc : c ≤ p)
    (hk : Nat.ble (m + n + p) k = true) : a + b + c ≤ k :=
  (Nat.add_le_add (Nat.add_le_add ha hb) hc).trans (Nat.le_of_ble_eq_true hk)

theorem count_branch_k {c a b mc ma mb k : ℕ} (hc : c ≤ mc) (ha : a ≤ ma) (hb : b ≤ mb)
    (h1 : Nat.ble (mc + ma) k = true) (h2 : Nat.ble (mc + mb) k = true) :
    c + max a b ≤ k := by
  have := Nat.le_of_ble_eq_true h1; have := Nat.le_of_ble_eq_true h2; omega

theorem count_loop0_le {a b K m : ℕ} (ha : a ≤ m) (hb : b ≤ 0) : a + K * b ≤ m := by
  rw [Nat.eq_zero_of_le_zero hb, Nat.mul_zero, Nat.add_zero]; exact ha

theorem count_loopK_k {a b K m n k : ℕ} (ha : a ≤ m) (hb : b ≤ n)
    (hk : Nat.ble (m + K * n) k = true) : a + K * b ≤ k :=
  (Nat.add_le_add ha (Nat.mul_le_mul_left K hb)).trans (Nat.le_of_ble_eq_true hk)

theorem count_fold0_k {a b c K ma mb k : ℕ} (ha : a ≤ ma) (hb : b ≤ mb) (hc : c ≤ 0)
    (hk : Nat.ble (ma + mb) k = true) : a + b + K * c ≤ k := by
  have := Nat.le_of_ble_eq_true hk; rw [Nat.eq_zero_of_le_zero hc, Nat.mul_zero, Nat.add_zero]; omega

theorem count_foldK_k {a b c K ma mb mc k : ℕ} (ha : a ≤ ma) (hb : b ≤ mb) (hc : c ≤ mc)
    (hk : Nat.ble (ma + mb + K * mc) k = true) : a + b + K * c ≤ k :=
  (Nat.add_le_add (Nat.add_le_add ha hb) (Nat.mul_le_mul_left K hc)).trans (Nat.le_of_ble_eq_true hk)

theorem count_op0_le {b : Bool} {a m : ℕ} (hb : b = false) (ha : a ≤ m) :
    (if b then 1 else 0) + a ≤ m := by rw [hb]; simpa using ha

theorem count_op1_k {b : Bool} {a m k : ℕ} (ha : a ≤ m) (hk : Nat.ble (1 + m) k = true) :
    (if b then 1 else 0) + a ≤ k := by
  have := Nat.le_of_ble_eq_true hk; cases b <;> simp <;> omega

theorem count_samp0_le {b : Bool} {a m : ℕ} (hb : b = false) (ha : a ≤ m) :
    a + (if b then 1 else 0) ≤ m := by rw [hb]; simpa using ha

theorem count_samp1_k {b : Bool} {a m k : ℕ} (ha : a ≤ m) (hk : Nat.ble (m + 1) k = true) :
    a + (if b then 1 else 0) ≤ k := by
  have := Nat.le_of_ble_eq_true hk; cases b <;> simp <;> omega

theorem count_mul_k {a b m n k : ℕ} (ha : a ≤ m) (hb : b ≤ n) (hk : Nat.ble (m * n) k = true) :
    a * b ≤ k := (Nat.mul_le_mul ha hb).trans (Nat.le_of_ble_eq_true hk)

theorem count_max_k {a b m n k : ℕ} (ha : a ≤ m) (hb : b ≤ n)
    (h1 : Nat.ble m k = true) (h2 : Nat.ble n k = true) : max a b ≤ k := by
  have := Nat.le_of_ble_eq_true h1; have := Nat.le_of_ble_eq_true h2; omega

theorem count_eq_zero_of_le_zero {a : ℕ} (h : a ≤ 0) : a = 0 := Nat.eq_zero_of_le_zero h

theorem count_renameM_expr_le (tbl : OpQTbl O T')
    {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t)
    {k : ℕ} (h : exprOpCount tbl e ≤ k) : exprOpCount tbl (e.renameM ξ) ≤ k := by
  rw [exprOpCount_renameM]; exact h

theorem count_renameM_comp_le (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t)
    {k : ℕ} (h : compOpSampCount tbl stbl c ≤ k) : compOpSampCount tbl stbl (c.renameM ξ) ≤ k := by
  rw [compOpSampCount_renameM]; exact h

end CoreLemmas

/-! ## §2. `auto_ops` Meta-Tactic (`ExprOps` / `CompOps` / `RedOps`) -/

section AutoOpsTactic

open Lean Meta Elab Tactic

private meta def exprLeafCtors : Array Name := #[
  `ReductionDsl.Expr.var, `ReductionDsl.Expr.unit, `ReductionDsl.Expr.bool,
  `ReductionDsl.Expr.nat, `ReductionDsl.Expr.none, `ReductionDsl.Expr.nil]

private meta def exprUnaryCtors : Array Name := #[
  `ReductionDsl.Expr.mulK, `ReductionDsl.Expr.divK, `ReductionDsl.Expr.modK,
  `ReductionDsl.Expr.not, `ReductionDsl.Expr.fst, `ReductionDsl.Expr.snd,
  `ReductionDsl.Expr.inl, `ReductionDsl.Expr.inr, `ReductionDsl.Expr.some,
  `ReductionDsl.Expr.len, `ReductionDsl.Expr.tconst]

private meta def exprAddBinCtors : Array Name := #[
  `ReductionDsl.Expr.add, `ReductionDsl.Expr.sub, `ReductionDsl.Expr.lt,
  `ReductionDsl.Expr.eqN, `ReductionDsl.Expr.and, `ReductionDsl.Expr.pair,
  `ReductionDsl.Expr.cons, `ReductionDsl.Expr.take, `ReductionDsl.Expr.appendL,
  `ReductionDsl.Expr.tget, `ReductionDsl.Expr.letE]

private meta def exprLoopCtors : Array Name := #[
  `ReductionDsl.Expr.findB, `ReductionDsl.Expr.anyB, `ReductionDsl.Expr.mapB]

private meta def exprBranchCtors : Array Name := #[
  `ReductionDsl.Expr.ite, `ReductionDsl.Expr.caseOpt, `ReductionDsl.Expr.caseSum]

private meta def exprBinaryCtors : Array Name := exprAddBinCtors ++ exprLoopCtors
private meta def exprTernaryCtors : Array Name :=
  exprBranchCtors ++ #[`ReductionDsl.Expr.foldrB, `ReductionDsl.Expr.tset]

private meta def compLoopCtors : Array Name := #[
  `ReductionDsl.Comp.iter, `ReductionDsl.Comp.findM,
  `ReductionDsl.Comp.anyM, `ReductionDsl.Comp.mapM]

private meta def compBranchCtors : Array Name := #[
  `ReductionDsl.Comp.ite, `ReductionDsl.Comp.caseOpt, `ReductionDsl.Comp.caseSum]

private meta def isExprCtor (n : Name) : Bool :=
  n == `ReductionDsl.Expr.op || exprLeafCtors.contains n || exprUnaryCtors.contains n ||
    exprBinaryCtors.contains n || exprTernaryCtors.contains n

private meta def isCompCtor (n : Name) : Bool :=
  n == `ReductionDsl.Comp.ret || n == `ReductionDsl.Comp.sample ||
    n == `ReductionDsl.Comp.query || n == `ReductionDsl.Comp.bind ||
    compBranchCtors.contains n || compLoopCtors.contains n ||
    n == `ReductionDsl.Comp.consumeFirstM || n == `ReductionDsl.Comp.foldM

private meta def isStopHead (n : Name) (hookKeys : Std.HashSet Name) : Bool :=
  isExprCtor n || isCompCtor n || hookKeys.contains n ||
    n == `ReductionDsl.Expr.renameM || n == `ReductionDsl.Comp.renameM ||
    n == `ite || n == `dite

private meta def reduceToDslHeadAux (hookKeys : Std.HashSet Name) : Nat → Lean.Expr → MetaM Lean.Expr
  | 0, e => return e
  | fuel + 1, e => do
    let e ← whnfCore e
    match e.getAppFn with
    | .const n _ =>
      if isStopHead n hookKeys then return e
      else match ← unfoldDefinition? e with
        | some e' => if e' == e then return e else reduceToDslHeadAux hookKeys fuel e'
        | none => return e
    | .fvar fv =>
      if let some val ← fv.getValue? then
        reduceToDslHeadAux hookKeys fuel (val.beta e.getAppArgs)
      else return e
    | _ => return e

private meta def reduceToDslHead (hookKeys : Std.HashSet Name) (e : Lean.Expr) : MetaM Lean.Expr :=
  reduceToDslHeadAux hookKeys 64 e

private meta inductive HookSpec where
  | const (name : Name) | fvar (id : FVarId) | term (stx : Term)

private meta def extractCountDsl (lhs : Lean.Expr) : Option Lean.Expr :=
  let fn := lhs.getAppFn; let args := lhs.getAppArgs
  if fn.isConstOf ``exprOpCount && args.size ≥ 8 then some args[7]!
  else if fn.isConstOf ``compOpSampCount && args.size ≥ 12 then some args[11]!
  else none

private meta def extractHookHeadTy (ty : Lean.Expr) : MetaM (Option Name) := do
  let (_, _, body) ← forallMetaTelescopeReducing ty
  let body ← whnfR body
  let fn := body.getAppFn; let args := body.getAppArgs
  let dslArg? : Option Lean.Expr :=
    if fn.isConstOf ``ExprOps && args.size ≥ 6 then some args[5]!
    else if fn.isConstOf ``CompOps && args.size ≥ 9 then some args[8]!
    else if fn.isConstOf ``LE.le && args.size ≥ 4 then extractCountDsl args[2]!
    else if fn.isConstOf ``Eq && args.size ≥ 3 then extractCountDsl args[1]!
    else none
  let some arg := dslArg? | return none
  match (← whnfCore arg).getAppFn with
  | .const n _ => return if isExprCtor n || isCompCtor n then none else some n
  | _ => return none

private meta def resolveHookSpec (stx : Term) : TacticM (HookSpec × Option Lean.Expr) := do
  if stx.raw.isIdent then
    if let some decl := (← getLCtx).findFromUserName? stx.raw.getId then
      return (.fvar decl.fvarId, some decl.type)
    try
      let nm ← resolveGlobalConstNoOverload stx
      return (.const nm, some (← getConstInfo nm).type)
    catch _ => pure ()
  let ty? ← withoutModifyingState do
    try return some (← inferType (← withoutRecover <| Term.withoutErrToSorry <| elabTerm stx none))
    catch _ => return none
  return (.term stx, ty?)

private meta def mkHookExpr : HookSpec → TacticM Lean.Expr
  | .const nm => mkConstWithFreshMVarLevels nm
  | .fvar id => return mkFVar id
  | .term stx => elabTerm stx none

private meta def tryApplyHook (g : MVarId) (hk : HookSpec) : TacticM (Option (List MVarId)) := do
  let s ← saveState
  try
    let savedLog ← Core.getMessageLog
    Core.resetMessageLog
    let gs ← withoutRecover <| Term.withoutErrToSorry <| do g.apply (← mkHookExpr hk)
    let hasErr := (← Core.getMessageLog).hasErrors
    Core.setMessageLog savedLog
    if hasErr || (← instantiateMVars (mkMVar g)).hasSorry then
      restoreState s; return none
    return some gs
  catch _ => restoreState s; return none

private meta def tryEqRefl (ty : Lean.Expr) : MetaM (Option Lean.Expr) := do
  if !ty.isAppOfArity ``Eq 3 then return none
  let a := ty.getAppArgs
  if ← withTransparency .default <| isDefEq a[1]! a[2]! then
    return some (mkApp2 (mkConst ``Eq.refl [← getLevel a[0]!]) a[0]! a[1]!)
  return none

private meta def tryCloseOpLeaf (g : MVarId) : MetaM Bool := do
  let s ← saveState
  try
    let ty ← whnfCore (← instantiateMVars (← g.getType))
    if let some pf ← tryEqRefl ty then g.assign pf; return true
    if ← g.assumptionCore then return true
    restoreState s; return false
  catch _ => restoreState s; return false

private meta structure OpsCtx where
  hooksByHead : Std.HashMap Name (Array HookSpec)
  fallbackHooks : Array HookSpec
  hookKeys : Std.HashSet Name

private meta structure OpsState where
  exprCache : Std.HashMap (Lean.Expr × Lean.Expr) (Lean.Expr × Lean.Expr) := {}
  compCache : Std.HashMap (Lean.Expr × Lean.Expr) (Lean.Expr × Lean.Expr) := {}
  opCache : Std.HashMap (Lean.Expr × Lean.Expr) (Lean.Expr × Lean.Expr) := {}
  residuals : Array MVarId := #[]

private meta def buildOpsCtx (stxs : Array Term) : TacticM OpsCtx := do
  let mut byHead : Std.HashMap Name (Array HookSpec) := {}
  let mut fallback : Array HookSpec := #[]
  let mut keys : Std.HashSet Name := {}
  for stx in stxs do
    let (hk, ty?) ← resolveHookSpec stx
    let key? ← match ty? with
      | some ty => withoutModifyingState <| extractHookHeadTy ty
      | none => pure none
    match key? with
    | some k => keys := keys.insert k; byHead := byHead.insert k ((byHead.getD k #[]).push hk)
    | none => fallback := fallback.push hk
  return { hooksByHead := byHead, fallbackHooks := fallback, hookKeys := keys }

private meta def mkAnd2 (a pa b pb : Lean.Expr) : Lean.Expr × Lean.Expr :=
  (mkApp2 (mkConst ``And) a b, mkApp4 (mkConst ``And.intro) a b pa pb)

private meta def mkAnd3 (a pa b pb c pc : Lean.Expr) : Lean.Expr × Lean.Expr :=
  let (tBC, pBC) := mkAnd2 b pb c pc
  mkAnd2 a pa tBC pBC

mutual

private meta partial def tryHeadHooks (ctx : OpsCtx) (goalTy : Lean.Expr) (hArr : Array HookSpec) :
    StateRefT OpsState TacticM (Option (Lean.Expr × Lean.Expr)) := do
  for hStx in hArr do
    let mv ← mkFreshExprMVar goalTy
    if let some subGs ← tryApplyHook mv.mvarId! hStx then
      for sg in subGs do solveSubgoal ctx sg
      return some (goalTy, ← instantiateMVars mv)
  return none

private meta partial def splitIteOps (ctx : OpsCtx) (goalTy cond : Lean.Expr) :
    StateRefT OpsState TacticM (Lean.Expr × Lean.Expr) := do
  let mv ← mkFreshExprMVar goalTy
  let (b1, b2) ← mv.mvarId!.byCases cond
  for b in [b1, b2] do
    let gs ← b.mvarId.withContext do
      let id := mkIdent (← b.fvarId.getUserName)
      Tactic.run b.mvarId (evalTactic (← `(tactic| simp only [$id:term, ↓reduceIte, ↓reduceDIte])))
    for sg in gs do
      let saved ← get
      let ((), stSub) ← (solveSubgoal ctx sg).run { residuals := #[] }
      set { saved with residuals := saved.residuals ++ stSub.residuals }
  return (goalTy, ← instantiateMVars mv)

private meta partial def fallbackOps (ctx : OpsCtx) (goalTy : Lean.Expr) :
    StateRefT OpsState TacticM (Lean.Expr × Lean.Expr) := do
  let mv ← mkFreshExprMVar goalTy
  let g := mv.mvarId!
  if ← g.assumptionCore then return (goalTy, ← instantiateMVars mv)
  for hStx in ctx.fallbackHooks do
    if let some subGs ← tryApplyHook g hStx then
      for sg in subGs do solveSubgoal ctx sg
      return (goalTy, ← instantiateMVars mv)
  modify fun st => { st with residuals := st.residuals.push g }
  return (goalTy, mv)

private meta partial def buildOpLeaf (ctx : OpsCtx) (P o : Lean.Expr) :
    StateRefT OpsState TacticM (Lean.Expr × Lean.Expr) := do
  let key := (P, o)
  if let some hit := (← get).opCache[key]? then return hit
  let ty := P.beta #[o]
  let tyW ← whnfCore ty
  let cache (pf : Lean.Expr) := do
    let res := (ty, pf)
    modify fun st => { st with opCache := st.opCache.insert key res }
    return res
  if tyW.isConstOf ``True then return ← cache (mkConst ``True.intro)
  if let some pf ← tryEqRefl tyW then return ← cache pf
  let mv ← mkFreshExprMVar ty
  if ← mv.mvarId!.assumptionCore then return ← cache (← instantiateMVars mv)
  for hStx in ctx.fallbackHooks do
    if let some subGs ← tryApplyHook mv.mvarId! hStx then
      for sg in subGs do solveSubgoal ctx sg
      return (ty, ← instantiateMVars mv)
  modify fun st => { st with residuals := st.residuals.push mv.mvarId! }
  return (ty, mv)

private meta partial def buildExprOps (ctx : OpsCtx) (P eRaw : Lean.Expr) :
    StateRefT OpsState TacticM (Lean.Expr × Lean.Expr) := do
  let key := (P, eRaw)
  if let some hit := (← get).exprCache[key]? then return hit
  let e ← reduceToDslHead ctx.hookKeys eRaw
  let res ← match e.getAppFn with
    | .const hName _ => do
      let hooked? ← match ctx.hooksByHead[hName]? with
        | some hArr => tryHeadHooks ctx (← mkAppM ``ExprOps #[P, e]) hArr
        | none => pure none
      match hooked? with
      | some r => pure r
      | none => buildExprOpsCore ctx P e hName
    | _ => fallbackOps ctx (← mkAppM ``ExprOps #[P, e])
  modify fun st => { st with exprCache := st.exprCache.insert key res }
  return res

private meta partial def buildExprOpsCore (ctx : OpsCtx) (P e : Lean.Expr) (hName : Name) :
    StateRefT OpsState TacticM (Lean.Expr × Lean.Expr) := do
  let a := e.getAppArgs; let n := a.size
  if exprLeafCtors.contains hName then return (mkConst ``True, mkConst ``True.intro)
  if hName == `ReductionDsl.Expr.op && n ≥ 2 then
    let (tO, pO) ← buildOpLeaf ctx P a[n - 2]!
    let (tA, pA) ← buildExprOps ctx P a[n - 1]!
    return mkAnd2 tO pO tA pA
  if exprUnaryCtors.contains hName && n ≥ 1 then return ← buildExprOps ctx P a[n - 1]!
  if exprBinaryCtors.contains hName && n ≥ 2 then
    let (tA, pA) ← buildExprOps ctx P a[n - 2]!
    let (tB, pB) ← buildExprOps ctx P a[n - 1]!
    return mkAnd2 tA pA tB pB
  if exprTernaryCtors.contains hName && n ≥ 3 then
    let (tA, pA) ← buildExprOps ctx P a[n - 3]!
    let (tB, pB) ← buildExprOps ctx P a[n - 2]!
    let (tC, pC) ← buildExprOps ctx P a[n - 1]!
    return mkAnd3 tA pA tB pB tC pC
  if hName == `ReductionDsl.Expr.renameM && n ≥ 3 then
    let (_, pfI) ← buildExprOps ctx P a[n - 1]!
    return (← mkAppM ``ExprOps #[P, e], ← mkAppM ``exprOps_renameM_auto #[P, a[n - 3]!, a[n - 1]!, pfI])
  if (hName == `ite || hName == `dite) && n ≥ 5 then
    return ← splitIteOps ctx (← mkAppM ``ExprOps #[P, e]) a[1]!
  fallbackOps ctx (← mkAppM ``ExprOps #[P, e])

private meta partial def buildCompOps (ctx : OpsCtx) (P cRaw : Lean.Expr) :
    StateRefT OpsState TacticM (Lean.Expr × Lean.Expr) := do
  let key := (P, cRaw)
  if let some hit := (← get).compCache[key]? then return hit
  let c ← reduceToDslHead ctx.hookKeys cRaw
  let res ← match c.getAppFn with
    | .const hName _ => do
      let hooked? ← match ctx.hooksByHead[hName]? with
        | some hArr => tryHeadHooks ctx (← mkAppM ``CompOps #[P, c]) hArr
        | none => pure none
      match hooked? with
      | some r => pure r
      | none => buildCompOpsCore ctx P c hName
    | _ => fallbackOps ctx (← mkAppM ``CompOps #[P, c])
  modify fun st => { st with compCache := st.compCache.insert key res }
  return res

private meta partial def buildCompOpsCore (ctx : OpsCtx) (P c : Lean.Expr) (hName : Name) :
    StateRefT OpsState TacticM (Lean.Expr × Lean.Expr) := do
  let a := c.getAppArgs; let n := a.size
  if hName == `ReductionDsl.Comp.ret || hName == `ReductionDsl.Comp.sample ||
     hName == `ReductionDsl.Comp.query then return ← buildExprOps ctx P a[n - 1]!
  if hName == `ReductionDsl.Comp.bind then
    let (t1, p1) ← buildCompOps ctx P a[n - 2]!; let (t2, p2) ← buildCompOps ctx P a[n - 1]!
    return mkAnd2 t1 p1 t2 p2
  if compLoopCtors.contains hName then
    let (t1, p1) ← buildExprOps ctx P a[n - 2]!; let (t2, p2) ← buildCompOps ctx P a[n - 1]!
    return mkAnd2 t1 p1 t2 p2
  if compBranchCtors.contains hName then
    let (tB, pB) ← buildExprOps ctx P a[n - 3]!
    let (tC, pC) ← buildCompOps ctx P a[n - 2]!; let (tD, pD) ← buildCompOps ctx P a[n - 1]!
    return mkAnd3 tB pB tC pC tD pD
  if hName == `ReductionDsl.Comp.consumeFirstM then
    let (tL, pL) ← buildExprOps ctx P a[n - 3]!
    let (tP, pP) ← buildCompOps ctx P a[n - 2]!; let (tM, pM) ← buildExprOps ctx P a[n - 1]!
    return mkAnd3 tL pL tP pP tM pM
  if hName == `ReductionDsl.Comp.foldM then
    let (tL, pL) ← buildExprOps ctx P a[n - 3]!
    let (tZ, pZ) ← buildExprOps ctx P a[n - 2]!; let (tF, pF) ← buildCompOps ctx P a[n - 1]!
    return mkAnd3 tL pL tZ pZ tF pF
  if hName == `ReductionDsl.Comp.renameM && n ≥ 3 then
    let (_, pfI) ← buildCompOps ctx P a[n - 1]!
    return (← mkAppM ``CompOps #[P, c], ← mkAppM ``compOps_renameM_auto #[P, a[n - 3]!, a[n - 1]!, pfI])
  if (hName == `ite || hName == `dite) && n ≥ 5 then
    return ← splitIteOps ctx (← mkAppM ``CompOps #[P, c]) a[1]!
  fallbackOps ctx (← mkAppM ``CompOps #[P, c])

private meta partial def solveSubgoal (ctx : OpsCtx) (g : MVarId) :
    StateRefT OpsState TacticM Unit := g.withContext do
  let ty ← whnfCore (← instantiateMVars (← g.getType))
  let fn := ty.getAppFn; let args := ty.getAppArgs
  if (fn.isConstOf ``RedOps && args.size ≥ 11) || (fn.isConstOf ``And && args.size == 2) then
    for sub in ← g.apply (mkConst ``And.intro) do solveSubgoal ctx sub
    return
  if fn.isConstOf ``True then g.assign (mkConst ``True.intro); return
  if fn.isConstOf ``ExprOps && args.size ≥ 6 then
    g.assign (← buildExprOps ctx args[2]! args[5]!).2; return
  if fn.isConstOf ``CompOps && args.size ≥ 9 then
    g.assign (← buildCompOps ctx args[5]! args[8]!).2; return
  if ← tryCloseOpLeaf g then return
  for hStx in ctx.fallbackHooks do
    if let some subGs ← tryApplyHook g hStx then
      for sg in subGs do solveSubgoal ctx sg
      return
  modify fun st => { st with residuals := st.residuals.push g }

end

private meta def runAutoOps (stxs : Array Term) : TacticM Unit := do
  let g ← getMainGoal
  let rem ← g.withContext do
    let ((), st) ← (solveSubgoal (← buildOpsCtx stxs) g).run {}
    return st.residuals.toList
  replaceMainGoal rem

syntax "auto_ops" : tactic
syntax "auto_ops" "[" term,* "]" : tactic

elab_rules : tactic
  | `(tactic| auto_ops) => runAutoOps #[]
  | `(tactic| auto_ops [$hs,*]) => runAutoOps hs.getElems

end AutoOpsTactic

/-! ## §3. `auto_op_count` Meta-Tactic (`exprOpCount` / `compOpSampCount`) -/

section AutoOpCountTactic

open Lean Meta Elab Tactic

private meta partial def evalNatLit? (e : Lean.Expr) : MetaM (Option Nat) := do
  let e ← whnf e
  if let some n := e.rawNatLit? then return some n
  if e.isConstOf ``Nat.zero then return some 0
  if e.isAppOfArity ``Nat.succ 1 then return (← evalNatLit? e.appArg!).map (· + 1)
  return none

private meta def evalBoolDefEq? (e : Lean.Expr) : MetaM (Option Bool) := do
  if ← withTransparency .default <| isDefEq e (mkConst ``Bool.false) then return some false
  if ← withTransparency .default <| isDefEq e (mkConst ``Bool.true) then return some true
  return none

private meta structure CountState where
  exprCache : Std.HashMap (Lean.Expr × Lean.Expr) (Nat × Lean.Expr) := {}
  compCache : Std.HashMap (Lean.Expr × Lean.Expr × Lean.Expr) (Nat × Lean.Expr) := {}
  steps : Nat := 0
  firstFail : Option String := none

private meta def tryProveBoolFalse (fallbackHooks : Array HookSpec) (e : Lean.Expr) :
    TacticM (Option Lean.Expr) := do
  match ← evalBoolDefEq? e with
  | some false => return some (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.false))
  | some true => return none
  | none =>
    let ty ← mkEq e (mkConst ``Bool.false)
    let mv ← mkFreshExprMVar ty
    if ← mv.mvarId!.assumptionCore then return some (← instantiateMVars mv)
    for hk in fallbackHooks do
      let mv' ← mkFreshExprMVar ty
      if let some [] ← tryApplyHook mv'.mvarId! hk then return some (← instantiateMVars mv')
    return none

private meta partial def argsHeadsCompatible (pat actual : Lean.Expr) : MetaM Bool := do
  let pat ← whnfCore pat
  if pat.getAppFn.isMVar then return true
  let actual ← whnfCore actual
  match pat.getAppFn, actual.getAppFn with
  | .const pn _, .const an _ =>
    if pn != an then return false
    let pA := pat.getAppArgs; let aA := actual.getAppArgs
    if pA.size != aA.size then return false
    for i in [:pA.size] do
      let ptyFn := (← whnfR (← inferType pA[i]!)).getAppFn
      if ptyFn.isConstOf `ReductionDsl.Expr || ptyFn.isConstOf `ReductionDsl.Comp then
        if !(← argsHeadsCompatible pA[i]! aA[i]!) then return false
    return true
  | _, _ => return true

private meta def mkBoolTrueRefl : Lean.Expr :=
  mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)

private meta def mkEqReflFor (e : Lean.Expr) : MetaM Lean.Expr := do
  let ty ← inferType e
  return mkApp2 (mkConst ``Eq.refl [← getLevel ty]) ty e

private meta def wrapExprCount (tbl eRaw e : Lean.Expr) (k : Nat) (pf : Lean.Expr) :
    MetaM Lean.Expr := do
  let lhs ← mkAppM ``exprOpCount #[tbl, e]
  let heq := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) lhs
  let pf1 ← mkAppOptM ``count_norm_lhs #[some lhs, none, some (mkNatLit k), some pf, some heq]
  if eRaw == e then return pf1
  mkAppOptM ``count_expr_congr #[none, none, none, none, some tbl, none, none,
    some eRaw, some e, some (mkNatLit k), some pf1, some (← mkEqReflFor eRaw)]

private meta def wrapCompCount (tbl stbl cRaw c : Lean.Expr) (k : Nat) (pf : Lean.Expr) :
    MetaM Lean.Expr := do
  let lhs ← mkAppM ``compOpSampCount #[tbl, stbl, c]
  let heq := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Nat) lhs
  let pf1 ← mkAppOptM ``count_norm_lhs #[some lhs, none, some (mkNatLit k), some pf, some heq]
  if cRaw == c then return pf1
  mkAppOptM ``count_comp_congr #[none, none, none, none, none, none, none,
    some tbl, some stbl, none, none, some cRaw, some c, some (mkNatLit k), some pf1,
    some (← mkEqReflFor cRaw)]

private meta def recordFail (msg : String) : StateRefT CountState TacticM Unit := do
  if (← get).firstFail.isNone then modify fun st => { st with firstFail := some msg }

private meta def mkBinCount (thm : Name) (k : Nat) (pfa pfb : Lean.Expr) : MetaM (Nat × Lean.Expr) :=
  return (k, ← mkAppOptM thm #[none, none, none, none, some (mkNatLit k),
    some pfa, some pfb, some mkBoolTrueRefl])

private meta def mkBranchCount (kc ka kb : Nat) (pfc pfa pfb : Lean.Expr) :
    MetaM (Nat × Lean.Expr) := do
  let k := kc + max ka kb
  return (k, ← mkAppOptM ``count_branch_k #[none, none, none, none, none, none, some (mkNatLit k),
    some pfc, some pfa, some pfb, some mkBoolTrueRefl, some mkBoolTrueRefl])

private meta def mkLoopCount (K : Lean.Expr) (kl kp : Nat) (pfl pfp : Lean.Expr)
    (failMsg? : Option (MetaM String)) : StateRefT CountState TacticM (Option (Nat × Lean.Expr)) := do
  if kp == 0 then
    return some (kl, ← mkAppOptM ``count_loop0_le #[none, none, some K, none, some pfl, some pfp])
  if let some kVal ← evalNatLit? K then
    let k := kl + kVal * kp
    return some (k, ← mkAppOptM ``count_loopK_k #[none, none, some K, none, none, some (mkNatLit k),
      some pfl, some pfp, some mkBoolTrueRefl])
  if let some mkMsg := failMsg? then recordFail (← mkMsg)
  return none

private meta def mkFoldCount (K : Lean.Expr) (kl kz kf : Nat) (pfl pfz pff : Lean.Expr)
    (failMsg? : Option (MetaM String)) : StateRefT CountState TacticM (Option (Nat × Lean.Expr)) := do
  if kf == 0 then
    let k := kl + kz
    return some (k, ← mkAppOptM ``count_fold0_k #[none, none, none, some K, none, none,
      some (mkNatLit k), some pfl, some pfz, some pff, some mkBoolTrueRefl])
  if let some kVal ← evalNatLit? K then
    let k := kl + kz + kVal * kf
    return some (k, ← mkAppOptM ``count_foldK_k #[none, none, none, some K, none, none, none,
      some (mkNatLit k), some pfl, some pfz, some pff, some mkBoolTrueRefl])
  if let some mkMsg := failMsg? then recordFail (← mkMsg)
  return none

private meta def solveHookMVars (mvs : Array Lean.Expr) (bis : Array BinderInfo) : MetaM Bool := do
  for i in [:mvs.size] do
    let mv := mvs[i]!
    if !(← mv.mvarId!.isAssigned) then
      if bis[i]! == .instImplicit then
        let .some inst ← trySynthInstance (← instantiateMVars (← mv.mvarId!.getType)) | return false
        mv.mvarId!.assign inst
      else if !(← mv.mvarId!.assumptionCore) then
        let some pf ← tryEqRefl (← instantiateMVars (← mv.mvarId!.getType)) | return false
        mv.mvarId!.assign pf
  return true

mutual

private meta partial def tryCountHooks (ctx : OpsCtx) (lhs dsl : Lean.Expr) (dslIdx : Nat)
    (hArr : Array HookSpec) : StateRefT CountState TacticM (Option (Nat × Lean.Expr)) := do
  for hk in hArr do
    let stSaved ← (saveState : TacticM _)
    let res? ← try
      let hVal ← withoutRecover <| Term.withoutErrToSorry <| mkHookExpr hk
      let (mvs, bis, body) ← forallMetaTelescopeReducing (← inferType hVal)
      let bodyW ← whnfR body
      let parsed? : Option (Bool × Lean.Expr × Lean.Expr) :=
        if bodyW.isAppOfArity ``LE.le 4 then
          let a := bodyW.getAppArgs; some (false, a[2]!, a[3]!)
        else if bodyW.isAppOfArity ``Eq 3 then
          let a := bodyW.getAppArgs; some (true, a[1]!, a[2]!)
        else none
      let some (isEq, pLhs, pRhs) := parsed? | pure none
      let pDsl := if pLhs.getAppArgs.size > dslIdx then pLhs.getAppArgs[dslIdx]! else pLhs
      if !(← argsHeadsCompatible pDsl dsl) then pure none
      else if !(← isDefEq pLhs lhs) then pure none
      else if !(← solveHookMVars mvs bis) then pure none
      else
        let rhs ← instantiateMVars pRhs
        let pfRaw ← instantiateMVars (mkAppN hVal mvs)
        let pfHook ← if isEq then mkAppM ``Nat.le_of_eq #[pfRaw] else pure pfRaw
        if let some k := rhs.rawNatLit? then pure (some (k, pfHook))
        else if let some (k, pfRhs) ← evalCountRhs ctx rhs then
          pure (some (k, ← mkAppM ``Nat.le_trans #[pfHook, pfRhs]))
        else pure none
    catch _ => pure none
    (restoreState stSaved : TacticM Unit)
    if let some res := res? then return some res
  return none

private meta partial def evalCountRhs (ctx : OpsCtx) (rhsRaw : Lean.Expr) :
    StateRefT CountState TacticM (Option (Nat × Lean.Expr)) := do
  let rhs ← instantiateMVars rhsRaw
  if let some k := rhs.rawNatLit? then return some (k, mkApp (mkConst ``Nat.le_refl) (mkNatLit k))
  let fn := rhs.getAppFn; let args := rhs.getAppArgs
  let bin? : Option (Bool × Lean.Expr × Lean.Expr) :=
    if fn.isConstOf ``HAdd.hAdd && args.size ≥ 6 then some (true, args[4]!, args[5]!)
    else if fn.isConstOf ``Nat.add && args.size == 2 then some (true, args[0]!, args[1]!)
    else if fn.isConstOf ``HMul.hMul && args.size ≥ 6 then some (false, args[4]!, args[5]!)
    else if fn.isConstOf ``Nat.mul && args.size == 2 then some (false, args[0]!, args[1]!)
    else none
  if let some (isAdd, a, b) := bin? then
    let some (ka, pfa) ← evalCountRhs ctx a | return none
    let some (kb, pfb) ← evalCountRhs ctx b | return none
    return some (← if isAdd then mkBinCount ``count_add_k (ka + kb) pfa pfb
      else mkBinCount ``count_mul_k (ka * kb) pfa pfb)
  if fn.isConstOf ``Max.max && args.size ≥ 4 then
    let some (ka, pfa) ← evalCountRhs ctx args[2]! | return none
    let some (kb, pfb) ← evalCountRhs ctx args[3]! | return none
    let k := max ka kb
    return some (k, ← mkAppOptM ``count_max_k #[none, none, none, none, some (mkNatLit k),
      some pfa, some pfb, some mkBoolTrueRefl, some mkBoolTrueRefl])
  if fn.isConstOf ``exprOpCount && args.size ≥ 8 then
    return ← synthExprCount ctx args[4]! args[7]!
  if fn.isConstOf ``compOpSampCount && args.size ≥ 12 then
    return ← synthCompCount ctx args[7]! args[8]! args[11]!
  let rhsW ← whnfR rhs
  if rhsW != rhs then return ← evalCountRhs ctx rhsW
  if let some k ← evalNatLit? rhs then
    return some (k, ← mkAppOptM ``count_norm_rhs #[some rhs, some rhs, some (mkNatLit k),
      some (mkApp (mkConst ``Nat.le_refl) rhs), some mkBoolTrueRefl])
  return none

private meta partial def synthExprCount (ctx : OpsCtx) (tbl eRaw : Lean.Expr) :
    StateRefT CountState TacticM (Option (Nat × Lean.Expr)) := do
  if (← get).firstFail.isSome then return none
  let key := (tbl, eRaw)
  if let some hit := (← get).exprCache[key]? then return some hit
  if (← get).steps > 4000 then recordFail "STEP_LIMIT_EXPR"; return none
  modify fun st => { st with steps := st.steps + 1 }
  let e ← reduceToDslHead ctx.hookKeys eRaw
  let some (k, pf) ← synthExprCountUncached ctx tbl e | return none
  let hit := (k, ← wrapExprCount tbl eRaw e k pf)
  modify fun st => { st with exprCache := st.exprCache.insert key hit }
  return some hit

private meta partial def synthExprCountUncached (ctx : OpsCtx) (tbl e : Lean.Expr) :
    StateRefT CountState TacticM (Option (Nat × Lean.Expr)) := do
  if let .const hName _ := e.getAppFn then
    if let some hArr := ctx.hooksByHead[hName]? then
      if let some res ← tryCountHooks ctx (← mkAppM ``exprOpCount #[tbl, e]) e 7 hArr then
        return some res
    let a := e.getAppArgs; let n := a.size
    if hName == `ReductionDsl.Expr.renameM && n ≥ 3 then
      if let some (k, pf) ← synthExprCount ctx tbl a[n - 1]! then
        return some (k, ← mkAppM ``count_renameM_expr_le #[tbl, a[n - 3]!, a[n - 1]!, pf])
    if exprLeafCtors.contains hName then
      return some (0, mkApp (mkConst ``Nat.le_refl) (mkNatLit 0))
    if hName == `ReductionDsl.Expr.op && n ≥ 2 then
      let some (ka, pfa) ← synthExprCount ctx tbl a[n - 1]! | return none
      let isSomeE ← mkAppM ``Option.isSome #[mkApp tbl a[n - 2]!]
      if let some hb ← tryProveBoolFalse ctx.fallbackHooks isSomeE then
        return some (ka, ← mkAppM ``count_op0_le #[hb, pfa])
      let k := 1 + ka
      return some (k, ← mkAppOptM ``count_op1_k #[some isSomeE, none, none, some (mkNatLit k),
        some pfa, some mkBoolTrueRefl])
    if exprUnaryCtors.contains hName then return ← synthExprCount ctx tbl a[n - 1]!
    if exprAddBinCtors.contains hName then
      let some (ka, pfa) ← synthExprCount ctx tbl a[n - 2]! | return none
      let some (kb, pfb) ← synthExprCount ctx tbl a[n - 1]! | return none
      return some (← mkBinCount ``count_add_k (ka + kb) pfa pfb)
    if exprBranchCtors.contains hName then
      let some (kc, pfc) ← synthExprCount ctx tbl a[n - 3]! | return none
      let some (ka, pfa) ← synthExprCount ctx tbl a[n - 2]! | return none
      let some (kb, pfb) ← synthExprCount ctx tbl a[n - 1]! | return none
      return some (← mkBranchCount kc ka kb pfc pfa pfb)
    if hName == `ReductionDsl.Expr.tset then
      let some (kc, pfc) ← synthExprCount ctx tbl a[n - 3]! | return none
      let some (ka, pfa) ← synthExprCount ctx tbl a[n - 2]! | return none
      let some (kb, pfb) ← synthExprCount ctx tbl a[n - 1]! | return none
      let k := kc + ka + kb
      return some (k, ← mkAppOptM ``count_add3_k #[none, none, none, none, none, none,
        some (mkNatLit k), some pfc, some pfa, some pfb, some mkBoolTrueRefl])
    if exprLoopCtors.contains hName then
      let K := a[n - 3]!
      let some (kl, pfl) ← synthExprCount ctx tbl a[n - 2]! | return none
      let some (kp, pfp) ← synthExprCount ctx tbl a[n - 1]! | return none
      return ← mkLoopCount K kl kp pfl pfp (some do return s!"exprLoop({hName}, kp={kp}, K={← ppExpr K})")
    if hName == `ReductionDsl.Expr.foldrB then
      let K := a[n - 4]!
      let some (kl, pfl) ← synthExprCount ctx tbl a[n - 3]! | return none
      let some (kz, pfz) ← synthExprCount ctx tbl a[n - 2]! | return none
      let some (kf, pff) ← synthExprCount ctx tbl a[n - 1]! | return none
      return ← mkFoldCount K kl kz kf pfl pfz pff (some do return s!"exprFoldrB(kf={kf}, K={← ppExpr K})")
    if ctx.hookKeys.contains hName then
      if (← get).firstFail.isSome then return none
      if let some e' ← unfoldDefinition? e then
        if e' != e then
          if let some (k, pf) ← synthExprCount ctx tbl e' then
            return some (k, ← mkAppOptM ``count_expr_congr #[none, none, none, none, some tbl,
              none, none, some e, some e', some (mkNatLit k), some pf, some (← mkEqReflFor e)])
          return none
  let argHint ← if e.getAppArgs.isEmpty then pure "" else
    pure s!" arg={← ppExpr e.getAppArgs.back!.getAppFn}"
  recordFail s!"exprUnknown({← ppExpr e.getAppFn}{argHint})"
  return none

private meta partial def synthCompCount (ctx : OpsCtx) (tbl stbl cRaw : Lean.Expr) :
    StateRefT CountState TacticM (Option (Nat × Lean.Expr)) := do
  if (← get).firstFail.isSome then return none
  let key := (tbl, stbl, cRaw)
  if let some hit := (← get).compCache[key]? then return some hit
  if (← get).steps > 4000 then recordFail "STEP_LIMIT_COMP"; return none
  modify fun st => { st with steps := st.steps + 1 }
  let c ← reduceToDslHead ctx.hookKeys cRaw
  let some (k, pf) ← synthCompCountUncached ctx tbl stbl c | return none
  let hit := (k, ← wrapCompCount tbl stbl cRaw c k pf)
  modify fun st => { st with compCache := st.compCache.insert key hit }
  return some hit

private meta partial def synthCompCountUncached (ctx : OpsCtx) (tbl stbl c : Lean.Expr) :
    StateRefT CountState TacticM (Option (Nat × Lean.Expr)) := do
  if let .const hName _ := c.getAppFn then
    if let some hArr := ctx.hooksByHead[hName]? then
      if let some res ← tryCountHooks ctx (← mkAppM ``compOpSampCount #[tbl, stbl, c]) c 11 hArr then
        return some res
    let a := c.getAppArgs; let n := a.size
    if hName == `ReductionDsl.Comp.renameM && n ≥ 3 then
      if let some (k, pf) ← synthCompCount ctx tbl stbl a[n - 1]! then
        return some (k, ← mkAppM ``count_renameM_comp_le #[tbl, stbl, a[n - 3]!, a[n - 1]!, pf])
    if hName == `ReductionDsl.Comp.ret || hName == `ReductionDsl.Comp.query then
      return ← synthExprCount ctx tbl a[n - 1]!
    if hName == `ReductionDsl.Comp.sample then
      let some (ke, pfe) ← synthExprCount ctx tbl a[n - 1]! | return none
      let isSomeS ← mkAppM ``Option.isSome #[mkApp stbl a[n - 2]!]
      if let some hb ← tryProveBoolFalse ctx.fallbackHooks isSomeS then
        return some (ke, ← mkAppM ``count_samp0_le #[hb, pfe])
      let k := ke + 1
      return some (k, ← mkAppOptM ``count_samp1_k #[some isSomeS, none, none, some (mkNatLit k),
        some pfe, some mkBoolTrueRefl])
    if hName == `ReductionDsl.Comp.bind then
      let some (k1, pf1) ← synthCompCount ctx tbl stbl a[n - 2]! | return none
      let some (k2, pf2) ← synthCompCount ctx tbl stbl a[n - 1]! | return none
      return some (← mkBinCount ``count_add_k (k1 + k2) pf1 pf2)
    if compBranchCtors.contains hName then
      let some (kb, pfb) ← synthExprCount ctx tbl a[n - 3]! | return none
      let some (k1, pf1) ← synthCompCount ctx tbl stbl a[n - 2]! | return none
      let some (k2, pf2) ← synthCompCount ctx tbl stbl a[n - 1]! | return none
      return some (← mkBranchCount kb k1 k2 pfb pf1 pf2)
    if compLoopCtors.contains hName then
      let some (ke, pfe) ← synthExprCount ctx tbl a[n - 2]! | return none
      let some (kb, pfb) ← synthCompCount ctx tbl stbl a[n - 1]! | return none
      return ← mkLoopCount a[n - 3]! ke kb pfe pfb none
    if hName == `ReductionDsl.Comp.consumeFirstM then
      let some (kl, pfl) ← synthExprCount ctx tbl a[n - 3]! | return none
      let some (kp, pfp) ← synthCompCount ctx tbl stbl a[n - 2]! | return none
      let some (km, pfm) ← synthExprCount ctx tbl a[n - 1]! | return none
      let (kBody, pfBody) ← mkBinCount ``count_add_k (kp + km) pfp pfm
      return ← mkLoopCount a[n - 4]! kl kBody pfl pfBody none
    if hName == `ReductionDsl.Comp.foldM then
      let some (kl, pfl) ← synthExprCount ctx tbl a[n - 3]! | return none
      let some (kz, pfz) ← synthExprCount ctx tbl a[n - 2]! | return none
      let some (kf, pff) ← synthCompCount ctx tbl stbl a[n - 1]! | return none
      return ← mkFoldCount a[n - 4]! kl kz kf pfl pfz pff none
    if ctx.hookKeys.contains hName then
      if (← get).firstFail.isSome then return none
      if let some c' ← unfoldDefinition? c then
        if c' != c then
          if let some (k, pf) ← synthCompCount ctx tbl stbl c' then
            return some (k, ← mkAppOptM ``count_comp_congr #[none, none, none, none, none, none,
              none, some tbl, some stbl, none, none, some c, some c', some (mkNatLit k), some pf,
              some (← mkEqReflFor c)])
          return none
  let argHint ← if c.getAppArgs.isEmpty then pure "" else
    pure s!" arg={← ppExpr c.getAppArgs.back!.getAppFn}"
  recordFail s!"compUnknown({← ppExpr c.getAppFn}{argHint})"
  return none

end

private meta def runAutoOpCount (stxs : Array Term) : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let ctx ← buildOpsCtx stxs
    let tyW ← whnfR (← instantiateMVars (← g.getType))
    let (isEqZero, lhs, rhs) ←
      if tyW.isAppOfArity ``LE.le 4 then let a := tyW.getAppArgs; pure (false, a[2]!, a[3]!)
      else if tyW.isAppOfArity ``Eq 3 then let a := tyW.getAppArgs; pure (true, a[1]!, a[2]!)
      else throwError "auto_op_count: expected `exprOpCount ... ≤ B` or `compOpSampCount ... ≤ B`"
    let lfn := lhs.getAppFn; let largs := lhs.getAppArgs
    let (res?, st) ← (do
      if lfn.isConstOf ``exprOpCount && largs.size ≥ 8 then
        synthExprCount ctx largs[4]! largs[7]!
      else if lfn.isConstOf ``compOpSampCount && largs.size ≥ 12 then
        synthCompCount ctx largs[7]! largs[8]! largs[11]!
      else throwError "auto_op_count: LHS must be `exprOpCount` or `compOpSampCount`").run {}
    let some (k, pf) := res?
      | throwError "auto_op_count: failed (steps={st.steps}, firstFail={st.firstFail}, expr={st.exprCache.size}, comp={st.compCache.size})"
    if isEqZero then
      if k != 0 then throwError s!"auto_op_count: synthesized bound {k}, expected 0"
      g.assign (← mkAppM ``count_eq_zero_of_le_zero #[pf])
    else
      let gRem ← mkFreshExprMVar (mkAppN (mkConst ``LE.le [0])
        #[mkConst ``Nat, mkConst ``instLENat, mkNatLit k, rhs])
      g.assign (← mkAppM ``Nat.le_trans #[pf, gRem])
      replaceMainGoal [gRem.mvarId!]
      evalTactic (← `(tactic| try omega))

syntax "auto_op_count" : tactic
syntax "auto_op_count" "[" term,* "]" : tactic

elab_rules : tactic
  | `(tactic| auto_op_count) => runAutoOpCount #[]
  | `(tactic| auto_op_count [$hs,*]) => runAutoOpCount hs.getElems

end AutoOpCountTactic

end Computational.Proofs.WordRAM.Session.AutoSessRestOps
