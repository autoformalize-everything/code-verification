/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.ReductionDsl.AtomicOps
public import Computational.Proofs.IntermediateSpecs.ReductionDsl.TargetCodecs
public import Computational.Proofs.LegacySpec.Game.StatementBinaryHarnessCore  -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Session.ACD19.Ratchet.LibsignalBound  -- proof-setup: allow-public-import
public import Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.BinaryHarnessCostedRedsV1 -- proof-setup: allow-public-import
public import Computational.Proofs.LibsignalCli.CliPqAdapterDefs

/-!
# Covariant `ReductionDsl` Homomorphism Definitions into `AtomicOps`

Defines covariant `ReductionDsl` homomorphisms (`OpsHom`, `IfaceHom`, `GameCodecHom`) that lift
expressions, computations, and 1- or 2-stage costed reductions across signature and operation-table
extensions while preserving step costs, query counts, and evaluation semantics, and instantiates
them from `e2eSig` to `atomicSig`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.E2E.Dsl.AtomicLiftDefs

open OracleSpec OracleComp
open _root_.ReductionDsl (Sig Ty Var Env Ops Iface GameCodec Expr Comp Mid
  iterM findML anyML mapML consumeFirstML foldML handlerImpl runFuel
  CostedReduction TwoStageCostedReduction AtomicSort AtomicBaseUnif AtomicPureOp AtomicCurveCheckOp
  atomicSig atomicBaseSamplers atomicPureOps atomicAdapterOps atomicE2EOps)
open CryptoGames.LibsignalSession (Crypto PublicKey GhostState)
open CryptoVerification.LibsignalSession (GRedCostByKind GRed2CostByKind)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes BinState BHDRCtlQuery bhCtlUnStart bhTargetGameSpec
  e2eTargetGameCodec e2eBhAdapterIface e2eBhAdapterCodec)
open CryptoVerification.E2E.Costed (E2ESort E2EUnifBase E2EPureOp e2eSig e2eSamplers e2ePureOps
  e2eCurveCheckOps e2eAdapterOps e2eOps)

section Homomorphism

section SortMap

variable {S₁ S₂ : Sig} (f : S₁.Base → S₂.Base)

@[expose, reducible] def mapTy : Ty S₁ → Ty S₂
  | .base b => .base (f b)
  | .unit => .unit | .bool => .bool | .nat => .nat
  | .opt t => .opt (mapTy t)
  | .prod t u => .prod (mapTy t) (mapTy u)
  | .sum t u => .sum (mapTy t) (mapTy u)
  | .list t => .list (mapTy t)
  | .tbl t => .tbl (mapTy t)

@[expose] def toVal (toDen : (b : S₁.Base) → S₁.den b → S₂.den (f b)) :
    (t : Ty S₁) → t.denote → (mapTy f t).denote
  | .base b, x => toDen b x
  | .unit, x | .bool, x | .nat, x => x
  | .opt t, x => x.map (toVal toDen t)
  | .prod t u, x => (toVal toDen t x.1, toVal toDen u x.2)
  | .sum t u, x => Sum.map (toVal toDen t) (toVal toDen u) x
  | .list t, x => x.map (toVal toDen t)
  | .tbl t, m => fun i => toVal toDen t (m i)

@[expose] def mapVar : {Γ : List (Ty S₁)} → {t : Ty S₁} → Var Γ t → Var (Γ.map (mapTy f)) (mapTy f t)
  | _, _, .zero => .zero
  | _, _, .succ v => .succ (mapVar v)

@[expose] def mapEnv (toDen : (b : S₁.Base) → S₁.den b → S₂.den (f b)) :
    {Γ : List (Ty S₁)} → Env Γ → Env (Γ.map (mapTy f))
  | _, .nil => .nil
  | _, .cons x ρ => .cons (toVal f toDen _ x) (mapEnv toDen ρ)

theorem get_mapEnv (toDen : (b : S₁.Base) → S₁.den b → S₂.den (f b))
    {Γ : List (Ty S₁)} {t : Ty S₁} (ρ : Env Γ) (v : Var Γ t) :
    (mapEnv f toDen ρ).get (mapVar f v) = toVal f toDen t (ρ.get v) := by
  induction v with
  | zero => cases ρ; rfl
  | succ _ ih => cases ρ with | cons _ ρ => exact ih ρ

end SortMap

section Casts

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

@[expose] def castDen {t₁ t₂ : Ty S} (h : t₁ = t₂) (x : t₁.denote) : t₂.denote := h ▸ x

@[simp] theorem castDen_self {t : Ty S} (h : t = t) (x : t.denote) : castDen h x = x := by
  cases Subsingleton.elim h rfl; rfl

@[simp] theorem castDen_symm_castDen {t₁ t₂ : Ty S} (h : t₁ = t₂) (x : t₁.denote) :
    castDen h.symm (castDen h x) = x := by cases h; rfl

@[expose] def castExpr {Γ : List (Ty S)} {t₁ t₂ : Ty S} (h : t₁ = t₂) (e : Expr O Γ t₁) :
    Expr O Γ t₂ := h ▸ e

@[simp] theorem castExpr_cost {Γ : List (Ty S)} {t₁ t₂ : Ty S} (h : t₁ = t₂) (e : Expr O Γ t₁) :
    (castExpr h e).cost = e.cost := by cases h; rfl

@[simp] theorem castExpr_size {Γ : List (Ty S)} {t₁ t₂ : Ty S} (h : t₁ = t₂) (e : Expr O Γ t₁) :
    (castExpr h e).size = e.size := by cases h; rfl

theorem castExpr_eval {Γ : List (Ty S)} {t₁ t₂ : Ty S} (h : t₁ = t₂) (e : Expr O Γ t₁) (ρ : Env Γ) :
    (castExpr h e).eval ρ = castDen h (e.eval ρ) := by cases h; rfl

@[expose] def castComp {Γ : List (Ty S)} {t₁ t₂ : Ty S} (h : t₁ = t₂) (c : Comp O I Γ t₁) :
    Comp O I Γ t₂ := h ▸ c

@[simp] theorem castComp_cost {Γ : List (Ty S)} {t₁ t₂ : Ty S} (h : t₁ = t₂) (c : Comp O I Γ t₁) :
    (castComp h c).cost = c.cost := by cases h; rfl

@[simp] theorem castComp_size {Γ : List (Ty S)} {t₁ t₂ : Ty S} (h : t₁ = t₂) (c : Comp O I Γ t₁) :
    (castComp h c).size = c.size := by cases h; rfl

@[simp] theorem castComp_queries {Γ : List (Ty S)} {t₁ t₂ : Ty S} (h : t₁ = t₂) (c : Comp O I Γ t₁)
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) : (castComp h c).queries w ws = c.queries w ws := by
  cases h; rfl

theorem castComp_eval {Γ : List (Ty S)} {t₁ t₂ : Ty S} (h : t₁ = t₂) (c : Comp O I Γ t₁)
    (ρ : Env Γ) : (castComp h c).eval ρ = castDen h <$> c.eval ρ := by
  cases h; exact (id_map (c.eval ρ)).symm

@[expose] def castCompCtx {Γ₁ Γ₂ : List (Ty S)} {t₁ t₂ : Ty S}
    (hΓ : Γ₁ = Γ₂) (ht : t₁ = t₂) (c : Comp O I Γ₁ t₁) : Comp O I Γ₂ t₂ := hΓ ▸ ht ▸ c

@[simp] theorem castCompCtx_cost {Γ₁ Γ₂ : List (Ty S)} {t₁ t₂ : Ty S}
    (hΓ : Γ₁ = Γ₂) (ht : t₁ = t₂) (c : Comp O I Γ₁ t₁) : (castCompCtx hΓ ht c).cost = c.cost := by
  cases hΓ; cases ht; rfl

@[simp] theorem castCompCtx_size {Γ₁ Γ₂ : List (Ty S)} {t₁ t₂ : Ty S}
    (hΓ : Γ₁ = Γ₂) (ht : t₁ = t₂) (c : Comp O I Γ₁ t₁) : (castCompCtx hΓ ht c).size = c.size := by
  cases hΓ; cases ht; rfl

@[simp] theorem castCompCtx_queries {Γ₁ Γ₂ : List (Ty S)} {t₁ t₂ : Ty S}
    (hΓ : Γ₁ = Γ₂) (ht : t₁ = t₂) (c : Comp O I Γ₁ t₁) (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) :
    (castCompCtx hΓ ht c).queries w ws = c.queries w ws := by cases hΓ; cases ht; rfl

end Casts

/-- Cost- and semantics-preserving operation-table homomorphism from `O₁` to `O₂`. -/
structure OpsHom (S₁ S₂ : Sig) (O₁ : Ops S₁) (O₂ : Ops S₂) where
  fSort : S₁.Base → S₂.Base
  toDen : (b : S₁.Base) → S₁.den b → S₂.den (fSort b)
  fOp : O₁.Op → O₂.Op
  dom_eq : ∀ o, mapTy fSort (O₁.dom o) = O₂.dom (fOp o)
  cod_eq : ∀ o, mapTy fSort (O₁.cod o) = O₂.cod (fOp o)
  cost_eq : ∀ o, O₂.cost (fOp o) = O₁.cost o
  opSize_eq : ∀ o, O₂.opSize (fOp o) = O₁.opSize o
  eval_eq : ∀ o (x : (O₁.dom o).denote),
    O₂.eval (fOp o) (castDen (dom_eq o) (toVal fSort toDen (O₁.dom o) x)) =
      castDen (cod_eq o) (toVal fSort toDen (O₁.cod o) (O₁.eval o x))

section MapExprSec

variable {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂} (H : OpsHom S₁ S₂ O₁ O₂)

@[expose] def mapExpr : {Γ : List (Ty S₁)} → {t : Ty S₁} →
    Expr O₁ Γ t → Expr O₂ (Γ.map (mapTy H.fSort)) (mapTy H.fSort t)
  | _, _, .var v => .var (mapVar H.fSort v)
  | _, _, .unit => .unit | _, _, .bool b => .bool b | _, _, .nat n => .nat n
  | _, _, .add a b => .add (mapExpr a) (mapExpr b) | _, _, .sub a b => .sub (mapExpr a) (mapExpr b)
  | _, _, .mulK k a => .mulK k (mapExpr a) | _, _, .divK k a => .divK k (mapExpr a)
  | _, _, .modK k a => .modK k (mapExpr a)
  | _, _, .lt a b => .lt (mapExpr a) (mapExpr b) | _, _, .eqN a b => .eqN (mapExpr a) (mapExpr b)
  | _, _, .not a => .not (mapExpr a) | _, _, .and a b => .and (mapExpr a) (mapExpr b)
  | _, _, .ite c a b => .ite (mapExpr c) (mapExpr a) (mapExpr b)
  | _, _, .pair a b => .pair (mapExpr a) (mapExpr b)
  | _, _, .fst a => .fst (mapExpr a) | _, _, .snd a => .snd (mapExpr a)
  | _, _, .inl a => .inl (mapExpr a) | _, _, .inr a => .inr (mapExpr a)
  | _, _, .none => .none | _, _, .some a => .some (mapExpr a)
  | _, _, .caseOpt e n s => .caseOpt (mapExpr e) (mapExpr n) (mapExpr s)
  | _, _, .caseSum e l r => .caseSum (mapExpr e) (mapExpr l) (mapExpr r)
  | _, _, .letE e b => .letE (mapExpr e) (mapExpr b)
  | _, _, .op o a =>
    castExpr (H.cod_eq o).symm (.op (H.fOp o) (castExpr (H.dom_eq o) (mapExpr a)))
  | _, _, .nil => .nil | _, _, .cons x l => .cons (mapExpr x) (mapExpr l)
  | _, _, .len l => .len (mapExpr l) | _, _, .take n l => .take (mapExpr n) (mapExpr l)
  | _, _, .appendL K a b => .appendL K (mapExpr a) (mapExpr b)
  | _, _, .findB K l p => .findB K (mapExpr l) (mapExpr p)
  | _, _, .anyB K l p => .anyB K (mapExpr l) (mapExpr p)
  | _, _, .mapB K l f => .mapB K (mapExpr l) (mapExpr f)
  | _, _, .foldrB K l z f => .foldrB K (mapExpr l) (mapExpr z) (mapExpr f)
  | _, _, .tconst a => .tconst (mapExpr a)
  | _, _, .tget m i => .tget (mapExpr m) (mapExpr i)
  | _, _, .tset m i a => .tset (mapExpr m) (mapExpr i) (mapExpr a)

theorem mapExpr_cost {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t) :
    (mapExpr H e).cost = e.cost := by
  induction e <;> simp [mapExpr, Expr.cost, H.cost_eq, *]

theorem mapExpr_size {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t) :
    (mapExpr H e).size = e.size := by
  induction e <;> simp [mapExpr, Expr.size, H.opSize_eq, *]

private theorem list_find?_map {α β : Type} (g : α → β) (p : β → Bool) :
    ∀ xs : List α, (xs.map g).find? p = (xs.find? fun x => p (g x)).map g
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, List.find?_cons]; cases p (g x); exact list_find?_map g p xs; rfl

private theorem list_foldr_map_hom {α₁ α₂ β₁ β₂ : Type} (g : α₁ → α₂) (h : β₁ → β₂)
    (f₁ : α₁ → β₁ → β₁) (f₂ : α₂ → β₂ → β₂)
    (hf : ∀ x acc, f₂ (g x) (h acc) = h (f₁ x acc)) (z : β₁) :
    ∀ xs : List α₁, (xs.map g).foldr f₂ (h z) = h (xs.foldr f₁ z)
  | [] => rfl
  | x :: xs => by simp only [List.map_cons, List.foldr_cons, list_foldr_map_hom g h f₁ f₂ hf z xs, hf]

theorem mapExpr_eval {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t) (ρ : Env Γ) :
    (mapExpr H e).eval (mapEnv H.fSort H.toDen ρ) = toVal H.fSort H.toDen t (e.eval ρ) := by
  induction e with
  | var v => exact get_mapEnv H.fSort H.toDen ρ v
  | unit | bool _ | nat _ | none | nil => rfl
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | tget _ _ ih1 ih2 =>
    simp only [mapExpr, Expr.eval, toVal, ih1 ρ, ih2 ρ]
  | cons _ _ ih1 ih2 =>
    simp only [mapExpr, Expr.eval, toVal, ih1 ρ, ih2 ρ]; rfl
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | tconst _ ih =>
    simp only [mapExpr, Expr.eval, toVal, ih ρ]
  | inl _ ih | inr _ ih | some _ ih =>
    simp only [mapExpr, Expr.eval, toVal, ih ρ]; rfl
  | ite c _ _ ihc iha ihb =>
    simp only [mapExpr, Expr.eval, ihc ρ]; change (if c.eval ρ then _ else _) = _
    split_ifs <;> [exact iha ρ; exact ihb ρ]
  | caseOpt e _ _ ihe ihn ihs =>
    simp only [mapExpr, Expr.eval, ihe ρ]
    cases e.eval ρ with | none => exact ihn ρ | some x => exact ihs (.cons x ρ)
  | caseSum e _ _ ihe ihl ihr =>
    simp only [mapExpr, Expr.eval, ihe ρ]
    cases e.eval ρ with | inl x => exact ihl (.cons x ρ) | inr y => exact ihr (.cons y ρ)
  | letE e _ ihe ihb => simp only [mapExpr, Expr.eval, ihe ρ]; exact ihb (.cons (e.eval ρ) ρ)
  | op o _ iha =>
    simp only [mapExpr, castExpr_eval, Expr.eval, iha ρ, H.eval_eq, castDen_symm_castDen]
  | len _ ih => simp [mapExpr, Expr.eval, toVal, ih ρ]
  | take _ _ ihn ihl => simp only [mapExpr, Expr.eval, ihn ρ, ihl ρ, toVal, List.map_take]
  | appendL _ _ _ ih1 ih2 =>
    simp only [mapExpr, Expr.eval, ih1 ρ, ih2 ρ, toVal, ← List.map_append, List.map_take]
  | findB _ _ p ihl ihp =>
    simp only [mapExpr, Expr.eval, ihl ρ, toVal, ← List.map_take, list_find?_map]
    rw [show (fun x => (mapExpr H p).eval (.cons (toVal H.fSort H.toDen _ x)
      (mapEnv H.fSort H.toDen ρ))) = (fun x => p.eval (.cons x ρ)) from funext fun x => ihp (.cons x ρ)]
  | anyB _ _ p ihl ihp =>
    simp only [mapExpr, Expr.eval, ihl ρ, toVal, ← List.map_take, List.any_map]
    rw [show ((fun x => (mapExpr H p).eval (.cons x (mapEnv H.fSort H.toDen ρ))) ∘
      toVal H.fSort H.toDen _) = (fun x => p.eval (.cons x ρ)) from funext fun x => ihp (.cons x ρ)]
  | mapB _ _ _ ihl ihf =>
    simp only [mapExpr, Expr.eval, ihl ρ, toVal, ← List.map_take, List.map_map]
    exact congrArg (List.map · _) (funext fun x => ihf (.cons x ρ))
  | foldrB K l z f ihl ihz ihf =>
    simp only [mapExpr, Expr.eval, ihl ρ, ihz ρ, toVal, ← List.map_take]
    exact list_foldr_map_hom (toVal H.fSort H.toDen _) (toVal H.fSort H.toDen _)
      (fun x acc => f.eval (.cons x (.cons acc ρ)))
      (fun x acc => (mapExpr H f).eval (.cons x (.cons acc (mapEnv H.fSort H.toDen ρ))))
      (fun x acc => ihf (.cons x (.cons acc ρ))) (z.eval ρ) ((l.eval ρ).take K)
  | tset _ _ _ ihm ihi iha =>
    simp only [mapExpr, Expr.eval, ihm ρ, ihi ρ, iha ρ, toVal]; funext _; split_ifs <;> rfl

end MapExprSec

/-- Cost-, query-, and semantics-preserving target-interface homomorphism from `I₁` to `I₂`. -/
structure IfaceHom {ι : Type} {T : OracleSpec ι}
    (S₁ S₂ : Sig) (I₁ : Iface S₁ T) (I₂ : Iface S₂ T)
    (fSort : S₁.Base → S₂.Base) (toDen : (b : S₁.Base) → S₁.den b → S₂.den (fSort b)) where
  fwdU_eq : ∀ n, I₂.fwdU n = I₁.fwdU n
  uCost_eq : I₂.uCost = I₁.uCost
  fSamp : I₁.smp.Samp → I₂.smp.Samp
  sDom_eq : ∀ s, mapTy fSort (I₁.smp.sDom s) = I₂.smp.sDom (fSamp s)
  sTy_eq : ∀ s, mapTy fSort (I₁.smp.sTy s) = I₂.smp.sTy (fSamp s)
  sCost_eq : ∀ s, I₂.smp.sCost (fSamp s) = I₁.smp.sCost s
  samp_eq : ∀ s (x : (I₁.smp.sDom s).denote),
    I₂.smp.samp (fSamp s) (castDen (sDom_eq s) (toVal fSort toDen (I₁.smp.sDom s) x)) =
      (fun y => castDen (sTy_eq s) (toVal fSort toDen (I₁.smp.sTy s) y)) <$> I₁.smp.samp s x
  fTag : I₁.Tag → I₂.Tag
  qDom_eq : ∀ g, mapTy fSort (I₁.dom g) = I₂.dom (fTag g)
  qCod_eq : ∀ g, mapTy fSort (I₁.cod g) = I₂.cod (fTag g)
  qCost_eq : ∀ g, I₂.qCost (fTag g) = I₁.qCost g
  query_eq : ∀ g (x : (I₁.dom g).denote),
    (let x' := castDen (qDom_eq g) (toVal fSort toDen (I₁.dom g) x)
     I₂.dec (fTag g) x' <$> (liftM (T.query (I₂.enc (fTag g) x')) : OracleComp T _)) =
      (fun y => castDen (qCod_eq g) (toVal fSort toDen (I₁.cod g) y)) <$>
        (I₁.dec g x <$> (liftM (T.query (I₁.enc g x)) : OracleComp T _))

section MapCompSec

variable {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂} {ι : Type} {T : OracleSpec ι}
  {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
  (H : OpsHom S₁ S₂ O₁ O₂) (HI : IfaceHom S₁ S₂ I₁ I₂ H.fSort H.toDen)

@[expose] def mapComp : {Γ : List (Ty S₁)} → {t : Ty S₁} →
    Comp O₁ I₁ Γ t → Comp O₂ I₂ (Γ.map (mapTy H.fSort)) (mapTy H.fSort t)
  | _, _, .ret e => .ret (mapExpr H e)
  | _, _, .bind c k => .bind (mapComp c) (mapComp k)
  | _, _, .ite b c d => .ite (mapExpr H b) (mapComp c) (mapComp d)
  | _, _, .caseOpt e n s => .caseOpt (mapExpr H e) (mapComp n) (mapComp s)
  | _, _, .caseSum e l r => .caseSum (mapExpr H e) (mapComp l) (mapComp r)
  | _, _, .sample s e =>
    castComp (HI.sTy_eq s).symm (.sample (HI.fSamp s) (castExpr (HI.sDom_eq s) (mapExpr H e)))
  | _, _, .query g e =>
    castComp (HI.qCod_eq g).symm (.query (HI.fTag g) (castExpr (HI.qDom_eq g) (mapExpr H e)))
  | _, _, .iter n e body => .iter n (mapExpr H e) (mapComp body)
  | _, _, .findM K l p => .findM K (mapExpr H l) (mapComp p)
  | _, _, .anyM K l p => .anyM K (mapExpr H l) (mapComp p)
  | _, _, .mapM K l f => .mapM K (mapExpr H l) (mapComp f)
  | _, _, .consumeFirstM K l p mk => .consumeFirstM K (mapExpr H l) (mapComp p) (mapExpr H mk)
  | _, _, .foldM K l z f => .foldM K (mapExpr H l) (mapExpr H z) (mapComp f)

theorem mapComp_cost {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) :
    (mapComp H HI c).cost = c.cost := by
  induction c <;> simp [mapComp, Comp.cost, mapExpr_cost, HI.sCost_eq, HI.qCost_eq, *]

theorem mapComp_size {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) :
    (mapComp H HI c).size = c.size := by
  induction c <;> simp [mapComp, Comp.size, mapExpr_size, *]

theorem mapComp_queries (w₁ : I₁.Tag → ℕ) (ws₁ : I₁.smp.Samp → ℕ)
    (w₂ : I₂.Tag → ℕ) (ws₂ : I₂.smp.Samp → ℕ)
    (hw : ∀ g, w₂ (HI.fTag g) = w₁ g) (hws : ∀ s, ws₂ (HI.fSamp s) = ws₁ s)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) :
    (mapComp H HI c).queries w₂ ws₂ = c.queries w₁ ws₁ := by
  induction c <;> simp [mapComp, Comp.queries, *]

private theorem iterM_map_hom {m : Type → Type} [Monad m] [LawfulMonad m] {α₁ α₂ : Type}
    (g : α₁ → α₂) (f₁ : α₁ → m α₁) (f₂ : α₂ → m α₂) (hf : ∀ a, f₂ (g a) = g <$> f₁ a) :
    ∀ (n : ℕ) (a : α₁), iterM f₂ n (g a) = g <$> iterM f₁ n a
  | 0, _ => by simp [iterM]
  | n + 1, a => by
    simp only [iterM, hf a, bind_map_left, map_bind]
    exact bind_congr fun a' => iterM_map_hom g f₁ f₂ hf n a'

private theorem findML_map_hom {m : Type → Type} [Monad m] [LawfulMonad m] {α₁ α₂ : Type}
    (g : α₁ → α₂) (p₁ : α₁ → m Bool) (p₂ : α₂ → m Bool) (hp : ∀ x, p₂ (g x) = p₁ x) :
    ∀ xs : List α₁, findML p₂ (xs.map g) = Option.map g <$> findML p₁ xs
  | [] => by simp [findML]
  | x :: xs => by
    simp only [List.map_cons, findML, hp x, map_bind]
    exact bind_congr fun b => by cases b; exact findML_map_hom g p₁ p₂ hp xs; simp

private theorem anyML_map_hom {m : Type → Type} [Monad m] [LawfulMonad m] {α₁ α₂ : Type}
    (g : α₁ → α₂) (p₁ : α₁ → m Bool) (p₂ : α₂ → m Bool) (hp : ∀ x, p₂ (g x) = p₁ x) :
    ∀ xs : List α₁, anyML p₂ (xs.map g) = anyML p₁ xs
  | [] => rfl
  | x :: xs => by
    simp only [List.map_cons, anyML, hp x]
    exact bind_congr fun b => by cases b; exact anyML_map_hom g p₁ p₂ hp xs; rfl

private theorem mapML_map_hom {m : Type → Type} [Monad m] [LawfulMonad m] {α₁ α₂ β₁ β₂ : Type}
    (g : α₁ → α₂) (h : β₁ → β₂) (f₁ : α₁ → m β₁) (f₂ : α₂ → m β₂)
    (hf : ∀ x, f₂ (g x) = h <$> f₁ x) :
    ∀ xs : List α₁, mapML f₂ (xs.map g) = List.map h <$> mapML f₁ xs
  | [] => by simp [mapML]
  | x :: xs => by
    simp only [List.map_cons, mapML, hf x, bind_map_left, map_bind]
    exact bind_congr fun _ => by rw [mapML_map_hom g h f₁ f₂ hf xs, bind_map_left]; simp

private theorem consumeFirstML_map_hom {m : Type → Type} [Monad m] [LawfulMonad m] {α₁ α₂ : Type}
    (g : α₁ → α₂) (p₁ : α₁ → m Bool) (p₂ : α₂ → m Bool) (mk₁ : α₁ → α₁) (mk₂ : α₂ → α₂)
    (hp : ∀ x, p₂ (g x) = p₁ x) (hmk : ∀ x, mk₂ (g x) = g (mk₁ x)) :
    ∀ xs : List α₁, consumeFirstML p₂ mk₂ (xs.map g) =
      (fun r : Bool × List α₁ => (r.1, r.2.map g)) <$> consumeFirstML p₁ mk₁ xs
  | [] => by simp [consumeFirstML]
  | x :: xs => by
    simp only [List.map_cons, consumeFirstML, hp x, map_bind]
    exact bind_congr fun b => by
      cases b
      · rw [consumeFirstML_map_hom g p₁ p₂ mk₁ mk₂ hp hmk xs, bind_map_left]; simp
      · simp [hmk x]

private theorem foldML_map_hom {m : Type → Type} [Monad m] [LawfulMonad m] {α₁ α₂ β₁ β₂ : Type}
    (g : α₁ → α₂) (h : β₁ → β₂) (f₁ : α₁ → β₁ → m β₁) (f₂ : α₂ → β₂ → m β₂)
    (hf : ∀ x acc, f₂ (g x) (h acc) = h <$> f₁ x acc) :
    ∀ (xs : List α₁) (acc : β₁), foldML f₂ (h acc) (xs.map g) = h <$> foldML f₁ acc xs
  | [], _ => by simp [foldML]
  | x :: xs, acc => by
    simp only [List.map_cons, foldML, hf x acc, bind_map_left, map_bind]
    exact bind_congr fun acc' => foldML_map_hom g h f₁ f₂ hf xs acc'

theorem mapComp_eval {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) (ρ : Env Γ) :
    (mapComp H HI c).eval (mapEnv H.fSort H.toDen ρ) = toVal H.fSort H.toDen t <$> c.eval ρ := by
  have hLift : ∀ {α : Type} (p : ProbComp α), I₂.liftP p = I₁.liftP p := fun _ =>
    congrArg (simulateQ · _) (funext HI.fwdU_eq)
  induction c with
  | ret e => simp [mapComp, Comp.eval, mapExpr_eval]
  | bind _ _ ihc ihk =>
    simp only [mapComp, Comp.eval, ihc ρ, bind_map_left, map_bind]
    exact bind_congr fun x => ihk (.cons x ρ)
  | ite b _ _ ihc ihd =>
    simp only [mapComp, Comp.eval, mapExpr_eval H b ρ]; change (if b.eval ρ then _ else _) = _
    split_ifs <;> [exact ihc ρ; exact ihd ρ]
  | caseOpt e _ _ ihn ihs =>
    simp only [mapComp, Comp.eval, mapExpr_eval H e ρ]
    cases e.eval ρ with | none => exact ihn ρ | some x => exact ihs (.cons x ρ)
  | caseSum e _ _ ihl ihr =>
    simp only [mapComp, Comp.eval, mapExpr_eval H e ρ]
    cases e.eval ρ with | inl x => exact ihl (.cons x ρ) | inr y => exact ihr (.cons y ρ)
  | sample s e =>
    simp only [mapComp, castComp_eval, Comp.eval, castExpr_eval, mapExpr_eval H e ρ, hLift, HI.samp_eq]
    unfold Iface.liftP; rw [simulateQ_map, ← comp_map]
    simp only [Function.comp_def, castDen_symm_castDen]
  | query g e =>
    dsimp only [mapComp]; rw [castComp_eval]
    have hx : (castExpr (HI.qDom_eq g) (mapExpr H e)).eval (mapEnv H.fSort H.toDen ρ) =
        castDen (HI.qDom_eq g) (toVal H.fSort H.toDen (I₁.dom g) (e.eval ρ)) := by
      rw [castExpr_eval, mapExpr_eval]
    have hq : (Comp.query (I := I₂) (HI.fTag g) (castExpr (HI.qDom_eq g) (mapExpr H e))).eval
          (mapEnv H.fSort H.toDen ρ) =
        (fun y => castDen (HI.qCod_eq g) (toVal H.fSort H.toDen (I₁.cod g) y)) <$>
          (Comp.query g e).eval ρ :=
      Eq.trans (congrArg (fun x' => I₂.dec (HI.fTag g) x' <$>
        (liftM (T.query (I₂.enc (HI.fTag g) x')) : OracleComp T _)) hx) (HI.query_eq g (e.eval ρ))
    rw [hq, ← comp_map]; simp only [Function.comp_def, castDen_symm_castDen]
  | iter n e body ih =>
    simp only [mapComp, Comp.eval, mapExpr_eval H e ρ]
    exact iterM_map_hom (toVal H.fSort H.toDen _) (fun a => body.eval (.cons a ρ))
      (fun a => (mapComp H HI body).eval (.cons a (mapEnv H.fSort H.toDen ρ)))
      (fun a => ih (.cons a ρ)) n (e.eval ρ)
  | findM K l p ih =>
    simp only [mapComp, Comp.eval, mapExpr_eval H l ρ, toVal, ← List.map_take]
    exact findML_map_hom (toVal H.fSort H.toDen _) (fun x => p.eval (.cons x ρ))
      (fun x => (mapComp H HI p).eval (.cons x (mapEnv H.fSort H.toDen ρ)))
      (fun x => (ih (.cons x ρ)).trans (id_map _)) ((l.eval ρ).take K)
  | anyM K l p ih =>
    simp only [mapComp, Comp.eval, mapExpr_eval H l ρ, toVal, ← List.map_take]
    exact (anyML_map_hom (toVal H.fSort H.toDen _) (fun x => p.eval (.cons x ρ))
      (fun x => (mapComp H HI p).eval (.cons x (mapEnv H.fSort H.toDen ρ)))
      (fun x => (ih (.cons x ρ)).trans (id_map _)) ((l.eval ρ).take K)).trans (id_map _).symm
  | mapM K l f ih =>
    simp only [mapComp, Comp.eval, mapExpr_eval H l ρ, toVal, ← List.map_take]
    exact mapML_map_hom (toVal H.fSort H.toDen _) (toVal H.fSort H.toDen _)
      (fun x => f.eval (.cons x ρ))
      (fun x => (mapComp H HI f).eval (.cons x (mapEnv H.fSort H.toDen ρ)))
      (fun x => ih (.cons x ρ)) ((l.eval ρ).take K)
  | consumeFirstM K l p mk ih =>
    simp only [mapComp, Comp.eval, mapExpr_eval H l ρ, toVal, ← List.map_take]
    exact consumeFirstML_map_hom (toVal H.fSort H.toDen _) (fun x => p.eval (.cons x ρ))
      (fun x => (mapComp H HI p).eval (.cons x (mapEnv H.fSort H.toDen ρ)))
      (fun x => mk.eval (.cons x ρ))
      (fun x => (mapExpr H mk).eval (.cons x (mapEnv H.fSort H.toDen ρ)))
      (fun x => (ih (.cons x ρ)).trans (id_map _))
      (fun x => mapExpr_eval H mk (.cons x ρ)) ((l.eval ρ).take K)
  | foldM K l z f ih =>
    simp only [mapComp, Comp.eval, mapExpr_eval H l ρ, mapExpr_eval H z ρ, toVal, ← List.map_take]
    exact foldML_map_hom (toVal H.fSort H.toDen _) (toVal H.fSort H.toDen _)
      (fun x acc => f.eval (.cons x (.cons acc ρ)))
      (fun x acc => (mapComp H HI f).eval (.cons x (.cons acc (mapEnv H.fSort H.toDen ρ))))
      (fun x acc => ih (.cons x (.cons acc ρ))) ((l.eval ρ).take K) (z.eval ρ)

end MapCompSec

/-- Cost- and semantics-preserving game-codec homomorphism from `C₁` to `C₂`. -/
structure GameCodecHom {κ : Type} {G : OracleSpec κ}
    (S₁ S₂ : Sig) (C₁ : GameCodec S₁ G) (C₂ : GameCodec S₂ G)
    (fSort : S₁.Base → S₂.Base) (toDen : (b : S₁.Base) → S₁.den b → S₂.den (fSort b)) where
  Q_eq : mapTy fSort C₁.Q = C₂.Q
  R_eq : mapTy fSort C₁.R = C₂.R
  codecCost_eq : C₂.codecCost = C₁.codecCost
  qenc_eq : ∀ t, C₂.qenc t = castDen Q_eq (toVal fSort toDen C₁.Q (C₁.qenc t))
  rdec_eq : ∀ t r, C₂.rdec t (castDen R_eq (toVal fSort toDen C₁.R r)) = C₁.rdec t r

section MapRed1

variable {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂} {ι κ : Type} {T : OracleSpec ι}
  {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {G : OracleSpec κ} {C₁ : GameCodec S₁ G} {C₂ : GameCodec S₂ G}
  (H : OpsHom S₁ S₂ O₁ O₂) (HI : IfaceHom S₁ S₂ I₁ I₂ H.fSort H.toDen)
  (HC : GameCodecHom S₁ S₂ C₁ C₂ H.fSort H.toDen)

/-- Lift a 1-stage boolean `CostedReduction` across `(H, HI, HC)`. -/
@[expose] def mapCostedReduction (R : CostedReduction O₁ I₁ G C₁ .unit .unit .bool .bool) :
    CostedReduction O₂ I₂ G C₂ .unit .unit .bool .bool where
  σ := mapTy H.fSort R.σ
  init := mapComp H HI R.init
  handle := castCompCtx (congrArg (fun q => [mapTy H.fSort R.σ, q]) HC.Q_eq)
    (congrArg (Ty.prod · (mapTy H.fSort R.σ)) HC.R_eq) (mapComp H HI R.handle)
  finish := mapComp H HI R.finish

theorem mapCostedReduction_totalCost (R : CostedReduction O₁ I₁ G C₁ .unit .unit .bool .bool) (q : ℕ) :
    (mapCostedReduction H HI HC R).totalCost q = R.totalCost q := by
  simp [mapCostedReduction, CostedReduction.totalCost, mapComp_cost, HI.uCost_eq, HC.codecCost_eq]

theorem mapCostedReduction_size (R : CostedReduction O₁ I₁ G C₁ .unit .unit .bool .bool) :
    (mapCostedReduction H HI HC R).size = R.size := by
  simp [mapCostedReduction, CostedReduction.size, mapComp_size]

theorem mapCostedReduction_totalQueries (w₁ : I₁.Tag → ℕ) (ws₁ : I₁.smp.Samp → ℕ)
    (w₂ : I₂.Tag → ℕ) (ws₂ : I₂.smp.Samp → ℕ)
    (hw : ∀ g, w₂ (HI.fTag g) = w₁ g) (hws : ∀ s, ws₂ (HI.fSamp s) = ws₁ s)
    (R : CostedReduction O₁ I₁ G C₁ .unit .unit .bool .bool) (q : ℕ) :
    (mapCostedReduction H HI HC R).totalQueries w₂ ws₂ q = R.totalQueries w₁ ws₁ q := by
  simp [mapCostedReduction, CostedReduction.totalQueries, mapComp_queries H HI w₁ ws₁ w₂ ws₂ hw hws]

theorem simulateQ_handlerImpl_map {σ : Ty S₁} (h : Comp O₁ I₁ [σ, C₁.Q] (.prod C₁.R σ))
    {α : Type} (oa : OracleComp (unifSpec + G) α) (s : σ.denote) :
    (simulateQ (handlerImpl (C := C₂) (castCompCtx (congrArg (fun q => [mapTy H.fSort σ, q]) HC.Q_eq)
      (congrArg (Ty.prod · (mapTy H.fSort σ)) HC.R_eq) (mapComp H HI h))) oa).run
        (toVal H.fSort H.toDen σ s) =
      (fun p : α × σ.denote => (p.1, toVal H.fSort H.toDen σ p.2)) <$>
        (simulateQ (handlerImpl (C := C₁) h) oa).run s := by
  rcases C₂ with ⟨Q₂, R₂, qenc₂, rdec₂, codecCost₂⟩
  rcases HC with ⟨hQ, hR, _, hqenc, hrdec⟩
  dsimp only at hQ hR hqenc hrdec ⊢; subst hQ; subst hR
  simp only [castDen_self] at hqenc hrdec
  induction oa using OracleComp.inductionOn generalizing s with
  | pure _ => simp [simulateQ_pure]
  | query_bind q _ ih =>
    cases q with
    | inl _ =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, handlerImpl, HI.fwdU_eq, StateT.run_bind, StateT.run_lift, bind_assoc, pure_bind, map_bind]
      exact bind_congr fun u => ih u s
    | inr t =>
      simp only [simulateQ_bind, simulateQ_query, OracleQuery.input_query, OracleQuery.cont_query,
        id_map, handlerImpl, StateT.run_bind, StateT.run_mk, hqenc t, map_bind]
      have hStep := mapComp_eval H HI h (.cons s (.cons (C₁.qenc t) .nil))
      dsimp only [castCompCtx, mapEnv] at hStep ⊢
      rw [hStep]; simp only [bind_map_left, bind_assoc, pure_bind]
      refine bind_congr fun p => ?_; dsimp only [toVal]; rw [hrdec t p.1]; exact ih (C₁.rdec t p.1) p.2

theorem mapCostedReduction_eval (R : CostedReduction O₁ I₁ G C₁ .unit .unit .bool .bool) :
    (mapCostedReduction H HI HC R).eval = R.eval := by
  funext A x; cases x; unfold CostedReduction.eval CostedReduction.impl mapCostedReduction; dsimp only
  have hInit := mapComp_eval H HI R.init (.cons () .nil)
  dsimp only [mapEnv, toVal] at hInit; rw [hInit, bind_map_left]
  refine bind_congr fun ⟨a, s⟩ => ?_; cases a
  rw [simulateQ_handlerImpl_map H HI HC R.handle (A ()) s, bind_map_left]
  refine bind_congr fun ⟨b, s'⟩ => ?_
  simpa [mapEnv, toVal] using mapComp_eval H HI R.finish (.cons s' (.cons b .nil))

end MapRed1

@[expose] def mapMid {κ : Type} {G : OracleSpec κ} {α π₁ π₂ σ₁ σ₂ χ₁ χ₂ : Type}
    (gπ : π₁ → π₂) (gσ : σ₁ → σ₂) (gχ : χ₁ → χ₂) :
    Mid G α π₁ σ₁ χ₁ → Mid G α π₂ σ₂ χ₂
  | .done a s => .done a (gσ s)
  | .paused t c p s k => .paused t (gχ c) (gπ p) (gσ s) k

section MapRed2

variable {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂} {ι κ : Type} {T : OracleSpec ι}
  {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {G : OracleSpec κ} {C₁ : GameCodec S₁ G} {C₂ : GameCodec S₂ G}
  {ch₁ : Ty S₁} {ch₂ : Ty S₂}
  (H : OpsHom S₁ S₂ O₁ O₂) (HI : IfaceHom S₁ S₂ I₁ I₂ H.fSort H.toDen)
  (HC : GameCodecHom S₁ S₂ C₁ C₂ H.fSort H.toDen) (hch : mapTy H.fSort ch₁ = ch₂)

/-- Lift a 2-stage boolean `TwoStageCostedReduction` across `(H, HI, HC)` and `hch`. -/
@[expose] def mapTwoStageCostedReduction
    (R : TwoStageCostedReduction O₁ I₁ G C₁ .unit .unit .bool ch₁ .bool .bool) :
    TwoStageCostedReduction O₂ I₂ G C₂ .unit .unit .bool ch₂ .bool .bool where
  σ := mapTy H.fSort R.σ
  π := mapTy H.fSort R.π
  init := mapComp H HI R.init
  handlePre := castCompCtx (congrArg (fun q => [mapTy H.fSort R.σ, q]) HC.Q_eq)
    (congrArg₂ Ty.sum (congrArg (Ty.prod · (mapTy H.fSort R.σ)) HC.R_eq)
      (congrArg (Ty.prod · (.prod (mapTy H.fSort R.π) (mapTy H.fSort R.σ))) hch))
    (mapComp H HI R.handlePre)
  chDone := castComp hch (mapComp H HI R.chDone)
  resume := castCompCtx rfl (congrArg (Ty.prod · (mapTy H.fSort R.σ)) HC.R_eq) (mapComp H HI R.resume)
  handlePost := castCompCtx (congrArg (fun q => [mapTy H.fSort R.σ, q]) HC.Q_eq)
    (congrArg (Ty.prod · (mapTy H.fSort R.σ)) HC.R_eq) (mapComp H HI R.handlePost)
  finish := mapComp H HI R.finish

theorem mapTwoStageCostedReduction_totalCost
    (R : TwoStageCostedReduction O₁ I₁ G C₁ .unit .unit .bool ch₁ .bool .bool) (q : ℕ) :
    (mapTwoStageCostedReduction H HI HC hch R).totalCost q = R.totalCost q := by
  simp [mapTwoStageCostedReduction, TwoStageCostedReduction.totalCost, mapComp_cost,
    HI.uCost_eq, HC.codecCost_eq]

theorem mapTwoStageCostedReduction_size
    (R : TwoStageCostedReduction O₁ I₁ G C₁ .unit .unit .bool ch₁ .bool .bool) :
    (mapTwoStageCostedReduction H HI HC hch R).size = R.size := by
  simp [mapTwoStageCostedReduction, TwoStageCostedReduction.size, mapComp_size]

theorem mapTwoStageCostedReduction_totalQueries (w₁ : I₁.Tag → ℕ) (ws₁ : I₁.smp.Samp → ℕ)
    (w₂ : I₂.Tag → ℕ) (ws₂ : I₂.smp.Samp → ℕ)
    (hw : ∀ g, w₂ (HI.fTag g) = w₁ g) (hws : ∀ s, ws₂ (HI.fSamp s) = ws₁ s)
    (R : TwoStageCostedReduction O₁ I₁ G C₁ .unit .unit .bool ch₁ .bool .bool) (q : ℕ) :
    (mapTwoStageCostedReduction H HI HC hch R).totalQueries w₂ ws₂ q = R.totalQueries w₁ ws₁ q := by
  simp [mapTwoStageCostedReduction, TwoStageCostedReduction.totalQueries,
    mapComp_queries H HI w₁ ws₁ w₂ ws₂ hw hws]

theorem mapTwoStageCostedReduction_stage1Queries (w₁ : I₁.Tag → ℕ) (ws₁ : I₁.smp.Samp → ℕ)
    (w₂ : I₂.Tag → ℕ) (ws₂ : I₂.smp.Samp → ℕ)
    (hw : ∀ g, w₂ (HI.fTag g) = w₁ g) (hws : ∀ s, ws₂ (HI.fSamp s) = ws₁ s)
    (R : TwoStageCostedReduction O₁ I₁ G C₁ .unit .unit .bool ch₁ .bool .bool) :
    (let R' := mapTwoStageCostedReduction H HI HC hch R
     R'.init.queries w₂ ws₂ + R'.handlePre.queries w₂ ws₂ + R'.chDone.queries w₂ ws₂) =
      R.init.queries w₁ ws₁ + R.handlePre.queries w₁ ws₁ + R.chDone.queries w₁ ws₁ := by
  simp [mapTwoStageCostedReduction, mapComp_queries H HI w₁ ws₁ w₂ ws₂ hw hws]

theorem run1_mapTwoStage (R : TwoStageCostedReduction O₁ I₁ G C₁ .unit .unit .bool ch₁ .bool .bool)
    {α : Type} (dflt : α) (oa : OracleComp (unifSpec + G) α) (fuel : ℕ) (s : R.σ.denote) :
    (mapTwoStageCostedReduction H HI HC hch R).run1 dflt oa fuel (toVal H.fSort H.toDen R.σ s) =
      mapMid (toVal H.fSort H.toDen R.π) (toVal H.fSort H.toDen R.σ)
        (fun c => castDen hch (toVal H.fSort H.toDen ch₁ c)) <$> R.run1 dflt oa fuel s := by
  rcases C₂ with ⟨Q₂, R₂, qenc₂, rdec₂, codecCost₂⟩
  rcases HC with ⟨hQ, hR, _, hqenc, hrdec⟩
  dsimp only at hQ hR hqenc hrdec ⊢; subst hQ; subst hR; subst hch
  simp only [castDen_self] at hqenc hrdec ⊢
  have hfwd : I₂.fwdU = I₁.fwdU := funext HI.fwdU_eq
  unfold TwoStageCostedReduction.run1 mapTwoStageCostedReduction
  dsimp only [castCompCtx]; rw [hfwd]
  induction oa using OracleComp.inductionOn generalizing fuel s with
  | pure _ => simp [construct_pure, mapMid]
  | query_bind q _ ih =>
    cases q with
    | inl _ => simp only [construct_query_bind, map_bind]; exact bind_congr fun u => ih u fuel s
    | inr t =>
      cases fuel with
      | zero => simp [construct_query_bind, mapMid]
      | succ f =>
        simp only [construct_query_bind, hqenc t, map_bind]
        have hStep := mapComp_eval H HI R.handlePre (.cons s (.cons (C₁.qenc t) .nil))
        dsimp only [mapEnv] at hStep ⊢; rw [hStep, bind_map_left]
        refine bind_congr fun res => ?_
        rcases res with ⟨v, s'⟩ | ⟨c, p, s'⟩
        · dsimp only [toVal, Sum.map, Sum.elim, Function.comp_apply]
          rw [hrdec t v]; exact ih (C₁.rdec t v) f s'
        · simp [toVal, Sum.map, mapMid]

end MapRed2

theorem runFuel_mapOps {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂} {ι κ : Type} {T : OracleSpec ι}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {G : OracleSpec κ} {C₁ : GameCodec S₁ G} {C₂ : GameCodec S₂ G}
    (H : OpsHom S₁ S₂ O₁ O₂) (HI : IfaceHom S₁ S₂ I₁ I₂ H.fSort H.toDen)
    (HC : GameCodecHom S₁ S₂ C₁ C₂ H.fSort H.toDen)
    {σ : Ty S₁} (h : Comp O₁ I₁ [σ, C₁.Q] (.prod C₁.R σ))
    {α : Type} (dflt : α) (oa : OracleComp (unifSpec + G) α) (fuel : ℕ) (s : σ.denote) :
    runFuel (C := C₂) (castCompCtx (congrArg (fun q => [mapTy H.fSort σ, q]) HC.Q_eq)
        (congrArg (Ty.prod · (mapTy H.fSort σ)) HC.R_eq) (mapComp H HI h))
      dflt oa fuel (toVal H.fSort H.toDen σ s) =
      (fun p : α × σ.denote => (p.1, toVal H.fSort H.toDen σ p.2)) <$>
        runFuel (C := C₁) h dflt oa fuel s := by
  rcases C₂ with ⟨Q₂, R₂, qenc₂, rdec₂, codecCost₂⟩
  rcases HC with ⟨hQ, hR, _, hqenc, hrdec⟩
  dsimp only at hQ hR hqenc hrdec ⊢; subst hQ; subst hR
  simp only [castDen_self] at hqenc hrdec
  have hfwd : I₂.fwdU = I₁.fwdU := funext HI.fwdU_eq
  unfold runFuel; dsimp only [castCompCtx]; rw [hfwd]
  induction oa using OracleComp.inductionOn generalizing fuel s with
  | pure _ => simp [construct_pure]
  | query_bind q _ ih =>
    cases q with
    | inl _ => simp only [construct_query_bind, map_bind]; exact bind_congr fun u => ih u fuel s
    | inr t =>
      cases fuel with
      | zero => simp [construct_query_bind]
      | succ f =>
        simp only [construct_query_bind, hqenc t, map_bind]
        have hStep := mapComp_eval H HI h (.cons s (.cons (C₁.qenc t) .nil))
        dsimp only [mapEnv] at hStep ⊢; rw [hStep, bind_map_left]
        refine bind_congr fun ⟨v, s'⟩ => ?_; dsimp only [toVal]; rw [hrdec t v]; exact ih (C₁.rdec t v) f s'

section MapRed2Eval

variable {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂} {ι κ : Type} {T : OracleSpec ι}
  {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {G : OracleSpec κ} {C₁ : GameCodec S₁ G} {C₂ : GameCodec S₂ G}
  {ch₁ : Ty S₁} {ch₂ : Ty S₂}
  (H : OpsHom S₁ S₂ O₁ O₂) (HI : IfaceHom S₁ S₂ I₁ I₂ H.fSort H.toDen)
  (HC : GameCodecHom S₁ S₂ C₁ C₂ H.fSort H.toDen) (hch : mapTy H.fSort ch₁ = ch₂)

theorem mapTwoStageCostedReduction_eval1
    (R : TwoStageCostedReduction O₁ I₁ G C₁ .unit .unit .bool ch₁ .bool .bool)
    (A : Unit → OracleComp (unifSpec + G) Bool) (fuel : ℕ) (dflt : Bool) :
    (mapTwoStageCostedReduction H HI HC hch R).eval1 A () fuel dflt =
      (fun cm => (castDen hch (toVal H.fSort H.toDen ch₁ cm.1),
         mapMid (toVal H.fSort H.toDen R.π) (toVal H.fSort H.toDen R.σ)
           (fun c => castDen hch (toVal H.fSort H.toDen ch₁ c)) cm.2)) <$>
        R.eval1 A () fuel dflt := by
  have hInit : (mapTwoStageCostedReduction H HI HC hch R).init.eval (.cons () .nil) =
      (fun p : Unit × R.σ.denote => (p.1, toVal H.fSort H.toDen R.σ p.2)) <$>
        R.init.eval (.cons () .nil) := by
    simpa [mapTwoStageCostedReduction, mapEnv, toVal] using mapComp_eval H HI R.init (.cons () .nil)
  have hRun1 := fun s => run1_mapTwoStage H HI HC hch R dflt (A ()) fuel s
  unfold TwoStageCostedReduction.eval1
  dsimp only [mapTwoStageCostedReduction, Ty.denote] at hInit hRun1 ⊢
  rw [hInit, bind_map_left, map_bind]
  refine bind_congr fun ⟨a, s⟩ => ?_; cases a
  rw [hRun1 s, bind_map_left, map_bind]
  refine bind_congr fun m => ?_
  cases m with
  | done b s' =>
    dsimp only [mapMid]; rw [castComp_eval]
    have hCh := mapComp_eval H HI R.chDone (.cons s' (.cons b .nil))
    dsimp only [mapEnv, toVal] at hCh; rw [hCh, ← comp_map, bind_map_left, map_bind]; simp
  | paused _ _ _ _ _ => simp [mapMid]

theorem mapTwoStageCostedReduction_eval2
    (R : TwoStageCostedReduction O₁ I₁ G C₁ .unit .unit .bool ch₁ .bool .bool)
    (m : Mid G Bool R.π.denote R.σ.denote ch₁.denote) (y : Bool) (fuel : ℕ) (dflt : Bool) :
    (mapTwoStageCostedReduction H HI HC hch R).eval2
        (mapMid (toVal H.fSort H.toDen R.π) (toVal H.fSort H.toDen R.σ)
          (fun c => castDen hch (toVal H.fSort H.toDen ch₁ c)) m) y fuel dflt =
      R.eval2 m y fuel dflt := by
  rcases C₂ with ⟨Q₂, R₂, qenc₂, rdec₂, codecCost₂⟩
  rcases HC with ⟨hQ, hR, hCost, hqenc, hrdec⟩
  dsimp only at hQ hR hqenc hrdec ⊢; subst hQ; subst hR
  simp only [castDen_self] at hqenc hrdec
  let HC' : GameCodecHom S₁ S₂ C₁ ⟨_, _, qenc₂, rdec₂, codecCost₂⟩ H.fSort H.toDen :=
    ⟨rfl, rfl, hCost, fun t => by simpa using hqenc t, fun t r => by simpa using hrdec t r⟩
  cases m with
  | done b s =>
    unfold TwoStageCostedReduction.eval2 mapMid mapTwoStageCostedReduction; simp only [pure_bind]
    simpa [mapEnv, toVal] using mapComp_eval H HI R.finish (.cons s (.cons b (.cons y .nil)))
  | paused t c p s k =>
    have hRes : (mapTwoStageCostedReduction H HI HC' hch R).resume.eval
          (.cons (toVal H.fSort H.toDen R.σ s) (.cons (toVal H.fSort H.toDen R.π p) (.cons y .nil))) =
        toVal H.fSort H.toDen (.prod C₁.R R.σ) <$> R.resume.eval (.cons s (.cons p (.cons y .nil))) := by
      simpa [mapTwoStageCostedReduction, castCompCtx, mapEnv, toVal] using
        mapComp_eval H HI R.resume (.cons s (.cons p (.cons y .nil)))
    have hFuel := fun v s₁ => runFuel_mapOps H HI HC' R.handlePost dflt (k (C₁.rdec t v)) fuel s₁
    unfold TwoStageCostedReduction.eval2 mapMid
    dsimp only [mapTwoStageCostedReduction, mapTy, Ty.denote] at hRes hFuel ⊢
    rw [hRes, bind_map_left]
    refine bind_congr fun ⟨v, s₁⟩ => ?_; dsimp only [toVal]
    rw [hrdec t v, hFuel v s₁, bind_map_left]
    refine bind_congr fun ⟨b, s₂⟩ => ?_
    simpa [mapEnv, toVal] using mapComp_eval H HI R.finish (.cons s₂ (.cons b (.cons y .nil)))

end MapRed2Eval

section CostAtAndKinds

@[simp] theorem castExpr_costAt {S : Sig} {O : Ops S} {Γ : List (Ty S)} {t₁ t₂ : Ty S}
    (h : t₁ = t₂) (e : Expr O Γ t₁) (ρ : Env Γ) : (castExpr h e).costAt ρ = e.costAt ρ := by
  cases h; rfl

theorem castComp_pureEval? {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {t₁ t₂ : Ty S} (h : t₁ = t₂) (c : Comp O I Γ t₁) (ρ : Env Γ) :
    (castComp h c).pureEval? ρ = (c.pureEval? ρ).map (castDen h) := by
  cases h; unfold castComp castDen; cases c.pureEval? ρ <;> rfl

@[simp] theorem castComp_costAt {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ : List (Ty S)} {t₁ t₂ : Ty S} (h : t₁ = t₂) (c : Comp O I Γ t₁) (ρ : Env Γ) :
    (castComp h c).costAt ρ = c.costAt ρ := by cases h; rfl

theorem mapExpr_costAt {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂} (H : OpsHom S₁ S₂ O₁ O₂)
    {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t) (ρ : Env Γ) :
    (mapExpr H e).costAt (mapEnv H.fSort H.toDen ρ) = e.costAt ρ := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | tget _ _ ih1 ih2 => simp only [mapExpr, Expr.costAt, ih1 ρ, ih2 ρ]
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih
  | inl _ ih | inr _ ih | some _ ih | len _ ih | tconst _ ih => simp only [mapExpr, Expr.costAt, ih ρ]
  | ite c _ _ ihc iha ihb =>
    simp only [mapExpr, Expr.costAt, mapExpr_eval H c ρ, ihc ρ]
    change c.costAt ρ + (if c.eval ρ then _ else _) + 1 = _
    split_ifs <;> [rw [iha ρ]; rw [ihb ρ]]
  | caseOpt e _ _ ihe ihn ihs =>
    simp only [mapExpr, Expr.costAt, mapExpr_eval H e ρ, ihe ρ]
    cases e.eval ρ with
    | none => exact congrArg (fun m => e.costAt ρ + m + 1) (ihn ρ)
    | some x => exact congrArg (fun m => e.costAt ρ + m + 1) (ihs (.cons x ρ))
  | caseSum e _ _ ihe ihl ihr =>
    simp only [mapExpr, Expr.costAt, mapExpr_eval H e ρ, ihe ρ]
    cases e.eval ρ with
    | inl x => exact congrArg (fun m => e.costAt ρ + m + 1) (ihl (.cons x ρ))
    | inr y => exact congrArg (fun m => e.costAt ρ + m + 1) (ihr (.cons y ρ))
  | letE e _ ihe ihb =>
    simp only [mapExpr, Expr.costAt, mapExpr_eval H e ρ, ihe ρ]
    exact congrArg (fun m => e.costAt ρ + m + 1) (ihb (.cons (e.eval ρ) ρ))
  | op _ _ iha => simp only [mapExpr, castExpr_costAt, Expr.costAt, H.cost_eq, iha ρ]
  | findB _ _ _ ihl _ | anyB _ _ _ ihl _ | mapB _ _ _ ihl _ =>
    simp only [mapExpr, Expr.costAt, mapExpr_cost, ihl ρ]
  | foldrB _ _ _ _ ihl ihz _ => simp only [mapExpr, Expr.costAt, mapExpr_cost, ihl ρ, ihz ρ]
  | tset _ _ _ ihm ihi iha => simp only [mapExpr, Expr.costAt, ihm ρ, ihi ρ, iha ρ]

theorem mapComp_pureEval? {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂} {ι : Type} {T : OracleSpec ι}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (H : OpsHom S₁ S₂ O₁ O₂) (HI : IfaceHom S₁ S₂ I₁ I₂ H.fSort H.toDen)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) (ρ : Env Γ) :
    (mapComp H HI c).pureEval? (mapEnv H.fSort H.toDen ρ) =
      (c.pureEval? ρ).map (toVal H.fSort H.toDen t) := by
  induction c with
  | ret e => simp only [mapComp, Comp.pureEval?, mapExpr_eval H e ρ, Option.map_some]
  | bind c _ ihc ihk =>
    simp only [mapComp, Comp.pureEval?, ihc ρ]
    cases c.pureEval? ρ with | none => rfl | some x => exact ihk (.cons x ρ)
  | ite b _ _ ihc ihd =>
    simp only [mapComp, Comp.pureEval?, mapExpr_eval H b ρ]; change (if b.eval ρ then _ else _) = _
    split_ifs <;> [exact ihc ρ; exact ihd ρ]
  | caseOpt e _ _ ihn ihs =>
    simp only [mapComp, Comp.pureEval?, mapExpr_eval H e ρ]
    cases e.eval ρ with | none => exact ihn ρ | some x => exact ihs (.cons x ρ)
  | caseSum e _ _ ihl ihr =>
    simp only [mapComp, Comp.pureEval?, mapExpr_eval H e ρ]
    cases e.eval ρ with | inl x => exact ihl (.cons x ρ) | inr y => exact ihr (.cons y ρ)
  | sample _ _ | query _ _ => simp [mapComp, castComp_pureEval?, Comp.pureEval?]
  | iter _ _ _ | findM _ _ _ | anyM _ _ _ | mapM _ _ _ | consumeFirstM _ _ _ _ | foldM _ _ _ _ => rfl

theorem mapComp_costAt {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂} {ι : Type} {T : OracleSpec ι}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T}
    (H : OpsHom S₁ S₂ O₁ O₂) (HI : IfaceHom S₁ S₂ I₁ I₂ H.fSort H.toDen)
    {Γ : List (Ty S₁)} {t : Ty S₁} (c : Comp O₁ I₁ Γ t) (ρ : Env Γ) :
    (mapComp H HI c).costAt (mapEnv H.fSort H.toDen ρ) = c.costAt ρ := by
  induction c with
  | ret e => simp only [mapComp, Comp.costAt, mapExpr_costAt H e ρ]
  | bind c k ihc ihk =>
    simp only [mapComp, Comp.costAt, mapComp_pureEval? H HI c ρ, mapComp_cost H HI k, ihc ρ]
    cases c.pureEval? ρ with
    | none => rfl
    | some x => exact congrArg (fun m => c.costAt ρ + m + 1) (ihk (.cons x ρ))
  | ite b _ _ ihc ihd =>
    simp only [mapComp, Comp.costAt, mapExpr_eval H b ρ, mapExpr_costAt H b ρ]
    change b.costAt ρ + (if b.eval ρ then _ else _) + 1 = _
    split_ifs <;> [rw [ihc ρ]; rw [ihd ρ]]
  | caseOpt e _ _ ihn ihs =>
    simp only [mapComp, Comp.costAt, mapExpr_eval H e ρ, mapExpr_costAt H e ρ]
    cases e.eval ρ with
    | none => exact congrArg (fun m => e.costAt ρ + m + 1) (ihn ρ)
    | some x => exact congrArg (fun m => e.costAt ρ + m + 1) (ihs (.cons x ρ))
  | caseSum e _ _ ihl ihr =>
    simp only [mapComp, Comp.costAt, mapExpr_eval H e ρ, mapExpr_costAt H e ρ]
    cases e.eval ρ with
    | inl x => exact congrArg (fun m => e.costAt ρ + m + 1) (ihl (.cons x ρ))
    | inr y => exact congrArg (fun m => e.costAt ρ + m + 1) (ihr (.cons y ρ))
  | sample _ e =>
    simp only [mapComp, castComp_costAt, Comp.costAt, castExpr_costAt, mapExpr_costAt H e ρ, HI.sCost_eq]
  | query _ e =>
    simp only [mapComp, castComp_costAt, Comp.costAt, castExpr_costAt, mapExpr_costAt H e ρ, HI.qCost_eq]
  | iter _ e _ _ | findM _ e _ _ | anyM _ e _ _ | mapM _ e _ _ =>
    simp only [mapComp, Comp.costAt, mapExpr_costAt H e ρ, mapComp_cost]
  | consumeFirstM _ l _ _ _ =>
    simp only [mapComp, Comp.costAt, mapExpr_costAt H l ρ, mapComp_cost, mapExpr_cost]
  | foldM _ l z _ _ =>
    simp only [mapComp, Comp.costAt, mapExpr_costAt H l ρ, mapExpr_costAt H z ρ, mapComp_cost]

section KindRed1

variable {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂} {ι κ : Type} {T : OracleSpec ι}
  {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {G : OracleSpec κ} {C₁ : GameCodec S₁ G} {C₂ : GameCodec S₂ G}
  (H : OpsHom S₁ S₂ O₁ O₂) (HI : IfaceHom S₁ S₂ I₁ I₂ H.fSort H.toDen)
  (HC : GameCodecHom S₁ S₂ C₁ C₂ H.fSort H.toDen)

theorem mapCostedReduction_validKindCosts (R : CostedReduction O₁ I₁ G C₁ .unit .unit .bool .bool)
    (hSurj : Function.Surjective (toVal H.fSort H.toDen R.σ))
    {n : ℕ} (kind : κ → Fin n) (hCost : Fin n → ℕ) (hValid : R.ValidKindCosts kind hCost) :
    (mapCostedReduction H HI HC R).ValidKindCosts kind hCost := by
  rcases C₂ with ⟨Q₂, R₂, qenc₂, rdec₂, codecCost₂⟩
  rcases HC with ⟨hQ, hR, _, hqenc, _⟩
  dsimp only at hQ hR hqenc ⊢; subst hQ; subst hR
  simp only [castDen_self] at hqenc
  intro s' t; obtain ⟨s, rfl⟩ := hSurj s'
  have hEq := mapComp_costAt H HI R.handle (.cons s (.cons (C₁.qenc t) .nil))
  dsimp only [mapCostedReduction, castCompCtx, mapEnv] at hEq ⊢
  rw [hqenc t, hEq]; exact hValid s t

theorem mapCostedReduction_totalCostByKind (R : CostedReduction O₁ I₁ G C₁ .unit .unit .bool .bool)
    {n : ℕ} (hCost qKind : Fin n → ℕ) :
    (mapCostedReduction H HI HC R).totalCostByKind hCost qKind = R.totalCostByKind hCost qKind := by
  simp [mapCostedReduction, CostedReduction.totalCostByKind, mapComp_cost, HI.uCost_eq, HC.codecCost_eq]

theorem mapCostedReduction_costBoundedByKind (R : CostedReduction O₁ I₁ G C₁ .unit .unit .bool .bool)
    (hSurj : Function.Surjective (toVal H.fSort H.toDen R.σ))
    {n : ℕ} {kind : κ → Fin n} {qKind : Fin n → ℕ} {B : ℕ} (hBnd : R.CostBoundedByKind kind qKind B) :
    (mapCostedReduction H HI HC R).CostBoundedByKind kind qKind B :=
  let ⟨hCost, hValid, hLe⟩ := hBnd
  ⟨hCost, mapCostedReduction_validKindCosts H HI HC R hSurj kind hCost hValid,
    (mapCostedReduction_totalCostByKind H HI HC R hCost qKind).trans_le hLe⟩

theorem mapCostedReduction_gRedCostByKind (w₁ : I₁.Tag → ℕ) (ws₁ : I₁.smp.Samp → ℕ)
    (w₂ : I₂.Tag → ℕ) (ws₂ : I₂.smp.Samp → ℕ)
    (hw : ∀ g, w₂ (HI.fTag g) = w₁ g) (hws : ∀ s, ws₂ (HI.fSamp s) = ws₁ s)
    (R : CostedReduction O₁ I₁ G C₁ .unit .unit .bool .bool)
    (hSurj : Function.Surjective (toVal H.fSort H.toDen R.σ))
    {n : ℕ} {kind : κ → Fin n} {qKind : Fin n → ℕ} {qOut costBudget : ℕ}
    (h : GRedCostByKind R w₁ ws₁ kind qKind qOut costBudget) :
    GRedCostByKind (mapCostedReduction H HI HC R) w₂ ws₂ kind qKind qOut costBudget :=
  ⟨mapCostedReduction_costBoundedByKind H HI HC R hSurj h.1,
    (mapCostedReduction_totalQueries H HI HC w₁ ws₁ w₂ ws₂ hw hws R _).trans_le h.2⟩

end KindRed1

section KindRed2

variable {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂} {ι κ : Type} {T : OracleSpec ι}
  {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {G : OracleSpec κ} {C₁ : GameCodec S₁ G} {C₂ : GameCodec S₂ G}
  {ch₁ : Ty S₁} {ch₂ : Ty S₂}
  (H : OpsHom S₁ S₂ O₁ O₂) (HI : IfaceHom S₁ S₂ I₁ I₂ H.fSort H.toDen)
  (HC : GameCodecHom S₁ S₂ C₁ C₂ H.fSort H.toDen) (hch : mapTy H.fSort ch₁ = ch₂)

theorem mapTwoStageCostedReduction_validKindCosts
    (R : TwoStageCostedReduction O₁ I₁ G C₁ .unit .unit .bool ch₁ .bool .bool)
    (hSurj : Function.Surjective (toVal H.fSort H.toDen R.σ))
    {n : ℕ} (kind : κ → Fin n) (hCost : Fin n → ℕ) (hValid : R.ValidKindCosts kind hCost) :
    (mapTwoStageCostedReduction H HI HC hch R).ValidKindCosts kind hCost := by
  rcases C₂ with ⟨Q₂, R₂, qenc₂, rdec₂, codecCost₂⟩
  rcases HC with ⟨hQ, hR, _, hqenc, _⟩
  dsimp only at hQ hR hqenc ⊢; subst hch; subst hQ; subst hR
  simp only [castDen_self] at hqenc
  intro s' t; obtain ⟨s, rfl⟩ := hSurj s'
  have hPre := mapComp_costAt H HI R.handlePre (.cons s (.cons (C₁.qenc t) .nil))
  have hPost := mapComp_costAt H HI R.handlePost (.cons s (.cons (C₁.qenc t) .nil))
  dsimp only [mapTwoStageCostedReduction, castCompCtx, mapEnv] at hPre hPost ⊢
  rw [hqenc t, hPre, hPost]; exact hValid s t

theorem mapTwoStageCostedReduction_totalCostByKind
    (R : TwoStageCostedReduction O₁ I₁ G C₁ .unit .unit .bool ch₁ .bool .bool)
    {n : ℕ} (hCost qKind : Fin n → ℕ) :
    (mapTwoStageCostedReduction H HI HC hch R).totalCostByKind hCost qKind =
      R.totalCostByKind hCost qKind := by
  simp [mapTwoStageCostedReduction, TwoStageCostedReduction.totalCostByKind, mapComp_cost,
    HI.uCost_eq, HC.codecCost_eq]

theorem mapTwoStageCostedReduction_costBoundedByKind
    (R : TwoStageCostedReduction O₁ I₁ G C₁ .unit .unit .bool ch₁ .bool .bool)
    (hSurj : Function.Surjective (toVal H.fSort H.toDen R.σ))
    {n : ℕ} {kind : κ → Fin n} {qKind : Fin n → ℕ} {B : ℕ} (hBnd : R.CostBoundedByKind kind qKind B) :
    (mapTwoStageCostedReduction H HI HC hch R).CostBoundedByKind kind qKind B :=
  let ⟨hCost, hValid, hLe⟩ := hBnd
  ⟨hCost, mapTwoStageCostedReduction_validKindCosts H HI HC hch R hSurj kind hCost hValid,
    (mapTwoStageCostedReduction_totalCostByKind H HI HC hch R hCost qKind).trans_le hLe⟩

theorem mapTwoStageCostedReduction_gRed2CostByKind (w₁ : I₁.Tag → ℕ) (ws₁ : I₁.smp.Samp → ℕ)
    (w₂ : I₂.Tag → ℕ) (ws₂ : I₂.smp.Samp → ℕ)
    (hw : ∀ g, w₂ (HI.fTag g) = w₁ g) (hws : ∀ s, ws₂ (HI.fSamp s) = ws₁ s)
    (R : TwoStageCostedReduction O₁ I₁ G C₁ .unit .unit .bool ch₁ .bool .bool)
    (hSurj : Function.Surjective (toVal H.fSort H.toDen R.σ))
    {n : ℕ} {kind : κ → Fin n} {qKind : Fin n → ℕ} {qOut costBudget : ℕ}
    (h : GRed2CostByKind R w₁ ws₁ kind qKind qOut costBudget) :
    GRed2CostByKind (mapTwoStageCostedReduction H HI HC hch R) w₂ ws₂ kind qKind qOut costBudget :=
  ⟨mapTwoStageCostedReduction_costBoundedByKind H HI HC hch R hSurj h.1,
    (mapTwoStageCostedReduction_stage1Queries H HI HC hch w₁ ws₁ w₂ ws₂ hw hws R).trans h.2.1,
    (mapTwoStageCostedReduction_totalQueries H HI HC hch w₁ ws₁ w₂ ws₂ hw hws R _).trans_le h.2.2⟩

end KindRed2

end CostAtAndKinds

end Homomorphism

@[expose] def ιSort : E2ESort → AtomicSort
  | .pbytes w => .pbytes w | .pu32 => .pu32 | .bytes w => .bytes w | .u8 => .u8
  | .u32 => .u32 | .u64 => .u64 | .bv128 => .bv128 | .bv256 => .bv256 | .bv512 => .bv512
  | .fin n => .fin n | .pk => .pk | .idKey => .idKey | .plain => .plain
  | .ghostSt => .ghostSt | .binSt => .binSt

@[expose] def toDen (ℓ : ℕ) (Pt : Type) : (b : E2ESort) → (e2eSig ℓ).den b → (atomicSig ℓ Pt).den (ιSort b)
  | .pbytes _, x | .pu32, x | .bytes _, x | .u8, x | .u32, x | .u64, x | .bv128, x
  | .bv256, x | .bv512, x | .fin _, x | .pk, x | .idKey, x | .plain, x | .ghostSt, x
  | .binSt, x => x

@[expose] def ιUnifBase : E2EUnifBase → AtomicBaseUnif
  | .bv256 => .bv256 | .bv512 => .bv512

@[expose] def ιSamp : _root_.ReductionDsl.UniformSamplerTag E2EUnifBase →
    _root_.ReductionDsl.UniformSamplerTag AtomicBaseUnif
  | .bool => .bool | .index N => .index N | .base b => .base (ιUnifBase b)

@[expose] def ιPureOp : E2EPureOp → AtomicPureOp
  | .pbytesLit w v => .pbytesLit w v | .pbytesCat m n => .pbytesCat m n
  | .pbytesCons b w => .pbytesCons b w | .pbytesWiden w d => .pbytesWiden w d
  | .pbytesTakeK w k => .pbytesTakeK w k | .pbytesTake w => .pbytesTake w
  | .pbytesDrop w => .pbytesDrop w | .pbytesLen w => .pbytesLen w | .pbytesEq m n => .pbytesEq m n
  | .bytesLit w v => .bytesLit w v | .bytesCat m n => .bytesCat m n
  | .bytesCons b w => .bytesCons b w | .bytesWiden w d => .bytesWiden w d
  | .bytesTakeK w k => .bytesTakeK w k | .bytesTake w => .bytesTake w
  | .bytesDrop w => .bytesDrop w | .bytesLen w => .bytesLen w | .bytesEq m n => .bytesEq m n
  | .bytesLtOp m n => .bytesLtOp m n | .pbytesToBytes w => .pbytesToBytes w
  | .bytesToPbytes w => .bytesToPbytes w | .pu32Lit k => .pu32Lit k | .pu32OfNat => .pu32OfNat
  | .pu32ToNat => .pu32ToNat | .pu32Eq => .pu32Eq | .pu32ToU32 => .pu32ToU32
  | .u32ToPu32 => .u32ToPu32 | .u8Lit v => .u8Lit v | .u8OfNat => .u8OfNat | .u8ToNat => .u8ToNat
  | .u8Eq => .u8Eq | .u8Lt => .u8Lt | .u32Lit v => .u32Lit v | .u32OfNat => .u32OfNat
  | .u32ToNat => .u32ToNat | .u32Eq => .u32Eq | .u32Lt => .u32Lt | .u32Add => .u32Add
  | .u32Sub => .u32Sub | .u32BeBytes => .u32BeBytes | .u64Lit v => .u64Lit v
  | .u64OfNat => .u64OfNat | .u64ToNat => .u64ToNat | .u64Eq => .u64Eq | .u64Lt => .u64Lt
  | .u64Add => .u64Add | .u64Sub => .u64Sub | .u64Trunc8 => .u64Trunc8 | .finVal n => .finVal n
  | .finEq n => .finEq n | .bv128Eq => .bv128Eq | .bv256Lit v => .bv256Lit v
  | .bv256Eq => .bv256Eq | .bv256ToPbytes32 => .bv256ToPbytes32
  | .pbytesToBv256 => .pbytesToBv256 | .bv256ToBytes32 => .bv256ToBytes32
  | .bytesToBv256 => .bytesToBv256 | .bv512Lit v => .bv512Lit v
  | .bv512ToBytes64 => .bv512ToBytes64 | .idKeyOfPbytes => .idKeyOfPbytes
  | .idKeySerialize => .idKeySerialize | .idKeyEq => .idKeyEq | .pkOfPbytes => .pkOfPbytes
  | .pkDeserialize => .pkDeserialize | .pkSerialize => .pkSerialize | .pkEq => .pkEq
  | .plainDefault => .plainDefault | .plainToBytes => .plainToBytes
  | .bytesToPlain => .bytesToPlain | .plainEq => .plainEq
  | .checkShortCiphertext => .checkShortCiphertext | .parsePreKeyWire => .parsePreKeyWire
  | .partneredInnerBytes => .partneredInnerBytes | .wireInnerBytes => .wireInnerBytes
  | .splitWhisperWire => .splitWhisperWire | .isValidSignalWire => .isValidSignalWire
  | .signalMsgParse => .signalMsgParse | .wrapWhisperWire => .wrapWhisperWire
  | .wrapPreKeyWire => .wrapPreKeyWire | .spqrParsePreamble => .spqrParsePreamble
  | .spqrAssembleMsg => .spqrAssembleMsg | .spqrStateSplit => .spqrStateSplit
  | .spqrStateJoin => .spqrStateJoin | .ghostStateSplit => .ghostStateSplit
  | .ghostStateJoin => .ghostStateJoin | .encodeSessionRecord => .encodeSessionRecord

@[expose] def ιCurveCheckOp : CryptoVerification.E2E.Costed.E2ECurveCheckOp → AtomicCurveCheckOp
  | .decEncCheck => .decEncCheck | .checkRatchetKeyOnCurve => .checkRatchetKeyOnCurve

@[expose] def ιAdapterOp {ℓ : ℕ} {Pt : Type} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    (e2eAdapterOps ℓ decT encT).Op → (atomicAdapterOps ℓ decT encT).Op
  | .inl o => .inl (ιPureOp o) | .inr cc => .inr (ιCurveCheckOp cc)

@[expose] def ιE2EOp {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives} {C : Crypto} {K : MlKem}
    {decT : PublicKey → Option Pt} {encT : Pt → PublicKey} :
    (e2eOps ℓ P C K decT encT).Op → (atomicE2EOps ℓ P C K decT encT).Op
  | .inl o => .inl (.inl (ιPureOp o))
  | .inr (.inl cc) => .inl (.inr (ιCurveCheckOp cc))
  | .inr (.inr c) =>
    match c with
    | .x25519 => .inr (.inr (.inr (.inr .x25519)))
    | .x25519Base => .inr (.inr (.inr (.inr .x25519Base)))
    | .pow8 => .inr (.inr (.inr (.inr .pow8)))
    | .isCanonical => .inr (.inr (.inr (.inr .isCanonical)))
    | .sigSign => .inr (.inr (.inr (.inr .sigSign)))
    | .sigVerify => .inr (.inr (.inr (.inr .sigVerify)))
    | .kemKeyGen => .inr (.inr (.inr (.inr .kemKeyGen)))
    | .kemEncaps => .inr (.inr (.inr (.inr .kemEncaps)))
    | .kemDecaps => .inr (.inr (.inr (.inr .kemDecaps)))
    | .hkdfDerive96 => .inr (.inr (.inr (.inr .hkdfDerive96)))
    | .sessionKeyPairGen => .inr (.inr (.inl .sessionKeyPairGen))
    | .sessionRootCreateChain => .inr (.inr (.inl .sessionRootCreateChain))
    | .chainStep => .inr (.inr (.inl .chainStep))
    | .deriveMsgKeys => .inr (.inr (.inl .deriveMsgKeys))
    | .aes256CbcEnc => .inr (.inr (.inl .aes256CbcEnc))
    | .aes256CbcDec => .inr (.inr (.inl .aes256CbcDec))
    | .signalMsgEncode => .inr (.inr (.inl .signalMsgEncode))
    | .signalMsgVerifyMac => .inr (.inr (.inl .signalMsgVerifyMac))
    | .spqrV1InitOp => .inr (.inr (.inr (.inl .spqrV1InitOp)))
    | .spqrNegotiateInit => .inr (.inr (.inr (.inl .spqrNegotiateInit)))
    | .spqrBraidSend => .inr (.inr (.inr (.inl .spqrBraidSend)))
    | .spqrBraidRecv => .inr (.inr (.inr (.inl .spqrBraidRecv)))
    | .spqrChainFromVn => .inr (.inr (.inr (.inl .spqrChainFromVn)))
    | .spqrChainAddEpoch => .inr (.inr (.inr (.inl .spqrChainAddEpoch)))
    | .spqrChainNextKey => .inr (.inr (.inr (.inl .spqrChainNextKey)))

theorem atomic_e2eReadProstVarint_eq : ∀ bs : List (BitVec 8),
    _root_.ReductionDsl.e2eReadProstVarint bs = CryptoVerification.E2E.Costed.e2eReadProstVarint bs
  | [] => rfl
  | _ :: rest => by
    simp only [_root_.ReductionDsl.e2eReadProstVarint,
      CryptoVerification.E2E.Costed.e2eReadProstVarint, atomic_e2eReadProstVarint_eq rest]

theorem atomic_e2eDecodePreKeyMsg_eq (c : Bytes) :
    _root_.ReductionDsl.e2eDecodePreKeyMsg c = CryptoVerification.E2E.Costed.e2eDecodePreKeyMsg c := by
  have hraw : _root_.ReductionDsl.e2eDecodePreKeyRaw c =
      CryptoVerification.E2E.Costed.e2eDecodePreKeyRaw c := by
    unfold _root_.ReductionDsl.e2eDecodePreKeyRaw CryptoVerification.E2E.Costed.e2eDecodePreKeyRaw
      _root_.ReductionDsl.e2eParseOptPreKeyId CryptoVerification.E2E.Costed.e2eParseOptPreKeyId
      _root_.ReductionDsl.e2eParseDjbKeyField CryptoVerification.E2E.Costed.e2eParseDjbKeyField
      _root_.ReductionDsl.e2eParseInnerMsgField CryptoVerification.E2E.Costed.e2eParseInnerMsgField
      _root_.ReductionDsl.e2eParseUint32Field CryptoVerification.E2E.Costed.e2eParseUint32Field
      _root_.ReductionDsl.e2eParseKyberCtField CryptoVerification.E2E.Costed.e2eParseKyberCtField
    simp only [funext atomic_e2eReadProstVarint_eq]; rfl
  unfold _root_.ReductionDsl.e2eDecodePreKeyMsg CryptoVerification.E2E.Costed.e2eDecodePreKeyMsg
  rw [hraw]; rfl

theorem atomic_splitSpqrPrev_eq : ∀ (fuel : ℕ) (bs : Bytes),
    _root_.ReductionDsl.splitSpqrPrev fuel bs = CryptoVerification.E2E.Costed.splitSpqrPrev fuel bs
  | 0, _ => rfl
  | fuel + 1, bs => by
    simp only [_root_.ReductionDsl.splitSpqrPrev, CryptoVerification.E2E.Costed.splitSpqrPrev,
      atomic_splitSpqrPrev_eq fuel (bs.drop 36)]; rfl

theorem atomic_e2eRecordExtras_eq :
    _root_.ReductionDsl.e2eRecordExtras = CryptoVerification.E2E.Costed.e2eRecordExtras := by
  funext _ _ _ _ p; cases p <;> rfl

abbrev toAtomicVal (ℓ : ℕ) (Pt : Type) : (t : Ty (e2eSig ℓ)) → t.denote →
    (mapTy (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ Pt) ιSort t).denote :=
  toVal (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ Pt) ιSort (toDen ℓ Pt)

theorem mapTy_ιSort_denote (ℓ : ℕ) (Pt : Type) : (t : Ty (e2eSig ℓ)) →
    (mapTy (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ Pt) ιSort t).denote = t.denote
  | .base b => by cases b <;> rfl
  | .unit | .bool | .nat => rfl
  | .opt t => congrArg Option (mapTy_ιSort_denote ℓ Pt t)
  | .prod t u => congrArg₂ Prod (mapTy_ιSort_denote ℓ Pt t) (mapTy_ιSort_denote ℓ Pt u)
  | .sum t u => congrArg₂ Sum (mapTy_ιSort_denote ℓ Pt t) (mapTy_ιSort_denote ℓ Pt u)
  | .list t => congrArg List (mapTy_ιSort_denote ℓ Pt t)
  | .tbl t => congrArg (fun α => ℕ → α) (mapTy_ιSort_denote ℓ Pt t)

theorem cast_option_map {α β : Type} (h : β = α) (f : α → β)
    (hf : ∀ a, cast h (f a) = a) (x : Option α) : cast (congrArg Option h) (x.map f) = x := by
  cases h; cases x with | none => rfl | some a => exact congrArg some (hf a)

theorem cast_prod_mk {α₁ α₂ β₁ β₂ : Type} (h₁ : β₁ = α₁) (h₂ : β₂ = α₂) (x₁ : β₁) (x₂ : β₂) :
    cast (congrArg₂ Prod h₁ h₂) (x₁, x₂) = (cast h₁ x₁, cast h₂ x₂) := by cases h₁; cases h₂; rfl

theorem cast_sum_map {α₁ α₂ β₁ β₂ : Type} (h₁ : β₁ = α₁) (h₂ : β₂ = α₂)
    (f₁ : α₁ → β₁) (f₂ : α₂ → β₂) (hf₁ : ∀ a, cast h₁ (f₁ a) = a) (hf₂ : ∀ b, cast h₂ (f₂ b) = b)
    (x : α₁ ⊕ α₂) : cast (congrArg₂ Sum h₁ h₂) (Sum.map f₁ f₂ x) = x := by
  cases h₁; cases h₂
  cases x with | inl a => exact congrArg Sum.inl (hf₁ a) | inr b => exact congrArg Sum.inr (hf₂ b)

theorem cast_list_map {α β : Type} (h : β = α) (f : α → β)
    (hf : ∀ a, cast h (f a) = a) (xs : List α) : cast (congrArg List h) (xs.map f) = xs := by
  cases h; induction xs with | nil => rfl | cons a _ ih => exact congrArg₂ List.cons (hf a) ih

theorem cast_tbl_map {α β : Type} (h : β = α) (f : α → β)
    (hf : ∀ a, cast h (f a) = a) (m : ℕ → α) :
    cast (congrArg (fun γ => ℕ → γ) h) (fun i => f (m i)) = m := by
  cases h; funext i; exact hf (m i)

theorem cast_toVal_ιSort (ℓ : ℕ) (Pt : Type) : (t : Ty (e2eSig ℓ)) → (x : t.denote) →
    cast (mapTy_ιSort_denote ℓ Pt t) (toAtomicVal ℓ Pt t x) = x
  | .base b, _ => by cases b <;> rfl
  | .unit, _ | .bool, _ | .nat, _ => rfl
  | .opt t, x => cast_option_map (mapTy_ιSort_denote ℓ Pt t) _ (cast_toVal_ιSort ℓ Pt t) x
  | .prod t u, (x, y) => by
    dsimp only [toAtomicVal, toVal]
    rw [cast_prod_mk (mapTy_ιSort_denote ℓ Pt t) (mapTy_ιSort_denote ℓ Pt u),
      cast_toVal_ιSort ℓ Pt t x, cast_toVal_ιSort ℓ Pt u y]
  | .sum t u, x =>
    cast_sum_map (mapTy_ιSort_denote ℓ Pt t) (mapTy_ιSort_denote ℓ Pt u) _ _
      (cast_toVal_ιSort ℓ Pt t) (cast_toVal_ιSort ℓ Pt u) x
  | .list t, xs => cast_list_map (mapTy_ιSort_denote ℓ Pt t) _ (cast_toVal_ιSort ℓ Pt t) xs
  | .tbl t, m => cast_tbl_map (mapTy_ιSort_denote ℓ Pt t) _ (cast_toVal_ιSort ℓ Pt t) m

private theorem cast_inj_local {α β : Type} (h : α = β) {u v : α} (huv : cast h u = cast h v) :
    u = v := by cases h; exact huv

theorem toAtomicVal_surjective (ℓ : ℕ) (Pt : Type) (t : Ty (e2eSig ℓ)) :
    Function.Surjective (toAtomicVal ℓ Pt t) := fun y =>
  ⟨cast (mapTy_ιSort_denote ℓ Pt t) y,
    cast_inj_local (mapTy_ιSort_denote ℓ Pt t) (cast_toVal_ιSort ℓ Pt t _)⟩

theorem castDen_toVal_ιSort_heq (ℓ : ℕ) (Pt : Type) (t : Ty (e2eSig ℓ)) {t' : Ty (atomicSig ℓ Pt)}
    (h : mapTy (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ Pt) ιSort t = t') (x : t.denote) :
    HEq (castDen h (toVal (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ Pt) ιSort (toDen ℓ Pt) t x)) x := by
  cases h; simp only [castDen_self]
  exact (cast_heq (mapTy_ιSort_denote ℓ Pt t) (toAtomicVal ℓ Pt t x)).symm.trans
    (heq_of_eq (cast_toVal_ιSort ℓ Pt t x))

theorem castDen_toVal_ιSort_eq_cast (ℓ : ℕ) (Pt : Type) (t : Ty (e2eSig ℓ))
    {t' : Ty (atomicSig ℓ Pt)} (h : mapTy (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ Pt) ιSort t = t')
    (hD : t.denote = t'.denote) (x : t.denote) :
    castDen h (toVal (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ Pt) ιSort (toDen ℓ Pt) t x) = cast hD x :=
  eq_of_heq ((castDen_toVal_ιSort_heq ℓ Pt t h x).trans (cast_heq hD x).symm)

private theorem op_eval_hom_eq (ℓ : ℕ) (Pt : Type)
    {dom₁ cod₁ : Ty (e2eSig ℓ)} {dom₂ cod₂ : Ty (atomicSig ℓ Pt)}
    (hdom : mapTy (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ Pt) ιSort dom₁ = dom₂)
    (hcod : mapTy (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ Pt) ιSort cod₁ = cod₂)
    (hdomD : dom₁.denote = dom₂.denote) (hcodD : cod₁.denote = cod₂.denote)
    (f₁ : dom₁.denote → cod₁.denote) (f₂ : dom₂.denote → cod₂.denote) (x : dom₁.denote)
    (hf : f₂ (cast hdomD x) = cast hcodD (f₁ x)) :
    f₂ (castDen hdom (toVal (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ Pt) ιSort (toDen ℓ Pt) dom₁ x)) =
      castDen hcod (toVal (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ Pt) ιSort (toDen ℓ Pt) cod₁ (f₁ x)) := by
  rw [castDen_toVal_ιSort_eq_cast ℓ Pt dom₁ hdom hdomD x,
      castDen_toVal_ιSort_eq_cast ℓ Pt cod₁ hcod hcodD (f₁ x)]
  exact hf

theorem atomic_spqrDirToV_eq (ℓ : ℕ) (Pt : Type)
    (d : CryptoVerification.LibsignalSpqrV1.EpochDirectionPB) :
    _root_.ReductionDsl.spqrDirToV (ℓ := ℓ) (Pt := Pt) d =
      CryptoVerification.E2E.Costed.spqrDirToV (ℓ := ℓ) d :=
  congrArg (fun p => (d.ctr, (d.next.take 64, p))) (atomic_splitSpqrPrev_eq 2201 d.prev)

theorem atomic_spqrChainToV_eq (ℓ : ℕ) (Pt : Type)
    (c : CryptoVerification.LibsignalSpqrV1.ChainPB) :
    _root_.ReductionDsl.spqrChainToV (ℓ := ℓ) (Pt := Pt) c =
      CryptoVerification.E2E.Costed.spqrChainToV (ℓ := ℓ) c :=
  congrArg (fun dirF =>
    let links := (c.links.take 4).map fun lk => (lk.send.map dirF, lk.recv.map dirF)
    (c.direction, (c.currentEpoch, (links, (c.nextRoot.take 64, (c.sendEpoch,
      c.params.map _root_.ReductionDsl.spqrParamsToV))))))
    (funext (atomic_spqrDirToV_eq ℓ Pt))

theorem pureOp_dom_eq (ℓ : ℕ) (Pt : Type) (o : E2EPureOp) :
    mapTy (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ Pt) ιSort ((e2ePureOps ℓ).dom o) =
      (atomicPureOps ℓ Pt).dom (ιPureOp o) := by cases o <;> rfl

theorem pureOp_cod_eq (ℓ : ℕ) (Pt : Type) (o : E2EPureOp) :
    mapTy (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ Pt) ιSort ((e2ePureOps ℓ).cod o) =
      (atomicPureOps ℓ Pt).cod (ιPureOp o) := by cases o <;> rfl

theorem pureOp_cost_eq (ℓ : ℕ) (Pt : Type) (o : E2EPureOp) :
    (atomicPureOps ℓ Pt).cost (ιPureOp o) = (e2ePureOps ℓ).cost o := by cases o <;> rfl

theorem pureOp_opSize_eq (ℓ : ℕ) (Pt : Type) (o : E2EPureOp) :
    (atomicPureOps ℓ Pt).opSize (ιPureOp o) = (e2ePureOps ℓ).opSize o := by cases o <;> rfl

private theorem atomic_spqrSplitEval_eq (ℓ : ℕ) (Pt : Type) (x : Bytes) :
    _root_.ReductionDsl.spqrSplitEval (ℓ := ℓ) (Pt := Pt) x =
      CryptoVerification.E2E.Costed.spqrSplitEval (ℓ := ℓ) x := by
  unfold _root_.ReductionDsl.spqrSplitEval CryptoVerification.E2E.Costed.spqrSplitEval
  have hvn : _root_.ReductionDsl.spqrVnToV (ℓ := ℓ) (Pt := Pt) =
      CryptoVerification.E2E.Costed.spqrVnToV (ℓ := ℓ) := by funext vn; cases vn.chainParams <;> rfl
  rw [hvn, show _root_.ReductionDsl.spqrChainToV (ℓ := ℓ) (Pt := Pt) =
    CryptoVerification.E2E.Costed.spqrChainToV (ℓ := ℓ) from funext (atomic_spqrChainToV_eq ℓ Pt)]
  cases CryptoVerification.LibsignalSpqrV1.Proto.spqrDecodeState x with
  | error _ => rfl
  | ok st => cases st.inner with | none => rfl | some i => cases i; rfl

private theorem atomic_spqrJoinEval_eq (ℓ : ℕ) (Pt : Type)
    (x : (CryptoVerification.E2E.Costed.spqrStatePartsT (ℓ := ℓ)).denote) :
    _root_.ReductionDsl.spqrJoinEval (ℓ := ℓ) (Pt := Pt) x =
      CryptoVerification.E2E.Costed.spqrJoinEval (ℓ := ℓ) x := by
  rcases x with ⟨v1?, vn?, ch?⟩
  unfold _root_.ReductionDsl.spqrJoinEval CryptoVerification.E2E.Costed.spqrJoinEval; dsimp only
  apply congrArg (List.take (32 * 11000))
  rcases v1? with _ | _ <;> rcases vn? with _ | _ <;> rcases ch? with _ | _ <;> rfl

private theorem atomic_e2eEncodeSessionRecord_eq (ℓ : ℕ) (Pt : Type)
    (x : ((e2ePureOps ℓ).dom .encodeSessionRecord).denote) :
    _root_.ReductionDsl.e2eEncodeSessionRecord (ℓ := ℓ) (Pt := Pt) x =
      CryptoVerification.E2E.Costed.e2eEncodeSessionRecord (ℓ := ℓ) x := by
  rcases x with ⟨⟨regIdA, regIdB, bobReg, hdr⟩, g⟩
  have hbs : CryptoVerification.E2E.binStateOfUnderExtras
        (_root_.ReductionDsl.e2eRecordExtras regIdA regIdB bobReg
          (_root_.ReductionDsl.hdrOfV (ℓ := ℓ) (Pt := Pt) hdr)) g =
      CryptoVerification.E2E.binStateOfUnderExtras
        (CryptoVerification.E2E.Costed.e2eRecordExtras regIdA regIdB bobReg
          (CryptoVerification.E2E.Costed.hdrOfV (ℓ := ℓ) hdr)) g := by
    rw [atomic_e2eRecordExtras_eq]; rfl
  exact congrArg (fun bs : BinState => { bs with bytes := bs.bytes.take (32 * 24000) }) hbs

private abbrev pureOpEvalProp (ℓ : ℕ) (Pt : Type) (o : E2EPureOp) : Prop :=
  ∀ x : ((e2ePureOps ℓ).dom o).denote,
    (atomicPureOps ℓ Pt).eval (ιPureOp o)
      (castDen (pureOp_dom_eq ℓ Pt o)
        (toVal (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ Pt) ιSort (toDen ℓ Pt) ((e2ePureOps ℓ).dom o) x)) =
      castDen (pureOp_cod_eq ℓ Pt o)
        (toVal (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ Pt) ιSort (toDen ℓ Pt)
          ((e2ePureOps ℓ).cod o) ((e2ePureOps ℓ).eval o x))

private theorem pureOp_eval_eq_lo1 (ℓ : ℕ) (Pt : Type) (o : E2EPureOp) (h : o.ctorIdx < 20) :
    pureOpEvalProp ℓ Pt o := by
  intro x
  cases o <;> first
    | (dsimp only [E2EPureOp.ctorIdx] at h; exact absurd h (by decide))
    | exact op_eval_hom_eq ℓ Pt (pureOp_dom_eq ℓ Pt _) (pureOp_cod_eq ℓ Pt _) rfl rfl _ _ x rfl

private theorem pureOp_eval_eq_lo2 (ℓ : ℕ) (Pt : Type) (o : E2EPureOp)
    (h1 : 20 ≤ o.ctorIdx) (h2 : o.ctorIdx < 40) : pureOpEvalProp ℓ Pt o := by
  intro x
  cases o <;> first
    | (dsimp only [E2EPureOp.ctorIdx] at h1 h2; omega)
    | exact op_eval_hom_eq ℓ Pt (pureOp_dom_eq ℓ Pt _) (pureOp_cod_eq ℓ Pt _) rfl rfl _ _ x rfl

private theorem pureOp_eval_eq_mid (ℓ : ℕ) (Pt : Type) (o : E2EPureOp)
    (h1 : 40 ≤ o.ctorIdx) (h2 : o.ctorIdx < 70) : pureOpEvalProp ℓ Pt o := by
  intro x
  cases o <;> first
    | (dsimp only [E2EPureOp.ctorIdx] at h1 h2; omega)
    | exact op_eval_hom_eq ℓ Pt (pureOp_dom_eq ℓ Pt _) (pureOp_cod_eq ℓ Pt _) rfl rfl _ _ x rfl

private theorem pureOp_eval_eq_hi (ℓ : ℕ) (Pt : Type) (o : E2EPureOp) (h : 70 ≤ o.ctorIdx) :
    pureOpEvalProp ℓ Pt o := by
  intro x
  cases o <;> first
    | (dsimp only [E2EPureOp.ctorIdx] at h; exact absurd h (by decide))
    | refine op_eval_hom_eq ℓ Pt (pureOp_dom_eq ℓ Pt _) (pureOp_cod_eq ℓ Pt _) rfl rfl
        ((e2ePureOps ℓ).eval _) ((atomicPureOps ℓ Pt).eval (ιPureOp _)) x ?_
  case checkShortCiphertext => rcases x with ⟨_, _ | _⟩ <;> rfl
  case splitWhisperWire => rcases x with _ | ⟨_, _⟩ <;> rfl
  case parsePreKeyWire =>
    exact congrArg (Option.map fun m => (m.regId,
      (_root_.ReductionDsl.hdrV (_root_.ReductionDsl.e2eHdrOfPreKeyMsg m), m.inner.take x.length)))
      (atomic_e2eDecodePreKeyMsg_eq x)
  case partneredInnerBytes =>
    rcases x with ⟨bobAcc, regIdA, hdr, c⟩
    change _root_.ReductionDsl.e2ePartneredInnerBytes bobAcc regIdA (_root_.ReductionDsl.hdrOfV hdr) c =
      CryptoVerification.E2E.Costed.e2ePartneredInnerBytes bobAcc regIdA
        (CryptoVerification.E2E.Costed.hdrOfV hdr) c
    simp only [_root_.ReductionDsl.e2ePartneredInnerBytes,
      CryptoVerification.E2E.Costed.e2ePartneredInnerBytes, atomic_e2eDecodePreKeyMsg_eq]; rfl
  case wireInnerBytes =>
    change _root_.ReductionDsl.e2eWireInnerBytes x = CryptoVerification.E2E.Costed.e2eWireInnerBytes x
    simp only [_root_.ReductionDsl.e2eWireInnerBytes,
      CryptoVerification.E2E.Costed.e2eWireInnerBytes, atomic_e2eDecodePreKeyMsg_eq]; rfl
  case wrapPreKeyWire =>
    rcases x with ⟨regIdA, hdr, inner⟩
    have hexp : _root_.ReductionDsl.e2eExpectedPreKeyMsg regIdA
          (_root_.ReductionDsl.hdrOfV (ℓ := ℓ) (Pt := Pt) hdr) inner =
        CryptoVerification.E2E.Costed.e2eExpectedPreKeyMsg regIdA
          (CryptoVerification.E2E.Costed.hdrOfV (ℓ := ℓ) hdr) inner := rfl
    change (if inner.isEmpty then [] else (CryptoVerification.E2E.wirePrekey ::
      (_root_.ReductionDsl.e2eExpectedPreKeyMsg regIdA (_root_.ReductionDsl.hdrOfV hdr) inner).bytes).take
        (32 * (2 * (ℓ / 32) + 84))) =
      (if inner.isEmpty then [] else (CryptoVerification.E2E.wirePrekey ::
        (CryptoVerification.E2E.Costed.e2eExpectedPreKeyMsg regIdA
          (CryptoVerification.E2E.Costed.hdrOfV hdr) inner).bytes).take (32 * (2 * (ℓ / 32) + 84)))
    rw [hexp]
  case spqrStateSplit => exact atomic_spqrSplitEval_eq ℓ Pt x
  case spqrStateJoin => exact atomic_spqrJoinEval_eq ℓ Pt x
  case ghostStateSplit => cases x.party <;> rfl
  case ghostStateJoin => cases x.1 <;> rfl
  case encodeSessionRecord => exact atomic_e2eEncodeSessionRecord_eq ℓ Pt x
  all_goals rfl

theorem pureOp_eval_eq (ℓ : ℕ) (Pt : Type) (o : E2EPureOp) (x : ((e2ePureOps ℓ).dom o).denote) :
    (atomicPureOps ℓ Pt).eval (ιPureOp o)
        (castDen (pureOp_dom_eq ℓ Pt o)
          (toVal (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ Pt) ιSort (toDen ℓ Pt) ((e2ePureOps ℓ).dom o) x)) =
      castDen (pureOp_cod_eq ℓ Pt o)
        (toVal (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ Pt) ιSort (toDen ℓ Pt)
          ((e2ePureOps ℓ).cod o) ((e2ePureOps ℓ).eval o x)) := by
  by_cases h0 : o.ctorIdx < 20
  · exact pureOp_eval_eq_lo1 ℓ Pt o h0 x
  · by_cases h1 : o.ctorIdx < 40
    · exact pureOp_eval_eq_lo2 ℓ Pt o (Nat.le_of_not_lt h0) h1 x
    · by_cases h2 : o.ctorIdx < 70
      · exact pureOp_eval_eq_mid ℓ Pt o (Nat.le_of_not_lt h1) h2 x
      · exact pureOp_eval_eq_hi ℓ Pt o (Nat.le_of_not_lt h2) x

theorem curveCheckOp_dom_eq (ℓ : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (cc : CryptoVerification.E2E.Costed.E2ECurveCheckOp) :
    mapTy (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ Pt) ιSort ((e2eCurveCheckOps ℓ decT encT).dom cc) =
      (_root_.ReductionDsl.atomicCurveCheckOps ℓ decT encT).dom (ιCurveCheckOp cc) := by
  cases cc <;> rfl

theorem curveCheckOp_cod_eq (ℓ : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (cc : CryptoVerification.E2E.Costed.E2ECurveCheckOp) :
    mapTy (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ Pt) ιSort ((e2eCurveCheckOps ℓ decT encT).cod cc) =
      (_root_.ReductionDsl.atomicCurveCheckOps ℓ decT encT).cod (ιCurveCheckOp cc) := by
  cases cc <;> rfl

theorem curveCheckOp_eval_eq (ℓ : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (cc : CryptoVerification.E2E.Costed.E2ECurveCheckOp)
    (x : ((e2eCurveCheckOps ℓ decT encT).dom cc).denote) :
    (_root_.ReductionDsl.atomicCurveCheckOps ℓ decT encT).eval (ιCurveCheckOp cc)
        (castDen (curveCheckOp_dom_eq ℓ decT encT cc)
          (toVal (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ Pt) ιSort (toDen ℓ Pt)
            ((e2eCurveCheckOps ℓ decT encT).dom cc) x)) =
      castDen (curveCheckOp_cod_eq ℓ decT encT cc)
        (toVal (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ Pt) ιSort (toDen ℓ Pt)
          ((e2eCurveCheckOps ℓ decT encT).cod cc) ((e2eCurveCheckOps ℓ decT encT).eval cc x)) := by
  cases cc <;> rfl

@[expose] def adapterOpsHom (ℓ : ℕ) {Pt : Type}
    (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    OpsHom (e2eSig ℓ) (atomicSig ℓ Pt) (e2eAdapterOps ℓ decT encT)
      (atomicAdapterOps ℓ decT encT) where
  fSort := ιSort
  toDen := toDen ℓ Pt
  fOp := ιAdapterOp
  dom_eq := by rintro (o | cc); exact pureOp_dom_eq ℓ Pt o; exact curveCheckOp_dom_eq ℓ decT encT cc
  cod_eq := by rintro (o | cc); exact pureOp_cod_eq ℓ Pt o; exact curveCheckOp_cod_eq ℓ decT encT cc
  cost_eq := by rintro (o | cc); exact pureOp_cost_eq ℓ Pt o; cases cc <;> rfl
  opSize_eq := by rintro (o | cc); exact pureOp_opSize_eq ℓ Pt o; cases cc <;> rfl
  eval_eq := by
    rintro (o | cc) x; exact pureOp_eval_eq ℓ Pt o x; exact curveCheckOp_eval_eq ℓ decT encT cc x

section E2EOpsHomSec

variable (ℓ : ℕ) {Pt : Type} (P : SignalPqxdh.Primitives) (C : Crypto) (K : MlKem)
  (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)

theorem e2eOp_dom_eq (o : (e2eOps ℓ P C K decT encT).Op) :
    mapTy (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ Pt) ιSort ((e2eOps ℓ P C K decT encT).dom o) =
      (atomicE2EOps ℓ P C K decT encT).dom (ιE2EOp o) := by
  rcases o with o | cc | c
  · exact pureOp_dom_eq ℓ Pt o
  · exact curveCheckOp_dom_eq ℓ decT encT cc
  · cases c <;> rfl

theorem e2eOp_cod_eq (o : (e2eOps ℓ P C K decT encT).Op) :
    mapTy (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ Pt) ιSort ((e2eOps ℓ P C K decT encT).cod o) =
      (atomicE2EOps ℓ P C K decT encT).cod (ιE2EOp o) := by
  rcases o with o | cc | c
  · exact pureOp_cod_eq ℓ Pt o
  · exact curveCheckOp_cod_eq ℓ decT encT cc
  · cases c <;> rfl

theorem e2eOp_cost_eq (o : (e2eOps ℓ P C K decT encT).Op) :
    (atomicE2EOps ℓ P C K decT encT).cost (ιE2EOp o) = (e2eOps ℓ P C K decT encT).cost o := by
  rcases o with o | cc | c
  · exact pureOp_cost_eq ℓ Pt o
  · cases cc <;> rfl
  · cases c <;> rfl

theorem e2eOp_opSize_eq (o : (e2eOps ℓ P C K decT encT).Op) :
    (atomicE2EOps ℓ P C K decT encT).opSize (ιE2EOp o) = (e2eOps ℓ P C K decT encT).opSize o := by
  rcases o with o | cc | c
  · exact pureOp_opSize_eq ℓ Pt o
  · cases cc <;> rfl
  · cases c <;> rfl

@[expose] def e2eOpsHom :
    OpsHom (e2eSig ℓ) (atomicSig ℓ Pt) (e2eOps ℓ P C K decT encT) (atomicE2EOps ℓ P C K decT encT) where
  fSort := ιSort
  toDen := toDen ℓ Pt
  fOp := ιE2EOp
  dom_eq := e2eOp_dom_eq ℓ P C K decT encT
  cod_eq := e2eOp_cod_eq ℓ P C K decT encT
  cost_eq := e2eOp_cost_eq ℓ P C K decT encT
  opSize_eq := e2eOp_opSize_eq ℓ P C K decT encT
  eval_eq := by
    rintro (o | cc | c) x
    · exact pureOp_eval_eq ℓ Pt o x
    · exact curveCheckOp_eval_eq ℓ decT encT cc x
    · cases c <;>
        refine op_eval_hom_eq ℓ Pt (e2eOp_dom_eq ℓ P C K decT encT _)
          (e2eOp_cod_eq ℓ P C K decT encT _) rfl rfl ((e2eOps ℓ P C K decT encT).eval _)
          ((atomicE2EOps ℓ P C K decT encT).eval (ιE2EOp _)) x ?_
      case spqrChainFromVn =>
        change _root_.ReductionDsl.spqrChainFromVnEval (ℓ := ℓ) (Pt := Pt) C.F x =
          CryptoVerification.E2E.Costed.spqrChainFromVnEval (ℓ := ℓ) C.F x
        unfold _root_.ReductionDsl.spqrChainFromVnEval CryptoVerification.E2E.Costed.spqrChainFromVnEval
        have hvn : _root_.ReductionDsl.spqrVnOfV (ℓ := ℓ) (Pt := Pt) x =
            CryptoVerification.E2E.Costed.spqrVnOfV (ℓ := ℓ) x := rfl
        rw [hvn]
        cases CryptoVerification.LibsignalSpqrV1.chainFromVersionNegotiation
            (CryptoVerification.LibsignalSpqrV1.spqrHkdfWith C.F)
            (CryptoVerification.E2E.Costed.spqrVnOfV (ℓ := ℓ) x) with
        | error _ => rfl
        | ok c => exact congrArg some (atomic_spqrChainToV_eq ℓ Pt c.intoPb)
      case spqrChainAddEpoch =>
        rcases x with ⟨ch, ep, sec⟩
        change _root_.ReductionDsl.spqrChainAddEpochEval (ℓ := ℓ) (Pt := Pt) C.F ch ep sec =
          CryptoVerification.E2E.Costed.spqrChainAddEpochEval (ℓ := ℓ) C.F ch ep sec
        unfold _root_.ReductionDsl.spqrChainAddEpochEval CryptoVerification.E2E.Costed.spqrChainAddEpochEval
        have hch : _root_.ReductionDsl.spqrChainOfV (ℓ := ℓ) (Pt := Pt) ch =
            CryptoVerification.E2E.Costed.spqrChainOfV (ℓ := ℓ) ch := rfl
        rw [hch]
        cases CryptoVerification.LibsignalSpqrV1.Chain.fromPb
            (CryptoVerification.E2E.Costed.spqrChainOfV (ℓ := ℓ) ch) with
        | error _ => rfl
        | ok c0 =>
          dsimp only
          cases c0.addEpoch (CryptoVerification.LibsignalSpqrV1.spqrHkdfWith C.F)
              ⟨ep, CryptoGames.HMAC.keyToBytes32 sec⟩ with
          | error _ => rfl
          | ok c1 => exact congrArg (fun v => (false, some v)) (atomic_spqrChainToV_eq ℓ Pt c1.intoPb)
      all_goals rfl

end E2EOpsHomSec

@[expose] def ιKeyIndTag : CryptoVerification.E2E.Costed.E2EKeyIndTag → _root_.ReductionDsl.E2EKeyIndTag
  | .keyInd => .keyInd

@[expose] def ιSessionTag : CryptoVerification.E2E.Costed.E2ESessionTag → _root_.ReductionDsl.E2ESessionTag
  | .tr => .tr | .ch => .ch | .dl => .dl | .ij => .ij | .cr => .cr

def ιAdapterTag : CryptoVerification.E2E.Costed.E2EAdapterTag → _root_.ReductionDsl.E2EAdapterTag
  | .ki => .ki | .ctl => .ctl | .tr => .tr | .ch => .ch | .dl => .dl | .ij => .ij | .cr => .cr

theorem atomic_sidV_eq {S : SignalPqxdh.Setup} (ℓ : ℕ) (Pt : Type) (sid : SignalPqxdh.SessionId S) :
    _root_.ReductionDsl.sidV (ℓ := ℓ) (Pt := Pt) sid = CryptoVerification.E2E.Costed.sidV (ℓ := ℓ) sid := by
  cases sid <;> rfl

theorem atomic_sidOfV_eq {S : SignalPqxdh.Setup} (ℓ : ℕ) (Pt : Type)
    (sid : (CryptoVerification.E2E.Costed.sidT (ℓ := ℓ) S).denote) :
    _root_.ReductionDsl.sidOfV (ℓ := ℓ) (Pt := Pt) (S := S) sid =
      CryptoVerification.E2E.Costed.sidOfV (ℓ := ℓ) (S := S) sid := by
  rcases sid with ⟨_, _⟩ | (⟨_, _⟩ | (⟨_, _, _⟩ | ⟨_, _, _⟩)) <;> rfl

theorem atomic_keyIndQenc_eq {S : SignalPqxdh.Setup} (ℓ : ℕ) (Pt : Type)
    (kq : SignalPqxdh.KeyIndQuery S) :
    _root_.ReductionDsl.keyIndQenc (ℓ := ℓ) (Pt := Pt) kq =
      CryptoVerification.E2E.Costed.keyIndQenc (ℓ := ℓ) kq := by
  cases kq <;> simp only [_root_.ReductionDsl.keyIndQenc,
    CryptoVerification.E2E.Costed.keyIndQenc, atomic_sidV_eq] <;> rfl

theorem atomic_keyIndQdec_eq {S : SignalPqxdh.Setup} (ℓ : ℕ) (Pt : Type)
    (q : (CryptoVerification.E2E.Costed.keyIndQT (ℓ := ℓ) S).denote) :
    _root_.ReductionDsl.keyIndQdec (ℓ := ℓ) (Pt := Pt) (S := S) q =
      CryptoVerification.E2E.Costed.keyIndQdec (ℓ := ℓ) (S := S) q := by
  rcases q with _ | (_ | (⟨_, _⟩ | (⟨_, _, _⟩ | (⟨_, _, _⟩ | (⟨_, _, _⟩ |
    (⟨_, _, _, _⟩ | (⟨_, _, _, _⟩ | (_ | (_ | (⟨⟩ | (_ | (_ | ⟨_, _⟩)))))))))))) <;>
    simp only [_root_.ReductionDsl.keyIndQdec, CryptoVerification.E2E.Costed.keyIndQdec,
      atomic_sidOfV_eq] <;> rfl

theorem atomic_keyIndRenc_eq (ℓ : ℕ) (Pt : Type) (r : SignalPqxdh.KeyIndResponse) :
    _root_.ReductionDsl.keyIndRenc (ℓ := ℓ) (Pt := Pt) r =
      CryptoVerification.E2E.Costed.keyIndRenc (ℓ := ℓ) r := by cases r <;> rfl

theorem atomic_keyIndRdec_eq (ℓ : ℕ) (Pt : Type)
    (r : (CryptoVerification.E2E.Costed.keyIndRT (ℓ := ℓ)).denote) :
    _root_.ReductionDsl.keyIndRdec (ℓ := ℓ) (Pt := Pt) r =
      CryptoVerification.E2E.Costed.keyIndRdec (ℓ := ℓ) r := by
  rcases r with ⟨⟩ | (⟨_, _⟩ | (_ | (⟨_, _⟩ | (_ | (_ | (⟨_, _⟩ |
    (⟨⟩ | (_ | (⟨_, _, _, _⟩ | _))))))))) <;> rfl

theorem atomic_recvResultEnc_eq (ℓ : ℕ) (Pt : Type) :
    _root_.ReductionDsl.recvResultEnc (ℓ := ℓ) (Pt := Pt) =
      CryptoVerification.E2E.Costed.recvResultEnc (ℓ := ℓ) := by funext rr; cases rr <;> rfl

theorem atomic_recvResultDec_eq (ℓ : ℕ) (Pt : Type) :
    _root_.ReductionDsl.recvResultDec (ℓ := ℓ) (Pt := Pt) =
      CryptoVerification.E2E.Costed.recvResultDec (ℓ := ℓ) := by
  funext rr; rcases rr with ⟨⟩ | ⟨_, _, _⟩ <;> rfl

theorem atomic_smQenc_eq {St : Type} (ℓ : ℕ) (Pt : Type)
    (sq : (CryptoGames.SM.spec St (CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes).Domain) :
    _root_.ReductionDsl.smQenc (ℓ := ℓ) (Pt := Pt) sq =
      CryptoVerification.E2E.Costed.smQenc (ℓ := ℓ) sq := by
  rcases sq with (((⟨p, _, _⟩ | ⟨p, _, _, _⟩) | ⟨p, _⟩) | ⟨p, _⟩) | p <;> cases p <;> rfl

theorem samp_hom_eq (ℓ : ℕ) (Pt : Type)
    (s : _root_.ReductionDsl.UniformSamplerTag E2EUnifBase)
    (hDom : mapTy (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ Pt) ιSort ((e2eSamplers ℓ).sDom s) =
      (atomicBaseSamplers ℓ Pt).sDom (ιSamp s))
    (hTy : mapTy (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ Pt) ιSort ((e2eSamplers ℓ).sTy s) =
      (atomicBaseSamplers ℓ Pt).sTy (ιSamp s))
    (x : ((e2eSamplers ℓ).sDom s).denote) :
    (atomicBaseSamplers ℓ Pt).samp (ιSamp s)
        (castDen hDom (toVal (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ Pt) ιSort (toDen ℓ Pt)
          ((e2eSamplers ℓ).sDom s) x)) =
      (fun y => castDen hTy (toVal (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ Pt) ιSort (toDen ℓ Pt)
        ((e2eSamplers ℓ).sTy s) y)) <$> (e2eSamplers ℓ).samp s x := by
  cases s with
  | bool | index _ => exact (id_map _).symm
  | base b => cases b <;> exact (id_map _).symm

private theorem cast_oracleComp_eq_map {ι : Type} {T : OracleSpec ι} {α β : Type}
    (h : α = β) (m : OracleComp T α) :
    cast (congrArg (OracleComp T) h) m = cast h <$> m := by cases h; exact (id_map m).symm

private theorem iface_query_hom_eq {ι : Type} {T : OracleSpec ι} (ℓ : ℕ) (Pt : Type)
    {dom₁ cod₁ : Ty (e2eSig ℓ)} {dom₂ cod₂ : Ty (atomicSig ℓ Pt)}
    (hdom : mapTy (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ Pt) ιSort dom₁ = dom₂)
    (hcod : mapTy (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ Pt) ιSort cod₁ = cod₂)
    (hdomD : dom₁.denote = dom₂.denote) (hcodD : cod₁.denote = cod₂.denote)
    (q₁ : dom₁.denote → OracleComp T cod₁.denote) (q₂ : dom₂.denote → OracleComp T cod₂.denote)
    (x : dom₁.denote) (hq : q₂ (cast hdomD x) = cast (congrArg (OracleComp T) hcodD) (q₁ x)) :
    q₂ (castDen hdom (toVal (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ Pt) ιSort (toDen ℓ Pt) dom₁ x)) =
      (fun y => castDen hcod (toVal (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ Pt) ιSort (toDen ℓ Pt) cod₁ y)) <$>
        q₁ x := by
  rw [castDen_toVal_ιSort_eq_cast ℓ Pt dom₁ hdom hdomD x, hq]
  have hFun : (fun y => castDen hcod (toVal (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ Pt) ιSort
      (toDen ℓ Pt) cod₁ y)) = cast hcodD := funext fun y => castDen_toVal_ιSort_eq_cast ℓ Pt cod₁ hcod hcodD y
  rw [hFun]; exact cast_oracleComp_eq_map hcodD (q₁ x)

private theorem codec_qenc_hom_eq {κ : Type} (ℓ : ℕ) (Pt : Type)
    {Q₁ : Ty (e2eSig ℓ)} {Q₂ : Ty (atomicSig ℓ Pt)}
    (hQ : mapTy (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ Pt) ιSort Q₁ = Q₂) (hQD : Q₁.denote = Q₂.denote)
    (qenc₁ : κ → Q₁.denote) (qenc₂ : κ → Q₂.denote) (q : κ) (hq : qenc₂ q = cast hQD (qenc₁ q)) :
    qenc₂ q = castDen hQ (toVal (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ Pt) ιSort (toDen ℓ Pt) Q₁ (qenc₁ q)) := by
  rw [castDen_toVal_ιSort_eq_cast ℓ Pt Q₁ hQ hQD (qenc₁ q)]; exact hq

private theorem codec_rdec_hom_eq {κ : Type} {G : OracleSpec κ} (ℓ : ℕ) (Pt : Type)
    {R₁ : Ty (e2eSig ℓ)} {R₂ : Ty (atomicSig ℓ Pt)}
    (hR : mapTy (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ Pt) ιSort R₁ = R₂) (hRD : R₁.denote = R₂.denote)
    (rdec₁ : (q : κ) → R₁.denote → G q) (rdec₂ : (q : κ) → R₂.denote → G q) (q : κ) (r : R₁.denote)
    (hr : rdec₂ q (cast hRD r) = rdec₁ q r) :
    rdec₂ q (castDen hR (toVal (S₁ := e2eSig ℓ) (S₂ := atomicSig ℓ Pt) ιSort (toDen ℓ Pt) R₁ r)) =
      rdec₁ q r := by
  rw [castDen_toVal_ιSort_eq_cast ℓ Pt R₁ hR hRD r]; exact hr

def adapterIfaceHom (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) :
    IfaceHom (e2eSig ℓ) (atomicSig ℓ Pt)
      (CryptoVerification.E2E.Costed.e2eAdapterIface S ℓ BHDRCtlQuery.startDR)
      (e2eBhAdapterIface S ℓ Pt) ιSort (toDen ℓ Pt) where
  fwdU_eq _ := rfl
  uCost_eq := rfl
  fSamp := ιSamp
  sDom_eq _ := rfl
  sTy_eq s := by cases s with | bool | index _ => rfl | base b => cases b <;> rfl
  sCost_eq s := by cases s with | bool | index _ => rfl | base b => cases b <;> rfl
  samp_eq s x := samp_hom_eq ℓ Pt s _ _ x
  fTag := ιAdapterTag
  qDom_eq g := by cases g <;> rfl
  qCod_eq g := by cases g <;> rfl
  qCost_eq g := by cases g <;> rfl
  query_eq g x := by
    let I₁ := CryptoVerification.E2E.Costed.e2eAdapterIface S ℓ BHDRCtlQuery.startDR
    let I₂ := e2eBhAdapterIface S ℓ Pt
    refine iface_query_hom_eq ℓ Pt (by cases g <;> rfl) (by cases g <;> rfl)
      (by cases g <;> rfl) (by cases g <;> rfl)
      (fun z => I₁.dec g z <$> (liftM ((unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).query (I₁.enc g z)) : OracleComp _ _))
      (fun z => I₂.dec (ιAdapterTag g) z <$>
        (liftM ((unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).query (I₂.enc (ιAdapterTag g) z)) : OracleComp _ _)) x ?_
    cases g
    case ki =>
      exact congrArg₂ Functor.map (funext (atomic_keyIndRenc_eq ℓ Pt))
        (congrArg (fun kq => (liftM ((unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).query (.inr (.inl (.inl kq)))) :
          OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) SignalPqxdh.KeyIndResponse))
          (atomic_keyIndQdec_eq ℓ Pt x))
    case ctl =>
      exact congrArg (fun sid => (fun y => y) <$>
        (liftM ((unifSpec + bhTargetGameSpec S ℓ (BitVec 512)).query (.inr (.inl (.inr (BHDRCtlQuery.startDR sid))))) :
          OracleComp (unifSpec + bhTargetGameSpec S ℓ (BitVec 512)) (Option ℕ))) (atomic_sidOfV_eq ℓ Pt x)
    case tr => rcases x with ⟨_, p, _, _⟩; cases p <;> rfl
    case ch => rcases x with ⟨_, p, _, _, _⟩; cases p <;> rfl
    case dl | ij => rcases x with ⟨_, p, _⟩; cases p <;> exact congrArg (fun f => Option.map f <$> _) (atomic_recvResultEnc_eq ℓ Pt)
    case cr => rcases x with ⟨_, p⟩; cases p <;> rfl

@[expose] def keyIndTargetIfaceHom (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) :
    IfaceHom (e2eSig ℓ) (atomicSig ℓ Pt) (CryptoVerification.E2E.Costed.e2eKeyIndTargetIface S ℓ)
      (_root_.ReductionDsl.e2eKeyIndTargetIface S ℓ Pt) ιSort (toDen ℓ Pt) where
  fwdU_eq _ := rfl
  uCost_eq := rfl
  fSamp := ιSamp
  sDom_eq _ := rfl
  sTy_eq s := by cases s with | bool | index _ => rfl | base b => cases b <;> rfl
  sCost_eq s := by cases s with | bool | index _ => rfl | base b => cases b <;> rfl
  samp_eq s x := samp_hom_eq ℓ Pt s _ _ x
  fTag := ιKeyIndTag
  qDom_eq g := by cases g; rfl
  qCod_eq g := by cases g; rfl
  qCost_eq g := by cases g; rfl
  query_eq g x := by
    let I₁ := CryptoVerification.E2E.Costed.e2eKeyIndTargetIface S ℓ
    let I₂ := _root_.ReductionDsl.e2eKeyIndTargetIface S ℓ Pt
    cases g
    refine iface_query_hom_eq ℓ Pt rfl rfl rfl rfl
      (fun z => I₁.dec .keyInd z <$> (liftM ((unifSpec + SignalPqxdh.keyIndSpec S).query (I₁.enc .keyInd z)) : OracleComp _ _))
      (fun z => I₂.dec .keyInd z <$> (liftM ((unifSpec + SignalPqxdh.keyIndSpec S).query (I₂.enc .keyInd z)) : OracleComp _ _)) x ?_
    exact congrArg₂ Functor.map (funext (atomic_keyIndRenc_eq ℓ Pt))
      (congrArg (fun kq => (liftM ((unifSpec + SignalPqxdh.keyIndSpec S).query (.inr kq)) :
        OracleComp (unifSpec + SignalPqxdh.keyIndSpec S) SignalPqxdh.KeyIndResponse))
        (atomic_keyIndQdec_eq ℓ Pt x))

@[expose] def sessionTargetIfaceHom (ℓ : ℕ) (Pt : Type) :
    IfaceHom (e2eSig ℓ) (atomicSig ℓ Pt) (CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ)
      (_root_.ReductionDsl.e2eSessionTargetIface ℓ Pt) ιSort (toDen ℓ Pt) where
  fwdU_eq _ := rfl
  uCost_eq := rfl
  fSamp := ιSamp
  sDom_eq _ := rfl
  sTy_eq s := by cases s with | bool | index _ => rfl | base b => cases b <;> rfl
  sCost_eq s := by cases s with | bool | index _ => rfl | base b => cases b <;> rfl
  samp_eq s x := samp_hom_eq ℓ Pt s _ _ x
  fTag := ιSessionTag
  qDom_eq g := by cases g <;> rfl
  qCod_eq g := by cases g <;> rfl
  qCost_eq g := by cases g <;> rfl
  query_eq g x := by
    let I₁ := CryptoVerification.E2E.Costed.e2eSessionTargetIface ℓ
    let I₂ := _root_.ReductionDsl.e2eSessionTargetIface ℓ Pt
    refine iface_query_hom_eq ℓ Pt (by cases g <;> rfl) (by cases g <;> rfl)
      (by cases g <;> rfl) (by cases g <;> rfl)
      (fun z => I₁.dec g z <$>
        (liftM ((unifSpec + CryptoGames.SM.spec (GhostState Bytes) (CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes).query (I₁.enc g z)) : OracleComp _ _))
      (fun z => I₂.dec (ιSessionTag g) z <$>
        (liftM ((unifSpec + CryptoGames.SM.spec (GhostState Bytes) (CryptoGames.CBC.Plain ℓ) (BitVec 512) Bytes).query (I₂.enc (ιSessionTag g) z)) : OracleComp _ _)) x ?_
    cases g
    case tr => rcases x with ⟨p, _, _⟩; cases p <;> rfl
    case ch => rcases x with ⟨p, _, _, _⟩; cases p <;> rfl
    case dl | ij => rcases x with ⟨p, _⟩; cases p <;> exact congrArg (fun f => Option.map f <$> _) (atomic_recvResultEnc_eq ℓ Pt)
    case cr => cases x <;> rfl

theorem adapterCodecHom (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) :
    GameCodecHom (e2eSig ℓ) (atomicSig ℓ Pt)
      (CryptoVerification.E2E.Costed.e2eAdapterCodec S ℓ bhCtlUnStart)
      (e2eBhAdapterCodec S ℓ Pt) ιSort (toDen ℓ Pt) where
  Q_eq := rfl
  R_eq := rfl
  codecCost_eq := rfl
  qenc_eq q := codec_qenc_hom_eq ℓ Pt rfl rfl
    (CryptoVerification.E2E.Costed.e2eAdapterCodec S ℓ bhCtlUnStart).qenc
    (e2eBhAdapterCodec S ℓ Pt).qenc q (by
      rcases q with (kq | _) | ⟨i, sq⟩
      · exact congrArg Sum.inl (congrArg Sum.inl (atomic_keyIndQenc_eq ℓ Pt kq))
      · exact congrArg Sum.inl (congrArg Sum.inr (atomic_sidV_eq ℓ Pt _))
      · exact congrArg Sum.inr (congrArg (Prod.mk i) (atomic_smQenc_eq ℓ Pt sq)))
  rdec_eq q r := codec_rdec_hom_eq ℓ Pt rfl rfl
    (CryptoVerification.E2E.Costed.e2eAdapterCodec S ℓ bhCtlUnStart).rdec
    (e2eBhAdapterCodec S ℓ Pt).rdec q r (by
      rcases q with (kq | _) | ⟨_, sq⟩ <;> rcases r with (kr | _) | sr
      · exact atomic_keyIndRdec_eq ℓ Pt kr
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rcases sq with (((_ | _) | _) | _) | _ <;> rfl
      · rcases sq with (((_ | _) | _) | _) | _ <;> rfl
      · rcases sq with (((_ | _) | _) | _) | _ <;> first | rfl |
          exact congrArg (Option.map · sr.2.1) (atomic_recvResultDec_eq ℓ Pt))

theorem targetGameCodecHom (S : SignalPqxdh.Setup) (ℓ : ℕ) (Pt : Type) :
    GameCodecHom (e2eSig ℓ) (atomicSig ℓ Pt)
      (CryptoVerification.E2E.Costed.e2eGameCodec S ℓ bhCtlUnStart)
      (e2eTargetGameCodec S ℓ Pt) ιSort (toDen ℓ Pt) where
  Q_eq := rfl
  R_eq := rfl
  codecCost_eq := rfl
  qenc_eq q := codec_qenc_hom_eq ℓ Pt rfl rfl
    (CryptoVerification.E2E.Costed.e2eGameCodec S ℓ bhCtlUnStart).qenc
    (e2eTargetGameCodec S ℓ Pt).qenc q (by
      rcases q with (kq | _) | ⟨i, sq⟩
      · exact congrArg Sum.inl (congrArg Sum.inl (atomic_keyIndQenc_eq ℓ Pt kq))
      · exact congrArg Sum.inl (congrArg Sum.inr (atomic_sidV_eq ℓ Pt _))
      · exact congrArg Sum.inr (congrArg (Prod.mk i) (atomic_smQenc_eq ℓ Pt sq)))
  rdec_eq q r := codec_rdec_hom_eq ℓ Pt rfl rfl
    (CryptoVerification.E2E.Costed.e2eGameCodec S ℓ bhCtlUnStart).rdec
    (e2eTargetGameCodec S ℓ Pt).rdec q r (by
      rcases q with (kq | _) | ⟨_, sq⟩ <;> rcases r with (kr | _) | sr
      · exact atomic_keyIndRdec_eq ℓ Pt kr
      · rfl
      · rfl
      · rfl
      · rfl
      · rfl
      · rcases sq with (((_ | _) | _) | _) | _ <;> rfl
      · rcases sq with (((_ | _) | _) | _) | _ <;> rfl
      · rcases sq with (((_ | _) | _) | _) | _ <;> first | rfl |
          exact congrArg (Option.map · sr.2.1) (atomic_recvResultDec_eq ℓ Pt))

end Computational.Proofs.E2E.Dsl.AtomicLiftDefs
