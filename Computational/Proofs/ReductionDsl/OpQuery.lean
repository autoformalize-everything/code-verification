/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.ReductionDsl.Core
public import Computational.Proofs.ReductionDsl.MacroLift -- proof-setup: allow-public-import
public import VCVio.OracleComp.SimSemantics.QueryImpl.Compose

/-!
# Op-as-query rewrite for `ReductionDsl`

Untrusted. Rewrites a `ReductionDsl` program over operation table `O` and interface `I : Iface S T`
into a program over `withOpQ I E tbl stbl : Iface S T'`, turning tabled ops/samplers into target
queries via selective ANF while forwarding original target queries through `E : TEmbed T T'`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.ReductionDsl.OpQuery

open OracleSpec OracleComp
open _root_.ReductionDsl (Sig Ty Var Env Ops Expr Comp Iface GameCodec CostedReduction
  TwoStageCostedReduction Mid bits liftRen get_liftRen iterM findML anyML mapML consumeFirstML
  foldML handlerImpl runFuel)

/-- The empty operation table: expressions over it are op-free. -/
@[expose] def _root_.ReductionDsl.emptyOps (S : Sig) : Ops S where
  Op := Empty
  dom := Empty.elim
  cod := Empty.elim
  eval := fun o => o.elim
  cost := Empty.elim

/-- Renaming of the two-variable post-op context `[r, x]` to the top of `r :: x :: Γ`. -/
@[expose, reducible] def _root_.ReductionDsl.top2Ren {S : Sig} {a b : Ty S} {Γ : List (Ty S)} :
    ∀ ⦃u⦄, Var [a, b] u → Var (a :: b :: Γ) u
  | _, .zero => .zero
  | _, .succ .zero => .succ .zero

theorem _root_.ReductionDsl.get_top2Ren {S : Sig} {a b : Ty S} {Γ : List (Ty S)} (r : a.denote)
    (x : b.denote) (ρ : Env Γ) ⦃u : Ty S⦄ (v : Var [a, b] u) :
    (Env.cons r (Env.cons x ρ)).get (_root_.ReductionDsl.top2Ren v) =
      (Env.cons r (Env.cons x .nil)).get v := by
  rcases v with _ | _ | v
  · rfl
  · rfl
  · exact nomatch v

/-- Left injection of an expression into `Ops.sum O₁ O₂`. -/
@[expose] def _root_.ReductionDsl.Expr.inlOps {S : Sig} {O₁ O₂ : Ops S} {Γ : List (Ty S)}
    {t : Ty S} : Expr O₁ Γ t → Expr (Ops.sum O₁ O₂) Γ t
  | .var v => .var v
  | .unit => .unit
  | .bool b => .bool b
  | .nat n => .nat n
  | .add a b => .add (inlOps a) (inlOps b)
  | .sub a b => .sub (inlOps a) (inlOps b)
  | .mulK k a => .mulK k (inlOps a)
  | .divK k a => .divK k (inlOps a)
  | .modK k a => .modK k (inlOps a)
  | .lt a b => .lt (inlOps a) (inlOps b)
  | .eqN a b => .eqN (inlOps a) (inlOps b)
  | .not a => .not (inlOps a)
  | .and a b => .and (inlOps a) (inlOps b)
  | .ite c a b => .ite (inlOps c) (inlOps a) (inlOps b)
  | .pair a b => .pair (inlOps a) (inlOps b)
  | .fst a => .fst (inlOps a)
  | .snd a => .snd (inlOps a)
  | .inl a => .inl (inlOps a)
  | .inr a => .inr (inlOps a)
  | .none => .none
  | .some a => .some (inlOps a)
  | .caseOpt e n s => .caseOpt (inlOps e) (inlOps n) (inlOps s)
  | .caseSum e l r => .caseSum (inlOps e) (inlOps l) (inlOps r)
  | .letE e b => .letE (inlOps e) (inlOps b)
  | .op o a => .op (O := Ops.sum O₁ O₂) (Sum.inl o) (inlOps a)
  | .nil => .nil
  | .cons x l => .cons (inlOps x) (inlOps l)
  | .len l => .len (inlOps l)
  | .take n l => .take (inlOps n) (inlOps l)
  | .appendL K a b => .appendL K (inlOps a) (inlOps b)
  | .findB K l p => .findB K (inlOps l) (inlOps p)
  | .anyB K l p => .anyB K (inlOps l) (inlOps p)
  | .mapB K l f => .mapB K (inlOps l) (inlOps f)
  | .foldrB K l z f => .foldrB K (inlOps l) (inlOps z) (inlOps f)
  | .tconst a => .tconst (inlOps a)
  | .tget m i => .tget (inlOps m) (inlOps i)
  | .tset m i a => .tset (inlOps m) (inlOps i) (inlOps a)

/-- Right injection of an expression into `Ops.sum O₁ O₂`. -/
@[expose] def _root_.ReductionDsl.Expr.inrOps {S : Sig} {O₁ O₂ : Ops S} {Γ : List (Ty S)}
    {t : Ty S} : Expr O₂ Γ t → Expr (Ops.sum O₁ O₂) Γ t
  | .var v => .var v
  | .unit => .unit
  | .bool b => .bool b
  | .nat n => .nat n
  | .add a b => .add (inrOps a) (inrOps b)
  | .sub a b => .sub (inrOps a) (inrOps b)
  | .mulK k a => .mulK k (inrOps a)
  | .divK k a => .divK k (inrOps a)
  | .modK k a => .modK k (inrOps a)
  | .lt a b => .lt (inrOps a) (inrOps b)
  | .eqN a b => .eqN (inrOps a) (inrOps b)
  | .not a => .not (inrOps a)
  | .and a b => .and (inrOps a) (inrOps b)
  | .ite c a b => .ite (inrOps c) (inrOps a) (inrOps b)
  | .pair a b => .pair (inrOps a) (inrOps b)
  | .fst a => .fst (inrOps a)
  | .snd a => .snd (inrOps a)
  | .inl a => .inl (inrOps a)
  | .inr a => .inr (inrOps a)
  | .none => .none
  | .some a => .some (inrOps a)
  | .caseOpt e n s => .caseOpt (inrOps e) (inrOps n) (inrOps s)
  | .caseSum e l r => .caseSum (inrOps e) (inrOps l) (inrOps r)
  | .letE e b => .letE (inrOps e) (inrOps b)
  | .op o a => .op (O := Ops.sum O₁ O₂) (Sum.inr o) (inrOps a)
  | .nil => .nil
  | .cons x l => .cons (inrOps x) (inrOps l)
  | .len l => .len (inrOps l)
  | .take n l => .take (inrOps n) (inrOps l)
  | .appendL K a b => .appendL K (inrOps a) (inrOps b)
  | .findB K l p => .findB K (inrOps l) (inrOps p)
  | .anyB K l p => .anyB K (inrOps l) (inrOps p)
  | .mapB K l f => .mapB K (inrOps l) (inrOps f)
  | .foldrB K l z f => .foldrB K (inrOps l) (inrOps z) (inrOps f)
  | .tconst a => .tconst (inrOps a)
  | .tget m i => .tget (inrOps m) (inrOps i)
  | .tset m i a => .tset (inrOps m) (inrOps i) (inrOps a)

@[simp] theorem _root_.ReductionDsl.Expr.inlOps_cost {S : Sig} {O₁ O₂ : Ops S} {Γ : List (Ty S)}
    {t : Ty S} (e : Expr O₁ Γ t) : (Expr.inlOps (O₂ := O₂) e).cost = e.cost := by
  induction e with
  | op o _ ih => simp only [Expr.inlOps, Expr.cost]; exact congrArg (· + O₁.cost o) ih
  | _ => simp [Expr.inlOps, Expr.cost, *]

@[simp] theorem _root_.ReductionDsl.Expr.inrOps_cost {S : Sig} {O₁ O₂ : Ops S} {Γ : List (Ty S)}
    {t : Ty S} (e : Expr O₂ Γ t) : (Expr.inrOps (O₁ := O₁) e).cost = e.cost := by
  induction e with
  | op o _ ih => simp only [Expr.inrOps, Expr.cost]; exact congrArg (· + O₂.cost o) ih
  | _ => simp [Expr.inrOps, Expr.cost, *]

@[simp] theorem _root_.ReductionDsl.Expr.inlOps_eval {S : Sig} {O₁ O₂ : Ops S} {Γ : List (Ty S)}
    {t : Ty S} (e : Expr O₁ Γ t) (ρ : Env Γ) : (Expr.inlOps (O₂ := O₂) e).eval ρ = e.eval ρ := by
  induction e with
  | op o _ ih => simp only [Expr.inlOps, Expr.eval]; exact congrArg (O₁.eval o) (ih ρ)
  | caseOpt e _ _ ihe ihn ihs =>
    simp only [Expr.inlOps, Expr.eval, ihe]
    cases e.eval ρ <;> [exact ihn ρ; exact ihs (.cons _ ρ)]
  | caseSum e _ _ ihe ihl ihr =>
    simp only [Expr.inlOps, Expr.eval, ihe]
    cases e.eval ρ <;> [exact ihl (.cons _ ρ); exact ihr (.cons _ ρ)]
  | findB _ _ _ ihl ihp | anyB _ _ _ ihl ihp | mapB _ _ _ ihl ihp =>
    simp only [Expr.inlOps, Expr.eval, ihl]; congr 1; funext x; exact ihp (.cons x ρ)
  | foldrB _ _ _ _ ihl ihz ihf =>
    simp only [Expr.inlOps, Expr.eval, ihl, ihz]
    congr 1; funext x acc; exact ihf (.cons x (.cons acc ρ))
  | _ => simp [Expr.inlOps, Expr.eval, *]

@[simp] theorem _root_.ReductionDsl.Expr.inrOps_eval {S : Sig} {O₁ O₂ : Ops S} {Γ : List (Ty S)}
    {t : Ty S} (e : Expr O₂ Γ t) (ρ : Env Γ) : (Expr.inrOps (O₁ := O₁) e).eval ρ = e.eval ρ := by
  induction e with
  | op o _ ih => simp only [Expr.inrOps, Expr.eval]; exact congrArg (O₂.eval o) (ih ρ)
  | caseOpt e _ _ ihe ihn ihs =>
    simp only [Expr.inrOps, Expr.eval, ihe]
    cases e.eval ρ <;> [exact ihn ρ; exact ihs (.cons _ ρ)]
  | caseSum e _ _ ihe ihl ihr =>
    simp only [Expr.inrOps, Expr.eval, ihe]
    cases e.eval ρ <;> [exact ihl (.cons _ ρ); exact ihr (.cons _ ρ)]
  | findB _ _ _ ihl ihp | anyB _ _ _ ihl ihp | mapB _ _ _ ihl ihp =>
    simp only [Expr.inrOps, Expr.eval, ihl]; congr 1; funext x; exact ihp (.cons x ρ)
  | foldrB _ _ _ _ ihl ihz ihf =>
    simp only [Expr.inrOps, Expr.eval, ihl, ihz]
    congr 1; funext x acc; exact ihf (.cons x (.cons acc ρ))
  | _ => simp [Expr.inrOps, Expr.eval, *]

open _root_.ReductionDsl (emptyOps top2Ren get_top2Ren)

/-! ## Tables, embeddings and the extended interface -/

/-- One operation `o` answered by one `T'`-query plus a DSL post-expression `post`. -/
structure OpQ {S : Sig} (O : Ops S) {ι' : Type} (T' : OracleSpec ι') (o : O.Op) where
  q : (O.dom o).denote → ι'
  raw : Ty S := O.cod o
  dec : (x : (O.dom o).denote) → T' (q x) → raw.denote
  post : Expr O [raw, O.dom o] (O.cod o) := by exact .var .zero

/-- The decoded `o`-result of answer `a` to query `io.q x`: `post` applied to `dec x a` and `x`. -/
@[expose] def OpQ.out {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'} {o : O.Op}
    (io : OpQ O T' o) (x : (O.dom o).denote) (a : T' (io.q x)) : (O.cod o).denote :=
  io.post.eval (.cons (io.dec x a) (.cons x .nil))

/-- The post-op renamed onto the lifted context `raw :: dom o :: Γ`. -/
@[expose] def OpQ.postE {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'} {o : O.Op}
    (io : OpQ O T' o) (Γ : List (Ty S)) : Expr O (io.raw :: O.dom o :: Γ) (O.cod o) :=
  io.post.renameM top2Ren

@[simp] theorem OpQ.postE_cost {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'} {o : O.Op}
    (io : OpQ O T' o) (Γ : List (Ty S)) : (io.postE Γ).cost = io.post.cost :=
  Expr.renameM_cost _ _

@[simp] theorem OpQ.postE_eval {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'} {o : O.Op}
    (io : OpQ O T' o) {Γ : List (Ty S)} (x : (O.dom o).denote) (a : T' (io.q x)) (ρ : Env Γ) :
    (io.postE Γ).eval (.cons (io.dec x a) (.cons x ρ)) = io.out x a :=
  Expr.renameM_eval io.post (get_top2Ren (io.dec x a) x ρ)

/-- Partial op-as-query table: `some io` sends `o` to a query, and `none` keeps `o` as an op. -/
abbrev OpQTbl {S : Sig} (O : Ops S) {ι' : Type} (T' : OracleSpec ι') : Type :=
  (o : O.Op) → Option (OpQ O T' o)

/-- One sampler `s` of `I` answered by one `T'`-query. -/
structure SampQ {S : Sig} {ι : Type} {T : OracleSpec ι} (I : Iface S T) {ι' : Type}
    (T' : OracleSpec ι') (s : I.smp.Samp) where
  q : (I.smp.sDom s).denote → ι'
  dec : (x : (I.smp.sDom s).denote) → T' (q x) → (I.smp.sTy s).denote

/-- Partial sampler-as-query table. -/
abbrev SampQTbl {S : Sig} {ι : Type} {T : OracleSpec ι} (I : Iface S T) {ι' : Type}
    (T' : OracleSpec ι') : Type :=
  (s : I.smp.Samp) → Option (SampQ I T' s)

/-- Single-query embedding of target `T` into `T'`. -/
structure TEmbed {ι ι' : Type} (T : OracleSpec ι) (T' : OracleSpec ι') where
  emb : ι → ι'
  cast : (i : ι) → T' (emb i) → T i

/-- Implementation of `T` in `OracleComp T'` through `E`. -/
@[expose] def TEmbed.impl {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (E : TEmbed T T') : QueryImpl T (OracleComp T') :=
  fun i => E.cast i <$> (liftM (T'.query (E.emb i)) : OracleComp T' _)

/-- Canonical embedding of `T` as the right summand of `P + T`. -/
@[expose] def TEmbed.inr {ιP ι : Type} (P : OracleSpec ιP) (T : OracleSpec ι) :
    TEmbed T (P + T) where
  emb := Sum.inr
  cast := fun _ a => a

variable {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}

/-- Interface `I` extended by query tags for tabled ops and samplers; original tags become
`.inr (.inr _)`. -/
@[expose] def withOpQ (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') : Iface S T' where
  fwdU n := simulateQ E.impl (I.fwdU n)
  uCost := I.uCost
  Tag := {o : O.Op // (tbl o).isSome = true} ⊕ {s : I.smp.Samp // (stbl s).isSome = true} ⊕ I.Tag
  dom := Sum.elim (fun g => O.dom g.1) (Sum.elim (fun g => I.smp.sDom g.1) I.dom)
  cod := Sum.elim (fun g => ((tbl g.1).get g.2).raw) (Sum.elim (fun g => I.smp.sTy g.1) I.cod)
  enc := fun g => match g with
    | .inl g => fun x => ((tbl g.1).get g.2).q x
    | .inr (.inl g) => fun x => ((stbl g.1).get g.2).q x
    | .inr (.inr g) => fun x => E.emb (I.enc g x)
  dec := fun g => match g with
    | .inl g => fun x a => ((tbl g.1).get g.2).dec x a
    | .inr (.inl g) => fun x a => ((stbl g.1).get g.2).dec x a
    | .inr (.inr g) => fun x a => I.dec g x (E.cast _ a)
  qCost := Sum.elim (fun g => O.cost g.1) (Sum.elim (fun g => I.smp.sCost g.1) I.qCost)
  smp := I.smp

/-! ## Tabled-op freedom -/

/-- `true` iff `e` contains no op node that `tbl` sends to a query. -/
@[expose] def qFree (tbl : OpQTbl O T') : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .op o a => !(tbl o).isSome && qFree tbl a
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => qFree tbl a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => qFree tbl a && qFree tbl b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => qFree tbl a && qFree tbl b && qFree tbl c

/-- Keeps `e` as a single `.ret` when it is tabled-op free, and otherwise uses `c`. -/
@[expose] def guardQ {ι₀ : Type} {T₀ : OracleSpec ι₀} {I' : Iface S T₀} (tbl : OpQTbl O T')
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (c : Comp O I' Γ t) : Comp O I' Γ t :=
  if qFree tbl e then .ret e else c

/-! ## The rewrite -/

section Lift

variable (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')

/-- Selective-ANF lift of an expression: tabled op nodes become `.query (.inl _)`. -/
@[expose] def liftE : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Comp O (withOpQ I E tbl stbl) Γ t
  | _, _, .var v => .ret (.var v)
  | _, _, .unit => .ret .unit
  | _, _, .bool b => .ret (.bool b)
  | _, _, .nat n => .ret (.nat n)
  | _, _, .add a b => guardQ tbl (.add a b)
    (.bind (liftE a) (.bind (liftE b).wk1 (.ret (.add (.var (.succ .zero)) (.var .zero)))))
  | _, _, .sub a b => guardQ tbl (.sub a b)
    (.bind (liftE a) (.bind (liftE b).wk1 (.ret (.sub (.var (.succ .zero)) (.var .zero)))))
  | _, _, .mulK k a => guardQ tbl (.mulK k a) (.bind (liftE a) (.ret (.mulK k (.var .zero))))
  | _, _, .divK k a => guardQ tbl (.divK k a) (.bind (liftE a) (.ret (.divK k (.var .zero))))
  | _, _, .modK k a => guardQ tbl (.modK k a) (.bind (liftE a) (.ret (.modK k (.var .zero))))
  | _, _, .lt a b => guardQ tbl (.lt a b)
    (.bind (liftE a) (.bind (liftE b).wk1 (.ret (.lt (.var (.succ .zero)) (.var .zero)))))
  | _, _, .eqN a b => guardQ tbl (.eqN a b)
    (.bind (liftE a) (.bind (liftE b).wk1 (.ret (.eqN (.var (.succ .zero)) (.var .zero)))))
  | _, _, .not a => guardQ tbl (.not a) (.bind (liftE a) (.ret (.not (.var .zero))))
  | _, _, .and a b => guardQ tbl (.and a b)
    (.bind (liftE a) (.bind (liftE b).wk1 (.ret (.and (.var (.succ .zero)) (.var .zero)))))
  | _, _, .ite c a b => guardQ tbl (.ite c a b)
    (.bind (liftE c) (.ite (.var .zero) (liftE a).wk1 (liftE b).wk1))
  | _, _, .pair a b => guardQ tbl (.pair a b)
    (.bind (liftE a) (.bind (liftE b).wk1 (.ret (.pair (.var (.succ .zero)) (.var .zero)))))
  | _, _, .fst a => guardQ tbl (.fst a) (.bind (liftE a) (.ret (.fst (.var .zero))))
  | _, _, .snd a => guardQ tbl (.snd a) (.bind (liftE a) (.ret (.snd (.var .zero))))
  | _, _, .inl a => guardQ tbl (.inl a) (.bind (liftE a) (.ret (.inl (.var .zero))))
  | _, _, .inr a => guardQ tbl (.inr a) (.bind (liftE a) (.ret (.inr (.var .zero))))
  | _, _, .none => .ret .none
  | _, _, .some a => guardQ tbl (.some a) (.bind (liftE a) (.ret (.some (.var .zero))))
  | _, _, .caseOpt e n s => guardQ tbl (.caseOpt e n s)
    (.bind (liftE e)
      (.caseOpt (.var .zero) (liftE n).wk1 ((liftE s).renameM (liftRen (fun ⦃_⦄ v => .succ v)))))
  | _, _, .caseSum e l r => guardQ tbl (.caseSum e l r)
    (.bind (liftE e)
      (.caseSum (.var .zero)
        ((liftE l).renameM (liftRen (fun ⦃_⦄ v => .succ v)))
        ((liftE r).renameM (liftRen (fun ⦃_⦄ v => .succ v)))))
  | _, _, .letE e b => guardQ tbl (.letE e b) (.bind (liftE e) (liftE b))
  | _, _, .op o a =>
    if h : (tbl o).isSome then
      .bind (liftE a) (.bind (.query (I := withOpQ I E tbl stbl) (.inl ⟨o, h⟩) (.var .zero))
        (.ret (((tbl o).get h).postE _)))
    else guardQ tbl (.op o a) (.bind (liftE a) (.ret (.op o (.var .zero))))
  | _, _, .nil => .ret .nil
  | _, _, .cons x l => guardQ tbl (.cons x l)
    (.bind (liftE x) (.bind (liftE l).wk1 (.ret (.cons (.var (.succ .zero)) (.var .zero)))))
  | _, _, .len l => guardQ tbl (.len l) (.bind (liftE l) (.ret (.len (.var .zero))))
  | _, _, .take n l => guardQ tbl (.take n l)
    (.bind (liftE n) (.bind (liftE l).wk1 (.ret (.take (.var (.succ .zero)) (.var .zero)))))
  | _, _, .appendL K a b => guardQ tbl (.appendL K a b)
    (.bind (liftE a) (.bind (liftE b).wk1 (.ret (.appendL K (.var (.succ .zero)) (.var .zero)))))
  | _, _, .findB K l p => guardQ tbl (.findB K l p)
    (.bind (liftE l)
      (.findM K (.var .zero) ((liftE p).renameM (liftRen (fun ⦃_⦄ v => .succ v)))))
  | _, _, .anyB K l p => guardQ tbl (.anyB K l p)
    (.bind (liftE l)
      (.anyM K (.var .zero) ((liftE p).renameM (liftRen (fun ⦃_⦄ v => .succ v)))))
  | _, _, .mapB K l f => guardQ tbl (.mapB K l f)
    (.bind (liftE l)
      (.mapM K (.var .zero) ((liftE f).renameM (liftRen (fun ⦃_⦄ v => .succ v)))))
  | _, _, .foldrB K l z f => guardQ tbl (.foldrB K l z f)
    (.bind (liftE l)
      (.bind (.foldM K (.var .zero) .nil (.ret (.cons (.var .zero) (.var (.succ .zero)))))
        (.bind (liftE z).wk2
          (.foldM K (.var (.succ .zero)) (.var .zero)
            ((liftE f).renameM (liftRen (liftRen (fun ⦃_⦄ v => .succ (.succ (.succ v))))))))))
  | _, _, .tconst a => guardQ tbl (.tconst a) (.bind (liftE a) (.ret (.tconst (.var .zero))))
  | _, _, .tget m i => guardQ tbl (.tget m i)
    (.bind (liftE m) (.bind (liftE i).wk1 (.ret (.tget (.var (.succ .zero)) (.var .zero)))))
  | _, _, .tset m i a => guardQ tbl (.tset m i a)
    (.bind (liftE m)
      (.bind (liftE i).wk1
        (.bind (liftE a).wk2
          (.ret (.tset (.var (.succ (.succ .zero))) (.var (.succ .zero)) (.var .zero))))))

/-- Lift of a computation: embedded expressions go through `liftE` (kept verbatim when tabled-op
free), and original target queries are retagged `.inr`. -/
@[expose] def liftC :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → Comp O (withOpQ I E tbl stbl) Γ t
  | _, _, .ret e => liftE I E tbl stbl e
  | _, _, .bind c k => .bind (liftC c) (liftC k)
  | _, _, .ite b c d =>
    if qFree tbl b then .ite b (liftC c) (liftC d)
    else .bind (liftE I E tbl stbl b) (.ite (.var .zero) (liftC c).wk1 (liftC d).wk1)
  | _, _, .caseOpt e n s =>
    if qFree tbl e then .caseOpt e (liftC n) (liftC s)
    else .bind (liftE I E tbl stbl e)
      (.caseOpt (.var .zero) (liftC n).wk1 ((liftC s).renameM (liftRen (fun ⦃_⦄ v => .succ v))))
  | _, _, .caseSum e l r =>
    if qFree tbl e then .caseSum e (liftC l) (liftC r)
    else .bind (liftE I E tbl stbl e)
      (.caseSum (.var .zero)
        ((liftC l).renameM (liftRen (fun ⦃_⦄ v => .succ v)))
        ((liftC r).renameM (liftRen (fun ⦃_⦄ v => .succ v))))
  | _, _, .sample s e =>
    if h : (stbl s).isSome then
      if qFree tbl e then .query (I := withOpQ I E tbl stbl) (.inr (.inl ⟨s, h⟩)) e
      else .bind (liftE I E tbl stbl e)
        (.query (I := withOpQ I E tbl stbl) (.inr (.inl ⟨s, h⟩)) (.var .zero))
    else if qFree tbl e then .sample (I := withOpQ I E tbl stbl) s e
    else .bind (liftE I E tbl stbl e) (.sample (I := withOpQ I E tbl stbl) s (.var .zero))
  | _, _, .query g e =>
    if qFree tbl e then .query (I := withOpQ I E tbl stbl) (.inr (.inr g)) e
    else .bind (liftE I E tbl stbl e)
      (.query (I := withOpQ I E tbl stbl) (.inr (.inr g)) (.var .zero))
  | _, _, .iter n e body =>
    if qFree tbl e then .iter n e (liftC body)
    else .bind (liftE I E tbl stbl e)
      (.iter n (.var .zero) ((liftC body).renameM (liftRen (fun ⦃_⦄ v => .succ v))))
  | _, _, .findM K l p =>
    if qFree tbl l then .findM K l (liftC p)
    else .bind (liftE I E tbl stbl l)
      (.findM K (.var .zero) ((liftC p).renameM (liftRen (fun ⦃_⦄ v => .succ v))))
  | _, _, .anyM K l p =>
    if qFree tbl l then .anyM K l (liftC p)
    else .bind (liftE I E tbl stbl l)
      (.anyM K (.var .zero) ((liftC p).renameM (liftRen (fun ⦃_⦄ v => .succ v))))
  | _, _, .mapM K l f =>
    if qFree tbl l then .mapM K l (liftC f)
    else .bind (liftE I E tbl stbl l)
      (.mapM K (.var .zero) ((liftC f).renameM (liftRen (fun ⦃_⦄ v => .succ v))))
  | _, _, .consumeFirstM K l p mk =>
    if qFree tbl l && qFree tbl mk then .consumeFirstM K l (liftC p) mk
    else
      .bind (liftE I E tbl stbl l)
        (.bind
          (.mapM K (.var .zero)
            (.bind ((liftE I E tbl stbl mk).renameM (liftRen (fun ⦃_⦄ v => .succ v)))
              (.ret (.pair (.var (.succ .zero)) (.var .zero)))))
          (.bind
            (.consumeFirstM K (.var .zero)
              (.bind (.ret (.fst (.var .zero)))
                ((liftC p).renameM (liftRen (fun ⦃_⦄ v => .succ (.succ (.succ v))))))
              (.pair (.snd (.var .zero)) (.snd (.var .zero))))
            (.ret (.pair (.fst (.var .zero)) (.mapB K (.snd (.var .zero)) (.fst (.var .zero)))))))
  | _, _, .foldM K l z f =>
    if qFree tbl l && qFree tbl z then .foldM K l z (liftC f)
    else .bind (liftE I E tbl stbl l)
      (.bind (liftE I E tbl stbl z).wk1
        (.foldM K (.var (.succ .zero)) (.var .zero)
          ((liftC f).renameM (liftRen (liftRen (fun ⦃_⦄ v => .succ (.succ v)))))))

end Lift

/-! ## Monad-hom and pure-body lemmas for the bounded loops -/

section Loops

variable {ι₀ ι₁ : Type} {T₀ : OracleSpec ι₀} {T₁ : OracleSpec ι₁}
  (ans : QueryImpl T₀ (OracleComp T₁))

theorem simulateQ_iterM {α : Type} (f : α → OracleComp T₀ α) :
    ∀ (n : ℕ) (a : α), simulateQ ans (iterM f n a) = iterM (fun a => simulateQ ans (f a)) n a
  | 0, _ => by simp [iterM]
  | n + 1, a => by
    simp only [iterM, simulateQ_bind]; exact bind_congr fun b => simulateQ_iterM f n b

theorem simulateQ_findML {α : Type} (p : α → OracleComp T₀ Bool) :
    ∀ xs : List α, simulateQ ans (findML p xs) = findML (fun x => simulateQ ans (p x)) xs
  | [] => by simp [findML]
  | x :: xs => by
    simp only [findML, simulateQ_bind]
    exact bind_congr fun b => by cases b <;> simp [simulateQ_findML p xs]

theorem simulateQ_anyML {α : Type} (p : α → OracleComp T₀ Bool) :
    ∀ xs : List α, simulateQ ans (anyML p xs) = anyML (fun x => simulateQ ans (p x)) xs
  | [] => by simp [anyML]
  | x :: xs => by
    simp only [anyML, simulateQ_bind]
    exact bind_congr fun b => by cases b <;> simp [simulateQ_anyML p xs]

theorem simulateQ_mapML {α β : Type} (f : α → OracleComp T₀ β) :
    ∀ xs : List α, simulateQ ans (mapML f xs) = mapML (fun x => simulateQ ans (f x)) xs
  | [] => by simp [mapML]
  | x :: xs => by
    simp only [mapML, simulateQ_bind, simulateQ_pure]
    exact bind_congr fun _ => by rw [simulateQ_mapML f xs]

theorem simulateQ_consumeFirstML {α : Type} (p : α → OracleComp T₀ Bool) (mk : α → α) :
    ∀ xs : List α, simulateQ ans (consumeFirstML p mk xs) =
      consumeFirstML (fun x => simulateQ ans (p x)) mk xs
  | [] => by simp [consumeFirstML]
  | x :: xs => by
    simp only [consumeFirstML, simulateQ_bind]
    exact bind_congr fun b => by cases b <;> simp [simulateQ_consumeFirstML p mk xs]

theorem simulateQ_foldML {α β : Type} (f : α → β → OracleComp T₀ β) :
    ∀ (b : β) (xs : List α), simulateQ ans (foldML f b xs) =
      foldML (fun x b => simulateQ ans (f x b)) b xs
  | _, [] => by simp [foldML]
  | b, x :: xs => by
    simp only [foldML, simulateQ_bind]; exact bind_congr fun b' => simulateQ_foldML f b' xs

variable {m : Type → Type} [Monad m] [LawfulMonad m]

theorem findML_pure {α : Type} (p : α → Bool) :
    ∀ xs : List α, findML (m := m) (fun x => pure (p x)) xs = pure (xs.find? p)
  | [] => by simp [findML]
  | x :: xs => by cases h : p x <;> simp [findML, h, findML_pure p xs]

theorem anyML_pure {α : Type} (p : α → Bool) :
    ∀ xs : List α, anyML (m := m) (fun x => pure (p x)) xs = pure (xs.any p)
  | [] => by simp [anyML]
  | x :: xs => by cases h : p x <;> simp [anyML, h, anyML_pure p xs]

theorem mapML_pure {α β : Type} (f : α → β) :
    ∀ xs : List α, mapML (m := m) (fun x => pure (f x)) xs = pure (xs.map f)
  | [] => by simp [mapML]
  | x :: xs => by simp [mapML, mapML_pure f xs]

theorem foldML_pure {α β : Type} (g : α → β → β) :
    ∀ (b : β) (xs : List α),
      foldML (m := m) (fun x b => pure (g x b)) b xs = pure (xs.foldl (fun b x => g x b) b)
  | _, [] => by simp [foldML]
  | _, x :: xs => by simp [foldML, foldML_pure g _ xs]

theorem foldl_cons_rev {α : Type} :
    ∀ (xs acc : List α), xs.foldl (fun acc x => x :: acc) acc = xs.reverse ++ acc
  | [], _ => by simp
  | x :: xs, acc => by simp [foldl_cons_rev xs (x :: acc)]

theorem foldl_rev_take_eq_foldr {α β : Type} (g : α → β → β) (z : β) (K : ℕ) (xs : List α)
    (h : xs.length ≤ K) :
    ((xs.foldl (fun acc x => x :: acc) []).take K).foldl (fun b x => g x b) z = xs.foldr g z := by
  rw [foldl_cons_rev, List.append_nil, List.take_of_length_le (by simpa using h),
    List.foldl_reverse]

/-- Consuming over the list of `(x, mark x)` pairs, then projecting, is consuming over `xs`. -/
theorem consumeFirstML_pairs {α : Type} (p : α → m Bool) (mk : α → α) :
    ∀ (xs : List α) (n : ℕ), xs.length ≤ n →
      (fun r : Bool × List (α × α) => (r.1, (r.2.take n).map Prod.fst)) <$>
          consumeFirstML (fun pr => p pr.1) (fun pr => (pr.2, pr.2))
            (xs.map fun x => (x, mk x)) =
        consumeFirstML p mk xs
  | [], _, _ => by simp [consumeFirstML]
  | x :: xs, n, h => by
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by simp at h; omega⟩
    simp only [List.map_cons, consumeFirstML, map_bind]
    refine bind_congr fun b => ?_
    cases b with
    | true =>
      simp only [↓reduceIte, map_pure, List.take_succ_cons, List.map_cons]
      congr; rw [List.take_of_length_le (by simp at h ⊢; omega)]; simp [Function.comp_def]
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, map_bind, map_pure, List.take_succ_cons,
        List.map_cons]
      rw [← consumeFirstML_pairs p mk xs n (by simp at h; omega), bind_map_left]

end Loops

/-! ## Simulation -/

section Sim

variable (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')

/-- Answer-correctness of `ans : QueryImpl T' (OracleComp T)`. -/
structure AnsOK (ans : QueryImpl T' (OracleComp T)) : Prop where
  emb : ∀ i, E.cast i <$> ans (E.emb i) = (liftM (T.query i) : OracleComp T _)
  op : ∀ (o : O.Op) (h : (tbl o).isSome = true) (x : (O.dom o).denote),
    ((tbl o).get h).out x <$> ans (((tbl o).get h).q x) = pure (O.eval o x)
  samp : ∀ (s : I.smp.Samp) (h : (stbl s).isSome = true) (x : (I.smp.sDom s).denote),
    ((stbl s).get h).dec x <$> ans (((stbl s).get h).q x) = I.liftP (I.smp.samp s x)

variable {I E tbl stbl} {ans : QueryImpl T' (OracleComp T)}

theorem AnsOK.compose_impl (hA : AnsOK I E tbl stbl ans) :
    (ans ∘ₛ E.impl) = QueryImpl.id' T := by
  funext i; simpa [QueryImpl.apply_compose, TEmbed.impl, QueryImpl.id'_apply] using hA.emb i

theorem AnsOK.simulateQ_embed (hA : AnsOK I E tbl stbl ans) {α : Type} (oa : OracleComp T α) :
    simulateQ ans (simulateQ E.impl oa) = oa := by
  rw [← QueryImpl.simulateQ_compose, hA.compose_impl, simulateQ_id']

theorem AnsOK.simulateQ_liftP (hA : AnsOK I E tbl stbl ans) {α : Type} (p : ProbComp α) :
    simulateQ ans ((withOpQ I E tbl stbl).liftP p) = I.liftP p := by
  simp only [Iface.liftP]; rw [← QueryImpl.simulateQ_compose]
  congr 1; funext n; exact hA.simulateQ_embed _

theorem sim_guardQ {Γ : List (Ty S)} {t : Ty S} {e : Expr O Γ t}
    {c : Comp O (withOpQ I E tbl stbl) Γ t} {ρ : Env Γ}
    (h : simulateQ ans (c.eval ρ) = pure (e.eval ρ)) :
    simulateQ ans ((guardQ tbl e c).eval ρ) = pure (e.eval ρ) := by
  unfold guardQ; split
  · simp [Comp.eval]
  · exact h

theorem eval_rn1 {ι₀ : Type} {T₀ : OracleSpec ι₀} {I' : Iface S T₀} {Γ : List (Ty S)}
    {a b t : Ty S} (c : Comp O I' (a :: Γ) t) (x : a.denote) (y : b.denote) (ρ : Env Γ) :
    (c.renameM (liftRen (fun ⦃_⦄ v => .succ v))).eval (.cons x (.cons y ρ)) =
      c.eval (.cons x ρ) :=
  Comp.renameM_eval c (fun ⦃_⦄ v => by cases v <;> rfl)

theorem eval_rn2 {ι₀ : Type} {T₀ : OracleSpec ι₀} {I' : Iface S T₀} {Γ : List (Ty S)}
    {a b d e t : Ty S} (c : Comp O I' (a :: b :: Γ) t)
    (x : a.denote) (y : b.denote) (z : d.denote) (w : e.denote) (ρ : Env Γ) :
    (c.renameM (liftRen (liftRen (fun ⦃_⦄ v => .succ (.succ v))))).eval
        (.cons x (.cons y (.cons z (.cons w ρ)))) = c.eval (.cons x (.cons y ρ)) :=
  Comp.renameM_eval c (fun ⦃_⦄ v => by rcases v with _ | _ | _ <;> rfl)

theorem eval_rn3 {ι₀ : Type} {T₀ : OracleSpec ι₀} {I' : Iface S T₀} {Γ : List (Ty S)}
    {a b d e f t : Ty S} (c : Comp O I' (a :: b :: Γ) t)
    (x : a.denote) (y : b.denote) (z : d.denote) (w : e.denote) (u : f.denote) (ρ : Env Γ) :
    (c.renameM (liftRen (liftRen (fun ⦃_⦄ v => .succ (.succ (.succ v)))))).eval
        (.cons x (.cons y (.cons z (.cons w (.cons u ρ))))) = c.eval (.cons x (.cons y ρ)) :=
  Comp.renameM_eval c (fun ⦃_⦄ v => by rcases v with _ | _ | _ <;> rfl)

theorem eval_wk2 {ι₀ : Type} {T₀ : OracleSpec ι₀} {I' : Iface S T₀} {Γ : List (Ty S)}
    {a b t : Ty S} (c : Comp O I' Γ t) (x : a.denote) (y : b.denote) (ρ : Env Γ) :
    (Comp.wk2 (a := a) (b := b) c).eval (.cons x (.cons y ρ)) = c.eval ρ :=
  Comp.renameM_eval c (fun ⦃_⦄ _ => rfl)

theorem eval_rn13 {ι₀ : Type} {T₀ : OracleSpec ι₀} {I' : Iface S T₀} {Γ : List (Ty S)}
    {a b d e t : Ty S} (c : Comp O I' (a :: Γ) t)
    (x : a.denote) (y : b.denote) (z : d.denote) (w : e.denote) (ρ : Env Γ) :
    (c.renameM (liftRen (fun ⦃_⦄ v => .succ (.succ (.succ v))))).eval
        (.cons x (.cons y (.cons z (.cons w ρ)))) = c.eval (.cons x ρ) :=
  Comp.renameM_eval c (fun ⦃_⦄ v => by cases v <;> rfl)

/-- **Expression simulation.** The lifted expression, simulated under a correct answerer, is the
point mass at `Expr.eval`. -/
theorem simulateQ_liftE_eval (hA : AnsOK I E tbl stbl ans) {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) : ∀ ρ : Env Γ,
      simulateQ ans ((liftE I E tbl stbl e).eval ρ) = pure (e.eval ρ) := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => intro _; simp [liftE, Comp.eval, Expr.eval]
  | op o a iha =>
    intro ρ; simp only [liftE]; split
    · next h =>
      refine Eq.trans ?_ (hA.op o h (a.eval ρ))
      simp only [Comp.eval, simulateQ_bind, iha ρ, pure_bind, Expr.eval,
        simulateQ_pure, simulateQ_spec_query, map_eq_bind_pure_comp, bind_assoc, Function.comp]
      exact congrArg (ans (((tbl o).get h).q (a.eval ρ)) >>= ·)
        (funext fun r => congrArg pure (OpQ.postE_eval ((tbl o).get h) (a.eval ρ) r ρ))
    · refine sim_guardQ (by simp [Comp.eval, iha, Expr.eval, Env.get])
  | caseOpt e _ _ ihe ihn ihs =>
    intro ρ; refine sim_guardQ ?_
    simp only [Comp.eval, simulateQ_bind, ihe, pure_bind, Expr.eval, Env.get]
    cases e.eval ρ <;> simp [Comp.wk1_eval, eval_rn1, ihn, ihs]
  | caseSum e _ _ ihe ihl ihr =>
    intro ρ; refine sim_guardQ ?_
    simp only [Comp.eval, simulateQ_bind, ihe, pure_bind, Expr.eval, Env.get]
    cases e.eval ρ <;> simp [eval_rn1, ihl, ihr]
  | ite c _ _ ihc iha ihb =>
    intro ρ; refine sim_guardQ ?_
    simp only [Comp.eval, simulateQ_bind, ihc, pure_bind, Expr.eval, Env.get]
    cases c.eval ρ <;> simp [Comp.wk1_eval, iha, ihb]
  | letE _ _ ihe ihb =>
    intro ρ; exact sim_guardQ (by simp [Comp.eval, simulateQ_bind, ihe, ihb, Expr.eval])
  | findB _ _ _ ihl ihp =>
    intro ρ; exact sim_guardQ (by
      simp [Comp.eval, simulateQ_bind, ihl, Expr.eval, Env.get, simulateQ_findML, eval_rn1, ihp,
        findML_pure])
  | anyB _ _ _ ihl ihp =>
    intro ρ; exact sim_guardQ (by
      simp [Comp.eval, simulateQ_bind, ihl, Expr.eval, Env.get, simulateQ_anyML, eval_rn1, ihp,
        anyML_pure])
  | mapB _ _ _ ihl ihf =>
    intro ρ; exact sim_guardQ (by
      simp [Comp.eval, simulateQ_bind, ihl, Expr.eval, Env.get, simulateQ_mapML, eval_rn1, ihf,
        mapML_pure])
  | foldrB _ _ _ _ ihl ihz ihf =>
    intro ρ; refine sim_guardQ ?_
    simp only [Comp.eval, simulateQ_bind, ihl, pure_bind, Expr.eval, Env.get, simulateQ_foldML,
      foldML_pure, eval_wk2, ihz, eval_rn3, ihf]
    rw [foldl_rev_take_eq_foldr _ _ _ _ (List.length_take_le _ _)]
  | _ =>
    intro ρ; exact sim_guardQ (by
      simp [Comp.eval, simulateQ_bind, Expr.eval, Env.get, Comp.wk1_eval, eval_wk2, *])

theorem AnsOK.emb_map (hA : AnsOK I E tbl stbl ans) {β : Type} (i : ι) (f : T i → β) :
    simulateQ ans ((fun a => f (E.cast i a)) <$> (liftM (T'.query (E.emb i)) : OracleComp T' _)) =
      f <$> (liftM (T.query i) : OracleComp T _) := by
  rw [simulateQ_map, simulateQ_spec_query, ← hA.emb i, Functor.map_map]

theorem AnsOK.samp_map (hA : AnsOK I E tbl stbl ans) (s : I.smp.Samp) (h : (stbl s).isSome = true)
    (x : (I.smp.sDom s).denote) :
    simulateQ ans (((stbl s).get h).dec x <$>
        (liftM (T'.query (((stbl s).get h).q x)) : OracleComp T' _)) =
      I.liftP (I.smp.samp s x) := by
  rw [simulateQ_map, simulateQ_spec_query]; exact hA.samp s h x

/-- **Computation simulation.** The lifted program, simulated under a correct answerer, is the
original program. -/
theorem simulateQ_liftC_eval (hA : AnsOK I E tbl stbl ans) {Γ : List (Ty S)} {t : Ty S}
    (c : Comp O I Γ t) : ∀ ρ : Env Γ,
      simulateQ ans ((liftC I E tbl stbl c).eval ρ) = c.eval ρ := by
  have hL := fun {Γ' : List (Ty S)} {t' : Ty S} (e : Expr O Γ' t') =>
    simulateQ_liftE_eval (I := I) (E := E) (tbl := tbl) (stbl := stbl) hA e
  induction c with
  | ret e => intro ρ; exact hL e ρ
  | bind _ _ ihc ihk => intro ρ; simp only [liftC, Comp.eval, simulateQ_bind, ihc, ihk]
  | ite b _ _ ihc ihd =>
    intro ρ; simp only [liftC]; split
    · simp only [Comp.eval]; cases b.eval ρ <;> simp [ihc, ihd]
    · simp only [Comp.eval, simulateQ_bind, hL, pure_bind, Expr.eval, Env.get]
      cases b.eval ρ <;> simp [Comp.wk1_eval, ihc, ihd]
  | caseOpt e _ _ ihn ihs =>
    intro ρ; simp only [liftC]; split
    · simp only [Comp.eval]; cases e.eval ρ <;> simp [ihn, ihs]
    · simp only [Comp.eval, simulateQ_bind, hL, pure_bind, Expr.eval, Env.get]
      cases e.eval ρ <;> simp [Comp.wk1_eval, eval_rn1, ihn, ihs]
  | caseSum e _ _ ihl ihr =>
    intro ρ; simp only [liftC]; split
    · simp only [Comp.eval]; cases e.eval ρ <;> simp [ihl, ihr]
    · simp only [Comp.eval, simulateQ_bind, hL, pure_bind, Expr.eval, Env.get]
      cases e.eval ρ <;> simp [eval_rn1, ihl, ihr]
  | sample s e =>
    intro ρ; simp only [liftC]; split
    · next h =>
      by_cases hq : qFree tbl e = true
      · simp only [hq, ↓reduceIte]; exact hA.samp_map s h (e.eval ρ)
      · simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.eval]
        exact (simulateQ_bind (impl := ans) _ _).trans (by rw [hL, pure_bind]; exact hA.samp_map s h _)
    · by_cases hq : qFree tbl e = true
      · simp only [hq, ↓reduceIte]; exact hA.simulateQ_liftP _
      · simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.eval]
        exact (simulateQ_bind (impl := ans) _ _).trans (by rw [hL, pure_bind]; exact hA.simulateQ_liftP _)
  | query g e =>
    intro ρ; simp only [liftC]
    by_cases hq : qFree tbl e = true
    · simp only [hq, ↓reduceIte]; exact hA.emb_map (I.enc g (e.eval ρ)) (I.dec g (e.eval ρ))
    · simp only [hq, Bool.false_eq_true, ↓reduceIte, Comp.eval]
      exact (simulateQ_bind (impl := ans) _ _).trans
        (by rw [hL, pure_bind]; exact hA.emb_map _ _)
  | iter _ _ _ ihb =>
    intro ρ; simp only [liftC]; split
    · simp only [Comp.eval, simulateQ_iterM, ihb]
    · simp only [Comp.eval, simulateQ_bind, hL, pure_bind, Expr.eval, Env.get, simulateQ_iterM,
        eval_rn1, ihb]
  | findM _ _ _ ihp =>
    intro ρ; simp only [liftC]; split
    · simp only [Comp.eval, simulateQ_findML, ihp]
    · simp only [Comp.eval, simulateQ_bind, hL, pure_bind, Expr.eval, Env.get, simulateQ_findML,
        eval_rn1, ihp]
  | anyM _ _ _ ihp =>
    intro ρ; simp only [liftC]; split
    · simp only [Comp.eval, simulateQ_anyML, ihp]
    · simp only [Comp.eval, simulateQ_bind, hL, pure_bind, Expr.eval, Env.get, simulateQ_anyML,
        eval_rn1, ihp]
  | mapM _ _ _ ihf =>
    intro ρ; simp only [liftC]; split
    · simp only [Comp.eval, simulateQ_mapML, ihf]
    · simp only [Comp.eval, simulateQ_bind, hL, pure_bind, Expr.eval, Env.get, simulateQ_mapML,
        eval_rn1, ihf]
  | consumeFirstM K _ _ _ ihp =>
    intro ρ; simp only [liftC]; split
    · simp only [Comp.eval, simulateQ_consumeFirstML, ihp]
    · conv_rhs => rw [Comp.eval, ← consumeFirstML_pairs _ _ _ K (List.length_take_le _ _)]
      simp only [Comp.eval, simulateQ_bind, hL, pure_bind, Expr.eval, Env.get, simulateQ_mapML,
        eval_rn1, simulateQ_pure, mapML_pure, simulateQ_consumeFirstML, eval_rn13, ihp,
        List.take_take, min_self, List.map_take, map_eq_bind_pure_comp]; rfl
  | foldM _ _ _ _ ihf =>
    intro ρ; simp only [liftC]; split
    · simp only [Comp.eval, simulateQ_foldML, ihf]
    · simp only [Comp.eval, simulateQ_bind, hL, pure_bind, Expr.eval, Env.get, Comp.wk1_eval,
        simulateQ_foldML, eval_rn2, ihf]

end Sim

/-! ## Static cost of the lift -/

section Cost

variable {I : Iface S T} {E : TEmbed T T'} {tbl : OpQTbl O T'} {stbl : SampQTbl I T'}

@[simp] theorem withOpQ_qCost_inl (g : {o : O.Op // (tbl o).isSome = true}) :
    (withOpQ I E tbl stbl).qCost (.inl g) = O.cost g.1 := rfl

@[simp] theorem withOpQ_qCost_inr_inl (g : {s : I.smp.Samp // (stbl s).isSome = true}) :
    (withOpQ I E tbl stbl).qCost (.inr (.inl g)) = I.smp.sCost g.1 := rfl

@[simp] theorem withOpQ_qCost_inr_inr (g : I.Tag) :
    (withOpQ I E tbl stbl).qCost (.inr (.inr g)) = I.qCost g := rfl

/-- Every tabled op's post-op is cheap relative to the op: `post.cost + 4 ≤ 9 * O.cost o`. -/
@[expose] def PostLe (tbl : OpQTbl O T') : Prop :=
  ∀ o (h : (tbl o).isSome = true), ((tbl o).get h).post.cost + 4 ≤ 9 * O.cost o

theorem liftE_cost_le' (hc1 : ∀ o, 1 ≤ O.cost o) (hP : PostLe tbl) {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) : 1 ≤ e.cost ∧ (liftE I E tbl stbl e).cost ≤ 10 * e.cost := by
  induction e with
  | op o _ iha =>
    obtain ⟨ha, iha⟩ := iha; have := hc1 o
    refine ⟨by simp only [Expr.cost]; omega, ?_⟩
    by_cases h : (tbl o).isSome = true
    · have := hP o h
      simp only [liftE, h, ↓reduceDIte, Comp.cost, Expr.cost, withOpQ_qCost_inl]
      erw [OpQ.postE_cost]; omega
    · simp only [liftE, h, ↓reduceDIte, Bool.false_eq_true, guardQ]
      split_ifs <;> simp only [Comp.cost, Expr.cost] <;> omega
  | findB K _ _ ihl ihp | anyB K _ _ ihl ihp | mapB K _ _ ihl ihp =>
    obtain ⟨hl, ihl⟩ := ihl; obtain ⟨hp, ihp⟩ := ihp; have := Nat.mul_le_mul_left K ihp
    refine ⟨by simp only [Expr.cost]; omega, ?_⟩
    simp only [liftE, guardQ]
    split_ifs <;> simp only [Comp.cost, Expr.cost, Comp.renameM_cost] <;> nlinarith
  | foldrB K _ _ _ ihl ihz ihf =>
    obtain ⟨hl, ihl⟩ := ihl; obtain ⟨hz, ihz⟩ := ihz; obtain ⟨hf, ihf⟩ := ihf
    have := Nat.mul_le_mul_left K ihf
    refine ⟨by simp only [Expr.cost]; omega, ?_⟩
    simp only [liftE, guardQ]
    split_ifs <;> simp only [Comp.cost, Expr.cost, Comp.renameM_cost, Comp.wk2] <;> nlinarith
  | _ =>
    try casesm* _ ∧ _
    refine ⟨Expr.one_le_cost _, ?_⟩
    simp only [liftE, guardQ]; try split_ifs
    all_goals
      simp only [Comp.cost, Expr.cost, Comp.renameM_cost, Comp.wk1, Comp.wk2, bits, max_def] at *
    all_goals first | omega | (split_ifs at * <;> omega)

@[simp] theorem withOpQ_sCost (s : I.smp.Samp) :
    (withOpQ I E tbl stbl).smp.sCost s = I.smp.sCost s := rfl

theorem ite_le_of {α : Type} {c : Prop} [Decidable c] (f : α → ℕ) (x y : α) {B : ℕ}
    (hx : f x ≤ B) (hy : f y ≤ B) : f (if c then x else y) ≤ B := by
  split <;> assumption

theorem liftC_cost_le' (hc1 : ∀ o, 1 ≤ O.cost o) (hP : PostLe tbl) {Γ : List (Ty S)} {t : Ty S}
    (c : Comp O I Γ t) : 1 ≤ c.cost ∧ (liftC I E tbl stbl c).cost ≤ 20 * c.cost := by
  refine ⟨CryptoVerification.E2E.Costed.Comp.one_le_cost c, ?_⟩
  induction c with
  | ret e =>
    have := liftE_cost_le' (I := I) (E := E) (tbl := tbl) (stbl := stbl) hc1 hP e
    simp only [liftC, Comp.cost]; omega
  | bind _ _ ihc ihk => simp only [liftC, Comp.cost]; omega
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
    have := liftE_cost_le' (I := I) (E := E) (tbl := tbl) (stbl := stbl) hc1 hP b
    simp only [liftC]
    split_ifs <;> simp only [Comp.cost, Expr.cost, Comp.renameM_cost, Comp.wk1, max_def] <;>
      split_ifs <;> omega
  | sample s e =>
    obtain ⟨h1, h2⟩ := liftE_cost_le' (I := I) (E := E) (tbl := tbl) (stbl := stbl) hc1 hP e
    simp only [liftC]; split
    · refine ite_le_of Comp.cost _ _ ?_ ?_
      · simp only [Comp.cost, withOpQ_qCost_inr_inl]; exact Nat.le_mul_of_pos_left _ (by decide)
      · simp only [Comp.cost, Expr.cost, withOpQ_qCost_inr_inl]; omega
    · refine ite_le_of Comp.cost _ _ ?_ ?_
      · simp only [Comp.cost, withOpQ_sCost]; exact Nat.le_mul_of_pos_left _ (by decide)
      · simp only [Comp.cost, Expr.cost, withOpQ_sCost]; omega
  | query g e =>
    obtain ⟨h1, h2⟩ := liftE_cost_le' (I := I) (E := E) (tbl := tbl) (stbl := stbl) hc1 hP e
    simp only [liftC]; refine ite_le_of Comp.cost _ _ ?_ ?_
    · simp only [Comp.cost, withOpQ_qCost_inr_inr]; exact Nat.le_mul_of_pos_left _ (by decide)
    · simp only [Comp.cost, Expr.cost, withOpQ_qCost_inr_inr]; omega
  | iter K e _ ih | findM K e _ ih | anyM K e _ ih | mapM K e _ ih =>
    have := liftE_cost_le' (I := I) (E := E) (tbl := tbl) (stbl := stbl) hc1 hP e
    have := Nat.mul_le_mul_left K ih
    simp only [liftC]; split_ifs <;> simp only [Comp.cost, Expr.cost, Comp.renameM_cost] <;> nlinarith
  | consumeFirstM K l _ mk ihp =>
    have := liftE_cost_le' (I := I) (E := E) (tbl := tbl) (stbl := stbl) hc1 hP l
    have hmk := liftE_cost_le' (I := I) (E := E) (tbl := tbl) (stbl := stbl) hc1 hP mk
    have := Nat.mul_le_mul_left K ihp; have := Nat.mul_le_mul_left K hmk.2
    have := Expr.one_le_cost mk
    simp only [liftC]; split_ifs <;> simp only [Comp.cost, Expr.cost, Comp.renameM_cost] <;> nlinarith
  | foldM K l z _ ihf =>
    have := liftE_cost_le' (I := I) (E := E) (tbl := tbl) (stbl := stbl) hc1 hP l
    have := liftE_cost_le' (I := I) (E := E) (tbl := tbl) (stbl := stbl) hc1 hP z
    have := Nat.mul_le_mul_left K ihf
    simp only [liftC]
    split_ifs <;> simp only [Comp.cost, Expr.cost, Comp.renameM_cost, Comp.wk1] <;> nlinarith

/-- Lifting a computation multiplies its static cost by at most `20`, provided every op costs at
least `1`. -/
theorem liftC_cost_le (hc1 : ∀ o, 1 ≤ O.cost o) (hP : PostLe tbl) {Γ : List (Ty S)} {t : Ty S}
    (c : Comp O I Γ t) : (liftC I E tbl stbl c).cost ≤ 20 * c.cost :=
  (liftC_cost_le' hc1 hP c).2

end Cost

section Red

variable (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
variable {κ : Type} {G : OracleSpec κ} {C : GameCodec S G} {rIn aIn aOut out ch rIn2 : Ty S}

/-- Op-as-query lift of a single-stage reduction: every component goes through `liftC`. -/
@[expose] def liftRed (R : CostedReduction O I G C rIn aIn aOut out) :
    CostedReduction O (withOpQ I E tbl stbl) G C rIn aIn aOut out where
  σ := R.σ
  init := liftC I E tbl stbl R.init
  handle := liftC I E tbl stbl R.handle
  finish := liftC I E tbl stbl R.finish

/-- Op-as-query lift of a two-stage reduction. -/
@[expose, reducible] def liftRed2 (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out) :
    TwoStageCostedReduction O (withOpQ I E tbl stbl) G C rIn aIn aOut ch rIn2 out where
  σ := R.σ
  π := R.π
  init := liftC I E tbl stbl R.init
  handlePre := liftC I E tbl stbl R.handlePre
  chDone := liftC I E tbl stbl R.chDone
  resume := liftC I E tbl stbl R.resume
  handlePost := liftC I E tbl stbl R.handlePost
  finish := liftC I E tbl stbl R.finish

@[simp] theorem liftRed_σ (R : CostedReduction O I G C rIn aIn aOut out) :
    (liftRed I E tbl stbl R).σ = R.σ := rfl
@[simp] theorem liftRed_init (R : CostedReduction O I G C rIn aIn aOut out) :
    (liftRed I E tbl stbl R).init = liftC I E tbl stbl R.init := rfl
@[simp] theorem liftRed_handle (R : CostedReduction O I G C rIn aIn aOut out) :
    (liftRed I E tbl stbl R).handle = liftC I E tbl stbl R.handle := rfl
@[simp] theorem liftRed_finish (R : CostedReduction O I G C rIn aIn aOut out) :
    (liftRed I E tbl stbl R).finish = liftC I E tbl stbl R.finish := rfl
@[simp] theorem liftRed2_init (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out) :
    (liftRed2 I E tbl stbl R).init = liftC I E tbl stbl R.init := rfl
@[simp] theorem liftRed2_handlePre (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out) :
    (liftRed2 I E tbl stbl R).handlePre = liftC I E tbl stbl R.handlePre := rfl
@[simp] theorem liftRed2_chDone (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out) :
    (liftRed2 I E tbl stbl R).chDone = liftC I E tbl stbl R.chDone := rfl
@[simp] theorem liftRed2_resume (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out) :
    (liftRed2 I E tbl stbl R).resume = liftC I E tbl stbl R.resume := rfl
@[simp] theorem liftRed2_handlePost (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out) :
    (liftRed2 I E tbl stbl R).handlePost = liftC I E tbl stbl R.handlePost := rfl
@[simp] theorem liftRed2_finish (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out) :
    (liftRed2 I E tbl stbl R).finish = liftC I E tbl stbl R.finish := rfl

variable {I E tbl stbl} {ans : QueryImpl T' (OracleComp T)}

theorem simulateQ_run_hom {σ α : Type}
    {impl' : QueryImpl (unifSpec + G) (StateT σ (OracleComp T'))}
    {impl : QueryImpl (unifSpec + G) (StateT σ (OracleComp T))}
    (hStep : ∀ q s, simulateQ ans ((impl' q).run s) = (impl q).run s)
    (oa : OracleComp (unifSpec + G) α) :
    ∀ s, simulateQ ans ((simulateQ impl' oa).run s) = (simulateQ impl oa).run s := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _; simp [StateT.run_pure]
  | query_bind q _ ih =>
    intro s; simp only [simulateQ_query_bind, StateT.run_bind]
    change simulateQ ans ((impl' q).run s >>= fun p => (simulateQ impl' _).run p.2) =
      ((impl q).run s >>= fun p => (simulateQ impl _).run p.2)
    rw [simulateQ_bind, hStep]; exact bind_congr fun p => ih p.1 p.2

theorem AnsOK.fwdU (hA : AnsOK I E tbl stbl ans) (n : ℕ) :
    simulateQ ans ((withOpQ I E tbl stbl).fwdU n) = I.fwdU n :=
  hA.simulateQ_embed _

theorem handlerImpl_liftC_step (hA : AnsOK I E tbl stbl ans) {σ : Ty S}
    (h : Comp O I [σ, C.Q] (.prod C.R σ)) (q : (unifSpec + G).Domain) (s : σ.denote) :
    simulateQ ans ((handlerImpl (C := C) (liftC I E tbl stbl h) q).run s) =
      (handlerImpl (C := C) h q).run s := by
  rcases q with n | t
  · simp [handlerImpl, StateT.run_lift, hA.fwdU]
  · simp [handlerImpl, StateT.run_mk, simulateQ_liftC_eval hA]

/-- **Reduction simulation.** -/
theorem simulateQ_liftRed_eval (hA : AnsOK I E tbl stbl ans)
    (R : CostedReduction O I G C rIn aIn aOut out)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    simulateQ ans ((liftRed I E tbl stbl R).eval A x) = R.eval A x := by
  unfold CostedReduction.eval
  simp only [liftRed_σ, liftRed_init, liftRed_handle, liftRed_finish, CostedReduction.impl]
  rw [simulateQ_bind, simulateQ_liftC_eval hA]
  refine bind_congr fun _ => ?_
  rw [simulateQ_bind]
  erw [simulateQ_run_hom (handlerImpl_liftC_step hA R.handle)]
  exact bind_congr fun _ => simulateQ_liftC_eval hA _ _

theorem runFuel_pure' {ι₀ : Type} {T₀ : OracleSpec ι₀} {I' : Iface S T₀} {σ : Ty S}
    (h : Comp O I' [σ, C.Q] (.prod C.R σ)) {α : Type} (dflt a : α) (f : ℕ) (s : σ.denote) :
    runFuel (C := C) h dflt (pure a) f s = pure (a, s) := by
  simp only [runFuel, construct_pure]

theorem runFuel_inl' {ι₀ : Type} {T₀ : OracleSpec ι₀} {I' : Iface S T₀} {σ : Ty S}
    (h : Comp O I' [σ, C.Q] (.prod C.R σ)) {α : Type} (dflt : α) (n : ℕ)
    (mx : (unifSpec + G).Range (.inl n) → OracleComp (unifSpec + G) α) (f : ℕ) (s : σ.denote) :
    runFuel (C := C) h dflt (liftM (OracleSpec.query (spec := unifSpec + G) (.inl n)) >>= mx) f s =
      (I'.fwdU n >>= fun u => runFuel (C := C) h dflt (mx u) f s) := by
  simp only [runFuel, construct_query_bind]

theorem runFuel_inr_zero' {ι₀ : Type} {T₀ : OracleSpec ι₀} {I' : Iface S T₀} {σ : Ty S}
    (h : Comp O I' [σ, C.Q] (.prod C.R σ)) {α : Type} (dflt : α) (t : κ)
    (mx : (unifSpec + G).Range (.inr t) → OracleComp (unifSpec + G) α) (s : σ.denote) :
    runFuel (C := C) h dflt (liftM (OracleSpec.query (spec := unifSpec + G) (.inr t)) >>= mx) 0 s =
      pure (dflt, s) := by
  simp only [runFuel, construct_query_bind]

theorem runFuel_inr_succ' {ι₀ : Type} {T₀ : OracleSpec ι₀} {I' : Iface S T₀} {σ : Ty S}
    (h : Comp O I' [σ, C.Q] (.prod C.R σ)) {α : Type} (dflt : α) (t : κ)
    (mx : (unifSpec + G).Range (.inr t) → OracleComp (unifSpec + G) α) (f : ℕ) (s : σ.denote) :
    runFuel (C := C) h dflt
        (liftM (OracleSpec.query (spec := unifSpec + G) (.inr t)) >>= mx) (f + 1) s =
      (h.eval (.cons s (.cons (C.qenc t) .nil)) >>= fun p =>
        runFuel (C := C) h dflt (mx (C.rdec t p.1)) f p.2) := by
  simp only [runFuel, construct_query_bind]

theorem simulateQ_runFuel_liftC (hA : AnsOK I E tbl stbl ans) {σ : Ty S}
    (h : Comp O I [σ, C.Q] (.prod C.R σ)) {α : Type} (dflt : α)
    (oa : OracleComp (unifSpec + G) α) :
    ∀ (f : ℕ) (s : σ.denote),
      simulateQ ans (runFuel (C := C) (liftC I E tbl stbl h) dflt oa f s) =
        runFuel (C := C) h dflt oa f s := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _; rw [runFuel_pure', runFuel_pure', simulateQ_pure]
  | query_bind q _ ih =>
    intro f s; rcases q with n | t
    · rw [runFuel_inl', runFuel_inl', simulateQ_bind, hA.fwdU]
      exact bind_congr fun u => ih u f s
    · cases f with
      | zero => rw [runFuel_inr_zero', runFuel_inr_zero', simulateQ_pure]
      | succ f =>
        rw [runFuel_inr_succ', runFuel_inr_succ', simulateQ_bind, simulateQ_liftC_eval hA]
        exact bind_congr fun p => ih _ f p.2

theorem run1_pure' {ι₀ : Type} {T₀ : OracleSpec ι₀} {I' : Iface S T₀}
    (R : TwoStageCostedReduction O I' G C rIn aIn aOut ch rIn2 out)
    {α : Type} (dflt a : α) (f : ℕ) (s : R.σ.denote) :
    R.run1 dflt (pure a) f s = pure (.done a s) := by
  simp only [TwoStageCostedReduction.run1, construct_pure]

theorem run1_inl' {ι₀ : Type} {T₀ : OracleSpec ι₀} {I' : Iface S T₀}
    (R : TwoStageCostedReduction O I' G C rIn aIn aOut ch rIn2 out)
    {α : Type} (dflt : α) (n : ℕ)
    (mx : (unifSpec + G).Range (.inl n) → OracleComp (unifSpec + G) α) (f : ℕ) (s : R.σ.denote) :
    R.run1 dflt (liftM (OracleSpec.query (spec := unifSpec + G) (.inl n)) >>= mx) f s =
      (I'.fwdU n >>= fun u => R.run1 dflt (mx u) f s) := by
  simp only [TwoStageCostedReduction.run1, construct_query_bind]

theorem run1_inr_zero' {ι₀ : Type} {T₀ : OracleSpec ι₀} {I' : Iface S T₀}
    (R : TwoStageCostedReduction O I' G C rIn aIn aOut ch rIn2 out)
    {α : Type} (dflt : α) (t : κ)
    (mx : (unifSpec + G).Range (.inr t) → OracleComp (unifSpec + G) α) (s : R.σ.denote) :
    R.run1 dflt (liftM (OracleSpec.query (spec := unifSpec + G) (.inr t)) >>= mx) 0 s =
      pure (.done dflt s) := by
  simp only [TwoStageCostedReduction.run1, construct_query_bind]

theorem run1_inr_succ' {ι₀ : Type} {T₀ : OracleSpec ι₀} {I' : Iface S T₀}
    (R : TwoStageCostedReduction O I' G C rIn aIn aOut ch rIn2 out)
    {α : Type} (dflt : α) (t : κ)
    (mx : (unifSpec + G).Range (.inr t) → OracleComp (unifSpec + G) α) (f : ℕ) (s : R.σ.denote) :
    R.run1 dflt (liftM (OracleSpec.query (spec := unifSpec + G) (.inr t)) >>= mx) (f + 1) s =
      (R.handlePre.eval (.cons s (.cons (C.qenc t) .nil)) >>= fun res =>
        match res with
        | .inl (v, s') => R.run1 dflt (mx (C.rdec t v)) f s'
        | .inr (c, p, s') => pure (.paused t c p s' mx)) := by
  simp only [TwoStageCostedReduction.run1, construct_query_bind]
  exact bind_congr fun res => by rcases res with ⟨_, _⟩ | ⟨_, _, _⟩ <;> rfl

theorem simulateQ_run1_liftRed2 (hA : AnsOK I E tbl stbl ans)
    (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out) {α : Type} (dflt : α)
    (oa : OracleComp (unifSpec + G) α) :
    ∀ (f : ℕ) (s : R.σ.denote),
      simulateQ ans ((liftRed2 I E tbl stbl R).run1 dflt oa f s) = R.run1 dflt oa f s := by
  induction oa using OracleComp.inductionOn with
  | pure _ => intro _ _; rw [run1_pure', run1_pure', simulateQ_pure]
  | query_bind q _ ih =>
    intro f s; rcases q with n | t
    · rw [run1_inl', run1_inl', simulateQ_bind, hA.fwdU]
      exact bind_congr fun u => ih u f s
    · cases f with
      | zero => rw [run1_inr_zero', run1_inr_zero', simulateQ_pure]
      | succ f =>
        rw [run1_inr_succ', run1_inr_succ', simulateQ_bind, liftRed2_handlePre,
          simulateQ_liftC_eval hA]
        refine bind_congr fun res => ?_
        rcases res with ⟨_, _⟩ | ⟨_, _, _⟩
        · exact ih _ f _
        · simp

theorem simulateQ_liftRed2_eval1 (hA : AnsOK I E tbl stbl ans)
    (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) (fuel : ℕ)
    (dflt : aOut.denote) :
    simulateQ ans ((liftRed2 I E tbl stbl R).eval1 A x fuel dflt) = R.eval1 A x fuel dflt := by
  simp only [TwoStageCostedReduction.eval1]
  rw [simulateQ_bind, simulateQ_liftC_eval hA]
  refine bind_congr fun _ => ?_
  rw [simulateQ_bind, simulateQ_run1_liftRed2 hA]
  refine bind_congr fun m => ?_
  rcases m with ⟨_, _⟩ | ⟨_, _, _, _, _⟩
  · rw [simulateQ_bind, simulateQ_liftC_eval hA]; simp
  · simp

theorem simulateQ_liftRed2_eval2 (hA : AnsOK I E tbl stbl ans)
    (R : TwoStageCostedReduction O I G C rIn aIn aOut ch rIn2 out)
    (m : Mid G aOut.denote R.π.denote R.σ.denote ch.denote) (y : rIn2.denote) (fuel : ℕ)
    (dflt : aOut.denote) :
    simulateQ ans ((liftRed2 I E tbl stbl R).eval2 m y fuel dflt) = R.eval2 m y fuel dflt := by
  rcases m with ⟨_, _⟩ | ⟨_, _, _, _, _⟩
  · simp only [TwoStageCostedReduction.eval2, pure_bind]; exact simulateQ_liftC_eval hA _ _
  · simp only [TwoStageCostedReduction.eval2]
    rw [simulateQ_bind, simulateQ_liftC_eval hA]
    refine bind_congr fun _ => ?_
    rw [simulateQ_bind, simulateQ_runFuel_liftC hA]
    exact bind_congr fun _ => simulateQ_liftC_eval hA _ _

end Red

/-! ## Static cost and query bounds of the lifted reductions -/

section CostRed

variable {I : Iface S T} {E : TEmbed T T'} {tbl : OpQTbl O T'} {stbl : SampQTbl I T'}
variable {κ : Type} {G : OracleSpec κ} {C : GameCodec S G} {rIn aIn aOut out ch rIn2 : Ty S}

@[simp] theorem withOpQ_uCost : (withOpQ I E tbl stbl).uCost = I.uCost := rfl

/-- Weighted static query count is at most static cost when tag/sampler weights are at most costs. -/
theorem Comp.queries_le_cost {ι₀ : Type} {T₀ : OracleSpec ι₀} {I' : Iface S T₀}
    (w : I'.Tag → ℕ) (ws : I'.smp.Samp → ℕ) (hw : ∀ g, w g ≤ I'.qCost g)
    (hws : ∀ s, ws s ≤ I'.smp.sCost s) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I' Γ t) :
    c.queries w ws ≤ c.cost := by
  induction c with
  | ret _ => simp only [Comp.queries]; omega
  | bind _ _ ihc ihk => simp only [Comp.queries, Comp.cost]; omega
  | ite _ _ _ ihc ihd | caseOpt _ _ _ ihc ihd | caseSum _ _ _ ihc ihd =>
    simp only [Comp.queries, Comp.cost]; exact le_trans (max_le_max ihc ihd) (by omega)
  | sample s _ => have := hws s; simp only [Comp.queries, Comp.cost]; omega
  | query g _ => have := hw g; simp only [Comp.queries, Comp.cost]; omega
  | iter K _ _ ih | findM K _ _ ih | anyM K _ _ ih | mapM K _ _ ih
  | consumeFirstM K _ _ _ ih | foldM K _ _ _ ih =>
    have := Nat.mul_le_mul_left K ih; simp only [Comp.queries, Comp.cost]; nlinarith

theorem max_step_le20 (u a b c : ℕ) (h : a ≤ 20 * b) :
    max u (a + c) ≤ 20 * max u (b + c) := by
  rcases le_total u (b + c) with h' | h'
  · rw [max_eq_right h']; exact max_le (by omega) (by omega)
  · rw [max_eq_left h']; exact max_le (by omega) (by omega)

/-- The lifted single-stage reduction costs at most `20×` the original. -/
theorem liftRed_totalCost_le (hc1 : ∀ o, 1 ≤ O.cost o) (hP : PostLe tbl)
    (R : CostedReduction O I G C rIn aIn aOut out) (q : ℕ) :
    (liftRed I E tbl stbl R).totalCost q ≤ 20 * R.totalCost q := by
  have hI := liftC_cost_le (E := E) (tbl := tbl) (stbl := stbl) hc1 hP R.init
  have hF := liftC_cost_le (E := E) (tbl := tbl) (stbl := stbl) hc1 hP R.finish
  have hH := Nat.mul_le_mul_left q (max_step_le20 I.uCost _ _ C.codecCost
    (liftC_cost_le (E := E) (tbl := tbl) (stbl := stbl) hc1 hP R.handle))
  have hMul : q * (20 * max I.uCost (R.handle.cost + C.codecCost)) =
      20 * (q * max I.uCost (R.handle.cost + C.codecCost)) := by ring
  show (liftC I E tbl stbl R.init).cost +
      q * max (withOpQ I E tbl stbl).uCost ((liftC I E tbl stbl R.handle).cost + C.codecCost) +
      (liftC I E tbl stbl R.finish).cost ≤
    20 * (R.init.cost + q * max I.uCost (R.handle.cost + C.codecCost) + R.finish.cost)
  simp only [withOpQ_uCost]; omega

/-- Weighted queries of the lifted single-stage reduction are bounded by its own total cost. -/
theorem liftRed_totalQueries_le_totalCost (R : CostedReduction O I G C rIn aIn aOut out)
    (w : (withOpQ I E tbl stbl).Tag → ℕ) (ws : I.smp.Samp → ℕ)
    (hw : ∀ g, w g ≤ (withOpQ I E tbl stbl).qCost g) (hws : ∀ s, ws s ≤ I.smp.sCost s) (q : ℕ) :
    (liftRed I E tbl stbl R).totalQueries w ws q ≤ (liftRed I E tbl stbl R).totalCost q := by
  have := Comp.queries_le_cost w ws hw hws (liftRed I E tbl stbl R).init
  have := Comp.queries_le_cost w ws hw hws (liftRed I E tbl stbl R).finish
  have hh := Comp.queries_le_cost w ws hw hws (liftRed I E tbl stbl R).handle
  have := Nat.mul_le_mul_left q (le_trans (le_trans hh (Nat.le_add_right _ C.codecCost))
    (le_max_right (withOpQ I E tbl stbl).uCost _))
  simp only [CostedReduction.totalQueries, CostedReduction.totalCost]; omega

end CostRed

end Computational.Proofs.ReductionDsl.OpQuery
