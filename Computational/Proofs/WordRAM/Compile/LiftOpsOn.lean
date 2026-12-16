/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.OpQueryRest  -- proof-setup: allow-public-import (withOpQ, liftE, liftC, liftRed, liftRed2, inlR, inlRed, inlRed2)
public import Computational.Proofs.WordRAM.Compile.CompCompileOpsOn  -- proof-setup: allow-public-import (ExprOps, CompOps, RedOps)
public import Computational.Proofs.WordRAM.Compile.CodeSizeFuel  -- proof-setup: allow-public-import (Red2Ops)
public import Computational.Proofs.WordRAM.Compile.CompileSimOn  -- proof-setup: allow-public-import (QueriesIn, RedQueriesIn)
public import Computational.Proofs.WordRAM.Compile.CompileSim2On  -- proof-setup: allow-public-import (RedQueriesIn2)

/-!
# Operator-set & query-tag preservation through `OpQuery` lifting and `addRest` (`LiftOpsOn`)
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.LiftOpsOn

open OracleSpec OracleComp
open _root_.ReductionDsl (Sig Ty Var Env Ops Expr Comp Iface GameCodec CostedReduction
  TwoStageCostedReduction emptyOps)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed OpQ OpQTbl SampQTbl RestQ Iface.addRest
  withOpQ qFree guardQ liftE liftC liftRed liftRed2 Comp.inlR inlRed inlRed2)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (ExprOps CompOps RedOps)
open Computational.Proofs.WordRAM.Compile.CompCompileOpsOn (ExprOps.mono exprOpsB
  exprOps_of_exprOpsB)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (Red2Ops)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSim2On (RedQueriesIn2)

variable {S : Sig} {O : Ops S}

/-! ## 1. Monotonicity and variable renaming -/

theorem CompOps.mono {ι : Type} {T : OracleSpec ι} {I : Iface S T} {P Q : O.Op → Prop}
    (hPQ : ∀ o, P o → Q o) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) (h : CompOps P c) :
    CompOps Q c := by
  induction c with
  | ret e | sample _ e | query _ e => exact ExprOps.mono hPQ e h
  | bind _ _ ihc ihk => exact ⟨ihc h.1, ihk h.2⟩
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
    exact ⟨ExprOps.mono hPQ b h.1, ihc h.2.1, ihd h.2.2⟩
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
    exact ⟨ExprOps.mono hPQ e h.1, ih h.2⟩
  | consumeFirstM _ l _ mk ih => exact ⟨ExprOps.mono hPQ l h.1, ih h.2.1, ExprOps.mono hPQ mk h.2.2⟩
  | foldM _ l z _ ih => exact ⟨ExprOps.mono hPQ l h.1, ExprOps.mono hPQ z h.2.1, ih h.2.2⟩

theorem exprOps_renameM {P : O.Op → Prop} {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    ∀ {Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u), ExprOps P (e.renameM ξ) ↔ ExprOps P e := by
  induction e <;> intro Δ ξ <;> simp only [Expr.renameM, ExprOps, *]

theorem compOps_renameM {ι : Type} {T : OracleSpec ι} {I : Iface S T} {P : O.Op → Prop}
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    ∀ {Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u),
      CompOps P (c.renameM ξ) ↔ CompOps P c := by
  induction c <;> intro Δ ξ <;> simp only [Comp.renameM, CompOps, exprOps_renameM, *]

theorem queriesIn_renameM {ι : Type} {T : OracleSpec ι} {I : Iface S T} {U : I.Tag → Prop}
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    ∀ {Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u),
      QueriesIn U (c.renameM ξ) ↔ QueriesIn U c := by
  induction c <;> intro Δ ξ <;> simp only [Comp.renameM, QueriesIn, *]

/-! ## 2. `addRest` retagging -/

section InlR

variable {ι' : Type} {T' : OracleSpec ι'} (I' : Iface S T') (Rt : RestQ S T')

@[simp] theorem compOps_inlR {P : O.Op → Prop} {Γ : List (Ty S)} {t : Ty S}
    (c : Comp O I' Γ t) : CompOps P (Comp.inlR I' Rt c) ↔ CompOps P c := by
  induction c <;> first | exact Iff.rfl | simp only [Comp.inlR, CompOps, *]

theorem redOps_inlRed {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    {P : O.Op → Prop} (R : CostedReduction O I' G Cd rIn aIn aOut out) (h : RedOps P R) :
    RedOps P (inlRed I' Rt R) :=
  ⟨(compOps_inlR I' Rt R.init).2 h.1, (compOps_inlR I' Rt R.handle).2 h.2.1,
    (compOps_inlR I' Rt R.finish).2 h.2.2⟩

theorem red2Ops_inlRed2 {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S} {P : O.Op → Prop}
    (R : TwoStageCostedReduction O I' G Cd rIn aIn aOut ch rIn2 out) (h : Red2Ops P R) :
    Red2Ops P (inlRed2 I' Rt R) :=
  ⟨(compOps_inlR I' Rt R.init).2 h.1, (compOps_inlR I' Rt R.handlePre).2 h.2.1,
    (compOps_inlR I' Rt R.chDone).2 h.2.2.1, (compOps_inlR I' Rt R.resume).2 h.2.2.2.1,
    (compOps_inlR I' Rt R.handlePost).2 h.2.2.2.2.1,
    (compOps_inlR I' Rt R.finish).2 h.2.2.2.2.2⟩

@[simp] theorem queriesIn_inlR {U : (Iface.addRest I' Rt).Tag → Prop} {Γ : List (Ty S)} {t : Ty S}
    (c : Comp O I' Γ t) :
    QueriesIn U (Comp.inlR I' Rt c) ↔ QueriesIn (fun g => U (.inl g)) c := by
  induction c <;> first | exact Iff.rfl | simp only [Comp.inlR, QueriesIn, *]

theorem redQueriesIn_inlRed {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S} {U : (Iface.addRest I' Rt).Tag → Prop}
    (R : CostedReduction O I' G Cd rIn aIn aOut out) (h : RedQueriesIn (fun g => U (.inl g)) R) :
    RedQueriesIn U (inlRed I' Rt R) :=
  ⟨(queriesIn_inlR I' Rt R.init).2 h.init, (queriesIn_inlR I' Rt R.handle).2 h.handle,
    (queriesIn_inlR I' Rt R.finish).2 h.finish⟩

theorem redQueriesIn2_inlRed2 {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S} {U : (Iface.addRest I' Rt).Tag → Prop}
    (R : TwoStageCostedReduction O I' G Cd rIn aIn aOut ch rIn2 out)
    (h : RedQueriesIn2 (fun g => U (.inl g)) R) :
    RedQueriesIn2 U (inlRed2 I' Rt R) :=
  ⟨(queriesIn_inlR I' Rt R.init).2 h.init, (queriesIn_inlR I' Rt R.handlePre).2 h.handlePre,
    (queriesIn_inlR I' Rt R.chDone).2 h.chDone, (queriesIn_inlR I' Rt R.resume).2 h.resume,
    (queriesIn_inlR I' Rt R.handlePost).2 h.handlePost,
    (queriesIn_inlR I' Rt R.finish).2 h.finish⟩

end InlR

/-! ## 3. `OpQuery` lifting -/

section Lift

variable {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
  {I : Iface S T} {Emb : TEmbed T T'} {tbl : OpQTbl O T'} {stbl : SampQTbl I T'}

@[expose] def TblPostOps (P : O.Op → Prop) (tbl : OpQTbl O T') : Prop :=
  ∀ (o : O.Op) (h : (tbl o).isSome = true), ExprOps P ((tbl o).get h).post

theorem tblPostOps_of_some {P : O.Op → Prop} {tbl : OpQTbl O T'}
    (h : ∀ (o : O.Op) (e : OpQ O T' o), tbl o = some e → ExprOps P e.post) :
    TblPostOps P tbl := fun o hs => h o ((tbl o).get hs) (Option.some_get hs).symm

theorem tblPostOps_of_opFree {P : O.Op → Prop} {tbl : OpQTbl O T'}
    (h : ∀ (o : O.Op) (e : OpQ O T' o), tbl o = some e → exprOpsB (fun _ => false) e.post = true) :
    TblPostOps P tbl :=
  tblPostOps_of_some fun o e he =>
    ExprOps.mono (fun _ hf => nomatch hf) e.post (exprOps_of_exprOpsB _ e.post (h o e he))

theorem exprOps_of_qFree {P : O.Op → Prop} {Γ : List (Ty S)} {t : Ty S} {e : Expr O Γ t}
    (hq : qFree tbl e = true) (he : ExprOps (fun o => (tbl o).isSome = true ∨ P o) e) :
    ExprOps P e := by
  induction e with
  | op o _ ih =>
    simp only [qFree, Bool.and_eq_true, Bool.not_eq_true'] at hq
    exact ⟨he.1.resolve_left (by simp [hq.1]), ih hq.2 he.2⟩
  | _ => simp_all [qFree, ExprOps]

private theorem compOps_guardQ {ι₀ : Type} {T₀ : OracleSpec ι₀} {I₀ : Iface S T₀}
    {P : O.Op → Prop} {Γ : List (Ty S)} {t : Ty S} {e : Expr O Γ t} {c : Comp O I₀ Γ t}
    (he : ExprOps (fun o => (tbl o).isSome = true ∨ P o) e) (hc : CompOps P c) :
    CompOps P (guardQ tbl e c) := by
  unfold guardQ; split_ifs with hq; exact exprOps_of_qFree hq he; exact hc

theorem exprOps_liftE {P : O.Op → Prop} (hpost : TblPostOps P tbl)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t)
    (he : ExprOps (fun o => (tbl o).isSome = true ∨ P o) e) :
    CompOps P (liftE I Emb tbl stbl e) := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | op o _ iha =>
    simp only [liftE]; split_ifs with h
    · exact ⟨iha he.2, trivial, (exprOps_renameM _ _).2 (hpost o h)⟩
    · exact compOps_guardQ he ⟨iha he.2, he.1.resolve_left h, trivial⟩
  | letE _ _ iha ihb => exact compOps_guardQ he ⟨iha he.1, ihb he.2⟩
  | ite _ _ _ ihc iha ihb | caseOpt _ _ _ ihc iha ihb | caseSum _ _ _ ihc iha ihb =>
    exact compOps_guardQ he ⟨ihc he.1, trivial, (compOps_renameM _ _).2 (iha he.2.1),
      (compOps_renameM _ _).2 (ihb he.2.2)⟩
  | findB _ _ _ ihl ihp | anyB _ _ _ ihl ihp | mapB _ _ _ ihl ihp =>
    exact compOps_guardQ he ⟨ihl he.1, trivial, (compOps_renameM _ _).2 (ihp he.2)⟩
  | foldrB _ _ _ _ ihl ihz ihf =>
    exact compOps_guardQ he ⟨ihl he.1, ⟨trivial, trivial, trivial, trivial⟩,
      (compOps_renameM _ _).2 (ihz he.2.1), trivial, trivial, (compOps_renameM _ _).2 (ihf he.2.2)⟩
  | tset _ _ _ ihm ihi iha =>
    exact compOps_guardQ he ⟨ihm he.1, (compOps_renameM _ _).2 (ihi he.2.1),
      (compOps_renameM _ _).2 (iha he.2.2), trivial, trivial, trivial⟩
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact compOps_guardQ he ⟨ih he, trivial⟩
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | tget _ _ iha ihb =>
    exact compOps_guardQ he ⟨iha he.1, (compOps_renameM _ _).2 (ihb he.2), trivial, trivial⟩

private theorem ite_prop_of {α : Type} {c : Prop} [Decidable c] (f : α → Prop) (x y : α)
    (hx : c → f x) (hy : ¬c → f y) : f (if c then x else y) := by
  split; exact hx ‹_›; exact hy ‹_›

theorem compOps_liftC {P : O.Op → Prop} (hpost : TblPostOps P tbl)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t)
    (hc : CompOps (fun o => (tbl o).isSome = true ∨ P o) c) :
    CompOps P (liftC I Emb tbl stbl c) := by
  induction c with
  | ret e => exact exprOps_liftE hpost e hc
  | bind _ _ ihc ihk => exact ⟨ihc hc.1, ihk hc.2⟩
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
    simp only [liftC]; split_ifs with hq
    · exact ⟨exprOps_of_qFree hq hc.1, ihc hc.2.1, ihd hc.2.2⟩
    · exact ⟨exprOps_liftE hpost b hc.1, trivial, (compOps_renameM _ _).2 (ihc hc.2.1),
        (compOps_renameM _ _).2 (ihd hc.2.2)⟩
  | sample _ e =>
    simp only [liftC]; split <;>
      exact ite_prop_of (CompOps P) _ _ (fun hq => exprOps_of_qFree hq hc)
        (fun _ => ⟨exprOps_liftE hpost e hc, trivial⟩)
  | query _ e =>
    simp only [liftC]; exact ite_prop_of (CompOps P) _ _ (fun hq => exprOps_of_qFree hq hc)
      (fun _ => ⟨exprOps_liftE hpost e hc, trivial⟩)
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
    simp only [liftC]; split_ifs with hq
    · exact ⟨exprOps_of_qFree hq hc.1, ih hc.2⟩
    · exact ⟨exprOps_liftE hpost e hc.1, trivial, (compOps_renameM _ _).2 (ih hc.2)⟩
  | consumeFirstM _ l _ mk ih =>
    simp only [liftC]; split_ifs with hq
    · simp only [Bool.and_eq_true] at hq
      exact ⟨exprOps_of_qFree hq.1 hc.1, ih hc.2.1, exprOps_of_qFree hq.2 hc.2.2⟩
    · exact ⟨exprOps_liftE hpost l hc.1,
        ⟨trivial, (compOps_renameM _ _).2 (exprOps_liftE hpost mk hc.2.2), trivial, trivial⟩,
        ⟨trivial, ⟨trivial, (compOps_renameM _ _).2 (ih hc.2.1)⟩, trivial, trivial⟩,
        trivial, trivial, trivial⟩
  | foldM _ l z _ ih =>
    simp only [liftC]; split_ifs with hq
    · simp only [Bool.and_eq_true] at hq
      exact ⟨exprOps_of_qFree hq.1 hc.1, exprOps_of_qFree hq.2 hc.2.1, ih hc.2.2⟩
    · exact ⟨exprOps_liftE hpost l hc.1, (compOps_renameM _ _).2 (exprOps_liftE hpost z hc.2.1),
        trivial, trivial, (compOps_renameM _ _).2 (ih hc.2.2)⟩

theorem redOps_liftRed {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    {P : O.Op → Prop} (hpost : TblPostOps P tbl)
    (R : CostedReduction O I G Cd rIn aIn aOut out)
    (hR : RedOps (fun o => (tbl o).isSome = true ∨ P o) R) :
    RedOps P (liftRed I Emb tbl stbl R) :=
  ⟨compOps_liftC hpost R.init hR.1, compOps_liftC hpost R.handle hR.2.1,
    compOps_liftC hpost R.finish hR.2.2⟩

theorem red2Ops_liftRed2 {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S} {P : O.Op → Prop} (hpost : TblPostOps P tbl)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (hR : Red2Ops (fun o => (tbl o).isSome = true ∨ P o) R) :
    Red2Ops P (liftRed2 I Emb tbl stbl R) :=
  ⟨compOps_liftC hpost R.init hR.1, compOps_liftC hpost R.handlePre hR.2.1,
    compOps_liftC hpost R.chDone hR.2.2.1, compOps_liftC hpost R.resume hR.2.2.2.1,
    compOps_liftC hpost R.handlePost hR.2.2.2.2.1, compOps_liftC hpost R.finish hR.2.2.2.2.2⟩

private theorem exprOps_all_of_untabled {P : O.Op → Prop} (hpure : ∀ o, tbl o = none → P o)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    ExprOps (fun o => (tbl o).isSome = true ∨ P o) e := by
  induction e with
  | op o _ ih => exact ⟨by cases h : tbl o <;> [exact Or.inr (hpure o h); exact Or.inl (by simp [h])], ih⟩
  | _ => simp_all [ExprOps]

private theorem compOps_all_of_untabled {P : O.Op → Prop} (hpure : ∀ o, tbl o = none → P o)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    CompOps (fun o => (tbl o).isSome = true ∨ P o) c := by
  induction c <;> simp only [CompOps] <;> simp_all [exprOps_all_of_untabled hpure]

theorem compOps_liftC_of_untabled {P : O.Op → Prop} (hpost : TblPostOps P tbl)
    (hpure : ∀ o, tbl o = none → P o) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    CompOps P (liftC I Emb tbl stbl c) :=
  compOps_liftC hpost c (compOps_all_of_untabled hpure c)

theorem redOps_liftRed_of_untabled {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S} {P : O.Op → Prop} (hpost : TblPostOps P tbl)
    (hpure : ∀ o, tbl o = none → P o) (R : CostedReduction O I G Cd rIn aIn aOut out) :
    RedOps P (liftRed I Emb tbl stbl R) :=
  ⟨compOps_liftC_of_untabled hpost hpure R.init, compOps_liftC_of_untabled hpost hpure R.handle,
    compOps_liftC_of_untabled hpost hpure R.finish⟩

theorem red2Ops_liftRed2_of_untabled {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S} {P : O.Op → Prop} (hpost : TblPostOps P tbl)
    (hpure : ∀ o, tbl o = none → P o)
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out) :
    Red2Ops P (liftRed2 I Emb tbl stbl R) :=
  ⟨compOps_liftC_of_untabled hpost hpure R.init, compOps_liftC_of_untabled hpost hpure R.handlePre,
    compOps_liftC_of_untabled hpost hpure R.chDone, compOps_liftC_of_untabled hpost hpure R.resume,
    compOps_liftC_of_untabled hpost hpure R.handlePost,
    compOps_liftC_of_untabled hpost hpure R.finish⟩

private theorem queriesIn_guardQ {ι₀ : Type} {T₀ : OracleSpec ι₀} {I₀ : Iface S T₀}
    {U : I₀.Tag → Prop} {Γ : List (Ty S)} {t : Ty S} {e : Expr O Γ t} {c : Comp O I₀ Γ t}
    (hc : QueriesIn U c) : QueriesIn U (guardQ tbl e c) := by
  unfold guardQ; split_ifs; trivial; exact hc

theorem queriesIn_liftE {U : (withOpQ I Emb tbl stbl).Tag → Prop}
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t)
    (he : ExprOps (fun o => ∀ (h : (tbl o).isSome = true), U (.inl ⟨o, h⟩)) e) :
    QueriesIn U (liftE I Emb tbl stbl e) := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | op o _ iha =>
    simp only [liftE]; split_ifs with h
    · exact ⟨iha he.2, he.1 h, trivial⟩
    · exact queriesIn_guardQ ⟨iha he.2, trivial⟩
  | letE _ _ iha ihb => exact queriesIn_guardQ ⟨iha he.1, ihb he.2⟩
  | ite _ _ _ ihc iha ihb | caseOpt _ _ _ ihc iha ihb | caseSum _ _ _ ihc iha ihb =>
    exact queriesIn_guardQ ⟨ihc he.1, (queriesIn_renameM _ _).2 (iha he.2.1),
      (queriesIn_renameM _ _).2 (ihb he.2.2)⟩
  | findB _ _ _ ihl ihp | anyB _ _ _ ihl ihp | mapB _ _ _ ihl ihp =>
    exact queriesIn_guardQ ⟨ihl he.1, (queriesIn_renameM _ _).2 (ihp he.2)⟩
  | foldrB _ _ _ _ ihl ihz ihf =>
    exact queriesIn_guardQ ⟨ihl he.1, trivial, (queriesIn_renameM _ _).2 (ihz he.2.1),
      (queriesIn_renameM _ _).2 (ihf he.2.2)⟩
  | tset _ _ _ ihm ihi iha =>
    exact queriesIn_guardQ ⟨ihm he.1, (queriesIn_renameM _ _).2 (ihi he.2.1),
      (queriesIn_renameM _ _).2 (iha he.2.2), trivial⟩
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih => exact queriesIn_guardQ ⟨ih he, trivial⟩
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb | appendL _ _ _ iha ihb
  | tget _ _ iha ihb =>
    exact queriesIn_guardQ ⟨iha he.1, (queriesIn_renameM _ _).2 (ihb he.2), trivial⟩

theorem queriesIn_liftC {U : (withOpQ I Emb tbl stbl).Tag → Prop}
    (hsmp : ∀ s (h : (stbl s).isSome = true), U (.inr (.inl ⟨s, h⟩)))
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t)
    (ho : CompOps (fun o => ∀ (h : (tbl o).isSome = true), U (.inl ⟨o, h⟩)) c)
    (hq : QueriesIn (fun g => U (.inr (.inr g))) c) :
    QueriesIn U (liftC I Emb tbl stbl c) := by
  induction c with
  | ret e => exact queriesIn_liftE e ho
  | bind _ _ ihc ihk => exact ⟨ihc ho.1 hq.1, ihk ho.2 hq.2⟩
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
    simp only [liftC]; split_ifs
    · exact ⟨ihc ho.2.1 hq.1, ihd ho.2.2 hq.2⟩
    · exact ⟨queriesIn_liftE b ho.1, (queriesIn_renameM _ _).2 (ihc ho.2.1 hq.1),
        (queriesIn_renameM _ _).2 (ihd ho.2.2 hq.2)⟩
  | sample s e =>
    simp only [liftC]; split
    · exact ite_prop_of (QueriesIn U) _ _ (fun _ => hsmp s ‹_›)
        (fun _ => ⟨queriesIn_liftE e ho, hsmp s ‹_›⟩)
    · exact ite_prop_of (QueriesIn U) _ _ (fun _ => trivial)
        (fun _ => ⟨queriesIn_liftE e ho, trivial⟩)
  | query _ e =>
    simp only [liftC]
    exact ite_prop_of (QueriesIn U) _ _ (fun _ => hq) (fun _ => ⟨queriesIn_liftE e ho, hq⟩)
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
    simp only [liftC]; split_ifs
    · exact ih ho.2 hq
    · exact ⟨queriesIn_liftE e ho.1, (queriesIn_renameM _ _).2 (ih ho.2 hq)⟩
  | consumeFirstM _ l _ mk ih =>
    simp only [liftC]; split_ifs
    · exact ih ho.2.1 hq
    · exact ⟨queriesIn_liftE l ho.1,
        ⟨(queriesIn_renameM _ _).2 (queriesIn_liftE mk ho.2.2), trivial⟩,
        ⟨trivial, (queriesIn_renameM _ _).2 (ih ho.2.1 hq)⟩, trivial⟩
  | foldM _ l z _ ih =>
    simp only [liftC]; split_ifs
    · exact ih ho.2.2 hq
    · exact ⟨queriesIn_liftE l ho.1, (queriesIn_renameM _ _).2 (queriesIn_liftE z ho.2.1),
        (queriesIn_renameM _ _).2 (ih ho.2.2 hq)⟩

theorem redQueriesIn_liftRed {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut out : Ty S} {U : (withOpQ I Emb tbl stbl).Tag → Prop}
    (hsmp : ∀ s (h : (stbl s).isSome = true), U (.inr (.inl ⟨s, h⟩)))
    (R : CostedReduction O I G Cd rIn aIn aOut out)
    (ho : RedOps (fun o => ∀ (h : (tbl o).isSome = true), U (.inl ⟨o, h⟩)) R)
    (hq : RedQueriesIn (fun g => U (.inr (.inr g))) R) :
    RedQueriesIn U (liftRed I Emb tbl stbl R) :=
  ⟨queriesIn_liftC hsmp R.init ho.1 hq.init, queriesIn_liftC hsmp R.handle ho.2.1 hq.handle,
    queriesIn_liftC hsmp R.finish ho.2.2 hq.finish⟩

theorem redQueriesIn2_liftRed2 {κ : Type} {G : OracleSpec κ} {Cd : GameCodec S G}
    {rIn aIn aOut ch rIn2 out : Ty S} {U : (withOpQ I Emb tbl stbl).Tag → Prop}
    (hsmp : ∀ s (h : (stbl s).isSome = true), U (.inr (.inl ⟨s, h⟩)))
    (R : TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out)
    (ho : Red2Ops (fun o => ∀ (h : (tbl o).isSome = true), U (.inl ⟨o, h⟩)) R)
    (hq : RedQueriesIn2 (fun g => U (.inr (.inr g))) R) :
    RedQueriesIn2 U (liftRed2 I Emb tbl stbl R) :=
  ⟨queriesIn_liftC hsmp R.init ho.1 hq.init, queriesIn_liftC hsmp R.handlePre ho.2.1 hq.handlePre,
    queriesIn_liftC hsmp R.chDone ho.2.2.1 hq.chDone,
    queriesIn_liftC hsmp R.resume ho.2.2.2.1 hq.resume,
    queriesIn_liftC hsmp R.handlePost ho.2.2.2.2.1 hq.handlePost,
    queriesIn_liftC hsmp R.finish ho.2.2.2.2.2 hq.finish⟩

end Lift

end Computational.Proofs.WordRAM.Compile.LiftOpsOn
