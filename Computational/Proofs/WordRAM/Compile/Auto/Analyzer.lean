/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`AbsVal`/`AbsEnv`/`BaseAbs` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.Auto.AbsDomain
-- proof-setup: allow-public-import (`WireQDom`/`compQFit` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.CanonQueries
-- proof-setup: allow-public-import (`SiteD`/`dynX` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.GsuppFits

/-!
# Unified Single-Pass Reduction-DSL Static Analyzer (`Compile/Auto/Analyzer`)

Untrusted, proof-only, `std3`-axiom-clean, generic over any signature `S`, operator table `O`,
interface `I`, base-sort abstract domain `B : BaseAbs S enc`, answer predicate `A`, query-domain
predicate `Q`, and run-local work weights `W : SiteD O I`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.Auto.Analyzer

open OracleComp OracleSpec
open _root_.MainSecurity (Fits)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (AbsEnv AbsVal BaseAbs BoolAbs
  envFitsW_of_sat)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  wireEval)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)

/-! ## §1. Unified Semantic Certificates (`AutoExprOK`, `AutoOK`, `AutoOKAcc`) -/

section Certs

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (B : BaseAbs S enc)

@[expose] def AutoExprOK (opW : (o : O.Op) → (O.dom o).denote → Nat)
    {Γ : List (Ty S)} {t : Ty S} (ε : AbsEnv B Γ) (e : Expr O Γ t)
    (U : AbsVal B t) (workCap : Nat) : Prop :=
  ∀ ρ : Env Γ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ →
    exprFitsW w enc e ρ ∧ AbsVal.Sat B w t U (e.eval ρ) ∧ exprWork opW e ρ ≤ workCap

@[expose] def AutoOK (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (W : SiteD O I)
    {Γ : List (Ty S)} {t : Ty S} (ε : AbsEnv B Γ) (c : Comp O I Γ t)
    (U : AbsVal B t) (workCap : Nat) : Prop :=
  ∀ ρ : Env Γ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ →
    compFitsW w enc A c ρ ∧
    (∀ y ∈ gsupp I A (wireEval c ρ), AbsVal.Sat B w t U y) ∧
    compQFit A Q c ρ ∧ dynX A W c ρ ≤ workCap

@[expose] def AutoOKAcc (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (W : SiteD O I)
    {Γ : List (Ty S)} {t : Ty S} (ε : AbsEnv B Γ) (c : Comp O I Γ t)
    (U : AbsVal B t) (used cap : Nat) : Prop :=
  ∀ ρ : Env Γ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ →
    compFitsW w enc A c ρ ∧ (∀ y ∈ gsupp I A (wireEval c ρ), AbsVal.Sat B w t U y) ∧
    compQFit A Q c ρ ∧ used + dynX A W c ρ ≤ cap

variable {w enc B} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD O I}
  {opW : (o : O.Op) → (O.dom o).denote → Nat}

theorem AutoOK.of_envCaps {Γ t ε c U workCap}
    (h : AutoOK w enc B A Q W (Γ := Γ) (t := t) ε c U workCap)
    (hCap : AbsEnv.Caps B w ε) (ρ : Env Γ) (hρ : AbsEnv.Sat B w ε ρ) :
    compFitsW w enc A c ρ ∧ (∀ y ∈ gsupp I A (wireEval c ρ), AbsVal.Sat B w t U y) ∧
    compQFit A Q c ρ ∧ dynX A W c ρ ≤ workCap :=
  h ρ (envFitsW_of_sat B w ε ρ hCap hρ) hρ

theorem AutoOK.toCompFitsW {Γ t ε c U workCap}
    (h : AutoOK w enc B A Q W (Γ := Γ) (t := t) ε c U workCap) {ρ : Env Γ}
    (hF : EnvFitsW w enc ρ) (hρ : AbsEnv.Sat B w ε ρ) : compFitsW w enc A c ρ :=
  (h ρ hF hρ).1

theorem AutoOK.toGsuppSat {Γ t ε c U workCap}
    (h : AutoOK w enc B A Q W (Γ := Γ) (t := t) ε c U workCap) {ρ : Env Γ}
    (hF : EnvFitsW w enc ρ) (hρ : AbsEnv.Sat B w ε ρ) :
    ∀ y ∈ gsupp I A (wireEval c ρ), AbsVal.Sat B w t U y :=
  (h ρ hF hρ).2.1

theorem AutoOK.toDynXLe {Γ t ε c U workCap}
    (h : AutoOK w enc B A Q W (Γ := Γ) (t := t) ε c U workCap) {ρ : Env Γ}
    (hF : EnvFitsW w enc ρ) (hρ : AbsEnv.Sat B w ε ρ) : dynX A W c ρ ≤ workCap :=
  (h ρ hF hρ).2.2.2

theorem autoExpr_var_zero {Γ t a ε} :
    AutoExprOK w enc B opW (.cons a ε) (.var .zero : Expr O (t :: Γ) t) a 0
  | .cons _ _, _, hρ => ⟨trivial, hρ.1, Nat.le_refl 0⟩

theorem autoExpr_fst {Γ t u ε p aa ab wp}
    (hp : AutoExprOK w enc B opW (Γ := Γ) (t := .prod t u) ε p (aa, ab) wp) :
    AutoExprOK w enc B opW ε (.fst p) aa wp := fun ρ hF hρ =>
  let ⟨fp, sp, hwp⟩ := hp ρ hF hρ; ⟨fp, sp.1, hwp⟩

theorem autoOK_of_acc {Γ t ε c U cap}
    (h : AutoOKAcc w enc B A Q W (Γ := Γ) (t := t) ε c U 0 cap) :
    AutoOK w enc B A Q W ε c U cap := fun ρ hF hρ =>
  let ⟨fc, sc, qc, wc⟩ := h ρ hF hρ; ⟨fc, sc, qc, by omega⟩

theorem autoOKAcc_ret {Γ t ε e Ue U we used cap}
    (he : AutoExprOK w enc B W.f (Γ := Γ) (t := t) ε e Ue we)
    (hle : AbsVal.Le B t Ue U) (hw : used + we ≤ cap) :
    AutoOKAcc w enc B A Q W ε (.ret e : Comp O I Γ t) U used cap := fun ρ hF hρ => by
  obtain ⟨fe, se, hwe⟩ := he ρ hF hρ
  refine ⟨fe, fun y hy => ?_, trivial, by dsimp only [dynX]; omega⟩
  dsimp only [wireEval] at hy; cases mem_gsupp_pure hy; exact AbsVal.sat_mono B w t Ue U _ hle se

end Certs

/-! ## §2. Operator & Interface Abstract Hooks + Core Expression Checker (`analyzeExpr`) -/

section HooksAndAnalyzer

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  {enc : (b : S.Base) → S.den b → List Bool} {B : BaseAbs S enc}

structure OpAbsHooks (O : Ops S) (B : BaseAbs S enc) where
  opVal : (o : O.Op) → AbsVal B (O.dom o) → AbsVal B (O.cod o)
  opIo : (o : O.Op) → AbsVal B (O.dom o) → Nat
  opWork : (o : O.Op) → AbsVal B (O.dom o) → Nat
  opCond : (o : O.Op) → AbsVal B (O.dom o) → Prop := fun _ _ => True

@[expose] def OpAbsHooks.Sound (w : Nat) (opW : (o : O.Op) → (O.dom o).denote → Nat)
    (H : OpAbsHooks O B) : Prop :=
  ∀ (o : O.Op) (a : AbsVal B (O.dom o)) (x : (O.dom o).denote),
    ValFitsW w enc (O.dom o) x → AbsVal.Sat B w (O.dom o) a x → H.opCond o a →
    AbsVal.Sat B w (O.cod o) (H.opVal o a) (O.eval o x) ∧
    O.ioW o x ≤ H.opIo o a ∧ opW o x ≤ H.opWork o a

structure IfAbsHooks (I : Iface S T) (B : BaseAbs S enc) where
  smpVal : (s : I.smp.Samp) → AbsVal B (I.smp.sDom s) → AbsVal B (I.smp.sTy s)
  smpWork : (s : I.smp.Samp) → AbsVal B (I.smp.sDom s) → Nat
  smpCond : (s : I.smp.Samp) → AbsVal B (I.smp.sDom s) → Prop := fun _ _ => True
  ansVal : (g : I.Tag) → AbsVal B (I.dom g) → AbsVal B (I.cod g)
  qDomCond : (g : I.Tag) → AbsVal B (I.dom g) → Prop := fun _ _ => True
  qWork : (g : I.Tag) → AbsVal B (I.dom g) → Nat

@[expose] def IfAbsHooks.SmpSound (w : Nat) (smpW : (s : I.smp.Samp) → (I.smp.sDom s).denote → Nat)
    (G : IfAbsHooks I B) : Prop :=
  ∀ (s : I.smp.Samp) (a : AbsVal B (I.smp.sDom s)) (x : (I.smp.sDom s).denote),
    ValFitsW w enc (I.smp.sDom s) x → AbsVal.Sat B w (I.smp.sDom s) a x → G.smpCond s a →
    (∀ y ∈ support (I.smp.samp s x), AbsVal.Sat B w (I.smp.sTy s) (G.smpVal s a) y) ∧
    smpW s x ≤ G.smpWork s a

@[expose] def IfAbsHooks.QuerySound (w : Nat) (A : AnsPred I)
    (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (qW : (g : I.Tag) → (I.dom g).denote → Nat)
    (G : IfAbsHooks I B) : Prop :=
  ∀ (g : I.Tag) (a : AbsVal B (I.dom g)) (x : (I.dom g).denote),
    ValFitsW w enc (I.dom g) x → AbsVal.Sat B w (I.dom g) a x → G.qDomCond g a →
    Q g x ∧ qW g x ≤ G.qWork g a ∧ ∀ y, A g x y → AbsVal.Sat B w (I.cod g) (G.ansVal g a) y

@[expose] def analyzeExpr (w : Nat) (H : OpAbsHooks O B) :
    {Γ : List (Ty S)} → {t : Ty S} → AbsEnv B Γ → Expr O Γ t → AbsVal B t × Nat × Prop
  | _, _, ε, .var v => (AbsEnv.get B ε v, 0, True)
  | _, _, _, .unit => ((), 0, True)
  | _, _, _, .bool b => (BoolAbs.ofBool b, 0, True)
  | _, _, _, .nat n => (⟨n, false⟩, 0, Fits w n)
  | _, _, _, .none => ((.none, AbsVal.bot B _), 0, True)
  | _, _, _, .nil => ((0, AbsVal.bot B _), 0, True)
  | _, _, ε, .pair a b =>
      let ra := analyzeExpr w H ε a; let rb := analyzeExpr w H ε b
      ((ra.1, rb.1), ra.2.1 + rb.2.1, ra.2.2 ∧ rb.2.2)
  | _, _, ε, .tconst (t := t) a =>
      let ra := analyzeExpr (t := t) w H ε a; (ra.1, ra.2.1, ra.2.2)
  | _, t, _, _ => (AbsVal.bot B t, 0, False)

theorem analyzeExpr_sound (w : Nat) (opW : (o : O.Op) → (O.dom o).denote → Nat)
    (H : OpAbsHooks O B) (_hH : H.Sound w opW) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ε : AbsEnv B Γ),
      (analyzeExpr w H ε e).2.2 →
      AutoExprOK w enc B opW ε e (analyzeExpr w H ε e).1 (analyzeExpr w H ε e).2.1
  | _, _, .var v, ε, _ => fun ρ _ hρ => ⟨trivial, AbsEnv.sat_get B w ε ρ v hρ, Nat.le_refl 0⟩
  | _, _, .unit, _, _ => fun _ _ _ => ⟨trivial, trivial, Nat.le_refl 0⟩
  | _, _, .bool b, _, _ => fun _ _ _ => ⟨trivial, BoolAbs.sat_ofBool b, Nat.le_refl 0⟩
  | _, _, .nat n, _, hn => fun _ _ _ => ⟨hn, Nat.le_refl n, Nat.le_refl 0⟩
  | _, _, .none, _, _ => fun _ _ _ => ⟨trivial, trivial, Nat.le_refl 0⟩
  | _, _, .nil, _, _ => fun _ _ _ => ⟨trivial, ⟨Nat.le_refl 0, fun _ h => nomatch h⟩, Nat.le_refl 0⟩
  | _, _, .pair a b, ε, h => fun ρ hF hρ =>
      let ⟨fa, sa, wa⟩ := analyzeExpr_sound w opW H _hH a ε h.1 ρ hF hρ
      let ⟨fb, sb, wb⟩ := analyzeExpr_sound w opW H _hH b ε h.2 ρ hF hρ
      ⟨⟨fa, fb⟩, ⟨sa, sb⟩, Nat.add_le_add wa wb⟩
  | _, _, .tconst (t := t) a, ε, ha => fun ρ hF hρ =>
      let ⟨fa, sa, wa⟩ := analyzeExpr_sound w opW H _hH (t := t) a ε ha ρ hF hρ
      ⟨fa, fun _ _ => sa, wa⟩
  | _, _, .add _ _, _, h | _, _, .sub _ _, _, h | _, _, .mulK _ _, _, h | _, _, .divK _ _, _, h
  | _, _, .modK _ _, _, h | _, _, .lt _ _, _, h | _, _, .eqN _ _, _, h | _, _, .not _, _, h
  | _, _, .and _ _, _, h | _, _, .ite _ _ _, _, h | _, _, .fst _, _, h | _, _, .snd _, _, h
  | _, _, .inl _, _, h | _, _, .inr _, _, h | _, _, .some _, _, h | _, _, .caseOpt _ _ _, _, h
  | _, _, .caseSum _ _ _, _, h | _, _, .letE _ _, _, h | _, _, .op _ _, _, h | _, _, .cons _ _, _, h
  | _, _, .len _, _, h | _, _, .take _ _, _, h | _, _, .appendL _ _ _, _, h | _, _, .findB _ _ _, _, h
  | _, _, .anyB _ _ _, _, h | _, _, .mapB _ _ _, _, h | _, _, .foldrB _ _ _ _, _, h
  | _, _, .tget _ _, _, h | _, _, .tset _ _ _, _, h => False.elim h

end HooksAndAnalyzer

end Computational.Proofs.WordRAM.Compile.Auto.Analyzer
