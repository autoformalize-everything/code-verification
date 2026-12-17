/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Auto.AbsDomain -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Auto.Analyzer -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.DynSites -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits

/-!
# Path-Sensitive Upgraded Abstract Interpreter & Checking Combinators (`Compile/AutoAbsInt/RefinedAnalyzer`)

Untrusted, proof-only, `std3`-axiom-clean extension on top of `Compile/Auto/AbsDomain` and
`Compile/Auto/Analyzer`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.AutoAbsInt.RefinedAnalyzer

open OracleComp OracleSpec
open _root_.MainSecurity (Fits)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (AbsEnv AbsVal BaseAbs BoolAbs NatAbs
  OptTag SumTag)
open Computational.Proofs.WordRAM.Compile.Auto.Analyzer (AutoExprOK AutoOK AutoOKAcc IfAbsHooks
  OpAbsHooks analyzeExpr analyzeExpr_sound autoOKAcc_ret autoOK_of_acc)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp wireEval)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)

/-! ## §1. Path Projections & Path-Sensitive `.lt` Refinement -/

section PathRefinement

variable {S : Sig} {O : Ops S} {enc : (b : S.Base) → S.den b → List Bool} {B : BaseAbs S enc}

inductive PathProj : Ty S → Ty S → Type where
  | here {t : Ty S} : PathProj t t
  | fst {a b u : Ty S} : PathProj a u → PathProj (.prod a b) u
  | snd {a b u : Ty S} : PathProj b u → PathProj (.prod a b) u

@[expose] def PathProj.eval : {t u : Ty S} → PathProj t u → t.denote → u.denote
  | _, _, .here, x => x
  | _, _, .fst p, x => p.eval x.1
  | _, _, .snd p, x => p.eval x.2

@[expose] def PathProj.compFst : {t a b : Ty S} → PathProj t (.prod a b) → PathProj t a
  | _, _, _, .here => .fst .here
  | _, _, _, .fst p => .fst (PathProj.compFst p)
  | _, _, _, .snd p => .snd (PathProj.compFst p)

@[expose] def PathProj.compSnd : {t a b : Ty S} → PathProj t (.prod a b) → PathProj t b
  | _, _, _, .here => .snd .here
  | _, _, _, .fst p => .fst (PathProj.compSnd p)
  | _, _, _, .snd p => .snd (PathProj.compSnd p)

@[expose] def AbsVal.refineNatLt (B : BaseAbs S enc) :
    {t : Ty S} → PathProj t .nat → AbsVal B t → Nat → AbsVal B t
  | .nat, .here, a, k => ⟨min a.cap (k - 1), a.short⟩
  | .prod _ _, .fst p, (a, b), k => (AbsVal.refineNatLt B p a k, b)
  | .prod _ _, .snd p, (a, b), k => (a, AbsVal.refineNatLt B p b k)

theorem AbsVal.sat_refineNatLt (B : BaseAbs S enc) (w : Nat) :
    ∀ {t : Ty S} (p : PathProj t .nat) (a : AbsVal B t) (k : Nat) (x : t.denote),
      AbsVal.Sat B w t a x → p.eval x < k →
      AbsVal.Sat B w t (AbsVal.refineNatLt B p a k) x
  | .nat, .here, _, _, _, hsat, hlt => Nat.le_min.2 ⟨hsat, Nat.le_sub_one_of_lt hlt⟩
  | .prod _ _, .fst p, (a, _), k, (x, _), hsat, hlt =>
      ⟨AbsVal.sat_refineNatLt B w p a k x hsat.1 hlt, hsat.2⟩
  | .prod _ _, .snd p, (_, b), k, (_, y), hsat, hlt =>
      ⟨hsat.1, AbsVal.sat_refineNatLt B w p b k y hsat.2 hlt⟩

@[expose] def AbsEnv.refineNatLt (B : BaseAbs S enc) :
    {Γ : List (Ty S)} → {t : Ty S} → AbsEnv B Γ → Var Γ t → PathProj t .nat → Nat → AbsEnv B Γ
  | _ :: _, _, .cons a ε, .zero, p, k => .cons (AbsVal.refineNatLt B p a k) ε
  | _ :: _, _, .cons a ε, .succ v, p, k => .cons a (AbsEnv.refineNatLt B ε v p k)

theorem AbsEnv.sat_refineNatLt (B : BaseAbs S enc) (w : Nat) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (ε : AbsEnv B Γ) (v : Var Γ t) (p : PathProj t .nat)
      (k : Nat) (ρ : Env Γ),
      AbsEnv.Sat B w ε ρ → p.eval (ρ.get v) < k →
      AbsEnv.Sat B w (AbsEnv.refineNatLt B ε v p k) ρ
  | _ :: _, _, .cons a _, .zero, p, k, .cons x _, hsat, hlt =>
      ⟨AbsVal.sat_refineNatLt B w p a k x hsat.1 hlt, hsat.2⟩
  | _ :: _, _, .cons _ ε, .succ v, p, k, .cons _ ρ, hsat, hlt =>
      ⟨hsat.1, AbsEnv.sat_refineNatLt B w ε v p k ρ hsat.2 hlt⟩

@[expose] def extractPathVar {Γ : List (Ty S)} :
    {t : Ty S} → Expr O Γ t → Option (Σ a : Ty S, Var Γ a × PathProj a t)
  | _, .var v => some ⟨_, v, .here⟩
  | _, .fst e => (extractPathVar e).map fun ⟨a, v, p⟩ => ⟨a, v, PathProj.compFst p⟩
  | _, .snd e => (extractPathVar e).map fun ⟨a, v, p⟩ => ⟨a, v, PathProj.compSnd p⟩
  | _, _ => none

private theorem compFst_eval :
    ∀ {t a b : Ty S} (p : PathProj t (.prod a b)) (x : t.denote),
      (PathProj.compFst p).eval x = (p.eval x).1
  | _, _, _, .here, _ => rfl
  | _, _, _, .fst p, x => compFst_eval p x.1
  | _, _, _, .snd p, x => compFst_eval p x.2

private theorem compSnd_eval :
    ∀ {t a b : Ty S} (p : PathProj t (.prod a b)) (x : t.denote),
      (PathProj.compSnd p).eval x = (p.eval x).2
  | _, _, _, .here, _ => rfl
  | _, _, _, .fst p, x => compSnd_eval p x.1
  | _, _, _, .snd p, x => compSnd_eval p x.2

theorem extractPathVar_eval {Γ : List (Ty S)} :
    ∀ {t : Ty S} (e : Expr O Γ t) {a : Ty S} {v : Var Γ a} {p : PathProj a t},
      extractPathVar e = some ⟨a, v, p⟩ → ∀ ρ : Env Γ, e.eval ρ = p.eval (ρ.get v) := by
  intro t e; induction e with
  | var _ => intro _ _ _ h _; cases h; rfl
  | fst e ih =>
      intro a v p h ρ; dsimp only [extractPathVar, Option.map] at h
      cases hsub : extractPathVar e with
      | none => rw [hsub] at h; cases h
      | some s =>
          rcases s with ⟨a', v', p'⟩; rw [hsub] at h; cases h
          dsimp only [Expr.eval]; rw [ih hsub ρ, compFst_eval]
  | snd e ih =>
      intro a v p h ρ; dsimp only [extractPathVar, Option.map] at h
      cases hsub : extractPathVar e with
      | none => rw [hsub] at h; cases h
      | some s =>
          rcases s with ⟨a', v', p'⟩; rw [hsub] at h; cases h
          dsimp only [Expr.eval]; rw [ih hsub ρ, compSnd_eval]
  | _ => intro _ _ _ h _; cases h

end PathRefinement

private theorem add_used_le {u u' w1 w1' w2 cap : Nat}
    (h1 : w1' ≤ w1) (h2 : u + w1 ≤ u') (h3 : u' + w2 ≤ cap) : u + (w1' + w2) ≤ cap := by omega

/-! ## §2. Checking Combinators & Core Computable Checker (`checkCompRefined`) -/

section CheckingAndComp

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {B : BaseAbs S enc}
  {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD O I}

theorem autoOKAcc_ite_acc {Γ t ε b c d bt U wb used used' cap}
    (hb : AutoExprOK w enc B W.f (Γ := Γ) ε b bt wb) (hused : used + wb ≤ used')
    (hc : AutoOKAcc w enc B A Q W (t := t) ε c U used' cap)
    (hd : AutoOKAcc w enc B A Q W ε d U used' cap) :
    AutoOKAcc w enc B A Q W ε (.ite b c d) U used cap := fun ρ hF hρ => by
  obtain ⟨fb, _, hwb⟩ := hb ρ hF hρ
  cases hbv : b.eval ρ with
  | true =>
      obtain ⟨fc, sc, qc, hwc⟩ := hc ρ hF hρ
      exact ⟨⟨fb, by rw [hbv]; exact fc⟩,
        fun y hy => by dsimp only [wireEval] at hy; rw [hbv] at hy; exact sc y hy,
        by dsimp only [compQFit]; rw [hbv]; exact qc,
        by dsimp only [dynX]; rw [hbv]; simp only [↓reduceIte]; exact add_used_le hwb hused hwc⟩
  | false =>
      obtain ⟨fd, sd, qd, hwd⟩ := hd ρ hF hρ
      exact ⟨⟨fb, by rw [hbv]; exact fd⟩,
        fun y hy => by dsimp only [wireEval] at hy; rw [hbv] at hy; exact sd y hy,
        by dsimp only [compQFit]; rw [hbv]; exact qd,
        by dsimp only [dynX]; rw [hbv]; simp only [Bool.false_eq_true, ↓reduceIte]
           exact add_used_le hwb hused hwd⟩

theorem autoOKAcc_caseOpt_acc {Γ a t ε e n s tg ae U we used used' cap}
    (he : AutoExprOK w enc B W.f (Γ := Γ) (t := .opt a) ε e (tg, ae) we)
    (hused : used + we ≤ used') (hn : AutoOKAcc w enc B A Q W (t := t) ε n U used' cap)
    (hs : AutoOKAcc w enc B A Q W (.cons ae ε) s U used' cap) :
    AutoOKAcc w enc B A Q W ε (.caseOpt e n s) U used cap := fun ρ hF hρ => by
  obtain ⟨fe, se, hwe⟩ := he ρ hF hρ; have hve := exprFitsW_val w enc e ρ hF fe
  cases hx : e.eval ρ with
  | none =>
      obtain ⟨fn, sn, qn, hwn⟩ := hn ρ hF hρ
      exact ⟨⟨fe, by rw [hx]; exact fn⟩,
        fun y hy => by dsimp only [wireEval] at hy; rw [hx] at hy; exact sn y hy,
        by dsimp only [compQFit]; rw [hx]; exact qn,
        by dsimp only [dynX]; rw [hx]; dsimp only [Option.elim]; exact add_used_le hwe hused hwn⟩
  | some v =>
      rw [hx] at se hve
      have hsae : AbsVal.Sat B w a ae v := by cases tg <;> simp [AbsVal.Sat] at se <;> exact se
      obtain ⟨fs, ss, qs, hws⟩ := hs (.cons v ρ) ⟨hve, hF⟩ ⟨hsae, hρ⟩
      exact ⟨⟨fe, by rw [hx]; exact fs⟩,
        fun y hy => by dsimp only [wireEval] at hy; rw [hx] at hy; exact ss y hy,
        by dsimp only [compQFit]; rw [hx]; exact qs,
        by dsimp only [dynX]; rw [hx]; dsimp only [Option.elim]; exact add_used_le hwe hused hws⟩

theorem autoOKAcc_caseSum_acc {Γ a b t ε e l r tg al ar U we used used' cap}
    (he : AutoExprOK w enc B W.f (Γ := Γ) (t := .sum a b) ε e (tg, al, ar) we)
    (hused : used + we ≤ used') (hl : AutoOKAcc w enc B A Q W (t := t) (.cons al ε) l U used' cap)
    (hr : AutoOKAcc w enc B A Q W (.cons ar ε) r U used' cap) :
    AutoOKAcc w enc B A Q W ε (.caseSum e l r) U used cap := fun ρ hF hρ => by
  obtain ⟨fe, se, hwe⟩ := he ρ hF hρ; have hve := exprFitsW_val w enc e ρ hF fe
  cases hx : e.eval ρ with
  | inl x =>
      rw [hx] at se hve
      have hsal : AbsVal.Sat B w a al x := by cases tg <;> simp [AbsVal.Sat] at se <;> exact se
      obtain ⟨fl, sl, ql, hwl⟩ := hl (.cons x ρ) ⟨hve, hF⟩ ⟨hsal, hρ⟩
      exact ⟨⟨fe, by rw [hx]; exact fl⟩,
        fun y hy => by dsimp only [wireEval] at hy; rw [hx] at hy; exact sl y hy,
        by dsimp only [compQFit]; rw [hx]; exact ql,
        by dsimp only [dynX]; rw [hx]; dsimp only [Sum.elim]; exact add_used_le hwe hused hwl⟩
  | inr y =>
      rw [hx] at se hve
      have hsar : AbsVal.Sat B w b ar y := by cases tg <;> simp [AbsVal.Sat] at se <;> exact se
      obtain ⟨fr, sr, qr, hwr⟩ := hr (.cons y ρ) ⟨hve, hF⟩ ⟨hsar, hρ⟩
      exact ⟨⟨fe, by rw [hx]; exact fr⟩,
        fun z hz => by dsimp only [wireEval] at hz; rw [hx] at hz; exact sr z hz,
        by dsimp only [compQFit]; rw [hx]; exact qr,
        by dsimp only [dynX]; rw [hx]; dsimp only [Sum.elim]; exact add_used_le hwe hused hwr⟩

@[expose] def checkCompRefined (w : Nat) (H : OpAbsHooks O B) (_G : IfAbsHooks I B) :
    {Γ : List (Ty S)} → {t : Ty S} → AbsEnv B Γ → Comp O I Γ t →
    AbsVal B t → Nat → Nat → Prop
  | _, t, ε, .ret e, U, used, cap =>
      let re := analyzeExpr w H ε e; re.2.2 ∧ AbsVal.Le B t re.1 U ∧ used + re.2.1 ≤ cap
  | _, _, _, _, _, _, _ => False

theorem checkCompRefined_sound {H : OpAbsHooks O B} {G : IfAbsHooks I B}
    (hH : H.Sound w W.f) (_hQ : G.QuerySound w A Q W.q) (_hS : G.SmpSound w W.s) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (ε : AbsEnv B Γ) (c : Comp O I Γ t)
      (U : AbsVal B t) (used cap : Nat),
      checkCompRefined w H G ε c U used cap → AutoOKAcc w enc B A Q W ε c U used cap
  | _, _, ε, .ret e, _, _, _, h =>
      autoOKAcc_ret (analyzeExpr_sound w W.f H hH e ε h.1) h.2.1 h.2.2
  | _, _, _, .query _ _, _, _, _, h | _, _, _, .sample _ _, _, _, _, h
  | _, _, _, .bind _ _, _, _, _, h | _, _, _, .ite _ _ _, _, _, _, h
  | _, _, _, .caseOpt _ _ _, _, _, _, h | _, _, _, .caseSum _ _ _, _, _, _, h
  | _, _, _, .iter _ _ _, _, _, _, h | _, _, _, .findM _ _ _, _, _, _, h
  | _, _, _, .anyM _ _ _, _, _, _, h | _, _, _, .mapM _ _ _, _, _, _, h
  | _, _, _, .consumeFirstM _ _ _ _, _, _, _, h | _, _, _, .foldM _ _ _ _, _, _, _, h =>
      False.elim h

theorem autoOK_of_checkCompRefined {H : OpAbsHooks O B} {G : IfAbsHooks I B}
    (hH : H.Sound w W.f) (hQ : G.QuerySound w A Q W.q) (hS : G.SmpSound w W.s)
    {Γ : List (Ty S)} {t : Ty S} (ε : AbsEnv B Γ) (c : Comp O I Γ t) (U : AbsVal B t) (cap : Nat)
    (h : checkCompRefined w H G ε c U 0 cap) : AutoOK w enc B A Q W ε c U cap :=
  autoOK_of_acc (checkCompRefined_sound hH hQ hS ε c U 0 cap h)

end CheckingAndComp

/-! ## §4. Width-Free / State-Unconstrained Computable Dynamic-Work Analyzer (`checkDynRefined`) -/

section DynWorkAnalyzer

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  {enc : (b : S.Base) → S.den b → List Bool} {B : BaseAbs S enc}

abbrev OptAbsVal (B : BaseAbs S enc) (t : Ty S) : Type := Option (AbsVal B t)

@[expose] def OptAbsVal.Sat (B : BaseAbs S enc) (w : Nat) (t : Ty S) :
    OptAbsVal B t → t.denote → Prop
  | none, _ => True
  | some a, x => AbsVal.Sat B w t a x

inductive OptAbsEnv (B : BaseAbs S enc) : List (Ty S) → Type where
  | nil : OptAbsEnv B []
  | cons {t : Ty S} {Γ : List (Ty S)} : OptAbsVal B t → OptAbsEnv B Γ → OptAbsEnv B (t :: Γ)

@[expose] def OptAbsEnv.get (B : BaseAbs S enc) :
    {Γ : List (Ty S)} → {t : Ty S} → OptAbsEnv B Γ → Var Γ t → OptAbsVal B t
  | _ :: _, _, .cons a _, .zero => a
  | _ :: _, _, .cons _ ε, .succ v => OptAbsEnv.get B ε v

@[expose] def OptAbsEnv.Sat (B : BaseAbs S enc) (w : Nat) :
    {Γ : List (Ty S)} → OptAbsEnv B Γ → Env Γ → Prop
  | [], .nil, .nil => True
  | _ :: _, .cons a ε, .cons x ρ => OptAbsVal.Sat B w _ a x ∧ OptAbsEnv.Sat B w ε ρ

theorem OptAbsEnv.sat_get (B : BaseAbs S enc) (w : Nat) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (ε : OptAbsEnv B Γ) (ρ : Env Γ) (v : Var Γ t),
      OptAbsEnv.Sat B w ε ρ → OptAbsVal.Sat B w t (OptAbsEnv.get B ε v) (ρ.get v)
  | _ :: _, _, .cons _ _, .cons _ _, .zero, h => h.1
  | _ :: _, _, .cons _ ε, .cons _ ρ, .succ v, h => OptAbsEnv.sat_get B w ε ρ v h.2

@[expose] def analyzeDynExpr :
    {Γ : List (Ty S)} → {t : Ty S} → OptAbsEnv B Γ → Expr O Γ t → OptAbsVal B t × Nat × Prop
  | _, _, ε, .var v => (OptAbsEnv.get B ε v, 0, True)
  | _, _, _, .unit => (some (), 0, True)
  | _, _, _, .bool b => (some (BoolAbs.ofBool b), 0, True)
  | _, _, _, .nat n => (some ⟨n, false⟩, 0, True)
  | _, _, _, .none => (some (.none, AbsVal.bot B _), 0, True)
  | _, _, _, .nil => (some (0, AbsVal.bot B _), 0, True)
  | _, _, ε, .some e => let r := analyzeDynExpr ε e; (r.1.map (.some, ·), r.2.1, r.2.2)
  | _, _, ε, .pair a b =>
      let ra := analyzeDynExpr ε a; let rb := analyzeDynExpr ε b
      (match ra.1, rb.1 with | some x, some y => some (x, y) | _, _ => none,
       ra.2.1 + rb.2.1, ra.2.2 ∧ rb.2.2)
  | _, _, ε, .fst e => let r := analyzeDynExpr ε e; (r.1.map Prod.fst, r.2.1, r.2.2)
  | _, _, ε, .snd e => let r := analyzeDynExpr ε e; (r.1.map Prod.snd, r.2.1, r.2.2)
  | _, _, ε, .inl e =>
      let r := analyzeDynExpr ε e; (r.1.map fun a => (.inl, a, AbsVal.bot B _), r.2.1, r.2.2)
  | _, _, ε, .inr e =>
      let r := analyzeDynExpr ε e; (r.1.map fun b => (.inr, AbsVal.bot B _, b), r.2.1, r.2.2)
  | _, _, ε, .not e => let r := analyzeDynExpr ε e; (r.1.map BoolAbs.not, r.2.1, r.2.2)
  | _, _, ε, .and a b =>
      let ra := analyzeDynExpr ε a; let rb := analyzeDynExpr ε b
      (match ra.1, rb.1 with | some x, some y => some (BoolAbs.and x y) | _, _ => none,
       ra.2.1 + rb.2.1, ra.2.2 ∧ rb.2.2)
  | _, _, ε, .letE x b =>
      let rx := analyzeDynExpr ε x; let rb := analyzeDynExpr (.cons rx.1 ε) b
      (rb.1, rx.2.1 + rb.2.1, rx.2.2 ∧ rb.2.2)
  | _, _, ε, .ite c a b =>
      let rc := analyzeDynExpr ε c; let ra := analyzeDynExpr ε a; let rb := analyzeDynExpr ε b
      (match rc.1 with | some .tt => ra.1 | some .ff => rb.1 | _ => none,
       rc.2.1 + max ra.2.1 rb.2.1, rc.2.2 ∧ ra.2.2 ∧ rb.2.2)
  | _, _, ε, .caseOpt e n s =>
      let re := analyzeDynExpr ε e
      match re.1 with
      | some (.bot, _) => (none, re.2.1, re.2.2)
      | some (.none, _) => let rn := analyzeDynExpr ε n; (rn.1, re.2.1 + rn.2.1, re.2.2 ∧ rn.2.2)
      | some (.some, ae) =>
          let rs := analyzeDynExpr (.cons (some ae) ε) s; (rs.1, re.2.1 + rs.2.1, re.2.2 ∧ rs.2.2)
      | some (.any, ae) =>
          let rn := analyzeDynExpr ε n; let rs := analyzeDynExpr (.cons (some ae) ε) s
          (none, re.2.1 + max rn.2.1 rs.2.1, re.2.2 ∧ rn.2.2 ∧ rs.2.2)
      | none =>
          let rn := analyzeDynExpr ε n; let rs := analyzeDynExpr (.cons none ε) s
          (none, re.2.1 + max rn.2.1 rs.2.1, re.2.2 ∧ rn.2.2 ∧ rs.2.2)
  | _, _, ε, .caseSum e l r =>
      let re := analyzeDynExpr ε e
      match re.1 with
      | some (.bot, _, _) => (none, re.2.1, re.2.2)
      | some (.inl, al, _) =>
          let rl := analyzeDynExpr (.cons (some al) ε) l; (rl.1, re.2.1 + rl.2.1, re.2.2 ∧ rl.2.2)
      | some (.inr, _, ar) =>
          let rr := analyzeDynExpr (.cons (some ar) ε) r; (rr.1, re.2.1 + rr.2.1, re.2.2 ∧ rr.2.2)
      | some (.any, al, ar) =>
          let rl := analyzeDynExpr (.cons (some al) ε) l
          let rr := analyzeDynExpr (.cons (some ar) ε) r
          (none, re.2.1 + max rl.2.1 rr.2.1, re.2.2 ∧ rl.2.2 ∧ rr.2.2)
      | none =>
          let rl := analyzeDynExpr (.cons none ε) l; let rr := analyzeDynExpr (.cons none ε) r
          (none, re.2.1 + max rl.2.1 rr.2.1, re.2.2 ∧ rl.2.2 ∧ rr.2.2)
  | _, _, _, _ => (none, 0, False)

private theorem optMap_sat {w : Nat} {t u : Ty S} {f : AbsVal B t → AbsVal B u}
    {o : OptAbsVal B t} {x : t.denote} {y : u.denote}
    (h : OptAbsVal.Sat B w t o x) (hf : ∀ a, AbsVal.Sat B w t a x → AbsVal.Sat B w u (f a) y) :
    OptAbsVal.Sat B w u (o.map f) y := by
  cases o with | none => trivial | some a => exact hf a h

theorem analyzeDynExpr_sound (w : Nat) (opW : (o : O.Op) → (O.dom o).denote → Nat) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (ε : OptAbsEnv B Γ),
      (analyzeDynExpr (B := B) ε e).2.2 →
      ∀ ρ : Env Γ, OptAbsEnv.Sat B w ε ρ →
        OptAbsVal.Sat B w t (analyzeDynExpr (B := B) ε e).1 (e.eval ρ) ∧
        exprWork opW e ρ ≤ (analyzeDynExpr (B := B) ε e).2.1 := by
  intro Γ t e; induction e with
  | var v => intro ε _ ρ hρ; exact ⟨OptAbsEnv.sat_get B w ε ρ v hρ, Nat.le_refl 0⟩
  | unit => intro _ _ _ _; exact ⟨trivial, Nat.le_refl 0⟩
  | bool b => intro _ _ _ _; exact ⟨BoolAbs.sat_ofBool b, Nat.le_refl 0⟩
  | nat n => intro _ _ _ _; exact ⟨Nat.le_refl n, Nat.le_refl 0⟩
  | none => intro _ _ _ _; exact ⟨trivial, Nat.le_refl 0⟩
  | nil => intro _ _ _ _; exact ⟨⟨Nat.le_refl 0, fun _ h => nomatch h⟩, Nat.le_refl 0⟩
  | some e ih =>
      intro ε hok ρ hρ; obtain ⟨se, we⟩ := ih ε hok ρ hρ
      exact ⟨optMap_sat se (fun _ h => h), we⟩
  | fst e ih =>
      intro ε hok ρ hρ; obtain ⟨se, we⟩ := ih ε hok ρ hρ
      exact ⟨optMap_sat se (fun _ h => h.1), we⟩
  | snd e ih =>
      intro ε hok ρ hρ; obtain ⟨se, we⟩ := ih ε hok ρ hρ
      exact ⟨optMap_sat se (fun _ h => h.2), we⟩
  | inl e ih =>
      intro ε hok ρ hρ; obtain ⟨se, we⟩ := ih ε hok ρ hρ
      exact ⟨optMap_sat se (fun _ h => h), we⟩
  | inr e ih =>
      intro ε hok ρ hρ; obtain ⟨se, we⟩ := ih ε hok ρ hρ
      exact ⟨optMap_sat se (fun _ h => h), we⟩
  | not e ih =>
      intro ε hok ρ hρ; obtain ⟨se, we⟩ := ih ε hok ρ hρ
      exact ⟨optMap_sat se (fun _ h => BoolAbs.sat_not h), we⟩
  | pair a b iha ihb =>
      intro ε hok ρ hρ; obtain ⟨sa, wa⟩ := iha ε hok.1 ρ hρ; obtain ⟨sb, wb⟩ := ihb ε hok.2 ρ hρ
      refine ⟨?_, Nat.add_le_add wa wb⟩; dsimp only [analyzeDynExpr]
      cases h1 : (analyzeDynExpr (B := B) ε a).1 with
      | none => trivial
      | some av =>
          cases h2 : (analyzeDynExpr (B := B) ε b).1 with
          | none => trivial
          | some bv => rw [h1] at sa; rw [h2] at sb; exact ⟨sa, sb⟩
  | and a b iha ihb =>
      intro ε hok ρ hρ; obtain ⟨sa, wa⟩ := iha ε hok.1 ρ hρ; obtain ⟨sb, wb⟩ := ihb ε hok.2 ρ hρ
      refine ⟨?_, Nat.add_le_add wa wb⟩; dsimp only [analyzeDynExpr]
      cases h1 : (analyzeDynExpr (B := B) ε a).1 with
      | none => trivial
      | some av =>
          cases h2 : (analyzeDynExpr (B := B) ε b).1 with
          | none => trivial
          | some bv => rw [h1] at sa; rw [h2] at sb; exact BoolAbs.sat_and sa sb
  | letE x b ihx ihb =>
      intro ε hok ρ hρ; obtain ⟨sx, wx⟩ := ihx ε hok.1 ρ hρ
      obtain ⟨sb, wb⟩ := ihb (.cons _ ε) hok.2 (.cons (x.eval ρ) ρ) ⟨sx, hρ⟩
      exact ⟨sb, Nat.add_le_add wx wb⟩
  | ite c a b ihc iha ihb =>
      intro ε hok ρ hρ; obtain ⟨sc, wc⟩ := ihc ε hok.1 ρ hρ
      obtain ⟨sa, wa⟩ := iha ε hok.2.1 ρ hρ; obtain ⟨sb, wb⟩ := ihb ε hok.2.2 ρ hρ
      refine ⟨?_, Nat.add_le_add wc (max_le_max wa wb)⟩
      dsimp only [analyzeDynExpr]
      cases hc : (analyzeDynExpr (B := B) ε c).1 with
      | none => trivial
      | some bc =>
          rw [hc] at sc; cases bc with
          | tt => have hct : c.eval ρ = true := sc; dsimp only [Expr.eval]; rw [hct]; simp only [↓reduceIte]; exact sa
          | ff => have hcf : c.eval ρ = false := sc; dsimp only [Expr.eval]; rw [hcf]; simp only [Bool.false_eq_true, ↓reduceIte]; exact sb
          | _ => trivial
  | caseOpt e n s ihe ihn ihs =>
      intro ε hok ρ hρ; dsimp only [analyzeDynExpr] at hok ⊢
      generalize hre : analyzeDynExpr (B := B) ε e = re at hok ⊢
      have hse : re.2.2 → OptAbsVal.Sat B w _ re.1 (e.eval ρ) ∧ exprWork opW e ρ ≤ re.2.1 := fun hs => by
        rw [← hre]; exact ihe ε (by rw [hre]; exact hs) ρ hρ
      rcases re with ⟨v?, we, seP⟩
      cases v? with
      | none =>
          obtain ⟨_, hwe⟩ := hse hok.1; refine ⟨trivial, ?_⟩; dsimp only [exprWork]
          cases hx : e.eval ρ with
          | none => exact Nat.add_le_add hwe ((ihn ε hok.2.1 ρ hρ).2.trans (Nat.le_max_left _ _))
          | some x => exact Nat.add_le_add hwe ((ihs (.cons none ε) hok.2.2 (.cons x ρ) ⟨trivial, hρ⟩).2.trans (Nat.le_max_right _ _))
      | some av =>
          rcases av with ⟨tg, ae⟩; cases tg with
          | bot => obtain ⟨se, _⟩ := hse hok; cases hx : e.eval ρ <;> rw [hx] at se <;> exact False.elim se
          | none =>
              obtain ⟨se, hwe⟩ := hse hok.1; obtain ⟨sn, hwn⟩ := ihn ε hok.2 ρ hρ
              cases hx : e.eval ρ with
              | some _ => rw [hx] at se; exact False.elim se
              | none => exact ⟨by dsimp only [Expr.eval]; rw [hx]; exact sn, by dsimp only [exprWork]; rw [hx]; exact Nat.add_le_add hwe hwn⟩
          | some =>
              obtain ⟨se, hwe⟩ := hse hok.1
              cases hx : e.eval ρ with
              | none => rw [hx] at se; exact False.elim se
              | some x =>
                  rw [hx] at se; obtain ⟨ss, hws⟩ := ihs (.cons (some ae) ε) hok.2 (.cons x ρ) ⟨se, hρ⟩
                  exact ⟨by dsimp only [Expr.eval]; rw [hx]; exact ss, by dsimp only [exprWork]; rw [hx]; exact Nat.add_le_add hwe hws⟩
          | any =>
              obtain ⟨se, hwe⟩ := hse hok.1; refine ⟨trivial, ?_⟩; dsimp only [exprWork]
              cases hx : e.eval ρ with
              | none => exact Nat.add_le_add hwe ((ihn ε hok.2.1 ρ hρ).2.trans (Nat.le_max_left _ _))
              | some x =>
                  rw [hx] at se
                  exact Nat.add_le_add hwe ((ihs (.cons (some ae) ε) hok.2.2 (.cons x ρ) ⟨se, hρ⟩).2.trans (Nat.le_max_right _ _))
  | caseSum e l r ihe ihl ihr =>
      intro ε hok ρ hρ; dsimp only [analyzeDynExpr] at hok ⊢
      generalize hre : analyzeDynExpr (B := B) ε e = re at hok ⊢
      have hse : re.2.2 → OptAbsVal.Sat B w _ re.1 (e.eval ρ) ∧ exprWork opW e ρ ≤ re.2.1 := fun hs => by
        rw [← hre]; exact ihe ε (by rw [hre]; exact hs) ρ hρ
      rcases re with ⟨v?, we, seP⟩
      cases v? with
      | none =>
          obtain ⟨_, hwe⟩ := hse hok.1; refine ⟨trivial, ?_⟩; dsimp only [exprWork]
          cases hx : e.eval ρ with
          | inl x => exact Nat.add_le_add hwe ((ihl (.cons none ε) hok.2.1 (.cons x ρ) ⟨trivial, hρ⟩).2.trans (Nat.le_max_left _ _))
          | inr y => exact Nat.add_le_add hwe ((ihr (.cons none ε) hok.2.2 (.cons y ρ) ⟨trivial, hρ⟩).2.trans (Nat.le_max_right _ _))
      | some av =>
          rcases av with ⟨tg, al, ar⟩; cases tg with
          | bot => obtain ⟨se, _⟩ := hse hok; cases hx : e.eval ρ <;> rw [hx] at se <;> exact False.elim se
          | inl =>
              obtain ⟨se, hwe⟩ := hse hok.1
              cases hx : e.eval ρ with
              | inr _ => rw [hx] at se; exact False.elim se
              | inl x =>
                  rw [hx] at se; obtain ⟨sl, hwl⟩ := ihl (.cons (some al) ε) hok.2 (.cons x ρ) ⟨se, hρ⟩
                  exact ⟨by dsimp only [Expr.eval]; rw [hx]; exact sl, by dsimp only [exprWork]; rw [hx]; exact Nat.add_le_add hwe hwl⟩
          | inr =>
              obtain ⟨se, hwe⟩ := hse hok.1
              cases hx : e.eval ρ with
              | inl _ => rw [hx] at se; exact False.elim se
              | inr y =>
                  rw [hx] at se; obtain ⟨sr, hwr⟩ := ihr (.cons (some ar) ε) hok.2 (.cons y ρ) ⟨se, hρ⟩
                  exact ⟨by dsimp only [Expr.eval]; rw [hx]; exact sr, by dsimp only [exprWork]; rw [hx]; exact Nat.add_le_add hwe hwr⟩
          | any =>
              obtain ⟨se, hwe⟩ := hse hok.1; refine ⟨trivial, ?_⟩; dsimp only [exprWork]
              cases hx : e.eval ρ with
              | inl x =>
                  rw [hx] at se
                  exact Nat.add_le_add hwe ((ihl (.cons (some al) ε) hok.2.1 (.cons x ρ) ⟨se, hρ⟩).2.trans (Nat.le_max_left _ _))
              | inr y =>
                  rw [hx] at se
                  exact Nat.add_le_add hwe ((ihr (.cons (some ar) ε) hok.2.2 (.cons y ρ) ⟨se, hρ⟩).2.trans (Nat.le_max_right _ _))
  | _ => intro _ hok _ _; exact False.elim hok

@[expose] def checkDynRefined (G : IfAbsHooks I B) :
    {Γ : List (Ty S)} → {t : Ty S} → OptAbsEnv B Γ → Comp O I Γ t → Nat → Nat → Prop
  | _, _, ε, .ret e, used, cap =>
      let re := analyzeDynExpr (B := B) ε e; re.2.2 ∧ used + re.2.1 ≤ cap
  | _, _, ε, .query g e, used, cap =>
      let re := analyzeDynExpr (B := B) ε e
      match re.1 with
      | some a => re.2.2 ∧ G.qDomCond g a ∧ used + (re.2.1 + G.qWork g a) ≤ cap
      | none => False
  | _, _, ε, .bind c k, used, cap =>
      match c with
      | .ret e =>
          let re := analyzeDynExpr (B := B) ε e
          re.2.2 ∧ checkDynRefined G (.cons re.1 ε) k (used + re.2.1) cap
      | .query g e =>
          let re := analyzeDynExpr (B := B) ε e
          match re.1 with
          | some a =>
              let used' := used + (re.2.1 + G.qWork g a)
              re.2.2 ∧ G.qDomCond g a ∧ used' ≤ cap ∧ checkDynRefined G (.cons none ε) k used' cap
          | none => False
      | _ => False
  | _, _, ε, .ite b c d, used, cap =>
      let rb := analyzeDynExpr (B := B) ε b
      match rb.1 with
      | some BoolAbs.bot => rb.2.2
      | some BoolAbs.tt => rb.2.2 ∧ checkDynRefined G ε c (used + rb.2.1) cap
      | some BoolAbs.ff => rb.2.2 ∧ checkDynRefined G ε d (used + rb.2.1) cap
      | _ => rb.2.2 ∧
          checkDynRefined G ε c (used + rb.2.1) cap ∧ checkDynRefined G ε d (used + rb.2.1) cap
  | _, _, ε, .caseOpt e n s, used, cap =>
      let re := analyzeDynExpr (B := B) ε e
      match re.1 with
      | some (.bot, _) => re.2.2
      | some (.none, _) => re.2.2 ∧ checkDynRefined G ε n (used + re.2.1) cap
      | some (.some, ae) => re.2.2 ∧ checkDynRefined G (.cons (some ae) ε) s (used + re.2.1) cap
      | some (.any, ae) => re.2.2 ∧
          checkDynRefined G ε n (used + re.2.1) cap ∧
          checkDynRefined G (.cons (some ae) ε) s (used + re.2.1) cap
      | none => re.2.2 ∧
          checkDynRefined G ε n (used + re.2.1) cap ∧
          checkDynRefined G (.cons none ε) s (used + re.2.1) cap
  | _, _, ε, .caseSum e l r, used, cap =>
      let re := analyzeDynExpr (B := B) ε e
      match re.1 with
      | some (.bot, _, _) => re.2.2
      | some (.inl, al, _) => re.2.2 ∧ checkDynRefined G (.cons (some al) ε) l (used + re.2.1) cap
      | some (.inr, _, ar) => re.2.2 ∧ checkDynRefined G (.cons (some ar) ε) r (used + re.2.1) cap
      | some (.any, al, ar) => re.2.2 ∧
          checkDynRefined G (.cons (some al) ε) l (used + re.2.1) cap ∧
          checkDynRefined G (.cons (some ar) ε) r (used + re.2.1) cap
      | none => re.2.2 ∧
          checkDynRefined G (.cons none ε) l (used + re.2.1) cap ∧
          checkDynRefined G (.cons none ε) r (used + re.2.1) cap
  | _, _, _, _, _, _ => False

theorem checkDynRefined_sound (w : Nat) {G : IfAbsHooks I B}
    {A : AnsPred I} {W : SiteD O I}
    (hQ : ∀ g a x, AbsVal.Sat B w (I.dom g) a x → G.qDomCond g a → W.q g x ≤ G.qWork g a) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (ε : OptAbsEnv B Γ) (c : Comp O I Γ t) (used cap : Nat),
      checkDynRefined (B := B) G ε c used cap →
      ∀ ρ : Env Γ, OptAbsEnv.Sat B w ε ρ → used + dynX A W c ρ ≤ cap
  | _, _, ε, .ret e, used, cap, h, ρ, hρ =>
      Nat.le_trans (Nat.add_le_add_left (analyzeDynExpr_sound w W.f e ε h.1 ρ hρ).2 used) h.2
  | _, _, ε, .query g e, used, cap, h, ρ, hρ => by
      dsimp only [checkDynRefined] at h; generalize hre : analyzeDynExpr (B := B) ε e = re at h
      have hse : re.2.2 → OptAbsVal.Sat B w _ re.1 (e.eval ρ) ∧ exprWork W.f e ρ ≤ re.2.1 := fun hs => by
        rw [← hre]; exact analyzeDynExpr_sound w W.f e ε (by rw [hre]; exact hs) ρ hρ
      rcases re with ⟨v?, we, seP⟩; cases v? with
      | none => exact False.elim h
      | some a =>
          obtain ⟨sa, hwe⟩ := hse h.1
          exact Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add hwe (hQ g a _ sa h.2.1)) used) h.2.2
  | _, _, ε, .bind c k, used, cap, h, ρ, hρ => by
      have ihk := fun ε' u' hk ρ' hρ' =>
        checkDynRefined_sound w (A := A) (W := W) hQ ε' k u' cap hk ρ' hρ'
      cases c with
      | ret e =>
          obtain ⟨se, hwe⟩ := analyzeDynExpr_sound w W.f e ε h.1 ρ hρ
          have hk := ihk _ _ h.2 (.cons (e.eval ρ) ρ) ⟨se, hρ⟩
          have hsup : sSup ((fun x => dynX A W k (.cons x ρ)) '' gsupp I A (pure (e.eval ρ))) ≤
              dynX A W k (.cons (e.eval ρ) ρ) :=
            csSup_le' (by rintro _ ⟨x, hx, rfl⟩; cases mem_gsupp_pure hx; exact Nat.le_refl _)
          dsimp only [dynX, wireEval]; exact add_used_le hwe (Nat.le_refl _) (by omega)
      | query g e =>
          dsimp only [checkDynRefined] at h; generalize hre : analyzeDynExpr (B := B) ε e = re at h
          have hse : re.2.2 → OptAbsVal.Sat B w _ re.1 (e.eval ρ) ∧ exprWork W.f e ρ ≤ re.2.1 := fun hs => by
            rw [← hre]; exact analyzeDynExpr_sound w W.f e ε (by rw [hre]; exact hs) ρ hρ
          rcases re with ⟨v?, we, seP⟩; cases v? with
          | none => exact False.elim h
          | some a =>
              obtain ⟨sa, hwe⟩ := hse h.1; have hwq := hQ g a (e.eval ρ) sa h.2.1
              have hused' : used + (we + G.qWork g a) ≤ cap := h.2.2.1
              have hsup : sSup ((fun x => dynX A W k (.cons x ρ)) '' gsupp I A (wireEval (.query g e) ρ)) ≤
                  cap - (used + (we + G.qWork g a)) :=
                csSup_le' (by rintro _ ⟨x, _, rfl⟩
                              exact Nat.le_sub_of_add_le' (ihk (.cons none ε) _ h.2.2.2 (.cons x ρ) ⟨trivial, hρ⟩))
              dsimp only [dynX]; dsimp only at hwe; omega
      | _ => exact False.elim h
  | _, _, ε, .ite b c d, used, cap, h, ρ, hρ => by
      dsimp only [checkDynRefined] at h; generalize hrb : analyzeDynExpr (B := B) ε b = rb at h
      have hsb : rb.2.2 → OptAbsVal.Sat B w _ rb.1 (b.eval ρ) ∧ exprWork W.f b ρ ≤ rb.2.1 := fun hs => by
        rw [← hrb]; exact analyzeDynExpr_sound w W.f b ε (by rw [hrb]; exact hs) ρ hρ
      have ihc := fun u' hc => checkDynRefined_sound w (A := A) (W := W) hQ ε c u' cap hc ρ hρ
      have ihd := fun u' hd => checkDynRefined_sound w (A := A) (W := W) hQ ε d u' cap hd ρ hρ
      rcases rb with ⟨v?, wb, sbP⟩
      have hboth : wb ≥ exprWork W.f b ρ →
          checkDynRefined G ε c (used + wb) cap → checkDynRefined G ε d (used + wb) cap →
          used + dynX A W (.ite b c d) ρ ≤ cap := fun hwb hc hd => by
        dsimp only [dynX]; cases hbv : b.eval ρ
        · simp only [Bool.false_eq_true, ↓reduceIte]; exact add_used_le hwb (Nat.le_refl _) (ihd _ hd)
        · simp only [↓reduceIte]; exact add_used_le hwb (Nat.le_refl _) (ihc _ hc)
      cases v? with
      | none => exact hboth (hsb h.1).2 h.2.1 h.2.2
      | some bt =>
          cases bt with
          | bot => exact False.elim (hsb h).1
          | tt =>
              obtain ⟨sb, hwb⟩ := hsb h.1; have hbt : b.eval ρ = true := sb
              dsimp only [dynX]; rw [hbt]; simp only [↓reduceIte]
              exact add_used_le hwb (Nat.le_refl _) (ihc _ h.2)
          | ff =>
              obtain ⟨sb, hwb⟩ := hsb h.1; have hbf : b.eval ρ = false := sb
              dsimp only [dynX]; rw [hbf]; simp only [Bool.false_eq_true, ↓reduceIte]
              exact add_used_le hwb (Nat.le_refl _) (ihd _ h.2)
          | top => exact hboth (hsb h.1).2 h.2.1 h.2.2
  | _, _, ε, .caseOpt e n s, used, cap, h, ρ, hρ => by
      dsimp only [checkDynRefined] at h; generalize hre : analyzeDynExpr (B := B) ε e = re at h
      have hse : re.2.2 → OptAbsVal.Sat B w _ re.1 (e.eval ρ) ∧ exprWork W.f e ρ ≤ re.2.1 := fun hs => by
        rw [← hre]; exact analyzeDynExpr_sound w W.f e ε (by rw [hre]; exact hs) ρ hρ
      have ihn := fun u' hn => checkDynRefined_sound w (A := A) (W := W) hQ ε n u' cap hn ρ hρ
      have ihs := fun ae' u' hs x hx =>
        checkDynRefined_sound w (A := A) (W := W) hQ (.cons ae' ε) s u' cap hs (.cons x ρ) ⟨hx, hρ⟩
      rcases re with ⟨v?, we, seP⟩; cases v? with
      | none =>
          obtain ⟨_, hwe⟩ := hse h.1; dsimp only [dynX]
          cases hx : e.eval ρ with
          | none => exact add_used_le hwe (Nat.le_refl _) (ihn _ h.2.1)
          | some x => exact add_used_le hwe (Nat.le_refl _) (ihs none _ h.2.2 x trivial)
      | some av =>
          rcases av with ⟨tg, ae⟩; cases tg with
          | bot => obtain ⟨se, _⟩ := hse h; cases hx : e.eval ρ <;> rw [hx] at se <;> exact False.elim se
          | none =>
              obtain ⟨se, hwe⟩ := hse h.1; cases hx : e.eval ρ with
              | some _ => rw [hx] at se; exact False.elim se
              | none => dsimp only [dynX]; rw [hx]; exact add_used_le hwe (Nat.le_refl _) (ihn _ h.2)
          | some =>
              obtain ⟨se, hwe⟩ := hse h.1; cases hx : e.eval ρ with
              | none => rw [hx] at se; exact False.elim se
              | some x => rw [hx] at se; dsimp only [dynX]; rw [hx]; exact add_used_le hwe (Nat.le_refl _) (ihs (some ae) _ h.2 x se)
          | any =>
              obtain ⟨se, hwe⟩ := hse h.1; dsimp only [dynX]
              cases hx : e.eval ρ with
              | none => exact add_used_le hwe (Nat.le_refl _) (ihn _ h.2.1)
              | some x => rw [hx] at se; exact add_used_le hwe (Nat.le_refl _) (ihs (some ae) _ h.2.2 x se)
  | _, _, ε, .caseSum e l r, used, cap, h, ρ, hρ => by
      dsimp only [checkDynRefined] at h; generalize hre : analyzeDynExpr (B := B) ε e = re at h
      have hse : re.2.2 → OptAbsVal.Sat B w _ re.1 (e.eval ρ) ∧ exprWork W.f e ρ ≤ re.2.1 := fun hs => by
        rw [← hre]; exact analyzeDynExpr_sound w W.f e ε (by rw [hre]; exact hs) ρ hρ
      have ihl := fun al' u' hl x hx =>
        checkDynRefined_sound w (A := A) (W := W) hQ (.cons al' ε) l u' cap hl (.cons x ρ) ⟨hx, hρ⟩
      have ihr := fun ar' u' hr y hy =>
        checkDynRefined_sound w (A := A) (W := W) hQ (.cons ar' ε) r u' cap hr (.cons y ρ) ⟨hy, hρ⟩
      rcases re with ⟨v?, we, seP⟩; cases v? with
      | none =>
          obtain ⟨_, hwe⟩ := hse h.1; dsimp only [dynX]
          cases hx : e.eval ρ with
          | inl x => exact add_used_le hwe (Nat.le_refl _) (ihl none _ h.2.1 x trivial)
          | inr y => exact add_used_le hwe (Nat.le_refl _) (ihr none _ h.2.2 y trivial)
      | some av =>
          rcases av with ⟨tg, al, ar⟩; cases tg with
          | bot => obtain ⟨se, _⟩ := hse h; cases hx : e.eval ρ <;> rw [hx] at se <;> exact False.elim se
          | inl =>
              obtain ⟨se, hwe⟩ := hse h.1; cases hx : e.eval ρ with
              | inr _ => rw [hx] at se; exact False.elim se
              | inl x => rw [hx] at se; dsimp only [dynX]; rw [hx]; exact add_used_le hwe (Nat.le_refl _) (ihl (some al) _ h.2 x se)
          | inr =>
              obtain ⟨se, hwe⟩ := hse h.1; cases hx : e.eval ρ with
              | inl _ => rw [hx] at se; exact False.elim se
              | inr y => rw [hx] at se; dsimp only [dynX]; rw [hx]; exact add_used_le hwe (Nat.le_refl _) (ihr (some ar) _ h.2 y se)
          | any =>
              obtain ⟨se, hwe⟩ := hse h.1; dsimp only [dynX]
              cases hx : e.eval ρ with
              | inl x => rw [hx] at se; exact add_used_le hwe (Nat.le_refl _) (ihl (some al) _ h.2.1 x se)
              | inr y => rw [hx] at se; exact add_used_le hwe (Nat.le_refl _) (ihr (some ar) _ h.2.2 y se)
  | _, _, _, .sample _ _, _, _, h, _, _ | _, _, _, .iter _ _ _, _, _, h, _, _
  | _, _, _, .findM _ _ _, _, _, h, _, _ | _, _, _, .anyM _ _ _, _, _, h, _, _
  | _, _, _, .mapM _ _ _, _, _, h, _, _ | _, _, _, .consumeFirstM _ _ _ _, _, _, h, _, _
  | _, _, _, .foldM _ _ _ _, _, _, h, _, _ => False.elim h

theorem autoDyn_of_checkDynRefined (w : Nat) {G : IfAbsHooks I B}
    {A : AnsPred I} {W : SiteD O I}
    (hQ : ∀ g a x, AbsVal.Sat B w (I.dom g) a x → G.qDomCond g a → W.q g x ≤ G.qWork g a)
    {Γ : List (Ty S)} {t : Ty S} (ε : OptAbsEnv B Γ) (c : Comp O I Γ t) (cap : Nat)
    (h : checkDynRefined (B := B) G ε c 0 cap) (ρ : Env Γ) (hρ : OptAbsEnv.Sat B w ε ρ) :
    dynX A W c ρ ≤ cap := by
  have := checkDynRefined_sound w (A := A) (W := W) hQ ε c 0 cap h ρ hρ
  rwa [Nat.zero_add] at this

end DynWorkAnalyzer

end Computational.Proofs.WordRAM.Compile.AutoAbsInt.RefinedAnalyzer
