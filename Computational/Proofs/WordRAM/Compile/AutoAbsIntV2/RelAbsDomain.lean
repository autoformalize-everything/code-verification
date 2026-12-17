/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.Auto.AbsDomain -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Auto.AbsShape -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.AutoAbsInt.SessionEngine -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.Auto.Analyzer -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.AutoAbsInt.RefinedAnalyzer -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.NatRange -- proof-setup: allow-public-import
public import Computational.Proofs.WordRAM.Compile.ReSamp -- proof-setup: allow-public-import
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits

/-!
# Relational-Refinement Abstract Domain (`Compile/AutoAbsIntV2/RelAbsDomain`)

Untrusted, proof-only, `std3`-pure unification of `RefinedAnalyzer`, `AbsShape`/`ShapeOK`,
`NatRange.Shp`, and `CheckPostGen`/`ValLev` into a single relational abstract domain.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain

open OracleComp OracleSpec
open _root_.MainSecurity (Fits)
open _root_.ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var anyML consumeFirstML findML foldML
  iterM liftRen mapML)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork foldrX loopX)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (AbsEnv AbsVal BaseAbs BoolAbs NatAbs
  OptTag SumTag envFitsW_of_sat valFitsW_of_sat)
open Computational.Proofs.WordRAM.Compile.Auto.AbsShape (envTl)
open Computational.Proofs.WordRAM.Compile.Auto.Analyzer (AutoExprOK AutoOK AutoOKAcc IfAbsHooks
  OpAbsHooks)
open Computational.Proofs.WordRAM.Compile.AutoAbsInt.RefinedAnalyzer (PathProj extractPathVar
  extractPathVar_eval)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (compFitsW_val)
open Computational.Proofs.WordRAM.Compile.CompileSim (compQFit)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_coins_subset gsupp_consumeFirstML_mem
  gsupp_findML_mem gsupp_mapML_mem gsupp_query_inr_subset mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  opFitsK wireEval)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv Caps EnvSat Sat Shp)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC)
open Computational.Proofs.WordRAM.Compile.Spec (compFitsW)

/-! ## §1. Relational Refinement Certificates (`AutoExprOKRel`, `AutoOKRel`, `AutoOKRelAcc`) -/

section CoreCerts

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  (w : Nat) (enc : (b : S.Base) → S.den b → List Bool) (B : BaseAbs S enc)

@[expose] def AutoExprOKRel (opW : (o : O.Op) → (O.dom o).denote → Nat)
    {Γ : List (Ty S)} {t : Ty S} (ε : AbsEnv B Γ) (RelInv : Env Γ → Prop)
    (e : Expr O Γ t) (U : AbsVal B t) (Post : Env Γ → t.denote → Prop) (workCap : Nat) : Prop :=
  ∀ ρ : Env Γ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → RelInv ρ →
    exprFitsW w enc e ρ ∧ AbsVal.Sat B w t U (e.eval ρ) ∧
    Post ρ (e.eval ρ) ∧ exprWork opW e ρ ≤ workCap

@[expose] def AutoOKRel (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop) (W : SiteD O I)
    {Γ : List (Ty S)} {t : Ty S} (ε : AbsEnv B Γ) (RelInv : Env Γ → Prop)
    (c : Comp O I Γ t) (U : AbsVal B t) (Post : Env Γ → t.denote → Prop) (workCap : Nat) : Prop :=
  ∀ ρ : Env Γ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → RelInv ρ →
    compFitsW w enc A c ρ ∧
    (∀ y ∈ gsupp I A (wireEval c ρ), AbsVal.Sat B w t U y ∧ Post ρ y) ∧
    compQFit A Q c ρ ∧ dynX A W c ρ ≤ workCap

@[expose] def AutoOKRelAcc (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (W : SiteD O I) {Γ : List (Ty S)} {t : Ty S} (ε : AbsEnv B Γ) (RelInv : Env Γ → Prop)
    (c : Comp O I Γ t) (U : AbsVal B t) (Post : Env Γ → t.denote → Prop) (used cap : Nat) : Prop :=
  ∀ ρ : Env Γ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → RelInv ρ →
    compFitsW w enc A c ρ ∧
    (∀ y ∈ gsupp I A (wireEval c ρ), AbsVal.Sat B w t U y ∧ Post ρ y) ∧
    compQFit A Q c ρ ∧ used + dynX A W c ρ ≤ cap

variable {w enc B}

abbrev RelTrue {Γ : List (Ty S)} : Env Γ → Prop := fun _ => True
abbrev PostTrue {Γ : List (Ty S)} {t : Ty S} : Env Γ → t.denote → Prop := fun _ _ => True

section ExprCore
variable {opW : (o : O.Op) → (O.dom o).denote → Nat}

theorem autoExprOK_of_rel {Γ t ε e U Post wk}
    (h : AutoExprOKRel w enc B opW (Γ := Γ) (t := t) ε RelTrue e U Post wk) :
    AutoExprOK w enc B opW ε e U wk := fun ρ hF hρ =>
  let ⟨fe, se, _, we⟩ := h ρ hF hρ trivial; ⟨fe, se, we⟩

theorem autoExprOKRel_of_autoExprOK {Γ t ε R e U wk}
    (h : AutoExprOK w enc B opW (Γ := Γ) (t := t) ε e U wk) :
    AutoExprOKRel w enc B opW ε R e U PostTrue wk := fun ρ hF hρ _ =>
  let ⟨fe, se, we⟩ := h ρ hF hρ; ⟨fe, se, trivial, we⟩

theorem AutoExprOKRel.weaken {Γ t ε₁ ε₂ R₁ R₂ e U₁ U₂ P₁ P₂ w₁ w₂}
    (h : AutoExprOKRel w enc B opW (Γ := Γ) (t := t) ε₂ R₂ e U₁ P₁ w₁)
    (hEnv : AbsEnv.Le B ε₁ ε₂)
    (hR : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε₁ ρ → R₁ ρ → R₂ ρ)
    (hOut : AbsVal.Le B t U₁ U₂)
    (hP : ∀ ρ v, EnvFitsW w enc ρ → AbsEnv.Sat B w ε₁ ρ → R₁ ρ →
      AbsVal.Sat B w t U₁ v → P₁ ρ v → P₂ ρ v)
    (hw : w₁ ≤ w₂) :
    AutoExprOKRel w enc B opW ε₁ R₁ e U₂ P₂ w₂ := fun ρ hF hρ hR1 =>
  let ⟨fe, se, pe, we⟩ := h ρ hF (AbsEnv.sat_mono B w hEnv hρ) (hR ρ hF hρ hR1)
  ⟨fe, AbsVal.sat_mono B w t _ _ _ hOut se, hP ρ _ hF hρ hR1 se pe, Nat.le_trans we hw⟩

end ExprCore

section CompCore
variable {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD O I}

theorem autoOK_of_rel {Γ t ε c U Post wk}
    (h : AutoOKRel w enc B A Q W (Γ := Γ) (t := t) ε RelTrue c U Post wk) :
    AutoOK w enc B A Q W ε c U wk := fun ρ hF hρ =>
  let ⟨fc, sc, qc, wc⟩ := h ρ hF hρ trivial; ⟨fc, fun y hy => (sc y hy).1, qc, wc⟩

theorem autoOKAcc_of_rel {Γ t ε c U Post used cap}
    (h : AutoOKRelAcc w enc B A Q W (Γ := Γ) (t := t) ε RelTrue c U Post used cap) :
    AutoOKAcc w enc B A Q W ε c U used cap := fun ρ hF hρ =>
  let ⟨fc, sc, qc, wc⟩ := h ρ hF hρ trivial; ⟨fc, fun y hy => (sc y hy).1, qc, wc⟩

theorem autoOKRel_of_acc {Γ t ε R c U P cap}
    (h : AutoOKRelAcc w enc B A Q W (Γ := Γ) (t := t) ε R c U P 0 cap) :
    AutoOKRel w enc B A Q W ε R c U P cap := fun ρ hF hρ hR =>
  let ⟨fc, sc, qc, hwc⟩ := h ρ hF hρ hR
  ⟨fc, sc, qc, by rwa [Nat.zero_add] at hwc⟩

theorem autoOKRelAcc_of_autoOKRel {Γ t ε R c U₁ U₂ P₁ P₂ wc used cap}
    (h : AutoOKRel w enc B A Q W (Γ := Γ) (t := t) ε R c U₁ P₁ wc)
    (hle : AbsVal.Le B t U₁ U₂)
    (hP : ∀ ρ y, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      AbsVal.Sat B w t U₁ y → P₁ ρ y → P₂ ρ y)
    (hw : used + wc ≤ cap) :
    AutoOKRelAcc w enc B A Q W ε R c U₂ P₂ used cap := fun ρ hF hρ hR =>
  let ⟨fc, sc, qc, hwc⟩ := h ρ hF hρ hR
  ⟨fc, fun y hy => ⟨AbsVal.sat_mono B w t U₁ U₂ y hle (sc y hy).1,
      hP ρ y hF hρ hR (sc y hy).1 (sc y hy).2⟩,
    qc, Nat.le_trans (Nat.add_le_add_left hwc used) hw⟩

theorem autoOKRelAcc_of_autoOKAcc {Γ t ε R c U used cap}
    (h : AutoOKAcc w enc B A Q W (Γ := Γ) (t := t) ε c U used cap) :
    AutoOKRelAcc w enc B A Q W ε R c U PostTrue used cap := fun ρ hF hρ _ =>
  let ⟨fc, sc, qc, wc⟩ := h ρ hF hρ; ⟨fc, fun y hy => ⟨sc y hy, trivial⟩, qc, wc⟩

theorem autoOKRelAcc_of_autoOK {Γ t ε R c U wc used cap}
    (h : AutoOK w enc B A Q W (Γ := Γ) (t := t) ε c U wc) (hw : used + wc ≤ cap) :
    AutoOKRelAcc w enc B A Q W ε R c U PostTrue used cap := fun ρ hF hρ _ =>
  let ⟨fc, sc, qc, hwc⟩ := h ρ hF hρ
  ⟨fc, fun y hy => ⟨sc y hy, trivial⟩, qc, Nat.le_trans (Nat.add_le_add_left hwc used) hw⟩

theorem AutoOKRelAcc.weaken {Γ t ε₁ ε₂ R₁ R₂ c U₁ U₂ P₁ P₂ u₁ u₂ cap₁ cap₂}
    (h : AutoOKRelAcc w enc B A Q W (Γ := Γ) (t := t) ε₂ R₂ c U₁ P₁ u₂ cap₁)
    (hEnv : AbsEnv.Le B ε₁ ε₂)
    (hR : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε₁ ρ → R₁ ρ → R₂ ρ)
    (hOut : AbsVal.Le B t U₁ U₂)
    (hP : ∀ ρ y, EnvFitsW w enc ρ → AbsEnv.Sat B w ε₁ ρ → R₁ ρ →
      AbsVal.Sat B w t U₁ y → P₁ ρ y → P₂ ρ y)
    (hu : u₁ ≤ u₂) (hcap : cap₁ ≤ cap₂) :
    AutoOKRelAcc w enc B A Q W ε₁ R₁ c U₂ P₂ u₁ cap₂ := fun ρ hF hρ hR1 =>
  let ⟨fc, sc, qc, wc⟩ := h ρ hF (AbsEnv.sat_mono B w hEnv hρ) (hR ρ hF hρ hR1)
  ⟨fc, fun y hy => ⟨AbsVal.sat_mono B w t _ _ _ hOut (sc y hy).1,
      hP ρ y hF hρ hR1 (sc y hy).1 (sc y hy).2⟩, qc,
    Nat.le_trans (Nat.add_le_add_right hu _) (Nat.le_trans wc hcap)⟩

theorem AutoOKRel.toDynXLe {Γ t ε R c U P wk}
    (h : AutoOKRel w enc B A Q W (Γ := Γ) (t := t) ε R c U P wk) {ρ}
    (hF : EnvFitsW w enc ρ) (hρ : AbsEnv.Sat B w ε ρ) (hR : R ρ) :
    dynX A W c ρ ≤ wk := (h ρ hF hρ hR).2.2.2

end CompCore

end CoreCerts

/-! ## §2. Unified Base-Sort Domains (`shpBaseAbs`, `levBaseAbs`) & Relational Hooks -/

export AutoAbsInt.SessionEngine (shpBaseAbs absValOfShp absEnvOfAEnv
  sat_absValOfShp_of_natRange natRange_of_sat_absValOfShp)
export AutoAbsInt.SessionEngine (sat_absEnvOfAEnv_of_envSat
  exprFitsW_renameM exprWork_renameM wireEval_renameM)
export AutoAbsInt.SessionEngine (compFitsW_renameM dynX_renameM compQFit_renameM reSampC_renameM)

section UnifiedBaseDomains

variable {S : Sig} {enc : (b : S.Base) → S.den b → List Bool}

structure LevBaseDom where
  lev : Nat
  szCap : Nat
  encCap : Nat
  deriving DecidableEq, Repr

@[expose] def levBaseAbs (S : Sig) (enc : (b : S.Base) → S.den b → List Bool)
    (levPred : (b : S.Base) → Nat → S.den b → Prop)
    (hMono : ∀ b k₁ k₂ v, k₁ ≤ k₂ → levPred b k₁ v → levPred b k₂ v) : BaseAbs S enc where
  Dom := fun _ => LevBaseDom
  bot := fun _ => ⟨0, 0, 0⟩
  join := fun _ a b => ⟨max a.lev b.lev, max a.szCap b.szCap, max a.encCap b.encCap⟩
  sub := fun _ a b => ⟨a.lev - b.lev, a.szCap - b.szCap, a.encCap - b.encCap⟩
  addMul := fun _ a n d =>
    ⟨a.lev + n * d.lev, a.szCap + n * d.szCap, a.encCap + n * d.encCap⟩
  Le := fun _ a b => a.lev ≤ b.lev ∧ a.szCap ≤ b.szCap ∧ a.encCap ≤ b.encCap
  encCap := fun _ a => a.encCap
  Sat := fun b a v => levPred b a.lev v ∧ S.sz b v ≤ a.szCap ∧ (enc b v).length ≤ a.encCap
  le_refl := fun _ _ => ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  le_trans := fun _ _ _ _ h1 h2 =>
    ⟨Nat.le_trans h1.1 h2.1, Nat.le_trans h1.2.1 h2.2.1, Nat.le_trans h1.2.2 h2.2.2⟩
  le_join_left := fun _ _ _ => ⟨Nat.le_max_left _ _, Nat.le_max_left _ _, Nat.le_max_left _ _⟩
  le_join_right := fun _ _ _ => ⟨Nat.le_max_right _ _, Nat.le_max_right _ _, Nat.le_max_right _ _⟩
  addMul_mono := fun _ _ d _ _ h =>
    ⟨Nat.add_le_add_left (Nat.mul_le_mul_right d.lev h) _,
     Nat.add_le_add_left (Nat.mul_le_mul_right d.szCap h) _,
     Nat.add_le_add_left (Nat.mul_le_mul_right d.encCap h) _⟩
  le_addMul := fun _ a _ _ =>
    ⟨Nat.le_add_right a.lev _, Nat.le_add_right a.szCap _, Nat.le_add_right a.encCap _⟩
  sat_mono := fun b _ _ v h hv =>
    ⟨hMono b _ _ v h.1 hv.1, Nat.le_trans hv.2.1 h.2.1, Nat.le_trans hv.2.2 h.2.2⟩
  enc_le := fun _ _ _ hv => hv.2.2

structure RelOpHooks (O : Ops S) (B : BaseAbs S enc) extends OpAbsHooks O B where
  opRelPre : (o : O.Op) → (O.dom o).denote → Prop := fun _ _ => True
  opRelPost : (o : O.Op) → (O.dom o).denote → (O.cod o).denote → Prop := fun _ _ _ => True

@[expose] def RelOpHooks.Sound {O : Ops S} {B : BaseAbs S enc}
    (w : Nat) (opW : (o : O.Op) → (O.dom o).denote → Nat) (H : RelOpHooks O B) : Prop :=
  ∀ (o : O.Op) (a : AbsVal B (O.dom o)) (x : (O.dom o).denote),
    ValFitsW w enc (O.dom o) x → AbsVal.Sat B w (O.dom o) a x →
    H.opCond o a → H.opRelPre o x →
    AbsVal.Sat B w (O.cod o) (H.opVal o a) (O.eval o x) ∧
    H.opRelPost o x (O.eval o x) ∧ O.ioW o x ≤ H.opIo o a ∧ opW o x ≤ H.opWork o a

end UnifiedBaseDomains

/-! ## §3. Context-Renaming (`pullEnv`) Helpers -/

section RenameInvariance

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

@[expose] def pullEnv {Δ : List (Ty S)} (ρ' : Env Δ) :
    ∀ {Γ₀ : List (Ty S)}, (∀ ⦃u⦄, Var Γ₀ u → Var Δ u) → Env Γ₀
  | [], _ => .nil
  | _ :: _, ξ₀ => .cons (ρ'.get (ξ₀ .zero)) (pullEnv ρ' fun _ v => ξ₀ (.succ v))

theorem pullEnv_get {Δ : List (Ty S)} (ρ' : Env Δ) :
    ∀ {Γ₀ : List (Ty S)} (ξ₀ : ∀ ⦃u⦄, Var Γ₀ u → Var Δ u) ⦃u⦄ (v : Var Γ₀ u),
      (pullEnv ρ' ξ₀).get v = ρ'.get (ξ₀ v)
  | _ :: _, _, _, .zero => rfl
  | _ :: _, ξ₀, _, .succ v => pullEnv_get ρ' (fun _ v' => ξ₀ (.succ v')) v

private theorem valFitsW_env_get {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} :
    ∀ {Δ : List (Ty S)} (ρ : Env Δ), EnvFitsW w enc ρ →
      ∀ ⦃u⦄ (v : Var Δ u), ValFitsW w enc u (ρ.get v)
  | _ :: _, .cons _ _, hF, _, .zero => hF.1
  | _ :: _, .cons _ ρ, hF, _, .succ v => valFitsW_env_get ρ hF.2 v

theorem pullEnv_fitsW {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {Δ : List (Ty S)}
    (ρ' : Env Δ) (hF' : EnvFitsW w enc ρ') :
    ∀ {Γ₀ : List (Ty S)} (ξ₀ : ∀ ⦃u⦄, Var Γ₀ u → Var Δ u), EnvFitsW w enc (pullEnv ρ' ξ₀)
  | [], _ => trivial
  | _ :: _, ξ₀ =>
      ⟨valFitsW_env_get ρ' hF' (ξ₀ .zero), pullEnv_fitsW ρ' hF' (fun _ v => ξ₀ (.succ v))⟩

theorem pullEnv_sat {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {B : BaseAbs S enc}
    {Δ : List (Ty S)} {ε' : AbsEnv B Δ} (ρ' : Env Δ) (hρ' : AbsEnv.Sat B w ε' ρ') :
    ∀ {Γ₀ : List (Ty S)} (ε₀ : AbsEnv B Γ₀) (ξ₀ : ∀ ⦃u⦄, Var Γ₀ u → Var Δ u),
      (∀ ⦃u⦄ (v : Var Γ₀ u), AbsVal.Le B u (AbsEnv.get B ε' (ξ₀ v)) (AbsEnv.get B ε₀ v)) →
      AbsEnv.Sat B w ε₀ (pullEnv ρ' ξ₀)
  | [], .nil, _, _ => trivial
  | _ :: _, .cons _ ε₀, ξ₀, hle =>
      ⟨AbsVal.sat_mono B w _ _ _ _ (hle .zero) (AbsEnv.sat_get B w ε' ρ' (ξ₀ .zero) hρ'),
       pullEnv_sat ρ' hρ' ε₀ (fun _ v => ξ₀ (.succ v)) (fun _ v => hle (.succ v))⟩

end RenameInvariance

private theorem used_add_le {u u' w1 w1' w2 cap : Nat}
    (h1 : w1' ≤ w1) (h2 : u + w1 ≤ u') (h3 : u' + w2 ≤ cap) : u + (w1' + w2) ≤ cap := by omega

private theorem loopX_le_min_mul {α : Type} (K M : Nat) (xs : List α) {f : α → Nat}
    (hf : ∀ x ∈ xs.take K, f x ≤ M) : loopX K xs f ≤ min K xs.length * M := by
  unfold loopX
  have hsum : ∀ (ys : List α), (∀ x ∈ ys, f x ≤ M) → (ys.map f).sum ≤ ys.length * M := by
    intro ys hys; induction ys with
    | nil => simp
    | cons y ys ih =>
        have := hys y List.mem_cons_self
        have := ih fun x hx => hys x (List.mem_cons_of_mem y hx)
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]; omega
  simpa only [List.length_take] using hsum (xs.take K) hf

private theorem loopX_bound {α : Type} (K L M wOut : Nat) {wl : Nat} (xs : List α) {f : α → Nat}
    (hlen : xs.length ≤ L) (hwl : wl ≤ wOut) (hf : ∀ x ∈ xs.take K, f x ≤ M) :
    wl + loopX K xs f ≤ wOut + min K L * M :=
  Nat.add_le_add hwl
    ((loopX_le_min_mul K M xs hf).trans (Nat.mul_le_mul_right M (min_le_min (Nat.le_refl K) hlen)))

/-! ## §5. Complete 32-`Expr` Work-Normalized, Tag-Pruning, Relational Rules (`autoExprRel_*`) -/

section ExprRelRules

variable {S : Sig} {O : Ops S} {w : Nat} {enc : (b : S.Base) → S.den b → List Bool}
  {B : BaseAbs S enc} {opW : (o : O.Op) → (O.dom o).denote → Nat}

theorem autoExprRel_var {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    (v : Var Γ t) :
    AutoExprOKRel w enc B opW ε R (.var v) (AbsEnv.get B ε v) PostTrue 0 := fun ρ _ hρ _ =>
  ⟨trivial, AbsEnv.sat_get B w ε ρ v hρ, trivial, Nat.le_refl 0⟩

theorem autoExprRel_unit {Γ : List (Ty S)} {ε : AbsEnv B Γ} {R : Env Γ → Prop} :
    AutoExprOKRel w enc B opW ε R (.unit : Expr O Γ .unit) () PostTrue 0 := fun _ _ _ _ =>
  ⟨trivial, trivial, trivial, Nat.le_refl 0⟩

theorem autoExprRel_bool {Γ : List (Ty S)} {ε : AbsEnv B Γ} {R : Env Γ → Prop} (b : Bool) :
    AutoExprOKRel w enc B opW ε R (.bool b : Expr O Γ .bool) (BoolAbs.ofBool b) PostTrue 0 :=
  fun _ _ _ _ => ⟨trivial, BoolAbs.sat_ofBool b, trivial, Nat.le_refl 0⟩

theorem autoExprRel_nat {Γ : List (Ty S)} {ε : AbsEnv B Γ} {R : Env Γ → Prop} (n : Nat)
    (hn : Fits w n) :
    AutoExprOKRel w enc B opW ε R (.nat n : Expr O Γ .nat) ⟨n, false⟩ PostTrue 0 :=
  fun _ _ _ _ => ⟨hn, Nat.le_refl n, trivial, Nat.le_refl 0⟩

theorem autoExprRel_add {Γ ε R a b Pa Pb wa wb wOut} {aa ab : NatAbs}
    (ha : AutoExprOKRel w enc B opW (Γ := Γ) ε R a aa Pa wa)
    (hb : AutoExprOKRel w enc B opW ε R b ab Pb wb)
    (hf : Fits w (aa.cap + ab.cap)) (hw : wa + wb ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.add a b) ⟨aa.cap + ab.cap, false⟩ PostTrue wOut :=
  fun ρ hF hρ hR =>
    let ⟨fa, sa, _, hwa⟩ := ha ρ hF hρ hR; let ⟨fb, sb, _, hwb⟩ := hb ρ hF hρ hR
    ⟨⟨fa, fb, Nat.lt_of_le_of_lt (Nat.add_le_add sa sb) hf⟩,
      Nat.add_le_add sa sb, trivial, Nat.le_trans (Nat.add_le_add hwa hwb) hw⟩

theorem autoExprRel_sub {Γ ε R a b Pa Pb wa wb wOut} {aa ab : NatAbs}
    (ha : AutoExprOKRel w enc B opW (Γ := Γ) ε R a aa Pa wa)
    (hb : AutoExprOKRel w enc B opW ε R b ab Pb wb) (hw : wa + wb ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.sub a b) ⟨aa.cap, aa.short⟩ PostTrue wOut :=
  fun ρ hF hρ hR =>
    let ⟨fa, sa, _, hwa⟩ := ha ρ hF hρ hR; let ⟨fb, _, _, hwb⟩ := hb ρ hF hρ hR
    ⟨⟨fa, fb⟩, Nat.le_trans (Nat.sub_le _ _) sa, trivial, Nat.le_trans (Nat.add_le_add hwa hwb) hw⟩

theorem autoExprRel_mulK {Γ ε R k a Pa wa wOut} {aa : NatAbs} (hk : Fits w k)
    (ha : AutoExprOKRel w enc B opW (Γ := Γ) ε R a aa Pa wa)
    (hf : Fits w (k * aa.cap)) (hw : wa ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.mulK k a) ⟨k * aa.cap, false⟩ PostTrue wOut :=
  fun ρ hF hρ hR =>
    let ⟨fa, sa, _, hwa⟩ := ha ρ hF hρ hR
    ⟨⟨hk, fa, Nat.lt_of_le_of_lt (Nat.mul_le_mul_left k sa) hf⟩,
      Nat.mul_le_mul_left k sa, trivial, Nat.le_trans hwa hw⟩

theorem autoExprRel_divK {Γ ε R k a aa Pa wa wOut} (hk : Fits w k)
    (ha : AutoExprOKRel w enc B opW (Γ := Γ) ε R a aa Pa wa) (hw : wa ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.divK k a) aa PostTrue wOut := fun ρ hF hρ hR =>
  let ⟨fa, sa, _, hwa⟩ := ha ρ hF hρ hR
  ⟨⟨hk, fa⟩, Nat.le_trans (Nat.div_le_self _ k) sa, trivial, Nat.le_trans hwa hw⟩

theorem autoExprRel_modK {Γ ε R k a aa Pa wa wOut} (hk : Fits w k)
    (ha : AutoExprOKRel w enc B opW (Γ := Γ) ε R a aa Pa wa) (hw : wa ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.modK k a) aa PostTrue wOut := fun ρ hF hρ hR =>
  let ⟨fa, sa, _, hwa⟩ := ha ρ hF hρ hR
  ⟨⟨hk, fa⟩, Nat.le_trans (Nat.mod_le _ k) sa, trivial, Nat.le_trans hwa hw⟩

theorem autoExprRel_lt {Γ ε R a b aa ab Pa Pb wa wb wOut}
    (ha : AutoExprOKRel w enc B opW (Γ := Γ) ε R a aa Pa wa)
    (hb : AutoExprOKRel w enc B opW ε R b ab Pb wb) (hw : wa + wb ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.lt a b) .top PostTrue wOut := fun ρ hF hρ hR =>
  let ⟨fa, _, _, hwa⟩ := ha ρ hF hρ hR; let ⟨fb, _, _, hwb⟩ := hb ρ hF hρ hR
  ⟨⟨fa, fb⟩, trivial, trivial, Nat.le_trans (Nat.add_le_add hwa hwb) hw⟩

theorem autoExprRel_eqN {Γ ε R a b aa ab Pa Pb wa wb wOut}
    (ha : AutoExprOKRel w enc B opW (Γ := Γ) ε R a aa Pa wa)
    (hb : AutoExprOKRel w enc B opW ε R b ab Pb wb) (hw : wa + wb ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.eqN a b) .top PostTrue wOut := fun ρ hF hρ hR =>
  let ⟨fa, _, _, hwa⟩ := ha ρ hF hρ hR; let ⟨fb, _, _, hwb⟩ := hb ρ hF hρ hR
  ⟨⟨fa, fb⟩, trivial, trivial, Nat.le_trans (Nat.add_le_add hwa hwb) hw⟩

theorem autoExprRel_not {Γ ε R a aa Pa wa}
    (ha : AutoExprOKRel w enc B opW (Γ := Γ) ε R a aa Pa wa) :
    AutoExprOKRel w enc B opW ε R (.not a) aa.not PostTrue wa := fun ρ hF hρ hR =>
  let ⟨fa, sa, _, hwa⟩ := ha ρ hF hρ hR; ⟨fa, BoolAbs.sat_not sa, trivial, hwa⟩

theorem autoExprRel_and {Γ ε R a b aa ab Pa Pb wa wb wOut}
    (ha : AutoExprOKRel w enc B opW (Γ := Γ) ε R a aa Pa wa)
    (hb : AutoExprOKRel w enc B opW ε R b ab Pb wb) (hw : wa + wb ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.and a b) (BoolAbs.and aa ab) PostTrue wOut :=
  fun ρ hF hρ hR =>
    let ⟨fa, sa, _, hwa⟩ := ha ρ hF hρ hR; let ⟨fb, sb, _, hwb⟩ := hb ρ hF hρ hR
    ⟨⟨fa, fb⟩, BoolAbs.sat_and sa sb, trivial, Nat.le_trans (Nat.add_le_add hwa hwb) hw⟩

theorem autoExprRel_ite_bot {Γ t ε R c a b Pc U P wc wOut}
    (hc : AutoExprOKRel w enc B opW (Γ := Γ) ε R c BoolAbs.bot Pc wc) :
    AutoExprOKRel w enc B opW ε R (.ite c a b : Expr O Γ t) U P wOut := fun ρ hF hρ hR =>
  False.elim (hc ρ hF hρ hR).2.1

theorem autoExprRel_ite_simple {Γ t ε R c a b bc Pc U P wc wa wb wOut}
    (hc : AutoExprOKRel w enc B opW (Γ := Γ) ε R c bc Pc wc)
    (ha : AutoExprOKRel w enc B opW ε R a U P wa)
    (hb : AutoExprOKRel w enc B opW ε R b U P wb)
    (hwa : wc + wa ≤ wOut) (hwb : wc + wb ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.ite c a b : Expr O Γ t) U P wOut := fun ρ hF hρ hR => by
  obtain ⟨fc, _, _, hwc⟩ := hc ρ hF hρ hR
  obtain ⟨fa, sa, pa, hwa'⟩ := ha ρ hF hρ hR; obtain ⟨fb, sb, pb, hwb'⟩ := hb ρ hF hρ hR
  exact ⟨⟨fc, by split <;> assumption⟩, by dsimp only [Expr.eval]; split <;> assumption,
    by dsimp only [Expr.eval]; split <;> assumption, by dsimp only [exprWork]; omega⟩

theorem autoExprRel_ite_join {Γ t ε R c a b bc Pc Ua Ub U Pa Pb wc wa wb wOut}
    (hc : AutoExprOKRel w enc B opW (Γ := Γ) ε R c bc Pc wc)
    (ha : AutoExprOKRel w enc B opW ε R a Ua Pa wa)
    (hb : AutoExprOKRel w enc B opW ε R b Ub Pb wb)
    (hEq : AbsVal.join B t Ua Ub = U) (hwa : wc + wa ≤ wOut) (hwb : wc + wb ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.ite c a b) U PostTrue wOut :=
  autoExprRel_ite_simple hc
    (ha.weaken (AbsEnv.le_refl B ε) (fun _ _ _ h => h) (hEq ▸ AbsVal.le_join_left B t Ua Ub)
      (fun _ _ _ _ _ _ _ => trivial) (Nat.le_refl _))
    (hb.weaken (AbsEnv.le_refl B ε) (fun _ _ _ h => h) (hEq ▸ AbsVal.le_join_right B t Ua Ub)
      (fun _ _ _ _ _ _ _ => trivial) (Nat.le_refl _)) hwa hwb

theorem autoExprRel_pair_rel {Γ t u ε R a b aa ab Pa Pb P wa wb wOut}
    (ha : AutoExprOKRel w enc B opW (Γ := Γ) (t := t) ε R a aa Pa wa)
    (hb : AutoExprOKRel w enc B opW (t := u) ε R b ab Pb wb)
    (hP : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      AbsVal.Sat B w t aa (a.eval ρ) → Pa ρ (a.eval ρ) →
      AbsVal.Sat B w u ab (b.eval ρ) → Pb ρ (b.eval ρ) → P ρ (a.eval ρ, b.eval ρ))
    (hw : wa + wb ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.pair a b) (aa, ab) P wOut := fun ρ hF hρ hR =>
  let ⟨fa, sa, pa, hwa⟩ := ha ρ hF hρ hR; let ⟨fb, sb, pb, hwb⟩ := hb ρ hF hρ hR
  ⟨⟨fa, fb⟩, ⟨sa, sb⟩, hP ρ hF hρ hR sa pa sb pb, Nat.le_trans (Nat.add_le_add hwa hwb) hw⟩

theorem autoExprRel_pair {Γ t u ε R a b aa ab Pa Pb wa wb wOut}
    (ha : AutoExprOKRel w enc B opW (Γ := Γ) (t := t) ε R a aa Pa wa)
    (hb : AutoExprOKRel w enc B opW (t := u) ε R b ab Pb wb) (hw : wa + wb ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.pair a b) (aa, ab) PostTrue wOut :=
  autoExprRel_pair_rel ha hb (fun _ _ _ _ _ _ _ _ => trivial) hw

theorem autoExprRel_fst {Γ t u ε R a aa ab Pa wa}
    (ha : AutoExprOKRel w enc B opW (Γ := Γ) (t := .prod t u) ε R a (aa, ab) Pa wa) :
    AutoExprOKRel w enc B opW ε R (.fst a) aa PostTrue wa := fun ρ hF hρ hR =>
  let ⟨fa, sa, _, hwa⟩ := ha ρ hF hρ hR; ⟨fa, sa.1, trivial, hwa⟩

theorem autoExprRel_snd {Γ t u ε R a aa ab Pa wa}
    (ha : AutoExprOKRel w enc B opW (Γ := Γ) (t := .prod t u) ε R a (aa, ab) Pa wa) :
    AutoExprOKRel w enc B opW ε R (.snd a) ab PostTrue wa := fun ρ hF hρ hR =>
  let ⟨fa, sa, _, hwa⟩ := ha ρ hF hρ hR; ⟨fa, sa.2, trivial, hwa⟩

theorem autoExprRel_none {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop} :
    AutoExprOKRel w enc B opW ε R (.none : Expr O Γ (.opt t)) (.none, AbsVal.bot B t) PostTrue 0 :=
  fun _ _ _ _ => ⟨trivial, trivial, trivial, Nat.le_refl 0⟩

theorem autoExprRel_none_check {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {tg : OptTag} {ae : AbsVal B t} {wOut : Nat} (htg : OptTag.Le .none tg) :
    AutoExprOKRel w enc B opW ε R (.none : Expr O Γ (.opt t)) (tg, ae) PostTrue wOut :=
  fun _ _ _ _ =>
    ⟨trivial, by cases tg <;> simp [OptTag.Le, AbsVal.Sat, Expr.eval] at htg ⊢, trivial, Nat.zero_le _⟩

theorem autoExprRel_some {Γ t ε R a aa Pa wa}
    (ha : AutoExprOKRel w enc B opW (Γ := Γ) (t := t) ε R a aa Pa wa) :
    AutoExprOKRel w enc B opW ε R (.some a) (.some, aa) PostTrue wa := fun ρ hF hρ hR =>
  let ⟨fa, sa, _, hwa⟩ := ha ρ hF hρ hR; ⟨fa, sa, trivial, hwa⟩

theorem autoExprRel_some_check {Γ t ε R a tg ae Pa wOut}
    (ha : AutoExprOKRel w enc B opW (Γ := Γ) (t := t) ε R a ae Pa wOut) (htg : OptTag.Le .some tg) :
    AutoExprOKRel w enc B opW ε R (.some a) (tg, ae) PostTrue wOut := fun ρ hF hρ hR =>
  let ⟨fa, sa, _, hwa⟩ := ha ρ hF hρ hR
  ⟨fa, by cases tg <;> simp [OptTag.Le] at htg ⊢ <;> exact sa, trivial, hwa⟩

theorem autoExprRel_inl {Γ t u ε R a aa Pa wa}
    (ha : AutoExprOKRel w enc B opW (Γ := Γ) (t := t) ε R a aa Pa wa) :
    AutoExprOKRel w enc B opW ε R (.inl a : Expr O Γ (.sum t u))
      (.inl, aa, AbsVal.bot B u) PostTrue wa := fun ρ hF hρ hR =>
  let ⟨fa, sa, _, hwa⟩ := ha ρ hF hρ hR; ⟨fa, sa, trivial, hwa⟩

theorem autoExprRel_inl_check {Γ t u ε R a tg al ar Pa wOut}
    (ha : AutoExprOKRel w enc B opW (Γ := Γ) (t := t) ε R a al Pa wOut) (htg : SumTag.Le .inl tg) :
    AutoExprOKRel w enc B opW ε R (.inl a : Expr O Γ (.sum t u)) (tg, al, ar) PostTrue wOut :=
  fun ρ hF hρ hR =>
    let ⟨fa, sa, _, hwa⟩ := ha ρ hF hρ hR
    ⟨fa, by cases tg <;> simp [SumTag.Le] at htg ⊢ <;> exact sa, trivial, hwa⟩

theorem autoExprRel_inr {Γ t u ε R a aa Pa wa}
    (ha : AutoExprOKRel w enc B opW (Γ := Γ) (t := u) ε R a aa Pa wa) :
    AutoExprOKRel w enc B opW ε R (.inr a : Expr O Γ (.sum t u))
      (.inr, AbsVal.bot B t, aa) PostTrue wa := fun ρ hF hρ hR =>
  let ⟨fa, sa, _, hwa⟩ := ha ρ hF hρ hR; ⟨fa, sa, trivial, hwa⟩

theorem autoExprRel_inr_check {Γ t u ε R a tg al ar Pa wOut}
    (ha : AutoExprOKRel w enc B opW (Γ := Γ) (t := u) ε R a ar Pa wOut) (htg : SumTag.Le .inr tg) :
    AutoExprOKRel w enc B opW ε R (.inr a : Expr O Γ (.sum t u)) (tg, al, ar) PostTrue wOut :=
  fun ρ hF hρ hR =>
    let ⟨fa, sa, _, hwa⟩ := ha ρ hF hρ hR
    ⟨fa, by cases tg <;> simp [SumTag.Le] at htg ⊢ <;> exact sa, trivial, hwa⟩

private theorem caseOpt_expr_core {Γ t u ε R} {e : Expr O Γ (.opt t)} {n : Expr O Γ u}
    {s : Expr O (t :: Γ) u} {tg ae Pe U P we wOut}
    (he : AutoExprOKRel w enc B opW ε R e (tg, ae) Pe we)
    (hn : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      e.eval ρ = none → AbsVal.Sat B w (.opt t) (tg, ae) none → Pe ρ none →
      exprFitsW w enc n ρ ∧ AbsVal.Sat B w u U (n.eval ρ) ∧
      P ρ (n.eval ρ) ∧ we + exprWork opW n ρ ≤ wOut)
    (hs : ∀ ρ v, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      e.eval ρ = some v → ValFitsW w enc t v →
      AbsVal.Sat B w (.opt t) (tg, ae) (some v) → Pe ρ (some v) →
      exprFitsW w enc s (.cons v ρ) ∧ AbsVal.Sat B w u U (s.eval (.cons v ρ)) ∧
      P ρ (s.eval (.cons v ρ)) ∧ we + exprWork opW s (.cons v ρ) ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.caseOpt e n s) U P wOut := fun ρ hF hρ hR => by
  obtain ⟨fe, se, pe, hwe⟩ := he ρ hF hρ hR
  have hve := exprFitsW_val w enc e ρ hF fe
  cases hv : e.eval ρ with
  | none =>
      rw [hv] at se pe
      obtain ⟨fn, sn, pn, hwn⟩ := hn ρ hF hρ hR hv se pe
      exact ⟨⟨fe, by rw [hv]; exact fn⟩, by dsimp only [Expr.eval]; rw [hv]; exact sn,
        by dsimp only [Expr.eval]; rw [hv]; exact pn,
        by dsimp only [exprWork]; rw [hv]; dsimp only [Option.elim]; omega⟩
  | some v =>
      rw [hv] at se hve pe
      obtain ⟨fs, ss, ps, hws⟩ := hs ρ v hF hρ hR hv hve se pe
      exact ⟨⟨fe, by rw [hv]; exact fs⟩, by dsimp only [Expr.eval]; rw [hv]; exact ss,
        by dsimp only [Expr.eval]; rw [hv]; exact ps,
        by dsimp only [exprWork]; rw [hv]; dsimp only [Option.elim]; omega⟩

theorem autoExprRel_caseOpt_bot {Γ t u ε R e n s ae Pe U P we}
    (he : AutoExprOKRel w enc B opW (Γ := Γ) (t := .opt t) ε R e (.bot, ae) Pe we) :
    AutoExprOKRel w enc B opW ε R (.caseOpt e n s : Expr O Γ u) U P we :=
  caseOpt_expr_core he (fun _ _ _ _ _ se _ => False.elim se) (fun _ _ _ _ _ _ _ se _ => False.elim se)

theorem autoExprRel_caseOpt_none {Γ t u ε R e n s ae Pe U P we wn wOut}
    (he : AutoExprOKRel w enc B opW (Γ := Γ) (t := .opt t) ε R e (.none, ae) Pe we)
    (hn : AutoExprOKRel w enc B opW ε R n U P wn) (hw : we + wn ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.caseOpt e n s : Expr O Γ u) U P wOut :=
  caseOpt_expr_core he
    (fun ρ hF hρ hR _ _ _ => let ⟨fn, sn, pn, hwn⟩ := hn ρ hF hρ hR; ⟨fn, sn, pn, by omega⟩)
    (fun _ _ _ _ _ _ _ se _ => False.elim se)

theorem autoExprRel_caseOpt_some {Γ t u ε R e n s ae Pe Rs U P we ws wOut}
    (he : AutoExprOKRel w enc B opW (Γ := Γ) (t := .opt t) ε R e (.some, ae) Pe we)
    (hRs : ∀ ρ x, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      e.eval ρ = some x → AbsVal.Sat B w t ae x → Pe ρ (some x) → Rs (.cons x ρ))
    (hs : AutoExprOKRel w enc B opW (.cons ae ε) Rs s U (fun ρ' y => P (envTl ρ') y) ws)
    (hw : we + ws ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.caseOpt e n s : Expr O Γ u) U P wOut :=
  caseOpt_expr_core he (fun _ _ _ _ _ se _ => False.elim se)
    (fun ρ v hF hρ hR hv hve se pe =>
      let ⟨fs, ss, ps, hws⟩ := hs (.cons v ρ) ⟨hve, hF⟩ ⟨se, hρ⟩ (hRs ρ v hF hρ hR hv se pe)
      ⟨fs, ss, ps, by omega⟩)

theorem autoExprRel_caseOpt_check {Γ t u ε R e n s tg ae Pe Rn Rs U P we wn ws wOut}
    (he : AutoExprOKRel w enc B opW (Γ := Γ) (t := .opt t) ε R e (tg, ae) Pe we)
    (hRn : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      e.eval ρ = none → Pe ρ none → Rn ρ)
    (hRs : ∀ ρ x, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      e.eval ρ = some x → AbsVal.Sat B w t ae x → Pe ρ (some x) → Rs (.cons x ρ))
    (hn : AutoExprOKRel w enc B opW ε Rn n U P wn)
    (hs : AutoExprOKRel w enc B opW (.cons ae ε) Rs s U (fun ρ' y => P (envTl ρ') y) ws)
    (hwn : we + wn ≤ wOut) (hws : we + ws ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.caseOpt e n s : Expr O Γ u) U P wOut :=
  caseOpt_expr_core he
    (fun ρ hF hρ hR hv _ pe =>
      let ⟨fn, sn, pn, hwn'⟩ := hn ρ hF hρ (hRn ρ hF hρ hR hv pe); ⟨fn, sn, pn, by omega⟩)
    (fun ρ v hF hρ hR hv hve se pe => by
      have hsae : AbsVal.Sat B w t ae v := by cases tg <;> simp [AbsVal.Sat] at se <;> exact se
      obtain ⟨fs, ss, ps, hws'⟩ := hs (.cons v ρ) ⟨hve, hF⟩ ⟨hsae, hρ⟩ (hRs ρ v hF hρ hR hv hsae pe)
      exact ⟨fs, ss, ps, by omega⟩)

theorem autoExprRel_caseOpt_join {Γ t u ε R e n s tg ae Pe Un Us U Pn Ps we wn ws wOut}
    (he : AutoExprOKRel w enc B opW (Γ := Γ) (t := .opt t) ε R e (tg, ae) Pe we)
    (hn : AutoExprOKRel w enc B opW ε R n Un Pn wn)
    (hs : AutoExprOKRel w enc B opW (.cons ae ε) (fun ρ' => R (envTl ρ')) s Us Ps ws)
    (hEq : AbsVal.join B u Un Us = U) (hwn : we + wn ≤ wOut) (hws : we + ws ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.caseOpt e n s) U PostTrue wOut :=
  autoExprRel_caseOpt_check he (fun _ _ _ hR _ _ => hR) (fun _ _ _ _ hR _ _ _ => hR)
    (hn.weaken (AbsEnv.le_refl B ε) (fun _ _ _ h => h) (hEq ▸ AbsVal.le_join_left B u Un Us)
      (fun _ _ _ _ _ _ _ => trivial) (Nat.le_refl _))
    (hs.weaken (AbsEnv.le_refl B _) (fun _ _ _ h => h) (hEq ▸ AbsVal.le_join_right B u Un Us)
      (fun _ _ _ _ _ _ _ => trivial) (Nat.le_refl _)) hwn hws

private theorem caseSum_expr_core {Γ t u v ε R} {e : Expr O Γ (.sum t u)} {l : Expr O (t :: Γ) v}
    {r : Expr O (u :: Γ) v} {tg al ar Pe U P we wOut}
    (he : AutoExprOKRel w enc B opW ε R e (tg, al, ar) Pe we)
    (hl : ∀ ρ x, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      e.eval ρ = .inl x → ValFitsW w enc t x →
      AbsVal.Sat B w (.sum t u) (tg, al, ar) (.inl x) → Pe ρ (.inl x) →
      exprFitsW w enc l (.cons x ρ) ∧ AbsVal.Sat B w v U (l.eval (.cons x ρ)) ∧
      P ρ (l.eval (.cons x ρ)) ∧ we + exprWork opW l (.cons x ρ) ≤ wOut)
    (hr : ∀ ρ y, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      e.eval ρ = .inr y → ValFitsW w enc u y →
      AbsVal.Sat B w (.sum t u) (tg, al, ar) (.inr y) → Pe ρ (.inr y) →
      exprFitsW w enc r (.cons y ρ) ∧ AbsVal.Sat B w v U (r.eval (.cons y ρ)) ∧
      P ρ (r.eval (.cons y ρ)) ∧ we + exprWork opW r (.cons y ρ) ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.caseSum e l r) U P wOut := fun ρ hF hρ hR => by
  obtain ⟨fe, se, pe, hwe⟩ := he ρ hF hρ hR
  have hve := exprFitsW_val w enc e ρ hF fe
  cases hv : e.eval ρ with
  | inl x =>
      rw [hv] at se hve pe
      obtain ⟨fl, sl, pl, hwl⟩ := hl ρ x hF hρ hR hv hve se pe
      exact ⟨⟨fe, by rw [hv]; exact fl⟩, by dsimp only [Expr.eval]; rw [hv]; exact sl,
        by dsimp only [Expr.eval]; rw [hv]; exact pl,
        by dsimp only [exprWork]; rw [hv]; dsimp only [Sum.elim]; omega⟩
  | inr y =>
      rw [hv] at se hve pe
      obtain ⟨fr, sr, pr, hwr⟩ := hr ρ y hF hρ hR hv hve se pe
      exact ⟨⟨fe, by rw [hv]; exact fr⟩, by dsimp only [Expr.eval]; rw [hv]; exact sr,
        by dsimp only [Expr.eval]; rw [hv]; exact pr,
        by dsimp only [exprWork]; rw [hv]; dsimp only [Sum.elim]; omega⟩

theorem autoExprRel_caseSum_bot {Γ t u v ε R e l r al ar Pe U P we}
    (he : AutoExprOKRel w enc B opW (Γ := Γ) (t := .sum t u) ε R e (.bot, al, ar) Pe we) :
    AutoExprOKRel w enc B opW ε R (.caseSum e l r : Expr O Γ v) U P we :=
  caseSum_expr_core he (fun _ _ _ _ _ _ _ se _ => False.elim se)
    (fun _ _ _ _ _ _ _ se _ => False.elim se)

theorem autoExprRel_caseSum_inl {Γ t u v ε R e l r al ar Pe Rl U P we wl wOut}
    (he : AutoExprOKRel w enc B opW (Γ := Γ) (t := .sum t u) ε R e (.inl, al, ar) Pe we)
    (hRl : ∀ ρ x, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      e.eval ρ = .inl x → AbsVal.Sat B w t al x → Pe ρ (.inl x) → Rl (.cons x ρ))
    (hl : AutoExprOKRel w enc B opW (.cons al ε) Rl l U (fun ρ' y => P (envTl ρ') y) wl)
    (hw : we + wl ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.caseSum e l r : Expr O Γ v) U P wOut :=
  caseSum_expr_core he
    (fun ρ x hF hρ hR hv hve se pe =>
      let ⟨fl, sl, pl, hwl⟩ := hl (.cons x ρ) ⟨hve, hF⟩ ⟨se, hρ⟩ (hRl ρ x hF hρ hR hv se pe)
      ⟨fl, sl, pl, by omega⟩)
    (fun _ _ _ _ _ _ _ se _ => False.elim se)

theorem autoExprRel_caseSum_inr {Γ t u v ε R e l r al ar Pe Rr U P we wr wOut}
    (he : AutoExprOKRel w enc B opW (Γ := Γ) (t := .sum t u) ε R e (.inr, al, ar) Pe we)
    (hRr : ∀ ρ y, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      e.eval ρ = .inr y → AbsVal.Sat B w u ar y → Pe ρ (.inr y) → Rr (.cons y ρ))
    (hr : AutoExprOKRel w enc B opW (.cons ar ε) Rr r U (fun ρ' y => P (envTl ρ') y) wr)
    (hw : we + wr ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.caseSum e l r : Expr O Γ v) U P wOut :=
  caseSum_expr_core he (fun _ _ _ _ _ _ _ se _ => False.elim se)
    (fun ρ y hF hρ hR hv hve se pe =>
      let ⟨fr, sr, pr, hwr⟩ := hr (.cons y ρ) ⟨hve, hF⟩ ⟨se, hρ⟩ (hRr ρ y hF hρ hR hv se pe)
      ⟨fr, sr, pr, by omega⟩)

theorem autoExprRel_caseSum_check {Γ t u v ε R e l r tg al ar Pe Rl Rr U P we wl wr wOut}
    (he : AutoExprOKRel w enc B opW (Γ := Γ) (t := .sum t u) ε R e (tg, al, ar) Pe we)
    (hRl : ∀ ρ x, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      e.eval ρ = .inl x → AbsVal.Sat B w t al x → Pe ρ (.inl x) → Rl (.cons x ρ))
    (hRr : ∀ ρ y, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      e.eval ρ = .inr y → AbsVal.Sat B w u ar y → Pe ρ (.inr y) → Rr (.cons y ρ))
    (hl : AutoExprOKRel w enc B opW (.cons al ε) Rl l U (fun ρ' y => P (envTl ρ') y) wl)
    (hr : AutoExprOKRel w enc B opW (.cons ar ε) Rr r U (fun ρ' y => P (envTl ρ') y) wr)
    (hwl : we + wl ≤ wOut) (hwr : we + wr ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.caseSum e l r : Expr O Γ v) U P wOut :=
  caseSum_expr_core he
    (fun ρ x hF hρ hR hv hve se pe => by
      have hsal : AbsVal.Sat B w t al x := by cases tg <;> simp [AbsVal.Sat] at se <;> exact se
      obtain ⟨fl, sl, pl, hwl'⟩ := hl (.cons x ρ) ⟨hve, hF⟩ ⟨hsal, hρ⟩ (hRl ρ x hF hρ hR hv hsal pe)
      exact ⟨fl, sl, pl, by omega⟩)
    (fun ρ y hF hρ hR hv hve se pe => by
      have hsar : AbsVal.Sat B w u ar y := by cases tg <;> simp [AbsVal.Sat] at se <;> exact se
      obtain ⟨fr, sr, pr, hwr'⟩ := hr (.cons y ρ) ⟨hve, hF⟩ ⟨hsar, hρ⟩ (hRr ρ y hF hρ hR hv hsar pe)
      exact ⟨fr, sr, pr, by omega⟩)

theorem autoExprRel_caseSum_join {Γ t u v ε R e l r tg al ar Pe Ul Ur U Pl Pr we wl wr wOut}
    (he : AutoExprOKRel w enc B opW (Γ := Γ) (t := .sum t u) ε R e (tg, al, ar) Pe we)
    (hl : AutoExprOKRel w enc B opW (.cons al ε) (fun ρ' => R (envTl ρ')) l Ul Pl wl)
    (hr : AutoExprOKRel w enc B opW (.cons ar ε) (fun ρ' => R (envTl ρ')) r Ur Pr wr)
    (hEq : AbsVal.join B v Ul Ur = U) (hwl : we + wl ≤ wOut) (hwr : we + wr ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.caseSum e l r) U PostTrue wOut :=
  autoExprRel_caseSum_check he (fun _ _ _ _ hR _ _ _ => hR) (fun _ _ _ _ hR _ _ _ => hR)
    (hl.weaken (AbsEnv.le_refl B _) (fun _ _ _ h => h) (hEq ▸ AbsVal.le_join_left B v Ul Ur)
      (fun _ _ _ _ _ _ _ => trivial) (Nat.le_refl _))
    (hr.weaken (AbsEnv.le_refl B _) (fun _ _ _ h => h) (hEq ▸ AbsVal.le_join_right B v Ul Ur)
      (fun _ _ _ _ _ _ _ => trivial) (Nat.le_refl _)) hwl hwr

theorem autoExprRel_letE {Γ t u ε R x body ax ab Px Rb P wx wb wOut}
    (hx : AutoExprOKRel w enc B opW (Γ := Γ) (t := t) ε R x ax Px wx)
    (hRb : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      AbsVal.Sat B w t ax (x.eval ρ) → Px ρ (x.eval ρ) → Rb (.cons (x.eval ρ) ρ))
    (hb : AutoExprOKRel w enc B opW (.cons ax ε) Rb body ab (fun ρ' y => P (envTl ρ') y) wb)
    (hw : wx + wb ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.letE x body : Expr O Γ u) ab P wOut := fun ρ hF hρ hR =>
  let ⟨fx, sx, px, hwx⟩ := hx ρ hF hρ hR
  let ⟨fb, sb, pb, hwb⟩ :=
    hb (.cons (x.eval ρ) ρ) ⟨exprFitsW_val w enc x ρ hF fx, hF⟩ ⟨sx, hρ⟩ (hRb ρ hF hρ hR sx px)
  ⟨⟨fx, fb⟩, sb, pb, Nat.le_trans (Nat.add_le_add hwx hwb) hw⟩

theorem autoExprRel_op_relHook (H : RelOpHooks O B) (hH : H.Sound w opW) (o : O.Op)
    {Γ ε R e a Pe we wOut}
    (he : AutoExprOKRel w enc B opW (Γ := Γ) ε R e a Pe we)
    (out : AbsVal B (O.cod o)) (io ow : Nat) (hcond : H.opCond o a)
    (hpre : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      AbsVal.Sat B w (O.dom o) a (e.eval ρ) → Pe ρ (e.eval ρ) → H.opRelPre o (e.eval ρ))
    (hout : H.opVal o a = out) (hio : H.opIo o a = io) (hwork : H.opWork o a = ow)
    (hcap : AbsVal.Caps B w (O.cod o) out) (hfit : Fits w (opFitsK * w * (io + 1)))
    (hw : we + ow ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.op o e) out (fun ρ y => H.opRelPost o (e.eval ρ) y) wOut :=
  fun ρ hF hρ hR => by
    obtain ⟨fe, se, pe, hwe⟩ := he ρ hF hρ hR
    obtain ⟨hsat, hpost, hio', hwo⟩ :=
      hH o a (e.eval ρ) (exprFitsW_val w enc e ρ hF fe) se hcond (hpre ρ hF hρ hR se pe)
    rw [hout] at hsat; rw [hio] at hio'; rw [hwork] at hwo
    exact ⟨⟨fe, valFitsW_of_sat B w (O.cod o) out _ hcap hsat,
      Nat.lt_of_le_of_lt (Nat.mul_le_mul_left (opFitsK * w) (Nat.add_le_add_right hio' 1)) hfit⟩,
      hsat, hpost, Nat.le_trans (Nat.add_le_add hwe hwo) hw⟩

theorem autoExprRel_op_hook (H : OpAbsHooks O B) (hH : H.Sound w opW) (o : O.Op)
    {Γ ε R e a Pe we wOut}
    (he : AutoExprOKRel w enc B opW (Γ := Γ) ε R e a Pe we)
    (out : AbsVal B (O.cod o)) (io ow : Nat) (hcond : H.opCond o a)
    (hout : H.opVal o a = out) (hio : H.opIo o a = io) (hwork : H.opWork o a = ow)
    (hcap : AbsVal.Caps B w (O.cod o) out) (hfit : Fits w (opFitsK * w * (io + 1)))
    (hw : we + ow ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.op o e) out PostTrue wOut :=
  autoExprRel_op_relHook { toOpAbsHooks := H }
    (fun o a x hF hs hc _ => let ⟨s, hi, hw⟩ := hH o a x hF hs hc; ⟨s, trivial, hi, hw⟩)
    o he out io ow hcond (fun _ _ _ _ _ _ => trivial) hout hio hwork hcap hfit hw

theorem autoExprRel_nil {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop} :
    AutoExprOKRel w enc B opW ε R (.nil : Expr O Γ (.list t)) (0, AbsVal.bot B t) PostTrue 0 :=
  fun _ _ _ _ => ⟨trivial, ⟨Nat.le_refl 0, fun _ h => nomatch h⟩, trivial, Nat.le_refl 0⟩

theorem autoExprRel_cons_le {Γ t ε R x l ax al Px Pl L wx wl wOut}
    (hx : AutoExprOKRel w enc B opW (Γ := Γ) (t := t) ε R x ax Px wx)
    (hl : AutoExprOKRel w enc B opW ε R l (L, al) Pl wl)
    (hle : AbsVal.Le B t ax al) (hL : Fits w (L + 1)) (hw : wx + wl ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.cons x l) (L + 1, al) PostTrue wOut := fun ρ hF hρ hR => by
  obtain ⟨fx, sx, _, hwx⟩ := hx ρ hF hρ hR; obtain ⟨fl, sl, _, hwl⟩ := hl ρ hF hρ hR
  refine ⟨⟨fx, fl, Nat.lt_of_le_of_lt (Nat.add_le_add_right sl.1 1) hL⟩,
    ⟨Nat.add_le_add_right sl.1 1, fun y hy => ?_⟩, trivial, Nat.le_trans (Nat.add_le_add hwx hwl) hw⟩
  rcases List.mem_cons.1 hy with rfl | hmem
  · exact AbsVal.sat_mono B w t ax al _ hle sx
  · exact sl.2 y hmem

theorem autoExprRel_len {Γ t ε R l L wl al Pl}
    (hl : AutoExprOKRel w enc B opW (Γ := Γ) (t := .list t) ε R l (L, al) Pl wl) :
    AutoExprOKRel w enc B opW ε R (.len l) ⟨L, false⟩ PostTrue wl := fun ρ hF hρ hR =>
  let ⟨fl, sl, _, hwl⟩ := hl ρ hF hρ hR; ⟨fl, sl.1, trivial, hwl⟩

theorem autoExprRel_take {Γ t ε R n l an L wn wl al Pn Pl wOut}
    (hn : AutoExprOKRel w enc B opW (Γ := Γ) ε R n an Pn wn)
    (hl : AutoExprOKRel w enc B opW (t := .list t) ε R l (L, al) Pl wl) (hw : wn + wl ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.take n l) (min an.cap L, al) PostTrue wOut :=
  fun ρ hF hρ hR =>
    let ⟨fn, sn, _, hwn⟩ := hn ρ hF hρ hR; let ⟨fl, sl, _, hwl⟩ := hl ρ hF hρ hR
    ⟨⟨fn, fl⟩, ⟨by dsimp only [Expr.eval]; rw [List.length_take]; exact min_le_min sn sl.1,
      fun y hy => sl.2 y (List.mem_of_mem_take hy)⟩, trivial, Nat.le_trans (Nat.add_le_add hwn hwl) hw⟩

theorem autoExprRel_appendL_le {Γ t ε R K a b La Lb wa wb wOut aa ab U Pa Pb}
    (hK : Fits w K)
    (ha : AutoExprOKRel w enc B opW (Γ := Γ) (t := .list t) ε R a (La, aa) Pa wa)
    (hb : AutoExprOKRel w enc B opW ε R b (Lb, ab) Pb wb)
    (hla : AbsVal.Le B t aa U) (hlb : AbsVal.Le B t ab U) (hw : wa + wb ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.appendL K a b) (min K (La + Lb), U) PostTrue wOut :=
  fun ρ hF hρ hR => by
    obtain ⟨fa, sa, _, hwa⟩ := ha ρ hF hρ hR; obtain ⟨fb, sb, _, hwb⟩ := hb ρ hF hρ hR
    refine ⟨⟨hK, fa, fb⟩, ⟨?_, fun x hx => ?_⟩, trivial, Nat.le_trans (Nat.add_le_add hwa hwb) hw⟩
    · dsimp only [Expr.eval]; rw [List.length_take, List.length_append]
      exact min_le_min (Nat.le_refl K) (Nat.add_le_add sa.1 sb.1)
    · rcases List.mem_append.1 (List.mem_of_mem_take hx) with hxa | hxb
      · exact AbsVal.sat_mono B w t aa U x hla (sa.2 x hxa)
      · exact AbsVal.sat_mono B w t ab U x hlb (sb.2 x hxb)

theorem autoExprRel_findB {Γ t ε R K l p L wl wp wOut ae bp Pl Pp} (hK : Fits w K)
    (hl : AutoExprOKRel w enc B opW (Γ := Γ) (t := .list t) ε R l (L, ae) Pl wl)
    (hp : AutoExprOKRel w enc B opW (.cons ae ε) (fun ρ' => R (envTl ρ')) p bp Pp wp)
    (hw : wl + min K L * wp ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.findB K l p) (.any, ae) PostTrue wOut := fun ρ hF hρ hR => by
  obtain ⟨fl, sl, _, hwl⟩ := hl ρ hF hρ hR; have hvl := exprFitsW_val w enc l ρ hF fl
  have hpx := fun x (hx : x ∈ (l.eval ρ).take K) =>
    hp (.cons x ρ) ⟨hvl.2 x (List.mem_of_mem_take hx), hF⟩ ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩ hR
  refine ⟨⟨hK, fl, fun x hx => (hpx x hx).1⟩, ?_, trivial,
    (loopX_bound K L wp wl (l.eval ρ) sl.1 hwl (fun x hx => (hpx x hx).2.2.2)).trans hw⟩
  dsimp only [Expr.eval]; cases hf : ((l.eval ρ).take K).find? (fun x => p.eval (.cons x ρ)) with
  | none => trivial
  | some v => exact sl.2 v (List.mem_of_mem_take (List.mem_of_find?_eq_some hf))

theorem autoExprRel_anyB {Γ t ε R K l p L wl wp wOut ae bp Pl Pp} (hK : Fits w K)
    (hl : AutoExprOKRel w enc B opW (Γ := Γ) (t := .list t) ε R l (L, ae) Pl wl)
    (hp : AutoExprOKRel w enc B opW (.cons ae ε) (fun ρ' => R (envTl ρ')) p bp Pp wp)
    (hw : wl + min K L * wp ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.anyB K l p) .top PostTrue wOut := fun ρ hF hρ hR =>
  let ⟨fl, sl, _, hwl⟩ := hl ρ hF hρ hR
  let hvl := exprFitsW_val w enc l ρ hF fl
  let hpx := fun x (hx : x ∈ (l.eval ρ).take K) =>
    hp (.cons x ρ) ⟨hvl.2 x (List.mem_of_mem_take hx), hF⟩ ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩ hR
  ⟨⟨hK, fl, fun x hx => (hpx x hx).1⟩, trivial, trivial,
    (loopX_bound K L wp wl (l.eval ρ) sl.1 hwl (fun x hx => (hpx x hx).2.2.2)).trans hw⟩

theorem autoExprRel_mapB {Γ t u ε R K l f L wl wf wOut ae au Pl Pf} (hK : Fits w K)
    (hl : AutoExprOKRel w enc B opW (Γ := Γ) (t := .list t) ε R l (L, ae) Pl wl)
    (hf : AutoExprOKRel w enc B opW (t := u) (.cons ae ε) (fun ρ' => R (envTl ρ')) f au Pf wf)
    (hw : wl + min K L * wf ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.mapB K l f) (min K L, au) PostTrue wOut := fun ρ hF hρ hR => by
  obtain ⟨fl, sl, _, hwl⟩ := hl ρ hF hρ hR; have hvl := exprFitsW_val w enc l ρ hF fl
  have hfx := fun x (hx : x ∈ (l.eval ρ).take K) =>
    hf (.cons x ρ) ⟨hvl.2 x (List.mem_of_mem_take hx), hF⟩ ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩ hR
  refine ⟨⟨hK, fl, fun x hx => (hfx x hx).1⟩, ⟨?_, fun y hy => ?_⟩, trivial,
    (loopX_bound K L wf wl (l.eval ρ) sl.1 hwl (fun x hx => (hfx x hx).2.2.2)).trans hw⟩
  · dsimp only [Expr.eval]; rw [List.length_map, List.length_take]
    exact min_le_min (Nat.le_refl K) sl.1
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy; exact (hfx x hx).2.1

theorem autoExprRel_foldrB_inv {Γ t u ε R K l z f L wl wz wf wOut ae az U Pl Pz RInv}
    (hK : Fits w K)
    (hl : AutoExprOKRel w enc B opW (Γ := Γ) (t := .list t) ε R l (L, ae) Pl wl)
    (hz : AutoExprOKRel w enc B opW (t := u) ε R z az Pz wz)
    (hzLe : AbsVal.Le B u az U)
    (hzInv : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      AbsVal.Sat B w u az (z.eval ρ) → Pz ρ (z.eval ρ) → RInv ρ (z.eval ρ))
    (hf : AutoExprOKRel w enc B opW (.cons ae (.cons U ε))
      (fun ρ' => R (envTl (envTl ρ')) ∧ RInv (envTl (envTl ρ')) (ρ'.get (.succ .zero)))
      f U (fun ρ' y => RInv (envTl (envTl ρ')) y) wf)
    (hw : wl + wz + min K L * wf ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.foldrB K l z f) U RInv wOut := fun ρ hF hρ hR => by
  obtain ⟨fl, sl, _, hwl⟩ := hl ρ hF hρ hR; obtain ⟨fz, sz, pz, hwz⟩ := hz ρ hF hρ hR
  have hvl := exprFitsW_val w enc l ρ hF fl; have hvz := exprFitsW_val w enc z ρ hF fz
  have hStep : ∀ (ys : List t.denote),
      (∀ x ∈ ys, ValFitsW w enc t x ∧ AbsVal.Sat B w t ae x) →
      (ValFitsW w enc u (ys.foldr (fun y acc => f.eval (.cons y (.cons acc ρ))) (z.eval ρ)) ∧
       AbsVal.Sat B w u U (ys.foldr (fun y acc => f.eval (.cons y (.cons acc ρ))) (z.eval ρ)) ∧
       RInv ρ (ys.foldr (fun y acc => f.eval (.cons y (.cons acc ρ))) (z.eval ρ)) ∧
       foldrX (fun y acc => f.eval (.cons y (.cons acc ρ)))
         (fun y acc => exprWork opW f (.cons y (.cons acc ρ))) ys (z.eval ρ) ≤ ys.length * wf) := by
    intro ys hys; induction ys with
    | nil => exact ⟨hvz, AbsVal.sat_mono B w u az U _ hzLe sz, hzInv ρ hF hρ hR sz pz, Nat.zero_le _⟩
    | cons x xs ih =>
        obtain ⟨hvacc, hsacc, hracc, hwx⟩ := ih fun y hy => hys y (List.mem_cons_of_mem x hy)
        obtain ⟨hvx, hsx⟩ := hys x List.mem_cons_self
        let acc := xs.foldr (fun y acc => f.eval (.cons y (.cons acc ρ))) (z.eval ρ)
        obtain ⟨ff, sf, pf, hwf⟩ := hf (.cons x (.cons acc ρ)) ⟨hvx, hvacc, hF⟩ ⟨hsx, hsacc, hρ⟩ ⟨hR, hracc⟩
        refine ⟨exprFitsW_val w enc f _ ⟨hvx, hvacc, hF⟩ ff, sf, pf, ?_⟩
        simp only [foldrX, List.length_cons, Nat.succ_mul]
        exact (Nat.add_le_add hwf hwx).trans (Nat.le_of_eq (Nat.add_comm _ _))
  have hTakeAll : ∀ x ∈ (l.eval ρ).take K, ValFitsW w enc t x ∧ AbsVal.Sat B w t ae x :=
    fun x hx => ⟨hvl.2 x (List.mem_of_mem_take hx), sl.2 x (List.mem_of_mem_take hx)⟩
  have hFull := hStep ((l.eval ρ).take K) hTakeAll
  refine ⟨⟨hK, fl, fz, fun j x hx => ?_⟩, hFull.2.1, hFull.2.2.1, ?_⟩
  · obtain ⟨hvacc, hsacc, hracc, _⟩ := hStep (((l.eval ρ).take K).drop (j + 1))
      (fun y hy => hTakeAll y (List.mem_of_mem_drop hy))
    obtain ⟨hvx, hsx⟩ := hTakeAll x (List.mem_of_getElem? hx)
    let acc := (((l.eval ρ).take K).drop (j + 1)).foldr (fun y acc => f.eval (.cons y (.cons acc ρ))) (z.eval ρ)
    exact (hf (.cons x (.cons acc ρ)) ⟨hvx, hvacc, hF⟩ ⟨hsx, hsacc, hρ⟩ ⟨hR, hracc⟩).1
  · dsimp only [exprWork]
    have hlen : ((l.eval ρ).take K).length ≤ min K L := by
      rw [List.length_take]; exact min_le_min (Nat.le_refl K) sl.1
    have := hFull.2.2.2.trans (Nat.mul_le_mul_right wf hlen); omega

theorem autoExprRel_tconst {Γ t ε R a aa Pa wa}
    (ha : AutoExprOKRel w enc B opW (Γ := Γ) (t := t) ε R a aa Pa wa) :
    AutoExprOKRel w enc B opW ε R (.tconst a) aa PostTrue wa := fun ρ hF hρ hR =>
  let ⟨fa, sa, _, hwa⟩ := ha ρ hF hρ hR; ⟨fa, fun _ _ => sa, trivial, hwa⟩

theorem autoExprRel_tget {Γ t ε R m i am ai Pm Pi wm wi wOut}
    (hm : AutoExprOKRel w enc B opW (Γ := Γ) (t := .tbl t) ε R m am Pm wm)
    (hi : AutoExprOKRel w enc B opW ε R i ai Pi wi) (hw : wm + wi ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.tget m i) am PostTrue wOut := fun ρ hF hρ hR =>
  let ⟨fm, sm, _, hwm⟩ := hm ρ hF hρ hR; let ⟨fi, _, _, hwi⟩ := hi ρ hF hρ hR
  ⟨⟨fm, fi⟩, sm (i.eval ρ) (exprFitsW_val w enc i ρ hF fi), trivial,
    Nat.le_trans (Nat.add_le_add hwm hwi) hw⟩

theorem autoExprRel_tset_le {Γ t ε R m i v am av ai Pm Pi Pv wm wi wv wOut}
    (hm : AutoExprOKRel w enc B opW (Γ := Γ) (t := .tbl t) ε R m am Pm wm)
    (hi : AutoExprOKRel w enc B opW ε R i ai Pi wi)
    (hv : AutoExprOKRel w enc B opW ε R v av Pv wv)
    (hle : AbsVal.Le B t av am) (hw : wm + wi + wv ≤ wOut) :
    AutoExprOKRel w enc B opW ε R (.tset m i v) am PostTrue wOut := fun ρ hF hρ hR => by
  obtain ⟨fm, sm, _, hwm⟩ := hm ρ hF hρ hR; obtain ⟨fi, _, _, hwi⟩ := hi ρ hF hρ hR
  obtain ⟨fv, sv, _, hwv⟩ := hv ρ hF hρ hR
  refine ⟨⟨fm, fi, fv⟩, fun j hj => ?_, trivial,
    Nat.le_trans (Nat.add_le_add (Nat.add_le_add hwm hwi) hwv) hw⟩
  dsimp only [Expr.eval]; split
  · exact AbsVal.sat_mono B w t av am _ hle sv
  · exact sm j hj

theorem autoExprRel_renameM {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {ε : AbsEnv B Γ} {ε' : AbsEnv B Δ}
    {R R' e U P P' we}
    (hξ : ∀ ⦃u⦄ (v : Var Γ u), AbsVal.Le B u (AbsEnv.get B ε' (ξ v)) (AbsEnv.get B ε v))
    (hR : ∀ ρ', EnvFitsW w enc ρ' → AbsEnv.Sat B w ε' ρ' → R' ρ' → R (pullEnv ρ' ξ))
    (hP : ∀ ρ' y, EnvFitsW w enc ρ' → AbsEnv.Sat B w ε' ρ' → R' ρ' →
      AbsVal.Sat B w t U y → P (pullEnv ρ' ξ) y → P' ρ' y)
    (he : AutoExprOKRel w enc B opW ε R e U P we) :
    AutoExprOKRel w enc B opW ε' R' (e.renameM ξ) U P' we := fun ρ' hF' hρ' hR' => by
  obtain ⟨fe, se, pe, hwe⟩ :=
    he (pullEnv ρ' ξ) (pullEnv_fitsW ρ' hF' ξ) (pullEnv_sat ρ' hρ' ε ξ hξ) (hR ρ' hF' hρ' hR')
  have hmatch : ∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = (pullEnv ρ' ξ).get v :=
    fun _ v => (pullEnv_get ρ' ξ v).symm
  have hev : (e.renameM ξ).eval ρ' = e.eval (pullEnv ρ' ξ) := Expr.renameM_eval e hmatch
  exact ⟨(exprFitsW_renameM w enc e ξ (pullEnv ρ' ξ) ρ' hmatch).2 fe,
    by rw [hev]; exact se, by rw [hev]; exact hP ρ' _ hF' hρ' hR' se pe,
    by rw [exprWork_renameM opW e ξ (pullEnv ρ' ξ) ρ' hmatch]; exact hwe⟩

end ExprRelRules

/-! ## §6. Complete 13-`Comp` Work-Normalized, Path-Refining, Relational Rules (`autoOKRelAcc_*`) -/

section CompRelRules

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  {w : Nat} {enc : (b : S.Base) → S.den b → List Bool} {B : BaseAbs S enc}
  {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD O I}

theorem autoOKRelAcc_ret {Γ t ε R e Ue U Pe P we used cap}
    (he : AutoExprOKRel w enc B W.f (Γ := Γ) (t := t) ε R e Ue Pe we)
    (hle : AbsVal.Le B t Ue U)
    (hP : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      AbsVal.Sat B w t Ue (e.eval ρ) → Pe ρ (e.eval ρ) → P ρ (e.eval ρ))
    (hw : used + we ≤ cap) :
    AutoOKRelAcc w enc B A Q W ε R (.ret e) U P used cap := fun ρ hF hρ hR => by
  obtain ⟨fe, se, pe, hwe⟩ := he ρ hF hρ hR
  refine ⟨fe, fun y hy => ?_, trivial, Nat.le_trans (Nat.add_le_add_left hwe used) hw⟩
  dsimp only [wireEval] at hy; cases mem_gsupp_pure hy
  exact ⟨AbsVal.sat_mono B w t Ue U _ hle se, hP ρ hF hρ hR se pe⟩

theorem autoOKRelAcc_ret_pair_check {Γ t u ε R e₁ e₂ V₁ V₂ P₁ P₂ P w₁ w₂ wPair used cap}
    (h₁ : AutoExprOKRel w enc B W.f (Γ := Γ) (t := t) ε R e₁ V₁ P₁ w₁)
    (h₂ : AutoExprOKRel w enc B W.f (t := u) ε R e₂ V₂ P₂ w₂)
    (hP : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      AbsVal.Sat B w t V₁ (e₁.eval ρ) → P₁ ρ (e₁.eval ρ) →
      AbsVal.Sat B w u V₂ (e₂.eval ρ) → P₂ ρ (e₂.eval ρ) → P ρ (e₁.eval ρ, e₂.eval ρ))
    (hPair : w₁ + w₂ ≤ wPair) (hw : used + wPair ≤ cap) :
    AutoOKRelAcc w enc B A Q W ε R (.ret (.pair e₁ e₂)) (V₁, V₂) P used cap :=
  autoOKRelAcc_ret (autoExprRel_pair_rel h₁ h₂ hP hPair)
    (AbsVal.le_refl B (.prod t u) (V₁, V₂)) (fun _ _ _ _ _ hp => hp) hw

theorem autoOKRelAcc_query_acc (G : IfAbsHooks I B) (hQ : G.QuerySound w A Q W.q) (g : I.Tag)
    {Γ ε R e a Pe U P we used cap}
    (he : AutoExprOKRel w enc B W.f (Γ := Γ) ε R e a Pe we)
    (out : AbsVal B (I.cod g)) (qw : Nat) (hdom : G.qDomCond g a)
    (hout : G.ansVal g a = out) (hwork : G.qWork g a = qw)
    (hcap : AbsVal.Caps B w (I.cod g) out) (hle : AbsVal.Le B (I.cod g) out U)
    (hP : ∀ ρ y, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      A g (e.eval ρ) y → AbsVal.Sat B w (I.cod g) out y → P ρ y)
    (hw : used + (we + qw) ≤ cap) :
    AutoOKRelAcc w enc B A Q W ε R (.query g e) U P used cap := fun ρ hF hρ hR => by
  obtain ⟨fe, se, _, hwe⟩ := he ρ hF hρ hR
  obtain ⟨hqd, hwq, hans⟩ := hQ g a (e.eval ρ) (exprFitsW_val w enc e ρ hF fe) se hdom
  rw [hout] at hans; rw [hwork] at hwq
  refine ⟨⟨fe, fun y hy => valFitsW_of_sat B w _ out y hcap (hans y hy)⟩, fun y hy => ?_,
    hqd, Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add hwe hwq) used) hw⟩
  have hyA := gsupp_query_inr_subset A g _ hy; have hsy := hans y hyA
  exact ⟨AbsVal.sat_mono B w _ out U y hle hsy, hP ρ y hF hρ hR hyA hsy⟩

theorem autoOKRelAcc_sample_acc (G : IfAbsHooks I B) (hS : G.SmpSound w W.s) (s : I.smp.Samp)
    {Γ ε R e a Pe U P we used cap}
    (he : AutoExprOKRel w enc B W.f (Γ := Γ) ε R e a Pe we)
    (out : AbsVal B (I.smp.sTy s)) (sw : Nat) (hcond : G.smpCond s a)
    (hout : G.smpVal s a = out) (hwork : G.smpWork s a = sw)
    (hcap : AbsVal.Caps B w (I.smp.sTy s) out) (hle : AbsVal.Le B (I.smp.sTy s) out U)
    (hP : ∀ ρ y, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      y ∈ support (I.smp.samp s (e.eval ρ)) → AbsVal.Sat B w (I.smp.sTy s) out y → P ρ y)
    (hw : used + (we + sw) ≤ cap) :
    AutoOKRelAcc w enc B A Q W ε R (.sample s e) U P used cap := fun ρ hF hρ hR => by
  obtain ⟨fe, se, _, hwe⟩ := he ρ hF hρ hR
  obtain ⟨hsat, hws⟩ := hS s a (e.eval ρ) (exprFitsW_val w enc e ρ hF fe) se hcond
  rw [hout] at hsat; rw [hwork] at hws
  refine ⟨⟨fe, fun y hy => valFitsW_of_sat B w _ out y hcap (hsat y hy)⟩, fun y hy => ?_,
    trivial, Nat.le_trans (Nat.add_le_add_left (Nat.add_le_add hwe hws) used) hw⟩
  have hyS := gsupp_coins_subset A _ hy; have hsy := hsat y hyS
  exact ⟨AbsVal.sat_mono B w _ out U y hle hsy, hP ρ y hF hρ hR hyS hsy⟩

theorem autoOKRelAcc_bind_val {Γ a t ε R c k Ua U Pc Rk P wc used used' cap}
    (hc : AutoOKRel w enc B A Q W (Γ := Γ) (t := a) ε R c Ua Pc wc)
    (hRk : ∀ ρ x, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      x ∈ gsupp I A (wireEval c ρ) → AbsVal.Sat B w a Ua x → Pc ρ x → Rk (.cons x ρ))
    (hused : used + wc ≤ used') (hcap_le : used' ≤ cap)
    (hk : AutoOKRelAcc w enc B A Q W (t := t) (.cons Ua ε) Rk k U
      (fun ρ' y => P (envTl ρ') y) used' cap) :
    AutoOKRelAcc w enc B A Q W ε R (.bind c k) U P used cap := fun ρ hF hρ hR => by
  obtain ⟨fc, sc, qc, hwc⟩ := hc ρ hF hρ hR
  have hkv : ∀ x (hx : x ∈ gsupp I A (wireEval c ρ)),
      ValFitsW w enc a x ∧ compFitsW w enc A k (.cons x ρ) ∧
      (∀ y ∈ gsupp I A (wireEval k (.cons x ρ)), AbsVal.Sat B w t U y ∧ P ρ y) ∧
      compQFit A Q k (.cons x ρ) ∧ used' + dynX A W k (.cons x ρ) ≤ cap := fun x hx =>
    let hvx := compFitsW_val w enc A c ρ hF fc x hx
    let hsc := sc x hx
    let ⟨fk, sk, qk, hwk⟩ := hk (.cons x ρ) ⟨hvx, hF⟩ ⟨hsc.1, hρ⟩ (hRk ρ x hF hρ hR hx hsc.1 hsc.2)
    ⟨hvx, fk, sk, qk, hwk⟩
  refine ⟨⟨fc, fun x hx => ⟨(hkv x hx).1, (hkv x hx).2.1⟩⟩, fun y hy => ?_,
    ⟨qc, fun x hx => (hkv x hx).2.2.2.1⟩, ?_⟩
  · obtain ⟨x, hx, hyk⟩ := mem_gsupp_bind hy; exact (hkv x hx).2.2.1 y hyk
  · dsimp only [dynX]
    have hsup : sSup ((fun x => dynX A W k (.cons x ρ)) '' gsupp I A (wireEval c ρ)) ≤ cap - used' :=
      csSup_le' (by rintro _ ⟨x, hx, rfl⟩; dsimp only; have := (hkv x hx).2.2.2.2; omega)
    omega

theorem autoOKRelAcc_bind_ret_acc {Γ a t ε R e k Ue U Pe Rk P we used used' cap}
    (he : AutoExprOKRel w enc B W.f (Γ := Γ) (t := a) ε R e Ue Pe we)
    (hRk : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      AbsVal.Sat B w a Ue (e.eval ρ) → Pe ρ (e.eval ρ) → Rk (.cons (e.eval ρ) ρ))
    (hused : used + we ≤ used')
    (hk : AutoOKRelAcc w enc B A Q W (t := t) (.cons Ue ε) Rk k U
      (fun ρ' y => P (envTl ρ') y) used' cap) :
    AutoOKRelAcc w enc B A Q W ε R (.bind (.ret e) k) U P used cap := fun ρ hF hρ hR => by
  obtain ⟨fe, se, pe, hwe⟩ := he ρ hF hρ hR; have hve := exprFitsW_val w enc e ρ hF fe
  obtain ⟨fk, sk, qk, hwk⟩ := hk (.cons (e.eval ρ) ρ) ⟨hve, hF⟩ ⟨se, hρ⟩ (hRk ρ hF hρ hR se pe)
  refine ⟨⟨fe, fun x hx => by cases mem_gsupp_pure hx; exact ⟨hve, fk⟩⟩,
    fun y hy => by obtain ⟨x, hx, hyk⟩ := mem_gsupp_bind hy; cases mem_gsupp_pure hx; exact sk y hyk,
    ⟨trivial, fun x hx => by cases mem_gsupp_pure hx; exact qk⟩, ?_⟩
  dsimp only [dynX]
  have hsup : sSup ((fun x => dynX A W k (.cons x ρ)) '' gsupp I A (pure (e.eval ρ))) ≤
      dynX A W k (.cons (e.eval ρ) ρ) :=
    csSup_le' (by rintro _ ⟨x, hx, rfl⟩; cases mem_gsupp_pure hx; exact Nat.le_refl _)
  exact used_add_le hwe hused (Nat.le_trans (Nat.add_le_add_left hsup used') hwk)

theorem autoOKRelAcc_bind_query_acc (G : IfAbsHooks I B) (hQ : G.QuerySound w A Q W.q) (g : I.Tag)
    {Γ t ε R e k a Pe Rk U P we used used' cap}
    (he : AutoExprOKRel w enc B W.f (Γ := Γ) ε R e a Pe we)
    (out : AbsVal B (I.cod g)) (qw : Nat) (hdom : G.qDomCond g a)
    (hout : G.ansVal g a = out) (hwork : G.qWork g a = qw) (hcap : AbsVal.Caps B w (I.cod g) out)
    (hRk : ∀ ρ x, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      A g (e.eval ρ) x → AbsVal.Sat B w (I.cod g) out x → Rk (.cons x ρ))
    (hused : used + (we + qw) ≤ used') (hcap_le : used' ≤ cap)
    (hk : AutoOKRelAcc w enc B A Q W (t := t) (.cons out ε) Rk k U
      (fun ρ' y => P (envTl ρ') y) used' cap) :
    AutoOKRelAcc w enc B A Q W ε R (.bind (.query g e) k) U P used cap :=
  autoOKRelAcc_bind_val
    (autoOKRel_of_acc (autoOKRelAcc_query_acc G hQ g he out qw hdom hout hwork hcap
      (AbsVal.le_refl B _ out) (fun _ _ _ _ _ hyA _ => hyA) (Nat.le_of_eq (Nat.zero_add _))))
    (fun ρ x hF hρ hR _ hsx hAx => hRk ρ x hF hρ hR hAx hsx) hused hcap_le hk

theorem autoOKRelAcc_bind_sample_acc (G : IfAbsHooks I B) (hS : G.SmpSound w W.s) (s : I.smp.Samp)
    {Γ t ε R e k a Pe Rk U P we used used' cap}
    (he : AutoExprOKRel w enc B W.f (Γ := Γ) ε R e a Pe we)
    (out : AbsVal B (I.smp.sTy s)) (sw : Nat) (hcond : G.smpCond s a)
    (hout : G.smpVal s a = out) (hwork : G.smpWork s a = sw)
    (hcap : AbsVal.Caps B w (I.smp.sTy s) out)
    (hRk : ∀ ρ x, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      x ∈ support (I.smp.samp s (e.eval ρ)) → AbsVal.Sat B w (I.smp.sTy s) out x → Rk (.cons x ρ))
    (hused : used + (we + sw) ≤ used') (hcap_le : used' ≤ cap)
    (hk : AutoOKRelAcc w enc B A Q W (t := t) (.cons out ε) Rk k U
      (fun ρ' y => P (envTl ρ') y) used' cap) :
    AutoOKRelAcc w enc B A Q W ε R (.bind (.sample s e) k) U P used cap :=
  autoOKRelAcc_bind_val
    (autoOKRel_of_acc (autoOKRelAcc_sample_acc G hS s he out sw hcond hout hwork hcap
      (AbsVal.le_refl B _ out) (fun _ _ _ _ _ hyS _ => hyS) (Nat.le_of_eq (Nat.zero_add _))))
    (fun ρ x hF hρ hR _ hsx hSx => hRk ρ x hF hρ hR hSx hsx) hused hcap_le hk

private theorem ite_comp_core {Γ t ε R} {b : Expr O Γ .bool} {c d : Comp O I Γ t}
    {U P wb used used' cap}
    (hb : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      exprFitsW w enc b ρ ∧ exprWork W.f b ρ ≤ wb)
    (hused : used + wb ≤ used')
    (hc : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ → b.eval ρ = true →
      compFitsW w enc A c ρ ∧
      (∀ y ∈ gsupp I A (wireEval c ρ), AbsVal.Sat B w t U y ∧ P ρ y) ∧
      compQFit A Q c ρ ∧ used' + dynX A W c ρ ≤ cap)
    (hd : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ → b.eval ρ = false →
      compFitsW w enc A d ρ ∧
      (∀ y ∈ gsupp I A (wireEval d ρ), AbsVal.Sat B w t U y ∧ P ρ y) ∧
      compQFit A Q d ρ ∧ used' + dynX A W d ρ ≤ cap) :
    AutoOKRelAcc w enc B A Q W ε R (.ite b c d) U P used cap := fun ρ hF hρ hR => by
  obtain ⟨fb, hwb⟩ := hb ρ hF hρ hR
  cases hbv : b.eval ρ with
  | true =>
      obtain ⟨fc, sc, qc, hwc⟩ := hc ρ hF hρ hR hbv
      exact ⟨⟨fb, by rw [hbv]; exact fc⟩,
        fun y hy => by dsimp only [wireEval] at hy; rw [hbv] at hy; exact sc y hy,
        by dsimp only [compQFit]; rw [hbv]; exact qc,
        by dsimp only [dynX]; rw [hbv]; simp only [↓reduceIte]; exact used_add_le hwb hused hwc⟩
  | false =>
      obtain ⟨fd, sd, qd, hwd⟩ := hd ρ hF hρ hR hbv
      exact ⟨⟨fb, by rw [hbv]; exact fd⟩,
        fun y hy => by dsimp only [wireEval] at hy; rw [hbv] at hy; exact sd y hy,
        by dsimp only [compQFit]; rw [hbv]; exact qd,
        by dsimp only [dynX]; rw [hbv]; simp only [Bool.false_eq_true, ↓reduceIte]
           exact used_add_le hwb hused hwd⟩

theorem autoOKRelAcc_ite_bot {Γ t ε R b c d Pb U P wb used cap}
    (hb : AutoExprOKRel w enc B W.f (Γ := Γ) ε R b BoolAbs.bot Pb wb) :
    AutoOKRelAcc w enc B A Q W ε R (.ite b c d : Comp O I Γ t) U P used cap := fun ρ hF hρ hR =>
  False.elim (hb ρ hF hρ hR).2.1

theorem autoOKRelAcc_ite_tt_acc {Γ t ε R b c d Pb Rc U P wb used used' cap}
    (hb : AutoExprOKRel w enc B W.f (Γ := Γ) ε R b BoolAbs.tt Pb wb)
    (hRc : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ → b.eval ρ = true → Rc ρ)
    (hused : used + wb ≤ used')
    (hc : AutoOKRelAcc w enc B A Q W (t := t) ε Rc c U P used' cap) :
    AutoOKRelAcc w enc B A Q W ε R (.ite b c d) U P used cap :=
  ite_comp_core (fun ρ hF hρ hR => let ⟨fb, _, _, hwb⟩ := hb ρ hF hρ hR; ⟨fb, hwb⟩) hused
    (fun ρ hF hρ hR hbt => hc ρ hF hρ (hRc ρ hF hρ hR hbt))
    (fun ρ hF hρ hR hbf => by have : b.eval ρ = true := (hb ρ hF hρ hR).2.1; rw [hbf] at this; cases this)

theorem autoOKRelAcc_ite_ff_acc {Γ t ε R b c d Pb Rd U P wb used used' cap}
    (hb : AutoExprOKRel w enc B W.f (Γ := Γ) ε R b BoolAbs.ff Pb wb)
    (hRd : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ → b.eval ρ = false → Rd ρ)
    (hused : used + wb ≤ used')
    (hd : AutoOKRelAcc w enc B A Q W (t := t) ε Rd d U P used' cap) :
    AutoOKRelAcc w enc B A Q W ε R (.ite b c d) U P used cap :=
  ite_comp_core (fun ρ hF hρ hR => let ⟨fb, _, _, hwb⟩ := hb ρ hF hρ hR; ⟨fb, hwb⟩) hused
    (fun ρ hF hρ hR hbt => by have : b.eval ρ = false := (hb ρ hF hρ hR).2.1; rw [hbt] at this; cases this)
    (fun ρ hF hρ hR hbf => hd ρ hF hρ (hRd ρ hF hρ hR hbf))

theorem autoOKRelAcc_ite_acc {Γ t ε R b c d bt Pb Rc Rd U P wb used used' cap}
    (hb : AutoExprOKRel w enc B W.f (Γ := Γ) ε R b bt Pb wb)
    (hRc : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ → b.eval ρ = true → Rc ρ)
    (hRd : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ → b.eval ρ = false → Rd ρ)
    (hused : used + wb ≤ used')
    (hc : AutoOKRelAcc w enc B A Q W (t := t) ε Rc c U P used' cap)
    (hd : AutoOKRelAcc w enc B A Q W ε Rd d U P used' cap) :
    AutoOKRelAcc w enc B A Q W ε R (.ite b c d) U P used cap :=
  ite_comp_core (fun ρ hF hρ hR => let ⟨fb, _, _, hwb⟩ := hb ρ hF hρ hR; ⟨fb, hwb⟩) hused
    (fun ρ hF hρ hR hbt => hc ρ hF hρ (hRc ρ hF hρ hR hbt))
    (fun ρ hF hρ hR hbf => hd ρ hF hρ (hRd ρ hF hρ hR hbf))

theorem autoOKRelAcc_ite_lt_nat_extract {Γ a t ε R Rc Rd lhs v p k al Pl wl c d U P used used' cap}
    (hex : extractPathVar (O := O) (Γ := Γ) lhs = some ⟨a, v, p⟩)
    (hlhs : AutoExprOKRel w enc B W.f ε R lhs al Pl wl) (hk : Fits w k)
    (hRc : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ → p.eval (ρ.get v) < k → Rc ρ)
    (hRd : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ → ¬ p.eval (ρ.get v) < k → Rd ρ)
    (hused : used + wl ≤ used')
    (hc : AutoOKRelAcc w enc B A Q W (t := t)
      (AutoAbsInt.RefinedAnalyzer.AbsEnv.refineNatLt B ε v p k) Rc c U P used' cap)
    (hd : AutoOKRelAcc w enc B A Q W ε Rd d U P used' cap) :
    AutoOKRelAcc w enc B A Q W ε R (.ite (.lt lhs (.nat k)) c d) U P used cap :=
  ite_comp_core
    (fun ρ hF hρ hR => let ⟨fl, _, _, hwl⟩ := hlhs ρ hF hρ hR
      ⟨⟨fl, hk⟩, by dsimp only [exprWork]; rw [Nat.add_zero]; exact hwl⟩)
    hused
    (fun ρ hF hρ hR hbt => by
      dsimp only [Expr.eval] at hbt; rw [extractPathVar_eval lhs hex ρ] at hbt
      have hlt : p.eval (ρ.get v) < k := of_decide_eq_true hbt
      exact hc ρ hF (AutoAbsInt.RefinedAnalyzer.AbsEnv.sat_refineNatLt B w ε v p k ρ hρ hlt)
        (hRc ρ hF hρ hR hlt))
    (fun ρ hF hρ hR hbf => by
      dsimp only [Expr.eval] at hbf; rw [extractPathVar_eval lhs hex ρ] at hbf
      exact hd ρ hF hρ (hRd ρ hF hρ hR (of_decide_eq_false hbf)))

private theorem caseOpt_comp_core {Γ a t ε R} {e : Expr O Γ (.opt a)} {n : Comp O I Γ t}
    {s : Comp O I (a :: Γ) t} {tg ae Pe U P we used used' cap}
    (he : AutoExprOKRel w enc B W.f ε R e (tg, ae) Pe we) (hused : used + we ≤ used')
    (hn : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      e.eval ρ = none → AbsVal.Sat B w (.opt a) (tg, ae) none →
      compFitsW w enc A n ρ ∧
      (∀ y ∈ gsupp I A (wireEval n ρ), AbsVal.Sat B w t U y ∧ P ρ y) ∧
      compQFit A Q n ρ ∧ used' + dynX A W n ρ ≤ cap)
    (hs : ∀ ρ v, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      e.eval ρ = some v → ValFitsW w enc a v →
      AbsVal.Sat B w (.opt a) (tg, ae) (some v) →
      compFitsW w enc A s (.cons v ρ) ∧
      (∀ y ∈ gsupp I A (wireEval s (.cons v ρ)), AbsVal.Sat B w t U y ∧ P ρ y) ∧
      compQFit A Q s (.cons v ρ) ∧ used' + dynX A W s (.cons v ρ) ≤ cap) :
    AutoOKRelAcc w enc B A Q W ε R (.caseOpt e n s) U P used cap := fun ρ hF hρ hR => by
  obtain ⟨fe, se, _, hwe⟩ := he ρ hF hρ hR; have hve := exprFitsW_val w enc e ρ hF fe
  cases hx : e.eval ρ with
  | none =>
      rw [hx] at se; obtain ⟨fn, sn, qn, hwn⟩ := hn ρ hF hρ hR hx se
      exact ⟨⟨fe, by rw [hx]; exact fn⟩,
        fun y hy => by dsimp only [wireEval] at hy; rw [hx] at hy; exact sn y hy,
        by dsimp only [compQFit]; rw [hx]; exact qn,
        by dsimp only [dynX]; rw [hx]; dsimp only [Option.elim]; exact used_add_le hwe hused hwn⟩
  | some v =>
      rw [hx] at se hve; obtain ⟨fs, ss, qs, hws⟩ := hs ρ v hF hρ hR hx hve se
      exact ⟨⟨fe, by rw [hx]; exact fs⟩,
        fun y hy => by dsimp only [wireEval] at hy; rw [hx] at hy; exact ss y hy,
        by dsimp only [compQFit]; rw [hx]; exact qs,
        by dsimp only [dynX]; rw [hx]; dsimp only [Option.elim]; exact used_add_le hwe hused hws⟩

theorem autoOKRelAcc_caseOpt_bot {Γ a t ε R e n s ae Pe U P we used cap}
    (he : AutoExprOKRel w enc B W.f (Γ := Γ) (t := .opt a) ε R e (.bot, ae) Pe we) :
    AutoOKRelAcc w enc B A Q W ε R (.caseOpt e n s : Comp O I Γ t) U P used cap :=
  caseOpt_comp_core he (Nat.le_refl _) (fun _ _ _ _ _ se => False.elim se)
    (fun _ _ _ _ _ _ _ se => False.elim se)

theorem autoOKRelAcc_caseOpt_none_acc {Γ a t ε R Rn e n s ae Pe U P we used used' cap}
    (he : AutoExprOKRel w enc B W.f (Γ := Γ) (t := .opt a) ε R e (.none, ae) Pe we)
    (hRn : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ → e.eval ρ = none → Rn ρ)
    (hused : used + we ≤ used')
    (hn : AutoOKRelAcc w enc B A Q W (t := t) ε Rn n U P used' cap) :
    AutoOKRelAcc w enc B A Q W ε R (.caseOpt e n s) U P used cap :=
  caseOpt_comp_core he hused (fun ρ hF hρ hR hx _ => hn ρ hF hρ (hRn ρ hF hρ hR hx))
    (fun _ _ _ _ _ _ _ se => False.elim se)

theorem autoOKRelAcc_caseOpt_some_acc {Γ a t ε R Rs e n s ae Pe U P we used used' cap}
    (he : AutoExprOKRel w enc B W.f (Γ := Γ) (t := .opt a) ε R e (.some, ae) Pe we)
    (hRs : ∀ ρ x, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      e.eval ρ = some x → AbsVal.Sat B w a ae x → Rs (.cons x ρ))
    (hused : used + we ≤ used')
    (hs : AutoOKRelAcc w enc B A Q W (t := t) (.cons ae ε) Rs s U
      (fun ρ' y => P (envTl ρ') y) used' cap) :
    AutoOKRelAcc w enc B A Q W ε R (.caseOpt e n s) U P used cap :=
  caseOpt_comp_core he hused (fun _ _ _ _ _ se => False.elim se)
    (fun ρ v hF hρ hR hx hve se => hs (.cons v ρ) ⟨hve, hF⟩ ⟨se, hρ⟩ (hRs ρ v hF hρ hR hx se))

theorem autoOKRelAcc_caseOpt_acc {Γ a t ε R Rn Rs e n s tg ae Pe U P we used used' cap}
    (he : AutoExprOKRel w enc B W.f (Γ := Γ) (t := .opt a) ε R e (tg, ae) Pe we)
    (hRn : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ → e.eval ρ = none → Rn ρ)
    (hRs : ∀ ρ x, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      e.eval ρ = some x → AbsVal.Sat B w a ae x → Rs (.cons x ρ))
    (hused : used + we ≤ used')
    (hn : AutoOKRelAcc w enc B A Q W (t := t) ε Rn n U P used' cap)
    (hs : AutoOKRelAcc w enc B A Q W (.cons ae ε) Rs s U (fun ρ' y => P (envTl ρ') y) used' cap) :
    AutoOKRelAcc w enc B A Q W ε R (.caseOpt e n s) U P used cap :=
  caseOpt_comp_core he hused (fun ρ hF hρ hR hx _ => hn ρ hF hρ (hRn ρ hF hρ hR hx))
    (fun ρ v hF hρ hR hx hve se => by
      have hsae : AbsVal.Sat B w a ae v := by cases tg <;> simp [AbsVal.Sat] at se <;> exact se
      exact hs (.cons v ρ) ⟨hve, hF⟩ ⟨hsae, hρ⟩ (hRs ρ v hF hρ hR hx hsae))

private theorem caseSum_comp_core {Γ a b t ε R} {e : Expr O Γ (.sum a b)}
    {l : Comp O I (a :: Γ) t} {r : Comp O I (b :: Γ) t} {tg al ar Pe U P we used used' cap}
    (he : AutoExprOKRel w enc B W.f ε R e (tg, al, ar) Pe we) (hused : used + we ≤ used')
    (hl : ∀ ρ x, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      e.eval ρ = .inl x → ValFitsW w enc a x →
      AbsVal.Sat B w (.sum a b) (tg, al, ar) (.inl x) →
      compFitsW w enc A l (.cons x ρ) ∧
      (∀ y ∈ gsupp I A (wireEval l (.cons x ρ)), AbsVal.Sat B w t U y ∧ P ρ y) ∧
      compQFit A Q l (.cons x ρ) ∧ used' + dynX A W l (.cons x ρ) ≤ cap)
    (hr : ∀ ρ y, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      e.eval ρ = .inr y → ValFitsW w enc b y →
      AbsVal.Sat B w (.sum a b) (tg, al, ar) (.inr y) →
      compFitsW w enc A r (.cons y ρ) ∧
      (∀ z ∈ gsupp I A (wireEval r (.cons y ρ)), AbsVal.Sat B w t U z ∧ P ρ z) ∧
      compQFit A Q r (.cons y ρ) ∧ used' + dynX A W r (.cons y ρ) ≤ cap) :
    AutoOKRelAcc w enc B A Q W ε R (.caseSum e l r) U P used cap := fun ρ hF hρ hR => by
  obtain ⟨fe, se, _, hwe⟩ := he ρ hF hρ hR; have hve := exprFitsW_val w enc e ρ hF fe
  cases hx : e.eval ρ with
  | inl x =>
      rw [hx] at se hve; obtain ⟨fl, sl, ql, hwl⟩ := hl ρ x hF hρ hR hx hve se
      exact ⟨⟨fe, by rw [hx]; exact fl⟩,
        fun y hy => by dsimp only [wireEval] at hy; rw [hx] at hy; exact sl y hy,
        by dsimp only [compQFit]; rw [hx]; exact ql,
        by dsimp only [dynX]; rw [hx]; dsimp only [Sum.elim]; exact used_add_le hwe hused hwl⟩
  | inr y =>
      rw [hx] at se hve; obtain ⟨fr, sr, qr, hwr⟩ := hr ρ y hF hρ hR hx hve se
      exact ⟨⟨fe, by rw [hx]; exact fr⟩,
        fun z hz => by dsimp only [wireEval] at hz; rw [hx] at hz; exact sr z hz,
        by dsimp only [compQFit]; rw [hx]; exact qr,
        by dsimp only [dynX]; rw [hx]; dsimp only [Sum.elim]; exact used_add_le hwe hused hwr⟩

theorem autoOKRelAcc_caseSum_bot {Γ a b t ε R e l r al ar Pe U P we used cap}
    (he : AutoExprOKRel w enc B W.f (Γ := Γ) (t := .sum a b) ε R e (.bot, al, ar) Pe we) :
    AutoOKRelAcc w enc B A Q W ε R (.caseSum e l r : Comp O I Γ t) U P used cap :=
  caseSum_comp_core he (Nat.le_refl _) (fun _ _ _ _ _ _ _ se => False.elim se)
    (fun _ _ _ _ _ _ _ se => False.elim se)

theorem autoOKRelAcc_caseSum_inl_acc {Γ a b t ε R Rl e l r al ar Pe U P we used used' cap}
    (he : AutoExprOKRel w enc B W.f (Γ := Γ) (t := .sum a b) ε R e (.inl, al, ar) Pe we)
    (hRl : ∀ ρ x, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      e.eval ρ = .inl x → AbsVal.Sat B w a al x → Rl (.cons x ρ))
    (hused : used + we ≤ used')
    (hl : AutoOKRelAcc w enc B A Q W (t := t) (.cons al ε) Rl l U
      (fun ρ' y => P (envTl ρ') y) used' cap) :
    AutoOKRelAcc w enc B A Q W ε R (.caseSum e l r) U P used cap :=
  caseSum_comp_core he hused
    (fun ρ x hF hρ hR hx hve se => hl (.cons x ρ) ⟨hve, hF⟩ ⟨se, hρ⟩ (hRl ρ x hF hρ hR hx se))
    (fun _ _ _ _ _ _ _ se => False.elim se)

theorem autoOKRelAcc_caseSum_inr_acc {Γ a b t ε R Rr e l r al ar Pe U P we used used' cap}
    (he : AutoExprOKRel w enc B W.f (Γ := Γ) (t := .sum a b) ε R e (.inr, al, ar) Pe we)
    (hRr : ∀ ρ y, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      e.eval ρ = .inr y → AbsVal.Sat B w b ar y → Rr (.cons y ρ))
    (hused : used + we ≤ used')
    (hr : AutoOKRelAcc w enc B A Q W (t := t) (.cons ar ε) Rr r U
      (fun ρ' y => P (envTl ρ') y) used' cap) :
    AutoOKRelAcc w enc B A Q W ε R (.caseSum e l r) U P used cap :=
  caseSum_comp_core he hused (fun _ _ _ _ _ _ _ se => False.elim se)
    (fun ρ y hF hρ hR hx hve se => hr (.cons y ρ) ⟨hve, hF⟩ ⟨se, hρ⟩ (hRr ρ y hF hρ hR hx se))

theorem autoOKRelAcc_caseSum_acc {Γ a b t ε R Rl Rr e l r tg al ar Pe U P we used used' cap}
    (he : AutoExprOKRel w enc B W.f (Γ := Γ) (t := .sum a b) ε R e (tg, al, ar) Pe we)
    (hRl : ∀ ρ x, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      e.eval ρ = .inl x → AbsVal.Sat B w a al x → Rl (.cons x ρ))
    (hRr : ∀ ρ y, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      e.eval ρ = .inr y → AbsVal.Sat B w b ar y → Rr (.cons y ρ))
    (hused : used + we ≤ used')
    (hl : AutoOKRelAcc w enc B A Q W (t := t) (.cons al ε) Rl l U
      (fun ρ' y => P (envTl ρ') y) used' cap)
    (hr : AutoOKRelAcc w enc B A Q W (.cons ar ε) Rr r U (fun ρ' y => P (envTl ρ') y) used' cap) :
    AutoOKRelAcc w enc B A Q W ε R (.caseSum e l r) U P used cap :=
  caseSum_comp_core he hused
    (fun ρ x hF hρ hR hx hve se => by
      have hsal : AbsVal.Sat B w a al x := by cases tg <;> simp [AbsVal.Sat] at se <;> exact se
      exact hl (.cons x ρ) ⟨hve, hF⟩ ⟨hsal, hρ⟩ (hRl ρ x hF hρ hR hx hsal))
    (fun ρ y hF hρ hR hx hve se => by
      have hsar : AbsVal.Sat B w b ar y := by cases tg <;> simp [AbsVal.Sat] at se <;> exact se
      exact hr (.cons y ρ) ⟨hve, hF⟩ ⟨hsar, hρ⟩ (hRr ρ y hF hρ hR hx hsar))

theorem autoOKRelAcc_iter_idx_acc {Γ : List (Ty S)} {t : Ty S} {ε : AbsEnv B Γ} {R : Env Γ → Prop}
    {n : Nat} {e : Expr O Γ t} {body : Comp O I (t :: Γ) t}
    {ae U : AbsVal B t} {Pe : Env Γ → t.denote → Prop} {P : Env Γ → t.denote → Prop}
    (Inv : Nat → AbsVal B t) (RInv : Nat → Env Γ → t.denote → Prop)
    {we wb used cap : Nat}
    (hn : Fits w n) (he : AutoExprOKRel w enc B W.f ε R e ae Pe we)
    (hinit : AbsVal.Le B t ae (Inv 0))
    (hRinit : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      AbsVal.Sat B w t ae (e.eval ρ) → Pe ρ (e.eval ρ) → RInv 0 ρ (e.eval ρ))
    (hbody : ∀ k, k < n →
      AutoOKRel w enc B A Q W (.cons (Inv k) ε)
        (fun ρ' => R (envTl ρ') ∧ RInv k (envTl ρ') (ρ'.get .zero))
        body (Inv (k + 1)) (fun ρ' y => RInv (k + 1) (envTl ρ') y) wb)
    (hout : AbsVal.Le B t (Inv n) U)
    (hPout : ∀ ρ y, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      AbsVal.Sat B w t (Inv n) y → RInv n ρ y → P ρ y)
    (hw : used + (we + n * wb) ≤ cap) :
    AutoOKRelAcc w enc B A Q W ε R (.iter n e body) U P used cap := fun ρ hF hρ hR => by
  obtain ⟨fe, se, pe, hwe⟩ := he ρ hF hρ hR; have hve := exprFitsW_val w enc e ρ hF fe
  have hReach : ∀ k, k ≤ n →
      ∀ a ∈ gsupp I A (iterM (fun u => wireEval body (.cons u ρ)) k (e.eval ρ)),
        ValFitsW w enc t a ∧ AbsVal.Sat B w t (Inv k) a ∧ RInv k ρ a := by
    intro k; induction k with
    | zero =>
        intro _ a ha; cases mem_gsupp_pure ha
        exact ⟨hve, AbsVal.sat_mono B w t ae (Inv 0) _ hinit se, hRinit ρ hF hρ hR se pe⟩
    | succ k ih =>
        intro hk a ha; rw [Computational.Proofs.WordRAM.Compile.CompFitsVal.iterM_succ_right] at ha
        obtain ⟨a₀, ha₀, ha₁⟩ := mem_gsupp_bind ha
        obtain ⟨hva₀, hsa₀, hra₀⟩ := ih (Nat.le_of_succ_le hk) a₀ ha₀
        obtain ⟨fb, sb, _, _⟩ := hbody k (Nat.lt_of_succ_le hk) (.cons a₀ ρ) ⟨hva₀, hF⟩ ⟨hsa₀, hρ⟩ ⟨hR, hra₀⟩
        exact ⟨compFitsW_val w enc A body (.cons a₀ ρ) ⟨hva₀, hF⟩ fb a ha₁, sb a ha₁⟩
  refine ⟨⟨hn, fe, fun k hk a ha =>
      let ⟨hva, hsa, hra⟩ := hReach k (Nat.le_of_lt hk) a ha
      ⟨hva, (hbody k hk (.cons a ρ) ⟨hva, hF⟩ ⟨hsa, hρ⟩ ⟨hR, hra⟩).1⟩⟩,
    fun y hy => let ⟨_, hsy, hry⟩ := hReach n (Nat.le_refl n) y hy
      ⟨AbsVal.sat_mono B w t (Inv n) U y hout hsy, hPout ρ y hF hρ hR hsy hry⟩,
    fun k hk a ha => let ⟨hva, hsa, hra⟩ := hReach k (Nat.le_of_lt hk) a ha
      (hbody k hk (.cons a ρ) ⟨hva, hF⟩ ⟨hsa, hρ⟩ ⟨hR, hra⟩).2.2.1, ?_⟩
  dsimp only [dynX]
  have hsup : sSup {v | ∃ k < n, ∃ a ∈ gsupp I A
      (iterM (fun u => wireEval body (.cons u ρ)) k (e.eval ρ)),
      v = dynX A W body (.cons a ρ)} ≤ wb :=
    csSup_le' (by rintro _ ⟨k, hk, a, ha, rfl⟩
                  let ⟨hva, hsa, hra⟩ := hReach k (Nat.le_of_lt hk) a ha
                  exact (hbody k hk (.cons a ρ) ⟨hva, hF⟩ ⟨hsa, hρ⟩ ⟨hR, hra⟩).2.2.2)
  have := Nat.mul_le_mul_left n hsup; omega

theorem autoOKRelAcc_iter_const_acc {Γ t ε R n e body ae Inv U Pe P we wb used cap}
    {RInv : Env Γ → t.denote → Prop}
    (hn : Fits w n) (he : AutoExprOKRel w enc B W.f (Γ := Γ) (t := t) ε R e ae Pe we)
    (hinit : AbsVal.Le B t ae Inv)
    (hRinit : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      AbsVal.Sat B w t ae (e.eval ρ) → Pe ρ (e.eval ρ) → RInv ρ (e.eval ρ))
    (hbody : AutoOKRel w enc B A Q W (.cons Inv ε)
      (fun ρ' => R (envTl ρ') ∧ RInv (envTl ρ') (ρ'.get .zero))
      body Inv (fun ρ' y => RInv (envTl ρ') y) wb)
    (hout : AbsVal.Le B t Inv U)
    (hPout : ∀ ρ y, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      AbsVal.Sat B w t Inv y → RInv ρ y → P ρ y)
    (hw : used + (we + n * wb) ≤ cap) :
    AutoOKRelAcc w enc B A Q W ε R (.iter n e body) U P used cap :=
  autoOKRelAcc_iter_idx_acc (fun _ => Inv) (fun _ => RInv) hn he hinit hRinit
    (fun _ _ => hbody) hout hPout hw

theorem autoOKRelAcc_findM_acc {Γ t ε R K l p L wl wp used cap ae bp U Pl Pp P} (hK : Fits w K)
    (hl : AutoExprOKRel w enc B W.f (Γ := Γ) (t := .list t) ε R l (L, ae) Pl wl)
    (hp : AutoOKRel w enc B A Q W (t := .bool) (.cons ae ε) (fun ρ' => R (envTl ρ')) p bp Pp wp)
    (hout : AbsVal.Le B (.opt t) (.any, ae) U)
    (hP : ∀ ρ y, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      y ∈ gsupp I A (findML (fun x => wireEval p (.cons x ρ)) ((l.eval ρ).take K)) →
      AbsVal.Sat B w (.opt t) (.any, ae) y → P ρ y)
    (hw : used + (wl + min K L * wp) ≤ cap) :
    AutoOKRelAcc w enc B A Q W ε R (.findM K l p) U P used cap := fun ρ hF hρ hR => by
  obtain ⟨fl, sl, _, hwl⟩ := hl ρ hF hρ hR; have hvl := exprFitsW_val w enc l ρ hF fl
  have hpx := fun x (hx : x ∈ (l.eval ρ).take K) =>
    hp (.cons x ρ) ⟨hvl.2 x (List.mem_of_mem_take hx), hF⟩ ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩ hR
  refine ⟨⟨hK, fl, fun x hx => (hpx x hx).1⟩, fun y hy => ?_, fun x hx => (hpx x hx).2.2.1,
    (Nat.add_le_add_left (loopX_bound K L wp wl (l.eval ρ) sl.1 hwl
      (fun x hx => (hpx x hx).2.2.2)) used).trans hw⟩
  have hsat : AbsVal.Sat B w (.opt t) (.any, ae) y := by
    cases y with
    | none => trivial
    | some x => exact sl.2 x (List.mem_of_mem_take (gsupp_findML_mem A _ ((l.eval ρ).take K) x hy))
  exact ⟨AbsVal.sat_mono B w (.opt t) (.any, ae) U y hout hsat, hP ρ y hF hρ hR hy hsat⟩

theorem autoOKRelAcc_anyM_acc {Γ t ε R K l p L wl wp used cap ae bp U Pl Pp P} (hK : Fits w K)
    (hl : AutoExprOKRel w enc B W.f (Γ := Γ) (t := .list t) ε R l (L, ae) Pl wl)
    (hp : AutoOKRel w enc B A Q W (t := .bool) (.cons ae ε) (fun ρ' => R (envTl ρ')) p bp Pp wp)
    (hout : AbsVal.Le B .bool .top U)
    (hP : ∀ ρ y, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      y ∈ gsupp I A (anyML (fun x => wireEval p (.cons x ρ)) ((l.eval ρ).take K)) → P ρ y)
    (hw : used + (wl + min K L * wp) ≤ cap) :
    AutoOKRelAcc w enc B A Q W ε R (.anyM K l p) U P used cap := fun ρ hF hρ hR =>
  let ⟨fl, sl, _, hwl⟩ := hl ρ hF hρ hR
  let hvl := exprFitsW_val w enc l ρ hF fl
  let hpx := fun x (hx : x ∈ (l.eval ρ).take K) =>
    hp (.cons x ρ) ⟨hvl.2 x (List.mem_of_mem_take hx), hF⟩ ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩ hR
  ⟨⟨hK, fl, fun x hx => (hpx x hx).1⟩,
    fun y hy => ⟨AbsVal.sat_mono B w .bool .top U y hout trivial, hP ρ y hF hρ hR hy⟩,
    fun x hx => (hpx x hx).2.2.1,
    (Nat.add_le_add_left (loopX_bound K L wp wl (l.eval ρ) sl.1 hwl
      (fun x hx => (hpx x hx).2.2.2)) used).trans hw⟩

theorem autoOKRelAcc_mapM_acc {Γ t u ε R K l f L wl wf used cap ae au U Pl Pf P} (hK : Fits w K)
    (hl : AutoExprOKRel w enc B W.f (Γ := Γ) (t := .list t) ε R l (L, ae) Pl wl)
    (hf : AutoOKRel w enc B A Q W (t := u) (.cons ae ε) (fun ρ' => R (envTl ρ')) f au Pf wf)
    (hout : AbsVal.Le B (.list u) (min K L, au) U)
    (hP : ∀ ρ y, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      y ∈ gsupp I A (mapML (fun x => wireEval f (.cons x ρ)) ((l.eval ρ).take K)) →
      AbsVal.Sat B w (.list u) (min K L, au) y → P ρ y)
    (hw : used + (wl + min K L * wf) ≤ cap) :
    AutoOKRelAcc w enc B A Q W ε R (.mapM K l f) U P used cap := fun ρ hF hρ hR => by
  obtain ⟨fl, sl, _, hwl⟩ := hl ρ hF hρ hR; have hvl := exprFitsW_val w enc l ρ hF fl
  have hfx := fun x (hx : x ∈ (l.eval ρ).take K) =>
    hf (.cons x ρ) ⟨hvl.2 x (List.mem_of_mem_take hx), hF⟩ ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩ hR
  refine ⟨⟨hK, fl, fun x hx => (hfx x hx).1⟩, fun y hy => ?_, fun x hx => (hfx x hx).2.2.1,
    (Nat.add_le_add_left (loopX_bound K L wf wl (l.eval ρ) sl.1 hwl
      (fun x hx => (hfx x hx).2.2.2)) used).trans hw⟩
  obtain ⟨hlen, hmem⟩ := gsupp_mapML_mem A _ ((l.eval ρ).take K) y hy
  have hsat : AbsVal.Sat B w (.list u) (min K L, au) y :=
    ⟨by rw [hlen, List.length_take]; exact min_le_min (Nat.le_refl K) sl.1,
     fun z hz => let ⟨x, hx, hzx⟩ := hmem z hz; ((hfx x hx).2.1 z hzx).1⟩
  exact ⟨AbsVal.sat_mono B w (.list u) (min K L, au) U y hout hsat, hP ρ y hF hρ hR hy hsat⟩

theorem autoOKRelAcc_consumeFirstM_acc {Γ t ε R K l p mk L wl wp wmk used cap ae amk bp U Pl Pp Pmk P}
    (hK : Fits w K)
    (hl : AutoExprOKRel w enc B W.f (Γ := Γ) (t := .list t) ε R l (L, ae) Pl wl)
    (hp : AutoOKRel w enc B A Q W (t := .bool) (.cons ae ε) (fun ρ' => R (envTl ρ')) p bp Pp wp)
    (hmk : AutoExprOKRel w enc B W.f (.cons ae ε) (fun ρ' => R (envTl ρ')) mk amk Pmk wmk)
    (hleMk : AbsVal.Le B t amk ae) (hout : AbsVal.Le B (.prod .bool (.list t)) (.top, (L, ae)) U)
    (hP : ∀ ρ y, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      y ∈ gsupp I A (consumeFirstML (fun x => wireEval p (.cons x ρ))
        (fun x => mk.eval (.cons x ρ)) ((l.eval ρ).take K)) →
      AbsVal.Sat B w (.prod .bool (.list t)) (.top, (L, ae)) y → P ρ y)
    (hw : used + (wl + min K L * (wp + wmk)) ≤ cap) :
    AutoOKRelAcc w enc B A Q W ε R (.consumeFirstM K l p mk) U P used cap := fun ρ hF hρ hR => by
  obtain ⟨fl, sl, _, hwl⟩ := hl ρ hF hρ hR; have hvl := exprFitsW_val w enc l ρ hF fl
  have hpx := fun x (hx : x ∈ (l.eval ρ).take K) =>
    hp (.cons x ρ) ⟨hvl.2 x (List.mem_of_mem_take hx), hF⟩ ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩ hR
  have hmkx := fun x (hx : x ∈ (l.eval ρ).take K) =>
    hmk (.cons x ρ) ⟨hvl.2 x (List.mem_of_mem_take hx), hF⟩ ⟨sl.2 x (List.mem_of_mem_take hx), hρ⟩ hR
  refine ⟨⟨hK, fl, fun x hx => ⟨(hpx x hx).1, (hmkx x hx).1⟩⟩, fun y hy => ?_,
    fun x hx => (hpx x hx).2.2.1,
    (Nat.add_le_add_left (loopX_bound K L (wp + wmk) wl (l.eval ρ) sl.1 hwl
      (fun x hx => Nat.add_le_add (hpx x hx).2.2.2 (hmkx x hx).2.2.2)) used).trans hw⟩
  obtain ⟨hlen, hsub⟩ := gsupp_consumeFirstML_mem A _ _ ((l.eval ρ).take K) y hy
  have hsat : AbsVal.Sat B w (.prod .bool (.list t)) (.top, (L, ae)) y :=
    ⟨trivial, by rw [hlen, List.length_take]; exact Nat.le_trans (Nat.min_le_right K _) sl.1,
     fun z hz => by
       obtain ⟨x, hx, rfl | rfl⟩ := hsub z hz
       · exact sl.2 z (List.mem_of_mem_take hx)
       · exact AbsVal.sat_mono B w t amk ae _ hleMk (hmkx x hx).2.1⟩
  exact ⟨AbsVal.sat_mono B w (.prod .bool (.list t)) (.top, (L, ae)) U y hout hsat,
    hP ρ y hF hρ hR hy hsat⟩

theorem autoOKRelAcc_foldM_idx_acc {Γ : List (Ty S)} {t u : Ty S} {ε : AbsEnv B Γ}
    {R : Env Γ → Prop} {K : Nat} {l : Expr O Γ (.list t)} {z : Expr O Γ u}
    {f : Comp O I (t :: u :: Γ) u} {L wl wz wf used cap : Nat}
    {ae : AbsVal B t} {az U : AbsVal B u}
    {Pl : Env Γ → List t.denote → Prop} {Pz : Env Γ → u.denote → Prop}
    {P : Env Γ → u.denote → Prop}
    (Inv : Nat → AbsVal B u) (RInv : Nat → Env Γ → u.denote → Prop)
    (hK : Fits w K) (hl : AutoExprOKRel w enc B W.f ε R l (L, ae) Pl wl)
    (hz : AutoExprOKRel w enc B W.f ε R z az Pz wz) (hzLe : AbsVal.Le B u az (Inv 0))
    (hRz : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      AbsVal.Sat B w u az (z.eval ρ) → Pz ρ (z.eval ρ) → RInv 0 ρ (z.eval ρ))
    (hf : ∀ k, k < K →
      AutoOKRel w enc B A Q W (.cons ae (.cons (Inv k) ε))
        (fun ρ' => R (envTl (envTl ρ')) ∧ RInv k (envTl (envTl ρ')) (ρ'.get (.succ .zero)))
        f (Inv (k + 1)) (fun ρ' y => RInv (k + 1) (envTl (envTl ρ')) y) wf)
    (hout : ∀ m, m ≤ min K L → AbsVal.Le B u (Inv m) U)
    (hPout : ∀ m, m ≤ min K L → ∀ ρ y, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      AbsVal.Sat B w u (Inv m) y → RInv m ρ y → P ρ y)
    (hw : used + (wl + wz + K * wf) ≤ cap) :
    AutoOKRelAcc w enc B A Q W ε R (.foldM K l z f) U P used cap := fun ρ hF hρ hR => by
  obtain ⟨fl, sl, _, hwl⟩ := hl ρ hF hρ hR; obtain ⟨fz, sz, pz, hwz⟩ := hz ρ hF hρ hR
  have hvl := exprFitsW_val w enc l ρ hF fl; have hvz := exprFitsW_val w enc z ρ hF fz
  have hFold : ∀ (xs : List t.denote), xs.length ≤ K →
      (∀ x ∈ xs, ValFitsW w enc t x ∧ AbsVal.Sat B w t ae x) →
      ∀ y ∈ gsupp I A (foldML (fun x s => wireEval f (.cons x (.cons s ρ))) (z.eval ρ) xs),
        ValFitsW w enc u y ∧ AbsVal.Sat B w u (Inv xs.length) y ∧ RInv xs.length ρ y := by
    intro xs; induction xs using List.reverseRecOn with
    | nil =>
        intro _ _ y hy; cases mem_gsupp_pure hy
        exact ⟨hvz, AbsVal.sat_mono B w u az (Inv 0) _ hzLe sz, hRz ρ hF hρ hR sz pz⟩
    | append_singleton xs x ih =>
        intro hlen hxs y hy
        rw [Computational.Proofs.WordRAM.Compile.CompFitsVal.foldML_append_single] at hy
        obtain ⟨acc, hacc, hy'⟩ := mem_gsupp_bind hy
        have hxs_len : xs.length < K := by simp only [List.length_append, List.length_singleton] at hlen; omega
        obtain ⟨hvacc, hsacc, hracc⟩ := ih (Nat.le_of_lt hxs_len)
          (fun v hv => hxs v (List.mem_append_left [x] hv)) acc hacc
        obtain ⟨hvx, hsx⟩ := hxs x (List.mem_append_right xs (List.mem_singleton_self x))
        obtain ⟨ff, sf, _, _⟩ := hf xs.length hxs_len (.cons x (.cons acc ρ))
          ⟨hvx, hvacc, hF⟩ ⟨hsx, hsacc, hρ⟩ ⟨hR, hracc⟩
        rw [show (xs ++ [x]).length = xs.length + 1 by simp]
        exact ⟨compFitsW_val w enc A f (.cons x (.cons acc ρ)) ⟨hvx, hvacc, hF⟩ ff y hy', sf y hy'⟩
  have hTake : ∀ k, k ≤ K → ∀ y ∈ gsupp I A (foldML (fun x s => wireEval f (.cons x (.cons s ρ)))
      (z.eval ρ) ((l.eval ρ).take k)),
      ValFitsW w enc u y ∧ AbsVal.Sat B w u (Inv ((l.eval ρ).take k).length) y ∧
      RInv ((l.eval ρ).take k).length ρ y := fun k hk =>
    hFold ((l.eval ρ).take k) (by rw [List.length_take]; omega)
      (fun x hx => ⟨hvl.2 x (List.mem_of_mem_take hx), sl.2 x (List.mem_of_mem_take hx)⟩)
  have hStepAt : ∀ k (hk : k < K) x (hx : (l.eval ρ)[k]? = some x) acc
      (hacc : acc ∈ gsupp I A (foldML (fun x s => wireEval f (.cons x (.cons s ρ)))
        (z.eval ρ) ((l.eval ρ).take k))),
      ValFitsW w enc u acc ∧ compFitsW w enc A f (.cons x (.cons acc ρ)) ∧
      compQFit A Q f (.cons x (.cons acc ρ)) := fun k hk x hx acc hacc => by
    have hlt : k < (l.eval ρ).length := by
      rcases Nat.lt_or_ge k (l.eval ρ).length with h | h
      · exact h
      · rw [List.getElem?_eq_none h] at hx; cases hx
    obtain ⟨hvacc, hsacc, hracc⟩ := hTake k (Nat.le_of_lt hk) acc hacc
    rw [show ((l.eval ρ).take k).length = k by rw [List.length_take]; omega] at hsacc hracc
    have hxm := List.mem_of_getElem? hx
    obtain ⟨ff, _, qf, _⟩ := hf k hk (.cons x (.cons acc ρ)) ⟨hvl.2 x hxm, hvacc, hF⟩ ⟨sl.2 x hxm, hsacc, hρ⟩ ⟨hR, hracc⟩
    exact ⟨hvacc, ff, qf⟩
  refine ⟨⟨hK, fl, fz, fun k hk x hx acc hacc => ⟨(hStepAt k hk x hx acc hacc).1, (hStepAt k hk x hx acc hacc).2.1⟩⟩,
    fun y hy => by
      obtain ⟨_, hsy, hry⟩ := hTake K (Nat.le_refl K) y hy
      have hm : ((l.eval ρ).take K).length ≤ min K L := by rw [List.length_take]; exact min_le_min (Nat.le_refl K) sl.1
      exact ⟨AbsVal.sat_mono B w u _ U y (hout _ hm) hsy, hPout _ hm ρ y hF hρ hR hsy hry⟩,
    fun k hk x hx acc hacc => (hStepAt k hk x hx acc hacc).2.2, ?_⟩
  dsimp only [dynX]
  have hsup : sSup {v | ∃ k < K, ∃ x ∈ (l.eval ρ).take K,
      ∃ acc ∈ gsupp I A (foldML (fun x acc => wireEval f (.cons x (.cons acc ρ)))
        (z.eval ρ) ((l.eval ρ).take k)), v = dynX A W f (.cons x (.cons acc ρ))} ≤ wf :=
    csSup_le' (by
      rintro _ ⟨k, hk, x, hx, acc, hacc, rfl⟩
      obtain ⟨hvacc, hsacc, hracc⟩ := hTake k (Nat.le_of_lt hk) acc hacc
      exact (hf ((l.eval ρ).take k).length (by rw [List.length_take]; omega) (.cons x (.cons acc ρ))
        ⟨hvl.2 x (List.mem_of_mem_take hx), hvacc, hF⟩ ⟨sl.2 x (List.mem_of_mem_take hx), hsacc, hρ⟩ ⟨hR, hracc⟩).2.2.2)
  have := Nat.mul_le_mul_left K hsup; omega

theorem autoOKRelAcc_foldM_const_acc {Γ t u ε R K l z f L wl wz wf used cap ae az Inv U Pl Pz P}
    {RInv : Env Γ → u.denote → Prop}
    (hK : Fits w K)
    (hl : AutoExprOKRel w enc B W.f (Γ := Γ) (t := .list t) ε R l (L, ae) Pl wl)
    (hz : AutoExprOKRel w enc B W.f (t := u) ε R z az Pz wz) (hzLe : AbsVal.Le B u az Inv)
    (hRz : ∀ ρ, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      AbsVal.Sat B w u az (z.eval ρ) → Pz ρ (z.eval ρ) → RInv ρ (z.eval ρ))
    (hf : AutoOKRel w enc B A Q W (.cons ae (.cons Inv ε))
      (fun ρ' => R (envTl (envTl ρ')) ∧ RInv (envTl (envTl ρ')) (ρ'.get (.succ .zero)))
      f Inv (fun ρ' y => RInv (envTl (envTl ρ')) y) wf)
    (hout : AbsVal.Le B u Inv U)
    (hPout : ∀ ρ y, EnvFitsW w enc ρ → AbsEnv.Sat B w ε ρ → R ρ →
      AbsVal.Sat B w u Inv y → RInv ρ y → P ρ y)
    (hw : used + (wl + wz + K * wf) ≤ cap) :
    AutoOKRelAcc w enc B A Q W ε R (.foldM K l z f) U P used cap :=
  autoOKRelAcc_foldM_idx_acc (fun _ => Inv) (fun _ => RInv) hK hl hz hzLe hRz
    (fun _ _ => hf) (fun _ _ => hout) (fun _ _ => hPout) hw

theorem autoOKRelAcc_renameM {Γ Δ : List (Ty S)} {t : Ty S}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {ε : AbsEnv B Γ} {ε' : AbsEnv B Δ}
    {R R' c U P P' used cap}
    (hξ : ∀ ⦃u⦄ (v : Var Γ u), AbsVal.Le B u (AbsEnv.get B ε' (ξ v)) (AbsEnv.get B ε v))
    (hR : ∀ ρ', EnvFitsW w enc ρ' → AbsEnv.Sat B w ε' ρ' → R' ρ' → R (pullEnv ρ' ξ))
    (hP : ∀ ρ' y, EnvFitsW w enc ρ' → AbsEnv.Sat B w ε' ρ' → R' ρ' →
      AbsVal.Sat B w t U y → P (pullEnv ρ' ξ) y → P' ρ' y)
    (hc : AutoOKRelAcc w enc B A Q W ε R c U P used cap) :
    AutoOKRelAcc w enc B A Q W ε' R' (c.renameM ξ) U P' used cap := fun ρ' hF' hρ' hR' => by
  obtain ⟨fc, sc, qc, hwc⟩ :=
    hc (pullEnv ρ' ξ) (pullEnv_fitsW ρ' hF' ξ) (pullEnv_sat ρ' hρ' ε ξ hξ) (hR ρ' hF' hρ' hR')
  have hmatch : ∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = (pullEnv ρ' ξ).get v :=
    fun _ v => (pullEnv_get ρ' ξ v).symm
  refine ⟨(compFitsW_renameM w enc A c ξ (pullEnv ρ' ξ) ρ' hmatch).2 fc, fun y hy => ?_,
    (compQFit_renameM A Q c ξ (pullEnv ρ' ξ) ρ' hmatch).2 qc,
    by rw [dynX_renameM A W c ξ (pullEnv ρ' ξ) ρ' hmatch]; exact hwc⟩
  rw [wireEval_renameM c ξ (pullEnv ρ' ξ) ρ' hmatch] at hy
  obtain ⟨hsy, hpy⟩ := sc y hy; exact ⟨hsy, hP ρ' y hF' hρ' hR' hsy hpy⟩

end CompRelRules

end Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain
