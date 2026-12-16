/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE  -- proof-setup: allow-public-import SessOK, liftReE, liftReC, LiftQFree appear in exported signatures
public import Computational.Proofs.SessionCostedFig8.Bundles  -- proof-setup: allow-public-import ckaSampMacro, prngSampMacro, fsSampMacro appear in exported signatures

/-!
# Generic `compilePureAuxExpr` / `compilePureAuxComp` `SessOK` combinators (`OuterDFPureAuxSOK`)

**Not trusted.** Reusable `qFree`-agnostic `SessOK` combinator layer wrapping `OuterDFPrngLiftE`
for any `PureAuxBundle` targeting `atomicFig8Ops`, plus op-free fast paths and `prngSampMacro`
certificates.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (CKASamp DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (PrngG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (AtomicBaseUnif Comp Env Expr Iface Ops Sig Ty UniformSamplerTag atomicFig8Ops
  atomicSessionOps atomicSig prngTargetIface)

namespace Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK

open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps exprWork foldrX loopX)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar callMacroAux mapCtx mapTy)
open Computational.Proofs.ReductionDsl.OpQuery (qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle callPureMacroAux
  compilePureAuxComp compilePureAuxExpr)
open Computational.Proofs.SessionCostedFig8.Bundles (prngSampMacro)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Fits (envFitsW_get exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Session.Fig8Compile (inlOpsE sessBaseIface sessReSampFn
  withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LiftQFree liftReX)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)
open Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE (liftReC_bind_ok liftReC_caseOpt
  liftReC_caseSum liftReC_ite liftReC_renameM_ok liftReC_sample_bv256_unit liftReE_callPureMacroAux
  liftReE_foldrB_notQFree liftReE_letE liftReE_of_qFree qFree_extract)

/-! ## §1. Op-free (`ExprOps (fun _ => False)`) helpers -/

/-- `compilePureAuxExpr M e` is op-free whenever `e` is op-free. -/
theorem exprOps_false_compilePureAuxExpr {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {ι : Type} {T : OracleSpec ι} {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) {Γ : List (Ty S₁)} {t : Ty S₁} (e : Expr O₁ Γ t)
    (h : ExprOps (fun _ => False) e) : ExprOps (fun _ => False) (compilePureAuxExpr M e) := by
  induction e <;> simp_all [ExprOps, compilePureAuxExpr]

private theorem exprWork_eq_zero_of_noOps {S : Sig} {O : Ops S}
    (opX : (o : O.Op) → (O.dom o).denote → ℕ) {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t)
    (ρ : Env Γ) (h : ExprOps (fun _ => False) e) : exprWork opX e ρ = 0 := by
  have hLoop : ∀ {α : Type} (K : ℕ) (xs : List α) {f : α → ℕ}, (∀ x, f x = 0) → loopX K xs f = 0 := by
    intro α K xs f hf; unfold loopX; induction (xs.take K) <;> simp_all
  have hFold : ∀ {α β : Type} (f : α → β → β) {g : α → β → ℕ},
      (∀ x acc, g x acc = 0) → ∀ (xs : List α) (z : β), foldrX f g xs z = 0 := by
    intro α β f g hg xs z; induction xs <;> simp_all [foldrX]
  induction e with
  | caseOpt e _ _ i1 i2 i3 =>
      simp only [ExprOps, exprWork] at h ⊢; rw [i1 ρ h.1]; cases e.eval ρ <;> simp [i2 ρ h.2.1, i3 _ h.2.2]
  | caseSum e _ _ i1 i2 i3 =>
      simp only [ExprOps, exprWork] at h ⊢; rw [i1 ρ h.1]; cases e.eval ρ <;> simp [i2 _ h.2.1, i3 _ h.2.2]
  | findB _ _ _ i1 i2 | anyB _ _ _ i1 i2 | mapB _ _ _ i1 i2 =>
      simp only [ExprOps, exprWork] at h ⊢; rw [i1 ρ h.1, hLoop _ _ (fun x => i2 (.cons x ρ) h.2)]
  | foldrB _ _ _ _ i1 i2 i3 =>
      simp only [ExprOps, exprWork] at h ⊢
      rw [i1 ρ h.1, i2 ρ h.2.1, hFold _ (fun x acc => i3 (.cons x (.cons acc ρ)) h.2.2)]
  | _ => simp_all [ExprOps, exprWork]

/-! ## §2. Shared `SessOK` combinators (`noOps`, `foldrB`, `PureAuxBundle`) -/

section Core

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW} {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}

local notation "aFig8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "sSig" => atomicSig ℓ Pt
local notation "lRE0" => liftReE C K Dh encPt encT decT lam I hw0
local notation "lRC0" => liftReC C K Dh encPt encT decT lam I hw0
local notation "SOK" => SessOK w enc A Wd

omit [BitCodec Pt] [SampleableType Pt] in
private theorem qFree_of_exprOps_false {Γ : List (Ty sSig)} {t : Ty sSig} (e : Expr aFig8Ops Γ t)
    (h : ExprOps (fun _ => False) e) : LiftQFree (W := W) C K Dh encPt encT decT lam e := by
  induction e <;> simp_all [ExprOps, LiftQFree, liftReX, inlOpsE, qFree]

/-- Fast path: any op-free `atomicFig8Ops` `Expr` gets a `0`-work `SessOK` proof. -/
theorem liftReE_of_noOps {Γ : List (Ty sSig)} {t : Ty sSig} {P : Env Γ → Prop}
    (e : Expr aFig8Ops Γ t) {Q : Env Γ → t.denote → Prop} (hno : ExprOps (fun _ => False) e)
    (hfit : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc e ρ)
    (hpost : ∀ ρ, P ρ → EnvFitsW w enc ρ → Q ρ (e.eval ρ)) : SOK P (lRE0 e) Q 0 :=
  liftReE_of_qFree e (qFree_of_exprOps_false e hno) hfit hpost
    (fun ρ _ _ => by rw [exprWork_eq_zero_of_noOps _ e ρ hno])

/-- Fast path for `compilePureAuxExpr M e`: any op-free source expression has `0` dynamic work. -/
theorem pureAux_of_noOps {S₁ : Sig} {O₁ : Ops S₁} {I₁ : Iface S₁ (unifSpec + W)} {auxT : Ty sSig}
    (M : PureAuxBundle S₁ sSig O₁ aFig8Ops I₁ (withAtomicSmp I) auxT)
    {Γ : List (Ty S₁)} {t : Ty S₁} {P : Env (mapCtx M.fSort auxT Γ) → Prop} (e : Expr O₁ Γ t)
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop}
    (hno : ExprOps (fun _ => False) e)
    (hfit : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc (compilePureAuxExpr M e) ρ)
    (hpost : ∀ ρ, P ρ → EnvFitsW w enc ρ → Q ρ ((compilePureAuxExpr M e).eval ρ)) :
    SOK P (lRE0 (compilePureAuxExpr M e)) Q 0 :=
  liftReE_of_noOps (compilePureAuxExpr M e) (exprOps_false_compilePureAuxExpr M e hno) hfit hpost

omit [BitCodec Pt] [SampleableType Pt] in
private theorem foldr_qFree_aux {Γ : List (Ty sSig)} {a u : Ty sSig} (f : Expr aFig8Ops (a :: u :: Γ) u)
    (opX : (o : (aFig8Ops).Op) → ((aFig8Ops).dom o).denote → ℕ) (ρ : Env Γ) (hρ : EnvFitsW w enc ρ)
    (Kc Bf : ℕ) (ElemOK : a.denote → Prop) (Inv : ℕ → u.denote → Prop) (z : u.denote)
    (hzF : ValFitsW w enc u z) (hzI : Inv 0 z)
    (hf : ∀ j < Kc, ∀ x acc, ElemOK x → Inv j acc → ValFitsW w enc a x → ValFitsW w enc u acc →
      exprFitsW w enc f (.cons x (.cons acc ρ)) ∧ Inv (j + 1) (f.eval (.cons x (.cons acc ρ))) ∧
      exprWork opX f (.cons x (.cons acc ρ)) ≤ Bf) :
    ∀ (xs : List a.denote), xs.length ≤ Kc → (∀ x ∈ xs, ElemOK x ∧ ValFitsW w enc a x) →
      Inv xs.length (xs.foldr (fun y acc => f.eval (.cons y (.cons acc ρ))) z) ∧
      ValFitsW w enc u (xs.foldr (fun y acc => f.eval (.cons y (.cons acc ρ))) z) ∧
      (∀ j x, xs[j]? = some x → exprFitsW w enc f (.cons x (.cons
        ((xs.drop (j + 1)).foldr (fun y acc => f.eval (.cons y (.cons acc ρ))) z) ρ))) ∧
      foldrX (fun x acc => f.eval (.cons x (.cons acc ρ)))
        (fun x acc => exprWork opX f (.cons x (.cons acc ρ))) xs z ≤ xs.length * Bf
  | [], _, _ => ⟨hzI, hzF, fun _ _ h => by simp at h, Nat.zero_le _⟩
  | x :: tl, hlen, hmem => by
      have hlt : tl.length < Kc := by simp only [List.length_cons] at hlen; omega
      have hih := foldr_qFree_aux f opX ρ hρ Kc Bf ElemOK Inv z hzF hzI hf tl
        (Nat.le_of_lt hlt) (fun y hy => hmem y (List.mem_cons_of_mem x hy))
      have hx := hmem x (List.mem_cons_self ..)
      have hstep := hf tl.length hlt x _ hx.1 hih.1 hx.2 hih.2.1
      refine ⟨hstep.2.1, exprFitsW_val w enc f _ ⟨hx.2, hih.2.1, hρ⟩ hstep.1, fun j y hj => ?_, ?_⟩
      · cases j with
        | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj; exact hstep.1
        | succ k => exact hih.2.2.1 k y (by simpa using hj)
      · dsimp only [foldrX]; have := hih.2.2.2; have := hstep.2.2; simp only [List.length_cons]; nlinarith

/-- Unconditional (`qFree`-agnostic) `foldrB` rule for `liftReE`. -/
theorem liftReE_foldrB {Γ : List (Ty sSig)} {a u : Ty sSig} {P : Env Γ → Prop} (Kc : ℕ)
    {el : Expr aFig8Ops Γ (.list a)} {ez : Expr aFig8Ops Γ u} {f : Expr aFig8Ops (a :: u :: Γ) u}
    {ElemOK : Env Γ → a.denote → Prop} {Inv : Env Γ → ℕ → u.denote → Prop} {Bl Bz Bf : ℕ}
    (hKc : Fits w Kc) (hKc1 : ∀ j, j ≤ Kc → Fits w j)
    (hl : SOK P (lRE0 el) (fun ρ (v : List a.denote) => ∀ x ∈ v.take Kc, ElemOK ρ x) Bl)
    (hz : SOK P (lRE0 ez) (fun ρ v => Inv ρ 0 v) Bz)
    (hf : ∀ j < Kc, SOK (fun ρ' => P (envTl (envTl ρ')) ∧ ElemOK (envTl (envTl ρ')) (envHd ρ') ∧
          Inv (envTl (envTl ρ')) j (envHd (envTl ρ')))
      (lRE0 f) (fun ρ' y => Inv (envTl (envTl ρ')) (j + 1) y) Bf) :
    SOK P (lRE0 (.foldrB Kc el ez f)) (fun ρ y => ∃ n ≤ Kc, Inv ρ n y) (Bl + (Bz + Kc * Bf)) := by
  by_cases hq : LiftQFree (W := W) C K Dh encPt encT decT lam (.foldrB Kc el ez f)
  · simp only [LiftQFree, liftReX, inlOpsE, qFree, Bool.and_eq_true] at hq
    have hrun : ∀ ρ, P ρ → EnvFitsW w enc ρ →
        (exprFitsW w enc el ρ ∧ (∀ x ∈ (el.eval ρ).take Kc, ElemOK ρ x) ∧ exprWork (fun o x => Wd.f (.inl (.inl o)) x) el ρ ≤ Bl) ∧
        (exprFitsW w enc ez ρ ∧ Inv ρ 0 (ez.eval ρ) ∧ exprWork (fun o x => Wd.f (.inl (.inl o)) x) ez ρ ≤ Bz) ∧
        (Inv ρ ((el.eval ρ).take Kc).length (((el.eval ρ).take Kc).foldr (fun y acc => f.eval (.cons y (.cons acc ρ))) (ez.eval ρ)) ∧
          ValFitsW w enc u (((el.eval ρ).take Kc).foldr (fun y acc => f.eval (.cons y (.cons acc ρ))) (ez.eval ρ)) ∧
          (∀ j x, ((el.eval ρ).take Kc)[j]? = some x → exprFitsW w enc f (.cons x (.cons
            ((((el.eval ρ).take Kc).drop (j + 1)).foldr (fun y acc => f.eval (.cons y (.cons acc ρ))) (ez.eval ρ)) ρ))) ∧
          foldrX (fun x acc => f.eval (.cons x (.cons acc ρ)))
            (fun x acc => exprWork (fun o x => Wd.f (.inl (.inl o)) x) f (.cons x (.cons acc ρ)))
            ((el.eval ρ).take Kc) (ez.eval ρ) ≤ ((el.eval ρ).take Kc).length * Bf) := fun ρ hp hρ =>
      let rl := qFree_extract hq.1.1 hl hp hρ; let rz := qFree_extract hq.1.2 hz hp hρ
      ⟨rl, rz, foldr_qFree_aux f (fun o x => Wd.f (.inl (.inl o)) x) ρ hρ Kc Bf (ElemOK ρ) (Inv ρ)
        (ez.eval ρ) (exprFitsW_val w enc ez ρ hρ rz.1) rz.2.1
        (fun j hj x acc hx hacc hfx hfa => by
          have rf := qFree_extract hq.2 (hf j hj) (ρ := .cons x (.cons acc ρ)) ⟨hp, hx, hacc⟩ ⟨hfx, hfa, hρ⟩
          exact ⟨rf.1, rf.2.1, rf.2.2⟩)
        ((el.eval ρ).take Kc) (by simp only [List.length_take]; omega)
        (fun x hx => ⟨rl.2.1 x hx, (exprFitsW_val w enc el ρ hρ rl.1).2 x (List.mem_of_mem_take hx)⟩)⟩
    exact liftReE_of_qFree (.foldrB Kc el ez f) (by simp [LiftQFree, liftReX, inlOpsE, qFree, hq])
      (fun ρ hp hρ => let r := hrun ρ hp hρ; ⟨hKc, r.1.1, r.2.1.1, r.2.2.2.2.1⟩)
      (fun ρ hp hρ => ⟨((el.eval ρ).take Kc).length, by simp only [List.length_take]; omega, (hrun ρ hp hρ).2.2.1⟩)
      (fun ρ hp hρ => by
        let r := hrun ρ hp hρ; have := r.1.2.2; have := r.2.1.2.2; have := r.2.2.2.2.2
        have : ((el.eval ρ).take Kc).length * Bf ≤ Kc * Bf :=
          Nat.mul_le_mul_right Bf (by simp only [List.length_take]; omega)
        change exprWork _ el ρ + exprWork _ ez ρ + _ ≤ Bl + (Bz + Kc * Bf); omega)
  · exact liftReE_foldrB_notQFree Kc (Bool.eq_false_iff.mpr hq) hKc hKc1 hl hz hf

section PureAux

variable {S₁ : Sig} {O₁ : Ops S₁} {I₁ : Iface S₁ (unifSpec + W)} {auxT : Ty (atomicSig ℓ Pt)}
  (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁ (withAtomicSmp I) auxT)

private theorem pureAux_callMacro {Γ : List (Ty S₁)} {dom cod : Ty S₁} {e : Expr O₁ Γ dom}
    {mac : Comp aFig8Ops (withAtomicSmp I) [mapTy M.fSort dom, auxT] (mapTy M.fSort cod)}
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Qe : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort dom).denote → Prop}
    {Pm : Env [mapTy M.fSort dom, auxT] → Prop}
    {Qm : Env [mapTy M.fSort dom, auxT] → (mapTy M.fSort cod).denote → Prop} {Be Bm : ℕ}
    (he : SOK P (lRE0 (compilePureAuxExpr M e)) Qe Be)
    (hpre : ∀ ρ x, P ρ → Qe ρ x → Pm (.cons x (.cons (ρ.get (auxVar M.fSort auxT Γ)) .nil)))
    (hm : SOK Pm (lRC0 mac) Qm Bm) :
    SOK P (.bind (lRE0 (compilePureAuxExpr M e)) (lRC0 (callMacroAux M.fSort auxT Γ mac)))
      (fun ρ y => ∃ x, Qe ρ x ∧ Qm (.cons x (.cons (ρ.get (auxVar M.fSort auxT Γ)) .nil)) y) (Be + Bm) :=
  SessOK.bind he ((liftReC_renameM_ok _ hm fun ρ' hp hρ' => by
    rcases ρ' with _ | ⟨x, ρ⟩
    exact ⟨_, hpre ρ x hp.1 hp.2, ⟨hρ'.1, envFitsW_get w enc ρ _ hρ'.2, trivial⟩,
      fun _ v => by rcases v with _ | _ | ⟨⟨⟩⟩ <;> rfl, fun _ hy => hy⟩).conseq
    (fun _ h => h) (fun ρ' y h hy => ⟨envHd ρ', h.2, hy⟩) le_rfl)

/-- Call-site rule for `compilePureAuxExpr M (.op o a)`. -/
theorem pureAux_op {Γ : List (Ty S₁)} (o : O₁.Op) {a : Expr O₁ Γ (O₁.dom o)}
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Qa : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort (O₁.dom o)).denote → Prop}
    {Pop : Env [mapTy M.fSort (O₁.dom o), auxT] → Prop}
    {Qop : Env [mapTy M.fSort (O₁.dom o), auxT] → (mapTy M.fSort (O₁.cod o)).denote → Prop} {Ba Bop : ℕ}
    (ha : SOK P (lRE0 (compilePureAuxExpr M a)) Qa Ba)
    (hpre : ∀ ρ x, P ρ → Qa ρ x → Pop (.cons x (.cons (ρ.get (auxVar M.fSort auxT Γ)) .nil)))
    (hop : SOK Pop (lRE0 (M.opMacro o)) Qop Bop) :
    SOK P (lRE0 (compilePureAuxExpr M (.op o a)))
      (fun ρ y => ∃ x, Qa ρ x ∧ Qop (.cons x (.cons (ρ.get (auxVar M.fSort auxT Γ)) .nil)) y) (Ba + Bop) :=
  liftReE_letE ha ((liftReE_callPureMacroAux M.fSort auxT Γ hop).conseq
    (fun ρ' h => hpre (envTl ρ') (envHd ρ') h.1 h.2) (fun ρ' _ h hy => ⟨envHd ρ', h.2, hy⟩) le_rfl)

/-- Call-site rule for `compilePureAuxComp M (.sample s e)`. -/
theorem pureAux_sample {Γ : List (Ty S₁)} (s : I₁.smp.Samp) {e : Expr O₁ Γ (I₁.smp.sDom s)}
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Qe : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort (I₁.smp.sDom s)).denote → Prop}
    {Ps : Env [mapTy M.fSort (I₁.smp.sDom s), auxT] → Prop}
    {Qs : Env [mapTy M.fSort (I₁.smp.sDom s), auxT] → (mapTy M.fSort (I₁.smp.sTy s)).denote → Prop}
    {Be Bs : ℕ} (he : SOK P (lRE0 (compilePureAuxExpr M e)) Qe Be)
    (hpre : ∀ ρ x, P ρ → Qe ρ x → Ps (.cons x (.cons (ρ.get (auxVar M.fSort auxT Γ)) .nil)))
    (hs : SOK Ps (lRC0 (M.sampMacro s)) Qs Bs) :
    SOK P (lRC0 (compilePureAuxComp M (.sample s e)))
      (fun ρ y => ∃ x, Qe ρ x ∧ Qs (.cons x (.cons (ρ.get (auxVar M.fSort auxT Γ)) .nil)) y) (Be + Bs) :=
  pureAux_callMacro M he hpre hs

/-- Call-site rule for `compilePureAuxComp M (.query g e)`. -/
theorem pureAux_query {Γ : List (Ty S₁)} (g : I₁.Tag) {e : Expr O₁ Γ (I₁.dom g)}
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Qe : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort (I₁.dom g)).denote → Prop}
    {Pq : Env [mapTy M.fSort (I₁.dom g), auxT] → Prop}
    {Qq : Env [mapTy M.fSort (I₁.dom g), auxT] → (mapTy M.fSort (I₁.cod g)).denote → Prop}
    {Be Bq : ℕ} (he : SOK P (lRE0 (compilePureAuxExpr M e)) Qe Be)
    (hpre : ∀ ρ x, P ρ → Qe ρ x → Pq (.cons x (.cons (ρ.get (auxVar M.fSort auxT Γ)) .nil)))
    (hq : SOK Pq (lRC0 (M.queryMacro g)) Qq Bq) :
    SOK P (lRC0 (compilePureAuxComp M (.query g e)))
      (fun ρ y => ∃ x, Qe ρ x ∧ Qq (.cons x (.cons (ρ.get (auxVar M.fSort auxT Γ)) .nil)) y) (Be + Bq) :=
  pureAux_callMacro M he hpre hq

/-- `Comp.bind` rule for `compilePureAuxComp`. -/
theorem pureAux_bind {Γ : List (Ty S₁)} {a b : Ty S₁} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {c : Comp O₁ I₁ Γ a} {k : Comp O₁ I₁ (a :: Γ) b}
    {Qa : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort a).denote → Prop}
    {Qb : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort b).denote → Prop} {Bc Bk : ℕ}
    (hc : SOK P (lRC0 (compilePureAuxComp M c)) Qa Bc)
    (hk : SOK (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (lRC0 (compilePureAuxComp M k)) (fun ρ' y => Qb (envTl ρ') y) Bk) :
    SOK P (lRC0 (compilePureAuxComp M (.bind c k))) Qb (Bc + Bk) := liftReC_bind_ok hc hk

/-- `Comp.ite` rule for `compilePureAuxComp`. -/
theorem pureAux_iteC {Γ : List (Ty S₁)} {t : Ty S₁} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {b : Expr O₁ Γ .bool} {c d : Comp O₁ I₁ Γ t} {Qb : Env (mapCtx M.fSort auxT Γ) → Bool → Prop}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop} {Bb Bbody : ℕ}
    (hb : SOK P (lRE0 (compilePureAuxExpr M b)) Qb Bb)
    (hc : SOK (fun ρ => P ρ ∧ Qb ρ true) (lRC0 (compilePureAuxComp M c)) Q Bbody)
    (hd : SOK (fun ρ => P ρ ∧ Qb ρ false) (lRC0 (compilePureAuxComp M d)) Q Bbody) :
    SOK P (lRC0 (compilePureAuxComp M (.ite b c d))) Q (Bb + Bbody) := liftReC_ite hb hc hd

/-- `Comp.caseOpt` rule for `compilePureAuxComp`. -/
theorem pureAux_caseOptC {Γ : List (Ty S₁)} {a t : Ty S₁} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {e : Expr O₁ Γ (.opt a)} {n : Comp O₁ I₁ Γ t} {s : Comp O₁ I₁ (a :: Γ) t}
    {Qe : Env (mapCtx M.fSort auxT Γ) → Option (mapTy M.fSort a).denote → Prop}
    {Qa : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort a).denote → Prop}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop} {Be Bbody : ℕ}
    (he : SOK P (lRE0 (compilePureAuxExpr M e)) Qe Be)
    (hSome : ∀ ρ x, P ρ → Qe ρ (some x) → Qa ρ x)
    (hn : SOK (fun ρ => P ρ ∧ Qe ρ none) (lRC0 (compilePureAuxComp M n)) Q Bbody)
    (hs : SOK (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (lRC0 (compilePureAuxComp M s)) (fun ρ' y => Q (envTl ρ') y) Bbody) :
    SOK P (lRC0 (compilePureAuxComp M (.caseOpt e n s))) Q (Be + Bbody) :=
  liftReC_caseOpt he hSome hn hs

/-- `Comp.caseSum` rule for `compilePureAuxComp`. -/
theorem pureAux_caseSumC {Γ : List (Ty S₁)} {a b t : Ty S₁} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {e : Expr O₁ Γ (.sum a b)} {l : Comp O₁ I₁ (a :: Γ) t} {r : Comp O₁ I₁ (b :: Γ) t}
    {Qe : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort a).denote ⊕ (mapTy M.fSort b).denote → Prop}
    {Qa : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort a).denote → Prop}
    {Qb : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort b).denote → Prop}
    {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop} {Be Bbody : ℕ}
    (he : SOK P (lRE0 (compilePureAuxExpr M e)) Qe Be)
    (hInl : ∀ ρ x, P ρ → Qe ρ (Sum.inl x) → Qa ρ x) (hInr : ∀ ρ y, P ρ → Qe ρ (Sum.inr y) → Qb ρ y)
    (hl : SOK (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (lRC0 (compilePureAuxComp M l)) (fun ρ' z => Q (envTl ρ') z) Bbody)
    (hr : SOK (fun ρ' => P (envTl ρ') ∧ Qb (envTl ρ') (envHd ρ'))
      (lRC0 (compilePureAuxComp M r)) (fun ρ' z => Q (envTl ρ') z) Bbody) :
    SOK P (lRC0 (compilePureAuxComp M (.caseSum e l r))) Q (Be + Bbody) :=
  liftReC_caseSum he hInl hInr hl hr

/-- `Comp.ret` rule for `compilePureAuxComp`. -/
theorem pureAux_ret {Γ : List (Ty S₁)} {t : Ty S₁} {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {e : Expr O₁ Γ t} {Q : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort t).denote → Prop} {B : ℕ}
    (he : SOK P (lRE0 (compilePureAuxExpr M e)) Q B) :
    SOK P (lRC0 (compilePureAuxComp M (.ret e))) Q B := he

end PureAux
end Core

/-! ## §3. Shared `CKASamp` `sampMacro` `SessOK` certificate -/

/-- Generic `SessOK` certificate for the `BitVec 256` samplers of `prngSampMacro`. -/
theorem prngSampMacro_bv256_ok {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {hw0 : 0 < w} {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt))
      (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt))
        (sessReSampFn ℓ Pt (PrngG Pt) C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) w hw0))}
    (sampBV : ProbComp (BitVec 256)) {Bs : ℕ}
    (hs : Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ Bs)
    (hfit : ∀ x : BitVec 256, ValFitsW w enc (.base .bv256) x) (s : CKASamp)
    (hne : s = .kr ∨ s = .kc ∨ s = .ccoins ∨ s = .k) :
    SessOK w enc A Wd (fun _ => True)
      (liftReC C K Dh encPt encT decT lam (prngTargetIface ℓ Pt) hw0
        (prngSampMacro ℓ Pt C Dh encPt encT lam sampBV s)) (fun _ _ => True) Bs := by
  rcases hne with rfl | rfl | rfl | rfl <;> exact liftReC_sample_bv256_unit (fun _ _ => hs) hfit

end Computational.Proofs.WordRAM.Session.OuterDFPureAuxSOK
