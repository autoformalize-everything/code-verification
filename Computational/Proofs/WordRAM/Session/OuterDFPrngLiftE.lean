/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8LiftReSOK  -- proof-setup: allow-public-import SessOK, liftReC, liftReX, LiftQFree appear in exported signatures
public import Computational.Proofs.WordRAM.Session.LiftReC  -- proof-setup: allow-public-import liftReE and liftReC appear in exported signatures
public import Computational.Proofs.WordRAM.Session.SessKitSOK  -- proof-setup: allow-public-import callPureMacroAux helpers appear in exported signatures

/-!
# `qFree`-agnostic `liftReE` / `liftReC` `SessOK` combinators (`OuterDFPrngLiftE`)

**Not trusted.** Unconditional (tabled-op-capable) `SessOK` rules for `LiftReC.liftReE` and
`LiftReC.liftReC` over `atomicFig8Ops` expressions and computations, splitting on `LiftQFree`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (AtomicGroupOp AtomicPureOp AtomicSymOp AtomicUnifBase AtomicBaseUnif Comp Env
  Expr Iface Ops PK Sig Ty UniformSamplerTag Var atomicFig8Ops atomicSessionOps atomicSig
  liftRen)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE

open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar mapCtx)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed guardQ liftC liftE qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (callPureMacroAux)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Fits (envFitsW_get exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  opFitsK)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC inlOpsC inlOpsE isSamplePt
  noSamp noSamplePt_liftC ptStbl sessBaseIface sessPtIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LiftQFree exprFitsW_liftReX
  exprWork_liftReX liftReC_ret_of_qFree liftReX liftReX_eval)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReC_renameM liftReE liftReE_renameM)

local notation:25 h:25 " <~ " hB:26 =>
  (h |> fun _h => SessOK.conseq _h (fun _ hp => hp) (fun _ _ _ hq => hq) hB)

section AutoVars

variable {ℓ : ℕ} {Pt : Type} [SampleableType Pt] {S : Sig} {ι : Type} {T : OracleSpec ι}
local notation "sSig" => atomicSig ℓ Pt

private theorem dropSamplePtC_renameM' {O : Ops sSig} {J : Iface sSig T} {Γ Δ : List (Ty sSig)}
    {t : Ty sSig} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O (withAtomicSmp J) Γ t)
    (h : noSamp isSamplePt c = true) (h' : noSamp isSamplePt (c.renameM ξ) = true) :
    dropSamplePtC (c.renameM ξ) h' = (dropSamplePtC c h).renameM ξ := by
  induction c generalizing Δ with
  | sample s _ => rcases s with _ | _ | (_ | _ | _ | _) <;> first | rfl | exact nomatch h
  | ret _ | query _ _ => rfl
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
      simp only [noSamp, Comp.renameM, Bool.and_eq_true] at h h'
      simp only [Comp.renameM, dropSamplePtC]; congr 1
      · exact ih1 _ h.1 h'.1
      · exact ih2 _ h.2 h'.2
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih
  | foldM _ _ _ _ ih =>
      simp only [Comp.renameM, dropSamplePtC]; rw [ih _ h h']

private theorem reSampC_renameM' {O : Ops S} {I : Iface S T} (f : SampFn I)
    {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t) :
    reSampC f (c.renameM ξ) = (reSampC f c).renameM ξ := by
  induction c generalizing Δ <;> first | rfl | simp_all [Comp.renameM, reSampC]

private theorem noSamp_rename' {O : Ops S} {I : Iface S T} (p : I.smp.Samp → Bool)
    {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t)
    (hc : noSamp p c = true) : noSamp p (c.renameM ξ) = true := by
  induction c generalizing Δ <;> simp_all [Comp.renameM, noSamp]

private theorem env_eval_var0 {O : Ops S} {a : Ty S} {Γ : List (Ty S)} (ρ : Env (a :: Γ)) :
    (Expr.var (O := O) (.zero : Var (a :: Γ) a)).eval ρ = envHd ρ := by cases ρ; rfl

private theorem env_eval_var1 {O : Ops S} {a b : Ty S} {Γ : List (Ty S)} (ρ : Env (b :: a :: Γ)) :
    (Expr.var (O := O) (.succ .zero : Var (b :: a :: Γ) a)).eval ρ = envHd (envTl ρ) := by
  rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; rfl

private theorem sum_map_le_const' {α : Type} (c : ℕ) :
    ∀ (xs : List α) (f : α → ℕ), (∀ x ∈ xs, f x ≤ c) → (xs.map f).sum ≤ xs.length * c
  | [], _, _ => by simp
  | x :: xs, f, h => by
      have := h x List.mem_cons_self
      have := sum_map_le_const' c xs f fun y hy => h y (List.mem_cons_of_mem x hy)
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]; omega

end AutoVars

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

local notation "sSig" => atomicSig ℓ Pt
local notation "AOp" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "SOp" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "sBaseI" => sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I
local notation "sReFn" => sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0
local notation "sReI" => reSampI sBaseI sReFn
local notation "sPtI" => sessPtIface ℓ Pt W C K Dh encPt encT decT lam I
local notation "sTbl" => sessTblL ℓ Pt W C K Dh encPt encT decT lam
local notation "RE" => liftReE C K Dh encPt encT decT lam I hw0
local notation "RC" => liftReC C K Dh encPt encT decT lam I hw0
local notation "RX" => liftReX C K Dh encPt encT decT lam
local notation "SOK" => SessOK w enc A Wd
local notation "LQF" => LiftQFree (W := W) C K Dh encPt encT decT lam
local notation "opW" => fun o x => Wd.f (Sum.inl (Sum.inl o)) x
local notation "lift1" => liftRen (fun ⦃_⦄ v => Var.succ v)
local notation:max "lE0" e:arg =>
  liftE (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) sTbl (ptStbl ℓ Pt W I) (RX e)
local notation:max "lC0" c:arg =>
  liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W) sTbl (ptStbl ℓ Pt W I) (inlOpsC (inlOpsC c))

omit [BitCodec Pt] in
private theorem lE_noSamp {Γ t} (e : Expr AOp Γ t) : noSamp isSamplePt (lE0 e) = true :=
  noSamplePt_liftC W I sTbl (inlOpsC (inlOpsC (.ret e)))

omit [BitCodec Pt] in
private theorem lC_noSamp {Γ t} (c : Comp AOp (withAtomicSmp I) Γ t) :
    noSamp isSamplePt (lC0 c) = true :=
  noSamplePt_liftC W I sTbl (inlOpsC (inlOpsC c))

omit [BitCodec Pt] in
private theorem lE_guardQ {Γ t} (e : Expr AOp Γ t) (rhs : Comp SOp sPtI Γ t)
    (hdef : lE0 e = guardQ sTbl (RX e) rhs) (hnq : ¬LQF e) : lE0 e = rhs := by
  rw [hdef]; simp [guardQ, Bool.eq_false_iff.mpr hnq]

omit [BitCodec Pt] in
private theorem lC_ite_false {Γ t} {a : Ty sSig} (e : Expr AOp Γ a) {r1 r2 : Comp SOp sPtI Γ t}
    (hnq : ¬LQF e) : (if qFree sTbl (RX e) then r1 else r2) = r2 := by
  simp only [Bool.eq_false_iff.mpr hnq, Bool.false_eq_true, ↓reduceIte]

private theorem reSamp_drop_eq {Γ t} {c₁ c₂ : Comp SOp sPtI Γ t} (h : c₁ = c₂)
    (h₁ : noSamp isSamplePt c₁ = true) (h₂ : noSamp isSamplePt c₂ = true) :
    reSampC sReFn (dropSamplePtC c₁ h₁) = reSampC sReFn (dropSamplePtC c₂ h₂) := by
  subst h; rfl

private theorem and_t {a b : Bool} (ha : a = true) (hb : b = true) : (a && b) = true := by
  simp [ha, hb]

omit [BitCodec Pt] in
private theorem noSamp_ren {Γ Δ t} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {c : Comp SOp sPtI Γ t}
    (hc : noSamp isSamplePt c = true) : noSamp isSamplePt (c.renameM ξ) = true :=
  noSamp_rename' (I := sPtI) isSamplePt ξ c hc

private theorem reSamp_drop_ren {Γ Δ : List (Ty sSig)} {t : Ty sSig}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp SOp sPtI Γ t)
    (h : noSamp isSamplePt c = true) (h' : noSamp isSamplePt (c.renameM ξ) = true) :
    reSampC sReFn (dropSamplePtC (c.renameM ξ) h') =
      (reSampC sReFn (dropSamplePtC c h)).renameM ξ :=
  (congrArg (reSampC sReFn) (dropSamplePtC_renameM' ξ c h h')).trans (reSampC_renameM' sReFn ξ _)

private theorem liftReE_un_eq {Γ a b} (e : Expr AOp Γ a) (e' : Expr AOp Γ b)
    (retE : Expr SOp (a :: Γ) b) (hnq : ¬LQF e')
    (hdef : lE0 e' = guardQ sTbl (RX e') (.bind (lE0 e) (.ret retE))) :
    RE e' = .bind (RE e) (.ret retE) :=
  reSamp_drop_eq (w := w) (hw0 := hw0) (lE_guardQ (I := I) e' _ hdef hnq) _
    (and_t (lE_noSamp (I := I) e) rfl)

private theorem liftReE_bin_eq {Γ a b c} (e₁ : Expr AOp Γ a) (e₂ : Expr AOp Γ b)
    (e' : Expr AOp Γ c) (retE : Expr SOp (b :: a :: Γ) c) (hnq : ¬LQF e')
    (hdef : lE0 e' = guardQ sTbl (RX e') (.bind (lE0 e₁) (.bind (lE0 e₂).wk1 (.ret retE)))) :
    RE e' = .bind (RE e₁) (.bind (RE e₂).wk1 (.ret retE)) := by
  have he2 := lE_noSamp (K := K) (decT := decT) (I := I) e₂
  have he2w := noSamp_ren (Δ := a :: Γ) (fun _ v => .succ v) he2
  refine (reSamp_drop_eq (w := w) (hw0 := hw0) (lE_guardQ (I := I) e' _ hdef hnq) _
    (and_t (lE_noSamp (I := I) e₁) (and_t he2w rfl))).trans ?_
  change Comp.bind _ (Comp.bind _ (.ret retE)) = _
  congr 1; congr 1; exact reSamp_drop_ren (w := w) (hw0 := hw0) (fun _ v => .succ v) _ he2 he2w

private theorem reSamp_bind_ren1_eq {Γ Δ₁ Δ₁' a u t} (ξ : ∀ ⦃v⦄, Var Δ₁ v → Var Δ₁' v)
    (mk : Comp SOp sPtI Δ₁' u → Comp SOp sPtI (a :: Γ) t)
    (mk' : Comp SOp sReI Δ₁' u → Comp SOp sReI (a :: Γ) t)
    (hno : ∀ p, noSamp isSamplePt (mk p) = noSamp isSamplePt p)
    (hmap : ∀ p hp, reSampC sReFn (dropSamplePtC (mk p) ((hno p).trans hp)) =
      mk' (reSampC sReFn (dropSamplePtC p hp)))
    {c0 : Comp SOp sPtI Γ a} {p : Comp SOp sPtI Δ₁ u} {c' : Comp SOp sPtI Γ t}
    (h : c' = .bind c0 (mk (p.renameM ξ))) (hc' : noSamp isSamplePt c' = true)
    (h0 : noSamp isSamplePt c0 = true) (hp : noSamp isSamplePt p = true) :
    reSampC sReFn (dropSamplePtC c' hc') =
      .bind (reSampC sReFn (dropSamplePtC c0 h0)) (mk' ((reSampC sReFn (dropSamplePtC p hp)).renameM ξ)) := by
  have hpw := noSamp_ren ξ hp
  refine (reSamp_drop_eq (w := w) (hw0 := hw0) h hc' (and_t h0 ((hno _).trans hpw))).trans ?_
  change Comp.bind _ (reSampC sReFn (dropSamplePtC (mk _) _)) = _
  rw [hmap _ hpw, reSamp_drop_ren (w := w) (hw0 := hw0) ξ _ hp hpw]

private theorem reSamp_bind_ren2_eq {Γ Δ₁ Δ₂ Δ₁' Δ₂' a t}
    (ξ₁ : ∀ ⦃v⦄, Var Δ₁ v → Var Δ₁' v) (ξ₂ : ∀ ⦃v⦄, Var Δ₂ v → Var Δ₂' v)
    (mk : Comp SOp sPtI Δ₁' t → Comp SOp sPtI Δ₂' t → Comp SOp sPtI (a :: Γ) t)
    (mk' : Comp SOp sReI Δ₁' t → Comp SOp sReI Δ₂' t → Comp SOp sReI (a :: Γ) t)
    (hno : ∀ p q, noSamp isSamplePt (mk p q) = (noSamp isSamplePt p && noSamp isSamplePt q))
    (hmap : ∀ p q hp hq,
      reSampC sReFn (dropSamplePtC (mk p q) ((hno p q).trans (and_t hp hq))) =
        mk' (reSampC sReFn (dropSamplePtC p hp)) (reSampC sReFn (dropSamplePtC q hq)))
    {c0 : Comp SOp sPtI Γ a} {p : Comp SOp sPtI Δ₁ t} {q : Comp SOp sPtI Δ₂ t}
    {c' : Comp SOp sPtI Γ t} (h : c' = .bind c0 (mk (p.renameM ξ₁) (q.renameM ξ₂)))
    (hc' : noSamp isSamplePt c' = true) (h0 : noSamp isSamplePt c0 = true)
    (hp : noSamp isSamplePt p = true) (hq : noSamp isSamplePt q = true) :
    reSampC sReFn (dropSamplePtC c' hc') =
      .bind (reSampC sReFn (dropSamplePtC c0 h0))
        (mk' ((reSampC sReFn (dropSamplePtC p hp)).renameM ξ₁)
          ((reSampC sReFn (dropSamplePtC q hq)).renameM ξ₂)) := by
  have hpw := noSamp_ren ξ₁ hp
  have hqw := noSamp_ren ξ₂ hq
  refine (reSamp_drop_eq (w := w) (hw0 := hw0) h hc'
    (and_t h0 ((hno _ _).trans (and_t hpw hqw)))).trans ?_
  change Comp.bind _ (reSampC sReFn (dropSamplePtC (mk _ _) _)) = _
  rw [hmap _ _ hpw hqw, reSamp_drop_ren (w := w) (hw0 := hw0) ξ₁ _ hp hpw,
    reSamp_drop_ren (w := w) (hw0 := hw0) ξ₂ _ hq hqw]

/-- Extract `exprFitsW`, value post `Q`, and pure `exprWork` from `SessOK` on `qFree` `liftReE`. -/
theorem qFree_extract {Γ : List (Ty sSig)} {t : Ty sSig} {P : Env Γ → Prop} {e : Expr AOp Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ} (hq : LQF e) (h : SOK P (RE e) Q B)
    {ρ : Env Γ} (hp : P ρ) (hρ : EnvFitsW w enc ρ) :
    exprFitsW w enc e ρ ∧ Q ρ (e.eval ρ) ∧ exprWork opW e ρ ≤ B := by
  have heq : RE e = .ret (RX e) := liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 e hq
  have hf := h.fits ρ hp hρ; have hpo := h.post ρ hp hρ (e.eval ρ); have hd := h.dyn ρ hp hρ
  rw [heq] at hf hpo hd
  refine ⟨(exprFitsW_liftReX C K Dh encPt encT decT lam enc e ρ).mp hf,
    hpo (by change e.eval ρ ∈ gsupp _ A (pure ((RX e).eval ρ))
            rw [liftReX_eval C K Dh encPt encT decT lam e ρ]; exact Set.mem_singleton _), ?_⟩
  change exprWork Wd.f (RX e) ρ ≤ B at hd
  rwa [exprWork_liftReX C K Dh encPt encT decT lam Wd.f e ρ] at hd

/-- Build `SessOK` of `liftReE e` on a `qFree` expression directly from pure leaf obligations. -/
theorem liftReE_of_qFree {Γ : List (Ty sSig)} {t : Ty sSig} {P : Env Γ → Prop} (e : Expr AOp Γ t)
    {Q : Env Γ → t.denote → Prop} {B : ℕ} (hq : LQF e)
    (hfits : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc e ρ)
    (hqPost : ∀ ρ, P ρ → EnvFitsW w enc ρ → Q ρ (e.eval ρ))
    (hdyn : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprWork opW e ρ ≤ B) : SOK P (RE e) Q B :=
  Fig8LiftReSOK.SessOK.liftRe_ret e hq hfits hqPost hdyn

/-- Renaming invariance for `liftReE`. -/
theorem liftReE_renameM_ok {Γ Δ : List (Ty sSig)} {t : Ty sSig} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {P : Env Γ → Prop} {P' : Env Δ → Prop} {e : Expr AOp Γ t}
    {Q : Env Γ → t.denote → Prop} {Q' : Env Δ → t.denote → Prop} {B : ℕ} (h : SOK P (RE e) Q B)
    (hpull : ∀ ρ', P' ρ' → EnvFitsW w enc ρ' → ∃ ρ, P ρ ∧ EnvFitsW w enc ρ ∧
      (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) ∧ (∀ y, Q ρ y → Q' ρ' y)) :
    SOK P' (RE (e.renameM ξ)) Q' B := by
  rw [liftReE_renameM C K Dh encPt encT decT lam I hw0 ξ e]; exact h.renameM ξ hpull

/-- Renaming invariance for `liftReC`. -/
theorem liftReC_renameM_ok {Γ Δ : List (Ty sSig)} {t : Ty sSig} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {P : Env Γ → Prop} {P' : Env Δ → Prop} {c : Comp AOp (withAtomicSmp I) Γ t}
    {Q : Env Γ → t.denote → Prop} {Q' : Env Δ → t.denote → Prop} {B : ℕ} (h : SOK P (RC c) Q B)
    (hpull : ∀ ρ', P' ρ' → EnvFitsW w enc ρ' → ∃ ρ, P ρ ∧ EnvFitsW w enc ρ ∧
      (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) ∧ (∀ y, Q ρ y → Q' ρ' y)) :
    SOK P' (RC (c.renameM ξ)) Q' B := by
  rw [liftReC_renameM C K Dh encPt encT decT lam I hw0 ξ c]; exact h.renameM ξ hpull

private theorem sessOK_wk1 {Γ : List (Ty sSig)} {a t : Ty sSig} {cm : Comp SOp sReI Γ t}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} {B : ℕ} (h : SOK P cm Q B) :
    SOK (fun ρ' : Env (a :: Γ) => P (envTl ρ')) cm.wk1 (fun ρ' y => Q (envTl ρ') y) B :=
  h.renameM (fun _ v => .succ v) fun ρ' hp hρ' => by
    cases ρ' with | cons _ ρ => exact ⟨ρ, hp, hρ'.2, fun _ _ => rfl, fun _ hy => hy⟩

private theorem sessOK_wk2 {Γ : List (Ty sSig)} {a b t : Ty sSig} {cm : Comp SOp sReI Γ t}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} {B : ℕ} (h : SOK P cm Q B) :
    SOK (fun ρ' : Env (a :: b :: Γ) => P (envTl (envTl ρ'))) cm.wk2
      (fun ρ' y => Q (envTl (envTl ρ')) y) B :=
  h.renameM (fun _ v => .succ (.succ v)) fun ρ' hp hρ' => by
    rcases ρ' with _ | ⟨_, _ | ⟨_, ρ⟩⟩; exact ⟨ρ, hp, hρ'.2.2, fun _ _ => rfl, fun _ hy => hy⟩

private theorem sessOK_liftWk1 {Γ : List (Ty sSig)} {a b t : Ty sSig}
    {cm : Comp SOp sReI (a :: Γ) t} {P : Env (a :: Γ) → Prop} {Q : Env (a :: Γ) → t.denote → Prop}
    {B : ℕ} (h : SOK P cm Q B) :
    SOK (fun ρ' : Env (a :: b :: Γ) => P (.cons (envHd ρ') (envTl (envTl ρ'))))
      (cm.renameM lift1) (fun ρ' y => Q (.cons (envHd ρ') (envTl (envTl ρ'))) y) B :=
  h.renameM lift1 fun ρ' hp hρ' => by
    rcases ρ' with _ | ⟨x, _ | ⟨_, ρ⟩⟩
    exact ⟨.cons x ρ, hp, ⟨hρ'.1, hρ'.2.2⟩, fun _ v => by cases v <;> rfl, fun _ hy => hy⟩

private theorem sessOK_conseq_fits {Γ : List (Ty sSig)} {t : Ty sSig} {P P' : Env Γ → Prop}
    {cm : Comp SOp sReI Γ t} {Q : Env Γ → t.denote → Prop} {B : ℕ} (h : SOK P cm Q B)
    (hP : ∀ ρ, P' ρ → EnvFitsW w enc ρ → P ρ) : SOK P' cm Q B :=
  ⟨fun ρ hp hρ => h.fits ρ (hP ρ hp hρ) hρ, fun ρ hp hρ => h.post ρ (hP ρ hp hρ) hρ,
   fun ρ hp hρ => h.dyn ρ (hP ρ hp hρ) hρ⟩

/-- Call-site transfer for `callPureMacroAux f auxT Γ mac`. -/
theorem liftReE_callPureMacroAux {S₁ : Sig} (f : S₁.Base → Ty sSig) (auxT : Ty sSig)
    (Γ₁ : List (Ty S₁)) {a b : Ty sSig} {mac : Expr AOp [a, auxT] b}
    {P : Env [a, auxT] → Prop} {Q : Env [a, auxT] → b.denote → Prop} {B : ℕ} (h : SOK P (RE mac) Q B) :
    SOK (fun ρ : Env (a :: mapCtx f auxT Γ₁) =>
          P (.cons (envHd ρ) (.cons ((envTl ρ).get (auxVar f auxT Γ₁)) .nil)))
      (RE (callPureMacroAux f auxT Γ₁ mac))
      (fun ρ y => Q (.cons (envHd ρ) (.cons ((envTl ρ).get (auxVar f auxT Γ₁)) .nil)) y) B :=
  liftReE_renameM_ok _ h fun ρ' hp hρ' => by
    rcases ρ' with _ | ⟨x, ρ⟩
    exact ⟨_, hp, ⟨hρ'.1, envFitsW_get w enc ρ _ hρ'.2, trivial⟩,
      fun _ v => by rcases v with _ | _ | ⟨⟨⟩⟩ <;> rfl, fun _ hy => hy⟩

/-! ### Constants & variables (`0` work) -/

theorem liftReE_var {Γ : List (Ty sSig)} {t : Ty sSig} (P : Env Γ → Prop) (v : Var Γ t) :
    SOK P (RE (.var v)) (fun ρ y => y = ρ.get v) 0 :=
  SessOK.ret A Wd (fun _ _ _ => trivial) (fun _ _ _ => rfl) (fun _ _ _ => le_rfl)

theorem liftReE_unit {Γ : List (Ty sSig)} (P : Env Γ → Prop) : SOK P (RE .unit) (fun _ y => y = ()) 0 :=
  SessOK.ret A Wd (fun _ _ _ => trivial) (fun _ _ _ => rfl) (fun _ _ _ => le_rfl)

theorem liftReE_bool {Γ : List (Ty sSig)} (P : Env Γ → Prop) (b : Bool) :
    SOK P (RE (.bool b)) (fun _ y => y = b) 0 :=
  SessOK.ret A Wd (fun _ _ _ => trivial) (fun _ _ _ => rfl) (fun _ _ _ => le_rfl)

theorem liftReE_nat {Γ : List (Ty sSig)} (P : Env Γ → Prop) (n : ℕ) (hn : Fits w n) :
    SOK P (RE (.nat n)) (fun _ y => y = n) 0 :=
  SessOK.ret A Wd (fun _ _ _ => hn) (fun _ _ _ => rfl) (fun _ _ _ => le_rfl)

theorem liftReE_none {Γ : List (Ty sSig)} {t : Ty sSig} (P : Env Γ → Prop) :
    SOK P (RE (.none (t := t))) (fun _ y => y = none) 0 :=
  SessOK.ret A Wd (fun _ _ _ => trivial) (fun _ _ _ => rfl) (fun _ _ _ => le_rfl)

theorem liftReE_nil {Γ : List (Ty sSig)} {t : Ty sSig} (P : Env Γ → Prop) :
    SOK P (RE (.nil (t := t))) (fun _ y => y = []) 0 :=
  SessOK.ret A Wd (fun _ _ _ => trivial) (fun _ _ _ => rfl) (fun _ _ _ => le_rfl)

/-! ### Unary & binary constructors (`qFree`-agnostic) -/

private theorem liftReE_un_gen {Γ : List (Ty sSig)} {a b : Ty sSig} {P : Env Γ → Prop}
    {e : Expr AOp Γ a} (fe : Expr AOp Γ b) (retE : Expr SOp (a :: Γ) b)
    {Qa : Env Γ → a.denote → Prop} {Q : Env Γ → b.denote → Prop} {B : ℕ}
    (h : SOK P (RE e) Qa B) (hqImp : LQF fe → LQF e)
    (hunEq : ¬LQF fe → RE fe = .bind (RE e) (.ret retE))
    (hfQ : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc e ρ → Qa ρ (e.eval ρ) → exprFitsW w enc fe ρ)
    (hpQ : ∀ ρ, P ρ → Qa ρ (e.eval ρ) → Q ρ (fe.eval ρ))
    (hwQ : ∀ ρ, exprWork opW fe ρ = exprWork opW e ρ)
    (hfR : ∀ x ρ, P ρ → Qa ρ x → exprFitsW w enc retE (.cons x ρ))
    (hpR : ∀ x ρ, P ρ → Qa ρ x → Q ρ (retE.eval (.cons x ρ)))
    (hwR : ∀ x ρ, exprWork Wd.f retE (.cons x ρ) = 0) : SOK P (RE fe) Q B := by
  by_cases hq : LQF fe
  · have hqa := hqImp hq
    exact liftReE_of_qFree fe hq (fun ρ hp hρ => let r := qFree_extract hqa h hp hρ; hfQ ρ hp hρ r.1 r.2.1)
      (fun ρ hp hρ => hpQ ρ hp (qFree_extract hqa h hp hρ).2.1)
      (fun ρ hp hρ => (hwQ ρ).trans_le (qFree_extract hqa h hp hρ).2.2)
  · rw [hunEq hq]
    exact (SessOK.bind h (SessOK.ret A Wd (e := retE)
      (fun ρ h _ => by rcases ρ with _ | ⟨x, ρ⟩; exact hfR x ρ h.1 h.2)
      (fun ρ h _ => by rcases ρ with _ | ⟨x, ρ⟩; exact hpR x ρ h.1 h.2)
      (fun ρ _ _ => by rcases ρ with _ | ⟨x, ρ⟩; exact (hwR x ρ).le))) <~ (Nat.add_zero B).le

private theorem liftReE_un_triv {Γ : List (Ty sSig)} {a b : Ty sSig} {P : Env Γ → Prop}
    {e : Expr AOp Γ a} (fe : Expr AOp Γ b) (retE : Expr SOp (a :: Γ) b) (g : a.denote → b.denote)
    {Qa : Env Γ → a.denote → Prop} {B : ℕ} (h : SOK P (RE e) Qa B)
    (hEq : lE0 fe = guardQ sTbl (RX fe) (.bind (lE0 e) (.ret retE)) := by rfl)
    (hfQ : ∀ ρ, exprFitsW w enc fe ρ = exprFitsW w enc e ρ := by intro _; rfl)
    (heQ : ∀ ρ, fe.eval ρ = g (e.eval ρ) := by intro _; rfl)
    (hwQ : ∀ ρ, exprWork opW fe ρ = exprWork opW e ρ := by intro _; rfl)
    (hfR : ∀ x ρ, exprFitsW w enc retE (.cons x ρ) := by intro _ _; trivial)
    (heR : ∀ x ρ, retE.eval (.cons x ρ) = g x := by intro _ _; rfl)
    (hwR : ∀ x ρ, exprWork Wd.f retE (.cons x ρ) = 0 := by intro _ _; rfl)
    (hqImp : LQF fe → LQF e := by exact id) :
    SOK P (RE fe) (fun ρ y => ∃ x, Qa ρ x ∧ y = g x) B :=
  liftReE_un_gen fe retE h hqImp (fun hq => liftReE_un_eq e fe retE hq hEq)
    (fun ρ _ _ hf _ => (hfQ ρ).mpr hf) (fun ρ _ hx => ⟨e.eval ρ, hx, heQ ρ⟩) hwQ
    (fun x ρ _ _ => hfR x ρ) (fun x ρ _ hx => ⟨x, hx, heR x ρ⟩) hwR

theorem liftReE_fst {Γ : List (Ty sSig)} {a b : Ty sSig} {P : Env Γ → Prop}
    {e : Expr AOp Γ (.prod a b)} {Qa : Env Γ → a.denote × b.denote → Prop} {B : ℕ}
    (h : SOK P (RE e) Qa B) : SOK P (RE (.fst e)) (fun ρ y => ∃ p, Qa ρ p ∧ y = p.1) B :=
  liftReE_un_triv (.fst e) (.fst (.var .zero)) Prod.fst h

theorem liftReE_snd {Γ : List (Ty sSig)} {a b : Ty sSig} {P : Env Γ → Prop}
    {e : Expr AOp Γ (.prod a b)} {Qa : Env Γ → a.denote × b.denote → Prop} {B : ℕ}
    (h : SOK P (RE e) Qa B) : SOK P (RE (.snd e)) (fun ρ y => ∃ p, Qa ρ p ∧ y = p.2) B :=
  liftReE_un_triv (.snd e) (.snd (.var .zero)) Prod.snd h

theorem liftReE_not {Γ : List (Ty sSig)} {P : Env Γ → Prop} {e : Expr AOp Γ .bool}
    {Qa : Env Γ → Bool → Prop} {B : ℕ} (h : SOK P (RE e) Qa B) :
    SOK P (RE (.not e)) (fun ρ y => ∃ b, Qa ρ b ∧ y = !b) B :=
  liftReE_un_triv (.not e) (.not (.var .zero)) (!·) h

theorem liftReE_inl {Γ : List (Ty sSig)} {a b : Ty sSig} {P : Env Γ → Prop} {e : Expr AOp Γ a}
    {Qa : Env Γ → a.denote → Prop} {B : ℕ} (h : SOK P (RE e) Qa B) :
    SOK P (RE (.inl (u := b) e)) (fun ρ y => ∃ x, Qa ρ x ∧ y = Sum.inl x) B :=
  liftReE_un_triv (.inl (u := b) e) (.inl (.var .zero)) Sum.inl h

theorem liftReE_inr {Γ : List (Ty sSig)} {a b : Ty sSig} {P : Env Γ → Prop} {e : Expr AOp Γ b}
    {Qb : Env Γ → b.denote → Prop} {B : ℕ} (h : SOK P (RE e) Qb B) :
    SOK P (RE (.inr (t := a) e)) (fun ρ y => ∃ x, Qb ρ x ∧ y = Sum.inr x) B :=
  liftReE_un_triv (.inr (t := a) e) (.inr (.var .zero)) Sum.inr h

theorem liftReE_some {Γ : List (Ty sSig)} {a : Ty sSig} {P : Env Γ → Prop} {e : Expr AOp Γ a}
    {Qa : Env Γ → a.denote → Prop} {B : ℕ} (h : SOK P (RE e) Qa B) :
    SOK P (RE (.some e)) (fun ρ y => ∃ x, Qa ρ x ∧ y = some x) B :=
  liftReE_un_triv (.some e) (.some (.var .zero)) some h

theorem liftReE_tconst {Γ : List (Ty sSig)} {a : Ty sSig} {P : Env Γ → Prop} {e : Expr AOp Γ a}
    {Qa : Env Γ → a.denote → Prop} {B : ℕ} (h : SOK P (RE e) Qa B) :
    SOK P (RE (.tconst e)) (fun ρ y => ∃ x, Qa ρ x ∧ y = fun _ => x) B :=
  liftReE_un_triv (.tconst e) (.tconst (.var .zero)) (fun x _ => x) h

theorem liftReE_mulK {Γ : List (Ty sSig)} {P : Env Γ → Prop} (k : ℕ) (hk : Fits w k)
    {e : Expr AOp Γ .nat} {Qa : Env Γ → ℕ → Prop} {B : ℕ} (h : SOK P (RE e) Qa B)
    (hfit : ∀ ρ x, P ρ → Qa ρ x → Fits w (k * x)) :
    SOK P (RE (.mulK k e)) (fun ρ y => ∃ n, Qa ρ n ∧ y = k * n) B :=
  liftReE_un_gen (.mulK k e) (.mulK k (.var .zero)) h id (fun hq => liftReE_un_eq e _ _ hq rfl)
    (fun ρ hp _ hf hx => ⟨hk, hf, hfit ρ _ hp hx⟩) (fun ρ _ hx => ⟨e.eval ρ, hx, rfl⟩) (fun _ => rfl)
    (fun x ρ hp hx => ⟨hk, trivial, hfit ρ x hp hx⟩) (fun x _ _ hx => ⟨x, hx, rfl⟩) (fun _ _ => rfl)

theorem liftReE_divK {Γ : List (Ty sSig)} {P : Env Γ → Prop} (k : ℕ) (hk : Fits w k)
    {e : Expr AOp Γ .nat} {Qa : Env Γ → ℕ → Prop} {B : ℕ} (h : SOK P (RE e) Qa B) :
    SOK P (RE (.divK k e)) (fun ρ y => ∃ n, Qa ρ n ∧ y = n / k) B :=
  liftReE_un_gen (.divK k e) (.divK k (.var .zero)) h id (fun hq => liftReE_un_eq e _ _ hq rfl)
    (fun _ _ _ hf _ => ⟨hk, hf⟩) (fun ρ _ hx => ⟨e.eval ρ, hx, rfl⟩) (fun _ => rfl)
    (fun _ _ _ _ => ⟨hk, trivial⟩) (fun x _ _ hx => ⟨x, hx, rfl⟩) (fun _ _ => rfl)

theorem liftReE_modK {Γ : List (Ty sSig)} {P : Env Γ → Prop} (k : ℕ) (hk : Fits w k)
    {e : Expr AOp Γ .nat} {Qa : Env Γ → ℕ → Prop} {B : ℕ} (h : SOK P (RE e) Qa B) :
    SOK P (RE (.modK k e)) (fun ρ y => ∃ n, Qa ρ n ∧ y = n % k) B :=
  liftReE_un_gen (.modK k e) (.modK k (.var .zero)) h id (fun hq => liftReE_un_eq e _ _ hq rfl)
    (fun _ _ _ hf _ => ⟨hk, hf⟩) (fun ρ _ hx => ⟨e.eval ρ, hx, rfl⟩) (fun _ => rfl)
    (fun _ _ _ _ => ⟨hk, trivial⟩) (fun x _ _ hx => ⟨x, hx, rfl⟩) (fun _ _ => rfl)

theorem liftReE_len {Γ : List (Ty sSig)} {a : Ty sSig} {P : Env Γ → Prop} {e : Expr AOp Γ (.list a)}
    {Qa : Env Γ → List a.denote → Prop} {B : ℕ} (h : SOK P (RE e) Qa B) :
    SOK P (RE (.len e)) (fun ρ y => ∃ l, Qa ρ l ∧ y = l.length) B :=
  liftReE_un_triv (.len e) (.len (.var .zero)) List.length h

omit [BitCodec Pt] [SampleableType Pt] in
private theorem lqf_and {Γ : List (Ty sSig)} {a b : Ty sSig} {e₁ : Expr AOp Γ a} {e₂ : Expr AOp Γ b}
    (h : (qFree sTbl (RX e₁) && qFree sTbl (RX e₂)) = true) : LQF e₁ ∧ LQF e₂ := by
  simpa only [LiftQFree, Bool.and_eq_true] using h

private theorem liftReE_bin_gen {Γ : List (Ty sSig)} {a b c : Ty sSig} {P : Env Γ → Prop}
    {e₁ : Expr AOp Γ a} {e₂ : Expr AOp Γ b} (fe : Expr AOp Γ c) (retE : Expr SOp (b :: a :: Γ) c)
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop} {Q : Env Γ → c.denote → Prop}
    {B₁ B₂ : ℕ} (h₁ : SOK P (RE e₁) Qa B₁) (h₂ : SOK P (RE e₂) Qb B₂)
    (hqImp : LQF fe → LQF e₁ ∧ LQF e₂)
    (hbinEq : ¬LQF fe → RE fe = .bind (RE e₁) (.bind (RE e₂).wk1 (.ret retE)))
    (hfQ : ∀ ρ, P ρ → exprFitsW w enc e₁ ρ → exprFitsW w enc e₂ ρ →
      Qa ρ (e₁.eval ρ) → Qb ρ (e₂.eval ρ) → exprFitsW w enc fe ρ)
    (hpQ : ∀ ρ, P ρ → Qa ρ (e₁.eval ρ) → Qb ρ (e₂.eval ρ) → Q ρ (fe.eval ρ))
    (hwQ : ∀ ρ, exprWork opW fe ρ = exprWork opW e₁ ρ + exprWork opW e₂ ρ)
    (hfR : ∀ x y ρ, P ρ → Qa ρ x → Qb ρ y → exprFitsW w enc retE (.cons y (.cons x ρ)))
    (hpR : ∀ x y ρ, P ρ → Qa ρ x → Qb ρ y → Q ρ (retE.eval (.cons y (.cons x ρ))))
    (hwR : ∀ x y ρ, exprWork Wd.f retE (.cons y (.cons x ρ)) = 0) : SOK P (RE fe) Q (B₁ + B₂) := by
  by_cases hq : LQF fe
  · have hq12 := hqImp hq
    exact liftReE_of_qFree fe hq
      (fun ρ hp hρ => let r₁ := qFree_extract hq12.1 h₁ hp hρ; let r₂ := qFree_extract hq12.2 h₂ hp hρ
        hfQ ρ hp r₁.1 r₂.1 r₁.2.1 r₂.2.1)
      (fun ρ hp hρ => hpQ ρ hp (qFree_extract hq12.1 h₁ hp hρ).2.1 (qFree_extract hq12.2 h₂ hp hρ).2.1)
      (fun ρ hp hρ => (hwQ ρ).trans_le
        (Nat.add_le_add (qFree_extract hq12.1 h₁ hp hρ).2.2 (qFree_extract hq12.2 h₂ hp hρ).2.2))
  · rw [hbinEq hq]
    exact SessOK.bind h₁ ((SessOK.bind ((sessOK_wk1 h₂).conseq (fun _ h => h.1) (fun _ _ _ hy => hy) le_rfl)
      (SessOK.ret A Wd (e := retE)
        (fun ρ h _ => by rcases ρ with _ | ⟨y, _ | ⟨x, ρ⟩⟩; exact hfR x y ρ h.1.1 h.1.2 h.2)
        (fun ρ h _ => by rcases ρ with _ | ⟨y, _ | ⟨x, ρ⟩⟩; exact hpR x y ρ h.1.1 h.1.2 h.2)
        (fun ρ _ _ => by rcases ρ with _ | ⟨y, _ | ⟨x, ρ⟩⟩; exact (hwR x y ρ).le))) <~ (Nat.add_zero B₂).le)

private theorem liftReE_bin_triv {Γ : List (Ty sSig)} {a b c : Ty sSig} {P : Env Γ → Prop}
    {e₁ : Expr AOp Γ a} {e₂ : Expr AOp Γ b} (fe : Expr AOp Γ c) (retE : Expr SOp (b :: a :: Γ) c)
    (g : a.denote → b.denote → c.denote) {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
    {B₁ B₂ : ℕ} (h₁ : SOK P (RE e₁) Qa B₁) (h₂ : SOK P (RE e₂) Qb B₂)
    (hqImp : LQF fe → LQF e₁ ∧ LQF e₂ := by exact lqf_and)
    (hEq : lE0 fe = guardQ sTbl (RX fe) (.bind (lE0 e₁) (.bind (lE0 e₂).wk1 (.ret retE))) := by rfl)
    (hfQ : ∀ ρ, exprFitsW w enc e₁ ρ → exprFitsW w enc e₂ ρ → exprFitsW w enc fe ρ := by
      intro _ h1 h2; exact ⟨h1, h2⟩)
    (heQ : ∀ ρ, fe.eval ρ = g (e₁.eval ρ) (e₂.eval ρ) := by intro _; rfl)
    (hwQ : ∀ ρ, exprWork opW fe ρ = exprWork opW e₁ ρ + exprWork opW e₂ ρ := by intro _; rfl)
    (hfR : ∀ x y ρ, exprFitsW w enc retE (.cons y (.cons x ρ)) := by intro _ _ _; exact ⟨trivial, trivial⟩)
    (heR : ∀ x y ρ, retE.eval (.cons y (.cons x ρ)) = g x y := by intro _ _ _; rfl)
    (hwR : ∀ x y ρ, exprWork Wd.f retE (.cons y (.cons x ρ)) = 0 := by intro _ _ _; rfl) :
    SOK P (RE fe) (fun ρ z => ∃ x y, Qa ρ x ∧ Qb ρ y ∧ z = g x y) (B₁ + B₂) :=
  liftReE_bin_gen fe retE h₁ h₂ hqImp (fun hq => liftReE_bin_eq e₁ e₂ fe retE hq hEq)
    (fun ρ _ hf₁ hf₂ _ _ => hfQ ρ hf₁ hf₂) (fun ρ _ hx hy => ⟨e₁.eval ρ, e₂.eval ρ, hx, hy, heQ ρ⟩)
    hwQ (fun x y ρ _ _ _ => hfR x y ρ) (fun x y ρ _ hx hy => ⟨x, y, hx, hy, heR x y ρ⟩) hwR

theorem liftReE_pair {Γ : List (Ty sSig)} {a b : Ty sSig} {P : Env Γ → Prop}
    {e₁ : Expr AOp Γ a} {e₂ : Expr AOp Γ b} {Qa : Env Γ → a.denote → Prop}
    {Qb : Env Γ → b.denote → Prop} {B₁ B₂ : ℕ} (h₁ : SOK P (RE e₁) Qa B₁) (h₂ : SOK P (RE e₂) Qb B₂) :
    SOK P (RE (.pair e₁ e₂)) (fun ρ y => Qa ρ y.1 ∧ Qb ρ y.2) (B₁ + B₂) :=
  liftReE_bin_gen (.pair e₁ e₂) (.pair (.var (.succ .zero)) (.var .zero)) h₁ h₂
    lqf_and (fun hq => liftReE_bin_eq e₁ e₂ _ _ hq rfl)
    (fun _ _ hf₁ hf₂ _ _ => ⟨hf₁, hf₂⟩) (fun _ _ hx hy => ⟨hx, hy⟩) (fun _ => rfl)
    (fun _ _ _ _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ _ hx hy => ⟨hx, hy⟩) (fun _ _ _ => rfl)

theorem liftReE_add {Γ : List (Ty sSig)} {P : Env Γ → Prop} {e₁ e₂ : Expr AOp Γ .nat}
    {Qa Qb : Env Γ → ℕ → Prop} {B₁ B₂ : ℕ} (h₁ : SOK P (RE e₁) Qa B₁) (h₂ : SOK P (RE e₂) Qb B₂)
    (hfit : ∀ ρ x y, P ρ → Qa ρ x → Qb ρ y → Fits w (x + y)) :
    SOK P (RE (.add e₁ e₂)) (fun ρ z => ∃ x y, Qa ρ x ∧ Qb ρ y ∧ z = x + y) (B₁ + B₂) :=
  liftReE_bin_gen (.add e₁ e₂) (.add (.var (.succ .zero)) (.var .zero)) h₁ h₂
    lqf_and (fun hq => liftReE_bin_eq e₁ e₂ _ _ hq rfl)
    (fun ρ hp hf₁ hf₂ hx hy => ⟨hf₁, hf₂, hfit ρ _ _ hp hx hy⟩)
    (fun ρ _ hx hy => ⟨e₁.eval ρ, e₂.eval ρ, hx, hy, rfl⟩) (fun _ => rfl)
    (fun x y ρ hp hx hy => ⟨trivial, trivial, hfit ρ x y hp hx hy⟩)
    (fun x y _ _ hx hy => ⟨x, y, hx, hy, rfl⟩) (fun _ _ _ => rfl)

theorem liftReE_sub {Γ : List (Ty sSig)} {P : Env Γ → Prop} {e₁ e₂ : Expr AOp Γ .nat}
    {Qa Qb : Env Γ → ℕ → Prop} {B₁ B₂ : ℕ} (h₁ : SOK P (RE e₁) Qa B₁) (h₂ : SOK P (RE e₂) Qb B₂) :
    SOK P (RE (.sub e₁ e₂)) (fun ρ z => ∃ x y, Qa ρ x ∧ Qb ρ y ∧ z = x - y) (B₁ + B₂) :=
  liftReE_bin_triv (.sub e₁ e₂) (.sub (.var (.succ .zero)) (.var .zero)) (· - ·) h₁ h₂

theorem liftReE_lt {Γ : List (Ty sSig)} {P : Env Γ → Prop} {e₁ e₂ : Expr AOp Γ .nat}
    {Qa Qb : Env Γ → ℕ → Prop} {B₁ B₂ : ℕ} (h₁ : SOK P (RE e₁) Qa B₁) (h₂ : SOK P (RE e₂) Qb B₂) :
    SOK P (RE (.lt e₁ e₂)) (fun ρ z => ∃ x y, Qa ρ x ∧ Qb ρ y ∧ z = decide (x < y)) (B₁ + B₂) :=
  liftReE_bin_triv (.lt e₁ e₂) (.lt (.var (.succ .zero)) (.var .zero)) (fun x y => decide (x < y)) h₁ h₂

theorem liftReE_eqN {Γ : List (Ty sSig)} {P : Env Γ → Prop} {e₁ e₂ : Expr AOp Γ .nat}
    {Qa Qb : Env Γ → ℕ → Prop} {B₁ B₂ : ℕ} (h₁ : SOK P (RE e₁) Qa B₁) (h₂ : SOK P (RE e₂) Qb B₂) :
    SOK P (RE (.eqN e₁ e₂)) (fun ρ z => ∃ x y, Qa ρ x ∧ Qb ρ y ∧ z = decide (x = y)) (B₁ + B₂) :=
  liftReE_bin_triv (.eqN e₁ e₂) (.eqN (.var (.succ .zero)) (.var .zero)) (fun x y => decide (x = y)) h₁ h₂

theorem liftReE_and {Γ : List (Ty sSig)} {P : Env Γ → Prop} {e₁ e₂ : Expr AOp Γ .bool}
    {Qa Qb : Env Γ → Bool → Prop} {B₁ B₂ : ℕ} (h₁ : SOK P (RE e₁) Qa B₁) (h₂ : SOK P (RE e₂) Qb B₂) :
    SOK P (RE (.and e₁ e₂)) (fun ρ z => ∃ x y, Qa ρ x ∧ Qb ρ y ∧ z = (x && y)) (B₁ + B₂) :=
  liftReE_bin_triv (.and e₁ e₂) (.and (.var (.succ .zero)) (.var .zero)) (· && ·) h₁ h₂

theorem liftReE_cons {Γ : List (Ty sSig)} {a : Ty sSig} {P : Env Γ → Prop}
    {e₁ : Expr AOp Γ a} {e₂ : Expr AOp Γ (.list a)} {Qa : Env Γ → a.denote → Prop}
    {Ql : Env Γ → List a.denote → Prop} {B₁ B₂ : ℕ} (h₁ : SOK P (RE e₁) Qa B₁)
    (h₂ : SOK P (RE e₂) Ql B₂) (hfit : ∀ ρ l, P ρ → Ql ρ l → Fits w (l.length + 1)) :
    SOK P (RE (.cons e₁ e₂)) (fun ρ z => ∃ x l, Qa ρ x ∧ Ql ρ l ∧ z = x :: l) (B₁ + B₂) :=
  liftReE_bin_gen (.cons e₁ e₂) (.cons (.var (.succ .zero)) (.var .zero)) h₁ h₂
    lqf_and (fun hq => liftReE_bin_eq e₁ e₂ _ _ hq rfl)
    (fun ρ hp hf₁ hf₂ _ hl => ⟨hf₁, hf₂, hfit ρ _ hp hl⟩)
    (fun ρ _ hx hl => ⟨e₁.eval ρ, e₂.eval ρ, hx, hl, rfl⟩) (fun _ => rfl)
    (fun _ l ρ hp _ hl => ⟨trivial, trivial, hfit ρ l hp hl⟩)
    (fun x l _ _ hx hl => ⟨x, l, hx, hl, rfl⟩) (fun _ _ _ => rfl)

theorem liftReE_take {Γ : List (Ty sSig)} {a : Ty sSig} {P : Env Γ → Prop}
    {en : Expr AOp Γ .nat} {el : Expr AOp Γ (.list a)} {Qn : Env Γ → ℕ → Prop}
    {Ql : Env Γ → List a.denote → Prop} {B₁ B₂ : ℕ} (h₁ : SOK P (RE en) Qn B₁)
    (h₂ : SOK P (RE el) Ql B₂) :
    SOK P (RE (.take en el)) (fun ρ z => ∃ n l, Qn ρ n ∧ Ql ρ l ∧ z = l.take n) (B₁ + B₂) :=
  liftReE_bin_triv (.take en el) (.take (.var (.succ .zero)) (.var .zero)) (fun n l => l.take n) h₁ h₂

theorem liftReE_appendL {Γ : List (Ty sSig)} {a : Ty sSig} {P : Env Γ → Prop} (Kc : ℕ)
    (hKc : Fits w Kc) {e₁ e₂ : Expr AOp Γ (.list a)} {Q₁ Q₂ : Env Γ → List a.denote → Prop}
    {B₁ B₂ : ℕ} (h₁ : SOK P (RE e₁) Q₁ B₁) (h₂ : SOK P (RE e₂) Q₂ B₂) :
    SOK P (RE (.appendL Kc e₁ e₂))
      (fun ρ z => ∃ l₁ l₂, Q₁ ρ l₁ ∧ Q₂ ρ l₂ ∧ z = (l₁ ++ l₂).take Kc) (B₁ + B₂) :=
  liftReE_bin_triv (.appendL Kc e₁ e₂) (.appendL Kc (.var (.succ .zero)) (.var .zero))
    (fun l₁ l₂ => (l₁ ++ l₂).take Kc) h₁ h₂ (hfQ := fun _ h1 h2 => ⟨hKc, h1, h2⟩)
    (hfR := fun _ _ _ => ⟨hKc, trivial, trivial⟩)

theorem liftReE_tget {Γ : List (Ty sSig)} {a : Ty sSig} {P : Env Γ → Prop}
    {em : Expr AOp Γ (.tbl a)} {ei : Expr AOp Γ .nat} {Qm : Env Γ → (ℕ → a.denote) → Prop}
    {Qi : Env Γ → ℕ → Prop} {B₁ B₂ : ℕ} (h₁ : SOK P (RE em) Qm B₁) (h₂ : SOK P (RE ei) Qi B₂) :
    SOK P (RE (.tget em ei)) (fun ρ z => ∃ m i, Qm ρ m ∧ Qi ρ i ∧ z = m i) (B₁ + B₂) :=
  liftReE_bin_triv (.tget em ei) (.tget (.var (.succ .zero)) (.var .zero)) (fun m i => m i) h₁ h₂

theorem liftReE_tset {Γ : List (Ty sSig)} {a : Ty sSig} {P : Env Γ → Prop}
    {em : Expr AOp Γ (.tbl a)} {ei : Expr AOp Γ .nat} {ea : Expr AOp Γ a}
    {Qm : Env Γ → (ℕ → a.denote) → Prop} {Qi : Env Γ → ℕ → Prop} {Qa : Env Γ → a.denote → Prop}
    {B₁ B₂ B₃ : ℕ} (h₁ : SOK P (RE em) Qm B₁) (h₂ : SOK P (RE ei) Qi B₂) (h₃ : SOK P (RE ea) Qa B₃) :
    SOK P (RE (.tset em ei ea))
      (fun ρ z => ∃ m i v, Qm ρ m ∧ Qi ρ i ∧ Qa ρ v ∧ z = Function.update m i v) (B₁ + (B₂ + B₃)) := by
  by_cases hq : LQF (.tset em ei ea)
  · simp only [LiftQFree, liftReX, inlOpsE, qFree, Bool.and_eq_true] at hq
    exact liftReE_of_qFree (.tset em ei ea) (by simp [LiftQFree, liftReX, inlOpsE, qFree, hq])
      (fun ρ hp hρ => ⟨(qFree_extract hq.1.1 h₁ hp hρ).1, (qFree_extract hq.1.2 h₂ hp hρ).1,
        (qFree_extract hq.2 h₃ hp hρ).1⟩)
      (fun ρ hp hρ => ⟨em.eval ρ, ei.eval ρ, ea.eval ρ, (qFree_extract hq.1.1 h₁ hp hρ).2.1,
        (qFree_extract hq.1.2 h₂ hp hρ).2.1, (qFree_extract hq.2 h₃ hp hρ).2.1,
        by funext j; simp [Expr.eval, Function.update]⟩)
      (fun ρ hp hρ => by
        have := (qFree_extract hq.1.1 h₁ hp hρ).2.2; have := (qFree_extract hq.1.2 h₂ hp hρ).2.2
        have := (qFree_extract hq.2 h₃ hp hρ).2.2
        change exprWork _ em ρ + exprWork _ ei ρ + exprWork _ ea ρ ≤ _; omega)
  · have hei := lE_noSamp (K := K) (decT := decT) (I := I) ei
    have hea := lE_noSamp (K := K) (decT := decT) (I := I) ea
    have heiw := noSamp_ren (Δ := .tbl a :: Γ) (fun _ v => .succ v) hei
    have heaw := noSamp_ren (Δ := .nat :: .tbl a :: Γ) (fun _ v => .succ (.succ v)) hea
    have hcomp : RE (.tset em ei ea) = .bind (RE em) (.bind (RE ei).wk1 (.bind (RE ea).wk2
        (.ret (.tset (.var (.succ (.succ .zero))) (.var (.succ .zero)) (.var .zero))))) := by
      refine (reSamp_drop_eq (w := w) (hw0 := hw0) (lE_guardQ (I := I) (.tset em ei ea)
        (.bind (lE0 em) (.bind (lE0 ei).wk1 (.bind (lE0 ea).wk2
          (.ret (.tset (.var (.succ (.succ .zero))) (.var (.succ .zero)) (.var .zero)))))) rfl hq) _
        (and_t (lE_noSamp (K := K) (decT := decT) (I := I) em) (and_t heiw (and_t heaw rfl)))).trans ?_
      change Comp.bind _ (Comp.bind _ (Comp.bind _ (.ret _))) = _
      congr 1; congr 1
      · exact reSamp_drop_ren (w := w) (hw0 := hw0) (fun _ v => .succ v) _ hei heiw
      · congr 1; exact reSamp_drop_ren (w := w) (hw0 := hw0) (fun _ v => .succ (.succ v)) _ hea heaw
    rw [hcomp]
    refine SessOK.bind h₁ (SessOK.bind ((sessOK_wk1 h₂).conseq (fun _ h => h.1) (fun _ _ _ hy => hy) le_rfl)
      ((SessOK.bind ((sessOK_wk2 h₃).conseq (fun _ h => h.1.1) (fun _ _ _ hy => hy) le_rfl)
        (SessOK.ret A Wd (e := .tset (.var (.succ (.succ .zero))) (.var (.succ .zero)) (.var .zero))
          (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
          (fun ρ h _ => by
            rcases ρ with _ | ⟨v, _ | ⟨i, _ | ⟨m, _⟩⟩⟩
            exact ⟨m, i, v, h.1.1.2, h.1.2, h.2, by
              funext j; by_cases hj : j = i <;> simp [Expr.eval, Function.update, hj]⟩)
          (fun _ _ _ => le_rfl))) <~ (Nat.add_zero B₃).le))

/-! ### Control flow (`letE`, `ite`, `caseOpt`, `caseSum`) -/

theorem liftReE_letE {Γ : List (Ty sSig)} {a b : Ty sSig} {P : Env Γ → Prop}
    {e : Expr AOp Γ a} {body : Expr AOp (a :: Γ) b} {Qa : Env Γ → a.denote → Prop}
    {Qb : Env Γ → b.denote → Prop} {Be Bb : ℕ} (he : SOK P (RE e) Qa Be)
    (hb : SOK (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (RE body)
      (fun ρ' y => Qb (envTl ρ') y) Bb) : SOK P (RE (.letE e body)) Qb (Be + Bb) := by
  by_cases hq : LQF (.letE e body)
  · have hq12 : LQF e ∧ LQF body := by simpa only [LiftQFree, liftReX, inlOpsE, qFree, Bool.and_eq_true] using hq
    have hrun : ∀ ρ, P ρ → EnvFitsW w enc ρ →
        (exprFitsW w enc e ρ ∧ Qa ρ (e.eval ρ) ∧ exprWork opW e ρ ≤ Be) ∧
        (exprFitsW w enc body (.cons (e.eval ρ) ρ) ∧ Qb ρ (body.eval (.cons (e.eval ρ) ρ)) ∧
          exprWork opW body (.cons (e.eval ρ) ρ) ≤ Bb) := fun ρ hp hρ =>
      let re := qFree_extract hq12.1 he hp hρ
      ⟨re, qFree_extract hq12.2 hb (ρ := .cons (e.eval ρ) ρ) ⟨hp, re.2.1⟩ ⟨exprFitsW_val w enc e ρ hρ re.1, hρ⟩⟩
    exact liftReE_of_qFree (.letE e body) hq (fun ρ hp hρ => ⟨(hrun ρ hp hρ).1.1, (hrun ρ hp hρ).2.1⟩)
      (fun ρ hp hρ => (hrun ρ hp hρ).2.2.1)
      (fun ρ hp hρ => Nat.add_le_add (hrun ρ hp hρ).1.2.2 (hrun ρ hp hρ).2.2.2)
  · have hcomp : RE (.letE e body) = .bind (RE e) (RE body) :=
      reSamp_drop_eq (w := w) (hw0 := hw0)
        (lE_guardQ (I := I) (.letE e body) (.bind (lE0 e) (lE0 body)) rfl hq) _
        (and_t (lE_noSamp (K := K) (decT := decT) (I := I) e) (lE_noSamp (K := K) (decT := decT) (I := I) body))
    rw [hcomp]; exact SessOK.bind he hb

private theorem bind_ite_var0 {Γ : List (Ty sSig)} {a : Ty sSig} {P : Env Γ → Prop}
    {c : Expr AOp Γ .bool} {ct cf : Comp SOp sReI Γ a} {Qc : Env Γ → Bool → Prop}
    {Q : Env Γ → a.denote → Prop} {Bc Bbody : ℕ} (hc : SOK P (RE c) Qc Bc)
    (ht : SOK (fun ρ => P ρ ∧ Qc ρ true) ct Q Bbody)
    (hf : SOK (fun ρ => P ρ ∧ Qc ρ false) cf Q Bbody) :
    SOK P (.bind (RE c) (.ite (.var .zero) ct.wk1 cf.wk1)) Q (Bc + Bbody) :=
  SessOK.bind hc
    ((SessOK.ite (w := w) (enc := enc) (A := A) (W := Wd) (b := .var .zero) (Bb := 0)
      (fun _ _ _ => ⟨trivial, le_rfl⟩)
      ((sessOK_wk1 ht).conseq (fun ρ h => ⟨h.1.1, by rw [env_eval_var0] at h; simpa [h.2] using h.1.2⟩)
        (fun _ _ _ hy => hy) le_rfl)
      ((sessOK_wk1 hf).conseq (fun ρ h => ⟨h.1.1, by rw [env_eval_var0] at h; simpa [h.2] using h.1.2⟩)
        (fun _ _ _ hy => hy) le_rfl)) <~ (Nat.zero_add Bbody).le)

private theorem bind_caseOpt_var0 {Γ : List (Ty sSig)} {a t : Ty sSig} {P : Env Γ → Prop}
    {e : Expr AOp Γ (.opt a)} {cn : Comp SOp sReI Γ t} {cs : Comp SOp sReI (a :: Γ) t}
    {Qe : Env Γ → Option a.denote → Prop} {Qa : Env Γ → a.denote → Prop}
    {Q : Env Γ → t.denote → Prop} {Be Bbody : ℕ} (he : SOK P (RE e) Qe Be)
    (hSome : ∀ ρ x, P ρ → Qe ρ (some x) → Qa ρ x) (hn : SOK (fun ρ => P ρ ∧ Qe ρ none) cn Q Bbody)
    (hs : SOK (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) cs (fun ρ' y => Q (envTl ρ') y) Bbody) :
    SOK P (.bind (RE e) (.caseOpt (.var .zero) cn.wk1 (cs.renameM lift1))) Q (Be + Bbody) :=
  SessOK.bind he
    ((SessOK.caseOpt (w := w) (enc := enc) (A := A) (W := Wd) (e := .var .zero) (Be := 0)
      (Qa := fun ρ' x => Qa (envTl ρ') x)
      (fun ρ' h _ => ⟨trivial, le_rfl, fun x hx =>
        hSome _ x h.1 (by rw [env_eval_var0] at hx; simpa [hx] using h.2)⟩)
      ((sessOK_wk1 hn).conseq (fun ρ' h => ⟨h.1.1, by rw [env_eval_var0] at h; simpa [h.2] using h.1.2⟩)
        (fun _ _ _ hy => hy) le_rfl)
      ((sessOK_liftWk1 hs).conseq (fun _ h => ⟨h.1.1, h.2⟩) (fun _ _ _ hy => hy) le_rfl))
      <~ (Nat.zero_add Bbody).le)

private theorem bind_caseSum_var0 {Γ : List (Ty sSig)} {a b t : Ty sSig} {P : Env Γ → Prop}
    {e : Expr AOp Γ (.sum a b)} {cl : Comp SOp sReI (a :: Γ) t} {cr : Comp SOp sReI (b :: Γ) t}
    {Qe : Env Γ → a.denote ⊕ b.denote → Prop} {Qa : Env Γ → a.denote → Prop}
    {Qb : Env Γ → b.denote → Prop} {Q : Env Γ → t.denote → Prop} {Be Bbody : ℕ}
    (he : SOK P (RE e) Qe Be) (hInl : ∀ ρ x, P ρ → Qe ρ (.inl x) → Qa ρ x)
    (hInr : ∀ ρ y, P ρ → Qe ρ (.inr y) → Qb ρ y)
    (hl : SOK (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) cl (fun ρ' z => Q (envTl ρ') z) Bbody)
    (hr : SOK (fun ρ' => P (envTl ρ') ∧ Qb (envTl ρ') (envHd ρ')) cr (fun ρ' z => Q (envTl ρ') z) Bbody) :
    SOK P (.bind (RE e) (.caseSum (.var .zero) (cl.renameM lift1) (cr.renameM lift1))) Q (Be + Bbody) :=
  SessOK.bind he
    ((SessOK.caseSum (w := w) (enc := enc) (A := A) (W := Wd) (e := .var .zero) (Be := 0)
      (Qa := fun ρ' x => Qa (envTl ρ') x) (Qb := fun ρ' y => Qb (envTl ρ') y)
      (fun ρ' h _ => ⟨trivial, le_rfl,
        fun x hx => hInl _ x h.1 (by rw [env_eval_var0] at hx; simpa [hx] using h.2),
        fun y hy => hInr _ y h.1 (by rw [env_eval_var0] at hy; simpa [hy] using h.2)⟩)
      ((sessOK_liftWk1 hl).conseq (fun _ h => ⟨h.1.1, h.2⟩) (fun _ _ _ hy => hy) le_rfl)
      ((sessOK_liftWk1 hr).conseq (fun _ h => ⟨h.1.1, h.2⟩) (fun _ _ _ hy => hy) le_rfl))
      <~ (Nat.zero_add Bbody).le)

private theorem bind_findM_var0 {Γ : List (Ty sSig)} {a : Ty sSig} {P : Env Γ → Prop} (Kc Mc : ℕ)
    {el : Expr AOp Γ (.list a)} {cp : Comp SOp sReI (a :: Γ) .bool} {ElemOK : Env Γ → a.denote → Prop}
    {Bl Bp : ℕ} (hKc : Fits w Kc)
    (hl : SOK P (RE el) (fun ρ (v : List a.denote) => (v.take Kc).length ≤ Mc ∧ ∀ x ∈ v.take Kc, ElemOK ρ x) Bl)
    (hp : SOK (fun ρ' => P (envTl ρ') ∧ ElemOK (envTl ρ') (envHd ρ')) cp (fun _ _ => True) Bp) :
    SOK P (.bind (RE el) (.findM Kc (.var .zero) (cp.renameM lift1)))
      (fun ρ y => ∀ x, y = some x → ElemOK ρ x) (Bl + Mc * Bp) :=
  SessOK.bind hl ((SessOK.findM (w := w) (enc := enc) (A := A) (W := Wd) Kc Mc (.var .zero) _
    (Bl := 0) (ElemOK := fun ρ' x => ElemOK (envTl ρ') x) hKc
    (fun ρ' h _ => ⟨trivial, le_rfl, by rw [env_eval_var0]; exact h.2.1, by rw [env_eval_var0]; exact h.2.2⟩)
    ((sessOK_liftWk1 hp).conseq (fun _ h => ⟨h.1.1, h.2⟩) (fun _ _ _ _ => trivial) le_rfl)) <~ (Nat.zero_add _).le)

private theorem bind_anyM_var0 {Γ : List (Ty sSig)} {a : Ty sSig} {P : Env Γ → Prop} (Kc Mc : ℕ)
    {el : Expr AOp Γ (.list a)} {cp : Comp SOp sReI (a :: Γ) .bool} {ElemOK : Env Γ → a.denote → Prop}
    {Bl Bp : ℕ} (hKc : Fits w Kc)
    (hl : SOK P (RE el) (fun ρ (v : List a.denote) => (v.take Kc).length ≤ Mc ∧ ∀ x ∈ v.take Kc, ElemOK ρ x) Bl)
    (hp : SOK (fun ρ' => P (envTl ρ') ∧ ElemOK (envTl ρ') (envHd ρ')) cp (fun _ _ => True) Bp) :
    SOK P (.bind (RE el) (.anyM Kc (.var .zero) (cp.renameM lift1))) (fun _ _ => True) (Bl + Mc * Bp) :=
  SessOK.bind hl ((SessOK.anyM (w := w) (enc := enc) (A := A) (W := Wd) Kc Mc (.var .zero) _
    (Bl := 0) (ElemOK := fun ρ' x => ElemOK (envTl ρ') x) hKc
    (fun ρ' h _ => ⟨trivial, le_rfl, by rw [env_eval_var0]; exact h.2.1, by rw [env_eval_var0]; exact h.2.2⟩)
    ((sessOK_liftWk1 hp).conseq (fun _ h => ⟨h.1.1, h.2⟩) (fun _ _ _ _ => trivial) le_rfl)) <~ (Nat.zero_add _).le)

private theorem bind_query_var0 {Γ : List (Ty sSig)} {P : Env Γ → Prop} (gg : (sReI).Tag)
    {e : Expr AOp Γ ((sReI).dom gg)} {Qe : Env Γ → ((sReI).dom gg).denote → Prop}
    {Q : Env Γ → ((sReI).cod gg).denote → Prop} {Be Bq : ℕ} (he : SOK P (RE e) Qe Be)
    (hwq : ∀ ρ x, P ρ → Qe ρ x → ValFitsW w enc ((sReI).dom gg) x → Wd.q gg x ≤ Bq)
    (hans : ∀ ρ x y, P ρ → Qe ρ x → ValFitsW w enc ((sReI).dom gg) x → A gg x y →
      ValFitsW w enc ((sReI).cod gg) y ∧ Q ρ y) :
    SOK P (.bind (RE e) (.query gg (.var .zero))) Q (Be + Bq) :=
  SessOK.bind he ((SessOK.query (w := w) (enc := enc) (A := A) (W := Wd) gg (.var .zero) (Be := 0) (Bq := Bq)
    (fun ρ h hρ => by rcases ρ with _ | ⟨x, ρ⟩; exact ⟨trivial, le_rfl, hwq ρ x h.1 h.2 hρ.1⟩)
    (fun ρ h hρ y hy => by rcases ρ with _ | ⟨x, ρ⟩; exact hans ρ x y h.1 h.2 hρ.1 hy)) <~ (Nat.zero_add Bq).le)

/-- `ite` for `liftReE` when `t` and `f` are bounded unconditionally (`qFree`-agnostic). -/
theorem liftReE_ite {Γ : List (Ty sSig)} {a : Ty sSig} {P : Env Γ → Prop}
    {c : Expr AOp Γ .bool} {t f : Expr AOp Γ a} {Qc : Env Γ → Bool → Prop}
    {Q : Env Γ → a.denote → Prop} {Bc Bbody : ℕ} (hc : SOK P (RE c) Qc Bc)
    (ht : SOK P (RE t) Q Bbody) (hf : SOK P (RE f) Q Bbody) : SOK P (RE (.ite c t f)) Q (Bc + Bbody) := by
  by_cases hq : LQF (.ite c t f)
  · simp only [LiftQFree, liftReX, inlOpsE, qFree, Bool.and_eq_true] at hq
    refine liftReE_of_qFree (.ite c t f) (by simp [LiftQFree, liftReX, inlOpsE, qFree, hq]) ?_ ?_ ?_
    · intro ρ hp hρ; refine ⟨(qFree_extract hq.1.1 hc hp hρ).1, ?_⟩
      cases c.eval ρ <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact (qFree_extract hq.2 hf hp hρ).1
      · exact (qFree_extract hq.1.2 ht hp hρ).1
    · intro ρ hp hρ; change Q ρ (if c.eval ρ then t.eval ρ else f.eval ρ)
      cases c.eval ρ <;> simp only [Bool.false_eq_true, ↓reduceIte]
      · exact (qFree_extract hq.2 hf hp hρ).2.1
      · exact (qFree_extract hq.1.2 ht hp hρ).2.1
    · intro ρ hp hρ
      exact Nat.add_le_add (qFree_extract hq.1.1 hc hp hρ).2.2
        (max_le (qFree_extract hq.1.2 ht hp hρ).2.2 (qFree_extract hq.2 hf hp hρ).2.2)
  · have hcomp : RE (.ite c t f) = .bind (RE c) (.ite (.var .zero) (RE t).wk1 (RE f).wk1) :=
      reSamp_bind_ren2_eq (w := w) (hw0 := hw0) (fun _ v => .succ v) (fun _ v => .succ v)
        (.ite (.var .zero)) (.ite (.var .zero)) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
        (lE_guardQ (I := I) (.ite c t f) _ rfl hq) _ (lE_noSamp c) (lE_noSamp t) (lE_noSamp f)
    rw [hcomp]
    exact bind_ite_var0 hc (ht.conseq (fun _ h => h.1) (fun _ _ _ hy => hy) le_rfl)
      (hf.conseq (fun _ h => h.1) (fun _ _ _ hy => hy) le_rfl)

/-- Guarded `ite` for `liftReE` when `.ite c t f` is NOT `qFree`. -/
theorem liftReE_ite_notQFree {Γ : List (Ty sSig)} {a : Ty sSig} {P : Env Γ → Prop}
    {c : Expr AOp Γ .bool} {t f : Expr AOp Γ a} {Qc : Env Γ → Bool → Prop}
    {Q : Env Γ → a.denote → Prop} {Bc Bbody : ℕ} (hnq : qFree sTbl (RX (.ite c t f)) = false)
    (hc : SOK P (RE c) Qc Bc) (ht : SOK (fun ρ => P ρ ∧ Qc ρ true) (RE t) Q Bbody)
    (hf : SOK (fun ρ => P ρ ∧ Qc ρ false) (RE f) Q Bbody) : SOK P (RE (.ite c t f)) Q (Bc + Bbody) := by
  have hcomp : RE (.ite c t f) = .bind (RE c) (.ite (.var .zero) (RE t).wk1 (RE f).wk1) :=
    reSamp_bind_ren2_eq (w := w) (hw0 := hw0) (fun _ v => .succ v) (fun _ v => .succ v)
      (.ite (.var .zero)) (.ite (.var .zero)) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
      (lE_guardQ (I := I) (.ite c t f) _ rfl (Bool.eq_false_iff.mp hnq)) _
      (lE_noSamp c) (lE_noSamp t) (lE_noSamp f)
  rw [hcomp]; exact bind_ite_var0 hc ht hf

theorem liftReE_caseOpt {Γ : List (Ty sSig)} {a t : Ty sSig} {P : Env Γ → Prop}
    {e : Expr AOp Γ (.opt a)} {n : Expr AOp Γ t} {s : Expr AOp (a :: Γ) t}
    {Qe : Env Γ → Option a.denote → Prop} {Qa : Env Γ → a.denote → Prop}
    {Q : Env Γ → t.denote → Prop} {Be Bbody : ℕ} (he : SOK P (RE e) Qe Be)
    (hSome : ∀ ρ x, P ρ → Qe ρ (some x) → Qa ρ x) (hn : SOK (fun ρ => P ρ ∧ Qe ρ none) (RE n) Q Bbody)
    (hs : SOK (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (RE s)
      (fun ρ' y => Q (envTl ρ') y) Bbody) : SOK P (RE (.caseOpt e n s)) Q (Be + Bbody) := by
  by_cases hq : LQF (.caseOpt e n s)
  · simp only [LiftQFree, liftReX, inlOpsE, qFree, Bool.and_eq_true] at hq
    have hbr : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc (.caseOpt e n s) ρ ∧
        Q ρ ((Expr.caseOpt e n s).eval ρ) ∧ exprWork opW (.caseOpt e n s) ρ ≤ Be + Bbody := by
      intro ρ hp hρ; have re := qFree_extract hq.1.1 he hp hρ; have hve := exprFitsW_val w enc e ρ hρ re.1
      dsimp only [exprFitsW, Expr.eval, exprWork]
      cases hx : e.eval ρ with
      | none =>
          have rn := qFree_extract hq.1.2 hn ⟨hp, by simpa [hx] using re.2.1⟩ hρ
          exact ⟨⟨re.1, rn.1⟩, rn.2.1, Nat.add_le_add re.2.2 rn.2.2⟩
      | some x =>
          rw [hx] at hve
          have rs := qFree_extract hq.2 hs (ρ := .cons x ρ) ⟨hp, hSome ρ x hp (by simpa [hx] using re.2.1)⟩ ⟨hve, hρ⟩
          exact ⟨⟨re.1, rs.1⟩, rs.2.1, Nat.add_le_add re.2.2 rs.2.2⟩
    exact liftReE_of_qFree (.caseOpt e n s) (by simp [LiftQFree, liftReX, inlOpsE, qFree, hq])
      (fun ρ hp hρ => (hbr ρ hp hρ).1) (fun ρ hp hρ => (hbr ρ hp hρ).2.1) (fun ρ hp hρ => (hbr ρ hp hρ).2.2)
  · have hcomp : RE (.caseOpt e n s) =
        .bind (RE e) (.caseOpt (.var .zero) (RE n).wk1 ((RE s).renameM lift1)) :=
      reSamp_bind_ren2_eq (w := w) (hw0 := hw0) (fun _ v => .succ v) lift1
        (.caseOpt (.var .zero)) (.caseOpt (.var .zero)) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
        (lE_guardQ (I := I) (.caseOpt e n s) _ rfl hq) _ (lE_noSamp e) (lE_noSamp n) (lE_noSamp s)
    rw [hcomp]; exact bind_caseOpt_var0 he hSome hn hs

theorem liftReE_caseSum {Γ : List (Ty sSig)} {a b t : Ty sSig} {P : Env Γ → Prop}
    {e : Expr AOp Γ (.sum a b)} {l : Expr AOp (a :: Γ) t} {r : Expr AOp (b :: Γ) t}
    {Qe : Env Γ → a.denote ⊕ b.denote → Prop} {Qa : Env Γ → a.denote → Prop}
    {Qb : Env Γ → b.denote → Prop} {Q : Env Γ → t.denote → Prop} {Be Bbody : ℕ}
    (he : SOK P (RE e) Qe Be) (hInl : ∀ ρ x, P ρ → Qe ρ (Sum.inl x) → Qa ρ x)
    (hInr : ∀ ρ y, P ρ → Qe ρ (Sum.inr y) → Qb ρ y)
    (hl : SOK (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (RE l)
      (fun ρ' z => Q (envTl ρ') z) Bbody)
    (hr : SOK (fun ρ' => P (envTl ρ') ∧ Qb (envTl ρ') (envHd ρ')) (RE r)
      (fun ρ' z => Q (envTl ρ') z) Bbody) : SOK P (RE (.caseSum e l r)) Q (Be + Bbody) := by
  by_cases hq : LQF (.caseSum e l r)
  · simp only [LiftQFree, liftReX, inlOpsE, qFree, Bool.and_eq_true] at hq
    have hbr : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc (.caseSum e l r) ρ ∧
        Q ρ ((Expr.caseSum e l r).eval ρ) ∧ exprWork opW (.caseSum e l r) ρ ≤ Be + Bbody := by
      intro ρ hp hρ; have re := qFree_extract hq.1.1 he hp hρ; have hve := exprFitsW_val w enc e ρ hρ re.1
      dsimp only [exprFitsW, Expr.eval, exprWork]
      cases hx : e.eval ρ with
      | inl x =>
          rw [hx] at hve
          have rl := qFree_extract hq.1.2 hl (ρ := .cons x ρ) ⟨hp, hInl ρ x hp (by simpa [hx] using re.2.1)⟩ ⟨hve, hρ⟩
          exact ⟨⟨re.1, rl.1⟩, rl.2.1, Nat.add_le_add re.2.2 rl.2.2⟩
      | inr y =>
          rw [hx] at hve
          have rr := qFree_extract hq.2 hr (ρ := .cons y ρ) ⟨hp, hInr ρ y hp (by simpa [hx] using re.2.1)⟩ ⟨hve, hρ⟩
          exact ⟨⟨re.1, rr.1⟩, rr.2.1, Nat.add_le_add re.2.2 rr.2.2⟩
    exact liftReE_of_qFree (.caseSum e l r) (by simp [LiftQFree, liftReX, inlOpsE, qFree, hq])
      (fun ρ hp hρ => (hbr ρ hp hρ).1) (fun ρ hp hρ => (hbr ρ hp hρ).2.1) (fun ρ hp hρ => (hbr ρ hp hρ).2.2)
  · have hcomp : RE (.caseSum e l r) =
        .bind (RE e) (.caseSum (.var .zero) ((RE l).renameM lift1) ((RE r).renameM lift1)) :=
      reSamp_bind_ren2_eq (w := w) (hw0 := hw0) lift1 lift1
        (.caseSum (.var .zero)) (.caseSum (.var .zero)) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
        (lE_guardQ (I := I) (.caseSum e l r) _ rfl hq) _ (lE_noSamp e) (lE_noSamp l) (lE_noSamp r)
    rw [hcomp]; exact bind_caseSum_var0 he hInl hInr hl hr

/-! ### Bounded list loops (`findB`, `anyB`, `foldrB`) -/

private theorem qFree_listSearch_aux {Γ : List (Ty sSig)} {a : Ty sSig} {P : Env Γ → Prop}
    (Kc Mc : ℕ) {el : Expr AOp Γ (.list a)} {p : Expr AOp (a :: Γ) .bool}
    {ElemOK : Env Γ → a.denote → Prop} {Bl Bp : ℕ} (hq1 : LQF el) (hq2 : LQF p)
    (hl : SOK P (RE el) (fun ρ v => (v.take Kc).length ≤ Mc ∧ ∀ x ∈ v.take Kc, ElemOK ρ x) Bl)
    (hp : SOK (fun ρ' => P (envTl ρ') ∧ ElemOK (envTl ρ') (envHd ρ')) (RE p) (fun _ _ => True) Bp)
    {ρ : Env Γ} (hP : P ρ) (hρ : EnvFitsW w enc ρ) :
    exprFitsW w enc el ρ ∧ (∀ x ∈ (el.eval ρ).take Kc, exprFitsW w enc p (.cons x ρ)) ∧
      exprWork opW el ρ + (((el.eval ρ).take Kc).map (fun x => exprWork opW p (.cons x ρ))).sum ≤
        Bl + Mc * Bp := by
  have rl := qFree_extract hq1 hl hP hρ; have hvl := exprFitsW_val w enc el ρ hρ rl.1
  refine ⟨rl.1, fun x hx =>
    (qFree_extract hq2 hp (ρ := .cons x ρ) ⟨hP, rl.2.1.2 x hx⟩ ⟨hvl.2 x (List.mem_of_mem_take hx), hρ⟩).1,
    Nat.add_le_add rl.2.2 ((sum_map_le_const' Bp ((el.eval ρ).take Kc) _ fun x hx =>
      (qFree_extract hq2 hp (ρ := .cons x ρ) ⟨hP, rl.2.1.2 x hx⟩
        ⟨hvl.2 x (List.mem_of_mem_take hx), hρ⟩).2.2).trans (Nat.mul_le_mul_right Bp rl.2.1.1))⟩

theorem liftReE_findB {Γ : List (Ty sSig)} {a : Ty sSig} {P : Env Γ → Prop} (Kc Mc : ℕ)
    {el : Expr AOp Γ (.list a)} {p : Expr AOp (a :: Γ) .bool} {ElemOK : Env Γ → a.denote → Prop}
    {Bl Bp : ℕ} (hKc : Fits w Kc)
    (hl : SOK P (RE el) (fun ρ (v : List a.denote) => (v.take Kc).length ≤ Mc ∧ ∀ x ∈ v.take Kc, ElemOK ρ x) Bl)
    (hp : SOK (fun ρ' => P (envTl ρ') ∧ ElemOK (envTl ρ') (envHd ρ')) (RE p) (fun _ _ => True) Bp) :
    SOK P (RE (.findB Kc el p)) (fun ρ y => ∀ x, y = some x → ElemOK ρ x) (Bl + Mc * Bp) := by
  by_cases hq : LQF (.findB Kc el p)
  · have hq12 : LQF el ∧ LQF p := by simpa only [LiftQFree, liftReX, inlOpsE, qFree, Bool.and_eq_true] using hq
    exact liftReE_of_qFree (.findB Kc el p) hq
      (fun ρ hP hρ => let h := qFree_listSearch_aux Kc Mc hq12.1 hq12.2 hl hp hP hρ; ⟨hKc, h.1, h.2.1⟩)
      (fun ρ hP hρ x hx => (qFree_extract hq12.1 hl hP hρ).2.1.2 x (List.mem_of_find?_eq_some hx))
      (fun ρ hP hρ => (qFree_listSearch_aux Kc Mc hq12.1 hq12.2 hl hp hP hρ).2.2)
  · have hcomp : RE (.findB Kc el p) = .bind (RE el) (.findM Kc (.var .zero) ((RE p).renameM lift1)) :=
      reSamp_bind_ren1_eq (w := w) (hw0 := hw0) lift1 (.findM Kc (.var .zero)) (.findM Kc (.var .zero))
        (fun _ => rfl) (fun _ _ => rfl) (lE_guardQ (I := I) (.findB Kc el p) _ rfl hq) _
        (lE_noSamp el) (lE_noSamp p)
    rw [hcomp]; exact bind_findM_var0 Kc Mc hKc hl hp

theorem liftReE_anyB {Γ : List (Ty sSig)} {a : Ty sSig} {P : Env Γ → Prop} (Kc Mc : ℕ)
    {el : Expr AOp Γ (.list a)} {p : Expr AOp (a :: Γ) .bool} {ElemOK : Env Γ → a.denote → Prop}
    {Bl Bp : ℕ} (hKc : Fits w Kc)
    (hl : SOK P (RE el) (fun ρ (v : List a.denote) => (v.take Kc).length ≤ Mc ∧ ∀ x ∈ v.take Kc, ElemOK ρ x) Bl)
    (hp : SOK (fun ρ' => P (envTl ρ') ∧ ElemOK (envTl ρ') (envHd ρ')) (RE p) (fun _ _ => True) Bp) :
    SOK P (RE (.anyB Kc el p)) (fun _ _ => True) (Bl + Mc * Bp) := by
  by_cases hq : LQF (.anyB Kc el p)
  · have hq12 : LQF el ∧ LQF p := by simpa only [LiftQFree, liftReX, inlOpsE, qFree, Bool.and_eq_true] using hq
    exact liftReE_of_qFree (.anyB Kc el p) hq
      (fun ρ hP hρ => let h := qFree_listSearch_aux Kc Mc hq12.1 hq12.2 hl hp hP hρ; ⟨hKc, h.1, h.2.1⟩)
      (fun _ _ _ => trivial) (fun ρ hP hρ => (qFree_listSearch_aux Kc Mc hq12.1 hq12.2 hl hp hP hρ).2.2)
  · have hcomp : RE (.anyB Kc el p) = .bind (RE el) (.anyM Kc (.var .zero) ((RE p).renameM lift1)) :=
      reSamp_bind_ren1_eq (w := w) (hw0 := hw0) lift1 (.anyM Kc (.var .zero)) (.anyM Kc (.var .zero))
        (fun _ => rfl) (fun _ _ => rfl) (lE_guardQ (I := I) (.anyB Kc el p) _ rfl hq) _
        (lE_noSamp el) (lE_noSamp p)
    rw [hcomp]; exact bind_anyM_var0 Kc Mc hKc hl hp

/-- Length-exact `foldrB` for `liftReE` when the `foldrB` is NOT `qFree`: preserves `n ≤ lenCap ρ`. -/
theorem liftReE_foldrB_notQFree_len {Γ : List (Ty sSig)} {a u : Ty sSig} {P : Env Γ → Prop} (Kc : ℕ)
    {el : Expr AOp Γ (.list a)} {ez : Expr AOp Γ u} {f : Expr AOp (a :: u :: Γ) u}
    {lenCap : Env Γ → ℕ} {ElemOK : Env Γ → a.denote → Prop} {Inv : Env Γ → ℕ → u.denote → Prop}
    {Bl Bz Bf : ℕ} (hnq : qFree sTbl (RX (.foldrB Kc el ez f)) = false)
    (hKc : Fits w Kc) (hKc1 : ∀ j, j ≤ Kc → Fits w j)
    (hl : SOK P (RE el) (fun ρ (v : List a.denote) => min Kc v.length ≤ lenCap ρ ∧ ∀ x ∈ v.take Kc, ElemOK ρ x) Bl)
    (hz : SOK P (RE ez) (fun ρ v => Inv ρ 0 v) Bz)
    (hf : ∀ j < Kc, SOK (fun ρ' => P (envTl (envTl ρ')) ∧ ElemOK (envTl (envTl ρ')) (envHd ρ') ∧
          Inv (envTl (envTl ρ')) j (envHd (envTl ρ')))
      (RE f) (fun ρ' y => Inv (envTl (envTl ρ')) (j + 1) y) Bf) :
    SOK P (RE (.foldrB Kc el ez f))
      (fun ρ y => ∃ n, n ≤ Kc ∧ n ≤ lenCap ρ ∧ Inv ρ n y) (Bl + (Bz + Kc * Bf)) := by
  have hez := lE_noSamp (K := K) (decT := decT) (I := I) ez
  have hf1 := lE_noSamp (K := K) (decT := decT) (I := I) f
  have hezw := noSamp_ren (Δ := .list a :: .list a :: Γ) (fun _ v => .succ (.succ v)) hez
  have hfw := noSamp_ren (Δ := a :: u :: u :: .list a :: .list a :: Γ)
    (liftRen (liftRen (fun _ v => .succ (.succ (.succ v))))) hf1
  have hcomp : RE (.foldrB Kc el ez f) = .bind (RE el)
      (.bind (.foldM Kc (.var .zero) .nil (.ret (.cons (.var .zero) (.var (.succ .zero)))))
        (.bind (RE ez).wk2 (.foldM Kc (.var (.succ .zero)) (.var .zero)
          ((RE f).renameM (liftRen (liftRen (fun ⦃_⦄ v => .succ (.succ (.succ v))))))))) := by
    refine (reSamp_drop_eq (w := w) (hw0 := hw0)
      (lE_guardQ (I := I) (.foldrB Kc el ez f)
        (.bind (lE0 el) (.bind (.foldM Kc (.var .zero) .nil (.ret (.cons (.var .zero) (.var (.succ .zero)))))
          (.bind (lE0 ez).wk2 (.foldM Kc (.var (.succ .zero)) (.var .zero)
            ((lE0 f).renameM (liftRen (liftRen (fun ⦃_⦄ v => .succ (.succ (.succ v))))))))))
        rfl (Bool.eq_false_iff.mp hnq)) _
      (and_t (lE_noSamp (K := K) (decT := decT) (I := I) el) (and_t rfl (and_t hezw hfw)))).trans ?_
    change Comp.bind _ (Comp.bind _ (Comp.bind _ (Comp.foldM _ _ _ _))) = _
    congr 1; congr 1; congr 1
    · exact reSamp_drop_ren (w := w) (hw0 := hw0) (fun _ v => .succ (.succ v)) _ hez hezw
    · congr 1
      exact reSamp_drop_ren (w := w) (hw0 := hw0)
        (liftRen (liftRen (fun _ v => .succ (.succ (.succ v))))) _ hf1 hfw
  rw [hcomp]
  have hrev := (SessOK.foldM (w := w) (enc := enc) (A := A) (W := Wd) (Bl := 0) (Bz := 0) (Bf := 0)
    Kc (.var .zero) .nil (.ret (.cons (.var .zero) (.var (.succ .zero))))
    (P := fun ρ' : Env (.list a :: Γ) => P (envTl ρ') ∧
      min Kc (envHd ρ').length ≤ lenCap (envTl ρ') ∧ ∀ x ∈ (envHd ρ').take Kc, ElemOK (envTl ρ') x)
    (ElemOK := fun ρ' x => ElemOK (envTl ρ') x)
    (Inv := fun ρ' j acc => acc.length = j ∧ ∀ x ∈ acc, ElemOK (envTl ρ') x) hKc
    (fun ρ' h _ => ⟨trivial, le_rfl, by rw [env_eval_var0]; exact h.2.2⟩)
    (fun _ _ _ => ⟨trivial, le_rfl, rfl, fun _ hx => (List.not_mem_nil hx).elim⟩)
    (fun j hj => SessOK.ret A Wd (e := .cons (.var .zero) (.var (.succ .zero)))
      (fun ρ'' h _ => ⟨trivial, trivial, by
        rcases ρ'' with _ | ⟨_, _ | ⟨acc, _⟩⟩; change acc.length + 1 < 2 ^ w
        rw [show acc.length = j from h.2.2.1]; exact hKc1 (j + 1) (by omega)⟩)
      (fun ρ'' h _ => by
        rcases ρ'' with _ | ⟨x, _ | ⟨acc, _⟩⟩
        exact ⟨by have : acc.length = j := h.2.2.1; change acc.length + 1 = j + 1; omega,
          fun z hz => (List.mem_cons.mp hz).elim (fun h1 => h1 ▸ h.2.1) (h.2.2.2 z)⟩)
      (fun _ _ _ => le_rfl))).conseq (B' := 0)
    (Q' := fun ρ' (y : List a.denote) => y.length ≤ Kc ∧ y.length ≤ lenCap (envTl ρ') ∧
      ∀ x ∈ y, ElemOK (envTl ρ') x) (fun _ h => h)
    (fun ρ' y h hy => ⟨by rw [hy.1]; exact Nat.min_le_left _ _,
      by rw [hy.1, env_eval_var0]; exact h.2.1, hy.2⟩) (by simp)
  have hstep := (SessOK.foldM (w := w) (enc := enc) (A := A) (W := Wd) (Bl := 0) (Bz := 0) (Bf := Bf)
    Kc (.var (.succ .zero)) (.var .zero)
    ((RE f).renameM (liftRen (liftRen (fun ⦃_⦄ v => .succ (.succ (.succ v))))))
    (P := fun ρ3 : Env (u :: .list a :: .list a :: Γ) => P (envTl (envTl (envTl ρ3))) ∧
      ((envHd (envTl ρ3)).length ≤ Kc ∧ (envHd (envTl ρ3)).length ≤ lenCap (envTl (envTl (envTl ρ3))) ∧
        ∀ x ∈ envHd (envTl ρ3), ElemOK (envTl (envTl (envTl ρ3))) x) ∧
      Inv (envTl (envTl (envTl ρ3))) 0 (envHd ρ3))
    (ElemOK := fun ρ3 x => ElemOK (envTl (envTl (envTl ρ3))) x)
    (Inv := fun ρ3 j acc => Inv (envTl (envTl (envTl ρ3))) j acc) hKc
    (fun ρ3 h _ => ⟨trivial, le_rfl, fun x hx => by rw [env_eval_var1] at hx; exact h.2.1.2.2 x (List.mem_of_mem_take hx)⟩)
    (fun ρ3 h _ => ⟨trivial, le_rfl, by rw [env_eval_var0]; exact h.2.2⟩)
    (fun j hj => (hf j hj).renameM _ fun ρ'' h hρ'' => by
      rcases ρ'' with _ | ⟨x, _ | ⟨acc, _ | ⟨_, _ | ⟨_, _ | ⟨_, ρ⟩⟩⟩⟩⟩
      exact ⟨.cons x (.cons acc ρ), ⟨h.1.1, h.2.1, h.2.2⟩, ⟨hρ''.1, hρ''.2.1, hρ''.2.2.2.2.2⟩,
        fun _ v => by rcases v with _ | (_ | v) <;> rfl, fun _ hy => hy⟩)).conseq (B' := Kc * Bf)
    (Q' := fun ρ3 y => ∃ n, n ≤ Kc ∧ n ≤ lenCap (envTl (envTl (envTl ρ3))) ∧
      Inv (envTl (envTl (envTl ρ3))) n y) (fun _ h => h)
    (fun ρ3 y h hy => ⟨min Kc _, Nat.min_le_left _ _,
      by rw [env_eval_var1]; exact (Nat.min_le_right _ _).trans h.2.1.2.1, hy⟩) (by simp)
  exact (SessOK.bind hl (SessOK.bind (Qb := fun ρ' y => ∃ n, n ≤ Kc ∧ n ≤ lenCap (envTl ρ') ∧ Inv (envTl ρ') n y)
    hrev (SessOK.bind ((sessOK_wk2 hz).conseq (fun _ h => h.1.1) (fun _ _ _ hy => hy) le_rfl)
      (hstep.conseq (fun _ h => ⟨h.1.1.1, h.1.2, h.2⟩) (fun _ _ _ hy => hy) le_rfl)))) <~ (by omega)

/-- `foldrB` for `liftReE` when the `foldrB` is NOT `qFree`. -/
theorem liftReE_foldrB_notQFree {Γ : List (Ty sSig)} {a u : Ty sSig} {P : Env Γ → Prop} (Kc : ℕ)
    {el : Expr AOp Γ (.list a)} {ez : Expr AOp Γ u} {f : Expr AOp (a :: u :: Γ) u}
    {ElemOK : Env Γ → a.denote → Prop} {Inv : Env Γ → ℕ → u.denote → Prop} {Bl Bz Bf : ℕ}
    (hnq : qFree sTbl (RX (.foldrB Kc el ez f)) = false) (hKc : Fits w Kc) (hKc1 : ∀ j, j ≤ Kc → Fits w j)
    (hl : SOK P (RE el) (fun ρ (v : List a.denote) => ∀ x ∈ v.take Kc, ElemOK ρ x) Bl)
    (hz : SOK P (RE ez) (fun ρ v => Inv ρ 0 v) Bz)
    (hf : ∀ j < Kc, SOK (fun ρ' => P (envTl (envTl ρ')) ∧ ElemOK (envTl (envTl ρ')) (envHd ρ') ∧
          Inv (envTl (envTl ρ')) j (envHd (envTl ρ')))
      (RE f) (fun ρ' y => Inv (envTl (envTl ρ')) (j + 1) y) Bf) :
    SOK P (RE (.foldrB Kc el ez f)) (fun ρ y => ∃ n ≤ Kc, Inv ρ n y) (Bl + (Bz + Kc * Bf)) :=
  (liftReE_foldrB_notQFree_len Kc (lenCap := fun _ => Kc) hnq hKc hKc1
    (hl.conseq (fun _ h => h) (fun _ v _ hv => ⟨Nat.min_le_left Kc v.length, hv⟩) le_rfl) hz hf).conseq
    (fun _ h => h) (fun _ _ _ ⟨n, hn, _, hinv⟩ => ⟨n, hn, hinv⟩) le_rfl

/-! ### Operator rules: untabled (pure) vs tabled (`ptEnc`, `sym`, `grp`) -/

/-- General untabled `atomicFig8Ops` operator rule (`sessTblL (.inl (.inl o)) = none`). -/
theorem liftReE_op_untbl {Γ : List (Ty sSig)} {P : Env Γ → Prop} (o : (AOp).Op)
    (hUntbl : (sTbl (Sum.inl (Sum.inl o))).isSome = false) {a : Expr AOp Γ ((AOp).dom o)}
    {Qa : Env Γ → ((AOp).dom o).denote → Prop} {Q : Env Γ → ((AOp).cod o).denote → Prop}
    {Ba Bo : ℕ} (ha : SOK P (RE a) Qa Ba)
    (hfit : ∀ ρ x, P ρ → Qa ρ x → ValFitsW w enc ((AOp).dom o) x →
      ValFitsW w enc ((AOp).cod o) ((AOp).eval o x) ∧ Fits w (opFitsK * w * ((AOp).ioW o x + 1)) ∧
      Wd.f (Sum.inl (Sum.inl o)) x ≤ Bo ∧ Q ρ ((AOp).eval o x)) :
    SOK P (RE (Expr.op (O := AOp) o a)) Q (Ba + Bo) := by
  let ops : (SOp).Op := Sum.inl (Sum.inl o)
  by_cases hq : LQF (.op o a)
  · have hqa : LQF a := by simp only [LiftQFree, liftReX, inlOpsE, qFree, Bool.and_eq_true] at hq; exact hq.2
    have hrun : ∀ ρ, P ρ → EnvFitsW w enc ρ →
        (exprFitsW w enc a ρ ∧ Qa ρ (a.eval ρ) ∧ exprWork opW a ρ ≤ Ba) ∧
        ValFitsW w enc ((AOp).cod o) ((AOp).eval o (a.eval ρ)) ∧
        Fits w (opFitsK * w * ((AOp).ioW o (a.eval ρ) + 1)) ∧
        Wd.f (Sum.inl (Sum.inl o)) (a.eval ρ) ≤ Bo ∧ Q ρ ((AOp).eval o (a.eval ρ)) := fun ρ hp hρ =>
      let ra := qFree_extract hqa ha hp hρ
      ⟨ra, hfit ρ (a.eval ρ) hp ra.2.1 (exprFitsW_val w enc a ρ hρ ra.1)⟩
    exact liftReE_of_qFree (.op o a) hq
      (fun ρ hp hρ => ⟨(hrun ρ hp hρ).1.1, (hrun ρ hp hρ).2.1, (hrun ρ hp hρ).2.2.1⟩)
      (fun ρ hp hρ => (hrun ρ hp hρ).2.2.2.2)
      (fun ρ hp hρ => Nat.add_le_add (hrun ρ hp hρ).1.2.2 (hrun ρ hp hρ).2.2.2.1)
  · have hcomp : RE (.op o a) = .bind (RE a) (.ret (.op ops (.var .zero))) := by
      refine liftReE_un_eq a (.op o a) (.op ops (.var .zero)) hq ?_
      show liftE _ _ _ _ (.op (Sum.inl (Sum.inl o)) (RX a)) = _
      change (if h : (sTbl (Sum.inl (Sum.inl o))).isSome = true then _ else _) = _
      rw [dite_eq_right_iff.mpr (fun h => absurd (hUntbl ▸ h) Bool.false_ne_true)]; rfl
    rw [hcomp]
    refine SessOK.bind ha (SessOK.ret A Wd (e := .op ops (.var .zero))
      (fun ρ h hρ => by rcases ρ with _ | ⟨x, ρ⟩; have p := hfit ρ x h.1 h.2 hρ.1; exact ⟨trivial, p.1, p.2.1⟩)
      (fun ρ h hρ => by rcases ρ with _ | ⟨x, ρ⟩; exact (hfit ρ x h.1 h.2 hρ.1).2.2.2)
      (fun ρ h hρ => by rcases ρ with _ | ⟨x, ρ⟩; exact (Nat.zero_add _).le.trans (hfit ρ x h.1 h.2 hρ.1).2.2.1))

/-- Pure `AtomicPureOp` node (`Sum.inl (Sum.inl p)`): stays an op (never tabled in `sessTblL`). -/
theorem liftReE_op_pure {Γ : List (Ty sSig)} (p : AtomicPureOp) {P : Env Γ → Prop}
    {a : Expr AOp Γ (AtomicPureOp.dom ℓ Pt p)} {Qa : Env Γ → (AtomicPureOp.dom ℓ Pt p).denote → Prop}
    {Q : Env Γ → (AtomicPureOp.cod ℓ Pt p).denote → Prop} {Ba Bo : ℕ} (ha : SOK P (RE a) Qa Ba)
    (hfit : ∀ ρ x, P ρ → Qa ρ x → ValFitsW w enc (AtomicPureOp.dom ℓ Pt p) x →
      ValFitsW w enc (AtomicPureOp.cod ℓ Pt p) ((AOp).eval (Sum.inl (Sum.inl p)) x) ∧
      Fits w (opFitsK * w * ((AOp).ioW (Sum.inl (Sum.inl p)) x + 1)) ∧
      Wd.f (Sum.inl (Sum.inl (Sum.inl (Sum.inl p)))) x ≤ Bo ∧
      Q ρ ((AOp).eval (Sum.inl (Sum.inl p)) x)) :
    SOK P (RE (Expr.op (O := AOp) (Sum.inl (Sum.inl p)) a)) Q (Ba + Bo) :=
  liftReE_op_untbl (Sum.inl (Sum.inl p)) rfl ha hfit

/-- Generic tabled `atomicFig8Ops` op node (`sessTblL (.inl (.inl o))` is `some`). -/
theorem liftReE_op_tbl {Γ : List (Ty sSig)} {P : Env Γ → Prop} (o : (AOp).Op)
    (htbl : (sTbl (Sum.inl (Sum.inl o))).isSome = true)
    (hpost : ∀ (y : ((sTbl (Sum.inl (Sum.inl o))).get htbl).raw.denote) (x : ((AOp).dom o).denote) (ρ : Env Γ),
      exprFitsW w enc (((sTbl (Sum.inl (Sum.inl o))).get htbl).postE Γ) (.cons y (.cons x ρ)) ∧
      exprWork Wd.f (((sTbl (Sum.inl (Sum.inl o))).get htbl).postE Γ) (.cons y (.cons x ρ)) = 0)
    {Qa : Env Γ → ((AOp).dom o).denote → Prop} {Q : Env Γ → ((AOp).cod o).denote → Prop}
    {Ba Bq : ℕ} {a : Expr AOp Γ ((AOp).dom o)} (ha : SOK P (RE a) Qa Ba)
    (hqw : ∀ ρ x, P ρ → Qa ρ x → ValFitsW w enc _ x → Wd.q (Sum.inl ⟨Sum.inl (Sum.inl o), htbl⟩) x ≤ Bq)
    (hans : ∀ ρ x y, P ρ → Qa ρ x → ValFitsW w enc _ x → A (Sum.inl ⟨Sum.inl (Sum.inl o), htbl⟩) x y →
      ValFitsW w enc _ y ∧
      Q ρ ((((sTbl (Sum.inl (Sum.inl o))).get htbl).postE Γ).eval (.cons y (.cons x ρ)))) :
    SOK P (RE (.op o a)) Q (Ba + Bq) := by
  have heq : RE (.op o a) = .bind (RE a)
      (.bind (Comp.query (I := sReI) (Sum.inl ⟨Sum.inl (Sum.inl o), htbl⟩) (.var .zero))
        (.ret (((sTbl (Sum.inl (Sum.inl o))).get htbl).postE Γ))) := by
    refine reSamp_drop_eq (w := w) (hw0 := hw0)
      (c₂ := .bind (lE0 a) (.bind (Comp.query (I := sPtI) (Sum.inl ⟨Sum.inl (Sum.inl o), htbl⟩) (.var .zero))
        (.ret (((sTbl (Sum.inl (Sum.inl o))).get htbl).postE Γ)))) ?_ _
      (and_t (lE_noSamp (K := K) (decT := decT) (I := I) a) rfl)
    change (if h : (sTbl (Sum.inl (Sum.inl o))).isSome = true then _ else _) = _
    simp only [htbl, ↓reduceDIte]; rfl
  rw [heq]
  have hqNode := (SessOK.query (w := w) (enc := enc) (A := A) (W := Wd) (Be := 0) (Bq := Bq)
    (P := fun ρ' : Env (((AOp).dom o) :: Γ) => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
    (Q := fun ρ' y => A (Sum.inl ⟨Sum.inl (Sum.inl o), htbl⟩) (envHd ρ') y)
    (Sum.inl ⟨Sum.inl (Sum.inl o), htbl⟩) (.var .zero)
    (fun ρ' hp hρ' => by rcases ρ' with _ | ⟨x, ρ⟩; exact ⟨trivial, le_rfl, hqw ρ x hp.1 hp.2 hρ'.1⟩)
    (fun ρ' hp hρ' y hy => by rcases ρ' with _ | ⟨x, ρ⟩; exact ⟨(hans ρ x y hp.1 hp.2 hρ'.1 hy).1, hy⟩))
    <~ (Nat.zero_add Bq).le
  have hpostNode := SessOK.ret (w := w) (enc := enc) A Wd (B := 0)
    (P := fun ρ'' : Env (((sTbl (Sum.inl (Sum.inl o))).get htbl).raw :: ((AOp).dom o) :: Γ) =>
      (P (envTl (envTl ρ'')) ∧ Qa (envTl (envTl ρ'')) (envHd (envTl ρ''))) ∧
      A (Sum.inl ⟨Sum.inl (Sum.inl o), htbl⟩) (envHd (envTl ρ'')) (envHd ρ''))
    (e := ((sTbl (Sum.inl (Sum.inl o))).get htbl).postE Γ) (Q := fun ρ'' z => Q (envTl (envTl ρ'')) z)
    (fun ρ'' _ _ => by rcases ρ'' with _ | ⟨y, _ | ⟨x, ρ⟩⟩; exact (hpost y x ρ).1)
    (fun ρ'' hp hρ'' => by rcases ρ'' with _ | ⟨y, _ | ⟨x, ρ⟩⟩; exact (hans ρ x y hp.1.1 hp.1.2 hρ''.2.1 hp.2).2)
    (fun ρ'' _ _ => by rcases ρ'' with _ | ⟨y, _ | ⟨x, ρ⟩⟩; exact Nat.le_of_eq (hpost y x ρ).2)
  exact (SessOK.bind ha (SessOK.bind hqNode hpostNode)) <~ (by omega)

/-- Tabled `ptEnc` op node. -/
theorem liftReE_op_ptEnc {Γ : List (Ty sSig)} {P : Env Γ → Prop} {a : Expr AOp Γ (.base .pt)}
    {Qa : Env Γ → Pt → Prop} {Q : Env Γ → PublicKey → Prop} {Ba Bq : ℕ} (ha : SOK P (RE a) Qa Ba)
    (hwq : ∀ ρ x, P ρ → Qa ρ x → ValFitsW w enc (.base .pt) x →
      Wd.q (Sum.inl ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl .ptEncPk)))), rfl⟩) x ≤ Bq)
    (hans : ∀ ρ x y, P ρ → Qa ρ x → ValFitsW w enc (.base .pt) x →
      A (Sum.inl ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inl .ptEncPk)))), rfl⟩) x y →
        ValFitsW w enc (PK (ℓ := ℓ) (Pt := Pt)) y ∧ Q ρ y) :
    SOK P (RE (Expr.op (O := AOp) (Sum.inl (Sum.inr (Sum.inl .ptEncPk))) a)) Q (Ba + Bq) :=
  liftReE_op_tbl (Sum.inl (Sum.inr (Sum.inl .ptEncPk))) rfl
    (fun _ _ _ => ⟨by change exprFitsW w enc (.var .zero) _; exact trivial, rfl⟩) ha hwq hans

/-- Tabled `AtomicSymOp` node. -/
theorem liftReE_op_sym {Γ : List (Ty sSig)} (s : AtomicSymOp) {P : Env Γ → Prop}
    {a : Expr AOp Γ (AtomicSymOp.dom ℓ Pt s)} {Qa : Env Γ → (AtomicSymOp.dom ℓ Pt s).denote → Prop}
    {Q : Env Γ → (AtomicSymOp.cod ℓ Pt s).denote → Prop} {Ba Bq : ℕ} (ha : SOK P (RE a) Qa Ba)
    (hwq : ∀ ρ x, P ρ → Qa ρ x → ValFitsW w enc (AtomicSymOp.dom ℓ Pt s) x →
      Wd.q (Sum.inl ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr s)))), rfl⟩) x ≤ Bq)
    (hans : ∀ ρ x y, P ρ → Qa ρ x → ValFitsW w enc (AtomicSymOp.dom ℓ Pt s) x →
      A (Sum.inl ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr s)))), rfl⟩) x y →
        ValFitsW w enc (AtomicSymOp.cod ℓ Pt s) y ∧ Q ρ y) :
    SOK P (RE (Expr.op (O := AOp) (Sum.inl (Sum.inr (Sum.inr s))) a)) Q (Ba + Bq) :=
  liftReE_op_tbl (Sum.inl (Sum.inr (Sum.inr s))) rfl
    (fun _ _ _ => ⟨by change exprFitsW w enc (.var .zero) _; exact trivial, rfl⟩) ha hwq hans

/-- Tabled `AtomicGroupOp` node. -/
theorem liftReE_op_grp {Γ : List (Ty sSig)} (o : AtomicGroupOp) {P : Env Γ → Prop}
    {a : Expr AOp Γ (AtomicGroupOp.dom ℓ Pt o)} {Qa : Env Γ → (AtomicGroupOp.dom ℓ Pt o).denote → Prop}
    {Q : Env Γ → (AtomicGroupOp.cod ℓ Pt o).denote → Prop} {Ba Bq : ℕ} (ha : SOK P (RE a) Qa Ba)
    (hwq : ∀ ρ x, P ρ → Qa ρ x → ValFitsW w enc (AtomicGroupOp.dom ℓ Pt o) x →
      Wd.q (Sum.inl ⟨Sum.inl (Sum.inl (Sum.inr o)), rfl⟩) x ≤ Bq)
    (hans : ∀ ρ x y, P ρ → Qa ρ x → ValFitsW w enc (AtomicGroupOp.dom ℓ Pt o) x →
      A (Sum.inl ⟨Sum.inl (Sum.inl (Sum.inr o)), rfl⟩) x y →
        ValFitsW w enc (AtomicGroupOp.cod ℓ Pt o) y ∧ Q ρ y) :
    SOK P (RE (Expr.op (O := AOp) (Sum.inr o) a)) Q (Ba + Bq) :=
  liftReE_op_tbl (Sum.inr o) rfl
    (fun _ _ _ => ⟨by change exprFitsW w enc (.var .zero) _; exact trivial, rfl⟩) ha hwq hans

/-! ### `liftReC` rules (unconditional in `qFree`) -/

theorem liftReC_ret_eq {Γ : List (Ty sSig)} {t : Ty sSig} (e : Expr AOp Γ t) : RC (.ret e) = RE e := rfl

theorem liftReC_bind_ok {Γ : List (Ty sSig)} {a b : Ty sSig} {P : Env Γ → Prop}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop} {Bc Bk : ℕ}
    {c : Comp AOp (withAtomicSmp I) Γ a} {k : Comp AOp (withAtomicSmp I) (a :: Γ) b}
    (hc : SOK P (RC c) Qa Bc)
    (hk : SOK (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (RC k)
      (fun ρ' y => Qb (envTl ρ') y) Bk) : SOK P (RC (.bind c k)) Qb (Bc + Bk) :=
  SessOK.bind hc hk

theorem liftReC_ite {Γ : List (Ty sSig)} {t : Ty sSig} {P : Env Γ → Prop} {b : Expr AOp Γ .bool}
    {c d : Comp AOp (withAtomicSmp I) Γ t} {Qb : Env Γ → Bool → Prop} {Q : Env Γ → t.denote → Prop}
    {Bb Bbody : ℕ} (hb : SOK P (RE b) Qb Bb) (hc : SOK (fun ρ => P ρ ∧ Qb ρ true) (RC c) Q Bbody)
    (hd : SOK (fun ρ => P ρ ∧ Qb ρ false) (RC d) Q Bbody) : SOK P (RC (.ite b c d)) Q (Bb + Bbody) := by
  by_cases hq : LQF b
  · exact Fig8LiftReSOK.SessOK.liftRe_ite b hq
      (fun ρ hp hρ => let rb := qFree_extract hq hb hp hρ; ⟨rb.1, rb.2.2⟩)
      (sessOK_conseq_fits hc fun ρ h hρ => ⟨h.1, h.2 ▸ (qFree_extract hq hb h.1 hρ).2.1⟩)
      (sessOK_conseq_fits hd fun ρ h hρ => ⟨h.1, h.2 ▸ (qFree_extract hq hb h.1 hρ).2.1⟩)
  · have hcomp : RC (.ite b c d) = .bind (RE b) (.ite (.var .zero) (RC c).wk1 (RC d).wk1) :=
      reSamp_bind_ren2_eq (w := w) (hw0 := hw0) (fun _ v => .succ v) (fun _ v => .succ v)
        (.ite (.var .zero)) (.ite (.var .zero)) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
        (lC_ite_false (I := I) b hq) _ (lE_noSamp b) (lC_noSamp c) (lC_noSamp d)
    rw [hcomp]; exact bind_ite_var0 hb hc hd

theorem liftReC_caseOpt {Γ : List (Ty sSig)} {a t : Ty sSig} {P : Env Γ → Prop}
    {e : Expr AOp Γ (.opt a)} {n : Comp AOp (withAtomicSmp I) Γ t}
    {s : Comp AOp (withAtomicSmp I) (a :: Γ) t} {Qe : Env Γ → Option a.denote → Prop}
    {Qa : Env Γ → a.denote → Prop} {Q : Env Γ → t.denote → Prop} {Be Bbody : ℕ}
    (he : SOK P (RE e) Qe Be) (hSome : ∀ ρ x, P ρ → Qe ρ (some x) → Qa ρ x)
    (hn : SOK (fun ρ => P ρ ∧ Qe ρ none) (RC n) Q Bbody)
    (hs : SOK (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (RC s)
      (fun ρ' y => Q (envTl ρ') y) Bbody) : SOK P (RC (.caseOpt e n s)) Q (Be + Bbody) := by
  by_cases hq : LQF e
  · exact Fig8LiftReSOK.SessOK.liftRe_caseOpt e hq
      (fun ρ hp hρ => let re := qFree_extract hq he hp hρ; ⟨re.1, re.2.2, fun x hx => hSome ρ x hp (hx ▸ re.2.1)⟩)
      (sessOK_conseq_fits hn fun ρ h hρ => ⟨h.1, h.2 ▸ (qFree_extract hq he h.1 hρ).2.1⟩) hs
  · have hcomp : RC (.caseOpt e n s) =
        .bind (RE e) (.caseOpt (.var .zero) (RC n).wk1 ((RC s).renameM lift1)) :=
      reSamp_bind_ren2_eq (w := w) (hw0 := hw0) (fun _ v => .succ v) lift1
        (.caseOpt (.var .zero)) (.caseOpt (.var .zero)) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
        (lC_ite_false (I := I) e hq) _ (lE_noSamp e) (lC_noSamp n) (lC_noSamp s)
    rw [hcomp]; exact bind_caseOpt_var0 he hSome hn hs

theorem liftReC_caseSum {Γ : List (Ty sSig)} {a b t : Ty sSig} {P : Env Γ → Prop}
    {e : Expr AOp Γ (.sum a b)} {l : Comp AOp (withAtomicSmp I) (a :: Γ) t}
    {r : Comp AOp (withAtomicSmp I) (b :: Γ) t} {Qe : Env Γ → a.denote ⊕ b.denote → Prop}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop} {Q : Env Γ → t.denote → Prop}
    {Be Bbody : ℕ} (he : SOK P (RE e) Qe Be) (hInl : ∀ ρ x, P ρ → Qe ρ (Sum.inl x) → Qa ρ x)
    (hInr : ∀ ρ y, P ρ → Qe ρ (Sum.inr y) → Qb ρ y)
    (hl : SOK (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (RC l)
      (fun ρ' z => Q (envTl ρ') z) Bbody)
    (hr : SOK (fun ρ' => P (envTl ρ') ∧ Qb (envTl ρ') (envHd ρ')) (RC r)
      (fun ρ' z => Q (envTl ρ') z) Bbody) : SOK P (RC (.caseSum e l r)) Q (Be + Bbody) := by
  by_cases hq : LQF e
  · exact Fig8LiftReSOK.SessOK.liftRe_caseSum e hq
      (fun ρ hp hρ => let re := qFree_extract hq he hp hρ
        ⟨re.1, re.2.2, fun x hx => hInl ρ x hp (hx ▸ re.2.1), fun y hy => hInr ρ y hp (hy ▸ re.2.1)⟩) hl hr
  · have hcomp : RC (.caseSum e l r) =
        .bind (RE e) (.caseSum (.var .zero) ((RC l).renameM lift1) ((RC r).renameM lift1)) :=
      reSamp_bind_ren2_eq (w := w) (hw0 := hw0) lift1 lift1
        (.caseSum (.var .zero)) (.caseSum (.var .zero)) (fun _ _ => rfl) (fun _ _ _ _ => rfl)
        (lC_ite_false (I := I) e hq) _ (lE_noSamp e) (lC_noSamp l) (lC_noSamp r)
    rw [hcomp]; exact bind_caseSum_var0 he hInl hInr hl hr

theorem liftReC_query {Γ : List (Ty sSig)} (g : I.Tag) {P : Env Γ → Prop} {e : Expr AOp Γ (I.dom g)}
    {Qe : Env Γ → (I.dom g).denote → Prop} {Q : Env Γ → (I.cod g).denote → Prop} {Be Bq : ℕ}
    (he : SOK P (RE e) Qe Be)
    (hwq : ∀ ρ x, P ρ → Qe ρ x → ValFitsW w enc (I.dom g) x → Wd.q (Sum.inr (Sum.inr g)) x ≤ Bq)
    (hans : ∀ ρ x y, P ρ → Qe ρ x → ValFitsW w enc (I.dom g) x →
      A (Sum.inr (Sum.inr g)) x y → ValFitsW w enc (I.cod g) y ∧ Q ρ y) :
    SOK P (RC (Comp.query (I := withAtomicSmp I) g e)) Q (Be + Bq) := by
  by_cases hq : LQF e
  · exact Fig8LiftReSOK.SessOK.liftRe_query g e hq
      (fun ρ hp hρ => let re := qFree_extract hq he hp hρ
        ⟨re.1, re.2.2, hwq ρ (e.eval ρ) hp re.2.1 (exprFitsW_val w enc e ρ hρ re.1)⟩)
      (fun ρ hp hρ y hy => let re := qFree_extract hq he hp hρ
        hans ρ (e.eval ρ) y hp re.2.1 (exprFitsW_val w enc e ρ hρ re.1) hy)
  · have hcomp : RC (Comp.query (I := withAtomicSmp I) g e) =
        .bind (RE e) (Comp.query (I := sReI) (Sum.inr (Sum.inr g)) (.var .zero)) :=
      reSamp_drop_eq (w := w) (hw0 := hw0)
        (lC_ite_false (I := I) (r2 := .bind (lE0 e) (Comp.query (I := sPtI) (Sum.inr (Sum.inr g)) (.var .zero))) e hq) _
        (and_t (lE_noSamp (K := K) (decT := decT) (I := I) e) rfl)
    rw [hcomp]
    exact bind_query_var0 (Sum.inr (Sum.inr g)) he hwq hans

/-- `sample .pt` rule for `liftReC` preserving the argument postcondition `Qe ρ ()`. -/
theorem liftReC_sample_pt_qe {Γ : List (Ty sSig)} {P : Env Γ → Prop} {e : Expr AOp Γ .unit}
    {Qe : Env Γ → Unit → Prop} {Q : Env Γ → Pt → Prop} {Be Bq : ℕ} (he : SOK P (RE e) Qe Be)
    (hwq : ∀ ρ, P ρ → Qe ρ () → Wd.q (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) () ≤ Bq)
    (hans : ∀ ρ y, P ρ → Qe ρ () →
      A (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) () y →
      ValFitsW w enc (.base .pt) y ∧ Q ρ y) :
    SOK P (RC (Comp.sample (I := withAtomicSmp I) (UniformSamplerTag.base AtomicUnifBase.pt) e)) Q (Be + Bq) := by
  let gg : (sReI).Tag := Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)
  by_cases hq : LQF e
  · have he0 : lC0 (Comp.sample (I := withAtomicSmp I) (UniformSamplerTag.base AtomicUnifBase.pt) e) =
        Comp.query (I := sPtI) (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) (RX e) := by
      change (if qFree sTbl (RX e) then _ else _) = _
      simp only [show qFree sTbl (RX e) = true from hq, ↓reduceIte]; rfl
    have hcomp : RC (Comp.sample (I := withAtomicSmp I) (UniformSamplerTag.base AtomicUnifBase.pt) e) =
        Comp.query (I := sReI) gg (RX e) :=
      reSamp_drop_eq (w := w) (hw0 := hw0) he0 _ rfl
    rw [hcomp]
    exact SessOK.query (w := w) (enc := enc) (A := A) (W := Wd) gg (RX e) (Be := Be) (Bq := Bq)
      (fun ρ hp hρ => let re := qFree_extract hq he hp hρ
        ⟨(exprFitsW_liftReX C K Dh encPt encT decT lam enc e ρ).mpr re.1,
         (exprWork_liftReX C K Dh encPt encT decT lam Wd.f e ρ).trans_le re.2.2, hwq ρ hp re.2.1⟩)
      (fun ρ hp hρ y hy => hans ρ y hp (qFree_extract hq he hp hρ).2.1 hy)
  · have hcomp : RC (Comp.sample (I := withAtomicSmp I) (UniformSamplerTag.base AtomicUnifBase.pt) e) =
        .bind (RE e) (Comp.query (I := sReI) gg (.var .zero)) :=
      reSamp_drop_eq (w := w) (hw0 := hw0)
        (lC_ite_false (I := I)
          (r2 := .bind (lE0 e) (Comp.query (I := sPtI) (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) (.var .zero)))
          e hq) _
        (and_t (lE_noSamp (K := K) (decT := decT) (I := I) e) rfl)
    rw [hcomp]
    exact bind_query_var0 gg he (fun ρ _ hp hq _ => hwq ρ hp hq) (fun ρ _ y hp hq _ => hans ρ y hp hq)

theorem liftReC_sample_pt {Γ : List (Ty sSig)} {P : Env Γ → Prop} {e : Expr AOp Γ .unit}
    {Qe : Env Γ → Unit → Prop} {Q : Env Γ → Pt → Prop} {Be Bq : ℕ} (he : SOK P (RE e) Qe Be)
    (hwq : ∀ ρ, P ρ → Wd.q (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) () ≤ Bq)
    (hans : ∀ ρ y, P ρ → A (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) () y →
      ValFitsW w enc (.base .pt) y ∧ Q ρ y) :
    SOK P (RC (Comp.sample (I := withAtomicSmp I) (UniformSamplerTag.base AtomicUnifBase.pt) e)) Q (Be + Bq) :=
  liftReC_sample_pt_qe he (fun ρ hp _ => hwq ρ hp) (fun ρ y hp _ hy => hans ρ y hp hy)

theorem liftReC_sample_bool_unit {Γ : List (Ty sSig)} {P : Env Γ → Prop} {Bs : ℕ}
    (hs : ∀ ρ, P ρ → Wd.s UniformSamplerTag.bool () ≤ Bs) :
    SOK P (RC (Comp.sample (I := withAtomicSmp I) UniformSamplerTag.bool .unit)) (fun _ _ => True) Bs :=
  (SessOK.sample (w := w) (enc := enc) (A := A) (W := Wd) (I := sReI) UniformSamplerTag.bool .unit
    (Be := 0) (Bs := Bs) (fun ρ hp _ => ⟨trivial, le_rfl, hs ρ hp⟩) (fun _ _ _ _ _ => ⟨trivial, trivial⟩))
    <~ (Nat.zero_add Bs).le

theorem liftReC_sample_bv256_unit {Γ : List (Ty sSig)} {P : Env Γ → Prop} {Bs : ℕ}
    (hs : ∀ ρ, P ρ → Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ Bs)
    (hfit : ∀ x : BitVec 256, ValFitsW w enc (.base .bv256) x) :
    SOK P (RC (Comp.sample (I := withAtomicSmp I) (UniformSamplerTag.base AtomicUnifBase.bv256) .unit))
      (fun _ _ => True) Bs :=
  (SessOK.sample (w := w) (enc := enc) (A := A) (W := Wd) (I := sReI)
    (UniformSamplerTag.base AtomicBaseUnif.bv256) .unit (Be := 0) (Bs := Bs)
    (fun ρ hp _ => ⟨trivial, le_rfl, hs ρ hp⟩) (fun _ _ _ y _ => ⟨hfit y, trivial⟩)) <~ (Nat.zero_add Bs).le

theorem liftReC_iter {Γ : List (Ty sSig)} {t : Ty sSig} {P : Env Γ → Prop} (n : ℕ) (hn : Fits w n)
    (Inv : Env Γ → ℕ → t.denote → Prop) {Be Bb : ℕ} {e : Expr AOp Γ t}
    {body : Comp AOp (withAtomicSmp I) (t :: Γ) t} (he : SOK P (RE e) (fun ρ v => Inv ρ 0 v) Be)
    (hb : ∀ j < n, SOK (fun ρ' => P (envTl ρ') ∧ Inv (envTl ρ') j (envHd ρ')) (RC body)
      (fun ρ' y => Inv (envTl ρ') (j + 1) y) Bb) :
    SOK P (RC (.iter n e body)) (fun ρ y => Inv ρ n y) (Be + n * Bb) := by
  by_cases hq : LQF e
  · exact Fig8LiftReSOK.SessOK.liftRe_iter n e Inv hn hq
      (fun ρ hp hρ => let re := qFree_extract hq he hp hρ; ⟨re.1, re.2.2, re.2.1⟩) hb
  · have hcomp : RC (.iter n e body) = .bind (RE e) (.iter n (.var .zero) ((RC body).renameM lift1)) :=
      reSamp_bind_ren1_eq (w := w) (hw0 := hw0) lift1 (.iter n (.var .zero)) (.iter n (.var .zero))
        (fun _ => rfl) (fun _ _ => rfl) (lC_ite_false (I := I) e hq) _ (lE_noSamp e) (lC_noSamp body)
    rw [hcomp]
    exact (SessOK.bind he (SessOK.iter (Be := 0) (Bb := Bb) n (e := (.var .zero : Expr _ (t :: Γ) t)) _
      (fun ρ' j v => Inv (envTl ρ') j v) hn
      (fun ρ' hp _ => by rcases ρ' with _ | ⟨v, ρ⟩; exact ⟨trivial, le_rfl, hp.2⟩)
      (fun j hj => (sessOK_liftWk1 (hb j hj)).conseq (fun _ h => ⟨h.1.1, h.2⟩) (fun _ _ _ h => h) le_rfl))) <~ (by omega)

theorem liftReC_findM {Γ : List (Ty sSig)} {a : Ty sSig} {P : Env Γ → Prop} (Kc Mc : ℕ)
    {el : Expr AOp Γ (.list a)} {p : Comp AOp (withAtomicSmp I) (a :: Γ) .bool}
    {ElemOK : Env Γ → a.denote → Prop} {Bl Bp : ℕ} (hKc : Fits w Kc)
    (hl : SOK P (RE el) (fun ρ (v : List a.denote) => (v.take Kc).length ≤ Mc ∧ ∀ x ∈ v.take Kc, ElemOK ρ x) Bl)
    (hp : SOK (fun ρ' => P (envTl ρ') ∧ ElemOK (envTl ρ') (envHd ρ')) (RC p) (fun _ _ => True) Bp) :
    SOK P (RC (.findM Kc el p)) (fun ρ y => ∀ x, y = some x → ElemOK ρ x) (Bl + Mc * Bp) := by
  by_cases hq : LQF el
  · exact Fig8LiftReSOK.SessOK.liftRe_findM Kc Mc el hKc hq
      (fun ρ hP hρ => let rl := qFree_extract hq hl hP hρ; ⟨rl.1, rl.2.2, rl.2.1.1, rl.2.1.2⟩) hp
  · have hcomp : RC (.findM Kc el p) = .bind (RE el) (.findM Kc (.var .zero) ((RC p).renameM lift1)) :=
      reSamp_bind_ren1_eq (w := w) (hw0 := hw0) lift1 (.findM Kc (.var .zero)) (.findM Kc (.var .zero))
        (fun _ => rfl) (fun _ _ => rfl) (lC_ite_false (I := I) el hq) _ (lE_noSamp el) (lC_noSamp p)
    rw [hcomp]; exact bind_findM_var0 Kc Mc hKc hl hp

theorem liftReC_anyM {Γ : List (Ty sSig)} {a : Ty sSig} {P : Env Γ → Prop} (Kc Mc : ℕ)
    {el : Expr AOp Γ (.list a)} {p : Comp AOp (withAtomicSmp I) (a :: Γ) .bool}
    {ElemOK : Env Γ → a.denote → Prop} {Bl Bp : ℕ} (hKc : Fits w Kc)
    (hl : SOK P (RE el) (fun ρ (v : List a.denote) => (v.take Kc).length ≤ Mc ∧ ∀ x ∈ v.take Kc, ElemOK ρ x) Bl)
    (hp : SOK (fun ρ' => P (envTl ρ') ∧ ElemOK (envTl ρ') (envHd ρ')) (RC p) (fun _ _ => True) Bp) :
    SOK P (RC (.anyM Kc el p)) (fun _ _ => True) (Bl + Mc * Bp) := by
  by_cases hq : LQF el
  · exact Fig8LiftReSOK.SessOK.liftRe_anyM Kc Mc el hKc hq
      (fun ρ hP hρ => let rl := qFree_extract hq hl hP hρ; ⟨rl.1, rl.2.2, rl.2.1.1, rl.2.1.2⟩) hp
  · have hcomp : RC (.anyM Kc el p) = .bind (RE el) (.anyM Kc (.var .zero) ((RC p).renameM lift1)) :=
      reSamp_bind_ren1_eq (w := w) (hw0 := hw0) lift1 (.anyM Kc (.var .zero)) (.anyM Kc (.var .zero))
        (fun _ => rfl) (fun _ _ => rfl) (lC_ite_false (I := I) el hq) _ (lE_noSamp el) (lC_noSamp p)
    rw [hcomp]; exact bind_anyM_var0 Kc Mc hKc hl hp

end Core

end Computational.Proofs.WordRAM.Session.OuterDFPrngLiftE
