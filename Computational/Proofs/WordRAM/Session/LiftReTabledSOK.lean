/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8LiftReSOK  -- proof-setup: allow-public-import SessOK, LiftQFree, liftReX, and liftReC appear in exported signatures
public import Computational.Proofs.WordRAM.Session.KitLiftRe  -- proof-setup: allow-public-import SessOK.kitLiftC_renameM appears in rename transfers
public import Computational.Proofs.WordRAM.Compile.NatRange  -- proof-setup: allow-public-import OpHooks, AEnv, Shp, Sat, EnvSat, aExpr appear in exported signatures
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.Fits

/-!
# Tabled-Op & Full-Sampler `SessOK` Combinators over `liftReC` / `liftReE` (`LiftReTabledSOK`)

**Not trusted.** Extends `Fig8LiftReSOK` with all 6 `atomicSamplers` tags, non-`qFree` head
combinators (`ite`, `caseOpt`, `caseSum`, `sample`, `iter`, `foldM`), and `sessTblL` `postE` facts.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (AtomicBaseUnif AtomicUnifBase Comp Env Expr Iface Ops Sig Ty UniformSamplerTag
  Var atomicFig8Ops atomicSessionOps atomicSig liftRen)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.LiftReTabledSOK

open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed liftC qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  wireEval)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC inlOpsC isSamplePt noSamp
  ptStbl sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl envTl_cons)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LiftQFree exprFitsW_liftReX
  exprWork_liftReX liftReX liftReX_eval liftReC_ret_of_qFree liftReC_ite_of_qFree
  liftReC_caseOpt_of_qFree liftReC_caseSum_of_qFree liftReC_iter_of_qFree liftReC_foldM_of_qFree)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)

/-! ## 1. Generic `SessOK` weakening & `dropSamplePtC` / `reSampC` rename lemmas -/

section GenericSess

section SessHelpers

variable {w : ℕ} {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {J : Iface S T}
  {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred J} {Wd : SiteD O J}

/-- Fit-aware consequence rule: `P' → P` and `Q → Q'` may assume `EnvFitsW w enc ρ`. -/
theorem SessOK.conseqF {Γ : List (Ty S)} {t : Ty S} {P P' : Env Γ → Prop} {c : Comp O J Γ t}
    {Q Q' : Env Γ → t.denote → Prop} {B B' : ℕ} (h : SessOK w enc A Wd P c Q B)
    (hP : ∀ ρ, P' ρ → EnvFitsW w enc ρ → P ρ)
    (hQ : ∀ ρ y, P' ρ → EnvFitsW w enc ρ → Q ρ y → Q' ρ y) (hB : B ≤ B') :
    SessOK w enc A Wd P' c Q' B' where
  fits ρ hp hρ := h.fits ρ (hP ρ hp hρ) hρ
  post ρ hp hρ y hy := hQ ρ y hp hρ (h.post ρ (hP ρ hp hρ) hρ y hy)
  dyn ρ hp hρ := (h.dyn ρ (hP ρ hp hρ) hρ).trans hB

/-- Extract `exprFitsW`, `exprWork ≤ B`, and post from `SessOK` on `.ret e`. -/
theorem SessOK.ret_dest {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop}
    {Q : Env Γ → t.denote → Prop} {B : ℕ} {e : Expr O Γ t}
    (h : SessOK w enc A Wd P (.ret e) Q B) (ρ : Env Γ) (hp : P ρ) (hρ : EnvFitsW w enc ρ) :
    exprFitsW w enc e ρ ∧ exprWork Wd.f e ρ ≤ B ∧ Q ρ (e.eval ρ) :=
  ⟨h.fits ρ hp hρ, h.dyn ρ hp hρ, h.post ρ hp hρ (e.eval ρ) (by simp [wireEval, gsupp])⟩

/-- Weakening of a `SessOK` certificate via `Comp.wk1` (`envTl` pullback). -/
theorem SessOK.wk1 {Γ : List (Ty S)} {a t : Ty S} {P : Env Γ → Prop}
    {Q : Env Γ → t.denote → Prop} {c : Comp O J Γ t} {B : ℕ} (h : SessOK w enc A Wd P c Q B) :
    SessOK w enc A Wd (fun ρ : Env (a :: Γ) => P (envTl ρ))
      c.wk1 (fun ρ y => Q (envTl ρ) y) B :=
  SessOK.renameM _ h fun ρ' hp hρ' => by
    rcases ρ' with _ | ⟨_, ρ⟩; exact ⟨ρ, hp, hρ'.2, fun _ _ => rfl, fun _ hy => hy⟩

/-- Weakening `SessOK` under `Comp.wk2` (two prepended variables). -/
theorem SessOK.wk2 {Γ : List (Ty S)} {a b t : Ty S} {P : Env Γ → Prop}
    {Q : Env Γ → t.denote → Prop} {c : Comp O J Γ t} {B : ℕ} (h : SessOK w enc A Wd P c Q B) :
    SessOK w enc A Wd (fun ρ : Env (a :: b :: Γ) => P (envTl (envTl ρ)))
      c.wk2 (fun ρ y => Q (envTl (envTl ρ)) y) B :=
  SessOK.renameM _ h fun ρ' hp hρ' => by
    rcases ρ' with _ | ⟨_, _ | ⟨_, ρ⟩⟩; exact ⟨ρ, hp, hρ'.2.2, fun _ _ => rfl, fun _ hy => hy⟩

/-- Pulling back `SessOK` under `liftRen (fun _ v => .succ v)` (dropping var 1). -/
theorem SessOK.liftWk1 {Γ : List (Ty S)} {x a t : Ty S} {P : Env (x :: Γ) → Prop}
    {Q : Env (x :: Γ) → t.denote → Prop} {c : Comp O J (x :: Γ) t} {B : ℕ}
    (h : SessOK w enc A Wd P c Q B) :
    SessOK w enc A Wd (fun ρ : Env (x :: a :: Γ) => P (.cons (envHd ρ) (envTl (envTl ρ))))
      (c.renameM (liftRen (fun ⦃_⦄ v => .succ v)))
      (fun ρ y => Q (.cons (envHd ρ) (envTl (envTl ρ))) y) B :=
  SessOK.renameM _ h fun ρ' hp hρ' => by
    rcases ρ' with _ | ⟨v, _ | ⟨_, ρ⟩⟩
    exact ⟨.cons v ρ, hp, ⟨hρ'.1, hρ'.2.2⟩, fun _ u => by cases u <;> rfl, fun _ hy => hy⟩

private theorem lift2Wk2_aux {Γ : List (Ty S)} {x y a b t : Ty S} {P : Env (x :: y :: Γ) → Prop}
    {Q : Env (x :: y :: Γ) → t.denote → Prop} {c : Comp O J (x :: y :: Γ) t} {B : ℕ}
    (h : SessOK w enc A Wd P c Q B) :
    SessOK w enc A Wd
      (fun ρ : Env (x :: y :: a :: b :: Γ) =>
        P (.cons (envHd ρ) (.cons (envHd (envTl ρ)) (envTl (envTl (envTl (envTl ρ)))))))
      (c.renameM (liftRen (liftRen (fun ⦃_⦄ v => .succ (.succ v)))))
      (fun ρ r =>
        Q (.cons (envHd ρ) (.cons (envHd (envTl ρ)) (envTl (envTl (envTl (envTl ρ)))))) r) B :=
  SessOK.renameM _ h fun ρ' hp hρ' => by
    rcases ρ' with _ | ⟨vx, _ | ⟨vy, _ | ⟨_, _ | ⟨_, ρ⟩⟩⟩⟩
    exact ⟨.cons vx (.cons vy ρ), hp, ⟨hρ'.1, hρ'.2.1, hρ'.2.2.2.2⟩,
      fun _ u => by rcases u with _ | _ | u <;> rfl, fun _ hy => hy⟩

/-- Pulling back `SessOK` under `liftRen (liftRen (fun _ v => .succ (.succ (.succ v))))`. -/
theorem SessOK.lift2Wk3 {Γ : List (Ty S)} {x y a b d t : Ty S} {P : Env (x :: y :: Γ) → Prop}
    {Q : Env (x :: y :: Γ) → t.denote → Prop} {c : Comp O J (x :: y :: Γ) t} {B : ℕ}
    (h : SessOK w enc A Wd P c Q B) :
    SessOK w enc A Wd
      (fun ρ : Env (x :: y :: a :: b :: d :: Γ) =>
        P (.cons (envHd ρ) (.cons (envHd (envTl ρ))
          (envTl (envTl (envTl (envTl (envTl ρ))))))))
      (c.renameM (liftRen (liftRen (fun ⦃_⦄ v => .succ (.succ (.succ v))))))
      (fun ρ r =>
        Q (.cons (envHd ρ) (.cons (envHd (envTl ρ))
          (envTl (envTl (envTl (envTl (envTl ρ))))))) r) B :=
  SessOK.renameM _ h fun ρ' hp hρ' => by
    rcases ρ' with _ | ⟨vx, _ | ⟨vy, _ | ⟨_, _ | ⟨_, _ | ⟨_, ρ⟩⟩⟩⟩⟩
    exact ⟨.cons vx (.cons vy ρ), hp, ⟨hρ'.1, hρ'.2.1, hρ'.2.2.2.2.2⟩,
      fun _ u => by rcases u with _ | _ | u <;> rfl, fun _ hy => hy⟩

end SessHelpers

private theorem dropSamplePtC_renameM_local {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O (withAtomicSmp J) Γ t)
      (h : noSamp isSamplePt c = true) (h' : noSamp isSamplePt (c.renameM ξ) = true),
      dropSamplePtC (c.renameM ξ) h' = (dropSamplePtC c h).renameM ξ := by
  intro Γ Δ t ξ c; induction c generalizing Δ with
  | ret _ | query _ _ => intros; rfl
  | sample s _ =>
    intro h _
    rcases s with _ | _ | (_ | _ | _ | _) <;> first | rfl | (simp [noSamp, isSamplePt] at h)
  | bind _ _ ih1 ih2 | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    intro h h'; dsimp only [Comp.renameM, dropSamplePtC]; rw [ih1, ih2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih | consumeFirstM _ _ _ _ ih
  | foldM _ _ _ _ ih => intro h h'; dsimp only [Comp.renameM, dropSamplePtC]; congr 1; exact ih _ h h'

private theorem reSampC_renameM_local {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {J : Iface S T} (f : SampFn J) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O J Γ t),
      reSampC f (c.renameM ξ) = (reSampC f c).renameM ξ := by
  intro Γ Δ t ξ c; induction c generalizing Δ <;> simp only [Comp.renameM, reSampC, *] <;> rfl

/-- Renaming commutes with `reSampC ∘ dropSamplePtC`. -/
theorem liftRe_rename_aux {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (hw0 : 0 < w)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    (c : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (withOpQ (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I))) Γ t)
    (h : noSamp isSamplePt c = true) (h' : noSamp isSamplePt (c.renameM ξ) = true) :
    reSampC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
        (dropSamplePtC (c.renameM ξ) h') =
      (reSampC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
        (dropSamplePtC c h)).renameM ξ := by
  rw [dropSamplePtC_renameM_local ξ c h h', reSampC_renameM_local]

/-- Weakening `SessOK` for a `liftReC` computation along an arbitrary renaming. -/
theorem SessOK.liftRe_renameM {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {P : Env Γ → Prop} {P' : Env Δ → Prop}
    {c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t}
    {Q : Env Γ → t.denote → Prop} {Q' : Env Δ → t.denote → Prop} {B : ℕ}
    (h : SessOK w enc A Wd P (liftReC C K Dh encPt encT decT lam I hw0 c) Q B)
    (hpull : ∀ ρ', P' ρ' → EnvFitsW w enc ρ' →
      ∃ ρ, P ρ ∧ EnvFitsW w enc ρ ∧
        (∀ ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = ρ.get v) ∧ (∀ y, Q ρ y → Q' ρ' y)) :
    SessOK w enc A Wd P' (liftReC C K Dh encPt encT decT lam I hw0 (c.renameM ξ)) Q' B :=
  KitLiftRe.SessOK.kitLiftC_renameM ξ h hpull

/-- Every tabled `atomicFig8Ops` op in `sessTblL` has trivial identity post-expression. -/
theorem sessTblL_postE_props {ℓ w : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
    (wf : (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op) →
      ((atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).dom o).denote → ℕ)
    (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op)
    (h : (sessTblL ℓ Pt W C K Dh encPt encT decT lam (.inl (.inl o))).isSome = true)
    (Γ : List (Ty (atomicSig ℓ Pt)))
    (ρ : Env (((sessTblL ℓ Pt W C K Dh encPt encT decT lam (.inl (.inl o))).get h).raw ::
      (atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o :: Γ)) :
    let pe := ((sessTblL ℓ Pt W C K Dh encPt encT decT lam (.inl (.inl o))).get h).postE Γ
    exprFitsW w enc pe ρ ∧ exprWork wf pe ρ = 0 := by
  rcases o with ((_ | (pe | _)) | _)
  · simp [sessTblL, Computational.Proofs.ReductionDsl.OpQuerySess.sessTbl,
      Computational.Proofs.ReductionDsl.OpQuerySess.fig8Tbl,
      Computational.Proofs.ReductionDsl.OpQuerySess.fsTbl,
      Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.sum,
      Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none'] at h
  · cases pe; exact ⟨trivial, rfl⟩
  · exact ⟨trivial, rfl⟩
  · exact ⟨trivial, rfl⟩

end GenericSess

/-! ## 2. Full `atomicSamplers` `SessOK` rules & non-`qFree` head combinators -/

section LiftReRules

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
  {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
  {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}

private theorem liftRe_sample_qFree_aux {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (s : UniformSamplerTag AtomicBaseUnif)
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .unit)
    {Q : Env Γ → ((reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).smp.sTy s).denote → Prop}
    {Be Bs : ℕ}
    (he : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc e ρ ∧
      exprWork (fun o x => Wd.f (.inl (.inl o)) x) e ρ ≤ Be ∧ Wd.s s (e.eval ρ) ≤ Bs)
    (hsmp : ∀ ρ, P ρ → EnvFitsW w enc ρ →
      ∀ y ∈ support ((reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
          (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).smp.samp s (e.eval ρ)),
        ValFitsW w enc _ y ∧ Q ρ y) :
    SessOK w enc A Wd P
      (.sample (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
          (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))
        s (liftReX C K Dh encPt encT decT lam e)) Q (Be + Bs) :=
  SessOK.sample (A := A) (W := Wd) (Q := Q) (Be := Be) (Bs := Bs) s
    (liftReX C K Dh encPt encT decT lam e)
    (fun ρ hp hρ => ⟨(exprFitsW_liftReX C K Dh encPt encT decT lam enc e ρ).2 (he ρ hp hρ).1,
      (exprWork_liftReX C K Dh encPt encT decT lam _ e ρ).trans_le (he ρ hp hρ).2.1,
      by erw [liftReX_eval C K Dh encPt encT decT lam e ρ]; exact (he ρ hp hρ).2.2⟩)
    (fun ρ hp hρ y hy => hsmp ρ hp hρ y
      (by erw [liftReX_eval C K Dh encPt encT decT lam e ρ] at hy; exact hy))

/-- `SessOK` for `.sample (.base .bv128) e` (`LiftQFree` head). -/
theorem SessOK.liftRe_sample_bv128 {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop} (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .unit)
    {Q : Env Γ → BitVec 128 → Prop} {Be Bs : ℕ}
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e)
    (he : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc e ρ ∧
      exprWork (fun o x => Wd.f (.inl (.inl o)) x) e ρ ≤ Be ∧
      Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv128) (e.eval ρ) ≤ Bs)
    (hsmp : ∀ ρ, P ρ → EnvFitsW w enc ρ →
      ∀ y ∈ support ((reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
          (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).smp.samp
          (UniformSamplerTag.base AtomicBaseUnif.bv128) (e.eval ρ)),
        ValFitsW w enc (.base .bv128) y ∧ Q ρ y) :
    SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0
        (.sample (I := withAtomicSmp I) (UniformSamplerTag.base AtomicUnifBase.bv128) e))
      Q (Be + Bs) := by
  have hEq : liftReC C K Dh encPt encT decT lam I hw0
        (.sample (I := withAtomicSmp I) (.base .bv128) e) =
      .sample (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) (.base .bv128)
        (liftReX C K Dh encPt encT decT lam e) := by
    have hs : (ptStbl ℓ Pt W I (.base .bv128)).isSome = false := rfl
    simp only [liftReC, inlOpsC, liftC, hs, Bool.false_eq_true, ↓reduceDIte, hq, ↓reduceIte]; rfl
  rw [hEq]; exact liftRe_sample_qFree_aux (.base .bv128) e he hsmp

/-- `SessOK` for `.sample (.base .bv256) e` (`LiftQFree` head). -/
theorem SessOK.liftRe_sample_bv256 {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop} (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .unit)
    {Q : Env Γ → BitVec 256 → Prop} {Be Bs : ℕ}
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e)
    (he : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc e ρ ∧
      exprWork (fun o x => Wd.f (.inl (.inl o)) x) e ρ ≤ Be ∧
      Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) (e.eval ρ) ≤ Bs)
    (hsmp : ∀ ρ, P ρ → EnvFitsW w enc ρ →
      ∀ y ∈ support ((reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
          (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).smp.samp
          (UniformSamplerTag.base AtomicBaseUnif.bv256) (e.eval ρ)),
        ValFitsW w enc (.base .bv256) y ∧ Q ρ y) :
    SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0
        (.sample (I := withAtomicSmp I) (UniformSamplerTag.base AtomicUnifBase.bv256) e))
      Q (Be + Bs) := by
  have hEq : liftReC C K Dh encPt encT decT lam I hw0
        (.sample (I := withAtomicSmp I) (.base .bv256) e) =
      .sample (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) (.base .bv256)
        (liftReX C K Dh encPt encT decT lam e) := by
    have hs : (ptStbl ℓ Pt W I (.base .bv256)).isSome = false := rfl
    simp only [liftReC, inlOpsC, liftC, hs, Bool.false_eq_true, ↓reduceDIte, hq, ↓reduceIte]; rfl
  rw [hEq]; exact liftRe_sample_qFree_aux (.base .bv256) e he hsmp

/-- `SessOK` for `.sample (.base .pt) e` (`LiftQFree` head; lowered to query `samplePt`). -/
theorem SessOK.liftRe_sample_pt {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop} (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .unit)
    {Q : Env Γ → Pt → Prop} {Be Bq : ℕ}
    (hq : LiftQFree (W := W) C K Dh encPt encT decT lam e)
    (he : ∀ ρ, P ρ → EnvFitsW w enc ρ → exprFitsW w enc e ρ ∧
      exprWork (fun o x => Wd.f (.inl (.inl o)) x) e ρ ≤ Be ∧
      Wd.q (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) (e.eval ρ) ≤ Bq)
    (hans : ∀ ρ, P ρ → EnvFitsW w enc ρ →
      ∀ y, A (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) (e.eval ρ) y →
        ValFitsW w enc (.base .pt) y ∧ Q ρ y) :
    SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0
        (.sample (I := withAtomicSmp I) (UniformSamplerTag.base AtomicUnifBase.pt) e))
      Q (Be + Bq) := by
  have hEq : liftReC C K Dh encPt encT decT lam I hw0
        (.sample (I := withAtomicSmp I) (.base .pt) e) =
      .query (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))
        (Sum.inr (Sum.inl ⟨.base .pt, rfl⟩)) (liftReX C K Dh encPt encT decT lam e) := by
    have hs : (ptStbl ℓ Pt W I (.base .pt)).isSome = true := rfl
    simp only [liftReC, inlOpsC, liftC, hs, ↓reduceDIte, hq, ↓reduceIte]; rfl
  rw [hEq]
  refine SessOK.query (A := A) (W := Wd) (Q := Q) (Be := Be) (Bq := Bq)
    (Sum.inr (Sum.inl ⟨.base .pt, rfl⟩)) (liftReX C K Dh encPt encT decT lam e)
    (fun ρ hp hρ => ⟨(exprFitsW_liftReX C K Dh encPt encT decT lam enc e ρ).2 (he ρ hp hρ).1,
      (exprWork_liftReX C K Dh encPt encT decT lam _ e ρ).trans_le (he ρ hp hρ).2.1,
      by erw [liftReX_eval C K Dh encPt encT decT lam e ρ]; exact (he ρ hp hρ).2.2⟩)
    (fun ρ hp hρ y hy => hans ρ hp hρ y
      (by erw [liftReX_eval C K Dh encPt encT decT lam e ρ] at hy; exact hy))

private theorem liftRe_sample_any_nonPt {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    {Qe : Env Γ → Unit → Prop} {Be Bs : ℕ}
    (s : UniformSamplerTag AtomicBaseUnif)
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .unit)
    {Q : Env Γ → ((reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).smp.sTy s).denote → Prop}
    (he : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 e) Qe Be)
    (hs1 : ∀ ρ, P ρ → EnvFitsW w enc ρ → Wd.s s () ≤ Bs)
    (hs2 : ∀ ρ, P ρ → EnvFitsW w enc ρ → Qe ρ () →
      ∀ y ∈ support ((reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).smp.samp s ()),
        ValFitsW w enc _ y ∧ Q ρ y) :
    (∀ (_ : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
        (liftReX C K Dh encPt encT decT lam e) = true),
      SessOK w enc A Wd P
        (.sample (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
          (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) s
          (liftReX C K Dh encPt encT decT lam e)) Q (Be + Bs)) ∧
    SessOK w enc A Wd P
      (.bind (liftReE C K Dh encPt encT decT lam I hw0 e)
        (.sample (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
          (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) s (.var .zero)))
      Q (Be + Bs) :=
  ⟨fun hq =>
    have he' : SessOK w enc A Wd P (.ret (liftReX C K Dh encPt encT decT lam e)) Qe Be := by
      simpa only [liftReE, liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 e hq] using he
    SessOK.sample s _
      (fun ρ hp hρ => let r := SessOK.ret_dest he' ρ hp hρ; ⟨r.1, r.2.1, hs1 ρ hp hρ⟩)
      (fun ρ hp hρ y hy => hs2 ρ hp hρ (SessOK.ret_dest he' ρ hp hρ).2.2 y hy),
   SessOK.bind he ((SessOK.sample
    (I := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))
    (A := A) (W := Wd)
    (P := fun ρ' : Env (.unit :: Γ) => P (envTl ρ') ∧ Qe (envTl ρ') ())
    (Q := fun ρ' y => Q (envTl ρ') y) (Be := 0) (Bs := Bs) s (.var .zero)
    (fun ρ ⟨hp, _⟩ hρ => ⟨trivial, Nat.zero_le _, by cases ρ; exact hs1 _ hp hρ.2⟩)
    (fun ρ ⟨hp, hqe⟩ hρ y hy => by cases ρ; exact hs2 _ hp hρ.2 hqe y hy)).conseq
      (B' := Bs) (fun _ h => h) (fun _ _ _ h => h) (by omega))⟩

/-- General non-`qFree` `.sample` for any `UniformSamplerTag AtomicUnifBase` (including `.pt`). -/
theorem SessOK.liftRe_sample_any {Γ : List (Ty (atomicSig ℓ Pt))}
    {P : Env Γ → Prop} (s : UniformSamplerTag AtomicUnifBase)
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .unit)
    {Qe : Env Γ → Unit → Prop}
    {Q : Env Γ → ((withAtomicSmp I).smp.sTy s).denote → Prop} {Be Bs : ℕ}
    (he : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 e) Qe Be)
    (hs : match s with
      | .bool =>
          (∀ ρ, P ρ → EnvFitsW w enc ρ → Wd.s UniformSamplerTag.bool () ≤ Bs) ∧
          (∀ ρ, P ρ → EnvFitsW w enc ρ → Qe ρ () →
            ∀ y ∈ support ((reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
              (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).smp.samp
              UniformSamplerTag.bool ()),
              ValFitsW w enc .bool y ∧ Q ρ y)
      | .index N =>
          (∀ ρ, P ρ → EnvFitsW w enc ρ → Wd.s (UniformSamplerTag.index N) () ≤ Bs) ∧
          (∀ ρ, P ρ → EnvFitsW w enc ρ → Qe ρ () →
            ∀ y ∈ support ((reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
              (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).smp.samp
              (UniformSamplerTag.index N) ()),
              ValFitsW w enc .nat y ∧ Q ρ y)
      | .base .bv128 =>
          (∀ ρ, P ρ → EnvFitsW w enc ρ →
            Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv128) () ≤ Bs) ∧
          (∀ ρ, P ρ → EnvFitsW w enc ρ → Qe ρ () →
            ∀ y ∈ support ((reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
              (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).smp.samp
              (UniformSamplerTag.base AtomicBaseUnif.bv128) ()),
              ValFitsW w enc (.base .bv128) y ∧ Q ρ y)
      | .base .bv256 =>
          (∀ ρ, P ρ → EnvFitsW w enc ρ →
            Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ Bs) ∧
          (∀ ρ, P ρ → EnvFitsW w enc ρ → Qe ρ () →
            ∀ y ∈ support ((reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
              (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).smp.samp
              (UniformSamplerTag.base AtomicBaseUnif.bv256) ()),
              ValFitsW w enc (.base .bv256) y ∧ Q ρ y)
      | .base .bv512 =>
          (∀ ρ, P ρ → EnvFitsW w enc ρ →
            Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv512) () ≤ Bs) ∧
          (∀ ρ, P ρ → EnvFitsW w enc ρ → Qe ρ () →
            ∀ y ∈ support ((reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
              (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).smp.samp
              (UniformSamplerTag.base AtomicBaseUnif.bv512) ()),
              ValFitsW w enc (.base .bv512) y ∧ Q ρ y)
      | .base .pt =>
          (∀ ρ, P ρ → EnvFitsW w enc ρ →
            Wd.q (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) () ≤ Bs) ∧
          (∀ ρ, P ρ → EnvFitsW w enc ρ → Qe ρ () →
            ∀ y, A (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) () y →
              ValFitsW w enc (.base .pt) y ∧ Q ρ y)) :
    SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0 (.sample (I := withAtomicSmp I) s e)) Q (Be + Bs) := by
  let J := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
  cases hq : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (liftReX C K Dh encPt encT decT lam e) with
  | true =>
    cases s with
    | base b =>
      cases b with
      | pt =>
        have he' : SessOK w enc A Wd P (.ret (liftReX C K Dh encPt encT decT lam e)) Qe Be := by
          simpa only [liftReE, liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 e hq] using he
        have hEq : liftReC C K Dh encPt encT decT lam I hw0 (.sample (I := withAtomicSmp I) (.base .pt) e) =
            .query (I := J) (Sum.inr (Sum.inl ⟨.base .pt, rfl⟩)) (liftReX C K Dh encPt encT decT lam e) := by
          have hst : (ptStbl ℓ Pt W I (.base .pt)).isSome = true := rfl
          simp only [liftReC, inlOpsC, liftC, hst, ↓reduceDIte, hq, ↓reduceIte]; rfl
        rw [hEq]
        exact SessOK.query (I := J) (Sum.inr (Sum.inl ⟨.base .pt, rfl⟩)) _
          (fun ρ hp hρ => let r := SessOK.ret_dest he' ρ hp hρ; ⟨r.1, r.2.1, hs.1 ρ hp hρ⟩)
          (fun ρ hp hρ y hy => hs.2 ρ hp hρ (SessOK.ret_dest he' ρ hp hρ).2.2 y hy)
      | _ =>
        dsimp only [liftReC, inlOpsC, liftC, ptStbl]
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceDIte, hq, ↓reduceIte]
        exact (liftRe_sample_any_nonPt _ e he hs.1 hs.2).1 hq
    | _ =>
      dsimp only [liftReC, inlOpsC, liftC, ptStbl]
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceDIte, hq, ↓reduceIte]
      exact (liftRe_sample_any_nonPt _ e he hs.1 hs.2).1 hq
  | false =>
    cases s with
    | base b =>
      cases b with
      | pt =>
        have hEq : liftReC C K Dh encPt encT decT lam I hw0 (.sample (I := withAtomicSmp I) (.base .pt) e) =
            .bind (liftReE C K Dh encPt encT decT lam I hw0 e)
              (.query (I := J) (Sum.inr (Sum.inl ⟨.base .pt, rfl⟩)) (.var .zero)) := by
          have hst : (ptStbl ℓ Pt W I (.base .pt)).isSome = true := rfl
          simp only [liftReC, liftReE, inlOpsC, liftC, hst, ↓reduceDIte, hq]; rfl
        rw [hEq]
        exact SessOK.bind he ((SessOK.query (I := J) (Be := 0) (Bq := Bs)
          (Sum.inr (Sum.inl ⟨.base .pt, rfl⟩)) (.var .zero)
          (fun ρ ⟨hp, _⟩ hρ => ⟨trivial, Nat.zero_le _, by cases ρ; exact hs.1 _ hp hρ.2⟩)
          (fun ρ ⟨hp, hqe⟩ hρ y hy => by cases ρ; exact hs.2 _ hp hρ.2 hqe y hy)).conseq
            (fun _ h => h) (fun _ _ _ h => h) (by omega))
      | _ =>
        dsimp only [liftReC, liftReE, inlOpsC, liftC, ptStbl]
        simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceDIte, hq, ↓reduceIte]
        exact (liftRe_sample_any_nonPt _ e he hs.1 hs.2).2
    | _ =>
      dsimp only [liftReC, liftReE, inlOpsC, liftC, ptStbl]
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceDIte, hq, ↓reduceIte]
      exact (liftRe_sample_any_nonPt _ e he hs.1 hs.2).2

/-- `ite` with an arbitrary (`qFree` or tabled-op) condition `b`. -/
theorem SessOK.liftRe_ite_any {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qb : Env Γ → Bool → Prop} {Q : Env Γ → t.denote → Prop} {Bb Bc Bd : ℕ}
    (b : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ .bool)
    {c d : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t}
    (hb : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 b) Qb Bb)
    (hc : SessOK w enc A Wd (fun ρ => P ρ ∧ Qb ρ true)
      (liftReC C K Dh encPt encT decT lam I hw0 c) Q Bc)
    (hd : SessOK w enc A Wd (fun ρ => P ρ ∧ Qb ρ false)
      (liftReC C K Dh encPt encT decT lam I hw0 d) Q Bd) :
    SessOK w enc A Wd P (liftReC C K Dh encPt encT decT lam I hw0 (.ite b c d)) Q
      (Bb + max Bc Bd) := by
  cases hq : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (liftReX C K Dh encPt encT decT lam b) with
  | true =>
    have hb' : SessOK w enc A Wd P (.ret (liftReX C K Dh encPt encT decT lam b)) Qb Bb := by
      simpa only [liftReE, liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 b hq] using hb
    rw [liftReC_ite_of_qFree C K Dh encPt encT decT lam I hw0 b c d hq]
    exact SessOK.ite (Bb := Bb) (Bbody := max Bc Bd)
      (fun ρ hp hρ => let r := SessOK.ret_dest hb' ρ hp hρ; ⟨r.1, r.2.1⟩)
      (SessOK.conseqF hc (fun ρ ⟨hp, ht⟩ hρ => ⟨hp, ht ▸ (SessOK.ret_dest hb' ρ hp hρ).2.2⟩)
        (fun _ _ _ _ h => h) (le_max_left _ _))
      (SessOK.conseqF hd (fun ρ ⟨hp, hf⟩ hρ => ⟨hp, hf ▸ (SessOK.ret_dest hb' ρ hp hρ).2.2⟩)
        (fun _ _ _ _ h => h) (le_max_right _ _))
  | false =>
    have hEq : liftReC C K Dh encPt encT decT lam I hw0 (.ite b c d) =
        .bind (liftReE C K Dh encPt encT decT lam I hw0 b)
          (.ite (.var .zero) (liftReC C K Dh encPt encT decT lam I hw0 c).wk1
            (liftReC C K Dh encPt encT decT lam I hw0 d).wk1) := by
      simp only [liftReC, liftReE, inlOpsC, liftC, hq, Bool.false_eq_true, ↓reduceIte,
        dropSamplePtC, reSampC, Comp.wk1]
      congr 1; congr 1 <;> exact liftRe_rename_aux hw0 (fun _ v => .succ v) _ _ _
    rw [hEq]
    exact SessOK.bind (Qb := Q) hb ((SessOK.ite (Bb := 0) (Bbody := max Bc Bd)
      (fun _ _ _ => ⟨by simp [exprFitsW], by simp [exprWork]⟩)
      ((SessOK.wk1 hc).conseq
        (fun ρ h => by rcases ρ with _ | ⟨_, _⟩; rcases h with ⟨⟨hp, hq⟩, rfl⟩; exact ⟨hp, hq⟩)
        (fun _ _ _ h => h) (le_max_left _ _))
      ((SessOK.wk1 hd).conseq
        (fun ρ h => by rcases ρ with _ | ⟨_, _⟩; rcases h with ⟨⟨hp, hq⟩, rfl⟩; exact ⟨hp, hq⟩)
        (fun _ _ _ h => h) (le_max_right _ _))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega))

/-- `caseOpt` with an arbitrary (`qFree` or tabled-op) scrutinee `e`. -/
theorem SessOK.liftRe_caseOpt_any {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qe : Env Γ → Option a.denote → Prop} {Q : Env Γ → t.denote → Prop}
    {Be Bn Bs : ℕ}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.opt a))
    {n : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t}
    {s : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) t}
    (he : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 e) Qe Be)
    (hn : SessOK w enc A Wd (fun ρ => P ρ ∧ Qe ρ none)
      (liftReC C K Dh encPt encT decT lam I hw0 n) Q Bn)
    (hs : SessOK w enc A Wd
      (fun ρ' : Env (a :: Γ) => P (envTl ρ') ∧ Qe (envTl ρ') (some (envHd ρ')))
      (liftReC C K Dh encPt encT decT lam I hw0 s) (fun ρ' y => Q (envTl ρ') y) Bs) :
    SessOK w enc A Wd P (liftReC C K Dh encPt encT decT lam I hw0 (.caseOpt e n s)) Q
      (Be + max Bn Bs) := by
  cases hq : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (liftReX C K Dh encPt encT decT lam e) with
  | true =>
    have he' : SessOK w enc A Wd P (.ret (liftReX C K Dh encPt encT decT lam e)) Qe Be := by
      simpa only [liftReE, liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 e hq] using he
    rw [liftReC_caseOpt_of_qFree C K Dh encPt encT decT lam I hw0 e n s hq]
    exact SessOK.caseOpt (Be := Be) (Bbody := max Bn Bs) (Qa := fun ρ x => Qe ρ (some x))
      (fun ρ hp hρ => let r := SessOK.ret_dest he' ρ hp hρ; ⟨r.1, r.2.1, fun _ hx => hx ▸ r.2.2⟩)
      (SessOK.conseqF hn (fun ρ ⟨hp, hnone⟩ hρ => ⟨hp, hnone ▸ (SessOK.ret_dest he' ρ hp hρ).2.2⟩)
        (fun _ _ _ _ h => h) (le_max_left _ _))
      (hs.conseq (fun _ h => h) (fun _ _ _ h => h) (le_max_right _ _))
  | false =>
    have hEq : liftReC C K Dh encPt encT decT lam I hw0 (.caseOpt e n s) =
        .bind (liftReE C K Dh encPt encT decT lam I hw0 e)
          (.caseOpt (.var .zero) (liftReC C K Dh encPt encT decT lam I hw0 n).wk1
            ((liftReC C K Dh encPt encT decT lam I hw0 s).renameM
              (liftRen (fun ⦃_⦄ v => .succ v)))) := by
      simp only [liftReC, liftReE, inlOpsC, liftC, hq, Bool.false_eq_true, ↓reduceIte,
        dropSamplePtC, reSampC, Comp.wk1]
      congr 1; congr 1
      · exact liftRe_rename_aux hw0 (fun _ v => .succ v) _ _ _
      · exact liftRe_rename_aux hw0 (liftRen (fun _ v => .succ v)) _ _ _
    rw [hEq]
    exact SessOK.bind (Qb := Q) he ((SessOK.caseOpt (Be := 0) (Bbody := max Bn Bs)
      (Qa := fun ρ x => Qe (envTl ρ) (some x))
      (fun ρ ⟨_, hqe⟩ _ => ⟨by simp [exprFitsW], by simp [exprWork], fun _ hx => by
        rcases ρ with _ | ⟨_, _⟩; rw [← hx]; exact hqe⟩)
      ((SessOK.wk1 hn).conseq
        (fun ρ h => by rcases ρ with _ | ⟨_, _⟩; rcases h with ⟨⟨hp, hqe⟩, hn0⟩; exact ⟨hp, hn0 ▸ hqe⟩)
        (fun _ _ _ h => h) (le_max_left _ _))
      ((SessOK.liftWk1 hs).conseq
        (fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨h.1.1, h.2⟩)
        (fun _ _ _ h => by simpa only [envTl_cons] using h) (le_max_right _ _))).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega))

/-- `caseSum` with an arbitrary (`qFree` or tabled-op) scrutinee `e`. -/
theorem SessOK.liftRe_caseSum_any {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qe : Env Γ → (a.denote ⊕ b.denote) → Prop} {Q : Env Γ → t.denote → Prop}
    {Be Bl Br : ℕ}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.sum a b))
    {l : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) t}
    {r : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (b :: Γ) t}
    (he : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 e) Qe Be)
    (hl : SessOK w enc A Wd
      (fun ρ' : Env (a :: Γ) => P (envTl ρ') ∧ Qe (envTl ρ') (.inl (envHd ρ')))
      (liftReC C K Dh encPt encT decT lam I hw0 l) (fun ρ' y => Q (envTl ρ') y) Bl)
    (hr : SessOK w enc A Wd
      (fun ρ' : Env (b :: Γ) => P (envTl ρ') ∧ Qe (envTl ρ') (.inr (envHd ρ')))
      (liftReC C K Dh encPt encT decT lam I hw0 r) (fun ρ' y => Q (envTl ρ') y) Br) :
    SessOK w enc A Wd P (liftReC C K Dh encPt encT decT lam I hw0 (.caseSum e l r)) Q
      (Be + max Bl Br) := by
  cases hq : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (liftReX C K Dh encPt encT decT lam e) with
  | true =>
    have he' : SessOK w enc A Wd P (.ret (liftReX C K Dh encPt encT decT lam e)) Qe Be := by
      simpa only [liftReE, liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 e hq] using he
    rw [liftReC_caseSum_of_qFree C K Dh encPt encT decT lam I hw0 e l r hq]
    exact SessOK.caseSum (Be := Be) (Bbody := max Bl Br)
      (Qa := fun ρ x => Qe ρ (.inl x)) (Qb := fun ρ y => Qe ρ (.inr y))
      (fun ρ hp hρ =>
        let r := SessOK.ret_dest he' ρ hp hρ
        ⟨r.1, r.2.1, fun _ hx => hx ▸ r.2.2, fun _ hy => hy ▸ r.2.2⟩)
      (hl.conseq (fun _ h => h) (fun _ _ _ h => h) (le_max_left _ _))
      (hr.conseq (fun _ h => h) (fun _ _ _ h => h) (le_max_right _ _))
  | false =>
    have hEq : liftReC C K Dh encPt encT decT lam I hw0 (.caseSum e l r) =
        .bind (liftReE C K Dh encPt encT decT lam I hw0 e)
          (.caseSum (.var .zero)
            ((liftReC C K Dh encPt encT decT lam I hw0 l).renameM (liftRen (fun ⦃_⦄ v => .succ v)))
            ((liftReC C K Dh encPt encT decT lam I hw0 r).renameM
              (liftRen (fun ⦃_⦄ v => .succ v)))) := by
      simp only [liftReC, liftReE, inlOpsC, liftC, hq, Bool.false_eq_true, ↓reduceIte,
        dropSamplePtC, reSampC]
      congr 1; congr 1 <;> exact liftRe_rename_aux hw0 (liftRen (fun _ v => .succ v)) _ _ _
    rw [hEq]
    exact SessOK.bind (Qb := Q) he ((SessOK.caseSum (Be := 0) (Bbody := max Bl Br)
      (Qa := fun ρ x => Qe (envTl ρ) (.inl x)) (Qb := fun ρ y => Qe (envTl ρ) (.inr y))
      (fun ρ ⟨_, hqe⟩ _ => ⟨by simp [exprFitsW], by simp [exprWork],
        fun _ hx => by rcases ρ with _ | ⟨_, _⟩; rw [← hx]; exact hqe,
        fun _ hy => by rcases ρ with _ | ⟨_, _⟩; rw [← hy]; exact hqe⟩)
      ((SessOK.liftWk1 hl).conseq
        (fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨h.1.1, h.2⟩)
        (fun _ _ _ h => by simpa only [envTl_cons] using h) (le_max_left _ _))
      ((SessOK.liftWk1 hr).conseq
        (fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨h.1.1, h.2⟩)
        (fun _ _ _ h => by simpa only [envTl_cons] using h) (le_max_right _ _))).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega))

/-- `iter` with an arbitrary (`qFree` or tabled-op) initial expression `e`. -/
theorem SessOK.liftRe_iter_any {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (n : ℕ)
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t)
    {body : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (t :: Γ) t}
    (Inv : Env Γ → ℕ → t.denote → Prop) {Be Bb : ℕ} (hn : Fits w n)
    (he : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 e)
      (fun ρ v => Inv ρ 0 v) Be)
    (hb : ∀ j < n, SessOK w enc A Wd
      (fun ρ' => P (envTl ρ') ∧ Inv (envTl ρ') j (envHd ρ'))
      (liftReC C K Dh encPt encT decT lam I hw0 body)
      (fun ρ' y => Inv (envTl ρ') (j + 1) y) Bb) :
    SessOK w enc A Wd P (liftReC C K Dh encPt encT decT lam I hw0 (.iter n e body))
      (fun ρ y => Inv ρ n y) (Be + n * Bb) := by
  cases hq : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (liftReX C K Dh encPt encT decT lam e) with
  | true =>
    have he' : SessOK w enc A Wd P (.ret (liftReX C K Dh encPt encT decT lam e))
        (fun ρ v => Inv ρ 0 v) Be := by
      simpa only [liftReE, liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 e hq] using he
    rw [liftReC_iter_of_qFree C K Dh encPt encT decT lam I hw0 n e body hq]
    exact SessOK.iter n _ _ Inv hn (fun ρ hp hρ => SessOK.ret_dest he' ρ hp hρ) hb
  | false =>
    have hEq : liftReC C K Dh encPt encT decT lam I hw0 (.iter n e body) =
        .bind (liftReE C K Dh encPt encT decT lam I hw0 e)
          (.iter n (.var .zero) ((liftReC C K Dh encPt encT decT lam I hw0 body).renameM
            (liftRen (fun ⦃_⦄ v => .succ v)))) := by
      simp only [liftReC, liftReE, inlOpsC, liftC, hq, Bool.false_eq_true, ↓reduceIte,
        dropSamplePtC, reSampC]
      congr 1; congr 1; exact liftRe_rename_aux hw0 (liftRen (fun _ v => .succ v)) _ _ _
    rw [hEq]
    exact SessOK.bind he ((SessOK.iter (Be := 0) (Bb := Bb) n (.var .zero) _
      (fun ρ' j v => Inv (envTl ρ') j v) hn
      (fun ρ' h _ => ⟨by simp [exprFitsW], by simp [exprWork], by cases ρ'; exact h.2⟩)
      (fun j hj => (SessOK.liftWk1 (hb j hj)).conseq
        (fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨h.1.1, h.2⟩)
        (fun _ _ _ h => h) le_rfl)).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega))

/-- `foldM` with arbitrary (`qFree` or tabled-op) `l` and `z` expressions. -/
theorem SessOK.liftRe_foldM_any {Γ : List (Ty (atomicSig ℓ Pt))} {a u : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (Kc : ℕ)
    (l : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ (.list a))
    (z : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ u)
    {f : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: u :: Γ) u}
    (ElemOK : Env Γ → a.denote → Prop) (Inv : Env Γ → ℕ → u.denote → Prop)
    {Bl Bz Bf : ℕ} (hK : Fits w Kc)
    (hl : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 l)
      (fun ρ lv => ∀ x ∈ lv.take Kc, ElemOK ρ x) Bl)
    (hz : SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 z)
      (fun ρ zv => Inv ρ 0 zv) Bz)
    (hf : ∀ j < Kc, SessOK w enc A Wd
      (fun ρ' => P (envTl (envTl ρ')) ∧ ElemOK (envTl (envTl ρ')) (envHd ρ') ∧
        Inv (envTl (envTl ρ')) j (envHd (envTl ρ')))
      (liftReC C K Dh encPt encT decT lam I hw0 f)
      (fun ρ' y => Inv (envTl (envTl ρ')) (j + 1) y) Bf) :
    SessOK w enc A Wd P (liftReC C K Dh encPt encT decT lam I hw0 (.foldM Kc l z f))
      (fun ρ y => ∃ m ≤ Kc, Inv ρ m y) (Bl + Bz + Kc * Bf) := by
  by_cases hqz : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (liftReX C K Dh encPt encT decT lam l) = true ∧
      qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
        (liftReX C K Dh encPt encT decT lam z) = true
  · have hl' : SessOK w enc A Wd P (.ret (liftReX C K Dh encPt encT decT lam l))
        (fun ρ lv => ∀ x ∈ lv.take Kc, ElemOK ρ x) Bl := by
      simpa only [liftReE, liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 l hqz.1] using hl
    have hz' : SessOK w enc A Wd P (.ret (liftReX C K Dh encPt encT decT lam z))
        (fun ρ zv => Inv ρ 0 zv) Bz := by
      simpa only [liftReE, liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 z hqz.2] using hz
    rw [liftReC_foldM_of_qFree C K Dh encPt encT decT lam I hw0 Kc l z f hqz.1 hqz.2]
    exact (SessOK.foldM Kc _ _ _ ElemOK Inv hK
      (fun ρ hp hρ => SessOK.ret_dest hl' ρ hp hρ)
      (fun ρ hp hρ => SessOK.ret_dest hz' ρ hp hρ) hf).conseq
      (fun _ h => h) (fun _ _ _ hy => ⟨min Kc _, Nat.min_le_left _ _, hy⟩) le_rfl
  · have hflag : (qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
        (liftReX C K Dh encPt encT decT lam l) &&
        qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
          (liftReX C K Dh encPt encT decT lam z)) = false := by
      cases h1 : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
          (liftReX C K Dh encPt encT decT lam l) <;>
        cases h2 : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
          (liftReX C K Dh encPt encT decT lam z)
      all_goals first | rfl | exact absurd ⟨h1, h2⟩ hqz
    have hEq : liftReC C K Dh encPt encT decT lam I hw0 (.foldM Kc l z f) =
        .bind (liftReE C K Dh encPt encT decT lam I hw0 l)
          (.bind (liftReE C K Dh encPt encT decT lam I hw0 z).wk1
            (.foldM Kc (.var (.succ .zero)) (.var .zero)
              ((liftReC C K Dh encPt encT decT lam I hw0 f).renameM
                (liftRen (liftRen (fun ⦃_⦄ v => .succ (.succ v))))))) := by
      simp only [liftReC, liftReE, inlOpsC, liftC, hflag, Bool.false_eq_true, ↓reduceIte,
        dropSamplePtC, reSampC, Comp.wk1]
      congr 1; congr 1
      · exact liftRe_rename_aux hw0 (fun _ v => .succ v) _ _ _
      · congr 1; exact liftRe_rename_aux hw0 (liftRen (liftRen (fun _ v => .succ (.succ v)))) _ _ _
    rw [hEq]
    have hloop := SessOK.foldM (Bl := 0) (Bz := 0) (Bf := Bf) Kc
      (.var (.succ .zero)) (.var .zero)
      ((liftReC C K Dh encPt encT decT lam I hw0 f).renameM
        (liftRen (liftRen (fun ⦃_⦄ v => .succ (.succ v)))))
      (fun ρ' : Env (u :: .list a :: Γ) => fun x => ElemOK (envTl (envTl ρ')) x)
      (fun ρ' j v => Inv (envTl (envTl ρ')) j v) hK
      (fun ρ' (h : (P (envTl (envTl ρ')) ∧ ∀ x ∈ (envHd (envTl ρ')).take Kc,
          ElemOK (envTl (envTl ρ')) x) ∧ Inv (envTl (envTl ρ')) 0 (envHd ρ')) _ =>
        ⟨by simp [exprFitsW], by simp [exprWork], by rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact h.1.2⟩)
      (fun ρ' h _ => ⟨by simp [exprFitsW], by simp [exprWork], by
        rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact h.2⟩)
      (fun j hj => (lift2Wk2_aux (hf j hj)).conseq
        (fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩; exact ⟨h.1.1.1, h.2.1, h.2.2⟩)
        (fun _ _ _ h => h) le_rfl)
    refine (SessOK.bind hl ((SessOK.bind
      (P := fun ρ' : Env (Ty.list a :: Γ) =>
        P (envTl ρ') ∧ ∀ x ∈ (envHd ρ').take Kc, ElemOK (envTl ρ') x)
      (Qa := fun ρ' zv => Inv (envTl ρ') 0 zv)
      (Qb := fun (ρ' : Env (Ty.list a :: Γ)) y => Inv (envTl ρ') (min Kc (envHd ρ').length) y)
      ((SessOK.wk1 hz).conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
      (hloop.conseq (fun _ h => h) (fun ρ' _ _ hy => by
        rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact hy) le_rfl)).conseq
      (fun _ h => h) (fun _ _ _ hy => ⟨min Kc _, Nat.min_le_left _ _, hy⟩) le_rfl)).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)

end LiftReRules

end Computational.Proofs.WordRAM.Session.LiftReTabledSOK
