/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8LiftReSOK  -- proof-setup: allow-public-import SessOK.liftRe_* and LExprOK appear in exported statements
public import Computational.Proofs.WordRAM.Session.SessKitSOK  -- proof-setup: allow-public-import KitSessTriple appears in exported statements
public import Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase  -- proof-setup: allow-public-import substQueryComp/substQueryRed/compileFsMultiAtomic appear in exported statements

/-!
# SR-10: `SessOK` through the Multi-FS router (`RouterSessOK`)

**Not trusted.** Generic `SessOK` transfer through the state-threading query substitution
`BundlesMultiFsBase.substQueryComp` / `substQueryRed` on `LiftReC.liftReC`:
`SessOK.liftRe_callBinary`, `SubstOK` + `SubstOK.sessOK`, and `kitSessTriple_substQueryRed`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits RAMMacros)
open ReductionDsl (Comp CostedReduction Env Expr GameCodec Iface Ty Var
  atomicFig8Ops atomicSessionOps atomicSig)

namespace Computational.Proofs.WordRAM.Session.RouterSessOK

open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.ExtAssembleC (QueryCode)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl envHd_cons envTl_cons)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LExprOK SessOK.liftRe_ret
  SessOK.liftRe_bind SessOK.liftRe_ite SessOK.liftRe_caseOpt SessOK.liftRe_caseSum
  SessOK.liftRe_iter SessOK.liftRe_foldM)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC)
open Computational.Proofs.WordRAM.Session.SessKitSOK (KitSessTriple envTake2)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (substExpr substQueryComp
  substQueryRed callBinaryComp exprWk1 liftEnvFst liftEnv1 liftEnvFold envId1 envFst2 renId2)

/-! ## 1. Generic substitution layer -/

section SubstLift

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

local notation "FOps" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "SO" => SessOK w enc A Wd
local notation "LRc" => liftReC C K Dh encPt encT decT lam I hw0
local notation "LEx" => LExprOK K decT hw0 enc Wd

/-- `SessOK` through `callBinaryComp m`: the handler `m` on `[a, b]` sees the head pair. -/
theorem SessOK.liftRe_callBinary {Δ : List (Ty (atomicSig ℓ Pt))}
    {a b c : Ty (atomicSig ℓ Pt)} {m : Comp FOps (withAtomicSmp I) [a, b] c}
    {P : Env [a, b] → Prop} {Q : Env [a, b] → c.denote → Prop} {B : ℕ}
    (h : SO P (LRc m) Q B) :
    SO (fun ρ : Env (.prod a b :: Δ) => P (.cons (envHd ρ).1 (.cons (envHd ρ).2 .nil)))
      (LRc (callBinaryComp (Δ := Δ) m))
      (fun ρ y => Q (.cons (envHd ρ).1 (.cons (envHd ρ).2 .nil)) y) B := by
  have h3 := KitLiftRe.SessOK.kitLiftC_renameM (Γ := [a, b]) (Δ := a :: b :: .prod a b :: Δ)
    (P' := fun ρ₂ : Env (a :: b :: .prod a b :: Δ) =>
      ((P (.cons (envHd (envTl (envTl ρ₂))).1 (.cons (envHd (envTl (envTl ρ₂))).2 .nil)) ∧
        envHd (envTl ρ₂) = (envHd (envTl (envTl ρ₂))).2) ∧
        envHd ρ₂ = (envHd (envTl (envTl ρ₂))).1))
    (Q' := fun ρ₂ y =>
      Q (.cons (envHd (envTl (envTl ρ₂))).1 (.cons (envHd (envTl (envTl ρ₂))).2 .nil)) y)
    renId2 h fun ρ₂ hp hρ₂ => by
      rcases ρ₂ with _ | ⟨x, _ | ⟨y, _ | ⟨pr, ρ⟩⟩⟩
      simp only [envHd_cons, envTl_cons] at hp
      obtain ⟨⟨hP, rfl⟩, rfl⟩ := hp
      refine ⟨envTake2 (.cons pr.1 (.cons pr.2 (.cons pr ρ))), hP,
        SessKitSOK.envFitsW_envTake2 _ hρ₂, fun _ v => ?_, fun _ hy => hy⟩
      rcases v with _ | _ | ⟨⟨⟩⟩ <;> rfl
  refine (SessOK.liftRe_bind (Bc := 0) (Bk := 0 + B)
    (Qa := fun (ρ : Env (.prod a b :: Δ)) y => y = (envHd ρ).2)
    (SessOK.liftRe_ret _ rfl (fun _ _ _ => by simp [exprFitsW])
      (fun ρ _ _ => by cases ρ; rfl) (fun _ _ _ => by simp [exprWork]))
    (SessOK.liftRe_bind (Bc := 0) (Bk := B)
      (Qa := fun (ρ : Env (b :: .prod a b :: Δ)) y => y = (envHd (envTl ρ)).1)
      (SessOK.liftRe_ret _ rfl (fun _ _ _ => by simp [exprFitsW])
        (fun ρ _ _ => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; rfl)
        (fun _ _ _ => by simp [exprWork])) h3)).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

variable {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface (atomicSig ℓ Pt) T₁}
  {rStTy : Ty (atomicSig ℓ Pt)}

variable (K decT hw0 enc A Wd) in
/-- Derivation for `liftReC (substQueryComp mapSamp qImpl envMap rExpr c)`: pre/post live on the
substituted environment `Env Δ`; the post is on the `(value, routerState)` pair. -/
inductive SubstOK
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr FOps Δ (I₁.smp.sDom s) → Comp FOps (withAtomicSmp I) Δ (I₁.smp.sTy s))
    (qImpl : (g : I₁.Tag) → Comp FOps (withAtomicSmp I) [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy)) :
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
      (∀ ⦃u⦄, Var Γ u → Expr FOps Δ u) → Expr FOps Δ rStTy →
      (Env Δ → Prop) → Comp FOps I₁ Γ t →
      (Env Δ → (Ty.prod t rStTy).denote → Prop) → ℕ → Prop
  | ret {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      {envMap : ∀ ⦃u⦄, Var Γ u → Expr FOps Δ u} {rExpr : Expr FOps Δ rStTy}
      {P : Env Δ → Prop} {Q : Env Δ → (Ty.prod t rStTy).denote → Prop} {B : ℕ}
      {e : Expr FOps Γ t} :
      LEx P (.pair (substExpr envMap e) rExpr) Q B →
      SubstOK mapSamp qImpl envMap rExpr P (.ret e) Q B
  | bind {Γ Δ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
      {envMap : ∀ ⦃u⦄, Var Γ u → Expr FOps Δ u} {rExpr : Expr FOps Δ rStTy}
      {P : Env Δ → Prop} {Qb : Env Δ → (Ty.prod b rStTy).denote → Prop} {Bc Bk : ℕ}
      {c : Comp FOps I₁ Γ a} {k : Comp FOps I₁ (a :: Γ) b}
      (Qa : Env Δ → (Ty.prod a rStTy).denote → Prop) :
      SubstOK mapSamp qImpl envMap rExpr P c Qa Bc →
      SubstOK mapSamp qImpl (liftEnvFst envMap) (.snd (.var .zero))
        (fun ρ' : Env (.prod a rStTy :: Δ) => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) k
        (fun ρ' y => Qb (envTl ρ') y) Bk →
      SubstOK mapSamp qImpl envMap rExpr P (.bind c k) Qb (Bc + Bk)
  | ite {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      {envMap : ∀ ⦃u⦄, Var Γ u → Expr FOps Δ u} {rExpr : Expr FOps Δ rStTy}
      {P : Env Δ → Prop} {Q : Env Δ → (Ty.prod t rStTy).denote → Prop} {Bb Bbody : ℕ}
      {b : Expr FOps Γ .bool} {c d : Comp FOps I₁ Γ t} :
      LEx P (substExpr envMap b) (fun _ _ => True) Bb →
      SubstOK mapSamp qImpl envMap rExpr
        (fun ρ => P ρ ∧ (substExpr envMap b).eval ρ = true) c Q Bbody →
      SubstOK mapSamp qImpl envMap rExpr
        (fun ρ => P ρ ∧ (substExpr envMap b).eval ρ = false) d Q Bbody →
      SubstOK mapSamp qImpl envMap rExpr P (.ite b c d) Q (Bb + Bbody)
  | caseOpt {Γ Δ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
      {envMap : ∀ ⦃u⦄, Var Γ u → Expr FOps Δ u} {rExpr : Expr FOps Δ rStTy}
      {P : Env Δ → Prop} {Q : Env Δ → (Ty.prod t rStTy).denote → Prop} {Be Bbody : ℕ}
      {e : Expr FOps Γ (.opt a)} {n : Comp FOps I₁ Γ t} {s : Comp FOps I₁ (a :: Γ) t}
      (Qa : Env Δ → a.denote → Prop) :
      LEx P (substExpr envMap e) (fun ρ v => ∀ x, v = some x → Qa ρ x) Be →
      SubstOK mapSamp qImpl envMap rExpr
        (fun ρ => P ρ ∧ (substExpr envMap e).eval ρ = none) n Q Bbody →
      SubstOK mapSamp qImpl (liftEnv1 envMap) (exprWk1 rExpr)
        (fun ρ' : Env (a :: Δ) => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) s
        (fun ρ' y => Q (envTl ρ') y) Bbody →
      SubstOK mapSamp qImpl envMap rExpr P (.caseOpt e n s) Q (Be + Bbody)
  | caseSum {Γ Δ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
      {envMap : ∀ ⦃u⦄, Var Γ u → Expr FOps Δ u} {rExpr : Expr FOps Δ rStTy}
      {P : Env Δ → Prop} {Q : Env Δ → (Ty.prod t rStTy).denote → Prop} {Be Bbody : ℕ}
      {e : Expr FOps Γ (.sum a b)} {l : Comp FOps I₁ (a :: Γ) t} {r : Comp FOps I₁ (b :: Γ) t}
      (Qa : Env Δ → a.denote → Prop) (Qb : Env Δ → b.denote → Prop) :
      LEx P (substExpr envMap e)
        (fun ρ v => (∀ x, v = .inl x → Qa ρ x) ∧ (∀ y, v = .inr y → Qb ρ y)) Be →
      SubstOK mapSamp qImpl (liftEnv1 envMap) (exprWk1 rExpr)
        (fun ρ' : Env (a :: Δ) => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) l
        (fun ρ' y => Q (envTl ρ') y) Bbody →
      SubstOK mapSamp qImpl (liftEnv1 envMap) (exprWk1 rExpr)
        (fun ρ' : Env (b :: Δ) => P (envTl ρ') ∧ Qb (envTl ρ') (envHd ρ')) r
        (fun ρ' y => Q (envTl ρ') y) Bbody →
      SubstOK mapSamp qImpl envMap rExpr P (.caseSum e l r) Q (Be + Bbody)
  | sample {Γ Δ : List (Ty (atomicSig ℓ Pt))}
      {envMap : ∀ ⦃u⦄, Var Γ u → Expr FOps Δ u} {rExpr : Expr FOps Δ rStTy}
      {P : Env Δ → Prop} (s : I₁.smp.Samp)
      {Q : Env Δ → (Ty.prod (I₁.smp.sTy s) rStTy).denote → Prop} {Bs Br : ℕ}
      {e : Expr FOps Γ (I₁.smp.sDom s)} (Qs : Env Δ → (I₁.smp.sTy s).denote → Prop) :
      SO P (LRc (mapSamp s (substExpr envMap e))) Qs Bs →
      LEx (fun ρ' : Env (I₁.smp.sTy s :: Δ) => P (envTl ρ') ∧ Qs (envTl ρ') (envHd ρ'))
        (.pair (.var .zero) (exprWk1 rExpr)) (fun ρ' y => Q (envTl ρ') y) Br →
      SubstOK mapSamp qImpl envMap rExpr P (.sample s e) Q (Bs + Br)
  | query {Γ Δ : List (Ty (atomicSig ℓ Pt))}
      {envMap : ∀ ⦃u⦄, Var Γ u → Expr FOps Δ u} {rExpr : Expr FOps Δ rStTy}
      {P : Env Δ → Prop} (g : I₁.Tag)
      {Q : Env Δ → (Ty.prod (I₁.cod g) rStTy).denote → Prop} {Be Bq : ℕ}
      {e : Expr FOps Γ (I₁.dom g)}
      (QPre : (I₁.dom g).denote → rStTy.denote → Prop)
      (QPost : (I₁.dom g).denote → rStTy.denote → (Ty.prod (I₁.cod g) rStTy).denote → Prop) :
      LEx P (.pair (substExpr envMap e) rExpr) (fun _ v => QPre v.1 v.2) Be →
      SO (fun ρ : Env [I₁.dom g, rStTy] => QPre (envHd ρ) (envHd (envTl ρ)))
        (LRc (qImpl g)) (fun ρ y => QPost (envHd ρ) (envHd (envTl ρ)) y) Bq →
      (∀ ρ y, P ρ → QPost ((substExpr envMap e).eval ρ) (rExpr.eval ρ) y → Q ρ y) →
      SubstOK mapSamp qImpl envMap rExpr P (.query g e) Q (Be + Bq)
  | iter {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      {envMap : ∀ ⦃u⦄, Var Γ u → Expr FOps Δ u} {rExpr : Expr FOps Δ rStTy}
      {P : Env Δ → Prop} (n : ℕ) {e : Expr FOps Γ t} {body : Comp FOps I₁ (t :: Γ) t}
      (Inv : Env Δ → ℕ → (Ty.prod t rStTy).denote → Prop) {Be Bb : ℕ} :
      Fits w n →
      LEx P (.pair (substExpr envMap e) rExpr) (fun ρ v => Inv ρ 0 v) Be →
      (∀ j < n, SubstOK mapSamp qImpl (liftEnvFst envMap) (.snd (.var .zero))
        (fun ρ' : Env (.prod t rStTy :: Δ) => P (envTl ρ') ∧ Inv (envTl ρ') j (envHd ρ')) body
        (fun ρ' y => Inv (envTl ρ') (j + 1) y) Bb) →
      SubstOK mapSamp qImpl envMap rExpr P (.iter n e body) (fun ρ y => Inv ρ n y) (Be + n * Bb)
  | foldM {Γ Δ : List (Ty (atomicSig ℓ Pt))} {a u : Ty (atomicSig ℓ Pt)}
      {envMap : ∀ ⦃u⦄, Var Γ u → Expr FOps Δ u} {rExpr : Expr FOps Δ rStTy}
      {P : Env Δ → Prop} (Kc : ℕ) {l : Expr FOps Γ (.list a)} {z : Expr FOps Γ u}
      {f : Comp FOps I₁ (a :: u :: Γ) u}
      (ElemOK : Env Δ → a.denote → Prop) (Inv : Env Δ → ℕ → (Ty.prod u rStTy).denote → Prop)
      {Bl Bz Bf : ℕ} :
      Fits w Kc →
      LEx P (substExpr envMap l) (fun ρ (v : List a.denote) => ∀ x ∈ v.take Kc, ElemOK ρ x) Bl →
      LEx P (.pair (substExpr envMap z) rExpr) (fun ρ v => Inv ρ 0 v) Bz →
      (∀ j < Kc, SubstOK mapSamp qImpl (liftEnvFold envMap) (.snd (.var (.succ .zero)))
        (fun ρ' : Env (a :: .prod u rStTy :: Δ) => P (envTl (envTl ρ')) ∧
          ElemOK (envTl (envTl ρ')) (envHd ρ') ∧ Inv (envTl (envTl ρ')) j (envHd (envTl ρ')))
        f (fun ρ' y => Inv (envTl (envTl ρ')) (j + 1) y) Bf) →
      SubstOK mapSamp qImpl envMap rExpr P (.foldM Kc l z f)
        (fun ρ y => Inv ρ (min Kc ((substExpr envMap l).eval ρ).length) y) (Bl + Bz + Kc * Bf)
  | direct {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      {envMap : ∀ ⦃u⦄, Var Γ u → Expr FOps Δ u} {rExpr : Expr FOps Δ rStTy}
      {P : Env Δ → Prop} {Q : Env Δ → (Ty.prod t rStTy).denote → Prop} {B : ℕ}
      {c : Comp FOps I₁ Γ t} :
      SO P (LRc (substQueryComp mapSamp qImpl envMap rExpr c)) Q B →
      SubstOK mapSamp qImpl envMap rExpr P c Q B
  | conseq {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      {envMap : ∀ ⦃u⦄, Var Γ u → Expr FOps Δ u} {rExpr : Expr FOps Δ rStTy}
      {P P' : Env Δ → Prop} {Q Q' : Env Δ → (Ty.prod t rStTy).denote → Prop} {B B' : ℕ}
      {c : Comp FOps I₁ Γ t} :
      SubstOK mapSamp qImpl envMap rExpr P c Q B → (∀ ρ, P' ρ → P ρ) →
      (∀ ρ y, P' ρ → Q ρ y → Q' ρ y) → B ≤ B' →
      SubstOK mapSamp qImpl envMap rExpr P' c Q' B'

/-- **Soundness** of `SubstOK`. -/
theorem SubstOK.sessOK
    {mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr FOps Δ (I₁.smp.sDom s) → Comp FOps (withAtomicSmp I) Δ (I₁.smp.sTy s)}
    {qImpl : (g : I₁.Tag) → Comp FOps (withAtomicSmp I) [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy)}
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr FOps Δ u} {rExpr : Expr FOps Δ rStTy}
    {P : Env Δ → Prop} {c : Comp FOps I₁ Γ t}
    {Q : Env Δ → (Ty.prod t rStTy).denote → Prop} {B : ℕ}
    (h : SubstOK K decT hw0 enc A Wd mapSamp qImpl envMap rExpr P c Q B) :
    SO P (LRc (substQueryComp mapSamp qImpl envMap rExpr c)) Q B := by
  induction h with
  | ret he =>
    exact SessOK.liftRe_ret _ he.1 (fun ρ hp hρ => (he.2 ρ hp hρ).1)
      (fun ρ hp hρ => (he.2 ρ hp hρ).2.2) (fun ρ hp hρ => (he.2 ρ hp hρ).2.1)
  | bind _ _ _ ihc ihk => exact SessOK.liftRe_bind ihc ihk
  | ite hb _ _ ihc ihd =>
    exact SessOK.liftRe_ite _ hb.1
      (fun ρ hp hρ => ⟨(hb.2 ρ hp hρ).1, (hb.2 ρ hp hρ).2.1⟩) ihc ihd
  | caseOpt Qa he _ _ ihn ihs =>
    exact SessOK.liftRe_caseOpt (Qa := Qa) _ he.1
      (fun ρ hp hρ => ⟨(he.2 ρ hp hρ).1, (he.2 ρ hp hρ).2.1, (he.2 ρ hp hρ).2.2⟩) ihn ihs
  | caseSum Qa Qb he _ _ ihl ihr =>
    exact SessOK.liftRe_caseSum (Qa := Qa) (Qb := Qb) _ he.1
      (fun ρ hp hρ => ⟨(he.2 ρ hp hρ).1, (he.2 ρ hp hρ).2.1, (he.2 ρ hp hρ).2.2⟩) ihl ihr
  | sample _ _ hs hr =>
    exact SessOK.liftRe_bind hs
      (SessOK.liftRe_ret _ hr.1 (fun ρ hp hρ => (hr.2 ρ hp hρ).1)
        (fun ρ hp hρ => (hr.2 ρ hp hρ).2.2) (fun ρ hp hρ => (hr.2 ρ hp hρ).2.1))
  | @query _ Δ envMap rExpr P _ _ _ _ e QPre QPost he hcall hpost =>
    refine SessOK.liftRe_bind
      (Qa := fun ρ v => v = (Expr.pair (substExpr envMap e) rExpr).eval ρ ∧ QPre v.1 v.2)
      (SessOK.liftRe_ret _ he.1 (fun ρ hp hρ => (he.2 ρ hp hρ).1)
        (fun ρ hp hρ => ⟨rfl, (he.2 ρ hp hρ).2.2⟩) (fun ρ hp hρ => (he.2 ρ hp hρ).2.1)) ?_
    refine (SessOK.liftRe_callBinary (Δ := Δ) hcall).conseq
      (by rintro ρ' ⟨_, _, h⟩; simpa only [envHd_cons, envTl_cons] using h)
      (by rintro ρ' y ⟨hp, hv, _⟩ hy; simp only [envHd_cons, envTl_cons] at hy; rw [hv] at hy
          exact hpost _ _ hp hy) le_rfl
  | iter n Inv hn he _ ih =>
    exact SessOK.liftRe_iter n _ Inv hn he.1 (fun ρ hp hρ => he.2 ρ hp hρ) ih
  | foldM Kc ElemOK Inv hK hl hz _ ihf =>
    exact SessOK.liftRe_foldM Kc _ _ ElemOK Inv hK hl.1 hz.1 (fun ρ hp hρ => hl.2 ρ hp hρ)
      (fun ρ hp hρ => hz.2 ρ hp hρ) ihf
  | direct h => exact h
  | conseq _ hP hQ hB ih => exact ih.conseq hP hQ hB

end SubstLift

/-! ## 2. `KitSessTriple` for `substQueryRed` -/

section Triple

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

local notation "FOps" => atomicFig8Ops ℓ Pt C Dh encPt encT lam

/-- **`KitSessTriple` for `substQueryRed`** from `SessOK` of the three substituted phase bodies;
the trailing re-association / projection `ret`s cost `0`. -/
theorem kitSessTriple_substQueryRed {hw64 : 64 ≤ w} {hw192 : w ≤ 192}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega)))}
    {hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (by omega))) Ans}
    {qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface (atomicSig ℓ Pt) T₁}
    {rStTy : Ty (atomicSig ℓ Pt)}
    (rInit : Expr FOps [.unit] rStTy)
    (mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr FOps Δ (I₁.smp.sDom s) → Comp FOps (withAtomicSmp I) Δ (I₁.smp.sTy s))
    (qImpl : (g : I₁.Tag) → Comp FOps (withAtomicSmp I) [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy))
    (R : CostedReduction FOps I₁ G Cd .unit .unit .bool .bool)
    (Reach : ℕ → (Ty.prod R.σ rStTy).denote → Prop) (Q_in : κ → Prop)
    (OutP : κ → Cd.R.denote → Prop) (qFuel xI xS xF : ℕ)
    (hReach : ∀ k s, k ≤ qFuel → Reach k s → ValFitsW w (aEnc ℓ Pt) (.prod R.σ rStTy) s)
    (hInit : SessOK w (aEnc ℓ Pt) Ans (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W
      (fun _ => True)
      (liftReC C K Dh encPt encT decT lam I (by omega)
        (substQueryComp mapSamp qImpl envId1 rInit R.init))
      (fun _ v => Reach qFuel (v.1.2, v.2)) xI)
    (hHandle : ∀ k < qFuel, ∀ t, Q_in t →
      SessOK w (aEnc ℓ Pt) Ans (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W
        (fun ρ => Reach (k + 1) (envHd ρ) ∧ envHd (envTl ρ) = Cd.qenc t)
        (liftReC C K Dh encPt encT decT lam I (by omega)
          (substQueryComp mapSamp qImpl envFst2 (.snd (.var .zero)) R.handle))
        (fun _ v => Reach k (v.1.2, v.2) ∧ OutP t v.1.1) xS)
    (hFin : ∀ k ≤ qFuel,
      SessOK w (aEnc ℓ Pt) Ans (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W
        (fun ρ => Reach k (envHd ρ))
        (liftReC C K Dh encPt encT decT lam I (by omega)
          (substQueryComp mapSamp qImpl envFst2 (.snd (.var .zero)) R.finish))
        (fun _ _ => True) xF) :
    KitSessTriple hw64 hw192 hfin qc (substQueryRed rInit mapSamp qImpl R) Reach Q_in OutP
      qFuel xI xS xF where
  reachVal := hReach
  init := (SessOK.liftRe_bind (Bk := 0) hInit
    (SessOK.liftRe_ret _ rfl (fun _ _ _ => by simp [exprFitsW])
      (fun ρ hp _ => by cases ρ; exact hp.2) (fun _ _ _ => by simp [exprWork]))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)
  handle k hk t ht := (SessOK.liftRe_bind (Bk := 0) (hHandle k hk t ht)
    (SessOK.liftRe_ret _ rfl (fun _ _ _ => by simp [exprFitsW])
      (fun ρ hp _ => by cases ρ; exact hp.2) (fun _ _ _ => by simp [exprWork]))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)
  fin k hk := (SessOK.liftRe_bind (Bk := 0) (hFin k hk)
    (SessOK.liftRe_ret _ rfl (fun _ _ _ => by simp [exprFitsW])
      (fun _ _ _ => trivial) (fun _ _ _ => by simp [exprWork]))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

end Triple

end Computational.Proofs.WordRAM.Session.RouterSessOK
