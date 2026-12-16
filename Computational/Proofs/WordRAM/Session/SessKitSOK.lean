/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.KitLiftRe  -- proof-setup: allow-public-import kitLiftC / kitLiftE appear in exported theorems
public import Computational.Proofs.ReductionDsl.PureAuxMacroLift  -- proof-setup: allow-public-import PureAuxBundle, PureAuxAdapters, compilePureAuxComp and compilePureAuxRed appear in exported theorems
public import Computational.Proofs.WordRAM.Session.Fig8AstOps  -- proof-setup: allow-public-import sessDynKit and sessCompFuelPoly appear in exported theorems

/-!
# Shared Session `SessOK` Kits (`SessKitSOK`)

**Not trusted.** Generic `SessOK` layer for lifted `atomicFig8Ops` reductions (`kitLiftC c`):
environment helpers, weakening transfers (`wkTop2`/`wkTop3`/`callMacroAux`), `KitMacroCert`,
`compilePureAuxRed` layer lemmas, and `KitSessTriple`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMMacros)
open ReductionDsl (Comp CostedReduction Env Expr GameCodec Iface Ops Sig Ty atomicFig8Ops
  atomicSessionOps atomicSig fig8SmCodec fig8SmCodecDF)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.MacroLift (auxVar callMacroAux dummyRed guardRed
  guardRed_pos mapCtx mapTy)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxAdapters PureAuxBundle callAdaptR
  compilePureAuxComp compilePureAuxRed)
namespace Computational.Proofs.WordRAM.Session.SessKitSOK

open Compile.DynSites (SiteD)
open Compile.ExtAssembleC (QueryCode)
open Compile.Fits (envFitsW_get)
open Compile.GsuppFiniteA (GsuppFiniteAll)
open Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW)
open Compile.ReSamp (reSampI)
open Native.PqLay (aEnc)
open Session.Fig8AstOps (sessDynKit)
open Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Session.Fig8LiftSOK (SessOK envHd envTl)
open Session.KitLiftRe (kitLiftC kitLiftE)

/-- Transparent abbreviation for the resampled session base interface. -/
abbrev KitReI (ℓ w : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} (W : OracleSpec ιW) (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w) :=
  reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)

/-! ## §0. Environment & Bind Helpers -/

section EnvBind

variable {S : Sig}

@[expose] def envTake2 {a b : Ty S} {Γ : List (Ty S)} (ρ : Env (a :: b :: Γ)) : Env [a, b] :=
  .cons (envHd ρ) (.cons (envHd (envTl ρ)) .nil)

@[expose] def envTake3 {a b d : Ty S} {Γ : List (Ty S)} (ρ : Env (a :: b :: d :: Γ)) :
    Env [a, b, d] :=
  .cons (envHd ρ) (.cons (envHd (envTl ρ)) (.cons (envHd (envTl (envTl ρ))) .nil))

theorem env_cons_hd_tl {a : Ty S} {Γ : List (Ty S)} (ρ : Env (a :: Γ)) :
    Env.cons (envHd ρ) (envTl ρ) = ρ := by
  cases ρ; rfl

theorem envFitsW_envTake2 {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {a b : Ty S} {Γ : List (Ty S)} (ρ : Env (a :: b :: Γ)) (h : EnvFitsW w enc ρ) :
    EnvFitsW w enc (envTake2 ρ) := by
  rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨h.1, h.2.1, trivial⟩

theorem envFitsW_envTake3 {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool}
    {a b d : Ty S} {Γ : List (Ty S)} (ρ : Env (a :: b :: d :: Γ)) (h : EnvFitsW w enc ρ) :
    EnvFitsW w enc (envTake3 ρ) := by
  rcases ρ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact ⟨h.1, h.2.1, h.2.2.1, trivial⟩

theorem SessOK.bindInv {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {W : SiteD O I}
    {Γ : List (Ty S)} {a b : Ty S} {P : Env Γ → Prop} {P₁ : Env (a :: Γ) → Prop}
    {c : Comp O I Γ a} {k : Comp O I (a :: Γ) b} {Qb : Env Γ → b.denote → Prop} {B₁ B₂ : ℕ}
    (hc : SessOK w enc A W P c (fun ρ y => P₁ (.cons y ρ)) B₁)
    (hk : SessOK w enc A W P₁ k (fun ρ' y => Qb (envTl ρ') y) B₂) :
    SessOK w enc A W P (.bind c k) Qb (B₁ + B₂) :=
  SessOK.bind (Qb := Qb) hc
    (hk.conseq (fun _ ⟨_, h2⟩ => by beta_reduce at h2; rwa [env_cons_hd_tl] at h2)
      (fun _ _ _ h => h) le_rfl)

end EnvBind

/-! ## §1–§4. Weakening Transfers, `KitMacroCert`, `compilePureAuxRed`, & `KitSessTriple` -/

section KitContext

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}

local notation "af8Ops" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "asOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "kReI" => KitReI ℓ w Pt W C K Dh encPt encT decT lam I
local notation "kLiftC" => kitLiftC C K Dh encPt encT decT lam I
local notation "kLiftE" => kitLiftE C K Dh encPt encT decT lam I

/-- Per-macro certificate for `M : PureAuxBundle … (atomicFig8Ops …) … auxT`. -/
structure KitMacroCert {S₁ : Sig} {O₁ : Ops S₁} {I₁ : Iface S₁ (unifSpec + W)}
    {auxT : Ty (atomicSig ℓ Pt)}
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ af8Ops I₁ (withAtomicSmp I) auxT)
    (K' : MlKem) (decT' : PublicKey → Option Pt) (hw0 : 0 < w)
    (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
    (A : AnsPred (KitReI ℓ w Pt W C K' Dh encPt encT decT' lam I hw0))
    (Wd : SiteD (atomicSessionOps ℓ Pt C K' Dh encPt encT decT' lam)
      (KitReI ℓ w Pt W C K' Dh encPt encT decT' lam I hw0))
    (opW : (o : (af8Ops).Op) → ((af8Ops).dom o).denote → ℕ)
    (OpPre : (o : O₁.Op) → (mapTy M.fSort (O₁.dom o)).denote → auxT.denote → Prop)
    (OpPost : (o : O₁.Op) → (mapTy M.fSort (O₁.dom o)).denote → auxT.denote →
      (mapTy M.fSort (O₁.cod o)).denote → Prop)
    (SPre : (s : I₁.smp.Samp) → (mapTy M.fSort (I₁.smp.sDom s)).denote → auxT.denote → Prop)
    (SPost : (s : I₁.smp.Samp) → (mapTy M.fSort (I₁.smp.sDom s)).denote → auxT.denote →
      (mapTy M.fSort (I₁.smp.sTy s)).denote → Prop)
    (QPre : (g : I₁.Tag) → (mapTy M.fSort (I₁.dom g)).denote → auxT.denote → Prop)
    (QPost : (g : I₁.Tag) → (mapTy M.fSort (I₁.dom g)).denote → auxT.denote →
      (mapTy M.fSort (I₁.cod g)).denote → Prop)
    (opB : O₁.Op → ℕ) (sB : I₁.smp.Samp → ℕ) (qB : I₁.Tag → ℕ) : Prop where
  op : ∀ o x a, OpPre o x a → ValFitsW w enc _ x → ValFitsW w enc auxT a →
    exprFitsW w enc (M.opMacro o) (.cons x (.cons a .nil)) ∧
    OpPost o x a ((M.opMacro o).eval (.cons x (.cons a .nil))) ∧
    exprWork opW (M.opMacro o) (.cons x (.cons a .nil)) ≤ opB o
  samp : ∀ s, SessOK w enc A Wd (fun ρ => SPre s (envHd ρ) (envHd (envTl ρ)))
    (kitLiftC C K' Dh encPt encT decT' lam I hw0 (M.sampMacro s))
    (fun ρ y => SPost s (envHd ρ) (envHd (envTl ρ)) y) (sB s)
  query : ∀ g, SessOK w enc A Wd (fun ρ => QPre g (envHd ρ) (envHd (envTl ρ)))
    (kitLiftC C K' Dh encPt encT decT' lam I hw0 (M.queryMacro g))
    (fun ρ y => QPost g (envHd ρ) (envHd (envTl ρ)) y) (qB g)

section WithEnv

variable {hw0 : 0 < w} {enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool}
  {A : AnsPred (KitReI ℓ w Pt W C K Dh encPt encT decT lam I hw0)}
  {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
    (KitReI ℓ w Pt W C K Dh encPt encT decT lam I hw0)}

theorem SessOK.kitLiftC_wkTop2 {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    {c : Comp af8Ops (withAtomicSmp I) [a, b] t}
    {P : Env [a, b] → Prop} {Q : Env [a, b] → t.denote → Prop} {B : ℕ}
    (h : SessOK w enc A Wd P (kLiftC hw0 c) Q B) :
    SessOK w enc A Wd (fun ρ : Env (a :: b :: Γ) => P (envTake2 ρ))
      (kLiftC hw0 (Comp.wkTop2 (Γ := Γ) c)) (fun ρ y => Q (envTake2 ρ) y) B :=
  KitLiftRe.SessOK.kitLiftC_renameM _ h fun ρ' hp hρ' =>
    ⟨envTake2 ρ', hp, envFitsW_envTake2 ρ' hρ', by
      rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩; intro _ v; rcases v with _ | _ | ⟨⟨⟩⟩ <;> rfl,
      fun _ hy => hy⟩

theorem SessOK.kitLiftC_wkTop3 {Γ : List (Ty (atomicSig ℓ Pt))} {a b d t : Ty (atomicSig ℓ Pt)}
    {c : Comp af8Ops (withAtomicSmp I) [a, b, d] t}
    {P : Env [a, b, d] → Prop} {Q : Env [a, b, d] → t.denote → Prop} {B : ℕ}
    (h : SessOK w enc A Wd P (kLiftC hw0 c) Q B) :
    SessOK w enc A Wd (fun ρ : Env (a :: b :: d :: Γ) => P (envTake3 ρ))
      (kLiftC hw0 (Comp.wkTop3 (Γ := Γ) c)) (fun ρ y => Q (envTake3 ρ) y) B :=
  KitLiftRe.SessOK.kitLiftC_renameM _ h fun ρ' hp hρ' =>
    ⟨envTake3 ρ', hp, envFitsW_envTake3 ρ' hρ', by
      rcases ρ' with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩
      intro _ v; rcases v with _ | _ | _ | ⟨⟨⟩⟩ <;> rfl, fun _ hy => hy⟩

theorem SessOK.kitLiftC_callMacroAux {S₁ : Sig} (f : S₁.Base → Ty (atomicSig ℓ Pt))
    (auxT : Ty (atomicSig ℓ Pt)) (Γ₁ : List (Ty S₁)) {a b : Ty (atomicSig ℓ Pt)}
    {c : Comp af8Ops (withAtomicSmp I) [a, auxT] b}
    {P : Env [a, auxT] → Prop} {Q : Env [a, auxT] → b.denote → Prop} {B : ℕ}
    (h : SessOK w enc A Wd P (kLiftC hw0 c) Q B) :
    SessOK w enc A Wd
      (fun ρ : Env (a :: mapCtx f auxT Γ₁) =>
        P (.cons (envHd ρ) (.cons ((envTl ρ).get (auxVar f auxT Γ₁)) .nil)))
      (kLiftC hw0 (callMacroAux f auxT Γ₁ c))
      (fun ρ y => Q (.cons (envHd ρ) (.cons ((envTl ρ).get (auxVar f auxT Γ₁)) .nil)) y) B :=
  KitLiftRe.SessOK.kitLiftC_renameM _ h fun ρ' hp hρ' => by
    rcases ρ' with _ | ⟨_, ρ⟩
    exact ⟨_, hp, ⟨hρ'.1, envFitsW_get w enc ρ _ hρ'.2, trivial⟩,
      fun _ v => by rcases v with _ | _ | ⟨⟨⟩⟩ <;> rfl, fun _ hy => hy⟩

section MacroCallSites

variable {S₁ : Sig} {O₁ : Ops S₁} {I₁ : Iface S₁ (unifSpec + W)} {auxT : Ty (atomicSig ℓ Pt)}
  {M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁
    (withAtomicSmp I) auxT}
  {opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
    ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o).denote → ℕ}
  {OpPre : (o : O₁.Op) → (mapTy M.fSort (O₁.dom o)).denote → auxT.denote → Prop}
  {OpPost : (o : O₁.Op) → (mapTy M.fSort (O₁.dom o)).denote → auxT.denote →
    (mapTy M.fSort (O₁.cod o)).denote → Prop}
  {SPre : (s : I₁.smp.Samp) → (mapTy M.fSort (I₁.smp.sDom s)).denote → auxT.denote → Prop}
  {SPost : (s : I₁.smp.Samp) → (mapTy M.fSort (I₁.smp.sDom s)).denote → auxT.denote →
    (mapTy M.fSort (I₁.smp.sTy s)).denote → Prop}
  {QPre : (g : I₁.Tag) → (mapTy M.fSort (I₁.dom g)).denote → auxT.denote → Prop}
  {QPost : (g : I₁.Tag) → (mapTy M.fSort (I₁.dom g)).denote → auxT.denote →
    (mapTy M.fSort (I₁.cod g)).denote → Prop}
  {opB : O₁.Op → ℕ} {sB : I₁.smp.Samp → ℕ} {qB : I₁.Tag → ℕ}

theorem KitMacroCert.samp_call
    (hM : KitMacroCert M K decT hw0 enc A Wd opW OpPre OpPost SPre SPost QPre QPost opB sB qB)
    (s : I₁.smp.Samp) (Γ₁ : List (Ty S₁)) :
    SessOK w enc A Wd
      (fun ρ : Env (mapTy M.fSort (I₁.smp.sDom s) :: mapCtx M.fSort auxT Γ₁) =>
        SPre s (envHd ρ) ((envTl ρ).get (auxVar M.fSort auxT Γ₁)))
      (kLiftC hw0 (callMacroAux M.fSort auxT Γ₁ (M.sampMacro s)))
      (fun ρ y => SPost s (envHd ρ) ((envTl ρ).get (auxVar M.fSort auxT Γ₁)) y) (sB s) :=
  SessOK.kitLiftC_callMacroAux M.fSort auxT Γ₁ (hM.samp s)

theorem KitMacroCert.query_call
    (hM : KitMacroCert M K decT hw0 enc A Wd opW OpPre OpPost SPre SPost QPre QPost opB sB qB)
    (g : I₁.Tag) (Γ₁ : List (Ty S₁)) :
    SessOK w enc A Wd
      (fun ρ : Env (mapTy M.fSort (I₁.dom g) :: mapCtx M.fSort auxT Γ₁) =>
        QPre g (envHd ρ) ((envTl ρ).get (auxVar M.fSort auxT Γ₁)))
      (kLiftC hw0 (callMacroAux M.fSort auxT Γ₁ (M.queryMacro g)))
      (fun ρ y => QPost g (envHd ρ) ((envTl ρ).get (auxVar M.fSort auxT Γ₁)) y) (qB g) :=
  SessOK.kitLiftC_callMacroAux M.fSort auxT Γ₁ (hM.query g)

end MacroCallSites

section CompilePureAuxRedLayer

variable {S₁ : Sig} {O₁ : Ops S₁} {I₁ : Iface S₁ (unifSpec + W)} {auxT : Ty (atomicSig ℓ Pt)}
  {κ : Type} {G : OracleSpec κ} {C₁ : GameCodec S₁ G} {C₂ : GameCodec (atomicSig ℓ Pt) G}
  {rIn₁ aIn₁ aOut₁ out₁ : Ty S₁} {rIn₂ aIn₂ aOut₂ out₂ : Ty (atomicSig ℓ Pt)}
  (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ (atomicFig8Ops ℓ Pt C Dh encPt encT lam) I₁
    (withAtomicSmp I) auxT)
  (Ad : PureAuxAdapters M.fSort (atomicFig8Ops ℓ Pt C Dh encPt encT lam) C₁ C₂ auxT
    rIn₁ aIn₁ aOut₁ out₁ rIn₂ aIn₂ aOut₂ out₂)
  (R : CostedReduction O₁ I₁ G C₁ rIn₁ aIn₁ aOut₁ out₁)

theorem kitSOK_compilePureAuxRed_handle
    {Pin : Env [(compilePureAuxRed M Ad R).σ, C₂.Q] → Prop}
    {Qout : Env [(compilePureAuxRed M Ad R).σ, C₂.Q] →
      (Ty.prod C₂.R (compilePureAuxRed M Ad R).σ).denote → Prop}
    {P₁ : Env [auxT, (compilePureAuxRed M Ad R).σ, C₂.Q] → Prop}
    {P₂ : Env [mapTy M.fSort C₁.Q, auxT, (compilePureAuxRed M Ad R).σ, C₂.Q] → Prop}
    {P₃ : Env [mapTy M.fSort R.σ, mapTy M.fSort C₁.Q, auxT,
      (compilePureAuxRed M Ad R).σ, C₂.Q] → Prop}
    {Pc : Env [mapTy M.fSort R.σ, mapTy M.fSort C₁.Q, auxT] → Prop}
    {Qc : Env [mapTy M.fSort R.σ, mapTy M.fSort C₁.Q, auxT] →
      (mapTy M.fSort (Ty.prod C₁.R R.σ)).denote → Prop} {B₁ B₂ B₃ Bc B₄ : ℕ}
    (h₁ : SessOK w enc A Wd Pin (kLiftE hw0 (.snd (.var .zero))) (fun ρ y => P₁ (.cons y ρ)) B₁)
    (h₂ : SessOK w enc A Wd P₁
      (kLiftE hw0 (.letE (.var (.succ (.succ .zero))) (Expr.wkTop1 Ad.adaptQ)))
      (fun ρ y => P₂ (.cons y ρ)) B₂)
    (h₃ : SessOK w enc A Wd P₂ (kLiftE hw0 (.fst (.var (.succ (.succ .zero)))))
      (fun ρ y => P₃ (.cons y ρ)) B₃)
    (hcore : SessOK w enc A Wd Pc (kLiftC hw0 (compilePureAuxComp M R.handle)) Qc Bc)
    (hPc : ∀ ρ, P₃ ρ → Pc (envTake3 ρ))
    (h₄ : SessOK w enc A Wd (fun ρ => P₃ (envTl ρ) ∧ Qc (envTake3 (envTl ρ)) (envHd ρ))
      (kLiftE hw0 (.pair (.letE (.fst (.var .zero)) (callAdaptR Ad.adaptR))
        (.pair (.snd (.var .zero)) (.var (.succ (.succ (.succ .zero)))))))
      (fun ρ y => Qout (envTl (envTl (envTl (envTl ρ)))) y) B₄) :
    SessOK w enc A Wd Pin (kLiftC hw0 (compilePureAuxRed M Ad R).handle)
      Qout (B₁ + (B₂ + (B₃ + (Bc + B₄)))) :=
  SessOK.bindInv h₁ (SessOK.bindInv h₂ (SessOK.bindInv h₃
    (SessOK.bind (Qb := fun ρ y => Qout (envTl (envTl (envTl ρ))) y)
      ((SessOK.kitLiftC_wkTop3 hcore).conseq (P' := P₃) hPc (fun _ _ _ h => h) le_rfl) h₄)))

theorem kitSOK_compilePureAuxRed_init
    {Pin : Env [rIn₂] → Prop}
    {Qout : Env [rIn₂] → (Ty.prod aIn₂ (compilePureAuxRed M Ad R).σ).denote → Prop}
    {P₁ : Env [Ty.prod (mapTy M.fSort rIn₁) auxT, rIn₂] → Prop}
    {P₂ : Env [auxT, Ty.prod (mapTy M.fSort rIn₁) auxT, rIn₂] → Prop}
    {P₃ : Env [mapTy M.fSort rIn₁, auxT, Ty.prod (mapTy M.fSort rIn₁) auxT, rIn₂] → Prop}
    {Pc : Env [mapTy M.fSort rIn₁, auxT] → Prop}
    {Qc : Env [mapTy M.fSort rIn₁, auxT] → (mapTy M.fSort (Ty.prod aIn₁ R.σ)).denote → Prop}
    {B₁ B₂ B₃ Bc B₄ : ℕ}
    (h₁ : SessOK w enc A Wd Pin (kLiftE hw0 Ad.splitIn) (fun ρ y => P₁ (.cons y ρ)) B₁)
    (h₂ : SessOK w enc A Wd P₁ (kLiftE hw0 (.snd (.var .zero))) (fun ρ y => P₂ (.cons y ρ)) B₂)
    (h₃ : SessOK w enc A Wd P₂ (kLiftE hw0 (.fst (.var (.succ .zero))))
      (fun ρ y => P₃ (.cons y ρ)) B₃)
    (hcore : SessOK w enc A Wd Pc (kLiftC hw0 (compilePureAuxComp M R.init)) Qc Bc)
    (hPc : ∀ ρ, P₃ ρ → Pc (envTake2 ρ))
    (h₄ : SessOK w enc A Wd (fun ρ => P₃ (envTl ρ) ∧ Qc (envTake2 (envTl ρ)) (envHd ρ))
      (kLiftE hw0 (.pair (.letE (.fst (.var .zero)) (Expr.wkTop1 Ad.adaptAIn))
        (.pair (.snd (.var .zero)) (.var (.succ (.succ .zero))))))
      (fun ρ y => Qout (envTl (envTl (envTl (envTl ρ)))) y) B₄) :
    SessOK w enc A Wd Pin (kLiftC hw0 (compilePureAuxRed M Ad R).init)
      Qout (B₁ + (B₂ + (B₃ + (Bc + B₄)))) :=
  SessOK.bindInv h₁ (SessOK.bindInv h₂ (SessOK.bindInv h₃
    (SessOK.bind (Qb := fun ρ y => Qout (envTl (envTl (envTl ρ))) y)
      ((SessOK.kitLiftC_wkTop2 hcore).conseq (P' := P₃) hPc (fun _ _ _ h => h) le_rfl) h₄)))

theorem kitSOK_compilePureAuxRed_finish
    {Pin : Env [(compilePureAuxRed M Ad R).σ, aOut₂] → Prop}
    {Qout : Env [(compilePureAuxRed M Ad R).σ, aOut₂] → out₂.denote → Prop}
    {P₁ : Env [auxT, (compilePureAuxRed M Ad R).σ, aOut₂] → Prop}
    {P₂ : Env [mapTy M.fSort aOut₁, auxT, (compilePureAuxRed M Ad R).σ, aOut₂] → Prop}
    {P₃ : Env [mapTy M.fSort R.σ, mapTy M.fSort aOut₁, auxT,
      (compilePureAuxRed M Ad R).σ, aOut₂] → Prop}
    {Pc : Env [mapTy M.fSort R.σ, mapTy M.fSort aOut₁, auxT] → Prop}
    {Qc : Env [mapTy M.fSort R.σ, mapTy M.fSort aOut₁, auxT] →
      (mapTy M.fSort out₁).denote → Prop} {B₁ B₂ B₃ Bc B₄ : ℕ}
    (h₁ : SessOK w enc A Wd Pin (kLiftE hw0 (.snd (.var .zero))) (fun ρ y => P₁ (.cons y ρ)) B₁)
    (h₂ : SessOK w enc A Wd P₁
      (kLiftE hw0 (.letE (.var (.succ (.succ .zero))) (Expr.wkTop1 Ad.adaptAOut)))
      (fun ρ y => P₂ (.cons y ρ)) B₂)
    (h₃ : SessOK w enc A Wd P₂ (kLiftE hw0 (.fst (.var (.succ (.succ .zero)))))
      (fun ρ y => P₃ (.cons y ρ)) B₃)
    (hcore : SessOK w enc A Wd Pc (kLiftC hw0 (compilePureAuxComp M R.finish)) Qc Bc)
    (hPc : ∀ ρ, P₃ ρ → Pc (envTake3 ρ))
    (h₄ : SessOK w enc A Wd (fun ρ => P₃ (envTl ρ) ∧ Qc (envTake3 (envTl ρ)) (envHd ρ))
      (kLiftE hw0 (.letE (.var .zero) (Expr.wkTop1 Ad.adaptOut)))
      (fun ρ y => Qout (envTl (envTl (envTl (envTl ρ)))) y) B₄) :
    SessOK w enc A Wd Pin (kLiftC hw0 (compilePureAuxRed M Ad R).finish)
      Qout (B₁ + (B₂ + (B₃ + (Bc + B₄)))) :=
  SessOK.bindInv h₁ (SessOK.bindInv h₂ (SessOK.bindInv h₃
    (SessOK.bind (Qb := fun ρ y => Qout (envTl (envTl (envTl ρ))) y)
      ((SessOK.kitLiftC_wkTop3 hcore).conseq (P' := P₃) hPc (fun _ _ _ h => h) le_rfl) h₄)))

end CompilePureAuxRedLayer

end WithEnv

section Triple

structure KitSessTriple (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Ans : AnsPred (kReI (by omega))} (hfin : GsuppFiniteAll (kReI (by omega)) Ans)
    (qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I))
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    (R₀ : CostedReduction af8Ops (withAtomicSmp I) G Cd .unit .unit .bool .bool)
    (Reach : ℕ → R₀.σ.denote → Prop) (Q_in : κ → Prop) (OutP : κ → Cd.R.denote → Prop)
    (qFuel xI xS xF : ℕ) : Prop where
  reachVal : ∀ k s, k ≤ qFuel → Reach k s → ValFitsW w (aEnc ℓ Pt) R₀.σ s
  init : SessOK w (aEnc ℓ Pt) Ans (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W
    (fun _ => True) (kLiftC (by omega) R₀.init) (fun _ v => Reach qFuel v.2) xI
  handle : ∀ k < qFuel, ∀ t, Q_in t →
    SessOK w (aEnc ℓ Pt) Ans (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W
      (fun ρ => Reach (k + 1) (envHd ρ) ∧ envHd (envTl ρ) = Cd.qenc t)
      (kLiftC (by omega) R₀.handle) (fun _ v => Reach k v.2 ∧ OutP t v.1) xS
  fin : ∀ k ≤ qFuel,
    SessOK w (aEnc ℓ Pt) Ans (sessDynKit hw64 hw192 RAMMacros.none hfin qc).W
      (fun ρ => Reach k (envHd ρ)) (kLiftC (by omega) R₀.finish) (fun _ _ => True) xF

theorem KitSessTriple.mono {hw64 : 64 ≤ w} {hw192 : w ≤ 192}
    {Ans : AnsPred (kReI (by omega))} {hfin : GsuppFiniteAll (kReI (by omega)) Ans}
    {qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {R₀ : CostedReduction af8Ops (withAtomicSmp I) G Cd .unit .unit .bool .bool}
    {Reach : ℕ → R₀.σ.denote → Prop} {Q_in : κ → Prop} {OutP OutP' : κ → Cd.R.denote → Prop}
    {qFuel xI xS xF xI' xS' xF' : ℕ}
    (T : KitSessTriple hw64 hw192 hfin qc R₀ Reach Q_in OutP qFuel xI xS xF)
    (hOut : ∀ t r, Q_in t → OutP t r → OutP' t r) (hI : xI ≤ xI') (hS : xS ≤ xS') (hF : xF ≤ xF') :
    KitSessTriple hw64 hw192 hfin qc R₀ Reach Q_in OutP' qFuel xI' xS' xF' where
  reachVal := T.reachVal
  init := T.init.conseq (fun _ h => h) (fun _ _ _ h => h) hI
  handle k hk t ht := (T.handle k hk t ht).conseq (fun _ h => h)
    (fun _ _ _ h => ⟨h.1, hOut t _ ht h.2⟩) hS
  fin k hk := (T.fin k hk).conseq (fun _ h => h) (fun _ _ _ h => h) hF

theorem kitSessTriple_guardRed {hw64 : 64 ≤ w} {hw192 : w ≤ 192}
    {Ans : AnsPred (kReI (by omega))} {hfin : GsuppFiniteAll (kReI (by omega)) Ans}
    {qc : QueryCode (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    (P : Prop) [Decidable P]
    (realR : CostedReduction af8Ops (withAtomicSmp I) G Cd .unit .unit .bool .bool)
    (d₁ : Expr af8Ops [] .unit) (d₂ : Expr af8Ops [] Cd.R) (d₃ : Expr af8Ops [] .bool)
    {Q_in : κ → Prop} {OutP : κ → Cd.R.denote → Prop} {qFuel xI xS xF : ℕ}
    (hpos : P → ∃ Reach, KitSessTriple hw64 hw192 hfin qc realR Reach Q_in OutP qFuel xI xS xF)
    (hneg : ¬ P → ∃ Reach, KitSessTriple hw64 hw192 hfin qc
      (dummyRed (I := withAtomicSmp I) (C := Cd) (rIn := .unit) (aOut := .bool) d₁ d₂ d₃)
      Reach Q_in OutP qFuel xI xS xF) :
    ∃ Reach, KitSessTriple hw64 hw192 hfin qc (guardRed P realR d₁ d₂ d₃) Reach Q_in
      OutP qFuel xI xS xF := by
  by_cases h : P
  · rw [guardRed_pos h realR d₁ d₂ d₃]; exact hpos h
  · have e : guardRed P realR d₁ d₂ d₃ =
        dummyRed (I := withAtomicSmp I) (C := Cd) (rIn := .unit) (aOut := .bool) d₁ d₂ d₃ := by
      simp [guardRed, h]
    rw [e]; exact hneg h

theorem kitDummyHandle_fig8Sm (hw0 : 0 < w)
    (A : AnsPred (kReI hw0)) (Wd : SiteD asOps (kReI hw0)) :
    SessOK w (aEnc ℓ Pt) A Wd (fun _ => True)
      (kLiftC hw0 (dummyRed (I := withAtomicSmp I) (C := fig8SmCodec ℓ Pt) (rIn := .unit)
        (aOut := .bool) .unit (.inl .none) (.bool false)).handle)
      (fun _ v => v.1 = .inl none) 0 :=
  SessOK.ret A Wd (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => rfl) (fun _ _ _ => le_rfl)

theorem kitDummyHandle_fig8SmDF (hw0 : 0 < w)
    (A : AnsPred (kReI hw0)) (Wd : SiteD asOps (kReI hw0)) :
    SessOK w (aEnc ℓ Pt) A Wd (fun _ => True)
      (kLiftC hw0 (dummyRed (I := withAtomicSmp I) (C := fig8SmCodecDF ℓ Pt) (rIn := .unit)
        (aOut := .bool) .unit (.inl .none) (.bool false)).handle)
      (fun _ v => v.1 = .inl none) 0 :=
  SessOK.ret A Wd (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => rfl) (fun _ _ _ => le_rfl)

end Triple

end KitContext

end Computational.Proofs.WordRAM.Session.SessKitSOK
