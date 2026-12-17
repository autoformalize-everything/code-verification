/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.RedFSAuthAdapters  -- proof-setup: allow-public-import Fig8SimPkg26 and clamped peelers appear in exported signatures
public import Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs  -- proof-setup: allow-public-import redFSAuthMultiBucketProg appears in exported signatures

/-!
# `#47 redFSAuth` Simulation Package Assembly (`Session/RedFSAuthPkg`, C7B-FS)

**Not trusted.** Discharges router init/cert slot, `isWireOnly` structural combinators,
`compilePureAuxRed` + `substQueryRed` adapter peeling (`init`, `handle`, `finish`), `.ch`
post-condition helper, and `RedFSAuthCoreCert → Fig8SimPkg26` assembly.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey maxForwardJumps)
open CryptoGames.PRFPRNG (FSHdrTag)
open CryptoGames.SM (admissibleLastLeakGuesses)
open CryptoGames.SM.Construction (healEpoch)
open CryptoVerification.E2E (Bytes idsOf v1SessionRedsHaltedClamped)
open CryptoVerification.E2E.RAM (Fig8G FsG sessionRAMTimeMax)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits LawfulBitCodec RAMMacros RAMWidthOK RAMWordWindow)
open ReductionDsl (Comp CostedReduction Env Expr IdKey Iface Ty Var atomicFig8Ops
  atomicSessionOps atomicSig fig8SmCodec fsaeadHeaderIface)

namespace Computational.Proofs.WordRAM.Session.RedFSAuthPkg

open Computational.Proofs.CryptoGames.SM.Theorem8.BucketPRNGAuthDefs (redFSAuthMultiBucketProg)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.Fig8Atomic (idKeyLitExpr idKeyLitExpr_eval)
open Computational.Proofs.ReductionDsl.MacroLift (mapTy)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (callAdaptR callAdaptR_eval
  compilePureAuxComp compilePureAuxRed)
open Computational.Proofs.SessionCostedFig8.Bundles (fig8CkaOpsShallow)
open Computational.Proofs.SessionCostedFig8.BundlesAdapters (ckaToFig8Adapters fSortCKA
  fig8AdaptQ fig8AdaptR fig8SplitIn fig8SrcQT fig8SrcRT)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (envFst2 envId1 evalEnvMap
  fsMultiPureAuxBundle fsaeadMultiAtomicIface initRouterStExpr liftEnv1 liftEnvFst
  routerQueryMacro routerStTy substExpr substExpr_eval substQueryComp toFsTag)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW exprFitsW opFitsK)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LExprOK LiftQFree)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envHd_cons envTl envTl_cons)
open Computational.Proofs.WordRAM.Session.Fig8PhaseCodecs (Fig8RMatch)
open Computational.Proofs.WordRAM.Session.Fig8RedParamsInst (fsQC)
open Computational.Proofs.WordRAM.Session.Fig8SimAssembler (fig8QinOf)
open Computational.Proofs.WordRAM.Session.Fig8SimCertOfPkg (fsCertAns)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.RedFSAuthAdapters (Fig8SimPkg26
  fig8SimPkg26_clamped_redFSAuth_std fsCertAns_gsuppFiniteAll)
open Computational.Proofs.WordRAM.Session.RedFSAuthPosts (Fig8ROutBound26 SrcROutOK fig8AdaptR_post26)
open Computational.Proofs.WordRAM.Session.RouterSessOK (SubstOK kitSessTriple_substQueryRed)

/-! ## §1. `isWireOnly` Structural Combinators -/

section WireOnly

/-- Pure wiring/structural AST test: zero operators, tables, arithmetic, or loops. -/
@[expose] def isWireOnly {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S} :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .none | _, _, .bool _ => true
  | _, _, .fst e | _, _, .snd e | _, _, .inl e | _, _, .inr e | _, _, .some e
  | _, _, .not e => isWireOnly e
  | _, _, .pair a b | _, _, .and a b | _, _, .letE a b => isWireOnly a && isWireOnly b
  | _, _, .ite c t f | _, _, .caseOpt c t f | _, _, .caseSum c t f =>
      isWireOnly c && isWireOnly t && isWireOnly f
  | _, _, _ => false

theorem isWireOnly_renameM {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S}
    {Γ Δ : List (Ty S)} (ren : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {t : Ty S} (e : Expr O Γ t) : isWireOnly (e.renameM ren) = isWireOnly e := by
  induction e generalizing Δ with
  | var _ | unit | none | bool _ => rfl
  | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | not _ ih => exact ih ren
  | pair _ _ iha ihb | and _ _ iha ihb => simp [Expr.renameM, isWireOnly, iha ren, ihb ren]
  | ite _ _ _ ihc iht ihf => simp [Expr.renameM, isWireOnly, ihc ren, iht ren, ihf ren]
  | caseOpt _ _ _ ihe ihn ihs => simp [Expr.renameM, isWireOnly, ihe ren, ihn ren, ihs _]
  | caseSum _ _ _ ihe ihl ihr => simp [Expr.renameM, isWireOnly, ihe ren, ihl _, ihr _]
  | letE _ _ ihe ihb => simp [Expr.renameM, isWireOnly, ihe ren, ihb _]
  | _ => rfl

theorem isWireOnly_liftEnv1 {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S}
    {a : Ty S} {Γ Δ : List (Ty S)} {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
    (henv : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (envMap v) = true) :
    ∀ ⦃u⦄ (v : Var (a :: Γ) u), isWireOnly (liftEnv1 envMap v) = true
  | _, .zero => rfl
  | _, .succ v' => (isWireOnly_renameM _ _).trans (henv v')

theorem isWireOnly_liftEnvFst {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S}
    {a rStTy : Ty S} {Γ Δ : List (Ty S)} {envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u}
    (henv : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (envMap v) = true) :
    ∀ ⦃u⦄ (v : Var (a :: Γ) u), isWireOnly (liftEnvFst (rStTy := rStTy) envMap v) = true
  | _, .zero => rfl
  | _, .succ v' => (isWireOnly_renameM _ _).trans (henv v')

theorem isWireOnly_envId1 {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S} {a : Ty S} :
    ∀ ⦃u⦄ (v : Var [a] u), isWireOnly (envId1 (O := O) (a := a) v) = true
  | _, .zero => rfl

theorem isWireOnly_envFst2 {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S} {a b r : Ty S} :
    ∀ ⦃u⦄ (v : Var [a, b] u), isWireOnly (envFst2 (O := O) (a := a) (b := b) (r := r) v) = true
  | _, .zero | _, .succ .zero => rfl

theorem isWireOnly_substExpr {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S}
    {Γ Δ : List (Ty S)} (envMap : ∀ ⦃u⦄, Var Γ u → Expr O Δ u)
    (henv : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (envMap v) = true)
    {t : Ty S} (e : Expr O Γ t) (he : isWireOnly e = true) :
    isWireOnly (substExpr envMap e) = true := by
  induction e generalizing Δ with
  | var v => exact henv v
  | unit | none | bool _ => rfl
  | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | not _ ih => exact ih envMap henv he
  | pair _ _ iha ihb | and _ _ iha ihb =>
    rw [isWireOnly, Bool.and_eq_true] at he
    simp only [substExpr, isWireOnly, iha envMap henv he.1, ihb envMap henv he.2, Bool.and_self]
  | ite _ _ _ ihc iht ihf =>
    rw [isWireOnly, Bool.and_eq_true, Bool.and_eq_true] at he
    simp only [substExpr, isWireOnly, ihc envMap henv he.1.1, iht envMap henv he.1.2,
      ihf envMap henv he.2, Bool.and_self]
  | caseOpt _ _ _ ihe ihn ihs =>
    rw [isWireOnly, Bool.and_eq_true, Bool.and_eq_true] at he
    simp only [substExpr, isWireOnly, ihe envMap henv he.1.1, ihn envMap henv he.1.2,
      ihs _ (isWireOnly_liftEnv1 henv) he.2, Bool.and_self]
  | caseSum _ _ _ ihe ihl ihr =>
    rw [isWireOnly, Bool.and_eq_true, Bool.and_eq_true] at he
    simp only [substExpr, isWireOnly, ihe envMap henv he.1.1,
      ihl _ (isWireOnly_liftEnv1 henv) he.1.2, ihr _ (isWireOnly_liftEnv1 henv) he.2, Bool.and_self]
  | letE _ _ ihe ihb =>
    rw [isWireOnly, Bool.and_eq_true] at he
    simp only [substExpr, isWireOnly, ihe envMap henv he.1, ihb _ (isWireOnly_liftEnv1 henv) he.2,
      Bool.and_self]
  | _ => cases he

theorem exprFitsW_of_isWireOnly {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S}
    (w : ℕ) (enc : (b : S.Base) → S.den b → List Bool)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (he : isWireOnly e = true) (ρ : Env Γ) :
    exprFitsW w enc e ρ := by
  induction e with
  | var _ | unit | none | bool _ => trivial
  | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | not _ ih => exact ih he ρ
  | pair _ _ iha ihb | and _ _ iha ihb =>
    rw [isWireOnly, Bool.and_eq_true] at he; exact ⟨iha he.1 ρ, ihb he.2 ρ⟩
  | ite _ _ _ ihc iht ihf =>
    rw [isWireOnly, Bool.and_eq_true, Bool.and_eq_true] at he; refine ⟨ihc he.1.1 ρ, ?_⟩
    cases _ : Expr.eval _ ρ <;> [exact ihf he.2 ρ; exact iht he.1.2 ρ]
  | caseOpt _ _ _ ihe ihn ihs =>
    rw [isWireOnly, Bool.and_eq_true, Bool.and_eq_true] at he; refine ⟨ihe he.1.1 ρ, ?_⟩
    cases _ : Expr.eval _ ρ with | none => exact ihn he.1.2 ρ | some a => exact ihs he.2 (.cons a ρ)
  | caseSum _ _ _ ihe ihl ihr =>
    rw [isWireOnly, Bool.and_eq_true, Bool.and_eq_true] at he; refine ⟨ihe he.1.1 ρ, ?_⟩
    cases _ : Expr.eval _ ρ with | inl a => exact ihl he.1.2 (.cons a ρ) | inr b => exact ihr he.2 (.cons b ρ)
  | letE _ _ ihe ihb =>
    rw [isWireOnly, Bool.and_eq_true] at he; exact ⟨ihe he.1 ρ, ihb he.2 (.cons _ ρ)⟩
  | _ => cases he

theorem exprWork_of_isWireOnly {S : ReductionDsl.Sig} {O : ReductionDsl.Ops S}
    (opW : (o : O.Op) → (O.dom o).denote → ℕ)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (he : isWireOnly e = true) (ρ : Env Γ) :
    exprWork opW e ρ = 0 := by
  induction e with
  | var _ | unit | none | bool _ => rfl
  | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | not _ ih => exact ih he ρ
  | pair _ _ iha ihb | and _ _ iha ihb =>
    rw [isWireOnly, Bool.and_eq_true] at he; simp [exprWork, iha he.1 ρ, ihb he.2 ρ]
  | ite _ _ _ ihc iht ihf =>
    rw [isWireOnly, Bool.and_eq_true, Bool.and_eq_true] at he
    simp [exprWork, ihc he.1.1 ρ, iht he.1.2 ρ, ihf he.2 ρ]
  | caseOpt e _ _ ihe ihn ihs =>
    rw [isWireOnly, Bool.and_eq_true, Bool.and_eq_true] at he
    simp only [exprWork, ihe he.1.1 ρ, Nat.zero_add]
    cases e.eval ρ with | none => exact ihn he.1.2 ρ | some a => exact ihs he.2 (.cons a ρ)
  | caseSum e _ _ ihe ihl ihr =>
    rw [isWireOnly, Bool.and_eq_true, Bool.and_eq_true] at he
    simp only [exprWork, ihe he.1.1 ρ, Nat.zero_add]
    cases e.eval ρ with | inl a => exact ihl he.1.2 (.cons a ρ) | inr b => exact ihr he.2 (.cons b ρ)
  | letE _ _ ihe ihb =>
    rw [isWireOnly, Bool.and_eq_true] at he; simp [exprWork, ihe he.1 ρ, ihb he.2 (.cons _ ρ)]
  | _ => cases he

theorem liftQFree_of_isWireOnly {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t) (he : isWireOnly e = true) :
    LiftQFree (W := W) C K Dh encPt encT decT lam e := by
  induction e with
  | var _ | unit | none | bool _ => rfl
  | fst _ ih | snd _ ih | inl _ ih | inr _ ih | some _ ih | not _ ih => exact ih he
  | pair _ _ iha ihb | and _ _ iha ihb | letE _ _ iha ihb =>
    rw [isWireOnly, Bool.and_eq_true] at he
    simp only [LiftQFree, Fig8LiftReSOK.liftReX, Fig8Compile.inlOpsE, ReductionDsl.OpQuery.qFree,
      Bool.and_eq_true]; exact ⟨iha he.1, ihb he.2⟩
  | ite _ _ _ iha ihb ihc | caseOpt _ _ _ iha ihb ihc | caseSum _ _ _ iha ihb ihc =>
    rw [isWireOnly, Bool.and_eq_true, Bool.and_eq_true] at he
    simp only [LiftQFree, Fig8LiftReSOK.liftReX, Fig8Compile.inlOpsE, ReductionDsl.OpQuery.qFree,
      Bool.and_eq_true]; exact ⟨⟨iha he.1.1, ihb he.1.2⟩, ihc he.2⟩
  | _ => cases he

theorem lExprOK_substPair_wire {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t rStTy : Ty (atomicSig ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ u}
    {e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t}
    {rExpr : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ rStTy}
    {P : Env Δ → Prop} {Q : Env Δ → (Ty.prod t rStTy).denote → Prop}
    (henv : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (envMap v) = true)
    (he : isWireOnly e = true) (hr : isWireOnly rExpr = true)
    (hQ : ∀ ρ, P ρ → Q ρ ((substExpr envMap e).eval ρ, rExpr.eval ρ)) :
    LExprOK K decT hw0 (aEnc ℓ Pt) Wd P (.pair (substExpr envMap e) rExpr) Q 0 := by
  have hp : isWireOnly (.pair (substExpr envMap e) rExpr) = true :=
    (Bool.and_eq_true _ _).mpr ⟨isWireOnly_substExpr envMap henv e he, hr⟩
  exact ⟨liftQFree_of_isWireOnly _ hp, fun ρ hP _ =>
    ⟨exprFitsW_of_isWireOnly w (aEnc ℓ Pt) _ hp ρ,
     by rw [exprWork_of_isWireOnly _ _ hp ρ], hQ ρ hP⟩⟩

end WireOnly

/-! ## §2. `initRouterStExpr`, `RouterQueryCert` & `FsMultiCkaRed` -/

section RouterCert

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "FsBaseI" =>
  sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt)
local notation "FsReI(" h ")" =>
  reSampI FsBaseI (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w h)
local notation "FOps" => atomicFig8Ops ℓ Pt C Dh encPt encT lam

omit [BitCodec Pt] [SampleableType Pt] in
theorem exprFitsW_initRouterStExpr {Γ : List (Ty (atomicSig ℓ Pt))}
    (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool) (ρ : Env Γ) :
    exprFitsW w enc (initRouterStExpr ℓ Pt C Dh encPt encT lam (Γ := Γ)) ρ :=
  ⟨⟨trivial, trivial⟩, ⟨trivial, trivial⟩⟩

omit [DecidableEq Pt] [Zero Pt] [SampleableType Pt] in
theorem initRouterSt_valFitsW :
    ValFitsW w (aEnc ℓ Pt) (routerStTy ℓ Pt) (fun _ => (false, none), fun _ => (false, none)) :=
  ⟨fun _ _ => ⟨trivial, trivial⟩, fun _ _ => ⟨trivial, trivial⟩⟩

/-- Parametric certificate bundle for `routerQueryMacro` (all 6 `FSHdrTag`s). -/
structure RouterQueryCert (idOf : Party → IdentityKey) (hw0 : 0 < w)
    (Ans : AnsPred (FsReI(hw0)))
    (Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (FsReI(hw0)))
    (stage la : Bool) (j qR : ℕ) (RInv : ℕ → (routerStTy ℓ Pt).denote → Prop)
    (QPre : (g : FSHdrTag) → ℕ → (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote → Prop)
    (QPost : (g : FSHdrTag) → ℕ → (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote →
      ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)).denote → Prop)
    (qB : FSHdrTag → ℕ) : Prop where
  rInit : RInv 0 (fun _ => (false, none), fun _ => (false, none))
  rVal : ∀ u r, RInv u r → ValFitsW w (aEnc ℓ Pt) (routerStTy ℓ Pt) r
  queryOK : ∀ (g : FSHdrTag) (u : ℕ),
    SessOK w (aEnc ℓ Pt) Ans Wd
      (fun ρ : Env [_, routerStTy ℓ Pt] => QPre g u (envHd ρ) ∧ RInv u (envHd (envTl ρ)))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR g))
      (fun ρ y => QPost g u (envHd ρ) y.1 ∧ RInv (u + 1) y.2) (qB g)

theorem RouterQueryCert.substQuery {idOf : Party → IdentityKey} {hw0 : 0 < w}
    {Ans : AnsPred (FsReI(hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (FsReI(hw0))}
    {stage la : Bool} {j qep qR B0 : ℕ} {RInv : ℕ → (routerStTy ℓ Pt).denote → Prop}
    {QPre : (g : FSHdrTag) → ℕ → (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote → Prop}
    {QPost : (g : FSHdrTag) → ℕ → (Ty.prod .nat ((fsaeadHeaderIface ℓ Pt).dom (toFsTag g))).denote →
      ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)).denote → Prop}
    {qB : FSHdrTag → ℕ} (hc : RouterQueryCert idOf hw0 Ans Wd stage la j qR RInv QPre QPost qB)
    (g : FSHdrTag) (u : ℕ) {Γ Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃v⦄, Var Γ v → Expr FOps Δ v} {rExpr : Expr FOps Δ (routerStTy ℓ Pt)}
    {P : Env Δ → Prop} {Be : ℕ}
    {e : Expr FOps Γ ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).dom g)}
    {Q : Env Δ → (Ty.prod ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).cod g) (routerStTy ℓ Pt)).denote → Prop}
    (he : LExprOK K decT hw0 (aEnc ℓ Pt) Wd P (.pair (substExpr envMap e) rExpr)
      (fun _ v => QPre g u v.1 ∧ RInv u v.2) Be)
    (hpost : ∀ ρ y, P ρ → QPost g u ((substExpr envMap e).eval ρ) y.1 → RInv (u + 1) y.2 → Q ρ y) :
    SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd
      (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I := fsaeadHeaderIface ℓ Pt)
      (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
      (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR)
      envMap rExpr P (.query g e) Q (Be + qB g) :=
  SubstOK.query (I₁ := fsaeadMultiAtomicIface ℓ Pt qep qR B0) (I := fsaeadHeaderIface ℓ Pt) (W := FsG Pt ℓ) g
    (fun qv rv => QPre g u qv ∧ RInv u rv) (fun qv _ y => QPost g u qv y.1 ∧ RInv (u + 1) y.2)
    he (hc.queryOK g u) (fun ρ y hp hy => hpost ρ y hp hy.1 hy.2)

end RouterCert

/-! ## §3. `compilePureAuxRed` + `substQueryRed` Adapter Peeling -/

section CoreAdapterPeeling

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {idOf : Party → IdentityKey}

abbrev FsMultiCkaRed (ℓ : ℕ) (Pt : Type) [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (idOf : Party → IdentityKey) (lam : Pt)
    (B0 : ℕ) :=
  CostedReduction (fig8CkaOpsShallow ℓ Pt C Dh encPt encT idOf lam B0)
    (CryptoGames.SM.Construction.fsaeadMultiHeaderAdIface
      (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
      (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
      (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
      (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32)
      ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ (BitVec 256)) ($ᵗ Pt) ($ᵗ (BitVec 256)))
    (CryptoGames.SM.spec (CryptoGames.Ratchet.LibsignalSim.Fig8St Pt)
      (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
      (BitVec 256) (CryptoGames.Ratchet.LibsignalSim.Fig8C Pt))
    (CryptoGames.PRFPRNG.prngSMCodec
      (BitVec 256) (CryptoGames.CKA.DDH.State (BitVec 256) Pt)
      (BitVec 256) Pt Pt (BitVec 256) (BitVec 256) (BitVec 256)
      (CryptoGames.FSAEAD.RatchetSenderState (BitVec 256))
      (CryptoGames.FSAEAD.RatchetReceiverState (BitVec 256) (BitVec 256))
      (CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
      (ℕ × CryptoGames.Ratchet.LibsignalInst.LibsignalCiphertextWithSalt32))
    .unit .unit .bool .bool

local notation "FOps" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "FsReI(" h ")" =>
  reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
    (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w h)

private theorem lExprOK_wire_ev {hw0 : 0 < w}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (FsReI(hw0))}
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {a rStTy : Ty (atomicSig ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr FOps Δ u} {e : Expr FOps Γ a} {rExpr : Expr FOps Δ rStTy}
    {P : Env Δ → Prop} {Q : Env Δ → (Ty.prod a rStTy).denote → Prop}
    (henv : ∀ ⦃u⦄ (v : Var Γ u), isWireOnly (envMap v) = true)
    (he : isWireOnly e = true) (hr : isWireOnly rExpr = true)
    (hQ : ∀ ρ, P ρ → Q ρ (e.eval (evalEnvMap envMap ρ), rExpr.eval ρ)) :
    LExprOK K decT hw0 (aEnc ℓ Pt) Wd P (.pair (substExpr envMap e) rExpr) Q 0 :=
  lExprOK_substPair_wire henv he hr fun ρ hP => by rw [substExpr_eval]; exact hQ ρ hP

omit [SampleableType Pt] in
theorem exprFitsW_idKeyLitExpr (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {Γ : List (Ty (atomicSig ℓ Pt))} (ik : IdentityKey) (ρ : Env Γ) :
    exprFitsW w (aEnc ℓ Pt) (idKeyLitExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) ik) ρ := by
  have hpow : 2 ^ 64 ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw64
  have hpbLen : (CryptoVerification.E2E.vecU8 ik.publicKey.bytes).length = 32 := by
    simp [CryptoVerification.E2E.vecU8, CryptoVerification.E2E.toU8, ik.publicKey.bytes.toList_length]
  have hEncPb : (aEnc ℓ Pt (.pbytes 32) (CryptoVerification.E2E.vecU8 ik.publicKey.bytes)).length = 289 := by
    rw [Computational.Proofs.WordRAM.Native.PqLay.pb_encode_length, hpbLen]
  have hEncIk : (aEnc ℓ Pt .idKey ik).length = 256 := by
    rcases ik with ⟨⟨bs⟩⟩; change (BitCodec.encode (⟨⟨bs⟩⟩ : IdentityKey)).length = 256; simp [BitCodec.encode]
  simp only [idKeyLitExpr, Computational.Proofs.ReductionDsl.Fig8Atomic.opPure, exprFitsW]
  refine ⟨⟨trivial, ?_, ?_⟩, ?_, ?_⟩
  · change Fits w (aEnc ℓ Pt (.pbytes 32) (CryptoVerification.E2E.vecU8 ik.publicKey.bytes)).length
    unfold Fits; rw [hEncPb]; omega
  · unfold Fits opFitsK ReductionDsl.Ops.ioW
    simp only [atomicFig8Ops, ReductionDsl.atomicFsOps, ReductionDsl.Ops.sum,
      ReductionDsl.atomicPureOps, ReductionDsl.AtomicPureOp.dom, ReductionDsl.AtomicPureOp.cod,
      ReductionDsl.AtomicPureOp.eval, ReductionDsl.Ty.io, atomicSig, ReductionDsl.AtomicSort.io,
      Expr.eval, Sum.elim, hpbLen]; omega
  · change Fits w (aEnc ℓ Pt .idKey ((idKeyLitExpr ℓ Pt C Dh encPt encT lam (Γ := Γ) ik).eval ρ)).length
    rw [idKeyLitExpr_eval]; unfold Fits; rw [hEncIk]; omega
  · unfold Fits opFitsK ReductionDsl.Ops.ioW
    simp only [atomicFig8Ops, ReductionDsl.atomicFsOps, ReductionDsl.Ops.sum,
      ReductionDsl.atomicPureOps, ReductionDsl.AtomicPureOp.dom, ReductionDsl.AtomicPureOp.cod,
      ReductionDsl.AtomicPureOp.eval, ReductionDsl.Ty.io, atomicSig, ReductionDsl.AtomicSort.io,
      Expr.eval, Sum.elim, hpbLen]; omega

omit [BitCodec Pt] [SampleableType Pt] in
theorem exprWork_fig8SplitIn
    (opW : (o : (FOps).Op) → ((FOps).dom o).denote → ℕ) (ρ : Env [.unit]) :
    exprWork opW (fig8SplitIn ℓ Pt C Dh encPt encT idOf lam) ρ =
      exprWork opW (idKeyLitExpr ℓ Pt C Dh encPt encT lam (Γ := [.unit]) (idOf .A)) ρ +
      exprWork opW (idKeyLitExpr ℓ Pt C Dh encPt encT lam (Γ := [.unit]) (idOf .B)) ρ := by
  simp [fig8SplitIn, exprWork]

theorem substOK_compilePureAuxRed_init {hw64 : 64 ≤ w} {hw192 : w ≤ 192}
    {Ans : AnsPred (FsReI(by omega))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (FsReI(by omega))}
    (stage la : Bool) (j qep qR B0 : ℕ) (R : FsMultiCkaRed ℓ Pt C Dh encPt encT idOf lam B0)
    {rSt : (routerStTy ℓ Pt).denote → Prop}
    {Reach : ((mapTy (fSortCKA ℓ Pt) R.σ).denote × (IdentityKey × IdentityKey)) × (routerStTy ℓ Pt).denote → Prop}
    {bSplit bCore : ℕ}
    (hbSplit : ∀ ρ : Env [.unit],
      exprWork (fun o x => Wd.f (.inl (.inl o)) x) (fig8SplitIn ℓ Pt C Dh encPt encT idOf lam) ρ ≤ bSplit)
    (hInitR : rSt (fun _ => (false, none), fun _ => (false, none)))
    (hCore :
      let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))
      let mapSamp : ∀ (s : (fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
          Expr FOps Δ ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.sDom s) →
            Comp FOps (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Δ ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.sTy s) :=
        fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e
      let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR
      let env3 := liftEnvFst (a := .unit) (rStTy := routerStTy ℓ Pt)
        (liftEnvFst (a := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt)
          (liftEnvFst (a := .prod .unit (.prod IdKey IdKey)) (rStTy := routerStTy ℓ Pt)
            (envId1 (O := FOps) (a := .unit))))
      SubstOK K decT (by omega) (aEnc ℓ Pt) Ans Wd mapSamp qImpl env3 (.snd (.var .zero))
        (fun ρ => (envHd (envTl ρ)).1 = (idOf .A, idOf .B) ∧ rSt (envHd ρ).2)
        (Comp.wkTop2 (compilePureAuxComp M R.init))
        (fun _ (v : (Ty.prod (.prod .unit (mapTy (fSortCKA ℓ Pt) R.σ)) (routerStTy ℓ Pt)).denote) =>
          Reach ((v.1.2, (idOf .A, idOf .B)), v.2)) bCore) :
    let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))
    let Ad := ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam
    let mapSamp : ∀ (s : (fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
        Expr FOps Δ ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.sDom s) →
          Comp FOps (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Δ ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.sTy s) :=
      fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e
    let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR
    SessOK w (aEnc ℓ Pt) Ans Wd (fun _ => True)
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) (by omega)
        (substQueryComp mapSamp qImpl envId1 (initRouterStExpr ℓ Pt C Dh encPt encT lam)
          (compilePureAuxRed M Ad R).init))
      (fun _ v => Reach (v.1.2, v.2)) (bSplit + bCore) := by
  intro M Ad mapSamp qImpl
  have hE1 := isWireOnly_liftEnvFst (a := .prod .unit (.prod IdKey IdKey)) (rStTy := routerStTy ℓ Pt)
    (isWireOnly_envId1 (O := FOps) (a := .unit))
  have hE2 := isWireOnly_liftEnvFst (a := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt) hE1
  have hE4 := isWireOnly_liftEnvFst (a := .prod .unit (mapTy (fSortCKA ℓ Pt) R.σ))
    (rStTy := routerStTy ℓ Pt) (isWireOnly_liftEnvFst (a := .unit) (rStTy := routerStTy ℓ Pt) hE2)
  have hS : SubstOK K decT (by omega) (aEnc ℓ Pt) Ans Wd mapSamp qImpl envId1
      (initRouterStExpr ℓ Pt C Dh encPt encT lam) (fun _ => True) (compilePureAuxRed M Ad R).init
      (fun _ v => Reach (v.1.2, v.2)) (bSplit + (0 + (0 + (bCore + 0)))) := by
    refine .bind (fun _ v => v.1 = ((), (idOf .A, idOf .B)) ∧ rSt v.2)
      (.ret ⟨rfl, fun ρ _ _ => ⟨⟨⟨trivial, exprFitsW_idKeyLitExpr hw64 hw192 (idOf .A) ρ,
          exprFitsW_idKeyLitExpr hw64 hw192 (idOf .B) ρ⟩, exprFitsW_initRouterStExpr (aEnc ℓ Pt) ρ⟩,
        by change exprWork _ (fig8SplitIn ℓ Pt C Dh encPt encT idOf lam) ρ + 0 ≤ bSplit; have := hbSplit ρ; omega,
        ⟨by dsimp only [Expr.eval]; rw [substExpr_eval]; rcases ρ with _ | ⟨⟨⟩, ρ⟩
            change ((), (idKeyLitExpr ℓ Pt C Dh encPt encT lam (idOf .A) |>.eval _,
              idKeyLitExpr ℓ Pt C Dh encPt encT lam (idOf .B) |>.eval _)) = _
            rw [idKeyLitExpr_eval, idKeyLitExpr_eval], hInitR⟩⟩⟩) ?_
    refine .bind (fun _ v => v.1 = (idOf .A, idOf .B) ∧ rSt v.2)
      (.ret (lExprOK_wire_ev hE1 rfl rfl fun ρ₁ hp => by
        obtain ⟨-, h1, h2⟩ := hp; rcases ρ₁ with _ | ⟨⟨_, _⟩, _⟩
        exact ⟨congrArg Prod.snd h1, h2⟩)) ?_
    refine .bind (fun ρ₂ v => (envHd ρ₂).1 = (idOf .A, idOf .B) ∧ rSt v.2)
      (.ret (lExprOK_wire_ev hE2 rfl rfl fun ρ₂ hp => by
        obtain ⟨_, h1, h2⟩ := hp; rcases ρ₂ with _ | ⟨⟨_, _⟩, _⟩; exact ⟨h1, h2⟩)) ?_
    refine .bind (fun _ v => Reach ((v.1.2, (idOf .A, idOf .B)), v.2))
      (hCore.conseq (fun _ hp => hp.2) (fun _ _ _ h => h) le_rfl) ?_
    exact .ret (lExprOK_wire_ev hE4 rfl rfl fun ρ₄ hp => by
      obtain ⟨⟨⟨⟨_, _⟩, h1, _⟩, _⟩, hR⟩ := hp
      rcases ρ₄ with _ | ⟨⟨u4, r4⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨u2, _⟩, _ | ⟨⟨_, _⟩, _⟩⟩⟩⟩
      change Reach ((u4.2, u2), r4); rw [show u2 = (idOf .A, idOf .B) from h1]; exact hR)
  exact hS.sessOK.conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

theorem substOK_compilePureAuxRed_handle {hw0 : 0 < w}
    {Ans : AnsPred (FsReI(hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (FsReI(hw0))}
    (stage la : Bool) (j qep qR B0 : ℕ) (R : FsMultiCkaRed ℓ Pt C Dh encPt encT idOf lam B0)
    (Pre Post : ((mapTy (fSortCKA ℓ Pt) R.σ).denote × (IdentityKey × IdentityKey)) × (routerStTy ℓ Pt).denote → Prop)
    (SrcOut : (fig8SrcRT ℓ Pt).denote → Prop) (WireOut : (fig8SmCodec ℓ Pt).R.denote → Prop)
    (tq : (Fig8G Pt ℓ).Domain) {bCore : ℕ} (hAuxEq : ∀ s r, Pre (s, r) → s.2 = (idOf .A, idOf .B))
    (hOut : ∀ r₂, SrcOut r₂ →
      WireOut ((fig8AdaptR ℓ Pt C Dh encPt encT lam).eval (.cons r₂ (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil))))
    (hCore :
      let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))
      let mapSamp : ∀ (s : (fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
          Expr FOps Δ ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.sDom s) →
            Comp FOps (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Δ ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.sTy s) :=
        fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e
      let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR
      let env3 := liftEnvFst (a := mapTy (fSortCKA ℓ Pt) R.σ) (rStTy := routerStTy ℓ Pt)
        (liftEnvFst (a := fig8SrcQT ℓ Pt) (rStTy := routerStTy ℓ Pt)
          (liftEnvFst (a := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt)
            (envFst2 (O := FOps) (a := (compilePureAuxRed M (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R).σ)
              (b := (fig8SmCodec ℓ Pt).Q) (r := routerStTy ℓ Pt))))
      SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl env3 (.snd (.var .zero))
        (fun ρ => Pre (((envHd ρ).1, (envHd (envTl (envTl ρ))).1), (envHd ρ).2) ∧
          (envHd (envTl ρ)).1 = (fig8AdaptQ ℓ Pt C Dh encPt encT lam).eval
            (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil) ∧
          (envHd (envTl (envTl ρ))).1 = (idOf .A, idOf .B))
        (Comp.wkTop3 (compilePureAuxComp M R.handle))
        (fun _ (v : (Ty.prod (.prod (fig8SrcRT ℓ Pt) (mapTy (fSortCKA ℓ Pt) R.σ)) (routerStTy ℓ Pt)).denote) =>
          Post ((v.1.2, (idOf .A, idOf .B)), v.2) ∧ SrcOut v.1.1) bCore) :
    let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))
    let Ad := ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam
    let mapSamp : ∀ (s : (fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
        Expr FOps Δ ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.sDom s) →
          Comp FOps (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Δ ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.sTy s) :=
      fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e
    let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR
    SessOK w (aEnc ℓ Pt) Ans Wd
      (fun ρ => Pre (envHd ρ) ∧ envHd (envTl ρ) = (fig8SmCodec ℓ Pt).qenc tq)
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (substQueryComp mapSamp qImpl envFst2 (.snd (.var .zero)) (compilePureAuxRed M Ad R).handle))
      (fun _ v => Post (v.1.2, v.2) ∧ WireOut v.1.1) bCore := by
  intro M Ad mapSamp qImpl
  have hE0 := isWireOnly_envFst2 (O := FOps) (a := (compilePureAuxRed M Ad R).σ)
    (b := (fig8SmCodec ℓ Pt).Q) (r := routerStTy ℓ Pt)
  have hE1 := isWireOnly_liftEnvFst (a := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt) hE0
  have hE2 := isWireOnly_liftEnvFst (a := fig8SrcQT ℓ Pt) (rStTy := routerStTy ℓ Pt) hE1
  have hE4 := isWireOnly_liftEnvFst (a := .prod (fig8SrcRT ℓ Pt) (mapTy (fSortCKA ℓ Pt) R.σ))
    (rStTy := routerStTy ℓ Pt) (isWireOnly_liftEnvFst (a := mapTy (fSortCKA ℓ Pt) R.σ) (rStTy := routerStTy ℓ Pt) hE2)
  have hS : SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl
      (envFst2 (a := (compilePureAuxRed M Ad R).σ) (b := (fig8SmCodec ℓ Pt).Q) (r := routerStTy ℓ Pt))
      (.snd (.var .zero)) (fun ρ => Pre (envHd ρ) ∧ envHd (envTl ρ) = (fig8SmCodec ℓ Pt).qenc tq)
      (compilePureAuxRed M Ad R).handle (fun _ v => Post (v.1.2, v.2) ∧ WireOut v.1.1) (0 + (0 + (0 + (bCore + 0)))) := by
    refine .bind (fun ρ v => v.1 = (envHd ρ).1.2 ∧ v.2 = (envHd ρ).2)
      (.ret (lExprOK_wire_ev hE0 rfl rfl fun ρ _ => by
        rcases ρ with _ | ⟨⟨_, _⟩, _ | ⟨_, _⟩⟩; exact ⟨rfl, rfl⟩)) ?_
    refine .bind (fun ρ₁ v =>
        v.1 = (fig8AdaptQ ℓ Pt C Dh encPt encT lam).eval (.cons (envHd (envTl (envTl ρ₁))) .nil) ∧
        v.2 = (envHd ρ₁).2)
      (.ret (lExprOK_wire_ev hE1
        (show (true && isWireOnly (Expr.wkTop1 (fig8AdaptQ ℓ Pt C Dh encPt encT lam))) = true from
          (isWireOnly_renameM _ (fig8AdaptQ ℓ Pt C Dh encPt encT lam)).trans rfl)
        rfl fun ρ₁ _ => by
          rcases ρ₁ with _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨_, _⟩⟩⟩
          exact ⟨Expr.renameM_eval (fig8AdaptQ ℓ Pt C Dh encPt encT lam) (fun _ v => by
            cases v with | zero => rfl | succ w => nomatch w), rfl⟩)) ?_
    refine .bind (fun ρ₂ v => v.1 = (envHd (envTl (envTl ρ₂))).1.1 ∧ v.2 = (envHd ρ₂).2)
      (.ret (lExprOK_wire_ev hE2 rfl rfl fun ρ₂ _ => by
        rcases ρ₂ with _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _⟩⟩⟩; exact ⟨rfl, rfl⟩)) ?_
    refine .bind (fun _ v => Post ((v.1.2, (idOf .A, idOf .B)), v.2) ∧ SrcOut v.1.1)
      (hCore.conseq (fun ρ₃ hp => by
        obtain ⟨⟨⟨⟨hPre, hQ⟩, hA1, hR1⟩, hAq, hR2⟩, hS1, hR3⟩ := hp
        rcases ρ₃ with _ | ⟨⟨sr, rs3⟩, _ | ⟨⟨qa, rs2⟩, _ | ⟨⟨ax, rs1⟩, _ | ⟨⟨s0, rs0⟩, _ | ⟨q2, ρ⟩⟩⟩⟩⟩
        change Pre (s0, rs0) at hPre; change q2 = (fig8SmCodec ℓ Pt).qenc tq at hQ
        change ax = s0.2 at hA1; change rs1 = rs0 at hR1
        change qa = (fig8AdaptQ ℓ Pt C Dh encPt encT lam).eval (.cons q2 .nil) at hAq; change rs2 = rs1 at hR2
        change sr = s0.1 at hS1; change rs3 = rs2 at hR3
        refine ⟨by change Pre ((sr, ax), rs3); rw [hS1, hA1, hR3, hR2, hR1]; exact hPre,
          by change qa = _; rw [hAq, hQ], hA1.trans (hAuxEq s0 rs0 hPre)⟩)
        (fun _ _ _ h => h) le_rfl) ?_
    exact .ret (lExprOK_wire_ev hE4
      (by change (true && isWireOnly (callAdaptR (fig8AdaptR ℓ Pt C Dh encPt encT lam))) &&
            ((true : Bool) && (true : Bool)) = true
          exact (Bool.and_eq_true _ _).mpr
            ⟨(Bool.and_eq_true _ _).mpr ⟨rfl, (isWireOnly_renameM _ (fig8AdaptR ℓ Pt C Dh encPt encT lam)).trans rfl⟩, rfl⟩)
      rfl fun ρ₄ hp => by
        obtain ⟨⟨⟨⟨⟨hPre, hQ⟩, hA1, _⟩, _, _⟩, _, _⟩, hPost, hSrc⟩ := hp
        rcases ρ₄ with _ | ⟨⟨out, rs4⟩, _ | ⟨⟨sr, rs3⟩, _ | ⟨⟨qa, rs2⟩, _ | ⟨⟨ax, rs1⟩, _ | ⟨⟨s0, rs0⟩, _ | ⟨q2, ρ⟩⟩⟩⟩⟩⟩
        change Pre (s0, rs0) at hPre; change q2 = (fig8SmCodec ℓ Pt).qenc tq at hQ; change ax = s0.2 at hA1
        change Post ((out.2, (idOf .A, idOf .B)), rs4) at hPost; change SrcOut out.1 at hSrc
        refine ⟨by change Post ((out.2, ax), rs4); rw [hA1.trans (hAuxEq s0 rs0 hPre)]; exact hPost, ?_⟩
        cases ρ
        have hev := callAdaptR_eval (fig8AdaptR ℓ Pt C Dh encPt encT lam) out.1 out sr qa ax s0 q2
        change WireOut ((callAdaptR (fig8AdaptR ℓ Pt C Dh encPt encT lam)).eval
          (.cons out.1 (.cons out (.cons sr (.cons qa (.cons ax (.cons s0 (.cons q2 .nil))))))))
        rw [hev, hQ]; exact hOut out.1 hSrc)
  exact hS.sessOK.conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

theorem substOK_compilePureAuxRed_handle26 {hw0 : 0 < w}
    {Ans : AnsPred (FsReI(hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (FsReI(hw0))}
    {n q : ℕ} (stage la : Bool) (j qep qR B0 : ℕ) (R : FsMultiCkaRed ℓ Pt C Dh encPt encT idOf lam B0)
    (Pre Post : ((mapTy (fSortCKA ℓ Pt) R.σ).denote × (IdentityKey × IdentityKey)) × (routerStTy ℓ Pt).denote → Prop)
    (tq : (Fig8G Pt ℓ).Domain) {bCore : ℕ} (hAuxEq : ∀ s r, Pre (s, r) → s.2 = (idOf .A, idOf .B))
    (hCore :
      let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))
      let mapSamp : ∀ (s : (fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
          Expr FOps Δ ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.sDom s) →
            Comp FOps (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Δ ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.sTy s) :=
        fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e
      let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR
      let env3 := liftEnvFst (a := mapTy (fSortCKA ℓ Pt) R.σ) (rStTy := routerStTy ℓ Pt)
        (liftEnvFst (a := fig8SrcQT ℓ Pt) (rStTy := routerStTy ℓ Pt)
          (liftEnvFst (a := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt)
            (envFst2 (O := FOps) (a := (compilePureAuxRed M (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R).σ)
              (b := (fig8SmCodec ℓ Pt).Q) (r := routerStTy ℓ Pt))))
      SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl env3 (.snd (.var .zero))
        (fun ρ => Pre (((envHd ρ).1, (envHd (envTl (envTl ρ))).1), (envHd ρ).2) ∧
          (envHd (envTl ρ)).1 = (fig8AdaptQ ℓ Pt C Dh encPt encT lam).eval
            (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil) ∧
          (envHd (envTl (envTl ρ))).1 = (idOf .A, idOf .B))
        (Comp.wkTop3 (compilePureAuxComp M R.handle))
        (fun _ (v : (Ty.prod (.prod (fig8SrcRT ℓ Pt) (mapTy (fSortCKA ℓ Pt) R.σ)) (routerStTy ℓ Pt)).denote) =>
          Post ((v.1.2, (idOf .A, idOf .B)), v.2) ∧
          SrcROutOK (ℓ := ℓ) (Pt := Pt)
            (48 * ℓ + 2 ^ 26) (2 * n + 48 * ℓ + 2 ^ 26) (48 * ℓ + 2 ^ 28 * (q + 2)) tq v.1.1) bCore) :
    let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))
    let Ad := ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam
    let mapSamp : ∀ (s : (fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
        Expr FOps Δ ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.sDom s) →
          Comp FOps (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Δ ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.sTy s) :=
      fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e
    let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR
    SessOK w (aEnc ℓ Pt) Ans Wd
      (fun ρ => Pre (envHd ρ) ∧ envHd (envTl ρ) = (fig8SmCodec ℓ Pt).qenc tq)
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (substQueryComp mapSamp qImpl envFst2 (.snd (.var .zero)) (compilePureAuxRed M Ad R).handle))
      (fun _ v => Post (v.1.2, v.2) ∧ Fig8RMatch tq v.1.1 ∧
        Fig8ROutBound26 (ℓ := ℓ) (Pt := Pt) w n q v.1.1) bCore :=
  substOK_compilePureAuxRed_handle stage la j qep qR B0 R Pre Post
    (SrcROutOK (ℓ := ℓ) (Pt := Pt) (48 * ℓ + 2 ^ 26) (2 * n + 48 * ℓ + 2 ^ 26) (48 * ℓ + 2 ^ 28 * (q + 2)) tq)
    (fun r => Fig8RMatch tq r ∧ Fig8ROutBound26 (ℓ := ℓ) (Pt := Pt) w n q r) tq hAuxEq
    (fun r₂ hr => fig8AdaptR_post26 (C := C) (Dh := Dh) (encPt := encPt) (encT := encT) (lam := lam) w n q tq r₂ hr)
    hCore

theorem substOK_compilePureAuxRed_finish {hw0 : 0 < w}
    {Ans : AnsPred (FsReI(hw0))}
    {Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (FsReI(hw0))}
    (stage la : Bool) (j qep qR B0 : ℕ) (R : FsMultiCkaRed ℓ Pt C Dh encPt encT idOf lam B0)
    (Pre : ((mapTy (fSortCKA ℓ Pt) R.σ).denote × (IdentityKey × IdentityKey)) × (routerStTy ℓ Pt).denote → Prop)
    {bCore : ℕ} (hAuxEq : ∀ s r, Pre (s, r) → s.2 = (idOf .A, idOf .B))
    (hCore :
      let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))
      let mapSamp : ∀ (s : (fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
          Expr FOps Δ ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.sDom s) →
            Comp FOps (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Δ ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.sTy s) :=
        fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e
      let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR
      let env3 := liftEnvFst (a := mapTy (fSortCKA ℓ Pt) R.σ) (rStTy := routerStTy ℓ Pt)
        (liftEnvFst (a := .bool) (rStTy := routerStTy ℓ Pt)
          (liftEnvFst (a := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt)
            (envFst2 (O := FOps) (a := (compilePureAuxRed M (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R).σ)
              (b := .bool) (r := routerStTy ℓ Pt))))
      SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl env3 (.snd (.var .zero))
        (fun ρ => Pre (((envHd ρ).1, (envHd (envTl (envTl ρ))).1), (envHd ρ).2) ∧
          (envHd (envTl (envTl ρ))).1 = (idOf .A, idOf .B))
        (Comp.wkTop3 (compilePureAuxComp M R.finish)) (fun _ _ => True) bCore) :
    let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep qR B0 ($ᵗ (BitVec 256))
    let Ad := ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam
    let mapSamp : ∀ (s : (fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
        Expr FOps Δ ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.sDom s) →
          Comp FOps (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Δ ((fsaeadMultiAtomicIface ℓ Pt qep qR B0).smp.sTy s) :=
      fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e
    let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la j qR
    SessOK w (aEnc ℓ Pt) Ans Wd (fun ρ => Pre (envHd ρ))
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0
        (substQueryComp mapSamp qImpl envFst2 (.snd (.var .zero)) (compilePureAuxRed M Ad R).finish))
      (fun _ _ => True) bCore := by
  intro M Ad mapSamp qImpl
  have hE0 := isWireOnly_envFst2 (O := FOps) (a := (compilePureAuxRed M Ad R).σ) (b := .bool) (r := routerStTy ℓ Pt)
  have hE1 := isWireOnly_liftEnvFst (a := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt) hE0
  have hE2 := isWireOnly_liftEnvFst (a := .bool) (rStTy := routerStTy ℓ Pt) hE1
  have hE4 := isWireOnly_liftEnvFst (a := .bool) (rStTy := routerStTy ℓ Pt)
    (isWireOnly_liftEnvFst (a := mapTy (fSortCKA ℓ Pt) R.σ) (rStTy := routerStTy ℓ Pt) hE2)
  have hS : SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl
      (envFst2 (a := (compilePureAuxRed M Ad R).σ) (b := .bool) (r := routerStTy ℓ Pt))
      (.snd (.var .zero)) (fun ρ => Pre (envHd ρ)) (compilePureAuxRed M Ad R).finish
      (fun _ _ => True) (0 + (0 + (0 + (bCore + 0)))) := by
    refine .bind (fun ρ v => v.1 = (envHd ρ).1.2 ∧ v.2 = (envHd ρ).2)
      (.ret (lExprOK_wire_ev hE0 rfl rfl fun ρ _ => by
        rcases ρ with _ | ⟨⟨_, _⟩, _ | ⟨_, _⟩⟩; exact ⟨rfl, rfl⟩)) ?_
    refine .bind (fun ρ₁ v => v.2 = (envHd ρ₁).2)
      (.ret (lExprOK_wire_ev hE1 rfl rfl fun ρ₁ _ => by rcases ρ₁ with _ | ⟨⟨_, _⟩, _⟩; rfl)) ?_
    refine .bind (fun ρ₂ v => v.1 = (envHd (envTl (envTl ρ₂))).1.1 ∧ v.2 = (envHd ρ₂).2)
      (.ret (lExprOK_wire_ev hE2 rfl rfl fun ρ₂ _ => by
        rcases ρ₂ with _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _ | ⟨⟨_, _⟩, _⟩⟩⟩; exact ⟨rfl, rfl⟩)) ?_
    refine .bind (fun _ _ => True) (hCore.conseq (fun ρ₃ hp => by
      obtain ⟨⟨⟨hPre, hA1, hR1⟩, hR2⟩, hS1, hR3⟩ := hp
      rcases ρ₃ with _ | ⟨⟨sr, rs3⟩, _ | ⟨⟨_, rs2⟩, _ | ⟨⟨ax, rs1⟩, _ | ⟨⟨s0, rs0⟩, _ | ⟨_, _⟩⟩⟩⟩⟩
      change Pre (s0, rs0) at hPre; change ax = s0.2 at hA1; change rs1 = rs0 at hR1
      change rs2 = rs1 at hR2; change sr = s0.1 at hS1; change rs3 = rs2 at hR3
      exact ⟨by change Pre ((sr, ax), rs3); rw [hS1, hA1, hR3, hR2, hR1]; exact hPre,
             hA1.trans (hAuxEq s0 rs0 hPre)⟩) (fun _ _ _ _ => trivial) le_rfl) ?_
    exact .ret (lExprOK_wire_ev hE4 rfl rfl fun _ _ => trivial)
  exact hS.sessOK.conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

end CoreAdapterPeeling

/-! ## §4. Source `.ch` Helper & `RedFSAuthCoreCert` Assembly -/

section CoreBundle

theorem srcROutOK_ch_none {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    (cap0 cap1 cap2 : ℕ) (p : Party)
    (m0 m1 : CryptoGames.Ratchet.LibsignalInst.LibsignalMsgPublicPart × CryptoGames.CBC.Plain ℓ)
    (r : Option (BitVec 256)) :
    SrcROutOK (ℓ := ℓ) (Pt := Pt) cap0 cap1 cap2
      (.inl (.inl (.inl (.inr (p, m0, m1, r))))) (.inl (.inl (.inl (.inr none)))) :=
  fun _ h => by cases h

/-- Core `SubstOK` certificate triple for `redFSAuthMultiBucketProg`. -/
structure RedFSAuthCoreCert {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hWin : RAMWordWindow w) (hLawfulPt : LawfulBitCodec Pt)
    (C : Crypto) (K : MlKem) (idA idB : IdentityKey) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (stage la : Bool) (j qep' : ℕ) (tL : Option ℕ) (t : ℕ) (xI xS xF : ℕ) : Prop where
  spec :
    let hw0 : 0 < w := pos_of_ramWordWindow hWin
    let Ans := fsCertAns (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w n q
    let hfin : GsuppFiniteAll
        (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
          (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0))
        Ans :=
      fsCertAns_gsuppFiniteAll (ℓ := ℓ) (n := n) (q := q) hw0 hLawfulPt C K Dh encPt encT decT lam
    let qc := fsQC (ℓ := ℓ) (Pt := Pt) C K Dh encPt encT decT lam w hw0 n q
    let Wd := (sessDynKit hWin.1 hWin.2 RAMMacros.none (A := Ans) hfin qc).W
    let B0 := (q + 1) * (maxForwardJumps + 1)
    let sIdx := (q + 1) * (t - healEpoch tL) + j
    let qR := min (2 * q) (q + 2)
    let idOf := idsOf idA idB
    let M := fsMultiPureAuxBundle ℓ Pt C Dh encPt encT idOf lam qep' qR B0 ($ᵗ (BitVec 256))
    let R := redFSAuthMultiBucketProg (q + 1) B0 1 qep' maxForwardJumps (decide (j = 0)) la tL
      (decide (Party.senderOf t == .A))
    let mapSamp : ∀ (s : (fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
        Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sDom s) →
          Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Δ
            ((fsaeadMultiAtomicIface ℓ Pt qep' qR B0).smp.sTy s) :=
      fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e
    let qImpl := routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idOf) (lam := lam) stage la sIdx qR
    ∃ (Reach : ℕ → ((mapTy (fSortCKA ℓ Pt) R.σ).denote × (IdentityKey × IdentityKey)) ×
          (routerStTy ℓ Pt).denote → Prop)
      (rInitPred : (routerStTy ℓ Pt).denote → Prop) (bSplit bInit : ℕ),
      (bSplit + bInit ≤ xI) ∧
      (∀ ρ : Env [.unit], exprWork (fun o x => Wd.f (.inl (.inl o)) x)
        (fig8SplitIn ℓ Pt C Dh encPt encT idOf lam) ρ ≤ bSplit) ∧
      (rInitPred (fun _ => (false, none), fun _ => (false, none))) ∧
      (∀ k s r, k ≤ q → Reach k (s, r) →
        ValFitsW w (aEnc ℓ Pt) (.prod (.prod (mapTy (fSortCKA ℓ Pt) R.σ) (.prod IdKey IdKey)) (routerStTy ℓ Pt))
          (s, r) ∧ s.2 = (idOf .A, idOf .B)) ∧
      (SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl
        (liftEnvFst (a := .unit) (rStTy := routerStTy ℓ Pt)
          (liftEnvFst (a := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt)
            (liftEnvFst (a := .prod .unit (.prod IdKey IdKey)) (rStTy := routerStTy ℓ Pt)
              (envId1 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam) (a := .unit)))))
        (.snd (.var .zero))
        (fun ρ => (envHd (envTl ρ)).1 = (idOf .A, idOf .B) ∧ rInitPred (envHd ρ).2)
        (Comp.wkTop2 (compilePureAuxComp M R.init))
        (fun _ (v : (Ty.prod (.prod .unit (mapTy (fSortCKA ℓ Pt) R.σ)) (routerStTy ℓ Pt)).denote) =>
          Reach q ((v.1.2, (idOf .A, idOf .B)), v.2)) bInit) ∧
      (∀ k < q, ∀ tq, fig8QinOf Pt ℓ w n tq →
        SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl
          (liftEnvFst (a := mapTy (fSortCKA ℓ Pt) R.σ) (rStTy := routerStTy ℓ Pt)
            (liftEnvFst (a := fig8SrcQT ℓ Pt) (rStTy := routerStTy ℓ Pt)
              (liftEnvFst (a := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt)
                (envFst2 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
                  (a := (compilePureAuxRed M (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R).σ)
                  (b := (fig8SmCodec ℓ Pt).Q) (r := routerStTy ℓ Pt)))))
          (.snd (.var .zero))
          (fun ρ => Reach (k + 1) (((envHd ρ).1, (envHd (envTl (envTl ρ))).1), (envHd ρ).2) ∧
            (envHd (envTl ρ)).1 = (fig8AdaptQ ℓ Pt C Dh encPt encT lam).eval
              (.cons ((fig8SmCodec ℓ Pt).qenc tq) .nil) ∧
            (envHd (envTl (envTl ρ))).1 = (idOf .A, idOf .B))
          (Comp.wkTop3 (compilePureAuxComp M R.handle))
          (fun _ (v : (Ty.prod (.prod (fig8SrcRT ℓ Pt) (mapTy (fSortCKA ℓ Pt) R.σ)) (routerStTy ℓ Pt)).denote) =>
            Reach k ((v.1.2, (idOf .A, idOf .B)), v.2) ∧
            SrcROutOK (ℓ := ℓ) (Pt := Pt)
              (48 * ℓ + 2 ^ 26) (2 * n + 48 * ℓ + 2 ^ 26) (48 * ℓ + 2 ^ 28 * (q + 2)) tq v.1.1) xS) ∧
      (∀ k ≤ q,
        SubstOK K decT hw0 (aEnc ℓ Pt) Ans Wd mapSamp qImpl
          (liftEnvFst (a := mapTy (fSortCKA ℓ Pt) R.σ) (rStTy := routerStTy ℓ Pt)
            (liftEnvFst (a := .bool) (rStTy := routerStTy ℓ Pt)
              (liftEnvFst (a := .prod IdKey IdKey) (rStTy := routerStTy ℓ Pt)
                (envFst2 (O := atomicFig8Ops ℓ Pt C Dh encPt encT lam)
                  (a := (compilePureAuxRed M (ckaToFig8Adapters ℓ Pt C Dh encPt encT idOf lam) R).σ)
                  (b := .bool) (r := routerStTy ℓ Pt)))))
          (.snd (.var .zero))
          (fun ρ => Reach k (((envHd ρ).1, (envHd (envTl (envTl ρ))).1), (envHd ρ).2) ∧
            (envHd (envTl (envTl ρ))).1 = (idOf .A, idOf .B))
          (Comp.wkTop3 (compilePureAuxComp M R.finish)) (fun _ _ => True) xF)

noncomputable def redFSAuth_pkg26_of_core {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6) (hLawfulPt : LawfulBitCodec Pt)
    {C : Crypto} {K : MlKem} {idA idB : IdentityKey} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (qep : ℕ) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {xI xS xF : ℕ} (stage la : Bool) (j : ℕ) (tL : Option ℕ) (t : ℕ)
    (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) (qep + 1 + 1))
    (ht : t ∈ Finset.Ico (healEpoch tL) (qep + 1 + 2))
    (hCore : ∀ qep' : ℕ, qep' ≤ q + 5 →
      tL ∈ admissibleLastLeakGuesses (2 + 1) (qep' + 1) →
      t ∈ Finset.Ico (healEpoch tL) (qep' + 2) →
      RedFSAuthCoreCert (ℓ := ℓ) (w := w) (n := n) (q := q) (Pt := Pt)
        hWin hLawfulPt C K idA idB Dh encPt encT decT lam stage la j qep' tL t xI xS xF) :
    Fig8SimPkg26 C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w
      (pos_of_ramWordWindow hWin) n q (fsCertAns C K Dh encPt encT decT lam w n q)
      (fsQC C K Dh encPt encT decT lam w (pos_of_ramWordWindow hWin) n q)
      (fig8QinOf Pt ℓ w n) q xI xS xF
      ((v1SessionRedsHaltedClamped (Pt := Pt) ℓ C K idA idB Dh encPt encT decT lam qep q).fig8.redFSAuth
        stage la j tL t) := by
  refine fig8SimPkg26_clamped_redFSAuth_std hWin hℓ hLawfulPt qep hW stage la j tL t htL ht ?_
  intro qep' hqep' htL' ht'; dsimp only; intro _
  obtain ⟨Reach, rInitPred, bSplit, bInit, hBLe, hbSplit, hInitR, hValAux, hInit, hHandle, hFin⟩ :=
    (hCore qep' hqep' htL' ht').spec
  let sIdx := (q + 1) * (t - healEpoch tL) + j
  let qR := min (2 * q) (q + 2)
  let B0 := (q + 1) * (maxForwardJumps + 1)
  exact ⟨Reach, kitSessTriple_substQueryRed (hw64 := hWin.1) (hw192 := hWin.2)
    (I₁ := fsaeadMultiAtomicIface ℓ Pt qep' qR B0) (I := fsaeadHeaderIface ℓ Pt)
    (initRouterStExpr ℓ Pt C Dh encPt encT lam)
    (fun s {_} e => Comp.sample (I := fsaeadHeaderIface ℓ Pt) s e)
    (routerQueryMacro ℓ Pt C Dh encPt encT (idOf := idsOf idA idB) (lam := lam) stage la sIdx qR)
    _ Reach (fig8QinOf Pt ℓ w n)
    (fun tq r => Fig8RMatch tq r ∧ Fig8ROutBound26 (ℓ := ℓ) (Pt := Pt) w n q r) q xI xS xF
    (fun k sr hk hR => (hValAux k sr.1 sr.2 hk hR).1)
    ((substOK_compilePureAuxRed_init (hw64 := hWin.1) (hw192 := hWin.2) stage la
      sIdx qep' qR B0 _ hbSplit hInitR hInit).conseq (fun _ h => h) (fun _ _ _ h => h) hBLe)
    (fun k hk tq htq =>
      substOK_compilePureAuxRed_handle26 (hw0 := pos_of_ramWordWindow hWin) stage la
        sIdx qep' qR B0 _ (Reach (k + 1)) (Reach k) tq
        (fun s r hR => (hValAux (k + 1) s r (by omega) hR).2) (hHandle k hk tq htq))
    (fun k hk =>
      substOK_compilePureAuxRed_finish (hw0 := pos_of_ramWordWindow hWin) stage la
        sIdx qep' qR B0 _ (Reach k)
        (fun s r hR => (hValAux k s r hk hR).2) (hFin k hk))⟩

end CoreBundle

end Computational.Proofs.WordRAM.Session.RedFSAuthPkg
