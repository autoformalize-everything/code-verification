/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.LiftReExprSOK  -- proof-setup: allow-public-import liftReE_sound, LiftOpHooks, and LiftReTabledSOK combinators appear in exported signatures
public import Computational.Proofs.WordRAM.Session.RouterSessOK  -- proof-setup: allow-public-import SubstOK and kitSessTriple_substQueryRed appear in exported signatures
import Computational.Proofs.WordRAM.Compile.Fits

/-!
# SR-10 Extended `SubstOK`, `SubstSrcOK`, and Sampler Certificates (`RouterSubstExt`)

**Not trusted.** Non-`qFree` derived `SubstOK` rules (`retE`, `iteE`, `caseOptE`, `caseSumE`,
`sampleE`, `queryE`, `iterE`, `foldME`), `SessOK.liftReE_pair`, sampler certificates
(`liftBaseSamp_ok`, `fsMultiSampMacro_subst_sessOK`), and source-level `SubstSrcOK`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (CKASamp DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoGames.PRFPRNG (FSHdrTag)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (FsG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (AtomicBaseUnif AtomicUnifBase Comp Env Expr Iface Ops Sig Ty
  UniformSamplerTag Var atomicBaseSamplers atomicFig8Ops atomicSessionOps atomicSig
  fsaeadHeaderIface)

namespace Computational.Proofs.WordRAM.Session.RouterSubstExt

open Computational.Proofs.ReductionDsl.MacroLift (callMacroAux mapCtx mapTy)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle
  compilePureAuxComp compilePureAuxExpr)
open Computational.Proofs.SessionCostedFig8.BundlesMultiFsBase (exprWk1 liftBaseSamp liftEnv1
  liftEnvFold liftEnvFst substExpr substQueryComp toFsTag)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampI)
open Computational.Proofs.WordRAM.Session.Fig8Compile (sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LiftQFree liftReC_ret_of_qFree liftReX
  SessOK.liftRe_bind SessOK.liftRe_sample_bool)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReE)
open Computational.Proofs.WordRAM.Session.LiftReTabledSOK (SessOK.liftRe_caseOpt_any
  SessOK.liftRe_caseSum_any SessOK.liftRe_foldM_any SessOK.liftRe_ite_any
  SessOK.liftRe_iter_any SessOK.liftRe_sample_any SessOK.liftRe_sample_bv256
  SessOK.liftRe_sample_pt SessOK.ret_dest)
open Computational.Proofs.WordRAM.Session.RouterSessOK (SessOK.liftRe_callBinary SubstOK)

/-! ## 1. Non-`qFree` Derived `SubstOK` Rules -/

section NonQFreeSubst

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
  {ι₁ : Type} {T₁ : OracleSpec ι₁} {I₁ : Iface (atomicSig ℓ Pt) T₁}
  {rStTy : Ty (atomicSig ℓ Pt)}
  {mapSamp : ∀ (s : I₁.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
    Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ (I₁.smp.sDom s) →
      Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Δ (I₁.smp.sTy s)}
  {qImpl : (g : I₁.Tag) → Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
    [I₁.dom g, rStTy] (.prod (I₁.cod g) rStTy)}

local notation "FOps" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "SO" => SessOK w enc A Wd
local notation "LRc" => liftReC C K Dh encPt encT decT lam I hw0
local notation "LRe" => liftReE C K Dh encPt encT decT lam I hw0
local notation "Sub" => SubstOK K decT hw0 enc A Wd mapSamp qImpl

/-- Non-`qFree` `.ret e` constructor for `SubstOK`. -/
theorem SubstOK.retE {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr FOps Δ u} {rExpr : Expr FOps Δ rStTy}
    {P : Env Δ → Prop} {Q : Env Δ → (Ty.prod t rStTy).denote → Prop} {B : ℕ}
    {e : Expr FOps Γ t}
    (he : SO P (LRe (.pair (substExpr envMap e) rExpr)) Q B) :
    Sub envMap rExpr P (.ret e) Q B :=
  .direct he

/-- Transport equality through `reSampC ∘ dropSamplePtC` (shared by `liftReE` unfold lemmas). -/
theorem dropReSamp_eq {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {x y : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (withAtomicSmp (Computational.Proofs.ReductionDsl.OpQuery.withOpQ (withAtomicSmp I)
        (Computational.Proofs.ReductionDsl.OpQuery.TEmbed.mid
          (SessionPrim.sessPrimSpec ℓ Pt) W)
        (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt W C K Dh encPt encT decT lam)
        (Computational.Proofs.WordRAM.Session.Fig8Compile.ptStbl ℓ Pt W I))) Δ t}
    (heq : x = y) (hx : _) :
    Computational.Proofs.WordRAM.Compile.ReSamp.reSampC
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
      (Computational.Proofs.WordRAM.Session.Fig8Compile.dropSamplePtC x hx) =
    Computational.Proofs.WordRAM.Compile.ReSamp.reSampC
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
      (Computational.Proofs.WordRAM.Session.Fig8Compile.dropSamplePtC y (heq ▸ hx)) := by
  subst heq; rfl

private theorem liftReE_pair_unfold {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt]
    [Zero Pt] [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    {Δ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (ea : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ a)
    (eb : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Δ b)
    (hqf : Computational.Proofs.ReductionDsl.OpQuery.qFree
      (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (liftReX C K Dh encPt encT decT lam (.pair ea eb)) = false) :
    liftReE C K Dh encPt encT decT lam I hw0 (.pair ea eb) =
      .bind (liftReE C K Dh encPt encT decT lam I hw0 ea)
        (.bind (liftReE C K Dh encPt encT decT lam I hw0 eb).wk1
          (.ret (.pair (.var (.succ .zero)) (.var .zero)))) := by
  have h1 :
      Computational.Proofs.ReductionDsl.OpQuery.liftC (withAtomicSmp I)
        (Computational.Proofs.ReductionDsl.OpQuery.TEmbed.mid _ W)
        (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt W C K Dh encPt encT decT lam)
        (Computational.Proofs.WordRAM.Session.Fig8Compile.ptStbl ℓ Pt W I)
        (.ret (liftReX C K Dh encPt encT decT lam (.pair ea eb))) =
      .bind
        (Computational.Proofs.ReductionDsl.OpQuery.liftE (withAtomicSmp I)
          (Computational.Proofs.ReductionDsl.OpQuery.TEmbed.mid _ W)
          (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt W C K Dh encPt encT decT lam)
          (Computational.Proofs.WordRAM.Session.Fig8Compile.ptStbl ℓ Pt W I)
          (liftReX C K Dh encPt encT decT lam ea))
        (.bind
          (Computational.Proofs.ReductionDsl.OpQuery.liftE (withAtomicSmp I)
            (Computational.Proofs.ReductionDsl.OpQuery.TEmbed.mid _ W)
            (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt W C K Dh encPt encT decT lam)
            (Computational.Proofs.WordRAM.Session.Fig8Compile.ptStbl ℓ Pt W I)
            (liftReX C K Dh encPt encT decT lam eb)).wk1
          (.ret (.pair (.var (.succ .zero)) (.var .zero)))) := by
    change Computational.Proofs.ReductionDsl.OpQuery.guardQ
      (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (liftReX C K Dh encPt encT decT lam (.pair ea eb)) _ = _
    dsimp only [Computational.Proofs.ReductionDsl.OpQuery.guardQ]; rw [hqf]; rfl
  refine (dropReSamp_eq I hw0 h1 _).trans ?_
  dsimp only [Computational.Proofs.WordRAM.Session.Fig8Compile.dropSamplePtC,
    Computational.Proofs.WordRAM.Compile.ReSamp.reSampC]
  congr 1; congr 1
  exact LiftReTabledSOK.liftRe_rename_aux hw0 (fun _ v => .succ v) _ _ _

/-- Pair-lifting helper: build `SessOK` for `liftReE (.pair a b)` from `liftReE a` and `liftReE b`. -/
theorem SessOK.liftReE_pair {Δ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {P : Env Δ → Prop} {Qa : Env Δ → a.denote → Prop} {Qb : Env Δ → b.denote → Prop}
    {Ba Bb : ℕ} (ea : Expr FOps Δ a) (eb : Expr FOps Δ b)
    (ha : SO P (LRe ea) Qa Ba) (hb : SO P (LRe eb) Qb Bb) :
    SO P (LRe (.pair ea eb)) (fun ρ p => Qa ρ p.1 ∧ Qb ρ p.2) (Ba + Bb) := by
  by_cases hq : LiftQFree (W := W) C K Dh encPt encT decT lam ea ∧
      LiftQFree (W := W) C K Dh encPt encT decT lam eb
  · have hqp : LiftQFree (W := W) C K Dh encPt encT decT lam (.pair ea eb) := by
      change (Computational.Proofs.ReductionDsl.OpQuery.qFree _
        (liftReX C K Dh encPt encT decT lam ea) &&
        Computational.Proofs.ReductionDsl.OpQuery.qFree _
        (liftReX C K Dh encPt encT decT lam eb)) = true
      exact Bool.and_eq_true_iff.mpr hq
    rw [liftReE, liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 (.pair ea eb) hqp]
    have ha' : SO P (.ret (liftReX C K Dh encPt encT decT lam ea)) Qa Ba := by
      simpa only [liftReE, liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 ea hq.1] using ha
    have hb' : SO P (.ret (liftReX C K Dh encPt encT decT lam eb)) Qb Bb := by
      simpa only [liftReE, liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 eb hq.2] using hb
    exact SessOK.ret A Wd
      (fun ρ hp hρ => ⟨(SessOK.ret_dest ha' ρ hp hρ).1, (SessOK.ret_dest hb' ρ hp hρ).1⟩)
      (fun ρ hp hρ => ⟨(SessOK.ret_dest ha' ρ hp hρ).2.2, (SessOK.ret_dest hb' ρ hp hρ).2.2⟩)
      (fun ρ hp hρ =>
        Nat.add_le_add (SessOK.ret_dest ha' ρ hp hρ).2.1 (SessOK.ret_dest hb' ρ hp hρ).2.1)
  · have hqf' : Computational.Proofs.ReductionDsl.OpQuery.qFree
        (Computational.Proofs.ReductionDsl.OpQuerySess.sessTblL ℓ Pt W C K Dh encPt encT decT lam)
        (liftReX C K Dh encPt encT decT lam (.pair ea eb)) = false := by
      refine Bool.eq_false_iff.mpr fun hqp => hq ?_
      change (Computational.Proofs.ReductionDsl.OpQuery.qFree _
        (liftReX C K Dh encPt encT decT lam ea) &&
        Computational.Proofs.ReductionDsl.OpQuery.qFree _
        (liftReX C K Dh encPt encT decT lam eb)) = true at hqp
      exact Bool.and_eq_true_iff.mp hqp
    rw [liftReE_pair_unfold I hw0 ea eb hqf']
    have hb' := (LiftReTabledSOK.SessOK.wk1 hb).conseq
      (P' := fun ρ' : Env (a :: Δ) => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (fun _ h => h.1) (fun _ _ _ h => h) le_rfl
    exact (SessOK.bind ha (SessOK.bind hb' (SessOK.ret A Wd (B := 0)
      (fun _ _ _ => by simp [exprFitsW])
      (fun ρ'' hp _ => by rcases ρ'' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨hp.1.2, hp.2⟩)
      (fun _ _ _ => Nat.zero_le _)))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- Non-`qFree` `.ite b c d` rule for `SubstOK` with branch-`max` bound `Bb + max Bc Bd`. -/
theorem SubstOK.iteE {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr FOps Δ u} {rExpr : Expr FOps Δ rStTy}
    {P : Env Δ → Prop} {Qb : Env Δ → Bool → Prop}
    {Q : Env Δ → (Ty.prod t rStTy).denote → Prop} {Bb Bc Bd : ℕ}
    {b : Expr FOps Γ .bool} {c d : Comp FOps I₁ Γ t}
    (hb : SO P (LRe (substExpr envMap b)) Qb Bb)
    (hc : Sub envMap rExpr (fun ρ => P ρ ∧ Qb ρ true) c Q Bc)
    (hd : Sub envMap rExpr (fun ρ => P ρ ∧ Qb ρ false) d Q Bd) :
    Sub envMap rExpr P (.ite b c d) Q (Bb + max Bc Bd) :=
  .direct (SessOK.liftRe_ite_any (substExpr envMap b) hb hc.sessOK hd.sessOK)

/-- Non-`qFree` `.caseOpt e n s` rule for `SubstOK` with branch-`max` bound `Be + max Bn Bs`. -/
theorem SubstOK.caseOptE {Γ Δ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr FOps Δ u} {rExpr : Expr FOps Δ rStTy}
    {P : Env Δ → Prop} {Qe : Env Δ → Option a.denote → Prop}
    {Q : Env Δ → (Ty.prod t rStTy).denote → Prop} {Be Bn Bs : ℕ}
    {e : Expr FOps Γ (.opt a)} {n : Comp FOps I₁ Γ t} {s : Comp FOps I₁ (a :: Γ) t}
    (he : SO P (LRe (substExpr envMap e)) Qe Be)
    (hn : Sub envMap rExpr (fun ρ => P ρ ∧ Qe ρ none) n Q Bn)
    (hs : Sub (liftEnv1 envMap) (exprWk1 rExpr)
      (fun ρ' : Env (a :: Δ) => P (envTl ρ') ∧ Qe (envTl ρ') (some (envHd ρ'))) s
      (fun ρ' y => Q (envTl ρ') y) Bs) :
    Sub envMap rExpr P (.caseOpt e n s) Q (Be + max Bn Bs) :=
  .direct (SessOK.liftRe_caseOpt_any (substExpr envMap e) he hn.sessOK hs.sessOK)

/-- Non-`qFree` `.caseSum e l r` rule for `SubstOK` with branch-`max` bound `Be + max Bl Br`. -/
theorem SubstOK.caseSumE {Γ Δ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr FOps Δ u} {rExpr : Expr FOps Δ rStTy}
    {P : Env Δ → Prop} {Qe : Env Δ → (a.denote ⊕ b.denote) → Prop}
    {Q : Env Δ → (Ty.prod t rStTy).denote → Prop} {Be Bl Br : ℕ}
    {e : Expr FOps Γ (.sum a b)} {l : Comp FOps I₁ (a :: Γ) t} {r : Comp FOps I₁ (b :: Γ) t}
    (he : SO P (LRe (substExpr envMap e)) Qe Be)
    (hl : Sub (liftEnv1 envMap) (exprWk1 rExpr)
      (fun ρ' : Env (a :: Δ) => P (envTl ρ') ∧ Qe (envTl ρ') (.inl (envHd ρ'))) l
      (fun ρ' y => Q (envTl ρ') y) Bl)
    (hr : Sub (liftEnv1 envMap) (exprWk1 rExpr)
      (fun ρ' : Env (b :: Δ) => P (envTl ρ') ∧ Qe (envTl ρ') (.inr (envHd ρ'))) r
      (fun ρ' y => Q (envTl ρ') y) Br) :
    Sub envMap rExpr P (.caseSum e l r) Q (Be + max Bl Br) :=
  .direct (SessOK.liftRe_caseSum_any (substExpr envMap e) he hl.sessOK hr.sessOK)

/-- Non-`qFree` `.sample s e` rule for `SubstOK`. -/
theorem SubstOK.sampleE {Γ Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr FOps Δ u} {rExpr : Expr FOps Δ rStTy}
    {P : Env Δ → Prop} (s : I₁.smp.Samp)
    {Q : Env Δ → (Ty.prod (I₁.smp.sTy s) rStTy).denote → Prop} {Bs Br : ℕ}
    {e : Expr FOps Γ (I₁.smp.sDom s)} (Qs : Env Δ → (I₁.smp.sTy s).denote → Prop)
    (hs : SO P (LRc (mapSamp s (substExpr envMap e))) Qs Bs)
    (hr : SO (fun ρ' : Env (I₁.smp.sTy s :: Δ) => P (envTl ρ') ∧ Qs (envTl ρ') (envHd ρ'))
      (LRe (.pair (.var .zero) (exprWk1 rExpr))) (fun ρ' y => Q (envTl ρ') y) Br) :
    Sub envMap rExpr P (.sample s e) Q (Bs + Br) :=
  .direct (SessOK.liftRe_bind hs hr)

/-- Non-`qFree` `.query g e` rule for `SubstOK`. -/
theorem SubstOK.queryE {Γ Δ : List (Ty (atomicSig ℓ Pt))}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr FOps Δ u} {rExpr : Expr FOps Δ rStTy}
    {P : Env Δ → Prop} (g : I₁.Tag)
    {Q : Env Δ → (Ty.prod (I₁.cod g) rStTy).denote → Prop} {Be Bq : ℕ}
    {e : Expr FOps Γ (I₁.dom g)}
    (QPre : (I₁.dom g).denote → rStTy.denote → Prop)
    (QPost : (I₁.dom g).denote → rStTy.denote → (Ty.prod (I₁.cod g) rStTy).denote → Prop)
    (he : SO P (LRe (.pair (substExpr envMap e) rExpr)) (fun _ v => QPre v.1 v.2) Be)
    (hcall : SO (fun ρ : Env [I₁.dom g, rStTy] => QPre (envHd ρ) (envHd (envTl ρ)))
      (LRc (qImpl g)) (fun ρ y => QPost (envHd ρ) (envHd (envTl ρ)) y) Bq)
    (hpost : ∀ ρ x r y, P ρ → QPre x r → QPost x r y → Q ρ y) :
    Sub envMap rExpr P (.query g e) Q (Be + Bq) :=
  .direct (SessOK.liftRe_bind he
    ((SessOK.liftRe_callBinary (Δ := Δ) hcall).conseq
      (fun ρ' h => by rcases ρ' with _ | ⟨v, ρ⟩; exact h.2)
      (fun ρ' y h hy => by rcases ρ' with _ | ⟨v, ρ⟩; exact hpost ρ v.1 v.2 y h.1 h.2 hy) le_rfl))

/-- Non-`qFree` `.iter n e body` rule for `SubstOK`. -/
theorem SubstOK.iterE {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr FOps Δ u} {rExpr : Expr FOps Δ rStTy}
    {P : Env Δ → Prop} (n : ℕ) {e : Expr FOps Γ t} {body : Comp FOps I₁ (t :: Γ) t}
    (Inv : Env Δ → ℕ → (Ty.prod t rStTy).denote → Prop) {Be Bb : ℕ} (hn : Fits w n)
    (he : SO P (LRe (.pair (substExpr envMap e) rExpr)) (fun ρ v => Inv ρ 0 v) Be)
    (hb : ∀ j < n, Sub (liftEnvFst envMap) (.snd (.var .zero))
      (fun ρ' : Env (.prod t rStTy :: Δ) => P (envTl ρ') ∧ Inv (envTl ρ') j (envHd ρ')) body
      (fun ρ' y => Inv (envTl ρ') (j + 1) y) Bb) :
    Sub envMap rExpr P (.iter n e body) (fun ρ y => Inv ρ n y) (Be + n * Bb) :=
  .direct (SessOK.liftRe_iter_any n (.pair (substExpr envMap e) rExpr) Inv hn he
    fun j hj => (hb j hj).sessOK)

/-- Non-`qFree` `.foldM Kc l z f` rule for `SubstOK`. -/
theorem SubstOK.foldME {Γ Δ : List (Ty (atomicSig ℓ Pt))} {a u : Ty (atomicSig ℓ Pt)}
    {envMap : ∀ ⦃u⦄, Var Γ u → Expr FOps Δ u} {rExpr : Expr FOps Δ rStTy}
    {P : Env Δ → Prop} (Kc : ℕ) {l : Expr FOps Γ (.list a)} {z : Expr FOps Γ u}
    {f : Comp FOps I₁ (a :: u :: Γ) u}
    (ElemOK : Env Δ → a.denote → Prop) (Inv : Env Δ → ℕ → (Ty.prod u rStTy).denote → Prop)
    {Bl Bz Bf : ℕ} (hK : Fits w Kc)
    (hl : SO P (LRe (substExpr envMap l)) (fun ρ lv => ∀ x ∈ lv.take Kc, ElemOK ρ x) Bl)
    (hz : SO P (LRe (.pair (substExpr envMap z) rExpr)) (fun ρ zv => Inv ρ 0 zv) Bz)
    (hf : ∀ j < Kc, Sub (liftEnvFold envMap) (.snd (.var (.succ .zero)))
      (fun ρ' : Env (a :: .prod u rStTy :: Δ) => P (envTl (envTl ρ')) ∧
        ElemOK (envTl (envTl ρ')) (envHd ρ') ∧ Inv (envTl (envTl ρ')) j (envHd (envTl ρ')))
      f (fun ρ' y => Inv (envTl (envTl ρ')) (j + 1) y) Bf) :
    Sub envMap rExpr P (.foldM Kc l z f)
      (fun ρ y => ∃ m ≤ Kc, Inv ρ m y) (Bl + Bz + Kc * Bf) :=
  .direct (SessOK.liftRe_foldM_any Kc (substExpr envMap l) (.pair (substExpr envMap z) rExpr)
    ElemOK Inv hK hl hz fun j hj => (hf j hj).sessOK)

end NonQFreeSubst

/-! ## 2. Sampler Certificates: `liftBaseSamp` and `fsMultiSampMacro` -/

section Samplers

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
local notation "FsR" =>
  reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt))
    (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)

/-- Lifted `SessOK` for `liftBaseSamp s e` (`bool`, `index N`, `bv128`, `bv256`, `bv512`) inside
the single-session `fsaeadHeaderIface ℓ Pt`. -/
theorem SessOK.liftBaseSamp_ok
    {Af : AnsPred FsR} {Wdf : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) FsR}
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (s : UniformSamplerTag AtomicBaseUnif) (e : Expr FOps Γ .unit)
    {Qe : Env Γ → Unit → Prop} {Q : Env Γ → ((atomicBaseSamplers ℓ Pt).sTy s).denote → Prop}
    {Be Bs : ℕ}
    (he : SessOK w enc Af Wdf P
      (liftReE C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 e) Qe Be)
    (hs : match s with
      | .bool =>
        (∀ ρ, P ρ → EnvFitsW w enc ρ → Wdf.s UniformSamplerTag.bool () ≤ Bs) ∧
        (∀ ρ, P ρ → EnvFitsW w enc ρ → Qe ρ () →
          ∀ y ∈ support ((FsR).smp.samp UniformSamplerTag.bool ()), ValFitsW w enc .bool y ∧ Q ρ y)
      | .index N =>
        (∀ ρ, P ρ → EnvFitsW w enc ρ → Wdf.s (UniformSamplerTag.index N) () ≤ Bs) ∧
        (∀ ρ, P ρ → EnvFitsW w enc ρ → Qe ρ () →
          ∀ y ∈ support ((FsR).smp.samp (UniformSamplerTag.index N) ()),
            ValFitsW w enc .nat y ∧ Q ρ y)
      | .base .bv128 =>
        (∀ ρ, P ρ → EnvFitsW w enc ρ →
          Wdf.s (UniformSamplerTag.base AtomicBaseUnif.bv128) () ≤ Bs) ∧
        (∀ ρ, P ρ → EnvFitsW w enc ρ → Qe ρ () →
          ∀ y ∈ support ((FsR).smp.samp (UniformSamplerTag.base AtomicBaseUnif.bv128) ()),
            ValFitsW w enc (.base .bv128) y ∧ Q ρ y)
      | .base .bv256 =>
        (∀ ρ, P ρ → EnvFitsW w enc ρ →
          Wdf.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ Bs) ∧
        (∀ ρ, P ρ → EnvFitsW w enc ρ → Qe ρ () →
          ∀ y ∈ support ((FsR).smp.samp (UniformSamplerTag.base AtomicBaseUnif.bv256) ()),
            ValFitsW w enc (.base .bv256) y ∧ Q ρ y)
      | .base .bv512 =>
        (∀ ρ, P ρ → EnvFitsW w enc ρ →
          Wdf.s (UniformSamplerTag.base AtomicBaseUnif.bv512) () ≤ Bs) ∧
        (∀ ρ, P ρ → EnvFitsW w enc ρ → Qe ρ () →
          ∀ y ∈ support ((FsR).smp.samp (UniformSamplerTag.base AtomicBaseUnif.bv512) ()),
            ValFitsW w enc (.base .bv512) y ∧ Q ρ y)) :
    SessOK w enc Af Wdf P
      (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 (liftBaseSamp s e))
      Q (Be + Bs) := by
  rcases s with _ | N | (_ | _ | _)
  · exact SessOK.liftRe_sample_any UniformSamplerTag.bool e he hs
  · exact SessOK.liftRe_sample_any (UniformSamplerTag.index N) e he hs
  · exact SessOK.liftRe_sample_any (UniformSamplerTag.base AtomicUnifBase.bv128) e he hs
  · exact SessOK.liftRe_sample_any (UniformSamplerTag.base AtomicUnifBase.bv256) e he hs
  · exact SessOK.liftRe_sample_any (UniformSamplerTag.base AtomicUnifBase.bv512) e he hs

/-- Lifted `SessOK` for **all 6** `CKASamp` tags of `fsMultiSampMacro`. -/
theorem fsMultiSampMacro_subst_sessOK
    {rStTy : Ty (atomicSig ℓ Pt)}
    {qImpl : (g : FSHdrTag) → Comp FOps (withAtomicSmp I)
      [(fsaeadHeaderIface ℓ Pt).dom (toFsTag g) |>.prod .nat, rStTy]
      (.prod ((fsaeadHeaderIface ℓ Pt).cod (toFsTag g)) rStTy)}
    (qep qR B0 : ℕ) (sampBV : ProbComp (BitVec 256))
    {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
    (s : CKASamp) {Bbool Bbv Bpt : ℕ}
    (hBool : ∀ ρ, P ρ → EnvFitsW w enc ρ → Wd.s UniformSamplerTag.bool () ≤ Bbool)
    (hBv : ∀ ρ, P ρ → EnvFitsW w enc ρ →
      Wd.s (UniformSamplerTag.base AtomicBaseUnif.bv256) () ≤ Bbv ∧
      (∀ y ∈ support ((reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)).smp.samp
        (UniformSamplerTag.base AtomicBaseUnif.bv256) ()),
        ValFitsW w enc (.base .bv256) y))
    (hPt : ∀ ρ, P ρ → EnvFitsW w enc ρ →
      Wd.q (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) () ≤ Bpt ∧
      (∀ y, A (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) () y →
        ValFitsW w enc (.base .pt) y))
    (Q : Env Γ → (match s with | .bit => Bool | .i => Pt | _ => BitVec 256) → Prop)
    (hBoolQ : ∀ ρ (y : Bool), P ρ → EnvFitsW w enc ρ → ∀ hs : s = .bit, Q ρ (hs ▸ y))
    (hBvQ : ∀ ρ (y : BitVec 256), P ρ → EnvFitsW w enc ρ →
      (∀ hs : s = .kr, Q ρ (hs ▸ y)) ∧ (∀ hs : s = .kc, Q ρ (hs ▸ y)) ∧
      (∀ hs : s = .ccoins, Q ρ (hs ▸ y)) ∧ (∀ hs : s = .k, Q ρ (hs ▸ y)))
    (hPtQ : ∀ ρ (y : Pt), P ρ → EnvFitsW w enc ρ →
      A (Sum.inr (Sum.inl ⟨UniformSamplerTag.base AtomicUnifBase.pt, rfl⟩)) () y →
      ∀ hs : s = .i, Q ρ (hs ▸ y)) :
    let tag : UniformSamplerTag AtomicUnifBase := match s with
      | .bit => UniformSamplerTag.bool
      | .kr | .kc | .ccoins | .k => UniformSamplerTag.base AtomicUnifBase.bv256
      | .i => UniformSamplerTag.base AtomicUnifBase.pt
    let Bs := match s with
      | .bit => Bbool
      | .kr | .kc | .ccoins | .k => Bbv
      | .i => Bpt
    SessOK w enc A Wd P
      (liftReC C K Dh encPt encT decT lam I hw0 (.sample (I := withAtomicSmp I) tag .unit))
      (fun ρ y => by cases s <;> exact Q ρ y) Bs := by
  have _ := (qep, qR, B0, sampBV, qImpl)
  have mkBv : ∀ (Q' : Env Γ → BitVec 256 → Prop),
      (∀ ρ y, P ρ → EnvFitsW w enc ρ → Q' ρ y) →
      SessOK w enc A Wd P (liftReC C K Dh encPt encT decT lam I hw0
        (.sample (I := withAtomicSmp I) (UniformSamplerTag.base AtomicUnifBase.bv256) .unit))
        Q' Bbv := fun Q' hQ' =>
    (SessOK.liftRe_sample_bv256 (Be := 0) .unit rfl
      (fun ρ hp hρ => ⟨by simp [exprFitsW], Nat.zero_le _, (hBv ρ hp hρ).1⟩)
      (fun ρ hp hρ y hy => ⟨(hBv ρ hp hρ).2 y hy, hQ' ρ y hp hρ⟩)).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
  cases s with
  | bit =>
    exact (SessOK.liftRe_sample_bool (Be := 0) .unit rfl
      (fun ρ hp hρ => ⟨by simp [exprFitsW], Nat.zero_le _, hBool ρ hp hρ⟩)
      (fun ρ hp hρ y _ => ⟨trivial, hBoolQ ρ y hp hρ rfl⟩)).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by dsimp only; omega)
  | kr => exact mkBv _ fun ρ y hp hρ => (hBvQ ρ y hp hρ).1 rfl
  | kc => exact mkBv _ fun ρ y hp hρ => (hBvQ ρ y hp hρ).2.1 rfl
  | ccoins => exact mkBv _ fun ρ y hp hρ => (hBvQ ρ y hp hρ).2.2.1 rfl
  | k => exact mkBv _ fun ρ y hp hρ => (hBvQ ρ y hp hρ).2.2.2 rfl
  | i =>
    exact (SessOK.liftRe_sample_pt (Be := 0) .unit rfl
      (fun ρ hp hρ => ⟨by simp [exprFitsW], Nat.zero_le _, (hPt ρ hp hρ).1⟩)
      (fun ρ hp hρ y hy => ⟨(hPt ρ hp hρ).2 y hy, hPtQ ρ y hp hρ hy rfl⟩)).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by dsimp only; omega)

end Samplers

/-! ## 3. `SubstSrcOK` (`compilePureAuxComp` Source-Level Derivation Under `substQueryComp`) -/

section SubstSrc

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
  {S₁ : Sig} {O₁ : Ops S₁} {ι₁ : Type} {T₁ : OracleSpec ι₁}
  {I₁ : Iface S₁ T₁} {I₂ : Iface (atomicSig ℓ Pt) T₁} {auxT rStTy : Ty (atomicSig ℓ Pt)}

local notation "FOps" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "SO" => SessOK w enc A Wd
local notation "LRe" => liftReE C K Dh encPt encT decT lam I hw0

variable (K decT hw0 enc A Wd) in
/-- Source-level derivation over `compilePureAuxComp M c` threaded through `substQueryComp`. -/
inductive SubstSrcOK
    (M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ FOps I₁ I₂ auxT)
    (mapSamp : ∀ (s : I₂.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr FOps Δ (I₂.smp.sDom s) → Comp FOps (withAtomicSmp I) Δ (I₂.smp.sTy s))
    (qImpl : (g : I₂.Tag) → Comp FOps (withAtomicSmp I) [I₂.dom g, rStTy] (.prod (I₂.cod g) rStTy)) :
    {Γ : List (Ty S₁)} → {Δ : List (Ty (atomicSig ℓ Pt))} → {t : Ty S₁} →
      (∀ ⦃u⦄, Var (mapCtx M.fSort auxT Γ) u → Expr FOps Δ u) → Expr FOps Δ rStTy →
      (Env Δ → Prop) → Comp O₁ I₁ Γ t →
      (Env Δ → (Ty.prod (mapTy M.fSort t) rStTy).denote → Prop) → ℕ → Prop
  | ret {Γ : List (Ty S₁)} {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty S₁}
      {envMap : ∀ ⦃u⦄, Var (mapCtx M.fSort auxT Γ) u → Expr FOps Δ u} {rExpr : Expr FOps Δ rStTy}
      {P : Env Δ → Prop} {Q : Env Δ → (Ty.prod (mapTy M.fSort t) rStTy).denote → Prop}
      {B : ℕ} {e : Expr O₁ Γ t} :
      SO P (LRe (.pair (substExpr envMap (compilePureAuxExpr M e)) rExpr)) Q B →
      SubstSrcOK M mapSamp qImpl envMap rExpr P (.ret e) Q B
  | bind {Γ Δ a b envMap rExpr P Qb Bc Bk} {c : Comp O₁ I₁ Γ a} {k : Comp O₁ I₁ (a :: Γ) b}
      (Qa : Env Δ → (Ty.prod (mapTy M.fSort a) rStTy).denote → Prop) :
      SubstSrcOK M mapSamp qImpl envMap rExpr P c Qa Bc →
      SubstSrcOK M mapSamp qImpl (Γ := a :: Γ) (liftEnvFst envMap) (.snd (.var .zero))
        (fun ρ' : Env (.prod (mapTy M.fSort a) rStTy :: Δ) =>
          P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) k (fun ρ' y => Qb (envTl ρ') y) Bk →
      SubstSrcOK M mapSamp qImpl envMap rExpr P (.bind c k) Qb (Bc + Bk)
  | ite {Γ : List (Ty S₁)} {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty S₁}
      {envMap : ∀ ⦃u⦄, Var (mapCtx M.fSort auxT Γ) u → Expr FOps Δ u} {rExpr : Expr FOps Δ rStTy}
      {P : Env Δ → Prop} {Qb : Env Δ → Bool → Prop}
      {Q : Env Δ → (Ty.prod (mapTy M.fSort t) rStTy).denote → Prop} {Bb Bc Bd : ℕ}
      {b : Expr O₁ Γ .bool} {c d : Comp O₁ I₁ Γ t} :
      SO P (LRe (substExpr envMap (compilePureAuxExpr M b))) Qb Bb →
      SubstSrcOK M mapSamp qImpl envMap rExpr (fun ρ => P ρ ∧ Qb ρ true) c Q Bc →
      SubstSrcOK M mapSamp qImpl envMap rExpr (fun ρ => P ρ ∧ Qb ρ false) d Q Bd →
      SubstSrcOK M mapSamp qImpl envMap rExpr P (.ite b c d) Q (Bb + max Bc Bd)
  | caseOpt {Γ Δ a t envMap rExpr P Qe Q Be Bn Bs}
      {e : Expr O₁ Γ (.opt a)} {n : Comp O₁ I₁ Γ t} {s : Comp O₁ I₁ (a :: Γ) t} :
      SO P (LRe (substExpr envMap (compilePureAuxExpr M e))) Qe Be →
      SubstSrcOK M mapSamp qImpl envMap rExpr (fun ρ => P ρ ∧ Qe ρ none) n Q Bn →
      SubstSrcOK M mapSamp qImpl (Γ := a :: Γ) (liftEnv1 envMap) (exprWk1 rExpr)
        (fun ρ' : Env (mapTy M.fSort a :: Δ) => P (envTl ρ') ∧ Qe (envTl ρ') (some (envHd ρ'))) s
        (fun ρ' y => Q (envTl ρ') y) Bs →
      SubstSrcOK M mapSamp qImpl envMap rExpr P (.caseOpt e n s) Q (Be + max Bn Bs)
  | caseSum {Γ Δ a b t envMap rExpr P Qe Q Be Bl Br}
      {e : Expr O₁ Γ (.sum a b)} {l : Comp O₁ I₁ (a :: Γ) t} {r : Comp O₁ I₁ (b :: Γ) t} :
      SO P (LRe (substExpr envMap (compilePureAuxExpr M e))) Qe Be →
      SubstSrcOK M mapSamp qImpl (Γ := a :: Γ) (liftEnv1 envMap) (exprWk1 rExpr)
        (fun ρ' : Env (mapTy M.fSort a :: Δ) => P (envTl ρ') ∧ Qe (envTl ρ') (.inl (envHd ρ'))) l
        (fun ρ' y => Q (envTl ρ') y) Bl →
      SubstSrcOK M mapSamp qImpl (Γ := b :: Γ) (liftEnv1 envMap) (exprWk1 rExpr)
        (fun ρ' : Env (mapTy M.fSort b :: Δ) => P (envTl ρ') ∧ Qe (envTl ρ') (.inr (envHd ρ'))) r
        (fun ρ' y => Q (envTl ρ') y) Br →
      SubstSrcOK M mapSamp qImpl envMap rExpr P (.caseSum e l r) Q (Be + max Bl Br)
  | sample {Γ Δ envMap rExpr} {P : Env Δ → Prop} (s : I₁.smp.Samp) {e : Expr O₁ Γ (I₁.smp.sDom s)}
      (Qa : Env Δ → (Ty.prod (mapTy M.fSort (I₁.smp.sDom s)) rStTy).denote → Prop)
      {Q : Env Δ → (Ty.prod (mapTy M.fSort (I₁.smp.sTy s)) rStTy).denote → Prop} {Be Bs : ℕ} :
      SO P (LRe (.pair (substExpr envMap (compilePureAuxExpr M e)) rExpr)) Qa Be →
      SubstOK K decT hw0 enc A Wd mapSamp qImpl (liftEnvFst envMap) (.snd (.var .zero))
        (fun ρ' : Env (.prod (mapTy M.fSort (I₁.smp.sDom s)) rStTy :: Δ) =>
          P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
        (callMacroAux M.fSort auxT Γ (M.sampMacro s)) (fun ρ' y => Q (envTl ρ') y) Bs →
      SubstSrcOK M mapSamp qImpl envMap rExpr P (.sample s e) Q (Be + Bs)
  | query {Γ Δ envMap rExpr} {P : Env Δ → Prop} (g : I₁.Tag) {e : Expr O₁ Γ (I₁.dom g)}
      (Qa : Env Δ → (Ty.prod (mapTy M.fSort (I₁.dom g)) rStTy).denote → Prop)
      {Q : Env Δ → (Ty.prod (mapTy M.fSort (I₁.cod g)) rStTy).denote → Prop} {Be Bq : ℕ} :
      SO P (LRe (.pair (substExpr envMap (compilePureAuxExpr M e)) rExpr)) Qa Be →
      SubstOK K decT hw0 enc A Wd mapSamp qImpl (liftEnvFst envMap) (.snd (.var .zero))
        (fun ρ' : Env (.prod (mapTy M.fSort (I₁.dom g)) rStTy :: Δ) =>
          P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
        (callMacroAux M.fSort auxT Γ (M.queryMacro g)) (fun ρ' y => Q (envTl ρ') y) Bq →
      SubstSrcOK M mapSamp qImpl envMap rExpr P (.query g e) Q (Be + Bq)
  | iter {Γ Δ t envMap rExpr} {P : Env Δ → Prop} {n : ℕ}
      {e : Expr O₁ Γ t} {body : Comp O₁ I₁ (t :: Γ) t}
      {Inv : Env Δ → ℕ → (Ty.prod (mapTy M.fSort t) rStTy).denote → Prop} {Be Bb : ℕ} :
      Fits w n →
      SO P (LRe (.pair (substExpr envMap (compilePureAuxExpr M e)) rExpr))
        (fun ρ v => Inv ρ 0 v) Be →
      (∀ j < n, SubstSrcOK M mapSamp qImpl (Γ := t :: Γ) (liftEnvFst envMap) (.snd (.var .zero))
        (fun ρ' : Env (.prod (mapTy M.fSort t) rStTy :: Δ) =>
          P (envTl ρ') ∧ Inv (envTl ρ') j (envHd ρ'))
        body (fun ρ' y => Inv (envTl ρ') (j + 1) y) Bb) →
      SubstSrcOK M mapSamp qImpl envMap rExpr P (.iter n e body) (fun ρ y => Inv ρ n y)
        (Be + n * Bb)
  | foldM {Γ Δ a u envMap rExpr} {P : Env Δ → Prop} {Kc : ℕ}
      {l : Expr O₁ Γ (.list a)} {z : Expr O₁ Γ u} {f : Comp O₁ I₁ (a :: u :: Γ) u}
      {ElemOK : Env Δ → (mapTy M.fSort a).denote → Prop}
      {Inv : Env Δ → ℕ → (Ty.prod (mapTy M.fSort u) rStTy).denote → Prop} {Bl Bz Bf : ℕ} :
      Fits w Kc →
      SO P (LRe (substExpr envMap (compilePureAuxExpr M l)))
        (fun ρ lv => ∀ x ∈ lv.take Kc, ElemOK ρ x) Bl →
      SO P (LRe (.pair (substExpr envMap (compilePureAuxExpr M z)) rExpr))
        (fun ρ zv => Inv ρ 0 zv) Bz →
      (∀ j < Kc, SubstSrcOK M mapSamp qImpl (Γ := a :: u :: Γ) (liftEnvFold envMap)
        (.snd (.var (.succ .zero)))
        (fun ρ' : Env (mapTy M.fSort a :: .prod (mapTy M.fSort u) rStTy :: Δ) =>
          P (envTl (envTl ρ')) ∧ ElemOK (envTl (envTl ρ')) (envHd ρ') ∧
            Inv (envTl (envTl ρ')) j (envHd (envTl ρ')))
        f (fun ρ' y => Inv (envTl (envTl ρ')) (j + 1) y) Bf) →
      SubstSrcOK M mapSamp qImpl envMap rExpr P (.foldM Kc l z f)
        (fun ρ y => ∃ m ≤ Kc, Inv ρ m y) (Bl + Bz + Kc * Bf)
  | direct {Γ : List (Ty S₁)} {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty S₁}
      {envMap : ∀ ⦃u⦄, Var (mapCtx M.fSort auxT Γ) u → Expr FOps Δ u} {rExpr : Expr FOps Δ rStTy}
      {P : Env Δ → Prop} {c : Comp O₁ I₁ Γ t}
      {Q : Env Δ → (Ty.prod (mapTy M.fSort t) rStTy).denote → Prop} {B : ℕ} :
      SubstOK K decT hw0 enc A Wd mapSamp qImpl envMap rExpr P (compilePureAuxComp M c) Q B →
      SubstSrcOK M mapSamp qImpl envMap rExpr P c Q B
  | conseq {Γ : List (Ty S₁)} {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty S₁}
      {envMap : ∀ ⦃u⦄, Var (mapCtx M.fSort auxT Γ) u → Expr FOps Δ u} {rExpr : Expr FOps Δ rStTy}
      {P P' : Env Δ → Prop} {c : Comp O₁ I₁ Γ t}
      {Q Q' : Env Δ → (Ty.prod (mapTy M.fSort t) rStTy).denote → Prop} {B B' : ℕ} :
      SubstSrcOK M mapSamp qImpl envMap rExpr P c Q B →
      (∀ ρ, P' ρ → P ρ) → (∀ ρ y, P' ρ → Q ρ y → Q' ρ y) → B ≤ B' →
      SubstSrcOK M mapSamp qImpl envMap rExpr P' c Q' B'

/-- Soundness of `SubstSrcOK` → `SubstOK` on `compilePureAuxComp M c`. -/
theorem SubstSrcOK.substOK
    {M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ FOps I₁ I₂ auxT}
    {mapSamp : ∀ (s : I₂.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr FOps Δ (I₂.smp.sDom s) → Comp FOps (withAtomicSmp I) Δ (I₂.smp.sTy s)}
    {qImpl : (g : I₂.Tag) → Comp FOps (withAtomicSmp I) [I₂.dom g, rStTy] (.prod (I₂.cod g) rStTy)}
    {Γ : List (Ty S₁)} {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty S₁}
    {envMap : ∀ ⦃u⦄, Var (mapCtx M.fSort auxT Γ) u → Expr FOps Δ u} {rExpr : Expr FOps Δ rStTy}
    {P : Env Δ → Prop} {c : Comp O₁ I₁ Γ t}
    {Q : Env Δ → (Ty.prod (mapTy M.fSort t) rStTy).denote → Prop} {B : ℕ}
    (h : SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl envMap rExpr P c Q B) :
    SubstOK K decT hw0 enc A Wd mapSamp qImpl envMap rExpr P (compilePureAuxComp M c) Q B := by
  induction h with
  | ret he => exact SubstOK.retE he
  | bind Qa _ _ ihc ihk => exact .bind Qa ihc ihk
  | ite hb _ _ ihc ihd => exact SubstOK.iteE hb ihc ihd
  | caseOpt he _ _ ihn ihs => exact SubstOK.caseOptE he ihn ihs
  | caseSum he _ _ ihl ihr => exact SubstOK.caseSumE he ihl ihr
  | sample _ Qa he hs => exact .bind Qa (SubstOK.retE he) hs
  | query _ Qa he hq => exact .bind Qa (SubstOK.retE he) hq
  | iter hn he _ ih => exact SubstOK.iterE _ _ hn he ih
  | foldM hK hl hz _ ihf => exact SubstOK.foldME _ _ _ hK hl hz ihf
  | direct h => exact h
  | conseq _ hP hQ hB ih => exact .conseq ih hP hQ hB

/-- Direct `SessOK` extraction from `SubstSrcOK`. -/
theorem SubstSrcOK.sessOK
    {M : PureAuxBundle S₁ (atomicSig ℓ Pt) O₁ FOps I₁ I₂ auxT}
    {mapSamp : ∀ (s : I₂.smp.Samp) {Δ : List (Ty (atomicSig ℓ Pt))},
      Expr FOps Δ (I₂.smp.sDom s) → Comp FOps (withAtomicSmp I) Δ (I₂.smp.sTy s)}
    {qImpl : (g : I₂.Tag) → Comp FOps (withAtomicSmp I) [I₂.dom g, rStTy] (.prod (I₂.cod g) rStTy)}
    {Γ : List (Ty S₁)} {Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty S₁}
    {envMap : ∀ ⦃u⦄, Var (mapCtx M.fSort auxT Γ) u → Expr FOps Δ u} {rExpr : Expr FOps Δ rStTy}
    {P : Env Δ → Prop} {c : Comp O₁ I₁ Γ t}
    {Q : Env Δ → (Ty.prod (mapTy M.fSort t) rStTy).denote → Prop} {B : ℕ}
    (h : SubstSrcOK K decT hw0 enc A Wd M mapSamp qImpl envMap rExpr P c Q B) :
    SO P (liftReC C K Dh encPt encT decT lam I hw0
      (substQueryComp mapSamp qImpl envMap rExpr (compilePureAuxComp M c))) Q B :=
  h.substOK.sessOK

end SubstSrc

end Computational.Proofs.WordRAM.Session.RouterSubstExt
