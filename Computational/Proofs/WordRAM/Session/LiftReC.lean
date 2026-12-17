/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.Fig8Compile  -- proof-setup: allow-public-import sessBaseIface, sessReSampFn, and withAtomicSmp appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8LiftSOK  -- proof-setup: allow-public-import SessOK appears in SessOK.of_sokd
public import Computational.Proofs.WordRAM.Session.SessLiftSOK  -- proof-setup: allow-public-import SOKD, sessGateHooks, sessDynKit, and sessBigL appear in SessOK.of_sokd
import Computational.Proofs.WordRAM.Session.Fig8AstOps

/-!
# Shared `SessOK.of_sokd` Bridge & `liftReC` / `liftReE` Renaming Algebra (`Session/LiftReC`)

**Not trusted.** Provides `SessOK.of_sokd`, `liftReC`/`liftReE` and their renaming commutation,
plus `exprOps_renameM`/`compOps_renameM`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMMacros)
open ReductionDsl (Comp Env Expr Iface Ops Sig Ty Var atomicFig8Ops atomicSessionOps atomicSig
  liftRen)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.LiftReC

open Computational.Proofs.ReductionDsl.CostAlg.CompSites (compSum)
open Computational.Proofs.ReductionDsl.OpQuery (OpQ OpQTbl SampQTbl TEmbed guardQ liftC liftE
  qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps)
open Computational.Proofs.WordRAM.Compile.GsuppFiniteA (GsuppFiniteAll)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv EnvSat OpHooks Sat Shp)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Form1.SokD (SOKD)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8AstOps (sessDynKit)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC inlOpsC inlOpsE isSamplePt
  noSamp noSamplePt_liftC ptStbl sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (dynX_sess_le_of_sokd sessBigL
  sessGateHooks)

/-- Direct bridge from `SokD.SOKD` at `sessGateHooks` to `Fig8LiftSOK.SessOK` on `sessDynKit`. -/
theorem SessOK.of_sokd {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hw64 : 64 ≤ w) (hw192 : w ≤ 192)
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K_ml : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
    {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} (M : RAMMacros)
    {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega)))}
    (hfin : GsuppFiniteAll (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega))) A)
    (qc : Computational.Proofs.WordRAM.Compile.ExtAssembleC.QueryCode
      (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I))
    (L G Nb K : ℕ)
    (wq : (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I).Tag → ℕ)
    (H : OpHooks (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam))
    (hH : H.Sound (aEnc ℓ Pt))
    (PG : (t : Ty (atomicSig ℓ Pt)) → Shp t → Prop)
    (hq : ∀ g (sh : Shp ((sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I).dom g)) v,
      Sat (aEnc ℓ Pt) _ sh v → PG _ sh → qc.XQ g v + 6 ≤ wq g)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop}
    {cm : Comp (atomicSessionOps ℓ Pt C K_ml Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega))) Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (ε : AEnv Γ) (U : Shp t)
    (hD : SOKD w (aEnc ℓ Pt) A (sessGateHooks w L G Nb K H) PG ε cm U)
    (hEnv : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → EnvSat (aEnc ℓ Pt) ε ρ)
    (hPost : ∀ ρ y, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Sat (aEnc ℓ Pt) t U y → Q ρ y)
    (hSum : compSum (sessBigL
      (reSampI (sessBaseIface ℓ Pt W C K_ml Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K_ml Dh encPt encT decT lam I w (by omega)))
      C K_ml Dh encPt encT decT lam L G Nb K wq) cm ≤ B) :
    SessOK w (aEnc ℓ Pt) A (sessDynKit hw64 hw192 M hfin qc).W P cm Q B where
  fits ρ hp hρ := (hD ρ (hEnv ρ hp hρ)).1.1
  post ρ hp hρ y hy := hPost ρ y hp hρ ((hD ρ (hEnv ρ hp hρ)).1.2 y hy)
  dyn ρ hp hρ :=
    (dynX_sess_le_of_sokd hw64 hw192 M hfin qc L G Nb K wq H hH PG hq cm ε U hD ρ
      (hEnv ρ hp hρ)).trans hSum

/-- Lifted session computation corresponding to `(reSampR f (liftSessBaseRed … (fig8ToSessOps …))).c`. -/
@[expose] def liftReC {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t) :
    Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) Γ t :=
  reSampC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
    (dropSamplePtC
      (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
        (inlOpsC (inlOpsC c)))
      (noSamplePt_liftC W I (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
        (inlOpsC (inlOpsC c))))

/-- Lifted session computation of a single `atomicFig8Ops` expression `e`. -/
@[expose] def liftReE {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t) :
    Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) Γ t :=
  liftReC C K Dh encPt encT decT lam I hw0 (.ret e)

theorem liftReC_bind {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ a)
    (k : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) (a :: Γ) b) :
    liftReC C K Dh encPt encT decT lam I hw0 (.bind c k) =
      .bind (liftReC C K Dh encPt encT decT lam I hw0 c)
        (liftReC C K Dh encPt encT decT lam I hw0 k) := rfl

theorem exprOps_renameM {S : Sig} {O : Ops S} (P : O.Op → Prop) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t),
      ExprOps P e → ExprOps P (e.renameM ξ) := by
  intro Γ Δ t ξ e; induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => intro _; trivial
  | mulK _ _ ih | divK _ _ ih | modK _ _ ih | not _ ih | fst _ ih | snd _ ih | inl _ ih
  | inr _ ih | some _ ih | len _ ih | tconst _ ih => intro h; exact ih _ h
  | add _ _ iha ihb | sub _ _ iha ihb | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb
  | pair _ _ iha ihb | letE _ _ iha ihb | cons _ _ iha ihb | take _ _ iha ihb
  | appendL _ _ _ iha ihb | findB _ _ _ iha ihb | anyB _ _ _ iha ihb | mapB _ _ _ iha ihb
  | tget _ _ iha ihb => rintro ⟨ha, hb⟩; exact ⟨iha _ ha, ihb _ hb⟩
  | ite _ _ _ ihc iha ihb | caseOpt _ _ _ ihc iha ihb | caseSum _ _ _ ihc iha ihb
  | foldrB _ _ _ _ ihc iha ihb | tset _ _ _ ihc iha ihb =>
    rintro ⟨hc, ha, hb⟩; exact ⟨ihc _ hc, iha _ ha, ihb _ hb⟩
  | op _ _ ih => rintro ⟨ho, ha⟩; exact ⟨ho, ih _ ha⟩

theorem compOps_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (P : O.Op → Prop) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      CompOps P c → CompOps P (c.renameM ξ) := by
  intro Γ Δ t ξ c; induction c generalizing Δ with
  | ret _ | sample _ _ | query _ _ => intro h; exact exprOps_renameM P _ _ h
  | bind _ _ ihc ihk => rintro ⟨hc, hk⟩; exact ⟨ihc _ hc, ihk _ hk⟩
  | ite _ _ _ ihc ihd | caseOpt _ _ _ ihc ihd | caseSum _ _ _ ihc ihd =>
    rintro ⟨hb, hc, hd⟩; exact ⟨exprOps_renameM P _ _ hb, ihc _ hc, ihd _ hd⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih =>
    rintro ⟨he, hb⟩; exact ⟨exprOps_renameM P _ _ he, ih _ hb⟩
  | consumeFirstM _ _ _ _ ih =>
    rintro ⟨hl, hp, hmk⟩; exact ⟨exprOps_renameM P _ _ hl, ih _ hp, exprOps_renameM P _ _ hmk⟩
  | foldM _ _ _ _ ih =>
    rintro ⟨hl, hz, hf⟩; exact ⟨exprOps_renameM P _ _ hl, exprOps_renameM P _ _ hz, ih _ hf⟩

private theorem dropSamplePtC_renameM {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} :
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

private theorem reSampC_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      reSampC f (c.renameM ξ) = (reSampC f c).renameM ξ := by
  intro Γ Δ t ξ c
  induction c generalizing Δ <;> simp only [Comp.renameM, reSampC, *] <;> rfl

private theorem inlOpsE_renameM {S : Sig} {O₁ O₂ : Ops S} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O₁ Γ t),
      inlOpsE (O₂ := O₂) (e.renameM ξ) = (inlOpsE (O₂ := O₂) e).renameM ξ := by
  intro Γ Δ t ξ e
  induction e generalizing Δ with
  | op o _ ih => exact congrArg (Expr.op (O := O₁.sum O₂) (Sum.inl o)) (ih ξ)
  | _ => simp only [Expr.renameM, inlOpsE, *]

private theorem inlOpsC_renameM {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O₁ I Γ t),
      inlOpsC (O₂ := O₂) (c.renameM ξ) = (inlOpsC (O₂ := O₂) c).renameM ξ := by
  intro Γ Δ t ξ c
  induction c generalizing Δ <;> simp only [Comp.renameM, inlOpsC, inlOpsE_renameM, *]

private theorem liftRen_comp {S : Sig} {Γ Δ Ε : List (Ty S)} {a : Ty S}
    (ξ₁ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (ξ₂ : ∀ ⦃u⦄, Var Δ u → Var Ε u) :
    (fun ⦃u⦄ (v : Var (a :: Γ) u) => liftRen ξ₂ (liftRen ξ₁ v)) =
      liftRen (fun ⦃_⦄ v => ξ₂ (ξ₁ v)) := by
  funext u v; cases v <;> rfl

private theorem expr_renameM_comp {S : Sig} {O : Ops S} :
    ∀ {Γ Δ Ε : List (Ty S)} {t : Ty S}
      (ξ₁ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (ξ₂ : ∀ ⦃u⦄, Var Δ u → Var Ε u) (e : Expr O Γ t),
      (e.renameM ξ₁).renameM ξ₂ = e.renameM (fun ⦃_⦄ v => ξ₂ (ξ₁ v)) := by
  intro Γ Δ Ε t ξ₁ ξ₂ e
  induction e generalizing Δ Ε <;> simp only [Expr.renameM, liftRen_comp, *]

private theorem comp_renameM_comp {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ Δ Ε : List (Ty S)} {t : Ty S}
      (ξ₁ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (ξ₂ : ∀ ⦃u⦄, Var Δ u → Var Ε u) (c : Comp O I Γ t),
      (c.renameM ξ₁).renameM ξ₂ = c.renameM (fun ⦃_⦄ v => ξ₂ (ξ₁ v)) := by
  intro Γ Δ Ε t ξ₁ ξ₂ c
  induction c generalizing Δ Ε <;> simp only [Comp.renameM, expr_renameM_comp, liftRen_comp, *]

private theorem qFree_renameM {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t),
      qFree tbl (e.renameM ξ) = qFree tbl e := by
  intro Γ Δ t ξ e
  induction e generalizing Δ <;> simp only [Expr.renameM, qFree, *]

private theorem guardQ_renameM {S : Sig} {O : Ops S} {ι' ι₀ : Type} {T' : OracleSpec ι'}
    {T₀ : OracleSpec ι₀} {I' : Iface S T₀} (tbl : OpQTbl O T')
    {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {e₁ : Expr O Δ t} {e₂ : Expr O Γ t} (he : e₁ = e₂.renameM ξ)
    {c₁ : Comp O I' Δ t} {c₂ : Comp O I' Γ t} (hc : c₁ = c₂.renameM ξ) :
    guardQ tbl e₁ c₁ = (guardQ tbl e₂ c₂).renameM ξ := by
  subst he; dsimp only [guardQ]; rw [qFree_renameM tbl ξ e₂, hc]; split_ifs <;> rfl

private theorem postE_renameM_liftRen2 {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {o : O.Op} (io : OpQ O T' o) {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    (io.postE Γ).renameM (liftRen (liftRen ξ)) = io.postE Δ := by
  dsimp only [OpQ.postE]
  rw [expr_renameM_comp]
  congr 1; funext u v
  rcases v with _ | (_ | v)
  · rfl
  · rfl
  · exact nomatch v

@[simp] private theorem liftRen_zero {S : Sig} {Γ Δ : List (Ty S)} {a : Ty S}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    liftRen ξ (Var.zero (t := a)) = Var.zero := rfl

@[simp] private theorem liftRen_succ {S : Sig} {Γ Δ : List (Ty S)} {a b : Ty S}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (v : Var Γ b) :
    liftRen ξ (Var.succ (u := a) v) = Var.succ (ξ v) := rfl

private theorem wk1_renameM_liftRen {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} {a t : Ty S}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t) :
    (Comp.wk1 (a := a) c).renameM (liftRen ξ) = Comp.wk1 (a := a) (c.renameM ξ) := by
  dsimp only [Comp.wk1]; rw [comp_renameM_comp, comp_renameM_comp]; rfl

private theorem wk2_renameM_liftRen2 {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} {a b t : Ty S}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t) :
    (Comp.wk2 (a := a) (b := b) c).renameM (liftRen (liftRen ξ)) =
      Comp.wk2 (a := a) (b := b) (c.renameM ξ) := by
  dsimp only [Comp.wk2, Comp.wk1]; rw [comp_renameM_comp, comp_renameM_comp]; rfl

private theorem liftRen_succ_comm {S : Sig} {Γ Δ : List (Ty S)} {a b : Ty S}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    (fun ⦃u⦄ (v : Var (a :: Γ) u) =>
      liftRen (liftRen ξ) (liftRen (fun ⦃_⦄ (w : Var Γ _) => Var.succ (u := b) w) v)) =
    (fun ⦃u⦄ (v : Var (a :: Γ) u) =>
      liftRen (fun ⦃_⦄ (w : Var Δ _) => Var.succ (u := b) w) (liftRen ξ v)) := by
  funext u v; cases v <;> rfl

private theorem liftE_renameM_local {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t),
      liftE I E tbl stbl (e.renameM ξ) = (liftE I E tbl stbl e).renameM ξ := by
  intro Γ Δ t ξ e
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o _ ih =>
    dsimp only [Expr.renameM, liftE]
    split_ifs with h
    · dsimp only [Comp.renameM, Expr.renameM]
      rw [ih ξ]
      exact congrArg (Comp.bind _)
        (congrArg₂ Comp.bind rfl
          (congrArg Comp.ret (postE_renameM_liftRen2 ((tbl o).get h) ξ).symm))
    · apply guardQ_renameM
      · rfl
      · simp only [Comp.renameM, Expr.renameM, liftRen_zero, ih ξ]
  | foldrB _ _ _ _ iha ihb ihc =>
    dsimp only [Expr.renameM, liftE]
    apply guardQ_renameM
    · rfl
    · simp only [Comp.renameM, Expr.renameM, liftRen_zero, liftRen_succ]
      rw [iha ξ, ihb ξ, ihc (liftRen (liftRen ξ)), wk2_renameM_liftRen2,
        comp_renameM_comp, comp_renameM_comp]
      congr 5; funext u v; rcases v with _ | (_ | v) <;> rfl
  | _ =>
    dsimp only [Expr.renameM, liftE]
    apply guardQ_renameM
    · rfl
    · simp only [Comp.renameM, Expr.renameM, liftRen_zero, liftRen_succ,
        comp_renameM_comp, liftRen_succ_comm, *]

private theorem liftC_renameM_local {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (E : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      liftC I E tbl stbl (c.renameM ξ) = (liftC I E tbl stbl c).renameM ξ := by
  intro Γ Δ t ξ c
  induction c generalizing Δ with
  | ret e => exact liftE_renameM_local I E tbl stbl ξ e
  | bind _ _ ihc ihk => exact congrArg₂ Comp.bind (ihc ξ) (ihk (liftRen ξ))
  | sample s e =>
    dsimp only [Comp.renameM, liftC]; rw [qFree_renameM tbl ξ e]
    by_cases h1 : (stbl s).isSome = true <;> by_cases h2 : qFree tbl e = true <;>
      simp only [h1, h2, ↓reduceDIte, ↓reduceIte, Bool.false_eq_true, Comp.renameM,
        Expr.renameM, liftE_renameM_local] <;> rfl
  | query _ e =>
    dsimp only [Comp.renameM, liftC]; rw [qFree_renameM tbl ξ e]
    by_cases hq : qFree tbl e = true <;>
      simp only [hq, ↓reduceIte, Bool.false_eq_true, Comp.renameM, Expr.renameM,
        liftE_renameM_local] <;> rfl
  | consumeFirstM K l p mk ihp =>
    dsimp only [Comp.renameM, liftC]; rw [qFree_renameM tbl ξ l, qFree_renameM tbl (liftRen ξ) mk]
    split_ifs
    · dsimp only [Comp.renameM]; rw [ihp (liftRen ξ)]
    · dsimp only [Comp.renameM, Expr.renameM]
      rw [liftE_renameM_local I E tbl stbl ξ l, liftE_renameM_local I E tbl stbl (liftRen ξ) mk,
        ihp (liftRen ξ), comp_renameM_comp, comp_renameM_comp, comp_renameM_comp, comp_renameM_comp]
      exact congrArg₂
        (fun mk' p' => Comp.bind (Comp.renameM ξ (liftE I E tbl stbl l))
          (.bind (.mapM K (.var .zero) (.bind mk' (.ret (.pair (.var (.succ .zero)) (.var .zero)))))
            (.bind (.consumeFirstM K (.var .zero) (.bind (.ret (.fst (.var .zero))) p')
              (.pair (.snd (.var .zero)) (.snd (.var .zero))))
              (.ret (.pair (.fst (.var .zero)) (.mapB K (.snd (.var .zero)) (.fst (.var .zero))))))))
        (congrArg (fun f' => Comp.renameM f' (liftE I E tbl stbl mk))
          (by funext u v; cases v <;> rfl))
        (congrArg (fun f' => Comp.renameM f' (liftC I E tbl stbl p))
          (by funext u v; cases v <;> rfl))
  | foldM K l z f ihf =>
    dsimp only [Comp.renameM, liftC]; rw [qFree_renameM tbl ξ l, qFree_renameM tbl ξ z]
    split_ifs
    · dsimp only [Comp.renameM]; rw [ihf (liftRen (liftRen ξ))]
    · simp only [Comp.renameM, Expr.renameM, liftRen_zero, liftRen_succ]
      rw [liftE_renameM_local I E tbl stbl ξ l, liftE_renameM_local I E tbl stbl ξ z,
        ihf (liftRen (liftRen ξ)), wk1_renameM_liftRen, comp_renameM_comp, comp_renameM_comp]
      exact congrArg
        (fun f' => Comp.bind (Comp.renameM ξ (liftE I E tbl stbl l))
          (.bind (Comp.wk1 (Comp.renameM ξ (liftE I E tbl stbl z)))
            (.foldM K (.var (.succ .zero)) (.var .zero) (Comp.renameM f' (liftC I E tbl stbl f)))))
        (by funext u v; rcases v with _ | (_ | v) <;> rfl)
  | _ =>
    dsimp only [Comp.renameM, liftC]; rw [qFree_renameM tbl ξ]
    split_ifs <;>
      simp only [Comp.renameM, Comp.wk1, Expr.renameM, liftRen_zero, liftRen_succ,
        liftE_renameM_local, comp_renameM_comp, liftRen_succ_comm, *]

private theorem dropSamplePtC_congr_renameM {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι}
    {J : Iface (atomicSig ℓ Pt) T} {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {c₁ : Comp O (withAtomicSmp J) Δ t} {c₂ : Comp O (withAtomicSmp J) Γ t}
    (hc : c₁ = c₂.renameM ξ)
    (h₁ : noSamp isSamplePt c₁ = true) (h₂ : noSamp isSamplePt c₂ = true) :
    dropSamplePtC c₁ h₁ = (dropSamplePtC c₂ h₂).renameM ξ := by
  subst hc; exact dropSamplePtC_renameM ξ c₂ h₂ h₁

theorem liftReC_renameM {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t) :
    liftReC C K Dh encPt encT decT lam I hw0 (c.renameM ξ) =
      (liftReC C K Dh encPt encT decT lam I hw0 c).renameM ξ := by
  dsimp only [liftReC]
  have hlift : liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
      (inlOpsC (inlOpsC (c.renameM ξ))) =
      (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
        (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
        (inlOpsC (inlOpsC c))).renameM ξ := by
    rw [inlOpsC_renameM, inlOpsC_renameM, liftC_renameM_local]
  refine Eq.trans ?_ (reSampC_renameM _ ξ _)
  exact congrArg (reSampC _)
    (dropSamplePtC_congr_renameM
      (J := Fig8Compile.sessPtIface ℓ Pt W C K Dh encPt encT decT lam I) ξ hlift _ _)

theorem liftReE_renameM {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t) :
    liftReE C K Dh encPt encT decT lam I hw0 (e.renameM ξ) =
      (liftReE C K Dh encPt encT decT lam I hw0 e).renameM ξ :=
  liftReC_renameM C K Dh encPt encT decT lam I hw0 ξ (.ret e)

end Computational.Proofs.WordRAM.Session.LiftReC
