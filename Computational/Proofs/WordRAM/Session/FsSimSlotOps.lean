/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.FsSimSlotBase  -- proof-setup: allow-public-import slotPadI, slotSiteD, slotLiftE, slotLiftC, SlotAdBound, and WireSaltCtBound appear in public signatures
public import Computational.Proofs.ReductionDsl.FsAtomicOps  -- proof-setup: allow-public-import atomic macro expressions appear in public theorem signatures
import Computational.Proofs.ReductionDsl.OpQuery
import Computational.Proofs.ReductionDsl.OpQuerySess
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Native.PqLay
import Computational.Proofs.WordRAM.Native.SessLayPt
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.FsAssembly
import Computational.Proofs.WordRAM.Session.FsReSamp
import Computational.Proofs.WordRAM.Session.FsSim1Inst
import Computational.Proofs.WordRAM.Session.FsSim2Base
import Computational.Proofs.WordRAM.Session.FsSim2Ops
import Computational.Proofs.WordRAM.Session.FsSimBase
import Computational.Proofs.WordRAM.Session.LinkSlices
import ProofLib.Solvers

/-!
# Shared `SessOK` Lemmas for Lifted `SlotG` Expression Macros (`FsSimSlotOps`)

**Not trusted.** Thin delegating facade over `FsSim2Ops.slotLiftKit` providing renaming
invariance, pure-op `slotE.opX` bounds, and `slotLiftE` combinators for `slotSaltRed` and
`slotWireRed`.
-/

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E.RAM (SlotG sessionRAMTimeMax)
open MainSecurity (BitCodec Fits RAMWidthOK RAMWordWindow)
open ReductionDsl (BV256 Comp Env Expr Iface Ops Sig Ty Var atomicFsOps atomicPureOps atomicSig
  liftRen slotAdT wireSaltCtT)
open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork)
open Computational.Proofs.ReductionDsl.FsAtomicOps (eqSaltExpr eqSlotAdExpr eqWireSaltCtExpr
  idKeyLitExpr opPure pkLitExpr saltOfSlotAdExpr)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed liftC liftE qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (noStbl)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW exprFitsW opFitsK)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl)
open Computational.Proofs.WordRAM.Session.FsAssembly (fsTblAdv)
open Computational.Proofs.WordRAM.Session.FsReSamp (slotOtccaTargetIfaceR)
open Computational.Proofs.WordRAM.Session.FsSimBase (fsSlotPadA)
open Computational.Proofs.WordRAM.Session.FsSimSlotBase (SlotAdBound sessOK_caseOpt_max slotE
  slotLiftC slotLiftE slotSiteD)
open Computational.Proofs.WordRAM.Session.LinkSlices (sessQueryMaxSlot)

namespace Computational.Proofs.WordRAM.Session.FsSimSlotOps

private theorem wk1_renameM_comm {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {Γ Δ : List (Ty S)} {a t : Ty S}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t) :
    c.wk1.renameM (liftRen (a := a) ξ) = (c.renameM ξ).wk1 := by
  dsimp only [Comp.wk1]
  rw [FsSim2Ops.comp_renameM_comp, FsSim2Ops.comp_renameM_comp]; rfl

private theorem renameM_liftRen_succ_comm {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} {a b t : Ty S}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I (a :: Γ) t) :
    (c.renameM (liftRen (a := a) ξ)).renameM
        (liftRen (a := a) (fun ⦃_⦄ v => (Var.succ v : Var (b :: Δ) _))) =
      (c.renameM (liftRen (a := a) (fun ⦃_⦄ v => (Var.succ v : Var (b :: Γ) _)))).renameM
        (liftRen (a := a) (liftRen (a := b) ξ)) := by
  rw [FsSim2Ops.comp_renameM_comp, FsSim2Ops.comp_renameM_comp]
  congr 1; funext _u v; cases v <;> rfl

private theorem slotE_opX_le_fsSiteOpX {Pt : Type} [BitCodec Pt] {ℓ w : ℕ} (hw64 : 64 ≤ w)
    (C : Crypto) (encT : Pt → PublicKey) (o : (atomicFsOps ℓ Pt C encT).Op)
    (x : ((atomicFsOps ℓ Pt C encT).dom o).denote) :
    (slotE ℓ Pt C encT w).opX o x ≤ FsSim2Ops.fsSiteOpX ℓ Pt C encT w o x := by
  rw [show slotE ℓ Pt C encT w = _ from FsSim2Base.fsEMF_sigParse_eq_fsEMF0 ℓ Pt C encT w]
  exact FsSim2Ops.fsEMF0_opX_le_fsSiteOpX hw64 C encT o x

public section

/-! ## 1. Renaming & Lifting Invariance -/

theorem qFree_renameM {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'} (tbl : OpQTbl O T') :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t),
      qFree tbl (e.renameM ξ) = qFree tbl e :=
  FsSim2Ops.qFree_renameM tbl

theorem comp_renameM_comp {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T} :
    ∀ {Γ Δ Ξ : List (Ty S)} {t : Ty S}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (η : ∀ ⦃u⦄, Var Δ u → Var Ξ u) (c : Comp O I Γ t),
      (c.renameM ξ).renameM η = c.renameM (fun ⦃_u⦄ v => η (ξ v)) :=
  fun ξ η c => FsSim2Ops.comp_renameM_comp η ξ c

theorem liftE_renameM {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (hpost : ∀ (o : O.Op) (h : (tbl o).isSome = true) {Γ Δ : List (Ty S)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u),
      (((tbl o).get h).postE Γ).renameM (liftRen (liftRen ξ)) = ((tbl o).get h).postE Δ) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t),
      liftE I Emb tbl stbl (e.renameM ξ) = (liftE I Emb tbl stbl e).renameM ξ :=
  FsSim2Ops.liftE_renameM I Emb tbl stbl hpost

theorem liftC_renameM {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (hpost : ∀ (o : O.Op) (h : (tbl o).isSome = true) {Γ Δ : List (Ty S)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u),
      (((tbl o).get h).postE Γ).renameM (liftRen (liftRen ξ)) = ((tbl o).get h).postE Δ) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      liftC I Emb tbl stbl (c.renameM ξ) = (liftC I Emb tbl stbl c).renameM ξ
  | _, _, _, ξ, .ret e => liftE_renameM I Emb tbl stbl hpost ξ e
  | _, _, _, ξ, .bind c k => by
    simp only [Comp.renameM, liftC, liftC_renameM I Emb tbl stbl hpost ξ c,
      liftC_renameM I Emb tbl stbl hpost (liftRen ξ) k]
  | _, _, _, ξ, .ite b c d => by
    dsimp only [Comp.renameM, liftC]; rw [qFree_renameM tbl ξ b]; split_ifs
    · simp only [Comp.renameM, liftC_renameM I Emb tbl stbl hpost ξ c,
        liftC_renameM I Emb tbl stbl hpost ξ d]
    · simp only [Comp.renameM, Expr.renameM, liftE_renameM I Emb tbl stbl hpost ξ b,
        liftC_renameM I Emb tbl stbl hpost ξ c, liftC_renameM I Emb tbl stbl hpost ξ d,
        wk1_renameM_comm, liftRen]
  | _, _, _, ξ, .caseOpt e n s => by
    dsimp only [Comp.renameM, liftC]; rw [qFree_renameM tbl ξ e]; split_ifs
    · simp only [Comp.renameM, liftC_renameM I Emb tbl stbl hpost ξ n,
        liftC_renameM I Emb tbl stbl hpost (liftRen ξ) s]
    · simp only [Comp.renameM, Expr.renameM, liftE_renameM I Emb tbl stbl hpost ξ e,
        liftC_renameM I Emb tbl stbl hpost ξ n, liftC_renameM I Emb tbl stbl hpost (liftRen ξ) s,
        wk1_renameM_comm, renameM_liftRen_succ_comm, liftRen]
  | _, _, _, ξ, .caseSum e l r => by
    dsimp only [Comp.renameM, liftC]; rw [qFree_renameM tbl ξ e]; split_ifs
    · simp only [Comp.renameM, liftC_renameM I Emb tbl stbl hpost (liftRen ξ) l,
        liftC_renameM I Emb tbl stbl hpost (liftRen ξ) r]
    · simp only [Comp.renameM, Expr.renameM, liftE_renameM I Emb tbl stbl hpost ξ e,
        liftC_renameM I Emb tbl stbl hpost (liftRen ξ) l,
        liftC_renameM I Emb tbl stbl hpost (liftRen ξ) r, renameM_liftRen_succ_comm, liftRen]
  | _, _, _, ξ, .sample s e => by
    dsimp only [Comp.renameM, liftC]; have hqr := qFree_renameM tbl ξ e
    by_cases hs : (stbl s).isSome = true
    · simp only [dite_true, hs]; cases hq : qFree tbl e
      · simp only [hqr, hq, Bool.false_eq_true, ↓reduceIte, Comp.renameM,
          liftE_renameM I Emb tbl stbl hpost ξ e]; rfl
      · simp only [hqr, hq, ↓reduceIte, Comp.renameM]; rfl
    · simp only [dite_eq_right hs]; cases hq : qFree tbl e
      · simp only [hqr, hq, Bool.false_eq_true, ↓reduceIte, Comp.renameM,
          liftE_renameM I Emb tbl stbl hpost ξ e]; rfl
      · simp only [hqr, hq, ↓reduceIte, Comp.renameM]; rfl
  | _, _, _, ξ, .query g e => by
    dsimp only [Comp.renameM, liftC]; have hqr := qFree_renameM tbl ξ e
    cases hq : qFree tbl e
    · simp only [hqr, hq, Bool.false_eq_true, ↓reduceIte, Comp.renameM,
        liftE_renameM I Emb tbl stbl hpost ξ e]; rfl
    · simp only [hqr, hq, ↓reduceIte, Comp.renameM]; rfl
  | _, _, _, ξ, .iter n e body => by
    dsimp only [Comp.renameM, liftC]; rw [qFree_renameM tbl ξ e]; split_ifs
    · simp only [Comp.renameM, liftC_renameM I Emb tbl stbl hpost (liftRen ξ) body]
    · simp only [Comp.renameM, Expr.renameM, liftE_renameM I Emb tbl stbl hpost ξ e,
        liftC_renameM I Emb tbl stbl hpost (liftRen ξ) body, renameM_liftRen_succ_comm, liftRen]
  | _, _, _, ξ, .findM K l p | _, _, _, ξ, .anyM K l p | _, _, _, ξ, .mapM K l p => by
    dsimp only [Comp.renameM, liftC]; rw [qFree_renameM tbl ξ l]; split_ifs
    · simp only [Comp.renameM, liftC_renameM I Emb tbl stbl hpost (liftRen ξ) p]
    · simp only [Comp.renameM, Expr.renameM, liftE_renameM I Emb tbl stbl hpost ξ l,
        liftC_renameM I Emb tbl stbl hpost (liftRen ξ) p, renameM_liftRen_succ_comm, liftRen]
  | _, _, _, ξ, .consumeFirstM K l p mk => by
    dsimp only [Comp.renameM, liftC]; rw [qFree_renameM tbl ξ l, qFree_renameM tbl (liftRen ξ) mk]
    split_ifs
    · simp only [Comp.renameM, liftC_renameM I Emb tbl stbl hpost (liftRen ξ) p]
    · dsimp only [Comp.renameM, Expr.renameM]
      rw [liftE_renameM I Emb tbl stbl hpost ξ l, liftE_renameM I Emb tbl stbl hpost (liftRen ξ) mk,
        liftC_renameM I Emb tbl stbl hpost (liftRen ξ) p]
      congr 1; congr 1
      · congr 1; simp only [comp_renameM_comp]
        exact congrArg (fun c => Comp.bind c _)
          (congrArg (fun f => Comp.renameM f _) (by funext _u v; cases v <;> rfl))
      · congr 1; congr 1; simp only [comp_renameM_comp]
        exact congrArg (fun c => Comp.bind _ c)
          (congrArg (fun f => Comp.renameM f _) (by funext _u v; cases v <;> rfl))
  | _, _, _, ξ, .foldM K l z f => by
    dsimp only [Comp.renameM, liftC]; rw [qFree_renameM tbl ξ l, qFree_renameM tbl ξ z]
    split_ifs
    · simp only [Comp.renameM, liftC_renameM I Emb tbl stbl hpost (liftRen (liftRen ξ)) f]
    · dsimp only [Comp.renameM, Expr.renameM]
      rw [liftE_renameM I Emb tbl stbl hpost ξ l, liftE_renameM I Emb tbl stbl hpost ξ z,
        liftC_renameM I Emb tbl stbl hpost (liftRen (liftRen ξ)) f, wk1_renameM_comm]
      congr 1; congr 1; congr 1; simp only [comp_renameM_comp]
      congr 1; funext _u v; cases v with | zero => rfl | succ v' => cases v' <;> rfl

theorem fsTbl_postE_renameM {Pt : Type} {ℓ : ℕ} {C : Crypto} {encT : Pt → PublicKey}
    (o : (atomicFsOps ℓ Pt C encT).Op)
    (h : (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ) o).isSome = true)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    (((fsTblAdv ℓ Pt C encT (SlotG Pt ℓ) o).get h).postE Γ).renameM (liftRen (liftRen ξ)) =
      ((fsTblAdv ℓ Pt C encT (SlotG Pt ℓ) o).get h).postE Δ := by
  rcases o with _ | ptOp | _
  · exact nomatch h
  · cases ptOp; rfl
  · rfl

theorem slotLiftE_renameM {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w : ℕ} (hw0 : 0 < w)
    (C : Crypto) (encT : Pt → PublicKey)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr (atomicFsOps ℓ Pt C encT) Γ t) :
    slotLiftE hw0 C encT (e.renameM ξ) = (slotLiftE hw0 C encT e).renameM ξ :=
  (FsSim2Ops.slotLiftKit ℓ Pt C encT w hw0 0).liftE_renameM ξ e

theorem slotLiftC_renameM {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w : ℕ} (hw0 : 0 < w)
    (C : Crypto) (encT : Pt → PublicKey)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    (c : Comp (atomicFsOps ℓ Pt C encT) (ReductionDsl.slotOtccaTargetIface ℓ Pt) Γ t) :
    slotLiftC hw0 C encT (c.renameM ξ) = (slotLiftC hw0 C encT c).renameM ξ :=
  (FsSim2Ops.slotLiftKit ℓ Pt C encT w hw0 0).liftC_renameM ξ c

theorem sessOK_wk1 {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {W : SiteD O I}
    {Γ : List (Ty S)} {a t : Ty S} {P : Env Γ → Prop} {cm : Comp O I Γ t}
    {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (h : SessOK w enc A W P cm Q B) :
    SessOK w enc A W (fun ρ' : Env (a :: Γ) => P (envTl ρ')) (cm.wk1 (a := a))
      (fun ρ' y => Q (envTl ρ') y) B :=
  FsSim2Ops.sessOK_wk1 h

@[expose] def wkTop1Ren {S : Sig} {Γ : List (Ty S)} {a : Ty S} :
    ∀ ⦃u : Ty S⦄, Var [a] u → Var (a :: Γ) u
  | _, .zero => .zero
  | _, .succ u => nomatch u

theorem sessOK_wkTop1 {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    {w : ℕ} {enc : (b : S.Base) → S.den b → List Bool} {A : AnsPred I} {W : SiteD O I}
    {Γ : List (Ty S)} {a t : Ty S} {P : a.denote → Prop} {cm : Comp O I [a] t}
    {Q : a.denote → t.denote → Prop} {B : ℕ}
    (h : SessOK w enc A W (fun ρ => P (envHd ρ)) cm (fun ρ y => Q (envHd ρ) y) B) :
    SessOK w enc A W (fun ρ' : Env (a :: Γ) => P (envHd ρ'))
      (cm.renameM (wkTop1Ren (Γ := Γ) (a := a)))
      (fun ρ' y => Q (envHd ρ') y) B :=
  FsSim2Ops.sessOK_wkTop1 h

/-! ## 2. Pure Atomic Op `exprFitsW` / `exprWork` Helpers -/

section PureHelpers

variable {Pt : Type} [BitCodec Pt] {ℓ w n qep q : ℕ}
  (hWin : RAMWordWindow w) (hℓ : ℓ < 10 ^ 6)
  (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
  (C : Crypto) (encT : Pt → PublicKey)

include hWin hℓ hW in
theorem idKeyLitExpr_ok {Γ : List (Ty (atomicSig ℓ Pt))} (ik : IdentityKey) (ρ : Env Γ) :
    exprFitsW w (aEnc ℓ Pt) (idKeyLitExpr ℓ Pt C encT ik) ρ ∧
      exprWork (slotE ℓ Pt C encT w).opX (idKeyLitExpr ℓ Pt C encT ik) ρ ≤ 2 ^ 19 :=
  let h := FsSim2Ops.idKeyLitExpr_ok hWin hℓ hW C encT ik ρ
  ⟨h.1, (FsSim2Ops.exprWork_le_of_le (slotE_opX_le_fsSiteOpX hWin.1 C encT) _ ρ).trans h.2⟩

include hWin hℓ hW in
theorem bv256Eq_op_ok (x y : BitVec 256) :
    Fits w (opFitsK * w * ((atomicPureOps ℓ Pt).ioW .bv256Eq (x, y) + 1)) ∧
      (slotE ℓ Pt C encT w).opX (.inl .bv256Eq) (x, y) ≤ 2 ^ 16 :=
  let h := FsSim2Ops.bv256Eq_op_ok (Pt := Pt) hWin hℓ hW C encT x y
  ⟨h.1, (slotE_opX_le_fsSiteOpX hWin.1 C encT (.inl .bv256Eq) (x, y)).trans h.2⟩

include hWin hℓ hW in
theorem eqSaltExpr_ok {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ BV256) (ρ : Env Γ)
    (hx : exprFitsW w (aEnc ℓ Pt) x ρ) (hy : exprFitsW w (aEnc ℓ Pt) y ρ) :
    exprFitsW w (aEnc ℓ Pt) (eqSaltExpr ℓ Pt C encT x y) ρ ∧
      exprWork (slotE ℓ Pt C encT w).opX (eqSaltExpr ℓ Pt C encT x y) ρ ≤
        exprWork (slotE ℓ Pt C encT w).opX x ρ + exprWork (slotE ℓ Pt C encT w).opX y ρ + 2 ^ 16 := by
  have hop := bv256Eq_op_ok hWin hℓ hW C encT (x.eval ρ) (y.eval ρ)
  refine ⟨⟨⟨hx, hy⟩, trivial, hop.1⟩, ?_⟩
  dsimp only [eqSaltExpr, opPure, exprWork, Expr.eval]; omega

include hWin hℓ hW in
theorem eqWireSaltCtExpr_ok {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ wireSaltCtT) (ρ : Env Γ) (cap : ℕ)
    (hxf : exprFitsW w (aEnc ℓ Pt) x ρ) (hyf : exprFitsW w (aEnc ℓ Pt) y ρ)
    (hxS : 9 * (x.eval ρ).1.1.length + 1 ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (hyS : 9 * (y.eval ρ).1.1.length + 1 ≤ sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16)
    (hminS : min (x.eval ρ).1.1.length (y.eval ρ).1.1.length ≤ cap) :
    exprFitsW w (aEnc ℓ Pt) (eqWireSaltCtExpr ℓ Pt C encT x y) ρ ∧
      exprWork (slotE ℓ Pt C encT w).opX (eqWireSaltCtExpr ℓ Pt C encT x y) ρ ≤
        exprWork (slotE ℓ Pt C encT w).opX x ρ + exprWork (slotE ℓ Pt C encT w).opX y ρ +
          (22 * cap + 2 ^ 19) := by
  have hser := FsSim2Ops.bytesEq_op_ok (Pt := Pt) hWin hℓ hW C encT
    (x.eval ρ).1.1 (y.eval ρ).1.1 cap hxS hyS hminS
  have htag := FsSim2Ops.u64Eq_op_ok (Pt := Pt) hWin hℓ hW C encT (x.eval ρ).1.2 (y.eval ρ).1.2
  have hs := bv256Eq_op_ok hWin hℓ hW C encT (x.eval ρ).2 (y.eval ρ).2
  have h1 := (slotE_opX_le_fsSiteOpX hWin.1 C encT (.inl (.bytesEq 32 32)) _).trans hser.2
  have h2 := (slotE_opX_le_fsSiteOpX hWin.1 C encT (.inl .u64Eq) _).trans htag.2
  have h3 := hs.2
  refine ⟨⟨⟨hxf, hyf⟩, ⟨⟨⟨trivial, trivial⟩, trivial, hser.1⟩,
    ⟨⟨⟨trivial, trivial⟩, trivial, htag.1⟩, ⟨⟨trivial, trivial⟩, trivial, hs.1⟩⟩⟩⟩, ?_⟩
  dsimp only [eqWireSaltCtExpr, exprWork, opPure, Expr.eval]
  simp only [Env.get_cons_zero]
  bound_solve

omit [BitCodec Pt] in
theorem qFree_pkLitExpr {Γ : List (Ty (atomicSig ℓ Pt))} (pk : PublicKey) :
    qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (pkLitExpr ℓ Pt C encT (Γ := Γ) pk) = true := rfl

omit [BitCodec Pt] in
theorem qFree_idKeyLitExpr {Γ : List (Ty (atomicSig ℓ Pt))} (ik : IdentityKey) :
    qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (idKeyLitExpr ℓ Pt C encT (Γ := Γ) ik) = true := rfl

omit [BitCodec Pt] in
theorem qFree_eqWireSaltCtExpr {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ wireSaltCtT)
    (hx : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) x = true)
    (hy : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) y = true) :
    qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (eqWireSaltCtExpr ℓ Pt C encT x y) = true := by
  dsimp only [eqWireSaltCtExpr, qFree, opPure]; rw [hx, hy]; rfl

omit [BitCodec Pt] in
theorem qFree_eqSaltExpr {Γ : List (Ty (atomicSig ℓ Pt))}
    (x y : Expr (atomicFsOps ℓ Pt C encT) Γ BV256)
    (hx : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) x = true)
    (hy : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) y = true) :
    qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (eqSaltExpr ℓ Pt C encT x y) = true := by
  dsimp only [eqSaltExpr, qFree, opPure]; rw [hx, hy]; rfl

omit [BitCodec Pt] in
theorem qFree_saltOfSlotAdExpr {Γ : List (Ty (atomicSig ℓ Pt))}
    (a : Expr (atomicFsOps ℓ Pt C encT) Γ slotAdT)
    (ha : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) a = true) :
    qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (saltOfSlotAdExpr ℓ Pt C encT a) = true := by
  dsimp only [saltOfSlotAdExpr, qFree]; exact ha

end PureHelpers

/-! ## 3. Structural `SessOK` Combinators for `slotLiftE` -/

section SlotLiftEComb

variable {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n : ℕ} (hw0 : 0 < w)
  (C : Crypto) (encT : Pt → PublicKey)

theorem slotLiftE_ret_of_qFree {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {e : Expr (atomicFsOps ℓ Pt C encT) Γ t}
    (hq : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) e = true)
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} {B : ℕ}
    (hfits : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) e ρ)
    (hpost : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ (e.eval ρ))
    (hwork : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprWork (slotE ℓ Pt C encT w).opX e ρ ≤ B) :
    SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      P (slotLiftE hw0 C encT e) Q B := by
  have heq : slotLiftE hw0 C encT e = .ret e := by
    dsimp only [slotLiftE]
    rw [FsSim1Inst.liftE_of_qFree (slotOtccaTargetIfaceR ℓ Pt w hw0)
      (TEmbed.mid (SessionPrim.sessPrimSpec ℓ Pt) (SlotG Pt ℓ))
      (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (noStbl (slotOtccaTargetIfaceR ℓ Pt w hw0)) e hq]; rfl
  rw [heq]; exact SessOK.ret _ _ hfits hpost hwork

theorem slotLiftE_letE_eq {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFsOps ℓ Pt C encT) Γ a) (body : Expr (atomicFsOps ℓ Pt C encT) (a :: Γ) b)
    (hq : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (.letE e body) = false) :
    slotLiftE hw0 C encT (.letE e body) =
      .bind (slotLiftE hw0 C encT e) (slotLiftE hw0 C encT body) :=
  (FsSim2Ops.slotLiftKit ℓ Pt C encT w hw0 0).liftE_letE_eq e body hq

theorem slotLiftE_pair_eq {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    (x : Expr (atomicFsOps ℓ Pt C encT) Γ a) (y : Expr (atomicFsOps ℓ Pt C encT) Γ b)
    (hq : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (.pair x y) = false) :
    slotLiftE hw0 C encT (.pair x y) =
      .bind (slotLiftE hw0 C encT x)
        (.bind (slotLiftE hw0 C encT y).wk1 (.ret (.pair (.var (.succ .zero)) (.var .zero)))) :=
  (FsSim2Ops.slotLiftKit ℓ Pt C encT w hw0 0).liftE_pair_eq x y hq

theorem slotLiftE_ite_eq {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Expr (atomicFsOps ℓ Pt C encT) Γ .bool) (a b : Expr (atomicFsOps ℓ Pt C encT) Γ t)
    (hq : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (.ite c a b) = false) :
    slotLiftE hw0 C encT (.ite c a b) =
      .bind (slotLiftE hw0 C encT c)
        (.ite (.var .zero) (slotLiftE hw0 C encT a).wk1 (slotLiftE hw0 C encT b).wk1) :=
  (FsSim2Ops.slotLiftKit ℓ Pt C encT w hw0 0).liftE_ite_eq c a b hq

theorem slotLiftE_pair {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)}
    {x : Expr (atomicFsOps ℓ Pt C encT) Γ a} {y : Expr (atomicFsOps ℓ Pt C encT) Γ b}
    {P : Env Γ → Prop} {Qx : Env Γ → a.denote → Prop} {Qy : Env Γ → b.denote → Prop} {Bx By : ℕ}
    (hq : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (.pair x y) = false)
    (hx : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      P (slotLiftE hw0 C encT x) Qx Bx)
    (hy : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      P (slotLiftE hw0 C encT y) Qy By) :
    SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      P (slotLiftE hw0 C encT (.pair x y)) (fun ρ p => Qx ρ p.1 ∧ Qy ρ p.2) (Bx + By) := by
  rw [slotLiftE_pair_eq hw0 C encT x y hq]
  exact (SessOK.bind hx (SessOK.bind ((sessOK_wk1 hy).conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
    (SessOK.ret _ _ (e := Expr.pair (.var (.succ .zero)) (.var .zero)) (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ' ⟨⟨_, hqx⟩, hqy⟩ _ => by rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨hqx, hqy⟩)
      (fun _ _ _ => le_refl 0)))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

theorem slotLiftE_and {Γ : List (Ty (atomicSig ℓ Pt))}
    {x y : Expr (atomicFsOps ℓ Pt C encT) Γ .bool} {P : Env Γ → Prop} {Bx By : ℕ}
    (hq : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (.and x y) = false)
    (hx : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      P (slotLiftE hw0 C encT x) (fun _ _ => True) Bx)
    (hy : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      P (slotLiftE hw0 C encT y) (fun _ _ => True) By) :
    SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      P (slotLiftE hw0 C encT (.and x y)) (fun _ _ => True) (Bx + By) := by
  change SessOK _ _ _ _ _ ((FsSim2Ops.slotLiftKit ℓ Pt C encT w hw0 0).liftE _) _ _
  rw [(FsSim2Ops.slotLiftKit ℓ Pt C encT w hw0 0).liftE_and_eq x y hq]
  exact (SessOK.bind (Qb := fun _ _ => True) hx (SessOK.bind (Qb := fun _ _ => True)
    ((sessOK_wk1 hy).conseq (fun _ h => h.1) (fun _ _ _ _ => trivial) le_rfl)
    (SessOK.ret _ _ (e := Expr.and (.var (.succ .zero)) (.var .zero))
      (fun _ _ _ => ⟨trivial, trivial⟩) (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0)))).conseq
    (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

theorem slotLiftE_caseOpt {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {e : Expr (atomicFsOps ℓ Pt C encT) Γ (.opt a)}
    {nBr : Expr (atomicFsOps ℓ Pt C encT) Γ t} {sBr : Expr (atomicFsOps ℓ Pt C encT) (a :: Γ) t}
    {P : Env Γ → Prop} {Qa : Env Γ → a.denote → Prop} {Q : Env Γ → t.denote → Prop} {Be Bn Bs : ℕ}
    (hq : qFree (fsTblAdv ℓ Pt C encT (SlotG Pt ℓ)) (.caseOpt e nBr sBr) = false)
    (he : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      P (slotLiftE hw0 C encT e) (fun ρ o => ∀ x, o = some x → Qa ρ x) Be)
    (hn : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      P (slotLiftE hw0 C encT nBr) Q Bn)
    (hs : SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (slotLiftE hw0 C encT sBr) (fun ρ' y => Q (envTl ρ') y) Bs) :
    SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      P (slotLiftE hw0 C encT (.caseOpt e nBr sBr)) Q (Be + max Bn Bs) := by
  change SessOK _ _ _ _ _ ((FsSim2Ops.slotLiftKit ℓ Pt C encT w hw0 0).liftE _) _ _
  rw [(FsSim2Ops.slotLiftKit ℓ Pt C encT w hw0 0).liftE_caseOpt_eq e nBr sBr hq]
  exact (SessOK.bind he (sessOK_caseOpt_max (e := (Expr.var .zero : Expr _ (.opt a :: Γ) (.opt a)))
    (Qa := fun ρ' x => Qa (envTl ρ') x)
    (fun ρ' hp' _ => ⟨trivial, le_refl 0, fun x hx => by cases ρ'; exact hp'.2 x hx⟩)
    ((sessOK_wk1 hn).conseq (fun _ h => h.1.1) (fun _ _ _ hy => hy) le_rfl)
    ((FsSim2Ops.sessOK_drop2_top hs).conseq (fun _ ⟨⟨hP, _⟩, hqa⟩ => ⟨hP, hqa⟩)
      (fun _ _ _ hy => hy) le_rfl))).conseq (fun _ h => h) (fun _ _ _ hy => hy) (by omega)

end SlotLiftEComb

/-! ## 4. Lifted `eqSlotAdExpr` via `FsSim2Ops.slotLiftKit` -/

theorem slotLiftE_eqSlotAdExpr_ok {Pt : Type} [BitCodec Pt] [Zero Pt] {ℓ w n qep q : ℕ}
    (hWin : RAMWordWindow w) (hw0 : 0 < w)
    (hPtLe : Computational.Proofs.WordRAM.Native.SessLayPt.ptBitsOf Pt ≤ 512)
    (hPtEq : ∀ p : Pt, (BitCodec.encode p).length =
      Computational.Proofs.WordRAM.Native.SessLayPt.ptBitsOf Pt)
    (hℓ : ℓ < 10 ^ 6) (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    (C : Crypto) (encT : Pt → PublicKey) (cap : ℕ) :
    SessOK w (aEnc ℓ Pt) (fsSlotPadA ℓ Pt C encT w hw0 n) (slotSiteD ℓ Pt C encT w hw0 n)
      (fun ρ : Env [.prod (slotAdT (ℓ := ℓ) (Pt := Pt)) (slotAdT (ℓ := ℓ) (Pt := Pt))] =>
        let p : (slotAdT (ℓ := ℓ) (Pt := Pt)).denote × (slotAdT (ℓ := ℓ) (Pt := Pt)).denote := envHd ρ
        SlotAdBound (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) p.1 ∧
        SlotAdBound (sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16) p.2 ∧
        min p.1.2.2.2.1.length p.2.2.2.2.1.length ≤ cap ∧
        (∀ a ∈ p.1.2.2.2.2.2, ∀ b ∈ p.2.2.2.2.2.2, min a.length b.length ≤ cap))
      (slotLiftE hw0 C encT (eqSlotAdExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero))))
      (fun _ _ => True) (44 * cap + 2 ^ 23) := by
  let K := FsSim2Ops.slotLiftKit ℓ Pt C encT w hw0 n
  let M := sessQueryMaxSlot ℓ n + 48 * ℓ + 2 ^ 25 + 2 ^ 16
  let P0 : Env [.prod (slotAdT (ℓ := ℓ) (Pt := Pt)) (slotAdT (ℓ := ℓ) (Pt := Pt))] → Prop := fun ρ =>
    SlotAdBound M (envHd ρ).1 ∧ SlotAdBound M (envHd ρ).2 ∧
    min (envHd ρ).1.2.2.2.1.length (envHd ρ).2.2.2.2.1.length ≤ cap ∧
    (∀ a ∈ (envHd ρ).1.2.2.2.2.2, ∀ b ∈ (envHd ρ).2.2.2.2.2.2, min a.length b.length ≤ cap)
  refine FsSim2Ops.sessOK_mono_siteD K.hfin (W₁ := slotSiteD ℓ Pt C encT w hw0 n) (W₂ := K.siteD)
    (slotE_opX_le_fsSiteOpX hWin.1 C encT) (fun _ _ => le_rfl) (fun _ _ => le_rfl) ?_
  change SessOK _ _ _ _ P0 (K.liftE (eqSlotAdExpr ℓ Pt C encT (.fst (.var .zero)) (.snd (.var .zero)))) _ _
  have hPair : K.ok P0 (K.liftE (.pair (.fst (.var .zero)) (.snd (.var .zero))))
      (fun _ p => SlotAdBound M p.1 ∧ SlotAdBound M p.2 ∧
        min p.1.2.2.2.1.length p.2.2.2.2.1.length ≤ cap ∧
        (∀ a ∈ p.1.2.2.2.2.2, ∀ b ∈ p.2.2.2.2.2.2, min a.length b.length ≤ cap)) 0 :=
    K.liftE_ret_of_qFree rfl (fun _ _ _ => ⟨trivial, trivial⟩)
      (fun ρ hp _ => by rcases ρ with _ | ⟨p, _⟩; exact hp) (fun _ _ _ => le_refl 0)
  let Γ₁ : List (Ty (atomicSig ℓ Pt)) := [Ty.prod (slotAdT (ℓ := ℓ) (Pt := Pt)) (slotAdT (ℓ := ℓ) (Pt := Pt)),
    Ty.prod (slotAdT (ℓ := ℓ) (Pt := Pt)) (slotAdT (ℓ := ℓ) (Pt := Pt))]
  let P₁ : Env Γ₁ → Prop := fun ρ' => P0 (envTl ρ') ∧
    SlotAdBound M (envHd ρ').1 ∧ SlotAdBound M (envHd ρ').2 ∧
    min (envHd ρ').1.2.2.2.1.length (envHd ρ').2.2.2.2.1.length ≤ cap ∧
    (∀ a ∈ (envHd ρ').1.2.2.2.2.2, ∀ b ∈ (envHd ρ').2.2.2.2.2.2, min a.length b.length ≤ cap)
  let Γ₂ : List (Ty (atomicSig ℓ Pt)) := Ty.prod (ReductionDsl.fig8PubAdT (ℓ := ℓ) (Pt := Pt))
    (ReductionDsl.fig8PubAdT (ℓ := ℓ) (Pt := Pt)) :: Γ₁
  let P₂ : Env Γ₂ → Prop := fun ρ'' => P₁ (envTl ρ'') ∧
    SlotAdBound M (0, (envHd ρ'').1) ∧ SlotAdBound M (0, (envHd ρ'').2) ∧
    min (envHd ρ'').1.2.2.1.length (envHd ρ'').2.2.2.1.length ≤ cap ∧
    (∀ a ∈ (envHd ρ'').1.2.2.2.2, ∀ b ∈ (envHd ρ'').2.2.2.2.2, min a.length b.length ≤ cap)
  have hPub : K.ok P₁ (K.liftE (ReductionDsl.FsAtomicOps.eqFig8PubAdExpr ℓ Pt C encT
      (.snd (.fst (.var .zero))) (.snd (.snd (.var .zero))))) (fun _ _ => True)
      (44 * cap + 2 ^ 22 + 2 ^ 20) := by
    have hPair2 : K.ok P₁ (K.liftE (.pair (.snd (.fst (.var .zero))) (.snd (.snd (.var .zero)))))
        (fun _ xy => SlotAdBound M (0, xy.1) ∧ SlotAdBound M (0, xy.2) ∧
          min xy.1.2.2.1.length xy.2.2.2.1.length ≤ cap ∧
          (∀ a ∈ xy.1.2.2.2.2, ∀ b ∈ xy.2.2.2.2.2, min a.length b.length ≤ cap)) 0 :=
      K.liftE_ret_of_qFree rfl (fun _ _ _ => ⟨trivial, trivial⟩)
        (fun ρ' hp' _ => by dsimp only [Γ₁] at ρ'; cases ρ'; exact hp'.2) (fun _ _ _ => le_refl 0)
    have hLpub : K.ok P₂ (K.liftE (ReductionDsl.FsAtomicOps.eqLpubExpr ℓ Pt C encT
        (.snd (.fst (.var .zero))) (.snd (.snd (.var .zero)))))
        (fun _ _ => True) (44 * cap + 2 ^ 20) :=
      K.liftE_ret_of_qFree rfl
        (fun ρ'' hp'' _ => by
          dsimp only [Γ₂] at ρ''
          cases ρ'' with | cons xy ρ =>
            exact (FsSim2Ops.eqLpubExpr_ok hWin hℓ hW C encT (.snd (.fst (.var .zero)))
              (.snd (.snd (.var .zero))) (.cons xy ρ) cap trivial trivial
              hp''.2.1.1 hp''.2.2.1.1 hp''.2.1.2 hp''.2.2.1.2 hp''.2.2.2.1 hp''.2.2.2.2).1)
        (fun _ _ _ => trivial)
        (fun ρ'' hp'' _ => by
          dsimp only [Γ₂] at ρ''
          cases ρ'' with | cons xy ρ =>
            have h := (FsSim2Ops.eqLpubExpr_ok hWin hℓ hW C encT (.snd (.fst (.var .zero)))
              (.snd (.snd (.var .zero))) (.cons xy ρ) cap trivial trivial
              hp''.2.1.1 hp''.2.2.1.1 hp''.2.1.2 hp''.2.2.1.2 hp''.2.2.2.1 hp''.2.2.2.2).2
            exact h.trans (by change 0 + 0 + _ ≤ _; omega))
    have hBody2 := K.liftE_and (by dsimp only [qFree, ReductionDsl.FsAtomicOps.optPtEqExpr,
        opPure, ReductionDsl.FsAtomicOps.opPtEncPk]; rfl)
      (K.liftE_ret_of_qFree (e := .eqN (.fst (.fst (.fst (.var .zero))))
        (.fst (.fst (.snd (.var .zero))))) rfl
        (fun _ _ _ => by dsimp only [exprFitsW]; exact ⟨trivial, trivial⟩)
        (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0))
      (K.liftE_and (by dsimp only [qFree, ReductionDsl.FsAtomicOps.optPtEqExpr, opPure,
          ReductionDsl.FsAtomicOps.opPtEncPk]; rfl)
        (K.liftE_optPtEqExpr_ok hWin ⟨_, hPtLe, hPtEq⟩ hℓ hW (P := P₂)
          (.snd (.fst (.fst (.var .zero)))) (.snd (.fst (.snd (.var .zero)))) rfl rfl
          (fun _ _ _ => ⟨trivial, le_refl 0⟩) (fun _ _ _ => ⟨trivial, le_refl 0⟩)) hLpub)
    dsimp only [ReductionDsl.FsAtomicOps.eqFig8PubAdExpr]
    rw [K.liftE_letE_eq _ _ (by dsimp only [qFree, ReductionDsl.FsAtomicOps.optPtEqExpr, opPure,
      ReductionDsl.FsAtomicOps.opPtEncPk]; rfl)]
    exact (SessOK.bind (Qb := fun _ _ => True) hPair2 hBody2).conseq
      (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)
  dsimp only [eqSlotAdExpr]
  rw [K.liftE_letE_eq _ _ (by dsimp only [qFree, ReductionDsl.FsAtomicOps.eqFig8PubAdExpr,
    ReductionDsl.FsAtomicOps.optPtEqExpr, opPure, ReductionDsl.FsAtomicOps.opPtEncPk]; rfl)]
  exact (SessOK.bind (Qb := fun _ _ => True) hPair
    (K.liftE_and (by dsimp only [qFree, ReductionDsl.FsAtomicOps.eqFig8PubAdExpr,
        ReductionDsl.FsAtomicOps.optPtEqExpr, opPure, ReductionDsl.FsAtomicOps.opPtEncPk]; rfl)
      (K.liftE_ret_of_qFree (e := .eqN (.fst (.fst (.var .zero))) (.fst (.snd (.var .zero)))) rfl
        (fun _ _ _ => by dsimp only [exprFitsW]; exact ⟨trivial, trivial⟩)
        (fun _ _ _ => trivial) (fun _ _ _ => le_refl 0)) hPub)).conseq (fun _ h => h) (fun _ _ _ _ => trivial) (by omega)

end

end Computational.Proofs.WordRAM.Session.FsSimSlotOps
