/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.DynIdsFsSim  -- proof-setup: allow-public-import dynSimFig8, dynSimDeliverForge appear in exported statements
public import Computational.Proofs.WordRAM.Session.Fig8RedNodes  -- proof-setup: allow-public-import fig8SrcNodes appears in exported statements
public import Computational.Proofs.WordRAM.Session.SessCoinCapsLib  -- proof-setup: allow-public-import liftC, liftE, sessTbl, dropSamplePtC appear in exported statements
import Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHalted
import Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted
import Computational.Proofs.WordRAM.Compile.CodeSizeReq
import Computational.Proofs.WordRAM.Session.ElimDynTransferBase
import Computational.Proofs.WordRAM.Session.ElimDynTransferEval
import Computational.Proofs.WordRAM.Session.Fig8LiftNodes
import Computational.Proofs.WordRAM.Session.LinkInst
import Computational.Proofs.WordRAM.Session.OuterDFReachWFOps
import Computational.Proofs.WordRAM.Session.SessPresNatFitProofs
import Computational.Proofs.WordRAM.Session.SpkSessQuery

/-!
# Session-ops `elimDyn` code sums for the dynamic sims (`SimDynCodeSums`, `#22`)

**Not trusted.** Public node and literal-width sums for `liftSessBaseRed … (dynSimFig8 …)` and
`liftSessBaseRed … (dynSimDeliverForge …)`, plus shared `compNodes`/`compLitW` transfer lemmas.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8DFG Fig8G sessionRAMTimeMax)
open CryptoVerification.LibsignalSession (GRedBounded ratchetCostBudget)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMWidthOK RAMWordWindow)
open ReductionDsl (AtomicPureOp Comp CostedReduction Expr GameCodec Iface Ops Sig Ty Var
  atomicPureOps atomicSessionOps atomicSig bits fig8SmIface fig8SmIfaceDF liftRen
  reductionSizeBudget)
open SessionPrim (sessPrimSpec)
open Computational.Proofs.ReductionDsl.OpQuery (OpQ OpQTbl SampQTbl TEmbed guardQ liftC liftE
  qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (OpQTbl.sum curveTbl grpTbl ptDecTbl ptEncTbl
  sessTbl sessTblL spqrTbl symTbl)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW compNodes exprLitW exprNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeReq (bits_le_of_lt_two_pow)
open Computational.Proofs.WordRAM.Session.DynIdBase (dynExtOps elimDynComp elimDynExpr elimDynRed
  instDynComp instDynExpr instDynRed pureOpLiftSession)
open Computational.Proofs.WordRAM.Session.DynIdsFsSim (dynSimDeliverForge dynSimDeliverForgeExt
  dynSimDeliverForge_inst dynSimFig8 dynSimFig8Ext dynSimFig8_inst)
open Computational.Proofs.WordRAM.Session.ElimDynTransferBase (compNodes_renameM)
open Computational.Proofs.WordRAM.Session.ElimDynTransferEval (pureOpEmbSession)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC isSamplePt liftSessBaseRed
  noSamp ptStbl withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftNodes (compNodes_dropSamplePtC_eq')
open Computational.Proofs.WordRAM.Session.Fig8RedNodes (fig8SrcNodes
  ratchetCostBudget_le_sessionRAMTimeMax_of_le)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.OuterDFReachWFOps
  (v1SessionRedsHaltedClamped_simDeliverForge_eq v1SessionRedsHaltedClamped_simFig8_eq)
open Computational.Proofs.WordRAM.Session.SessCoinCapsLib (compLitW_liftC_le compLitW_le_four_size
  compLitW_renameM sessTbl_post_litW_zero)
open Computational.Proofs.WordRAM.Session.SessPresNatFitProofs (lt_two_pow_of_ramWidthOK)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (exprNodes_inlOps exprNodes_inrOps
  exprNodes_renameM)
open Computational.Proofs.Game.PromotedCostedReds.SimFig8Halted (simFig8RedProgHalted_gRedBounded)
open Computational.Proofs.Game.PromotedCostedReds.SimDeliverForgeHalted
  (simDeliverForgeRedProgHalted_gRedBounded)

namespace Computational.Proofs.WordRAM.Session.SimDynCodeSums

/-! ## §1. Core `compNodes` / `compLitW` transfer lemmas -/

theorem compNodes_guardQ_le_local {S : Sig} {O : Ops S} {ι₀ : Type} {T₀ : OracleSpec ι₀}
    {I' : Iface S T₀} {ι' : Type} {T' : OracleSpec ι'} (tbl : OpQTbl O T')
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (c : Comp O I' Γ t) :
    compNodes (guardQ tbl e c) ≤ max (1 + exprNodes e) (compNodes c) := by
  unfold guardQ; split_ifs <;> [exact le_max_left _ _; exact le_max_right _ _]

theorem opQTbl_sum_post_nodes_le4 {S : Sig} {O₁ O₂ : Ops S} {ι' : Type}
    {T' : OracleSpec ι'} (t₁ : OpQTbl O₁ T') (t₂ : OpQTbl O₂ T')
    (h₁ : ∀ o (h : (t₁ o).isSome = true), exprNodes (((t₁ o).get h).post) ≤ 4)
    (h₂ : ∀ o (h : (t₂ o).isSome = true), exprNodes (((t₂ o).get h).post) ≤ 4) :
    ∀ (o : (Ops.sum O₁ O₂).Op) (h : (OpQTbl.sum t₁ t₂ o).isSome = true),
      exprNodes (((OpQTbl.sum t₁ t₂ o).get h).post) ≤ 4
  | .inl o, h => by
      have ho : (t₁ o).isSome = true := by simpa [OpQTbl.sum] using h
      have hmap : ∀ (opt : Option (OpQ O₁ T' o)) (h' : opt.isSome = true)
          (hm : (opt.map fun io =>
            OpQ.mk (O := O₁.sum O₂) (o := .inl o) io.q io.raw io.dec
              (io.post.inlOps (O₂ := O₂))).isSome = true),
          exprNodes (((opt.map fun io =>
            OpQ.mk (O := O₁.sum O₂) (o := .inl o) io.q io.raw io.dec
              (io.post.inlOps (O₂ := O₂))).get hm).post) = exprNodes ((opt.get h').post)
        | some _, _, _ => exprNodes_inlOps _
      exact (hmap (t₁ o) ho h).le.trans (h₁ o ho)
  | .inr o, h => by
      have ho : (t₂ o).isSome = true := by simpa [OpQTbl.sum] using h
      have hmap : ∀ (opt : Option (OpQ O₂ T' o)) (h' : opt.isSome = true)
          (hm : (opt.map fun io =>
            OpQ.mk (O := O₁.sum O₂) (o := .inr o) io.q io.raw io.dec
              (io.post.inrOps (O₁ := O₁))).isSome = true),
          exprNodes (((opt.map fun io =>
            OpQ.mk (O := O₁.sum O₂) (o := .inr o) io.q io.raw io.dec
              (io.post.inrOps (O₁ := O₁))).get hm).post) = exprNodes ((opt.get h').post)
        | some _, _, _ => exprNodes_inrOps _
      exact (hmap (t₂ o) ho h).le.trans (h₂ o ho)

theorem sessTbl_post_nodes_le4 {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ι' : Type} {T' : OracleSpec ι'} (emb : TEmbed (sessPrimSpec ℓ Pt) T')
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    ∀ (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op)
      (h : (sessTbl ℓ Pt emb C K Dh encPt encT decT lam o).isSome = true),
      exprNodes (((sessTbl ℓ Pt emb C K Dh encPt encT decT lam o).get h).post) ≤ 4 :=
  opQTbl_sum_post_nodes_le4 _ _
    (opQTbl_sum_post_nodes_le4 _ _
      (opQTbl_sum_post_nodes_le4 _ _
        (opQTbl_sum_post_nodes_le4 _ _ (fun _ h => nomatch h)
          (opQTbl_sum_post_nodes_le4 _ _
            (fun o _ => by cases o; dsimp only [ptEncTbl, Option.get, exprNodes]; omega)
            (fun _ _ => by dsimp only [symTbl, Option.get, exprNodes]; omega)))
        (fun _ _ => by dsimp only [grpTbl, Option.get, exprNodes]; omega))
      (opQTbl_sum_post_nodes_le4 _ _
        (fun o _ => by cases o; dsimp only [ptDecTbl, Option.get, exprNodes]; omega)
        (fun o _ => by cases o <;> (dsimp only [curveTbl, Option.get, exprNodes]; omega))))
    (fun _ _ => by dsimp only [spqrTbl, Option.get, exprNodes]; omega)

theorem compNodes_liftE_op_le {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T')
    (hpost : ∀ o (h : (tbl o).isSome = true), exprNodes (((tbl o).get h).post) ≤ 4)
    {Γ : List (Ty S)} (o : O.Op) (a : Expr O Γ (O.dom o)) :
    compNodes (liftE I Emb tbl stbl (.op o a)) ≤
      max (2 + exprNodes a) (compNodes (liftE I Emb tbl stbl a) + 9) := by
  dsimp only [liftE]; split_ifs with h
  · have hp : exprNodes (((tbl o).get h).postE Γ) ≤ 4 :=
      (exprNodes_renameM _ (((tbl o).get h).post)).le.trans (hpost o h)
    dsimp only [compNodes, exprNodes]
    exact ((Nat.add_le_add (Nat.add_le_add le_rfl le_rfl)
      (Nat.add_le_add le_rfl (Nat.add_le_add le_rfl hp))).trans (by omega)).trans (le_max_right _ _)
  · refine (compNodes_guardQ_le_local tbl (.op o a) _).trans ?_
    simp only [compNodes, exprNodes]; omega

private theorem qFree_renameM_eq {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O T') :
    ∀ {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O Γ t),
      qFree tbl (e.renameM ξ) = qFree tbl e := by
  intro _ Δ ξ _ e; induction e generalizing Δ <;> simp only [Expr.renameM, qFree, *]

private theorem compNodes_guardQ_eq {S : Sig} {O : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    {I' : Iface S T'} (tbl : OpQTbl O T') {Γ₁ Γ₂ : List (Ty S)} {t : Ty S}
    {e₁ : Expr O Γ₁ t} {e₂ : Expr O Γ₂ t} {c₁ : Comp O I' Γ₁ t} {c₂ : Comp O I' Γ₂ t}
    (hq : qFree tbl e₁ = qFree tbl e₂) (he : exprNodes e₁ = exprNodes e₂)
    (hc : compNodes c₁ = compNodes c₂) :
    compNodes (guardQ tbl e₁ c₁) = compNodes (guardQ tbl e₂ c₂) := by
  unfold guardQ; rw [hq]; cases qFree tbl e₂ <;> simp [compNodes, he, hc]

theorem compNodes_liftE_renameM {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') :
    ∀ {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O Γ t),
      compNodes (liftE I Emb tbl stbl (e.renameM ξ)) = compNodes (liftE I Emb tbl stbl e) := by
  intro _ Δ ξ _ e; induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o a iha =>
      dsimp only [Expr.renameM, liftE]; by_cases h : (tbl o).isSome = true
      · simp only [h, ↓reduceDIte, compNodes, exprNodes, iha ξ]; congr 3
        exact (exprNodes_renameM _ (((tbl o).get h).post)).trans
          (exprNodes_renameM _ (((tbl o).get h).post)).symm
      · simp only [h, Bool.false_eq_true, ↓reduceDIte]
        exact compNodes_guardQ_eq tbl (by simp only [qFree, qFree_renameM_eq])
          (by simp only [exprNodes, exprNodes_renameM]) (by simp only [compNodes, exprNodes, iha ξ])
  | _ =>
      dsimp only [Expr.renameM, liftE]
      exact compNodes_guardQ_eq tbl (by simp only [qFree, qFree_renameM_eq])
        (by simp only [exprNodes, exprNodes_renameM])
        (by simp only [Comp.wk1, Comp.wk2, compNodes_renameM, compNodes, exprNodes, *])

theorem compNodes_liftC_renameM {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T') :
    ∀ {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (c : Comp O I Γ t),
      compNodes (liftC I Emb tbl stbl (c.renameM ξ)) = compNodes (liftC I Emb tbl stbl c) := by
  intro _ Δ ξ _ c; induction c generalizing Δ with
  | ret e => exact compNodes_liftE_renameM I Emb tbl stbl ξ e
  | bind _ _ ihc ihk => simp only [Comp.renameM, liftC, compNodes, ihc ξ, ihk (liftRen ξ)]
  | sample s e =>
      have := compNodes_liftE_renameM I Emb tbl stbl ξ e; have := exprNodes_renameM ξ e
      dsimp only [Comp.renameM, liftC]; rw [qFree_renameM_eq tbl ξ e]
      by_cases hs : (stbl s).isSome = true
      · simp only [hs, ↓reduceDIte]
        by_cases hq : qFree tbl e = true
        · simp only [hq, ↓reduceIte, compNodes, withOpQ, Sum.elim]; omega
        · simp only [hq, Bool.false_eq_true, ↓reduceIte, compNodes, exprNodes]; omega
      · simp only [hs, Bool.false_eq_true, ↓reduceDIte]
        by_cases hq : qFree tbl e = true
        · simp only [hq, ↓reduceIte, compNodes, withOpQ, Sum.elim]; omega
        · simp only [hq, Bool.false_eq_true, ↓reduceIte, compNodes, exprNodes]; omega
  | query _ e =>
      have := compNodes_liftE_renameM I Emb tbl stbl ξ e; have := exprNodes_renameM ξ e
      dsimp only [Comp.renameM, liftC]; rw [qFree_renameM_eq tbl ξ e]
      by_cases hq : qFree tbl e = true
      · simp only [hq, ↓reduceIte, compNodes, withOpQ, Sum.elim]; omega
      · simp only [hq, Bool.false_eq_true, ↓reduceIte, compNodes, exprNodes]; omega
  | _ =>
      dsimp only [Comp.renameM]; unfold liftC; simp only [qFree_renameM_eq tbl]
      split_ifs <;> simp [Comp.wk1, compNodes_renameM, compNodes, exprNodes, exprNodes_renameM,
        compNodes_liftE_renameM I Emb tbl stbl, *]

/-- `dropSamplePtC` (from `Fig8Compile`) preserves `compLitW`. -/
theorem compLitW_dropSamplePtC_f8 {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true),
      compLitW (dropSamplePtC c h) = compLitW c := by
  intro _ _ c; induction c with
  | sample s _ => intro h; rcases s with _ | _ | (_ | _ | _ | _) <;> first | rfl | exact nomatch h
  | _ => intro h; simp only [noSamp, Bool.and_eq_true] at h; simp [dropSamplePtC, compLitW, *]

theorem gRedBounded_src_sums {ℓ w n qep q qep' : ℕ}
    (hle : qep' ≤ qep + 1) (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {S : Sig} {O : Ops S} {ι κ : Type} {T : OracleSpec ι} {I : Iface S T}
    {G : OracleSpec κ} {Cd : GameCodec S G} {rIn aIn aOut out : Ty S}
    {R : CostedReduction O I G Cd rIn aIn aOut out} {wT : I.Tag → ℕ} {wS : I.smp.Samp → ℕ}
    {qOut : ℕ} (h : GRedBounded R wT wS q qOut (ratchetCostBudget q qep')) :
    compNodes R.init + compNodes R.handle + compNodes R.finish ≤ fig8SrcNodes ∧
    compLitW R.init + compLitW R.handle + compLitW R.finish ≤ 4 * fig8SrcNodes := by
  have hT := lt_two_pow_of_ramWidthOK hW
  have hr := ratchetCostBudget_le_sessionRAMTimeMax_of_le (ℓ := ℓ) (n := n) (q := q) hle
  have hb : bits (ratchetCostBudget q qep') ≤ 192 :=
    (bits_le_of_lt_two_pow (pos_of_ramWordWindow hWin) (by omega)).trans hWin.2
  have hs := h.2.1; simp only [CostedReduction.size, reductionSizeBudget] at hs
  have := SpkSessQuery.compNodes_le_size R.init
  have := SpkSessQuery.compNodes_le_size R.handle
  have := SpkSessQuery.compNodes_le_size R.finish
  have := compLitW_le_four_size R.init
  have := compLitW_le_four_size R.handle
  have := compLitW_le_four_size R.finish
  dsimp only [fig8SrcNodes]; exact ⟨by omega, by omega⟩

/-! ## §2. Session-ops `elimDyn` lifted sums & concrete sim instances -/

section SessElimSums

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

omit [SampleableType Pt] in
private theorem exprLitW_mkPure_sess {Γ : List (Ty (atomicSig ℓ Pt))} (p : AtomicPureOp)
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ ((atomicPureOps ℓ Pt).dom p)) :
    exprLitW ((pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam).mkPure p e) = exprLitW e := rfl

omit [SampleableType Pt] in
private theorem exprNodes_mkPure_sess {Γ : List (Ty (atomicSig ℓ Pt))} (p : AtomicPureOp)
    (e : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ ((atomicPureOps ℓ Pt).dom p)) :
    exprNodes ((pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam).mkPure p e) = 1 + exprNodes e := rfl

omit [SampleableType Pt] in
private theorem exprLitW_elimDynExpr_eq (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)) Γ t),
      exprLitW (elimDynExpr (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) e) =
        exprLitW (instDynExpr (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB e) := by
  intro _ _ e; induction e with
  | op o a iha =>
      rcases o with _ | (isB | odd)
      · simp only [elimDynExpr, instDynExpr, exprLitW, iha]
      · cases isB <;> (simp only [elimDynExpr, instDynExpr, exprLitW_mkPure_sess, exprLitW,
          ↓reduceIte, Bool.false_eq_true]; omega)
      · cases odd <;>
          (simp only [elimDynExpr, instDynExpr, exprLitW_mkPure_sess, exprLitW,
             ↓reduceIte, Bool.false_eq_true]
           dsimp only [pureOpLiftSession] at iha
           dsimp only [pureOpLiftSession, exprLitW]
           omega)
  | _ => simp only [elimDynExpr, instDynExpr, exprLitW, *]

omit [SampleableType Pt] in
private theorem compLitW_elimDynComp_eq {ι : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)) I Γ t),
      compLitW (elimDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) c) =
        compLitW (instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB c) := by
  intro _ _ c
  induction c <;> simp only [elimDynComp, instDynComp, compLitW, exprLitW_elimDynExpr_eq idA idB, *]

private theorem compNodes_liftE_elimDynExpr_le {ιW : Type} (W : OracleSpec ιW)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)) Γ t),
      compNodes (liftE (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          (elimDynExpr (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) e)) ≤
        16 * exprNodes (instDynExpr (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB e) := by
  let emb := pureOpEmbSession ℓ Pt C K Dh encPt encT decT lam
  intro _ _ e; induction e with
  | var _ | unit | bool _ | nat _ | none | nil =>
      simp [elimDynExpr, instDynExpr, liftE, compNodes, exprNodes]
  | mulK _ a ih | divK _ a ih | modK _ a ih | not a ih | fst a ih | snd a ih | inl a ih
  | inr a ih | some a ih | len a ih | tconst a ih =>
      have := ElimDynTransferEval.exprNodes_elimDynExpr_le emb idA idB a
      dsimp only [elimDynExpr, instDynExpr, liftE]
      exact (compNodes_guardQ_le_local _ _ _).trans (by simp only [compNodes, exprNodes]; omega)
  | add a b iha ihb | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | cons a b iha ihb | take a b iha ihb | appendL _ a b iha ihb
  | tget a b iha ihb | letE a b iha ihb | findB _ a b iha ihb | anyB _ a b iha ihb
  | mapB _ a b iha ihb =>
      have := ElimDynTransferEval.exprNodes_elimDynExpr_le emb idA idB a
      have := ElimDynTransferEval.exprNodes_elimDynExpr_le emb idA idB b
      dsimp only [elimDynExpr, instDynExpr, liftE]
      exact (compNodes_guardQ_le_local _ _ _).trans
        (by simp only [Comp.wk1, compNodes_renameM, compNodes, exprNodes]; omega)
  | ite a b c iha ihb ihc | caseOpt a b c iha ihb ihc | caseSum a b c iha ihb ihc
  | foldrB _ a b c iha ihb ihc | tset a b c iha ihb ihc =>
      have := ElimDynTransferEval.exprNodes_elimDynExpr_le emb idA idB a
      have := ElimDynTransferEval.exprNodes_elimDynExpr_le emb idA idB b
      have := ElimDynTransferEval.exprNodes_elimDynExpr_le emb idA idB c
      dsimp only [elimDynExpr, instDynExpr, liftE]
      exact (compNodes_guardQ_le_local _ _ _).trans
        (by simp only [Comp.wk1, Comp.wk2, compNodes_renameM, compNodes, exprNodes]; omega)
  | op o a iha =>
      have hexa := ElimDynTransferEval.exprNodes_elimDynExpr_le emb idA idB a
      rcases o with o | (isB | odd)
      · have hpost := sessTbl_post_nodes_le4 (TEmbed.primL (sessPrimSpec ℓ Pt) W)
          C K Dh encPt encT decT lam
        change _ ≤ 16 * (1 + exprNodes (instDynExpr _ idA idB a))
        dsimp only [elimDynExpr]
        exact (compNodes_liftE_op_le _ _ _ _ hpost _ _).trans (Nat.max_le.mpr
          ⟨(Nat.add_le_add_left hexa 2).trans (by omega),
           (Nat.add_le_add_right iha 9).trans (by omega)⟩)
      · cases isB <;>
          (simp only [elimDynExpr, instDynExpr, exprNodes_mkPure_sess, ↓reduceIte, Bool.false_eq_true]
           generalize elimDynExpr (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) a = ea,
             instDynExpr (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB a = ia at iha hexa ⊢
           dsimp only [liftE]
           exact (compNodes_guardQ_le_local _ _ _).trans
             (by simp only [guardQ, qFree, ↓reduceIte, compNodes, exprNodes]; omega))
      · cases odd <;>
          (simp only [elimDynExpr, instDynExpr, exprNodes_mkPure_sess, ↓reduceIte, Bool.false_eq_true]
           conv_lhs => dsimp only [pureOpLiftSession, liftE]
           refine (compNodes_guardQ_le_local _ _ _).trans (Nat.max_le.mpr ⟨?_, ?_⟩)
           · dsimp only [exprNodes]
             exact (Nat.add_le_add_left (Nat.add_le_add_right (Nat.add_le_add_left hexa 1) _) 1).trans
               (by omega)
           · dsimp only [compNodes]
             refine (Nat.add_le_add (Nat.add_le_add_left iha 1) (?_ : _ ≤ 9)).trans (by omega)
             simp only [guardQ, qFree, sessTblL, sessTbl,
               Computational.Proofs.ReductionDsl.OpQuerySess.fig8Tbl,
               Computational.Proofs.ReductionDsl.OpQuerySess.fsTbl,
               Computational.Proofs.ReductionDsl.OpQuerySess.OpQTbl.none',
               OpQTbl.sum, Option.map, Option.isSome, Bool.false_eq_true,
               ↓reduceDIte, ↓reduceIte, Bool.not_false, Bool.and_self, compNodes, exprNodes]
             omega)

private theorem compNodes_liftC_elimDynComp_le {ιW : Type} (W : OracleSpec ιW)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (idA idB : IdentityKey) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
        (withAtomicSmp I) Γ t),
      compNodes (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
          (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I)
          (elimDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) c)) ≤
        32 * compNodes (instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB c) := by
  let emb := pureOpEmbSession ℓ Pt C K Dh encPt encT decT lam
  intro _ _ c; induction c with
  | ret e =>
      have := compNodes_liftE_elimDynExpr_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) W I idA idB e
      simp only [elimDynComp, instDynComp, liftC, compNodes]; omega
  | bind _ _ ihc ihk => simp only [elimDynComp, instDynComp, liftC, compNodes]; omega
  | sample s e =>
      have := compNodes_liftE_elimDynExpr_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) W I idA idB e
      have := ElimDynTransferEval.exprNodes_elimDynExpr_le emb idA idB e
      dsimp only [elimDynComp, instDynComp, liftC]
      by_cases hs : (ptStbl ℓ Pt W I s).isSome = true
      · simp only [hs, ↓reduceDIte]
        by_cases hq : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
            (elimDynExpr (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) e) = true
        · simp only [hq, ↓reduceIte, compNodes, withOpQ, Sum.elim]; omega
        · simp only [hq, Bool.false_eq_true, ↓reduceIte, compNodes, exprNodes]; omega
      · simp only [hs, Bool.false_eq_true, ↓reduceDIte]
        by_cases hq : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
            (elimDynExpr (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) e) = true
        · simp only [hq, ↓reduceIte, compNodes, withOpQ, Sum.elim]; omega
        · simp only [hq, Bool.false_eq_true, ↓reduceIte, compNodes, exprNodes]; omega
  | query _ e =>
      have := compNodes_liftE_elimDynExpr_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) W I idA idB e
      have := ElimDynTransferEval.exprNodes_elimDynExpr_le emb idA idB e
      dsimp only [elimDynComp, instDynComp, liftC]
      by_cases hq : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
          (elimDynExpr (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) e) = true
      · simp only [hq, ↓reduceIte, compNodes, withOpQ, Sum.elim]; omega
      · simp only [hq, Bool.false_eq_true, ↓reduceIte, compNodes, exprNodes]; omega
  | ite b _ _ _ _ | caseOpt b _ _ _ _ | caseSum b _ _ _ _
  | iter _ b _ _ | findM _ b _ _ | anyM _ b _ _ | mapM _ b _ _ =>
      have := compNodes_liftE_elimDynExpr_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) W I idA idB b
      have := ElimDynTransferEval.exprNodes_elimDynExpr_le emb idA idB b
      dsimp only [elimDynComp, instDynComp]; unfold liftC
      split_ifs <;> simp [Comp.wk1, compNodes_renameM, compNodes, exprNodes] <;> omega
  | consumeFirstM _ l _ mk _ | foldM _ l mk _ _ =>
      have := compNodes_liftE_elimDynExpr_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) W I idA idB l
      have := ElimDynTransferEval.exprNodes_elimDynExpr_le emb idA idB l
      have := compNodes_liftE_elimDynExpr_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
        (encT := encT) (decT := decT) (lam := lam) W I idA idB mk
      have := ElimDynTransferEval.exprNodes_elimDynExpr_le emb idA idB mk
      dsimp only [elimDynComp, instDynComp]; unfold liftC
      split_ifs <;> simp [Comp.wk1, compNodes_renameM, compNodes, exprNodes] <;> omega

private theorem elimDynRedSess_lifted_sums {w n qep q qep' : ℕ}
    (hle : qep' ≤ qep + 1) (hWin : RAMWordWindow w)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n)
    {ιW : Type} {W : OracleSpec ιW} {I : Iface (atomicSig ℓ Pt) (unifSpec + W)}
    {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey)
    {R_ext : CostedReduction (dynExtOps (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam))
      (withAtomicSmp I) G Cd rIn aIn aOut out}
    {wT : (withAtomicSmp I).Tag → ℕ} {wS : (withAtomicSmp I).smp.Samp → ℕ} {qOut : ℕ}
    (hB : GRedBounded
      (instDynRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB R_ext)
      wT wS q qOut (ratchetCostBudget q qep')) :
    let RL := liftSessBaseRed ℓ Pt W C K Dh encPt encT decT lam I
      (elimDynRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) R_ext)
    compNodes RL.init + compNodes RL.handle + compNodes RL.finish ≤ 32 * (fig8SrcNodes + 9) ∧
    compLitW RL.init + compLitW RL.handle + compLitW RL.finish ≤ 12 * fig8SrcNodes := by
  intro RL
  obtain ⟨hnSum, hlSum⟩ := gRedBounded_src_sums hle hWin hW hB
  dsimp only [instDynRed] at hnSum hlSum
  have hNI_c := compNodes_liftC_elimDynComp_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) W I idA idB R_ext.init
  have hNH_c := compNodes_liftC_elimDynComp_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) W I idA idB R_ext.handle
  have hNF_c := compNodes_liftC_elimDynComp_le (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) W I idA idB R_ext.finish
  have hNI : compNodes RL.init ≤
      19 + 32 * compNodes (instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB R_ext.init) := by
    dsimp only [RL, liftSessBaseRed, elimDynRed, Computational.Proofs.ReductionDsl.OpQuery.liftRed]
    refine le_of_eq_of_le (compNodes_dropSamplePtC_eq' _ _) ?_
    change compNodes (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) _) ≤ _
    simp only [liftC, liftE, guardQ, qFree, Bool.and_self, ↓reduceIte, compNodes, exprNodes,
      Expr.v0, Expr.v1, Expr.v2]
    rw [compNodes_liftC_renameM]; omega
  have hNH : compNodes RL.handle ≤
      22 + 32 * compNodes (instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB R_ext.handle) := by
    dsimp only [RL, liftSessBaseRed, elimDynRed, Computational.Proofs.ReductionDsl.OpQuery.liftRed]
    refine le_of_eq_of_le (compNodes_dropSamplePtC_eq' _ _) ?_
    change compNodes (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) _) ≤ _
    simp only [liftC, liftE, guardQ, qFree, Bool.and_self, ↓reduceIte, compNodes, exprNodes,
      Expr.v0, Expr.v2, Expr.v3]
    rw [compNodes_liftC_renameM]; omega
  have hNF : compNodes RL.finish ≤
      12 + 32 * compNodes (instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB R_ext.finish) := by
    dsimp only [RL, liftSessBaseRed, elimDynRed, Computational.Proofs.ReductionDsl.OpQuery.liftRed]
    refine le_of_eq_of_le (compNodes_dropSamplePtC_eq' _ _) ?_
    change compNodes (liftC (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
      (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (ptStbl ℓ Pt W I) _) ≤ _
    simp only [liftC, liftE, guardQ, qFree, ↓reduceIte, compNodes, exprNodes, Expr.v0, Expr.v2]
    rw [compNodes_liftC_renameM]; omega
  have hLI : compLitW RL.init ≤
      3 * compLitW (instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB R_ext.init) := by
    dsimp only [RL, liftSessBaseRed, Computational.Proofs.ReductionDsl.OpQuery.liftRed]
    refine le_of_eq_of_le (compLitW_dropSamplePtC_f8 _ _)
      ((compLitW_liftC_le _ _ _ _ (sessTbl_post_litW_zero _ C K Dh encPt encT decT lam) _).trans ?_)
    simp only [compLitW, exprLitW, Expr.v0, Expr.v1, Expr.v2, compLitW_renameM,
      compLitW_elimDynComp_eq idA idB]; omega
  have hLH : compLitW RL.handle ≤
      3 * compLitW (instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB R_ext.handle) := by
    dsimp only [RL, liftSessBaseRed, Computational.Proofs.ReductionDsl.OpQuery.liftRed]
    refine le_of_eq_of_le (compLitW_dropSamplePtC_f8 _ _)
      ((compLitW_liftC_le _ _ _ _ (sessTbl_post_litW_zero _ C K Dh encPt encT decT lam) _).trans ?_)
    simp only [compLitW, exprLitW, Expr.v0, Expr.v2, Expr.v3, compLitW_renameM,
      compLitW_elimDynComp_eq idA idB]; omega
  have hLF : compLitW RL.finish ≤
      3 * compLitW (instDynComp (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam) idA idB R_ext.finish) := by
    dsimp only [RL, liftSessBaseRed, Computational.Proofs.ReductionDsl.OpQuery.liftRed]
    refine le_of_eq_of_le (compLitW_dropSamplePtC_f8 _ _)
      ((compLitW_liftC_le _ _ _ _ (sessTbl_post_litW_zero _ C K Dh encPt encT decT lam) _).trans ?_)
    simp only [compLitW, exprLitW, Expr.v0, Expr.v2, compLitW_renameM,
      compLitW_elimDynComp_eq idA idB]; omega
  exact ⟨by omega, by omega⟩

end SessElimSums

/-- **Lifted `dynSimFig8` code sums**. -/
theorem dynSimFig8_lifted_sums {ℓ w n : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ) (hWin : RAMWordWindow w) (_hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    let RL := liftSessBaseRed ℓ Pt (Fig8G Pt ℓ) C K Dh encPt encT decT lam (fig8SmIface ℓ Pt)
      (dynSimFig8 (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT lam qep q)
    compNodes RL.init + compNodes RL.handle + compNodes RL.finish ≤ 562037024 ∧
    compLitW RL.init + compLitW RL.handle + compLitW RL.finish ≤ 210763776 := by
  have hB : GRedBounded
      (instDynRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
        ⟨default⟩ ⟨default⟩ (dynSimFig8Ext (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT lam qep q))
      (fun _ => 1) (fun _ => 0) q q (ratchetCostBudget q (min qep (q + 4) + 1)) := by
    rw [dynSimFig8_inst, v1SessionRedsHaltedClamped_simFig8_eq]
    exact simFig8RedProgHalted_gRedBounded
      ℓ C K _ _ Dh encPt encT decT lam (min qep (q + 4)) q (by omega)
  exact elimDynRedSess_lifted_sums (qep' := min qep (q + 4) + 1) (W := Fig8G Pt ℓ)
    (I := fig8SmIface ℓ Pt) (by omega) hWin hW _ _ hB

/-- **Lifted `dynSimDeliverForge` code sums**. -/
theorem dynSimDeliverForge_lifted_sums {ℓ w n : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (qep q : ℕ) (hWin : RAMWordWindow w) (_hℓ : ℓ < 10 ^ 6)
    (hW : RAMWidthOK w (2 * sessionRAMTimeMax ℓ qep q n) n) :
    let RL := liftSessBaseRed ℓ Pt (Fig8DFG Pt ℓ) C K Dh encPt encT decT lam
      (fig8SmIfaceDF ℓ Pt)
      (dynSimDeliverForge (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT lam qep q)
    compNodes RL.init + compNodes RL.handle + compNodes RL.finish ≤ 562037024 ∧
    compLitW RL.init + compLitW RL.handle + compLitW RL.finish ≤ 210763776 := by
  have hB : GRedBounded
      (instDynRed (pureOpLiftSession ℓ Pt C K Dh encPt encT decT lam)
        ⟨default⟩ ⟨default⟩
        (dynSimDeliverForgeExt (Pt := Pt) (ℓ := ℓ) C K Dh encPt encT decT lam qep q))
      (fun _ => 1) (fun _ => 0) q q (ratchetCostBudget q (min qep (q + 4) + 1)) := by
    rw [dynSimDeliverForge_inst, v1SessionRedsHaltedClamped_simDeliverForge_eq]
    exact simDeliverForgeRedProgHalted_gRedBounded
      C K _ _ Dh encPt encT decT lam (min qep (q + 4)) q (by omega)
  exact elimDynRedSess_lifted_sums (qep' := min qep (q + 4) + 1) (W := Fig8DFG Pt ℓ)
    (I := fig8SmIfaceDF ℓ Pt) (by omega) hWin hW _ _ hB

end Computational.Proofs.WordRAM.Session.SimDynCodeSums
