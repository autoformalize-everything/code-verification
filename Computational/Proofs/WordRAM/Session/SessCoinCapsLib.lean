/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Compile.CodeSize  -- proof-setup: allow-public-import compLitW / compNodes appear in exported statements
public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth  -- proof-setup: allow-public-import dslCompSize appears in exported statements
public import Computational.Proofs.WordRAM.Compile.ReSamp  -- proof-setup: allow-public-import reSampC / reSampR appear in exported statements
public import Computational.Proofs.ReductionDsl.OpQuery  -- proof-setup: allow-public-import liftC / liftE / guardQ appear in exported statements
public import Computational.Proofs.ReductionDsl.OpQuerySess  -- proof-setup: allow-public-import sessTbl appears in exported statements
public import Computational.Proofs.WordRAM.Session.LiftCompileSessPt  -- proof-setup: allow-public-import liftSessCoinBaseRed / dropSamplePtC appear in exported statements
import Computational.Proofs.WordRAM.Session.SpkSessQuery
import Computational.Proofs.WordRAM.Session.Fig8LiftNodes

/-!
# Coin-reduction code-size library (`Session/SessCoinCapsLib`)

**Not trusted.** Proof-side only. Public `compLitW` / `compNodes` transfers for coin reductions
`reSampR f (liftSessCoinBaseRed … R)`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open ReductionDsl (Comp CostedReduction Expr GameCodec Iface Ops Sig Ty Var atomicSessionOps
  atomicSig coinOnlyIface)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.SessCoinCapsLib

open Computational.Proofs.ReductionDsl.OpQuery (OpQ OpQTbl SampQTbl TEmbed guardQ liftC liftE qFree)
open Computational.Proofs.ReductionDsl.OpQuerySess (OpQTbl.sum sessTbl)
open Computational.Proofs.WordRAM.Compile.CodeSize (compLitW compLitW_le compNodes exprLitW
  exprNodes)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (compSize_le_two_dslCompSize dslCompSize
  dslExprSize)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampR)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (coinEmb dropSamplePtC inlOpsC inlOpsE
  isSamplePt liftSessCoinBaseRed noSamp noSamplePt_sessCoinPt_liftC ptStblC sessCoinBaseIface
  sessCoinPtIface sessTblC withAtomicSmp)
open Computational.Proofs.WordRAM.Session.SpkSessQuery (compNodes_dropSamplePtC_eq
  compNodes_liftC_le exprNodes_inlOps exprNodes_inrOps)
open Computational.Proofs.WordRAM.Session.Fig8LiftNodes (compNodes_reSampC_eq)

/-! ## §1. `compLitW` transfers -/

theorem exprLitW_renameM {S : Sig} {O : Ops S} {Γ Δ : List (Ty S)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    ∀ {t : Ty S} (e : Expr O Γ t), exprLitW (e.renameM ξ) = exprLitW e
  | _, .var _ | _, .unit | _, .bool _ | _, .nat _ | _, .none | _, .nil => rfl
  | _, .op _ a | _, .mulK _ a | _, .divK _ a | _, .modK _ a | _, .not a | _, .fst a
  | _, .snd a | _, .inl a | _, .inr a | _, .some a | _, .len a | _, .tconst a => by
      simp only [Expr.renameM, exprLitW, exprLitW_renameM _ a]
  | _, .add a b | _, .sub a b | _, .lt a b | _, .eqN a b | _, .and a b | _, .pair a b
  | _, .cons a b | _, .take a b | _, .appendL _ a b | _, .findB _ a b | _, .anyB _ a b
  | _, .mapB _ a b | _, .tget a b | _, .letE a b => by
      simp only [Expr.renameM, exprLitW, exprLitW_renameM _ a, exprLitW_renameM _ b]
  | _, .ite a b c | _, .caseOpt a b c | _, .caseSum a b c | _, .foldrB _ a b c
  | _, .tset a b c => by
      simp only [Expr.renameM, exprLitW, exprLitW_renameM _ a, exprLitW_renameM _ b,
        exprLitW_renameM _ c]

theorem compLitW_renameM {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) :
    ∀ {t : Ty S} (c : Comp O I Γ t), compLitW (c.renameM ξ) = compLitW c
  | _, .ret e | _, .sample _ e | _, .query _ e => exprLitW_renameM ξ e
  | _, .bind c k => by
      simp only [Comp.renameM, compLitW, compLitW_renameM _ c, compLitW_renameM _ k]
  | _, .ite b c d | _, .caseOpt b c d | _, .caseSum b c d => by
      simp only [Comp.renameM, compLitW, exprLitW_renameM _ b, compLitW_renameM _ c,
        compLitW_renameM _ d]
  | _, .iter _ e body | _, .findM _ e body | _, .anyM _ e body | _, .mapM _ e body => by
      simp only [Comp.renameM, compLitW, exprLitW_renameM _ e, compLitW_renameM _ body]
  | _, .consumeFirstM _ l p mk => by
      simp only [Comp.renameM, compLitW, exprLitW_renameM _ l, compLitW_renameM _ p,
        exprLitW_renameM _ mk]
  | _, .foldM _ l z f => by
      simp only [Comp.renameM, compLitW, exprLitW_renameM _ l, exprLitW_renameM _ z,
        compLitW_renameM _ f]

theorem exprLitW_inlOps {S : Sig} {O₁ O₂ : Ops S} {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O₁ Γ t) : exprLitW (e.inlOps (O₂ := O₂)) = exprLitW e := by
  induction e with
  | op _ _ ih => exact ih
  | _ => simp only [Expr.inlOps, exprLitW, *]

theorem exprLitW_inrOps {S : Sig} {O₁ O₂ : Ops S} {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O₂ Γ t) : exprLitW (e.inrOps (O₁ := O₁)) = exprLitW e := by
  induction e with
  | op _ _ ih => exact ih
  | _ => simp only [Expr.inrOps, exprLitW, *]

theorem exprLitW_inlOpsE {S : Sig} {O₁ O₂ : Ops S} {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O₁ Γ t) : exprLitW (inlOpsE (O₂ := O₂) e) = exprLitW e := by
  induction e with
  | op _ _ ih => exact ih
  | _ => simp only [inlOpsE, exprLitW, *]

theorem compLitW_inlOpsC {S : Sig} {O₁ O₂ : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ : List (Ty S)} {t : Ty S} (c : Comp O₁ I Γ t) :
    compLitW (inlOpsC (O₂ := O₂) c) = compLitW c := by
  induction c <;> simp only [inlOpsC, compLitW, exprLitW_inlOpsE, *]

theorem compLitW_reSampC {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (f : SampFn I) {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    compLitW (reSampC f c) = compLitW c := by
  induction c with
  | ret _ | sample _ _ | query _ _ => rfl
  | _ => simp only [reSampC, compLitW, *]

theorem compLitW_dropSamplePtC {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
    {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T} :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (c : Comp O (withAtomicSmp J) Γ t) (h : noSamp isSamplePt c = true),
      compLitW (dropSamplePtC c h) = compLitW c
  | _, _, .ret _, _ | _, _, .query _ _, _ => rfl
  | _, _, .sample s _, h => by
      rcases s with _ | _ | (_ | _ | _ | _) <;> first | rfl | exact nomatch h
  | _, _, .bind c k, h | _, _, .ite _ c k, h | _, _, .caseOpt _ c k, h
  | _, _, .caseSum _ c k, h => by
      simp only [noSamp, Bool.and_eq_true] at h
      simp only [dropSamplePtC, compLitW, compLitW_dropSamplePtC c h.1,
        compLitW_dropSamplePtC k h.2]
  | _, _, .iter _ _ b, h | _, _, .findM _ _ b, h | _, _, .anyM _ _ b, h | _, _, .mapM _ _ b, h
  | _, _, .consumeFirstM _ _ b _, h | _, _, .foldM _ _ _ b, h => by
      simp only [dropSamplePtC, compLitW, compLitW_dropSamplePtC b h]

section OpQSumProps

variable {S : Sig} {O₁ O₂ : Ops S} {ι' : Type} {T' : OracleSpec ι'}

theorem opQ_map_inl_litW {o : O₁.Op} :
    ∀ (opt : Option (OpQ O₁ T' o)) (h : opt.isSome = true)
      (hm : (opt.map fun io =>
        OpQ.mk (O := O₁.sum O₂) (o := .inl o) io.q io.raw io.dec
          (io.post.inlOps (O₂ := O₂))).isSome = true),
      exprLitW (((opt.map fun io =>
        OpQ.mk (O := O₁.sum O₂) (o := .inl o) io.q io.raw io.dec
          (io.post.inlOps (O₂ := O₂))).get hm).post) =
        exprLitW ((opt.get h).post)
  | some _, _, _ => exprLitW_inlOps _

theorem opQ_map_inr_litW {o : O₂.Op} :
    ∀ (opt : Option (OpQ O₂ T' o)) (h : opt.isSome = true)
      (hm : (opt.map fun io =>
        OpQ.mk (O := O₁.sum O₂) (o := .inr o) io.q io.raw io.dec
          (io.post.inrOps (O₁ := O₁))).isSome = true),
      exprLitW (((opt.map fun io =>
        OpQ.mk (O := O₁.sum O₂) (o := .inr o) io.q io.raw io.dec
          (io.post.inrOps (O₁ := O₁))).get hm).post) =
        exprLitW ((opt.get h).post)
  | some _, _, _ => exprLitW_inrOps _

theorem opQTbl_sum_post_litW_zero (t₁ : OpQTbl O₁ T') (t₂ : OpQTbl O₂ T')
    (h₁ : ∀ o (h : (t₁ o).isSome = true), exprLitW (((t₁ o).get h).post) = 0)
    (h₂ : ∀ o (h : (t₂ o).isSome = true), exprLitW (((t₂ o).get h).post) = 0) :
    ∀ (o : (Ops.sum O₁ O₂).Op) (h : (OpQTbl.sum t₁ t₂ o).isSome = true),
      exprLitW (((OpQTbl.sum t₁ t₂ o).get h).post) = 0
  | .inl o, h =>
      have ho : (t₁ o).isSome = true := by simpa [OpQTbl.sum] using h
      (opQ_map_inl_litW (t₁ o) ho h).trans (h₁ o ho)
  | .inr o, h =>
      have ho : (t₂ o).isSome = true := by simpa [OpQTbl.sum] using h
      (opQ_map_inr_litW (t₂ o) ho h).trans (h₂ o ho)

end OpQSumProps

theorem sessTbl_post_litW_zero {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ι' : Type} {T' : OracleSpec ι'} (emb : TEmbed (sessPrimSpec ℓ Pt) T')
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    ∀ (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op)
      (h : (sessTbl ℓ Pt emb C K Dh encPt encT decT lam o).isSome = true),
      exprLitW (((sessTbl ℓ Pt emb C K Dh encPt encT decT lam o).get h).post) = 0 :=
  opQTbl_sum_post_litW_zero _ _
    (opQTbl_sum_post_litW_zero _ _
      (opQTbl_sum_post_litW_zero _ _
        (opQTbl_sum_post_litW_zero _ _ (fun _ h => nomatch h)
          (opQTbl_sum_post_litW_zero _ _ (fun o _ => by cases o; rfl) (fun o _ => by cases o <;> rfl)))
        (fun o _ => by cases o <;> rfl))
      (opQTbl_sum_post_litW_zero _ _ (fun o _ => by cases o; rfl) (fun o _ => by cases o <;> rfl)))
    (fun o _ => by cases o <;> rfl)

theorem compLitW_guardQ_le {S : Sig} {O : Ops S} {ι₀ : Type} {T₀ : OracleSpec ι₀}
    {I' : Iface S T₀} {ι' : Type} {T' : OracleSpec ι'} (tbl : OpQTbl O T')
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) (c : Comp O I' Γ t) :
    compLitW (guardQ tbl e c) ≤ max (exprLitW e) (compLitW c) := by
  unfold guardQ; split_ifs; exact le_max_left _ _; exact le_max_right _ _

theorem compLitW_liftE_le {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T')
    (hpost : ∀ o (h : (tbl o).isSome = true), exprLitW (((tbl o).get h).post) = 0) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      compLitW (liftE I Emb tbl stbl e) ≤ 2 * exprLitW e
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => by
      simp [liftE, compLitW, exprLitW]
  | Γ, _, .op o a => by
      have iha := compLitW_liftE_le I Emb tbl stbl hpost a
      dsimp only [liftE]
      split_ifs with h
      · have hp : exprLitW (((tbl o).get h).postE Γ) = 0 :=
          (exprLitW_renameM _ (((tbl o).get h).post)).trans (hpost o h)
        dsimp only [compLitW, exprLitW]
        exact (Nat.add_le_add iha (Nat.add_le_add le_rfl hp.le)).trans (by omega)
      · exact (compLitW_guardQ_le tbl (.op o a) _).trans
          (by simp only [compLitW, exprLitW]; omega)
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => by
      have iha := compLitW_liftE_le I Emb tbl stbl hpost a
      exact (compLitW_guardQ_le tbl _ _).trans (by simp only [compLitW, exprLitW]; omega)
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .tget a b | _, _, .letE a b | _, _, .findB _ a b | _, _, .anyB _ a b
  | _, _, .mapB _ a b => by
      have iha := compLitW_liftE_le I Emb tbl stbl hpost a
      have ihb := compLitW_liftE_le I Emb tbl stbl hpost b
      exact (compLitW_guardQ_le tbl _ _).trans
        (by simp only [Comp.wk1, compLitW_renameM, compLitW, exprLitW]; omega)
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => by
      have iha := compLitW_liftE_le I Emb tbl stbl hpost a
      have ihb := compLitW_liftE_le I Emb tbl stbl hpost b
      have ihc := compLitW_liftE_le I Emb tbl stbl hpost c
      exact (compLitW_guardQ_le tbl _ _).trans
        (by simp only [Comp.wk1, Comp.wk2, compLitW_renameM, compLitW, exprLitW]; omega)

theorem compLitW_liftC_le {S : Sig} {O : Ops S} {ι ι' : Type} {T : OracleSpec ι}
    {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T') (tbl : OpQTbl O T')
    (stbl : SampQTbl I T')
    (hpost : ∀ o (h : (tbl o).isSome = true), exprLitW (((tbl o).get h).post) = 0) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      compLitW (liftC I Emb tbl stbl c) ≤ 3 * compLitW c
  | _, _, .ret e => by
      have := compLitW_liftE_le I Emb tbl stbl hpost e; simp only [liftC, compLitW]; omega
  | _, _, .bind c k => by
      have := compLitW_liftC_le I Emb tbl stbl hpost c
      have := compLitW_liftC_le I Emb tbl stbl hpost k
      simp only [liftC, compLitW]; omega
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d => by
      have := compLitW_liftE_le I Emb tbl stbl hpost b
      have := compLitW_liftC_le I Emb tbl stbl hpost c
      have := compLitW_liftC_le I Emb tbl stbl hpost d
      dsimp only [liftC]
      split_ifs <;> simp only [Comp.wk1, compLitW_renameM, compLitW, exprLitW] <;> omega
  | _, _, .sample s e => by
      have := compLitW_liftE_le I Emb tbl stbl hpost e
      simp only [liftC]
      by_cases hs : (stbl s).isSome = true
      · rw [dite_eq_left_of_eq_true (eq_true hs)]
        by_cases hq : qFree tbl e = true
        · simp only [hq, ↓reduceIte, compLitW]
          dsimp only [Computational.Proofs.ReductionDsl.OpQuery.withOpQ, Sum.elim]; omega
        · simp only [hq, Bool.false_eq_true, ↓reduceIte, compLitW, exprLitW]; omega
      · rw [dite_eq_right_of_eq_false (eq_false hs)]
        by_cases hq : qFree tbl e = true
        · simp only [hq, ↓reduceIte, compLitW]
          dsimp only [Computational.Proofs.ReductionDsl.OpQuery.withOpQ, Sum.elim]; omega
        · simp only [hq, Bool.false_eq_true, ↓reduceIte, compLitW, exprLitW]; omega
  | _, _, .query _ e => by
      have := compLitW_liftE_le I Emb tbl stbl hpost e
      simp only [liftC]
      by_cases hq : qFree tbl e = true
      · simp only [hq, ↓reduceIte, compLitW]
        dsimp only [Computational.Proofs.ReductionDsl.OpQuery.withOpQ, Sum.elim]; omega
      · simp only [hq, Bool.false_eq_true, ↓reduceIte, compLitW, exprLitW]; omega
  | _, _, .iter _ e body | _, _, .findM _ e body | _, _, .anyM _ e body | _, _, .mapM _ e body => by
      have := compLitW_liftE_le I Emb tbl stbl hpost e
      have := compLitW_liftC_le I Emb tbl stbl hpost body
      dsimp only [liftC]; split_ifs <;> simp only [compLitW_renameM, compLitW, exprLitW] <;> omega
  | _, _, .consumeFirstM _ l p mk => by
      have := compLitW_liftE_le I Emb tbl stbl hpost l
      have := compLitW_liftC_le I Emb tbl stbl hpost p
      have := compLitW_liftE_le I Emb tbl stbl hpost mk
      dsimp only [liftC]; split_ifs <;> simp only [compLitW_renameM, compLitW, exprLitW] <;> omega
  | _, _, .foldM _ l z fn => by
      have := compLitW_liftE_le I Emb tbl stbl hpost l
      have := compLitW_liftE_le I Emb tbl stbl hpost z
      have := compLitW_liftC_le I Emb tbl stbl hpost fn
      dsimp only [liftC]
      split_ifs <;> simp only [Comp.wk1, compLitW_renameM, compLitW, exprLitW] <;> omega

theorem dslExprSize_le_size {S : Sig} {O : Ops S} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t), dslExprSize e ≤ e.size := by
  intro Γ t e
  induction e <;> (dsimp only [dslExprSize, Expr.size]; omega)

theorem dslCompSize_le_size {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t), dslCompSize c ≤ c.size := by
  intro Γ t c
  induction c with
  | ret e | sample _ e | query _ e =>
      have := dslExprSize_le_size e; dsimp only [dslCompSize, Comp.size]; omega
  | bind _ _ ih1 ih2 => dsimp only [dslCompSize, Comp.size]; omega
  | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 =>
      have := dslExprSize_le_size b; dsimp only [dslCompSize, Comp.size]; omega
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
      have := dslExprSize_le_size e; dsimp only [dslCompSize, Comp.size]; omega
  | consumeFirstM _ l _ mk ih =>
      have := dslExprSize_le_size l; have := dslExprSize_le_size mk
      dsimp only [dslCompSize, Comp.size]; omega
  | foldM _ l z _ ih =>
      have := dslExprSize_le_size l; have := dslExprSize_le_size z
      dsimp only [dslCompSize, Comp.size]; omega

theorem compLitW_le_four_size {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    compLitW c ≤ 4 * c.size := by
  have := compLitW_le c; have := compSize_le_two_dslCompSize c; have := dslCompSize_le_size c
  omega

/-! ## §2. `sessTbl` post-processing expressions have `≤ 4` nodes -/

section OpQSumNodes

variable {S : Sig} {O₁ O₂ : Ops S} {ι' : Type} {T' : OracleSpec ι'}

theorem opQ_map_inl_nodes {o : O₁.Op} :
    ∀ (opt : Option (OpQ O₁ T' o)) (h : opt.isSome = true)
      (hm : (opt.map fun io =>
        OpQ.mk (O := O₁.sum O₂) (o := .inl o) io.q io.raw io.dec
          (io.post.inlOps (O₂ := O₂))).isSome = true),
      exprNodes (((opt.map fun io =>
        OpQ.mk (O := O₁.sum O₂) (o := .inl o) io.q io.raw io.dec
          (io.post.inlOps (O₂ := O₂))).get hm).post) =
        exprNodes ((opt.get h).post)
  | some _, _, _ => exprNodes_inlOps _

theorem opQ_map_inr_nodes {o : O₂.Op} :
    ∀ (opt : Option (OpQ O₂ T' o)) (h : opt.isSome = true)
      (hm : (opt.map fun io =>
        OpQ.mk (O := O₁.sum O₂) (o := .inr o) io.q io.raw io.dec
          (io.post.inrOps (O₁ := O₁))).isSome = true),
      exprNodes (((opt.map fun io =>
        OpQ.mk (O := O₁.sum O₂) (o := .inr o) io.q io.raw io.dec
          (io.post.inrOps (O₁ := O₁))).get hm).post) =
        exprNodes ((opt.get h).post)
  | some _, _, _ => exprNodes_inrOps _

theorem opQTbl_sum_post_exprNodes (t₁ : OpQTbl O₁ T') (t₂ : OpQTbl O₂ T')
    (h₁ : ∀ o (h : (t₁ o).isSome = true), exprNodes (((t₁ o).get h).post) ≤ 4)
    (h₂ : ∀ o (h : (t₂ o).isSome = true), exprNodes (((t₂ o).get h).post) ≤ 4) :
    ∀ (o : (Ops.sum O₁ O₂).Op)
      (h : (OpQTbl.sum t₁ t₂ o).isSome = true),
      exprNodes (((OpQTbl.sum t₁ t₂ o).get h).post) ≤ 4
  | .inl o, h =>
      have ho : (t₁ o).isSome = true := by simpa [OpQTbl.sum] using h
      (opQ_map_inl_nodes (t₁ o) ho h).le.trans (h₁ o ho)
  | .inr o, h =>
      have ho : (t₂ o).isSome = true := by simpa [OpQTbl.sum] using h
      (opQ_map_inr_nodes (t₂ o) ho h).le.trans (h₂ o ho)

end OpQSumNodes

theorem sessTbl_post_exprNodes {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ι' : Type} {T' : OracleSpec ι'} (emb : TEmbed (sessPrimSpec ℓ Pt) T')
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    ∀ (o : (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam).Op)
      (h : (sessTbl ℓ Pt emb C K Dh encPt encT decT lam o).isSome = true),
      exprNodes (((sessTbl ℓ Pt emb C K Dh encPt encT decT lam o).get h).post) ≤ 4 :=
  opQTbl_sum_post_exprNodes _ _
    (opQTbl_sum_post_exprNodes _ _
      (opQTbl_sum_post_exprNodes _ _
        (opQTbl_sum_post_exprNodes _ _ (fun _ h => nomatch h)
          (opQTbl_sum_post_exprNodes _ _
            (fun o _ => by
              cases o; dsimp only [Computational.Proofs.ReductionDsl.OpQuerySess.ptEncTbl,
                Option.get, exprNodes]; omega)
            (fun _ _ => by
              dsimp only [Computational.Proofs.ReductionDsl.OpQuerySess.symTbl, Option.get,
                exprNodes]; omega)))
        (fun _ _ => by
          dsimp only [Computational.Proofs.ReductionDsl.OpQuerySess.grpTbl, Option.get, exprNodes]
          omega))
      (opQTbl_sum_post_exprNodes _ _
        (fun o _ => by
          cases o; dsimp only [Computational.Proofs.ReductionDsl.OpQuerySess.ptDecTbl, Option.get,
            exprNodes]; omega)
        (fun o _ => by
          cases o <;>
            (dsimp only [Computational.Proofs.ReductionDsl.OpQuerySess.curveTbl, Option.get,
              exprNodes]; omega))))
    (fun _ _ => by
      dsimp only [Computational.Proofs.ReductionDsl.OpQuerySess.spqrTbl, Option.get, exprNodes]
      omega)

/-! ## §3. Coin-lift transfers -/

section CoinLiftTransfers

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  (f : SampFn (sessCoinBaseIface ℓ Pt C K Dh encPt encT decT lam))

/-- `compNodes` of a re-sampled coin-lifted computation is `≤ 32×` the source. -/
theorem compNodes_reSamp_liftCoin_le {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt) Γ t) :
    compNodes (reSampC f (dropSamplePtC (J := sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam)
      (liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) cm)
      (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam cm))) ≤ 32 * compNodes cm := by
  rw [compNodes_reSampC_eq]
  have hd := compNodes_dropSamplePtC_eq (J := sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam)
    (liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
      (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) cm)
    (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam cm)
  rw [hd]
  exact compNodes_liftC_le _ _ _ _ (sessTbl_post_exprNodes _ C K Dh encPt encT decT lam) cm

/-- `compLitW` of a re-sampled coin-lifted computation is `≤ 3×` the source. -/
theorem compLitW_reSamp_liftCoin_le {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt) Γ t) :
    compLitW (reSampC f (dropSamplePtC (J := sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam)
      (liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
        (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) cm)
      (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam cm))) ≤ 3 * compLitW cm := by
  rw [compLitW_reSampC]
  have hd := compLitW_dropSamplePtC (J := sessCoinPtIface ℓ Pt C K Dh encPt encT decT lam)
    (liftC (coinOnlyIface ℓ Pt) (coinEmb (sessPrimSpec ℓ Pt))
      (sessTblC ℓ Pt C K Dh encPt encT decT lam) (ptStblC ℓ Pt) cm)
    (noSamplePt_sessCoinPt_liftC C K Dh encPt encT decT lam cm)
  rw [hd]
  exact compLitW_liftC_le _ _ _ _ (sessTbl_post_litW_zero _ C K Dh encPt encT decT lam) cm

variable {κ : Type} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
  {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
  (R : CostedReduction (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (coinOnlyIface ℓ Pt)
    G Cd rIn aIn aOut out)

theorem compNodes_liftSessCoinBase_init_le :
    compNodes (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)).init ≤
      32 * compNodes R.init := compNodes_reSamp_liftCoin_le f R.init

theorem compNodes_liftSessCoinBase_handle_le :
    compNodes (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)).handle ≤
      32 * compNodes R.handle := compNodes_reSamp_liftCoin_le f R.handle

theorem compNodes_liftSessCoinBase_finish_le :
    compNodes (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)).finish ≤
      32 * compNodes R.finish := compNodes_reSamp_liftCoin_le f R.finish

theorem compLitW_liftSessCoinBase_init_le :
    compLitW (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)).init ≤
      3 * compLitW R.init := compLitW_reSamp_liftCoin_le f R.init

theorem compLitW_liftSessCoinBase_handle_le :
    compLitW (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)).handle ≤
      3 * compLitW R.handle := compLitW_reSamp_liftCoin_le f R.handle

theorem compLitW_liftSessCoinBase_finish_le :
    compLitW (reSampR f (liftSessCoinBaseRed ℓ Pt C K Dh encPt encT decT lam R)).finish ≤
      3 * compLitW R.finish := compLitW_reSamp_liftCoin_le f R.finish

end CoinLiftTransfers

end Computational.Proofs.WordRAM.Session.SessCoinCapsLib
