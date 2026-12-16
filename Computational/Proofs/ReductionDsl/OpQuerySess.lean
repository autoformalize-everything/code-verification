/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.ReductionDsl.OpQuery  -- proof-setup: allow-public-import (OpQ, OpQTbl, TEmbed)
public import Computational.Proofs.IntermediateSpecs.ReductionDsl.AtomicOps

/-!
# Op-as-query tables onto the session primitive oracle (untrusted)

Concrete `OpQTbl`s sending `AtomicOps` primitives to `SessionPrim.sessPrimSpec` queries through
`pe : TEmbed (sessPrimSpec ℓ Pt) T'`, plus `TblOK` combinators and deterministic correctness proofs.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.ReductionDsl.OpQuerySess

open OracleSpec OracleComp
open _root_.ReductionDsl (Sig Ops Expr AtomicSymOp AtomicGroupOp AtomicSpqrKemOp atomicSymOps
  atomicGroupOps atomicSpqrKemOps atomicPtEncOps atomicPtDecOps atomicCurveCheckOps atomicFsOps
  atomicFig8Ops atomicSessionOps atomicAdapterOps)
open _root_.SessionPrim (sessPrimSpec SessPrimQuery SessOp isSessPrimSample symDom symCod symEval
  grpDom grpCod grpEval spqrDom spqrCod spqrEval)
open _root_.CryptoVerification.E2E (Bytes)
open _root_.CryptoVerification.LibsignalSpqrV1 (MlKem)
open _root_.CryptoGames.CKA (DHFun)
open _root_.CryptoGames.LibsignalSession (Crypto PublicKey)
open Computational.Proofs.ReductionDsl.OpQuery (OpQ OpQTbl TEmbed)

/-! ## Generic combinators -/

section Generic

variable {S : Sig} {ι' : Type} {T' : OracleSpec ι'}

/-- The empty table: every op stays an op. -/
@[expose] def OpQTbl.none' (O : Ops S) : OpQTbl O T' := fun _ => none

/-- Table on `Ops.sum O₁ O₂` from tables on the summands. -/
@[expose] def OpQTbl.sum {O₁ O₂ : Ops S} (t₁ : OpQTbl O₁ T') (t₂ : OpQTbl O₂ T') :
    OpQTbl (Ops.sum O₁ O₂) T'
  | .inl o => (t₁ o).map fun e => ⟨e.q, e.raw, e.dec, e.post.inlOps⟩
  | .inr o => (t₂ o).map fun e => ⟨e.q, e.raw, e.dec, e.post.inrOps⟩

/-- Every tabled op's query, answered by `ans` and decoded, is `pure (O.eval o x)`. -/
@[expose] def TblOK {ι : Type} {T : OracleSpec ι} (O : Ops S) (tbl : OpQTbl O T')
    (ans : QueryImpl T' (OracleComp T)) : Prop :=
  ∀ (o : O.Op) (e : OpQ O T' o), tbl o = some e → ∀ x : (O.dom o).denote,
    e.out x <$> ans (e.q x) = pure (O.eval o x)

variable {ι : Type} {T : OracleSpec ι} {ans : QueryImpl T' (OracleComp T)}

theorem TblOK.none' (O : Ops S) : TblOK O (OpQTbl.none' O) ans :=
  fun _ _ he => by simp [OpQTbl.none'] at he

theorem TblOK.sum {O₁ O₂ : Ops S} {t₁ : OpQTbl O₁ T'} {t₂ : OpQTbl O₂ T'}
    (h₁ : TblOK O₁ t₁ ans) (h₂ : TblOK O₂ t₂ ans) : TblOK (Ops.sum O₁ O₂) (OpQTbl.sum t₁ t₂) ans := by
  intro o e he x; rcases o with o | o
  · cases ha : t₁ o with
    | none => simp [OpQTbl.sum, ha] at he
    | some a =>
      simp only [OpQTbl.sum, ha, Option.map_some, Option.some.injEq] at he; subst he
      have hf : OpQ.out (O := Ops.sum O₁ O₂) (o := Sum.inl o)
          { q := a.q, raw := a.raw, dec := a.dec, post := a.post.inlOps } x = a.out x :=
        funext fun _ => Expr.inlOps_eval _ _
      exact (congrArg (· <$> ans (a.q x)) hf).trans (h₁ o a ha x)
  · cases ha : t₂ o with
    | none => simp [OpQTbl.sum, ha] at he
    | some a =>
      simp only [OpQTbl.sum, ha, Option.map_some, Option.some.injEq] at he; subst he
      have hf : OpQ.out (O := Ops.sum O₁ O₂) (o := Sum.inr o)
          { q := a.q, raw := a.raw, dec := a.dec, post := a.post.inrOps } x = a.out x :=
        funext fun _ => Expr.inrOps_eval _ _
      exact (congrArg (· <$> ans (a.q x)) hf).trans (h₂ o a ha x)

/-- `TblOK` is the `op` field of `OpQuery.AnsOK`. -/
theorem TblOK.ansOp {O : Ops S} {tbl : OpQTbl O T'} (h : TblOK O tbl ans) :
    ∀ (o : O.Op) (hs : (tbl o).isSome = true) (x : (O.dom o).denote),
      ((tbl o).get hs).out x <$> ans (((tbl o).get hs).q x) = pure (O.eval o x) :=
  fun o hs x => h o _ (Option.some_get hs).symm x

end Generic

/-! ## Session primitive sub-tables -/

section Sess

variable (ℓ : ℕ) (Pt : Type) {ι' : Type} {T' : OracleSpec ι'}
  (pe : TEmbed (sessPrimSpec ℓ Pt) T')

@[expose] def symIn : (o : AtomicSymOp) → (AtomicSymOp.dom ℓ Pt o).denote → symDom ℓ o := by
  intro o; cases o <;> exact id
@[expose] def symOut : (o : AtomicSymOp) → symCod ℓ o → (AtomicSymOp.cod ℓ Pt o).denote := by
  intro o; cases o <;> exact id

@[expose] def grpIn : (o : AtomicGroupOp) → (AtomicGroupOp.dom ℓ Pt o).denote → grpDom Pt o := by
  intro o; cases o <;> exact id
@[expose] def grpOut : (o : AtomicGroupOp) → grpCod Pt o → (AtomicGroupOp.cod ℓ Pt o).denote := by
  intro o; cases o <;> exact id

@[expose] def spqrIn : (o : AtomicSpqrKemOp) → (AtomicSpqrKemOp.dom ℓ Pt o).denote → spqrDom o := by
  intro o; cases o <;> exact id
@[expose] def spqrOut : (o : AtomicSpqrKemOp) → spqrCod o → (AtomicSpqrKemOp.cod ℓ Pt o).denote := by
  intro o; cases o <;> exact id

@[expose] def symTbl (C : Crypto) : OpQTbl (atomicSymOps ℓ Pt C) T' := fun o =>
  some { q := fun x => pe.emb ⟨.sym o, symIn ℓ Pt o x⟩
         dec := fun x a => symOut ℓ Pt o (pe.cast ⟨.sym o, symIn ℓ Pt o x⟩ a) }

@[expose] def grpTbl [DecidableEq Pt] [Zero Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (lam : Pt) : OpQTbl (atomicGroupOps ℓ Pt C Dh encPt lam) T' := fun o =>
  some { q := fun x => pe.emb ⟨.grp o, grpIn ℓ Pt o x⟩
         dec := fun x a => grpOut ℓ Pt o (pe.cast ⟨.grp o, grpIn ℓ Pt o x⟩ a) }

@[expose] def spqrTbl (C : Crypto) (K : MlKem) : OpQTbl (atomicSpqrKemOps ℓ Pt C K) T' := fun o =>
  some { q := fun x => pe.emb ⟨.spqr o, spqrIn ℓ Pt o x⟩
         dec := fun x a => spqrOut ℓ Pt o (pe.cast ⟨.spqr o, spqrIn ℓ Pt o x⟩ a) }

@[expose] def ptEncTbl (encT : Pt → PublicKey) : OpQTbl (atomicPtEncOps ℓ encT) T'
  | .ptEncPk => some { q := fun x => pe.emb ⟨.ptEnc, x⟩, dec := fun x a => pe.cast ⟨.ptEnc, x⟩ a }

@[expose] def ptDecTbl (decT : PublicKey → Option Pt) : OpQTbl (atomicPtDecOps ℓ decT) T'
  | .ptDecPk => some { q := fun x => pe.emb ⟨.ptDec, x⟩, dec := fun x a => pe.cast ⟨.ptDec, x⟩ a }

@[expose] def curveTbl (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    OpQTbl (atomicCurveCheckOps ℓ decT encT) T'
  | .decEncCheck =>
    some { q := fun x => pe.emb ⟨.curve .decEncCheck, x⟩
           dec := fun x a => pe.cast ⟨.curve .decEncCheck, x⟩ a }
  | .checkRatchetKeyOnCurve =>
    some { q := fun x => pe.emb ⟨.curve .checkRatchetKeyOnCurve, x⟩
           dec := fun x a => pe.cast ⟨.curve .checkRatchetKeyOnCurve, x⟩ a }

@[expose] def fsTbl (C : Crypto) (encT : Pt → PublicKey) : OpQTbl (atomicFsOps ℓ Pt C encT) T' :=
  OpQTbl.sum (OpQTbl.none' _) (OpQTbl.sum (ptEncTbl ℓ Pt pe encT) (symTbl ℓ Pt pe C))

@[expose] def fig8Tbl [DecidableEq Pt] [Zero Pt] (C : Crypto) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (lam : Pt) :
    OpQTbl (atomicFig8Ops ℓ Pt C Dh encPt encT lam) T' :=
  OpQTbl.sum (fsTbl ℓ Pt pe C encT) (grpTbl ℓ Pt pe C Dh encPt lam)

@[expose] def sessTbl [DecidableEq Pt] [Zero Pt] (C : Crypto) (K : MlKem)
    (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (decT : PublicKey → Option Pt) (lam : Pt) :
    OpQTbl (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) T' :=
  OpQTbl.sum
    (OpQTbl.sum (fig8Tbl ℓ Pt pe C Dh encPt encT lam)
      (OpQTbl.sum (ptDecTbl ℓ Pt pe decT) (curveTbl ℓ Pt pe decT encT)))
    (spqrTbl ℓ Pt pe C K)

@[expose] def adapterTbl (decT : PublicKey → Option Pt) (encT : Pt → PublicKey) :
    OpQTbl (atomicAdapterOps ℓ decT encT) T' :=
  OpQTbl.sum (OpQTbl.none' _) (curveTbl ℓ Pt pe decT encT)

variable [DecidableEq Pt] [Zero Pt] (C : Crypto) (K : MlKem)
  (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
  (decT : PublicKey → Option Pt) (lam : Pt)

/-- `ans` answers every non-sampling `sessPrimSpec` query (through `pe`) by `SessOp.eval`. -/
@[expose] def PrimDet {ι : Type} {T : OracleSpec ι} (ans : QueryImpl T' (OracleComp T)) : Prop :=
  ∀ q : SessPrimQuery ℓ Pt, isSessPrimSample q = false →
    pe.cast q <$> ans (pe.emb q) = pure (SessOp.eval ℓ Pt C K Dh encPt encT decT lam q.1 q.2)

variable {ℓ Pt pe C K Dh encPt encT decT lam}
variable {ι : Type} {T : OracleSpec ι} {ans : QueryImpl T' (OracleComp T)}

theorem PrimDet.map {β : Type} (hP : PrimDet ℓ Pt pe C K Dh encPt encT decT lam ans)
    (q : SessPrimQuery ℓ Pt) (hq : isSessPrimSample q = false)
    (f : (sessPrimSpec ℓ Pt) q → β) :
    (fun a => f (pe.cast q a)) <$> ans (pe.emb q) =
      pure (f (SessOp.eval ℓ Pt C K Dh encPt encT decT lam q.1 q.2)) := by
  rw [show (fun a => f (pe.cast q a)) = f ∘ pe.cast q from rfl, comp_map, hP q hq, map_pure]

theorem symTbl_ok (hP : PrimDet ℓ Pt pe C K Dh encPt encT decT lam ans) :
    TblOK (atomicSymOps ℓ Pt C) (symTbl ℓ Pt pe C) ans := fun o e he x => by
  simp only [symTbl, Option.some.injEq] at he; subst he
  exact (hP.map _ rfl _).trans (congrArg pure (by cases o <;> rfl))

theorem ptEncTbl_ok (hP : PrimDet ℓ Pt pe C K Dh encPt encT decT lam ans) :
    TblOK (atomicPtEncOps ℓ encT) (ptEncTbl ℓ Pt pe encT) ans := fun o e he x => by
  cases o; simp only [ptEncTbl, Option.some.injEq] at he; subst he; exact hP.map ⟨.ptEnc, x⟩ rfl id

theorem ptDecTbl_ok (hP : PrimDet ℓ Pt pe C K Dh encPt encT decT lam ans) :
    TblOK (atomicPtDecOps ℓ decT) (ptDecTbl ℓ Pt pe decT) ans := fun o e he x => by
  cases o; simp only [ptDecTbl, Option.some.injEq] at he; subst he; exact hP.map ⟨.ptDec, x⟩ rfl id

theorem fsTbl_ok (hP : PrimDet ℓ Pt pe C K Dh encPt encT decT lam ans) :
    TblOK (atomicFsOps ℓ Pt C encT) (fsTbl ℓ Pt pe C encT) ans :=
  (TblOK.none' _).sum ((ptEncTbl_ok hP).sum (symTbl_ok hP))

theorem fig8Tbl_ok (hP : PrimDet ℓ Pt pe C K Dh encPt encT decT lam ans) :
    TblOK (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (fig8Tbl ℓ Pt pe C Dh encPt encT lam) ans :=
  (fsTbl_ok hP).sum fun o e he x => by
    simp only [grpTbl, Option.some.injEq] at he; subst he
    exact (hP.map _ rfl _).trans (congrArg pure (by cases o <;> rfl))

theorem spqrTbl_ok (hP : PrimDet ℓ Pt pe C K Dh encPt encT decT lam ans) :
    TblOK (atomicSpqrKemOps ℓ Pt C K) (spqrTbl ℓ Pt pe C K) ans := fun o e he x => by
  simp only [spqrTbl, Option.some.injEq] at he; subst he
  exact (hP.map _ rfl _).trans (congrArg pure (by cases o <;> rfl))

private theorem curveTbl_ok (hP : PrimDet ℓ Pt pe C K Dh encPt encT decT lam ans) :
    TblOK (atomicCurveCheckOps ℓ decT encT) (curveTbl ℓ Pt pe decT encT) ans := fun o e he x => by
  cases o <;> simp only [curveTbl, Option.some.injEq] at he <;> subst he <;> exact hP.map _ rfl id

theorem sessTbl_ok (hP : PrimDet ℓ Pt pe C K Dh encPt encT decT lam ans) :
    TblOK (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (sessTbl ℓ Pt pe C K Dh encPt encT decT lam) ans :=
  ((fig8Tbl_ok hP).sum ((ptDecTbl_ok hP).sum (curveTbl_ok hP))).sum (spqrTbl_ok hP)

theorem adapterTbl_ok (hP : PrimDet ℓ Pt pe C K Dh encPt encT decT lam ans) :
    TblOK (atomicAdapterOps ℓ decT encT) (adapterTbl ℓ Pt pe decT encT) ans :=
  (TblOK.none' _).sum (curveTbl_ok hP)

end Sess

end Computational.Proofs.ReductionDsl.OpQuerySess
