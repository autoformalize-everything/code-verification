/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.LiftReTabledSOK  -- proof-setup: allow-public-import SessOK, liftReE, and LiftReTabledSOK helpers appear in exported signatures
import Computational.Proofs.WordRAM.Compile.CompFitsVal
import Computational.Proofs.WordRAM.Compile.DynSites
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits
import Computational.Proofs.WordRAM.Compile.NatRange

/-!
# Abstract Shape & Dynamic-Work Walker for `liftReE` (`LiftReExprSOK`)

**Not trusted.** Structural, non-deterministic-answer-safe `SessOK` walker (`aExprL`, `aWorkL`,
`liftReE_sound`, `mkFig8OpHooks`) for arbitrary `Expr (atomicFig8Ops …) Γ t` lowered through
`liftReE`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (AtomicPureOp Comp Env Expr Iface Ops Sig Ty Var atomicFig8Ops atomicPureOps
  atomicSessionOps atomicSig foldML liftRen)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.LiftReExprSOK

open Computational.Proofs.ReductionDsl.CostAlg.Work (exprWork foldrX loopX)
open Computational.Proofs.ReductionDsl.OpQuery (TEmbed guardQ liftE qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (OpQTbl.none' OpQTbl.sum fig8Tbl fsTbl sessTbl
  sessTblL)
open Computational.Proofs.WordRAM.Compile.CompFitsVal (foldML_append_single)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.Fits (exprFitsW_val)
open Computational.Proofs.WordRAM.Compile.GsuppFits (mem_gsupp_bind mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred EnvFitsW ValFitsW exprFitsW gsupp
  opFitsK wireEval)
open Computational.Proofs.WordRAM.Compile.NatRange (AEnv Caps EnvSat Sat Shp addMul_mono
  envSat_cons envSat_get foldr_idx le_addMul le_max_left le_max_right le_trans loopShp
  sat_max_left sat_max_right sat_mono valFitsW_of_sat)
open Computational.Proofs.WordRAM.Compile.ReSamp (reSampC reSampI)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC inlOpsE isSamplePt
  noSamp ptStbl sessBaseIface sessReSampFn withAtomicSmp)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (liftReC_ret_of_qFree liftReX
  SessOK.mapM)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (SessOK envHd envTl envHd_cons)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReE)
open Computational.Proofs.WordRAM.Session.LiftReTabledSOK (liftRe_rename_aux
  sessTblL_postE_props)
open Computational.Proofs.WordRAM.Session.SessLiftSOK (ofCapAndNat sessPureHooks
  sessPureHooks_sound)

/-! ## 1. Syntactic `qFree` & `sessTblL` Classification for `atomicFig8Ops` -/

section TblClass

/-- Whether an `atomicFig8Ops` operator is lowered to a query by `sessTblL`. -/
@[expose] def isFig8TblOp {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op → Bool
  | .inl (.inl _) => false
  | _ => true

/-- Pure `Bool` predicate: `true` iff `e` contains no tabled (`ptEnc`/`sym`/`grp`) operator. -/
@[expose] def exprFig8QFree {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
    {lam : Pt} : {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
    Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .op o a => !(isFig8TblOp o) && exprFig8QFree a
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => exprFig8QFree a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => exprFig8QFree a && exprFig8QFree b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => exprFig8QFree a && exprFig8QFree b && exprFig8QFree c

@[simp] theorem sessTblL_isSome_fig8 {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ιW : Type} (W : OracleSpec ιW)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) :
    (sessTblL ℓ Pt W C K Dh encPt encT decT lam (.inl (.inl o))).isSome = isFig8TblOp o := by
  rcases o with ((_ | (pe | _)) | _)
  · rfl
  · cases pe; rfl
  · rfl
  · rfl

@[simp] theorem qFree_liftReX_eq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ιW : Type} (W : OracleSpec ιW)
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t),
      qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
        (liftReX C K Dh encPt encT decT lam e) = exprFig8QFree e := by
  intro Γ t e
  induction e with
  | op o a ih =>
    change (!(sessTblL ℓ Pt W C K Dh encPt encT decT lam (.inl (.inl o))).isSome &&
      qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam) (liftReX C K Dh encPt encT decT lam a)) = _
    rw [sessTblL_isSome_fig8, ih]; rfl
  | _ => simp only [liftReX, inlOpsE, qFree, exprFig8QFree, *]

/-- For any tabled `atomicFig8Ops` op, `postE Γ` evaluates identically to `postE []`. -/
theorem sessTblL_postE_eval_eq {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op)
    (h : (sessTblL ℓ Pt W C K Dh encPt encT decT lam (.inl (.inl o))).isSome = true)
    {Γ : List (Ty (atomicSig ℓ Pt))}
    (y : (((sessTblL ℓ Pt W C K Dh encPt encT decT lam (.inl (.inl o))).get h).raw).denote)
    (x : ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o).denote) (ρ : Env Γ) :
    (((sessTblL ℓ Pt W C K Dh encPt encT decT lam (.inl (.inl o))).get h).postE Γ).eval
        (.cons y (.cons x ρ)) =
      (((sessTblL ℓ Pt W C K Dh encPt encT decT lam (.inl (.inl o))).get h).postE []).eval
        (.cons y (.cons x .nil)) := by
  rcases o with ((_ | (pe | _)) | _)
  · simp [sessTblL, sessTbl, fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none'] at h
  · cases pe; rfl
  · rfl
  · rfl

end TblClass

/-! ## 2. Shape Helper, `loopOkE`, `LiftOpHooks`, `aExprL`, and `aWorkL` -/

section LoopAndWalk

private theorem addMul_sub_of_le {S : Sig} :
    ∀ (t : Ty S) (a b : Shp t) (n : ℕ), Shp.Le t b a →
      Shp.addMul t a n (Shp.sub t b a) = a
  | .base _, a, b, n, h => by
    simp only [Shp.Le, Shp.sub, Shp.addMul] at h ⊢
    exact Prod.ext (by simp [Nat.sub_eq_zero_of_le h.1]) (by simp [Nat.sub_eq_zero_of_le h.2])
  | .unit, (), (), _, _ | .bool, (), (), _, _ => rfl
  | .nat, a, b, n, h => by simp only [Shp.Le, Shp.sub, Shp.addMul] at h ⊢; simp [Nat.sub_eq_zero_of_le h]
  | .opt t, a, b, n, h | .tbl t, a, b, n, h => addMul_sub_of_le t a b n h
  | .prod t u, a, b, n, h | .sum t u, a, b, n, h =>
    Prod.ext (addMul_sub_of_le t a.1 b.1 n h.1) (addMul_sub_of_le u a.2 b.2 n h.2)
  | .list t, a, b, n, h =>
    Prod.ext (by simp only [Shp.Le, Shp.sub, Shp.addMul] at h ⊢; simp [Nat.sub_eq_zero_of_le h.1])
      (addMul_sub_of_le t a.2 b.2 n h.2)

/-- Loop obligation for `foldrB`: post-fixpoint or bounded-growth family plus `B(out).2`. -/
@[expose] def loopOkE {S : Sig} (u : Ty S) (B : Shp u → Shp u × Prop) (z : Shp u) (m : ℕ) : Prop :=
  let inv := Shp.max u z (B z).1
  let δ := Shp.sub u (B inv).1 inv
  ((B inv).2 ∧ Shp.Le u (B inv).1 inv) ∨
    ((B (loopShp u B z m)).2 ∧ ∀ j, j < m →
      (B (Shp.addMul u inv j δ)).2 ∧
        Shp.Le u (B (Shp.addMul u inv j δ)).1 (Shp.addMul u inv (j + 1) δ))

theorem loop_familyE {S : Sig} (u : Ty S) (B : Shp u → Shp u × Prop) (z : Shp u) (m : ℕ)
    (h : loopOkE u B z m) :
    ∃ (sh : ℕ → Shp u),
      Shp.Le u z (sh 0) ∧
      (∀ j, j < m → (B (sh j)).2 ∧ Shp.Le u (B (sh j)).1 (sh (j + 1))) ∧
      (∀ j, j ≤ m → Shp.Le u (sh j) (loopShp u B z m)) ∧
      (B (loopShp u B z m)).2 := by
  rcases h with ⟨hb, hle⟩ | ⟨hout, hj⟩
  · have heq : loopShp u B z m = Shp.max u z (B z).1 :=
      addMul_sub_of_le u (Shp.max u z (B z).1) (B (Shp.max u z (B z).1)).1 m hle
    exact ⟨fun _ => Shp.max u z (B z).1, le_max_left u _ _,
      fun _ _ => ⟨hb, hle⟩, fun _ _ => le_addMul u _ _ _, by rw [heq]; exact hb⟩
  · exact ⟨fun j => Shp.addMul u (Shp.max u z (B z).1) j
        (Shp.sub u (B (Shp.max u z (B z).1)).1 (Shp.max u z (B z).1)),
      le_trans u _ _ _ (le_max_left u _ _) (le_addMul u _ _ _),
      hj, fun j hj' => addMul_mono u _ _ j m hj', hout⟩

/-- Shape, untabled `ioW`, and dynamic-weight hooks for `atomicFig8Ops` expressions. -/
structure LiftOpHooks (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (lam : Pt) where
  opShp : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
    Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) →
    Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).cod o)
  pureIo : (p : AtomicPureOp) → Shp ((atomicPureOps ℓ Pt).dom p) → ℕ
  opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
    Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ

/-- Soundness of `LiftOpHooks` against an encoding `enc`, answer predicate `A`, and `SiteD`. -/
structure LiftOpHooks.Sound {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    (enc : (b : (atomicSig ℓ Pt).Base) → (atomicSig ℓ Pt).den b → List Bool)
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (H : LiftOpHooks ℓ Pt C Dh encPt encT lam) : Prop where
  pure_sound : ∀ (p : AtomicPureOp) (s : Shp ((atomicPureOps ℓ Pt).dom p))
      (x : ((atomicPureOps ℓ Pt).dom p).denote),
      Sat enc _ s x →
      Sat enc _ (H.opShp (.inl (.inl p)) s) ((atomicPureOps ℓ Pt).eval p x) ∧
        (atomicPureOps ℓ Pt).ioW p x ≤ H.pureIo p s
  pure_wt : ∀ (p : AtomicPureOp) (s : Shp ((atomicPureOps ℓ Pt).dom p))
      (x : ((atomicPureOps ℓ Pt).dom p).denote),
      Sat enc _ s x → ValFitsW w enc _ x →
      Wd.f (.inl (.inl (.inl (.inl p)))) x ≤ H.opW (.inl (.inl p)) s
  tbl_wt : ∀ (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op)
      (h : (sessTblL ℓ Pt W C K Dh encPt encT decT lam (.inl (.inl o))).isSome = true)
      (s : Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o))
      (x : ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o).denote),
      Sat enc _ s x → ValFitsW w enc _ x →
      Wd.q (.inl ⟨.inl (.inl o), h⟩) x ≤ H.opW o s
  tbl_ans : ∀ (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op)
      (h : (sessTblL ℓ Pt W C K Dh encPt encT decT lam (.inl (.inl o))).isSome = true)
      (s : Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o))
      (x : ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o).denote),
      Sat enc _ s x → ValFitsW w enc _ x →
      ∀ y, A (.inl ⟨.inl (.inl o), h⟩) x y →
        ValFitsW w enc _ y ∧
          Sat enc _ (H.opShp o s)
            ((((sessTblL ℓ Pt W C K Dh encPt encT decT lam (.inl (.inl o))).get h).postE []).eval
              (.cons y (.cons x .nil)))

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes} {encT : Pt → PublicKey}
  {lam : Pt}

/-- Operator obligation: checks `Caps` and `Fits` on untabled pure ops, `True` on tabled ops. -/
@[expose] def opObl (w : ℕ) (H : LiftOpHooks ℓ Pt C Dh encPt encT lam) :
    (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
    Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → Prop
  | .inl (.inl p), s => Caps w _ (H.opShp (.inl (.inl p)) s) ∧
      Fits w (opFitsK * w * (H.pureIo p s + 1))
  | _, _ => True

/-- Abstract evaluator on `Expr (atomicFig8Ops …) Γ t`: output shape and obligation. -/
@[expose] def aExprL (w : ℕ) (H : LiftOpHooks ℓ Pt C Dh encPt encT lam) :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
    AEnv Γ → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t → Shp t × Prop
  | _, _, ε, .var v => (ε.get v, True)
  | _, _, _, .unit | _, _, _, .bool _ => ((), True)
  | _, _, _, .nat n => ((show Shp .nat from n), Fits w n)
  | _, _, ε, .add a b =>
    let ra := aExprL w H ε a; let rb := aExprL w H ε b
    ((show Shp .nat from (show ℕ from ra.1) + (show ℕ from rb.1)),
      ra.2 ∧ rb.2 ∧ Fits w ((show ℕ from ra.1) + (show ℕ from rb.1)))
  | _, _, ε, .sub a b => let ra := aExprL w H ε a; (ra.1, ra.2 ∧ (aExprL w H ε b).2)
  | _, _, ε, .mulK k a =>
    let ra := aExprL w H ε a
    ((show Shp .nat from k * (show ℕ from ra.1)), Fits w k ∧ ra.2 ∧ Fits w (k * (show ℕ from ra.1)))
  | _, _, ε, .divK k a | _, _, ε, .modK k a => let ra := aExprL w H ε a; (ra.1, Fits w k ∧ ra.2)
  | _, _, ε, .lt a b | _, _, ε, .eqN a b | _, _, ε, .and a b =>
    ((), (aExprL w H ε a).2 ∧ (aExprL w H ε b).2)
  | _, _, ε, .not a => ((), (aExprL w H ε a).2)
  | _, t, ε, .ite c a b =>
    let ra := aExprL w H ε a; let rb := aExprL w H ε b
    (Shp.max t ra.1 rb.1, (aExprL w H ε c).2 ∧ ra.2 ∧ rb.2)
  | _, _, ε, .pair a b =>
    let ra := aExprL w H ε a; let rb := aExprL w H ε b; ((ra.1, rb.1), ra.2 ∧ rb.2)
  | _, _, ε, .fst a => let ra := aExprL w H ε a; (ra.1.1, ra.2)
  | _, _, ε, .snd a => let ra := aExprL w H ε a; (ra.1.2, ra.2)
  | _, .sum _ u, ε, .inl a => let ra := aExprL w H ε a; ((ra.1, Shp.zero u), ra.2)
  | _, .sum t _, ε, .inr a => let ra := aExprL w H ε a; ((Shp.zero t, ra.1), ra.2)
  | _, .opt t, _, .none => (Shp.zero t, True)
  | _, _, ε, .some a | _, _, ε, .tconst a => let ra := aExprL w H ε a; (ra.1, ra.2)
  | _, u, ε, .caseOpt (t := t) e n s =>
    let re := aExprL w H ε e; let rn := aExprL w H ε n
    let rs := aExprL w H (.cons (show Shp t from re.1) ε) s
    (Shp.max u rn.1 rs.1, re.2 ∧ rn.2 ∧ rs.2)
  | _, v, ε, .caseSum e l r =>
    let re := aExprL w H ε e
    let rl := aExprL w H (.cons re.1.1 ε) l; let rr := aExprL w H (.cons re.1.2 ε) r
    (Shp.max v rl.1 rr.1, re.2 ∧ rl.2 ∧ rr.2)
  | _, _, ε, .letE e b =>
    let re := aExprL w H ε e; let rb := aExprL w H (.cons re.1 ε) b; (rb.1, re.2 ∧ rb.2)
  | _, _, ε, .op o a => let ra := aExprL w H ε a; (H.opShp o ra.1, ra.2 ∧ opObl w H o ra.1)
  | _, .list t, _, .nil => (((0 : ℕ), Shp.zero t), True)
  | _, .list t, ε, .cons x l =>
    let rx := aExprL w H ε x; let rl := aExprL w H ε l
    ((rl.1.1 + 1, Shp.max t rx.1 rl.1.2), rx.2 ∧ rl.2 ∧ Fits w (rl.1.1 + 1))
  | _, _, ε, .len l => let rl := aExprL w H ε l; ((show Shp .nat from rl.1.1), rl.2)
  | _, _, ε, .take n l =>
    let rn := aExprL w H ε n; let rl := aExprL w H ε l
    ((min (show ℕ from rn.1) rl.1.1, rl.1.2), rn.2 ∧ rl.2)
  | _, .list t, ε, .appendL K a b =>
    let ra := aExprL w H ε a; let rb := aExprL w H ε b
    ((min K (ra.1.1 + rb.1.1), Shp.max t ra.1.2 rb.1.2), Fits w K ∧ ra.2 ∧ rb.2)
  | _, _, ε, .findB K l p =>
    let rl := aExprL w H ε l; (rl.1.2, Fits w K ∧ rl.2 ∧ (aExprL w H (.cons rl.1.2 ε) p).2)
  | _, _, ε, .anyB K l p =>
    let rl := aExprL w H ε l; ((), Fits w K ∧ rl.2 ∧ (aExprL w H (.cons rl.1.2 ε) p).2)
  | _, _, ε, .mapB K l f =>
    let rl := aExprL w H ε l; let rf := aExprL w H (.cons rl.1.2 ε) f
    ((min K rl.1.1, rf.1), Fits w K ∧ rl.2 ∧ rf.2)
  | _, u, ε, .foldrB K l z f =>
    let rl := aExprL w H ε l; let rz := aExprL w H ε z
    let B := fun s => aExprL w H (.cons rl.1.2 (.cons s ε)) f
    (loopShp u B rz.1 (min K rl.1.1), Fits w K ∧ rl.2 ∧ rz.2 ∧ loopOkE u B rz.1 (min K rl.1.1))
  | _, _, ε, .tget m i => let rm := aExprL w H ε m; (rm.1, rm.2 ∧ (aExprL w H ε i).2)
  | _, .tbl t, ε, .tset m i a =>
    let rm := aExprL w H ε m; let ra := aExprL w H ε a
    (Shp.max t rm.1 ra.1, rm.2 ∧ (aExprL w H ε i).2 ∧ ra.2)

/-- Shape-indexed dynamic-work upper bound for `liftReE … e`. -/
@[expose] def aWorkL (w : ℕ) (H : LiftOpHooks ℓ Pt C Dh encPt encT lam) :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
    AEnv Γ → Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t → ℕ
  | _, _, _, .var _ | _, _, _, .unit | _, _, _, .bool _ | _, _, _, .nat _
  | _, _, _, .none | _, _, _, .nil => 0
  | _, _, ε, .mulK _ a | _, _, ε, .divK _ a | _, _, ε, .modK _ a | _, _, ε, .not a
  | _, _, ε, .fst a | _, _, ε, .snd a | _, _, ε, .inl a | _, _, ε, .inr a
  | _, _, ε, .some a | _, _, ε, .len a | _, _, ε, .tconst a => aWorkL w H ε a
  | _, _, ε, .add a b | _, _, ε, .sub a b | _, _, ε, .lt a b | _, _, ε, .eqN a b
  | _, _, ε, .and a b | _, _, ε, .pair a b | _, _, ε, .cons a b | _, _, ε, .take a b
  | _, _, ε, .appendL _ a b | _, _, ε, .tget a b => aWorkL w H ε a + aWorkL w H ε b
  | _, _, ε, .ite c a b => aWorkL w H ε c + max (aWorkL w H ε a) (aWorkL w H ε b)
  | _, _, ε, .caseOpt (t := t) e n s =>
    let re := aExprL w H ε e
    aWorkL w H ε e + max (aWorkL w H ε n) (aWorkL w H (.cons (show Shp t from re.1) ε) s)
  | _, _, ε, .caseSum e l r =>
    let re := aExprL w H ε e
    aWorkL w H ε e + max (aWorkL w H (.cons re.1.1 ε) l) (aWorkL w H (.cons re.1.2 ε) r)
  | _, _, ε, .letE e b => let re := aExprL w H ε e; aWorkL w H ε e + aWorkL w H (.cons re.1 ε) b
  | _, _, ε, .op o a => let ra := aExprL w H ε a; aWorkL w H ε a + H.opW o ra.1
  | _, _, ε, .findB K l p | _, _, ε, .anyB K l p | _, _, ε, .mapB K l p =>
    let rl := aExprL w H ε l; aWorkL w H ε l + min K rl.1.1 * aWorkL w H (.cons rl.1.2 ε) p
  | _, u, ε, .foldrB K l z f =>
    let rl := aExprL w H ε l; let rz := aExprL w H ε z
    let B := fun s => aExprL w H (.cons rl.1.2 (.cons s ε)) f
    let out := loopShp u B rz.1 (min K rl.1.1)
    let mult := if exprFig8QFree l && exprFig8QFree z && exprFig8QFree f then min K rl.1.1 else K
    aWorkL w H ε l + aWorkL w H ε z + mult * aWorkL w H (.cons rl.1.2 (.cons out ε)) f
  | _, _, ε, .tset m i a => aWorkL w H ε m + aWorkL w H ε i + aWorkL w H ε a

end LoopAndWalk

/-! ## 3. Soundness of `aExprL` / `aWorkL` on Tabled-Op-Free Expressions -/

section QFreeSound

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

private theorem sum_map_le_const {α : Type} (c : ℕ) (xs : List α) (f : α → ℕ)
    (h : ∀ x ∈ xs, f x ≤ c) : (xs.map f).sum ≤ xs.length * c := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h1 := h x List.mem_cons_self
    have h2 := ih fun y hy => h y (List.mem_cons_of_mem x hy)
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul]; omega

private theorem loopX_le {α : Type} (Kc M c : ℕ) (xs : List α) (f : α → ℕ)
    (hlen : (xs.take Kc).length ≤ M) (h : ∀ x ∈ xs.take Kc, f x ≤ c) :
    loopX Kc xs f ≤ M * c :=
  (sum_map_le_const c (xs.take Kc) f h).trans (Nat.mul_le_mul_right c hlen)

private theorem foldrX_le {α β : Type} (f : α → β → β) (g : α → β → ℕ)
    (Q : α → Prop) (P : ℕ → β → Prop) (m c : ℕ) (z : β)
    (h0 : P 0 z)
    (hs : ∀ j x b, j < m → Q x → P j b → P (j + 1) (f x b))
    (hg : ∀ j x b, j < m → Q x → P j b → g x b ≤ c) :
    ∀ (ys : List α), (∀ y ∈ ys, Q y) → ys.length ≤ m → foldrX f g ys z ≤ ys.length * c
  | [], _, _ => by simp [foldrX]
  | y :: ys, hq, hl => by
    have hys : ys.length < m := hl
    have hq' : ∀ u ∈ ys, Q u := fun u hu => hq u (List.mem_cons_of_mem y hu)
    have hpy : P ys.length (ys.foldr f z) :=
      foldr_idx P Q f m z h0 hs ys hq' (Nat.le_of_lt hys)
    have hgy : g y (ys.foldr f z) ≤ c := hg ys.length y _ hys (hq y List.mem_cons_self) hpy
    have hrec : foldrX f g ys z ≤ ys.length * c :=
      foldrX_le f g Q P m c z h0 hs hg ys hq' (Nat.le_of_lt hys)
    simp only [foldrX, List.length_cons, Nat.succ_mul]; omega

private theorem bool_and_true {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true :=
  Bool.and_eq_true_iff.mp h

local notation "fOpsQ" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "rXQ" => liftReX C K Dh encPt encT decT lam
local notation "qG(" H ", " ε ", " ρ ", " e ")" =>
  exprFitsW w enc (rXQ e) ρ ∧ Sat enc _ (Prod.fst (aExprL w H ε e)) (Expr.eval (rXQ e) ρ) ∧
    exprWork Wd.f (rXQ e) ρ ≤ aWorkL w H ε e

private theorem aExprL_qFree_foldrB (H : LiftOpHooks ℓ Pt C Dh encPt encT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a u : Ty (atomicSig ℓ Pt)}
    (Kc : ℕ) (l : Expr fOpsQ Γ (.list a)) (z : Expr fOpsQ Γ u) (f : Expr fOpsQ (a :: u :: Γ) u)
    (hql : exprFig8QFree l = true) (hqz : exprFig8QFree z = true) (hqf : exprFig8QFree f = true)
    (ε : AEnv Γ) (ρ : Env Γ) (hρ : EnvSat enc ε ρ) (hfit : EnvFitsW w enc ρ)
    (hok : (aExprL w H ε (.foldrB Kc l z f)).2) (hl : qG(H, ε, ρ, l)) (hz : qG(H, ε, ρ, z))
    (ihf : ∀ (ε' : AEnv (a :: u :: Γ)) (ρ' : Env (a :: u :: Γ)),
      EnvSat enc ε' ρ' → EnvFitsW w enc ρ' → (aExprL w H ε' f).2 → qG(H, ε', ρ', f)) :
    qG(H, ε, ρ, .foldrB Kc l z f) := by
  obtain ⟨fl, sl, wl⟩ := hl; obtain ⟨fz, sz, wz⟩ := hz
  have hvl := exprFitsW_val w enc _ ρ hfit fl
  have hvz := exprFitsW_val w enc _ ρ hfit fz
  let rl := aExprL w H ε l; let rz := aExprL w H ε z; let m := min Kc rl.1.1
  let B := fun s => aExprL w H (.cons rl.1.2 (.cons s ε)) f
  let out := loopShp _ B rz.1 m
  obtain ⟨sh, hsh0, hshStep, hshOut, hBout⟩ := loop_familyE _ B rz.1 m hok.2.2.2
  let lx := rXQ l; let zx := rXQ z; let fx := rXQ f; let lxs := (lx.eval ρ).take Kc
  have hlxsLen : lxs.length ≤ m := by
    simp only [lxs, List.length_take]; exact min_le_min (Nat.le_refl _) sl.1
  have hlxsQ : ∀ y ∈ lxs, Sat enc _ rl.1.2 y ∧ ValFitsW w enc _ y := fun y hy =>
    ⟨sl.2 y (List.mem_of_mem_take hy), hvl.2 y (List.mem_of_mem_take hy)⟩
  have hstep : ∀ j x acc, j < m → (Sat enc _ rl.1.2 x ∧ ValFitsW w enc _ x) →
      (Sat enc _ (sh j) acc ∧ ValFitsW w enc _ acc) →
      Sat enc _ (sh (j + 1)) (fx.eval (.cons x (.cons acc ρ))) ∧
        ValFitsW w enc _ (fx.eval (.cons x (.cons acc ρ))) := fun j x acc hj ⟨hxs, hxf⟩ ⟨has, haf⟩ => by
    have hb := hshStep j hj
    obtain ⟨ff, sf, _⟩ := ihf (.cons rl.1.2 (.cons (sh j) ε)) (.cons x (.cons acc ρ))
      (envSat_cons enc hxs (envSat_cons enc has hρ)) ⟨hxf, haf, hfit⟩ hb.1
    exact ⟨sat_mono enc _ _ _ _ hb.2 sf,
      exprFitsW_val w enc fx (.cons x (.cons acc ρ)) ⟨hxf, haf, hfit⟩ ff⟩
  have hinv : ∀ ys : List _, (∀ y ∈ ys, Sat enc _ rl.1.2 y ∧ ValFitsW w enc _ y) →
      ys.length ≤ m →
      Sat enc _ (sh ys.length) (ys.foldr (fun y acc => fx.eval (.cons y (.cons acc ρ))) (zx.eval ρ)) ∧
        ValFitsW w enc _ (ys.foldr (fun y acc => fx.eval (.cons y (.cons acc ρ))) (zx.eval ρ)) :=
    fun ys hys hlen => foldr_idx (fun j b => Sat enc _ (sh j) b ∧ ValFitsW w enc _ b)
      (fun y => Sat enc _ rl.1.2 y ∧ ValFitsW w enc _ y)
      (fun y acc => fx.eval (.cons y (.cons acc ρ))) m (zx.eval ρ)
      ⟨sat_mono enc _ _ _ _ hsh0 sz, hvz⟩ hstep ys hys hlen
  have hfits : ∀ j x, lxs[j]? = some x →
      exprFitsW w enc fx (.cons x (.cons ((lxs.drop (j + 1)).foldr
        (fun y acc => fx.eval (.cons y (.cons acc ρ))) (zx.eval ρ)) ρ)) := by
    intro j x hget
    obtain ⟨hj, hx⟩ := List.getElem?_eq_some_iff.mp hget
    have hdropLen : (lxs.drop (j + 1)).length < m := by rw [List.length_drop]; omega
    have hsub := hinv (lxs.drop (j + 1))
      (fun y hy => hlxsQ y (List.mem_of_mem_drop hy)) (Nat.le_of_lt hdropLen)
    have ⟨hxs, hxf⟩ := hlxsQ x (hx ▸ List.getElem_mem hj)
    exact (ihf (.cons rl.1.2 (.cons (sh (lxs.drop (j + 1)).length) ε)) _
      (envSat_cons enc hxs (envSat_cons enc hsub.1 hρ)) ⟨hxf, hsub.2, hfit⟩
      (hshStep _ hdropLen).1).1
  have hfx : foldrX (fun y acc => fx.eval (.cons y (.cons acc ρ)))
      (fun y acc => exprWork Wd.f fx (.cons y (.cons acc ρ))) lxs (zx.eval ρ) ≤
      lxs.length * aWorkL w H (.cons rl.1.2 (.cons out ε)) f := by
    refine foldrX_le _ _ _ (fun j b => Sat enc _ (sh j) b ∧ ValFitsW w enc _ b) m _
      (zx.eval ρ) ⟨sat_mono enc _ _ _ _ hsh0 sz, hvz⟩ hstep ?_ lxs hlxsQ hlxsLen
    intro j y acc hj ⟨hys, hyf⟩ ⟨has, haf⟩
    exact (ihf (.cons rl.1.2 (.cons out ε)) (.cons y (.cons acc ρ))
      (envSat_cons enc hys (envSat_cons enc (sat_mono enc _ _ _ _ (hshOut j (Nat.le_of_lt hj)) has) hρ))
      ⟨hyf, haf, hfit⟩ hBout).2.2
  have hmult : (if exprFig8QFree l && exprFig8QFree z && exprFig8QFree f then m else Kc) = m := by
    simp [hql, hqz, hqf]
  refine ⟨⟨hok.1, fl, fz, hfits⟩,
    sat_mono enc _ _ _ _ (hshOut lxs.length hlxsLen) (hinv lxs hlxsQ hlxsLen).1, ?_⟩
  dsimp only [liftReX, inlOpsE, exprWork, aWorkL]; rw [hmult]
  exact Nat.add_le_add (Nat.add_le_add wl wz) (hfx.trans (Nat.mul_le_mul_right _ hlxsLen))

private theorem aExprL_qFree_loop_aux (H : LiftOpHooks ℓ Pt C Dh encPt encT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b : Ty (atomicSig ℓ Pt)} (Kc : ℕ)
    (l : Expr fOpsQ Γ (.list a)) (p : Expr fOpsQ (a :: Γ) b)
    (ε : AEnv Γ) (ρ : Env Γ) (hρ : EnvSat enc ε ρ) (hfit : EnvFitsW w enc ρ)
    (hokP : (aExprL w H (.cons (aExprL w H ε l).1.2 ε) p).2) (hl : qG(H, ε, ρ, l))
    (ihp : ∀ (ε' : AEnv (a :: Γ)) (ρ' : Env (a :: Γ)),
      EnvSat enc ε' ρ' → EnvFitsW w enc ρ' → (aExprL w H ε' p).2 → qG(H, ε', ρ', p)) :
    (∀ x ∈ ((rXQ l).eval ρ).take Kc,
      exprFitsW w enc (rXQ p) (.cons x ρ) ∧
        Sat enc b (aExprL w H (.cons (aExprL w H ε l).1.2 ε) p).1 ((rXQ p).eval (.cons x ρ))) ∧
      exprWork Wd.f (rXQ l) ρ + loopX Kc ((rXQ l).eval ρ) (fun x => exprWork Wd.f (rXQ p) (.cons x ρ)) ≤
        aWorkL w H ε l + min Kc (aExprL w H ε l).1.1 * aWorkL w H (.cons (aExprL w H ε l).1.2 ε) p := by
  obtain ⟨fl, sl, wl⟩ := hl; have hvl := exprFitsW_val w enc _ ρ hfit fl
  have hstep := fun x (hx : x ∈ ((rXQ l).eval ρ).take Kc) =>
    ihp (.cons _ ε) (.cons x ρ) (envSat_cons enc (sl.2 x (List.mem_of_mem_take hx)) hρ)
      ⟨hvl.2 x (List.mem_of_mem_take hx), hfit⟩ hokP
  exact ⟨fun x hx => ⟨(hstep x hx).1, (hstep x hx).2.1⟩,
    Nat.add_le_add wl (loopX_le Kc _ _ _ _ (by simp only [List.length_take]; exact min_le_min le_rfl sl.1)
      fun x hx => (hstep x hx).2.2)⟩

private theorem aExprL_qFree_tset (H : LiftOpHooks ℓ Pt C Dh encPt encT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    (m : Expr fOpsQ Γ (.tbl a)) (i : Expr fOpsQ Γ .nat) (v : Expr fOpsQ Γ a)
    (ε : AEnv Γ) (ρ : Env Γ) (hm : qG(H, ε, ρ, m)) (hi : qG(H, ε, ρ, i)) (hv : qG(H, ε, ρ, v)) :
    qG(H, ε, ρ, .tset m i v) := by
  refine ⟨⟨hm.1, hi.1, hv.1⟩, fun j => ?_, Nat.add_le_add (Nat.add_le_add hm.2.2 hi.2.2) hv.2.2⟩
  change Sat enc a _ (if j = (rXQ i).eval ρ then (rXQ v).eval ρ else (rXQ m).eval ρ j)
  by_cases hji : j = (rXQ i).eval ρ
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hji)]; exact sat_max_right enc _ _ _ _ hv.2.1
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hji)]; exact sat_max_left enc _ _ _ _ (hm.2.1 j)

private theorem aExprL_qFree_caseOpt (H : LiftOpHooks ℓ Pt C Dh encPt encT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a u : Ty (atomicSig ℓ Pt)}
    (e : Expr fOpsQ Γ (.opt a)) (n : Expr fOpsQ Γ u) (s : Expr fOpsQ (a :: Γ) u)
    (ε : AEnv Γ) (ρ : Env Γ) (hρ : EnvSat enc ε ρ) (hfit : EnvFitsW w enc ρ)
    (he : qG(H, ε, ρ, e)) (hn : qG(H, ε, ρ, n))
    (hs : ∀ (x : a.denote), EnvSat enc (.cons (show Shp a from (aExprL w H ε e).1) ε) (.cons x ρ) →
      EnvFitsW w enc (.cons x ρ) → qG(H, .cons (show Shp a from (aExprL w H ε e).1) ε, .cons x ρ, s)) :
    qG(H, ε, ρ, .caseOpt e n s) := by
  obtain ⟨fe, se, we⟩ := he; have hve := exprFitsW_val w enc _ ρ hfit fe
  dsimp only [liftReX, inlOpsE, exprFitsW, Expr.eval, exprWork, aExprL, aWorkL]
  rcases hx : (rXQ e).eval ρ with _ | x
  · exact ⟨⟨fe, hn.1⟩, sat_max_left enc _ _ _ _ hn.2.1, Nat.add_le_add we (hn.2.2.trans (le_max_left _ _))⟩
  · rw [hx] at se hve
    obtain ⟨fs, ss, ws⟩ := hs x (envSat_cons enc se hρ) ⟨hve, hfit⟩
    exact ⟨⟨fe, fs⟩, sat_max_right enc _ _ _ _ ss, Nat.add_le_add we (ws.trans (le_max_right _ _))⟩

private theorem aExprL_qFree_caseSum (H : LiftOpHooks ℓ Pt C Dh encPt encT lam)
    {Γ : List (Ty (atomicSig ℓ Pt))} {a b u : Ty (atomicSig ℓ Pt)}
    (e : Expr fOpsQ Γ (.sum a b)) (l : Expr fOpsQ (a :: Γ) u) (r : Expr fOpsQ (b :: Γ) u)
    (ε : AEnv Γ) (ρ : Env Γ) (hρ : EnvSat enc ε ρ) (hfit : EnvFitsW w enc ρ)
    (he : qG(H, ε, ρ, e))
    (hl : ∀ (x : a.denote), EnvSat enc (.cons (aExprL w H ε e).1.1 ε) (.cons x ρ) →
      EnvFitsW w enc (.cons x ρ) → qG(H, .cons (aExprL w H ε e).1.1 ε, .cons x ρ, l))
    (hr : ∀ (x : b.denote), EnvSat enc (.cons (aExprL w H ε e).1.2 ε) (.cons x ρ) →
      EnvFitsW w enc (.cons x ρ) → qG(H, .cons (aExprL w H ε e).1.2 ε, .cons x ρ, r)) :
    qG(H, ε, ρ, .caseSum e l r) := by
  obtain ⟨fe, se, we⟩ := he; have hve := exprFitsW_val w enc _ ρ hfit fe
  dsimp only [liftReX, inlOpsE, exprFitsW, Expr.eval, exprWork, aExprL, aWorkL]
  rcases hx : (rXQ e).eval ρ with x | x
  · rw [hx] at se hve
    obtain ⟨fl, sl, wl⟩ := hl x (envSat_cons enc se hρ) ⟨hve, hfit⟩
    exact ⟨⟨fe, fl⟩, sat_max_left enc _ _ _ _ sl, Nat.add_le_add we (wl.trans (le_max_left _ _))⟩
  · rw [hx] at se hve
    obtain ⟨fr, sr, wr⟩ := hr x (envSat_cons enc se hρ) ⟨hve, hfit⟩
    exact ⟨⟨fe, fr⟩, sat_max_right enc _ _ _ _ sr, Nat.add_le_add we (wr.trans (le_max_right _ _))⟩

/-- Joint soundness (`exprFitsW`, `Sat`, and `exprWork ≤ aWorkL`) for any `qFree`
`atomicFig8Ops` expression embedded via `liftReX`. -/
theorem aExprL_qFree_sound (H : LiftOpHooks ℓ Pt C Dh encPt encT lam)
    (hH : H.Sound I hw0 enc A Wd) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t),
      exprFig8QFree e = true → ∀ (ε : AEnv Γ) (ρ : Env Γ),
      EnvSat enc ε ρ → EnvFitsW w enc ρ → (aExprL w H ε e).2 →
      exprFitsW w enc (liftReX C K Dh encPt encT decT lam e) ρ ∧
        Sat enc t (aExprL w H ε e).1 ((liftReX C K Dh encPt encT decT lam e).eval ρ) ∧
        exprWork Wd.f (liftReX C K Dh encPt encT decT lam e) ρ ≤ aWorkL w H ε e := by
  intro Γ t e
  induction e with
  | var v => intro _ ε ρ hρ _ _; exact ⟨trivial, envSat_get enc ε ρ v hρ, Nat.zero_le _⟩
  | unit | bool _ | none => intro _ _ _ _ _ _; exact ⟨trivial, trivial, Nat.zero_le _⟩
  | nat n => intro _ _ _ _ _ hok; exact ⟨hok, Nat.le_refl n, Nat.zero_le _⟩
  | nil =>
    intro _ _ _ _ _ _
    exact ⟨trivial, ⟨Nat.zero_le _, fun _ h => absurd h List.not_mem_nil⟩, Nat.zero_le _⟩
  | add a b iha ihb =>
    intro hq ε ρ hρ hfit hok; have ⟨hqa, hqb⟩ := bool_and_true hq
    obtain ⟨fa, sa, wa⟩ := iha hqa ε ρ hρ hfit hok.1
    obtain ⟨fb, sb, wb⟩ := ihb hqb ε ρ hρ hfit hok.2.1
    have hle := Nat.add_le_add sa sb
    exact ⟨⟨fa, fb, Nat.lt_of_le_of_lt hle hok.2.2⟩, hle, Nat.add_le_add wa wb⟩
  | sub _ _ iha ihb =>
    intro hq ε ρ hρ hfit hok; have ⟨hqa, hqb⟩ := bool_and_true hq
    obtain ⟨fa, sa, wa⟩ := iha hqa ε ρ hρ hfit hok.1
    obtain ⟨fb, _, wb⟩ := ihb hqb ε ρ hρ hfit hok.2
    exact ⟨⟨fa, fb⟩, Nat.le_trans (Nat.sub_le _ _) sa, Nat.add_le_add wa wb⟩
  | mulK k _ iha =>
    intro hq ε ρ hρ hfit hok; obtain ⟨fa, sa, wa⟩ := iha hq ε ρ hρ hfit hok.2.1
    have hle := Nat.mul_le_mul_left k sa
    exact ⟨⟨hok.1, fa, Nat.lt_of_le_of_lt hle hok.2.2⟩, hle, wa⟩
  | divK _ _ iha | modK _ _ iha =>
    intro hq ε ρ hρ hfit hok; obtain ⟨fa, sa, wa⟩ := iha hq ε ρ hρ hfit hok.2
    exact ⟨⟨hok.1, fa⟩, Nat.le_trans (by first | exact Nat.div_le_self _ _ | exact Nat.mod_le _ _) sa, wa⟩
  | lt _ _ iha ihb | eqN _ _ iha ihb | and _ _ iha ihb =>
    intro hq ε ρ hρ hfit hok; have ⟨hqa, hqb⟩ := bool_and_true hq
    obtain ⟨fa, _, wa⟩ := iha hqa ε ρ hρ hfit hok.1
    obtain ⟨fb, _, wb⟩ := ihb hqb ε ρ hρ hfit hok.2
    exact ⟨⟨fa, fb⟩, trivial, Nat.add_le_add wa wb⟩
  | not _ iha =>
    intro hq ε ρ hρ hfit hok; obtain ⟨fa, _, wa⟩ := iha hq ε ρ hρ hfit hok
    exact ⟨fa, trivial, wa⟩
  | ite _ _ _ ihc iha ihb =>
    intro hq ε ρ hρ hfit hok
    have ⟨hqca, hqb⟩ := bool_and_true hq; have ⟨hqc, hqa⟩ := bool_and_true hqca
    obtain ⟨fc, _, wc⟩ := ihc hqc ε ρ hρ hfit hok.1
    obtain ⟨fa, sa, wa⟩ := iha hqa ε ρ hρ hfit hok.2.1
    obtain ⟨fb, sb, wb⟩ := ihb hqb ε ρ hρ hfit hok.2.2
    refine ⟨⟨fc, by split <;> assumption⟩, ?_, Nat.add_le_add wc (max_le_max wa wb)⟩
    dsimp only [liftReX, inlOpsE, Expr.eval]
    split <;> [exact sat_max_left enc _ _ _ _ sa; exact sat_max_right enc _ _ _ _ sb]
  | pair _ _ iha ihb =>
    intro hq ε ρ hρ hfit hok; have ⟨hqa, hqb⟩ := bool_and_true hq
    obtain ⟨fa, sa, wa⟩ := iha hqa ε ρ hρ hfit hok.1
    obtain ⟨fb, sb, wb⟩ := ihb hqb ε ρ hρ hfit hok.2
    exact ⟨⟨fa, fb⟩, ⟨sa, sb⟩, Nat.add_le_add wa wb⟩
  | fst _ iha => intro hq ε ρ hρ hfit hok; obtain ⟨fa, sa, wa⟩ := iha hq ε ρ hρ hfit hok; exact ⟨fa, sa.1, wa⟩
  | snd _ iha => intro hq ε ρ hρ hfit hok; obtain ⟨fa, sa, wa⟩ := iha hq ε ρ hρ hfit hok; exact ⟨fa, sa.2, wa⟩
  | inl _ iha | inr _ iha | some _ iha =>
    intro hq ε ρ hρ hfit hok; obtain ⟨fa, sa, wa⟩ := iha hq ε ρ hρ hfit hok; exact ⟨fa, sa, wa⟩
  | caseOpt e n s ihe ihn ihs =>
    intro hq ε ρ hρ hfit hok
    have ⟨hqen, hqs⟩ := bool_and_true hq; have ⟨hqe, hqn⟩ := bool_and_true hqen
    exact aExprL_qFree_caseOpt H e n s ε ρ hρ hfit (ihe hqe ε ρ hρ hfit hok.1)
      (ihn hqn ε ρ hρ hfit hok.2.1) (fun x hxs hxf => ihs hqs _ _ hxs hxf hok.2.2)
  | caseSum e l r ihe ihl ihr =>
    intro hq ε ρ hρ hfit hok
    have ⟨hqel, hqr⟩ := bool_and_true hq; have ⟨hqe, hql⟩ := bool_and_true hqel
    exact aExprL_qFree_caseSum H e l r ε ρ hρ hfit (ihe hqe ε ρ hρ hfit hok.1)
      (fun x hxs hxf => ihl hql _ _ hxs hxf hok.2.1) (fun x hxs hxf => ihr hqr _ _ hxs hxf hok.2.2)
  | letE _ _ ihe ihb =>
    intro hq ε ρ hρ hfit hok; have ⟨hqe, hqb⟩ := bool_and_true hq
    obtain ⟨fe, se, we⟩ := ihe hqe ε ρ hρ hfit hok.1
    obtain ⟨fb, sb, wb⟩ := ihb hqb (.cons _ ε) (.cons _ ρ) (envSat_cons enc se hρ)
      ⟨exprFitsW_val w enc _ ρ hfit fe, hfit⟩ hok.2
    exact ⟨⟨fe, fb⟩, sb, Nat.add_le_add we wb⟩
  | op o _ iha =>
    intro hq ε ρ hρ hfit hok; have ⟨hqo, hqa⟩ := bool_and_true hq
    rcases o with ((p | (_ | _)) | _)
    · obtain ⟨fa, sa, wa⟩ := iha hqa ε ρ hρ hfit hok.1
      have hva := exprFitsW_val w enc _ ρ hfit fa
      obtain ⟨so, hio⟩ := hH.pure_sound p _ _ sa
      exact ⟨⟨fa, valFitsW_of_sat enc w _ _ _ hok.2.1 so,
        Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.add_le_add_right hio 1)) hok.2.2⟩,
        so, Nat.add_le_add wa (hH.pure_wt p _ _ sa hva)⟩
    all_goals simp [isFig8TblOp] at hqo
  | cons _ _ ihx ihl =>
    intro hq ε ρ hρ hfit hok; have ⟨hqx, hql⟩ := bool_and_true hq
    obtain ⟨fx, sx, wx⟩ := ihx hqx ε ρ hρ hfit hok.1
    obtain ⟨fl, sl, wl⟩ := ihl hql ε ρ hρ hfit hok.2.1
    refine ⟨⟨fx, fl, Nat.lt_of_le_of_lt (Nat.add_le_add_right sl.1 1) hok.2.2⟩,
      ⟨Nat.add_le_add_right sl.1 1, fun _ hy => ?_⟩, Nat.add_le_add wx wl⟩
    rcases List.mem_cons.1 hy with rfl | hy
    · exact sat_max_left enc _ _ _ _ sx
    · exact sat_max_right enc _ _ _ _ (sl.2 _ hy)
  | len _ ihl =>
    intro hq ε ρ hρ hfit hok; obtain ⟨fl, sl, wl⟩ := ihl hq ε ρ hρ hfit hok; exact ⟨fl, sl.1, wl⟩
  | take _ _ ihn ihl =>
    intro hq ε ρ hρ hfit hok; have ⟨hqn, hql⟩ := bool_and_true hq
    obtain ⟨fn, sn, wn⟩ := ihn hqn ε ρ hρ hfit hok.1
    obtain ⟨fl, sl, wl⟩ := ihl hql ε ρ hρ hfit hok.2
    exact ⟨⟨fn, fl⟩, ⟨by simp only [liftReX, inlOpsE, Expr.eval, List.length_take]; exact min_le_min sn sl.1,
      fun _ hy => sl.2 _ (List.mem_of_mem_take hy)⟩, Nat.add_le_add wn wl⟩
  | appendL Kc _ _ iha ihb =>
    intro hq ε ρ hρ hfit hok; have ⟨hqa, hqb⟩ := bool_and_true hq
    obtain ⟨fa, sa, wa⟩ := iha hqa ε ρ hρ hfit hok.2.1
    obtain ⟨fb, sb, wb⟩ := ihb hqb ε ρ hρ hfit hok.2.2
    refine ⟨⟨hok.1, fa, fb⟩, ⟨by
      simp only [liftReX, inlOpsE, Expr.eval, List.length_take, List.length_append]
      exact min_le_min (Nat.le_refl Kc) (Nat.add_le_add sa.1 sb.1), fun _ hy => ?_⟩, Nat.add_le_add wa wb⟩
    rcases List.mem_append.1 (List.mem_of_mem_take hy) with hy | hy
    · exact sat_max_left enc _ _ _ _ (sa.2 _ hy)
    · exact sat_max_right enc _ _ _ _ (sb.2 _ hy)
  | findB Kc l p ihl ihp =>
    intro hq ε ρ hρ hfit hok; have ⟨hql, hqp⟩ := bool_and_true hq
    have hl := ihl hql ε ρ hρ hfit hok.2.1
    obtain ⟨hstep, hwk⟩ := aExprL_qFree_loop_aux H Kc l p ε ρ hρ hfit hok.2.2 hl (ihp hqp)
    refine ⟨⟨hok.1, hl.1, fun x hx => (hstep x hx).1⟩, ?_, hwk⟩
    dsimp only [liftReX, inlOpsE, Expr.eval]
    rcases hf : (((rXQ l).eval ρ).take Kc).find? _ with _ | v
    · trivial
    · exact hl.2.1.2 v (List.mem_of_mem_take (List.mem_of_find?_eq_some hf))
  | anyB Kc l p ihl ihp =>
    intro hq ε ρ hρ hfit hok; have ⟨hql, hqp⟩ := bool_and_true hq
    have hl := ihl hql ε ρ hρ hfit hok.2.1
    obtain ⟨hstep, hwk⟩ := aExprL_qFree_loop_aux H Kc l p ε ρ hρ hfit hok.2.2 hl (ihp hqp)
    exact ⟨⟨hok.1, hl.1, fun x hx => (hstep x hx).1⟩, trivial, hwk⟩
  | mapB Kc l f ihl ihf =>
    intro hq ε ρ hρ hfit hok; have ⟨hql, hqf⟩ := bool_and_true hq
    have hl := ihl hql ε ρ hρ hfit hok.2.1
    obtain ⟨hstep, hwk⟩ := aExprL_qFree_loop_aux H Kc l f ε ρ hρ hfit hok.2.2 hl (ihf hqf)
    refine ⟨⟨hok.1, hl.1, fun x hx => (hstep x hx).1⟩, ⟨by
      simp only [liftReX, inlOpsE, Expr.eval, List.length_map, List.length_take]
      exact min_le_min (Nat.le_refl _) hl.2.1.1, fun _ hy => ?_⟩, hwk⟩
    simp only [liftReX, inlOpsE, Expr.eval, List.mem_map] at hy
    rcases hy with ⟨x, hx, rfl⟩; exact (hstep x hx).2
  | foldrB Kc l z f ihl ihz ihf =>
    intro hq ε ρ hρ hfit hok
    have ⟨hqlz, hqf⟩ := bool_and_true hq; have ⟨hql, hqz⟩ := bool_and_true hqlz
    exact aExprL_qFree_foldrB H Kc l z f hql hqz hqf ε ρ hρ hfit hok
      (ihl hql ε ρ hρ hfit hok.2.1) (ihz hqz ε ρ hρ hfit hok.2.2.1) (ihf hqf)
  | tconst _ iha =>
    intro hq ε ρ hρ hfit hok; obtain ⟨fa, sa, wa⟩ := iha hq ε ρ hρ hfit hok
    exact ⟨fa, fun _ => sa, wa⟩
  | tget _ _ ihm ihi =>
    intro hq ε ρ hρ hfit hok; have ⟨hqm, hqi⟩ := bool_and_true hq
    obtain ⟨fm, sm, wm⟩ := ihm hqm ε ρ hρ hfit hok.1
    obtain ⟨fi, _, wi⟩ := ihi hqi ε ρ hρ hfit hok.2
    exact ⟨⟨fm, fi⟩, sm _, Nat.add_le_add wm wi⟩
  | tset m i a ihm ihi iha =>
    intro hq ε ρ hρ hfit hok
    have ⟨hqmi, hqa⟩ := bool_and_true hq; have ⟨hqm, hqi⟩ := bool_and_true hqmi
    exact aExprL_qFree_tset H m i a ε ρ (ihm hqm ε ρ hρ hfit hok.1)
      (ihi hqi ε ρ hρ hfit hok.2.1) (iha hqa ε ρ hρ hfit hok.2.2)

/-- Lift a tabled-op-free expression directly into `SessOK` over `liftReE`. -/
theorem liftReE_sound_qFree (H : LiftOpHooks ℓ Pt C Dh encPt encT lam)
    (hH : H.Sound I hw0 enc A Wd) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t)
    (hq : exprFig8QFree e = true) (ε : AEnv Γ) (hok : (aExprL w H ε e).2) :
    SessOK w enc A Wd (fun ρ => EnvSat enc ε ρ)
      (liftReE C K Dh encPt encT decT lam I hw0 e)
      (fun _ y => Sat enc t (aExprL w H ε e).1 y) (aWorkL w H ε e) := by
  have hqf : qFree (sessTblL ℓ Pt W C K Dh encPt encT decT lam)
      (liftReX C K Dh encPt encT decT lam e) = true := by rw [qFree_liftReX_eq]; exact hq
  rw [liftReE, liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0 e hqf]
  exact SessOK.ret A Wd
    (fun ρ hρ hfit => (aExprL_qFree_sound H hH e hq ε ρ hρ hfit hok).1)
    (fun ρ hρ hfit => (aExprL_qFree_sound H hH e hq ε ρ hρ hfit hok).2.1)
    (fun ρ hρ hfit => (aExprL_qFree_sound H hH e hq ε ρ hρ hfit hok).2.2)

end QFreeSound

/-! ## 4. General `liftReE` `SessOK` Walker (Handles Tabled & Untabled Ops Uniformly) -/

section MainWalker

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

local notation "fOps" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "sOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "sTbl" => sessTblL ℓ Pt W C K Dh encPt encT decT lam
local notation "rX" => liftReX C K Dh encPt encT decT lam
local notation "rE" => liftReE C K Dh encPt encT decT lam I hw0
local notation "ptIf" => withAtomicSmp (withOpQ (withAtomicSmp I)
  (TEmbed.mid (sessPrimSpec ℓ Pt) W) sTbl (ptStbl ℓ Pt W I))
local notation "lE" => liftE (withAtomicSmp I) (TEmbed.mid (sessPrimSpec ℓ Pt) W)
  sTbl (ptStbl ℓ Pt W I)
local notation "sOK" => SessOK w enc A Wd
local notation "tWk1" => LiftReTabledSOK.SessOK.wk1
local notation "tWk2" => LiftReTabledSOK.SessOK.wk2
local notation "tL2Wk3" => LiftReTabledSOK.SessOK.lift2Wk3
local notation "eSOK(" H ", " ε ", " e ")" =>
  sOK (fun ρ => EnvSat enc ε ρ) (rE e) (fun _ y => Sat enc _ (Prod.fst (aExprL w H ε e)) y) (aWorkL w H ε e)

private theorem take_min_len {α : Type} (l : List α) (n : ℕ) : l.take (min n l.length) = l.take n := by
  rcases Nat.le_total n l.length with h | h
  · rw [Nat.min_eq_left h]
  · rw [Nat.min_eq_right h, List.take_length, List.take_of_length_le h]

private theorem liftWk1_sat {Γ : List (Ty (atomicSig ℓ Pt))} {x a t : Ty (atomicSig ℓ Pt)}
    {sx : Shp x} {ε : AEnv Γ} {Qa : a.denote → Prop} {c : Comp sOps _ (x :: Γ) t}
    {Q : Env (x :: Γ) → t.denote → Prop} {Q' : Env (x :: a :: Γ) → t.denote → Prop} {B B' : ℕ}
    (h : sOK (fun ρ => EnvSat enc (.cons sx ε) ρ) c Q B)
    (hQ : ∀ ρ y, ((EnvSat enc ε (envTl (envTl ρ)) ∧ Qa (envHd (envTl ρ))) ∧ Sat enc x sx (envHd ρ)) →
      Q (.cons (envHd ρ) (envTl (envTl ρ))) y → Q' ρ y)
    (hB : B ≤ B') :
    sOK (fun ρ : Env (x :: a :: Γ) =>
        (EnvSat enc ε (envTl (envTl ρ)) ∧ Qa (envHd (envTl ρ))) ∧ Sat enc x sx (envHd ρ))
      (c.renameM (liftRen (fun ⦃_⦄ v => .succ v))) Q' B' :=
  (LiftReTabledSOK.SessOK.liftWk1 h).conseq
    (fun ρ h => by rcases ρ with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨h.2, h.1.1⟩) hQ hB

private theorem reSamp_drop_congr {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c₁ c₂ : Comp sOps ptIf Γ t} (heq : c₁ = c₂) (h₁ : noSamp isSamplePt c₁ = true) :
    reSampC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0) (dropSamplePtC c₁ h₁) =
      reSampC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
        (dropSamplePtC c₂ (heq ▸ h₁)) := by subst heq; rfl

omit [BitCodec Pt] in
private theorem guardQ_eq_false {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {e : Expr sOps Γ t} {c : Comp sOps ptIf Γ t} (hq : qFree sTbl e = false) :
    guardQ (I' := ptIf) sTbl e c = c := by dsimp only [guardQ]; rw [hq]; rfl

private theorem liftReE_bind_un {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} {Qa : Env Γ → a.denote → Prop} {Q : Env Γ → t.denote → Prop}
    {ca : Comp _ _ Γ a} {Ba Bop : ℕ} (retE : Expr sOps (a :: Γ) t)
    (ha : sOK P ca Qa Ba)
    (hret : ∀ (ρ : Env Γ) (x : a.denote), P ρ → EnvFitsW w enc ρ → Qa ρ x → ValFitsW w enc a x →
      exprFitsW w enc retE (.cons x ρ) ∧ Q ρ (retE.eval (.cons x ρ)) ∧
        exprWork Wd.f retE (.cons x ρ) ≤ Bop) :
    sOK P (.bind ca (.ret retE)) Q (Ba + Bop) :=
  SessOK.bind ha (SessOK.ret A Wd
    (fun ρ' hp hρ' => by rcases ρ' with _ | ⟨x, ρ⟩; exact (hret ρ x hp.1 hρ'.2 hp.2 hρ'.1).1)
    (fun ρ' hp hρ' => by rcases ρ' with _ | ⟨x, ρ⟩; exact (hret ρ x hp.1 hρ'.2 hp.2 hρ'.1).2.1)
    (fun ρ' hp hρ' => by rcases ρ' with _ | ⟨x, ρ⟩; exact (hret ρ x hp.1 hρ'.2 hp.2 hρ'.1).2.2))

private theorem liftReE_un_eq {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    (e : Expr fOps Γ t) (ea : Expr fOps Γ a) (retE : Expr sOps (a :: Γ) t)
    (hq : exprFig8QFree e = false)
    (hdef : lE (rX e) = guardQ sTbl (rX e) (.bind (lE (rX ea)) (.ret retE))) :
    rE e = .bind (rE ea) (.ret retE) :=
  (reSamp_drop_congr (w := w) (hw0 := hw0)
    (hdef.trans (guardQ_eq_false (by rw [qFree_liftReX_eq]; exact hq))) _).trans rfl

private theorem liftReE_guardQ_case (H : LiftOpHooks ℓ Pt C Dh encPt encT lam)
    (hH : H.Sound I hw0 enc A Wd) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr fOps Γ t) (ε : AEnv Γ) (hok : (aExprL w H ε e).2)
    (c₁ : Comp sOps ptIf Γ t) (c₂ : Comp sOps _ Γ t)
    (hdef : lE (rX e) = guardQ sTbl (rX e) c₁)
    (hstep : ∀ h₁ : noSamp isSamplePt c₁ = true,
      reSampC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0) (dropSamplePtC c₁ h₁) = c₂)
    (hc : exprFig8QFree e = false → sOK (fun ρ => EnvSat enc ε ρ) c₂
      (fun _ y => Sat enc t (aExprL w H ε e).1 y) (aWorkL w H ε e)) :
    eSOK(H, ε, e) := by
  cases hq : exprFig8QFree e with
  | true => exact liftReE_sound_qFree H hH e hq ε hok
  | false =>
    have hEq : rE e = c₂ :=
      (reSamp_drop_congr (hdef.trans (guardQ_eq_false (by rw [qFree_liftReX_eq]; exact hq))) _).trans
        (hstep _)
    rw [hEq]; exact hc hq

private theorem liftReE_list_case (H : LiftOpHooks ℓ Pt C Dh encPt encT lam)
    (hH : H.Sound I hw0 enc A Wd) {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    (Kc : ℕ) (e : Expr fOps Γ t) (l : Expr fOps Γ (.list a)) (p : Expr fOps (a :: Γ) b)
    (mC : Comp sOps _ (.list a :: Γ) t) (c1 : Comp sOps ptIf Γ t) (ε : AEnv Γ) (hok : (aExprL w H ε e).2)
    (hdef : lE (rX e) = guardQ sTbl (rX e) c1)
    (hstep : ∀ h₁ : noSamp isSamplePt c1 = true,
      reSampC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0) (dropSamplePtC c1 h₁) =
        .bind (rE l) mC)
    (ihl : eSOK(H, ε, l))
    (hm : sOK (fun ρ => EnvSat enc ε (envTl ρ) ∧ Sat enc (.list a) (aExprL w H ε l).1 (envHd ρ)) mC
      (fun _ y => Sat enc t (aExprL w H ε e).1 y)
      (min Kc (aExprL w H ε l).1.1 * aWorkL w H (.cons (aExprL w H ε l).1.2 ε) p))
    (hw : aWorkL w H ε e = aWorkL w H ε l +
      min Kc (aExprL w H ε l).1.1 * aWorkL w H (.cons (aExprL w H ε l).1.2 ε) p) :
    eSOK(H, ε, e) :=
  liftReE_guardQ_case H hH e ε hok c1 (.bind (rE l) mC) hdef hstep fun _ =>
    (SessOK.bind ihl hm).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)

private theorem liftReE_un_case (H : LiftOpHooks ℓ Pt C Dh encPt encT lam)
    (hH : H.Sound I hw0 enc A Wd) {Γ : List (Ty (atomicSig ℓ Pt))} {a t : Ty (atomicSig ℓ Pt)}
    (e : Expr fOps Γ t) (ea : Expr fOps Γ a) (retE : Expr sOps (a :: Γ) t)
    (ε : AEnv Γ) (hok : (aExprL w H ε e).2)
    (hdef : lE (rX e) = guardQ sTbl (rX e) (.bind (lE (rX ea)) (.ret retE)))
    (hw : aWorkL w H ε ea ≤ aWorkL w H ε e) (ha : eSOK(H, ε, ea))
    (hret : ∀ (ρ : Env Γ) (x : a.denote), Sat enc a (aExprL w H ε ea).1 x →
      exprFitsW w enc retE (.cons x ρ) ∧ Sat enc t (aExprL w H ε e).1 (retE.eval (.cons x ρ)) ∧
        exprWork Wd.f retE (.cons x ρ) ≤ 0) :
    eSOK(H, ε, e) :=
  liftReE_guardQ_case H hH e ε hok _ (.bind (rE ea) (.ret retE)) hdef (fun _ => rfl) fun _ =>
    (liftReE_bind_un (Bop := 0) retE ha fun ρ x _ _ sx _ => hret ρ x sx).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)

private theorem liftReE_bin_case (H : LiftOpHooks ℓ Pt C Dh encPt encT lam)
    (hH : H.Sound I hw0 enc A Wd) {Γ : List (Ty (atomicSig ℓ Pt))} {a b t : Ty (atomicSig ℓ Pt)}
    (e : Expr fOps Γ t) (ea : Expr fOps Γ a) (eb : Expr fOps Γ b)
    (retE : Expr sOps (b :: a :: Γ) t) (ε : AEnv Γ) (hok : (aExprL w H ε e).2)
    (hdef : lE (rX e) = guardQ sTbl (rX e) (.bind (lE (rX ea)) (.bind (lE (rX eb)).wk1 (.ret retE))))
    (hw : aWorkL w H ε ea + aWorkL w H ε eb ≤ aWorkL w H ε e)
    (ha : eSOK(H, ε, ea)) (hb : eSOK(H, ε, eb))
    (hret : ∀ (ρ : Env Γ) (x : a.denote) (y : b.denote),
      Sat enc a (aExprL w H ε ea).1 x → Sat enc b (aExprL w H ε eb).1 y →
      exprFitsW w enc retE (.cons y (.cons x ρ)) ∧
        Sat enc t (aExprL w H ε e).1 (retE.eval (.cons y (.cons x ρ))) ∧
        exprWork Wd.f retE (.cons y (.cons x ρ)) = 0) :
    eSOK(H, ε, e) :=
  liftReE_guardQ_case H hH e ε hok _ (.bind (rE ea) (.bind (rE eb).wk1 (.ret retE))) hdef
    (fun _ => by dsimp only [dropSamplePtC, reSampC]; congr 1; congr 1; exact liftRe_rename_aux hw0 _ _ _ _)
    fun _ =>
      have hb' := (tWk1 hb).conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl
      (SessOK.bind ha (SessOK.bind hb' (SessOK.ret A Wd (B := 0)
        (fun ρ'' hp _ => by rcases ρ'' with _ | ⟨y, _ | ⟨x, ρ⟩⟩; exact (hret ρ x y hp.1.2 hp.2).1)
        (fun ρ'' hp _ => by rcases ρ'' with _ | ⟨y, _ | ⟨x, ρ⟩⟩; exact (hret ρ x y hp.1.2 hp.2).2.1)
        (fun ρ'' hp _ => by rcases ρ'' with _ | ⟨y, _ | ⟨x, ρ⟩⟩; exact (hret ρ x y hp.1.2 hp.2).2.2.le)))).conseq
        (fun _ h => h) (fun _ _ _ h => h) (by omega)

private theorem liftReE_sound_op (H : LiftOpHooks ℓ Pt C Dh encPt encT lam)
    (hH : H.Sound I hw0 enc A Wd) {Γ : List (Ty (atomicSig ℓ Pt))}
    (o : (fOps).Op) (a : Expr fOps Γ ((fOps).dom o)) (ε : AEnv Γ) (hok : (aExprL w H ε (.op o a)).2)
    (haOk : eSOK(H, ε, a)) : eSOK(H, ε, .op o a) := by
  cases ht : isFig8TblOp o with
  | false =>
    rcases o with ((p | (_ | _)) | _)
    · cases hqa : exprFig8QFree a with
      | true => exact liftReE_sound_qFree H hH _ (by simp [exprFig8QFree, isFig8TblOp, hqa]) ε hok
      | false =>
        have hq : exprFig8QFree (Expr.op (O := fOps) (Sum.inl (Sum.inl p)) a) = false := by
          simp [exprFig8QFree, isFig8TblOp, hqa]
        rw [liftReE_un_eq (Expr.op (O := fOps) (Sum.inl (Sum.inl p)) a) a _ hq rfl]
        exact liftReE_bind_un (Bop := H.opW (Sum.inl (Sum.inl p)) (aExprL w H ε a).1)
          (.op (O := sOps) (Sum.inl (Sum.inl (Sum.inl (Sum.inl p)))) (.var .zero)) haOk
          fun _ x _ _ sx fx => by
            obtain ⟨so, hio⟩ := hH.pure_sound p _ x sx
            exact ⟨⟨trivial, valFitsW_of_sat enc w _ _ _ hok.2.1 so,
              Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.add_le_add_right hio 1)) hok.2.2⟩,
              so, by simpa only [exprWork, Expr.eval, Env.get, Nat.zero_add] using hH.pure_wt p _ x sx fx⟩
    all_goals simp [isFig8TblOp] at ht
  | true =>
    have hs : (sTbl (.inl (.inl o))).isSome = true := by rw [sessTblL_isSome_fig8]; exact ht
    let J := reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
    have hdef : lE (rX (.op o a)) =
        .bind (lE (rX a)) (.bind (.query (I := ptIf) (.inl ⟨.inl (.inl o), hs⟩) (.var .zero))
          (.ret (((sTbl (.inl (.inl o))).get hs).postE _))) := by
      rcases o with ((_ | (pe | _)) | _)
      · exact absurd ht (by simp [isFig8TblOp])
      · cases pe; rfl
      · rfl
      · rfl
    have hEq : rE (.op o a) =
        .bind (rE a) (.bind (.query (I := J) (.inl ⟨.inl (.inl o), hs⟩) (.var .zero))
          (.ret (((sTbl (.inl (.inl o))).get hs).postE _))) :=
      (reSamp_drop_congr (w := w) (hw0 := hw0) hdef _).trans rfl
    rw [hEq]
    have hqOk := (SessOK.query (I := J) (A := A) (W := Wd) (Be := 0) (Bq := H.opW o (aExprL w H ε a).1)
      (P := fun ρ' : Env ((fOps).dom o :: _) =>
        EnvSat enc ε (envTl ρ') ∧ Sat enc _ (aExprL w H ε a).1 (envHd ρ'))
      (Q := fun ρ' y => Sat enc _ (H.opShp o (aExprL w H ε a).1)
        ((((sTbl (.inl (.inl o))).get hs).postE []).eval (.cons y (.cons (envHd ρ') .nil))))
      (.inl ⟨.inl (.inl o), hs⟩) (.var .zero)
      (fun ρ' hp hρ' => by rcases ρ' with _ | ⟨x, _⟩; exact ⟨trivial, Nat.zero_le _, hH.tbl_wt o hs _ x hp.2 hρ'.1⟩)
      (fun ρ' hp hρ' y hy => by rcases ρ' with _ | ⟨x, _⟩; exact hH.tbl_ans o hs _ x hp.2 hρ'.1 y hy)).conseq
      (B' := H.opW o (aExprL w H ε a).1) (fun _ h => h) (fun _ _ _ h => h) (by omega)
    have hpOk := SessOK.ret (w := w) (I := J) (P := fun ρ'' =>
      (EnvSat enc ε (envTl (envTl ρ'')) ∧ Sat enc _ (aExprL w H ε a).1 (envHd (envTl ρ''))) ∧
        Sat enc _ (H.opShp o (aExprL w H ε a).1)
          ((((sTbl (.inl (.inl o))).get hs).postE []).eval
            (.cons (envHd ρ'') (.cons (envHd (envTl ρ'')) .nil))))
      (Q := fun _ y => Sat enc _ (H.opShp o (aExprL w H ε a).1) y) (B := 0)
      (e := ((sTbl (.inl (.inl o))).get hs).postE _) A Wd
      (fun ρ'' _ _ => (sessTblL_postE_props enc Wd.f o hs _ ρ'').1)
      (fun ρ'' hp _ => by rcases ρ'' with _ | ⟨y, _ | ⟨x, ρ⟩⟩; exact sessTblL_postE_eval_eq o hs y x ρ ▸ hp.2)
      (fun ρ'' _ _ => (sessTblL_postE_props (w := w) enc Wd.f o hs _ ρ'').2.le)
    exact (SessOK.bind (Qb := fun _ y => Sat enc _ (H.opShp o (aExprL w H ε a).1) y) haOk
      (SessOK.bind (Qb := fun _ y => Sat enc _ (H.opShp o (aExprL w H ε a).1) y) hqOk hpOk)).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [aWorkL]; omega)

private theorem foldM_step_inv {Γ0 : List (Ty (atomicSig ℓ Pt))}
    {t0 u0 : Ty (atomicSig ℓ Pt)} (Kc m : ℕ) (elShp : Shp t0) (zShp : Shp u0) (sh : ℕ → Shp u0)
    (ε : AEnv Γ0) (fx : Comp sOps _ (t0 :: u0 :: u0 :: .list t0 :: .list t0 :: Γ0) u0)
    (hsh0 : Shp.Le u0 zShp (sh 0))
    (hfStep : ∀ j < m, ∃ W, sOK
      (fun ρf => EnvSat enc ε (envTl (envTl (envTl (envTl (envTl ρf))))) ∧
        Sat enc _ elShp (envHd ρf) ∧ Sat enc _ (sh j) (envHd (envTl ρf)))
      fx (fun _ y => Sat enc _ (sh (j + 1)) y) W)
    (z0 : u0.denote) (rv lv : (Ty.list t0).denote) (ρ : Env Γ0)
    (hEnv : EnvSat enc ε ρ) (hLen : rv.length ≤ m) (hMem : ∀ x ∈ rv, Sat enc _ elShp x)
    (hz : Sat enc _ zShp z0) (hfit3 : EnvFitsW w enc (.cons z0 (.cons rv (.cons lv ρ))))
    (j : ℕ) (hj : j ≤ min Kc rv.length) :
    ∀ acc ∈ gsupp _ A
      (foldML (fun x acc => wireEval fx
        (Env.cons x (Env.cons acc (Env.cons z0 (Env.cons (t := .list t0) rv (Env.cons (t := .list t0) lv ρ))))))
        z0 (rv.take j)),
      ValFitsW w enc _ acc ∧ Sat enc _ (sh j) acc := by
  induction j with
  | zero => intro acc hacc; cases mem_gsupp_pure hacc; exact ⟨hfit3.1, sat_mono enc _ _ _ _ hsh0 hz⟩
  | succ j ih =>
    intro acc hacc
    have hjLen : j < rv.length := Nat.lt_of_succ_le (hj.trans (Nat.min_le_right _ _))
    have hjm : j < m := Nat.lt_of_lt_of_le hjLen hLen
    rw [List.take_succ_eq_append_getElem hjLen, foldML_append_single] at hacc
    obtain ⟨acc0, hacc0, hacc1⟩ := mem_gsupp_bind hacc
    obtain ⟨hva0, hsa0⟩ := ih (Nat.le_of_succ_le hj) acc0 hacc0
    have hxMem : rv[j] ∈ rv := List.getElem_mem hjLen
    obtain ⟨_, hfj⟩ := hfStep j hjm
    let ρf : Env (t0 :: u0 :: u0 :: .list t0 :: .list t0 :: Γ0) :=
      .cons rv[j] (.cons acc0 (.cons z0 (.cons (t := .list t0) rv (.cons (t := .list t0) lv ρ))))
    exact ⟨hfj.valFitsW (ρ := ρf) ⟨hEnv, hMem _ hxMem, hsa0⟩ ⟨hfit3.2.1.2 _ hxMem, hva0, hfit3⟩ hacc1,
      hfj.post ρf ⟨hEnv, hMem _ hxMem, hsa0⟩ ⟨hfit3.2.1.2 _ hxMem, hva0, hfit3⟩ acc hacc1⟩

private theorem foldM_sok_of_sh {Γ0 : List (Ty (atomicSig ℓ Pt))}
    {t0 u0 : Ty (atomicSig ℓ Pt)} (Kc m Bf : ℕ) (hKc : Kc < 2 ^ w)
    (elShp : Shp t0) (zShp out : Shp u0) (sh : ℕ → Shp u0)
    (ε : AEnv Γ0) (fx : Comp sOps _ (t0 :: u0 :: u0 :: .list t0 :: .list t0 :: Γ0) u0)
    (hsh0 : Shp.Le u0 zShp (sh 0)) (hshOut : ∀ j ≤ m, Shp.Le u0 (sh j) out)
    (hfStep : ∀ j < m, ∃ W, sOK
      (fun ρf => EnvSat enc ε (envTl (envTl (envTl (envTl (envTl ρf))))) ∧
        Sat enc _ elShp (envHd ρf) ∧ Sat enc _ (sh j) (envHd (envTl ρf)))
      fx (fun _ y => Sat enc _ (sh (j + 1)) y) W)
    (hfOut : sOK
      (fun ρf => EnvSat enc ε (envTl (envTl (envTl (envTl (envTl ρf))))) ∧
        Sat enc _ elShp (envHd ρf) ∧ Sat enc _ out (envHd (envTl ρf)))
      fx (fun _ _ => True) Bf) :
    sOK (fun ρ3 : Env (u0 :: .list t0 :: .list t0 :: Γ0) =>
      (EnvSat enc ε (envTl (envTl (envTl ρ3))) ∧
        (envHd (envTl ρ3)).length ≤ m ∧ ∀ x ∈ envHd (envTl ρ3), Sat enc _ elShp x) ∧
      Sat enc _ zShp (envHd ρ3))
      (.foldM Kc (.var (.succ .zero)) (.var .zero) fx) (fun _ y => Sat enc _ out y) (Kc * Bf) where
  fits ρ3 hP3 hfit3 := by
    rcases ρ3 with _ | ⟨z0, _ | ⟨rv, _ | ⟨lv, ρ⟩⟩⟩
    refine ⟨hKc, by simp [exprFitsW], by simp [exprFitsW], fun j hjK x hx acc hacc => ?_⟩
    obtain ⟨hjLen, hget⟩ := List.getElem?_eq_some_iff.mp hx
    have hjm : j < m := Nat.lt_of_lt_of_le hjLen hP3.1.2.1
    have hxMem : x ∈ rv := hget ▸ List.getElem_mem hjLen
    obtain ⟨hva, hsa⟩ := foldM_step_inv Kc m elShp zShp sh ε fx hsh0 hfStep z0 rv lv ρ
      hP3.1.1 hP3.1.2.1 hP3.1.2.2 hP3.2 hfit3 j (Nat.le_min.mpr ⟨Nat.le_of_lt hjK, Nat.le_of_lt hjLen⟩)
      acc hacc
    obtain ⟨_, hfj⟩ := hfStep j hjm
    exact ⟨hva, hfj.fits _ ⟨hP3.1.1, hP3.1.2.2 x hxMem, hsa⟩ ⟨hfit3.2.1.2 x hxMem, hva, hfit3⟩⟩
  post ρ3 hP3 hfit3 y hy := by
    rcases ρ3 with _ | ⟨z0, _ | ⟨rv, _ | ⟨lv, ρ⟩⟩⟩
    dsimp only [wireEval, Expr.eval, Env.get] at hy
    exact sat_mono enc _ _ _ _ (hshOut _ ((Nat.min_le_right _ _).trans hP3.1.2.1))
      (foldM_step_inv Kc m elShp zShp sh ε fx hsh0 hfStep z0 rv lv ρ
        hP3.1.1 hP3.1.2.1 hP3.1.2.2 hP3.2 hfit3 _ le_rfl y ((take_min_len rv Kc).symm ▸ hy)).2
  dyn ρ3 hP3 hfit3 := by
    rcases ρ3 with _ | ⟨z0, _ | ⟨rv, _ | ⟨lv, ρ⟩⟩⟩
    change 0 + 0 + Kc * sSup _ ≤ Kc * Bf
    simp only [Nat.zero_add, Expr.eval, Env.get]
    refine Nat.mul_le_mul_left Kc ?_
    let S_vals := {v | ∃ k < Kc, ∃ x ∈ rv.take Kc,
      ∃ acc ∈ gsupp _ A
        (foldML (fun x acc => wireEval fx (.cons x (.cons acc (.cons z0 (.cons rv (.cons lv ρ))))))
          z0 (rv.take k)),
        v = dynX A Wd fx (.cons x (.cons acc (.cons z0 (.cons rv (.cons lv ρ)))))}
    by_cases hne : S_vals.Nonempty
    · refine csSup_le hne ?_
      rintro _ ⟨k, hk, x, hx, acc, hacc, rfl⟩
      have hxMem : x ∈ rv := List.mem_of_mem_take hx
      rw [← take_min_len rv k] at hacc
      obtain ⟨hva, hsa⟩ := foldM_step_inv Kc m elShp zShp sh ε fx hsh0 hfStep z0 rv lv ρ
        hP3.1.1 hP3.1.2.1 hP3.1.2.2 hP3.2 hfit3 (min k rv.length)
        (min_le_min (Nat.le_of_lt hk) le_rfl) acc hacc
      exact hfOut.dyn _ ⟨hP3.1.1, hP3.1.2.2 x hxMem,
        sat_mono enc _ _ _ _ (hshOut _ ((Nat.min_le_right _ _).trans hP3.1.2.1)) hsa⟩
        ⟨hfit3.2.1.2 x hxMem, hva, hfit3⟩
    · change sSup S_vals ≤ Bf; rw [Set.not_nonempty_iff_eq_empty.mp hne]; simp

private theorem liftReE_sound_foldrB (H : LiftOpHooks ℓ Pt C Dh encPt encT lam)
    (hH : H.Sound I hw0 enc A Wd) {Γ0 : List (Ty (atomicSig ℓ Pt))}
    {t0 u0 : Ty (atomicSig ℓ Pt)} (Kc : ℕ)
    (l : Expr fOps Γ0 (.list t0)) (z : Expr fOps Γ0 u0) (f : Expr fOps (t0 :: u0 :: Γ0) u0)
    (ε : AEnv Γ0) (hok : (aExprL w H ε (.foldrB Kc l z f)).2)
    (ihl : eSOK(H, ε, l)) (ihz : eSOK(H, ε, z))
    (ihf : ∀ (ε' : AEnv (t0 :: u0 :: Γ0)), (aExprL w H ε' f).2 → eSOK(H, ε', f)) :
    eSOK(H, ε, .foldrB Kc l z f) := by
  let fx : Comp sOps _ (t0 :: u0 :: u0 :: .list t0 :: .list t0 :: Γ0) u0 :=
    (rE f).renameM (liftRen (liftRen (fun ⦃_⦄ v => .succ (.succ (.succ v)))))
  refine liftReE_guardQ_case H hH (.foldrB Kc l z f) ε hok _
    (.bind (rE l) (.bind (.foldM Kc (.var .zero) .nil (.ret (.cons (.var .zero) (.var (.succ .zero)))))
      (.bind (rE z).wk2 (.foldM Kc (.var (.succ .zero)) (.var .zero) fx)))) rfl
    (fun _ => by
      dsimp only [dropSamplePtC, reSampC, Comp.wk2, Comp.wk1, fx]; congr 1; congr 1; congr 1
      · exact liftRe_rename_aux hw0 (fun _ v => .succ (.succ v)) _ _ _
      · congr 1; exact liftRe_rename_aux hw0 _ _ _ _) fun hq => ?_
  let rl := aExprL w H ε l; let rz := aExprL w H ε z; let m := min Kc rl.1.1
  let B := fun s => aExprL w H (.cons rl.1.2 (.cons s ε)) f
  let out := loopShp u0 B rz.1 m; let Bf := aWorkL w H (.cons rl.1.2 (.cons out ε)) f
  obtain ⟨sh, hsh0, hshStep, hshOut, hBout⟩ := loop_familyE u0 B rz.1 m hok.2.2.2
  have hfStep : ∀ j < m, ∃ W, sOK
      (fun ρf => EnvSat enc ε (envTl (envTl (envTl (envTl (envTl ρf))))) ∧
        Sat enc _ rl.1.2 (envHd ρf) ∧ Sat enc _ (sh j) (envHd (envTl ρf)))
      fx (fun _ y => Sat enc _ (sh (j + 1)) y) W := fun j hj =>
    ⟨_, (tL2Wk3 (ihf (.cons rl.1.2 (.cons (sh j) ε)) (hshStep j hj).1)).conseq
      (fun _ ⟨he, hx, ha⟩ => ⟨hx, ha, he⟩)
      (fun _ y _ hy => sat_mono enc _ _ _ y (hshStep j hj).2 hy) le_rfl⟩
  have hfOut : sOK
      (fun ρf => EnvSat enc ε (envTl (envTl (envTl (envTl (envTl ρf))))) ∧
        Sat enc _ rl.1.2 (envHd ρf) ∧ Sat enc _ out (envHd (envTl ρf)))
      fx (fun _ _ => True) Bf :=
    (tL2Wk3 (ihf (.cons rl.1.2 (.cons out ε)) hBout)).conseq
      (fun _ ⟨he, hx, ha⟩ => ⟨hx, ha, he⟩) (fun _ _ _ _ => trivial) le_rfl
  have hrev : sOK
      (fun ρ' : Env (.list t0 :: Γ0) => EnvSat enc ε (envTl ρ') ∧
        (envHd ρ').length ≤ rl.1.1 ∧ ∀ x ∈ envHd ρ', Sat enc _ rl.1.2 x)
      (.foldM Kc (.var .zero) .nil (.ret (.cons (.var .zero) (.var (.succ .zero)))))
      (fun _ rv => rv.length ≤ m ∧ ∀ x ∈ rv, Sat enc _ rl.1.2 x) 0 := by
    refine (SessOK.foldM (Bl := 0) (Bz := 0) (Bf := 0) Kc (.var .zero) .nil
      (.ret (.cons (.var .zero) (.var (.succ .zero)))) (fun _ x => Sat enc _ rl.1.2 x)
      (fun _ j acc => acc.length = j ∧ ∀ x ∈ acc, Sat enc _ rl.1.2 x) hok.1
      (fun ρ' hp _ => by rcases ρ' with _ | ⟨_, _⟩; exact ⟨by simp [exprFitsW], by simp [exprWork],
        fun x hx => hp.2.2 x (List.mem_of_mem_take hx)⟩)
      (fun _ _ _ => ⟨by simp [exprFitsW], by simp [exprWork], rfl, fun _ h => absurd h List.not_mem_nil⟩)
      fun j hj => SessOK.ret A Wd (B := 0)
        (fun ρf hp _ => by
          rcases ρf with _ | ⟨_, _ | ⟨acc, _ | ⟨_, _⟩⟩⟩
          have : Kc < 2 ^ w := hok.1; have : acc.length = j := hp.2.2.1
          exact ⟨trivial, trivial, by show acc.length + 1 < 2 ^ w; omega⟩)
        (fun ρf hp _ => by
          rcases ρf with _ | ⟨x, _ | ⟨acc, _ | ⟨_, _⟩⟩⟩
          refine ⟨by change (x :: acc).length = j + 1; simpa [List.length_cons] using congrArg Nat.succ hp.2.2.1,
            fun _ hy => ?_⟩
          rcases List.mem_cons.1 hy with rfl | hy
          · exact hp.2.1
          · exact hp.2.2.2 _ hy)
        (fun _ _ _ => by simp [exprWork])).conseq
      (fun _ h => h) (fun ρ' _ hp ⟨hlen, hmem⟩ => by
        rcases ρ' with _ | ⟨_, _⟩; exact ⟨hlen ▸ min_le_min (Nat.le_refl Kc) hp.2.1, hmem⟩) (by omega)
  have hfold := foldM_sok_of_sh Kc m Bf hok.1 rl.1.2 rz.1 out sh ε fx hsh0 hshOut hfStep hfOut
  have hmid : sOK
      (fun ρ2 : Env (.list t0 :: .list t0 :: Γ0) =>
        EnvSat enc ε (envTl (envTl ρ2)) ∧ (envHd ρ2).length ≤ m ∧
          ∀ x ∈ envHd ρ2, Sat enc _ rl.1.2 x)
      (Comp.bind (rE z).wk2 (Comp.foldM Kc (.var (.succ .zero)) (.var .zero) fx))
      (fun _ y => Sat enc _ out y) (aWorkL w H ε z + Kc * Bf) :=
    SessOK.bind ((tWk2 ihz).conseq (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
      (hfold.conseq (fun ρ3 h => by rcases ρ3 with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩; exact h)
        (fun _ _ _ h => h) le_rfl)
  have hflag : (exprFig8QFree l && exprFig8QFree z && exprFig8QFree f) = false := hq
  have hmult : aWorkL w H ε (.foldrB Kc l z f) = aWorkL w H ε l + aWorkL w H ε z + Kc * Bf := by
    simp [aWorkL, hflag, Bf, out, B, m, rl, rz]
  rw [hmult]
  exact (SessOK.bind ihl (SessOK.bind hrev (hmid.conseq
    (fun _ ⟨h1, h2⟩ => ⟨h1.1, h2.1, h2.2⟩) (fun _ _ _ h => h) le_rfl))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

private theorem liftReE_list_pre {Γ : List (Ty (atomicSig ℓ Pt))} {a : Ty (atomicSig ℓ Pt)}
    (Kc : ℕ) (ε : AEnv Γ) (sl : Shp (.list a))
    (ρ' : Env (.list a :: Γ))
    (h : EnvSat enc ε (envTl ρ') ∧ Sat enc (.list a) sl (envHd ρ'))
    (_ : EnvFitsW w enc ρ') :
    exprFitsW w enc (.var .zero : Expr sOps (.list a :: Γ) (.list a)) ρ' ∧
      exprWork Wd.f (.var .zero : Expr sOps (.list a :: Γ) (.list a)) ρ' ≤ 0 ∧
      (((.var .zero : Expr sOps (.list a :: Γ) (.list a)).eval ρ').take Kc).length ≤ min Kc sl.1 ∧
      ∀ x ∈ (((.var .zero : Expr sOps (.list a :: Γ) (.list a)).eval ρ').take Kc),
        Sat enc a sl.2 x := by
  rcases ρ' with _ | ⟨_, _⟩
  exact ⟨by simp [exprFitsW], by simp [exprWork],
    by simp only [Expr.eval, Env.get, List.length_take]; exact min_le_min le_rfl h.2.1,
    fun _ hx => h.2.2 _ (List.mem_of_mem_take hx)⟩

/-- **`SessOK` on a lifted `atomicFig8Ops` expression `liftReE … e`** — works uniformly for both
untabled (`qFree`) and tabled (`ptEnc`/`sym`/`grp`) expressions. -/
theorem liftReE_sound (H : LiftOpHooks ℓ Pt C Dh encPt encT lam)
    (hH : H.Sound I hw0 enc A Wd) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t) (ε : AEnv Γ),
      (aExprL w H ε e).2 →
      SessOK w enc A Wd (fun ρ => EnvSat enc ε ρ)
        (liftReE C K Dh encPt encT decT lam I hw0 e)
        (fun _ y => Sat enc t (aExprL w H ε e).1 y)
        (aWorkL w H ε e) := by
  intro Γ t e; induction e with
  | var _ | unit | bool _ | none | nil => intro ε _; exact liftReE_sound_qFree H hH _ rfl ε trivial
  | nat _ => intro ε hok; exact liftReE_sound_qFree H hH _ rfl ε hok
  | add a b iha ihb =>
    intro ε hok
    exact liftReE_bin_case H hH (.add a b) a b _ ε hok rfl le_rfl (iha ε hok.1) (ihb ε hok.2.1)
      fun _ x y sx sy => let hle := Nat.add_le_add sx sy
        ⟨⟨trivial, trivial, Nat.lt_of_le_of_lt hle hok.2.2⟩, hle, rfl⟩
  | sub a b iha ihb =>
    intro ε hok
    exact liftReE_bin_case H hH (.sub a b) a b _ ε hok rfl le_rfl (iha ε hok.1) (ihb ε hok.2)
      fun _ x y sx _ => ⟨⟨trivial, trivial⟩, Nat.le_trans (Nat.sub_le x y) sx, rfl⟩
  | mulK k a iha =>
    intro ε hok
    exact liftReE_un_case H hH (.mulK k a) a _ ε hok rfl le_rfl (iha ε hok.2.1)
      fun _ x sx => let hle := Nat.mul_le_mul_left k sx
        ⟨⟨hok.1, trivial, Nat.lt_of_le_of_lt hle hok.2.2⟩, hle, Nat.zero_le _⟩
  | divK k a iha | modK k a iha =>
    intro ε hok
    exact liftReE_un_case H hH _ a _ ε hok rfl le_rfl (iha ε hok.2)
      fun _ x sx => ⟨⟨hok.1, trivial⟩,
        Nat.le_trans (by first | exact Nat.div_le_self x k | exact Nat.mod_le x k) sx, Nat.zero_le _⟩
  | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb =>
    intro ε hok
    exact liftReE_bin_case H hH _ a b _ ε hok rfl le_rfl (iha ε hok.1) (ihb ε hok.2)
      fun _ _ _ _ _ => ⟨⟨trivial, trivial⟩, trivial, rfl⟩
  | not a iha =>
    intro ε hok
    exact liftReE_un_case H hH (.not a) a _ ε hok rfl le_rfl (iha ε hok)
      fun _ _ _ => ⟨trivial, trivial, Nat.zero_le _⟩
  | ite c a b ihc iha ihb =>
    intro ε hok
    refine liftReE_guardQ_case H hH (.ite c a b) ε hok _
      (.bind (rE c) (.ite (.var .zero) (rE a).wk1 (rE b).wk1)) rfl
      (fun _ => by dsimp only [dropSamplePtC, reSampC, Comp.wk1]; congr 1; congr 1 <;>
        exact liftRe_rename_aux hw0 _ _ _ _) fun _ =>
      SessOK.bind (ihc ε hok.1) ((SessOK.ite (b := .var .zero) (Bb := 0)
        (Bbody := max (aWorkL w H ε a) (aWorkL w H ε b))
        (fun _ _ _ => ⟨by simp [exprFitsW], by simp [exprWork]⟩)
        ((tWk1 (iha ε hok.2.1)).conseq
          (fun _ h => h.1.1) (fun _ y _ hy => sat_max_left enc _ _ _ y hy) (le_max_left _ _))
        ((tWk1 (ihb ε hok.2.2)).conseq
          (fun _ h => h.1.1) (fun _ y _ hy => sat_max_right enc _ _ _ y hy)
          (le_max_right _ _))).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega))
  | pair a b iha ihb =>
    intro ε hok
    exact liftReE_bin_case H hH (.pair a b) a b _ ε hok rfl le_rfl (iha ε hok.1) (ihb ε hok.2)
      fun _ _ _ sx sy => ⟨⟨trivial, trivial⟩, ⟨sx, sy⟩, rfl⟩
  | fst a iha =>
    intro ε hok
    exact liftReE_un_case H hH (.fst a) a _ ε hok rfl le_rfl (iha ε hok)
      fun _ _ sx => ⟨trivial, sx.1, Nat.zero_le _⟩
  | snd a iha =>
    intro ε hok
    exact liftReE_un_case H hH (.snd a) a _ ε hok rfl le_rfl (iha ε hok)
      fun _ _ sx => ⟨trivial, sx.2, Nat.zero_le _⟩
  | inl a iha | inr a iha | some a iha =>
    intro ε hok
    exact liftReE_un_case H hH _ a _ ε hok rfl le_rfl (iha ε hok)
      fun _ _ sx => ⟨by simp [exprFitsW], sx, Nat.zero_le _⟩
  | @caseOpt _ t0 _ e n s ihe ihn ihs =>
    intro ε hok; let re : Shp t0 := (aExprL w H ε e).1
    refine liftReE_guardQ_case H hH (.caseOpt e n s) ε hok _
      (.bind (rE e) (.caseOpt (.var .zero) (rE n).wk1
        ((rE s).renameM (liftRen (fun ⦃_⦄ v => .succ v))))) rfl
      (fun _ => by dsimp only [dropSamplePtC, reSampC, Comp.wk1]; congr 1; congr 1 <;>
        exact liftRe_rename_aux hw0 _ _ _ _) fun _ =>
      SessOK.bind (ihe ε hok.1) ((SessOK.caseOpt (e := .var .zero) (Be := 0)
        (Bbody := max (aWorkL w H ε n) (aWorkL w H (.cons re ε) s)) (Qa := fun _ x => Sat enc t0 re x)
        (fun ρ h _ => ⟨by simp [exprFitsW], by simp [exprWork], fun _ hx => by
          rcases ρ with _ | ⟨_, _⟩; simp only [Expr.eval, Env.get, envHd_cons] at h hx; rw [hx] at h; exact h.2⟩)
        ((tWk1 (ihn ε hok.2.1)).conseq
          (fun _ h => h.1.1) (fun _ y _ hy => sat_max_left enc _ _ _ y hy) (le_max_left _ _))
        (liftWk1_sat (ihs (.cons re ε) hok.2.2)
          (fun _ y _ hy => sat_max_right enc _ _ _ y hy) (le_max_right _ _))).conseq
        (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [aWorkL, re]; omega))
  | caseSum e l r ihe ihl ihr =>
    intro ε hok; let re := aExprL w H ε e
    refine liftReE_guardQ_case H hH (.caseSum e l r) ε hok _
      (.bind (rE e) (.caseSum (.var .zero)
        ((rE l).renameM (liftRen (fun ⦃_⦄ v => .succ v)))
        ((rE r).renameM (liftRen (fun ⦃_⦄ v => .succ v))))) rfl
      (fun _ => by dsimp only [dropSamplePtC, reSampC]; congr 1; congr 1 <;>
        exact liftRe_rename_aux hw0 _ _ _ _) fun _ =>
      SessOK.bind (ihe ε hok.1) ((SessOK.caseSum (Be := 0)
        (Bbody := max (aWorkL w H (.cons re.1.1 ε) l) (aWorkL w H (.cons re.1.2 ε) r))
        (Qa := fun _ x => Sat enc _ re.1.1 x) (Qb := fun _ y => Sat enc _ re.1.2 y)
        (fun ρ h _ => ⟨by simp [exprFitsW], by simp [exprWork],
          fun _ hx => by rcases ρ with _ | ⟨_, _⟩; simp only [Expr.eval, Env.get, envHd_cons] at h hx; rw [hx] at h; exact h.2,
          fun _ hy => by rcases ρ with _ | ⟨_, _⟩; simp only [Expr.eval, Env.get, envHd_cons] at h hy; rw [hy] at h; exact h.2⟩)
        (liftWk1_sat (ihl (.cons re.1.1 ε) hok.2.1)
          (fun _ y _ hy => sat_max_left enc _ _ _ y hy) (le_max_left _ _))
        (liftWk1_sat (ihr (.cons re.1.2 ε) hok.2.2)
          (fun _ y _ hy => sat_max_right enc _ _ _ y hy) (le_max_right _ _))).conseq
        (fun _ h => h) (fun _ _ _ h => h) (by dsimp only [aWorkL, re]; omega))
  | letE e b ihe ihb =>
    intro ε hok
    refine liftReE_guardQ_case H hH (.letE e b) ε hok _ (.bind (rE e) (rE b)) rfl (fun _ => rfl) fun _ =>
      SessOK.bind (ihe ε hok.1) ((ihb (.cons (aExprL w H ε e).1 ε) hok.2).conseq
        (fun ρ h => by rcases ρ with _ | ⟨_, _⟩; exact ⟨h.2, h.1⟩) (fun _ _ _ h => h) le_rfl)
  | op o a iha => intro ε hok; exact liftReE_sound_op H hH o a ε hok (iha ε hok.1)
  | cons x l ihx ihl =>
    intro ε hok
    exact liftReE_bin_case H hH (.cons x l) x l _ ε hok rfl le_rfl (ihx ε hok.1) (ihl ε hok.2.1)
      fun _ _ _ sx sl => ⟨⟨trivial, trivial, Nat.lt_of_le_of_lt (Nat.add_le_add_right sl.1 1) hok.2.2⟩,
        ⟨Nat.add_le_add_right sl.1 1, fun _ hy => by
          rcases List.mem_cons.1 hy with rfl | hy
          · exact sat_max_left enc _ _ _ _ sx
          · exact sat_max_right enc _ _ _ _ (sl.2 _ hy)⟩, rfl⟩
  | len l ihl =>
    intro ε hok
    exact liftReE_un_case H hH (.len l) l _ ε hok rfl le_rfl (ihl ε hok)
      fun _ _ sl => ⟨trivial, sl.1, Nat.zero_le _⟩
  | take n l ihn ihl =>
    intro ε hok
    exact liftReE_bin_case H hH (.take n l) n l _ ε hok rfl le_rfl (ihn ε hok.1) (ihl ε hok.2)
      fun _ _ _ sn sl => ⟨⟨trivial, trivial⟩, by
        simp only [Expr.eval, Env.get, Sat, List.length_take]
        exact ⟨min_le_min sn sl.1, fun _ hy => sl.2 _ (List.mem_of_mem_take hy)⟩, rfl⟩
  | appendL Kc a b iha ihb =>
    intro ε hok
    exact liftReE_bin_case H hH (.appendL Kc a b) a b _ ε hok rfl le_rfl (iha ε hok.2.1) (ihb ε hok.2.2)
      fun _ _ _ sa sb => ⟨⟨hok.1, trivial, trivial⟩, ⟨by
        simp only [Expr.eval, Env.get, List.length_take, List.length_append]
        exact min_le_min (Nat.le_refl Kc) (Nat.add_le_add sa.1 sb.1), fun _ hy => by
          simp only [Expr.eval, Env.get] at hy
          rcases List.mem_append.1 (List.mem_of_mem_take hy) with hy | hy
          · exact sat_max_left enc _ _ _ _ (sa.2 _ hy)
          · exact sat_max_right enc _ _ _ _ (sb.2 _ hy)⟩, rfl⟩
  | findB Kc l p ihl ihp =>
    intro ε hok; let rl := aExprL w H ε l
    refine liftReE_list_case H hH Kc (.findB Kc l p) l p
      (.findM Kc (.var .zero) ((rE p).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) _ ε hok rfl
      (fun _ => by dsimp only [dropSamplePtC, reSampC]; congr 1; congr 1; exact liftRe_rename_aux hw0 _ _ _ _)
      (ihl ε hok.2.1) ((SessOK.findM (Bl := 0) (Bp := aWorkL w H (.cons rl.1.2 ε) p)
        (ElemOK := fun _ x => Sat enc _ rl.1.2 x) Kc (min Kc rl.1.1) (.var .zero) _ hok.1
        (liftReE_list_pre Kc ε rl.1)
        (liftWk1_sat (ihp (.cons rl.1.2 ε) hok.2.2) (fun _ _ _ _ => trivial) le_rfl)).conseq
        (fun _ h => h) (fun _ ov _ hov => by cases ov with | none => trivial | some v => exact hov v rfl)
        (by dsimp only [rl]; omega)) rfl
  | anyB Kc l p ihl ihp =>
    intro ε hok; let rl := aExprL w H ε l
    refine liftReE_list_case H hH Kc (.anyB Kc l p) l p
      (.anyM Kc (.var .zero) ((rE p).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) _ ε hok rfl
      (fun _ => by dsimp only [dropSamplePtC, reSampC]; congr 1; congr 1; exact liftRe_rename_aux hw0 _ _ _ _)
      (ihl ε hok.2.1) ((SessOK.anyM (Bl := 0) (Bp := aWorkL w H (.cons rl.1.2 ε) p)
        (ElemOK := fun _ x => Sat enc _ rl.1.2 x) Kc (min Kc rl.1.1) (.var .zero) _ hok.1
        (liftReE_list_pre Kc ε rl.1)
        (liftWk1_sat (ihp (.cons rl.1.2 ε) hok.2.2) (fun _ _ _ _ => trivial) le_rfl)).conseq
        (fun _ h => h) (fun _ _ _ _ => trivial) (by dsimp only [rl]; omega)) rfl
  | mapB Kc l f ihl ihf =>
    intro ε hok; let rl := aExprL w H ε l; let rf := aExprL w H (.cons rl.1.2 ε) f
    refine liftReE_list_case H hH Kc (.mapB Kc l f) l f
      (.mapM Kc (.var .zero) ((rE f).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) _ ε hok rfl
      (fun _ => by dsimp only [dropSamplePtC, reSampC]; congr 1; congr 1; exact liftRe_rename_aux hw0 _ _ _ _)
      (ihl ε hok.2.1) ((SessOK.mapM (Bl := 0) (Bf := aWorkL w H (.cons rl.1.2 ε) f)
        (ElemOK := fun _ x => Sat enc _ rl.1.2 x) (R := fun _ y => Sat enc _ rf.1 y)
        Kc (min Kc rl.1.1) (.var .zero) _ hok.1 (liftReE_list_pre Kc ε rl.1)
        (liftWk1_sat (ihf (.cons rl.1.2 ε) hok.2.2) (fun _ _ _ h => h) le_rfl)).conseq
        (fun _ h => h) (fun ρ' _ hp ⟨hlen, hmem⟩ => by
          rcases ρ' with _ | ⟨_, _⟩
          exact ⟨hlen.trans_le (by simp only [List.length_take]; exact min_le_min le_rfl hp.2.1), hmem⟩)
        (by dsimp only [rl]; omega)) rfl
  | foldrB Kc l z f ihl ihz ihf =>
    intro ε hok; exact liftReE_sound_foldrB H hH Kc l z f ε hok (ihl ε hok.2.1) (ihz ε hok.2.2.1) ihf
  | tconst a iha =>
    intro ε hok
    exact liftReE_un_case H hH (.tconst a) a _ ε hok rfl le_rfl (iha ε hok)
      fun _ _ sa => ⟨trivial, fun _ => sa, Nat.zero_le _⟩
  | tget m i ihm ihi =>
    intro ε hok
    exact liftReE_bin_case H hH (.tget m i) m i _ ε hok rfl le_rfl (ihm ε hok.1) (ihi ε hok.2)
      fun _ _ iv sm _ => ⟨⟨trivial, trivial⟩, sm iv, rfl⟩
  | tset m i a ihm ihi iha =>
    intro ε hok
    refine liftReE_guardQ_case H hH (.tset m i a) ε hok _
      (.bind (rE m) (.bind (rE i).wk1 (.bind (rE a).wk2
        (.ret (.tset (.var (.succ (.succ .zero))) (.var (.succ .zero)) (.var .zero)))))) rfl
      (fun _ => by
        dsimp only [dropSamplePtC, reSampC, Comp.wk1, Comp.wk2]; congr 1; congr 1
        · exact liftRe_rename_aux hw0 _ _ _ _
        · congr 1; exact liftRe_rename_aux hw0 _ _ _ _) fun _ =>
      (SessOK.bind (ihm ε hok.1)
        (SessOK.bind ((tWk1 (ihi ε hok.2.1)).conseq
            (fun _ h => h.1) (fun _ _ _ h => h) le_rfl)
          (SessOK.bind ((tWk2 (iha ε hok.2.2)).conseq
              (fun _ h => h.1.1) (fun _ _ _ h => h) le_rfl)
            (SessOK.ret A Wd (B := 0)
              (e := .tset (.var (.succ (.succ .zero))) (.var (.succ .zero)) (.var .zero))
              (fun _ _ _ => ⟨trivial, trivial, trivial⟩)
              (fun ρ''' hp _ j => by
                rcases ρ''' with _ | ⟨av, _ | ⟨iv, _ | ⟨mv, _⟩⟩⟩
                change Sat enc _ _ (if j = iv then av else mv j)
                by_cases hji : j = iv
                · rw [ite_eq_left_of_eq_true _ _ (eq_true hji)]; exact sat_max_right enc _ _ _ _ hp.2
                · rw [ite_eq_right_of_eq_false _ _ (eq_false hji)]; exact sat_max_left enc _ _ _ _ (hp.1.1.2 j))
              (fun _ _ _ => by simp [exprWork]))))).conseq
        (fun _ h => h) (fun _ _ _ h => h) (by dsimp [aWorkL]; omega)

/-- Convenience wrapper for `liftReE_sound` with explicit precondition `P`, output shape `U`,
and budget `B`. -/
theorem liftReE_sound_le (H : LiftOpHooks ℓ Pt C Dh encPt encT lam)
    (hH : H.Sound I hw0 enc A Wd)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {P : Env Γ → Prop} (e : Expr (atomicFig8Ops ℓ Pt C Dh encPt encT lam) Γ t)
    (ε : AEnv Γ) (U : Shp t) (B : ℕ)
    (hP : ∀ ρ, P ρ → EnvFitsW w enc ρ → EnvSat enc ε ρ)
    (hok : (aExprL w H ε e).2)
    (hLe : Shp.Le t (aExprL w H ε e).1 U)
    (hB : aWorkL w H ε e ≤ B) :
    SessOK w enc A Wd P (liftReE C K Dh encPt encT decT lam I hw0 e)
      (fun _ y => Sat enc t U y) B :=
  LiftReTabledSOK.SessOK.conseqF (liftReE_sound H hH e ε hok) hP
    (fun _ y _ _ hy => sat_mono enc t _ U y hLe hy) hB

end MainWalker

/-! ## 5. Default `sessPureHooks` + `ofCapAndNat` Hook Constructor -/

section PureAndCapHooks

/-- Build `LiftOpHooks` over `atomicFig8Ops` combining `sessPureHooks ℓ Pt` with `tblShp`. -/
@[expose] def mkFig8OpHooks (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (lam : Pt)
    (tblShp : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).cod o))
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ) :
    LiftOpHooks ℓ Pt C Dh encPt encT lam where
  opShp
    | .inl (.inl p), s => (sessPureHooks ℓ Pt).opShp p s
    | o, s => tblShp o s
  pureIo p s := (sessPureHooks ℓ Pt).opIo p s
  opW := opW

/-- Uniform bit/nat cap version using `ofCapAndNat capPrim capNat` for all tabled op codomains. -/
@[expose] def mkFig8CapHooks (ℓ capPrim capNat : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (lam : Pt)
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ) :
    LiftOpHooks ℓ Pt C Dh encPt encT lam :=
  mkFig8OpHooks ℓ Pt C Dh encPt encT lam
    (fun o _ => ofCapAndNat capPrim capNat ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).cod o)) opW

theorem mkFig8OpHooks_sound {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] (hPt : ∀ p : Pt, (BitCodec.encode p).length ≤ 768)
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W)) (hw0 : 0 < w)
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (Wd : SiteD (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (tblShp : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).cod o))
    (opW : (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op) →
      Shp ((atomicFig8Ops ℓ Pt C Dh encPt encT lam).dom o) → ℕ)
    (hpureW : ∀ (p : AtomicPureOp) s x,
      Sat (aEnc ℓ Pt) _ s x → ValFitsW w (aEnc ℓ Pt) _ x →
      Wd.f (.inl (.inl (.inl (.inl p)))) x ≤ opW (.inl (.inl p)) s)
    (htblW : ∀ (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op)
      (h : (sessTblL ℓ Pt W C K Dh encPt encT decT lam (.inl (.inl o))).isSome = true) s x,
      Sat (aEnc ℓ Pt) _ s x → ValFitsW w (aEnc ℓ Pt) _ x →
      Wd.q (.inl ⟨.inl (.inl o), h⟩) x ≤ opW o s)
    (htblA : ∀ (o : (atomicFig8Ops ℓ Pt C Dh encPt encT lam).Op)
      (h : (sessTblL ℓ Pt W C K Dh encPt encT decT lam (.inl (.inl o))).isSome = true) s x,
      Sat (aEnc ℓ Pt) _ s x → ValFitsW w (aEnc ℓ Pt) _ x →
      ∀ y, A (.inl ⟨.inl (.inl o), h⟩) x y →
        ValFitsW w (aEnc ℓ Pt) _ y ∧
          Sat (aEnc ℓ Pt) _ (tblShp o s)
            ((((sessTblL ℓ Pt W C K Dh encPt encT decT lam (.inl (.inl o))).get h).postE []).eval
              (.cons y (.cons x .nil)))) :
    (mkFig8OpHooks ℓ Pt C Dh encPt encT lam tblShp opW).Sound I hw0 (aEnc ℓ Pt) A Wd where
  pure_sound p s x hx := sessPureHooks_sound ℓ Pt hPt p s x hx
  pure_wt := hpureW
  tbl_wt := htblW
  tbl_ans o h s x hx hfx y hy := by
    rcases o with ((_ | (pe | sm)) | grp)
    · simp [sessTblL, sessTbl, fig8Tbl, fsTbl, OpQTbl.sum, OpQTbl.none'] at h
    · exact htblA (.inl (.inr (.inl pe))) h s x hx hfx y hy
    · exact htblA (.inl (.inr (.inr sm))) h s x hx hfx y hy
    · exact htblA (.inr grp) h s x hx hfx y hy

end PureAndCapHooks

end Computational.Proofs.WordRAM.Session.LiftReExprSOK
