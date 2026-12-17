/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean -- shake: keep
public import Computational.Proofs.ReductionDsl.MacroLift  -- proof-setup: allow-public-import mapCtx, mapTy, auxVar appear in exported signatures
public import Computational.Proofs.ReductionDsl.OpQuery  -- proof-setup: allow-public-import WireBij, TEmbed, OpQTbl, SampQTbl, withOpQ, liftC, liftE, qFree appear in exported signatures
public import Computational.Proofs.ReductionDsl.OpQuerySess  -- proof-setup: allow-public-import sessTblL appears in exported signatures
public import Computational.Proofs.ReductionDsl.PureAuxMacroLift  -- proof-setup: allow-public-import PureAuxBundle, compilePureAuxComp, compilePureAuxExpr appear in exported signatures
public import Computational.Proofs.WordRAM.Compile.CanonQueries  -- proof-setup: allow-public-import WireQDom appears in exported signatures
public import Computational.Proofs.WordRAM.Compile.Interface  -- proof-setup: allow-public-import AnsPred, gsupp, wireEval appear in exported signatures
public import Computational.Proofs.WordRAM.Compile.ReSamp  -- proof-setup: allow-public-import SampFn, reSampC, reSampI appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8Compile  -- proof-setup: allow-public-import dropSamplePtC, inlOpsC, isSamplePt, noSamp, sessBaseIface, sessPtIface, sessReSampFn, withAtomicSmp, withBaseSmp appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8DynTightOutAndQDomDefs  -- proof-setup: allow-public-import GsuppQDom, IdFig8TightExtra, sessChalQDomWhere, sessFsQPred appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8LiftReSOK  -- proof-setup: allow-public-import LiftQFree appears in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8LiftSOK  -- proof-setup: allow-public-import envHd, envTl appear in exported signatures
public import Computational.Proofs.WordRAM.Session.Fig8WireBij  -- proof-setup: allow-public-import fsHdrToQ, fsaeadHeaderWireBij appear in exported signatures
public import Computational.Proofs.WordRAM.Session.LiftReC  -- proof-setup: allow-public-import liftReC, liftReE appear in exported signatures
public import Computational.Proofs.WordRAM.Session.LinkInst  -- proof-setup: allow-public-import pos_of_ramWordWindow appears in exported signatures
public import Computational.Proofs.WordRAM.Session.LinkSlices  -- proof-setup: allow-public-import fsQueryFit, sessQueryMaxFs appear in exported signatures
import Computational.Proofs.WordRAM.Compile.CompCompileOn
import Computational.Proofs.WordRAM.Compile.GsuppFits

/-!
# Shared `GPost`, `GsuppQDom`, `WireQDom`, & `liftReC` Combinators (`AutoSessFig8FsDynQDomBase`)

**Not trusted.** Reusable engine shared by `Fig8DynTightOutAndQDom{Core,Fs,FsAuth}`.
LEAVES: none (no `sorry`, no axioms beyond the standard three).
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.RAM (Fig8G FsG)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec RAMWordWindow)
open ReductionDsl (AtomicSymOp Comp CostedReduction Env Expr FSAEADTag Iface Ops Sig Ty Var
  atomicFig8Ops atomicSessionOps atomicSig findML foldML fsaeadHeaderIface liftRen fig8SmCodec)
open SessionPrim (sessPrimSpec)

namespace Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynQDomBase

open Computational.Proofs.ReductionDsl.MacroLift (auxVar mapCtx mapTy)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed WireBij guardQ liftC liftE
  qFree withOpQ)
open Computational.Proofs.ReductionDsl.OpQuerySess (sessTblL)
open Computational.Proofs.ReductionDsl.PureAuxMacroLift (PureAuxBundle callPureMacroAux
  compilePureAuxComp compilePureAuxExpr)
open Computational.Proofs.WordRAM.Compile.CanonQueries (WireQDom wireQDom_bind_iff wireQDom_mono
  wireQDom_of_queriesIn wireQDom_pure)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.GsuppFits (gsupp_query_inr_subset mem_gsupp_bind
  mem_gsupp_pure)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred gsupp wireEval wireSpec)
open Computational.Proofs.WordRAM.Compile.ReSamp (SampFn reSampC reSampI)
open Computational.Proofs.WordRAM.Session.Fig8Compile (dropSamplePtC inlOpsC inlOpsE isSamplePt
  noSamp noSamplePt_liftC ptStbl sessBaseIface sessPtIface sessReSampFn withAtomicSmp withBaseSmp)
open Computational.Proofs.WordRAM.Session.Fig8DynTightOutAndQDomDefs (GsuppQDom IdFig8TightExtra
  sessChalQDomWhere sessFsQPred sessFsQPred_cs)
open Computational.Proofs.WordRAM.Session.Fig8LiftReSOK (LiftQFree liftReC_caseOpt_of_qFree
  liftReC_caseSum_of_qFree liftReC_ite_of_qFree liftReC_query_of_qFree liftReC_ret_of_qFree
  liftReX liftReX_eval)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl wireEval_renameM)
open Computational.Proofs.WordRAM.Session.Fig8WireBij (fsHdrToQ fsaeadHeaderWireBij)
open Computational.Proofs.WordRAM.Session.LiftReC (liftReC liftReC_bind liftReE liftReE_renameM)
open Computational.Proofs.WordRAM.Session.LinkInst (pos_of_ramWordWindow)
open Computational.Proofs.WordRAM.Session.LinkSlices (fsQueryFit sessQueryMaxFs)

attribute [local irreducible] sessReSampFn

/-! ## §1. Environment, `compTagsIn`, `WireQDom`, `renameM`, & `liftReC` Splitting -/

section BasicHelpers

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}

theorem envGet_zero {Γ : List (Ty S)} {t : Ty S} (x : t.denote) (ρ : Env Γ) :
    (Env.cons x ρ).get .zero = x := rfl
theorem envGet_succ {Γ : List (Ty S)} {t u : Ty S} (x : u.denote) (ρ : Env Γ) (v : Var Γ t) :
    (Env.cons x ρ).get (.succ v) = ρ.get v := rfl
theorem envHd_cons {Γ : List (Ty S)} {t : Ty S} (x : t.denote) (ρ : Env Γ) :
    envHd (Env.cons x ρ) = x := rfl
theorem envTl_cons {Γ : List (Ty S)} {t : Ty S} (x : t.denote) (ρ : Env Γ) :
    envTl (Env.cons x ρ) = ρ := rfl
theorem envGet_zero_eq_hd {a : Ty S} {Γ : List (Ty S)} (ρ : Env (a :: Γ)) :
    ρ.get .zero = envHd ρ := by cases ρ; rfl
theorem envGet_succ_eq_tl {a u : Ty S} {Γ : List (Ty S)} (ρ : Env (a :: Γ)) (v : Var Γ u) :
    ρ.get (.succ v) = (envTl ρ).get v := by cases ρ; rfl
theorem expr_eval_ite {Γ : List (Ty S)} {t : Ty S} (c : Expr O Γ .bool) (a b : Expr O Γ t)
    (ρ : Env Γ) : (Expr.ite c a b).eval ρ = if c.eval ρ then a.eval ρ else b.eval ρ := rfl
theorem expr_eval_letE {Γ : List (Ty S)} {a b : Ty S} (e : Expr O Γ a) (body : Expr O (a :: Γ) b)
    (ρ : Env Γ) : (Expr.letE e body).eval ρ = body.eval (.cons (e.eval ρ) ρ) := rfl

theorem sub_succ_lt_self {q k : ℕ} (hk : k < q) : q - (k + 1) < q := by omega
theorem sub_succ_add_one_eq_sub {q k : ℕ} (hk : k < q) : q - (k + 1) + 1 = q - k := by omega

theorem ptLen_of_hPtF {Pt : Type} [BitCodec Pt]
    (hPtF : ∃ k ≤ 512, ∀ p : Pt, (BitCodec.encode p).length = k) :
    ∀ p : Pt, (BitCodec.encode p).length ≤ 512 := by
  obtain ⟨k0, hk0, hEq⟩ := hPtF; exact fun p => (hEq p).trans_le hk0

theorem IdFig8TightExtra.ite {ℓ w n q : ℕ} {Pt : Type} [BitCodec Pt] [Inhabited Pt]
    [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW} [BitCodec W.Domain] {hWin : RAMWordWindow w}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hI : WireBij W I}
    {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w (pos_of_ramWordWindow hWin)))}
    {qPredIn : (Fig8G Pt ℓ).Domain → Prop} {n_out : ℕ} {qPredOut : W.Domain → Prop}
    (P : Prop) [Decidable P]
    {R₁ R₂ : CostedReduction (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I)
      (Fig8G Pt ℓ) (fig8SmCodec ℓ Pt) .unit .unit .bool .bool}
    (hPos : P → IdFig8TightExtra (n := n) (q := q) hWin C K Dh encPt encT decT lam hI Ans qPredIn
      n_out qPredOut R₁)
    (hNeg : ¬ P → IdFig8TightExtra (n := n) (q := q) hWin C K Dh encPt encT decT lam hI Ans
      qPredIn n_out qPredOut R₂) :
    IdFig8TightExtra (n := n) (q := q) hWin C K Dh encPt encT decT lam hI Ans qPredIn n_out
      qPredOut (if P then R₁ else R₂) := by
  split_ifs with hP; exacts [hPos hP, hNeg hP]

theorem guardQ_of_false {ι' : Type} {T' : OracleSpec ι'} {Emb : TEmbed T T'} {tbl : OpQTbl O T'}
    {stbl : SampQTbl I T'} {Γ : List (Ty S)} {t : Ty S}
    (e : Expr O Γ t) (m : Comp O (withOpQ I Emb tbl stbl) Γ t)
    (hf : qFree tbl e = false) : guardQ tbl e m = m := by
  unfold guardQ; rw [hf]; rfl

theorem mem_gsupp_pure_self (A : AnsPred I) {α : Type} (a : α) :
    a ∈ gsupp I A (pure a : OracleComp (unifSpec + wireSpec I) α) := by simp [gsupp]

theorem wireQDom_foldML {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {α β : Type} (f : α → β → OracleComp (unifSpec + wireSpec I) β) :
    ∀ (xs : List α) (b : β),
      (∀ x ∈ xs, ∀ acc, WireQDom I A Q (f x acc)) → WireQDom I A Q (foldML f b xs)
  | [], _, _ => trivial
  | x :: xs, b, h => (wireQDom_bind_iff I (f x b) _).2
      ⟨h x List.mem_cons_self b,
        fun acc _ => wireQDom_foldML f xs acc fun y hy => h y (List.mem_cons_of_mem _ hy)⟩

theorem wireQDom_bind_pure_right {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {α β : Type} (oa : OracleComp (unifSpec + wireSpec I) α) (f : α → β) :
    WireQDom I A Q (oa >>= fun a => pure (f a)) ↔ WireQDom I A Q oa := by
  rw [wireQDom_bind_iff]; exact ⟨fun h => h.1, fun h => ⟨h, fun _ _ => wireQDom_pure _ _⟩⟩

/-- Structural tag-containment predicate on `Comp` (identical to `QueriesIn`). -/
@[expose] def compTagsIn (U : I.Tag → Prop) : ∀ {Γ : List (Ty S)} {t : Ty S}, Comp O I Γ t → Prop
  | _, _, .ret _ | _, _, .sample _ _ => True
  | _, _, .query g _ => U g
  | _, _, .bind c k | _, _, .ite _ c k | _, _, .caseOpt _ c k | _, _, .caseSum _ c k =>
      compTagsIn U c ∧ compTagsIn U k
  | _, _, .iter _ _ b | _, _, .findM _ _ b | _, _, .anyM _ _ b | _, _, .mapM _ _ b
  | _, _, .consumeFirstM _ _ b _ | _, _, .foldM _ _ _ b => compTagsIn U b

theorem compTagsIn_mono {U₁ U₂ : I.Tag → Prop} (h : ∀ g, U₁ g → U₂ g) :
    ∀ {Γ : List (Ty S)} {t : Ty S} {c : Comp O I Γ t}, compTagsIn U₁ c → compTagsIn U₂ c := by
  intro Γ t c hc; induction c <;> simp_all [compTagsIn]

theorem compTagsIn_renameM (U : I.Tag → Prop) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      compTagsIn U (c.renameM ξ) ↔ compTagsIn U c := by
  intro Γ Δ t ξ c; induction c generalizing Δ <;> simp_all [Comp.renameM, compTagsIn]

theorem wireQDom_of_compTagsIn {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {U : I.Tag → Prop} (hUQ : ∀ g, U g → ∀ x, Q g x) {Γ : List (Ty S)} {t : Ty S}
    (c : Comp O I Γ t) (hc : compTagsIn U c) (ρ : Env Γ) : WireQDom I A Q (wireEval c ρ) :=
  wireQDom_mono I (fun g x h => hUQ g h x) (wireQDom_of_queriesIn I c ρ (by
    clear ρ; revert hc
    induction c with
    | ret _ | sample _ _ => intro _; trivial
    | query _ _ => exact id
    | bind _ _ i1 i2 | ite _ _ _ i1 i2 | caseOpt _ _ _ i1 i2 | caseSum _ _ _ i1 i2 =>
        exact fun h => ⟨i1 h.1, i2 h.2⟩
    | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
    | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih))

theorem compTagsIn_inlOpsC {O₁ O₂ : Ops S} (U : I.Tag → Prop) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O₁ I Γ t),
      compTagsIn U (inlOpsC (O₂ := O₂) c) ↔ compTagsIn U c := by
  intro Γ t c; induction c <;> simp_all [inlOpsC, compTagsIn]

theorem compTagsIn_compilePureAuxComp {S₁ S₂ : Sig} {O₁ : Ops S₁} {O₂ : Ops S₂}
    {I₁ : Iface S₁ T} {I₂ : Iface S₂ T} {auxT : Ty S₂}
    (M : PureAuxBundle S₁ S₂ O₁ O₂ I₁ I₂ auxT) {U₁ : I₁.Tag → Prop} {U₂ : I₂.Tag → Prop}
    (hSamp : ∀ s, compTagsIn U₂ (M.sampMacro s))
    (hQuery : ∀ g, U₁ g → compTagsIn U₂ (M.queryMacro g)) :
    ∀ {Γ : List (Ty S₁)} {t : Ty S₁} {c : Comp O₁ I₁ Γ t},
      compTagsIn U₁ c → compTagsIn U₂ (compilePureAuxComp M c) := by
  intro Γ t c hc
  induction c with
  | ret _ => trivial
  | sample s _ => exact ⟨trivial, (compTagsIn_renameM U₂ _ (M.sampMacro s)).2 (hSamp s)⟩
  | query g _ => exact ⟨trivial, (compTagsIn_renameM U₂ _ (M.queryMacro g)).2 (hQuery g hc)⟩
  | bind _ _ i1 i2 | ite _ _ _ i1 i2 | caseOpt _ _ _ i1 i2 | caseSum _ _ _ i1 i2 =>
      exact ⟨i1 hc.1, i2 hc.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih hc

@[expose] def liftNoChalPred {ι' : Type} {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T') : (withOpQ I Emb tbl stbl).Tag → Prop
  | .inr (.inr _) => False
  | _ => True

@[expose] def liftChalPred {ι' : Type} {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T') (U : I.Tag → Prop) :
    (withOpQ I Emb tbl stbl).Tag → Prop
  | .inr (.inr g₀) => U g₀
  | _ => True

theorem liftNoChal_imp {ι' : Type} {T' : OracleSpec ι'} {Emb : TEmbed T T'} {tbl : OpQTbl O T'}
    {stbl : SampQTbl I T'} {U : I.Tag → Prop} (qg : (withOpQ I Emb tbl stbl).Tag)
    (h : liftNoChalPred I Emb tbl stbl qg) : liftChalPred I Emb tbl stbl U qg := by
  rcases qg with _ | (_ | _) <;> first | exact trivial | exact False.elim h

theorem compTagsIn_liftE {ι' : Type} {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T') :
    ∀ {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t),
      compTagsIn (liftNoChalPred I Emb tbl stbl) (liftE I Emb tbl stbl e) := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => trivial
  | op _ _ ih =>
      dsimp only [liftE]; split_ifs
      · exact ⟨ih, trivial, trivial⟩
      · unfold guardQ; split_ifs <;> simp [compTagsIn, ih]
  | _ =>
      dsimp only [liftE, guardQ]
      split_ifs <;> simp [compTagsIn, Comp.wk1, Comp.wk2, compTagsIn_renameM, *]

theorem compTagsIn_liftC {ι' : Type} {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T') {U : I.Tag → Prop} :
    ∀ {Γ : List (Ty S)} {t : Ty S} {c : Comp O I Γ t},
      compTagsIn U c → compTagsIn (liftChalPred I Emb tbl stbl U) (liftC I Emb tbl stbl c) := by
  intro Γ t c hc
  have hE : ∀ {Γ' t'} (e : Expr O Γ' t'),
      compTagsIn (liftChalPred I Emb tbl stbl U) (liftE I Emb tbl stbl e) := fun e =>
    compTagsIn_mono liftNoChal_imp (compTagsIn_liftE I Emb tbl stbl e)
  induction c with
  | ret e => exact hE e
  | bind _ _ ihc ihk => exact ⟨ihc hc.1, ihk hc.2⟩
  | sample s e =>
      dsimp only [liftC]
      by_cases hs : (stbl s).isSome = true
      · simp only [hs, ↓reduceDIte]; by_cases hq : qFree tbl e = true
        · simp only [hq, ↓reduceIte, compTagsIn, liftChalPred]
        · simp only [Bool.eq_false_iff.mpr hq, Bool.false_eq_true, ↓reduceIte, compTagsIn, liftChalPred, hE, and_self]
      · simp only [Bool.eq_false_iff.mpr hs, Bool.false_eq_true, ↓reduceDIte]; by_cases hq : qFree tbl e = true
        · simp only [hq, ↓reduceIte, compTagsIn]
        · simp only [Bool.eq_false_iff.mpr hq, Bool.false_eq_true, ↓reduceIte, compTagsIn, hE, and_true]
  | query g e =>
      dsimp only [liftC, guardQ]; by_cases hq : qFree tbl e = true
      · simp only [hq, ↓reduceIte, compTagsIn, liftChalPred]; exact hc
      · simp only [Bool.eq_false_iff.mpr hq, Bool.false_eq_true, ↓reduceIte, compTagsIn, liftChalPred]; exact ⟨hE _, hc⟩
  | ite _ _ _ ihc ihd | caseOpt _ _ _ ihc ihd | caseSum _ _ _ ihc ihd =>
      dsimp only [liftC]; split_ifs <;>
        simp [compTagsIn, Comp.wk1, compTagsIn_renameM, hE, ihc hc.1, ihd hc.2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      dsimp only [liftC]; split_ifs <;>
        simp [compTagsIn, Comp.wk1, compTagsIn_renameM, hE, ih hc]

theorem compTagsIn_reSampC (f : SampFn I) (U : I.Tag → Prop) :
    ∀ {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t),
      compTagsIn (I := reSampI I f) U (reSampC f c) ↔ compTagsIn (I := I) U c := by
  intro Γ t c; induction c <;> simp_all [reSampC, compTagsIn]

theorem reSampC_renameM (f : SampFn I) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      reSampC f (c.renameM ξ) = (reSampC f c).renameM ξ := by
  intro Γ Δ t ξ c; induction c generalizing Δ <;> simp only [Comp.renameM, reSampC, *] <;> rfl

theorem noSamp_renameM (p : I.smp.Samp → Bool) :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O I Γ t),
      noSamp p (c.renameM ξ) = noSamp p c := by
  intro Γ Δ t ξ c; induction c generalizing Δ <;> simp only [Comp.renameM, noSamp, *]

theorem qFree_renameM {ι' : Type} {T' : OracleSpec ι'} (tbl : OpQTbl O T') :
    ∀ {Γ Δ : List (Ty S)} {t : Ty S} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (e : Expr O Γ t),
      qFree tbl (e.renameM ξ) = qFree tbl e := by
  intro Γ Δ t ξ e; induction e generalizing Δ <;> simp only [Expr.renameM, qFree, *]

end BasicHelpers

section AtomicHelpers

variable {ℓ : ℕ} {Pt : Type} [SampleableType Pt]
  {O : Ops (atomicSig ℓ Pt)} {ι : Type} {T : OracleSpec ι} {J : Iface (atomicSig ℓ Pt) T}

theorem compTagsIn_dropSamplePtC (U : J.Tag → Prop) :
    ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (d : Comp O (withAtomicSmp J) Γ t) (hd : noSamp isSamplePt d = true),
      compTagsIn (I := withBaseSmp J) U (dropSamplePtC (J := J) d hd) ↔
        compTagsIn (I := withAtomicSmp J) U d := by
  intro Γ t d hd
  induction d with
  | ret _ | query _ _ => exact Iff.rfl
  | sample s _ => rcases s with _ | _ | (_ | _ | _ | _) <;> first | exact Iff.rfl | exact nomatch hd
  | bind _ _ i1 i2 | ite _ _ _ i1 i2 | caseOpt _ _ _ i1 i2 | caseSum _ _ _ i1 i2 =>
      exact and_congr (i1 (Bool.and_eq_true_iff.1 hd).1) (i2 (Bool.and_eq_true_iff.1 hd).2)
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih => exact ih hd

theorem dropSamplePtC_renameM :
    ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
      (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O (withAtomicSmp J) Γ t)
      (h : noSamp isSamplePt c = true) (h' : noSamp isSamplePt (c.renameM ξ) = true),
      dropSamplePtC (c.renameM ξ) h' = (dropSamplePtC c h).renameM ξ := by
  intro Γ Δ t ξ c h h'
  induction c generalizing Δ with
  | ret _ | query _ _ => rfl
  | sample s _ => rcases s with _ | _ | (_ | _ | _ | _) <;> first | rfl | exact nomatch h
  | bind _ _ i1 i2 | ite _ _ _ i1 i2 | caseOpt _ _ _ i1 i2 | caseSum _ _ _ i1 i2 =>
      dsimp only [Comp.renameM, dropSamplePtC]
      rw [i1 _ (Bool.and_eq_true_iff.1 h).1 (Bool.and_eq_true_iff.1 h').1,
          i2 _ (Bool.and_eq_true_iff.1 h).2 (Bool.and_eq_true_iff.1 h').2]
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih
  | consumeFirstM _ _ _ _ ih | foldM _ _ _ _ ih =>
      dsimp only [Comp.renameM, dropSamplePtC]; rw [ih _ h h']

theorem reDrop_congr (f : SampFn (withBaseSmp J))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c₁ c₂ : Comp O (withAtomicSmp J) Γ t} (hc : c₁ = c₂)
    (h₁ : noSamp isSamplePt c₁ = true) (h₂ : noSamp isSamplePt c₂ = true) :
    reSampC f (dropSamplePtC c₁ h₁) = reSampC f (dropSamplePtC c₂ h₂) := by subst hc; rfl

theorem reDrop_renameM (f : SampFn (withBaseSmp J))
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp O (withAtomicSmp J) Γ t)
    (h : noSamp isSamplePt c = true) (h' : noSamp isSamplePt (c.renameM ξ) = true) :
    reSampC f (dropSamplePtC (c.renameM ξ) h') = (reSampC f (dropSamplePtC c h)).renameM ξ := by
  rw [dropSamplePtC_renameM ξ c h h', reSampC_renameM f ξ (dropSamplePtC c h)]

abbrev toSessOpsC [DecidableEq Pt] [Zero Pt] {ιW : Type} {W : OracleSpec ιW}
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
    (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
    (I : Iface (atomicSig ℓ Pt) (unifSpec + W))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp I) Γ t) :
    Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) (withAtomicSmp I) Γ t :=
  inlOpsC (O₂ := ReductionDsl.atomicSpqrKemOps ℓ Pt C K)
    (inlOpsC (O₂ := Ops.sum (ReductionDsl.atomicPtDecOps ℓ decT)
      (ReductionDsl.atomicCurveCheckOps ℓ decT encT)) c)

end AtomicHelpers

/-! ## §2. `GPost` / `GPostRe` Combinators -/

/-- Pure support postcondition (zero `exprFitsW` / `EnvFitsW` / `dynX` obligations). -/
@[expose] def GPost {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    (J : Iface S T) (A : AnsPred J) {Γ : List (Ty S)} {t : Ty S}
    (P : Env Γ → Prop) (cm : Comp O J Γ t) (Post : Env Γ → t.denote → Prop) : Prop :=
  ∀ ρ, P ρ → ∀ y ∈ gsupp J A (wireEval cm ρ), Post ρ y

abbrev GPostFlip {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
    {ιW : Type} {W : OracleSpec ιW}
    {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (cm : Comp (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam)
      (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
        (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) Γ t)
    (A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
      (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)))
    (P : Env Γ → Prop) (Post : Env Γ → t.denote → Prop) : Prop :=
  GPost (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)) A P cm Post

scoped macro "GPostRe " a:term:arg p:term:arg cm:term:arg post:term:arg : term =>
  `(GPostFlip $cm $a $p $post)

section GPostCore

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {J : Iface S T} {A : AnsPred J}

theorem GPost.trivial {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop} {cm : Comp O J Γ t} :
    GPost J A P cm (fun _ _ => True) := fun _ _ _ _ => True.intro

theorem GPost.conseq {Γ : List (Ty S)} {t : Ty S} {P₁ P₂ : Env Γ → Prop} {cm : Comp O J Γ t}
    {Post₁ Post₂ : Env Γ → t.denote → Prop} (h : GPost J A P₁ cm Post₁)
    (hP : ∀ ρ, P₂ ρ → P₁ ρ) (hPost : ∀ ρ y, P₂ ρ → Post₁ ρ y → Post₂ ρ y) :
    GPost J A P₂ cm Post₂ := fun ρ hp y hy => hPost ρ y hp (h ρ (hP ρ hp) y hy)

private theorem GPost.conseqP {Γ : List (Ty S)} {t : Ty S} {P₁ P₂ : Env Γ → Prop}
    {cm : Comp O J Γ t} {Post : Env Γ → t.denote → Prop} (h : GPost J A P₁ cm Post)
    (hP : ∀ ρ, P₂ ρ → P₁ ρ) : GPost J A P₂ cm Post := h.conseq hP fun _ _ _ h => h

theorem GPost.mapPost {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop} {cm : Comp O J Γ t}
    {Post₁ Post₂ : Env Γ → t.denote → Prop} (h : GPost J A P cm Post₁)
    (hPost : ∀ ρ y, P ρ → Post₁ ρ y → Post₂ ρ y) : GPost J A P cm Post₂ :=
  h.conseq (fun _ hp => hp) hPost

theorem GPost.run {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop} {cm : Comp O J Γ t}
    {Post : Env Γ → t.denote → Prop} (h : GPost J A P cm Post) (ρ : Env Γ) (hp : P ρ)
    {y : t.denote} (hy : y ∈ gsupp J A (wireEval cm ρ)) : Post ρ y := h ρ hp y hy

theorem GPost.ret {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop} {e : Expr O Γ t}
    {Post : Env Γ → t.denote → Prop} (h : ∀ ρ, P ρ → Post ρ (e.eval ρ)) :
    GPost J A P (.ret e) Post := fun ρ hp _ hy => by cases mem_gsupp_pure hy; exact h ρ hp

theorem GPost.bind {Γ : List (Ty S)} {a b : Ty S} {P : Env Γ → Prop}
    {c : Comp O J Γ a} {k : Comp O J (a :: Γ) b}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
    (hc : GPost J A P c Qa)
    (hk : GPost J A (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) k
      (fun ρ' y => Qb (envTl ρ') y)) : GPost J A P (.bind c k) Qb := fun ρ hp y hy => by
  obtain ⟨x, hx, hyk⟩ := mem_gsupp_bind hy; exact hk (.cons x ρ) ⟨hp, hc ρ hp x hx⟩ y hyk

theorem GPost.ite {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop}
    {b : Expr O Γ .bool} {c d : Comp O J Γ t} {Post : Env Γ → t.denote → Prop}
    (hc : GPost J A (fun ρ => P ρ ∧ b.eval ρ = true) c Post)
    (hd : GPost J A (fun ρ => P ρ ∧ b.eval ρ = false) d Post) :
    GPost J A P (.ite b c d) Post := fun ρ hp y hy => by
  dsimp only [wireEval] at hy; cases hb : b.eval ρ <;> rw [hb] at hy
  exacts [hd ρ ⟨hp, hb⟩ y hy, hc ρ ⟨hp, hb⟩ y hy]

theorem GPost.caseOpt {Γ : List (Ty S)} {a t : Ty S} {P : Env Γ → Prop}
    {e : Expr O Γ (.opt a)} {n : Comp O J Γ t} {s : Comp O J (a :: Γ) t}
    {Qa : Env Γ → a.denote → Prop} {Post : Env Γ → t.denote → Prop}
    (he : ∀ ρ x, P ρ → e.eval ρ = some x → Qa ρ x)
    (hn : GPost J A (fun ρ => P ρ ∧ e.eval ρ = none) n Post)
    (hs : GPost J A (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) s
      (fun ρ' y => Post (envTl ρ') y)) : GPost J A P (.caseOpt e n s) Post := fun ρ hp y hy => by
  dsimp only [wireEval] at hy; cases hx : e.eval ρ with
  | none => rw [hx] at hy; exact hn ρ ⟨hp, hx⟩ y hy
  | some x => rw [hx] at hy; exact hs (.cons x ρ) ⟨hp, he ρ x hp hx⟩ y hy

theorem GPost.caseSum {Γ : List (Ty S)} {a b t : Ty S} {P : Env Γ → Prop}
    {e : Expr O Γ (.sum a b)} {l : Comp O J (a :: Γ) t} {r : Comp O J (b :: Γ) t}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
    {Post : Env Γ → t.denote → Prop}
    (hInl : ∀ ρ x, P ρ → e.eval ρ = .inl x → Qa ρ x)
    (hInr : ∀ ρ y, P ρ → e.eval ρ = .inr y → Qb ρ y)
    (hl : GPost J A (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) l
      (fun ρ' z => Post (envTl ρ') z))
    (hr : GPost J A (fun ρ' => P (envTl ρ') ∧ Qb (envTl ρ') (envHd ρ')) r
      (fun ρ' z => Post (envTl ρ') z)) : GPost J A P (.caseSum e l r) Post := fun ρ hp z hz => by
  dsimp only [wireEval] at hz; cases hx : e.eval ρ with
  | inl x => rw [hx] at hz; exact hl (.cons x ρ) ⟨hp, hInl ρ x hp hx⟩ z hz
  | inr y => rw [hx] at hz; exact hr (.cons y ρ) ⟨hp, hInr ρ y hp hx⟩ z hz

theorem GPost.query {Γ : List (Ty S)} {P : Env Γ → Prop} (g : J.Tag) (e : Expr O Γ (J.dom g))
    {Post : Env Γ → (J.cod g).denote → Prop}
    (ha : ∀ ρ y, P ρ → A g (e.eval ρ) y → Post ρ y) : GPost J A P (.query g e) Post :=
  fun ρ hp y hy => ha ρ y hp (gsupp_query_inr_subset A g (e.eval ρ) hy)

theorem GPost.renameM {Γ Δ : List (Ty S)} {t : Ty S}
    {P : Env Γ → Prop} {P' : Env Δ → Prop} {c : Comp O J Γ t}
    {Post : Env Γ → t.denote → Prop} {Post' : Env Δ → t.denote → Prop}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (pull : Env Δ → Env Γ)
    (hpull : ∀ (ρ' : Env Δ) ⦃u⦄ (v : Var Γ u), ρ'.get (ξ v) = (pull ρ').get v)
    (hc : GPost J A P c Post) (hP : ∀ ρ', P' ρ' → P (pull ρ'))
    (hPost : ∀ ρ' y, P' ρ' → Post (pull ρ') y → Post' ρ' y) :
    GPost J A P' (c.renameM ξ) Post' := fun ρ' hp' y hy => by
  rw [wireEval_renameM c ξ (pull ρ') ρ' (hpull ρ')] at hy
  exact hPost ρ' y hp' (hc (pull ρ') (hP ρ' hp') y hy)

private theorem GPost.wk1 {Γ : List (Ty S)} {a t : Ty S} {P : Env Γ → Prop} {c : Comp O J Γ t}
    {Post : Env Γ → t.denote → Prop} (hc : GPost J A P c Post) :
    GPost J A (fun ρ' : Env (a :: Γ) => P (envTl ρ'))
      (c.renameM (fun ⦃_⦄ v => .succ v)) (fun ρ' y => Post (envTl ρ') y) :=
  GPost.renameM _ envTl (fun ρ' _ _ => by cases ρ'; rfl) hc (fun _ h => h) (fun _ _ _ h => h)

private theorem GPost.liftWk1 {Γ : List (Ty S)} {a b t : Ty S} {P : Env (a :: Γ) → Prop}
    {c : Comp O J (a :: Γ) t} {Post : Env (a :: Γ) → t.denote → Prop} (hc : GPost J A P c Post) :
    GPost J A (fun ρ' : Env (a :: b :: Γ) => P (.cons (envHd ρ') (envTl (envTl ρ'))))
      (c.renameM (liftRen (fun ⦃_⦄ v => .succ v)))
      (fun ρ' y => Post (.cons (envHd ρ') (envTl (envTl ρ'))) y) :=
  GPost.renameM _ (fun ρ' => .cons (envHd ρ') (envTl (envTl ρ')))
    (fun ρ' _ v => by rcases ρ' with _ | ⟨_, _ | ⟨_, _⟩⟩; cases v <;> rfl)
    hc (fun _ h => h) (fun _ _ _ h => h)

private theorem GPost.foldML_step {α β : Type}
    (f : α → β → OracleComp (unifSpec + wireSpec J) β) (Inv : ℕ → β → Prop) :
    ∀ (xs : List α) (j : ℕ) (acc : β), Inv j acc →
      (∀ (k : ℕ) (x : α) (a : β), k < j + xs.length → Inv k a →
        ∀ a' ∈ gsupp J A (f x a), Inv (k + 1) a') →
      ∀ y ∈ gsupp J A (foldML f acc xs), Inv (j + xs.length) y
  | [], _, _, hacc, _, _, hy => by cases mem_gsupp_pure hy; simpa using hacc
  | x :: xs, j, acc, hacc, hstep, y, hy => by
      obtain ⟨acc', h1, h2⟩ := mem_gsupp_bind hy
      have hacc' := hstep j x acc (Nat.lt_add_of_pos_right (Nat.succ_pos _)) hacc acc' h1
      have hrec := GPost.foldML_step f Inv xs (j + 1) acc' hacc'
        (fun k z a hk => hstep k z a (by simp [List.length_cons] at hk ⊢; omega)) y h2
      simpa [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using hrec

end GPostCore


section GsuppBasic
variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
  {I : Iface S T} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}

theorem GsuppQDom.mk_local {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop} {c : Comp O I Γ t}
    {Post : Env Γ → t.denote → Prop}
    (h : ∀ ρ, P ρ → WireQDom I A Q (wireEval c ρ) ∧ ∀ y ∈ gsupp I A (wireEval c ρ), Post ρ y) :
    GsuppQDom A Q P c Post := h

theorem GsuppQDom.run {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop} {cm : Comp O I Γ t}
    {Post : Env Γ → t.denote → Prop} (h : GsuppQDom A Q P cm Post) (ρ : Env Γ) (hp : P ρ) :
    WireQDom I A Q (wireEval cm ρ) ∧ ∀ y ∈ gsupp I A (wireEval cm ρ), Post ρ y := h ρ hp

private theorem GsuppQDom.conseqP {Γ : List (Ty S)} {t : Ty S} {P₁ P₂ : Env Γ → Prop}
    {cm : Comp O I Γ t} {Post : Env Γ → t.denote → Prop} (h : GsuppQDom A Q P₁ cm Post)
    (hP : ∀ ρ, P₂ ρ → P₁ ρ) : GsuppQDom A Q P₂ cm Post :=
  h.conseq hP (fun _ _ h => h) (fun _ _ _ h => h)

theorem GsuppQDom.of_false {Γ : List (Ty S)} {t : Ty S} {P : Env Γ → Prop} {cm : Comp O I Γ t}
    {Post : Env Γ → t.denote → Prop} (hFalse : ∀ ρ, P ρ → False) : GsuppQDom A Q P cm Post :=
  fun ρ hp => False.elim (hFalse ρ hp)

theorem mem_of_gsupp_findML {α : Type} (p : α → OracleComp (unifSpec + wireSpec I) Bool) :
    ∀ (xs : List α) {o : Option α}, o ∈ gsupp I A (findML p xs) → ∀ r, o = some r → r ∈ xs
  | [], _, ho, _, hr => by rw [mem_gsupp_pure ho] at hr; cases hr
  | x :: xs, o, ho, r, hr => by
      obtain ⟨b, _, hb⟩ := mem_gsupp_bind ho
      cases b with
      | false => exact List.mem_cons_of_mem x (mem_of_gsupp_findML p xs hb r hr)
      | true =>
          have hsome := mem_gsupp_pure hb; rw [hr] at hsome
          injection hsome with hrx; exact hrx ▸ List.mem_cons_self
end GsuppBasic

section LiftReAll

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {ιW : Type} {W : OracleSpec ιW}
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
  {I : Iface (atomicSig ℓ Pt) (unifSpec + W)} {hw0 : 0 < w}

local notation "SigA" => atomicSig ℓ Pt
local notation "FOps" => atomicFig8Ops ℓ Pt C Dh encPt encT lam
local notation "SOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "Tbl" => sessTblL ℓ Pt W C K Dh encPt encT decT lam
local notation "ReI" =>
  reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
    (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
local notation "LRc" => liftReC C K Dh encPt encT decT lam I hw0
local notation "LRe" => liftReE C K Dh encPt encT decT lam I hw0
local notation "LRx" => liftReX C K Dh encPt encT decT lam
local notation "LQF" => LiftQFree (W := W) C K Dh encPt encT decT lam
local notation "EmbM" => TEmbed.mid (sessPrimSpec ℓ Pt) W
local notation "WI" => withAtomicSmp I
local notation "LRret" => liftReC_ret_of_qFree C K Dh encPt encT decT lam I hw0
local notation "LRxEv" => liftReX_eval C K Dh encPt encT decT lam

theorem compTagsIn_liftReC {U : I.Tag → Prop} {Γ : List (Ty SigA)} {t : Ty SigA}
    {c : Comp FOps WI Γ t} (hc : compTagsIn (I := WI) U c) :
    compTagsIn (I := ReI) (liftChalPred WI EmbM Tbl (ptStbl ℓ Pt W I) U) (LRc c) := by
  unfold liftReC
  exact (compTagsIn_reSampC _ _ _).2 ((compTagsIn_dropSamplePtC _ _ _).2
    (compTagsIn_liftC _ _ _ _ ((compTagsIn_inlOpsC (I := WI) U _).2
      ((compTagsIn_inlOpsC (I := WI) U c).2 hc))))

theorem wireQDom_liftReE [BitCodec W.Domain] (hI : WireBij W I)
    (Ans : AnsPred ReI) (n_out : ℕ) (qPredOut : W.Domain → Prop)
    {Γ : List (Ty SigA)} {t : Ty SigA} (e : Expr FOps Γ t) (ρ : Env Γ) :
    WireQDom ReI Ans (sessChalQDomWhere hI n_out qPredOut) (wireEval (LRe e) ρ) := by
  refine wireQDom_of_compTagsIn ?_ (LRe e)
    (compTagsIn_liftReC (U := fun _ => False) (c := .ret e) trivial) ρ
  rintro (_ | (_ | _)) h _ <;> first | exact trivial | exact False.elim h

theorem liftReC_eq_reDrop {Γ : List (Ty SigA)} {t : Ty SigA}
    {c : Comp FOps WI Γ t}
    {rhs : Comp SOps (withAtomicSmp (sessPtIface ℓ Pt W C K Dh encPt encT decT lam I)) Γ t}
    (heq : liftC WI EmbM Tbl (ptStbl ℓ Pt W I) (inlOpsC (inlOpsC c)) = rhs) :
    LRc c = reSampC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
      (dropSamplePtC rhs (heq ▸ noSamplePt_liftC W I Tbl (inlOpsC (inlOpsC c)))) :=
  reDrop_congr _ heq _ _

private theorem reDrop_liftC_ren {Γ Δ : List (Ty SigA)} {t : Ty SigA}
    (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) (c : Comp FOps WI Γ t)
    (h' : noSamp isSamplePt ((liftC WI EmbM Tbl (ptStbl ℓ Pt W I)
      (inlOpsC (inlOpsC c))).renameM ξ) = true) :
    reSampC (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0)
      (dropSamplePtC _ h') = (LRc c).renameM ξ :=
  reDrop_renameM _ ξ _ (noSamplePt_liftC W I Tbl _) h'

local macro "redrop_notqC" c:term " , " e:term " , " hq:ident : tactic =>
  `(tactic| (
    have hqf : qFree Tbl (LRx $e) = false := Bool.eq_false_iff.mpr $hq
    rw [liftReC_eq_reDrop (c := $c) (by
      simp only [inlOpsC, liftC]; change (if qFree _ (LRx $e) then _ else _) = _
      simp only [hqf, Bool.false_eq_true, ↓reduceIte]; rfl)]))

local macro "redrop_notqE" e:term " , " hq:ident : tactic =>
  `(tactic| (
    have hqf : qFree Tbl (LRx $e) = false := Bool.eq_false_iff.mpr $hq
    change LRc (.ret $e) = _
    rw [liftReC_eq_reDrop (c := .ret $e) (by
      dsimp only [liftReX, inlOpsE] at hqf
      simp only [inlOpsC, inlOpsE, liftC, liftE, guardQ, hqf, Bool.false_eq_true, ↓reduceIte]; rfl)]))

private theorem liftReC_ite_notQFree {Γ : List (Ty SigA)} {t : Ty SigA}
    (b : Expr FOps Γ .bool) (c d : Comp FOps WI Γ t) (hq : ¬ LQF b) :
    LRc (.ite b c d) = .bind (LRe b) (.ite (.var .zero)
      ((LRc c).renameM (fun ⦃_⦄ v => .succ v)) ((LRc d).renameM (fun ⦃_⦄ v => .succ v))) := by
  redrop_notqC (.ite b c d), b, hq
  exact congrArg₂ Comp.bind rfl (congrArg₂ (Comp.ite (.var .zero))
    (reDrop_liftC_ren _ c _) (reDrop_liftC_ren _ d _))

private theorem liftReC_caseOpt_notQFree {Γ : List (Ty SigA)} {a t : Ty SigA}
    (e : Expr FOps Γ (.opt a)) (n : Comp FOps WI Γ t)
    (s : Comp FOps WI (a :: Γ) t) (hq : ¬ LQF e) :
    LRc (.caseOpt e n s) = .bind (LRe e) (.caseOpt (.var .zero)
      ((LRc n).renameM (fun ⦃_⦄ v => .succ v))
      ((LRc s).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) := by
  redrop_notqC (.caseOpt e n s), e, hq
  exact congrArg₂ Comp.bind rfl (congrArg₂ (Comp.caseOpt (.var .zero))
    (reDrop_liftC_ren _ n _) (reDrop_liftC_ren _ s _))

private theorem liftReC_caseSum_notQFree {Γ : List (Ty SigA)} {a b t : Ty SigA}
    (e : Expr FOps Γ (.sum a b)) (l : Comp FOps WI (a :: Γ) t)
    (r : Comp FOps WI (b :: Γ) t) (hq : ¬ LQF e) :
    LRc (.caseSum e l r) = .bind (LRe e) (.caseSum (.var .zero)
      ((LRc l).renameM (liftRen (fun ⦃_⦄ v => .succ v)))
      ((LRc r).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) := by
  redrop_notqC (.caseSum e l r), e, hq
  exact congrArg₂ Comp.bind rfl (congrArg₂ (Comp.caseSum (.var .zero))
    (reDrop_liftC_ren _ l _) (reDrop_liftC_ren _ r _))

private theorem liftReE_letE_notQFree {Γ : List (Ty SigA)} {a b : Ty SigA}
    (e : Expr FOps Γ a) (body : Expr FOps (a :: Γ) b) (hq : ¬ LQF (.letE e body)) :
    LRe (.letE e body) = .bind (LRe e) (LRe body) := by
  redrop_notqE (.letE e body), hq; rfl

private theorem liftReE_ite_notQFree {Γ : List (Ty SigA)} {t : Ty SigA}
    (c : Expr FOps Γ .bool) (a b : Expr FOps Γ t) (hq : ¬ LQF (.ite c a b)) :
    LRe (.ite c a b) = .bind (LRe c) (.ite (.var .zero)
      ((LRe a).renameM (fun ⦃_⦄ v => .succ v)) ((LRe b).renameM (fun ⦃_⦄ v => .succ v))) := by
  redrop_notqE (.ite c a b), hq
  exact congrArg₂ Comp.bind rfl (congrArg₂ (Comp.ite (.var .zero))
    (reDrop_liftC_ren _ (.ret a) _) (reDrop_liftC_ren _ (.ret b) _))

private theorem liftReE_caseOpt_notQFree {Γ : List (Ty SigA)} {a t : Ty SigA}
    (e : Expr FOps Γ (.opt a)) (n : Expr FOps Γ t) (s : Expr FOps (a :: Γ) t)
    (hq : ¬ LQF (.caseOpt e n s)) :
    LRe (.caseOpt e n s) = .bind (LRe e) (.caseOpt (.var .zero)
      ((LRe n).renameM (fun ⦃_⦄ v => .succ v))
      ((LRe s).renameM (liftRen (fun ⦃_⦄ v => .succ v)))) := by
  redrop_notqE (.caseOpt e n s), hq
  exact congrArg₂ Comp.bind rfl (congrArg₂ (Comp.caseOpt (.var .zero))
    (reDrop_liftC_ren _ (.ret n) _) (reDrop_liftC_ren _ (.ret s) _))

private theorem liftReE_pair_notQFree {Γ : List (Ty SigA)} {ta tb : Ty SigA}
    (a : Expr FOps Γ ta) (b : Expr FOps Γ tb) (hq : ¬ LQF (.pair a b)) :
    LRe (.pair a b) = .bind (LRe a) (.bind ((LRe b).renameM (fun ⦃_⦄ v => .succ v))
      (.ret (.pair (.var (.succ .zero)) (.var .zero)))) := by
  redrop_notqE (.pair a b), hq
  exact congrArg₂ Comp.bind rfl (congrArg₂ Comp.bind (reDrop_liftC_ren _ (.ret b) _) rfl)

private theorem liftReE_findB_notQFree {Γ : List (Ty SigA)} {a : Ty SigA}
    (L : ℕ) (l : Expr FOps Γ (.list a)) (p : Expr FOps (a :: Γ) .bool)
    (hq : ¬ LQF (.findB L l p)) :
    LRe (.findB L l p) = .bind (LRe l) (.findM L (.var .zero)
      ((LRe p).renameM (liftRen (fun ⦃_⦄ u => .succ u)))) := by
  redrop_notqE (.findB L l p), hq
  exact congrArg₂ Comp.bind rfl (congrArg (Comp.findM L (.var .zero)) (reDrop_liftC_ren _ (.ret p) _))

private theorem liftReE_foldrB_notQFree {Γ : List (Ty SigA)} {a u : Ty SigA} (Kc : ℕ)
    (l : Expr FOps Γ (.list a)) (z : Expr FOps Γ u) (f : Expr FOps (a :: u :: Γ) u)
    (hq : ¬ LQF (.foldrB Kc l z f)) :
    LRe (.foldrB Kc l z f) = .bind (LRe l)
      (.bind (.foldM Kc (.var .zero) .nil (.ret (.cons (.var .zero) (.var (.succ .zero)))))
        (.bind ((LRe z).renameM (fun ⦃_⦄ v => .succ (.succ v)))
          (.foldM Kc (.var (.succ .zero)) (.var .zero)
            ((LRe f).renameM (liftRen (liftRen (fun ⦃_⦄ v => .succ (.succ (.succ v))))))))) := by
  redrop_notqE (.foldrB Kc l z f), hq
  exact congrArg₂ Comp.bind rfl (congrArg₂ Comp.bind rfl (congrArg₂ Comp.bind
    (reDrop_liftC_ren _ (.ret z) _)
    (congrArg (Comp.foldM Kc (.var (.succ .zero)) (.var .zero)) (reDrop_liftC_ren _ (.ret f) _))))

private theorem liftReE_op_sym_eq {Γ : List (Ty SigA)} (o : AtomicSymOp)
    (a : Expr FOps Γ (AtomicSymOp.dom ℓ Pt o)) :
    LRe (Expr.op (O := FOps) (Sum.inl (Sum.inr (Sum.inr o))) a) =
      .bind (LRe a) (.bind (Comp.query (I := ReI)
        (Sum.inl ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr o)))), rfl⟩) (.var .zero))
        (.ret (((Tbl (Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr o)))))).get rfl).postE Γ))) := by
  change LRc (.ret _) = _; rw [liftReC_eq_reDrop (c := .ret _) rfl]; rfl


section GPostLiftRe

variable {A : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
  (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}

theorem GPost.liftReE_qFree {Γ : List (Ty SigA)} {t : Ty SigA}
    (e : Expr FOps Γ t) (hq : LQF e) {P : Env Γ → Prop} {Post : Env Γ → t.denote → Prop}
    (h : ∀ ρ, P ρ → Post ρ (e.eval ρ)) : GPostRe A P (LRe e) Post := by
  intro ρ hp y hy
  change y ∈ gsupp _ A (wireEval (LRc (.ret e)) ρ) at hy
  rw [LRret e hq] at hy
  dsimp only [wireEval] at hy; rw [liftReX_eval] at hy
  cases mem_gsupp_pure hy; exact h ρ hp

private theorem GPost.eval_of_liftReE_qFree {Γ : List (Ty SigA)} {t : Ty SigA}
    {P : Env Γ → Prop} {Q : Env Γ → t.denote → Prop} {e : Expr FOps Γ t}
    (he : GPostRe A P (LRe e) Q) (hq : LQF e) {ρ : Env Γ} (hp : P ρ) : Q ρ (e.eval ρ) := by
  refine he ρ hp (e.eval ρ) ?_
  change (e.eval ρ) ∈ gsupp _ A (wireEval (LRc (.ret e)) ρ)
  rw [LRret e hq]
  dsimp only [wireEval]; rw [liftReX_eval]; simp [gsupp]

theorem GPost.liftReC_ret_qFree {Γ : List (Ty SigA)} {t : Ty SigA} {e : Expr FOps Γ t}
    (hq : LQF e) {P : Env Γ → Prop} {Post : Env Γ → t.denote → Prop}
    (h : ∀ ρ, P ρ → Post ρ (e.eval ρ)) : GPostRe A P (LRc (.ret e)) Post :=
  GPost.liftReE_qFree e hq h

private theorem GPost.liftReE_unary {Γ : List (Ty SigA)} {ta tb : Ty SigA}
    {P : Env Γ → Prop} {Qa : Env Γ → ta.denote → Prop} {Post : Env Γ → tb.denote → Prop}
    {a : Expr FOps Γ ta} {b : Expr FOps Γ tb} {b0 : Expr SOps (ta :: Γ) tb}
    (ha : GPostRe A P (LRe a) Qa)
    (hqf : LQF a → LQF b ∧ ∀ ρ, P ρ → Qa ρ (a.eval ρ) → Post ρ (b.eval ρ))
    (hnq : qFree Tbl (LRx a) = false →
      liftC WI EmbM Tbl (ptStbl ℓ Pt W I) (inlOpsC (inlOpsC (.ret b))) =
      .bind (liftE WI EmbM Tbl (ptStbl ℓ Pt W I) (inlOpsE (inlOpsE a))) (.ret b0))
    (hret : ∀ ρ x, P ρ → Qa ρ x → Post ρ (b0.eval (.cons x ρ))) : GPostRe A P (LRe b) Post := by
  by_cases hq : LQF a
  · exact GPost.liftReE_qFree b (hqf hq).1 fun ρ hp => (hqf hq).2 ρ hp (ha.eval_of_liftReE_qFree hq hp)
  · change GPostRe A P (LRc (.ret b)) Post
    rw [liftReC_eq_reDrop (c := .ret b) (hnq (Bool.eq_false_iff.mpr hq))]
    exact GPost.bind ha (GPost.ret fun ρ' h => by rcases ρ' with _ | ⟨x, ρ⟩; exact hret ρ x h.1 h.2)

local macro "unary_nq" : tactic =>
  `(tactic| (
    intro hqf; dsimp only [liftReX, inlOpsE] at hqf
    simp only [inlOpsC, inlOpsE, liftC, liftE, guardQ, qFree, hqf, Bool.false_eq_true, ↓reduceIte]))

theorem GPost.liftReE_letE {Γ : List (Ty SigA)} {a b : Ty SigA}
    {P : Env Γ → Prop} {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
    {e : Expr FOps Γ a} {body : Expr FOps (a :: Γ) b}
    (he : GPostRe A P (LRe e) Qa)
    (hb : GPostRe A (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (LRe body) (fun ρ' y => Qb (envTl ρ') y)) : GPostRe A P (LRe (.letE e body)) Qb := by
  by_cases hq : LQF (.letE e body)
  · have hqeb := hq; simp only [LiftQFree, liftReX, inlOpsE, qFree, Bool.and_eq_true] at hqeb
    exact GPost.liftReE_qFree (.letE e body) hq fun ρ hp =>
      hb.eval_of_liftReE_qFree hqeb.2 (ρ := .cons (e.eval ρ) ρ) ⟨hp, he.eval_of_liftReE_qFree hqeb.1 hp⟩
  · rw [liftReE_letE_notQFree e body hq]; exact GPost.bind he hb

theorem GPost.liftReE_ite {Γ : List (Ty SigA)} {t : Ty SigA}
    {P : Env Γ → Prop} {Qc : Env Γ → Bool → Prop} {Post : Env Γ → t.denote → Prop}
    {c : Expr FOps Γ .bool} {a b : Expr FOps Γ t}
    (hc : GPostRe A P (LRe c) Qc)
    (ha : GPostRe A (fun ρ => P ρ ∧ Qc ρ true) (LRe a) Post)
    (hb : GPostRe A (fun ρ => P ρ ∧ Qc ρ false) (LRe b) Post) :
    GPostRe A P (LRe (.ite c a b)) Post := by
  by_cases hq : LQF (.ite c a b)
  · have hqabc := hq; simp only [LiftQFree, liftReX, inlOpsE, qFree, Bool.and_eq_true] at hqabc
    refine GPost.liftReE_qFree (.ite c a b) hq fun ρ hp => ?_
    have hcv := hc.eval_of_liftReE_qFree hqabc.1.1 hp
    dsimp only [Expr.eval]; cases hv : c.eval ρ <;> rw [hv] at hcv
    exacts [hb.eval_of_liftReE_qFree hqabc.2 ⟨hp, hcv⟩, ha.eval_of_liftReE_qFree hqabc.1.2 ⟨hp, hcv⟩]
  · rw [liftReE_ite_notQFree c a b hq]
    exact GPost.bind hc (GPost.ite
      ((GPost.wk1 ha).conseqP (fun ρ' h => by rcases ρ' with _ | ⟨_, _⟩; exact ⟨h.1.1, h.2 ▸ h.1.2⟩))
      ((GPost.wk1 hb).conseqP (fun ρ' h => by rcases ρ' with _ | ⟨_, _⟩; exact ⟨h.1.1, h.2 ▸ h.1.2⟩)))

theorem GPost.liftReE_caseOpt {Γ : List (Ty SigA)} {a t : Ty SigA}
    {P : Env Γ → Prop} {Qe : Env Γ → Option a.denote → Prop}
    {Qa : Env Γ → a.denote → Prop} {Post : Env Γ → t.denote → Prop}
    {e : Expr FOps Γ (.opt a)} {n : Expr FOps Γ t} {s : Expr FOps (a :: Γ) t}
    (he : GPostRe A P (LRe e) Qe) (hSome : ∀ ρ x, P ρ → Qe ρ (some x) → Qa ρ x)
    (hn : GPostRe A (fun ρ => P ρ ∧ Qe ρ none) (LRe n) Post)
    (hs : GPostRe A (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ'))
      (LRe s) (fun ρ' y => Post (envTl ρ') y)) : GPostRe A P (LRe (.caseOpt e n s)) Post := by
  by_cases hq : LQF (.caseOpt e n s)
  · have hqens := hq; simp only [LiftQFree, liftReX, inlOpsE, qFree, Bool.and_eq_true] at hqens
    refine GPost.liftReE_qFree (.caseOpt e n s) hq fun ρ hp => ?_
    have hev := he.eval_of_liftReE_qFree hqens.1.1 hp
    dsimp only [Expr.eval]; cases hx : e.eval ρ with
    | none => rw [hx] at hev; exact hn.eval_of_liftReE_qFree hqens.1.2 ⟨hp, hev⟩
    | some x => rw [hx] at hev; exact hs.eval_of_liftReE_qFree hqens.2 (ρ := .cons x ρ) ⟨hp, hSome ρ x hp hev⟩
  · rw [liftReE_caseOpt_notQFree e n s hq]
    exact GPost.bind he (GPost.caseOpt (Qa := fun ρ' x => Qa (envTl ρ') x)
      (fun ρ' x hp' hx => by rcases ρ' with _ | ⟨_, ρ⟩; exact hSome ρ x hp'.1 (hx ▸ hp'.2))
      ((GPost.wk1 hn).conseqP (fun ρ' h => by rcases ρ' with _ | ⟨_, _⟩; exact ⟨h.1.1, h.2 ▸ h.1.2⟩))
      ((GPost.liftWk1 hs).conseqP (fun _ h => ⟨h.1.1, h.2⟩)))

theorem GPost.liftReE_pair {Γ : List (Ty SigA)} {ta tb : Ty SigA}
    {P : Env Γ → Prop} {Qa : Env Γ → ta.denote → Prop} {Qb : Env Γ → tb.denote → Prop}
    {a : Expr FOps Γ ta} {b : Expr FOps Γ tb}
    (ha : GPostRe A P (LRe a) Qa) (hb : GPostRe A P (LRe b) Qb) :
    GPostRe A P (LRe (.pair a b)) (fun ρ z => Qa ρ z.1 ∧ Qb ρ z.2) := by
  by_cases hq : LQF (.pair a b)
  · have hqab := hq; simp only [LiftQFree, liftReX, inlOpsE, qFree, Bool.and_eq_true] at hqab
    exact GPost.liftReE_qFree (.pair a b) hq fun ρ hp =>
      ⟨ha.eval_of_liftReE_qFree hqab.1 hp, hb.eval_of_liftReE_qFree hqab.2 hp⟩
  · rw [liftReE_pair_notQFree a b hq]
    exact GPost.bind ha (GPost.bind ((GPost.wk1 hb).conseqP (fun _ h => h.1))
      (GPost.ret fun ρ'' h => by rcases ρ'' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨h.1.2, h.2⟩))

theorem GPost.liftReE_some {Γ : List (Ty SigA)} {t : Ty SigA}
    {P : Env Γ → Prop} {Qa : Env Γ → t.denote → Prop} {a : Expr FOps Γ t}
    (ha : GPostRe A P (LRe a) Qa) :
    GPostRe A P (LRe (.some a)) (fun ρ y => ∃ x, y = some x ∧ Qa ρ x) :=
  GPost.liftReE_unary (b0 := .some (.var .zero)) ha (fun hq => ⟨hq, fun _ _ h => ⟨_, rfl, h⟩⟩)
    (by unary_nq) (fun _ x _ h => ⟨x, rfl, h⟩)

theorem GPost.liftReE_inl {Γ : List (Ty SigA)} {ta tb : Ty SigA}
    {P : Env Γ → Prop} {Qa : Env Γ → ta.denote → Prop} {a : Expr FOps Γ ta}
    (ha : GPostRe A P (LRe a) Qa) :
    GPostRe A P (LRe (.inl a : Expr _ Γ (.sum ta tb))) (fun ρ y => ∃ x, y = .inl x ∧ Qa ρ x) :=
  GPost.liftReE_unary (b0 := .inl (.var .zero)) ha (fun hq => ⟨hq, fun _ _ h => ⟨_, rfl, h⟩⟩)
    (by unary_nq) (fun _ x _ h => ⟨x, rfl, h⟩)

theorem GPost.liftReE_inr {Γ : List (Ty SigA)} {ta tb : Ty SigA}
    {P : Env Γ → Prop} {Qb : Env Γ → tb.denote → Prop} {b : Expr FOps Γ tb}
    (hb : GPostRe A P (LRe b) Qb) :
    GPostRe A P (LRe (.inr b : Expr _ Γ (.sum ta tb))) (fun ρ y => ∃ x, y = .inr x ∧ Qb ρ x) :=
  GPost.liftReE_unary (b0 := .inr (.var .zero)) hb (fun hq => ⟨hq, fun _ _ h => ⟨_, rfl, h⟩⟩)
    (by unary_nq) (fun _ x _ h => ⟨x, rfl, h⟩)

theorem GPost.liftReE_fst {Γ : List (Ty SigA)} {ta tb : Ty SigA}
    {P : Env Γ → Prop} {Qa : Env Γ → ta.denote → Prop} {e : Expr FOps Γ (.prod ta tb)}
    (he : GPostRe A P (LRe e) (fun ρ xy => Qa ρ xy.1)) : GPostRe A P (LRe (.fst e)) Qa :=
  GPost.liftReE_unary (b0 := .fst (.var .zero)) he (fun hq => ⟨hq, fun _ _ h => h⟩)
    (by unary_nq) (fun _ _ _ h => h)

theorem GPost.liftReE_snd {Γ : List (Ty SigA)} {ta tb : Ty SigA}
    {P : Env Γ → Prop} {Qb : Env Γ → tb.denote → Prop} {e : Expr FOps Γ (.prod ta tb)}
    (he : GPostRe A P (LRe e) (fun ρ xy => Qb ρ xy.2)) : GPostRe A P (LRe (.snd e)) Qb :=
  GPost.liftReE_unary (b0 := .snd (.var .zero)) he (fun hq => ⟨hq, fun _ _ h => h⟩)
    (by unary_nq) (fun _ _ _ h => h)

theorem GPost.liftReE_foldrB {Γ : List (Ty SigA)} {a u : Ty SigA}
    {P : Env Γ → Prop} (Kc : ℕ) (Inv : Env Γ → ℕ → u.denote → Prop)
    {l : Expr FOps Γ (.list a)} {z : Expr FOps Γ u} {f : Expr FOps (a :: u :: Γ) u}
    (hz : GPostRe A P (LRe z) (fun ρ acc0 => Inv ρ 0 acc0))
    (hf : ∀ j < Kc, GPostRe A
      (fun ρ' : Env (a :: u :: Γ) => P (envTl (envTl ρ')) ∧ Inv (envTl (envTl ρ')) j (envHd (envTl ρ')))
      (LRe f) (fun ρ' y => Inv (envTl (envTl ρ')) (j + 1) y)) :
    GPostRe A P (LRe (.foldrB Kc l z f)) (fun ρ y => ∃ m ≤ Kc, Inv ρ m y) := by
  by_cases hq : LQF (.foldrB Kc l z f)
  · have hqlzf := hq; simp only [LiftQFree, liftReX, inlOpsE, qFree, Bool.and_eq_true] at hqlzf
    refine GPost.liftReE_qFree (.foldrB Kc l z f) hq fun ρ hp => ?_
    have hz0 := hz.eval_of_liftReE_qFree hqlzf.1.2 hp
    have hstep : ∀ ys : List a.denote, ys.length ≤ Kc →
        Inv ρ ys.length (ys.foldr (fun x acc => f.eval (.cons x (.cons acc ρ))) (z.eval ρ)) := by
      intro ys hys; induction ys with
      | nil => exact hz0
      | cons x ys ih =>
          simp only [List.length_cons] at hys
          exact (hf ys.length (by omega)).eval_of_liftReE_qFree hqlzf.2
            (ρ := .cons x (.cons _ ρ)) (by simpa only [envTl_cons, envHd_cons] using And.intro hp (ih (by omega)))
    exact ⟨((l.eval ρ).take Kc).length, List.length_take_le Kc _, hstep _ (List.length_take_le Kc _)⟩
  · rw [liftReE_foldrB_notQFree Kc l z f hq]
    intro ρ hp y hy
    obtain ⟨xs, _, hy1⟩ := mem_gsupp_bind hy; obtain ⟨rev, _, hy2⟩ := mem_gsupp_bind hy1
    obtain ⟨z0, hz0_mem, hy3⟩ := mem_gsupp_bind hy2
    rw [wireEval_renameM _ (fun ⦃_⦄ v => .succ (.succ v)) ρ (.cons rev (.cons xs ρ)) (fun _ _ => rfl)] at hz0_mem
    have hfin := GPost.foldML_step (A := A)
      (fun x acc => wireEval ((LRe f).renameM
        (liftRen (liftRen (fun ⦃_⦄ v => .succ (.succ (.succ v))))))
        (.cons x (.cons acc (.cons z0 (.cons rev (.cons xs ρ))))))
      (fun j acc => Inv ρ j acc) (rev.take Kc) 0 z0 (hz ρ hp z0 hz0_mem)
      (fun k x acc hk hinv acc' hacc' => by
        have hkKc : k < Kc := lt_of_lt_of_le (by simpa using hk) (List.length_take_le Kc rev)
        rw [wireEval_renameM _ _ (.cons x (.cons acc ρ)) _
          (fun _ v => by rcases v with _ | (_ | v) <;> rfl)] at hacc'
        exact hf k hkKc (.cons x (.cons acc ρ)) ⟨hp, hinv⟩ acc' hacc')
      y hy3
    exact ⟨(rev.take Kc).length, List.length_take_le Kc rev, by simpa using hfin⟩

theorem GPost.liftReE_op_sym {Γ : List (Ty SigA)} {P : Env Γ → Prop} (o : AtomicSymOp)
    {Post : Env Γ → (AtomicSymOp.cod ℓ Pt o).denote → Prop}
    (a : Expr FOps Γ (AtomicSymOp.dom ℓ Pt o))
    (hans : ∀ ρ x y, P ρ →
      A (Sum.inl ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr o)))), rfl⟩) x y → Post ρ y) :
    GPostRe A P (LRe (Expr.op (O := FOps) (Sum.inl (Sum.inr (Sum.inr o))) a)) Post := by
  let qtag : (ReI).Tag := Sum.inl ⟨Sum.inl (Sum.inl (Sum.inl (Sum.inr (Sum.inr o)))), rfl⟩
  rw [liftReE_op_sym_eq o a]
  exact GPost.bind GPost.trivial (GPost.bind (Qa := fun ρ' y => A qtag (envHd ρ') y)
    (GPost.query qtag (.var .zero) fun ρ' _ _ hy => by rcases ρ' with _ | ⟨_, _⟩; exact hy)
    (GPost.ret fun ρ'' h => by rcases ρ'' with _ | ⟨y, _ | ⟨x, ρ⟩⟩; exact hans ρ x y h.1.1 h.2))

theorem GPost.liftReE_compilePureAuxExpr_op {S₁ : Sig} {O₁ : Ops S₁}
    {I₁ : Iface S₁ (unifSpec + W)} {auxT : Ty SigA}
    (M : PureAuxBundle S₁ SigA O₁ FOps I₁ WI auxT)
    {Γ : List (Ty S₁)} (o : O₁.Op) (a : Expr O₁ Γ (O₁.dom o))
    {P : Env (mapCtx M.fSort auxT Γ) → Prop}
    {Qa : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort (O₁.dom o)).denote → Prop}
    {OpPre : (mapTy M.fSort (O₁.dom o)).denote → auxT.denote → Prop}
    {OpPost : (mapTy M.fSort (O₁.dom o)).denote → auxT.denote → (mapTy M.fSort (O₁.cod o)).denote → Prop}
    {Post : Env (mapCtx M.fSort auxT Γ) → (mapTy M.fSort (O₁.cod o)).denote → Prop}
    (ha : GPostRe A P (LRe (compilePureAuxExpr M a)) Qa)
    (hop : GPostRe A (fun ρ => OpPre (envHd ρ) (envHd (envTl ρ)))
      (LRe (M.opMacro o)) (fun ρ y => OpPost (envHd ρ) (envHd (envTl ρ)) y))
    (hpre : ∀ ρ x, P ρ → Qa ρ x → OpPre x (ρ.get (auxVar M.fSort auxT Γ)))
    (hpost : ∀ ρ x y, P ρ → Qa ρ x → OpPost x (ρ.get (auxVar M.fSort auxT Γ)) y → Post ρ y) :
    GPostRe A P (LRe (compilePureAuxExpr M (.op o a))) Post := by
  dsimp only [compilePureAuxExpr, callPureMacroAux]
  refine GPost.liftReE_letE ha ?_
  rw [liftReE_renameM _ _ _ _ _ _ _ _ _ _ (M.opMacro o)]
  exact GPost.renameM _
    (fun ρ' => .cons (envHd ρ') (.cons ((envTl ρ').get (auxVar M.fSort auxT Γ)) .nil))
    (fun ρ' _ v => by rcases ρ' with _ | ⟨_, _⟩; rcases v with _ | (_ | v) <;> first | rfl | nomatch v)
    hop (fun ρ' hp' => hpre (envTl ρ') (envHd ρ') hp'.1 hp'.2)
    (fun ρ' y hp' hy => hpost (envTl ρ') (envHd ρ') y hp'.1 hp'.2 hy)

theorem GPost.liftReC_bind {Γ : List (Ty SigA)} {a b : Ty SigA} {P : Env Γ → Prop}
    {c : Comp FOps WI Γ a} {k : Comp FOps WI (a :: Γ) b}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
    (hc : GPostRe A P (LRc c) Qa)
    (hk : GPostRe A (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (LRc k)
      (fun ρ' y => Qb (envTl ρ') y)) : GPostRe A P (LRc (.bind c k)) Qb := by
  rw [LiftReC.liftReC_bind]; exact GPost.bind hc hk

theorem GPost.liftReC_ite {Γ : List (Ty SigA)} {t : Ty SigA}
    {P : Env Γ → Prop} {Qb : Env Γ → Bool → Prop} {Post : Env Γ → t.denote → Prop}
    {b : Expr FOps Γ .bool} {c d : Comp FOps WI Γ t}
    (hb : GPostRe A P (LRe b) Qb)
    (hc : GPostRe A (fun ρ => P ρ ∧ Qb ρ true) (LRc c) Post)
    (hd : GPostRe A (fun ρ => P ρ ∧ Qb ρ false) (LRc d) Post) :
    GPostRe A P (LRc (.ite b c d)) Post := by
  by_cases hq : LQF b
  · rw [liftReC_ite_of_qFree _ _ _ _ _ _ _ _ _ b c d hq]
    exact GPost.ite
      (hc.conseqP (fun ρ ⟨hp, hbv⟩ => ⟨hp, (LRxEv b ρ ▸ hbv) ▸ hb.eval_of_liftReE_qFree hq hp⟩))
      (hd.conseqP (fun ρ ⟨hp, hbv⟩ => ⟨hp, (LRxEv b ρ ▸ hbv) ▸ hb.eval_of_liftReE_qFree hq hp⟩))
  · rw [liftReC_ite_notQFree b c d hq]
    exact GPost.bind hb (GPost.ite
      ((GPost.wk1 hc).conseqP (fun ρ' h => by rcases ρ' with _ | ⟨_, _⟩; exact ⟨h.1.1, h.2 ▸ h.1.2⟩))
      ((GPost.wk1 hd).conseqP (fun ρ' h => by rcases ρ' with _ | ⟨_, _⟩; exact ⟨h.1.1, h.2 ▸ h.1.2⟩)))

theorem GPost.liftReC_ite_qFree {Γ : List (Ty SigA)} {t : Ty SigA}
    {P : Env Γ → Prop} {Post : Env Γ → t.denote → Prop}
    {b : Expr FOps Γ .bool} {c d : Comp FOps WI Γ t} (hq : LQF b)
    (hc : GPostRe A (fun ρ => P ρ ∧ b.eval ρ = true) (LRc c) Post)
    (hd : GPostRe A (fun ρ => P ρ ∧ b.eval ρ = false) (LRc d) Post) :
    GPostRe A P (LRc (.ite b c d)) Post :=
  GPost.liftReC_ite (GPost.liftReE_qFree (Post := fun ρ y => b.eval ρ = y) b hq fun _ _ => rfl) hc hd

theorem GPost.liftReC_ite_triv {Γ : List (Ty SigA)} {t : Ty SigA}
    {P : Env Γ → Prop} {Post : Env Γ → t.denote → Prop}
    {b : Expr FOps Γ .bool} {c d : Comp FOps WI Γ t}
    (hc : GPostRe A P (LRc c) Post) (hd : GPostRe A P (LRc d) Post) :
    GPostRe A P (LRc (.ite b c d)) Post :=
  GPost.liftReC_ite GPost.trivial
    (hc.conseqP (fun _ h => h.1)) (hd.conseqP (fun _ h => h.1))

theorem GPost.liftReC_caseOpt {Γ : List (Ty SigA)} {a t : Ty SigA}
    {P : Env Γ → Prop} {Qe : Env Γ → Option a.denote → Prop}
    {Qa : Env Γ → a.denote → Prop} {Post : Env Γ → t.denote → Prop}
    {e : Expr FOps Γ (.opt a)} {n : Comp FOps WI Γ t}
    {s : Comp FOps WI (a :: Γ) t}
    (he : GPostRe A P (LRe e) Qe) (hSome : ∀ ρ x, P ρ → Qe ρ (some x) → Qa ρ x)
    (hn : GPostRe A (fun ρ => P ρ ∧ Qe ρ none) (LRc n) Post)
    (hs : GPostRe A (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (LRc s)
      (fun ρ' y => Post (envTl ρ') y)) : GPostRe A P (LRc (.caseOpt e n s)) Post := by
  by_cases hq : LQF e
  · rw [liftReC_caseOpt_of_qFree _ _ _ _ _ _ _ _ _ e n s hq]
    exact GPost.caseOpt (Qa := Qa)
      (fun ρ x hp hx => hSome ρ x hp ((LRxEv e ρ ▸ hx) ▸ he.eval_of_liftReE_qFree hq hp))
      (hn.conseqP (fun ρ ⟨hp, hx⟩ => ⟨hp, (LRxEv e ρ ▸ hx) ▸ he.eval_of_liftReE_qFree hq hp⟩)) hs
  · rw [liftReC_caseOpt_notQFree e n s hq]
    exact GPost.bind he (GPost.caseOpt (Qa := fun ρ' x => Qa (envTl ρ') x)
      (fun ρ' x hp' hx => by rcases ρ' with _ | ⟨_, ρ⟩; exact hSome ρ x hp'.1 (hx ▸ hp'.2))
      ((GPost.wk1 hn).conseqP (fun ρ' h => by rcases ρ' with _ | ⟨_, _⟩; exact ⟨h.1.1, h.2 ▸ h.1.2⟩))
      ((GPost.liftWk1 hs).conseqP (fun _ h => ⟨h.1.1, h.2⟩)))

theorem GPost.liftReC_caseOpt_qFree {Γ : List (Ty SigA)} {a t : Ty SigA}
    {P : Env Γ → Prop} {Qa : Env Γ → a.denote → Prop} {Post : Env Γ → t.denote → Prop}
    {e : Expr FOps Γ (.opt a)} {n : Comp FOps WI Γ t}
    {s : Comp FOps WI (a :: Γ) t}
    (hq : LQF e) (hSome : ∀ ρ x, P ρ → e.eval ρ = some x → Qa ρ x)
    (hn : GPostRe A (fun ρ => P ρ ∧ e.eval ρ = none) (LRc n) Post)
    (hs : GPostRe A (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (LRc s)
      (fun ρ' y => Post (envTl ρ') y)) : GPostRe A P (LRc (.caseOpt e n s)) Post :=
  GPost.liftReC_caseOpt (GPost.liftReE_qFree (Post := fun ρ y => e.eval ρ = y) e hq fun _ _ => rfl)
    hSome hn hs

theorem GPost.liftReC_caseOpt_triv {Γ : List (Ty SigA)} {a t : Ty SigA}
    {P : Env Γ → Prop} {Post : Env Γ → t.denote → Prop}
    {e : Expr FOps Γ (.opt a)} {n : Comp FOps WI Γ t}
    {s : Comp FOps WI (a :: Γ) t}
    (hn : GPostRe A P (LRc n) Post)
    (hs : GPostRe A (fun ρ' => P (envTl ρ')) (LRc s) (fun ρ' y => Post (envTl ρ') y)) :
    GPostRe A P (LRc (.caseOpt e n s)) Post :=
  GPost.liftReC_caseOpt (Qe := fun _ _ => True) (Qa := fun _ _ => True)
    GPost.trivial (fun _ _ _ _ => True.intro)
    (hn.conseqP (fun _ h => h.1)) (hs.conseqP (fun _ h => h.1))

/-- Unwrap nested `Option (Option α)` match (`caseOpt e n1 (caseOpt (.var .zero) n2 s2)`). -/
theorem GPost.liftReC_caseOpt2_v0 {Γ : List (Ty SigA)} {a t : Ty SigA}
    {P : Env Γ → Prop} {Qa : Env Γ → a.denote → Prop} {Post : Env Γ → t.denote → Prop}
    {e : Expr FOps Γ (.opt (.opt a))} {n1 : Comp FOps WI Γ t}
    {n2 : Comp FOps WI (.opt a :: Γ) t}
    {s2 : Comp FOps WI (a :: .opt a :: Γ) t}
    (hq : LQF e) (hSome2 : ∀ ρ x, P ρ → e.eval ρ = some (some x) → Qa ρ x)
    (hn1 : GPostRe A P (LRc n1) Post)
    (hn2 : GPostRe A (fun ρ' => P (envTl ρ')) (LRc n2) (fun ρ' y => Post (envTl ρ') y))
    (hs2 : GPostRe A (fun ρ'' => P (envTl (envTl ρ'')) ∧ Qa (envTl (envTl ρ'')) (envHd ρ''))
      (LRc s2) (fun ρ'' y => Post (envTl (envTl ρ'')) y)) :
    GPostRe A P (LRc (.caseOpt e n1 (.caseOpt (.var .zero) n2 s2))) Post :=
  GPost.liftReC_caseOpt_qFree (Qa := fun ρ o => ∀ x, o = some x → Qa ρ x) hq
    (fun ρ o hp ho x hx => hSome2 ρ x hp (ho.trans (congrArg some hx)))
    (hn1.conseqP (fun _ h => h.1))
    (GPost.liftReC_caseOpt_qFree (Qa := fun ρ' x => Qa (envTl ρ') x) rfl
      (fun ρ' x hp' hx => by rcases ρ' with _ | ⟨_, _⟩; exact hp'.2 x hx)
      (hn2.conseqP (fun _ h => h.1.1))
      (hs2.conseqP (fun _ h => ⟨h.1.1, h.2⟩)))

theorem GPost.liftReC_caseSum {Γ : List (Ty SigA)} {a b t : Ty SigA}
    {P : Env Γ → Prop} {Qe : Env Γ → (a.denote ⊕ b.denote) → Prop}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
    {Post : Env Γ → t.denote → Prop}
    {e : Expr FOps Γ (.sum a b)} {l : Comp FOps WI (a :: Γ) t}
    {r : Comp FOps WI (b :: Γ) t}
    (he : GPostRe A P (LRe e) Qe)
    (hInl : ∀ ρ x, P ρ → Qe ρ (.inl x) → Qa ρ x) (hInr : ∀ ρ y, P ρ → Qe ρ (.inr y) → Qb ρ y)
    (hl : GPostRe A (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (LRc l)
      (fun ρ' z => Post (envTl ρ') z))
    (hr : GPostRe A (fun ρ' => P (envTl ρ') ∧ Qb (envTl ρ') (envHd ρ')) (LRc r)
      (fun ρ' z => Post (envTl ρ') z)) : GPostRe A P (LRc (.caseSum e l r)) Post := by
  by_cases hq : LQF e
  · rw [liftReC_caseSum_of_qFree _ _ _ _ _ _ _ _ _ e l r hq]
    exact GPost.caseSum (Qa := Qa) (Qb := Qb)
      (fun ρ x hp hx => hInl ρ x hp ((LRxEv e ρ ▸ hx) ▸ he.eval_of_liftReE_qFree hq hp))
      (fun ρ y hp hy => hInr ρ y hp ((LRxEv e ρ ▸ hy) ▸ he.eval_of_liftReE_qFree hq hp))
      hl hr
  · rw [liftReC_caseSum_notQFree e l r hq]
    exact GPost.bind he (GPost.caseSum
      (Qa := fun ρ' x => Qa (envTl ρ') x) (Qb := fun ρ' y => Qb (envTl ρ') y)
      (fun ρ' x hp' hx => by rcases ρ' with _ | ⟨_, ρ⟩; exact hInl ρ x hp'.1 (hx ▸ hp'.2))
      (fun ρ' y hp' hy => by rcases ρ' with _ | ⟨_, ρ⟩; exact hInr ρ y hp'.1 (hy ▸ hp'.2))
      ((GPost.liftWk1 hl).conseqP (fun _ h => ⟨h.1.1, h.2⟩))
      ((GPost.liftWk1 hr).conseqP (fun _ h => ⟨h.1.1, h.2⟩)))

theorem GPost.liftReC_caseSum_qFree {Γ : List (Ty SigA)} {a b t : Ty SigA}
    {P : Env Γ → Prop} {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
    {Post : Env Γ → t.denote → Prop}
    {e : Expr FOps Γ (.sum a b)} {l : Comp FOps WI (a :: Γ) t}
    {r : Comp FOps WI (b :: Γ) t} (hq : LQF e)
    (hInl : ∀ ρ x, P ρ → e.eval ρ = .inl x → Qa ρ x)
    (hInr : ∀ ρ y, P ρ → e.eval ρ = .inr y → Qb ρ y)
    (hl : GPostRe A (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (LRc l)
      (fun ρ' z => Post (envTl ρ') z))
    (hr : GPostRe A (fun ρ' => P (envTl ρ') ∧ Qb (envTl ρ') (envHd ρ')) (LRc r)
      (fun ρ' z => Post (envTl ρ') z)) : GPostRe A P (LRc (.caseSum e l r)) Post :=
  GPost.liftReC_caseSum (GPost.liftReE_qFree (Post := fun ρ y => e.eval ρ = y) e hq fun _ _ => rfl)
    hInl hInr hl hr

end GPostLiftRe

/-! ## §3. `GsuppQDom` Combinators & Parametric `gsupp` Inverters -/

section GsuppQDomLiftRe

variable {Ans : AnsPred (reSampI (sessBaseIface ℓ Pt W C K Dh encPt encT decT lam I)
  (sessReSampFn ℓ Pt W C K Dh encPt encT decT lam I w hw0))}

private theorem gsupp_liftReE_eq_eval {Γ : List (Ty SigA)} {t : Ty SigA}
    (e : Expr FOps Γ t) (hq : LQF e) (ρ : Env Γ) {y : t.denote}
    (hy : y ∈ gsupp _ Ans (wireEval (LRe e) ρ)) : y = e.eval ρ :=
  (GPost.liftReE_qFree (A := Ans) (P := fun _ => True) (Post := fun ρ' y' => y' = e.eval ρ')
    e hq fun _ _ => rfl).run ρ True.intro hy

theorem gsupp_liftReE_pair_fst_of_qFree {Γ : List (Ty SigA)} {t₁ t₂ : Ty SigA}
    (a : Expr FOps Γ t₁) (b : Expr FOps Γ t₂) (hqa : LQF a) (ρ : Env Γ)
    {v : (Ty.prod t₁ t₂).denote} (hv : v ∈ gsupp _ Ans (wireEval (LRe (.pair a b)) ρ)) :
    v.1 = a.eval ρ :=
  (GPost.liftReE_pair (Qa := fun ρ' x => x = a.eval ρ')
    (GPost.liftReE_qFree (A := Ans) (P := fun _ => True) a hqa fun _ _ => rfl)
    (GPost.trivial (A := Ans))).run ρ True.intro hv |>.1

theorem mem_of_gsupp_liftReE_let_findB {Γ : List (Ty SigA)} {t₁ t₂ : Ty SigA}
    (L : ℕ) (tupE : Expr FOps Γ t₁) (trE : Expr FOps (t₁ :: Γ) (.list t₂))
    (predE : Expr FOps (t₂ :: t₁ :: Γ) .bool) (hqTup : LQF tupE) (hqTr : LQF trE)
    (ρ : Env Γ) {o : Option t₂.denote}
    (ho : o ∈ gsupp _ Ans (wireEval (LRe (.letE tupE (.findB L trE predE))) ρ))
    {r1 : t₂.denote} (hr1 : o = some r1) : r1 ∈ trE.eval (.cons (tupE.eval ρ) ρ) := by
  by_cases hqf : LQF (.findB L trE predE)
  · have hqO : LQF (.letE tupE (.findB L trE predE)) := Bool.and_eq_true_iff.2 ⟨hqTup, hqf⟩
    have hval := gsupp_liftReE_eq_eval (.letE tupE (.findB L trE predE)) hqO ρ ho
    rw [hr1] at hval; exact List.mem_of_mem_take (List.mem_of_find?_eq_some hval.symm)
  · have hqN : ¬ LQF (.letE tupE (.findB L trE predE)) := fun h => hqf (Bool.and_eq_true_iff.1 h).2
    rw [liftReE_letE_notQFree tupE _ hqN] at ho
    obtain ⟨tup, htup, hfind⟩ := mem_gsupp_bind ho
    rw [liftReE_findB_notQFree L trE predE hqf] at hfind
    obtain ⟨trs, htrs, hfm⟩ := mem_gsupp_bind hfind
    have hmem := List.mem_of_mem_take (mem_of_gsupp_findML _ _ hfm r1 hr1)
    rwa [gsupp_liftReE_eq_eval trE hqTr (.cons tup ρ) htrs,
      gsupp_liftReE_eq_eval tupE hqTup ρ htup] at hmem

theorem gsupp_liftReE_caseOpt_none {Γ : List (Ty SigA)} {a b : Ty SigA}
    (e : Expr FOps Γ (.opt a)) (sBr : Expr FOps (a :: Γ) (.opt b)) (ρ : Env Γ) {v : b.denote}
    (hv : some v ∈ gsupp _ Ans (wireEval (LRe (.caseOpt e .none sBr)) ρ)) :
    ∃ x, some x ∈ gsupp _ Ans (wireEval (LRe e) ρ) ∧
      some v ∈ gsupp _ Ans (wireEval (LRe sBr) (.cons x ρ)) := by
  by_cases hq : LQF (.caseOpt e .none sBr)
  · have hqes := hq; simp only [LiftQFree, liftReX, inlOpsE, qFree, Bool.and_eq_true] at hqes
    have hval := gsupp_liftReE_eq_eval (.caseOpt e .none sBr) hq ρ hv
    dsimp only [Expr.eval] at hval; cases he : e.eval ρ with
    | none => rw [he] at hval; cases hval
    | some x =>
        rw [he] at hval; dsimp only at hval
        refine ⟨x, ?_, ?_⟩
        · change some x ∈ gsupp _ Ans (wireEval (LRc (.ret e)) ρ)
          rw [LRret e hqes.1.1]
          dsimp only [wireEval]; rw [liftReX_eval, he]; exact mem_gsupp_pure_self Ans _
        · change some v ∈ gsupp _ Ans (wireEval (LRc (.ret sBr)) (.cons x ρ))
          rw [LRret sBr hqes.2]
          dsimp only [wireEval]; rw [liftReX_eval, ← hval]; exact mem_gsupp_pure_self Ans _
  · rw [liftReE_caseOpt_notQFree e .none sBr hq] at hv
    obtain ⟨optVal, hopt, hbr⟩ := mem_gsupp_bind hv
    simp only [wireEval, Expr.eval, envGet_zero] at hbr
    cases optVal with
    | none =>
        have hno : (LRe (.none : Expr _ Γ (.opt b))) = .ret .none :=
          LRret .none rfl
        rw [hno] at hbr; cases mem_gsupp_pure hbr
    | some x =>
        dsimp only at hbr
        rw [wireEval_renameM (LRe sBr) (liftRen (fun ⦃_⦄ v => .succ v)) (.cons x ρ) _
          (fun _ v => by cases v <;> rfl)] at hbr
        exact ⟨x, hopt, hbr⟩

theorem gsupp_liftReE_caseOpt3_ret {Γ₀ : List (Ty SigA)} {t₁ t₂ t₃ tb : Ty SigA}
    {e₁ : Expr FOps Γ₀ (.opt t₁)} {e₂ : Expr FOps (t₁ :: Γ₀) (.opt t₂)}
    {e₃ : Expr FOps (t₂ :: t₁ :: Γ₀) (.opt t₃)}
    {retE : Expr FOps (t₃ :: t₂ :: t₁ :: Γ₀) (.opt tb)}
    (hq₁ : LQF e₁) (hqRet : LQF retE) (ρ₀ : Env Γ₀) {v : tb.denote}
    (hres : some v ∈ gsupp _ Ans (wireEval (LRe
      (.caseOpt e₁ .none (.caseOpt e₂ .none (.caseOpt e₃ .none retE)))) ρ₀)) :
    ∃ x₁ x₂ x₃, e₁.eval ρ₀ = some x₁ ∧
      retE.eval (.cons x₃ (.cons x₂ (.cons x₁ ρ₀))) = some v := by
  obtain ⟨x₁, hx₁, hb1⟩ := gsupp_liftReE_caseOpt_none e₁ _ ρ₀ hres
  obtain ⟨x₂, _, hb2⟩ := gsupp_liftReE_caseOpt_none e₂ _ (.cons x₁ ρ₀) hb1
  obtain ⟨x₃, _, hb3⟩ := gsupp_liftReE_caseOpt_none e₃ retE (.cons x₂ (.cons x₁ ρ₀)) hb2
  exact ⟨x₁, x₂, x₃, (gsupp_liftReE_eq_eval e₁ hq₁ ρ₀ hx₁).symm,
    (gsupp_liftReE_eq_eval retE hqRet (.cons x₃ (.cons x₂ (.cons x₁ ρ₀))) hb3).symm⟩

theorem mem_gsupp_liftReE_callPureMacro {Γ₁ : List (Ty SigA)} {t₁ auxT t₂ : Ty SigA}
    (argE : Expr FOps Γ₁ t₁) (hqArg : LQF argE) (auxV : Var Γ₁ auxT)
    (macBase : Expr FOps [t₁, auxT] t₂) {renAux : ∀ ⦃u⦄, Var [t₁, auxT] u → Var (t₁ :: Γ₁) u}
    (hren0 : renAux .zero = .zero) (hren1 : renAux (.succ .zero) = .succ auxV)
    (ρ₁ : Env Γ₁) {o : t₂.denote}
    (ho : o ∈ gsupp _ Ans (wireEval (LRe (.letE argE (macBase.renameM renAux))) ρ₁)) :
    o ∈ gsupp _ Ans (wireEval (LRe macBase)
      (.cons (argE.eval ρ₁) (.cons (ρ₁.get auxV) .nil))) := by
  have hrenEval : ∀ (x0 : t₁.denote) ⦃u⦄ (v : Var [t₁, auxT] u),
      (Env.cons x0 ρ₁).get (renAux v) = (Env.cons x0 (.cons (ρ₁.get auxV) .nil)).get v := fun _ _ v => by
    rcases v with _ | (_ | v)
    · rw [hren0]; rfl
    · rw [hren1]; rfl
    · exact nomatch v
  have hinl : ∀ {O₁ O₂ : Ops SigA} {Γa Γb} (ξ : ∀ ⦃u⦄, Var Γa u → Var Γb u) {ta}
      (ea : Expr O₁ Γa ta), inlOpsE (O₂ := O₂) (ea.renameM ξ) = (inlOpsE (O₂ := O₂) ea).renameM ξ := by
    intro O₁ O₂ Γa Γb ξ ta ea; induction ea generalizing Γb with
    | op _ _ ih => exact congrArg _ (ih ξ)
    | _ => simp only [Expr.renameM, inlOpsE, *]
  have hqMacIff : LQF (macBase.renameM renAux) ↔ LQF macBase := by
    dsimp only [LiftQFree, liftReX]; rw [hinl, hinl, qFree_renameM]
  by_cases hqfBase : LQF macBase
  · have hqL : LQF (.letE argE (macBase.renameM renAux)) :=
      Bool.and_eq_true_iff.2 ⟨hqArg, hqMacIff.2 hqfBase⟩
    have hoEq := gsupp_liftReE_eq_eval (.letE argE (macBase.renameM renAux)) hqL ρ₁ ho
    change o ∈ gsupp _ Ans (wireEval (LRc (.ret macBase)) _)
    rw [LRret macBase hqfBase]
    dsimp only [wireEval]; rw [liftReX_eval]
    have hevRen := Expr.renameM_eval (ξ := renAux) macBase
      (ρ₁ := .cons (argE.eval ρ₁) (.cons (ρ₁.get auxV) .nil)) (ρ₂ := .cons (argE.eval ρ₁) ρ₁)
      (fun ⦃_⦄ v => hrenEval (argE.eval ρ₁) v)
    dsimp only [Expr.eval] at hoEq; rw [← hoEq.trans hevRen]; exact mem_gsupp_pure_self Ans o
  · have hqN : ¬ LQF (.letE argE (macBase.renameM renAux)) :=
      fun h => hqfBase (hqMacIff.1 (Bool.and_eq_true_iff.1 h).2)
    rw [liftReE_letE_notQFree argE _ hqN,
      liftReE_renameM _ _ _ _ _ _ _ _ _ renAux macBase] at ho
    obtain ⟨argVal, hargVal, hmacro⟩ := mem_gsupp_bind ho
    rw [wireEval_renameM _ renAux (.cons argVal (.cons (ρ₁.get auxV) .nil)) (.cons argVal ρ₁)
      (fun ⦃_⦄ v => hrenEval argVal v), gsupp_liftReE_eq_eval argE hqArg ρ₁ hargVal] at hmacro
    exact hmacro

theorem mem_gsupp_liftReE_cpa_op {S₁ : Sig} {O₁ : Ops S₁} {I₁ : Iface S₁ (unifSpec + W)}
    {I₂ : Iface SigA (unifSpec + W)} {auxT : Ty SigA}
    (M : PureAuxBundle S₁ SigA O₁ FOps I₁ I₂ auxT)
    {Γ : List (Ty S₁)} (op : O₁.Op) (a : Expr O₁ Γ (O₁.dom op))
    (hqArg : LQF (compilePureAuxExpr M a)) (ρ : Env (mapCtx M.fSort auxT Γ))
    {o : (mapTy M.fSort (O₁.cod op)).denote}
    (ho : o ∈ gsupp _ Ans (wireEval (LRe (compilePureAuxExpr M (.op op a))) ρ)) :
    o ∈ gsupp _ Ans (wireEval (LRe (M.opMacro op))
      (.cons ((compilePureAuxExpr M a).eval ρ) (.cons (ρ.get (auxVar M.fSort auxT Γ)) .nil))) :=
  mem_gsupp_liftReE_callPureMacro (compilePureAuxExpr M a) hqArg (auxVar M.fSort auxT Γ)
    (M.opMacro op) rfl rfl ρ ho

variable [BitCodec W.Domain] {n_out : ℕ} {qPredOut : W.Domain → Prop}

local notation:max "GQD" => fun hI => GsuppQDom Ans (sessChalQDomWhere hI n_out qPredOut)

theorem GsuppQDom.liftReC_bind (hI : WireBij W I) {Γ : List (Ty SigA)} {a b : Ty SigA}
    {P : Env Γ → Prop} {c : Comp FOps WI Γ a}
    {k : Comp FOps WI (a :: Γ) b}
    {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
    (hc : GQD hI P (LRc c) Qa)
    (hk : GQD hI (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (LRc k)
      (fun ρ' y => Qb (envTl ρ') y)) : GQD hI P (LRc (.bind c k)) Qb := by
  rw [LiftReC.liftReC_bind]; exact GsuppQDom.bind hc hk

theorem GsuppQDom.liftReE_qFree (hI : WireBij W I) {Γ : List (Ty SigA)} {t : Ty SigA}
    {P : Env Γ → Prop} {Post : Env Γ → t.denote → Prop}
    (e : Expr FOps Γ t) (hq : LQF e) (h : ∀ ρ, P ρ → Post ρ (e.eval ρ)) :
    GQD hI P (LRe e) Post :=
  fun ρ hp => ⟨wireQDom_liftReE hI Ans n_out qPredOut e ρ,
    fun _ hy => (GPost.liftReE_qFree e hq h).run ρ hp hy⟩

theorem GsuppQDom.liftReE_trivial (hI : WireBij W I) {Γ : List (Ty SigA)} {t : Ty SigA}
    {P : Env Γ → Prop} (e : Expr FOps Γ t) : GQD hI P (LRe e) (fun _ _ => True) :=
  fun ρ _ => ⟨wireQDom_liftReE hI Ans n_out qPredOut e ρ, fun _ _ => trivial⟩

theorem GsuppQDom.liftReC_ret_qFree (hI : WireBij W I) {Γ : List (Ty SigA)} {t : Ty SigA}
    {P : Env Γ → Prop} {Post : Env Γ → t.denote → Prop}
    {e : Expr FOps Γ t} (hq : LQF e) (h : ∀ ρ, P ρ → Post ρ (e.eval ρ)) :
    GQD hI P (LRc (.ret e)) Post := GsuppQDom.liftReE_qFree hI e hq h

theorem GsuppQDom.liftReC_ret_pair_fst_qFree (hI : WireBij W I) {Γ : List (Ty SigA)}
    {t₁ t₂ : Ty SigA} {P : Env Γ → Prop} {Post : Env Γ → t₁.denote → Prop}
    (a : Expr FOps Γ t₁) (b : Expr FOps Γ t₂) (hqa : LQF a)
    (hPost : ∀ ρ, P ρ → Post ρ (a.eval ρ)) :
    GQD hI P (LRc (.ret (.pair a b))) (fun ρ v => Post ρ v.1) :=
  fun ρ hp => ⟨wireQDom_liftReE hI Ans n_out qPredOut (.pair a b) ρ, fun _ hv => by
    dsimp only; rw [gsupp_liftReE_pair_fst_of_qFree a b hqa ρ hv]; exact hPost ρ hp⟩

theorem GsuppQDom.liftReC_ite_qFree (hI : WireBij W I) {Γ : List (Ty SigA)} {t : Ty SigA}
    {P : Env Γ → Prop} {Post : Env Γ → t.denote → Prop}
    {b : Expr FOps Γ .bool} {c d : Comp FOps WI Γ t} (hq : LQF b)
    (hc : GQD hI (fun ρ => P ρ ∧ b.eval ρ = true) (LRc c) Post)
    (hd : GQD hI (fun ρ => P ρ ∧ b.eval ρ = false) (LRc d) Post) :
    GQD hI P (LRc (.ite b c d)) Post := by
  rw [liftReC_ite_of_qFree _ _ _ _ _ _ _ _ _ b c d hq]
  exact GsuppQDom.ite
    (GsuppQDom.conseqP hc (fun ρ h => ⟨h.1, by have h2 := h.2; rwa [liftReX_eval] at h2⟩))
    (GsuppQDom.conseqP hd (fun ρ h => ⟨h.1, by have h2 := h.2; rwa [liftReX_eval] at h2⟩))

theorem GsuppQDom.liftReC_ite_any (hI : WireBij W I) {Γ : List (Ty SigA)} {t : Ty SigA}
    {P : Env Γ → Prop} {Post : Env Γ → t.denote → Prop}
    (b : Expr FOps Γ .bool) {c d : Comp FOps WI Γ t}
    (hc : GQD hI P (LRc c) Post) (hd : GQD hI P (LRc d) Post) :
    GQD hI P (LRc (.ite b c d)) Post := by
  by_cases hq : LQF b
  · exact GsuppQDom.liftReC_ite_qFree hI hq
      (GsuppQDom.conseqP hc (fun _ h => h.1))
      (GsuppQDom.conseqP hd (fun _ h => h.1))
  · rw [liftReC_ite_notQFree b c d hq]
    exact GsuppQDom.bind (GsuppQDom.liftReE_trivial hI b) (GsuppQDom.ite
      (hc.renameM (fun ⦃_⦄ v => .succ v) envTl (fun ρ' _ _ => by cases ρ'; rfl) (fun _ h => h.1.1) (fun _ _ _ h => h))
      (hd.renameM (fun ⦃_⦄ v => .succ v) envTl (fun ρ' _ _ => by cases ρ'; rfl) (fun _ h => h.1.1) (fun _ _ _ h => h)))

theorem GsuppQDom.liftReC_caseOpt_qFree (hI : WireBij W I) {Γ : List (Ty SigA)} {a t : Ty SigA}
    {P : Env Γ → Prop} {Qa : Env Γ → a.denote → Prop} {Post : Env Γ → t.denote → Prop}
    {e : Expr FOps Γ (.opt a)} {n : Comp FOps WI Γ t}
    {s : Comp FOps WI (a :: Γ) t}
    (hq : LQF e) (he : ∀ ρ x, P ρ → e.eval ρ = some x → Qa ρ x)
    (hn : GQD hI (fun ρ => P ρ ∧ e.eval ρ = none) (LRc n) Post)
    (hs : GQD hI (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (LRc s)
      (fun ρ' y => Post (envTl ρ') y)) : GQD hI P (LRc (.caseOpt e n s)) Post := by
  rw [liftReC_caseOpt_of_qFree _ _ _ _ _ _ _ _ _ e n s hq]
  exact GsuppQDom.caseOpt (fun ρ x hp hx => he ρ x hp (by rwa [liftReX_eval] at hx))
    (GsuppQDom.conseqP hn (fun ρ h => ⟨h.1, by have h2 := h.2; rwa [liftReX_eval] at h2⟩)) hs

theorem GsuppQDom.liftReC_caseOpt_any (hI : WireBij W I) {Γ : List (Ty SigA)} {a b : Ty SigA}
    {P : Env Γ → Prop} {Qa : Env Γ → Option a.denote → Prop} {Post : Env Γ → b.denote → Prop}
    (e : Expr FOps Γ (.opt a)) {n : Comp FOps WI Γ b}
    {s : Comp FOps WI (a :: Γ) b}
    (he : GQD hI P (LRe e) Qa) (hn : GQD hI (fun ρ => P ρ ∧ Qa ρ none) (LRc n) Post)
    (hs : GQD hI (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (some (envHd ρ'))) (LRc s)
      (fun ρ' y => Post (envTl ρ') y)) : GQD hI P (LRc (.caseOpt e n s)) Post := by
  by_cases hq : LQF e
  · intro ρ hp
    have hmid := GPost.eval_of_liftReE_qFree (fun ρ' hp' => (he ρ' hp').2) hq hp
    exact GsuppQDom.liftReC_caseOpt_qFree hI (P := fun ρ => P ρ ∧ Qa ρ (e.eval ρ))
      (Qa := fun ρ x => Qa ρ (some x)) hq (fun _ _ h hx => hx ▸ h.2)
      (GsuppQDom.conseqP hn (fun _ h => ⟨h.1.1, h.2 ▸ h.1.2⟩))
      (GsuppQDom.conseqP hs (fun _ h => ⟨h.1.1, h.2⟩)) ρ ⟨hp, hmid⟩
  · rw [liftReC_caseOpt_notQFree e n s hq]
    exact GsuppQDom.bind he (GsuppQDom.caseOpt (Qa := fun ρ' x => Qa (envTl ρ') (some x))
      (fun ρ' x hp' hsome => by rcases ρ' with _ | ⟨o, _⟩; exact (hsome : o = some x) ▸ hp'.2)
      (hn.renameM (fun ⦃_⦄ v => .succ v) envTl (fun ρ' _ _ => by cases ρ'; rfl)
        (fun ρ' hp' => by rcases ρ' with _ | ⟨o, _⟩; exact ⟨hp'.1.1, (hp'.2 : o = none) ▸ hp'.1.2⟩)
        (fun _ _ _ h => h))
      (hs.renameM (liftRen (fun ⦃_⦄ v => .succ v))
        (fun ρ'' => .cons (envHd ρ'') (envTl (envTl ρ'')))
        (fun ρ'' _ v => by rcases ρ'' with _ | ⟨_, _ | ⟨_, _⟩⟩; cases v <;> rfl)
        (fun ρ'' hp'' => by rcases ρ'' with _ | ⟨_, _ | ⟨_, _⟩⟩; exact ⟨hp''.1.1, hp''.2⟩)
        (fun _ _ _ h => h)))

theorem GsuppQDom.liftReC_caseOpt_any_triv (hI : WireBij W I) {Γ : List (Ty SigA)} {a t : Ty SigA}
    {P : Env Γ → Prop} {Post : Env Γ → t.denote → Prop}
    (e : Expr FOps Γ (.opt a)) {n : Comp FOps WI Γ t}
    {s : Comp FOps WI (a :: Γ) t}
    (hn : GQD hI P (LRc n) Post)
    (hs : GQD hI (fun ρ' => P (envTl ρ')) (LRc s) (fun ρ' y => Post (envTl ρ') y)) :
    GQD hI P (LRc (.caseOpt e n s)) Post :=
  GsuppQDom.liftReC_caseOpt_any hI e (GsuppQDom.liftReE_trivial hI e)
    (GsuppQDom.conseqP hn (fun _ h => h.1))
    (GsuppQDom.conseqP hs (fun _ h => h.1))

theorem GsuppQDom.liftReC_caseSum_qFree (hI : WireBij W I) {Γ : List (Ty SigA)} {a b t : Ty SigA}
    {P : Env Γ → Prop} {Qa : Env Γ → a.denote → Prop} {Qb : Env Γ → b.denote → Prop}
    {Post : Env Γ → t.denote → Prop}
    {e : Expr FOps Γ (.sum a b)} {l : Comp FOps WI (a :: Γ) t}
    {r : Comp FOps WI (b :: Γ) t} (hq : LQF e)
    (hInl : ∀ ρ x, P ρ → e.eval ρ = .inl x → Qa ρ x)
    (hInr : ∀ ρ y, P ρ → e.eval ρ = .inr y → Qb ρ y)
    (hl : GQD hI (fun ρ' => P (envTl ρ') ∧ Qa (envTl ρ') (envHd ρ')) (LRc l)
      (fun ρ' z => Post (envTl ρ') z))
    (hr : GQD hI (fun ρ' => P (envTl ρ') ∧ Qb (envTl ρ') (envHd ρ')) (LRc r)
      (fun ρ' z => Post (envTl ρ') z)) : GQD hI P (LRc (.caseSum e l r)) Post := by
  rw [liftReC_caseSum_of_qFree _ _ _ _ _ _ _ _ _ e l r hq]
  exact GsuppQDom.caseSum
    (fun ρ hp => ⟨fun x hx => hInl ρ x hp (by rwa [liftReX_eval] at hx),
      fun y hy => hInr ρ y hp (by rwa [liftReX_eval] at hy)⟩) hl hr

theorem GsuppQDom.liftReC_query_qFree (hI : WireBij W I) {Γ : List (Ty SigA)} {P : Env Γ → Prop}
    (g : I.Tag) (e : Expr FOps Γ (I.dom g)) (hqf : LQF e)
    {Post : Env Γ → (I.cod g).denote → Prop}
    (hq : ∀ ρ, P ρ → (BitCodec.encode (hI.toQ g (e.eval ρ))).length ≤ n_out ∧
      qPredOut (hI.toQ g (e.eval ρ)))
    (ha : ∀ ρ y, P ρ → Ans (.inr (.inr g)) (e.eval ρ) y → Post ρ y) :
    GQD hI P (LRc (.query (I := WI) g e)) Post := by
  rw [liftReC_query_of_qFree _ _ _ _ _ _ _ _ _ g e hqf]
  exact GsuppQDom.query (I := ReI) (.inr (.inr g)) (LRx e)
    (fun ρ hp => by erw [LRxEv e ρ]; exact hq ρ hp)
    (fun ρ y hp hy => ha ρ y hp (by erw [LRxEv e ρ] at hy; exact hy))

end GsuppQDomLiftRe

end LiftReAll

/-! ## §4. Shared `FsG` `WireQDom` Discharges -/

section FsQDomShared

theorem sessFsQPred_cr {Pt : Type} [BitCodec Pt] (ℓ n : ℕ) :
    sessFsQPred (Pt := Pt) ℓ n (.inl (.inl (.inr ()))) := by
  refine ⟨?_, trivial⟩; dsimp only [fsQueryFit, sessQueryMaxFs]
  have hlen : (BitCodec.encode (Sum.inl (Sum.inl (Sum.inr ())) : (FsG Pt ℓ).Domain)).length = 3 := rfl
  rw [hlen]; omega

section FsReI
variable {ℓ : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "FsI" => fsaeadHeaderIface ℓ Pt
local notation:max "FsQ" => fun n => sessChalQDomWhere (C := C) (K := K) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam) (fsaeadHeaderWireBij ℓ Pt)
  (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n)

theorem sessChalQDomWhere_fs_cs (n : ℕ) : FsQ n (.inr (.inr .cs)) () := by
  refine ⟨?_, sessFsQPred_cs ℓ n⟩; dsimp only [fsaeadHeaderWireBij, fsHdrToQ, sessQueryMaxFs]
  have hlen : (BitCodec.encode (Sum.inl (Sum.inl (Sum.inl (Sum.inr ()))) : (FsG Pt ℓ).Domain)).length = 4 := rfl
  rw [hlen]; omega

theorem sessChalQDomWhere_fs_cr (n : ℕ) : FsQ n (.inr (.inr .cr)) () := by
  refine ⟨?_, sessFsQPred_cr ℓ n⟩; dsimp only [fsaeadHeaderWireBij, fsHdrToQ, sessQueryMaxFs]
  have hlen : (BitCodec.encode (Sum.inl (Sum.inl (Sum.inr ())) : (FsG Pt ℓ).Domain)).length = 3 := rfl
  rw [hlen]; omega

end FsReI

section FsWire
variable {ℓ w n : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt)
  (encPt : Pt → Bytes) (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt)
  (hw0 : 0 < w)
  (Ans : AnsPred (reSampI (sessBaseIface ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam
      (fsaeadHeaderIface ℓ Pt))
    (sessReSampFn ℓ Pt (FsG Pt ℓ) C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) w hw0)))

theorem wireQDom_liftReC_csCr {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Γ t}
    (hc : compTagsIn (I := withAtomicSmp (fsaeadHeaderIface ℓ Pt))
      (fun g : FSAEADTag => g = .cs ∨ g = .cr) c) (ρ : Env Γ) :
    WireQDom _ Ans
      (sessChalQDomWhere (fsaeadHeaderWireBij ℓ Pt) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n))
      (wireEval (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 c) ρ) := by
  refine wireQDom_of_compTagsIn ?_ _ (compTagsIn_liftReC hc) ρ
  rintro (_ | (_ | g)) hg x
  · exact trivial
  · exact trivial
  · rcases hg with rfl | rfl <;> cases x
    exacts [sessChalQDomWhere_fs_cs n, sessChalQDomWhere_fs_cr n]

theorem wireQDom_liftReC_noQuery {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c : Comp (atomicFig8Ops ℓ Pt C Dh encPt encT lam) (withAtomicSmp (fsaeadHeaderIface ℓ Pt)) Γ t}
    (hc : compTagsIn (I := withAtomicSmp (fsaeadHeaderIface ℓ Pt))
      (fun _ : FSAEADTag => False) c) (ρ : Env Γ) :
    WireQDom _ Ans
      (sessChalQDomWhere (fsaeadHeaderWireBij ℓ Pt) (sessQueryMaxFs ℓ n) (sessFsQPred ℓ n))
      (wireEval (liftReC C K Dh encPt encT decT lam (fsaeadHeaderIface ℓ Pt) hw0 c) ρ) :=
  wireQDom_liftReC_csCr C K Dh encPt encT decT lam hw0 Ans
    (compTagsIn_mono (fun _ h => False.elim h) hc) ρ

end FsWire

end FsQDomShared

/-! ## §5. Top-Down `GPost` / `GsuppQDom` Tactics -/

macro "gp_bind " qa:term : tactic =>
  `(tactic| (try dsimp only [compilePureAuxComp]; apply GPost.liftReC_bind (Qa := $qa)))
macro "gp_ite_triv" : tactic =>
  `(tactic| (try dsimp only [compilePureAuxComp]; apply GPost.liftReC_ite_triv))
macro "gp_ite_qf " hq:term : tactic =>
  `(tactic| (try dsimp only [compilePureAuxComp]; apply GPost.liftReC_ite_qFree $hq))
macro "gp_caseOpt_triv" : tactic =>
  `(tactic| (try dsimp only [compilePureAuxComp]; apply GPost.liftReC_caseOpt_triv))
macro "gp_caseOpt_qf " hq:term " , " qa:term : tactic =>
  `(tactic| (try dsimp only [compilePureAuxComp]; apply GPost.liftReC_caseOpt_qFree (Qa := $qa) $hq))
macro "gp_caseOpt2 " qa:term : tactic =>
  `(tactic| (try dsimp only [compilePureAuxComp]; apply GPost.liftReC_caseOpt2_v0 (Qa := $qa) rfl))
macro "gp_ret " hq:term : tactic =>
  `(tactic| (try dsimp only [compilePureAuxComp]; apply GPost.liftReC_ret_qFree $hq))
macro "gp_ret_rfl" : tactic =>
  `(tactic| (try dsimp only [compilePureAuxComp]; apply GPost.liftReC_ret_qFree rfl))
macro "gq_bind " hI:term " , " qa:term : tactic =>
  `(tactic| (try dsimp only [compilePureAuxComp]; apply GsuppQDom.liftReC_bind $hI (Qa := $qa)))
macro "gq_ret " hI:term " , " hq:term : tactic =>
  `(tactic| (try dsimp only [compilePureAuxComp]; apply GsuppQDom.liftReC_ret_qFree $hI $hq))

end Computational.Proofs.WordRAM.Session.AutoSessFig8FsDynQDomBase
