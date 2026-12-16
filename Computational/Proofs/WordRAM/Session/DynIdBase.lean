/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.IntermediateSpecs.ReductionDsl.AtomicOps
public import Computational.Specifications.Session.StatementIdsModel
public import Computational.Proofs.ReductionDsl.MacroLift  -- proof-setup: allow-public-import Expr.renameM/Comp.renameM appear in public definitions
public import Computational.Proofs.ReductionDsl.OpQuery  -- proof-setup: allow-public-import OpQTbl/SampQTbl/liftC/liftRed appear in public query/cost theorems
public import Computational.Proofs.WordRAM.Compile.CodeSizeDepth  -- proof-setup: allow-public-import ExprOps/CompOps/RedOps appear in public operator-coverage theorems
public import Computational.Proofs.WordRAM.Compile.CodeSizeFuel  -- proof-setup: allow-public-import Red2Ops appears in public two-stage operator-coverage theorems
public import Computational.Proofs.WordRAM.Compile.CompileSimOn  -- proof-setup: allow-public-import QueriesIn/RedQueriesIn appear in public query-set theorems
import Computational.Proofs.ReductionDsl.FsAtomicMacros
import Computational.Proofs.ReductionDsl.OpQueryCost
import Computational.Proofs.ReductionDsl.Soundness
import ProofLib.Solvers

/-!
# Core dynamic-identity DSL combinators (`DynIdBase`)

**Not trusted.** Provides the zero-TCB-edit, zero-De-Bruijn-shift `DynIdOp` extension and
bottom-of-context elimination (`elimDynExpr`, `elimDynComp`, `elimDynRed`, `elimDynRed2`,
`prependIdsRed`) turning reductions parameterized by `(idA, idB) : IdentityKey × IdentityKey` into
`(idA, idB)`-independent `ReductionDsl` reductions taking `((idA, idB), x)` at runtime.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames (Party)
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto IdentityKey PublicKey macIds)
open CryptoGames.Ratchet.LibsignalInst (lIds)
open CryptoVerification.E2E (Bytes idsOf ofU8 toU8 u8Vec vecU8)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open ReductionDsl (AtomicPureOp B Comp CostedReduction Env Expr GameCodec IdKey Iface Ops Sig
  TwoStageCostedReduction Ty Var atomicFig8Ops atomicFsOps atomicPureOps atomicSessionOps atomicSig
  bits get_liftRen handlerImpl liftRen)
open Computational.Proofs.ReductionDsl.OpQuery (OpQTbl SampQTbl TEmbed guardQ liftC liftE liftRed
  qFree withOpQ)
open Computational.Proofs.WordRAM.Compile.CodeSizeDepth (CompOps ExprOps RedOps)
open Computational.Proofs.WordRAM.Compile.CodeSizeFuel (Red2Ops)
open Computational.Proofs.WordRAM.Compile.CompCompileOn (QueriesIn)
open Computational.Proofs.WordRAM.Compile.CompileSimOn (RedQueriesIn)

namespace Computational.Proofs.WordRAM.Session.DynIdBase

/-! ## 1. Default identity keys, `IdsT`, and `DynIdOp` -/

/-- Canonical all-zero `IdentityKey` placeholder. -/
@[expose] def defaultIdKey : IdentityKey :=
  ⟨⟨List.Vector.replicate 32 0#8⟩⟩

/-- Canonical constant `Party → IdentityKey` map used as a dummy index for shallow reductions. -/
@[expose] def defaultIdOf : Party → IdentityKey :=
  fun _ => defaultIdKey

/-- `ReductionDsl` pair type `(idA, idB) : IdentityKey × IdentityKey`. -/
@[expose, reducible] def IdsT (ℓ : ℕ) (Pt : Type := Empty) : Ty (atomicSig ℓ Pt) :=
  .prod IdKey IdKey

/-- Dynamic reduction input type prepending `(idA, idB)` to `rIn`. -/
@[expose, reducible] def dynInTy {ℓ : ℕ} {Pt : Type} (rIn : Ty (atomicSig ℓ Pt)) :
    Ty (atomicSig ℓ Pt) :=
  .prod (IdsT ℓ Pt) rIn

/-- Syntactic 0-ary dynamic-identity operators:
* `.idKey false` = `idA`, `.idKey true` = `idB`;
* `.lIds66 true` = `(lIds (idsOf idA idB) 1).toList`,
  `.lIds66 false` = `(lIds (idsOf idA idB) 0).toList`. -/
inductive DynIdOp where
  | idKey (isB : Bool)
  | lIds66 (odd : Bool)
  deriving DecidableEq, Repr

@[expose, reducible] def DynIdOp.dom (ℓ : ℕ) (Pt : Type) : DynIdOp → Ty (atomicSig ℓ Pt) :=
  fun _ => .unit

@[expose, reducible] def DynIdOp.cod (ℓ : ℕ) (Pt : Type) : DynIdOp → Ty (atomicSig ℓ Pt)
  | .idKey _ => IdKey
  | .lIds66 _ => B 66

@[expose] def DynIdOp.eval (ℓ : ℕ) (Pt : Type) :
    (o : DynIdOp) → (o.dom ℓ Pt).denote → (o.cod ℓ Pt).denote
  | .idKey _, _ => defaultIdKey
  | .lIds66 odd, _ => (lIds defaultIdOf (if odd then 1 else 0)).toList

@[expose] def DynIdOp.cost : DynIdOp → ℕ
  | .idKey _ => 97
  | .lIds66 _ => 132

@[expose] def DynIdOp.opSize : DynIdOp → ℕ
  | .idKey _ => 32
  | .lIds66 _ => 66

/-- Reducible sum `O ⊕ DynIdOp` (`@[reducible]` with iota-reducible match arms so `.Op`,
`.dom`, `.cod`, `.cost`, and `.opSize` reduce under `simp`/`rw` `implicit` transparency). -/
@[expose, reducible] def dynExtOps {ℓ : ℕ} {Pt : Type} (O : Ops (atomicSig ℓ Pt)) :
    Ops (atomicSig ℓ Pt) where
  Op := O.Op ⊕ DynIdOp
  dom := fun o => match o with
    | .inl o => O.dom o
    | .inr _ => .unit
  cod := fun o => match o with
    | .inl o => O.cod o
    | .inr (.idKey _) => IdKey
    | .inr (.lIds66 _) => B 66
  eval := fun o => match o with
    | .inl o => O.eval o
    | .inr (.idKey _) => fun _ => defaultIdKey
    | .inr (.lIds66 odd) => fun _ => (lIds defaultIdOf (if odd then 1 else 0)).toList
  cost := fun o => match o with
    | .inl o => O.cost o
    | .inr (.idKey _) => 97
    | .inr (.lIds66 _) => 132
  opSize := fun o => match o with
    | .inl o => O.opSize o
    | .inr (.idKey _) => 32
    | .inr (.lIds66 _) => 66

/-- Embed a static expression over `O` into `dynExtOps O`. -/
@[expose] def liftStaticE {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
    Expr O Γ t → Expr (dynExtOps O) Γ t
  | _, _, .var v => .var v
  | _, _, .unit => .unit
  | _, _, .bool b => .bool b
  | _, _, .nat n => .nat n
  | _, _, .add a b => .add (liftStaticE a) (liftStaticE b)
  | _, _, .sub a b => .sub (liftStaticE a) (liftStaticE b)
  | _, _, .mulK k a => .mulK k (liftStaticE a)
  | _, _, .divK k a => .divK k (liftStaticE a)
  | _, _, .modK k a => .modK k (liftStaticE a)
  | _, _, .lt a b => .lt (liftStaticE a) (liftStaticE b)
  | _, _, .eqN a b => .eqN (liftStaticE a) (liftStaticE b)
  | _, _, .not a => .not (liftStaticE a)
  | _, _, .and a b => .and (liftStaticE a) (liftStaticE b)
  | _, _, .ite c a b => .ite (liftStaticE c) (liftStaticE a) (liftStaticE b)
  | _, _, .pair a b => .pair (liftStaticE a) (liftStaticE b)
  | _, _, .fst a => .fst (liftStaticE a)
  | _, _, .snd a => .snd (liftStaticE a)
  | _, _, .inl a => .inl (liftStaticE a)
  | _, _, .inr a => .inr (liftStaticE a)
  | _, _, .none => .none
  | _, _, .some a => .some (liftStaticE a)
  | _, _, .caseOpt e n s => .caseOpt (liftStaticE e) (liftStaticE n) (liftStaticE s)
  | _, _, .caseSum e l r => .caseSum (liftStaticE e) (liftStaticE l) (liftStaticE r)
  | _, _, .letE e b => .letE (liftStaticE e) (liftStaticE b)
  | _, _, .op o a => @Expr.op (atomicSig ℓ Pt) (dynExtOps O) _ (Sum.inl o) (liftStaticE a)
  | _, _, .nil => .nil
  | _, _, .cons x l => .cons (liftStaticE x) (liftStaticE l)
  | _, _, .len l => .len (liftStaticE l)
  | _, _, .take n l => .take (liftStaticE n) (liftStaticE l)
  | _, _, .appendL K a b => .appendL K (liftStaticE a) (liftStaticE b)
  | _, _, .findB K l p => .findB K (liftStaticE l) (liftStaticE p)
  | _, _, .anyB K l p => .anyB K (liftStaticE l) (liftStaticE p)
  | _, _, .mapB K l f => .mapB K (liftStaticE l) (liftStaticE f)
  | _, _, .foldrB K l z f => .foldrB K (liftStaticE l) (liftStaticE z) (liftStaticE f)
  | _, _, .tconst a => .tconst (liftStaticE a)
  | _, _, .tget m i => .tget (liftStaticE m) (liftStaticE i)
  | _, _, .tset m i a => .tset (liftStaticE m) (liftStaticE i) (liftStaticE a)

/-- Embed a static computation over `O` into `dynExtOps O`. -/
@[expose] def liftStaticC {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
    Comp O I Γ t → Comp (dynExtOps O) I Γ t
  | _, _, .ret e => .ret (liftStaticE e)
  | _, _, .bind c k => .bind (liftStaticC c) (liftStaticC k)
  | _, _, .ite b c d => .ite (liftStaticE b) (liftStaticC c) (liftStaticC d)
  | _, _, .caseOpt e n s => .caseOpt (liftStaticE e) (liftStaticC n) (liftStaticC s)
  | _, _, .caseSum e l r => .caseSum (liftStaticE e) (liftStaticC l) (liftStaticC r)
  | _, _, .sample s e => .sample s (liftStaticE e)
  | _, _, .query g e => .query g (liftStaticE e)
  | _, _, .iter n e body => .iter n (liftStaticE e) (liftStaticC body)
  | _, _, .findM K l p => .findM K (liftStaticE l) (liftStaticC p)
  | _, _, .anyM K l p => .anyM K (liftStaticE l) (liftStaticC p)
  | _, _, .mapM K l f => .mapM K (liftStaticE l) (liftStaticC f)
  | _, _, .consumeFirstM K l p mk => .consumeFirstM K (liftStaticE l) (liftStaticC p) (liftStaticE mk)
  | _, _, .foldM K l z f => .foldM K (liftStaticE l) (liftStaticE z) (liftStaticC f)

/-! ## 2. Cast-free `AtomicPureOp` embedding (`PureOpLift`) -/

private theorem liftE_op_untabled_queries {S : Sig} {O : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T')
    (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (w : (withOpQ I Emb tbl stbl).Tag → ℕ) (ws : (withOpQ I Emb tbl stbl).smp.Samp → ℕ)
    (qFree_zero : ∀ {Δ : List (Ty S)} {u : Ty S} (x : Expr O Δ u),
      qFree tbl x = true → (liftE I Emb tbl stbl x).queries w ws = 0)
    {Γ : List (Ty S)} (o : O.Op) (ho : (tbl o).isSome = false) (e : Expr O Γ (O.dom o)) :
    (liftE I Emb tbl stbl (.op o e)).queries w ws = (liftE I Emb tbl stbl e).queries w ws := by
  have hqo : qFree tbl (.op o e) = qFree tbl e := by
    simp only [qFree, ho, Bool.not_false, Bool.true_and]
  simp only [liftE, ho, Bool.false_eq_true, ↓reduceDIte, guardQ, hqo]
  by_cases hqe : qFree tbl e = true
  · simp only [hqe, ↓reduceIte, Comp.queries, qFree_zero e hqe]
  · simp only [hqe, Bool.false_eq_true, ↓reduceIte, Comp.queries, Nat.add_zero]

/-- Cast-free embedding of `AtomicPureOp` into `O`, matching `FsAtomicOps.opPure`,
`Fig8Atomic.opPure`, and `SimFig8State.sOpPure` definitionally (`rfl`). -/
structure PureOpLift (ℓ : ℕ) (Pt : Type) (O : Ops (atomicSig ℓ Pt)) where
  mkPure : ∀ {Γ : List (Ty (atomicSig ℓ Pt))} (p : AtomicPureOp),
    Expr O Γ (p.dom ℓ Pt) → Expr O Γ (p.cod ℓ Pt)
  eval_mkPure : ∀ {Γ} (p : AtomicPureOp) (e : Expr O Γ (p.dom ℓ Pt)) (ρ : Env Γ),
    (mkPure p e).eval ρ = p.eval ℓ Pt (e.eval ρ)
  cost_mkPure : ∀ {Γ} (p : AtomicPureOp) (e : Expr O Γ (p.dom ℓ Pt)),
    (mkPure p e).cost = e.cost + p.cost ℓ
  renameM_mkPure : ∀ {Γ Δ : List (Ty (atomicSig ℓ Pt))} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    (p : AtomicPureOp) (e : Expr O Γ (p.dom ℓ Pt)),
    Expr.renameM ξ (mkPure p e) = mkPure p (Expr.renameM ξ e)
  qFree_mkPure : ∀ {ι : Type} {T : OracleSpec ι} (tbl : OpQTbl O T),
    (∀ (p : AtomicPureOp), qFree tbl (mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true) →
    ∀ {Γ} (p : AtomicPureOp) (e : Expr O Γ (p.dom ℓ Pt)),
      qFree tbl (mkPure p e) = qFree tbl e
  liftE_mkPure_queries : ∀ {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T'),
    (∀ (p : AtomicPureOp), qFree tbl (mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true) →
    (∀ {Δ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)} (x : Expr O Δ u)
      (w : (withOpQ I Emb tbl stbl).Tag → ℕ) (ws : (withOpQ I Emb tbl stbl).smp.Samp → ℕ),
      qFree tbl x = true → (liftE I Emb tbl stbl x).queries w ws = 0) →
    ∀ (w : (withOpQ I Emb tbl stbl).Tag → ℕ) (ws : (withOpQ I Emb tbl stbl).smp.Samp → ℕ)
      {Γ} (p : AtomicPureOp) (e : Expr O Γ (p.dom ℓ Pt)),
      (liftE I Emb tbl stbl (mkPure p e)).queries w ws = (liftE I Emb tbl stbl e).queries w ws
  ops_mkPure : ∀ (P : O.Op → Prop),
    (∀ (p : AtomicPureOp), (p = .idKeySerialize ∨ p = .bytesCat 33 33) →
      ExprOps P (mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero))) →
    ∀ {Γ} (p : AtomicPureOp) (e : Expr O Γ (p.dom ℓ Pt)),
      (p = .idKeySerialize ∨ p = .bytesCat 33 33) → ExprOps P e → ExprOps P (mkPure p e)


theorem opLift_qFree {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} (tbl : OpQTbl O T) (o : O.Op)
    (h0 : qFree tbl (@Expr.op (atomicSig ℓ Pt) O [O.dom o] o (.var .zero)) = true)
    {Γ : List (Ty (atomicSig ℓ Pt))} (e : Expr O Γ (O.dom o)) :
    qFree tbl (@Expr.op (atomicSig ℓ Pt) O Γ o e) = qFree tbl e := by
  simp only [qFree, Bool.and_true] at h0; simp only [qFree, h0, Bool.true_and]

theorem opLift_liftE {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface (atomicSig ℓ Pt) T)
    (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (qz : ∀ {Δ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)} (x : Expr O Δ u)
      (w : (withOpQ I Emb tbl stbl).Tag → ℕ) (ws : (withOpQ I Emb tbl stbl).smp.Samp → ℕ),
      qFree tbl x = true → (liftE I Emb tbl stbl x).queries w ws = 0)
    (w : (withOpQ I Emb tbl stbl).Tag → ℕ) (ws : (withOpQ I Emb tbl stbl).smp.Samp → ℕ)
    (o : O.Op) (h0 : qFree tbl (@Expr.op (atomicSig ℓ Pt) O [O.dom o] o (.var .zero)) = true)
    {Γ : List (Ty (atomicSig ℓ Pt))} (e : Expr O Γ (O.dom o)) :
    (liftE I Emb tbl stbl (@Expr.op (atomicSig ℓ Pt) O Γ o e)).queries w ws =
      (liftE I Emb tbl stbl e).queries w ws := by
  simp only [qFree, Bool.and_true, Bool.not_eq_true'] at h0
  exact liftE_op_untabled_queries I Emb tbl stbl w ws (fun x hx => qz x w ws hx) o h0 e

@[expose] def pureOpLiftFs (ℓ : ℕ) (Pt : Type) (C : Crypto) (encT : Pt → PublicKey) :
    PureOpLift ℓ Pt (atomicFsOps ℓ Pt C encT) where
  mkPure p e := @Expr.op (atomicSig ℓ Pt) (atomicFsOps ℓ Pt C encT) _ (Sum.inl p) e
  eval_mkPure _ _ _ := rfl
  cost_mkPure _ _ := rfl
  renameM_mkPure _ _ _ := rfl
  qFree_mkPure tbl h0 _ p e := opLift_qFree tbl (Sum.inl p) (h0 p) e
  liftE_mkPure_queries I Emb tbl stbl h0 qz w ws _ p e :=
    opLift_liftE I Emb tbl stbl qz w ws (Sum.inl p) (h0 p) e
  ops_mkPure _ h0 _ p _ hp he := ⟨(h0 p hp).1, he⟩

@[expose] def pureOpLiftFig8 (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes) (encT : Pt → PublicKey)
    (lam : Pt := 0) :
    PureOpLift ℓ Pt (atomicFig8Ops ℓ Pt C Dh encPt encT lam) where
  mkPure p e :=
    @Expr.op (atomicSig ℓ Pt) (atomicFig8Ops ℓ Pt C Dh encPt encT lam) _ (Sum.inl (Sum.inl p)) e
  eval_mkPure _ _ _ := rfl
  cost_mkPure _ _ := rfl
  renameM_mkPure _ _ _ := rfl
  qFree_mkPure tbl h0 _ p e := opLift_qFree tbl (Sum.inl (Sum.inl p)) (h0 p) e
  liftE_mkPure_queries I Emb tbl stbl h0 qz w ws _ p e :=
    opLift_liftE I Emb tbl stbl qz w ws (Sum.inl (Sum.inl p)) (h0 p) e
  ops_mkPure _ h0 _ p _ hp he := ⟨(h0 p hp).1, he⟩

@[expose] def pureOpLiftSession (ℓ : ℕ) (Pt : Type) [DecidableEq Pt] [Zero Pt]
    (C : Crypto) (K : MlKem) (Dh : DHFun (BitVec 256) Pt) (encPt : Pt → Bytes)
    (encT : Pt → PublicKey) (decT : PublicKey → Option Pt) (lam : Pt := 0) :
    PureOpLift ℓ Pt (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) where
  mkPure p e :=
    @Expr.op (atomicSig ℓ Pt) (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) _
      (Sum.inl (Sum.inl (Sum.inl (Sum.inl p)))) e
  eval_mkPure _ _ _ := rfl
  cost_mkPure _ _ := rfl
  renameM_mkPure _ _ _ := rfl
  qFree_mkPure tbl h0 _ p e := opLift_qFree tbl (Sum.inl (Sum.inl (Sum.inl (Sum.inl p)))) (h0 p) e
  liftE_mkPure_queries I Emb tbl stbl h0 qz w ws _ p e :=
    opLift_liftE I Emb tbl stbl qz w ws (Sum.inl (Sum.inl (Sum.inl (Sum.inl p)))) (h0 p) e
  ops_mkPure _ h0 _ p _ hp he := ⟨(h0 p hp).1, he⟩

/-- Leaf dynamic identity-key expression (`false` = `idA`, `true` = `idB`). -/
@[expose] def dynIdKeyE {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {Γ : List (Ty (atomicSig ℓ Pt))} (isB : Bool) :
    Expr (dynExtOps O) Γ IdKey :=
  @Expr.op (atomicSig ℓ Pt) (dynExtOps O) Γ (Sum.inr (.idKey isB)) .unit

/-- Leaf dynamic `party : Party` identity-key expression (`.A` = `idA`, `.B` = `idB`). -/
@[expose] def dynPartyIdKeyE {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {Γ : List (Ty (atomicSig ℓ Pt))} : Party → Expr (dynExtOps O) Γ IdKey
  | .A => dynIdKeyE false
  | .B => dynIdKeyE true

/-- Leaf dynamic 66-byte `lIds` expression (`true` = odd epoch `1`, `false` = even epoch `0`). -/
@[expose] def dynLIds66E {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {Γ : List (Ty (atomicSig ℓ Pt))} (odd : Bool) :
    Expr (dynExtOps O) Γ (B 66) :=
  @Expr.op (atomicSig ℓ Pt) (dynExtOps O) Γ (Sum.inr (.lIds66 odd)) .unit

/-- Dynamic counterpart of `FsAtomicOps.lIdsExpr`. -/
@[expose] def dynLIdsExpr {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {Γ : List (Ty (atomicSig ℓ Pt))} (tE : Expr (dynExtOps O) Γ .nat) :
    Expr (dynExtOps O) Γ (B 66) :=
  .ite (.eqN (.modK 2 tE) (.nat 1)) (dynLIds66E true) (dynLIds66E false)

/-! ## 3. Static instantiation (`instDynExpr`, `instDynComp`, `instDynRed`, `instDynRed2`) -/

section InstDyn

/-- Instantiate `DynIdOp` nodes statically with concrete `(idA, idB)`. -/
@[expose] def instDynExpr {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} (L : PureOpLift ℓ Pt O)
    (idA idB : IdentityKey) :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
    Expr (dynExtOps O) Γ t → Expr O Γ t
  | _, _, .var v => .var v
  | _, _, .unit => .unit
  | _, _, .bool b => .bool b
  | _, _, .nat n => .nat n
  | _, _, .add a b => .add (instDynExpr L idA idB a) (instDynExpr L idA idB b)
  | _, _, .sub a b => .sub (instDynExpr L idA idB a) (instDynExpr L idA idB b)
  | _, _, .mulK k a => .mulK k (instDynExpr L idA idB a)
  | _, _, .divK k a => .divK k (instDynExpr L idA idB a)
  | _, _, .modK k a => .modK k (instDynExpr L idA idB a)
  | _, _, .lt a b => .lt (instDynExpr L idA idB a) (instDynExpr L idA idB b)
  | _, _, .eqN a b => .eqN (instDynExpr L idA idB a) (instDynExpr L idA idB b)
  | _, _, .not a => .not (instDynExpr L idA idB a)
  | _, _, .and a b => .and (instDynExpr L idA idB a) (instDynExpr L idA idB b)
  | _, _, .ite c a b =>
    .ite (instDynExpr L idA idB c) (instDynExpr L idA idB a) (instDynExpr L idA idB b)
  | _, _, .pair a b => .pair (instDynExpr L idA idB a) (instDynExpr L idA idB b)
  | _, _, .fst a => .fst (instDynExpr L idA idB a)
  | _, _, .snd a => .snd (instDynExpr L idA idB a)
  | _, _, .inl a => .inl (instDynExpr L idA idB a)
  | _, _, .inr a => .inr (instDynExpr L idA idB a)
  | _, _, .none => .none
  | _, _, .some a => .some (instDynExpr L idA idB a)
  | _, _, .caseOpt e n s =>
    .caseOpt (instDynExpr L idA idB e) (instDynExpr L idA idB n) (instDynExpr L idA idB s)
  | _, _, .caseSum e l r =>
    .caseSum (instDynExpr L idA idB e) (instDynExpr L idA idB l) (instDynExpr L idA idB r)
  | _, _, .letE e b => .letE (instDynExpr L idA idB e) (instDynExpr L idA idB b)
  | _, _, .op (Sum.inl o) a => .op o (instDynExpr L idA idB a)
  | _, _, .op (Sum.inr (.idKey isB)) a =>
    let ik := if isB then idB else idA
    L.mkPure .idKeyOfPbytes
      (L.mkPure (.pbytesLit 32 (vecU8 ik.publicKey.bytes)) (instDynExpr L idA idB a))
  | _, _, .op (Sum.inr (.lIds66 odd)) a =>
    L.mkPure (.bytesLit 66 (lIds (idsOf idA idB) (if odd then 1 else 0)).toList)
      (instDynExpr L idA idB a)
  | _, _, .nil => .nil
  | _, _, .cons x l => .cons (instDynExpr L idA idB x) (instDynExpr L idA idB l)
  | _, _, .len l => .len (instDynExpr L idA idB l)
  | _, _, .take n l => .take (instDynExpr L idA idB n) (instDynExpr L idA idB l)
  | _, _, .appendL K a b => .appendL K (instDynExpr L idA idB a) (instDynExpr L idA idB b)
  | _, _, .findB K l p => .findB K (instDynExpr L idA idB l) (instDynExpr L idA idB p)
  | _, _, .anyB K l p => .anyB K (instDynExpr L idA idB l) (instDynExpr L idA idB p)
  | _, _, .mapB K l f => .mapB K (instDynExpr L idA idB l) (instDynExpr L idA idB f)
  | _, _, .foldrB K l z f =>
    .foldrB K (instDynExpr L idA idB l) (instDynExpr L idA idB z) (instDynExpr L idA idB f)
  | _, _, .tconst a => .tconst (instDynExpr L idA idB a)
  | _, _, .tget m i => .tget (instDynExpr L idA idB m) (instDynExpr L idA idB i)
  | _, _, .tset m i a =>
    .tset (instDynExpr L idA idB m) (instDynExpr L idA idB i) (instDynExpr L idA idB a)

/-- Instantiate `DynIdOp` nodes across a monadic `Comp`. -/
@[expose] def instDynComp {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} (L : PureOpLift ℓ Pt O)
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} (idA idB : IdentityKey) :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
    Comp (dynExtOps O) I Γ t → Comp O I Γ t
  | _, _, .ret e => .ret (instDynExpr L idA idB e)
  | _, _, .bind c k => .bind (instDynComp L idA idB c) (instDynComp L idA idB k)
  | _, _, .ite b c d =>
    .ite (instDynExpr L idA idB b) (instDynComp L idA idB c) (instDynComp L idA idB d)
  | _, _, .caseOpt e n s =>
    .caseOpt (instDynExpr L idA idB e) (instDynComp L idA idB n) (instDynComp L idA idB s)
  | _, _, .caseSum e l r =>
    .caseSum (instDynExpr L idA idB e) (instDynComp L idA idB l) (instDynComp L idA idB r)
  | _, _, .sample s e => .sample s (instDynExpr L idA idB e)
  | _, _, .query g e => .query g (instDynExpr L idA idB e)
  | _, _, .iter n e body => .iter n (instDynExpr L idA idB e) (instDynComp L idA idB body)
  | _, _, .findM K l p => .findM K (instDynExpr L idA idB l) (instDynComp L idA idB p)
  | _, _, .anyM K l p => .anyM K (instDynExpr L idA idB l) (instDynComp L idA idB p)
  | _, _, .mapM K l f => .mapM K (instDynExpr L idA idB l) (instDynComp L idA idB f)
  | _, _, .consumeFirstM K l p mk =>
    .consumeFirstM K (instDynExpr L idA idB l) (instDynComp L idA idB p) (instDynExpr L idA idB mk)
  | _, _, .foldM K l z f =>
    .foldM K (instDynExpr L idA idB l) (instDynExpr L idA idB z) (instDynComp L idA idB f)

/-- Instantiate a 1-stage `CostedReduction` at `(idA, idB)`. -/
@[expose, reducible] def instDynRed {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} (L : PureOpLift ℓ Pt O)
    {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey)
    (R : CostedReduction (dynExtOps O) I G Cd rIn aIn aOut out) :
    CostedReduction O I G Cd rIn aIn aOut out where
  σ := R.σ
  init := instDynComp L idA idB R.init
  handle := instDynComp L idA idB R.handle
  finish := instDynComp L idA idB R.finish

/-- Instantiate a 2-stage `TwoStageCostedReduction` at `(idA, idB)`. -/
@[expose, reducible] def instDynRed2 {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} (L : PureOpLift ℓ Pt O)
    {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey)
    (R : TwoStageCostedReduction (dynExtOps O) I G Cd rIn aIn aOut ch rIn2 out) :
    TwoStageCostedReduction O I G Cd rIn aIn aOut ch rIn2 out where
  σ := R.σ
  π := R.π
  init := instDynComp L idA idB R.init
  handlePre := instDynComp L idA idB R.handlePre
  chDone := instDynComp L idA idB R.chDone
  resume := instDynComp L idA idB R.resume
  handlePost := instDynComp L idA idB R.handlePost
  finish := instDynComp L idA idB R.finish

@[simp] theorem instDynExpr_liftStaticE {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) (idA idB : IdentityKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)} (e : Expr O Γ t) :
    instDynExpr L idA idB (liftStaticE e) = e := by
  induction e <;> simp only [liftStaticE, instDynExpr, *]

@[simp] theorem instDynComp_liftStaticC {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (idA idB : IdentityKey) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp O I Γ t) :
    instDynComp L idA idB (liftStaticC c) = c := by
  induction c <;> simp only [liftStaticC, instDynComp, instDynExpr_liftStaticE, *]

@[simp] theorem instDynExpr_renameM {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) (idA idB : IdentityKey)
    {Γ Δ : List (Ty (atomicSig ℓ Pt))} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {t : Ty (atomicSig ℓ Pt)} (e : Expr (dynExtOps O) Γ t) :
    instDynExpr L idA idB (Expr.renameM ξ e) = Expr.renameM ξ (instDynExpr L idA idB e) := by
  induction e generalizing Δ with
  | op o a ih =>
    rcases o with o | (isB | odd)
    · simp only [Expr.renameM, instDynExpr, ih]
    · simp only [Expr.renameM, instDynExpr, ih, L.renameM_mkPure]
    · simp only [Expr.renameM, instDynExpr, ih, L.renameM_mkPure]
  | _ => simp only [Expr.renameM, instDynExpr, *]

@[simp] theorem instDynComp_renameM {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (idA idB : IdentityKey) {Γ Δ : List (Ty (atomicSig ℓ Pt))} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {t : Ty (atomicSig ℓ Pt)} (c : Comp (dynExtOps O) I Γ t) :
    instDynComp L idA idB (Comp.renameM ξ c) = Comp.renameM ξ (instDynComp L idA idB c) := by
  induction c generalizing Δ <;> simp only [Comp.renameM, instDynComp, instDynExpr_renameM, *]

private theorem vecU8_len32 (ik : IdentityKey) : (vecU8 ik.publicKey.bytes).length = 32 := by
  simp [vecU8, toU8, ik.publicKey.bytes.toList_length]

private theorem lIds_len66 (idOf : Party → IdentityKey) (t : ℕ) :
    (lIds idOf t).toList.length = 66 :=
  (lIds idOf t).toList_length

@[simp] theorem instDynExpr_cost {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) (idA idB : IdentityKey)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (dynExtOps O) Γ t) :
    (instDynExpr L idA idB e).cost = e.cost := by
  induction e with
  | op o a ih =>
    rcases o with o | (isB | odd)
    · simp only [instDynExpr, Expr.cost, dynExtOps, ih]
    · simp only [instDynExpr, L.cost_mkPure, AtomicPureOp.cost, PNat.val_ofNat, vecU8_len32,
        Expr.cost, dynExtOps, ih]
    · simp only [instDynExpr, L.cost_mkPure, AtomicPureOp.cost, PNat.val_ofNat, lIds_len66,
        Expr.cost, dynExtOps, ih]
  | _ => simp only [instDynExpr, Expr.cost, *]

@[simp] theorem instDynComp_cost {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (idA idB : IdentityKey) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I Γ t) :
    (instDynComp L idA idB c).cost = c.cost := by
  induction c <;> simp only [instDynComp, Comp.cost, instDynExpr_cost, *]

@[simp] theorem instDynComp_queries {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (idA idB : IdentityKey) (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I Γ t) :
    (instDynComp L idA idB c).queries w ws = c.queries w ws := by
  induction c <;> simp only [instDynComp, Comp.queries, *]

@[simp] theorem instDynRed_totalCost {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey)
    (R : CostedReduction (dynExtOps O) I G Cd rIn aIn aOut out) (q : ℕ) :
    (instDynRed L idA idB R).totalCost q = R.totalCost q := by
  unfold CostedReduction.totalCost instDynRed
  simp only [instDynComp_cost]

@[simp] theorem instDynRed_totalQueries {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι κ : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey)
    (R : CostedReduction (dynExtOps O) I G Cd rIn aIn aOut out)
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) (q : ℕ) :
    (instDynRed L idA idB R).totalQueries w ws q = R.totalQueries w ws q := by
  unfold CostedReduction.totalQueries instDynRed
  simp only [instDynComp_queries]

@[simp] theorem instDynRed2_totalCost {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι κ : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey)
    (R : TwoStageCostedReduction (dynExtOps O) I G Cd rIn aIn aOut ch rIn2 out)
    (q : ℕ) :
    (instDynRed2 L idA idB R).totalCost q = R.totalCost q := by
  unfold TwoStageCostedReduction.totalCost instDynRed2
  simp only [instDynComp_cost]

@[simp] theorem instDynRed2_totalQueries {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι κ : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey)
    (R : TwoStageCostedReduction (dynExtOps O) I G Cd rIn aIn aOut ch rIn2 out)
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) (q : ℕ) :
    (instDynRed2 L idA idB R).totalQueries w ws q = R.totalQueries w ws q := by
  unfold TwoStageCostedReduction.totalQueries instDynRed2
  simp only [instDynComp_queries]

end InstDyn

/-! ## 4. Bottom-of-context variable & environment helpers -/

section BotCtx

variable {S : Sig}

/-- Variable referencing the bottom-most element `u` of `Γ ++ [u]`. -/
@[expose, reducible] def botVar {u : Ty S} : (Γ : List (Ty S)) → Var (Γ ++ [u]) u
  | [] => .zero
  | _ :: Γ => .succ (botVar Γ)

/-- Weakening `Var Γ t → Var (Γ ++ [u]) t` preserving all existing binder depths. -/
@[expose, reducible] def wkBotVar {u : Ty S} :
    (Γ : List (Ty S)) → ∀ ⦃t : Ty S⦄, Var Γ t → Var (Γ ++ [u]) t
  | _ :: _, _, .zero => .zero
  | _ :: Γ, _, .succ v => .succ (wkBotVar Γ v)

/-- Concatenate two environments across `Γ ++ Δ`. -/
@[expose, reducible] def appendEnv : {Γ Δ : List (Ty S)} → Env Γ → Env Δ → Env (Γ ++ Δ)
  | [], _, .nil, ρ₂ => ρ₂
  | _ :: _, _, .cons x ρ₁, ρ₂ => .cons x (appendEnv ρ₁ ρ₂)

@[simp] theorem appendEnv_get_botVar {u : Ty S} :
    ∀ {Γ : List (Ty S)} (ρ : Env Γ) (z : u.denote),
      (appendEnv ρ (.cons z .nil)).get (botVar Γ) = z
  | [], .nil, _ => rfl
  | _ :: _, .cons _ ρ, z => appendEnv_get_botVar ρ z

@[simp] theorem appendEnv_get_wkBotVar {u : Ty S} :
    ∀ {Γ : List (Ty S)} (ρ : Env Γ) (z : u.denote) {t : Ty S} (v : Var Γ t),
      (appendEnv ρ (.cons z .nil)).get (wkBotVar Γ v) = ρ.get v
  | _ :: _, .cons _ _, _, _, .zero => rfl
  | _ :: _, .cons _ ρ, z, _, .succ v => appendEnv_get_wkBotVar ρ z v

end BotCtx

/-! ## 5. Dynamic elimination (`elimDynExpr`, `elimDynComp`, `elimDynRed`, `elimDynRed2`) -/

section ElimDyn

/-- Check whether `e` contains no `.lIds66` nodes (so `elimDynExpr` is `1×` cost-nonincreasing). -/
@[expose] def noLIdsE {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
    Expr (dynExtOps O) Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => true
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => noLIdsE a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .tget a b
  | _, _, .letE a b => noLIdsE a && noLIdsE b
  | _, _, .ite a b c | _, _, .caseOpt a b c | _, _, .caseSum a b c | _, _, .foldrB _ a b c
  | _, _, .tset a b c => noLIdsE a && noLIdsE b && noLIdsE c
  | _, _, .op (Sum.inl _) a => noLIdsE a
  | _, _, .op (Sum.inr (.idKey _)) a => noLIdsE a
  | _, _, .op (Sum.inr (.lIds66 _)) _ => false

/-- Check whether `c` contains no `.lIds66` nodes. -/
@[expose] def noLIdsC {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
    Comp (dynExtOps O) I Γ t → Bool
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => noLIdsE e
  | _, _, .bind c k => noLIdsC c && noLIdsC k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
    noLIdsE b && noLIdsC c && noLIdsC d
  | _, _, .iter _ e body | _, _, .findM _ e body | _, _, .anyM _ e body | _, _, .mapM _ e body =>
    noLIdsE e && noLIdsC body
  | _, _, .consumeFirstM _ l p mk => noLIdsE l && noLIdsC p && noLIdsE mk
  | _, _, .foldM _ l z f => noLIdsE l && noLIdsE z && noLIdsC f

/-- Eliminate `DynIdOp` nodes by reading `(idA, idB)` from `botVar` at the bottom of `Γ ++ [IdsT]`. -/
@[expose] def elimDynExpr {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} (L : PureOpLift ℓ Pt O) :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
    Expr (dynExtOps O) Γ t → Expr O (Γ ++ [IdsT ℓ Pt]) t
  | Γ, _, .var v => .var (wkBotVar Γ v)
  | _, _, .unit => .unit
  | _, _, .bool b => .bool b
  | _, _, .nat n => .nat n
  | _, _, .add a b => .add (elimDynExpr L a) (elimDynExpr L b)
  | _, _, .sub a b => .sub (elimDynExpr L a) (elimDynExpr L b)
  | _, _, .mulK k a => .mulK k (elimDynExpr L a)
  | _, _, .divK k a => .divK k (elimDynExpr L a)
  | _, _, .modK k a => .modK k (elimDynExpr L a)
  | _, _, .lt a b => .lt (elimDynExpr L a) (elimDynExpr L b)
  | _, _, .eqN a b => .eqN (elimDynExpr L a) (elimDynExpr L b)
  | _, _, .not a => .not (elimDynExpr L a)
  | _, _, .and a b => .and (elimDynExpr L a) (elimDynExpr L b)
  | _, _, .ite c a b => .ite (elimDynExpr L c) (elimDynExpr L a) (elimDynExpr L b)
  | _, _, .pair a b => .pair (elimDynExpr L a) (elimDynExpr L b)
  | _, _, .fst a => .fst (elimDynExpr L a)
  | _, _, .snd a => .snd (elimDynExpr L a)
  | _, _, .inl a => .inl (elimDynExpr L a)
  | _, _, .inr a => .inr (elimDynExpr L a)
  | _, _, .none => .none
  | _, _, .some a => .some (elimDynExpr L a)
  | _, _, .caseOpt e n s => .caseOpt (elimDynExpr L e) (elimDynExpr L n) (elimDynExpr L s)
  | _, _, .caseSum e l r => .caseSum (elimDynExpr L e) (elimDynExpr L l) (elimDynExpr L r)
  | _, _, .letE e b => .letE (elimDynExpr L e) (elimDynExpr L b)
  | _, _, .op (Sum.inl o) a => .op o (elimDynExpr L a)
  | Γ, _, .op (Sum.inr (.idKey isB)) a =>
    .letE (elimDynExpr L a)
      (if isB then .snd (.var (.succ (botVar Γ))) else .fst (.var (.succ (botVar Γ))))
  | Γ, _, .op (Sum.inr (.lIds66 odd)) a =>
    .letE (elimDynExpr L a)
      (let vIds : Expr O (.unit :: (Γ ++ [IdsT ℓ Pt])) (IdsT ℓ Pt) := .var (.succ (botVar Γ))
       let s1 := if odd then Expr.fst vIds else Expr.snd vIds
       let s2 := if odd then Expr.snd vIds else Expr.fst vIds
       L.mkPure (.bytesCat 33 33)
         (.pair (L.mkPure .idKeySerialize s1) (L.mkPure .idKeySerialize s2)))
  | _, _, .nil => .nil
  | _, _, .cons x l => .cons (elimDynExpr L x) (elimDynExpr L l)
  | _, _, .len l => .len (elimDynExpr L l)
  | _, _, .take n l => .take (elimDynExpr L n) (elimDynExpr L l)
  | _, _, .appendL K a b => .appendL K (elimDynExpr L a) (elimDynExpr L b)
  | _, _, .findB K l p => .findB K (elimDynExpr L l) (elimDynExpr L p)
  | _, _, .anyB K l p => .anyB K (elimDynExpr L l) (elimDynExpr L p)
  | _, _, .mapB K l f => .mapB K (elimDynExpr L l) (elimDynExpr L f)
  | _, _, .foldrB K l z f => .foldrB K (elimDynExpr L l) (elimDynExpr L z) (elimDynExpr L f)
  | _, _, .tconst a => .tconst (elimDynExpr L a)
  | _, _, .tget m i => .tget (elimDynExpr L m) (elimDynExpr L i)
  | _, _, .tset m i a => .tset (elimDynExpr L m) (elimDynExpr L i) (elimDynExpr L a)

/-- Eliminate `DynIdOp` nodes across a monadic `Comp`. -/
@[expose] def elimDynComp {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} (L : PureOpLift ℓ Pt O)
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T} :
    {Γ : List (Ty (atomicSig ℓ Pt))} → {t : Ty (atomicSig ℓ Pt)} →
    Comp (dynExtOps O) I Γ t → Comp O I (Γ ++ [IdsT ℓ Pt]) t
  | _, _, .ret e => .ret (elimDynExpr L e)
  | _, _, .bind c k => .bind (elimDynComp L c) (elimDynComp L k)
  | _, _, .ite b c d => .ite (elimDynExpr L b) (elimDynComp L c) (elimDynComp L d)
  | _, _, .caseOpt e n s => .caseOpt (elimDynExpr L e) (elimDynComp L n) (elimDynComp L s)
  | _, _, .caseSum e l r => .caseSum (elimDynExpr L e) (elimDynComp L l) (elimDynComp L r)
  | _, _, .sample s e => .sample s (elimDynExpr L e)
  | _, _, .query g e => .query g (elimDynExpr L e)
  | _, _, .iter n e body => .iter n (elimDynExpr L e) (elimDynComp L body)
  | _, _, .findM K l p => .findM K (elimDynExpr L l) (elimDynComp L p)
  | _, _, .anyM K l p => .anyM K (elimDynExpr L l) (elimDynComp L p)
  | _, _, .mapM K l f => .mapM K (elimDynExpr L l) (elimDynComp L f)
  | _, _, .consumeFirstM K l p mk =>
    .consumeFirstM K (elimDynExpr L l) (elimDynComp L p) (elimDynExpr L mk)
  | _, _, .foldM K l z f =>
    .foldM K (elimDynExpr L l) (elimDynExpr L z) (elimDynComp L f)

private theorem ofU8_toU8 (v : List (BitVec 8)) : ofU8 (toU8 v) = v := by
  induction v with
  | nil => rfl
  | cons b bs ih => exact congrArg (b :: ·) ih

private theorem idKey_ofPbytes_vecU8 (ik : IdentityKey) :
    (⟨⟨u8Vec 32 (vecU8 ik.publicKey.bytes)⟩⟩ : IdentityKey) = ik := by
  rcases ik with ⟨⟨v, hv⟩⟩
  congr 2
  apply Subtype.ext
  simp [u8Vec, vecU8, ofU8_toU8, CryptoVerification.E2E.fitVec, hv]

private theorem mkPure_bytesCat33_eval {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {Δ : List (Ty (atomicSig ℓ Pt))}
    (e : Expr O Δ (.prod (B 33) (B 33))) (ρ : Env Δ) :
    @Expr.eval (atomicSig ℓ Pt) O Δ (B 66) (L.mkPure (.bytesCat 33 33) e) ρ =
      (e.eval ρ).1 ++ (e.eval ρ).2 :=
  L.eval_mkPure (.bytesCat 33 33) e ρ

private theorem mkPure_bytesCat33_cost {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {Δ : List (Ty (atomicSig ℓ Pt))}
    (e : Expr O Δ (.prod (B 33) (B 33))) :
    @Expr.cost (atomicSig ℓ Pt) O Δ (B 66) (L.mkPure (.bytesCat 33 33) e) = e.cost + 66 :=
  L.cost_mkPure (.bytesCat 33 33) e

private theorem mkPure_bytesCat33_qFree {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι' : Type} {T' : OracleSpec ι'} (tbl : OpQTbl O T')
    (hPure : ∀ (p : AtomicPureOp), qFree tbl (L.mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true)
    {Δ : List (Ty (atomicSig ℓ Pt))} (e : Expr O Δ (.prod (B 33) (B 33))) :
    @qFree (atomicSig ℓ Pt) O ι' T' tbl Δ (B 66) (L.mkPure (.bytesCat 33 33) e) = qFree tbl e :=
  L.qFree_mkPure tbl hPure (.bytesCat 33 33) e

/-- **Core expression evaluation theorem**: evaluating `elimDynExpr L e` with `(idA, idB)` at the
bottom of `ρ` equals evaluating `instDynExpr L idA idB e` in `ρ`. -/
theorem elimDynExpr_eval {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} (L : PureOpLift ℓ Pt O)
    (idA idB : IdentityKey) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (dynExtOps O) Γ t) (ρ : Env Γ) :
    (elimDynExpr L e).eval (appendEnv ρ (.cons (idA, idB) .nil)) =
      (instDynExpr L idA idB e).eval ρ := by
  induction e with
  | var v => exact appendEnv_get_wkBotVar (u := IdsT ℓ Pt) ρ (idA, idB) v
  | caseOpt e _ _ ihe ihn ihs =>
    simp only [elimDynExpr, instDynExpr, Expr.eval, ihe ρ]
    cases (instDynExpr L idA idB e).eval ρ with
    | none => exact ihn ρ | some x => exact ihs (.cons x ρ)
  | caseSum e _ _ ihe ihl ihr =>
    simp only [elimDynExpr, instDynExpr, Expr.eval, ihe ρ]
    cases (instDynExpr L idA idB e).eval ρ with
    | inl x => exact ihl (.cons x ρ) | inr y => exact ihr (.cons y ρ)
  | letE e _ ihe ihb =>
    simp only [elimDynExpr, instDynExpr, Expr.eval, ihe ρ]
    exact ihb (.cons ((instDynExpr L idA idB e).eval ρ) ρ)
  | op o _ iha =>
    rcases o with o | (isB | odd)
    · exact congrArg (O.eval o) (iha ρ)
    · dsimp only [elimDynExpr, instDynExpr, Expr.eval]
      rw [L.eval_mkPure, L.eval_mkPure]; dsimp only [AtomicPureOp.eval]; rw [idKey_ofPbytes_vecU8]
      cases isB <;> simp only [↓reduceIte, Bool.false_eq_true, Expr.eval, Env.get, appendEnv_get_botVar]
    · dsimp only [elimDynExpr, instDynExpr, Expr.eval]
      cases odd <;>
        simp only [↓reduceIte, Bool.false_eq_true, mkPure_bytesCat33_eval, L.eval_mkPure,
          Expr.eval, Env.get, AtomicPureOp.eval, appendEnv_get_botVar] <;> rfl
  | findB _ _ _ ihl ihp | anyB _ _ _ ihl ihp | mapB _ _ _ ihl ihp =>
    dsimp only [elimDynExpr, instDynExpr, Expr.eval]
    rw [ihl ρ]; congr 1; funext x; exact ihp (.cons x ρ)
  | foldrB _ _ _ _ ihl ihz ihf =>
    dsimp only [elimDynExpr, instDynExpr, Expr.eval]
    rw [ihl ρ, ihz ρ]; congr 1; funext x acc; exact ihf (.cons x (.cons acc ρ))
  | _ => simp only [elimDynExpr, instDynExpr, Expr.eval, *]

/-- **Core computation evaluation theorem**: evaluating `elimDynComp L c` with `(idA, idB)` at the
bottom of `ρ` equals evaluating `instDynComp L idA idB c` in `ρ`. -/
theorem elimDynComp_eval {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} (L : PureOpLift ℓ Pt O)
    {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (idA idB : IdentityKey) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I Γ t) (ρ : Env Γ) :
    (elimDynComp L c).eval (appendEnv ρ (.cons (idA, idB) .nil)) =
      (instDynComp L idA idB c).eval ρ := by
  induction c with
  | ret e | sample _ e | query _ e =>
    dsimp only [elimDynComp, instDynComp, Comp.eval]; rw [elimDynExpr_eval L idA idB e ρ]
  | bind _ _ ihc ihk =>
    simp only [elimDynComp, instDynComp, Comp.eval, ihc ρ]
    exact bind_congr fun x => ihk (.cons x ρ)
  | ite b _ _ ihc ihd =>
    simp only [elimDynComp, instDynComp, Comp.eval, elimDynExpr_eval L idA idB b ρ]
    split_ifs <;> [exact ihc ρ; exact ihd ρ]
  | caseOpt e _ _ ihn ihs =>
    simp only [elimDynComp, instDynComp, Comp.eval, elimDynExpr_eval L idA idB e ρ]
    cases (instDynExpr L idA idB e).eval ρ with
    | none => exact ihn ρ | some x => exact ihs (.cons x ρ)
  | caseSum e _ _ ihl ihr =>
    simp only [elimDynComp, instDynComp, Comp.eval, elimDynExpr_eval L idA idB e ρ]
    cases (instDynExpr L idA idB e).eval ρ with
    | inl x => exact ihl (.cons x ρ) | inr y => exact ihr (.cons y ρ)
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
    dsimp only [elimDynComp, instDynComp, Comp.eval]
    rw [elimDynExpr_eval L idA idB e ρ]; congr 1; funext x; exact ih (.cons x ρ)
  | consumeFirstM _ l _ mk ih =>
    dsimp only [elimDynComp, instDynComp, Comp.eval]
    rw [elimDynExpr_eval L idA idB l ρ]; congr 1
    · funext x; exact ih (.cons x ρ)
    · funext x; exact elimDynExpr_eval L idA idB mk (.cons x ρ)
  | foldM _ l z _ ih =>
    dsimp only [elimDynComp, instDynComp, Comp.eval]
    rw [elimDynExpr_eval L idA idB l ρ, elimDynExpr_eval L idA idB z ρ]
    congr 1; funext x acc; exact ih (.cons x (.cons acc ρ))

private theorem mul_two_step_le {K a b : ℕ} (h : a ≤ 2 * b) : K * (a + 1) ≤ 2 * (K * (b + 1)) := by
  have := Nat.mul_le_mul_left K (show a + 1 ≤ 2 * (b + 1) by bound_solve)
  rwa [Nat.mul_left_comm K 2] at this

/-- Exact `1×` step-cost nonincrease on `.lIds66`-free expressions. -/
theorem elimDynExpr_cost_le_of_noLIds {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (dynExtOps O) Γ t) (h : noLIdsE e = true) :
    (elimDynExpr L e).cost ≤ e.cost := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => simp [elimDynExpr, Expr.cost]
  | ite _ _ _ ih1 ih2 ih3 | caseOpt _ _ _ ih1 ih2 ih3 | caseSum _ _ _ ih1 ih2 ih3 =>
    simp only [noLIdsE, Bool.and_eq_true] at h
    have := ih1 h.1.1; have hmx := max_le_max (ih2 h.1.2) (ih3 h.2)
    simp only [elimDynExpr, Expr.cost]; bound_solve
  | findB K _ _ ih1 ih2 | anyB K _ _ ih1 ih2 | mapB K _ _ ih1 ih2 =>
    simp only [noLIdsE, Bool.and_eq_true] at h
    have := ih1 h.1; have hm := Nat.mul_le_mul_left K (Nat.add_le_add_right (ih2 h.2) 1)
    simp only [elimDynExpr, Expr.cost]; bound_solve
  | foldrB K _ _ _ ih1 ih2 ih3 =>
    simp only [noLIdsE, Bool.and_eq_true] at h
    have := ih1 h.1.1; have := ih2 h.1.2
    have hm := Nat.mul_le_mul_left K (Nat.add_le_add_right (ih3 h.2) 1)
    simp only [elimDynExpr, Expr.cost]; bound_solve
  | tset _ _ _ ih1 ih2 ih3 =>
    simp only [noLIdsE, Bool.and_eq_true] at h
    have := ih1 h.1.1; have := ih2 h.1.2; have := ih3 h.2
    simp only [elimDynExpr, Expr.cost]; bound_solve
  | op o _ ih =>
    rcases o with o | (isB | _)
    · simp only [noLIdsE] at h; have := ih h; simp only [elimDynExpr, Expr.cost, dynExtOps]; bound_solve
    · simp only [noLIdsE] at h; have := ih h
      cases isB <;> simp only [elimDynExpr, ↓reduceIte, Bool.false_eq_true, Expr.cost, dynExtOps] <;> bound_solve
    · exact nomatch h
  | add _ _ ih1 ih2 | sub _ _ ih1 ih2 | lt _ _ ih1 ih2 | eqN _ _ ih1 ih2 | and _ _ ih1 ih2
  | pair _ _ ih1 ih2 | cons _ _ ih1 ih2 | take _ _ ih1 ih2 | appendL _ _ _ ih1 ih2
  | tget _ _ ih1 ih2 | letE _ _ ih1 ih2 =>
    simp only [noLIdsE, Bool.and_eq_true] at h; have := ih1 h.1; have := ih2 h.2
    simp only [elimDynExpr, Expr.cost]; bound_solve
  | _ =>
    simp only [noLIdsE] at h; simp only [elimDynExpr, Expr.cost]
    all_goals first | bound_solve | (have := ‹_ → _› h; bound_solve)

/-- Exact `1×` step-cost nonincrease on `.lIds66`-free computations. -/
theorem elimDynComp_cost_le_of_noLIds {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I Γ t) (h : noLIdsC c = true) :
    (elimDynComp L c).cost ≤ c.cost := by
  induction c with
  | ret e | sample _ e | query _ e =>
    have := elimDynExpr_cost_le_of_noLIds L e h; simp only [elimDynComp, Comp.cost]; bound_solve
  | bind _ _ ih1 ih2 =>
    simp only [noLIdsC, Bool.and_eq_true] at h; have := ih1 h.1; have := ih2 h.2
    simp only [elimDynComp, Comp.cost]; bound_solve
  | ite b _ _ ih1 ih2 | caseOpt b _ _ ih1 ih2 | caseSum b _ _ ih1 ih2 =>
    simp only [noLIdsC, Bool.and_eq_true] at h
    have hb := elimDynExpr_cost_le_of_noLIds L b h.1.1
    have hmx := max_le_max (ih1 h.1.2) (ih2 h.2); simp only [elimDynComp, Comp.cost]; bound_solve
  | iter K e _ ih | findM K e _ ih | anyM K e _ ih | mapM K e _ ih =>
    simp only [noLIdsC, Bool.and_eq_true] at h
    have he := elimDynExpr_cost_le_of_noLIds L e h.1
    have hm := Nat.mul_le_mul_left K (Nat.add_le_add_right (ih h.2) 1)
    simp only [elimDynComp, Comp.cost]; bound_solve
  | consumeFirstM K l _ mk ih =>
    simp only [noLIdsC, Bool.and_eq_true] at h
    have hl := elimDynExpr_cost_le_of_noLIds L l h.1.1
    have hmk := elimDynExpr_cost_le_of_noLIds L mk h.2
    have hm := Nat.mul_le_mul_left K (Nat.add_le_add_right (Nat.add_le_add (ih h.1.2) hmk) 1)
    simp only [elimDynComp, Comp.cost]; bound_solve
  | foldM K l z _ ih =>
    simp only [noLIdsC, Bool.and_eq_true] at h
    have hl := elimDynExpr_cost_le_of_noLIds L l h.1.1
    have hz := elimDynExpr_cost_le_of_noLIds L z h.1.2
    have hm := Nat.mul_le_mul_left K (Nat.add_le_add_right (ih h.2) 1)
    simp only [elimDynComp, Comp.cost]; bound_solve

/-- Unconditional `2×` step-cost bound on all expressions (including `.lIds66` in `lWireRed`). -/
theorem elimDynExpr_cost_le_two {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (dynExtOps O) Γ t) :
    (elimDynExpr L e).cost ≤ 2 * e.cost := by
  induction e with
  | ite _ a b ih1 ih2 ih3 | caseOpt _ a b ih1 ih2 ih3 | caseSum _ a b ih1 ih2 ih3 =>
    have hmx : max (elimDynExpr L a).cost (elimDynExpr L b).cost ≤ 2 * max a.cost b.cost :=
      max_le (ih2.trans (Nat.mul_le_mul_left 2 (le_max_left _ _)))
        (ih3.trans (Nat.mul_le_mul_left 2 (le_max_right _ _)))
    simp only [elimDynExpr, Expr.cost]; bound_solve
  | findB K _ _ ih1 ih2 | anyB K _ _ ih1 ih2 | mapB K _ _ ih1 ih2 =>
    have hm := mul_two_step_le (K := K) ih2; simp only [elimDynExpr, Expr.cost]; bound_solve
  | foldrB K _ _ _ ih1 ih2 ih3 =>
    have hm := mul_two_step_le (K := K) ih3; simp only [elimDynExpr, Expr.cost]; bound_solve
  | op o _ ih =>
    rcases o with o | (isB | odd)
    · simp only [elimDynExpr, Expr.cost, dynExtOps]; bound_solve
    · cases isB <;>
        simp only [elimDynExpr, ↓reduceIte, Bool.false_eq_true, Expr.cost, dynExtOps] <;> bound_solve
    · cases odd <;>
        simp only [elimDynExpr, ↓reduceIte, Bool.false_eq_true, Expr.cost, mkPure_bytesCat33_cost,
          L.cost_mkPure, AtomicPureOp.cost, dynExtOps] <;> bound_solve
  | _ => simp only [elimDynExpr, Expr.cost]; bound_solve

/-- Unconditional `2×` step-cost bound on all computations. -/
theorem elimDynComp_cost_le_two {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I Γ t) :
    (elimDynComp L c).cost ≤ 2 * c.cost := by
  induction c with
  | ret e | sample _ e | query _ e =>
    have := elimDynExpr_cost_le_two L e; simp only [elimDynComp, Comp.cost]; bound_solve
  | bind _ _ ih1 ih2 => simp only [elimDynComp, Comp.cost]; bound_solve
  | ite b c d ih1 ih2 | caseOpt b c d ih1 ih2 | caseSum b c d ih1 ih2 =>
    have hb := elimDynExpr_cost_le_two L b
    have hmx : max (elimDynComp L c).cost (elimDynComp L d).cost ≤ 2 * max c.cost d.cost :=
      max_le (ih1.trans (Nat.mul_le_mul_left 2 (le_max_left _ _)))
        (ih2.trans (Nat.mul_le_mul_left 2 (le_max_right _ _)))
    simp only [elimDynComp, Comp.cost]; bound_solve
  | iter K e _ ih | findM K e _ ih | anyM K e _ ih | mapM K e _ ih =>
    have he := elimDynExpr_cost_le_two L e; have hm := mul_two_step_le (K := K) ih
    simp only [elimDynComp, Comp.cost]; bound_solve
  | consumeFirstM K l p mk ih =>
    have hl := elimDynExpr_cost_le_two L l; have hmk := elimDynExpr_cost_le_two L mk
    have hm := mul_two_step_le (K := K)
      (show (elimDynComp L p).cost + (elimDynExpr L mk).cost ≤ 2 * (p.cost + mk.cost) by bound_solve)
    simp only [elimDynComp, Comp.cost]; bound_solve
  | foldM K l z _ ih =>
    have hl := elimDynExpr_cost_le_two L l; have hz := elimDynExpr_cost_le_two L z
    have hm := mul_two_step_le (K := K) ih; simp only [elimDynComp, Comp.cost]; bound_solve

@[simp] theorem elimDynComp_queries {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I Γ t) :
    (elimDynComp L c).queries w ws = c.queries w ws := by
  induction c <;> simp only [elimDynComp, Comp.queries, *]

/-- `qFree` invariance between `elimDynExpr` and `instDynExpr` whenever `tbl` does not table
`AtomicPureOp`s (`fsTbl` and `sessTblL`). -/
theorem qFree_elimDynExpr_eq {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι' : Type} {T' : OracleSpec ι'} (tbl : OpQTbl O T')
    (hPure : ∀ (p : AtomicPureOp), qFree tbl (L.mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true)
    (idA idB : IdentityKey) {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (dynExtOps O) Γ t) :
    qFree tbl (elimDynExpr L e) = qFree tbl (instDynExpr L idA idB e) := by
  induction e with
  | op o a ih =>
    rcases o with o | (isB | odd)
    · simp only [elimDynExpr, instDynExpr, qFree, ih]
    · cases isB <;>
        simp only [elimDynExpr, instDynExpr, ↓reduceIte, Bool.false_eq_true,
          L.qFree_mkPure tbl hPure, qFree, Bool.and_true, ih]
    · cases odd <;>
        simp only [elimDynExpr, instDynExpr, ↓reduceIte, Bool.false_eq_true,
          mkPure_bytesCat33_qFree L tbl hPure, L.qFree_mkPure tbl hPure, qFree, Bool.and_true, ih]
  | _ => simp only [elimDynExpr, instDynExpr, qFree, *]

private theorem comp_renameM_queries_eq {S : Sig} {O' : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S}
    (c : Comp O' I Γ t) (w : I.Tag → ℕ) (ws : I.smp.Samp → ℕ) :
    (Comp.renameM ξ c).queries w ws = c.queries w ws := by
  induction c generalizing Δ <;> simp only [Comp.renameM, Comp.queries, *]

private theorem guardQ_queries_congr {S : Sig} {O' : Ops S} {ι₀ ι' : Type} {T₀ : OracleSpec ι₀}
    {I' : Iface S T₀} {T' : OracleSpec ι'} (tbl : OpQTbl O' T')
    (w : I'.Tag → ℕ) (ws : I'.smp.Samp → ℕ)
    {Γ₁ Γ₂ : List (Ty S)} {t : Ty S}
    (e₁ : Expr O' Γ₁ t) (e₂ : Expr O' Γ₂ t)
    (c₁ : Comp O' I' Γ₁ t) (c₂ : Comp O' I' Γ₂ t)
    (hq : qFree tbl e₁ = qFree tbl e₂)
    (hc : c₁.queries w ws = c₂.queries w ws) :
    (guardQ tbl e₁ c₁).queries w ws = (guardQ tbl e₂ c₂).queries w ws := by
  simp only [guardQ, hq]
  split_ifs <;> simp only [Comp.queries, hc]

private theorem liftE_qFree_queries_zero {S : Sig} {O' : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T')
    (tbl : OpQTbl O' T') (stbl : SampQTbl I T')
    (w : (withOpQ I Emb tbl stbl).Tag → ℕ) (ws : (withOpQ I Emb tbl stbl).smp.Samp → ℕ)
    {Δ : List (Ty S)} {u : Ty S} (x : Expr O' Δ u) (hx : qFree tbl x = true) :
    (liftE I Emb tbl stbl x).queries w ws = 0 := by
  cases x with
  | op o b =>
    have hq' : qFree tbl (.op o b) = true := hx
    simp only [qFree, Bool.and_eq_true, Bool.not_eq_true'] at hx
    simp only [liftE, hx.1, Bool.false_eq_true, ↓reduceDIte, guardQ, hq', ↓reduceIte, Comp.queries]
  | _ =>
    simp only [liftE, guardQ, hx, ↓reduceIte, Comp.queries]

private theorem liftE_letE_qFree_rhs_queries {S : Sig} {O' : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T')
    (tbl : OpQTbl O' T') (stbl : SampQTbl I T')
    (w : (withOpQ I Emb tbl stbl).Tag → ℕ) (ws : (withOpQ I Emb tbl stbl).smp.Samp → ℕ)
    {Δ : List (Ty S)} {u v : Ty S} (x : Expr O' Δ u) (y : Expr O' (u :: Δ) v)
    (hy : qFree tbl y = true) :
    (liftE I Emb tbl stbl (.letE x y)).queries w ws = (liftE I Emb tbl stbl x).queries w ws := by
  simp only [liftE, guardQ, qFree, hy, Bool.and_true]
  by_cases hx : qFree tbl x = true
  · simp only [hx, ↓reduceIte, Comp.queries, liftE_qFree_queries_zero I Emb tbl stbl w ws x hx]
  · simp only [hx, Bool.false_eq_true, ↓reduceIte, Comp.queries,
      liftE_qFree_queries_zero I Emb tbl stbl w ws y hy, Nat.add_zero]

/-- Exact query-count equality after `liftE` for any query weight `w` and sampler weight `ws`. -/
theorem liftE_elimDynExpr_queries_eq {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (hPure : ∀ (p : AtomicPureOp), qFree tbl (L.mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true)
    (idA idB : IdentityKey) (w : (withOpQ I Emb tbl stbl).Tag → ℕ) (ws : (withOpQ I Emb tbl stbl).smp.Samp → ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (e : Expr (dynExtOps O) Γ t) :
    (liftE I Emb tbl stbl (elimDynExpr L e)).queries w ws =
      (liftE I Emb tbl stbl (instDynExpr L idA idB e)).queries w ws := by
  have qz := fun {Δ : List (Ty (atomicSig ℓ Pt))} {u : Ty (atomicSig ℓ Pt)} (x : Expr O Δ u)
      (w' : (withOpQ I Emb tbl stbl).Tag → ℕ) (ws' : (withOpQ I Emb tbl stbl).smp.Samp → ℕ) (hx : qFree tbl x = true) =>
    liftE_qFree_queries_zero I Emb tbl stbl w' ws' x hx
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o _ iha =>
    rcases o with o | (isB | odd)
    · dsimp only [elimDynExpr, instDynExpr, liftE]
      by_cases ho : (tbl o).isSome = true
      · simp only [ho, ↓reduceDIte, Comp.queries, iha]
      · simp only [ho, Bool.false_eq_true, ↓reduceDIte]
        exact guardQ_queries_congr tbl w ws _ _ _ _
          (by simp only [qFree, qFree_elimDynExpr_eq L tbl hPure idA idB]) (by simp only [Comp.queries, iha])
    · dsimp only [elimDynExpr, instDynExpr]
      rw [L.liftE_mkPure_queries I Emb tbl stbl hPure qz w ws,
          L.liftE_mkPure_queries I Emb tbl stbl hPure qz w ws, ← iha]
      exact liftE_letE_qFree_rhs_queries I Emb tbl stbl w ws _ _
        (by cases isB <;> simp only [↓reduceIte, Bool.false_eq_true, qFree])
    · dsimp only [elimDynExpr, instDynExpr]
      rw [L.liftE_mkPure_queries I Emb tbl stbl hPure qz w ws, ← iha]
      exact liftE_letE_qFree_rhs_queries I Emb tbl stbl w ws _ _
        (by cases odd <;> simp only [↓reduceIte, Bool.false_eq_true, mkPure_bytesCat33_qFree L tbl hPure,
          L.qFree_mkPure tbl hPure, qFree, Bool.and_true])
  | _ =>
    dsimp only [elimDynExpr, instDynExpr, liftE]
    exact guardQ_queries_congr tbl w ws _ _ _ _
      (by simp only [qFree, qFree_elimDynExpr_eq L tbl hPure idA idB])
      (by simp only [Comp.queries, Comp.wk1, Comp.wk2, comp_renameM_queries_eq, *])

/-- Exact query-count equality after `liftC` for any query weight `w` and sampler weight `ws`. -/
theorem liftC_elimDynComp_queries_eq {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι ι' : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (hPure : ∀ (p : AtomicPureOp), qFree tbl (L.mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true)
    (idA idB : IdentityKey) (w : (withOpQ I Emb tbl stbl).Tag → ℕ) (ws : (withOpQ I Emb tbl stbl).smp.Samp → ℕ)
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I Γ t) :
    (liftC I Emb tbl stbl (elimDynComp L c)).queries w ws =
      (liftC I Emb tbl stbl (instDynComp L idA idB c)).queries w ws := by
  induction c <;> (
    simp only [elimDynComp, instDynComp, liftC, qFree_elimDynExpr_eq L tbl hPure idA idB]
    try split_ifs
    all_goals simp only [Bool.false_eq_true, ↓reduceIte, Comp.queries, Comp.wk1,
      comp_renameM_queries_eq, liftE_elimDynExpr_queries_eq L I Emb tbl stbl hPure idA idB w ws, *])

/-- Operator-predicate preservation for `elimDynExpr`. -/
theorem exprOps_elimDynExpr {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {P : O.Op → Prop}
    (hPure : ∀ (p : AtomicPureOp), (p = .idKeySerialize ∨ p = .bytesCat 33 33) →
      ExprOps P (L.mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {e : Expr (dynExtOps O) Γ t}
    (he : ExprOps (Sum.elim P (fun _ => True)) e) :
    ExprOps P (elimDynExpr L e) := by
  induction e with
  | op o _ ih =>
    rcases o with o | (isB | odd)
    · exact ⟨he.1, ih he.2⟩
    · cases isB <;> exact ⟨ih he.2, trivial⟩
    · cases odd <;>
        exact ⟨ih he.2, L.ops_mkPure P hPure (.bytesCat 33 33) _ (Or.inr rfl)
          ⟨L.ops_mkPure P hPure .idKeySerialize _ (Or.inl rfl) trivial,
           L.ops_mkPure P hPure .idKeySerialize _ (Or.inl rfl) trivial⟩⟩
  | _ =>
    dsimp only [elimDynExpr, ExprOps] at he ⊢
    repeat' constructor
    all_goals first
      | trivial | (apply_assumption; exact he) | (apply_assumption; exact he.1)
      | (apply_assumption; exact he.2) | (apply_assumption; exact he.2.1)
      | (apply_assumption; exact he.2.2)

/-- Operator-predicate preservation for `elimDynComp`. -/
theorem compOps_elimDynComp {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {P : O.Op → Prop}
    (hPure : ∀ (p : AtomicPureOp), (p = .idKeySerialize ∨ p = .bytesCat 33 33) →
      ExprOps P (L.mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)))
    {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    {c : Comp (dynExtOps O) I Γ t}
    (hc : CompOps (Sum.elim P (fun _ => True)) c) :
    CompOps P (elimDynComp L c) := by
  induction c with
  | ret _ | sample _ _ | query _ _ => exact exprOps_elimDynExpr L hPure hc
  | bind _ _ ih1 ih2 => exact ⟨ih1 hc.1, ih2 hc.2⟩
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    exact ⟨exprOps_elimDynExpr L hPure hc.1, ih1 hc.2.1, ih2 hc.2.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih =>
    exact ⟨exprOps_elimDynExpr L hPure hc.1, ih hc.2⟩
  | consumeFirstM _ _ _ _ ih =>
    exact ⟨exprOps_elimDynExpr L hPure hc.1, ih hc.2.1, exprOps_elimDynExpr L hPure hc.2.2⟩
  | foldM _ _ _ _ ih =>
    exact ⟨exprOps_elimDynExpr L hPure hc.1, exprOps_elimDynExpr L hPure hc.2.1, ih hc.2.2⟩

/-- `QueriesIn` invariance for `elimDynComp`. -/
theorem queriesIn_elimDynComp {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {U : I.Tag → Prop} {Γ : List (Ty (atomicSig ℓ Pt))} {t : Ty (atomicSig ℓ Pt)}
    (c : Comp (dynExtOps O) I Γ t) :
    QueriesIn U (elimDynComp L c) ↔ QueriesIn U c := by
  induction c <;> simp only [elimDynComp, QueriesIn, *]

/-! ### Phase environment wrappers -/

@[expose] def ren2 {S : Sig} {a b : Ty S} {Γ : List (Ty S)} :
    ∀ ⦃u⦄, Var [a, b] u → Var (a :: b :: Γ) u
  | _, .zero => .zero
  | _, .succ .zero => .succ .zero

@[expose] def ren3 {S : Sig} {a b c : Ty S} {Γ : List (Ty S)} :
    ∀ ⦃u⦄, Var [a, b, c] u → Var (a :: b :: c :: Γ) u
  | _, .zero => .zero
  | _, .succ .zero => .succ .zero
  | _, .succ (.succ .zero) => .succ (.succ .zero)

@[expose] def ren4 {S : Sig} {a b c d : Ty S} {Γ : List (Ty S)} :
    ∀ ⦃u⦄, Var [a, b, c, d] u → Var (a :: b :: c :: d :: Γ) u
  | _, .zero => .zero
  | _, .succ .zero => .succ .zero
  | _, .succ (.succ .zero) => .succ (.succ .zero)
  | _, .succ (.succ (.succ .zero)) => .succ (.succ (.succ .zero))

private theorem comp_renameM_eval_gen {S : Sig} {O' : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {Γ Δ : List (Ty S)} {ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u} {t : Ty S}
    (c : Comp O' I Γ t) {ρ₁ : Env Γ} {ρ₂ : Env Δ}
    (hξ : ∀ ⦃u⦄ (v : Var Γ u), ρ₂.get (ξ v) = ρ₁.get v) :
    (Comp.renameM ξ c).eval ρ₂ = c.eval ρ₁ := by
  induction c generalizing Δ with
  | ret e | sample _ e | query _ e =>
    dsimp only [Comp.renameM, Comp.eval]; rw [Expr.renameM_eval e hξ]
  | bind _ _ ihc ihk =>
    simp only [Comp.renameM, Comp.eval, ihc hξ]; exact bind_congr fun x => ihk (get_liftRen hξ x)
  | ite b _ _ ihc ihd =>
    simp only [Comp.renameM, Comp.eval, Expr.renameM_eval b hξ]
    split_ifs <;> [exact ihc hξ; exact ihd hξ]
  | caseOpt e _ _ ihn ihs =>
    simp only [Comp.renameM, Comp.eval, Expr.renameM_eval e hξ]
    cases e.eval ρ₁ with | none => exact ihn hξ | some x => exact ihs (get_liftRen hξ x)
  | caseSum e _ _ ihl ihr =>
    simp only [Comp.renameM, Comp.eval, Expr.renameM_eval e hξ]
    cases e.eval ρ₁ with | inl x => exact ihl (get_liftRen hξ x) | inr y => exact ihr (get_liftRen hξ y)
  | iter _ e _ ih | findM _ e _ ih | anyM _ e _ ih | mapM _ e _ ih =>
    dsimp only [Comp.renameM, Comp.eval]
    rw [Expr.renameM_eval e hξ]; congr 1; funext x; exact ih (get_liftRen hξ x)
  | consumeFirstM _ l _ mk ih =>
    dsimp only [Comp.renameM, Comp.eval]
    rw [Expr.renameM_eval l hξ]; congr 1
    · funext x; exact ih (get_liftRen hξ x)
    · funext x; exact Expr.renameM_eval mk (get_liftRen hξ x)
  | foldM _ l z _ ih =>
    dsimp only [Comp.renameM, Comp.eval]
    rw [Expr.renameM_eval l hξ, Expr.renameM_eval z hξ]
    congr 1; funext x acc; exact ih (get_liftRen (get_liftRen hξ acc) x)

/-- Eliminate `DynIdOp` across a 1-stage `CostedReduction`, augmenting `rIn` to `IdsT × rIn` and
`σ` to `R.σ × IdsT`. -/
@[expose, reducible] def elimDynRed {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} (L : PureOpLift ℓ Pt O)
    {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (dynExtOps O) I G Cd rIn aIn aOut out) :
    CostedReduction O I G Cd (dynInTy rIn) aIn aOut out where
  σ := .prod R.σ (IdsT ℓ Pt)
  init :=
    .bind (.ret (.fst .v0))
      (.bind (.ret (.snd .v1))
        (.bind (Comp.renameM ren2 (elimDynComp L R.init))
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v2)))))
  handle :=
    .bind (.ret (.snd .v0))
      (.bind (.ret .v2)
        (.bind (.ret (.fst .v2))
          (.bind (Comp.renameM ren3 (elimDynComp L R.handle))
            (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v3))))))
  finish :=
    .bind (.ret (.snd .v0))
      (.bind (.ret .v2)
        (.bind (.ret (.fst .v2))
          (Comp.renameM ren3 (elimDynComp L R.finish))))

/-- Eliminate `DynIdOp` across a 2-stage `TwoStageCostedReduction`, augmenting `rIn` to
`IdsT × rIn` and `σ` to `R.σ × IdsT` while keeping `π := R.π` unchanged. -/
@[expose, reducible] def elimDynRed2 {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} (L : PureOpLift ℓ Pt O)
    {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)}
    (R : TwoStageCostedReduction (dynExtOps O) I G Cd rIn aIn aOut ch rIn2 out) :
    TwoStageCostedReduction O I G Cd (dynInTy rIn) aIn aOut ch rIn2 out where
  σ := .prod R.σ (IdsT ℓ Pt)
  π := R.π
  init :=
    .bind (.ret (.fst .v0))
      (.bind (.ret (.snd .v1))
        (.bind (Comp.renameM ren2 (elimDynComp L R.init))
          (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v2)))))
  handlePre :=
    .bind (.ret (.snd .v0))
      (.bind (.ret .v2)
        (.bind (.ret (.fst .v2))
          (.bind (Comp.renameM ren3 (elimDynComp L R.handlePre))
            (.caseSum .v0
              (.ret (.inl (.pair (.fst .v0) (.pair (.snd .v0) .v4))))
              (.ret (.inr (.pair (.fst .v0)
                (.pair (.fst (.snd .v0)) (.pair (.snd (.snd .v0)) .v4)))))))))
  chDone :=
    .bind (.ret (.snd .v0))
      (.bind (.ret .v2)
        (.bind (.ret (.fst .v2))
          (Comp.renameM ren3 (elimDynComp L R.chDone))))
  resume :=
    .bind (.ret (.snd .v0))
      (.bind (.ret .v3)
        (.bind (.ret .v3)
          (.bind (.ret (.fst .v3))
            (.bind (Comp.renameM ren4 (elimDynComp L R.resume))
              (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v4)))))))
  handlePost :=
    .bind (.ret (.snd .v0))
      (.bind (.ret .v2)
        (.bind (.ret (.fst .v2))
          (.bind (Comp.renameM ren3 (elimDynComp L R.handlePost))
            (.ret (.pair (.fst .v0) (.pair (.snd .v0) .v3))))))
  finish :=
    .bind (.ret (.snd .v0))
      (.bind (.ret .v3)
        (.bind (.ret .v3)
          (.bind (.ret (.fst .v3))
            (Comp.renameM ren4 (elimDynComp L R.finish)))))

private theorem simulateQ_handlerImpl_pair {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    {ι κ : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {σ : Ty (atomicSig ℓ Pt)}
    (hDyn : Comp O I [.prod σ (IdsT ℓ Pt), Cd.Q] (.prod Cd.R (.prod σ (IdsT ℓ Pt))))
    (hStat : Comp O I [σ, Cd.Q] (.prod Cd.R σ))
    (ids : IdentityKey × IdentityKey)
    (hh : ∀ s qv, hDyn.eval (.cons (s, ids) (.cons qv .nil)) =
      (fun p => (p.1, (p.2, ids))) <$> hStat.eval (.cons s (.cons qv .nil)))
    {α : Type} (oa : OracleComp (unifSpec + G) α) (s : σ.denote) :
    (simulateQ (handlerImpl (C := Cd) hDyn) oa).run (s, ids) =
      (fun p => (p.1, (p.2, ids))) <$> (simulateQ (handlerImpl (C := Cd) hStat) oa).run s := by
  induction oa using OracleComp.inductionOn generalizing s with
  | pure a => simp
  | query_bind q k ih =>
    simp only [simulateQ_bind, StateT.run_bind, simulateQ_spec_query]
    rcases q with n | t
    · simp only [handlerImpl, StateT.run_lift, bind_assoc, pure_bind, map_bind]
      exact bind_congr fun u => ih u s
    · simp only [handlerImpl, StateT.run_mk, hh s (Cd.qenc t), map_bind, bind_map_left,
        bind_assoc, pure_bind]
      exact bind_congr fun (p : Cd.R.denote × σ.denote) => ih (Cd.rdec t p.1) p.2

/-- **1-stage dynamic reduction evaluation theorem**: `(elimDynRed L R).eval A ((idA, idB), x)` is
syntactically identical in `OracleComp T` to `(instDynRed L idA idB R).eval A x`. -/
theorem elimDynRed_eval {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} (L : PureOpLift ℓ Pt O)
    {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)} (idA idB : IdentityKey)
    (R : CostedReduction (dynExtOps O) I G Cd rIn aIn aOut out)
    (A : aIn.denote → OracleComp (unifSpec + G) aOut.denote) (x : rIn.denote) :
    (elimDynRed L R).eval A ((idA, idB), x) = (instDynRed L idA idB R).eval A x := by
  have hInit : (elimDynRed L R).init.eval (.cons ((idA, idB), x) .nil) =
      (fun p => (p.1, (p.2, (idA, idB)))) <$>
        (instDynRed L idA idB R).init.eval (.cons x .nil) := by
    unfold elimDynRed instDynRed
    simp only [Comp.eval, Expr.eval, Expr.v0, Expr.v1, Expr.v2, Env.get, pure_bind]
    rw [comp_renameM_eval_gen (elimDynComp L R.init) (ρ₁ := .cons x (.cons (idA, idB) .nil))
      (fun ⦃_⦄ v => match v with | .zero => rfl | .succ .zero => rfl)]
    erw [elimDynComp_eval L idA idB R.init (.cons x .nil)]
    exact Eq.symm (map_eq_bind_pure_comp _ _ _)
  have hHdl : ∀ s qv, (elimDynRed L R).handle.eval (.cons (s, (idA, idB)) (.cons qv .nil)) =
      (fun p => (p.1, (p.2, (idA, idB)))) <$>
        (instDynRed L idA idB R).handle.eval (.cons s (.cons qv .nil)) := fun s qv => by
    unfold elimDynRed instDynRed
    simp only [Comp.eval, Expr.eval, Expr.v0, Expr.v2, Expr.v3, Env.get, pure_bind]
    rw [comp_renameM_eval_gen (elimDynComp L R.handle)
      (ρ₁ := .cons s (.cons qv (.cons (idA, idB) .nil)))
      (fun ⦃_⦄ v => match v with | .zero => rfl | .succ .zero => rfl | .succ (.succ .zero) => rfl)]
    erw [elimDynComp_eval L idA idB R.handle (.cons s (.cons qv .nil))]
    exact Eq.symm (map_eq_bind_pure_comp _ _ _)
  have hFin : ∀ s' b, (elimDynRed L R).finish.eval (.cons (s', (idA, idB)) (.cons b .nil)) =
      (instDynRed L idA idB R).finish.eval (.cons s' (.cons b .nil)) := fun s' b => by
    unfold elimDynRed instDynRed
    simp only [Comp.eval, Expr.eval, Expr.v0, Expr.v2, Env.get, pure_bind]
    rw [comp_renameM_eval_gen (elimDynComp L R.finish)
      (ρ₁ := .cons s' (.cons b (.cons (idA, idB) .nil)))
      (fun ⦃_⦄ v => match v with | .zero => rfl | .succ .zero => rfl | .succ (.succ .zero) => rfl)]
    exact elimDynComp_eval L idA idB R.finish (.cons s' (.cons b .nil))
  dsimp only [CostedReduction.eval, CostedReduction.impl]
  rw [hInit, bind_map_left]
  refine bind_congr fun (p : aIn.denote × R.σ.denote) => ?_
  rw [simulateQ_handlerImpl_pair (elimDynRed L R).handle (instDynRed L idA idB R).handle
    (idA, idB) hHdl (A p.1) p.2, bind_map_left]
  exact bind_congr fun (q : aOut.denote × R.σ.denote) => hFin q.2 q.1

private theorem qFree_renameM_eq {S : Sig} {O' : Ops S} {ι' : Type} {T' : OracleSpec ι'}
    (tbl : OpQTbl O' T') {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {t : Ty S} (e : Expr O' Γ t) :
    qFree tbl (Expr.renameM ξ e) = qFree tbl e := by
  induction e generalizing Δ <;> simp only [Expr.renameM, qFree, *]

private theorem liftE_renameM_queries_eq {S : Sig} {O' : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T')
    (tbl : OpQTbl O' T') (stbl : SampQTbl I T')
    (w : (withOpQ I Emb tbl stbl).Tag → ℕ) (ws : (withOpQ I Emb tbl stbl).smp.Samp → ℕ)
    {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (e : Expr O' Γ t) :
    (liftE I Emb tbl stbl (Expr.renameM ξ e)).queries w ws =
      (liftE I Emb tbl stbl e).queries w ws := by
  induction e generalizing Δ with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | op o _ iha =>
    dsimp only [Expr.renameM, liftE]
    by_cases ho : (tbl o).isSome = true
    · simp only [ho, ↓reduceDIte, Comp.queries, iha]
    · simp only [ho, Bool.false_eq_true, ↓reduceDIte]
      exact guardQ_queries_congr tbl w ws _ _ _ _
        (by simp only [qFree, qFree_renameM_eq]) (by simp only [Comp.queries, iha])
  | _ =>
    dsimp only [Expr.renameM, liftE]
    exact guardQ_queries_congr tbl w ws _ _ _ _
      (by simp only [qFree, qFree_renameM_eq])
      (by simp only [Comp.queries, Comp.wk1, Comp.wk2, comp_renameM_queries_eq, *])

private theorem liftC_renameM_queries_eq {S : Sig} {O' : Ops S} {ι ι' : Type}
    {T : OracleSpec ι} {T' : OracleSpec ι'} (I : Iface S T) (Emb : TEmbed T T')
    (tbl : OpQTbl O' T') (stbl : SampQTbl I T')
    (w : (withOpQ I Emb tbl stbl).Tag → ℕ) (ws : (withOpQ I Emb tbl stbl).smp.Samp → ℕ)
    {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} (c : Comp O' I Γ t) :
    (liftC I Emb tbl stbl (Comp.renameM ξ c)).queries w ws =
      (liftC I Emb tbl stbl c).queries w ws := by
  induction c generalizing Δ <;> (
    simp only [Comp.renameM, liftC, qFree_renameM_eq]
    try split_ifs
    all_goals simp only [Bool.false_eq_true, ↓reduceIte, Comp.queries, Comp.wk1,
      comp_renameM_queries_eq, liftE_renameM_queries_eq I Emb tbl stbl w ws, *])

/-- Exact lifted `totalQueries` equality for `elimDynRed`. -/
theorem liftRed_elimDynRed_totalQueries_eq {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι ι' κ : Type} {T : OracleSpec ι} {T' : OracleSpec ι'}
    (I : Iface (atomicSig ℓ Pt) T) (Emb : TEmbed T T') (tbl : OpQTbl O T') (stbl : SampQTbl I T')
    (hPure : ∀ (p : AtomicPureOp), qFree tbl (L.mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)) = true)
    (idA idB : IdentityKey) (w : (withOpQ I Emb tbl stbl).Tag → ℕ) (ws : (withOpQ I Emb tbl stbl).smp.Samp → ℕ)
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction (dynExtOps O) I G Cd rIn aIn aOut out) (q : ℕ) :
    (liftRed I Emb tbl stbl (elimDynRed L R)).totalQueries w ws q =
      (liftRed I Emb tbl stbl (instDynRed L idA idB R)).totalQueries w ws q := by
  unfold CostedReduction.totalQueries liftRed elimDynRed instDynRed
  simp only [liftC, liftE, guardQ, qFree, Expr.v0, Expr.v1, Expr.v2, Expr.v3, Bool.and_self,
    ↓reduceIte, Comp.queries, liftC_renameM_queries_eq, Nat.zero_add, Nat.add_zero,
    liftC_elimDynComp_queries_eq L I Emb tbl stbl hPure idA idB w ws]

private theorem exprOps_renameM_of {S : Sig} {O' : Ops S} {P : O'.Op → Prop}
    {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u) {t : Ty S} {e : Expr O' Γ t}
    (he : ExprOps P e) : ExprOps P (Expr.renameM ξ e) := by
  induction e generalizing Δ with
  | op _ _ ih => exact ⟨he.1, ih _ he.2⟩
  | _ =>
    dsimp only [Expr.renameM, ExprOps] at he ⊢
    repeat' constructor
    all_goals first
      | trivial | (apply_assumption; exact he) | (apply_assumption; exact he.1)
      | (apply_assumption; exact he.2) | (apply_assumption; exact he.2.1)
      | (apply_assumption; exact he.2.2)

private theorem compOps_renameM_of {S : Sig} {O' : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {P : O'.Op → Prop} {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {t : Ty S} {c : Comp O' I Γ t} (hc : CompOps P c) : CompOps P (Comp.renameM ξ c) := by
  induction c generalizing Δ with
  | ret _ | sample _ _ | query _ _ => exact exprOps_renameM_of ξ hc
  | bind _ _ ih1 ih2 => exact ⟨ih1 _ hc.1, ih2 _ hc.2⟩
  | ite _ _ _ ih1 ih2 | caseOpt _ _ _ ih1 ih2 | caseSum _ _ _ ih1 ih2 =>
    exact ⟨exprOps_renameM_of ξ hc.1, ih1 _ hc.2.1, ih2 _ hc.2.2⟩
  | iter _ _ _ ih | findM _ _ _ ih | anyM _ _ _ ih | mapM _ _ _ ih =>
    exact ⟨exprOps_renameM_of ξ hc.1, ih _ hc.2⟩
  | consumeFirstM _ _ _ _ ih =>
    exact ⟨exprOps_renameM_of ξ hc.1, ih _ hc.2.1, exprOps_renameM_of (liftRen ξ) hc.2.2⟩
  | foldM _ _ _ _ ih =>
    exact ⟨exprOps_renameM_of ξ hc.1, exprOps_renameM_of ξ hc.2.1, ih _ hc.2.2⟩

private theorem queriesIn_renameM_iff {S : Sig} {O' : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} {U : I.Tag → Prop} {Γ Δ : List (Ty S)} (ξ : ∀ ⦃u⦄, Var Γ u → Var Δ u)
    {t : Ty S} (c : Comp O' I Γ t) : QueriesIn U (Comp.renameM ξ c) ↔ QueriesIn U c := by
  induction c generalizing Δ <;> simp only [Comp.renameM, QueriesIn, *]

/-- `RedOps` preservation for `elimDynRed`. -/
theorem redOps_elimDynRed {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} (L : PureOpLift ℓ Pt O)
    {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)} {P : O.Op → Prop}
    (hPure : ∀ (p : AtomicPureOp), (p = .idKeySerialize ∨ p = .bytesCat 33 33) →
      ExprOps P (L.mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)))
    {R : CostedReduction (dynExtOps O) I G Cd rIn aIn aOut out}
    (hR : RedOps (Sum.elim P (fun _ => True)) R) :
    RedOps P (elimDynRed L R) :=
  ⟨⟨trivial, trivial, compOps_renameM_of _ (compOps_elimDynComp L hPure hR.1), ⟨trivial, trivial, trivial⟩⟩,
   ⟨trivial, trivial, trivial, compOps_renameM_of _ (compOps_elimDynComp L hPure hR.2.1), ⟨trivial, trivial, trivial⟩⟩,
   ⟨trivial, trivial, trivial, compOps_renameM_of _ (compOps_elimDynComp L hPure hR.2.2)⟩⟩

/-- `Red2Ops` preservation for `elimDynRed2`. -/
theorem red2Ops_elimDynRed2 {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)} (L : PureOpLift ℓ Pt O)
    {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut ch rIn2 out : Ty (atomicSig ℓ Pt)} {P : O.Op → Prop}
    (hPure : ∀ (p : AtomicPureOp), (p = .idKeySerialize ∨ p = .bytesCat 33 33) →
      ExprOps P (L.mkPure (Γ := [p.dom ℓ Pt]) p (.var .zero)))
    {R : TwoStageCostedReduction (dynExtOps O) I G Cd rIn aIn aOut ch rIn2 out}
    (hR : Red2Ops (Sum.elim P (fun _ => True)) R) :
    Red2Ops P (elimDynRed2 L R) :=
  ⟨⟨trivial, trivial, compOps_renameM_of _ (compOps_elimDynComp L hPure hR.1), ⟨trivial, trivial, trivial⟩⟩,
   ⟨trivial, trivial, trivial, compOps_renameM_of _ (compOps_elimDynComp L hPure hR.2.1),
     ⟨trivial, ⟨trivial, trivial, trivial⟩, ⟨trivial, trivial, trivial, trivial⟩⟩⟩,
   ⟨trivial, trivial, trivial, compOps_renameM_of _ (compOps_elimDynComp L hPure hR.2.2.1)⟩,
   ⟨trivial, trivial, trivial, trivial, compOps_renameM_of _ (compOps_elimDynComp L hPure hR.2.2.2.1),
     ⟨trivial, trivial, trivial⟩⟩,
   ⟨trivial, trivial, trivial, compOps_renameM_of _ (compOps_elimDynComp L hPure hR.2.2.2.2.1),
     ⟨trivial, trivial, trivial⟩⟩,
   ⟨trivial, trivial, trivial, trivial, compOps_renameM_of _ (compOps_elimDynComp L hPure hR.2.2.2.2.2)⟩⟩

/-- `RedQueriesIn` preservation for `elimDynRed`. -/
theorem redQueriesIn_elimDynRed {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}
    (L : PureOpLift ℓ Pt O) {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)} {U : I.Tag → Prop}
    {R : CostedReduction (dynExtOps O) I G Cd rIn aIn aOut out}
    (hU : RedQueriesIn U R) :
    RedQueriesIn U (elimDynRed L R) where
  init := ⟨trivial, trivial, (queriesIn_renameM_iff _ _).2 ((queriesIn_elimDynComp L R.init).2 hU.init), trivial⟩
  handle := ⟨trivial, trivial, trivial, (queriesIn_renameM_iff _ _).2 ((queriesIn_elimDynComp L R.handle).2 hU.handle), trivial⟩
  finish := ⟨trivial, trivial, trivial, (queriesIn_renameM_iff _ _).2 ((queriesIn_elimDynComp L R.finish).2 hU.finish)⟩

end ElimDyn

/-! ## 6. Uniform `IdsT × rIn` wrapper (`prependIdsRed`) for `(idA, idB)`-free reductions -/

section PrependIds

variable {ℓ : ℕ} {Pt : Type} {O : Ops (atomicSig ℓ Pt)}

/-- Wrap an already `(idA, idB)`-independent reduction (`spkLeakRedU`, `pubRed`) so its input type
is uniformly `dynInTy rIn = .prod (IdsT ℓ Pt) rIn`, ignoring the prepended `(idA, idB)` pair. -/
@[expose, reducible] def prependIdsRed {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction O I G Cd rIn aIn aOut out) :
    CostedReduction O I G Cd (dynInTy rIn) aIn aOut out where
  σ := R.σ
  init :=
    .bind (.ret (.snd .v0))
      (Comp.renameM (fun _ v => match v with | .zero => .zero) R.init)
  handle := R.handle
  finish := R.finish

@[simp] theorem prependIdsRed_totalCost {ι κ : Type} {T : OracleSpec ι}
    {I : Iface (atomicSig ℓ Pt) T} {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)}
    (R : CostedReduction O I G Cd rIn aIn aOut out) (q : ℕ) :
    (prependIdsRed R).totalCost q = R.totalCost q + 4 := by
  unfold CostedReduction.totalCost prependIdsRed
  simp only [Comp.cost, Expr.cost, Expr.v0, Comp.renameM_cost]; bound_solve

theorem redOps_prependIdsRed {ι κ : Type} {T : OracleSpec ι} {I : Iface (atomicSig ℓ Pt) T}
    {G : OracleSpec κ} {Cd : GameCodec (atomicSig ℓ Pt) G}
    {rIn aIn aOut out : Ty (atomicSig ℓ Pt)} {P : O.Op → Prop}
    {R : CostedReduction O I G Cd rIn aIn aOut out} (hR : RedOps P R) :
    RedOps P (prependIdsRed R) :=
  ⟨⟨trivial, compOps_renameM_of _ hR.1⟩, hR.2.1, hR.2.2⟩

end PrependIds

end Computational.Proofs.WordRAM.Session.DynIdBase
