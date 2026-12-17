/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.Game.PromotedCostedReds.SessionProgCommon -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.DrSessionSim -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping -- proof-setup: allow-public-import
public import Computational.Proofs.E2E.Dsl.DrSessionSimRecv -- proof-setup: allow-public-import
public import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge -- proof-setup: allow-public-import
import Computational.Proofs.E2E.Dsl.SpqrSim

/-!
# Shared Exact Static Cost Preservation for Atomic Session Reductions

Factors `exprAllOps`, `compAllOps`, `sessionCostExactOp`, `NoKemKeyGenExpr`, `NoKemKeyGenComp`,
`liftExpr_cost_exact`, `liftCompEmpty_cost_exact`, `liftCompCoins_cost_exact`, `noKemKeyGen*`
structural lemmas, `drSendAtomicC_cost_exact`, `drReceiveAtomicC_cost_exact`, and `BoxEq`/`box_le`
once across `SpkHop2*` and `SpkLeakRed*` promoted costed reductions.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.Game.PromotedCostedReds.SessionCostExactDefs

open OracleSpec
open _root_.ReductionDsl (Sig Ty Var Ops Iface Expr Comp UniformSamplerTag
  atomicSig atomicSessionOps atomicSamplers BV256 BV512 GhostStT PlainT B)
open CryptoGames.CKA (DHFun)
open CryptoGames.SM (orE boolEq isSomeE otherE pGet)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.E2E.Costed (E2EPureOp E2ECurveCheckOp E2ECryptoOp E2EUnifBase
  e2eSig e2eOps e2eCurveCheckOps e2eSamplers IdKey U32 drSenderChainT drRecvChainT ghostPartsT)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eGsTy)
open Computational.Proofs.E2E.Dsl.DrSessionSimHooks (optBytes32LitE sendAddrsE expectedAddrsE
  gpIsB gpVer gpLocId gpRemId gpRk gpPrevCtr gpPend gpEp gpCEps gpRcs gpMk gpPqSt
  sessionVersionEffE)
open Computational.Proofs.E2E.Dsl.DrSessionSimSend (drSendPostE)
open Computational.Proofs.E2E.Dsl.DrSessionSimRecv (drRatchetMidT drRecvFinishE)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (zeroPqxdhPrims
  cost_sessPureOp cost_sessSymOp cost_sessCurveOp cost_sessSpqrKemOp
  liftTy liftExpr renExpr renComp wk1Expr wk1Comp wk1Comp_cost
  emptyE2EIface liftCompEmpty coinE2EIface coinE2ESamplers liftSampComp liftCompCoins
  liftPureOpExpr liftCurveOpExpr liftCryptoOpExpr liftOpExpr
  drSendAtomicC drReceiveAtomicC)

local notation "EB" => CryptoVerification.E2E.Costed.B
local notation "EBV256" => CryptoVerification.E2E.Costed.BV256
local notation "EBV512" => CryptoVerification.E2E.Costed.BV512
local notation "EGhostStT" => CryptoVerification.E2E.Costed.GhostStT
local notation "EPlainT" => CryptoVerification.E2E.Costed.PlainT

/-- Opaque equality wrapper hiding large `Expr.cost`/`Comp.cost` ASTs from `omega` kernel proof terms. -/
structure BoxEq (a b : ℕ) : Prop where
  eq : a = b

theorem box_le {x y : ℕ} (h : x ≤ y) : ∃ n : ℕ, BoxEq x n ∧ n ≤ y :=
  ⟨x, ⟨rfl⟩, h⟩

section SessionCostExact

open Computational.Proofs.E2E.Dsl.TablesHonest (e2ePureOp e2eCurveOp e2eCryptoOp)
open Computational.Proofs.E2E.Dsl.SpqrSim (spqrDslHooks spqrSendComp spqrRecvComp)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drSendC drSendC_cost drReceiveC drReceiveC_cost
  drTrArmC drChArmC drCrArmC)

@[expose] def exprAllOps {S0 : Sig} {O0 : Ops S0} (p : O0.Op → Bool) :
    {Γ : List (Ty S0)} → {t : Ty S0} → Expr O0 Γ t → Bool
  | _, _, .var _ => true
  | _, _, .unit => true
  | _, _, .bool _ => true
  | _, _, .nat _ => true
  | _, _, .add a b => exprAllOps p a && exprAllOps p b
  | _, _, .sub a b => exprAllOps p a && exprAllOps p b
  | _, _, .mulK _ a => exprAllOps p a
  | _, _, .divK _ a => exprAllOps p a
  | _, _, .modK _ a => exprAllOps p a
  | _, _, .lt a b => exprAllOps p a && exprAllOps p b
  | _, _, .eqN a b => exprAllOps p a && exprAllOps p b
  | _, _, .not a => exprAllOps p a
  | _, _, .and a b => exprAllOps p a && exprAllOps p b
  | _, _, .ite c a b => exprAllOps p c && exprAllOps p a && exprAllOps p b
  | _, _, .pair a b => exprAllOps p a && exprAllOps p b
  | _, _, .fst a => exprAllOps p a
  | _, _, .snd a => exprAllOps p a
  | _, _, .inl a => exprAllOps p a
  | _, _, .inr a => exprAllOps p a
  | _, _, .none => true
  | _, _, .some a => exprAllOps p a
  | _, _, .caseOpt c a b => exprAllOps p c && exprAllOps p a && exprAllOps p b
  | _, _, .caseSum c a b => exprAllOps p c && exprAllOps p a && exprAllOps p b
  | _, _, .letE a b => exprAllOps p a && exprAllOps p b
  | _, _, .op o a => p o && exprAllOps p a
  | _, _, .nil => true
  | _, _, .cons a b => exprAllOps p a && exprAllOps p b
  | _, _, .len a => exprAllOps p a
  | _, _, .take a b => exprAllOps p a && exprAllOps p b
  | _, _, .appendL _ a b => exprAllOps p a && exprAllOps p b
  | _, _, .findB _ a b => exprAllOps p a && exprAllOps p b
  | _, _, .anyB _ a b => exprAllOps p a && exprAllOps p b
  | _, _, .mapB _ a b => exprAllOps p a && exprAllOps p b
  | _, _, .foldrB _ c a b => exprAllOps p c && exprAllOps p a && exprAllOps p b
  | _, _, .tconst a => exprAllOps p a
  | _, _, .tget a b => exprAllOps p a && exprAllOps p b
  | _, _, .tset c a b => exprAllOps p c && exprAllOps p a && exprAllOps p b

@[expose] def compAllOps {S0 : Sig} {O0 : Ops S0} {ι : Type} {T : OracleSpec ι} {I0 : Iface S0 T}
    (p : O0.Op → Bool) :
    {Γ : List (Ty S0)} → {t : Ty S0} → Comp O0 I0 Γ t → Bool
  | _, _, .ret e => exprAllOps p e
  | _, _, .bind c k => compAllOps p c && compAllOps p k
  | _, _, .ite b c d => exprAllOps p b && compAllOps p c && compAllOps p d
  | _, _, .caseOpt b c d => exprAllOps p b && compAllOps p c && compAllOps p d
  | _, _, .caseSum b c d => exprAllOps p b && compAllOps p c && compAllOps p d
  | _, _, .sample _ e => exprAllOps p e
  | _, _, .query _ e => exprAllOps p e
  | _, _, .iter _ e body => exprAllOps p e && compAllOps p body
  | _, _, .findM _ e body => exprAllOps p e && compAllOps p body
  | _, _, .anyM _ e body => exprAllOps p e && compAllOps p body
  | _, _, .mapM _ e body => exprAllOps p e && compAllOps p body
  | _, _, .consumeFirstM _ l body mk =>
    exprAllOps p l && compAllOps p body && exprAllOps p mk
  | _, _, .foldM _ l z body =>
    exprAllOps p l && exprAllOps p z && compAllOps p body

theorem exprAllOps_renExpr {S0 : Sig} {O0 : Ops S0} (p : O0.Op → Bool)
    {Γ₁ Γ₂ : List (Ty S0)} {t : Ty S0}
    (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (e : Expr O0 Γ₁ t) :
    exprAllOps p (renExpr f e) = exprAllOps p e := by
  induction e generalizing Γ₂ <;> simp [renExpr, exprAllOps, *]

theorem exprAllOps_wk1Expr {S0 : Sig} {O0 : Ops S0} (p : O0.Op → Bool)
    {a b : Ty S0} {Γ : List (Ty S0)} (e : Expr O0 [a] b) :
    exprAllOps p (wk1Expr (Γ := Γ) e) = exprAllOps p e :=
  exprAllOps_renExpr p _ e

theorem compAllOps_renComp {S0 : Sig} {O0 : Ops S0}
    {ι : Type} {T : OracleSpec ι} {I0 : Iface S0 T} (p : O0.Op → Bool)
    {Γ₁ Γ₂ : List (Ty S0)} {t : Ty S0}
    (f : ∀ {u}, Var Γ₁ u → Var Γ₂ u) (c : Comp O0 I0 Γ₁ t) :
    compAllOps p (renComp f c) = compAllOps p c := by
  induction c generalizing Γ₂ <;> simp [renComp, compAllOps, exprAllOps_renExpr, *]

theorem compAllOps_wk1Comp {S0 : Sig} {O0 : Ops S0}
    {ι : Type} {T : OracleSpec ι} {I0 : Iface S0 T} (p : O0.Op → Bool)
    {a b : Ty S0} {Γ : List (Ty S0)} (c : Comp O0 I0 [a] b) :
    compAllOps p (wk1Comp (Γ := Γ) c) = compAllOps p c :=
  compAllOps_renComp p _ c

@[expose, simp] def sessionCostExactCryptoOp : E2ECryptoOp → Bool
  | .x25519 => false
  | .x25519Base => false
  | .pow8 => false
  | .sigSign => false
  | .kemKeyGen => false
  | .hkdfDerive96 => false
  | _ => true

@[expose, simp] def sessionCostExactOp :
    E2EPureOp ⊕ (E2ECurveCheckOp ⊕ E2ECryptoOp) → Bool
  | .inl _ => true
  | .inr (.inl _) => true
  | .inr (.inr c) => sessionCostExactCryptoOp c

/-- Predicate on `e2eOps` expressions excluding PQXDH crypto stubs whose lifted cost exceeds `1×`. -/
abbrev NoKemKeyGenExpr {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (e : Expr (e2eOps ℓ P C K decT encT) Γ t) : Bool :=
  exprAllOps sessionCostExactOp e

abbrev NoKemKeyGenComp {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
    {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}
    {ι : Type} {T : OracleSpec ι} {I0 : Iface (e2eSig ℓ) T}
    {Γ : List (Ty (e2eSig ℓ))} {t : Ty (e2eSig ℓ)}
    (c : Comp (e2eOps ℓ P C K decT encT) I0 Γ t) : Bool :=
  compAllOps sessionCostExactOp c

section ExactCostProofs

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "ESig" => e2eSig ℓ
local notation "EOps" => e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "NKE" => NoKemKeyGenExpr
local notation "NKC" => NoKemKeyGenComp
local notation "LE" => liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT) (lam := lam)

private theorem liftOpExpr_cost_exact {Γ : List (Ty ASig)} (o : (EOps).Op)
    (ho : sessionCostExactOp o = true)
    (a : Expr AOps Γ (liftTy (Pt := Pt) ((EOps).dom o))) :
    (liftOpExpr (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) o a).cost ≤ a.cost + (EOps).cost o := by
  rcases o with o | (cc | c)
  · dsimp only [liftOpExpr, e2eOps, ReductionDsl.Ops.sum, ReductionDsl.Ops.dom,
      ReductionDsl.Ops.cost, Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2ePureOps,
      Sum.elim] at a ⊢
    cases o <;> (dsimp only [liftPureOpExpr]; rw [cost_sessPureOp]; exact le_rfl)
  · dsimp only [liftOpExpr, e2eOps, ReductionDsl.Ops.sum, ReductionDsl.Ops.dom,
      ReductionDsl.Ops.cost, Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2ePrimOps,
      Sum.elim] at a ⊢
    cases cc <;> (dsimp only [liftCurveOpExpr]; rw [cost_sessCurveOp])
  · dsimp only [liftOpExpr, e2eOps, ReductionDsl.Ops.sum, ReductionDsl.Ops.dom,
      ReductionDsl.Ops.cost, Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2ePrimOps,
      Computational.Proofs.SpecLemmas.Reductions.E2E.CompositionCostedTables.e2eCryptoOps,
      Sum.elim] at a ⊢
    match c with
    | .x25519 | .x25519Base | .pow8 | .sigSign | .kemKeyGen | .hkdfDerive96 =>
      simp [sessionCostExactOp, sessionCostExactCryptoOp] at ho
    | .isCanonical | .sigVerify | .kemEncaps | .kemDecaps =>
      dsimp only [liftCryptoOpExpr, ReductionDsl.Expr.cost, E2ECryptoOp.cost]; omega
    | .sessionKeyPairGen | .sessionRootCreateChain | .chainStep | .deriveMsgKeys
    | .aes256CbcEnc | .aes256CbcDec | .signalMsgEncode | .signalMsgVerifyMac =>
      dsimp only [liftCryptoOpExpr]; rw [cost_sessSymOp]
      dsimp only [ReductionDsl.AtomicSymOp.cost, E2ECryptoOp.cost]; omega
    | .spqrV1InitOp | .spqrNegotiateInit | .spqrBraidSend | .spqrBraidRecv
    | .spqrChainFromVn | .spqrChainAddEpoch | .spqrChainNextKey =>
      dsimp only [liftCryptoOpExpr]; rw [cost_sessSpqrKemOp]
      dsimp only [ReductionDsl.AtomicSpqrKemOp.cost, E2ECryptoOp.cost]; omega

private theorem mul1_le {n a b : ℕ} (h : a ≤ b) : n * (a + 1) ≤ n * (b + 1) :=
  Nat.mul_le_mul_left n (Nat.add_le_add_right h 1)

theorem liftExpr_cost_exact {Γ : List (Ty ESig)} {t : Ty ESig} (e : Expr EOps Γ t)
    (he : NKE e = true) : (LE e).cost ≤ e.cost := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => dsimp only [liftExpr, Expr.cost]; omega
  | mulK _ _ ha | divK _ _ ha | modK _ _ ha | not _ ha | fst _ ha | snd _ ha
  | inl _ ha | inr _ ha | some _ ha | len _ ha | tconst _ ha =>
    have := ha he; dsimp only [liftExpr, Expr.cost]; omega
  | add _ _ ha hb | sub _ _ ha hb | lt _ _ ha hb | eqN _ _ ha hb | and _ _ ha hb
  | pair _ _ ha hb | cons _ _ ha hb | take _ _ ha hb | appendL _ _ _ ha hb
  | letE _ _ ha hb | tget _ _ ha hb =>
    simp only [NoKemKeyGenExpr, exprAllOps, Bool.and_eq_true] at he
    have := ha he.1; have := hb he.2; dsimp only [liftExpr, Expr.cost]; omega
  | ite _ _ _ hc ha hb | caseOpt _ _ _ hc ha hb | caseSum _ _ _ hc ha hb | tset _ _ _ hc ha hb =>
    simp only [NoKemKeyGenExpr, exprAllOps, Bool.and_eq_true] at he
    have := hc he.1.1; have := ha he.1.2; have := hb he.2; dsimp only [liftExpr, Expr.cost]; omega
  | op o a ha =>
    simp only [NoKemKeyGenExpr, exprAllOps, Bool.and_eq_true] at he
    have := ha he.2
    have ho := liftOpExpr_cost_exact (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) o he.1 (LE a)
    dsimp only [liftExpr, Expr.cost] at ho ⊢; omega
  | findB Kb _ _ hl hp | anyB Kb _ _ hl hp | mapB Kb _ _ hl hp =>
    simp only [NoKemKeyGenExpr, exprAllOps, Bool.and_eq_true] at he
    have := hl he.1; have := mul1_le (n := Kb) (hp he.2); dsimp only [liftExpr, Expr.cost]; omega
  | foldrB Kb _ _ _ hl hz hf =>
    simp only [NoKemKeyGenExpr, exprAllOps, Bool.and_eq_true] at he
    have := hl he.1.1; have := hz he.1.2; have := mul1_le (n := Kb) (hf he.2)
    dsimp only [liftExpr, Expr.cost]; omega

theorem liftCompEmpty_cost_exact {ι : Type} {T : OracleSpec ι} {I' : Iface ASig T}
    {Γ : List (Ty ESig)} {t : Ty ESig} (c : Comp EOps (emptyE2EIface I') Γ t)
    (hc : NKC c = true) :
    (liftCompEmpty (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) (I' := I') c).cost ≤ c.cost := by
  have hE : ∀ {Γ' t'} (e : Expr EOps Γ' t'), NKE e = true → (LE e).cost ≤ e.cost :=
    fun e he => liftExpr_cost_exact e he
  induction c with
  | ret e => have := hE e hc; dsimp only [liftCompEmpty, Comp.cost]; omega
  | bind _ _ h1 h2 =>
    simp only [NoKemKeyGenComp, compAllOps, Bool.and_eq_true] at hc
    have := h1 hc.1; have := h2 hc.2; dsimp only [liftCompEmpty, Comp.cost]; omega
  | ite b _ _ h1 h2 | caseOpt b _ _ h1 h2 | caseSum b _ _ h1 h2 =>
    simp only [NoKemKeyGenComp, compAllOps, Bool.and_eq_true] at hc
    have := hE b hc.1.1; have := h1 hc.1.2; have := h2 hc.2
    dsimp only [liftCompEmpty, Comp.cost]; omega
  | sample s _ => exact s.elim
  | query g _ => exact g.elim
  | iter n e _ ih | findM n e _ ih | anyM n e _ ih | mapM n e _ ih =>
    simp only [NoKemKeyGenComp, compAllOps, Bool.and_eq_true] at hc
    have := hE e hc.1; have := mul1_le (n := n) (ih hc.2); dsimp only [liftCompEmpty, Comp.cost]; omega
  | consumeFirstM Kb l _ mk ih =>
    simp only [NoKemKeyGenComp, compAllOps, Bool.and_eq_true] at hc
    have := hE l hc.1.1; have := mul1_le (n := Kb) (Nat.add_le_add (ih hc.1.2) (hE mk hc.2))
    dsimp only [liftCompEmpty, Comp.cost]; omega
  | foldM Kb l z _ ih =>
    simp only [NoKemKeyGenComp, compAllOps, Bool.and_eq_true] at hc
    have := hE l hc.1.1; have := hE z hc.1.2; have := mul1_le (n := Kb) (ih hc.2)
    dsimp only [liftCompEmpty, Comp.cost]; omega

theorem liftCompCoins_cost_exact [SampleableType Pt] {ι : Type} {T : OracleSpec ι}
    {I' : Iface ASig T} (hsmp : I'.smp = atomicSamplers ℓ Pt)
    {Γ : List (Ty ESig)} {t : Ty ESig} (c : Comp EOps (coinE2EIface I') Γ t)
    (hc : NKC c = true) :
    (liftCompCoins (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) hsmp c).cost ≤ c.cost := by
  have hE : ∀ {Γ' t'} (e : Expr EOps Γ' t'), NKE e = true → (LE e).cost ≤ e.cost :=
    fun e he => liftExpr_cost_exact e he
  induction c with
  | ret e => have := hE e hc; dsimp only [liftCompCoins, Comp.cost]; omega
  | bind _ _ h1 h2 =>
    simp only [NoKemKeyGenComp, compAllOps, Bool.and_eq_true] at hc
    have := h1 hc.1; have := h2 hc.2; dsimp only [liftCompCoins, Comp.cost]; omega
  | ite b _ _ h1 h2 | caseOpt b _ _ h1 h2 | caseSum b _ _ h1 h2 =>
    simp only [NoKemKeyGenComp, compAllOps, Bool.and_eq_true] at hc
    have := hE b hc.1.1; have := h1 hc.1.2; have := h2 hc.2
    dsimp only [liftCompCoins, Comp.cost]; omega
  | sample s a =>
    have := hE a hc
    have hs : (liftSampComp (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
        (decT := decT) (lam := lam) I' hsmp s (LE a)).cost = (LE a).cost + (e2eSamplers ℓ).sCost s := by
      rcases I' with ⟨_, _, _, _, _, _, _, _, _⟩; dsimp only at hsmp; subst hsmp
      rcases s with _ | _ | (_ | _) <;> rfl
    dsimp only [liftCompCoins, Comp.cost, coinE2EIface] at hs ⊢; omega
  | query g _ => exact g.elim
  | iter n e _ ih | findM n e _ ih | anyM n e _ ih | mapM n e _ ih =>
    simp only [NoKemKeyGenComp, compAllOps, Bool.and_eq_true] at hc
    have := hE e hc.1; have := mul1_le (n := n) (ih hc.2); dsimp only [liftCompCoins, Comp.cost]; omega
  | consumeFirstM Kb l _ mk ih =>
    simp only [NoKemKeyGenComp, compAllOps, Bool.and_eq_true] at hc
    have := hE l hc.1.1; have := mul1_le (n := Kb) (Nat.add_le_add (ih hc.1.2) (hE mk hc.2))
    dsimp only [liftCompCoins, Comp.cost]; omega
  | foldM Kb l z _ ih =>
    simp only [NoKemKeyGenComp, compAllOps, Bool.and_eq_true] at hc
    have := hE l hc.1.1; have := hE z hc.1.2; have := mul1_le (n := Kb) (ih hc.2)
    dsimp only [liftCompCoins, Comp.cost]; omega

end ExactCostProofs

section SimExactLemmas

variable {ℓ : ℕ} {Pt : Type} {P : SignalPqxdh.Primitives}
  {C : Crypto} {K : MlKem} {decT : PublicKey → Option Pt} {encT : Pt → PublicKey}

local notation "ESig" => e2eSig ℓ
local notation "ET" => Ty ESig
local notation "POps" => e2eOps ℓ P C K decT encT
local notation "ZO" => e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "NKE" => NoKemKeyGenExpr
local notation "NKC" => NoKemKeyGenComp
local notation "hooksP" => spqrDslHooks ℓ P C K decT encT
local notation "hooksZ" => spqrDslHooks ℓ zeroPqxdhPrims C K decT encT

@[simp] theorem noKemKeyGenExpr_renExpr {Γ Δ : List ET} {t : ET}
    (f : ∀ {u}, Var Γ u → Var Δ u) (e : Expr POps Γ t) : NKE (renExpr f e) = NKE e :=
  exprAllOps_renExpr (O0 := POps) sessionCostExactOp f e

@[simp] theorem noKemKeyGenExpr_wk1Expr {a b : ET} {Γ : List ET} (e : Expr POps [a] b) :
    NKE (wk1Expr (Γ := Γ) e) = NKE e :=
  exprAllOps_wk1Expr (O0 := POps) sessionCostExactOp e

section CompSimp

variable {ι : Type} {T : OracleSpec ι} {I0 : Iface (e2eSig ℓ) T}

@[simp] theorem noKemKeyGenComp_renComp {Γ Δ : List ET} {t : ET}
    (f : ∀ {u}, Var Γ u → Var Δ u) (c : Comp POps I0 Γ t) : NKC (renComp f c) = NKC c :=
  compAllOps_renComp (O0 := POps) sessionCostExactOp f c

@[simp] theorem noKemKeyGenComp_wk1Comp {a b : ET} {Γ : List ET} (c : Comp POps I0 [a] b) :
    NKC (wk1Comp (Γ := Γ) c) = NKC c :=
  compAllOps_wk1Comp (O0 := POps) sessionCostExactOp c

section CompCtx
variable {Γ : List (Ty (e2eSig ℓ))}
local notation "EG" => Expr POps Γ
local notation "CG" => Comp POps I0 Γ

@[simp] theorem noKemKeyGenComp_ret {t : ET} (e : EG t) : NKC (.ret e : CG t) = NKE e := rfl
@[simp] theorem noKemKeyGenComp_bind {t u : ET} (c1 : CG t) (c2 : Comp POps I0 (t :: Γ) u) :
    NKC (.bind c1 c2) = (NKC c1 && NKC c2) := rfl
@[simp] theorem noKemKeyGenComp_ite {t : ET} (b : EG .bool) (c1 c2 : CG t) :
    NKC (.ite b c1 c2) = (NKE b && NKC c1 && NKC c2) := rfl
@[simp] theorem noKemKeyGenComp_caseOpt {t u : ET} (b : EG (.opt t))
    (c1 : CG u) (c2 : Comp POps I0 (t :: Γ) u) :
    NKC (.caseOpt b c1 c2) = (NKE b && NKC c1 && NKC c2) := rfl
@[simp] theorem noKemKeyGenComp_caseSum {t u w : ET} (b : EG (.sum t u))
    (c1 : Comp POps I0 (t :: Γ) w) (c2 : Comp POps I0 (u :: Γ) w) :
    NKC (.caseSum b c1 c2) = (NKE b && NKC c1 && NKC c2) := rfl
@[simp] theorem noKemKeyGenComp_sample (s : I0.smp.Samp) (a : EG (I0.smp.sDom s)) :
    NKC (.sample s a : CG (I0.smp.sTy s)) = NKE a := rfl
@[simp] theorem noKemKeyGenComp_query (g : I0.Tag) (a : EG (I0.dom g)) :
    NKC (.query g a : CG (I0.cod g)) = NKE a := rfl
@[simp] theorem noKemKeyGenComp_iter {t : ET} (n : ℕ) (e : EG t) (body : Comp POps I0 (t :: Γ) t) :
    NKC (.iter n e body) = (NKE e && NKC body) := rfl
@[simp] theorem noKemKeyGenComp_findM {t : ET} (n : ℕ) (e : EG (.list t))
    (body : Comp POps I0 (t :: Γ) .bool) : NKC (.findM n e body) = (NKE e && NKC body) := rfl
@[simp] theorem noKemKeyGenComp_anyM {t : ET} (n : ℕ) (e : EG (.list t))
    (body : Comp POps I0 (t :: Γ) .bool) : NKC (.anyM n e body) = (NKE e && NKC body) := rfl
@[simp] theorem noKemKeyGenComp_mapM {t u : ET} (n : ℕ) (e : EG (.list t))
    (body : Comp POps I0 (t :: Γ) u) : NKC (.mapM n e body) = (NKE e && NKC body) := rfl
@[simp] theorem noKemKeyGenComp_consumeFirstM {t : ET} (Kb : ℕ) (l : EG (.list t))
    (body : Comp POps I0 (t :: Γ) .bool) (mk : Expr POps (t :: Γ) t) :
    NKC (.consumeFirstM Kb l body mk) = (NKE l && NKC body && NKE mk) := rfl
@[simp] theorem noKemKeyGenComp_foldM {t u : ET} (Kb : ℕ) (l : EG (.list t))
    (z : EG u) (body : Comp POps I0 (t :: u :: Γ) u) :
    NKC (.foldM Kb l z body) = (NKE l && NKE z && NKC body) := rfl

end CompCtx
end CompSimp

section ExprSimp

variable {Γ : List (Ty (e2eSig ℓ))}
local notation "EG" => Expr POps Γ

@[simp] theorem noKemKeyGenExpr_optBytes32LitE (opt : Option Bytes) :
    NKE (optBytes32LitE (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT)
      (encT := encT) (Γ := Γ) opt) = true := by cases opt <;> rfl

@[simp] theorem noKemKeyGenExpr_var {t : ET} (v : Var Γ t) : NKE (Expr.var v : EG t) = true := rfl
@[simp] theorem noKemKeyGenExpr_v0 {t : ET} : NKE (Expr.v0 : Expr POps (t :: Γ) t) = true := rfl
@[simp] theorem noKemKeyGenExpr_v1 {t a : ET} : NKE (Expr.v1 : Expr POps (a :: t :: Γ) t) = true := rfl
@[simp] theorem noKemKeyGenExpr_v2 {t a b : ET} :
    NKE (Expr.v2 : Expr POps (a :: b :: t :: Γ) t) = true := rfl
@[simp] theorem noKemKeyGenExpr_v3 {t a b c : ET} :
    NKE (Expr.v3 : Expr POps (a :: b :: c :: t :: Γ) t) = true := rfl
@[simp] theorem noKemKeyGenExpr_v4 {t a b c d : ET} :
    NKE (Expr.v4 : Expr POps (a :: b :: c :: d :: t :: Γ) t) = true := rfl
@[simp] theorem noKemKeyGenExpr_v5 {t a b c d e : ET} :
    NKE (Expr.v5 : Expr POps (a :: b :: c :: d :: e :: t :: Γ) t) = true := rfl
@[simp] theorem noKemKeyGenExpr_v6 {t a b c d e f : ET} :
    NKE (Expr.v6 : Expr POps (a :: b :: c :: d :: e :: f :: t :: Γ) t) = true := rfl
@[simp] theorem noKemKeyGenExpr_unit : NKE (.unit : EG .unit) = true := rfl
@[simp] theorem noKemKeyGenExpr_bool (b : Bool) : NKE (.bool b : EG .bool) = true := rfl
@[simp] theorem noKemKeyGenExpr_nat (n : ℕ) : NKE (.nat n : EG .nat) = true := rfl
@[simp] theorem noKemKeyGenExpr_none {t : ET} : NKE (.none : EG (.opt t)) = true := rfl
@[simp] theorem noKemKeyGenExpr_nil {t : ET} : NKE (.nil : EG (.list t)) = true := rfl
@[simp] theorem noKemKeyGenExpr_add (a b : EG .nat) : NKE (.add a b) = (NKE a && NKE b) := rfl
@[simp] theorem noKemKeyGenExpr_sub (a b : EG .nat) : NKE (.sub a b) = (NKE a && NKE b) := rfl
@[simp] theorem noKemKeyGenExpr_mulK (k : ℕ) (a : EG .nat) : NKE (.mulK k a) = NKE a := rfl
@[simp] theorem noKemKeyGenExpr_divK (k : ℕ) (a : EG .nat) : NKE (.divK k a) = NKE a := rfl
@[simp] theorem noKemKeyGenExpr_modK (k : ℕ) (a : EG .nat) : NKE (.modK k a) = NKE a := rfl
@[simp] theorem noKemKeyGenExpr_lt (a b : EG .nat) : NKE (.lt a b) = (NKE a && NKE b) := rfl
@[simp] theorem noKemKeyGenExpr_eqN (a b : EG .nat) : NKE (.eqN a b) = (NKE a && NKE b) := rfl
@[simp] theorem noKemKeyGenExpr_not (a : EG .bool) : NKE (.not a) = NKE a := rfl
@[simp] theorem noKemKeyGenExpr_and (a b : EG .bool) : NKE (.and a b) = (NKE a && NKE b) := rfl
@[simp] theorem noKemKeyGenExpr_ite {t : ET} (c : EG .bool) (a b : EG t) :
    NKE (.ite c a b) = (NKE c && NKE a && NKE b) := rfl
@[simp] theorem noKemKeyGenExpr_pair {t u : ET} (a : EG t) (b : EG u) :
    NKE (.pair a b) = (NKE a && NKE b) := rfl
@[simp] theorem noKemKeyGenExpr_fst {t u : ET} (a : EG (.prod t u)) : NKE (.fst a) = NKE a := rfl
@[simp] theorem noKemKeyGenExpr_snd {t u : ET} (a : EG (.prod t u)) : NKE (.snd a) = NKE a := rfl
@[simp] theorem noKemKeyGenExpr_inl {t u : ET} (a : EG t) :
    NKE (.inl a : EG (.sum t u)) = NKE a := rfl
@[simp] theorem noKemKeyGenExpr_inr {t u : ET} (a : EG u) :
    NKE (.inr a : EG (.sum t u)) = NKE a := rfl
@[simp] theorem noKemKeyGenExpr_some {t : ET} (a : EG t) : NKE (.some a) = NKE a := rfl
@[simp] theorem noKemKeyGenExpr_caseOpt {t u : ET} (c : EG (.opt t))
    (a : EG u) (b : Expr POps (t :: Γ) u) : NKE (.caseOpt c a b) = (NKE c && NKE a && NKE b) := rfl
@[simp] theorem noKemKeyGenExpr_caseSum {t u w : ET} (c : EG (.sum t u))
    (a : Expr POps (t :: Γ) w) (b : Expr POps (u :: Γ) w) :
    NKE (.caseSum c a b) = (NKE c && NKE a && NKE b) := rfl
@[simp] theorem noKemKeyGenExpr_letE {t u : ET} (a : EG t) (b : Expr POps (t :: Γ) u) :
    NKE (.letE a b) = (NKE a && NKE b) := rfl
@[simp] theorem noKemKeyGenExpr_cons {t : ET} (a : EG t) (b : EG (.list t)) :
    NKE (.cons a b) = (NKE a && NKE b) := rfl
@[simp] theorem noKemKeyGenExpr_len {t : ET} (a : EG (.list t)) : NKE (.len a) = NKE a := rfl
@[simp] theorem noKemKeyGenExpr_take {t : ET} (a : EG .nat) (b : EG (.list t)) :
    NKE (.take a b) = (NKE a && NKE b) := rfl
@[simp] theorem noKemKeyGenExpr_appendL {t : ET} (Kb : ℕ) (a b : EG (.list t)) :
    NKE (.appendL Kb a b) = (NKE a && NKE b) := rfl
@[simp] theorem noKemKeyGenExpr_findB {t : ET} (Kb : ℕ) (a : EG (.list t))
    (b : Expr POps (t :: Γ) .bool) : NKE (.findB Kb a b) = (NKE a && NKE b) := rfl
@[simp] theorem noKemKeyGenExpr_anyB {t : ET} (Kb : ℕ) (a : EG (.list t))
    (b : Expr POps (t :: Γ) .bool) : NKE (.anyB Kb a b) = (NKE a && NKE b) := rfl
@[simp] theorem noKemKeyGenExpr_mapB {t u : ET} (Kb : ℕ) (a : EG (.list t))
    (b : Expr POps (t :: Γ) u) : NKE (.mapB Kb a b) = (NKE a && NKE b) := rfl
@[simp] theorem noKemKeyGenExpr_foldrB {t u : ET} (Kb : ℕ) (c : EG (.list t))
    (a : EG u) (b : Expr POps (t :: u :: Γ) u) :
    NKE (.foldrB Kb c a b) = (NKE c && NKE a && NKE b) := rfl
@[simp] theorem noKemKeyGenExpr_tconst {t : ET} (a : EG t) : NKE (.tconst a) = NKE a := rfl
@[simp] theorem noKemKeyGenExpr_tget {t : ET} (a : EG (.tbl t)) (b : EG .nat) :
    NKE (.tget a b) = (NKE a && NKE b) := rfl
@[simp] theorem noKemKeyGenExpr_tset {t : ET} (c : EG (.tbl t)) (a : EG .nat) (b : EG t) :
    NKE (.tset c a b) = (NKE c && NKE a && NKE b) := rfl
@[simp] theorem noKemKeyGenExpr_e2ePureOp (o : E2EPureOp) (a : EG (o.dom ℓ)) :
    NKE (e2ePureOp o a) = NKE a := rfl
@[simp] theorem noKemKeyGenExpr_e2eCurveOp (cc : E2ECurveCheckOp)
    (a : EG ((e2eCurveCheckOps ℓ decT encT).dom cc)) : NKE (e2eCurveOp cc a) = NKE a := rfl
@[simp] theorem noKemKeyGenExpr_e2eCryptoOp (c : E2ECryptoOp) (a : EG (c.dom ℓ)) :
    NKE (e2eCryptoOp c a) = (sessionCostExactCryptoOp c && NKE a) := rfl

@[simp] theorem noKemKeyGenExpr_orE (a b : EG .bool) : NKE (orE a b) = (NKE a && NKE b) := by
  dsimp only [NoKemKeyGenExpr, orE, exprAllOps]; cases exprAllOps sessionCostExactOp a <;> rfl
@[simp] theorem noKemKeyGenExpr_boolEq (a b : EG .bool) : NKE (boolEq a b) = (NKE a && NKE b) := by
  dsimp only [NoKemKeyGenExpr, boolEq, exprAllOps]
  cases exprAllOps sessionCostExactOp a <;> cases exprAllOps sessionCostExactOp b <;> rfl
@[simp] theorem noKemKeyGenExpr_isSomeE {t : ET} (e : EG (.opt t)) : NKE (isSomeE e) = NKE e := by
  dsimp only [NoKemKeyGenExpr, isSomeE, exprAllOps]; cases exprAllOps sessionCostExactOp e <;> rfl
@[simp] theorem noKemKeyGenExpr_otherE (e : EG .bool) : NKE (otherE e) = NKE e := rfl
@[simp] theorem noKemKeyGenExpr_pGet {t : ET} (m : EG (.prod t t)) (q : EG .bool) :
    NKE (pGet m q) = (NKE m && NKE q) := by
  dsimp only [NoKemKeyGenExpr, pGet, exprAllOps, Expr.v0]
  cases exprAllOps sessionCostExactOp m <;> cases exprAllOps sessionCostExactOp q <;> rfl

@[simp] theorem noKemKeyGenExpr_sendAddrsE (isB : EG .bool) :
    NKE (sendAddrsE (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) isB) = NKE isB := by
  simp only [sendAddrsE, noKemKeyGenExpr_ite, noKemKeyGenExpr_optBytes32LitE, Bool.and_true]

@[simp] theorem noKemKeyGenExpr_expectedAddrsE (isB : EG .bool) :
    NKE (expectedAddrsE (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) isB) = NKE isB := by
  simp only [expectedAddrsE, noKemKeyGenExpr_ite, noKemKeyGenExpr_optBytes32LitE, Bool.and_true]

@[simp] theorem noKemKeyGenExpr_drSendPostE (gE : EG EGhostStT) (mE : EG EPlainT)
    (partsE : EG (ghostPartsT (ℓ := ℓ))) (scE : EG (drSenderChainT (ℓ := ℓ)))
    (remIdE : EG IdKey) (pqOutE : EG (.prod (EB 32) (.prod (.opt EBV256) (EB 32)))) :
    NKE (drSendPostE (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      gE mE partsE scE remIdE pqOutE) =
      (NKE gE && NKE mE && (NKE partsE && (NKE scE && (NKE remIdE && NKE pqOutE)))) := by
  dsimp only [drSendPostE, gpIsB, gpVer, gpLocId, gpRemId, gpRk, gpPrevCtr, gpPend,
    gpEp, gpCEps, gpRcs, gpMk, sessionVersionEffE]; simp; intros; rfl

@[simp] theorem noKemKeyGenExpr_drRecvFinishE (cE : EG (EB 32))
    (partsE : EG (ghostPartsT (ℓ := ℓ))) (remIdE : EG IdKey) (msgCtrE : EG U32)
    (msgCtE : EG (EB 32)) (midE : EG (drRatchetMidT ℓ))
    (consOutE : EG (.prod (.prod EBV256 U32) (.list (drRecvChainT (ℓ := ℓ)))))
    (pqOutE : EG (.prod (EB 32) (.opt EBV256))) :
    NKE (drRecvFinishE (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT)
      cE partsE remIdE msgCtrE msgCtE midE consOutE pqOutE) =
      ((NKE cE && NKE partsE) &&
        ((NKE remIdE && (NKE msgCtrE && NKE msgCtE)) && (NKE midE && (NKE consOutE && NKE pqOutE)))) := by
  dsimp only [drRecvFinishE, gpIsB, gpVer, gpLocId, gpRemId, gpMk]; simp

end ExprSimp

section SimCompLemmas
variable {ι : Type} {T : OracleSpec ι}

@[simp] theorem noKemKeyGenComp_spqrSendComp (I0 : Iface ESig T) {Γ : List ET}
    (e : Expr POps Γ (.prod (EB 32) EBV512)) :
    NKC (spqrSendComp (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) I0 e) = NKE e := by
  dsimp only [spqrSendComp, NoKemKeyGenComp, compAllOps]; exact Bool.and_true _

@[simp] theorem noKemKeyGenComp_spqrRecvComp (I0 : Iface ESig T) {Γ : List ET}
    (e : Expr POps Γ (.prod (EB 32) (EB 32))) :
    NKC (spqrRecvComp (ℓ := ℓ) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) I0 e) = NKE e := by
  dsimp only [spqrRecvComp, NoKemKeyGenComp, compAllOps]; exact Bool.and_true _

@[simp] theorem noKemKeyGenComp_drSendC (I0 : Iface ESig T) {Γ : List ET}
    (e : Expr POps Γ (.prod EGhostStT (.prod EPlainT EBV512))) :
    NKC (drSendC hooksP I0 e) = NKE e := by
  dsimp only [drSendC, spqrDslHooks, gpPqSt]; simp; intros; rfl

@[simp] theorem noKemKeyGenComp_drReceiveC (I0 : Iface ESig T) {Γ : List ET}
    (e : Expr POps Γ (.prod EGhostStT (.prod (EB 32) EBV256))) :
    NKC (drReceiveC hooksP I0 e) = NKE e := by
  dsimp only [drReceiveC, spqrDslHooks, gpPqSt]; simp; intros; exact ⟨rfl, rfl, rfl⟩

@[simp] theorem noKemKeyGenComp_drTrArmC (I' : Iface (atomicSig ℓ Pt) T) (q Δ qep : ℕ)
    {Γ : List ET} (gsE : Expr ZO Γ (e2eGsTy ℓ))
    (trArg : Expr ZO Γ (.prod .bool (.prod EPlainT (.opt EBV512)))) :
    NKC (drTrArmC hooksZ (coinE2ESamplers I') q Δ qep gsE trArg) = (NKE gsE && NKE trArg) := by
  dsimp only [drTrArmC]; simp; intros; repeat (first | refine ⟨?_, ?_⟩ | rfl)

@[simp] theorem noKemKeyGenComp_drChArmC (I' : Iface (atomicSig ℓ Pt) T) (q Δ qep : ℕ)
    {Γ : List ET} (gsE : Expr ZO Γ (e2eGsTy ℓ))
    (chArg : Expr ZO Γ (.prod .bool (.prod EPlainT (.prod EPlainT (.opt EBV512))))) :
    NKC (drChArmC hooksZ (coinE2ESamplers I') q Δ qep gsE chArg) = (NKE gsE && NKE chArg) := by
  dsimp only [drChArmC]; simp; intros; repeat (first | refine ⟨?_, ?_⟩ | rfl)

@[simp] theorem noKemKeyGenComp_drCrArmC (I0 : Iface ESig T) (q : ℕ) {Γ : List ET}
    (gsE : Expr POps Γ (e2eGsTy ℓ)) (crArg : Expr POps Γ .bool) :
    NKC (drCrArmC (I := I0) (P := P) (C := C) (K := K) (decT := decT) (encT := encT) q gsE crArg) =
      (NKE gsE && NKE crArg) := by
  dsimp only [drCrArmC, NoKemKeyGenComp, compAllOps, NoKemKeyGenExpr, exprAllOps]; exact Bool.and_true _

end SimCompLemmas

section StepSimulatorsExact

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt} {encPt : Pt → Bytes}
  {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ASig" => atomicSig ℓ Pt
local notation "AOps" => atomicSessionOps ℓ Pt C K Dh encPt encT decT lam
local notation "EOps" => e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "hooksZ" => spqrDslHooks ℓ zeroPqxdhPrims C K decT encT

theorem drSendAtomicC_cost_exact {ι : Type} {T : OracleSpec ι} (I' : Iface ASig T)
    {Γ : List (Ty ASig)} (inpE : Expr AOps Γ (.prod GhostStT (.prod PlainT BV512))) :
    (drSendAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) I' inpE).cost ≤ inpE.cost + 67815 + 10 * (ℓ / 32 + 1) := by
  have h1 := liftCompEmpty_cost_exact (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (I' := I')
    (drSendC hooksZ (emptyE2EIface I') (Γ := [.prod EGhostStT (.prod EPlainT EBV512)]) .v0) (by simp)
  have h2 := drSendC_cost hooksZ (emptyE2EIface I')
    (.v0 : Expr EOps [.prod EGhostStT (.prod EPlainT EBV512)] _)
  simp only [drSendAtomicC, Comp.cost, wk1Comp_cost, Expr.v0, Expr.cost] at h1 h2 ⊢; omega

theorem drReceiveAtomicC_cost_exact {ι : Type} {T : OracleSpec ι} (I' : Iface ASig T)
    {Γ : List (Ty ASig)} (inpE : Expr AOps Γ (.prod GhostStT (.prod (B 32) BV256))) :
    (drReceiveAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
      (decT := decT) (lam := lam) I' inpE).cost ≤ inpE.cost + 5104015 + 8 * (ℓ / 32 + 1) := by
  have h1 := liftCompEmpty_cost_exact (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
    (encT := encT) (decT := decT) (lam := lam) (I' := I')
    (drReceiveC hooksZ (emptyE2EIface I') (Γ := [.prod EGhostStT (.prod (EB 32) EBV256)]) .v0) (by simp)
  have h2 := drReceiveC_cost hooksZ (emptyE2EIface I')
    (.v0 : Expr EOps [.prod EGhostStT (.prod (EB 32) EBV256)] _)
  simp only [drReceiveAtomicC, Comp.cost, wk1Comp_cost, Expr.v0, Expr.cost] at h1 h2 ⊢; omega

end StepSimulatorsExact

end SimExactLemmas

end SessionCostExact
end Computational.Proofs.Game.PromotedCostedReds.SessionCostExactDefs
