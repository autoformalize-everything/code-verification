/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SpkDrSimCombinators  -- proof-setup: allow-public-import GhostSnapTightW appears in exported DrSimFullCerts and Hop2GsMidSendInv
public import Computational.Proofs.WordRAM.Session.SpkHop2InitFinishSOK  -- proof-setup: allow-public-import Hop2GsCoreInv, Hop2ModeCerts, and embedAtomicSmp appear in exported Hop-2 send sub-theorems
import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping
import Computational.Proofs.E2E.Dsl.DrSessionSimSend
import Computational.Proofs.E2E.Dsl.SpqrSim
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.ReductionDsl.CostAlg.Work
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.SpkHop2LiftKit
import Computational.Proofs.WordRAM.Session.SpkSessOKLib

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (B BV256 BV512 Env Expr GhostStT Ops PlainT Sig Ty Var atomicSessionOps
  atomicSig bits coinOnlyIface)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eEpMgmtE e2eGsB e2eGsChall
  e2eGsComp e2eGsCorrs e2eGsEpoch e2eGsIdx e2eGsLeaks e2eGsMaxAcc e2eGsMk e2eGsSt e2eGsTL
  e2eGsTrans e2eGsTy e2eGsWin e2eLeakE e2eSafeChE)
open Computational.Proofs.E2E.Dsl.DrSessionSimSend (drSendC)
open Computational.Proofs.E2E.Dsl.SpqrSim (spqrDslHooks)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (coinE2EIface
  drReceiveAtomicC liftCompCoins liftCtx liftExpr liftTy liftVar zeroPqxdhPrims)
open Computational.Proofs.ReductionDsl.CostAlg.Work (ExprOps foldrX loopX)
open Computational.Proofs.WordRAM.Compile.Interface (EnvFitsW exprFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (withAtomicSmp)
open Computational.Proofs.WordRAM.Session.SpkDrSimCombinators (GhostSnapTightW)
open Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.SpkLiftCtxExt (ok_fstE ok_none ok_var)
open Computational.Proofs.WordRAM.Session.SpkHop2PureKit (isFixedPureOpSession liftExpr_pair
  ok_fixedPureE ok_iteE_plain ok_letE_lift ok_pairE_lift ok_someE_lift)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (SpkLiftCtx)
open Computational.Proofs.WordRAM.Session.SpkHop2InitFinishSOK (Hop2GsCoreInv embedAtomicSmp
  fits_of_lt64)

namespace Computational.Proofs.WordRAM.Session.SpkHop2StepSendSubSOK

section StepPureAndDrHelpers

@[simp] theorem env_get_zero {S : Sig} {Γ : List (Ty S)} {t : Ty S} (x : t.denote) (ρ : Env Γ) :
    (Env.cons x ρ).get .zero = x := rfl

@[simp] theorem env_get_succ {S : Sig} {Γ : List (Ty S)} {a t : Ty S}
    (x : a.denote) (ρ : Env Γ) (v : Var Γ t) :
    (Env.cons x ρ).get (.succ v) = ρ.get v := rfl

@[simp] theorem envHd_cons {S : Sig} {Γ : List (Ty S)} {t : Ty S} (x : t.denote) (ρ : Env Γ) :
    envHd (Env.cons x ρ) = x := rfl

@[simp] theorem envTl_cons {S : Sig} {Γ : List (Ty S)} {t : Ty S} (x : t.denote) (ρ : Env Γ) :
    envTl (Env.cons x ρ) = ρ := rfl

/-- Fast syntactic op-freeness predicate (`rfl` even under symbolic `.nat` / loop bounds). -/
@[expose] def isOpFreeE {S : Sig} {O : Ops S} : {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → Bool
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _
  | _, _, .none | _, _, .nil => true
  | _, _, .op _ _ => false
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a
  | _, _, .not a | _, _, .fst a | _, _, .snd a
  | _, _, .inl a | _, _, .inr a | _, _, .some a
  | _, _, .len a | _, _, .tconst a => isOpFreeE a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b
  | _, _, .and a b | _, _, .pair a b | _, _, .cons a b
  | _, _, .take a b | _, _, .appendL _ a b | _, _, .findB _ a b
  | _, _, .anyB _ a b | _, _, .mapB _ a b | _, _, .letE a b
  | _, _, .tget a b => isOpFreeE a && isOpFreeE b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b
  | _, _, .foldrB _ c a b | _, _, .tset c a b =>
    isOpFreeE c && isOpFreeE a && isOpFreeE b

section LiftOpFree

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ESig" => CryptoVerification.E2E.Costed.e2eSig ℓ
local notation "EOps" => CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "LE" => liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam)

/-- Any op-free `e2eOps` expression lifts to `ExprOps (isFixedPureOpSession · = true)`. -/
theorem exprOps_liftExpr_opFree :
    ∀ {Γ : List (Ty ESig)} {t : Ty ESig} (e : Expr EOps Γ t),
      isOpFreeE e = true → ExprOps (fun o => isFixedPureOpSession o = true) (LE e)
  | _, _, .var _, _ | _, _, .unit, _ | _, _, .bool _, _ | _, _, .nat _, _
  | _, _, .none, _ | _, _, .nil, _ => trivial
  | _, _, .op _ _, h => Bool.noConfusion h
  | _, _, .mulK _ a, h | _, _, .divK _ a, h | _, _, .modK _ a, h
  | _, _, .not a, h | _, _, .fst a, h | _, _, .snd a, h
  | _, _, .inl a, h | _, _, .inr a, h | _, _, .some a, h
  | _, _, .len a, h | _, _, .tconst a, h => exprOps_liftExpr_opFree a h
  | _, _, .add a b, h | _, _, .sub a b, h | _, _, .lt a b, h | _, _, .eqN a b, h
  | _, _, .and a b, h | _, _, .pair a b, h | _, _, .cons a b, h
  | _, _, .take a b, h | _, _, .appendL _ a b, h | _, _, .findB _ a b, h
  | _, _, .anyB _ a b, h | _, _, .mapB _ a b, h | _, _, .letE a b, h
  | _, _, .tget a b, h => by
      dsimp only [isOpFreeE] at h; rw [Bool.and_eq_true] at h
      exact ⟨exprOps_liftExpr_opFree a h.1, exprOps_liftExpr_opFree b h.2⟩
  | _, _, .ite c a b, h | _, _, .caseOpt c a b, h | _, _, .caseSum c a b, h
  | _, _, .foldrB _ c a b, h | _, _, .tset c a b, h => by
      dsimp only [isOpFreeE] at h; rw [Bool.and_eq_true, Bool.and_eq_true] at h
      exact ⟨exprOps_liftExpr_opFree c h.1.1, exprOps_liftExpr_opFree a h.1.2,
        exprOps_liftExpr_opFree b h.2⟩

/-- Zero-unfolding `ctx.OK` helper for op-free `e2eOps` expressions. -/
theorem ok_liftOpFreeC {w B : ℕ} [BitCodec Pt] [SampleableType Pt]
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ESig)} {t : Ty ESig} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (e : Expr EOps Γ t) {Q : Env (liftCtx (Pt := Pt) Γ) → (liftTy (Pt := Pt) t).denote → Prop}
    (hop : isOpFreeE e = true)
    (hfit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) (LE e) ρ)
    (hQ : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ ((LE e).eval ρ))
    (hcost : 1048576 * e.cost ≤ B) :
    ctx.OK P (.ret (liftExpr e)) Q B :=
  ok_fixedPureE ctx (LE e) (exprOps_liftExpr_opFree e hop) hfit hQ
    (by
      have hlc := Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge.liftExpr_cost
        (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT) (decT := decT)
        (lam := lam) e
      omega)

theorem ok_liftOpFree {w B : ℕ} [BitCodec Pt] [SampleableType Pt]
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ESig)} {t : Ty ESig} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (e : Expr EOps Γ t) {Q : Env (liftCtx (Pt := Pt) Γ) → (liftTy (Pt := Pt) t).denote → Prop}
    (hop : isOpFreeE e = true)
    (hfit : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → exprFitsW w (aEnc ℓ Pt) (LE e) ρ)
    (hQ : ∀ ρ, P ρ → EnvFitsW w (aEnc ℓ Pt) ρ → Q ρ ((LE e).eval ρ))
    (hraw : Nat.ble e.cost 512 = true) (hB : 1048576 * 512 ≤ B := by decide) :
    ctx.OK P (.ret (liftExpr e)) Q B :=
  ok_liftOpFreeC ctx e hop hfit hQ
    ((Nat.mul_le_mul_left 1048576 (Nat.le_of_ble_eq_true hraw)).trans hB)

@[simp] theorem exprFitsW_liftExpr_pGet {w : ℕ} [BitCodec Pt] {Γ : List (Ty ESig)} {t : Ty ESig}
    (p : Expr EOps Γ (.prod t t)) (b : Expr EOps Γ .bool) (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    exprFitsW w (aEnc ℓ Pt) (LE (CryptoGames.SM.pGet p b)) ρ ↔
    exprFitsW w (aEnc ℓ Pt) (LE p) ρ ∧ exprFitsW w (aEnc ℓ Pt) (LE b) ρ := by
  dsimp only [CryptoGames.SM.pGet, liftExpr, liftVar, Expr.v0, exprFitsW, Expr.eval]
  by_cases hb : (LE b).eval ρ = true <;> simp [hb]

@[simp] theorem eval_liftExpr_pGet {Γ : List (Ty ESig)} {t : Ty ESig}
    (p : Expr EOps Γ (.prod t t)) (b : Expr EOps Γ .bool) (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    (LE (CryptoGames.SM.pGet p b)).eval ρ =
    if (LE b).eval ρ = true then ((LE p).eval ρ).2 else ((LE p).eval ρ).1 := rfl

@[simp] theorem exprFitsW_liftExpr_pSet {w : ℕ} [BitCodec Pt] {Γ : List (Ty ESig)} {t : Ty ESig}
    (p : Expr EOps Γ (.prod t t)) (b : Expr EOps Γ .bool) (v : Expr EOps Γ t)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    exprFitsW w (aEnc ℓ Pt) (LE (CryptoGames.SM.pSet p b v)) ρ ↔
    (exprFitsW w (aEnc ℓ Pt) (LE p) ρ ∧ exprFitsW w (aEnc ℓ Pt) (LE b) ρ) ∧
    exprFitsW w (aEnc ℓ Pt) (LE v) ρ := by
  dsimp only [CryptoGames.SM.pSet, liftExpr, liftVar, Expr.v0, exprFitsW, Expr.eval]
  split_ifs <;> simp [and_assoc]

@[simp] theorem eval_liftExpr_pSet {Γ : List (Ty ESig)} {t : Ty ESig}
    (p : Expr EOps Γ (.prod t t)) (b : Expr EOps Γ .bool) (v : Expr EOps Γ t)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    (LE (CryptoGames.SM.pSet p b v)).eval ρ =
    if (LE b).eval ρ = true then (((LE p).eval ρ).1, (LE v).eval ρ)
    else ((LE v).eval ρ, ((LE p).eval ρ).2) := rfl

end LiftOpFree

/-- Interface bundle matching `SpkDrSimDrSend.ok_drSendC` and `SpkDrSimDrRecv.ok_drReceiveAtomicC`. -/
structure DrSimFullCerts {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt]
    [SampleableType Pt] {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
    {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam) : Prop where
  ok_drSend_coin :
    ∀ {epMax : ℕ}, Fits w (epMax + 1) → epMax + 1 ≤ 2 ^ 144 →
      ∀ {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
        {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
        (inpE : Expr (CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT) Γ
          (.prod CryptoVerification.E2E.Costed.GhostStT
            (.prod CryptoVerification.E2E.Costed.PlainT CryptoVerification.E2E.Costed.BV512)))
        {Ba : ℕ},
        ctx.OK P (.ret (liftExpr inpE)) (fun _ x => GhostSnapTightW ℓ Pt epMax x.1) Ba →
        ctx.OK P
          (embedAtomicSmp ctx.I₀
            (liftCompCoins (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
              (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl
              (drSendC (spqrDslHooks ℓ zeroPqxdhPrims C K decT encT)
                (coinE2EIface (coinOnlyIface ℓ Pt)) inpE)))
          (fun _ out =>
            GhostSnapTightW ℓ Pt (epMax + 1) out.1 ∧
            (aEnc ℓ Pt (.bytes 32) out.2).length ≤ 18 * ℓ + 2 ^ 20 ∧
            out.2.length ≤ 3 * ℓ + 2 ^ 18)
          (Ba + 16384 * ℓ + 2 ^ 38 + 2 ^ 36)
  ok_drReceive :
    ∀ {epMax : ℕ} (B_wire : ℕ), Fits w (epMax + 1) → epMax + 1 ≤ 2 ^ 144 →
      Fits w (4096 * B_wire + 512 * ℓ + 2 ^ 24) →
      ∀ {Γ : List (Ty (atomicSig ℓ Pt))} {P : Env Γ → Prop}
        (inpE : Expr (atomicSessionOps ℓ Pt C K Dh encPt encT decT lam) Γ
          (.prod GhostStT (.prod (B 32) BV256))) {Ba : ℕ},
        ctx.OK P (.ret inpE)
          (fun _ x => GhostSnapTightW ℓ Pt epMax x.1 ∧
            (aEnc ℓ Pt (.bytes 32) x.2.1).length ≤ B_wire) Ba →
        ctx.OK P
          (drReceiveAtomicC (C := C) (K := K) (Dh := Dh) (encPt := encPt) (encT := encT)
            (decT := decT) (lam := lam) (withAtomicSmp ctx.I₀) inpE)
          (fun _ out => ∀ g' tOut idxOut pt, out = some (g', (tOut, (idxOut, pt))) →
            GhostSnapTightW ℓ Pt (epMax + 1) g' ∧ tOut ≤ epMax + 1 ∧ idxOut ≤ 2 ^ 32)
          (Ba + 384 * B_wire + 8192 * ℓ + 2 ^ 39 + 2 ^ 37)

/-- Element-dependent `loopX` bound over `xs.take K`. -/
theorem loopX_le_of_mem {α : Type} (K c : ℕ) (xs : List α) {f : α → ℕ}
    (hf : ∀ x ∈ xs.take K, f x ≤ c) : loopX K xs f ≤ K * c := by
  unfold loopX
  have h1 : ((xs.take K).map f).sum ≤ ((xs.take K).map (fun _ => c)).sum :=
    List.sum_le_sum (fun x hx => hf x hx)
  have h2 : ((xs.take K).map (fun _ => c)).sum = (xs.take K).length * c := by
    simp only [List.map_const', List.sum_replicate, smul_eq_mul]
  exact (h1.trans_eq h2).trans (Nat.mul_le_mul_right c (List.length_take_le K xs))

/-- Element-dependent `foldrX` bound over `xs.take K`. -/
theorem foldrX_le_of_mem {α β : Type} (f : α → β → β) {g : α → β → ℕ} (K c : ℕ)
    (xs : List α) (z : β) (hg : ∀ x ∈ xs.take K, ∀ acc, g x acc ≤ c) :
    foldrX f g (xs.take K) z ≤ K * c := by
  have haux : ∀ (ys : List α), (∀ x ∈ ys, ∀ acc, g x acc ≤ c) →
      foldrX f g ys z ≤ ys.length * c := by
    intro ys hys; induction ys with
    | nil => exact Nat.zero_le _
    | cons y ys ih =>
      have hy := hys y List.mem_cons_self (ys.foldr f z)
      have htl := ih (fun u hu => hys u (List.mem_cons_of_mem y hu))
      simp only [foldrX, List.length_cons, Nat.succ_mul]; omega
  exact (haux (xs.take K) hg).trans (Nat.mul_le_mul_right c (List.length_take_le K xs))

/-- Mid-send game-state invariant right after `e2eEpMgmtE`. -/
@[expose] def Hop2GsMidSendInv (ℓ : ℕ) (Pt : Type) [BitCodec Pt] (done : ℕ)
    (gs : (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote) : Prop :=
  GhostSnapTightW ℓ Pt (2 * done + 2) gs.1.1 ∧
  GhostSnapTightW ℓ Pt (2 * done + 2) gs.1.2 ∧
  gs.2.2.2.1.1 ≤ 2 * done + 3 ∧ gs.2.2.2.1.2 ≤ 2 * done + 3 ∧
  gs.2.2.2.2.1.1 ≤ done ∧ gs.2.2.2.2.1.2 ≤ done ∧
  (∀ m, gs.2.2.2.2.2.1 = some m → m ≤ 2 * done + 3) ∧
  gs.2.2.2.2.2.2.1.length ≤ done ∧
  (∀ r ∈ gs.2.2.2.2.2.2.1,
    r.1.2.1 ≤ 2 * done + 2 ∧ (aEnc ℓ Pt (.bytes 32) r.2.2.1).length ≤ 18 * ℓ + 2 ^ 20) ∧
  gs.2.2.2.2.2.2.2.1.length ≤ done ∧ gs.2.2.2.2.2.2.2.2.1.length ≤ done ∧
  gs.2.2.2.2.2.2.2.2.2.2.1.length ≤ done + 1 ∧ gs.2.2.2.2.2.2.2.2.2.2.2.length ≤ done

private theorem hop2GsMidSendInv_of_core {ℓ done : ℕ} {Pt : Type} [BitCodec Pt]
    {gs : (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote}
    (h : Hop2GsCoreInv ℓ Pt done gs) : Hop2GsMidSendInv ℓ Pt done gs := by
  obtain ⟨hgA, hgB, hepA, hepB, hiA, hiB, htL, htrL, htrB, hchL, hcoL, hlkL, hcrL⟩ := h
  exact ⟨hgA, hgB, (hepA : (_ : ℕ) ≤ _).trans (Nat.le_succ _),
    (hepB : (_ : ℕ) ≤ _).trans (Nat.le_succ _), hiA, hiB,
    (fun m hm => (htL m hm : (m : ℕ) ≤ _).trans (Nat.le_succ _)),
    htrL, htrB, hchL, hcoL, hlkL.trans (Nat.le_succ _), hcrL⟩

section SendSubOK

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ESig" => CryptoVerification.E2E.Costed.e2eSig ℓ
local notation "EOps" => CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "LE" => liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam)

/-- Derive `ctx.OK` for the `drSendC` call inside `sendPostE2EC`. -/
theorem ok_drSendC_sendPost {epMax : ℕ}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam) (hdr : DrSimFullCerts ctx)
    (hepFit : Fits w (epMax + 1)) (hep144 : epMax + 1 ≤ 2 ^ 144)
    {P : Env [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (.prod PlainT BV512))] → Prop}
    (hP : ∀ ρ, P ρ →
      GhostSnapTightW ℓ Pt epMax (envHd ρ).1.1.1 ∧ GhostSnapTightW ℓ Pt epMax (envHd ρ).1.1.2) :
    ctx.OK P
      (embedAtomicSmp ctx.I₀
        (liftCompCoins (C := C) (K := K) (Dh := Dh) (encPt := encPt)
          (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl
          (drSendC (spqrDslHooks ℓ zeroPqxdhPrims C K decT encT)
            (coinE2EIface (coinOnlyIface ℓ Pt))
            (Γ := [.prod (e2eGsTy ℓ)
              (.prod .bool (.prod CryptoVerification.E2E.Costed.PlainT
                CryptoVerification.E2E.Costed.BV512))])
            (.pair (CryptoGames.SM.pGet (e2eGsSt (.fst .v0)) (.fst (.snd .v0)))
              (.snd (.snd .v0))))))
      (fun _ out =>
        GhostSnapTightW ℓ Pt (epMax + 1) out.1 ∧
        (aEnc ℓ Pt (.bytes 32) out.2).length ≤ 18 * ℓ + 2 ^ 20 ∧
        out.2.length ≤ 3 * ℓ + 2 ^ 18)
      (2 ^ 29 + 16384 * ℓ + 2 ^ 38 + 2 ^ 36) := by
  let inpE : Expr EOps
      [.prod (e2eGsTy ℓ)
        (.prod .bool (.prod CryptoVerification.E2E.Costed.PlainT
          CryptoVerification.E2E.Costed.BV512))]
      (.prod CryptoVerification.E2E.Costed.GhostStT
        (.prod CryptoVerification.E2E.Costed.PlainT CryptoVerification.E2E.Costed.BV512)) :=
    .pair (CryptoGames.SM.pGet (e2eGsSt (.fst .v0)) (.fst (.snd .v0))) (.snd (.snd .v0))
  refine hdr.ok_drSend_coin hepFit hep144 inpE (ok_liftOpFree (B := 2 ^ 29) ctx inpE rfl
    (fun ρ _ _ => by
      rcases ρ with _ | ⟨hd, _⟩
      simp only [inpE, e2eGsSt, liftExpr_pair, exprFitsW, exprFitsW_liftExpr_pGet]
      exact ⟨⟨trivial, trivial⟩, trivial⟩)
    (fun ρ hp _ => by
      obtain ⟨hgA, hgB⟩ := hP ρ hp; rcases ρ with _ | ⟨hd, _⟩; dsimp [envHd] at hgA hgB
      simp only [inpE, e2eGsSt, eval_liftExpr_pGet,
        liftExpr, liftVar, Expr.v0, Expr.eval, env_get_zero]
      by_cases hb0 : hd.2.1 = true <;> simp [hb0, hgA, hgB]) rfl)

/-- `ctx.OK` for lifted `e2eLeakE`, preserving `epoch` and establishing `Hop2GsMidSendInv done`. -/
theorem ok_e2eLeakE_send {done q : ℕ}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (hd : done < q) (h2qFit : Fits w (2 * q + 32))
    {Γ : List (Ty ESig)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (sE : Expr EOps Γ (e2eGsTy ℓ)) (epE : Expr EOps Γ .nat) {Bs Bep : ℕ}
    (hs : ctx.OK P (.ret (LE sE))
      (fun ρ gs => gs = (LE sE).eval ρ ∧ Hop2GsCoreInv ℓ Pt done gs) Bs)
    (hep : ctx.OK P (.ret (LE epE)) (fun _ (ep : ℕ) => ep ≤ 2 * done + 3) Bep) :
    ctx.OK P (.ret (LE (e2eLeakE sE epE)))
      (fun ρ gs' => Hop2GsMidSendInv ℓ Pt done gs' ∧ gs'.2.2.2.1 = ((LE sE).eval ρ).2.2.2.1)
      (Bs + Bep + 2 ^ 30) := by
  unfold e2eLeakE
  let leakBody : Expr EOps (.prod (e2eGsTy ℓ) .nat :: Γ) (e2eGsTy ℓ) :=
    .letE (CryptoGames.SM.maxOptE (e2eGsTL (.fst .v0)) (.snd .v0))
      (e2eGsMk (e2eGsSt (.fst .v1)) (e2eGsB (.fst .v1)) (e2eGsWin (.fst .v1))
        (e2eGsEpoch (.fst .v1)) (e2eGsIdx (.fst .v1)) (.some .v0) (e2eGsTrans (.fst .v1))
        (e2eGsChall (.fst .v1)) (e2eGsComp (.fst .v1)) (e2eGsMaxAcc (.fst .v1))
        (.cons .v0 (e2eGsLeaks (.fst .v1))) (e2eGsCorrs (.fst .v1)))
  refine ok_letE_lift (Be := Bs + Bep + 25600) ctx (.pair sE epE) leakBody (by omega)
    (ok_pairE_lift ctx sE epE hs hep) ?_
  refine (ok_liftOpFreeC (B := 2 ^ 29) ctx leakBody rfl ?_ ?_ ?_).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)
  · intro ρ1 ⟨_, ⟨_, hgs⟩, hep0⟩ _
    rcases ρ1 with _ | ⟨⟨gs0, ep0⟩, ρ0⟩; dsimp [envHd, envTl] at hgs hep0
    have hlk_fit : Fits w (gs0.2.2.2.2.2.2.2.2.2.2.1.length + 1) :=
      lt_of_le_of_lt (by have := hgs.2.2.2.2.2.2.2.2.2.2.2.1; omega) h2qFit
    dsimp only [leakBody, CryptoGames.SM.maxOptE, CryptoGames.SM.maxN, CryptoGames.SM.leN,
      e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans,
      e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
      liftExpr, liftVar, Expr.v0, Expr.v1, exprFitsW, Expr.eval]
    rcases htl0 : gs0.2.2.2.2.2.1 with _ | tlVal <;> simp [hlk_fit, htl0]
  · intro ρ1 ⟨_, ⟨hgs_eq, hgs⟩, hep0⟩ _
    rcases ρ1 with _ | ⟨⟨gs0, ep0⟩, ρ0⟩; dsimp [envHd, envTl] at hgs_eq hgs hep0
    obtain ⟨hgA, hgB, hepA, hepB, hiA, hiB, htL, htrL, htrB, hchL, hcoL, hlkL, hcrL⟩ := hgs
    refine ⟨⟨hgA, hgB, (hepA : (_ : ℕ) ≤ _).trans (Nat.le_succ _),
      (hepB : (_ : ℕ) ≤ _).trans (Nat.le_succ _), hiA, hiB, ?_, htrL, htrB, hchL, hcoL, ?_, hcrL⟩,
      by rw [envTl_cons, ← hgs_eq]; rfl⟩
    · intro m hm
      simp only [leakBody, CryptoGames.SM.maxOptE, CryptoGames.SM.maxN, CryptoGames.SM.leN,
        e2eGsMk, e2eGsTL, liftExpr, liftVar, Expr.v0, Expr.v1, Expr.eval,
        env_get_zero, env_get_succ] at hm
      rcases htl0 : gs0.2.2.2.2.2.1 with _ | tlVal
      · rw [htl0] at hm; exact Option.some.inj hm ▸ hep0
      · rw [htl0] at hm
        have htl_le : (tlVal : ℕ) ≤ 2 * done + 2 := htL tlVal htl0
        have hite : ∀ b : Bool, (if b = true then ep0 else tlVal) ≤ 2 * done + 3 := by
          rintro (_ | _); exact htl_le.trans (Nat.le_succ _); exact hep0
        exact Option.some.inj hm ▸ hite _
    · dsimp only [leakBody, e2eGsMk, e2eGsLeaks, liftExpr, liftVar, Expr.v0, Expr.v1, Expr.eval,
        env_get_zero, env_get_succ, List.length_cons]
      exact Nat.succ_le_succ hlkL
  · simp only [leakBody, CryptoGames.SM.maxOptE, CryptoGames.SM.maxN, CryptoGames.SM.leN,
      e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans,
      e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, Expr.cost, Expr.v0, Expr.v1]
    omega

/-- `ctx.OK` for lifted `e2eEpMgmtE 3 qepc`, advancing `Hop2GsCoreInv` to `Hop2GsMidSendInv`. -/
theorem ok_e2eEpMgmtE_send {done q qepc : ℕ}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (hd : done < q) (h2qFit : Fits w (2 * q + 32)) (hqepFit : Fits w (qepc + 2))
    {Γ : List (Ty ESig)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (sE : Expr EOps Γ (e2eGsTy ℓ)) (pE badE : Expr EOps Γ .bool) {Bs Bp Bbad : ℕ}
    (hs : ctx.OK P (.ret (LE sE)) (fun _ gs => Hop2GsCoreInv ℓ Pt done gs) Bs)
    (hp : ctx.OK P (.ret (LE pE)) (fun _ _ => True) Bp)
    (hbad : ctx.OK P (.ret (LE badE)) (fun _ _ => True) Bbad) :
    ctx.OK P (.ret (LE (e2eEpMgmtE 3 qepc sE pE badE)))
      (fun _ out => ∀ gs', out = some gs' → Hop2GsMidSendInv ℓ Pt done gs')
      (Bs + Bp + Bbad + 2 ^ 33) := by
  have hf64 := fits_of_lt64 ctx.hw64
  have hf0 := hf64 0 (by decide); have hf1 := hf64 1 (by decide)
  have hf2 := hf64 2 (by decide); have hf3 := hf64 3 (by decide)
  have hqep0 : Fits w qepc := lt_of_le_of_lt (by omega) hqepFit
  have hbits_qepc : bits qepc ≤ 193 := by
    have hlt : qepc < 2 ^ 192 := lt_of_lt_of_le hqep0 (Nat.pow_le_pow_right (by decide) ctx.hw192)
    unfold bits; rcases Nat.eq_zero_or_pos qepc with rfl | hpos
    · decide
    · have : Nat.log 2 qepc < 192 := (Nat.log_lt_iff_lt_pow (by decide) (by omega)).mpr hlt; omega
  unfold e2eEpMgmtE
  refine ok_letE_lift (Be := Bs + (Bp + Bbad + 25600) + 25600) ctx
    (.pair sE (.pair pE badE)) _ (by omega)
    (ok_pairE_lift ctx sE (.pair pE badE) hs (ok_pairE_lift ctx pE badE hp hbad)) ?_
  let Γ1 := Ty.prod (e2eGsTy ℓ) (.prod .bool .bool) :: Γ
  let P1 : Env (liftCtx (Pt := Pt) Γ1) → Prop :=
    fun ρ1 => P (envTl ρ1) ∧ Hop2GsCoreInv ℓ Pt done (envHd ρ1).1 ∧ True ∧ True
  let s0 : Expr EOps Γ1 (e2eGsTy ℓ) := .fst .v0
  let p0 : Expr EOps Γ1 .bool := .fst (.snd .v0)
  let bad0 : Expr EOps Γ1 .bool := .snd (.snd .v0)
  let epP : Expr EOps Γ1 .nat := CryptoGames.SM.pGet (e2eGsEpoch s0) p0
  let epNext : Expr EOps Γ1 .nat := .add epP (.nat 1)
  have hepFit : ∀ (gs0 : (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote),
      Hop2GsCoreInv ℓ Pt done gs0 →
      Fits w ((gs0.2.2.2.1.1 : ℕ) + 1) ∧ Fits w ((gs0.2.2.2.1.2 : ℕ) + 1) := fun gs0 hgs => by
    obtain ⟨_, _, hepA, hepB, _⟩ := hgs; change (_ : ℕ) ≤ 2 * done + 2 at hepA hepB
    exact ⟨lt_of_le_of_lt (by omega) h2qFit, lt_of_le_of_lt (by omega) h2qFit⟩
  have hnoneMid : ∀ {B0 : ℕ},
      ctx.OK P1 (.ret .none)
        (fun _ (out : Option (liftTy (Pt := Pt) (e2eGsTy ℓ)).denote) =>
          ∀ gs', out = some gs' → Hop2GsMidSendInv ℓ Pt done gs') B0 := fun {_} =>
    (ok_none ctx).conseq (fun _ _ => trivial)
      (fun _ _ _ hy _ h => by rw [hy] at h; cases h) (Nat.zero_le _)
  have hsends : ctx.OK P1 (.ret (LE (CryptoGames.SM.sendsInE p0 epNext))) (fun _ _ => True) (2 ^ 29) :=
    ok_liftOpFree (B := 2 ^ 29) ctx _ rfl (fun ρ1 ⟨_, hgs, _⟩ _ => by
      rcases ρ1 with _ | ⟨⟨gs0, p_v, _⟩, _⟩; dsimp [envHd] at hgs; change Bool at p_v
      obtain ⟨hA, hB⟩ := hepFit gs0 hgs
      dsimp only [s0, p0, epP, epNext, CryptoGames.SM.sendsInE, e2eGsEpoch]
      cases p_v <;> simp [exprFitsW_liftExpr_pGet, eval_liftExpr_pGet, liftExpr, liftVar, Expr.v0,
        exprFitsW, Expr.eval, hf0, hf1, hf2, hA, hB]) (fun _ _ _ => trivial) rfl
  refine (ok_iteE_plain (Bbody := 2 ^ 32) ctx (LE (CryptoGames.SM.sendsInE p0 epNext)) _ _
    hsends ?_ ?_).conseq (fun _ h => h) (fun _ _ _ h => h) (by omega)
  · have hlt_next : ctx.OK P1 (.ret (LE (.lt (.nat qepc) epNext))) (fun _ _ => True) (2 ^ 29) :=
      ok_liftOpFreeC (B := 2 ^ 29) ctx _ rfl (fun ρ1 ⟨_, hgs, _⟩ _ => by
        rcases ρ1 with _ | ⟨⟨gs0, p_v, _⟩, _⟩; dsimp [envHd] at hgs; change Bool at p_v
        obtain ⟨hA, hB⟩ := hepFit gs0 hgs; dsimp only [s0, p0, epP, epNext, e2eGsEpoch]
        cases p_v <;> simp [exprFitsW_liftExpr_pGet, eval_liftExpr_pGet, liftExpr, liftVar,
          Expr.v0, exprFitsW, Expr.eval, hqep0, hf1, hA, hB]) (fun _ _ _ => trivial)
        (by have hb1 : bits 1 = 1 := by decide
            dsimp only [s0, p0, epP, epNext, CryptoGames.SM.pGet, e2eGsEpoch,
              Expr.cost, Expr.v0, hb1]; omega)
    refine (ok_iteE_plain (Bbody := 2 ^ 31 + 2 ^ 30) ctx (LE (.lt (.nat qepc) epNext)) _ _
      hlt_next hnoneMid ?_).conseq (fun _ h => h) (fun _ _ _ h => h) (by decide)
    have hs0_ok : ctx.OK P1 (.ret (LE s0))
        (fun ρ1 gs => gs = (LE s0).eval ρ1 ∧ Hop2GsCoreInv ℓ Pt done gs) 2 :=
      (ok_fstE ctx (.var .zero) (ok_var ctx .zero)).conseq (fun _ _ => trivial)
        (fun ρ1 _ ⟨_, hgs, _⟩ ⟨_, h1, hp_eq⟩ => by
          rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; dsimp [envHd] at hgs
          rw [env_get_zero] at hp_eq; subst hp_eq h1; exact ⟨rfl, hgs⟩) (by decide)
    have hepNext_ok : ctx.OK P1 (.ret (LE epNext)) (fun _ (ep : ℕ) => ep ≤ 2 * done + 3) (2 ^ 29) :=
      ok_liftOpFree (B := 2 ^ 29) ctx epNext rfl
        (fun ρ1 ⟨_, hgs, _⟩ _ => by
          rcases ρ1 with _ | ⟨⟨gs0, p_v, _⟩, _⟩; dsimp [envHd] at hgs; change Bool at p_v
          obtain ⟨hA, hB⟩ := hepFit gs0 hgs; dsimp only [s0, p0, epP, epNext, e2eGsEpoch]
          cases p_v <;> simp [exprFitsW_liftExpr_pGet, eval_liftExpr_pGet, liftExpr, liftVar,
            Expr.v0, exprFitsW, Expr.eval, hf1, hA, hB])
        (fun ρ1 ⟨_, hgs, _⟩ _ => by
          rcases ρ1 with _ | ⟨⟨gs0, p_v, _⟩, _⟩; dsimp [envHd] at hgs; change Bool at p_v
          obtain ⟨_, _, hepA, hepB, _⟩ := hgs; dsimp only [s0, p0, epP, epNext, e2eGsEpoch]
          cases p_v <;> simp only [eval_liftExpr_pGet, liftExpr, liftVar, Expr.v0, Expr.eval,
            env_get_zero, ↓reduceIte, Bool.false_eq_true]
          · exact Nat.succ_le_succ hepA
          · exact Nat.succ_le_succ hepB) rfl
    have hcond_leak : ctx.OK P1 (.ret (LE (.and bad0 (.not (e2eSafeChE 3 s0 p0)))))
        (fun _ _ => True) (2 ^ 29) :=
      ok_liftOpFree (B := 2 ^ 29) ctx _ rfl (fun ρ1 ⟨_, hgs, _⟩ _ => by
        rcases ρ1 with _ | ⟨⟨gs0, p_v, bad_v⟩, _⟩; dsimp [envHd] at hgs; change Bool at p_v bad_v
        dsimp only [s0, p0, bad0, e2eSafeChE, CryptoGames.SM.healedByE, e2eGsEpoch, e2eGsTL]
        rcases htl0 : gs0.2.2.2.2.2.1 with _ | tlVal
        · simp [exprFitsW_liftExpr_pGet, liftExpr, liftVar, Expr.v0, exprFitsW, Expr.eval, htl0]
        · have htl_fit : Fits w ((tlVal : ℕ) + 3) :=
            lt_of_le_of_lt ((Nat.add_le_add_right (hgs.2.2.2.2.2.2.1 tlVal htl0) 3).trans (by omega)) h2qFit
          cases p_v <;> simp [exprFitsW_liftExpr_pGet, eval_liftExpr_pGet, CryptoGames.SM.leN,
            liftExpr, liftVar, Expr.v0, Expr.v1, exprFitsW, Expr.eval, htl0, hf3, htl_fit])
        (fun _ _ _ => trivial) rfl
    have hleak_ite : ctx.OK P1
        (.ret (LE (.ite (.and bad0 (.not (e2eSafeChE 3 s0 p0))) (e2eLeakE s0 epNext) s0)))
        (fun ρ1 s1 => Hop2GsMidSendInv ℓ Pt done s1 ∧ s1.2.2.2.1 = ((LE s0).eval ρ1).2.2.2.1)
        (2 ^ 31 + 2 ^ 20) :=
      (ok_iteE_plain (Bbody := 2 ^ 30 + 2 ^ 29 + 2) ctx _ _ _ hcond_leak
        (ok_e2eLeakE_send ctx hd h2qFit s0 epNext hs0_ok hepNext_ok)
        (hs0_ok.conseq (fun _ h => h)
          (fun _ _ _ ⟨heq, hc⟩ => ⟨hop2GsMidSendInv_of_core hc, by rw [heq]⟩) (by decide))).conseq
        (fun _ h => h) (fun _ _ _ h => h) (by decide)
    let epMgmtBody : Expr EOps (e2eGsTy ℓ :: Γ1) (.opt (e2eGsTy ℓ)) :=
      let s1 : Expr _ _ (e2eGsTy ℓ) := .v0; let p1 : Expr _ _ .bool := .fst (.snd .v1)
      .some (e2eGsMk (e2eGsSt s1) (e2eGsB s1) (e2eGsWin s1)
        (CryptoGames.SM.pSet (e2eGsEpoch s1) p1 (.add (CryptoGames.SM.pGet (e2eGsEpoch s1) p1) (.nat 1)))
        (CryptoGames.SM.pSet (e2eGsIdx s1) p1 (.nat 0))
        (e2eGsTL s1) (e2eGsTrans s1) (e2eGsChall s1) (e2eGsComp s1)
        (e2eGsMaxAcc s1) (e2eGsLeaks s1) (e2eGsCorrs s1))
    refine ok_letE_lift (Be := 2 ^ 31 + 2 ^ 20) ctx _ epMgmtBody (by decide) hleak_ite ?_
    refine (ok_liftOpFreeC (B := 2 ^ 29) ctx epMgmtBody rfl ?_ ?_ ?_).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by decide)
    · intro ρ2 ⟨⟨_, hgs0, _⟩, hs1, hep_eq⟩ _
      rcases ρ2 with _ | ⟨s1, _ | ⟨⟨gs0, p_v, _⟩, _⟩⟩; change Bool at p_v
      dsimp [envHd, envTl] at hgs0 hs1 hep_eq; obtain ⟨hA, hB⟩ := hepFit gs0 hgs0
      have hs1A : Fits w ((s1.2.2.2.1.1 : ℕ) + 1) := congrArg Prod.fst hep_eq ▸ hA
      have hs1B : Fits w ((s1.2.2.2.1.2 : ℕ) + 1) := congrArg Prod.snd hep_eq ▸ hB
      dsimp only [epMgmtBody, e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx,
        e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs]
      cases p_v <;> simp [exprFitsW_liftExpr_pSet, exprFitsW_liftExpr_pGet, eval_liftExpr_pGet,
        liftExpr, liftVar, Expr.v0, Expr.v1, exprFitsW, Expr.eval, hf0, hf1, hs1A, hs1B]
    · intro ρ2 ⟨⟨_, hgs0, _⟩, hs1, hep_eq⟩ _ gs' hsome
      rcases ρ2 with _ | ⟨s1, _ | ⟨⟨gs0, p_v, _⟩, _⟩⟩; change Bool at p_v
      dsimp [envHd, envTl] at hgs0 hs1 hep_eq
      obtain ⟨_, _, hepA0, hepB0, _⟩ := hgs0
      obtain ⟨hgA, hgB, _, _, hiA, hiB, htL, htrL, htrB, hchL, hcoL, hlkL, hcrL⟩ := hs1
      have hs1A : (s1.2.2.2.1.1 : ℕ) ≤ 2 * done + 2 := congrArg Prod.fst hep_eq ▸ hepA0
      have hs1B : (s1.2.2.2.1.2 : ℕ) ≤ 2 * done + 2 := congrArg Prod.snd hep_eq ▸ hepB0
      dsimp only [epMgmtBody, e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx,
        e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs] at hsome
      simp only [eval_liftExpr_pSet, eval_liftExpr_pGet,
        liftExpr, liftVar, Expr.v0, Expr.v1, Expr.eval, env_get_zero, env_get_succ] at hsome
      have hsome' := Option.some.inj hsome; subst hsome'
      cases p_v <;> simp only [↓reduceIte, Bool.false_eq_true]
      · exact ⟨hgA, hgB, Nat.succ_le_succ hs1A, hs1B.trans (Nat.le_succ _), Nat.zero_le _, hiB,
          htL, htrL, htrB, hchL, hcoL, hlkL, hcrL⟩
      · exact ⟨hgA, hgB, hs1A.trans (Nat.le_succ _), Nat.succ_le_succ hs1B, hiA, Nat.zero_le _,
          htL, htrL, htrB, hchL, hcoL, hlkL, hcrL⟩
    · have hb0 : bits 0 = 1 := by decide
      have hb1 : bits 1 = 1 := by decide
      simp only [epMgmtBody, CryptoGames.SM.pGet, CryptoGames.SM.pSet, e2eGsMk, e2eGsSt, e2eGsB,
        e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc,
        e2eGsLeaks, e2eGsCorrs, Expr.cost, Expr.v0, Expr.v1, hb0, hb1]; omega
  · have hlt_cur : ctx.OK P1 (.ret (LE (.lt (.nat qepc) epP))) (fun _ _ => True) (2 ^ 28) :=
      ok_liftOpFreeC (B := 2 ^ 28) ctx _ rfl
        (fun ρ1 _ _ => by
          rcases ρ1 with _ | ⟨⟨_, _, _⟩, _⟩; dsimp only [s0, p0, epP, e2eGsEpoch]
          simp [exprFitsW_liftExpr_pGet, liftExpr, liftVar, Expr.v0, exprFitsW, hqep0])
        (fun _ _ _ => trivial)
        (by dsimp only [s0, p0, epP, CryptoGames.SM.pGet, e2eGsEpoch, Expr.cost, Expr.v0]; omega)
    have hs0_mid : ctx.OK P1 (.ret (LE s0)) (fun _ gs0 => Hop2GsMidSendInv ℓ Pt done gs0) 2 :=
      (ok_fstE ctx (.var .zero) (ok_var ctx .zero)).conseq (fun _ _ => trivial)
        (fun ρ1 _ ⟨_, hgs, _⟩ ⟨_, h1, hp_eq⟩ => by
          rcases ρ1 with _ | ⟨⟨_, _⟩, _⟩; dsimp [envHd] at hgs
          rw [env_get_zero] at hp_eq; subst hp_eq h1; exact hop2GsMidSendInv_of_core hgs) (by decide)
    exact (ok_iteE_plain (Bbody := 2 ^ 25) ctx (LE (.lt (.nat qepc) epP)) _ _ hlt_cur hnoneMid
      ((ok_someE_lift ctx s0 hs0_mid).conseq (fun _ h => h)
        (fun _ _ _ ⟨_, heq, hmid⟩ _ hsome => by rw [heq] at hsome; exact Option.some.inj hsome ▸ hmid)
        (by decide))).conseq (fun _ h => h) (fun _ _ _ h => h) (by decide)

end SendSubOK

end StepPureAndDrHelpers

end Computational.Proofs.WordRAM.Session.SpkHop2StepSendSubSOK
