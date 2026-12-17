/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.WordRAM.Session.SpkDrSimCombinators  -- proof-setup: allow-public-import GhostSnapTightW appears in exported Hop-2 send/corrupt theorems
public import Computational.Proofs.WordRAM.Session.SpkHop2StepSendSubSOK  -- proof-setup: allow-public-import DrSimFullCerts, Hop2GsMidSendInv, and send-side helpers appear in exported Hop-2 send/corrupt theorems
import Computational.Proofs.E2E.Dsl.DrSessionSim
import Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping
import Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge
import Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step
import Computational.Proofs.WordRAM.Compile.Interface
import Computational.Proofs.WordRAM.Session.Fig8LiftSOK
import Computational.Proofs.WordRAM.Session.SpkHop2LiftKit
import Computational.Proofs.WordRAM.Session.SpkSessOKLib

public section

set_option autoImplicit false

open OracleComp OracleSpec
open CryptoGames.CKA (DHFun)
open CryptoGames.LibsignalSession (Crypto PublicKey)
open CryptoGames.SM (posTy)
open CryptoVerification.E2E (Bytes)
open CryptoVerification.LibsignalSpqrV1 (MlKem)
open MainSecurity (BitCodec Fits)
open ReductionDsl (BV512 Comp Env Expr Ops PlainT Ty UniformSamplerTag atomicSessionOps bits
  coinOnlyIface)
open Computational.Proofs.E2E.Dsl.DrSessionSim (drCrArmC e2eSamIfNec512C)
open Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping (e2eAcceptE e2eAfterCorrAllowedE
  e2eCompContainsE e2eCorrAllowedE e2eCorrOKE e2eDeleteE e2eEpMgmtE e2eGsB e2eGsChall e2eGsComp
  e2eGsCorrs e2eGsEpoch e2eGsIdx e2eGsLeaks e2eGsMaxAcc e2eGsMk e2eGsSt e2eGsTL e2eGsTrans e2eGsTy
  e2eGsWin e2eInWindowE e2eLeakE e2eRecComp e2eRecCt e2eRecMk e2eRecMsg e2eRecPos e2eRecordE
  e2eSafeChE e2eSendOKE smRCorrE)
open Computational.Proofs.Game.PromotedCostedReds.AtomicSessionBridge (coinE2EIface coinE2ESamplers
  liftCompCoins liftCtx liftExpr liftTy liftVar zeroPqxdhPrims)
open Computational.Proofs.Game.PromotedCostedReds.HaltedSpkHop2Step (chPreE2EC sendPostE2EC
  trPreE2EC)
open Computational.Proofs.WordRAM.Compile.Interface (exprFitsW)
open Computational.Proofs.WordRAM.Native.PqLay (aEnc)
open Computational.Proofs.WordRAM.Session.Fig8LiftSOK (envHd envTl)
open Computational.Proofs.WordRAM.Session.LiftCompileSessPt (withAtomicSmp)
open Computational.Proofs.WordRAM.Session.SpkDrSimCombinators (GhostSnapTightW)
open Computational.Proofs.WordRAM.Session.SpkHop2LiftKit.SpkLiftCtxExt (ok_bind ok_caseOpt_any
  ok_fstE ok_ite_any ok_none ok_sndE ok_var)
open Computational.Proofs.WordRAM.Session.SpkHop2PureKit (isNoGrowFixedPureE ok_eval20
  ok_letE_lift ok_noGrowFixedPureE ok_pairE_lift ok_trivial20)
open Computational.Proofs.WordRAM.Session.SpkSessOKLib (SpkLiftCtx)
open Computational.Proofs.WordRAM.Session.SpkHop2InitFinishSOK (Hop2GsCoreInv embedAtomicSmp
  fits_of_lt64 hop2GsCoreInv_mono)
open Computational.Proofs.WordRAM.Session.SpkHop2StepSendSubSOK (DrSimFullCerts Hop2GsMidSendInv
  env_get_succ env_get_zero eval_liftExpr_pGet eval_liftExpr_pSet exprFitsW_liftExpr_pGet
  exprFitsW_liftExpr_pSet isOpFreeE ok_drSendC_sendPost ok_e2eEpMgmtE_send ok_e2eLeakE_send
  ok_liftOpFree ok_liftOpFreeC)

namespace Computational.Proofs.WordRAM.Session.SpkHop2StepSendPreSOK

section StepSmBookkeeping

@[simp] theorem if_true_true (b : Bool) : (if b = true then True else True) = True := by
  cases b <;> rfl

private theorem if_bool_true_left (b : Bool) {P : Prop} (h : P) :
    (if b = true then True else P) := by cases b; exact h; trivial

theorem if_bool_both (b : Bool) {P Q : Prop} (hp : P) (hq : Q) :
    (if b = true then P else Q) := by cases b; exact hq; exact hp

section GsMkHelpers

variable {ℓ : ℕ} {Pt : Type} [DecidableEq Pt] [Zero Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ESig" => CryptoVerification.E2E.Costed.e2eSig ℓ
local notation "EOps" => CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "LE" => liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam)

@[simp] theorem exprFitsW_liftExpr_e2eGsMk {w : ℕ} [BitCodec Pt] {Γ : List (Ty ESig)}
    (a1 : Expr EOps Γ _) (a2 : Expr _ Γ _) (a3 : Expr _ Γ _) (a4 : Expr _ Γ _)
    (a5 : Expr _ Γ _) (a6 : Expr _ Γ _) (a7 : Expr _ Γ _) (a8 : Expr _ Γ _)
    (a9 : Expr _ Γ _) (a10 : Expr _ Γ _) (a11 : Expr _ Γ _) (a12 : Expr _ Γ _)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    exprFitsW w (aEnc ℓ Pt) (LE (e2eGsMk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)) ρ =
    (exprFitsW w (aEnc ℓ Pt) (LE a1) ρ ∧ exprFitsW w (aEnc ℓ Pt) (LE a2) ρ ∧
      exprFitsW w (aEnc ℓ Pt) (LE a3) ρ ∧ exprFitsW w (aEnc ℓ Pt) (LE a4) ρ ∧
      exprFitsW w (aEnc ℓ Pt) (LE a5) ρ ∧ exprFitsW w (aEnc ℓ Pt) (LE a6) ρ ∧
      exprFitsW w (aEnc ℓ Pt) (LE a7) ρ ∧ exprFitsW w (aEnc ℓ Pt) (LE a8) ρ ∧
      exprFitsW w (aEnc ℓ Pt) (LE a9) ρ ∧ exprFitsW w (aEnc ℓ Pt) (LE a10) ρ ∧
      exprFitsW w (aEnc ℓ Pt) (LE a11) ρ ∧ exprFitsW w (aEnc ℓ Pt) (LE a12) ρ) := rfl

@[simp] theorem eval_liftExpr_e2eGsMk {Γ : List (Ty ESig)}
    (a1 : Expr EOps Γ _) (a2 : Expr _ Γ _) (a3 : Expr _ Γ _) (a4 : Expr _ Γ _)
    (a5 : Expr _ Γ _) (a6 : Expr _ Γ _) (a7 : Expr _ Γ _) (a8 : Expr _ Γ _)
    (a9 : Expr _ Γ _) (a10 : Expr _ Γ _) (a11 : Expr _ Γ _) (a12 : Expr _ Γ _)
    (ρ : Env (liftCtx (Pt := Pt) Γ)) :
    (LE (e2eGsMk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12)).eval ρ =
    ((LE a1).eval ρ, (LE a2).eval ρ, (LE a3).eval ρ, (LE a4).eval ρ,
      (LE a5).eval ρ, (LE a6).eval ρ, (LE a7).eval ρ, (LE a8).eval ρ,
      (LE a9).eval ρ, (LE a10).eval ρ, (LE a11).eval ρ, (LE a12).eval ρ) := rfl

end GsMkHelpers

@[simp] theorem isOpFreeE_e2eGsMk {ℓ : ℕ} {O' : Ops (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (a1 : Expr O' Γ _) (a2 : Expr O' Γ _) (a3 : Expr O' Γ _) (a4 : Expr O' Γ _)
    (a5 : Expr O' Γ _) (a6 : Expr O' Γ _) (a7 : Expr O' Γ _) (a8 : Expr O' Γ _)
    (a9 : Expr O' Γ _) (a10 : Expr O' Γ _) (a11 : Expr O' Γ _) (a12 : Expr O' Γ _) :
    isOpFreeE (e2eGsMk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12) =
    (isOpFreeE a1 && (isOpFreeE a2 && (isOpFreeE a3 && (isOpFreeE a4 &&
      (isOpFreeE a5 && (isOpFreeE a6 && (isOpFreeE a7 && (isOpFreeE a8 &&
        (isOpFreeE a9 && (isOpFreeE a10 && (isOpFreeE a11 && isOpFreeE a12))))))))))) := rfl

@[simp] theorem cost_e2eGsMk {ℓ : ℕ} {O' : Ops (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (a1 : Expr O' Γ _) (a2 : Expr O' Γ _) (a3 : Expr O' Γ _) (a4 : Expr O' Γ _)
    (a5 : Expr O' Γ _) (a6 : Expr O' Γ _) (a7 : Expr O' Γ _) (a8 : Expr O' Γ _)
    (a9 : Expr O' Γ _) (a10 : Expr O' Γ _) (a11 : Expr O' Γ _) (a12 : Expr O' Γ _) :
    (e2eGsMk a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12).cost =
    11 + a1.cost + a2.cost + a3.cost + a4.cost + a5.cost + a6.cost +
      a7.cost + a8.cost + a9.cost + a10.cost + a11.cost + a12.cost := by
  dsimp only [e2eGsMk, Expr.cost]; omega

theorem isOpFreeE_e2eRecordE {ℓ q Δ : ℕ} {O' : Ops (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (s : Expr O' Γ (e2eGsTy ℓ)) (p : Expr O' Γ .bool)
    (st' : Expr O' Γ CryptoVerification.E2E.Costed.GhostStT)
    (pos : Expr O' Γ posTy) (m : Expr O' Γ CryptoVerification.E2E.Costed.PlainT)
    (ct : Expr O' Γ (CryptoVerification.E2E.Costed.B 32)) (isCh : Expr O' Γ .bool)
    (hs : isOpFreeE s = true) (hp : isOpFreeE p = true) (hst : isOpFreeE st' = true)
    (hpos : isOpFreeE pos = true) (hm : isOpFreeE m = true) (hct : isOpFreeE ct = true)
    (hch : isOpFreeE isCh = true) :
    isOpFreeE (e2eRecordE q Δ s p st' pos m ct isCh) = true := by
  simp only [e2eRecordE, e2eSafeChE, e2eCompContainsE, e2eRecMk, e2eRecPos, e2eRecMsg, e2eRecCt,
    e2eRecComp, CryptoGames.SM.healedByE, CryptoGames.SM.leN, CryptoGames.SM.pGet,
    CryptoGames.SM.pSet, CryptoGames.SM.posEq, CryptoGames.SM.posSender, CryptoGames.SM.posEpoch,
    CryptoGames.SM.posIdx, CryptoGames.SM.boolEq, CryptoGames.SM.orE, e2eGsMk, e2eGsSt, e2eGsB,
    e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc,
    e2eGsLeaks, e2eGsCorrs, isOpFreeE, Expr.v0, Expr.v1, Expr.v2,
    hs, hp, hst, hpos, hm, hct, hch]; rfl

theorem isOpFreeE_e2eAfterCorrAllowedE {ℓ : ℕ} {O' : Ops (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (s : Expr O' Γ (e2eGsTy ℓ)) (p : Expr O' Γ .bool)
    (hs : isOpFreeE s = true) (hp : isOpFreeE p = true) :
    isOpFreeE (e2eAfterCorrAllowedE s p) = true := by
  simp only [e2eAfterCorrAllowedE, e2eLeakE, CryptoGames.SM.maxOptE, CryptoGames.SM.maxN,
    CryptoGames.SM.leN, CryptoGames.SM.pGet, e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch,
    e2eGsIdx, e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
    isOpFreeE, Expr.v0, Expr.v1, hs, hp]; rfl

theorem isOpFreeE_e2eDeleteE {ℓ q : ℕ} {O' : Ops (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (s : Expr O' Γ (e2eGsTy ℓ)) (pos : Expr O' Γ posTy)
    (hs : isOpFreeE s = true) (hpos : isOpFreeE pos = true) :
    isOpFreeE (e2eDeleteE q s pos) = true := by
  simp only [e2eDeleteE, e2eRecPos, CryptoGames.SM.posEq, CryptoGames.SM.posSender,
    CryptoGames.SM.posEpoch, CryptoGames.SM.posIdx, CryptoGames.SM.boolEq, e2eGsMk, e2eGsSt,
    e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp,
    e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, isOpFreeE, Expr.v0, Expr.v1, Expr.v2, hs, hpos]; rfl

theorem isOpFreeE_e2eAcceptE {ℓ q : ℕ} {O' : Ops (CryptoVerification.E2E.Costed.e2eSig ℓ)}
    {Γ : List (Ty (CryptoVerification.E2E.Costed.e2eSig ℓ))}
    (s : Expr O' Γ (e2eGsTy ℓ)) (p : Expr O' Γ .bool)
    (st' : Expr O' Γ CryptoVerification.E2E.Costed.GhostStT) (pos : Expr O' Γ posTy)
    (hs : isOpFreeE s = true) (hp : isOpFreeE p = true)
    (hst : isOpFreeE st' = true) (hpos : isOpFreeE pos = true) :
    isOpFreeE (e2eAcceptE q s p st' pos) = true := by
  simp only [e2eAcceptE, e2eDeleteE, e2eRecPos, CryptoGames.SM.posEq, CryptoGames.SM.posSender,
    CryptoGames.SM.posEpoch, CryptoGames.SM.posIdx, CryptoGames.SM.boolEq, CryptoGames.SM.pGet,
    CryptoGames.SM.pSet, CryptoGames.SM.maxAccGet, CryptoGames.SM.maxAccSet, CryptoGames.SM.maxN,
    CryptoGames.SM.leN, e2eGsMk, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL,
    e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
    isOpFreeE, Expr.v0, Expr.v1, Expr.v2, hs, hp, hst, hpos]; rfl

section SendPreAndCorrOK

variable {ℓ w : ℕ} {Pt : Type} [BitCodec Pt] [DecidableEq Pt] [Zero Pt] [SampleableType Pt]
  {C : Crypto} {K : MlKem} {Dh : DHFun (BitVec 256) Pt}
  {encPt : Pt → Bytes} {encT : Pt → PublicKey} {decT : PublicKey → Option Pt} {lam : Pt}

local notation "ESig" => CryptoVerification.E2E.Costed.e2eSig ℓ
local notation "EOps" => CryptoVerification.E2E.Costed.e2eOps ℓ zeroPqxdhPrims C K decT encT
local notation "LE" => liftExpr (Pt := Pt) (C := C) (K := K) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam)
local notation "LCC" => liftCompCoins (C := C) (K := K) (Dh := Dh) (encPt := encPt)
  (encT := encT) (decT := decT) (lam := lam) (I' := coinOnlyIface ℓ Pt) rfl

private theorem ok_e2eSamIfNec512C (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    {Γ : List (Ty ESig)} {P : Env (liftCtx (Pt := Pt) Γ) → Prop}
    (optR : Expr EOps Γ (.opt CryptoVerification.E2E.Costed.BV512))
    (hng : isNoGrowFixedPureE (LE optR) = true) (hcost : 32768 * (LE optR).cost ≤ 2 ^ 20) :
    ctx.OK P (embedAtomicSmp ctx.I₀ (LCC (e2eSamIfNec512C
        (coinE2ESamplers (C := C) (K := K) (decT := decT) (encT := encT) (coinOnlyIface ℓ Pt))
        optR))) (fun _ _ => True) (2 ^ 22) := by
  change ctx.OK P (.caseOpt (LE optR)
    (.bind (.sample (I := withAtomicSmp ctx.I₀) (UniformSamplerTag.base .bv512) .unit)
      (.ret (.pair (.var .zero) (.bool false))))
    (.ret (.pair (.var .zero) (.bool true)))) (fun _ _ => True) (2 ^ 22)
  exact (ok_caseOpt_any (Bbody := 2 ^ 20 + 6) ctx (LE optR) _ _
    (ok_noGrowFixedPureE (Q := fun _ _ => True) (B := 2 ^ 20) ctx (LE optR)
      hng (fun _ _ _ => trivial) hcost)
    ((ok_bind ctx ctx.ok_draw512
      (ok_trivial20 ctx (.pair (.var .zero) (.bool false)) rfl rfl)).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by decide))
    ((ok_trivial20 ctx (.pair (.var .zero) (.bool true)) rfl rfl).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by decide))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by decide)

/-- Shared certificate skeleton for `trPreE2EC` and `chPreE2EC`. -/
private theorem ok_sendPreCore {done q qepc Bsome : ℕ}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (hd : done < q) (h2qFit : Fits w (2 * q + 32)) (hqepFit : Fits w (qepc + 2))
    (b0 : Ty ESig)
    {P : Env [liftTy (Pt := Pt) (.prod (e2eGsTy ℓ) (.prod .bool b0))] → Prop}
    (hP : ∀ ρ, P ρ → Hop2GsCoreInv ℓ Pt done (envHd ρ).1)
    (optR : Expr EOps [.prod (e2eGsTy ℓ) (.prod .bool b0)] (.opt CryptoVerification.E2E.Costed.BV512))
    (hng : isNoGrowFixedPureE (LE optR) = true) (hcost : 32768 * (LE optR).cost ≤ 2 ^ 20)
    (someBr : Comp EOps (coinE2EIface (coinOnlyIface ℓ Pt))
      [e2eGsTy ℓ, .prod CryptoVerification.E2E.Costed.BV512 .bool,
        .prod (e2eGsTy ℓ) (.prod .bool b0)]
      (.opt (.prod (e2eGsTy ℓ) (.prod CryptoVerification.E2E.Costed.PlainT
        CryptoVerification.E2E.Costed.BV512))))
    (hBsome : Bsome ≤ 2 ^ 29 + 2 ^ 20)
    (hsome : ctx.OK
      (fun ρ'' : Env (liftCtx (Pt := Pt) [e2eGsTy ℓ,
          .prod CryptoVerification.E2E.Costed.BV512 .bool,
          .prod (e2eGsTy ℓ) (.prod .bool b0)]) =>
        ((P (envTl (envTl ρ'')) ∧ True) ∧ True) ∧
        (∀ gs', some (envHd ρ'') = some gs' → Hop2GsMidSendInv ℓ Pt done gs'))
      (embedAtomicSmp ctx.I₀ (LCC someBr))
      (fun _ out => ∀ v, out = some v → Hop2GsMidSendInv ℓ Pt done v.1) Bsome) :
    ctx.OK P
      (embedAtomicSmp ctx.I₀ (LCC
        (.ite (CryptoGames.SM.orE (.not (e2eSendOKE (.fst .v0) (.fst (.snd .v0)))) (e2eGsWin (.fst .v0)))
          (.ret .none)
          (.bind (e2eSamIfNec512C (coinE2ESamplers (coinOnlyIface ℓ Pt)) optR)
            (.caseOpt (e2eEpMgmtE 3 qepc (.fst .v1) (.fst (.snd .v1)) (.snd .v0))
              (.ret .none) someBr)))))
      (fun _ out => ∀ v, out = some v → Hop2GsMidSendInv ℓ Pt done v.1) (2 ^ 34) := by
  have hf0 := fits_of_lt64 ctx.hw64 0 (by decide)
  let tArgE : Ty ESig := .prod (e2eGsTy ℓ) (.prod .bool b0)
  let Γ1 : List (Ty ESig) := [.prod CryptoVerification.E2E.Costed.BV512 .bool, tArgE]
  let tOut := Ty.opt (.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod PlainT BV512))
  let Qmid : ∀ {Δ : List (Ty (ReductionDsl.atomicSig ℓ Pt))}, Env Δ → tOut.denote → Prop :=
    fun _ out => ∀ v, out = some v → Hop2GsMidSendInv ℓ Pt done v.1
  have hcond : ctx.OK P
      (.ret (LE (CryptoGames.SM.orE (.not (e2eSendOKE (.fst (.v0 : Expr EOps [tArgE] _))
        (.fst (.snd .v0)))) (e2eGsWin (.fst .v0))))) (fun _ _ => True) (2 ^ 29) :=
    ok_liftOpFreeC (B := 2 ^ 29) ctx (Γ := [tArgE])
      (CryptoGames.SM.orE (.not (e2eSendOKE (.fst .v0) (.fst (.snd .v0)))) (e2eGsWin (.fst .v0))) rfl
      (fun ρ _ _ => by
        rcases ρ with _ | ⟨_, _⟩
        simp only [CryptoGames.SM.orE, e2eSendOKE, e2eGsEpoch, e2eGsWin,
          liftExpr, liftVar, Expr.v0, exprFitsW, Expr.eval, env_get_zero, hf0]
        exact ⟨⟨⟨trivial, trivial⟩, trivial, trivial, trivial⟩, if_bool_true_left _ trivial⟩)
      (fun _ _ _ => trivial)
      (by have hs := Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.cost_e2eSendOKE_le
            (ℓ := ℓ) (O' := EOps) (.fst (.v0 : Expr EOps [tArgE] _)) (.fst (.snd .v0))
          simp only [CryptoGames.SM.orE, e2eGsWin, Expr.cost, Expr.v0] at hs ⊢; omega)
  have hnone : ∀ {Δ} {P0 : Env Δ → Prop} {B0 : ℕ},
      ctx.OK P0 (.ret (.none : Expr _ Δ tOut)) Qmid B0 := fun {_} {_} {_} =>
    (ok_none ctx).conseq (fun _ h => h)
      (fun _ _ _ hn _ hs => by rw [hn] at hs; cases hs) (Nat.zero_le _)
  let P1 : Env (liftCtx (Pt := Pt) Γ1) → Prop := fun ρ' => (P (envTl ρ') ∧ True) ∧ True
  have hgs1 : ctx.OK P1 (.ret (LE ((.fst .v1) : Expr EOps Γ1 _)))
      (fun _ gs => Hop2GsCoreInv ℓ Pt done gs) (2 ^ 20) :=
    (ok_eval20 (P := P1) ctx _ rfl rfl).conseq (fun _ h => h)
      (fun ρ' gs hP1 hgs_eq => by
        obtain ⟨⟨hp, _⟩, _⟩ := hP1
        rcases ρ' with _ | ⟨_, _ | ⟨arg0, _⟩⟩
        rw [hgs_eq]; exact hP _ hp) le_rfl
  have hep := ok_e2eEpMgmtE_send (Γ := Γ1) ctx hd h2qFit hqepFit
    (.fst .v1) (.fst (.snd .v1)) (.snd .v0) hgs1
    (ok_trivial20 ctx _ rfl rfl) (ok_trivial20 ctx _ rfl rfl)
  have hcase := ok_caseOpt_any (t := tOut) (Q := Qmid) (Bbody := Bsome) ctx
    (LE (e2eEpMgmtE 3 qepc (.fst (.v1 : Expr EOps Γ1 _)) (.fst (.snd .v1)) (.snd .v0)))
    _ _ hep hnone hsome
  have helse := (ok_bind (b := tOut) (Qb := Qmid) ctx
    (ok_e2eSamIfNec512C (Γ := [tArgE]) (P := fun ρ => P ρ ∧ True) ctx optR hng hcost)
    hcase).conseq (B' := 2 ^ 33 + 2 ^ 30) (fun _ h => h) (fun _ _ _ h => h) (by omega)
  exact (ok_ite_any (Bbody := 2 ^ 33 + 2 ^ 30) ctx _ _ _ hcond hnone helse).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by decide)

/-- `ctx.OK` for lifted `trPreE2EC qepc` (`≤ 2 ^ 34`), establishing `Hop2GsMidSendInv done` when `some`. -/
theorem ok_trPreE2EC {done q qepc : ℕ}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (hd : done < q) (h2qFit : Fits w (2 * q + 32)) (hqepFit : Fits w (qepc + 2))
    {P : Env [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (.prod PlainT (.opt BV512)))] → Prop}
    (hP : ∀ ρ, P ρ → Hop2GsCoreInv ℓ Pt done (envHd ρ).1) :
    ctx.OK P (embedAtomicSmp ctx.I₀ (LCC (trPreE2EC (ℓ := ℓ) (Pt := Pt) C K encT decT qepc)))
      (fun _ out => ∀ v, out = some v → Hop2GsMidSendInv ℓ Pt done v.1) (2 ^ 34) := by
  dsimp only [trPreE2EC]
  refine ok_sendPreCore (Bsome := 2 ^ 20) ctx hd h2qFit hqepFit
    (.prod CryptoVerification.E2E.Costed.PlainT (.opt CryptoVerification.E2E.Costed.BV512)) hP
    (.snd (.snd (.snd .v0))) rfl (by dsimp [liftExpr, liftVar, Expr.v0, Expr.cost]; decide)
    (.ret (.some (.pair .v0 (.pair (.fst (.snd (.snd .v2))) (.fst .v1))))) (by decide) ?_
  exact (ok_eval20 ctx _ rfl rfl).conseq (fun _ h => h)
    (fun ρ'' _ ⟨_, hmid⟩ hout _ hv => by
      rcases ρ'' with _ | ⟨gs', _ | ⟨_, _ | ⟨_, _⟩⟩⟩
      rw [hout] at hv; cases hv; exact hmid gs' rfl) le_rfl

/-- `ctx.OK` for lifted `chPreE2EC qepc` (`≤ 2 ^ 34`), establishing `Hop2GsMidSendInv done` when `some`. -/
theorem ok_chPreE2EC {done q qepc : ℕ}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (hd : done < q) (h2qFit : Fits w (2 * q + 32)) (hqepFit : Fits w (qepc + 2))
    {P : Env [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ))
      (.prod .bool (.prod PlainT (.prod PlainT (.opt BV512))))] → Prop}
    (hP : ∀ ρ, P ρ → Hop2GsCoreInv ℓ Pt done (envHd ρ).1) :
    ctx.OK P (embedAtomicSmp ctx.I₀ (LCC (chPreE2EC (ℓ := ℓ) (Pt := Pt) C K encT decT qepc)))
      (fun _ out => ∀ v, out = some v → Hop2GsMidSendInv ℓ Pt done v.1) (2 ^ 34) := by
  have hf3 := fits_of_lt64 ctx.hw64 3 (by decide)
  dsimp only [chPreE2EC]
  let b0 : Ty ESig := .prod CryptoVerification.E2E.Costed.PlainT
    (.prod CryptoVerification.E2E.Costed.PlainT (.opt CryptoVerification.E2E.Costed.BV512))
  refine ok_sendPreCore (Bsome := 2 ^ 29 + 2 ^ 20) ctx hd h2qFit hqepFit b0 hP
    (.snd (.snd (.snd (.snd .v0)))) rfl (by dsimp [liftExpr, liftVar, Expr.v0, Expr.cost]; decide)
    (.ite (.not (e2eSafeChE 3 .v0 (.fst (.snd .v2)))) (.ret .none)
      (.ret (.some (.pair .v0 (.pair (.ite (e2eGsB (.fst .v2))
        (.fst (.snd (.snd (.snd .v2)))) (.fst (.snd (.snd .v2)))) (.fst .v1)))))) le_rfl ?_
  let Γ2 : List (Ty ESig) :=
    [e2eGsTy ℓ, .prod CryptoVerification.E2E.Costed.BV512 .bool, .prod (e2eGsTy ℓ) (.prod .bool b0)]
  let P2 : Env (liftCtx (Pt := Pt) Γ2) → Prop := fun ρ'' =>
    ((P (envTl (envTl ρ'')) ∧ True) ∧ True) ∧
    (∀ gs', some (envHd ρ'') = some gs' → Hop2GsMidSendInv ℓ Pt done gs')
  have hsafe : ctx.OK P2 (.ret (LE ((.not (e2eSafeChE 3 .v0 (.fst (.snd .v2)))) : Expr EOps Γ2 .bool)))
      (fun _ _ => True) (2 ^ 29) :=
    ok_liftOpFree (B := 2 ^ 29) ctx _ rfl (fun ρ'' ⟨_, hmid⟩ _ => by
      rcases ρ'' with _ | ⟨gs', _ | ⟨_, _ | ⟨_, _⟩⟩⟩
      have htL := (hmid gs' rfl).2.2.2.2.2.2.1
      dsimp only [e2eSafeChE, CryptoGames.SM.healedByE, CryptoGames.SM.leN, e2eGsTL, e2eGsEpoch]
      rcases htl0 : gs'.2.2.2.2.2.1 with _ | tlVal
      · simp [liftExpr, liftVar, Expr.v0, Expr.v1, Expr.v2, exprFitsW, Expr.eval, htl0]
      · have htl_fit : Fits w ((tlVal : ℕ) + 3) :=
          lt_of_le_of_lt ((Nat.add_le_add_right (htL tlVal htl0) 3).trans (by omega)) h2qFit
        simp [exprFitsW_liftExpr_pGet, liftExpr, liftVar, Expr.v0, Expr.v1, Expr.v2,
          exprFitsW, Expr.eval, htl0, hf3, htl_fit]) (fun _ _ _ => trivial) rfl
  exact ok_ite_any (Bbody := 2 ^ 20) ctx _ _ _ hsafe
    ((ok_none ctx).conseq (fun _ h => h) (fun _ _ _ hn _ hs => by rw [hn] at hs; cases hs) (by decide))
    ((ok_eval20 ctx _ rfl rfl).conseq (fun _ h => h)
      (fun ρ'' _ ⟨⟨_, hmid⟩, _⟩ hout _ hv => by
        rcases ρ'' with _ | ⟨gs', _ | ⟨_, _ | ⟨_, _⟩⟩⟩
        rw [hout] at hv; cases hv; exact hmid gs' rfl) le_rfl)

/-- `ctx.OK` for lifted `sendPostE2EC q isChall`, advancing `Hop2GsMidSendInv done` to
`Hop2GsCoreInv (done + 1)` and bounding `|aEnc out.1|` and `out.1.length`. -/
theorem ok_sendPostE2EC {done q : ℕ}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam) (hdr : DrSimFullCerts ctx)
    (isChall : Bool) (hd : done < q) (h2qFit : Fits w (2 * q + 32)) (h2q144 : 2 * q + 32 ≤ 2 ^ 144)
    {P : Env [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) (.prod .bool (.prod PlainT BV512))] → Prop}
    (hP : ∀ ρ, P ρ → Hop2GsMidSendInv ℓ Pt done (envHd ρ).1) :
    ctx.OK P (embedAtomicSmp ctx.I₀ (LCC (sendPostE2EC (ℓ := ℓ) (Pt := Pt) C K encT decT q isChall)))
      (fun _ out => (aEnc ℓ Pt (.bytes 32) out.1).length ≤ 18 * ℓ + 2 ^ 20 ∧
        out.1.length ≤ 3 * ℓ + 2 ^ 18 ∧ Hop2GsCoreInv ℓ Pt (done + 1) out.2)
      (16384 * ℓ + q * 2 ^ 28 + 2 ^ 38 + 2 ^ 36 + 2 ^ 31) := by
  have hf64 := fits_of_lt64 ctx.hw64
  have hqFit : Fits w q := lt_of_le_of_lt (by omega) h2qFit
  dsimp only [sendPostE2EC]
  have hdr_c := ok_drSendC_sendPost (epMax := 2 * done + 2) ctx hdr
    (lt_of_le_of_lt (by omega) h2qFit) (by omega) (fun ρ hp => ⟨(hP ρ hp).1, (hP ρ hp).2.1⟩)
  let tArgE : Ty ESig := .prod (e2eGsTy ℓ) (.prod .bool
    (.prod CryptoVerification.E2E.Costed.PlainT CryptoVerification.E2E.Costed.BV512))
  let Γ1 : List (Ty ESig) :=
    [.prod CryptoVerification.E2E.Costed.GhostStT (CryptoVerification.E2E.Costed.B 32), tArgE]
  let P_post : Env (liftCtx (Pt := Pt) Γ1) → Prop := fun ρ' =>
    P (envTl ρ') ∧ GhostSnapTightW ℓ Pt (2 * done + 3) (envHd ρ').1 ∧
    (aEnc ℓ Pt (.bytes 32) (envHd ρ').2).length ≤ 18 * ℓ + 2 ^ 20 ∧
    (envHd ρ').2.length ≤ 3 * ℓ + 2 ^ 18
  let pos1E : Expr EOps Γ1 posTy := .pair (.fst (.snd .v1))
    (.pair (CryptoGames.SM.pGet (e2eGsEpoch (.fst .v1)) (.fst (.snd .v1)))
      (.add (CryptoGames.SM.pGet (e2eGsIdx (.fst .v1)) (.fst (.snd .v1))) (.nat 1)))
  have hct1 : ctx.OK P_post (.ret (LE ((.snd .v0) : Expr EOps Γ1 _)))
      (fun _ (ct' : Bytes) => (aEnc ℓ Pt (.bytes 32) ct').length ≤ 18 * ℓ + 2 ^ 20 ∧
        ct'.length ≤ 3 * ℓ + 2 ^ 18) 2 :=
    (ok_sndE ctx (.var .zero) (ok_var ctx .zero)).conseq (fun _ h => h)
      (fun ρ' _ ⟨_, _, hctA, hctL⟩ ⟨_, h1, hp_eq⟩ => by
        rcases ρ' with _ | ⟨⟨_, _⟩, _⟩; dsimp [envHd] at hctA hctL
        rw [env_get_zero] at hp_eq; subst hp_eq h1; exact ⟨hctA, hctL⟩) (by decide)
  have hrec : ctx.OK P_post
      (.ret (LE (e2eRecordE q 3 (.fst .v1) (.fst (.snd .v1)) (.fst .v0) pos1E
        (.fst (.snd (.snd .v1))) (.snd .v0) (.bool isChall))))
      (fun _ gs' => Hop2GsCoreInv ℓ Pt (done + 1) gs') (q * 2 ^ 28 + 2 ^ 30) := by
    unfold e2eRecordE
    let tTopE : Ty ESig := .prod (e2eGsTy ℓ) (.prod .bool (.prod CryptoVerification.E2E.Costed.GhostStT
      (.prod posTy (.prod CryptoVerification.E2E.Costed.PlainT
        (.prod (CryptoVerification.E2E.Costed.B 32) .bool)))))
    let topRaw : Expr EOps Γ1 tTopE := .pair (.fst .v1) (.pair (.fst (.snd .v1)) (.pair (.fst .v0)
      (.pair pos1E (.pair (.fst (.snd (.snd .v1))) (.pair (.snd .v0) (.bool isChall))))))
    have htop : ctx.OK P_post (.ret (LE topRaw))
        (fun _ top => Hop2GsMidSendInv ℓ Pt done top.1 ∧
          GhostSnapTightW ℓ Pt (2 * done + 3) top.2.2.1 ∧ top.2.2.2.1.1 = top.2.1 ∧
          (top.2.2.2.1.2.1 : ℕ) ≤ 2 * done + 3 ∧ (top.2.2.2.1.2.2 : ℕ) ≤ done + 1 ∧
          (aEnc ℓ Pt (.bytes 32) top.2.2.2.2.2.1).length ≤ 18 * ℓ + 2 ^ 20) (2 ^ 26) :=
      ok_liftOpFreeC (B := 2 ^ 26) ctx topRaw
        (by simp only [topRaw, pos1E, CryptoGames.SM.pGet, e2eGsEpoch, e2eGsIdx, isOpFreeE,
              Expr.v0, Expr.v1]; rfl)
        (fun ρ' ⟨hp, _⟩ _ => by
          have hmid := hP (envTl ρ') hp
          rcases ρ' with _ | ⟨⟨_, _⟩, _ | ⟨⟨gs1, p1, _, _⟩, _⟩⟩
          dsimp [envHd, envTl] at hmid; obtain ⟨_, _, _, _, hiA, hiB, _⟩ := hmid
          change (_ : ℕ) ≤ done at hiA hiB; change Bool at p1
          have hidxA : Fits w ((gs1.2.2.2.2.1.1 : ℕ) + 1) := lt_of_le_of_lt (by omega) h2qFit
          have hidxB : Fits w ((gs1.2.2.2.2.1.2 : ℕ) + 1) := lt_of_le_of_lt (by omega) h2qFit
          have hf1 := hf64 1 (by decide)
          dsimp only [topRaw, pos1E, e2eGsEpoch, e2eGsIdx]
          cases p1 <;> simp [exprFitsW_liftExpr_pGet, eval_liftExpr_pGet, liftExpr, liftVar,
            Expr.v0, Expr.v1, exprFitsW, Expr.eval, hf1, hidxA, hidxB])
        (fun ρ' ⟨hp, hst', hctA, _⟩ _ => by
          have hmid := hP (envTl ρ') hp
          rcases ρ' with _ | ⟨⟨_, _⟩, _ | ⟨⟨_, p1, _, _⟩, _⟩⟩
          dsimp [envHd, envTl] at hmid hst' hctA
          have ⟨_, _, hepA, hepB, hiA, hiB, _⟩ := hmid; change Bool at p1
          dsimp only [topRaw, pos1E, e2eGsEpoch, e2eGsIdx]
          cases p1 <;> simp only [eval_liftExpr_pGet, liftExpr, liftVar, Expr.v0, Expr.v1,
            Expr.eval, env_get_zero, env_get_succ, ↓reduceIte, Bool.false_eq_true, eq_self]
          · exact ⟨hmid, hst', trivial, hepA, Nat.succ_le_succ hiA, hctA⟩
          · exact ⟨hmid, hst', trivial, hepB, Nat.succ_le_succ hiB, hctA⟩)
        (by have hb1 : bits 1 = 1 := by decide
            simp only [topRaw, pos1E, CryptoGames.SM.pGet, e2eGsEpoch, e2eGsIdx,
              Expr.cost, Expr.v0, Expr.v1, hb1]; omega)
    let Γ2 : List (Ty ESig) := tTopE :: Γ1
    let flagsE : Expr EOps Γ2 (.prod .bool .bool) :=
      .pair (e2eSafeChE 3 (.fst .v0) (.fst (.snd .v0)))
        (e2eCompContainsE q (.fst .v0) (.fst (.snd (.snd (.snd .v0)))))
    let recBody : Expr EOps (.prod .bool .bool :: Γ2) (e2eGsTy ℓ) :=
      let s0 := Expr.fst (.v1 : Expr EOps (.prod .bool .bool :: Γ2) tTopE)
      let p0 := Expr.fst (.snd .v1); let st0 := Expr.fst (.snd (.snd .v1))
      let pos0 := Expr.fst (.snd (.snd (.snd .v1)))
      let headRec := e2eRecMk pos0 (.fst (.snd (.snd (.snd (.snd .v1)))))
        (.fst (.snd (.snd (.snd (.snd (.snd .v1)))))) (CryptoGames.SM.orE (.not (.fst .v0)) (.snd .v0))
      let tailTrans := Expr.mapB q (e2eGsTrans s0)
        (e2eRecMk (e2eRecPos .v0) (e2eRecMsg .v0) (e2eRecCt .v0)
          (CryptoGames.SM.orE (.and (.not (.fst .v1))
            (CryptoGames.SM.posEq (e2eRecPos .v0) (.fst (.snd (.snd (.snd .v2)))))) (e2eRecComp .v0)))
      e2eGsMk (CryptoGames.SM.pSet (e2eGsSt s0) p0 st0) (e2eGsB s0) (e2eGsWin s0) (e2eGsEpoch s0)
        (CryptoGames.SM.pSet (e2eGsIdx s0) p0 (CryptoGames.SM.posIdx pos0)) (e2eGsTL s0)
        (.cons headRec tailTrans)
        (.ite (.snd (.snd (.snd (.snd (.snd (.snd .v1)))))) (.cons pos0 (e2eGsChall s0)) (e2eGsChall s0))
        (.ite (CryptoGames.SM.orE (.fst .v0) (.snd .v0)) (e2eGsComp s0) (.cons pos0 (e2eGsComp s0)))
        (e2eGsMaxAcc s0) (e2eGsLeaks s0) (e2eGsCorrs s0)
    refine ok_letE_lift (Be := 2 ^ 26) ctx topRaw (.letE flagsE recBody) (by omega) htop ?_
    let P2 : Env (liftCtx (Pt := Pt) Γ2) → Prop := fun ρ₂ =>
      P_post (envTl ρ₂) ∧ Hop2GsMidSendInv ℓ Pt done (envHd ρ₂).1 ∧
      GhostSnapTightW ℓ Pt (2 * done + 3) (envHd ρ₂).2.2.1 ∧
      (envHd ρ₂).2.2.2.1.1 = (envHd ρ₂).2.1 ∧ ((envHd ρ₂).2.2.2.1.2.1 : ℕ) ≤ 2 * done + 3 ∧
      ((envHd ρ₂).2.2.2.1.2.2 : ℕ) ≤ done + 1 ∧
      (aEnc ℓ Pt (.bytes 32) (envHd ρ₂).2.2.2.2.2.1).length ≤ 18 * ℓ + 2 ^ 20
    have hflags : ctx.OK P2 (.ret (LE flagsE)) (fun _ _ => True) (q * 2 ^ 27 + 2 ^ 27) :=
      ok_liftOpFreeC (B := q * 2 ^ 27 + 2 ^ 27) ctx flagsE rfl
        (fun ρ₂ ⟨_, hmid, _⟩ _ => by
          rcases ρ₂ with _ | ⟨⟨gs2, _⟩, _⟩; dsimp [envHd] at hmid
          have hf3 := hf64 3 (by decide)
          dsimp only [flagsE, e2eSafeChE, e2eCompContainsE, CryptoGames.SM.healedByE,
            CryptoGames.SM.leN, CryptoGames.SM.posEq, CryptoGames.SM.posSender,
            CryptoGames.SM.posEpoch, CryptoGames.SM.posIdx, CryptoGames.SM.boolEq,
            e2eGsTL, e2eGsEpoch, e2eGsComp]
          refine ⟨?_, by simp [liftExpr, liftVar, Expr.v0, Expr.v1, exprFitsW, Expr.eval, hqFit]⟩
          rcases htl0 : gs2.2.2.2.2.2.1 with _ | tlVal
          · simp [liftExpr, liftVar, Expr.v0, Expr.v1, exprFitsW, Expr.eval, htl0]
          · have htl_fit : Fits w ((tlVal : ℕ) + 3) :=
              lt_of_le_of_lt ((Nat.add_le_add_right (hmid.2.2.2.2.2.2.1 tlVal htl0) 3).trans
                (by omega)) h2qFit
            simp [exprFitsW_liftExpr_pGet, liftExpr, liftVar, Expr.v0, Expr.v1, exprFitsW,
              Expr.eval, htl0, hf3, htl_fit])
        (fun _ _ _ => trivial)
        (by have hs := Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.cost_e2eSafeChE_le
              (ℓ := ℓ) (O' := EOps) 3 (.fst (.v0 : Expr EOps Γ2 _)) (.fst (.snd .v0))
            have hc := Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.cost_e2eCompContainsE_le
              (ℓ := ℓ) (O' := EOps) q (.fst (.v0 : Expr EOps Γ2 _)) (.fst (.snd (.snd (.snd .v0))))
            have hb3 : bits 3 = 2 := by decide
            simp only [flagsE, Expr.cost, Expr.v0, hb3] at hs hc ⊢; omega)
    refine ok_letE_lift (Q := fun _ gs' => Hop2GsCoreInv ℓ Pt (done + 1) gs')
      (Be := q * 2 ^ 27 + 2 ^ 27) ctx flagsE recBody (by omega) hflags ?_
    refine (ok_liftOpFreeC (Q := fun _ gs' => Hop2GsCoreInv ℓ Pt (done + 1) gs')
      (B := q * 2 ^ 27 + 2 ^ 29) ctx recBody
      (by simp only [recBody, isOpFreeE_e2eGsMk, e2eRecMk, e2eRecPos, e2eRecMsg, e2eRecCt,
            e2eRecComp, CryptoGames.SM.pSet, CryptoGames.SM.posEq, CryptoGames.SM.posSender,
            CryptoGames.SM.posEpoch, CryptoGames.SM.posIdx, CryptoGames.SM.boolEq,
            CryptoGames.SM.orE, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL,
            e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
            isOpFreeE, Expr.v0, Expr.v1, Expr.v2]; rfl)
      (fun ρ₃ ⟨⟨_, hmid, _⟩, _⟩ _ => by
        rcases ρ₃ with _ | ⟨⟨safe0, inComp0⟩, _ | ⟨⟨gs2, p2, _, _, _, _, ch2⟩, _⟩⟩
        dsimp [envHd, envTl] at hmid; change Bool at safe0 inComp0 p2 ch2
        obtain ⟨_, _, _, _, _, _, _, _, _, hchL, hcoL, _, _⟩ := hmid
        have htr_fit : Fits w (((gs2.2.2.2.2.2.2.1.take q).length) + 1) :=
          lt_of_le_of_lt (by have := List.length_take_le q gs2.2.2.2.2.2.2.1; omega) h2qFit
        have hch_fit : Fits w (gs2.2.2.2.2.2.2.2.1.length + 1) :=
          lt_of_le_of_lt ((Nat.add_le_add_right hchL 1).trans (by omega)) h2qFit
        have hco_fit : Fits w (gs2.2.2.2.2.2.2.2.2.1.length + 1) :=
          lt_of_le_of_lt ((Nat.add_le_add_right hcoL 1).trans (by omega)) h2qFit
        dsimp only [recBody]; rw [exprFitsW_liftExpr_e2eGsMk]
        simp only [e2eRecMk, e2eRecPos, e2eRecMsg, e2eRecCt, e2eRecComp, CryptoGames.SM.posEq,
          CryptoGames.SM.posSender, CryptoGames.SM.posEpoch, CryptoGames.SM.posIdx,
          CryptoGames.SM.boolEq, CryptoGames.SM.orE, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch,
          e2eGsIdx, e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks,
          e2eGsCorrs, exprFitsW_liftExpr_pSet, liftExpr, liftVar, Expr.v0, Expr.v1, Expr.v2,
          exprFitsW, Expr.eval, env_get_zero, env_get_succ, List.length_map,
          hqFit, htr_fit, true_and, and_true]
        cases ch2 <;> cases safe0 <;> cases inComp0 <;> simp [hch_fit, hco_fit])
      (fun ρ₃ ⟨⟨_, hmid, hst2, _, hep2, hidx2, hct2⟩, _⟩ _ => by
        rcases ρ₃ with _ | ⟨⟨safe0, inComp0⟩, _ | ⟨⟨_, p2, _, _, _, _, ch2⟩, _⟩⟩
        dsimp [envHd, envTl] at hmid hst2 hep2 hidx2 hct2; change Bool at safe0 inComp0 p2 ch2
        obtain ⟨hgA, hgB, hepA, hepB, hiA, hiB, htL, htrL, htrB, hchL, hcoL, hlkL, hcrL⟩ := hmid
        have hgA2 := GhostSnapTightW.mono (by omega : 2 * done + 2 ≤ 2 * (done + 1) + 2) hgA
        have hgB2 := GhostSnapTightW.mono (by omega : 2 * done + 2 ≤ 2 * (done + 1) + 2) hgB
        have hst2' := GhostSnapTightW.mono (by omega : 2 * done + 3 ≤ 2 * (done + 1) + 2) hst2
        dsimp only [recBody]; rw [eval_liftExpr_e2eGsMk]
        simp only [e2eRecMk, e2eRecPos, e2eRecMsg, e2eRecCt, e2eRecComp, CryptoGames.SM.posEq,
          CryptoGames.SM.posSender, CryptoGames.SM.posEpoch, CryptoGames.SM.posIdx,
          CryptoGames.SM.boolEq, CryptoGames.SM.orE, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch,
          e2eGsIdx, e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks,
          e2eGsCorrs, eval_liftExpr_pSet, liftExpr, liftVar, Expr.v0, Expr.v1, Expr.v2,
          Expr.eval, env_get_zero, env_get_succ]
        refine ⟨?_, ?_, (hepA : (_ : ℕ) ≤ _).trans (Nat.le_succ _),
          (hepB : (_ : ℕ) ≤ _).trans (Nat.le_succ _), ?_, ?_,
          (fun m hm => (htL m hm).trans (Nat.le_succ _)), ?_, ?_, ?_, ?_, hlkL,
          hcrL.trans (Nat.le_succ _)⟩
        · cases p2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> assumption
        · cases p2 <;> simp only [↓reduceIte, Bool.false_eq_true] <;> assumption
        · cases p2 <;> simp only [↓reduceIte, Bool.false_eq_true]
          · exact hidx2
          · exact (hiA : (_ : ℕ) ≤ done).trans (Nat.le_succ _)
        · cases p2 <;> simp only [↓reduceIte, Bool.false_eq_true]
          · exact (hiB : (_ : ℕ) ≤ done).trans (Nat.le_succ _)
          · exact hidx2
        · simp only [List.length_cons, List.length_map, List.length_take]
          exact Nat.succ_le_succ ((Nat.min_le_right q _).trans htrL)
        · intro r hr
          rcases List.mem_cons.mp hr with rfl | hmem
          · exact ⟨hep2.trans (Nat.le_succ _), hct2⟩
          · obtain ⟨r0, hr0, rfl⟩ := List.mem_map.mp hmem
            have h0 := htrB r0 (List.mem_of_mem_take hr0)
            exact ⟨h0.1.trans (Nat.le_add_right _ 2), h0.2⟩
        · cases ch2 <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]
          · exact hchL.trans (Nat.le_succ _)
          · exact Nat.succ_le_succ hchL
        · cases safe0 <;> cases inComp0 <;> simp only [↓reduceIte, Bool.false_eq_true, List.length_cons]
          · exact Nat.succ_le_succ hcoL
          · exact hcoL.trans (Nat.le_succ _)
          · exact hcoL.trans (Nat.le_succ _)
          · exact hcoL.trans (Nat.le_succ _))
      (by have hm34 : max (1 + 1 + 1) (1 + 1 + 1 + 1) = 4 := rfl
          have hm14 : max 1 (1 + 1 + 1 + 1) = 4 := rfl
          simp only [recBody, cost_e2eGsMk, e2eRecMk, e2eRecPos, e2eRecMsg, e2eRecCt, e2eRecComp,
            CryptoGames.SM.pSet, CryptoGames.SM.posEq, CryptoGames.SM.posSender,
            CryptoGames.SM.posEpoch, CryptoGames.SM.posIdx, CryptoGames.SM.boolEq,
            CryptoGames.SM.orE, e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL,
            e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs,
            Expr.cost, Expr.v0, Expr.v1, Expr.v2, hm34, hm14]; omega)).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by omega)
  exact (ok_bind ctx hdr_c ((ok_pairE_lift ctx _ _ hct1 hrec).conseq
    (B' := q * 2 ^ 28 + 2 ^ 30 + 2 ^ 20) (fun _ h => h)
    (fun _ _ _ ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩) (by omega))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

/-- `ctx.OK` for lifted `drCrArmC q`, preserving `Hop2GsCoreInv (done + 1)`. -/
theorem ok_drCrArmC {done q : ℕ}
    (ctx : SpkLiftCtx ℓ w Pt C K Dh encPt encT decT lam)
    (hd : done < q) (h2qFit : Fits w (2 * q + 32))
    {P : Env [.prod (liftTy (Pt := Pt) (e2eGsTy ℓ)) .bool] → Prop}
    (hP : ∀ ρ, P ρ → Hop2GsCoreInv ℓ Pt done (envHd ρ).1) :
    ctx.OK P (embedAtomicSmp ctx.I₀ (LCC (drCrArmC (P := zeroPqxdhPrims) (C := C) (K := K)
        (decT := decT) (encT := encT) (I := coinE2EIface (coinOnlyIface ℓ Pt)) q
        (.fst (.v0 : Expr EOps [.prod (e2eGsTy ℓ) .bool] _)) (.snd .v0))))
      (fun _ out => out.1.1 = none ∧
        (∀ g, out.1.2.2 = some g → (BitCodec.encode g).length ≤ 2 ^ 25) ∧
        Hop2GsCoreInv ℓ Pt (done + 1) out.2)
      (q * 2 ^ 28 + 2 ^ 33) := by
  have hf64 := fits_of_lt64 ctx.hw64
  have hqFit : Fits w q := lt_of_le_of_lt (by omega) h2qFit
  let tCrE : Ty ESig := .prod (e2eGsTy ℓ) .bool
  let Γ1 : List (Ty ESig) := [tCrE, tCrE]
  dsimp only [drCrArmC, liftCompCoins, embedAtomicSmp]
  have hhead : ctx.OK P (.ret (LE ((.pair (.fst .v0) (.snd .v0)) : Expr EOps [tCrE] _)))
      (fun _ x => Hop2GsCoreInv ℓ Pt done x.1) (2 ^ 20) :=
    (ok_eval20 ctx _ rfl rfl).conseq (fun _ h => h) (fun ρ _ hp hx => by
      have hinv := hP ρ hp; rcases ρ with _ | ⟨_, _⟩; rw [hx]; exact hinv) le_rfl
  let P1 : Env (liftCtx (Pt := Pt) Γ1) → Prop :=
    fun ρ' => P (envTl ρ') ∧ Hop2GsCoreInv ℓ Pt done (envHd ρ').1
  let refuseRawE : Expr EOps Γ1 .bool := CryptoGames.SM.orE (e2eGsWin (.fst .v0))
    (CryptoGames.SM.orE (.not (e2eCorrAllowedE q (.fst .v0) (.snd .v0)))
      (CryptoGames.SM.orE (e2eInWindowE (.fst .v0) (.snd .v0)) (.not (e2eCorrOKE (.fst .v0) (.snd .v0)))))
  have href : ctx.OK P1 (.ret (LE refuseRawE)) (fun _ _ => True) (q * 2 ^ 28 + 2 ^ 30) :=
    ok_liftOpFreeC (B := q * 2 ^ 28 + 2 ^ 30) ctx refuseRawE rfl
      (fun ρ' _ _ => by
        rcases ρ' with _ | ⟨⟨_, p0⟩, _⟩; change Bool at p0
        have hf0 := hf64 0 (by decide); have hf1 := hf64 1 (by decide)
        have hf2 := hf64 2 (by decide); have hf10 := hf64 10 (by decide)
        dsimp only [refuseRawE, e2eCorrAllowedE, e2eInWindowE, e2eCorrOKE, e2eGsWin, e2eGsChall,
          e2eGsTrans, e2eGsEpoch, e2eRecPos, e2eRecComp, CryptoGames.SM.sendsInE,
          CryptoGames.SM.posSender, CryptoGames.SM.otherE, CryptoGames.SM.boolEq, CryptoGames.SM.orE]
        simp only [exprFitsW_liftExpr_pGet, eval_liftExpr_pGet, liftExpr, liftVar, Expr.v0, Expr.v1,
          exprFitsW, Expr.eval, env_get_zero, env_get_succ, true_and, and_true, hqFit]
        refine if_bool_true_left _ ⟨⟨fun _ _ => if_bool_both _ trivial trivial,
          fun _ _ => if_bool_both _ trivial trivial⟩,
          if_bool_true_left _ ⟨by cases p0 <;> simp [hf0, hf1, hf2],
            if_bool_true_left _ (by simp [hf0, hf10])⟩⟩)
      (fun _ _ _ => trivial)
      (by have hca := Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.cost_e2eCorrAllowedE_le
            (ℓ := ℓ) (O' := EOps) q (.fst (.v0 : Expr EOps Γ1 _)) (.snd .v0)
          have hiw := Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.cost_e2eInWindowE_le
            (ℓ := ℓ) (O' := EOps) (.fst (.v0 : Expr EOps Γ1 _)) (.snd .v0)
          have hco := Computational.Proofs.E2E.Dsl.DrSessionSimBookkeeping.cost_e2eCorrOKE_le
            (ℓ := ℓ) (O' := EOps) (.fst (.v0 : Expr EOps Γ1 _)) (.snd .v0)
          simp only [refuseRawE, CryptoGames.SM.orE, e2eGsWin, Expr.cost, Expr.v0] at hca hiw hco ⊢
          omega)
  have hthen : ctx.OK (fun ρ' => P1 ρ' ∧ True)
      (.ret (LE ((.pair (smRCorrE (stT := CryptoVerification.E2E.Costed.GhostStT) .none) (.fst .v0)) :
        Expr EOps Γ1 _)))
      (fun _ out => out.1.1 = none ∧
        (∀ g, out.1.2.2 = some g → (BitCodec.encode g).length ≤ 2 ^ 25) ∧
        Hop2GsCoreInv ℓ Pt (done + 1) out.2) (2 ^ 31 + 2 ^ 30) :=
    (ok_eval20 ctx _ rfl rfl).conseq (fun _ h => h) (fun ρ' _ ⟨⟨_, hgs⟩, _⟩ hout => by
      rcases ρ' with _ | ⟨⟨_, _⟩, _⟩; dsimp [envHd] at hgs; rw [hout]
      exact ⟨rfl, (fun _ h => by cases h), hop2GsCoreInv_mono (by omega) hgs⟩) (by decide)
  have hsm_some : ctx.OK (fun ρ' => P1 ρ' ∧ True)
      (.ret (LE ((smRCorrE (stT := CryptoVerification.E2E.Costed.GhostStT)
        (.some (CryptoGames.SM.pGet (e2eGsSt (.fst .v0)) (.snd .v0)))) : Expr EOps Γ1 _)))
      (fun _ sm => sm.1 = none ∧ (∀ g, sm.2.2 = some g → (BitCodec.encode g).length ≤ 2 ^ 25)) (2 ^ 29) :=
    ok_liftOpFree (B := 2 ^ 29) ctx _ rfl
      (fun ρ' _ _ => by
        rcases ρ' with _ | ⟨⟨_, _⟩, _⟩
        simp [smRCorrE, e2eGsSt, exprFitsW_liftExpr_pGet, liftExpr, liftVar, Expr.v0, exprFitsW])
      (fun ρ' ⟨⟨_, hgs⟩, _⟩ _ => by
        rcases ρ' with _ | ⟨⟨_, p0⟩, _⟩; dsimp [envHd] at hgs; change Bool at p0
        obtain ⟨hgA, hgB, _⟩ := hgs
        dsimp only [smRCorrE, e2eGsSt]
        simp only [eval_liftExpr_pGet, liftExpr, liftVar, Expr.v0, Expr.eval, env_get_zero, eq_self]
        refine ⟨trivial, fun g hg_eq => ?_⟩
        cases p0 <;> simp only [↓reduceIte, Bool.false_eq_true] at hg_eq <;>
          (have h' := Option.some.inj hg_eq; subst h')
        · exact hgA.1.2.2.2.2
        · exact hgB.1.2.2.2.2) rfl
  have hafter : ctx.OK (fun ρ' => P1 ρ' ∧ True)
      (.ret (LE ((e2eAfterCorrAllowedE (.fst .v0) (.snd .v0)) : Expr EOps Γ1 _)))
      (fun _ gs' => Hop2GsCoreInv ℓ Pt (done + 1) gs') (2 ^ 31 + 2 ^ 28) := by
    unfold e2eAfterCorrAllowedE
    let Γ2 : List (Ty ESig) := tCrE :: Γ1
    let maxEpE : Expr EOps Γ2 .nat :=
      CryptoGames.SM.maxN (.fst (e2eGsEpoch (.fst .v0))) (.snd (e2eGsEpoch (.fst .v0)))
    let afterBody : Expr EOps (e2eGsTy ℓ :: Γ2) (e2eGsTy ℓ) :=
      e2eGsMk (e2eGsSt .v0) (e2eGsB .v0) (e2eGsWin .v0) (e2eGsEpoch .v0) (e2eGsIdx .v0)
        (e2eGsTL .v0) (e2eGsTrans .v0) (e2eGsChall .v0) (e2eGsComp .v0) (e2eGsMaxAcc .v0)
        (e2eGsLeaks .v0)
        (.cons (.pair (.snd .v1) (CryptoGames.SM.pGet (e2eGsEpoch (.fst .v1)) (.snd .v1))) (e2eGsCorrs .v0))
    refine ok_letE_lift (Q := fun _ gs' => Hop2GsCoreInv ℓ Pt (done + 1) gs')
      (Qe := fun _ x => Hop2GsCoreInv ℓ Pt done x.1)
      (Be := 2 ^ 20) ctx (.pair (.fst .v0) (.snd .v0))
      (.letE (e2eLeakE (.fst .v0) maxEpE) afterBody) (by decide)
      ((ok_eval20 ctx _ rfl rfl).conseq (fun _ h => h) (fun ρ' _ ⟨⟨_, hgs⟩, _⟩ hx => by
        rcases ρ' with _ | ⟨⟨_, _⟩, _⟩; dsimp [envHd] at hgs; rw [hx]; exact hgs) le_rfl) ?_
    let P2 : Env (liftCtx (Pt := Pt) Γ2) → Prop :=
      fun ρ₂ => (P1 (envTl ρ₂) ∧ True) ∧ Hop2GsCoreInv ℓ Pt done (envHd ρ₂).1
    have hs0 : ctx.OK P2 (.ret (LE ((.fst .v0) : Expr EOps Γ2 _)))
        (fun ρ₂ gs => gs = (LE ((.fst .v0) : Expr EOps Γ2 _)).eval ρ₂ ∧
          Hop2GsCoreInv ℓ Pt done gs) 2 :=
      (ok_fstE ctx (.var .zero) (ok_var ctx .zero)).conseq (fun _ h => h)
        (fun ρ₂ _ ⟨_, hgs⟩ ⟨_, h1, hp_eq⟩ => by
          rcases ρ₂ with _ | ⟨⟨_, _⟩, _⟩; dsimp [envHd] at hgs
          rw [env_get_zero] at hp_eq; subst hp_eq h1; exact ⟨rfl, hgs⟩) (by decide)
    have hmax : ctx.OK P2 (.ret (LE maxEpE)) (fun _ (ep : ℕ) => ep ≤ 2 * done + 3) (2 ^ 29) :=
      ok_liftOpFree (B := 2 ^ 29) ctx maxEpE rfl
        (fun ρ₂ _ _ => by
          rcases ρ₂ with _ | ⟨⟨_, _⟩, _⟩
          simp [maxEpE, CryptoGames.SM.maxN, CryptoGames.SM.leN, e2eGsEpoch,
            liftExpr, liftVar, Expr.v0, exprFitsW])
        (fun ρ₂ ⟨_, hgs⟩ _ => by
          rcases ρ₂ with _ | ⟨⟨gs0, _⟩, _⟩; dsimp [envHd] at hgs
          obtain ⟨_, _, hepA, hepB, _⟩ := hgs
          simp only [maxEpE, CryptoGames.SM.maxN, CryptoGames.SM.leN, e2eGsEpoch,
            liftExpr, liftVar, Expr.v0, Expr.eval, env_get_zero]
          have hite : ∀ b : Bool, (if b = true then gs0.2.2.2.1.2 else gs0.2.2.2.1.1) ≤ 2 * done + 3 := by
            rintro (_ | _)
            · exact (hepA : (_ : ℕ) ≤ _).trans (Nat.le_succ _)
            · exact (hepB : (_ : ℕ) ≤ _).trans (Nat.le_succ _)
          exact hite _) rfl
    refine ok_letE_lift (Q := fun _ gs' => Hop2GsCoreInv ℓ Pt (done + 1) gs')
      (Be := 2 + 2 ^ 29 + 2 ^ 30) ctx (e2eLeakE (.fst .v0) maxEpE) afterBody (by decide)
      (ok_e2eLeakE_send ctx hd h2qFit (.fst .v0) maxEpE hs0 hmax) ?_
    exact (ok_liftOpFreeC (Q := fun _ gs' => Hop2GsCoreInv ℓ Pt (done + 1) gs')
      (B := 2 ^ 29) ctx afterBody
      (by simp only [afterBody, isOpFreeE_e2eGsMk, CryptoGames.SM.pGet, e2eGsSt, e2eGsB, e2eGsWin,
            e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc,
            e2eGsLeaks, e2eGsCorrs, isOpFreeE, Expr.v0, Expr.v1]; rfl)
      (fun ρ₃ ⟨_, hmid, _⟩ _ => by
        rcases ρ₃ with _ | ⟨s2, _ | ⟨⟨_, _⟩, _⟩⟩; dsimp [envHd] at hmid
        have hcr_fit : Fits w (s2.2.2.2.2.2.2.2.2.2.2.2.length + 1) :=
          lt_of_le_of_lt (by have := hmid.2.2.2.2.2.2.2.2.2.2.2.2; omega) h2qFit
        dsimp only [afterBody]; rw [exprFitsW_liftExpr_e2eGsMk]
        simp [e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans, e2eGsChall,
          e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, exprFitsW_liftExpr_pGet,
          liftExpr, liftVar, Expr.v0, Expr.v1, exprFitsW, Expr.eval, hcr_fit])
      (fun ρ₃ ⟨_, hmid, _⟩ _ => by
        rcases ρ₃ with _ | ⟨_, _ | ⟨⟨_, _⟩, _⟩⟩; dsimp [envHd] at hmid
        obtain ⟨hgA, hgB, hepA, hepB, hiA, hiB, htL, htrL, htrB, hchL, hcoL, hlkL, hcrL⟩ := hmid
        dsimp only [afterBody]; rw [eval_liftExpr_e2eGsMk]
        simp only [e2eGsSt, e2eGsB, e2eGsWin, e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans, e2eGsChall,
          e2eGsComp, e2eGsMaxAcc, e2eGsLeaks, e2eGsCorrs, eval_liftExpr_pGet,
          liftExpr, liftVar, Expr.v0, Expr.v1, Expr.eval, env_get_zero, env_get_succ]
        exact ⟨GhostSnapTightW.mono (by omega : 2 * done + 2 ≤ 2 * (done + 1) + 2) hgA,
          GhostSnapTightW.mono (by omega : 2 * done + 2 ≤ 2 * (done + 1) + 2) hgB,
          (hepA : (_ : ℕ) ≤ _).trans (Nat.le_succ _), (hepB : (_ : ℕ) ≤ _).trans (Nat.le_succ _),
          (hiA : (_ : ℕ) ≤ _).trans (Nat.le_succ _), (hiB : (_ : ℕ) ≤ _).trans (Nat.le_succ _),
          (fun m hm => (htL m hm).trans (Nat.le_succ _)), htrL.trans (Nat.le_succ _),
          (fun r hr => ⟨(htrB r hr).1.trans (Nat.le_add_right _ 2), (htrB r hr).2⟩),
          hchL.trans (Nat.le_succ _), hcoL.trans (Nat.le_succ _), hlkL, Nat.succ_le_succ hcrL⟩)
      (by simp only [afterBody, cost_e2eGsMk, CryptoGames.SM.pGet, e2eGsSt, e2eGsB, e2eGsWin,
            e2eGsEpoch, e2eGsIdx, e2eGsTL, e2eGsTrans, e2eGsChall, e2eGsComp, e2eGsMaxAcc,
            e2eGsLeaks, e2eGsCorrs, Expr.cost, Expr.v0, Expr.v1]; omega)).conseq
      (fun _ h => h) (fun _ _ _ h => h) (by decide)
  exact (ok_bind ctx hhead (ok_ite_any (Bbody := 2 ^ 31 + 2 ^ 30) ctx (LE refuseRawE) _ _ href hthen
    ((ok_pairE_lift ctx _ _ hsm_some hafter).conseq (fun _ h => h)
      (fun _ _ _ ⟨⟨h1, h2⟩, h3⟩ => ⟨h1, h2, h3⟩) (by decide)))).conseq
    (fun _ h => h) (fun _ _ _ h => h) (by omega)

end SendPreAndCorrOK

end StepSmBookkeeping

end Computational.Proofs.WordRAM.Session.SpkHop2StepSendPreSOK
