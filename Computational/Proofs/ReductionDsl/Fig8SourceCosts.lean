/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.CryptoGames.Ratchet.LibsignalSessionStatements -- proof-setup: allow-public-import
public import Computational.Proofs.SpecLemmas.Session.ACD19.Ratchet.LibsignalBound -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.PureAuxMacroLift -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.RedCKA -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.RedFS -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.RedPRNG -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.Theorem1 -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedBase
import Computational.Proofs.GameHop.ReductionDsl.CostUB
import Computational.Proofs.Tactics.RdslBoundTactic
public import Computational.Proofs.SpecLemmas.Reductions.ReductionDsl.Core -- proof-setup: allow-public-import
public import Computational.Proofs.LegacySpec.Session.ACD19.Ratchet.LibsignalBound

/-!
# Source AST cost bounds for Figure 8 `ReductionDsl` programs

Logarithmic `bits`-aware source `.cost` bounds (`fig8StepBound`) for `SM.simHandleC`,
`SM.Engine.implEC`, `hooksCKAC`, `hooksPRNGC`, `hooksFSC`, and their initializers and finalizers.
-/

public section

set_option autoImplicit false
set_option linter.unusedSectionVars false

open OracleComp OracleSpec CryptoGames CryptoGames.LibsignalSM Ratchet LibsignalInst
  LibsignalSession HMAC HKDF CBC LibsignalAead SM SM.Construction SM.Engine
  CKA AEADScheme MACScheme WireAEAD FSAEAD ReductionDsl
open CryptoVerification.LibsignalSession (ratchetCostBudget)
open Computational.Proofs.GameHop.ReductionDsl.CostUB
open Computational.Proofs.ReductionDsl.PureAuxMacroLift

namespace Computational.Proofs.ReductionDsl.Fig8SourceCosts

section Thm1CostHelpers

variable {Key St St₂ Msg Coins RCoins C : Type}
  {init : Party → Key → Option St} {send : St → Msg → Coins → Option (St × C)}
  {receive : St → C → RCoins → Option (St × ℕ × ℕ × Msg)}
  {eqMsg : Msg → Msg → Bool} {eqCt : C → C → Bool} {blank : Msg → Msg}
  {injOK : C → Bool} {stOK : Party → St → Bool} {φ : St → Option St₂}
  {stSort : SM.SMSort}
  {sampKey : ProbComp (Option Key)} {sampCoins : ProbComp (Option Coins)}
  {sampRCoins : ProbComp (Option RCoins)}

local notation "S_sm" => SM.smSig Key St St₂ Msg Coins RCoins C
local notation "OO_sm" => SM.smOps init send receive eqMsg eqCt blank injOK stOK φ

lemma v0_cost {S' : Sig} {O' : Ops S'} {t : Ty S'} {Γ} :
    (Expr.v0 (O := O') (t := t) (Γ := Γ)).cost = 1 := rfl
lemma v1_cost {S' : Sig} {O' : Ops S'} {t a : Ty S'} {Γ} :
    (Expr.v1 (O := O') (t := t) (a := a) (Γ := Γ)).cost = 1 := rfl
lemma v2_cost {S' : Sig} {O' : Ops S'} {t a b : Ty S'} {Γ} :
    (Expr.v2 (O := O') (t := t) (a := a) (b := b) (Γ := Γ)).cost = 1 := rfl
lemma v3_cost {S' : Sig} {O' : Ops S'} {t a b c : Ty S'} {Γ} :
    (Expr.v3 (O := O') (t := t) (a := a) (b := b) (c := c) (Γ := Γ)).cost = 1 := rfl
lemma v4_cost {S' : Sig} {O' : Ops S'} {t a b c d : Ty S'} {Γ} :
    (Expr.v4 (O := O') (t := t) (a := a) (b := b) (c := c) (d := d) (Γ := Γ)).cost = 1 := rfl
lemma v5_cost {S' : Sig} {O' : Ops S'} {t a b c d e : Ty S'} {Γ} :
    (Expr.v5 (O := O') (t := t) (a := a) (b := b) (c := c) (d := d) (e := e) (Γ := Γ)).cost = 1 := rfl
lemma v6_cost {S' : Sig} {O' : Ops S'} {t a b c d e f : Ty S'} {Γ} :
    (Expr.v6 (O := O') (t := t) (a := a) (b := b) (c := c) (d := d) (e := e) (f := f) (Γ := Γ)).cost = 1 := rfl
lemma v7_cost {S' : Sig} {O' : Ops S'} {t a b c d e f g : Ty S'} {Γ} :
    (Expr.v7 (O := O') (t := t) (a := a) (b := b) (c := c) (d := d) (e := e) (f := f) (g := g)
      (Γ := Γ)).cost = 1 := rfl

lemma otherE_cost {S' : Sig} {O' : Ops S'} {Γ} (p : Expr O' Γ .bool) :
    (SM.otherE p).cost = p.cost + 1 := rfl
lemma isSomeE_cost {S' : Sig} {O' : Ops S'} {Γ t} (e : Expr O' Γ (.opt t)) :
    (SM.isSomeE e).cost = e.cost + 2 := by simp [SM.isSomeE, Expr.cost]
lemma pGet_cost {S' : Sig} {O' : Ops S'} {Γ t} (m : Expr O' Γ (.prod t t)) (p : Expr O' Γ .bool) :
    (SM.pGet m p).cost = m.cost + p.cost + 8 := by simp [SM.pGet, Expr.cost, Expr.v0]
lemma mEpoch_cost {O' : Ops S_sm} {Γ} (s : Expr O' Γ SM.mirrorTy) :
    (SM.mEpoch s).cost = s.cost + 4 := rfl
lemma mIdx_cost {O' : Ops S_sm} {Γ} (s : Expr O' Γ SM.mirrorTy) :
    (SM.mIdx s).cost = s.cost + 5 := rfl
lemma recPos_cost {O' : Ops S_sm} {Γ} (r : Expr O' Γ SM.recTy) :
    (SM.recPos r).cost = r.cost + 1 := rfl
lemma mB_cost {O' : Ops S_sm} {Γ} (s : Expr O' Γ SM.mirrorTy) :
    (SM.mB s).cost = s.cost + 2 := rfl

lemma bits_succ_le (n : ℕ) : bits (n + 1) ≤ bits n + 1 := by
  have := bits_add n 1; have : bits 1 = 1 := rfl; have := one_le_bits n; omega

lemma bits_le_bits_qep_add {x qep : ℕ} (h : x ≤ qep + 7) : bits x ≤ bits qep + 4 := by
  have := ReductionDsl.bits_mono h; have := bits_add qep 7; have : bits 7 = 3 := by decide
  have := one_le_bits qep; omega

lemma mSafeChE_cost_le {O' : Ops S_sm} {Γ} (s : Expr O' Γ SM.mirrorTy) (p : Expr O' Γ .bool) :
    (SM.mSafeChE 3 s p).cost ≤ s.cost + p.cost + 80 := by rdsl_ub!
lemma mEpMgmtE_cost_le {O' : Ops S_sm} (qep : ℕ) {Γ} (s : Expr O' Γ SM.mirrorTy)
    (p bad : Expr O' Γ .bool) :
    (SM.mEpMgmtE 3 qep s p bad).cost ≤ s.cost + p.cost + bad.cost + 5 * bits qep + 705 := by rdsl_ub!
lemma mRecordE_cost_le {O' : Ops S_sm} {Γ} (s : Expr O' Γ SM.mirrorTy) (p : Expr O' Γ .bool)
    (r : Expr O' Γ SM.recTy) (isChall : Expr O' Γ .bool) :
    (SM.mRecordE 3 s p r isChall).cost ≤ s.cost + p.cost + r.cost + isChall.cost + 350 := by rdsl_ub!
lemma mInTransitE_cost_le (K : ℕ) {Γ} (s : Expr OO_sm Γ SM.mirrorTy)
    (qParty : Expr OO_sm Γ .bool) (c : Expr OO_sm Γ (.base .ct)) :
    (SM.mInTransitE K s qParty c).cost ≤ s.cost + qParty.cost + c.cost + 40 * K + 60 := by rdsl_ub!
private lemma mDeleteE_cost_le {O' : Ops S_sm} (K : ℕ) {Γ} (s : Expr O' Γ SM.mirrorTy)
    (pos : Expr O' Γ SM.posTy) :
    (SM.mDeleteE K s pos).cost ≤ s.cost + pos.cost + 240 * K + 250 := by rdsl_ub!
lemma mAcceptE_cost_le {O' : Ops S_sm} (K : ℕ) {Γ} (s : Expr O' Γ SM.mirrorTy)
    (p : Expr O' Γ .bool) (pos : Expr O' Γ SM.posTy) :
    (SM.mAcceptE K s p pos).cost ≤ s.cost + p.cost + 2 * pos.cost + 240 * K + 800 := by rdsl_ub!
lemma mChallContainsE_cost_le {O' : Ops S_sm} (K : ℕ) {Γ} (s : Expr O' Γ SM.mirrorTy)
    (pos : Expr O' Γ SM.posTy) :
    (SM.mChallContainsE K s pos).cost ≤ s.cost + pos.cost + 70 * K + 50 := by rdsl_ub!
lemma mAfterCorrE_cost_le {O' : Ops S_sm} (K : ℕ) {Γ} (s : Expr O' Γ SM.mirrorTy)
    (p : Expr O' Γ .bool) :
    (SM.mAfterCorrE K s p).cost ≤ s.cost + p.cost + 400 * K + 4000 := by rdsl_ub!

lemma thm1_simHandleC_cost_le (K qep : ℕ) (realEpoch : Option ℕ) :
    (SM.simHandleC (init := init) (send := send) (receive := receive)
      (eqMsg := eqMsg) (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK) (φ := φ)
      (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins) (sampRCoins := sampRCoins)
      K 3 qep realEpoch).cost ≤
      20 * bits qep + 5 * bits (realEpoch.getD 0) + 1800 * K + 17025 := by
  cases realEpoch <;> (
    dsimp only [SM.simHandleC, SM.simChallC, Option.getD]
    rdsl_ub_step! keeping [SM.mEpMgmtE, SM.mRecordE, SM.mInTransitE, SM.mDeleteE, SM.mAcceptE,
        SM.mChallContainsE, SM.mAfterCorrE]
      using [mEpMgmtE_cost_le (O' := OO_sm) qep, mRecordE_cost_le (O' := OO_sm),
        mInTransitE_cost_le (init := init) (send := send) (receive := receive) (eqMsg := eqMsg)
          (eqCt := eqCt) (blank := blank) (injOK := injOK) (stOK := stOK) (φ := φ) K,
        mDeleteE_cost_le (O' := OO_sm) K, mAcceptE_cost_le (O' := OO_sm) K,
        mChallContainsE_cost_le (O' := OO_sm) K, mAfterCorrE_cost_le (O' := OO_sm) K]
    simp only [Comp.cost, Expr.cost, SM.pGet, SM.mEpoch, SM.mB, SM.smOps, Expr.v0, Expr.v1]; omega)

end Thm1CostHelpers

/-! ## Static cost bounds for `SM.Engine.implEC` -/

section EngineCostHelpers

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  {ckaInitA ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I} {ckaReceive : Γ → T → Γ × I}
  {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS}
  {fsSend : SS → Header T → M → SS × E} {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E}

local notation "S_cka" => CKA.ckaSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "OO_cka" =>
  CKA.ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "HdrTy" => CKA.ckaHdrTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "HdrCtTy" => CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "SMQTy" => CKA.ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E
local notation "vpT'" a:arg b:arg c:arg d:arg => @SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E a b c d

private lemma optNatLit_cost_le {S' : Sig} {O' : Ops S'} {Γ'} (o : Option ℕ) :
    (SM.Engine.optNatLit (O' := O') (Γ' := Γ') o).cost ≤ bits (o.getD 0) + 3 := by
  cases o with
  | none => have : bits 0 = 1 := rfl; simp [SM.Engine.optNatLit, Expr.cost, this]
  | some _ => simp only [SM.Engine.optNatLit, Expr.cost, Option.getD_some]; omega

lemma cGsEpoch_cost {O' : Ops S_cka} {vpT : Ty S_cka} {Γ'} (s : Expr O' Γ' (SM.Engine.cGsTy vpT)) :
    (SM.Engine.cGsEpoch s).cost = s.cost + 4 := rfl
lemma cGsSt_cost {O' : Ops S_cka} {vpT : Ty S_cka} {Γ'} (s : Expr O' Γ' (SM.Engine.cGsTy vpT)) :
    (SM.Engine.cGsSt s).cost = s.cost + 1 := rfl
lemma cGsB_cost {O' : Ops S_cka} {vpT : Ty S_cka} {Γ'} (s : Expr O' Γ' (SM.Engine.cGsTy vpT)) :
    (SM.Engine.cGsB s).cost = s.cost + 2 := rfl
lemma cRecPos_cost {O' : Ops S_cka} {Γ'} (r : Expr O' Γ' SM.Engine.cRecTy) :
    (SM.Engine.cRecPos r).cost = r.cost + 1 := rfl
lemma esG_cost {O' : Ops S_cka} {vpT hsT : Ty S_cka} {Γ'} (es : Expr O' Γ' (SM.Engine.esTy vpT hsT)) :
    (SM.Engine.esG es).cost = es.cost + 1 := rfl
lemma esH_cost {O' : Ops S_cka} {vpT hsT : Ty S_cka} {Γ'} (es : Expr O' Γ' (SM.Engine.esTy vpT hsT)) :
    (SM.Engine.esH es).cost = es.cost + 2 := rfl
lemma esAbort_cost {O' : Ops S_cka} {vpT hsT : Ty S_cka} {Γ'} (es : Expr O' Γ' (SM.Engine.esTy vpT hsT)) :
    (SM.Engine.esAbort es).cost = es.cost + 2 := rfl
lemma esSetG_cost {O' : Ops S_cka} {vpT hsT : Ty S_cka} {Γ'}
    (es : Expr O' Γ' (SM.Engine.esTy vpT hsT)) (g : Expr O' Γ' (SM.Engine.cGsTy vpT)) :
    (SM.Engine.esSetG es g).cost = (es.cost + g.cost + 1) + 12 + 1 := rfl
lemma esSetH_cost {O' : Ops S_cka} {vpT hsT : Ty S_cka} {Γ'}
    (es : Expr O' Γ' (SM.Engine.esTy vpT hsT)) (h : Expr O' Γ' hsT) :
    (SM.Engine.esSetH es h).cost = (es.cost + h.cost + 1) + 11 + 1 := rfl

lemma cCompContainsE_cost_le {O' : Ops S_cka} {vpT : Ty S_cka} (L : ℕ) {Γ'}
    (s : Expr O' Γ' (SM.Engine.cGsTy vpT)) (pos : Expr O' Γ' SM.posTy) :
    (SM.Engine.cCompContainsE L s pos).cost ≤ s.cost + pos.cost + 200 := by rdsl_ub!
lemma cInTransitE_cost_le {vpT : Ty S_cka} (L : ℕ) {Γ'}
    (s : Expr OO_cka Γ' (SM.Engine.cGsTy vpT)) (qParty : Expr OO_cka Γ' .bool)
    (c : Expr OO_cka Γ' HdrCtTy) :
    (SM.Engine.cInTransitE L s qParty c).cost ≤ s.cost + qParty.cost + c.cost + 65 * L + 60 := by rdsl_ub!
lemma cTrivialE_cost_le {O' : Ops S_cka} {vpT : Ty S_cka} (L : ℕ) {Γ'}
    (s : Expr O' Γ' (SM.Engine.cGsTy vpT)) (pos : Expr O' Γ' SM.posTy) :
    (SM.Engine.cTrivialE L 3 s pos).cost ≤ s.cost + pos.cost + 150 * L + 350 := by rdsl_ub!
private lemma cAfterCorrE_cost_le {O' : Ops S_cka} {vpT : Ty S_cka} (L : ℕ) {Γ'}
    (s : Expr O' Γ' (SM.Engine.cGsTy vpT)) (p : Expr O' Γ' .bool) :
    (SM.Engine.cAfterCorrE L s p).cost ≤ s.cost + p.cost + 5500 * L + 4000 := by rdsl_ub!

private lemma leakDoomE_cost_le {O' : Ops S_cka} {vpT : Ty S_cka} (L : ℕ) (π : SM.Engine.Policy)
    {Γ'} (g g' : Expr O' Γ' (SM.Engine.cGsTy vpT)) :
    (SM.Engine.leakDoomE L π g g').cost ≤
      g.cost + g'.cost + L * (bits (π.tL.getD 0) + 2 * bits π.tStar + 40) + 2 * bits π.tStar + 105 := by
  let Γ0 : List (Ty S_cka) := .prod (SM.Engine.cGsTy vpT) (SM.Engine.cGsTy vpT) :: Γ'
  have hopt := optNatLit_cost_le (O' := O') (Γ' := .nat :: Γ0) π.tL
  have hmax14 : max 1 4 = 4 := rfl; have hmax33 : max 3 3 = 3 := rfl
  simp only [SM.Engine.leakDoomE, SM.orE, SM.ltOptE, SM.leN, SM.pGet,
    SM.Engine.cGsLeaks, SM.Engine.cGsEpoch, Expr.cost, v0_cost, v1_cost, hmax14, hmax33, Nat.reduceAdd]
  have := Nat.mul_le_mul_left L (by omega :
    (SM.Engine.optNatLit (O' := O') (Γ' := .nat :: Γ0) π.tL).cost + 1 + 1 + 7 + 1 +
      (1 + bits π.tStar + 1) + 1 + 1 ≤ bits (π.tL.getD 0) + bits π.tStar + 20)
  have := Nat.mul_le_mul_left L (by omega : 1 + bits π.tStar + 1 + 1 + 1 ≤ bits π.tStar + 10)
  have : L * (bits (π.tL.getD 0) + bits π.tStar + 20) + L * (bits π.tStar + 10) ≤
      L * (bits (π.tL.getD 0) + 2 * bits π.tStar + 40) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left L (by omega)
  omega

private lemma corrDoomE_cost_le {O' : Ops S_cka} {vpT : Ty S_cka} (π : SM.Engine.Policy) {Γ'}
    (g : Expr O' Γ' (SM.Engine.cGsTy vpT)) (p : Expr O' Γ' .bool) :
    (SM.Engine.corrDoomE π g p).cost ≤
      g.cost + p.cost + (bits (π.tL.getD 0) + 3) + 2 * bits π.tStar + 105 := by
  cases hAuth : π.auth <;>
    (dsimp only [SM.Engine.corrDoomE]; rw [hAuth]; rdsl_ub! keeping [SM.Engine.optNatLit] using [optNatLit_cost_le (O' := O')])

lemma authOutE_cost_le {O' : Ops S_cka} {vpT hsT : Ty S_cka} (L : ℕ) (π : SM.Engine.Policy) {Γ'}
    (es : Expr O' Γ' (SM.Engine.esTy vpT hsT)) :
    (SM.Engine.authOutE L 3 π es).cost ≤
      es.cost + (bits (π.tL.getD 0) + 3) + bits π.tStar + 100 * L + 255 := by
  rdsl_ub! keeping [SM.Engine.optNatLit] using [optNatLit_cost_le (O' := O')]

private lemma privValidE_cost_le {O' : Ops S_cka} {vpT hsT : Ty S_cka} (L : ℕ)
    (π : SM.Engine.Policy) {Γ'} (es : Expr O' Γ' (SM.Engine.esTy vpT hsT)) :
    (SM.Engine.privValidE L 3 π es).cost ≤
      es.cost + 2 * (bits (π.tL.getD 0) + 3) + 2 * bits π.tStar + 50 * L + 205 := by
  rdsl_ub! keeping [SM.Engine.optNatLit] using [optNatLit_cost_le (O' := O')]

lemma privOutC_cost_le {O' : Ops S_cka} {ι : Type} {TSpec : OracleSpec ι}
    {I' : Iface S_cka TSpec} {vpT hsT : Ty S_cka} (L : ℕ) (π : SM.Engine.Policy)
    (drawBit : ∀ {Γ''}, Comp O' I' Γ'' .bool)
    {Γ'} (b b' : Expr O' Γ' .bool) (es : Expr O' Γ' (SM.Engine.esTy vpT hsT)) :
    (SM.Engine.privOutC L 3 π drawBit b b' es).cost ≤
      es.cost + 3 * b.cost + 3 * b'.cost + (drawBit (Γ'' := Γ')).cost +
        2 * (bits (π.tL.getD 0) + 3) + 2 * bits π.tStar + 50 * L + 225 := by
  have := privValidE_cost_le (O' := O') (vpT := vpT) (hsT := hsT) L π es
  simp only [SM.Engine.privOutC, SM.boolEq, Comp.cost, Expr.cost]; omega

lemma cGsSetWin_cost {O' : Ops S_cka} {vpT : Ty S_cka} {Γ'}
    (s : Expr O' Γ' (SM.Engine.cGsTy vpT)) (w : Expr O' Γ' .bool) :
    (SM.Engine.cGsSetWin s w).cost = s.cost + w.cost + 111 := by
  simp only [SM.Engine.cGsSetWin, SM.Engine.cGsMk, SM.Engine.cGsSt, SM.Engine.cGsB,
    SM.Engine.cGsEpoch, SM.Engine.cGsIdx, SM.Engine.cGsTL, SM.Engine.cGsTrans, SM.Engine.cGsChall,
    SM.Engine.cGsComp, SM.Engine.cGsMaxAcc, SM.Engine.cGsLeaks, SM.Engine.cGsCorrs,
    Expr.cost, v0_cost, Nat.reduceAdd]

private lemma modeCfgEC_challOKE_cost_le {O' : Ops S_cka} (mo : SM.Construction.Mode) {Γ'}
    (e : Expr O' Γ' .nat) :
    ((SM.Engine.modeCfgEC O' mo).challOKE e).cost ≤ e.cost + bits mo.tStar + 6 := by
  cases h : mo.auth <;> (simp only [SM.Engine.modeCfgEC, h, ↓reduceIte, Bool.false_eq_true, Expr.cost]; omega)

lemma modeCfgEC_injectFullE_cost_le {O' : Ops S_cka} (mo : SM.Construction.Mode) {Γ'}
    (e : Expr O' Γ' .nat) :
    ((SM.Engine.modeCfgEC O' mo).injectFullE e).cost ≤ e.cost + bits mo.tStar + 6 := by
  cases h : mo.auth <;> (simp only [SM.Engine.modeCfgEC, h, ↓reduceIte, Bool.false_eq_true, Expr.cost]; omega)

structure HooksCostBounded {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT) (H : ℕ) : Prop where
  startSend_le : ∀ {Γ'} (h : Expr OO_cka Γ' hsT)
      (ctx : Expr OO_cka Γ' (SM.Engine.cGsTy (vpT' γvT svT ssvT rsvT)))
      (p : Expr OO_cka Γ' .bool) (t : Expr OO_cka Γ' .nat)
      (γv : Expr OO_cka Γ' γvT) (σ : Expr OO_cka Γ' svT)
      (r : Expr OO_cka Γ' (.opt (.base .ccoins))),
      (hk.startSend h ctx p t γv σ r).cost ≤
        2 * (h.cost + ctx.cost + p.cost + t.cost + γv.cost + σ.cost + r.cost) + H
  startRecv_le : ∀ {Γ'} (h : Expr OO_cka Γ' hsT)
      (ctx : Expr OO_cka Γ' (SM.Engine.cGsTy (vpT' γvT svT ssvT rsvT)))
      (p : Expr OO_cka Γ' .bool) (t : Expr OO_cka Γ' .nat)
      (γv : Expr OO_cka Γ' γvT) (σ : Expr OO_cka Γ' svT) (tn : Expr OO_cka Γ' (.base .t)),
      (hk.startRecv h ctx p t γv σ tn).cost ≤
        2 * (h.cost + ctx.cost + p.cost + t.cost + γv.cost + σ.cost + tn.cost) + H
  fsSend_le : ∀ {Γ'} (h : Expr OO_cka Γ' hsT)
      (ctx : Expr OO_cka Γ' (SM.Engine.cGsTy (vpT' γvT svT ssvT rsvT)))
      (p : Expr OO_cka Γ' .bool) (t : Expr OO_cka Γ' .nat)
      (ss : Expr OO_cka Γ' ssvT) (hdr : Expr OO_cka Γ' HdrTy) (m : Expr OO_cka Γ' (.base .msg))
      (pair : Expr OO_cka Γ' (.opt (.prod (.base .msg) (.base .msg)))),
      (hk.fsSend h ctx p t ss hdr m pair).cost ≤
        2 * (h.cost + ctx.cost + p.cost + t.cost + ss.cost + hdr.cost + m.cost + pair.cost) + H
  fsRecv_le : ∀ {Γ'} (h : Expr OO_cka Γ' hsT)
      (ctx : Expr OO_cka Γ' (SM.Engine.cGsTy (vpT' γvT svT ssvT rsvT)))
      (p : Expr OO_cka Γ' .bool) (t : Expr OO_cka Γ' .nat)
      (rs : Expr OO_cka Γ' rsvT) (hdr : Expr OO_cka Γ' HdrTy) (e : Expr OO_cka Γ' (.base .ct))
      (rec_ : Expr OO_cka Γ' (.opt SM.Engine.cRecTy)),
      (hk.fsRecv h ctx p t rs hdr e rec_).cost ≤
        2 * (h.cost + ctx.cost + p.cost + t.cost + rs.cost + hdr.cost + e.cost + rec_.cost) + H
  commit_le : ∀ {Γ'} (h : Expr OO_cka Γ' hsT)
      (ctx : Expr OO_cka Γ' (SM.Engine.cGsTy (vpT' γvT svT ssvT rsvT)))
      (p : Expr OO_cka Γ' .bool) (old new : Expr OO_cka Γ' (vpT' γvT svT ssvT rsvT)),
      (hk.commit h ctx p old new).cost ≤ 2 * (h.cost + ctx.cost + p.cost + old.cost + new.cost) + H
  reveal_le : ∀ {Γ'} (h : Expr OO_cka Γ' hsT)
      (ctx : Expr OO_cka Γ' (SM.Engine.cGsTy (vpT' γvT svT ssvT rsvT)))
      (p : Expr OO_cka Γ' .bool) (vp : Expr OO_cka Γ' (vpT' γvT svT ssvT rsvT)),
      (hk.reveal h ctx p vp).cost ≤ 2 * (h.cost + ctx.cost + p.cost + vp.cost) + H

lemma HooksCostBounded.mono {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty S_cka}
    {hk : SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT} {H H' : ℕ}
    (h : H ≤ H') (hhk : HooksCostBounded hk H) : HooksCostBounded hk H' where
  startSend_le hE ctx p t γv σ r := (hhk.startSend_le hE ctx p t γv σ r).trans (by omega)
  startRecv_le hE ctx p t γv σ tn := (hhk.startRecv_le hE ctx p t γv σ tn).trans (by omega)
  fsSend_le hE ctx p t ss hdr m pair := (hhk.fsSend_le hE ctx p t ss hdr m pair).trans (by omega)
  fsRecv_le hE ctx p t rs hdr e rec_ := (hhk.fsRecv_le hE ctx p t rs hdr e rec_).trans (by omega)
  commit_le hE ctx p old new := (hhk.commit_le hE ctx p old new).trans (by omega)
  reveal_le hE ctx p vp := (hhk.reveal_le hE ctx p vp).trans (by omega)

private lemma vSendC_cost_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT) (H : ℕ)
    (hhk : HooksCostBounded hk H) {Γ'} (h : Expr OO_cka Γ' hsT)
    (ctx : Expr OO_cka Γ' (SM.Engine.cGsTy (vpT' γvT svT ssvT rsvT))) (p : Expr OO_cka Γ' .bool)
    (s : Expr OO_cka Γ' (vpT' γvT svT ssvT rsvT)) (m : Expr OO_cka Γ' (.base .msg))
    (pair : Expr OO_cka Γ' (.opt (.prod (.base .msg) (.base .msg))))
    (r : Expr OO_cka Γ' (.opt (.base .ccoins))) :
    (SM.Engine.vSendC hk h ctx p s m pair r).cost ≤
      h.cost + ctx.cost + p.cost + s.cost + m.cost + pair.cost + r.cost + 2 * H + 600 := by
  have hss := @hhk.startSend_le; have hfs := @hhk.fsSend_le; rdsl_ub! using [hss, hfs]

lemma vRecvC_cost_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT) (H : ℕ)
    (hhk : HooksCostBounded hk H) {Γ'} (h : Expr OO_cka Γ' hsT)
    (ctx : Expr OO_cka Γ' (SM.Engine.cGsTy (vpT' γvT svT ssvT rsvT))) (p : Expr OO_cka Γ' .bool)
    (s : Expr OO_cka Γ' (vpT' γvT svT ssvT rsvT)) (c : Expr OO_cka Γ' HdrCtTy)
    (rec_ : Expr OO_cka Γ' (.opt SM.Engine.cRecTy)) :
    (SM.Engine.vRecvC hk h ctx p s c rec_).cost ≤
      h.cost + ctx.cost + p.cost + s.cost + c.cost + rec_.cost + 2 * H + 1000 := by
  have hsr := @hhk.startRecv_le; have hfr := @hhk.fsRecv_le; rdsl_ub! using [hsr, hfr]

lemma commitEC_cost_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT) (H L : ℕ)
    (hhk : HooksCostBounded hk H) {Γ'}
    (es : Expr OO_cka Γ' (SM.Engine.esTy (vpT' γvT svT ssvT rsvT) hsT))
    (s : Expr OO_cka Γ' (SM.Engine.cGsTy (vpT' γvT svT ssvT rsvT))) (p : Expr OO_cka Γ' .bool)
    (old new : Expr OO_cka Γ' (vpT' γvT svT ssvT rsvT)) (pos : Expr OO_cka Γ' SM.posTy) :
    (SM.Engine.commitEC hk L es s p old new pos).cost ≤
      es.cost + s.cost + 2 * p.cost + old.cost + 2 * new.cost + 2 * pos.cost + H + 240 * L + 1500 := by
  have hcm := @hhk.commit_le; rdsl_ub! using [hcm]

private lemma modeCfgEC_challMsgE_cost {O' : Ops S_cka} (mo : SM.Construction.Mode) {Γ'}
    (ep : Expr O' Γ' .nat) (b : Expr O' Γ' .bool) (m0 m1 : Expr O' Γ' (.base .msg)) :
    ((SM.Engine.modeCfgEC O' mo).challMsgE ep b m0 m1).cost = b.cost + max m1.cost m0.cost + 1 := rfl

lemma implEC_cost_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (H L qep maxSkip : ℕ) (mo : SM.Construction.Mode) (hhk : HooksCostBounded hk H) {Γ'}
    (es : Expr OO_cka Γ' (SM.Engine.esTy (vpT' γvT svT ssvT rsvT) hsT)) (q : Expr OO_cka Γ' SMQTy) :
    (SM.Engine.implEC hk L 3 qep maxSkip (SM.Engine.modeCfgEC OO_cka mo) mo.policy es q).cost ≤
      es.cost + q.cost + 3 * H + 18000 * L +
        L * (bits (mo.tL.getD 0) + 2 * bits mo.tStar + 40) +
        (bits (mo.tL.getD 0) + 3) + 5 * bits mo.tStar + 5 * bits qep + (maxSkip + 1) + 18050 := by
  have hpol_tL : mo.policy.tL = mo.tL := rfl
  have hpol_tStar : mo.policy.tStar = mo.tStar := rfl
  have ht : ∀ {Δ} (es : Expr OO_cka Δ _) arg, (SM.Engine.transmitEC hk L 3 qep mo.policy es arg).cost ≤
      es.cost + arg.cost + 2 * H + 70 * L + L * (bits (mo.policy.tL.getD 0) + 2 * bits mo.policy.tStar + 40) +
        2 * bits mo.policy.tStar + 5 * bits qep + 2520 := fun _ _ => by
    rdsl_ub! keeping [SM.Engine.vSendC, SM.Engine.leakDoomE]
      using [vSendC_cost_le hk H hhk, leakDoomE_cost_le (O' := OO_cka) L mo.policy]
  have hc : ∀ {Δ} (es : Expr OO_cka Δ _) arg,
      (SM.Engine.challEC hk L 3 qep (SM.Engine.modeCfgEC OO_cka mo) mo.policy es arg).cost ≤
      es.cost + arg.cost + 2 * H + 70 * L + L * (bits (mo.policy.tL.getD 0) + 2 * bits mo.policy.tStar + 40) +
        2 * bits mo.policy.tStar + bits mo.tStar + 5 * bits qep + 2720 := fun _ _ => by
    rdsl_ub! keeping [SM.Engine.vSendC, SM.Engine.leakDoomE, SM.Engine.modeCfgEC]
      using [vSendC_cost_le hk H hhk, leakDoomE_cost_le (O' := OO_cka) L mo.policy,
        modeCfgEC_challOKE_cost_le (O' := OO_cka) mo, modeCfgEC_challMsgE_cost (O' := OO_cka) mo]
  have hd : ∀ {Δ} (es : Expr OO_cka Δ _) arg,
      (SM.Engine.deliverEC hk L maxSkip (SM.Engine.modeCfgEC OO_cka mo) es arg).cost ≤
      es.cost + arg.cost + 3 * H + 600 * L + (maxSkip + 1) + 4600 := fun _ _ => by
    have hms := bits_le_succ maxSkip
    rdsl_ub! keeping [SM.Engine.vRecvC, SM.Engine.commitEC]
      using [hms, vRecvC_cost_le hk H hhk, commitEC_cost_le hk H L hhk]
  have hi : ∀ {Δ} (es : Expr OO_cka Δ _) arg,
      (SM.Engine.injectEC hk L 3 qep (SM.Engine.modeCfgEC OO_cka mo) es arg).cost ≤
      es.cost + arg.cost + 3 * H + 600 * L + bits qep + bits mo.tStar + 4210 := fun _ _ => by
    have hqep1 := bits_succ_le qep
    rdsl_ub! keeping [SM.Engine.vRecvC, SM.Engine.commitEC, SM.Engine.modeCfgEC]
      using [hqep1, vRecvC_cost_le hk H hhk, commitEC_cost_le hk H L hhk,
        modeCfgEC_injectFullE_cost_le (O' := OO_cka) mo]
  have hcr : ∀ {Δ} (es : Expr OO_cka Δ _) p, (SM.Engine.corrEC hk L mo.policy es p).cost ≤
      es.cost + p.cost + H + 18000 * L + L * (bits (mo.policy.tL.getD 0) + 2 * bits mo.policy.tStar + 40) +
        (bits (mo.policy.tL.getD 0) + 3) + 4 * bits mo.policy.tStar + 15020 := fun _ _ => by
    have hrv := @hhk.reveal_le
    rdsl_ub! keeping [SM.Engine.leakDoomE, SM.Engine.corrDoomE, SM.Engine.cAfterCorrE]
      using [hrv, leakDoomE_cost_le (O' := OO_cka) L mo.policy,
        corrDoomE_cost_le (O' := OO_cka) mo.policy, cAfterCorrE_cost_le (O' := OO_cka) L]
  simp only [hpol_tL, hpol_tStar] at ht hc hcr
  simp only [SM.Engine.implEC, Comp.cost, Expr.cost]
  have hstep : ∀ a b c d e : ℕ,
      a ≤ 3 + 2 * H + 70 * L + L * (bits (mo.tL.getD 0) + 2 * bits mo.tStar + 40) + 2 * bits mo.tStar + 5 * bits qep + 2520 →
      b ≤ 3 + 2 * H + 70 * L + L * (bits (mo.tL.getD 0) + 2 * bits mo.tStar + 40) + 3 * bits mo.tStar + 5 * bits qep + 2720 →
      c ≤ 3 + 3 * H + 600 * L + (maxSkip + 1) + 4600 →
      d ≤ 3 + 3 * H + 600 * L + bits qep + bits mo.tStar + 4210 →
      e ≤ 3 + H + 18000 * L + L * (bits (mo.tL.getD 0) + 2 * bits mo.tStar + 40) + (bits (mo.tL.getD 0) + 3) + 4 * bits mo.tStar + 15020 →
      es.cost + q.cost + 1 + 1 + (1 + 1 + max (1 + max (1 + max (1 + max
        (a + (1 + 1 + 1 + 1 + 1 + 1 + (1 + 1) + 1 + 1) + 1)
        (b + (1 + 1 + 1 + 1 + 1 + 1 + (1 + 1) + 1 + 1) + 1) + 1)
        (c + (1 + 1 + 1 + 1 + 1 + (1 + 1) + 1 + 1) + 1) + 1)
        (d + (1 + 1 + 1 + 1 + (1 + 1) + 1 + 1) + 1) + 1)
        (e + (1 + 1 + 1 + (1 + 1) + 1 + 1) + 1) + 1) + 1 ≤
      es.cost + q.cost + 3 * H + 18000 * L + L * (bits (mo.tL.getD 0) + 2 * bits mo.tStar + 40) +
        (bits (mo.tL.getD 0) + 3) + 5 * bits mo.tStar + 5 * bits qep + (maxSkip + 1) + 18050 := by
    intros; omega
  exact hstep _ _ _ _ _
    ((ht _ _).trans (by simp [Expr.cost]))
    ((hc _ _).trans (by simp [Expr.cost]; omega))
    ((hd _ _).trans (by simp [Expr.cost]))
    ((hi _ _).trans (by simp [Expr.cost]))
    ((hcr _ _).trans (by simp [Expr.cost]))

section HookBounds

variable {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
  {sampI : ProbComp I} {sampK : ProbComp K}

local notation "hsTy_fs" => SM.Construction.fsHsTy KC Γ CCoins T I KR RSt K SS RS M E

lemma hooksCKAC_costBounded (B : ℕ) (mo : SM.Construction.Mode) :
    HooksCostBounded
      (SM.Construction.hooksCKAC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
        (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit)
        (prngUp := prngUp) (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
        (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
        (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
        (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) B 1 mo)
      (3 * bits mo.tH + bits mo.tStar + (B + 1) + 1010) where
  startSend_le _ _ _ _ _ _ _ := by dsimp only [SM.Construction.hooksCKAC]; have := bits_succ_le mo.tH; rdsl_ub!
  startRecv_le _ _ _ _ _ _ _ := by dsimp only [SM.Construction.hooksCKAC]; rdsl_ub!
  fsSend_le _ _ _ _ _ _ _ _ := by dsimp only [SM.Construction.hooksCKAC]; rdsl_ub!
  fsRecv_le _ _ _ _ _ _ _ _ := by dsimp only [SM.Construction.hooksCKAC]; have := bits_le_succ B; rdsl_ub!
  commit_le _ _ _ _ _ := by dsimp only [SM.Construction.hooksCKAC]; have := bits_succ_le mo.tH; rdsl_ub!
  reveal_le _ _ _ _ := by dsimp only [SM.Construction.hooksCKAC]; rdsl_ub!

lemma hooksPRNGC_costBounded (B : ℕ) (mo : SM.Construction.Mode) :
    HooksCostBounded
      (SM.Construction.hooksPRNGC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
        (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit)
        (prngUp := prngUp) (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
        (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
        (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
        (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) B mo)
      (2 * bits mo.tStar + 3 * bits mo.tH + (B + 1) + 910) where
  startSend_le _ _ _ _ _ _ _ := by dsimp only [SM.Construction.hooksPRNGC]; rdsl_ub!
  startRecv_le _ _ _ _ _ _ _ := by dsimp only [SM.Construction.hooksPRNGC]; rdsl_ub!
  fsSend_le _ _ _ _ _ _ _ _ := by dsimp only [SM.Construction.hooksPRNGC]; rdsl_ub!
  fsRecv_le _ _ _ _ _ _ _ _ := by dsimp only [SM.Construction.hooksPRNGC]; have := bits_le_succ B; rdsl_ub!
  commit_le _ _ _ _ _ := by dsimp only [SM.Construction.hooksPRNGC]; rdsl_ub!
  reveal_le _ _ _ _ := by dsimp only [SM.Construction.hooksPRNGC]; rdsl_ub!

lemma initPRNGEStateC_cost_le (mo : SM.Construction.Mode) {Γ'} (bE : Expr OO_cka Γ' .bool) :
    (SM.Construction.initPRNGEStateC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit)
      (prngUp := prngUp) (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) mo bE).cost ≤
      bE.cost + 2 * bits mo.tStar + 3 * bits mo.tH + 910 := by rdsl_ub!

private lemma extOfE_cost_le (L j : ℕ) {Γ'} (hE : Expr OO_cka Γ' hsTy_fs)
    (sidE : Expr OO_cka Γ' (.opt (.base .i))) :
    (SM.Construction.extOfE L j hE sidE).cost ≤
      hE.cost + sidE.cost + 30 * L + 2 * (j + 1) + 130 := by
  have := bits_le_succ j; rdsl_ub!

private lemma rootFSC_cost_le (L : ℕ) (mo : SM.Construction.Mode) {Γ'}
    (hE : Expr OO_cka Γ' hsTy_fs) (tE : Expr OO_cka Γ' .nat)
    (ikE : Expr OO_cka Γ' (.base .i)) (σE : Expr OO_cka Γ' (.base .sig)) :
    (SM.Construction.rootFSC (sampKR := sampKR) (sampKC := sampKC)
      (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) L mo hE tE ikE σE).cost ≤
      hE.cost + tE.cost + ikE.cost + σE.cost + 12 * L + 2 * bits mo.tStar + 2 * bits mo.tH + 260 := by
  rdsl_ub!

lemma hooksFSC_costBounded_linear (L B : ℕ) (mo : SM.Construction.Mode) (j : ℕ) :
    HooksCostBounded
      (SM.Construction.hooksFSC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
        (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit)
        (prngUp := prngUp) (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
        (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
        (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
        (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) L B 1 mo j)
      (300 * L + 20 * (j + 1) + 2 * bits mo.tStar + 2 * bits mo.tH + (B + 1) + 2110) where
  startSend_le _ _ _ _ _ _ _ := by
    dsimp only [SM.Construction.hooksFSC]
    have hr := fun {Δ} => @rootFSC_cost_le _ _ _ _ _ _ _ _ _ _ _ _ ckaInitA ckaInitB ckaSend
      ckaReceive prngInit prngUp fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE
      lam defaultE sampKR sampKC sampCCoins sampI sampK L mo Δ
    have he := fun {Δ} => @extOfE_cost_le _ _ _ _ _ _ _ _ _ _ _ _ ckaInitA ckaInitB ckaSend
      ckaReceive prngInit prngUp fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE
      lam defaultE L j Δ
    rdsl_ub! keeping [SM.Construction.rootFSC, SM.Construction.extOfE] using [hr, he]
  startRecv_le _ _ _ _ _ _ _ := by dsimp only [SM.Construction.hooksFSC]; have := bits_le_succ j; rdsl_ub!
  fsSend_le _ _ _ _ _ _ _ _ := by dsimp only [SM.Construction.hooksFSC]; rdsl_ub!
  fsRecv_le _ _ _ _ _ _ _ _ := by dsimp only [SM.Construction.hooksFSC]; have := bits_le_succ B; rdsl_ub!
  commit_le _ _ _ _ _ := by dsimp only [SM.Construction.hooksFSC]; rdsl_ub!
  reveal_le _ _ _ _ := by dsimp only [SM.Construction.hooksFSC]; rdsl_ub!

lemma hooksFSC_costBounded (L B : ℕ) (mo : SM.Construction.Mode) (j : ℕ) :
    HooksCostBounded
      (SM.Construction.hooksFSC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
        (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit)
        (prngUp := prngUp) (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
        (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
        (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
        (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
        (sampI := sampI) (sampK := sampK) L B 1 mo j)
      (L * L + 300 * L + 20 * (j + 1) + 2 * bits mo.tStar + 2 * bits mo.tH + (B + 1) + 2110) :=
  (hooksFSC_costBounded_linear L B mo j).mono (by omega)

lemma initFSEStateC_cost_le (L : ℕ) (mo : SM.Construction.Mode) (j : ℕ) {Γ'}
    (bE : Expr OO_cka Γ' .bool) :
    (SM.Construction.initFSEStateC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit)
      (prngUp := prngUp) (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) L mo j bE).cost ≤
      bE.cost + 200 * L + 12 * (j + 1) + 2 * bits mo.tStar + 2 * bits mo.tH + 2010 := by
  have hr := fun {Δ} => @rootFSC_cost_le _ _ _ _ _ _ _ _ _ _ _ _ ckaInitA ckaInitB ckaSend
    ckaReceive prngInit prngUp fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE
    lam defaultE sampKR sampKC sampCCoins sampI sampK L mo Δ
  have he := fun {Δ} => @extOfE_cost_le _ _ _ _ _ _ _ _ _ _ _ _ ckaInitA ckaInitB ckaSend
    ckaReceive prngInit prngUp fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE
    lam defaultE L j Δ
  rdsl_ub! keeping [SM.Construction.rootFSC, SM.Construction.extOfE] using [hr, he]

lemma initCKAEStateC_cost_le (mo : SM.Construction.Mode) {Γ'} (bE : Expr OO_cka Γ' .bool) :
    (SM.Construction.initCKAEStateC (ckaInitA := ckaInitA) (ckaInitB := ckaInitB)
      (ckaSend := ckaSend) (ckaReceive := ckaReceive) (prngInit := prngInit)
      (prngUp := prngUp) (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
      (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
      (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
      (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
      (sampI := sampI) (sampK := sampK) mo bE).cost ≤ bE.cost + 500 := by rdsl_ub!

end HookBounds

lemma targetsL_bounds {t : ℕ} {tL : Option ℕ} (htL : tL ∈ admissibleLastLeakGuesses (2 + 1) t) :
    tL.getD 0 ≤ t ∧ healEpoch tL ≤ t := by
  simp only [admissibleLastLeakGuesses, Finset.mem_insert, Finset.mem_image, Finset.mem_range] at htL
  rcases htL with rfl | ⟨_, _, rfl⟩
  · simp [healEpoch]
  · simp only [Option.getD_some, healEpoch]; omega

abbrev fig8StepBound (q qep : ℕ) : ℕ :=
  let L := q + 1
  let B := (q + 1) * (maxForwardJumps + 1)
  20000 * L + L * (3 * ReductionDsl.bits qep + 60) + 3 * B +
    200 * ReductionDsl.bits qep + 350000

lemma fig8_poly_le_ratchetCostBudget (q qep : ℕ) :
    (q + 1) * fig8StepBound q qep ≤ ratchetCostBudget q qep := by
  unfold ratchetCostBudget fig8StepBound; dsimp only
  set M := maxForwardJumps + bits qep; set L := q + 1
  have : maxForwardJumps = 25000 := rfl; have := one_le_bits qep
  have hLM : 25001 ≤ L * M := le_trans (by omega) (Nat.mul_le_mul (by omega : 1 ≤ L) (by omega : 25001 ≤ M))
  have : (q + 1) * (maxForwardJumps + 1) ≤ L * M := Nat.mul_le_mul_left L (by omega)
  have : 20000 * L ≤ L * M := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left L (by omega)
  have h3b : 3 * bits qep + 60 ≤ 4 * M := by omega
  have : L * (3 * bits qep + 60) ≤ 4 * (L * M) := (Nat.mul_le_mul_left L h3b).trans_eq (by ring)
  have : bits qep ≤ L * M := le_trans (by omega) (Nat.le_mul_of_pos_left M (by omega))
  have hsum : 20000 * L + L * (3 * bits qep + 60) + 3 * ((q + 1) * (maxForwardJumps + 1)) +
      200 * bits qep + 350000 ≤ 2 ^ 12 * (L * M) := by omega
  exact (Nat.mul_le_mul_left L hsum).trans_eq (by ring)

lemma add_mul_le_ratchetCostBudget {q qep a b : ℕ}
    (ha : a ≤ fig8StepBound q qep) (hb : b ≤ fig8StepBound q qep) :
    a + q * b ≤ ratchetCostBudget q qep := by
  have := Nat.mul_le_mul_left q hb
  have : (q + 1) * fig8StepBound q qep = q * fig8StepBound q qep + fig8StepBound q qep := by ring
  exact (by omega : a + q * b ≤ (q + 1) * fig8StepBound q qep).trans (fig8_poly_le_ratchetCostBudget q qep)

end EngineCostHelpers

end Computational.Proofs.ReductionDsl.Fig8SourceCosts
