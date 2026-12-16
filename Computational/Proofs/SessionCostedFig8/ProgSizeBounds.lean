/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.ReductionDsl.Fig8WeightedParts
import Computational.Proofs.Tactics.RdslBoundTactic
public import Computational.Proofs.ReductionDsl.SizeBudgetBridge -- proof-setup: allow-public-import
public import Computational.Proofs.SessionCostedFig8.Bundles -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.Engine -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.RedCKA -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.RedFS -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.RedPRNG -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.Theorem1 -- proof-setup: allow-public-import
public import Computational.Proofs.SpecLemmas.Reductions.ReductionDsl.Core -- proof-setup: allow-public-import

/-!
# Weighted AST Size Bounds for Atomic Figure 8 Reductions

Proves compositional `exprSizeW` and `compSizeW` bounds for the Figure 8 engines, hooks, and atomic
reductions against `reductionSizeBudget`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.SessionCostedFig8.ProgSizeBounds

open OracleSpec OracleComp
open _root_.ReductionDsl (Sig Ty Ops Iface Expr Comp bits reductionSizeBudget)
open _root_.CryptoGames (Party)
open CryptoVerification.LibsignalSession (ratchetCostBudget)
open Computational.Proofs.SessionCostedFig8.Bundles (exprSizeW compSizeW smOpS smSampS smQueryS
  ckaOpS ckaSampS ckaQueryS)

section SizeSimps

variable {S' : Sig} {O' : Ops S'} {ι : Type} {TSpec : OracleSpec ι} {I' : Iface S' TSpec}
  (opS : O'.Op → ℕ) (sS : I'.smp.Samp → ℕ) (qS : I'.Tag → ℕ)

local notation "eW" => exprSizeW opS
local notation "cW" => compSizeW opS sS qS

@[simp] theorem exprSizeW_var {Γ t} (v : _root_.ReductionDsl.Var Γ t) : eW (Expr.var (O := O') v) = 1 := rfl
@[simp] theorem exprSizeW_v0 {Γ t} : eW (Expr.v0 (O := O') (Γ := Γ) (t := t)) = 1 := rfl
@[simp] theorem exprSizeW_v1 {Γ t a} : eW (Expr.v1 (O := O') (Γ := Γ) (t := t) (a := a)) = 1 := rfl
@[simp] theorem exprSizeW_v2 {Γ t a b} : eW (Expr.v2 (O := O') (Γ := Γ) (t := t) (a := a) (b := b)) = 1 := rfl
@[simp] theorem exprSizeW_v3 {Γ t a b c} : eW (Expr.v3 (O := O') (Γ := Γ) (t := t) (a := a) (b := b) (c := c)) = 1 := rfl
@[simp] theorem exprSizeW_v4 {Γ t a b c d} : eW (Expr.v4 (O := O') (Γ := Γ) (t := t) (a := a) (b := b) (c := c) (d := d)) = 1 := rfl
@[simp] theorem exprSizeW_v5 {Γ t a b c d e} : eW (Expr.v5 (O := O') (Γ := Γ) (t := t) (a := a) (b := b) (c := c) (d := d) (e := e)) = 1 := rfl
@[simp] theorem exprSizeW_v6 {Γ t a b c d e f} : eW (Expr.v6 (O := O') (Γ := Γ) (t := t) (a := a) (b := b) (c := c) (d := d) (e := e) (f := f)) = 1 := rfl
@[simp] theorem exprSizeW_v7 {Γ t a b c d e f g} : eW (Expr.v7 (O := O') (Γ := Γ) (t := t) (a := a) (b := b) (c := c) (d := d) (e := e) (f := f) (g := g)) = 1 := rfl
@[simp] theorem exprSizeW_unit {Γ} : eW (Expr.unit (O := O') (Γ := Γ)) = 1 := rfl
@[simp] theorem exprSizeW_bool {Γ} (b : Bool) : eW (Expr.bool (O := O') (Γ := Γ) b) = 1 := rfl
@[simp] theorem exprSizeW_nat {Γ} (n : ℕ) : eW (Expr.nat (O := O') (Γ := Γ) n) = bits n := rfl
@[simp] theorem exprSizeW_none {Γ t} : eW (Expr.none (O := O') (Γ := Γ) (t := t)) = 1 := rfl
@[simp] theorem exprSizeW_nil {Γ t} : eW (Expr.nil (O := O') (Γ := Γ) (t := t)) = 1 := rfl
@[simp] theorem exprSizeW_add {Γ} (a b : Expr O' Γ .nat) : eW (.add a b) = eW a + eW b + 1 := rfl
@[simp] theorem exprSizeW_sub {Γ} (a b : Expr O' Γ .nat) : eW (.sub a b) = eW a + eW b + 1 := rfl
@[simp] theorem exprSizeW_mulK {Γ} (k : ℕ) (a : Expr O' Γ .nat) : eW (.mulK k a) = eW a + bits k + 1 := rfl
@[simp] theorem exprSizeW_divK {Γ} (k : ℕ) (a : Expr O' Γ .nat) : eW (.divK k a) = eW a + bits k + 1 := rfl
@[simp] theorem exprSizeW_modK {Γ} (k : ℕ) (a : Expr O' Γ .nat) : eW (.modK k a) = eW a + bits k + 1 := rfl
@[simp] theorem exprSizeW_lt {Γ} (a b : Expr O' Γ .nat) : eW (.lt a b) = eW a + eW b + 1 := rfl
@[simp] theorem exprSizeW_eqN {Γ} (a b : Expr O' Γ .nat) : eW (.eqN a b) = eW a + eW b + 1 := rfl
@[simp] theorem exprSizeW_not {Γ} (a : Expr O' Γ .bool) : eW (.not a) = eW a + 1 := rfl
@[simp] theorem exprSizeW_and {Γ} (a b : Expr O' Γ .bool) : eW (.and a b) = eW a + eW b + 1 := rfl
@[simp] theorem exprSizeW_ite {Γ t} (c : Expr O' Γ .bool) (a b : Expr O' Γ t) : eW (.ite c a b) = eW c + eW a + eW b + 1 := rfl
@[simp] theorem exprSizeW_pair {Γ a b} (x : Expr O' Γ a) (y : Expr O' Γ b) : eW (.pair x y) = eW x + eW y + 1 := rfl
@[simp] theorem exprSizeW_fst {Γ a b} (x : Expr O' Γ (.prod a b)) : eW (.fst x) = eW x + 1 := rfl
@[simp] theorem exprSizeW_snd {Γ a b} (x : Expr O' Γ (.prod a b)) : eW (.snd x) = eW x + 1 := rfl
@[simp] theorem exprSizeW_inl {Γ a b} (x : Expr O' Γ a) : eW (.inl (u := b) x) = eW x + 1 := rfl
@[simp] theorem exprSizeW_inr {Γ a b} (x : Expr O' Γ b) : eW (.inr (t := a) x) = eW x + 1 := rfl
@[simp] theorem exprSizeW_some {Γ a} (x : Expr O' Γ a) : eW (.some x) = eW x + 1 := rfl
@[simp] theorem exprSizeW_caseOpt {Γ a b} (x : Expr O' Γ (.opt a)) (n : Expr O' Γ b) (s : Expr O' (a :: Γ) b) :
    eW (.caseOpt x n s) = eW x + eW n + eW s + 1 := rfl
@[simp] theorem exprSizeW_caseSum {Γ a b c} (x : Expr O' Γ (.sum a b)) (l : Expr O' (a :: Γ) c) (r : Expr O' (b :: Γ) c) :
    eW (.caseSum x l r) = eW x + eW l + eW r + 1 := rfl
@[simp] theorem exprSizeW_letE {Γ a b} (x : Expr O' Γ a) (y : Expr O' (a :: Γ) b) : eW (.letE x y) = eW x + eW y + 1 := rfl
@[simp] theorem exprSizeW_op {Γ} (o : O'.Op) (x : Expr O' Γ (O'.dom o)) : eW (.op o x) = eW x + opS o := rfl
@[simp] theorem exprSizeW_cons {Γ a} (x : Expr O' Γ a) (xs : Expr O' Γ (.list a)) : eW (.cons x xs) = eW x + eW xs + 1 := rfl
@[simp] theorem exprSizeW_len {Γ a} (xs : Expr O' Γ (.list a)) : eW (.len xs) = eW xs + 1 := rfl
@[simp] theorem exprSizeW_take {Γ a} (n : Expr O' Γ .nat) (xs : Expr O' Γ (.list a)) : eW (.take n xs) = eW n + eW xs + 1 := rfl
@[simp] theorem exprSizeW_appendL {Γ a} (K : ℕ) (xs ys : Expr O' Γ (.list a)) :
    eW (.appendL K xs ys) = eW xs + eW ys + bits K + 1 := rfl
@[simp] theorem exprSizeW_findB {Γ a} (K : ℕ) (xs : Expr O' Γ (.list a)) (p : Expr O' (a :: Γ) .bool) :
    eW (.findB K xs p) = eW xs + eW p + bits K + 1 := rfl
@[simp] theorem exprSizeW_anyB {Γ a} (K : ℕ) (xs : Expr O' Γ (.list a)) (p : Expr O' (a :: Γ) .bool) :
    eW (.anyB K xs p) = eW xs + eW p + bits K + 1 := rfl
@[simp] theorem exprSizeW_mapB {Γ a b} (K : ℕ) (xs : Expr O' Γ (.list a)) (f : Expr O' (a :: Γ) b) :
    eW (.mapB K xs f) = eW xs + eW f + bits K + 1 := rfl
@[simp] theorem exprSizeW_foldrB {Γ a b} (K : ℕ) (xs : Expr O' Γ (.list a)) (z : Expr O' Γ b) (f : Expr O' (a :: b :: Γ) b) :
    eW (.foldrB K xs z f) = eW xs + eW z + eW f + bits K + 1 := rfl
@[simp] theorem exprSizeW_tconst {Γ a} (x : Expr O' Γ a) : eW (.tconst x) = eW x + 1 := rfl
@[simp] theorem exprSizeW_tget {Γ a} (m : Expr O' Γ (.tbl a)) (i : Expr O' Γ .nat) : eW (.tget m i) = eW m + eW i + 1 := rfl
@[simp] theorem exprSizeW_tset {Γ a} (m : Expr O' Γ (.tbl a)) (i : Expr O' Γ .nat) (x : Expr O' Γ a) :
    eW (.tset m i x) = eW m + eW i + eW x + 1 := rfl

@[simp] theorem compSizeW_ret {Γ t} (e : Expr O' Γ t) : cW (.ret e) = eW e + 1 := rfl
@[simp] theorem compSizeW_bind {Γ t u} (c : Comp O' I' Γ t) (k : Comp O' I' (t :: Γ) u) :
    cW (.bind c k) = cW c + cW k + 1 := rfl
@[simp] theorem compSizeW_ite {Γ t} (b : Expr O' Γ .bool) (c d : Comp O' I' Γ t) :
    cW (.ite b c d) = eW b + cW c + cW d + 1 := rfl
@[simp] theorem compSizeW_caseOpt {Γ a t} (b : Expr O' Γ (.opt a)) (c : Comp O' I' Γ t) (d : Comp O' I' (a :: Γ) t) :
    cW (.caseOpt b c d) = eW b + cW c + cW d + 1 := rfl
@[simp] theorem compSizeW_caseSum {Γ a b t} (e : Expr O' Γ (.sum a b)) (c : Comp O' I' (a :: Γ) t) (d : Comp O' I' (b :: Γ) t) :
    cW (.caseSum e c d) = eW e + cW c + cW d + 1 := rfl
@[simp] theorem compSizeW_sample {Γ} (s : I'.smp.Samp) (e : Expr O' Γ (I'.smp.sDom s)) :
    cW (.sample s e) = eW e + sS s := rfl
@[simp] theorem compSizeW_query {Γ} (g : I'.Tag) (e : Expr O' Γ (I'.dom g)) :
    cW (.query g e) = eW e + qS g := rfl
@[simp] theorem compSizeW_iter {Γ t} (n : ℕ) (e : Expr O' Γ t) (body : Comp O' I' (t :: Γ) t) :
    cW (.iter n e body) = eW e + cW body + bits n + 1 := rfl
@[simp] theorem compSizeW_findM {Γ a} (n : ℕ) (e : Expr O' Γ (.list a)) (body : Comp O' I' (a :: Γ) .bool) :
    cW (.findM n e body) = eW e + cW body + bits n + 1 := rfl
@[simp] theorem compSizeW_anyM {Γ a} (n : ℕ) (e : Expr O' Γ (.list a)) (body : Comp O' I' (a :: Γ) .bool) :
    cW (.anyM n e body) = eW e + cW body + bits n + 1 := rfl
@[simp] theorem compSizeW_mapM {Γ a b} (n : ℕ) (e : Expr O' Γ (.list a)) (body : Comp O' I' (a :: Γ) b) :
    cW (.mapM n e body) = eW e + cW body + bits n + 1 := rfl
@[simp] theorem compSizeW_consumeFirstM {Γ a} (K : ℕ) (l : Expr O' Γ (.list a))
    (p : Comp O' I' (a :: Γ) .bool) (mk : Expr O' (a :: Γ) a) :
    cW (.consumeFirstM K l p mk) = eW l + cW p + eW mk + bits K + 1 := rfl
@[simp] theorem compSizeW_foldM {Γ a b} (K : ℕ) (l : Expr O' Γ (.list a)) (z : Expr O' Γ b)
    (f : Comp O' I' (a :: b :: Γ) b) :
    cW (.foldM K l z f) = eW l + eW z + cW f + bits K + 1 := rfl

end SizeSimps

section BudgetBridge

open CryptoGames.LibsignalSession (maxForwardJumps)
open Computational.Proofs.ReductionDsl.SizeBudgetBridge
  (bits_mono bits_pos bits_succ_le size_le_budget_of_log_cost)

theorem bits_le_succ_nat : ∀ k, bits k ≤ k + 1
  | 0 => by decide
  | k + 1 => by have := bits_succ_le k; have := bits_le_succ_nat k; omega

private theorem bits_le_ratchetCostBudget_of_le {x q qep : ℕ}
    (hx : x ≤ 102404096 * (q + 1)) : bits x ≤ bits (ratchetCostBudget q qep) := by
  apply bits_mono; unfold ratchetCostBudget maxForwardJumps
  have hbq : 1 ≤ bits qep := bits_pos qep
  have hsq : q + 1 ≤ (q + 1) ^ 2 := by nlinarith
  have : 25001 * (q + 1) ≤ (q + 1) ^ 2 * (25000 + bits qep) := by nlinarith
  nlinarith

theorem bits_le_ratchetCostBudget_of_le_linear {x q qep : ℕ}
    (hx : x ≤ 4096 * q + 102400000) : bits x ≤ bits (ratchetCostBudget q qep) :=
  bits_le_ratchetCostBudget_of_le (by omega)

theorem bits_qep_le_ratchetCostBudget {q qep : ℕ} (hqep : qep ≤ 4096 * q + 100000000) :
    bits qep ≤ bits (ratchetCostBudget q qep) :=
  bits_le_ratchetCostBudget_of_le_linear (by omega)

theorem bits_B0_le_ratchetCostBudget (q qep : ℕ) :
    bits ((q + 1) * (maxForwardJumps + 1)) ≤ bits (ratchetCostBudget q qep) :=
  bits_le_ratchetCostBudget_of_le (by unfold maxForwardJumps; omega)

theorem size_le_ratchetSizeBudget {sz C₀ C₁ q qep : ℕ} (h₀ : C₀ ≤ 2 ^ 22) (h₁ : C₁ ≤ 2 ^ 11)
    (h : sz ≤ C₀ + C₁ * bits (ratchetCostBudget q qep)) :
    sz ≤ reductionSizeBudget + 2 ^ 12 * bits (ratchetCostBudget q qep) :=
  size_le_budget_of_log_cost h₀ h₁ h

end BudgetBridge

set_option linter.unusedSimpArgs false
set_option maxRecDepth 200000

theorem bits_zero : bits 0 = 1 := rfl
theorem bits_one : bits 1 = 1 := rfl
theorem bits_two : bits 2 = 2 := rfl
theorem bits_three : bits 3 = 2 := rfl
theorem bits_four : bits 4 = 3 := rfl

section Thm1SizeHelpers

open Computational.Proofs.ReductionDsl.SizeBudgetBridge (bits_succ_le)

variable {Key St St₂ Msg Coins RCoins C : Type}
  {init : Party → Key → Option St} {send : St → Msg → Coins → Option (St × C)}
  {receive : St → C → RCoins → Option (St × ℕ × ℕ × Msg)}
  {eqMsg : Msg → Msg → Bool} {eqCt : C → C → Bool} {blank : Msg → Msg}
  {injOK : C → Bool} {stOK : Party → St → Bool} {φ : St → Option St₂}
  {stSort : CryptoGames.SM.SMSort}
  {sampKey : ProbComp (Option Key)} {sampCoins : ProbComp (Option Coins)}
  {sampRCoins : ProbComp (Option RCoins)}

theorem thm1_simInitC_sizeW_le :
    compSizeW smOpS smSampS smQueryS (CryptoGames.SM.simInitC (init := init) (send := send)
      (receive := receive) (eqMsg := eqMsg) (eqCt := eqCt) (blank := blank) (injOK := injOK)
      (stOK := stOK) (φ := φ) (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins)
      (sampRCoins := sampRCoins)) ≤ 1000 := by
  rdsl_ub!

theorem thm1_simHandleC_sizeW_le (K qep : ℕ) (realEpoch : Option ℕ) :
    compSizeW smOpS smSampS smQueryS (CryptoGames.SM.simHandleC (init := init) (send := send)
      (receive := receive) (eqMsg := eqMsg) (eqCt := eqCt) (blank := blank) (injOK := injOK)
      (stOK := stOK) (φ := φ) (stSort := stSort) (sampKey := sampKey) (sampCoins := sampCoins)
      (sampRCoins := sampRCoins) K 3 qep realEpoch) ≤
      50 * bits K + 30 * bits qep + 10 * bits (realEpoch.getD 0) + 20000 := by
  have hqep1 := bits_succ_le qep; have hre1 := bits_succ_le (realEpoch.getD 0)
  cases realEpoch <;>
    (simp only [Option.getD_none, Option.getD_some] at hre1 ⊢; rdsl_ub_step!
     simp only [compSizeW_ite, compSizeW_query, exprSizeW_letE, exprSizeW_pair, exprSizeW_ite,
       exprSizeW_eqN, exprSizeW_lt, exprSizeW_nat, exprSizeW_op, exprSizeW_fst, exprSizeW_snd,
       exprSizeW_v0, exprSizeW_v1, CryptoGames.SM.mB, CryptoGames.SM.pGet, CryptoGames.SM.mEpoch,
       smOpS, smQueryS]; omega)

end Thm1SizeHelpers

section EngineSizeHelpers

open CryptoGames.SM.Construction (Header Mode)
open CryptoGames.SM.Engine (HooksC Policy cGsTy cRecTy esTy vpTblTy optNatLit modeCfgEC corrDoomE
  cInTransitE authOutE privValidE privOutC vSendC vRecvC commitEC transmitEC challEC deliverEC
  injectEC corrEC implEC)
open Computational.Proofs.ReductionDsl.SizeBudgetBridge (bits_succ_le)

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  {ckaInitA : KC → Γ} {ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I}
  {ckaReceive : Γ → T → Γ × I} {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS} {fsSend : SS → Header T → M → SS × E}
  {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E}

local notation "S_cka" => CryptoGames.CKA.ckaSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "OO_cka" =>
  CryptoGames.CKA.ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "hdrTy" => CryptoGames.CKA.ckaHdrTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "hdrCtTy" => CryptoGames.CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "smQTy" => CryptoGames.CKA.ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E
local notation:max "vpTy" g:arg s:arg ss:arg rs:arg => @vpTblTy KC Γ CCoins T I KR RSt K SS RS M E g s ss rs
local notation:max "eS" B:arg e:arg => exprSizeW (O := OO_cka) (ckaOpS B) e
local notation:max "cS" B:arg sS:arg qS:arg c:arg => compSizeW (O := OO_cka) (ckaOpS B) sS qS c

local syntax:max "cka!" term:arg : term
local macro_rules
  | `(cka! $f) => `($f (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
      (lam := lam) (defaultE := defaultE))

theorem optNatLit_sizeW {S' : Sig} {O' : Ops S'} (opS : O'.Op → ℕ) {Γ'} (o : Option ℕ) :
    exprSizeW opS (optNatLit (O' := O') (Γ' := Γ') o) =
      if o.isSome then bits (o.getD 0) + 1 else 1 := by cases o <;> rfl

private theorem modeCfgEC_challOKE_sizeW {O' : Ops S_cka} (opS : O'.Op → ℕ) (mo : Mode)
    {Γ'} (e : Expr O' Γ' .nat) :
    exprSizeW opS ((modeCfgEC O' mo).challOKE e) =
      if mo.auth then 1 else exprSizeW opS e + bits mo.tStar + 1 := by
  cases h : mo.auth <;> simp [modeCfgEC, h]

theorem modeCfgEC_injectFullE_sizeW {O' : Ops S_cka} (opS : O'.Op → ℕ) (mo : Mode)
    {Γ'} (e : Expr O' Γ' .nat) :
    exprSizeW opS ((modeCfgEC O' mo).injectFullE e) =
      if mo.auth then exprSizeW opS e + bits mo.tStar + 1 else 1 := by
  cases h : mo.auth <;> simp [modeCfgEC, h]

private theorem modeCfgEC_challMsgE_sizeW {O' : Ops S_cka} (opS : O'.Op → ℕ) (mo : Mode)
    {Γ'} (ep : Expr O' Γ' .nat) (b : Expr O' Γ' .bool) (m0 m1 : Expr O' Γ' (.base .msg)) :
    exprSizeW opS ((modeCfgEC O' mo).challMsgE ep b m0 m1) =
      exprSizeW opS b + exprSizeW opS m1 + exprSizeW opS m0 + 1 := rfl

private theorem corrDoomE_sizeW_le {O' : Ops S_cka} (opS : O'.Op → ℕ) {vpT : Ty S_cka}
    (π : Policy) {Γ'} (g : Expr O' Γ' (cGsTy vpT)) (p : Expr O' Γ' .bool) :
    exprSizeW opS (corrDoomE π g p) ≤
      exprSizeW opS g + exprSizeW opS p + bits (π.tL.getD 0) + 2 * bits π.tStar + 80 := by
  cases h : π.auth <;>
    (dsimp only [corrDoomE]; rw [h]; rdsl_ub! keeping [optNatLit] using [optNatLit_sizeW opS])

structure HooksSizeBounded {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} (B0 : ℕ) (sS : I'.smp.Samp → ℕ) (qS : I'.Tag → ℕ)
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT) (Ho Hs Hr : ℕ) : Prop where
  startSend_le : ∀ {Γ'} (h : Expr OO_cka Γ' hsT) (ctx : Expr OO_cka Γ' (cGsTy (vpTy γvT svT ssvT rsvT)))
      (p : Expr OO_cka Γ' .bool) (t : Expr OO_cka Γ' .nat) (γv : Expr OO_cka Γ' γvT)
      (σ : Expr OO_cka Γ' svT) (r : Expr OO_cka Γ' (.opt (.base .ccoins))),
      cS B0 sS qS (hk.startSend h ctx p t γv σ r) ≤
        4 * (eS B0 h + eS B0 ctx + eS B0 p + eS B0 t + eS B0 γv + eS B0 σ + eS B0 r) + Ho
  startRecv_le : ∀ {Γ'} (h : Expr OO_cka Γ' hsT) (ctx : Expr OO_cka Γ' (cGsTy (vpTy γvT svT ssvT rsvT)))
      (p : Expr OO_cka Γ' .bool) (t : Expr OO_cka Γ' .nat) (γv : Expr OO_cka Γ' γvT)
      (σ : Expr OO_cka Γ' svT) (tn : Expr OO_cka Γ' (.base .t)),
      cS B0 sS qS (hk.startRecv h ctx p t γv σ tn) ≤
        4 * (eS B0 h + eS B0 ctx + eS B0 p + eS B0 t + eS B0 γv + eS B0 σ + eS B0 tn) + Ho
  fsSend_le : ∀ {Γ'} (h : Expr OO_cka Γ' hsT) (ctx : Expr OO_cka Γ' (cGsTy (vpTy γvT svT ssvT rsvT)))
      (p : Expr OO_cka Γ' .bool) (t : Expr OO_cka Γ' .nat) (ss : Expr OO_cka Γ' ssvT)
      (hdr : Expr OO_cka Γ' hdrTy) (m : Expr OO_cka Γ' (.base .msg))
      (pair : Expr OO_cka Γ' (.opt (.prod (.base .msg) (.base .msg)))),
      cS B0 sS qS (hk.fsSend h ctx p t ss hdr m pair) ≤
        4 * (eS B0 h + eS B0 ctx + eS B0 p + eS B0 t + eS B0 ss + eS B0 hdr + eS B0 m + eS B0 pair) + Hs
  fsRecv_le : ∀ {Γ'} (h : Expr OO_cka Γ' hsT) (ctx : Expr OO_cka Γ' (cGsTy (vpTy γvT svT ssvT rsvT)))
      (p : Expr OO_cka Γ' .bool) (t : Expr OO_cka Γ' .nat) (rs : Expr OO_cka Γ' rsvT)
      (hdr : Expr OO_cka Γ' hdrTy) (e : Expr OO_cka Γ' (.base .ct)) (rec_ : Expr OO_cka Γ' (.opt cRecTy)),
      cS B0 sS qS (hk.fsRecv h ctx p t rs hdr e rec_) ≤
        4 * (eS B0 h + eS B0 ctx + eS B0 p + eS B0 t + eS B0 rs + eS B0 hdr + eS B0 e + eS B0 rec_) + Hr
  commit_le : ∀ {Γ'} (h : Expr OO_cka Γ' hsT) (ctx : Expr OO_cka Γ' (cGsTy (vpTy γvT svT ssvT rsvT)))
      (p : Expr OO_cka Γ' .bool) (old new : Expr OO_cka Γ' (vpTy γvT svT ssvT rsvT)),
      cS B0 sS qS (hk.commit h ctx p old new) ≤
        4 * (eS B0 h + eS B0 ctx + eS B0 p + eS B0 old + eS B0 new) + Ho
  reveal_le : ∀ {Γ'} (h : Expr OO_cka Γ' hsT) (ctx : Expr OO_cka Γ' (cGsTy (vpTy γvT svT ssvT rsvT)))
      (p : Expr OO_cka Γ' .bool) (vp : Expr OO_cka Γ' (vpTy γvT svT ssvT rsvT)),
      cS B0 sS qS (hk.reveal h ctx p vp) ≤ 4 * (eS B0 h + eS B0 ctx + eS B0 p + eS B0 vp) + Ho

theorem HooksSizeBounded.mono {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sS : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka} {hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT}
    {Ho Hs Hr Ho' Hs' Hr' : ℕ} (h : HooksSizeBounded B0 sS qS hk Ho Hs Hr)
    (hHo : Ho ≤ Ho') (hHs : Hs ≤ Hs') (hHr : Hr ≤ Hr') :
    HooksSizeBounded B0 sS qS hk Ho' Hs' Hr' where
  startSend_le hE ctx p t γv σ r := (h.startSend_le hE ctx p t γv σ r).trans (by omega)
  startRecv_le hE ctx p t γv σ tn := (h.startRecv_le hE ctx p t γv σ tn).trans (by omega)
  fsSend_le hE ctx p t ss hdr m pair := (h.fsSend_le hE ctx p t ss hdr m pair).trans (by omega)
  fsRecv_le hE ctx p t rs hdr e rec_ := (h.fsRecv_le hE ctx p t rs hdr e rec_).trans (by omega)
  commit_le hE ctx p old new := (h.commit_le hE ctx p old new).trans (by omega)
  reveal_le hE ctx p vp := (h.reveal_le hE ctx p vp).trans (by omega)

theorem cInTransitE_sizeW_le {vpT : Ty S_cka} (B0 L : ℕ) {Γ'}
    (s : Expr OO_cka Γ' (cGsTy vpT)) (qParty : Expr OO_cka Γ' .bool)
    (c : Expr OO_cka Γ' hdrCtTy) :
    eS B0 (cInTransitE L s qParty c) ≤ eS B0 s + eS B0 qParty + eS B0 c + bits L + 1000 := by
  rdsl_ub!

theorem pureEngineExprs_sizeW_le {O' : Ops S_cka} (opS : O'.Op → ℕ) {vpT hsT : Ty S_cka}
    (L : ℕ) (π : Policy) {Γ'} (es : Expr O' Γ' (esTy vpT hsT)) :
    exprSizeW opS (authOutE L 3 π es) ≤
      exprSizeW opS es + 10 * bits L + 5 * bits (π.tL.getD 0) + 5 * bits π.tStar + 400 ∧
    exprSizeW opS (privValidE L 3 π es) ≤
      exprSizeW opS es + 10 * bits L + 5 * bits (π.tL.getD 0) + 5 * bits π.tStar + 400 := by
  rdsl_ub! keeping [optNatLit] using [optNatLit_sizeW opS]

theorem privOutC_sizeW_le {O' : Ops S_cka} {ι : Type} {TSpec : OracleSpec ι}
    {I' : Iface S_cka TSpec} {vpT hsT : Ty S_cka}
    (opS : O'.Op → ℕ) (sS : I'.smp.Samp → ℕ) (qS : I'.Tag → ℕ) (L : ℕ) (π : Policy)
    (drawBit : ∀ {Γ''}, Comp O' I' Γ'' .bool) {Γ'}
    (b b' : Expr O' Γ' .bool) (es : Expr O' Γ' (esTy vpT hsT)) :
    compSizeW opS sS qS (privOutC L 3 π drawBit b b' es) ≤
      exprSizeW opS es + exprSizeW opS b + 2 * exprSizeW opS b' +
        compSizeW opS sS qS (drawBit (Γ'' := Γ')) +
        10 * bits L + 5 * bits (π.tL.getD 0) + 5 * bits π.tStar + 420 := by
  have hpv := (pureEngineExprs_sizeW_le opS L π es).2
  rdsl_ub! keeping [privValidE] using [hpv]

theorem vSendC_sizeW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sS : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT) (Ho Hs Hr : ℕ)
    (hhk : HooksSizeBounded B0 sS qS hk Ho Hs Hr) {Γ'} (h : Expr OO_cka Γ' hsT)
    (ctx : Expr OO_cka Γ' (cGsTy (vpTy γvT svT ssvT rsvT))) (p : Expr OO_cka Γ' .bool)
    (s : Expr OO_cka Γ' (vpTy γvT svT ssvT rsvT)) (m : Expr OO_cka Γ' (.base .msg))
    (pair : Expr OO_cka Γ' (.opt (.prod (.base .msg) (.base .msg))))
    (r : Expr OO_cka Γ' (.opt (.base .ccoins))) :
    cS B0 sS qS (vSendC hk h ctx p s m pair r) ≤
      6 * (eS B0 h + eS B0 ctx + eS B0 p + eS B0 s + eS B0 m + eS B0 pair + eS B0 r) + Ho + Hs + 1000 := by
  have hss := @hhk.startSend_le; have hfs := @hhk.fsSend_le; rdsl_ub! using [hss, hfs]

theorem vRecvC_sizeW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sS : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT) (Ho Hs Hr : ℕ)
    (hhk : HooksSizeBounded B0 sS qS hk Ho Hs Hr) {Γ'} (h : Expr OO_cka Γ' hsT)
    (ctx : Expr OO_cka Γ' (cGsTy (vpTy γvT svT ssvT rsvT))) (p : Expr OO_cka Γ' .bool)
    (s : Expr OO_cka Γ' (vpTy γvT svT ssvT rsvT)) (c : Expr OO_cka Γ' hdrCtTy)
    (rec_ : Expr OO_cka Γ' (.opt cRecTy)) :
    cS B0 sS qS (vRecvC hk h ctx p s c rec_) ≤
      6 * (eS B0 h + eS B0 ctx + eS B0 p + eS B0 s + eS B0 c + eS B0 rec_) + Ho + Hr + 800 := by
  have hsr := @hhk.startRecv_le; have hfr := @hhk.fsRecv_le; rdsl_ub! using [hsr, hfr]

theorem commitEC_sizeW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sS : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT) (Ho Hs Hr L : ℕ)
    (hhk : HooksSizeBounded B0 sS qS hk Ho Hs Hr) {Γ'}
    (es : Expr OO_cka Γ' (esTy (vpTy γvT svT ssvT rsvT) hsT))
    (s : Expr OO_cka Γ' (cGsTy (vpTy γvT svT ssvT rsvT))) (p : Expr OO_cka Γ' .bool)
    (old new : Expr OO_cka Γ' (vpTy γvT svT ssvT rsvT)) (pos : Expr OO_cka Γ' CryptoGames.SM.posTy) :
    cS B0 sS qS (commitEC hk L es s p old new pos) ≤
      6 * (eS B0 es + eS B0 s + eS B0 p + eS B0 old + eS B0 new + eS B0 pos) + Ho + 5 * bits L + 1000 := by
  have hcm := @hhk.commit_le; rdsl_ub! using [hcm]

private theorem transmitEC_sizeW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sS : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka} (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (Ho Hs Hr L qep : ℕ) (mo : Mode) (hhk : HooksSizeBounded B0 sS qS hk Ho Hs Hr) {Γ'}
    (es : Expr OO_cka Γ' (esTy (vpTy γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool (.prod (.base .msg) (.opt (.base .ccoins))))) :
    cS B0 sS qS (transmitEC hk L 3 qep mo.policy es arg) ≤
      6 * (eS B0 es + eS B0 arg) + Ho + Hs + 3 * bits L + 4 * bits qep +
        3 * bits (mo.tL.getD 0) + 5 * bits mo.tStar + 3000 := by
  have hpol_tL : mo.policy.tL = mo.tL := rfl; have hpol_tStar : mo.policy.tStar = mo.tStar := rfl
  rdsl_ub_step! keeping [vSendC, optNatLit]
    using [vSendC_sizeW_le hk Ho Hs Hr hhk, optNatLit_sizeW (O' := OO_cka) (ckaOpS B0)]
  simp only [hpol_tL, hpol_tStar]; (try split_ifs) <;> omega

private theorem challEC_sizeW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sS : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka} (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (Ho Hs Hr L qep : ℕ) (mo : Mode) (hhk : HooksSizeBounded B0 sS qS hk Ho Hs Hr) {Γ'}
    (es : Expr OO_cka Γ' (esTy (vpTy γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool (.prod (.base .msg) (.prod (.base .msg) (.opt (.base .ccoins)))))) :
    cS B0 sS qS (challEC hk L 3 qep (modeCfgEC OO_cka mo) mo.policy es arg) ≤
      6 * (eS B0 es + eS B0 arg) + Ho + Hs + 3 * bits L + 4 * bits qep +
        3 * bits (mo.tL.getD 0) + 6 * bits mo.tStar + 3000 := by
  have hpol_tL : mo.policy.tL = mo.tL := rfl; have hpol_tStar : mo.policy.tStar = mo.tStar := rfl
  rdsl_ub_step! keeping [vSendC, optNatLit, modeCfgEC]
    using [vSendC_sizeW_le hk Ho Hs Hr hhk, optNatLit_sizeW (O' := OO_cka) (ckaOpS B0),
      modeCfgEC_challMsgE_sizeW (O' := OO_cka) (ckaOpS B0) mo,
      modeCfgEC_challOKE_sizeW (O' := OO_cka) (ckaOpS B0) mo]
  simp only [hpol_tL, hpol_tStar]; (try split_ifs) <;> omega

private theorem deliverEC_sizeW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sS : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka} (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (Ho Hs Hr L maxSkip : ℕ) (mo : Mode) (hhk : HooksSizeBounded B0 sS qS hk Ho Hs Hr) {Γ'}
    (es : Expr OO_cka Γ' (esTy (vpTy γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool hdrCtTy)) :
    cS B0 sS qS (deliverEC hk L maxSkip (modeCfgEC OO_cka mo) es arg) ≤
      6 * (eS B0 es + eS B0 arg) + 2 * Ho + Hr + 9 * bits L + 5 * bits maxSkip + 6000 := by
  rdsl_ub! keeping [cInTransitE, vRecvC, commitEC]
    using [cka! cInTransitE_sizeW_le B0 L, vRecvC_sizeW_le hk Ho Hs Hr hhk,
      commitEC_sizeW_le hk Ho Hs Hr L hhk]

private theorem injectEC_sizeW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sS : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka} (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (Ho Hs Hr L qep : ℕ) (mo : Mode) (hhk : HooksSizeBounded B0 sS qS hk Ho Hs Hr) {Γ'}
    (es : Expr OO_cka Γ' (esTy (vpTy γvT svT ssvT rsvT) hsT))
    (arg : Expr OO_cka Γ' (.prod .bool hdrCtTy)) :
    cS B0 sS qS (injectEC hk L 3 qep (modeCfgEC OO_cka mo) es arg) ≤
      6 * (eS B0 es + eS B0 arg) + 2 * Ho + Hr + 8 * bits L + 4 * bits qep + 3 * bits mo.tStar + 6000 := by
  have hqep1 := bits_succ_le qep
  rdsl_ub! keeping [cInTransitE, vRecvC, commitEC, optNatLit, modeCfgEC]
    using [cka! cInTransitE_sizeW_le B0 L, vRecvC_sizeW_le hk Ho Hs Hr hhk,
      commitEC_sizeW_le hk Ho Hs Hr L hhk,
      modeCfgEC_injectFullE_sizeW (O' := OO_cka) (ckaOpS B0) mo,
      optNatLit_sizeW (O' := OO_cka) (ckaOpS B0)]

private theorem corrEC_sizeW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sS : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka} (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (Ho Hs Hr L : ℕ) (mo : Mode) (hhk : HooksSizeBounded B0 sS qS hk Ho Hs Hr) {Γ'}
    (es : Expr OO_cka Γ' (esTy (vpTy γvT svT ssvT rsvT) hsT)) (p : Expr OO_cka Γ' .bool) :
    cS B0 sS qS (corrEC hk L mo.policy es p) ≤
      6 * (eS B0 es + eS B0 p) + Ho + 57 * bits L + 10 * bits (mo.tL.getD 0) + 8 * bits mo.tStar + 11500 := by
  have hpol_tL : mo.policy.tL = mo.tL := rfl; have hpol_tStar : mo.policy.tStar = mo.tStar := rfl
  have hrv := @hhk.reveal_le
  rdsl_ub_step! keeping [corrDoomE, optNatLit]
    using [corrDoomE_sizeW_le (O' := OO_cka) (ckaOpS B0) mo.policy,
      optNatLit_sizeW (O' := OO_cka) (ckaOpS B0), hrv]
  simp only [hpol_tL, hpol_tStar]; (try split_ifs) <;> omega

theorem implEC_sizeW_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sS : I'.smp.Samp → ℕ} {qS : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka} (hk : HooksC OO_cka I' γvT svT ssvT rsvT hsT)
    (Ho Hs Hr L qep maxSkip : ℕ) (mo : Mode) (hhk : HooksSizeBounded B0 sS qS hk Ho Hs Hr) {Γ'}
    (es : Expr OO_cka Γ' (esTy (vpTy γvT svT ssvT rsvT) hsT)) (q : Expr OO_cka Γ' smQTy) :
    cS B0 sS qS (implEC hk L 3 qep maxSkip (modeCfgEC OO_cka mo) mo.policy es q) ≤
      60 * (eS B0 es + eS B0 q) + 7 * Ho + 2 * Hs + 2 * Hr + 80 * bits L + 20 * bits qep +
        10 * bits maxSkip + 20 * bits (mo.tL.getD 0) + 25 * bits mo.tStar + 30000 := by
  rdsl_ub! keeping [transmitEC, challEC, deliverEC, injectEC, corrEC]
    using [transmitEC_sizeW_le hk Ho Hs Hr L qep mo hhk,
      challEC_sizeW_le hk Ho Hs Hr L qep mo hhk,
      deliverEC_sizeW_le hk Ho Hs Hr L maxSkip mo hhk,
      injectEC_sizeW_le hk Ho Hs Hr L qep mo hhk,
      corrEC_sizeW_le hk Ho Hs Hr L mo hhk]

section HooksConcreteSize

variable {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
  {sampI : ProbComp I} {sampK : ProbComp K}

local syntax:max "ckas!" term:arg : term
local macro_rules
  | `(ckas! $f) => `($f (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
      (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
      (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver) (fsSend := fsSend)
      (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI) (eqM := eqM) (eqE := eqE)
      (lam := lam) (defaultE := defaultE) (sampKR := sampKR) (sampKC := sampKC)
      (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK))

theorem hooksCKAC_sizeBounded (B0 B : ℕ) (mo : Mode) :
    HooksSizeBounded B0 ckaSampS ckaQueryS (ckas! CryptoGames.SM.Construction.hooksCKAC B 1 mo)
      (5 * bits mo.tH + 5 * bits mo.tStar + 5000) 2000 (3 * bits B0 + 2 * bits B + 2000) where
  startSend_le _ _ _ _ _ _ _ := by dsimp only [CryptoGames.SM.Construction.hooksCKAC]; have := bits_succ_le mo.tH; rdsl_ub!
  startRecv_le _ _ _ _ _ _ _ := by dsimp only [CryptoGames.SM.Construction.hooksCKAC]; rdsl_ub!
  fsSend_le _ _ _ _ _ _ _ _ := by dsimp only [CryptoGames.SM.Construction.hooksCKAC]; rdsl_ub!
  fsRecv_le _ _ _ _ _ _ _ _ := by dsimp only [CryptoGames.SM.Construction.hooksCKAC]; rdsl_ub!
  commit_le _ _ _ _ _ := by dsimp only [CryptoGames.SM.Construction.hooksCKAC]; have := bits_succ_le mo.tH; rdsl_ub!
  reveal_le _ _ _ _ := by dsimp only [CryptoGames.SM.Construction.hooksCKAC]; rdsl_ub!

theorem hooksPRNGC_sizeBounded (B0 B : ℕ) (mo : Mode) :
    HooksSizeBounded B0 ckaSampS ckaQueryS (ckas! CryptoGames.SM.Construction.hooksPRNGC B mo)
      (5 * bits mo.tH + 5 * bits mo.tStar + 3000) 2000 (3 * bits B0 + 2 * bits B + 2000) where
  startSend_le _ _ _ _ _ _ _ := by dsimp only [CryptoGames.SM.Construction.hooksPRNGC]; rdsl_ub!
  startRecv_le _ _ _ _ _ _ _ := by dsimp only [CryptoGames.SM.Construction.hooksPRNGC]; rdsl_ub!
  fsSend_le _ _ _ _ _ _ _ _ := by dsimp only [CryptoGames.SM.Construction.hooksPRNGC]; rdsl_ub!
  fsRecv_le _ _ _ _ _ _ _ _ := by dsimp only [CryptoGames.SM.Construction.hooksPRNGC]; rdsl_ub!
  commit_le _ _ _ _ _ := by dsimp only [CryptoGames.SM.Construction.hooksPRNGC]; rdsl_ub!
  reveal_le _ _ _ _ := by dsimp only [CryptoGames.SM.Construction.hooksPRNGC]; rdsl_ub!

theorem initCKAEStateC_sizeW_le (B0 : ℕ) (mo : Mode) {Γ'} (bE : Expr OO_cka Γ' .bool) :
    cS B0 ckaSampS ckaQueryS (ckas! CryptoGames.SM.Construction.initCKAEStateC mo bE) ≤
      eS B0 bE + 8000 := by rdsl_ub!

theorem initPRNGEStateC_sizeW_le (B0 : ℕ) (mo : Mode) {Γ'} (bE : Expr OO_cka Γ' .bool) :
    cS B0 ckaSampS ckaQueryS (ckas! CryptoGames.SM.Construction.initPRNGEStateC mo bE) ≤
      eS B0 bE + 5 * bits mo.tH + 5 * bits mo.tStar + 5200 := by rdsl_ub!

theorem hooksFSC_sizeBounded (B0 L B : ℕ) (mo : Mode) (j : ℕ) :
    HooksSizeBounded B0 ckaSampS ckaQueryS (ckas! CryptoGames.SM.Construction.hooksFSC L B 1 mo j)
      (40 * bits L + 20 * bits j + 6 * bits mo.tStar + 6 * bits mo.tH + 14000) 2000
      (6 * bits B0 + 4 * bits B + 4 * bits L + 5000) where
  startSend_le _ _ _ _ _ _ _ := by dsimp only [CryptoGames.SM.Construction.hooksFSC]; rdsl_ub!
  startRecv_le _ _ _ _ _ _ _ := by dsimp only [CryptoGames.SM.Construction.hooksFSC]; rdsl_ub!
  fsSend_le _ _ _ _ _ _ _ _ := by dsimp only [CryptoGames.SM.Construction.hooksFSC]; rdsl_ub!
  fsRecv_le _ _ _ _ _ _ _ _ := by dsimp only [CryptoGames.SM.Construction.hooksFSC]; rdsl_ub!
  commit_le _ _ _ _ _ := by dsimp only [CryptoGames.SM.Construction.hooksFSC]; rdsl_ub!
  reveal_le _ _ _ _ := by dsimp only [CryptoGames.SM.Construction.hooksFSC]; rdsl_ub!

theorem initFSEStateC_sizeW_le (B0 L : ℕ) (mo : Mode) (j : ℕ) {Γ'} (bE : Expr OO_cka Γ' .bool) :
    cS B0 ckaSampS ckaQueryS (ckas! CryptoGames.SM.Construction.initFSEStateC L mo j bE) ≤
      eS B0 bE + 22 * bits L + 10 * bits j + 4 * bits mo.tStar + 4 * bits mo.tH + 12000 := by
  rdsl_ub!

end HooksConcreteSize

end EngineSizeHelpers

end Computational.Proofs.SessionCostedFig8.ProgSizeBounds
