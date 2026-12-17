/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Computational.Proofs.ReductionDsl.Fig8SourceCosts
import Computational.Proofs.GameHop.ReductionDsl.CostUB
import Computational.Proofs.Tactics.RdslBoundTactic
public import Computational.Proofs.CryptoGames.SM.Engine -- proof-setup: allow-public-import
public import Computational.Proofs.CryptoGames.SM.Reductions -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.PureAuxMacroLift -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.Engine -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.RedCKA -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.RedFS -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.RedPRNG -- proof-setup: allow-public-import
public import Computational.Proofs.ReductionDsl.SM.Theorem1 -- proof-setup: allow-public-import
public import Computational.Proofs.SpecLemmas.Reductions.ReductionDsl.Core -- proof-setup: allow-public-import

/-!
# Excess cost bounds and atomic step budget for Figure 8 reductions

Bounds `compExcessOf` via branch-free `compExcessUB` under the concrete macro weight schedules
`smOpC` and `ckaOpC`, and fits `fig8AtomicStepBound` inside `ratchetCostBudget q qep`.
-/

public section

set_option autoImplicit false

open OracleComp OracleSpec CryptoGames CryptoGames.LibsignalSM Ratchet LibsignalInst
  LibsignalSession HMAC HKDF CBC LibsignalAead SM SM.Construction SM.Engine
  CKA AEADScheme MACScheme WireAEAD FSAEAD ReductionDsl
open CryptoVerification.LibsignalSession (ratchetCostBudget)
open Computational.Proofs.GameHop.ReductionDsl.CostUB
open Computational.Proofs.ReductionDsl.PureAuxMacroLift
open Computational.Proofs.ReductionDsl.Fig8SourceCosts

namespace Computational.Proofs.ReductionDsl.Fig8ExcessCosts

/-! ## Sum-replaced excess combinators -/

section ExcessUB

@[expose] def exprExcessUB {S : Sig} {O : Ops S} (opEx : O.Op → ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → Expr O Γ t → ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => 0
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .cons a b | _, _, .take a b | _, _, .appendL _ a b
  | _, _, .letE a b | _, _, .tget a b => exprExcessUB opEx a + exprExcessUB opEx b
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .len a
  | _, _, .tconst a => exprExcessUB opEx a
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
    exprExcessUB opEx c + exprExcessUB opEx a + exprExcessUB opEx b
  | _, _, .op o a => exprExcessUB opEx a + opEx o
  | _, _, .findB K l p | _, _, .anyB K l p | _, _, .mapB K l p =>
    exprExcessUB opEx l + K * exprExcessUB opEx p
  | _, _, .foldrB K l z f =>
    exprExcessUB opEx l + exprExcessUB opEx z + K * exprExcessUB opEx f

@[expose] def compExcessUB {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (opEx : O.Op → ℕ) (sEx : I.smp.Samp → ℕ) (qEx : I.Tag → ℕ) :
    {Γ : List (Ty S)} → {t : Ty S} → Comp O I Γ t → ℕ
  | _, _, .ret e => exprExcessUB opEx e
  | _, _, .bind c k => compExcessUB opEx sEx qEx c + compExcessUB opEx sEx qEx k
  | _, _, .ite b c d | _, _, .caseOpt b c d | _, _, .caseSum b c d =>
    exprExcessUB opEx b + compExcessUB opEx sEx qEx c + compExcessUB opEx sEx qEx d
  | _, _, .sample s e => exprExcessUB opEx e + sEx s
  | _, _, .query g e => exprExcessUB opEx e + qEx g
  | _, _, .iter n e body => exprExcessUB opEx e + n * compExcessUB opEx sEx qEx body
  | _, _, .findM K l p | _, _, .anyM K l p | _, _, .mapM K l p =>
    exprExcessUB opEx l + K * compExcessUB opEx sEx qEx p
  | _, _, .consumeFirstM K l p fmk =>
    exprExcessUB opEx l + K * (compExcessUB opEx sEx qEx p + exprExcessUB opEx fmk)
  | _, _, .foldM K l z f =>
    exprExcessUB opEx l + exprExcessUB opEx z + K * compExcessUB opEx sEx qEx f

private theorem exprExcessOf_le_UB {S : Sig} {O : Ops S} (opEx : O.Op → ℕ)
    {Γ : List (Ty S)} {t : Ty S} (e : Expr O Γ t) :
    exprExcessOf opEx e ≤ exprExcessUB opEx e := by
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil => rfl
  | findB K _ _ ihl ihp | anyB K _ _ ihl ihp | mapB K _ _ ihl ihp =>
    have := Nat.mul_le_mul_left K ihp; simp only [exprExcessOf, exprExcessUB]; omega
  | foldrB K _ _ _ ihl ihz ihf =>
    have := Nat.mul_le_mul_left K ihf; simp only [exprExcessOf, exprExcessUB]; omega
  | _ => simp only [exprExcessOf, exprExcessUB]; omega

private theorem compExcessOf_le_UB {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι}
    {I : Iface S T} (opEx : O.Op → ℕ) (sEx : I.smp.Samp → ℕ) (qEx : I.Tag → ℕ)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    compExcessOf opEx sEx qEx c ≤ compExcessUB opEx sEx qEx c := by
  induction c with
  | ret e => exact exprExcessOf_le_UB opEx e
  | bind _ _ ihc ihk => simp only [compExcessOf, compExcessUB]; omega
  | ite b _ _ ihc ihd | caseOpt b _ _ ihc ihd | caseSum b _ _ ihc ihd =>
    have := exprExcessOf_le_UB opEx b; simp only [compExcessOf, compExcessUB]; omega
  | sample _ e | query _ e =>
    have := exprExcessOf_le_UB opEx e; simp only [compExcessOf, compExcessUB]; omega
  | iter n e _ ihb | findM n e _ ihb | anyM n e _ ihb | mapM n e _ ihb =>
    have := exprExcessOf_le_UB opEx e; have := Nat.mul_le_mul_left n ihb
    simp only [compExcessOf, compExcessUB]; omega
  | consumeFirstM K l _ fmk ihp =>
    have := exprExcessOf_le_UB opEx l; have := exprExcessOf_le_UB opEx fmk
    have := Nat.mul_le_mul_left K (Nat.add_le_add ihp ‹_›)
    simp only [compExcessOf, compExcessUB]; omega
  | foldM K l z _ ihf =>
    have := exprExcessOf_le_UB opEx l; have := exprExcessOf_le_UB opEx z
    have := Nat.mul_le_mul_left K ihf; simp only [compExcessOf, compExcessUB]; omega

theorem compCostW_le_cost_add_excessUB {S : Sig} {O : Ops S}
    {ι : Type} {T : OracleSpec ι} {I : Iface S T}
    (opC : O.Op → ℕ) (sC : I.smp.Samp → ℕ) (qC : I.Tag → ℕ)
    {Γ : List (Ty S)} {t : Ty S} (c : Comp O I Γ t) :
    compCostW opC sC qC c ≤ c.cost + compExcessUB opC sC qC c :=
  (compCostW_le_cost_add_excess opC opC sC sC qC qC
    (fun _ => Nat.le_add_left _ _) (fun _ => Nat.le_add_left _ _)
    (fun _ => Nat.le_add_left _ _) c).trans
    (Nat.add_le_add_left (compExcessOf_le_UB opC sC qC c) c.cost)

end ExcessUB

section ExcessSimps

variable {S : Sig} {O : Ops S} {ι : Type} {T : OracleSpec ι} {I : Iface S T}
  (opEx : O.Op → ℕ) (sEx : I.smp.Samp → ℕ) (qEx : I.Tag → ℕ)

local notation "eUB" => exprExcessUB opEx
local notation "cUB" => compExcessUB opEx sEx qEx

@[simp] theorem exprExcessUB_var {Γ t} (v : Var Γ t) : eUB (Expr.var (O := O) v) = 0 := rfl
@[simp] theorem exprExcessUB_v0 {Γ t} : eUB (Expr.v0 (O := O) (Γ := Γ) (t := t)) = 0 := rfl
@[simp] theorem exprExcessUB_v1 {Γ t a} :
    eUB (Expr.v1 (O := O) (Γ := Γ) (t := t) (a := a)) = 0 := rfl
@[simp] theorem exprExcessUB_v2 {Γ t a b} :
    eUB (Expr.v2 (O := O) (Γ := Γ) (t := t) (a := a) (b := b)) = 0 := rfl
@[simp] theorem exprExcessUB_v3 {Γ t a b c} :
    eUB (Expr.v3 (O := O) (Γ := Γ) (t := t) (a := a) (b := b) (c := c)) = 0 := rfl
@[simp] theorem exprExcessUB_v4 {Γ t a b c d} :
    eUB (Expr.v4 (O := O) (Γ := Γ) (t := t) (a := a) (b := b) (c := c) (d := d)) = 0 := rfl
@[simp] theorem exprExcessUB_v5 {Γ t a b c d e} :
    eUB (Expr.v5 (O := O) (Γ := Γ) (t := t) (a := a) (b := b) (c := c) (d := d) (e := e)) = 0 := rfl
@[simp] theorem exprExcessUB_v6 {Γ t a b c d e f} :
    eUB (Expr.v6 (O := O) (Γ := Γ) (t := t) (a := a) (b := b) (c := c) (d := d) (e := e)
      (f := f)) = 0 := rfl
@[simp] theorem exprExcessUB_v7 {Γ t a b c d e f g} :
    eUB (Expr.v7 (O := O) (Γ := Γ) (t := t) (a := a) (b := b) (c := c) (d := d) (e := e)
      (f := f) (g := g)) = 0 := rfl
@[simp] theorem exprExcessUB_unit {Γ} : eUB (Expr.unit (O := O) (Γ := Γ)) = 0 := rfl
@[simp] theorem exprExcessUB_bool {Γ} (b : Bool) : eUB (Expr.bool (O := O) (Γ := Γ) b) = 0 := rfl
@[simp] theorem exprExcessUB_nat {Γ} (n : ℕ) : eUB (Expr.nat (O := O) (Γ := Γ) n) = 0 := rfl
@[simp] theorem exprExcessUB_none {Γ t} : eUB (Expr.none (O := O) (Γ := Γ) (t := t)) = 0 := rfl
@[simp] theorem exprExcessUB_nil {Γ t} : eUB (Expr.nil (O := O) (Γ := Γ) (t := t)) = 0 := rfl
@[simp] theorem exprExcessUB_add {Γ} (a b : Expr O Γ .nat) : eUB (.add a b) = eUB a + eUB b := rfl
@[simp] theorem exprExcessUB_sub {Γ} (a b : Expr O Γ .nat) : eUB (.sub a b) = eUB a + eUB b := rfl
@[simp] theorem exprExcessUB_mulK {Γ} (k : ℕ) (a : Expr O Γ .nat) : eUB (.mulK k a) = eUB a := rfl
@[simp] theorem exprExcessUB_divK {Γ} (k : ℕ) (a : Expr O Γ .nat) : eUB (.divK k a) = eUB a := rfl
@[simp] theorem exprExcessUB_modK {Γ} (k : ℕ) (a : Expr O Γ .nat) : eUB (.modK k a) = eUB a := rfl
@[simp] theorem exprExcessUB_lt {Γ} (a b : Expr O Γ .nat) : eUB (.lt a b) = eUB a + eUB b := rfl
@[simp] theorem exprExcessUB_eqN {Γ} (a b : Expr O Γ .nat) : eUB (.eqN a b) = eUB a + eUB b := rfl
@[simp] theorem exprExcessUB_not {Γ} (a : Expr O Γ .bool) : eUB (.not a) = eUB a := rfl
@[simp] theorem exprExcessUB_and {Γ} (a b : Expr O Γ .bool) : eUB (.and a b) = eUB a + eUB b := rfl
@[simp] theorem exprExcessUB_ite {Γ t} (c : Expr O Γ .bool) (a b : Expr O Γ t) :
    eUB (.ite c a b) = eUB c + eUB a + eUB b := rfl
@[simp] theorem exprExcessUB_pair {Γ t u} (a : Expr O Γ t) (b : Expr O Γ u) :
    eUB (.pair a b) = eUB a + eUB b := rfl
@[simp] theorem exprExcessUB_fst {Γ t u} (a : Expr O Γ (.prod t u)) : eUB (.fst a) = eUB a := rfl
@[simp] theorem exprExcessUB_snd {Γ t u} (a : Expr O Γ (.prod t u)) : eUB (.snd a) = eUB a := rfl
@[simp] theorem exprExcessUB_inl {Γ t u} (a : Expr O Γ t) : eUB (Expr.inl (u := u) a) = eUB a := rfl
@[simp] theorem exprExcessUB_inr {Γ t u} (a : Expr O Γ u) : eUB (Expr.inr (t := t) a) = eUB a := rfl
@[simp] theorem exprExcessUB_some {Γ t} (a : Expr O Γ t) : eUB (.some a) = eUB a := rfl
@[simp] theorem exprExcessUB_caseOpt {Γ t u} (e : Expr O Γ (.opt t)) (n : Expr O Γ u)
    (s : Expr O (t :: Γ) u) : eUB (.caseOpt e n s) = eUB e + eUB n + eUB s := rfl
@[simp] theorem exprExcessUB_caseSum {Γ t u v} (e : Expr O Γ (.sum t u))
    (l : Expr O (t :: Γ) v) (r : Expr O (u :: Γ) v) :
    eUB (.caseSum e l r) = eUB e + eUB l + eUB r := rfl
@[simp] theorem exprExcessUB_letE {Γ t u} (e : Expr O Γ t) (b : Expr O (t :: Γ) u) :
    eUB (.letE e b) = eUB e + eUB b := rfl
@[simp] theorem exprExcessUB_op {Γ} (o : O.Op) (a : Expr O Γ (O.dom o)) :
    eUB (.op o a) = eUB a + opEx o := rfl
@[simp] theorem exprExcessUB_cons {Γ t} (x : Expr O Γ t) (l : Expr O Γ (.list t)) :
    eUB (.cons x l) = eUB x + eUB l := rfl
@[simp] theorem exprExcessUB_len {Γ t} (l : Expr O Γ (.list t)) : eUB (.len l) = eUB l := rfl
@[simp] theorem exprExcessUB_take {Γ t} (n : Expr O Γ .nat) (l : Expr O Γ (.list t)) :
    eUB (.take n l) = eUB n + eUB l := rfl
@[simp] theorem exprExcessUB_appendL {Γ t} (K : ℕ) (a b : Expr O Γ (.list t)) :
    eUB (.appendL K a b) = eUB a + eUB b := rfl
@[simp] theorem exprExcessUB_findB {Γ t} (K : ℕ) (l : Expr O Γ (.list t))
    (p : Expr O (t :: Γ) .bool) : eUB (.findB K l p) = eUB l + K * eUB p := rfl
@[simp] theorem exprExcessUB_anyB {Γ t} (K : ℕ) (l : Expr O Γ (.list t))
    (p : Expr O (t :: Γ) .bool) : eUB (.anyB K l p) = eUB l + K * eUB p := rfl
@[simp] theorem exprExcessUB_mapB {Γ t u} (K : ℕ) (l : Expr O Γ (.list t))
    (f : Expr O (t :: Γ) u) : eUB (.mapB K l f) = eUB l + K * eUB f := rfl
@[simp] theorem exprExcessUB_foldrB {Γ t u} (K : ℕ) (l : Expr O Γ (.list t)) (z : Expr O Γ u)
    (f : Expr O (t :: u :: Γ) u) : eUB (.foldrB K l z f) = eUB l + eUB z + K * eUB f := rfl
@[simp] theorem exprExcessUB_tconst {Γ t} (a : Expr O Γ t) : eUB (.tconst a) = eUB a := rfl
@[simp] theorem exprExcessUB_tget {Γ t} (m : Expr O Γ (.tbl t)) (i : Expr O Γ .nat) :
    eUB (.tget m i) = eUB m + eUB i := rfl
@[simp] theorem exprExcessUB_tset {Γ t} (m : Expr O Γ (.tbl t)) (i : Expr O Γ .nat)
    (a : Expr O Γ t) : eUB (.tset m i a) = eUB m + eUB i + eUB a := rfl

@[simp] theorem compExcessUB_ret {Γ t} (e : Expr O Γ t) : cUB (Comp.ret (I := I) e) = eUB e := rfl
@[simp] theorem compExcessUB_bind {Γ t u} (c : Comp O I Γ t) (k : Comp O I (t :: Γ) u) :
    cUB (.bind c k) = cUB c + cUB k := rfl
@[simp] theorem compExcessUB_ite {Γ t} (b : Expr O Γ .bool) (c d : Comp O I Γ t) :
    cUB (.ite b c d) = eUB b + cUB c + cUB d := rfl
@[simp] theorem compExcessUB_caseOpt {Γ t u} (b : Expr O Γ (.opt t)) (c : Comp O I Γ u)
    (d : Comp O I (t :: Γ) u) : cUB (.caseOpt b c d) = eUB b + cUB c + cUB d := rfl
@[simp] theorem compExcessUB_caseSum {Γ t u v} (b : Expr O Γ (.sum t u))
    (c : Comp O I (t :: Γ) v) (d : Comp O I (u :: Γ) v) :
    cUB (.caseSum b c d) = eUB b + cUB c + cUB d := rfl
@[simp] theorem compExcessUB_sample {Γ} (s : I.smp.Samp) (e : Expr O Γ (I.smp.sDom s)) :
    cUB (.sample s e) = eUB e + sEx s := rfl
@[simp] theorem compExcessUB_query {Γ} (g : I.Tag) (e : Expr O Γ (I.dom g)) :
    cUB (.query g e) = eUB e + qEx g := rfl

end ExcessSimps

/-! ## Macro weight schedules and excess bounds -/

set_option linter.unusedSimpArgs false
set_option maxRecDepth 200000

@[expose] def smOpC : SM.SMOp → ℕ
  | .eqMsg | .blank => 32000
  | .eqCt => 200
  | _ => 10

@[expose] def smSampC {α : Type} : α → ℕ := fun _ => 200
@[expose] def smQueryC {α : Type} : α → ℕ := fun _ => 100000

section Thm1ExcessHelpers

variable {Key St St₂ Msg Coins RCoins C : Type}
  {init : Party → Key → Option St} {send : St → Msg → Coins → Option (St × C)}
  {receive : St → C → RCoins → Option (St × ℕ × ℕ × Msg)}
  {eqMsg : Msg → Msg → Bool} {eqCt : C → C → Bool} {blank : Msg → Msg}
  {injOK : C → Bool} {stOK : Party → St → Bool} {φ : St → Option St₂} {stSort : SM.SMSort}
  {sampKey : ProbComp (Option Key)} {sampCoins : ProbComp (Option Coins)}
  {sampRCoins : ProbComp (Option RCoins)}

set_option hygiene false in
local macro "smApp(" f:ident ")" : term =>
  `($f (init := init) (send := send) (receive := receive) (eqMsg := eqMsg) (eqCt := eqCt)
    (blank := blank) (injOK := injOK) (stOK := stOK) (φ := φ) (stSort := stSort)
    (sampKey := sampKey) (sampCoins := sampCoins) (sampRCoins := sampRCoins))

lemma thm1_simInitC_excessUB_le :
    compExcessUB smOpC smSampC smQueryC smApp(SM.simInitC) ≤ 500 := by
  simp [SM.simInitC, SM.mMk, smSampC]

lemma thm1_simInitC_cost_le : (smApp(SM.simInitC)).cost ≤ 200 := by
  have hb0 : ReductionDsl.bits 0 = 1 := rfl
  refine (compCost_le_costUB _).trans ?_
  simp only [SM.simInitC, SM.mMk, SM.smIface, SM.smSamplers, ReductionDsl.Expr.v0, hb0, dsl_cost,
    compCostUB, exprCostUB, Nat.reduceAdd]
  omega

lemma thm1_simHandleC_excessUB_le (K qep : ℕ) (realEpoch : Option ℕ) :
    compExcessUB smOpC smSampC smQueryC (smApp(SM.simHandleC) K 3 qep realEpoch) ≤
      200 * K + 800000 := by
  cases realEpoch <;> (
    dsimp only [SM.simHandleC, SM.simChallC]
    rdsl_ub_step!
    simp only [compExcessUB_ite, compExcessUB_query, exprExcessUB_pair, exprExcessUB_ite,
      exprExcessUB_eqN, exprExcessUB_lt, exprExcessUB_op, exprExcessUB_nat, exprExcessUB_letE,
      exprExcessUB_fst, exprExcessUB_snd, exprExcessUB_v0, exprExcessUB_v1, SM.pGet, SM.mEpoch,
      SM.mB, smOpC, smQueryC]; omega)

end Thm1ExcessHelpers

@[expose] def ckaOpC (B0 : ℕ) : CKA.CKAOp → ℕ
  | .ckaInitA => 20
  | .ckaInitB | .fsInitSender | .fsInitReceiver | .eqT | .eqI | .lamI => 10
  | .ckaSend | .defaultE => 60
  | .ckaReceive => 35
  | .prngInit => 5
  | .prngUp => 30
  | .fsSend => 380000
  | .fsReceive B' => 20 * B0 + 3 * ReductionDsl.bits B' + 2710000
  | .eqM => 32000
  | .eqE => 140

@[expose] def ckaSampC {α : Type} : α → ℕ := fun _ => 200
@[expose] def ckaQueryC {α : Type} : α → ℕ := fun _ => 200
@[expose] def prngQueryC {α : Type} : α → ℕ := fun _ => 200
@[expose] def fsQueryC {α : Type} : α → ℕ := fun _ => 100000

section EngineExcessHelpers

variable {KC Γ CCoins T I KR RSt K SS RS M E : Type}
  {ckaInitA : KC → Γ} {ckaInitB : KC → Γ} {ckaSend : Γ → CCoins → Γ × T × I}
  {ckaReceive : Γ → T → Γ × I} {prngInit : KR → RSt} {prngUp : RSt → I → RSt × K}
  {fsInitSender : K → SS} {fsInitReceiver : K → RS} {fsSend : SS → Header T → M → SS × E}
  {fsReceive : RS → Header T → E → Option (RS × ℕ × M)}
  {eqT : T → T → Bool} {eqI : I → I → Bool} {eqM : M → M → Bool} {eqE : E → E → Bool}
  {lam : I} {defaultE : E}

local notation "S_cka" => CKA.ckaSig KC Γ CCoins T I KR RSt K SS RS M E
local notation "OO_cka" =>
  CKA.ckaOps ckaInitA ckaInitB ckaSend ckaReceive prngInit prngUp
    fsInitSender fsInitReceiver fsSend fsReceive eqT eqI eqM eqE lam defaultE
local notation "vpT'" γvT:arg svT:arg ssvT:arg rsvT:arg =>
  @SM.Engine.vpTblTy KC Γ CCoins T I KR RSt K SS RS M E γvT svT ssvT rsvT
local notation "hdrT'" => CKA.ckaHdrTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "hdrCtT'" => CKA.ckaHdrCtTy KC Γ CCoins T I KR RSt K SS RS M E
local notation "smQT'" => CKA.ckaSMQ KC Γ CCoins T I KR RSt K SS RS M E

set_option hygiene false in
local macro "ckaApp(" f:ident ")" : term =>
  `($f (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
    (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
    (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
    (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE))

set_option hygiene false in
local macro "ckaAppV(" f:ident "," v:term ")" : term =>
  `($f (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
    (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
    (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
    (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE) (vpT := $v))

lemma optNatLit_excessUB {S' : Sig} {O' : Ops S'} (opEx : O'.Op → ℕ) {Γ'} (o : Option ℕ) :
    exprExcessUB opEx (SM.Engine.optNatLit (O' := O') (Γ' := Γ') o) = 0 := by
  cases o <;> rfl

lemma modeCfgEC_challOKE_excessUB {O' : Ops S_cka} (opEx : O'.Op → ℕ)
    (mo : SM.Construction.Mode) {Γ'} (e : Expr O' Γ' .nat) :
    exprExcessUB opEx ((SM.Engine.modeCfgEC O' mo).challOKE e) ≤ exprExcessUB opEx e := by
  cases h : mo.auth <;> simp [SM.Engine.modeCfgEC, h]

lemma modeCfgEC_injectFullE_excessUB {O' : Ops S_cka} (opEx : O'.Op → ℕ)
    (mo : SM.Construction.Mode) {Γ'} (e : Expr O' Γ' .nat) :
    exprExcessUB opEx ((SM.Engine.modeCfgEC O' mo).injectFullE e) ≤ exprExcessUB opEx e := by
  cases h : mo.auth <;> simp [SM.Engine.modeCfgEC, h]

lemma modeCfgEC_challMsgE_excessUB {O' : Ops S_cka} (opEx : O'.Op → ℕ)
    (mo : SM.Construction.Mode) {Γ'} (ep : Expr O' Γ' .nat) (b : Expr O' Γ' .bool)
    (m0 m1 : Expr O' Γ' (.base .msg)) :
    exprExcessUB opEx ((SM.Engine.modeCfgEC O' mo).challMsgE ep b m0 m1) =
      exprExcessUB opEx b + exprExcessUB opEx m1 + exprExcessUB opEx m0 := rfl

lemma corrDoomE_excessUB {O' : Ops S_cka} (opEx : O'.Op → ℕ) {vpT : Ty S_cka}
    (π : SM.Engine.Policy) {Γ'} (g : Expr O' Γ' (SM.Engine.cGsTy vpT)) (p : Expr O' Γ' .bool) :
    exprExcessUB opEx (SM.Engine.corrDoomE π g p) ≤ exprExcessUB opEx g + exprExcessUB opEx p := by
  cases h : π.auth <;>
    simp [SM.Engine.corrDoomE, h, SM.boolEq, SM.ltOptE, SM.leN, SM.maxN, SM.pGet,
      SM.Engine.cGsEpoch, optNatLit_excessUB]

@[simp] lemma rangeListC_excessUB {S' : Sig} {O' : Ops S'} {ι : Type} {spec : OracleSpec ι}
    {I' : Iface S' spec} (opEx : O'.Op → ℕ) (sEx : I'.smp.Samp → ℕ) (qEx : I'.Tag → ℕ)
    (L : ℕ) {Γ' : List (Ty S')} :
    compExcessUB opEx sEx qEx (SM.Construction.rangeListC (O' := O') (I' := I') L (Γ' := Γ')) = 0 := by
  simp [SM.Construction.rangeListC, compExcessUB, exprExcessUB]

lemma unliftVRE_excessUB (opEx : (OO_cka).Op → ℕ) (L : ℕ) {Γ'}
    (vRE : Expr OO_cka Γ' (.tbl (.opt (.opt (.base .rs)))))
    (rsExtE : Expr OO_cka Γ' (.opt (.base .rs))) (rngE : Expr OO_cka Γ' (.list .nat)) :
    exprExcessUB opEx (ckaApp(SM.Construction.unliftVRE) L vRE rsExtE rngE) ≤
      exprExcessUB opEx vRE + exprExcessUB opEx rsExtE + exprExcessUB opEx rngE := by
  simp [SM.Construction.unliftVRE, SM.Construction.unliftEntryE]

structure HooksExcessBounded {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} (B0 : ℕ) (sC : I'.smp.Samp → ℕ) (qC : I'.Tag → ℕ)
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT) (Ho Hs Hr : ℕ) : Prop where
  startSend_le : ∀ {Γ'} (h : Expr OO_cka Γ' hsT)
      (ctx : Expr OO_cka Γ' (SM.Engine.cGsTy (vpT' γvT svT ssvT rsvT)))
      (p : Expr OO_cka Γ' .bool) (t : Expr OO_cka Γ' .nat)
      (γv : Expr OO_cka Γ' γvT) (σ : Expr OO_cka Γ' svT)
      (r : Expr OO_cka Γ' (.opt (.base .ccoins))),
      compExcessUB (ckaOpC B0) sC qC (hk.startSend h ctx p t γv σ r) ≤
        4 * (exprExcessUB (ckaOpC B0) h + exprExcessUB (ckaOpC B0) ctx +
          exprExcessUB (ckaOpC B0) p + exprExcessUB (ckaOpC B0) t + exprExcessUB (ckaOpC B0) γv +
          exprExcessUB (ckaOpC B0) σ + exprExcessUB (ckaOpC B0) r) + Ho
  startRecv_le : ∀ {Γ'} (h : Expr OO_cka Γ' hsT)
      (ctx : Expr OO_cka Γ' (SM.Engine.cGsTy (vpT' γvT svT ssvT rsvT)))
      (p : Expr OO_cka Γ' .bool) (t : Expr OO_cka Γ' .nat)
      (γv : Expr OO_cka Γ' γvT) (σ : Expr OO_cka Γ' svT) (tn : Expr OO_cka Γ' (.base .t)),
      compExcessUB (ckaOpC B0) sC qC (hk.startRecv h ctx p t γv σ tn) ≤
        4 * (exprExcessUB (ckaOpC B0) h + exprExcessUB (ckaOpC B0) ctx +
          exprExcessUB (ckaOpC B0) p + exprExcessUB (ckaOpC B0) t + exprExcessUB (ckaOpC B0) γv +
          exprExcessUB (ckaOpC B0) σ + exprExcessUB (ckaOpC B0) tn) + Ho
  fsSend_le : ∀ {Γ'} (h : Expr OO_cka Γ' hsT)
      (ctx : Expr OO_cka Γ' (SM.Engine.cGsTy (vpT' γvT svT ssvT rsvT)))
      (p : Expr OO_cka Γ' .bool) (t : Expr OO_cka Γ' .nat) (ss : Expr OO_cka Γ' ssvT)
      (hdr : Expr OO_cka Γ' hdrT') (m : Expr OO_cka Γ' (.base .msg))
      (pair : Expr OO_cka Γ' (.opt (.prod (.base .msg) (.base .msg)))),
      compExcessUB (ckaOpC B0) sC qC (hk.fsSend h ctx p t ss hdr m pair) ≤
        4 * (exprExcessUB (ckaOpC B0) h + exprExcessUB (ckaOpC B0) ctx +
          exprExcessUB (ckaOpC B0) p + exprExcessUB (ckaOpC B0) t + exprExcessUB (ckaOpC B0) ss +
          exprExcessUB (ckaOpC B0) hdr + exprExcessUB (ckaOpC B0) m +
          exprExcessUB (ckaOpC B0) pair) + Hs
  fsRecv_le : ∀ {Γ'} (h : Expr OO_cka Γ' hsT)
      (ctx : Expr OO_cka Γ' (SM.Engine.cGsTy (vpT' γvT svT ssvT rsvT)))
      (p : Expr OO_cka Γ' .bool) (t : Expr OO_cka Γ' .nat) (rs : Expr OO_cka Γ' rsvT)
      (hdr : Expr OO_cka Γ' hdrT') (e : Expr OO_cka Γ' (.base .ct))
      (rec_ : Expr OO_cka Γ' (.opt SM.Engine.cRecTy)),
      compExcessUB (ckaOpC B0) sC qC (hk.fsRecv h ctx p t rs hdr e rec_) ≤
        4 * (exprExcessUB (ckaOpC B0) h + exprExcessUB (ckaOpC B0) ctx +
          exprExcessUB (ckaOpC B0) p + exprExcessUB (ckaOpC B0) t + exprExcessUB (ckaOpC B0) rs +
          exprExcessUB (ckaOpC B0) hdr + exprExcessUB (ckaOpC B0) e +
          exprExcessUB (ckaOpC B0) rec_) + Hr
  commit_le : ∀ {Γ'} (h : Expr OO_cka Γ' hsT)
      (ctx : Expr OO_cka Γ' (SM.Engine.cGsTy (vpT' γvT svT ssvT rsvT)))
      (p : Expr OO_cka Γ' .bool) (old new : Expr OO_cka Γ' (vpT' γvT svT ssvT rsvT)),
      compExcessUB (ckaOpC B0) sC qC (hk.commit h ctx p old new) ≤
        4 * (exprExcessUB (ckaOpC B0) h + exprExcessUB (ckaOpC B0) ctx +
          exprExcessUB (ckaOpC B0) p + exprExcessUB (ckaOpC B0) old +
          exprExcessUB (ckaOpC B0) new) + Ho
  reveal_le : ∀ {Γ'} (h : Expr OO_cka Γ' hsT)
      (ctx : Expr OO_cka Γ' (SM.Engine.cGsTy (vpT' γvT svT ssvT rsvT)))
      (p : Expr OO_cka Γ' .bool) (vp : Expr OO_cka Γ' (vpT' γvT svT ssvT rsvT)),
      compExcessUB (ckaOpC B0) sC qC (hk.reveal h ctx p vp) ≤
        4 * (exprExcessUB (ckaOpC B0) h + exprExcessUB (ckaOpC B0) ctx +
          exprExcessUB (ckaOpC B0) p + exprExcessUB (ckaOpC B0) vp) + Ho

lemma HooksExcessBounded.mono {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    {hk : SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT} {Ho Ho' Hs Hs' Hr Hr' : ℕ}
    (ho : Ho ≤ Ho') (hs : Hs ≤ Hs') (hr : Hr ≤ Hr')
    (hhk : HooksExcessBounded B0 sC qC hk Ho Hs Hr) :
    HooksExcessBounded B0 sC qC hk Ho' Hs' Hr' where
  startSend_le h ctx p t γv σ r := (hhk.startSend_le h ctx p t γv σ r).trans (by omega)
  startRecv_le h ctx p t γv σ tn := (hhk.startRecv_le h ctx p t γv σ tn).trans (by omega)
  fsSend_le h ctx p t ss hdr m pair := (hhk.fsSend_le h ctx p t ss hdr m pair).trans (by omega)
  fsRecv_le h ctx p t rs hdr e rec_ := (hhk.fsRecv_le h ctx p t rs hdr e rec_).trans (by omega)
  commit_le h ctx p old new := (hhk.commit_le h ctx p old new).trans (by omega)
  reveal_le h ctx p vp := (hhk.reveal_le h ctx p vp).trans (by omega)

lemma cInTransitE_excessUB {vpT : Ty S_cka} (B0 L : ℕ) {Γ'}
    (s : Expr OO_cka Γ' (SM.Engine.cGsTy vpT)) (qParty : Expr OO_cka Γ' .bool)
    (c : Expr OO_cka Γ' hdrCtT') :
    exprExcessUB (ckaOpC B0) (SM.Engine.cInTransitE L s qParty c) ≤
      exprExcessUB (ckaOpC B0) s + exprExcessUB (ckaOpC B0) qParty +
        exprExcessUB (ckaOpC B0) c + 150 * L := by
  rdsl_ub!

lemma pureEngineExprs_excessUB {O' : Ops S_cka} (opEx : O'.Op → ℕ) {vpT hsT : Ty S_cka}
    (L _qep _maxSkip : ℕ) (π : SM.Engine.Policy) {Γ'}
    (es : Expr O' Γ' (SM.Engine.esTy vpT hsT)) :
    exprExcessUB opEx (SM.Engine.authOutE L 3 π es) = exprExcessUB opEx es ∧
    exprExcessUB opEx (SM.Engine.privValidE L 3 π es) = exprExcessUB opEx es := by
  constructor <;>
    simp [SM.Engine.authOutE, SM.Engine.privValidE, SM.Engine.cAuthOKE, SM.Engine.cCanonE,
      SM.validGuessE, SM.healedByE, SM.optNatEqE, SM.ltOptE, SM.leN, SM.maxN, SM.boolEq,
      SM.receiverOfE, SM.Engine.esAbort, SM.Engine.esG, SM.Engine.cGsWin, SM.Engine.cGsLeaks,
      SM.Engine.cGsCorrs, optNatLit_excessUB]

lemma privOutC_excessUB_le {O' : Ops S_cka} {ι : Type} {TSpec : OracleSpec ι}
    {I' : Iface S_cka TSpec} {vpT hsT : Ty S_cka}
    (opEx : O'.Op → ℕ) (sEx : I'.smp.Samp → ℕ) (qEx : I'.Tag → ℕ)
    (L : ℕ) (π : SM.Engine.Policy) (drawBit : ∀ {Γ''}, Comp O' I' Γ'' .bool)
    {Γ'} (b b' : Expr O' Γ' .bool) (es : Expr O' Γ' (SM.Engine.esTy vpT hsT)) :
    compExcessUB opEx sEx qEx (SM.Engine.privOutC L 3 π drawBit b b' es) ≤
      exprExcessUB opEx es + exprExcessUB opEx b + 2 * exprExcessUB opEx b' +
        compExcessUB opEx sEx qEx (drawBit (Γ'' := Γ')) := by
  have hpv := (pureEngineExprs_excessUB opEx L 0 0 π es).2
  simp only [SM.Engine.privOutC, SM.boolEq, compExcessUB_ite, compExcessUB_ret,
    exprExcessUB_ite, exprExcessUB_not, hpv]
  omega

lemma vSendC_excessUB_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT) (Ho Hs Hr : ℕ)
    (hhk : HooksExcessBounded B0 sC qC hk Ho Hs Hr)
    {Γ'} (h : Expr OO_cka Γ' hsT)
    (ctx : Expr OO_cka Γ' (SM.Engine.cGsTy (vpT' γvT svT ssvT rsvT)))
    (p : Expr OO_cka Γ' .bool) (s : Expr OO_cka Γ' (vpT' γvT svT ssvT rsvT))
    (m : Expr OO_cka Γ' (.base .msg))
    (pair : Expr OO_cka Γ' (.opt (.prod (.base .msg) (.base .msg))))
    (r : Expr OO_cka Γ' (.opt (.base .ccoins))) :
    compExcessUB (ckaOpC B0) sC qC (SM.Engine.vSendC hk h ctx p s m pair r) ≤
      6 * (exprExcessUB (ckaOpC B0) h + exprExcessUB (ckaOpC B0) ctx +
        exprExcessUB (ckaOpC B0) p + exprExcessUB (ckaOpC B0) s + exprExcessUB (ckaOpC B0) m +
        exprExcessUB (ckaOpC B0) pair + exprExcessUB (ckaOpC B0) r) + Ho + Hs + 60 := by
  have hss := @hhk.startSend_le; have hfs := @hhk.fsSend_le
  rdsl_ub! using [hss, hfs]

lemma vRecvC_excessUB_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT) (Ho Hs Hr : ℕ)
    (hhk : HooksExcessBounded B0 sC qC hk Ho Hs Hr)
    {Γ'} (h : Expr OO_cka Γ' hsT)
    (ctx : Expr OO_cka Γ' (SM.Engine.cGsTy (vpT' γvT svT ssvT rsvT)))
    (p : Expr OO_cka Γ' .bool) (s : Expr OO_cka Γ' (vpT' γvT svT ssvT rsvT))
    (c : Expr OO_cka Γ' hdrCtT') (rec_ : Expr OO_cka Γ' (.opt SM.Engine.cRecTy)) :
    compExcessUB (ckaOpC B0) sC qC (SM.Engine.vRecvC hk h ctx p s c rec_) ≤
      6 * (exprExcessUB (ckaOpC B0) h + exprExcessUB (ckaOpC B0) ctx +
        exprExcessUB (ckaOpC B0) p + exprExcessUB (ckaOpC B0) s + exprExcessUB (ckaOpC B0) c +
        exprExcessUB (ckaOpC B0) rec_) + Ho + Hr := by
  have hsr := @hhk.startRecv_le; have hfr := @hhk.fsRecv_le
  rdsl_ub! using [hsr, hfr]

lemma commitEC_excessUB_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT) (Ho Hs Hr L : ℕ)
    (hhk : HooksExcessBounded B0 sC qC hk Ho Hs Hr)
    {Γ'} (es : Expr OO_cka Γ' (SM.Engine.esTy (vpT' γvT svT ssvT rsvT) hsT))
    (s : Expr OO_cka Γ' (SM.Engine.cGsTy (vpT' γvT svT ssvT rsvT)))
    (p : Expr OO_cka Γ' .bool) (old new : Expr OO_cka Γ' (vpT' γvT svT ssvT rsvT))
    (pos : Expr OO_cka Γ' SM.posTy) :
    compExcessUB (ckaOpC B0) sC qC (SM.Engine.commitEC hk L es s p old new pos) ≤
      6 * (exprExcessUB (ckaOpC B0) es + exprExcessUB (ckaOpC B0) s +
        exprExcessUB (ckaOpC B0) p + exprExcessUB (ckaOpC B0) old + exprExcessUB (ckaOpC B0) new +
        exprExcessUB (ckaOpC B0) pos) + Ho := by
  have hcm := @hhk.commit_le
  rdsl_ub! using [hcm]

lemma implEC_excessUB_le {ι : Type} {TSpec : OracleSpec.{0, 0} ι}
    {I' : Iface S_cka (unifSpec + TSpec)} {B0 : ℕ} {sC : I'.smp.Samp → ℕ} {qC : I'.Tag → ℕ}
    {γvT svT ssvT rsvT hsT : Ty S_cka}
    (hk : SM.Engine.HooksC OO_cka I' γvT svT ssvT rsvT hsT) (Ho Hs Hr L qep maxSkip : ℕ)
    (mo : SM.Construction.Mode) (hhk : HooksExcessBounded B0 sC qC hk Ho Hs Hr)
    {Γ'} (es : Expr OO_cka Γ' (SM.Engine.esTy (vpT' γvT svT ssvT rsvT) hsT))
    (q : Expr OO_cka Γ' smQT') :
    compExcessUB (ckaOpC B0) sC qC
      (SM.Engine.implEC hk L 3 qep maxSkip (SM.Engine.modeCfgEC OO_cka mo) mo.policy es q) ≤
      60 * (exprExcessUB (ckaOpC B0) es + exprExcessUB (ckaOpC B0) q) +
        7 * Ho + 2 * Hs + 2 * Hr + 300 * L + 40000 := by
  let vpT := vpT' γvT svT ssvT rsvT
  have hrv := @hhk.reveal_le
  rdsl_ub! keeping [SM.Engine.vSendC, SM.Engine.vRecvC, SM.Engine.commitEC, SM.Engine.cInTransitE,
      SM.Engine.corrDoomE, SM.Engine.optNatLit, SM.Engine.modeCfgEC]
    using [vSendC_excessUB_le hk Ho Hs Hr hhk, vRecvC_excessUB_le hk Ho Hs Hr hhk,
      commitEC_excessUB_le hk Ho Hs Hr L hhk, ckaAppV(cInTransitE_excessUB, vpT) B0 L,
      corrDoomE_excessUB (O' := OO_cka) (ckaOpC B0) mo.policy,
      optNatLit_excessUB (O' := OO_cka) (ckaOpC B0),
      modeCfgEC_challOKE_excessUB (O' := OO_cka) (ckaOpC B0) mo,
      modeCfgEC_injectFullE_excessUB (O' := OO_cka) (ckaOpC B0) mo,
      modeCfgEC_challMsgE_excessUB (O' := OO_cka) (ckaOpC B0) mo, hrv]

section HooksExcess

variable {sampKR : ProbComp KR} {sampKC : ProbComp KC} {sampCCoins : ProbComp CCoins}
  {sampI : ProbComp I} {sampK : ProbComp K}

set_option hygiene false in
local macro "ckaSApp(" f:ident ")" : term =>
  `($f (ckaInitA := ckaInitA) (ckaInitB := ckaInitB) (ckaSend := ckaSend)
    (ckaReceive := ckaReceive) (prngInit := prngInit) (prngUp := prngUp)
    (fsInitSender := fsInitSender) (fsInitReceiver := fsInitReceiver)
    (fsSend := fsSend) (fsReceive := fsReceive) (eqT := eqT) (eqI := eqI)
    (eqM := eqM) (eqE := eqE) (lam := lam) (defaultE := defaultE)
    (sampKR := sampKR) (sampKC := sampKC) (sampCCoins := sampCCoins)
    (sampI := sampI) (sampK := sampK))

lemma hooksCKAC_excessBounded (B0 B : ℕ) (mo : SM.Construction.Mode) :
    HooksExcessBounded B0 ckaSampC ckaQueryC (ckaSApp(SM.Construction.hooksCKAC) B 1 mo)
      2000 380000 (20 * B0 + 3 * ReductionDsl.bits B + 2710000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intros; dsimp only [SM.Construction.hooksCKAC]; rdsl_ub!)

lemma hooksPRNGC_excessBounded (B0 B : ℕ) (mo : SM.Construction.Mode) :
    HooksExcessBounded B0 ckaSampC prngQueryC (ckaSApp(SM.Construction.hooksPRNGC) B mo)
      2000 380000 (20 * B0 + 3 * ReductionDsl.bits B + 2710000) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (intros; dsimp only [SM.Construction.hooksPRNGC]; rdsl_ub!)

lemma initCKAEStateC_excessUB_le (B0 : ℕ) (mo : SM.Construction.Mode) {Γ'}
    (bE : Expr OO_cka Γ' .bool) :
    compExcessUB (ckaOpC B0) ckaSampC ckaQueryC (ckaSApp(SM.Construction.initCKAEStateC) mo bE) ≤
      exprExcessUB (ckaOpC B0) bE + 1500 := by
  rdsl_ub!

lemma initPRNGEStateC_excessUB_le (B0 : ℕ) (mo : SM.Construction.Mode) {Γ'}
    (bE : Expr OO_cka Γ' .bool) :
    compExcessUB (ckaOpC B0) ckaSampC prngQueryC
      (ckaSApp(SM.Construction.initPRNGEStateC) mo bE) ≤ exprExcessUB (ckaOpC B0) bE + 3000 := by
  rdsl_ub!

local notation "hsTy_fs" => SM.Construction.fsHsTy KC Γ CCoins T I KR RSt K SS RS M E

private lemma extOfE_excessUB_le (B0 L j : ℕ) {Γ'}
    (hE : Expr OO_cka Γ' hsTy_fs) (sidE : Expr OO_cka Γ' (.opt (.base .i))) :
    exprExcessUB (ckaOpC B0) (SM.Construction.extOfE L j hE sidE) ≤
      exprExcessUB (ckaOpC B0) hE + exprExcessUB (ckaOpC B0) sidE + 20 * L := by
  rdsl_ub!

private lemma rootFSC_excessUB_le (B0 L : ℕ) (mo : SM.Construction.Mode) {Γ'}
    (hE : Expr OO_cka Γ' hsTy_fs) (tE : Expr OO_cka Γ' .nat)
    (ikE : Expr OO_cka Γ' (.base .i)) (σE : Expr OO_cka Γ' (.base .sig)) :
    compExcessUB (ckaOpC B0) ckaSampC fsQueryC
      (SM.Construction.rootFSC (sampKR := sampKR) (sampKC := sampKC)
        (sampCCoins := sampCCoins) (sampI := sampI) (sampK := sampK) L mo hE tE ikE σE) ≤
      exprExcessUB (ckaOpC B0) hE + exprExcessUB (ckaOpC B0) tE + exprExcessUB (ckaOpC B0) ikE +
        exprExcessUB (ckaOpC B0) σE + 10 * L + 1200 := by
  rdsl_ub!

lemma hooksFSC_excessBounded (B0 L B : ℕ) (mo : SM.Construction.Mode) (j : ℕ) :
    HooksExcessBounded B0 ckaSampC fsQueryC (ckaSApp(SM.Construction.hooksFSC) L B 1 mo j)
      (300 * L + 250000) 2000000 (500 * L + 40 * B0 + 6 * ReductionDsl.bits B + 5700000) where
  startSend_le hE ctxE pE tE γE σE rE := by
    dsimp only [SM.Construction.hooksFSC]
    rdsl_ub! keeping [SM.Construction.rootFSC, SM.Construction.extOfE]
      using [ckaSApp(rootFSC_excessUB_le) B0 L mo, ckaApp(extOfE_excessUB_le) B0 L j]
  startRecv_le hE ctxE pE tE γE σE tnE := by dsimp only [SM.Construction.hooksFSC]; rdsl_ub!
  fsSend_le hE ctxE pE tE ssvE hdrE mE pairE := by dsimp only [SM.Construction.hooksFSC]; rdsl_ub!
  fsRecv_le hE ctxE pE tE rsvE hdrE eE recE := by dsimp only [SM.Construction.hooksFSC]; rdsl_ub!
  commit_le hE ctxE pE old new := by dsimp only [SM.Construction.hooksFSC]; rdsl_ub!
  reveal_le hE ctxE pE vpE := by
    dsimp only [SM.Construction.hooksFSC]
    rdsl_ub_step! keeping [SM.Construction.unliftVRE, SM.Construction.rangeListC]
      using [ckaApp(unliftVRE_excessUB) (ckaOpC B0) L]
    simp only [rangeListC_excessUB]; omega

lemma initFSEStateC_excessUB_le (B0 L : ℕ) (mo : SM.Construction.Mode) (j : ℕ) {Γ'}
    (bE : Expr OO_cka Γ' .bool) :
    compExcessUB (ckaOpC B0) ckaSampC fsQueryC
      (ckaSApp(SM.Construction.initFSEStateC) L mo j bE) ≤
      exprExcessUB (ckaOpC B0) bE + 200 * L + 5000 := by
  rdsl_ub! keeping [SM.Construction.rootFSC, SM.Construction.extOfE]
    using [ckaSApp(rootFSC_excessUB_le) B0 L mo, ckaApp(extOfE_excessUB_le) B0 L j]

end HooksExcess

end EngineExcessHelpers

end Computational.Proofs.ReductionDsl.Fig8ExcessCosts
