/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`pqBaseAbs`, `RShp`, `REnv`, `WorkP`, `FuelTag` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeDomain
-- proof-setup: allow-public-import (`pqAuthEMF` in exported signatures)
public import Computational.Proofs.WordRAM.Compile.PqAuthMFTable
import ProofLib.Solvers

/-!
# Reflective `Expr` Abstract Evaluator & `AutoExprOKRel` Soundness (`PqAuthRegimeExpr`)

Untrusted, proof-side only (`Computational/Proofs/WordRAM/Form1/Pqxdh/`, `std3` axioms only).
Defines `evalExprR`, `RegimeCtx`, `CapsOk`, `TagsSmall`, and `evalExprR_sound` discharging
`AutoAbsIntV2.RelAbsDomain.AutoExprOKRel` across all 32 `ReductionDsl.Expr` constructors.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeExpr

open _root_.MainSecurity (Fits)
open _root_.ReductionDsl (Expr Ops bits pqAtomicOps pqAtomicSig)
open _root_.SignalPqxdh (QueryBudget Setup)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.SplitRo.AvlRoTableDefs (avlHeightCap)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (AbsEnv AbsVal BoolAbs OptTag SumTag)
open Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain (AutoExprOKRel PostTrue
  RelTrue autoExprRel_add autoExprRel_and autoExprRel_anyB autoExprRel_appendL_le
  autoExprRel_bool autoExprRel_caseOpt_bot autoExprRel_caseOpt_join autoExprRel_caseOpt_none
  autoExprRel_caseOpt_some autoExprRel_caseSum_bot autoExprRel_caseSum_join
  autoExprRel_caseSum_inl autoExprRel_caseSum_inr autoExprRel_cons_le autoExprRel_divK
  autoExprRel_eqN autoExprRel_findB autoExprRel_foldrB_inv autoExprRel_fst autoExprRel_inl
  autoExprRel_inr autoExprRel_ite_bot autoExprRel_ite_join autoExprRel_len autoExprRel_letE
  autoExprRel_lt autoExprRel_mapB autoExprRel_modK autoExprRel_mulK autoExprRel_nat
  autoExprRel_nil autoExprRel_none autoExprRel_not autoExprRel_pair autoExprRel_snd
  autoExprRel_some autoExprRel_sub autoExprRel_take autoExprRel_tconst autoExprRel_tget
  autoExprRel_tset_le autoExprRel_unit autoExprRel_var)
open Computational.Proofs.WordRAM.Compile.Interface (opFitsK)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeDomain (FuelTag LinB NatB REnv RShp
  WorkP ioCapR ioCapR_ok pqBaseAbs pqOpEval pqOpOut pqOpOut_ok pqOpWork pqOpWork_ok
  unboundedAuthSide_fitGlob unboundedAuthSide_fitGlob_step)
open Computational.Proofs.WordRAM.Form1.Pqxdh.UnboundedAssembly (UnboundedAuthSide)

/-! ## §3. Loop-Cap / Nat-Literal Collectors & Reflective `Expr` Evaluator -/

section ExprEval

/-- Preorder list of loop caps in an expression (`appendL`, `findB`, `anyB`, `mapB`, `foldrB`). -/
@[expose] def exprLoopCaps : ∀ {Γ t}, Expr pqAtomicOps Γ t → List ℕ
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .nat _ | _, _, .none | _, _, .nil => []
  | _, _, .mulK _ a | _, _, .divK _ a | _, _, .modK _ a | _, _, .not a | _, _, .fst a
  | _, _, .snd a | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .op _ a
  | _, _, .len a | _, _, .tconst a => exprLoopCaps a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b =>
      exprLoopCaps a ++ exprLoopCaps b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b =>
      exprLoopCaps c ++ exprLoopCaps a ++ exprLoopCaps b
  | _, _, .appendL K a b => K :: (exprLoopCaps a ++ exprLoopCaps b)
  | _, _, .findB K l p | _, _, .anyB K l p | _, _, .mapB K l p =>
      K :: (exprLoopCaps l ++ exprLoopCaps p)
  | _, _, .foldrB K l z f => K :: (exprLoopCaps l ++ exprLoopCaps z ++ exprLoopCaps f)

/-- All literal naturals in `e` satisfy `k ≤ N0` and all `mulK k` satisfy `k ≤ 1024`. -/
@[expose] def ExprNatLitsOk (N0 : ℕ) : ∀ {Γ t}, Expr pqAtomicOps Γ t → Prop
  | _, _, .var _ | _, _, .unit | _, _, .bool _ | _, _, .none | _, _, .nil => True
  | _, _, .nat k => k ≤ N0
  | _, _, .mulK k a => k ≤ 1024 ∧ ExprNatLitsOk N0 a
  | _, _, .divK k a | _, _, .modK k a => k ≤ N0 ∧ ExprNatLitsOk N0 a
  | _, _, .not a | _, _, .fst a | _, _, .snd a
  | _, _, .inl a | _, _, .inr a | _, _, .some a | _, _, .op _ a | _, _, .len a
  | _, _, .tconst a => ExprNatLitsOk N0 a
  | _, _, .add a b | _, _, .sub a b | _, _, .lt a b | _, _, .eqN a b | _, _, .and a b
  | _, _, .pair a b | _, _, .letE a b | _, _, .cons a b | _, _, .take a b | _, _, .tget a b
  | _, _, .appendL _ a b | _, _, .findB _ a b | _, _, .anyB _ a b | _, _, .mapB _ a b =>
      ExprNatLitsOk N0 a ∧ ExprNatLitsOk N0 b
  | _, _, .ite c a b | _, _, .caseOpt c a b | _, _, .caseSum c a b | _, _, .tset c a b
  | _, _, .foldrB _ c a b => ExprNatLitsOk N0 c ∧ ExprNatLitsOk N0 a ∧ ExprNatLitsOk N0 b

/-- Match a list of concrete loop caps against symbolic `FuelTag`s. -/
@[expose] def CapsOk (F : AuthKindFuels) : List ℕ → List FuelTag → Prop
  | [], [] => True
  | k :: ks, tg :: tgs => k ≤ tg.eval F ∧ CapsOk F ks tgs
  | _, _ => False

/-- Pop one loop tag from the stream. -/
@[expose] def popTag : List FuelTag → Option (FuelTag × List FuelTag)
  | tg :: rest => some (tg, rest)
  | [] => none

theorem popTag_eq {ts : List FuelTag} {tg : FuelTag} {ts0 : List FuelTag}
    (h : popTag ts = some (tg, ts0)) : ts = tg :: ts0 := by
  cases ts with
  | nil => cases h
  | cons t rest => simp only [popTag, Option.some.injEq, Prod.mk.injEq] at h; rw [h.1, h.2]

/-- Reflective `Expr` abstract evaluator returning `(outShp, work, remainingTags)`. -/
@[expose] def evalExprR (litNat : Bool := true) : ∀ {Γ t}, List FuelTag → REnv Γ →
    Expr pqAtomicOps Γ t → Option (RShp t × WorkP × List FuelTag)
  | _, _, ts, ε, .var v => some (ε.get v, WorkP.zero, ts)
  | _, _, ts, _, .unit => some ((), WorkP.zero, ts)
  | _, _, ts, _, .bool b => some (BoolAbs.ofBool b, WorkP.zero, ts)
  | _, _, ts, _, .nat k =>
      some (if litNat then (if k ≤ 1024 then NatB.const k else NatB.ofN) else NatB.ofN,
        WorkP.zero, ts)
  | _, _, ts, ε, .add a b => do
      let (sa, wa, ts1) ← evalExprR litNat ts ε a
      let (sb, wb, ts2) ← evalExprR litNat ts1 ε b
      let s := sa.add sb
      if s.fitsOk then some (s, wa.add wb, ts2) else none
  | _, _, ts, ε, .sub a b => do
      let (sa, wa, ts1) ← evalExprR litNat ts ε a
      let (_, wb, ts2) ← evalExprR litNat ts1 ε b
      some (sa, wa.add wb, ts2)
  | _, _, ts, ε, .mulK _ a => do
      let (sa, wa, ts1) ← evalExprR litNat ts ε a
      let s := sa.smul 1024
      if s.fitsOk then some (s, wa, ts1) else none
  | _, _, ts, ε, .divK _ a | _, _, ts, ε, .modK _ a =>
      evalExprR litNat ts ε a
  | _, .tbl t, ts, ε, .tconst a =>
      evalExprR (t := t) litNat ts ε a
  | _, _, ts, ε, .lt a b | _, _, ts, ε, .eqN a b => do
      let (_, wa, ts1) ← evalExprR litNat ts ε a
      let (_, wb, ts2) ← evalExprR litNat ts1 ε b
      some (.top, wa.add wb, ts2)
  | _, _, ts, ε, .not a => do
      let (sa, wa, ts1) ← evalExprR litNat ts ε a; some (BoolAbs.not sa, wa, ts1)
  | _, _, ts, ε, .and a b => do
      let (sa, wa, ts1) ← evalExprR litNat ts ε a
      let (sb, wb, ts2) ← evalExprR litNat ts1 ε b
      some (BoolAbs.and sa sb, wa.add wb, ts2)
  | _, _, ts, ε, .ite c a b => do
      let (sc, wc, ts1) ← evalExprR litNat ts ε c
      let (sa, wa, ts2) ← evalExprR litNat ts1 ε a
      let (sb, wb, ts3) ← evalExprR litNat ts2 ε b
      match sc with
      | BoolAbs.bot => some (RShp.bot _, wc, ts3)
      | _ => some (RShp.join _ sa sb, wc.add (wa.join wb), ts3)
  | _, _, ts, ε, .pair a b => do
      let (sa, wa, ts1) ← evalExprR litNat ts ε a
      let (sb, wb, ts2) ← evalExprR litNat ts1 ε b
      some ((sa, sb), wa.add wb, ts2)
  | _, _, ts, ε, .fst a => do
      let (sa, wa, ts1) ← evalExprR litNat ts ε a; some (sa.1, wa, ts1)
  | _, _, ts, ε, .snd a => do
      let (sa, wa, ts1) ← evalExprR litNat ts ε a; some (sa.2, wa, ts1)
  | _, _, ts, ε, .inl a => do
      let (sa, wa, ts1) ← evalExprR litNat ts ε a; some ((.inl, sa, RShp.bot _), wa, ts1)
  | _, _, ts, ε, .inr a => do
      let (sa, wa, ts1) ← evalExprR litNat ts ε a; some ((.inr, RShp.bot _, sa), wa, ts1)
  | _, _, ts, _, .none => some ((.none, RShp.bot _), WorkP.zero, ts)
  | _, _, ts, ε, .some a => do
      let (sa, wa, ts1) ← evalExprR litNat ts ε a; some ((.some, sa), wa, ts1)
  | _, _, ts, ε, .caseOpt e n s => do
      let ((tg, ae), we, ts1) ← evalExprR litNat ts ε e
      let (sn, wn, ts2) ← evalExprR litNat ts1 ε n
      let (ss, ws, ts3) ← evalExprR litNat ts2 (.cons ae ε) s
      match tg with
      | .bot => some (RShp.bot _, we, ts3)
      | .none => some (sn, we.add wn, ts3)
      | .some => some (ss, we.add ws, ts3)
      | .any => some (RShp.join _ sn ss, we.add (wn.join ws), ts3)
  | _, _, ts, ε, .caseSum e l r => do
      let ((tg, al, ar), we, ts1) ← evalExprR litNat ts ε e
      let (sl, wl, ts2) ← evalExprR litNat ts1 (.cons al ε) l
      let (sr, wr, ts3) ← evalExprR litNat ts2 (.cons ar ε) r
      match tg with
      | .bot => some (RShp.bot _, we, ts3)
      | .inl => some (sl, we.add wl, ts3)
      | .inr => some (sr, we.add wr, ts3)
      | .any => some (RShp.join _ sl sr, we.add (wl.join wr), ts3)
  | _, _, ts, ε, .letE a b => do
      let (sa, wa, ts1) ← evalExprR litNat ts ε a
      let (sb, wb, ts2) ← evalExprR litNat ts1 (.cons sa ε) b
      some (sb, wa.add wb, ts2)
  | _, _, ts, ε, .op o a => do
      let (sa, wa, ts1) ← evalExprR litNat ts ε a
      let (s', wo) ← pqOpEval o sa
      some (s', wa.add wo, ts1)
  | _, _, ts, _, .nil => some ((NatB.const 0, RShp.bot _), WorkP.zero, ts)
  | _, _, ts, ε, .cons x l => do
      let (sx, wx, ts1) ← evalExprR litNat ts ε x
      let ((ll, sl), wl, ts2) ← evalExprR litNat ts1 ε l
      let ll' := ll.add (NatB.const 1)
      if ll'.fitsOk then some ((ll', RShp.join _ sx sl), wx.add wl, ts2) else none
  | _, _, ts, ε, .len l => do
      let ((ll, _), wl, ts1) ← evalExprR litNat ts ε l; some (ll, wl, ts1)
  | _, _, ts, ε, .take n l => do
      let (_, wn, ts1) ← evalExprR litNat ts ε n
      let ((ll, sl), wl, ts2) ← evalExprR litNat ts1 ε l
      some ((ll, sl), wn.add wl, ts2)
  | _, _, ts, ε, .appendL _ a b => do
      let (tg, ts0) ← popTag ts
      let ((_, sa), wa, ts1) ← evalExprR litNat ts0 ε a
      let ((_, sb), wb, ts2) ← evalExprR litNat ts1 ε b
      some ((tg.toNatB, RShp.join _ sa sb), wa.add wb, ts2)
  | _, _, ts, ε, .findB _ l p => do
      let (tg, ts0) ← popTag ts
      let ((_, sl), wl, ts1) ← evalExprR litNat ts0 ε l
      let (_, wp, ts2) ← evalExprR litNat ts1 (.cons sl ε) p
      let wt ← WorkP.mulTag tg wp
      some ((.any, sl), wl.add wt, ts2)
  | _, _, ts, ε, .anyB _ l p => do
      let (tg, ts0) ← popTag ts
      let ((_, sl), wl, ts1) ← evalExprR litNat ts0 ε l
      let (_, wp, ts2) ← evalExprR litNat ts1 (.cons sl ε) p
      let wt ← WorkP.mulTag tg wp
      some (.top, wl.add wt, ts2)
  | _, _, ts, ε, .mapB _ l f => do
      let (tg, ts0) ← popTag ts
      let ((ll, sl), wl, ts1) ← evalExprR litNat ts0 ε l
      let (sf, wf, ts2) ← evalExprR litNat ts1 (.cons sl ε) f
      let wt ← WorkP.mulTag tg wf
      some ((ll, sf), wl.add wt, ts2)
  | _, _, ts, ε, .foldrB _ l z f => do
      let (tg, ts0) ← popTag ts
      let ((_, sl), wl, ts1) ← evalExprR litNat ts0 ε l
      let (sz, wz, ts2) ← evalExprR litNat ts1 ε z
      let (sf1, wf1, ts3) ← evalExprR litNat ts2 (.cons sl (.cons sz ε)) f
      if RShp.le _ sf1 sz then
        let wt ← WorkP.mulTag tg wf1; some (sz, (wl.add wz).add wt, ts3)
      else
        let inv0 := RShp.join _ sz sf1
        let (sf2, wf2, _) ← evalExprR litNat ts2 (.cons sl (.cons inv0 ε)) f
        if RShp.le _ sf2 inv0 then
          let wt ← WorkP.mulTag tg wf2; some (inv0, (wl.add wz).add wt, ts3)
        else if (REnv.cons sl ε).noI then
          let invI := RShp.bumpDiff _ sf2 inv0
          let (sf3, wf3, _) ← evalExprR litNat ts2 (.cons sl (.cons invI ε)) f
          if RShp.leStep _ sf3 invI then
            let wt ← WorkP.mulTag tg wf3
            some (RShp.collapseI tg _ invI, (wl.add wz).add wt, ts3)
          else none
        else none
  | _, _, ts, ε, .tget m i => do
      let (sm, wm, ts1) ← evalExprR litNat ts ε m
      let (_, wi, ts2) ← evalExprR litNat ts1 ε i
      some (sm, wm.add wi, ts2)
  | _, _, ts, ε, .tset m i v => do
      let (sm, wm, ts1) ← evalExprR litNat ts ε m
      let (_, wi, ts2) ← evalExprR litNat ts1 ε i
      let (sv, wv, ts3) ← evalExprR litNat ts2 ε v
      some (RShp.join _ sm sv, (wm.add wi).add wv, ts3)

/-- Global numeric side conditions needed by `evalExprR_sound` and `evalCompR_sound`. -/
structure RegimeCtx (w M N0 : ℕ) (F : AuthKindFuels) : Prop where
  hw64 : 64 ≤ w
  hw192 : w ≤ 192
  hM : M ≤ 2 ^ 20
  hGlob : Fits w (2 ^ 34 + 100000 * N0)
  hOn : F.K_on ≤ N0
  hRo : F.K_ro ≤ N0
  hCap : avlHeightCap F.K_cap ≤ 390
  hCapN : 1024 ≤ N0

theorem RegimeCtx.fits_N0 {w M N0 : ℕ} {F : AuthKindFuels} (hc : RegimeCtx w M N0 F) :
    Fits w N0 := by
  have h := hc.hGlob; unfold Fits at h ⊢; bound_solve

theorem RegimeCtx.tag_le_10N0 {w M N0 : ℕ} {F : AuthKindFuels} (hc : RegimeCtx w M N0 F)
    {K : ℕ} {tg : FuelTag} (hK : K ≤ tg.eval F) (hSm : tg.small N0) : K ≤ 10 * N0 := by
  have hN := hc.hCapN
  cases tg with
  | const _ => simp only [FuelTag.eval] at hK; simp only [FuelTag.small] at hSm; bound_solve
  | kOn _ _ =>
      simp only [FuelTag.eval] at hK; simp only [FuelTag.small] at hSm
      have := Nat.mul_le_mul hSm.1 hc.hOn; bound_solve
  | kRo _ _ =>
      simp only [FuelTag.eval] at hK; simp only [FuelTag.small] at hSm
      have := Nat.mul_le_mul hSm.1 hc.hRo; bound_solve
  | kCap => simp only [FuelTag.eval] at hK; have := hc.hCap; bound_solve

theorem RegimeCtx.fits_tag {w M N0 : ℕ} {F : AuthKindFuels} (hc : RegimeCtx w M N0 F)
    {K : ℕ} {tg : FuelTag} (hK : K ≤ tg.eval F) (hSm : tg.small N0) : Fits w K := by
  have h1 := hc.tag_le_10N0 hK hSm; have h2 := hc.hGlob; unfold Fits at h2 ⊢; bound_solve

theorem RegimeCtx.eval_le_toNatB {w M I N0 : ℕ} {F : AuthKindFuels} (hc : RegimeCtx w M N0 F)
    {K : ℕ} {tg : FuelTag} (hK : K ≤ tg.eval F) : K ≤ tg.toNatB.eval I N0 := by
  cases tg with
  | const k =>
      simp only [FuelTag.eval] at hK
      simp only [FuelTag.toNatB, NatB.const, NatB.eval, Nat.zero_mul, Nat.add_zero]; exact hK
  | kOn m c =>
      simp only [FuelTag.eval] at hK
      simp only [FuelTag.toNatB, NatB.eval, Nat.zero_mul, Nat.add_zero]
      have := Nat.mul_le_mul_left m hc.hOn; bound_solve
  | kRo m c =>
      simp only [FuelTag.eval] at hK
      simp only [FuelTag.toNatB, NatB.eval, Nat.zero_mul, Nat.add_zero]
      have := Nat.mul_le_mul_left m hc.hRo; bound_solve
  | kCap =>
      simp only [FuelTag.eval] at hK
      simp only [FuelTag.toNatB, NatB.const, NatB.eval, Nat.zero_mul, Nat.add_zero]
      have := hc.hCap; bound_solve

theorem regimeCtx_of_unboundedAuthSide {S : Setup} {b : QueryBudget} {w n M : ℕ}
    (hs : UnboundedAuthSide S b w n) (hM : M ≤ 2 ^ 20) :
    RegimeCtx w M (max (2 ^ 32) (b.q_total + 2 ^ 20)) (AuthKindFuels.ofBudget S b) where
  hw64 := hs.1.1; hw192 := hs.1.2; hM := hM
  hGlob := unboundedAuthSide_fitGlob hs
  hOn := (AuthKindFuels.K_on_le_q_total S b).trans (by bound_solve)
  hRo := (AuthKindFuels.K_ro_le_q_total S b).trans (by bound_solve)
  hCap := by
    let F := AuthKindFuels.ofBudget S b
    have hG := unboundedAuthSide_fitGlob hs; unfold Fits at hG
    have hqw : b.q_total ≤ 2 ^ 192 :=
      Nat.le_of_lt (lt_of_lt_of_le (by bound_solve : b.q_total < 2 ^ w)
        (Nat.pow_le_pow_right (by decide : 1 ≤ 2) hs.1.2))
    have hCapLe : F.K_cap ≤ 3 * b.q_total + 1 := by
      have := Nat.min_le_right b.q_on b.q_total
      have := Nat.min_le_right (b.q_ro + b.q_roRoot) b.q_total
      dsimp only [F, AuthKindFuels.ofBudget]; bound_solve
    change 2 * bits F.K_cap ≤ 390
    rcases Nat.eq_zero_or_pos F.K_cap with h0 | hp
    · rw [h0]; decide
    · have hlog := Nat.log_lt_of_lt_pow hp.ne' (by bound_solve : F.K_cap < 2 ^ 194)
      unfold bits; bound_solve
  hCapN := by bound_solve

theorem regimeCtx_of_unboundedAuthSide_step {S : Setup} {b : QueryBudget} {w n M k : ℕ}
    (hs : UnboundedAuthSide S b w n) (hM : M ≤ 2 ^ 20) (hk : k ≤ 2 * b.q_total + 2) :
    RegimeCtx w M (max (2 ^ 32) (b.q_total + 2 ^ 20) + 1560 * k)
      (AuthKindFuels.ofBudget S b) where
  hw64 := hs.1.1; hw192 := hs.1.2; hM := hM
  hGlob := unboundedAuthSide_fitGlob_step hs hk
  hOn := (AuthKindFuels.K_on_le_q_total S b).trans (by bound_solve)
  hRo := (AuthKindFuels.K_ro_le_q_total S b).trans (by bound_solve)
  hCap := (regimeCtx_of_unboundedAuthSide hs hM).hCap
  hCapN := by bound_solve

/-- Every tag in a tag list satisfies `FuelTag.small N0`. -/
@[expose] def TagsSmall (N0 : ℕ) : List FuelTag → Prop
  | [] => True
  | t :: ts => t.small N0 ∧ TagsSmall N0 ts

theorem tagsSmall_append {N0 : ℕ} {a b : List FuelTag} (h : TagsSmall N0 (a ++ b)) :
    TagsSmall N0 a ∧ TagsSmall N0 b := by
  induction a with
  | nil => exact ⟨trivial, h⟩
  | cons _ _ ih => exact ⟨⟨h.1, (ih h.2).1⟩, (ih h.2).2⟩

theorem capsOk_split {F : AuthKindFuels} {ks₁ ks₂ : List ℕ} {pre tail : List FuelTag}
    (hlen : pre.length = ks₁.length) (h : CapsOk F (ks₁ ++ ks₂) (pre ++ tail)) :
    CapsOk F ks₁ pre ∧ CapsOk F ks₂ tail := by
  induction ks₁ generalizing pre with
  | nil => cases pre with | nil => exact ⟨trivial, h⟩ | cons _ _ => simp at hlen
  | cons _ _ ih =>
      cases pre with
      | nil => simp at hlen
      | cons _ _ =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          have ⟨h1, h2⟩ := ih hlen h.2; exact ⟨⟨h.1, h1⟩, h2⟩

/-- Shared 2-segment tag-stream splitter for `evalExprR` and `evalCompR`. -/
theorem splitTags2 {F : AuthKindFuels} {N0 : ℕ} {ks1 ks2 : List ℕ}
    {ts ts1 rem pre : List FuelTag}
    (h1 : ∃ p1, p1.length = ks1.length ∧ ts = p1 ++ ts1)
    (h2 : ∃ p2, p2.length = ks2.length ∧ ts1 = p2 ++ rem)
    (hts : ts = pre ++ rem) (hcaps : CapsOk F (ks1 ++ ks2) pre) (htsm : TagsSmall N0 pre) :
    ∃ p1 p2, (p1.length = ks1.length ∧ ts = p1 ++ ts1 ∧ CapsOk F ks1 p1 ∧ TagsSmall N0 p1) ∧
      (p2.length = ks2.length ∧ ts1 = p2 ++ rem ∧ CapsOk F ks2 p2 ∧ TagsSmall N0 p2) := by
  obtain ⟨p1, hl1, hp1⟩ := h1; obtain ⟨p2, hl2, hp2⟩ := h2
  have hpre : pre = p1 ++ p2 :=
    List.append_cancel_right (by rw [← hts, hp1, hp2, List.append_assoc])
  subst hpre
  exact ⟨p1, p2, ⟨hl1, hp1, (capsOk_split hl1 hcaps).1, (tagsSmall_append htsm).1⟩,
    ⟨hl2, hp2, (capsOk_split hl1 hcaps).2, (tagsSmall_append htsm).2⟩⟩

/-- Shared 3-segment tag-stream splitter for `evalExprR` and `evalCompR`. -/
theorem splitTags3 {F : AuthKindFuels} {N0 : ℕ} {ks1 ks2 ks3 : List ℕ}
    {ts ts1 ts2 rem pre : List FuelTag}
    (h1 : ∃ p1, p1.length = ks1.length ∧ ts = p1 ++ ts1)
    (h2 : ∃ p2, p2.length = ks2.length ∧ ts1 = p2 ++ ts2)
    (h3 : ∃ p3, p3.length = ks3.length ∧ ts2 = p3 ++ rem)
    (hts : ts = pre ++ rem) (hcaps : CapsOk F (ks1 ++ ks2 ++ ks3) pre) (htsm : TagsSmall N0 pre) :
    ∃ p1 p2 p3,
      (p1.length = ks1.length ∧ ts = p1 ++ ts1 ∧ CapsOk F ks1 p1 ∧ TagsSmall N0 p1) ∧
      (p2.length = ks2.length ∧ ts1 = p2 ++ ts2 ∧ CapsOk F ks2 p2 ∧ TagsSmall N0 p2) ∧
      (p3.length = ks3.length ∧ ts2 = p3 ++ rem ∧ CapsOk F ks3 p3 ∧ TagsSmall N0 p3) := by
  obtain ⟨p1, hl1, hp1⟩ := h1; obtain ⟨p2, hl2, hp2⟩ := h2; obtain ⟨p3, hl3, hp3⟩ := h3
  have hpre : pre = (p1 ++ p2) ++ p3 :=
    List.append_cancel_right (by rw [← hts, hp1, hp2, hp3]; list_solve)
  subst hpre
  have ⟨hc12, hc3⟩ := capsOk_split (by simp [hl1, hl2]) hcaps
  have ⟨hc1, hc2⟩ := capsOk_split hl1 hc12
  have ⟨hs12, hs3⟩ := tagsSmall_append htsm
  have ⟨hs1, hs2⟩ := tagsSmall_append hs12
  exact ⟨p1, p2, p3, ⟨hl1, hp1, hc1, hs1⟩, ⟨hl2, hp2, hc2, hs2⟩, ⟨hl3, hp3, hc3, hs3⟩⟩

/-- Shared `WorkP` join-add inequalities. -/
theorem work_join_left (F : AuthKindFuels) (M : ℕ) (w0 w1 w2 : WorkP) :
    w0.eval F M + w1.eval F M ≤ (w0.add (w1.join w2)).eval F M := by
  rw [← WorkP.eval_add]; exact Nat.add_le_add_left (WorkP.eval_join_left F M w1 w2) _

theorem work_join_right (F : AuthKindFuels) (M : ℕ) (w0 w1 w2 : WorkP) :
    w0.eval F M + w2.eval F M ≤ (w0.add (w1.join w2)).eval F M := by
  rw [← WorkP.eval_add]; exact Nat.add_le_add_left (WorkP.eval_join_right F M w1 w2) _

theorem work_mul_le {F : AuthKindFuels} {M K L : ℕ} {tg : FuelTag} {wl wp wt : WorkP}
    (hK : K ≤ tg.eval F) (hmt : WorkP.mulTag tg wp = some wt) :
    wl.eval F M + min K L * wp.eval F M ≤ (wl.add wt).eval F M := by
  rw [← WorkP.eval_add]
  exact Nat.add_le_add_left
    ((Nat.mul_le_mul_right _ (Nat.min_le_left _ _)).trans (WorkP.eval_mulTag hK hmt)) _

theorem rshp_join_left {M : ℕ} (hM : M ≤ 2 ^ 20) (I N0 : ℕ) (t) (a b : RShp t) :
    AbsVal.Le pqBaseAbs t (RShp.toAbsVal M I N0 t a) (RShp.toAbsVal M I N0 t (RShp.join t a b)) :=
  AbsVal.le_trans _ _ _ _ _ (AbsVal.le_join_left _ _ _ _) (RShp.toAbsVal_join_eq hM I N0 t a b)

theorem rshp_join_right {M : ℕ} (hM : M ≤ 2 ^ 20) (I N0 : ℕ) (t) (a b : RShp t) :
    AbsVal.Le pqBaseAbs t (RShp.toAbsVal M I N0 t b) (RShp.toAbsVal M I N0 t (RShp.join t a b)) :=
  AbsVal.le_trans _ _ _ _ _ (AbsVal.le_join_right _ _ _ _) (RShp.toAbsVal_join_eq hM I N0 t a b)

theorem evalExprR_tags_suffix (litNat : Bool) :
    ∀ {Γ t} (e : Expr pqAtomicOps Γ t) (ts : List FuelTag) (ε : REnv Γ)
      (r : RShp t × WorkP × List FuelTag),
      evalExprR litNat ts ε e = some r →
      ∃ pre, pre.length = (exprLoopCaps e).length ∧ ts = pre ++ r.2.2 := by
  intro Γ t e
  induction e with
  | var _ | unit | bool _ | nat _ | none | nil =>
      intro ts ε r hr; simp only [evalExprR, Option.some.injEq] at hr; subst hr
      exact ⟨[], rfl, rfl⟩
  | divK _ _ ih | modK _ _ ih | tconst _ ih => exact ih
  | mulK _ a ih =>
      intro ts ε r hr; simp only [evalExprR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨sa, wa, ts1⟩, h1, h2⟩ := hr; split_ifs at h2
      simp only [Option.some.injEq] at h2; subst h2; exact ih ts ε (sa, wa, ts1) h1
  | not a ih | fst a ih | snd a ih | inl a ih | inr a ih | some a ih | len a ih =>
      intro ts ε r hr; simp only [evalExprR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨sa, wa, ts1⟩, h1, h2⟩ := hr
      simp only [Option.some.injEq] at h2; subst h2; exact ih ts ε (sa, wa, ts1) h1
  | op o a ih =>
      intro ts ε r hr; simp only [evalExprR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨sa, wa, ts1⟩, h1, _, _, h2⟩ := hr
      simp only [Option.some.injEq] at h2; subst h2; exact ih ts ε (sa, wa, ts1) h1
  | add a b iha ihb | cons a b iha ihb =>
      intro ts ε r hr; simp only [evalExprR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨sa, wa, ts1⟩, h1, ⟨sb, wb, ts2⟩, h2, h3⟩ := hr; split_ifs at h3
      simp only [Option.some.injEq] at h3; subst h3
      obtain ⟨p1, hl1, hp1⟩ := iha ts ε _ h1; obtain ⟨p2, hl2, hp2⟩ := ihb ts1 ε _ h2
      exact ⟨p1 ++ p2, by simp [exprLoopCaps, hl1, hl2], by rw [hp1, hp2, List.append_assoc]⟩
  | sub a b iha ihb | lt a b iha ihb | eqN a b iha ihb | and a b iha ihb
  | pair a b iha ihb | take a b iha ihb | tget a b iha ihb =>
      intro ts ε r hr; simp only [evalExprR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨sa, wa, ts1⟩, h1, ⟨sb, wb, ts2⟩, h2, h3⟩ := hr
      simp only [Option.some.injEq] at h3; subst h3
      obtain ⟨p1, hl1, hp1⟩ := iha ts ε _ h1; obtain ⟨p2, hl2, hp2⟩ := ihb ts1 ε _ h2
      exact ⟨p1 ++ p2, by simp [exprLoopCaps, hl1, hl2], by rw [hp1, hp2, List.append_assoc]⟩
  | letE a b iha ihb =>
      intro ts ε r hr; simp only [evalExprR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨sa, wa, ts1⟩, h1, ⟨sb, wb, ts2⟩, h2, h3⟩ := hr
      simp only [Option.some.injEq] at h3; subst h3
      obtain ⟨p1, hl1, hp1⟩ := iha ts ε _ h1; obtain ⟨p2, hl2, hp2⟩ := ihb ts1 (.cons sa ε) _ h2
      exact ⟨p1 ++ p2, by simp [exprLoopCaps, hl1, hl2], by rw [hp1, hp2, List.append_assoc]⟩
  | ite c a b ihc iha ihb =>
      intro ts ε r hr; simp only [evalExprR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨sc, wc, ts1⟩, h1, ⟨sa, wa, ts2⟩, h2, ⟨sb, wb, ts3⟩, h3, h4⟩ := hr
      obtain ⟨p1, hl1, hp1⟩ := ihc ts ε _ h1; obtain ⟨p2, hl2, hp2⟩ := iha ts1 ε _ h2
      obtain ⟨p3, hl3, hp3⟩ := ihb ts2 ε _ h3
      cases sc <;> (
        simp only [Option.some.injEq] at h4; subst h4
        exact ⟨p1 ++ p2 ++ p3, by simp [exprLoopCaps, hl1, hl2, hl3],
          by rw [hp1, hp2, hp3]; simp only [List.append_assoc]⟩)
  | caseOpt c a b ihc iha ihb =>
      intro ts ε r hr; simp only [evalExprR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨⟨tg, ae⟩, wc, ts1⟩, h1, ⟨sa, wa, ts2⟩, h2, ⟨sb, wb, ts3⟩, h3, h4⟩ := hr
      obtain ⟨p1, hl1, hp1⟩ := ihc ts ε _ h1; obtain ⟨p2, hl2, hp2⟩ := iha ts1 ε _ h2
      obtain ⟨p3, hl3, hp3⟩ := ihb ts2 (.cons ae ε) _ h3
      cases tg <;> (
        simp only [Option.some.injEq] at h4; subst h4
        exact ⟨p1 ++ p2 ++ p3, by simp [exprLoopCaps, hl1, hl2, hl3],
          by rw [hp1, hp2, hp3]; simp only [List.append_assoc]⟩)
  | caseSum c a b ihc iha ihb =>
      intro ts ε r hr; simp only [evalExprR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨⟨tg, al, ar⟩, wc, ts1⟩, h1, ⟨sa, wa, ts2⟩, h2, ⟨sb, wb, ts3⟩, h3, h4⟩ := hr
      obtain ⟨p1, hl1, hp1⟩ := ihc ts ε _ h1
      obtain ⟨p2, hl2, hp2⟩ := iha ts1 (.cons al ε) _ h2
      obtain ⟨p3, hl3, hp3⟩ := ihb ts2 (.cons ar ε) _ h3
      cases tg <;> (
        simp only [Option.some.injEq] at h4; subst h4
        exact ⟨p1 ++ p2 ++ p3, by simp [exprLoopCaps, hl1, hl2, hl3],
          by rw [hp1, hp2, hp3]; simp only [List.append_assoc]⟩)
  | tset c a b ihc iha ihb =>
      intro ts ε r hr; simp only [evalExprR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨sc, wc, ts1⟩, h1, ⟨sa, wa, ts2⟩, h2, ⟨sb, wb, ts3⟩, h3, h4⟩ := hr
      simp only [Option.some.injEq] at h4; subst h4
      obtain ⟨p1, hl1, hp1⟩ := ihc ts ε _ h1; obtain ⟨p2, hl2, hp2⟩ := iha ts1 ε _ h2
      obtain ⟨p3, hl3, hp3⟩ := ihb ts2 ε _ h3
      exact ⟨p1 ++ p2 ++ p3, by simp [exprLoopCaps, hl1, hl2, hl3],
        by rw [hp1, hp2, hp3]; simp only [List.append_assoc]⟩
  | appendL K a b iha ihb =>
      intro ts ε r hr; simp only [evalExprR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨tg, ts0⟩, hpop, ⟨⟨_, sa⟩, wa, ts1⟩, h1, ⟨⟨_, sb⟩, wb, ts2⟩, h2, h3⟩ := hr
      obtain rfl := popTag_eq hpop; simp only [Option.some.injEq] at h3; subst h3
      obtain ⟨p1, hl1, hp1⟩ := iha ts0 ε _ h1; obtain ⟨p2, hl2, hp2⟩ := ihb ts1 ε _ h2
      exact ⟨tg :: (p1 ++ p2), by simp [exprLoopCaps, hl1, hl2],
        by rw [hp1, hp2]; simp only [List.cons_append, List.append_assoc]⟩
  | findB K l p ihl ihp | anyB K l p ihl ihp | mapB K l p ihl ihp =>
      intro ts ε r hr; simp only [evalExprR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨tg, ts0⟩, hpop, ⟨⟨_, sl⟩, wl, ts1⟩, h1, ⟨sp, wp, ts2⟩, h2, _, _, h3⟩ := hr
      obtain rfl := popTag_eq hpop; simp only [Option.some.injEq] at h3; subst h3
      obtain ⟨p1, hl1, hp1⟩ := ihl ts0 ε _ h1
      obtain ⟨p2, hl2, hp2⟩ := ihp ts1 (.cons sl ε) _ h2
      exact ⟨tg :: (p1 ++ p2), by simp [exprLoopCaps, hl1, hl2],
        by rw [hp1, hp2]; simp only [List.cons_append, List.append_assoc]⟩
  | foldrB K l z f ihl ihz ihf =>
      intro ts ε r hr; simp only [evalExprR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨tg, ts0⟩, hpop, ⟨⟨_, sl⟩, wl, ts1⟩, h1, ⟨sz, wz, ts2⟩, h2,
        ⟨sf1, wf1, ts3⟩, h3, h4⟩ := hr
      obtain rfl := popTag_eq hpop
      obtain ⟨p1, hl1, hp1⟩ := ihl ts0 ε _ h1; obtain ⟨p2, hl2, hp2⟩ := ihz ts1 ε _ h2
      obtain ⟨p3, hl3, hp3⟩ := ihf ts2 (.cons sl (.cons sz ε)) _ h3
      have hts3 : r.2.2 = ts3 := by
        by_cases hle1 : RShp.le _ sf1 sz = true
        · rw [ite_eq_left hle1, Option.bind_eq_some_iff] at h4
          obtain ⟨_, _, h4⟩ := h4; cases h4; rfl
        · rw [ite_eq_right hle1] at h4; dsimp only at h4; rw [Option.bind_eq_some_iff] at h4
          obtain ⟨⟨sf2, _, _⟩, _, h5⟩ := h4
          by_cases hle2 : RShp.le _ sf2 (RShp.join _ sz sf1) = true
          · rw [ite_eq_left hle2, Option.bind_eq_some_iff] at h5
            obtain ⟨_, _, h5⟩ := h5; cases h5; rfl
          · rw [ite_eq_right hle2] at h5
            by_cases hnoI : (REnv.cons sl ε).noI = true
            · rw [ite_eq_left hnoI] at h5; dsimp only at h5; rw [Option.bind_eq_some_iff] at h5
              obtain ⟨⟨sf3, _, _⟩, _, h6⟩ := h5
              by_cases hle3 : RShp.leStep _ sf3 (RShp.bumpDiff _ sf2 (RShp.join _ sz sf1)) = true
              · rw [ite_eq_left hle3, Option.bind_eq_some_iff] at h6
                obtain ⟨_, _, h6⟩ := h6; cases h6; rfl
              · rw [ite_eq_right hle3] at h6; cases h6
            · rw [ite_eq_right hnoI] at h5; cases h5
      rw [hts3]
      exact ⟨tg :: (p1 ++ p2 ++ p3), by simp [exprLoopCaps, hl1, hl2, hl3],
        by rw [hp1, hp2, hp3]; simp only [List.cons_append, List.append_assoc]⟩

theorem autoExprRel_weaken {w : ℕ} {Γ t} {ε : AbsEnv pqBaseAbs Γ}
    {e : Expr pqAtomicOps Γ t} {U₁ U₂ : AbsVal pqBaseAbs t} {w₁ w₂ : ℕ}
    (h : AutoExprOKRel w sEnc pqBaseAbs (pqAuthEMF w).opX ε RelTrue e U₁ PostTrue w₁)
    (hle : AbsVal.Le pqBaseAbs t U₁ U₂) (hw : w₁ ≤ w₂) :
    AutoExprOKRel w sEnc pqBaseAbs (pqAuthEMF w).opX ε RelTrue e U₂ PostTrue w₂ := fun ρ hF hρ _ =>
  let ⟨fe, se, _, hwe⟩ := h ρ hF hρ trivial
  ⟨fe, AbsVal.sat_mono pqBaseAbs w t U₁ U₂ _ hle se, trivial, hwe.trans hw⟩

private theorem autoExprRel_foldrB_idx {w : ℕ}
    {Γ : List (_root_.ReductionDsl.Ty pqAtomicSig)} {t u : _root_.ReductionDsl.Ty pqAtomicSig}
    {ε : AbsEnv pqBaseAbs Γ} {K L wl wz wf wOut : ℕ}
    {l : Expr pqAtomicOps Γ (.list t)} {z : Expr pqAtomicOps Γ u}
    {f : Expr pqAtomicOps (t :: u :: Γ) u}
    {ae : AbsVal pqBaseAbs t} {az UOut : AbsVal pqBaseAbs u}
    (U : ℕ → AbsVal pqBaseAbs u) (hK : Fits w K)
    (hl : AutoExprOKRel w sEnc pqBaseAbs (pqAuthEMF w).opX ε RelTrue l (L, ae) PostTrue wl)
    (hz : AutoExprOKRel w sEnc pqBaseAbs (pqAuthEMF w).opX ε RelTrue z az PostTrue wz)
    (hzLe : AbsVal.Le pqBaseAbs u az (U 0))
    (hf : ∀ k, k < K →
      AutoExprOKRel w sEnc pqBaseAbs (pqAuthEMF w).opX (.cons ae (.cons (U k) ε))
        RelTrue f (U (k + 1)) PostTrue wf)
    (hout : ∀ m, m ≤ min K L → AbsVal.Le pqBaseAbs u (U m) UOut)
    (hw : wl + wz + min K L * wf ≤ wOut) :
    AutoExprOKRel w sEnc pqBaseAbs (pqAuthEMF w).opX ε RelTrue (.foldrB K l z f) UOut PostTrue
      wOut := fun ρ hF hρ _ => by
  obtain ⟨fl, sl, _, hwl⟩ := hl ρ hF hρ trivial
  obtain ⟨fz, sz, _, hwz⟩ := hz ρ hF hρ trivial
  have hvl := Computational.Proofs.WordRAM.Compile.Fits.exprFitsW_val w sEnc l ρ hF fl
  have hvz := Computational.Proofs.WordRAM.Compile.Fits.exprFitsW_val w sEnc z ρ hF fz
  have hStep : ∀ (ys : List t.denote), ys.length ≤ K →
      (∀ x ∈ ys, Computational.Proofs.WordRAM.Compile.Interface.ValFitsW w sEnc t x ∧
        AbsVal.Sat pqBaseAbs w t ae x) →
      (Computational.Proofs.WordRAM.Compile.Interface.ValFitsW w sEnc u
        (ys.foldr (fun y acc => f.eval (.cons y (.cons acc ρ))) (z.eval ρ)) ∧
       AbsVal.Sat pqBaseAbs w u (U ys.length)
         (ys.foldr (fun y acc => f.eval (.cons y (.cons acc ρ))) (z.eval ρ)) ∧
       Computational.Proofs.ReductionDsl.CostAlg.Work.foldrX
         (fun y acc => f.eval (.cons y (.cons acc ρ)))
         (fun y acc => Computational.Proofs.ReductionDsl.CostAlg.Work.exprWork
           (pqAuthEMF w).opX f (.cons y (.cons acc ρ))) ys (z.eval ρ) ≤ ys.length * wf) := by
    intro ys hyl hys
    induction ys with
    | nil => exact ⟨hvz, AbsVal.sat_mono pqBaseAbs w u az (U 0) _ hzLe sz, Nat.zero_le _⟩
    | cons x xs ih =>
        have hxlt : xs.length < K := by simp only [List.length_cons] at hyl; bound_solve
        obtain ⟨hvacc, hsacc, hwx⟩ := ih (Nat.le_of_lt hxlt)
          fun y hy => hys y (List.mem_cons_of_mem x hy)
        obtain ⟨hvx, hsx⟩ := hys x List.mem_cons_self
        let acc := xs.foldr (fun y a => f.eval (.cons y (.cons a ρ))) (z.eval ρ)
        obtain ⟨ff, sf, _, hwf⟩ := hf xs.length hxlt (.cons x (.cons acc ρ))
          ⟨hvx, hvacc, hF⟩ ⟨hsx, hsacc, hρ⟩ trivial
        refine ⟨Computational.Proofs.WordRAM.Compile.Fits.exprFitsW_val w sEnc f
          (.cons x (.cons acc ρ)) ⟨hvx, hvacc, hF⟩ ff, sf, ?_⟩
        dsimp only [acc] at hwf
        simp only [Computational.Proofs.ReductionDsl.CostAlg.Work.foldrX,
          List.length_cons, Nat.succ_mul]
        bound_solve
  have hTakeAll : ∀ x ∈ (l.eval ρ).take K,
      Computational.Proofs.WordRAM.Compile.Interface.ValFitsW w sEnc t x ∧
        AbsVal.Sat pqBaseAbs w t ae x :=
    fun x hx => ⟨hvl.2 x (List.mem_of_mem_take hx), sl.2 x (List.mem_of_mem_take hx)⟩
  have hTakeLen : ((l.eval ρ).take K).length ≤ min K L := by
    rw [List.length_take]; exact min_le_min (Nat.le_refl K) sl.1
  have hFull := hStep ((l.eval ρ).take K) (hTakeLen.trans (Nat.min_le_left _ _)) hTakeAll
  refine ⟨⟨hK, fl, fz, fun j x hx => ?_⟩,
    AbsVal.sat_mono pqBaseAbs w u _ UOut _ (hout _ hTakeLen) hFull.2.1, trivial, ?_⟩
  · have hmem : x ∈ (l.eval ρ).take K := List.mem_of_getElem? hx
    have hjlt : j < ((l.eval ρ).take K).length := (List.getElem?_eq_some_iff.1 hx).1
    have hdropLt : (((l.eval ρ).take K).drop (j + 1)).length < K := by
      rw [List.length_drop]; have := hTakeLen.trans (Nat.min_le_left _ _); bound_solve
    obtain ⟨hvacc, hsacc, _⟩ := hStep (((l.eval ρ).take K).drop (j + 1)) (Nat.le_of_lt hdropLt)
      fun y hy => hTakeAll y (List.mem_of_mem_drop hy)
    obtain ⟨hvx, hsx⟩ := hTakeAll x hmem
    let acc := (((l.eval ρ).take K).drop (j + 1)).foldr
      (fun y a => f.eval (.cons y (.cons a ρ))) (z.eval ρ)
    exact (hf _ hdropLt (.cons x (.cons acc ρ)) ⟨hvx, hvacc, hF⟩ ⟨hsx, hsacc, hρ⟩ trivial).1
  · dsimp only [Computational.Proofs.ReductionDsl.CostAlg.Work.exprWork]
    have hfx := hFull.2.2.trans (Nat.mul_le_mul_right wf hTakeLen); bound_solve

/-- **Soundness of `evalExprR`**: produces `AutoAbsIntV2.RelAbsDomain.AutoExprOKRel`. -/
private theorem evalExprR_sound_aux {w M N0 : ℕ} {F : AuthKindFuels} (litNat : Bool)
    (hc : RegimeCtx w M N0 F) :
    ∀ {Γ t} (e : Expr pqAtomicOps Γ t) (I : ℕ) (_ : I ≤ 10 * N0) (ts : List FuelTag) (ε : REnv Γ)
      (s : RShp t) (wp : WorkP) (rem : List FuelTag),
      evalExprR litNat ts ε e = some (s, wp, rem) →
      ExprNatLitsOk N0 e →
      ∀ pre, pre.length = (exprLoopCaps e).length → ts = pre ++ rem →
      CapsOk F (exprLoopCaps e) pre → TagsSmall N0 pre →
      AutoExprOKRel w sEnc pqBaseAbs (pqAuthEMF w).opX (ε.toAbsEnv M I N0) RelTrue e
        (RShp.toAbsVal M I N0 t s) PostTrue (wp.eval F M) := by
  intro Γ t e
  induction e with
  | var v =>
      intro I _ ts ε s wp rem hr _ _ _ _ _ _
      simp only [evalExprR, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl, rfl⟩ := hr
      rw [← REnv.get_toAbsEnv, WorkP.eval_zero]; exact autoExprRel_var v
  | unit =>
      intro I _ ts ε s wp rem hr _ _ _ _ _ _; cases s
      simp only [evalExprR, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨_, rfl, rfl⟩ := hr; rw [WorkP.eval_zero]; exact autoExprRel_unit
  | bool b =>
      intro I _ ts ε s wp rem hr _ _ _ _ _ _
      simp only [evalExprR, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl, rfl⟩ := hr; rw [WorkP.eval_zero]; exact autoExprRel_bool b
  | nat k =>
      intro I _ ts ε s wp rem hr hlit _ _ _ _ _
      simp only [evalExprR, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl, rfl⟩ := hr; rw [WorkP.eval_zero]
      refine autoExprRel_weaken (autoExprRel_nat k (lt_of_le_of_lt hlit hc.fits_N0)) ⟨?_, id⟩ le_rfl
      dsimp only [ExprNatLitsOk] at hlit
      cases litNat
      · exact show k ≤ 0 + 0 * I + 1 * N0 by bound_solve
      · change k ≤ (if k ≤ 1024 then NatB.const k else NatB.ofN).eval I N0
        split_ifs <;> simp only [NatB.const, NatB.ofN, NatB.eval] <;> bound_solve
  | none =>
      intro I _ ts ε s wp rem hr _ _ _ _ _ _
      simp only [evalExprR, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl, rfl⟩ := hr; rw [WorkP.eval_zero]
      exact autoExprRel_weaken autoExprRel_none
        ⟨OptTag.le_refl _, RShp.toAbsVal_bot_le M I N0 _⟩ le_rfl
  | nil =>
      intro I _ ts ε s wp rem hr _ _ _ _ _ _
      simp only [evalExprR, Option.some.injEq, Prod.mk.injEq] at hr
      obtain ⟨rfl, rfl, rfl⟩ := hr; rw [WorkP.eval_zero]
      exact autoExprRel_weaken autoExprRel_nil
        ⟨Nat.zero_le _, RShp.toAbsVal_bot_le M I N0 _⟩ le_rfl
  | divK k a iha =>
      intro I hIN ts ε s wp rem hr hlit pre hlen hts hcaps htsm
      exact autoExprRel_divK (lt_of_le_of_lt hlit.1 hc.fits_N0)
        (iha I hIN ts ε s wp rem hr hlit.2 pre hlen hts hcaps htsm) le_rfl
  | modK k a iha =>
      intro I hIN ts ε s wp rem hr hlit pre hlen hts hcaps htsm
      exact autoExprRel_modK (lt_of_le_of_lt hlit.1 hc.fits_N0)
        (iha I hIN ts ε s wp rem hr hlit.2 pre hlen hts hcaps htsm) le_rfl
  | tconst a iha =>
      intro I hIN ts ε s wp rem hr hlit pre hlen hts hcaps htsm
      exact autoExprRel_tconst (iha I hIN ts ε s wp rem hr hlit pre hlen hts hcaps htsm)
  | mulK k a iha =>
      intro I hIN ts ε s wp rem hr hlit pre hlen hts hcaps htsm
      simp only [evalExprR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨sa, wa, ts1⟩, h1, h2⟩ := hr; split_ifs at h2 with hf
      simp only [Option.some.injEq, Prod.mk.injEq] at h2; obtain ⟨rfl, rfl, rfl⟩ := h2
      have ha := iha I hIN ts ε sa wa ts1 h1 hlit.2 pre hlen hts hcaps htsm
      have hmulLe : k * sa.eval I N0 ≤ (sa.smul 1024).eval I N0 := by
        rw [← NatB.eval_smul]; exact Nat.mul_le_mul_right _ hlit.1
      have hFk : Fits w k :=
        lt_of_le_of_lt hlit.1 (lt_of_lt_of_le (by decide : 1024 < 2 ^ 64)
          (Nat.pow_le_pow_right (by decide) hc.hw64))
      have hFmul : Fits w (k * sa.eval I N0) :=
        lt_of_le_of_lt hmulLe (NatB.fits_of_fitsOk hc.hw64 hIN hc.hGlob hf)
      exact autoExprRel_weaken (autoExprRel_mulK hFk ha hFmul le_rfl) ⟨hmulLe, id⟩ le_rfl
  | not a iha =>
      intro I hIN ts ε s wp rem hr hlit pre hlen hts hcaps htsm
      simp only [evalExprR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨sa, wa, ts1⟩, h1, h2⟩ := hr; simp only [Option.some.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl, rfl⟩ := h2
      exact autoExprRel_not (iha I hIN ts ε sa wa ts1 h1 hlit pre hlen hts hcaps htsm)
  | fst a iha =>
      intro I hIN ts ε s wp rem hr hlit pre hlen hts hcaps htsm
      simp only [evalExprR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨⟨s1, s2⟩, wa, ts1⟩, h1, h2⟩ := hr
      simp only [Option.some.injEq, Prod.mk.injEq] at h2; obtain ⟨rfl, rfl, rfl⟩ := h2
      exact autoExprRel_fst (iha I hIN ts ε (s1, s2) wa ts1 h1 hlit pre hlen hts hcaps htsm)
  | snd a iha =>
      intro I hIN ts ε s wp rem hr hlit pre hlen hts hcaps htsm
      simp only [evalExprR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨⟨s1, s2⟩, wa, ts1⟩, h1, h2⟩ := hr
      simp only [Option.some.injEq, Prod.mk.injEq] at h2; obtain ⟨rfl, rfl, rfl⟩ := h2
      exact autoExprRel_snd (iha I hIN ts ε (s1, s2) wa ts1 h1 hlit pre hlen hts hcaps htsm)
  | inl a iha =>
      intro I hIN ts ε s wp rem hr hlit pre hlen hts hcaps htsm
      simp only [evalExprR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨sa, wa, ts1⟩, h1, h2⟩ := hr; simp only [Option.some.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl, rfl⟩ := h2
      exact autoExprRel_weaken
        (autoExprRel_inl (iha I hIN ts ε sa wa ts1 h1 hlit pre hlen hts hcaps htsm))
        ⟨SumTag.le_refl _, AbsVal.le_refl _ _ _, RShp.toAbsVal_bot_le M I N0 _⟩ le_rfl
  | inr a iha =>
      intro I hIN ts ε s wp rem hr hlit pre hlen hts hcaps htsm
      simp only [evalExprR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨sa, wa, ts1⟩, h1, h2⟩ := hr; simp only [Option.some.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl, rfl⟩ := h2
      exact autoExprRel_weaken
        (autoExprRel_inr (iha I hIN ts ε sa wa ts1 h1 hlit pre hlen hts hcaps htsm))
        ⟨SumTag.le_refl _, RShp.toAbsVal_bot_le M I N0 _, AbsVal.le_refl _ _ _⟩ le_rfl
  | some a iha =>
      intro I hIN ts ε s wp rem hr hlit pre hlen hts hcaps htsm
      simp only [evalExprR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨sa, wa, ts1⟩, h1, h2⟩ := hr; simp only [Option.some.injEq, Prod.mk.injEq] at h2
      obtain ⟨rfl, rfl, rfl⟩ := h2
      exact autoExprRel_some (iha I hIN ts ε sa wa ts1 h1 hlit pre hlen hts hcaps htsm)
  | len l ihl =>
      intro I hIN ts ε s wp rem hr hlit pre hlen hts hcaps htsm
      simp only [evalExprR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨⟨ll, sl⟩, wl, ts1⟩, h1, h2⟩ := hr
      simp only [Option.some.injEq, Prod.mk.injEq] at h2; obtain ⟨rfl, rfl, rfl⟩ := h2
      exact autoExprRel_len (ihl I hIN ts ε (ll, sl) wl ts1 h1 hlit pre hlen hts hcaps htsm)
  | add a b iha ihb =>
      intro I hIN ts ε s wp rem hr hlit pre _ hts hcaps htsm
      simp only [evalExprR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨sa, wa, ts1⟩, h1, ⟨sb, wb, ts2⟩, h2, h3⟩ := hr; split_ifs at h3 with hf
      simp only [Option.some.injEq, Prod.mk.injEq] at h3; obtain ⟨rfl, rfl, rfl⟩ := h3
      obtain ⟨p1, p2, ⟨hl1, hp1, hc1, hs1⟩, ⟨hl2, hp2, hc2, hs2⟩⟩ :=
        splitTags2 (evalExprR_tags_suffix litNat a ts ε _ h1)
          (evalExprR_tags_suffix litNat b ts1 ε _ h2) hts hcaps htsm
      have ha := iha I hIN ts ε sa wa ts1 h1 hlit.1 p1 hl1 hp1 hc1 hs1
      have hb := ihb I hIN ts1 ε sb wb ts2 h2 hlit.2 p2 hl2 hp2 hc2 hs2
      have hFsum : Fits w (sa.eval I N0 + sb.eval I N0) := by
        rw [NatB.eval_add]; exact NatB.fits_of_fitsOk hc.hw64 hIN hc.hGlob hf
      exact autoExprRel_weaken (autoExprRel_add ha hb hFsum (WorkP.eval_add F M wa wb).le)
        ⟨(NatB.eval_add I N0 sa sb).le, id⟩ le_rfl
  | sub a b iha ihb =>
      intro I hIN ts ε s wp rem hr hlit pre _ hts hcaps htsm
      simp only [evalExprR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨sa, wa, ts1⟩, h1, ⟨sb, wb, ts2⟩, h2, h3⟩ := hr
      simp only [Option.some.injEq, Prod.mk.injEq] at h3; obtain ⟨rfl, rfl, rfl⟩ := h3
      obtain ⟨p1, p2, ⟨hl1, hp1, hc1, hs1⟩, ⟨hl2, hp2, hc2, hs2⟩⟩ :=
        splitTags2 (evalExprR_tags_suffix litNat a ts ε _ h1)
          (evalExprR_tags_suffix litNat b ts1 ε _ h2) hts hcaps htsm
      exact autoExprRel_sub (iha I hIN ts ε sa wa ts1 h1 hlit.1 p1 hl1 hp1 hc1 hs1)
        (ihb I hIN ts1 ε sb wb ts2 h2 hlit.2 p2 hl2 hp2 hc2 hs2) (WorkP.eval_add F M wa wb).le
  | lt a b iha ihb =>
      intro I hIN ts ε s wp rem hr hlit pre _ hts hcaps htsm
      simp only [evalExprR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨sa, wa, ts1⟩, h1, ⟨sb, wb, ts2⟩, h2, h3⟩ := hr
      simp only [Option.some.injEq, Prod.mk.injEq] at h3; obtain ⟨rfl, rfl, rfl⟩ := h3
      obtain ⟨p1, p2, ⟨hl1, hp1, hc1, hs1⟩, ⟨hl2, hp2, hc2, hs2⟩⟩ :=
        splitTags2 (evalExprR_tags_suffix litNat a ts ε _ h1)
          (evalExprR_tags_suffix litNat b ts1 ε _ h2) hts hcaps htsm
      exact autoExprRel_lt (iha I hIN ts ε sa wa ts1 h1 hlit.1 p1 hl1 hp1 hc1 hs1)
        (ihb I hIN ts1 ε sb wb ts2 h2 hlit.2 p2 hl2 hp2 hc2 hs2) (WorkP.eval_add F M wa wb).le
  | eqN a b iha ihb =>
      intro I hIN ts ε s wp rem hr hlit pre _ hts hcaps htsm
      simp only [evalExprR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨sa, wa, ts1⟩, h1, ⟨sb, wb, ts2⟩, h2, h3⟩ := hr
      simp only [Option.some.injEq, Prod.mk.injEq] at h3; obtain ⟨rfl, rfl, rfl⟩ := h3
      obtain ⟨p1, p2, ⟨hl1, hp1, hc1, hs1⟩, ⟨hl2, hp2, hc2, hs2⟩⟩ :=
        splitTags2 (evalExprR_tags_suffix litNat a ts ε _ h1)
          (evalExprR_tags_suffix litNat b ts1 ε _ h2) hts hcaps htsm
      exact autoExprRel_eqN (iha I hIN ts ε sa wa ts1 h1 hlit.1 p1 hl1 hp1 hc1 hs1)
        (ihb I hIN ts1 ε sb wb ts2 h2 hlit.2 p2 hl2 hp2 hc2 hs2) (WorkP.eval_add F M wa wb).le
  | and a b iha ihb =>
      intro I hIN ts ε s wp rem hr hlit pre _ hts hcaps htsm
      simp only [evalExprR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨sa, wa, ts1⟩, h1, ⟨sb, wb, ts2⟩, h2, h3⟩ := hr
      simp only [Option.some.injEq, Prod.mk.injEq] at h3; obtain ⟨rfl, rfl, rfl⟩ := h3
      obtain ⟨p1, p2, ⟨hl1, hp1, hc1, hs1⟩, ⟨hl2, hp2, hc2, hs2⟩⟩ :=
        splitTags2 (evalExprR_tags_suffix litNat a ts ε _ h1)
          (evalExprR_tags_suffix litNat b ts1 ε _ h2) hts hcaps htsm
      exact autoExprRel_and (iha I hIN ts ε sa wa ts1 h1 hlit.1 p1 hl1 hp1 hc1 hs1)
        (ihb I hIN ts1 ε sb wb ts2 h2 hlit.2 p2 hl2 hp2 hc2 hs2) (WorkP.eval_add F M wa wb).le
  | pair a b iha ihb =>
      intro I hIN ts ε s wp rem hr hlit pre _ hts hcaps htsm
      simp only [evalExprR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨sa, wa, ts1⟩, h1, ⟨sb, wb, ts2⟩, h2, h3⟩ := hr
      simp only [Option.some.injEq, Prod.mk.injEq] at h3; obtain ⟨rfl, rfl, rfl⟩ := h3
      obtain ⟨p1, p2, ⟨hl1, hp1, hc1, hs1⟩, ⟨hl2, hp2, hc2, hs2⟩⟩ :=
        splitTags2 (evalExprR_tags_suffix litNat a ts ε _ h1)
          (evalExprR_tags_suffix litNat b ts1 ε _ h2) hts hcaps htsm
      exact autoExprRel_pair (iha I hIN ts ε sa wa ts1 h1 hlit.1 p1 hl1 hp1 hc1 hs1)
        (ihb I hIN ts1 ε sb wb ts2 h2 hlit.2 p2 hl2 hp2 hc2 hs2) (WorkP.eval_add F M wa wb).le
  | letE a b iha ihb =>
      intro I hIN ts ε s wp rem hr hlit pre _ hts hcaps htsm
      simp only [evalExprR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨sa, wa, ts1⟩, h1, ⟨sb, wb, ts2⟩, h2, h3⟩ := hr
      simp only [Option.some.injEq, Prod.mk.injEq] at h3; obtain ⟨rfl, rfl, rfl⟩ := h3
      obtain ⟨p1, p2, ⟨hl1, hp1, hc1, hs1⟩, ⟨hl2, hp2, hc2, hs2⟩⟩ :=
        splitTags2 (evalExprR_tags_suffix litNat a ts ε _ h1)
          (evalExprR_tags_suffix litNat b ts1 (.cons sa ε) _ h2) hts hcaps htsm
      have hb := ihb I hIN ts1 (.cons sa ε) sb wb ts2 h2 hlit.2 p2 hl2 hp2 hc2 hs2
      dsimp only [REnv.toAbsEnv] at hb
      exact autoExprRel_letE (P := PostTrue)
        (iha I hIN ts ε sa wa ts1 h1 hlit.1 p1 hl1 hp1 hc1 hs1)
        (fun _ _ _ _ _ _ => trivial) hb (WorkP.eval_add F M wa wb).le
  | take n l ihn ihl =>
      intro I hIN ts ε s wp rem hr hlit pre _ hts hcaps htsm
      simp only [evalExprR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨sn, wn, ts1⟩, h1, ⟨⟨ll, sl⟩, wl, ts2⟩, h2, h3⟩ := hr
      simp only [Option.some.injEq, Prod.mk.injEq] at h3; obtain ⟨rfl, rfl, rfl⟩ := h3
      obtain ⟨p1, p2, ⟨hl1, hp1, hc1, hs1⟩, ⟨hl2, hp2, hc2, hs2⟩⟩ :=
        splitTags2 (evalExprR_tags_suffix litNat n ts ε _ h1)
          (evalExprR_tags_suffix litNat l ts1 ε _ h2) hts hcaps htsm
      exact autoExprRel_weaken
        (autoExprRel_take (ihn I hIN ts ε sn wn ts1 h1 hlit.1 p1 hl1 hp1 hc1 hs1)
          (ihl I hIN ts1 ε (ll, sl) wl ts2 h2 hlit.2 p2 hl2 hp2 hc2 hs2)
          (WorkP.eval_add F M wn wl).le)
        ⟨Nat.min_le_right _ _, AbsVal.le_refl _ _ _⟩ le_rfl
  | tget m i ihm ihi =>
      intro I hIN ts ε s wp rem hr hlit pre _ hts hcaps htsm
      simp only [evalExprR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨sm, wm, ts1⟩, h1, ⟨si, wi, ts2⟩, h2, h3⟩ := hr
      simp only [Option.some.injEq, Prod.mk.injEq] at h3; obtain ⟨rfl, rfl, rfl⟩ := h3
      obtain ⟨p1, p2, ⟨hl1, hp1, hc1, hs1⟩, ⟨hl2, hp2, hc2, hs2⟩⟩ :=
        splitTags2 (evalExprR_tags_suffix litNat m ts ε _ h1)
          (evalExprR_tags_suffix litNat i ts1 ε _ h2) hts hcaps htsm
      exact autoExprRel_tget (ihm I hIN ts ε sm wm ts1 h1 hlit.1 p1 hl1 hp1 hc1 hs1)
        (ihi I hIN ts1 ε si wi ts2 h2 hlit.2 p2 hl2 hp2 hc2 hs2) (WorkP.eval_add F M wm wi).le
  | cons x l ihx ihl =>
      intro I hIN ts ε s wp rem hr hlit pre _ hts hcaps htsm
      simp only [evalExprR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨sx, wx, ts1⟩, h1, ⟨⟨ll, sl⟩, wl, ts2⟩, h2, h3⟩ := hr; split_ifs at h3 with hf
      simp only [Option.some.injEq, Prod.mk.injEq] at h3; obtain ⟨rfl, rfl, rfl⟩ := h3
      obtain ⟨p1, p2, ⟨hl1, hp1, hc1, hs1⟩, ⟨hl2, hp2, hc2, hs2⟩⟩ :=
        splitTags2 (evalExprR_tags_suffix litNat x ts ε _ h1)
          (evalExprR_tags_suffix litNat l ts1 ε _ h2) hts hcaps htsm
      have hx := ihx I hIN ts ε sx wx ts1 h1 hlit.1 p1 hl1 hp1 hc1 hs1
      have hlW := autoExprRel_weaken
        (ihl I hIN ts1 ε (ll, sl) wl ts2 h2 hlit.2 p2 hl2 hp2 hc2 hs2)
        (show AbsVal.Le pqBaseAbs (.list _) (RShp.toAbsVal M I N0 (.list _) (ll, sl))
          (ll.eval I N0, RShp.toAbsVal M I N0 _ (RShp.join _ sx sl)) from
          ⟨le_rfl, rshp_join_right hc.hM I N0 _ sx sl⟩) le_rfl
      have hEq1 : ll.eval I N0 + 1 = (ll.add (NatB.const 1)).eval I N0 := by
        simp only [NatB.add, NatB.const, NatB.eval, Nat.add_zero]; bound_solve
      have hF1 : Fits w (ll.eval I N0 + 1) := by
        rw [hEq1]; exact NatB.fits_of_fitsOk hc.hw64 hIN hc.hGlob hf
      exact autoExprRel_weaken
        (autoExprRel_cons_le hx hlW (rshp_join_left hc.hM I N0 _ sx sl) hF1
          (WorkP.eval_add F M wx wl).le)
        ⟨hEq1.le, AbsVal.le_refl _ _ _⟩ le_rfl
  | ite c a b ihc iha ihb =>
      intro I hIN ts ε s wp rem hr hlit pre _ hts hcaps htsm
      simp only [evalExprR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨sc, wc, ts1⟩, h1, ⟨sa, wa, ts2⟩, h2, ⟨sb, wb, ts3⟩, h3, h4⟩ := hr
      have hts3 : ts3 = rem := by
        cases sc <;> (simp only [Option.some.injEq, Prod.mk.injEq] at h4; exact h4.2.2)
      subst hts3
      obtain ⟨p1, p2, p3, ⟨hl1, hp1, hc1, hs1⟩, ⟨hl2, hp2, hc2, hs2⟩, ⟨hl3, hp3, hc3, hs3⟩⟩ :=
        splitTags3 (evalExprR_tags_suffix litNat c ts ε _ h1)
          (evalExprR_tags_suffix litNat a ts1 ε _ h2)
          (evalExprR_tags_suffix litNat b ts2 ε _ h3) hts hcaps htsm
      have hce := ihc I hIN ts ε sc wc ts1 h1 hlit.1 p1 hl1 hp1 hc1 hs1
      have hae := iha I hIN ts1 ε sa wa ts2 h2 hlit.2.1 p2 hl2 hp2 hc2 hs2
      have hbe := ihb I hIN ts2 ε sb wb ts3 h3 hlit.2.2 p3 hl3 hp3 hc3 hs3
      cases sc with
      | bot =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h4; obtain ⟨rfl, rfl, _⟩ := h4
          exact autoExprRel_ite_bot hce
      | tt | ff | top =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h4; obtain ⟨rfl, rfl, _⟩ := h4
          exact autoExprRel_weaken
            (autoExprRel_ite_join hce hae hbe rfl (work_join_left F M wc wa wb)
              (work_join_right F M wc wa wb))
            (RShp.toAbsVal_join_eq hc.hM I N0 _ sa sb) le_rfl
  | caseOpt e n sc ihe ihn ihs =>
      intro I hIN ts ε s wp rem hr hlit pre _ hts hcaps htsm
      simp only [evalExprR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨⟨tg, ae⟩, we, ts1⟩, h1, ⟨sn, wn, ts2⟩, h2, ⟨ss, ws, ts3⟩, h3, h4⟩ := hr
      have hts3 : ts3 = rem := by
        cases tg <;> (simp only [Option.some.injEq, Prod.mk.injEq] at h4; exact h4.2.2)
      subst hts3
      obtain ⟨p1, p2, p3, ⟨hl1, hp1, hc1, hs1⟩, ⟨hl2, hp2, hc2, hs2⟩, ⟨hl3, hp3, hc3, hs3⟩⟩ :=
        splitTags3 (evalExprR_tags_suffix litNat e ts ε _ h1)
          (evalExprR_tags_suffix litNat n ts1 ε _ h2)
          (evalExprR_tags_suffix litNat sc ts2 (.cons ae ε) _ h3) hts hcaps htsm
      have hee := ihe I hIN ts ε (tg, ae) we ts1 h1 hlit.1 p1 hl1 hp1 hc1 hs1
      have hne := ihn I hIN ts1 ε sn wn ts2 h2 hlit.2.1 p2 hl2 hp2 hc2 hs2
      have hse := ihs I hIN ts2 (.cons ae ε) ss ws ts3 h3 hlit.2.2 p3 hl3 hp3 hc3 hs3
      cases tg with
      | bot =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h4; obtain ⟨rfl, rfl, _⟩ := h4
          exact autoExprRel_caseOpt_bot hee
      | none =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h4; obtain ⟨rfl, rfl, _⟩ := h4
          exact autoExprRel_caseOpt_none hee hne (WorkP.eval_add F M we wn).le
      | some =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h4; obtain ⟨rfl, rfl, _⟩ := h4
          dsimp only [REnv.toAbsEnv] at hse
          exact autoExprRel_caseOpt_some (P := PostTrue) hee (fun _ _ _ _ _ _ _ _ => trivial) hse
            (WorkP.eval_add F M we ws).le
      | any =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h4; obtain ⟨rfl, rfl, _⟩ := h4
          exact autoExprRel_weaken
            (autoExprRel_caseOpt_join hee hne hse rfl (work_join_left F M we wn ws)
              (work_join_right F M we wn ws))
            (RShp.toAbsVal_join_eq hc.hM I N0 _ sn ss) le_rfl
  | caseSum e l rc ihe ihl ihr =>
      intro I hIN ts ε s wp rem hr hlit pre _ hts hcaps htsm
      simp only [evalExprR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨⟨tg, al, ar⟩, we, ts1⟩, h1, ⟨sl, wl, ts2⟩, h2, ⟨sr, wr, ts3⟩, h3, h4⟩ := hr
      have hts3 : ts3 = rem := by
        cases tg <;> (simp only [Option.some.injEq, Prod.mk.injEq] at h4; exact h4.2.2)
      subst hts3
      obtain ⟨p1, p2, p3, ⟨hl1, hp1, hc1, hs1⟩, ⟨hl2, hp2, hc2, hs2⟩, ⟨hl3, hp3, hc3, hs3⟩⟩ :=
        splitTags3 (evalExprR_tags_suffix litNat e ts ε _ h1)
          (evalExprR_tags_suffix litNat l ts1 (.cons al ε) _ h2)
          (evalExprR_tags_suffix litNat rc ts2 (.cons ar ε) _ h3) hts hcaps htsm
      have hee := ihe I hIN ts ε (tg, al, ar) we ts1 h1 hlit.1 p1 hl1 hp1 hc1 hs1
      have hle := ihl I hIN ts1 (.cons al ε) sl wl ts2 h2 hlit.2.1 p2 hl2 hp2 hc2 hs2
      have hre := ihr I hIN ts2 (.cons ar ε) sr wr ts3 h3 hlit.2.2 p3 hl3 hp3 hc3 hs3
      cases tg with
      | bot =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h4; obtain ⟨rfl, rfl, _⟩ := h4
          exact autoExprRel_caseSum_bot hee
      | inl =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h4; obtain ⟨rfl, rfl, _⟩ := h4
          dsimp only [REnv.toAbsEnv] at hle
          exact autoExprRel_caseSum_inl (P := PostTrue) hee (fun _ _ _ _ _ _ _ _ => trivial) hle
            (WorkP.eval_add F M we wl).le
      | inr =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h4; obtain ⟨rfl, rfl, _⟩ := h4
          dsimp only [REnv.toAbsEnv] at hre
          exact autoExprRel_caseSum_inr (P := PostTrue) hee (fun _ _ _ _ _ _ _ _ => trivial) hre
            (WorkP.eval_add F M we wr).le
      | any =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h4; obtain ⟨rfl, rfl, _⟩ := h4
          exact autoExprRel_weaken
            (autoExprRel_caseSum_join hee hle hre rfl (work_join_left F M we wl wr)
              (work_join_right F M we wl wr))
            (RShp.toAbsVal_join_eq hc.hM I N0 _ sl sr) le_rfl
  | tset m i v ihm ihi ihv =>
      intro I hIN ts ε s wp rem hr hlit pre _ hts hcaps htsm
      simp only [evalExprR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨sm, wm, ts1⟩, h1, ⟨si, wi, ts2⟩, h2, ⟨sv, wv, ts3⟩, h3, h4⟩ := hr
      simp only [Option.some.injEq, Prod.mk.injEq] at h4; obtain ⟨rfl, rfl, rfl⟩ := h4
      obtain ⟨p1, p2, p3, ⟨hl1, hp1, hc1, hs1⟩, ⟨hl2, hp2, hc2, hs2⟩, ⟨hl3, hp3, hc3, hs3⟩⟩ :=
        splitTags3 (evalExprR_tags_suffix litNat m ts ε _ h1)
          (evalExprR_tags_suffix litNat i ts1 ε _ h2)
          (evalExprR_tags_suffix litNat v ts2 ε _ h3) hts hcaps htsm
      have hmW := autoExprRel_weaken (ihm I hIN ts ε sm wm ts1 h1 hlit.1 p1 hl1 hp1 hc1 hs1)
        (rshp_join_left hc.hM I N0 _ sm sv) le_rfl
      have hi := ihi I hIN ts1 ε si wi ts2 h2 hlit.2.1 p2 hl2 hp2 hc2 hs2
      have hv := ihv I hIN ts2 ε sv wv ts3 h3 hlit.2.2 p3 hl3 hp3 hc3 hs3
      have hw : wm.eval F M + wi.eval F M + wv.eval F M ≤ ((wm.add wi).add wv).eval F M := by
        rw [← WorkP.eval_add, ← WorkP.eval_add]
      exact autoExprRel_tset_le hmW hi hv (rshp_join_right hc.hM I N0 _ sm sv) hw
  | op o a iha =>
      intro I hIN ts ε s wp rem hr hlit pre hlen hts hcaps htsm
      simp only [evalExprR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨sa, wa, ts1⟩, h1, ⟨s', wo⟩, hop, h2⟩ := hr
      simp only [Option.some.injEq, Prod.mk.injEq] at h2; obtain ⟨rfl, rfl, rfl⟩ := h2
      have ha := iha I hIN ts ε sa wa ts1 h1 hlit pre hlen hts hcaps htsm
      unfold pqOpEval at hop; split_ifs at hop with hB
      simp only [bind, Option.bind_eq_some_iff] at hop
      obtain ⟨so, hout, hop2⟩ := hop; split_ifs at hop2 with hcap
      simp only [Option.bind_eq_some_iff] at hop2
      obtain ⟨ia, hia, ib, hib, wop, hwk, hop3⟩ := hop2; split_ifs at hop3 with hiof
      simp only [Option.some.injEq, Prod.mk.injEq] at hop3; obtain ⟨rfl, rfl⟩ := hop3
      simp only [Bool.and_eq_true] at hiof
      intro ρ hF hρ _
      obtain ⟨fa, sa_sat, _, hwa⟩ := ha ρ hF hρ trivial
      have hva := Computational.Proofs.WordRAM.Compile.Fits.exprFitsW_val w sEnc a ρ hF fa
      have hsat' := pqOpOut_ok hc.hw192 hc.hM o sa so hout (a.eval ρ) hva sa_sat
      have hcap' := RShp.toAbsVal_caps hc.hw64 hc.hM hIN hc.hGlob _ so hcap
      have hfit' := Computational.Proofs.WordRAM.Compile.Auto.AbsDomain.valFitsW_of_sat
        pqBaseAbs w _ _ _ hcap' hsat'
      have hio1 := ioCapR_ok hc.hw192 _ sa ia (a.eval ρ) hia hva sa_sat
      have hio2 := ioCapR_ok hc.hw192 _ so ib (pqAtomicOps.eval o (a.eval ρ)) hib hfit' hsat'
      have hia_le := LinB.eval_le_of_fitsOk hc.hM hiof.1
      have hib_le := LinB.eval_le_of_fitsOk hc.hM hiof.2
      have hIoFits : Fits w (opFitsK * w * (pqAtomicOps.ioW o (a.eval ρ) + 1)) := by
        have hioW : pqAtomicOps.ioW o (a.eval ρ) ≤ 2 ^ 25 + 2 ^ 25 := by
          dsimp only [Ops.ioW, pqAtomicOps]; bound_solve
        have h1 : opFitsK * w * (pqAtomicOps.ioW o (a.eval ρ) + 1) < 2 ^ 64 := by
          have := Nat.mul_le_mul (Nat.mul_le_mul_left opFitsK hc.hw192) (Nat.add_le_add_right hioW 1)
          unfold opFitsK at this ⊢; bound_solve
        exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by decide) hc.hw64)
      have hWop := pqOpWork_ok (F := F) hc.hw64 hc.hw192 o hB sa so wop hwk
        (a.eval ρ) hva hfit' sa_sat hsat'
      refine ⟨⟨fa, hfit', hIoFits⟩, hsat', trivial, ?_⟩
      dsimp only [Computational.Proofs.ReductionDsl.CostAlg.Work.exprWork]
      rw [← WorkP.eval_add]; bound_solve
  | appendL K a b iha ihb =>
      intro I hIN ts ε s wp rem hr hlit pre hlen hts hcaps htsm
      simp only [evalExprR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨tg, ts0⟩, hpop, ⟨⟨la, sa⟩, wa, ts1⟩, h1, ⟨⟨lb, sb⟩, wb, ts2⟩, h2, h3⟩ := hr
      obtain rfl := popTag_eq hpop
      simp only [Option.some.injEq, Prod.mk.injEq] at h3; obtain ⟨rfl, rfl, rfl⟩ := h3
      cases pre with
      | nil => simp [exprLoopCaps] at hlen
      | cons t pre' =>
          simp only [List.cons_append, List.cons.injEq] at hts; obtain ⟨rfl, hts'⟩ := hts
          obtain ⟨p1, p2, ⟨hl1, hp1, hc1, hs1⟩, ⟨hl2, hp2, hc2, hs2⟩⟩ :=
            splitTags2 (evalExprR_tags_suffix litNat a ts0 ε _ h1)
              (evalExprR_tags_suffix litNat b ts1 ε _ h2) hts' hcaps.2 htsm.2
          have ha := iha I hIN ts0 ε (la, sa) wa ts1 h1 hlit.1 p1 hl1 hp1 hc1 hs1
          have hb := ihb I hIN ts1 ε (lb, sb) wb ts2 h2 hlit.2 p2 hl2 hp2 hc2 hs2
          exact autoExprRel_weaken
            (autoExprRel_appendL_le (hc.fits_tag hcaps.1 htsm.1) ha hb
              (rshp_join_left hc.hM I N0 _ sa sb) (rshp_join_right hc.hM I N0 _ sa sb)
              (WorkP.eval_add F M wa wb).le)
            ⟨(Nat.min_le_left _ _).trans (hc.eval_le_toNatB hcaps.1), AbsVal.le_refl _ _ _⟩ le_rfl
  | findB K l p ihl ihp | anyB K l p ihl ihp | mapB K l p ihl ihp =>
      intro I hIN ts ε s wp rem hr hlit pre hlen hts hcaps htsm
      simp only [evalExprR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨tg, ts0⟩, hpop, ⟨⟨ll, sl⟩, wl, ts1⟩, h1, ⟨sp, wp', ts2⟩, h2, wt, hmt, h3⟩ := hr
      obtain rfl := popTag_eq hpop
      simp only [Option.some.injEq, Prod.mk.injEq] at h3; obtain ⟨rfl, rfl, rfl⟩ := h3
      cases pre with
      | nil => simp [exprLoopCaps] at hlen
      | cons t pre' =>
          simp only [List.cons_append, List.cons.injEq] at hts; obtain ⟨rfl, hts'⟩ := hts
          obtain ⟨p1, p2, ⟨hl1, hp1, hc1, hs1⟩, ⟨hl2, hp2, hc2, hs2⟩⟩ :=
            splitTags2 (evalExprR_tags_suffix litNat l ts0 ε _ h1)
              (evalExprR_tags_suffix litNat p ts1 (.cons sl ε) _ h2) hts' hcaps.2 htsm.2
          have hl := ihl I hIN ts0 ε (ll, sl) wl ts1 h1 hlit.1 p1 hl1 hp1 hc1 hs1
          have hp := ihp I hIN ts1 (.cons sl ε) sp wp' ts2 h2 hlit.2 p2 hl2 hp2 hc2 hs2
          have hFK := hc.fits_tag hcaps.1 htsm.1
          have hw := work_mul_le (M := M) (L := ll.eval I N0) (wl := wl) hcaps.1 hmt
          first
          | exact autoExprRel_findB hFK hl hp hw
          | exact autoExprRel_anyB hFK hl hp hw
          | exact autoExprRel_weaken (autoExprRel_mapB hFK hl hp hw)
              ⟨Nat.min_le_right _ _, AbsVal.le_refl _ _ _⟩ le_rfl
  | foldrB K l z f ihl ihz ihf =>
      intro I hIN ts ε s wp rem hr hlit pre hlen hts hcaps htsm
      simp only [evalExprR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨tg, ts0⟩, hpop, ⟨⟨ll, sl⟩, wl, ts1⟩, h1, ⟨sz, wz, ts2⟩, h2,
        ⟨sf1, wf1, ts3⟩, h3, h4⟩ := hr
      obtain rfl := popTag_eq hpop
      have hts3 : ts3 = rem := by
        by_cases hle1 : RShp.le _ sf1 sz = true
        · rw [ite_eq_left hle1, Option.bind_eq_some_iff] at h4
          obtain ⟨_, _, h4⟩ := h4; cases h4; rfl
        · rw [ite_eq_right hle1] at h4; dsimp only at h4; rw [Option.bind_eq_some_iff] at h4
          obtain ⟨⟨sf2, _, _⟩, _, h5⟩ := h4
          by_cases hle2 : RShp.le _ sf2 (RShp.join _ sz sf1) = true
          · rw [ite_eq_left hle2, Option.bind_eq_some_iff] at h5
            obtain ⟨_, _, h5⟩ := h5; cases h5; rfl
          · rw [ite_eq_right hle2] at h5
            by_cases hnoI : (REnv.cons sl ε).noI = true
            · rw [ite_eq_left hnoI] at h5; dsimp only at h5; rw [Option.bind_eq_some_iff] at h5
              obtain ⟨⟨sf3, _, _⟩, _, h6⟩ := h5
              by_cases hle3 : RShp.leStep _ sf3 (RShp.bumpDiff _ sf2 (RShp.join _ sz sf1)) = true
              · rw [ite_eq_left hle3, Option.bind_eq_some_iff] at h6
                obtain ⟨_, _, h6⟩ := h6; cases h6; rfl
              · rw [ite_eq_right hle3] at h6; cases h6
            · rw [ite_eq_right hnoI] at h5; cases h5
      subst hts3
      cases pre with
      | nil => simp [exprLoopCaps] at hlen
      | cons t pre' =>
          simp only [List.cons_append, List.cons.injEq] at hts; obtain ⟨rfl, hts'⟩ := hts
          obtain ⟨p1, p2, p3, ⟨hl1, hp1, hc1, hs1⟩, ⟨hl2, hp2, hc2, hs2⟩, ⟨hl3, hp3, hc3, hs3⟩⟩ :=
            splitTags3 (evalExprR_tags_suffix litNat l ts0 ε _ h1)
              (evalExprR_tags_suffix litNat z ts1 ε _ h2)
              (evalExprR_tags_suffix litNat f ts2 (.cons sl (.cons sz ε)) _ h3) hts' hcaps.2 htsm.2
          have hl := ihl I hIN ts0 ε (ll, sl) wl ts1 h1 hlit.1 p1 hl1 hp1 hc1 hs1
          have hz := ihz I hIN ts1 ε sz wz ts2 h2 hlit.2.1 p2 hl2 hp2 hc2 hs2
          have hFK := hc.fits_tag hcaps.1 htsm.1
          have hwfLe : ∀ {wf wt}, WorkP.mulTag tg wf = some wt →
              wl.eval F M + wz.eval F M + min K (ll.eval I N0) * wf.eval F M ≤
                ((wl.add wz).add wt).eval F M := fun hmt => by
            rw [WorkP.eval_add]; exact work_mul_le hcaps.1 hmt
          by_cases hle1 : RShp.le _ sf1 sz = true
          · rw [ite_eq_left hle1, Option.bind_eq_some_iff] at h4
            obtain ⟨wt, hmt, h4⟩ := h4
            simp only [Option.some.injEq, Prod.mk.injEq] at h4; obtain ⟨rfl, rfl, _⟩ := h4
            have hf := autoExprRel_weaken
              (ihf I hIN ts2 (.cons sl (.cons sz ε)) sf1 wf1 ts3 h3 hlit.2.2 p3 hl3 hp3 hc3 hs3)
              (RShp.toAbsVal_le _ sf1 sz hle1) le_rfl
            exact autoExprRel_foldrB_inv hFK hl hz (AbsVal.le_refl _ _ _)
              (fun _ _ _ _ _ _ => trivial) (fun ρ' hF' hρ' _ => hf ρ' hF' hρ' trivial) (hwfLe hmt)
          · rw [ite_eq_right hle1] at h4; dsimp only at h4; rw [Option.bind_eq_some_iff] at h4
            obtain ⟨⟨sf2, wf2, ts4⟩, h3', h5⟩ := h4
            by_cases hle2 : RShp.le _ sf2 (RShp.join _ sz sf1) = true
            · rw [ite_eq_left hle2, Option.bind_eq_some_iff] at h5
              obtain ⟨wt, hmt, h5⟩ := h5
              simp only [Option.some.injEq, Prod.mk.injEq] at h5; obtain ⟨rfl, rfl, _⟩ := h5
              obtain ⟨p3', hl3', hp3'⟩ := evalExprR_tags_suffix litNat f ts2
                (.cons sl (.cons (RShp.join _ sz sf1) ε)) _ h3'
              obtain ⟨rfl, rfl⟩ := List.append_inj (hp3'.symm.trans hp3) (hl3'.trans hl3.symm)
              have hf := autoExprRel_weaken
                (ihf I hIN ts2 (.cons sl (.cons (RShp.join _ sz sf1) ε)) sf2 wf2 ts4 h3'
                  hlit.2.2 p3' hl3' hp3' hc3 hs3)
                (RShp.toAbsVal_le _ sf2 _ hle2) le_rfl
              exact autoExprRel_foldrB_inv hFK hl hz (rshp_join_left hc.hM I N0 _ sz sf1)
                (fun _ _ _ _ _ _ => trivial) (fun ρ' hF' hρ' _ => hf ρ' hF' hρ' trivial)
                (hwfLe hmt)
            · rw [ite_eq_right hle2] at h5
              by_cases hnoI : (REnv.cons sl ε).noI = true
              · rw [ite_eq_left hnoI] at h5; dsimp only at h5; rw [Option.bind_eq_some_iff] at h5
                obtain ⟨⟨sf3, wf3, ts4'⟩, h4', h6⟩ := h5
                by_cases hle3 : RShp.leStep _ sf3 (RShp.bumpDiff _ sf2 (RShp.join _ sz sf1)) = true
                · rw [ite_eq_left hle3, Option.bind_eq_some_iff] at h6
                  obtain ⟨wt, hmt, h6⟩ := h6
                  simp only [Option.some.injEq, Prod.mk.injEq] at h6; obtain ⟨rfl, rfl, _⟩ := h6
                  let invI := RShp.bumpDiff _ sf2 (RShp.join _ sz sf1)
                  obtain ⟨p4', hl4', hp4'⟩ := evalExprR_tags_suffix litNat f ts2
                    (.cons sl (.cons invI ε)) _ h4'
                  obtain ⟨rfl, rfl⟩ := List.append_inj (hp3.symm.trans hp4') (hl3.trans hl4'.symm)
                  have hKN := hc.tag_le_10N0 hcaps.1 htsm.1
                  simp only [REnv.noI, Bool.and_eq_true] at hnoI
                  have hz0 := ihz 0 (Nat.zero_le _) ts1 ε sz wz ts2 h2 hlit.2.1 p2 hl2 hp2 hc2 hs2
                  rw [REnv.toAbsEnv_noI_eq (I₁ := 0) (I₂ := I) ε hnoI.2] at hz0
                  have hzLe := AbsVal.le_trans _ _ _ _ _ (rshp_join_left hc.hM 0 N0 _ sz sf1)
                    (RShp.toAbsVal_bumpDiff_zero M N0 _ sf2 _)
                  have hbody : ∀ k, k < K →
                      AutoExprOKRel w sEnc pqBaseAbs (pqAuthEMF w).opX
                        (.cons (RShp.toAbsVal M I N0 _ sl)
                          (.cons (RShp.toAbsVal M k N0 _ invI) (ε.toAbsEnv M I N0)))
                        RelTrue f (RShp.toAbsVal M (k + 1) N0 _ invI) PostTrue (wf3.eval F M) := by
                    intro k hk
                    have hfk := autoExprRel_weaken
                      (ihf k ((Nat.le_of_lt hk).trans hKN) ts2 (.cons sl (.cons invI ε))
                        sf3 wf3 ts3 h4' hlit.2.2 p3 hl3 hp3 hc3 hs3)
                      (RShp.toAbsVal_leStep _ sf3 invI hle3) le_rfl
                    dsimp only [REnv.toAbsEnv] at hfk
                    rw [REnv.shp_noI_eq (I₁ := k) (I₂ := I) _ sl hnoI.1,
                      REnv.toAbsEnv_noI_eq (I₁ := k) (I₂ := I) ε hnoI.2] at hfk
                    exact hfk
                  exact autoExprRel_foldrB_idx (fun k => RShp.toAbsVal M k N0 _ invI) hFK hl hz0 hzLe
                    hbody (fun m hm => RShp.toAbsVal_collapseI hc.hOn hc.hRo hc.hCap tg
                      ((hm.trans (Nat.min_le_left _ _)).trans hcaps.1) I _ invI) (hwfLe hmt)
                · rw [ite_eq_right hle3] at h6; cases h6
              · rw [ite_eq_right hnoI] at h5; cases h5

/-- **Soundness of `evalExprR`**: produces `AutoAbsIntV2.RelAbsDomain.AutoExprOKRel`. -/
theorem evalExprR_sound {w M I N0 : ℕ} {F : AuthKindFuels} (litNat : Bool)
    (hc : RegimeCtx w M N0 F) (hIN : I ≤ 10 * N0) :
    ∀ {Γ t} (e : Expr pqAtomicOps Γ t) (ts : List FuelTag) (ε : REnv Γ)
      (s : RShp t) (wp : WorkP) (rem : List FuelTag),
      evalExprR litNat ts ε e = some (s, wp, rem) →
      ExprNatLitsOk N0 e →
      ∀ pre, pre.length = (exprLoopCaps e).length → ts = pre ++ rem →
      CapsOk F (exprLoopCaps e) pre → TagsSmall N0 pre →
      AutoExprOKRel w sEnc pqBaseAbs (pqAuthEMF w).opX (ε.toAbsEnv M I N0) RelTrue e
        (RShp.toAbsVal M I N0 t s) PostTrue (wp.eval F M) :=
  fun e => evalExprR_sound_aux litNat hc e I hIN

end ExprEval

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeExpr
