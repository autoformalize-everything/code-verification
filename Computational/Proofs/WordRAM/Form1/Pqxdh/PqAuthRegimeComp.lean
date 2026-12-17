/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

-- proof-setup: allow-public-import (`evalExprR`, `RegimeCtx`, `CapsOk`, `TagsSmall` in exported signatures)
public import Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeExpr
import Computational.Proofs.WordRAM.Compile.Fits
import Computational.Proofs.WordRAM.Compile.GsuppFits
import ProofLib.Solvers

/-!
# Interface-Parametric Reflective `Comp` Evaluator & `AutoOKRel` Soundness (`PqAuthRegimeComp`)

Untrusted, proof-side only (`Computational/Proofs/WordRAM/Form1/Pqxdh/`, `std3` axioms only).
Defines `RIfHooks`, `RIfHooksSound`, `evalCompR`, and `evalCompR_sound` discharging
`AutoAbsIntV2.RelAbsDomain.AutoOKRel` across all 13 `ReductionDsl.Comp` constructors, including
step-indexed `iter` and `foldM` invariants via `NatB.aI`.
-/

public section

set_option autoImplicit false

namespace Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeComp

open OracleComp OracleSpec
open _root_.ReductionDsl (Comp Iface pqAtomicOps pqAtomicSig)
open Computational.Proofs.SignalPqxdh.Security.ReductionDsl.KindSplit.AuthCoreK (AuthKindFuels)
open Computational.Proofs.WordRAM.Compile.Auto.AbsDomain (AbsEnv AbsVal BoolAbs)
open Computational.Proofs.WordRAM.Compile.Auto.AbsShape (envTl)
open Computational.Proofs.WordRAM.Compile.AutoAbsIntV2.RelAbsDomain (AutoOKRel PostTrue RelTrue
  autoOKRelAcc_anyM_acc autoOKRelAcc_bind_val autoOKRelAcc_caseOpt_acc autoOKRelAcc_caseOpt_bot
  autoOKRelAcc_caseOpt_none_acc autoOKRelAcc_caseOpt_some_acc autoOKRelAcc_caseSum_acc
  autoOKRelAcc_caseSum_bot autoOKRelAcc_caseSum_inl_acc autoOKRelAcc_caseSum_inr_acc
  autoOKRelAcc_consumeFirstM_acc autoOKRelAcc_findM_acc autoOKRelAcc_foldM_const_acc
  autoOKRelAcc_foldM_idx_acc autoOKRelAcc_ite_acc autoOKRelAcc_ite_bot autoOKRelAcc_ite_ff_acc
  autoOKRelAcc_ite_tt_acc autoOKRelAcc_iter_const_acc autoOKRelAcc_iter_idx_acc
  autoOKRelAcc_mapM_acc autoOKRelAcc_of_autoOKRel autoOKRelAcc_ret autoOKRel_of_acc)
open Computational.Proofs.WordRAM.Compile.DynSites (SiteD dynX)
open Computational.Proofs.WordRAM.Compile.Interface (AnsPred ValFitsW)
open Computational.Proofs.WordRAM.Compile.MacroWord.Ser (sEnc)
open Computational.Proofs.WordRAM.Compile.PqAuthMFTable (pqAuthEMF)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeDomain (FuelTag REnv RShp WorkP
  pqBaseAbs)
open Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeExpr (CapsOk ExprNatLitsOk RegimeCtx
  TagsSmall autoExprRel_weaken evalExprR evalExprR_sound evalExprR_tags_suffix exprLoopCaps popTag
  popTag_eq rshp_join_left rshp_join_right splitTags2 splitTags3 work_join_left work_join_right
  work_mul_le)

/-! ## §4. Interface-Parametric Reflective `Comp` Evaluator & `AutoOKRel` Soundness -/

section CompEval

variable {ι : Type} {T : OracleSpec ι} (I : Iface pqAtomicSig T)

/-- Interface hooks for `evalCompR` (samplers & queries). -/
structure RIfHooks where
  smpEval : (s : I.smp.Samp) → RShp (I.smp.sDom s) → Option (RShp (I.smp.sTy s) × WorkP)
  qryEval : (g : I.Tag) → RShp (I.dom g) → Option (RShp (I.cod g) × WorkP)

/-- Soundness of `RIfHooks` against `(A, Q, W)` at `(w, M, N0, F)`. -/
structure RIfHooksSound (H : RIfHooks I) (w M N0 : ℕ) (F : AuthKindFuels)
    (A : AnsPred I) (Q : ∀ g : I.Tag, (I.dom g).denote → Prop)
    (W : SiteD pqAtomicOps I) (sOk : I.smp.Samp → Prop := fun _ => True) : Prop where
  smpOk : ∀ (s : I.smp.Samp) (a : RShp (I.smp.sDom s)) (out : RShp (I.smp.sTy s)) (wp : WorkP)
    (idx : ℕ), idx ≤ 10 * N0 → sOk s → H.smpEval s a = some (out, wp) →
    ∀ x, ValFitsW w sEnc (I.smp.sDom s) x →
      AbsVal.Sat pqBaseAbs w (I.smp.sDom s) (RShp.toAbsVal M idx N0 _ a) x →
      RShp.capsOk _ out = true ∧
      (∀ y ∈ support (I.smp.samp s x),
        AbsVal.Sat pqBaseAbs w (I.smp.sTy s) (RShp.toAbsVal M idx N0 _ out) y) ∧
      W.s s x ≤ wp.eval F M
  qryOk : ∀ (g : I.Tag) (a : RShp (I.dom g)) (out : RShp (I.cod g)) (wp : WorkP)
    (idx : ℕ), idx ≤ 10 * N0 → H.qryEval g a = some (out, wp) →
    ∀ x, ValFitsW w sEnc (I.dom g) x →
      AbsVal.Sat pqBaseAbs w (I.dom g) (RShp.toAbsVal M idx N0 _ a) x →
      RShp.capsOk _ out = true ∧
      Q g x ∧
      (∀ y, A g x y → AbsVal.Sat pqBaseAbs w (I.cod g) (RShp.toAbsVal M idx N0 _ out) y) ∧
      W.q g x ≤ wp.eval F M

/-- Preorder list of loop caps in a `Comp`. -/
@[expose] def compLoopCaps : ∀ {Γ t}, Comp pqAtomicOps I Γ t → List ℕ
  | _, _, .ret e | _, _, .sample _ e | _, _, .query _ e => exprLoopCaps e
  | _, _, .bind c k => compLoopCaps c ++ compLoopCaps k
  | _, _, .ite e c d | _, _, .caseOpt e c d | _, _, .caseSum e c d =>
      exprLoopCaps e ++ compLoopCaps c ++ compLoopCaps d
  | _, _, .iter K e bd | _, _, .findM K e bd | _, _, .anyM K e bd | _, _, .mapM K e bd =>
      K :: (exprLoopCaps e ++ compLoopCaps bd)
  | _, _, .consumeFirstM K l p mk =>
      K :: (exprLoopCaps l ++ compLoopCaps p ++ exprLoopCaps mk)
  | _, _, .foldM K l z f =>
      K :: (exprLoopCaps l ++ exprLoopCaps z ++ compLoopCaps f)

/-- All literal naturals in `c` satisfy `ExprNatLitsOk N0` and samplers satisfy `sOk`. -/
@[expose] def CompNatLitsOk (N0 : ℕ) (sOk : I.smp.Samp → Prop := fun _ => True) :
    ∀ {Γ t}, Comp pqAtomicOps I Γ t → Prop
  | _, _, .ret e | _, _, .query _ e => ExprNatLitsOk N0 e
  | _, _, .sample sm e => sOk sm ∧ ExprNatLitsOk N0 e
  | _, _, .bind c k => CompNatLitsOk N0 sOk c ∧ CompNatLitsOk N0 sOk k
  | _, _, .ite e c d | _, _, .caseOpt e c d | _, _, .caseSum e c d =>
      ExprNatLitsOk N0 e ∧ CompNatLitsOk N0 sOk c ∧ CompNatLitsOk N0 sOk d
  | _, _, .iter _ e bd | _, _, .findM _ e bd | _, _, .anyM _ e bd | _, _, .mapM _ e bd =>
      ExprNatLitsOk N0 e ∧ CompNatLitsOk N0 sOk bd
  | _, _, .consumeFirstM _ l p mk =>
      ExprNatLitsOk N0 l ∧ CompNatLitsOk N0 sOk p ∧ ExprNatLitsOk N0 mk
  | _, _, .foldM _ l z f =>
      ExprNatLitsOk N0 l ∧ ExprNatLitsOk N0 z ∧ CompNatLitsOk N0 sOk f

/-- Reflective `Comp` abstract evaluator returning `(outShp, work, remainingTags)`. -/
@[expose] def evalCompR (H : RIfHooks I) (litNat : Bool := true) : ∀ {Γ t}, List FuelTag →
    REnv Γ → Comp pqAtomicOps I Γ t → Option (RShp t × WorkP × List FuelTag)
  | _, _, ts, ε, .ret e => evalExprR litNat ts ε e
  | _, _, ts, ε, .bind c k => do
      let (sc, wc, ts1) ← evalCompR H litNat ts ε c
      let (sk, wk, ts2) ← evalCompR H litNat ts1 (.cons sc ε) k
      some (sk, wc.add wk, ts2)
  | _, _, ts, ε, .ite b c d => do
      let (sb, wb, ts1) ← evalExprR litNat ts ε b
      let (sc, wc, ts2) ← evalCompR H litNat ts1 ε c
      let (sd, wd, ts3) ← evalCompR H litNat ts2 ε d
      match sb with
      | BoolAbs.bot => some (RShp.bot _, wb, ts3)
      | BoolAbs.tt => some (sc, wb.add wc, ts3)
      | BoolAbs.ff => some (sd, wb.add wd, ts3)
      | BoolAbs.top => some (RShp.join _ sc sd, wb.add (wc.join wd), ts3)
  | _, _, ts, ε, .caseOpt e n s => do
      let ((tg, ae), we, ts1) ← evalExprR litNat ts ε e
      let (sn, wn, ts2) ← evalCompR H litNat ts1 ε n
      let (ss, ws, ts3) ← evalCompR H litNat ts2 (.cons ae ε) s
      match tg with
      | .bot => some (RShp.bot _, we, ts3)
      | .none => some (sn, we.add wn, ts3)
      | .some => some (ss, we.add ws, ts3)
      | .any => some (RShp.join _ sn ss, we.add (wn.join ws), ts3)
  | _, _, ts, ε, .caseSum e l r => do
      let ((tg, al, ar), we, ts1) ← evalExprR litNat ts ε e
      let (sl, wl, ts2) ← evalCompR H litNat ts1 (.cons al ε) l
      let (sr, wr, ts3) ← evalCompR H litNat ts2 (.cons ar ε) r
      match tg with
      | .bot => some (RShp.bot _, we, ts3)
      | .inl => some (sl, we.add wl, ts3)
      | .inr => some (sr, we.add wr, ts3)
      | .any => some (RShp.join _ sl sr, we.add (wl.join wr), ts3)
  | _, _, ts, ε, .sample s e => do
      let (se, we, ts1) ← evalExprR litNat ts ε e
      let (so, ws) ← H.smpEval s se
      some (so, we.add ws, ts1)
  | _, _, ts, ε, .query g e => do
      let (se, we, ts1) ← evalExprR litNat ts ε e
      let (so, wq) ← H.qryEval g se
      some (so, we.add wq, ts1)
  | _, _, ts, ε, .iter _ e bd => do
      let (tg, ts0) ← popTag ts
      let (se, we, ts1) ← evalExprR litNat ts0 ε e
      let (sb1, wb1, ts2) ← evalCompR H litNat ts1 (.cons se ε) bd
      if RShp.le _ sb1 se then
        let wt ← WorkP.mulTag tg wb1; some (se, we.add wt, ts2)
      else
        let inv0 := RShp.join _ se sb1
        let (sb2, wb2, _) ← evalCompR H litNat ts1 (.cons inv0 ε) bd
        if RShp.le _ sb2 inv0 then
          let wt ← WorkP.mulTag tg wb2; some (inv0, we.add wt, ts2)
        else if ε.noI then
          let invI := RShp.bumpI 2 _ inv0
          let (sb3, wb3, _) ← evalCompR H litNat ts1 (.cons invI ε) bd
          if RShp.leStep _ sb3 invI then
            let wt ← WorkP.mulTag tg wb3; some (RShp.collapseI tg _ invI, we.add wt, ts2)
          else none
        else none
  | _, _, ts, ε, .findM _ l p => do
      let (tg, ts0) ← popTag ts
      let ((_, sl), wl, ts1) ← evalExprR litNat ts0 ε l
      let (_, wp, ts2) ← evalCompR H litNat ts1 (.cons sl ε) p
      let wt ← WorkP.mulTag tg wp
      some ((.any, sl), wl.add wt, ts2)
  | _, _, ts, ε, .anyM _ l p => do
      let (tg, ts0) ← popTag ts
      let ((_, sl), wl, ts1) ← evalExprR litNat ts0 ε l
      let (_, wp, ts2) ← evalCompR H litNat ts1 (.cons sl ε) p
      let wt ← WorkP.mulTag tg wp
      some (.top, wl.add wt, ts2)
  | _, _, ts, ε, .mapM _ l f => do
      let (tg, ts0) ← popTag ts
      let ((ll, sl), wl, ts1) ← evalExprR litNat ts0 ε l
      let (sf, wf, ts2) ← evalCompR H litNat ts1 (.cons sl ε) f
      let wt ← WorkP.mulTag tg wf
      some ((ll, sf), wl.add wt, ts2)
  | _, _, ts, ε, .consumeFirstM _ l p mk => do
      let (tg, ts0) ← popTag ts
      let ((ll, sl), wl, ts1) ← evalExprR litNat ts0 ε l
      let (_, wp, ts2) ← evalCompR H litNat ts1 (.cons sl ε) p
      let (sm, wm, ts3) ← evalExprR litNat ts2 (.cons sl ε) mk
      if RShp.le _ sm sl then
        let wt ← WorkP.mulTag tg (wp.add wm); some ((.top, (ll, sl)), wl.add wt, ts3)
      else
        let sj := RShp.join _ sl sm
        let (_, wp2, _) ← evalCompR H litNat ts1 (.cons sj ε) p
        let (sm2, wm2, _) ← evalExprR litNat ts2 (.cons sj ε) mk
        if RShp.le _ sm2 sj then
          let wt ← WorkP.mulTag tg (wp2.add wm2); some ((.top, (ll, sj)), wl.add wt, ts3)
        else none
  | _, _, ts, ε, .foldM _ l z f => do
      let (tg, ts0) ← popTag ts
      let ((_, sl), wl, ts1) ← evalExprR litNat ts0 ε l
      let (sz, wz, ts2) ← evalExprR litNat ts1 ε z
      let (sf1, wf1, ts3) ← evalCompR H litNat ts2 (.cons sl (.cons sz ε)) f
      if RShp.le _ sf1 sz then
        let wt ← WorkP.mulTag tg wf1; some (sz, (wl.add wz).add wt, ts3)
      else
        let inv0 := RShp.join _ sz sf1
        let (sf2, wf2, _) ← evalCompR H litNat ts2 (.cons sl (.cons inv0 ε)) f
        if RShp.le _ sf2 inv0 then
          let wt ← WorkP.mulTag tg wf2; some (inv0, (wl.add wz).add wt, ts3)
        else if (REnv.cons sl ε).noI then
          let invI := RShp.bumpI 2 _ inv0
          let (sf3, wf3, _) ← evalCompR H litNat ts2 (.cons sl (.cons invI ε)) f
          if RShp.leStep _ sf3 invI then
            let wt ← WorkP.mulTag tg wf3
            some (RShp.collapseI tg _ invI, (wl.add wz).add wt, ts3)
          else none
        else none

theorem evalCompR_tags_suffix (H : RIfHooks I) (litNat : Bool) :
    ∀ {Γ t} (c : Comp pqAtomicOps I Γ t) (ts : List FuelTag) (ε : REnv Γ)
      (r : RShp t × WorkP × List FuelTag),
      evalCompR I H litNat ts ε c = some r →
      ∃ pre, pre.length = (compLoopCaps I c).length ∧ ts = pre ++ r.2.2 := by
  intro Γ t c
  induction c with
  | ret e => exact evalExprR_tags_suffix litNat e
  | sample _ e | query _ e =>
      intro ts ε r hr; simp only [evalCompR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨se, we, ts1⟩, h1, _, _, h2⟩ := hr
      simp only [Option.some.injEq] at h2; subst h2
      exact evalExprR_tags_suffix litNat e ts ε (se, we, ts1) h1
  | bind c k ihc ihk =>
      intro ts ε r hr; simp only [evalCompR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨sc, wc, ts1⟩, h1, ⟨sk, wk, ts2⟩, h2, h3⟩ := hr
      simp only [Option.some.injEq] at h3; subst h3
      obtain ⟨p1, hl1, hp1⟩ := ihc ts ε _ h1; obtain ⟨p2, hl2, hp2⟩ := ihk ts1 (.cons sc ε) _ h2
      exact ⟨p1 ++ p2, by simp [compLoopCaps, hl1, hl2],
        by rw [hp1, hp2]; simp only [List.append_assoc]⟩
  | ite b c d ihc ihd =>
      intro ts ε r hr; simp only [evalCompR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨sb, wb, ts1⟩, h1, ⟨sc, wc, ts2⟩, h2, ⟨sd, wd, ts3⟩, h3, h4⟩ := hr
      obtain ⟨p1, hl1, hp1⟩ := evalExprR_tags_suffix litNat b ts ε _ h1
      obtain ⟨p2, hl2, hp2⟩ := ihc ts1 ε _ h2; obtain ⟨p3, hl3, hp3⟩ := ihd ts2 ε _ h3
      cases sb <;> (
        simp only [Option.some.injEq] at h4; subst h4
        exact ⟨p1 ++ p2 ++ p3, by simp [compLoopCaps, hl1, hl2, hl3],
          by rw [hp1, hp2, hp3]; simp only [List.append_assoc]⟩)
  | caseOpt e n s ihn ihs =>
      intro ts ε r hr; simp only [evalCompR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨⟨tg, ae⟩, we, ts1⟩, h1, ⟨sn, wn, ts2⟩, h2, ⟨ss, ws, ts3⟩, h3, h4⟩ := hr
      obtain ⟨p1, hl1, hp1⟩ := evalExprR_tags_suffix litNat e ts ε _ h1
      obtain ⟨p2, hl2, hp2⟩ := ihn ts1 ε _ h2; obtain ⟨p3, hl3, hp3⟩ := ihs ts2 (.cons ae ε) _ h3
      cases tg <;> (
        simp only [Option.some.injEq] at h4; subst h4
        exact ⟨p1 ++ p2 ++ p3, by simp [compLoopCaps, hl1, hl2, hl3],
          by rw [hp1, hp2, hp3]; simp only [List.append_assoc]⟩)
  | caseSum e l rc ihl ihr =>
      intro ts ε r hr; simp only [evalCompR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨⟨tg, al, ar⟩, we, ts1⟩, h1, ⟨sl, wl, ts2⟩, h2, ⟨sr, wr, ts3⟩, h3, h4⟩ := hr
      obtain ⟨p1, hl1, hp1⟩ := evalExprR_tags_suffix litNat e ts ε _ h1
      obtain ⟨p2, hl2, hp2⟩ := ihl ts1 (.cons al ε) _ h2
      obtain ⟨p3, hl3, hp3⟩ := ihr ts2 (.cons ar ε) _ h3
      cases tg <;> (
        simp only [Option.some.injEq] at h4; subst h4
        exact ⟨p1 ++ p2 ++ p3, by simp [compLoopCaps, hl1, hl2, hl3],
          by rw [hp1, hp2, hp3]; simp only [List.append_assoc]⟩)
  | iter K e bd ihb =>
      intro ts ε r hr; simp only [evalCompR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨tg, ts0⟩, hpop, ⟨se, we, ts1⟩, h1, ⟨sb1, wb1, ts2⟩, h2, h3⟩ := hr
      obtain rfl := popTag_eq hpop
      obtain ⟨p1, hl1, hp1⟩ := evalExprR_tags_suffix litNat e ts0 ε _ h1
      obtain ⟨p2, hl2, hp2⟩ := ihb ts1 (.cons se ε) _ h2
      have hts2 : r.2.2 = ts2 := by
        by_cases hle1 : RShp.le _ sb1 se = true
        · rw [ite_eq_left hle1, Option.bind_eq_some_iff] at h3
          obtain ⟨_, _, h3⟩ := h3; cases h3; rfl
        · rw [ite_eq_right hle1] at h3; dsimp only at h3; rw [Option.bind_eq_some_iff] at h3
          obtain ⟨⟨sb2, _, _⟩, _, h4⟩ := h3
          by_cases hle2 : RShp.le _ sb2 (RShp.join _ se sb1) = true
          · rw [ite_eq_left hle2, Option.bind_eq_some_iff] at h4
            obtain ⟨_, _, h4⟩ := h4; cases h4; rfl
          · rw [ite_eq_right hle2] at h4
            by_cases hnoI : ε.noI = true
            · rw [ite_eq_left hnoI, Option.bind_eq_some_iff] at h4
              obtain ⟨⟨sb3, _, _⟩, _, h5⟩ := h4
              by_cases hle3 : RShp.leStep _ sb3 (RShp.bumpI 2 _ (RShp.join _ se sb1)) = true
              · rw [ite_eq_left hle3, Option.bind_eq_some_iff] at h5
                obtain ⟨_, _, h5⟩ := h5; cases h5; rfl
              · rw [ite_eq_right hle3] at h5; cases h5
            · rw [ite_eq_right hnoI] at h4; cases h4
      rw [hts2]
      exact ⟨tg :: (p1 ++ p2), by simp [compLoopCaps, hl1, hl2],
        by rw [hp1, hp2]; simp only [List.cons_append, List.append_assoc]⟩
  | findM K l p ihp | anyM K l p ihp | mapM K l p ihp =>
      intro ts ε r hr; simp only [evalCompR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨tg, ts0⟩, hpop, ⟨⟨_, sl⟩, wl, ts1⟩, h1, ⟨sp, wp, ts2⟩, h2, _, _, h3⟩ := hr
      obtain rfl := popTag_eq hpop; simp only [Option.some.injEq] at h3; subst h3
      obtain ⟨p1, hl1, hp1⟩ := evalExprR_tags_suffix litNat l ts0 ε _ h1
      obtain ⟨p2, hl2, hp2⟩ := ihp ts1 (.cons sl ε) _ h2
      exact ⟨tg :: (p1 ++ p2), by simp [compLoopCaps, hl1, hl2],
        by rw [hp1, hp2]; simp only [List.cons_append, List.append_assoc]⟩
  | consumeFirstM K l p mk ihp =>
      intro ts ε r hr; simp only [evalCompR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨tg, ts0⟩, hpop, ⟨⟨_, sl⟩, wl, ts1⟩, h1, ⟨sp, wp, ts2⟩, h2,
        ⟨sm, wm, ts3⟩, h3, h4⟩ := hr
      obtain rfl := popTag_eq hpop
      obtain ⟨p1, hl1, hp1⟩ := evalExprR_tags_suffix litNat l ts0 ε _ h1
      obtain ⟨p2, hl2, hp2⟩ := ihp ts1 (.cons sl ε) _ h2
      obtain ⟨p3, hl3, hp3⟩ := evalExprR_tags_suffix litNat mk ts2 (.cons sl ε) _ h3
      have hts3 : r.2.2 = ts3 := by
        by_cases hle1 : RShp.le _ sm sl = true
        · rw [ite_eq_left hle1, Option.bind_eq_some_iff] at h4
          obtain ⟨_, _, h4⟩ := h4; cases h4; rfl
        · rw [ite_eq_right hle1] at h4; dsimp only at h4
          rw [Option.bind_eq_some_iff] at h4; obtain ⟨⟨_, _, _⟩, _, h4⟩ := h4
          rw [Option.bind_eq_some_iff] at h4; obtain ⟨⟨sm2, _, _⟩, _, h5⟩ := h4
          by_cases hle2 : RShp.le _ sm2 (RShp.join _ sl sm) = true
          · rw [ite_eq_left hle2, Option.bind_eq_some_iff] at h5
            obtain ⟨_, _, h5⟩ := h5; cases h5; rfl
          · rw [ite_eq_right hle2] at h5; cases h5
      rw [hts3]
      exact ⟨tg :: (p1 ++ p2 ++ p3), by simp [compLoopCaps, hl1, hl2, hl3],
        by rw [hp1, hp2, hp3]; simp only [List.cons_append, List.append_assoc]⟩
  | foldM K l z f ihf =>
      intro ts ε r hr; simp only [evalCompR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨tg, ts0⟩, hpop, ⟨⟨_, sl⟩, wl, ts1⟩, h1, ⟨sz, wz, ts2⟩, h2,
        ⟨sf1, wf1, ts3⟩, h3, h4⟩ := hr
      obtain rfl := popTag_eq hpop
      obtain ⟨p1, hl1, hp1⟩ := evalExprR_tags_suffix litNat l ts0 ε _ h1
      obtain ⟨p2, hl2, hp2⟩ := evalExprR_tags_suffix litNat z ts1 ε _ h2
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
            · rw [ite_eq_left hnoI, Option.bind_eq_some_iff] at h5
              obtain ⟨⟨sf3, _, _⟩, _, h6⟩ := h5
              by_cases hle3 : RShp.leStep _ sf3 (RShp.bumpI 2 _ (RShp.join _ sz sf1)) = true
              · rw [ite_eq_left hle3, Option.bind_eq_some_iff] at h6
                obtain ⟨_, _, h6⟩ := h6; cases h6; rfl
              · rw [ite_eq_right hle3] at h6; cases h6
            · rw [ite_eq_right hnoI] at h5; cases h5
      rw [hts3]
      exact ⟨tg :: (p1 ++ p2 ++ p3), by simp [compLoopCaps, hl1, hl2, hl3],
        by rw [hp1, hp2, hp3]; simp only [List.cons_append, List.append_assoc]⟩

theorem autoOKRel_weaken {w : ℕ} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD pqAtomicOps I} {Γ t} {ε : AbsEnv pqBaseAbs Γ} {c : Comp pqAtomicOps I Γ t}
    {U₁ U₂ : AbsVal pqBaseAbs t} {w₁ w₂ : ℕ}
    (h : AutoOKRel w sEnc pqBaseAbs A Q W ε RelTrue c U₁ PostTrue w₁)
    (hle : AbsVal.Le pqBaseAbs t U₁ U₂) (hw : w₁ ≤ w₂) :
    AutoOKRel w sEnc pqBaseAbs A Q W ε RelTrue c U₂ PostTrue w₂ := fun ρ hF hρ _ =>
  let ⟨fc, sc, qc, hwc⟩ := h ρ hF hρ trivial
  ⟨fc, fun y hy => ⟨AbsVal.sat_mono pqBaseAbs w t U₁ U₂ y hle (sc y hy).1, trivial⟩,
    qc, hwc.trans hw⟩

private theorem evalCompR_sound_aux {H : RIfHooks I} (litNat : Bool) {w M N0 : ℕ}
    {F : AuthKindFuels} {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop}
    {W : SiteD pqAtomicOps I} {sOk : I.smp.Samp → Prop}
    (hWf : W.f = (pqAuthEMF w).opX) (hc : RegimeCtx w M N0 F)
    (hH : RIfHooksSound I H w M N0 F A Q W sOk) :
    ∀ {Γ t} (c : Comp pqAtomicOps I Γ t) (idx : ℕ), idx ≤ 10 * N0 →
      ∀ (ts : List FuelTag) (ε : REnv Γ) (s : RShp t) (wp : WorkP) (rem : List FuelTag),
      evalCompR I H litNat ts ε c = some (s, wp, rem) →
      CompNatLitsOk I N0 sOk c →
      ∀ pre, pre.length = (compLoopCaps I c).length → ts = pre ++ rem →
      CapsOk F (compLoopCaps I c) pre → TagsSmall N0 pre →
      AutoOKRel w sEnc pqBaseAbs A Q W (ε.toAbsEnv M idx N0) RelTrue c
        (RShp.toAbsVal M idx N0 t s) PostTrue (wp.eval F M) := by
  intro Γ t c
  induction c with
  | ret e =>
      intro idx hIN ts ε s wp rem hr hlit pre hlen hts hcaps htsm
      have he := evalExprR_sound litNat hc hIN e ts ε s wp rem hr hlit pre hlen hts hcaps htsm
      rw [← hWf] at he
      exact autoOKRel_of_acc (autoOKRelAcc_ret he (AbsVal.le_refl _ _ _)
        (fun _ _ _ _ _ _ => trivial) (Nat.zero_add _).le)
  | bind c k ihc ihk =>
      intro idx hIN ts ε s wp rem hr hlit pre _ hts hcaps htsm
      simp only [evalCompR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨sc, wc, ts1⟩, h1, ⟨sk, wk, ts2⟩, h2, h3⟩ := hr
      simp only [Option.some.injEq, Prod.mk.injEq] at h3; obtain ⟨rfl, rfl, rfl⟩ := h3
      obtain ⟨p1, p2, ⟨hl1, hp1, hc1, hs1⟩, ⟨hl2, hp2, hc2, hs2⟩⟩ :=
        splitTags2 (evalCompR_tags_suffix I H litNat c ts ε _ h1)
          (evalCompR_tags_suffix I H litNat k ts1 (.cons sc ε) _ h2) hts hcaps htsm
      have hcc := ihc idx hIN ts ε sc wc ts1 h1 hlit.1 p1 hl1 hp1 hc1 hs1
      have hkk := ihk idx hIN ts1 (.cons sc ε) sk wk ts2 h2 hlit.2 p2 hl2 hp2 hc2 hs2
      exact autoOKRel_of_acc (autoOKRelAcc_bind_val hcc (fun _ _ _ _ _ _ _ _ => trivial)
        (Nat.zero_add _).le (by rw [← WorkP.eval_add]; bound_solve)
        (autoOKRelAcc_of_autoOKRel hkk (AbsVal.le_refl _ _ _)
          (fun _ _ _ _ _ _ _ => trivial) (WorkP.eval_add F M wc wk).le))
  | ite b c d ihc ihd =>
      intro idx hIN ts ε s wp rem hr hlit pre _ hts hcaps htsm
      simp only [evalCompR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨sb, wb, ts1⟩, h1, ⟨sc, wc, ts2⟩, h2, ⟨sd, wd, ts3⟩, h3, h4⟩ := hr
      have hts3 : ts3 = rem := by
        cases sb <;> (simp only [Option.some.injEq, Prod.mk.injEq] at h4; exact h4.2.2)
      subst hts3
      obtain ⟨p1, p2, p3, ⟨hl1, hp1, hc1, hs1⟩, ⟨hl2, hp2, hc2, hs2⟩, ⟨hl3, hp3, hc3, hs3⟩⟩ :=
        splitTags3 (evalExprR_tags_suffix litNat b ts ε _ h1)
          (evalCompR_tags_suffix I H litNat c ts1 ε _ h2)
          (evalCompR_tags_suffix I H litNat d ts2 ε _ h3) hts hcaps htsm
      have hbe := evalExprR_sound litNat hc hIN b ts ε sb wb ts1 h1 hlit.1 p1 hl1 hp1 hc1 hs1
      rw [← hWf] at hbe
      have hcc := ihc idx hIN ts1 ε sc wc ts2 h2 hlit.2.1 p2 hl2 hp2 hc2 hs2
      have hdd := ihd idx hIN ts2 ε sd wd ts3 h3 hlit.2.2 p3 hl3 hp3 hc3 hs3
      cases sb with
      | bot =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h4; obtain ⟨rfl, rfl, _⟩ := h4
          exact autoOKRel_of_acc (autoOKRelAcc_ite_bot hbe)
      | tt =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h4; obtain ⟨rfl, rfl, _⟩ := h4
          exact autoOKRel_of_acc (autoOKRelAcc_ite_tt_acc hbe (fun _ _ _ _ _ => trivial)
            (Nat.zero_add _).le (autoOKRelAcc_of_autoOKRel hcc (AbsVal.le_refl _ _ _)
              (fun _ _ _ _ _ _ _ => trivial) (WorkP.eval_add F M wb wc).le))
      | ff =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h4; obtain ⟨rfl, rfl, _⟩ := h4
          exact autoOKRel_of_acc (autoOKRelAcc_ite_ff_acc hbe (fun _ _ _ _ _ => trivial)
            (Nat.zero_add _).le (autoOKRelAcc_of_autoOKRel hdd (AbsVal.le_refl _ _ _)
              (fun _ _ _ _ _ _ _ => trivial) (WorkP.eval_add F M wb wd).le))
      | top =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h4; obtain ⟨rfl, rfl, _⟩ := h4
          exact autoOKRel_of_acc (autoOKRelAcc_ite_acc hbe (fun _ _ _ _ _ => trivial)
            (fun _ _ _ _ _ => trivial) (Nat.zero_add _).le
            (autoOKRelAcc_of_autoOKRel hcc (rshp_join_left hc.hM idx N0 _ sc sd)
              (fun _ _ _ _ _ _ _ => trivial) (work_join_left F M wb wc wd))
            (autoOKRelAcc_of_autoOKRel hdd (rshp_join_right hc.hM idx N0 _ sc sd)
              (fun _ _ _ _ _ _ _ => trivial) (work_join_right F M wb wc wd)))
  | caseOpt e n sc ihn ihs =>
      intro idx hIN ts ε s wp rem hr hlit pre _ hts hcaps htsm
      simp only [evalCompR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨⟨tg, ae⟩, we, ts1⟩, h1, ⟨sn, wn, ts2⟩, h2, ⟨ss, ws, ts3⟩, h3, h4⟩ := hr
      have hts3 : ts3 = rem := by
        cases tg <;> (simp only [Option.some.injEq, Prod.mk.injEq] at h4; exact h4.2.2)
      subst hts3
      obtain ⟨p1, p2, p3, ⟨hl1, hp1, hc1, hs1⟩, ⟨hl2, hp2, hc2, hs2⟩, ⟨hl3, hp3, hc3, hs3⟩⟩ :=
        splitTags3 (evalExprR_tags_suffix litNat e ts ε _ h1)
          (evalCompR_tags_suffix I H litNat n ts1 ε _ h2)
          (evalCompR_tags_suffix I H litNat sc ts2 (.cons ae ε) _ h3) hts hcaps htsm
      have hee := evalExprR_sound litNat hc hIN e ts ε (tg, ae) we ts1 h1 hlit.1 p1 hl1 hp1 hc1 hs1
      rw [← hWf] at hee
      have hnn := ihn idx hIN ts1 ε sn wn ts2 h2 hlit.2.1 p2 hl2 hp2 hc2 hs2
      have hss := ihs idx hIN ts2 (.cons ae ε) ss ws ts3 h3 hlit.2.2 p3 hl3 hp3 hc3 hs3
      cases tg with
      | bot =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h4; obtain ⟨rfl, rfl, _⟩ := h4
          exact autoOKRel_of_acc (autoOKRelAcc_caseOpt_bot hee)
      | none =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h4; obtain ⟨rfl, rfl, _⟩ := h4
          exact autoOKRel_of_acc (autoOKRelAcc_caseOpt_none_acc hee (fun _ _ _ _ _ => trivial)
            (Nat.zero_add _).le (autoOKRelAcc_of_autoOKRel hnn (AbsVal.le_refl _ _ _)
              (fun _ _ _ _ _ _ _ => trivial) (WorkP.eval_add F M we wn).le))
      | some =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h4; obtain ⟨rfl, rfl, _⟩ := h4
          exact autoOKRel_of_acc (autoOKRelAcc_caseOpt_some_acc hee
            (fun _ _ _ _ _ _ _ => trivial) (Nat.zero_add _).le
            (autoOKRelAcc_of_autoOKRel hss (AbsVal.le_refl _ _ _)
              (fun _ _ _ _ _ _ _ => trivial) (WorkP.eval_add F M we ws).le))
      | any =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h4; obtain ⟨rfl, rfl, _⟩ := h4
          exact autoOKRel_of_acc (autoOKRelAcc_caseOpt_acc hee (fun _ _ _ _ _ => trivial)
            (fun _ _ _ _ _ _ _ => trivial) (Nat.zero_add _).le
            (autoOKRelAcc_of_autoOKRel hnn (rshp_join_left hc.hM idx N0 _ sn ss)
              (fun _ _ _ _ _ _ _ => trivial) (work_join_left F M we wn ws))
            (autoOKRelAcc_of_autoOKRel hss (rshp_join_right hc.hM idx N0 _ sn ss)
              (fun _ _ _ _ _ _ _ => trivial) (work_join_right F M we wn ws)))
  | caseSum e l rc ihl ihr =>
      intro idx hIN ts ε s wp rem hr hlit pre _ hts hcaps htsm
      simp only [evalCompR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨⟨tg, al, ar⟩, we, ts1⟩, h1, ⟨sl, wl, ts2⟩, h2, ⟨sr, wr, ts3⟩, h3, h4⟩ := hr
      have hts3 : ts3 = rem := by
        cases tg <;> (simp only [Option.some.injEq, Prod.mk.injEq] at h4; exact h4.2.2)
      subst hts3
      obtain ⟨p1, p2, p3, ⟨hl1, hp1, hc1, hs1⟩, ⟨hl2, hp2, hc2, hs2⟩, ⟨hl3, hp3, hc3, hs3⟩⟩ :=
        splitTags3 (evalExprR_tags_suffix litNat e ts ε _ h1)
          (evalCompR_tags_suffix I H litNat l ts1 (.cons al ε) _ h2)
          (evalCompR_tags_suffix I H litNat rc ts2 (.cons ar ε) _ h3) hts hcaps htsm
      have hee := evalExprR_sound litNat hc hIN e ts ε (tg, al, ar) we ts1 h1 hlit.1 p1 hl1 hp1 hc1 hs1
      rw [← hWf] at hee
      have hll := ihl idx hIN ts1 (.cons al ε) sl wl ts2 h2 hlit.2.1 p2 hl2 hp2 hc2 hs2
      have hrr := ihr idx hIN ts2 (.cons ar ε) sr wr ts3 h3 hlit.2.2 p3 hl3 hp3 hc3 hs3
      cases tg with
      | bot =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h4; obtain ⟨rfl, rfl, _⟩ := h4
          exact autoOKRel_of_acc (autoOKRelAcc_caseSum_bot hee)
      | inl =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h4; obtain ⟨rfl, rfl, _⟩ := h4
          exact autoOKRel_of_acc (autoOKRelAcc_caseSum_inl_acc hee
            (fun _ _ _ _ _ _ _ => trivial) (Nat.zero_add _).le
            (autoOKRelAcc_of_autoOKRel hll (AbsVal.le_refl _ _ _)
              (fun _ _ _ _ _ _ _ => trivial) (WorkP.eval_add F M we wl).le))
      | inr =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h4; obtain ⟨rfl, rfl, _⟩ := h4
          exact autoOKRel_of_acc (autoOKRelAcc_caseSum_inr_acc hee
            (fun _ _ _ _ _ _ _ => trivial) (Nat.zero_add _).le
            (autoOKRelAcc_of_autoOKRel hrr (AbsVal.le_refl _ _ _)
              (fun _ _ _ _ _ _ _ => trivial) (WorkP.eval_add F M we wr).le))
      | any =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h4; obtain ⟨rfl, rfl, _⟩ := h4
          exact autoOKRel_of_acc (autoOKRelAcc_caseSum_acc hee
            (fun _ _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ _ => trivial) (Nat.zero_add _).le
            (autoOKRelAcc_of_autoOKRel hll (rshp_join_left hc.hM idx N0 _ sl sr)
              (fun _ _ _ _ _ _ _ => trivial) (work_join_left F M we wl wr))
            (autoOKRelAcc_of_autoOKRel hrr (rshp_join_right hc.hM idx N0 _ sl sr)
              (fun _ _ _ _ _ _ _ => trivial) (work_join_right F M we wl wr)))
  | sample sm e =>
      intro idx hIN ts ε s wp rem hr hlit pre hlen hts hcaps htsm
      simp only [evalCompR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨se, we, ts1⟩, h1, ⟨so, ws⟩, hsm, h2⟩ := hr
      simp only [Option.some.injEq, Prod.mk.injEq] at h2; obtain ⟨rfl, rfl, rfl⟩ := h2
      have hee := evalExprR_sound litNat hc hIN e ts ε se we ts1 h1 hlit.2 pre hlen hts hcaps htsm
      rw [← hWf] at hee
      intro ρ hF hρ _
      obtain ⟨fe, se_sat, _, hwe⟩ := hee ρ hF hρ trivial
      have hve := Computational.Proofs.WordRAM.Compile.Fits.exprFitsW_val w sEnc e ρ hF fe
      obtain ⟨hcap, hsat, hws⟩ := hH.smpOk sm se so ws idx hIN hlit.1 hsm (e.eval ρ) hve se_sat
      have hcapA := RShp.toAbsVal_caps hc.hw64 hc.hM hIN hc.hGlob _ so hcap
      refine ⟨⟨fe, fun y hy => Computational.Proofs.WordRAM.Compile.Auto.AbsDomain.valFitsW_of_sat
          pqBaseAbs w _ _ y hcapA (hsat y hy)⟩,
        fun y hy => ⟨hsat y (Computational.Proofs.WordRAM.Compile.GsuppFits.gsupp_coins_subset A _ hy),
          trivial⟩, trivial, ?_⟩
      dsimp only [dynX]; rw [← WorkP.eval_add]; bound_solve
  | query g e =>
      intro idx hIN ts ε s wp rem hr hlit pre hlen hts hcaps htsm
      simp only [evalCompR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨se, we, ts1⟩, h1, ⟨so, wq⟩, hqr, h2⟩ := hr
      simp only [Option.some.injEq, Prod.mk.injEq] at h2; obtain ⟨rfl, rfl, rfl⟩ := h2
      have hee := evalExprR_sound litNat hc hIN e ts ε se we ts1 h1 hlit pre hlen hts hcaps htsm
      rw [← hWf] at hee
      intro ρ hF hρ _
      obtain ⟨fe, se_sat, _, hwe⟩ := hee ρ hF hρ trivial
      have hve := Computational.Proofs.WordRAM.Compile.Fits.exprFitsW_val w sEnc e ρ hF fe
      obtain ⟨hcap, hqd, hsat, hwq⟩ := hH.qryOk g se so wq idx hIN hqr (e.eval ρ) hve se_sat
      have hcapA := RShp.toAbsVal_caps hc.hw64 hc.hM hIN hc.hGlob _ so hcap
      refine ⟨⟨fe, fun y hy => Computational.Proofs.WordRAM.Compile.Auto.AbsDomain.valFitsW_of_sat
          pqBaseAbs w _ _ y hcapA (hsat y hy)⟩,
        fun y hy => ⟨hsat y (Computational.Proofs.WordRAM.Compile.GsuppFits.gsupp_query_inr_subset A g _ hy),
          trivial⟩, hqd, ?_⟩
      dsimp only [dynX]; rw [← WorkP.eval_add]; bound_solve
  | findM K l p ihp | anyM K l p ihp | mapM K l p ihp =>
      intro idx hIN ts ε s wp rem hr hlit pre hlen hts hcaps htsm
      simp only [evalCompR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨tg, ts0⟩, hpop, ⟨⟨ll, sl⟩, wl, ts1⟩, h1, ⟨sp, wp', ts2⟩, h2, wt, hmt, h3⟩ := hr
      obtain rfl := popTag_eq hpop
      simp only [Option.some.injEq, Prod.mk.injEq] at h3; obtain ⟨rfl, rfl, rfl⟩ := h3
      cases pre with
      | nil => simp [compLoopCaps] at hlen
      | cons t pre' =>
          simp only [List.cons_append, List.cons.injEq] at hts; obtain ⟨rfl, hts'⟩ := hts
          obtain ⟨p1, p2, ⟨hl1, hp1, hc1, hs1⟩, ⟨hl2, hp2, hc2, hs2⟩⟩ :=
            splitTags2 (evalExprR_tags_suffix litNat l ts0 ε _ h1)
              (evalCompR_tags_suffix I H litNat p ts1 (.cons sl ε) _ h2) hts' hcaps.2 htsm.2
          have hl := evalExprR_sound litNat hc hIN l ts0 ε (ll, sl) wl ts1 h1 hlit.1 p1 hl1 hp1 hc1 hs1
          rw [← hWf] at hl
          have hp := ihp idx hIN ts1 (.cons sl ε) sp wp' ts2 h2 hlit.2 p2 hl2 hp2 hc2 hs2
          have hFK := hc.fits_tag hcaps.1 htsm.1
          have hw : 0 + (wl.eval F M + min K (ll.eval idx N0) * wp'.eval F M) ≤ (wl.add wt).eval F M := by
            rw [Nat.zero_add]; exact work_mul_le (M := M) (L := ll.eval idx N0) (wl := wl) hcaps.1 hmt
          first
          | exact autoOKRel_of_acc (autoOKRelAcc_findM_acc hFK hl
              (fun ρ' hF' hρ' _ => hp ρ' hF' hρ' trivial)
              (AbsVal.le_refl _ _ _) (fun _ _ _ _ _ _ _ => trivial) hw)
          | exact autoOKRel_of_acc (autoOKRelAcc_anyM_acc hFK hl
              (fun ρ' hF' hρ' _ => hp ρ' hF' hρ' trivial)
              (BoolAbs.le_refl _) (fun _ _ _ _ _ _ => trivial) hw)
          | exact autoOKRel_of_acc (autoOKRelAcc_mapM_acc hFK hl
              (fun ρ' hF' hρ' _ => hp ρ' hF' hρ' trivial)
              ⟨Nat.min_le_right _ _, AbsVal.le_refl _ _ _⟩ (fun _ _ _ _ _ _ _ => trivial) hw)
  | iter K e bd ihb =>
      intro idx hIN ts ε s wp rem hr hlit pre hlen hts hcaps htsm
      simp only [evalCompR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨tg, ts0⟩, hpop, ⟨se, we, ts1⟩, h1, ⟨sb1, wb1, ts2⟩, h2, h3⟩ := hr
      obtain rfl := popTag_eq hpop
      have hts2 : ts2 = rem := by
        by_cases hle1 : RShp.le _ sb1 se = true
        · rw [ite_eq_left hle1, Option.bind_eq_some_iff] at h3
          obtain ⟨_, _, h3⟩ := h3; cases h3; rfl
        · rw [ite_eq_right hle1] at h3; dsimp only at h3; rw [Option.bind_eq_some_iff] at h3
          obtain ⟨⟨sb2, _, _⟩, _, h4⟩ := h3
          by_cases hle2 : RShp.le _ sb2 (RShp.join _ se sb1) = true
          · rw [ite_eq_left hle2, Option.bind_eq_some_iff] at h4
            obtain ⟨_, _, h4⟩ := h4; cases h4; rfl
          · rw [ite_eq_right hle2] at h4
            by_cases hnoI : ε.noI = true
            · rw [ite_eq_left hnoI, Option.bind_eq_some_iff] at h4
              obtain ⟨⟨sb3, _, _⟩, _, h5⟩ := h4
              by_cases hle3 : RShp.leStep _ sb3 (RShp.bumpI 2 _ (RShp.join _ se sb1)) = true
              · rw [ite_eq_left hle3, Option.bind_eq_some_iff] at h5
                obtain ⟨_, _, h5⟩ := h5; cases h5; rfl
              · rw [ite_eq_right hle3] at h5; cases h5
            · rw [ite_eq_right hnoI] at h4; cases h4
      subst hts2
      cases pre with
      | nil => simp [compLoopCaps] at hlen
      | cons t pre' =>
          simp only [List.cons_append, List.cons.injEq] at hts; obtain ⟨rfl, hts'⟩ := hts
          obtain ⟨p1, p2, ⟨hl1, hp1, hc1, hs1⟩, ⟨hl2, hp2, hc2, hs2⟩⟩ :=
            splitTags2 (evalExprR_tags_suffix litNat e ts0 ε _ h1)
              (evalCompR_tags_suffix I H litNat bd ts1 (.cons se ε) _ h2) hts' hcaps.2 htsm.2
          have hee := evalExprR_sound litNat hc hIN e ts0 ε se we ts1 h1 hlit.1 p1 hl1 hp1 hc1 hs1
          rw [← hWf] at hee
          have hFK := hc.fits_tag hcaps.1 htsm.1
          have hwi : ∀ {wb wt}, WorkP.mulTag tg wb = some wt →
              0 + (we.eval F M + K * wb.eval F M) ≤ (we.add wt).eval F M := fun hmt => by
            rw [Nat.zero_add, ← WorkP.eval_add]; exact Nat.add_le_add_left (WorkP.eval_mulTag hcaps.1 hmt) _
          by_cases hle1 : RShp.le _ sb1 se = true
          · rw [ite_eq_left hle1, Option.bind_eq_some_iff] at h3
            obtain ⟨wt, hmt, h3⟩ := h3
            simp only [Option.some.injEq, Prod.mk.injEq] at h3; obtain ⟨rfl, rfl, _⟩ := h3
            have hbd := autoOKRel_weaken I
              (ihb idx hIN ts1 (.cons se ε) sb1 wb1 ts2 h2 hlit.2 p2 hl2 hp2 hc2 hs2)
              (RShp.toAbsVal_le _ sb1 se hle1) le_rfl
            exact autoOKRel_of_acc (autoOKRelAcc_iter_const_acc (RInv := fun _ _ => True)
              hFK hee (AbsVal.le_refl _ _ _) (fun _ _ _ _ _ _ => trivial)
              (fun ρ' hF' hρ' _ => hbd ρ' hF' hρ' trivial)
              (AbsVal.le_refl _ _ _) (fun _ _ _ _ _ _ _ => trivial) (hwi hmt))
          · rw [ite_eq_right hle1] at h3; dsimp only at h3; rw [Option.bind_eq_some_iff] at h3
            obtain ⟨⟨sb2, wb2, ts2'⟩, h2', h4⟩ := h3
            obtain ⟨p2', hl2', hp2'⟩ := evalCompR_tags_suffix I H litNat bd ts1
              (.cons (RShp.join _ se sb1) ε) _ h2'
            obtain ⟨rfl, rfl⟩ := List.append_inj (hp2.symm.trans hp2') (hl2.trans hl2'.symm)
            by_cases hle2 : RShp.le _ sb2 (RShp.join _ se sb1) = true
            · rw [ite_eq_left hle2, Option.bind_eq_some_iff] at h4
              obtain ⟨wt, hmt, h4⟩ := h4
              simp only [Option.some.injEq, Prod.mk.injEq] at h4; obtain ⟨rfl, rfl, _⟩ := h4
              have hbd := autoOKRel_weaken I
                (ihb idx hIN ts1 (.cons (RShp.join _ se sb1) ε) sb2 wb2 ts2 h2' hlit.2 p2 hl2 hp2 hc2 hs2)
                (RShp.toAbsVal_le _ sb2 _ hle2) le_rfl
              exact autoOKRel_of_acc (autoOKRelAcc_iter_const_acc (RInv := fun _ _ => True)
                hFK hee (rshp_join_left hc.hM idx N0 _ se sb1) (fun _ _ _ _ _ _ => trivial)
                (fun ρ' hF' hρ' _ => hbd ρ' hF' hρ' trivial)
                (AbsVal.le_refl _ _ _) (fun _ _ _ _ _ _ _ => trivial) (hwi hmt))
            · rw [ite_eq_right hle2] at h4
              by_cases hnoI : ε.noI = true
              · rw [ite_eq_left hnoI, Option.bind_eq_some_iff] at h4
                obtain ⟨⟨sb3, wb3, ts3'⟩, h3', h5⟩ := h4
                by_cases hle3 : RShp.leStep _ sb3 (RShp.bumpI 2 _ (RShp.join _ se sb1)) = true
                · rw [ite_eq_left hle3, Option.bind_eq_some_iff] at h5
                  obtain ⟨wt, hmt, h5⟩ := h5
                  simp only [Option.some.injEq, Prod.mk.injEq] at h5; obtain ⟨rfl, rfl, _⟩ := h5
                  let invI := RShp.bumpI 2 _ (RShp.join _ se sb1)
                  obtain ⟨p3', hl3', hp3'⟩ := evalCompR_tags_suffix I H litNat bd ts1 (.cons invI ε) _ h3'
                  obtain ⟨rfl, rfl⟩ := List.append_inj (hp2.symm.trans hp3') (hl2.trans hl3'.symm)
                  have hKN := hc.tag_le_10N0 hcaps.1 htsm.1
                  have hee0 := evalExprR_sound litNat hc (Nat.zero_le _) e ts0 ε se we ts1
                    h1 hlit.1 p1 hl1 hp1 hc1 hs1
                  rw [← hWf, REnv.toAbsEnv_noI_eq (I₁ := 0) (I₂ := idx) ε hnoI] at hee0
                  have hinit := AbsVal.le_trans _ _ _ _ _ (rshp_join_left hc.hM 0 N0 _ se sb1)
                    (RShp.toAbsVal_bumpI_zero M N0 2 _ _)
                  have hbody : ∀ k, k < K →
                      AutoOKRel w sEnc pqBaseAbs A Q W
                        (.cons (RShp.toAbsVal M k N0 _ invI) (ε.toAbsEnv M idx N0))
                        (fun ρ' => RelTrue (envTl ρ') ∧ True) bd
                        (RShp.toAbsVal M (k + 1) N0 _ invI) (fun _ _ => True) (wb3.eval F M) := by
                    intro k hk
                    have hbk := autoOKRel_weaken I
                      (ihb k ((Nat.le_of_lt hk).trans hKN) ts1 (.cons invI ε) sb3 wb3 ts2
                        h3' hlit.2 p2 hl2 hp2 hc2 hs2)
                      (RShp.toAbsVal_leStep _ sb3 invI hle3) le_rfl
                    dsimp only [REnv.toAbsEnv] at hbk
                    rw [REnv.toAbsEnv_noI_eq (I₁ := k) (I₂ := idx) ε hnoI] at hbk
                    exact fun ρ' hF' hρ' _ => hbk ρ' hF' hρ' trivial
                  exact autoOKRel_of_acc (autoOKRelAcc_iter_idx_acc
                    (fun k => RShp.toAbsVal M k N0 _ invI) (fun _ _ _ => True) hFK hee0 hinit
                    (fun _ _ _ _ _ _ => trivial) hbody
                    (RShp.toAbsVal_collapseI (M := M) hc.hOn hc.hRo hc.hCap tg hcaps.1 idx _ invI)
                    (fun _ _ _ _ _ _ _ => trivial) (hwi hmt))
                · rw [ite_eq_right hle3] at h5; cases h5
              · rw [ite_eq_right hnoI] at h4; cases h4
  | consumeFirstM K l p mk ihp =>
      intro idx hIN ts ε s wp rem hr hlit pre hlen hts hcaps htsm
      simp only [evalCompR, bind, Option.bind_eq_some_iff] at hr
      obtain ⟨⟨tg, ts0⟩, hpop, ⟨⟨ll, sl⟩, wl, ts1⟩, h1, ⟨sp, wp', ts2⟩, h2,
        ⟨sm, wm, ts3⟩, h3, h4⟩ := hr
      obtain rfl := popTag_eq hpop
      have hts3 : ts3 = rem := by
        by_cases hle1 : RShp.le _ sm sl = true
        · rw [ite_eq_left hle1, Option.bind_eq_some_iff] at h4
          obtain ⟨_, _, h4⟩ := h4; cases h4; rfl
        · rw [ite_eq_right hle1] at h4; dsimp only at h4
          rw [Option.bind_eq_some_iff] at h4; obtain ⟨⟨_, _, _⟩, _, h4⟩ := h4
          rw [Option.bind_eq_some_iff] at h4; obtain ⟨⟨sm2, _, _⟩, _, h5⟩ := h4
          by_cases hle2 : RShp.le _ sm2 (RShp.join _ sl sm) = true
          · rw [ite_eq_left hle2, Option.bind_eq_some_iff] at h5
            obtain ⟨_, _, h5⟩ := h5; cases h5; rfl
          · rw [ite_eq_right hle2] at h5; cases h5
      subst hts3
      cases pre with
      | nil => simp [compLoopCaps] at hlen
      | cons t pre' =>
          simp only [List.cons_append, List.cons.injEq] at hts; obtain ⟨rfl, hts'⟩ := hts
          obtain ⟨p1, p2, p3, ⟨hl1, hp1, hc1, hs1⟩, ⟨hl2, hp2, hc2, hs2⟩, ⟨hl3, hp3, hc3, hs3⟩⟩ :=
            splitTags3 (evalExprR_tags_suffix litNat l ts0 ε _ h1)
              (evalCompR_tags_suffix I H litNat p ts1 (.cons sl ε) _ h2)
              (evalExprR_tags_suffix litNat mk ts2 (.cons sl ε) _ h3) hts' hcaps.2 htsm.2
          have hl0 := evalExprR_sound litNat hc hIN l ts0 ε (ll, sl) wl ts1 h1 hlit.1 p1 hl1 hp1 hc1 hs1
          have hFK := hc.fits_tag hcaps.1 htsm.1
          have hwc : ∀ {wp0 wm0 wt : WorkP}, WorkP.mulTag tg (wp0.add wm0) = some wt →
              0 + (wl.eval F M + min K (ll.eval idx N0) * (wp0.eval F M + wm0.eval F M)) ≤
                (wl.add wt).eval F M := fun {wp0 wm0 _} hmt => by
            rw [Nat.zero_add, WorkP.eval_add F M wp0 wm0]
            exact work_mul_le (M := M) (L := ll.eval idx N0) (wl := wl) hcaps.1 hmt
          by_cases hle1 : RShp.le _ sm sl = true
          · rw [ite_eq_left hle1, Option.bind_eq_some_iff] at h4
            obtain ⟨wt, hmt, h4⟩ := h4
            simp only [Option.some.injEq, Prod.mk.injEq] at h4; obtain ⟨rfl, rfl, _⟩ := h4
            have hl := hl0; rw [← hWf] at hl
            have hp := ihp idx hIN ts1 (.cons sl ε) sp wp' ts2 h2 hlit.2.1 p2 hl2 hp2 hc2 hs2
            have hmk := evalExprR_sound litNat hc hIN mk ts2 (.cons sl ε) sm wm ts3 h3 hlit.2.2
              p3 hl3 hp3 hc3 hs3
            rw [← hWf] at hmk
            exact autoOKRel_of_acc (autoOKRelAcc_consumeFirstM_acc hFK hl
              (fun ρ' hF' hρ' _ => hp ρ' hF' hρ' trivial)
              (fun ρ' hF' hρ' _ => hmk ρ' hF' hρ' trivial)
              (RShp.toAbsVal_le _ sm sl hle1) (AbsVal.le_refl _ _ _)
              (fun _ _ _ _ _ _ _ => trivial) (hwc hmt))
          · rw [ite_eq_right hle1] at h4; dsimp only at h4
            rw [Option.bind_eq_some_iff] at h4; obtain ⟨⟨sp2, wp2, ts2'⟩, h2', h4⟩ := h4
            rw [Option.bind_eq_some_iff] at h4; obtain ⟨⟨sm2, wm2, ts3'⟩, h3', h5⟩ := h4
            by_cases hle2 : RShp.le _ sm2 (RShp.join _ sl sm) = true
            · rw [ite_eq_left hle2, Option.bind_eq_some_iff] at h5
              obtain ⟨wt, hmt, h5⟩ := h5
              simp only [Option.some.injEq, Prod.mk.injEq] at h5; obtain ⟨rfl, rfl, _⟩ := h5
              let sj := RShp.join _ sl sm
              obtain ⟨p2', hl2', hp2'⟩ := evalCompR_tags_suffix I H litNat p ts1 (.cons sj ε) _ h2'
              obtain ⟨rfl, rfl⟩ := List.append_inj (hp2.symm.trans hp2') (hl2.trans hl2'.symm)
              obtain ⟨p3', hl3', hp3'⟩ := evalExprR_tags_suffix litNat mk ts2 (.cons sj ε) _ h3'
              obtain ⟨rfl, rfl⟩ := List.append_inj (hp3.symm.trans hp3') (hl3.trans hl3'.symm)
              have hl' := autoExprRel_weaken hl0
                (show AbsVal.Le pqBaseAbs (.list _) (RShp.toAbsVal M idx N0 (.list _) (ll, sl))
                  (ll.eval idx N0, RShp.toAbsVal M idx N0 _ sj) from
                  ⟨le_rfl, rshp_join_left hc.hM idx N0 _ sl sm⟩) le_rfl
              rw [← hWf] at hl'
              have hp := ihp idx hIN ts1 (.cons sj ε) sp2 wp2 ts2 h2' hlit.2.1 p2 hl2 hp2 hc2 hs2
              have hmk := evalExprR_sound litNat hc hIN mk ts2 (.cons sj ε) sm2 wm2 ts3 h3'
                hlit.2.2 p3 hl3 hp3 hc3 hs3
              rw [← hWf] at hmk
              exact autoOKRel_of_acc (autoOKRelAcc_consumeFirstM_acc hFK hl'
                (fun ρ' hF' hρ' _ => hp ρ' hF' hρ' trivial)
                (fun ρ' hF' hρ' _ => hmk ρ' hF' hρ' trivial)
                (RShp.toAbsVal_le _ sm2 sj hle2) (AbsVal.le_refl _ _ _)
                (fun _ _ _ _ _ _ _ => trivial) (hwc hmt))
            · rw [ite_eq_right hle2] at h5; cases h5
  | foldM K l z f ihf =>
      intro idx hIN ts ε s wp rem hr hlit pre hlen hts hcaps htsm
      simp only [evalCompR, bind, Option.bind_eq_some_iff] at hr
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
            · rw [ite_eq_left hnoI, Option.bind_eq_some_iff] at h5
              obtain ⟨⟨sf3, _, _⟩, _, h6⟩ := h5
              by_cases hle3 : RShp.leStep _ sf3 (RShp.bumpI 2 _ (RShp.join _ sz sf1)) = true
              · rw [ite_eq_left hle3, Option.bind_eq_some_iff] at h6
                obtain ⟨_, _, h6⟩ := h6; cases h6; rfl
              · rw [ite_eq_right hle3] at h6; cases h6
            · rw [ite_eq_right hnoI] at h5; cases h5
      subst hts3
      cases pre with
      | nil => simp [compLoopCaps] at hlen
      | cons t pre' =>
          simp only [List.cons_append, List.cons.injEq] at hts; obtain ⟨rfl, hts'⟩ := hts
          obtain ⟨p1, p2, p3, ⟨hl1, hp1, hc1, hs1⟩, ⟨hl2, hp2, hc2, hs2⟩, ⟨hl3, hp3, hc3, hs3⟩⟩ :=
            splitTags3 (evalExprR_tags_suffix litNat l ts0 ε _ h1)
              (evalExprR_tags_suffix litNat z ts1 ε _ h2)
              (evalCompR_tags_suffix I H litNat f ts2 (.cons sl (.cons sz ε)) _ h3) hts' hcaps.2 htsm.2
          have hl := evalExprR_sound litNat hc hIN l ts0 ε (ll, sl) wl ts1 h1 hlit.1 p1 hl1 hp1 hc1 hs1
          rw [← hWf] at hl
          have hz := evalExprR_sound litNat hc hIN z ts1 ε sz wz ts2 h2 hlit.2.1 p2 hl2 hp2 hc2 hs2
          rw [← hWf] at hz
          have hFK := hc.fits_tag hcaps.1 htsm.1
          have hwfLe : ∀ {wf wt}, WorkP.mulTag tg wf = some wt →
              0 + (wl.eval F M + wz.eval F M + K * wf.eval F M) ≤ ((wl.add wz).add wt).eval F M :=
            fun hmt => by
              rw [Nat.zero_add, ← WorkP.eval_add, ← WorkP.eval_add]
              exact Nat.add_le_add_left (WorkP.eval_mulTag hcaps.1 hmt) _
          by_cases hle1 : RShp.le _ sf1 sz = true
          · rw [ite_eq_left hle1, Option.bind_eq_some_iff] at h4
            obtain ⟨wt, hmt, h4⟩ := h4
            simp only [Option.some.injEq, Prod.mk.injEq] at h4; obtain ⟨rfl, rfl, _⟩ := h4
            have hf := autoOKRel_weaken I
              (ihf idx hIN ts2 (.cons sl (.cons sz ε)) sf1 wf1 ts3 h3 hlit.2.2 p3 hl3 hp3 hc3 hs3)
              (RShp.toAbsVal_le _ sf1 sz hle1) le_rfl
            exact autoOKRel_of_acc (autoOKRelAcc_foldM_const_acc (RInv := fun _ _ => True)
              hFK hl hz (AbsVal.le_refl _ _ _) (fun _ _ _ _ _ _ => trivial)
              (fun ρ' hF' hρ' _ => hf ρ' hF' hρ' trivial)
              (AbsVal.le_refl _ _ _) (fun _ _ _ _ _ _ _ => trivial) (hwfLe hmt))
          · rw [ite_eq_right hle1] at h4; dsimp only at h4; rw [Option.bind_eq_some_iff] at h4
            obtain ⟨⟨sf2, wf2, ts3'⟩, h3', h5⟩ := h4
            obtain ⟨p3', hl3', hp3'⟩ := evalCompR_tags_suffix I H litNat f ts2
              (.cons sl (.cons (RShp.join _ sz sf1) ε)) _ h3'
            obtain ⟨rfl, rfl⟩ := List.append_inj (hp3.symm.trans hp3') (hl3.trans hl3'.symm)
            by_cases hle2 : RShp.le _ sf2 (RShp.join _ sz sf1) = true
            · rw [ite_eq_left hle2, Option.bind_eq_some_iff] at h5
              obtain ⟨wt, hmt, h5⟩ := h5
              simp only [Option.some.injEq, Prod.mk.injEq] at h5; obtain ⟨rfl, rfl, _⟩ := h5
              have hf := autoOKRel_weaken I
                (ihf idx hIN ts2 (.cons sl (.cons (RShp.join _ sz sf1) ε)) sf2 wf2 ts3 h3'
                  hlit.2.2 p3 hl3 hp3 hc3 hs3)
                (RShp.toAbsVal_le _ sf2 _ hle2) le_rfl
              exact autoOKRel_of_acc (autoOKRelAcc_foldM_const_acc (RInv := fun _ _ => True)
                hFK hl hz (rshp_join_left hc.hM idx N0 _ sz sf1) (fun _ _ _ _ _ _ => trivial)
                (fun ρ' hF' hρ' _ => hf ρ' hF' hρ' trivial)
                (AbsVal.le_refl _ _ _) (fun _ _ _ _ _ _ _ => trivial) (hwfLe hmt))
            · rw [ite_eq_right hle2] at h5
              by_cases hnoI : (REnv.cons sl ε).noI = true
              · rw [ite_eq_left hnoI, Option.bind_eq_some_iff] at h5
                obtain ⟨⟨sf3, wf3, ts4'⟩, h4', h6⟩ := h5
                by_cases hle3 : RShp.leStep _ sf3 (RShp.bumpI 2 _ (RShp.join _ sz sf1)) = true
                · rw [ite_eq_left hle3, Option.bind_eq_some_iff] at h6
                  obtain ⟨wt, hmt, h6⟩ := h6
                  simp only [Option.some.injEq, Prod.mk.injEq] at h6; obtain ⟨rfl, rfl, _⟩ := h6
                  let invI := RShp.bumpI 2 _ (RShp.join _ sz sf1)
                  obtain ⟨p4', hl4', hp4'⟩ := evalCompR_tags_suffix I H litNat f ts2
                    (.cons sl (.cons invI ε)) _ h4'
                  obtain ⟨rfl, rfl⟩ := List.append_inj (hp3.symm.trans hp4') (hl3.trans hl4'.symm)
                  have hKN := hc.tag_le_10N0 hcaps.1 htsm.1
                  simp only [REnv.noI, Bool.and_eq_true] at hnoI
                  have hz0 := evalExprR_sound litNat hc (Nat.zero_le _) z ts1 ε sz wz ts2
                    h2 hlit.2.1 p2 hl2 hp2 hc2 hs2
                  rw [← hWf, REnv.toAbsEnv_noI_eq (I₁ := 0) (I₂ := idx) ε hnoI.2] at hz0
                  have hzLe := AbsVal.le_trans _ _ _ _ _ (rshp_join_left hc.hM 0 N0 _ sz sf1)
                    (RShp.toAbsVal_bumpI_zero M N0 2 _ _)
                  have hbody : ∀ k, k < K →
                      AutoOKRel w sEnc pqBaseAbs A Q W
                        (.cons (RShp.toAbsVal M idx N0 _ sl)
                          (.cons (RShp.toAbsVal M k N0 _ invI) (ε.toAbsEnv M idx N0)))
                        (fun ρ' => RelTrue (envTl (envTl ρ')) ∧ True) f
                        (RShp.toAbsVal M (k + 1) N0 _ invI) (fun _ _ => True) (wf3.eval F M) := by
                    intro k hk
                    have hfk := autoOKRel_weaken I
                      (ihf k ((Nat.le_of_lt hk).trans hKN) ts2 (.cons sl (.cons invI ε)) sf3 wf3 ts3
                        h4' hlit.2.2 p3 hl3 hp3 hc3 hs3)
                      (RShp.toAbsVal_leStep _ sf3 invI hle3) le_rfl
                    dsimp only [REnv.toAbsEnv] at hfk
                    rw [REnv.shp_noI_eq (I₁ := k) (I₂ := idx) _ sl hnoI.1,
                      REnv.toAbsEnv_noI_eq (I₁ := k) (I₂ := idx) ε hnoI.2] at hfk
                    exact fun ρ' hF' hρ' _ => hfk ρ' hF' hρ' trivial
                  exact autoOKRel_of_acc (autoOKRelAcc_foldM_idx_acc
                    (fun k => RShp.toAbsVal M k N0 _ invI) (fun _ _ _ => True) hFK hl hz0 hzLe
                    (fun _ _ _ _ _ _ => trivial) hbody
                    (fun m hm => RShp.toAbsVal_collapseI hc.hOn hc.hRo hc.hCap tg
                      ((hm.trans (Nat.min_le_left _ _)).trans hcaps.1) idx _ invI)
                    (fun _ _ _ _ _ _ _ _ _ => trivial) (hwfLe hmt))
                · rw [ite_eq_right hle3] at h6; cases h6
              · rw [ite_eq_right hnoI] at h5; cases h5

/-- **Top-level soundness of `evalCompR`**: produces `AutoAbsIntV2.RelAbsDomain.AutoOKRel` at `I = 0`. -/
theorem evalCompR_sound {H : RIfHooks I} (litNat : Bool := true) {w M N0 : ℕ} {F : AuthKindFuels}
    {A : AnsPred I} {Q : ∀ g : I.Tag, (I.dom g).denote → Prop} {W : SiteD pqAtomicOps I}
    {sOk : I.smp.Samp → Prop}
    (hWf : W.f = (pqAuthEMF w).opX) (hc : RegimeCtx w M N0 F)
    (hH : RIfHooksSound I H w M N0 F A Q W sOk)
    {Γ t} (c : Comp pqAtomicOps I Γ t) (ts : List FuelTag) (ε : REnv Γ)
    (s : RShp t) (wp : WorkP) (hr : evalCompR I H litNat ts ε c = some (s, wp, []))
    (hlit : CompNatLitsOk I N0 sOk c)
    (hcaps : CapsOk F (compLoopCaps I c) ts) (htsm : TagsSmall N0 ts) :
    AutoOKRel w sEnc pqBaseAbs A Q W (ε.toAbsEnv M 0 N0) RelTrue c
      (RShp.toAbsVal M 0 N0 t s) PostTrue (wp.eval F M) := by
  obtain ⟨pre, hlen, hts⟩ := evalCompR_tags_suffix I H litNat c ts ε (s, wp, []) hr
  simp only [List.append_nil] at hts; subst hts
  exact evalCompR_sound_aux I litNat hWf hc hH c 0 (Nat.zero_le _) ts ε s wp [] hr hlit
    ts hlen (List.append_nil _).symm hcaps htsm

end CompEval

end Computational.Proofs.WordRAM.Form1.Pqxdh.PqAuthRegimeComp
