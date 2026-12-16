/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import ProofLib.Core.V5.Tier1.Mem2Reg
public import ProofLib.Core.V5.MidProg.Rules
public import ProofLib.Core.V4.Tactics.Alloca
public import ProofLib.Core.V4.Tactics.ErasedStep

/-!
# Tier-1 Promoted-IR & Pure-Buffer Stepping Tactics + `MidProg` Bridges (`Tier1.Tactics`)

ISA-agnostic (`prooflib-core`, ZERO target-ISA imports) stepping tactics and Tier-1 ↔ Tier-0
(`MidProg`) bridges, reusing `CorePureEval` with zero duplicated pure-op evaluator:
1. **Tier-1 ↔ `MidProg` Bridges**: `wpProgCall_of_{mem2reg,wpPromotedBlock,bufReaches}[_noKept]`,
   `wpProgCall_of_pureReaches`, and `wpFuncM_prog{Call,TailCall,LiftedCall}*`.
2. **Pure-Buffer Tactics**: `buf_step_blk` (`buf_enter`), `buf_pure` / `buf_pure N`, `buf_step`,
   `buf_steps` / `buf_steps N`, `buf_load`, `buf_load_uninit`, `buf_store`, `buf_branch`, `buf_br`,
   `buf_ret`, `buf_split_ops`.
3. **Promoted-WP Tactics**: `funcm_step_blk` (`funcm_enter`), `funcm_pure` / `funcm_pure N`
   (using `whnfDefault` on `retArity?`/`outFields`), `funcm_step`, `funcm_steps` / `funcm_steps N`,
   `funcm_load`, `funcm_store`, `funcm_branch`, `funcm_br`, `funcm_ret`, `funcm_call`,
   `funcm_lifted_call`, `sep_pick`.
-/

set_option autoImplicit false

namespace ProofLib.Core.V5

public section

open ProofLib.V4
open AtomSep (Dfrac)
open AtomSep.IPM (IpmLogic)

/-! ## 1. Tier-1 ↔ Tier-0 (`MidProg`) Bridge Lemmas -/

private theorem midAllocaResAux_eq_boundedAllocasAux {Prop_ : Type} (L : IpmLogic Prop_) :
    ∀ (idx : Nat) (allocas : List AllocaSlot) (ab : AllocaId → BitVec 64),
      midAllocaResAux L idx allocas ab = boundedAllocasAux L idx allocas ab
  | _, [], _ => rfl
  | idx, _ :: rest, ab => by simp only [midAllocaResAux, boundedAllocasAux, midAllocaResAux_eq_boundedAllocasAux L (idx + 1) rest ab]
theorem midAllocaRes_eq_boundedAllocas {Prop_ : Type} (L : IpmLogic Prop_) (allocas : List AllocaSlot) (ab : AllocaId → BitVec 64) :
    midAllocaRes L allocas ab = boundedAllocas L allocas ab := midAllocaResAux_eq_boundedAllocasAux L 0 allocas ab
instance instV4ArchSysFrameMidArch {Prop_ : Type} (A : V4Arch Prop_) (callRec : CallHandler Prop_)
    [h : V4ArchSysFrame A] : V4ArchSysFrame (midArch A callRec) where sysFrame := h.sysFrame
instance instV4ArchSysFrameProgArch {Prop_ : Type} (A : V4Arch Prop_) (P : MidProg) (ext : A.EnvCtx) (cfg : A.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    [h : HasSyscallFrame A .erased] : V4ArchSysFrame (progArch A .erased P ext cfg onExit) where sysFrame := h.frame_l

section MidProgBridge
variable {Prop_ : Type} {A : V4Arch Prop_} {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg}
  {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
  {sym : SymId} {cc : CallConvId} {mf : MidFn} {args : List Val} {Pre : Prop_} {k : List Val → Prop_}

private theorem progArch_logic_eq : (progArch A .erased P ext cfg onExit).logic = A.logic := rfl

private theorem wpProgCall_of_boundedFnTerm (hLookup : P.fns sym = some mf) (hCc : mf.cc = cc)
    (hBody : ∀ ab, mf.abPred ab →
      let A' := progArch A .erased P ext cfg onExit
      A'.logic.Entails (A'.logic.sepConj Pre (boundedAllocas A'.logic mf.fn.allocas ab))
        (wpFnTerm A' .erased ext cfg mf.fn ab
          (fun rs => A'.logic.bupd (A'.logic.sepConj (boundedAllocas A'.logic mf.fn.allocas ab) (k rs)))
          (fun rs => A'.logic.bupd (A'.logic.sepConj (boundedAllocas A'.logic mf.fn.allocas ab) (k rs))) onExit args)) :
    A.logic.Entails Pre (wpProgCall A .erased P ext cfg onExit sym cc args k) :=
  wpProgCall_enter hLookup hCc fun ab hAb => by
    have h := hBody ab hAb; dsimp only at h; rw [progArch_logic_eq] at h; simpa only [midAllocaRes_eq_boundedAllocas] using h

theorem wpProgCall_of_mem2reg [hSys : HasSyscallFrame A .erased] (plan : Mem2RegPlan) (fuel : Nat)
    (hLookup : P.fns sym = some mf) (hCc : mf.cc = cc) (hValid : checkMem2Reg mf.fn plan = true)
    (hBody : ∀ ab, mf.abPred ab → A.logic.Entails (A.logic.sepConj Pre (planKeptRes A.logic mf.fn.allocas plan ab))
      (wpFuncM (progArch A .erased P ext cfg onExit) ext cfg onExit
        (fun (vals, _) => A.logic.bupd (A.logic.sepConj (planKeptRes A.logic mf.fn.allocas plan ab) (k vals)))
        (fun vals => A.logic.bupd (A.logic.sepConj (planKeptRes A.logic mf.fn.allocas plan ab) (k vals)))
        (runPromotedFn (promoteFn mf.fn plan) (A.symAddr ext) ab (A.tlsBase cfg) fuel args))) :
    A.logic.Entails Pre (wpProgCall A .erased P ext cfg onExit sym cc args k) :=
  wpProgCall_of_boundedFnTerm hLookup hCc fun ab hAb =>
    mem2reg_wpFnTerm_intro (progArch A .erased P ext cfg onExit) ext cfg ab onExit (hSys.frame_l cfg onExit) mf.fn plan hValid Pre k k fuel args (hBody ab hAb)
theorem wpProgCall_of_mem2reg_noKept [hSys : HasSyscallFrame A .erased] (plan : Mem2RegPlan) (fuel : Nat)
    (hLookup : P.fns sym = some mf) (hCc : mf.cc = cc) (hValid : checkMem2Reg mf.fn plan = true) (hNil : plan.kept = [])
    (hBody : ∀ ab, mf.abPred ab → A.logic.Entails Pre (wpFuncM (progArch A .erased P ext cfg onExit) ext cfg onExit
      (fun (vals, _) => k vals) k (runPromotedFn (promoteFn mf.fn plan) (A.symAddr ext) ab (A.tlsBase cfg) fuel args))) :
    A.logic.Entails Pre (wpProgCall A .erased P ext cfg onExit sym cc args k) :=
  wpProgCall_of_boundedFnTerm hLookup hCc fun ab hAb =>
    mem2reg_wpFnTerm_noKept (progArch A .erased P ext cfg onExit) ext cfg ab onExit (hSys.frame_l cfg onExit) mf.fn plan hValid hNil Pre k k fuel args (hBody ab hAb)
theorem wpProgCall_of_wpPromotedBlock (plan : Mem2RegPlan) (hLookup : P.fns sym = some mf) (hCc : mf.cc = cc)
    (hValid : checkMem2Reg mf.fn plan = true)
    (hEntry : ∀ ab, mf.abPred ab → A.logic.Entails (A.logic.sepConj Pre (planKeptRes A.logic mf.fn.allocas plan ab))
      (wpPromotedBlock (progArch A .erased P ext cfg onExit) ext cfg ab onExit mf.fn plan k k mf.fn.entry args (initRegs plan))) :
    A.logic.Entails Pre (wpProgCall A .erased P ext cfg onExit sym cc args k) :=
  wpProgCall_of_boundedFnTerm hLookup hCc fun ab hAb =>
    wpFnTerm_of_wpPromotedBlock (progArch A .erased P ext cfg onExit) ext cfg ab onExit mf.fn plan hValid Pre k k args (hEntry ab hAb)
theorem wpProgCall_of_wpPromotedBlock_noKept (plan : Mem2RegPlan) (hLookup : P.fns sym = some mf) (hCc : mf.cc = cc)
    (hValid : checkMem2Reg mf.fn plan = true) (hNil : plan.kept = [])
    (hEntry : ∀ ab, mf.abPred ab → A.logic.Entails Pre
      (wpPromotedBlock (progArch A .erased P ext cfg onExit) ext cfg ab onExit mf.fn plan k k mf.fn.entry args (initRegs plan))) :
    A.logic.Entails Pre (wpProgCall A .erased P ext cfg onExit sym cc args k) :=
  wpProgCall_of_boundedFnTerm hLookup hCc fun ab hAb =>
    wpFnTerm_of_wpPromotedBlock_noKept (progArch A .erased P ext cfg onExit) ext cfg ab onExit mf.fn plan hValid hNil Pre k k args (hEntry ab hAb)
theorem wpProgCall_of_bufReaches {rets : List Val} [hSys : HasSyscallFrame A .erased]
    (plan : Mem2RegPlan) (hLookup : P.fns sym = some mf) (hCc : mf.cc = cc) (hValid : checkMem2Reg mf.fn plan = true)
    (hBody : ∀ ab, mf.abPred ab → ∃ (m₀ m₁ : BufMem) (F : Prop_),
      A.logic.Entails (A.logic.sepConj Pre (planKeptRes A.logic mf.fn.allocas plan ab)) (A.logic.sepConj (interpBufMem A.logic m₀) F) ∧
      BufReaches (promoteFn mf.fn plan) (A.symAddr ext) ab (A.tlsBase cfg) (fun out m' => (∃ nrs, out = .ret rets nrs) ∧ m' = m₁) mf.fn.entry args (initRegs plan) m₀ ∧
      A.logic.Entails (A.logic.sepConj (interpBufMem A.logic m₁) F) (A.logic.bupd (A.logic.sepConj (planKeptRes A.logic mf.fn.allocas plan ab) (k rets)))) :
    A.logic.Entails Pre (wpProgCall A .erased P ext cfg onExit sym cc args k) :=
  wpProgCall_of_boundedFnTerm hLookup hCc fun ab hAb =>
    let ⟨m₀, m₁, F, hPre, hReach, hPost⟩ := hBody ab hAb
    wpFnTerm_of_bufReaches (progArch A .erased P ext cfg onExit) ext cfg ab onExit (hSys.frame_l cfg onExit) mf.fn plan hValid args rets m₀ m₁ Pre F k k hPre hReach hPost
theorem wpProgCall_of_bufReaches_noKept {rets : List Val} {m₀ m₁ : BufMem} {F : Prop_} [hSys : HasSyscallFrame A .erased]
    (plan : Mem2RegPlan) (hLookup : P.fns sym = some mf) (hCc : mf.cc = cc) (hValid : checkMem2Reg mf.fn plan = true) (hNil : plan.kept = [])
    (hReach : ∀ ab, mf.abPred ab → BufReaches (promoteFn mf.fn plan) (A.symAddr ext) ab (A.tlsBase cfg)
      (fun out m' => (∃ nrs, out = .ret rets nrs) ∧ m' = m₁) mf.fn.entry args (initRegs plan) m₀)
    (hPost : A.logic.Entails (A.logic.sepConj (interpBufMem A.logic m₁) F) (k rets)) :
    A.logic.Entails (A.logic.sepConj (interpBufMem A.logic m₀) F) (wpProgCall A .erased P ext cfg onExit sym cc args k) :=
  wpProgCall_of_boundedFnTerm hLookup hCc fun ab hAb =>
    wpFnTerm_of_bufReaches_noKept (progArch A .erased P ext cfg onExit) ext cfg ab onExit (hSys.frame_l cfg onExit) mf.fn plan hValid hNil args rets m₀ m₁ F k k (hReach ab hAb) hPost
theorem wpProgCall_of_pureReaches {rets : List Val} [hSys : HasSyscallFrame A .erased]
    (plan : Mem2RegPlan) (hLookup : P.fns sym = some mf) (hCc : mf.cc = cc) (hValid : checkMem2Reg mf.fn plan = true) (hNil : plan.kept = [])
    (hReach : ∀ ab, mf.abPred ab → BufReaches (promoteFn mf.fn plan) (A.symAddr ext) ab (A.tlsBase cfg)
      (fun out m' => (∃ nrs, out = .ret rets nrs) ∧ m' = []) mf.fn.entry args (initRegs plan) [])
    (hPost : A.logic.Entails Pre (k rets)) :
    A.logic.Entails Pre (wpProgCall A .erased P ext cfg onExit sym cc args k) :=
  wpProgCall_of_boundedFnTerm hLookup hCc fun ab hAb =>
    wpFnTerm_of_pureReaches (progArch A .erased P ext cfg onExit) ext cfg ab onExit (hSys.frame_l cfg onExit) mf.fn plan hValid hNil args rets Pre k k (hReach ab hAb) hPost

private def mkPointSpec (P_c : Prop_) (Q_c : List Val → Prop_) : V4CallSpec Prop_ :=
  ⟨cc, fun vs => A.logic.sepConj (A.logic.pure (vs = args)) P_c, fun _ rs => Q_c rs⟩
private theorem mkPointSpec_hasCall {P_c : Prop_} {Q_c : List Val → Prop_}
    (h : A.logic.Entails P_c (wpProgCall A .erased P ext cfg onExit sym cc args Q_c)) :
    (progArch A .erased P ext cfg onExit).hasCall ext sym cc (mkPointSpec (A := A) (cc := cc) (args := args) P_c Q_c) :=
  fun _ => A.logic.pure_sepConj_elim_left fun hEq => hEq ▸ h

theorem wpFuncM_progCall_lemma {α : Type} {kC : List Val → FuncM α} {P_callee F : Prop_} {Q_callee : List Val → Prop_}
    {post : α → Prop_} {tailPost : List Val → Prop_}
    (hSpec : A.logic.Entails P_callee (wpProgCall A .erased P ext cfg onExit sym cc args Q_callee))
    (hPre : A.logic.Entails Pre (A.logic.sepConj P_callee F))
    (hCont : ∀ rs, A.logic.Entails (A.logic.sepConj (Q_callee rs) F) (wpFuncM (progArch A .erased P ext cfg onExit) ext cfg onExit post tailPost (kC rs))) :
    A.logic.Entails Pre (wpFuncM (progArch A .erased P ext cfg onExit) ext cfg onExit post tailPost (.call sym cc args kC)) := by
  let L := A.logic
  exact L.entails_trans (L.entails_trans hPre (L.sepConj_mono (L.pure_sepConj_intro_left (rfl : args = args) (L.entails_refl _)) (L.entails_refl _)))
    (wpFuncM_call_intro (progArch A .erased P ext cfg onExit) ext cfg onExit _ (mkPointSpec_hasCall hSpec) fun rs => by rw [progArch_logic_eq, L.sepConj_comm]; exact hCont rs)
theorem wpFuncM_progCall_spec {α : Type} {kC : List Val → FuncM α} {F : Prop_} {S : MidSpec Prop_} {post : α → Prop_} {tailPost : List Val → Prop_}
    (hSpec : MidSpecOk A .erased P ext cfg onExit sym cc S) (hPre : A.logic.Entails Pre (A.logic.sepConj (S.pre args) F))
    (hCont : ∀ rs, A.logic.Entails (A.logic.sepConj (S.post args rs) F) (wpFuncM (progArch A .erased P ext cfg onExit) ext cfg onExit post tailPost (kC rs))) :
    A.logic.Entails Pre (wpFuncM (progArch A .erased P ext cfg onExit) ext cfg onExit post tailPost (.call sym cc args kC)) :=
  wpFuncM_progCall_lemma (hSpec args) hPre hCont

/-- Tier-1 `bupd`-precondition internal call in `wpFuncM` under `progArch`: absorbs `|==>` via
    `wpProgCall_bupd_elim` and frames `F` across the call. -/
theorem wpFuncM_progCall_bupd {α : Type} {kC : List Val → FuncM α} {P_callee F : Prop_} {Q_callee : List Val → Prop_}
    {post : α → Prop_} {tailPost : List Val → Prop_} [hSys : HasSyscallFrame A .erased]
    (hSpec : A.logic.Entails P_callee (wpProgCall A .erased P ext cfg onExit sym cc args Q_callee))
    (hPre : A.logic.Entails Pre (A.logic.bupd (A.logic.sepConj P_callee F)))
    (hCont : ∀ rs, A.logic.Entails (A.logic.sepConj (Q_callee rs) F)
      (wpFuncM (progArch A .erased P ext cfg onExit) ext cfg onExit post tailPost (kC rs))) :
    A.logic.Entails Pre
      (wpFuncM (progArch A .erased P ext cfg onExit) ext cfg onExit post tailPost (.call sym cc args kC)) := by
  let L := A.logic
  have hFramed : L.Entails (L.sepConj P_callee F)
      (wpProgCall A .erased P ext cfg onExit sym cc args (fun rs => L.sepConj (Q_callee rs) F)) := by
    rw [L.sepConj_comm]
    refine L.entails_trans (L.sepConj_mono (L.entails_refl _) hSpec)
      (L.entails_trans (wpProgCall_frame_l A .erased P ext cfg onExit (hSys.frame_l cfg onExit) sym cc args Q_callee F) ?_)
    exact wpProgCall_mono A .erased P ext cfg onExit fun rs => by
      rw [L.sepConj_comm]; exact L.entails_refl _
  have hBupd : L.Entails Pre
      (wpProgCall A .erased P ext cfg onExit sym cc args (fun rs => L.sepConj (Q_callee rs) F)) :=
    wpProgCall_bupd hPre hFramed
  exact L.entails_trans (L.entails_of_eq (L.sepConj_emp Pre).symm) <|
    L.entails_trans (L.sepConj_mono (L.pure_sepConj_intro_left (rfl : args = args) (L.entails_refl _)) (L.entails_refl _)) <|
      wpFuncM_call_intro (progArch A .erased P ext cfg onExit) ext cfg onExit _ (mkPointSpec_hasCall hBupd) fun rs => by
        rw [progArch_logic_eq, L.emp_sepConj]; exact hCont rs

/-- Tier-1 `bupd`-precondition external call in `wpFuncM` under `progArch` (`P.fns sym = none`):
    absorbs `|==>` before entering the external call and frames `F` across it. -/
theorem wpFuncM_call_bupd {α : Type} {kC : List Val → FuncM α} {spec : V4CallSpec Prop_}
    {F : Prop_} {post : α → Prop_} {tailPost : List Val → Prop_} [hSys : HasSyscallFrame A .erased]
    (hNone : P.fns sym = none) (hExt : A.hasCall ext sym cc spec)
    (hPre : A.logic.Entails Pre (A.logic.bupd (A.logic.sepConj (spec.pre args) F)))
    (hCont : ∀ rs, A.logic.Entails (A.logic.sepConj (spec.post args rs) F)
      (wpFuncM (progArch A .erased P ext cfg onExit) ext cfg onExit post tailPost (kC rs))) :
    A.logic.Entails Pre
      (wpFuncM (progArch A .erased P ext cfg onExit) ext cfg onExit post tailPost (.call sym cc args kC)) :=
  wpFuncM_progCall_bupd
    (P_callee := spec.pre args) (Q_callee := spec.post args)
    (wpProgCall_ext hNone hExt (A.logic.entails_of_eq (A.logic.sepConj_emp _).symm) fun rs => by
      rw [A.logic.sepConj_emp]; exact A.logic.entails_refl _)
    hPre hCont
theorem wpFuncM_progTailCall_lemma {α : Type} {P_callee F : Prop_} {Q_callee : List Val → Prop_} {post : α → Prop_} {tailPost : List Val → Prop_}
    (hSpec : A.logic.Entails P_callee (wpProgCall A .erased P ext cfg onExit sym cc args Q_callee))
    (hPre : A.logic.Entails Pre (A.logic.sepConj P_callee F)) (hCont : ∀ rs, A.logic.Entails (A.logic.sepConj (Q_callee rs) F) (tailPost rs)) :
    A.logic.Entails Pre (wpFuncM (progArch A .erased P ext cfg onExit) ext cfg onExit post tailPost (.tailCall sym cc args)) := by
  let L := A.logic
  exact L.entails_trans (L.entails_trans hPre (L.sepConj_mono (L.pure_sepConj_intro_left (rfl : args = args) (L.entails_refl _)) (L.entails_refl _)))
    (wpFuncM_tailCall_intro (progArch A .erased P ext cfg onExit) ext cfg onExit _ (mkPointSpec_hasCall hSpec) fun rs => by rw [progArch_logic_eq, L.sepConj_comm]; exact hCont rs)
theorem wpFuncM_progLiftedCall_lemma {α : Type} {cells : List (BitVec 64 × MemW × Option Val)} {kC : List Val → List (Option Val) → FuncM α}
    {P_callee F : Prop_} {Q_callee : List Val → Prop_} {post : α → Prop_} {tailPost : List Val → Prop_} [hSys : HasSyscallFrame A .erased]
    (hSpec : A.logic.Entails P_callee (wpProgCall A .erased P ext cfg onExit sym cc args Q_callee))
    (hPre : A.logic.Entails (A.logic.sepConj Pre (outCellsRes A.logic cells)) (A.logic.sepConj P_callee F))
    (hPost : ∀ rs, A.logic.Entails (A.logic.sepConj F (Q_callee rs)) (A.logic.sepExistsT fun nextVals : List (Option Val) =>
      A.logic.sepConj (A.logic.pure (nextVals.length = cells.length ∧ outValsWf cells nextVals))
        (A.logic.sepConj (outCellsRes A.logic (updateCellVals cells nextVals)) (wpFuncM (progArch A .erased P ext cfg onExit) ext cfg onExit post tailPost (kC rs nextVals))))) :
    A.logic.Entails Pre (wpFuncM (progArch A .erased P ext cfg onExit) ext cfg onExit post tailPost (.liftedCall sym cc args cells kC)) := by
  let L := A.logic
  have hFramed : L.Entails (L.sepConj P_callee F) (wpProgCall A .erased P ext cfg onExit sym cc args (fun rs => L.sepConj F (Q_callee rs))) := by
    rw [L.sepConj_comm]; exact L.entails_trans (L.sepConj_mono (L.entails_refl _) hSpec) (wpProgCall_frame_l A .erased P ext cfg onExit (hSys.frame_l cfg onExit) sym cc args Q_callee F)
  exact L.entails_trans (L.entails_of_eq (L.sepConj_emp Pre).symm)
    (wpFuncM_liftedCall_intro (progArch A .erased P ext cfg onExit) ext cfg onExit _ (mkPointSpec_hasCall hFramed)
      (L.entails_trans hPre (L.pure_sepConj_intro_left (rfl : args = args) (L.entails_refl _))) fun rs => by rw [progArch_logic_eq, L.emp_sepConj]; exact hPost rs)
theorem wpFuncM_progLiftedCall_1_lemma {α : Type} {addr : BitVec 64} {w : MemW} {curVal : Option Val} {kC : List Val → List (Option Val) → FuncM α}
    {P_callee F : Prop_} {Q_callee : List Val → Prop_} {post : α → Prop_} {tailPost : List Val → Prop_} [hSys : HasSyscallFrame A .erased]
    (hSpec : A.logic.Entails P_callee (wpProgCall A .erased P ext cfg onExit sym cc args Q_callee))
    (hPre : A.logic.Entails (A.logic.sepConj Pre (outCellRes A.logic (addr, w, curVal))) (A.logic.sepConj P_callee F))
    (hPost : ∀ rs, A.logic.Entails (A.logic.sepConj F (Q_callee rs)) (A.logic.sepExistsT fun nextVal : Option Val =>
      A.logic.sepConj (A.logic.pure (match nextVal with | none => True | some v => v.ty = w.toTy))
        (A.logic.sepConj (outCellRes A.logic (addr, w, nextVal)) (wpFuncM (progArch A .erased P ext cfg onExit) ext cfg onExit post tailPost (kC rs [nextVal]))))) :
    A.logic.Entails Pre (wpFuncM (progArch A .erased P ext cfg onExit) ext cfg onExit post tailPost (.liftedCall sym cc args [(addr, w, curVal)] kC)) := by
  let L := A.logic
  refine wpFuncM_progLiftedCall_lemma hSpec (by simp only [outCellsRes, L.sepConj_emp]; exact hPre) fun rs =>
    L.entails_trans (hPost rs) (L.sepExistsT_elim fun nv => L.entails_trans ?_ (L.sepExistsT_intro _ [nv]))
  refine L.pure_sepConj_elim_left fun hTy => L.pure_sepConj_intro_left ⟨rfl, ⟨hTy, trivial⟩⟩ ?_
  simp only [updateCellVals, outCellsRes, L.sepConj_emp]; exact L.entails_refl _

end MidProgBridge

/-! ## 2. Explicit-Value Stepping Lemmas for `BufFuncMReaches` & `wpFuncM` -/

section BufStepLemmas
variable {α : Type} {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
  {rest : List PromotedOp} {env : List Val} {regs : RegEnv} {k : List Val → RegEnv → FuncM α} {m : BufMem} {Q : α → BufMem → Prop}

theorem buf_step_pure_val {pop : CorePureOp} {argVars : List VarId} {v : Val}
    (hVal : evalCorePureOp symAddr ab tls pop (envGetList env argVars) = v)
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (v :: env) regs k) Q) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.pure pop argVars) :: rest) env regs k) Q := by simp only [evalPromotedOps, hVal]; exact hCont
theorem buf_step_regLoad_val {idx : Nat} {w : MemW} {v : Val} (hGet : regGet regs idx = some v)
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (v :: env) regs k) Q) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.regLoad idx w :: rest) env regs k) Q := by simp only [evalPromotedOps, hGet]; exact hCont
theorem buf_step_regStore_val {idx : Nat} {w : MemW} {valVar : VarId} {regs' : RegEnv} {v : Val}
    (hNorm : normStoreVal w (envGet env valVar) = v) (hSet : regSet regs idx v = regs')
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest env regs' k) Q) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.regStore idx w valVar :: rest) env regs k) Q := by simp only [evalPromotedOps, hNorm, hSet]; exact hCont
theorem buf_step_load_at {w : MemW} {addrVar : VarId} (idx : Nat) {c : BufCell} {addr : BitVec 64} {v : Val}
    (hAddr : (envGet env addrVar).as64 = addr) (hAt : m[idx]? = some c) (hRead : c.read addr w = some v)
    (hCont : BufFuncMReaches m (evalPromotedOps symAddr ab tls rest (v :: env) regs k) Q) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.load w addrVar) :: rest) env regs k) Q := by simp only [evalPromotedOps, hAddr]; exact BufFuncMReaches.load_at hAt hRead hCont
theorem buf_step_store_at {w : MemW} {addrVar valVar : VarId} (idx : Nat) {c : BufCell} {addr : BitVec 64} {v : Val} {cs' : List BufCell}
    (hAddr : (envGet env addrVar).as64 = addr) (hVal : envGet env valVar = v) (hAt : m[idx]? = some c) (hWrite : c.write addr w v = some cs')
    (hCont : BufFuncMReaches (BufMem.replaceAt m idx cs') (evalPromotedOps symAddr ab tls rest env regs k) Q) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.store w addrVar valVar) :: rest) env regs k) Q := by simp only [evalPromotedOps, hAddr, hVal]; exact BufFuncMReaches.store_at hAt hWrite hCont
theorem buf_step_store_at_eq {w : MemW} {addrVar valVar : VarId} (idx : Nat) {c : BufCell} {addr : BitVec 64} {v : Val} {cs' : List BufCell} {m' : BufMem}
    (hAddr : (envGet env addrVar).as64 = addr) (hVal : envGet env valVar = v) (hAt : m[idx]? = some c) (hWrite : c.write addr w v = some cs')
    (hRep : BufMem.replaceAt m idx cs' = m')
    (hCont : BufFuncMReaches m' (evalPromotedOps symAddr ab tls rest env regs k) Q) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.store w addrVar valVar) :: rest) env regs k) Q := by
  subst hRep; exact buf_step_store_at idx hAddr hVal hAt hWrite hCont
theorem buf_step_load_uninit_exact_at {w : MemW} {addrVar : VarId} (idx : Nat) {base : BitVec 64}
    (hAddr : (envGet env addrVar).as64 = base) (hAt : m[idx]? = some (.uninit base w.bytes))
    (hCont : ∀ bs : List (BitVec 8), bs.length = w.bytes → BufFuncMReaches (BufMem.replaceAt m idx [.init base .full bs]) (evalPromotedOps symAddr ab tls rest (Val.decodeLE w bs :: env) regs k) Q) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.load w addrVar) :: rest) env regs k) Q := by simp only [evalPromotedOps, hAddr]; exact BufFuncMReaches.load_uninit_exact_at hAt hCont
theorem buf_step_load_uninit_exact_at_eq {w : MemW} {addrVar : VarId} (idx : Nat) {base : BitVec 64}
    {mkM' : List (BitVec 8) → BufMem}
    (hAddr : (envGet env addrVar).as64 = base) (hAt : m[idx]? = some (.uninit base w.bytes))
    (hRep : ∀ bs : List (BitVec 8), BufMem.replaceAt m idx [.init base .full bs] = mkM' bs)
    (hCont : ∀ bs : List (BitVec 8), bs.length = w.bytes → BufFuncMReaches (mkM' bs) (evalPromotedOps symAddr ab tls rest (Val.decodeLE w bs :: env) regs k) Q) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls (.orig (.load w addrVar) :: rest) env regs k) Q :=
  buf_step_load_uninit_exact_at idx hAddr hAt fun bs hLen => by rw [hRep bs]; exact hCont bs hLen
theorem buf_step_term_ret {retVars : List VarId} {vs : List Val} {QS : StepOutcome → BufMem → Prop}
    (hVs : envGetList env retVars = vs) (hQ : QS (.ret vs regs) m) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls [] env regs (fun e r => evalPromotedTerm (.ret retVars) e r)) QS := by simp only [evalPromotedOps, evalPromotedTerm, hVs]; exact BufFuncMReaches.ret hQ
theorem buf_step_term_br {tgt : BlockId} {argVars : List VarId} {vs : List Val} {QS : StepOutcome → BufMem → Prop}
    (hVs : envGetList env argVars = vs) (hQ : QS (.jump tgt vs regs) m) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls [] env regs (fun e r => evalPromotedTerm (.br tgt argVars) e r)) QS := by simp only [evalPromotedOps, evalPromotedTerm, hVs]; exact BufFuncMReaches.ret hQ
theorem buf_step_term_condBr {condVar : VarId} {tb : BlockId} {tArgs : List VarId} {eb : BlockId} {eArgs : List VarId}
    {b : Bool} {tvs evs : List Val} {QS : StepOutcome → BufMem → Prop}
    (hCond : (envGet env condVar).asBool = b) (hT : envGetList env tArgs = tvs) (hE : envGetList env eArgs = evs)
    (hQ : if b then QS (.jump tb tvs regs) m else QS (.jump eb evs regs) m) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls [] env regs (fun e r => evalPromotedTerm (.condBr condVar tb tArgs eb eArgs) e r)) QS := by
  simp only [evalPromotedOps, evalPromotedTerm, hCond, hT, hE]; cases b <;> simpa only [Bool.false_eq_true, ↓reduceIte] using BufFuncMReaches.ret hQ

@[expose] def allOrigPure : List PromotedOp → Bool | [] => true | .orig (.pure _ _) :: tl => allOrigPure tl | _ => false
theorem evalPromotedOps_split_pure (ops₁ ops₂ : List PromotedOp) (hPure : allOrigPure ops₁ = true) (env0 : List Val) (regs0 : RegEnv) (k0 : List Val → RegEnv → FuncM α) :
    evalPromotedOps symAddr ab tls (ops₁ ++ ops₂) env0 regs0 k0 = evalPromotedOps symAddr ab tls ops₁ env0 regs0 (fun e' r' => evalPromotedOps symAddr ab tls ops₂ e' r' k0) := by
  induction ops₁ generalizing env0 with
  | nil => rfl
  | cons op _ ih => cases op with | orig o => (cases o with | pure _ _ => exact ih hPure _ | _ => cases hPure) | _ => cases hPure
theorem buf_split_ops (n : Nat) {ops : List PromotedOp} (hPure : allOrigPure (ops.take n) = true)
    (h : BufFuncMReaches m (evalPromotedOps symAddr ab tls (ops.take n) env regs (fun e' r' => evalPromotedOps symAddr ab tls (ops.drop n) e' r' k)) Q) :
    BufFuncMReaches m (evalPromotedOps symAddr ab tls ops env regs k) Q := by rw [← List.take_append_drop n ops, evalPromotedOps_split_pure _ _ hPure]; exact h

end BufStepLemmas

section FuncMStepLemmas
variable {Prop_ α : Type} {A : V4Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
  {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
  {post : α → Prop_} {tailPost : List Val → Prop_} {P : Prop_}
  {rest : List PromotedOp} {env : List Val} {regs : RegEnv} {k : List Val → RegEnv → FuncM α}

theorem funcm_step_pure_val {pop : CorePureOp} {argVars : List VarId} {v : Val}
    (hVal : evalCorePureOp (A.symAddr envCtx) ab (A.tlsBase cfg) pop (envGetList env argVars) = v)
    (hCont : A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg) rest (v :: env) regs k))) :
    A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg) (.orig (.pure pop argVars) :: rest) env regs k)) := by simp only [evalPromotedOps, hVal]; exact hCont
theorem funcm_step_regLoad_val {idx : Nat} {w : MemW} {v : Val} (hGet : regGet regs idx = some v)
    (hCont : A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg) rest (v :: env) regs k))) :
    A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg) (.regLoad idx w :: rest) env regs k)) := by simp only [evalPromotedOps, hGet]; exact hCont
theorem funcm_step_regStore_val {idx : Nat} {w : MemW} {valVar : VarId} {regs' : RegEnv} {v : Val}
    (hNorm : normStoreVal w (envGet env valVar) = v) (hSet : regSet regs idx v = regs')
    (hCont : A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg) rest env regs' k))) :
    A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg) (.regStore idx w valVar :: rest) env regs k)) := by simp only [evalPromotedOps, hNorm, hSet]; exact hCont
theorem funcm_step_term_ret {postS : StepOutcome → Prop_} {retVars : List VarId} {vs : List Val}
    (hVs : envGetList env retVars = vs) (hCont : A.logic.Entails P (postS (.ret vs regs))) :
    A.logic.Entails P (wpFuncM A envCtx cfg onExit postS tailPost (evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg) [] env regs (fun e r => evalPromotedTerm (.ret retVars) e r))) := by simp only [evalPromotedOps, evalPromotedTerm, hVs, wpFuncM]; exact hCont
theorem funcm_step_term_br {postS : StepOutcome → Prop_} {tgt : BlockId} {argVars : List VarId} {vs : List Val}
    (hVs : envGetList env argVars = vs) (hCont : A.logic.Entails P (postS (.jump tgt vs regs))) :
    A.logic.Entails P (wpFuncM A envCtx cfg onExit postS tailPost (evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg) [] env regs (fun e r => evalPromotedTerm (.br tgt argVars) e r))) := by simp only [evalPromotedOps, evalPromotedTerm, hVs, wpFuncM]; exact hCont
theorem funcm_step_term_condBr {postS : StepOutcome → Prop_} {condVar : VarId} {tb : BlockId} {tArgs : List VarId} {eb : BlockId} {eArgs : List VarId}
    {b : Bool} {tvs evs : List Val} (hCond : (envGet env condVar).asBool = b) (hT : envGetList env tArgs = tvs) (hE : envGetList env eArgs = evs)
    (hCont : A.logic.Entails P (if b then postS (.jump tb tvs regs) else postS (.jump eb evs regs))) :
    A.logic.Entails P (wpFuncM A envCtx cfg onExit postS tailPost (evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg) [] env regs (fun e r => evalPromotedTerm (.condBr condVar tb tArgs eb eArgs) e r))) := by
  simp only [evalPromotedOps, evalPromotedTerm, hCond, hT, hE]; cases b <;> simpa only [Bool.false_eq_true, ↓reduceIte, wpFuncM] using hCont
theorem funcm_step_term_tailCall {postS : StepOutcome → Prop_} {sym : SymId} {cc : CallConvId} {argVars : List VarId} {vs : List Val}
    (hVs : envGetList env argVars = vs) (hCont : A.logic.Entails P (wpFuncM A envCtx cfg onExit postS tailPost (.tailCall sym cc vs))) :
    A.logic.Entails P (wpFuncM A envCtx cfg onExit postS tailPost (evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg) [] env regs (fun e r => evalPromotedTerm (.tailCall sym cc argVars) e r))) := by simp only [evalPromotedOps, evalPromotedTerm, hVs]; exact hCont
theorem funcm_step_call_val {sym : SymId} {cc : CallConvId} {argVars : List VarId} {vs : List Val} (hVs : envGetList env argVars = vs)
    (hCont : A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (.call sym cc vs fun rs => evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg) rest (rs.reverse ++ env) regs k))) :
    A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg) (.orig (.call sym cc argVars) :: rest) env regs k)) := by simp only [evalPromotedOps, hVs]; exact hCont
theorem funcm_step_callGuard_val {sym : SymId} {cc : CallConvId} {argVars : List VarId} {retArity : Nat} {vs : List Val} (hVs : envGetList env argVars = vs)
    (hCont : A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (.call sym cc vs fun rs =>
      if rs.length == retArity then evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg) rest (rs.reverse ++ env) regs k else .unreachable))) :
    A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg) (.callGuard sym cc argVars retArity :: rest) env regs k)) := by simp only [evalPromotedOps, hVs]; exact hCont
theorem funcm_step_liftedCall_val {sym : SymId} {cc : CallConvId} {argVars : List VarId} {outFields : List (Nat × PromotedField)}
    {retArity? retArityNorm : Option Nat} {vs : List Val} {cells : List (BitVec 64 × MemW × Option Val)} {fieldIdxs : List Nat}
    (hVs : envGetList env argVars = vs) (hCells : outFields.map (fun (idx, f) => (ab f.slot + BitVec.ofNat 64 f.off, f.w, regGet regs idx)) = cells)
    (hIdxs : outFields.map Prod.fst = fieldIdxs) (hArity : retArity? = retArityNorm)
    (hCont : A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (.liftedCall sym cc vs cells fun rs newVals =>
      let regs' := regSetMany regs fieldIdxs newVals
      match retArityNorm with
      | none => evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg) rest (rs.reverse ++ env) regs' k
      | some r => if rs.length == r then evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg) rest (rs.reverse ++ env) regs' k else .unreachable))) :
    A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg) (.liftedCall sym cc argVars outFields retArity? :: rest) env regs k)) := by
  subst hVs hCells hIdxs hArity; cases retArity? <;> exact hCont
theorem funcm_step_load_val {w : MemW} {addrVar : VarId} {addr : BitVec 64} (hAddr : (envGet env addrVar).as64 = addr)
    (hCont : A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (.load w addr fun v => evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg) rest (v :: env) regs k))) :
    A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg) (.orig (.load w addrVar) :: rest) env regs k)) := by simp only [evalPromotedOps, hAddr]; exact hCont
theorem funcm_step_store_val {w : MemW} {addrVar valVar : VarId} {addr : BitVec 64} {v : Val}
    (hAddr : (envGet env addrVar).as64 = addr) (hVal : envGet env valVar = v)
    (hCont : A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (.store w addr v fun () => evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg) rest env regs k))) :
    A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg) (.orig (.store w addrVar valVar) :: rest) env regs k)) := by simp only [evalPromotedOps, hAddr, hVal]; exact hCont
theorem funcm_step_isaRaw_val {id : RawId} {argVars : List VarId} {vs : List Val} (hVs : envGetList env argVars = vs)
    (hCont : A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (.isaRaw id vs fun outs => evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg) rest (outs.reverse ++ env) regs k))) :
    A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg) (.orig (.isaRaw id argVars) :: rest) env regs k)) := by simp only [evalPromotedOps, hVs]; exact hCont
theorem funcm_load_ptsTo_pulled {w : MemW} {a : BitVec 64} {kL : Val → FuncM α} {dq : Dfrac} {bs : List (BitVec 8)} {F : Prop_}
    (hPull : P = A.logic.sepConj (A.logic.ptsTo a dq bs) F) (hLen : bs.length = w.bytes)
    (hK : A.logic.Entails (A.logic.sepConj F (A.logic.ptsTo a dq bs)) (wpFuncM A envCtx cfg onExit post tailPost (kL (Val.decodeLE w bs)))) :
    A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (.load w a kL)) := by rw [hPull]; exact wpFuncM_load_ptsTo A envCtx cfg onExit hLen hK
theorem funcm_load_slice_pulled {w : MemW} {base addr : BitVec 64} {off : Nat} {kL : Val → FuncM α}
    {dq : Dfrac} {bs : List (BitVec 8)} {F : Prop_}
    (hPull : P = A.logic.sepConj (A.logic.ptsTo base dq bs) F)
    (hAddr : addr = base + BitVec.ofNat 64 off) (hBound : off + w.bytes ≤ bs.length)
    (hK : A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (kL (Val.decodeLE w ((bs.drop off).take w.bytes))))) :
    A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (.load w addr kL)) := by
  letI : IpmLogic Prop_ := A.logic
  subst hAddr; rw [hPull]
  have hFocus := AtomSep.IPM.EnvsEntails.ptsTo_focus_ro_wandG (L := A.logic)
    (base := base) (dq := dq) (bs := bs) (off := off) (len := w.bytes) hBound
  refine A.logic.entails_trans (IpmLogic.sepConj_mono_left F hFocus) ?_
  rw [A.logic.sepConj_assoc]
  have hLen : ((bs.drop off).take w.bytes).length = w.bytes := by
    simp [List.length_take, List.length_drop]; omega
  refine wpFuncM_load_ptsTo A envCtx cfg onExit hLen ?_
  rw [A.logic.sepConj_comm, ← A.logic.sepConj_assoc]
  refine A.logic.entails_trans (IpmLogic.sepConj_mono_left F (IpmLogic.sepImp_mp_symm _ _)) ?_
  rwa [← hPull]
theorem funcm_load_byte0_eq_pulled {base : BitVec 64} {kL : Val → FuncM α}
    {dq : Dfrac} {bs tail : List (BitVec 8)} {b0 : BitVec 8} {F : Prop_}
    (hPull : P = A.logic.sepConj (A.logic.ptsTo base dq bs) F)
    (hCons : bs = b0 :: tail)
    (hK : A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (kL (.int .w8 b0)))) :
    A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (.load .w8 base kL)) := by
  have hBound : 0 + MemW.w8.bytes ≤ bs.length := by rw [hCons]; simp [MemW.bytes]
  refine funcm_load_slice_pulled hPull (BitVec.add_zero base).symm hBound ?_
  have hTake : Val.decodeLE .w8 ((bs.drop 0).take MemW.w8.bytes) = .int .w8 b0 := by
    rw [hCons]; rfl
  rwa [hTake]
theorem funcm_load_uninit_pulled {w : MemW} {a : BitVec 64} {kL : Val → FuncM α} {F : Prop_}
    (hPull : P = A.logic.sepConj (A.logic.ptsToUninit a w.bytes) F)
    (hK : ∀ bs : List (BitVec 8), bs.length = w.bytes → A.logic.Entails (A.logic.sepConj F (A.logic.ptsTo a .full bs)) (wpFuncM A envCtx cfg onExit post tailPost (kL (Val.decodeLE w bs)))) :
    A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (.load w a kL)) := by rw [hPull]; exact wpFuncM_load_uninit A envCtx cfg onExit hK
theorem funcm_store_full_pulled {w : MemW} {a : BitVec 64} {v : Val} {kS : Unit → FuncM α} {oldBs : List (BitVec 8)} {F : Prop_}
    (hPull : P = A.logic.sepConj (A.logic.ptsTo a .full oldBs) F) (hLen : oldBs.length = w.bytes)
    (hK : A.logic.Entails (A.logic.sepConj F (A.logic.ptsTo a .full (Val.encodeLE w v))) (wpFuncM A envCtx cfg onExit post tailPost (kS ()))) :
    A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (.store w a v kS)) := by rw [hPull]; exact wpFuncM_store_full A envCtx cfg onExit hLen hK
theorem funcm_store_uninit_pulled {w : MemW} {a : BitVec 64} {v : Val} {kS : Unit → FuncM α} {F : Prop_}
    (hPull : P = A.logic.sepConj (A.logic.ptsToUninit a w.bytes) F)
    (hK : A.logic.Entails (A.logic.sepConj F (A.logic.ptsTo a .full (Val.encodeLE w v))) (wpFuncM A envCtx cfg onExit post tailPost (kS ()))) :
    A.logic.Entails P (wpFuncM A envCtx cfg onExit post tailPost (.store w a v kS)) := by rw [hPull]; exact wpFuncM_store_uninit A envCtx cfg onExit hK

end FuncMStepLemmas

theorem sep_pick_entails {Prop_ : Type} [L : IpmLogic Prop_] {P T R Q : Prop_}
    (hEq : P = L.sepConj T R) (hGoal : L.Entails (L.sepConj T R) Q) : L.Entails P Q := by rw [hEq]; exact hGoal

end

/-! ## 3. Kernel-Safe MetaM Engine (Reusing `CorePureEval`) -/

meta section

open Lean Meta Elab Tactic AtomSep.IPM ProofLib.V4.Tactics

private def valTy : Expr := mkConst ``ProofLib.V4.Val
private def listValTy : Expr := mkApp (mkConst ``List [Level.zero]) valTy
private def optValTy : Expr := mkApp (mkConst ``Option [Level.zero]) valTy
private def someVal (v : Expr) : Expr := mkApp2 (mkConst ``Option.some [Level.zero]) valTy v
private def finishGoal (g : MVarId) (subTy : Expr) (mkPf : Expr → Expr) : TacticM Bool := do
  let mv ← mkFreshExprMVar subTy; g.assign (mkPf mv); replaceMainGoal [mv.mvarId!]; return true

private partial def unpackListDefault (e : Expr) (whnfHd : Bool := false) : MetaM (List Expr × Option Expr) := do
  let e' ← whnfDefault e
  if e'.isAppOfArity ``List.nil 1 then return ([], none)
  else if e'.isAppOfArity ``List.cons 3 then
    let hd ← if whnfHd then whnfDefault e'.getAppArgs[1]! else pure e'.getAppArgs[1]!
    let (tl, rest?) ← unpackListDefault e'.getAppArgs[2]! whnfHd; return (hd :: tl, rest?)
  else return ([], some e')
private partial def unpackRegEnv (e : Expr) : MetaM (List Expr × Option Expr) := do
  let e' ← whnfR e
  let e' ← if e'.isAppOfArity ``List.nil 1 || e'.isAppOfArity ``List.cons 3 then pure e' else whnfDefault e'
  if e'.isAppOfArity ``List.nil 1 then return ([], none)
  else if e'.isAppOfArity ``List.cons 3 then
    let (tl, rest?) ← unpackRegEnv e'.getAppArgs[2]!; return (e'.getAppArgs[1]! :: tl, rest?)
  else return ([], some e)
public def evalEnvAs64Pf (envExpr idxExpr : Expr) : MetaM (Expr × Expr) := do
  let (rawVal, hGet) ← evalEnvGetPf envExpr idxExpr; let v' ← whnfR rawVal
  let hAs0 ← mkCongrArg (mkConst ``ProofLib.V4.Val.as64) hGet
  if v'.isAppOfArity ``ProofLib.V4.Val.int 2 then
    if ← withTransparency .reducible <| isDefEq v'.getAppArgs[0]! (mkConst ``ProofLib.V4.W.w64) then
      return (v'.getAppArgs[1]!, ← mkEqTrans hAs0 (mkApp (mkConst ``val_as64_int) v'.getAppArgs[1]!))
  return (mkApp (mkConst ``ProofLib.V4.Val.as64) rawVal, hAs0)
public def evalEnvAsBoolPf (envExpr idxExpr : Expr) : MetaM (Expr × Expr) := do
  let (rawVal, hGet) ← evalEnvGetPf envExpr idxExpr; let v' ← whnfR rawVal
  let hAs0 ← mkCongrArg (mkConst ``ProofLib.V4.Val.asBool) hGet
  if v'.isAppOfArity ``ProofLib.V4.Val.bool 1 then
    return (v'.getAppArgs[0]!, ← mkEqTrans hAs0 (mkApp (mkConst ``val_asBool_bool) v'.getAppArgs[0]!))
  return (mkApp (mkConst ``ProofLib.V4.Val.asBool) rawVal, hAs0)
private def extractTermFromCont? (k : Expr) : MetaM (Option Expr) := do
  let k' ← whnfR k
  if k'.isAppOfArity ``evalPromotedTerm 1 && !k'.getAppArgs[0]!.hasLooseBVars then
    return some (← whnfR k'.getAppArgs[0]!)
  match k' with
  | .lam _ _ (.lam _ _ body _) _ =>
      if body.isAppOfArity ``evalPromotedTerm 3 && !body.getAppArgs[0]!.hasLooseBVars then
        return some (← whnfR body.getAppArgs[0]!)
      return none
  | .lam _ _ body _ =>
      if body.isAppOfArity ``evalPromotedTerm 2 && !body.getAppArgs[0]!.hasLooseBVars then
        return some (← whnfR body.getAppArgs[0]!)
      return none
  | _ => return none
private partial def unfoldToConst? (target : Name) (e : Expr) : MetaM (Option Expr) := do
  let e' ← whnfR e; if e'.getAppFn.constName? == some target then return some e'
  if let some e'' ← unfoldDefinition? e' then return ← unfoldToConst? target e'' else return none
private def stripGoalMData : TacticM Expr := do
  let g ← getMainGoal; let gType0 ← g.withContext <| instantiateMVars (← g.getType)
  let gType := gType0.consumeMData; if gType0.isMData then replaceMainGoal [← g.withContext <| g.replaceTargetDefEq gType]
  return gType
/-- Resolve `fn.blocks[bid]? = some blk` linearly (using `reduceL2RaiseFnBlockProof?` for
    `L2.raiseFn` functions) and promote `blk.ops` using the `promoteOps_empty` O(N) fast path
    whenever `plan.fields = []` and `plan.retArities = []`. -/
private def resolveBlockAndPromotedProg (fn plan bid symAddr ab tls vs rs : Expr) :
    MetaM (Option (Expr × Expr × Expr × Expr × Expr)) :=
  withOptions (fun o => maxRecDepth.set o (Nat.max (maxRecDepth.get o) 65536)) do
  let (blkExpr, hBlk) ← do
    if let some (bOut, hL2) ← ProofLib.V4.Tactics.reduceL2RaiseFnBlockProof? fn bid false then
      pure (bOut, hL2)
    else
      let lookupExpr ← mkAppM ``GetElem?.getElem? #[mkApp (mkConst ``ProofLib.V4.V4Fn.blocks) fn, bid]
      let lookupW ← whnfDefault lookupExpr
      if !lookupW.isAppOfArity ``Option.some 2 then return none
      pure (lookupW.getAppArgs[1]!, ← mkEqRefl lookupW)
  let (rawOpsExpr, termExpr) ←
    if blkExpr.isAppOfArity ``ProofLib.V4.V4Block.mk 3 then
      pure (blkExpr.getAppArgs[1]!, blkExpr.getAppArgs[2]!)
    else
      pure (← whnfDefault (mkApp (mkConst ``ProofLib.V4.V4Block.ops) blkExpr),
            ← whnfDefault (mkApp (mkConst ``ProofLib.V4.V4Block.term) blkExpr))
  let fieldsW ← whnfDefault (mkApp (mkConst ``Mem2RegPlan.fields) plan)
  let retArW ← whnfDefault (mkApp (mkConst ``Mem2RegPlan.retArities) plan)
  let (opsExpr, hOps) ←
    if fieldsW.isAppOfArity ``List.nil 1 && retArW.isAppOfArity ``List.nil 1 then
      let (rawElems, rawTail?) ← unpackListDefault rawOpsExpr false
      let mappedElems := rawElems.map (mkApp (mkConst ``PromotedOp.orig))
      let tailMapped? := rawTail?.map fun t =>
        mkApp4 (mkConst ``List.map [Level.zero, Level.zero])
          (mkConst ``ProofLib.V4.Op) (mkConst ``PromotedOp) (mkConst ``PromotedOp.orig) t
      let opsPacked := packListPrefix (mkConst ``PromotedOp) mappedElems tailMapped?
      let hF ← mkEqRefl fieldsW
      let hR ← mkEqRefl retArW
      let hEmpty := mkApp5 (mkConst ``promoteBlock_ops_empty) plan bid blkExpr hF hR
      pure (opsPacked, hEmpty)
    else
      let (opElems, opTail?) ← unpackListDefault
        (mkApp (mkConst ``PromotedBlock.ops) (mkApp3 (mkConst ``promoteBlock) plan bid blkExpr)) true
      let opsPacked := packListPrefix (mkConst ``PromotedOp) opElems opTail?
      pure (opsPacked, ← mkEqRefl opsPacked)
  let (vsElems, vsTail?) ← unpackListPrefix (← whnfDefault (← mkAppM ``List.reverse #[vs]))
  let (rsElems, rsTail?) ← unpackRegEnv rs
  let kExpr ← withLocalDeclD `e listValTy fun e => withLocalDeclD `r (mkConst ``RegEnv) fun r =>
    mkLambdaFVars #[e, r] (mkApp3 (mkConst ``evalPromotedTerm) termExpr e r)
  let prog := mkApp8 (mkConst ``evalPromotedOps) (mkConst ``StepOutcome) symAddr ab tls
    opsExpr (packListPrefix valTy vsElems vsTail?) (packListPrefix optValTy rsElems rsTail?) kExpr
  return some (blkExpr, hBlk, opsExpr, hOps, prog)

private inductive PrefixStep where
  | origPure (pop argVarsExpr nextOps curEnvExpr curRegsExpr newVal hVal : Expr)
  | regLoad (idxExpr wExpr nextOps curEnvExpr curRegsExpr newVal hGet : Expr)
  | regStore (idxExpr wExpr valVarExpr nextOps curEnvExpr curRegsExpr nextRegsExpr newVal hNorm hSet : Expr)
  deriving Inhabited

/-- Walk up to `maxSteps` leading `.orig (.pure ..)`, `.regLoad`, `.regStore` ops via `CorePureEval`. -/
private def walkPromotedPrefix (symAddr ab tlsBase opsExpr envExpr regsExpr : Expr) (maxSteps : Nat := 512) :
    MetaM (Array PrefixStep × Expr × List Expr × Option Expr × List Expr × Option Expr) := do
  let (initElems, envTail?) ← unpackListPrefix envExpr; let (initRegs, regTail?) ← unpackRegEnv regsExpr
  let mut (curElems, curRegs, curOps, steps) := (initElems, initRegs, opsExpr, (#[] : Array PrefixStep))
  for _ in [:maxSteps] do
    let opsWhnf ← whnfR curOps; if !opsWhnf.isAppOfArity ``List.cons 3 then break
    let (opHd, opTl) := (← whnfR opsWhnf.getAppArgs[1]!, opsWhnf.getAppArgs[2]!)
    let (curEnvExpr, curRegsExpr) := (packListPrefix valTy curElems envTail?, packListPrefix optValTy curRegs regTail?)
    match opHd.getAppFn.constName?, opHd.getAppArgs with
    | some ``PromotedOp.orig, #[innerOp] =>
        let inner ← whnfR innerOp
        match inner.getAppFn.constName?, inner.getAppArgs with
        | some ``ProofLib.V4.Op.pure, #[pop, argVarsExpr] =>
            let (argValsExpr, hArgs) ← evalEnvGetListPf curEnvExpr argVarsExpr
            let (argVals, argTail?) ← unpackListPrefix argValsExpr; if argTail?.isSome then break
            let (newVal, hEval) ← evalCorePureOpSafe symAddr ab tlsBase pop argVals
            let hVal ← mkEqTrans (← mkCongrArg (mkApp4 (mkConst ``ProofLib.V4.evalCorePureOp) symAddr ab tlsBase pop) hArgs) hEval
            steps := steps.push (.origPure pop argVarsExpr opTl curEnvExpr curRegsExpr newVal hVal)
            curElems := newVal :: curElems; curOps := opTl
        | _, _ => break
    | some ``PromotedOp.regLoad, #[idxExpr, wExpr] =>
        let some idx ← evalNatLit? idxExpr | break
        let some slotExpr := curRegs[idx]? | break
        let slotWhnf ← whnfDefault slotExpr; if !slotWhnf.isAppOfArity ``Option.some 2 then break
        let newVal := slotWhnf.getAppArgs[1]!
        steps := steps.push (.regLoad idxExpr wExpr opTl curEnvExpr curRegsExpr newVal (← mkEqRefl (someVal newVal)))
        curElems := newVal :: curElems; curOps := opTl
    | some ``PromotedOp.regStore, #[idxExpr, wExpr, valVarExpr] =>
        let some idx ← evalNatLit? idxExpr | break
        if idx ≥ curRegs.length then break
        let (rawVal, hGetVal) ← evalEnvGetPf curEnvExpr valVarExpr
        let (newVal, hNorm0) ← evalNormStoreValSafe wExpr rawVal
        let hNorm ← mkEqTrans (← mkCongrArg (mkApp (mkConst ``normStoreVal) wExpr) hGetVal) hNorm0
        let nextRegs := curRegs.set idx (someVal newVal); let nextRegsExpr := packListPrefix optValTy nextRegs regTail?
        steps := steps.push (.regStore idxExpr wExpr valVarExpr opTl curEnvExpr curRegsExpr nextRegsExpr newVal hNorm (← mkEqRefl nextRegsExpr))
        curRegs := nextRegs; curOps := opTl
    | _, _ => break
  return (steps, curOps, curElems, envTail?, curRegs, regTail?)

private def reduceLiftedCallOutFields (ab regsExpr outFields : Expr) : MetaM (Expr × Expr × Expr × Expr) := do
  let (pairs, _) ← unpackListDefault outFields; let (curRegs, _) ← unpackRegEnv regsExpr
  let cellTy ← mkAppM ``Prod #[mkApp (mkConst ``BitVec) (mkNatLit 64), ← mkAppM ``Prod #[mkConst ``ProofLib.V4.MemW, optValTy]]
  let mut (cells, idxs) := (([] : List Expr), ([] : List Expr))
  for p in pairs do
    let p' ← whnfDefault p; if !p'.isAppOfArity ``Prod.mk 4 then break
    let (idxExpr, f') := (← whnfDefault p'.getAppArgs[2]!, ← whnfDefault p'.getAppArgs[3]!)
    let addr ← mkAppM ``HAdd.hAdd #[mkApp ab (← whnfDefault (mkApp (mkConst ``PromotedField.slot) f')),
      mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (← whnfDefault (mkApp (mkConst ``PromotedField.off) f'))]
    let curV ← match ← evalNatLit? idxExpr with
      | some i => if let some v := curRegs[i]? then whnfDefault v else whnfDefault (mkApp2 (mkConst ``regGet) regsExpr idxExpr)
      | none => whnfDefault (mkApp2 (mkConst ``regGet) regsExpr idxExpr)
    cells := cells ++ [← mkAppM ``Prod.mk #[addr, ← mkAppM ``Prod.mk #[← whnfDefault (mkApp (mkConst ``PromotedField.w) f'), curV]]]
    idxs := idxs ++ [idxExpr]
  let (ce, ie) := (packListPrefix cellTy cells none, packListPrefix (mkConst ``Nat) idxs none)
  return (ce, ← mkEqRefl ce, ie, ← mkEqRefl ie)

/-! ### Tier 1/2 (`BufReaches` / `BufFuncMReaches`) Runners -/

public def runBufEnter? : TacticM (Except MessageData Unit) := do
  let mut gType ← stripGoalMData; let mut g ← getMainGoal
  if gType.isAppOfArity ``ite 5 then
    let reduced ← g.withContext <| whnfDefault gType
    if reduced.isAppOfArity ``BufReaches 9 then
      g ← g.change reduced; replaceMainGoal [g]; gType := reduced
  if !gType.isAppOfArity ``BufReaches 9 then return .error m!"not BufReaches (fn={gType.getAppFn})"
  let a := gType.getAppArgs; let pfnWhnf ← g.withContext <| whnfR a[0]!
  if !pfnWhnf.isAppOfArity ``promoteFn 2 then return .error m!"pfn not promoteFn"
  let (fn, plan) := (pfnWhnf.getAppArgs[0]!, pfnWhnf.getAppArgs[1]!)
  let some _ ← g.withContext <| evalNatLit? a[5]! | return .error m!"bid not nat lit"
  g.withContext do
    let some (blkExpr, hBlk, opsExpr, hOps, funcm) ←
        resolveBlockAndPromotedProg fn plan a[5]! a[1]! a[2]! a[3]! a[6]! a[7]!
      | return .error m!"could not resolve block {a[5]!}"
    let contQ ← withLocalDeclD `out (mkConst ``StepOutcome) fun out => withLocalDeclD `m₁ (mkConst ``BufMem) fun m₁ => do
      let retBr ← withLocalDeclD `vals listValTy fun vals => withLocalDeclD `nrs (mkConst ``RegEnv) fun nrs =>
        mkLambdaFVars #[vals, nrs] (mkApp2 a[4]! (mkApp2 (mkConst ``StepOutcome.ret) vals nrs) m₁)
      let jmpBr ← withLocalDeclD `nb (mkConst ``ProofLib.V4.BlockId) fun nb => withLocalDeclD `nvs listValTy fun nvs =>
        withLocalDeclD `nrs (mkConst ``RegEnv) fun nrs => mkLambdaFVars #[nb, nvs, nrs] (mkAppN (mkConst ``BufReaches) #[a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, nb, nvs, nrs, m₁])
      mkLambdaFVars #[out, m₁] (mkApp4 (mkConst ``StepOutcome.rec [Level.one]) (← withLocalDeclD `_ (mkConst ``StepOutcome) fun x => mkLambdaFVars #[x] (mkSort Level.zero)) jmpBr retBr out)
    let _ ← finishGoal g (mkApp4 (mkConst ``BufFuncMReaches) (mkConst ``StepOutcome) a[8]! funcm contQ)
      fun mv => mkAppN (mkConst ``BufReaches.step_blk_eq)
        #[fn, plan, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, blkExpr, hBlk, opsExpr, hOps, a[6]!, a[7]!, a[8]!, mv]
    return .ok ()

public def runBufEnter : TacticM Bool := return (← runBufEnter?).isOk

public def runBufTerm? (filter? : Option Name := none) : TacticM Bool := do
  let gType ← stripGoalMData; let g ← getMainGoal
  g.withContext do
    if !gType.isAppOfArity ``BufFuncMReaches 4 then return false
    let a := gType.getAppArgs; let (m, prog, Q) := (a[1]!, ← whnfR a[2]!, a[3]!)
    if !prog.isAppOfArity ``evalPromotedOps 8 then return false
    let e := prog.getAppArgs; if !(← whnfR e[4]!).isAppOfArity ``List.nil 1 then return false
    let some term ← extractTermFromCont? e[7]! | return false
    let (env, regs, tName) := (e[5]!, e[6]!, term.getAppFn.constName?)
    if let some req := filter? then if tName != some req then return false
    let base := #[e[1]!, e[2]!, e[3]!, env, regs, m]
    match tName, term.getAppArgs with
    | some ``ProofLib.V4.Term.ret, #[retVars] =>
        let (vs, hVs) ← evalEnvGetListPf env retVars
        finishGoal g (← whnfCore (mkApp2 Q (mkApp2 (mkConst ``StepOutcome.ret) vs regs) m)) fun mv => mkAppN (mkConst ``buf_step_term_ret) (base ++ #[retVars, vs, Q, hVs, mv])
    | some ``ProofLib.V4.Term.br, #[tgt, argVars] =>
        let (vs, hVs) ← evalEnvGetListPf env argVars
        finishGoal g (← whnfCore (mkApp2 Q (mkApp3 (mkConst ``StepOutcome.jump) tgt vs regs) m)) fun mv => mkAppN (mkConst ``buf_step_term_br) (base ++ #[tgt, argVars, vs, Q, hVs, mv])
    | some ``ProofLib.V4.Term.condBr, #[condVar, tb, tArgs, eb, eArgs] =>
        let (b, hCond) ← evalEnvAsBoolPf env condVar; let (tvs, hT) ← evalEnvGetListPf env tArgs; let (evs, hE) ← evalEnvGetListPf env eArgs
        let qT ← whnfCore (mkApp2 Q (mkApp3 (mkConst ``StepOutcome.jump) tb tvs regs) m); let qE ← whnfCore (mkApp2 Q (mkApp3 (mkConst ``StepOutcome.jump) eb evs regs) m)
        finishGoal g (← mkAppM ``ite #[← mkAppM ``Eq #[b, mkConst ``Bool.true], qT, qE]) fun mv => mkAppN (mkConst ``buf_step_term_condBr) (base ++ #[condVar, tb, tArgs, eb, eArgs, b, tvs, evs, Q, hCond, hT, hE, mv])
    | _, _ => return false

public def runBufPure (maxSteps? : Option Nat := none) : TacticM Bool := do
  let gType ← stripGoalMData; let g ← getMainGoal
  if !gType.isAppOfArity ``BufFuncMReaches 4 then return false
  let a := gType.getAppArgs; let prog ← g.withContext <| whnfR a[2]!
  if !prog.isAppOfArity ``evalPromotedOps 8 then return false
  let e := prog.getAppArgs
  let didOps ← g.withContext do
    let (steps, remOps, curElems, envTail?, curRegs, regTail?) ← walkPromotedPrefix e[1]! e[2]! e[3]! e[4]! e[5]! e[6]! (maxSteps?.getD 512)
    if steps.isEmpty then return false
    finishGoal g (mkApp4 (mkConst ``BufFuncMReaches) a[0]! a[1]!
      (mkApp8 (mkConst ``evalPromotedOps) a[0]! e[1]! e[2]! e[3]! remOps (packListPrefix valTy curElems envTail?) (packListPrefix optValTy curRegs regTail?) e[7]!) a[3]!) fun mv => Id.run do
      let mut pf := mv
      for i in [:steps.size] do
        match steps[steps.size - 1 - i]! with
        | .origPure pop av nextOps env regs nv hVal => pf := mkAppN (mkConst ``buf_step_pure_val) #[a[0]!, e[1]!, e[2]!, e[3]!, nextOps, env, regs, e[7]!, a[1]!, a[3]!, pop, av, nv, hVal, pf]
        | .regLoad idx w nextOps env regs nv hGet => pf := mkAppN (mkConst ``buf_step_regLoad_val) #[a[0]!, e[1]!, e[2]!, e[3]!, nextOps, env, regs, e[7]!, a[1]!, a[3]!, idx, w, nv, hGet, pf]
        | .regStore idx w vv nextOps env regs nr nv hN hS => pf := mkAppN (mkConst ``buf_step_regStore_val) #[a[0]!, e[1]!, e[2]!, e[3]!, nextOps, env, regs, e[7]!, a[1]!, a[3]!, idx, w, vv, nr, nv, hN, hS, pf]
      return pf
  if maxSteps?.isSome then return didOps
  let didTerm ← runBufTerm?; return didOps || didTerm

public def extractBufHeadOp (name : String) (opCtor : Name) (opArity : Nat) : TacticM (MVarId × Array Expr × Array Expr × Expr × Expr) := do
  let gType ← stripGoalMData; let g ← getMainGoal
  if !gType.isAppOfArity ``BufFuncMReaches 4 then throwError "{name}: goal is not `BufFuncMReaches`"
  let a := gType.getAppArgs; let prog ← g.withContext <| whnfR a[2]!
  if !prog.isAppOfArity ``evalPromotedOps 8 then throwError "{name}: program is not `evalPromotedOps`"
  let e := prog.getAppArgs; let ops ← g.withContext <| whnfR e[4]!
  if !ops.isAppOfArity ``List.cons 3 then throwError "{name}: ops list is empty"
  let hd ← g.withContext <| whnfR ops.getAppArgs[1]!
  if !hd.isAppOfArity ``PromotedOp.orig 1 then throwError "{name}: head op is not `PromotedOp.orig`"
  let inner ← g.withContext <| whnfR hd.getAppArgs[0]!
  if !inner.isAppOfArity opCtor opArity then throwError "{name}: unexpected head op `{inner}`"
  return (g, a, e, inner, ops.getAppArgs[2]!)

public def mkBufAtGoal (m idxExpr target : Expr) : TacticM (Expr × Bool) := do
  let mv ← mkFreshExprMVar (← mkAppM ``Eq #[← mkAppM ``GetElem?.getElem? #[m, idxExpr], mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``BufCell) target])
  return (mv, ← try let _ ← evalTacticAt (← `(tactic| rfl)) mv.mvarId!; pure true catch _ => pure false)

public def runBufLoad (idxExpr : Expr) : TacticM Unit := do
  let (g, a, e, inner, opTl) ← extractBufHeadOp "buf_load" ``ProofLib.V4.Op.load 2
  let (w, addrVar) := (inner.getAppArgs[0]!, inner.getAppArgs[1]!)
  g.withContext do
    let (addr, hAddr) ← evalEnvAs64Pf e[5]! addrVar; let cMv ← mkFreshExprMVar (mkConst ``BufCell); let vMv ← mkFreshExprMVar valTy
    let (hAtMv, hAtOk) ← mkBufAtGoal a[1]! idxExpr cMv; let cVal ← instantiateMVars cMv
    let hReadMv ← mkFreshExprMVar (← mkAppM ``Eq #[mkApp3 (mkConst ``BufCell.read) cVal addr w, someVal vMv])
    let contMv ← mkFreshExprMVar (mkApp4 (mkConst ``BufFuncMReaches) a[0]! a[1]! (mkApp8 (mkConst ``evalPromotedOps) a[0]! e[1]! e[2]! e[3]! opTl (mkApp3 (mkConst ``List.cons [Level.zero]) valTy vMv e[5]!) e[6]! e[7]!) a[3]!)
    g.assign (mkAppN (mkConst ``buf_step_load_at) #[a[0]!, e[1]!, e[2]!, e[3]!, opTl, e[5]!, e[6]!, e[7]!, a[1]!, a[3]!, w, addrVar, idxExpr, cVal, addr, vMv, hAddr, hAtMv, hReadMv, contMv])
    replaceMainGoal ((if hAtOk then [] else [hAtMv.mvarId!]) ++ [hReadMv.mvarId!, contMv.mvarId!])

/-- Reduce `BufMem.replaceAt m idx rep` when `idx` is a literal Nat within the literal prefix of `m`. -/
public def reduceBufReplaceAt (m idxExpr rep : Expr) : MetaM (Expr × Expr) := do
  let raw := mkApp3 (mkConst ``BufMem.replaceAt) m idxExpr rep
  let bufTy := mkConst ``BufCell
  let some idx ← evalNatLit? idxExpr | return (raw, ← mkEqRefl raw)
  let (elems, tail?) ← unpackListPrefix m
  if idx ≥ elems.length then return (raw, ← mkEqRefl raw)
  let pre := elems.take idx
  let suf := elems.drop (idx + 1)
  let (repElems, repTail?) ← unpackListPrefix rep
  if repTail?.isNone then
    let res := packListPrefix bufTy (pre ++ repElems ++ suf) tail?
    if ← withTransparency .default <| isDefEq raw res then
      return (res, ← mkEqRefl res)
  if suf.isEmpty && tail?.isNone then
    let res := packListPrefix bufTy pre (some rep)
    let mut pf : Expr := mkApp2 (mkConst ``List.append_nil [Level.zero]) bufTy rep
    for c in pre.reverse do
      pf ← mkCongrArg (mkApp2 (mkConst ``List.cons [Level.zero]) bufTy c) pf
    if ← withTransparency .default <| isDefEq (← inferType pf) (← mkEq raw res) then
      return (res, pf)
  else
    let sufExpr := packListPrefix bufTy suf tail?
    let repSuf ← mkAppM ``HAppend.hAppend #[rep, sufExpr]
    let res := packListPrefix bufTy pre (some repSuf)
    if ← withTransparency .default <| isDefEq raw res then
      return (res, ← mkEqRefl res)
  return (raw, ← mkEqRefl raw)

public def runBufStore (idxExpr : Expr) : TacticM Unit := do
  let (g, a, e, inner, opTl) ← extractBufHeadOp "buf_store" ``ProofLib.V4.Op.store 3
  let (w, addrVar, valVar) := (inner.getAppArgs[0]!, inner.getAppArgs[1]!, inner.getAppArgs[2]!)
  g.withContext do
    let (addr, hAddr) ← evalEnvAs64Pf e[5]! addrVar; let (val, hVal) ← evalEnvGetPf e[5]! valVar
    let cMv ← mkFreshExprMVar (mkConst ``BufCell); let csTy := mkApp (mkConst ``List [Level.zero]) (mkConst ``BufCell)
    let csMv ← mkFreshExprMVar csTy; let (hAtMv, hAtOk) ← mkBufAtGoal a[1]! idxExpr cMv; let cVal ← instantiateMVars cMv
    let hWriteMv ← mkFreshExprMVar (← mkAppM ``Eq #[mkApp4 (mkConst ``BufCell.write) cVal addr w val, mkApp2 (mkConst ``Option.some [Level.zero]) csTy csMv])
    let (mNext, hRep) ← reduceBufReplaceAt a[1]! idxExpr csMv
    let contMv ← mkFreshExprMVar (mkApp4 (mkConst ``BufFuncMReaches) a[0]! mNext (mkApp8 (mkConst ``evalPromotedOps) a[0]! e[1]! e[2]! e[3]! opTl e[5]! e[6]! e[7]!) a[3]!)
    g.assign (mkAppN (mkConst ``buf_step_store_at_eq) #[a[0]!, e[1]!, e[2]!, e[3]!, opTl, e[5]!, e[6]!, e[7]!, a[1]!, a[3]!, w, addrVar, valVar, idxExpr, cVal, addr, val, csMv, mNext, hAddr, hVal, hAtMv, hWriteMv, hRep, contMv])
    replaceMainGoal ((if hAtOk then [] else [hAtMv.mvarId!]) ++ [hWriteMv.mvarId!, contMv.mvarId!])

public def runBufLoadUninit (idxExpr : Expr) : TacticM Unit := do
  let (g, a, e, inner, opTl) ← extractBufHeadOp "buf_load_uninit" ``ProofLib.V4.Op.load 2
  let (w, addrVar) := (inner.getAppArgs[0]!, inner.getAppArgs[1]!)
  g.withContext do
    let (base, hAddr) ← evalEnvAs64Pf e[5]! addrVar; let wBytes := mkApp (mkConst ``ProofLib.V4.MemW.bytes) w
    let (hAtMv, hAtOk) ← mkBufAtGoal a[1]! idxExpr (mkApp2 (mkConst ``BufCell.uninit) base wBytes)
    let bv8ListTy := mkApp (mkConst ``List [Level.zero]) (mkApp (mkConst ``BitVec) (mkNatLit 8))
    let (mkM', hRepAll) ← withLocalDeclD `bs bv8ListTy fun bs => do
      let cellList := mkApp3 (mkConst ``List.cons [Level.zero]) (mkConst ``BufCell) (mkApp3 (mkConst ``BufCell.init) base (mkConst ``AtomSep.Dfrac.full) bs) (mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``BufCell))
      let (mNext, hRep) ← reduceBufReplaceAt a[1]! idxExpr cellList
      return (← mkLambdaFVars #[bs] mNext, ← mkLambdaFVars #[bs] hRep)
    let contTy ← withLocalDeclD `bs bv8ListTy fun bs => do
      withLocalDeclD `hBs (← mkAppM ``Eq #[← mkAppM ``List.length #[bs], wBytes]) fun hBs => do
        mkForallFVars #[bs, hBs] (mkApp4 (mkConst ``BufFuncMReaches) a[0]! (Expr.beta mkM' #[bs])
          (mkApp8 (mkConst ``evalPromotedOps) a[0]! e[1]! e[2]! e[3]! opTl (mkApp3 (mkConst ``List.cons [Level.zero]) valTy (mkApp2 (mkConst ``ProofLib.V4.Val.decodeLE) w bs) e[5]!) e[6]! e[7]!) a[3]!)
    let contMv ← mkFreshExprMVar contTy
    g.assign (mkAppN (mkConst ``buf_step_load_uninit_exact_at_eq) #[a[0]!, e[1]!, e[2]!, e[3]!, opTl, e[5]!, e[6]!, e[7]!, a[1]!, a[3]!, w, addrVar, idxExpr, base, mkM', hAddr, hAtMv, hRepAll, contMv])
    replaceMainGoal ((if hAtOk then [] else [hAtMv.mvarId!]) ++ [contMv.mvarId!])

/-! ### Tier 3 (`wpPromotedBlock` / `wpFuncM`) Runners -/

private def solveSysFrame (ops : IpmOps) (propTy arch cfg onExit : Expr) : TacticM (Expr × Bool) := do
  let kTy ← mkArrow valTy propTy
  let ty ← withLocalDeclD `R propTy fun R => withLocalDeclD `nr (mkApp (mkConst ``BitVec) (mkNatLit 64)) fun nr =>
    withLocalDeclD `sargs listValTy fun sargs => withLocalDeclD `k kTy fun k => do
      let wpSys := mkApp6 (mkConst ``ProofLib.V4.V4Arch.wpSyscall) propTy arch (mkConst ``ProofLib.V4.LeakModel.erased) cfg onExit nr
      let k' ← withLocalDeclD `r valTy fun r => mkLambdaFVars #[r] (mkApp4 (mkConst ``IpmLogic.sepConj) propTy ops.logic R (mkApp k r))
      mkForallFVars #[R, nr, sargs, k] (mkApp4 (mkConst ``IpmLogic.Entails) propTy ops.logic (mkApp4 (mkConst ``IpmLogic.sepConj) propTy ops.logic R (mkApp2 wpSys sargs k)) (mkApp2 wpSys sargs k'))
  let mv ← mkFreshExprMVar ty
  let ok ← match ← trySynthInstance (mkApp2 (mkConst ``V4ArchSysFrame) propTy arch) with
    | .some inst => mv.mvarId!.assign (mkApp5 (mkConst ``V4ArchSysFrame.sysFrame) propTy arch inst cfg onExit); pure true
    | _ => match ← trySynthInstance (mkApp3 (mkConst ``HasSyscallFrame) propTy arch (mkConst ``ProofLib.V4.LeakModel.erased)) with
      | .some inst => mv.mvarId!.assign (mkApp6 (mkConst ``HasSyscallFrame.frame_l) propTy arch (mkConst ``ProofLib.V4.LeakModel.erased) inst cfg onExit); pure true
      | _ => try let _ ← evalTacticAt (← `(tactic| first | assumption | (intro _ _ _ _; exact IpmLogic.entails_refl _))) mv.mvarId!; pure true catch _ => pure false
  return (mv, ok)

public def runFuncMEnter? : TacticM (Except MessageData Unit) := do
  let _ ← stripGoalMData
  let some (ops, lhs, rhs0) ← normalizeGoalToIpmEntails | return .error m!"not entailment"
  let g ← getMainGoal
  let some rhs ← g.withContext <| unfoldToConst? ``wpPromotedBlock rhs0 | return .error m!"rhs not wpPromotedBlock"
  if !rhs.isAppOfArity ``wpPromotedBlock 13 then return .error m!"wpPromotedBlock arity {rhs.getAppNumArgs}"
  let a := rhs.getAppArgs; let (propTy, arch, envCtx, cfg, ab, onExit, fn, plan, post, tailPost, bid, fnArgs, regs) := (a[0]!, a[1]!, a[2]!, a[3]!, a[4]!, a[5]!, a[6]!, a[7]!, a[8]!, a[9]!, a[10]!, a[11]!, a[12]!)
  let some _ ← g.withContext <| evalNatLit? bid | return .error m!"bid not nat lit"
  g.withContext do
    let hValid ← do
      if ← withTransparency .default <| isDefEq plan (mkConst ``Mem2RegPlan.empty) then
        pure (mkApp (mkConst ``checkMem2Reg_empty) fn)
      else
        let hValidMv ← mkFreshExprMVar (← mkAppM ``Eq #[mkApp2 (mkConst ``checkMem2Reg) fn plan, mkConst ``Bool.true])
        try if !(← evalTacticAt (← `(tactic| first | assumption | decide)) hValidMv.mvarId!).isEmpty then return .error m!"checkMem2Reg failed"
        catch e => return .error m!"checkMem2Reg threw: {e.toMessageData}"
        instantiateMVars hValidMv
    let some (blkExpr, hBlk, opsExpr, hOps, funcm) ←
        resolveBlockAndPromotedProg fn plan bid
          (mkApp3 (mkConst ``ProofLib.V4.V4Arch.symAddr) propTy arch envCtx) ab
          (mkApp3 (mkConst ``ProofLib.V4.V4Arch.tlsBase) propTy arch cfg) fnArgs regs
      | return .error m!"could not resolve block {bid}"
    let (hSysMv, hSysOk) ← solveSysFrame ops propTy arch cfg onExit
    let hNilMv ← mkFreshExprMVar (← mkAppM ``Eq #[← mkAppM ``Mem2RegPlan.kept #[plan], mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``KeptRange)])
    let isNoKept ← try let _ ← evalTacticAt (← `(tactic| first | rfl | assumption)) hNilMv.mvarId!; pure true catch _ => pure false
    let keptRes := mkApp5 (mkConst ``planKeptRes) propTy ops.logic (mkApp (mkConst ``ProofLib.V4.V4Fn.allocas) fn) plan ab
    let wrapBupd (f vals : Expr) := mkApp3 (mkConst ``IpmLogic.bupd) propTy ops.logic (if isNoKept then mkApp f vals else mkApp4 (mkConst ``IpmLogic.sepConj) propTy ops.logic keptRes (mkApp f vals))
    let postOut ← withLocalDeclD `out (mkConst ``StepOutcome) fun out => do
      let retBr ← withLocalDeclD `vals listValTy fun vals => withLocalDeclD `_nrs (mkConst ``RegEnv) fun nrs => mkLambdaFVars #[vals, nrs] (wrapBupd post vals)
      let jmpBr ← withLocalDeclD `nb (mkConst ``ProofLib.V4.BlockId) fun nb => withLocalDeclD `nvs listValTy fun nvs => withLocalDeclD `nrs (mkConst ``RegEnv) fun nrs =>
        mkLambdaFVars #[nb, nvs, nrs] (mkAppN (mkConst ``wpPromotedBlock) #[propTy, arch, envCtx, cfg, ab, onExit, fn, plan, post, tailPost, nb, nvs, nrs])
      mkLambdaFVars #[out] (mkApp4 (mkConst ``StepOutcome.rec [Level.one]) (← withLocalDeclD `_ (mkConst ``StepOutcome) fun x => mkLambdaFVars #[x] propTy) jmpBr retBr out)
    let tailOut ← withLocalDeclD `vals listValTy fun vals => mkLambdaFVars #[vals] (wrapBupd tailPost vals)
    let wpGoal := mkAppN (mkConst ``wpFuncM) #[propTy, mkConst ``StepOutcome, arch, envCtx, cfg, onExit, postOut, tailOut, funcm]
    let subMv ← mkFreshExprMVar (mkApp4 (mkConst ``IpmLogic.Entails) propTy ops.logic lhs wpGoal)
    let stepLemma := if isNoKept then mkAppN (mkConst ``wpPromotedBlock_step_blk_noKept_eq) #[propTy, arch, envCtx, cfg, ab, onExit, hSysMv, fn, plan, hValid, hNilMv, post, tailPost, bid, blkExpr, hBlk, opsExpr, hOps, fnArgs, regs]
      else mkAppN (mkConst ``wpPromotedBlock_step_blk_eq) #[propTy, arch, envCtx, cfg, ab, onExit, hSysMv, fn, plan, hValid, post, tailPost, bid, blkExpr, hBlk, opsExpr, hOps, fnArgs, regs]
    g.assign (mkAppN (mkConst ``IpmLogic.entails_trans) #[propTy, ops.logic, lhs, wpGoal, rhs, subMv, stepLemma])
    replaceMainGoal (if hSysOk then [subMv.mvarId!] else [subMv.mvarId!, hSysMv.mvarId!]); return .ok ()

public def runFuncMEnter : TacticM Bool := return (← runFuncMEnter?).isOk

public def runFuncMTail? (filter? : Option Name := none) : TacticM Bool := do
  let _ ← stripGoalMData
  let some (ops, lhs, rhs0) ← normalizeGoalToIpmEntails | return false
  let g ← getMainGoal
  g.withContext do
    let some rhs ← unfoldToConst? ``wpFuncM rhs0 | return false
    if !rhs.isAppOfArity ``wpFuncM 9 then return false
    let w := rhs.getAppArgs; let (propTy, α, arch, envCtx, cfg, onExit, post, tailPost) := (w[0]!, w[1]!, w[2]!, w[3]!, w[4]!, w[5]!, w[6]!, w[7]!)
    let prog ← whnfR w[8]!; if !prog.isAppOfArity ``evalPromotedOps 8 then return false
    let e := prog.getAppArgs; let (ab, opsWhnf, env, regs, k) := (e[2]!, ← whnfR e[4]!, e[5]!, e[6]!, e[7]!)
    let mkEnt (r : Expr) := mkApp4 (mkConst ``IpmLogic.Entails) propTy ops.logic lhs r
    let mkWp (p : Expr) := mkAppN (mkConst ``wpFuncM) #[propTy, α, arch, envCtx, cfg, onExit, post, tailPost, p]
    let mkEval (opTl env' regs' : Expr) := mkApp8 (mkConst ``evalPromotedOps) α e[1]! ab e[3]! opTl env' regs' k
    let mkGuard (rs r inner : Expr) : MetaM Expr := do
      let cond ← mkAppM ``BEq.beq #[← mkAppM ``List.length #[rs], r]
      return mkApp5 (mkConst ``ite [Level.one]) (mkApp (mkConst ``FuncM) α) (mkApp3 (mkConst ``Eq [Level.one]) (mkConst ``Bool) cond (mkConst ``Bool.true)) (mkApp2 (mkConst ``instDecidableEqBool) cond (mkConst ``Bool.true)) inner (mkApp (mkConst ``FuncM.unreachable) α)
    if opsWhnf.isAppOfArity ``List.nil 1 then
      let some term ← extractTermFromCont? k | return false
      let tName := term.getAppFn.constName?; if let some req := filter? then if tName != some req then return false
      let tBase := #[propTy, arch, envCtx, cfg, ab, onExit, tailPost, lhs, env, regs, post]
      match tName, term.getAppArgs with
      | some ``ProofLib.V4.Term.ret, #[retVars] =>
          let (vs, hVs) ← evalEnvGetListPf env retVars
          finishGoal g (mkEnt (← whnfCore (mkApp post (mkApp2 (mkConst ``StepOutcome.ret) vs regs)))) fun mv => mkAppN (mkConst ``funcm_step_term_ret) (tBase ++ #[retVars, vs, hVs, mv])
      | some ``ProofLib.V4.Term.br, #[tgt, argVars] =>
          let (vs, hVs) ← evalEnvGetListPf env argVars
          finishGoal g (mkEnt (← whnfCore (mkApp post (mkApp3 (mkConst ``StepOutcome.jump) tgt vs regs)))) fun mv => mkAppN (mkConst ``funcm_step_term_br) (tBase ++ #[tgt, argVars, vs, hVs, mv])
      | some ``ProofLib.V4.Term.condBr, #[condVar, tb, tArgs, eb, eArgs] =>
          let (b, hCond) ← evalEnvAsBoolPf env condVar; let (tvs, hT) ← evalEnvGetListPf env tArgs; let (evs, hE) ← evalEnvGetListPf env eArgs
          let pT ← whnfCore (mkApp post (mkApp3 (mkConst ``StepOutcome.jump) tb tvs regs)); let pE ← whnfCore (mkApp post (mkApp3 (mkConst ``StepOutcome.jump) eb evs regs))
          finishGoal g (mkEnt (← mkAppM ``ite #[← mkAppM ``Eq #[b, mkConst ``Bool.true], pT, pE])) fun mv => mkAppN (mkConst ``funcm_step_term_condBr) (tBase ++ #[condVar, tb, tArgs, eb, eArgs, b, tvs, evs, hCond, hT, hE, mv])
      | some ``ProofLib.V4.Term.tailCall, #[sym, cc, argVars] =>
          let (vs, hVs) ← evalEnvGetListPf env argVars
          finishGoal g (mkEnt (mkAppN (mkConst ``wpFuncM) #[propTy, mkConst ``StepOutcome, arch, envCtx, cfg, onExit, post, tailPost, mkApp4 (mkConst ``FuncM.tailCall) (mkConst ``StepOutcome) sym cc vs])) fun mv => mkAppN (mkConst ``funcm_step_term_tailCall) (tBase ++ #[sym, cc, argVars, vs, hVs, mv])
      | _, _ => return false
    else if opsWhnf.isAppOfArity ``List.cons 3 then
      if filter?.isSome then return false
      let (opHd, opTl) := (← whnfDefault opsWhnf.getAppArgs[1]!, opsWhnf.getAppArgs[2]!)
      let oBase := #[propTy, α, arch, envCtx, cfg, ab, onExit, post, tailPost, lhs, opTl, env, regs, k]
      let mkRevEnv (xs : Expr) : MetaM Expr := do mkAppM ``HAppend.hAppend #[← mkAppM ``List.reverse #[xs], env]
      match opHd.getAppFn.constName?, opHd.getAppArgs with
      | some ``PromotedOp.callGuard, #[sym, cc, argVars, retArity] =>
          let (vs, hVs) ← evalEnvGetListPf env argVars
          let cont ← withLocalDeclD `rs listValTy fun rs => do mkLambdaFVars #[rs] (← mkGuard rs retArity (mkEval opTl (← mkRevEnv rs) regs))
          finishGoal g (mkEnt (mkWp (mkApp5 (mkConst ``FuncM.call) α sym cc vs cont))) fun mv => mkAppN (mkConst ``funcm_step_callGuard_val) (oBase ++ #[sym, cc, argVars, retArity, vs, hVs, mv])
      | some ``PromotedOp.liftedCall, #[sym, cc, argVars, outFields, retArity?] =>
          let (vs, hVs) ← evalEnvGetListPf env argVars
          let (cellsNorm, hCells, fieldIdxs, hIdxs) ← reduceLiftedCallOutFields ab regs outFields
          let r0 ← whnfDefault retArity?
          let retArityNorm ← if r0.isAppOfArity ``Option.some 2 then pure (mkApp2 (mkConst ``Option.some [Level.zero]) (mkConst ``Nat) (← whnfDefault r0.getAppArgs[1]!)) else pure r0
          let hArity ← mkEqRefl retArityNorm
          let lCont ← withLocalDeclD `rs listValTy fun rs => withLocalDeclD `newVals (mkApp (mkConst ``List [Level.zero]) optValTy) fun newVals => do
            let inner := mkEval opTl (← mkRevEnv rs) (mkApp3 (mkConst ``regSetMany) regs fieldIdxs newVals)
            let body ← if retArityNorm.isAppOfArity ``Option.some 2 then mkGuard rs retArityNorm.getAppArgs[1]! inner else pure inner
            mkLambdaFVars #[rs, newVals] body
          finishGoal g (mkEnt (mkWp (mkApp6 (mkConst ``FuncM.liftedCall) α sym cc vs cellsNorm lCont))) fun mv => mkAppN (mkConst ``funcm_step_liftedCall_val) (oBase ++ #[sym, cc, argVars, outFields, retArity?, retArityNorm, vs, cellsNorm, fieldIdxs, hVs, hCells, hIdxs, hArity, mv])
      | some ``PromotedOp.orig, #[innerOp] =>
          let inner ← whnfR innerOp
          match inner.getAppFn.constName?, inner.getAppArgs with
          | some ``ProofLib.V4.Op.call, #[sym, cc, argVars] =>
              let (vs, hVs) ← evalEnvGetListPf env argVars
              let cont ← withLocalDeclD `rs listValTy fun rs => do mkLambdaFVars #[rs] (mkEval opTl (← mkRevEnv rs) regs)
              finishGoal g (mkEnt (mkWp (mkApp5 (mkConst ``FuncM.call) α sym cc vs cont))) fun mv => mkAppN (mkConst ``funcm_step_call_val) (oBase ++ #[sym, cc, argVars, vs, hVs, mv])
          | some ``ProofLib.V4.Op.load, #[wLd, addrVar] =>
              let (addr, hAddr) ← evalEnvAs64Pf env addrVar
              let cont ← withLocalDeclD `v valTy fun v => mkLambdaFVars #[v] (mkEval opTl (mkApp3 (mkConst ``List.cons [Level.zero]) valTy v env) regs)
              finishGoal g (mkEnt (mkWp (mkApp4 (mkConst ``FuncM.load) α wLd addr cont))) fun mv => mkAppN (mkConst ``funcm_step_load_val) (oBase ++ #[wLd, addrVar, addr, hAddr, mv])
          | some ``ProofLib.V4.Op.store, #[wSt, addrVar, valVar] =>
              let (addr, hAddr) ← evalEnvAs64Pf env addrVar; let (val, hVal) ← evalEnvGetPf env valVar
              let cont ← withLocalDeclD `_u (mkConst ``Unit) fun u => mkLambdaFVars #[u] (mkEval opTl env regs)
              finishGoal g (mkEnt (mkWp (mkApp5 (mkConst ``FuncM.store) α wSt addr val cont))) fun mv => mkAppN (mkConst ``funcm_step_store_val) (oBase ++ #[wSt, addrVar, valVar, addr, val, hAddr, hVal, mv])
          | some ``ProofLib.V4.Op.isaRaw, #[rawId, argVars] =>
              let (vs, hVs) ← evalEnvGetListPf env argVars
              let cont ← withLocalDeclD `outs listValTy fun outs => do mkLambdaFVars #[outs] (mkEval opTl (← mkRevEnv outs) regs)
              finishGoal g (mkEnt (mkWp (mkApp4 (mkConst ``FuncM.isaRaw) α rawId vs cont))) fun mv => mkAppN (mkConst ``funcm_step_isaRaw_val) (oBase ++ #[rawId, argVars, vs, hVs, mv])
          | _, _ => return false
      | _, _ => return false
    else return false

public def runFuncMPure (maxSteps? : Option Nat := none) : TacticM Bool := do
  let _ ← stripGoalMData
  let some (ops, lhs, rhs0) ← normalizeGoalToIpmEntails | return false
  let g ← getMainGoal
  let some rhs ← g.withContext <| unfoldToConst? ``wpFuncM rhs0 | return false
  if !rhs.isAppOfArity ``wpFuncM 9 then return false
  let w := rhs.getAppArgs; let prog ← g.withContext <| whnfR w[8]!
  if !prog.isAppOfArity ``evalPromotedOps 8 then return false
  let e := prog.getAppArgs
  let didOps ← g.withContext do
    let (steps, remOps, curElems, envTail?, curRegs, regTail?) ← walkPromotedPrefix e[1]! e[2]! e[3]! e[4]! e[5]! e[6]! (maxSteps?.getD 512)
    if steps.isEmpty then return false
    let remWp := mkAppN (mkConst ``wpFuncM) #[w[0]!, w[1]!, w[2]!, w[3]!, w[4]!, w[5]!, w[6]!, w[7]!,
      mkApp8 (mkConst ``evalPromotedOps) w[1]! e[1]! e[2]! e[3]! remOps (packListPrefix valTy curElems envTail?) (packListPrefix optValTy curRegs regTail?) e[7]!]
    finishGoal g (mkApp4 (mkConst ``IpmLogic.Entails) w[0]! ops.logic lhs remWp) fun mv => Id.run do
      let mut pf := mv
      for i in [:steps.size] do
        match steps[steps.size - 1 - i]! with
        | .origPure pop av nextOps env regs nv hVal => pf := mkAppN (mkConst ``funcm_step_pure_val) #[w[0]!, w[1]!, w[2]!, w[3]!, w[4]!, e[2]!, w[5]!, w[6]!, w[7]!, lhs, nextOps, env, regs, e[7]!, pop, av, nv, hVal, pf]
        | .regLoad idx wE nextOps env regs nv hGet => pf := mkAppN (mkConst ``funcm_step_regLoad_val) #[w[0]!, w[1]!, w[2]!, w[3]!, w[4]!, e[2]!, w[5]!, w[6]!, w[7]!, lhs, nextOps, env, regs, e[7]!, idx, wE, nv, hGet, pf]
        | .regStore idx wE vv nextOps env regs nr nv hN hS => pf := mkAppN (mkConst ``funcm_step_regStore_val) #[w[0]!, w[1]!, w[2]!, w[3]!, w[4]!, e[2]!, w[5]!, w[6]!, w[7]!, lhs, nextOps, env, regs, e[7]!, idx, wE, vv, nr, nv, hN, hS, pf]
      return pf
  if maxSteps?.isSome then return didOps
  let didTail ← runFuncMTail?; return didOps || didTail

private def tryAutoLen (bs wMem : Expr) : TacticM (Expr × Bool) := do
  let mv ← mkFreshExprMVar (← mkAppM ``Eq #[← mkAppM ``List.length #[bs], mkApp (mkConst ``ProofLib.V4.MemW.bytes) wMem])
  return (mv, ← try pure (← evalTacticAt (← `(tactic|
    first | rfl | assumption
          | (simp only [ProofLib.V4.MemW.bytes, ProofLib.V4.Val.encodeLE_length,
              List.length_cons, List.length_nil, AsmCore.leBytes16, AsmCore.leBytes32,
              AsmCore.leBytes64, AsmCore.leBytes128]; try rfl)
          | decide | omega)) mv.mvarId!).isEmpty catch _ => pure false)
public def runFuncMMem (isStore : Bool) : TacticM Unit := do
  let _ ← runFuncMTail?
  let some (ops, lhs, rhs0) ← normalizeGoalToIpmEntails | throwError "funcm_{if isStore then "store" else "load"}: not an entailment"
  let g ← getMainGoal
  g.withContext do
    let some rhs ← unfoldToConst? ``wpFuncM rhs0 | throwError "funcm mem: RHS is not `wpFuncM`"
    let w := rhs.getAppArgs; let prog ← whnfR w[8]!
    let (wMem, addr, val?, k) ←
      if isStore then if prog.isAppOfArity ``FuncM.store 5 then pure (prog.getAppArgs[1]!, prog.getAppArgs[2]!, some prog.getAppArgs[3]!, prog.getAppArgs[4]!) else throwError "funcm_store: head is not `FuncM.store`"
      else if prog.isAppOfArity ``FuncM.load 4 then pure (prog.getAppArgs[1]!, prog.getAppArgs[2]!, none, prog.getAppArgs[3]!) else throwError "funcm_load: head is not `FuncM.load`"
    let wBytes := mkApp (mkConst ``ProofLib.V4.MemW.bytes) wMem
    let isW8 := (← whnfR wMem).isConstOf ``ProofLib.V4.MemW.w8
    let mkWp (p : Expr) := mkAppN (mkConst ``wpFuncM) #[w[0]!, w[1]!, w[2]!, w[3]!, w[4]!, w[5]!, w[6]!, w[7]!, p]
    let mkEnt (l r : Expr) := ops.entailsFn?.elim
      (mkApp4 (mkConst ``IpmLogic.Entails) w[0]! ops.logic l r) (mkApp2 · l r)
    let mkSep (a b : Expr) := ops.sepConjFn?.elim
      (mkApp4 (mkConst ``IpmLogic.sepConj) w[0]! ops.logic a b) (mkApp2 · a b)
    let mkPtsFull (bs : Expr) := ops.ptsToFn?.elim
      (mkApp5 (mkConst ``IpmLogic.ptsTo) w[0]! ops.logic addr (mkConst ``AtomSep.Dfrac.full) bs)
      (mkApp3 · addr (mkConst ``AtomSep.Dfrac.full) bs)
    let mBase := #[w[0]!, w[1]!, w[2]!, w[3]!, w[4]!, w[5]!, w[6]!, w[7]!, lhs, wMem, addr]
    let atoms := flattenSepConj ops lhs
    -- Pass 0: byte-0 `.w8` load directly from scalar `ptsToU64` / `ptsToU32` / `ptsToU16`
    if !isStore && isW8 then
      for atom in atoms do
        if let some (pAddr, dq, bs, true) ← matchPtsTo? ops atom then
          if ← withTransparency .reducible <| isDefEq pAddr addr then
            let bsC := bs.consumeMData
            let headInfo? : Option (Expr × Expr × Expr) ← do
              if let some a := matchApp? bsC ``AsmCore.leBytes64 1 then
                let hC := mkApp (mkConst ``leBytes64_head_eq) a[0]!
                pure (some (mkApp3 (mkConst ``BitVec.truncate) (mkNatLit 64) (mkNatLit 8) a[0]!, hC, ← inferType hC))
              else if let some a := matchApp? bsC ``AsmCore.leBytes32 1 then
                let hC := mkApp (mkConst ``leBytes32_head_eq) a[0]!
                pure (some (mkApp3 (mkConst ``BitVec.truncate) (mkNatLit 32) (mkNatLit 8) a[0]!, hC, ← inferType hC))
              else if let some a := matchApp? bsC ``AsmCore.leBytes16 1 then
                let hC := mkApp (mkConst ``leBytes16_head_eq) a[0]!
                pure (some (mkApp3 (mkConst ``BitVec.truncate) (mkNatLit 16) (mkNatLit 8) a[0]!, hC, ← inferType hC))
              else pure none
            if let some (b0, hCons, hConsTy) := headInfo? then
              if let some (_, _, rhsEq) := hConsTy.eq? then
                if let some consA := matchApp? rhsEq ``List.cons 3 then
                  if let some (rest, hPull) ← buildSepPullExact? ops lhs atom then
                    let lhsClean ← denormalizeIpmExpr ops lhs
                    let contMv ← mkFreshExprMVar (mkEnt lhsClean (mkWp (mkApp k (mkApp2 (mkConst ``ProofLib.V4.Val.int) (mkConst ``ProofLib.V4.W.w8) b0))))
                    let pf := mkAppN (mkConst ``funcm_load_byte0_eq_pulled)
                      #[w[0]!, w[1]!, w[2]!, w[3]!, w[4]!, w[5]!, w[6]!, w[7]!, lhs, pAddr, k, dq, bs, consA[2]!, b0, rest, hPull, hCons, contMv]
                    if ← isDefEq (← inferType pf) (mkApp4 (mkConst ``IpmLogic.Entails) w[0]! ops.logic lhs rhs0) then
                      g.assign pf; replaceMainGoal [contMv.mvarId!]; return
    for atom in atoms do
      let ptsMatch? ← matchPtsTo? ops atom
      let uninitMatch? := matchPtsToUninit? ops atom
      match ptsMatch?, uninitMatch? with
      | some (pAddr, dq, bs, _), _ =>
          if !(← withTransparency .reducible <| isDefEq pAddr addr) then continue
          let some (rest, hPull) ← buildSepPullExact? ops lhs atom | continue
          let restClean ← denormalizeIpmExpr ops rest
          match isStore, val? with
          | false, _ =>
              let (hLenMv, hLenOk) ← tryAutoLen bs wMem
              if !hLenOk then continue
              let contMv ← mkFreshExprMVar (mkEnt (mkSep restClean atom) (mkWp (mkApp k (mkApp2 (mkConst ``ProofLib.V4.Val.decodeLE) wMem bs))))
              g.assign (mkAppN (mkConst ``funcm_load_ptsTo_pulled) (mBase ++ #[k, dq, bs, rest, hPull, hLenMv, contMv]))
              replaceMainGoal [contMv.mvarId!]; return
          | true, some val =>
              if !(← withTransparency .reducible <| isDefEq dq (mkConst ``AtomSep.Dfrac.full)) then continue
              let (hLenMv, hLenOk) ← tryAutoLen bs wMem
              let contTy := mkEnt (mkSep restClean (mkPtsFull (mkApp2 (mkConst ``ProofLib.V4.Val.encodeLE) wMem val))) (mkWp (mkApp k (mkConst ``Unit.unit)))
              let contMv ← mkFreshExprMVar contTy
              g.assign (mkAppN (mkConst ``funcm_store_full_pulled) (mBase ++ #[val, k, bs, rest, hPull, hLenMv, contMv]))
              replaceMainGoal (if hLenOk then [contMv.mvarId!] else [hLenMv.mvarId!, contMv.mvarId!]); return
          | _, _ => continue
      | none, some (uAddr, uLen) =>
          if !(← withTransparency .reducible <| isDefEq uAddr addr) then continue
          if !(← withTransparency .default <| isDefEq uLen wBytes) then continue
          let some (rest, hPull) ← buildSepPullExact? ops lhs atom | continue
          let restClean ← denormalizeIpmExpr ops rest
          match isStore, val? with
          | false, _ =>
              let contTy ← withLocalDeclD `bs (mkApp (mkConst ``List [Level.zero]) (mkApp (mkConst ``BitVec) (mkNatLit 8))) fun bs => do
                withLocalDeclD `hBs (← mkAppM ``Eq #[← mkAppM ``List.length #[bs], wBytes]) fun hBs =>
                  mkForallFVars #[bs, hBs] (mkEnt (mkSep restClean (mkPtsFull bs)) (mkWp (mkApp k (mkApp2 (mkConst ``ProofLib.V4.Val.decodeLE) wMem bs))))
              let _ ← finishGoal g contTy fun cmv => mkAppN (mkConst ``funcm_load_uninit_pulled) (mBase ++ #[k, rest, hPull, cmv]); return
          | true, some val =>
              let contTy := mkEnt (mkSep restClean (mkPtsFull (mkApp2 (mkConst ``ProofLib.V4.Val.encodeLE) wMem val))) (mkWp (mkApp k (mkConst ``Unit.unit)))
              let _ ← finishGoal g contTy fun cmv => mkAppN (mkConst ``funcm_store_uninit_pulled) (mBase ++ #[val, k, rest, hPull, cmv]); return
          | _, _ => continue
      | none, none => continue
    -- Pass 2 (loads only): whole-buffer `ptsTo base dq bs` slice load at `base + off` or `base`
    if !isStore then
      let mut candidates : Array (Expr × Expr × Option Expr) := #[]
      if let some addA := matchApp? addr.consumeMData ``HAdd.hAdd 6 then
        if let some (_, kOff) ← extractBvLit? addA[5]! then
          candidates := candidates.push (addA[4]!, mkNatLit kOff, none)
        else if let some ofn := matchApp? addA[5]!.consumeMData ``BitVec.ofNat 2 then
          candidates := candidates.push (addA[4]!, ofn[1]!, none)
      candidates := candidates.push (addr, mkNatLit 0, some (← mkAppM ``bv_add_zero #[addr]))
      let bv8Ty := mkApp (mkConst ``BitVec) (mkNatLit 8)
      for atom in atoms do
        if let some (pBase, dq, bs, false) ← matchPtsTo? ops atom then
          for (candBase, offExpr, hZero?) in candidates do
            if ← withTransparency .reducible <| isDefEq pBase candBase then
              let boundTy ← mkAppM ``LE.le #[← mkAppM ``HAdd.hAdd #[offExpr, wBytes],
                mkApp2 (mkConst ``List.length [Level.zero]) bv8Ty bs]
              let boundMv ← mkFreshExprMVar (some boundTy)
              let okBound ← try pure (← evalTacticAt (← `(tactic| first | (simp only [ProofLib.V4.MemW.bytes]; omega) | omega | decide)) boundMv.mvarId!).isEmpty catch _ => pure false
              if okBound then
                if let some (rest, hPull) ← buildSepPullExact? ops lhs atom then
                  let hAddr ← match hZero? with
                    | some hZ => mkEqSymm hZ
                    | none => mkEqRefl addr
                  let dropBs := mkApp3 (mkConst ``List.drop [Level.zero]) bv8Ty offExpr bs
                  let sliceBs := mkApp3 (mkConst ``List.take [Level.zero]) bv8Ty wBytes dropBs
                  let lhsClean ← denormalizeIpmExpr ops lhs
                  let contMv ← mkFreshExprMVar (mkEnt lhsClean (mkWp (mkApp k (mkApp2 (mkConst ``ProofLib.V4.Val.decodeLE) wMem sliceBs))))
                  let pf := mkAppN (mkConst ``funcm_load_slice_pulled)
                    #[w[0]!, w[1]!, w[2]!, w[3]!, w[4]!, w[5]!, w[6]!, w[7]!, lhs, wMem, pBase, addr, offExpr, k, dq, bs, rest, hPull, hAddr, ← instantiateMVars boundMv, contMv]
                  if ← isDefEq (← inferType pf) (mkApp4 (mkConst ``IpmLogic.Entails) w[0]! ops.logic lhs rhs0) then
                    g.assign pf; replaceMainGoal [contMv.mvarId!]; return
    throwError "funcm_{if isStore then "store" else "load"}: no matching cell for `{addr}` in LHS"

public def runSepPick (targetExpr : Expr) : TacticM Unit := do
  let _ ← stripGoalMData
  let some (ops, lhs, rhs) ← normalizeGoalToIpmEntails | throwError "sep_pick: not an entailment"
  let g ← getMainGoal
  g.withContext do
    let some (rest, hEq) ← buildSepPullExact? ops lhs targetExpr | throwError "sep_pick: could not find `{targetExpr}` in LHS"
    let _ ← finishGoal g (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic (mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic targetExpr rest) rhs)
      fun mv => mkAppN (mkConst ``sep_pick_entails) #[ops.propTy, ops.logic, lhs, targetExpr, rest, rhs, hEq, mv]
private def runStepsLoop (maxN : Nat) (doPure doEnter : TacticM Bool) (errEnter : TacticM (Except MessageData Unit)) (name : String) (requireProgress : Bool) : TacticM Unit := do
  let mut any := false
  for _ in [:maxN] do
    if ← doPure then any := true else if ← doEnter then any := true; let _ ← doPure else break
  if requireProgress && !any then if let .error msg ← errEnter then throwError "{name}: no progress ({msg})"
/-! ## 4. Tactic Syntax & Elaborators -/

elab "buf_step_blk" : tactic => do if let .error msg ← runBufEnter? then throwError "buf_step_blk: {msg}"
elab "buf_enter" : tactic => do if let .error msg ← runBufEnter? then throwError "buf_enter: {msg}"
elab "buf_pure" : tactic => do if !(← runBufPure none) then throwError "buf_pure: no pure/register ops or terminator"
elab "buf_pure" n:num : tactic => do if !(← runBufPure (some n.getNat)) then throwError "buf_pure: no pure/register ops"
elab "buf_step" : tactic => runStepsLoop 1 (runBufPure none) runBufEnter runBufEnter? "buf_step" true
elab "buf_steps" : tactic => runStepsLoop 64 (runBufPure none) runBufEnter runBufEnter? "buf_steps" true
elab "buf_steps" n:num : tactic => runStepsLoop n.getNat (runBufPure none) runBufEnter runBufEnter? "buf_steps" false
elab "buf_load" idx:term : tactic => do runBufLoad (← elabTerm idx (some (mkConst ``Nat)))
elab "buf_load_uninit" idx:term : tactic => do runBufLoadUninit (← elabTerm idx (some (mkConst ``Nat)))
elab "buf_store" idx:term : tactic => do runBufStore (← elabTerm idx (some (mkConst ``Nat)))
elab "buf_branch" : tactic => do let _ ← runBufTerm? (some ``ProofLib.V4.Term.condBr); evalTactic (← `(tactic| split))
elab "buf_br" : tactic => do if !(← runBufTerm? (some ``ProofLib.V4.Term.br)) then throwError "buf_br: not at `.br`"
elab "buf_ret" : tactic => do if !(← runBufTerm? (some ``ProofLib.V4.Term.ret)) then throwError "buf_ret: not at `.ret`"
elab "funcm_step_blk" : tactic => do if let .error msg ← runFuncMEnter? then throwError "funcm_step_blk: {msg}"
elab "funcm_enter" : tactic => do if let .error msg ← runFuncMEnter? then throwError "funcm_enter: {msg}"
elab "funcm_pure" : tactic => do if !(← runFuncMPure none) then throwError "funcm_pure: no pure/register ops or terminator"
elab "funcm_pure" n:num : tactic => do if !(← runFuncMPure (some n.getNat)) then throwError "funcm_pure: no pure/register ops"
elab "funcm_step" : tactic => runStepsLoop 1 (runFuncMPure none) runFuncMEnter runFuncMEnter? "funcm_step" true
elab "funcm_steps" : tactic => runStepsLoop 64 (runFuncMPure none) runFuncMEnter runFuncMEnter? "funcm_steps" true
elab "funcm_steps" n:num : tactic => runStepsLoop n.getNat (runFuncMPure none) runFuncMEnter runFuncMEnter? "funcm_steps" false
elab "funcm_load" : tactic => runFuncMMem false
elab "funcm_store" : tactic => runFuncMMem true
elab "funcm_branch" : tactic => do let _ ← runFuncMTail? (some ``ProofLib.V4.Term.condBr); evalTactic (← `(tactic| split))
elab "funcm_br" : tactic => do if !(← runFuncMTail? (some ``ProofLib.V4.Term.br)) then throwError "funcm_br: not at `.br`"
elab "funcm_ret" : tactic => do if !(← runFuncMTail? (some ``ProofLib.V4.Term.ret)) then throwError "funcm_ret: not at `.ret`"
private def restoreConcreteGoalsTier1 : TacticM Unit := do
  setGoals <| ← (← getGoals).mapM fun g => g.withContext do
    let target ← instantiateMVars (← g.getType)
    if let some a := matchApp? target ``IpmLogic.Entails 4 then
      let ops ← mkIpmOps a[0]! a[1]!
      if let some fn := ops.entailsFn? then
        let concrete := mkApp2 fn a[2]! a[3]!
        if concrete != target then return ← try g.change concrete catch _ => pure g
    return g

elab "funcm_call" h:term : tactic => do
  let _ ← runFuncMTail?
  evalTactic (← `(tactic| first | refine wpFuncM_call_intro _ _ _ _ _ $h ?_ | apply wpFuncM_progCall_spec $h | apply wpFuncM_progCall_lemma $h | apply wpFuncM_progCall_bupd $h | apply wpFuncM_call_bupd rfl $h | refine wpFuncM_tailCall_intro _ _ _ _ _ $h ?_ | apply wpFuncM_progTailCall_lemma $h))
  restoreConcreteGoalsTier1
elab "funcm_lifted_call" h:term : tactic => do
  let _ ← runFuncMTail?
  evalTactic (← `(tactic| first | refine wpFuncM_liftedCall_1_intro _ _ _ _ _ $h ?_ ?_ | refine wpFuncM_liftedCall_intro _ _ _ _ _ $h ?_ ?_ | refine wpFuncM_liftedCall_1_bupd_intro _ _ _ _ _ $h ?_ ?_ ?_ | refine wpFuncM_liftedCall_bupd_intro _ _ _ _ _ $h ?_ ?_ ?_ | apply wpFuncM_progLiftedCall_1_lemma $h | apply wpFuncM_progLiftedCall_lemma $h))
  restoreConcreteGoalsTier1
elab "sep_pick" t:term : tactic => do runSepPick (← elabTerm t none)

end

end ProofLib.Core.V5
