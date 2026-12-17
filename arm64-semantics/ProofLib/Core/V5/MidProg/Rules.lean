/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V5.MidProg.Semantics
public import AsmCore.Pure.Bytes
import ProofLib.Core.V4.Tactics.ErasedStep

/-!
# Compositional Call Rules, Loop Induction, & Slice Memory Rules (`ProofLib.Core.V5.MidProg.Rules`)

- **Layer / Role**: ISA-agnostic verification core (`prooflib-core`, `Role::Proof`, ZERO target-ISA
  imports, ZERO TCB edits).
- **Exports**:
  1. **Function Entry Rules**: `wpProgCall_enter[_noAllocas]`.
  2. **Rule 1 — Direct IR Call Unfolding / Symbolic Inlining**:
     `wpProgOps_call_inline[_noAllocas]`, `wpProgTerm_tailCall_inline[_noAllocas]`.
  3. **Rule 2 — Lightweight IR-Level Modular Call Contracts**:
     `MidSpec`, `MidSpecOk`, `HasSyscallFrame`, `wpProgOps_call_lemma`, `wpProgTerm_tailCall_lemma`.
  4. **Rule 3 — External FFI / Library Calls**:
     `wpProgCall_ext`, `wpProgOps_call_ext[_bupd]`, `wpProgTerm_tailCall_ext`.
  5. **Architecture-Polymorphic Loop Induction & Modal Rules**:
     `wpBlockTerm_[wf_]loop_gen`, `wpProgCall_bupd`, `wpProgOps_call_{bupd,materialize_uninit}`,
     `wpProgTerm_tailCall_{bupd,materialize_uninit}`, and structural `ElimBupd`/`ElimUninit` instances.
  6. **Whole-Buffer Slice Loads/Stores & `bupd` Combinators**:
     `bupd_frame_l`, `bupd_sepConj_mono`, `wpOps_load_slice[_u8,_u8_pulled]_erased`,
     `wpOps_load_uninit[_pulled]_erased`, and `wpOps_store_slice_u8_erased`.
-/

set_option autoImplicit false

public section

namespace ProofLib.Core.V5

open AtomSep
open AtomSep.IPM
open ProofLib.V4
open ProofLib.V4.Tactics

/-! ## 1. Internal Function Entry Rules (`wpProgCall_enter`) -/

/-- Enter an internal lifted function `mf` in `wpProgCall` (general alloca-allocating form). -/
theorem wpProgCall_enter {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {sym : SymId} {cc : CallConvId} {mf : MidFn} {args : List Val}
    {Pre : Prop_} {k : List Val → Prop_}
    (hLookup : P.fns sym = some mf) (hCc : mf.cc = cc)
    (hBody : ∀ ab : AllocaId → BitVec 64, mf.abPred ab →
      A.logic.Entails (A.logic.sepConj Pre (midAllocaRes A.logic mf.fn.allocas ab))
        (wpFnTerm (progArch A lm P ext cfg onExit) lm ext cfg mf.fn ab
          (fun rets => A.logic.bupd (A.logic.sepConj (midAllocaRes A.logic mf.fn.allocas ab) (k rets)))
          (fun rets => A.logic.bupd (A.logic.sepConj (midAllocaRes A.logic mf.fn.allocas ab) (k rets)))
          onExit args)) :
    A.logic.Entails Pre (wpProgCall A lm P ext cfg onExit sym cc args k) := by
  letI : IpmLogic Prop_ := A.logic
  refine A.logic.entails_trans ?_ (wpProgCall_unfold A lm P ext cfg onExit sym cc args k)
  unfold wpProgCallStep
  refine A.logic.entails_trans ?_ (uninitBupd_intro A.logic _)
  rw [hLookup]
  refine A.logic.pure_sepConj_intro_left hCc ?_
  refine A.logic.sepForallT_intro fun ab => A.logic.sepImp_intro ?_
  rw [A.logic.sepConj_comm]
  exact A.logic.pure_sepConj_elim_left fun hab => A.logic.sepImp_intro (hBody ab hab)

/-- Enter a zero-alloca internal lifted function `mf` (`mf.fn.allocas = []`) with ZERO `allocaRes`
    and ZERO `|==>`. -/
theorem wpProgCall_enter_noAllocas {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {sym : SymId} {cc : CallConvId} {mf : MidFn} {args : List Val}
    {Pre : Prop_} {k : List Val → Prop_}
    (hLookup : P.fns sym = some mf) (hCc : mf.cc = cc)
    (hNoAllocas : mf.fn.allocas = [])
    (hBody : ∀ ab : AllocaId → BitVec 64, mf.abPred ab →
      A.logic.Entails Pre
        (wpFnTerm (progArch A lm P ext cfg onExit) lm ext cfg mf.fn ab k k onExit args)) :
    A.logic.Entails Pre (wpProgCall A lm P ext cfg onExit sym cc args k) := by
  refine wpProgCall_enter hLookup hCc fun ab hab => ?_
  rw [hNoAllocas, midAllocaRes_nil, A.logic.sepConj_emp]
  refine A.logic.entails_trans (hBody ab hab) ?_
  have hRet : ∀ r, A.logic.Entails (k r) (A.logic.bupd (A.logic.sepConj A.logic.emp (k r))) := fun r => by
    rw [A.logic.emp_sepConj]; exact A.logic.bupd_intro (k r)
  exact wpFnTerm_mono (progArch A lm P ext cfg onExit) lm ext cfg mf.fn ab hRet hRet (fun _ _ h => h) args

/-! ## 2. Direct Dispatch Bridge (`wpOps_midCall`, `wpTerm_midTailCall`) -/

private theorem midCallSpec_intro {Prop_ : Type} {L : IpmLogic Prop_}
    {callRec : CallHandler Prop_} {sym : SymId} {cc : CallConvId} {args : List Val}
    {cont : List Val → Prop_} {Pre : Prop_}
    (hCall : L.Entails Pre (callRec sym cc args cont)) :
    L.Entails Pre
      (L.sepExistsT fun spec : V4CallSpec Prop_ =>
        L.sepConj (L.pure (∀ vs, L.Entails (spec.pre vs) (callRec sym cc vs (spec.post vs))))
          (L.sepConj (spec.pre args)
            (L.sepForallT fun rets => L.sepImp (spec.post args rets) (cont rets)))) := by
  letI : IpmLogic Prop_ := L
  let spec : V4CallSpec Prop_ :=
    { cc := cc, pre := fun vs => callRec sym cc vs cont, post := fun _ rets => cont rets }
  refine L.entails_trans ?_ (L.sepExistsT_intro _ spec)
  refine L.pure_sepConj_intro_left (fun _ => L.entails_refl _) ?_
  have hEmp : L.Entails Pre (L.sepConj Pre L.emp) := by rw [L.sepConj_emp]; exact L.entails_refl _
  refine L.entails_trans hEmp (L.sepConj_mono hCall ?_)
  refine L.sepForallT_intro fun rets => L.sepImp_intro ?_
  rw [L.emp_sepConj]; exact L.entails_refl _

/-- Universal call introduction for `midArch A callRec`: any `Pre ⊢ callRec sym cc args cont`
    immediately discharges `Op.call sym cc argVars` without inventing a `V4CallSpec`. -/
theorem wpOps_midCall {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {callRec : CallHandler Prop_} {ext : A.EnvCtx} {cfg : A.CallCfg}
    {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → Prop_} {Pre : Prop_}
    (hCall : A.logic.Entails Pre
      (callRec sym cc (envGetList env argVars) fun rets =>
        wpOps (midArch A callRec) lm ext cfg ab onExit rest (rets.reverse ++ env) k)) :
    A.logic.Entails Pre
      (wpOps (midArch A callRec) lm ext cfg ab onExit (.call sym cc argVars :: rest) env k) :=
  midCallSpec_intro hCall

/-- Universal tail-call introduction for `midArch A callRec`. -/
theorem wpTerm_midTailCall {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {callRec : CallHandler Prop_} {ext : A.EnvCtx} {blkId : BlockId}
    {jump : BlockId → List Val → Prop_} {post tailPost : List Val → Prop_}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {env : List Val} {Pre : Prop_}
    (hCall : A.logic.Entails Pre (callRec sym cc (envGetList env argVars) tailPost)) :
    A.logic.Entails Pre
      (wpTerm (midArch A callRec) lm ext blkId jump post tailPost (.tailCall sym cc argVars) env) :=
  midCallSpec_intro hCall

/-! ## 3. Rule 1 — Direct IR Call Unfolding / Symbolic Inlining -/

/-- **Rule 1 (General)**: Inline an internal `Op.call sym cc argVars` directly into `mf.fn`'s
    lifted IR body, allocating and reclaiming `mf.fn.allocas`. -/
theorem wpProgOps_call_inline {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg} {abCaller : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {sym : SymId} {cc : CallConvId} {mf : MidFn} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → Prop_} {Pre : Prop_}
    (hLookup : P.fns sym = some mf) (hCc : mf.cc = cc)
    (hBody : ∀ ab : AllocaId → BitVec 64, mf.abPred ab →
      A.logic.Entails (A.logic.sepConj Pre (midAllocaRes A.logic mf.fn.allocas ab))
        (wpFnTerm (progArch A lm P ext cfg onExit) lm ext cfg mf.fn ab
          (fun rets => A.logic.bupd (A.logic.sepConj (midAllocaRes A.logic mf.fn.allocas ab)
            (wpOps (progArch A lm P ext cfg onExit) lm ext cfg abCaller onExit rest (rets.reverse ++ env) k)))
          (fun rets => A.logic.bupd (A.logic.sepConj (midAllocaRes A.logic mf.fn.allocas ab)
            (wpOps (progArch A lm P ext cfg onExit) lm ext cfg abCaller onExit rest (rets.reverse ++ env) k)))
          onExit (envGetList env argVars))) :
    A.logic.Entails Pre
      (wpOps (progArch A lm P ext cfg onExit) lm ext cfg abCaller onExit
        (.call sym cc argVars :: rest) env k) :=
  wpOps_midCall (wpProgCall_enter hLookup hCc hBody)

/-- **Rule 1 (Zero-Alloca Fast Path)**: Inline a zero-alloca internal helper (`mf.fn.allocas = []`)
    straight into `mf.fn`'s lifted IR body with ZERO `allocaRes` and ZERO `|==>`. -/
theorem wpProgOps_call_inline_noAllocas {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg} {abCaller : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {sym : SymId} {cc : CallConvId} {mf : MidFn} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → Prop_} {Pre : Prop_}
    (hLookup : P.fns sym = some mf) (hCc : mf.cc = cc) (hNoAllocas : mf.fn.allocas = [])
    (hBody : ∀ ab : AllocaId → BitVec 64, mf.abPred ab →
      A.logic.Entails Pre
        (wpFnTerm (progArch A lm P ext cfg onExit) lm ext cfg mf.fn ab
          (fun rets => wpOps (progArch A lm P ext cfg onExit) lm ext cfg abCaller onExit rest (rets.reverse ++ env) k)
          (fun rets => wpOps (progArch A lm P ext cfg onExit) lm ext cfg abCaller onExit rest (rets.reverse ++ env) k)
          onExit (envGetList env argVars))) :
    A.logic.Entails Pre
      (wpOps (progArch A lm P ext cfg onExit) lm ext cfg abCaller onExit
        (.call sym cc argVars :: rest) env k) :=
  wpOps_midCall (wpProgCall_enter_noAllocas hLookup hCc hNoAllocas hBody)

/-- **Rule 1 (Tail-Call General)**: Inline an internal `Term.tailCall sym cc argVars`. -/
theorem wpProgTerm_tailCall_inline {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg} {blkId : BlockId}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {jump : BlockId → List Val → Prop_} {post tailPost : List Val → Prop_}
    {sym : SymId} {cc : CallConvId} {mf : MidFn} {argVars : List VarId} {env : List Val} {Pre : Prop_}
    (hLookup : P.fns sym = some mf) (hCc : mf.cc = cc)
    (hBody : ∀ ab : AllocaId → BitVec 64, mf.abPred ab →
      A.logic.Entails (A.logic.sepConj Pre (midAllocaRes A.logic mf.fn.allocas ab))
        (wpFnTerm (progArch A lm P ext cfg onExit) lm ext cfg mf.fn ab
          (fun rets => A.logic.bupd (A.logic.sepConj (midAllocaRes A.logic mf.fn.allocas ab) (tailPost rets)))
          (fun rets => A.logic.bupd (A.logic.sepConj (midAllocaRes A.logic mf.fn.allocas ab) (tailPost rets)))
          onExit (envGetList env argVars))) :
    A.logic.Entails Pre
      (wpTerm (progArch A lm P ext cfg onExit) lm ext blkId jump post tailPost
        (.tailCall sym cc argVars) env) :=
  wpTerm_midTailCall (wpProgCall_enter hLookup hCc hBody)

/-- **Rule 1 (Tail-Call Zero-Alloca Fast Path)**: Inline a zero-alloca internal `Term.tailCall`. -/
theorem wpProgTerm_tailCall_inline_noAllocas {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg} {blkId : BlockId}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {jump : BlockId → List Val → Prop_} {post tailPost : List Val → Prop_}
    {sym : SymId} {cc : CallConvId} {mf : MidFn} {argVars : List VarId} {env : List Val} {Pre : Prop_}
    (hLookup : P.fns sym = some mf) (hCc : mf.cc = cc) (hNoAllocas : mf.fn.allocas = [])
    (hBody : ∀ ab : AllocaId → BitVec 64, mf.abPred ab →
      A.logic.Entails Pre
        (wpFnTerm (progArch A lm P ext cfg onExit) lm ext cfg mf.fn ab
          tailPost tailPost onExit (envGetList env argVars))) :
    A.logic.Entails Pre
      (wpTerm (progArch A lm P ext cfg onExit) lm ext blkId jump post tailPost
        (.tailCall sym cc argVars) env) :=
  wpTerm_midTailCall (wpProgCall_enter_noAllocas hLookup hCc hNoAllocas hBody)

/-! ## 4. Rule 2 — Lightweight IR-Level Modular Call Contracts (`MidSpec`, `MidSpecOk`) -/

/-- Lightweight ISA-agnostic, ABI-free IR-level function contract over typed IR values `List Val`. -/
structure MidSpec (Prop_ : Type) where
  pre : List Val → Prop_
  post : List Val → List Val → Prop_

/-- Verification judgment that `(sym, cc)` in `P` satisfies IR-level contract `S`. -/
@[expose] def MidSpecOk {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (P : MidProg) (ext : A.EnvCtx) (cfg : A.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (sym : SymId) (cc : CallConvId) (S : MidSpec Prop_) : Prop :=
  ∀ args : List Val,
    A.logic.Entails (S.pre args) (wpProgCall A lm P ext cfg onExit sym cc args (S.post args))

/-- Typeclass packaging `SyscallFrameHyp A lm cfg onExit` uniformly for all `(cfg, onExit)`. -/
class HasSyscallFrame {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel) : Prop where
  frame_l : ∀ cfg onExit, SyscallFrameHyp A lm cfg onExit

private theorem wpProgCall_apply_lemma {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {sym : SymId} {cc : CallConvId} {args : List Val}
    {Pre P_callee F : Prop_} {Q_callee cont : List Val → Prop_}
    [hSys : HasSyscallFrame A lm]
    (hSpec : A.logic.Entails P_callee (wpProgCall A lm P ext cfg onExit sym cc args Q_callee))
    (hPre : A.logic.Entails Pre (A.logic.sepConj P_callee F))
    (hCont : ∀ rets : List Val, A.logic.Entails (A.logic.sepConj (Q_callee rets) F) (cont rets)) :
    A.logic.Entails Pre (wpProgCall A lm P ext cfg onExit sym cc args cont) := by
  letI : IpmLogic Prop_ := A.logic
  refine A.logic.entails_trans hPre ?_
  rw [A.logic.sepConj_comm]
  refine A.logic.entails_trans (IpmLogic.sepConj_mono_right F hSpec) ?_
  refine A.logic.entails_trans (wpProgCall_frame_l A lm P ext cfg onExit (hSys.frame_l cfg onExit) sym cc _ Q_callee F) ?_
  refine wpProgCall_mono A lm P ext cfg onExit fun rets => ?_
  rw [A.logic.sepConj_comm]
  exact hCont rets

/-- **Rule 2 (Direct Parametric Lemma)**: Discharge `Op.call sym cc argVars` using any IR-level
    theorem `hSpec : P_callee ⊢ wpProgCall ... sym cc argVals Q_callee` and frame `F`. -/
theorem wpProgOps_call_lemma {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → Prop_} {Pre P_callee F : Prop_}
    {Q_callee : List Val → Prop_}
    [HasSyscallFrame A lm]
    (hSpec : A.logic.Entails P_callee (wpProgCall A lm P ext cfg onExit sym cc (envGetList env argVars) Q_callee))
    (hPre : A.logic.Entails Pre (A.logic.sepConj P_callee F))
    (hCont : ∀ rets : List Val,
      A.logic.Entails (A.logic.sepConj (Q_callee rets) F)
        (wpOps (progArch A lm P ext cfg onExit) lm ext cfg ab onExit rest (rets.reverse ++ env) k)) :
    A.logic.Entails Pre
      (wpOps (progArch A lm P ext cfg onExit) lm ext cfg ab onExit
        (.call sym cc argVars :: rest) env k) :=
  wpOps_midCall (wpProgCall_apply_lemma hSpec hPre hCont)

/-- **Rule 2 (Tail-Call Parametric Lemma)**: Discharge `Term.tailCall` via a parametric IR lemma. -/
theorem wpProgTerm_tailCall_lemma {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg} {blkId : BlockId}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {jump : BlockId → List Val → Prop_} {post tailPost : List Val → Prop_}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {env : List Val}
    {Pre P_callee F : Prop_} {Q_callee : List Val → Prop_}
    [HasSyscallFrame A lm]
    (hSpec : A.logic.Entails P_callee (wpProgCall A lm P ext cfg onExit sym cc (envGetList env argVars) Q_callee))
    (hPre : A.logic.Entails Pre (A.logic.sepConj P_callee F))
    (hCont : ∀ rets : List Val, A.logic.Entails (A.logic.sepConj (Q_callee rets) F) (tailPost rets)) :
    A.logic.Entails Pre
      (wpTerm (progArch A lm P ext cfg onExit) lm ext blkId jump post tailPost
        (.tailCall sym cc argVars) env) :=
  wpTerm_midTailCall (wpProgCall_apply_lemma hSpec hPre hCont)

/-! ## 5. Rule 3 — External FFI / Library Calls (`P.fns sym = none`) -/

/-- Lift an external `A.hasCall ext sym cc spec` into `wpProgCall`. -/
theorem wpProgCall_ext {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {sym : SymId} {cc : CallConvId} {args : List Val} {spec : V4CallSpec Prop_}
    {Pre F : Prop_} {k : List Val → Prop_}
    (hNone : P.fns sym = none)
    (hExt : A.hasCall ext sym cc spec)
    (hPre : A.logic.Entails Pre (A.logic.sepConj (spec.pre args) F))
    (hCont : ∀ rets : List Val, A.logic.Entails (A.logic.sepConj (spec.post args rets) F) (k rets)) :
    A.logic.Entails Pre (wpProgCall A lm P ext cfg onExit sym cc args k) := by
  letI : IpmLogic Prop_ := A.logic
  refine A.logic.entails_trans ?_ (wpProgCall_unfold A lm P ext cfg onExit sym cc args k)
  unfold wpProgCallStep
  refine A.logic.entails_trans ?_ (uninitBupd_intro A.logic _)
  rw [hNone]
  refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ spec)
  refine A.logic.pure_sepConj_intro_left hExt ?_
  refine A.logic.entails_trans hPre (IpmLogic.sepConj_mono_right _ ?_)
  refine A.logic.sepForallT_intro fun rets => A.logic.sepImp_intro ?_
  rw [A.logic.sepConj_comm]
  exact hCont rets

/-- **Rule 3**: Discharge an external FFI/library `Op.call sym cc argVars` where `P.fns sym = none`. -/
theorem wpProgOps_call_ext {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → Prop_} {spec : V4CallSpec Prop_} {Pre F : Prop_}
    (hNone : P.fns sym = none)
    (hExt : A.hasCall ext sym cc spec)
    (hPre : A.logic.Entails Pre (A.logic.sepConj (spec.pre (envGetList env argVars)) F))
    (hCont : ∀ rets : List Val,
      A.logic.Entails (A.logic.sepConj (spec.post (envGetList env argVars) rets) F)
        (wpOps (progArch A lm P ext cfg onExit) lm ext cfg ab onExit rest (rets.reverse ++ env) k)) :
    A.logic.Entails Pre
      (wpOps (progArch A lm P ext cfg onExit) lm ext cfg ab onExit
        (.call sym cc argVars :: rest) env k) :=
  wpOps_midCall (wpProgCall_ext hNone hExt hPre hCont)

/-- **Rule 3 (Tail-Call)**: Discharge an external FFI/library `Term.tailCall` where `P.fns sym = none`. -/
theorem wpProgTerm_tailCall_ext {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg} {blkId : BlockId}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {jump : BlockId → List Val → Prop_} {post tailPost : List Val → Prop_}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {env : List Val}
    {spec : V4CallSpec Prop_} {Pre F : Prop_}
    (hNone : P.fns sym = none)
    (hExt : A.hasCall ext sym cc spec)
    (hPre : A.logic.Entails Pre (A.logic.sepConj (spec.pre (envGetList env argVars)) F))
    (hCont : ∀ rets : List Val,
      A.logic.Entails (A.logic.sepConj (spec.post (envGetList env argVars) rets) F) (tailPost rets)) :
    A.logic.Entails Pre
      (wpTerm (progArch A lm P ext cfg onExit) lm ext blkId jump post tailPost
        (.tailCall sym cc argVars) env) :=
  wpTerm_midTailCall (wpProgCall_ext hNone hExt hPre hCont)

/-! ## 6. Architecture-Polymorphic Loop Induction (`wpBlockTerm_[wf_]loop_gen`) -/

/-- Strong `Nat` induction over any `wpBlockTerm` (including `progArch A .erased P ext cfg onExit`). -/
theorem wpBlockTerm_loop_gen {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → Prop_}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    (loopBlk : BlockId) (inv : Nat → List Val → Prop_)
    (hStep : ∀ (n : Nat) (args : List Val),
      (∀ m args', m < n →
        A.logic.Entails (inv m args')
          (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit loopBlk args')) →
      A.logic.Entails (inv n args)
        (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit loopBlk args)) :
    ∀ (n : Nat) (args : List Val),
      A.logic.Entails (inv n args)
        (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit loopBlk args) := by
  intro n
  exact Nat.strongRecOn n fun k ih args => hStep k args (fun m args' hm => ih m hm args')

/-- Well-founded induction over any `wpBlockTerm`. -/
theorem wpBlockTerm_wf_loop_gen {Prop_ α : Type} {r : α → α → Prop} (hwf : WellFounded r)
    {A : V4Arch Prop_} {lm : LeakModel}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → Prop_}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    (loopBlk : BlockId) (inv : α → List Val → Prop_)
    (hStep : ∀ (x : α) (args : List Val),
      (∀ y args', r y x →
        A.logic.Entails (inv y args')
          (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit loopBlk args')) →
      A.logic.Entails (inv x args)
        (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit loopBlk args)) :
    ∀ (x : α) (args : List Val),
      A.logic.Entails (inv x args)
        (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit loopBlk args) := by
  intro x
  exact hwf.induction (C := fun a => ∀ args : List Val,
      A.logic.Entails (inv a args)
        (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit loopBlk args))
    x fun a ih args => hStep a args (fun y args' hy => ih y hy args')

/-! ## 7. Modal Rules & Structural `ElimBupd` / `ElimUninit` Instances -/

theorem wpProgCall_bupd {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {sym : SymId} {cc : CallConvId} {args : List Val} {k : List Val → Prop_}
    {Pre Q : Prop_}
    (hUpd : A.logic.Entails Pre (A.logic.bupd Q))
    (hWp : A.logic.Entails Q (wpProgCall A lm P ext cfg onExit sym cc args k)) :
    A.logic.Entails Pre (wpProgCall A lm P ext cfg onExit sym cc args k) :=
  A.logic.entails_trans hUpd
    (A.logic.entails_trans (A.logic.bupd_mono hWp)
      (wpProgCall_bupd_elim A lm P ext cfg onExit sym cc args k))

theorem wpProgOps_call_bupd {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → Prop_} {Pre Q : Prop_}
    (hUpd : A.logic.Entails Pre (A.logic.bupd Q))
    (hCall : A.logic.Entails Q
      (wpProgCall A lm P ext cfg onExit sym cc (envGetList env argVars) fun rets =>
        wpOps (progArch A lm P ext cfg onExit) lm ext cfg ab onExit rest (rets.reverse ++ env) k)) :
    A.logic.Entails Pre
      (wpOps (progArch A lm P ext cfg onExit) lm ext cfg ab onExit
        (.call sym cc argVars :: rest) env k) :=
  wpOps_midCall (wpProgCall_bupd hUpd hCall)

theorem wpProgTerm_tailCall_bupd {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg} {blkId : BlockId}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {jump : BlockId → List Val → Prop_} {post tailPost : List Val → Prop_}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {env : List Val} {Pre Q : Prop_}
    (hUpd : A.logic.Entails Pre (A.logic.bupd Q))
    (hCall : A.logic.Entails Q
      (wpProgCall A lm P ext cfg onExit sym cc (envGetList env argVars) tailPost)) :
    A.logic.Entails Pre
      (wpTerm (progArch A lm P ext cfg onExit) lm ext blkId jump post tailPost
        (.tailCall sym cc argVars) env) :=
  wpTerm_midTailCall (wpProgCall_bupd hUpd hCall)

theorem wpProgOps_call_materialize_uninit {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → Prop_} {R : Prop_} (addr : BitVec 64) (len : Nat)
    (hCall : ∀ bs : List (BitVec 8), bs.length = len →
      A.logic.Entails (A.logic.sepConj (A.logic.ptsTo addr .full bs) R)
        (wpProgCall A lm P ext cfg onExit sym cc (envGetList env argVars) fun rets =>
          wpOps (progArch A lm P ext cfg onExit) lm ext cfg ab onExit rest (rets.reverse ++ env) k)) :
    A.logic.Entails (A.logic.sepConj (A.logic.ptsToUninit addr len) R)
      (wpOps (progArch A lm P ext cfg onExit) lm ext cfg ab onExit
        (.call sym cc argVars :: rest) env k) :=
  wpOps_midCall (wpProgCall_materialize_uninit A lm P ext cfg onExit sym cc _ _ addr len R hCall)

theorem wpProgTerm_tailCall_materialize_uninit {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg} {blkId : BlockId}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {jump : BlockId → List Val → Prop_} {post tailPost : List Val → Prop_}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {env : List Val} {R : Prop_}
    (addr : BitVec 64) (len : Nat)
    (hCall : ∀ bs : List (BitVec 8), bs.length = len →
      A.logic.Entails (A.logic.sepConj (A.logic.ptsTo addr .full bs) R)
        (wpProgCall A lm P ext cfg onExit sym cc (envGetList env argVars) tailPost)) :
    A.logic.Entails (A.logic.sepConj (A.logic.ptsToUninit addr len) R)
      (wpTerm (progArch A lm P ext cfg onExit) lm ext blkId jump post tailPost
        (.tailCall sym cc argVars) env) :=
  wpTerm_midTailCall (wpProgCall_materialize_uninit A lm P ext cfg onExit sym cc _ _ addr len R hCall)

private theorem wpOps_pure_erased_unfold {Prop_ : Type} (A : V4Arch Prop_) (envCtx : A.EnvCtx)
    (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (pop : CorePureOp) (argVars : List VarId) (rest : List Op) (env : List Val)
    (k : List Val → Prop_) :
    A.logic.Entails
      (wpOps A .erased envCtx cfg ab onExit (.pure pop argVars :: rest) env k)
      (wpOps A .erased envCtx cfg ab onExit rest
        (evalCorePureOp (A.symAddr envCtx) ab (A.tlsBase cfg) pop (envGetList env argVars) :: env) k) := by
  dsimp only [wpOps, wpOp]
  cases pop with
  | bin bop w =>
      dsimp only; split
      · rw [A.emitLeak_erased, A.logic.emp_sepConj]; exact A.logic.entails_refl _
      · exact A.logic.entails_refl _
  | _ => exact A.logic.entails_refl _

private theorem wpProgCall_of_callSpec {Prop_ : Type} (A : V4Arch Prop_) (P : MidProg)
    (ext : A.EnvCtx) (cfg : A.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (sym : SymId) (cc : CallConvId) (args : List Val) (cont : List Val → Prop_)
    [hSys : HasSyscallFrame A .erased] :
    A.logic.Entails
      (A.logic.sepExistsT fun spec : V4CallSpec Prop_ =>
        A.logic.sepConj (A.logic.pure (∀ vs, A.logic.Entails (spec.pre vs)
            (wpProgCall A .erased P ext cfg onExit sym cc vs (spec.post vs))))
          (A.logic.sepConj (spec.pre args)
            (A.logic.sepForallT fun rets => A.logic.sepImp (spec.post args rets) (cont rets))))
      (wpProgCall A .erased P ext cfg onExit sym cc args cont) := by
  letI : IpmLogic Prop_ := A.logic
  refine A.logic.sepExistsT_elim fun spec => A.logic.pure_sepConj_elim_left fun hSpec => ?_
  refine A.logic.entails_trans (IpmLogic.sepConj_mono_left _ (hSpec _)) ?_
  rw [A.logic.sepConj_comm]
  refine A.logic.entails_trans
    (wpProgCall_frame_l A .erased P ext cfg onExit (hSys.frame_l cfg onExit) sym cc _ _ _) ?_
  refine wpProgCall_mono A .erased P ext cfg onExit fun rets => ?_
  exact A.logic.entails_trans (IpmLogic.sepConj_mono_left _ (A.logic.sepForallT_elim _ rets))
    (IpmLogic.sepImp_mp _ _)

instance instElimBupdWpOpsNil {Prop_ : Type} (A : V4Arch Prop_) (envCtx : A.EnvCtx)
    (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (env : List Val) (k : List Val → Prop_) [hK : @ElimBupd Prop_ A.logic (k env)] :
    @ElimBupd Prop_ A.logic (wpOps A .erased envCtx cfg ab onExit [] env k) :=
  @ElimBupd.mk Prop_ A.logic _ hK.elim_bupd

instance instElimUninitWpOpsNil {Prop_ : Type} (A : V4Arch Prop_) (envCtx : A.EnvCtx)
    (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (env : List Val) (k : List Val → Prop_) [hK : @ElimUninit Prop_ A.logic (k env)] :
    @ElimUninit Prop_ A.logic (wpOps A .erased envCtx cfg ab onExit [] env k) :=
  @ElimUninit.mk Prop_ A.logic _ hK.elim_uninit

instance instElimBupdWpOpsPure {Prop_ : Type} (A : V4Arch Prop_) (envCtx : A.EnvCtx)
    (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (pop : CorePureOp) (argVars : List VarId) (rest : List Op) (env : List Val)
    (k : List Val → Prop_)
    [hRest : @ElimBupd Prop_ A.logic
      (wpOps A .erased envCtx cfg ab onExit rest
        (evalCorePureOp (A.symAddr envCtx) ab (A.tlsBase cfg) pop (envGetList env argVars) :: env) k)] :
    @ElimBupd Prop_ A.logic
      (wpOps A .erased envCtx cfg ab onExit (.pure pop argVars :: rest) env k) :=
  @ElimBupd.mk Prop_ A.logic _ <|
    A.logic.entails_trans (A.logic.bupd_mono (wpOps_pure_erased_unfold A envCtx cfg ab onExit pop argVars rest env k))
      (A.logic.entails_trans hRest.elim_bupd (wpOps_pure_erased_step_val rfl (A.logic.entails_refl _)))

instance instElimUninitWpOpsPure {Prop_ : Type} (A : V4Arch Prop_) (envCtx : A.EnvCtx)
    (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (pop : CorePureOp) (argVars : List VarId) (rest : List Op) (env : List Val)
    (k : List Val → Prop_)
    [hRest : @ElimUninit Prop_ A.logic
      (wpOps A .erased envCtx cfg ab onExit rest
        (evalCorePureOp (A.symAddr envCtx) ab (A.tlsBase cfg) pop (envGetList env argVars) :: env) k)] :
    @ElimUninit Prop_ A.logic
      (wpOps A .erased envCtx cfg ab onExit (.pure pop argVars :: rest) env k) :=
  @ElimUninit.mk Prop_ A.logic _ fun addr len R h =>
    wpOps_pure_erased_step_val rfl <| hRest.elim_uninit addr len R fun bs hbs =>
      A.logic.entails_trans (h bs hbs) (wpOps_pure_erased_unfold A envCtx cfg ab onExit pop argVars rest env k)

instance instElimBupdWpOpsStore {Prop_ : Type} (A : V4Arch Prop_) (envCtx : A.EnvCtx)
    (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (w : MemW) (addrVar valVar : VarId) (rest : List Op) (env : List Val)
    (k : List Val → Prop_) :
    @ElimBupd Prop_ A.logic
      (wpOps A .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k) :=
  @ElimBupd.mk Prop_ A.logic _ (by
    dsimp only [wpOps, wpOp]
    rw [A.emitLeak_erased, A.logic.emp_sepConj]
    exact A.logic.bupd_idemp _)

instance instElimBupdWpOpsProgCall {Prop_ : Type} (A : V4Arch Prop_) (P : MidProg)
    (ext : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (sym : SymId) (cc : CallConvId) (argVars : List VarId) (rest : List Op)
    (env : List Val) (k : List Val → Prop_) [HasSyscallFrame A .erased] :
    @ElimBupd Prop_ A.logic
      (wpOps (progArch A .erased P ext cfg onExit) .erased ext cfg ab onExit
        (.call sym cc argVars :: rest) env k) :=
  @ElimBupd.mk Prop_ A.logic _ <|
    wpProgOps_call_bupd (A.logic.entails_refl _) (wpProgCall_of_callSpec A P ext cfg onExit sym cc _ _)

instance instElimUninitWpOpsProgCall {Prop_ : Type} (A : V4Arch Prop_) (P : MidProg)
    (ext : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (sym : SymId) (cc : CallConvId) (argVars : List VarId) (rest : List Op)
    (env : List Val) (k : List Val → Prop_) [HasSyscallFrame A .erased] :
    @ElimUninit Prop_ A.logic
      (wpOps (progArch A .erased P ext cfg onExit) .erased ext cfg ab onExit
        (.call sym cc argVars :: rest) env k) :=
  @ElimUninit.mk Prop_ A.logic _ fun addr len _ h =>
    wpProgOps_call_materialize_uninit addr len fun bs hbs =>
      A.logic.entails_trans (h bs hbs) (wpProgCall_of_callSpec A P ext cfg onExit sym cc _ _)

instance instElimBupdWpTermProgTailCall {Prop_ : Type} (A : V4Arch Prop_) (P : MidProg)
    (ext : A.EnvCtx) (cfg : A.CallCfg) (blkId : BlockId)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (jump : BlockId → List Val → Prop_) (post tailPost : List Val → Prop_)
    (sym : SymId) (cc : CallConvId) (argVars : List VarId) (env : List Val)
    [HasSyscallFrame A .erased] :
    @ElimBupd Prop_ A.logic
      (wpTerm (progArch A .erased P ext cfg onExit) .erased ext blkId jump post tailPost
        (.tailCall sym cc argVars) env) :=
  @ElimBupd.mk Prop_ A.logic _ <|
    wpProgTerm_tailCall_bupd (A.logic.entails_refl _) (wpProgCall_of_callSpec A P ext cfg onExit sym cc _ _)

instance instElimUninitWpTermProgTailCall {Prop_ : Type} (A : V4Arch Prop_) (P : MidProg)
    (ext : A.EnvCtx) (cfg : A.CallCfg) (blkId : BlockId)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (jump : BlockId → List Val → Prop_) (post tailPost : List Val → Prop_)
    (sym : SymId) (cc : CallConvId) (argVars : List VarId) (env : List Val)
    [HasSyscallFrame A .erased] :
    @ElimUninit Prop_ A.logic
      (wpTerm (progArch A .erased P ext cfg onExit) .erased ext blkId jump post tailPost
        (.tailCall sym cc argVars) env) :=
  @ElimUninit.mk Prop_ A.logic _ fun addr len _ h =>
    wpProgTerm_tailCall_materialize_uninit addr len fun bs hbs =>
      A.logic.entails_trans (h bs hbs) (wpProgCall_of_callSpec A P ext cfg onExit sym cc _ _)

instance instElimBupdWpTermRet {Prop_ : Type} (A : V4Arch Prop_) (envCtx : A.EnvCtx)
    (blkId : BlockId) (jump : BlockId → List Val → Prop_) (post tailPost : List Val → Prop_)
    (retVars : List VarId) (env : List Val)
    [hPost : @ElimBupd Prop_ A.logic (post (envGetList env retVars))] :
    @ElimBupd Prop_ A.logic
      (wpTerm A .erased envCtx blkId jump post tailPost (.ret retVars) env) :=
  @ElimBupd.mk Prop_ A.logic _ hPost.elim_bupd

instance instElimUninitWpTermRet {Prop_ : Type} (A : V4Arch Prop_) (envCtx : A.EnvCtx)
    (blkId : BlockId) (jump : BlockId → List Val → Prop_) (post tailPost : List Val → Prop_)
    (retVars : List VarId) (env : List Val)
    [hPost : @ElimUninit Prop_ A.logic (post (envGetList env retVars))] :
    @ElimUninit Prop_ A.logic
      (wpTerm A .erased envCtx blkId jump post tailPost (.ret retVars) env) :=
  @ElimUninit.mk Prop_ A.logic _ hPost.elim_uninit

theorem wpProgOps_call_ext_bupd {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → Prop_} {spec : V4CallSpec Prop_} {Pre F : Prop_}
    (hNone : P.fns sym = none)
    (hExt : A.hasCall ext sym cc spec)
    (hPre : A.logic.Entails Pre (A.logic.bupd (A.logic.sepConj (spec.pre (envGetList env argVars)) F)))
    (hCont : ∀ rets : List Val,
      A.logic.Entails (A.logic.sepConj (spec.post (envGetList env argVars) rets) F)
        (wpOps (progArch A lm P ext cfg onExit) lm ext cfg ab onExit rest (rets.reverse ++ env) k)) :
    A.logic.Entails Pre
      (wpOps (progArch A lm P ext cfg onExit) lm ext cfg ab onExit
        (.call sym cc argVars :: rest) env k) :=
  wpProgOps_call_bupd hPre (wpProgCall_ext hNone hExt (A.logic.entails_refl _) hCont)

theorem wpProgTerm_tailCall_ext_bupd {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg} {blkId : BlockId}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {jump : BlockId → List Val → Prop_} {post tailPost : List Val → Prop_}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {env : List Val}
    {spec : V4CallSpec Prop_} {Pre F : Prop_}
    (hNone : P.fns sym = none)
    (hExt : A.hasCall ext sym cc spec)
    (hPre : A.logic.Entails Pre (A.logic.bupd (A.logic.sepConj (spec.pre (envGetList env argVars)) F)))
    (hCont : ∀ rets : List Val,
      A.logic.Entails (A.logic.sepConj (spec.post (envGetList env argVars) rets) F) (tailPost rets)) :
    A.logic.Entails Pre
      (wpTerm (progArch A lm P ext cfg onExit) lm ext blkId jump post tailPost
        (.tailCall sym cc argVars) env) :=
  wpProgTerm_tailCall_bupd hPre (wpProgCall_ext hNone hExt (A.logic.entails_refl _) hCont)

/-- **Rule 2 (`bupd`)**: Discharge `Op.call` via a parametric IR lemma with a `|==>`-wrapped precondition split. -/
theorem wpProgOps_call_lemma_bupd {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → Prop_} {Pre P_callee F : Prop_}
    {Q_callee : List Val → Prop_}
    [HasSyscallFrame A lm]
    (hSpec : A.logic.Entails P_callee (wpProgCall A lm P ext cfg onExit sym cc (envGetList env argVars) Q_callee))
    (hPre : A.logic.Entails Pre (A.logic.bupd (A.logic.sepConj P_callee F)))
    (hCont : ∀ rets : List Val,
      A.logic.Entails (A.logic.sepConj (Q_callee rets) F)
        (wpOps (progArch A lm P ext cfg onExit) lm ext cfg ab onExit rest (rets.reverse ++ env) k)) :
    A.logic.Entails Pre
      (wpOps (progArch A lm P ext cfg onExit) lm ext cfg ab onExit
        (.call sym cc argVars :: rest) env k) :=
  wpOps_midCall (wpProgCall_bupd hPre (wpProgCall_apply_lemma hSpec (A.logic.entails_refl _) hCont))

/-- **Rule 2 (Tail-Call `bupd`)**: Discharge `Term.tailCall` via a parametric IR lemma with a `|==>` precondition split. -/
theorem wpProgTerm_tailCall_lemma_bupd {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg} {blkId : BlockId}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {jump : BlockId → List Val → Prop_} {post tailPost : List Val → Prop_}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {env : List Val}
    {Pre P_callee F : Prop_} {Q_callee : List Val → Prop_}
    [HasSyscallFrame A lm]
    (hSpec : A.logic.Entails P_callee (wpProgCall A lm P ext cfg onExit sym cc (envGetList env argVars) Q_callee))
    (hPre : A.logic.Entails Pre (A.logic.bupd (A.logic.sepConj P_callee F)))
    (hCont : ∀ rets : List Val, A.logic.Entails (A.logic.sepConj (Q_callee rets) F) (tailPost rets)) :
    A.logic.Entails Pre
      (wpTerm (progArch A lm P ext cfg onExit) lm ext blkId jump post tailPost
        (.tailCall sym cc argVars) env) :=
  wpTerm_midTailCall (wpProgCall_bupd hPre (wpProgCall_apply_lemma hSpec (A.logic.entails_refl _) hCont))

/-! ## 8. `bupd` Combinators & Whole-Buffer Slice Loads/Stores -/

theorem bupd_frame_l {Prop_ : Type} [L : IpmLogic Prop_] (R P : Prop_) :
    L.Entails (L.sepConj R (L.bupd P)) (L.bupd (L.sepConj R P)) := by
  rw [L.sepConj_comm]
  refine L.entails_trans (L.bupd_frame_r P R) (L.bupd_mono ?_)
  rw [L.sepConj_comm]; exact L.entails_refl _

theorem bupd_sepConj_mono {Prop_ : Type} [L : IpmLogic Prop_] {P₁ P₂ Q₁ Q₂ : Prop_}
    (h₁ : L.Entails P₁ (L.bupd Q₁)) (h₂ : L.Entails P₂ (L.bupd Q₂)) :
    L.Entails (L.sepConj P₁ P₂) (L.bupd (L.sepConj Q₁ Q₂)) :=
  L.entails_trans (L.sepConj_mono h₁ h₂) (L.bupd_sepConj Q₁ Q₂)

/-- Step `.load w addrVar` directly against a whole-buffer `L.ptsTo base dq bs` at byte offset
    `off` (`off + w.bytes ≤ bs.length`), preserving `L.ptsTo base dq bs` intact. -/
theorem wpOps_load_slice_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → Prop_}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat} {F : Prop_}
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hBound : off + w.bytes ≤ bs.length)
    (hCont : A.logic.Entails (A.logic.sepConj (A.logic.ptsTo base dq bs) F)
      (wpOps A .erased envCtx cfg ab onExit rest
        (Val.decodeLE w ((bs.drop off).take w.bytes) :: env) k)) :
    A.logic.Entails (A.logic.sepConj (A.logic.ptsTo base dq bs) F)
      (wpOps A .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k) := by
  letI : IpmLogic Prop_ := A.logic
  have hFocus := AtomSep.IPM.EnvsEntails.ptsTo_focus_ro_wandG (L := A.logic)
    (base := base) (dq := dq) (bs := bs) (off := off) (len := w.bytes) hBound
  refine A.logic.entails_trans (IpmLogic.sepConj_mono_left F hFocus) ?_
  rw [A.logic.sepConj_assoc]
  have hLen : ((bs.drop off).take w.bytes).length = w.bytes := by
    simp [List.length_take, List.length_drop]; omega
  refine wpOps_load_ptsTo_erased (a := base + BitVec.ofNat 64 off) (dq := dq)
    (bs := (bs.drop off).take w.bytes) hAddr hLen ?_
  rw [← A.logic.sepConj_assoc]
  refine A.logic.entails_trans (IpmLogic.sepConj_mono_left F (IpmLogic.sepImp_mp_symm _ _)) hCont

/-- Direct single-byte (`MemW.w8`) load from `L.ptsTo base dq bs` at index `off`. -/
theorem wpOps_load_slice_u8_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → Prop_}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat} {F : Prop_}
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hLt : off < bs.length)
    (hCont : A.logic.Entails (A.logic.sepConj (A.logic.ptsTo base dq bs) F)
      (wpOps A .erased envCtx cfg ab onExit rest (.int .w8 bs[off] :: env) k)) :
    A.logic.Entails (A.logic.sepConj (A.logic.ptsTo base dq bs) F)
      (wpOps A .erased envCtx cfg ab onExit (.load .w8 addrVar :: rest) env k) := by
  refine wpOps_load_slice_erased (w := .w8) hAddr (by simp [MemW.bytes]; omega) ?_
  have hTake : (bs.drop off).take MemW.w8.bytes = [bs[off]] := by
    rw [List.drop_eq_getElem_cons hLt]; rfl
  rw [hTake, val_decodeLE_w8]; exact hCont

/-- Pulled single-byte (`MemW.w8`) load from `L.ptsTo base dq bs` at index `off`. -/
theorem wpOps_load_slice_u8_pulled_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → Prop_}
    {P F : Prop_} {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat}
    (hPull : P = A.logic.sepConj (A.logic.ptsTo base dq bs) F)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hLt : off < bs.length)
    (hCont : A.logic.Entails P
      (wpOps A .erased envCtx cfg ab onExit rest (.int .w8 bs[off] :: env) k)) :
    A.logic.Entails P
      (wpOps A .erased envCtx cfg ab onExit (.load .w8 addrVar :: rest) env k) := by
  rw [hPull]; refine wpOps_load_slice_u8_erased hAddr hLt ?_; rwa [← hPull]

/-- Step `.load w addrVar` directly against `L.ptsToUninit a w.bytes`. -/
theorem wpOps_load_uninit_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → Prop_}
    {a : BitVec 64} {F : Prop_}
    (hAddr : (envGet env addrVar).as64 = a)
    (hCont : ∀ bs : List (BitVec 8), bs.length = w.bytes →
      A.logic.Entails (A.logic.sepConj (A.logic.ptsTo a .full bs) F)
        (wpOps A .erased envCtx cfg ab onExit rest (Val.decodeLE w bs :: env) k)) :
    A.logic.Entails (A.logic.sepConj (A.logic.ptsToUninit a w.bytes) F)
      (wpOps A .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k) := by
  letI : IpmLogic Prop_ := A.logic
  dsimp only [wpOps, wpOp]
  rw [A.emitLeak_erased, A.logic.emp_sepConj, hAddr]
  refine A.logic.entails_trans ?_ (A.logic.sepOr_intro_right _ _)
  refine IpmLogic.sepConj_mono_right _ (A.logic.sepForallT_intro fun bs => A.logic.sepImp_intro ?_)
  rw [A.logic.sepConj_comm]
  refine A.logic.pure_sepConj_elim_left fun hLen => A.logic.sepImp_intro ?_
  rw [A.logic.sepConj_comm]
  exact hCont bs hLen

/-- Pulled `.load w addrVar` against `L.ptsToUninit a w.bytes`. -/
theorem wpOps_load_uninit_pulled_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → Prop_}
    {P F : Prop_} {a : BitVec 64}
    (hPull : P = A.logic.sepConj (A.logic.ptsToUninit a w.bytes) F)
    (hAddr : (envGet env addrVar).as64 = a)
    (hCont : ∀ bs : List (BitVec 8), bs.length = w.bytes →
      A.logic.Entails (A.logic.sepConj (A.logic.ptsTo a .full bs) F)
        (wpOps A .erased envCtx cfg ab onExit rest (Val.decodeLE w bs :: env) k)) :
    A.logic.Entails P
      (wpOps A .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k) := by
  rw [hPull]; exact wpOps_load_uninit_erased hAddr hCont

/-- Step `.store .w8 addrVar valVar` directly into `L.ptsTo base .full bs` at index `off`. -/
theorem wpOps_store_slice_u8_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → Prop_}
    {base : BitVec 64} {bs : List (BitVec 8)} {off : Nat} {b : BitVec 8} {F : Prop_}
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hVal : Val.encodeLE .w8 (envGet env valVar) = [b])
    (hLt : off < bs.length)
    (hCont : A.logic.Entails (A.logic.sepConj (A.logic.ptsTo base .full (bs.set off b)) F)
      (wpOps A .erased envCtx cfg ab onExit rest env k)) :
    A.logic.Entails (A.logic.sepConj (A.logic.ptsTo base .full bs) F)
      (wpOps A .erased envCtx cfg ab onExit (.store .w8 addrVar valVar :: rest) env k) := by
  letI : IpmLogic Prop_ := A.logic
  have hFocus := AtomSep.IPM.EnvsEntails.ptsTo_focus_byte_rwG (L := A.logic)
    (base := base) (bs := bs) (off := off) hLt
  refine A.logic.entails_trans (IpmLogic.sepConj_mono_left F hFocus) ?_
  rw [A.logic.sepConj_assoc]
  refine wpOps_store_full_erased (a := base + BitVec.ofNat 64 off) (oldBs := [bs[off]])
    hAddr rfl ?_
  rw [hVal, ← A.logic.sepConj_assoc]
  refine A.logic.entails_trans (IpmLogic.sepConj_mono_left F ?_) hCont
  refine A.logic.entails_trans (IpmLogic.sepConj_mono_right _ (A.logic.sepForallT_elim _ b)) ?_
  exact IpmLogic.sepImp_mp_symm _ _

/-! ## 9. Deterministic `Op.isaRaw` Stepping Rules (Architecture-Polymorphic) -/

/-- Step any deterministic pure ISA island `Op.isaRaw id argVars` in `.erased` mode (works over
    any `A : V4Arch Prop_`, including `progArch`). -/
theorem wpOps_isaRaw_det_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {id : RawId} {eff : RawEffect} {timing : RawTiming} {retTys : List Ty}
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → Prop_} {P : Prop_}
    {ins outs : List Val}
    (hTab : A.rawTable id = some (eff, timing, retTys))
    (hIns : envGetList env argVars = ins)
    (hDet : ∀ outs', A.rawRel cfg id ins outs' → outs' = outs)
    (hCont : A.logic.Entails P
      (wpOps A .erased envCtx cfg ab onExit rest (outs.reverse ++ env) k)) :
    A.logic.Entails P
      (wpOps A .erased envCtx cfg ab onExit (.isaRaw id argVars :: rest) env k) := by
  refine wpOps_isaRaw_erased hTab fun outs' hRel _ => ?_
  rw [hIns] at hRel
  rw [hDet outs' hRel]
  exact hCont

/-- Single-output specialization of `wpOps_isaRaw_det_erased` pushing `out :: env` directly. -/
theorem wpOps_isaRaw_det1_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {id : RawId} {eff : RawEffect} {timing : RawTiming} {retTys : List Ty}
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → Prop_} {P : Prop_}
    {ins : List Val} {out : Val}
    (hTab : A.rawTable id = some (eff, timing, retTys))
    (hIns : envGetList env argVars = ins)
    (hDet : ∀ outs', A.rawRel cfg id ins outs' → outs' = [out])
    (hCont : A.logic.Entails P
      (wpOps A .erased envCtx cfg ab onExit rest (out :: env) k)) :
    A.logic.Entails P
      (wpOps A .erased envCtx cfg ab onExit (.isaRaw id argVars :: rest) env k) :=
  wpOps_isaRaw_det_erased hTab hIns hDet hCont

/-! ## 10. Byte-0 Scalar Loads (`ldrb` on `ptsToU*`), General Slice Loads, Exact Stores, & `Term.switch` -/

theorem bv_extractLsb'_zero_eq_truncate {n : Nat} (v : BitVec n) (m : Nat) :
    v.extractLsb' 0 m = v.truncate m := by
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.extractLsb', BitVec.truncate]

theorem leBytes16_head_eq (v : BitVec 16) :
    AsmCore.leBytes16 v = v.truncate 8 :: [v.extractLsb' 8 8] := by
  simp [AsmCore.leBytes16, bv_extractLsb'_zero_eq_truncate]

theorem leBytes32_head_eq (v : BitVec 32) :
    AsmCore.leBytes32 v = v.truncate 8 :: [v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8] := by
  simp [AsmCore.leBytes32, bv_extractLsb'_zero_eq_truncate]

theorem leBytes64_head_eq (v : BitVec 64) :
    AsmCore.leBytes64 v = v.truncate 8 ::
      [v.extractLsb' 8 8, v.extractLsb' 16 8, v.extractLsb' 24 8,
       v.extractLsb' 32 8, v.extractLsb' 40 8, v.extractLsb' 48 8, v.extractLsb' 56 8] := by
  simp [AsmCore.leBytes64, bv_extractLsb'_zero_eq_truncate]

/-- Direct byte-0 `.w8` load (`ldrb`) from any `L.ptsTo base dq bs` with known head byte `b0`
    (covering `ptsToU64`, `ptsToU32`, `ptsToU16`, or any cons list). Preserves `P` intact. -/
theorem wpOps_load_byte0_eq_pulled_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → Prop_}
    {P F : Prop_} {base : BitVec 64} {dq : Dfrac} {bs tail : List (BitVec 8)} {b0 : BitVec 8}
    (hPull : P = A.logic.sepConj (A.logic.ptsTo base dq bs) F)
    (hAddr : (envGet env addrVar).as64 = base)
    (hCons : bs = b0 :: tail)
    (hCont : A.logic.Entails P
      (wpOps A .erased envCtx cfg ab onExit rest (.int .w8 b0 :: env) k)) :
    A.logic.Entails P
      (wpOps A .erased envCtx cfg ab onExit (.load .w8 addrVar :: rest) env k) := by
  have hAddr0 : (envGet env addrVar).as64 = base + BitVec.ofNat 64 0 := by
    rw [hAddr, BitVec.add_zero]
  have hLt : 0 < bs.length := by rw [hCons]; simp
  refine wpOps_load_slice_u8_pulled_erased hPull hAddr0 hLt ?_
  have hGet0 : bs[0]'hLt = b0 := by simp [hCons]
  rwa [hGet0]

/-- Pulled general-width (`w : MemW`) load from a whole-buffer `L.ptsTo base dq bs` at byte offset `off`. -/
theorem wpOps_load_slice_pulled_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → Prop_}
    {P F : Prop_} {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat}
    (hPull : P = A.logic.sepConj (A.logic.ptsTo base dq bs) F)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hBound : off + w.bytes ≤ bs.length)
    (hCont : A.logic.Entails P
      (wpOps A .erased envCtx cfg ab onExit rest
        (Val.decodeLE w ((bs.drop off).take w.bytes) :: env) k)) :
    A.logic.Entails P
      (wpOps A .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k) := by
  rw [hPull]; refine wpOps_load_slice_erased hAddr hBound ?_; rwa [← hPull]

/-- Pulled exact-width load from `L.ptsTo a dq bs` (`bs.length = w.bytes`), preserving `P`. -/
theorem wpOps_load_ptsTo_pulled_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → Prop_}
    {P F : Prop_} {a : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hPull : P = A.logic.sepConj (A.logic.ptsTo a dq bs) F)
    (hAddr : (envGet env addrVar).as64 = a)
    (hLen : bs.length = w.bytes)
    (hCont : A.logic.Entails P
      (wpOps A .erased envCtx cfg ab onExit rest (Val.decodeLE w bs :: env) k)) :
    A.logic.Entails P
      (wpOps A .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k) := by
  rw [hPull]; refine wpOps_load_ptsTo_erased hAddr hLen ?_; rwa [← hPull]

/-- Pulled single-byte (`MemW.w8`) store into `L.ptsTo base .full bs` at byte index `off`. -/
theorem wpOps_store_slice_u8_pulled_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → Prop_}
    {P F : Prop_} {base : BitVec 64} {bs : List (BitVec 8)} {off : Nat} {b : BitVec 8}
    (hPull : P = A.logic.sepConj (A.logic.ptsTo base .full bs) F)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hVal : Val.encodeLE .w8 (envGet env valVar) = [b])
    (hLt : off < bs.length)
    (hCont : A.logic.Entails (A.logic.sepConj (A.logic.ptsTo base .full (bs.set off b)) F)
      (wpOps A .erased envCtx cfg ab onExit rest env k)) :
    A.logic.Entails P
      (wpOps A .erased envCtx cfg ab onExit (.store .w8 addrVar valVar :: rest) env k) := by
  rw [hPull]; exact wpOps_store_slice_u8_erased hAddr hVal hLt hCont

/-- Pulled exact-width store into `L.ptsTo a .full oldBs`. -/
theorem wpOps_store_full_pulled_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → Prop_}
    {P F : Prop_} {a : BitVec 64} {oldBs : List (BitVec 8)} {v : Val}
    (hPull : P = A.logic.sepConj (A.logic.ptsTo a .full oldBs) F)
    (hAddr : (envGet env addrVar).as64 = a)
    (hVal : envGet env valVar = v)
    (hLen : oldBs.length = w.bytes)
    (hCont : A.logic.Entails (A.logic.sepConj (A.logic.ptsTo a .full (Val.encodeLE w v)) F)
      (wpOps A .erased envCtx cfg ab onExit rest env k)) :
    A.logic.Entails P
      (wpOps A .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k) := by
  rw [hPull]; refine wpOps_store_full_erased hAddr hLen ?_; rwa [hVal]

/-- Pulled exact-width store into `L.ptsToUninit a w.bytes`. -/
theorem wpOps_store_uninit_exact_pulled_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → Prop_}
    {P F : Prop_} {a : BitVec 64} {v : Val}
    (hPull : P = A.logic.sepConj (A.logic.ptsToUninit a w.bytes) F)
    (hAddr : (envGet env addrVar).as64 = a)
    (hVal : envGet env valVar = v)
    (hCont : A.logic.Entails (A.logic.sepConj (A.logic.ptsTo a .full (Val.encodeLE w v)) F)
      (wpOps A .erased envCtx cfg ab onExit rest env k)) :
    A.logic.Entails P
      (wpOps A .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k) := by
  rw [hPull]
  refine ProofLib.V4.Tactics.wpOps_store_uninit_erased hAddr ?_
  rwa [hVal]

/-- Step `Term.switch` directly to the resolved target `(tgt, args)` in `.erased` mode. -/
theorem wpTerm_switch_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {blkId : BlockId} {jump : BlockId → List Val → Prop_}
    {post tailPost : List Val → Prop_} {scrutVar : VarId}
    {arms : List (BlockId × List VarId)} {defTgt : Option (BlockId × List VarId)}
    {env : List Val} {P : Prop_} {idx : Nat} {tgt : BlockId} {argVars : List VarId}
    {vals : List Val}
    (hScrut : (envGet env scrutVar).asNat = idx)
    (hTarget : (arms[idx]? <|> defTgt) = some (tgt, argVars))
    (hVals : envGetList env argVars = vals)
    (hJump : A.logic.Entails P (jump tgt vals)) :
    A.logic.Entails P
      (wpTerm A .erased envCtx blkId jump post tailPost (.switch scrutVar arms defTgt) env) := by
  dsimp only [wpTerm]
  rw [hScrut]
  cases hArm : arms[idx]? with
  | some p =>
      rcases p with ⟨b, vs⟩
      rw [hArm] at hTarget; dsimp only [HOrElse.hOrElse, OrElse.orElse, Option.orElse] at hTarget ⊢
      injection hTarget with hEq; injection hEq with hT hA; subst hT; subst hA
      rw [A.emitLeak_erased, A.logic.emp_sepConj, hVals]; exact hJump
  | none =>
      rw [hArm] at hTarget; dsimp only [HOrElse.hOrElse, OrElse.orElse, Option.orElse] at hTarget ⊢
      rw [hTarget]; dsimp only
      rw [A.emitLeak_erased, A.logic.emp_sepConj, hVals]; exact hJump

/-! ## 11. Lightweight Block Context (`MidBlockCtx`) -/

/-- Bundles the invariant `wpBlockTerm` parameters for a function so per-block helper lemmas
    write `pre ⊢ ctx.wpBlk blkId args` instead of repeating `progArch ... ext cfg fn ab post`. -/
structure MidBlockCtx {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel) where
  prog     : MidProg
  ext      : A.EnvCtx
  cfg      : A.CallCfg
  onExit   : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop
  fn       : V4Fn
  ab       : AllocaId → BitVec 64
  post     : List Val → Prop_
  tailPost : List Val → Prop_ := post

/-- Reducible `wpBlockTerm` shorthand over `MidBlockCtx` (unfolded automatically by `whnfR` in
    `prog_enter`, `prog_steps`, `prog_steps_block`, `prog_load`, `prog_store`, `prog_ext_call!`). -/
abbrev MidBlockCtx.wpBlk {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    (c : MidBlockCtx A lm) (blk : BlockId) (args : List Val) : Prop_ :=
  wpBlockTerm (progArch A lm c.prog c.ext c.cfg c.onExit) lm c.ext c.cfg c.fn c.ab
    c.post c.tailPost c.onExit blk args

/-- Reducible `wpFnTerm` shorthand over `MidBlockCtx`. -/
abbrev MidBlockCtx.wpFn {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    (c : MidBlockCtx A lm) (args : List Val) : Prop_ :=
  wpFnTerm (progArch A lm c.prog c.ext c.cfg c.onExit) lm c.ext c.cfg c.fn c.ab
    c.post c.tailPost c.onExit args

/-! ## 12. Depth-Indexed `wpProgCallN` Rules (Self-Recursive Functions With `frameSize > 0`) -/

/-- Enter an internal function `mf` in `wpProgCallN (d + 1)`, with nested calls at depth `d`. -/
theorem wpProgCallN_enter {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {d : Nat} {sym : SymId} {cc : CallConvId} {args : List Val} {k : List Val → Prop_}
    {mf : MidFn} {Pre : Prop_}
    (hLookup : P.fns sym = some mf) (hCc : mf.cc = cc)
    (hBody : ∀ ab : AllocaId → BitVec 64, mf.abPred ab →
      A.logic.Entails (A.logic.sepConj Pre (midAllocaRes A.logic mf.fn.allocas ab))
        (wpFnTerm (progArchN A lm P ext cfg onExit d) lm ext cfg mf.fn ab
          (fun rets => A.logic.bupd (A.logic.sepConj (midAllocaRes A.logic mf.fn.allocas ab) (k rets)))
          (fun rets => A.logic.bupd (A.logic.sepConj (midAllocaRes A.logic mf.fn.allocas ab) (k rets)))
          onExit args)) :
    A.logic.Entails Pre (wpProgCallN A lm P ext cfg onExit (d + 1) sym cc args k) := by
  letI : IpmLogic Prop_ := A.logic
  unfold wpProgCallN wpProgCallStep
  refine A.logic.entails_trans ?_ (uninitBupd_intro A.logic _)
  rw [hLookup]
  refine A.logic.pure_sepConj_intro_left hCc ?_
  refine A.logic.sepForallT_intro fun ab => A.logic.sepImp_intro ?_
  rw [A.logic.sepConj_comm]
  refine A.logic.pure_sepConj_elim_left fun hab => A.logic.sepImp_intro ?_
  exact hBody ab hab

/-- Enter a 0-alloca internal function in `wpProgCallN (d + 1)` without `midAllocaRes` or `|==>`. -/
theorem wpProgCallN_enter_noAllocas {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {d : Nat} {sym : SymId} {cc : CallConvId} {args : List Val} {k : List Val → Prop_}
    {mf : MidFn} {Pre : Prop_}
    (hLookup : P.fns sym = some mf) (hCc : mf.cc = cc) (hNoAlloca : mf.fn.allocas = [])
    (hBody : ∀ ab : AllocaId → BitVec 64, mf.abPred ab →
      A.logic.Entails Pre
        (wpFnTerm (progArchN A lm P ext cfg onExit d) lm ext cfg mf.fn ab k k onExit args)) :
    A.logic.Entails Pre (wpProgCallN A lm P ext cfg onExit (d + 1) sym cc args k) := by
  refine wpProgCallN_enter hLookup hCc fun ab hab => ?_
  rw [hNoAlloca, midAllocaRes_nil, A.logic.sepConj_emp]
  refine A.logic.entails_trans (hBody ab hab) ?_
  have hPost : ∀ rets, A.logic.Entails (k rets)
      (A.logic.bupd (A.logic.sepConj A.logic.emp (k rets))) := fun rets => by
    rw [A.logic.emp_sepConj]; exact A.logic.bupd_intro (k rets)
  exact wpFnTerm_mono (progArchN A lm P ext cfg onExit d) lm ext cfg mf.fn ab hPost hPost (fun _ _ h => h) args

/-- External call discharge for `wpProgCallN` at ANY depth `d` (including `d = 0`). -/
theorem wpProgCallN_ext {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {d : Nat} {sym : SymId} {cc : CallConvId} {args : List Val} {k : List Val → Prop_}
    {spec : V4CallSpec Prop_} {Pre F : Prop_}
    (hNone : P.fns sym = none) (hExt : A.hasCall ext sym cc spec)
    (hPre : A.logic.Entails Pre (A.logic.sepConj (spec.pre args) F))
    (hCont : ∀ rets : List Val, A.logic.Entails (A.logic.sepConj (spec.post args rets) F) (k rets)) :
    A.logic.Entails Pre (wpProgCallN A lm P ext cfg onExit d sym cc args k) := by
  letI : IpmLogic Prop_ := A.logic
  have hCore : A.logic.Entails Pre
      (A.logic.sepExistsT fun s : V4CallSpec Prop_ =>
        A.logic.sepConj (A.logic.pure (A.hasCall ext sym cc s))
          (A.logic.sepConj (s.pre args)
            (A.logic.sepForallT fun rets : List Val => A.logic.sepImp (s.post args rets) (k rets)))) := by
    refine A.logic.entails_trans hPre ?_
    refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ spec)
    refine A.logic.pure_sepConj_intro_left hExt ?_
    refine IpmLogic.sepConj_mono_right (spec.pre args) ?_
    refine A.logic.sepForallT_intro fun rets => A.logic.sepImp_intro ?_
    rw [A.logic.sepConj_comm]; exact hCont rets
  cases d with
  | zero =>
      unfold wpProgCallN
      refine A.logic.entails_trans ?_ (uninitBupd_intro A.logic _)
      rw [hNone]; exact hCore
  | succ d =>
      unfold wpProgCallN wpProgCallStep
      refine A.logic.entails_trans ?_ (uninitBupd_intro A.logic _)
      rw [hNone]; exact hCore

/-- Apply a proven `wpProgCallN ... d` lemma with framing. -/
theorem wpProgCallN_apply_lemma {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {d : Nat} {sym : SymId} {cc : CallConvId} {args : List Val}
    {Pre P_callee F : Prop_} {Q_callee k : List Val → Prop_}
    [hSys : HasSyscallFrame A lm]
    (hSpec : A.logic.Entails P_callee (wpProgCallN A lm P ext cfg onExit d sym cc args Q_callee))
    (hPre : A.logic.Entails Pre (A.logic.sepConj P_callee F))
    (hCont : ∀ rets : List Val, A.logic.Entails (A.logic.sepConj (Q_callee rets) F) (k rets)) :
    A.logic.Entails Pre (wpProgCallN A lm P ext cfg onExit d sym cc args k) := by
  letI : IpmLogic Prop_ := A.logic
  refine A.logic.entails_trans hPre ?_
  rw [A.logic.sepConj_comm]
  refine A.logic.entails_trans (IpmLogic.sepConj_mono_right F hSpec) ?_
  refine A.logic.entails_trans
    (wpProgCallN_frame_l A lm P ext cfg onExit (hSys.frame_l cfg onExit) d F sym cc args Q_callee) ?_
  refine wpProgCallN_mono_k A lm P ext cfg onExit d (fun rets => ?_) sym cc args
  rw [A.logic.sepConj_comm]; exact hCont rets

theorem wpProgOps_call_depth_lemma {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {d : Nat} {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → Prop_} {Pre P_callee F : Prop_}
    {Q_callee : List Val → Prop_} [HasSyscallFrame A lm]
    (hSpec : A.logic.Entails P_callee (wpProgCallN A lm P ext cfg onExit d sym cc (envGetList env argVars) Q_callee))
    (hPre : A.logic.Entails Pre (A.logic.sepConj P_callee F))
    (hCont : ∀ rets : List Val,
      A.logic.Entails (A.logic.sepConj (Q_callee rets) F)
        (wpOps (progArchN A lm P ext cfg onExit d) lm ext cfg ab onExit rest (rets.reverse ++ env) k)) :
    A.logic.Entails Pre
      (wpOps (progArchN A lm P ext cfg onExit d) lm ext cfg ab onExit (.call sym cc argVars :: rest) env k) :=
  wpOps_midCall (wpProgCallN_apply_lemma hSpec hPre hCont)

theorem wpProgOps_call_depth_lemma_bupd {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {d : Nat} {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → Prop_} {Pre P_callee F : Prop_}
    {Q_callee : List Val → Prop_} [HasSyscallFrame A lm]
    (hSpec : A.logic.Entails P_callee (wpProgCallN A lm P ext cfg onExit d sym cc (envGetList env argVars) Q_callee))
    (hPre : A.logic.Entails Pre (A.logic.bupd (A.logic.sepConj P_callee F)))
    (hCont : ∀ rets : List Val,
      A.logic.Entails (A.logic.sepConj (Q_callee rets) F)
        (wpOps (progArchN A lm P ext cfg onExit d) lm ext cfg ab onExit rest (rets.reverse ++ env) k)) :
    A.logic.Entails Pre
      (wpOps (progArchN A lm P ext cfg onExit d) lm ext cfg ab onExit (.call sym cc argVars :: rest) env k) :=
  wpOps_midCall (A.logic.entails_trans hPre
    (A.logic.entails_trans (A.logic.bupd_mono (wpProgCallN_apply_lemma hSpec (A.logic.entails_refl _) hCont))
      (wpProgCallN_bupd_elim A lm P ext cfg onExit d sym cc _ _)))

theorem wpProgTerm_tailCall_depth_lemma {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg} {blkId : BlockId}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {jump : BlockId → List Val → Prop_} {post tailPost : List Val → Prop_}
    {d : Nat} {sym : SymId} {cc : CallConvId} {argVars : List VarId} {env : List Val}
    {Pre P_callee F : Prop_} {Q_callee : List Val → Prop_} [HasSyscallFrame A lm]
    (hSpec : A.logic.Entails P_callee (wpProgCallN A lm P ext cfg onExit d sym cc (envGetList env argVars) Q_callee))
    (hPre : A.logic.Entails Pre (A.logic.sepConj P_callee F))
    (hCont : ∀ rets : List Val, A.logic.Entails (A.logic.sepConj (Q_callee rets) F) (tailPost rets)) :
    A.logic.Entails Pre
      (wpTerm (progArchN A lm P ext cfg onExit d) lm ext blkId jump post tailPost (.tailCall sym cc argVars) env) :=
  wpTerm_midTailCall (wpProgCallN_apply_lemma hSpec hPre hCont)

theorem wpProgTerm_tailCall_depth_lemma_bupd {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg} {blkId : BlockId}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {jump : BlockId → List Val → Prop_} {post tailPost : List Val → Prop_}
    {d : Nat} {sym : SymId} {cc : CallConvId} {argVars : List VarId} {env : List Val}
    {Pre P_callee F : Prop_} {Q_callee : List Val → Prop_} [HasSyscallFrame A lm]
    (hSpec : A.logic.Entails P_callee (wpProgCallN A lm P ext cfg onExit d sym cc (envGetList env argVars) Q_callee))
    (hPre : A.logic.Entails Pre (A.logic.bupd (A.logic.sepConj P_callee F)))
    (hCont : ∀ rets : List Val, A.logic.Entails (A.logic.sepConj (Q_callee rets) F) (tailPost rets)) :
    A.logic.Entails Pre
      (wpTerm (progArchN A lm P ext cfg onExit d) lm ext blkId jump post tailPost (.tailCall sym cc argVars) env) :=
  wpTerm_midTailCall (A.logic.entails_trans hPre
    (A.logic.entails_trans (A.logic.bupd_mono (wpProgCallN_apply_lemma hSpec (A.logic.entails_refl _) hCont))
      (wpProgCallN_bupd_elim A lm P ext cfg onExit d sym cc _ _)))

theorem wpProgOps_call_depth_ext {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {d : Nat} {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → Prop_} {spec : V4CallSpec Prop_} {Pre F : Prop_}
    (hNone : P.fns sym = none) (hExt : A.hasCall ext sym cc spec)
    (hPre : A.logic.Entails Pre (A.logic.sepConj (spec.pre (envGetList env argVars)) F))
    (hCont : ∀ rets : List Val,
      A.logic.Entails (A.logic.sepConj (spec.post (envGetList env argVars) rets) F)
        (wpOps (progArchN A lm P ext cfg onExit d) lm ext cfg ab onExit rest (rets.reverse ++ env) k)) :
    A.logic.Entails Pre
      (wpOps (progArchN A lm P ext cfg onExit d) lm ext cfg ab onExit (.call sym cc argVars :: rest) env k) :=
  wpOps_midCall (wpProgCallN_ext hNone hExt hPre hCont)

theorem wpProgOps_call_depth_ext_bupd {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {d : Nat} {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → Prop_} {spec : V4CallSpec Prop_} {Pre F : Prop_}
    (hNone : P.fns sym = none) (hExt : A.hasCall ext sym cc spec)
    (hPre : A.logic.Entails Pre (A.logic.bupd (A.logic.sepConj (spec.pre (envGetList env argVars)) F)))
    (hCont : ∀ rets : List Val,
      A.logic.Entails (A.logic.sepConj (spec.post (envGetList env argVars) rets) F)
        (wpOps (progArchN A lm P ext cfg onExit d) lm ext cfg ab onExit rest (rets.reverse ++ env) k)) :
    A.logic.Entails Pre
      (wpOps (progArchN A lm P ext cfg onExit d) lm ext cfg ab onExit (.call sym cc argVars :: rest) env k) :=
  wpOps_midCall (A.logic.entails_trans hPre
    (A.logic.entails_trans (A.logic.bupd_mono (wpProgCallN_ext hNone hExt (A.logic.entails_refl _) hCont))
      (wpProgCallN_bupd_elim A lm P ext cfg onExit d sym cc _ _)))

theorem wpProgTerm_tailCall_depth_ext {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg} {blkId : BlockId}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {jump : BlockId → List Val → Prop_} {post tailPost : List Val → Prop_}
    {d : Nat} {sym : SymId} {cc : CallConvId} {argVars : List VarId} {env : List Val}
    {spec : V4CallSpec Prop_} {Pre F : Prop_}
    (hNone : P.fns sym = none) (hExt : A.hasCall ext sym cc spec)
    (hPre : A.logic.Entails Pre (A.logic.sepConj (spec.pre (envGetList env argVars)) F))
    (hCont : ∀ rets : List Val, A.logic.Entails (A.logic.sepConj (spec.post (envGetList env argVars) rets) F) (tailPost rets)) :
    A.logic.Entails Pre
      (wpTerm (progArchN A lm P ext cfg onExit d) lm ext blkId jump post tailPost (.tailCall sym cc argVars) env) :=
  wpTerm_midTailCall (wpProgCallN_ext hNone hExt hPre hCont)

theorem wpProgTerm_tailCall_depth_ext_bupd {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg} {blkId : BlockId}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {jump : BlockId → List Val → Prop_} {post tailPost : List Val → Prop_}
    {d : Nat} {sym : SymId} {cc : CallConvId} {argVars : List VarId} {env : List Val}
    {spec : V4CallSpec Prop_} {Pre F : Prop_}
    (hNone : P.fns sym = none) (hExt : A.hasCall ext sym cc spec)
    (hPre : A.logic.Entails Pre (A.logic.bupd (A.logic.sepConj (spec.pre (envGetList env argVars)) F)))
    (hCont : ∀ rets : List Val, A.logic.Entails (A.logic.sepConj (spec.post (envGetList env argVars) rets) F) (tailPost rets)) :
    A.logic.Entails Pre
      (wpTerm (progArchN A lm P ext cfg onExit d) lm ext blkId jump post tailPost (.tailCall sym cc argVars) env) :=
  wpTerm_midTailCall (A.logic.entails_trans hPre
    (A.logic.entails_trans (A.logic.bupd_mono (wpProgCallN_ext hNone hExt (A.logic.entails_refl _) hCont))
      (wpProgCallN_bupd_elim A lm P ext cfg onExit d sym cc _ _)))

/-- Inductive self-recursion combinator for `wpProgCallN`: prove a depth-indexed specification
    `∀ d args, inv d args ⊢ wpProgCallN ... (d + 1) sym cc args (post d args)` from the base
    case (`d = 0`, where recursive calls are impossible) and step case (`d + 1`, with IH at `d + 1`). -/
theorem wpProgCallN_rec_gen {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {P : MidProg} {ext : A.EnvCtx} {cfg : A.CallCfg}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {sym : SymId} {cc : CallConvId}
    (inv : Nat → List Val → Prop_) (post : Nat → List Val → List Val → Prop_)
    (hStep : ∀ (d : Nat) (args : List Val),
      (∀ d' args', d' < d →
        A.logic.Entails (inv d' args')
          (wpProgCallN A lm P ext cfg onExit d sym cc args' (post d' args'))) →
      A.logic.Entails (inv d args)
        (wpProgCallN A lm P ext cfg onExit (d + 1) sym cc args (post d args))) :
    ∀ (d : Nat) (args : List Val),
      A.logic.Entails (inv d args)
        (wpProgCallN A lm P ext cfg onExit (d + 1) sym cc args (post d args)) := by
  intro d
  exact Nat.strongRecOn d fun k ih args =>
    hStep k args fun d' args' hLt =>
      A.logic.entails_trans (ih d' hLt args')
        (wpProgCallN_mono_depth A lm P ext cfg onExit (Nat.succ_le_of_lt hLt) sym cc args' (post d' args'))

end ProofLib.Core.V5
