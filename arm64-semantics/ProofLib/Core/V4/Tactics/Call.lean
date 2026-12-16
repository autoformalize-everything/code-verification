/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public meta import ProofLib.Core.V4.Tactics.Frame
public import ProofLib.Core.V4.Core.IR
public import ProofLib.Core.V4.Core.CallConv
public import ProofLib.Core.V4.WP.Refinement
public import ProofLib.Core.V4.Shallow.Origins
public import ProofLib.Core.V4.Shallow.CallSite

/-!
# Single-Pass Call Tactics & Soundness Rules (`ProofLib.Core.V4.Tactics.Call`)

- **Layer / Role**: Architecture-neutral V4 tactic library (`ProofLib:Proof`, zero `Arm64`/`X86`
  imports, zero extra axioms).
- **Purpose**: Exports single-pass call soundness rules (`wpOp_call_rule`, `wpOps_call_rule`,
  `wpOp_callInd_rule`, `wpOps_callInd_rule`, zero-leakage `.erased` specializations, and
  `wpOps_pure_nonDiv_step`) together with the deterministic single-pass `v4_call_with` tactic.
- **Performance Discipline**: `v4_call_with` dispatches in O(1) on the outer goal head with zero
  speculative rollback loops and continuation-scoped argument evaluation that never unfolds or
  descends into nested `wpOps` / `wpTerm` / `wpBlockFuel` continuations.
-/

set_option autoImplicit false

namespace ProofLib.V4.Tactics

open ProofLib.V4
open ProofLib.V4.Shallow
open AtomSep.IPM

public section

/-! ## 1. Continuation-Scoped Argument Evaluation & Call-Frame Helpers -/

theorem envGet_zero (v : Val) (env : List Val) : envGet (v :: env) 0 = v := rfl
theorem envGet_succ (v : Val) (env : List Val) (n : Nat) : envGet (v :: env) (n + 1) = envGet env n := rfl
theorem envGet_append_nil (env : List Val) (n : Nat) : envGet ([] ++ env) n = envGet env n := rfl
theorem envGet_append_cons_zero (v : Val) (xs env : List Val) : envGet ((v :: xs) ++ env) 0 = v := rfl
theorem envGet_append_cons_succ (v : Val) (xs env : List Val) (n : Nat) :
    envGet ((v :: xs) ++ env) (n + 1) = envGet (xs ++ env) n := rfl
theorem envGetList_nil (env : List Val) : envGetList env [] = [] := rfl
theorem envGetList_cons (env : List Val) (v : VarId) (vs : List VarId) :
    envGetList env (v :: vs) = envGet env v :: envGetList env vs := rfl
theorem val_as64_int64 (x : BitVec 64) : Val.as64 (.int .w64 x) = x := rfl

/-- Literal-mask corollary of `interp_call_write_frame_of_instOk` when the goal writes `[true, false]`. -/
theorem interp_call_write_frame_of_instOk_lit {Prop_ : Type} [L : IpmLogic Prop_] {DivW : Type}
    {st : MemState} {S : CallSummary DivW} {addrMut addrRo : BitVec 64} {nMut nRo : Nat}
    {sMut sRo : Slice} {oRo : Origin}
    (hparams : S.params = [true, false]) (hinst : InstOk st S [sMut, sRo])
    (hresMut : Resolves st.origins addrMut nMut sMut) (hoRo : st.origins[sRo.origin]? = some (some oRo))
    (hresRo : Resolves st.origins addrRo nRo sRo) (hws : st.WellSized) :
    L.Entails (interp (L := L) st)
      (L.sepConj (L.ptsTo addrMut .full (st.readSlice sMut))
        (L.sepConj (L.ptsTo addrRo oRo.kind.dq (st.readSlice sRo))
          (L.sepForallT fun newBs : Bytes => L.sepImp (L.pure (newBs.length = nMut))
            (L.sepImp (L.ptsTo addrMut .full newBs)
              (L.sepImp (L.ptsTo addrRo oRo.kind.dq (st.readSlice sRo))
                (interp (L := L) (st.applyCall [true, false] [sMut, sRo] [newBs, []] [] []))))))) := by
  simpa only [hparams] using interp_call_write_frame_of_instOk (L := L) hparams hinst hresMut hoRo hresRo hws

/-- Literal-mask corollary of `interp_call_write_frame_ro_mut_of_instOk` when the goal writes `[false, true]`. -/
theorem interp_call_write_frame_ro_mut_of_instOk_lit {Prop_ : Type} [L : IpmLogic Prop_] {DivW : Type}
    {st : MemState} {S : CallSummary DivW} {addrRo addrMut : BitVec 64} {nRo nMut : Nat}
    {sRo sMut : Slice} {oRo : Origin}
    (hparams : S.params = [false, true]) (hinst : InstOk st S [sRo, sMut])
    (hoRo : st.origins[sRo.origin]? = some (some oRo)) (hresRo : Resolves st.origins addrRo nRo sRo)
    (hresMut : Resolves st.origins addrMut nMut sMut) (hws : st.WellSized) :
    L.Entails (interp (L := L) st)
      (L.sepConj (L.ptsTo addrRo oRo.kind.dq (st.readSlice sRo))
        (L.sepConj (L.ptsTo addrMut .full (st.readSlice sMut))
          (L.sepForallT fun newBs : Bytes => L.sepImp (L.pure (newBs.length = nMut))
            (L.sepImp (L.ptsTo addrRo oRo.kind.dq (st.readSlice sRo))
              (L.sepImp (L.ptsTo addrMut .full newBs)
                (interp (L := L) (st.applyCall [false, true] [sRo, sMut] [[], newBs] [] []))))))) := by
  simpa only [hparams] using interp_call_write_frame_ro_mut_of_instOk (L := L) hparams hinst hoRo hresRo hresMut hws

/-! ## 2. Single-Pass WP Call Soundness Lemmas -/

section WpCallRules

variable {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel) (envCtx : A.EnvCtx) (cfg : A.CallCfg)
  (ab : AllocaId → BitVec 64) (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)

/-- Single-pass direct call rule for `wpOp` over any `V4Arch` and `LeakModel`. -/
theorem wpOp_call_rule {sym : SymId} {cc : CallConvId} {argVars : List VarId} {env : List Val}
    {k : List Val → Prop_} {P F : Prop_} {spec : V4CallSpec Prop_}
    (hCall : A.hasCall envCtx sym cc spec)
    (hPre : A.logic.Entails P (A.logic.sepConj (spec.pre (envGetList env argVars)) F))
    (hCont : ∀ rets : List Val,
      A.logic.Entails (A.logic.sepConj (spec.post (envGetList env argVars) rets) F) (k (rets.reverse ++ env))) :
    A.logic.Entails P (wpOp A lm envCtx cfg ab onExit (.call sym cc argVars) env k) := by
  let L := A.logic; let argVals := envGetList env argVars
  have hStep := L.sepConj_mono (L.entails_refl (spec.pre argVals))
    (L.sepForallT_intro fun retVals => L.sepImp_intro (by rw [L.sepConj_comm]; exact hCont retVals))
  exact L.entails_trans hPre (L.entails_trans (L.pure_sepConj_intro_left hCall hStep)
    (L.sepExistsT_intro (fun s : V4CallSpec Prop_ =>
      L.sepConj (L.pure (A.hasCall envCtx sym cc s)) (L.sepConj (s.pre argVals)
        (L.sepForallT fun retVals : List Val =>
          L.sepImp (s.post argVals retVals) (k (retVals.reverse ++ env))))) spec))

/-- Single-pass cons-list direct call rule for `wpOps` without unfolding `rest`. -/
theorem wpOps_call_rule {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → Prop_} {P F : Prop_} {spec : V4CallSpec Prop_}
    (hCall : A.hasCall envCtx sym cc spec)
    (hPre : A.logic.Entails P (A.logic.sepConj (spec.pre (envGetList env argVars)) F))
    (hCont : ∀ rets : List Val,
      A.logic.Entails (A.logic.sepConj (spec.post (envGetList env argVars) rets) F)
        (wpOps A lm envCtx cfg ab onExit rest (rets.reverse ++ env) k)) :
    A.logic.Entails P (wpOps A lm envCtx cfg ab onExit (.call sym cc argVars :: rest) env k) :=
  wpOp_call_rule A lm envCtx cfg ab onExit hCall hPre hCont

/-- Single-pass indirect call rule for `wpOp` handling `A.emitLeak lm (.indTarget target)`. -/
theorem wpOp_callInd_rule {target : VarId} {cc : CallConvId} {argVars : List VarId} {env : List Val}
    {k : List Val → Prop_} {P F : Prop_} {spec : V4CallSpec Prop_}
    (hCall : A.hasCallInd envCtx ((envGet env target).as64) cc spec)
    (hPre : A.logic.Entails P (A.logic.sepConj (A.emitLeak lm (.indTarget ((envGet env target).as64)))
      (A.logic.sepConj (spec.pre (envGetList env argVars)) F)))
    (hCont : ∀ rets : List Val,
      A.logic.Entails (A.logic.sepConj (spec.post (envGetList env argVars) rets) F) (k (rets.reverse ++ env))) :
    A.logic.Entails P (wpOp A lm envCtx cfg ab onExit (.callInd target cc argVars) env k) := by
  let L := A.logic; let tgt := (envGet env target).as64; let argVals := envGetList env argVars
  have hInner := L.entails_trans
    (L.pure_sepConj_intro_left hCall (L.sepConj_mono (L.entails_refl (spec.pre argVals))
      (L.sepForallT_intro fun retVals => L.sepImp_intro (by rw [L.sepConj_comm]; exact hCont retVals))))
    (L.sepExistsT_intro (fun s : V4CallSpec Prop_ =>
      L.sepConj (L.pure (A.hasCallInd envCtx tgt cc s)) (L.sepConj (s.pre argVals)
        (L.sepForallT fun retVals : List Val =>
          L.sepImp (s.post argVals retVals) (k (retVals.reverse ++ env))))) spec)
  exact L.entails_trans hPre (L.sepConj_mono (L.entails_refl _) hInner)

/-- Single-pass cons-list indirect call rule for `wpOps` without unfolding `rest`. -/
theorem wpOps_callInd_rule {target : VarId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → Prop_} {P F : Prop_} {spec : V4CallSpec Prop_}
    (hCall : A.hasCallInd envCtx ((envGet env target).as64) cc spec)
    (hPre : A.logic.Entails P (A.logic.sepConj (A.emitLeak lm (.indTarget ((envGet env target).as64)))
      (A.logic.sepConj (spec.pre (envGetList env argVars)) F)))
    (hCont : ∀ rets : List Val,
      A.logic.Entails (A.logic.sepConj (spec.post (envGetList env argVars) rets) F)
        (wpOps A lm envCtx cfg ab onExit rest (rets.reverse ++ env) k)) :
    A.logic.Entails P (wpOps A lm envCtx cfg ab onExit (.callInd target cc argVars :: rest) env k) :=
  wpOp_callInd_rule A lm envCtx cfg ab onExit hCall hPre hCont

theorem wpOp_call_rule_args {sym : SymId} {cc : CallConvId} {argVars : List VarId} {env argVals : List Val}
    {k : List Val → Prop_} {P F : Prop_} {spec : V4CallSpec Prop_}
    (hArgs : envGetList env argVars = argVals) (hCall : A.hasCall envCtx sym cc spec)
    (hPre : A.logic.Entails P (A.logic.sepConj (spec.pre argVals) F))
    (hCont : ∀ rets : List Val, A.logic.Entails (A.logic.sepConj (spec.post argVals rets) F) (k (rets.reverse ++ env))) :
    A.logic.Entails P (wpOp A lm envCtx cfg ab onExit (.call sym cc argVars) env k) := by
  subst hArgs; exact wpOp_call_rule A lm envCtx cfg ab onExit hCall hPre hCont

theorem wpOps_call_rule_args {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env argVals : List Val} {k : List Val → Prop_} {P F : Prop_} {spec : V4CallSpec Prop_}
    (hArgs : envGetList env argVars = argVals) (hCall : A.hasCall envCtx sym cc spec)
    (hPre : A.logic.Entails P (A.logic.sepConj (spec.pre argVals) F))
    (hCont : ∀ rets : List Val, A.logic.Entails (A.logic.sepConj (spec.post argVals rets) F)
      (wpOps A lm envCtx cfg ab onExit rest (rets.reverse ++ env) k)) :
    A.logic.Entails P (wpOps A lm envCtx cfg ab onExit (.call sym cc argVars :: rest) env k) :=
  wpOp_call_rule_args A lm envCtx cfg ab onExit hArgs hCall hPre hCont

theorem wpOp_callInd_rule_args {target : VarId} {cc : CallConvId} {argVars : List VarId} {env : List Val}
    {tgt : BitVec 64} {argVals : List Val} {k : List Val → Prop_} {P F : Prop_} {spec : V4CallSpec Prop_}
    (hTgt : (envGet env target).as64 = tgt) (hArgs : envGetList env argVars = argVals)
    (hCall : A.hasCallInd envCtx tgt cc spec)
    (hPre : A.logic.Entails P (A.logic.sepConj (A.emitLeak lm (.indTarget tgt)) (A.logic.sepConj (spec.pre argVals) F)))
    (hCont : ∀ rets : List Val, A.logic.Entails (A.logic.sepConj (spec.post argVals rets) F) (k (rets.reverse ++ env))) :
    A.logic.Entails P (wpOp A lm envCtx cfg ab onExit (.callInd target cc argVars) env k) := by
  subst hTgt; subst hArgs; exact wpOp_callInd_rule A lm envCtx cfg ab onExit hCall hPre hCont

theorem wpOps_callInd_rule_args {target : VarId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {tgt : BitVec 64} {argVals : List Val} {k : List Val → Prop_} {P F : Prop_} {spec : V4CallSpec Prop_}
    (hTgt : (envGet env target).as64 = tgt) (hArgs : envGetList env argVars = argVals)
    (hCall : A.hasCallInd envCtx tgt cc spec)
    (hPre : A.logic.Entails P (A.logic.sepConj (A.emitLeak lm (.indTarget tgt)) (A.logic.sepConj (spec.pre argVals) F)))
    (hCont : ∀ rets : List Val, A.logic.Entails (A.logic.sepConj (spec.post argVals rets) F)
      (wpOps A lm envCtx cfg ab onExit rest (rets.reverse ++ env) k)) :
    A.logic.Entails P (wpOps A lm envCtx cfg ab onExit (.callInd target cc argVars :: rest) env k) :=
  wpOp_callInd_rule_args A lm envCtx cfg ab onExit hTgt hArgs hCall hPre hCont

/-- Single-pass non-division pure operation step for `wpOps` without unfolding `rest`. -/
theorem wpOps_pure_nonDiv_step {pop : CorePureOp} {args : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → Prop_} {P : Prop_} (hNonDiv : pop.isDiv = false)
    (hCont : A.logic.Entails P (wpOps A lm envCtx cfg ab onExit rest
      (evalCorePureOp (A.symAddr envCtx) ab (A.tlsBase cfg) pop (envGetList env args) :: env) k)) :
    A.logic.Entails P (wpOps A lm envCtx cfg ab onExit (.pure pop args :: rest) env k) := by
  change A.logic.Entails P (wpOp A lm envCtx cfg ab onExit (.pure pop args) env
    (fun env' => wpOps A lm envCtx cfg ab onExit rest env' k))
  rw [wpOp_pure_nonDiv_eq A lm envCtx cfg ab onExit pop args env _ hNonDiv]; exact hCont

end WpCallRules

section WpCallErasedRules

variable {Prop_ : Type} (A : V4Arch Prop_) (envCtx : A.EnvCtx) (cfg : A.CallCfg)
  (ab : AllocaId → BitVec 64) (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)

/-- Zero-leakage (`.erased`) specialization of `wpOps_call_rule`. -/
theorem wpOps_call_erased_rule {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → Prop_} {P F : Prop_} {spec : V4CallSpec Prop_}
    (hCall : A.hasCall envCtx sym cc spec)
    (hPre : A.logic.Entails P (A.logic.sepConj (spec.pre (envGetList env argVars)) F))
    (hCont : ∀ rets : List Val, A.logic.Entails (A.logic.sepConj (spec.post (envGetList env argVars) rets) F)
      (wpOps A .erased envCtx cfg ab onExit rest (rets.reverse ++ env) k)) :
    A.logic.Entails P (wpOps A .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k) :=
  wpOps_call_rule A .erased envCtx cfg ab onExit hCall hPre hCont

/-- Zero-leakage (`.erased`) indirect call rule for `wpOp`, eliminating `emitLeak .erased`. -/
theorem wpOp_callInd_erased_rule {target : VarId} {cc : CallConvId} {argVars : List VarId} {env : List Val}
    {k : List Val → Prop_} {P F : Prop_} {spec : V4CallSpec Prop_}
    (hCall : A.hasCallInd envCtx ((envGet env target).as64) cc spec)
    (hPre : A.logic.Entails P (A.logic.sepConj (spec.pre (envGetList env argVars)) F))
    (hCont : ∀ rets : List Val, A.logic.Entails (A.logic.sepConj (spec.post (envGetList env argVars) rets) F)
      (k (rets.reverse ++ env))) :
    A.logic.Entails P (wpOp A .erased envCtx cfg ab onExit (.callInd target cc argVars) env k) :=
  wpOp_callInd_rule A .erased envCtx cfg ab onExit hCall
    (by rw [A.emitLeak_erased, A.logic.emp_sepConj]; exact hPre) hCont

/-- Zero-leakage (`.erased`) cons-list indirect call rule for `wpOps`, eliminating `emitLeak .erased`. -/
theorem wpOps_callInd_erased_rule {target : VarId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → Prop_} {P F : Prop_} {spec : V4CallSpec Prop_}
    (hCall : A.hasCallInd envCtx ((envGet env target).as64) cc spec)
    (hPre : A.logic.Entails P (A.logic.sepConj (spec.pre (envGetList env argVars)) F))
    (hCont : ∀ rets : List Val, A.logic.Entails (A.logic.sepConj (spec.post (envGetList env argVars) rets) F)
      (wpOps A .erased envCtx cfg ab onExit rest (rets.reverse ++ env) k)) :
    A.logic.Entails P (wpOps A .erased envCtx cfg ab onExit (.callInd target cc argVars :: rest) env k) :=
  wpOp_callInd_erased_rule A envCtx cfg ab onExit hCall hPre hCont

theorem wpOp_callInd_erased_rule_args {target : VarId} {cc : CallConvId} {argVars : List VarId} {env : List Val}
    {tgt : BitVec 64} {argVals : List Val} {k : List Val → Prop_} {P F : Prop_} {spec : V4CallSpec Prop_}
    (hTgt : (envGet env target).as64 = tgt) (hArgs : envGetList env argVars = argVals)
    (hCall : A.hasCallInd envCtx tgt cc spec) (hPre : A.logic.Entails P (A.logic.sepConj (spec.pre argVals) F))
    (hCont : ∀ rets : List Val, A.logic.Entails (A.logic.sepConj (spec.post argVals rets) F) (k (rets.reverse ++ env))) :
    A.logic.Entails P (wpOp A .erased envCtx cfg ab onExit (.callInd target cc argVars) env k) := by
  subst hTgt; subst hArgs; exact wpOp_callInd_erased_rule A envCtx cfg ab onExit hCall hPre hCont

theorem wpOps_callInd_erased_rule_args {target : VarId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {tgt : BitVec 64} {argVals : List Val} {k : List Val → Prop_} {P F : Prop_} {spec : V4CallSpec Prop_}
    (hTgt : (envGet env target).as64 = tgt) (hArgs : envGetList env argVars = argVals)
    (hCall : A.hasCallInd envCtx tgt cc spec) (hPre : A.logic.Entails P (A.logic.sepConj (spec.pre argVals) F))
    (hCont : ∀ rets : List Val, A.logic.Entails (A.logic.sepConj (spec.post argVals rets) F)
      (wpOps A .erased envCtx cfg ab onExit rest (rets.reverse ++ env) k)) :
    A.logic.Entails P (wpOps A .erased envCtx cfg ab onExit (.callInd target cc argVars :: rest) env k) :=
  wpOp_callInd_erased_rule_args A envCtx cfg ab onExit hTgt hArgs hCall hPre hCont

/-- Zero-leakage (`.erased`) single-pass pure operation step for `wpOps` without unfolding `rest`. -/
theorem wpOps_pure_erased_step {pop : CorePureOp} {args : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → Prop_} {P : Prop_}
    (hCont : A.logic.Entails P (wpOps A .erased envCtx cfg ab onExit rest
      (evalCorePureOp (A.symAddr envCtx) ab (A.tlsBase cfg) pop (envGetList env args) :: env) k)) :
    A.logic.Entails P (wpOps A .erased envCtx cfg ab onExit (.pure pop args :: rest) env k) := by
  change A.logic.Entails P (wpOp A .erased envCtx cfg ab onExit (.pure pop args) env
    (fun env' => wpOps A .erased envCtx cfg ab onExit rest env' k))
  rw [wpOp_pure_erased_eq A envCtx cfg ab onExit pop args env _]; exact hCont

end WpCallErasedRules

/-! ## 3. Single-Pass `v4_call_with` Tactic Syntax -/

/-- Single-pass call tactic dispatching in O(1) on the outer goal head:
    - `v4_call_with`: discharges shallow `InstOk`, `MemState.WellSized (st.applyCall ...)`, and
      `interp` call-framing goals.
    - `v4_call_with <specTerm>`: applies `hasCall` / `hasCallInd` on `wpOps` / `wpOp` call goals,
      or applies an `InstOk` / `CallSummary` witness on shallow `interp` call-framing goals.
    - `v4_call_with <specTerm> with <frameTerm>`: applies `hasCall` / `hasCallInd` with explicit
      frame `F`, producing cleanly named `case pre` and `case cont` subgoals in one pass. -/
syntax (name := v4CallWithTac)
  "v4_call_with" (ppSpace colGt term (ppSpace "with" ppSpace term)?)? : tactic

end

/-! ## 4. Single-Pass `v4_call_with` Elaborator -/

public meta section

open Lean Meta Elab Tactic

/-- Metadata-safe application matcher: strips `Expr.mdata` along the spine and checks head/arity. -/
private def matchApp? (e : Expr) (fn : Name) (arity : Nat) : Option (Array Expr) :=
  let rec go (cur : Expr) (acc : List Expr) : Expr × List Expr :=
    match cur with
    | .mdata _ b => go b acc
    | .app f a => go f (a :: acc)
    | _ => (cur, acc)
  let (head, args) := go e []
  if head.isConstOf fn && args.length == arity then some args.toArray else none

private partial def evalNatLit? (e : Expr) (fuel : Nat := 32) : MetaM (Option Nat) := do
  if fuel == 0 then return none
  let e := (← whnfR e).consumeMData
  if let some n := e.rawNatLit? then return some n
  if e.isConstOf ``Nat.zero then return some 0
  if let some a := matchApp? e ``Nat.succ 1 then return (← evalNatLit? a[0]! (fuel - 1)).map (· + 1)
  if let some a := matchApp? e ``OfNat.ofNat 3 then return ← evalNatLit? a[1]! (fuel - 1)
  return none

/-- Evaluate `envGet env idx` constructively without unfolding any `Val` elements or continuations. -/
private partial def evalEnvGetProof (envExpr idxExpr : Expr) (fuel : Nat := 64) :
    MetaM (Expr × Expr) := do
  let raw := mkApp2 (mkConst ``envGet) envExpr idxExpr
  let reflPf := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkConst ``Val) raw
  let some idx ← evalNatLit? idxExpr | return (raw, reflPf)
  let rec go (e : Expr) (i f : Nat) : MetaM (Option (Expr × Expr)) := do
    if f == 0 then return none
    let e ← whnfR e
    if let some a := matchApp? e ``List.cons 3 then
      if i == 0 then return some (a[1]!, mkApp2 (mkConst ``envGet_zero) a[1]! a[2]!)
      let some (res, pf) ← go a[2]! (i - 1) (f - 1) | return none
      return some (res, ← mkAppM ``Eq.trans #[mkApp3 (mkConst ``envGet_succ) a[1]! a[2]! (mkNatLit (i - 1)), pf])
    if let some a := matchApp? e ``HAppend.hAppend 6 then
      let (lhs, rhs) := (← whnfR a[4]!, a[5]!)
      if (matchApp? lhs ``List.nil 1).isSome then
        let step := mkApp2 (mkConst ``envGet_append_nil) rhs (mkNatLit i)
        match ← go rhs i (f - 1) with
        | some (res, pf) => return some (res, ← mkAppM ``Eq.trans #[step, pf])
        | none => return some (mkApp2 (mkConst ``envGet) rhs (mkNatLit i), step)
      if let some la := matchApp? lhs ``List.cons 3 then
        if i == 0 then return some (la[1]!, mkApp3 (mkConst ``envGet_append_cons_zero) la[1]! la[2]! rhs)
        let nextEnv ← mkAppM ``HAppend.hAppend #[la[2]!, rhs]
        let step := mkApp4 (mkConst ``envGet_append_cons_succ) la[1]! la[2]! rhs (mkNatLit (i - 1))
        match ← go nextEnv (i - 1) (f - 1) with
        | some (res, pf) => return some (res, ← mkAppM ``Eq.trans #[step, pf])
        | none => return some (mkApp2 (mkConst ``envGet) nextEnv (mkNatLit (i - 1)), step)
    return none
  return (← go envExpr idx fuel).getD (raw, reflPf)

/-- Evaluate `envGetList env argVars` constructively without touching any continuation `rest`/`k`. -/
private partial def evalEnvGetListProof (envExpr argVarsExpr : Expr) (fuel : Nat := 64) :
    MetaM (Expr × Expr) := do
  let raw := mkApp2 (mkConst ``envGetList) envExpr argVarsExpr
  let reflPf := mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero])
    (mkApp (mkConst ``List [Level.zero]) (mkConst ``Val)) raw
  if fuel == 0 then return (raw, reflPf)
  let vs ← whnfR argVarsExpr
  if (matchApp? vs ``List.nil 1).isSome then
    return (mkApp (mkConst ``List.nil [Level.zero]) (mkConst ``Val), mkApp (mkConst ``envGetList_nil) envExpr)
  if let some a := matchApp? vs ``List.cons 3 then
    let (vVal, vPf) ← evalEnvGetProof envExpr a[1]!
    let (restVals, restPf) ← evalEnvGetListProof envExpr a[2]! (fuel - 1)
    let consFn := mkApp (mkConst ``List.cons [Level.zero]) (mkConst ``Val)
    let cong ← mkAppM ``congr #[← mkAppM ``congrArg #[consFn, vPf], restPf]
    return (mkApp2 consFn vVal restVals,
            ← mkAppM ``Eq.trans #[mkApp3 (mkConst ``envGetList_cons) envExpr a[1]! a[2]!, cong])
  return (raw, reflPf)

private def evalTargetAs64Proof (envExpr targetExpr : Expr) : MetaM (Expr × Expr) := do
  let (valExpr, valPf) ← evalEnvGetProof envExpr targetExpr
  let as64Cong ← mkAppM ``congrArg #[mkConst ``Val.as64, valPf]
  if let some a := matchApp? (← whnfR valExpr) ``Val.int 2 then
    if (← whnfR a[0]!).consumeMData.isConstOf ``W.w64 then
      return (a[1]!, ← mkAppM ``Eq.trans #[as64Cong, mkApp (mkConst ``val_as64_int64) a[1]!])
  return (mkApp (mkConst ``Val.as64) valExpr, as64Cong)

private partial def extractList? {α : Type} (elem : Expr → MetaM (Option α)) (e : Expr)
    (fuel : Nat := 32) : MetaM (Option (List α)) := do
  if fuel == 0 then return none
  let e ← whnf e
  if (matchApp? e ``List.nil 1).isSome then return some []
  if let some a := matchApp? e ``List.cons 3 then
    let some hd ← elem (← whnf a[1]!) | return none
    return (← extractList? elem a[2]! (fuel - 1)).map (hd :: ·)
  return none

private def extractBool? (e : Expr) : MetaM (Option Bool) :=
  let e := e.consumeMData
  pure (if e.isConstOf ``Bool.true then some true else if e.isConstOf ``Bool.false then some false else none)

private def extractWithLCtx {α : Type} (extract : Expr → MetaM (Option α)) (e : Expr) :
    MetaM (Option (α × Option FVarId)) := do
  if let some v ← extract e then return some (v, none)
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    if let some a := matchApp? (← whnfR ldecl.type) ``Eq 3 then
      if ← withTransparency .reducible (isDefEq a[1]! e) then
        if let some v ← extract a[2]! then return some (v, some ldecl.fvarId)
  return none

private def tryRunTacticClose (g : MVarId) (tac : TSyntax `tactic) : TacticM Bool := do
  let saved ← saveState
  try
    if (← evalTacticAt tac g).isEmpty then return true
    restoreState saved; return false
  catch _ => restoreState saved; return false

private def tryCloseNeGoal (g : MVarId) : TacticM Bool := do
  if ← g.assumptionCore then return true
  if ← tryRunTacticClose g (← `(tactic| omega)) then return true
  tryRunTacticClose g (← `(tactic| decide))

/-- Deterministic, zero-backtracking closer for trivial side-condition subgoals. -/
private def tryCloseTrivial (g : MVarId) (rwFVars : Array FVarId := #[]) : TacticM Bool := do
  if ← g.assumptionCore then return true
  let ty ← g.withContext do whnfR (← g.getType)
  if (matchApp? ty ``Eq 3).isSome then
    let saved ← saveState
    try g.refl; return true catch _ => restoreState saved
    if !rwFVars.isEmpty then
      let rwTerms : Array (TSyntax `term) ← g.withContext do
        rwFVars.mapM fun fid => return (mkIdent (← fid.getUserName) : TSyntax `term)
      if ← tryRunTacticClose g (← `(tactic| (simp only [$[$rwTerms:term],*]; rfl))) then return true
  if let some a := matchApp? ty ``Slice.disjoint 2 then
    let symmTy := mkApp2 (mkConst ``Slice.disjoint) a[1]! a[0]!
    for ldecl in ← g.withContext getLCtx do
      if ldecl.isImplementationDetail then continue
      if ← g.withContext (withTransparency .reducible (isDefEq ldecl.type symmTy)) then
        g.assign (← g.withContext (mkAppM ``Slice.disjoint_symm #[ldecl.toExpr])); return true
    let saved ← saveState
    try
      if let [gNe] ← g.apply (mkConst ``Slice.disjoint_of_origin_ne) then
        if ← tryCloseNeGoal gNe then return true
      restoreState saved
    catch _ => restoreState saved
    let saved2 ← saveState
    try
      if let [gB] ← g.apply (mkConst ``Slice.disjoint_of_disjointB) then
        try gB.refl; return true
        catch _ => if ← tryRunTacticClose gB (← `(tactic| decide)) then return true
      restoreState saved2
    catch _ => restoreState saved2
    return false
  if (matchApp? ty ``Or 2).isSome then
    let saved ← saveState
    try
      if let [gL] ← g.apply (mkConst ``Or.inl) then
        if ← tryCloseNeGoal gL then return true
      restoreState saved
    catch _ => restoreState saved
  if ty.isForall && ty.bindingBody!.isForall then
    if let some a := matchApp? ty.bindingBody!.bindingDomain! ``Membership.mem 5 then
      if (matchApp? (← g.withContext (whnfR a[3]!)) ``List.nil 1).isSome then
        let saved ← saveState
        try
          let (_, g1) ← g.intro1; let (hMem, g2) ← g1.intro1
          if (← g2.cases hMem).isEmpty then return true
        catch _ => restoreState saved
  let fn := ty.consumeMData.getAppFn
  let isArith := fn.isConstOf ``Eq || fn.isConstOf ``Ne || fn.isConstOf ``Not ||
    fn.isConstOf ``LE.le || fn.isConstOf ``LT.lt || fn.isConstOf ``GE.ge || fn.isConstOf ``GT.gt
  if isArith then
    if ← tryRunTacticClose g (← `(tactic| omega)) then return true
  if !ty.hasFVar && (isArith || fn.isConstOf ``And || fn.isConstOf ``Or || fn.isConstOf ``List.Nodup) then
    if ← tryRunTacticClose g (← `(tactic| decide)) then return true
  return false

private def dischargeSubgoals (goals : List MVarId) (rwFVars : Array FVarId := #[]) :
    TacticM (List MVarId) := do
  for g in goals do
    if ← g.isAssigned then continue
    if ← g.withContext (isProp (← g.getType)) then
      let _ ← tryCloseTrivial g rwFVars
  goals.filterM fun g => return !(← g.isAssigned)

private def matchIpmSepConj? (propTy logicExpr e : Expr) : MetaM (Option (Expr × Expr)) := do
  let eW ← whnfR e
  if let some a := matchApp? eW ``IpmLogic.sepConj 4 then
    return some (a[2]!, a[3]!)
  if eW.getAppNumArgs == 2 then
    let args := eW.getAppArgs
    let sepApp := mkApp4 (mkConst ``IpmLogic.sepConj) propTy logicExpr args[0]! args[1]!
    if ← withTransparency .default (isDefEq eW sepApp) then
      return some (args[0]!, args[1]!)
  return none

private def matchIpmEntails? (target : Expr) : MetaM (Option (Expr × Expr × Expr × Expr × Bool)) := do
  if let some a := matchApp? target ``IpmLogic.Entails 4 then
    return some (a[0]!, a[1]!, a[2]!, a[3]!, false)
  if target.getAppNumArgs == 2 then
    let args := target.getAppArgs
    let (lhs, rhs) := (args[0]!, args[1]!)
    let propTy ← inferType lhs
    if !(← isDefEq propTy (← inferType rhs)) then return none
    let logic? ← do
      let rhsW ← whnfR rhs
      if let some wa := matchApp? rhsW ``wpOps 10 then
        pure (some (mkApp2 (mkConst ``V4Arch.logic) wa[0]! wa[1]!))
      else if let some wa := matchApp? rhsW ``wpOp 10 then
        pure (some (mkApp2 (mkConst ``V4Arch.logic) wa[0]! wa[1]!))
      else
        synthInstance? (mkApp (mkConst ``IpmLogic) propTy)
    if let some logicExpr := logic? then
      let entApp := mkApp4 (mkConst ``IpmLogic.Entails) propTy logicExpr lhs rhs
      if ← withTransparency .default (isDefEq target entApp) then
        return some (propTy, logicExpr, lhs, rhs, true)
  return none

/-- Fuel-bounded, closed-first frame extractor for nested `sepConj` trees (design adopted from
    Kraken's `SeparationTactics.matchClosed` to avoid unfolding opaque predicates such as
    `Shallow.interp`, `UninitRegion`, and `FlatSlab.interp` while finding `expectedPre`). -/
private partial def splitSepConjFrameAux (propTy logicExpr sepHead p expectedPre : Expr)
    (closedOnly : Bool) : MetaM (Option Expr) := do
  if let some (l, r) ← matchIpmSepConj? propTy logicExpr p then
    let matchAtom (x : Expr) : MetaM Bool :=
      if closedOnly then matchClosedAtom 2 x expectedPre
      else withConfig (fun c => { c with zeta := false, zetaDelta := false }) do
        withTransparency .reducible (isDefEq x expectedPre)
    if ← matchAtom l then return some r
    if ← matchAtom r then return some l
    if let some lRest ← splitSepConjFrameAux propTy logicExpr sepHead l expectedPre closedOnly then
      return some (mkApp2 sepHead lRest r)
    if let some rRest ← splitSepConjFrameAux propTy logicExpr sepHead r expectedPre closedOnly then
      return some (mkApp2 sepHead l rRest)
  return none

private def splitSepConjFrame (propTy logicExpr sepHead p expectedPre : Expr) :
    MetaM (Option Expr) := do
  -- Phase 1: closed-first, fuel-bounded match (never unfolds opaque predicates or binds mvars)
  if let some f ← splitSepConjFrameAux propTy logicExpr sepHead p expectedPre true then
    return some f
  -- Phase 2: fallback for open/mvar preconditions
  splitSepConjFrameAux propTy logicExpr sepHead p expectedPre false

/-- Branches 1 & 2: Single-pass direct (`isInd = false`) and indirect (`isInd = true`) WP call
    handler for both `wpOps` (`restOpt = some rest`) and `wpOp` (`restOpt = none`). -/
private def handleWpCallCore (mvarId : MVarId) (isInd : Bool) (propTy logicExpr preP : Expr)
    (concreteHeads : Bool)
    (wpArgs : Array Expr) (calleeExpr ccExpr argVarsExpr : Expr) (restOpt : Option Expr)
    (specStx : TSyntax `term) (frameStx? : Option (TSyntax `term)) : TacticM Unit := do
  let entHead ←
    if concreteHeads then withTransparency .default (whnf (mkApp2 (mkConst ``IpmLogic.Entails) propTy logicExpr))
    else pure (mkApp2 (mkConst ``IpmLogic.Entails) propTy logicExpr)
  let sepHead ←
    if concreteHeads then withTransparency .default (whnf (mkApp2 (mkConst ``IpmLogic.sepConj) propTy logicExpr))
    else pure (mkApp2 (mkConst ``IpmLogic.sepConj) propTy logicExpr)
  let empExpr ←
    if concreteHeads then withTransparency .default (whnf (mkApp2 (mkConst ``IpmLogic.emp) propTy logicExpr))
    else pure (mkApp2 (mkConst ``IpmLogic.emp) propTy logicExpr)
  let mkEnt (a b : Expr) : MetaM Expr := pure (mkApp2 entHead a b)
  let mkSep (a b : Expr) : MetaM Expr := pure (mkApp2 sepHead a b)
  let mkEmp : MetaM Expr := pure empExpr
  let isErased := (← whnfR wpArgs[2]!).consumeMData.isConstOf ``LeakModel.erased
  let (argValsExpr, hArgsPf) ← evalEnvGetListProof wpArgs[8]! argVarsExpr
  let specMVar ← mkFreshExprMVar (mkApp (mkConst ``V4CallSpec) propTy)
  let (tgtInfo?, expectedCallTy) ← if isInd then
    let (tgtExpr, hTgtPf) ← evalTargetAs64Proof wpArgs[8]! calleeExpr
    pure (some (tgtExpr, hTgtPf),
      mkApp6 (mkConst ``V4Arch.hasCallInd) propTy wpArgs[1]! wpArgs[3]! tgtExpr ccExpr specMVar)
  else
    pure (none, mkApp6 (mkConst ``V4Arch.hasCall) propTy wpArgs[1]! wpArgs[3]! calleeExpr ccExpr specMVar)
  let hCallExpr ← elabTerm specStx (some expectedCallTy)
  let specExpr ← instantiateMVars specMVar
  let specPreExpr := mkApp3 (mkConst ``V4CallSpec.pre) propTy specExpr argValsExpr
  let frameExpr ← match frameStx? with
    | some fStx => elabTerm fStx (some propTy)
    | none =>
      let cand? ← if !isInd || isErased then splitSepConjFrame propTy logicExpr sepHead preP specPreExpr else do
        if let some (_, r) ← matchIpmSepConj? propTy logicExpr preP then
          splitSepConjFrame propTy logicExpr sepHead r specPreExpr
        else pure none
      match cand? with
      | some f => pure f
      | none => mkEmp
  let innerPre ← mkSep specPreExpr frameExpr
  let preRhs ← match tgtInfo?, isErased with
    | some (tgtExpr, _), false =>
      let leak := mkApp4 (mkConst ``V4Arch.emitLeak) propTy wpArgs[1]! wpArgs[2]!
        (mkApp (mkConst ``LeakEvent.indTarget) tgtExpr)
      mkSep leak innerPre
    | _, _ => pure innerPre
  let preMVar ← mkFreshExprSyntheticOpaqueMVar (← mkEnt preP preRhs) `pre
  let listValTy := mkApp (mkConst ``List [Level.zero]) (mkConst ``Val)
  let contGoalTy ← withLocalDeclD `rets listValTy fun rets => do
    let revRets := mkApp2 (mkConst ``List.reverse [Level.zero]) (mkConst ``Val) rets
    let nextEnv ← mkAppM ``HAppend.hAppend #[revRets, wpArgs[8]!]
    let postConj ← mkSep (mkApp4 (mkConst ``V4CallSpec.post) propTy specExpr argValsExpr rets) frameExpr
    let rhs := match restOpt with
      | some restExpr => mkAppN (mkConst ``wpOps)
          #[propTy, wpArgs[1]!, wpArgs[2]!, wpArgs[3]!, wpArgs[4]!, wpArgs[5]!, wpArgs[6]!, restExpr, nextEnv, wpArgs[9]!]
      | none => mkApp wpArgs[9]! nextEnv
    mkForallFVars #[rets] (← mkEnt postConj rhs)
  let contMVar ← mkFreshExprSyntheticOpaqueMVar contGoalTy `cont
  let (ruleName, prefixArgs) := match tgtInfo?, isErased, restOpt with
    | none, _, some rest => (``wpOps_call_rule_args, #[propTy, wpArgs[1]!, wpArgs[2]!, wpArgs[3]!, wpArgs[4]!, wpArgs[5]!, wpArgs[6]!, calleeExpr, ccExpr, argVarsExpr, rest, wpArgs[8]!, argValsExpr, wpArgs[9]!, preP, frameExpr, specExpr, hArgsPf])
    | none, _, none => (``wpOp_call_rule_args, #[propTy, wpArgs[1]!, wpArgs[2]!, wpArgs[3]!, wpArgs[4]!, wpArgs[5]!, wpArgs[6]!, calleeExpr, ccExpr, argVarsExpr, wpArgs[8]!, argValsExpr, wpArgs[9]!, preP, frameExpr, specExpr, hArgsPf])
    | some (tgt, hTgt), true, some rest => (``wpOps_callInd_erased_rule_args, #[propTy, wpArgs[1]!, wpArgs[3]!, wpArgs[4]!, wpArgs[5]!, wpArgs[6]!, calleeExpr, ccExpr, argVarsExpr, rest, wpArgs[8]!, tgt, argValsExpr, wpArgs[9]!, preP, frameExpr, specExpr, hTgt, hArgsPf])
    | some (tgt, hTgt), true, none => (``wpOp_callInd_erased_rule_args, #[propTy, wpArgs[1]!, wpArgs[3]!, wpArgs[4]!, wpArgs[5]!, wpArgs[6]!, calleeExpr, ccExpr, argVarsExpr, wpArgs[8]!, tgt, argValsExpr, wpArgs[9]!, preP, frameExpr, specExpr, hTgt, hArgsPf])
    | some (tgt, hTgt), false, some rest => (``wpOps_callInd_rule_args, #[propTy, wpArgs[1]!, wpArgs[2]!, wpArgs[3]!, wpArgs[4]!, wpArgs[5]!, wpArgs[6]!, calleeExpr, ccExpr, argVarsExpr, rest, wpArgs[8]!, tgt, argValsExpr, wpArgs[9]!, preP, frameExpr, specExpr, hTgt, hArgsPf])
    | some (tgt, hTgt), false, none => (``wpOp_callInd_rule_args, #[propTy, wpArgs[1]!, wpArgs[2]!, wpArgs[3]!, wpArgs[4]!, wpArgs[5]!, wpArgs[6]!, calleeExpr, ccExpr, argVarsExpr, wpArgs[8]!, tgt, argValsExpr, wpArgs[9]!, preP, frameExpr, specExpr, hTgt, hArgsPf])
  mvarId.assign (mkAppN (mkConst ruleName) (prefixArgs ++ #[hCallExpr, preMVar, contMVar]))
  replaceMainGoal [preMVar.mvarId!, contMVar.mvarId!]

private def proveOriginsEq? (st1 st2 : Expr) : MetaM (Option Expr) := do
  let (o1, o2) := (mkApp (mkConst ``MemState.origins) st1, mkApp (mkConst ``MemState.origins) st2)
  if ← isDefEq o1 o2 then
    return some (mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkConst ``Origins) o1)
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    if let some a := matchApp? (← whnfR ldecl.type) ``Eq 3 then
      if (← withTransparency .reducible (isDefEq a[1]! o1)) &&
         (← withTransparency .reducible (isDefEq a[2]! o2)) then return some ldecl.toExpr
      if (← withTransparency .reducible (isDefEq a[1]! o2)) &&
         (← withTransparency .reducible (isDefEq a[2]! o1)) then return some (← mkAppM ``Eq.symm #[ldecl.toExpr])
  let st2W ← whnfR st2
  if let some a := matchApp? st2W ``MemState.applyWrites 4 then
    if ← withTransparency .reducible (isDefEq a[0]! st1) then
      return some (← mkAppM ``Eq.symm #[mkApp4 (mkConst ``applyWrites_origins) a[0]! a[1]! a[2]! a[3]!])
  if let some a := matchApp? st2W ``MemState.applyCall 6 then
    if (← withTransparency .reducible (isDefEq a[0]! st1)) &&
       (matchApp? (← whnfR a[4]!) ``List.nil 1).isSome &&
       (matchApp? (← whnfR a[5]!) ``List.nil 1).isSome then
      return some (← mkAppM ``Eq.symm
        #[mkApp4 (mkConst ``applyCall_consumed_nil_fresh_nil_origins) a[0]! a[1]! a[2]! a[3]!])
  return none

private def tryCloseInstOkWithWitness (mvarId : MVarId) (stGoal sGoal sigmaGoal hExpr : Expr) :
    MetaM Bool := do
  let some a := matchApp? (← whnfR (← inferType hExpr)) ``InstOk 4 | return false
  if !(← withTransparency .reducible (isDefEq a[2]! sGoal)) then return false
  if !(← withTransparency .reducible (isDefEq a[3]! sigmaGoal)) then return false
  if ← withTransparency .reducible (isDefEq a[0]! stGoal) then mvarId.assign hExpr; return true
  if let some hEq ← proveOriginsEq? a[0]! stGoal then
    mvarId.assign (← mkAppM ``InstOk.of_origins_eq #[hEq, hExpr]); return true
  return false

private partial def listLiteralLen? (e : Expr) (fuel : Nat := 16) : MetaM (Option Nat) := do
  if fuel == 0 then return none
  let e ← whnfR e
  if (matchApp? e ``List.nil 1).isSome then return some 0
  if let some a := matchApp? e ``List.cons 3 then return (← listLiteralLen? a[2]! (fuel - 1)).map (· + 1)
  return none

/-- Branch 3: Single-pass `InstOk st S σ` dispatcher returning remaining unclosed subgoals. -/
private def handleInstOkOn (mvarId : MVarId) (instArgs : Array Expr)
    (witnessStx? : Option (TSyntax `term)) : TacticM (List MVarId) := mvarId.withContext do
  let (stGoal, divWExpr, sGoal, sigmaGoal) := (instArgs[0]!, instArgs[1]!, instArgs[2]!, instArgs[3]!)
  if let some wStx := witnessStx? then
    if ← tryCloseInstOkWithWitness mvarId stGoal sGoal sigmaGoal (← elabTerm wStx none) then return []
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    if ← tryCloseInstOkWithWitness mvarId stGoal sGoal sigmaGoal ldecl.toExpr then return []
  let pRes ← extractWithLCtx (extractList? extractBool?) (mkApp2 (mkConst ``CallSummary.params) divWExpr sGoal)
  let cRes ← extractWithLCtx (extractList? (evalNatLit? ·)) (mkApp2 (mkConst ``CallSummary.consumed) divWExpr sGoal)
  let rwFVars := (#[pRes.bind (·.2), cRes.bind (·.2)]).filterMap id
  let sigmaLenOpt ← listLiteralLen? sigmaGoal
  let lemmaName : Name := match cRes.map (·.1), pRes.map (·.1), sigmaLenOpt with
    | some [0], some [true], some 1 => ``InstOk.of_consumed_single_param1
    | some [_], _, _ => ``InstOk.of_consumed_single
    | some [], some [false], some 1 => ``InstOk.of_params1_immut
    | some [], some [false, false], some 2 => ``InstOk.of_params2_immut_immut
    | some [], some ps, _ =>
      if ps.all (· == false) then ``InstOk.of_all_immut
      else match ps, sigmaLenOpt with
      | [true], some 1 => ``InstOk.of_params1_mut
      | [true, false], some 2 => ``InstOk.of_params2_mut_immut
      | [false, true], some 2 => ``InstOk.of_params2_immut_mut
      | [false, true, true], some 3 => ``InstOk.of_params3_immut_mut_mut
      | [false, false, true, true], some 4 => ``InstOk.of_params4_immut_immut_mut_mut
      | _, _ => ``InstOk.of_consumed_nil
    | _, _, _ => ``InstOk.of_consumed_nil
  dischargeSubgoals (← mvarId.apply (← mkConstWithFreshMVarLevels lemmaName)) rwFVars

private partial def findApplyCall? (e : Expr) (depth : Nat := 16) : MetaM (Option (Array Expr)) := do
  if depth == 0 then return none
  if let some a := matchApp? e ``MemState.applyCall 6 then return some a
  if let some a := matchApp? e ``interp 3 then return ← findApplyCall? a[2]! (depth - 1)
  if let some a := matchApp? e ``IpmLogic.sepConj 4 then
    if let some r ← findApplyCall? a[3]! (depth - 1) then return some r
    return ← findApplyCall? a[2]! (depth - 1)
  if let some a := matchApp? e ``IpmLogic.sepImp 4 then return ← findApplyCall? a[3]! (depth - 1)
  if let some a := matchApp? e ``IpmLogic.sepForallT 4 then
    let lam := a[3]!.consumeMData
    if lam.isLambda then return ← findApplyCall? lam.bindingBody! (depth - 1)
  return none

private def findInstOkInLCtx? (stExpr sigmaExpr : Expr) : MetaM (Option Expr) := do
  for ldecl in ← getLCtx do
    if ldecl.isImplementationDetail then continue
    if let some a := matchApp? (← whnfR ldecl.type) ``InstOk 4 then
      if (← withTransparency .reducible (isDefEq a[0]! stExpr)) &&
         (← withTransparency .reducible (isDefEq a[3]! sigmaExpr)) then return some ldecl.toExpr
  return none

/-- Branch 4: Single-pass shallow `interp` call-framing dispatcher. -/
private def handleShallowFrame (mvarId : MVarId) (lhs rhs : Expr)
    (witnessStx? : Option (TSyntax `term)) : TacticM Unit := do
  let lhsW ← whnfR lhs
  if let some a := matchApp? lhsW ``IpmLogic.sepConj 4 then
    if (matchApp? (← whnfR a[2]!) ``interp 3).isSome &&
       (matchApp? (← whnfR a[3]!) ``interpFresh 3).isSome then
      replaceMainGoal (← dischargeSubgoals (← mvarId.apply (← mkConstWithFreshMVarLevels ``interp_applyCall_fresh_only)))
      return
  let some lhsArgs := matchApp? lhsW ``interp 3
    | throwError "v4_call_with: expected `interp st` on LHS of shallow call-framing entailment"
  let some acArgs ← findApplyCall? rhs
    | throwError "v4_call_with: no `MemState.applyCall` found in shallow call-framing goal"
  let (stExpr, psExpr, sigmaExpr, consumedExpr) := (lhsArgs[2]!, acArgs[1]!, acArgs[2]!, acArgs[4]!)
  let paramsOpt := (← extractWithLCtx (extractList? extractBool?) psExpr).map (·.1)
  let consumedOpt := (← extractWithLCtx (extractList? (evalNatLit? ·)) consumedExpr).map (·.1)
  let psIsProj := (matchApp? psExpr ``CallSummary.params 2).isSome
  let witnessInfo? ← match witnessStx? with
    | none => pure none
    | some stx =>
      let wExpr ← elabTerm stx none
      let wTy ← whnfR (← inferType wExpr)
      if (matchApp? wTy ``InstOk 4).isSome then pure (some (true, wExpr))
      else if (matchApp? wTy ``CallSummary 1).isSome then pure (some (false, wExpr))
      else throwError "v4_call_with: expected an `InstOk` or `CallSummary` witness on shallow call-framing goal"
  let applyWithInstOk (ofInstName ofInstLitName directName : Name) : TacticM Unit := do
    let chosenInstLem := if psIsProj then ofInstName else ofInstLitName
    let instWitness? ← match witnessInfo? with
      | some info => pure (some info)
      | none => pure ((← findInstOkInLCtx? stExpr sigmaExpr).map (true, ·))
    match instWitness? with
    | some (true, hInst) =>
      let subgoals ← mvarId.apply (← mkConstWithFreshMVarLevels chosenInstLem)
      for g in subgoals do
        if (matchApp? (← g.withContext do whnfR (← g.getType)) ``InstOk 4).isSome then
          if ← g.withContext (isDefEq (← g.getType) (← inferType hInst)) then g.assign hInst
      replaceMainGoal (← dischargeSubgoals subgoals)
    | some (false, sExpr) =>
      let subgoals ← mvarId.apply (← mkConstWithFreshMVarLevels chosenInstLem)
      let mut extra : Array MVarId := #[]
      for g in subgoals do
        if ← g.isAssigned then continue
        if let some a := matchApp? (← g.withContext do whnfR (← g.getType)) ``InstOk 4 then
          let _ ← g.withContext (isDefEq a[2]! sExpr)
          extra := extra ++ (← handleInstOkOn g a none).toArray
      replaceMainGoal (extra.toList ++ (← dischargeSubgoals subgoals))
    | none =>
      let lem := if psIsProj then ofInstName else directName
      replaceMainGoal (← dischargeSubgoals (← mvarId.apply (← mkConstWithFreshMVarLevels lem)))
  match consumedOpt, paramsOpt with
  | some [0], some [true] =>
    replaceMainGoal (← dischargeSubgoals (← mvarId.apply (← mkConstWithFreshMVarLevels ``interp_applyCall_consume_only)))
  | some [], some [true, false] =>
    applyWithInstOk ``interp_call_write_frame_of_instOk ``interp_call_write_frame_of_instOk_lit ``interp_call_write_frame
  | some [], some [false, true] =>
    applyWithInstOk ``interp_call_write_frame_ro_mut_of_instOk ``interp_call_write_frame_ro_mut_of_instOk_lit ``interp_call_write_frame_ro_mut
  | some [], some [false, true, true] =>
    replaceMainGoal (← dischargeSubgoals (← mvarId.apply (← mkConstWithFreshMVarLevels ``interp_call_write_frame_two_mut)))
  | _, _ =>
    throwError "v4_call_with: unsupported shallow `applyCall` signature (params={paramsOpt}, consumed={consumedOpt})"

/-- Branch 5: Single-pass `MemState.WellSized (st.applyCall ...)` dispatcher. -/
private def handleWellSizedApplyCall (mvarId : MVarId) (witnessStx? : Option (TSyntax `term)) :
    TacticM Unit := do
  let lem ← match witnessStx? with
    | some stx => mkAppM ``wellSized_applyCall #[← elabTerm stx none]
    | none => mkConstWithFreshMVarLevels ``wellSized_applyCall
  replaceMainGoal (← dischargeSubgoals (← mvarId.apply lem))

/-- O(1) outer goal-head dispatcher for `v4_call_with` (zero speculative rollback loops). -/
private def v4CallWithCore (specStx? frameStx? : Option (TSyntax `term)) : TacticM Unit := do
  let mvarId ← getMainGoal
  mvarId.withContext do
    let target ← whnfR (← mvarId.getType)
    if let some instArgs := matchApp? target ``InstOk 4 then
      if frameStx?.isSome then throwError "v4_call_with: `with <frame>` is only valid on WP call goals"
      replaceMainGoal (← handleInstOkOn mvarId instArgs specStx?); return
    if let some wsArgs := matchApp? target ``MemState.WellSized 1 then
      if frameStx?.isSome then throwError "v4_call_with: `with <frame>` is only valid on WP call goals"
      if (matchApp? (← whnfR wsArgs[0]!) ``MemState.applyCall 6).isSome then
        handleWellSizedApplyCall mvarId specStx?; return
      throwError "v4_call_with: `MemState.WellSized` goal is not over `MemState.applyCall`"
    if let some (propTy, logicExpr, lhs, rhs, concreteHeads) ← matchIpmEntails? target then
      let dispatchWpOp (wpArgs : Array Expr) (opExpr : Expr) (restOpt : Option Expr) : TacticM Unit := do
        let some specStx := specStx?
          | throwError "v4_call_with: WP call goal requires a `hasCall` / `hasCallInd` witness"
        let opW ← whnfR opExpr
        if let some ca := matchApp? opW ``Op.call 3 then
          handleWpCallCore mvarId false propTy logicExpr lhs concreteHeads wpArgs ca[0]! ca[1]! ca[2]! restOpt specStx frameStx?
        else if let some ia := matchApp? opW ``Op.callInd 3 then
          handleWpCallCore mvarId true propTy logicExpr lhs concreteHeads wpArgs ia[0]! ia[1]! ia[2]! restOpt specStx frameStx?
        else
          throwError "v4_call_with: head operation is neither `Op.call` nor `Op.callInd`"
      if let some wpArgs := matchApp? rhs ``wpOps 10 then
        let some consArgs := matchApp? (← whnfR wpArgs[7]!) ``List.cons 3
          | throwError "v4_call_with: `wpOps` list is not a cons cell"
        dispatchWpOp wpArgs consArgs[1]! (some consArgs[2]!); return
      if let some wpArgs := matchApp? rhs ``wpOp 10 then
        dispatchWpOp wpArgs wpArgs[7]! none; return
      if frameStx?.isSome then throwError "v4_call_with: `with <frame>` is only valid on WP call goals"
      handleShallowFrame mvarId lhs rhs specStx?; return
    throwError "v4_call_with: unsupported goal head `{target.getAppFn}`"

elab_rules : tactic
  | `(tactic| v4_call_with) => v4CallWithCore none none
  | `(tactic| v4_call_with $spec:term) => v4CallWithCore (some spec) none
  | `(tactic| v4_call_with $spec:term with $frame:term) => v4CallWithCore (some spec) (some frame)

end


end ProofLib.V4.Tactics
