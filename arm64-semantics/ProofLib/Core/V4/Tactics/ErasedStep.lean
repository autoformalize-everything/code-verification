/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import ProofLib.Core.V4.Core.Eval
public import ProofLib.Core.V4.WP.Algebra
public import ProofLib.Core.V4.L2.Raise
public import ProofLib.Core.V4.Tactics.Call
public import ProofLib.Core.V4.Tactics.Frame
public import ProofLib.Core.V4.Tactics.Alloca
public import ProofLib.IPM.Memory

/-!
# ProofLib V4 `.erased` WP Stepping Rules & Tactics (`ProofLib.Core.V4.Tactics.ErasedStep`)

- **Layer / Role**: ISA-agnostic V4 tactic library (`prooflib-core`, `Role::Proof`, zero target-ISA
  imports, zero extra axioms).
- **Purpose**: Shared `.erased`-mode weakest-precondition stepping lemmas and `O(1)` head-dispatched
  tactics for direct `wpFnTerm` / `wpBlockTerm` / `wpBlockFuel` / `wpOps` / `wpTerm` proofs over
  any `A : V4Arch Prop_` (both polymorphic `IpmLogic` and concrete separation-logic backends).
- **Exports**:
  - `O(1)` pure-prefix chunking (`stepPurePrefix`, `wpOps_skipPure_erased`,
    `wpOps_skipPure_erased_eq`) collapsing arbitrarily long pure arithmetic blocks in one proof step.
  - Polymorphic `.erased` block-entry, op, load/store/slice/atomic/bupd-store, call-arity, and
    terminator stepping rules (`wpBlockTerm_enter_erased`, `wpFnTerm_enter_erased`,
    `wpOps_load_*`, `wpOps_store_*`, `wpOps_call_{void,ret1,ret64}_erased`, `wpTerm_*_erased`).
  - Tactics: `wp_erased_enter`, `wp_erased_pure`, `wp_erased_pure1`, `wp_erased_load`,
    `wp_erased_store`, `wp_erased_call`, `wp_erased_term`, `wp_erased_step`, and `wp_erased_steps`.
-/

set_option autoImplicit false

namespace ProofLib.V4.Tactics

open AtomSep AtomSep.IPM
open ProofLib.V4

public section

/-! ## 1. `O(1)` Pure-Prefix Chunking (`stepPurePrefix`) -/

/-- Consume every leading `Op.pure` in `ops`, returning the updated environment and remaining ops. -/
@[expose] def stepPurePrefix (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tlsBase : BitVec 64) : List Op → List Val → List Val × List Op
  | .pure pop argVars :: rest, env =>
    stepPurePrefix symAddr ab tlsBase rest
      (evalCorePureOp symAddr ab tlsBase pop (envGetList env argVars) :: env)
  | ops, env => (env, ops)

/-- Pure-prefix chunking equation for `.erased` `wpOps` (collapses all leading `.pure` ops in one
proof step without linear proof-term growth). -/
theorem wpOps_stepPurePrefix_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    (ops : List Op) (env : List Val) (k : List Val → Prop_) :
    wpOps A .erased envCtx cfg ab onExit ops env k =
      wpOps A .erased envCtx cfg ab onExit
        (stepPurePrefix (A.symAddr envCtx) ab (A.tlsBase cfg) ops env).2
        (stepPurePrefix (A.symAddr envCtx) ab (A.tlsBase cfg) ops env).1 k := by
  induction ops generalizing env with
  | nil => rfl
  | cons op rest ih =>
    cases op with
    | pure pop argVars =>
      simp only [wpOps, wpOp_pure_erased_eq, stepPurePrefix]
      exact ih _
    | _ => rfl

/-- Entailment form of `wpOps_stepPurePrefix_erased`. -/
theorem wpOps_skipPure_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {ops : List Op} {env : List Val} {k : List Val → Prop_} {P : Prop_}
    (hCont : A.logic.Entails P (wpOps A .erased envCtx cfg ab onExit
      (stepPurePrefix (A.symAddr envCtx) ab (A.tlsBase cfg) ops env).2
      (stepPurePrefix (A.symAddr envCtx) ab (A.tlsBase cfg) ops env).1 k)) :
    A.logic.Entails P (wpOps A .erased envCtx cfg ab onExit ops env k) := by
  rw [wpOps_stepPurePrefix_erased]
  exact hCont

/-- Explicit-value single `.pure` op step in `.erased` mode. Chaining this lemma in MetaM forces
eager per-op reduction (avoiding call-by-name `O(2^N)` kernel blowup on long arithmetic blocks). -/
theorem wpOps_pure_erased_step_val {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {pop : CorePureOp} {argVars : List VarId} {rest : List Op}
    {env : List Val} {v : Val} {k : List Val → Prop_} {P : Prop_}
    (hVal : evalCorePureOp (A.symAddr envCtx) ab (A.tlsBase cfg) pop (envGetList env argVars) = v)
    (hCont : A.logic.Entails P (wpOps A .erased envCtx cfg ab onExit rest (v :: env) k)) :
    A.logic.Entails P (wpOps A .erased envCtx cfg ab onExit (.pure pop argVars :: rest) env k) := by
  simp only [wpOps, wpOp_pure_erased_eq, hVal]
  exact hCont

/-- Explicit-result variant of `wpOps_skipPure_erased` so tactics can present clean `(env', rest)`
directly without leaving unreduced `stepPurePrefix` projections in the goal. -/
theorem wpOps_skipPure_erased_eq {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {ops rest : List Op} {env env' : List Val} {k : List Val → Prop_} {P : Prop_}
    (hStep : stepPurePrefix (A.symAddr envCtx) ab (A.tlsBase cfg) ops env = (env', rest))
    (hCont : A.logic.Entails P (wpOps A .erased envCtx cfg ab onExit rest env' k)) :
    A.logic.Entails P (wpOps A .erased envCtx cfg ab onExit ops env k) := by
  rw [wpOps_stepPurePrefix_erased, hStep]
  exact hCont

/-! ## 2. Byte-Codec Convenience Equalities (`Val.decodeLE` / `Val.encodeLE`) -/

theorem val_decodeLE_w8 (b : BitVec 8) :
    Val.decodeLE .w8 [b] = .int .w8 b := by
  simp [Val.decodeLE]

theorem val_decodeLE_w16 (v : BitVec 16) :
    Val.decodeLE .w16 (AsmCore.leBytes16 v) = .int .w16 v :=
  Val.decodeLE_encodeLE .w16 (v := .int .w16 v) rfl

theorem val_decodeLE_w32 (v : BitVec 32) :
    Val.decodeLE .w32 (AsmCore.leBytes32 v) = .int .w32 v :=
  Val.decodeLE_encodeLE .w32 (v := .int .w32 v) rfl

theorem val_decodeLE_w64 (v : BitVec 64) :
    Val.decodeLE .w64 (AsmCore.leBytes64 v) = .int .w64 v :=
  Val.decodeLE_encodeLE .w64 (v := .int .w64 v) rfl

theorem val_decodeLE_w128 (v : BitVec 128) :
    Val.decodeLE .w128 (AsmCore.leBytes128 v) = .v128 v :=
  Val.decodeLE_encodeLE .w128 (v := .v128 v) rfl

theorem val_encodeLE_w8 (b : BitVec 8) :
    Val.encodeLE .w8 (.int .w8 b) = [b] := rfl

theorem val_encodeLE_w16 (v : BitVec 16) :
    Val.encodeLE .w16 (.int .w16 v) = AsmCore.leBytes16 v := rfl

theorem val_encodeLE_w32 (v : BitVec 32) :
    Val.encodeLE .w32 (.int .w32 v) = AsmCore.leBytes32 v := rfl

theorem val_encodeLE_w64 (v : BitVec 64) :
    Val.encodeLE .w64 (.int .w64 v) = AsmCore.leBytes64 v := rfl

theorem val_encodeLE_w128 (v : BitVec 128) :
    Val.encodeLE .w128 (.v128 v) = AsmCore.leBytes128 v := rfl

/-! ## 3. Erased Block Entry, Simple Ops, & Terminator Rules -/

/-- Enter a block under `wpBlockTerm` in `.erased` mode, collapsing `emitLeak .erased (.blockEntry _)`. -/
theorem wpBlockTerm_enter_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → Prop_}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {blkId : BlockId} {blk : V4Block} {args : List Val} {P : Prop_}
    (hBlk : fn.blocks[blkId]? = some blk)
    (hBody : A.logic.Entails P
      (wpOps A .erased envCtx cfg ab onExit blk.ops args.reverse fun env' =>
        wpTerm A .erased envCtx blkId
          (wpBlockTerm A .erased envCtx cfg fn ab post tailPost onExit)
          post tailPost blk.term env')) :
    A.logic.Entails P (wpBlockTerm A .erased envCtx cfg fn ab post tailPost onExit blkId args) := by
  refine A.logic.entails_trans ?_
    (wpBlockTerm_unfold A .erased envCtx cfg fn ab post tailPost onExit blkId args)
  simp only [wpBlockStep, hBlk, A.emitLeak_erased, A.logic.emp_sepConj]
  exact hBody

/-- Enter a function's entry block under `wpFnTerm` in `.erased` mode. -/
theorem wpFnTerm_enter_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → Prop_}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {blk : V4Block} {entryArgs : List Val} {P : Prop_}
    (hBlk : fn.blocks[fn.entry]? = some blk)
    (hBody : A.logic.Entails P
      (wpOps A .erased envCtx cfg ab onExit blk.ops entryArgs.reverse fun env' =>
        wpTerm A .erased envCtx fn.entry
          (wpBlockTerm A .erased envCtx cfg fn ab post tailPost onExit)
          post tailPost blk.term env')) :
    A.logic.Entails P (wpFnTerm A .erased envCtx cfg fn ab post tailPost onExit entryArgs) :=
  wpBlockTerm_enter_erased hBlk hBody

/-- Enter a block under `wpBlockFuel (fuel + 1)` in `.erased` mode. -/
theorem wpBlockFuel_enter_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {fn : V4Fn} {ab : AllocaId → BitVec 64}
    {post tailPost : List Val → Prop_}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {fuel : Nat} {blkId : BlockId} {blk : V4Block} {args : List Val} {P : Prop_}
    (hBlk : fn.blocks[blkId]? = some blk)
    (hBody : A.logic.Entails P
      (wpOps A .erased envCtx cfg ab onExit blk.ops args.reverse fun env' =>
        wpTerm A .erased envCtx blkId
          (wpBlockFuel A .erased envCtx cfg fn ab post tailPost onExit fuel)
          post tailPost blk.term env')) :
    A.logic.Entails P
      (wpBlockFuel A .erased envCtx cfg fn ab post tailPost onExit (fuel + 1) blkId args) := by
  rw [wpBlockFuel_succ_erased_some A envCtx cfg fn ab post tailPost onExit fuel blkId blk args hBlk]
  exact hBody

/-- Discharge an empty `wpOps` list directly to its continuation `k env`. -/
theorem wpOps_nil_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {env : List Val} {k : List Val → Prop_} {P : Prop_}
    (h : A.logic.Entails P (k env)) :
    A.logic.Entails P (wpOps A .erased envCtx cfg ab onExit [] env k) :=
  h

/-- Step `Op.assert cond` in `.erased` mode given `hTrue : (envGet env cond).asBool = true`. -/
theorem wpOps_assert_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {cond : VarId} {rest : List Op} {env : List Val} {k : List Val → Prop_} {P : Prop_}
    (hTrue : (envGet env cond).asBool = true)
    (hCont : A.logic.Entails P (wpOps A .erased envCtx cfg ab onExit rest env k)) :
    A.logic.Entails P (wpOps A .erased envCtx cfg ab onExit (.assert cond :: rest) env k) := by
  simp only [wpOps, wpOp_assert_true_eq A .erased envCtx cfg ab onExit cond env _ hTrue]
  exact hCont

/-- Step demonic `Op.undef ty` in `.erased` mode by quantifying over all well-typed values. -/
theorem wpOps_undef_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {ty : Ty} {rest : List Op} {env : List Val} {k : List Val → Prop_} {P : Prop_}
    (hCont : ∀ v : Val, v.ty = ty →
      A.logic.Entails P (wpOps A .erased envCtx cfg ab onExit rest (v :: env) k)) :
    A.logic.Entails P (wpOps A .erased envCtx cfg ab onExit (.undef ty :: rest) env k) := by
  simp only [wpOps, wpOp]
  refine A.logic.sepForallT_intro fun v => A.logic.sepImp_intro ?_
  rw [A.logic.sepConj_comm]
  exact A.logic.pure_sepConj_elim_left fun hv => hCont v hv

/-- Step a pure ISA island `Op.isaRaw id argVars` in `.erased` mode. -/
theorem wpOps_isaRaw_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {id : RawId} {eff : RawEffect} {timing : RawTiming} {retTys : List Ty}
    {argVars : List VarId} {rest : List Op} {env : List Val} {k : List Val → Prop_} {P : Prop_}
    (hTab : A.rawTable id = some (eff, timing, retTys))
    (hCont : ∀ outs : List Val, A.rawRel cfg id (envGetList env argVars) outs →
      outs.length = retTys.length →
      A.logic.Entails P (wpOps A .erased envCtx cfg ab onExit rest (outs.reverse ++ env) k)) :
    A.logic.Entails P (wpOps A .erased envCtx cfg ab onExit (.isaRaw id argVars :: rest) env k) := by
  simp only [wpOps]
  rw [wpOp_isaRaw_erased_eq A envCtx cfg ab onExit id eff timing retTys argVars env _ hTab]
  refine A.logic.sepForallT_intro fun outs => A.logic.sepImp_intro ?_
  rw [A.logic.sepConj_comm]
  exact A.logic.pure_sepConj_elim_left fun ⟨hRel, hLen⟩ => hCont outs hRel hLen

/-- Step `Term.ret` in `.erased` mode. -/
theorem wpTerm_ret_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {blkId : BlockId}
    {jump : BlockId → List Val → Prop_} {post tailPost : List Val → Prop_}
    {retVars : List VarId} {env : List Val} {P : Prop_}
    (h : A.logic.Entails P (post (envGetList env retVars))) :
    A.logic.Entails P (wpTerm A .erased envCtx blkId jump post tailPost (.ret retVars) env) :=
  h

/-- Step `Term.ret` into a `|==>`-wrapped postcondition without needing an update. -/
theorem wpTerm_ret_bupd_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {blkId : BlockId}
    {jump : BlockId → List Val → Prop_} {post tailPost : List Val → Prop_}
    {retVars : List VarId} {env : List Val} {P : Prop_}
    (h : A.logic.Entails P (post (envGetList env retVars))) :
    A.logic.Entails P
      (wpTerm A .erased envCtx blkId jump (fun rets => A.logic.bupd (post rets)) tailPost (.ret retVars) env) :=
  A.logic.entails_trans h (A.logic.bupd_intro _)

/-- Step `Term.br` in `.erased` mode. -/
theorem wpTerm_br_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {blkId : BlockId}
    {jump : BlockId → List Val → Prop_} {post tailPost : List Val → Prop_}
    {tgt : BlockId} {argVars : List VarId} {env : List Val} {P : Prop_}
    (h : A.logic.Entails P (jump tgt (envGetList env argVars))) :
    A.logic.Entails P (wpTerm A .erased envCtx blkId jump post tailPost (.br tgt argVars) env) :=
  h

/-- Step `Term.condBr` in `.erased` mode to an `if ... then ... else ...` goal. -/
theorem wpTerm_condBr_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {blkId : BlockId}
    {jump : BlockId → List Val → Prop_} {post tailPost : List Val → Prop_}
    {cond : VarId} {tBlk : BlockId} {tArgs : List VarId} {eBlk : BlockId} {eArgs : List VarId}
    {env : List Val} {P : Prop_}
    (h : A.logic.Entails P
      (if (envGet env cond).asBool then jump tBlk (envGetList env tArgs)
       else jump eBlk (envGetList env eArgs))) :
    A.logic.Entails P
      (wpTerm A .erased envCtx blkId jump post tailPost (.condBr cond tBlk tArgs eBlk eArgs) env) := by
  rw [wpTerm_condBr_erased_eq]
  exact h

/-- Step `Term.condBr` along the `true` branch in `.erased` mode. -/
theorem wpTerm_condBr_true_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {blkId : BlockId}
    {jump : BlockId → List Val → Prop_} {post tailPost : List Val → Prop_}
    {cond : VarId} {tBlk : BlockId} {tArgs : List VarId} {eBlk : BlockId} {eArgs : List VarId}
    {env : List Val} {P : Prop_}
    (hTrue : (envGet env cond).asBool = true)
    (h : A.logic.Entails P (jump tBlk (envGetList env tArgs))) :
    A.logic.Entails P
      (wpTerm A .erased envCtx blkId jump post tailPost (.condBr cond tBlk tArgs eBlk eArgs) env) := by
  rw [wpTerm_condBr_erased_eq, hTrue]
  exact h

/-- Step `Term.condBr` along the `false` branch in `.erased` mode. -/
theorem wpTerm_condBr_false_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {blkId : BlockId}
    {jump : BlockId → List Val → Prop_} {post tailPost : List Val → Prop_}
    {cond : VarId} {tBlk : BlockId} {tArgs : List VarId} {eBlk : BlockId} {eArgs : List VarId}
    {env : List Val} {P : Prop_}
    (hFalse : (envGet env cond).asBool = false)
    (h : A.logic.Entails P (jump eBlk (envGetList env eArgs))) :
    A.logic.Entails P
      (wpTerm A .erased envCtx blkId jump post tailPost (.condBr cond tBlk tArgs eBlk eArgs) env) := by
  rw [wpTerm_condBr_erased_eq, hFalse]
  exact h

/-- Split `Term.condBr` in `.erased` mode into explicit `true` and `false` branch subgoals. -/
theorem wpTerm_condBr_split_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {blkId : BlockId}
    {jump : BlockId → List Val → Prop_} {post tailPost : List Val → Prop_}
    {cond : VarId} {tBlk : BlockId} {tArgs : List VarId} {eBlk : BlockId} {eArgs : List VarId}
    {env : List Val} {P : Prop_}
    (hT : (envGet env cond).asBool = true → A.logic.Entails P (jump tBlk (envGetList env tArgs)))
    (hF : (envGet env cond).asBool = false → A.logic.Entails P (jump eBlk (envGetList env eArgs))) :
    A.logic.Entails P
      (wpTerm A .erased envCtx blkId jump post tailPost (.condBr cond tBlk tArgs eBlk eArgs) env) := by
  rw [wpTerm_condBr_erased_eq]
  cases hc : (envGet env cond).asBool with
  | true => exact hT hc
  | false => exact hF hc

/-- Step `Term.switch` to a matching arm in `.erased` mode. -/
theorem wpTerm_switch_arm_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {blkId : BlockId}
    {jump : BlockId → List Val → Prop_} {post tailPost : List Val → Prop_}
    {scrut : VarId} {arms : List (BlockId × List VarId)}
    {defTgt : Option (BlockId × List VarId)} {env : List Val}
    {tgt : BlockId} {armArgs : List VarId} {P : Prop_}
    (hArm : arms[(envGet env scrut).asNat]? = some (tgt, armArgs))
    (h : A.logic.Entails P (jump tgt (envGetList env armArgs))) :
    A.logic.Entails P
      (wpTerm A .erased envCtx blkId jump post tailPost (.switch scrut arms defTgt) env) := by
  rw [wpTerm_switch_arm_erased_eq A envCtx blkId jump post tailPost scrut arms defTgt env tgt armArgs hArm]
  exact h

/-- Step `Term.switch` to its default arm in `.erased` mode. -/
theorem wpTerm_switch_default_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {blkId : BlockId}
    {jump : BlockId → List Val → Prop_} {post tailPost : List Val → Prop_}
    {scrut : VarId} {arms : List (BlockId × List VarId)}
    {defBlk : BlockId} {defArgs : List VarId} {env : List Val} {P : Prop_}
    (hNone : arms[(envGet env scrut).asNat]? = none)
    (h : A.logic.Entails P (jump defBlk (envGetList env defArgs))) :
    A.logic.Entails P
      (wpTerm A .erased envCtx blkId jump post tailPost (.switch scrut arms (some (defBlk, defArgs))) env) := by
  rw [wpTerm_switch_default_erased_eq A envCtx blkId jump post tailPost scrut arms defBlk defArgs env hNone]
  exact h

/-- Step a direct `Term.tailCall` in `.erased` mode. -/
theorem wpTerm_tailCall_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {blkId : BlockId}
    {jump : BlockId → List Val → Prop_} {post tailPost : List Val → Prop_}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {env : List Val}
    {spec : V4CallSpec Prop_} {P F : Prop_}
    (hCall : A.hasCall envCtx sym cc spec)
    (hPre : A.logic.Entails P (A.logic.sepConj (spec.pre (envGetList env argVars)) F))
    (hCont : ∀ retVals : List Val,
      A.logic.Entails (A.logic.sepConj (spec.post (envGetList env argVars) retVals) F) (tailPost retVals)) :
    A.logic.Entails P
      (wpTerm A .erased envCtx blkId jump post tailPost (.tailCall sym cc argVars) env) := by
  letI : IpmLogic Prop_ := A.logic
  simp only [wpTerm]
  refine A.logic.entails_trans hPre ?_
  refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ spec)
  refine A.logic.pure_sepConj_intro_left hCall ?_
  refine IpmLogic.sepConj_mono_right (spec.pre (envGetList env argVars)) ?_
  refine A.logic.sepForallT_intro fun retVals => A.logic.sepImp_intro ?_
  rw [A.logic.sepConj_comm]
  exact hCont retVals

/-- Step an indirect `Term.tailCallInd` in `.erased` mode (collapsing `.indTarget` leakage). -/
theorem wpTerm_tailCallInd_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {blkId : BlockId}
    {jump : BlockId → List Val → Prop_} {post tailPost : List Val → Prop_}
    {target : VarId} {cc : CallConvId} {argVars : List VarId} {env : List Val}
    {tgt : BitVec 64} {spec : V4CallSpec Prop_} {P F : Prop_}
    (hTgt : (envGet env target).as64 = tgt)
    (hCall : A.hasCallInd envCtx tgt cc spec)
    (hPre : A.logic.Entails P (A.logic.sepConj (spec.pre (envGetList env argVars)) F))
    (hCont : ∀ retVals : List Val,
      A.logic.Entails (A.logic.sepConj (spec.post (envGetList env argVars) retVals) F) (tailPost retVals)) :
    A.logic.Entails P
      (wpTerm A .erased envCtx blkId jump post tailPost (.tailCallInd target cc argVars) env) := by
  letI : IpmLogic Prop_ := A.logic
  rw [wpTerm_tailCallInd_erased_eq]
  subst hTgt
  refine A.logic.entails_trans hPre ?_
  refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ spec)
  refine A.logic.pure_sepConj_intro_left hCall ?_
  refine IpmLogic.sepConj_mono_right (spec.pre (envGetList env argVars)) ?_
  refine A.logic.sepForallT_intro fun retVals => A.logic.sepImp_intro ?_
  rw [A.logic.sepConj_comm]
  exact hCont retVals

/-- Close `Term.unreachable` from a pure `False` proof in the Lean context. -/
theorem wpTerm_unreachable_of_false {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {blkId : BlockId}
    {jump : BlockId → List Val → Prop_} {post tailPost : List Val → Prop_}
    {env : List Val} {P : Prop_} (hFalse : False) :
    A.logic.Entails P (wpTerm A .erased envCtx blkId jump post tailPost .unreachable env) :=
  hFalse.elim

/-! ## 4. Erased Memory Load / Store / Slice / Atomic / `bupd`-Store Rules -/

/-- Exact-width `.erased` `Op.load` step over `L.ptsTo a dq bs ∗ F`. -/
theorem wpOps_load_ptsTo_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → Prop_}
    {a : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {F : Prop_}
    (hAddr : (envGet env addrVar).as64 = a)
    (hLen : bs.length = w.bytes)
    (hCont : A.logic.Entails (A.logic.sepConj (A.logic.ptsTo a dq bs) F)
      (wpOps A .erased envCtx cfg ab onExit rest (Val.decodeLE w bs :: env) k)) :
    A.logic.Entails (A.logic.sepConj (A.logic.ptsTo a dq bs) F)
      (wpOps A .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k) := by
  letI : IpmLogic Prop_ := A.logic
  subst hAddr
  simp only [wpOps]
  have hIntro := wpOp_load_intro A .erased envCtx cfg ab onExit w addrVar env
    (fun env' => wpOps A .erased envCtx cfg ab onExit rest env' k) dq bs hLen (P := F)
    (by rw [A.logic.sepConj_comm]; exact hCont)
  rw [A.emitLeak_erased, A.logic.emp_sepConj] at hIntro
  exact hIntro

/-- Pulled exact-width `.erased` `Op.load` step (pulls `ptsTo` from any position in `P`). -/
theorem wpOps_load_ptsTo_pulled_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → Prop_}
    {P Aatom F : Prop_} {a : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hPull : P = A.logic.sepConj Aatom F)
    (hEq : Aatom = A.logic.ptsTo a dq bs)
    (hAddr : (envGet env addrVar).as64 = a)
    (hLen : bs.length = w.bytes)
    (hCont : A.logic.Entails P
      (wpOps A .erased envCtx cfg ab onExit rest (Val.decodeLE w bs :: env) k)) :
    A.logic.Entails P
      (wpOps A .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k) := by
  rw [hPull, hEq] at hCont ⊢
  exact wpOps_load_ptsTo_erased hAddr hLen hCont

/-- Sub-slice `.erased` `Op.load` step at `base + BitVec.ofNat 64 idx` inside `L.ptsTo base dq bs`. -/
theorem wpOps_load_slice_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → Prop_}
    {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {idx : Nat} {F : Prop_}
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 idx)
    (hBnd : idx + w.bytes ≤ bs.length)
    (hCont : A.logic.Entails (A.logic.sepConj (A.logic.ptsTo base dq bs) F)
      (wpOps A .erased envCtx cfg ab onExit rest
        (Val.decodeLE w ((bs.drop idx).take w.bytes) :: env) k)) :
    A.logic.Entails (A.logic.sepConj (A.logic.ptsTo base dq bs) F)
      (wpOps A .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k) := by
  letI : IpmLogic Prop_ := A.logic
  have hSlice := AtomSep.IPM.ptsTo_slice_ro (L := A.logic) idx w.bytes (base := base) (dq := dq) (bs := bs) hBnd
  have hLen : ((bs.drop idx).take w.bytes).length = w.bytes := by
    simp only [List.length_take, List.length_drop]
    omega
  refine A.logic.entails_trans (A.logic.sepConj_mono hSlice (A.logic.entails_refl F)) ?_
  rw [A.logic.sepConj_assoc]
  refine wpOps_load_ptsTo_erased hAddr hLen ?_
  rw [← A.logic.sepConj_assoc]
  exact A.logic.entails_trans
    (A.logic.sepConj_mono (IpmLogic.sepImp_mp_symm _ _) (A.logic.entails_refl F)) hCont

/-- Pulled sub-slice `.erased` `Op.load` step from any position in `P`. -/
theorem wpOps_load_slice_pulled_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {w : MemW} {addrVar : VarId} {rest : List Op} {env : List Val} {k : List Val → Prop_}
    {P F : Prop_} {base : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {idx : Nat}
    (hPull : P = A.logic.sepConj (A.logic.ptsTo base dq bs) F)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 idx)
    (hBnd : idx + w.bytes ≤ bs.length)
    (hCont : A.logic.Entails P
      (wpOps A .erased envCtx cfg ab onExit rest
        (Val.decodeLE w ((bs.drop idx).take w.bytes) :: env) k)) :
    A.logic.Entails P
      (wpOps A .erased envCtx cfg ab onExit (.load w addrVar :: rest) env k) := by
  rw [hPull] at hCont ⊢
  exact wpOps_load_slice_erased hAddr hBnd hCont

/-- Exact-width `.erased` `Op.loadAtm` step over `L.ptsTo a dq bs ∗ F`. -/
theorem wpOps_loadAtm_ptsTo_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {w : MemW} {ord : AtomOrd} {addrVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → Prop_} {a : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {F : Prop_}
    (hAddr : (envGet env addrVar).as64 = a)
    (hLen : bs.length = w.bytes)
    (hCont : A.logic.Entails (A.logic.sepConj (A.logic.ptsTo a dq bs) F)
      (wpOps A .erased envCtx cfg ab onExit rest (Val.decodeLE w bs :: env) k)) :
    A.logic.Entails (A.logic.sepConj (A.logic.ptsTo a dq bs) F)
      (wpOps A .erased envCtx cfg ab onExit (.loadAtm w ord addrVar :: rest) env k) := by
  letI : IpmLogic Prop_ := A.logic
  subst hAddr
  simp only [wpOps]
  rw [wpOp_loadAtm_erased_eq]
  refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ dq)
  refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ bs)
  refine A.logic.pure_sepConj_intro_left hLen ?_
  refine IpmLogic.sepConj_mono_right (A.logic.ptsTo (envGet env addrVar).as64 dq bs) ?_
  refine A.logic.sepImp_intro ?_
  rw [A.logic.sepConj_comm]
  exact hCont

/-- Pulled exact-width `.erased` `Op.loadAtm` step. -/
theorem wpOps_loadAtm_ptsTo_pulled_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {w : MemW} {ord : AtomOrd} {addrVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → Prop_} {P Aatom F : Prop_} {a : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)}
    (hPull : P = A.logic.sepConj Aatom F)
    (hEq : Aatom = A.logic.ptsTo a dq bs)
    (hAddr : (envGet env addrVar).as64 = a)
    (hLen : bs.length = w.bytes)
    (hCont : A.logic.Entails P
      (wpOps A .erased envCtx cfg ab onExit rest (Val.decodeLE w bs :: env) k)) :
    A.logic.Entails P
      (wpOps A .erased envCtx cfg ab onExit (.loadAtm w ord addrVar :: rest) env k) := by
  rw [hPull, hEq] at hCont ⊢
  exact wpOps_loadAtm_ptsTo_erased hAddr hLen hCont

/-- Exact-width `.erased` `Op.store` step over initialized `L.ptsTo a .full oldBs ∗ F`. -/
theorem wpOps_store_full_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → Prop_}
    {a : BitVec 64} {oldBs : List (BitVec 8)} {F : Prop_}
    (hAddr : (envGet env addrVar).as64 = a)
    (hLen : oldBs.length = w.bytes)
    (hCont : A.logic.Entails
      (A.logic.sepConj (A.logic.ptsTo a .full (Val.encodeLE w (envGet env valVar))) F)
      (wpOps A .erased envCtx cfg ab onExit rest env k)) :
    A.logic.Entails (A.logic.sepConj (A.logic.ptsTo a .full oldBs) F)
      (wpOps A .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k) := by
  letI : IpmLogic Prop_ := A.logic
  subst hAddr
  simp only [wpOps]
  have hIntro := wpOp_store_intro_full A .erased envCtx cfg ab onExit w addrVar valVar env
    (fun env' => wpOps A .erased envCtx cfg ab onExit rest env' k) oldBs hLen (P := F)
    (by rw [A.logic.sepConj_comm]; exact hCont)
  rw [A.emitLeak_erased, A.logic.emp_sepConj] at hIntro
  exact hIntro

/-- Pulled exact-width `.erased` `Op.store` step over initialized `ptsTo` (or scalar `ptsToU*`). -/
theorem wpOps_store_full_pulled_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → Prop_}
    {P Aatom F : Prop_} {a : BitVec 64} {oldBs : List (BitVec 8)}
    (hPull : P = A.logic.sepConj Aatom F)
    (hEq : Aatom = A.logic.ptsTo a .full oldBs)
    (hAddr : (envGet env addrVar).as64 = a)
    (hLen : oldBs.length = w.bytes)
    (hCont : A.logic.Entails
      (A.logic.sepConj (A.logic.ptsTo a .full (Val.encodeLE w (envGet env valVar))) F)
      (wpOps A .erased envCtx cfg ab onExit rest env k)) :
    A.logic.Entails P
      (wpOps A .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k) := by
  rw [hPull, hEq]
  exact wpOps_store_full_erased hAddr hLen hCont

/-- Exact-width `.erased` `Op.store` step over uninitialized `L.ptsToUninit a w.bytes ∗ F`. -/
theorem wpOps_store_uninit_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → Prop_}
    {a : BitVec 64} {F : Prop_}
    (hAddr : (envGet env addrVar).as64 = a)
    (hCont : A.logic.Entails
      (A.logic.sepConj (A.logic.ptsTo a .full (Val.encodeLE w (envGet env valVar))) F)
      (wpOps A .erased envCtx cfg ab onExit rest env k)) :
    A.logic.Entails (A.logic.sepConj (A.logic.ptsToUninit a w.bytes) F)
      (wpOps A .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k) := by
  letI : IpmLogic Prop_ := A.logic
  subst hAddr
  simp only [wpOps]
  have hIntro := wpOp_store_intro_uninit A .erased envCtx cfg ab onExit w addrVar valVar env
    (fun env' => wpOps A .erased envCtx cfg ab onExit rest env' k) (P := F)
    (by rw [A.logic.sepConj_comm]; exact hCont)
  rw [A.emitLeak_erased, A.logic.emp_sepConj] at hIntro
  exact hIntro

/-- Pulled exact-width `.erased` `Op.store` step over `L.ptsToUninit a w.bytes`. -/
theorem wpOps_store_uninit_pulled_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → Prop_}
    {P F : Prop_} {a : BitVec 64}
    (hPull : P = A.logic.sepConj (A.logic.ptsToUninit a w.bytes) F)
    (hAddr : (envGet env addrVar).as64 = a)
    (hCont : A.logic.Entails
      (A.logic.sepConj (A.logic.ptsTo a .full (Val.encodeLE w (envGet env valVar))) F)
      (wpOps A .erased envCtx cfg ab onExit rest env k)) :
    A.logic.Entails P
      (wpOps A .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k) := by
  rw [hPull]
  exact wpOps_store_uninit_erased hAddr hCont

/-- `.erased` `Op.store` step at the start of a larger `L.ptsToUninit base total` (`w.bytes ≤ total`),
auto-splitting off the trailing `total - w.bytes` uninitialized slice into the frame. -/
theorem wpOps_store_uninit_prefix_pulled_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → Prop_}
    {P F : Prop_} {base : BitVec 64} {total : Nat}
    (hPull : P = A.logic.sepConj (A.logic.ptsToUninit base total) F)
    (hAddr : (envGet env addrVar).as64 = base)
    (hLe : w.bytes ≤ total)
    (hCont : A.logic.Entails
      (A.logic.sepConj (A.logic.ptsTo base .full (Val.encodeLE w (envGet env valVar)))
        (A.logic.sepConj (A.logic.ptsToUninit (base + BitVec.ofNat 64 w.bytes) (total - w.bytes)) F))
      (wpOps A .erased envCtx cfg ab onExit rest env k)) :
    A.logic.Entails P
      (wpOps A .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k) := by
  letI : IpmLogic Prop_ := A.logic
  have hSplit := sepConj_pull_uninit_prefix (L := A.logic) hPull hLe
  exact A.logic.entails_trans hSplit (wpOps_store_uninit_erased hAddr hCont)

/-- `.erased` `Op.store` step at offset `off` inside a larger `L.ptsToUninit base total`
(`off + w.bytes ≤ total`), auto-splitting the uninitialized region into leading `[0, off)`, written
`[off, off + w.bytes)`, and trailing `[off + w.bytes, total)` pieces. -/
theorem wpOps_store_uninit_subslice_pulled_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → Prop_}
    {P F : Prop_} {base : BitVec 64} {total off : Nat}
    (hPull : P = A.logic.sepConj (A.logic.ptsToUninit base total) F)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 off)
    (hBnd : off + w.bytes ≤ total)
    (hCont : A.logic.Entails
      (A.logic.sepConj (A.logic.ptsToUninit base off)
        (A.logic.sepConj (A.logic.ptsTo (base + BitVec.ofNat 64 off) .full (Val.encodeLE w (envGet env valVar)))
          (A.logic.sepConj
            (A.logic.ptsToUninit (base + BitVec.ofNat 64 (off + w.bytes)) (total - (off + w.bytes))) F)))
      (wpOps A .erased envCtx cfg ab onExit rest env k)) :
    A.logic.Entails P
      (wpOps A .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k) := by
  letI : IpmLogic Prop_ := A.logic
  have hLe1 : off ≤ total := Nat.le_trans (Nat.le_add_right _ _) hBnd
  have hLe2 : w.bytes ≤ total - off := Nat.le_sub_of_add_le' hBnd
  rw [hPull]
  refine A.logic.entails_trans
    (A.logic.sepConj_mono (AtomSep.IPM.ptsToUninit_slice0 (L := A.logic) off hLe1) (A.logic.entails_refl F)) ?_
  rw [A.logic.sepConj_assoc]
  refine A.logic.entails_trans
    (A.logic.sepConj_mono (A.logic.entails_refl _)
      (A.logic.sepConj_mono (AtomSep.IPM.ptsToUninit_slice0 (L := A.logic) w.bytes hLe2) (A.logic.entails_refl F))) ?_
  have hAddrTail :
      (base + BitVec.ofNat 64 off) + BitVec.ofNat 64 w.bytes = base + BitVec.ofNat 64 (off + w.bytes) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have hSubTail : total - off - w.bytes = total - (off + w.bytes) := by omega
  rw [hAddrTail, hSubTail, A.logic.sepConj_assoc, IpmLogic.sepConj_left_comm]
  refine wpOps_store_uninit_erased hAddr ?_
  rw [IpmLogic.sepConj_left_comm]
  exact hCont

/-- In-place sub-slice `.erased` `Op.store` step at `base + BitVec.ofNat 64 idx` inside
`L.ptsTo base .full bs`. -/
theorem wpOps_store_slice_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → Prop_}
    {base : BitVec 64} {bs : List (BitVec 8)} {idx : Nat} {F : Prop_}
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 idx)
    (hBnd : idx + w.bytes ≤ bs.length)
    (hCont : A.logic.Entails
      (A.logic.sepConj
        (A.logic.ptsTo base .full
          (bs.take idx ++ Val.encodeLE w (envGet env valVar) ++ bs.drop (idx + w.bytes))) F)
      (wpOps A .erased envCtx cfg ab onExit rest env k)) :
    A.logic.Entails (A.logic.sepConj (A.logic.ptsTo base .full bs) F)
      (wpOps A .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k) := by
  letI : IpmLogic Prop_ := A.logic
  have hSlice := AtomSep.IPM.ptsTo_slice (L := A.logic) idx w.bytes (base := base) (bs := bs) hBnd
  have hLenOld : ((bs.drop idx).take w.bytes).length = w.bytes := by
    simp only [List.length_take, List.length_drop]
    omega
  refine A.logic.entails_trans (A.logic.sepConj_mono hSlice (A.logic.entails_refl F)) ?_
  rw [A.logic.sepConj_assoc]
  refine wpOps_store_full_erased hAddr hLenOld ?_
  rw [← A.logic.sepConj_assoc]
  refine A.logic.entails_trans
    (A.logic.sepConj_mono ?_ (A.logic.entails_refl F)) hCont
  let newBs := Val.encodeLE w (envGet env valVar)
  have hNewLen : newBs.length = w.bytes := Val.encodeLE_length w _
  refine A.logic.entails_trans
    (A.logic.sepConj_mono (A.logic.entails_refl _) (A.logic.sepForallT_elim _ newBs)) ?_
  have hStep1 : A.logic.Entails
      (A.logic.sepImp (A.logic.pure (newBs.length = w.bytes))
        (A.logic.sepImp (A.logic.ptsTo (base + BitVec.ofNat 64 idx) .full newBs)
          (A.logic.ptsTo base .full (bs.take idx ++ newBs ++ bs.drop (idx + w.bytes)))))
      (A.logic.sepImp (A.logic.ptsTo (base + BitVec.ofNat 64 idx) .full newBs)
        (A.logic.ptsTo base .full (bs.take idx ++ newBs ++ bs.drop (idx + w.bytes)))) := by
    have hPure : A.logic.Entails
        (A.logic.sepImp (A.logic.pure (newBs.length = w.bytes))
          (A.logic.sepImp (A.logic.ptsTo (base + BitVec.ofNat 64 idx) .full newBs)
            (A.logic.ptsTo base .full (bs.take idx ++ newBs ++ bs.drop (idx + w.bytes)))))
        (A.logic.sepConj
          (A.logic.sepImp (A.logic.pure (newBs.length = w.bytes))
            (A.logic.sepImp (A.logic.ptsTo (base + BitVec.ofNat 64 idx) .full newBs)
              (A.logic.ptsTo base .full (bs.take idx ++ newBs ++ bs.drop (idx + w.bytes)))))
          (A.logic.pure (newBs.length = w.bytes))) := by
      rw [A.logic.sepConj_comm]
      exact A.logic.pure_sepConj_intro_left hNewLen (A.logic.entails_refl _)
    exact A.logic.entails_trans hPure (IpmLogic.sepImp_mp _ _)
  exact A.logic.entails_trans
    (A.logic.sepConj_mono (A.logic.entails_refl _) hStep1)
    (IpmLogic.sepImp_mp_symm _ _)

/-- Pulled sub-slice `.erased` `Op.store` step from any position in `P`. -/
theorem wpOps_store_slice_pulled_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → Prop_}
    {P F : Prop_} {base : BitVec 64} {bs : List (BitVec 8)} {idx : Nat}
    (hPull : P = A.logic.sepConj (A.logic.ptsTo base .full bs) F)
    (hAddr : (envGet env addrVar).as64 = base + BitVec.ofNat 64 idx)
    (hBnd : idx + w.bytes ≤ bs.length)
    (hCont : A.logic.Entails
      (A.logic.sepConj
        (A.logic.ptsTo base .full
          (bs.take idx ++ Val.encodeLE w (envGet env valVar) ++ bs.drop (idx + w.bytes))) F)
      (wpOps A .erased envCtx cfg ab onExit rest env k)) :
    A.logic.Entails P
      (wpOps A .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k) := by
  rw [hPull]
  exact wpOps_store_slice_erased hAddr hBnd hCont

/-- General `|==>` `.erased` `Op.store` rule for overlapping/mixed initialized + uninitialized
writes: reclaims `P` into `|==> (ptsToUninit a w.bytes ∗ F)` and performs the store. -/
theorem wpOps_store_bupd_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → Prop_}
    {a : BitVec 64} {P F : Prop_}
    (hAddr : (envGet env addrVar).as64 = a)
    (hBupd : A.logic.Entails P (A.logic.bupd (A.logic.sepConj (A.logic.ptsToUninit a w.bytes) F)))
    (hCont : A.logic.Entails
      (A.logic.sepConj (A.logic.ptsTo a .full (Val.encodeLE w (envGet env valVar))) F)
      (wpOps A .erased envCtx cfg ab onExit rest env k)) :
    A.logic.Entails P
      (wpOps A .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k) := by
  letI : IpmLogic Prop_ := A.logic
  subst hAddr
  simp only [wpOps]
  have hIntro := wpOp_store_bupd_intro A .erased envCtx cfg ab onExit w addrVar valVar env
    (fun env' => wpOps A .erased envCtx cfg ab onExit rest env' k) (P := P) ?_
  · rw [A.emitLeak_erased, A.logic.emp_sepConj] at hIntro
    exact hIntro
  · refine A.logic.entails_trans hBupd (A.logic.bupd_mono ?_)
    refine A.logic.sepConj_mono (A.logic.sepOr_intro_left _ _) ?_
    refine A.logic.sepImp_intro ?_
    rw [A.logic.sepConj_comm]
    exact hCont

/-- Entailment-split `|==>` overlapping `.erased` `Op.store` rule (also supports auto-splitting
an overshooting trailing `ptsToUninit` chunk). -/
theorem wpOps_store_bupd_entails_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → Prop_}
    {P C F : Prop_} {a : BitVec 64}
    (hSplit : A.logic.Entails P (A.logic.sepConj C F))
    (hAddr : (envGet env addrVar).as64 = a)
    (hRec : A.logic.Entails C (A.logic.bupd (A.logic.ptsToUninit a w.bytes)))
    (hCont : A.logic.Entails
      (A.logic.sepConj (A.logic.ptsTo a .full (Val.encodeLE w (envGet env valVar))) F)
      (wpOps A .erased envCtx cfg ab onExit rest env k)) :
    A.logic.Entails P
      (wpOps A .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k) := by
  letI : IpmLogic Prop_ := A.logic
  refine wpOps_store_bupd_erased hAddr ?_ hCont
  exact A.logic.entails_trans hSplit
    (A.logic.entails_trans (A.logic.sepConj_mono hRec (A.logic.bupd_intro F)) (A.logic.bupd_sepConj _ _))

/-- Pulled `|==>` overlapping `.erased` `Op.store` rule pairing `buildContiguousReclaim?` with
`wpOps_store_bupd_erased`. -/
theorem wpOps_store_bupd_pulled_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → Prop_}
    {P C F : Prop_} {a : BitVec 64}
    (hPull : P = A.logic.sepConj C F)
    (hAddr : (envGet env addrVar).as64 = a)
    (hRec : A.logic.Entails C (A.logic.bupd (A.logic.ptsToUninit a w.bytes)))
    (hCont : A.logic.Entails
      (A.logic.sepConj (A.logic.ptsTo a .full (Val.encodeLE w (envGet env valVar))) F)
      (wpOps A .erased envCtx cfg ab onExit rest env k)) :
    A.logic.Entails P
      (wpOps A .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k) := by
  letI : IpmLogic Prop_ := A.logic
  refine wpOps_store_bupd_erased hAddr ?_ hCont
  rw [hPull]
  exact A.logic.entails_trans (A.logic.sepConj_mono hRec (A.logic.bupd_intro F)) (A.logic.bupd_sepConj _ _)

/-- Explicit helper for overlapping uninitialized-prefix + initialized-suffix `.erased` stores. -/
theorem wpOps_store_uninit_ptsTo_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → Prop_}
    {a : BitVec 64} {m n : Nat} {oldBs : List (BitVec 8)} {F : Prop_}
    (hAddr : (envGet env addrVar).as64 = a)
    (hSum : m + n = w.bytes)
    (hLen : oldBs.length = n)
    (hCont : A.logic.Entails
      (A.logic.sepConj (A.logic.ptsTo a .full (Val.encodeLE w (envGet env valVar))) F)
      (wpOps A .erased envCtx cfg ab onExit rest env k)) :
    A.logic.Entails
      (A.logic.sepConj (A.logic.ptsToUninit a m)
        (A.logic.sepConj (A.logic.ptsTo (a + BitVec.ofNat 64 m) .full oldBs) F))
      (wpOps A .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k) := by
  letI : IpmLogic Prop_ := A.logic
  rw [← A.logic.sepConj_assoc]
  refine wpOps_store_bupd_pulled_erased rfl hAddr ?_ hCont
  exact bupd_reclaim_merge (bupd_reclaim_uninit a m) (bupd_reclaim_ptsTo_len _ oldBs n hLen) rfl hSum

/-- Explicit helper for overlapping initialized-prefix + uninitialized-suffix `.erased` stores. -/
theorem wpOps_store_ptsTo_uninit_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val} {k : List Val → Prop_}
    {a : BitVec 64} {m n : Nat} {oldBs : List (BitVec 8)} {F : Prop_}
    (hAddr : (envGet env addrVar).as64 = a)
    (hSum : m + n = w.bytes)
    (hLen : oldBs.length = m)
    (hCont : A.logic.Entails
      (A.logic.sepConj (A.logic.ptsTo a .full (Val.encodeLE w (envGet env valVar))) F)
      (wpOps A .erased envCtx cfg ab onExit rest env k)) :
    A.logic.Entails
      (A.logic.sepConj (A.logic.ptsTo a .full oldBs)
        (A.logic.sepConj (A.logic.ptsToUninit (a + BitVec.ofNat 64 m) n) F))
      (wpOps A .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k) := by
  letI : IpmLogic Prop_ := A.logic
  rw [← A.logic.sepConj_assoc]
  refine wpOps_store_bupd_pulled_erased rfl hAddr ?_ hCont
  exact bupd_reclaim_merge (bupd_reclaim_ptsTo_len a oldBs m hLen) (bupd_reclaim_uninit _ n) rfl hSum

/-- Exact-width `.erased` `Op.storeAtm` step over initialized `L.ptsTo a .full oldBs ∗ F`. -/
theorem wpOps_storeAtm_full_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {w : MemW} {ord : AtomOrd} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → Prop_} {a : BitVec 64} {oldBs : List (BitVec 8)} {F : Prop_}
    (hAddr : (envGet env addrVar).as64 = a)
    (hLen : oldBs.length = w.bytes)
    (hCont : A.logic.Entails
      (A.logic.sepConj (A.logic.ptsTo a .full (Val.encodeLE w (envGet env valVar))) F)
      (wpOps A .erased envCtx cfg ab onExit rest env k)) :
    A.logic.Entails (A.logic.sepConj (A.logic.ptsTo a .full oldBs) F)
      (wpOps A .erased envCtx cfg ab onExit (.storeAtm w ord addrVar valVar :: rest) env k) := by
  letI : IpmLogic Prop_ := A.logic
  subst hAddr
  simp only [wpOps]
  rw [wpOp_storeAtm_erased_eq]
  refine A.logic.entails_trans ?_ (A.logic.bupd_intro _)
  refine A.logic.sepConj_mono ?_ ?_
  · refine A.logic.entails_trans ?_ (A.logic.sepOr_intro_right _ _)
    refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ oldBs)
    exact A.logic.pure_sepConj_intro_left hLen (A.logic.entails_refl _)
  · refine A.logic.sepImp_intro ?_
    rw [A.logic.sepConj_comm]
    exact hCont

/-- Exact-width `.erased` `Op.storeAtm` step over uninitialized `L.ptsToUninit a w.bytes ∗ F`. -/
theorem wpOps_storeAtm_uninit_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {w : MemW} {ord : AtomOrd} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → Prop_} {a : BitVec 64} {F : Prop_}
    (hAddr : (envGet env addrVar).as64 = a)
    (hCont : A.logic.Entails
      (A.logic.sepConj (A.logic.ptsTo a .full (Val.encodeLE w (envGet env valVar))) F)
      (wpOps A .erased envCtx cfg ab onExit rest env k)) :
    A.logic.Entails (A.logic.sepConj (A.logic.ptsToUninit a w.bytes) F)
      (wpOps A .erased envCtx cfg ab onExit (.storeAtm w ord addrVar valVar :: rest) env k) := by
  letI : IpmLogic Prop_ := A.logic
  subst hAddr
  simp only [wpOps]
  rw [wpOp_storeAtm_erased_eq]
  refine A.logic.entails_trans ?_ (A.logic.bupd_intro _)
  refine A.logic.sepConj_mono (A.logic.sepOr_intro_left _ _) ?_
  refine A.logic.sepImp_intro ?_
  rw [A.logic.sepConj_comm]
  exact hCont

/-- Pulled `.erased` `Op.storeAtm` step over initialized `ptsTo`. -/
theorem wpOps_storeAtm_full_pulled_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {w : MemW} {ord : AtomOrd} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → Prop_} {P Aatom F : Prop_} {a : BitVec 64} {oldBs : List (BitVec 8)}
    (hPull : P = A.logic.sepConj Aatom F)
    (hEq : Aatom = A.logic.ptsTo a .full oldBs)
    (hAddr : (envGet env addrVar).as64 = a)
    (hLen : oldBs.length = w.bytes)
    (hCont : A.logic.Entails
      (A.logic.sepConj (A.logic.ptsTo a .full (Val.encodeLE w (envGet env valVar))) F)
      (wpOps A .erased envCtx cfg ab onExit rest env k)) :
    A.logic.Entails P
      (wpOps A .erased envCtx cfg ab onExit (.storeAtm w ord addrVar valVar :: rest) env k) := by
  rw [hPull, hEq]
  exact wpOps_storeAtm_full_erased hAddr hLen hCont

/-- Pulled `.erased` `Op.storeAtm` step over uninitialized `ptsToUninit`. -/
theorem wpOps_storeAtm_uninit_pulled_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {w : MemW} {ord : AtomOrd} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → Prop_} {P F : Prop_} {a : BitVec 64}
    (hPull : P = A.logic.sepConj (A.logic.ptsToUninit a w.bytes) F)
    (hAddr : (envGet env addrVar).as64 = a)
    (hCont : A.logic.Entails
      (A.logic.sepConj (A.logic.ptsTo a .full (Val.encodeLE w (envGet env valVar))) F)
      (wpOps A .erased envCtx cfg ab onExit rest env k)) :
    A.logic.Entails P
      (wpOps A .erased envCtx cfg ab onExit (.storeAtm w ord addrVar valVar :: rest) env k) := by
  rw [hPull]
  exact wpOps_storeAtm_uninit_erased hAddr hCont

/-! ## 5. Arity-Specialized `.erased` Call Stepping Rules -/

/-- Direct 0-return `.erased` call rule (eliminates non-empty `rets` via `hPostNonNil`). -/
theorem wpOps_call_void_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → Prop_} {P F postBody : Prop_} {spec : V4CallSpec Prop_}
    (hCall : A.hasCall envCtx sym cc spec)
    (hPre : A.logic.Entails P (A.logic.sepConj (spec.pre (envGetList env argVars)) F))
    (hPost : A.logic.Entails (spec.post (envGetList env argVars) []) postBody)
    (hPostNonNil : ∀ r rs, A.logic.Entails (spec.post (envGetList env argVars) (r :: rs)) (A.logic.pure False))
    (hCont : A.logic.Entails (A.logic.sepConj postBody F)
      (wpOps A .erased envCtx cfg ab onExit rest env k)) :
    A.logic.Entails P (wpOps A .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k) := by
  letI : IpmLogic Prop_ := A.logic
  refine wpOps_call_erased_rule A envCtx cfg ab onExit hCall hPre fun rets => ?_
  cases rets with
  | nil =>
    exact A.logic.entails_trans (A.logic.sepConj_mono hPost (A.logic.entails_refl F)) hCont
  | cons r rs =>
    refine A.logic.entails_trans (A.logic.sepConj_mono (hPostNonNil r rs) (A.logic.entails_refl F)) ?_
    exact A.logic.pure_sepConj_elim_left False.elim

/-- Direct 1-return `.erased` call rule (pushes `r :: env`). -/
theorem wpOps_call_ret1_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → Prop_} {P F : Prop_} {spec : V4CallSpec Prop_}
    {postBody : Val → Prop_}
    (hCall : A.hasCall envCtx sym cc spec)
    (hPre : A.logic.Entails P (A.logic.sepConj (spec.pre (envGetList env argVars)) F))
    (hPost : ∀ r : Val, A.logic.Entails (spec.post (envGetList env argVars) [r]) (postBody r))
    (hPostOther : ∀ rets : List Val, (∀ r : Val, rets ≠ [r]) →
      A.logic.Entails (spec.post (envGetList env argVars) rets) (A.logic.pure False))
    (hCont : ∀ r : Val, A.logic.Entails (A.logic.sepConj (postBody r) F)
      (wpOps A .erased envCtx cfg ab onExit rest (r :: env) k)) :
    A.logic.Entails P (wpOps A .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k) := by
  letI : IpmLogic Prop_ := A.logic
  refine wpOps_call_erased_rule A envCtx cfg ab onExit hCall hPre fun rets => ?_
  cases rets with
  | nil =>
    refine A.logic.entails_trans
      (A.logic.sepConj_mono (hPostOther [] (fun _ h => nomatch h)) (A.logic.entails_refl F)) ?_
    exact A.logic.pure_sepConj_elim_left False.elim
  | cons r rs =>
    cases rs with
    | nil =>
      exact A.logic.entails_trans (A.logic.sepConj_mono (hPost r) (A.logic.entails_refl F)) (hCont r)
    | cons r2 rs2 =>
      refine A.logic.entails_trans
        (A.logic.sepConj_mono (hPostOther (r :: r2 :: rs2) (fun _ h => nomatch h))
          (A.logic.entails_refl F)) ?_
      exact A.logic.pure_sepConj_elim_left False.elim

/-- Direct 1-`w64`-return `.erased` call rule (pushes `.int .w64 rv :: env`). -/
theorem wpOps_call_ret64_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {sym : SymId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → Prop_} {P F : Prop_} {spec : V4CallSpec Prop_}
    {postBody : BitVec 64 → Prop_}
    (hCall : A.hasCall envCtx sym cc spec)
    (hPre : A.logic.Entails P (A.logic.sepConj (spec.pre (envGetList env argVars)) F))
    (hPost : ∀ rv : BitVec 64,
      A.logic.Entails (spec.post (envGetList env argVars) [.int .w64 rv]) (postBody rv))
    (hPostOther : ∀ rets : List Val, (∀ rv : BitVec 64, rets ≠ [.int .w64 rv]) →
      A.logic.Entails (spec.post (envGetList env argVars) rets) (A.logic.pure False))
    (hCont : ∀ rv : BitVec 64, A.logic.Entails (A.logic.sepConj (postBody rv) F)
      (wpOps A .erased envCtx cfg ab onExit rest (.int .w64 rv :: env) k)) :
    A.logic.Entails P (wpOps A .erased envCtx cfg ab onExit (.call sym cc argVars :: rest) env k) := by
  letI : IpmLogic Prop_ := A.logic
  refine wpOps_call_erased_rule A envCtx cfg ab onExit hCall hPre fun rets => ?_
  by_cases h : ∃ rv : BitVec 64, rets = [.int .w64 rv]
  · obtain ⟨rv, rfl⟩ := h
    exact A.logic.entails_trans (A.logic.sepConj_mono (hPost rv) (A.logic.entails_refl F)) (hCont rv)
  · have hNe : ∀ rv : BitVec 64, rets ≠ [.int .w64 rv] := fun rv heq => h ⟨rv, heq⟩
    refine A.logic.entails_trans
      (A.logic.sepConj_mono (hPostOther rets hNe) (A.logic.entails_refl F)) ?_
    exact A.logic.pure_sepConj_elim_left False.elim

/-- Indirect 0-return `.erased` call rule. -/
theorem wpOps_callInd_void_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {target : VarId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → Prop_} {tgt : BitVec 64} {P F postBody : Prop_}
    {spec : V4CallSpec Prop_}
    (hTgt : (envGet env target).as64 = tgt)
    (hCall : A.hasCallInd envCtx tgt cc spec)
    (hPre : A.logic.Entails P (A.logic.sepConj (spec.pre (envGetList env argVars)) F))
    (hPost : A.logic.Entails (spec.post (envGetList env argVars) []) postBody)
    (hPostNonNil : ∀ r rs, A.logic.Entails (spec.post (envGetList env argVars) (r :: rs)) (A.logic.pure False))
    (hCont : A.logic.Entails (A.logic.sepConj postBody F)
      (wpOps A .erased envCtx cfg ab onExit rest env k)) :
    A.logic.Entails P (wpOps A .erased envCtx cfg ab onExit (.callInd target cc argVars :: rest) env k) := by
  letI : IpmLogic Prop_ := A.logic
  subst hTgt
  refine wpOps_callInd_erased_rule A envCtx cfg ab onExit hCall hPre fun rets => ?_
  cases rets with
  | nil =>
    exact A.logic.entails_trans (A.logic.sepConj_mono hPost (A.logic.entails_refl F)) hCont
  | cons r rs =>
    refine A.logic.entails_trans (A.logic.sepConj_mono (hPostNonNil r rs) (A.logic.entails_refl F)) ?_
    exact A.logic.pure_sepConj_elim_left False.elim

/-- Indirect 1-`w64`-return `.erased` call rule. -/
theorem wpOps_callInd_ret64_erased {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {target : VarId} {cc : CallConvId} {argVars : List VarId} {rest : List Op}
    {env : List Val} {k : List Val → Prop_} {tgt : BitVec 64} {P F : Prop_}
    {spec : V4CallSpec Prop_} {postBody : BitVec 64 → Prop_}
    (hTgt : (envGet env target).as64 = tgt)
    (hCall : A.hasCallInd envCtx tgt cc spec)
    (hPre : A.logic.Entails P (A.logic.sepConj (spec.pre (envGetList env argVars)) F))
    (hPost : ∀ rv : BitVec 64,
      A.logic.Entails (spec.post (envGetList env argVars) [.int .w64 rv]) (postBody rv))
    (hPostOther : ∀ rets : List Val, (∀ rv : BitVec 64, rets ≠ [.int .w64 rv]) →
      A.logic.Entails (spec.post (envGetList env argVars) rets) (A.logic.pure False))
    (hCont : ∀ rv : BitVec 64, A.logic.Entails (A.logic.sepConj (postBody rv) F)
      (wpOps A .erased envCtx cfg ab onExit rest (.int .w64 rv :: env) k)) :
    A.logic.Entails P (wpOps A .erased envCtx cfg ab onExit (.callInd target cc argVars :: rest) env k) := by
  letI : IpmLogic Prop_ := A.logic
  subst hTgt
  refine wpOps_callInd_erased_rule A envCtx cfg ab onExit hCall hPre fun rets => ?_
  by_cases h : ∃ rv : BitVec 64, rets = [.int .w64 rv]
  · obtain ⟨rv, rfl⟩ := h
    exact A.logic.entails_trans (A.logic.sepConj_mono (hPost rv) (A.logic.entails_refl F)) (hCont rv)
  · have hNe : ∀ rv : BitVec 64, rets ≠ [.int .w64 rv] := fun rv heq => h ⟨rv, heq⟩
    refine A.logic.entails_trans
      (A.logic.sepConj_mono (hPostOther rets hNe) (A.logic.entails_refl F)) ?_
    exact A.logic.pure_sepConj_elim_left False.elim

/-- Zero-offset `CorePureOp.allocaAddr` evaluation (`ab slot + 0 = ab slot`). -/
theorem evalCorePureOp_allocaAddr_zero (symAddr : SymId → BitVec 64)
    (ab : AllocaId → BitVec 64) (tls : BitVec 64) (slot : AllocaId) :
    evalCorePureOp symAddr ab tls (.allocaAddr slot 0) [] = .int .w64 (ab slot) := by
  simp [evalCorePureOp, BitVec.ofInt]

/-- Non-negative `CorePureOp.allocaAddr` evaluation (`BitVec.ofInt 64 (Int.ofNat n) = BitVec.ofNat 64 n`). -/
theorem evalCorePureOp_allocaAddr_ofNat (symAddr : SymId → BitVec 64)
    (ab : AllocaId → BitVec 64) (tls : BitVec 64) (slot : AllocaId) (n : Nat) :
    evalCorePureOp symAddr ab tls (.allocaAddr slot (Int.ofNat n)) [] =
      .int .w64 (ab slot + BitVec.ofNat 64 n) := by
  simp [evalCorePureOp]

/-- Zero-offset `CorePureOp.symAddr` evaluation (`symAddr sym + 0 = symAddr sym`). -/
theorem evalCorePureOp_symAddr_zero (symAddr : SymId → BitVec 64)
    (ab : AllocaId → BitVec 64) (tls : BitVec 64) (sym : SymId) :
    evalCorePureOp symAddr ab tls (.symAddr sym 0) [] = .int .w64 (symAddr sym) := by
  simp [evalCorePureOp, BitVec.ofInt]

/-- Non-negative `CorePureOp.symAddr` evaluation (`BitVec.ofInt 64 (Int.ofNat n) = BitVec.ofNat 64 n`). -/
theorem evalCorePureOp_symAddr_ofNat (symAddr : SymId → BitVec 64)
    (ab : AllocaId → BitVec 64) (tls : BitVec 64) (sym : SymId) (n : Nat) :
    evalCorePureOp symAddr ab tls (.symAddr sym (Int.ofNat n)) [] =
      .int .w64 (symAddr sym + BitVec.ofNat 64 n) := by
  simp [evalCorePureOp]

/-! ### `O(1)` Width-Clean `evalCorePureOp` Equational Lemmas

Each lemma states the exact concrete `BitVec 8`/`16`/`32`/`64` result type so kernel checking
never unifies `BitVec 32` against `BitVec W.w32.bits` through `Eq.refl`. -/

theorem evalCorePureOp_const (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (w : W) (v : BitVec w.bits) :
    evalCorePureOp symAddr ab tls (.const w v) [] = .int w v := rfl

theorem evalCorePureOp_const_eq (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (w : W) (v v' : BitVec w.bits) (h : v = v') :
    evalCorePureOp symAddr ab tls (.const w v) [] = .int w v' := by
  subst h; rfl

theorem evalCorePureOp_const128 (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (v : BitVec 128) :
    evalCorePureOp symAddr ab tls (.const128 v) [] = .v128 v := rfl

theorem evalCorePureOp_constBool (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (b : Bool) :
    evalCorePureOp symAddr ab tls (.constBool b) [] = .bool b := rfl

theorem evalCorePureOp_tlsBase (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) :
    evalCorePureOp symAddr ab tls .tlsBase [] = .int .w64 tls := rfl

theorem evalCorePureOp_allocaAddr (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (slot : AllocaId) (off : Int) :
    evalCorePureOp symAddr ab tls (.allocaAddr slot off) [] =
      .int .w64 (ab slot + BitVec.ofInt 64 off) := rfl

theorem evalCorePureOp_symAddr (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (sym : SymId) (off : Int) :
    evalCorePureOp symAddr ab tls (.symAddr sym off) [] =
      .int .w64 (symAddr sym + BitVec.ofInt 64 off) := rfl

theorem evalCorePureOp_bin (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (bop : BinOp) (w : W) (a b : BitVec w.bits) :
    evalCorePureOp symAddr ab tls (.bin bop w) [.int w a, .int w b] =
      .int w (evalBinOp bop w a b) := by
  simp only [evalCorePureOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt_int]

theorem evalCorePureOp_bin_add (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (w : W) (a b : BitVec w.bits) :
    evalCorePureOp symAddr ab tls (.bin .add w) [.int w a, .int w b] = .int w (a + b) :=
  evalCorePureOp_bin symAddr ab tls .add w a b

theorem evalCorePureOp_bin_add_zero_r (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (w : W) (a : BitVec w.bits) :
    evalCorePureOp symAddr ab tls (.bin .add w) [.int w a, .int w (BitVec.ofNat w.bits 0)] =
      .int w a := by
  rw [evalCorePureOp_bin_add]; exact congrArg (Val.int w) (BitVec.add_zero a)

theorem evalCorePureOp_bin_add_zero_l (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (w : W) (b : BitVec w.bits) :
    evalCorePureOp symAddr ab tls (.bin .add w) [.int w (BitVec.ofNat w.bits 0), .int w b] =
      .int w b := by
  rw [evalCorePureOp_bin_add]; exact congrArg (Val.int w) (BitVec.zero_add b)

theorem evalCorePureOp_bin_sub (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (w : W) (a b : BitVec w.bits) :
    evalCorePureOp symAddr ab tls (.bin .sub w) [.int w a, .int w b] = .int w (a - b) :=
  evalCorePureOp_bin symAddr ab tls .sub w a b

theorem evalCorePureOp_bin_mul (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (w : W) (a b : BitVec w.bits) :
    evalCorePureOp symAddr ab tls (.bin .mul w) [.int w a, .int w b] = .int w (a * b) :=
  evalCorePureOp_bin symAddr ab tls .mul w a b

theorem evalCorePureOp_bin_and (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (w : W) (a b : BitVec w.bits) :
    evalCorePureOp symAddr ab tls (.bin .and w) [.int w a, .int w b] = .int w (a &&& b) :=
  evalCorePureOp_bin symAddr ab tls .and w a b

theorem evalCorePureOp_bin_or (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (w : W) (a b : BitVec w.bits) :
    evalCorePureOp symAddr ab tls (.bin .or w) [.int w a, .int w b] = .int w (a ||| b) :=
  evalCorePureOp_bin symAddr ab tls .or w a b

theorem evalCorePureOp_bin_xor (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (w : W) (a b : BitVec w.bits) :
    evalCorePureOp symAddr ab tls (.bin .xor w) [.int w a, .int w b] = .int w (a ^^^ b) :=
  evalCorePureOp_bin symAddr ab tls .xor w a b

-- Width-specialized arithmetic & bitwise binary ops (`BitVec 8/16/32/64` exact).
theorem evalCorePureOp_bin_add_8 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 8) :
    evalCorePureOp s ab t (.bin .add .w8) [.int .w8 a, .int .w8 b] = .int .w8 (a + b) := rfl
theorem evalCorePureOp_bin_add_16 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 16) :
    evalCorePureOp s ab t (.bin .add .w16) [.int .w16 a, .int .w16 b] = .int .w16 (a + b) := rfl
theorem evalCorePureOp_bin_add_32 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 32) :
    evalCorePureOp s ab t (.bin .add .w32) [.int .w32 a, .int .w32 b] = .int .w32 (a + b) := rfl
theorem evalCorePureOp_bin_add_64 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 64) :
    evalCorePureOp s ab t (.bin .add .w64) [.int .w64 a, .int .w64 b] = .int .w64 (a + b) := rfl

theorem evalCorePureOp_bin_sub_8 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 8) :
    evalCorePureOp s ab t (.bin .sub .w8) [.int .w8 a, .int .w8 b] = .int .w8 (a - b) := rfl
theorem evalCorePureOp_bin_sub_16 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 16) :
    evalCorePureOp s ab t (.bin .sub .w16) [.int .w16 a, .int .w16 b] = .int .w16 (a - b) := rfl
theorem evalCorePureOp_bin_sub_32 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 32) :
    evalCorePureOp s ab t (.bin .sub .w32) [.int .w32 a, .int .w32 b] = .int .w32 (a - b) := rfl
theorem evalCorePureOp_bin_sub_64 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 64) :
    evalCorePureOp s ab t (.bin .sub .w64) [.int .w64 a, .int .w64 b] = .int .w64 (a - b) := rfl

theorem evalCorePureOp_bin_mul_8 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 8) :
    evalCorePureOp s ab t (.bin .mul .w8) [.int .w8 a, .int .w8 b] = .int .w8 (a * b) := rfl
theorem evalCorePureOp_bin_mul_16 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 16) :
    evalCorePureOp s ab t (.bin .mul .w16) [.int .w16 a, .int .w16 b] = .int .w16 (a * b) := rfl
theorem evalCorePureOp_bin_mul_32 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 32) :
    evalCorePureOp s ab t (.bin .mul .w32) [.int .w32 a, .int .w32 b] = .int .w32 (a * b) := rfl
theorem evalCorePureOp_bin_mul_64 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 64) :
    evalCorePureOp s ab t (.bin .mul .w64) [.int .w64 a, .int .w64 b] = .int .w64 (a * b) := rfl

theorem evalCorePureOp_bin_and_8 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 8) :
    evalCorePureOp s ab t (.bin .and .w8) [.int .w8 a, .int .w8 b] = .int .w8 (a &&& b) := rfl
theorem evalCorePureOp_bin_and_16 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 16) :
    evalCorePureOp s ab t (.bin .and .w16) [.int .w16 a, .int .w16 b] = .int .w16 (a &&& b) := rfl
theorem evalCorePureOp_bin_and_32 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 32) :
    evalCorePureOp s ab t (.bin .and .w32) [.int .w32 a, .int .w32 b] = .int .w32 (a &&& b) := rfl
theorem evalCorePureOp_bin_and_64 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 64) :
    evalCorePureOp s ab t (.bin .and .w64) [.int .w64 a, .int .w64 b] = .int .w64 (a &&& b) := rfl

theorem evalCorePureOp_bin_or_8 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 8) :
    evalCorePureOp s ab t (.bin .or .w8) [.int .w8 a, .int .w8 b] = .int .w8 (a ||| b) := rfl
theorem evalCorePureOp_bin_or_16 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 16) :
    evalCorePureOp s ab t (.bin .or .w16) [.int .w16 a, .int .w16 b] = .int .w16 (a ||| b) := rfl
theorem evalCorePureOp_bin_or_32 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 32) :
    evalCorePureOp s ab t (.bin .or .w32) [.int .w32 a, .int .w32 b] = .int .w32 (a ||| b) := rfl
theorem evalCorePureOp_bin_or_64 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 64) :
    evalCorePureOp s ab t (.bin .or .w64) [.int .w64 a, .int .w64 b] = .int .w64 (a ||| b) := rfl

theorem evalCorePureOp_bin_xor_8 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 8) :
    evalCorePureOp s ab t (.bin .xor .w8) [.int .w8 a, .int .w8 b] = .int .w8 (a ^^^ b) := rfl
theorem evalCorePureOp_bin_xor_16 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 16) :
    evalCorePureOp s ab t (.bin .xor .w16) [.int .w16 a, .int .w16 b] = .int .w16 (a ^^^ b) := rfl
theorem evalCorePureOp_bin_xor_32 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 32) :
    evalCorePureOp s ab t (.bin .xor .w32) [.int .w32 a, .int .w32 b] = .int .w32 (a ^^^ b) := rfl
theorem evalCorePureOp_bin_xor_64 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 64) :
    evalCorePureOp s ab t (.bin .xor .w64) [.int .w64 a, .int .w64 b] = .int .w64 (a ^^^ b) := rfl

-- Generic & width-specialized shift & rotate ops (handles both constant and symbolic shift counts via `hSh`).
theorem evalCorePureOp_bin_shl (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (w : W) (a b : BitVec w.bits) (k : Nat) (hSh : b.toNat % w.bits = k) :
    evalCorePureOp s ab t (.bin .shl w) [.int w a, .int w b] = .int w (a <<< k) := by
  subst hSh; simp only [evalCorePureOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt_int, evalBinOp]
theorem evalCorePureOp_bin_lshr (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (w : W) (a b : BitVec w.bits) (k : Nat) (hSh : b.toNat % w.bits = k) :
    evalCorePureOp s ab t (.bin .lshr w) [.int w a, .int w b] = .int w (a >>> k) := by
  subst hSh; simp only [evalCorePureOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt_int, evalBinOp]
theorem evalCorePureOp_bin_ashr (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (w : W) (a b : BitVec w.bits) (k : Nat) (hSh : b.toNat % w.bits = k) :
    evalCorePureOp s ab t (.bin .ashr w) [.int w a, .int w b] = .int w (BitVec.sshiftRight a k) := by
  subst hSh; simp only [evalCorePureOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt_int, evalBinOp]
theorem evalCorePureOp_bin_rol (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (w : W) (a b : BitVec w.bits) (k : Nat) (hSh : b.toNat % w.bits = k) :
    evalCorePureOp s ab t (.bin .rol w) [.int w a, .int w b] = .int w (BitVec.rotateLeft a k) := by
  subst hSh; simp only [evalCorePureOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt_int, evalBinOp]
theorem evalCorePureOp_bin_ror (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (w : W) (a b : BitVec w.bits) (k : Nat) (hSh : b.toNat % w.bits = k) :
    evalCorePureOp s ab t (.bin .ror w) [.int w a, .int w b] = .int w (BitVec.rotateRight a k) := by
  subst hSh; simp only [evalCorePureOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt_int, evalBinOp]

theorem evalCorePureOp_bin_shl_8 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 8) (k : Nat) (hSh : b.toNat % 8 = k) :
    evalCorePureOp s ab t (.bin .shl .w8) [.int .w8 a, .int .w8 b] = .int .w8 (a <<< k) := by subst hSh; rfl
theorem evalCorePureOp_bin_shl_16 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 16) (k : Nat) (hSh : b.toNat % 16 = k) :
    evalCorePureOp s ab t (.bin .shl .w16) [.int .w16 a, .int .w16 b] = .int .w16 (a <<< k) := by subst hSh; rfl
theorem evalCorePureOp_bin_shl_32 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 32) (k : Nat) (hSh : b.toNat % 32 = k) :
    evalCorePureOp s ab t (.bin .shl .w32) [.int .w32 a, .int .w32 b] = .int .w32 (a <<< k) := by subst hSh; rfl
theorem evalCorePureOp_bin_shl_64 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 64) (k : Nat) (hSh : b.toNat % 64 = k) :
    evalCorePureOp s ab t (.bin .shl .w64) [.int .w64 a, .int .w64 b] = .int .w64 (a <<< k) := by subst hSh; rfl

theorem evalCorePureOp_bin_lshr_8 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 8) (k : Nat) (hSh : b.toNat % 8 = k) :
    evalCorePureOp s ab t (.bin .lshr .w8) [.int .w8 a, .int .w8 b] = .int .w8 (a >>> k) := by subst hSh; rfl
theorem evalCorePureOp_bin_lshr_16 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 16) (k : Nat) (hSh : b.toNat % 16 = k) :
    evalCorePureOp s ab t (.bin .lshr .w16) [.int .w16 a, .int .w16 b] = .int .w16 (a >>> k) := by subst hSh; rfl
theorem evalCorePureOp_bin_lshr_32 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 32) (k : Nat) (hSh : b.toNat % 32 = k) :
    evalCorePureOp s ab t (.bin .lshr .w32) [.int .w32 a, .int .w32 b] = .int .w32 (a >>> k) := by subst hSh; rfl
theorem evalCorePureOp_bin_lshr_64 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 64) (k : Nat) (hSh : b.toNat % 64 = k) :
    evalCorePureOp s ab t (.bin .lshr .w64) [.int .w64 a, .int .w64 b] = .int .w64 (a >>> k) := by subst hSh; rfl

theorem evalCorePureOp_bin_ashr_8 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 8) (k : Nat) (hSh : b.toNat % 8 = k) :
    evalCorePureOp s ab t (.bin .ashr .w8) [.int .w8 a, .int .w8 b] = .int .w8 (BitVec.sshiftRight a k) := by subst hSh; rfl
theorem evalCorePureOp_bin_ashr_16 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 16) (k : Nat) (hSh : b.toNat % 16 = k) :
    evalCorePureOp s ab t (.bin .ashr .w16) [.int .w16 a, .int .w16 b] = .int .w16 (BitVec.sshiftRight a k) := by subst hSh; rfl
theorem evalCorePureOp_bin_ashr_32 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 32) (k : Nat) (hSh : b.toNat % 32 = k) :
    evalCorePureOp s ab t (.bin .ashr .w32) [.int .w32 a, .int .w32 b] = .int .w32 (BitVec.sshiftRight a k) := by subst hSh; rfl
theorem evalCorePureOp_bin_ashr_64 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 64) (k : Nat) (hSh : b.toNat % 64 = k) :
    evalCorePureOp s ab t (.bin .ashr .w64) [.int .w64 a, .int .w64 b] = .int .w64 (BitVec.sshiftRight a k) := by subst hSh; rfl

theorem evalCorePureOp_bin_rol_8 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 8) (k : Nat) (hSh : b.toNat % 8 = k) :
    evalCorePureOp s ab t (.bin .rol .w8) [.int .w8 a, .int .w8 b] = .int .w8 (BitVec.rotateLeft a k) := by subst hSh; rfl
theorem evalCorePureOp_bin_rol_16 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 16) (k : Nat) (hSh : b.toNat % 16 = k) :
    evalCorePureOp s ab t (.bin .rol .w16) [.int .w16 a, .int .w16 b] = .int .w16 (BitVec.rotateLeft a k) := by subst hSh; rfl
theorem evalCorePureOp_bin_rol_32 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 32) (k : Nat) (hSh : b.toNat % 32 = k) :
    evalCorePureOp s ab t (.bin .rol .w32) [.int .w32 a, .int .w32 b] = .int .w32 (BitVec.rotateLeft a k) := by subst hSh; rfl
theorem evalCorePureOp_bin_rol_64 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 64) (k : Nat) (hSh : b.toNat % 64 = k) :
    evalCorePureOp s ab t (.bin .rol .w64) [.int .w64 a, .int .w64 b] = .int .w64 (BitVec.rotateLeft a k) := by subst hSh; rfl

theorem evalCorePureOp_bin_ror_8 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 8) (k : Nat) (hSh : b.toNat % 8 = k) :
    evalCorePureOp s ab t (.bin .ror .w8) [.int .w8 a, .int .w8 b] = .int .w8 (BitVec.rotateRight a k) := by subst hSh; rfl
theorem evalCorePureOp_bin_ror_16 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 16) (k : Nat) (hSh : b.toNat % 16 = k) :
    evalCorePureOp s ab t (.bin .ror .w16) [.int .w16 a, .int .w16 b] = .int .w16 (BitVec.rotateRight a k) := by subst hSh; rfl
theorem evalCorePureOp_bin_ror_32 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 32) (k : Nat) (hSh : b.toNat % 32 = k) :
    evalCorePureOp s ab t (.bin .ror .w32) [.int .w32 a, .int .w32 b] = .int .w32 (BitVec.rotateRight a k) := by subst hSh; rfl
theorem evalCorePureOp_bin_ror_64 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 64) (k : Nat) (hSh : b.toNat % 64 = k) :
    evalCorePureOp s ab t (.bin .ror .w64) [.int .w64 a, .int .w64 b] = .int .w64 (BitVec.rotateRight a k) := by subst hSh; rfl

-- Unary ops.
theorem evalCorePureOp_un (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (uop : UnOp) (w : W) (a : BitVec w.bits) :
    evalCorePureOp symAddr ab tls (.un uop w) [.int w a] = .int w (evalUnOp uop w a) := by
  simp only [evalCorePureOp, argAt, List.getD_cons_zero, Val.asInt_int]

theorem evalCorePureOp_un_neg (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (w : W) (a : BitVec w.bits) :
    evalCorePureOp s ab t (.un .neg w) [.int w a] = .int w (-a) := evalCorePureOp_un s ab t .neg w a
theorem evalCorePureOp_un_not (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (w : W) (a : BitVec w.bits) :
    evalCorePureOp s ab t (.un .not w) [.int w a] = .int w (~~~a) := evalCorePureOp_un s ab t .not w a

theorem evalCorePureOp_un_neg_8 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a : BitVec 8) :
    evalCorePureOp s ab t (.un .neg .w8) [.int .w8 a] = .int .w8 (-a) := rfl
theorem evalCorePureOp_un_neg_16 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a : BitVec 16) :
    evalCorePureOp s ab t (.un .neg .w16) [.int .w16 a] = .int .w16 (-a) := rfl
theorem evalCorePureOp_un_neg_32 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a : BitVec 32) :
    evalCorePureOp s ab t (.un .neg .w32) [.int .w32 a] = .int .w32 (-a) := rfl
theorem evalCorePureOp_un_neg_64 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a : BitVec 64) :
    evalCorePureOp s ab t (.un .neg .w64) [.int .w64 a] = .int .w64 (-a) := rfl

theorem evalCorePureOp_un_not_8 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a : BitVec 8) :
    evalCorePureOp s ab t (.un .not .w8) [.int .w8 a] = .int .w8 (~~~a) := rfl
theorem evalCorePureOp_un_not_16 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a : BitVec 16) :
    evalCorePureOp s ab t (.un .not .w16) [.int .w16 a] = .int .w16 (~~~a) := rfl
theorem evalCorePureOp_un_not_32 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a : BitVec 32) :
    evalCorePureOp s ab t (.un .not .w32) [.int .w32 a] = .int .w32 (~~~a) := rfl
theorem evalCorePureOp_un_not_64 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a : BitVec 64) :
    evalCorePureOp s ab t (.un .not .w64) [.int .w64 a] = .int .w64 (~~~a) := rfl

-- Casts (`zext`, `sext`, `trunc`): generic + exact concrete-width specializations.
theorem evalCorePureOp_zext (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (src dst : W) (a : BitVec src.bits) :
    evalCorePureOp s ab t (.zext src dst) [.int src a] = .int dst (a.zeroExtend dst.bits) := by
  simp only [evalCorePureOp, argAt, List.getD_cons_zero, Val.asInt_int]
theorem evalCorePureOp_zext_8_8 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a : BitVec 8) :
    evalCorePureOp s ab t (.zext .w8 .w8) [.int .w8 a] = .int .w8 (a.zeroExtend 8) := rfl
theorem evalCorePureOp_zext_8_16 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a : BitVec 8) :
    evalCorePureOp s ab t (.zext .w8 .w16) [.int .w8 a] = .int .w16 (a.zeroExtend 16) := rfl
theorem evalCorePureOp_zext_8_32 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a : BitVec 8) :
    evalCorePureOp s ab t (.zext .w8 .w32) [.int .w8 a] = .int .w32 (a.zeroExtend 32) := rfl
theorem evalCorePureOp_zext_8_64 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a : BitVec 8) :
    evalCorePureOp s ab t (.zext .w8 .w64) [.int .w8 a] = .int .w64 (a.zeroExtend 64) := rfl
theorem evalCorePureOp_zext_16_16 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a : BitVec 16) :
    evalCorePureOp s ab t (.zext .w16 .w16) [.int .w16 a] = .int .w16 (a.zeroExtend 16) := rfl
theorem evalCorePureOp_zext_16_32 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a : BitVec 16) :
    evalCorePureOp s ab t (.zext .w16 .w32) [.int .w16 a] = .int .w32 (a.zeroExtend 32) := rfl
theorem evalCorePureOp_zext_16_64 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a : BitVec 16) :
    evalCorePureOp s ab t (.zext .w16 .w64) [.int .w16 a] = .int .w64 (a.zeroExtend 64) := rfl
theorem evalCorePureOp_zext_32_32 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a : BitVec 32) :
    evalCorePureOp s ab t (.zext .w32 .w32) [.int .w32 a] = .int .w32 (a.zeroExtend 32) := rfl
theorem evalCorePureOp_zext_32_64 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a : BitVec 32) :
    evalCorePureOp s ab t (.zext .w32 .w64) [.int .w32 a] = .int .w64 (a.zeroExtend 64) := rfl
theorem evalCorePureOp_zext_64_64 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a : BitVec 64) :
    evalCorePureOp s ab t (.zext .w64 .w64) [.int .w64 a] = .int .w64 (a.zeroExtend 64) := rfl

theorem evalCorePureOp_sext (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (src dst : W) (a : BitVec src.bits) :
    evalCorePureOp s ab t (.sext src dst) [.int src a] = .int dst (a.signExtend dst.bits) := by
  simp only [evalCorePureOp, argAt, List.getD_cons_zero, Val.asInt_int]
theorem evalCorePureOp_sext_8_8 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a : BitVec 8) :
    evalCorePureOp s ab t (.sext .w8 .w8) [.int .w8 a] = .int .w8 (a.signExtend 8) := rfl
theorem evalCorePureOp_sext_8_16 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a : BitVec 8) :
    evalCorePureOp s ab t (.sext .w8 .w16) [.int .w8 a] = .int .w16 (a.signExtend 16) := rfl
theorem evalCorePureOp_sext_8_32 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a : BitVec 8) :
    evalCorePureOp s ab t (.sext .w8 .w32) [.int .w8 a] = .int .w32 (a.signExtend 32) := rfl
theorem evalCorePureOp_sext_8_64 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a : BitVec 8) :
    evalCorePureOp s ab t (.sext .w8 .w64) [.int .w8 a] = .int .w64 (a.signExtend 64) := rfl
theorem evalCorePureOp_sext_16_16 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a : BitVec 16) :
    evalCorePureOp s ab t (.sext .w16 .w16) [.int .w16 a] = .int .w16 (a.signExtend 16) := rfl
theorem evalCorePureOp_sext_16_32 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a : BitVec 16) :
    evalCorePureOp s ab t (.sext .w16 .w32) [.int .w16 a] = .int .w32 (a.signExtend 32) := rfl
theorem evalCorePureOp_sext_16_64 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a : BitVec 16) :
    evalCorePureOp s ab t (.sext .w16 .w64) [.int .w16 a] = .int .w64 (a.signExtend 64) := rfl
theorem evalCorePureOp_sext_32_32 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a : BitVec 32) :
    evalCorePureOp s ab t (.sext .w32 .w32) [.int .w32 a] = .int .w32 (a.signExtend 32) := rfl
theorem evalCorePureOp_sext_32_64 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a : BitVec 32) :
    evalCorePureOp s ab t (.sext .w32 .w64) [.int .w32 a] = .int .w64 (a.signExtend 64) := rfl
theorem evalCorePureOp_sext_64_64 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a : BitVec 64) :
    evalCorePureOp s ab t (.sext .w64 .w64) [.int .w64 a] = .int .w64 (a.signExtend 64) := rfl

theorem evalCorePureOp_trunc (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (src dst : W) (a : BitVec src.bits) :
    evalCorePureOp s ab t (.trunc src dst) [.int src a] = .int dst (a.truncate dst.bits) := by
  simp only [evalCorePureOp, argAt, List.getD_cons_zero, Val.asInt_int]
theorem evalCorePureOp_trunc_8_8 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a : BitVec 8) :
    evalCorePureOp s ab t (.trunc .w8 .w8) [.int .w8 a] = .int .w8 (a.truncate 8) := rfl
theorem evalCorePureOp_trunc_16_8 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a : BitVec 16) :
    evalCorePureOp s ab t (.trunc .w16 .w8) [.int .w16 a] = .int .w8 (a.truncate 8) := rfl
theorem evalCorePureOp_trunc_16_16 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a : BitVec 16) :
    evalCorePureOp s ab t (.trunc .w16 .w16) [.int .w16 a] = .int .w16 (a.truncate 16) := rfl
theorem evalCorePureOp_trunc_32_8 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a : BitVec 32) :
    evalCorePureOp s ab t (.trunc .w32 .w8) [.int .w32 a] = .int .w8 (a.truncate 8) := rfl
theorem evalCorePureOp_trunc_32_16 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a : BitVec 32) :
    evalCorePureOp s ab t (.trunc .w32 .w16) [.int .w32 a] = .int .w16 (a.truncate 16) := rfl
theorem evalCorePureOp_trunc_32_32 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a : BitVec 32) :
    evalCorePureOp s ab t (.trunc .w32 .w32) [.int .w32 a] = .int .w32 (a.truncate 32) := rfl
theorem evalCorePureOp_trunc_64_8 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a : BitVec 64) :
    evalCorePureOp s ab t (.trunc .w64 .w8) [.int .w64 a] = .int .w8 (a.truncate 8) := rfl
theorem evalCorePureOp_trunc_64_16 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a : BitVec 64) :
    evalCorePureOp s ab t (.trunc .w64 .w16) [.int .w64 a] = .int .w16 (a.truncate 16) := rfl
theorem evalCorePureOp_trunc_64_32 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a : BitVec 64) :
    evalCorePureOp s ab t (.trunc .w64 .w32) [.int .w64 a] = .int .w32 (a.truncate 32) := rfl
theorem evalCorePureOp_trunc_64_64 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a : BitVec 64) :
    evalCorePureOp s ab t (.trunc .w64 .w64) [.int .w64 a] = .int .w64 (a.truncate 64) := rfl

-- Comparisons: generic + exact concrete-width specializations.
theorem evalCorePureOp_cmp (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (p : CmpPred) (w : W) (a b : BitVec w.bits) :
    evalCorePureOp s ab t (.cmp p w) [.int w a, .int w b] = .bool (evalCmpPred p w a b) := by
  simp only [evalCorePureOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt_int]

theorem evalCorePureOp_cmp_eq (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (w : W) (a b : BitVec w.bits) :
    evalCorePureOp s ab t (.cmp .eq w) [.int w a, .int w b] = .bool (a == b) := evalCorePureOp_cmp s ab t .eq w a b
theorem evalCorePureOp_cmp_ne (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (w : W) (a b : BitVec w.bits) :
    evalCorePureOp s ab t (.cmp .ne w) [.int w a, .int w b] = .bool (a != b) := evalCorePureOp_cmp s ab t .ne w a b
theorem evalCorePureOp_cmp_ult (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (w : W) (a b : BitVec w.bits) :
    evalCorePureOp s ab t (.cmp .ult w) [.int w a, .int w b] = .bool (a.ult b) := evalCorePureOp_cmp s ab t .ult w a b
theorem evalCorePureOp_cmp_ule (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (w : W) (a b : BitVec w.bits) :
    evalCorePureOp s ab t (.cmp .ule w) [.int w a, .int w b] = .bool (a.ule b) := evalCorePureOp_cmp s ab t .ule w a b
theorem evalCorePureOp_cmp_ugt (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (w : W) (a b : BitVec w.bits) :
    evalCorePureOp s ab t (.cmp .ugt w) [.int w a, .int w b] = .bool (b.ult a) := evalCorePureOp_cmp s ab t .ugt w a b
theorem evalCorePureOp_cmp_uge (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (w : W) (a b : BitVec w.bits) :
    evalCorePureOp s ab t (.cmp .uge w) [.int w a, .int w b] = .bool (b.ule a) := evalCorePureOp_cmp s ab t .uge w a b
theorem evalCorePureOp_cmp_slt (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (w : W) (a b : BitVec w.bits) :
    evalCorePureOp s ab t (.cmp .slt w) [.int w a, .int w b] = .bool (a.slt b) := evalCorePureOp_cmp s ab t .slt w a b
theorem evalCorePureOp_cmp_sle (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (w : W) (a b : BitVec w.bits) :
    evalCorePureOp s ab t (.cmp .sle w) [.int w a, .int w b] = .bool (a.sle b) := evalCorePureOp_cmp s ab t .sle w a b
theorem evalCorePureOp_cmp_sgt (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (w : W) (a b : BitVec w.bits) :
    evalCorePureOp s ab t (.cmp .sgt w) [.int w a, .int w b] = .bool (b.slt a) := evalCorePureOp_cmp s ab t .sgt w a b
theorem evalCorePureOp_cmp_sge (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (w : W) (a b : BitVec w.bits) :
    evalCorePureOp s ab t (.cmp .sge w) [.int w a, .int w b] = .bool (b.sle a) := evalCorePureOp_cmp s ab t .sge w a b

theorem evalCorePureOp_cmp_eq_8 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 8) :
    evalCorePureOp s ab t (.cmp .eq .w8) [.int .w8 a, .int .w8 b] = .bool (a == b) := rfl
theorem evalCorePureOp_cmp_eq_16 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 16) :
    evalCorePureOp s ab t (.cmp .eq .w16) [.int .w16 a, .int .w16 b] = .bool (a == b) := rfl
theorem evalCorePureOp_cmp_eq_32 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 32) :
    evalCorePureOp s ab t (.cmp .eq .w32) [.int .w32 a, .int .w32 b] = .bool (a == b) := rfl
theorem evalCorePureOp_cmp_eq_64 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 64) :
    evalCorePureOp s ab t (.cmp .eq .w64) [.int .w64 a, .int .w64 b] = .bool (a == b) := rfl

theorem evalCorePureOp_cmp_ne_8 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 8) :
    evalCorePureOp s ab t (.cmp .ne .w8) [.int .w8 a, .int .w8 b] = .bool (a != b) := rfl
theorem evalCorePureOp_cmp_ne_16 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 16) :
    evalCorePureOp s ab t (.cmp .ne .w16) [.int .w16 a, .int .w16 b] = .bool (a != b) := rfl
theorem evalCorePureOp_cmp_ne_32 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 32) :
    evalCorePureOp s ab t (.cmp .ne .w32) [.int .w32 a, .int .w32 b] = .bool (a != b) := rfl
theorem evalCorePureOp_cmp_ne_64 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 64) :
    evalCorePureOp s ab t (.cmp .ne .w64) [.int .w64 a, .int .w64 b] = .bool (a != b) := rfl

theorem evalCorePureOp_cmp_ult_8 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 8) :
    evalCorePureOp s ab t (.cmp .ult .w8) [.int .w8 a, .int .w8 b] = .bool (a.ult b) := rfl
theorem evalCorePureOp_cmp_ult_16 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 16) :
    evalCorePureOp s ab t (.cmp .ult .w16) [.int .w16 a, .int .w16 b] = .bool (a.ult b) := rfl
theorem evalCorePureOp_cmp_ult_32 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 32) :
    evalCorePureOp s ab t (.cmp .ult .w32) [.int .w32 a, .int .w32 b] = .bool (a.ult b) := rfl
theorem evalCorePureOp_cmp_ult_64 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 64) :
    evalCorePureOp s ab t (.cmp .ult .w64) [.int .w64 a, .int .w64 b] = .bool (a.ult b) := rfl

theorem evalCorePureOp_cmp_ule_8 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 8) :
    evalCorePureOp s ab t (.cmp .ule .w8) [.int .w8 a, .int .w8 b] = .bool (a.ule b) := rfl
theorem evalCorePureOp_cmp_ule_16 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 16) :
    evalCorePureOp s ab t (.cmp .ule .w16) [.int .w16 a, .int .w16 b] = .bool (a.ule b) := rfl
theorem evalCorePureOp_cmp_ule_32 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 32) :
    evalCorePureOp s ab t (.cmp .ule .w32) [.int .w32 a, .int .w32 b] = .bool (a.ule b) := rfl
theorem evalCorePureOp_cmp_ule_64 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 64) :
    evalCorePureOp s ab t (.cmp .ule .w64) [.int .w64 a, .int .w64 b] = .bool (a.ule b) := rfl

theorem evalCorePureOp_cmp_ugt_8 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 8) :
    evalCorePureOp s ab t (.cmp .ugt .w8) [.int .w8 a, .int .w8 b] = .bool (b.ult a) := rfl
theorem evalCorePureOp_cmp_ugt_16 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 16) :
    evalCorePureOp s ab t (.cmp .ugt .w16) [.int .w16 a, .int .w16 b] = .bool (b.ult a) := rfl
theorem evalCorePureOp_cmp_ugt_32 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 32) :
    evalCorePureOp s ab t (.cmp .ugt .w32) [.int .w32 a, .int .w32 b] = .bool (b.ult a) := rfl
theorem evalCorePureOp_cmp_ugt_64 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 64) :
    evalCorePureOp s ab t (.cmp .ugt .w64) [.int .w64 a, .int .w64 b] = .bool (b.ult a) := rfl

theorem evalCorePureOp_cmp_uge_8 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 8) :
    evalCorePureOp s ab t (.cmp .uge .w8) [.int .w8 a, .int .w8 b] = .bool (b.ule a) := rfl
theorem evalCorePureOp_cmp_uge_16 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 16) :
    evalCorePureOp s ab t (.cmp .uge .w16) [.int .w16 a, .int .w16 b] = .bool (b.ule a) := rfl
theorem evalCorePureOp_cmp_uge_32 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 32) :
    evalCorePureOp s ab t (.cmp .uge .w32) [.int .w32 a, .int .w32 b] = .bool (b.ule a) := rfl
theorem evalCorePureOp_cmp_uge_64 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 64) :
    evalCorePureOp s ab t (.cmp .uge .w64) [.int .w64 a, .int .w64 b] = .bool (b.ule a) := rfl

theorem evalCorePureOp_cmp_slt_8 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 8) :
    evalCorePureOp s ab t (.cmp .slt .w8) [.int .w8 a, .int .w8 b] = .bool (a.slt b) := rfl
theorem evalCorePureOp_cmp_slt_16 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 16) :
    evalCorePureOp s ab t (.cmp .slt .w16) [.int .w16 a, .int .w16 b] = .bool (a.slt b) := rfl
theorem evalCorePureOp_cmp_slt_32 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 32) :
    evalCorePureOp s ab t (.cmp .slt .w32) [.int .w32 a, .int .w32 b] = .bool (a.slt b) := rfl
theorem evalCorePureOp_cmp_slt_64 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 64) :
    evalCorePureOp s ab t (.cmp .slt .w64) [.int .w64 a, .int .w64 b] = .bool (a.slt b) := rfl

theorem evalCorePureOp_cmp_sle_8 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 8) :
    evalCorePureOp s ab t (.cmp .sle .w8) [.int .w8 a, .int .w8 b] = .bool (a.sle b) := rfl
theorem evalCorePureOp_cmp_sle_16 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 16) :
    evalCorePureOp s ab t (.cmp .sle .w16) [.int .w16 a, .int .w16 b] = .bool (a.sle b) := rfl
theorem evalCorePureOp_cmp_sle_32 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 32) :
    evalCorePureOp s ab t (.cmp .sle .w32) [.int .w32 a, .int .w32 b] = .bool (a.sle b) := rfl
theorem evalCorePureOp_cmp_sle_64 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 64) :
    evalCorePureOp s ab t (.cmp .sle .w64) [.int .w64 a, .int .w64 b] = .bool (a.sle b) := rfl

theorem evalCorePureOp_cmp_sgt_8 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 8) :
    evalCorePureOp s ab t (.cmp .sgt .w8) [.int .w8 a, .int .w8 b] = .bool (b.slt a) := rfl
theorem evalCorePureOp_cmp_sgt_16 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 16) :
    evalCorePureOp s ab t (.cmp .sgt .w16) [.int .w16 a, .int .w16 b] = .bool (b.slt a) := rfl
theorem evalCorePureOp_cmp_sgt_32 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 32) :
    evalCorePureOp s ab t (.cmp .sgt .w32) [.int .w32 a, .int .w32 b] = .bool (b.slt a) := rfl
theorem evalCorePureOp_cmp_sgt_64 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 64) :
    evalCorePureOp s ab t (.cmp .sgt .w64) [.int .w64 a, .int .w64 b] = .bool (b.slt a) := rfl

theorem evalCorePureOp_cmp_sge_8 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 8) :
    evalCorePureOp s ab t (.cmp .sge .w8) [.int .w8 a, .int .w8 b] = .bool (b.sle a) := rfl
theorem evalCorePureOp_cmp_sge_16 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 16) :
    evalCorePureOp s ab t (.cmp .sge .w16) [.int .w16 a, .int .w16 b] = .bool (b.sle a) := rfl
theorem evalCorePureOp_cmp_sge_32 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 32) :
    evalCorePureOp s ab t (.cmp .sge .w32) [.int .w32 a, .int .w32 b] = .bool (b.sle a) := rfl
theorem evalCorePureOp_cmp_sge_64 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : BitVec 64) :
    evalCorePureOp s ab t (.cmp .sge .w64) [.int .w64 a, .int .w64 b] = .bool (b.sle a) := rfl

-- Overflow, carry/borrow, bitfield inserts, parity, booleans, and width-specialized select.
theorem evalCorePureOp_ovf (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (p : OvfPred) (w : W) (a b : BitVec w.bits) :
    evalCorePureOp s ab t (.ovf p w) [.int w a, .int w b] = .bool (evalOvfPred p w a b) := by
  simp only [evalCorePureOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt_int]

theorem evalCorePureOp_ovf_negS (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (w : W) (a : BitVec w.bits) :
    evalCorePureOp s ab t (.ovf .negS w) [.int w a] = .bool (evalOvfPred .negS w a (BitVec.ofNat w.bits 0)) := by
  simp only [evalCorePureOp, argAt, List.getD_cons_zero, Val.asInt_int, evalOvfPred]

theorem evalCorePureOp_adc (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (w : W) (a b : BitVec w.bits) (c : Bool) :
    evalCorePureOp s ab t (.adc w) [.int w a, .int w b, .bool c] = .int w (evalAdc w a b c) := by
  simp only [evalCorePureOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt_int]

theorem evalCorePureOp_adcCarry (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (w : W) (a b : BitVec w.bits) (c : Bool) :
    evalCorePureOp s ab t (.adcCarry w) [.int w a, .int w b, .bool c] = .bool (evalAdcCarry w a b c) := by
  simp only [evalCorePureOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt_int]

theorem evalCorePureOp_adcOvf (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (w : W) (a b : BitVec w.bits) (c : Bool) :
    evalCorePureOp s ab t (.adcOvf w) [.int w a, .int w b, .bool c] = .bool (evalAdcOvf w a b c) := by
  simp only [evalCorePureOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt_int]

theorem evalCorePureOp_sbb (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (w : W) (a b : BitVec w.bits) (c : Bool) :
    evalCorePureOp s ab t (.sbb w) [.int w a, .int w b, .bool c] = .int w (evalSbb w a b c) := by
  simp only [evalCorePureOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt_int]

theorem evalCorePureOp_sbbBorrow (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (w : W) (a b : BitVec w.bits) (c : Bool) :
    evalCorePureOp s ab t (.sbbBorrow w) [.int w a, .int w b, .bool c] = .bool (evalSbbBorrow w a b c) := by
  simp only [evalCorePureOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt_int]

theorem evalCorePureOp_sbbOvf (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (w : W) (a b : BitVec w.bits) (c : Bool) :
    evalCorePureOp s ab t (.sbbOvf w) [.int w a, .int w b, .bool c] = .bool (evalSbbOvf w a b c) := by
  simp only [evalCorePureOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt_int]

theorem evalCorePureOp_insertBits (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64)
    (w : W) (lo width : Nat) (a b : BitVec w.bits) :
    evalCorePureOp s ab t (.insertBits w lo width) [.int w a, .int w b] =
      .int w (bvInsertBits lo width a b) := by
  simp only [evalCorePureOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt_int]

theorem evalCorePureOp_insertBits_8 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64)
    (lo width : Nat) (a b : BitVec 8) :
    evalCorePureOp s ab t (.insertBits .w8 lo width) [.int .w8 a, .int .w8 b] =
      .int .w8 (bvInsertBits lo width a b) := rfl
theorem evalCorePureOp_insertBits_16 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64)
    (lo width : Nat) (a b : BitVec 16) :
    evalCorePureOp s ab t (.insertBits .w16 lo width) [.int .w16 a, .int .w16 b] =
      .int .w16 (bvInsertBits lo width a b) := rfl
theorem evalCorePureOp_insertBits_32 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64)
    (lo width : Nat) (a b : BitVec 32) :
    evalCorePureOp s ab t (.insertBits .w32 lo width) [.int .w32 a, .int .w32 b] =
      .int .w32 (bvInsertBits lo width a b) := rfl
theorem evalCorePureOp_insertBits_64 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64)
    (lo width : Nat) (a b : BitVec 64) :
    evalCorePureOp s ab t (.insertBits .w64 lo width) [.int .w64 a, .int .w64 b] =
      .int .w64 (bvInsertBits lo width a b) := rfl

theorem evalCorePureOp_insertLane128 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64)
    (lo width : Nat) (a b : BitVec 128) :
    evalCorePureOp s ab t (.insertLane128 lo width) [.v128 a, .v128 b] =
      .v128 (bvInsertBits lo width a b) := rfl

theorem evalCorePureOp_parity8 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a : BitVec 8) :
    evalCorePureOp s ab t .parity8 [.int .w8 a] = .bool (bvPopcnt a % 2 == 0) := rfl

theorem evalCorePureOp_boolNot (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a : Bool) :
    evalCorePureOp s ab t .boolNot [.bool a] = .bool (!a) := rfl

theorem evalCorePureOp_boolAnd (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : Bool) :
    evalCorePureOp s ab t .boolAnd [.bool a, .bool b] = .bool (a && b) := rfl

theorem evalCorePureOp_boolOr (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : Bool) :
    evalCorePureOp s ab t .boolOr [.bool a, .bool b] = .bool (a || b) := rfl

theorem evalCorePureOp_boolXor (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (a b : Bool) :
    evalCorePureOp s ab t .boolXor [.bool a, .bool b] = .bool (a != b) := rfl

theorem evalCorePureOp_select_8 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (c : Bool) (a b : BitVec 8) :
    evalCorePureOp s ab t (.select (.int .w8)) [.bool c, .int .w8 a, .int .w8 b] =
      .int .w8 (if c then a else b) := evalCorePureOp_select_int s ab t .w8 c a b
theorem evalCorePureOp_select_16 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (c : Bool) (a b : BitVec 16) :
    evalCorePureOp s ab t (.select (.int .w16)) [.bool c, .int .w16 a, .int .w16 b] =
      .int .w16 (if c then a else b) := evalCorePureOp_select_int s ab t .w16 c a b
theorem evalCorePureOp_select_32 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (c : Bool) (a b : BitVec 32) :
    evalCorePureOp s ab t (.select (.int .w32)) [.bool c, .int .w32 a, .int .w32 b] =
      .int .w32 (if c then a else b) := evalCorePureOp_select_int s ab t .w32 c a b
theorem evalCorePureOp_select_64 (s : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (t : BitVec 64) (c : Bool) (a b : BitVec 64) :
    evalCorePureOp s ab t (.select (.int .w64)) [.bool c, .int .w64 a, .int .w64 b] =
      .int .w64 (if c then a else b) := evalCorePureOp_select_int s ab t .w64 c a b

/-- Rewrite only the newly pushed head value of `wpOps ... (v1 :: env) k` without touching `env`. -/
protected theorem wpOps_env_cons_eq {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {ops : List Op} {v1 v2 : Val} {env : List Val} {k : List Val → Prop_} {P : Prop_}
    (hEq : v1 = v2)
    (hCont : A.logic.Entails P (wpOps A .erased envCtx cfg ab onExit ops (v2 :: env) k)) :
    A.logic.Entails P (wpOps A .erased envCtx cfg ab onExit ops (v1 :: env) k) := by
  rw [hEq]; exact hCont

/-- Rewrite only the LHS of an entailment without touching the RHS (`wpOps` / `env`). -/
protected theorem entails_lhs_eq {Prop_ : Type} {L : IpmLogic Prop_} {P1 P2 Q : Prop_}
    (hEq : P1 = P2) (h : L.Entails P2 Q) : L.Entails P1 Q := by
  rw [hEq]; exact h

/-- Explicit-lookup `.ret` stepping rule in `.erased` mode (avoids traversing deep DAG values with `simp`). -/
protected theorem wpTerm_ret_erased_eq {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {blkId : BlockId} {jump : BlockId → List Val → Prop_}
    {post tailPost : List Val → Prop_} {vals : List VarId} {env vs : List Val} {P : Prop_}
    (hVals : envGetList env vals = vs)
    (hPost : A.logic.Entails P (post vs)) :
    A.logic.Entails P (wpTerm A .erased envCtx blkId jump post tailPost (.ret vals) env) := by
  simp only [wpTerm, hVals]; exact hPost

/-- Explicit-lookup `.br` stepping rule in `.erased` mode (avoids traversing deep DAG values with `simp`). -/
protected theorem wpTerm_br_erased_eq {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {blkId target : BlockId} {jump : BlockId → List Val → Prop_}
    {post tailPost : List Val → Prop_} {args : List VarId} {env vs : List Val} {P : Prop_}
    (hArgs : envGetList env args = vs)
    (hJump : A.logic.Entails P (jump target vs)) :
    A.logic.Entails P (wpTerm A .erased envCtx blkId jump post tailPost (.br target args) env) := by
  simp only [wpTerm, hArgs]; exact hJump

/-- Explicit-lookup `.condBr` stepping rule in `.erased` mode. -/
protected theorem wpTerm_condBr_erased_eq {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {blkId tBlk eBlk : BlockId} {jump : BlockId → List Val → Prop_}
    {post tailPost : List Val → Prop_} {cond : VarId} {tArgs eArgs : List VarId}
    {env tVs eVs : List Val} {b : Bool} {P : Prop_}
    (hCond : (envGet env cond).asBool = b)
    (hT : envGetList env tArgs = tVs)
    (hE : envGetList env eArgs = eVs)
    (hIte : A.logic.Entails P (if b = true then jump tBlk tVs else jump eBlk eVs)) :
    A.logic.Entails P
      (wpTerm A .erased envCtx blkId jump post tailPost (.condBr cond tBlk tArgs eBlk eArgs) env) := by
  simp only [wpTerm, A.emitLeak_erased, A.logic.emp_sepConj, hCond, hT, hE]; exact hIte

/-- Explicit-lookup `.condBr` splitting rule in `.erased` mode. -/
protected theorem wpTerm_condBr_split_erased_eq {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {blkId tBlk eBlk : BlockId} {jump : BlockId → List Val → Prop_}
    {post tailPost : List Val → Prop_} {cond : VarId} {tArgs eArgs : List VarId}
    {env tVs eVs : List Val} {b : Bool} {P : Prop_}
    (hCond : (envGet env cond).asBool = b)
    (hTArgs : envGetList env tArgs = tVs)
    (hEArgs : envGetList env eArgs = eVs)
    (hT : b = true → A.logic.Entails P (jump tBlk tVs))
    (hE : b = false → A.logic.Entails P (jump eBlk eVs)) :
    A.logic.Entails P
      (wpTerm A .erased envCtx blkId jump post tailPost (.condBr cond tBlk tArgs eBlk eArgs) env) := by
  simp only [wpTerm, A.emitLeak_erased, A.logic.emp_sepConj, hCond, hTArgs, hEArgs]
  cases hb : b
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hE hb
  · simp only [↓reduceIte]; exact hT hb

/-- Explicit-bytes `Op.store` on exact `ptsTo a .full oldBs` without `Val.encodeLE (envGet env valVar)` residue. -/
protected theorem wpOps_store_full_pulled_erased_bytes {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {w : MemW} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → Prop_} {P atom F : Prop_} {a : BitVec 64} {oldBs newBs : List (BitVec 8)}
    (hPull : P = A.logic.sepConj atom F)
    (hAtom : atom = A.logic.ptsTo a .full oldBs)
    (hAddr : (envGet env addrVar).as64 = a)
    (hLen : oldBs.length = w.bytes)
    (hBytes : Val.encodeLE w (envGet env valVar) = newBs)
    (hCont : A.logic.Entails (A.logic.sepConj (A.logic.ptsTo a .full newBs) F)
      (wpOps A .erased envCtx cfg ab onExit rest env k)) :
    A.logic.Entails P (wpOps A .erased envCtx cfg ab onExit (.store w addrVar valVar :: rest) env k) := by
  refine wpOps_store_full_pulled_erased hPull hAtom hAddr hLen ?_
  rw [hBytes]; exact hCont

/-- Explicit-bytes `Op.storeAtm` on exact `ptsTo a .full oldBs` without `Val.encodeLE (envGet env valVar)` residue. -/
protected theorem wpOps_storeAtm_full_pulled_erased_bytes {Prop_ : Type} {A : V4Arch Prop_}
    {envCtx : A.EnvCtx} {cfg : A.CallCfg} {ab : AllocaId → BitVec 64}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {w : MemW} {ord : AtomOrd} {addrVar valVar : VarId} {rest : List Op} {env : List Val}
    {k : List Val → Prop_} {P atom F : Prop_} {a : BitVec 64} {oldBs newBs : List (BitVec 8)}
    (hPull : P = A.logic.sepConj atom F)
    (hAtom : atom = A.logic.ptsTo a .full oldBs)
    (hAddr : (envGet env addrVar).as64 = a)
    (hLen : oldBs.length = w.bytes)
    (hBytes : Val.encodeLE w (envGet env valVar) = newBs)
    (hCont : A.logic.Entails (A.logic.sepConj (A.logic.ptsTo a .full newBs) F)
      (wpOps A .erased envCtx cfg ab onExit rest env k)) :
    A.logic.Entails P (wpOps A .erased envCtx cfg ab onExit (.storeAtm w ord addrVar valVar :: rest) env k) := by
  refine wpOps_storeAtm_full_pulled_erased hPull hAtom hAddr hLen ?_
  rw [hBytes]; exact hCont

/-- Split an `if c then A else B` entailment goal into `c → P ⊢ A` and `¬ c → P ⊢ B`. -/
theorem entails_ite_split {Prop_ : Type} {L : IpmLogic Prop_} {c : Prop} [Decidable c]
    {P A B : Prop_}
    (hT : c → L.Entails P A) (hF : ¬ c → L.Entails P B) :
    L.Entails P (if c then A else B) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte]; exact hT hc
  · simp only [hc, ↓reduceIte]; exact hF hc

/-- Split a `Bool`-conditioned `if b = true then A else B` entailment into `b = true` and
`b = false` branches (matching the shape emitted by `wpTerm_condBr_erased`). -/
theorem entails_ite_bool_split {Prop_ : Type} {L : IpmLogic Prop_} {b : Bool}
    {P A B : Prop_}
    (hT : b = true → L.Entails P A) (hF : b = false → L.Entails P B) :
    L.Entails P (if b = true then A else B) := by
  cases hb : b
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact hF hb
  · simp only [↓reduceIte]; exact hT hb

end

/-! ## 6. `.erased` WP Stepping Tactics (`wp_erased_*`) -/

public meta section

open Lean Meta Elab Tactic

/-- Reduce an expression ONLY at the pure-IR / env-lookup layer (never touching `SepProp`,
`interp`, `wp*`, or continuations), returning `(e', hEq : e = e')`. -/
def simpPureExprEq? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let mv ← mkFreshExprMVar (← inferType e)
  let eqTy ← mkEq e mv
  let pfMv ← mkFreshExprMVar eqTy
  let ok ← tryRunTacticSilent pfMv.mvarId! (← `(tactic|
    simp only [
      ProofLib.V4.Tactics.stepPurePrefix,
      ProofLib.V4.Tactics.envGet_zero, ProofLib.V4.Tactics.envGet_succ,
      ProofLib.V4.Tactics.envGet_append_nil, ProofLib.V4.Tactics.envGet_append_cons_zero,
      ProofLib.V4.Tactics.envGet_append_cons_succ,
      ProofLib.V4.Tactics.envGetList_nil, ProofLib.V4.Tactics.envGetList_cons,
      ProofLib.V4.Tactics.val_as64_int64,
      ProofLib.V4.Tactics.val_decodeLE_w8, ProofLib.V4.Tactics.val_decodeLE_w16,
      ProofLib.V4.Tactics.val_decodeLE_w32, ProofLib.V4.Tactics.val_decodeLE_w64,
      ProofLib.V4.Tactics.val_decodeLE_w128,
      ProofLib.V4.Tactics.val_encodeLE_w8, ProofLib.V4.Tactics.val_encodeLE_w16,
      ProofLib.V4.Tactics.val_encodeLE_w32, ProofLib.V4.Tactics.val_encodeLE_w64,
      ProofLib.V4.Tactics.val_encodeLE_w128,
      ProofLib.V4.envGet, ProofLib.V4.envGetList,
      ProofLib.V4.Val.as64, ProofLib.V4.Val.as128, ProofLib.V4.Val.asBool_bool, ProofLib.V4.Val.asBool,
      ProofLib.V4.Val.asInt_int, ProofLib.V4.Val.asInt, ProofLib.V4.Val.asNat,
      ProofLib.V4.MemW.bytes,
      ProofLib.V4.argAt, ProofLib.V4.evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.evalUnOp,
      ProofLib.V4.evalCmpPred,
      ProofLib.V4.L2.cmpPredInvert, ProofLib.V4.L2.Fact.resolveAlias_nil,
      List.reverse_nil, List.reverse_cons, List.reverseAux,
      List.map_nil, List.map_cons,
      List.append_nil, List.nil_append, List.cons_append,
      List.getD_cons_zero, List.getD_cons_succ, List.getD_nil,
      List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
      Option.getD_some, Option.getD_none, dite_true,
      Nat.reduceAdd, Nat.zero_add, Nat.add_zero,
      BitVec.ofInt_ofNat, BitVec.add_zero, BitVec.zero_add];
    rfl))
  if ok then
    return some (← instantiateMVars mv, ← instantiateMVars pfMv)
  else
    return none

/-- Reduce an expression ONLY at the pure-IR / env-lookup layer (never touching `SepProp`,
`interp`, `wp*`, or continuations). -/
def simpPureExpr (e : Expr) : MetaM Expr := do
  match ← simpPureExprEq? e with
  | some (e', _) => return e'
  | none => return e

/-- Simplify the `env` (and optional `args`) in the current goal without touching `SepProp` or
nested continuations. Uses `Val.asBool_bool` (rather than unconditionally unfolding `Val.asBool`)
so `condBr` guards stay clean and never trigger kernel deep recursion.
When `normL2` is `true`, also normalizes `L2.cmpPredInvert`, `L2.Fact.resolveAlias []`,
`List.reverseAux`, and `VarId` literal addition. -/
def simpEnvInGoal (normL2 : Bool := false) : TacticM Unit := do
  let _ ← (do
    if normL2 then
      evalTactic (← `(tactic|
        try simp only [
          ProofLib.V4.Tactics.envGet_zero, ProofLib.V4.Tactics.envGet_succ,
          ProofLib.V4.Tactics.envGet_append_nil, ProofLib.V4.Tactics.envGet_append_cons_zero,
          ProofLib.V4.Tactics.envGet_append_cons_succ,
          ProofLib.V4.Tactics.envGetList_nil, ProofLib.V4.Tactics.envGetList_cons,
          ProofLib.V4.Tactics.val_as64_int64,
          ProofLib.V4.Tactics.val_decodeLE_w8, ProofLib.V4.Tactics.val_decodeLE_w16,
          ProofLib.V4.Tactics.val_decodeLE_w32, ProofLib.V4.Tactics.val_decodeLE_w64,
          ProofLib.V4.Tactics.val_decodeLE_w128,
          ProofLib.V4.Tactics.val_encodeLE_w8, ProofLib.V4.Tactics.val_encodeLE_w16,
          ProofLib.V4.Tactics.val_encodeLE_w32, ProofLib.V4.Tactics.val_encodeLE_w64,
          ProofLib.V4.Tactics.val_encodeLE_w128,
          ProofLib.V4.envGet, ProofLib.V4.envGetList,
          ProofLib.V4.Val.as64, ProofLib.V4.Val.as128, ProofLib.V4.Val.asBool,
          ProofLib.V4.Val.asInt_int, ProofLib.V4.Val.asInt, ProofLib.V4.Val.asNat,
          ProofLib.V4.MemW.bytes,
          ProofLib.V4.argAt, ProofLib.V4.evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.evalUnOp,
          ProofLib.V4.evalCmpPred,
          ProofLib.V4.L2.cmpPredInvert, ProofLib.V4.L2.Fact.resolveAlias_nil,
          List.reverse_nil, List.reverse_cons, List.reverseAux,
          List.append_nil, List.nil_append, List.cons_append,
          List.getD_cons_zero, List.getD_cons_succ, List.getD_nil,
          List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
          Option.getD_some, Option.getD_none, dite_true,
          Nat.reduceAdd, Nat.zero_add, Nat.add_zero,
          BitVec.ofInt_ofNat, BitVec.add_zero, BitVec.zero_add]))
    else
      evalTactic (← `(tactic|
        try simp only [
          ProofLib.V4.Tactics.envGet_zero, ProofLib.V4.Tactics.envGet_succ,
          ProofLib.V4.Tactics.envGet_append_nil, ProofLib.V4.Tactics.envGet_append_cons_zero,
          ProofLib.V4.Tactics.envGet_append_cons_succ,
          ProofLib.V4.Tactics.envGetList_nil, ProofLib.V4.Tactics.envGetList_cons,
          ProofLib.V4.Tactics.val_as64_int64,
          ProofLib.V4.Tactics.val_decodeLE_w8, ProofLib.V4.Tactics.val_decodeLE_w16,
          ProofLib.V4.Tactics.val_decodeLE_w32, ProofLib.V4.Tactics.val_decodeLE_w64,
          ProofLib.V4.Tactics.val_decodeLE_w128,
          ProofLib.V4.Tactics.val_encodeLE_w8, ProofLib.V4.Tactics.val_encodeLE_w16,
          ProofLib.V4.Tactics.val_encodeLE_w32, ProofLib.V4.Tactics.val_encodeLE_w64,
          ProofLib.V4.Tactics.val_encodeLE_w128,
          ProofLib.V4.envGet, ProofLib.V4.envGetList,
          ProofLib.V4.Val.as64, ProofLib.V4.Val.as128, ProofLib.V4.Val.asBool,
          ProofLib.V4.Val.asInt_int, ProofLib.V4.Val.asInt, ProofLib.V4.Val.asNat,
          ProofLib.V4.MemW.bytes,
          ProofLib.V4.argAt, ProofLib.V4.evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.evalUnOp,
          ProofLib.V4.evalCmpPred,
          List.reverse_nil, List.reverse_cons,
          List.append_nil, List.nil_append, List.cons_append,
          List.getD_cons_zero, List.getD_cons_succ, List.getD_nil,
          List.getElem?_cons_zero, List.getElem?_cons_succ, List.getElem?_nil,
          Option.getD_some, Option.getD_none, dite_true,
          BitVec.ofInt_ofNat, BitVec.add_zero, BitVec.zero_add]))
    pure ()) <|> pure ()

/-- Check whether `nm` is one of the seven `ProofLib.V4.Term` constructors. -/
def isTermCtorName (nm : Name) : Bool :=
  nm == ``ProofLib.V4.Term.br ||
  nm == ``ProofLib.V4.Term.condBr ||
  nm == ``ProofLib.V4.Term.switch ||
  nm == ``ProofLib.V4.Term.ret ||
  nm == ``ProofLib.V4.Term.tailCall ||
  nm == ``ProofLib.V4.Term.tailCallInd ||
  nm == ``ProofLib.V4.Term.unreachable

/-- Reduce a `Term` expression (including structure projections like `(L2.dceBlock ...).term`) to
its head `ProofLib.V4.Term.*` constructor when possible. -/
def whnfTermExpr (e : Expr) : MetaM Expr := do
  let e' := (← whnfR e.consumeMData).consumeMData
  if e'.isProj then
    return (← withTransparency .default <| whnf e').consumeMData
  match e'.getAppFn.constName? with
  | some nm =>
    if isTermCtorName nm then
      return e'
    else
      return (← withTransparency .default <| whnf e').consumeMData
  | none =>
    return (← withTransparency .default <| whnf e').consumeMData

/-- Check if a `LeakModel` argument is syntactically `LeakModel.erased`. -/
def isLeakModelErased (lm : Expr) : MetaM Bool := do
  let lm' := (← whnfR lm.consumeMData).consumeMData
  return lm'.getAppFn.constName? == some ``ProofLib.V4.LeakModel.erased

/-- Inspect the leading op of a `List Op` expression without unfolding unrelated terms.
Returns `some (headOp, restOps)` if `ops` reduces to `List.cons headOp restOps`. -/
def matchOpCons? (ops : Expr) : MetaM (Option (Expr × Expr)) := do
  let ops' := (← whnfR ops.consumeMData).consumeMData
  if ops'.isAppOfArity ``List.cons 3 then
    return some (ops'.getAppArgs[1]!.consumeMData, ops'.getAppArgs[2]!.consumeMData)
  let ops'' := (← withTransparency .default <| whnf ops').consumeMData
  if ops''.isAppOfArity ``List.cons 3 then
    return some (ops''.getAppArgs[1]!.consumeMData, ops''.getAppArgs[2]!.consumeMData)
  return none

/-- Check if a `List Op` expression is `List.nil`. -/
def isOpNil (ops : Expr) : MetaM Bool := do
  let ops' := (← whnfR ops.consumeMData).consumeMData
  if ops'.isAppOfArity ``List.nil 1 then return true
  let ops'' := (← withTransparency .default <| whnf ops').consumeMData
  return ops''.isAppOfArity ``List.nil 1

/-- Prove an address equality `(envGet env addrVar).as64 = target` silently (via `rfl`, `simp`, or `bv_omega`). -/
def proveAddrEq? (lhs rhs : Expr) : MetaM (Option Expr) := do
  let ty ← mkEq lhs rhs
  if ← isDefEq lhs rhs then
    return some (← mkEqRefl lhs)
  let mv ← mkFreshExprMVar ty
  if ← tryRunTacticSilent mv.mvarId! (← `(tactic|
      simp only [ProofLib.V4.envGet, ProofLib.V4.Val.as64,
        List.getD_cons_zero, List.getD_cons_succ,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some,
        BitVec.ofInt_ofNat, BitVec.ofNat_add, BitVec.add_zero, BitVec.zero_add, BitVec.add_assoc];
      first | rfl | bv_omega)) then
    return some (← instantiateMVars mv)
  return none

/-- Prove a `BitVec 64` address equality `tgt = base + BitVec.ofNat 64 off`. -/
def proveBasePlusOffEq? (tgt base : Expr) (off : Nat) : MetaM (Option Expr) := do
  let rhs ← mkAppM ``HAdd.hAdd #[base, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit off)]
  proveAddrEq? tgt rhs

/-- Prove a `BitVec 64` address equality `tgt = base + BitVec.ofNat 64 idxExpr` (symbolic `Nat`). -/
def proveBasePlusSymOffEq? (tgt base idxExpr : Expr) : MetaM (Option Expr) := do
  let rhs ← mkAppM ``HAdd.hAdd #[base, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) idxExpr]
  proveAddrEq? tgt rhs

/-- Unpack a concrete `List Expr` prefix (`v₀ :: v₁ :: ... :: tail`) into `(elems, tail?)`,
reducing leading `List.reverse` / `List.reverseAux` / `List.map` when present. -/
partial def unpackListPrefix (e : Expr) (normL2 : Bool := false) : MetaM (List Expr × Option Expr) := do
  let mut e' := (← whnfR e.consumeMData).consumeMData
  if normL2 && !(e'.isAppOfArity ``List.nil 1 || e'.isAppOfArity ``List.cons 3) then
    match e'.getAppFn.constName? with
    | some ``List.reverse
    | some ``List.reverseAux
    | some ``List.map
    | some ``List.append
    | some ``HAppend.hAppend =>
      e' := (← withTransparency .default <| whnf e').consumeMData
    | _ => pure ()
  if e'.isAppOfArity ``List.nil 1 then
    return ([], none)
  else if e'.isAppOfArity ``List.cons 3 then
    let hd := e'.getAppArgs[1]!
    let (tl, tail?) ← unpackListPrefix e'.getAppArgs[2]! normL2
    return (hd :: tl, tail?)
  else
    return ([], some e)

/-- Re-pack `(elems, tail?)` into a `List ty` expression. -/
def packListPrefix (ty : Expr) (elems : List Expr) (tail? : Option Expr) : Expr :=
  let base := match tail? with
    | some t => t
    | none => mkApp (mkConst ``List.nil [0]) ty
  elems.foldr (fun x acc => mkApp3 (mkConst ``List.cons [0]) ty x acc) base

/-- Unpack a literal `List VarId` (`List Nat`) into `Option (List Nat)`, reducing closed list
expressions (such as `List.map (Fact.resolveAlias []) [...]` and `List.reverse`) when `normL2` is `true`. -/
partial def unpackNatList? (e : Expr) (normL2 : Bool := true) : MetaM (Option (List Nat)) := do
  let mut e' := (← whnfR e.consumeMData).consumeMData
  if normL2 && !(e'.isAppOfArity ``List.nil 1 || e'.isAppOfArity ``List.cons 3) then
    e' := (← withTransparency .default <| whnf e').consumeMData
  if e'.isAppOfArity ``List.nil 1 then
    return some []
  else if e'.isAppOfArity ``List.cons 3 then
    if !normL2 && (e'.getAppArgs[1]!.find? fun x =>
        x.isConstOf ``ProofLib.V4.L2.Fact.resolveAlias ||
        x.isConstOf ``ProofLib.V4.L2.Fact.resolveAliasAux).isSome then
      return none
    let some n ← evalNatLit? e'.getAppArgs[1]! | return none
    let some rest ← unpackNatList? e'.getAppArgs[2]! normL2 | return none
    return some (n :: rest)
  else
    return none

/-- Extract the bit width of a concrete `ProofLib.V4.W` constructor. -/
private def concreteWBits? (w : Expr) : MetaM (Option Nat) := do
  let w' := (← withTransparency .default <| whnf w.consumeMData).consumeMData
  match w'.getAppFn.constName? with
  | some ``ProofLib.V4.W.w8 => return some 8
  | some ``ProofLib.V4.W.w16 => return some 16
  | some ``ProofLib.V4.W.w32 => return some 32
  | some ``ProofLib.V4.W.w64 => return some 64
  | _ => return none

/-- Extract the underlying `Nat` literal from a concrete `BitVec n` literal (`k#w` / `BitVec.ofNat w k`). -/
private def evalBvLitVal? (e : Expr) : MetaM (Option Nat) := do
  let e' := (← whnfR e.consumeMData).consumeMData
  match e'.getAppFn.constName?, e'.getAppArgs with
  | some ``BitVec.ofNat, #[_, n] => evalNatLit? n
  | some ``OfNat.ofNat, #[_, n, _] => evalNatLit? n
  | _, _ => return none

/-- Extract a non-negative `Nat` literal from an `Int` literal (`0`, `Int.ofNat n`, `OfNat.ofNat Int n`). -/
private def evalIntNonNegLit? (e : Expr) : MetaM (Option Nat) := do
  let e' := (← whnfR e.consumeMData).consumeMData
  match e'.getAppFn.constName?, e'.getAppArgs with
  | some ``Int.ofNat, #[n] => evalNatLit? n
  | some ``OfNat.ofNat, #[_, n, _] => evalNatLit? n
  | _, _ => return none

/-! ### Constructor-Guided Linear `L2` Block Reducer (`reduceL2BlockProof`, `v4_reduce_l2_block`) -/

private def normNatExpr (e : Expr) : MetaM (Expr × Option Nat) := do
  if let some n ← evalNatLit? e then
    return (mkNatLit n, some n)
  let e' := (← withTransparency .default <| whnf e.consumeMData).consumeMData
  if let some n := e'.rawNatLit? then
    return (mkNatLit n, some n)
  if let some n := e'.nat? then
    return (mkNatLit n, some n)
  return (e', none)

private def normBoolExpr (e : Expr) : MetaM (Expr × Option Bool) := do
  let e' := (← withTransparency .default <| whnf e.consumeMData).consumeMData
  match e'.constName? with
  | some ``Bool.true => return (mkConst ``Bool.true, some true)
  | some ``Bool.false => return (mkConst ``Bool.false, some false)
  | _ => return (e', none)

private def normIntExpr (e : Expr) : MetaM Expr := do
  let e' := (← withTransparency .default <| whnf e.consumeMData).consumeMData
  match e'.getAppFn.constName?, e'.getAppArgs with
  | some ``Int.ofNat, #[n] =>
    let (n', _) ← normNatExpr n
    return mkApp (mkConst ``Int.ofNat) n'
  | some ``Int.negSucc, #[n] =>
    let (n', _) ← normNatExpr n
    return mkApp (mkConst ``Int.negSucc) n'
  | _, _ => return e'

/-- Normalize a concrete `BitVec wBits` payload to canonical `BitVec.ofNat wBits k` without
leaving `BitVec.ofFin` / `Fin.mk` internals in the reduced IR. Symbolic payloads stay untouched. -/
private def normBvExpr (wBits : Nat) (e : Expr) : MetaM Expr := do
  let e0 := e.consumeMData
  match e0.getAppFn.constName?, e0.getAppArgs with
  | some ``BitVec.ofNat, #[_, n] =>
    if let some k ← evalNatLit? n then
      return mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit wBits) (mkNatLit (k % (2 ^ wBits)))
  | some ``OfNat.ofNat, #[_, n, _] =>
    if let some k ← evalNatLit? n then
      return mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit wBits) (mkNatLit (k % (2 ^ wBits)))
  | _, _ => pure ()
  let e' := (← withTransparency .default <| whnf e0).consumeMData
  if e'.isAppOfArity ``BitVec.ofFin 2 then
    let finE := (← withTransparency .default <| whnf e'.getAppArgs[1]!).consumeMData
    if finE.isAppOfArity ``Fin.mk 3 then
      if let some k ← evalNatLit? finE.getAppArgs[1]! then
        return mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit wBits) (mkNatLit k)
  return e0

private def normCtor0 (e : Expr) : MetaM Expr :=
  return (← withTransparency .default <| whnf e.consumeMData).consumeMData

private partial def normListExpr (ty : Expr) (normElem : Expr → MetaM Expr) (e : Expr) : MetaM Expr := do
  let e' := (← withTransparency .default <| whnf e.consumeMData).consumeMData
  if e'.isAppOfArity ``List.nil 1 then
    return mkApp (mkConst ``List.nil [0]) ty
  else if e'.isAppOfArity ``List.cons 3 then
    let hd' ← normElem e'.getAppArgs[1]!
    let tl' ← normListExpr ty normElem e'.getAppArgs[2]!
    return mkApp3 (mkConst ``List.cons [0]) ty hd' tl'
  else
    return e'

private def normNatListExpr (e : Expr) : MetaM Expr :=
  normListExpr (mkConst ``Nat) (fun x => Prod.fst <$> normNatExpr x) e

private def normBoolListExpr (e : Expr) : MetaM Expr :=
  normListExpr (mkConst ``Bool) (fun x => Prod.fst <$> normBoolExpr x) e

private def normTyExpr (e : Expr) : MetaM Expr := do
  let e' ← normCtor0 e
  match e'.getAppFn.constName?, e'.getAppArgs with
  | some ``ProofLib.V4.Ty.int, #[w] =>
    return mkApp (mkConst ``ProofLib.V4.Ty.int) (← normCtor0 w)
  | some ``ProofLib.V4.Ty.v128, #[] => return mkConst ``ProofLib.V4.Ty.v128
  | some ``ProofLib.V4.Ty.bool, #[] => return mkConst ``ProofLib.V4.Ty.bool
  | _, _ => return e'

private def normCorePureOpExpr (e : Expr) : MetaM Expr := do
  let e' ← normCtor0 e
  match e'.getAppFn.constName?, e'.getAppArgs with
  | some ``ProofLib.V4.CorePureOp.const, #[w, v] =>
    let w' ← normCtor0 w
    let v' ← match ← concreteWBits? w' with
      | some wBits => normBvExpr wBits v
      | none => pure v.consumeMData
    return mkApp2 (mkConst ``ProofLib.V4.CorePureOp.const) w' v'
  | some ``ProofLib.V4.CorePureOp.const128, #[v] =>
    return mkApp (mkConst ``ProofLib.V4.CorePureOp.const128) (← normBvExpr 128 v)
  | some ``ProofLib.V4.CorePureOp.constBool, #[b] =>
    return mkApp (mkConst ``ProofLib.V4.CorePureOp.constBool) (← normBoolExpr b).1
  | some ``ProofLib.V4.CorePureOp.symAddr, #[sym, off] =>
    return mkApp2 (mkConst ``ProofLib.V4.CorePureOp.symAddr) (← normNatExpr sym).1 (← normIntExpr off)
  | some ``ProofLib.V4.CorePureOp.allocaAddr, #[slot, off] =>
    return mkApp2 (mkConst ``ProofLib.V4.CorePureOp.allocaAddr) (← normNatExpr slot).1 (← normIntExpr off)
  | some ``ProofLib.V4.CorePureOp.tlsBase, #[] =>
    return mkConst ``ProofLib.V4.CorePureOp.tlsBase
  | some ``ProofLib.V4.CorePureOp.bin, #[bop, w] =>
    return mkApp2 (mkConst ``ProofLib.V4.CorePureOp.bin) (← normCtor0 bop) (← normCtor0 w)
  | some ``ProofLib.V4.CorePureOp.un, #[uop, w] =>
    return mkApp2 (mkConst ``ProofLib.V4.CorePureOp.un) (← normCtor0 uop) (← normCtor0 w)
  | some ``ProofLib.V4.CorePureOp.adc, #[w] =>
    return mkApp (mkConst ``ProofLib.V4.CorePureOp.adc) (← normCtor0 w)
  | some ``ProofLib.V4.CorePureOp.adcCarry, #[w] =>
    return mkApp (mkConst ``ProofLib.V4.CorePureOp.adcCarry) (← normCtor0 w)
  | some ``ProofLib.V4.CorePureOp.adcOvf, #[w] =>
    return mkApp (mkConst ``ProofLib.V4.CorePureOp.adcOvf) (← normCtor0 w)
  | some ``ProofLib.V4.CorePureOp.sbb, #[w] =>
    return mkApp (mkConst ``ProofLib.V4.CorePureOp.sbb) (← normCtor0 w)
  | some ``ProofLib.V4.CorePureOp.sbbBorrow, #[w] =>
    return mkApp (mkConst ``ProofLib.V4.CorePureOp.sbbBorrow) (← normCtor0 w)
  | some ``ProofLib.V4.CorePureOp.sbbOvf, #[w] =>
    return mkApp (mkConst ``ProofLib.V4.CorePureOp.sbbOvf) (← normCtor0 w)
  | some ``ProofLib.V4.CorePureOp.cmp, #[p, w] =>
    return mkApp2 (mkConst ``ProofLib.V4.CorePureOp.cmp) (← normCtor0 p) (← normCtor0 w)
  | some ``ProofLib.V4.CorePureOp.ovf, #[p, w] =>
    return mkApp2 (mkConst ``ProofLib.V4.CorePureOp.ovf) (← normCtor0 p) (← normCtor0 w)
  | some ``ProofLib.V4.CorePureOp.zext, #[src, dst] =>
    return mkApp2 (mkConst ``ProofLib.V4.CorePureOp.zext) (← normCtor0 src) (← normCtor0 dst)
  | some ``ProofLib.V4.CorePureOp.sext, #[src, dst] =>
    return mkApp2 (mkConst ``ProofLib.V4.CorePureOp.sext) (← normCtor0 src) (← normCtor0 dst)
  | some ``ProofLib.V4.CorePureOp.trunc, #[src, dst] =>
    return mkApp2 (mkConst ``ProofLib.V4.CorePureOp.trunc) (← normCtor0 src) (← normCtor0 dst)
  | some ``ProofLib.V4.CorePureOp.insertBits, #[w, lo, width] =>
    return mkApp3 (mkConst ``ProofLib.V4.CorePureOp.insertBits)
      (← normCtor0 w) (← normNatExpr lo).1 (← normNatExpr width).1
  | some ``ProofLib.V4.CorePureOp.insertLane128, #[lo, width] =>
    return mkApp2 (mkConst ``ProofLib.V4.CorePureOp.insertLane128)
      (← normNatExpr lo).1 (← normNatExpr width).1
  | some ``ProofLib.V4.CorePureOp.parity8, #[] =>
    return mkConst ``ProofLib.V4.CorePureOp.parity8
  | some ``ProofLib.V4.CorePureOp.select, #[ty] =>
    return mkApp (mkConst ``ProofLib.V4.CorePureOp.select) (← normTyExpr ty)
  | some ``ProofLib.V4.CorePureOp.boolNot, #[] => return mkConst ``ProofLib.V4.CorePureOp.boolNot
  | some ``ProofLib.V4.CorePureOp.boolAnd, #[] => return mkConst ``ProofLib.V4.CorePureOp.boolAnd
  | some ``ProofLib.V4.CorePureOp.boolOr, #[] => return mkConst ``ProofLib.V4.CorePureOp.boolOr
  | some ``ProofLib.V4.CorePureOp.boolXor, #[] => return mkConst ``ProofLib.V4.CorePureOp.boolXor
  | _, _ => return e'

private def normOpExpr (e : Expr) : MetaM Expr := do
  let e' ← normCtor0 e
  match e'.getAppFn.constName?, e'.getAppArgs with
  | some ``ProofLib.V4.Op.pure, #[pop, args] =>
    return mkApp2 (mkConst ``ProofLib.V4.Op.pure) (← normCorePureOpExpr pop) (← normNatListExpr args)
  | some ``ProofLib.V4.Op.undef, #[ty] =>
    return mkApp (mkConst ``ProofLib.V4.Op.undef) (← normTyExpr ty)
  | some ``ProofLib.V4.Op.assert, #[cond] =>
    return mkApp (mkConst ``ProofLib.V4.Op.assert) (← normNatExpr cond).1
  | some ``ProofLib.V4.Op.load, #[w, addr] =>
    return mkApp2 (mkConst ``ProofLib.V4.Op.load) (← normCtor0 w) (← normNatExpr addr).1
  | some ``ProofLib.V4.Op.store, #[w, addr, val] =>
    return mkApp3 (mkConst ``ProofLib.V4.Op.store) (← normCtor0 w) (← normNatExpr addr).1 (← normNatExpr val).1
  | some ``ProofLib.V4.Op.loadAtm, #[w, ord, addr] =>
    return mkApp3 (mkConst ``ProofLib.V4.Op.loadAtm) (← normCtor0 w) (← normCtor0 ord) (← normNatExpr addr).1
  | some ``ProofLib.V4.Op.storeAtm, #[w, ord, addr, val] =>
    return mkApp4 (mkConst ``ProofLib.V4.Op.storeAtm)
      (← normCtor0 w) (← normCtor0 ord) (← normNatExpr addr).1 (← normNatExpr val).1
  | some ``ProofLib.V4.Op.rmwAtm, #[op, w, ord, addr, val] =>
    return mkApp5 (mkConst ``ProofLib.V4.Op.rmwAtm)
      (← normCtor0 op) (← normCtor0 w) (← normCtor0 ord) (← normNatExpr addr).1 (← normNatExpr val).1
  | some ``ProofLib.V4.Op.casAtm, #[w, os, of, addr, exp, des] =>
    return mkAppN (mkConst ``ProofLib.V4.Op.casAtm)
      #[← normCtor0 w, ← normCtor0 os, ← normCtor0 of,
        (← normNatExpr addr).1, (← normNatExpr exp).1, (← normNatExpr des).1]
  | some ``ProofLib.V4.Op.storeExcl, #[w, ord, addr, val] =>
    return mkApp4 (mkConst ``ProofLib.V4.Op.storeExcl)
      (← normCtor0 w) (← normCtor0 ord) (← normNatExpr addr).1 (← normNatExpr val).1
  | some ``ProofLib.V4.Op.call, #[sym, cc, args] =>
    return mkApp3 (mkConst ``ProofLib.V4.Op.call)
      (← normNatExpr sym).1 (← normNatExpr cc).1 (← normNatListExpr args)
  | some ``ProofLib.V4.Op.callInd, #[tgt, cc, args] =>
    return mkApp3 (mkConst ``ProofLib.V4.Op.callInd)
      (← normNatExpr tgt).1 (← normNatExpr cc).1 (← normNatListExpr args)
  | some ``ProofLib.V4.Op.syscall, #[nr, args] =>
    return mkApp2 (mkConst ``ProofLib.V4.Op.syscall) (← normNatExpr nr).1 (← normNatListExpr args)
  | some ``ProofLib.V4.Op.isaRaw, #[id, args] =>
    return mkApp2 (mkConst ``ProofLib.V4.Op.isaRaw) (← normNatExpr id).1 (← normNatListExpr args)
  | _, _ => return e'

private def normOpListExpr (e : Expr) : MetaM Expr :=
  normListExpr (mkConst ``ProofLib.V4.Op) normOpExpr e

private def normTargetPairExpr (e : Expr) : MetaM Expr := do
  let e' ← normCtor0 e
  if e'.isAppOfArity ``Prod.mk 4 then
    let as := e'.getAppArgs
    return mkApp4 (mkConst ``Prod.mk [0, 0]) as[0]! as[1]!
      (← normNatExpr as[2]!).1 (← normNatListExpr as[3]!)
  return e'

private def normTermExpr (e : Expr) : MetaM Expr := do
  let e' ← whnfTermExpr e
  match e'.getAppFn.constName?, e'.getAppArgs with
  | some ``ProofLib.V4.Term.br, #[tgt, args] =>
    return mkApp2 (mkConst ``ProofLib.V4.Term.br) (← normNatExpr tgt).1 (← normNatListExpr args)
  | some ``ProofLib.V4.Term.condBr, #[c, tb, ta, eb, ea] =>
    return mkApp5 (mkConst ``ProofLib.V4.Term.condBr)
      (← normNatExpr c).1 (← normNatExpr tb).1 (← normNatListExpr ta)
      (← normNatExpr eb).1 (← normNatListExpr ea)
  | some ``ProofLib.V4.Term.switch, #[scrut, arms, defTgt] =>
    let pairTy := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) (mkApp (mkConst ``List [0]) (mkConst ``Nat))
    let arms' ← normListExpr pairTy normTargetPairExpr arms
    let def' ← do
      let d ← normCtor0 defTgt
      if d.isAppOfArity ``Option.none 1 then
        pure (mkApp (mkConst ``Option.none [0]) pairTy)
      else if d.isAppOfArity ``Option.some 2 then
        pure (mkApp2 (mkConst ``Option.some [0]) pairTy (← normTargetPairExpr d.getAppArgs[1]!))
      else
        pure d
    return mkApp3 (mkConst ``ProofLib.V4.Term.switch) (← normNatExpr scrut).1 arms' def'
  | some ``ProofLib.V4.Term.ret, #[vals] =>
    return mkApp (mkConst ``ProofLib.V4.Term.ret) (← normNatListExpr vals)
  | some ``ProofLib.V4.Term.tailCall, #[sym, cc, args] =>
    return mkApp3 (mkConst ``ProofLib.V4.Term.tailCall)
      (← normNatExpr sym).1 (← normNatExpr cc).1 (← normNatListExpr args)
  | some ``ProofLib.V4.Term.tailCallInd, #[tgt, cc, args] =>
    return mkApp3 (mkConst ``ProofLib.V4.Term.tailCallInd)
      (← normNatExpr tgt).1 (← normNatExpr cc).1 (← normNatListExpr args)
  | some ``ProofLib.V4.Term.unreachable, #[] =>
    return mkConst ``ProofLib.V4.Term.unreachable
  | _, _ => return e'

private def normV4BlockExpr (e : Expr) : MetaM Expr := do
  let e' ← normCtor0 e
  if e'.isAppOfArity ``ProofLib.V4.V4Block.mk 3 then
    let as := e'.getAppArgs
    let params' ← normListExpr (mkConst ``ProofLib.V4.Ty) normTyExpr as[0]!
    let ops' ← normOpListExpr as[1]!
    let term' ← normTermExpr as[2]!
    return mkApp3 (mkConst ``ProofLib.V4.V4Block.mk) params' ops' term'
  return e'

/-- Reduce one iteration of `L2.storeCoalesceBlockStep blk` linearly via
`storeCoalesceBlockStep_eq_{changed,unchanged}`, returning `(blk', hStep, changed)`. -/
private def reduceStoreCoalesceStepProof? (blk : Expr) : MetaM (Option (Expr × Expr × Bool)) := do
  if !blk.isAppOfArity ``ProofLib.V4.V4Block.mk 3 then return none
  let params := blk.getAppArgs[0]!
  let ops := blk.getAppArgs[1]!
  let term := blk.getAppArgs[2]!
  let (c0Expr, some c0) ← normNatExpr (mkApp (mkConst ``ProofLib.V4.L2.countStores) ops) | return none
  if c0 == 0 then
    let hZero ← mkEqRefl (mkNatLit 0)
    let hStep := mkApp2 (mkConst ``ProofLib.V4.L2.storeCoalesceBlockStep_of_countStores_zero) blk hZero
    return some (blk, hStep, false)
  let nilPending := mkApp (mkConst ``List.nil [0])
    (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``ProofLib.V4.MemW)
      (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) (mkConst ``Nat)))
  let hoistApp := mkApp2 (mkConst ``ProofLib.V4.L2.hoistPurePastStoresAux) ops nilPending
  let ops1 ← normOpListExpr hoistApp
  let hHoist ← mkEqRefl ops1
  let nilFacts := mkApp (mkConst ``List.nil [0]) (mkConst ``ProofLib.V4.L2.Fact)
  let coalApp := mkApp3 (mkConst ``ProofLib.V4.L2.storeCoalesceOps) nilFacts ops1 term
  let coalWhnf ← normCtor0 coalApp
  if !coalWhnf.isAppOfArity ``Prod.mk 4 then return none
  let ops' ← normOpListExpr coalWhnf.getAppArgs[2]!
  let term' ← normTermExpr coalWhnf.getAppArgs[3]!
  let listOpTy := mkApp (mkConst ``List [0]) (mkConst ``ProofLib.V4.Op)
  let termTy := mkConst ``ProofLib.V4.Term
  let pairExpr := mkApp4 (mkConst ``Prod.mk [0, 0]) listOpTy termTy ops' term'
  let hCoal ← mkEqRefl pairExpr
  let (c'Expr, some c') ← normNatExpr (mkApp (mkConst ``ProofLib.V4.L2.countStores) ops') | return none
  let hC0 ← mkEqRefl c0Expr
  let hC' ← mkEqRefl c'Expr
  if c' < c0 then
    let hLt ← mkEqRefl (mkConst ``Bool.true)
    let blk' := mkApp3 (mkConst ``ProofLib.V4.V4Block.mk) params ops' term'
    let hStep := mkAppN (mkConst ``ProofLib.V4.L2.storeCoalesceBlockStep_eq_changed)
      #[blk, ops1, ops', term', c0Expr, c'Expr, hHoist, hCoal, hC0, hC', hLt]
    return some (blk', hStep, true)
  else
    let hGe ← mkEqRefl (mkConst ``Bool.false)
    let hStep := mkAppN (mkConst ``ProofLib.V4.L2.storeCoalesceBlockStep_eq_unchanged)
      #[blk, ops1, ops', term', c0Expr, c'Expr, hHoist, hCoal, hC0, hC', hGe]
    return some (blk, hStep, false)

/-- Reduce a single `L2.runL2PassBlock lm hints passExpr blk` linearly into `(blkOut, hStep)`. -/
def reduceL2PassBlockProof? (lm hints passExpr blk : Expr) : MetaM (Option (Expr × Expr)) := do
  let p ← normCtor0 passExpr
  match p.constName? with
  | some ``ProofLib.V4.L2.L2PassKind.storeCoalesce =>
    let (_, some en) ← normBoolExpr (mkApp (mkConst ``ProofLib.V4.L2.L2Hints.storeCoalesceEnabled) hints)
      | return none
    if !en then
      let hDis ← mkEqRefl (mkConst ``Bool.false)
      return some (blk, mkApp4 (mkConst ``ProofLib.V4.L2.runL2PassBlock_storeCoalesce_disabled) lm hints blk hDis)
    let lm' ← normCtor0 lm
    if lm'.constName? == some ``ProofLib.V4.LeakModel.traced then
      return some (blk, mkApp2 (mkConst ``ProofLib.V4.L2.runL2PassBlock_storeCoalesce_traced) hints blk)
    if lm'.constName? != some ``ProofLib.V4.LeakModel.erased then
      return none
    let hEn ← mkEqRefl (mkConst ``Bool.true)
    let opsExpr := if blk.isAppOfArity ``ProofLib.V4.V4Block.mk 3 then blk.getAppArgs[1]!
      else mkApp (mkConst ``ProofLib.V4.V4Block.ops) blk
    let (_, some c0) ← normNatExpr (mkApp (mkConst ``ProofLib.V4.L2.countStores) opsExpr) | return none
    if c0 == 0 then
      let hZero ← mkEqRefl (mkNatLit 0)
      return some (blk, mkApp4 (mkConst ``ProofLib.V4.L2.runL2PassBlock_storeCoalesce_erased_of_countStores_zero)
        hints blk hEn hZero)
    let some (b1, h1, ch1) ← reduceStoreCoalesceStepProof? blk | return none
    if !ch1 then
      let h4 := mkApp2 (mkConst ``ProofLib.V4.L2.storeCoalesceBlock_of_step_eq_self) blk h1
      return some (blk, mkApp5 (mkConst ``ProofLib.V4.L2.runL2PassBlock_storeCoalesce_erased_eq)
        hints blk blk hEn h4)
    let some (b2, h2, ch2) ← reduceStoreCoalesceStepProof? b1 | return none
    let (b3, h3, b4, h4) ←
      if !ch2 then
        pure (b1, h2, b1, h2)
      else
        let some (b3', h3', ch3) ← reduceStoreCoalesceStepProof? b2 | return none
        if !ch3 then
          pure (b2, h3', b2, h3')
        else
          let some (b4', h4', _) ← reduceStoreCoalesceStepProof? b3' | return none
          pure (b3', h3', b4', h4')
    let hAll := mkAppN (mkConst ``ProofLib.V4.L2.storeCoalesceBlock_eq)
      #[blk, b1, b2, b3, b4, h1, h2, h3, h4]
    return some (b4, mkApp5 (mkConst ``ProofLib.V4.L2.runL2PassBlock_storeCoalesce_erased_eq)
      hints blk b4 hEn hAll)
  | some ``ProofLib.V4.L2.L2PassKind.deadCodeElim =>
    if !blk.isAppOfArity ``ProofLib.V4.V4Block.mk 3 then return none
    let params := blk.getAppArgs[0]!
    let ops := blk.getAppArgs[1]!
    let term := blk.getAppArgs[2]!
    let rawTable := mkApp (mkConst ``ProofLib.V4.L2.rawTableLookup)
      (mkApp (mkConst ``ProofLib.V4.L2.L2Hints.rawTable) hints)
    let planExpr ← normBoolListExpr (mkApp3 (mkConst ``ProofLib.V4.L2.computeDcePlan) lm rawTable blk)
    let hPlan ← mkEqRefl planExpr
    let nilBool := mkApp (mkConst ``List.nil [0]) (mkConst ``Bool)
    let applyOpsWhnf ← normCtor0
      (mkApp5 (mkConst ``ProofLib.V4.L2.applyDceOps) lm rawTable nilBool planExpr ops)
    if applyOpsWhnf.isAppOfArity ``Option.some 2 then
      let pairWhnf ← normCtor0 applyOpsWhnf.getAppArgs[1]!
      if pairWhnf.isAppOfArity ``Prod.mk 4 then
        let ops' ← normOpListExpr pairWhnf.getAppArgs[2]!
        let maskEnd ← normBoolListExpr pairWhnf.getAppArgs[3]!
        let listOpTy := mkApp (mkConst ``List [0]) (mkConst ``ProofLib.V4.Op)
        let listBoolTy := mkApp (mkConst ``List [0]) (mkConst ``Bool)
        let pairTy := mkApp2 (mkConst ``Prod [0, 0]) listOpTy listBoolTy
        let pairVal := mkApp4 (mkConst ``Prod.mk [0, 0]) listOpTy listBoolTy ops' maskEnd
        let hOps ← mkEqRefl (mkApp2 (mkConst ``Option.some [0]) pairTy pairVal)
        let remapFn := mkApp (mkConst ``ProofLib.V4.L2.remapVar) maskEnd
        let termWhnf ← normCtor0 (mkApp2 (mkConst ``ProofLib.V4.L2.termRemapVarsM) remapFn term)
        if termWhnf.isAppOfArity ``Option.some 2 then
          let term' ← normTermExpr termWhnf.getAppArgs[1]!
          let hTerm ← mkEqRefl (mkApp2 (mkConst ``Option.some [0]) (mkConst ``ProofLib.V4.Term) term')
          let bOut := mkApp3 (mkConst ``ProofLib.V4.V4Block.mk) params ops' term'
          let hDce := mkAppN (mkConst ``ProofLib.V4.L2.dceBlock_eq)
            #[lm, rawTable, blk, planExpr, maskEnd, ops', term', hPlan, hOps, hTerm]
          let hStep := mkApp5 (mkConst ``ProofLib.V4.L2.runL2PassBlock_dce_eq) lm hints blk bOut hDce
          return some (bOut, hStep)
    -- Fallback when `applyDcePlan` returns `none`.
    let outWhnf ← normCtor0 (mkApp4 (mkConst ``ProofLib.V4.L2.applyDcePlan) lm rawTable planExpr blk)
    let blkTy := mkConst ``ProofLib.V4.V4Block
    if outWhnf.isAppOfArity ``Option.none 1 then
      let noneExpr := mkApp (mkConst ``Option.none [0]) blkTy
      let hApply ← mkEqRefl noneExpr
      let hDce := mkAppN (mkConst ``ProofLib.V4.L2.dceBlock_eq_of_apply)
        #[lm, rawTable, blk, planExpr, noneExpr, hPlan, hApply]
      let hStep := mkApp5 (mkConst ``ProofLib.V4.L2.runL2PassBlock_dce_eq) lm hints blk blk hDce
      return some (blk, hStep)
    else if outWhnf.isAppOfArity ``Option.some 2 then
      let bOut ← normV4BlockExpr outWhnf.getAppArgs[1]!
      let someExpr := mkApp2 (mkConst ``Option.some [0]) blkTy bOut
      let hApply ← mkEqRefl someExpr
      let hDce := mkAppN (mkConst ``ProofLib.V4.L2.dceBlock_eq_of_apply)
        #[lm, rawTable, blk, planExpr, someExpr, hPlan, hApply]
      let hStep := mkApp5 (mkConst ``ProofLib.V4.L2.runL2PassBlock_dce_eq) lm hints blk bOut hDce
      return some (bOut, hStep)
    return none
  | some ``ProofLib.V4.L2.L2PassKind.explodedFlagCmpFusion
  | some ``ProofLib.V4.L2.L2PassKind.partialRegInsertFold
  | some ``ProofLib.V4.L2.L2PassKind.rodataConstFold
  | some ``ProofLib.V4.L2.L2PassKind.algebraicSimplify =>
    let bOut ← normV4BlockExpr (mkApp4 (mkConst ``ProofLib.V4.L2.runL2PassBlock) lm hints p blk)
    return some (bOut, ← mkEqRefl bOut)
  | _ => return none

/-- Constructor-guided linear MetaM reducer for `L2.raiseBlock lm hints b0`, emitting a linear
pass-by-pass equality proof `hRaise : L2.raiseBlock lm hints b0 = blkRed` with canonical
`BitVec.ofNat` payloads. -/
def reduceL2BlockProof (lm hints b0 : Expr) : MetaM (Option (Expr × Expr)) := do
  let bStart ← normV4BlockExpr b0
  let passTy := mkConst ``ProofLib.V4.L2.L2PassKind
  let passesNorm ← normListExpr passTy normCtor0
    (mkApp (mkConst ``ProofLib.V4.L2.L2Hints.passes) hints)
  let (passes, tail?) ← unpackListPrefix passesNorm
  if tail?.isSome then return none
  let mut cur := bStart
  let mut steps : Array (Expr × Expr × Expr × Expr) := #[]
  for p in passes do
    let some (next, hStep) ← reduceL2PassBlockProof? lm hints p cur | return none
    steps := steps.push (p, cur, next, hStep)
    cur := next
  let bOut := cur
  let mut hChain := mkApp3 (mkConst ``ProofLib.V4.L2.foldl_runL2PassBlock_nil) lm hints bOut
  let mut remPs := mkApp (mkConst ``List.nil [0]) passTy
  for idx in [:steps.size] do
    let (p, bIn, bNext, hStep) := steps[steps.size - 1 - idx]!
    hChain := mkAppN (mkConst ``ProofLib.V4.L2.foldl_runL2PassBlock_cons)
      #[lm, hints, p, remPs, bIn, bNext, bOut, hStep, hChain]
    remPs := mkApp3 (mkConst ``List.cons [0]) passTy p remPs
  let hPasses ← mkEqRefl remPs
  let hRaise := mkAppN (mkConst ``ProofLib.V4.L2.raiseBlock_eq)
    #[lm, hints, remPs, bStart, bOut, hPasses, hChain]
  return some (bOut, hRaise)

/-- Unwrap `let`-bindings and up to 6 delta steps to recognize `L2.raiseFn lm fn1 hints`. -/
private def matchRaiseFn? (fnExpr : Expr) : MetaM (Option (Expr × Expr × Expr)) := do
  let mut cur := fnExpr.consumeMData
  for _ in [:6] do
    cur := (← whnfR cur).consumeMData
    if cur.isAppOfArity ``ProofLib.V4.L2.raiseFn 3 then
      let as := cur.getAppArgs
      return some (as[0]!, as[1]!, as[2]!)
    if cur.isAppOfArity ``ProofLib.V4.V4Fn.mk 4 then
      return none
    match ← unfoldDefinition? cur with
    | some next => cur := next.consumeMData
    | none => break
  return none

/-- Prove `(L2.raiseFn lm fn1 hints).blocks[blkId]? = some blkRed` (or entry block when
`isEntry = true`) linearly without re-evaluating other blocks or triggering 768× sharing blowup. -/
def reduceL2RaiseFnBlockProof? (fnExpr blkIdExpr : Expr) (isEntry : Bool) :
    MetaM (Option (Expr × Expr)) := do
  let some (lm, fn1, hints) ← matchRaiseFn? fnExpr | return none
  -- Prove `hRo : hints.rodata = [] ∨ fnHasSyscall fn1 = false`.
  let nilRo := mkApp (mkConst ``List.nil [0]) (mkConst ``ProofLib.V4.L2.RodataEntry)
  let roExpr := mkApp (mkConst ``ProofLib.V4.L2.L2Hints.rodata) hints
  let roProp ← mkEq roExpr nilRo
  let noSysProp ← mkEq (mkApp (mkConst ``ProofLib.V4.L2.fnHasSyscall) fn1) (mkConst ``Bool.false)
  let roWhnf ← normCtor0 roExpr
  let hRo ←
    if roWhnf.isAppOfArity ``List.nil 1 then
      pure (mkApp3 (mkConst ``Or.inl) roProp noSysProp (← mkEqRefl nilRo))
    else
      let (_, some hasSys) ← normBoolExpr (mkApp (mkConst ``ProofLib.V4.L2.fnHasSyscall) fn1)
        | return none
      if hasSys then return none
      pure (mkApp3 (mkConst ``Or.inr) roProp noSysProp (← mkEqRefl (mkConst ``Bool.false)))
  let blkId0 := if isEntry then mkApp (mkConst ``ProofLib.V4.V4Fn.entry) fn1 else blkIdExpr
  let lookup0 ← mkAppM ``GetElem?.getElem? #[mkApp (mkConst ``ProofLib.V4.V4Fn.blocks) fn1, blkId0]
  let lookupWhnf ← normCtor0 lookup0
  if !lookupWhnf.isAppOfArity ``Option.some 2 then return none
  let b0 ← normV4BlockExpr lookupWhnf.getAppArgs[1]!
  let hGet ← mkEqRefl (mkApp2 (mkConst ``Option.some [0]) (mkConst ``ProofLib.V4.V4Block) b0)
  let some (bOut, hRaise) ← reduceL2BlockProof lm hints b0 | return none
  let hBlk :=
    if isEntry then
      mkAppN (mkConst ``ProofLib.V4.L2.raiseFn_entry_block_eq_of_raiseBlock)
        #[lm, fn1, hints, b0, bOut, hRo, hGet, hRaise]
    else
      mkAppN (mkConst ``ProofLib.V4.L2.raiseFn_blocks_getElem?_eq_of_raiseBlock)
        #[lm, fn1, hints, blkIdExpr, b0, bOut, hRo, hGet, hRaise]
  return some (bOut, hBlk)

/-- Extract `(fnExpr, blkIdExpr, isEntry)` from a `fn.blocks[blkId]?` lookup expression. -/
private def extractFnBlocksLookup? (e : Expr) : MetaM (Option (Expr × Expr × Bool)) := do
  let e' := e.consumeMData
  let (blocksExpr, idxExpr) ←
    if e'.isAppOfArity ``GetElem?.getElem? 7 then
      pure (e'.getAppArgs[5]!.consumeMData, e'.getAppArgs[6]!.consumeMData)
    else
      return none
  let fnExpr ←
    if blocksExpr.isAppOfArity ``ProofLib.V4.V4Fn.blocks 1 then
      pure blocksExpr.getAppArgs[0]!.consumeMData
    else if let .proj ``ProofLib.V4.V4Fn 3 fnE := blocksExpr then
      pure fnE.consumeMData
    else
      return none
  let isEntry ←
    if idxExpr.isAppOfArity ``ProofLib.V4.V4Fn.entry 1 then
      withTransparency .reducible <| isDefEq idxExpr.getAppArgs[0]! fnExpr
    else if let .proj ``ProofLib.V4.V4Fn 1 fnE := idxExpr then
      withTransparency .reducible <| isDefEq fnE fnExpr
    else
      pure false
  return some (fnExpr, idxExpr, isEntry)

/-- Close a goal of the form `(L2.raiseFn ...).blocks[blkId]? = some blk`,
`L2.raiseBlock lm hints b0 = blk`, or `L2.runL2PassBlock lm hints p b0 = blk` linearly. -/
def runV4ReduceL2Block : TacticM Bool := do
  let g ← getMainGoal
  g.withContext do
    let gType := (← instantiateMVars (← g.getType)).consumeMData
    let some (_, lhs0, rhs0) := gType.eq? | return false
    let lhs := lhs0.consumeMData
    if let some (fnExpr, blkIdExpr, isEntry) ← extractFnBlocksLookup? lhs then
      if let some (bOut, hBlk) ← reduceL2RaiseFnBlockProof? fnExpr blkIdExpr isEntry then
        let someBOut := mkApp2 (mkConst ``Option.some [0]) (mkConst ``ProofLib.V4.V4Block) bOut
        if ← withTransparency .default <| isDefEq someBOut rhs0 then
          g.assign hBlk
          replaceMainGoal []
          return true
    let lhsR := (← whnfR lhs).consumeMData
    if lhsR.isAppOfArity ``ProofLib.V4.L2.raiseBlock 3 then
      let as := lhsR.getAppArgs
      if let some (bOut, hRaise) ← reduceL2BlockProof as[0]! as[1]! as[2]! then
        if ← withTransparency .default <| isDefEq bOut rhs0 then
          g.assign hRaise
          replaceMainGoal []
          return true
    if lhsR.isAppOfArity ``ProofLib.V4.L2.runL2PassBlock 4 then
      let as := lhsR.getAppArgs
      let b0 ← normV4BlockExpr as[3]!
      if let some (bOut, hStep) ← reduceL2PassBlockProof? as[0]! as[1]! as[2]! b0 then
        if ← withTransparency .default <| isDefEq bOut rhs0 then
          g.assign hStep
          replaceMainGoal []
          return true
    return false

/-- Enter a `wpFnTerm` / `wpBlockTerm` / `wpBlockFuel (fuel + 1)` block in `.erased` mode.
When `useL2Reducer` is `true`, uses linear-time `reduceL2RaiseFnBlockProof?` for `L2.raiseFn`
functions (avoiding 768× sharing blowups). -/
def runWpErasedEnter (hBlkOpt? : Option Syntax) (useL2Reducer : Bool := false) : TacticM Bool := do
  introLeadingLets
  let some (ops, lhs, rhs0) ← normalizeGoalToIpmEntails | return false
  let g ← getMainGoal
  let rhs := (← g.withContext <| whnfR rhs0.consumeMData).consumeMData
  let fnName := rhs.getAppFn.constName?
  let args := rhs.getAppArgs
  -- Explicit `with hBlk` path uses `refine` directly on the normalized `IpmLogic.Entails` goal.
  if let some hBlk := hBlkOpt? then
    let hTerm : TSyntax `term := ⟨hBlk⟩
    match fnName with
    | some ``ProofLib.V4.wpFnTerm =>
      if args.size == 11 && (← g.withContext <| isLeakModelErased args[2]!) then
        evalTactic (← `(tactic| refine ProofLib.V4.Tactics.wpFnTerm_enter_erased $hTerm ?_))
        simpEnvInGoal; return true
      return false
    | some ``ProofLib.V4.wpBlockTerm =>
      if args.size == 12 && (← g.withContext <| isLeakModelErased args[2]!) then
        evalTactic (← `(tactic| refine ProofLib.V4.Tactics.wpBlockTerm_enter_erased $hTerm ?_))
        simpEnvInGoal; return true
      return false
    | some ``ProofLib.V4.wpBlockFuel =>
      if args.size == 13 && (← g.withContext <| isLeakModelErased args[2]!) then
        evalTactic (← `(tactic| refine ProofLib.V4.Tactics.wpBlockFuel_enter_erased $hTerm ?_))
        simpEnvInGoal; return true
      return false
    | _ => return false
  -- Default path: use linear L2 block reduction for `L2.raiseFn`, or direct lookup for literal `V4Fn`.
  let (ok, needSimp) ← g.withContext do
    let resolveBlk (fnExpr blkIdExpr : Expr) (isEntry : Bool) : MetaM (Option (Expr × Expr × Bool)) := do
      if useL2Reducer then
        if let some (blkExpr, hBlk) ← reduceL2RaiseFnBlockProof? fnExpr blkIdExpr isEntry then
          return some (blkExpr, hBlk, true)
      let blocksExpr := mkApp (mkConst ``ProofLib.V4.V4Fn.blocks) fnExpr
      let lookupExpr ← mkAppM ``GetElem?.getElem? #[blocksExpr, blkIdExpr]
      let lookupWhnf ← withTransparency .default <| whnf lookupExpr
      if lookupWhnf.isAppOfArity ``Option.some 2 then
        let blkExpr := lookupWhnf.getAppArgs[1]!
        let hBlk ← mkEqRefl lookupWhnf
        return some (blkExpr, hBlk, false)
      return none
    let extractOpsTerm (blkExpr : Expr) : Expr × Expr :=
      if blkExpr.isAppOfArity ``ProofLib.V4.V4Block.mk 3 then
        (blkExpr.getAppArgs[1]!, blkExpr.getAppArgs[2]!)
      else
        (mkApp (mkConst ``ProofLib.V4.V4Block.ops) blkExpr,
         mkApp (mkConst ``ProofLib.V4.V4Block.term) blkExpr)
    let reverseArgsFast (valTy argsExpr : Expr) : MetaM (Expr × Bool) := do
      let (elems, tail?) ← unpackListPrefix argsExpr
      if tail?.isNone then
        return (packListPrefix valTy elems.reverse none, false)
      else
        return (mkApp2 (mkConst ``List.reverse [0]) valTy argsExpr, true)
    match fnName with
    | some ``ProofLib.V4.wpFnTerm =>
      if args.size == 11 && (← isLeakModelErased args[2]!) then
        let arch := args[1]!; let envCtx := args[3]!; let cfg := args[4]!
        let fnExpr := args[5]!; let ab := args[6]!; let post := args[7]!
        let tailPost := args[8]!; let onExit := args[9]!; let entryArgs := args[10]!
        let entryId := mkApp (mkConst ``ProofLib.V4.V4Fn.entry) fnExpr
        let some (blkExpr, hBlk, fromL2) ← resolveBlk fnExpr entryId true | return (false, false)
        let valTy := mkConst ``ProofLib.V4.Val
        let (revArgs, needS) ← reverseArgsFast valTy entryArgs
        let needS := needS || !fromL2
        let (blkOps, blkTerm) := extractOpsTerm blkExpr
        let jumpFn := mkAppN (mkConst ``ProofLib.V4.wpBlockTerm)
          #[ops.propTy, arch, mkConst ``ProofLib.V4.LeakModel.erased,
            envCtx, cfg, fnExpr, ab, post, tailPost, onExit]
        let listValTy := mkApp (mkConst ``List [0]) valTy
        let kExpr := Expr.lam `env' listValTy
          (mkAppN (mkConst ``ProofLib.V4.wpTerm)
            #[ops.propTy, arch, mkConst ``ProofLib.V4.LeakModel.erased,
              envCtx, entryId, jumpFn, post, tailPost, blkTerm, Expr.bvar 0])
          .default
        let bodyWp := mkAppN (mkConst ``ProofLib.V4.wpOps)
          #[ops.propTy, arch, mkConst ``ProofLib.V4.LeakModel.erased,
            envCtx, cfg, ab, onExit, blkOps, revArgs, kExpr]
        let mv ← mkFreshExprMVar (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic lhs bodyWp)
        let pf := mkAppN (mkConst ``wpFnTerm_enter_erased)
          #[ops.propTy, arch, envCtx, cfg, fnExpr, ab, post, tailPost, onExit,
            blkExpr, entryArgs, lhs, hBlk, mv]
        g.assign pf
        replaceMainGoal [mv.mvarId!]
        return (true, needS)
      return (false, false)
    | some ``ProofLib.V4.wpBlockTerm =>
      if args.size == 12 && (← isLeakModelErased args[2]!) then
        let arch := args[1]!; let envCtx := args[3]!; let cfg := args[4]!
        let fnExpr := args[5]!; let ab := args[6]!; let post := args[7]!
        let tailPost := args[8]!; let onExit := args[9]!; let blkId := args[10]!; let blkArgs := args[11]!
        let some (blkExpr, hBlk, fromL2) ← resolveBlk fnExpr blkId false | return (false, false)
        let valTy := mkConst ``ProofLib.V4.Val
        let (revArgs, needS) ← reverseArgsFast valTy blkArgs
        let needS := needS || !fromL2
        let (blkOps, blkTerm) := extractOpsTerm blkExpr
        let jumpFn := mkAppN (mkConst ``ProofLib.V4.wpBlockTerm)
          #[ops.propTy, arch, mkConst ``ProofLib.V4.LeakModel.erased,
            envCtx, cfg, fnExpr, ab, post, tailPost, onExit]
        let listValTy := mkApp (mkConst ``List [0]) valTy
        let kExpr := Expr.lam `env' listValTy
          (mkAppN (mkConst ``ProofLib.V4.wpTerm)
            #[ops.propTy, arch, mkConst ``ProofLib.V4.LeakModel.erased,
              envCtx, blkId, jumpFn, post, tailPost, blkTerm, Expr.bvar 0])
          .default
        let bodyWp := mkAppN (mkConst ``ProofLib.V4.wpOps)
          #[ops.propTy, arch, mkConst ``ProofLib.V4.LeakModel.erased,
            envCtx, cfg, ab, onExit, blkOps, revArgs, kExpr]
        let mv ← mkFreshExprMVar (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic lhs bodyWp)
        let pf := mkAppN (mkConst ``wpBlockTerm_enter_erased)
          #[ops.propTy, arch, envCtx, cfg, fnExpr, ab, post, tailPost, onExit,
            blkId, blkExpr, blkArgs, lhs, hBlk, mv]
        g.assign pf
        replaceMainGoal [mv.mvarId!]
        return (true, needS)
      return (false, false)
    | some ``ProofLib.V4.wpBlockFuel =>
      if args.size == 13 && (← isLeakModelErased args[2]!) then
        let arch := args[1]!; let envCtx := args[3]!; let cfg := args[4]!
        let fnExpr := args[5]!; let ab := args[6]!; let post := args[7]!
        let tailPost := args[8]!; let onExit := args[9]!; let fuelArg := args[10]!
        let blkId := args[11]!; let blkArgs := args[12]!
        let fuelWhnf ← whnfR fuelArg
        let some prevFuel :=
          if fuelWhnf.isAppOfArity ``Nat.succ 1 then some fuelWhnf.getAppArgs[0]!
          else match fuelWhnf.nat? with
            | some (n + 1) => some (mkNatLit n)
            | _ => none
          | return (false, false)
        let some (blkExpr, hBlk, fromL2) ← resolveBlk fnExpr blkId false | return (false, false)
        let valTy := mkConst ``ProofLib.V4.Val
        let (revArgs, needS) ← reverseArgsFast valTy blkArgs
        let needS := needS || !fromL2
        let (blkOps, blkTerm) := extractOpsTerm blkExpr
        let jumpFn := mkAppN (mkConst ``ProofLib.V4.wpBlockFuel)
          #[ops.propTy, arch, mkConst ``ProofLib.V4.LeakModel.erased,
            envCtx, cfg, fnExpr, ab, post, tailPost, onExit, prevFuel]
        let listValTy := mkApp (mkConst ``List [0]) valTy
        let kExpr := Expr.lam `env' listValTy
          (mkAppN (mkConst ``ProofLib.V4.wpTerm)
            #[ops.propTy, arch, mkConst ``ProofLib.V4.LeakModel.erased,
              envCtx, blkId, jumpFn, post, tailPost, blkTerm, Expr.bvar 0])
          .default
        let bodyWp := mkAppN (mkConst ``ProofLib.V4.wpOps)
          #[ops.propTy, arch, mkConst ``ProofLib.V4.LeakModel.erased,
            envCtx, cfg, ab, onExit, blkOps, revArgs, kExpr]
        let mv ← mkFreshExprMVar (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic lhs bodyWp)
        let pf := mkAppN (mkConst ``wpBlockFuel_enter_erased)
          #[ops.propTy, arch, envCtx, cfg, fnExpr, ab, post, tailPost, onExit,
            prevFuel, blkId, blkExpr, blkArgs, lhs, hBlk, mv]
        g.assign pf
        replaceMainGoal [mv.mvarId!]
        return (true, needS)
      return (false, false)
    | _ => return (false, false)
  if ok && needSimp then
    simpEnvInGoal useL2Reducer
  return ok

private def binArithLemma? (bopName : Name) : Option Nat → Option Name
  | some 8 => match bopName with
    | ``ProofLib.V4.BinOp.add => some ``evalCorePureOp_bin_add_8
    | ``ProofLib.V4.BinOp.sub => some ``evalCorePureOp_bin_sub_8
    | ``ProofLib.V4.BinOp.mul => some ``evalCorePureOp_bin_mul_8
    | ``ProofLib.V4.BinOp.and => some ``evalCorePureOp_bin_and_8
    | ``ProofLib.V4.BinOp.or  => some ``evalCorePureOp_bin_or_8
    | ``ProofLib.V4.BinOp.xor => some ``evalCorePureOp_bin_xor_8
    | _ => none
  | some 16 => match bopName with
    | ``ProofLib.V4.BinOp.add => some ``evalCorePureOp_bin_add_16
    | ``ProofLib.V4.BinOp.sub => some ``evalCorePureOp_bin_sub_16
    | ``ProofLib.V4.BinOp.mul => some ``evalCorePureOp_bin_mul_16
    | ``ProofLib.V4.BinOp.and => some ``evalCorePureOp_bin_and_16
    | ``ProofLib.V4.BinOp.or  => some ``evalCorePureOp_bin_or_16
    | ``ProofLib.V4.BinOp.xor => some ``evalCorePureOp_bin_xor_16
    | _ => none
  | some 32 => match bopName with
    | ``ProofLib.V4.BinOp.add => some ``evalCorePureOp_bin_add_32
    | ``ProofLib.V4.BinOp.sub => some ``evalCorePureOp_bin_sub_32
    | ``ProofLib.V4.BinOp.mul => some ``evalCorePureOp_bin_mul_32
    | ``ProofLib.V4.BinOp.and => some ``evalCorePureOp_bin_and_32
    | ``ProofLib.V4.BinOp.or  => some ``evalCorePureOp_bin_or_32
    | ``ProofLib.V4.BinOp.xor => some ``evalCorePureOp_bin_xor_32
    | _ => none
  | some 64 => match bopName with
    | ``ProofLib.V4.BinOp.add => some ``evalCorePureOp_bin_add_64
    | ``ProofLib.V4.BinOp.sub => some ``evalCorePureOp_bin_sub_64
    | ``ProofLib.V4.BinOp.mul => some ``evalCorePureOp_bin_mul_64
    | ``ProofLib.V4.BinOp.and => some ``evalCorePureOp_bin_and_64
    | ``ProofLib.V4.BinOp.or  => some ``evalCorePureOp_bin_or_64
    | ``ProofLib.V4.BinOp.xor => some ``evalCorePureOp_bin_xor_64
    | _ => none
  | _ => match bopName with
    | ``ProofLib.V4.BinOp.add => some ``evalCorePureOp_bin_add
    | ``ProofLib.V4.BinOp.sub => some ``evalCorePureOp_bin_sub
    | ``ProofLib.V4.BinOp.mul => some ``evalCorePureOp_bin_mul
    | ``ProofLib.V4.BinOp.and => some ``evalCorePureOp_bin_and
    | ``ProofLib.V4.BinOp.or  => some ``evalCorePureOp_bin_or
    | ``ProofLib.V4.BinOp.xor => some ``evalCorePureOp_bin_xor
    | _ => none

private def binShiftLemma? (bopName : Name) : Nat → Option Name
  | 8 => match bopName with
    | ``ProofLib.V4.BinOp.shl  => some ``evalCorePureOp_bin_shl_8
    | ``ProofLib.V4.BinOp.lshr => some ``evalCorePureOp_bin_lshr_8
    | ``ProofLib.V4.BinOp.ashr => some ``evalCorePureOp_bin_ashr_8
    | ``ProofLib.V4.BinOp.rol  => some ``evalCorePureOp_bin_rol_8
    | ``ProofLib.V4.BinOp.ror  => some ``evalCorePureOp_bin_ror_8
    | _ => none
  | 16 => match bopName with
    | ``ProofLib.V4.BinOp.shl  => some ``evalCorePureOp_bin_shl_16
    | ``ProofLib.V4.BinOp.lshr => some ``evalCorePureOp_bin_lshr_16
    | ``ProofLib.V4.BinOp.ashr => some ``evalCorePureOp_bin_ashr_16
    | ``ProofLib.V4.BinOp.rol  => some ``evalCorePureOp_bin_rol_16
    | ``ProofLib.V4.BinOp.ror  => some ``evalCorePureOp_bin_ror_16
    | _ => none
  | 32 => match bopName with
    | ``ProofLib.V4.BinOp.shl  => some ``evalCorePureOp_bin_shl_32
    | ``ProofLib.V4.BinOp.lshr => some ``evalCorePureOp_bin_lshr_32
    | ``ProofLib.V4.BinOp.ashr => some ``evalCorePureOp_bin_ashr_32
    | ``ProofLib.V4.BinOp.rol  => some ``evalCorePureOp_bin_rol_32
    | ``ProofLib.V4.BinOp.ror  => some ``evalCorePureOp_bin_ror_32
    | _ => none
  | 64 => match bopName with
    | ``ProofLib.V4.BinOp.shl  => some ``evalCorePureOp_bin_shl_64
    | ``ProofLib.V4.BinOp.lshr => some ``evalCorePureOp_bin_lshr_64
    | ``ProofLib.V4.BinOp.ashr => some ``evalCorePureOp_bin_ashr_64
    | ``ProofLib.V4.BinOp.rol  => some ``evalCorePureOp_bin_rol_64
    | ``ProofLib.V4.BinOp.ror  => some ``evalCorePureOp_bin_ror_64
    | _ => none
  | _ => none

private def binShiftGenericLemma? (bopName : Name) : Option Name :=
  match bopName with
  | ``ProofLib.V4.BinOp.shl  => some ``evalCorePureOp_bin_shl
  | ``ProofLib.V4.BinOp.lshr => some ``evalCorePureOp_bin_lshr
  | ``ProofLib.V4.BinOp.ashr => some ``evalCorePureOp_bin_ashr
  | ``ProofLib.V4.BinOp.rol  => some ``evalCorePureOp_bin_rol
  | ``ProofLib.V4.BinOp.ror  => some ``evalCorePureOp_bin_ror
  | _ => none

private def unOpLemma? (uopName : Name) : Option Nat → Option Name
  | some 8 => match uopName with
    | ``ProofLib.V4.UnOp.neg => some ``evalCorePureOp_un_neg_8
    | ``ProofLib.V4.UnOp.not => some ``evalCorePureOp_un_not_8
    | _ => none
  | some 16 => match uopName with
    | ``ProofLib.V4.UnOp.neg => some ``evalCorePureOp_un_neg_16
    | ``ProofLib.V4.UnOp.not => some ``evalCorePureOp_un_not_16
    | _ => none
  | some 32 => match uopName with
    | ``ProofLib.V4.UnOp.neg => some ``evalCorePureOp_un_neg_32
    | ``ProofLib.V4.UnOp.not => some ``evalCorePureOp_un_not_32
    | _ => none
  | some 64 => match uopName with
    | ``ProofLib.V4.UnOp.neg => some ``evalCorePureOp_un_neg_64
    | ``ProofLib.V4.UnOp.not => some ``evalCorePureOp_un_not_64
    | _ => none
  | _ => match uopName with
    | ``ProofLib.V4.UnOp.neg => some ``evalCorePureOp_un_neg
    | ``ProofLib.V4.UnOp.not => some ``evalCorePureOp_un_not
    | _ => none

private def zextLemma? : Nat → Nat → Option Name
  | 8, 8   => some ``evalCorePureOp_zext_8_8
  | 8, 16  => some ``evalCorePureOp_zext_8_16
  | 8, 32  => some ``evalCorePureOp_zext_8_32
  | 8, 64  => some ``evalCorePureOp_zext_8_64
  | 16, 16 => some ``evalCorePureOp_zext_16_16
  | 16, 32 => some ``evalCorePureOp_zext_16_32
  | 16, 64 => some ``evalCorePureOp_zext_16_64
  | 32, 32 => some ``evalCorePureOp_zext_32_32
  | 32, 64 => some ``evalCorePureOp_zext_32_64
  | 64, 64 => some ``evalCorePureOp_zext_64_64
  | _, _   => none

private def sextLemma? : Nat → Nat → Option Name
  | 8, 8   => some ``evalCorePureOp_sext_8_8
  | 8, 16  => some ``evalCorePureOp_sext_8_16
  | 8, 32  => some ``evalCorePureOp_sext_8_32
  | 8, 64  => some ``evalCorePureOp_sext_8_64
  | 16, 16 => some ``evalCorePureOp_sext_16_16
  | 16, 32 => some ``evalCorePureOp_sext_16_32
  | 16, 64 => some ``evalCorePureOp_sext_16_64
  | 32, 32 => some ``evalCorePureOp_sext_32_32
  | 32, 64 => some ``evalCorePureOp_sext_32_64
  | 64, 64 => some ``evalCorePureOp_sext_64_64
  | _, _   => none

private def truncLemma? : Nat → Nat → Option Name
  | 8, 8   => some ``evalCorePureOp_trunc_8_8
  | 16, 8  => some ``evalCorePureOp_trunc_16_8
  | 16, 16 => some ``evalCorePureOp_trunc_16_16
  | 32, 8  => some ``evalCorePureOp_trunc_32_8
  | 32, 16 => some ``evalCorePureOp_trunc_32_16
  | 32, 32 => some ``evalCorePureOp_trunc_32_32
  | 64, 8  => some ``evalCorePureOp_trunc_64_8
  | 64, 16 => some ``evalCorePureOp_trunc_64_16
  | 64, 32 => some ``evalCorePureOp_trunc_64_32
  | 64, 64 => some ``evalCorePureOp_trunc_64_64
  | _, _   => none

private def cmpLemma? (predName : Name) : Nat → Option Name
  | 8 => match predName with
    | ``ProofLib.V4.CmpPred.eq  => some ``evalCorePureOp_cmp_eq_8
    | ``ProofLib.V4.CmpPred.ne  => some ``evalCorePureOp_cmp_ne_8
    | ``ProofLib.V4.CmpPred.ult => some ``evalCorePureOp_cmp_ult_8
    | ``ProofLib.V4.CmpPred.ule => some ``evalCorePureOp_cmp_ule_8
    | ``ProofLib.V4.CmpPred.ugt => some ``evalCorePureOp_cmp_ugt_8
    | ``ProofLib.V4.CmpPred.uge => some ``evalCorePureOp_cmp_uge_8
    | ``ProofLib.V4.CmpPred.slt => some ``evalCorePureOp_cmp_slt_8
    | ``ProofLib.V4.CmpPred.sle => some ``evalCorePureOp_cmp_sle_8
    | ``ProofLib.V4.CmpPred.sgt => some ``evalCorePureOp_cmp_sgt_8
    | ``ProofLib.V4.CmpPred.sge => some ``evalCorePureOp_cmp_sge_8
    | _ => none
  | 16 => match predName with
    | ``ProofLib.V4.CmpPred.eq  => some ``evalCorePureOp_cmp_eq_16
    | ``ProofLib.V4.CmpPred.ne  => some ``evalCorePureOp_cmp_ne_16
    | ``ProofLib.V4.CmpPred.ult => some ``evalCorePureOp_cmp_ult_16
    | ``ProofLib.V4.CmpPred.ule => some ``evalCorePureOp_cmp_ule_16
    | ``ProofLib.V4.CmpPred.ugt => some ``evalCorePureOp_cmp_ugt_16
    | ``ProofLib.V4.CmpPred.uge => some ``evalCorePureOp_cmp_uge_16
    | ``ProofLib.V4.CmpPred.slt => some ``evalCorePureOp_cmp_slt_16
    | ``ProofLib.V4.CmpPred.sle => some ``evalCorePureOp_cmp_sle_16
    | ``ProofLib.V4.CmpPred.sgt => some ``evalCorePureOp_cmp_sgt_16
    | ``ProofLib.V4.CmpPred.sge => some ``evalCorePureOp_cmp_sge_16
    | _ => none
  | 32 => match predName with
    | ``ProofLib.V4.CmpPred.eq  => some ``evalCorePureOp_cmp_eq_32
    | ``ProofLib.V4.CmpPred.ne  => some ``evalCorePureOp_cmp_ne_32
    | ``ProofLib.V4.CmpPred.ult => some ``evalCorePureOp_cmp_ult_32
    | ``ProofLib.V4.CmpPred.ule => some ``evalCorePureOp_cmp_ule_32
    | ``ProofLib.V4.CmpPred.ugt => some ``evalCorePureOp_cmp_ugt_32
    | ``ProofLib.V4.CmpPred.uge => some ``evalCorePureOp_cmp_uge_32
    | ``ProofLib.V4.CmpPred.slt => some ``evalCorePureOp_cmp_slt_32
    | ``ProofLib.V4.CmpPred.sle => some ``evalCorePureOp_cmp_sle_32
    | ``ProofLib.V4.CmpPred.sgt => some ``evalCorePureOp_cmp_sgt_32
    | ``ProofLib.V4.CmpPred.sge => some ``evalCorePureOp_cmp_sge_32
    | _ => none
  | 64 => match predName with
    | ``ProofLib.V4.CmpPred.eq  => some ``evalCorePureOp_cmp_eq_64
    | ``ProofLib.V4.CmpPred.ne  => some ``evalCorePureOp_cmp_ne_64
    | ``ProofLib.V4.CmpPred.ult => some ``evalCorePureOp_cmp_ult_64
    | ``ProofLib.V4.CmpPred.ule => some ``evalCorePureOp_cmp_ule_64
    | ``ProofLib.V4.CmpPred.ugt => some ``evalCorePureOp_cmp_ugt_64
    | ``ProofLib.V4.CmpPred.uge => some ``evalCorePureOp_cmp_uge_64
    | ``ProofLib.V4.CmpPred.slt => some ``evalCorePureOp_cmp_slt_64
    | ``ProofLib.V4.CmpPred.sle => some ``evalCorePureOp_cmp_sle_64
    | ``ProofLib.V4.CmpPred.sgt => some ``evalCorePureOp_cmp_sgt_64
    | ``ProofLib.V4.CmpPred.sge => some ``evalCorePureOp_cmp_sge_64
    | _ => none
  | _ => none

private def cmpGenericLemma? (predName : Name) : Option Name :=
  match predName with
  | ``ProofLib.V4.CmpPred.eq  => some ``evalCorePureOp_cmp_eq
  | ``ProofLib.V4.CmpPred.ne  => some ``evalCorePureOp_cmp_ne
  | ``ProofLib.V4.CmpPred.ult => some ``evalCorePureOp_cmp_ult
  | ``ProofLib.V4.CmpPred.ule => some ``evalCorePureOp_cmp_ule
  | ``ProofLib.V4.CmpPred.ugt => some ``evalCorePureOp_cmp_ugt
  | ``ProofLib.V4.CmpPred.uge => some ``evalCorePureOp_cmp_uge
  | ``ProofLib.V4.CmpPred.slt => some ``evalCorePureOp_cmp_slt
  | ``ProofLib.V4.CmpPred.sle => some ``evalCorePureOp_cmp_sle
  | ``ProofLib.V4.CmpPred.sgt => some ``evalCorePureOp_cmp_sgt
  | ``ProofLib.V4.CmpPred.sge => some ``evalCorePureOp_cmp_sge
  | _ => none

private def insertBitsLemma? : Nat → Option Name
  | 8  => some ``evalCorePureOp_insertBits_8
  | 16 => some ``evalCorePureOp_insertBits_16
  | 32 => some ``evalCorePureOp_insertBits_32
  | 64 => some ``evalCorePureOp_insertBits_64
  | _  => none

private def selectIntLemma? : Nat → Option Name
  | 8  => some ``evalCorePureOp_select_8
  | 16 => some ``evalCorePureOp_select_16
  | 32 => some ``evalCorePureOp_select_32
  | 64 => some ``evalCorePureOp_select_64
  | _  => none

/-- Evaluate a closed `BitVec` expression built from concrete literals, `evalBinOp`,
`BitVec.zeroExtend`, `BitVec.signExtend`, and `BitVec.truncate` into `(wBits, val)`. -/
private partial def evalClosedBvNat? (e : Expr) : MetaM (Option (Nat × Nat)) := do
  let e' := e.consumeMData
  if e'.isAppOfArity ``ProofLib.V4.evalBinOp 4 then
    let args := e'.getAppArgs
    let bop' := (← whnfR args[0]!.consumeMData).consumeMData
    let some wBits ← concreteWBits? args[1]! | return none
    let some (_, aVal) ← evalClosedBvNat? args[2]! | return none
    let some (_, bVal) ← evalClosedBvNat? args[3]! | return none
    let modulus : Nat := 1 <<< wBits
    let aM := aVal % modulus
    let bM := bVal % modulus
    let res? : Option Nat := match bop'.getAppFn.constName? with
      | some ``ProofLib.V4.BinOp.add  => some ((aM + bM) % modulus)
      | some ``ProofLib.V4.BinOp.sub  => some ((aM + modulus - bM) % modulus)
      | some ``ProofLib.V4.BinOp.mul  => some ((aM * bM) % modulus)
      | some ``ProofLib.V4.BinOp.and  => some (aM &&& bM)
      | some ``ProofLib.V4.BinOp.or   => some (aM ||| bM)
      | some ``ProofLib.V4.BinOp.xor  => some (aM ^^^ bM)
      | some ``ProofLib.V4.BinOp.shl  => some ((aM <<< (bM % wBits)) % modulus)
      | some ``ProofLib.V4.BinOp.lshr => some (aM >>> (bM % wBits))
      | _ => none
    return res?.map (wBits, ·)
  if e'.isAppOfArity ``BitVec.zeroExtend 3 then
    let args := e'.getAppArgs
    let dstW ← withTransparency .default <| whnf args[1]!
    let some dBits ← evalNatLit? dstW | return none
    let some (_, v) ← evalClosedBvNat? args[2]! | return none
    return some (dBits, v % (1 <<< dBits))
  if e'.isAppOfArity ``BitVec.truncate 3 then
    let args := e'.getAppArgs
    let dstW ← withTransparency .default <| whnf args[1]!
    let some dBits ← evalNatLit? dstW | return none
    let some (_, v) ← evalClosedBvNat? args[2]! | return none
    return some (dBits, v % (1 <<< dBits))
  if e'.isAppOfArity ``BitVec.ofNat 2 then
    let args := e'.getAppArgs
    let wE ← withTransparency .default <| whnf args[0]!
    let some wBits ← evalNatLit? wE | return none
    let some v ← evalNatLit? args[1]! | return none
    return some (wBits, v % (1 <<< wBits))
  if e'.isAppOfArity ``OfNat.ofNat 3 then
    let args := e'.getAppArgs
    let ty := (← whnfR args[0]!).consumeMData
    if ty.isAppOfArity ``BitVec 1 then
      let wE ← withTransparency .default <| whnf ty.getAppArgs[0]!
      let some wBits ← evalNatLit? wE | return none
      let some v ← evalNatLit? args[1]! | return none
      return some (wBits, v % (1 <<< wBits))
  return none

/-- Fold a closed `evalBinOp` (either at the top level or directly inside `BitVec.zeroExtend` /
`BitVec.truncate`, preserving the outer cast wrapper so `rfl`-based proofs matching
`BitVec.zeroExtend _ 0#32 = 0#64` keep their exact syntactic shape) in `O(1)` MetaM time.
When `normL2` is `false`, top-level `evalBinOp .or .w64 0#64 0#64` is unfolded to `0#64 ||| 0#64`
when `unfoldOr0` is `true` (so `BitVec.zero_or` / `BitVec.or_self` and `rfl` both work) and left
unreduced when `unfoldOr0` is `false` (standalone `wp_erased_pure`). -/
private partial def evalClosedEvalBinOp? (e : Expr) (normL2 : Bool := false)
    (insideCast : Bool := false) (unfoldOr0 : Bool := false) :
    MetaM (Option Expr) := do
  let e' := e.consumeMData
  if (e'.find? (·.isConstOf ``ProofLib.V4.evalBinOp)).isNone then return none
  if e'.isAppOfArity ``ProofLib.V4.evalBinOp 4 then
    let args := e'.getAppArgs
    if !normL2 && !insideCast then
      let bop' := (← whnfR args[0]!.consumeMData).consumeMData
      if bop'.getAppFn.constName? == some ``ProofLib.V4.BinOp.or &&
          (← concreteWBits? args[1]!) == some 64 &&
          (← evalBvLitVal? args[2]!) == some 0 &&
          (← evalBvLitVal? args[3]!) == some 0 then
        if unfoldOr0 then
          let z := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit 0)
          let orExpr ← mkAppM ``HOr.hOr #[z, z]
          if ← withTransparency .default <| isDefEq e' orExpr then
            return some orExpr
        return none
    let some (wBits, res) ← evalClosedBvNat? e' | return none
    let v' := mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit wBits) (mkNatLit res)
    if ← withTransparency .default <| isDefEq e' v' then
      return some v'
    return none
  if e'.isAppOfArity ``BitVec.zeroExtend 3 || e'.isAppOfArity ``BitVec.truncate 3 then
    let args := e'.getAppArgs
    if let some inner' ← evalClosedEvalBinOp? args[2]! normL2 true unfoldOr0 then
      let v' := mkApp3 e'.getAppFn args[0]! args[1]! inner'
      if ← withTransparency .default <| isDefEq e' v' then
        return some v'
  return none

/-- Check whether `e`'s type syntactically carries `ProofLib.V4.W.bits` (e.g. `BitVec W.w64.bits`). -/
private def hasWBitsType (e : Expr) : MetaM Bool := do
  let ty ← inferType e
  return (ty.find? (·.isConstOf ``ProofLib.V4.W.bits)).isSome

/-- Backwards-compatible legacy single pure-op evaluator (`normL2 = false`): produces the exact
same output expression `v` as the original evaluator while emitting `O(1)` equational lemma proofs
(`evalCorePureOp_*`) instead of `Eq.refl` across `BitVec 32` vs `BitVec W.w32.bits`. -/
private def evalSinglePureProofLegacy (symAddr ab tlsBase pop : Expr) (argVals : List Expr) :
    MetaM (Expr × Expr) := do
  let pop' := (← whnfR pop.consumeMData).consumeMData
  let valTy := mkConst ``ProofLib.V4.Val
  let argsExpr := packListPrefix valTy argVals none
  let raw := mkApp5 (mkConst ``ProofLib.V4.evalCorePureOp) symAddr ab tlsBase pop argsExpr
  let mkRfl (v : Expr) : MetaM (Expr × Expr) := return (v, ← mkEqRefl v)
  let tryProofs (v : Expr) (cands : Array Expr) : MetaM (Expr × Expr) := do
    let eqTy ← mkEq raw v
    for pf in cands do
      if ← withTransparency .reducible <| isDefEq (← inferType pf) eqTy then
        return (v, pf)
    for pf in cands do
      if ← withTransparency .default <| isDefEq (← inferType pf) eqTy then
        return (v, pf)
    mkRfl v
  let mkInt (w x : Expr) : Expr := mkApp2 (mkConst ``ProofLib.V4.Val.int) w x
  let mkBool (b : Expr) : Expr := mkApp (mkConst ``ProofLib.V4.Val.bool) b
  let mkV128 (x : Expr) : Expr := mkApp (mkConst ``ProofLib.V4.Val.v128) x
  let matchInt? (v w : Expr) : MetaM (Option Expr) := do
    let v' := (← whnfR v.consumeMData).consumeMData
    if v'.isAppOfArity ``ProofLib.V4.Val.int 2 then
      if ← withTransparency .reducible <| isDefEq v'.getAppArgs[0]! w then
        return some v'.getAppArgs[1]!.consumeMData
    return none
  let matchBool? (v : Expr) : MetaM (Option Expr) := do
    let v' := (← whnfR v.consumeMData).consumeMData
    if v'.isAppOfArity ``ProofLib.V4.Val.bool 1 then
      return some v'.getAppArgs[0]!.consumeMData
    return none
  let matchV128? (v : Expr) : MetaM (Option Expr) := do
    let v' := (← whnfR v.consumeMData).consumeMData
    if v'.isAppOfArity ``ProofLib.V4.Val.v128 1 then
      return some v'.getAppArgs[0]!.consumeMData
    return none
  match pop'.getAppFn.constName?, pop'.getAppArgs with
  | some ``ProofLib.V4.CorePureOp.const, #[w, v] =>
    let res := mkInt w v
    if argVals.isEmpty then
      tryProofs res #[mkApp5 (mkConst ``evalCorePureOp_const) symAddr ab tlsBase w v]
    else mkRfl res
  | some ``ProofLib.V4.CorePureOp.const128, #[v] =>
    let res := mkV128 v
    if argVals.isEmpty then
      tryProofs res #[mkApp4 (mkConst ``evalCorePureOp_const128) symAddr ab tlsBase v]
    else mkRfl res
  | some ``ProofLib.V4.CorePureOp.constBool, #[b] =>
    let res := mkBool b
    if argVals.isEmpty then
      tryProofs res #[mkApp4 (mkConst ``evalCorePureOp_constBool) symAddr ab tlsBase b]
    else mkRfl res
  | some ``ProofLib.V4.CorePureOp.tlsBase, #[] =>
    let res := mkInt (mkConst ``ProofLib.V4.W.w64) tlsBase
    if argVals.isEmpty then
      tryProofs res #[mkApp3 (mkConst ``evalCorePureOp_tlsBase) symAddr ab tlsBase]
    else mkRfl res
  | some ``ProofLib.V4.CorePureOp.allocaAddr, #[slot, off] =>
    if argVals.isEmpty then
      if let some n ← evalIntNonNegLit? off then
        if n == 0 then
          let v := mkInt (mkConst ``ProofLib.V4.W.w64) (mkApp ab slot)
          let pf := mkApp4 (mkConst ``evalCorePureOp_allocaAddr_zero) symAddr ab tlsBase slot
          if ← withTransparency .default <| isDefEq (← inferType pf) (← mkEq raw v) then
            return (v, pf)
        else
          let addr ← mkAppM ``HAdd.hAdd #[mkApp ab slot, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit n)]
          let v := mkInt (mkConst ``ProofLib.V4.W.w64) addr
          let pf := mkApp5 (mkConst ``evalCorePureOp_allocaAddr_ofNat) symAddr ab tlsBase slot (mkNatLit n)
          if ← withTransparency .default <| isDefEq (← inferType pf) (← mkEq raw v) then
            return (v, pf)
    let addr ← mkAppM ``HAdd.hAdd #[mkApp ab slot, mkApp2 (mkConst ``BitVec.ofInt) (mkNatLit 64) off]
    let res := mkInt (mkConst ``ProofLib.V4.W.w64) addr
    if argVals.isEmpty then
      tryProofs res #[mkApp5 (mkConst ``evalCorePureOp_allocaAddr) symAddr ab tlsBase slot off]
    else mkRfl res
  | some ``ProofLib.V4.CorePureOp.symAddr, #[sym, off] =>
    if argVals.isEmpty then
      if let some n ← evalIntNonNegLit? off then
        if n == 0 then
          let v := mkInt (mkConst ``ProofLib.V4.W.w64) (mkApp symAddr sym)
          let pf := mkApp4 (mkConst ``evalCorePureOp_symAddr_zero) symAddr ab tlsBase sym
          if ← withTransparency .default <| isDefEq (← inferType pf) (← mkEq raw v) then
            return (v, pf)
        else
          let addr ← mkAppM ``HAdd.hAdd #[mkApp symAddr sym, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit n)]
          let v := mkInt (mkConst ``ProofLib.V4.W.w64) addr
          let pf := mkApp5 (mkConst ``evalCorePureOp_symAddr_ofNat) symAddr ab tlsBase sym (mkNatLit n)
          if ← withTransparency .default <| isDefEq (← inferType pf) (← mkEq raw v) then
            return (v, pf)
    let addr ← mkAppM ``HAdd.hAdd #[mkApp symAddr sym, mkApp2 (mkConst ``BitVec.ofInt) (mkNatLit 64) off]
    let res := mkInt (mkConst ``ProofLib.V4.W.w64) addr
    if argVals.isEmpty then
      tryProofs res #[mkApp5 (mkConst ``evalCorePureOp_symAddr) symAddr ab tlsBase sym off]
    else mkRfl res
  | some ``ProofLib.V4.CorePureOp.bin, #[bop, w] =>
    if let some wBits ← concreteWBits? w then
      match argVals with
      | [va, vb] =>
        if let (some a, some b) := (← matchInt? va w, ← matchInt? vb w) then
          let bop' := (← whnfR bop.consumeMData).consumeMData
          let bopName? := bop'.getAppFn.constName?
          let shiftAmtExpr : MetaM (Expr × Bool) := do
            if let some k ← evalBvLitVal? b then
              return (mkNatLit (k % wBits), true)
            let bToNat ← mkAppM ``BitVec.toNat #[b]
            let sh ← mkAppM ``HMod.hMod #[bToNat, mkNatLit wBits]
            return (sh, false)
          let buildShiftProofs (bopName : Name) (sh : Expr) : MetaM (Array Expr) := do
            let mut cands : Array Expr := #[]
            let hSh ← mkEqRefl sh
            if let some nm := binShiftLemma? bopName wBits then
              cands := cands.push (mkAppN (mkConst nm) #[symAddr, ab, tlsBase, a, b, sh, hSh])
            if let some gNm := binShiftGenericLemma? bopName then
              cands := cands.push (mkAppN (mkConst gNm) #[symAddr, ab, tlsBase, w, a, b, sh, hSh])
            return cands
          let res? : Option (Expr × Option Expr × Bool) ← match bopName? with
            | some ``ProofLib.V4.BinOp.add => some <$> (·, none, false) <$> mkAppM ``HAdd.hAdd #[a, b]
            | some ``ProofLib.V4.BinOp.sub => some <$> (·, none, false) <$> mkAppM ``HSub.hSub #[a, b]
            | some ``ProofLib.V4.BinOp.mul => some <$> (·, none, false) <$> mkAppM ``HMul.hMul #[a, b]
            | some ``ProofLib.V4.BinOp.and => some <$> (·, none, false) <$> mkAppM ``HAnd.hAnd #[a, b]
            | some ``ProofLib.V4.BinOp.or  => some <$> (·, none, false) <$> mkAppM ``HOr.hOr #[a, b]
            | some ``ProofLib.V4.BinOp.xor => some <$> (·, none, false) <$> mkAppM ``HXor.hXor #[a, b]
            | some ``ProofLib.V4.BinOp.shl => do
              let (sh, check) ← shiftAmtExpr
              pure (some (← mkAppM ``HShiftLeft.hShiftLeft #[a, sh], some sh, check))
            | some ``ProofLib.V4.BinOp.lshr => do
              let (sh, check) ← shiftAmtExpr
              pure (some (← mkAppM ``HShiftRight.hShiftRight #[a, sh], some sh, check))
            | some ``ProofLib.V4.BinOp.ashr => do
              let (sh, check) ← shiftAmtExpr
              pure (some (← mkAppM ``BitVec.sshiftRight #[a, sh], some sh, check))
            | some ``ProofLib.V4.BinOp.rol => do
              let (sh, check) ← shiftAmtExpr
              pure (some (← mkAppM ``BitVec.rotateLeft #[a, sh], some sh, check))
            | some ``ProofLib.V4.BinOp.ror => do
              let (sh, check) ← shiftAmtExpr
              pure (some (← mkAppM ``BitVec.rotateRight #[a, sh], some sh, check))
            | some ``ProofLib.V4.BinOp.udiv
            | some ``ProofLib.V4.BinOp.sdiv
            | some ``ProofLib.V4.BinOp.urem
            | some ``ProofLib.V4.BinOp.srem
            | some ``ProofLib.V4.BinOp.mulhU
            | some ``ProofLib.V4.BinOp.mulhS =>
              pure (some (mkApp4 (mkConst ``ProofLib.V4.evalBinOp) bop w a b, none, false))
            | _ => pure none
          if let some (res, shOpt?, needDefEqCheck) := res? then
            let v := mkInt w res
            if let some sh := shOpt? then
              let bopName := bopName?.get!
              let bToNat ← mkAppM ``BitVec.toNat #[b]
              let bMod ← mkAppM ``HMod.hMod #[bToNat, mkNatLit wBits]
              let okLit ← if !needDefEqCheck then pure true else withTransparency .default <| isDefEq bMod sh
              if okLit then
                return ← tryProofs v (← buildShiftProofs bopName sh)
              -- Fallback to unreduced shift count while keeping `Val.int w` exposed.
              let fallbackRes? : Option Expr ← match bopName with
                | ``ProofLib.V4.BinOp.shl  => some <$> mkAppM ``HShiftLeft.hShiftLeft #[a, bMod]
                | ``ProofLib.V4.BinOp.lshr => some <$> mkAppM ``HShiftRight.hShiftRight #[a, bMod]
                | ``ProofLib.V4.BinOp.ashr => some <$> mkAppM ``BitVec.sshiftRight #[a, bMod]
                | ``ProofLib.V4.BinOp.rol  => some <$> mkAppM ``BitVec.rotateLeft #[a, bMod]
                | ``ProofLib.V4.BinOp.ror  => some <$> mkAppM ``BitVec.rotateRight #[a, bMod]
                | _ => pure none
              if let some fb := fallbackRes? then
                return ← tryProofs (mkInt w fb) (← buildShiftProofs bopName bMod)
            else
              let mut cands : Array Expr := #[]
              if let some bopName := bopName? then
                if let some nm := binArithLemma? bopName (some wBits) then
                  cands := cands.push (mkAppN (mkConst nm) #[symAddr, ab, tlsBase, a, b])
                if let some gNm := binArithLemma? bopName none then
                  cands := cands.push (mkAppN (mkConst gNm) #[symAddr, ab, tlsBase, w, a, b])
              cands := cands.push (mkAppN (mkConst ``evalCorePureOp_bin) #[symAddr, ab, tlsBase, bop, w, a, b])
              return ← tryProofs v cands
      | _ => pure ()
    mkRfl raw
  | some ``ProofLib.V4.CorePureOp.un, #[uop, w] =>
    if let some wBits ← concreteWBits? w then
      match argVals with
      | [va] =>
        if let some a ← matchInt? va w then
          let uop' := (← whnfR uop.consumeMData).consumeMData
          let uopName? := uop'.getAppFn.constName?
          let res : Expr ← match uopName? with
            | some ``ProofLib.V4.UnOp.neg => mkAppM ``Neg.neg #[a]
            | some ``ProofLib.V4.UnOp.not => mkAppM ``Complement.complement #[a]
            | _ => pure (mkApp3 (mkConst ``ProofLib.V4.evalUnOp) uop w a)
          let mut cands : Array Expr := #[]
          if let some uopName := uopName? then
            if let some nm := unOpLemma? uopName (some wBits) then
              cands := cands.push (mkAppN (mkConst nm) #[symAddr, ab, tlsBase, a])
            if let some gNm := unOpLemma? uopName none then
              cands := cands.push (mkAppN (mkConst gNm) #[symAddr, ab, tlsBase, w, a])
          cands := cands.push (mkAppN (mkConst ``evalCorePureOp_un) #[symAddr, ab, tlsBase, uop, w, a])
          return ← tryProofs (mkInt w res) cands
      | _ => pure ()
    mkRfl raw
  | some ``ProofLib.V4.CorePureOp.zext, #[src, dst] =>
    if let (some sBits, some dBits) := (← concreteWBits? src, ← concreteWBits? dst) then
      match argVals with
      | [va] =>
        if let some a ← matchInt? va src then
          let res ← mkAppM ``BitVec.zeroExtend #[mkNatLit dBits, a]
          let mut cands : Array Expr := #[]
          if let some nm := zextLemma? sBits dBits then
            cands := cands.push (mkApp4 (mkConst nm) symAddr ab tlsBase a)
          cands := cands.push (mkAppN (mkConst ``evalCorePureOp_zext) #[symAddr, ab, tlsBase, src, dst, a])
          return ← tryProofs (mkInt dst res) cands
      | _ => pure ()
    mkRfl raw
  | some ``ProofLib.V4.CorePureOp.sext, #[src, dst] =>
    if let (some sBits, some dBits) := (← concreteWBits? src, ← concreteWBits? dst) then
      match argVals with
      | [va] =>
        if let some a ← matchInt? va src then
          let res ← mkAppM ``BitVec.signExtend #[mkNatLit dBits, a]
          let mut cands : Array Expr := #[]
          if let some nm := sextLemma? sBits dBits then
            cands := cands.push (mkApp4 (mkConst nm) symAddr ab tlsBase a)
          cands := cands.push (mkAppN (mkConst ``evalCorePureOp_sext) #[symAddr, ab, tlsBase, src, dst, a])
          return ← tryProofs (mkInt dst res) cands
      | _ => pure ()
    mkRfl raw
  | some ``ProofLib.V4.CorePureOp.trunc, #[src, dst] =>
    if let (some sBits, some dBits) := (← concreteWBits? src, ← concreteWBits? dst) then
      match argVals with
      | [va] =>
        if let some a ← matchInt? va src then
          let res ← mkAppM ``BitVec.truncate #[mkNatLit dBits, a]
          let mut cands : Array Expr := #[]
          if let some nm := truncLemma? sBits dBits then
            cands := cands.push (mkApp4 (mkConst nm) symAddr ab tlsBase a)
          cands := cands.push (mkAppN (mkConst ``evalCorePureOp_trunc) #[symAddr, ab, tlsBase, src, dst, a])
          return ← tryProofs (mkInt dst res) cands
      | _ => pure ()
    mkRfl raw
  | some ``ProofLib.V4.CorePureOp.cmp, #[pred, w] =>
    if let some wBits ← concreteWBits? w then
      match argVals with
      | [va, vb] =>
        if let (some a, some b) := (← matchInt? va w, ← matchInt? vb w) then
          let pred' := (← whnfR pred.consumeMData).consumeMData
          let pName? := pred'.getAppFn.constName?
          let res? : Option Expr ← match pName? with
            | some ``ProofLib.V4.CmpPred.eq  => some <$> mkAppM ``BEq.beq #[a, b]
            | some ``ProofLib.V4.CmpPred.ne  => some <$> mkAppM ``bne #[a, b]
            | some ``ProofLib.V4.CmpPred.ult => some <$> mkAppM ``BitVec.ult #[a, b]
            | some ``ProofLib.V4.CmpPred.ule => some <$> mkAppM ``BitVec.ule #[a, b]
            | some ``ProofLib.V4.CmpPred.ugt => some <$> mkAppM ``BitVec.ult #[b, a]
            | some ``ProofLib.V4.CmpPred.uge => some <$> mkAppM ``BitVec.ule #[b, a]
            | some ``ProofLib.V4.CmpPred.slt => some <$> mkAppM ``BitVec.slt #[a, b]
            | some ``ProofLib.V4.CmpPred.sle => some <$> mkAppM ``BitVec.sle #[a, b]
            | some ``ProofLib.V4.CmpPred.sgt => some <$> mkAppM ``BitVec.slt #[b, a]
            | some ``ProofLib.V4.CmpPred.sge => some <$> mkAppM ``BitVec.sle #[b, a]
            | _ => pure none
          if let some res := res? then
            let mut cands : Array Expr := #[]
            if let some pName := pName? then
              if let some nm := cmpLemma? pName wBits then
                cands := cands.push (mkAppN (mkConst nm) #[symAddr, ab, tlsBase, a, b])
              if let some gNm := cmpGenericLemma? pName then
                cands := cands.push (mkAppN (mkConst gNm) #[symAddr, ab, tlsBase, w, a, b])
            return ← tryProofs (mkBool res) cands
      | _ => pure ()
    mkRfl raw
  | some ``ProofLib.V4.CorePureOp.ovf, #[pred, w] =>
    if (← concreteWBits? w).isSome then
      match argVals with
      | [va, vb] =>
        if let (some a, some b) := (← matchInt? va w, ← matchInt? vb w) then
          return ← tryProofs (mkBool (mkApp4 (mkConst ``ProofLib.V4.evalOvfPred) pred w a b))
            #[mkAppN (mkConst ``evalCorePureOp_ovf) #[symAddr, ab, tlsBase, pred, w, a, b]]
      | _ => pure ()
    mkRfl raw
  | some ``ProofLib.V4.CorePureOp.adc, #[w] =>
    if (← concreteWBits? w).isSome then
      match argVals with
      | [va, vb, vc] =>
        if let (some a, some b, some c) := (← matchInt? va w, ← matchInt? vb w, ← matchBool? vc) then
          return ← tryProofs (mkInt w (mkApp4 (mkConst ``ProofLib.V4.evalAdc) w a b c))
            #[mkAppN (mkConst ``evalCorePureOp_adc) #[symAddr, ab, tlsBase, w, a, b, c]]
      | _ => pure ()
    mkRfl raw
  | some ``ProofLib.V4.CorePureOp.adcCarry, #[w] =>
    if (← concreteWBits? w).isSome then
      match argVals with
      | [va, vb, vc] =>
        if let (some a, some b, some c) := (← matchInt? va w, ← matchInt? vb w, ← matchBool? vc) then
          return ← tryProofs (mkBool (mkApp4 (mkConst ``ProofLib.V4.evalAdcCarry) w a b c))
            #[mkAppN (mkConst ``evalCorePureOp_adcCarry) #[symAddr, ab, tlsBase, w, a, b, c]]
      | _ => pure ()
    mkRfl raw
  | some ``ProofLib.V4.CorePureOp.adcOvf, #[w] =>
    if (← concreteWBits? w).isSome then
      match argVals with
      | [va, vb, vc] =>
        if let (some a, some b, some c) := (← matchInt? va w, ← matchInt? vb w, ← matchBool? vc) then
          return ← tryProofs (mkBool (mkApp4 (mkConst ``ProofLib.V4.evalAdcOvf) w a b c))
            #[mkAppN (mkConst ``evalCorePureOp_adcOvf) #[symAddr, ab, tlsBase, w, a, b, c]]
      | _ => pure ()
    mkRfl raw
  | some ``ProofLib.V4.CorePureOp.sbb, #[w] =>
    if (← concreteWBits? w).isSome then
      match argVals with
      | [va, vb, vc] =>
        if let (some a, some b, some c) := (← matchInt? va w, ← matchInt? vb w, ← matchBool? vc) then
          return ← tryProofs (mkInt w (mkApp4 (mkConst ``ProofLib.V4.evalSbb) w a b c))
            #[mkAppN (mkConst ``evalCorePureOp_sbb) #[symAddr, ab, tlsBase, w, a, b, c]]
      | _ => pure ()
    mkRfl raw
  | some ``ProofLib.V4.CorePureOp.sbbBorrow, #[w] =>
    if (← concreteWBits? w).isSome then
      match argVals with
      | [va, vb, vc] =>
        if let (some a, some b, some c) := (← matchInt? va w, ← matchInt? vb w, ← matchBool? vc) then
          return ← tryProofs (mkBool (mkApp4 (mkConst ``ProofLib.V4.evalSbbBorrow) w a b c))
            #[mkAppN (mkConst ``evalCorePureOp_sbbBorrow) #[symAddr, ab, tlsBase, w, a, b, c]]
      | _ => pure ()
    mkRfl raw
  | some ``ProofLib.V4.CorePureOp.sbbOvf, #[w] =>
    if (← concreteWBits? w).isSome then
      match argVals with
      | [va, vb, vc] =>
        if let (some a, some b, some c) := (← matchInt? va w, ← matchInt? vb w, ← matchBool? vc) then
          return ← tryProofs (mkBool (mkApp4 (mkConst ``ProofLib.V4.evalSbbOvf) w a b c))
            #[mkAppN (mkConst ``evalCorePureOp_sbbOvf) #[symAddr, ab, tlsBase, w, a, b, c]]
      | _ => pure ()
    mkRfl raw
  | some ``ProofLib.V4.CorePureOp.insertBits, #[w, lo, width] =>
    if let some wBits ← concreteWBits? w then
      match argVals with
      | [va, vb] =>
        if let (some a, some b) := (← matchInt? va w, ← matchInt? vb w) then
          let res ← mkAppM ``ProofLib.V4.bvInsertBits #[lo, width, a, b]
          let mut cands : Array Expr := #[]
          if let some nm := insertBitsLemma? wBits then
            cands := cands.push (mkAppN (mkConst nm) #[symAddr, ab, tlsBase, lo, width, a, b])
          cands := cands.push (mkAppN (mkConst ``evalCorePureOp_insertBits) #[symAddr, ab, tlsBase, w, lo, width, a, b])
          return ← tryProofs (mkInt w res) cands
      | _ => pure ()
    mkRfl raw
  | some ``ProofLib.V4.CorePureOp.insertLane128, #[lo, width] =>
    match argVals with
    | [va, vb] =>
      if let (some a, some b) := (← matchV128? va, ← matchV128? vb) then
        let res ← mkAppM ``ProofLib.V4.bvInsertBits #[lo, width, a, b]
        return ← tryProofs (mkV128 res)
          #[mkAppN (mkConst ``evalCorePureOp_insertLane128) #[symAddr, ab, tlsBase, lo, width, a, b]]
    | _ => pure ()
    mkRfl raw
  | some ``ProofLib.V4.CorePureOp.boolNot, #[] =>
    match argVals with
    | [va] =>
      if let some a ← matchBool? va then
        return ← tryProofs (mkBool (mkApp (mkConst ``not) a))
          #[mkApp4 (mkConst ``evalCorePureOp_boolNot) symAddr ab tlsBase a]
    | _ => pure ()
    mkRfl raw
  | some ``ProofLib.V4.CorePureOp.boolAnd, #[] =>
    match argVals with
    | [va, vb] =>
      if let (some a, some b) := (← matchBool? va, ← matchBool? vb) then
        return ← tryProofs (mkBool (mkApp2 (mkConst ``and) a b))
          #[mkApp5 (mkConst ``evalCorePureOp_boolAnd) symAddr ab tlsBase a b]
    | _ => pure ()
    mkRfl raw
  | some ``ProofLib.V4.CorePureOp.boolOr, #[] =>
    match argVals with
    | [va, vb] =>
      if let (some a, some b) := (← matchBool? va, ← matchBool? vb) then
        return ← tryProofs (mkBool (mkApp2 (mkConst ``or) a b))
          #[mkApp5 (mkConst ``evalCorePureOp_boolOr) symAddr ab tlsBase a b]
    | _ => pure ()
    mkRfl raw
  | some ``ProofLib.V4.CorePureOp.boolXor, #[] =>
    match argVals with
    | [va, vb] =>
      if let (some a, some b) := (← matchBool? va, ← matchBool? vb) then
        return ← tryProofs (mkBool (← mkAppM ``bne #[a, b]))
          #[mkApp5 (mkConst ``evalCorePureOp_boolXor) symAddr ab tlsBase a b]
    | _ => pure ()
    mkRfl raw
  | some ``ProofLib.V4.CorePureOp.select, #[ty] =>
    match argVals with
    | [vc, va, vb] =>
      if let some c ← matchBool? vc then
        let ty' := (← whnfR ty.consumeMData).consumeMData
        if ty'.isAppOfArity ``ProofLib.V4.Ty.int 1 then
          let w := ty'.getAppArgs[0]!.consumeMData
          if let (some a, some b) := (← matchInt? va w, ← matchInt? vb w) then
            let iteExpr ← mkAppM ``ite #[← mkEq c (mkConst ``Bool.true), a, b]
            let v := mkInt w iteExpr
            let mut cands : Array Expr := #[]
            if let some wBits ← concreteWBits? w then
              if let some nm := selectIntLemma? wBits then
                cands := cands.push (mkAppN (mkConst nm) #[symAddr, ab, tlsBase, c, a, b])
            cands := cands.push (mkAppN (mkConst ``ProofLib.V4.evalCorePureOp_select_int)
              #[symAddr, ab, tlsBase, w, c, a, b])
            return ← tryProofs v cands
        else if ty'.isConstOf ``ProofLib.V4.Ty.bool then
          if let (some a, some b) := (← matchBool? va, ← matchBool? vb) then
            let iteExpr ← mkAppM ``ite #[← mkEq c (mkConst ``Bool.true), a, b]
            let v := mkBool iteExpr
            return ← tryProofs v #[mkAppN (mkConst ``ProofLib.V4.evalCorePureOp_select_bool)
              #[symAddr, ab, tlsBase, c, a, b]]
        else if ty'.isConstOf ``ProofLib.V4.Ty.v128 then
          if let (some a, some b) := (← matchV128? va, ← matchV128? vb) then
            let iteExpr ← mkAppM ``ite #[← mkEq c (mkConst ``Bool.true), a, b]
            let v := mkV128 iteExpr
            return ← tryProofs v #[mkAppN (mkConst ``ProofLib.V4.evalCorePureOp_select_v128)
              #[symAddr, ab, tlsBase, c, a, b]]
    | _ => pure ()
    mkRfl raw
  | _, _ =>
    let reduced ← withTransparency .default <| whnf raw
    if reduced.getAppFn.constName? == some ``ProofLib.V4.Val.int ||
       reduced.getAppFn.constName? == some ``ProofLib.V4.Val.v128 ||
       reduced.getAppFn.constName? == some ``ProofLib.V4.Val.bool then
      return ← mkRfl reduced
    mkRfl raw

/-- Fast single pure-op evaluator in MetaM returning `(val, hVal : evalCorePureOp ... = val)`.
When `normL2` is `false` (default), delegates to `evalSinglePureProofLegacy` for exact output-term
parity with `O(1)` equational proofs; when `normL2` is `true`, emits canonical width-specialized
`BitVec 8`/`16`/`32`/`64` forms and unfolds `L2.cmpPredInvert` / closed `evalBinOp`. -/
def evalSinglePureProof (symAddr ab tlsBase pop : Expr) (argVals : List Expr)
    (normL2 : Bool := false) (unfoldOr0 : Bool := false) :
    MetaM (Expr × Expr) := do
  if !normL2 then
    return ← evalSinglePureProofLegacy symAddr ab tlsBase pop argVals
  let pop' := (← whnfR pop.consumeMData).consumeMData
  let valTy := mkConst ``ProofLib.V4.Val
  let argsExpr := packListPrefix valTy argVals none
  let raw := mkApp5 (mkConst ``ProofLib.V4.evalCorePureOp) symAddr ab tlsBase pop argsExpr
  let mkRfl (v : Expr) : MetaM (Expr × Expr) := return (v, ← mkEqRefl v)
  let fromLemma (nm : Name) (lArgs : Array Expr) : MetaM (Expr × Expr) := do
    let pf := mkAppN (mkConst nm) lArgs
    let eqTy ← inferType pf
    match eqTy.eq? with
    | some (_, _, rhs) => return (rhs, pf)
    | none => mkRfl raw
  let matchInt? (v w : Expr) : MetaM (Option Expr) := do
    let v' := (← whnfR v.consumeMData).consumeMData
    if v'.isAppOfArity ``ProofLib.V4.Val.int 2 then
      if ← withTransparency .reducible <| isDefEq v'.getAppArgs[0]! w then
        return some v'.getAppArgs[1]!.consumeMData
    return none
  let matchBool? (v : Expr) : MetaM (Option Expr) := do
    let v' := (← whnfR v.consumeMData).consumeMData
    if v'.isAppOfArity ``ProofLib.V4.Val.bool 1 then
      return some v'.getAppArgs[0]!.consumeMData
    return none
  let matchV128? (v : Expr) : MetaM (Option Expr) := do
    let v' := (← whnfR v.consumeMData).consumeMData
    if v'.isAppOfArity ``ProofLib.V4.Val.v128 1 then
      return some v'.getAppArgs[0]!.consumeMData
    return none
  match pop'.getAppFn.constName?, pop'.getAppArgs with
  | some ``ProofLib.V4.CorePureOp.const, #[w, v] =>
    if argVals.isEmpty then
      if let some v' ← evalClosedEvalBinOp? v normL2 false unfoldOr0 then
        return ← fromLemma ``evalCorePureOp_const_eq #[symAddr, ab, tlsBase, w, v, v', ← mkEqRefl v']
      return ← fromLemma ``evalCorePureOp_const #[symAddr, ab, tlsBase, w, v]
    mkRfl raw
  | some ``ProofLib.V4.CorePureOp.const128, #[v] =>
    if argVals.isEmpty then
      return ← fromLemma ``evalCorePureOp_const128 #[symAddr, ab, tlsBase, v]
    mkRfl raw
  | some ``ProofLib.V4.CorePureOp.constBool, #[b] =>
    if argVals.isEmpty then
      return ← fromLemma ``evalCorePureOp_constBool #[symAddr, ab, tlsBase, b]
    mkRfl raw
  | some ``ProofLib.V4.CorePureOp.tlsBase, #[] =>
    if argVals.isEmpty then
      return ← fromLemma ``evalCorePureOp_tlsBase #[symAddr, ab, tlsBase]
    mkRfl raw
  | some ``ProofLib.V4.CorePureOp.allocaAddr, #[slot, off] =>
    if argVals.isEmpty then
      if let some n ← evalIntNonNegLit? off then
        if n == 0 then
          let (v, pf) ← fromLemma ``evalCorePureOp_allocaAddr_zero #[symAddr, ab, tlsBase, slot]
          if ← withTransparency .default <| isDefEq (← inferType pf) (← mkEq raw v) then
            return (v, pf)
        else
          let (v, pf) ← fromLemma ``evalCorePureOp_allocaAddr_ofNat #[symAddr, ab, tlsBase, slot, mkNatLit n]
          if ← withTransparency .default <| isDefEq (← inferType pf) (← mkEq raw v) then
            return (v, pf)
      return ← fromLemma ``evalCorePureOp_allocaAddr #[symAddr, ab, tlsBase, slot, off]
    mkRfl raw
  | some ``ProofLib.V4.CorePureOp.symAddr, #[sym, off] =>
    if argVals.isEmpty then
      if let some n ← evalIntNonNegLit? off then
        if n == 0 then
          let (v, pf) ← fromLemma ``evalCorePureOp_symAddr_zero #[symAddr, ab, tlsBase, sym]
          if ← withTransparency .default <| isDefEq (← inferType pf) (← mkEq raw v) then
            return (v, pf)
        else
          let (v, pf) ← fromLemma ``evalCorePureOp_symAddr_ofNat #[symAddr, ab, tlsBase, sym, mkNatLit n]
          if ← withTransparency .default <| isDefEq (← inferType pf) (← mkEq raw v) then
            return (v, pf)
      return ← fromLemma ``evalCorePureOp_symAddr #[symAddr, ab, tlsBase, sym, off]
    mkRfl raw
  | some ``ProofLib.V4.CorePureOp.bin, #[bop, w] =>
    match argVals with
    | [va, vb] =>
      if let (some a, some b) := (← matchInt? va w, ← matchInt? vb w) then
        let bop' := (← whnfR bop.consumeMData).consumeMData
        let wBits? ← concreteWBits? w
        if let some bopName := bop'.getAppFn.constName? then
          if bopName == ``ProofLib.V4.BinOp.add then
            if (← evalBvLitVal? b) == some 0 then
              let (v, pf) ← fromLemma ``evalCorePureOp_bin_add_zero_r #[symAddr, ab, tlsBase, w, a]
              if ← withTransparency .default <| isDefEq (← inferType pf) (← mkEq raw v) then
                return (v, pf)
            if (← evalBvLitVal? a) == some 0 then
              let (v, pf) ← fromLemma ``evalCorePureOp_bin_add_zero_l #[symAddr, ab, tlsBase, w, b]
              if ← withTransparency .default <| isDefEq (← inferType pf) (← mkEq raw v) then
                return (v, pf)
          if let some nm := binArithLemma? bopName wBits? then
            if wBits?.isSome && !(← hasWBitsType a) then
              return ← fromLemma nm #[symAddr, ab, tlsBase, a, b]
            else if let some gNm := binArithLemma? bopName none then
              return ← fromLemma gNm #[symAddr, ab, tlsBase, w, a, b]
            else
              return ← fromLemma nm #[symAddr, ab, tlsBase, w, a, b]
          if let some wBits := wBits? then
            if let some nm := binShiftLemma? bopName wBits then
              let bToNat := mkApp2 (mkConst ``BitVec.toNat) (mkNatLit wBits) b
              let bMod ← mkAppM ``HMod.hMod #[bToNat, mkNatLit wBits]
              if let some bvVal ← evalBvLitVal? b then
                let kExpr := mkNatLit (bvVal % wBits)
                if ← withTransparency .default <| isDefEq bMod kExpr then
                  return ← fromLemma nm #[symAddr, ab, tlsBase, a, b, kExpr, ← mkEqRefl kExpr]
              return ← fromLemma nm #[symAddr, ab, tlsBase, a, b, bMod, ← mkEqRefl bMod]
        return ← fromLemma ``evalCorePureOp_bin #[symAddr, ab, tlsBase, bop, w, a, b]
    | _ => pure ()
    mkRfl raw
  | some ``ProofLib.V4.CorePureOp.un, #[uop, w] =>
    match argVals with
    | [va] =>
      if let some a ← matchInt? va w then
        let uop' := (← whnfR uop.consumeMData).consumeMData
        let wBits? ← concreteWBits? w
        if let some uopName := uop'.getAppFn.constName? then
          if let some nm := unOpLemma? uopName wBits? then
            if wBits?.isSome then
              return ← fromLemma nm #[symAddr, ab, tlsBase, a]
            else
              return ← fromLemma nm #[symAddr, ab, tlsBase, w, a]
        return ← fromLemma ``evalCorePureOp_un #[symAddr, ab, tlsBase, uop, w, a]
    | _ => pure ()
    mkRfl raw
  | some ``ProofLib.V4.CorePureOp.zext, #[src, dst] =>
    match argVals with
    | [va] =>
      if let some a ← matchInt? va src then
        if let (some sBits, some dBits) := (← concreteWBits? src, ← concreteWBits? dst) then
          if let some nm := zextLemma? sBits dBits then
            return ← fromLemma nm #[symAddr, ab, tlsBase, a]
        return ← fromLemma ``evalCorePureOp_zext #[symAddr, ab, tlsBase, src, dst, a]
    | _ => pure ()
    mkRfl raw
  | some ``ProofLib.V4.CorePureOp.sext, #[src, dst] =>
    match argVals with
    | [va] =>
      if let some a ← matchInt? va src then
        if let (some sBits, some dBits) := (← concreteWBits? src, ← concreteWBits? dst) then
          if let some nm := sextLemma? sBits dBits then
            return ← fromLemma nm #[symAddr, ab, tlsBase, a]
        return ← fromLemma ``evalCorePureOp_sext #[symAddr, ab, tlsBase, src, dst, a]
    | _ => pure ()
    mkRfl raw
  | some ``ProofLib.V4.CorePureOp.trunc, #[src, dst] =>
    match argVals with
    | [va] =>
      if let some a ← matchInt? va src then
        if let (some sBits, some dBits) := (← concreteWBits? src, ← concreteWBits? dst) then
          if let some nm := truncLemma? sBits dBits then
            return ← fromLemma nm #[symAddr, ab, tlsBase, a]
        return ← fromLemma ``evalCorePureOp_trunc #[symAddr, ab, tlsBase, src, dst, a]
    | _ => pure ()
    mkRfl raw
  | some ``ProofLib.V4.CorePureOp.cmp, #[pred, w] =>
    match argVals with
    | [va, vb] =>
      if let (some a, some b) := (← matchInt? va w, ← matchInt? vb w) then
        let pred' ← do
          if normL2 then
            pure (← withTransparency .default <| whnf pred.consumeMData).consumeMData
          else
            pure (← whnfR pred.consumeMData).consumeMData
        if let (some pName, some wBits) := (pred'.getAppFn.constName?, ← concreteWBits? w) then
          if let some nm := cmpLemma? pName wBits then
            return ← fromLemma nm #[symAddr, ab, tlsBase, a, b]
        if normL2 then
          return ← fromLemma ``evalCorePureOp_cmp #[symAddr, ab, tlsBase, pred, w, a, b]
    | _ => pure ()
    mkRfl raw
  | some ``ProofLib.V4.CorePureOp.ovf, #[pred, w] =>
    match argVals with
    | [va, vb] =>
      if let (some a, some b) := (← matchInt? va w, ← matchInt? vb w) then
        return ← fromLemma ``evalCorePureOp_ovf #[symAddr, ab, tlsBase, pred, w, a, b]
    | [va] =>
      let pred' := (← whnfR pred.consumeMData).consumeMData
      if pred'.isConstOf ``ProofLib.V4.OvfPred.negS then
        if let some a ← matchInt? va w then
          return ← fromLemma ``evalCorePureOp_ovf_negS #[symAddr, ab, tlsBase, w, a]
    | _ => pure ()
    mkRfl raw
  | some ``ProofLib.V4.CorePureOp.adc, #[w] =>
    match argVals with
    | [va, vb, vc] =>
      if let (some a, some b, some c) := (← matchInt? va w, ← matchInt? vb w, ← matchBool? vc) then
        return ← fromLemma ``evalCorePureOp_adc #[symAddr, ab, tlsBase, w, a, b, c]
    | _ => pure ()
    mkRfl raw
  | some ``ProofLib.V4.CorePureOp.adcCarry, #[w] =>
    match argVals with
    | [va, vb, vc] =>
      if let (some a, some b, some c) := (← matchInt? va w, ← matchInt? vb w, ← matchBool? vc) then
        return ← fromLemma ``evalCorePureOp_adcCarry #[symAddr, ab, tlsBase, w, a, b, c]
    | _ => pure ()
    mkRfl raw
  | some ``ProofLib.V4.CorePureOp.adcOvf, #[w] =>
    match argVals with
    | [va, vb, vc] =>
      if let (some a, some b, some c) := (← matchInt? va w, ← matchInt? vb w, ← matchBool? vc) then
        return ← fromLemma ``evalCorePureOp_adcOvf #[symAddr, ab, tlsBase, w, a, b, c]
    | _ => pure ()
    mkRfl raw
  | some ``ProofLib.V4.CorePureOp.sbb, #[w] =>
    match argVals with
    | [va, vb, vc] =>
      if let (some a, some b, some c) := (← matchInt? va w, ← matchInt? vb w, ← matchBool? vc) then
        return ← fromLemma ``evalCorePureOp_sbb #[symAddr, ab, tlsBase, w, a, b, c]
    | _ => pure ()
    mkRfl raw
  | some ``ProofLib.V4.CorePureOp.sbbBorrow, #[w] =>
    match argVals with
    | [va, vb, vc] =>
      if let (some a, some b, some c) := (← matchInt? va w, ← matchInt? vb w, ← matchBool? vc) then
        return ← fromLemma ``evalCorePureOp_sbbBorrow #[symAddr, ab, tlsBase, w, a, b, c]
    | _ => pure ()
    mkRfl raw
  | some ``ProofLib.V4.CorePureOp.sbbOvf, #[w] =>
    match argVals with
    | [va, vb, vc] =>
      if let (some a, some b, some c) := (← matchInt? va w, ← matchInt? vb w, ← matchBool? vc) then
        return ← fromLemma ``evalCorePureOp_sbbOvf #[symAddr, ab, tlsBase, w, a, b, c]
    | _ => pure ()
    mkRfl raw
  | some ``ProofLib.V4.CorePureOp.insertBits, #[w, lo, width] =>
    match argVals with
    | [va, vb] =>
      if let (some a, some b) := (← matchInt? va w, ← matchInt? vb w) then
        if !(← hasWBitsType a) then
          if let some wBits ← concreteWBits? w then
            if let some nm := insertBitsLemma? wBits then
              return ← fromLemma nm #[symAddr, ab, tlsBase, lo, width, a, b]
        return ← fromLemma ``evalCorePureOp_insertBits #[symAddr, ab, tlsBase, w, lo, width, a, b]
    | _ => pure ()
    mkRfl raw
  | some ``ProofLib.V4.CorePureOp.insertLane128, #[lo, width] =>
    match argVals with
    | [va, vb] =>
      if let (some a, some b) := (← matchV128? va, ← matchV128? vb) then
        return ← fromLemma ``evalCorePureOp_insertLane128 #[symAddr, ab, tlsBase, lo, width, a, b]
    | _ => pure ()
    mkRfl raw
  | some ``ProofLib.V4.CorePureOp.parity8, #[] =>
    match argVals with
    | [va] =>
      if let some a ← matchInt? va (mkConst ``ProofLib.V4.W.w8) then
        return ← fromLemma ``evalCorePureOp_parity8 #[symAddr, ab, tlsBase, a]
    | _ => pure ()
    mkRfl raw
  | some ``ProofLib.V4.CorePureOp.boolNot, #[] =>
    match argVals with
    | [va] =>
      if let some a ← matchBool? va then
        return ← fromLemma ``evalCorePureOp_boolNot #[symAddr, ab, tlsBase, a]
    | _ => pure ()
    mkRfl raw
  | some ``ProofLib.V4.CorePureOp.boolAnd, #[] =>
    match argVals with
    | [va, vb] =>
      if let (some a, some b) := (← matchBool? va, ← matchBool? vb) then
        return ← fromLemma ``evalCorePureOp_boolAnd #[symAddr, ab, tlsBase, a, b]
    | _ => pure ()
    mkRfl raw
  | some ``ProofLib.V4.CorePureOp.boolOr, #[] =>
    match argVals with
    | [va, vb] =>
      if let (some a, some b) := (← matchBool? va, ← matchBool? vb) then
        return ← fromLemma ``evalCorePureOp_boolOr #[symAddr, ab, tlsBase, a, b]
    | _ => pure ()
    mkRfl raw
  | some ``ProofLib.V4.CorePureOp.boolXor, #[] =>
    match argVals with
    | [va, vb] =>
      if let (some a, some b) := (← matchBool? va, ← matchBool? vb) then
        return ← fromLemma ``evalCorePureOp_boolXor #[symAddr, ab, tlsBase, a, b]
    | _ => pure ()
    mkRfl raw
  | some ``ProofLib.V4.CorePureOp.select, #[ty] =>
    match argVals with
    | [vc, va, vb] =>
      if let some c ← matchBool? vc then
        let ty' := (← whnfR ty.consumeMData).consumeMData
        if ty'.isAppOfArity ``ProofLib.V4.Ty.int 1 then
          let w := ty'.getAppArgs[0]!.consumeMData
          if let (some a, some b) := (← matchInt? va w, ← matchInt? vb w) then
            if let some wBits ← concreteWBits? w then
              if let some nm := selectIntLemma? wBits then
                return ← fromLemma nm #[symAddr, ab, tlsBase, c, a, b]
            return ← fromLemma ``ProofLib.V4.evalCorePureOp_select_int #[symAddr, ab, tlsBase, w, c, a, b]
        else if ty'.isConstOf ``ProofLib.V4.Ty.bool then
          if let (some a, some b) := (← matchBool? va, ← matchBool? vb) then
            return ← fromLemma ``ProofLib.V4.evalCorePureOp_select_bool #[symAddr, ab, tlsBase, c, a, b]
        else if ty'.isConstOf ``ProofLib.V4.Ty.v128 then
          if let (some a, some b) := (← matchV128? va, ← matchV128? vb) then
            return ← fromLemma ``ProofLib.V4.evalCorePureOp_select_v128 #[symAddr, ab, tlsBase, c, a, b]
    | _ => pure ()
    mkRfl raw
  | _, _ =>
    mkRfl raw

/-- Fast defeq-preserving single pure-op evaluator in MetaM (backwards-compatible projection). -/
def evalSinglePureDefEq (symAddr ab tlsBase pop : Expr) (argVals : List Expr) : MetaM Expr :=
  Prod.fst <$> evalSinglePureProof symAddr ab tlsBase pop argVals

/-- Consume ALL leading `Op.pure` instructions in one `O(1)` proof step (`wpOps_pure_erased_step_val`)
with linear `O(N)` MetaM evaluation (zero exponential `envGetList` duplication). -/
def runWpErasedPure (single : Bool) (normL2 : Bool := false) (unfoldOr0 : Bool := false) : TacticM Bool := do
  let some (ops, lhs, rhs0) ← normalizeGoalToIpmEntails | return false
  let g ← getMainGoal
  let rhs := rhs0.consumeMData
  if !rhs.isAppOfArity ``ProofLib.V4.wpOps 10 then return false
  let args := rhs.getAppArgs
  if !(← g.withContext <| isLeakModelErased args[2]!) then return false
  let opsExpr := args[7]!
  let some (headOp, _) ← g.withContext <| matchOpCons? opsExpr | return false
  let headOp' := (← g.withContext <| whnfR headOp).consumeMData
  if headOp'.getAppFn.constName? != some ``ProofLib.V4.Op.pure then
    return false
  if single then
    evalTactic (← `(tactic| refine ProofLib.V4.Tactics.wpOps_pure_erased_step _ _ _ _ _ ?_))
    simpEnvInGoal normL2
    return true
  else
    -- Fast linear-time `O(N)` MetaM prefix evaluation: chain `wpOps_pure_erased_step_val` with
    -- per-step proof `hVal` so Lean's call-by-name kernel checks each op eagerly in `O(1)` time.
    let applied ← g.withContext do
      let arch := args[1]!
      let envCtx := args[3]!
      let cfg := args[4]!
      let ab := args[5]!
      let onExit := args[6]!
      let envExpr := args[8]!
      let k := args[9]!
      let symAddr := mkApp3 (mkConst ``ProofLib.V4.V4Arch.symAddr) ops.propTy arch envCtx
      let tlsBase := mkApp3 (mkConst ``ProofLib.V4.V4Arch.tlsBase) ops.propTy arch cfg
      let valTy := mkConst ``ProofLib.V4.Val
      let (initElems, tail?) ← unpackListPrefix envExpr normL2
      let mut curElems := initElems
      let envHead := envExpr.consumeMData
      let mut curEnvExpr :=
        if normL2 && tail?.isNone && !(envHead.isAppOfArity ``List.nil 1 || envHead.isAppOfArity ``List.cons 3) then
          packListPrefix valTy initElems none
        else
          envExpr
      let mut curOps := opsExpr
      let mut steps : Array (Expr × Expr × Expr × Expr × Expr × Expr) := #[]
      -- Each entry: `(pop, argVarsExpr, nextOps, curEnvExpr, newVal, hVal)`
      for _ in [:512] do
        let some (opHd, opTl) ← matchOpCons? curOps | break
        let opHd' := (← whnfR opHd).consumeMData
        if !opHd'.isAppOfArity ``ProofLib.V4.Op.pure 2 then break
        let pop := opHd'.getAppArgs[0]!
        let argVarsExpr := opHd'.getAppArgs[1]!
        let some argIdxs ← unpackNatList? argVarsExpr normL2 | break
        let argVals := argIdxs.map fun idx =>
          match curElems[idx]? with
          | some v => v
          | none => mkApp2 (mkConst ``ProofLib.V4.envGet) curEnvExpr (mkNatLit idx)
        let (newVal, hVal) ← evalSinglePureProof symAddr ab tlsBase pop argVals normL2 unfoldOr0
        steps := steps.push (pop, argVarsExpr, opTl, curEnvExpr, newVal, hVal)
        curElems := newVal :: curElems
        curEnvExpr := mkApp3 (mkConst ``List.cons [0]) valTy newVal curEnvExpr
        curOps := opTl
      if steps.isEmpty then return false
      -- Normalize the stopping head op only when `normL2` is enabled (preserving exact
      -- legacy ASTs when `normL2 = false`).
      let mut contOps := curOps
      if normL2 then
        if let some (stopHd, stopTl) ← matchOpCons? curOps then
          let stopHdRed ← normOpExpr stopHd
          if stopHdRed != stopHd then
            if ← withTransparency .default <| isDefEq stopHd stopHdRed then
              contOps := mkApp3 (mkConst ``List.cons [0]) (mkConst ``ProofLib.V4.Op) stopHdRed stopTl
      let env'Expr := curEnvExpr
      let contWp := mkAppN (mkConst ``ProofLib.V4.wpOps)
        #[ops.propTy, arch, mkConst ``ProofLib.V4.LeakModel.erased,
          envCtx, cfg, ab, onExit, contOps, env'Expr, k]
      let mv ← mkFreshExprMVar (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic lhs contWp)
      let mut pf : Expr := mv
      for idx in [:steps.size] do
        let (pop, argVarsExpr, nextOps, stepEnvExpr, newVal, hVal) := steps[steps.size - 1 - idx]!
        pf := mkAppN (mkConst ``wpOps_pure_erased_step_val)
          #[ops.propTy, arch, envCtx, cfg, ab, onExit, pop, argVarsExpr, nextOps,
            stepEnvExpr, newVal, k, lhs, hVal, pf]
      g.assign pf
      replaceMainGoal [mv.mvarId!]
      return true
    if applied then
      if !normL2 then
        evalTactic (← `(tactic|
          try simp only [BitVec.ofInt_ofNat, BitVec.add_zero, BitVec.zero_add]))
      return true
    -- Fallback to single-step pure if prefix contains symbolic `argVars`.
    evalTactic (← `(tactic| refine ProofLib.V4.Tactics.wpOps_pure_erased_step _ _ _ _ _ ?_))
    simpEnvInGoal normL2
    return true

/-- Shallowly rewrite `IpmLogic.pure (a = b)` to `IpmLogic.pure True` inside `sepConj`/`bupd`
wrappers when `a` and `b` are reducibly defeq, without ever descending into `BitVec` or `ptsTo`. -/
private partial def simpTrivialPureEqs? (ops : IpmOps) (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let e0 := e.consumeMData
  if e0.isAppOfArity ``IpmLogic.pure 3 then
    let p := e0.getAppArgs[2]!.consumeMData
    if let some (α, a, b) := p.eq? then
      if a == b || (← withTransparency .reducible <| isDefEq a b) then
        let u ← getLevel α
        let hProp := mkApp2 (mkConst ``eq_self [u]) α a
        let pureFn := mkApp2 (mkConst ``IpmLogic.pure) ops.propTy ops.logic
        let e' := mkApp pureFn (mkConst ``True)
        let hEq ← mkCongrArg pureFn hProp
        return some (e', hEq)
    return none
  if e0.isAppOfArity ``IpmLogic.bupd 3 then
    let body := e0.getAppArgs[2]!
    if let some (body', hBody) ← simpTrivialPureEqs? ops body then
      let bupdFn := mkApp2 (mkConst ``IpmLogic.bupd) ops.propTy ops.logic
      return some (mkApp bupdFn body', ← mkCongrArg bupdFn hBody)
    return none
  if e0.isAppOfArity ``IpmLogic.sepConj 4 then
    let a := e0.getAppArgs[2]!
    let b := e0.getAppArgs[3]!
    let ra? ← simpTrivialPureEqs? ops a
    let rb? ← simpTrivialPureEqs? ops b
    match ra?, rb? with
    | none, none => return none
    | some (a', ha), none =>
      let e' := mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic a' b
      let hEq ← mkCongrFun (← mkCongrArg (mkApp2 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic) ha) b
      return some (e', hEq)
    | none, some (b', hb) =>
      let e' := mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic a b'
      let hEq ← mkCongrArg (mkApp3 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic a) hb
      return some (e', hEq)
    | some (a', ha), some (b', hb) =>
      let e' := mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic a' b'
      let h1 ← mkCongrArg (mkApp2 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic) ha
      let hEq ← mkCongr h1 hb
      return some (e', hEq)
  return none

/-- Look up slot `varExpr` in a cons-spine `env` in `O(idx)` pointer hops without inspecting
other elements' bodies or running `simp`. -/
private def evalEnvVarFast? (env varExpr : Expr) : MetaM (Option Expr) := do
  let some idx ← evalNatLit? varExpr | return none
  let mut cur := env.consumeMData
  if !(cur.isAppOfArity ``List.nil 1 || cur.isAppOfArity ``List.cons 3) then
    match cur.getAppFn.constName? with
    | some ``List.reverse
    | some ``List.reverseAux
    | some ``List.map =>
      cur := (← withTransparency .default <| whnf cur).consumeMData
    | _ => pure ()
  for _ in [:idx] do
    cur := (← whnfR cur).consumeMData
    if !cur.isAppOfArity ``List.cons 3 then return none
    cur := cur.getAppArgs[2]!.consumeMData
    if !(cur.isAppOfArity ``List.nil 1 || cur.isAppOfArity ``List.cons 3) then
      match cur.getAppFn.constName? with
      | some ``List.reverse
      | some ``List.reverseAux
      | some ``List.map =>
        cur := (← withTransparency .default <| whnf cur).consumeMData
      | _ => pure ()
  cur := (← whnfR cur).consumeMData
  if cur.isAppOfArity ``List.cons 3 then
    return some cur.getAppArgs[1]!.consumeMData
  return none

/-- Evaluate `envGetList env varsExpr` in `O(|vars| · maxIdx)` pointer hops without running `simp`. -/
private def evalEnvGetListFast? (env varsExpr : Expr) : MetaM (Option (Expr × Expr)) := do
  let some idxs ← unpackNatList? varsExpr | return none
  let mut vals : List Expr := []
  for idx in idxs do
    let some v ← evalEnvVarFast? env (mkNatLit idx) | return none
    vals := vals ++ [v]
  let vsExpr := packListPrefix (mkConst ``ProofLib.V4.Val) vals none
  return some (vsExpr, ← mkEqRefl vsExpr)

/-- Evaluate `(envGet env addrVar).as64` directly via `val_as64_int64` without running `simp`. -/
private def evalAddrFast? (env addrVar : Expr) : MetaM (Option (Expr × Expr)) := do
  let some v ← evalEnvVarFast? env addrVar | return none
  let v' := (← whnfR v).consumeMData
  if v'.isAppOfArity ``ProofLib.V4.Val.int 2 then
    if (← whnfR v'.getAppArgs[0]!.consumeMData).consumeMData.isConstOf ``ProofLib.V4.W.w64 then
      let x := v'.getAppArgs[1]!.consumeMData
      return some (x, mkApp (mkConst ``val_as64_int64) x)
  return none

/-- Evaluate `(envGet env condVar).asBool` directly via `Val.asBool_bool` without running `simp`. -/
private def evalCondBoolFast? (env condVar : Expr) : MetaM (Option (Expr × Expr)) := do
  let some v ← evalEnvVarFast? env condVar | return none
  let v' := (← whnfR v).consumeMData
  if v'.isAppOfArity ``ProofLib.V4.Val.bool 1 then
    let b := v'.getAppArgs[0]!.consumeMData
    return some (b, mkApp (mkConst ``ProofLib.V4.Val.asBool_bool) b)
  return none

/-- Evaluate `Val.decodeLE wExpr bsExpr` in `O(1)` via `val_decodeLE_w*` without running `simp`. -/
private def evalDecodeLEFast? (wExpr bsExpr : Expr) : MetaM (Option (Expr × Expr)) := do
  let w' := (← whnfR wExpr.consumeMData).consumeMData
  let bs' := (← whnfR bsExpr.consumeMData).consumeMData
  match w'.constName? with
  | some ``ProofLib.V4.MemW.w8 =>
    if bs'.isAppOfArity ``List.cons 3 then
      let tl := (← whnfR bs'.getAppArgs[2]!.consumeMData).consumeMData
      if tl.isAppOfArity ``List.nil 1 then
        let b := bs'.getAppArgs[1]!.consumeMData
        return some (mkApp2 (mkConst ``ProofLib.V4.Val.int) (mkConst ``ProofLib.V4.W.w8) b,
          mkApp (mkConst ``val_decodeLE_w8) b)
  | some ``ProofLib.V4.MemW.w16 =>
    if bs'.isAppOfArity ``AsmCore.leBytes16 1 then
      let x := bs'.getAppArgs[0]!.consumeMData
      return some (mkApp2 (mkConst ``ProofLib.V4.Val.int) (mkConst ``ProofLib.V4.W.w16) x,
        mkApp (mkConst ``val_decodeLE_w16) x)
  | some ``ProofLib.V4.MemW.w32 =>
    if bs'.isAppOfArity ``AsmCore.leBytes32 1 then
      let x := bs'.getAppArgs[0]!.consumeMData
      return some (mkApp2 (mkConst ``ProofLib.V4.Val.int) (mkConst ``ProofLib.V4.W.w32) x,
        mkApp (mkConst ``val_decodeLE_w32) x)
  | some ``ProofLib.V4.MemW.w64 =>
    if bs'.isAppOfArity ``AsmCore.leBytes64 1 then
      let x := bs'.getAppArgs[0]!.consumeMData
      return some (mkApp2 (mkConst ``ProofLib.V4.Val.int) (mkConst ``ProofLib.V4.W.w64) x,
        mkApp (mkConst ``val_decodeLE_w64) x)
  | some ``ProofLib.V4.MemW.w128 =>
    if bs'.isAppOfArity ``AsmCore.leBytes128 1 then
      let x := bs'.getAppArgs[0]!.consumeMData
      return some (mkApp (mkConst ``ProofLib.V4.Val.v128) x,
        mkApp (mkConst ``val_decodeLE_w128) x)
  | _ => pure ()
  return none

/-- Evaluate `Val.encodeLE wExpr (envGet env valVar)` in `O(idx)` via `val_encodeLE_w*` without
inspecting the stored value's expression tree or running `simp`. -/
private def evalEncodeLEFast? (wExpr env valVar : Expr) : MetaM (Option (Expr × Expr)) := do
  let some v ← evalEnvVarFast? env valVar | return none
  let w' := (← whnfR wExpr.consumeMData).consumeMData
  let v' := (← whnfR v.consumeMData).consumeMData
  match w'.constName? with
  | some ``ProofLib.V4.MemW.w8 =>
    if v'.isAppOfArity ``ProofLib.V4.Val.int 2 &&
        (← whnfR v'.getAppArgs[0]!.consumeMData).consumeMData.isConstOf ``ProofLib.V4.W.w8 then
      let x := v'.getAppArgs[1]!.consumeMData
      let bs := mkApp3 (mkConst ``List.cons [0]) (mkApp (mkConst ``BitVec) (mkNatLit 8)) x
        (mkApp (mkConst ``List.nil [0]) (mkApp (mkConst ``BitVec) (mkNatLit 8)))
      return some (bs, mkApp (mkConst ``val_encodeLE_w8) x)
  | some ``ProofLib.V4.MemW.w16 =>
    if v'.isAppOfArity ``ProofLib.V4.Val.int 2 &&
        (← whnfR v'.getAppArgs[0]!.consumeMData).consumeMData.isConstOf ``ProofLib.V4.W.w16 then
      let x := v'.getAppArgs[1]!.consumeMData
      return some (mkApp (mkConst ``AsmCore.leBytes16) x, mkApp (mkConst ``val_encodeLE_w16) x)
  | some ``ProofLib.V4.MemW.w32 =>
    if v'.isAppOfArity ``ProofLib.V4.Val.int 2 &&
        (← whnfR v'.getAppArgs[0]!.consumeMData).consumeMData.isConstOf ``ProofLib.V4.W.w32 then
      let x := v'.getAppArgs[1]!.consumeMData
      return some (mkApp (mkConst ``AsmCore.leBytes32) x, mkApp (mkConst ``val_encodeLE_w32) x)
  | some ``ProofLib.V4.MemW.w64 =>
    if v'.isAppOfArity ``ProofLib.V4.Val.int 2 &&
        (← whnfR v'.getAppArgs[0]!.consumeMData).consumeMData.isConstOf ``ProofLib.V4.W.w64 then
      let x := v'.getAppArgs[1]!.consumeMData
      return some (mkApp (mkConst ``AsmCore.leBytes64) x, mkApp (mkConst ``val_encodeLE_w64) x)
  | some ``ProofLib.V4.MemW.w128 =>
    if v'.isAppOfArity ``ProofLib.V4.Val.v128 1 then
      let x := v'.getAppArgs[0]!.consumeMData
      return some (mkApp (mkConst ``AsmCore.leBytes128) x, mkApp (mkConst ``val_encodeLE_w128) x)
  | _ => pure ()
  return none

/-- Simplify ONLY the newly pushed head value of `wpOps ... (v1 :: env) k` without traversing `env`
or deep BitVec DAGs (uses `evalDecodeLEFast?` first, falling back to `simpPureExprEq?`). -/
private def simplifyLoadHeadInGoal : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let some (ops, lhs, rhs) ← extractIpmEntails? (← instantiateMVars (← g.getType)) | return ()
    if !rhs.isAppOfArity ``ProofLib.V4.wpOps 10 then return ()
    let rArgs := rhs.getAppArgs
    if !(← isLeakModelErased rArgs[2]!) then return ()
    let env := rArgs[8]!.consumeMData
    if !env.isAppOfArity ``List.cons 3 then return ()
    let v1 := env.getAppArgs[1]!.consumeMData
    let envTail := env.getAppArgs[2]!
    let fast? ←
      if v1.isAppOfArity ``ProofLib.V4.Val.decodeLE 2 then
        evalDecodeLEFast? v1.getAppArgs[0]! v1.getAppArgs[1]!
      else
        pure none
    let res? ← match fast? with
      | some r => pure (some r)
      | none => simpPureExprEq? v1
    if let some (v2, hEq) := res? then
      if v2 != v1 then
        let newEnv := mkApp3 (mkConst ``List.cons [0]) (mkConst ``ProofLib.V4.Val) v2 envTail
        let contWp := mkAppN (mkConst ``ProofLib.V4.wpOps)
          #[ops.propTy, rArgs[1]!, mkConst ``ProofLib.V4.LeakModel.erased,
            rArgs[3]!, rArgs[4]!, rArgs[5]!, rArgs[6]!, rArgs[7]!, newEnv, rArgs[9]!]
        let mv ← mkFreshExprMVar (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic lhs contWp)
        let pf := mkAppN (mkConst ``ProofLib.V4.Tactics.wpOps_env_cons_eq)
          #[ops.propTy, rArgs[1]!, rArgs[3]!, rArgs[4]!, rArgs[5]!, rArgs[6]!,
            rArgs[7]!, v1, v2, envTail, rArgs[9]!, lhs, hEq, mv]
        g.assign pf
        replaceMainGoal [mv.mvarId!]

/-- Simplify ONLY the LHS of an `Entails` goal without traversing the RHS `wpOps` / `env`. -/
private def simplifyStoreLhsInGoal : TacticM Unit := do
  let g ← getMainGoal
  g.withContext do
    let some (ops, lhs, rhs) ← extractIpmEntails? (← instantiateMVars (← g.getType)) | return ()
    if let some (lhs', hEq) ← simpPureExprEq? lhs then
      if lhs' != lhs then
        let mv ← mkFreshExprMVar (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic lhs' rhs)
        let pf := mkAppN (mkConst ``ProofLib.V4.Tactics.entails_lhs_eq)
          #[ops.propTy, ops.logic, lhs, lhs', rhs, hEq, mv]
        g.assign pf
        replaceMainGoal [mv.mvarId!]

/-- Step an `.erased` `Op.load` or `Op.loadAtm` by auto-pulling a matching `ptsTo` (exact,
scalar `ptsToU*`, or sub-slice) from the LHS `sepConj` tree. -/
def runWpErasedLoad (normL2 : Bool := false) : TacticM Bool := do
  let g ← getMainGoal
  g.withContext do
    let gType ← instantiateMVars (← g.getType)
    let some (ops, lhs, rhs) ← extractIpmEntails? gType | return false
    if !rhs.isAppOfArity ``ProofLib.V4.wpOps 10 then return false
    let rArgs := rhs.getAppArgs
    if !(← isLeakModelErased rArgs[2]!) then return false
    let arch := rArgs[1]!
    let envCtx := rArgs[3]!
    let cfg := rArgs[4]!
    let ab := rArgs[5]!
    let onExit := rArgs[6]!
    let opsExpr := rArgs[7]!
    let env := rArgs[8]!
    let k := rArgs[9]!
    let some (headOp, rest) ← matchOpCons? opsExpr | return false
    let headOp' ← whnfR headOp
    let (isAtm, wExpr, ordOpt?, addrVar) ←
      if headOp'.isAppOfArity ``ProofLib.V4.Op.load 2 then
        pure (false, headOp'.getAppArgs[0]!, none, headOp'.getAppArgs[1]!)
      else if headOp'.isAppOfArity ``ProofLib.V4.Op.loadAtm 3 then
        pure (true, headOp'.getAppArgs[0]!, some headOp'.getAppArgs[1]!, headOp'.getAppArgs[2]!)
      else
        return false
    let some wBytes ← evalNatLit? (mkApp (mkConst ``ProofLib.V4.MemW.bytes) wExpr) | return false
    let addrRaw := mkApp (mkConst ``ProofLib.V4.Val.as64) (mkApp2 (mkConst ``ProofLib.V4.envGet) env addrVar)
    let addrFast? ← evalAddrFast? env addrVar
    let tgtAddr ← match addrFast? with
      | some (a, _) => pure a
      | none => simpPureExpr addrRaw
    let proveAddrTarget? (a : Expr) : MetaM (Option Expr) := do
      if let some (af, hf) := addrFast? then
        if ← withTransparency .reducible <| isDefEq af a then
          return some hf
      proveAddrEq? addrRaw a
    let atoms := flattenSepConj ops lhs
    -- Pass 1: exact `ptsTo a dq bs` (including scalar `ptsToU*`) with `bs.length = w.bytes`.
    for atom in atoms do
      if let some (a, dq, bs, unfolded) ← matchPtsTo? ops atom then
        if let some (len, lenPf) ← inferByteListLen? bs then
          if len == wBytes then
            if let some hAddr ← proveAddrTarget? a then
              if let some (frame, hPull) ← buildSepPullExact? ops lhs atom then
                let hEq ← if unfolded then mkEqRefl atom else mkEqRefl atom
                let newEnv := mkApp3 (mkConst ``List.cons [0]) (mkConst ``ProofLib.V4.Val)
                  (mkApp2 (mkConst ``ProofLib.V4.Val.decodeLE) wExpr bs) env
                let contWp := mkAppN (mkConst ``ProofLib.V4.wpOps)
                  #[ops.propTy, arch, mkConst ``ProofLib.V4.LeakModel.erased,
                    envCtx, cfg, ab, onExit, rest, newEnv, k]
                let mv ← mkFreshExprMVar (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic lhs contWp)
                let pf ←
                  if isAtm then
                    pure (mkAppN (mkConst ``wpOps_loadAtm_ptsTo_pulled_erased)
                      #[ops.propTy, arch, envCtx, cfg, ab, onExit, wExpr, ordOpt?.get!, addrVar,
                        rest, env, k, lhs, atom, frame, a, dq, bs, hPull, hEq, hAddr, lenPf, mv])
                  else
                    pure (mkAppN (mkConst ``wpOps_load_ptsTo_pulled_erased)
                      #[ops.propTy, arch, envCtx, cfg, ab, onExit, wExpr, addrVar,
                        rest, env, k, lhs, atom, frame, a, dq, bs, hPull, hEq, hAddr, lenPf, mv])
                g.assign pf
                replaceMainGoal [mv.mvarId!]
                if normL2 then simplifyLoadHeadInGoal else simpEnvInGoal false
                return true
    -- Pass 2: sub-slice inside `ptsTo base dq bs` at `tgtAddr = base + BitVec.ofNat 64 idx`
    -- (supports both concrete and symbolic `Nat` offsets; non-atomic `.load`).
    if !isAtm then
      for atom in atoms do
        if let some (base, dq, bs, false) ← matchPtsTo? ops atom then
          if let some idxExpr ← parseBaseSymOffset? base tgtAddr then
            let sumExpr ← mkAppM ``HAdd.hAdd #[idxExpr, mkApp (mkConst ``ProofLib.V4.MemW.bytes) wExpr]
            let bsLenExpr := mkApp2 (mkConst ``List.length [0]) (mkApp (mkConst ``BitVec) (mkNatLit 8)) bs
            let bndTy ← mkAppM ``LE.le #[sumExpr, bsLenExpr]
            if let some hBnd ← tryProvePure? bndTy then
              if let some hAddr ← proveBasePlusSymOffEq? addrRaw base idxExpr then
                if let some (frame, hPull) ← buildSepPullExact? ops lhs atom then
                  let sliceBs := mkApp3 (mkConst ``List.take [0]) (mkApp (mkConst ``BitVec) (mkNatLit 8))
                    (mkApp (mkConst ``ProofLib.V4.MemW.bytes) wExpr)
                    (mkApp3 (mkConst ``List.drop [0]) (mkApp (mkConst ``BitVec) (mkNatLit 8)) idxExpr bs)
                  let newEnv := mkApp3 (mkConst ``List.cons [0]) (mkConst ``ProofLib.V4.Val)
                    (mkApp2 (mkConst ``ProofLib.V4.Val.decodeLE) wExpr sliceBs) env
                  let contWp := mkAppN (mkConst ``ProofLib.V4.wpOps)
                    #[ops.propTy, arch, mkConst ``ProofLib.V4.LeakModel.erased,
                      envCtx, cfg, ab, onExit, rest, newEnv, k]
                  let mv ← mkFreshExprMVar (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic lhs contWp)
                  let pf := mkAppN (mkConst ``wpOps_load_slice_pulled_erased)
                    #[ops.propTy, arch, envCtx, cfg, ab, onExit, wExpr, addrVar,
                      rest, env, k, lhs, frame, base, dq, bs, idxExpr, hPull, hAddr, hBnd, mv]
                  g.assign pf
                  replaceMainGoal [mv.mvarId!]
                  if normL2 then simplifyLoadHeadInGoal else simpEnvInGoal false
                  return true
    return false

/-- Step an `.erased` `Op.store` or `Op.storeAtm` by auto-pulling:
1. Exact `ptsTo a .full oldBs` (including scalar `ptsToU*`),
2. Exact `ptsToUninit a w.bytes`,
3. Larger `ptsToUninit base total` at offset `0` or `off` (auto-splitting into sub-slices!),
4. Sub-slice inside `ptsTo base .full bs`, or
5. Overlapping mixed contiguous chunks covering `[tgtAddr, tgtAddr + w.bytes)` via `|==>`. -/
def runWpErasedStore (normL2 : Bool := false) : TacticM Bool := do
  let g ← getMainGoal
  g.withContext do
    let gType ← instantiateMVars (← g.getType)
    let some (ops, lhs, rhs) ← extractIpmEntails? gType | return false
    if !rhs.isAppOfArity ``ProofLib.V4.wpOps 10 then return false
    let rArgs := rhs.getAppArgs
    if !(← isLeakModelErased rArgs[2]!) then return false
    let arch := rArgs[1]!
    let envCtx := rArgs[3]!
    let cfg := rArgs[4]!
    let ab := rArgs[5]!
    let onExit := rArgs[6]!
    let opsExpr := rArgs[7]!
    let env := rArgs[8]!
    let k := rArgs[9]!
    let some (headOp, rest) ← matchOpCons? opsExpr | return false
    let headOp' ← whnfR headOp
    let (isAtm, wExpr, ordOpt?, addrVar, valVar) ←
      if headOp'.isAppOfArity ``ProofLib.V4.Op.store 3 then
        pure (false, headOp'.getAppArgs[0]!, none, headOp'.getAppArgs[1]!, headOp'.getAppArgs[2]!)
      else if headOp'.isAppOfArity ``ProofLib.V4.Op.storeAtm 4 then
        pure (true, headOp'.getAppArgs[0]!, some headOp'.getAppArgs[1]!,
          headOp'.getAppArgs[2]!, headOp'.getAppArgs[3]!)
      else
        return false
    let some wBytes ← evalNatLit? (mkApp (mkConst ``ProofLib.V4.MemW.bytes) wExpr) | return false
    let addrRaw := mkApp (mkConst ``ProofLib.V4.Val.as64) (mkApp2 (mkConst ``ProofLib.V4.envGet) env addrVar)
    let addrFast? ← evalAddrFast? env addrVar
    let tgtAddr ← match addrFast? with
      | some (a, _) => pure a
      | none => simpPureExpr addrRaw
    let proveAddrTarget? (a : Expr) : MetaM (Option Expr) := do
      if let some (af, hf) := addrFast? then
        if ← withTransparency .reducible <| isDefEq af a then
          return some hf
      proveAddrEq? addrRaw a
    let encBytes := mkApp2 (mkConst ``ProofLib.V4.Val.encodeLE) wExpr
      (mkApp2 (mkConst ``ProofLib.V4.envGet) env valVar)
    let encFast? ← if normL2 then evalEncodeLEFast? wExpr env valVar else pure none
    let finishStore : TacticM Unit := do
      if normL2 then simplifyStoreLhsInGoal else simpEnvInGoal false
    let contWp := mkAppN (mkConst ``ProofLib.V4.wpOps)
      #[ops.propTy, arch, mkConst ``ProofLib.V4.LeakModel.erased,
        envCtx, cfg, ab, onExit, rest, env, k]
    let atoms := flattenSepConj ops lhs
    -- Pass 1: exact `ptsTo a .full oldBs` (including scalar `ptsToU*`).
    for atom in atoms do
      if let some (a, dq, bs, _unfolded) ← matchPtsTo? ops atom then
        if ← isDfracFull dq then
          if let some (len, lenPf) ← inferByteListLen? bs then
            if len == wBytes then
              if let some hAddr ← proveAddrTarget? a then
                if let some (frame, hPull) ← buildSepPullExact? ops lhs atom then
                  let hEq ← mkEqRefl atom
                  if let some (fastBs, hBytes) := encFast? then
                    let newPts := mkApp5 (mkConst ``IpmLogic.ptsTo) ops.propTy ops.logic a
                      (mkConst ``AtomSep.Dfrac.full) fastBs
                    let nextLhs := mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic newPts frame
                    let mv ← mkFreshExprMVar (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic nextLhs contWp)
                    let pf ←
                      if isAtm then
                        pure (mkAppN (mkConst ``ProofLib.V4.Tactics.wpOps_storeAtm_full_pulled_erased_bytes)
                          #[ops.propTy, arch, envCtx, cfg, ab, onExit, wExpr, ordOpt?.get!, addrVar, valVar,
                            rest, env, k, lhs, atom, frame, a, bs, fastBs, hPull, hEq, hAddr, lenPf, hBytes, mv])
                      else
                        pure (mkAppN (mkConst ``ProofLib.V4.Tactics.wpOps_store_full_pulled_erased_bytes)
                          #[ops.propTy, arch, envCtx, cfg, ab, onExit, wExpr, addrVar, valVar,
                            rest, env, k, lhs, atom, frame, a, bs, fastBs, hPull, hEq, hAddr, lenPf, hBytes, mv])
                    g.assign pf
                    replaceMainGoal [mv.mvarId!]
                    return true
                  let newPts := mkApp5 (mkConst ``IpmLogic.ptsTo) ops.propTy ops.logic a
                    (mkConst ``AtomSep.Dfrac.full) encBytes
                  let nextLhs := mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic newPts frame
                  let mv ← mkFreshExprMVar (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic nextLhs contWp)
                  let pf ←
                    if isAtm then
                      pure (mkAppN (mkConst ``wpOps_storeAtm_full_pulled_erased)
                        #[ops.propTy, arch, envCtx, cfg, ab, onExit, wExpr, ordOpt?.get!, addrVar, valVar,
                          rest, env, k, lhs, atom, frame, a, bs, hPull, hEq, hAddr, lenPf, mv])
                    else
                      pure (mkAppN (mkConst ``wpOps_store_full_pulled_erased)
                        #[ops.propTy, arch, envCtx, cfg, ab, onExit, wExpr, addrVar, valVar,
                          rest, env, k, lhs, atom, frame, a, bs, hPull, hEq, hAddr, lenPf, mv])
                  g.assign pf
                  replaceMainGoal [mv.mvarId!]
                  finishStore
                  return true
    -- Pass 2: exact `ptsToUninit a w.bytes`.
    for atom in atoms do
      if let some (a, lenExpr) := matchPtsToUninit? ops atom then
        if let some n ← evalNatLit? lenExpr then
          if n == wBytes then
            if let some hAddr ← proveAddrEq? addrRaw a then
              if let some (frame, hPull) ← buildSepPullExact? ops lhs atom then
                let newPts := mkApp5 (mkConst ``IpmLogic.ptsTo) ops.propTy ops.logic a
                  (mkConst ``AtomSep.Dfrac.full) encBytes
                let nextLhs := mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic newPts frame
                let mv ← mkFreshExprMVar (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic nextLhs contWp)
                let pf ←
                  if isAtm then
                    pure (mkAppN (mkConst ``wpOps_storeAtm_uninit_pulled_erased)
                      #[ops.propTy, arch, envCtx, cfg, ab, onExit, wExpr, ordOpt?.get!, addrVar, valVar,
                        rest, env, k, lhs, frame, a, hPull, hAddr, mv])
                  else
                    pure (mkAppN (mkConst ``wpOps_store_uninit_pulled_erased)
                      #[ops.propTy, arch, envCtx, cfg, ab, onExit, wExpr, addrVar, valVar,
                        rest, env, k, lhs, frame, a, hPull, hAddr, mv])
                g.assign pf
                replaceMainGoal [mv.mvarId!]
                finishStore
                return true
    -- Pass 3: larger `ptsToUninit base total` covering `[tgtAddr, tgtAddr + w.bytes)` (non-atomic).
    if !isAtm then
      for atom in atoms do
        if let some (base, totalExpr) := matchPtsToUninit? ops atom then
          if let some total ← evalNatLit? totalExpr then
            if let some off ← parseBaseOffset? base tgtAddr then
              if off + wBytes ≤ total then
                if let some (frame, hPull) ← buildSepPullExact? ops lhs atom then
                  if off == 0 then
                    if let some hAddr ← proveAddrEq? addrRaw base then
                      let hLeTy ← mkAppM ``LE.le #[mkApp (mkConst ``ProofLib.V4.MemW.bytes) wExpr, totalExpr]
                      if let some hLe ← tryProvePure? hLeTy then
                        let newPts := mkApp5 (mkConst ``IpmLogic.ptsTo) ops.propTy ops.logic base
                          (mkConst ``AtomSep.Dfrac.full) encBytes
                        let tailAddr ← mkAppM ``HAdd.hAdd
                          #[base, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64)
                            (mkApp (mkConst ``ProofLib.V4.MemW.bytes) wExpr)]
                        let tailLen ← mkAppM ``HSub.hSub #[totalExpr, mkApp (mkConst ``ProofLib.V4.MemW.bytes) wExpr]
                        let tailUninit := mkApp4 (mkConst ``IpmLogic.ptsToUninit) ops.propTy ops.logic tailAddr tailLen
                        let nextLhs := mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic newPts
                          (mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic tailUninit frame)
                        let mv ← mkFreshExprMVar (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic nextLhs contWp)
                        let pf := mkAppN (mkConst ``wpOps_store_uninit_prefix_pulled_erased)
                          #[ops.propTy, arch, envCtx, cfg, ab, onExit, wExpr, addrVar, valVar,
                            rest, env, k, lhs, frame, base, totalExpr, hPull, hAddr, hLe, mv]
                        g.assign pf
                        replaceMainGoal [mv.mvarId!]
                        finishStore
                        return true
                  else
                    if let some hAddr ← proveBasePlusOffEq? addrRaw base off then
                      let sumExpr ← mkAppM ``HAdd.hAdd #[mkNatLit off, mkApp (mkConst ``ProofLib.V4.MemW.bytes) wExpr]
                      let hBndTy ← mkAppM ``LE.le #[sumExpr, totalExpr]
                      if let some hBnd ← tryProvePure? hBndTy then
                        let preUninit := mkApp4 (mkConst ``IpmLogic.ptsToUninit) ops.propTy ops.logic base (mkNatLit off)
                        let midAddr ← mkAppM ``HAdd.hAdd #[base, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) (mkNatLit off)]
                        let midPts := mkApp5 (mkConst ``IpmLogic.ptsTo) ops.propTy ops.logic midAddr
                          (mkConst ``AtomSep.Dfrac.full) encBytes
                        let tailAddr ← mkAppM ``HAdd.hAdd #[base, mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit 64) sumExpr]
                        let tailLen ← mkAppM ``HSub.hSub #[totalExpr, sumExpr]
                        let tailUninit := mkApp4 (mkConst ``IpmLogic.ptsToUninit) ops.propTy ops.logic tailAddr tailLen
                        let nextLhs := mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic preUninit
                          (mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic midPts
                            (mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic tailUninit frame))
                        let mv ← mkFreshExprMVar (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic nextLhs contWp)
                        let pf := mkAppN (mkConst ``wpOps_store_uninit_subslice_pulled_erased)
                          #[ops.propTy, arch, envCtx, cfg, ab, onExit, wExpr, addrVar, valVar,
                            rest, env, k, lhs, frame, base, totalExpr, mkNatLit off, hPull, hAddr, hBnd, mv]
                        g.assign pf
                        replaceMainGoal [mv.mvarId!]
                        finishStore
                        return true
    -- Pass 4: in-place sub-slice inside `ptsTo base .full bs` (concrete or symbolic `Nat` index; non-atomic).
    if !isAtm then
      for atom in atoms do
        if let some (base, dq, bs, false) ← matchPtsTo? ops atom then
          if ← isDfracFull dq then
            if let some idxExpr ← parseBaseSymOffset? base tgtAddr then
              let sumExpr ← mkAppM ``HAdd.hAdd #[idxExpr, mkApp (mkConst ``ProofLib.V4.MemW.bytes) wExpr]
              let bsLenExpr := mkApp2 (mkConst ``List.length [0]) (mkApp (mkConst ``BitVec) (mkNatLit 8)) bs
              let bndTy ← mkAppM ``LE.le #[sumExpr, bsLenExpr]
              if let some hBnd ← tryProvePure? bndTy then
                if let some hAddr ← proveBasePlusSymOffEq? addrRaw base idxExpr then
                  if let some (frame, hPull) ← buildSepPullExact? ops lhs atom then
                    let byteTy := mkApp (mkConst ``BitVec) (mkNatLit 8)
                    let preBs := mkApp3 (mkConst ``List.take [0]) byteTy idxExpr bs
                    let sufBs := mkApp3 (mkConst ``List.drop [0]) byteTy sumExpr bs
                    let preEnc ← mkAppM ``HAppend.hAppend #[preBs, encBytes]
                    let newBs ← mkAppM ``HAppend.hAppend #[preEnc, sufBs]
                    let newPts := mkApp5 (mkConst ``IpmLogic.ptsTo) ops.propTy ops.logic base
                      (mkConst ``AtomSep.Dfrac.full) newBs
                    let nextLhs := mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic newPts frame
                    let mv ← mkFreshExprMVar (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic nextLhs contWp)
                    let pf := mkAppN (mkConst ``wpOps_store_slice_pulled_erased)
                      #[ops.propTy, arch, envCtx, cfg, ab, onExit, wExpr, addrVar, valVar,
                        rest, env, k, lhs, frame, base, bs, idxExpr, hPull, hAddr, hBnd, mv]
                    g.assign pf
                    replaceMainGoal [mv.mvarId!]
                    finishStore
                    return true
    -- Pass 5: overlapping mixed contiguous chunks covering `[tgtAddr, tgtAddr + w.bytes)` via `|==>`.
    if !isAtm then
      let wBytesExpr := mkApp (mkConst ``ProofLib.V4.MemW.bytes) wExpr
      if let some (c, frame, hSplit, hRec) ← buildContiguousReclaimEntails? ops lhs tgtAddr wBytesExpr then
        if let some hAddr ← proveAddrEq? addrRaw tgtAddr then
          let newPts := mkApp5 (mkConst ``IpmLogic.ptsTo) ops.propTy ops.logic tgtAddr
            (mkConst ``AtomSep.Dfrac.full) encBytes
          let nextLhs := mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic newPts frame
          let mv ← mkFreshExprMVar (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic nextLhs contWp)
          let pf := mkAppN (mkConst ``wpOps_store_bupd_entails_erased)
            #[ops.propTy, arch, envCtx, cfg, ab, onExit, wExpr, addrVar, valVar,
              rest, env, k, lhs, c, frame, tgtAddr, hSplit, hAddr, hRec, mv]
          g.assign pf
          replaceMainGoal [mv.mvarId!]
          finishStore
          return true
    return false

/-- Step an `.erased` `wpTerm` (`.ret`, `.br`, `.condBr`, concrete `.switch`, `.unreachable`),
automatically discharging a leading empty `wpOps ... []` via `wpOps_nil_erased` when present.
When `allowProj` is `true` (default for explicit `wp_erased_term` and `wp_erased_steps_l2`),
also reduces `Expr.proj` terminators such as `(L2.dceBlock ...).term`. -/
def runWpErasedTerm (allowProj : Bool := true) (normL2 : Bool := false) : TacticM Bool := do
  introLeadingLets
  let st0 ← saveState
  let some (_, _, rhs0) ← normalizeGoalToIpmEntails | return false
  let mut g ← getMainGoal
  let mut rhs := (← g.withContext <| whnfR rhs0.consumeMData).consumeMData
  let mut hadWpOpsNil := false
  if rhs.isAppOfArity ``ProofLib.V4.wpOps 10 then
    let oArgs := rhs.getAppArgs
    if (← g.withContext <| isLeakModelErased oArgs[2]!) && (← g.withContext <| isOpNil oArgs[7]!) then
      evalTactic (← `(tactic| refine ProofLib.V4.Tactics.wpOps_nil_erased ?_))
      hadWpOpsNil := true
      let some (_, _, rhs1) ← normalizeGoalToIpmEntails | do restoreState st0; return false
      g ← getMainGoal
      rhs := (← g.withContext <| whnfR rhs1.consumeMData).consumeMData
  if !rhs.isAppOfArity ``ProofLib.V4.wpTerm 10 then
    restoreState st0
    return false
  let rArgs := rhs.getAppArgs
  if !(← g.withContext <| isLeakModelErased rArgs[2]!) then
    restoreState st0
    return false
  let rawTerm0 := (← g.withContext <| whnfR rArgs[8]!.consumeMData).consumeMData
  let wasProj := rawTerm0.isProj
  let effNormL2 := normL2 || wasProj || hadWpOpsNil
  let termExpr ← g.withContext do
    if allowProj then
      whnfTermExpr rArgs[8]!
    else
      if rawTerm0.getAppFn.constName? == some ``ProofLib.V4.V4Block.term then
        pure ((← withTransparency .default <| whnf rawTerm0).consumeMData)
      else
        pure rawTerm0
  let env := rArgs[9]!
  let (ops, lhs) ← do
    let some (ops', lhs', _) ← g.withContext do
      extractIpmEntails? (← instantiateMVars (← g.getType))
      | do restoreState st0; return false
    pure (ops', lhs')
  let lhsNeedsSimp : Bool :=
    (lhs.find? fun e =>
      e.isConstOf ``ProofLib.V4.Val.encodeLE ||
      e.isConstOf ``ProofLib.V4.envGet ||
      e.isConstOf ``ProofLib.V4.envGetList).isSome
  let arch := rArgs[1]!; let envCtx := rArgs[3]!; let blkId := rArgs[4]!
  let jump := rArgs[5]!; let post := rArgs[6]!; let tailPost := rArgs[7]!
  match termExpr.getAppFn.constName? with
  | some ``ProofLib.V4.Term.ret =>
    if termExpr.getAppArgs.size == 1 then
      let valsVar := termExpr.getAppArgs[0]!
      let skipFastAlias :=
        !effNormL2 && (valsVar.find? (·.isConstOf ``ProofLib.V4.L2.Fact.resolveAlias)).isSome
      let (fastOk, postNeedsSimp) ← g.withContext do
        if skipFastAlias then return (false, false)
        if let some (vs, hVals) ← evalEnvGetListFast? env valsVar then
          let postApp := post.consumeMData.beta #[vs]
          let (finalPost, hSimp?) ←
            if effNormL2 then
              match ← simpTrivialPureEqs? ops postApp with
              | some (p', hP) => pure (p', some hP)
              | none => pure (postApp, none)
            else
              pure (postApp, none)
          let pNeeds :=
            !effNormL2 ||
            (finalPost.find? fun e =>
              e.isConstOf ``List.getD ||
              e.isConstOf ``ProofLib.V4.evalCorePureOp ||
              e.isConstOf ``ProofLib.V4.Val.as64 ||
              e.isConstOf ``ProofLib.V4.Val.asInt ||
              e.isConstOf ``ProofLib.V4.Val.asNat ||
              e.isConstOf ``ProofLib.V4.Val.asBool ||
              e.isConstOf ``ProofLib.V4.envGet ||
              e.isConstOf ``ProofLib.V4.envGetList).isSome
          let mv ← mkFreshExprMVar (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic lhs finalPost)
          let hPost ← match hSimp? with
            | some hP =>
              let eqSymm ← mkEqSymm hP
              let entailsFn := mkApp3 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic lhs
              let hTy ← mkCongrArg entailsFn eqSymm
              mkEqMP hTy mv
            | none => pure mv
          let pf := mkAppN (mkConst ``ProofLib.V4.Tactics.wpTerm_ret_erased_eq)
            #[ops.propTy, arch, envCtx, blkId, jump, post, tailPost, valsVar, env, vs, lhs, hVals, hPost]
          g.assign pf
          replaceMainGoal [mv.mvarId!]
          return (true, pNeeds)
        return (false, false)
      if fastOk then
        if postNeedsSimp then
          simpEnvInGoal effNormL2
        else if lhsNeedsSimp then
          simplifyStoreLhsInGoal
        return true
    evalTactic (← `(tactic| refine ProofLib.V4.Tactics.wpTerm_ret_erased ?_))
    simpEnvInGoal effNormL2
    return true
  | some ``ProofLib.V4.Term.br =>
    if termExpr.getAppArgs.size == 2 then
      let tgtBlk := termExpr.getAppArgs[0]!
      let brArgs := termExpr.getAppArgs[1]!
      let fastOk ← g.withContext do
        if let some (vs, hArgs) ← evalEnvGetListFast? env brArgs then
          let jumpApp := jump.consumeMData.beta #[tgtBlk, vs]
          let mv ← mkFreshExprMVar (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic lhs jumpApp)
          let pf := mkAppN (mkConst ``ProofLib.V4.Tactics.wpTerm_br_erased_eq)
            #[ops.propTy, arch, envCtx, blkId, tgtBlk, jump, post, tailPost, brArgs, env, vs, lhs, hArgs, mv]
          g.assign pf
          replaceMainGoal [mv.mvarId!]
          return true
        return false
      if fastOk then
        if !effNormL2 then
          simpEnvInGoal false
        else if lhsNeedsSimp then
          simplifyStoreLhsInGoal
        return true
    evalTactic (← `(tactic| refine ProofLib.V4.Tactics.wpTerm_br_erased ?_))
    simpEnvInGoal effNormL2
    return true
  | some ``ProofLib.V4.Term.condBr =>
    if termExpr.getAppArgs.size == 5 then
      let cVar := termExpr.getAppArgs[0]!
      let tBlk := termExpr.getAppArgs[1]!
      let tArgs := termExpr.getAppArgs[2]!
      let eBlk := termExpr.getAppArgs[3]!
      let eArgs := termExpr.getAppArgs[4]!
      let condFast? ← if effNormL2 then g.withContext <| evalCondBoolFast? env cVar else pure none
      let condVal ← match condFast? with
        | some (b, _) => pure b
        | none =>
          let condExpr := mkApp (mkConst ``ProofLib.V4.Val.asBool)
            (mkApp2 (mkConst ``ProofLib.V4.envGet) env cVar)
          g.withContext <| simpPureExpr condExpr
      if condVal.constName? == some ``Bool.true then
        let okT ← (do
          evalTactic (← `(tactic| refine ProofLib.V4.Tactics.wpTerm_condBr_true_erased
            (by simp [ProofLib.V4.envGet, ProofLib.V4.Val.asBool_bool, ProofLib.V4.Val.asBool,
              ProofLib.V4.evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.evalCmpPred]) ?_))
          simpEnvInGoal effNormL2; pure true) <|> pure false
        if okT then return true
      else if condVal.constName? == some ``Bool.false then
        let okF ← (do
          evalTactic (← `(tactic| refine ProofLib.V4.Tactics.wpTerm_condBr_false_erased
            (by simp [ProofLib.V4.envGet, ProofLib.V4.Val.asBool_bool, ProofLib.V4.Val.asBool,
              ProofLib.V4.evalCorePureOp, ProofLib.V4.evalBinOp, ProofLib.V4.evalCmpPred]) ?_))
          simpEnvInGoal effNormL2; pure true) <|> pure false
        if okF then return true
      -- Also check if `condVal = true` or `condVal = false` is directly closed from local context.
      let okHypT ← (do
        evalTactic (← `(tactic| refine ProofLib.V4.Tactics.wpTerm_condBr_true_erased
          (by simp only [ProofLib.V4.envGet, ProofLib.V4.Val.asBool,
                List.getD_cons_zero, List.getD_cons_succ, List.getElem?_cons_zero,
                List.getElem?_cons_succ, Option.getD_some]; assumption) ?_))
        simpEnvInGoal effNormL2; pure true) <|> pure false
      if okHypT then return true
      let okHypF ← (do
        evalTactic (← `(tactic| refine ProofLib.V4.Tactics.wpTerm_condBr_false_erased
          (by simp only [ProofLib.V4.envGet, ProofLib.V4.Val.asBool,
                List.getD_cons_zero, List.getD_cons_succ, List.getElem?_cons_zero,
                List.getElem?_cons_succ, Option.getD_some]; assumption) ?_))
        simpEnvInGoal effNormL2; pure true) <|> pure false
      if okHypF then return true
      -- Fast DAG-safe `.condBr` stepping when `effNormL2` is active.
      if effNormL2 then
        if let some (b, hCond) := condFast? then
          let condHasRaw := (b.find? (·.isConstOf ``ProofLib.V4.evalCorePureOp)).isSome
          if !condHasRaw then
            let fastIte ← g.withContext do
              if let (some (tVs, hT), some (eVs, hE)) :=
                  (← evalEnvGetListFast? env tArgs, ← evalEnvGetListFast? env eArgs) then
                let iteRhs ← mkAppM ``ite #[← mkEq b (mkConst ``Bool.true), mkApp2 jump tBlk tVs, mkApp2 jump eBlk eVs]
                let mv ← mkFreshExprMVar (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic lhs iteRhs)
                let pf := mkAppN (mkConst ``ProofLib.V4.Tactics.wpTerm_condBr_erased_eq)
                  #[ops.propTy, arch, envCtx, blkId, tBlk, eBlk, jump, post, tailPost,
                    cVar, tArgs, eArgs, env, tVs, eVs, b, lhs, hCond, hT, hE, mv]
                g.assign pf
                replaceMainGoal [mv.mvarId!]
                return true
              return false
            if fastIte then
              if lhsNeedsSimp then simplifyStoreLhsInGoal
              return true
    evalTactic (← `(tactic| refine ProofLib.V4.Tactics.wpTerm_condBr_erased ?_))
    simpEnvInGoal effNormL2
    return true
  | some ``ProofLib.V4.Term.switch =>
    -- Try concrete arm / default dispatch by `rfl`; leave symbolic switches untouched.
    let okArm ← (do
      evalTactic (← `(tactic| refine ProofLib.V4.Tactics.wpTerm_switch_arm_erased rfl ?_))
      simpEnvInGoal
      pure true) <|> pure false
    if okArm then return true
    let okDef ← (do
      evalTactic (← `(tactic| refine ProofLib.V4.Tactics.wpTerm_switch_default_erased rfl ?_))
      simpEnvInGoal
      pure true) <|> pure false
    if !okDef then restoreState st0
    return okDef
  | some ``ProofLib.V4.Term.unreachable =>
    let ok ← (do
      evalTactic (← `(tactic| exact ProofLib.V4.Tactics.wpTerm_unreachable_of_false (by contradiction)))
      pure true) <|> pure false
    if !ok then restoreState st0
    return ok
  | _ =>
    restoreState st0
    return false

/-- Split either a `wpTerm ... (.condBr ...)` goal (automatically discharging a leading empty
`wpOps ... []` via `wpOps_nil_erased` when present) OR an already-stepped `P ⊢ if c then A else B`
goal into two clean subgoals (introducing `h` on both branches when provided), preserving concrete
backend heads (`AtomSep.Entails`/`∗`) and never unfolding `Val.asBool` into `BitVec` internals. -/
def runWpErasedSplit (hypOpt? : Option (TSyntax `ident)) : TacticM Bool := do
  introLeadingLets
  let st0 ← saveState
  let some (ops0, lhs0, rhs0) ← normalizeGoalToIpmEntails | return false
  let mut ops := ops0
  let mut lhs := lhs0
  let mut g ← getMainGoal
  let mut rhs := (← g.withContext <| whnfR rhs0.consumeMData).consumeMData
  let mut hadWpOpsNil := false
  if rhs.isAppOfArity ``ProofLib.V4.wpOps 10 then
    let oArgs := rhs.getAppArgs
    if (← g.withContext <| isLeakModelErased oArgs[2]!) && (← g.withContext <| isOpNil oArgs[7]!) then
      evalTactic (← `(tactic| refine ProofLib.V4.Tactics.wpOps_nil_erased ?_))
      hadWpOpsNil := true
      let some (ops1, lhs1, rhs1) ← normalizeGoalToIpmEntails | do restoreState st0; return false
      ops := ops1; lhs := lhs1
      g ← getMainGoal
      rhs := (← g.withContext <| whnfR rhs1.consumeMData).consumeMData
  let (ok, needSimp, splitNormL2) ←
    if rhs.isAppOfArity ``ProofLib.V4.wpTerm 10 then
      let rArgs := rhs.getAppArgs
      if !(← g.withContext <| isLeakModelErased rArgs[2]!) then pure (false, false, false)
      else
        let rawTerm0 := (← g.withContext <| whnfR rArgs[8]!.consumeMData).consumeMData
        let effNormL2 := hadWpOpsNil || rawTerm0.isProj
        let termExpr ← g.withContext <| whnfTermExpr rArgs[8]!
        if termExpr.consumeMData.getAppFn.constName? == some ``ProofLib.V4.Term.condBr then
          let fastSplit ←
            if effNormL2 then
              g.withContext do
                if termExpr.getAppArgs.size == 5 then
                  let cVar := termExpr.getAppArgs[0]!
                  let tBlk := termExpr.getAppArgs[1]!
                  let tArgs := termExpr.getAppArgs[2]!
                  let eBlk := termExpr.getAppArgs[3]!
                  let eArgs := termExpr.getAppArgs[4]!
                  let env := rArgs[9]!
                  if let (some (b, hCond), some (tVs, hT), some (eVs, hE)) :=
                      (← evalCondBoolFast? env cVar, ← evalEnvGetListFast? env tArgs, ← evalEnvGetListFast? env eArgs) then
                    if (b.find? (·.isConstOf ``ProofLib.V4.evalCorePureOp)).isSome then
                      return false
                    let arch := rArgs[1]!; let envCtx := rArgs[3]!; let blkId := rArgs[4]!
                    let jump := rArgs[5]!; let post := rArgs[6]!; let tailPost := rArgs[7]!
                    let trueTy ← mkArrow (← mkEq b (mkConst ``Bool.true))
                      (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic lhs (mkApp2 jump tBlk tVs))
                    let falseTy ← mkArrow (← mkEq b (mkConst ``Bool.false))
                      (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic lhs (mkApp2 jump eBlk eVs))
                    let mvT ← mkFreshExprMVar trueTy
                    let mvF ← mkFreshExprMVar falseTy
                    let pf := mkAppN (mkConst ``ProofLib.V4.Tactics.wpTerm_condBr_split_erased_eq)
                      #[ops.propTy, arch, envCtx, blkId, tBlk, eBlk, jump, post, tailPost,
                        cVar, tArgs, eArgs, env, tVs, eVs, b, lhs, hCond, hT, hE, mvT, mvF]
                    g.assign pf
                    replaceMainGoal [mvT.mvarId!, mvF.mvarId!]
                    return true
                return false
            else
              pure false
          if fastSplit then
            pure (true, false, effNormL2)
          else
            evalTactic (← `(tactic| refine ProofLib.V4.Tactics.wpTerm_condBr_split_erased ?_ ?_))
            pure (true, true, effNormL2)
        else
          pure (false, false, false)
    else if rhs.isAppOfArity ``ite 5 then
      let rArgs := rhs.getAppArgs
      let condProp := rArgs[1]!.consumeMData
      let thenE := rArgs[3]!
      let elseE := rArgs[4]!
      -- Match `b = true` so `entails_ite_bool_split` gives clean `b = true` / `b = false` hypotheses.
      let usedBool ← g.withContext do
        if let some (_, b, r) := condProp.eq? then
          if r.consumeMData.isConstOf ``Bool.true then
            let bTy ← inferType b
            if bTy.consumeMData.isConstOf ``Bool then
              let trueTy ← mkArrow (← mkEq b (mkConst ``Bool.true))
                (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic lhs thenE)
              let falseTy ← mkArrow (← mkEq b (mkConst ``Bool.false))
                (mkApp4 (mkConst ``IpmLogic.Entails) ops.propTy ops.logic lhs elseE)
              let mvT ← mkFreshExprMVar trueTy
              let mvF ← mkFreshExprMVar falseTy
              let pf := mkAppN (mkConst ``entails_ite_bool_split)
                #[ops.propTy, ops.logic, b, lhs, thenE, elseE, mvT, mvF]
              if ← withTransparency .default <| isDefEq (← inferType pf) (← g.getType) then
                g.assign pf
                replaceMainGoal [mvT.mvarId!, mvF.mvarId!]
                return true
        return false
      if usedBool then
        pure (true, true, false)
      else
        evalTactic (← `(tactic| refine ProofLib.V4.Tactics.entails_ite_split ?_ ?_))
        pure (true, true, false)
    else
      pure (false, false, false)
  if !ok then
    restoreState st0
    return false
  let gs ← getGoals
  let mut newGs : List MVarId := []
  for sub in gs do
    setGoals [sub]
    if needSimp then simpEnvInGoal splitNormL2
    if let some h := hypOpt? then
      let sub' ← getMainGoal
      let (_, sub'') ← sub'.intro h.getId
      replaceMainGoal [sub'']
    denormalizeCurrentGoals
    newGs := newGs ++ (← getGoals)
  setGoals newGs
  return true

/-- Auto-frame `preExpr` out of `lhs` when `preExpr` reduces to `emp` or a `sepConj` tree of
exact conjuncts present in `lhs`. Returns `some (frame, hPre)` where `hPre : lhs ⊢ pre ∗ frame`. -/
partial def tryAutoFrameCallPre? (ops : IpmOps) (lhs preExpr : Expr) : MetaM (Option (Expr × Expr)) := do
  let preWhnf ← withTransparency .default <| whnf preExpr
  if isEmp ops preWhnf then
    let hPre := mkApp3 (mkConst ``entails_emp_sepConj_self) ops.propTy ops.logic lhs
    return some (lhs, hPre)
  if let some (a, b) := matchSepConj? ops preWhnf then
    let some (r1, h1) ← tryAutoFrameCallPre? ops lhs a | return none
    let some (frame, h2) ← tryAutoFrameCallPre? ops r1 b | return none
    let hPre := mkAppN (mkConst ``entails_sepConj_frame_step)
      #[ops.propTy, ops.logic, lhs, a, r1, b, frame, h1, h2]
    return some (frame, hPre)
  if let some (frame, hPull) ← buildSepPullExact? ops lhs preWhnf then
    let rhs := mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic preWhnf frame
    let hPre := mkApp5 (mkConst ``entails_of_eq) ops.propTy ops.logic lhs rhs hPull
    return some (frame, hPre)
  if let some (atom, frame, hPull) ← buildSepPullBy? ops lhs
      (fun a => withTransparency .default <| isDefEq a preWhnf) then
    let rhs := mkApp4 (mkConst ``IpmLogic.sepConj) ops.propTy ops.logic atom frame
    let hPre := mkApp5 (mkConst ``entails_of_eq) ops.propTy ops.logic lhs rhs hPull
    return some (frame, hPre)
  return none

/-- Step a single `.erased` `Op.call`, `Op.callInd`, `Term.tailCall`, or `Term.tailCallInd` with a
call hypothesis `hCall` and optional frame `F`. When `with F` is omitted, tries to auto-frame
`spec.pre args` against LHS (closing `?pre` automatically when `spec.pre args` is `emp` or exact
LHS conjuncts). -/
def runWpErasedCall (hCall : TSyntax `term) (frameOpt? : Option (TSyntax `term)) : TacticM Unit := do
  introLeadingLets
  let some (ops, _, rhs0) ← normalizeGoalToIpmEntails
    | throwError "wp_erased_call: goal is not an entailment"
  let g ← getMainGoal
  let rhs := (← g.withContext <| whnfR rhs0.consumeMData).consumeMData
  -- Classify call kind: 0 = Op.call, 1 = Op.callInd, 2 = Term.tailCall, 3 = Term.tailCallInd
  let callKind : Nat ←
    if rhs.isAppOfArity ``ProofLib.V4.wpOps 10 then
      let rArgs := rhs.getAppArgs
      if !(← g.withContext <| isLeakModelErased rArgs[2]!) then
        throwError "wp_erased_call: expected `LeakModel.erased`"
      let some (headOp, _) ← g.withContext <| matchOpCons? rArgs[7]!
        | throwError "wp_erased_call: `wpOps` list is empty"
      let headOp' := (← g.withContext <| whnfR headOp).consumeMData
      match headOp'.getAppFn.constName? with
      | some ``ProofLib.V4.Op.call => pure 0
      | some ``ProofLib.V4.Op.callInd => pure 1
      | other => throwError "wp_erased_call: leading op is `{other.getD .anonymous}`, expected `Op.call` or `Op.callInd`"
    else if rhs.isAppOfArity ``ProofLib.V4.wpTerm 10 then
      let rArgs := rhs.getAppArgs
      if !(← g.withContext <| isLeakModelErased rArgs[2]!) then
        throwError "wp_erased_call: expected `LeakModel.erased`"
      let termExpr ← g.withContext <| whnfTermExpr rArgs[8]!
      match termExpr.getAppFn.constName? with
      | some ``ProofLib.V4.Term.tailCall => pure 2
      | some ``ProofLib.V4.Term.tailCallInd => pure 3
      | other => throwError "wp_erased_call: `wpTerm` terminator is `{other.getD .anonymous}`, expected `Term.tailCall` or `Term.tailCallInd`"
    else
      throwError "wp_erased_call: RHS head is `{rhs.getAppFn.constName?.getD .anonymous}`, expected `wpOps` or `wpTerm`"
  match frameOpt?, callKind with
  | some f, 0 =>
    evalTactic (← `(tactic| refine ProofLib.V4.Tactics.wpOps_call_erased_rule _ _ _ _ _ (F := $f) $hCall ?pre ?cont))
  | some f, 1 =>
    evalTactic (← `(tactic| refine ProofLib.V4.Tactics.wpOps_callInd_erased_rule _ _ _ _ _ (F := $f) $hCall ?pre ?cont))
  | some f, 2 =>
    evalTactic (← `(tactic| refine ProofLib.V4.Tactics.wpTerm_tailCall_erased (F := $f) $hCall ?pre ?cont))
  | some f, _ =>
    evalTactic (← `(tactic| refine ProofLib.V4.Tactics.wpTerm_tailCallInd_erased (F := $f) rfl $hCall ?pre ?cont))
  | none, kind =>
    match kind with
    | 0 => evalTactic (← `(tactic| refine ProofLib.V4.Tactics.wpOps_call_erased_rule _ _ _ _ _ (F := ?frame) $hCall ?pre ?cont))
    | 1 => evalTactic (← `(tactic| refine ProofLib.V4.Tactics.wpOps_callInd_erased_rule _ _ _ _ _ (F := ?frame) $hCall ?pre ?cont))
    | 2 => evalTactic (← `(tactic| refine ProofLib.V4.Tactics.wpTerm_tailCall_erased (F := ?frame) $hCall ?pre ?cont))
    | _ => evalTactic (← `(tactic| refine ProofLib.V4.Tactics.wpTerm_tailCallInd_erased (F := ?frame) rfl $hCall ?pre ?cont))
    -- Attempt automatic framing when `with F` was omitted.
    let gs0 ← getGoals
    let mut preOpt? : Option MVarId := none
    for m in gs0 do
      let tag := (← m.getTag).eraseMacroScopes
      if tag == `pre then
        preOpt? := some m
      else if preOpt?.isNone then
        let mTy ← m.withContext <| instantiateMVars (← m.getType)
        if (← m.withContext <| extractIpmEntails? mTy).isSome then
          preOpt? := some m
    if let some preG := preOpt? then
      let _ ← preG.withContext do
        let preTy ← instantiateMVars (← preG.getType)
        match ← extractIpmEntails? preTy with
        | some (_, preLhs, preRhs) =>
          match matchSepConj? ops preRhs with
          | some (specPreApp, frameExpr) =>
            match ← tryAutoFrameCallPre? ops preLhs specPreApp with
            | some (frame, hPre) =>
              let st ← saveState
              if frameExpr.isMVar then
                frameExpr.mvarId!.assign frame
              let preTy' ← instantiateMVars preTy
              let hPreTy ← inferType hPre
              if ← withTransparency .default <| isDefEq hPreTy preTy' then
                preG.assign hPre
                return true
              else
                restoreState st
                return false
            | none => return false
          | none => return false
        | none => return false
    let remaining ← gs0.filterM fun m => return !(← m.isAssigned)
    setGoals remaining
  -- Normalize argument lookup lists and restore concrete backend heads in remaining subgoals.
  let gs ← getGoals
  let mut newGs : List MVarId := []
  for sub in gs do
    setGoals [sub]
    simpEnvInGoal
    denormalizeCurrentGoals
    newGs := newGs ++ (← getGoals)
  setGoals newGs

/-- Inspect the current goal and return a concise, actionable diagnostic explaining why an
`.erased` WP step did not fire (e.g., `.traced` leak model, `Op.call`, `Op.isaRaw`, unmatched
load/store address, or `if ... then ... else ...`). -/
def diagnoseErasedGoalHead : TacticM MessageData := do
  let g ← getMainGoal
  g.withContext do
    let gType := (← instantiateMVars (← g.getType)).consumeMData
    let some (ops, lhs, rhs0) ← extractIpmEntails? gType
      | return m!"goal is not an `Entails` (got `{gType.getAppFn}`)"
    let rhs := (← whnfR rhs0.consumeMData).consumeMData
    match rhs.getAppFn.constName? with
    | some ``ProofLib.V4.wpFnTerm
    | some ``ProofLib.V4.wpBlockTerm
    | some ``ProofLib.V4.wpBlockFuel =>
      let rArgs := rhs.getAppArgs
      if rArgs.size ≥ 3 && !(← isLeakModelErased rArgs[2]!) then
        return m!"leak model is `{rArgs[2]!}`, not `LeakModel.erased`"
      return m!"block lookup `fn.blocks[blkId]?` did not reduce to `some blk` (pass `wp_erased_enter with hBlk` or mark `fn` `@[expose]`)"
    | some ``ProofLib.V4.wpOps =>
      let rArgs := rhs.getAppArgs
      if rArgs.size != 10 then return m!"unexpected `wpOps` arity ({rArgs.size})"
      if !(← isLeakModelErased rArgs[2]!) then
        return m!"leak model is `{rArgs[2]!}`, not `LeakModel.erased`"
      let some (headOp, _) ← matchOpCons? rArgs[7]!
        | return m!"`wpOps` op list did not reduce to `[]` or `op :: rest`"
      let headOp' := (← whnfR headOp).consumeMData
      let env := rArgs[8]!
      match headOp'.getAppFn.constName?, headOp'.getAppArgs with
      | some ``ProofLib.V4.Op.call, #[sym, _, _] =>
        return m!"leading op is `Op.call {sym}` — step with `wp_erased_call hCallee`"
      | some ``ProofLib.V4.Op.callInd, _ =>
        return m!"leading op is `Op.callInd` — step with `wp_erased_call hCallee`"
      | some ``ProofLib.V4.Op.isaRaw, #[rawId, _] =>
        return m!"leading op is `Op.isaRaw {rawId}` — step with `wp_arm64_isaRaw` or `wpOps_cons_isaRaw_erased`"
      | some ``ProofLib.V4.Op.load, #[w, addrVar]
      | some ``ProofLib.V4.Op.loadAtm, #[w, _, addrVar] =>
        let addrRaw := mkApp (mkConst ``ProofLib.V4.Val.as64) (mkApp2 (mkConst ``ProofLib.V4.envGet) env addrVar)
        let tgtAddr ← simpPureExpr addrRaw
        let mut lhsAddrs : List MessageData := []
        for atom in flattenSepConj ops lhs do
          if let some (a, _, _, _) ← matchPtsTo? ops atom then
            lhsAddrs := lhsAddrs ++ [m!"{a}"]
        return m!"leading `Op.load {w}` at `{tgtAddr}` did not match LHS `ptsTo` addresses [{MessageData.joinSep lhsAddrs ", "}]"
      | some ``ProofLib.V4.Op.store, #[w, addrVar, _]
      | some ``ProofLib.V4.Op.storeAtm, #[w, _, addrVar, _] =>
        let addrRaw := mkApp (mkConst ``ProofLib.V4.Val.as64) (mkApp2 (mkConst ``ProofLib.V4.envGet) env addrVar)
        let tgtAddr ← simpPureExpr addrRaw
        let mut lhsAddrs : List MessageData := []
        for atom in flattenSepConj ops lhs do
          if let some (a, _, _, _) ← matchPtsTo? ops atom then
            lhsAddrs := lhsAddrs ++ [m!"ptsTo({a})"]
          else if let some (a, n) := matchPtsToUninit? ops atom then
            lhsAddrs := lhsAddrs ++ [m!"uninit({a},{n})"]
        return m!"leading `Op.store {w}` at `{tgtAddr}` did not match LHS writable chunks [{MessageData.joinSep lhsAddrs ", "}]"
      | some nm, _ =>
        return m!"leading op is `{nm}`"
      | none, _ =>
        return m!"leading op `{headOp'}` is not a recognized `Op` constructor"
    | some ``ProofLib.V4.wpTerm =>
      let rArgs := rhs.getAppArgs
      if rArgs.size == 10 && !(← isLeakModelErased rArgs[2]!) then
        return m!"leak model is `{rArgs[2]!}`, not `LeakModel.erased`"
      if rArgs.size == 10 then
        let termExpr ← whnfTermExpr rArgs[8]!
        return m!"`wpTerm` terminator is `{termExpr.getAppFn}`"
      return m!"unexpected `wpTerm` shape"
    | some ``ite =>
      return m!"RHS is already `if ... then ... else ...` — split branches with `wp_erased_split`"
    | some nm =>
      return m!"RHS head is `{nm}` (expected `wpFnTerm` / `wpBlockTerm` / `wpOps` / `wpTerm`)"
    | none =>
      return m!"RHS `{rhs}` is not a V4 WP expression"

/-- Execute one `O(1)` head-dispatched `.erased` WP step (`allowEnterBlock` controls whether a
`wpFnTerm`/`wpBlockTerm`/`wpBlockFuel` head may be entered; `useL2` enables linear `L2.raiseFn`
block reduction and `Expr.proj` terminator stepping). -/
def runWpErasedStep (allowEnterBlock : Bool) (useL2 : Bool := false) : TacticM Bool := do
  introLeadingLets
  let some (_, _, rhs0) ← normalizeGoalToIpmEntails | return false
  let g ← getMainGoal
  let rhs := (← g.withContext <| whnfR rhs0.consumeMData).consumeMData
  match rhs.getAppFn.constName? with
  | some ``ProofLib.V4.wpFnTerm
  | some ``ProofLib.V4.wpBlockTerm
  | some ``ProofLib.V4.wpBlockFuel =>
    if allowEnterBlock then
      runWpErasedEnter none useL2
    else
      return false
  | some ``ProofLib.V4.wpOps =>
    let rArgs := rhs.getAppArgs
    if rArgs.size != 10 then return false
    if !(← g.withContext <| isLeakModelErased rArgs[2]!) then return false
    let opsExpr := rArgs[7]!
    if ← g.withContext <| isOpNil opsExpr then
      evalTactic (← `(tactic| refine ProofLib.V4.Tactics.wpOps_nil_erased ?_))
      return true
    let some (headOp, _) ← g.withContext <| matchOpCons? opsExpr | return false
    let headOp' := (← g.withContext <| whnfR headOp).consumeMData
    match headOp'.getAppFn.constName? with
    | some ``ProofLib.V4.Op.pure =>
      runWpErasedPure false useL2 useL2
    | some ``ProofLib.V4.Op.assert =>
      let ok ← (do
        evalTactic (← `(tactic|
          refine ProofLib.V4.Tactics.wpOps_assert_erased
            (by first | assumption | rfl | (simp [ProofLib.V4.envGet, ProofLib.V4.Val.asBool_bool, ProofLib.V4.Val.asBool]; try decide)) ?_))
        pure true) <|> pure false
      return ok
    | some ``ProofLib.V4.Op.undef =>
      evalTactic (← `(tactic| refine ProofLib.V4.Tactics.wpOps_undef_erased fun _ _ => ?_))
      return true
    | some ``ProofLib.V4.Op.load
    | some ``ProofLib.V4.Op.loadAtm =>
      runWpErasedLoad useL2
    | some ``ProofLib.V4.Op.store
    | some ``ProofLib.V4.Op.storeAtm =>
      runWpErasedStore useL2
    | _ => return false
  | some ``ProofLib.V4.wpTerm =>
    runWpErasedTerm useL2 useL2
  | _ => return false

/-- Tactic syntax declarations for the `.erased` WP stepping suite. -/
syntax (name := wpErasedEnterStx) "wp_erased_enter" : tactic
syntax (name := wpErasedEnterL2Stx) "wp_erased_enter_l2" : tactic
syntax (name := wpErasedEnterWithStx) "wp_erased_enter" "with" term : tactic
syntax (name := wpErasedPureStx) "wp_erased_pure" : tactic
syntax (name := wpErasedPure1Stx) "wp_erased_pure1" : tactic
syntax (name := wpErasedLoadStx) "wp_erased_load" : tactic
syntax (name := wpErasedStoreStx) "wp_erased_store" : tactic
syntax (name := wpErasedTermStx) "wp_erased_term" : tactic
syntax (name := wpErasedSplitStx) "wp_erased_split" (ppSpace ident)? : tactic
syntax (name := wpErasedCallStx) "wp_erased_call" term : tactic
syntax (name := wpErasedCallWithStx) "wp_erased_call" term "with" term : tactic
syntax (name := wpErasedStepStx) "wp_erased_step" : tactic
syntax (name := wpErasedStepsStx) "wp_erased_steps" : tactic
syntax (name := wpErasedStepsNumStx) "wp_erased_steps" num : tactic
syntax (name := wpErasedStepsL2Stx) "wp_erased_steps_l2" : tactic
syntax (name := wpErasedStepsBlockStx) "wp_erased_steps_block" : tactic
syntax (name := v4ReduceL2BlockStx) "v4_reduce_l2_block" : tactic

@[tactic wpErasedEnterStx]
public def evalWpErasedEnter : Tactic := fun _ => do
  if !(← runWpErasedEnter none false) then
    let diag ← diagnoseErasedGoalHead
    throwError "wp_erased_enter: {diag}"
  denormalizeCurrentGoals

@[tactic wpErasedEnterL2Stx]
public def evalWpErasedEnterL2 : Tactic := fun _ => do
  if !(← runWpErasedEnter none true) then
    let diag ← diagnoseErasedGoalHead
    throwError "wp_erased_enter_l2: {diag}"
  denormalizeCurrentGoals

@[tactic wpErasedEnterWithStx]
public def evalWpErasedEnterWith : Tactic := fun stx => do
  if !(← runWpErasedEnter (some stx[2])) then
    let diag ← diagnoseErasedGoalHead
    throwError "wp_erased_enter with: {diag}"
  denormalizeCurrentGoals

@[tactic wpErasedPureStx]
public def evalWpErasedPure : Tactic := fun _ => do
  if !(← runWpErasedPure false) then
    let diag ← diagnoseErasedGoalHead
    throwError "wp_erased_pure: leading op is not `Op.pure` ({diag})"
  denormalizeCurrentGoals

@[tactic wpErasedPure1Stx]
public def evalWpErasedPure1 : Tactic := fun _ => do
  if !(← runWpErasedPure true) then
    let diag ← diagnoseErasedGoalHead
    throwError "wp_erased_pure1: leading op is not `Op.pure` ({diag})"
  denormalizeCurrentGoals

@[tactic wpErasedLoadStx]
public def evalWpErasedLoad : Tactic := fun _ => do
  if !(← runWpErasedLoad) then
    let diag ← diagnoseErasedGoalHead
    throwError "wp_erased_load: {diag}"
  denormalizeCurrentGoals

@[tactic wpErasedStoreStx]
public def evalWpErasedStore : Tactic := fun _ => do
  if !(← runWpErasedStore) then
    let diag ← diagnoseErasedGoalHead
    throwError "wp_erased_store: {diag}"
  denormalizeCurrentGoals

@[tactic wpErasedTermStx]
public def evalWpErasedTerm : Tactic := fun _ => do
  if !(← runWpErasedTerm) then
    let diag ← diagnoseErasedGoalHead
    throwError "wp_erased_term: {diag}"
  denormalizeCurrentGoals

@[tactic wpErasedSplitStx]
public def evalWpErasedSplit : Tactic := fun stx => do
  let hypOpt? : Option (TSyntax `ident) :=
    if stx[1].isNone then none else some ⟨stx[1][0]⟩
  if !(← runWpErasedSplit hypOpt?) then
    let diag ← diagnoseErasedGoalHead
    throwError "wp_erased_split: expected `wpTerm ... (.condBr ...)` or `P ⊢ if ... then ... else ...` ({diag})"

@[tactic wpErasedCallStx]
public def evalWpErasedCall : Tactic := fun stx =>
  runWpErasedCall ⟨stx[1]⟩ none

@[tactic wpErasedCallWithStx]
public def evalWpErasedCallWith : Tactic := fun stx =>
  runWpErasedCall ⟨stx[1]⟩ (some ⟨stx[3]⟩)

@[tactic wpErasedStepStx]
public def evalWpErasedStep : Tactic := fun _ => do
  if !(← runWpErasedStep true) then
    let diag ← diagnoseErasedGoalHead
    throwError "wp_erased_step: no `.erased` WP step applies ({diag})"
  denormalizeCurrentGoals

/-- Run straight-line `.erased` WP steps across at most one block entry (`allowEnterBlock` is `true`
only on step 0, so cyclic `wpBlockTerm` CFGs never loop). -/
def runWpErasedSteps (maxSteps : Nat) (useL2 : Bool := false) : TacticM Unit := do
  let mut madeProgress := false
  for i in [:maxSteps] do
    let gs ← getGoals
    if gs.isEmpty then break
    let ok ← runWpErasedStep (i == 0) useL2
    if ok then
      madeProgress := true
    else
      break
  if !madeProgress then
    let diag ← diagnoseErasedGoalHead
    throwError "wp_erased_steps: no `.erased` WP step applies ({diag})"
  denormalizeCurrentGoals

@[tactic wpErasedStepsStx]
public def evalWpErasedSteps : Tactic := fun _ =>
  runWpErasedSteps 64 false

@[tactic wpErasedStepsNumStx]
public def evalWpErasedStepsNum : Tactic := fun stx => do
  let n := stx[1].toNat
  runWpErasedSteps n false

@[tactic wpErasedStepsL2Stx]
public def evalWpErasedStepsL2 : Tactic := fun _ =>
  runWpErasedSteps 64 true

/-- Enter the current block once (if at `wpFnTerm` / `wpBlockTerm` / `wpBlockFuel`, using linear
L2 reduction when needed), step all `wpOps` and `wpOps_nil_erased`, and stop cleanly at `wpTerm`
without stepping the terminator or re-entering successor blocks. -/
def runWpErasedStepsBlock (maxSteps : Nat) : TacticM Unit := do
  let mut madeProgress := false
  for i in [:maxSteps] do
    let gs ← getGoals
    if gs.isEmpty then break
    introLeadingLets
    let some (_, _, rhs0) ← normalizeGoalToIpmEntails | break
    let g ← getMainGoal
    let rhs := (← g.withContext <| whnfR rhs0.consumeMData).consumeMData
    match rhs.getAppFn.constName? with
    | some ``ProofLib.V4.wpFnTerm
    | some ``ProofLib.V4.wpBlockTerm
    | some ``ProofLib.V4.wpBlockFuel =>
      if i == 0 then
        if ← runWpErasedEnter none true then
          madeProgress := true
        else
          break
      else
        break
    | some ``ProofLib.V4.wpOps =>
      if ← runWpErasedStep false true then
        madeProgress := true
      else
        break
    | _ => break
  if !madeProgress then
    let diag ← diagnoseErasedGoalHead
    throwError "wp_erased_steps_block: no `.erased` block-body WP step applies ({diag})"
  denormalizeCurrentGoals

@[tactic wpErasedStepsBlockStx]
public def evalWpErasedStepsBlock : Tactic := fun _ =>
  runWpErasedStepsBlock 128

@[tactic v4ReduceL2BlockStx]
public def evalV4ReduceL2Block : Tactic := fun _ => do
  if !(← runV4ReduceL2Block) then
    throwError "v4_reduce_l2_block: expected `(L2.raiseFn ...).blocks[blkId]? = some blk`, `L2.raiseBlock ... = blk`, or `L2.runL2PassBlock ... = blk`"

end

end ProofLib.V4.Tactics
