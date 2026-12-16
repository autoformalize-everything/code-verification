/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.Core.IR
public import ProofLib.Core.V4.WP.Refinement
public import ProofLib.Core.V4.Shallow.Origins
public import ProofLib.Arm64.V4.Arm64Abi
public import ProofLib.Arm64.V4.Arm64AtomBridge
public import Equivalence.Spec.Basic
public import Equivalence.Proofs.FnEquivAdequacy

import ProofLib.Core.V4.WP.Algebra

/-!
# `Equivalence.Proofs.V4RelBridge`: Lockstep & k:1 V4 SSA IR Relational Coupling

Mode 3 of the hybrid relational equivalence framework (`Role::Proof`, 0 TCB):
1. Inductive operational semantics `V4BigStep` over `ProofLib.V4.Shallow.MemState` with
   `V4CalleeEval`, `V4RawEval`, `WellSized` preservation, and `k`-iteration / loop helpers.
2. One-time ISA-agnostic soundness (`wpBlockTerm_of_v4BlockBigStep`, `wpFnTerm_of_v4BigStep`,
   and arbitrary-frame variants `*_frame`) in `.erased` mode.
3. Composable lockstep and `k:1` relational V4 IR coupling (`RelV4BlockSim`, `RelV4Sim`,
   `RelV4SimUniform`, `relV4BlockSim_seq`, `relV4BlockSim_wf_loop`, `relV4BlockSim_loop`).
4. AArch64 bridges into `AbiCallOk`, `FnSpecAt`, and `Equivalence.FnEquiv`.
-/

set_option autoImplicit false

namespace Equivalence.Proofs

open ProofLib.V4 ProofLib.V4.Shallow ProofLib.Arm64.V4 AtomSep AtomSep.IPM AtomSep.ABI.V2

/-! ## 1. Deterministic V4 Operational Semantics (`V4BigStep`) -/

/-- Deterministic callee evaluator for `Op.call`, justified by `V4CallSpec`s in `A.hasCall`. -/
public structure V4CalleeEval {Prop_ : Type} (A : V4Arch Prop_) (envCtx : A.EnvCtx) where
  step : SymId → CallConvId → List Val → MemState → List Val → MemState → Prop
  wellSized : ∀ {sym cc args mem rets mem'},
    mem.WellSized → step sym cc args mem rets mem' → mem'.WellSized
  sound : ∀ {sym cc args mem rets mem'}, step sym cc args mem rets mem' →
    ∃ (spec : V4CallSpec Prop_) (R : Prop_), A.hasCall envCtx sym cc spec ∧
      A.logic.Entails (interp (L := A.logic) mem) (A.logic.sepConj (spec.pre args) R) ∧
      ∀ retVals : List Val, A.logic.Entails (A.logic.sepConj (spec.post args retVals) R)
        (A.logic.sepConj (A.logic.pure (retVals = rets)) (interp (L := A.logic) mem'))

/-- Empty callee evaluator for leaf functions with no `Op.call`. -/
@[expose] public def V4CalleeEval.empty {Prop_ : Type} (A : V4Arch Prop_) (envCtx : A.EnvCtx) :
    V4CalleeEval A envCtx where
  step _ _ _ _ _ _ := False
  wellSized _ h := False.elim h
  sound h := False.elim h

/-- Deterministic pure-island evaluator for `Op.isaRaw`, proving `A.rawRel` uniquely pins `outs`. -/
public structure V4RawEval {Prop_ : Type} (A : V4Arch Prop_) (cfg : A.CallCfg) where
  eval : RawId → List Val → List Val → Prop
  sound : ∀ {id args expectedOuts}, eval id args expectedOuts →
    ∃ (eff : RawEffect) (timing : RawTiming) (retTys : List Ty),
      A.rawTable id = some (eff, timing, retTys) ∧
      ∀ outs : List Val, A.rawRel cfg id args outs ∧ outs.length = retTys.length → outs = expectedOuts

/-- Empty pure-island evaluator for functions with no `Op.isaRaw`. -/
@[expose] public def V4RawEval.empty {Prop_ : Type} (A : V4Arch Prop_) (cfg : A.CallCfg) :
    V4RawEval A cfg where
  eval _ _ _ := False
  sound h := False.elim h

/-- Inductive single-operation big-step semantics for V4 IR in `.erased` mode over `MemState`. -/
public inductive V4OpBigStep {Prop_ : Type} (A : V4Arch Prop_) (envCtx : A.EnvCtx)
    (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (callees : V4CalleeEval A envCtx) (raws : V4RawEval A cfg) :
    Op → List Val → MemState → List Val → MemState → Prop where
  | pure {pop args env mem} :
      V4OpBigStep A envCtx cfg ab callees raws (.pure pop args) env mem
        (evalCorePureOp (A.symAddr envCtx) ab (A.tlsBase cfg) pop (envGetList env args) :: env) mem
  | assert {cond env mem} (hCond : (envGet env cond).asBool = true) :
      V4OpBigStep A envCtx cfg ab callees raws (.assert cond) env mem env mem
  | load {w addr env mem s}
      (hres : Resolves mem.origins (envGet env addr).as64 w.bytes s) (hws : mem.WellSized) :
      V4OpBigStep A envCtx cfg ab callees raws (.load w addr) env mem (mem.loadVal w s :: env) mem
  | store {w addr val env mem s} (hw : Writable mem.origins s)
      (hres : Resolves mem.origins (envGet env addr).as64 w.bytes s) (hws : mem.WellSized) :
      V4OpBigStep A envCtx cfg ab callees raws (.store w addr val) env mem
        env (mem.storeVal w s (envGet env val))
  | loadAtm {w ord addr env mem s}
      (hres : Resolves mem.origins (envGet env addr).as64 w.bytes s) (hws : mem.WellSized) :
      V4OpBigStep A envCtx cfg ab callees raws (.loadAtm w ord addr) env mem
        (mem.loadVal w s :: env) mem
  | storeAtm {w ord addr val env mem s} (hw : Writable mem.origins s)
      (hres : Resolves mem.origins (envGet env addr).as64 w.bytes s) (hws : mem.WellSized) :
      V4OpBigStep A envCtx cfg ab callees raws (.storeAtm w ord addr val) env mem
        env (mem.storeVal w s (envGet env val))
  | isaRaw {id args env mem outs} (hEval : raws.eval id (envGetList env args) outs) :
      V4OpBigStep A envCtx cfg ab callees raws (.isaRaw id args) env mem (outs.reverse ++ env) mem
  | call {sym cc args env mem mem' rets}
      (hCall : callees.step sym cc (envGetList env args) mem rets mem') :
      V4OpBigStep A envCtx cfg ab callees raws (.call sym cc args) env mem (rets.reverse ++ env) mem'

/-- Sequential big-step execution of a list of V4 IR operations. -/
public inductive V4OpsBigStep {Prop_ : Type} (A : V4Arch Prop_) (envCtx : A.EnvCtx)
    (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (callees : V4CalleeEval A envCtx) (raws : V4RawEval A cfg) :
    List Op → List Val → MemState → List Val → MemState → Prop where
  | nil {env mem} : V4OpsBigStep A envCtx cfg ab callees raws [] env mem env mem
  | cons {op rest env env1 env2 mem mem1 mem2}
      (hOp : V4OpBigStep A envCtx cfg ab callees raws op env mem env1 mem1)
      (hRest : V4OpsBigStep A envCtx cfg ab callees raws rest env1 mem1 env2 mem2) :
      V4OpsBigStep A envCtx cfg ab callees raws (op :: rest) env mem env2 mem2

/-- Outcome of evaluating a basic-block terminator. -/
public inductive V4TermOutcome where
  | jump (blkId : BlockId) (args : List Val)
  | ret (rets : List Val)
  deriving DecidableEq, Repr

/-- Deterministic big-step evaluation of a V4 terminator. -/
public inductive V4TermStep : Term → List Val → V4TermOutcome → Prop where
  | br {tgt args env} : V4TermStep (.br tgt args) env (.jump tgt (envGetList env args))
  | condBr_true {cond tBlk eBlk tArgs eArgs env} (hTrue : (envGet env cond).asBool = true) :
      V4TermStep (.condBr cond tBlk tArgs eBlk eArgs) env (.jump tBlk (envGetList env tArgs))
  | condBr_false {cond tBlk eBlk tArgs eArgs env} (hFalse : (envGet env cond).asBool = false) :
      V4TermStep (.condBr cond tBlk tArgs eBlk eArgs) env (.jump eBlk (envGetList env eArgs))
  | switch_arm {scrut arms defTgt env tgt armArgs}
      (hArm : arms[(envGet env scrut).asNat]? = some (tgt, armArgs)) :
      V4TermStep (.switch scrut arms defTgt) env (.jump tgt (envGetList env armArgs))
  | switch_default {scrut arms defBlk defArgs env}
      (hNone : arms[(envGet env scrut).asNat]? = none) :
      V4TermStep (.switch scrut arms (some (defBlk, defArgs))) env
        (.jump defBlk (envGetList env defArgs))
  | ret {vals env} : V4TermStep (.ret vals) env (.ret (envGetList env vals))

/-- Single basic-block transition of `fn` from `(blkId, args, mem)`. -/
@[expose] public def V4BlockStep {Prop_ : Type} (A : V4Arch Prop_) (envCtx : A.EnvCtx)
    (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (callees : V4CalleeEval A envCtx) (raws : V4RawEval A cfg)
    (fn : V4Fn) (blkId : BlockId) (args : List Val) (mem : MemState)
    (out : V4TermOutcome) (mem' : MemState) : Prop :=
  ∃ blk env', fn.blocks[blkId]? = some blk ∧
    V4OpsBigStep A envCtx cfg ab callees raws blk.ops args.reverse mem env' mem' ∧
    V4TermStep blk.term env' out

/-- Zero or more basic-block transitions of `fn` from `(blkId, args, mem)` to `(blkId', args', mem')`. -/
public inductive V4BlockReach {Prop_ : Type} (A : V4Arch Prop_) (envCtx : A.EnvCtx)
    (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (callees : V4CalleeEval A envCtx) (raws : V4RawEval A cfg) (fn : V4Fn) :
    BlockId → List Val → MemState → BlockId → List Val → MemState → Prop where
  | refl (blkId args mem) : V4BlockReach A envCtx cfg ab callees raws fn blkId args mem blkId args mem
  | step {b1 b2 b3 a1 a2 a3 m1 m2 m3}
      (hStep : V4BlockStep A envCtx cfg ab callees raws fn b1 a1 m1 (.jump b2 a2) m2)
      (hRest : V4BlockReach A envCtx cfg ab callees raws fn b2 a2 m2 b3 a3 m3) :
      V4BlockReach A envCtx cfg ab callees raws fn b1 a1 m1 b3 a3 m3

/-- Terminating block-level big-step execution of `fn` from `(blkId, args, mem)` to `Term.ret`. -/
public inductive V4BlockBigStep {Prop_ : Type} (A : V4Arch Prop_) (envCtx : A.EnvCtx)
    (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (callees : V4CalleeEval A envCtx) (raws : V4RawEval A cfg) (fn : V4Fn) :
    BlockId → List Val → MemState → List Val → MemState → Prop where
  | ret {blkId args rets mem mem'}
      (hStep : V4BlockStep A envCtx cfg ab callees raws fn blkId args mem (.ret rets) mem') :
      V4BlockBigStep A envCtx cfg ab callees raws fn blkId args mem rets mem'
  | jump {blkId nextBlk args nextArgs rets mem memMid mem'}
      (hStep : V4BlockStep A envCtx cfg ab callees raws fn blkId args mem (.jump nextBlk nextArgs) memMid)
      (hRest : V4BlockBigStep A envCtx cfg ab callees raws fn nextBlk nextArgs memMid rets mem') :
      V4BlockBigStep A envCtx cfg ab callees raws fn blkId args mem rets mem'

/-- Whole-function terminating big-step execution of `fn` starting at `fn.entry`. -/
@[expose] public def V4BigStep {Prop_ : Type} (A : V4Arch Prop_) (envCtx : A.EnvCtx)
    (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (callees : V4CalleeEval A envCtx) (raws : V4RawEval A cfg)
    (fn : V4Fn) (args : List Val) (mem : MemState) (rets : List Val) (mem' : MemState) : Prop :=
  V4BlockBigStep A envCtx cfg ab callees raws fn fn.entry args mem rets mem'

section BigStepProps

variable {Prop_ : Type} {A : V4Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
  {ab : AllocaId → BitVec 64} {callees : V4CalleeEval A envCtx} {raws : V4RawEval A cfg}

private theorem resolves_bound {os : Origins} {addr : BitVec 64} {n : Nat} {s : Slice}
    (hres : Resolves os addr n s) : ∀ o, os[s.origin]? = some (some o) → s.off + s.len ≤ o.ext.len := by
  rcases hres with ⟨_, o', ho', _, hle, _⟩; intro o ho; rw [ho] at ho'; cases ho'; exact hle

public theorem V4OpBigStep.wellSized {op env env' mem mem'} (hws : mem.WellSized)
    (h : V4OpBigStep A envCtx cfg ab callees raws op env mem env' mem') : mem'.WellSized := by
  cases h with
  | store _ hres _ | storeAtm _ hres _ => exact wellSized_storeVal hws hres.1.symm (resolves_bound hres)
  | call hCall => exact callees.wellSized hws hCall
  | _ => exact hws

public theorem V4OpsBigStep.wellSized {ops env env' mem mem'} (hws : mem.WellSized)
    (h : V4OpsBigStep A envCtx cfg ab callees raws ops env mem env' mem') : mem'.WellSized := by
  induction h with | nil => exact hws | cons hOp _ ih => exact ih (hOp.wellSized hws)

public theorem V4BlockStep.wellSized {fn blkId args mem mem' out} (hws : mem.WellSized)
    (h : V4BlockStep A envCtx cfg ab callees raws fn blkId args mem out mem') : mem'.WellSized := by
  rcases h with ⟨_, _, _, hOps, _⟩; exact hOps.wellSized hws

public theorem V4BlockReach.single {fn b1 b2 a1 a2 m1 m2}
    (h : V4BlockStep A envCtx cfg ab callees raws fn b1 a1 m1 (.jump b2 a2) m2) :
    V4BlockReach A envCtx cfg ab callees raws fn b1 a1 m1 b2 a2 m2 := .step h (.refl b2 a2 m2)

public theorem V4BlockReach.trans {fn b1 b2 b3 a1 a2 a3 m1 m2 m3}
    (h12 : V4BlockReach A envCtx cfg ab callees raws fn b1 a1 m1 b2 a2 m2)
    (h23 : V4BlockReach A envCtx cfg ab callees raws fn b2 a2 m2 b3 a3 m3) :
    V4BlockReach A envCtx cfg ab callees raws fn b1 a1 m1 b3 a3 m3 := by
  induction h12 with | refl => exact h23 | step hS _ ih => exact .step hS (ih h23)

public theorem V4BlockReach.then_bigStep {fn b1 b2 a1 a2 rets m1 m2 m3}
    (h12 : V4BlockReach A envCtx cfg ab callees raws fn b1 a1 m1 b2 a2 m2)
    (h23 : V4BlockBigStep A envCtx cfg ab callees raws fn b2 a2 m2 rets m3) :
    V4BlockBigStep A envCtx cfg ab callees raws fn b1 a1 m1 rets m3 := by
  induction h12 with | refl => exact h23 | step hS _ ih => exact .jump hS (ih h23)

public theorem V4BlockReach.wellSized {fn b1 b2 a1 a2 m1 m2} (hws : m1.WellSized)
    (h : V4BlockReach A envCtx cfg ab callees raws fn b1 a1 m1 b2 a2 m2) : m2.WellSized := by
  induction h with | refl => exact hws | step hS _ ih => exact ih (hS.wellSized hws)

public theorem V4BlockBigStep.wellSized {fn blkId args rets mem mem'} (hws : mem.WellSized)
    (h : V4BlockBigStep A envCtx cfg ab callees raws fn blkId args mem rets mem') : mem'.WellSized := by
  induction h with | ret hS => exact hS.wellSized hws | jump hS _ ih => exact ih (hS.wellSized hws)

/-- Exact `k`-iteration helper for `V4BlockReach`: lifts a 1-iteration scalar loop step at `blkId`
    to `k` consecutive iterations for `k:1` relational coupling. -/
public theorem v4BlockReach_iter {fn : V4Fn} {blkId : BlockId}
    (P : Nat → List Val → MemState → Prop)
    (hStep : ∀ n args mem, P (n + 1) args mem →
      ∃ args' mem', V4BlockReach A envCtx cfg ab callees raws fn blkId args mem blkId args' mem' ∧
        P n args' mem') :
    ∀ k args mem, P k args mem →
      ∃ args' mem', V4BlockReach A envCtx cfg ab callees raws fn blkId args mem blkId args' mem' ∧
        P 0 args' mem' := by
  intro k; induction k with
  | zero => intro args mem hP; exact ⟨args, mem, .refl blkId args mem, hP⟩
  | succ n ih =>
      intro args mem hP
      obtain ⟨args1, mem1, hR1, hP1⟩ := hStep n args mem hP
      obtain ⟨args2, mem2, hR2, hP0⟩ := ih args1 mem1 hP1
      exact ⟨args2, mem2, hR1.trans hR2, hP0⟩

/-- `Nat`-inductive terminating loop helper for `V4BlockBigStep` at header `blkId`. -/
public theorem v4BlockBigStep_loop {fn : V4Fn} {blkId : BlockId}
    (Inv : Nat → List Val → MemState → Prop) (Post : List Val → MemState → Prop)
    (hStep : ∀ n args mem, Inv n args mem →
      (∃ rets mem', V4BlockBigStep A envCtx cfg ab callees raws fn blkId args mem rets mem' ∧
        Post rets mem') ∨
      (∃ m args' mem', m < n ∧
        V4BlockReach A envCtx cfg ab callees raws fn blkId args mem blkId args' mem' ∧
        Inv m args' mem')) :
    ∀ n args mem, Inv n args mem →
      ∃ rets mem', V4BlockBigStep A envCtx cfg ab callees raws fn blkId args mem rets mem' ∧
        Post rets mem' := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
      intro args mem hInv
      rcases hStep n args mem hInv with hExit | ⟨m, args', mem', hlt, hReach, hInv'⟩
      · exact hExit
      · obtain ⟨rets, mem'', hBig, hPost⟩ := ih m hlt args' mem' hInv'
        exact ⟨rets, mem'', hReach.then_bigStep hBig, hPost⟩

end BigStepProps

/-- Decidable check that a `CorePureOp` is not `allocaAddr`. -/
@[expose] public def corePureOpNoAllocaAddr : CorePureOp → Bool
  | .allocaAddr _ _ => false | _ => true

/-- Decidable check that an operation does not compute an `allocaAddr`. -/
@[expose] public def opNoAllocaAddr : Op → Bool
  | .pure pop _ => corePureOpNoAllocaAddr pop | _ => true

/-- Decidable check that no block in `fn` computes an `allocaAddr`. -/
@[expose] public def fnNoAllocaAddr (fn : V4Fn) : Bool :=
  fn.blocks.all fun blk => blk.ops.all opNoAllocaAddr

private theorem evalCorePureOp_ab_indep {symAddr ab1 ab2 tls pop args}
    (hNo : corePureOpNoAllocaAddr pop = true) :
    evalCorePureOp symAddr ab1 tls pop args = evalCorePureOp symAddr ab2 tls pop args := by
  cases pop <;> simp [corePureOpNoAllocaAddr] at hNo <;> rfl

public theorem wpFnTerm_ab_indep {Prop_ : Type} {A : V4Arch Prop_} {lm envCtx cfg fn ab1 ab2}
    {post tailPost onExit} (hNo : fnNoAllocaAddr fn = true) (entryArgs : List Val) :
    wpFnTerm A lm envCtx cfg fn ab1 post tailPost onExit entryArgs =
      wpFnTerm A lm envCtx cfg fn ab2 post tailPost onExit entryArgs := by
  have hOpsEq : ∀ (ops : List Op) env k, ops.all opNoAllocaAddr = true →
      wpOps A lm envCtx cfg ab1 onExit ops env k = wpOps A lm envCtx cfg ab2 onExit ops env k := by
    intro ops; induction ops with
    | nil => intro _ _ _; rfl
    | cons op rest ih =>
        intro env k hAll; simp only [List.all_cons, Bool.and_eq_true] at hAll
        dsimp only [wpOps]
        have hOp : wpOp A lm envCtx cfg ab1 onExit op env = wpOp A lm envCtx cfg ab2 onExit op env := by
          funext k'; cases op with
          | pure pop args => dsimp only [wpOp]; rw [evalCorePureOp_ab_indep (ab1 := ab1) (ab2 := ab2) hAll.1]
          | _ => rfl
        rw [hOp]; congr 1; funext env'; exact ih env' k hAll.2
  have hStepEq : ∀ Φ b vs, wpBlockStep A lm envCtx cfg fn ab1 post tailPost onExit Φ b vs =
      wpBlockStep A lm envCtx cfg fn ab2 post tailPost onExit Φ b vs := by
    intro Φ b vs; dsimp only [wpBlockStep]
    cases hBlk : fn.blocks[b]? with
    | none => rfl
    | some blk => dsimp only; rw [hOpsEq _ _ _ (List.all_eq_true.mp hNo blk (List.mem_of_getElem? hBlk))]
  dsimp only [wpFnTerm, wpBlockTerm]; congr 1; funext Φ
  rw [propext (⟨fun h b vs => by rw [← hStepEq]; exact h b vs,
    fun h b vs => by rw [hStepEq]; exact h b vs⟩ :
    (∀ b vs, A.logic.Entails (wpBlockStep A lm envCtx cfg fn ab1 post tailPost onExit Φ b vs) (Φ b vs)) ↔
    (∀ b vs, A.logic.Entails (wpBlockStep A lm envCtx cfg fn ab2 post tailPost onExit Φ b vs) (Φ b vs)))]

public theorem v4BigStep_ab_indep {Prop_ : Type} {A : V4Arch Prop_} {envCtx cfg ab1 ab2}
    {callees : V4CalleeEval A envCtx} {raws : V4RawEval A cfg} {fn args rets mem mem'}
    (hNo : fnNoAllocaAddr fn = true)
    (h : V4BigStep A envCtx cfg ab1 callees raws fn args mem rets mem') :
    V4BigStep A envCtx cfg ab2 callees raws fn args mem rets mem' := by
  have hOpsIndep : ∀ {ops env m env' m'}, ops.all opNoAllocaAddr = true →
      V4OpsBigStep A envCtx cfg ab1 callees raws ops env m env' m' →
      V4OpsBigStep A envCtx cfg ab2 callees raws ops env m env' m' := by
    intro ops env m env' m' hOpsNo hOps; induction hOps with
    | nil => exact .nil
    | cons hOp _ ih =>
        simp only [List.all_cons, Bool.and_eq_true] at hOpsNo; refine .cons ?_ (ih hOpsNo.2)
        cases hOp with
        | pure => rw [evalCorePureOp_ab_indep (ab1 := ab1) (ab2 := ab2) hOpsNo.1]; exact .pure
        | assert hC => exact .assert hC | load hr hw => exact .load hr hw
        | store hw hr hws => exact .store hw hr hws | loadAtm hr hw => exact .loadAtm hr hw
        | storeAtm hw hr hws => exact .storeAtm hw hr hws | isaRaw hE => exact .isaRaw hE
        | call hC => exact .call hC
  have hBlk : ∀ {b a m out m'}, V4BlockStep A envCtx cfg ab1 callees raws fn b a m out m' →
      V4BlockStep A envCtx cfg ab2 callees raws fn b a m out m' := fun ⟨blk, env', hB, hO, hT⟩ =>
    ⟨blk, env', hB, hOpsIndep (List.all_eq_true.mp hNo blk (List.mem_of_getElem? hB)) hO, hT⟩
  have hGen : ∀ {b a m r m'}, V4BlockBigStep A envCtx cfg ab1 callees raws fn b a m r m' →
      V4BlockBigStep A envCtx cfg ab2 callees raws fn b a m r m' := by
    intro b a m r m' hB; induction hB with
    | ret hS => exact .ret (hBlk hS) | jump hS _ ih => exact .jump (hBlk hS) ih
  exact hGen h

/-! ## 2. One-Time Soundness (`V4BigStep → wpFnTerm`, ISA-Agnostic) -/

section Soundness

variable {Prop_ : Type} {A : V4Arch Prop_} {envCtx : A.EnvCtx} {cfg : A.CallCfg}
  {ab : AllocaId → BitVec 64} {callees : V4CalleeEval A envCtx} {raws : V4RawEval A cfg}
  {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}

private theorem readSlice_length_of_resolves {st : MemState} {addr : BitVec 64} {n : Nat}
    {s : Slice} (hres : Resolves st.origins addr n s) (hws : st.WellSized) :
    (st.readSlice s).length = n := by
  rcases hres with ⟨hlen, o, ho, _, hle, _⟩; have hsz := hws s.origin o ho
  simp only [MemState.readSlice, List.length_take, List.length_drop]; omega

private theorem wpLoad_core_of_resolves {mem : MemState} {w : MemW} {a : BitVec 64} {s : Slice}
    {env : List Val} {F : Prop_} {k : List Val → Prop_}
    (hres : Resolves mem.origins a w.bytes s) (hws : mem.WellSized)
    (hCont : A.logic.Entails (A.logic.sepConj (interp (L := A.logic) mem) F) (k (mem.loadVal w s :: env))) :
    A.logic.Entails (A.logic.sepConj (interp (L := A.logic) mem) F)
      (A.logic.sepExistsT fun dq : AtomSep.Dfrac => A.logic.sepExistsT fun bs : List (BitVec 8) =>
        A.logic.sepConj (A.logic.pure (bs.length = w.bytes))
          (A.logic.sepConj (A.logic.ptsTo a dq bs)
            (A.logic.sepImp (A.logic.ptsTo a dq bs) (k (Val.decodeLE w bs :: env))))) := by
  letI : IpmLogic Prop_ := A.logic
  rcases hres with ⟨hlen, o, ho, hnw, hle, haddr⟩
  have hres' : Resolves mem.origins a w.bytes s := ⟨hlen, o, ho, hnw, hle, haddr⟩
  refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ o.kind.dq)
  refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ (mem.readSlice s))
  refine A.logic.pure_sepConj_intro_left (readSlice_length_of_resolves hres' hws) ?_
  refine A.logic.entails_trans (IpmLogic.sepConj_mono_left F (interp_focus_read ho hres' hws)) ?_
  rw [A.logic.sepConj_assoc]; refine IpmLogic.sepConj_mono_right _ (A.logic.sepImp_intro ?_)
  rw [IpmLogic.sepConj_right_comm]
  exact A.logic.entails_trans (IpmLogic.sepConj_mono_left F (IpmLogic.sepImp_mp _ _)) hCont

private theorem wpStore_core_of_resolves {mem : MemState} {w : MemW} {a : BitVec 64} {v : Val}
    {s : Slice} {F Q : Prop_}
    (hw : Writable mem.origins s) (hres : Resolves mem.origins a w.bytes s) (hws : mem.WellSized)
    (hCont : A.logic.Entails (A.logic.sepConj (interp (L := A.logic) (mem.storeVal w s v)) F) Q) :
    A.logic.Entails (A.logic.sepConj (interp (L := A.logic) mem) F)
      (A.logic.bupd (A.logic.sepConj (wpWritable A.logic a w.bytes)
        (A.logic.sepImp (A.logic.ptsTo a .full (Val.encodeLE w v)) Q))) := by
  letI : IpmLogic Prop_ := A.logic
  refine A.logic.entails_trans ?_ (A.logic.bupd_intro _)
  refine A.logic.entails_trans (IpmLogic.sepConj_mono_left F (interp_focus_write hw hres hws)) ?_
  rw [A.logic.sepConj_assoc]; refine A.logic.sepConj_mono ?_ ?_
  · refine A.logic.entails_trans
      (A.logic.pure_sepConj_intro_left (readSlice_length_of_resolves hres hws) (A.logic.entails_refl _)) ?_
    exact A.logic.entails_trans
      (A.logic.sepExistsT_intro (fun oldBs : List (BitVec 8) =>
        A.logic.sepConj (A.logic.pure (oldBs.length = w.bytes)) (A.logic.ptsTo a .full oldBs))
        (mem.readSlice s)) (A.logic.sepOr_intro_right _ _)
  · apply A.logic.sepImp_intro
    have hInst := A.logic.entails_trans
      (A.logic.pure_sepConj_intro_left (Val.encodeLE_length w v) (A.logic.entails_refl _))
      (by rw [A.logic.sepConj_comm]
          exact A.logic.sepImp_elim (A.logic.sepForallT_elim
            (fun newBs : Bytes => A.logic.sepImp (A.logic.pure (newBs.length = w.bytes))
              (A.logic.sepImp (A.logic.ptsTo a .full newBs)
                (interp (L := A.logic) (mem.writeSlice s newBs)))) (Val.encodeLE w v)))
    rw [IpmLogic.sepConj_right_comm]
    exact A.logic.entails_trans
      (IpmLogic.sepConj_mono_left F
        (A.logic.entails_trans (IpmLogic.sepConj_mono_left _ hInst) (IpmLogic.sepImp_mp _ _))) hCont

/-- Single-block unfolding helper for `.erased` `wpBlockTerm`. -/
public theorem wpBlockTerm_step_erased {fn : V4Fn} {post tailPost : List Val → Prop_}
    {blkId : BlockId} {blk : V4Block} {args : List Val} {P : Prop_}
    (hBlk : fn.blocks[blkId]? = some blk)
    (hBody : A.logic.Entails P (wpOps A .erased envCtx cfg ab onExit blk.ops args.reverse fun env' =>
      wpTerm A .erased envCtx blkId (wpBlockTerm A .erased envCtx cfg fn ab post tailPost onExit)
        post tailPost blk.term env')) :
    A.logic.Entails P (wpBlockTerm A .erased envCtx cfg fn ab post tailPost onExit blkId args) := by
  refine A.logic.entails_trans ?_
    (wpBlockTerm_unfold A .erased envCtx cfg fn ab post tailPost onExit blkId args)
  simp only [wpBlockStep, hBlk, A.emitLeak_erased, A.logic.emp_sepConj]; exact hBody

/-- Single-operation soundness of `V4OpBigStep` into `.erased` `wpOp` under an arbitrary frame `F`. -/
public theorem wpOp_of_v4OpBigStep {op env env' mem mem' F k}
    (hOp : V4OpBigStep A envCtx cfg ab callees raws op env mem env' mem')
    (hCont : A.logic.Entails (A.logic.sepConj (interp (L := A.logic) mem') F) (k env')) :
    A.logic.Entails (A.logic.sepConj (interp (L := A.logic) mem) F)
      (wpOp A .erased envCtx cfg ab onExit op env k) := by
  letI : IpmLogic Prop_ := A.logic
  cases hOp with
  | @pure pop args =>
      dsimp only [wpOp]; cases pop with
      | bin bop w =>
          dsimp only; split
          · rw [A.emitLeak_erased, A.logic.emp_sepConj]; exact hCont
          · exact hCont
      | _ => exact hCont
  | assert hCond => dsimp only [wpOp]; exact A.logic.pure_sepConj_intro_left hCond hCont
  | load hres hws =>
      simp only [wpOp, A.emitLeak_erased, A.logic.emp_sepConj]
      exact A.logic.entails_trans (wpLoad_core_of_resolves hres hws hCont) (A.logic.sepOr_intro_left _ _)
  | store hw hres hws =>
      simp only [wpOp, A.emitLeak_erased, A.logic.emp_sepConj]; exact wpStore_core_of_resolves hw hres hws hCont
  | loadAtm hres hws =>
      simp only [wpOp, A.emitLeak_erased, A.logic.emp_sepConj]; exact wpLoad_core_of_resolves hres hws hCont
  | storeAtm hw hres hws =>
      simp only [wpOp, A.emitLeak_erased, A.logic.emp_sepConj]; exact wpStore_core_of_resolves hw hres hws hCont
  | @isaRaw id args _ _ outs hEval =>
      obtain ⟨eff, timing, retTys, hTab, hDet⟩ := raws.sound hEval
      rw [wpOp_isaRaw_erased_eq A envCtx cfg ab onExit id eff timing retTys args env k hTab]
      refine A.logic.sepForallT_intro fun outs' => A.logic.sepImp_intro ?_
      rw [A.logic.sepConj_comm]
      exact A.logic.pure_sepConj_elim_left fun hRel => by rw [hDet outs' hRel]; exact hCont
  | call hCall =>
      obtain ⟨spec, R, hHas, hPre, hPost⟩ := callees.sound hCall
      dsimp only [wpOp]
      refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ spec)
      refine A.logic.pure_sepConj_intro_left hHas ?_
      refine A.logic.entails_trans (IpmLogic.sepConj_mono_left F hPre) ?_
      rw [A.logic.sepConj_assoc]
      refine IpmLogic.sepConj_mono_right _ (A.logic.sepForallT_intro fun retVals => A.logic.sepImp_intro ?_)
      rw [IpmLogic.sepConj_right_comm, A.logic.sepConj_comm R]
      refine A.logic.entails_trans (IpmLogic.sepConj_mono_left F (hPost retVals)) ?_
      rw [A.logic.sepConj_assoc]
      exact A.logic.pure_sepConj_elim_left fun hEq => by subst hEq; exact hCont

/-- Operation-list soundness of `V4OpsBigStep` into `.erased` `wpOps` under an arbitrary frame `F`. -/
public theorem wpOps_of_v4OpsBigStep {ops env env' mem mem' F k}
    (hOps : V4OpsBigStep A envCtx cfg ab callees raws ops env mem env' mem')
    (hCont : A.logic.Entails (A.logic.sepConj (interp (L := A.logic) mem') F) (k env')) :
    A.logic.Entails (A.logic.sepConj (interp (L := A.logic) mem) F)
      (wpOps A .erased envCtx cfg ab onExit ops env k) := by
  induction hOps with | nil => exact hCont | cons hOp _ ih => exact wpOp_of_v4OpBigStep hOp (ih hCont)

/-- Terminator soundness of `V4TermStep` into `.erased` `wpTerm`. -/
public theorem wpTerm_of_v4TermStep {blkId : BlockId} {jump : BlockId → List Val → Prop_}
    {post tailPost : List Val → Prop_} {t : Term} {env : List Val} {out : V4TermOutcome} {P : Prop_}
    (hTerm : V4TermStep t env out)
    (hCont : match out with | .jump b vs => A.logic.Entails P (jump b vs) | .ret rs => A.logic.Entails P (post rs)) :
    A.logic.Entails P (wpTerm A .erased envCtx blkId jump post tailPost t env) := by
  cases hTerm with
  | br | ret => exact hCont
  | condBr_true hT => simp only [wpTerm, A.emitLeak_erased, A.logic.emp_sepConj, hT, ↓reduceIte]; exact hCont
  | condBr_false hF =>
      simp only [wpTerm, A.emitLeak_erased, A.logic.emp_sepConj, hF, Bool.false_eq_true, ↓reduceIte]; exact hCont
  | switch_arm hA => simp only [wpTerm, hA, A.emitLeak_erased, A.logic.emp_sepConj]; exact hCont
  | switch_default hN => simp only [wpTerm, hN, A.emitLeak_erased, A.logic.emp_sepConj]; exact hCont

/-- Framed block-level soundness: any `V4BlockBigStep` discharges `.erased` `wpBlockTerm`
    preserving an arbitrary frame `F` (such as `allocaRes fn.allocas ab`). -/
public theorem wpBlockTerm_of_v4BlockBigStep_frame {fn : V4Fn} {tailPost : List Val → Prop_}
    {blkId : BlockId} {args rets : List Val} {mem mem' : MemState} (F : Prop_)
    (hBig : V4BlockBigStep A envCtx cfg ab callees raws fn blkId args mem rets mem') :
    A.logic.Entails (A.logic.sepConj (interp (L := A.logic) mem) F)
      (wpBlockTerm A .erased envCtx cfg fn ab
        (fun r => A.logic.sepConj F (A.logic.sepConj (A.logic.pure (r = rets)) (interp (L := A.logic) mem')))
        tailPost onExit blkId args) := by
  letI : IpmLogic Prop_ := A.logic
  induction hBig with
  | ret hStep =>
      rcases hStep with ⟨blk, env', hBlk, hOps, hTerm⟩
      refine wpBlockTerm_step_erased hBlk (wpOps_of_v4OpsBigStep hOps (wpTerm_of_v4TermStep hTerm ?_))
      rw [A.logic.sepConj_comm]
      exact IpmLogic.sepConj_mono_right F (A.logic.pure_sepConj_intro_left rfl (A.logic.entails_refl _))
  | jump hStep _ ih =>
      rcases hStep with ⟨blk, env', hBlk, hOps, hTerm⟩
      exact wpBlockTerm_step_erased hBlk (wpOps_of_v4OpsBigStep hOps (wpTerm_of_v4TermStep hTerm ih))

/-- Unframed block-level soundness into `.erased` `wpBlockTerm`. -/
public theorem wpBlockTerm_of_v4BlockBigStep {fn : V4Fn} {tailPost : List Val → Prop_}
    {blkId : BlockId} {args rets : List Val} {mem mem' : MemState}
    (hBig : V4BlockBigStep A envCtx cfg ab callees raws fn blkId args mem rets mem') :
    A.logic.Entails (interp (L := A.logic) mem)
      (wpBlockTerm A .erased envCtx cfg fn ab
        (fun r => A.logic.sepConj (A.logic.pure (r = rets)) (interp (L := A.logic) mem'))
        tailPost onExit blkId args) := by
  letI : IpmLogic Prop_ := A.logic
  have h := wpBlockTerm_of_v4BlockBigStep_frame (tailPost := tailPost) (onExit := onExit) A.logic.emp hBig
  rw [IpmLogic.sepConj_emp] at h
  exact A.logic.entails_trans h (wpBlockTerm_mono A .erased envCtx cfg fn ab
    (fun _ => by rw [A.logic.emp_sepConj]; exact A.logic.entails_refl _)
    (fun _ => A.logic.entails_refl _) (fun _ _ h => h) blkId args)

/-- Framed whole-function soundness: `V4BigStep` discharges `.erased` `wpFnTerm` framing `F`. -/
public theorem wpFnTerm_of_v4BigStep_frame {fn : V4Fn} {tailPost : List Val → Prop_}
    {args rets : List Val} {mem mem' : MemState} (F : Prop_)
    (hBig : V4BigStep A envCtx cfg ab callees raws fn args mem rets mem') :
    A.logic.Entails (A.logic.sepConj (interp (L := A.logic) mem) F)
      (wpFnTerm A .erased envCtx cfg fn ab
        (fun r => A.logic.sepConj F (A.logic.sepConj (A.logic.pure (r = rets)) (interp (L := A.logic) mem')))
        tailPost onExit args) :=
  wpBlockTerm_of_v4BlockBigStep_frame F hBig

/-- One-time whole-function soundness: any deterministic `V4BigStep` discharges `.erased`
    `wpFnTerm` with exact singleton postcondition `⌜r = rets⌝ ∗ interp mem'`. -/
public theorem wpFnTerm_of_v4BigStep {fn : V4Fn} {tailPost : List Val → Prop_}
    {args rets : List Val} {mem mem' : MemState}
    (hBig : V4BigStep A envCtx cfg ab callees raws fn args mem rets mem') :
    A.logic.Entails (interp (L := A.logic) mem)
      (wpFnTerm A .erased envCtx cfg fn ab
        (fun r => A.logic.sepConj (A.logic.pure (r = rets)) (interp (L := A.logic) mem'))
        tailPost onExit args) :=
  wpBlockTerm_of_v4BlockBigStep hBig

end Soundness

/-! ## 3. Lockstep & `k:1` Relational V4 IR Coupling (`RelV4BlockSim`, `RelV4Sim`) -/

/-- Framed relational postcondition for `fnB` matching `(retsA, memA')` under `R_out`. -/
@[expose] public def relPostB {Prop_ : Type} (A : V4Arch Prop_) (FB : Prop_)
    (R_out : List Val → MemState → List Val → MemState → Prop)
    (retsA : List Val) (memA' : MemState) (retsB : List Val) : Prop_ :=
  A.logic.sepConj FB (A.logic.sepExistsT fun memB' : MemState =>
    A.logic.sepConj (A.logic.pure (R_out retsA memA' retsB memB')) (interp (L := A.logic) memB'))

/-- One coupled block-to-block transition (`0+` blocks on `fnA` via `V4BlockReach`, paired with
    a postcondition-polymorphic `wpBlockTerm` transition on `fnB` under frame `FB`). -/
@[expose] public def RelV4Step {Prop_ : Type} (A : V4Arch Prop_)
    (envCtxA envCtxB : A.EnvCtx) (cfgA cfgB : A.CallCfg) (abA abB : AllocaId → BitVec 64)
    (calleesA : V4CalleeEval A envCtxA) (rawsA : V4RawEval A cfgA) (fnA fnB : V4Fn)
    (onExitB : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (FB : Prop_) (blkA blkA' : BlockId) (argsA argsA' : List Val) (memA memA' : MemState)
    (blkB blkB' : BlockId) (argsB argsB' : List Val) (memB memB' : MemState) : Prop :=
  V4BlockReach A envCtxA cfgA abA calleesA rawsA fnA blkA argsA memA blkA' argsA' memA' ∧
  ∀ postB : List Val → Prop_,
    A.logic.Entails (A.logic.sepConj (interp (L := A.logic) memB') FB)
      (wpBlockTerm A .erased envCtxB cfgB fnB abB postB postB onExitB blkB' argsB') →
    A.logic.Entails (A.logic.sepConj (interp (L := A.logic) memB) FB)
      (wpBlockTerm A .erased envCtxB cfgB fnB abB postB postB onExitB blkB argsB)

/-- Composable block-level relational simulation coupling `fnA` (at `blkA`, via `V4BlockBigStep`)
    against `fnB` (at `blkB`, via `.erased` `wpBlockTerm` with frame `FB`). -/
@[expose] public def RelV4BlockSim {Prop_ : Type} (A : V4Arch Prop_)
    (envCtxA envCtxB : A.EnvCtx) (cfgA cfgB : A.CallCfg) (abA abB : AllocaId → BitVec 64)
    (calleesA : V4CalleeEval A envCtxA) (rawsA : V4RawEval A cfgA) (fnA fnB : V4Fn)
    (onExitB : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (FB : Prop_) (blkA blkB : BlockId)
    (R_blk R_out : List Val → MemState → List Val → MemState → Prop) : Prop :=
  ∀ argsA memA argsB memB, R_blk argsA memA argsB memB →
    ∃ retsA memA',
      V4BlockBigStep A envCtxA cfgA abA calleesA rawsA fnA blkA argsA memA retsA memA' ∧
      A.logic.Entails (A.logic.sepConj (interp (L := A.logic) memB) FB)
        (wpBlockTerm A .erased envCtxB cfgB fnB abB
          (relPostB A FB R_out retsA memA') (relPostB A FB R_out retsA memA') onExitB blkB argsB)

/-- Whole-function relational simulation coupling `fnA` (`V4BigStep`) against `fnB` (`.erased`
    `wpFnTerm`) from `R_in` to `R_out` without a standalone mathematical specification. -/
@[expose] public def RelV4Sim {Prop_ : Type} (A : V4Arch Prop_)
    (envCtxA envCtxB : A.EnvCtx) (cfgA cfgB : A.CallCfg) (abA abB : AllocaId → BitVec 64)
    (calleesA : V4CalleeEval A envCtxA) (rawsA : V4RawEval A cfgA) (fnA fnB : V4Fn)
    (onExitB : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (R_in R_out : List Val → MemState → List Val → MemState → Prop) : Prop :=
  ∀ argsA memA argsB memB, R_in argsA memA argsB memB →
    ∃ retsA memA',
      V4BigStep A envCtxA cfgA abA calleesA rawsA fnA argsA memA retsA memA' ∧
      let postB := fun retsB : List Val => A.logic.sepExistsT fun memB' : MemState =>
        A.logic.sepConj (A.logic.pure (R_out retsA memA' retsB memB')) (interp (L := A.logic) memB')
      A.logic.Entails (interp (L := A.logic) memB)
        (wpFnTerm A .erased envCtxB cfgB fnB abB postB postB onExitB argsB)

/-- Alloca-polymorphic framed relational simulation yielding a single `(retsA, memA')` valid for
    every stack-alloca placement `abA` on `fnA` and `abB` (with frame `frameB abB`) on `fnB`. -/
@[expose] public def RelV4SimUniform {Prop_ : Type} (A : V4Arch Prop_)
    (envCtxA envCtxB : A.EnvCtx) (cfgA cfgB : A.CallCfg)
    (calleesA : V4CalleeEval A envCtxA) (rawsA : V4RawEval A cfgA) (fnA fnB : V4Fn)
    (frameB : (AllocaId → BitVec 64) → Prop_)
    (onExitB : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (R_in R_out : List Val → MemState → List Val → MemState → Prop) : Prop :=
  ∀ argsA memA argsB memB, R_in argsA memA argsB memB →
    ∃ retsA memA',
      (∀ abA, V4BigStep A envCtxA cfgA abA calleesA rawsA fnA argsA memA retsA memA') ∧
      (∀ abB,
        A.logic.Entails (A.logic.sepConj (interp (L := A.logic) memB) (frameB abB))
          (wpFnTerm A .erased envCtxB cfgB fnB abB
            (relPostB A (frameB abB) R_out retsA memA')
            (relPostB A (frameB abB) R_out retsA memA') onExitB argsB))

section RelCombinators

variable {Prop_ : Type} {A : V4Arch Prop_}
  {envCtxA envCtxB : A.EnvCtx} {cfgA cfgB : A.CallCfg} {abA abB : AllocaId → BitVec 64}
  {calleesA : V4CalleeEval A envCtxA} {rawsA : V4RawEval A cfgA} {fnA fnB : V4Fn}
  {onExitB : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}

/-- Lift an entry-block `RelV4BlockSim` (with frame `emp`) to whole-function `RelV4Sim`. -/
public theorem relV4Sim_of_blockSim {R_in R_out}
    (hBlk : RelV4BlockSim A envCtxA envCtxB cfgA cfgB abA abB calleesA rawsA fnA fnB
      onExitB A.logic.emp fnA.entry fnB.entry R_in R_out) :
    RelV4Sim A envCtxA envCtxB cfgA cfgB abA abB calleesA rawsA fnA fnB onExitB R_in R_out := by
  letI : IpmLogic Prop_ := A.logic
  intro argsA memA argsB memB hIn
  obtain ⟨retsA, memA', hBig, hWp⟩ := hBlk argsA memA argsB memB hIn
  rw [IpmLogic.sepConj_emp] at hWp
  exact ⟨retsA, memA', hBig, A.logic.entails_trans hWp (wpFnTerm_mono A .erased envCtxB cfgB fnB abB
    (fun _ => by dsimp only [relPostB]; rw [A.logic.emp_sepConj]; exact A.logic.entails_refl _)
    (fun _ => by dsimp only [relPostB]; rw [A.logic.emp_sepConj]; exact A.logic.entails_refl _)
    (fun _ _ h => h) argsB)⟩

/-- Strengthen `R_blk` and weaken `R_out` in `RelV4BlockSim`. -/
public theorem relV4BlockSim_weaken {FB blkA blkB R_blk R_blk' R_out R_out'}
    (hIn : ∀ aA mA aB mB, R_blk' aA mA aB mB → R_blk aA mA aB mB)
    (hOut : ∀ rA mA' rB mB', R_out rA mA' rB mB' → R_out' rA mA' rB mB')
    (hSim : RelV4BlockSim A envCtxA envCtxB cfgA cfgB abA abB calleesA rawsA fnA fnB
      onExitB FB blkA blkB R_blk R_out) :
    RelV4BlockSim A envCtxA envCtxB cfgA cfgB abA abB calleesA rawsA fnA fnB
      onExitB FB blkA blkB R_blk' R_out' := by
  letI : IpmLogic Prop_ := A.logic
  intro argsA memA argsB memB hPre
  obtain ⟨retsA, memA', hBig, hWp⟩ := hSim argsA memA argsB memB (hIn _ _ _ _ hPre)
  refine ⟨retsA, memA', hBig, A.logic.entails_trans hWp ?_⟩
  have hPost : ∀ retsB, A.logic.Entails (relPostB A FB R_out retsA memA' retsB)
      (relPostB A FB R_out' retsA memA' retsB) := fun retsB =>
    IpmLogic.sepConj_mono_right FB (A.logic.sepExistsT_elim fun memB' =>
      A.logic.pure_sepConj_elim_left fun hR =>
        A.logic.entails_trans
          (A.logic.pure_sepConj_intro_left (hOut _ _ _ _ hR) (A.logic.entails_refl _))
          (A.logic.sepExistsT_intro (fun m : MemState =>
            A.logic.sepConj (A.logic.pure (R_out' retsA memA' retsB m)) (interp (L := A.logic) m)) memB'))
  exact wpBlockTerm_mono A .erased envCtxB cfgB fnB abB hPost hPost (fun _ _ h => h) blkB argsB

/-- Sequential composition of `RelV4BlockSim` across coupled block phases. -/
public theorem relV4BlockSim_seq {FB blkA1 blkA2 blkB1 blkB2 R_in R_mid R_out}
    (hFirst : ∀ argsA memA argsB memB, R_in argsA memA argsB memB →
      ∃ argsA2 memA2 argsB2 memB2, R_mid argsA2 memA2 argsB2 memB2 ∧
        RelV4Step A envCtxA envCtxB cfgA cfgB abA abB calleesA rawsA fnA fnB onExitB FB
          blkA1 blkA2 argsA argsA2 memA memA2 blkB1 blkB2 argsB argsB2 memB memB2)
    (hNext : RelV4BlockSim A envCtxA envCtxB cfgA cfgB abA abB calleesA rawsA fnA fnB
      onExitB FB blkA2 blkB2 R_mid R_out) :
    RelV4BlockSim A envCtxA envCtxB cfgA cfgB abA abB calleesA rawsA fnA fnB
      onExitB FB blkA1 blkB1 R_in R_out := by
  intro argsA memA argsB memB hIn
  obtain ⟨argsA2, memA2, argsB2, memB2, hMid, hReachA, hStepB⟩ := hFirst argsA memA argsB memB hIn
  obtain ⟨retsA, memA', hBigA, hWpB⟩ := hNext argsA2 memA2 argsB2 memB2 hMid
  exact ⟨retsA, memA', hReachA.then_bigStep hBigA, hStepB _ hWpB⟩

/-- General well-founded relational induction across arbitrary block pairs `(blkA, blkB)`. -/
public theorem relV4BlockSim_wf_induction
    {α : Type} {lt : α → α → Prop} (hwf : WellFounded lt) {FB R_out}
    (Inv : α → BlockId → List Val → MemState → BlockId → List Val → MemState → Prop)
    (hStep : ∀ a blkA argsA memA blkB argsB memB, Inv a blkA argsA memA blkB argsB memB →
      (∃ retsA memA',
        V4BlockBigStep A envCtxA cfgA abA calleesA rawsA fnA blkA argsA memA retsA memA' ∧
        A.logic.Entails (A.logic.sepConj (interp (L := A.logic) memB) FB)
          (wpBlockTerm A .erased envCtxB cfgB fnB abB
            (relPostB A FB R_out retsA memA') (relPostB A FB R_out retsA memA') onExitB blkB argsB)) ∨
      (∃ b blkA' argsA' memA' blkB' argsB' memB',
        lt b a ∧ Inv b blkA' argsA' memA' blkB' argsB' memB' ∧
        RelV4Step A envCtxA envCtxB cfgA cfgB abA abB calleesA rawsA fnA fnB onExitB FB
          blkA blkA' argsA argsA' memA memA' blkB blkB' argsB argsB' memB memB')) :
    ∀ a blkA blkB,
      RelV4BlockSim A envCtxA envCtxB cfgA cfgB abA abB calleesA rawsA fnA fnB
        onExitB FB blkA blkB (fun aA mA aB mB => Inv a blkA aA mA blkB aB mB) R_out := by
  intro a; induction a using hwf.induction with
  | h a ih =>
      intro blkA blkB argsA memA argsB memB hInv
      rcases hStep a blkA argsA memA blkB argsB memB hInv with hExit | hLoop
      · exact hExit
      · rcases hLoop with ⟨b, blkA', argsA', memA', blkB', argsB', memB', hlt, hInv', hRA, hSB⟩
        obtain ⟨retsA, memA'', hBigA', hWpB'⟩ := ih b hlt blkA' blkB' argsA' memA' argsB' memB' hInv'
        exact ⟨retsA, memA'', hRA.then_bigStep hBigA', hSB _ hWpB'⟩

/-- Well-founded `k:1` loop coupling at fixed headers `(blkA, blkB)`: couples `k` scalar iterations
    of `fnA` (`V4BlockReach` / `v4BlockReach_iter`) against 1 unrolled/SIMD iteration of `fnB`. -/
public theorem relV4BlockSim_wf_loop
    {α : Type} {lt : α → α → Prop} (hwf : WellFounded lt) {FB blkA blkB R_out}
    (Inv : α → List Val → MemState → List Val → MemState → Prop)
    (hStep : ∀ a argsA memA argsB memB, Inv a argsA memA argsB memB →
      (∃ retsA memA',
        V4BlockBigStep A envCtxA cfgA abA calleesA rawsA fnA blkA argsA memA retsA memA' ∧
        A.logic.Entails (A.logic.sepConj (interp (L := A.logic) memB) FB)
          (wpBlockTerm A .erased envCtxB cfgB fnB abB
            (relPostB A FB R_out retsA memA') (relPostB A FB R_out retsA memA') onExitB blkB argsB)) ∨
      (∃ b argsA' memA' argsB' memB',
        lt b a ∧ Inv b argsA' memA' argsB' memB' ∧
        RelV4Step A envCtxA envCtxB cfgA cfgB abA abB calleesA rawsA fnA fnB onExitB FB
          blkA blkA argsA argsA' memA memA' blkB blkB argsB argsB' memB memB')) :
    RelV4BlockSim A envCtxA envCtxB cfgA cfgB abA abB calleesA rawsA fnA fnB
      onExitB FB blkA blkB (fun aA mA aB mB => ∃ a, Inv a aA mA aB mB) R_out := by
  have hInd := relV4BlockSim_wf_induction hwf (A := A) (envCtxA := envCtxA) (envCtxB := envCtxB)
    (cfgA := cfgA) (cfgB := cfgB) (abA := abA) (abB := abB) (calleesA := calleesA) (rawsA := rawsA)
    (fnA := fnA) (fnB := fnB) (onExitB := onExitB) (FB := FB) (R_out := R_out)
    (fun a bA aA mA bB aB mB => bA = blkA ∧ bB = blkB ∧ Inv a aA mA aB mB)
    (fun a bA aA mA bB aB mB ⟨hbA, hbB, hInv⟩ => by
      subst bA; subst bB
      rcases hStep a aA mA aB mB hInv with hExit | ⟨b, aA', mA', aB', mB', hlt, hInv', hStepAB⟩
      · exact Or.inl hExit
      · exact Or.inr ⟨b, blkA, aA', mA', blkB, aB', mB', hlt, ⟨rfl, rfl, hInv'⟩, hStepAB⟩)
  intro argsA memA argsB memB ⟨a, hInv⟩; exact hInd a blkA blkB argsA memA argsB memB ⟨rfl, rfl, hInv⟩

/-- `Nat`-inductive `k:1` loop coupling at fixed headers `(blkA, blkB)`. -/
public theorem relV4BlockSim_loop {FB blkA blkB R_out}
    (Inv : Nat → List Val → MemState → List Val → MemState → Prop)
    (hStep : ∀ n argsA memA argsB memB, Inv n argsA memA argsB memB →
      (∃ retsA memA',
        V4BlockBigStep A envCtxA cfgA abA calleesA rawsA fnA blkA argsA memA retsA memA' ∧
        A.logic.Entails (A.logic.sepConj (interp (L := A.logic) memB) FB)
          (wpBlockTerm A .erased envCtxB cfgB fnB abB
            (relPostB A FB R_out retsA memA') (relPostB A FB R_out retsA memA') onExitB blkB argsB)) ∨
      (∃ m argsA' memA' argsB' memB',
        m < n ∧ Inv m argsA' memA' argsB' memB' ∧
        RelV4Step A envCtxA envCtxB cfgA cfgB abA abB calleesA rawsA fnA fnB onExitB FB
          blkA blkA argsA argsA' memA memA' blkB blkB argsB argsB' memB memB')) :
    RelV4BlockSim A envCtxA envCtxB cfgA cfgB abA abB calleesA rawsA fnA fnB
      onExitB FB blkA blkB (fun aA mA aB mB => ∃ n, Inv n aA mA aB mB) R_out :=
  relV4BlockSim_wf_loop Nat.lt_wfRel.wf Inv hStep

/-- Upgrade a fixed-`ab` `RelV4Sim` on alloca-free functions to `RelV4SimUniform`. -/
public theorem relV4SimUniform_of_relV4Sim_noAllocas {R_in R_out}
    (hNoA : fnNoAllocaAddr fnA = true) (hNoB : fnNoAllocaAddr fnB = true)
    (hSim : RelV4Sim A envCtxA envCtxB cfgA cfgB abA abB calleesA rawsA fnA fnB onExitB R_in R_out) :
    RelV4SimUniform A envCtxA envCtxB cfgA cfgB calleesA rawsA fnA fnB
      (fun _ => A.logic.emp) onExitB R_in R_out := by
  letI : IpmLogic Prop_ := A.logic
  intro argsA memA argsB memB hIn
  obtain ⟨retsA, memA', hBig, hWp⟩ := hSim argsA memA argsB memB hIn
  refine ⟨retsA, memA', fun abA' => v4BigStep_ab_indep hNoA hBig, fun abB' => ?_⟩
  rw [IpmLogic.sepConj_emp, ← wpFnTerm_ab_indep (ab1 := abB) (ab2 := abB') hNoB]
  exact A.logic.entails_trans hWp (wpFnTerm_mono A .erased envCtxB cfgB fnB abB
    (fun _ => by dsimp only [relPostB]; rw [A.logic.emp_sepConj]; exact A.logic.entails_refl _)
    (fun _ => by dsimp only [relPostB]; rw [A.logic.emp_sepConj]; exact A.logic.entails_refl _)
    (fun _ _ h => h) argsB)

end RelCombinators

/-! ## 4. AArch64 `AbiCallOk`, `FnSpecAt`, & `FnEquiv` Bridges -/

/-- Singleton `V4CallSpec` pinning `atomA` on input `(args0, mem0)` to `(rets, mem')`. -/
@[expose] public def singletonV4Spec (cc : CallConvId) (args0 : List Val) (mem0 : MemState)
    (rets : List Val) (mem' : MemState) : V4CallSpec SepProp where
  cc := cc
  pre := fun args => ⌜args = args0⌝ ∗ interp (L := arm64V4Arch.logic) mem0
  post := fun _ rets' => ⌜rets' = rets⌝ ∗ interp (L := arm64V4Arch.logic) mem'

/-- Relational-output `V4CallSpec` pinning `atomB` on `(args0, mem0)` to `R_out retsA memA'`. -/
@[expose] public def relOutV4Spec (cc : CallConvId) (args0 : List Val) (mem0 : MemState)
    (R_out : List Val → MemState → List Val → MemState → Prop)
    (retsA : List Val) (memA' : MemState) : V4CallSpec SepProp where
  cc := cc
  pre := fun args => ⌜args = args0⌝ ∗ interp (L := arm64V4Arch.logic) mem0
  post := fun _ retsB =>
    ∃ₛ memB' : MemState, ⌜R_out retsA memA' retsB memB'⌝ ∗ interp (L := arm64V4Arch.logic) memB'

private theorem sepNoStop_interpFrom (bytes : Contents) :
    ∀ (i : Nat) (os : Origins), SepNoStop (interpFrom (L := arm64V4Arch.logic) bytes i os)
  | _, [] => by change SepNoStop emp; infer_instance
  | i, none :: rest => sepNoStop_interpFrom bytes (i + 1) rest
  | i, some o :: rest => by
      haveI := sepNoStop_interpFrom bytes (i + 1) rest
      change SepNoStop (ptsTo o.ext.base o.kind.dq (bytes i) ∗
        interpFrom (L := arm64V4Arch.logic) bytes (i + 1) rest)
      infer_instance

/-- Every `MemState` interpretation in `AtomSep.SepProp` is stop-free (`SepNoStop`). -/
public theorem sepNoStop_interp (mem : MemState) : SepNoStop (interp (L := arm64V4Arch.logic) mem) :=
  sepNoStop_interpFrom mem.bytes 0 mem.origins

private theorem wpFnTerm_singleton_of_bigStep
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {envCtx cfg fn callees raws args0 rets mem0 mem'}
    (hBig : ∀ ab, V4BigStep arm64V4Arch envCtx cfg ab callees raws fn args0 mem0 rets mem') :
    ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      ((singletonV4Spec fn.cc args0 mem0 rets mem').pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx cfg fn ab
          (fun r => allocaRes fn.allocas ab ∗ (singletonV4Spec fn.cc args0 mem0 rets mem').post args r)
          (fun r => allocaRes fn.allocas ab ∗ (singletonV4Spec fn.cc args0 mem0 rets mem').post args r)
          (fun out _ => onExit out) args := by
  intro args ab; dsimp only [singletonV4Spec]; rw [AtomSep.sepConj_assoc]
  exact AtomSep.pure_sepConj_elim_left fun hEq => by
    subst hEq; exact wpFnTerm_of_v4BigStep_frame (allocaRes fn.allocas ab) (hBig ab)

private theorem wpFnTerm_relOut_of_wp
    {onExit : AsmCore.Process.ProcessOutcome → Prop}
    {envCtx cfg fn R_out args0 retsA mem0 memA'}
    (hWp : ∀ ab, (interp (L := arm64V4Arch.logic) mem0 ∗ allocaRes fn.allocas ab) ⊢
      wpFnTerm arm64V4Arch .erased envCtx cfg fn ab
        (relPostB arm64V4Arch (allocaRes fn.allocas ab) R_out retsA memA')
        (relPostB arm64V4Arch (allocaRes fn.allocas ab) R_out retsA memA') (fun out _ => onExit out) args0) :
    ∀ (args : List Val) (ab : AllocaId → BitVec 64),
      ((relOutV4Spec fn.cc args0 mem0 R_out retsA memA').pre args ∗ allocaRes fn.allocas ab) ⊢
        wpFnTerm arm64V4Arch .erased envCtx cfg fn ab
          (fun r => allocaRes fn.allocas ab ∗ (relOutV4Spec fn.cc args0 mem0 R_out retsA memA').post args r)
          (fun r => allocaRes fn.allocas ab ∗ (relOutV4Spec fn.cc args0 mem0 R_out retsA memA').post args r)
          (fun out _ => onExit out) args := by
  intro args ab; dsimp only [relOutV4Spec]; rw [AtomSep.sepConj_assoc]
  exact AtomSep.pure_sepConj_elim_left fun hEq => by subst hEq; exact hWp ab

section Arm64Bridges

variable {onExit : AsmCore.Process.ProcessOutcome → Prop}
  {entryA entryB : BitVec 64} {ctxA ctxB : SepProp}
  {envCtxA envCtxB : Arm64EnvCtx} {cfgA cfgB : Arm64CallCfg}
  {ccA ccB : CallConv Arm64Loc} {stackNeedA stackNeedB : Nat}
  {flavorA flavorB : AbiFlavor} {fnA fnB : V4Fn}
  {R_in R_out : List Val → MemState → List Val → MemState → Prop}

/-- Lift `RelV4SimUniform` + `Arm64FnLowerSoundTerm` into a coupled pair of `AbiCallOk` contracts:
    `atomA` deterministically lands in `(retsA, memA')`; `atomB` lands in `(retsB, memB')` with
    `R_out retsA memA' retsB memB'`. -/
public theorem relV4SimUniform_to_abiCallOk_pair
    {calleesA : V4CalleeEval arm64V4Arch envCtxA} {rawsA : V4RawEval arm64V4Arch cfgA}
    (hPresA : ∀ rb rb', CallConvPreserved ccA rb rb' → CalleeSavedPreservedFor flavorA rb rb')
    (hPresB : ∀ rb rb', CallConvPreserved ccB rb rb' → CalleeSavedPreservedFor flavorB rb rb')
    (hLowerA : Arm64FnLowerSoundTerm entryA ctxA envCtxA cfgA ccA stackNeedA fnA)
    (hLowerB : Arm64FnLowerSoundTerm entryB ctxB envCtxB cfgB ccB stackNeedB fnB)
    (hSim : RelV4SimUniform arm64V4Arch envCtxA envCtxB cfgA cfgB calleesA rawsA fnA fnB
      (allocaRes fnB.allocas) (fun out _ => onExit out) R_in R_out)
    {argsA0 argsB0 memA0 memB0} (hIn : R_in argsA0 memA0 argsB0 memB0) :
    ∃ retsA memA',
      AbiCallOk onExit entryA ctxA
        (V4CallSpec.toAbiSpec ccA stackNeedA (singletonV4Spec fnA.cc argsA0 memA0 retsA memA')) flavorA ∧
      AbiCallOk onExit entryB ctxB
        (V4CallSpec.toAbiSpec ccB stackNeedB (relOutV4Spec fnB.cc argsB0 memB0 R_out retsA memA')) flavorB := by
  obtain ⟨retsA, memA', hBigA, hWpB⟩ := hSim argsA0 memA0 argsB0 memB0 hIn
  exact ⟨retsA, memA',
    abiCallOk_of_arm64CcCallOk hPresA (arm64CcCallOk_of_wpFnTerm hLowerA (wpFnTerm_singleton_of_bigStep hBigA)),
    abiCallOk_of_arm64CcCallOk hPresB (arm64CcCallOk_of_wpFnTerm hLowerB (wpFnTerm_relOut_of_wp hWpB))⟩

/-- Lift frame-free `RelV4Sim` (on alloca-free `fnA`, `fnB`) + `Arm64FnLowerSoundTerm` into a
    coupled pair of `AbiCallOk` contracts. -/
public theorem relV4Sim_to_abiCallOk_pair {abA0 abB0 : AllocaId → BitVec 64}
    {calleesA : V4CalleeEval arm64V4Arch envCtxA} {rawsA : V4RawEval arm64V4Arch cfgA}
    (hAllocB : fnB.allocas = []) (hNoA : fnNoAllocaAddr fnA = true) (hNoB : fnNoAllocaAddr fnB = true)
    (hPresA : ∀ rb rb', CallConvPreserved ccA rb rb' → CalleeSavedPreservedFor flavorA rb rb')
    (hPresB : ∀ rb rb', CallConvPreserved ccB rb rb' → CalleeSavedPreservedFor flavorB rb rb')
    (hLowerA : Arm64FnLowerSoundTerm entryA ctxA envCtxA cfgA ccA stackNeedA fnA)
    (hLowerB : Arm64FnLowerSoundTerm entryB ctxB envCtxB cfgB ccB stackNeedB fnB)
    (hSim : RelV4Sim arm64V4Arch envCtxA envCtxB cfgA cfgB abA0 abB0 calleesA rawsA fnA fnB
      (fun out _ => onExit out) R_in R_out)
    {argsA0 argsB0 memA0 memB0} (hIn : R_in argsA0 memA0 argsB0 memB0) :
    ∃ retsA memA',
      AbiCallOk onExit entryA ctxA
        (V4CallSpec.toAbiSpec ccA stackNeedA (singletonV4Spec fnA.cc argsA0 memA0 retsA memA')) flavorA ∧
      AbiCallOk onExit entryB ctxB
        (V4CallSpec.toAbiSpec ccB stackNeedB (relOutV4Spec fnB.cc argsB0 memB0 R_out retsA memA')) flavorB := by
  have hUnif := relV4SimUniform_of_relV4Sim_noAllocas hNoA hNoB hSim
  have hEq : (fun _ : AllocaId → BitVec 64 => arm64V4Arch.logic.emp) = allocaRes fnB.allocas := by
    funext _; rw [hAllocB]; rfl
  rw [hEq] at hUnif
  exact relV4SimUniform_to_abiCallOk_pair hPresA hPresB hLowerA hLowerB hUnif hIn

/-- Lift `RelV4SimUniform` + `Arm64FnLowerSoundTerm` into persistent ABI V2 `FnSpecAt` contracts. -/
public theorem relV4SimUniform_to_fnSpecAt_pair [SepPersistent ctxA] [SepPersistent ctxB]
    {sigA sigB : CallSig} {calleesA : V4CalleeEval arm64V4Arch envCtxA} {rawsA : V4RawEval arm64V4Arch cfgA}
    (hSigA : callConvToCallSig? ccA stackNeedA flavorA = some sigA)
    (hSigB : callConvToCallSig? ccB stackNeedB flavorB = some sigB)
    (hPresA : ∀ rb rb', CallConvPreserved ccA rb rb' → CalleeSavedPreservedFor flavorA rb rb')
    (hPresB : ∀ rb rb', CallConvPreserved ccB rb rb' → CalleeSavedPreservedFor flavorB rb rb')
    (hLowerA : Arm64FnLowerSoundTerm entryA ctxA envCtxA cfgA ccA stackNeedA fnA)
    (hLowerB : Arm64FnLowerSoundTerm entryB ctxB envCtxB cfgB ccB stackNeedB fnB)
    (hSim : RelV4SimUniform arm64V4Arch envCtxA envCtxB cfgA cfgB calleesA rawsA fnA fnB
      (allocaRes fnB.allocas) (fun out _ => onExit out) R_in R_out)
    {argsA0 argsB0 memA0 memB0} (hIn : R_in argsA0 memA0 argsB0 memB0) :
    ∃ retsA memA',
      (ctxA ⊢ FnSpecAt onExit entryA
        (V4CallSpec.toCallSpec sigA (singletonV4Spec fnA.cc argsA0 memA0 retsA memA'))) ∧
      (ctxB ⊢ FnSpecAt onExit entryB
        (V4CallSpec.toCallSpec sigB (relOutV4Spec fnB.cc argsB0 memB0 R_out retsA memA'))) := by
  obtain ⟨retsA, memA', hBigA, hWpB⟩ := hSim argsA0 memA0 argsB0 memB0 hIn
  exact ⟨retsA, memA',
    fnSpecAt_of_wpFnTerm hSigA hPresA hLowerA (wpFnTerm_singleton_of_bigStep hBigA),
    fnSpecAt_of_wpFnTerm hSigB hPresB hLowerB (wpFnTerm_relOut_of_wp hWpB)⟩

/-- Lift `RelV4SimUniform` + `Arm64AbiLowerSoundTermNoTpidr` into coupled `AbiCallOk` contracts. -/
public theorem relV4SimUniform_to_abiCallOk_pair_noTpidr
    {calleesA : V4CalleeEval arm64V4Arch envCtxA} {rawsA : V4RawEval arm64V4Arch { tlsBase := 0#64 }}
    (hLowerA : Arm64AbiLowerSoundTermNoTpidr onExit entryA ctxA envCtxA ccA stackNeedA flavorA fnA)
    (hLowerB : Arm64AbiLowerSoundTermNoTpidr onExit entryB ctxB envCtxB ccB stackNeedB flavorB fnB)
    (hSim : RelV4SimUniform arm64V4Arch envCtxA envCtxB { tlsBase := 0#64 } { tlsBase := 0#64 }
      calleesA rawsA fnA fnB (allocaRes fnB.allocas) (fun out _ => onExit out) R_in R_out)
    {argsA0 argsB0 memA0 memB0} (hIn : R_in argsA0 memA0 argsB0 memB0) :
    ∃ retsA memA',
      AbiCallOk onExit entryA ctxA
        (V4CallSpec.toAbiSpec ccA stackNeedA (singletonV4Spec fnA.cc argsA0 memA0 retsA memA')) flavorA ∧
      AbiCallOk onExit entryB ctxB
        (V4CallSpec.toAbiSpec ccB stackNeedB (relOutV4Spec fnB.cc argsB0 memB0 R_out retsA memA')) flavorB := by
  obtain ⟨retsA, memA', hBigA, hWpB⟩ := hSim argsA0 memA0 argsB0 memB0 hIn
  exact ⟨retsA, memA',
    abiCallOk_of_abiLowerSoundTermNoTpidr hLowerA fun args ab =>
      Entails.trans (wpFnTerm_singleton_of_bigStep hBigA args ab)
        (wpFnTerm_mono arm64V4Arch .erased envCtxA { tlsBase := 0#64 } fnA ab
          (fun _ => AtomSep.bupd_intro _) (fun _ => AtomSep.bupd_intro _) (fun _ _ h => h) args),
    abiCallOk_of_abiLowerSoundTermNoTpidr hLowerB fun args ab =>
      Entails.trans (wpFnTerm_relOut_of_wp hWpB args ab)
        (wpFnTerm_mono arm64V4Arch .erased envCtxB { tlsBase := 0#64 } fnB ab
          (fun _ => AtomSep.bupd_intro _) (fun _ => AtomSep.bupd_intro _) (fun _ _ h => h) args)⟩

/-- Lift frame-free `RelV4Sim` + `Arm64AbiLowerSoundTermNoTpidr` into coupled `AbiCallOk` contracts. -/
public theorem relV4Sim_to_abiCallOk_pair_noTpidr {abA0 abB0 : AllocaId → BitVec 64}
    {calleesA : V4CalleeEval arm64V4Arch envCtxA} {rawsA : V4RawEval arm64V4Arch { tlsBase := 0#64 }}
    (hAllocB : fnB.allocas = []) (hNoA : fnNoAllocaAddr fnA = true) (hNoB : fnNoAllocaAddr fnB = true)
    (hLowerA : Arm64AbiLowerSoundTermNoTpidr onExit entryA ctxA envCtxA ccA stackNeedA flavorA fnA)
    (hLowerB : Arm64AbiLowerSoundTermNoTpidr onExit entryB ctxB envCtxB ccB stackNeedB flavorB fnB)
    (hSim : RelV4Sim arm64V4Arch envCtxA envCtxB { tlsBase := 0#64 } { tlsBase := 0#64 }
      abA0 abB0 calleesA rawsA fnA fnB (fun out _ => onExit out) R_in R_out)
    {argsA0 argsB0 memA0 memB0} (hIn : R_in argsA0 memA0 argsB0 memB0) :
    ∃ retsA memA',
      AbiCallOk onExit entryA ctxA
        (V4CallSpec.toAbiSpec ccA stackNeedA (singletonV4Spec fnA.cc argsA0 memA0 retsA memA')) flavorA ∧
      AbiCallOk onExit entryB ctxB
        (V4CallSpec.toAbiSpec ccB stackNeedB (relOutV4Spec fnB.cc argsB0 memB0 R_out retsA memA')) flavorB := by
  have hUnif := relV4SimUniform_of_relV4Sim_noAllocas hNoA hNoB hSim
  have hEq : (fun _ : AllocaId → BitVec 64 => arm64V4Arch.logic.emp) = allocaRes fnB.allocas := by
    funext _; rw [hAllocB]; rfl
  rw [hEq] at hUnif
  exact relV4SimUniform_to_abiCallOk_pair_noTpidr hLowerA hLowerB hUnif hIn

end Arm64Bridges

/-- Post-state observation obligation matching `Equivalence.fnSideFull_of_abiCallOk`. -/
@[expose] public def V4SideObsFull (io : Equivalence.FnIO)
    (G : Equivalence.FnInputs → Arm64.Reg → Nat → List (BitVec 8))
    (R : Equivalence.FnInputs → Arm64.Reg → (w : Nat) → BitVec w)
    (FR : Equivalence.FnInputs → BitVec 5 → (w : Nat) → BitVec w)
    (s0 sf : Arm64.State) : Prop :=
  (∀ r k, (r, k) ∈ io.args → k.isOut →
    sf.mem.readBytes (s0.readReg64 r) (k.size s0) = G (Equivalence.fnInputs io s0) r (k.size s0)) ∧
  (∀ r k, (r, k) ∈ io.args → k.isReadOnly →
    sf.mem.readBytes (s0.readReg64 r) (k.size s0) = s0.mem.readBytes (s0.readReg64 r) (k.size s0)) ∧
  (∀ r w, (r, w) ∈ io.ret → (sf.readReg64 r).setWidth w = R (Equivalence.fnInputs io s0) r w) ∧
  (∀ v w, (v, w) ∈ io.fRet → (sf.vregs.read v).setWidth w = FR (Equivalence.fnInputs io s0) v w)

/-- Postcondition discharge obligation from a `V4CallSpec` into `V4SideObsFull`. -/
@[expose] public def V4PostBridgeFull (io : Equivalence.FnIO) (cc : CallConv Arm64Loc) (stackNeed : Nat)
    (G : Equivalence.FnInputs → Arm64.Reg → Nat → List (BitVec 8))
    (R : Equivalence.FnInputs → Arm64.Reg → (w : Nat) → BitVec w)
    (FR : Equivalence.FnInputs → BitVec 5 → (w : Nat) → BitVec w)
    (s0 : Arm64.State) (spec : V4CallSpec SepProp) : Prop :=
  ∀ sf h_post, sf.pc = s0.readReg64 Arm64.Reg.lr → sf.status = .Running →
    Equivalence.CalleeSavedPreserved s0 sf →
    GroundHoldsAt sf h_post
      ((V4CallSpec.toAbiSpec cc stackNeed spec).post (MachineRegs.ofState s0) (MachineRegs.ofState sf)) →
    V4SideObsFull io G R FR s0 sf

/-- End-to-end bridge from `RelV4SimUniform` + `Arm64FnLowerSoundTerm` into whole-binary
    `Equivalence.FnEquivSyms` (supporting dual symbol names, scalars, `inOutBuf`, and FP
    arguments/results) via `Equivalence.fnSideFull_of_abiCallOk` and
    `Equivalence.fnEquivSyms_of_sidesFull`, automatically discharging `SepNoStop` via
    `sepNoStop_interp`. -/
public theorem fnEquivSyms_of_relV4Sim
    {elfA elfB : List (BitVec 8)} {imgA imgB : Arm64.Process.ElfImage}
    {symA symB : String} {entryA entryB : BitVec 64} {io : Equivalence.FnIO}
    {stackA stackB stackNeedA stackNeedB : Nat} {ctxA ctxB : SepProp}
    {envCtxA envCtxB : Arm64EnvCtx} {cfgA cfgB : Arm64CallCfg} {ccA ccB : CallConv Arm64Loc}
    {calleesA : V4CalleeEval arm64V4Arch envCtxA} {rawsA : V4RawEval arm64V4Arch cfgA}
    {fnA fnB : V4Fn} {R_in R_out : List Val → MemState → List Val → MemState → Prop}
    (G : Equivalence.FnInputs → Arm64.Reg → Nat → List (BitVec 8))
    {R : Equivalence.FnInputs → Arm64.Reg → (w : Nat) → BitVec w}
    {FR : Equivalence.FnInputs → BitVec 5 → (w : Nat) → BitVec w}
    (hparseA : Arm64.Process.ElfImage.parse elfA = .ok imgA)
    (hparseB : Arm64.Process.ElfImage.parse elfB = .ok imgB)
    (hsymA : Equivalence.findSymbolAddr? imgA symA = some entryA)
    (hsymB : Equivalence.findSymbolAddr? imgB symB = some entryB)
    (hnoSvcA : Equivalence.RxNoSvc imgA) (hnoSvcB : Equivalence.RxNoSvc imgB)
    (hnoMsrA : Equivalence.RxNoMsrTpidr imgA) (hnoMsrB : Equivalence.RxNoMsrTpidr imgB)
    (hctxA : ∀ m, Equivalence.ElfCodeLoaded imgA m →
      AtomSep.memPool m (AtomSep.DslBridge.elfFrozenDom imgA) ⊢ |==> ctxA)
    (hctxB : ∀ m, Equivalence.ElfCodeLoaded imgB m →
      AtomSep.memPool m (AtomSep.DslBridge.elfFrozenDom imgB) ⊢ |==> ctxB)
    (hStackA : stackNeedA ≤ stackA) (hStackB : stackNeedB ≤ stackB)
    (hPresA : ∀ rb rb', CallConvPreserved ccA rb rb' → CalleeSavedPreservedFor .sysv rb rb')
    (hPresB : ∀ rb rb', CallConvPreserved ccB rb rb' → CalleeSavedPreservedFor .sysv rb rb')
    (hLowerA : Arm64FnLowerSoundTerm entryA ctxA envCtxA cfgA ccA stackNeedA fnA)
    (hLowerB : Arm64FnLowerSoundTerm entryB ctxB envCtxB cfgB ccB stackNeedB fnB)
    (hSim : RelV4SimUniform arm64V4Arch envCtxA envCtxB cfgA cfgB calleesA rawsA fnA fnB
      (allocaRes fnB.allocas) (fun _ _ => False) R_in R_out)
    (hSideA : ∀ s0, Equivalence.FnEntry imgA entryA io stackA s0 →
      ∃ memA0 argsB_wit memB_wit,
        R_in (readCallConvArgs ccA (MachineRegs.ofState s0)) memA0 argsB_wit memB_wit ∧
        (Equivalence.bufSep io s0 ∗ Equivalence.writableSep imgA ⊢
          |==> interp (L := arm64V4Arch.logic) memA0) ∧
        ∀ retsA memA', V4PostBridgeFull io ccA stackNeedA G R FR s0
          (singletonV4Spec fnA.cc (readCallConvArgs ccA (MachineRegs.ofState s0)) memA0 retsA memA'))
    (hSideB : ∀ s0, Equivalence.FnEntry imgB entryB io stackB s0 →
      ∃ argsA_wit memA_wit memB0,
        R_in argsA_wit memA_wit (readCallConvArgs ccB (MachineRegs.ofState s0)) memB0 ∧
        (Equivalence.bufSep io s0 ∗ Equivalence.writableSep imgB ⊢
          |==> interp (L := arm64V4Arch.logic) memB0) ∧
        ∀ retsA memA', V4PostBridgeFull io ccB stackNeedB G R FR s0
          (relOutV4Spec fnB.cc (readCallConvArgs ccB (MachineRegs.ofState s0)) memB0 R_out retsA memA')) :
    Equivalence.FnEquivSyms elfA elfB symA symB io stackA stackB := by
  refine Equivalence.fnEquivSyms_of_sidesFull G (R := R) (FR := FR) ?_ ?_
  · refine Equivalence.fnSideFull_of_abiCallOk hparseA hsymA hnoSvcA hnoMsrA hctxA fun s0 he => ?_
    obtain ⟨memA0, _, _, hIn, hPre, hPost⟩ := hSideA s0 he
    obtain ⟨retsA, memA', hOkA, _⟩ := relV4SimUniform_to_abiCallOk_pair hPresA hPresB hLowerA hLowerB hSim hIn
    refine ⟨_, hStackA, hOkA, fun _ => ?_, ?_, hPost retsA memA'⟩
    · dsimp only [V4CallSpec.toAbiSpec, singletonV4Spec]; haveI := sepNoStop_interp memA'; infer_instance
    · dsimp only [V4CallSpec.toAbiSpec, singletonV4Spec]
      exact Entails.trans hPre (AtomSep.bupd_mono (AtomSep.pure_sepConj_intro_left rfl (Entails.refl _)))
  · refine Equivalence.fnSideFull_of_abiCallOk hparseB hsymB hnoSvcB hnoMsrB hctxB fun s0 he => ?_
    obtain ⟨_, _, memB0, hIn, hPre, hPost⟩ := hSideB s0 he
    obtain ⟨retsA, memA', _, hOkB⟩ := relV4SimUniform_to_abiCallOk_pair hPresA hPresB hLowerA hLowerB hSim hIn
    refine ⟨_, hStackB, hOkB, fun _ => ?_, ?_, hPost retsA memA'⟩
    · dsimp only [V4CallSpec.toAbiSpec, relOutV4Spec]; haveI := fun m => sepNoStop_interp m; infer_instance
    · dsimp only [V4CallSpec.toAbiSpec, relOutV4Spec]
      exact Entails.trans hPre (AtomSep.bupd_mono (AtomSep.pure_sepConj_intro_left rfl (Entails.refl _)))

/-- Post-state observation obligation matching `Equivalence.fnSide_of_abiCallOk`. -/
@[expose] public def V4SideObs (io : Equivalence.FnIO)
    (G : List (List (BitVec 8)) → Arm64.Reg → Nat → List (BitVec 8))
    (R : List (List (BitVec 8)) → Arm64.Reg → (w : Nat) → BitVec w)
    (s0 sf : Arm64.State) : Prop :=
  (∀ r k, (r, k) ∈ io.args → k.isOut →
    sf.mem.readBytes (s0.readReg64 r) (k.size s0) = G (Equivalence.inBufs io s0) r (k.size s0)) ∧
  (∀ r k, (r, k) ∈ io.args → k.isReadOnly →
    sf.mem.readBytes (s0.readReg64 r) (k.size s0) = s0.mem.readBytes (s0.readReg64 r) (k.size s0)) ∧
  (∀ r w, (r, w) ∈ io.ret → (sf.readReg64 r).setWidth w = R (Equivalence.inBufs io s0) r w)

/-- Postcondition discharge obligation from a `V4CallSpec` into `V4SideObs`. -/
@[expose] public def V4PostBridge (io : Equivalence.FnIO) (cc : CallConv Arm64Loc) (stackNeed : Nat)
    (G : List (List (BitVec 8)) → Arm64.Reg → Nat → List (BitVec 8))
    (R : List (List (BitVec 8)) → Arm64.Reg → (w : Nat) → BitVec w)
    (s0 : Arm64.State) (spec : V4CallSpec SepProp) : Prop :=
  ∀ sf h_post, sf.pc = s0.readReg64 Arm64.Reg.lr → sf.status = .Running →
    Equivalence.CalleeSavedPreserved s0 sf →
    GroundHoldsAt sf h_post
      ((V4CallSpec.toAbiSpec cc stackNeed spec).post (MachineRegs.ofState s0) (MachineRegs.ofState sf)) →
    V4SideObs io G R s0 sf

/-- Single-symbol, buffer-indexed specialization of `fnEquivSyms_of_relV4Sim` (for interfaces
    with `io.fRet = []`). -/
public theorem fnEquiv_of_relV4Sim
    {elfA elfB : List (BitVec 8)} {imgA imgB : Arm64.Process.ElfImage}
    {sym : String} {entryA entryB : BitVec 64} {io : Equivalence.FnIO}
    {stackA stackB stackNeedA stackNeedB : Nat} {ctxA ctxB : SepProp}
    {envCtxA envCtxB : Arm64EnvCtx} {cfgA cfgB : Arm64CallCfg} {ccA ccB : CallConv Arm64Loc}
    {calleesA : V4CalleeEval arm64V4Arch envCtxA} {rawsA : V4RawEval arm64V4Arch cfgA}
    {fnA fnB : V4Fn} {R_in R_out : List Val → MemState → List Val → MemState → Prop}
    (G : List (List (BitVec 8)) → Arm64.Reg → Nat → List (BitVec 8))
    {R : List (List (BitVec 8)) → Arm64.Reg → (w : Nat) → BitVec w}
    (hparseA : Arm64.Process.ElfImage.parse elfA = .ok imgA)
    (hparseB : Arm64.Process.ElfImage.parse elfB = .ok imgB)
    (hsymA : Equivalence.findSymbolAddr? imgA sym = some entryA)
    (hsymB : Equivalence.findSymbolAddr? imgB sym = some entryB)
    (hnoSvcA : Equivalence.RxNoSvc imgA) (hnoSvcB : Equivalence.RxNoSvc imgB)
    (hnoMsrA : Equivalence.RxNoMsrTpidr imgA) (hnoMsrB : Equivalence.RxNoMsrTpidr imgB)
    (hctxA : ∀ m, Equivalence.ElfCodeLoaded imgA m →
      AtomSep.memPool m (AtomSep.DslBridge.elfFrozenDom imgA) ⊢ |==> ctxA)
    (hctxB : ∀ m, Equivalence.ElfCodeLoaded imgB m →
      AtomSep.memPool m (AtomSep.DslBridge.elfFrozenDom imgB) ⊢ |==> ctxB)
    (hStackA : stackNeedA ≤ stackA) (hStackB : stackNeedB ≤ stackB)
    (hPresA : ∀ rb rb', CallConvPreserved ccA rb rb' → CalleeSavedPreservedFor .sysv rb rb')
    (hPresB : ∀ rb rb', CallConvPreserved ccB rb rb' → CalleeSavedPreservedFor .sysv rb rb')
    (hLowerA : Arm64FnLowerSoundTerm entryA ctxA envCtxA cfgA ccA stackNeedA fnA)
    (hLowerB : Arm64FnLowerSoundTerm entryB ctxB envCtxB cfgB ccB stackNeedB fnB)
    (hSim : RelV4SimUniform arm64V4Arch envCtxA envCtxB cfgA cfgB calleesA rawsA fnA fnB
      (allocaRes fnB.allocas) (fun _ _ => False) R_in R_out)
    (hSideA : ∀ s0, Equivalence.FnEntry imgA entryA io stackA s0 →
      ∃ memA0 argsB_wit memB_wit,
        R_in (readCallConvArgs ccA (MachineRegs.ofState s0)) memA0 argsB_wit memB_wit ∧
        (Equivalence.bufSep io s0 ∗ Equivalence.writableSep imgA ⊢
          |==> interp (L := arm64V4Arch.logic) memA0) ∧
        ∀ retsA memA', V4PostBridge io ccA stackNeedA G R s0
          (singletonV4Spec fnA.cc (readCallConvArgs ccA (MachineRegs.ofState s0)) memA0 retsA memA'))
    (hSideB : ∀ s0, Equivalence.FnEntry imgB entryB io stackB s0 →
      ∃ argsA_wit memA_wit memB0,
        R_in argsA_wit memA_wit (readCallConvArgs ccB (MachineRegs.ofState s0)) memB0 ∧
        (Equivalence.bufSep io s0 ∗ Equivalence.writableSep imgB ⊢
          |==> interp (L := arm64V4Arch.logic) memB0) ∧
        ∀ retsA memA', V4PostBridge io ccB stackNeedB G R s0
          (relOutV4Spec fnB.cc (readCallConvArgs ccB (MachineRegs.ofState s0)) memB0 R_out retsA memA'))
    (hfRet : io.fRet = [] := by rfl) :
    Equivalence.FnEquiv elfA elfB sym io stackA stackB :=
  fnEquivSyms_of_relV4Sim (fun inp => G inp.bufs) (R := fun inp => R inp.bufs)
    (FR := fun _ _ w => 0#w)
    hparseA hparseB hsymA hsymB hnoSvcA hnoSvcB hnoMsrA hnoMsrB hctxA hctxB
    hStackA hStackB hPresA hPresB hLowerA hLowerB hSim
    (fun s0 he =>
      let ⟨memA0, argsB_wit, memB_wit, hIn, hPre, hPost⟩ := hSideA s0 he
      ⟨memA0, argsB_wit, memB_wit, hIn, hPre, fun retsA memA' sf hp hpc hrun hcs hhold =>
        let ⟨ho, hi, hv⟩ := hPost retsA memA' sf hp hpc hrun hcs hhold
        ⟨ho, hi, hv, fun v w hm => by simp [hfRet] at hm⟩⟩)
    (fun s0 he =>
      let ⟨argsA_wit, memA_wit, memB0, hIn, hPre, hPost⟩ := hSideB s0 he
      ⟨argsA_wit, memA_wit, memB0, hIn, hPre, fun retsA memA' sf hp hpc hrun hcs hhold =>
        let ⟨ho, hi, hv⟩ := hPost retsA memA' sf hp hpc hrun hcs hhold
        ⟨ho, hi, hv, fun v w hm => by simp [hfRet] at hm⟩⟩)

end Equivalence.Proofs
