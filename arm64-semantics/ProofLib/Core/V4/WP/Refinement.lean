/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.Core.IR
public import ProofLib.Core.V4.Core.CallConv
public import AsmCore.Linux.Effects
public import AsmCore.Process.Types
public import ProofLib.IPM.Core

/-!
# ProofLib V4 Weakest Precondition & Function Refinement (`ProofLib.Core.V4.WP.Refinement`)

- **Layer / Role**: ISA-agnostic verification core (`prooflib-core`, `Role::Proof`, zero target-ISA
  imports).
- **Contract Version**: `4.0.0` (frozen clean-slate V4 WP and L1+ refinement contract).
- **Design**:
  1. **Architecture carrier (`V4Arch`, `V4CallSpec`)**: plain structure (not a typeclass) combining
     an `AtomSep.IPM.IpmLogic Prop_` carrier with ISA-provided call tables, pure-island tables,
     syscall WP, LL/SC exclusive fuel, and constant-time leakage hooks (`emitLeak`, `ditInv`) that
     collapse definitionally/equationally to `emp` when `LeakModel.erased`.
  2. **Total structural WP (`wpOp`, `wpOps`, `wpTerm`, `wpBlockFuel`, `wpFn`)**: covers every V4
     operation and terminator cleanly with zero `partial` definitions, zero leakage overhead on
     non-division pure ops or in `.erased` mode, and universal step-indexed block fuel.
  3. **Compositional refinement (`FnRefines`)**: persistent-context WP refinement from a higher-level
     function `fnHi` to a lower-level function `fnLo`, closed under reflexivity, transitivity,
     context weakening, and block/op-level equivalence rewrites in both `.erased` and `.traced`
     modes.
-/

set_option autoImplicit false

public section

namespace ProofLib.V4

open AtomSep
open AtomSep.IPM

/-! ## 1. Call Specifications & Plain Architecture Carrier (`V4CallSpec`, `V4Arch`) -/

/-- Function call specification over V4 runtime values (`List Val` arguments and returns). -/
structure V4CallSpec (Prop_ : Type) where
  /-- Calling convention governing argument/return passing and callee-saved locations. -/
  cc : CallConvId
  /-- Separation-logic precondition parameterized by incoming argument values. -/
  pre : List Val → Prop_
  /-- Separation-logic postcondition parameterized by `(argVals, retVals)`. -/
  post : List Val → List Val → Prop_

/-- Plain architecture carrier supplying the separation-logic algebra, symbol/call environment,
    pure-island semantics, syscall WP, LL/SC fuel, and constant-time leakage hooks for V4 WP. -/
structure V4Arch (Prop_ : Type) where
  /-- Architecture-neutral separation-logic algebra. -/
  logic : AtomSep.IPM.IpmLogic Prop_
  /-- Architectural division-width tag for `AsmCore.Effect`. -/
  DivW : Type
  /-- Static symbol and call-specification environment context. -/
  EnvCtx : Type
  /-- Per-call configuration context (e.g., TLS base and runtime parameters). -/
  CallCfg : Type
  /-- Architectural register/location identifier type. -/
  Loc : Type
  /-- Thread-local storage base address read by `CorePureOp.tlsBase`. -/
  tlsBase : CallCfg → BitVec 64
  /-- Resolve an interned `SymId` to its virtual address in `EnvCtx`. -/
  symAddr : EnvCtx → SymId → BitVec 64
  /-- Direct symbol call lookup binding `(sym, cc)` to a verified `V4CallSpec`. -/
  hasCall : EnvCtx → SymId → CallConvId → V4CallSpec Prop_ → Prop
  /-- Indirect function-pointer call lookup binding `(targetAddr, cc)` to a verified `V4CallSpec`. -/
  hasCallInd : EnvCtx → BitVec 64 → CallConvId → V4CallSpec Prop_ → Prop
  /-- Static metadata table for pure ISA islands (`Op.isaRaw`). -/
  rawTable : RawId → Option (RawEffect × RawTiming × List Ty)
  /-- Pure input-output relation for `Op.isaRaw`. -/
  rawRel : CallCfg → RawId → List Val → List Val → Prop
  /-- Emit one constant-time leakage observation under `LeakModel`. -/
  emitLeak : LeakModel → LeakEvent → Prop_
  /-- In `.erased` mode, every leakage observation collapses to `emp`. -/
  emitLeak_erased : ∀ ev, emitLeak .erased ev = logic.emp
  /-- Hardware data-independent timing invariant (active in `.traced` mode). -/
  ditInv : LeakModel → Prop_
  /-- In `.erased` mode, the DIT invariant collapses to `emp`. -/
  ditInv_erased : ditInv .erased = logic.emp
  /-- The DIT invariant is persistent in every leakage mode. -/
  ditInv_pers : ∀ lm, logic.Persistent (ditInv lm)
  /-- `Nat`-indexed LL/SC exclusive-store fuel consumed/decremented by `Op.storeExcl`. -/
  exclFuel : Nat → Prop_
  /-- Weakest precondition for a whitelisted Linux syscall (`Op.syscall`). -/
  wpSyscall :
    LeakModel → CallCfg →
      (AsmCore.Process.ProcessOutcome → List (AsmCore.Effect DivW) → Prop) →
      BitVec 64 → List Val → (Val → Prop_) → Prop_
  /-- Monotonicity of `wpSyscall` in both the process-exit predicate and return continuation. -/
  wpSyscall_mono : ∀ lm cfg onExit1 onExit2 nr args k1 k2,
    (∀ o tr, onExit1 o tr → onExit2 o tr) →
    (∀ v, logic.Entails (k1 v) (k2 v)) →
    logic.Entails (wpSyscall lm cfg onExit1 nr args k1) (wpSyscall lm cfg onExit2 nr args k2)

/-! ## 2. Pure Helpers for WP Evaluation -/

/-- Whether a `CorePureOp` is a variable-latency integer division or remainder operator. -/
@[expose, reducible] def CorePureOp.isDiv : CorePureOp → Bool
  | .bin bop _ => bop.isDiv
  | _ => false

/-- Extract an unsigned natural index from a runtime value (used for `Term.switch` scrutinees). -/
@[expose] def Val.asNat : Val → Nat
  | .int _ v => v.toNat
  | .v128 v => v.toNat
  | .bool b => if b then 1 else 0

/-- Bitvector evaluation of an atomic read-modify-write operator `op`. -/
@[expose] def evalRmwBv {n : Nat} (op : RmwOp) (old v : BitVec n) : BitVec n :=
  match op with
  | .xchg => v
  | .add => old + v
  | .sub => old - v
  | .and => old &&& v
  | .or => old ||| v
  | .xor => old ^^^ v
  | .umax => if old.ult v then v else old
  | .umin => if old.ult v then old else v
  | .smax => if old.slt v then v else old
  | .smin => if old.slt v then old else v

/-- Runtime-value evaluation of an atomic read-modify-write operator at memory width `w`. -/
@[expose] def evalRmwVal (op : RmwOp) (w : MemW) (old v : Val) : Val :=
  match w with
  | .w8 => .int .w8 (evalRmwBv op (old.asInt .w8) (v.asInt .w8))
  | .w16 => .int .w16 (evalRmwBv op (old.asInt .w16) (v.asInt .w16))
  | .w32 => .int .w32 (evalRmwBv op (old.asInt .w32) (v.asInt .w32))
  | .w64 => .int .w64 (evalRmwBv op old.as64 v.as64)
  | .w128 => .v128 (evalRmwBv op old.as128 v.as128)

/-- Exclusive writable ownership of `n` bytes at `a`: either uninitialized (`ptsToUninit`) or full
    initialized ownership (`ptsTo a .full oldBs`) of length `n`. -/
@[expose] def wpWritable {Prop_ : Type} (L : AtomSep.IPM.IpmLogic Prop_)
    (a : BitVec 64) (n : Nat) : Prop_ :=
  L.sepOr (L.ptsToUninit a n)
    (L.sepExistsT fun oldBs : List (BitVec 8) =>
      L.sepConj (L.pure (oldBs.length = n)) (L.ptsTo a .full oldBs))

/-! ## 3. Weakest Precondition (`wpOp`, `wpOps`, `wpTerm`, `wpBlockFuel`, `wpFn`) -/

/-- Weakest precondition for a single V4 IR operation `op` in SSA environment `env` with
    continuation `k`. -/
@[expose] def wpOp {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (op : Op) (env : List Val) (k : List Val → Prop_) : Prop_ :=
  let L := A.logic
  match op with
  | .pure pop args =>
      let argVals := envGetList env args
      let v := evalCorePureOp (A.symAddr envCtx) ab (A.tlsBase cfg) pop argVals
      match pop with
      | .bin bop w =>
          if bop.isDiv then
            let a64 := ((argAt argVals 0).asInt w).zeroExtend 64
            let b64 := ((argAt argVals 1).asInt w).zeroExtend 64
            L.sepConj (A.emitLeak lm (.divOp w bop.isSignedDiv a64 b64)) (k (v :: env))
          else
            k (v :: env)
      | _ => k (v :: env)
  | .undef ty =>
      L.sepForallT fun v : Val => L.sepImp (L.pure (v.ty = ty)) (k (v :: env))
  | .assert cond =>
      L.sepConj (L.pure ((envGet env cond).asBool = true)) (k env)
  | .load w addr =>
      let a := (envGet env addr).as64
      L.sepConj (A.emitLeak lm (.memRead a w))
        (L.sepOr
          (L.sepExistsT fun dq : AtomSep.Dfrac =>
            L.sepExistsT fun bs : List (BitVec 8) =>
              L.sepConj (L.pure (bs.length = w.bytes))
                (L.sepConj (L.ptsTo a dq bs)
                  (L.sepImp (L.ptsTo a dq bs) (k (Val.decodeLE w bs :: env)))))
          (L.sepConj (L.ptsToUninit a w.bytes)
            (L.sepForallT fun bs : List (BitVec 8) =>
              L.sepImp (L.pure (bs.length = w.bytes))
                (L.sepImp (L.ptsTo a .full bs) (k (Val.decodeLE w bs :: env))))))
  | .store w addr val =>
      let a := (envGet env addr).as64
      let v := envGet env val
      L.sepConj (A.emitLeak lm (.memWrite a w))
        (L.bupd (L.sepConj (wpWritable L a w.bytes)
          (L.sepImp (L.ptsTo a .full (Val.encodeLE w v)) (k env))))
  | .loadAtm w _ord addr =>
      let a := (envGet env addr).as64
      L.sepConj (A.emitLeak lm (.memRead a w))
        (L.sepExistsT fun dq : AtomSep.Dfrac =>
          L.sepExistsT fun bs : List (BitVec 8) =>
            L.sepConj (L.pure (bs.length = w.bytes))
              (L.sepConj (L.ptsTo a dq bs)
                (L.sepImp (L.ptsTo a dq bs) (k (Val.decodeLE w bs :: env)))))
  | .storeAtm w _ord addr val =>
      let a := (envGet env addr).as64
      let v := envGet env val
      L.sepConj (A.emitLeak lm (.memWrite a w))
        (L.bupd (L.sepConj (wpWritable L a w.bytes)
          (L.sepImp (L.ptsTo a .full (Val.encodeLE w v)) (k env))))
  | .rmwAtm rop w _ord addr val =>
      let a := (envGet env addr).as64
      let v := envGet env val
      L.sepConj (A.emitLeak lm (.memRead a w))
        (L.sepConj (A.emitLeak lm (.memWrite a w))
          (L.sepExistsT fun bs : List (BitVec 8) =>
            let old := Val.decodeLE w bs
            let next := evalRmwVal rop w old v
            L.sepConj (L.pure (bs.length = w.bytes))
              (L.sepConj (L.ptsTo a .full bs)
                (L.sepImp (L.ptsTo a .full (Val.encodeLE w next)) (k (old :: env))))))
  | .casAtm w _ordSucc _ordFail addr expected desired =>
      let a := (envGet env addr).as64
      let exp := envGet env expected
      let des := envGet env desired
      L.sepConj (A.emitLeak lm (.memRead a w))
        (L.sepExistsT fun bs : List (BitVec 8) =>
          let old := Val.decodeLE w bs
          let matched := decide (old = exp)
          let newBs := if matched then Val.encodeLE w des else bs
          let writeLeak := if matched then A.emitLeak lm (.memWrite a w) else L.emp
          L.sepConj (L.pure (bs.length = w.bytes))
            (L.sepConj writeLeak
              (L.sepConj (L.ptsTo a .full bs)
                (L.sepImp (L.ptsTo a .full newBs) (k (old :: env))))))
  | .storeExcl w _ord addr val =>
      let a := (envGet env addr).as64
      let v := envGet env val
      L.sepExistsT fun fuel : Nat =>
        L.sepConj (A.exclFuel fuel)
          (L.sepConj (A.emitLeak lm (.memWrite a w))
            (L.sepOr
              (L.sepConj (L.ptsToUninit a w.bytes)
                (L.sepForallT fun succeeded : Bool =>
                  if succeeded then
                    L.sepImp (L.ptsTo a .full (Val.encodeLE w v)) (k (.bool true :: env))
                  else
                    L.sepImp (L.pure (0 < fuel))
                      (L.sepImp (A.exclFuel (fuel - 1))
                        (L.sepImp (L.ptsToUninit a w.bytes) (k (.bool false :: env))))))
              (L.sepExistsT fun oldBs : List (BitVec 8) =>
                L.sepConj (L.pure (oldBs.length = w.bytes))
                  (L.sepConj (L.ptsTo a .full oldBs)
                    (L.sepForallT fun succeeded : Bool =>
                      if succeeded then
                        L.sepImp (L.ptsTo a .full (Val.encodeLE w v)) (k (.bool true :: env))
                      else
                        L.sepImp (L.pure (0 < fuel))
                          (L.sepImp (A.exclFuel (fuel - 1))
                            (L.sepImp (L.ptsTo a .full oldBs) (k (.bool false :: env)))))))))
  | .call sym cc args =>
      let argVals := envGetList env args
      L.sepExistsT fun spec : V4CallSpec Prop_ =>
        L.sepConj (L.pure (A.hasCall envCtx sym cc spec))
          (L.sepConj (spec.pre argVals)
            (L.sepForallT fun retVals : List Val =>
              L.sepImp (spec.post argVals retVals) (k (retVals.reverse ++ env))))
  | .callInd target cc args =>
      let tgt := (envGet env target).as64
      let argVals := envGetList env args
      L.sepConj (A.emitLeak lm (.indTarget tgt))
        (L.sepExistsT fun spec : V4CallSpec Prop_ =>
          L.sepConj (L.pure (A.hasCallInd envCtx tgt cc spec))
            (L.sepConj (spec.pre argVals)
              (L.sepForallT fun retVals : List Val =>
                L.sepImp (spec.post argVals retVals) (k (retVals.reverse ++ env)))))
  | .syscall nr args =>
      let nr64 := (envGet env nr).as64
      let argVals := envGetList env args
      let arg64s := argVals.map Val.as64
      L.sepConj (A.emitLeak lm (.syscallObs nr64 arg64s))
        (A.wpSyscall lm cfg onExit nr64 argVals (fun r => k (r :: env)))
  | .isaRaw id args =>
      let argVals := envGetList env args
      match A.rawTable id with
      | none => L.pure False
      | some (_eff, timing, retTys) =>
          let leak :=
            match timing with
            | .ditSafe => L.emp
            | .leakInputs => A.emitLeak lm (.rawInputs id argVals)
            | .varTime => A.emitLeak lm (.rawVarTime id)
          L.sepConj leak
            (L.sepForallT fun outs : List Val =>
              L.sepImp
                (L.pure (A.rawRel cfg id argVals outs ∧ outs.length = retTys.length))
                (k (outs.reverse ++ env)))

/-- Weakest precondition for a list of operations executed sequentially in SSA environment `env`. -/
@[expose] def wpOps {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (ops : List Op) (env : List Val) (k : List Val → Prop_) : Prop_ :=
  match ops with
  | [] => k env
  | op :: rest =>
      wpOp A lm envCtx cfg ab onExit op env fun env' =>
        wpOps A lm envCtx cfg ab onExit rest env' k

/-- Weakest precondition for a basic-block terminator `t` in block `blkId`. -/
@[expose] def wpTerm {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (blkId : BlockId)
    (jump : BlockId → List Val → Prop_)
    (post tailPost : List Val → Prop_)
    (t : Term) (env : List Val) : Prop_ :=
  let L := A.logic
  match t with
  | .br target args =>
      jump target (envGetList env args)
  | .condBr cond thenBlk thenArgs elseBlk elseArgs =>
      let taken := (envGet env cond).asBool
      L.sepConj (A.emitLeak lm (.branch blkId taken))
        (if taken then
          jump thenBlk (envGetList env thenArgs)
        else
          jump elseBlk (envGetList env elseArgs))
  | .switch scrut arms defTgt =>
      let idx := (envGet env scrut).asNat
      match arms[idx]? with
      | some (tgt, args) =>
          L.sepConj (A.emitLeak lm (.switchArm blkId idx)) (jump tgt (envGetList env args))
      | none =>
          match defTgt with
          | some (tgt, args) =>
              L.sepConj (A.emitLeak lm (.switchArm blkId idx)) (jump tgt (envGetList env args))
          | none => L.pure False
  | .ret vals =>
      post (envGetList env vals)
  | .tailCall sym cc args =>
      let argVals := envGetList env args
      L.sepExistsT fun spec : V4CallSpec Prop_ =>
        L.sepConj (L.pure (A.hasCall envCtx sym cc spec))
          (L.sepConj (spec.pre argVals)
            (L.sepForallT fun retVals : List Val =>
              L.sepImp (spec.post argVals retVals) (tailPost retVals)))
  | .tailCallInd target cc args =>
      let tgt := (envGet env target).as64
      let argVals := envGetList env args
      L.sepConj (A.emitLeak lm (.indTarget tgt))
        (L.sepExistsT fun spec : V4CallSpec Prop_ =>
          L.sepConj (L.pure (A.hasCallInd envCtx tgt cc spec))
            (L.sepConj (spec.pre argVals)
              (L.sepForallT fun retVals : List Val =>
                L.sepImp (spec.post argVals retVals) (tailPost retVals))))
  | .unreachable =>
      L.pure False

/-- Step-indexed weakest precondition executing `fn` from `(blkId, args)` for up to `fuel` basic
    block transitions. -/
@[expose] def wpBlockFuel {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop) :
    Nat → BlockId → List Val → Prop_
  | 0, _, _ => A.logic.emp
  | fuel + 1, blkId, args =>
      match fn.blocks[blkId]? with
      | none => A.logic.pure False
      | some blk =>
          A.logic.sepConj (A.emitLeak lm (.blockEntry blkId))
            (wpOps A lm envCtx cfg ab onExit blk.ops args.reverse fun env' =>
              wpTerm A lm envCtx blkId
                (wpBlockFuel A lm envCtx cfg fn ab post tailPost onExit fuel)
                post tailPost blk.term env')

/-- Whole-function weakest precondition binding `entryArgs` to `fn.entry` universally across all
    block-transition fuel budgets. -/
@[expose] def wpFn {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (entryArgs : List Val) : Prop_ :=
  A.logic.sepForallT fun fuel : Nat =>
    wpBlockFuel A lm envCtx cfg fn ab post tailPost onExit fuel fn.entry entryArgs

/-- One basic-block transition step of `fn` from `(blkId, args)`, delegating successor jumps to
    `jump`. -/
@[expose] def wpBlockStep {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (jump : BlockId → List Val → Prop_)
    (blkId : BlockId) (args : List Val) : Prop_ :=
  match fn.blocks[blkId]? with
  | none => A.logic.pure False
  | some blk =>
      A.logic.sepConj (A.emitLeak lm (.blockEntry blkId))
        (wpOps A lm envCtx cfg ab onExit blk.ops args.reverse fun env' =>
          wpTerm A lm envCtx blkId jump post tailPost blk.term env')

/-- Total-correctness least-fixed-point weakest precondition executing `fn` from `(blkId, args)`
    without fuel exhaustion (defined via Knaster-Tarski over `wpBlockStep`). -/
@[expose] def wpBlockTerm {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (blkId : BlockId) (args : List Val) : Prop_ :=
  A.logic.sepForallT fun (Φ : BlockId → List Val → Prop_) =>
    A.logic.sepImp
      (A.logic.pure (∀ b vs,
        A.logic.Entails
          (wpBlockStep A lm envCtx cfg fn ab post tailPost onExit Φ b vs)
          (Φ b vs)))
      (Φ blkId args)

/-- Whole-function total-correctness weakest precondition binding `entryArgs` to `fn.entry`. -/
@[expose] def wpFnTerm {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (entryArgs : List Val) : Prop_ :=
  wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit fn.entry entryArgs

/-- Partial-correctness greatest-fixed-point weakest precondition executing `fn` from `(blkId, args)`
    with unbounded cyclic loops (defined via Knaster-Tarski GFP over `wpBlockStep`). -/
@[expose] def wpBlockPartial {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (blkId : BlockId) (args : List Val) : Prop_ :=
  A.logic.sepExistsT fun (I : BlockId → List Val → Prop_) =>
    A.logic.sepConj
      (A.logic.pure (∀ b vs,
        A.logic.Entails (I b vs)
          (wpBlockStep A lm envCtx cfg fn ab post tailPost onExit I b vs)))
      (I blkId args)

/-- Whole-function partial-correctness weakest precondition binding `entryArgs` to `fn.entry`. -/
@[expose] def wpFnPartial {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (entryArgs : List Val) : Prop_ :=
  wpBlockPartial A lm envCtx cfg fn ab post tailPost onExit fn.entry entryArgs

/-! ## 4. Function Refinement (`FnRefines`, `FnRefinesTerm`, `FnRefinesPartial`) -/

set_option linter.unusedVariables false in
/-- Persistent-context WP refinement from `fnHi` to `fnLo` under leakage mode `lm`. -/
@[expose] def FnRefines {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel) (ctx : Prop_)
    (hPers : A.logic.Persistent ctx) (fnHi fnLo : V4Fn) : Prop :=
  ∀ (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (entryArgs : List Val),
    A.logic.Entails
      (A.logic.sepConj (A.logic.pers ctx)
        (wpFn A lm envCtx cfg fnHi ab post tailPost onExit entryArgs))
      (wpFn A lm envCtx cfg fnLo ab post tailPost onExit entryArgs)

set_option linter.unusedVariables false in
/-- Persistent-context total-correctness WP refinement (`wpFnTerm`) from `fnHi` to `fnLo` under
    leakage mode `lm`. -/
@[expose] def FnRefinesTerm {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel) (ctx : Prop_)
    (hPers : A.logic.Persistent ctx) (fnHi fnLo : V4Fn) : Prop :=
  ∀ (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (entryArgs : List Val),
    A.logic.Entails
      (A.logic.sepConj (A.logic.pers ctx)
        (wpFnTerm A lm envCtx cfg fnHi ab post tailPost onExit entryArgs))
      (wpFnTerm A lm envCtx cfg fnLo ab post tailPost onExit entryArgs)

set_option linter.unusedVariables false in
/-- Persistent-context partial-correctness WP refinement (`wpFnPartial`) from `fnHi` to `fnLo`
    under leakage mode `lm`. -/
@[expose] def FnRefinesPartial {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel) (ctx : Prop_)
    (hPers : A.logic.Persistent ctx) (fnHi fnLo : V4Fn) : Prop :=
  ∀ (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (entryArgs : List Val),
    A.logic.Entails
      (A.logic.sepConj (A.logic.pers ctx)
        (wpFnPartial A lm envCtx cfg fnHi ab post tailPost onExit entryArgs))
      (wpFnPartial A lm envCtx cfg fnLo ab post tailPost onExit entryArgs)

/-! ## 5. Private Separation-Logic Monotonicity Helpers -/

private theorem sepExistsT_mono {Prop_ α : Type} (L : AtomSep.IPM.IpmLogic Prop_)
    {Φ Ψ : α → Prop_} (h : ∀ x, L.Entails (Φ x) (Ψ x)) :
    L.Entails (L.sepExistsT Φ) (L.sepExistsT Ψ) :=
  L.sepExistsT_elim fun x => L.entails_trans (h x) (L.sepExistsT_intro Ψ x)

private theorem sepForallT_mono {Prop_ α : Type} (L : AtomSep.IPM.IpmLogic Prop_)
    {Φ Ψ : α → Prop_} (h : ∀ x, L.Entails (Φ x) (Ψ x)) :
    L.Entails (L.sepForallT Φ) (L.sepForallT Ψ) :=
  L.sepForallT_intro fun x => L.entails_trans (L.sepForallT_elim Φ x) (h x)

private theorem sepOr_mono {Prop_ : Type} (L : AtomSep.IPM.IpmLogic Prop_)
    {P1 P2 Q1 Q2 : Prop_} (hp : L.Entails P1 P2) (hq : L.Entails Q1 Q2) :
    L.Entails (L.sepOr P1 Q1) (L.sepOr P2 Q2) :=
  L.sepOr_elim
    (L.entails_trans hp (L.sepOr_intro_left P2 Q2))
    (L.entails_trans hq (L.sepOr_intro_right P2 Q2))

/-! ## 6. Core WP & Refinement Metatheorems -/

/-- `wpOp` is monotone in `onExit` and the continuation `k`. -/
theorem wpOp_mono {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    {onExit1 onExit2 : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    (hExit : ∀ o tr, onExit1 o tr → onExit2 o tr)
    (op : Op) (env : List Val) {k1 k2 : List Val → Prop_}
    (hk : ∀ env', A.logic.Entails (k1 env') (k2 env')) :
    A.logic.Entails
      (wpOp A lm envCtx cfg ab onExit1 op env k1)
      (wpOp A lm envCtx cfg ab onExit2 op env k2) := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  cases op with
  | pure pop args =>
      simp only [wpOp]
      cases pop with
      | bin bop w =>
          simp only
          split
          · exact IpmLogic.sepConj_mono_right _ (hk _)
          · exact hk _
      | _ => exact hk _
  | undef ty =>
      simp only [wpOp]
      exact sepForallT_mono A.logic fun v =>
        IpmLogic.sepImp_mono (A.logic.entails_refl _) (hk _)
  | assert cond =>
      simp only [wpOp]
      exact IpmLogic.sepConj_mono_right _ (hk _)
  | load w addr =>
      simp only [wpOp]
      refine IpmLogic.sepConj_mono_right _ (sepOr_mono A.logic ?_ ?_)
      · refine sepExistsT_mono A.logic fun dq =>
          sepExistsT_mono A.logic fun bs =>
            IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _ ?_)
        exact IpmLogic.sepImp_mono (A.logic.entails_refl _) (hk _)
      · refine IpmLogic.sepConj_mono_right _ (sepForallT_mono A.logic fun bs => ?_)
        exact IpmLogic.sepImp_mono (A.logic.entails_refl _)
          (IpmLogic.sepImp_mono (A.logic.entails_refl _) (hk _))
  | store w addr val =>
      simp only [wpOp]
      refine IpmLogic.sepConj_mono_right _ (A.logic.bupd_mono (IpmLogic.sepConj_mono_right _ ?_))
      exact IpmLogic.sepImp_mono (A.logic.entails_refl _) (hk _)
  | loadAtm w ord addr =>
      simp only [wpOp]
      refine IpmLogic.sepConj_mono_right _ (sepExistsT_mono A.logic fun dq =>
        sepExistsT_mono A.logic fun bs =>
          IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _ ?_))
      exact IpmLogic.sepImp_mono (A.logic.entails_refl _) (hk _)
  | storeAtm w ord addr val =>
      simp only [wpOp]
      refine IpmLogic.sepConj_mono_right _ (A.logic.bupd_mono (IpmLogic.sepConj_mono_right _ ?_))
      exact IpmLogic.sepImp_mono (A.logic.entails_refl _) (hk _)
  | rmwAtm rop w ord addr val =>
      simp only [wpOp]
      refine IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _
        (sepExistsT_mono A.logic fun bs =>
          IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _ ?_)))
      exact IpmLogic.sepImp_mono (A.logic.entails_refl _) (hk _)
  | casAtm w ordSucc ordFail addr expected desired =>
      simp only [wpOp]
      refine IpmLogic.sepConj_mono_right _ (sepExistsT_mono A.logic fun bs =>
        IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _
          (IpmLogic.sepConj_mono_right _ ?_)))
      exact IpmLogic.sepImp_mono (A.logic.entails_refl _) (hk _)
  | storeExcl w ord addr val =>
      simp only [wpOp]
      refine sepExistsT_mono A.logic fun fuel =>
        IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _ (sepOr_mono A.logic ?_ ?_))
      · refine IpmLogic.sepConj_mono_right _ (sepForallT_mono A.logic fun succeeded => ?_)
        cases succeeded
        · exact IpmLogic.sepImp_mono (A.logic.entails_refl _)
            (IpmLogic.sepImp_mono (A.logic.entails_refl _)
              (IpmLogic.sepImp_mono (A.logic.entails_refl _) (hk _)))
        · exact IpmLogic.sepImp_mono (A.logic.entails_refl _) (hk _)
      · refine sepExistsT_mono A.logic fun oldBs =>
          IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _
            (sepForallT_mono A.logic fun succeeded => ?_))
        cases succeeded
        · exact IpmLogic.sepImp_mono (A.logic.entails_refl _)
            (IpmLogic.sepImp_mono (A.logic.entails_refl _)
              (IpmLogic.sepImp_mono (A.logic.entails_refl _) (hk _)))
        · exact IpmLogic.sepImp_mono (A.logic.entails_refl _) (hk _)
  | call sym cc args =>
      simp only [wpOp]
      refine sepExistsT_mono A.logic fun spec =>
        IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _
          (sepForallT_mono A.logic fun retVals => ?_))
      exact IpmLogic.sepImp_mono (A.logic.entails_refl _) (hk _)
  | callInd target cc args =>
      simp only [wpOp]
      refine IpmLogic.sepConj_mono_right _ (sepExistsT_mono A.logic fun spec =>
        IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _
          (sepForallT_mono A.logic fun retVals => ?_)))
      exact IpmLogic.sepImp_mono (A.logic.entails_refl _) (hk _)
  | syscall nr args =>
      simp only [wpOp]
      refine IpmLogic.sepConj_mono_right _ ?_
      exact A.wpSyscall_mono lm cfg onExit1 onExit2 _ _ _ _ hExit (fun r => hk (r :: env))
  | isaRaw id args =>
      simp only [wpOp]
      cases hTab : A.rawTable id with
      | none => exact A.logic.entails_refl _
      | some entry =>
          rcases entry with ⟨eff, timing, retTys⟩
          refine IpmLogic.sepConj_mono_right _ (sepForallT_mono A.logic fun outs => ?_)
          exact IpmLogic.sepImp_mono (A.logic.entails_refl _) (hk _)

/-- `wpOps` is monotone in `onExit` and the continuation `k`. -/
theorem wpOps_mono {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    {onExit1 onExit2 : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    (hExit : ∀ o tr, onExit1 o tr → onExit2 o tr)
    (ops : List Op) (env : List Val) {k1 k2 : List Val → Prop_}
    (hk : ∀ env', A.logic.Entails (k1 env') (k2 env')) :
    A.logic.Entails
      (wpOps A lm envCtx cfg ab onExit1 ops env k1)
      (wpOps A lm envCtx cfg ab onExit2 ops env k2) := by
  induction ops generalizing env with
  | nil => exact hk env
  | cons op rest ih =>
      exact wpOp_mono A lm envCtx cfg ab hExit op env (fun env' => ih env')

/-- Splitting/appending a sequence of operations composes `wpOps` sequentially. -/
theorem wpOps_append {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (ops1 ops2 : List Op) (env : List Val) (k : List Val → Prop_) :
    wpOps A lm envCtx cfg ab onExit (ops1 ++ ops2) env k =
      wpOps A lm envCtx cfg ab onExit ops1 env (fun env' =>
        wpOps A lm envCtx cfg ab onExit ops2 env' k) := by
  induction ops1 generalizing env with
  | nil => rfl
  | cons op rest ih =>
      simp only [List.cons_append, wpOps]
      congr 1
      funext env'
      exact ih env'

/-- `wpTerm` is monotone in `jump`, `post`, and `tailPost`. -/
theorem wpTerm_mono {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (blkId : BlockId)
    {jump1 jump2 : BlockId → List Val → Prop_}
    {post1 post2 tailPost1 tailPost2 : List Val → Prop_}
    (hJump : ∀ b vs, A.logic.Entails (jump1 b vs) (jump2 b vs))
    (hPost : ∀ vs, A.logic.Entails (post1 vs) (post2 vs))
    (hTail : ∀ vs, A.logic.Entails (tailPost1 vs) (tailPost2 vs))
    (t : Term) (env : List Val) :
    A.logic.Entails
      (wpTerm A lm envCtx blkId jump1 post1 tailPost1 t env)
      (wpTerm A lm envCtx blkId jump2 post2 tailPost2 t env) := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  cases t with
  | br target args =>
      exact hJump target (envGetList env args)
  | condBr cond thenBlk thenArgs elseBlk elseArgs =>
      simp only [wpTerm]
      refine IpmLogic.sepConj_mono_right _ ?_
      split
      · exact hJump thenBlk (envGetList env thenArgs)
      · exact hJump elseBlk (envGetList env elseArgs)
  | switch scrut arms defTgt =>
      simp only [wpTerm]
      cases arms[(envGet env scrut).asNat]? with
      | some tgtArgs =>
          exact IpmLogic.sepConj_mono_right _ (hJump tgtArgs.1 (envGetList env tgtArgs.2))
      | none =>
          cases defTgt with
          | some tgtArgs =>
              exact IpmLogic.sepConj_mono_right _ (hJump tgtArgs.1 (envGetList env tgtArgs.2))
          | none => exact A.logic.entails_refl _
  | ret vals =>
      exact hPost (envGetList env vals)
  | tailCall sym cc args =>
      simp only [wpTerm]
      refine sepExistsT_mono A.logic fun spec =>
        IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _
          (sepForallT_mono A.logic fun retVals => ?_))
      exact IpmLogic.sepImp_mono (A.logic.entails_refl _) (hTail retVals)
  | tailCallInd target cc args =>
      simp only [wpTerm]
      refine IpmLogic.sepConj_mono_right _ (sepExistsT_mono A.logic fun spec =>
        IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _
          (sepForallT_mono A.logic fun retVals => ?_)))
      exact IpmLogic.sepImp_mono (A.logic.entails_refl _) (hTail retVals)
  | unreachable =>
      exact A.logic.entails_refl _

/-- `wpBlockFuel` is monotone in `post`, `tailPost`, and `onExit`. -/
theorem wpBlockFuel_mono {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    {post1 post2 tailPost1 tailPost2 : List Val → Prop_}
    {onExit1 onExit2 : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    (hPost : ∀ vs, A.logic.Entails (post1 vs) (post2 vs))
    (hTail : ∀ vs, A.logic.Entails (tailPost1 vs) (tailPost2 vs))
    (hExit : ∀ o tr, onExit1 o tr → onExit2 o tr)
    (fuel : Nat) (blkId : BlockId) (args : List Val) :
    A.logic.Entails
      (wpBlockFuel A lm envCtx cfg fn ab post1 tailPost1 onExit1 fuel blkId args)
      (wpBlockFuel A lm envCtx cfg fn ab post2 tailPost2 onExit2 fuel blkId args) := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  induction fuel generalizing blkId args with
  | zero => exact A.logic.entails_refl _
  | succ fuel ih =>
      simp only [wpBlockFuel]
      cases fn.blocks[blkId]? with
      | none => exact A.logic.entails_refl _
      | some blk =>
          refine IpmLogic.sepConj_mono_right _ ?_
          exact wpOps_mono A lm envCtx cfg ab hExit blk.ops args.reverse fun env' =>
            wpTerm_mono A lm envCtx blkId (fun b vs => ih b vs) hPost hTail blk.term env'

/-- `wpFn` is monotone in `post`, `tailPost`, and `onExit`. -/
theorem wpFn_mono {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    {post1 post2 tailPost1 tailPost2 : List Val → Prop_}
    {onExit1 onExit2 : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    (hPost : ∀ vs, A.logic.Entails (post1 vs) (post2 vs))
    (hTail : ∀ vs, A.logic.Entails (tailPost1 vs) (tailPost2 vs))
    (hExit : ∀ o tr, onExit1 o tr → onExit2 o tr)
    (entryArgs : List Val) :
    A.logic.Entails
      (wpFn A lm envCtx cfg fn ab post1 tailPost1 onExit1 entryArgs)
      (wpFn A lm envCtx cfg fn ab post2 tailPost2 onExit2 entryArgs) :=
  sepForallT_mono A.logic fun fuel =>
    wpBlockFuel_mono A lm envCtx cfg fn ab hPost hTail hExit fuel fn.entry entryArgs

/-- Zero-leakage reduction for any non-division pure operation in both `.erased` and `.traced`
    modes. -/
theorem wpOp_pure_nonDiv_eq {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (pop : CorePureOp) (args : List VarId) (env : List Val) (k : List Val → Prop_)
    (hNonDiv : pop.isDiv = false) :
    wpOp A lm envCtx cfg ab onExit (.pure pop args) env k =
      k (evalCorePureOp (A.symAddr envCtx) ab (A.tlsBase cfg) pop (envGetList env args) :: env) := by
  cases pop with
  | bin bop w =>
      simp only [CorePureOp.isDiv] at hNonDiv
      simp [wpOp, hNonDiv]
  | _ => rfl

/-- Zero-leakage reduction for every pure operation (including division) in `.erased` mode. -/
theorem wpOp_pure_erased_eq {Prop_ : Type} (A : V4Arch Prop_)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (pop : CorePureOp) (args : List VarId) (env : List Val) (k : List Val → Prop_) :
    wpOp A .erased envCtx cfg ab onExit (.pure pop args) env k =
      k (evalCorePureOp (A.symAddr envCtx) ab (A.tlsBase cfg) pop (envGetList env args) :: env) := by
  cases pop with
  | bin bop w =>
      simp only [wpOp]
      split
      · rw [A.emitLeak_erased, A.logic.emp_sepConj]
      · rfl
  | _ => rfl

namespace FnRefines

/-- Reflexivity of `FnRefines`. -/
theorem refl {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel) (ctx : Prop_)
    (hPers : A.logic.Persistent ctx) (fn : V4Fn) :
    FnRefines A lm ctx hPers fn fn := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  intro envCtx cfg ab post tailPost onExit entryArgs
  exact IpmLogic.sepConj_elim_right _ _

/-- Transitivity of `FnRefines` under a shared persistent context `ctx`. -/
theorem trans {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel} {ctx : Prop_}
    {hPers : A.logic.Persistent ctx} {fn1 fn2 fn3 : V4Fn}
    (h12 : FnRefines A lm ctx hPers fn1 fn2)
    (h23 : FnRefines A lm ctx hPers fn2 fn3) :
    FnRefines A lm ctx hPers fn1 fn3 := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  intro envCtx cfg ab post tailPost onExit entryArgs
  have hDup :
      A.logic.Entails
        (A.logic.sepConj (A.logic.pers ctx)
          (wpFn A lm envCtx cfg fn1 ab post tailPost onExit entryArgs))
        (A.logic.sepConj (A.logic.pers ctx)
          (A.logic.sepConj (A.logic.pers ctx)
            (wpFn A lm envCtx cfg fn1 ab post tailPost onExit entryArgs))) := by
    rw [← A.logic.sepConj_assoc, ← A.logic.pers_dup_box ctx]
    exact A.logic.entails_refl _
  exact A.logic.entails_trans hDup
    (A.logic.entails_trans
      (IpmLogic.sepConj_mono_right (A.logic.pers ctx)
        (h12 envCtx cfg ab post tailPost onExit entryArgs))
      (h23 envCtx cfg ab post tailPost onExit entryArgs))

/-- Strengthen the persistent context assumed by a `FnRefines` derivation (`ctx2 ⊢ ctx1`). -/
theorem weaken_ctx {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {ctx1 ctx2 : Prop_} {hPers1 : A.logic.Persistent ctx1} {hPers2 : A.logic.Persistent ctx2}
    {fnHi fnLo : V4Fn}
    (hCtx : A.logic.Entails ctx2 ctx1)
    (hRef : FnRefines A lm ctx1 hPers1 fnHi fnLo) :
    FnRefines A lm ctx2 hPers2 fnHi fnLo := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  intro envCtx cfg ab post tailPost onExit entryArgs
  exact A.logic.entails_trans
    (IpmLogic.sepConj_mono_left _ (A.logic.pers_mono hCtx))
    (hRef envCtx cfg ab post tailPost onExit entryArgs)

/-- Lift per-block WP refinement across matching block indices to whole-function `FnRefines`
    in both `.erased` and `.traced` modes (supporting L2 pure rewrites such as `insertBits`
    folding and dead-code elimination). -/
theorem of_block_equiv {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) {fnHi fnLo : V4Fn}
    (hEntry : fnHi.entry = fnLo.entry)
    (hNone : ∀ (blkId : BlockId), fnHi.blocks[blkId]? = none → fnLo.blocks[blkId]? = none)
    (hSome : ∀ (blkId : BlockId) (bHi : V4Block), fnHi.blocks[blkId]? = some bHi →
      ∃ bLo : V4Block, fnLo.blocks[blkId]? = some bLo ∧
        ∀ (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
          (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
          (jump : BlockId → List Val → Prop_) (post tailPost : List Val → Prop_)
          (args : List Val),
          A.logic.Entails
            (wpOps A lm envCtx cfg ab onExit bHi.ops args.reverse fun env' =>
              wpTerm A lm envCtx blkId jump post tailPost bHi.term env')
            (wpOps A lm envCtx cfg ab onExit bLo.ops args.reverse fun env' =>
              wpTerm A lm envCtx blkId jump post tailPost bLo.term env')) :
    FnRefines A lm ctx hPers fnHi fnLo := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  intro envCtx cfg ab post tailPost onExit entryArgs
  refine A.logic.entails_trans (IpmLogic.sepConj_elim_right _ _) ?_
  rw [wpFn, wpFn, hEntry]
  refine sepForallT_mono A.logic fun fuel => ?_
  suffices hFuel : ∀ f blkId args,
      A.logic.Entails
        (wpBlockFuel A lm envCtx cfg fnHi ab post tailPost onExit f blkId args)
        (wpBlockFuel A lm envCtx cfg fnLo ab post tailPost onExit f blkId args) by
    exact hFuel fuel fnLo.entry entryArgs
  intro f
  induction f with
  | zero =>
      intro blkId args
      exact A.logic.entails_refl _
  | succ f ih =>
      intro blkId args
      simp only [wpBlockFuel]
      cases hHi : fnHi.blocks[blkId]? with
      | none =>
          rw [hNone blkId hHi]
          exact A.logic.entails_refl _
      | some bHi =>
          obtain ⟨bLo, hLo, hBlk⟩ := hSome blkId bHi hHi
          rw [hLo]
          refine IpmLogic.sepConj_mono_right _ ?_
          refine A.logic.entails_trans
            (hBlk envCtx cfg ab onExit
              (wpBlockFuel A lm envCtx cfg fnHi ab post tailPost onExit f) post tailPost args) ?_
          exact wpOps_mono A lm envCtx cfg ab (fun _ _ h => h) bLo.ops args.reverse fun env' =>
            wpTerm_mono A lm envCtx blkId (fun b vs => ih b vs)
              (fun _ => A.logic.entails_refl _) (fun _ => A.logic.entails_refl _) bLo.term env'

/-- Lift per-block `wpOps` refinement (keeping identical terminators) directly to `FnRefines`. -/
theorem of_ops_equiv {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) {fnHi fnLo : V4Fn}
    (hEntry : fnHi.entry = fnLo.entry)
    (hNone : ∀ (blkId : BlockId), fnHi.blocks[blkId]? = none → fnLo.blocks[blkId]? = none)
    (hOps : ∀ (blkId : BlockId) (bHi : V4Block), fnHi.blocks[blkId]? = some bHi →
      ∃ bLo : V4Block, fnLo.blocks[blkId]? = some bLo ∧
        bHi.term = bLo.term ∧
        ∀ (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
          (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
          (args : List Val) (k : List Val → Prop_),
          A.logic.Entails
            (wpOps A lm envCtx cfg ab onExit bHi.ops args.reverse k)
            (wpOps A lm envCtx cfg ab onExit bLo.ops args.reverse k)) :
    FnRefines A lm ctx hPers fnHi fnLo := by
  refine of_block_equiv A lm ctx hPers hEntry hNone ?_
  intro blkId bHi hHi
  obtain ⟨bLo, hLo, hTerm, hOp⟩ := hOps blkId bHi hHi
  refine ⟨bLo, hLo, ?_⟩
  intro envCtx cfg ab onExit jump post tailPost args
  rw [hTerm]
  exact hOp envCtx cfg ab onExit args _

end FnRefines

/-! ## 7. Total-Correctness Least-Fixed-Point WP & Refinement (`wpBlockTerm`, `wpFnTerm`, `FnRefinesTerm`) -/

/-- `wpBlockStep` is monotone in `jump`, `post`, `tailPost`, and `onExit`. -/
theorem wpBlockStep_mono {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    {jump1 jump2 : BlockId → List Val → Prop_}
    {post1 post2 tailPost1 tailPost2 : List Val → Prop_}
    {onExit1 onExit2 : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    (hJump : ∀ b vs, A.logic.Entails (jump1 b vs) (jump2 b vs))
    (hPost : ∀ vs, A.logic.Entails (post1 vs) (post2 vs))
    (hTail : ∀ vs, A.logic.Entails (tailPost1 vs) (tailPost2 vs))
    (hExit : ∀ o tr, onExit1 o tr → onExit2 o tr)
    (blkId : BlockId) (args : List Val) :
    A.logic.Entails
      (wpBlockStep A lm envCtx cfg fn ab post1 tailPost1 onExit1 jump1 blkId args)
      (wpBlockStep A lm envCtx cfg fn ab post2 tailPost2 onExit2 jump2 blkId args) := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  simp only [wpBlockStep]
  cases fn.blocks[blkId]? with
  | none => exact A.logic.entails_refl _
  | some blk =>
      refine IpmLogic.sepConj_mono_right _ ?_
      exact wpOps_mono A lm envCtx cfg ab hExit blk.ops args.reverse fun env' =>
        wpTerm_mono A lm envCtx blkId hJump hPost hTail blk.term env'

/-- Knaster-Tarski induction principle for `wpBlockTerm`: any prefixpoint `Φ` of `wpBlockStep`
    is entailed by `wpBlockTerm`. -/
theorem wpBlockTerm_ind {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (Φ : BlockId → List Val → Prop_)
    (hStep : ∀ b vs,
      A.logic.Entails
        (wpBlockStep A lm envCtx cfg fn ab post tailPost onExit Φ b vs)
        (Φ b vs))
    (blkId : BlockId) (args : List Val) :
    A.logic.Entails
      (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit blkId args)
      (Φ blkId args) := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  refine A.logic.entails_trans (A.logic.sepForallT_elim _ Φ) ?_
  refine A.logic.entails_trans (A.logic.pure_sepConj_intro_left hStep (A.logic.entails_refl _)) ?_
  exact IpmLogic.sepImp_mp_symm _ _

/-- One-step folding law for `wpBlockTerm`: `wpBlockStep (wpBlockTerm ...) ⊢ wpBlockTerm ...`
    (valid for every `V4Fn`, including functions with syscalls). -/
theorem wpBlockTerm_unfold {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (blkId : BlockId) (args : List Val) :
    A.logic.Entails
      (wpBlockStep A lm envCtx cfg fn ab post tailPost onExit
        (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit) blkId args)
      (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit blkId args) := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  unfold wpBlockTerm
  refine A.logic.sepForallT_intro fun Φ => A.logic.sepImp_intro ?_
  rw [A.logic.sepConj_comm]
  refine A.logic.pure_sepConj_elim_left fun hStep => ?_
  refine A.logic.entails_trans ?_ (hStep blkId args)
  exact wpBlockStep_mono A lm envCtx cfg fn ab
    (fun b vs => wpBlockTerm_ind A lm envCtx cfg fn ab post tailPost onExit Φ hStep b vs)
    (fun _ => A.logic.entails_refl _)
    (fun _ => A.logic.entails_refl _)
    (fun _ _ h => h)
    blkId args

/-- One-step elimination law for `wpBlockTerm`: `wpBlockTerm ... ⊢ wpBlockStep (wpBlockTerm ...)`. -/
theorem wpBlockTerm_elim {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (blkId : BlockId) (args : List Val) :
    A.logic.Entails
      (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit blkId args)
      (wpBlockStep A lm envCtx cfg fn ab post tailPost onExit
        (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit) blkId args) := by
  refine wpBlockTerm_ind A lm envCtx cfg fn ab post tailPost onExit
    (wpBlockStep A lm envCtx cfg fn ab post tailPost onExit
      (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit)) ?_ blkId args
  intro b vs
  exact wpBlockStep_mono A lm envCtx cfg fn ab
    (fun b' vs' => wpBlockTerm_unfold A lm envCtx cfg fn ab post tailPost onExit b' vs')
    (fun _ => A.logic.entails_refl _)
    (fun _ => A.logic.entails_refl _)
    (fun _ _ h => h)
    b vs

/-- Fixed-point equation for `wpBlockTerm`. -/
theorem wpBlockTerm_eq_step {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (blkId : BlockId) (args : List Val) :
    wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit blkId args =
      wpBlockStep A lm envCtx cfg fn ab post tailPost onExit
        (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit) blkId args :=
  A.logic.entails_antisymm
    (wpBlockTerm_elim A lm envCtx cfg fn ab post tailPost onExit blkId args)
    (wpBlockTerm_unfold A lm envCtx cfg fn ab post tailPost onExit blkId args)

/-- `wpBlockTerm` is monotone in `post`, `tailPost`, and `onExit`. -/
theorem wpBlockTerm_mono {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    {post1 post2 tailPost1 tailPost2 : List Val → Prop_}
    {onExit1 onExit2 : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    (hPost : ∀ vs, A.logic.Entails (post1 vs) (post2 vs))
    (hTail : ∀ vs, A.logic.Entails (tailPost1 vs) (tailPost2 vs))
    (hExit : ∀ o tr, onExit1 o tr → onExit2 o tr)
    (blkId : BlockId) (args : List Val) :
    A.logic.Entails
      (wpBlockTerm A lm envCtx cfg fn ab post1 tailPost1 onExit1 blkId args)
      (wpBlockTerm A lm envCtx cfg fn ab post2 tailPost2 onExit2 blkId args) := by
  refine wpBlockTerm_ind A lm envCtx cfg fn ab post1 tailPost1 onExit1
    (wpBlockTerm A lm envCtx cfg fn ab post2 tailPost2 onExit2) ?_ blkId args
  intro b vs
  refine A.logic.entails_trans ?_
    (wpBlockTerm_unfold A lm envCtx cfg fn ab post2 tailPost2 onExit2 b vs)
  exact wpBlockStep_mono A lm envCtx cfg fn ab
    (fun _ _ => A.logic.entails_refl _) hPost hTail hExit b vs

/-- `wpFnTerm` is monotone in `post`, `tailPost`, and `onExit`. -/
theorem wpFnTerm_mono {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    {post1 post2 tailPost1 tailPost2 : List Val → Prop_}
    {onExit1 onExit2 : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    (hPost : ∀ vs, A.logic.Entails (post1 vs) (post2 vs))
    (hTail : ∀ vs, A.logic.Entails (tailPost1 vs) (tailPost2 vs))
    (hExit : ∀ o tr, onExit1 o tr → onExit2 o tr)
    (entryArgs : List Val) :
    A.logic.Entails
      (wpFnTerm A lm envCtx cfg fn ab post1 tailPost1 onExit1 entryArgs)
      (wpFnTerm A lm envCtx cfg fn ab post2 tailPost2 onExit2 entryArgs) :=
  wpBlockTerm_mono A lm envCtx cfg fn ab hPost hTail hExit fn.entry entryArgs

/-- Total-correctness `wpBlockTerm` entails `wpBlockFuel` at every fuel budget `fuel`. -/
theorem wpBlockTerm_to_wpBlockFuel {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (fuel : Nat) (blkId : BlockId) (args : List Val) :
    A.logic.Entails
      (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit blkId args)
      (wpBlockFuel A lm envCtx cfg fn ab post tailPost onExit fuel blkId args) := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  have hAll : A.logic.Entails
      (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit blkId args)
      (A.logic.sepForallT fun f : Nat =>
        wpBlockFuel A lm envCtx cfg fn ab post tailPost onExit f blkId args) := by
    refine wpBlockTerm_ind A lm envCtx cfg fn ab post tailPost onExit
      (fun b vs => A.logic.sepForallT fun f : Nat =>
        wpBlockFuel A lm envCtx cfg fn ab post tailPost onExit f b vs) ?_ blkId args
    intro b vs
    refine A.logic.sepForallT_intro fun f => ?_
    cases f with
    | zero =>
        simp only [wpBlockFuel]
        exact IpmLogic.affine_elim _
    | succ f =>
        simp only [wpBlockStep, wpBlockFuel]
        cases fn.blocks[b]? with
        | none => exact A.logic.entails_refl _
        | some blk =>
            refine IpmLogic.sepConj_mono_right _ ?_
            exact wpOps_mono A lm envCtx cfg ab (fun _ _ h => h) blk.ops vs.reverse fun env' =>
              wpTerm_mono A lm envCtx b (fun b' vs' => A.logic.sepForallT_elim _ f)
                (fun _ => A.logic.entails_refl _) (fun _ => A.logic.entails_refl _) blk.term env'
  exact A.logic.entails_trans hAll (A.logic.sepForallT_elim _ fuel)

/-- Total-correctness `wpFnTerm` entails the step-indexed `wpFn`. -/
theorem wpFnTerm_to_wpFn {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (entryArgs : List Val) :
    A.logic.Entails
      (wpFnTerm A lm envCtx cfg fn ab post tailPost onExit entryArgs)
      (wpFn A lm envCtx cfg fn ab post tailPost onExit entryArgs) :=
  A.logic.sepForallT_intro fun fuel =>
    wpBlockTerm_to_wpBlockFuel A lm envCtx cfg fn ab post tailPost onExit fuel fn.entry entryArgs

namespace FnRefinesTerm

/-- Reflexivity of `FnRefinesTerm`. -/
theorem refl {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel) (ctx : Prop_)
    (hPers : A.logic.Persistent ctx) (fn : V4Fn) :
    FnRefinesTerm A lm ctx hPers fn fn := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  intro envCtx cfg ab post tailPost onExit entryArgs
  exact IpmLogic.sepConj_elim_right _ _

/-- Transitivity of `FnRefinesTerm` under a shared persistent context `ctx`. -/
theorem trans {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel} {ctx : Prop_}
    {hPers : A.logic.Persistent ctx} {fn1 fn2 fn3 : V4Fn}
    (h12 : FnRefinesTerm A lm ctx hPers fn1 fn2)
    (h23 : FnRefinesTerm A lm ctx hPers fn2 fn3) :
    FnRefinesTerm A lm ctx hPers fn1 fn3 := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  intro envCtx cfg ab post tailPost onExit entryArgs
  have hDup :
      A.logic.Entails
        (A.logic.sepConj (A.logic.pers ctx)
          (wpFnTerm A lm envCtx cfg fn1 ab post tailPost onExit entryArgs))
        (A.logic.sepConj (A.logic.pers ctx)
          (A.logic.sepConj (A.logic.pers ctx)
            (wpFnTerm A lm envCtx cfg fn1 ab post tailPost onExit entryArgs))) := by
    rw [← A.logic.sepConj_assoc, ← A.logic.pers_dup_box ctx]
    exact A.logic.entails_refl _
  exact A.logic.entails_trans hDup
    (A.logic.entails_trans
      (IpmLogic.sepConj_mono_right (A.logic.pers ctx)
        (h12 envCtx cfg ab post tailPost onExit entryArgs))
      (h23 envCtx cfg ab post tailPost onExit entryArgs))

/-- Strengthen the persistent context assumed by a `FnRefinesTerm` derivation (`ctx2 ⊢ ctx1`). -/
theorem weaken_ctx {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {ctx1 ctx2 : Prop_} {hPers1 : A.logic.Persistent ctx1} {hPers2 : A.logic.Persistent ctx2}
    {fnHi fnLo : V4Fn}
    (hCtx : A.logic.Entails ctx2 ctx1)
    (hRef : FnRefinesTerm A lm ctx1 hPers1 fnHi fnLo) :
    FnRefinesTerm A lm ctx2 hPers2 fnHi fnLo := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  intro envCtx cfg ab post tailPost onExit entryArgs
  exact A.logic.entails_trans
    (IpmLogic.sepConj_mono_left _ (A.logic.pers_mono hCtx))
    (hRef envCtx cfg ab post tailPost onExit entryArgs)

/-- Lift per-block WP refinement across matching block indices to whole-function `FnRefinesTerm`
    in both `.erased` and `.traced` modes. -/
theorem of_block_equiv {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) {fnHi fnLo : V4Fn}
    (hEntry : fnHi.entry = fnLo.entry)
    (hNone : ∀ (blkId : BlockId), fnHi.blocks[blkId]? = none → fnLo.blocks[blkId]? = none)
    (hSome : ∀ (blkId : BlockId) (bHi : V4Block), fnHi.blocks[blkId]? = some bHi →
      ∃ bLo : V4Block, fnLo.blocks[blkId]? = some bLo ∧
        ∀ (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
          (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
          (jump : BlockId → List Val → Prop_) (post tailPost : List Val → Prop_)
          (args : List Val),
          A.logic.Entails
            (wpOps A lm envCtx cfg ab onExit bHi.ops args.reverse fun env' =>
              wpTerm A lm envCtx blkId jump post tailPost bHi.term env')
            (wpOps A lm envCtx cfg ab onExit bLo.ops args.reverse fun env' =>
              wpTerm A lm envCtx blkId jump post tailPost bLo.term env')) :
    FnRefinesTerm A lm ctx hPers fnHi fnLo := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  intro envCtx cfg ab post tailPost onExit entryArgs
  refine A.logic.entails_trans (IpmLogic.sepConj_elim_right _ _) ?_
  rw [wpFnTerm, wpFnTerm, hEntry]
  refine wpBlockTerm_ind A lm envCtx cfg fnHi ab post tailPost onExit
    (wpBlockTerm A lm envCtx cfg fnLo ab post tailPost onExit) ?_ fnLo.entry entryArgs
  intro blkId args
  refine A.logic.entails_trans ?_
    (wpBlockTerm_unfold A lm envCtx cfg fnLo ab post tailPost onExit blkId args)
  simp only [wpBlockStep]
  cases hHi : fnHi.blocks[blkId]? with
  | none =>
      rw [hNone blkId hHi]
      exact A.logic.entails_refl _
  | some bHi =>
      obtain ⟨bLo, hLo, hBlk⟩ := hSome blkId bHi hHi
      rw [hLo]
      exact IpmLogic.sepConj_mono_right _
        (hBlk envCtx cfg ab onExit
          (wpBlockTerm A lm envCtx cfg fnLo ab post tailPost onExit) post tailPost args)

/-- Lift per-block `wpOps` refinement (keeping identical terminators) directly to `FnRefinesTerm`. -/
theorem of_ops_equiv {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) {fnHi fnLo : V4Fn}
    (hEntry : fnHi.entry = fnLo.entry)
    (hNone : ∀ (blkId : BlockId), fnHi.blocks[blkId]? = none → fnLo.blocks[blkId]? = none)
    (hOps : ∀ (blkId : BlockId) (bHi : V4Block), fnHi.blocks[blkId]? = some bHi →
      ∃ bLo : V4Block, fnLo.blocks[blkId]? = some bLo ∧
        bHi.term = bLo.term ∧
        ∀ (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
          (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
          (args : List Val) (k : List Val → Prop_),
          A.logic.Entails
            (wpOps A lm envCtx cfg ab onExit bHi.ops args.reverse k)
            (wpOps A lm envCtx cfg ab onExit bLo.ops args.reverse k)) :
    FnRefinesTerm A lm ctx hPers fnHi fnLo := by
  refine of_block_equiv A lm ctx hPers hEntry hNone ?_
  intro blkId bHi hHi
  obtain ⟨bLo, hLo, hTerm, hOp⟩ := hOps blkId bHi hHi
  refine ⟨bLo, hLo, ?_⟩
  intro envCtx cfg ab onExit jump post tailPost args
  rw [hTerm]
  exact hOp envCtx cfg ab onExit args _

end FnRefinesTerm

/-! ## 8. Partial-Correctness Greatest-Fixed-Point WP & Refinement (`wpBlockPartial`, `wpFnPartial`, `FnRefinesPartial`) -/

/-- Knaster-Tarski coinduction principle for `wpBlockPartial`: any post-fixpoint `I` of
    `wpBlockStep` entails `wpBlockPartial`. -/
theorem wpBlockPartial_coind {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (I : BlockId → List Val → Prop_)
    (hStep : ∀ b vs,
      A.logic.Entails (I b vs)
        (wpBlockStep A lm envCtx cfg fn ab post tailPost onExit I b vs))
    (blkId : BlockId) (args : List Val) :
    A.logic.Entails (I blkId args)
      (wpBlockPartial A lm envCtx cfg fn ab post tailPost onExit blkId args) := by
  unfold wpBlockPartial
  refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ I)
  exact A.logic.pure_sepConj_intro_left hStep (A.logic.entails_refl _)

/-- One-step unfolding law for `wpBlockPartial`: `wpBlockPartial ⊢ wpBlockStep (wpBlockPartial)`. -/
theorem wpBlockPartial_unfold {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (blkId : BlockId) (args : List Val) :
    A.logic.Entails
      (wpBlockPartial A lm envCtx cfg fn ab post tailPost onExit blkId args)
      (wpBlockStep A lm envCtx cfg fn ab post tailPost onExit
        (wpBlockPartial A lm envCtx cfg fn ab post tailPost onExit) blkId args) := by
  unfold wpBlockPartial
  refine A.logic.sepExistsT_elim fun I => ?_
  refine A.logic.pure_sepConj_elim_left fun hStep => ?_
  refine A.logic.entails_trans (hStep blkId args) ?_
  exact wpBlockStep_mono A lm envCtx cfg fn ab
    (fun b vs => wpBlockPartial_coind A lm envCtx cfg fn ab post tailPost onExit I hStep b vs)
    (fun _ => A.logic.entails_refl _)
    (fun _ => A.logic.entails_refl _)
    (fun _ _ h => h)
    blkId args

/-- One-step folding law for `wpBlockPartial`: `wpBlockStep (wpBlockPartial) ⊢ wpBlockPartial`. -/
theorem wpBlockPartial_fold {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (blkId : BlockId) (args : List Val) :
    A.logic.Entails
      (wpBlockStep A lm envCtx cfg fn ab post tailPost onExit
        (wpBlockPartial A lm envCtx cfg fn ab post tailPost onExit) blkId args)
      (wpBlockPartial A lm envCtx cfg fn ab post tailPost onExit blkId args) := by
  refine wpBlockPartial_coind A lm envCtx cfg fn ab post tailPost onExit
    (wpBlockStep A lm envCtx cfg fn ab post tailPost onExit
      (wpBlockPartial A lm envCtx cfg fn ab post tailPost onExit)) ?_ blkId args
  intro b vs
  exact wpBlockStep_mono A lm envCtx cfg fn ab
    (fun b' vs' => wpBlockPartial_unfold A lm envCtx cfg fn ab post tailPost onExit b' vs')
    (fun _ => A.logic.entails_refl _)
    (fun _ => A.logic.entails_refl _)
    (fun _ _ h => h)
    b vs

/-- Fixed-point equation for `wpBlockPartial`. -/
theorem wpBlockPartial_eq_step {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (blkId : BlockId) (args : List Val) :
    wpBlockPartial A lm envCtx cfg fn ab post tailPost onExit blkId args =
      wpBlockStep A lm envCtx cfg fn ab post tailPost onExit
        (wpBlockPartial A lm envCtx cfg fn ab post tailPost onExit) blkId args :=
  A.logic.entails_antisymm
    (wpBlockPartial_unfold A lm envCtx cfg fn ab post tailPost onExit blkId args)
    (wpBlockPartial_fold A lm envCtx cfg fn ab post tailPost onExit blkId args)

/-- `wpBlockPartial` is monotone in `post`, `tailPost`, and `onExit`. -/
theorem wpBlockPartial_mono {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    {post1 post2 tailPost1 tailPost2 : List Val → Prop_}
    {onExit1 onExit2 : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    (hPost : ∀ vs, A.logic.Entails (post1 vs) (post2 vs))
    (hTail : ∀ vs, A.logic.Entails (tailPost1 vs) (tailPost2 vs))
    (hExit : ∀ o tr, onExit1 o tr → onExit2 o tr)
    (blkId : BlockId) (args : List Val) :
    A.logic.Entails
      (wpBlockPartial A lm envCtx cfg fn ab post1 tailPost1 onExit1 blkId args)
      (wpBlockPartial A lm envCtx cfg fn ab post2 tailPost2 onExit2 blkId args) := by
  refine wpBlockPartial_coind A lm envCtx cfg fn ab post2 tailPost2 onExit2
    (wpBlockPartial A lm envCtx cfg fn ab post1 tailPost1 onExit1) ?_ blkId args
  intro b vs
  refine A.logic.entails_trans
    (wpBlockPartial_unfold A lm envCtx cfg fn ab post1 tailPost1 onExit1 b vs) ?_
  exact wpBlockStep_mono A lm envCtx cfg fn ab
    (fun _ _ => A.logic.entails_refl _) hPost hTail hExit b vs

/-- `wpFnPartial` is monotone in `post`, `tailPost`, and `onExit`. -/
theorem wpFnPartial_mono {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    {post1 post2 tailPost1 tailPost2 : List Val → Prop_}
    {onExit1 onExit2 : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    (hPost : ∀ vs, A.logic.Entails (post1 vs) (post2 vs))
    (hTail : ∀ vs, A.logic.Entails (tailPost1 vs) (tailPost2 vs))
    (hExit : ∀ o tr, onExit1 o tr → onExit2 o tr)
    (entryArgs : List Val) :
    A.logic.Entails
      (wpFnPartial A lm envCtx cfg fn ab post1 tailPost1 onExit1 entryArgs)
      (wpFnPartial A lm envCtx cfg fn ab post2 tailPost2 onExit2 entryArgs) :=
  wpBlockPartial_mono A lm envCtx cfg fn ab hPost hTail hExit fn.entry entryArgs

/-- Coinduction up to `wpBlockPartial`: allows a loop body to exit either back into `I` or into
    any already-proved `wpBlockPartial` continuation (including terminating fragments via
    `wpBlockTerm_to_wpBlockPartial` or nested partial loops). -/
theorem wpBlockPartial_coind_upTo {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (I : BlockId → List Val → Prop_)
    (hStep : ∀ b vs,
      A.logic.Entails (I b vs)
        (wpBlockStep A lm envCtx cfg fn ab post tailPost onExit
          (fun b' vs' => A.logic.sepOr (I b' vs')
            (wpBlockPartial A lm envCtx cfg fn ab post tailPost onExit b' vs')) b vs))
    (blkId : BlockId) (args : List Val) :
    A.logic.Entails (I blkId args)
      (wpBlockPartial A lm envCtx cfg fn ab post tailPost onExit blkId args) := by
  let J : BlockId → List Val → Prop_ := fun b vs =>
    A.logic.sepOr (I b vs)
      (wpBlockPartial A lm envCtx cfg fn ab post tailPost onExit b vs)
  refine A.logic.entails_trans
    (A.logic.sepOr_intro_left (I blkId args)
      (wpBlockPartial A lm envCtx cfg fn ab post tailPost onExit blkId args)) ?_
  refine wpBlockPartial_coind A lm envCtx cfg fn ab post tailPost onExit J ?_ blkId args
  intro b vs
  refine A.logic.sepOr_elim (hStep b vs) ?_
  refine A.logic.entails_trans
    (wpBlockPartial_unfold A lm envCtx cfg fn ab post tailPost onExit b vs) ?_
  exact wpBlockStep_mono A lm envCtx cfg fn ab
    (fun _ _ => A.logic.sepOr_intro_right _ _)
    (fun _ => A.logic.entails_refl _)
    (fun _ => A.logic.entails_refl _)
    (fun _ _ h => h)
    b vs

/-- Ergonomic single-header partial-correctness loop rule: supply a loop invariant `Inv` at header
    block `hdr` and step through any intermediate blocks using `hStep` (`wpBlockStep jump ⊢ jump`),
    nested partial/terminating continuations using `hPart` (`wpBlockPartial ⊢ jump`), and loop
    back-edges using `hBack` (`Inv ⊢ jump hdr`). -/
theorem wpBlockPartial_loop {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (hdr : BlockId) (Inv : List Val → Prop_)
    (hBody : ∀ (jump : BlockId → List Val → Prop_),
      (∀ vs, A.logic.Entails (Inv vs) (jump hdr vs)) →
      (∀ b vs, A.logic.Entails
        (wpBlockPartial A lm envCtx cfg fn ab post tailPost onExit b vs) (jump b vs)) →
      (∀ b vs, A.logic.Entails
        (wpBlockStep A lm envCtx cfg fn ab post tailPost onExit jump b vs) (jump b vs)) →
      ∀ vs, A.logic.Entails (Inv vs)
        (wpBlockStep A lm envCtx cfg fn ab post tailPost onExit jump hdr vs))
    (args : List Val) :
    A.logic.Entails (Inv args)
      (wpBlockPartial A lm envCtx cfg fn ab post tailPost onExit hdr args) := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  let J : BlockId → List Val → Prop_ := fun b vs =>
    A.logic.sepForallT fun (Φ : BlockId → List Val → Prop_) =>
      A.logic.sepImp
        (A.logic.pure
          ((∀ vs', A.logic.Entails (Inv vs') (Φ hdr vs')) ∧
           (∀ b' vs', A.logic.Entails
             (wpBlockPartial A lm envCtx cfg fn ab post tailPost onExit b' vs') (Φ b' vs')) ∧
           (∀ b' vs', A.logic.Entails
             (wpBlockStep A lm envCtx cfg fn ab post tailPost onExit Φ b' vs') (Φ b' vs'))))
        (Φ b vs)
  have hInvJ : ∀ vs, A.logic.Entails (Inv vs) (J hdr vs) := fun vs => by
    refine A.logic.sepForallT_intro fun Φ => A.logic.sepImp_intro ?_
    rw [A.logic.sepConj_comm]
    exact A.logic.pure_sepConj_elim_left fun ⟨h1, _, _⟩ => h1 vs
  have hPartJ : ∀ b vs, A.logic.Entails
      (wpBlockPartial A lm envCtx cfg fn ab post tailPost onExit b vs) (J b vs) := fun b vs => by
    refine A.logic.sepForallT_intro fun Φ => A.logic.sepImp_intro ?_
    rw [A.logic.sepConj_comm]
    exact A.logic.pure_sepConj_elim_left fun ⟨_, h2, _⟩ => h2 b vs
  have hJInd : ∀ (Φ : BlockId → List Val → Prop_),
      (∀ vs', A.logic.Entails (Inv vs') (Φ hdr vs')) →
      (∀ b' vs', A.logic.Entails
        (wpBlockPartial A lm envCtx cfg fn ab post tailPost onExit b' vs') (Φ b' vs')) →
      (∀ b' vs', A.logic.Entails
        (wpBlockStep A lm envCtx cfg fn ab post tailPost onExit Φ b' vs') (Φ b' vs')) →
      ∀ b vs, A.logic.Entails (J b vs) (Φ b vs) := fun Φ h1 h2 h3 b vs => by
    refine A.logic.entails_trans (A.logic.sepForallT_elim _ Φ) ?_
    have hAll :
        (∀ vs', A.logic.Entails (Inv vs') (Φ hdr vs')) ∧
        (∀ b' vs', A.logic.Entails
          (wpBlockPartial A lm envCtx cfg fn ab post tailPost onExit b' vs') (Φ b' vs')) ∧
        (∀ b' vs', A.logic.Entails
          (wpBlockStep A lm envCtx cfg fn ab post tailPost onExit Φ b' vs') (Φ b' vs')) :=
      ⟨h1, h2, h3⟩
    refine A.logic.entails_trans
      (A.logic.pure_sepConj_intro_left hAll (A.logic.entails_refl _)) ?_
    exact IpmLogic.sepImp_mp_symm _ _
  have hStepJ : ∀ b vs, A.logic.Entails
      (wpBlockStep A lm envCtx cfg fn ab post tailPost onExit J b vs) (J b vs) := fun b vs => by
    refine A.logic.sepForallT_intro fun Φ => A.logic.sepImp_intro ?_
    rw [A.logic.sepConj_comm]
    refine A.logic.pure_sepConj_elim_left fun ⟨h1, h2, h3⟩ => ?_
    refine A.logic.entails_trans ?_ (h3 b vs)
    exact wpBlockStep_mono A lm envCtx cfg fn ab (hJInd Φ h1 h2 h3)
      (fun _ => A.logic.entails_refl _) (fun _ => A.logic.entails_refl _) (fun _ _ h => h) b vs
  refine A.logic.entails_trans (hInvJ args) ?_
  refine wpBlockPartial_coind A lm envCtx cfg fn ab post tailPost onExit J ?_ hdr args
  intro b vs
  refine hJInd (wpBlockStep A lm envCtx cfg fn ab post tailPost onExit J)
    (hBody J hInvJ hPartJ hStepJ) ?_ ?_ b vs
  · intro b' vs'
    refine A.logic.entails_trans
      (wpBlockPartial_unfold A lm envCtx cfg fn ab post tailPost onExit b' vs') ?_
    exact wpBlockStep_mono A lm envCtx cfg fn ab hPartJ
      (fun _ => A.logic.entails_refl _) (fun _ => A.logic.entails_refl _) (fun _ _ h => h) b' vs'
  · intro b' vs'
    exact wpBlockStep_mono A lm envCtx cfg fn ab hStepJ
      (fun _ => A.logic.entails_refl _) (fun _ => A.logic.entails_refl _) (fun _ _ h => h) b' vs'

/-- Total-correctness `wpBlockTerm` entails partial-correctness `wpBlockPartial`. -/
theorem wpBlockTerm_to_wpBlockPartial {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (blkId : BlockId) (args : List Val) :
    A.logic.Entails
      (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit blkId args)
      (wpBlockPartial A lm envCtx cfg fn ab post tailPost onExit blkId args) :=
  wpBlockPartial_coind A lm envCtx cfg fn ab post tailPost onExit
    (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit)
    (wpBlockTerm_elim A lm envCtx cfg fn ab post tailPost onExit)
    blkId args

/-- Total-correctness `wpFnTerm` entails partial-correctness `wpFnPartial`. -/
theorem wpFnTerm_to_wpFnPartial {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (entryArgs : List Val) :
    A.logic.Entails
      (wpFnTerm A lm envCtx cfg fn ab post tailPost onExit entryArgs)
      (wpFnPartial A lm envCtx cfg fn ab post tailPost onExit entryArgs) :=
  wpBlockTerm_to_wpBlockPartial A lm envCtx cfg fn ab post tailPost onExit fn.entry entryArgs

/-- Partial-correctness `wpBlockPartial` entails `wpBlockFuel` at every fuel budget `fuel`. -/
theorem wpBlockPartial_to_wpBlockFuel {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (fuel : Nat) (blkId : BlockId) (args : List Val) :
    A.logic.Entails
      (wpBlockPartial A lm envCtx cfg fn ab post tailPost onExit blkId args)
      (wpBlockFuel A lm envCtx cfg fn ab post tailPost onExit fuel blkId args) := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  induction fuel generalizing blkId args with
  | zero =>
      simp only [wpBlockFuel]
      exact IpmLogic.affine_elim _
  | succ f ih =>
      refine A.logic.entails_trans
        (wpBlockPartial_unfold A lm envCtx cfg fn ab post tailPost onExit blkId args) ?_
      simp only [wpBlockStep, wpBlockFuel]
      cases fn.blocks[blkId]? with
      | none => exact A.logic.entails_refl _
      | some blk =>
          refine IpmLogic.sepConj_mono_right _ ?_
          exact wpOps_mono A lm envCtx cfg ab (fun _ _ h => h) blk.ops args.reverse fun env' =>
            wpTerm_mono A lm envCtx blkId (fun b' vs' => ih b' vs')
              (fun _ => A.logic.entails_refl _) (fun _ => A.logic.entails_refl _) blk.term env'

/-- Partial-correctness `wpFnPartial` entails step-indexed `wpFn`. -/
theorem wpFnPartial_to_wpFn {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (entryArgs : List Val) :
    A.logic.Entails
      (wpFnPartial A lm envCtx cfg fn ab post tailPost onExit entryArgs)
      (wpFn A lm envCtx cfg fn ab post tailPost onExit entryArgs) :=
  A.logic.sepForallT_intro fun fuel =>
    wpBlockPartial_to_wpBlockFuel A lm envCtx cfg fn ab post tailPost onExit fuel fn.entry entryArgs

namespace FnRefinesPartial

/-- Reflexivity of `FnRefinesPartial`. -/
theorem refl {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel) (ctx : Prop_)
    (hPers : A.logic.Persistent ctx) (fn : V4Fn) :
    FnRefinesPartial A lm ctx hPers fn fn := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  intro envCtx cfg ab post tailPost onExit entryArgs
  exact IpmLogic.sepConj_elim_right _ _

/-- Transitivity of `FnRefinesPartial` under a shared persistent context `ctx`. -/
theorem trans {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel} {ctx : Prop_}
    {hPers : A.logic.Persistent ctx} {fn1 fn2 fn3 : V4Fn}
    (h12 : FnRefinesPartial A lm ctx hPers fn1 fn2)
    (h23 : FnRefinesPartial A lm ctx hPers fn2 fn3) :
    FnRefinesPartial A lm ctx hPers fn1 fn3 := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  intro envCtx cfg ab post tailPost onExit entryArgs
  have hDup :
      A.logic.Entails
        (A.logic.sepConj (A.logic.pers ctx)
          (wpFnPartial A lm envCtx cfg fn1 ab post tailPost onExit entryArgs))
        (A.logic.sepConj (A.logic.pers ctx)
          (A.logic.sepConj (A.logic.pers ctx)
            (wpFnPartial A lm envCtx cfg fn1 ab post tailPost onExit entryArgs))) := by
    rw [← A.logic.sepConj_assoc, ← A.logic.pers_dup_box ctx]
    exact A.logic.entails_refl _
  exact A.logic.entails_trans hDup
    (A.logic.entails_trans
      (IpmLogic.sepConj_mono_right (A.logic.pers ctx)
        (h12 envCtx cfg ab post tailPost onExit entryArgs))
      (h23 envCtx cfg ab post tailPost onExit entryArgs))

/-- Strengthen the persistent context assumed by a `FnRefinesPartial` derivation (`ctx2 ⊢ ctx1`). -/
theorem weaken_ctx {Prop_ : Type} {A : V4Arch Prop_} {lm : LeakModel}
    {ctx1 ctx2 : Prop_} {hPers1 : A.logic.Persistent ctx1} {hPers2 : A.logic.Persistent ctx2}
    {fnHi fnLo : V4Fn}
    (hCtx : A.logic.Entails ctx2 ctx1)
    (hRef : FnRefinesPartial A lm ctx1 hPers1 fnHi fnLo) :
    FnRefinesPartial A lm ctx2 hPers2 fnHi fnLo := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  intro envCtx cfg ab post tailPost onExit entryArgs
  exact A.logic.entails_trans
    (IpmLogic.sepConj_mono_left _ (A.logic.pers_mono hCtx))
    (hRef envCtx cfg ab post tailPost onExit entryArgs)

/-- Lift per-block WP refinement across matching block indices to whole-function
    `FnRefinesPartial` in both `.erased` and `.traced` modes. -/
theorem of_block_equiv {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) {fnHi fnLo : V4Fn}
    (hEntry : fnHi.entry = fnLo.entry)
    (hNone : ∀ (blkId : BlockId), fnHi.blocks[blkId]? = none → fnLo.blocks[blkId]? = none)
    (hSome : ∀ (blkId : BlockId) (bHi : V4Block), fnHi.blocks[blkId]? = some bHi →
      ∃ bLo : V4Block, fnLo.blocks[blkId]? = some bLo ∧
        ∀ (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
          (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
          (jump : BlockId → List Val → Prop_) (post tailPost : List Val → Prop_)
          (args : List Val),
          A.logic.Entails
            (wpOps A lm envCtx cfg ab onExit bHi.ops args.reverse fun env' =>
              wpTerm A lm envCtx blkId jump post tailPost bHi.term env')
            (wpOps A lm envCtx cfg ab onExit bLo.ops args.reverse fun env' =>
              wpTerm A lm envCtx blkId jump post tailPost bLo.term env')) :
    FnRefinesPartial A lm ctx hPers fnHi fnLo := by
  letI : AtomSep.IPM.IpmLogic Prop_ := A.logic
  intro envCtx cfg ab post tailPost onExit entryArgs
  refine A.logic.entails_trans (IpmLogic.sepConj_elim_right _ _) ?_
  rw [wpFnPartial, wpFnPartial, hEntry]
  refine wpBlockPartial_coind A lm envCtx cfg fnLo ab post tailPost onExit
    (wpBlockPartial A lm envCtx cfg fnHi ab post tailPost onExit) ?_ fnLo.entry entryArgs
  intro blkId args
  refine A.logic.entails_trans
    (wpBlockPartial_unfold A lm envCtx cfg fnHi ab post tailPost onExit blkId args) ?_
  simp only [wpBlockStep]
  cases hHi : fnHi.blocks[blkId]? with
  | none =>
      rw [hNone blkId hHi]
      exact A.logic.entails_refl _
  | some bHi =>
      obtain ⟨bLo, hLo, hBlk⟩ := hSome blkId bHi hHi
      rw [hLo]
      exact IpmLogic.sepConj_mono_right _
        (hBlk envCtx cfg ab onExit
          (wpBlockPartial A lm envCtx cfg fnHi ab post tailPost onExit) post tailPost args)

/-- Lift per-block `wpOps` refinement (keeping identical terminators) directly to
    `FnRefinesPartial`. -/
theorem of_ops_equiv {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx) {fnHi fnLo : V4Fn}
    (hEntry : fnHi.entry = fnLo.entry)
    (hNone : ∀ (blkId : BlockId), fnHi.blocks[blkId]? = none → fnLo.blocks[blkId]? = none)
    (hOps : ∀ (blkId : BlockId) (bHi : V4Block), fnHi.blocks[blkId]? = some bHi →
      ∃ bLo : V4Block, fnLo.blocks[blkId]? = some bLo ∧
        bHi.term = bLo.term ∧
        ∀ (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
          (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
          (args : List Val) (k : List Val → Prop_),
          A.logic.Entails
            (wpOps A lm envCtx cfg ab onExit bHi.ops args.reverse k)
            (wpOps A lm envCtx cfg ab onExit bLo.ops args.reverse k)) :
    FnRefinesPartial A lm ctx hPers fnHi fnLo := by
  refine of_block_equiv A lm ctx hPers hEntry hNone ?_
  intro blkId bHi hHi
  obtain ⟨bLo, hLo, hTerm, hOp⟩ := hOps blkId bHi hHi
  refine ⟨bLo, hLo, ?_⟩
  intro envCtx cfg ab onExit jump post tailPost args
  rw [hTerm]
  exact hOp envCtx cfg ab onExit args _

end FnRefinesPartial

end ProofLib.V4
