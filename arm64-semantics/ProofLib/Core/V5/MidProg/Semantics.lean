/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.WP.Algebra

/-!
# Compositional Lifted-Call Program IR (`ProofLib.Core.V5.MidProg.Semantics`)

- **Layer / Role**: ISA-agnostic verification core (`prooflib-core`, `Role::Proof`, ZERO target-ISA
  imports, ZERO TCB edits).
- **Architecture**:
  1. **`MidFn` & `MidProg`**: A lifted program is a finite map `fns : SymId → Option MidFn` pairing
     each internal lifted function `V4Fn` with its calling-convention ID and optional pure alloca
     layout invariant `abPred`, combined with an external FFI/library contract environment `ext`.
  2. **Direct lifted-call semantics (`uninitBupd`, `midArch`, `wpProgCallStep`, `wpProgCall`)**:
     - `midArch A callRec` lifts any `V4Arch Prop_` so that `Op.call` and `Term.tailCall` dispatch
       directly through `callRec` while reusing every non-call V4 operation, terminator, and
       `.erased` stepping tactic with zero duplication.
     - `wpProgCallStep` dispatches internal symbols (`P.fns sym = some mf`) directly to `mf.fn`'s
       lifted IR body (allocating `midAllocaRes`, running `wpFnTerm`, and reclaiming `midAllocaRes`
       inside `|==>` on return/tail-call) and external symbols (`P.fns sym = none`) to `ext`.
     - `wpProgCall` is the Knaster-Tarski least fixed point of `wpProgCallStep` (fuel-free total
       correctness over arbitrary DAGs and recursion).
  3. **Core Metatheory**: monotonicity in `callRec`, postconditions, and `ext`; Knaster-Tarski
     induction/unfolding (`wpProgCall_ind`, `wpProgCall_unfold`, `wpProgCall_elim`); separation
     logic framing (`wpBlockTerm_frame_l`, `wpProgCall_frame_l`); arch-bridge monotonicity
     (`wpFnTerm_midArch_to_env`); and link-time relocation (`remapV4Fn`, `wpFnTerm_remapSyms`).
-/

set_option autoImplicit false

public section

namespace ProofLib.Core.V5

open AtomSep
open AtomSep.IPM
open ProofLib.V4

/-! ## 1. Lifted Program Representation (`MidFn`, `MidProg`, `midAllocaRes`) -/

/-- A single lifted function registered inside a `MidProg`. -/
structure MidFn where
  /-- Lifted V4 SSA CFG function body. -/
  fn : V4Fn
  /-- Calling-convention ID expected at call sites targeting this symbol. -/
  cc : CallConvId
  /-- Pure invariant on the concrete alloca base map `ab` guaranteed by the lowerer. -/
  abPred : (AllocaId → BitVec 64) → Prop := fun _ => True

/-- A compositional multi-function lifted program mapping internal symbol IDs to lifted bodies.
    Symbols mapped to `none` are external FFI/library functions resolved via `ext : A.EnvCtx`. -/
structure MidProg where
  fns : SymId → Option MidFn

namespace MidProg

/-- Empty lifted program (all calls dispatch externally). -/
@[expose] def empty : MidProg where
  fns := fun _ => none

/-- Insert or override an internal lifted function at `sym`. -/
@[expose] def add (P : MidProg) (sym : SymId) (mf : MidFn) : MidProg where
  fns := fun s => if s = sym then some mf else P.fns s

/-- Construct a `MidProg` from a list of `(SymId, MidFn)` entries (earlier entries take precedence). -/
@[expose] def ofList : List (SymId × MidFn) → MidProg
  | [] => empty
  | (sym, mf) :: rest => (ofList rest).add sym mf

@[simp] theorem lookup_empty (s : SymId) : empty.fns s = none := rfl

@[simp] theorem lookup_add_eq (P : MidProg) (sym : SymId) (mf : MidFn) :
    (P.add sym mf).fns sym = some mf := by
  simp [add]

@[simp] theorem lookup_add_ne (P : MidProg) {sym s : SymId} (mf : MidFn) (hne : s ≠ sym) :
    (P.add sym mf).fns s = P.fns s := by
  simp [add, hne]

end MidProg

/-- Polymorphic stack-alloca ownership with non-wrap bounds `(ab i).toNat + d.size ≤ 2^64`. -/
@[expose] def midAllocaResAux {Prop_ : Type} (L : IpmLogic Prop_) (idx : Nat) :
    List AllocaSlot → (AllocaId → BitVec 64) → Prop_
  | [], _ => L.emp
  | d :: rest, ab =>
      L.sepConj (L.pure ((ab idx).toNat + d.size ≤ 2 ^ 64))
        (L.sepConj (L.ptsToUninit (ab idx) d.size)
          (midAllocaResAux L (idx + 1) rest ab))

/-- Polymorphic stack-alloca ownership for a function's `allocas` list. -/
@[expose] def midAllocaRes {Prop_ : Type} (L : IpmLogic Prop_)
    (allocas : List AllocaSlot) (ab : AllocaId → BitVec 64) : Prop_ :=
  midAllocaResAux L 0 allocas ab

@[simp] theorem midAllocaRes_nil {Prop_ : Type} (L : IpmLogic Prop_) (ab : AllocaId → BitVec 64) :
    midAllocaRes L [] ab = L.emp := rfl

@[simp] theorem midAllocaRes_singleton {Prop_ : Type} (L : IpmLogic Prop_)
    (d : AllocaSlot) (ab : AllocaId → BitVec 64) :
    midAllocaRes L [d] ab =
      L.sepConj (L.pure ((ab 0).toNat + d.size ≤ 2 ^ 64))
        (L.sepConj (L.ptsToUninit (ab 0) d.size) L.emp) := rfl

/-! ## 2. Call-Dispatch Architecture Carrier (`midArch`) & Structural Monotonicity -/

/-- Type of an interprocedural call continuation transformer `(sym, cc, args, post) ↦ WP`. -/
abbrev CallHandler (Prop_ : Type) :=
  SymId → CallConvId → List Val → (List Val → Prop_) → Prop_

/-- Lift any `V4Arch Prop_` so direct `Op.call` / `Term.tailCall` instructions dispatch through
    `callRec` while preserving `logic`, `symAddr`, `tlsBase`, `hasCallInd`, `rawTable`, `rawRel`,
    `emitLeak`, `ditInv`, `exclFuel`, and `wpSyscall` definitionally. -/
@[expose] def midArch {Prop_ : Type} (A : V4Arch Prop_) (callRec : CallHandler Prop_) :
    V4Arch Prop_ :=
  { A with
    hasCall := fun _ext sym cc spec =>
      ∀ args, A.logic.Entails (spec.pre args) (callRec sym cc args (spec.post args)) }

/-- Pointwise entailment order on `CallHandler Prop_`. -/
@[expose] def CallHandlerLe {Prop_ : Type} (L : IpmLogic Prop_)
    (h₁ h₂ : CallHandler Prop_) : Prop :=
  ∀ sym cc args k, L.Entails (h₁ sym cc args k) (h₂ sym cc args k)

private theorem sepCallSpec_mono {Prop_ : Type} (L : IpmLogic Prop_)
    {P₁ P₂ : V4CallSpec Prop_ → Prop} (hP : ∀ s, P₁ s → P₂ s)
    (args : List Val) {k₁ k₂ : List Val → Prop_} (hk : ∀ r, L.Entails (k₁ r) (k₂ r)) :
    L.Entails
      (L.sepExistsT fun spec : V4CallSpec Prop_ =>
        L.sepConj (L.pure (P₁ spec))
          (L.sepConj (spec.pre args) (L.sepForallT fun rets => L.sepImp (spec.post args rets) (k₁ rets))))
      (L.sepExistsT fun spec : V4CallSpec Prop_ =>
        L.sepConj (L.pure (P₂ spec))
          (L.sepConj (spec.pre args) (L.sepForallT fun rets => L.sepImp (spec.post args rets) (k₂ rets)))) := by
  letI : IpmLogic Prop_ := L
  refine L.sepExistsT_elim fun spec => L.entails_trans ?_ (L.sepExistsT_intro _ spec)
  refine L.pure_sepConj_elim_left fun hSpec => L.pure_sepConj_intro_left (hP spec hSpec) ?_
  refine IpmLogic.sepConj_mono_right _ (L.sepForallT_intro fun rets => ?_)
  refine L.entails_trans (L.sepForallT_elim _ rets) (L.sepImp_intro ?_)
  exact L.entails_trans (IpmLogic.sepImp_mp _ _) (hk rets)

/-! ## 3. Link-Time Symbol/CC Relocator & Unified Arch-Pullback Metatheory -/

/-- Relocate a pure operation's `symAddr` references from function-local `SymId`s into a global
    program namespace `symMap`. -/
@[expose] def remapCorePureOp (symMap : SymId → SymId) : CorePureOp → CorePureOp
  | .symAddr s add => .symAddr (symMap s) add
  | p => p

/-- Relocate an operation's symbol and calling-convention IDs into a global program namespace. -/
@[expose] def remapOp (symMap : SymId → SymId) (ccMap : CallConvId → CallConvId) : Op → Op
  | .pure p args => .pure (remapCorePureOp symMap p) args
  | .call s cc args => .call (symMap s) (ccMap cc) args
  | .callInd t cc args => .callInd t (ccMap cc) args
  | op => op

/-- Relocate a terminator's symbol and calling-convention IDs into a global program namespace. -/
@[expose] def remapTerm (symMap : SymId → SymId) (ccMap : CallConvId → CallConvId) : Term → Term
  | .tailCall s cc args => .tailCall (symMap s) (ccMap cc) args
  | .tailCallInd t cc args => .tailCallInd t (ccMap cc) args
  | t => t

/-- Relocate every block of an independently decompiled `V4Fn` from function-local `SymId` /
    `CallConvId` indices into a shared whole-program namespace `(symMap, ccMap)`. -/
@[expose] def remapV4Fn (symMap : SymId → SymId) (ccMap : CallConvId → CallConvId)
    (fn : V4Fn) : V4Fn :=
  { fn with
    cc := ccMap fn.cc
    blocks := fn.blocks.map fun b =>
      { b with
        ops := b.ops.map (remapOp symMap ccMap)
        term := remapTerm symMap ccMap b.term } }

private abbrev withCall {Prop_ : Type} (A : V4Arch Prop_)
    (hc : A.EnvCtx → SymId → CallConvId → V4CallSpec Prop_ → Prop) : V4Arch Prop_ :=
  { A with hasCall := hc }

private theorem remapV4Fn_id (fn : V4Fn) : remapV4Fn id id fn = fn := by
  have hOp : remapOp id id = id := funext fun op => by
    cases op with
    | pure p args => cases p <;> rfl
    | _ => rfl
  have hTerm : ∀ t, remapTerm id id t = t := fun t => by cases t <;> rfl
  cases fn with
  | mk cc entry allocas blocks =>
      simp only [remapV4Fn, id_eq, V4Fn.mk.injEq, true_and]
      induction blocks with
      | nil => rfl
      | cons b rest ih =>
          simp only [List.map_cons, List.cons.injEq, ih, and_true]
          cases b; simp [hOp, hTerm]

private theorem evalCorePureOp_remapSyms (symAddrHi symAddrLo : SymId → BitVec 64)
    (symMap : SymId → SymId) (hSym : ∀ s, symAddrLo s = symAddrHi (symMap s))
    (ab : AllocaId → BitVec 64) (tls : BitVec 64) (p : CorePureOp) (args : List Val) :
    evalCorePureOp symAddrHi ab tls (remapCorePureOp symMap p) args =
      evalCorePureOp symAddrLo ab tls p args := by
  cases p <;> simp [remapCorePureOp, evalCorePureOp, hSym]

private theorem wpOp_relocate {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (hc₁ hc₂ : A.EnvCtx → SymId → CallConvId → V4CallSpec Prop_ → Prop)
    (symMap : SymId → SymId) (ccMap : CallConvId → CallConvId)
    (envHi envLo : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (hSym : ∀ s, A.symAddr envLo s = A.symAddr envHi (symMap s))
    (hCall : ∀ s cc spec, hc₁ envHi (symMap s) (ccMap cc) spec → hc₂ envLo s cc spec)
    (hCallInd : ∀ tgt cc spec, A.hasCallInd envHi tgt (ccMap cc) spec → A.hasCallInd envLo tgt cc spec)
    (op : Op) (env : List Val) {k₁ k₂ : List Val → Prop_}
    (hk : ∀ env', A.logic.Entails (k₁ env') (k₂ env')) :
    A.logic.Entails
      (wpOp (withCall A hc₁) lm envHi cfg ab onExit (remapOp symMap ccMap op) env k₁)
      (wpOp (withCall A hc₂) lm envLo cfg ab onExit op env k₂) := by
  letI : IpmLogic Prop_ := A.logic
  have hSame : ∀ o, wpOp (withCall A hc₁) lm envHi cfg ab onExit o env k₁ =
      wpOp (withCall A hc₂) lm envLo cfg ab onExit o env k₁ →
      A.logic.Entails (wpOp (withCall A hc₁) lm envHi cfg ab onExit o env k₁)
        (wpOp (withCall A hc₂) lm envLo cfg ab onExit o env k₂) :=
    fun o h => by rw [h]; exact wpOp_mono (withCall A hc₂) lm envLo cfg ab (fun _ _ h => h) o env hk
  cases op with
  | pure pop args =>
      dsimp only [remapOp, wpOp, withCall]
      rw [evalCorePureOp_remapSyms (A.symAddr envHi) (A.symAddr envLo) symMap hSym]
      cases pop with
      | bin bop w =>
          dsimp only [remapCorePureOp]; split
          · exact IpmLogic.sepConj_mono_right _ (hk _)
          · exact hk _
      | _ => dsimp only [remapCorePureOp]; exact hk _
  | call sym cc args =>
      dsimp only [remapOp, wpOp, withCall]
      exact sepCallSpec_mono A.logic (hCall sym cc) _ fun _ => hk _
  | callInd target cc args =>
      dsimp only [remapOp, wpOp, withCall]
      exact IpmLogic.sepConj_mono_right _ (sepCallSpec_mono A.logic (hCallInd _ cc) _ fun _ => hk _)
  | _ => exact hSame _ rfl

private theorem wpOps_relocate {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (hc₁ hc₂ : A.EnvCtx → SymId → CallConvId → V4CallSpec Prop_ → Prop)
    (symMap : SymId → SymId) (ccMap : CallConvId → CallConvId)
    (envHi envLo : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (hSym : ∀ s, A.symAddr envLo s = A.symAddr envHi (symMap s))
    (hCall : ∀ s cc spec, hc₁ envHi (symMap s) (ccMap cc) spec → hc₂ envLo s cc spec)
    (hCallInd : ∀ tgt cc spec, A.hasCallInd envHi tgt (ccMap cc) spec → A.hasCallInd envLo tgt cc spec)
    (ops : List Op) (env : List Val) {k₁ k₂ : List Val → Prop_}
    (hk : ∀ env', A.logic.Entails (k₁ env') (k₂ env')) :
    A.logic.Entails
      (wpOps (withCall A hc₁) lm envHi cfg ab onExit (ops.map (remapOp symMap ccMap)) env k₁)
      (wpOps (withCall A hc₂) lm envLo cfg ab onExit ops env k₂) := by
  induction ops generalizing env with
  | nil => exact hk env
  | cons op rest ih =>
      exact wpOp_relocate A lm hc₁ hc₂ symMap ccMap envHi envLo cfg ab onExit hSym hCall hCallInd op env ih

private theorem wpTerm_relocate {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (hc₁ hc₂ : A.EnvCtx → SymId → CallConvId → V4CallSpec Prop_ → Prop)
    (symMap : SymId → SymId) (ccMap : CallConvId → CallConvId)
    (envHi envLo : A.EnvCtx) (blkId : BlockId)
    (hCall : ∀ s cc spec, hc₁ envHi (symMap s) (ccMap cc) spec → hc₂ envLo s cc spec)
    (hCallInd : ∀ tgt cc spec, A.hasCallInd envHi tgt (ccMap cc) spec → A.hasCallInd envLo tgt cc spec)
    {jump₁ jump₂ : BlockId → List Val → Prop_}
    {post₁ post₂ tailPost₁ tailPost₂ : List Val → Prop_}
    (hJump : ∀ b vs, A.logic.Entails (jump₁ b vs) (jump₂ b vs))
    (hPost : ∀ vs, A.logic.Entails (post₁ vs) (post₂ vs))
    (hTail : ∀ vs, A.logic.Entails (tailPost₁ vs) (tailPost₂ vs))
    (t : Term) (env : List Val) :
    A.logic.Entails
      (wpTerm (withCall A hc₁) lm envHi blkId jump₁ post₁ tailPost₁ (remapTerm symMap ccMap t) env)
      (wpTerm (withCall A hc₂) lm envLo blkId jump₂ post₂ tailPost₂ t env) := by
  letI : IpmLogic Prop_ := A.logic
  have hSame : ∀ t', wpTerm (withCall A hc₁) lm envHi blkId jump₁ post₁ tailPost₁ t' env =
      wpTerm (withCall A hc₂) lm envLo blkId jump₁ post₁ tailPost₁ t' env →
      A.logic.Entails (wpTerm (withCall A hc₁) lm envHi blkId jump₁ post₁ tailPost₁ t' env)
        (wpTerm (withCall A hc₂) lm envLo blkId jump₂ post₂ tailPost₂ t' env) :=
    fun t' h => by rw [h]; exact wpTerm_mono (withCall A hc₂) lm envLo blkId hJump hPost hTail t' env
  cases t with
  | tailCall sym cc args =>
      dsimp only [remapTerm, wpTerm, withCall]
      exact sepCallSpec_mono A.logic (hCall sym cc) _ hTail
  | tailCallInd target cc args =>
      dsimp only [remapTerm, wpTerm, withCall]
      exact IpmLogic.sepConj_mono_right _ (sepCallSpec_mono A.logic (hCallInd _ cc) _ hTail)
  | _ => exact hSame _ rfl

private theorem wpFnTerm_relocate {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (hc₁ hc₂ : A.EnvCtx → SymId → CallConvId → V4CallSpec Prop_ → Prop)
    (symMap : SymId → SymId) (ccMap : CallConvId → CallConvId)
    (envHi envLo : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    {post₁ post₂ tailPost₁ tailPost₂ : List Val → Prop_}
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (hSym : ∀ s, A.symAddr envLo s = A.symAddr envHi (symMap s))
    (hCall : ∀ s cc spec, hc₁ envHi (symMap s) (ccMap cc) spec → hc₂ envLo s cc spec)
    (hCallInd : ∀ tgt cc spec, A.hasCallInd envHi tgt (ccMap cc) spec → A.hasCallInd envLo tgt cc spec)
    (hPost : ∀ vs, A.logic.Entails (post₁ vs) (post₂ vs))
    (hTail : ∀ vs, A.logic.Entails (tailPost₁ vs) (tailPost₂ vs))
    (args : List Val) :
    A.logic.Entails
      (wpFnTerm (withCall A hc₁) lm envHi cfg (remapV4Fn symMap ccMap fn) ab post₁ tailPost₁ onExit args)
      (wpFnTerm (withCall A hc₂) lm envLo cfg fn ab post₂ tailPost₂ onExit args) := by
  letI : IpmLogic Prop_ := A.logic
  refine wpBlockTerm_ind (withCall A hc₁) lm envHi cfg (remapV4Fn symMap ccMap fn) ab post₁ tailPost₁ onExit
    (wpBlockTerm (withCall A hc₂) lm envLo cfg fn ab post₂ tailPost₂ onExit) ?_ fn.entry args
  intro b vs
  refine A.logic.entails_trans ?_ (wpBlockTerm_unfold (withCall A hc₂) lm envLo cfg fn ab post₂ tailPost₂ onExit b vs)
  unfold wpBlockStep
  dsimp only [remapV4Fn]
  rw [List.getElem?_map]
  cases fn.blocks[b]? with
  | none => exact A.logic.entails_refl _
  | some blk =>
      dsimp only [Option.map_some]
      refine IpmLogic.sepConj_mono_right _ ?_
      exact wpOps_relocate A lm hc₁ hc₂ symMap ccMap envHi envLo cfg ab onExit hSym hCall hCallInd
        blk.ops vs.reverse fun env' =>
          wpTerm_relocate A lm hc₁ hc₂ symMap ccMap envHi envLo b hCall hCallInd
            (fun _ _ => A.logic.entails_refl _) hPost hTail blk.term env'

theorem wpFnTerm_of_call_imp {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    {c₁ c₂ : CallHandler Prop_} (hImp : CallHandlerLe A.logic c₁ c₂)
    (ext : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    {post₁ post₂ tailPost₁ tailPost₂ : List Val → Prop_}
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (hPost : ∀ vs, A.logic.Entails (post₁ vs) (post₂ vs))
    (hTail : ∀ vs, A.logic.Entails (tailPost₁ vs) (tailPost₂ vs))
    (args : List Val) :
    A.logic.Entails
      (wpFnTerm (midArch A c₁) lm ext cfg fn ab post₁ tailPost₁ onExit args)
      (wpFnTerm (midArch A c₂) lm ext cfg fn ab post₂ tailPost₂ onExit args) := by
  have h := wpFnTerm_relocate A lm (midArch A c₁).hasCall (midArch A c₂).hasCall id id ext ext cfg fn ab onExit
    (fun _ => rfl) (fun sym cc spec hSpec vs => A.logic.entails_trans (hSpec vs) (hImp sym cc vs (spec.post vs)))
    (fun _ _ _ h => h) hPost hTail args
  rw [remapV4Fn_id] at h
  exact h

/-- Architecture-bridge lemma: if `envCtx` satisfies every call spec admitted by `callRec`
    and agrees with `ext` on `symAddr` and `hasCallInd`, then `wpFnTerm (midArch A callRec)`
    directly entails `wpFnTerm A ... envCtx`. -/
theorem wpFnTerm_midArch_to_env {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (callRec : CallHandler Prop_) (ext envCtx : A.EnvCtx) (cfg : A.CallCfg)
    (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (hSym : A.symAddr ext = A.symAddr envCtx)
    (hCall : ∀ sym cc spec,
      (∀ vs, A.logic.Entails (spec.pre vs) (callRec sym cc vs (spec.post vs))) →
      A.hasCall envCtx sym cc spec)
    (hCallInd : ∀ tgt cc spec, A.hasCallInd ext tgt cc spec → A.hasCallInd envCtx tgt cc spec)
    (args : List Val) :
    A.logic.Entails
      (wpFnTerm (midArch A callRec) lm ext cfg fn ab post tailPost onExit args)
      (wpFnTerm A lm envCtx cfg fn ab post tailPost onExit args) := by
  have h := wpFnTerm_relocate A lm (midArch A callRec).hasCall A.hasCall id id ext envCtx cfg fn ab
    (post₁ := post) (post₂ := post) (tailPost₁ := tailPost) (tailPost₂ := tailPost) onExit
    (fun s => congrFun hSym.symm s) hCall hCallInd
    (fun _ => A.logic.entails_refl _) (fun _ => A.logic.entails_refl _) args
  rw [remapV4Fn_id] at h
  exact h

/-- **Link-Time Relocation Soundness (`wpFnTerm_remapSyms`)**:
    Relocating `fn`'s local symbol/CC IDs via `(symMap, ccMap)` under a global `envHi` refines
    the original `fn` under any pullback `envLo` satisfying `hSym`/`hCall`/`hCallInd`. -/
theorem wpFnTerm_remapSyms {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (symMap : SymId → SymId) (ccMap : CallConvId → CallConvId)
    (envHi envLo : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (hSym : ∀ s, A.symAddr envLo s = A.symAddr envHi (symMap s))
    (hCall : ∀ s cc spec, A.hasCall envHi (symMap s) (ccMap cc) spec → A.hasCall envLo s cc spec)
    (hCallInd : ∀ tgt cc spec, A.hasCallInd envHi tgt (ccMap cc) spec → A.hasCallInd envLo tgt cc spec)
    (args : List Val) :
    A.logic.Entails
      (wpFnTerm A lm envHi cfg (remapV4Fn symMap ccMap fn) ab post tailPost onExit args)
      (wpFnTerm A lm envLo cfg fn ab post tailPost onExit args) :=
  wpFnTerm_relocate A lm A.hasCall A.hasCall symMap ccMap envHi envLo cfg fn ab onExit
    hSym hCall hCallInd (fun _ => A.logic.entails_refl _) (fun _ => A.logic.entails_refl _) args

/-! ### Framing for `wpBlockTerm` and `wpFnTerm` (any `V4Arch`) -/

/-- Syscall framing hypothesis for `A.wpSyscall`. -/
abbrev SyscallFrameHyp {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (cfg : A.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop) : Prop :=
  ∀ R nr args k,
    A.logic.Entails
      (A.logic.sepConj R (A.wpSyscall lm cfg onExit nr args k))
      (A.wpSyscall lm cfg onExit nr args (fun r => A.logic.sepConj R (k r)))

theorem wpBlockStep_frame_l {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (hSysFrame : SyscallFrameHyp A lm cfg onExit)
    (jump : BlockId → List Val → Prop_) (R : Prop_) (blkId : BlockId) (args : List Val) :
    A.logic.Entails
      (A.logic.sepConj R (wpBlockStep A lm envCtx cfg fn ab post tailPost onExit jump blkId args))
      (wpBlockStep A lm envCtx cfg fn ab (fun vs => A.logic.sepConj R (post vs))
        (fun vs => A.logic.sepConj R (tailPost vs)) onExit
        (fun b vs => A.logic.sepConj R (jump b vs)) blkId args) := by
  letI : IpmLogic Prop_ := A.logic
  unfold wpBlockStep
  cases fn.blocks[blkId]? with
  | none =>
      rw [A.logic.sepConj_comm]
      exact A.logic.pure_sepConj_elim_left False.elim
  | some blk =>
      rw [← A.logic.sepConj_assoc, A.logic.sepConj_comm R _, A.logic.sepConj_assoc]
      refine IpmLogic.sepConj_mono_right _ ?_
      refine A.logic.entails_trans
        (wpOps_frame_l A lm envCtx cfg ab onExit hSysFrame R blk.ops args.reverse _) ?_
      refine wpOps_mono A lm envCtx cfg ab (fun _ _ h => h) blk.ops args.reverse (fun env' => ?_)
      exact wpTerm_frame_l A lm envCtx blkId jump post tailPost R blk.term env'

theorem wpBlockTerm_frame_l {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (hSysFrame : SyscallFrameHyp A lm cfg onExit)
    (R : Prop_) (blkId : BlockId) (args : List Val) :
    A.logic.Entails
      (A.logic.sepConj R (wpBlockTerm A lm envCtx cfg fn ab post tailPost onExit blkId args))
      (wpBlockTerm A lm envCtx cfg fn ab (fun vs => A.logic.sepConj R (post vs))
        (fun vs => A.logic.sepConj R (tailPost vs)) onExit blkId args) := by
  letI : IpmLogic Prop_ := A.logic
  rw [A.logic.sepConj_comm]
  refine A.logic.sepImp_elim ?_
  refine wpBlockTerm_ind A lm envCtx cfg fn ab post tailPost onExit
    (fun b vs => A.logic.sepImp R
      (wpBlockTerm A lm envCtx cfg fn ab (fun r => A.logic.sepConj R (post r))
        (fun r => A.logic.sepConj R (tailPost r)) onExit b vs)) ?_ blkId args
  intro b vs
  refine A.logic.sepImp_intro ?_
  rw [A.logic.sepConj_comm]
  refine A.logic.entails_trans
    (wpBlockStep_frame_l A lm envCtx cfg fn ab post tailPost onExit hSysFrame _ R b vs) ?_
  refine A.logic.entails_trans ?_
    (wpBlockTerm_unfold A lm envCtx cfg fn ab (fun r => A.logic.sepConj R (post r))
      (fun r => A.logic.sepConj R (tailPost r)) onExit b vs)
  refine wpBlockStep_mono A lm envCtx cfg fn ab (fun b' vs' => ?_)
    (fun _ => A.logic.entails_refl _) (fun _ => A.logic.entails_refl _) (fun _ _ h => h) b vs
  rw [A.logic.sepConj_comm]
  exact IpmLogic.sepImp_mp _ _

theorem wpFnTerm_frame_l {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fn : V4Fn) (ab : AllocaId → BitVec 64)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (hSysFrame : SyscallFrameHyp A lm cfg onExit)
    (R : Prop_) (args : List Val) :
    A.logic.Entails
      (A.logic.sepConj R (wpFnTerm A lm envCtx cfg fn ab post tailPost onExit args))
      (wpFnTerm A lm envCtx cfg fn ab (fun vs => A.logic.sepConj R (post vs))
        (fun vs => A.logic.sepConj R (tailPost vs)) onExit args) :=
  wpBlockTerm_frame_l A lm envCtx cfg fn ab post tailPost onExit hSysFrame R fn.entry args

/-! ## 3. Direct Lifted-Call Program WP (`uninitBupd`, `wpProgCallStep`, `wpProgCall`, `wpProgDepth`) -/

/-- ISA-agnostic modal closure combining basic updates (`|==>`) and uninitialized-memory
    materialization (`ptsToUninit addr len` → `∀ bs, bs.length = len → ptsTo addr .full bs`)
    over any `IpmLogic Prop_`. -/
@[expose] def uninitBupd {Prop_ : Type} (L : IpmLogic Prop_) (Q : Prop_) : Prop_ :=
  L.sepForallT fun Φ : Prop_ =>
    L.sepImp
      (L.pure
        (L.Entails Q Φ ∧
          L.Entails (L.bupd Φ) Φ ∧
          (∀ (addr : BitVec 64) (len : Nat) (P : Prop_),
            (∀ bs : List (BitVec 8), bs.length = len → L.Entails (L.sepConj (L.ptsTo addr .full bs) P) Φ) →
            L.Entails (L.sepConj (L.ptsToUninit addr len) P) Φ)))
      Φ

theorem uninitBupd_intro {Prop_ : Type} (L : IpmLogic Prop_) (Q : Prop_) :
    L.Entails Q (uninitBupd L Q) := by
  letI : IpmLogic Prop_ := L
  unfold uninitBupd
  refine L.sepForallT_intro fun Φ => L.sepImp_intro ?_
  rw [L.sepConj_comm]
  exact L.pure_sepConj_elim_left fun ⟨hQ, _, _⟩ => hQ

theorem uninitBupd_elim {Prop_ : Type} (L : IpmLogic Prop_) {Q Φ : Prop_}
    (hQ : L.Entails Q Φ)
    (hBupd : L.Entails (L.bupd Φ) Φ)
    (hMat : ∀ (addr : BitVec 64) (len : Nat) (P : Prop_),
      (∀ bs : List (BitVec 8), bs.length = len → L.Entails (L.sepConj (L.ptsTo addr .full bs) P) Φ) →
      L.Entails (L.sepConj (L.ptsToUninit addr len) P) Φ) :
    L.Entails (uninitBupd L Q) Φ := by
  letI : IpmLogic Prop_ := L
  unfold uninitBupd
  refine L.entails_trans (L.sepForallT_elim _ Φ) ?_
  refine L.entails_trans (L.pure_sepConj_intro_left (And.intro hQ (And.intro hBupd hMat)) (L.entails_refl _)) ?_
  exact IpmLogic.sepImp_mp_symm _ _

theorem uninitBupd_mono {Prop_ : Type} (L : IpmLogic Prop_) {Q₁ Q₂ : Prop_}
    (h : L.Entails Q₁ Q₂) : L.Entails (uninitBupd L Q₁) (uninitBupd L Q₂) := by
  letI : IpmLogic Prop_ := L
  unfold uninitBupd
  refine L.sepForallT_intro fun Φ => L.sepImp_intro ?_
  rw [L.sepConj_comm]
  refine L.pure_sepConj_elim_left fun ⟨hQ, hBupd, hMat⟩ => ?_
  exact uninitBupd_elim L (L.entails_trans h hQ) hBupd hMat

theorem uninitBupd_bupd {Prop_ : Type} (L : IpmLogic Prop_) (Q : Prop_) :
    L.Entails (L.bupd (uninitBupd L Q)) (uninitBupd L Q) := by
  letI : IpmLogic Prop_ := L
  unfold uninitBupd
  refine L.sepForallT_intro fun Φ => L.sepImp_intro ?_
  rw [L.sepConj_comm]
  refine L.pure_sepConj_elim_left fun ⟨hQ, hBupd, hMat⟩ => ?_
  exact L.entails_trans (L.bupd_mono (uninitBupd_elim L hQ hBupd hMat)) hBupd

theorem uninitBupd_materialize {Prop_ : Type} (L : IpmLogic Prop_)
    (addr : BitVec 64) (len : Nat) (P Q : Prop_)
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      L.Entails (L.sepConj (L.ptsTo addr .full bs) P) (uninitBupd L Q)) :
    L.Entails (L.sepConj (L.ptsToUninit addr len) P) (uninitBupd L Q) := by
  letI : IpmLogic Prop_ := L
  unfold uninitBupd
  refine L.sepForallT_intro fun Φ => L.sepImp_intro ?_
  rw [L.sepConj_comm]
  refine L.pure_sepConj_elim_left fun ⟨hQ, hBupd, hMat⟩ => ?_
  exact hMat addr len P fun bs hbs =>
    L.entails_trans (h bs hbs) (uninitBupd_elim L hQ hBupd hMat)

theorem uninitBupd_frame_l {Prop_ : Type} (L : IpmLogic Prop_) (R Q : Prop_) :
    L.Entails (L.sepConj R (uninitBupd L Q)) (uninitBupd L (L.sepConj R Q)) := by
  letI : IpmLogic Prop_ := L
  unfold uninitBupd
  refine L.sepForallT_intro fun Φ => L.sepImp_intro ?_
  rw [L.sepConj_comm]
  refine L.pure_sepConj_elim_left fun ⟨hRQ, hBupd, hMat⟩ => ?_
  rw [L.sepConj_comm]
  refine L.sepImp_elim ?_
  refine uninitBupd_elim L (Φ := L.sepImp R Φ) ?_ ?_ ?_
  · exact L.sepImp_intro (by rw [L.sepConj_comm]; exact hRQ)
  · refine L.sepImp_intro ?_
    exact L.entails_trans (L.bupd_frame_r _ R) (L.entails_trans (L.bupd_mono (IpmLogic.sepImp_mp R Φ)) hBupd)
  · intro addr len P hP
    refine L.sepImp_intro ?_
    rw [L.sepConj_assoc]
    refine hMat addr len (L.sepConj P R) fun bs hbs => ?_
    rw [← L.sepConj_assoc]
    exact L.sepImp_elim (hP bs hbs)

/-- One interprocedural call-resolution step for `(sym, cc, args, k)`, closed under `uninitBupd`:
    - If `P.fns sym = some mf` (internal lifted function): checks `mf.cc = cc`, allocates
      `midAllocaRes L mf.fn.allocas ab` for any `ab` satisfying `mf.abPred ab`, executes
      `mf.fn` directly with nested calls resolved by `callRec`, and reclaims
      `midAllocaRes L mf.fn.allocas ab` inside `|==>` before passing return values to `k`.
    - If `P.fns sym = none` (external FFI/library symbol): dispatches to `A.hasCall ext sym cc`. -/
@[expose] def wpProgCallStep {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (P : MidProg) (ext : A.EnvCtx) (cfg : A.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (callRec : CallHandler Prop_) : CallHandler Prop_ :=
  fun sym cc args k =>
    let L := A.logic
    uninitBupd L <|
      match P.fns sym with
      | some mf =>
          L.sepConj (L.pure (mf.cc = cc))
            (L.sepForallT fun ab : AllocaId → BitVec 64 =>
              L.sepImp (L.pure (mf.abPred ab))
                (L.sepImp (midAllocaRes L mf.fn.allocas ab)
                  (wpFnTerm (midArch A callRec) lm ext cfg mf.fn ab
                    (fun rets => L.bupd (L.sepConj (midAllocaRes L mf.fn.allocas ab) (k rets)))
                    (fun rets => L.bupd (L.sepConj (midAllocaRes L mf.fn.allocas ab) (k rets)))
                    onExit args)))
      | none =>
          L.sepExistsT fun spec : V4CallSpec Prop_ =>
            L.sepConj (L.pure (A.hasCall ext sym cc spec))
              (L.sepConj (spec.pre args)
                (L.sepForallT fun rets : List Val =>
                  L.sepImp (spec.post args rets) (k rets)))

/-- `wpProgCallStep` is monotone in both `callRec` and the continuation `k`. -/
theorem wpProgCallStep_mono {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (P : MidProg) (ext : A.EnvCtx) (cfg : A.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    {c₁ c₂ : CallHandler Prop_} (hImp : CallHandlerLe A.logic c₁ c₂)
    {k₁ k₂ : List Val → Prop_} (hk : ∀ r, A.logic.Entails (k₁ r) (k₂ r))
    (sym : SymId) (cc : CallConvId) (args : List Val) :
    A.logic.Entails
      (wpProgCallStep A lm P ext cfg onExit c₁ sym cc args k₁)
      (wpProgCallStep A lm P ext cfg onExit c₂ sym cc args k₂) := by
  letI : IpmLogic Prop_ := A.logic
  unfold wpProgCallStep
  refine uninitBupd_mono A.logic ?_
  cases P.fns sym with
  | some mf =>
      refine IpmLogic.sepConj_mono_right _ (A.logic.sepForallT_intro fun ab => ?_)
      refine A.logic.entails_trans (A.logic.sepForallT_elim _ ab) ?_
      refine A.logic.sepImp_intro (A.logic.entails_trans (IpmLogic.sepImp_mp _ _) ?_)
      refine A.logic.sepImp_intro (A.logic.entails_trans (IpmLogic.sepImp_mp _ _) ?_)
      have hRet : ∀ r, A.logic.Entails
          (A.logic.bupd (A.logic.sepConj (midAllocaRes A.logic mf.fn.allocas ab) (k₁ r)))
          (A.logic.bupd (A.logic.sepConj (midAllocaRes A.logic mf.fn.allocas ab) (k₂ r))) :=
        fun r => A.logic.bupd_mono (IpmLogic.sepConj_mono_right _ (hk r))
      exact wpFnTerm_of_call_imp A lm hImp ext cfg mf.fn ab onExit hRet hRet args
  | none =>
      exact sepCallSpec_mono A.logic (fun _ h => h) args hk

/-- Fuel-free total-correctness whole-program call WP (Knaster-Tarski least fixed point of
    `wpProgCallStep`). -/
@[expose] def wpProgCall {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (P : MidProg) (ext : A.EnvCtx) (cfg : A.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop) :
    CallHandler Prop_ :=
  fun sym cc args k =>
    let L := A.logic
    L.sepForallT fun (Φ : CallHandler Prop_) =>
      L.sepImp
        (L.pure (CallHandlerLe L (wpProgCallStep A lm P ext cfg onExit Φ) Φ))
        (Φ sym cc args k)

/-- Convenience alias: the program-level `V4Arch` whose direct calls dispatch via `wpProgCall`. -/
@[expose] def progArch {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (P : MidProg) (ext : A.EnvCtx) (cfg : A.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop) :
    V4Arch Prop_ :=
  midArch A (wpProgCall A lm P ext cfg onExit)

/-- Knaster-Tarski induction principle for `wpProgCall`: any post-fixed point `Φ` of
    `wpProgCallStep` is entailed by `wpProgCall`. -/
theorem wpProgCall_ind {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (P : MidProg) (ext : A.EnvCtx) (cfg : A.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (Φ : CallHandler Prop_)
    (hStep : CallHandlerLe A.logic (wpProgCallStep A lm P ext cfg onExit Φ) Φ) :
    CallHandlerLe A.logic (wpProgCall A lm P ext cfg onExit) Φ := by
  letI : IpmLogic Prop_ := A.logic
  intro sym cc args k
  refine A.logic.entails_trans (A.logic.sepForallT_elim _ Φ) ?_
  refine A.logic.entails_trans (A.logic.pure_sepConj_intro_left hStep (A.logic.entails_refl _)) ?_
  exact IpmLogic.sepImp_mp_symm _ _

/-- One-step folding law: `wpProgCallStep (wpProgCall ...) ⊢ wpProgCall ...`. -/
theorem wpProgCall_unfold {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (P : MidProg) (ext : A.EnvCtx) (cfg : A.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop) :
    CallHandlerLe A.logic
      (wpProgCallStep A lm P ext cfg onExit (wpProgCall A lm P ext cfg onExit))
      (wpProgCall A lm P ext cfg onExit) := by
  letI : IpmLogic Prop_ := A.logic
  intro sym cc args k
  unfold wpProgCall
  refine A.logic.sepForallT_intro fun Φ => A.logic.sepImp_intro ?_
  rw [A.logic.sepConj_comm]
  refine A.logic.pure_sepConj_elim_left fun hStep => ?_
  refine A.logic.entails_trans ?_ (hStep sym cc args k)
  exact wpProgCallStep_mono A lm P ext cfg onExit
    (wpProgCall_ind A lm P ext cfg onExit Φ hStep)
    (fun _ => A.logic.entails_refl _) sym cc args

/-- One-step elimination law: `wpProgCall ... ⊢ wpProgCallStep (wpProgCall ...)`. -/
theorem wpProgCall_elim {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (P : MidProg) (ext : A.EnvCtx) (cfg : A.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop) :
    CallHandlerLe A.logic
      (wpProgCall A lm P ext cfg onExit)
      (wpProgCallStep A lm P ext cfg onExit (wpProgCall A lm P ext cfg onExit)) := by
  refine wpProgCall_ind A lm P ext cfg onExit
    (wpProgCallStep A lm P ext cfg onExit (wpProgCall A lm P ext cfg onExit)) ?_
  intro sym cc args k
  exact wpProgCallStep_mono A lm P ext cfg onExit
    (wpProgCall_unfold A lm P ext cfg onExit)
    (fun _ => A.logic.entails_refl _) sym cc args

private theorem sepImp_pure_elim {Prop_ : Type} (L : IpmLogic Prop_) {φ : Prop} {Q : Prop_}
    (h : φ) : L.Entails (L.sepImp (L.pure φ) Q) Q := by
  letI : IpmLogic Prop_ := L
  exact L.entails_trans (L.pure_sepConj_intro_left h (L.entails_refl _))
    (IpmLogic.sepImp_mp_symm (L.pure φ) Q)

private theorem sepImp_emp_elim {Prop_ : Type} (L : IpmLogic Prop_) {Q : Prop_} :
    L.Entails (L.sepImp L.emp Q) Q := by
  letI : IpmLogic Prop_ := L
  have h1 : L.Entails (L.sepImp L.emp Q) (L.sepConj (L.sepImp L.emp Q) L.emp) := by
    rw [L.sepConj_emp]; exact L.entails_refl _
  exact L.entails_trans h1 (IpmLogic.sepImp_mp L.emp Q)

/-- Monotonicity of `wpProgCall` in the return continuation `k`. -/
theorem wpProgCall_mono {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (P : MidProg) (ext : A.EnvCtx) (cfg : A.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    {sym : SymId} {cc : CallConvId} {args : List Val}
    {k₁ k₂ : List Val → Prop_} (hk : ∀ r, A.logic.Entails (k₁ r) (k₂ r)) :
    A.logic.Entails
      (wpProgCall A lm P ext cfg onExit sym cc args k₁)
      (wpProgCall A lm P ext cfg onExit sym cc args k₂) := by
  letI : IpmLogic Prop_ := A.logic
  let Φ : CallHandler Prop_ := fun s c vs k =>
    A.logic.sepForallT fun k' : List Val → Prop_ =>
      A.logic.sepImp (A.logic.pure (∀ r, A.logic.Entails (k r) (k' r)))
        (wpProgCall A lm P ext cfg onExit s c vs k')
  have hToWp : CallHandlerLe A.logic Φ (wpProgCall A lm P ext cfg onExit) := by
    intro s c vs k
    exact A.logic.entails_trans (A.logic.sepForallT_elim _ k)
      (sepImp_pure_elim A.logic (fun _ => A.logic.entails_refl _))
  have hStep : CallHandlerLe A.logic (wpProgCallStep A lm P ext cfg onExit Φ) Φ := by
    intro s c vs k
    refine A.logic.sepForallT_intro fun k' => A.logic.sepImp_intro ?_
    rw [A.logic.sepConj_comm]
    refine A.logic.pure_sepConj_elim_left fun hk' => ?_
    refine A.logic.entails_trans ?_ (wpProgCall_unfold A lm P ext cfg onExit s c vs k')
    exact wpProgCallStep_mono A lm P ext cfg onExit hToWp hk' s c vs
  have hInd := wpProgCall_ind A lm P ext cfg onExit Φ hStep sym cc args k₁
  refine A.logic.entails_trans hInd ?_
  refine A.logic.entails_trans (A.logic.sepForallT_elim _ k₂) ?_
  exact sepImp_pure_elim A.logic hk

/-- Separation-logic framing for `wpProgCall`: any frame `R` passes transparently across calls. -/
theorem wpProgCall_frame_l {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (P : MidProg) (ext : A.EnvCtx) (cfg : A.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (hSysFrame : SyscallFrameHyp A lm cfg onExit)
    (sym : SymId) (cc : CallConvId) (args : List Val) (k : List Val → Prop_) (R : Prop_) :
    A.logic.Entails
      (A.logic.sepConj R (wpProgCall A lm P ext cfg onExit sym cc args k))
      (wpProgCall A lm P ext cfg onExit sym cc args (fun r => A.logic.sepConj R (k r))) := by
  letI : IpmLogic Prop_ := A.logic
  let Φ : CallHandler Prop_ := fun s c vs k' =>
    A.logic.sepForallT fun R' : Prop_ =>
      A.logic.sepImp R' (wpProgCall A lm P ext cfg onExit s c vs (fun r => A.logic.sepConj R' (k' r)))
  have hToWp : CallHandlerLe A.logic Φ (wpProgCall A lm P ext cfg onExit) := by
    intro s c vs k'
    refine A.logic.entails_trans (A.logic.sepForallT_elim _ A.logic.emp) ?_
    refine A.logic.entails_trans (sepImp_emp_elim A.logic) ?_
    exact wpProgCall_mono A lm P ext cfg onExit fun r => by
      rw [A.logic.emp_sepConj]; exact A.logic.entails_refl _
  have hStep : CallHandlerLe A.logic (wpProgCallStep A lm P ext cfg onExit Φ) Φ := by
    intro s c vs k'
    refine A.logic.sepForallT_intro fun R' => A.logic.sepImp_intro ?_
    refine A.logic.entails_trans ?_ (wpProgCall_unfold A lm P ext cfg onExit s c vs _)
    unfold wpProgCallStep
    rw [A.logic.sepConj_comm]
    refine A.logic.entails_trans (uninitBupd_frame_l A.logic R' _) (uninitBupd_mono A.logic ?_)
    rw [A.logic.sepConj_comm]
    cases P.fns s with
    | some mf =>
        rw [A.logic.sepConj_assoc]
        refine A.logic.pure_sepConj_elim_left fun hcc => ?_
        refine A.logic.pure_sepConj_intro_left hcc ?_
        refine A.logic.sepForallT_intro fun ab => ?_
        refine A.logic.entails_trans (IpmLogic.sepConj_mono_left _ (A.logic.sepForallT_elim _ ab)) ?_
        refine A.logic.sepImp_intro ?_
        rw [A.logic.sepConj_comm]
        refine A.logic.pure_sepConj_elim_left fun hab => ?_
        refine A.logic.entails_trans (IpmLogic.sepConj_mono_left _ (sepImp_pure_elim A.logic hab)) ?_
        refine A.logic.sepImp_intro ?_
        rw [A.logic.sepConj_assoc, A.logic.sepConj_comm R' _, ← A.logic.sepConj_assoc]
        refine A.logic.entails_trans (IpmLogic.sepConj_mono_left _ (IpmLogic.sepImp_mp _ _)) ?_
        rw [A.logic.sepConj_comm]
        refine A.logic.entails_trans
          (wpFnTerm_frame_l (midArch A Φ) lm ext cfg mf.fn ab _ _ onExit hSysFrame R' vs) ?_
        have hRet : ∀ r, A.logic.Entails
            (A.logic.sepConj R' (A.logic.bupd (A.logic.sepConj (midAllocaRes A.logic mf.fn.allocas ab) (k' r))))
            (A.logic.bupd (A.logic.sepConj (midAllocaRes A.logic mf.fn.allocas ab) (A.logic.sepConj R' (k' r)))) := fun r => by
          refine A.logic.entails_trans (A.logic.bupd_frame_l _ _) (A.logic.bupd_mono ?_)
          rw [← A.logic.sepConj_assoc, A.logic.sepConj_comm R' _, A.logic.sepConj_assoc]
          exact A.logic.entails_refl _
        exact wpFnTerm_of_call_imp A lm hToWp ext cfg mf.fn ab onExit hRet hRet vs
    | none =>
        rw [A.logic.sepExistsT_sepConj_left]
        refine A.logic.sepExistsT_elim fun spec => ?_
        refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ spec)
        rw [A.logic.sepConj_assoc]
        refine A.logic.pure_sepConj_elim_left fun hExt => ?_
        refine A.logic.pure_sepConj_intro_left hExt ?_
        rw [A.logic.sepConj_assoc]
        refine IpmLogic.sepConj_mono_right _ (A.logic.sepForallT_intro fun rets => ?_)
        refine A.logic.entails_trans (IpmLogic.sepConj_mono_left _ (A.logic.sepForallT_elim _ rets)) ?_
        refine A.logic.sepImp_intro ?_
        rw [A.logic.sepConj_assoc, A.logic.sepConj_comm R' _, ← A.logic.sepConj_assoc]
        refine A.logic.entails_trans (IpmLogic.sepConj_mono_left _ (IpmLogic.sepImp_mp _ _)) ?_
        rw [A.logic.sepConj_comm]
        exact A.logic.entails_refl _
  rw [A.logic.sepConj_comm]
  refine A.logic.entails_trans (IpmLogic.sepConj_mono_left _ (wpProgCall_ind A lm P ext cfg onExit Φ hStep sym cc args k)) ?_
  refine A.logic.entails_trans (IpmLogic.sepConj_mono_left _ (A.logic.sepForallT_elim _ R)) ?_
  exact IpmLogic.sepImp_mp _ _

/-- `wpProgCall` absorbs basic updates (`|==> wpProgCall ... ⊢ wpProgCall ...`). -/
theorem wpProgCall_bupd_elim {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (P : MidProg) (ext : A.EnvCtx) (cfg : A.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (sym : SymId) (cc : CallConvId) (args : List Val) (k : List Val → Prop_) :
    A.logic.Entails
      (A.logic.bupd (wpProgCall A lm P ext cfg onExit sym cc args k))
      (wpProgCall A lm P ext cfg onExit sym cc args k) := by
  refine A.logic.entails_trans (A.logic.bupd_mono (wpProgCall_elim A lm P ext cfg onExit sym cc args k)) ?_
  refine A.logic.entails_trans ?_ (wpProgCall_unfold A lm P ext cfg onExit sym cc args k)
  unfold wpProgCallStep
  exact uninitBupd_bupd A.logic _

/-- `wpProgCall` allows materializing `ptsToUninit addr len` into arbitrary initialized bytes
    `bs` (`bs.length = len`) at any function entry or call boundary. -/
theorem wpProgCall_materialize_uninit {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (P : MidProg) (ext : A.EnvCtx) (cfg : A.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (sym : SymId) (cc : CallConvId) (args : List Val) (k : List Val → Prop_)
    (addr : BitVec 64) (len : Nat) (R : Prop_)
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      A.logic.Entails (A.logic.sepConj (A.logic.ptsTo addr .full bs) R)
        (wpProgCall A lm P ext cfg onExit sym cc args k)) :
    A.logic.Entails (A.logic.sepConj (A.logic.ptsToUninit addr len) R)
      (wpProgCall A lm P ext cfg onExit sym cc args k) := by
  refine A.logic.entails_trans ?_ (wpProgCall_unfold A lm P ext cfg onExit sym cc args k)
  unfold wpProgCallStep
  exact uninitBupd_materialize A.logic addr len R _ fun bs hbs =>
    A.logic.entails_trans (h bs hbs) (wpProgCall_elim A lm P ext cfg onExit sym cc args k)

instance instElimBupdWpProgCall {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (P : MidProg) (ext : A.EnvCtx) (cfg : A.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (sym : SymId) (cc : CallConvId) (args : List Val) (k : List Val → Prop_) :
    @ElimBupd Prop_ A.logic (wpProgCall A lm P ext cfg onExit sym cc args k) :=
  @ElimBupd.mk Prop_ A.logic _ (wpProgCall_bupd_elim A lm P ext cfg onExit sym cc args k)

instance instElimUninitWpProgCall {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (P : MidProg) (ext : A.EnvCtx) (cfg : A.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (sym : SymId) (cc : CallConvId) (args : List Val) (k : List Val → Prop_) :
    @ElimUninit Prop_ A.logic (wpProgCall A lm P ext cfg onExit sym cc args k) :=
  @ElimUninit.mk Prop_ A.logic _ fun addr len R h =>
    wpProgCall_materialize_uninit A lm P ext cfg onExit sym cc args k addr len R h

/-! ## 5. Depth-Indexed Whole-Program Call WP (`wpProgCallN`) for `frameSize > 0` Recursion -/

/-- Depth-indexed call WP over `P : MidProg`:
    - Depth `0`: external calls (`P.fns sym = none`) dispatch to `A.hasCall ext`; internal calls
      are forbidden (`L.pure False`).
    - Depth `d + 1`: one unfolding of `wpProgCallStep` with nested calls handled at depth `d`.
    Enables depth-indexed stack bounds `stackOf : Nat → SymId → Nat` for self-recursive and
    mutually-recursive functions with non-zero stack frames (`frameSize > 0`). -/
@[expose] def wpProgCallN {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (P : MidProg) (ext : A.EnvCtx) (cfg : A.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop) :
    Nat → CallHandler Prop_
  | 0 => fun sym cc args k =>
      let L := A.logic
      uninitBupd L <|
        match P.fns sym with
        | some _ => L.pure False
        | none =>
            L.sepExistsT fun spec : V4CallSpec Prop_ =>
              L.sepConj (L.pure (A.hasCall ext sym cc spec))
                (L.sepConj (spec.pre args)
                  (L.sepForallT fun rets : List Val =>
                    L.sepImp (spec.post args rets) (k rets)))
  | d + 1 => wpProgCallStep A lm P ext cfg onExit (wpProgCallN A lm P ext cfg onExit d)

/-- Convenience alias: the program-level `V4Arch` whose direct calls dispatch via `wpProgCallN ... d`. -/
@[expose] def progArchN {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (P : MidProg) (ext : A.EnvCtx) (cfg : A.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (d : Nat) : V4Arch Prop_ :=
  midArch A (wpProgCallN A lm P ext cfg onExit d)

theorem wpProgCallN_mono_k {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (P : MidProg) (ext : A.EnvCtx) (cfg : A.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (d : Nat) {k₁ k₂ : List Val → Prop_} (hk : ∀ r, A.logic.Entails (k₁ r) (k₂ r))
    (sym : SymId) (cc : CallConvId) (args : List Val) :
    A.logic.Entails
      (wpProgCallN A lm P ext cfg onExit d sym cc args k₁)
      (wpProgCallN A lm P ext cfg onExit d sym cc args k₂) := by
  cases d with
  | zero =>
      unfold wpProgCallN
      refine uninitBupd_mono A.logic ?_
      cases P.fns sym with
      | some _ => exact A.logic.entails_refl _
      | none => exact sepCallSpec_mono A.logic (fun _ h => h) args hk
  | succ d =>
      exact wpProgCallStep_mono A lm P ext cfg onExit
        (fun _ _ _ _ => A.logic.entails_refl _) hk sym cc args

theorem wpProgCallN_step_le {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (P : MidProg) (ext : A.EnvCtx) (cfg : A.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (d : Nat) :
    CallHandlerLe A.logic
      (wpProgCallN A lm P ext cfg onExit d)
      (wpProgCallN A lm P ext cfg onExit (d + 1)) := by
  induction d with
  | zero =>
      intro sym cc args k
      unfold wpProgCallN wpProgCallStep
      refine uninitBupd_mono A.logic ?_
      cases P.fns sym with
      | some _ => exact A.logic.pure_elim False.elim
      | none => exact A.logic.entails_refl _
  | succ d ih =>
      intro sym cc args k
      exact wpProgCallStep_mono A lm P ext cfg onExit ih (fun _ => A.logic.entails_refl _) sym cc args

theorem wpProgCallN_mono_depth {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (P : MidProg) (ext : A.EnvCtx) (cfg : A.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    {d₁ d₂ : Nat} (hLe : d₁ ≤ d₂) :
    CallHandlerLe A.logic
      (wpProgCallN A lm P ext cfg onExit d₁)
      (wpProgCallN A lm P ext cfg onExit d₂) := by
  induction hLe with
  | refl => exact fun _ _ _ _ => A.logic.entails_refl _
  | @step m _ ih =>
      intro sym cc args k
      exact A.logic.entails_trans (ih sym cc args k) (wpProgCallN_step_le A lm P ext cfg onExit m sym cc args k)

theorem wpProgCallN_le_wpProgCall {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (P : MidProg) (ext : A.EnvCtx) (cfg : A.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (d : Nat) :
    CallHandlerLe A.logic
      (wpProgCallN A lm P ext cfg onExit d)
      (wpProgCall A lm P ext cfg onExit) := by
  induction d with
  | zero =>
      intro sym cc args k
      refine A.logic.entails_trans ?_ (wpProgCall_unfold A lm P ext cfg onExit sym cc args k)
      unfold wpProgCallN wpProgCallStep
      refine uninitBupd_mono A.logic ?_
      cases P.fns sym with
      | some _ => exact A.logic.pure_elim False.elim
      | none => exact A.logic.entails_refl _
  | succ d ih =>
      intro sym cc args k
      refine A.logic.entails_trans ?_ (wpProgCall_unfold A lm P ext cfg onExit sym cc args k)
      exact wpProgCallStep_mono A lm P ext cfg onExit ih (fun _ => A.logic.entails_refl _) sym cc args

theorem wpProgCallN_bupd_elim {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (P : MidProg) (ext : A.EnvCtx) (cfg : A.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (d : Nat) (sym : SymId) (cc : CallConvId) (args : List Val) (k : List Val → Prop_) :
    A.logic.Entails
      (A.logic.bupd (wpProgCallN A lm P ext cfg onExit d sym cc args k))
      (wpProgCallN A lm P ext cfg onExit d sym cc args k) := by
  cases d with
  | zero => unfold wpProgCallN; exact uninitBupd_bupd A.logic _
  | succ d => unfold wpProgCallN wpProgCallStep; exact uninitBupd_bupd A.logic _

theorem wpProgCallN_materialize_uninit {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (P : MidProg) (ext : A.EnvCtx) (cfg : A.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (d : Nat) (sym : SymId) (cc : CallConvId) (args : List Val) (k : List Val → Prop_)
    (addr : BitVec 64) (len : Nat) (R : Prop_)
    (h : ∀ bs : List (BitVec 8), bs.length = len →
      A.logic.Entails (A.logic.sepConj (A.logic.ptsTo addr .full bs) R)
        (wpProgCallN A lm P ext cfg onExit d sym cc args k)) :
    A.logic.Entails (A.logic.sepConj (A.logic.ptsToUninit addr len) R)
      (wpProgCallN A lm P ext cfg onExit d sym cc args k) := by
  cases d with
  | zero =>
      unfold wpProgCallN
      exact uninitBupd_materialize A.logic addr len R _ fun bs hbs => h bs hbs
  | succ d =>
      unfold wpProgCallN wpProgCallStep
      exact uninitBupd_materialize A.logic addr len R _ fun bs hbs => h bs hbs

theorem wpProgCallN_frame_l {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (P : MidProg) (ext : A.EnvCtx) (cfg : A.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (hSysFrame : ∀ R nr args k,
      A.logic.Entails (A.logic.sepConj R (A.wpSyscall lm cfg onExit nr args k))
        (A.wpSyscall lm cfg onExit nr args fun v => A.logic.sepConj R (k v)))
    (d : Nat) (R : Prop_) (sym : SymId) (cc : CallConvId) (args : List Val)
    (k : List Val → Prop_) :
    A.logic.Entails
      (A.logic.sepConj R (wpProgCallN A lm P ext cfg onExit d sym cc args k))
      (wpProgCallN A lm P ext cfg onExit d sym cc args fun rets => A.logic.sepConj R (k rets)) := by
  letI : IpmLogic Prop_ := A.logic
  have hExtFrame :
      A.logic.Entails
        (A.logic.sepConj R
          (A.logic.sepExistsT fun spec : V4CallSpec Prop_ =>
            A.logic.sepConj (A.logic.pure (A.hasCall ext sym cc spec))
              (A.logic.sepConj (spec.pre args)
                (A.logic.sepForallT fun rets : List Val =>
                  A.logic.sepImp (spec.post args rets) (k rets)))))
        (A.logic.sepExistsT fun spec : V4CallSpec Prop_ =>
          A.logic.sepConj (A.logic.pure (A.hasCall ext sym cc spec))
            (A.logic.sepConj (spec.pre args)
              (A.logic.sepForallT fun rets : List Val =>
                A.logic.sepImp (spec.post args rets) (A.logic.sepConj R (k rets))))) := by
    rw [A.logic.sepConj_comm, A.logic.sepExistsT_sepConj_left]
    refine A.logic.sepExistsT_elim fun spec => ?_
    refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ spec)
    rw [A.logic.sepConj_assoc]
    refine A.logic.pure_sepConj_elim_left fun hExt => ?_
    refine A.logic.pure_sepConj_intro_left hExt ?_
    rw [A.logic.sepConj_assoc]
    refine IpmLogic.sepConj_mono_right _ (A.logic.sepForallT_intro fun rets => ?_)
    refine A.logic.entails_trans (IpmLogic.sepConj_mono_left _ (A.logic.sepForallT_elim _ rets)) ?_
    refine A.logic.sepImp_intro ?_
    rw [A.logic.sepConj_assoc, A.logic.sepConj_comm R _, ← A.logic.sepConj_assoc]
    refine A.logic.entails_trans (IpmLogic.sepConj_mono_left _ (IpmLogic.sepImp_mp _ _)) ?_
    rw [A.logic.sepConj_comm]; exact A.logic.entails_refl _
  cases d with
  | zero =>
      unfold wpProgCallN
      refine A.logic.entails_trans (uninitBupd_frame_l A.logic R _) (uninitBupd_mono A.logic ?_)
      cases P.fns sym with
      | some _ =>
          dsimp only; rw [A.logic.sepConj_comm]
          exact A.logic.pure_sepConj_elim_left False.elim
      | none => exact hExtFrame
  | succ d =>
      unfold wpProgCallN wpProgCallStep
      refine A.logic.entails_trans (uninitBupd_frame_l A.logic R _) (uninitBupd_mono A.logic ?_)
      cases P.fns sym with
      | some mf =>
          dsimp only; rw [A.logic.sepConj_comm, A.logic.sepConj_assoc]
          refine A.logic.pure_sepConj_elim_left fun hCc => ?_
          refine A.logic.pure_sepConj_intro_left hCc ?_
          rw [A.logic.sepConj_comm]
          refine A.logic.sepForallT_intro fun ab => ?_
          refine A.logic.entails_trans (IpmLogic.sepConj_mono_right _ (A.logic.sepForallT_elim _ ab)) ?_
          refine A.logic.sepImp_intro ?_
          rw [A.logic.sepConj_assoc]
          refine A.logic.entails_trans (IpmLogic.sepConj_mono_right R (IpmLogic.sepImp_mp _ _)) ?_
          refine A.logic.sepImp_intro ?_
          rw [A.logic.sepConj_assoc]
          refine A.logic.entails_trans (IpmLogic.sepConj_mono_right R (IpmLogic.sepImp_mp _ _)) ?_
          refine A.logic.entails_trans
            (wpFnTerm_frame_l (midArch A (wpProgCallN A lm P ext cfg onExit d)) lm ext cfg mf.fn ab _ _ onExit hSysFrame R args) ?_
          have hRet : ∀ r, A.logic.Entails
              (A.logic.sepConj R (A.logic.bupd (A.logic.sepConj (midAllocaRes A.logic mf.fn.allocas ab) (k r))))
              (A.logic.bupd (A.logic.sepConj (midAllocaRes A.logic mf.fn.allocas ab) (A.logic.sepConj R (k r)))) := fun r => by
            refine A.logic.entails_trans (A.logic.bupd_frame_l _ _) (A.logic.bupd_mono ?_)
            rw [← A.logic.sepConj_assoc, A.logic.sepConj_comm R _, A.logic.sepConj_assoc]
            exact A.logic.entails_refl _
          exact wpFnTerm_of_call_imp A lm (fun _ _ _ _ => A.logic.entails_refl _) ext cfg mf.fn ab onExit hRet hRet args
      | none => exact hExtFrame

instance instElimBupdWpProgCallN {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (P : MidProg) (ext : A.EnvCtx) (cfg : A.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (d : Nat) (sym : SymId) (cc : CallConvId) (args : List Val) (k : List Val → Prop_) :
    @ElimBupd Prop_ A.logic (wpProgCallN A lm P ext cfg onExit d sym cc args k) :=
  @ElimBupd.mk Prop_ A.logic _ (wpProgCallN_bupd_elim A lm P ext cfg onExit d sym cc args k)

instance instElimUninitWpProgCallN {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (P : MidProg) (ext : A.EnvCtx) (cfg : A.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (d : Nat) (sym : SymId) (cc : CallConvId) (args : List Val) (k : List Val → Prop_) :
    @ElimUninit Prop_ A.logic (wpProgCallN A lm P ext cfg onExit d sym cc args k) :=
  @ElimUninit.mk Prop_ A.logic _ fun addr len R h =>
    wpProgCallN_materialize_uninit A lm P ext cfg onExit d sym cc args k addr len R h

end ProofLib.Core.V5
