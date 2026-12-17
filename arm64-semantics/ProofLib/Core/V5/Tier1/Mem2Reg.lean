/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V5.CorePureEval
public import ProofLib.Core.V5.Tier1.FuncBuf
public import ProofLib.Core.V5.Tier1.Mem2RegAllocas
import ProofLib.Core.V4.WP.Algebra
import ProofLib.Core.V4.Core.Eval

/-!
# Verified Sub-Slot `mem2reg`, Compositional Promoted-State WP, & Pure-Buffer Execution (`Mem2Reg`)

ISA-agnostic (zero architecture-specific imports) stack-promotion pass and compositional reasoning
layer over `FuncM` and `BufMem`:
1. **Abstract pointer soundness** (`AbsPtr.matches`, `AbsEnvMatches`, `evalAbsPure_sound`)
   connecting the decidable intra- and inter-block `AbsPtr` analysis in `Mem2RegAllocas` to concrete
   V4 environments.
2. **Promoted IR & `FuncM` semantics** (`PromotedOp`, `PromotedBlock`, `PromotedFn`, `promoteFn`,
   `evalPromotedOps`, `evalPromotedBlockStep`, `runPromotedBlock`, `runPromotedFn`) promoting
   direct scalar stack accesses to pure local registers and lifting out-parameter calls.
3. **One-time simulation soundness** (`evalPromotedOps_sound`, `mem2reg_blockStep_sound`,
   `mem2reg_wpFnTerm_intro`, `mem2reg_wpFnTerm_noKept`) polymorphic over any `A : V4Arch Prop_`,
   automatically reclaiming promoted stack cells and padding into `|==> boundedAllocas` on exit.
4. **Compositional promoted-state WP** (`wpPromotedBlock`, `wpPromotedBlock_step`,
   `wpPromotedBlock_step_blk[_noKept]`, `wpPromotedBlock_loop_nat`,
   `wpFnTerm_of_wpPromotedBlock[_noKept]`).
5. **Pure-buffer block execution & helpers** (`BufReaches` with `step_blk`, `loop_nat`,
   `wpPromotedBlock_of_bufReaches`, `wpFnTerm_of_bufReaches[_noKept]`,
   `wpFnTerm_of_pureReaches`, plus symbolic `BufCell`/`BufMem`/`BufFuncMReaches` read/write lemmas).
-/

public section

set_option autoImplicit false

namespace ProofLib.Core.V5

open ProofLib.V4
open AtomSep (Dfrac)
open AtomSep.IPM (IpmLogic)

/-! ## 1. Abstract Pointer Soundness (`AbsPtr.matches`, `AbsEnvMatches`) -/

@[expose] def AbsPtr.matches (ab : AllocaId → BitVec 64) : AbsPtr → Val → Prop
  | .unknown, _ => True
  | .const64 c, v => v = .int .w64 c
  | .alloca s off, v => v = .int .w64 (ab s + off)

theorem AbsPtr.le_sound {ab : AllocaId → BitVec 64} {a b : AbsPtr} {v : Val}
    (hLe : a.le b = true) (hA : a.matches ab v) : b.matches ab v := by
  cases a <;> cases b <;> simp [AbsPtr.le] at hLe
  all_goals try exact trivial
  all_goals try (subst hLe; exact hA)
  · rcases hLe with ⟨rfl, rfl⟩; exact hA

@[expose] def AbsEnvMatches (ab : AllocaId → BitVec 64) (aenv : List AbsPtr)
    (env : List Val) : Prop :=
  ∀ v : VarId, (absEnvGet aenv v).matches ab (envGet env v)

theorem absEnvMatches_nil (ab : AllocaId → BitVec 64) (env : List Val) :
    AbsEnvMatches ab [] env := fun _ => trivial

theorem absEnvMatches_cons {ab : AllocaId → BitVec 64} {a : AbsPtr} {x : Val}
    {aenv : List AbsPtr} {env : List Val}
    (hHead : a.matches ab x) (hTail : AbsEnvMatches ab aenv env) :
    AbsEnvMatches ab (a :: aenv) (x :: env) := by
  intro v
  cases v with
  | zero => exact hHead
  | succ n => exact hTail n

theorem absEnvMatches_append_unknown {ab : AllocaId → BitVec 64} {r : Nat}
    {aenv : List AbsPtr} {xs env : List Val}
    (hLen : xs.length = r) (hTail : AbsEnvMatches ab aenv env) :
    AbsEnvMatches ab (List.replicate r .unknown ++ aenv) (xs ++ env) := by
  induction xs generalizing r with
  | nil => subst hLen; exact hTail
  | cons x rest ih =>
      cases r with
      | zero => simp at hLen
      | succ k =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hLen
          simp only [List.replicate_succ, List.cons_append]
          exact absEnvMatches_cons trivial (ih hLen)

theorem absEnvMatches_of_all_unknown {ab : AllocaId → BitVec 64} {aenv : List AbsPtr}
    (hAll : aenv.all (· == .unknown) = true) (env : List Val) :
    AbsEnvMatches ab aenv env := by
  intro v
  unfold absEnvGet
  cases hG : aenv[v]? with
  | none => simp [List.getD, hG, AbsPtr.matches]
  | some a =>
      have hMem : a ∈ aenv := List.mem_of_getElem? hG
      have hEq : a = .unknown := beq_iff_eq.mp (List.all_eq_true.mp hAll a hMem)
      simp [List.getD, hG, hEq, AbsPtr.matches]

theorem evalAbsPure_sound (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (op : CorePureOp) (args : List VarId)
    (aenv : List AbsPtr) (env : List Val) (hEnv : AbsEnvMatches ab aenv env) :
    (evalAbsPure op args aenv).matches ab
      (evalCorePureOp symAddr ab tls op (envGetList env args)) := by
  cases op with
  | const w c => cases w <;> first | rfl | trivial
  | allocaAddr _ _ => rfl
  | bin bop w =>
      cases w with
      | w8 | w16 | w32 => cases bop <;> trivial
      | w64 =>
          rcases args with _ | ⟨a, _ | ⟨b, _ | ⟨_, _⟩⟩⟩
          · cases bop <;> trivial
          · cases bop <;> trivial
          · have ha := hEnv a
            have hb := hEnv b
            cases bop with
            | add =>
                dsimp only [evalAbsPure]
                cases hA : absEnvGet aenv a <;> cases hB : absEnvGet aenv b <;>
                  rw [hA] at ha <;> rw [hB] at hb <;> dsimp only [AbsPtr.matches] at ha hb ⊢ <;>
                  try trivial
                all_goals simp only [evalCorePureOp, envGetList, List.map_cons, List.map_nil,
                  argAt, List.getD_cons_zero, List.getD_cons_succ, ha, hb, Val.asInt_int, evalBinOp]
                · congr 1; rw [BitVec.add_comm _ (ab _ + _), BitVec.add_assoc]
                · rw [BitVec.add_assoc]
            | sub =>
                dsimp only [evalAbsPure]
                cases hA : absEnvGet aenv a <;> cases hB : absEnvGet aenv b <;>
                  rw [hA] at ha <;> rw [hB] at hb <;> dsimp only [AbsPtr.matches] at ha hb ⊢ <;>
                  try trivial
                all_goals simp only [evalCorePureOp, envGetList, List.map_cons, List.map_nil,
                  argAt, List.getD_cons_zero, List.getD_cons_succ, ha, hb, Val.asInt_int, evalBinOp]
                congr 1; rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
            | or =>
                dsimp only [evalAbsPure]
                cases hA : absEnvGet aenv a <;> cases hB : absEnvGet aenv b <;>
                  rw [hA] at ha <;> rw [hB] at hb <;> dsimp only [AbsPtr.matches] at ha hb <;>
                  dsimp only <;> try trivial
                all_goals
                  split
                  · next hz =>
                    have hz' := beq_iff_eq.mp hz
                    subst hz'
                    simp only [AbsPtr.matches, evalCorePureOp, envGetList, List.map_cons, List.map_nil,
                      argAt, List.getD_cons_zero, List.getD_cons_succ, ha, hb, Val.asInt_int,
                      evalBinOp, BitVec.zero_or, BitVec.or_zero]
                  · trivial
            | _ => trivial
          · cases bop <;> trivial
  | _ => trivial

/-! ## 2. Promoted IR (`PromotedOp`, `PromotedBlock`, `PromotedFn`) & Promotion Pass -/

/-- Operations after `mem2reg`: promoted scalar loads/stores become pure register ops,
    calls with known `retArities` preserve `AbsPtr`, and calls passing promoted stack-field
    addresses become `liftedCall`s returning updated register values directly into `RegEnv`. -/
inductive PromotedOp where
  | orig (op : Op)
  | regLoad (idx : Nat) (w : MemW)
  | regStore (idx : Nat) (w : MemW) (val : VarId)
  | callGuard (sym : SymId) (cc : CallConvId) (args : List VarId) (retArity : Nat)
  | callIndGuard (tgt : VarId) (cc : CallConvId) (args : List VarId) (retArity : Nat)
  | liftedCall (sym : SymId) (cc : CallConvId) (args : List VarId)
      (outFields : List (Nat × PromotedField)) (retArity? : Option Nat)
  deriving DecidableEq, Repr

structure PromotedBlock where
  params : List Ty
  ops    : List PromotedOp
  term   : Term
  deriving DecidableEq, Repr

structure PromotedFn where
  cc      : CallConvId
  entry   : BlockId := 0
  allocas : List AllocaSlot := []
  plan    : Mem2RegPlan := {}
  blocks  : List PromotedBlock
  deriving DecidableEq, Repr

/-- Find the promoted field index matching `(slot, off, w)` exactly. -/
@[expose] def findPromotedField (fields : List PromotedField) (s : AllocaId)
    (off : BitVec 64) (w : MemW) : Option Nat :=
  let rec go (i : Nat) : List PromotedField → Option Nat
    | [] => none
    | f :: fs =>
        if f.slot == s && BitVec.ofNat 64 f.off == off && f.w == w then some i
        else go (i + 1) fs
  go 0 fields

/-- Find the promoted field `(idx, f)` matching `(slot, off)` (for lifting out-param calls). -/
@[expose] def findPromotedFieldAt (fields : List PromotedField) (s : AllocaId)
    (off : BitVec 64) : Option (Nat × PromotedField) :=
  let rec go (i : Nat) : List PromotedField → Option (Nat × PromotedField)
    | [] => none
    | f :: fs =>
        if f.slot == s && BitVec.ofNat 64 f.off == off then some (i, f)
        else go (i + 1) fs
  go 0 fields

private theorem findPromotedField_go_spec (s : AllocaId) (off : BitVec 64) (w : MemW) :
    ∀ (i : Nat) (fs : List PromotedField) (idx : Nat),
      findPromotedField.go s off w i fs = some idx →
      ∃ k f, idx = i + k ∧ fs[k]? = some f ∧ f.slot = s ∧ BitVec.ofNat 64 f.off = off ∧ f.w = w := by
  intro i fs
  induction fs generalizing i with
  | nil => intro _ h; simp [findPromotedField.go] at h
  | cons f fs ih =>
      intro idx h
      simp only [findPromotedField.go] at h
      split at h
      · next hCond =>
          injection h with hEq
          simp only [Bool.and_eq_true, beq_iff_eq] at hCond
          exact ⟨0, f, by omega, rfl, hCond.1.1, hCond.1.2, hCond.2⟩
      · obtain ⟨k, f', hIdx, hGet, hs, ho, hw⟩ := ih (i + 1) idx h
        exact ⟨k + 1, f', by omega, hGet, hs, ho, hw⟩

theorem findPromotedField_spec {fields : List PromotedField} {s : AllocaId}
    {off : BitVec 64} {w : MemW} {idx : Nat}
    (h : findPromotedField fields s off w = some idx) :
    ∃ f, fields[idx]? = some f ∧ f.slot = s ∧ BitVec.ofNat 64 f.off = off ∧ f.w = w := by
  obtain ⟨k, f, hIdx, hGet, hs, ho, hw⟩ := findPromotedField_go_spec s off w 0 fields idx h
  rw [Nat.zero_add] at hIdx; subst hIdx; exact ⟨f, hGet, hs, ho, hw⟩

private theorem findPromotedFieldAt_go_spec (s : AllocaId) (off : BitVec 64) :
    ∀ (i : Nat) (fs : List PromotedField) (idx : Nat) (f : PromotedField),
      findPromotedFieldAt.go s off i fs = some (idx, f) →
      ∃ k, idx = i + k ∧ fs[k]? = some f ∧ f.slot = s ∧ BitVec.ofNat 64 f.off = off := by
  intro i fs
  induction fs generalizing i with
  | nil => intro _ _ h; simp [findPromotedFieldAt.go] at h
  | cons f0 rest ih =>
      intro idx f h
      simp only [findPromotedFieldAt.go] at h
      split at h
      · next hCond =>
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          simp only [Bool.and_eq_true, beq_iff_eq] at hCond
          exact ⟨0, by omega, rfl, hCond.1, hCond.2⟩
      · obtain ⟨k, hIdx, hGet, hs, ho⟩ := ih (i + 1) idx f h
        exact ⟨k + 1, by omega, hGet, hs, ho⟩

theorem findPromotedFieldAt_spec {fields : List PromotedField} {s : AllocaId} {off : BitVec 64}
    {idx : Nat} {f : PromotedField}
    (h : findPromotedFieldAt fields s off = some (idx, f)) :
    fields[idx]? = some f ∧ f.slot = s ∧ BitVec.ofNat 64 f.off = off := by
  obtain ⟨k, hIdx, hGet, hs, ho⟩ := findPromotedFieldAt_go_spec s off 0 fields idx f h
  rw [Nat.zero_add] at hIdx; subst hIdx; exact ⟨hGet, hs, ho⟩

/-- Collect distinct `(regIdx, field)` promoted out-params from `args` (aborts to `[]` if any
    promoted field index appears twice in the same call's argument list). -/
@[expose] def extractCallOutSlots (fields : List PromotedField) (aenv : List AbsPtr)
    (args : List VarId) : List (Nat × PromotedField) :=
  let rec go (acc : List (Nat × PromotedField)) : List VarId → List (Nat × PromotedField)
    | [] => acc
    | v :: rest =>
        match absEnvGet aenv v with
        | .alloca s off =>
            match findPromotedFieldAt fields s off with
            | some (idx, f) =>
                if acc.any (fun p => p.1 == idx) then []
                else go (acc ++ [(idx, f)]) rest
            | none => go acc rest
        | _ => go acc rest
  go [] args

private theorem extractCallOutSlots_go_spec (fields : List PromotedField) (aenv : List AbsPtr) :
    ∀ (args : List VarId) (acc : List (Nat × PromotedField)),
      (acc.map Prod.fst).Nodup →
      (∀ p ∈ acc, fields[p.1]? = some p.2) →
      ((extractCallOutSlots.go fields aenv acc args).map Prod.fst).Nodup ∧
      (∀ p ∈ extractCallOutSlots.go fields aenv acc args, fields[p.1]? = some p.2) := by
  intro args
  induction args with
  | nil => exact fun _ hN hF => ⟨hN, hF⟩
  | cons v rest ih =>
      intro acc hN hF
      simp only [extractCallOutSlots.go]
      split
      · split
        · rename_i s off idx f hFind
          by_cases hDup : acc.any (fun q => q.1 == idx) = true
          · simp [hDup]
          · simp only [Bool.eq_false_iff.mpr hDup, Bool.false_eq_true, ↓reduceIte]
            refine ih (acc ++ [(idx, f)]) ?_ ?_
            · rw [List.map_append, List.map_singleton, List.nodup_append]
              refine ⟨hN, by simp, fun a ha b hb hEq => ?_⟩
              simp only [List.mem_singleton] at hb; subst hb; subst hEq
              rcases List.mem_map.mp ha with ⟨q, hq, rfl⟩
              exact hDup (List.any_eq_true.mpr ⟨q, hq, beq_self_eq_true _⟩)
            · intro q hq
              rcases List.mem_append.mp hq with hq | hq
              · exact hF q hq
              · rw [List.mem_singleton.mp hq]; exact (findPromotedFieldAt_spec hFind).1
        · exact ih acc hN hF
      · exact ih acc hN hF

theorem extractCallOutSlots_spec (fields : List PromotedField) (aenv : List AbsPtr)
    (args : List VarId) :
    ((extractCallOutSlots fields aenv args).map Prod.fst).Nodup ∧
    (∀ p ∈ extractCallOutSlots fields aenv args, fields[p.1]? = some p.2) :=
  extractCallOutSlots_go_spec fields aenv args [] List.nodup_nil (fun _ h => by cases h)

/-- Rewrite a single block's `ops` using `plan.fields` and `plan.retArities`, promoting direct
    scalar loads/stores and out-parameter calls referencing promoted fields. -/
@[expose] def promoteOps (fields : List PromotedField) (retArities : List (CallConvId × Nat))
    (aenv : List AbsPtr) : List Op → List PromotedOp
  | [] => []
  | op :: rest =>
      let pop :=
        match op with
        | .load w addr =>
            match absEnvGet aenv addr with
            | .alloca s off =>
                match findPromotedField fields s off w with
                | some idx => .regLoad idx w
                | none => .orig op
            | _ => .orig op
        | .store w addr val =>
            match absEnvGet aenv addr with
            | .alloca s off =>
                match findPromotedField fields s off w with
                | some idx => .regStore idx w val
                | none => .orig op
            | _ => .orig op
        | .call sym cc args =>
            let outFields := extractCallOutSlots fields aenv args
            let retArity? := lookupRetArity retArities cc
            if outFields.isEmpty then
              match retArity? with
              | some r => .callGuard sym cc args r
              | none => .orig op
            else
              .liftedCall sym cc args outFields retArity?
        | .callInd tgt cc args =>
            match lookupRetArity retArities cc with
            | some r => .callIndGuard tgt cc args r
            | none => .orig op
        | _ => .orig op
      pop :: promoteOps fields retArities (stepAbsEnv retArities op aenv) rest

@[expose] def promoteBlock (plan : Mem2RegPlan) (blkId : BlockId) (blk : V4Block) : PromotedBlock :=
  { params := blk.params
    ops := promoteOps plan.fields plan.retArities (entryAbsAt plan blkId).reverse blk.ops
    term := blk.term }

/-- Promote all direct scalar accesses and out-parameter calls for `plan.fields`,
    using inter-block `plan.entryAbs` and `plan.retArities`. -/
@[expose] def promoteFn (fn : V4Fn) (plan : Mem2RegPlan) : PromotedFn :=
  { cc := fn.cc
    entry := fn.entry
    allocas := fn.allocas
    plan := plan
    blocks := (fn.blocks.zipIdx).map fun (blk, bid) => promoteBlock plan bid blk }

/-- Empty-plan fast path: with no promoted fields and no call-return arity guards, `promoteOps`
    wraps every `Op` in `PromotedOp.orig` without traversing abstract-pointer states. -/
theorem promoteOps_empty (aenv : List AbsPtr) (ops : List Op) :
    promoteOps [] [] aenv ops = ops.map PromotedOp.orig := by
  induction ops generalizing aenv with
  | nil => rfl
  | cons op rest ih =>
      simp only [promoteOps, List.map_cons, ih]
      congr 1
      cases op with
      | load w addr =>
          dsimp only
          cases absEnvGet aenv addr <;> rfl
      | store w addr val =>
          dsimp only
          cases absEnvGet aenv addr <;> rfl
      | call sym cc args =>
          have hEmpty : extractCallOutSlots [] aenv args = [] := by
            suffices ∀ (xs : List VarId) (acc : List (Nat × PromotedField)),
                extractCallOutSlots.go [] aenv acc xs = acc from this args []
            intro xs; induction xs with
            | nil => intro acc; rfl
            | cons v vs ihv =>
                intro acc; simp only [extractCallOutSlots.go]
                cases absEnvGet aenv v <;> simp [findPromotedFieldAt, findPromotedFieldAt.go, ihv]
          simp [hEmpty, lookupRetArity]
      | callInd tgt cc args => simp [lookupRetArity]
      | _ => rfl

theorem promoteBlock_ops_empty (plan : Mem2RegPlan) (blkId : BlockId) (blk : V4Block)
    (hFields : plan.fields = []) (hRet : plan.retArities = []) :
    (promoteBlock plan blkId blk).ops = blk.ops.map PromotedOp.orig := by
  simp only [promoteBlock, hFields, hRet, promoteOps_empty]

theorem promoteFn_blocks_getElem?_of_eq (fn : V4Fn) (plan : Mem2RegPlan) (bid : Nat)
    {blk : V4Block} (hBlk : fn.blocks[bid]? = some blk) :
    (promoteFn fn plan).blocks[bid]? = some (promoteBlock plan bid blk) := by
  simp only [promoteFn, List.getElem?_map, List.getElem?_zipIdx, hBlk, Option.map_some, Nat.zero_add]

/-- O(1) lookup of block `bid` in `promoteFn fn plan` without reducing `promoteFn` on other blocks. -/
theorem promoteFn_blocks_getElem? (fn : V4Fn) (plan : Mem2RegPlan) (bid : Nat)
    (hLt : bid < fn.blocks.length) :
    (promoteFn fn plan).blocks[bid]? = some (promoteBlock plan bid (fn.blocks[bid]'hLt)) := by
  simp only [promoteFn, List.getElem?_map, List.getElem?_zipIdx, List.getElem?_eq_getElem hLt,
    Option.map_some, Nat.zero_add]

/-! ## 3. Denotational `FuncM` Semantics of `PromotedFn` -/

/-- Outcome of executing one promoted basic block. -/
inductive StepOutcome where
  | jump (nextBlk : BlockId) (nextArgs : List Val) (regs : RegEnv)
  | ret (vals : List Val) (regs : RegEnv)
  deriving DecidableEq, Repr

/-- Execute a list of `PromotedOp`s in `FuncM`: pure ops and promoted register loads/stores
    evaluate directly in Lean with zero `FuncM` effect nodes. -/
@[expose] def evalPromotedOps {α : Type}
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64) :
    List PromotedOp → List Val → RegEnv → (List Val → RegEnv → FuncM α) → FuncM α
  | [], env, regs, k => k env regs
  | pop :: rest, env, regs, k =>
      match pop with
      | .regLoad idx w =>
          match regGet regs idx with
          | some v => evalPromotedOps symAddr ab tls rest (v :: env) regs k
          | none =>
              .undef w.toTy fun v =>
                evalPromotedOps symAddr ab tls rest (v :: env) (regSet regs idx v) k
      | .regStore idx w val =>
          let vNorm := normStoreVal w (envGet env val)
          evalPromotedOps symAddr ab tls rest env (regSet regs idx vNorm) k
      | .callGuard sym cc args retArity =>
          .call sym cc (envGetList env args) fun rs =>
            if rs.length == retArity then
              evalPromotedOps symAddr ab tls rest (rs.reverse ++ env) regs k
            else .unreachable
      | .callIndGuard tgt cc args retArity =>
          .callInd (envGet env tgt).as64 cc (envGetList env args) fun rs =>
            if rs.length == retArity then
              evalPromotedOps symAddr ab tls rest (rs.reverse ++ env) regs k
            else .unreachable
      | .liftedCall sym cc args outFields retArity? =>
          let cells := outFields.map fun (idx, f) =>
            (ab f.slot + BitVec.ofNat 64 f.off, f.w, regGet regs idx)
          .liftedCall sym cc (envGetList env args) cells fun rs newVals =>
            let regs' := regSetMany regs (outFields.map Prod.fst) newVals
            match retArity? with
            | none => evalPromotedOps symAddr ab tls rest (rs.reverse ++ env) regs' k
            | some r =>
                if rs.length == r then
                  evalPromotedOps symAddr ab tls rest (rs.reverse ++ env) regs' k
                else .unreachable
      | .orig op =>
          match op with
          | .pure cpop args =>
              let v := evalCorePureOp symAddr ab tls cpop (envGetList env args)
              evalPromotedOps symAddr ab tls rest (v :: env) regs k
          | .undef ty =>
              .undef ty fun v => evalPromotedOps symAddr ab tls rest (v :: env) regs k
          | .assert cond =>
              .assert (envGet env cond).asBool fun _ =>
                evalPromotedOps symAddr ab tls rest env regs k
          | .load w addr =>
              .load w (envGet env addr).as64 fun v =>
                evalPromotedOps symAddr ab tls rest (v :: env) regs k
          | .store w addr val =>
              .store w (envGet env addr).as64 (envGet env val) fun _ =>
                evalPromotedOps symAddr ab tls rest env regs k
          | .call sym cc args =>
              .call sym cc (envGetList env args) fun rs =>
                evalPromotedOps symAddr ab tls rest (rs.reverse ++ env) regs k
          | .callInd tgt cc args =>
              .callInd (envGet env tgt).as64 cc (envGetList env args) fun rs =>
                evalPromotedOps symAddr ab tls rest (rs.reverse ++ env) regs k
          | .syscall nr args =>
              .syscall (envGet env nr).as64 (envGetList env args) fun r =>
                evalPromotedOps symAddr ab tls rest (r :: env) regs k
          | .isaRaw id args =>
              .isaRaw id (envGetList env args) fun outs =>
                evalPromotedOps symAddr ab tls rest (outs.reverse ++ env) regs k
          | .loadAtm _ _ _ | .storeAtm _ _ _ _ | .rmwAtm _ _ _ _ _
          | .casAtm _ _ _ _ _ _ | .storeExcl _ _ _ _ =>
              .unreachable

/-- Execute a `Term` in `FuncM`, producing a `StepOutcome` (or `.tailCall`/`.unreachable`). -/
@[expose] def evalPromotedTerm (t : Term) (env : List Val) (regs : RegEnv) : FuncM StepOutcome :=
  match t with
  | .br tgt args => .ret (.jump tgt (envGetList env args) regs)
  | .condBr cond thenBlk thenArgs elseBlk elseArgs =>
      if (envGet env cond).asBool then
        .ret (.jump thenBlk (envGetList env thenArgs) regs)
      else
        .ret (.jump elseBlk (envGetList env elseArgs) regs)
  | .switch scrut arms defTgt =>
      let idx := (envGet env scrut).asNat
      match arms[idx]? with
      | some (tgt, args) => .ret (.jump tgt (envGetList env args) regs)
      | none =>
          match defTgt with
          | some (tgt, args) => .ret (.jump tgt (envGetList env args) regs)
          | none => .unreachable
  | .ret vals => .ret (.ret (envGetList env vals) regs)
  | .tailCall sym cc args => .tailCall sym cc (envGetList env args)
  | .tailCallInd tgt cc args => .tailCallInd (envGet env tgt).as64 cc (envGetList env args)
  | .unreachable => .unreachable

/-- Execute a single basic block of `pfn` in `FuncM`. -/
@[expose] def evalPromotedBlockStep (pfn : PromotedFn)
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (blkId : BlockId) (args : List Val) (regs : RegEnv) : FuncM StepOutcome :=
  match pfn.blocks[blkId]? with
  | none => .unreachable
  | some blk =>
      evalPromotedOps symAddr ab tls blk.ops args.reverse regs fun env' regs' =>
        evalPromotedTerm blk.term env' regs'

/-- O(1) single-block unfolding of `evalPromotedBlockStep (promoteFn fn plan)` without reducing
    `promoteFn` on any other block of `fn`. -/
theorem evalPromotedBlockStep_eq (fn : V4Fn) (plan : Mem2RegPlan)
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (bid : Nat) (hLt : bid < fn.blocks.length) (args : List Val) (regs : RegEnv) :
    evalPromotedBlockStep (promoteFn fn plan) symAddr ab tls bid args regs =
      evalPromotedOps symAddr ab tls
        (promoteBlock plan bid (fn.blocks[bid]'hLt)).ops args.reverse regs
        (fun env' regs' => evalPromotedTerm (fn.blocks[bid]'hLt).term env' regs') := by
  simp only [evalPromotedBlockStep, promoteFn_blocks_getElem? fn plan bid hLt, promoteBlock]

/-- O(1) single-block unfolding from a pre-reduced block equality `hBlk : fn.blocks[bid]? = some blk`
    (linear-time path for `L2.raiseFn` functions). -/
theorem evalPromotedBlockStep_of_eq (fn : V4Fn) (plan : Mem2RegPlan)
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (bid : BlockId) {blk : V4Block} (hBlk : fn.blocks[bid]? = some blk)
    (args : List Val) (regs : RegEnv) :
    evalPromotedBlockStep (promoteFn fn plan) symAddr ab tls bid args regs =
      evalPromotedOps symAddr ab tls
        (promoteBlock plan bid blk).ops args.reverse regs
        (fun env' regs' => evalPromotedTerm blk.term env' regs') := by
  simp only [evalPromotedBlockStep, promoteFn_blocks_getElem?_of_eq fn plan bid hBlk, promoteBlock]

/-- Run `pfn` from `(blkId, args, regs)` for up to `fuel` block steps via `FuncM.whileFuel`. -/
@[expose] def runPromotedBlock (pfn : PromotedFn)
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (fuel : Nat) (blkId : BlockId) (args : List Val) (regs : RegEnv) :
    FuncM (List Val × RegEnv) :=
  FuncM.whileFuel
    (fun (b, vs, rs) =>
      (evalPromotedBlockStep pfn symAddr ab tls b vs rs).bind fun
        | .jump nb nvs nrs => .ret (.inl (nb, nvs, nrs))
        | .ret vals nrs => .ret (.inr (vals, nrs)))
    fuel (blkId, args, regs)

/-- Whole-function `FuncM` denotation of a `mem2reg`-promoted function. -/
@[expose] def runPromotedFn (pfn : PromotedFn)
    (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (fuel : Nat) (args : List Val) : FuncM (List Val × RegEnv) :=
  runPromotedBlock pfn symAddr ab tls fuel pfn.entry args (initRegs pfn.plan)

/-! ## 4. One-Time Soundness Metatheory (`mem2reg_refines_wpFnTerm`) -/

private theorem checkPlanValid_fieldUnique {allocas : List AllocaSlot} {plan : Mem2RegPlan}
    (hValid : checkPlanValid allocas plan = true) {idx : Nat} {f : PromotedField}
    (hF : plan.fields[idx]? = some f) :
    checkFieldUnique allocas plan idx f = true := by
  simp only [checkPlanValid, Bool.and_eq_true] at hValid
  have hAll := List.all_eq_true.mp hValid.2
  have hLt : idx < plan.fields.length := (List.getElem?_eq_some_iff.mp hF).1
  have hEq : plan.fields[idx] = f := (List.getElem?_eq_some_iff.mp hF).2
  have hZip : (plan.fields.zipIdx)[idx]? = some (f, idx) := by simp [hLt, hEq]
  exact hAll (f, idx) (List.mem_of_getElem? hZip)

section SlHelpers

variable {Prop_ : Type} (L : IpmLogic Prop_)

private theorem sepConj_swap_l_m (A B C : Prop_) :
    L.sepConj A (L.sepConj B C) = L.sepConj B (L.sepConj A C) := by
  rw [← L.sepConj_assoc, L.sepConj_comm A B, L.sepConj_assoc]

private theorem sepConj_frame_r_m {R A B B' : Prop_} (h : L.Entails (L.sepConj R B) B') :
    L.Entails (L.sepConj R (L.sepConj A B)) (L.sepConj A B') := by
  rw [sepConj_swap_l_m L]; exact L.sepConj_mono (L.entails_refl _) h

private theorem sepImp_frame_mono_m {R P Q Q' : Prop_} (h : L.Entails (L.sepConj R Q) Q') :
    L.Entails (L.sepConj R (L.sepImp P Q)) (L.sepImp P Q') := by
  letI : IpmLogic Prop_ := L
  refine L.sepImp_intro ?_
  rw [L.sepConj_assoc]
  exact L.entails_trans (L.sepConj_mono (L.entails_refl R) (AtomSep.IPM.IpmLogic.sepImp_mp P Q)) h

private theorem sepImp_elim_pure {φ : Prop} {Q : Prop_} (h : φ) :
    L.Entails (L.sepImp (L.pure φ) Q) Q := by
  letI : IpmLogic Prop_ := L
  refine L.entails_trans (L.pure_sepConj_intro_left h (L.entails_refl _)) ?_
  rw [L.sepConj_comm]
  exact AtomSep.IPM.IpmLogic.sepImp_mp _ _

private theorem sepForallImp_elim_pure {α : Type} {P : α → Prop} {Q : α → Prop_}
    (x : α) (hx : P x) :
    L.Entails (L.sepForallT fun y => L.sepImp (L.pure (P y)) (Q y)) (Q x) :=
  L.entails_trans (L.sepForallT_elim _ x) (sepImp_elim_pure L hx)

private theorem sepExistsT_frame_mono_m {α : Type} {R : Prop_} {Φ Ψ : α → Prop_}
    (h : ∀ x, L.Entails (L.sepConj R (Φ x)) (Ψ x)) :
    L.Entails (L.sepConj R (L.sepExistsT Φ)) (L.sepExistsT Ψ) := by
  rw [L.sepConj_comm, L.sepExistsT_sepConj_left]
  refine L.sepExistsT_elim fun x => ?_
  rw [L.sepConj_comm]
  exact L.entails_trans (h x) (L.sepExistsT_intro Ψ x)

private theorem sepForallImp_frame_mono_m {α : Type} {R : Prop_} {P Φ Ψ : α → Prop_}
    (h : ∀ x, L.Entails (L.sepConj R (Φ x)) (Ψ x)) :
    L.Entails (L.sepConj R (L.sepForallT fun x => L.sepImp (P x) (Φ x)))
      (L.sepForallT fun x => L.sepImp (P x) (Ψ x)) :=
  L.sepForallT_intro fun x =>
    L.entails_trans (L.sepConj_mono (L.entails_refl R) (L.sepForallT_elim _ x))
      (sepImp_frame_mono_m L (h x))

private theorem sepCall_frame_m (R : Prop_) (has : V4CallSpec Prop_ → Prop)
    (args : List Val) (k1 k2 : List Val → Prop_)
    (hK : ∀ rs, L.Entails (L.sepConj R (k1 rs)) (k2 rs)) :
    L.Entails
      (L.sepConj R (L.sepExistsT fun spec : V4CallSpec Prop_ =>
        L.sepConj (L.pure (has spec))
          (L.sepConj (spec.pre args) (L.sepForallT fun rs => L.sepImp (spec.post args rs) (k1 rs)))))
      (L.sepExistsT fun spec : V4CallSpec Prop_ =>
        L.sepConj (L.pure (has spec))
          (L.sepConj (spec.pre args) (L.sepForallT fun rs => L.sepImp (spec.post args rs) (k2 rs)))) :=
  sepExistsT_frame_mono_m L fun _ => sepConj_frame_r_m L (sepConj_frame_r_m L (sepForallImp_frame_mono_m L hK))

private theorem sepLiftedCall_splitPre (C F P K : Prop_) :
    L.Entails (L.sepConj (L.sepConj C F) (L.sepConj (L.sepImp C P) K)) (L.sepConj P (L.sepConj F K)) := by
  letI : IpmLogic Prop_ := L
  rw [L.sepConj_assoc C F, sepConj_swap_l_m L F (L.sepImp C P) K, ← L.sepConj_assoc C, L.sepConj_comm C]
  exact L.sepConj_mono (AtomSep.IPM.IpmLogic.sepImp_mp _ _) (L.entails_refl _)

private theorem reclaim_with_post (allocas : List AllocaSlot) (plan : Mem2RegPlan)
    (ab : AllocaId → BitVec 64) (hLayout : checkPlanLayout allocas plan = true)
    (nrs : RegEnv) (Q : Prop_) :
    L.Entails
      (L.sepConj (planFieldsRes L allocas plan ab nrs)
        (L.sepConj (planPadsRes L allocas plan ab) (L.bupd (L.sepConj (planKeptRes L allocas plan ab) Q))))
      (L.bupd (L.sepConj (boundedAllocas L allocas ab) Q)) := by
  letI : IpmLogic Prop_ := L
  refine L.entails_trans (L.sepConj_mono (L.entails_refl _) (AtomSep.IPM.IpmLogic.bupd_frame_l _ _)) <|
    L.entails_trans (AtomSep.IPM.IpmLogic.bupd_frame_l _ _) <| L.entails_trans (L.bupd_mono ?_) (L.bupd_idemp _)
  rw [sepConj_swap_l_m L (planPadsRes L allocas plan ab) (planKeptRes L allocas plan ab) Q,
    ← L.sepConj_assoc (planKeptRes L allocas plan ab), ← L.sepConj_assoc (planFieldsRes L allocas plan ab nrs)]
  refine L.entails_trans (L.sepConj_mono
    (L.entails_trans (L.sepConj_mono (L.entails_refl _) (L.sepConj_mono (L.bupd_intro _) (L.entails_refl _)))
      (planFieldsRes_reclaim_plan L allocas plan ab nrs hLayout))
    (L.bupd_intro Q)) (L.bupd_sepConj _ _)

private theorem outCellsRes_eq_promotedCellsList (ab : AllocaId → BitVec 64) (regs : RegEnv)
    (outFields : List (Nat × PromotedField)) :
    outCellsRes L (outFields.map fun (idx, f) =>
      (ab f.slot + BitVec.ofNat 64 f.off, f.w, regGet regs idx)) =
    promotedCellsList L ab (outFields.map fun p => (p.2, regGet regs p.1)) := by
  induction outFields with
  | nil => rfl
  | cons hd _ ih =>
      rcases hd with ⟨idx, _⟩
      simp only [List.map_cons, outCellsRes, promotedCellsList, ih]
      cases regGet regs idx <;> rfl

private theorem outCellsRes_update_eq_promotedCellsList (ab : AllocaId → BitVec 64) (regs : RegEnv) :
    ∀ (outFields : List (Nat × PromotedField)) (newVals : List (Option Val)),
      newVals.length = outFields.length →
      outCellsRes L (updateCellVals
        (outFields.map fun (idx, f) => (ab f.slot + BitVec.ofNat 64 f.off, f.w, regGet regs idx))
        newVals) =
      promotedCellsList L ab (List.zipWith (fun p nv => (p.2, nv)) outFields newVals)
  | [], [], _ => rfl
  | [], _ :: _, hLen | _ :: _, [], hLen => absurd hLen (by simp)
  | (_, _) :: tl, nv :: restVals, hLen => by
      simp only [List.map_cons, updateCellVals, List.zipWith_cons_cons, outCellsRes,
        promotedCellsList, outCellsRes_update_eq_promotedCellsList ab regs tl restVals (by simpa using hLen)]
      cases nv <;> rfl

end SlHelpers

private theorem outValsWf_to_idx {ab : AllocaId → BitVec 64} {regs : RegEnv} :
    ∀ (outFields : List (Nat × PromotedField)) (newVals : List (Option Val))
      (hLen : newVals.length = outFields.length),
      outValsWf (outFields.map fun (idx, f) =>
        (ab f.slot + BitVec.ofNat 64 f.off, f.w, regGet regs idx)) newVals →
      ∀ k (hk : k < outFields.length),
        match newVals[k]'(by omega) with
        | none => True
        | some v => v.ty = (outFields[k]'hk).2.w.toTy
  | [], _, _, _, _, hk => absurd hk (by simp)
  | _ :: _, [], hLen, _, _, _ => absurd hLen (by simp)
  | (_, _) :: _, _ :: _, _, hWf, 0, _ => hWf.1
  | (_, _) :: tl, _ :: restVals, hLen, hWf, k + 1, hk =>
      outValsWf_to_idx tl restVals (by simpa using hLen) hWf.2 k (Nat.lt_of_succ_lt_succ hk)

private theorem checkEdgeAbs_sound {ab : AllocaId → BitVec 64}
    {aenvEnd : List AbsPtr} {edgeArgs : List VarId} {tgtAbs : List AbsPtr} {env' : List Val}
    (hCheck : checkEdgeAbs aenvEnd edgeArgs tgtAbs = true)
    (hAbs : AbsEnvMatches ab aenvEnd env') :
    AbsEnvMatches ab tgtAbs.reverse (envGetList env' edgeArgs).reverse := by
  unfold checkEdgeAbs at hCheck
  simp only [Bool.or_eq_true, List.isEmpty_iff, Bool.and_eq_true, beq_iff_eq] at hCheck
  rcases hCheck with rfl | ⟨hLen, hAll⟩
  · exact absEnvMatches_nil ab _
  · intro n
    change Nat at n
    unfold absEnvGet envGet
    by_cases hv : n < tgtAbs.length
    · have hIdx : tgtAbs.length - 1 - n < tgtAbs.length := by omega
      have hIdxE : tgtAbs.length - 1 - n < edgeArgs.length := by omega
      have hG1 : tgtAbs.reverse[n]? = some (tgtAbs[tgtAbs.length - 1 - n]'hIdx) := by
        rw [List.getElem?_eq_getElem (by simpa), List.getElem_reverse]
      have hG2 : (envGetList env' edgeArgs).reverse[n]? =
          some (envGet env' (edgeArgs[tgtAbs.length - 1 - n]'hIdxE)) := by
        rw [List.getElem?_eq_getElem (by simp [envGetList]; omega), List.getElem_reverse]
        simp only [envGetList, List.length_map, ← hLen, List.getElem_map]
      simp only [List.getD, hG1, hG2, Option.getD_some]
      have hMem : (tgtAbs[tgtAbs.length - 1 - n]'hIdx, tgtAbs.length - 1 - n) ∈ tgtAbs.zipIdx :=
        List.mem_of_getElem? (i := tgtAbs.length - 1 - n) (by simp [hIdx])
      have hLe := List.all_eq_true.mp hAll _ hMem
      simp only [List.getElem?_eq_getElem hIdxE] at hLe
      exact AbsPtr.le_sound hLe (hAbs (edgeArgs[tgtAbs.length - 1 - n]'hIdxE))
    · have hNone : tgtAbs.reverse[n]? = none :=
        List.getElem?_eq_none (by simp only [List.length_reverse]; omega)
      simp only [List.getD, hNone, Option.getD_none, AbsPtr.matches]

theorem checkEntryAbs_entry {fn : V4Fn} {plan : Mem2RegPlan}
    (hOk : checkEntryAbs fn plan = true) (ab : AllocaId → BitVec 64) (args : List Val) :
    AbsEnvMatches ab (entryAbsAt plan fn.entry).reverse args.reverse := by
  unfold checkEntryAbs at hOk
  split at hOk
  · next hEmpty => simp [entryAbsAt, List.isEmpty_iff.mp hEmpty]; exact absEnvMatches_nil ab _
  · simp only [Bool.and_eq_true] at hOk
    refine absEnvMatches_of_all_unknown (List.all_eq_true.mpr fun a ha => ?_) _
    exact List.all_eq_true.mp hOk.1 a (List.mem_reverse.mp ha)

private theorem checkEntryAbs_block {fn : V4Fn} {plan : Mem2RegPlan}
    (hOk : checkEntryAbs fn plan = true) {blkId : BlockId} {blk : V4Block}
    (hBlk : fn.blocks[blkId]? = some blk) :
    checkTermAbs plan (runAbsOps plan.retArities (entryAbsAt plan blkId).reverse blk.ops) blk.term = true := by
  unfold checkEntryAbs at hOk
  split at hOk
  · next hEmpty =>
      have hEntryNil : ∀ b, entryAbsAt plan b = [] := fun b => by simp [entryAbsAt, List.isEmpty_iff.mp hEmpty]
      cases blk.term with
      | br _ _ | condBr _ _ _ _ _ => simp [checkTermAbs, checkEdgeAbs, hEntryNil]
      | switch _ arms defTgt =>
          simp only [checkTermAbs, Bool.and_eq_true, List.all_eq_true]
          refine ⟨fun _ _ => by simp [checkEdgeAbs, hEntryNil], ?_⟩
          cases defTgt <;> simp [checkEdgeAbs, hEntryNil]
      | ret _ | tailCall _ _ _ | tailCallInd _ _ _ | unreachable => rfl
  · simp only [Bool.and_eq_true] at hOk
    obtain ⟨hLt, hEq⟩ := List.getElem?_eq_some_iff.mp hBlk
    exact List.all_eq_true.mp hOk.2 (blk, blkId) (List.mem_of_getElem? (i := blkId) (by simp [hLt, hEq]))

section WpSound

variable {Prop_ : Type} (A : V4Arch Prop_) (envCtx : A.EnvCtx) (cfg : A.CallCfg)
  (ab : AllocaId → BitVec 64)
  (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)

private theorem wpOp_load_of_funcM {α : Type} (R : Prop_) (w : MemW) (addr : VarId)
    (env : List Val) (post : α → Prop_) (tailPost : List Val → Prop_)
    (kLow : List Val → Prop_) (kHigh : Val → FuncM α)
    (hK : ∀ v : Val, A.logic.Entails
      (A.logic.sepConj R (wpFuncM A envCtx cfg onExit post tailPost (kHigh v))) (kLow (v :: env))) :
    A.logic.Entails
      (A.logic.sepConj R (wpFuncM A envCtx cfg onExit post tailPost (.load w (envGet env addr).as64 kHigh)))
      (wpOp A .erased envCtx cfg ab onExit (.load w addr) env kLow) := by
  let L := A.logic
  rw [wpOp_load_erased_eq]; simp only [wpFuncM]; rw [L.sepOr_sepConj_right]
  refine L.sepOr_elim (L.entails_trans ?_ (L.sepOr_intro_left _ _)) (L.entails_trans ?_ (L.sepOr_intro_right _ _))
  · exact sepExistsT_frame_mono_m L fun _ => sepExistsT_frame_mono_m L fun _ =>
      sepConj_frame_r_m L (sepConj_frame_r_m L (sepImp_frame_mono_m L (hK _)))
  · exact sepConj_frame_r_m L (sepForallImp_frame_mono_m L fun _ => sepImp_frame_mono_m L (hK _))

private theorem wpOp_store_of_funcM {α : Type} (R : Prop_) (w : MemW) (addr val : VarId)
    (env : List Val) (post : α → Prop_) (tailPost : List Val → Prop_)
    (kLow : List Val → Prop_) (kHigh : Unit → FuncM α)
    (hK : A.logic.Entails
      (A.logic.sepConj R (wpFuncM A envCtx cfg onExit post tailPost (kHigh ()))) (kLow env)) :
    A.logic.Entails
      (A.logic.sepConj R (wpFuncM A envCtx cfg onExit post tailPost
        (.store w (envGet env addr).as64 (envGet env val) kHigh)))
      (wpOp A .erased envCtx cfg ab onExit (.store w addr val) env kLow) := by
  let L := A.logic; letI : IpmLogic Prop_ := L
  rw [wpOp_store_erased_eq]; simp only [wpFuncM]
  exact L.entails_trans (AtomSep.IPM.IpmLogic.bupd_frame_l R _) <|
    L.bupd_mono (sepConj_frame_r_m L (sepImp_frame_mono_m L hK))

private theorem wpOp_isaRaw_of_funcM {α : Type} (R : Prop_) (id : RawId) (args : List VarId)
    (env : List Val) (post : α → Prop_) (tailPost : List Val → Prop_)
    (kLow : List Val → Prop_) (kHigh : List Val → FuncM α)
    (hK : ∀ outs : List Val, A.logic.Entails
      (A.logic.sepConj R (wpFuncM A envCtx cfg onExit post tailPost (kHigh outs)))
      (kLow (outs.reverse ++ env))) :
    A.logic.Entails
      (A.logic.sepConj R (wpFuncM A envCtx cfg onExit post tailPost (.isaRaw id (envGetList env args) kHigh)))
      (wpOp A .erased envCtx cfg ab onExit (.isaRaw id args) env kLow) := by
  let L := A.logic
  simp only [wpOp, wpFuncM]
  cases A.rawTable id with
  | none => rw [L.sepConj_comm]; exact L.pure_sepConj_elim_left False.elim
  | some _ => exact sepConj_frame_r_m L (sepForallImp_frame_mono_m L hK)

private theorem absEnv_alloca_as64 {aenv : List AbsPtr} {env : List Val}
    (hAbs : AbsEnvMatches ab aenv env) {addr : VarId} {s : AllocaId} {off : BitVec 64}
    {f : PromotedField} (hPtr : absEnvGet aenv addr = .alloca s off)
    (hSlot : f.slot = s) (hOff : BitVec.ofNat 64 f.off = off) :
    (envGet env addr).as64 = ab f.slot + BitVec.ofNat 64 f.off := by
  have hM := hAbs addr
  rw [hPtr] at hM; subst hSlot; rw [hM, hOff]

/-- Core simulation theorem for a list of operations: `planFieldsRes` + `wpFuncM (evalPromotedOps ...)`
    entails V4 `wpOps` for the original unpromoted `ops`, preserving `RegEnvWf` and `AbsEnvMatches`. -/
theorem evalPromotedOps_sound {α : Type}
    (hSysFrame : ∀ (R : Prop_) (nr : BitVec 64) (args : List Val) (k : Val → Prop_),
      A.logic.Entails
        (A.logic.sepConj R (A.wpSyscall .erased cfg onExit nr args k))
        (A.wpSyscall .erased cfg onExit nr args (fun r => A.logic.sepConj R (k r))))
    (allocas : List AllocaSlot) (plan : Mem2RegPlan) (hValid : checkPlanValid allocas plan = true)
    (post : α → Prop_) (tailPost : List Val → Prop_)
    (kLow : List Val → Prop_) (kHigh : List Val → RegEnv → FuncM α) :
    ∀ (ops : List Op) (aenv : List AbsPtr) (env : List Val) (regs : RegEnv),
      AbsEnvMatches ab aenv env → RegEnvWf plan.fields regs →
      (∀ env' regs',
        AbsEnvMatches ab (runAbsOps plan.retArities aenv ops) env' →
        RegEnvWf plan.fields regs' →
        A.logic.Entails
          (A.logic.sepConj (planFieldsRes A.logic allocas plan ab regs')
            (wpFuncM A envCtx cfg onExit post tailPost (kHigh env' regs')))
          (kLow env')) →
      A.logic.Entails
        (A.logic.sepConj (planFieldsRes A.logic allocas plan ab regs)
          (wpFuncM A envCtx cfg onExit post tailPost
            (evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg)
              (promoteOps plan.fields plan.retArities aenv ops) env regs kHigh)))
        (wpOps A .erased envCtx cfg ab onExit ops env kLow) := by
  let L := A.logic
  letI : IpmLogic Prop_ := L
  intro ops
  induction ops with
  | nil => exact fun _ _ _ hAbs hWf hK => hK _ _ hAbs hWf
  | cons op rest ih =>
      intro aenv env regs hAbs hWf hK
      simp only [promoteOps, wpOps]
      simp only [runAbsOps] at hK
      have hCallCont : ∀ (cc : CallConvId) (regs' : RegEnv) (rs : List Val)
          (hStepEq : stepAbsEnv plan.retArities op aenv =
            match lookupRetArity plan.retArities cc with
            | some r => List.replicate r .unknown ++ aenv | none => []),
          RegEnvWf plan.fields regs' →
          L.Entails
            (L.sepConj (planFieldsRes L allocas plan ab regs')
              (wpFuncM A envCtx cfg onExit post tailPost
                (match lookupRetArity plan.retArities cc with
                | none => evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg)
                    (promoteOps plan.fields plan.retArities (stepAbsEnv plan.retArities op aenv) rest)
                    (rs.reverse ++ env) regs' kHigh
                | some r =>
                    if rs.length == r then
                      evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg)
                        (promoteOps plan.fields plan.retArities (stepAbsEnv plan.retArities op aenv) rest)
                        (rs.reverse ++ env) regs' kHigh
                    else .unreachable)))
            (wpOps A .erased envCtx cfg ab onExit rest (rs.reverse ++ env) kLow) := by
        intro cc regs' rs hStepEq hWf'
        cases hAr : lookupRetArity plan.retArities cc with
        | none =>
            have hA : stepAbsEnv plan.retArities op aenv = [] := by rw [hStepEq, hAr]
            rw [hA] at hK ⊢
            exact ih [] (rs.reverse ++ env) regs' (absEnvMatches_nil ab _) hWf' hK
        | some r =>
            by_cases hLen : rs.length = r
            · simp only [beq_iff_eq.mpr hLen, ↓reduceIte]
              have hA : stepAbsEnv plan.retArities op aenv = List.replicate r .unknown ++ aenv := by
                rw [hStepEq, hAr]
              rw [hA] at hK ⊢
              exact ih _ (rs.reverse ++ env) regs' (absEnvMatches_append_unknown (by simp [hLen]) hAbs) hWf' hK
            · simp only [beq_false_of_ne hLen, Bool.false_eq_true, ↓reduceIte, wpFuncM]
              rw [L.sepConj_comm]; exact L.pure_sepConj_elim_left False.elim
      cases op with
      | pure cpop args =>
          simp only [evalPromotedOps]; rw [wpOp_pure_erased_eq]
          exact ih _ _ regs
            (absEnvMatches_cons (evalAbsPure_sound (A.symAddr envCtx) ab (A.tlsBase cfg) cpop args aenv env hAbs) hAbs)
            hWf hK
      | undef ty =>
          simp only [evalPromotedOps, wpOp]
          refine L.sepForallT_intro fun v => L.sepImp_intro ?_
          rw [L.sepConj_assoc]
          exact L.entails_trans
            (L.sepConj_mono (L.entails_refl _)
              (L.entails_trans (L.sepConj_mono (L.sepForallT_elim _ v) (L.entails_refl _))
                (AtomSep.IPM.IpmLogic.sepImp_mp _ _)))
            (ih _ (v :: env) regs (absEnvMatches_cons (a := .unknown) trivial hAbs) hWf hK)
      | assert cond =>
          simp only [evalPromotedOps, wpOp, wpFuncM]
          rw [sepConj_swap_l_m L]
          exact L.sepConj_mono (L.entails_refl _) (ih _ env regs hAbs hWf hK)
      | load w addr =>
          simp only [stepAbsEnv] at hK ⊢
          have hFallback := wpOp_load_of_funcM A envCtx cfg ab onExit (planFieldsRes L allocas plan ab regs)
            w addr env post tailPost
            (fun env' => wpOps A .erased envCtx cfg ab onExit rest env' kLow)
            (fun v => evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg)
              (promoteOps plan.fields plan.retArities (.unknown :: aenv) rest) (v :: env) regs kHigh)
            fun v => ih _ (v :: env) regs (absEnvMatches_cons (a := .unknown) trivial hAbs) hWf hK
          cases hPtr : absEnvGet aenv addr with
          | unknown | const64 _ => exact hFallback
          | alloca s off =>
              dsimp only
              cases hFind : findPromotedField plan.fields s off w with
              | none => exact hFallback
              | some idx =>
                  obtain ⟨f, hF, hSlot, hOff, rfl⟩ := findPromotedField_spec hFind
                  have hAddrEq := absEnv_alloca_as64 ab hAbs hPtr hSlot hOff
                  obtain ⟨F, hOld, hNew⟩ := planFieldsRes_focus L allocas plan ab regs (checkPlanValid_fieldUnique hValid hF)
                  have hIdxLt : idx < regs.length := hWf.1 ▸ (List.getElem?_eq_some_iff.mp hF).1
                  simp only [evalPromotedOps]
                  cases hReg : regGet regs idx with
                  | some v =>
                      have hTy : v.ty = f.w.toTy := hWf.2 idx f v hF hReg
                      rw [hOld, hReg]; simp only [promotedCell]
                      rw [L.sepConj_assoc, ← hAddrEq, ← L.emp_sepConj (L.sepConj _ _),
                        ← A.emitLeak_erased (.memRead (envGet env addr).as64 f.w)]
                      refine wpOp_load_intro A .erased envCtx cfg ab onExit f.w addr env _ .full
                        (Val.encodeLE f.w v) (Val.encodeLE_length f.w v) ?_
                      rw [Val.decodeLE_encodeLE f.w hTy, hAddrEq]
                      refine L.entails_trans ?_
                        (ih _ (v :: env) regs (absEnvMatches_cons (a := .unknown) trivial hAbs) hWf hK)
                      rw [hOld, hReg]; simp only [promotedCell]
                      rw [L.sepConj_comm, ← L.sepConj_assoc]
                      exact L.entails_refl _
                  | none =>
                      rw [hOld, hReg]; simp only [promotedCell]; rw [L.sepConj_assoc]
                      refine wpOp_load_uninit_erased_intro A envCtx cfg ab onExit f.w addr env _
                        (by rw [hAddrEq]; exact L.entails_refl _) fun bs hBsLen => ?_
                      let v := Val.decodeLE f.w bs
                      have hVTy : v.ty = f.w.toTy := Val.decodeLE_ty f.w bs
                      refine L.entails_trans ?_
                        (ih _ (v :: env) (regSet regs idx v) (absEnvMatches_cons (a := .unknown) trivial hAbs)
                          (regEnvWf_set hWf hF hVTy) hK)
                      rw [hNew v hIdxLt]; simp only [promotedCell, v, Val.encodeLE_decodeLE f.w hBsLen, wpFuncM]
                      rw [hAddrEq, ← L.sepConj_assoc]
                      exact L.sepConj_mono (L.entails_refl _) (sepForallImp_elim_pure L v hVTy)
      | store w addr val =>
          simp only [stepAbsEnv] at hK ⊢
          have hFallback := wpOp_store_of_funcM A envCtx cfg ab onExit (planFieldsRes L allocas plan ab regs)
            w addr val env post tailPost
            (fun env' => wpOps A .erased envCtx cfg ab onExit rest env' kLow)
            (fun _ => evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg)
              (promoteOps plan.fields plan.retArities aenv rest) env regs kHigh)
            (ih _ env regs hAbs hWf hK)
          cases hPtr : absEnvGet aenv addr with
          | unknown | const64 _ => exact hFallback
          | alloca s off =>
              dsimp only
              cases hFind : findPromotedField plan.fields s off w with
              | none => exact hFallback
              | some idx =>
                  obtain ⟨f, hF, hSlot, hOff, rfl⟩ := findPromotedField_spec hFind
                  have hAddrEq := absEnv_alloca_as64 ab hAbs hPtr hSlot hOff
                  obtain ⟨F, hOld, hNew⟩ := planFieldsRes_focus L allocas plan ab regs (checkPlanValid_fieldUnique hValid hF)
                  have hIdxLt : idx < regs.length := hWf.1 ▸ (List.getElem?_eq_some_iff.mp hF).1
                  let vNorm := normStoreVal f.w (envGet env val)
                  have hWf' := regEnvWf_set hWf hF (normStoreVal_ty f.w (envGet env val))
                  have hPost : L.Entails
                      (L.sepConj (L.sepConj F (wpFuncM A envCtx cfg onExit post tailPost
                        (evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg)
                          (promoteOps plan.fields plan.retArities aenv rest) env (regSet regs idx vNorm) kHigh)))
                        (L.ptsTo (envGet env addr).as64 .full (Val.encodeLE f.w (envGet env val))))
                      (wpOps A .erased envCtx cfg ab onExit rest env kLow) := by
                    refine L.entails_trans ?_ (ih _ env (regSet regs idx vNorm) hAbs hWf' hK)
                    rw [hNew vNorm hIdxLt]
                    simp only [promotedCell, vNorm, encodeLE_normStoreVal, hAddrEq]
                    rw [L.sepConj_comm, ← L.sepConj_assoc]
                    exact L.entails_refl _
                  simp only [evalPromotedOps]; rw [hOld]
                  cases regGet regs idx with
                  | none =>
                      simp only [promotedCell]
                      rw [L.sepConj_assoc, ← hAddrEq, ← L.emp_sepConj (L.sepConj _ _),
                        ← A.emitLeak_erased (.memWrite (envGet env addr).as64 f.w)]
                      exact wpOp_store_intro_uninit A .erased envCtx cfg ab onExit f.w addr val env _ hPost
                  | some vOld =>
                      simp only [promotedCell]
                      rw [L.sepConj_assoc, ← hAddrEq, ← L.emp_sepConj (L.sepConj _ _),
                        ← A.emitLeak_erased (.memWrite (envGet env addr).as64 f.w)]
                      exact wpOp_store_intro_full A .erased envCtx cfg ab onExit f.w addr val env _
                        (Val.encodeLE f.w vOld) (Val.encodeLE_length f.w vOld) hPost
      | call sym cc args =>
          have hOutSpec := extractCallOutSlots_spec plan.fields aenv args
          by_cases hEmpty : (extractCallOutSlots plan.fields aenv args).isEmpty = true
          · simp only [hEmpty, ↓reduceIte]
            cases hAr : lookupRetArity plan.retArities cc with
            | none | some _ =>
                simp only [evalPromotedOps, wpOp, wpFuncM]
                refine sepCall_frame_m L _ _ _ _ _ fun rs => ?_
                have hC := hCallCont cc regs rs rfl hWf
                rw [hAr] at hC; exact hC
          · simp only [Bool.eq_false_iff.mpr hEmpty, Bool.false_eq_true, ↓reduceIte, evalPromotedOps]
            let outFields := extractCallOutSlots plan.fields aenv args
            obtain ⟨F, hOld, hNew⟩ := planFieldsRes_focus_many L allocas plan ab outFields hOutSpec.1
              (fun p hp => checkPlanValid_fieldUnique hValid (hOutSpec.2 p hp)) regs
              (fun p hp => hWf.1 ▸ (List.getElem?_eq_some_iff.mp (hOutSpec.2 p hp)).1)
            let cells := outFields.map fun (idx, f) =>
              (ab f.slot + BitVec.ofNat 64 f.off, f.w, regGet regs idx)
            rw [hOld, ← outCellsRes_eq_promotedCellsList L ab regs outFields]
            simp only [wpFuncM, wpOp]
            refine sepExistsT_frame_mono_m L fun spec => sepConj_frame_r_m L <|
              L.entails_trans (sepLiftedCall_splitPre L _ _ _ _) <| L.sepConj_mono (L.entails_refl _) <|
              sepForallImp_frame_mono_m L fun rs =>
                L.entails_trans (sepExistsT_frame_mono_m L fun nvs => L.entails_refl _) <|
                L.sepExistsT_elim fun nvs => ?_
            rw [sepConj_swap_l_m L]
            refine L.pure_sepConj_elim_left fun ⟨hNvsLen, hNvsWf⟩ => ?_
            have hNvsOutLen : nvs.length = outFields.length := by simpa [cells] using hNvsLen
            have hWf' := regEnvWf_setMany outFields regs nvs hWf hNvsOutLen hOutSpec.2
              (outValsWf_to_idx outFields nvs hNvsOutLen hNvsWf)
            rw [show L.sepConj F (L.sepConj (outCellsRes L (updateCellVals cells nvs)) _) =
                L.sepConj (planFieldsRes L allocas plan ab (regSetMany regs (outFields.map Prod.fst) nvs)) _ by
              rw [hNew nvs hNvsOutLen, ← outCellsRes_update_eq_promotedCellsList L ab regs outFields nvs hNvsOutLen,
                ← L.sepConj_assoc, L.sepConj_comm F _]]
            exact hCallCont cc _ rs rfl hWf'
      | callInd tgt cc args =>
          cases hAr : lookupRetArity plan.retArities cc with
          | none | some _ =>
              simp only [hAr, evalPromotedOps, wpFuncM]; rw [wpOp_callInd_erased_eq]
              refine sepCall_frame_m L _ _ _ _ _ fun rs => ?_
              have hC := hCallCont cc regs rs rfl hWf
              rw [hAr] at hC; exact hC
      | syscall nr args =>
          simp only [evalPromotedOps, wpOp]; rw [A.emitLeak_erased, L.emp_sepConj]
          exact L.entails_trans (hSysFrame _ _ _ _) <|
            A.wpSyscall_mono .erased cfg onExit onExit _ _ _ _ (fun _ _ h => h) fun r =>
              ih _ (r :: env) regs (absEnvMatches_cons (a := .unknown) trivial hAbs) hWf hK
      | isaRaw id args =>
          exact wpOp_isaRaw_of_funcM A envCtx cfg ab onExit _ id args env post tailPost _ _ fun outs =>
            ih [] (outs.reverse ++ env) regs (absEnvMatches_nil ab _) hWf hK
      | loadAtm _ _ _ | storeAtm _ _ _ _ | rmwAtm _ _ _ _ _ | casAtm _ _ _ _ _ _ | storeExcl _ _ _ _ =>
          simp only [evalPromotedOps]; rw [L.sepConj_comm]; exact L.pure_sepConj_elim_left False.elim

/-- One-block simulation theorem: `planFieldsRes` + `wpFuncM (evalPromotedBlockStep ...)` entails
    V4 `wpBlockStep`, automatically preserving both `RegEnvWf` and inter-block `AbsEnvMatches`. -/
theorem mem2reg_blockStep_sound
    (hSysFrame : ∀ (R : Prop_) (nr : BitVec 64) (args : List Val) (k : Val → Prop_),
      A.logic.Entails
        (A.logic.sepConj R (A.wpSyscall .erased cfg onExit nr args k))
        (A.wpSyscall .erased cfg onExit nr args (fun r => A.logic.sepConj R (k r))))
    (fn : V4Fn) (plan : Mem2RegPlan) (hValid : checkMem2Reg fn plan = true)
    (jump : BlockId → List Val → Prop_) (post tailPost : List Val → Prop_)
    (blkId : BlockId) (args : List Val) (regs : RegEnv)
    (hWf : RegEnvWf plan.fields regs)
    (hAbs : AbsEnvMatches ab (entryAbsAt plan blkId).reverse args.reverse) :
    A.logic.Entails
      (A.logic.sepConj (planFieldsRes A.logic fn.allocas plan ab regs)
        (wpFuncM A envCtx cfg onExit
          (fun out =>
            match out with
            | .jump nb nvs nrs =>
                A.logic.sepImp
                  (A.logic.pure (RegEnvWf plan.fields nrs ∧
                    AbsEnvMatches ab (entryAbsAt plan nb).reverse nvs.reverse))
                  (A.logic.sepImp (planFieldsRes A.logic fn.allocas plan ab nrs) (jump nb nvs))
            | .ret vals nrs =>
                A.logic.sepImp (planFieldsRes A.logic fn.allocas plan ab nrs) (post vals))
          (fun vals =>
            A.logic.sepForallT fun nrs : RegEnv =>
              A.logic.sepImp (planFieldsRes A.logic fn.allocas plan ab nrs) (tailPost vals))
          (evalPromotedBlockStep (promoteFn fn plan) (A.symAddr envCtx) ab (A.tlsBase cfg)
            blkId args regs)))
      (wpBlockStep A .erased envCtx cfg fn ab post tailPost onExit jump blkId args) := by
  let L := A.logic
  letI : IpmLogic Prop_ := L
  rcases Bool.and_eq_true _ _ |>.mp hValid with ⟨hPlanValid, hEntryValid⟩
  simp only [evalPromotedBlockStep, promoteFn, List.getElem?_map, wpBlockStep]
  cases hBlk : fn.blocks[blkId]? with
  | none =>
      have hZipNone : (fn.blocks.zipIdx)[blkId]? = none :=
        List.getElem?_eq_none_iff.mpr (by simpa [List.length_zipIdx] using List.getElem?_eq_none_iff.mp hBlk)
      simp only [hZipNone, Option.map_none, wpFuncM]
      rw [L.sepConj_comm]; exact L.pure_sepConj_elim_left False.elim
  | some blk =>
      obtain ⟨hLt, hEq⟩ := List.getElem?_eq_some_iff.mp hBlk
      have hZipSome : (fn.blocks.zipIdx)[blkId]? = some (blk, blkId) := by simp [hLt, hEq]
      simp only [hZipSome, Option.map_some, promoteBlock, A.emitLeak_erased, L.emp_sepConj]
      have hTermOk := checkEntryAbs_block hEntryValid hBlk
      refine evalPromotedOps_sound A envCtx cfg ab onExit hSysFrame fn.allocas plan hPlanValid
        _ _ _ _ blk.ops (entryAbsAt plan blkId).reverse args.reverse regs hAbs hWf fun env' regs' hAbsEnd hWf' => ?_
      have hJumpApp : ∀ (nb : BlockId) (nvs : List Val),
          AbsEnvMatches ab (entryAbsAt plan nb).reverse nvs.reverse →
          L.Entails
            (L.sepConj (planFieldsRes L fn.allocas plan ab regs')
              (L.sepImp
                (L.pure (RegEnvWf plan.fields regs' ∧
                  AbsEnvMatches ab (entryAbsAt plan nb).reverse nvs.reverse))
                (L.sepImp (planFieldsRes L fn.allocas plan ab regs') (jump nb nvs))))
            (jump nb nvs) := fun nb nvs hAbsNb =>
        L.entails_trans (L.sepConj_mono (L.entails_refl _) (sepImp_elim_pure L ⟨hWf', hAbsNb⟩))
          (by rw [L.sepConj_comm]; exact AtomSep.IPM.IpmLogic.sepImp_mp _ _)
      cases hTerm : blk.term with
      | br tgt tArgs =>
          rw [hTerm] at hTermOk
          exact hJumpApp tgt (envGetList env' tArgs) (checkEdgeAbs_sound hTermOk hAbsEnd)
      | condBr _ tb tArgs eb eArgs =>
          rw [hTerm] at hTermOk
          simp only [checkTermAbs, Bool.and_eq_true] at hTermOk
          simp only [evalPromotedTerm, wpTerm, A.emitLeak_erased, L.emp_sepConj]
          split
          · exact hJumpApp tb (envGetList env' tArgs) (checkEdgeAbs_sound hTermOk.1 hAbsEnd)
          · exact hJumpApp eb (envGetList env' eArgs) (checkEdgeAbs_sound hTermOk.2 hAbsEnd)
      | switch scrut arms defTgt =>
          rw [hTerm] at hTermOk
          simp only [checkTermAbs, Bool.and_eq_true] at hTermOk
          simp only [evalPromotedTerm, wpTerm]
          cases hArm : arms[(envGet env' scrut).asNat]? with
          | some arm =>
              rcases arm with ⟨tgt, tArgs⟩
              simp only [wpFuncM, A.emitLeak_erased, L.emp_sepConj]
              exact hJumpApp tgt (envGetList env' tArgs)
                (checkEdgeAbs_sound (List.all_eq_true.mp hTermOk.1 _ (List.mem_of_getElem? hArm)) hAbsEnd)
          | none =>
              cases defTgt with
              | none => simp only [wpFuncM]; rw [L.sepConj_comm]; exact L.pure_sepConj_elim_left False.elim
              | some arm =>
                  rcases arm with ⟨tgt, tArgs⟩
                  simp only [wpFuncM, A.emitLeak_erased, L.emp_sepConj]
                  exact hJumpApp tgt (envGetList env' tArgs) (checkEdgeAbs_sound hTermOk.2 hAbsEnd)
      | ret _ =>
          simp only [evalPromotedTerm, wpFuncM, wpTerm]
          rw [L.sepConj_comm]; exact AtomSep.IPM.IpmLogic.sepImp_mp _ _
      | tailCall _ _ _ =>
          simp only [evalPromotedTerm, wpFuncM, wpTerm]
          refine sepCall_frame_m L _ _ _ _ _ fun _ => ?_
          rw [L.sepConj_comm]
          exact L.entails_trans (L.sepConj_mono (L.sepForallT_elim _ regs') (L.entails_refl _))
            (AtomSep.IPM.IpmLogic.sepImp_mp _ _)
      | tailCallInd _ _ _ =>
          simp only [evalPromotedTerm, wpFuncM, wpTerm, A.emitLeak_erased, L.emp_sepConj]
          refine sepCall_frame_m L _ _ _ _ _ fun _ => ?_
          rw [L.sepConj_comm]
          exact L.entails_trans (L.sepConj_mono (L.sepForallT_elim _ regs') (L.entails_refl _))
            (AtomSep.IPM.IpmLogic.sepImp_mp _ _)
      | unreachable =>
          simp only [evalPromotedTerm, wpFuncM, wpTerm]
          rw [L.sepConj_comm]; exact L.pure_sepConj_elim_left False.elim

end WpSound

private theorem slotKeptRes_of_noKept {Prop_ : Type} (L : IpmLogic Prop_) (base : BitVec 64) :
    ∀ ps : List SlotPiece, (∀ i off len, .kept i off len ∉ ps) → slotKeptRes L base ps = L.emp
  | [], _ => rfl
  | .kept i o l :: _, hNo => absurd (List.mem_cons_self ..) (hNo i o l)
  | .field _ _ _ :: rest, hNo | .pad _ _ :: rest, hNo =>
      slotKeptRes_of_noKept L base rest fun i o l hm => hNo i o l (List.mem_cons_of_mem _ hm)

private theorem fillGaps_noKept {cursor size : Nat} {ps out : List SlotPiece}
    (hFill : fillGaps cursor size ps = some out) (hNo : ∀ i o l, .kept i o l ∉ ps) :
    ∀ i o l, .kept i o l ∉ out := by
  induction ps generalizing cursor out with
  | nil =>
      simp only [fillGaps] at hFill
      split at hFill
      · injection hFill with hEq
        subst hEq
        intro i o l hm
        split at hm <;> simp at hm
      · contradiction
  | cons p rest ih =>
      simp only [fillGaps] at hFill
      split at hFill
      · cases hRec : fillGaps (p.off + p.len) size rest with
        | none => simp [hRec] at hFill
        | some restOut =>
            rw [hRec] at hFill; simp only [Option.map_some, Option.some.injEq] at hFill; subst hFill
            intro i o l hMem
            simp only [List.mem_append, List.mem_cons] at hMem
            rcases hMem with hGap | rfl | hInRest
            · split at hGap <;> simp at hGap
            · exact hNo i o l (List.mem_cons_self ..)
            · exact ih hRec (fun i o l hm => hNo i o l (List.mem_cons_of_mem _ hm)) i o l hInRest
      · contradiction

private theorem insertPieceByOff_mem {p q : SlotPiece} {ps : List SlotPiece}
    (h : q ∈ insertPieceByOff p ps) : q = p ∨ q ∈ ps := by
  induction ps with
  | nil => simp [insertPieceByOff] at h; exact Or.inl h
  | cons x xs ih =>
      simp only [insertPieceByOff] at h
      split at h
      · simpa only [List.mem_cons] using h
      · rcases List.mem_cons.mp h with rfl | hRec
        · exact Or.inr (List.mem_cons_self ..)
        · exact (ih hRec).imp id (List.mem_cons_of_mem _)

private theorem sortPiecesByOff_mem {q : SlotPiece} {ps : List SlotPiece}
    (h : q ∈ sortPiecesByOff ps) : q ∈ ps := by
  induction ps with
  | nil => simp [sortPiecesByOff] at h
  | cons _ _ ih =>
      rcases insertPieceByOff_mem h with rfl | hRec
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih hRec)

/-- When `plan.kept = []`, `planKeptRes` collapses to `L.emp`. -/
theorem planKeptRes_eq_emp_of_nil {Prop_ : Type} (L : IpmLogic Prop_)
    (allocas : List AllocaSlot) (plan : Mem2RegPlan) (ab : AllocaId → BitVec 64)
    (hNil : plan.kept = []) :
    planKeptRes L allocas plan ab = L.emp := by
  have hSlotEmp : ∀ s size, slotKeptRes L (ab s) ((buildSlotPartition s size plan).getD []) = L.emp := by
    intro s size
    cases hP : buildSlotPartition s size plan with
    | none => rfl
    | some ps =>
        refine slotKeptRes_of_noKept L (ab s) ps (fillGaps_noKept hP fun i o l hMem => ?_)
        have hIn := sortPiecesByOff_mem hMem
        simp only [hNil, List.zipIdx_nil, List.filterMap_nil, List.append_nil, List.mem_filterMap] at hIn
        rcases hIn with ⟨⟨_, _⟩, _, hSome⟩; split at hSome <;> simp at hSome
  unfold planKeptRes allSlotPartitions
  generalize 0 = idx
  induction allocas generalizing idx with
  | nil => rfl
  | cons _ _ ih => simp only [List.zipIdx_cons, List.map_cons, List.foldr_cons, hSlotEmp, L.emp_sepConj, ih]

/-! ## 5. Compositional Promoted-State WP (`wpPromotedBlock`) -/

/-- Typeclass witnessing the `.erased` syscall framing law for an architecture `A`,
    so stepping tactics can discharge `hSysFrame` automatically while staying ISA-agnostic. -/
class V4ArchSysFrame {Prop_ : Type} (A : V4Arch Prop_) : Prop where
  sysFrame : ∀ (cfg : A.CallCfg)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (R : Prop_) (nr : BitVec 64) (args : List Val) (k : Val → Prop_),
    A.logic.Entails
      (A.logic.sepConj R (A.wpSyscall .erased cfg onExit nr args k))
      (A.wpSyscall .erased cfg onExit nr args (fun r => A.logic.sepConj R (k r)))

section WpPromoted

variable {Prop_ : Type} (A : V4Arch Prop_) (envCtx : A.EnvCtx) (cfg : A.CallCfg)
  (ab : AllocaId → BitVec 64)
  (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)

/-- Compositional total-correctness WP for a `mem2reg`-promoted function at `(blkId, args, regs)`:
    privately threads `RegEnvWf`, inter-block `AbsEnvMatches`, `planFieldsRes`, and `planPadsRes`,
    and auto-reclaims promoted cells + padding into `|==> boundedAllocas` at every exit. -/
@[expose] def wpPromotedBlock (fn : V4Fn) (plan : Mem2RegPlan)
    (post tailPost : List Val → Prop_) (blkId : BlockId) (args : List Val) (regs : RegEnv) : Prop_ :=
  let L := A.logic
  L.sepImp
    (L.pure (RegEnvWf plan.fields regs ∧
      AbsEnvMatches ab (entryAbsAt plan blkId).reverse args.reverse))
    (L.sepImp (planFieldsRes L fn.allocas plan ab regs)
      (L.sepImp (planPadsRes L fn.allocas plan ab)
        (wpBlockTerm A .erased envCtx cfg fn ab
          (fun rets => L.bupd (L.sepConj (boundedAllocas L fn.allocas ab) (post rets)))
          (fun rets => L.bupd (L.sepConj (boundedAllocas L fn.allocas ab) (tailPost rets)))
          onExit blkId args)))

/-- Entry bridge from `wpPromotedBlock` at `fn.entry` to `wpFnTerm` with full `boundedAllocas`
    (splits `boundedAllocas` into `planKeptRes` + privately managed promoted fields and padding). -/
theorem wpFnTerm_of_wpPromotedBlock (fn : V4Fn) (plan : Mem2RegPlan)
    (hValid : checkMem2Reg fn plan = true) (pre : Prop_) (post tailPost : List Val → Prop_)
    (args : List Val)
    (hEntry : A.logic.Entails (A.logic.sepConj pre (planKeptRes A.logic fn.allocas plan ab))
      (wpPromotedBlock A envCtx cfg ab onExit fn plan post tailPost fn.entry args (initRegs plan))) :
    A.logic.Entails (A.logic.sepConj pre (boundedAllocas A.logic fn.allocas ab))
      (wpFnTerm A .erased envCtx cfg fn ab
        (fun rets => A.logic.bupd (A.logic.sepConj (boundedAllocas A.logic fn.allocas ab) (post rets)))
        (fun rets => A.logic.bupd (A.logic.sepConj (boundedAllocas A.logic fn.allocas ab) (tailPost rets)))
        onExit args) := by
  let L := A.logic
  letI : IpmLogic Prop_ := L
  have hLayout : checkPlanLayout fn.allocas plan = true := by
    simp only [checkMem2Reg, checkPlanValid, Bool.and_eq_true] at hValid; exact hValid.1.1
  have hEntryOk : checkEntryAbs fn plan = true := by
    simp only [checkMem2Reg, Bool.and_eq_true] at hValid; exact hValid.2
  refine L.entails_trans (L.sepConj_mono (L.entails_refl _)
    (boundedAllocas_split_plan L fn.allocas plan ab hLayout)) ?_
  rw [sepConj_swap_l_m L (planFieldsRes _ _ _ _ _) (planKeptRes _ _ _ _), ← L.sepConj_assoc pre,
    ← L.sepConj_assoc (L.sepConj pre _)]
  refine L.entails_trans
    (L.sepConj_mono (L.sepConj_mono hEntry (L.entails_refl _)) (L.entails_refl _)) ?_
  unfold wpPromotedBlock wpFnTerm
  refine L.entails_trans (L.sepConj_mono
    (L.sepConj_mono (sepImp_elim_pure L ⟨regEnvWf_init plan, checkEntryAbs_entry hEntryOk ab args⟩)
      (L.entails_refl _)) (L.entails_refl _)) ?_
  exact L.entails_trans (L.sepConj_mono (AtomSep.IPM.IpmLogic.sepImp_mp _ _) (L.entails_refl _))
    (AtomSep.IPM.IpmLogic.sepImp_mp _ _)

/-- Zero-kept entry bridge: when `plan.kept = []`, `planKeptRes = emp` disappears. -/
theorem wpFnTerm_of_wpPromotedBlock_noKept (fn : V4Fn) (plan : Mem2RegPlan)
    (hValid : checkMem2Reg fn plan = true) (hNil : plan.kept = [])
    (pre : Prop_) (post tailPost : List Val → Prop_) (args : List Val)
    (hEntry : A.logic.Entails pre
      (wpPromotedBlock A envCtx cfg ab onExit fn plan post tailPost fn.entry args (initRegs plan))) :
    A.logic.Entails (A.logic.sepConj pre (boundedAllocas A.logic fn.allocas ab))
      (wpFnTerm A .erased envCtx cfg fn ab
        (fun rets => A.logic.bupd (A.logic.sepConj (boundedAllocas A.logic fn.allocas ab) (post rets)))
        (fun rets => A.logic.bupd (A.logic.sepConj (boundedAllocas A.logic fn.allocas ab) (tailPost rets)))
        onExit args) := by
  refine wpFnTerm_of_wpPromotedBlock A envCtx cfg ab onExit fn plan hValid pre post tailPost args ?_
  rw [planKeptRes_eq_emp_of_nil A.logic fn.allocas plan ab hNil, A.logic.sepConj_emp]
  exact hEntry

/-- Structured `Nat`-indexed loop induction for `wpPromotedBlock` with `regs : RegEnv`
    threaded purely as a Lean parameter. -/
theorem wpPromotedBlock_loop_nat (fn : V4Fn) (plan : Mem2RegPlan)
    (post tailPost : List Val → Prop_) (loopBlk : BlockId) (Inv : Nat → List Val → RegEnv → Prop_)
    (hStep : ∀ n args regs,
      (∀ m < n, ∀ args' regs',
        A.logic.Entails (Inv m args' regs')
          (wpPromotedBlock A envCtx cfg ab onExit fn plan post tailPost loopBlk args' regs')) →
      A.logic.Entails (Inv n args regs)
        (wpPromotedBlock A envCtx cfg ab onExit fn plan post tailPost loopBlk args regs)) :
    ∀ n args regs,
      A.logic.Entails (Inv n args regs)
        (wpPromotedBlock A envCtx cfg ab onExit fn plan post tailPost loopBlk args regs) := fun n =>
  Nat.strongRecOn (motive := fun k => ∀ args regs,
    A.logic.Entails (Inv k args regs)
      (wpPromotedBlock A envCtx cfg ab onExit fn plan post tailPost loopBlk args regs)) n
    fun k ih args regs => hStep k args regs fun m hm args' regs' => ih m hm args' regs'

section WithSysFrame

variable (hSysFrame : ∀ (R : Prop_) (nr : BitVec 64) (args : List Val) (k : Val → Prop_),
  A.logic.Entails
    (A.logic.sepConj R (A.wpSyscall .erased cfg onExit nr args k))
    (A.wpSyscall .erased cfg onExit nr args (fun r => A.logic.sepConj R (k r))))

include hSysFrame

/-- Single-block step rule for `wpPromotedBlock`: steps one block in `FuncM` (`evalPromotedBlockStep`)
    with zero `allocaRes`/`planFieldsRes`/`planPadsRes` boilerplate and auto-reclamation on exit. -/
theorem wpPromotedBlock_step (fn : V4Fn) (plan : Mem2RegPlan)
    (hValid : checkMem2Reg fn plan = true) (post tailPost : List Val → Prop_)
    (blkId : BlockId) (args : List Val) (regs : RegEnv) :
    A.logic.Entails
      (wpFuncM A envCtx cfg onExit
        (fun out =>
          match out with
          | .jump nb nvs nrs =>
              wpPromotedBlock A envCtx cfg ab onExit fn plan post tailPost nb nvs nrs
          | .ret vals _nrs =>
              A.logic.bupd (A.logic.sepConj (planKeptRes A.logic fn.allocas plan ab) (post vals)))
        (fun vals =>
          A.logic.bupd (A.logic.sepConj (planKeptRes A.logic fn.allocas plan ab) (tailPost vals)))
        (evalPromotedBlockStep (promoteFn fn plan) (A.symAddr envCtx) ab (A.tlsBase cfg)
          blkId args regs))
      (wpPromotedBlock A envCtx cfg ab onExit fn plan post tailPost blkId args regs) := by
  let L := A.logic
  letI : IpmLogic Prop_ := L
  have hLayout : checkPlanLayout fn.allocas plan = true := by
    simp only [checkMem2Reg, checkPlanValid, Bool.and_eq_true] at hValid; exact hValid.1.1
  unfold wpPromotedBlock
  refine L.sepImp_intro ?_; rw [L.sepConj_comm]
  refine L.pure_sepConj_elim_left fun ⟨hWf, hAbs⟩ => L.sepImp_intro <| L.sepImp_intro ?_
  rw [L.sepConj_assoc, sepConj_swap_l_m L _ (planFieldsRes L fn.allocas plan ab regs),
    L.sepConj_comm _ (planPadsRes L fn.allocas plan ab)]
  refine L.entails_trans (L.sepConj_mono (L.entails_refl _)
    (wpFuncM_frame_l A envCtx cfg onExit hSysFrame (planPadsRes L fn.allocas plan ab) _ _ _)) <|
    L.entails_trans ?_ (L.entails_trans
      (mem2reg_blockStep_sound A envCtx cfg ab onExit hSysFrame fn plan hValid
        (wpBlockTerm A .erased envCtx cfg fn ab
          (fun rets => L.bupd (L.sepConj (boundedAllocas L fn.allocas ab) (post rets)))
          (fun rets => L.bupd (L.sepConj (boundedAllocas L fn.allocas ab) (tailPost rets))) onExit)
        (fun rets => L.bupd (L.sepConj (boundedAllocas L fn.allocas ab) (post rets)))
        (fun rets => L.bupd (L.sepConj (boundedAllocas L fn.allocas ab) (tailPost rets)))
        blkId args regs hWf hAbs)
      (wpBlockTerm_unfold A .erased envCtx cfg fn ab _ _ onExit blkId args))
  refine L.sepConj_mono (L.entails_refl _) (wpFuncM_mono A envCtx cfg onExit ?_ ?_ _)
  · rintro (⟨nb, nvs, nrs⟩ | ⟨vals, nrs⟩)
    · refine L.sepImp_intro ?_; rw [L.sepConj_comm]
      refine L.pure_sepConj_elim_left fun hNext => L.sepImp_intro ?_
      refine L.entails_trans (L.sepConj_mono (L.sepConj_mono (L.entails_refl _)
        (sepImp_elim_pure L hNext)) (L.entails_refl _)) ?_
      rw [L.sepConj_comm (planPadsRes _ _ _ _), L.sepConj_assoc,
        L.sepConj_comm (planPadsRes _ _ _ _), ← L.sepConj_assoc]
      exact L.entails_trans (L.sepConj_mono (AtomSep.IPM.IpmLogic.sepImp_mp _ _) (L.entails_refl _))
        (AtomSep.IPM.IpmLogic.sepImp_mp _ _)
    · refine L.sepImp_intro ?_; rw [L.sepConj_comm]
      exact reclaim_with_post L fn.allocas plan ab hLayout nrs (post vals)
  · intro vals
    refine L.sepForallT_intro fun nrs => L.sepImp_intro ?_; rw [L.sepConj_comm]
    exact reclaim_with_post L fn.allocas plan ab hLayout nrs (tailPost vals)

/-- O(1) single-block step rule: opens block `blkId` directly via `promoteBlock` without reducing
    `promoteFn` on any other block of `fn`. -/
theorem wpPromotedBlock_step_blk (fn : V4Fn) (plan : Mem2RegPlan)
    (hValid : checkMem2Reg fn plan = true) (post tailPost : List Val → Prop_)
    (blkId : BlockId) (hLt : blkId < fn.blocks.length) (args : List Val) (regs : RegEnv) :
    A.logic.Entails
      (wpFuncM A envCtx cfg onExit
        (fun out =>
          match out with
          | .jump nb nvs nrs =>
              wpPromotedBlock A envCtx cfg ab onExit fn plan post tailPost nb nvs nrs
          | .ret vals _nrs =>
              A.logic.bupd (A.logic.sepConj (planKeptRes A.logic fn.allocas plan ab) (post vals)))
        (fun vals =>
          A.logic.bupd (A.logic.sepConj (planKeptRes A.logic fn.allocas plan ab) (tailPost vals)))
        (evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg)
          (promoteBlock plan blkId (fn.blocks[blkId]'hLt)).ops args.reverse regs
          (fun env' regs' => evalPromotedTerm (fn.blocks[blkId]'hLt).term env' regs')))
      (wpPromotedBlock A envCtx cfg ab onExit fn plan post tailPost blkId args regs) := by
  rw [← evalPromotedBlockStep_eq fn plan (A.symAddr envCtx) ab (A.tlsBase cfg) blkId hLt args regs]
  exact wpPromotedBlock_step A envCtx cfg ab onExit hSysFrame fn plan hValid post tailPost blkId args regs

/-- Zero-kept O(1) single-block step rule: drops `planKeptRes` (`emp`) from exit continuations. -/
theorem wpPromotedBlock_step_blk_noKept (fn : V4Fn) (plan : Mem2RegPlan)
    (hValid : checkMem2Reg fn plan = true) (hNil : plan.kept = [])
    (post tailPost : List Val → Prop_) (blkId : BlockId) (hLt : blkId < fn.blocks.length)
    (args : List Val) (regs : RegEnv) :
    A.logic.Entails
      (wpFuncM A envCtx cfg onExit
        (fun out =>
          match out with
          | .jump nb nvs nrs =>
              wpPromotedBlock A envCtx cfg ab onExit fn plan post tailPost nb nvs nrs
          | .ret vals _nrs => A.logic.bupd (post vals))
        (fun vals => A.logic.bupd (tailPost vals))
        (evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg)
          (promoteBlock plan blkId (fn.blocks[blkId]'hLt)).ops args.reverse regs
          (fun env' regs' => evalPromotedTerm (fn.blocks[blkId]'hLt).term env' regs')))
      (wpPromotedBlock A envCtx cfg ab onExit fn plan post tailPost blkId args regs) := by
  have h := wpPromotedBlock_step_blk A envCtx cfg ab onExit hSysFrame fn plan hValid
    post tailPost blkId hLt args regs
  rw [planKeptRes_eq_emp_of_nil A.logic fn.allocas plan ab hNil] at h
  simpa only [A.logic.emp_sepConj] using h

/-- Linear-time single-block step rule accepting a pre-reduced block lookup `hBlk` and promoted
    ops equality `hOps` (supports `L2.raiseFn` and `promoteOps_empty` without naive WHNF). -/
theorem wpPromotedBlock_step_blk_eq (fn : V4Fn) (plan : Mem2RegPlan)
    (hValid : checkMem2Reg fn plan = true) (post tailPost : List Val → Prop_)
    (blkId : BlockId) {blk : V4Block} (hBlk : fn.blocks[blkId]? = some blk)
    {ops : List PromotedOp} (hOps : (promoteBlock plan blkId blk).ops = ops)
    (args : List Val) (regs : RegEnv) :
    A.logic.Entails
      (wpFuncM A envCtx cfg onExit
        (fun out =>
          match out with
          | .jump nb nvs nrs =>
              wpPromotedBlock A envCtx cfg ab onExit fn plan post tailPost nb nvs nrs
          | .ret vals _nrs =>
              A.logic.bupd (A.logic.sepConj (planKeptRes A.logic fn.allocas plan ab) (post vals)))
        (fun vals =>
          A.logic.bupd (A.logic.sepConj (planKeptRes A.logic fn.allocas plan ab) (tailPost vals)))
        (evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg) ops args.reverse regs
          (fun env' regs' => evalPromotedTerm blk.term env' regs')))
      (wpPromotedBlock A envCtx cfg ab onExit fn plan post tailPost blkId args regs) := by
  rw [← hOps, ← evalPromotedBlockStep_of_eq fn plan (A.symAddr envCtx) ab (A.tlsBase cfg) blkId hBlk args regs]
  exact wpPromotedBlock_step A envCtx cfg ab onExit hSysFrame fn plan hValid post tailPost blkId args regs

/-- Zero-kept linear-time single-block step rule accepting `hBlk` and `hOps`. -/
theorem wpPromotedBlock_step_blk_noKept_eq (fn : V4Fn) (plan : Mem2RegPlan)
    (hValid : checkMem2Reg fn plan = true) (hNil : plan.kept = [])
    (post tailPost : List Val → Prop_) (blkId : BlockId) {blk : V4Block}
    (hBlk : fn.blocks[blkId]? = some blk)
    {ops : List PromotedOp} (hOps : (promoteBlock plan blkId blk).ops = ops)
    (args : List Val) (regs : RegEnv) :
    A.logic.Entails
      (wpFuncM A envCtx cfg onExit
        (fun out =>
          match out with
          | .jump nb nvs nrs =>
              wpPromotedBlock A envCtx cfg ab onExit fn plan post tailPost nb nvs nrs
          | .ret vals _nrs => A.logic.bupd (post vals))
        (fun vals => A.logic.bupd (tailPost vals))
        (evalPromotedOps (A.symAddr envCtx) ab (A.tlsBase cfg) ops args.reverse regs
          (fun env' regs' => evalPromotedTerm blk.term env' regs')))
      (wpPromotedBlock A envCtx cfg ab onExit fn plan post tailPost blkId args regs) := by
  have h := wpPromotedBlock_step_blk_eq A envCtx cfg ab onExit hSysFrame fn plan hValid
    post tailPost blkId hBlk hOps args regs
  rw [planKeptRes_eq_emp_of_nil A.logic fn.allocas plan ab hNil] at h
  simpa only [A.logic.emp_sepConj] using h

private theorem wpPromotedBlock_of_runPromotedBlock (fn : V4Fn) (plan : Mem2RegPlan)
    (hValid : checkMem2Reg fn plan = true) (post tailPost : List Val → Prop_) :
    ∀ (fuel : Nat) (blkId : BlockId) (args : List Val) (regs : RegEnv),
      A.logic.Entails
        (wpFuncM A envCtx cfg onExit
          (fun (vals, _nrs) =>
            A.logic.bupd (A.logic.sepConj (planKeptRes A.logic fn.allocas plan ab) (post vals)))
          (fun vals =>
            A.logic.bupd (A.logic.sepConj (planKeptRes A.logic fn.allocas plan ab) (tailPost vals)))
          (runPromotedBlock (promoteFn fn plan) (A.symAddr envCtx) ab (A.tlsBase cfg)
            fuel blkId args regs))
        (wpPromotedBlock A envCtx cfg ab onExit fn plan post tailPost blkId args regs) := by
  intro fuel
  induction fuel with
  | zero =>
      intro _ _ _
      simp only [runPromotedBlock, FuncM.whileFuel, wpFuncM]
      exact A.logic.entails_trans (by rw [A.logic.sepConj_emp]; exact A.logic.entails_refl _)
        (A.logic.pure_sepConj_elim_left False.elim)
  | succ n ih =>
      intro blkId args regs
      simp only [runPromotedBlock, FuncM.whileFuel]
      rw [wpFuncM_bind, wpFuncM_bind]
      refine A.logic.entails_trans (wpFuncM_mono A envCtx cfg onExit ?_ (fun _ => A.logic.entails_refl _) _)
        (wpPromotedBlock_step A envCtx cfg ab onExit hSysFrame fn plan hValid post tailPost blkId args regs)
      rintro (⟨nb, nvs, nrs⟩ | ⟨_, _⟩)
      · exact ih nb nvs nrs
      · exact A.logic.entails_refl _

/-- Direct introduction form for whole-function `runPromotedFn` proofs holding `pre ∗ boundedAllocas`. -/
theorem mem2reg_wpFnTerm_intro (fn : V4Fn) (plan : Mem2RegPlan)
    (hValid : checkMem2Reg fn plan = true) (pre : Prop_) (post tailPost : List Val → Prop_)
    (fuel : Nat) (args : List Val)
    (hBody : A.logic.Entails (A.logic.sepConj pre (planKeptRes A.logic fn.allocas plan ab))
      (wpFuncM A envCtx cfg onExit
        (fun (vals, _nrs) =>
          A.logic.bupd (A.logic.sepConj (planKeptRes A.logic fn.allocas plan ab) (post vals)))
        (fun vals =>
          A.logic.bupd (A.logic.sepConj (planKeptRes A.logic fn.allocas plan ab) (tailPost vals)))
        (runPromotedFn (promoteFn fn plan) (A.symAddr envCtx) ab (A.tlsBase cfg) fuel args))) :
    A.logic.Entails (A.logic.sepConj pre (boundedAllocas A.logic fn.allocas ab))
      (wpFnTerm A .erased envCtx cfg fn ab
        (fun rets => A.logic.bupd (A.logic.sepConj (boundedAllocas A.logic fn.allocas ab) (post rets)))
        (fun rets => A.logic.bupd (A.logic.sepConj (boundedAllocas A.logic fn.allocas ab) (tailPost rets)))
        onExit args) :=
  wpFnTerm_of_wpPromotedBlock A envCtx cfg ab onExit fn plan hValid pre post tailPost args <|
    A.logic.entails_trans hBody
      (wpPromotedBlock_of_runPromotedBlock A envCtx cfg ab onExit hSysFrame fn plan hValid
        post tailPost fuel fn.entry args (initRegs plan))

/-- Zero-kept corollary: when all accessed stack slots are promoted (`plan.kept = []`),
    there are no `allocaRes`, `ptsToUninit`, or `|==>` obligations in the user proof. -/
theorem mem2reg_wpFnTerm_noKept (fn : V4Fn) (plan : Mem2RegPlan)
    (hValid : checkMem2Reg fn plan = true) (hNil : plan.kept = [])
    (pre : Prop_) (post tailPost : List Val → Prop_) (fuel : Nat) (args : List Val)
    (hBody : A.logic.Entails pre
      (wpFuncM A envCtx cfg onExit (fun (vals, _nrs) => post vals) tailPost
        (runPromotedFn (promoteFn fn plan) (A.symAddr envCtx) ab (A.tlsBase cfg) fuel args))) :
    A.logic.Entails (A.logic.sepConj pre (boundedAllocas A.logic fn.allocas ab))
      (wpFnTerm A .erased envCtx cfg fn ab
        (fun rets => A.logic.bupd (A.logic.sepConj (boundedAllocas A.logic fn.allocas ab) (post rets)))
        (fun rets => A.logic.bupd (A.logic.sepConj (boundedAllocas A.logic fn.allocas ab) (tailPost rets)))
        onExit args) := by
  refine mem2reg_wpFnTerm_intro A envCtx cfg ab onExit hSysFrame fn plan hValid pre post tailPost fuel args ?_
  simp only [planKeptRes_eq_emp_of_nil A.logic fn.allocas plan ab hNil, A.logic.sepConj_emp, A.logic.emp_sepConj]
  exact A.logic.entails_trans hBody (wpFuncM_mono A envCtx cfg onExit
    (fun ⟨_, _⟩ => A.logic.bupd_intro _) (fun _ => A.logic.bupd_intro _) _)

end WithSysFrame

end WpPromoted

/-! ## 6. Zero-SL Pure & Pure-Buffer Execution (`BufReaches`) -/

/-- Pure functional region execution over `(BlockId, List Val, RegEnv, BufMem)`:
    runs `pfn` with zero separation logic via `BufFuncMReaches` (supporting O(1) indexed
    `load_at`/`store_at` and angelic `.uninit` reads `load_uninit_at`) until hitting any
    `(out, mem)` satisfying `Stop`. -/
inductive BufReaches (pfn : PromotedFn) (symAddr : SymId → BitVec 64)
    (ab : AllocaId → BitVec 64) (tls : BitVec 64)
    (Stop : StepOutcome → BufMem → Prop) :
    BlockId → List Val → RegEnv → BufMem → Prop where
  | done (b : BlockId) (vs : List Val) (rs : RegEnv) (m : BufMem)
      (h : Stop (.jump b vs rs) m) :
      BufReaches pfn symAddr ab tls Stop b vs rs m
  | stepMid (b : BlockId) (vs : List Val) (rs : RegEnv) (m : BufMem)
      (Mid : StepOutcome → BufMem → Prop)
      (hStep : BufFuncMReaches m (evalPromotedBlockStep pfn symAddr ab tls b vs rs) Mid)
      (hRet : ∀ vals nrs m₁, Mid (.ret vals nrs) m₁ → Stop (.ret vals nrs) m₁)
      (hJump : ∀ nb nvs nrs m₁, Mid (.jump nb nvs nrs) m₁ →
        BufReaches pfn symAddr ab tls Stop nb nvs nrs m₁) :
      BufReaches pfn symAddr ab tls Stop b vs rs m

/-- O(1) single-block step for `promoteFn fn plan`: opens only block `b` via `promoteBlock`
    without reducing `promoteFn` on any other block. -/
theorem BufReaches.step_blk {fn : V4Fn} {plan : Mem2RegPlan}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop}
    {b : BlockId} (hLt : b < fn.blocks.length)
    {vs : List Val} {rs : RegEnv} {m : BufMem}
    (hStep : BufFuncMReaches m
      (evalPromotedOps symAddr ab tls
        (promoteBlock plan b (fn.blocks[b]'hLt)).ops vs.reverse rs
        (fun env' regs' => evalPromotedTerm (fn.blocks[b]'hLt).term env' regs'))
      (fun out m₁ =>
        match out with
        | .ret vals nrs => Stop (.ret vals nrs) m₁
        | .jump nb nvs nrs => BufReaches (promoteFn fn plan) symAddr ab tls Stop nb nvs nrs m₁)) :
    BufReaches (promoteFn fn plan) symAddr ab tls Stop b vs rs m := by
  refine BufReaches.stepMid b vs rs m
    (fun out m₁ => match out with
      | .ret vals nrs => Stop (.ret vals nrs) m₁
      | .jump nb nvs nrs => BufReaches (promoteFn fn plan) symAddr ab tls Stop nb nvs nrs m₁)
    ?_ (fun _ _ _ h => h) (fun _ _ _ _ h => h)
  rw [evalPromotedBlockStep_eq fn plan symAddr ab tls b hLt vs rs]
  exact hStep

/-- Linear-time `BufReaches` single-block step accepting a pre-reduced block lookup `hBlk` and
    promoted ops equality `hOps` (supports `L2.raiseFn` and `promoteOps_empty`). -/
theorem BufReaches.step_blk_eq {fn : V4Fn} {plan : Mem2RegPlan}
    {symAddr : SymId → BitVec 64} {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    {Stop : StepOutcome → BufMem → Prop}
    {b : BlockId} {blk : V4Block} (hBlk : fn.blocks[b]? = some blk)
    {ops : List PromotedOp} (hOps : (promoteBlock plan b blk).ops = ops)
    {vs : List Val} {rs : RegEnv} {m : BufMem}
    (hStep : BufFuncMReaches m
      (evalPromotedOps symAddr ab tls ops vs.reverse rs
        (fun env' regs' => evalPromotedTerm blk.term env' regs'))
      (fun out m₁ =>
        match out with
        | .ret vals nrs => Stop (.ret vals nrs) m₁
        | .jump nb nvs nrs => BufReaches (promoteFn fn plan) symAddr ab tls Stop nb nvs nrs m₁)) :
    BufReaches (promoteFn fn plan) symAddr ab tls Stop b vs rs m := by
  refine BufReaches.stepMid b vs rs m
    (fun out m₁ => match out with
      | .ret vals nrs => Stop (.ret vals nrs) m₁
      | .jump nb nvs nrs => BufReaches (promoteFn fn plan) symAddr ab tls Stop nb nvs nrs m₁)
    ?_ (fun _ _ _ h => h) (fun _ _ _ _ h => h)
  rw [evalPromotedBlockStep_of_eq fn plan symAddr ab tls b hBlk vs rs, hOps]
  exact hStep

/-- Structured `Nat`-indexed loop induction in pure `BufReaches`. -/
theorem BufReaches.loop_nat {pfn : PromotedFn} {symAddr : SymId → BitVec 64}
    {ab : AllocaId → BitVec 64} {tls : BitVec 64}
    (loopBlk : BlockId) (Inv : Nat → List Val → RegEnv → BufMem → Prop)
    (Exit : StepOutcome → BufMem → Prop)
    (hStep : ∀ n vs rs m,
      (∀ k < n, ∀ vs' rs' m', Inv k vs' rs' m' →
        BufReaches pfn symAddr ab tls Exit loopBlk vs' rs' m') →
      Inv n vs rs m →
      BufReaches pfn symAddr ab tls Exit loopBlk vs rs m) :
    ∀ n vs rs m, Inv n vs rs m → BufReaches pfn symAddr ab tls Exit loopBlk vs rs m := fun n =>
  Nat.strongRecOn (motive := fun k => ∀ vs rs m, Inv k vs rs m →
    BufReaches pfn symAddr ab tls Exit loopBlk vs rs m) n
    fun k ih vs rs m hInv => hStep k vs rs m (fun j hj vs' rs' m' hJ => ih j hj vs' rs' m' hJ) hInv

section BufBridges

variable {Prop_ : Type} (A : V4Arch Prop_) (envCtx : A.EnvCtx) (cfg : A.CallCfg)
  (ab : AllocaId → BitVec 64)
  (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
  (hSysFrame : ∀ (R : Prop_) (nr : BitVec 64) (args : List Val) (k : Val → Prop_),
    A.logic.Entails
      (A.logic.sepConj R (A.wpSyscall .erased cfg onExit nr args k))
      (A.wpSyscall .erased cfg onExit nr args (fun r => A.logic.sepConj R (k r))))

include hSysFrame

/-- Hybrid soundness (`wpPromotedBlock_of_bufReaches`): any call-free region or loop
    proved purely via `BufReaches` lifts directly into `wpPromotedBlock` with an arbitrary SL frame `F`. -/
theorem wpPromotedBlock_of_bufReaches (fn : V4Fn) (plan : Mem2RegPlan)
    (hValid : checkMem2Reg fn plan = true) (post tailPost : List Val → Prop_)
    (Stop : StepOutcome → BufMem → Prop) (F : Prop_)
    {b : BlockId} {vs : List Val} {rs : RegEnv} {m : BufMem}
    (hReach : BufReaches (promoteFn fn plan) (A.symAddr envCtx) ab (A.tlsBase cfg) Stop b vs rs m)
    (hJump : ∀ nb nvs nrs m', Stop (.jump nb nvs nrs) m' →
      A.logic.Entails (A.logic.sepConj (interpBufMem A.logic m') F)
        (wpPromotedBlock A envCtx cfg ab onExit fn plan post tailPost nb nvs nrs))
    (hRet : ∀ vals nrs m', Stop (.ret vals nrs) m' →
      A.logic.Entails (A.logic.sepConj (interpBufMem A.logic m') F)
        (A.logic.bupd (A.logic.sepConj (planKeptRes A.logic fn.allocas plan ab) (post vals)))) :
    A.logic.Entails (A.logic.sepConj (interpBufMem A.logic m) F)
      (wpPromotedBlock A envCtx cfg ab onExit fn plan post tailPost b vs rs) := by
  induction hReach with
  | done _ _ _ _ h => exact hJump _ _ _ _ h
  | stepMid b' vs' rs' _ _ hStep hR _ ih =>
      refine A.logic.entails_trans (wpFuncM_of_bufFuncMReaches A envCtx cfg onExit hStep ?_)
        (wpPromotedBlock_step A envCtx cfg ab onExit hSysFrame fn plan hValid post tailPost b' vs' rs')
      rintro (⟨nb, nvs, nrs⟩ | ⟨vals, nrs⟩) m₁ hM
      · exact ih nb nvs nrs m₁ hM
      · exact hRet vals nrs m₁ (hR vals nrs m₁ hM)

/-- Whole-function bridge (`wpFnTerm_of_bufReaches`): lifts a `BufReaches` proof (including kept
    stack ranges packed into `m₀`/`F`) directly into `wpFnTerm`. -/
theorem wpFnTerm_of_bufReaches (fn : V4Fn) (plan : Mem2RegPlan)
    (hValid : checkMem2Reg fn plan = true) (args rets : List Val) (m₀ m₁ : BufMem)
    (pre F : Prop_) (post tailPost : List Val → Prop_)
    (hPre : A.logic.Entails (A.logic.sepConj pre (planKeptRes A.logic fn.allocas plan ab))
      (A.logic.sepConj (interpBufMem A.logic m₀) F))
    (hReach : BufReaches (promoteFn fn plan) (A.symAddr envCtx) ab (A.tlsBase cfg)
      (fun out m' => (∃ nrs, out = .ret rets nrs) ∧ m' = m₁) fn.entry args (initRegs plan) m₀)
    (hPost : A.logic.Entails (A.logic.sepConj (interpBufMem A.logic m₁) F)
      (A.logic.bupd (A.logic.sepConj (planKeptRes A.logic fn.allocas plan ab) (post rets)))) :
    A.logic.Entails (A.logic.sepConj pre (boundedAllocas A.logic fn.allocas ab))
      (wpFnTerm A .erased envCtx cfg fn ab
        (fun rs => A.logic.bupd (A.logic.sepConj (boundedAllocas A.logic fn.allocas ab) (post rs)))
        (fun rs => A.logic.bupd (A.logic.sepConj (boundedAllocas A.logic fn.allocas ab) (tailPost rs)))
        onExit args) := by
  refine wpFnTerm_of_wpPromotedBlock A envCtx cfg ab onExit fn plan hValid pre post tailPost args <|
    A.logic.entails_trans hPre <|
      wpPromotedBlock_of_bufReaches A envCtx cfg ab onExit hSysFrame fn plan hValid post tailPost _ F hReach ?_ ?_
  · rintro _ _ _ _ ⟨⟨_, hEq⟩, _⟩; cases hEq
  · rintro _ _ _ ⟨⟨_, hEq⟩, rfl⟩; injection hEq with hVals _; subst hVals; exact hPost

/-- Zero-kept whole-function bridge (`wpFnTerm_of_bufReaches_noKept`): when `plan.kept = []`,
    proving `BufReaches` to `.ret rets _` discharges `wpFnTerm` with zero separation logic inside
    the function body. -/
theorem wpFnTerm_of_bufReaches_noKept (fn : V4Fn) (plan : Mem2RegPlan)
    (hValid : checkMem2Reg fn plan = true) (hNil : plan.kept = [])
    (args rets : List Val) (m₀ m₁ : BufMem) (F : Prop_) (post tailPost : List Val → Prop_)
    (hReach : BufReaches (promoteFn fn plan) (A.symAddr envCtx) ab (A.tlsBase cfg)
      (fun out m' => (∃ nrs, out = .ret rets nrs) ∧ m' = m₁) fn.entry args (initRegs plan) m₀)
    (hPost : A.logic.Entails (A.logic.sepConj (interpBufMem A.logic m₁) F) (post rets)) :
    A.logic.Entails
      (A.logic.sepConj (A.logic.sepConj (interpBufMem A.logic m₀) F)
        (boundedAllocas A.logic fn.allocas ab))
      (wpFnTerm A .erased envCtx cfg fn ab
        (fun rs => A.logic.bupd (A.logic.sepConj (boundedAllocas A.logic fn.allocas ab) (post rs)))
        (fun rs => A.logic.bupd (A.logic.sepConj (boundedAllocas A.logic fn.allocas ab) (tailPost rs)))
        onExit args) := by
  let L := A.logic
  have hKept := planKeptRes_eq_emp_of_nil L fn.allocas plan ab hNil
  refine wpFnTerm_of_bufReaches A envCtx cfg ab onExit hSysFrame fn plan hValid
    args rets m₀ m₁ (L.sepConj (interpBufMem L m₀) F) F post tailPost ?_ hReach ?_
  · rw [hKept, L.sepConj_emp]; exact L.entails_refl _
  · rw [hKept, L.emp_sepConj]; exact L.entails_trans hPost (L.bupd_intro _)

/-- Pure memory-free whole-function bridge (`wpFnTerm_of_pureReaches`):
    for memory-free, call-free functions, proves `wpFnTerm` with `m₀ = m₁ = []`. -/
theorem wpFnTerm_of_pureReaches (fn : V4Fn) (plan : Mem2RegPlan)
    (hValid : checkMem2Reg fn plan = true) (hNil : plan.kept = [])
    (args rets : List Val) (P : Prop_) (post tailPost : List Val → Prop_)
    (hReach : BufReaches (promoteFn fn plan) (A.symAddr envCtx) ab (A.tlsBase cfg)
      (fun out m' => (∃ nrs, out = .ret rets nrs) ∧ m' = []) fn.entry args (initRegs plan) [])
    (hPost : A.logic.Entails P (post rets)) :
    A.logic.Entails (A.logic.sepConj P (boundedAllocas A.logic fn.allocas ab))
      (wpFnTerm A .erased envCtx cfg fn ab
        (fun rs => A.logic.bupd (A.logic.sepConj (boundedAllocas A.logic fn.allocas ab) (post rs)))
        (fun rs => A.logic.bupd (A.logic.sepConj (boundedAllocas A.logic fn.allocas ab) (tailPost rs)))
        onExit args) := by
  have h1 := wpFnTerm_of_bufReaches_noKept A envCtx cfg ab onExit hSysFrame fn plan hValid hNil
    args rets [] [] P post tailPost hReach
    (by simp only [interpBufMem, A.logic.emp_sepConj]; exact hPost)
  simpa only [interpBufMem, A.logic.emp_sepConj] using h1

end BufBridges

/-! ## 7. Symbolic `BufMem` & `BufFuncMReaches` Helpers -/

theorem bitvec64_add_sub_cancel_left (base : BitVec 64) {off : Nat} (hLt : off < 2 ^ 64) :
    ((base + BitVec.ofNat 64 off) - base).toNat = off := by
  have hSub : (base + BitVec.ofNat 64 off) - base = BitVec.ofNat 64 off := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
    have hb := base.isLt; omega
  rw [hSub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hLt]

/-- Read `w` bytes at `base + BitVec.ofNat 64 off` from an initialized `BufCell`. -/
theorem BufCell.read_init_at (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (off : Nat) (w : MemW) (hBound : bs.length ≤ 2 ^ 64) (hRange : off + w.bytes ≤ bs.length) :
    (BufCell.init base dq bs).read (base + BitVec.ofNat 64 off) w =
      some (Val.decodeLE w ((bs.drop off).take w.bytes)) := by
  have hPos : 0 < w.bytes := by cases w <;> decide
  simp only [BufCell.read, bitvec64_add_sub_cancel_left base (off := off) (by omega),
    hBound, hRange, and_self, ↓reduceIte]

/-- Read `w` bytes at offset `0` (`base` itself) from an initialized `BufCell`. -/
theorem BufCell.read_init_zero (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (w : MemW) (hBound : bs.length ≤ 2 ^ 64) (hRange : w.bytes ≤ bs.length) :
    (BufCell.init base dq bs).read base w = some (Val.decodeLE w (bs.take w.bytes)) := by
  simpa only [BitVec.add_zero, List.drop_zero] using BufCell.read_init_at base dq bs 0 w hBound (by omega)

/-- Read 1 byte (`MemW.w8`) at `base + BitVec.ofNat 64 off` directly to `Val.int .w8 bs[off]`. -/
theorem BufCell.read_init_w8 (base : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8))
    (off : Nat) (hBound : bs.length ≤ 2 ^ 64) (hLt : off < bs.length) :
    (BufCell.init base dq bs).read (base + BitVec.ofNat 64 off) .w8 = some (.int .w8 bs[off]) := by
  rw [BufCell.read_init_at base dq bs off .w8 hBound (by simp [MemW.bytes]; omega)]
  have hTake : (bs.drop off).take 1 = [bs[off]] := by rw [List.drop_eq_getElem_cons hLt]; rfl
  simp only [MemW.bytes, hTake, Val.decodeLE, List.getD_cons_zero]

/-- Write `w` bytes at `base + BitVec.ofNat 64 off` into a `.full` initialized `BufCell`. -/
theorem BufCell.write_init_at (base : BitVec 64) (bs : List (BitVec 8))
    (off : Nat) (w : MemW) (v : Val)
    (hBound : bs.length ≤ 2 ^ 64) (hRange : off + w.bytes ≤ bs.length) :
    (BufCell.init base .full bs).write (base + BitVec.ofNat 64 off) w v =
      some [.init base .full (updateBytes bs off (Val.encodeLE w v))] := by
  have hPos : 0 < w.bytes := by cases w <;> decide
  simp only [BufCell.write, bitvec64_add_sub_cancel_left base (off := off) (by omega),
    hBound, hRange, and_self, ↓reduceIte]

/-- Write `w` bytes at `base` into a `.full` initialized `BufCell`. -/
theorem BufCell.write_init_zero (base : BitVec 64) (bs : List (BitVec 8))
    (w : MemW) (v : Val) (hBound : bs.length ≤ 2 ^ 64) (hRange : w.bytes ≤ bs.length) :
    (BufCell.init base .full bs).write base w v =
      some [.init base .full (updateBytes bs 0 (Val.encodeLE w v))] := by
  simpa only [BitVec.add_zero] using BufCell.write_init_at base bs 0 w v hBound (by omega)

private theorem updateBytes_singleton_eq_set (bs : List (BitVec 8)) (off : Nat) (b : BitVec 8)
    (hLt : off < bs.length) :
    updateBytes bs off [b] = bs.set off b := by
  induction bs generalizing off with
  | nil => simp at hLt
  | cons x rest ih =>
      cases off with
      | zero => rfl
      | succ k =>
          simp only [updateBytes, List.length_singleton, List.take_succ_cons, List.drop_succ_cons,
            List.cons_append, List.set_cons_succ]
          exact congrArg (x :: ·) (ih k (by simp at hLt; omega))

/-- Write 1 byte (`MemW.w8`) at `base + BitVec.ofNat 64 off` into a `.full` initialized `BufCell`,
    updating the byte list directly via `List.set`. -/
theorem BufCell.write_init_w8 (base : BitVec 64) (bs : List (BitVec 8))
    (off : Nat) (b : BitVec 8) (hBound : bs.length ≤ 2 ^ 64) (hLt : off < bs.length) :
    (BufCell.init base .full bs).write (base + BitVec.ofNat 64 off) .w8 (.int .w8 b) =
      some [.init base .full (bs.set off b)] := by
  rw [BufCell.write_init_at base bs off .w8 (.int .w8 b) hBound (by simp [MemW.bytes]; omega)]
  simp only [Val.encodeLE, Val.asInt, ↓reduceDIte, updateBytes_singleton_eq_set bs off b hLt]

/-- Write 1 byte (`MemW.w8`) at `base` (offset `0`) into a `.full` initialized `BufCell`. -/
theorem BufCell.write_init_w8_zero (base : BitVec 64) (bs : List (BitVec 8))
    (b : BitVec 8) (hBound : bs.length ≤ 2 ^ 64) (hLt : 0 < bs.length) :
    (BufCell.init base .full bs).write base .w8 (.int .w8 b) =
      some [.init base .full (bs.set 0 b)] := by
  simpa only [BitVec.add_zero] using BufCell.write_init_w8 base bs 0 b hBound hLt

/-- Write `w` bytes at offset `0` (`base`) into an exact-size `.uninit base w.bytes` cell. -/
theorem BufCell.write_uninit_zero_eq (base : BitVec 64) (w : MemW) (v : Val) :
    (BufCell.uninit base w.bytes).write base w v =
      some [.init base .full (Val.encodeLE w v)] := by
  have hBound : w.bytes ≤ 2 ^ 64 := by cases w <;> decide
  simp [BufCell.write, BitVec.sub_self, hBound]

/-- Write `w` bytes at offset `0` (`base`) into a strictly larger `.uninit base len` cell,
    splitting off the trailing `.uninit (base + w.bytes) (len - w.bytes)` suffix. -/
theorem BufCell.write_uninit_zero_gt (base : BitVec 64) (len : Nat) (w : MemW) (v : Val)
    (hBound : len ≤ 2 ^ 64) (hGt : w.bytes < len) :
    (BufCell.uninit base len).write base w v =
      some [.init base .full (Val.encodeLE w v),
            .uninit (base + BitVec.ofNat 64 w.bytes) (len - w.bytes)] := by
  have hLe : w.bytes ≤ len := Nat.le_of_lt hGt
  have hRem : len - w.bytes ≠ 0 := by omega
  simp [BufCell.write, BitVec.sub_self, hBound, hLe, hRem]

/-- Write `w` bytes at offset `off > 0` filling the exact tail of `.uninit base (off + w.bytes)`. -/
theorem BufCell.write_uninit_at_tail (base : BitVec 64) (off : Nat) (w : MemW) (v : Val)
    (hPos : 0 < off) (hBound : off + w.bytes ≤ 2 ^ 64) :
    (BufCell.uninit base (off + w.bytes)).write (base + BitVec.ofNat 64 off) w v =
      some [.uninit base off, .init (base + BitVec.ofNat 64 off) .full (Val.encodeLE w v)] := by
  have hWPos : 0 < w.bytes := by cases w <;> decide
  have hOff : (base + BitVec.ofNat 64 off - base).toNat = off :=
    bitvec64_add_sub_cancel_left base (off := off) (by omega)
  have hNe : off ≠ 0 := by omega
  simp [BufCell.write, hOff, hBound, hNe]

/-- Write 8 bytes (`MemW.w64`) at offset `0` into `.uninit base 8`. -/
theorem BufCell.write_uninit_w64_zero_eq (base : BitVec 64) (x : BitVec 64) :
    (BufCell.uninit base 8).write base .w64 (.int .w64 x) =
      some [.init base .full (Val.encodeLE .w64 (.int .w64 x))] :=
  BufCell.write_uninit_zero_eq base .w64 (.int .w64 x)

/-- Write 8 bytes (`MemW.w64`) at offset `0` into `.uninit base len` (`8 < len`). -/
theorem BufCell.write_uninit_w64_zero_gt (base : BitVec 64) (len : Nat) (x : BitVec 64)
    (hBound : len ≤ 2 ^ 64) (hGt : 8 < len) :
    (BufCell.uninit base len).write base .w64 (.int .w64 x) =
      some [.init base .full (Val.encodeLE .w64 (.int .w64 x)),
            .uninit (base + 8#64) (len - 8)] :=
  BufCell.write_uninit_zero_gt base len .w64 (.int .w64 x) hBound hGt

/-- Write 4 bytes (`MemW.w32`) at offset `0` into `.uninit base 4`. -/
theorem BufCell.write_uninit_w32_zero_eq (base : BitVec 64) (x : BitVec 32) :
    (BufCell.uninit base 4).write base .w32 (.int .w32 x) =
      some [.init base .full (Val.encodeLE .w32 (.int .w32 x))] :=
  BufCell.write_uninit_zero_eq base .w32 (.int .w32 x)

/-- Write 4 bytes (`MemW.w32`) at offset `0` into `.uninit base len` (`4 < len`). -/
theorem BufCell.write_uninit_w32_zero_gt (base : BitVec 64) (len : Nat) (x : BitVec 32)
    (hBound : len ≤ 2 ^ 64) (hGt : 4 < len) :
    (BufCell.uninit base len).write base .w32 (.int .w32 x) =
      some [.init base .full (Val.encodeLE .w32 (.int .w32 x)),
            .uninit (base + 4#64) (len - 4)] :=
  BufCell.write_uninit_zero_gt base len .w32 (.int .w32 x) hBound hGt

/-- `BufMem.replaceAt` reduction on index `0` and `n + 1`. -/
@[simp] theorem BufMem.replaceAt_zero (c : BufCell) (rest cs : List BufCell) :
    BufMem.replaceAt (c :: rest) 0 cs = cs ++ rest := rfl

@[simp] theorem BufMem.replaceAt_succ (c : BufCell) (rest cs : List BufCell) (n : Nat) :
    BufMem.replaceAt (c :: rest) (n + 1) cs = c :: BufMem.replaceAt rest n cs := rfl

@[simp] theorem BufMem.replaceAt_singleton_zero (c c' : BufCell) (rest : List BufCell) :
    BufMem.replaceAt (c :: rest) 0 [c'] = c' :: rest := rfl

@[simp] theorem BufMem.replaceAt_singleton_succ (c c' : BufCell) (rest : List BufCell) (n : Nat) :
    BufMem.replaceAt (c :: rest) (n + 1) [c'] = c :: BufMem.replaceAt rest n [c'] := rfl

/-- Convenience O(1) angelic read of an exact-size `.uninit base w.bytes` cell at index `idx`. -/
theorem BufFuncMReaches.load_uninit_exact_at {α : Type} {m : BufMem} {idx : Nat}
    {base : BitVec 64} {w : MemW} {k : Val → FuncM α} {Q : α → BufMem → Prop}
    (hAt : m[idx]? = some (.uninit base w.bytes))
    (hNext : ∀ bs : List (BitVec 8), bs.length = w.bytes →
      BufFuncMReaches (BufMem.replaceAt m idx [.init base .full bs]) (k (Val.decodeLE w bs)) Q) :
    BufFuncMReaches m (.load w base k) Q := by
  have hLen : w.bytes ≤ 2 ^ 64 := by cases w <;> decide
  refine BufFuncMReaches.load_uninit_at hAt (off := 0) (BitVec.add_zero base).symm hLen (by omega) fun bs hBs => ?_
  simpa only [BufCell.uninitMaterialize, beq_self_eq_true, Nat.zero_add, ↓reduceIte,
    BitVec.add_zero, List.nil_append, List.append_nil] using hNext bs hBs

end ProofLib.Core.V5
