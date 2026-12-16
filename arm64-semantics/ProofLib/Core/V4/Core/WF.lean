/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.Core.IR
import ProofLib.Core.V4.Core.Eval

/-!
# ProofLib V4 Static Well-Formedness Reflection & Typing Soundness (`ProofLib.Core.V4.Core.WF`)

- **Layer / Role**: ISA-agnostic verification core (`prooflib-core`, `Role::Proof`, zero target-ISA
  imports).
- **Purpose**: Bridges the decidable static checkers in `ProofLib.Core.V4.Core.IR`
  (`CorePureOp.wf`, `CorePureOp.wfIn`, `checkVarTy`, `checkArgTys`, `checkVarsInScope`,
  `checkOpWf`, `checkJumpTarget`, `checkTermWf`, `checkBlockWf`, `V4Fn.wf`) to propositional
  invariants (`EnvTyped`, `checkOpsWf`, result-type alignment with `opResultTys`, and dynamic
  typing preservation for `evalCorePureOp`).
-/

set_option autoImplicit false

public section

namespace ProofLib.V4

/-! ## 1. Runtime SSA Environment Typing (`EnvTyped`) -/

/-- Runtime SSA environment `env` matches static type environment `tenv` slot-for-slot. -/
@[expose, reducible] def EnvTyped (tenv : List Ty) (env : List Val) : Prop :=
  env.map Val.ty = tenv

theorem EnvTyped.length_eq {tenv : List Ty} {env : List Val} (h : EnvTyped tenv env) :
    env.length = tenv.length := by
  simpa using congrArg List.length h

theorem EnvTyped.nil : EnvTyped [] [] := rfl

theorem EnvTyped.cons {tenv : List Ty} {env : List Val} {ty : Ty} {v : Val}
    (hv : v.ty = ty) (h : EnvTyped tenv env) :
    EnvTyped (ty :: tenv) (v :: env) := by
  simp [EnvTyped, hv, h]

theorem EnvTyped.append {t1 t2 : List Ty} {e1 e2 : List Val}
    (h1 : EnvTyped t1 e1) (h2 : EnvTyped t2 e2) :
    EnvTyped (t1 ++ t2) (e1 ++ e2) := by
  simp [EnvTyped, h1, h2]

theorem EnvTyped.reverse {tenv : List Ty} {env : List Val} (h : EnvTyped tenv env) :
    EnvTyped tenv.reverse env.reverse := by
  simp [EnvTyped, List.map_reverse, h]

theorem EnvTyped.getElem?_ty {tenv : List Ty} {env : List Val}
    (h : EnvTyped tenv env) (v : VarId) :
    (env[v]?).map Val.ty = tenv[v]? := by
  rw [← h, List.getElem?_map]

theorem EnvTyped.envGet_ty {tenv : List Ty} {env : List Val} {v : VarId} {ty : Ty}
    (h : EnvTyped tenv env) (hTy : tenv[v]? = some ty) :
    (envGet env v).ty = ty := by
  have hMap := h.getElem?_ty v
  rw [hTy] at hMap
  cases hVal : env[v]? with
  | none => simp [hVal] at hMap
  | some x =>
      simp only [hVal, Option.map_some, Option.some.injEq] at hMap
      simp [envGet, List.getD, hVal, hMap]

/-! ## 2. Reflection Theorems for Variable & Pure-Op Checkers -/

theorem checkVarTy_eq_true_iff (tenv : List Ty) (v : VarId) (ty : Ty) :
    checkVarTy tenv v ty = true ↔ tenv[v]? = some ty := by
  simp [checkVarTy, tyEnvGet?]

theorem checkVarsInScope_eq_true_iff (tenv : List Ty) (vs : List VarId) :
    checkVarsInScope tenv vs = true ↔ ∀ v ∈ vs, v < tenv.length := by
  simp [checkVarsInScope]

private theorem zip_all_iff {α β : Type} (xs : List α) (ys : List β) (p : α → β → Bool)
    (hLen : xs.length = ys.length) :
    (xs.zip ys).all (fun (x, y) => p x y) = true ↔
      ∀ (i : Nat) (hx : i < xs.length) (hy : i < ys.length), p xs[i] ys[i] = true := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => simp
      | cons _ _ => cases hLen
  | cons x xs ih =>
      cases ys with
      | nil => cases hLen
      | cons y ys =>
          simp only [List.length_cons, Nat.succ.injEq] at hLen
          simp only [List.zip_cons_cons, List.all_cons, Bool.and_eq_true, ih ys hLen]
          constructor
          · rintro ⟨hHead, hTail⟩ i hx hy
            cases i with
            | zero => exact hHead
            | succ k => exact hTail k (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)
          · intro hAll
            refine ⟨hAll 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _), fun k hkx hky =>
              hAll (k + 1) (Nat.succ_lt_succ hkx) (Nat.succ_lt_succ hky)⟩

theorem checkArgTys_eq_true_iff (tenv : List Ty) (vs : List VarId) (expected : List Ty) :
    checkArgTys tenv vs expected = true ↔
      ∃ hLen : vs.length = expected.length,
        ∀ (i : Nat) (hi : i < vs.length),
          tenv[vs[i]]? = some (expected[i]'(hLen ▸ hi)) := by
  unfold checkArgTys
  rw [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨hLen, hAll⟩
    refine ⟨hLen, fun i hi => ?_⟩
    have h := (zip_all_iff vs expected (fun v ty => tyEnvGet? tenv v == some ty) hLen).mp hAll
      i hi (hLen ▸ hi)
    simpa [tyEnvGet?] using h
  · rintro ⟨hLen, hAll⟩
    refine ⟨hLen, (zip_all_iff vs expected (fun v ty => tyEnvGet? tenv v == some ty) hLen).mpr ?_⟩
    intro i hx hy
    have h := hAll i hx
    simpa [tyEnvGet?] using h

/-- Well-typed argument indices resolve in a typed runtime environment to values with the exact
    expected static types. -/
theorem envGetList_ty_of_checkArgTys {tenv : List Ty} {env : List Val}
    {vs : List VarId} {expected : List Ty}
    (hEnv : EnvTyped tenv env) (hArgs : checkArgTys tenv vs expected = true) :
    (envGetList env vs).map Val.ty = expected := by
  obtain ⟨hLen, hAll⟩ := (checkArgTys_eq_true_iff tenv vs expected).mp hArgs
  apply List.ext_getElem
  · simp [envGetList, hLen]
  · intro i h1 h2
    simp only [envGetList, List.getElem_map]
    exact hEnv.envGet_ty (hAll i (by simpa [envGetList] using h1))

theorem envGet_ty_of_checkVarTy {tenv : List Ty} {env : List Val} {v : VarId} {ty : Ty}
    (hEnv : EnvTyped tenv env) (hVar : checkVarTy tenv v ty = true) :
    (envGet env v).ty = ty :=
  hEnv.envGet_ty ((checkVarTy_eq_true_iff tenv v ty).mp hVar)

/-! ## 3. `CorePureOp` WF Reflection & Dynamic Type Preservation -/

theorem CorePureOp.wf_insertBits_iff (w : W) (lo width : Nat) :
    (CorePureOp.insertBits w lo width).wf = true ↔ lo + width ≤ w.bits := by
  simp [CorePureOp.wf]

theorem CorePureOp.wf_insertLane128_iff (lo width : Nat) :
    (CorePureOp.insertLane128 lo width).wf = true ↔ lo + width ≤ 128 := by
  simp [CorePureOp.wf]

theorem CorePureOp.wf_zext_iff (src dst : W) :
    (CorePureOp.zext src dst).wf = true ↔ src.bits ≤ dst.bits := by
  simp [CorePureOp.wf]

theorem CorePureOp.wf_sext_iff (src dst : W) :
    (CorePureOp.sext src dst).wf = true ↔ src.bits ≤ dst.bits := by
  simp [CorePureOp.wf]

theorem CorePureOp.wf_trunc_iff (src dst : W) :
    (CorePureOp.trunc src dst).wf = true ↔ dst.bits ≤ src.bits := by
  simp [CorePureOp.wf]

theorem CorePureOp.wfIn_allocaAddr_iff (numAllocas : Nat) (slot : AllocaId) (off : Int) :
    CorePureOp.wfIn numAllocas (.allocaAddr slot off) = true ↔ slot < numAllocas := by
  simp [CorePureOp.wfIn]

theorem CorePureOp.wf_of_wfIn {numAllocas : Nat} {pop : CorePureOp}
    (h : pop.wfIn numAllocas = true) : pop.wf = true := by
  cases pop with
  | allocaAddr _ _ => rfl
  | _ => exact h

/-- Evaluating a statically well-formed `Op.pure` preserves `EnvTyped`. -/
theorem evalCorePureOp_preserves_envTyped
    (symAddr : SymId → BitVec 64) (allocaAddr : AllocaId → BitVec 64) (tls : BitVec 64)
    (rawTable : RawId → Option (RawEffect × RawTiming × List Ty))
    (ccSig : CallConvId → Option (List Ty × List Ty))
    (numAllocas : Nat) {tenv tenv' : List Ty} {env : List Val}
    {pop : CorePureOp} {args : List VarId}
    (hEnv : EnvTyped tenv env)
    (hWf : checkOpWf rawTable ccSig numAllocas tenv (.pure pop args) = some tenv') :
    EnvTyped tenv' (evalCorePureOp symAddr allocaAddr tls pop (envGetList env args) :: env) := by
  simp only [checkOpWf] at hWf
  split at hWf
  · cases hWf
    exact hEnv.cons (evalCorePureOp_ty symAddr allocaAddr tls pop (envGetList env args))
  · cases hWf

/-- On well-typed arguments, `CorePureOp.select` never triggers its `Val.default` fallback. -/
theorem evalCorePureOp_select_typed
    (symAddr : SymId → BitVec 64) (allocaAddr : AllocaId → BitVec 64) (tls : BitVec 64)
    {tenv : List Ty} {env : List Val} {ty : Ty} {c a b : VarId}
    (hEnv : EnvTyped tenv env)
    (hArgs : checkArgTys tenv [c, a, b] [.bool, ty, ty] = true) :
    evalCorePureOp symAddr allocaAddr tls (.select ty) (envGetList env [c, a, b]) =
      if (envGet env c).asBool then envGet env a else envGet env b := by
  have hTys := envGetList_ty_of_checkArgTys hEnv hArgs
  simp only [envGetList, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hTys
  rcases hTys with ⟨_, ha, hb⟩
  have h0 : argAt (envGetList env [c, a, b]) 0 = envGet env c := rfl
  have h1 : argAt (envGetList env [c, a, b]) 1 = envGet env a := rfl
  have h2 : argAt (envGetList env [c, a, b]) 2 = envGet env b := rfl
  simp only [evalCorePureOp, h0, h1, h2]
  cases hc : (envGet env c).asBool
  · simp only [Bool.false_eq_true, ↓reduceIte, hb]
  · simp only [↓reduceIte, ha]

/-! ## 4. Operation, Sequence, Terminator, Block, & Function WF Reflection -/

/-- Every statically accepted operation pushes exactly the result types declared by `opResultTys`. -/
theorem checkOpWf_opResultTys
    (rawTable : RawId → Option (RawEffect × RawTiming × List Ty))
    (ccSig : CallConvId → Option (List Ty × List Ty))
    (numAllocas : Nat) {tenv tenv' : List Ty} {op : Op}
    (hWf : checkOpWf rawTable ccSig numAllocas tenv op = some tenv') :
    ∃ resTys : List Ty,
      opResultTys rawTable (fun cc => (ccSig cc).map Prod.snd) op = some resTys ∧
      tenv' = resTys.reverse ++ tenv := by
  cases op with
  | pure pop args =>
      simp only [checkOpWf] at hWf
      split at hWf
      · cases hWf; exact ⟨[pop.sig.2], rfl, rfl⟩
      · cases hWf
  | undef ty =>
      simp only [checkOpWf, Option.some.injEq] at hWf
      subst hWf; exact ⟨[ty], rfl, rfl⟩
  | assert cond =>
      simp only [checkOpWf] at hWf
      split at hWf
      · cases hWf; exact ⟨[], rfl, rfl⟩
      · cases hWf
  | load w addr =>
      simp only [checkOpWf] at hWf
      split at hWf
      · cases hWf; exact ⟨[w.toTy], rfl, rfl⟩
      · cases hWf
  | store w addr val =>
      simp only [checkOpWf] at hWf
      split at hWf
      · cases hWf; exact ⟨[], rfl, rfl⟩
      · cases hWf
  | loadAtm w ord addr =>
      simp only [checkOpWf] at hWf
      split at hWf
      · cases hWf; exact ⟨[w.toTy], rfl, rfl⟩
      · cases hWf
  | storeAtm w ord addr val =>
      simp only [checkOpWf] at hWf
      split at hWf
      · cases hWf; exact ⟨[], rfl, rfl⟩
      · cases hWf
  | rmwAtm rop w ord addr val =>
      simp only [checkOpWf] at hWf
      split at hWf
      · cases hWf; exact ⟨[w.toTy], rfl, rfl⟩
      · cases hWf
  | casAtm w os of_ addr expected desired =>
      simp only [checkOpWf] at hWf
      split at hWf
      · cases hWf; exact ⟨[w.toTy], rfl, rfl⟩
      · cases hWf
  | storeExcl w ord addr val =>
      simp only [checkOpWf] at hWf
      split at hWf
      · cases hWf; exact ⟨[.bool], rfl, rfl⟩
      · cases hWf
  | call sym cc args =>
      simp only [checkOpWf] at hWf
      cases hSig : ccSig cc with
      | none => simp [hSig] at hWf
      | some sig =>
          rcases sig with ⟨argTys, retTys⟩
          simp only [hSig] at hWf
          split at hWf
          · cases hWf; exact ⟨retTys, by simp [opResultTys, hSig], rfl⟩
          · cases hWf
  | callInd target cc args =>
      simp only [checkOpWf] at hWf
      cases hSig : ccSig cc with
      | none => simp [hSig] at hWf
      | some sig =>
          rcases sig with ⟨argTys, retTys⟩
          simp only [hSig] at hWf
          split at hWf
          · cases hWf; exact ⟨retTys, by simp [opResultTys, hSig], rfl⟩
          · cases hWf
  | syscall nr args =>
      simp only [checkOpWf] at hWf
      split at hWf
      · cases hWf; exact ⟨[.int .w64], rfl, rfl⟩
      · cases hWf
  | isaRaw id args =>
      simp only [checkOpWf] at hWf
      cases hTab : rawTable id with
      | none => simp [hTab] at hWf
      | some entry =>
          rcases entry with ⟨eff, timing, retTys⟩
          simp only [hTab] at hWf
          split at hWf
          · cases hWf; exact ⟨retTys, by simp [opResultTys, hTab], rfl⟩
          · cases hWf

/-- Sequential op-list typechecker returning the resulting type environment (used for block
    splitting and L2 slice-rewriting proofs). -/
@[expose] def checkOpsWf
    (rawTable : RawId → Option (RawEffect × RawTiming × List Ty))
    (ccSig : CallConvId → Option (List Ty × List Ty))
    (numAllocas : Nat) (tenv : List Ty) : List Op → Option (List Ty)
  | [] => some tenv
  | op :: rest =>
      match checkOpWf rawTable ccSig numAllocas tenv op with
      | some tenv' => checkOpsWf rawTable ccSig numAllocas tenv' rest
      | none => none

theorem checkOpsWf_append
    (rawTable : RawId → Option (RawEffect × RawTiming × List Ty))
    (ccSig : CallConvId → Option (List Ty × List Ty))
    (numAllocas : Nat) (tenv : List Ty) (ops1 ops2 : List Op) :
    checkOpsWf rawTable ccSig numAllocas tenv (ops1 ++ ops2) =
      (checkOpsWf rawTable ccSig numAllocas tenv ops1).bind
        (fun tenv' => checkOpsWf rawTable ccSig numAllocas tenv' ops2) := by
  induction ops1 generalizing tenv with
  | nil => rfl
  | cons op rest ih =>
      simp only [List.cons_append, checkOpsWf]
      cases checkOpWf rawTable ccSig numAllocas tenv op with
      | none => rfl
      | some tenv' => exact ih tenv'

private theorem checkBlockWf_go_iff
    (rawTable : RawId → Option (RawEffect × RawTiming × List Ty))
    (ccSig : CallConvId → Option (List Ty × List Ty))
    (numAllocas : Nat) (blocks : List V4Block) (fnRetTys : List Ty)
    (blk : V4Block) (tenv : List Ty) (ops : List Op) :
    checkBlockWf.go rawTable ccSig numAllocas blocks fnRetTys blk tenv ops = true ↔
      ∃ tenv', checkOpsWf rawTable ccSig numAllocas tenv ops = some tenv' ∧
        checkTermWf blocks ccSig fnRetTys tenv' blk.term = true := by
  induction ops generalizing tenv with
  | nil =>
      simp [checkBlockWf.go, checkOpsWf]
  | cons op rest ih =>
      simp only [checkBlockWf.go, checkOpsWf]
      cases checkOpWf rawTable ccSig numAllocas tenv op with
      | none => simp
      | some tenv' => exact ih tenv'

/-- `checkBlockWf` succeeds iff `checkOpsWf` succeeds on `blk.ops` starting from
    `blk.params.reverse` and the resulting type environment satisfies `checkTermWf`. -/
theorem checkBlockWf_eq_true_iff
    (rawTable : RawId → Option (RawEffect × RawTiming × List Ty))
    (ccSig : CallConvId → Option (List Ty × List Ty))
    (numAllocas : Nat) (blocks : List V4Block) (fnRetTys : List Ty) (blk : V4Block) :
    checkBlockWf rawTable ccSig numAllocas blocks fnRetTys blk = true ↔
      ∃ tenv', checkOpsWf rawTable ccSig numAllocas blk.params.reverse blk.ops = some tenv' ∧
        checkTermWf blocks ccSig fnRetTys tenv' blk.term = true :=
  checkBlockWf_go_iff rawTable ccSig numAllocas blocks fnRetTys blk blk.params.reverse blk.ops

theorem checkJumpTarget_eq_true_iff (blocks : List V4Block) (tenv : List Ty)
    (target : BlockId) (args : List VarId) :
    checkJumpTarget blocks tenv target args = true ↔
      ∃ blk, blocks[target]? = some blk ∧ checkArgTys tenv args blk.params = true := by
  unfold checkJumpTarget
  cases h : blocks[target]? with
  | none => simp
  | some blk => simp

/-- Structural reflection for `V4Fn.wf = true`. -/
theorem V4Fn.wf_eq_true_iff
    (rawTable : RawId → Option (RawEffect × RawTiming × List Ty))
    (ccSig : CallConvId → Option (List Ty × List Ty))
    (fn : V4Fn) :
    fn.wf rawTable ccSig = true ↔
      ∃ entryArgTys fnRetTys entryBlk,
        ccSig fn.cc = some (entryArgTys, fnRetTys) ∧
        fn.blocks[fn.entry]? = some entryBlk ∧
        entryBlk.params = entryArgTys ∧
        (∀ a ∈ fn.allocas, 0 < a.align) ∧
        (∀ blk ∈ fn.blocks, checkBlockWf rawTable ccSig fn.allocas.length fn.blocks fnRetTys blk = true) := by
  unfold V4Fn.wf
  cases hCc : ccSig fn.cc with
  | none => simp
  | some sig =>
      rcases sig with ⟨entryArgTys, fnRetTys⟩
      cases hBlk : fn.blocks[fn.entry]? with
      | none => simp
      | some entryBlk =>
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨⟨hParams, hAlloc⟩, hBlks⟩
            exact ⟨entryArgTys, fnRetTys, entryBlk, rfl, rfl, hParams, hAlloc, hBlks⟩
          · rintro ⟨eA, fR, eB, h1, h2, hParams, hAlloc, hBlks⟩
            cases h1; cases h2
            exact ⟨⟨hParams, hAlloc⟩, hBlks⟩

/-- Lookup any block inside a well-formed function and recover its `checkBlockWf` proof. -/
theorem V4Fn.wf_block_at
    {rawTable : RawId → Option (RawEffect × RawTiming × List Ty)}
    {ccSig : CallConvId → Option (List Ty × List Ty)}
    {fn : V4Fn} {entryArgTys fnRetTys : List Ty} {blkId : BlockId} {blk : V4Block}
    (hWf : fn.wf rawTable ccSig = true)
    (hCc : ccSig fn.cc = some (entryArgTys, fnRetTys))
    (hBlk : fn.blocks[blkId]? = some blk) :
    checkBlockWf rawTable ccSig fn.allocas.length fn.blocks fnRetTys blk = true := by
  obtain ⟨_, _, _, hCc', _, _, _, hBlks⟩ := (V4Fn.wf_eq_true_iff rawTable ccSig fn).mp hWf
  rw [hCc] at hCc'
  cases hCc'
  exact hBlks blk (List.mem_of_getElem? hBlk)

end ProofLib.V4
