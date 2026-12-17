/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.L2.Base

/-!
# ProofLib V4 `L2` Leakage-Safe Dead-Code Elimination (`ProofLib.Core.V4.L2.DCE`)

- **Layer / Role**: ISA-agnostic `L2` raising pass (`prooflib-core`, `Role::Proof`,
  zero target-ISA imports).
- **Design**:
  1. **Untrusted backward liveness planner (`computeDcePlan`)**: walks each basic block from its
     terminator back to entry, marking side-effect-free, leakage-free ops (`opIsDceEligible`) as
     droppable when none of their pushed SSA slots are live and no later variable-return barrier
     (`.call`, `.callInd`, or unregistered `.isaRaw`) requires an all-`true` prefix mask.
  2. **Verified forward checker/transformer (`applyDcePlan`)**: replays the boolean keep/drop plan
     forward over `blk.ops` with a De Bruijn prefix mask (`mask : List Bool`), remapping every kept
     op and the terminator via `opRemapVarsM`/`termRemapVarsM` and rejecting any invalid plan with
     `none` (so `dceBlock` falls back to `blk`).
  3. **Leakage-safe soundness (`dcePass_refines`)**: proved solely against `applyDcePlan` (never
     depending on `computeDcePlan`) in both `LeakModel.erased` and `LeakModel.traced` modes,
     preserving all division ops and non-`ditSafe` `isaRaw` islands when `lm = .traced`.
-/

set_option autoImplicit false

public section

namespace ProofLib.V4.L2

open AtomSep AtomSep.IPM ProofLib.V4

/-! ## 1. Operation Push Counts & DCE Eligibility -/

/-- Exact number of SSA values pushed onto the environment by `op`, or `none` when the return
    count depends on the runtime call specification (`.call`, `.callInd`) or an unregistered
    `.isaRaw` entry. -/
@[expose] def opPushCount
    (rawTable : RawId → Option (RawEffect × RawTiming × List Ty)) : Op → Option Nat
  | .pure _ _ | .undef _ | .load _ _ | .loadAtm _ _ _ | .rmwAtm _ _ _ _ _
  | .casAtm _ _ _ _ _ _ | .storeExcl _ _ _ _ | .syscall _ _ => some 1
  | .assert _ | .store _ _ _ | .storeAtm _ _ _ _ => some 0
  | .isaRaw id _ => (rawTable id).map fun (_, _, retTys) => retTys.length
  | .call _ _ _ | .callInd _ _ _ => none

/-- Whether `op` is side-effect-free and emits zero constant-time leakage under `lm`, so it may be
    dropped whenever its pushed results are unused. -/
@[expose] def opIsDceEligible (lm : LeakModel)
    (rawTable : RawId → Option (RawEffect × RawTiming × List Ty)) : Op → Bool
  | .pure pop _ =>
      match lm with
      | .erased => true
      | .traced => !pop.isDiv
  | .undef _ => true
  | .isaRaw id _ =>
      match rawTable id with
      | some (_, timing, _) =>
          match lm with
          | .erased => true
          | .traced => timing == .ditSafe
      | none => false
  | _ => false

/-! ## 2. Verified Forward Plan Checker & Backward Liveness Planner -/

/-- Forward verified checker/transformer applying a keep/drop `plan` to `ops` under environment
    prefix mask `mask`, returning the rewritten ops and resulting mask. -/
@[expose] def applyDceOps (lm : LeakModel)
    (rawTable : RawId → Option (RawEffect × RawTiming × List Ty))
    (mask : List Bool) : List Bool → List Op → Option (List Op × List Bool)
  | [], [] => some ([], mask)
  | true :: ps, op :: rest => do
      let op' ← opRemapVarsM (remapVar mask) op
      match opPushCount rawTable op with
      | some k =>
          let (rest', maskEnd) ← applyDceOps lm rawTable (List.replicate k true ++ mask) ps rest
          pure (op' :: rest', maskEnd)
      | none =>
          if mask.all id then
            let (rest', maskEnd) ← applyDceOps lm rawTable [] ps rest
            pure (op' :: rest', maskEnd)
          else
            none
  | false :: ps, op :: rest =>
      if opIsDceEligible lm rawTable op then
        match opPushCount rawTable op with
        | some k => applyDceOps lm rawTable (List.replicate k false ++ mask) ps rest
        | none => none
      else
        none
  | _, _ => none

/-- Verified forward checker and block transformer for a boolean keep/drop DCE `plan`. -/
@[expose] def applyDcePlan (lm : LeakModel)
    (rawTable : RawId → Option (RawEffect × RawTiming × List Ty))
    (plan : List Bool) (blk : V4Block) : Option V4Block := do
  let (ops', maskEnd) ← applyDceOps lm rawTable [] plan blk.ops
  let term' ← termRemapVarsM (remapVar maskEnd) blk.term
  pure { blk with ops := ops', term := term' }

/-- Backward liveness pass over `ops`, returning `(plan, liveBefore, hasBarrier)`. -/
@[expose] def computeDcePlanGo (lm : LeakModel)
    (rawTable : RawId → Option (RawEffect × RawTiming × List Ty))
    (termLive : List VarId) : List Op → List Bool × List VarId × Bool
  | [] => ([], termLive, false)
  | op :: rest =>
      let (planRest, liveAfter, hasBarrier) := computeDcePlanGo lm rawTable termLive rest
      match opPushCount rawTable op with
      | none => (true :: planRest, [], true)
      | some k =>
          let drop := !hasBarrier && opIsDceEligible lm rawTable op && !(liveAfter.any (· < k))
          let shifted := liveAfter.filterMap fun v =>
            if v < k then none else some (v - k)
          let liveBefore := if drop then shifted else opUsedVars op ++ shifted
          ((!drop) :: planRest, liveBefore, hasBarrier)

/-- Compute a backward-liveness keep/drop plan (`true` = keep, `false` = drop) for `blk`. -/
@[expose] def computeDcePlan (lm : LeakModel)
    (rawTable : RawId → Option (RawEffect × RawTiming × List Ty))
    (blk : V4Block) : List Bool :=
  (computeDcePlanGo lm rawTable (termUsedVars blk.term) blk.ops).1

/-- Run leakage-safe DCE on one `V4Block`, falling back to `blk` if validation fails. -/
@[expose] def dceBlock (lm : LeakModel)
    (rawTable : RawId → Option (RawEffect × RawTiming × List Ty)) (blk : V4Block) : V4Block :=
  (applyDcePlan lm rawTable (computeDcePlan lm rawTable blk) blk).getD blk

/-- Leakage-safe dead-code elimination pass over every block of `fn`. -/
@[expose] def dcePass (lm : LeakModel) (rawEntries : List RawTableEntry) (fn : V4Fn) : V4Fn :=
  { fn with blocks := fn.blocks.map (dceBlock lm (rawTableLookup rawEntries)) }

/-! ## 3. Separation-Logic & Remapping Helpers -/

private theorem sepForallT_mono {Prop_ α : Type} (L : AtomSep.IPM.IpmLogic Prop_)
    {Φ Ψ : α → Prop_} (h : ∀ x, L.Entails (Φ x) (Ψ x)) :
    L.Entails (L.sepForallT Φ) (L.sepForallT Ψ) :=
  L.sepForallT_intro fun x => L.entails_trans (L.sepForallT_elim Φ x) (h x)

private theorem sepImp_pure_mono {Prop_ : Type} (L : AtomSep.IPM.IpmLogic Prop_)
    {φ : Prop} {Q1 Q2 : Prop_} (h : φ → L.Entails Q1 Q2) :
    L.Entails (L.sepImp (L.pure φ) Q1) (L.sepImp (L.pure φ) Q2) := by
  letI : IpmLogic Prop_ := L
  refine L.sepImp_intro ?_
  rw [L.sepConj_comm]
  refine L.pure_sepConj_elim_left fun hφ => ?_
  exact L.entails_trans
    (L.pure_sepConj_intro_left hφ (L.entails_refl _))
    (L.entails_trans (IpmLogic.sepImp_mp_symm (L.pure φ) Q1) (h hφ))

private theorem entails_sepImp_pure {Prop_ : Type} (L : AtomSep.IPM.IpmLogic Prop_)
    {P Q : Prop_} {φ : Prop} (h : φ → L.Entails P Q) :
    L.Entails P (L.sepImp (L.pure φ) Q) := by
  refine L.sepImp_intro ?_
  rw [L.sepConj_comm]
  exact L.pure_sepConj_elim_left h

private theorem remapVar_all_true {mask : List Bool} (hAll : mask.all id = true) (v : VarId) :
    remapVar mask v = some v := by
  induction mask generalizing v with
  | nil => rfl
  | cons b ms ih =>
      simp only [List.all_cons, id_eq, Bool.and_eq_true] at hAll
      rcases hAll with ⟨rfl, hms⟩
      cases v with
      | zero => rfl
      | succ k => simp [remapVar, ih hms k]

private theorem list_mapM_some {α : Type} (xs : List α) : xs.mapM some = some xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp [List.mapM_cons, ih]

private theorem opRemapVarsM_some (op : Op) : opRemapVarsM some op = some op := by
  cases op <;> simp [opRemapVarsM, list_mapM_some]

private theorem mapM_arms_getElem? {f : VarId → Option VarId}
    {arms arms' : List (BlockId × List VarId)}
    (hmap : arms.mapM (fun (tgt, args) => (args.mapM f).map (tgt, ·)) = some arms')
    (idx : Nat) :
    match arms[idx]?, arms'[idx]? with
    | none, none => True
    | some (tgt, args), some (tgt', args') => tgt' = tgt ∧ args.mapM f = some args'
    | _, _ => False := by
  induction arms generalizing arms' idx with
  | nil =>
      simp only [List.mapM_nil, Option.pure_def, Option.some.injEq] at hmap
      subst hmap
      simp
  | cons p rest ih =>
      rcases p with ⟨tgt, args⟩
      simp only [List.mapM_cons, bind, Option.bind_eq_some_iff, Option.map_eq_some_iff,
        Option.pure_def, Option.some.injEq] at hmap
      rcases hmap with ⟨_, ⟨args', hargs, rfl⟩, rest', hrest, rfl⟩
      cases idx with
      | zero => exact ⟨rfl, hargs⟩
      | succ i => exact ih hrest i

private theorem wpTerm_remapVarsM {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (blkId : BlockId)
    (jump : BlockId → List Val → Prop_) (post tailPost : List Val → Prop_)
    {mask : List Bool} {t t' : Term}
    (ht : termRemapVarsM (remapVar mask) t = some t')
    (env : List Val) :
    wpTerm A lm envCtx blkId jump post tailPost t' (filterEnv mask env) =
      wpTerm A lm envCtx blkId jump post tailPost t env := by
  have hGet : ∀ {v v'}, remapVar mask v = some v' →
      envGet (filterEnv mask env) v' = envGet env v :=
    fun h => envGet_filterEnv_of_remapVar h
  have hList : ∀ {vs vs'}, vs.mapM (remapVar mask) = some vs' →
      envGetList (filterEnv mask env) vs' = envGetList env vs :=
    fun h => envGetList_of_mapM h fun _ _ hv => envGet_filterEnv_of_remapVar hv
  cases t with
  | br tgt args =>
      simp only [termRemapVarsM, Option.map_eq_some_iff] at ht
      rcases ht with ⟨args', hargs, rfl⟩
      simp only [wpTerm, hList hargs]
  | condBr cond tBlk tArgs eBlk eArgs =>
      simp only [termRemapVarsM, bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at ht
      rcases ht with ⟨c', hc, ta', hta, ea', hea, rfl⟩
      simp only [wpTerm, hGet hc, hList hta, hList hea]
  | switch scrut arms defTgt =>
      cases defTgt with
      | none =>
          simp only [termRemapVarsM, bind, Option.bind_eq_some_iff, Option.pure_def,
            Option.some.injEq] at ht
          rcases ht with ⟨s', hs, arms', harms, _, rfl, rfl⟩
          simp only [wpTerm, hGet hs]
          have hIdx := mapM_arms_getElem? harms (envGet env scrut).asNat
          cases hA : arms[(envGet env scrut).asNat]? <;>
            cases hA' : arms'[(envGet env scrut).asNat]? <;>
            simp only [hA, hA'] at hIdx
          · rfl
          · rcases hIdx with ⟨htgt, hargs⟩
            simp only [htgt, hList hargs]
      | some p =>
          rcases p with ⟨defBlk, defArgs⟩
          simp only [termRemapVarsM, bind, Option.bind_eq_some_iff, Option.map_eq_some_iff,
            Option.pure_def, Option.some.injEq] at ht
          rcases ht with ⟨s', hs, arms', harms, _, ⟨defArgs', hdef, rfl⟩, rfl⟩
          simp only [wpTerm, hGet hs]
          have hIdx := mapM_arms_getElem? harms (envGet env scrut).asNat
          cases hA : arms[(envGet env scrut).asNat]? <;>
            cases hA' : arms'[(envGet env scrut).asNat]? <;>
            simp only [hA, hA'] at hIdx
          · simp only [hList hdef]
          · rcases hIdx with ⟨htgt, hargs⟩
            simp only [htgt, hList hargs]
  | ret vals =>
      simp only [termRemapVarsM, Option.map_eq_some_iff] at ht
      rcases ht with ⟨vals', hvals, rfl⟩
      simp only [wpTerm, hList hvals]
  | tailCall sym cc args =>
      simp only [termRemapVarsM, Option.map_eq_some_iff] at ht
      rcases ht with ⟨args', hargs, rfl⟩
      simp only [wpTerm, hList hargs]
  | tailCallInd tgt cc args =>
      simp only [termRemapVarsM, bind, Option.bind_eq_some_iff, Option.pure_def,
        Option.some.injEq] at ht
      rcases ht with ⟨t', ht', args', hargs, rfl⟩
      simp only [wpTerm, hGet ht', hList hargs]
  | unreachable =>
      simp only [termRemapVarsM, Option.some.injEq] at ht
      subst ht
      rfl

/-! ## 4. Per-Operation Soundness (Kept Fixed-Push, Barrier, and Dropped Ops) -/

private theorem wpOp_keep_fixed {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (rawTable : RawId → Option (RawEffect × RawTiming × List Ty))
    (hRaw : RawTableConsistent A rawTable)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    {mask : List Bool} {op op' : Op} {k : Nat}
    (hRemap : opRemapVarsM (remapVar mask) op = some op')
    (hPush : opPushCount rawTable op = some k)
    (env : List Val) {k1 k2 : List Val → Prop_}
    (hk : ∀ env', A.logic.Entails (k1 (filterEnv (List.replicate k true ++ mask) env')) (k2 env')) :
    A.logic.Entails
      (wpOp A lm envCtx cfg ab onExit op' (filterEnv mask env) k1)
      (wpOp A lm envCtx cfg ab onExit op env k2) := by
  letI : IpmLogic Prop_ := A.logic
  have hGet : ∀ {v v'}, remapVar mask v = some v' →
      envGet (filterEnv mask env) v' = envGet env v :=
    fun h => envGet_filterEnv_of_remapVar h
  have hList : ∀ {vs vs'}, vs.mapM (remapVar mask) = some vs' →
      envGetList (filterEnv mask env) vs' = envGetList env vs :=
    fun h => envGetList_of_mapM h fun _ _ hv => envGet_filterEnv_of_remapVar hv
  -- Every fixed-push op except `.isaRaw` (whose push count depends on `outs.length = retTys.length`)
  -- satisfies `wpOp op' (filterEnv mask env) k1 = wpOp op env (fun e => k1 (filterEnv ... e))`,
  -- reducing directly to `wpOp_mono`.
  cases op with
  | isaRaw id args =>
      simp only [opPushCount, Option.map_eq_some_iff] at hPush
      rcases hPush with ⟨⟨eff, timing, retTys⟩, hTab, rfl⟩
      simp only [opRemapVarsM, Option.map_eq_some_iff] at hRemap
      rcases hRemap with ⟨args', hargs, rfl⟩
      have hArch := hRaw id (eff, timing, retTys) hTab
      simp only [wpOp, hList hargs, hArch]
      refine IpmLogic.sepConj_mono_right _ (sepForallT_mono A.logic fun outs => ?_)
      refine sepImp_pure_mono A.logic fun hRel => ?_
      have hF := filterEnv_replicate_true_append retTys.length mask outs.reverse env
        (by simp [hRel.2])
      simpa [hF] using hk (outs.reverse ++ env)
  | call _ _ _ | callInd _ _ _ =>
      simp [opPushCount] at hPush
  | _ =>
      suffices hEq :
          wpOp A lm envCtx cfg ab onExit op' (filterEnv mask env) k1 =
            wpOp A lm envCtx cfg ab onExit _ env
              (fun env' => k1 (filterEnv (List.replicate k true ++ mask) env')) by
        rw [hEq]
        exact wpOp_mono A lm envCtx cfg ab (fun _ _ h => h) _ env hk
      simp only [opPushCount, Option.some.injEq] at hPush
      subst hPush
      first
      | (simp only [opRemapVarsM, Option.some.injEq] at hRemap
         subst hRemap; rfl)
      | (simp only [opRemapVarsM, Option.map_eq_some_iff] at hRemap
         rcases hRemap with ⟨a', ha, rfl⟩
         first
         | (simp only [wpOp, hList ha]; rfl)
         | (simp only [wpOp, hGet ha]; rfl))
      | (simp only [opRemapVarsM, bind, Option.bind_eq_some_iff, Option.pure_def,
           Option.some.injEq] at hRemap
         first
         | (rcases hRemap with ⟨a', ha, b', hb, c', hc, rfl⟩
            simp only [wpOp, hGet ha, hGet hb, hGet hc]; rfl)
         | (rcases hRemap with ⟨a', ha, b', hb, rfl⟩
            first
            | (simp only [wpOp, hGet ha, hGet hb]; rfl)
            | (simp only [wpOp, hGet ha, hList hb]; rfl)))

private theorem wpOp_keep_barrier {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    {mask : List Bool} {op op' : Op}
    (hRemap : opRemapVarsM (remapVar mask) op = some op')
    (hAll : mask.all id = true)
    (env : List Val) {k1 k2 : List Val → Prop_}
    (hk : ∀ env', A.logic.Entails (k1 env') (k2 env')) :
    A.logic.Entails
      (wpOp A lm envCtx cfg ab onExit op' (filterEnv mask env) k1)
      (wpOp A lm envCtx cfg ab onExit op env k2) := by
  have hMap : remapVar mask = some := funext (remapVar_all_true hAll)
  rw [hMap, opRemapVarsM_some, Option.some.injEq] at hRemap
  subst hRemap
  rw [filterEnv_all_true hAll env]
  exact wpOp_mono A lm envCtx cfg ab (fun _ _ h => h) op env hk

private theorem wpOp_drop {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (rawTable : RawId → Option (RawEffect × RawTiming × List Ty))
    (hRaw : RawTableConsistent A rawTable)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (mask : List Bool) {op : Op} {k : Nat}
    (hElig : opIsDceEligible lm rawTable op = true)
    (hPush : opPushCount rawTable op = some k)
    (env : List Val) {P : Prop_} {k2 : List Val → Prop_}
    (hk : ∀ env', filterEnv (List.replicate k false ++ mask) env' = filterEnv mask env →
      A.logic.Entails P (k2 env')) :
    A.logic.Entails P (wpOp A lm envCtx cfg ab onExit op env k2) := by
  cases op with
  | pure pop args =>
      simp only [opPushCount, Option.some.injEq] at hPush
      subst hPush
      cases lm with
      | erased =>
          rw [wpOp_pure_erased_eq]
          exact hk _ rfl
      | traced =>
          simp only [opIsDceEligible, Bool.not_eq_true'] at hElig
          rw [wpOp_pure_nonDiv_eq A .traced envCtx cfg ab onExit pop args env k2 hElig]
          exact hk _ rfl
  | undef ty =>
      simp only [opPushCount, Option.some.injEq] at hPush
      subst hPush
      simp only [wpOp]
      exact A.logic.sepForallT_intro fun v =>
        entails_sepImp_pure A.logic fun _ => hk (v :: env) rfl
  | isaRaw id args =>
      simp only [opPushCount, Option.map_eq_some_iff] at hPush
      rcases hPush with ⟨⟨eff, timing, retTys⟩, hTab, rfl⟩
      have hArch := hRaw id (eff, timing, retTys) hTab
      simp only [opIsDceEligible, hTab] at hElig
      simp only [wpOp, hArch]
      cases lm with
      | erased =>
          cases timing <;> simp only [A.emitLeak_erased, A.logic.emp_sepConj]
          all_goals
            refine A.logic.sepForallT_intro fun outs => entails_sepImp_pure A.logic fun hRel => ?_
            exact hk (outs.reverse ++ env)
              (filterEnv_replicate_false_append retTys.length mask outs.reverse env (by simp [hRel.2]))
      | traced =>
          cases timing with
          | ditSafe =>
              rw [A.logic.emp_sepConj]
              refine A.logic.sepForallT_intro fun outs => entails_sepImp_pure A.logic fun hRel => ?_
              exact hk (outs.reverse ++ env)
                (filterEnv_replicate_false_append retTys.length mask outs.reverse env (by simp [hRel.2]))
          | leakInputs => simp [BEq.beq] at hElig
          | varTime => simp [BEq.beq] at hElig
  | _ =>
      simp [opIsDceEligible] at hElig

/-! ## 5. Sequence, Block, & Function Soundness -/

private theorem applyDceOps_sound {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (rawTable : RawId → Option (RawEffect × RawTiming × List Ty))
    (hRaw : RawTableConsistent A rawTable)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (plan : List Bool) (ops ops' : List Op) (mask maskEnd : List Bool)
    (hApply : applyDceOps lm rawTable mask plan ops = some (ops', maskEnd))
    (env : List Val) {k1 k2 : List Val → Prop_}
    (hk : ∀ env', A.logic.Entails (k1 (filterEnv maskEnd env')) (k2 env')) :
    A.logic.Entails
      (wpOps A lm envCtx cfg ab onExit ops' (filterEnv mask env) k1)
      (wpOps A lm envCtx cfg ab onExit ops env k2) := by
  induction plan generalizing ops ops' mask env with
  | nil =>
      cases ops with
      | nil =>
          simp only [applyDceOps, Option.some.injEq, Prod.mk.injEq] at hApply
          rcases hApply with ⟨rfl, rfl⟩
          exact hk env
      | cons _ _ =>
          simp [applyDceOps] at hApply
  | cons keep ps ih =>
      cases ops with
      | nil =>
          cases keep <;> simp [applyDceOps] at hApply
      | cons op rest =>
          cases keep with
          | false =>
              simp only [applyDceOps] at hApply
              split at hApply
              · rename_i hElig
                cases hPush : opPushCount rawTable op with
                | none => simp [hPush] at hApply
                | some k =>
                    simp only [hPush] at hApply
                    simp only [wpOps]
                    refine wpOp_drop A lm rawTable hRaw envCtx cfg ab onExit mask hElig hPush env ?_
                    intro env' hEq
                    rw [← hEq]
                    exact ih rest ops' (List.replicate k false ++ mask) hApply env'
              · simp at hApply
          | true =>
              simp only [applyDceOps, bind, Option.bind_eq_some_iff] at hApply
              rcases hApply with ⟨op', hRemap, hCont⟩
              cases hPush : opPushCount rawTable op with
              | some k =>
                  simp only [hPush, Option.bind_eq_some_iff, Option.pure_def,
                    Option.some.injEq] at hCont
                  rcases hCont with ⟨⟨rest', maskEnd'⟩, hRest, hEq⟩
                  rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
                  simp only [wpOps]
                  exact wpOp_keep_fixed A lm rawTable hRaw envCtx cfg ab onExit hRemap hPush env
                    fun env' => ih rest rest' (List.replicate k true ++ mask) hRest env'
              | none =>
                  simp only [hPush] at hCont
                  split at hCont
                  · rename_i hAll
                    simp only [Option.bind_eq_some_iff, Option.pure_def,
                      Option.some.injEq] at hCont
                    rcases hCont with ⟨⟨rest', maskEnd'⟩, hRest, hEq⟩
                    rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
                    simp only [wpOps]
                    exact wpOp_keep_barrier A lm envCtx cfg ab onExit hRemap hAll env
                      fun env' => ih rest rest' [] hRest env'
                  · simp at hCont

/-- Soundness of `applyDcePlan` on any single `V4Block`. -/
theorem applyDcePlan_sound {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (rawTable : RawId → Option (RawEffect × RawTiming × List Ty))
    (hRaw : RawTableConsistent A rawTable)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (blkId : BlockId) (jump : BlockId → List Val → Prop_) (post tailPost : List Val → Prop_)
    (plan : List Bool) (blk blk' : V4Block)
    (hApply : applyDcePlan lm rawTable plan blk = some blk')
    (args : List Val) :
    A.logic.Entails
      (wpOps A lm envCtx cfg ab onExit blk'.ops args.reverse fun env' =>
        wpTerm A lm envCtx blkId jump post tailPost blk'.term env')
      (wpOps A lm envCtx cfg ab onExit blk.ops args.reverse fun env' =>
        wpTerm A lm envCtx blkId jump post tailPost blk.term env') := by
  letI : IpmLogic Prop_ := A.logic
  simp only [applyDcePlan, bind, Option.bind_eq_some_iff, Option.pure_def,
    Option.some.injEq] at hApply
  rcases hApply with ⟨⟨ops', maskEnd⟩, hOps, term', hTerm, rfl⟩
  exact applyDceOps_sound A lm rawTable hRaw envCtx cfg ab onExit plan blk.ops ops' [] maskEnd
    hOps args.reverse fun env' =>
      IpmLogic.entails_of_eq (wpTerm_remapVarsM A lm envCtx blkId jump post tailPost hTerm env')

/-- Soundness of `dcePass` under any consistent pure-island table `rawEntries`, in both
    `LeakModel.erased` and `LeakModel.traced` modes. -/
theorem dcePass_refines {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx)
    (rawEntries : List RawTableEntry)
    (hRaw : RawTableConsistent A (rawTableLookup rawEntries))
    (fn : V4Fn) :
    FnRefines A lm ctx hPers (dcePass lm rawEntries fn) fn := by
  refine FnRefines.of_block_equiv A lm ctx hPers rfl ?_ ?_
  · intro blkId hNone
    simp only [dcePass, List.getElem?_map, Option.map_eq_none_iff] at hNone
    exact hNone
  · intro blkId bHi hHi
    simp only [dcePass, List.getElem?_map, Option.map_eq_some_iff] at hHi
    rcases hHi with ⟨bLo, hLo, rfl⟩
    refine ⟨bLo, hLo, ?_⟩
    intro envCtx cfg ab onExit jump post tailPost args
    dsimp only [dceBlock]
    cases hPlan : applyDcePlan lm (rawTableLookup rawEntries)
        (computeDcePlan lm (rawTableLookup rawEntries) bLo) bLo with
    | none => exact A.logic.entails_refl _
    | some blk' =>
        exact applyDcePlan_sound A lm (rawTableLookup rawEntries) hRaw envCtx cfg ab onExit
          blkId jump post tailPost _ bLo blk' hPlan args

/-- Total-correctness soundness (`FnRefinesTerm`) of `dcePass` under any consistent pure-island
    table `rawEntries`, in both `LeakModel.erased` and `LeakModel.traced` modes. -/
theorem dcePass_refines_term {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx)
    (rawEntries : List RawTableEntry)
    (hRaw : RawTableConsistent A (rawTableLookup rawEntries))
    (fn : V4Fn) :
    FnRefinesTerm A lm ctx hPers (dcePass lm rawEntries fn) fn := by
  refine FnRefinesTerm.of_block_equiv A lm ctx hPers rfl ?_ ?_
  · intro blkId hNone
    simp only [dcePass, List.getElem?_map, Option.map_eq_none_iff] at hNone
    exact hNone
  · intro blkId bHi hHi
    simp only [dcePass, List.getElem?_map, Option.map_eq_some_iff] at hHi
    rcases hHi with ⟨bLo, hLo, rfl⟩
    refine ⟨bLo, hLo, ?_⟩
    intro envCtx cfg ab onExit jump post tailPost args
    dsimp only [dceBlock]
    cases hPlan : applyDcePlan lm (rawTableLookup rawEntries)
        (computeDcePlan lm (rawTableLookup rawEntries) bLo) bLo with
    | none => exact A.logic.entails_refl _
    | some blk' =>
        exact applyDcePlan_sound A lm (rawTableLookup rawEntries) hRaw envCtx cfg ab onExit
          blkId jump post tailPost _ bLo blk' hPlan args

/-- Partial-correctness soundness (`FnRefinesPartial`) of `dcePass` under any consistent
    pure-island table `rawEntries`, in both `LeakModel.erased` and `LeakModel.traced` modes. -/
theorem dcePass_refines_partial {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (ctx : Prop_) (hPers : A.logic.Persistent ctx)
    (rawEntries : List RawTableEntry)
    (hRaw : RawTableConsistent A (rawTableLookup rawEntries))
    (fn : V4Fn) :
    FnRefinesPartial A lm ctx hPers (dcePass lm rawEntries fn) fn := by
  refine FnRefinesPartial.of_block_equiv A lm ctx hPers rfl ?_ ?_
  · intro blkId hNone
    simp only [dcePass, List.getElem?_map, Option.map_eq_none_iff] at hNone
    exact hNone
  · intro blkId bHi hHi
    simp only [dcePass, List.getElem?_map, Option.map_eq_some_iff] at hHi
    rcases hHi with ⟨bLo, hLo, rfl⟩
    refine ⟨bLo, hLo, ?_⟩
    intro envCtx cfg ab onExit jump post tailPost args
    dsimp only [dceBlock]
    cases hPlan : applyDcePlan lm (rawTableLookup rawEntries)
        (computeDcePlan lm (rawTableLookup rawEntries) bLo) bLo with
    | none => exact A.logic.entails_refl _
    | some blk' =>
        exact applyDcePlan_sound A lm (rawTableLookup rawEntries) hRaw envCtx cfg ab onExit
          blkId jump post tailPost _ bLo blk' hPlan args

/-! ## 5. Linear-Time Kernel Evaluation Lemmas -/

/-- Linear-time decomposition of `dceBlock` binding `plan := computeDcePlan`,
    `(ops', maskEnd) := applyDceOps`, and `term' := termRemapVarsM` as explicit arguments so kernel
    checking evaluates each phase once. -/
theorem dceBlock_eq {lm : LeakModel}
    {rawTable : RawId → Option (RawEffect × RawTiming × List Ty)}
    {blk : V4Block} {plan maskEnd : List Bool} {ops' : List Op} {term' : Term}
    (hPlan : computeDcePlan lm rawTable blk = plan)
    (hOps : applyDceOps lm rawTable [] plan blk.ops = some (ops', maskEnd))
    (hTerm : termRemapVarsM (remapVar maskEnd) blk.term = some term') :
    dceBlock lm rawTable blk = { blk with ops := ops', term := term' } := by
  unfold dceBlock applyDcePlan
  rw [hPlan, hOps]
  simp only [Bind.bind, Option.bind, hTerm, pure, Option.getD_some]

/-- Linear-time decomposition of `dceBlock` for any `applyDcePlan` outcome (`some` or `none`). -/
theorem dceBlock_eq_of_apply {lm : LeakModel}
    {rawTable : RawId → Option (RawEffect × RawTiming × List Ty)}
    {blk : V4Block} {plan : List Bool} {out? : Option V4Block}
    (hPlan : computeDcePlan lm rawTable blk = plan)
    (hApply : applyDcePlan lm rawTable plan blk = out?) :
    dceBlock lm rawTable blk = out?.getD blk := by
  unfold dceBlock
  rw [hPlan, hApply]

end ProofLib.V4.L2
