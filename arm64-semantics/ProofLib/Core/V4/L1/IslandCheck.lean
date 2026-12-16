/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.V4.Core.IR
public import ProofLib.Core.V4.Core.CallConv
public import ProofLib.Core.V4.WP.Refinement
public import ProofLib.Core.V4.L1.Machine
public import ProofLib.Core.V4.L1.StateRel

/-!
# ProofLib V4 Pure-Only `isaRaw` Island Checker (`ProofLib.Core.V4.L1.IslandCheck`)

- **Layer / Role**: ISA-agnostic L0 → L1 pure-island verification (`prooflib-core`, `Role::Proof`,
  zero target-ISA imports).
- **Design**:
  1. **Decidable syntactic checker (`checkIsaIslandOp`)**: verifies that a classified machine
     instruction (`IsaIslandSpec.classify`) matches an L1 `Op.isaRaw r argVars` op, checks
     `eligibleLocs`, `table r`, output arity, and enforces fail-closed `.varTime` rejection in
     `LeakModel.traced` mode (while allowing `.varTime` islands in `LeakModel.erased` mode and
     `.ditSafe`/`.leakInputs` in both modes, across both `.pureDet` and `.pureUndef`).
  2. **Machine island bridge (`IslandMachineBridge`)**: ties an `IsaIslandSpec` to an `L0Machine`,
     requiring only that classified eligible steps lift into `M.wpAtEffAt` while preserving SP and
     TLS base (guaranteed because `eligibleLocs` excludes control/system locations).
  3. **Generic soundness (`checkIsaIslandOp_sound`)**: derives the L0 → L1 step simulation directly
     from `checkIsaIslandOp = some locMap'` and `IsaIslandSpec.classify_sound`, producing zero
     dynamic leakage events for `.ditSafe` islands (`IsaIslandSpec.ditSafe_ctTrace?`) and exact
     `rawInputs` leakage for `.leakInputs` islands.
-/

set_option autoImplicit false

public section

namespace ProofLib.V4.L1

open AtomSep AtomSep.IPM ProofLib.V4

/-! ## 1. Decidable Location Resolution & Pure-Island Checker -/

/-- Resolve an ordered list of input architectural locations against `locMap` into SSA `VarId`s. -/
@[expose] def resolveLocs {Loc : Type} [DecidableEq Loc] (m : LocMap Loc) :
    List Loc → Option (List VarId)
  | [] => some []
  | l :: rest =>
      match LocMap.lookup m l, resolveLocs m rest with
      | some v, some vs => some (v :: vs)
      | _, _ => none

theorem resolveLocs_envMatches {State Loc : Type} [DecidableEq Loc]
    {readLoc : State → Loc → Val} {m : LocMap Loc} {env : List Val} {s : State}
    (hMatch : LocMap.EnvMatches readLoc m env s) :
    ∀ {locs : List Loc} {vars : List VarId},
      resolveLocs m locs = some vars →
      envGetList env vars = locs.map (readLoc s)
  | [], vars, h => by
      simp only [resolveLocs, Option.some.injEq] at h
      subst h; rfl
  | l :: rest, vars, h => by
      simp only [resolveLocs] at h
      cases hl : LocMap.lookup m l with
      | none => simp [hl] at h
      | some v =>
          cases hr : resolveLocs m rest with
          | none => simp [hl, hr] at h
          | some vs =>
              simp only [hl, hr, Option.some.injEq] at h
              subst h
              simp only [envGetList, List.map_cons, List.cons.injEq]
              exact ⟨(hMatch l v hl).symm, resolveLocs_envMatches hMatch hr⟩

/-- Decidable pure-only `isaRaw` island checker for a single machine instruction `insn` against
    L1 operation `op`. Returns `some locMap'` (the updated `LocMap` binding output locations to
    the pushed SSA variables) on success, or `none` on mismatch or fail-closed `.varTime` in
    `LeakModel.traced` mode. -/
@[expose] def checkIsaIslandOp {Insn State CallCfg Loc DivW : Type} [DecidableEq Loc]
    (spec : IsaIslandSpec Insn State CallCfg Loc DivW)
    (lm : LeakModel) (insn : Insn) (locMap : LocMap Loc) (op : Op) :
    Option (LocMap Loc) :=
  match spec.classify insn, op with
  | some (r, inLocs, outLocs), .isaRaw r' argVars =>
      if r == r' && spec.eligibleLocs inLocs && spec.eligibleLocs outLocs then
        match spec.table r, resolveLocs locMap inLocs with
        | some (_eff, timing, retTys), some expectedArgs =>
            if argVars == expectedArgs && outLocs.length == retTys.length then
              match lm, timing with
              | .traced, .varTime => none
              | _, _ => some (LocMap.pushLocs locMap outLocs)
            else none
        | _, _ => none
      else none
  | _, _ => none

/-- In `.traced` mode, `checkIsaIslandOp` always rejects `.varTime` islands (fail-closed CT). -/
theorem checkIsaIslandOp_rejects_varTime_traced {Insn State CallCfg Loc DivW : Type}
    [DecidableEq Loc] (spec : IsaIslandSpec Insn State CallCfg Loc DivW)
    {insn : Insn} {r : RawId} {inLocs outLocs : List Loc}
    {eff : RawEffect} {retTys : List Ty}
    (hCls : spec.classify insn = some (r, inLocs, outLocs))
    (hTbl : spec.table r = some (eff, .varTime, retTys))
    (locMap : LocMap Loc) (op : Op) :
    checkIsaIslandOp spec .traced insn locMap op = none := by
  unfold checkIsaIslandOp
  rw [hCls]
  cases op with
  | isaRaw r' argVars =>
      dsimp only
      by_cases hCond : (r == r' && spec.eligibleLocs inLocs && spec.eligibleLocs outLocs) = true
      · simp only [hCond, ↓reduceIte, hTbl]
        cases resolveLocs locMap inLocs <;> simp
      · simp [hCond]
  | _ => rfl

/-! ## 2. Machine Island Bridge & Generic Soundness Theorem -/

/-- Mode-switched `ctTraceOwn` token (`emp` when `.erased`, `M.ctTraceOwn tr` when `.traced`). -/
@[expose] def ctTraceMode {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (lm : LeakModel) (tr : List (AsmCore.Effect A.DivW)) : Prop_ :=
  match lm with
  | .erased => A.logic.emp
  | .traced => M.ctTraceOwn tr

/-- Mode-switched `leakInv` token (`emp` when `.erased`, `M.leakInv tr` when `.traced`). -/
@[expose] def leakInvMode {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (lm : LeakModel) (tr : List (AsmCore.Effect A.DivW)) : Prop_ :=
  match lm with
  | .erased => A.logic.emp
  | .traced => M.leakInv tr

/-- Mode-switched `Op.isaRaw` leakage resource matching `wpOp`. -/
@[expose] def rawTimingLeak {Prop_ : Type} (A : V4Arch Prop_) (lm : LeakModel)
    (r : RawId) (argVals : List Val) : RawTiming → Prop_
  | .ditSafe => A.logic.emp
  | .leakInputs => A.emitLeak lm (.rawInputs r argVals)
  | .varTime => A.emitLeak lm (.rawVarTime r)

/-- Plain bridge tying an `IsaIslandSpec` to an `L0Machine` so `checkIsaIslandOp_sound` works
    generically for any target ISA without typeclasses. -/
structure IslandMachineBridge {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn)
    (spec : IsaIslandSpec Insn M.State A.CallCfg A.Loc A.DivW) where
  /-- `A.rawTable` agrees with `spec.table`. -/
  rawTable_eq : A.rawTable = spec.table
  /-- `A.rawRel` agrees with `spec.rawRel`. -/
  rawRel_eq : A.rawRel = spec.rawRel
  /-- `spec.readLoc` agrees with `M.readLoc`. -/
  readLoc_eq : spec.readLoc = M.readLoc
  /-- `spec.writeLocs` agrees with `M.writeLocs`. -/
  writeLocs_eq : spec.writeLocs = M.writeLocs
  /-- Output locations of every classified island match the table's declared return types. -/
  classify_outTys : ∀ insn r inLocs outLocs eff timing retTys,
    spec.classify insn = some (r, inLocs, outLocs) →
    spec.table r = some (eff, timing, retTys) →
    outLocs.map M.locTy = retTys
  /-- Pure island output values satisfy the table's declared return types. -/
  rawRel_tys : ∀ cfg r ins outs eff timing retTys,
    spec.table r = some (eff, timing, retTys) →
    spec.rawRel cfg r ins outs →
    outs.map Val.ty = retTys
  /-- Writing eligible output locations never modifies the architectural stack pointer. -/
  eligible_preserves_sp : ∀ s outLocs outs,
    spec.eligibleLocs outLocs = true →
    M.readSp (M.writeLocs s (outLocs.zip outs)) = M.readSp s
  /-- Writing eligible output locations never modifies the architectural TLS base. -/
  eligible_preserves_tls : ∀ s outLocs outs,
    spec.eligibleLocs outLocs = true →
    M.readTls (M.writeLocs s (outLocs.zip outs)) = M.readTls s
  /-- Optional side condition relating the leakage mode, persistent context `ctx`, call
      configuration `cfg`, current `pc`, fallthrough `nextPc`, machine instruction `insn`,
      and architectural state `s` (e.g., `ctx` supplies `codeAt pc (encode insn)` with
      `nextPc = pc + 4`). Defaults to `True` for abstract fixtures. -/
  stepCond : LeakModel → Prop_ → A.CallCfg → BitVec 64 → BitVec 64 → Insn → M.State → Prop :=
    fun _ _ _ _ _ _ _ => True
  /-- Concrete single-instruction machine step for any classified pure island:
      executes `insn` at `pc` → `nextPc`, yielding `s'` and concrete effects `effs` witnessing
      `spec.step cfg insn s s' effs`, where:
      - for `.ditSafe`, `effs = [.pc pc]` (zero dynamic effects);
      - for `.leakInputs`, `effs = .pc pc :: M.translateLeak (.rawInputs r (inLocs.map (M.readLoc s)))`. -/
  step_wp :
    ∀ (lm : LeakModel) (ctx : Prop_) (cfg : A.CallCfg)
      (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
      (pc nextPc : BitVec 64) (insn : Insn) (r : RawId) (inLocs outLocs : List A.Loc)
      (eff : RawEffect) (timing : RawTiming) (retTys : List Ty)
      (s : M.State) (tr : List (AsmCore.Effect A.DivW)),
      spec.classify insn = some (r, inLocs, outLocs) →
      spec.table r = some (eff, timing, retTys) →
      (lm = .traced → timing ≠ .varTime) →
      (hCond : stepCond lm ctx cfg pc nextPc insn s) →
      A.logic.Entails
        (A.logic.sepConj (l1Ctx M lm ctx)
          (A.logic.sepConj (M.stateOwn s) (ctTraceMode M lm tr)))
        (M.wpAtEffAt onExit pc nextPc
          (A.logic.sepExistsT fun s' : M.State =>
            A.logic.sepExistsT fun effs : List (AsmCore.Effect A.DivW) =>
              A.logic.sepConj
                (A.logic.pure (
                  spec.step cfg insn s s' effs ∧
                  (timing = .ditSafe → effs = [.pc pc]) ∧
                  (timing = .leakInputs →
                    effs = .pc pc :: M.translateLeak (.rawInputs r (inLocs.map (M.readLoc s))))))
                (A.logic.sepConj (M.stateOwn s') (ctTraceMode M lm (tr ++ effs)))))

/-- Generic soundness of `checkIsaIslandOp` across both `LeakModel.erased` and `LeakModel.traced`,
    all three `RawTiming` classes (`.ditSafe`, `.leakInputs`, `.varTime`), and both `RawEffect`
    classes (`.pureDet`, `.pureUndef`), preserving callee-saved (`savedMap`) and return-address
    (`retState`) tracking whenever `outLocs` is disjoint from live `.inReg` entries. -/
theorem checkIsaIslandOp_sound {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn)
    (spec : IsaIslandSpec Insn M.State A.CallCfg A.Loc A.DivW)
    (B : IslandMachineBridge M spec)
    (lm : LeakModel) (ctx : Prop_) (envCtx : A.EnvCtx) (cfg : A.CallCfg)
    (cc : CallConv A.Loc) (fs : FrameState A.Loc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (pc nextPc : BitVec 64) (insn : Insn)
    (locMap locMap' : LocMap A.Loc)
    (savedMap : PreservedMap A.Loc) (retState : SavedLocState) (op : Op)
    (env : List Val) (tr : List (AsmCore.Effect A.DivW)) (s : M.State)
    (k : List Val → Prop_)
    (hChk : @checkIsaIslandOp Insn M.State A.CallCfg A.Loc A.DivW M.locDecEq
      spec lm insn locMap op = some locMap')
    (hPresDisj : ∀ r inLocs outLocs, spec.classify insn = some (r, inLocs, outLocs) →
      @PreservedMap.disjointInReg A.Loc M.locDecEq savedMap outLocs = true ∧
      @retAddrDisjoint A.Loc M.locDecEq M.lrLoc? cc retState outLocs = true)
    (hCond : B.stepCond lm ctx cfg pc nextPc insn s) :
    A.logic.Entails
      (A.logic.sepConj (l1Ctx M lm ctx)
        (A.logic.sepConj (L1StepRel M lm cfg cc fs locMap savedMap retState env tr s)
          (wpOp A lm envCtx cfg fs.ab onExit op env k)))
      (M.wpAtEffAt onExit pc nextPc
        (A.logic.sepExistsT fun s' : M.State =>
          A.logic.sepExistsT fun env' : List Val =>
            A.logic.sepExistsT fun tr' : List (AsmCore.Effect A.DivW) =>
              A.logic.sepConj (L1StepRel M lm cfg cc fs locMap' savedMap retState env' tr' s')
                (k env'))) := by
  letI : IpmLogic Prop_ := A.logic
  letI := M.locDecEq
  unfold checkIsaIslandOp at hChk
  cases hCls : spec.classify insn with
  | none => rw [hCls] at hChk; cases hChk
  | some cls =>
      rcases cls with ⟨r, inLocs, outLocs⟩
      cases op <;> try (rw [hCls] at hChk; cases hChk)
      rename_i r' argVars
      rw [hCls] at hChk
      dsimp only at hChk
      by_cases hHead : (r == r' && spec.eligibleLocs inLocs && spec.eligibleLocs outLocs) = true
      · simp only [hHead, ↓reduceIte] at hChk
        have hrr' : r = r' := by
          simp only [Bool.and_eq_true, beq_iff_eq] at hHead
          exact hHead.1.1
        have hEligOut : spec.eligibleLocs outLocs = true := by
          simp only [Bool.and_eq_true] at hHead
          exact hHead.2
        subst hrr'
        cases hTbl : spec.table r with
        | none => rw [hTbl] at hChk; cases hChk
        | some entry =>
            rcases entry with ⟨eff, timing, retTys⟩
            cases hRes : resolveLocs locMap inLocs with
            | none => rw [hTbl, hRes] at hChk; cases hChk
            | some expectedArgs =>
                rw [hTbl, hRes] at hChk
                dsimp only at hChk
                by_cases hArity : (argVars == expectedArgs && outLocs.length == retTys.length) = true
                · simp only [hArity, ↓reduceIte] at hChk
                  simp only [Bool.and_eq_true, beq_iff_eq] at hArity
                  rcases hArity with ⟨rfl, hOutLen⟩
                  have hNotVarTime : lm = .traced → timing ≠ .varTime := by
                    intro hTr hVt
                    subst hTr; subst hVt
                    simp at hChk
                  have hLocMap' : locMap' = LocMap.pushLocs locMap outLocs := by
                    cases lm <;> cases timing <;> simp at hChk <;> exact hChk.symm
                  subst hLocMap'
                  obtain ⟨hSavedDisj, hRetDisj⟩ := hPresDisj r inLocs outLocs hCls
                  -- Duplicate persistent `l1Ctx` so both `step_wp` and `leakRes_advance` can use it.
                  have hCtxPers := l1Ctx_pers M lm ctx
                  have hCtxDup : A.logic.Entails (l1Ctx M lm ctx)
                      (A.logic.sepConj (l1Ctx M lm ctx) (l1Ctx M lm ctx)) := by
                    have heq : l1Ctx M lm ctx = A.logic.pers (l1Ctx M lm ctx) :=
                      (A.logic.pers_eq_self _ hCtxPers).symm
                    have hdup : l1Ctx M lm ctx =
                        A.logic.sepConj (l1Ctx M lm ctx) (l1Ctx M lm ctx) := by
                      calc l1Ctx M lm ctx
                          = A.logic.pers (l1Ctx M lm ctx) := heq
                        _ = A.logic.sepConj (A.logic.pers (l1Ctx M lm ctx))
                              (A.logic.pers (l1Ctx M lm ctx)) := A.logic.pers_dup_box _
                        _ = A.logic.sepConj (l1Ctx M lm ctx) (l1Ctx M lm ctx) := by rw [← heq]
                    exact IpmLogic.entails_of_eq hdup
                  -- Unfold `L1StepRel` and `wpOp` on the LHS.
                  simp only [L1StepRel, wpOp, B.rawTable_eq, hTbl]
                  -- Extract pure invariants from `L1StepRel`.
                  rw [A.logic.sepConj_assoc (A.logic.pure _),
                    IpmLogic.sepConj_left_comm (l1Ctx M lm ctx) (A.logic.pure _)]
                  apply A.logic.pure_sepConj_elim_left
                  rintro ⟨hMatch, hSp, hTls⟩
                  have hArgsEq : envGetList env argVars = inLocs.map (M.readLoc s) :=
                    resolveLocs_envMatches hMatch hRes
                  -- Separate out the `leak`, framed preserved/return resources, and continuation `K`.
                  let leakP : Prop_ := rawTimingLeak A lm r (envGetList env argVars) timing
                  let contP : Prop_ :=
                    A.logic.sepForallT fun outs : List Val =>
                      A.logic.sepImp
                        (A.logic.pure (A.rawRel cfg r (envGetList env argVars) outs ∧
                          outs.length = retTys.length))
                        (k (outs.reverse ++ env))
                  let presFrame : Prop_ :=
                    A.logic.sepConj (PreservedMap.interp M fs savedMap s)
                      (retAddrRes M cc fs retState s)
                  have hSplit :
                      A.logic.Entails
                        (A.logic.sepConj (l1Ctx M lm ctx)
                          (A.logic.sepConj
                            (A.logic.sepConj (M.stateOwn s)
                              (A.logic.sepConj (M.leakRes lm tr) presFrame))
                            (A.logic.sepConj leakP contP)))
                        (A.logic.sepConj
                          (A.logic.sepConj (l1Ctx M lm ctx)
                            (A.logic.sepConj (M.stateOwn s) (ctTraceMode M lm tr)))
                          (A.logic.sepConj (M.ditCtx lm)
                            (A.logic.sepConj leakP
                              (A.logic.sepConj (leakInvMode M lm tr)
                                (A.logic.sepConj presFrame contP))))) := by
                    refine A.logic.entails_trans
                      (IpmLogic.sepConj_mono_left _ hCtxDup) ?_
                    have hDit : A.logic.Entails (l1Ctx M lm ctx) (M.ditCtx lm) :=
                      IpmLogic.sepConj_elim_right _ _
                    refine A.logic.entails_trans
                      (IpmLogic.sepConj_mono_left _
                        (IpmLogic.sepConj_mono_right _ hDit)) ?_
                    cases lm with
                    | erased =>
                        simp only [L0Machine.leakRes, ctTraceMode, leakInvMode, M.ditCtx_erased]
                        rw [A.logic.emp_sepConj presFrame,
                          IpmLogic.sepConj_emp (M.stateOwn s),
                          IpmLogic.sepConj_emp (l1Ctx M .erased ctx),
                          A.logic.emp_sepConj, A.logic.emp_sepConj]
                        rw [A.logic.sepConj_assoc (M.stateOwn s) presFrame]
                        rw [IpmLogic.sepConj_left_comm presFrame leakP]
                        rw [← A.logic.sepConj_assoc (l1Ctx M .erased ctx) (M.stateOwn s)]
                        exact A.logic.entails_refl _
                    | traced =>
                        simp only [L0Machine.leakRes, ctTraceMode, leakInvMode]
                        rw [A.logic.sepConj_assoc (l1Ctx M .traced ctx) (M.ditCtx .traced)]
                        rw [IpmLogic.sepConj_left_comm (M.ditCtx .traced) (A.logic.sepConj (M.stateOwn s) _)]
                        rw [A.logic.sepConj_assoc (M.ctTraceOwn tr) (M.leakInv tr) presFrame]
                        rw [← A.logic.sepConj_assoc (M.stateOwn s) (M.ctTraceOwn tr)]
                        rw [A.logic.sepConj_assoc (A.logic.sepConj (M.stateOwn s) (M.ctTraceOwn tr))]
                        rw [← A.logic.sepConj_assoc (l1Ctx M .traced ctx) (A.logic.sepConj (M.stateOwn s) (M.ctTraceOwn tr))]
                        apply IpmLogic.sepConj_mono_right
                        rw [IpmLogic.sepConj_left_comm (A.logic.sepConj (M.leakInv tr) presFrame) (M.ditCtx .traced)]
                        apply IpmLogic.sepConj_mono_right
                        rw [IpmLogic.sepConj_left_comm (A.logic.sepConj (M.leakInv tr) presFrame) leakP]
                        apply IpmLogic.sepConj_mono_right
                        rw [A.logic.sepConj_assoc (M.leakInv tr) presFrame contP]
                        exact A.logic.entails_refl _
                  have hStep := B.step_wp lm ctx cfg onExit pc nextPc insn r inLocs outLocs
                    eff timing retTys s tr hCls hTbl hNotVarTime hCond
                  refine M.wpAtEffAt_conseq_bupd hSplit (M.wpAtEffAt_frame _ hStep) ?_
                  -- Postcondition: eliminate `s'` and `effs`, derive `outs` via `spec.classify_sound`,
                  -- instantiate `contP`, preserve `presFrame`, and advance `leakRes` via `bupd`.
                  rw [A.logic.sepExistsT_sepConj_left]
                  apply A.logic.sepExistsT_elim; intro s'
                  rw [A.logic.sepExistsT_sepConj_left]
                  apply A.logic.sepExistsT_elim; intro effs
                  rw [A.logic.sepConj_assoc]
                  apply A.logic.pure_sepConj_elim_left
                  rintro ⟨hSpecStep, hDitEffs, hLeakEffs⟩
                  obtain ⟨outs, hRawRel, hStateEq, _⟩ :=
                    spec.classify_sound cfg insn r inLocs outLocs s s' effs hCls hSpecStep
                  have hOutsLen : outs.length = retTys.length := by
                    have hlen := spec.rawRel_len cfg r (inLocs.map (spec.readLoc s)) outs hRawRel
                    rwa [rawRetTys_eq_of_table hTbl] at hlen
                  have hStateEq' : s' = M.writeLocs s (outLocs.zip outs) := by
                    simpa [B.writeLocs_eq] using hStateEq
                  have hRawRel' : A.rawRel cfg r (envGetList env argVars) outs := by
                    rw [B.rawRel_eq, hArgsEq, ← B.readLoc_eq]
                    exact hRawRel
                  have hMatch' : @LocMap.EnvMatches M.State A.Loc M.locDecEq M.readLoc
                      (LocMap.pushLocs locMap outLocs) (outs.reverse ++ env) s' := by
                    rw [hStateEq']
                    have hOutTys : outs.map Val.ty = outLocs.map M.locTy :=
                      (B.rawRel_tys cfg r _ outs eff timing retTys hTbl hRawRel).trans
                        (B.classify_outTys insn r inLocs outLocs eff timing retTys hCls hTbl).symm
                    exact LocMap.envMatches_pushLocs_writeLocs M hMatch outLocs outs hOutTys
                  have hSp' : M.readSp s' = fs.currentSp := by
                    rw [hStateEq', B.eligible_preserves_sp s outLocs outs hEligOut, hSp]
                  have hTls' : M.readTls s' = A.tlsBase cfg := by
                    rw [hStateEq', B.eligible_preserves_tls s outLocs outs hEligOut, hTls]
                  have hPresFrameEq :
                      presFrame =
                        A.logic.sepConj (PreservedMap.interp M fs savedMap s')
                          (retAddrRes M cc fs retState s') := by
                    dsimp only [presFrame]
                    rw [hStateEq',
                      PreservedMap.interp_writeLocs_eq M fs savedMap s outLocs outs hSavedDisj,
                      retAddrRes_writeLocs_eq M cc fs retState s outLocs outs hRetDisj]
                  -- Instantiate `contP` with `outs`.
                  have hCont : A.logic.Entails contP (k (outs.reverse ++ env)) := by
                    refine A.logic.entails_trans (A.logic.sepForallT_elim _ outs) ?_
                    rw [← IpmLogic.sepConj_emp (A.logic.sepImp _ _)]
                    refine A.logic.entails_trans
                      (IpmLogic.sepConj_mono_right _
                        (A.logic.pure_intro (And.intro hRawRel' hOutsLen))) ?_
                    exact IpmLogic.sepImp_mp _ _
                  -- Advance `leakRes` from `(ditCtx, leakP, ctTraceMode, leakInvMode)` to `bupd (leakRes lm (tr ++ effs))`.
                  have hLeakUpd :
                      A.logic.Entails
                        (A.logic.sepConj (ctTraceMode M lm (tr ++ effs))
                          (A.logic.sepConj (M.ditCtx lm)
                            (A.logic.sepConj leakP (leakInvMode M lm tr))))
                        (A.logic.bupd (M.leakRes lm (tr ++ effs))) := by
                    cases lm with
                    | erased =>
                        simp only [ctTraceMode, leakInvMode, L0Machine.leakRes, M.ditCtx_erased]
                        exact A.logic.entails_trans (IpmLogic.affine_elim _) (A.logic.bupd_intro _)
                    | traced =>
                        cases timing with
                        | varTime => exact False.elim (hNotVarTime rfl rfl)
                        | ditSafe =>
                            have hEffEq := hDitEffs rfl
                            subst hEffEq
                            simp only [ctTraceMode, leakInvMode, leakP, rawTimingLeak]
                            rw [A.logic.emp_sepConj]
                            rw [IpmLogic.sepConj_left_comm (M.ctTraceOwn _) (M.ditCtx .traced)]
                            exact M.leakRes_advance_pc .traced pc tr
                        | leakInputs =>
                            have hEffEq := hLeakEffs rfl
                            subst hEffEq
                            simp only [ctTraceMode, leakInvMode, leakP, rawTimingLeak]
                            rw [hArgsEq]
                            rw [IpmLogic.sepConj_left_comm (M.ctTraceOwn _) (M.ditCtx .traced)]
                            rw [IpmLogic.sepConj_left_comm (M.ctTraceOwn _) (A.emitLeak .traced _)]
                            exact M.leakRes_advance_pc_event .traced pc
                              (.rawInputs r (inLocs.map (M.readLoc s))) tr
                  -- Combine `stateOwn s'`, `hLeakUpd`, `presFrame`, and `hCont` into the existential target.
                  have hRearrange :
                      A.logic.Entails
                        (A.logic.sepConj (A.logic.sepConj (M.stateOwn s') (ctTraceMode M lm (tr ++ effs)))
                          (A.logic.sepConj (M.ditCtx lm)
                            (A.logic.sepConj leakP
                              (A.logic.sepConj (leakInvMode M lm tr)
                                (A.logic.sepConj presFrame contP)))))
                        (A.logic.sepConj (M.stateOwn s')
                          (A.logic.sepConj
                            (A.logic.sepConj (ctTraceMode M lm (tr ++ effs))
                              (A.logic.sepConj (M.ditCtx lm)
                                (A.logic.sepConj leakP (leakInvMode M lm tr))))
                            (A.logic.sepConj presFrame contP))) := by
                    rw [A.logic.sepConj_assoc (M.stateOwn s') (ctTraceMode M lm (tr ++ effs))]
                    apply IpmLogic.sepConj_mono_right
                    rw [← A.logic.sepConj_assoc leakP (leakInvMode M lm tr) (A.logic.sepConj presFrame contP)]
                    rw [← A.logic.sepConj_assoc (M.ditCtx lm) (A.logic.sepConj leakP (leakInvMode M lm tr))
                      (A.logic.sepConj presFrame contP)]
                    rw [← A.logic.sepConj_assoc (ctTraceMode M lm (tr ++ effs)) _
                      (A.logic.sepConj presFrame contP)]
                    exact A.logic.entails_refl _
                  refine A.logic.entails_trans hRearrange ?_
                  refine A.logic.entails_trans
                    (IpmLogic.sepConj_mono_right (M.stateOwn s')
                      (A.logic.sepConj_mono hLeakUpd (IpmLogic.sepConj_mono_right presFrame hCont))) ?_
                  refine A.logic.entails_trans
                    (IpmLogic.sepConj_mono_right (M.stateOwn s')
                      (A.logic.bupd_frame_r _ _)) ?_
                  refine A.logic.entails_trans (IpmLogic.bupd_frame_l (M.stateOwn s') _) ?_
                  apply A.logic.bupd_mono
                  refine A.logic.entails_trans ?_
                    (A.logic.sepExistsT_intro _ s')
                  refine A.logic.entails_trans ?_
                    (A.logic.sepExistsT_intro _ (outs.reverse ++ env))
                  refine A.logic.entails_trans ?_
                    (A.logic.sepExistsT_intro _ (tr ++ effs))
                  rw [hPresFrameEq]
                  rw [← A.logic.sepConj_assoc (M.leakRes lm (tr ++ effs))
                    (A.logic.sepConj (PreservedMap.interp M fs savedMap s')
                      (retAddrRes M cc fs retState s'))
                    (k (outs.reverse ++ env))]
                  rw [← A.logic.sepConj_assoc (M.stateOwn s') _ (k (outs.reverse ++ env))]
                  refine IpmLogic.sepConj_mono_left (k (outs.reverse ++ env)) ?_
                  exact A.logic.pure_sepConj_intro_left ⟨hMatch', hSp', hTls'⟩
                    (A.logic.entails_refl _)
                · simp [hArity] at hChk
      · simp [hHead] at hChk

end ProofLib.V4.L1
