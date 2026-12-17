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
public import ProofLib.Core.V4.L1.Prologue
public import ProofLib.Core.V4.L1.IslandCheck

/-!
# ProofLib V4 Generic L0 → L1 Lifting Moves & Block Simulation (`ProofLib.Core.V4.L1.Sim`)

- **Layer / Role**: ISA-agnostic L0 → L1 simulation engine (`prooflib-core`, `Role::Proof`,
  zero target-ISA imports).
- **Design**:
  1. **Zero-step L1 lifting moves**:
     - `sim_killLoc` / `sim_killLocs`: first-class location-kill moves.
     - `sim_readUntracked` / `sim_undefVal`: demonic untracked reads (`Op.undef ty`).
     - `sim_assert`: discharges `Op.assert cond`, exposing `(envGet env cond).asBool = true` to
       discharge architectural fault preconditions.
     - `sim_ghostPure`: zero-machine-step non-division `CorePureOp` (e.g., sub-instruction
       exploded flags, partial-register bit ops, or `allocaAddr` spill-demotion arithmetic).
     - `sim_ops_append`: sequential composition over `wpOps_append`.
     - `sim_blockEntry`: consumes `emitLeak lm (.blockEntry blkId)` at block entry.
  2. **Per-block simulation contract (`BlockSimOk`)**: abstracts successor continuations over
     `Term.targets` so every block's Cert 1 proof works simultaneously for:
     - `l0ToL1_sound_fuel`: step-indexed simulation for arbitrary (including cyclic) CFGs against
       frozen `wpFn`, and
     - `l0ToL1_sound_acyclic`: total-correctness `wpAtEff` / `execAtEff` simulation for
       forward-acyclic CFGs with zero fuel-exhausted disjunct.
-/

set_option autoImplicit false

public section

namespace ProofLib.V4.L1

open AtomSep AtomSep.IPM ProofLib.V4

/-! ## 1. Static CFG Target & Acyclicity Helpers -/

/-- All static successor `BlockId`s reachable from terminator `t`. -/
@[expose] def termTargets : Term → List BlockId
  | .br tgt _ => [tgt]
  | .condBr _ thenBlk _ elseBlk _ => [thenBlk, elseBlk]
  | .switch _ arms defTgt =>
      arms.map Prod.fst ++ match defTgt with | some (t, _) => [t] | none => []
  | .ret _ | .tailCall _ _ _ | .tailCallInd _ _ _ | .unreachable => []

/-- Decidable check that every block's terminator targets strictly greater block indices
    (sufficient condition for forward-acyclic total-correctness `L0 → L1` composition). -/
@[expose] def fnIsForwardAcyclic (fn : V4Fn) : Bool :=
  (fn.blocks.zipIdx 0).all fun (blk, idx) =>
    (termTargets blk.term).all fun tgt => decide (idx < tgt)

theorem fnIsForwardAcyclic_spec {fn : V4Fn} (h : fnIsForwardAcyclic fn = true)
    {blkId : BlockId} {blk : V4Block} (hblk : fn.blocks[blkId]? = some blk)
    {tgt : BlockId} (htgt : tgt ∈ termTargets blk.term) :
    blkId < tgt := by
  unfold fnIsForwardAcyclic at h
  have hmem : (blk, blkId) ∈ fn.blocks.zipIdx 0 := by
    have hget : (fn.blocks.zipIdx 0)[blkId]? = some (blk, blkId) := by
      simp [List.getElem?_zipIdx, hblk]
    exact List.mem_of_getElem? hget
  have hall := List.all_eq_true.mp h (blk, blkId) hmem
  exact of_decide_eq_true (List.all_eq_true.mp hall tgt htgt)

/-! ## 2. Tail-Call & Combined Function-Exit Relations -/

/-- Tail-call exit postcondition relation parameterized by `CallConv A.Loc`. -/
@[expose] def L1TailRel {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (lm : LeakModel) (cfg : A.CallCfg)
    (cc : CallConv A.Loc) (fs : FrameState A.Loc)
    (tailPost : List Val → Prop_) (pc' : BitVec 64) : Prop_ :=
  L1RetRel M lm cfg cc fs tailPost pc'

/-- Combined normal-return or tail-call function exit postcondition. -/
@[expose] def L1ExitRel {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (lm : LeakModel) (cfg : A.CallCfg)
    (cc : CallConv A.Loc) (fs : FrameState A.Loc)
    (post tailPost : List Val → Prop_) (pc' : BitVec 64) : Prop_ :=
  A.logic.sepOr
    (L1RetRel M lm cfg cc fs post pc')
    (L1TailRel M lm cfg cc fs tailPost pc')

/-- Replace only the tracked `spOffset` of `fs`, keeping `entrySp`, `ab`, `retAddr`, and
    `savedPreserved` definitionally fixed across all blocks of a function. -/
@[expose] def FrameState.withSpOffset {Loc : Type} (fs : FrameState Loc) (off : Int) :
    FrameState Loc :=
  { fs with spOffset := off }

/-- Fuel-bounded function postcondition: either normal/tail exit (`L1ExitRel`) or a valid
    block-entry checkpoint (`L1StepRel`) reached when fuel reaches `0`. -/
@[expose] def L1FuelPost {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (lm : LeakModel) (cfg : A.CallCfg)
    (cc : CallConv A.Loc) (mcfg : MachCFG Insn) (fs : FrameState A.Loc)
    (entryLocs : BlockId → LocMap A.Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap A.Loc) (blkRetState : BlockId → SavedLocState)
    (post tailPost : List Val → Prop_) (pc' : BitVec 64) : Prop_ :=
  let L := A.logic
  L.sepOr
    (L1ExitRel M lm cfg cc fs post tailPost pc')
    (L.sepExistsT fun blkId : BlockId =>
      L.sepExistsT fun mb : MachBlock Insn =>
        L.sepExistsT fun args : List Val =>
          L.sepExistsT fun tr' : List (AsmCore.Effect A.DivW) =>
            L.sepExistsT fun s' : M.State =>
              L.sepConj (L.pure (mcfg.blocks[blkId]? = some mb ∧ pc' = mb.addr))
                (L1StepRel M lm cfg cc (fs.withSpOffset (blkSpOff blkId))
                  (entryLocs blkId) (blkSaved blkId) (blkRetState blkId) args.reverse tr' s'))

/-! ## 3. First-Class Generic L1 Simulation Moves -/

/-- First-class location-kill move inside a `wpAtEff` simulation proof: drops tracking of `l`
    with zero machine steps and zero IR ops. -/
theorem sim_killLoc {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (lm : LeakModel) (ctx : Prop_) (cfg : A.CallCfg)
    (cc : CallConv A.Loc) (fs : FrameState A.Loc)
    (locMap : LocMap A.Loc) (savedMap : PreservedMap A.Loc) (retState : SavedLocState)
    (env : List Val) (tr : List (AsmCore.Effect A.DivW)) (s : M.State) (l : A.Loc)
    (K : Prop_) (Q : Prop_)
    (h : A.logic.Entails
      (A.logic.sepConj (l1Ctx M lm ctx)
        (A.logic.sepConj
          (L1StepRel M lm cfg cc fs (@LocMap.kill A.Loc M.locDecEq locMap l) savedMap retState env tr s)
          K))
      Q) :
    A.logic.Entails
      (A.logic.sepConj (l1Ctx M lm ctx)
        (A.logic.sepConj (L1StepRel M lm cfg cc fs locMap savedMap retState env tr s) K))
      Q := by
  letI : IpmLogic Prop_ := A.logic
  refine A.logic.entails_trans ?_ h
  exact IpmLogic.sepConj_mono_right _
    (IpmLogic.sepConj_mono_left K (l1StepRel_kill M lm cfg cc fs locMap savedMap retState env tr s l))

/-- Batch first-class location-kill move (`LocMap.killAll`) inside a simulation proof. -/
theorem sim_killLocs {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (lm : LeakModel) (ctx : Prop_) (cfg : A.CallCfg)
    (cc : CallConv A.Loc) (fs : FrameState A.Loc)
    (locMap : LocMap A.Loc) (savedMap : PreservedMap A.Loc) (retState : SavedLocState)
    (env : List Val) (tr : List (AsmCore.Effect A.DivW)) (s : M.State) (ls : List A.Loc)
    (K : Prop_) (Q : Prop_)
    (h : A.logic.Entails
      (A.logic.sepConj (l1Ctx M lm ctx)
        (A.logic.sepConj
          (L1StepRel M lm cfg cc fs (@LocMap.killAll A.Loc M.locDecEq locMap ls) savedMap retState env tr s)
          K))
      Q) :
    A.logic.Entails
      (A.logic.sepConj (l1Ctx M lm ctx)
        (A.logic.sepConj (L1StepRel M lm cfg cc fs locMap savedMap retState env tr s) K))
      Q := by
  letI := M.locDecEq
  induction ls generalizing locMap with
  | nil => exact h
  | cons l rest ih =>
      exact sim_killLoc M lm ctx cfg cc fs locMap savedMap retState env tr s l K Q
        (ih (LocMap.kill locMap l) h)

/-- Demonic untracked read move (`Op.undef ty`): consumes `Op.undef ty` from `wpOps`, instantiating
    it with the live architectural value `M.readLoc s l` and binding `(l, 0)` in `LocMap`. -/
theorem sim_readUntracked {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (lm : LeakModel) (ctx : Prop_)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (cc : CallConv A.Loc) (fs : FrameState A.Loc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (locMap : LocMap A.Loc) (savedMap : PreservedMap A.Loc) (retState : SavedLocState)
    (env : List Val) (tr : List (AsmCore.Effect A.DivW)) (s : M.State)
    (l : A.Loc) (ty : Ty) (hty : M.locTy l = ty := by rfl)
    (rest : List Op) (k : List Val → Prop_) (Q : Prop_)
    (h : A.logic.Entails
      (A.logic.sepConj (l1Ctx M lm ctx)
        (A.logic.sepConj
          (L1StepRel M lm cfg cc fs
            (@LocMap.set A.Loc M.locDecEq (LocMap.shift locMap 1) l 0) savedMap retState
            (M.readLoc s l :: env) tr s)
          (wpOps A lm envCtx cfg fs.ab onExit rest (M.readLoc s l :: env) k)))
      Q) :
    A.logic.Entails
      (A.logic.sepConj (l1Ctx M lm ctx)
        (A.logic.sepConj (L1StepRel M lm cfg cc fs locMap savedMap retState env tr s)
          (wpOps A lm envCtx cfg fs.ab onExit (.undef ty :: rest) env k)))
      Q := by
  letI : IpmLogic Prop_ := A.logic
  letI := M.locDecEq
  refine A.logic.entails_trans ?_ h
  apply IpmLogic.sepConj_mono_right
  apply A.logic.sepConj_mono
  · unfold L1StepRel
    apply A.logic.pure_sepConj_elim_left
    rintro ⟨hMatch, hSp, hTls⟩
    exact A.logic.pure_sepConj_intro_left ⟨LocMap.envMatches_bind_live hMatch l, hSp, hTls⟩
      (A.logic.entails_refl _)
  · exact wpOp_undef_bind M lm envCtx cfg fs.ab onExit ty env
      (fun env' => wpOps A lm envCtx cfg fs.ab onExit rest env' k) s l
      ((M.readLoc_ty s l).trans hty)

/-- Demonic `Op.undef ty` move pushing an arbitrary well-typed value `val` without modifying
    tracked locations (used for undefined flags or clobbered scratch values). -/
theorem sim_undefVal {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (lm : LeakModel) (ctx : Prop_)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (cc : CallConv A.Loc) (fs : FrameState A.Loc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (locMap : LocMap A.Loc) (savedMap : PreservedMap A.Loc) (retState : SavedLocState)
    (env : List Val) (tr : List (AsmCore.Effect A.DivW)) (s : M.State)
    (ty : Ty) (val : Val) (hty : val.ty = ty)
    (rest : List Op) (k : List Val → Prop_) (Q : Prop_)
    (h : A.logic.Entails
      (A.logic.sepConj (l1Ctx M lm ctx)
        (A.logic.sepConj
          (L1StepRel M lm cfg cc fs (LocMap.shift locMap 1) savedMap retState (val :: env) tr s)
          (wpOps A lm envCtx cfg fs.ab onExit rest (val :: env) k)))
      Q) :
    A.logic.Entails
      (A.logic.sepConj (l1Ctx M lm ctx)
        (A.logic.sepConj (L1StepRel M lm cfg cc fs locMap savedMap retState env tr s)
          (wpOps A lm envCtx cfg fs.ab onExit (.undef ty :: rest) env k)))
      Q := by
  letI : IpmLogic Prop_ := A.logic
  letI := M.locDecEq
  refine A.logic.entails_trans ?_ h
  apply IpmLogic.sepConj_mono_right
  apply A.logic.sepConj_mono
  · unfold L1StepRel
    apply A.logic.pure_sepConj_elim_left
    rintro ⟨hMatch, hSp, hTls⟩
    exact A.logic.pure_sepConj_intro_left ⟨LocMap.envMatches_shift_one hMatch, hSp, hTls⟩
      (A.logic.entails_refl _)
  · exact wpOp_undef_val lm envCtx cfg fs.ab onExit ty env
      (fun env' => wpOps A lm envCtx cfg fs.ab onExit rest env' k) val hty

/-- Discharge `Op.assert cond` inside a simulation proof, extracting `(envGet env cond).asBool = true`
    as a pure Lean hypothesis (used to discharge division-by-zero, overflow, or alignment checks). -/
theorem sim_assert {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (lm : LeakModel) (ctx : Prop_)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (cc : CallConv A.Loc) (fs : FrameState A.Loc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (locMap : LocMap A.Loc) (savedMap : PreservedMap A.Loc) (retState : SavedLocState)
    (env : List Val) (tr : List (AsmCore.Effect A.DivW)) (s : M.State)
    (cond : VarId) (rest : List Op) (k : List Val → Prop_) (Q : Prop_)
    (h : (envGet env cond).asBool = true →
      A.logic.Entails
        (A.logic.sepConj (l1Ctx M lm ctx)
          (A.logic.sepConj (L1StepRel M lm cfg cc fs locMap savedMap retState env tr s)
            (wpOps A lm envCtx cfg fs.ab onExit rest env k)))
        Q) :
    A.logic.Entails
      (A.logic.sepConj (l1Ctx M lm ctx)
        (A.logic.sepConj (L1StepRel M lm cfg cc fs locMap savedMap retState env tr s)
          (wpOps A lm envCtx cfg fs.ab onExit (.assert cond :: rest) env k)))
      Q := by
  letI : IpmLogic Prop_ := A.logic
  simp only [wpOps, wpOp]
  rw [IpmLogic.sepConj_left_comm (L1StepRel M lm cfg cc fs locMap savedMap retState env tr s) (A.logic.pure _)]
  rw [IpmLogic.sepConj_left_comm (l1Ctx M lm ctx) (A.logic.pure _)]
  exact A.logic.pure_sepConj_elim_left h

/-- Zero-machine-step ghost pure op move: evaluates any non-division `CorePureOp` (or any
    `CorePureOp` when `lm = .erased`) purely in the SSA environment `env`, shifting `locMap` by `1`
    with zero machine steps and zero leakage overhead. -/
theorem sim_ghostPure {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (lm : LeakModel) (ctx : Prop_)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (cc : CallConv A.Loc) (fs : FrameState A.Loc)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (locMap : LocMap A.Loc) (savedMap : PreservedMap A.Loc) (retState : SavedLocState)
    (env : List Val) (tr : List (AsmCore.Effect A.DivW)) (s : M.State)
    (pop : CorePureOp) (args : List VarId)
    (hNonDiv : lm = .erased ∨ pop.isDiv = false)
    (rest : List Op) (k : List Val → Prop_) (Q : Prop_)
    (h :
      let v := evalCorePureOp (A.symAddr envCtx) fs.ab (A.tlsBase cfg) pop (envGetList env args)
      A.logic.Entails
        (A.logic.sepConj (l1Ctx M lm ctx)
          (A.logic.sepConj (L1StepRel M lm cfg cc fs (LocMap.shift locMap 1) savedMap retState (v :: env) tr s)
            (wpOps A lm envCtx cfg fs.ab onExit rest (v :: env) k)))
        Q) :
    A.logic.Entails
      (A.logic.sepConj (l1Ctx M lm ctx)
        (A.logic.sepConj (L1StepRel M lm cfg cc fs locMap savedMap retState env tr s)
          (wpOps A lm envCtx cfg fs.ab onExit (.pure pop args :: rest) env k)))
      Q := by
  letI : IpmLogic Prop_ := A.logic
  letI := M.locDecEq
  dsimp only [wpOps]
  have hOpEq :
      wpOp A lm envCtx cfg fs.ab onExit (.pure pop args) env
        (fun env' => wpOps A lm envCtx cfg fs.ab onExit rest env' k) =
      wpOps A lm envCtx cfg fs.ab onExit rest
        (evalCorePureOp (A.symAddr envCtx) fs.ab (A.tlsBase cfg) pop (envGetList env args) :: env) k := by
    rcases hNonDiv with rfl | hnd
    · exact wpOp_pure_erased_eq A envCtx cfg fs.ab onExit pop args env _
    · exact wpOp_pure_nonDiv_eq A lm envCtx cfg fs.ab onExit pop args env _ hnd
  rw [hOpEq]
  refine A.logic.entails_trans ?_ h
  apply IpmLogic.sepConj_mono_right
  apply IpmLogic.sepConj_mono_left
  unfold L1StepRel
  apply A.logic.pure_sepConj_elim_left
  rintro ⟨hMatch, hSp, hTls⟩
  exact A.logic.pure_sepConj_intro_left ⟨LocMap.envMatches_shift_one hMatch, hSp, hTls⟩
    (A.logic.entails_refl _)

/-- Sequential composition of two L1 simulation segments (`ops1 ++ ops2`) over `wpOps_append`
    and `M.wpAtEff_bind`, preserving `l1Ctx` across the boundary. -/
theorem sim_ops_append {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (lm : LeakModel) (ctx : Prop_)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (cc : CallConv A.Loc)
    (fs fsMid : FrameState A.Loc) (hAbEq : fsMid.ab = fs.ab)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (pc midPc : BitVec 64)
    (locMap locMapMid : LocMap A.Loc)
    (savedMap savedMapMid : PreservedMap A.Loc)
    (retState retStateMid : SavedLocState)
    (ops1 ops2 : List Op)
    (env : List Val) (tr : List (AsmCore.Effect A.DivW)) (s : M.State)
    (k : List Val → Prop_) (Q : BitVec 64 → Prop_)
    (h1 : A.logic.Entails
      (A.logic.sepConj (l1Ctx M lm ctx)
        (A.logic.sepConj (L1StepRel M lm cfg cc fs locMap savedMap retState env tr s)
          (wpOps A lm envCtx cfg fs.ab onExit ops1 env fun env' =>
            wpOps A lm envCtx cfg fs.ab onExit ops2 env' k)))
      (M.wpAtEffAt onExit pc midPc
        (A.logic.sepExistsT fun s' : M.State =>
          A.logic.sepExistsT fun env' : List Val =>
            A.logic.sepExistsT fun tr' : List (AsmCore.Effect A.DivW) =>
              A.logic.sepConj
                (L1StepRel M lm cfg cc fsMid locMapMid savedMapMid retStateMid env' tr' s')
                (wpOps A lm envCtx cfg fs.ab onExit ops2 env' k))))
    (h2 : ∀ (s' : M.State) (env' : List Val) (tr' : List (AsmCore.Effect A.DivW)),
      A.logic.Entails
        (A.logic.sepConj (l1Ctx M lm ctx)
          (A.logic.sepConj
            (L1StepRel M lm cfg cc fsMid locMapMid savedMapMid retStateMid env' tr' s')
            (wpOps A lm envCtx cfg fsMid.ab onExit ops2 env' k)))
        (M.wpAtEff onExit midPc Q)) :
    A.logic.Entails
      (A.logic.sepConj (l1Ctx M lm ctx)
        (A.logic.sepConj (L1StepRel M lm cfg cc fs locMap savedMap retState env tr s)
          (wpOps A lm envCtx cfg fs.ab onExit (ops1 ++ ops2) env k)))
      (M.wpAtEff onExit pc Q) := by
  letI : IpmLogic Prop_ := A.logic
  rw [wpOps_append]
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
  refine A.logic.entails_trans (IpmLogic.sepConj_mono_left _ hCtxDup) ?_
  rw [A.logic.sepConj_assoc (l1Ctx M lm ctx) (l1Ctx M lm ctx)]
  refine A.logic.entails_trans (IpmLogic.sepConj_mono_right (l1Ctx M lm ctx) h1) ?_
  rw [A.logic.sepConj_comm (l1Ctx M lm ctx)]
  let midP : BitVec 64 → Prop_ := fun pc' =>
    A.logic.sepConj (A.logic.pure (pc' = midPc))
      (A.logic.sepConj
        (A.logic.sepExistsT fun s' : M.State =>
          A.logic.sepExistsT fun env' : List Val =>
            A.logic.sepExistsT fun tr' : List (AsmCore.Effect A.DivW) =>
              A.logic.sepConj
                (L1StepRel M lm cfg cc fsMid locMapMid savedMapMid retStateMid env' tr' s')
                (wpOps A lm envCtx cfg fs.ab onExit ops2 env' k))
        (l1Ctx M lm ctx))
  refine A.logic.entails_trans (M.wpAtEffAt_frame (l1Ctx M lm ctx) (A.logic.entails_refl _)) ?_
  change A.logic.Entails (M.wpAtEff onExit pc midP) (M.wpAtEff onExit pc Q)
  rw [← IpmLogic.sepConj_emp (M.wpAtEff onExit pc midP)]
  refine A.logic.entails_trans ?_ (M.wpAtEff_bind (mid := midP) (Q := Q))
  apply IpmLogic.sepConj_mono_right
  apply A.logic.sepForallT_intro
  intro pc'
  apply A.logic.sepImp_intro
  rw [A.logic.emp_sepConj]
  apply A.logic.pure_sepConj_elim_left
  intro hpc
  subst hpc
  rw [A.logic.sepExistsT_sepConj_left]
  apply A.logic.sepExistsT_elim; intro s'
  rw [A.logic.sepExistsT_sepConj_left]
  apply A.logic.sepExistsT_elim; intro env'
  rw [A.logic.sepExistsT_sepConj_left]
  apply A.logic.sepExistsT_elim; intro tr'
  rw [A.logic.sepConj_comm _ (l1Ctx M lm ctx)]
  rw [← hAbEq]
  exact h2 s' env' tr'

/-- Zero-step `Term.unreachable` discharge: `wpTerm` on `.unreachable` yields `pure False`,
    discharging any goal `Q` vacuously. -/
theorem sim_unreachable {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (lm : LeakModel) (ctx : Prop_)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (cc : CallConv A.Loc) (fs : FrameState A.Loc)
    (blkId : BlockId) (jump : BlockId → List Val → Prop_)
    (post tailPost : List Val → Prop_)
    (locMap : LocMap A.Loc) (savedMap : PreservedMap A.Loc) (retState : SavedLocState)
    (env : List Val) (tr : List (AsmCore.Effect A.DivW)) (s : M.State)
    (Q : Prop_) :
    A.logic.Entails
      (A.logic.sepConj (l1Ctx M lm ctx)
        (A.logic.sepConj (L1StepRel M lm cfg cc fs locMap savedMap retState env tr s)
          (wpTerm A lm envCtx blkId jump post tailPost .unreachable env)))
      Q := by
  letI : IpmLogic Prop_ := A.logic
  simp only [wpTerm]
  rw [A.logic.sepConj_comm (L1StepRel M lm cfg cc fs locMap savedMap retState env tr s) (A.logic.pure False)]
  rw [IpmLogic.sepConj_left_comm (l1Ctx M lm ctx) (A.logic.pure False)]
  exact A.logic.pure_sepConj_elim_left False.elim

/-- Consume `A.emitLeak lm (.blockEntry blkId)` at block entry (zero-cost in `.erased` mode,
    optional `leakInv_event` view-shift in `.traced` mode; since `translateLeak (.blockEntry _)`
    is empty under `defaultTranslateLeakEvent`, this preserves `tr`). -/
theorem sim_blockEntry {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (lm : LeakModel) (ctx : Prop_) (cfg : A.CallCfg)
    (cc : CallConv A.Loc) (fs : FrameState A.Loc)
    (locMap : LocMap A.Loc) (savedMap : PreservedMap A.Loc) (retState : SavedLocState)
    (env : List Val) (tr : List (AsmCore.Effect A.DivW)) (s : M.State) (blkId : BlockId)
    (hEmpty : M.translateLeak (.blockEntry blkId) = [])
    (K : Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (pc : BitVec 64) (Q : BitVec 64 → Prop_)
    (h : A.logic.Entails
      (A.logic.sepConj (l1Ctx M lm ctx)
        (A.logic.sepConj (L1StepRel M lm cfg cc fs locMap savedMap retState env tr s) K))
      (M.wpAtEff onExit pc Q)) :
    A.logic.Entails
      (A.logic.sepConj (l1Ctx M lm ctx)
        (A.logic.sepConj (L1StepRel M lm cfg cc fs locMap savedMap retState env tr s)
          (A.logic.sepConj (A.emitLeak lm (.blockEntry blkId)) K)))
      (M.wpAtEff onExit pc Q) := by
  letI : IpmLogic Prop_ := A.logic
  cases lm with
  | erased =>
      rw [A.emitLeak_erased, A.logic.emp_sepConj]
      exact h
  | traced =>
      refine M.wpAtEff_bupd_left ?_ h
      -- Pull `A.emitLeak .traced (.blockEntry blkId)` next to `M.leakInv tr` inside `L1StepRel`.
      unfold L1StepRel
      simp only [L0Machine.leakRes]
      rw [A.logic.sepConj_assoc (A.logic.pure _)]
      rw [IpmLogic.sepConj_left_comm (l1Ctx M .traced ctx) (A.logic.pure _)]
      apply A.logic.pure_sepConj_elim_left
      intro hInv
      have hUpd : A.logic.Entails
          (A.logic.sepConj (A.emitLeak .traced (.blockEntry blkId)) (M.leakInv tr))
          (A.logic.bupd (M.leakInv tr)) := by
        have h0 := M.leakInv_event (.blockEntry blkId) tr
        rwa [hEmpty, List.append_nil] at h0
      let presFrame : Prop_ :=
        A.logic.sepConj (PreservedMap.interp M fs savedMap s)
          (retAddrRes M cc fs retState s)
      have hStep : A.logic.Entails
          (A.logic.sepConj
            (A.logic.sepConj (M.stateOwn s)
              (A.logic.sepConj (A.logic.sepConj (M.ctTraceOwn tr) (M.leakInv tr)) presFrame))
            (A.logic.sepConj (A.emitLeak .traced (.blockEntry blkId)) K))
          (A.logic.bupd
            (A.logic.sepConj
              (A.logic.sepConj (M.stateOwn s)
                (A.logic.sepConj (A.logic.sepConj (M.ctTraceOwn tr) (M.leakInv tr)) presFrame))
              K)) := by
        -- Move `ev` next to `M.leakInv tr`.
        rw [A.logic.sepConj_assoc (M.stateOwn s)]
        rw [A.logic.sepConj_assoc (A.logic.sepConj (M.ctTraceOwn tr) (M.leakInv tr))]
        rw [A.logic.sepConj_assoc (M.ctTraceOwn tr) (M.leakInv tr)]
        rw [IpmLogic.sepConj_left_comm presFrame (A.emitLeak .traced (.blockEntry blkId))]
        rw [IpmLogic.sepConj_left_comm (M.leakInv tr) (A.emitLeak .traced (.blockEntry blkId))]
        rw [← A.logic.sepConj_assoc (A.emitLeak .traced (.blockEntry blkId)) (M.leakInv tr)]
        refine A.logic.entails_trans
          (IpmLogic.sepConj_mono_right (M.stateOwn s)
            (IpmLogic.sepConj_mono_right (M.ctTraceOwn tr)
              (IpmLogic.sepConj_mono_left (A.logic.sepConj presFrame K) hUpd))) ?_
        refine A.logic.entails_trans
          (IpmLogic.sepConj_mono_right (M.stateOwn s)
            (IpmLogic.sepConj_mono_right (M.ctTraceOwn tr)
              (A.logic.bupd_frame_r _ (A.logic.sepConj presFrame K)))) ?_
        refine A.logic.entails_trans
          (IpmLogic.sepConj_mono_right (M.stateOwn s)
            (IpmLogic.bupd_frame_l (M.ctTraceOwn tr) _)) ?_
        refine A.logic.entails_trans (IpmLogic.bupd_frame_l (M.stateOwn s) _) ?_
        apply A.logic.bupd_mono
        rw [← A.logic.sepConj_assoc (M.ctTraceOwn tr) (M.leakInv tr) (A.logic.sepConj presFrame K)]
        rw [← A.logic.sepConj_assoc (A.logic.sepConj (M.ctTraceOwn tr) (M.leakInv tr)) presFrame K]
        rw [← A.logic.sepConj_assoc (M.stateOwn s) _ K]
        exact A.logic.entails_refl _
      have hPerm : A.logic.Entails
          (A.logic.sepConj (l1Ctx M .traced ctx)
            (A.logic.sepConj
              (A.logic.sepConj (M.stateOwn s)
                (A.logic.sepConj (A.logic.sepConj (M.ctTraceOwn tr) (M.leakInv tr)) presFrame))
              (A.logic.sepConj (A.emitLeak .traced (.blockEntry blkId)) K)))
          (A.logic.bupd
            (A.logic.sepConj (l1Ctx M .traced ctx)
              (A.logic.sepConj
                (A.logic.sepConj (M.stateOwn s)
                  (A.logic.sepConj (A.logic.sepConj (M.ctTraceOwn tr) (M.leakInv tr)) presFrame))
                K))) :=
        A.logic.entails_trans (IpmLogic.sepConj_mono_right _ hStep) (IpmLogic.bupd_frame_l _ _)
      refine A.logic.entails_trans hPerm ?_
      apply A.logic.bupd_mono
      apply IpmLogic.sepConj_mono_right
      apply IpmLogic.sepConj_mono_left
      exact A.logic.pure_sepConj_intro_left hInv (A.logic.entails_refl _)

/-! ## 4. Per-Block Simulation Contract & Whole-Function Composition Theorems -/

/-- Per-block L0 → L1 simulation judgment for block `blkId` (`mb` in `mcfg`, `blk` in `fn`).
    Abstracts successor continuations over `tgt ∈ termTargets blk.term` so a single per-block
    Cert 1 proof serves both fuel-indexed cyclic composition (`l0ToL1_sound_fuel`) and
    forward-acyclic total-correctness composition (`l0ToL1_sound_acyclic`). -/
@[expose] def BlockSimOk {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (lm : LeakModel) (ctx : Prop_)
    (cc : CallConv A.Loc) (mcfg : MachCFG Insn)
    (entryLocs : BlockId → LocMap A.Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap A.Loc) (blkRetState : BlockId → SavedLocState)
    (blkId : BlockId) (mb : MachBlock Insn) (blk : V4Block) : Prop :=
  ∀ (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fs : FrameState A.Loc)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (jump : BlockId → List Val → Prop_) (cont : BitVec 64 → Prop_)
    (args : List Val) (tr : List (AsmCore.Effect A.DivW)) (s : M.State),
    (∀ (tgt : BlockId) (tgtArgs : List Val) (tgtMb : MachBlock Insn)
       (tr' : List (AsmCore.Effect A.DivW)) (s' : M.State),
      tgt ∈ termTargets blk.term →
      mcfg.blocks[tgt]? = some tgtMb →
      A.logic.Entails
        (A.logic.sepConj (l1Ctx M lm ctx)
          (A.logic.sepConj
            (L1StepRel M lm cfg cc (fs.withSpOffset (blkSpOff tgt))
              (entryLocs tgt) (blkSaved tgt) (blkRetState tgt) tgtArgs.reverse tr' s')
            (jump tgt tgtArgs)))
        (M.wpAtEff onExit tgtMb.addr cont)) →
    (∀ pc', A.logic.Entails (L1ExitRel M lm cfg cc fs post tailPost pc') (cont pc')) →
    A.logic.Entails
      (A.logic.sepConj (l1Ctx M lm ctx)
        (A.logic.sepConj
          (L1StepRel M lm cfg cc (fs.withSpOffset (blkSpOff blkId))
            (entryLocs blkId) (blkSaved blkId) (blkRetState blkId) args.reverse tr s)
          (A.logic.sepConj (A.emitLeak lm (.blockEntry blkId))
            (wpOps A lm envCtx cfg fs.ab onExit blk.ops args.reverse fun env' =>
              wpTerm A lm envCtx blkId jump post tailPost blk.term env'))))
      (M.wpAtEff onExit mb.addr cont)

/-- Blockwise simulation invariant covering all blocks `0 .. fn.blocks.length - 1` of `(mcfg, fn)`. -/
@[expose] def AllBlocksSimOk {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (lm : LeakModel) (ctx : Prop_)
    (cc : CallConv A.Loc) (mcfg : MachCFG Insn) (fn : V4Fn)
    (entryLocs : BlockId → LocMap A.Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap A.Loc) (blkRetState : BlockId → SavedLocState) : Prop :=
  mcfg.blocks.length = fn.blocks.length ∧
  ∀ (blkId : BlockId) (mb : MachBlock Insn) (blk : V4Block),
    mcfg.blocks[blkId]? = some mb →
    fn.blocks[blkId]? = some blk →
    BlockSimOk M lm ctx cc mcfg entryLocs blkSpOff blkSaved blkRetState blkId mb blk

/-- Fuel-indexed block simulation lemma: given `AllBlocksSimOk`, `wpBlockFuel fuel blkId args`
    simulates into `M.wpAtEff onExit mb.addr (L1FuelPost ...)` for any `fuel : Nat`. -/
theorem block_sim_fuel {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (lm : LeakModel) (ctx : Prop_)
    (cc : CallConv A.Loc) (mcfg : MachCFG Insn) (fn : V4Fn)
    (entryLocs : BlockId → LocMap A.Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap A.Loc) (blkRetState : BlockId → SavedLocState)
    (hAll : AllBlocksSimOk M lm ctx cc mcfg fn entryLocs blkSpOff blkSaved blkRetState)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fs : FrameState A.Loc)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop) :
    ∀ (fuel : Nat) (blkId : BlockId) (mb : MachBlock Insn)
      (args : List Val) (tr : List (AsmCore.Effect A.DivW)) (s : M.State),
      mcfg.blocks[blkId]? = some mb →
      A.logic.Entails
        (A.logic.sepConj (l1Ctx M lm ctx)
          (A.logic.sepConj
            (L1StepRel M lm cfg cc (fs.withSpOffset (blkSpOff blkId))
              (entryLocs blkId) (blkSaved blkId) (blkRetState blkId) args.reverse tr s)
            (wpBlockFuel A lm envCtx cfg fn fs.ab post tailPost onExit fuel blkId args)))
        (M.wpAtEff onExit mb.addr
          (L1FuelPost M lm cfg cc mcfg fs entryLocs blkSpOff blkSaved blkRetState post tailPost)) := by
  letI : IpmLogic Prop_ := A.logic
  intro fuel
  induction fuel with
  | zero =>
      intro blkId mb args tr s hmb
      simp only [wpBlockFuel]
      rw [IpmLogic.sepConj_emp]
      refine A.logic.entails_trans (IpmLogic.sepConj_elim_right _ _) ?_
      refine A.logic.entails_trans ?_
        (M.wpAtEff_refl (Q := L1FuelPost M lm cfg cc mcfg fs entryLocs blkSpOff blkSaved blkRetState post tailPost))
      unfold L1FuelPost
      refine A.logic.entails_trans ?_ (A.logic.sepOr_intro_right _ _)
      refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ blkId)
      refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ mb)
      refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ args)
      refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ tr)
      refine A.logic.entails_trans ?_ (A.logic.sepExistsT_intro _ s)
      exact A.logic.pure_sepConj_intro_left (And.intro hmb rfl) (A.logic.entails_refl _)
  | succ fuel ih =>
      intro blkId mb args tr s hmb
      have hLt : blkId < fn.blocks.length := by
        rw [← hAll.1]
        exact (List.getElem?_eq_some_iff.mp hmb).1
      let blk := fn.blocks[blkId]
      have hblk : fn.blocks[blkId]? = some blk := List.getElem?_eq_getElem hLt
      simp only [wpBlockFuel, hblk]
      have hBlkSim := hAll.2 blkId mb blk hmb hblk
      refine hBlkSim envCtx cfg fs post tailPost onExit
        (wpBlockFuel A lm envCtx cfg fn fs.ab post tailPost onExit fuel)
        (L1FuelPost M lm cfg cc mcfg fs entryLocs blkSpOff blkSaved blkRetState post tailPost)
        args tr s ?_ ?_
      · intro tgt tgtArgs tgtMb tr' s' _ htgtMb
        exact ih tgt tgtMb tgtArgs tr' s' htgtMb
      · intro pc'
        exact A.logic.sepOr_intro_left _ _

/-- Whole-function fuel-indexed L0 → L1 simulation theorem for arbitrary (including cyclic) CFGs
    directly from frozen `wpFn`. -/
theorem l0ToL1_sound_fuel {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (lm : LeakModel) (ctx : Prop_)
    (cc : CallConv A.Loc) (mcfg : MachCFG Insn) (fn : V4Fn)
    (entryLocs : BlockId → LocMap A.Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap A.Loc) (blkRetState : BlockId → SavedLocState)
    (hEntry : mcfg.entry = fn.entry)
    (hEntryLocs : entryLocs fn.entry = @LocMap.ofParams A.Loc M.locDecEq cc.argLocs)
    (hEntrySpOff : blkSpOff fn.entry = 0)
    (hEntrySaved : blkSaved fn.entry = @PreservedMap.allInReg A.Loc M.locDecEq M.spLoc cc)
    (hEntryRet : blkRetState fn.entry = .inReg)
    (hNodup : cc.argLocs.Nodup)
    (hAll : AllBlocksSimOk M lm ctx cc mcfg fn entryLocs blkSpOff blkSaved blkRetState)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fs : FrameState A.Loc)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (entryArgs : List Val) (tr0 : List (AsmCore.Effect A.DivW)) (s0 : M.State)
    (entryMb : MachBlock Insn) (hEntryMb : mcfg.blocks[mcfg.entry]? = some entryMb)
    (fuel : Nat) :
    A.logic.Entails
      (A.logic.sepConj (l1Ctx M lm ctx)
        (A.logic.sepConj (L1EntryRel M lm cfg cc fs entryArgs tr0 s0)
          (wpFn A lm envCtx cfg fn fs.ab post tailPost onExit entryArgs)))
      (M.wpAtEff onExit entryMb.addr
        (L1FuelPost M lm cfg cc mcfg fs entryLocs blkSpOff blkSaved blkRetState post tailPost)) := by
  letI : IpmLogic Prop_ := A.logic
  rw [hEntry] at hEntryMb
  refine A.logic.entails_trans ?_
    (block_sim_fuel M lm ctx cc mcfg fn entryLocs blkSpOff blkSaved blkRetState hAll
      envCtx cfg fs post tailPost onExit fuel fn.entry entryMb entryArgs tr0 s0 hEntryMb)
  apply IpmLogic.sepConj_mono_right
  apply A.logic.sepConj_mono
  · rw [hEntryLocs, hEntrySpOff, hEntrySaved, hEntryRet]
    unfold L1EntryRel L1StepRel
    apply A.logic.pure_sepConj_elim_left
    rintro ⟨hArgs, hPres, hSp, _, hTls, _⟩
    apply A.logic.pure_sepConj_intro_left
    · refine ⟨@LocMap.envMatches_ofParams M.State A.Loc M.locDecEq _ _ _ _ hNodup hArgs, ?_, hTls⟩
      simp [FrameState.withSpOffset, FrameState.currentSp, intToBv64, hSp]
    · apply IpmLogic.sepConj_mono_right
      apply IpmLogic.sepConj_mono_right
      refine A.logic.entails_trans
        (IpmLogic.entails_of_eq (A.logic.emp_sepConj (retAddrRes M cc fs .inReg s0)).symm) ?_
      exact IpmLogic.sepConj_mono_left _ (PreservedMap.of_preservedMatch M cc (fs.withSpOffset 0) s0 hPres)
  · exact A.logic.sepForallT_elim _ fuel

/-- Strong-induction block simulation for forward-acyclic CFGs (`fnIsForwardAcyclic fn = true`):
    proves pure `L1ExitRel` (zero fuel-exhausted disjunct) from `wpBlockFuel (fn.blocks.length - blkId)`. -/
theorem block_sim_acyclic {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (lm : LeakModel) (ctx : Prop_)
    (cc : CallConv A.Loc) (mcfg : MachCFG Insn) (fn : V4Fn)
    (entryLocs : BlockId → LocMap A.Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap A.Loc) (blkRetState : BlockId → SavedLocState)
    (hAcyc : fnIsForwardAcyclic fn = true)
    (hAll : AllBlocksSimOk M lm ctx cc mcfg fn entryLocs blkSpOff blkSaved blkRetState)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fs : FrameState A.Loc)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop) :
    ∀ (rem : Nat) (blkId : BlockId) (mb : MachBlock Insn)
      (args : List Val) (tr : List (AsmCore.Effect A.DivW)) (s : M.State),
      fn.blocks.length - blkId ≤ rem →
      mcfg.blocks[blkId]? = some mb →
      A.logic.Entails
        (A.logic.sepConj (l1Ctx M lm ctx)
          (A.logic.sepConj
            (L1StepRel M lm cfg cc (fs.withSpOffset (blkSpOff blkId))
              (entryLocs blkId) (blkSaved blkId) (blkRetState blkId) args.reverse tr s)
            (wpBlockFuel A lm envCtx cfg fn fs.ab post tailPost onExit rem blkId args)))
        (M.wpAtEff onExit mb.addr (L1ExitRel M lm cfg cc fs post tailPost)) := by
  intro rem
  induction rem with
  | zero =>
      intro blkId mb _ _ _ hRem hmb
      have hLt : blkId < fn.blocks.length := by
        rw [← hAll.1]
        exact (List.getElem?_eq_some_iff.mp hmb).1
      have hPos : 0 < fn.blocks.length - blkId := Nat.sub_pos_of_lt hLt
      exact False.elim (Nat.not_lt.mpr hRem hPos)
  | succ rem ih =>
      intro blkId mb args tr s hRem hmb
      have hLt : blkId < fn.blocks.length := by
        rw [← hAll.1]
        exact (List.getElem?_eq_some_iff.mp hmb).1
      let blk := fn.blocks[blkId]
      have hblk : fn.blocks[blkId]? = some blk := List.getElem?_eq_getElem hLt
      simp only [wpBlockFuel, hblk]
      have hBlkSim := hAll.2 blkId mb blk hmb hblk
      refine hBlkSim envCtx cfg fs post tailPost onExit
        (wpBlockFuel A lm envCtx cfg fn fs.ab post tailPost onExit rem)
        (L1ExitRel M lm cfg cc fs post tailPost)
        args tr s ?_ (fun _ => A.logic.entails_refl _)
      intro tgt tgtArgs tgtMb tr' s' htgtIn htgtMb
      have hGt : blkId < tgt := fnIsForwardAcyclic_spec hAcyc hblk htgtIn
      have hTgtRem : fn.blocks.length - tgt ≤ rem := by
        exact Nat.le_of_lt_succ (Nat.lt_of_lt_of_le (Nat.sub_lt_sub_left hLt hGt) hRem)
      exact ih tgt tgtMb tgtArgs tr' s' hTgtRem htgtMb

/-- Whole-function total-correctness L0 → L1 simulation for forward-acyclic CFGs:
    instantiates `wpFn` at `fuel := fn.blocks.length` to derive pure `M.wpAtEff onExit entryMb.addr
    (L1ExitRel ...)` with zero fuel-exhausted disjunct! -/
theorem l0ToL1_sound_acyclic {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (lm : LeakModel) (ctx : Prop_)
    (cc : CallConv A.Loc) (mcfg : MachCFG Insn) (fn : V4Fn)
    (entryLocs : BlockId → LocMap A.Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap A.Loc) (blkRetState : BlockId → SavedLocState)
    (hAcyc : fnIsForwardAcyclic fn = true)
    (hEntry : mcfg.entry = fn.entry)
    (hEntryLocs : entryLocs fn.entry = @LocMap.ofParams A.Loc M.locDecEq cc.argLocs)
    (hEntrySpOff : blkSpOff fn.entry = 0)
    (hEntrySaved : blkSaved fn.entry = @PreservedMap.allInReg A.Loc M.locDecEq M.spLoc cc)
    (hEntryRet : blkRetState fn.entry = .inReg)
    (hNodup : cc.argLocs.Nodup)
    (hAll : AllBlocksSimOk M lm ctx cc mcfg fn entryLocs blkSpOff blkSaved blkRetState)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fs : FrameState A.Loc)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (entryArgs : List Val) (tr0 : List (AsmCore.Effect A.DivW)) (s0 : M.State)
    (entryMb : MachBlock Insn) (hEntryMb : mcfg.blocks[mcfg.entry]? = some entryMb) :
    A.logic.Entails
      (A.logic.sepConj (l1Ctx M lm ctx)
        (A.logic.sepConj (L1EntryRel M lm cfg cc fs entryArgs tr0 s0)
          (wpFn A lm envCtx cfg fn fs.ab post tailPost onExit entryArgs)))
      (M.wpAtEff onExit entryMb.addr (L1ExitRel M lm cfg cc fs post tailPost)) := by
  letI : IpmLogic Prop_ := A.logic
  rw [hEntry] at hEntryMb
  have hRem : fn.blocks.length - fn.entry ≤ fn.blocks.length := Nat.sub_le _ _
  refine A.logic.entails_trans ?_
    (block_sim_acyclic M lm ctx cc mcfg fn entryLocs blkSpOff blkSaved blkRetState hAcyc hAll
      envCtx cfg fs post tailPost onExit fn.blocks.length fn.entry entryMb entryArgs tr0 s0
      hRem hEntryMb)
  apply IpmLogic.sepConj_mono_right
  apply A.logic.sepConj_mono
  · rw [hEntryLocs, hEntrySpOff, hEntrySaved, hEntryRet]
    unfold L1EntryRel L1StepRel
    apply A.logic.pure_sepConj_elim_left
    rintro ⟨hArgs, hPres, hSp, _, hTls, _⟩
    apply A.logic.pure_sepConj_intro_left
    · refine ⟨@LocMap.envMatches_ofParams M.State A.Loc M.locDecEq _ _ _ _ hNodup hArgs, ?_, hTls⟩
      simp [FrameState.withSpOffset, FrameState.currentSp, intToBv64, hSp]
    · apply IpmLogic.sepConj_mono_right
      apply IpmLogic.sepConj_mono_right
      refine A.logic.entails_trans
        (IpmLogic.entails_of_eq (A.logic.emp_sepConj (retAddrRes M cc fs .inReg s0)).symm) ?_
      exact IpmLogic.sepConj_mono_left _ (PreservedMap.of_preservedMatch M cc (fs.withSpOffset 0) s0 hPres)
  · exact A.logic.sepForallT_elim _ fn.blocks.length

/-- Total-correctness block simulation for arbitrary (including cyclic) CFGs:
    given `AllBlocksSimOk`, `wpBlockTerm blkId args` simulates directly into
    `M.wpAtEff onExit mb.addr (L1ExitRel ...)` with zero fuel-exhausted disjunct. -/
theorem block_sim_term {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (lm : LeakModel) (ctx : Prop_)
    (cc : CallConv A.Loc) (mcfg : MachCFG Insn) (fn : V4Fn)
    (entryLocs : BlockId → LocMap A.Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap A.Loc) (blkRetState : BlockId → SavedLocState)
    (hAll : AllBlocksSimOk M lm ctx cc mcfg fn entryLocs blkSpOff blkSaved blkRetState)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fs : FrameState A.Loc)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop) :
    ∀ (blkId : BlockId) (mb : MachBlock Insn)
      (args : List Val) (tr : List (AsmCore.Effect A.DivW)) (s : M.State),
      mcfg.blocks[blkId]? = some mb →
      A.logic.Entails
        (A.logic.sepConj (l1Ctx M lm ctx)
          (A.logic.sepConj
            (L1StepRel M lm cfg cc (fs.withSpOffset (blkSpOff blkId))
              (entryLocs blkId) (blkSaved blkId) (blkRetState blkId) args.reverse tr s)
            (wpBlockTerm A lm envCtx cfg fn fs.ab post tailPost onExit blkId args)))
        (M.wpAtEff onExit mb.addr (L1ExitRel M lm cfg cc fs post tailPost)) := by
  let L := A.logic
  letI : IpmLogic Prop_ := L
  let Φ : BlockId → List Val → Prop_ := fun b vs =>
    L.sepForallT fun mb : MachBlock Insn =>
      L.sepForallT fun tr : List (AsmCore.Effect A.DivW) =>
        L.sepForallT fun s : M.State =>
          L.sepImp (L.pure (mcfg.blocks[b]? = some mb))
            (L.sepImp
              (L.sepConj (l1Ctx M lm ctx)
                (L1StepRel M lm cfg cc (fs.withSpOffset (blkSpOff b))
                  (entryLocs b) (blkSaved b) (blkRetState b) vs.reverse tr s))
              (M.wpAtEff onExit mb.addr (L1ExitRel M lm cfg cc fs post tailPost)))
  have hPhiElim : ∀ (b : BlockId) (mb : MachBlock Insn)
      (vs : List Val) (tr : List (AsmCore.Effect A.DivW)) (s : M.State),
      mcfg.blocks[b]? = some mb →
      L.Entails
        (L.sepConj (l1Ctx M lm ctx)
          (L.sepConj
            (L1StepRel M lm cfg cc (fs.withSpOffset (blkSpOff b))
              (entryLocs b) (blkSaved b) (blkRetState b) vs.reverse tr s)
            (Φ b vs)))
        (M.wpAtEff onExit mb.addr (L1ExitRel M lm cfg cc fs post tailPost)) := by
    intro b mb vs tr s hmb
    rw [← L.sepConj_assoc]
    refine L.entails_trans (IpmLogic.sepConj_mono_right _ (L.sepForallT_elim _ mb)) ?_
    refine L.entails_trans (IpmLogic.sepConj_mono_right _ (L.sepForallT_elim _ tr)) ?_
    refine L.entails_trans (IpmLogic.sepConj_mono_right _ (L.sepForallT_elim _ s)) ?_
    have hPure : L.Entails
        (L.sepImp (L.pure (mcfg.blocks[b]? = some mb))
          (L.sepImp
            (L.sepConj (l1Ctx M lm ctx)
              (L1StepRel M lm cfg cc (fs.withSpOffset (blkSpOff b))
                (entryLocs b) (blkSaved b) (blkRetState b) vs.reverse tr s))
            (M.wpAtEff onExit mb.addr (L1ExitRel M lm cfg cc fs post tailPost))))
        (L.sepImp
          (L.sepConj (l1Ctx M lm ctx)
            (L1StepRel M lm cfg cc (fs.withSpOffset (blkSpOff b))
              (entryLocs b) (blkSaved b) (blkRetState b) vs.reverse tr s))
          (M.wpAtEff onExit mb.addr (L1ExitRel M lm cfg cc fs post tailPost))) :=
      L.entails_trans (L.pure_sepConj_intro_left hmb (L.entails_refl _)) (IpmLogic.sepImp_mp_symm _ _)
    exact L.entails_trans (IpmLogic.sepConj_mono_right _ hPure) (IpmLogic.sepImp_mp_symm _ _)
  have hInd : ∀ b vs,
      L.Entails (wpBlockTerm A lm envCtx cfg fn fs.ab post tailPost onExit b vs) (Φ b vs) := by
    intro b vs
    refine wpBlockTerm_ind A lm envCtx cfg fn fs.ab post tailPost onExit Φ ?_ b vs
    intro blkId args
    refine L.sepForallT_intro fun mb => L.sepForallT_intro fun tr => L.sepForallT_intro fun s => ?_
    refine L.sepImp_intro (L.sepImp_intro ?_)
    rw [L.sepConj_comm (wpBlockStep A lm envCtx cfg fn fs.ab post tailPost onExit Φ blkId args)]
    rw [L.sepConj_assoc]
    refine L.pure_sepConj_elim_left fun hmb => ?_
    rw [L.sepConj_comm, L.sepConj_assoc]
    have hLt : blkId < fn.blocks.length := by
      rw [← hAll.1]
      exact (List.getElem?_eq_some_iff.mp hmb).1
    let blk := fn.blocks[blkId]
    have hblk : fn.blocks[blkId]? = some blk := List.getElem?_eq_getElem hLt
    simp only [wpBlockStep, hblk]
    have hBlkSim := hAll.2 blkId mb blk hmb hblk
    refine hBlkSim envCtx cfg fs post tailPost onExit Φ
      (L1ExitRel M lm cfg cc fs post tailPost)
      args tr s ?_ (fun _ => L.entails_refl _)
    intro tgt tgtArgs tgtMb tr' s' _ htgtMb
    exact hPhiElim tgt tgtMb tgtArgs tr' s' htgtMb
  intro blkId mb args tr s hmb
  refine L.entails_trans
    (IpmLogic.sepConj_mono_right _ (IpmLogic.sepConj_mono_right _ (hInd blkId args))) ?_
  exact hPhiElim blkId mb args tr s hmb

/-- Whole-function total-correctness L0 → L1 simulation for arbitrary (including cyclic) CFGs
    directly from `wpFnTerm`, yielding `L1ExitRel` with zero fuel-exhausted disjunct. -/
theorem l0ToL1_sound_term {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (lm : LeakModel) (ctx : Prop_)
    (cc : CallConv A.Loc) (mcfg : MachCFG Insn) (fn : V4Fn)
    (entryLocs : BlockId → LocMap A.Loc) (blkSpOff : BlockId → Int)
    (blkSaved : BlockId → PreservedMap A.Loc) (blkRetState : BlockId → SavedLocState)
    (hEntry : mcfg.entry = fn.entry)
    (hEntryLocs : entryLocs fn.entry = @LocMap.ofParams A.Loc M.locDecEq cc.argLocs)
    (hEntrySpOff : blkSpOff fn.entry = 0)
    (hEntrySaved : blkSaved fn.entry = @PreservedMap.allInReg A.Loc M.locDecEq M.spLoc cc)
    (hEntryRet : blkRetState fn.entry = .inReg)
    (hNodup : cc.argLocs.Nodup)
    (hAll : AllBlocksSimOk M lm ctx cc mcfg fn entryLocs blkSpOff blkSaved blkRetState)
    (envCtx : A.EnvCtx) (cfg : A.CallCfg) (fs : FrameState A.Loc)
    (post tailPost : List Val → Prop_)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (entryArgs : List Val) (tr0 : List (AsmCore.Effect A.DivW)) (s0 : M.State)
    (entryMb : MachBlock Insn) (hEntryMb : mcfg.blocks[mcfg.entry]? = some entryMb) :
    A.logic.Entails
      (A.logic.sepConj (l1Ctx M lm ctx)
        (A.logic.sepConj (L1EntryRel M lm cfg cc fs entryArgs tr0 s0)
          (wpFnTerm A lm envCtx cfg fn fs.ab post tailPost onExit entryArgs)))
      (M.wpAtEff onExit entryMb.addr (L1ExitRel M lm cfg cc fs post tailPost)) := by
  letI : IpmLogic Prop_ := A.logic
  rw [hEntry] at hEntryMb
  refine A.logic.entails_trans ?_
    (block_sim_term M lm ctx cc mcfg fn entryLocs blkSpOff blkSaved blkRetState hAll
      envCtx cfg fs post tailPost onExit fn.entry entryMb entryArgs tr0 s0 hEntryMb)
  apply IpmLogic.sepConj_mono_right
  apply A.logic.sepConj_mono
  · rw [hEntryLocs, hEntrySpOff, hEntrySaved, hEntryRet]
    unfold L1EntryRel L1StepRel
    apply A.logic.pure_sepConj_elim_left
    rintro ⟨hArgs, hPres, hSp, _, hTls, _⟩
    apply A.logic.pure_sepConj_intro_left
    · refine ⟨@LocMap.envMatches_ofParams M.State A.Loc M.locDecEq _ _ _ _ hNodup hArgs, ?_, hTls⟩
      simp [FrameState.withSpOffset, FrameState.currentSp, intToBv64, hSp]
    · apply IpmLogic.sepConj_mono_right
      apply IpmLogic.sepConj_mono_right
      refine A.logic.entails_trans
        (IpmLogic.entails_of_eq (A.logic.emp_sepConj (retAddrRes M cc fs .inReg s0)).symm) ?_
      exact IpmLogic.sepConj_mono_left _ (PreservedMap.of_preservedMatch M cc (fs.withSpOffset 0) s0 hPres)
  · exact A.logic.entails_refl _

end ProofLib.V4.L1
