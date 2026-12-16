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
public import ProofLib.Core.Dfrac
public import ProofLib.IPM.Core
public import AsmCore.Linux.Effects
public import AsmCore.Process.Types

/-!
# ProofLib V4 Generic L0 Machine & Effect-Trace Bridge (`ProofLib.Core.V4.L1.Machine`)

- **Layer / Role**: ISA-agnostic L0 → L1 simulation foundation (`prooflib-core`, `Role::Proof`,
  zero target-ISA imports).
- **Design**:
  1. **`L0Machine`**: plain structure abstracting architectural execution (`execAtEff`, derived
     `wpAtEff` / `wpAtEffAt`), whole-state architectural ownership (`stateOwn`, `readLoc`,
     `writeLoc`, `readSp`, `readTls`), and constant-time effect channels (`ctTraceOwn`,
     `ditOwn .discarded true`, `leakInv`) over any `V4Arch Prop_` (`AtomSep.IPM.IpmLogic Prop_`).
  2. **Zero-overhead `LeakModel` dispatch**: `ditCtx` and `leakRes` collapse definitionally to
     `emp` in `LeakModel.erased`, paying zero framing churn in functional-only proofs, while
     `LeakModel.traced` carries persistent `ditOwn .discarded true` in `□ctx` and threads exact
     concrete `AsmCore.Effect` traces through `ctTraceOwn`.
  3. **Block-static PC skeleton + dynamic `LeakEvent` translation**: maps each `MachBlock`'s
     static instruction PCs interleaved with dynamic `LeakEvent` effects (`interleaveBlockTrace`)
     into concrete `AsmCore.Effect` lists, proving `ctTrace?` preservation whenever all dynamic
     events satisfy `LeakEvent.preservesCT`.
-/

set_option autoImplicit false

public section

namespace ProofLib.V4.L1

open AtomSep AtomSep.IPM ProofLib.V4

/-! ## 1. Pure Concrete Effect-Trace & Block-PC Skeleton Algebra -/

/-- Pure static PC skeleton emitted by a decoded machine basic block `mb`. -/
@[expose] def staticBlockPcs {Insn : Type} {DivW : Type} (mb : MachBlock Insn) :
    List (AsmCore.Effect DivW) :=
  mb.staticPcs.map AsmCore.Effect.pc

/-- Interleave a block's static PC skeleton with per-instruction dynamic effect lists.
    Each `(pc, dyn)` pair contributes `.pc pc :: dyn` in execution order. -/
@[expose] def interleaveBlockTrace {DivW : Type}
    (staticPcs : List (BitVec 64)) (stepDynEffs : List (List (AsmCore.Effect DivW))) :
    List (AsmCore.Effect DivW) :=
  (staticPcs.zip stepDynEffs).flatMap fun (pc, dyn) => AsmCore.Effect.pc pc :: dyn

/-- When every instruction in a block emits zero dynamic effects (pure `ditSafe` block),
    `interleaveBlockTrace` equals the static PC skeleton `staticPcs.map .pc`. -/
theorem interleaveBlockTrace_pure_eq_static {DivW : Type}
    (staticPcs : List (BitVec 64)) :
    interleaveBlockTrace (DivW := DivW) staticPcs (List.replicate staticPcs.length []) =
      staticPcs.map AsmCore.Effect.pc := by
  induction staticPcs with
  | nil => rfl
  | cons pc rest ih =>
      simp only [interleaveBlockTrace, List.length_cons, List.replicate_succ, List.zip_cons_cons,
        List.flatMap_cons, List.map_cons, List.singleton_append]
      exact congrArg (AsmCore.Effect.pc pc :: ·) ih

/-- Append law for `interleaveBlockTrace` when the first prefix has matching lengths. -/
theorem interleaveBlockTrace_append {DivW : Type}
    {pcs1 pcs2 : List (BitVec 64)} {d1 d2 : List (List (AsmCore.Effect DivW))}
    (hlen : pcs1.length = d1.length) :
    interleaveBlockTrace (pcs1 ++ pcs2) (d1 ++ d2) =
      interleaveBlockTrace pcs1 d1 ++ interleaveBlockTrace pcs2 d2 := by
  unfold interleaveBlockTrace
  rw [List.zip_append hlen, List.flatMap_append]

/-- Every effect `e` in `effs` is constant-time admissible (`ctEffect? e = some e`). -/
@[expose] def CtSafeEffects {DivW : Type} (effs : List (AsmCore.Effect DivW)) : Prop :=
  ∀ e ∈ effs, AsmCore.ctEffect? e = some e

theorem ctTrace?_eq_some_of_ctSafe {DivW : Type} {effs : List (AsmCore.Effect DivW)}
    (h : CtSafeEffects effs) :
    AsmCore.ctTrace? effs = some effs := by
  unfold AsmCore.ctTrace?
  induction effs with
  | nil => rfl
  | cons e rest ih =>
      have he : AsmCore.ctEffect? e = some e := h e (by simp)
      have hrest : List.mapM AsmCore.ctEffect? rest = some rest :=
        ih fun e' he' => h e' (by simp [he'])
      simp [he, hrest]

theorem ctSafe_of_ctTrace?_eq_some {DivW : Type} {effs : List (AsmCore.Effect DivW)}
    (h : AsmCore.ctTrace? effs = some effs) :
    CtSafeEffects effs := by
  unfold AsmCore.ctTrace? at h
  induction effs with
  | nil =>
      intro e he
      cases he
  | cons e rest ih =>
      intro e' he'
      cases heq : AsmCore.ctEffect? e with
      | none =>
          simp [heq] at h
      | some e0 =>
          cases hrest : List.mapM AsmCore.ctEffect? rest with
          | none =>
              simp [heq, hrest] at h
          | some rs =>
              simp only [List.mapM_cons, heq, hrest, bind, Option.bind] at h
              injection h with hcons
              injection hcons with he0 hrs
              subst he0; subst hrs
              simp only [List.mem_cons] at he'
              rcases he' with rfl | hmem
              · exact heq
              · exact ih hrest e' hmem

theorem ctTrace?_append {DivW : Type} {tr1 tr2 : List (AsmCore.Effect DivW)}
    (h1 : AsmCore.ctTrace? tr1 = some tr1) (h2 : AsmCore.ctTrace? tr2 = some tr2) :
    AsmCore.ctTrace? (tr1 ++ tr2) = some (tr1 ++ tr2) := by
  apply ctTrace?_eq_some_of_ctSafe
  have hs1 := ctSafe_of_ctTrace?_eq_some h1
  have hs2 := ctSafe_of_ctTrace?_eq_some h2
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact hs1 e h
  · exact hs2 e h

theorem ctTrace?_pc {DivW : Type} (pc : BitVec 64) :
    AsmCore.ctTrace? ([AsmCore.Effect.pc pc] : List (AsmCore.Effect DivW)) =
      some [AsmCore.Effect.pc pc] := rfl

theorem ctTrace?_staticBlockPcs {Insn DivW : Type} (mb : MachBlock Insn) :
    AsmCore.ctTrace? (staticBlockPcs (DivW := DivW) mb) = some (staticBlockPcs mb) := by
  apply ctTrace?_eq_some_of_ctSafe
  intro e he
  simp only [staticBlockPcs, List.mem_map] at he
  rcases he with ⟨pc, _, rfl⟩
  rfl

theorem ctTrace?_interleaveBlockTrace {DivW : Type}
    (staticPcs : List (BitVec 64)) (stepDynEffs : List (List (AsmCore.Effect DivW)))
    (hdyn : ∀ dyn ∈ stepDynEffs, CtSafeEffects dyn) :
    AsmCore.ctTrace? (interleaveBlockTrace staticPcs stepDynEffs) =
      some (interleaveBlockTrace staticPcs stepDynEffs) := by
  apply ctTrace?_eq_some_of_ctSafe
  intro e he
  simp only [interleaveBlockTrace, List.mem_flatMap, List.mem_cons] at he
  rcases he with ⟨⟨pc, dyn⟩, hzip, rfl | hmem⟩
  · rfl
  · exact hdyn dyn (List.of_mem_zip hzip).2 e hmem

/-- Default translation from an IR `LeakEvent` to dynamic concrete `AsmCore.Effect` events
    (excluding the instruction's static `.pc` fetch event, which comes from `MachBlock.staticPcs`). -/
@[expose] def defaultTranslateLeakEvent {DivW : Type}
    (divWOf : W → DivW)
    (rawInputsEffs : RawId → List Val → List (AsmCore.Effect DivW)) :
    LeakEvent → List (AsmCore.Effect DivW)
  | .blockEntry _ => []
  | .branch _ _ => []
  | .switchArm _ _ => []
  | .memRead addr w => [.memRead addr w.bytes]
  | .memWrite addr w => [.memWrite addr w.bytes]
  | .divOp w signed lhs rhs => [.divOp (divWOf w) signed lhs rhs]
  | .indTarget _ => []
  | .rawInputs id ins => rawInputsEffs id ins
  | .rawVarTime _ => [.varTime]
  | .syscallObs nr args => [.svcObs nr args]

/-- Every CT-admissible `LeakEvent` (`ev.preservesCT`) translates to CT-safe concrete effects
    whenever `rawInputsEffs` emits CT-safe effects. -/
theorem ctSafe_defaultTranslateLeakEvent {DivW : Type}
    (divWOf : W → DivW)
    (rawInputsEffs : RawId → List Val → List (AsmCore.Effect DivW))
    (hRaw : ∀ id ins, CtSafeEffects (rawInputsEffs id ins))
    {ev : LeakEvent} (hCt : ev.preservesCT) :
    CtSafeEffects (defaultTranslateLeakEvent divWOf rawInputsEffs ev) := by
  cases ev with
  | blockEntry _ | branch _ _ | switchArm _ _ | indTarget _ =>
      intro e he; cases he
  | memRead addr w =>
      intro e he
      simp only [defaultTranslateLeakEvent, List.mem_singleton] at he
      subst he; rfl
  | memWrite addr w =>
      intro e he
      simp only [defaultTranslateLeakEvent, List.mem_singleton] at he
      subst he; rfl
  | divOp w signed lhs rhs =>
      intro e he
      simp only [defaultTranslateLeakEvent, List.mem_singleton] at he
      subst he; rfl
  | rawInputs id ins =>
      exact hRaw id ins
  | rawVarTime id =>
      exact False.elim (LeakEvent.not_preservesCT_rawVarTime id hCt)
  | syscallObs nr args =>
      intro e he
      simp only [defaultTranslateLeakEvent, List.mem_singleton] at he
      subst he; rfl

theorem ctTrace?_defaultTranslateLeakEvent {DivW : Type}
    (divWOf : W → DivW)
    (rawInputsEffs : RawId → List Val → List (AsmCore.Effect DivW))
    (hRaw : ∀ id ins, CtSafeEffects (rawInputsEffs id ins))
    {ev : LeakEvent} (hCt : ev.preservesCT) :
    AsmCore.ctTrace? (defaultTranslateLeakEvent divWOf rawInputsEffs ev) =
      some (defaultTranslateLeakEvent divWOf rawInputsEffs ev) :=
  ctTrace?_eq_some_of_ctSafe (ctSafe_defaultTranslateLeakEvent divWOf rawInputsEffs hRaw hCt)

/-! ## 2. Generic `L0Machine` Carrier & `wpAtEff` Weakest Precondition -/

/-- Plain ISA-agnostic machine interface bridging concrete `ExecAtEff` / `WpAtEff` execution,
    architectural location state, and constant-time effect channels to V4 `V4Arch`. -/
structure L0Machine (Prop_ : Type) (A : V4Arch Prop_) (Insn : Type) where
  /-- Architectural register/flag/system state type (e.g., register bank + flags + TLS). -/
  State : Type
  /-- Decidable equality on architectural locations `A.Loc`. -/
  locDecEq : DecidableEq A.Loc
  /-- Machine-level traced execution predicate `ExecAtEff onExit pc`. -/
  execAtEff :
    (AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop) →
      BitVec 64 → Prop_
  /-- Monotonicity of `execAtEff` in the process-exit predicate `onExit`. -/
  execAtEff_mono : ∀ {onExit1 onExit2} (pc : BitVec 64),
    (∀ o tr, onExit1 o tr → onExit2 o tr) →
    A.logic.Entails (execAtEff onExit1 pc) (execAtEff onExit2 pc)
  /-- `execAtEff` absorbs basic updates (`|==> execAtEff ⊢ execAtEff`). -/
  execAtEff_bupd : ∀ onExit (pc : BitVec 64),
    A.logic.Entails (A.logic.bupd (execAtEff onExit pc)) (execAtEff onExit pc)
  /-- Ownership of the full architectural state `s`. -/
  stateOwn : State → Prop_
  /-- Static V4 type carried by each architectural location `A.Loc` (e.g., `.int .w64` for GPRs,
      `.v128` for vector regs, `.bool` for condition flags). -/
  locTy : A.Loc → Ty
  /-- Read one architectural location from `s` into a V4 `Val`. -/
  readLoc : State → A.Loc → Val
  /-- Every architectural read yields a value matching `locTy l`. -/
  readLoc_ty : ∀ s l, (readLoc s l).ty = locTy l
  /-- Write one `(loc, val)` update into `s`. -/
  writeLoc : State → A.Loc → Val → State
  /-- Reading back a well-typed updated location yields the written value. -/
  readLoc_writeLoc_eq : ∀ s l v, v.ty = locTy l → readLoc (writeLoc s l v) l = v
  /-- Updating location `l` preserves every distinct location `l' ≠ l`. -/
  readLoc_writeLoc_ne : ∀ s l l' v, l' ≠ l → readLoc (writeLoc s l v) l' = readLoc s l'
  /-- Architectural stack-pointer location. -/
  spLoc : A.Loc
  /-- Optional architectural link-register location holding the return address on entry when
      `CallConv.callerReturnSlot = false` (`none` on architectures that always pass return
      addresses on the stack). -/
  lrLoc? : Option A.Loc := none
  /-- Read the 64-bit architectural stack pointer from `s`. -/
  readSp : State → BitVec 64
  /-- Consistency between `readSp` and `readLoc s spLoc`. -/
  readLoc_sp : ∀ s, readLoc s spLoc = .int .w64 (readSp s)
  /-- Read the 64-bit architectural TLS base from `s`. -/
  readTls : State → BitVec 64
  /-- Concrete constant-time trace resource (`ctTraceOwn tr`). -/
  ctTraceOwn : List (AsmCore.Effect A.DivW) → Prop_
  /-- Hardware data-independent timing resource (`ditOwn dq enabled`). -/
  ditOwn : AtomSep.Dfrac → Bool → Prop_
  /-- `ditOwn .discarded b` is persistent so `ditOwn .discarded true` sits cleanly in `□ctx`. -/
  ditOwn_discarded_pers : ∀ b, A.logic.Persistent (ditOwn .discarded b)
  /-- Optional auxiliary trace invariant maintained alongside `ctTraceOwn tr` in `.traced` mode
      (e.g., `L.emp`, `L.pure (ctTrace? tr = some tr)`, or a ghost trace-plan assertion). -/
  leakInv : List (AsmCore.Effect A.DivW) → Prop_
  /-- Map V4 scalar division width `W` to architectural `A.DivW`. -/
  divWOf : W → A.DivW
  /-- Translate a `LeakEvent` into its concrete dynamic `AsmCore.Effect` list (excluding `.pc`). -/
  translateLeak : LeakEvent → List (AsmCore.Effect A.DivW)
  /-- Advancing `leakInv` on a static instruction fetch `.pc pc` under persistent `ditOwn .discarded true`. -/
  leakInv_pc : ∀ (pc : BitVec 64) (tr : List (AsmCore.Effect A.DivW)),
    A.logic.Entails
      (A.logic.sepConj (ditOwn .discarded true) (leakInv tr))
      (A.logic.bupd (leakInv (tr ++ [.pc pc])))
  /-- Advancing `leakInv` when consuming `A.emitLeak .traced ev` for a dynamic event. -/
  leakInv_event : ∀ (ev : LeakEvent) (tr : List (AsmCore.Effect A.DivW)),
    A.logic.Entails
      (A.logic.sepConj (A.emitLeak .traced ev) (leakInv tr))
      (A.logic.bupd (leakInv (tr ++ translateLeak ev)))

namespace L0Machine

/-- Apply an ordered list of `(loc, val)` writes to architectural state `s`. -/
@[expose] def writeLocs {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (s : M.State) (updates : List (A.Loc × Val)) : M.State :=
  updates.foldl (fun st (l, v) => M.writeLoc st l v) s

/-- Persistent DIT context for `L1`: `emp` in `.erased` mode, `ditOwn .discarded true` in
    `.traced` mode. -/
@[expose] def ditCtx {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) : LeakModel → Prop_
  | .erased => A.logic.emp
  | .traced => M.ditOwn .discarded true

theorem ditCtx_erased {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) : M.ditCtx .erased = A.logic.emp := rfl

theorem ditCtx_traced {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) : M.ditCtx .traced = M.ditOwn .discarded true := rfl

theorem ditCtx_pers {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (lm : LeakModel) :
    A.logic.Persistent (M.ditCtx lm) := by
  cases lm with
  | erased => exact A.logic.persistent_of_pers_eq A.logic.emp A.logic.pers_emp
  | traced => exact M.ditOwn_discarded_pers true

/-- Concrete leakage-channel ownership threaded by `L1StateRel`:
    - `.erased`: `emp` (zero overhead in functional-only proofs)
    - `.traced`: `ctTraceOwn tr ∗ leakInv tr`. -/
@[expose] def leakRes {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) : LeakModel → List (AsmCore.Effect A.DivW) → Prop_
  | .erased, _ => A.logic.emp
  | .traced, tr => A.logic.sepConj (M.ctTraceOwn tr) (M.leakInv tr)

theorem leakRes_erased {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (tr : List (AsmCore.Effect A.DivW)) :
    M.leakRes .erased tr = A.logic.emp := rfl

theorem leakRes_traced {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (tr : List (AsmCore.Effect A.DivW)) :
    M.leakRes .traced tr = A.logic.sepConj (M.ctTraceOwn tr) (M.leakInv tr) := rfl

/-- Generic weakest precondition over `M.execAtEff`:
    `wpAtEff onExit pc Q := (∀ₛ pc', Q pc' -∗ execAtEff onExit pc') -∗ execAtEff onExit pc`. -/
@[expose] def wpAtEff {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (pc : BitVec 64) (Q : BitVec 64 → Prop_) : Prop_ :=
  let L := A.logic
  L.sepImp (L.sepForallT fun pc' : BitVec 64 => L.sepImp (Q pc') (M.execAtEff onExit pc'))
    (M.execAtEff onExit pc)

/-- Single-destination weakest precondition over `M.execAtEff`. -/
@[expose] def wpAtEffAt {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop)
    (pc nextPc : BitVec 64) (Q : Prop_) : Prop_ :=
  M.wpAtEff onExit pc (fun pc' => A.logic.sepConj (A.logic.pure (pc' = nextPc)) Q)

/-- Zero-step reflexivity for `wpAtEff`: `Q pc ⊢ wpAtEff onExit pc Q`. -/
theorem wpAtEff_refl {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {pc : BitVec 64} {Q : BitVec 64 → Prop_} :
    A.logic.Entails (Q pc) (M.wpAtEff onExit pc Q) := by
  letI : IpmLogic Prop_ := A.logic
  apply A.logic.sepImp_intro
  refine A.logic.entails_trans
    (IpmLogic.sepConj_mono_right (Q pc) (A.logic.sepForallT_elim _ pc)) ?_
  exact IpmLogic.sepImp_mp_symm (Q pc) (M.execAtEff onExit pc)

/-- Single-destination reflexivity: `Q ⊢ wpAtEffAt onExit pc pc Q`. -/
theorem wpAtEffAt_refl {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {pc : BitVec 64} {Q : Prop_} :
    A.logic.Entails Q (M.wpAtEffAt onExit pc pc Q) := by
  unfold wpAtEffAt
  refine A.logic.entails_trans
    (A.logic.pure_sepConj_intro_left (φ := pc = pc) rfl (A.logic.entails_refl Q)) ?_
  exact M.wpAtEff_refl (Q := fun pc' => A.logic.sepConj (A.logic.pure (pc' = pc)) Q)

/-- Monotonicity of `wpAtEff` in its postcondition `Q`. -/
theorem wpAtEff_mono {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {pc : BitVec 64} {Q1 Q2 : BitVec 64 → Prop_}
    (h : ∀ pc', A.logic.Entails (Q1 pc') (Q2 pc')) :
    A.logic.Entails (M.wpAtEff onExit pc Q1) (M.wpAtEff onExit pc Q2) := by
  letI : IpmLogic Prop_ := A.logic
  apply IpmLogic.sepImp_mono _ (A.logic.entails_refl _)
  apply A.logic.sepForallT_intro
  intro pc'
  exact A.logic.entails_trans (A.logic.sepForallT_elim _ pc')
    (IpmLogic.sepImp_mono (h pc') (A.logic.entails_refl _))

/-- Frame rule for `wpAtEff`. -/
theorem wpAtEff_frame {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {pc : BitVec 64} {Q : BitVec 64 → Prop_} (R : Prop_) :
    A.logic.Entails
      (A.logic.sepConj (M.wpAtEff onExit pc Q) R)
      (M.wpAtEff onExit pc (fun pc' => A.logic.sepConj (Q pc') R)) := by
  letI : IpmLogic Prop_ := A.logic
  unfold wpAtEff
  apply A.logic.sepImp_intro
  rw [A.logic.sepConj_assoc]
  refine A.logic.entails_trans ?_
    (IpmLogic.sepImp_mp
      (A.logic.sepForallT fun pc' => A.logic.sepImp (Q pc') (M.execAtEff onExit pc'))
      (M.execAtEff onExit pc))
  apply IpmLogic.sepConj_mono_right
  apply A.logic.sepForallT_intro
  intro pc'
  apply A.logic.sepImp_intro
  rw [A.logic.sepConj_comm (A.logic.sepConj R _), A.logic.sepConj_comm R _, ← A.logic.sepConj_assoc]
  rw [IpmLogic.sepConj_right_comm (Q pc') _ R]
  refine A.logic.entails_trans
    (IpmLogic.sepConj_mono_right (A.logic.sepConj (Q pc') R) (A.logic.sepForallT_elim _ pc')) ?_
  exact IpmLogic.sepImp_mp_symm (A.logic.sepConj (Q pc') R) (M.execAtEff onExit pc')

/-- Sequential composition (`bind`) for `wpAtEff`. -/
theorem wpAtEff_bind {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {pc : BitVec 64} {mid Q : BitVec 64 → Prop_} :
    A.logic.Entails
      (A.logic.sepConj (M.wpAtEff onExit pc mid)
        (A.logic.sepForallT fun pc' => A.logic.sepImp (mid pc') (M.wpAtEff onExit pc' Q)))
      (M.wpAtEff onExit pc Q) := by
  letI : IpmLogic Prop_ := A.logic
  unfold wpAtEff
  apply A.logic.sepImp_intro
  rw [A.logic.sepConj_assoc]
  refine A.logic.entails_trans ?_
    (IpmLogic.sepImp_mp
      (A.logic.sepForallT fun pc' => A.logic.sepImp (mid pc') (M.execAtEff onExit pc'))
      (M.execAtEff onExit pc))
  apply IpmLogic.sepConj_mono_right
  apply A.logic.sepForallT_intro
  intro pc'
  apply A.logic.sepImp_intro
  rw [A.logic.sepConj_comm (A.logic.sepConj _ _)]
  rw [← A.logic.sepConj_assoc]
  refine A.logic.entails_trans
    (IpmLogic.sepConj_mono_left _
      (A.logic.entails_trans
        (IpmLogic.sepConj_mono_right (mid pc') (A.logic.sepForallT_elim _ pc'))
        (IpmLogic.sepImp_mp_symm (mid pc')
          (A.logic.sepImp
            (A.logic.sepForallT fun pc'' => A.logic.sepImp (Q pc'') (M.execAtEff onExit pc''))
            (M.execAtEff onExit pc'))))) ?_
  exact IpmLogic.sepImp_mp _ _

/-- `wpAtEff` absorbs basic updates (`|==> wpAtEff ⊢ wpAtEff`). -/
theorem wpAtEff_bupd {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {pc : BitVec 64} {Q : BitVec 64 → Prop_} :
    A.logic.Entails (A.logic.bupd (M.wpAtEff onExit pc Q)) (M.wpAtEff onExit pc Q) := by
  letI : IpmLogic Prop_ := A.logic
  apply A.logic.sepImp_intro
  refine A.logic.entails_trans (A.logic.bupd_frame_r _ _) ?_
  refine A.logic.entails_trans (A.logic.bupd_mono (IpmLogic.sepImp_mp _ _)) ?_
  exact M.execAtEff_bupd onExit pc

/-- Eliminate `wpAtEff` into `execAtEff` given continuations for every exit PC. -/
theorem wpAtEff_to_exec {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {pc : BitVec 64} {P : Prop_} {Q : BitVec 64 → Prop_}
    (hwp : A.logic.Entails P (M.wpAtEff onExit pc Q))
    (hcont : ∀ pc', A.logic.Entails (Q pc') (M.execAtEff onExit pc')) :
    A.logic.Entails P (M.execAtEff onExit pc) := by
  letI : IpmLogic Prop_ := A.logic
  have hK : A.logic.Entails A.logic.emp
      (A.logic.sepForallT fun pc' => A.logic.sepImp (Q pc') (M.execAtEff onExit pc')) := by
    apply A.logic.sepForallT_intro
    intro pc'
    apply A.logic.sepImp_intro
    rw [A.logic.emp_sepConj]
    exact hcont pc'
  rw [← IpmLogic.sepConj_emp P]
  exact A.logic.entails_trans (A.logic.sepConj_mono hwp hK) (IpmLogic.sepImp_mp _ _)

/-- Convert an `execAtEff` proof into `wpAtEff` for any postcondition `Q` (e.g., exiting syscalls
    or unreachable traps). -/
theorem wpAtEff_of_exec {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {pc : BitVec 64} {Q : BitVec 64 → Prop_} :
    A.logic.Entails (M.execAtEff onExit pc) (M.wpAtEff onExit pc Q) := by
  apply A.logic.sepImp_intro
  exact A.logic.sepConj_elim_left _ _

/-- Single-destination consequence rule for `wpAtEffAt`. -/
theorem wpAtEffAt_conseq {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {pc nextPc : BitVec 64} {P P' Q Q' : Prop_}
    (hpre : A.logic.Entails P' P)
    (h : A.logic.Entails P (M.wpAtEffAt onExit pc nextPc Q))
    (hpost : A.logic.Entails Q Q') :
    A.logic.Entails P' (M.wpAtEffAt onExit pc nextPc Q') := by
  letI : IpmLogic Prop_ := A.logic
  refine A.logic.entails_trans hpre (A.logic.entails_trans h ?_)
  exact M.wpAtEff_mono fun _ => IpmLogic.sepConj_mono_right _ hpost

/-- Single-destination frame rule for `wpAtEffAt`. -/
theorem wpAtEffAt_frame {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {pc nextPc : BitVec 64} {P Q : Prop_} (R : Prop_)
    (h : A.logic.Entails P (M.wpAtEffAt onExit pc nextPc Q)) :
    A.logic.Entails (A.logic.sepConj P R) (M.wpAtEffAt onExit pc nextPc (A.logic.sepConj Q R)) := by
  letI : IpmLogic Prop_ := A.logic
  refine A.logic.entails_trans (IpmLogic.sepConj_mono_left R h) ?_
  refine A.logic.entails_trans (M.wpAtEff_frame R) ?_
  apply M.wpAtEff_mono
  intro pc'
  rw [A.logic.sepConj_assoc]
  exact A.logic.entails_refl _

/-- Single-destination sequential composition (`bind`) for `wpAtEffAt`. -/
theorem wpAtEffAt_bind {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {pc pc1 : BitVec 64} {P mid : Prop_} {Q : BitVec 64 → Prop_}
    (h1 : A.logic.Entails P (M.wpAtEffAt onExit pc pc1 mid))
    (h2 : A.logic.Entails mid (M.wpAtEff onExit pc1 Q)) :
    A.logic.Entails P (M.wpAtEff onExit pc Q) := by
  letI : IpmLogic Prop_ := A.logic
  have hStep : A.logic.Entails A.logic.emp
      (A.logic.sepForallT fun pc' =>
        A.logic.sepImp (A.logic.sepConj (A.logic.pure (pc' = pc1)) mid) (M.wpAtEff onExit pc' Q)) := by
    apply A.logic.sepForallT_intro
    intro pc'
    apply A.logic.sepImp_intro
    rw [A.logic.emp_sepConj]
    exact A.logic.pure_sepConj_elim_left fun hpc => hpc ▸ h2
  rw [← IpmLogic.sepConj_emp P]
  exact A.logic.entails_trans (A.logic.sepConj_mono h1 hStep) M.wpAtEff_bind

/-- Single-destination `bupd` elimination on the LHS of `wpAtEff`. -/
theorem wpAtEff_bupd_left {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {pc : BitVec 64} {P P' : Prop_} {Q : BitVec 64 → Prop_}
    (hupd : A.logic.Entails P (A.logic.bupd P'))
    (h : A.logic.Entails P' (M.wpAtEff onExit pc Q)) :
    A.logic.Entails P (M.wpAtEff onExit pc Q) :=
  A.logic.entails_trans hupd (A.logic.entails_trans (A.logic.bupd_mono h) M.wpAtEff_bupd)

/-- Absorb a `bupd` in the postcondition of `wpAtEffAt`. -/
theorem wpAtEffAt_bupd_post {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {pc nextPc : BitVec 64} {Q : Prop_} :
    A.logic.Entails
      (M.wpAtEffAt onExit pc nextPc (A.logic.bupd Q))
      (M.wpAtEffAt onExit pc nextPc Q) :=
  M.wpAtEffAt_bind (A.logic.entails_refl _)
    (M.wpAtEff_bupd_left (A.logic.entails_refl _) M.wpAtEffAt_refl)

/-- Consequence with a `bupd` postcondition update for `wpAtEffAt`. -/
theorem wpAtEffAt_conseq_bupd {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn)
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect A.DivW) → Prop}
    {pc nextPc : BitVec 64} {P P' Q Q' : Prop_}
    (hpre : A.logic.Entails P' P)
    (h : A.logic.Entails P (M.wpAtEffAt onExit pc nextPc Q))
    (hpost : A.logic.Entails Q (A.logic.bupd Q')) :
    A.logic.Entails P' (M.wpAtEffAt onExit pc nextPc Q') :=
  A.logic.entails_trans (M.wpAtEffAt_conseq hpre h hpost) M.wpAtEffAt_bupd_post

/-- Advancing `leakRes` on a static instruction fetch `.pc pc` under `ditCtx lm`:
    zero-cost `bupd_intro` in `.erased` mode, and `leakInv_pc` in `.traced` mode. -/
theorem leakRes_advance_pc {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (lm : LeakModel) (pc : BitVec 64)
    (tr : List (AsmCore.Effect A.DivW)) :
    A.logic.Entails
      (A.logic.sepConj (M.ditCtx lm)
        (match lm with
         | .erased => A.logic.emp
         | .traced => A.logic.sepConj (M.ctTraceOwn (tr ++ [.pc pc])) (M.leakInv tr)))
      (A.logic.bupd (M.leakRes lm (tr ++ [.pc pc]))) := by
  letI : IpmLogic Prop_ := A.logic
  cases lm with
  | erased =>
      simp only [ditCtx, leakRes]
      rw [A.logic.emp_sepConj]
      exact A.logic.bupd_intro A.logic.emp
  | traced =>
      simp only [ditCtx, leakRes]
      rw [IpmLogic.sepConj_left_comm (M.ditOwn .discarded true) (M.ctTraceOwn _)]
      refine A.logic.entails_trans
        (IpmLogic.sepConj_mono_right (M.ctTraceOwn _) (M.leakInv_pc pc tr)) ?_
      exact IpmLogic.bupd_frame_l (M.ctTraceOwn _) _

/-- Advancing `leakRes` when consuming `A.emitLeak lm ev`:
    zero-cost `bupd_intro` in `.erased` mode, and `leakInv_event` in `.traced` mode. -/
theorem leakRes_advance_event {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (lm : LeakModel) (ev : LeakEvent)
    (tr : List (AsmCore.Effect A.DivW)) :
    A.logic.Entails
      (A.logic.sepConj (A.emitLeak lm ev)
        (match lm with
         | .erased => A.logic.emp
         | .traced =>
             A.logic.sepConj (M.ctTraceOwn (tr ++ M.translateLeak ev)) (M.leakInv tr)))
      (A.logic.bupd (M.leakRes lm (tr ++ M.translateLeak ev))) := by
  letI : IpmLogic Prop_ := A.logic
  cases lm with
  | erased =>
      simp only [leakRes, A.emitLeak_erased]
      rw [A.logic.emp_sepConj]
      exact A.logic.bupd_intro A.logic.emp
  | traced =>
      simp only [leakRes]
      rw [IpmLogic.sepConj_left_comm (A.emitLeak .traced ev) (M.ctTraceOwn _)]
      refine A.logic.entails_trans
        (IpmLogic.sepConj_mono_right (M.ctTraceOwn _) (M.leakInv_event ev tr)) ?_
      exact IpmLogic.bupd_frame_l (M.ctTraceOwn _) _

/-- Combined PC + dynamic-event advance of `leakRes` for a single machine instruction step
    emitting `[.pc pc] ++ M.translateLeak ev`. -/
theorem leakRes_advance_pc_event {Prop_ : Type} {A : V4Arch Prop_} {Insn : Type}
    (M : L0Machine Prop_ A Insn) (lm : LeakModel) (pc : BitVec 64) (ev : LeakEvent)
    (tr : List (AsmCore.Effect A.DivW)) :
    A.logic.Entails
      (A.logic.sepConj (M.ditCtx lm)
        (A.logic.sepConj (A.emitLeak lm ev)
          (match lm with
           | .erased => A.logic.emp
           | .traced =>
               A.logic.sepConj
                 (M.ctTraceOwn (tr ++ (.pc pc :: M.translateLeak ev)))
                 (M.leakInv tr))))
      (A.logic.bupd (M.leakRes lm (tr ++ (.pc pc :: M.translateLeak ev)))) := by
  letI : IpmLogic Prop_ := A.logic
  cases lm with
  | erased =>
      simp only [ditCtx, leakRes, A.emitLeak_erased]
      rw [A.logic.emp_sepConj, A.logic.emp_sepConj]
      exact A.logic.bupd_intro A.logic.emp
  | traced =>
      simp only [ditCtx, leakRes]
      have hApp : tr ++ (.pc pc :: M.translateLeak ev) =
          (tr ++ [.pc pc]) ++ M.translateLeak ev := by
        simp [List.append_assoc]
      rw [hApp]
      -- Pull `ditOwn` next to `leakInv tr`, run `leakInv_pc`, then run `leakInv_event`.
      have h1 : A.logic.Entails
          (A.logic.sepConj (M.ditOwn .discarded true)
            (A.logic.sepConj (A.emitLeak .traced ev)
              (A.logic.sepConj (M.ctTraceOwn ((tr ++ [.pc pc]) ++ M.translateLeak ev))
                (M.leakInv tr))))
          (A.logic.sepConj (M.ctTraceOwn ((tr ++ [.pc pc]) ++ M.translateLeak ev))
            (A.logic.sepConj (A.emitLeak .traced ev)
              (A.logic.sepConj (M.ditOwn .discarded true) (M.leakInv tr)))) := by
        rw [IpmLogic.sepConj_left_comm (M.ditOwn .discarded true) (A.emitLeak .traced ev)]
        rw [IpmLogic.sepConj_left_comm (M.ditOwn .discarded true) (M.ctTraceOwn _)]
        rw [IpmLogic.sepConj_left_comm (A.emitLeak .traced ev) (M.ctTraceOwn _)]
        exact A.logic.entails_refl _
      refine A.logic.entails_trans h1 ?_
      refine A.logic.entails_trans
        (IpmLogic.sepConj_mono_right _
          (IpmLogic.sepConj_mono_right _ (M.leakInv_pc pc tr))) ?_
      refine A.logic.entails_trans
        (IpmLogic.sepConj_mono_right _ (IpmLogic.bupd_frame_l _ _)) ?_
      refine A.logic.entails_trans
        (IpmLogic.sepConj_mono_right _
          (A.logic.bupd_mono (M.leakInv_event ev (tr ++ [.pc pc])))) ?_
      refine A.logic.entails_trans
        (IpmLogic.sepConj_mono_right _ (A.logic.bupd_idemp _)) ?_
      exact IpmLogic.bupd_frame_l _ _

end L0Machine

end ProofLib.V4.L1
