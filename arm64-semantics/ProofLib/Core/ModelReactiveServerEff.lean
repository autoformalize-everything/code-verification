/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.ModelEffectsCore
public import ProofLib.Core.ModelReactiveServer

/-!
# Effect-Traced Bridges for Server Specifications (`ProofLib.Core.ModelReactiveServerEff`)

- **Layer / Role**: Internal engine model (`ProofLib:Core`, zero ISA-specific imports).
- **Purpose**: Effect-traced mirrors of `ProofLib.Core.ModelReactiveServer`, discharging
  trace-dependent `always`, `tracePost`, and `Responsive` predicates in
  `AsmCore.Process.ProcessPartialRunsTo` / `ElfPartialRunsTo` (including predicates over
  `syscallTrace tr`):
  1. Traced inductive invariants (`inv_of_stepsTrace_eff_from`, `inv_of_stepsTrace_eff`),
     direct construction (`processPartialRunsTo_of_inv_eff`), invariant attachment
     (`processPartialRunsTo_and_inv_eff`), and conjunction (`processPartialRunsTo_always_and`).
  2. Prefix-shifted demonic reachability (`stepReachesTrace_prepend`, `stepReachesTrace_of_delta`),
     traced `Responsive` (`responsive_of_reaches_eff`), `SafeRunEffCore` route to `Responsive`
     (`SafeRunEffCore.prepend`, `SafeRunEffCore.to_stepReachesTrace`, `responsive_of_safeRunEff`),
     and `processPartialRunsTo_and_responsive_eff`.
  3. Traced `ExecAtEffRawCore` adequacy from any already-accumulated effect prefix `eff0`
     (`syscInitEffFragCore`, `EffFragStepCore.syscOnly`, `adequacy_safeRunEff_from_core`,
     `adequacy_safeRunEff_sysc_from_core`).
  4. Whole-binary ISA-agnostic mirrors (`elfPartialRunsTo_of_inv_eff`,
     `elfPartialRunsTo_and_inv_eff`, `elfPartialRunsTo_and_responsive_eff`).
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace AtomSep

open AsmCore AsmCore.Process

variable {M : Machine}

/-! ## 1. Traced Inductive Invariants & `ProcessPartialRunsTo` -/

/-- Starting from a trace prefix `eff0` with `Inv s0 eff0`, every `(s, eff0 ++ tr)` reachable via
    `M.StepsTrace prog s0 s tr` satisfies `Inv` when `Inv` is preserved by every `M.Step prog`. -/
theorem inv_of_stepsTrace_eff_from (L : MachineOpLaws M) {prog : M.Program}
    {Inv : M.State → List M.Effect → Prop}
    (hstep : ∀ s tr s', Inv s tr → M.Step prog s s' → Inv s' (tr ++ L.stepEffects prog s s'))
    {s0 s : M.State} {eff0 tr : List M.Effect}
    (hs : M.StepsTrace prog s0 s tr) (h0 : Inv s0 eff0) :
    Inv s (eff0 ++ tr) :=
  L.stepsTrace_ind
    (P := fun a b tr' => ∀ eff, Inv a eff → Inv b (eff ++ tr'))
    (fun _ eff h => by simpa using h)
    (fun s1 s2 _ _ h1 _ ih eff ha => by
      simpa [List.append_assoc] using ih (eff ++ L.stepEffects prog s1 s2) (hstep s1 eff s2 ha h1))
    hs eff0 h0

/-- Every reachable `(s, tr)` from `(s0, [])` satisfies an inductive traced invariant `Inv`
    holding at `(s0, [])` and preserved by `M.Step prog`. -/
theorem inv_of_stepsTrace_eff (L : MachineOpLaws M) {prog : M.Program}
    {Inv : M.State → List M.Effect → Prop}
    (hstep : ∀ s tr s', Inv s tr → M.Step prog s s' → Inv s' (tr ++ L.stepEffects prog s s'))
    {s0 s : M.State} {tr : List M.Effect}
    (hs : M.StepsTrace prog s0 s tr) (h0 : Inv s0 []) :
    Inv s tr := by
  simpa using inv_of_stepsTrace_eff_from L hstep hs h0

/-- Conjoin an additional every-step property `always₂` onto an existing `ProcessPartialRunsTo`
    proof without discarding `always₁`. -/
theorem processPartialRunsTo_always_and {prog : M.Program} {s0 : M.State}
    {post : ProcessOutcome → Prop} {oom : M.State → Prop}
    {tracePost : ProcessOutcome → List M.Effect → Prop}
    {always₁ always₂ : M.State → List M.Effect → Prop}
    (h : ProcessPartialRunsTo M prog s0 post oom tracePost always₁)
    (halw : ∀ s tr, M.StepsTrace prog s0 s tr → always₂ s tr) :
    ProcessPartialRunsTo M prog s0 post oom tracePost (fun s tr => always₁ s tr ∧ always₂ s tr) :=
  processPartialRunsTo_always_mono (fun s tr hs ha1 => ⟨ha1, halw s tr hs⟩) h

/-- Prove `ProcessPartialRunsTo M prog s0 post oom tracePost always` directly from a traced
    inductive invariant `Inv : M.State → List M.Effect → Prop`. -/
theorem processPartialRunsTo_of_inv_eff (L : MachineOpLaws M) {prog : M.Program}
    {s0 : M.State} {post : ProcessOutcome → Prop} {oom : M.State → Prop}
    {tracePost : ProcessOutcome → List M.Effect → Prop}
    {Inv always : M.State → List M.Effect → Prop}
    (h0 : Inv s0 [])
    (hstep : ∀ s tr s', Inv s tr → M.Step prog s s' → Inv s' (tr ++ L.stepEffects prog s s'))
    (halw : ∀ s tr, Inv s tr → always s tr)
    (hsafe : ∀ s tr, Inv s tr →
      (∃ out, ProcessTerminatedOutcome M s out ∧ post out ∧ tracePost out tr) ∨
      (M.statusOf s = .OutOfMemory ∧ oom s) ∨
      (M.statusOf s = .Running ∧ ∃ s', M.Step prog s s')) :
    ProcessPartialRunsTo M prog s0 post oom tracePost always := fun _ _ hs =>
  let hinv := inv_of_stepsTrace_eff L hstep hs h0
  ⟨halw _ _ hinv, hsafe _ _ hinv⟩

/-- Add a trace-dependent `always` predicate to a `ProcessPartialRunsTo` proof from a traced
    inductive invariant `Inv` holding at `(s0, [])`, preserved by `M.Step prog`, and implying
    `always`. -/
theorem processPartialRunsTo_and_inv_eff (L : MachineOpLaws M) {prog : M.Program}
    {s0 : M.State} {post : ProcessOutcome → Prop} {oom : M.State → Prop}
    {tracePost : ProcessOutcome → List M.Effect → Prop}
    {always₀ Inv always : M.State → List M.Effect → Prop}
    (h : ProcessPartialRunsTo M prog s0 post oom tracePost always₀)
    (h0 : Inv s0 [])
    (hstep : ∀ s tr s', Inv s tr → M.Step prog s s' → Inv s' (tr ++ L.stepEffects prog s s'))
    (himp : ∀ s tr, Inv s tr → always s tr) :
    ProcessPartialRunsTo M prog s0 post oom tracePost always :=
  processPartialRunsTo_of_always h fun _ _ hs => himp _ _ (inv_of_stepsTrace_eff L hstep hs h0)

/-! ## 2. Prefix-Shifted Reachability, `SafeRunEffCore`, & Traced `Responsive` -/

/-- Prepend a fixed trace prefix `pfx` to a demonic reachability derivation `StepReachesTrace`. -/
theorem stepReachesTrace_prepend (L : MachineOpLaws M) {prog : M.Program}
    {done : M.State → List M.Effect → Prop} {s : M.State} {pfx tr : List M.Effect}
    (h : M.StepReachesTrace prog (fun s' tr' => done s' (pfx ++ tr')) s tr) :
    M.StepReachesTrace prog done s (pfx ++ tr) :=
  L.stepReachesTrace_ind
    (P := fun u tr' => M.StepReachesTrace prog done u (pfx ++ tr'))
    (fun _ _ hd => L.stepReachesTrace_here hd)
    (fun _ _ hrun hprog _ ih =>
      L.stepReachesTrace_step hrun hprog fun s' hs' => by
        rw [List.append_assoc]; exact ih s' hs')
    h

/-- Lift a relative-delta demonic reachability proof starting from `[]` to any accumulated trace
    prefix `pfx`. -/
theorem stepReachesTrace_of_delta (L : MachineOpLaws M) {prog : M.Program}
    {done : M.State → List M.Effect → Prop} {s : M.State} {pfx : List M.Effect}
    (h : M.StepReachesTrace prog (fun s' delta => done s' (pfx ++ delta)) s []) :
    M.StepReachesTrace prog done s pfx := by
  simpa using stepReachesTrace_prepend L (tr := []) h

/-- Effect-traced `Responsive`: if every ready request `req` at `(s, tr)` reaches a state `(s', delta)`
    from `(s, [])` satisfying `requestHandled s tr req s' (tr ++ delta)`, then `(s, tr)` is
    responsive. -/
theorem responsive_of_reaches_eff (L : MachineOpLaws M) {prog : M.Program} {Request : Type}
    {requestReady : M.State → List M.Effect → Request → Prop}
    {requestHandled : M.State → List M.Effect → Request → M.State → List M.Effect → Prop}
    {s : M.State} {tr : List M.Effect}
    (hresp : ∀ req, requestReady s tr req →
      M.StepReachesTrace prog (fun s' delta => requestHandled s tr req s' (tr ++ delta)) s []) :
    Responsive M prog requestReady requestHandled s tr :=
  fun req hr => stepReachesTrace_of_delta L (hresp req hr)

/-- Prepend a fixed trace prefix `pfx` to a `SafeRunEffCore` derivation. -/
theorem SafeRunEffCore.prepend {State Eff : Type}
    {statusOf : State → ExecStatus} {osOf : State → LinuxOsState}
    {stepRel : State → State → Prop} {stepEffects : State → State → List Eff}
    {onExit : ProcessOutcome → List Eff → Prop} {pfx eff : List Eff} {s : State}
    (h : SafeRunEffCore statusOf osOf stepRel stepEffects
      (fun out tr => onExit out (pfx ++ tr)) eff s) :
    SafeRunEffCore statusOf osOf stepRel stepEffects onExit (pfx ++ eff) s := by
  induction h with
  | exited hst hout => exact .exited hst hout
  | signaled hst hout => exact .signaled hst hout
  | step hrun hprog _ ih =>
    exact .step hrun hprog fun s' hs' => by
      simpa [List.append_assoc] using ih s' hs'

/-- Convert a `SafeRunEffCore` witness over any `prog : M.Program` and starting trace prefix `eff`
    into demonic `M.StepReachesTrace prog` reaching termination with `onExit`. -/
theorem SafeRunEffCore.to_stepReachesTrace {M : Machine} (L : MachineOpLaws M)
    {prog : M.Program} {onExit : ProcessOutcome → List M.Effect → Prop}
    {eff : List M.Effect} {s : M.State}
    (h : SafeRunEffCore M.statusOf M.osOf (M.Step prog) (L.stepEffects prog) onExit eff s) :
    M.StepReachesTrace prog
      (fun sf tr => ∃ out, ProcessTerminatedOutcome M sf out ∧ onExit out tr) s eff := by
  induction h with
  | exited hst hout => exact L.stepReachesTrace_here ⟨_, Or.inl ⟨_, hst, rfl⟩, hout⟩
  | signaled hst hout => exact L.stepReachesTrace_here ⟨_, Or.inr ⟨_, hst, rfl⟩, hout⟩
  | step hrun hprog _ ih => exact L.stepReachesTrace_step hrun hprog ih

/-- Discharge `Responsive` at `(s, tr)` via `SafeRunEffCore` whenever every ready request leads to
    safe termination satisfying `onExit req`, which implies `requestHandled`. Useful for
    disconnect/hangup exit clauses proved via traced execution adequacy. -/
theorem responsive_of_safeRunEff (L : MachineOpLaws M) {prog : M.Program} {Request : Type}
    {requestReady : M.State → List M.Effect → Request → Prop}
    {requestHandled : M.State → List M.Effect → Request → M.State → List M.Effect → Prop}
    {onExit : Request → ProcessOutcome → List M.Effect → Prop}
    {s : M.State} {tr : List M.Effect}
    (hresp : ∀ req, requestReady s tr req →
      SafeRunEffCore M.statusOf M.osOf (M.Step prog) (L.stepEffects prog) (onExit req) tr s)
    (himp : ∀ req sf out tr', requestReady s tr req →
      ProcessTerminatedOutcome M sf out → onExit req out tr' →
      requestHandled s tr req sf tr') :
    Responsive M prog requestReady requestHandled s tr := fun req hr =>
  L.stepReachesTrace_ind
    (P := fun u tr' => M.StepReachesTrace prog (requestHandled s tr req) u tr')
    (fun sf tr' ⟨out, hterm, hout⟩ => L.stepReachesTrace_here (himp req sf out tr' hr hterm hout))
    (fun _ _ hrun hprog _ ih => L.stepReachesTrace_step hrun hprog ih)
    (SafeRunEffCore.to_stepReachesTrace L (hresp req hr))

/-- Add effect-traced `Responsive` at every reachable `(s, tr)` to a `ProcessPartialRunsTo` proof,
    from a traced inductive invariant `Inv` and per-request relative-delta reachability from `[]`. -/
theorem processPartialRunsTo_and_responsive_eff (L : MachineOpLaws M) {prog : M.Program}
    {s0 : M.State} {post : ProcessOutcome → Prop} {oom : M.State → Prop}
    {tracePost : ProcessOutcome → List M.Effect → Prop}
    {always₀ Inv : M.State → List M.Effect → Prop} {Request : Type}
    {requestReady : M.State → List M.Effect → Request → Prop}
    {requestHandled : M.State → List M.Effect → Request → M.State → List M.Effect → Prop}
    (h : ProcessPartialRunsTo M prog s0 post oom tracePost always₀)
    (h0 : Inv s0 [])
    (hstep : ∀ s tr s', Inv s tr → M.Step prog s s' → Inv s' (tr ++ L.stepEffects prog s s'))
    (hresp : ∀ s tr, Inv s tr → ∀ req, requestReady s tr req →
      M.StepReachesTrace prog (fun s' delta => requestHandled s tr req s' (tr ++ delta)) s []) :
    ProcessPartialRunsTo M prog s0 post oom tracePost
      (Responsive M prog requestReady requestHandled) :=
  processPartialRunsTo_and_inv_eff L h h0 hstep fun _ _ hinv =>
    responsive_of_reaches_eff L (hresp _ _ hinv)

/-! ## 3. Traced `ExecAtEffRawCore` Adequacy from Arbitrary Trace Prefix `eff0` -/

/-- Syscall-only `EffFragStepCore` constructor packaging `SyscSlotSpecCore` with ignored raw/CT
    channels, unbounded memory credits, and unconstrained `PSTATE.DIT`. -/
theorem EffFragStepCore.syscOnly {DivW : Type} {Pdelta : List (AsmCore.Effect DivW) → Prop}
    {s1 s2 : TrackSlot (List SyscallEvent)}
    (hs : SyscSlotSpecCore Pdelta s1 s2) :
    EffFragStepCore Pdelta (fun _ => True) id
      { eff := .ignored, ct := .ignored, sysc := s1, dit := none,
        memCap := none, memCred := .unbounded, memSpent := ⟨0⟩ }
      { eff := .ignored, ct := .ignored, sysc := s2, dit := none,
        memCap := none, memCred := .unbounded, memSpent := ⟨0⟩ } :=
  EffFragStepCore.of_channels .ignored .ignored hs .unbounded .any

/-- Syscall-only initial effect fragment seeded at an arbitrary projected syscall prefix `st0`
    (raw/CT channels ignored, memory credits unbounded, `PSTATE.DIT` unowned). -/
@[expose] def syscInitEffFragCore {DivW : Type} (st0 : List SyscallEvent) : EffFragCore DivW where
  eff := .ignored
  ct := .ignored
  sysc := .own st0
  dit := none
  memCap := none
  memCred := .unbounded
  memSpent := ⟨0⟩
  erasedLock := false

/-- Decompose `ownEffFragCore V DivW (syscInitEffFragCore st0)` into individual channel
    assertions. -/
theorem ownEffFragCore_syscInitEffFragCore {State Regs : Type}
    (V : LinuxCpuView State Regs) (DivW : Type) (st0 : List SyscallEvent) :
    ownEffFragCore V DivW (syscInitEffFragCore st0) =
      iprop(ownEffectsIgnoredCore V DivW ∗ ownCtTraceIgnoredCore V DivW ∗
        ownSyscallTraceCore V DivW st0 ∗ ownMemCreditsUnboundedCore V DivW) := by
  have heq : syscInitEffFragCore (DivW := DivW) st0 =
      Iris.ORA.op ({ eff := .ignored } : EffFragCore DivW)
        (Iris.ORA.op ({ ct := .ignored } : EffFragCore DivW)
          (Iris.ORA.op ({ sysc := .own st0 } : EffFragCore DivW)
            ({ memCred := .unbounded } : EffFragCore DivW))) := by
    apply EffFragCore.ext <;> rfl
  rw [heq, ownEffFragCore_op, ownEffFragCore_op, ownEffFragCore_op]
  rfl

/-- Generalized traced adequacy for `ExecAtEffRawCore` starting from any state `s0`, any
    already-accumulated effect trace prefix `eff0`, and any compatible effect fragment `fEff`. -/
theorem adequacy_safeRunEff_from_core {State Regs DivW : Type}
    (A : LinuxEffArch State Regs DivW)
    {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop}
    {s0 : State} {entryPc : BitVec 64} {f0 : MachineFragCore Regs LinuxUR}
    (eff0 : List (AsmCore.Effect DivW)) (memCap : Option Nat) (fEff : EffFragCore DivW)
    (hrun : A.view.stateStatus s0 = .Running)
    (hpc : A.statePc s0 = entryPc)
    (hva : UserVaMappedCore A.view.vaCfg.vaLimit (A.view.stateMem s0))
    (hrel : MachineRelPropCore A.view s0 f0)
    (hEffRel : EffFragRelCore ⟨eff0, A.stateDit s0, memCap⟩ fEff)
    (hexec : iprop(ownFragCore A.view DivW f0 ∗ ownEffFragCore A.view DivW fEff) ⊢
      ExecAtEffRawCore A onExit entryPc)
    (hsig : SigStateInvCore (A.view.stateOs s0)) :
    SafeRunEffCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects onExit eff0 s0 := by
  let onStopFalse : StopPredCore State := fun _ _ => False
  have h1 : iprop(ownFragCore A.view DivW f0 ∗ ownEffFragCore A.view DivW fEff) ⊢
      iprop(⌜A.view.stateStatus s0 = .Running ∧ A.statePc s0 = entryPc ∧
          ([s0] : List State).getLast? = some s0⌝ -∗
        (StateInterpCore A.view DivW s0 ∗
          StopTraceEffInterpCore A.view DivW onStopFalse [s0] true eff0 (A.stateDit s0) memCap none) -∗
        |==> ⌜SafeRunTraceEffCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
          onExit (addHorizonCore onStopFalse none) [s0] eff0 s0⌝) := by
    have hexec' := hexec.trans Iris.BI.and_elim_l
    unfold ExecAtEffStrictRawCore at hexec'
    exact (((((hexec'.trans (Iris.BI.forall_elim (DiscreteVal.mk onStopFalse))).trans
      (Iris.BI.forall_elim (none : Option Nat))).trans
      (Iris.BI.forall_elim [s0])).trans (Iris.BI.forall_elim eff0)).trans
      (Iris.BI.forall_elim memCap)).trans (Iris.BI.forall_elim s0)
  have h2 :
      iprop((StateInterpCore A.view DivW s0 ∗
          StopTraceEffInterpCore A.view DivW onStopFalse [s0] true eff0 (A.stateDit s0) memCap none) ∗
        (ownFragCore A.view DivW f0 ∗ ownEffFragCore A.view DivW fEff)) ⊢
        |==> (⌜SafeRunTraceEffCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
          onExit (addHorizonCore onStopFalse none) [s0] eff0 s0⌝ :
          Iris.UPred (WorldURCore A.view DivW)) := by
    have h1' : iprop(ownFragCore A.view DivW f0 ∗ ownEffFragCore A.view DivW fEff) ⊢
        iprop((StateInterpCore A.view DivW s0 ∗
            StopTraceEffInterpCore A.view DivW onStopFalse [s0] true eff0 (A.stateDit s0) memCap none) -∗
          |==> ⌜SafeRunTraceEffCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects
            onExit (addHorizonCore onStopFalse none) [s0] eff0 s0⌝) :=
      (pure_sep_intro_l_core ⟨hrun, hpc, rfl⟩ h1).trans
        (Iris.BI.sep_symm.trans (Iris.BI.wand_elim .rfl))
    exact Iris.BI.sep_symm.trans ((Iris.BI.sep_mono h1' .rfl).trans (Iris.BI.wand_elim .rfl))
  have h3 := h2.trans bupd_pure_elim_core
  let x0 : WorldURCore A.view DivW :=
    (Iris.ORA.op (authStateCore A.view s0) (◯V f0),
      (Iris.ORA.op (authStopTraceEffCore onStopFalse [s0] true eff0 (A.stateDit s0) memCap none)
        (fragEffCore fEff),
        (Iris.UORA.unit : GhostUR)))
  have hv0 : ✓{0} x0 := by
    refine ⟨?_, ⟨?_, Iris.UORA.unit_valid.validN⟩⟩
    · exact (Iris.View.auth_one_op_frag_validN_iff (R := MachineViewRelCore A.view) (n := 0)).mpr ⟨hva, hsig, hrel⟩
    · refine (Iris.View.auth_one_op_frag_validN_iff (R := StopTraceViewRelCore State DivW) (n := 0)).mpr
        (And.intro (fun _ h => nomatch h)
          (And.intro (fun _ h => nomatch h)
            (And.intro (fun _ _ h => nomatch h) hEffRel)))
  have hop_eq :
      iprop((StateInterpCore A.view DivW s0 ∗
          StopTraceEffInterpCore A.view DivW onStopFalse [s0] true eff0 (A.stateDit s0) memCap none) ∗
        (ownFragCore A.view DivW f0 ∗ ownEffFragCore A.view DivW fEff)) = UPred.ownM x0 := by
    have hsi :
        iprop(StateInterpCore A.view DivW s0 ∗
            StopTraceEffInterpCore A.view DivW onStopFalse [s0] true eff0 (A.stateDit s0) memCap none) =
          UPred.ownM (authStateCore A.view s0,
            (authStopTraceEffCore onStopFalse [s0] true eff0 (A.stateDit s0) memCap none,
              (Iris.UORA.unit : GhostUR))) := by
      unfold StateInterpCore StateInterpOomCore StopTraceEffInterpCore stopTraceWorldCore
      rw [← (UPred.ownM_op _ _).to_eq]
      exact congrArg UPred.ownM
        (Prod.ext
          (by change Iris.ORA.op (authStateCore A.view s0) Iris.UORA.unit = authStateCore A.view s0
              rw [Iris.ORA.comm, Iris.UORA.unit_left_id])
          (Prod.ext Iris.UORA.unit_left_id Iris.UORA.unit_left_id))
    have hfr :
        iprop(ownFragCore A.view DivW f0 ∗ ownEffFragCore A.view DivW fEff) =
          UPred.ownM (◯V f0, (fragEffCore fEff, (Iris.UORA.unit : GhostUR))) := by
      unfold ownFragCore ownEffFragCore machineFragWorldCore stopTraceWorldCore
      rw [← (UPred.ownM_op _ _).to_eq]
      exact congrArg UPred.ownM
        (Prod.ext
          (by change Iris.ORA.op (◯V f0) Iris.UORA.unit = ◯V f0
              rw [Iris.ORA.comm, Iris.UORA.unit_left_id])
          (Prod.ext Iris.UORA.unit_left_id Iris.UORA.unit_left_id))
    rw [hsi, hfr, ← (UPred.ownM_op _ _).to_eq]
    exact congrArg UPred.ownM (Prod.ext rfl (Prod.ext rfl Iris.UORA.unit_left_id))
  rw [hop_eq] at h3
  have hown0 : (UPred.ownM x0) 0 ⟨x0, hv0⟩ := Iris.ORA.ordN_refl _
  exact SafeRunTraceEffCore.to_safeRunEff
    (fun _ _ h => by rcases h with h | ⟨_, h, _⟩ <;> exact nomatch h)
    (h3 0 ⟨x0, hv0⟩ hown0)

/-- Syscall-channel adequacy for `ExecAtEffRawCore` starting from any state `s0` and any
    accumulated effect prefix `eff0`, seeding `ownSyscallTraceCore (syscallTrace eff0)` with
    ignored raw/CT channels and unbounded memory credits. -/
theorem adequacy_safeRunEff_sysc_from_core {State Regs DivW : Type}
    (A : LinuxEffArch State Regs DivW)
    {onExit : ProcessOutcome → List (AsmCore.Effect DivW) → Prop}
    {s0 : State} {entryPc : BitVec 64} {f0 : MachineFragCore Regs LinuxUR}
    (eff0 : List (AsmCore.Effect DivW))
    (hrun : A.view.stateStatus s0 = .Running)
    (hpc : A.statePc s0 = entryPc)
    (hva : UserVaMappedCore A.view.vaCfg.vaLimit (A.view.stateMem s0))
    (hrel : MachineRelPropCore A.view s0 f0)
    (hexec : iprop(ownFragCore A.view DivW f0 ∗
        ownEffFragCore A.view DivW (syscInitEffFragCore (syscallTrace eff0))) ⊢
      ExecAtEffRawCore A onExit entryPc)
    (hsig : SigStateInvCore (A.view.stateOs s0)) :
    SafeRunEffCore A.view.stateStatus A.view.stateOs A.stepRel A.stepEffects onExit eff0 s0 :=
  adequacy_safeRunEff_from_core A eff0 none (syscInitEffFragCore (syscallTrace eff0))
    hrun hpc hva hrel
    ⟨trivial, trivial, rfl, trivial, (fun _ h => nomatch h), trivial, Nat.zero_le _,
      (fun h => nomatch h)⟩
    hexec hsig

/-! ## 4. Whole-Binary Effect-Traced `ElfPartialRunsTo` Bridges -/

/-- Prove `ElfPartialRunsTo` directly from `parseElf`, load existence, and a traced inductive
    invariant `Inv inputs s tr`. -/
theorem elfPartialRunsTo_of_inv_eff (L : MachineOpLaws M) {elfBytes : List (BitVec 8)}
    {img : ElfImage}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → M.State → Prop} {prog : M.Program}
    {tracePost : ProcessInputs → ProcessOutcome → List M.Effect → Prop}
    {Inv always : ProcessInputs → M.State → List M.Effect → Prop}
    (hparse : M.parseElf elfBytes = .ok img)
    (hload : ∀ inputs, pre inputs → ∃ s0, M.loadState img inputs = .ok s0 ∧ Inv inputs s0 [])
    (hstep : ∀ inputs s tr s', pre inputs → Inv inputs s tr → M.Step prog s s' →
      Inv inputs s' (tr ++ L.stepEffects prog s s'))
    (halw : ∀ inputs s tr, pre inputs → Inv inputs s tr → always inputs s tr)
    (hsafe : ∀ inputs s tr, pre inputs → Inv inputs s tr →
      (∃ out, ProcessTerminatedOutcome M s out ∧ post inputs out ∧ tracePost inputs out tr) ∨
      (M.statusOf s = .OutOfMemory ∧ oom inputs s) ∨
      (M.statusOf s = .Running ∧ ∃ s', M.Step prog s s')) :
    ElfPartialRunsTo M elfBytes pre post oom prog tracePost always := by
  refine ⟨img, hparse, fun inputs hpre => ?_⟩
  obtain ⟨s0, hld, h0⟩ := hload inputs hpre
  exact ⟨s0, hld, processPartialRunsTo_of_inv_eff L h0 (hstep inputs · · · hpre)
    (halw inputs · · hpre) (hsafe inputs · · hpre)⟩

/-- Whole-binary `processPartialRunsTo_and_inv_eff`: add a trace-dependent `always` to an
    `ElfPartialRunsTo` proof from a traced inductive invariant `Inv inputs` holding at every
    loaded initial state with the empty trace. -/
theorem elfPartialRunsTo_and_inv_eff (L : MachineOpLaws M) {elfBytes : List (BitVec 8)}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → M.State → Prop} {prog : M.Program}
    {tracePost : ProcessInputs → ProcessOutcome → List M.Effect → Prop}
    {always₀ Inv always : ProcessInputs → M.State → List M.Effect → Prop}
    (h : ElfPartialRunsTo M elfBytes pre post oom prog tracePost always₀)
    (h0 : ∀ img inputs s0, M.parseElf elfBytes = .ok img → pre inputs →
      M.loadState img inputs = .ok s0 → Inv inputs s0 [])
    (hstep : ∀ inputs s tr s', Inv inputs s tr → M.Step prog s s' →
      Inv inputs s' (tr ++ L.stepEffects prog s s'))
    (himp : ∀ inputs s tr, Inv inputs s tr → always inputs s tr) :
    ElfPartialRunsTo M elfBytes pre post oom prog tracePost always := by
  obtain ⟨img, hparse, hrun⟩ := h
  refine ⟨img, hparse, fun inputs hpre => ?_⟩
  obtain ⟨s0, hload, hpart⟩ := hrun inputs hpre
  exact ⟨s0, hload, processPartialRunsTo_and_inv_eff L hpart (h0 img inputs s0 hparse hpre hload)
    (hstep inputs) (himp inputs)⟩

/-- Whole-binary `processPartialRunsTo_and_responsive_eff`: add effect-traced `Responsive` at
    every reachable `(s, tr)` to an `ElfPartialRunsTo` proof. -/
theorem elfPartialRunsTo_and_responsive_eff (L : MachineOpLaws M) {elfBytes : List (BitVec 8)}
    {pre : ProcessInputs → Prop} {post : ProcessInputs → ProcessOutcome → Prop}
    {oom : ProcessInputs → M.State → Prop} {prog : M.Program}
    {tracePost : ProcessInputs → ProcessOutcome → List M.Effect → Prop}
    {always₀ Inv : ProcessInputs → M.State → List M.Effect → Prop} {Request : Type}
    {requestReady : M.State → List M.Effect → Request → Prop}
    {requestHandled : M.State → List M.Effect → Request → M.State → List M.Effect → Prop}
    (h : ElfPartialRunsTo M elfBytes pre post oom prog tracePost always₀)
    (h0 : ∀ img inputs s0, M.parseElf elfBytes = .ok img → pre inputs →
      M.loadState img inputs = .ok s0 → Inv inputs s0 [])
    (hstep : ∀ inputs s tr s', Inv inputs s tr → M.Step prog s s' →
      Inv inputs s' (tr ++ L.stepEffects prog s s'))
    (hresp : ∀ inputs s tr, Inv inputs s tr → ∀ req, requestReady s tr req →
      M.StepReachesTrace prog (fun s' delta => requestHandled s tr req s' (tr ++ delta)) s []) :
    ElfPartialRunsTo M elfBytes pre post oom prog tracePost
      (fun _ => Responsive M prog requestReady requestHandled) := by
  obtain ⟨img, hparse, hrun⟩ := h
  refine ⟨img, hparse, fun inputs hpre => ?_⟩
  obtain ⟨s0, hload, hpart⟩ := hrun inputs hpre
  exact ⟨s0, hload, processPartialRunsTo_and_responsive_eff L hpart
    (h0 img inputs s0 hparse hpre hload) (hstep inputs) (hresp inputs)⟩

end AtomSep
