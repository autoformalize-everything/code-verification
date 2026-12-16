/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Equivalence.Spec.Refinement
import Equivalence.Proofs.UnaryInRel

/-!
# Generic Interactive Whole-Binary Equivalence Adequacy (`Equivalence.Proofs.InteractiveEquiv`)

- **Layer / Role**: Untrusted proof infrastructure (`Role::Proof`, zero TCB cost).
- **Purpose**: Reusable model-mediated adequacy and algebraic properties for interactive channel
  refinement and [`Equivalence.ElfInteractiveRefines`](../Spec/Refinement.lean), supporting both
  terminating and diverging interactive runs:
  - `channelTrace`, `loadStateQueued`, `ElfInteractiveEquiv`: untrusted
    channel-observer equivalence helpers used by model-mediated proofs and `InteractiveCatEquiv`.
  - `InteractiveModel`: expected observable `(exitCode, signal, fsEntries, unreadStdin, channels)`
    of a terminating CLI run on `(inputs, stdinChunks)`.
  - `InteractiveBehavior`: sum type `.terminates m | .diverges chunks` with cumulative diverging
    prefix `divPrefix chunks n := (List.range n).flatMap chunks`.
  - `ElfRefinesInteractive` / `ElfRefinesInteractiveBehavior`: single-binary refinement against an
    `InteractiveModel` or `InteractiveBehavior`, enabling independent per-binary proofs (e.g., C
    vs Rust) to compose with zero cross-binary lockstep via `elfInteractiveEquiv_of_refinesBehavior`
    and `elfInteractiveEquiv_of_refines`.
  - Operational trace monotonicity (`step_pureMem_trace_prefix`, `steps_trace_prefix`,
    `steps_channelTrace_prefix`).
  - Channel projection & homomorphism lemmas (`channelTrace_append`,
    `channelTrace_prefix_of_prefix`, `channelTrace_ofStdinBytes`, `channelTrace_ofStdoutBytes`,
    `channelTrace_ofStderrBytes`, `channelStdoutBytes_channelTrace`,
    `channelStderrBytes_channelTrace`, `traceStreamBytes_eq_of_channelTrace_eq`).
  - Symmetry (`elfInteractiveEquiv_symm`).
-/

set_option autoImplicit false

public section

namespace Equivalence

open Arm64 Arm64.Process

/-- Project an OS `TraceEvent` log onto its individual-byte visible-channel `ChannelEvent` trace,
    suppressing all non-stdio / filesystem / startup events (`writeByte (.fd _)`, `fileChanged`). -/
@[expose] public def channelTrace (tr : List TraceEvent) : List ChannelEvent :=
  tr.filterMap fun
    | .readStdinByte b     => some (.stdinByte b)
    | .writeByte .stdout b => some (.stdoutByte b)
    | .writeByte .stderr b => some (.stderrByte b)
    | .writeByte (.fd _) _ => none
    | .fileChanged _       => none

/-- Load an ELF image with interactive `stdin` arrival chunks `stdinChunks`:
    chunk `0` populates `fs.stdin` and remaining chunks populate `fs.stdinQueue`. -/
@[expose] public def loadStateQueued (img : ElfImage) (inputs : ProcessInputs)
    (stdinChunks : List (List (BitVec 8))) : Except String State :=
  match img.loadState { inputs with stdin := stdinChunks.headD [] } with
  | .error e => .error e
  | .ok s0 =>
    .ok { s0 with
      os := s0.os.setFs { s0.os.fs with stdinQueue := stdinChunks.drop 1 } }

/-- Untrusted symmetric channel-observer interactive equivalence helper over `(inputs, stdinChunks)`. -/
@[expose] public def ElfInteractiveEquiv
    (elfA elfB : List (BitVec 8))
    (pre : ProcessInputs → List (List (BitVec 8)) → Prop)
    (prog : Program := Program.pureMem)
    (oom : ProcessInputs → List (List (BitVec 8)) → State → Prop := fun _ _ _ => False) : Prop :=
  ∃ imgA imgB,
    ElfImage.parse elfA = .ok imgA ∧
    ElfImage.parse elfB = .ok imgB ∧
    ∀ inputs stdinChunks, pre inputs stdinChunks →
      ∃ s0A s0B,
        loadStateQueued imgA inputs stdinChunks = .ok s0A ∧
        loadStateQueued imgB inputs stdinChunks = .ok s0B ∧
        ProcessPartialRunsTo prog s0A (fun _ => True) (oom inputs stdinChunks) ∧
        ProcessPartialRunsTo prog s0B (fun _ => True) (oom inputs stdinChunks) ∧
        ((∀ sA, Steps prog s0A sA → sA.status ≠ .OutOfMemory) →
         (∀ sB, Steps prog s0B sB → sB.status ≠ .OutOfMemory) →
          (ProcessRunsTo prog s0A (fun _ => True) ↔ ProcessRunsTo prog s0B (fun _ => True)) ∧
          (∀ sA, Steps prog s0A sA →
            ∃ sB, Steps prog s0B sB ∧ channelTrace sA.trace <+: channelTrace sB.trace) ∧
          (∀ sB, Steps prog s0B sB →
            ∃ sA, Steps prog s0A sA ∧ channelTrace sB.trace <+: channelTrace sA.trace) ∧
          (∀ sfA outA sfB outB,
            Steps prog s0A sfA → ProcessTerminatedOutcome sfA outA →
            Steps prog s0B sfB → ProcessTerminatedOutcome sfB outB →
            outA.exitCode = outB.exitCode ∧
            outA.signal = outB.signal ∧
            outA.fs.entries = outB.fs.entries ∧
            sfA.os.fs.unreadStdin = sfB.os.fs.unreadStdin ∧
            channelTrace sfA.trace = channelTrace sfB.trace))

/-- Expected observable outcome and individual-byte visible-channel trace of a deterministic
    terminating CLI run. -/
public structure InteractiveModel where
  exitCode    : BitVec 64
  signal      : Option Nat := none
  fsEntries   : FsPath → Option FsEntry
  unreadStdin : List (BitVec 8)
  channels    : List ChannelEvent

/-- Observable interactive behavior of a deterministic CLI run on `(inputs, stdinChunks)`:
    either terminates with observable outcome `m`, or diverges safely while emitting visible
    channel chunks `chunks 0`, `chunks 1`, ... along its infinite execution. -/
public inductive InteractiveBehavior where
  | terminates (m : InteractiveModel)
  | diverges (chunks : Nat → List ChannelEvent)

/-- Cumulative visible-channel prefix emitted after `n` iterations of a diverging run:
    `(List.range n).flatMap chunks`, which is automatically prefix-monotone in `n`. -/
@[expose] public def divPrefix (chunks : Nat → List ChannelEvent) (n : Nat) : List ChannelEvent :=
  (List.range n).flatMap chunks

public theorem divPrefix_zero (chunks : Nat → List ChannelEvent) :
    divPrefix chunks 0 = [] := rfl

public theorem divPrefix_succ (chunks : Nat → List ChannelEvent) (n : Nat) :
    divPrefix chunks (n + 1) = divPrefix chunks n ++ chunks n := by
  unfold divPrefix
  rw [List.range_succ, List.flatMap_append]
  simp

public theorem divPrefix_mono (chunks : Nat → List ChannelEvent) {m n : Nat} (h : m ≤ n) :
    divPrefix chunks m <+: divPrefix chunks n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction k with
  | zero => exact List.prefix_refl _
  | succ k ih =>
    rw [← Nat.add_assoc, divPrefix_succ]
    exact ih.trans (List.prefix_append _ _)

/-- Single-binary whole-process interactive refinement for terminating runs: `elf` parses via
    `ElfImage.parse`, and on every `(inputs, stdinChunks)` satisfying `pre inputs stdinChunks`,
    loads cleanly and terminates safely under `prog` with exact observable exit state, final
    filesystem, remaining `unreadStdin`, and individual-byte `channelTrace` matching
    `model inputs stdinChunks`. -/
@[expose] public def ElfRefinesInteractive
    (elf : List (BitVec 8))
    (pre : ProcessInputs → List (List (BitVec 8)) → Prop)
    (model : ProcessInputs → List (List (BitVec 8)) → InteractiveModel)
    (prog : Program := Program.pureMem) : Prop :=
  ∃ img,
    ElfImage.parse elf = .ok img ∧
    ∀ inputs stdinChunks, pre inputs stdinChunks →
      ∃ s0,
        loadStateQueued img inputs stdinChunks = .ok s0 ∧
        ProcessRunsTo prog s0 (fun _ => True) ∧
        ∀ sf out,
          Steps prog s0 sf → ProcessTerminatedOutcome sf out →
          out.exitCode = (model inputs stdinChunks).exitCode ∧
          out.signal = (model inputs stdinChunks).signal ∧
          out.fs.entries = (model inputs stdinChunks).fsEntries ∧
          sf.os.fs.unreadStdin = (model inputs stdinChunks).unreadStdin ∧
          channelTrace sf.trace = (model inputs stdinChunks).channels

/-- Single-binary whole-process interactive refinement supporting both terminating and diverging
    runs against a shared `InteractiveBehavior` specification, parameterized by allowed `.OutOfMemory`
    predicate `oom` (default `fun _ _ _ => False`). -/
@[expose] public def ElfRefinesInteractiveBehavior
    (elf : List (BitVec 8))
    (pre : ProcessInputs → List (List (BitVec 8)) → Prop)
    (beh : ProcessInputs → List (List (BitVec 8)) → InteractiveBehavior)
    (prog : Program := Program.pureMem)
    (oom : ProcessInputs → List (List (BitVec 8)) → State → Prop := fun _ _ _ => False) : Prop :=
  ∃ img,
    ElfImage.parse elf = .ok img ∧
    ∀ inputs stdinChunks, pre inputs stdinChunks →
      ∃ s0,
        loadStateQueued img inputs stdinChunks = .ok s0 ∧
        ProcessPartialRunsTo prog s0 (fun _ => True) (oom inputs stdinChunks) ∧
        ((∀ s, Steps prog s0 s → s.status ≠ .OutOfMemory) →
          match beh inputs stdinChunks with
          | .terminates m =>
            ProcessRunsTo prog s0 (fun _ => True) ∧
            ∀ sf out,
              Steps prog s0 sf → ProcessTerminatedOutcome sf out →
              out.exitCode = m.exitCode ∧
              out.signal = m.signal ∧
              out.fs.entries = m.fsEntries ∧
              sf.os.fs.unreadStdin = m.unreadStdin ∧
              channelTrace sf.trace = m.channels
          | .diverges chunks =>
            (∀ sf, Steps prog s0 sf → sf.status = .Running) ∧
            (∀ s, Steps prog s0 s → ∃ n, channelTrace s.trace <+: divPrefix chunks n) ∧
            (∀ n, ∃ s, Steps prog s0 s ∧ divPrefix chunks n <+: channelTrace s.trace))

/-- Extract all `stdin` bytes from a `ChannelEvent` trace. -/
@[expose] public def channelStdinBytes (cs : List ChannelEvent) : List (BitVec 8) :=
  cs.filterMap fun
    | .stdinByte b => some b
    | _ => none

/-- Extract all `stdout` bytes from a `ChannelEvent` trace. -/
@[expose] public def channelStdoutBytes (cs : List ChannelEvent) : List (BitVec 8) :=
  cs.filterMap fun
    | .stdoutByte b => some b
    | _ => none

/-- Extract all `stderr` bytes from a `ChannelEvent` trace. -/
@[expose] public def channelStderrBytes (cs : List ChannelEvent) : List (BitVec 8) :=
  cs.filterMap fun
    | .stderrByte b => some b
    | _ => none

/-- `channelTrace` distributes over trace concatenation. -/
public theorem channelTrace_append (tr₁ tr₂ : List TraceEvent) :
    channelTrace (tr₁ ++ tr₂) = channelTrace tr₁ ++ channelTrace tr₂ := by
  unfold channelTrace
  exact List.filterMap_append

/-- `channelTrace` preserves list prefixes. -/
public theorem channelTrace_prefix_of_prefix {tr₁ tr₂ : List TraceEvent}
    (h : tr₁ <+: tr₂) : channelTrace tr₁ <+: channelTrace tr₂ := by
  rcases h with ⟨suf, rfl⟩
  rw [channelTrace_append]
  exact List.prefix_append _ _

/-- `channelTrace` on `TraceEvent.ofStdinBytes bs` produces `bs.map .stdinByte`. -/
public theorem channelTrace_ofStdinBytes (bs : List (BitVec 8)) :
    channelTrace (TraceEvent.ofStdinBytes bs) = bs.map .stdinByte := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    unfold channelTrace TraceEvent.ofStdinBytes at ih ⊢
    simp [ih]

/-- `channelTrace` on `TraceEvent.ofBytes .stdout bs` produces `bs.map .stdoutByte`. -/
public theorem channelTrace_ofStdoutBytes (bs : List (BitVec 8)) :
    channelTrace (TraceEvent.ofBytes .stdout bs) = bs.map .stdoutByte := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    unfold channelTrace TraceEvent.ofBytes at ih ⊢
    simp [ih]

/-- `channelTrace` on `TraceEvent.ofBytes .stderr bs` produces `bs.map .stderrByte`. -/
public theorem channelTrace_ofStderrBytes (bs : List (BitVec 8)) :
    channelTrace (TraceEvent.ofBytes .stderr bs) = bs.map .stderrByte := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    unfold channelTrace TraceEvent.ofBytes at ih ⊢
    simp [ih]

/-- `channelTrace` suppresses non-stdio descriptor writes (`OutputStream.fd n`). -/
public theorem channelTrace_ofFdBytes (fd : BitVec 64) (bs : List (BitVec 8)) :
    channelTrace (TraceEvent.ofBytes (.fd fd) bs) = [] := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    unfold channelTrace TraceEvent.ofBytes at ih ⊢
    simp [ih]

/-- `channelStdoutBytes (channelTrace tr)` recovers the exact `stdout` byte stream. -/
public theorem channelStdoutBytes_channelTrace (tr : List TraceEvent) :
    channelStdoutBytes (channelTrace tr) = ProcessOutcome.traceStreamBytes .stdout tr := by
  induction tr with
  | nil => rfl
  | cons ev rest ih =>
    unfold channelStdoutBytes channelTrace ProcessOutcome.traceStreamBytes at ih ⊢
    cases ev with
    | readStdinByte _ => exact ih
    | fileChanged _ => exact ih
    | writeByte s b =>
      cases s with
      | stdout =>
        change b :: _ = b :: _
        exact congrArg (b :: ·) ih
      | stderr => exact ih
      | fd _ => exact ih

/-- `channelStderrBytes (channelTrace tr)` recovers the exact `stderr` byte stream. -/
public theorem channelStderrBytes_channelTrace (tr : List TraceEvent) :
    channelStderrBytes (channelTrace tr) = ProcessOutcome.traceStreamBytes .stderr tr := by
  induction tr with
  | nil => rfl
  | cons ev rest ih =>
    unfold channelStderrBytes channelTrace ProcessOutcome.traceStreamBytes at ih ⊢
    cases ev with
    | readStdinByte _ => exact ih
    | fileChanged _ => exact ih
    | writeByte s b =>
      cases s with
      | stdout => exact ih
      | stderr =>
        change b :: _ = b :: _
        exact congrArg (b :: ·) ih
      | fd _ => exact ih

/-- Equal `channelTrace`s imply identical total `stdout` and `stderr` byte streams. -/
public theorem traceStreamBytes_eq_of_channelTrace_eq {trA trB : List TraceEvent}
    (h : channelTrace trA = channelTrace trB) :
    ProcessOutcome.traceStreamBytes .stdout trA = ProcessOutcome.traceStreamBytes .stdout trB ∧
    ProcessOutcome.traceStreamBytes .stderr trA = ProcessOutcome.traceStreamBytes .stderr trB := by
  constructor
  · rw [← channelStdoutBytes_channelTrace, ← channelStdoutBytes_channelTrace, h]
  · rw [← channelStderrBytes_channelTrace, ← channelStderrBytes_channelTrace, h]

/-! ## Operational Trace Monotonicity under `Program.pureMem` -/

/-- Single-step execution under `Program.pureMem` extends `s.trace` monotonically. -/
public theorem step_pureMem_trace_prefix {s₁ s₂ : State} (h : Step Program.pureMem s₁ s₂) :
    s₁.trace <+: s₂.trace :=
  Equivalence.Proofs.traceMonotone_pureMem s₁ s₂ h

/-- Multi-step execution under `Program.pureMem` extends `s.trace` monotonically. -/
public theorem steps_trace_prefix {s₁ s₂ : State} (h : Steps Program.pureMem s₁ s₂) :
    s₁.trace <+: s₂.trace := by
  induction h with
  | refl _ => exact List.prefix_refl _
  | step h1 _ ih => exact (step_pureMem_trace_prefix h1).trans ih

/-- Multi-step execution under `Program.pureMem` extends `channelTrace s.trace` monotonically. -/
public theorem steps_channelTrace_prefix {s₁ s₂ : State} (h : Steps Program.pureMem s₁ s₂) :
    channelTrace s₁.trace <+: channelTrace s₂.trace :=
  channelTrace_prefix_of_prefix (steps_trace_prefix h)

/-! ## Process Execution Helpers & Model-Mediated Adequacy -/

private theorem steps_trans {prog : Program} {s₁ s₂ s₃ : State}
    (h1 : Steps prog s₁ s₂) (h2 : Steps prog s₂ s₃) : Steps prog s₁ s₃ := by
  induction h1 with
  | refl _ => exact h2
  | step hs _ ih => exact Steps.step hs (ih h2)

private theorem steps_to_stepsTrace {prog : Program} {s₁ s₂ : State}
    (h : Steps prog s₁ s₂) : ∃ tr, StepsTrace prog s₁ s₂ tr := by
  induction h with
  | refl s => exact ⟨[], StepsTrace.refl s⟩
  | step h1 _ ih =>
    obtain ⟨tr, htr⟩ := ih
    exact ⟨_, StepsTrace.step h1 htr⟩

private theorem stepsTrace_to_steps {prog : Program} {s₁ s₂ : State} {tr : List Effect}
    (h : StepsTrace prog s₁ s₂ tr) : Steps prog s₁ s₂ := by
  induction h with
  | refl s => exact Steps.refl s
  | step h1 _ ih => exact Steps.step h1 ih

private theorem step_running {prog : Program} {s s' : State}
    (h : Step prog s s') : s.status = .Running := by
  cases h <;> assumption

private theorem stepsTrace_of_not_running {prog : Program} {s s' : State} {tr : List Effect}
    (h : StepsTrace prog s s' tr) (hnr : s.status ≠ .Running) : s' = s ∧ tr = [] := by
  cases h with
  | refl => exact ⟨rfl, rfl⟩
  | step h1 _ => exact False.elim (hnr (step_running h1))

private theorem stepReachesTrace_stepsTrace_inv {prog : Program}
    {done : State → List Effect → Prop}
    (hdone_nr : ∀ u tr, done u tr → u.status ≠ .Running)
    {s s' : State} {tr0 tr1 : List Effect}
    (hr : StepReachesTrace prog done s tr0)
    (hs : StepsTrace prog s s' tr1) :
    StepReachesTrace prog done s' (tr0 ++ tr1) := by
  induction hr generalizing s' tr1 with
  | here hdone =>
    obtain ⟨rfl, rfl⟩ := stepsTrace_of_not_running hs (hdone_nr _ _ hdone)
    simpa using StepReachesTrace.here hdone
  | step hrun hprog hnext ih =>
    cases hs with
    | refl =>
      simpa using StepReachesTrace.step hrun hprog hnext
    | step h1 hrest =>
      have hsub := ih _ h1 hrest
      simpa [List.append_assoc] using hsub

private theorem stepReachesTrace_exits {prog : Program}
    {done : State → List Effect → Prop} {s : State} {tr0 : List Effect}
    (hr : StepReachesTrace prog done s tr0) :
    ∃ sf tr1, StepsTrace prog s sf tr1 ∧ done sf (tr0 ++ tr1) := by
  induction hr with
  | here hdone => exact ⟨_, [], StepsTrace.refl _, by simpa using hdone⟩
  | step _ hprog _ ih =>
    obtain ⟨s', hstep⟩ := hprog
    obtain ⟨sf, tr1, hrest, hdone⟩ := ih s' hstep
    exact ⟨sf, _, StepsTrace.step hstep hrest, by simpa [List.append_assoc] using hdone⟩

private theorem terminated_not_running {sf : State} {out : ProcessOutcome}
    (h : ProcessTerminatedOutcome sf out) : sf.status ≠ .Running := by
  rcases h with ⟨_, hst, _⟩ | ⟨_, hst, _⟩ <;>
    (change sf.status = _ at hst; rw [hst]; intro hc; cases hc)

public theorem processRunsTo_to_partial {prog : Program} {s0 : State}
    (h : ProcessRunsTo prog s0 (fun _ => True)) :
    ProcessPartialRunsTo prog s0 (fun _ => True) := by
  intro s' tr hst
  refine ⟨trivial, ?_⟩
  have hr' : StepReachesTrace prog (fun sf _ =>
      (∃ out, ProcessTerminatedOutcome sf out ∧ True ∧ True) ∨
      (sf.status = .OutOfMemory ∧ False)) s' ([] ++ tr) :=
    stepReachesTrace_stepsTrace_inv
      (fun u _ hd => by
        rcases hd with ⟨out, hterm, _⟩ | ⟨_, hf⟩
        · exact terminated_not_running hterm
        · exact False.elim hf)
      h hst
  cases hr' with
  | here hd =>
    rcases hd with ⟨out, hterm, _, _⟩ | ⟨_, hf⟩
    · exact Or.inl ⟨out, hterm, trivial, trivial⟩
    · exact False.elim hf
  | step hrun hprog _ =>
    exact Or.inr (Or.inr ⟨hrun, hprog⟩)

/-- Monotonicity of `ProcessPartialRunsTo` in its allowed-OOM predicate `oom`. -/
public theorem processPartialRunsTo_mono_oom {prog : Program} {s0 : State}
    {post : ProcessOutcome → Prop} {oom₁ oom₂ : State → Prop}
    (himp : ∀ s, oom₁ s → oom₂ s)
    (h : ProcessPartialRunsTo prog s0 post oom₁) :
    ProcessPartialRunsTo prog s0 post oom₂ := by
  intro s' tr hst
  refine ⟨trivial, ?_⟩
  rcases (h s' tr hst).2 with hterm | ⟨hoom, ho1⟩ | hrun
  · exact Or.inl hterm
  · exact Or.inr (Or.inl ⟨hoom, himp s' ho1⟩)
  · exact Or.inr (Or.inr hrun)

/-- Embed terminating-only `ElfRefinesInteractive` into `ElfRefinesInteractiveBehavior`. -/
public theorem elfRefinesInteractiveBehavior_of_refines
    {elf : List (BitVec 8)}
    {pre : ProcessInputs → List (List (BitVec 8)) → Prop}
    {model : ProcessInputs → List (List (BitVec 8)) → InteractiveModel}
    {prog : Program}
    (h : ElfRefinesInteractive elf pre model prog) :
    ElfRefinesInteractiveBehavior elf pre (fun i c => .terminates (model i c)) prog := by
  rcases h with ⟨img, hparse, hrun⟩
  refine ⟨img, hparse, fun inputs stdinChunks hpre => ?_⟩
  obtain ⟨s0, hload, hsafe, hout⟩ := hrun inputs stdinChunks hpre
  exact ⟨s0, hload, processRunsTo_to_partial hsafe, fun _ => ⟨hsafe, hout⟩⟩

/-- Weaken the allowed-OOM predicate of `ElfRefinesInteractiveBehavior`. -/
public theorem elfRefinesInteractiveBehavior_weaken_oom
    {elf : List (BitVec 8)}
    {pre : ProcessInputs → List (List (BitVec 8)) → Prop}
    {beh : ProcessInputs → List (List (BitVec 8)) → InteractiveBehavior}
    {prog : Program}
    {oom₁ oom₂ : ProcessInputs → List (List (BitVec 8)) → State → Prop}
    (himp : ∀ inputs stdinChunks s, pre inputs stdinChunks →
      oom₁ inputs stdinChunks s → oom₂ inputs stdinChunks s)
    (h : ElfRefinesInteractiveBehavior elf pre beh prog oom₁) :
    ElfRefinesInteractiveBehavior elf pre beh prog oom₂ := by
  rcases h with ⟨img, hparse, hrun⟩
  refine ⟨img, hparse, fun inputs stdinChunks hpre => ?_⟩
  obtain ⟨s0, hload, hpart, hbeh⟩ := hrun inputs stdinChunks hpre
  exact ⟨s0, hload, processPartialRunsTo_mono_oom (himp inputs stdinChunks · hpre) hpart, hbeh⟩

/-- Weaken the allowed-OOM predicate of `ElfInteractiveEquiv`. -/
public theorem elfInteractiveEquiv_weaken_oom
    {elfA elfB : List (BitVec 8)}
    {pre : ProcessInputs → List (List (BitVec 8)) → Prop}
    {prog : Program}
    {oom₁ oom₂ : ProcessInputs → List (List (BitVec 8)) → State → Prop}
    (himp : ∀ inputs stdinChunks s, pre inputs stdinChunks →
      oom₁ inputs stdinChunks s → oom₂ inputs stdinChunks s)
    (h : ElfInteractiveEquiv elfA elfB pre prog oom₁) :
    ElfInteractiveEquiv elfA elfB pre prog oom₂ := by
  rcases h with ⟨imgA, imgB, hparseA, hparseB, hrun⟩
  refine ⟨imgA, imgB, hparseA, hparseB, fun inputs stdinChunks hpre => ?_⟩
  obtain ⟨s0A, s0B, hloadA, hloadB, hpartA, hpartB, heq⟩ := hrun inputs stdinChunks hpre
  exact ⟨s0A, s0B, hloadA, hloadB,
    processPartialRunsTo_mono_oom (himp inputs stdinChunks · hpre) hpartA,
    processPartialRunsTo_mono_oom (himp inputs stdinChunks · hpre) hpartB,
    heq⟩

private theorem processRunsTo_reaches_terminated_from {prog : Program} {s0 s : State}
    (h : ProcessRunsTo prog s0 (fun _ => True)) (hs : Steps prog s0 s) :
    ∃ sf out, Steps prog s sf ∧ ProcessTerminatedOutcome sf out := by
  obtain ⟨tr1, hst1⟩ := steps_to_stepsTrace hs
  have hr' := stepReachesTrace_stepsTrace_inv
    (fun u _ hd => by
      rcases hd with ⟨out, hterm, _⟩ | ⟨_, hf⟩
      · exact terminated_not_running hterm
      · exact False.elim hf)
    h hst1
  obtain ⟨sf, tr2, hst2, hd⟩ := stepReachesTrace_exits hr'
  rcases hd with ⟨out, hterm, _, _⟩ | ⟨_, hf⟩
  · exact ⟨sf, out, stepsTrace_to_steps hst2, hterm⟩
  · exact False.elim hf

private theorem not_processRunsTo_of_always_running {prog : Program} {s0 : State}
    (hdiv : ∀ sf, Steps prog s0 sf → sf.status = .Running) :
    ¬ ProcessRunsTo prog s0 (fun _ => True) := by
  intro hruns
  obtain ⟨sf, out, hsteps, hterm⟩ := processRunsTo_reaches_terminated_from hruns (Steps.refl s0)
  exact terminated_not_running hterm (hdiv sf hsteps)

/-- Generalized model-mediated equivalence composition for any `prog` whose `Step prog` extends
    `channelTrace` monotonically and any allowed-OOM predicate `oom`: if `elfA` and `elfB`
    independently refine the same `InteractiveBehavior` (terminating or diverging), then
    `ElfInteractiveEquiv elfA elfB pre prog oom` holds with zero cross-binary lockstep simulation. -/
public theorem elfInteractiveEquiv_of_refinesBehavior_with_mono
    {elfA elfB : List (BitVec 8)}
    {pre : ProcessInputs → List (List (BitVec 8)) → Prop}
    {beh : ProcessInputs → List (List (BitVec 8)) → InteractiveBehavior}
    {prog : Program}
    {oom : ProcessInputs → List (List (BitVec 8)) → State → Prop}
    (hmono : ∀ s₁ s₂, Step prog s₁ s₂ → channelTrace s₁.trace <+: channelTrace s₂.trace)
    (hA : ElfRefinesInteractiveBehavior elfA pre beh prog oom)
    (hB : ElfRefinesInteractiveBehavior elfB pre beh prog oom) :
    ElfInteractiveEquiv elfA elfB pre prog oom := by
  have hstepsMono : ∀ {s₁ s₂}, Steps prog s₁ s₂ →
      channelTrace s₁.trace <+: channelTrace s₂.trace := by
    intro s₁ s₂ hs
    induction hs with
    | refl _ => exact List.prefix_refl _
    | step h1 _ ih => exact (hmono _ _ h1).trans ih
  rcases hA with ⟨imgA, hparseA, hrunA⟩
  rcases hB with ⟨imgB, hparseB, hrunB⟩
  refine ⟨imgA, imgB, hparseA, hparseB, fun inputs stdinChunks hpre => ?_⟩
  obtain ⟨s0A, hloadA, hpartA, hbehA⟩ := hrunA inputs stdinChunks hpre
  obtain ⟨s0B, hloadB, hpartB, hbehB⟩ := hrunB inputs stdinChunks hpre
  refine ⟨s0A, s0B, hloadA, hloadB, hpartA, hpartB, fun hnoOomA hnoOomB => ?_⟩
  have hbehA' := hbehA hnoOomA
  have hbehB' := hbehB hnoOomB
  cases hcase : beh inputs stdinChunks with
  | terminates m =>
    rw [hcase] at hbehA' hbehB'
    obtain ⟨hsafeA, houtA⟩ := hbehA'
    obtain ⟨hsafeB, houtB⟩ := hbehB'
    refine ⟨⟨fun _ => hsafeB, fun _ => hsafeA⟩, ?_, ?_, ?_⟩
    · intro sA hstA
      obtain ⟨sfA, outA, hrestA, htermA⟩ := processRunsTo_reaches_terminated_from hsafeA hstA
      obtain ⟨sfB, outB, hstB, htermB⟩ :=
        processRunsTo_reaches_terminated_from hsafeB (Steps.refl s0B)
      have hcA := (houtA sfA outA (steps_trans hstA hrestA) htermA).2.2.2.2
      have hcB := (houtB sfB outB hstB htermB).2.2.2.2
      refine ⟨sfB, hstB, ?_⟩
      rw [hcB, ← hcA]
      exact hstepsMono hrestA
    · intro sB hstB
      obtain ⟨sfB, outB, hrestB, htermB⟩ := processRunsTo_reaches_terminated_from hsafeB hstB
      obtain ⟨sfA, outA, hstA, htermA⟩ :=
        processRunsTo_reaches_terminated_from hsafeA (Steps.refl s0A)
      have hcA := (houtA sfA outA hstA htermA).2.2.2.2
      have hcB := (houtB sfB outB (steps_trans hstB hrestB) htermB).2.2.2.2
      refine ⟨sfA, hstA, ?_⟩
      rw [hcA, ← hcB]
      exact hstepsMono hrestB
    · intro sfA outA sfB outB hstepsA htermA hstepsB htermB
      obtain ⟨heA, hsA, hfA, huA, hcA⟩ := houtA sfA outA hstepsA htermA
      obtain ⟨heB, hsB, hfB, huB, hcB⟩ := houtB sfB outB hstepsB htermB
      exact ⟨heA.trans heB.symm, hsA.trans hsB.symm, hfA.trans hfB.symm,
        huA.trans huB.symm, hcA.trans hcB.symm⟩
  | diverges chunks =>
    rw [hcase] at hbehA' hbehB'
    obtain ⟨hdivA, hsoundA, hprogA⟩ := hbehA'
    obtain ⟨hdivB, hsoundB, hprogB⟩ := hbehB'
    refine ⟨⟨fun h => False.elim (not_processRunsTo_of_always_running hdivA h),
             fun h => False.elim (not_processRunsTo_of_always_running hdivB h)⟩,
      ?_, ?_, ?_⟩
    · intro sA hstA
      obtain ⟨n, hprefA⟩ := hsoundA sA hstA
      obtain ⟨sB, hstB, hprefB⟩ := hprogB n
      exact ⟨sB, hstB, hprefA.trans hprefB⟩
    · intro sB hstB
      obtain ⟨n, hprefB⟩ := hsoundB sB hstB
      obtain ⟨sA, hstA, hprefA⟩ := hprogA n
      exact ⟨sA, hstA, hprefB.trans hprefA⟩
    · intro sfA outA _ _ hstepsA htermA _ _
      exact False.elim (terminated_not_running htermA (hdivA sfA hstepsA))

/-- Model-mediated equivalence composition under `Program.pureMem` (polymorphic in `oom`): if `elfA`
    and `elfB` independently refine the same `InteractiveBehavior` (terminating or diverging), then
    `ElfInteractiveEquiv elfA elfB pre Program.pureMem oom` holds with zero cross-binary lockstep
    simulation. -/
public theorem elfInteractiveEquiv_of_refinesBehavior
    {elfA elfB : List (BitVec 8)}
    {pre : ProcessInputs → List (List (BitVec 8)) → Prop}
    {beh : ProcessInputs → List (List (BitVec 8)) → InteractiveBehavior}
    {oom : ProcessInputs → List (List (BitVec 8)) → State → Prop}
    (hA : ElfRefinesInteractiveBehavior elfA pre beh Program.pureMem oom)
    (hB : ElfRefinesInteractiveBehavior elfB pre beh Program.pureMem oom) :
    ElfInteractiveEquiv elfA elfB pre Program.pureMem oom :=
  elfInteractiveEquiv_of_refinesBehavior_with_mono
    (fun _ _ h => channelTrace_prefix_of_prefix (step_pureMem_trace_prefix h)) hA hB

/-- Model-mediated equivalence composition for terminating runs under `Program.pureMem`:
    1-line corollary of `elfInteractiveEquiv_of_refinesBehavior` and
    `elfRefinesInteractiveBehavior_of_refines`. -/
public theorem elfInteractiveEquiv_of_refines
    {elfA elfB : List (BitVec 8)}
    {pre : ProcessInputs → List (List (BitVec 8)) → Prop}
    {model : ProcessInputs → List (List (BitVec 8)) → InteractiveModel}
    (hA : ElfRefinesInteractive elfA pre model Program.pureMem)
    (hB : ElfRefinesInteractive elfB pre model Program.pureMem) :
    ElfInteractiveEquiv elfA elfB pre Program.pureMem :=
  elfInteractiveEquiv_of_refinesBehavior
    (elfRefinesInteractiveBehavior_of_refines hA)
    (elfRefinesInteractiveBehavior_of_refines hB)

/-- Symmetry of `ElfInteractiveEquiv` (polymorphic in `oom`). -/
public theorem elfInteractiveEquiv_symm
    {elfA elfB : List (BitVec 8)}
    {pre : ProcessInputs → List (List (BitVec 8)) → Prop}
    {prog : Program}
    {oom : ProcessInputs → List (List (BitVec 8)) → State → Prop}
    (h : ElfInteractiveEquiv elfA elfB pre prog oom) :
    ElfInteractiveEquiv elfB elfA pre prog oom := by
  rcases h with ⟨imgA, imgB, hparseA, hparseB, hruns⟩
  refine ⟨imgB, imgA, hparseB, hparseA, fun inputs stdinChunks hpre => ?_⟩
  obtain ⟨s0A, s0B, hloadA, hloadB, hpartA, hpartB, hbody⟩ :=
    hruns inputs stdinChunks hpre
  refine ⟨s0B, s0A, hloadB, hloadA, hpartB, hpartA, fun hnoB hnoA => ?_⟩
  obtain ⟨hcoterm, hprefAB, hprefBA, heq⟩ := hbody hnoA hnoB
  refine ⟨hcoterm.symm, hprefBA, hprefAB,
    fun sfB outB sfA outA hstepsB htermB hstepsA htermA => ?_⟩
  obtain ⟨he, hs, hf, hu, hc⟩ := heq sfA outA sfB outB hstepsA htermA hstepsB htermB
  exact ⟨he.symm, hs.symm, hf.symm, hu.symm, hc.symm⟩

/-! ## Stdio Projection, Demonic Diverging Progress, & Physical-Memory Shift Interface -/

/-- Project visible-channel events (`stdin`/`stdout`/`stderr`) to `StdioEvent` (`stdout`/`stderr`). -/
@[expose] public def channelToStdio (cs : List ChannelEvent) : List StdioEvent :=
  cs.filterMap fun
    | .stdoutByte b => some (.stdout b)
    | .stderrByte b => some (.stderr b)
    | .stdinByte _  => none

public theorem channelToStdio_append (c₁ c₂ : List ChannelEvent) :
    channelToStdio (c₁ ++ c₂) = channelToStdio c₁ ++ channelToStdio c₂ := by
  unfold channelToStdio
  exact List.filterMap_append

public theorem channelToStdio_prefix {c₁ c₂ : List ChannelEvent} (h : c₁ <+: c₂) :
    channelToStdio c₁ <+: channelToStdio c₂ := by
  rcases h with ⟨suf, rfl⟩
  rw [channelToStdio_append]
  exact List.prefix_append _ _

public theorem projectTrace_eq_channelToStdio {Out : Type} {obs : Observer StdioEvent Out}
    (hev : obs.event? = StdioEvent.ofTraceEvent?) (tr : List TraceEvent) :
    obs.projectTrace tr = channelToStdio (channelTrace tr) := by
  unfold Observer.projectTrace channelToStdio channelTrace
  rw [hev]
  induction tr with
  | nil => rfl
  | cons ev rest ih =>
    cases ev with
    | readStdinByte _ => exact ih
    | writeByte s b => cases s <;> simp [List.filterMap_cons, StdioEvent.ofTraceEvent?, ih]
    | fileChanged _ => exact ih

/-- Observer agreeing with `Observer.stdio` on `event?` and using `FsState.unreadStdin`
    (which tracks shared `stdinPos` across `fcntl`-duped descriptors and `close(0)`). -/
@[expose] public def IsStdioFsObserver (obs : Observer StdioEvent StdioOutcome) : Prop :=
  obs.event? = StdioEvent.ofTraceEvent? ∧
  obs.outcome = fun out =>
    { exitCode    := out.exitCode
      signal      := out.signal
      fsEntries   := out.fs.entries
      unreadStdin := out.fs.unreadStdin }

/-- One-step bidirectional physical-memory shift simulation law matching
    `ProofLib.Process.ElfInitWorldCore.PhysMemShiftArch.step_physMem_sim`. -/
@[expose] public def StepPhysMemShift (prog : Program) : Prop :=
  ∀ {s1 s1' : State} (m2 : Nat), Step prog s1 s1' →
    (s1'.status = .OutOfMemory ∧
      (m2 ≤ s1.physMemAvail →
        ∃ s2', Step prog (s1.setPhysMemAvail m2) s2' ∧ s2'.status = .OutOfMemory)) ∨
    ∃ s2', Step prog (s1.setPhysMemAvail m2) s2' ∧
      (s2'.status = .OutOfMemory ∨
        ∃ m2', s2' = s1'.setPhysMemAvail m2' ∧
          ∀ delta, s1.physMemAvail = m2 + delta → s1'.physMemAvail = m2' + delta)

end Equivalence

end
