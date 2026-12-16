/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process

/-!
# `Equivalence.Spec.Refinement`: Directional Behavioral Refinement Vocabulary

- **Layer / Role**: `Equivalence` trusted specification (`Role::Spec`, `case-studies-tcb`, `0`
  theorems). Imports **only** `Arm64.Trusted.Process` — zero `ProofLib`, zero separation logic,
  and zero ISA/OS state extensions in the Trusted Computing Base.
- **Purpose**: Whole-binary behavioral refinement specifications (`ElfInteractiveRefines` for
  open-loop trace refinement, `ElfEnvRefines` for closed-loop adaptive `EnvStrategy` refinement,
  and `ElfChunkedRefines` for chunked `stdin` arrival schedules) reading "`elfB` refines `elfA`"
  (`elfB ⊑ elfA`) between two static AArch64 `ET_EXEC` ELF64 binaries over CompCert-style 5-case
  observable behaviors (`ProcessBehavior`: `terminates`, `reacts`, `diverges`, `oom`, `wrong`),
  parameterized by:
  1. an explicit `Observer Ev Out` (or `StepObserver Ev Out`, such as byte-level
     `StepObserver.channels` observing `stdinByte`, `stdoutByte`, and `stderrByte`) selecting which
     events are externally synchronized versus erased to internal `τ` steps, and how terminated
     `ProcessOutcome`s are projected;
  2. an optional closed-loop `EnvStrategy Env Ev` (such as `EnvStrategy.ofChunks` for fixed chunked
     `stdin` arrival schedules via `loadStateInteractive`, or an adaptive host/device strategy
     reacting to emitted events);
  3. a memory-allowance policy `budget : Nat → MemLimit` valued in `MemLimit` (`Nat ∪ {∞}`):
     - `MemLimit.noLimit` (`∞`, default): proofs with no memory limit on candidate `elfB` — `elfB`
       may use any sufficiently large finite physical-memory budget `mB` per input;
     - `MemLimit.scaled mult add`: finite relative physical-memory bound `mB = mult * mA + add`
       (capturing relative peak dynamic memory `peakMem(B) ≤ mult * peakMem(A) + add`);
     - or any custom `Nat → MemLimit` allowance over `ProcessInit.physMemAvail`.
- **Not here**: Stuttering simulation soundness, deterministic-mediator strategies, unary/angelic
  bridges, and V4 IR coupling live in untrusted `Equivalence/Proofs/`.
-/

set_option autoImplicit false

@[expose] public section

namespace Equivalence

open Arm64 Arm64.Process

/-- Auditable observer projection:
    - `event?` maps externally visible `TraceEvent`s to `some ev` and erases internal events to
      `none` (`τ`), making trace projection a list homomorphism by construction;
    - `outcome` projects a terminated `ProcessOutcome` to the externally compared final result. -/
structure Observer (Ev Out : Type) where
  event?  : TraceEvent → Option Ev
  outcome : ProcessOutcome → Out

/-- Project an execution's raw `TraceEvent` log to its observable event sequence. -/
def Observer.projectTrace {Ev Out : Type} (obs : Observer Ev Out)
    (tr : List TraceEvent) : List Ev :=
  tr.filterMap obs.event?

/-- CompCert-style 5-case observable process behavior under `Observer Ev Out`:
    - `terminates tr out`: finite run reaching `.Exited` or `.Signaled` with projected trace `tr`
      and projected outcome `out`;
    - `reacts stream`: infinite run emitting the productive infinite event stream `stream`;
    - `diverges tr`: infinite run whose projected trace stabilizes at finite `tr` (silent livelock);
    - `oom tr`: finite run stopping cleanly with `.OutOfMemory` after projected trace `tr`;
    - `wrong tr`: finite run faulting, panicking, halting on unmapped code, or getting stuck after
      projected trace `tr`. -/
inductive ProcessBehavior (Ev Out : Type) where
  | terminates (tr : List Ev) (out : Out)
  | reacts     (stream : Nat → Ev)
  | diverges   (tr : List Ev)
  | oom        (tr : List Ev)
  | wrong      (tr : List Ev)

/-- `s` is a fault, trap, panic, unmapped-halt, or stuck `.Running` state under `Program.linux`. -/
def IsWrongState (s : State) : Prop :=
  s.status = .Halted ∨
  s.status = .Panicked ∨
  (∃ msg, s.status = .Exception msg) ∨
  (s.status = .Running ∧ ¬ ∃ s', Step Program.linux s s')

/-- Execution of `Program.linux` from initial state `s0` exhibits observable behavior `beh` under
    `obs`. -/
def HasBehavior {Ev Out : Type} (obs : Observer Ev Out)
    (s0 : State) : ProcessBehavior Ev Out → Prop
  | .terminates tr out =>
      ∃ sf rawOut,
        Steps Program.linux s0 sf ∧
        ProcessTerminatedOutcome sf rawOut ∧
        obs.projectTrace sf.trace = tr ∧
        obs.outcome rawOut = out
  | .reacts stream =>
      ∃ run : Nat → State,
        run 0 = s0 ∧
        (∀ n, Step Program.linux (run n) (run (n + 1))) ∧
        (∀ n, obs.projectTrace (run n).trace =
          (List.range (obs.projectTrace (run n).trace).length).map stream) ∧
        (∀ k, ∃ n, k ≤ (obs.projectTrace (run n).trace).length)
  | .diverges tr =>
      ∃ run : Nat → State,
        run 0 = s0 ∧
        (∀ n, Step Program.linux (run n) (run (n + 1))) ∧
        ∃ N, ∀ n, N ≤ n → obs.projectTrace (run n).trace = tr
  | .oom tr =>
      ∃ sf,
        Steps Program.linux s0 sf ∧
        sf.status = .OutOfMemory ∧
        obs.projectTrace sf.trace = tr
  | .wrong tr =>
      ∃ sf,
        Steps Program.linux s0 sf ∧
        IsWrongState sf ∧
        obs.projectTrace sf.trace = tr

/-- Physical-memory limit in `Nat ∪ {∞}`:
    - `finite bytes`: an explicit finite physical-memory byte budget;
    - `unlimited`: `∞`, imposing no finite memory cap (any sufficiently large finite budget
      suffices for the candidate binary). -/
inductive MemLimit where
  | finite (bytes : Nat)
  | unlimited
  deriving DecidableEq, Repr, Inhabited, BEq

instance : LE MemLimit where
  le
    | .finite a, .finite b => a ≤ b
    | _, .unlimited => True
    | .unlimited, .finite _ => False

namespace MemLimit

/-- Linear relative physical-memory allowance `M_B = mult * M_A + add` (`finite`). -/
def scaled (mult add : Nat) (mA : Nat) : MemLimit :=
  .finite (mult * mA + add)

/-- Unbounded physical-memory allowance (`∞`): imposes no memory limit on the candidate. -/
def noLimit (_mA : Nat) : MemLimit :=
  .unlimited

end MemLimit

/-- Override `ProcessInit.physMemAvail` on `inputs` to `m` bytes. -/
def withPhysMem (m : Nat) (inputs : ProcessInputs) : ProcessInputs :=
  { inputs with init := { inputs.init with physMemAvail := m } }

/-- Byte-level event on standard output (`fd = 1`) or standard error (`fd = 2`). -/
inductive StdioEvent where
  | stdout (byte : BitVec 8)
  | stderr (byte : BitVec 8)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Project a raw `TraceEvent` to a `StdioEvent` (erasing non-stdio events to `none`). -/
def StdioEvent.ofTraceEvent? : TraceEvent → Option StdioEvent
  | .writeByte .stdout b => some (.stdout b)
  | .writeByte .stderr b => some (.stderr b)
  | _ => none

/-- Unread bytes remaining on standard input (`fd = 0`) in `fs`. -/
def unreadStdin (fs : FsState) : List (BitVec 8) :=
  fs.unreadStdin

/-- Observable final outcome of a standard CLI or streaming process. -/
structure StdioOutcome where
  exitCode    : BitVec 64
  signal      : Option Nat
  fsEntries   : FsPath → Option FsEntry
  unreadStdin : List (BitVec 8)

/-- Standard CLI/stream observer: keeps `stdout` and `stderr` bytes in exact interleaving order
    and compares final `exitCode`, `signal`, `fs.entries`, and `unreadStdin`. -/
def Observer.stdio : Observer StdioEvent StdioOutcome where
  event?  := StdioEvent.ofTraceEvent?
  outcome out :=
    { exitCode    := out.exitCode
      signal      := out.signal
      fsEntries   := out.fs.entries
      unreadStdin := unreadStdin out.fs }

/-- Whole-binary directional behavioral refinement `elfB ⊑ elfA` between candidate static ELF64
    binary `elfB` and reference static ELF64 binary `elfA` under `Program.linux`, observer `obs`,
    and memory-limit policy `budget : Nat → MemLimit` (defaulting to `MemLimit.noLimit`, i.e., `∞`):
    1. Both `elfA` and `elfB` parse via `ElfImage.parse`.
    2. For every `inputs` satisfying `pre inputs`, `elfA` loads cleanly (`s0A`), and there is a
       finite threshold `minB` within `budget inputs.init.physMemAvail` such that for every physical
       memory budget `mB ≥ minB`, `elfB` loads cleanly (`s0B`), is fault-free, and whenever `elfA`
       neither faults nor OOMs:
       - `elfB` never OOMs on `mB`, and
       - every observable behavior (terminating, reactive, or silently diverging) of `elfB` is an
         observable behavior of `elfA`. -/
def ElfInteractiveRefines {Ev Out : Type}
    (elfB elfA : List (BitVec 8))
    (pre : ProcessInputs → Prop)
    (obs : Observer Ev Out)
    (budget : Nat → MemLimit := MemLimit.noLimit) : Prop :=
  ∃ imgA imgB,
    ElfImage.parse elfA = .ok imgA ∧
    ElfImage.parse elfB = .ok imgB ∧
    ∀ inputs, pre inputs →
      ∃ s0A, imgA.loadState inputs = .ok s0A ∧
        let a_exec := HasBehavior obs s0A
        -- Some finite threshold within `budget` suffices; any larger RAM budget `mB` also works.
        ∃ minB : Nat, MemLimit.finite minB ≤ budget inputs.init.physMemAvail ∧
          ∀ mB, minB ≤ mB →
            ∃ s0B, imgB.loadState (withPhysMem mB inputs) = .ok s0B ∧
              let b_exec := HasBehavior obs s0B
              -- B never faults, traps, or gets stuck, even if A faults or OOMs.
              (∀ tr, ¬ b_exec (.wrong tr)) ∧
              -- Whenever A neither faults nor OOMs, B must not OOM and every behavior of B
              -- (terminating, reactive, or diverging) must also be a behavior of A.
              ((∀ tr, ¬ a_exec (.wrong tr)) →
               (∀ tr, ¬ a_exec (.oom tr)) →
                (∀ tr, ¬ b_exec (.oom tr)) ∧
                (∀ beh, b_exec beh → a_exec beh))

/-! ## Interactive Channels, Chunked `stdin`, & Adaptive `EnvStrategy` Refinement -/

/-- Individual-byte visible event on the three standard I/O channels (`stdin`, `stdout`, `stderr`)
    watched by an external interactive observer. -/
inductive ChannelEvent where
  /-- One byte consumed from `stdin` (`fd = 0`). -/
  | stdinByte  (byte : BitVec 8)
  /-- One byte emitted to `stdout` (`fd = 1`). -/
  | stdoutByte (byte : BitVec 8)
  /-- One byte emitted to `stderr` (`fd = 2`). -/
  | stderrByte (byte : BitVec 8)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Project a single `TraceEvent` to a `ChannelEvent` (`stdout`/`stderr` byte writes). -/
def ChannelEvent.ofTraceEvent? : TraceEvent → Option ChannelEvent
  | .writeByte .stdout b => some (.stdoutByte b)
  | .writeByte .stderr b => some (.stderrByte b)
  | _ => none

/-- Current read offset on standard input (`fd = 0`) when open as `.stdio`, or `0` otherwise. -/
def stdinOffset (fs : FsState) : Nat :=
  match fs.fds 0#64 with
  | some desc => if desc.kind == .stdio then desc.offset else 0
  | none => 0

/-- Exact `stdin` bytes consumed during a single machine transition `s → s'`. -/
def stepStdinBytes (s s' : State) : List (BitVec 8) :=
  let off0 := stdinOffset s.os.fs
  let off1 := stdinOffset s'.os.fs
  if off0 < off1 then (s.os.fs.stdin.drop off0).take (off1 - off0) else []

/-- Step-level observer projection generalizing `Observer`:
    - `stepEvents s s'`: ordered list of externally visible events emitted by a single transition
      `s → s'` (supporting per-step state deltas such as consumed `stdin` bytes alongside trace
      extensions);
    - `outcome`: projects a terminated `ProcessOutcome` to the externally compared final result. -/
structure StepObserver (Ev Out : Type) where
  stepEvents : State → State → List Ev
  outcome    : ProcessOutcome → Out

/-- Lift a trace-only `Observer` to a `StepObserver` projecting newly appended `TraceEvent`s. -/
def Observer.toStepObserver {Ev Out : Type} (obs : Observer Ev Out) : StepObserver Ev Out where
  stepEvents s s' := obs.projectTrace (s'.trace.drop s.trace.length)
  outcome := obs.outcome

/-- Byte-level interactive channel observer recording `stdinByte` (consumed from `fd = 0`),
    `stdoutByte` (`fd = 1`), and `stderrByte` (`fd = 2`) in exact step interleaving order,
    with final `StdioOutcome` (`exitCode`, `signal`, `fsEntries`, `unreadStdin`). -/
def StepObserver.channels : StepObserver ChannelEvent StdioOutcome where
  stepEvents s s' :=
    (stepStdinBytes s s').map .stdinByte ++
    (s'.trace.drop s.trace.length).filterMap ChannelEvent.ofTraceEvent?
  outcome := Observer.stdio.outcome

/-- Adaptive interactive environment strategy driving a process's `stdin` channel in closed loop:
    - `onEvent env ev`: updates the environment state upon each observed event `ev : Ev`;
    - `nextChunk env`: when the process invokes a non-zero `read` or `readv` on a readable `.stdio`
      descriptor whose buffered `stdin` bytes are drained, yields either `some (chunk, env')` to
      deliver the next arrival chunk and advance the environment, or `none` to deliver EOF. -/
structure EnvStrategy (Env Ev : Type) where
  onEvent   : Env → Ev → Env
  nextChunk : Env → Option (List (BitVec 8) × Env)

/-- Pop the first non-empty arrival chunk from a chunk queue, skipping empty `[]` placeholders
    consistently both at initial load (`loadStateInteractive`) and during `EnvStrategy.ofChunks`. -/
def nextNonEmptyChunk :
    List (List (BitVec 8)) → Option (List (BitVec 8) × List (List (BitVec 8)))
  | [] => Option.none
  | [] :: rest => nextNonEmptyChunk rest
  | (b :: bs) :: rest => some (b :: bs, rest)

namespace EnvStrategy

/-- Trivial batch strategy: never delivers additional `stdin` chunks beyond `inputs.stdin`. -/
def none {Ev : Type} : EnvStrategy Unit Ev where
  onEvent _ _ := ()
  nextChunk _ := Option.none

/-- Non-adaptive chunked `stdin` arrival strategy delivering each non-empty chunk in
    `List (List (BitVec 8))` in order whenever the previous chunk is drained (empty `[]`
    placeholders are skipped consistently with `loadStateInteractive`). -/
def ofChunks {Ev : Type} : EnvStrategy (List (List (BitVec 8))) Ev where
  onEvent chunks _ := chunks
  nextChunk := nextNonEmptyChunk

end EnvStrategy

/-- Append an interactive arrival chunk `chunk` to a process state's `stdin` buffer. -/
def feedStdin (s : State) (chunk : List (BitVec 8)) : State :=
  { s with os := s.os.setFs { s.os.fs with stdin := s.os.fs.stdin ++ chunk } }

/-- True when `s` is about to execute a `SYS_read` (`63`) or `SYS_readv` (`65`) supervisor call
    on a readable `.stdio` descriptor whose buffered `stdin` bytes are drained **and** whose
    arguments pass the pre-transfer validation checks in `execRead` / `execReadv` (`access_ok`,
    `nrSegs ≤ UIO_MAXIOV`, `readIovecs`, non-zero total length `≤ MAX_RW_COUNT`, and a writable
    first destination byte so failing `-EFAULT`/`-EINVAL`/zero-length calls never pop a chunk
    from `EnvStrategy`). -/
def wantsStdinChunk (s : State) : Bool :=
  if s.status != .Running then false
  else if Program.linux.fetchMem s.mem s.pc != some (.system false 0#16) then false
  else
    let nr := s.readReg64 (.gpr 8#5)
    let rawFd := (s.readReg64 (.gpr 0#5)).truncate 32
    if rawFd.slt 0#32 then false
    else
      let fd := rawFd.zeroExtend 64
      match s.os.fs.fds fd with
      | some desc =>
        if !(desc.kind == .stdio && desc.accMode.canRead && (s.os.fs.stdin.drop desc.offset).isEmpty) then
          false
        else
          let buf := s.readReg64 (.gpr 1#5)
          let count := s.readReg64 (.gpr 2#5)
          if nr == SYS_READ then
            count != 0#64 &&
            decide (buf.toNat + count.toNat ≤ USER_VA_LIMIT) &&
            s.mem.canWrite buf 1
          else if nr == SYS_READV then
            let nrSegs := (count.truncate 32).toNat
            if nrSegs == 0 || decide (nrSegs > UIO_MAXIOV) ||
                decide (buf.toNat + 16 * nrSegs > USER_VA_LIMIT) then
              false
            else
              match readIovecs s.mem s.os buf nrSegs with
              | .error _ => false
              | .ok segs =>
                let total := (segs.map fun p => p.2.toNat).sum
                if total == 0 || decide (total > MAX_RW_COUNT) ||
                    segs.any (fun p => decide (p.1.toNat + p.2.toNat > USER_VA_LIMIT)) then
                  false
                else
                  match segs.find? (fun p => p.2 != 0#64) with
                  | some (base, _) => s.mem.canWrite base 1
                  | none => false
          else
            false
      | none => false

/-- Closed-loop configuration of a process interacting with an `EnvStrategy`:
    - `state`: current AArch64 machine state;
    - `env`: current environment strategy state;
    - `events`: accumulated observable event log emitted so far. -/
structure EnvConfig (Env Ev : Type) where
  state  : State
  env    : Env
  events : List Ev := []

/-- Load an ELF image with interactive `stdin` arrival chunks `stdinChunks`:
    the first non-empty chunk populates `fs.stdin` and the remaining chunks populate the initial
    `EnvStrategy.ofChunks` queue (empty `[]` placeholders are skipped consistently both here and
    in `EnvStrategy.ofChunks`). -/
def loadStateInteractive (img : ElfImage) (inputs : ProcessInputs)
    (stdinChunks : List (List (BitVec 8))) : Except String (State × List (List (BitVec 8))) :=
  let (firstChunk, restChunks) :=
    match nextNonEmptyChunk stdinChunks with
    | some p => p
    | none => ([], [])
  (img.loadState { inputs with stdin := firstChunk }).map fun s0 => (s0, restChunks)

/-- Single closed-loop interactive transition under `Program.linux`, step observer `obs`, and
    strategy `strat`. When `wantsStdinChunk cfg.state` holds and
    `strat.nextChunk cfg.env = some (chunk, env1)`, `chunk` is delivered via `feedStdin` before
    executing `Step Program.linux`; emitted step events are appended to `cfg.events` and folded
    into the environment via `strat.onEvent`. -/
inductive EnvStep {Env Ev Out : Type} (obs : StepObserver Ev Out)
    (strat : EnvStrategy Env Ev) : EnvConfig Env Ev → EnvConfig Env Ev → Prop where
  | feed {cfg : EnvConfig Env Ev} {chunk : List (BitVec 8)} {env1 : Env} {s' : State}
      (h_wants : wantsStdinChunk cfg.state = true)
      (h_chunk : strat.nextChunk cfg.env = some (chunk, env1))
      (h_step  : Step Program.linux (feedStdin cfg.state chunk) s') :
      EnvStep obs strat cfg
        { state  := s'
          env    := (obs.stepEvents (feedStdin cfg.state chunk) s').foldl strat.onEvent env1
          events := cfg.events ++ obs.stepEvents (feedStdin cfg.state chunk) s' }
  | plain {cfg : EnvConfig Env Ev} {s' : State}
      (h_no_feed : wantsStdinChunk cfg.state = false ∨ strat.nextChunk cfg.env = Option.none)
      (h_step : Step Program.linux cfg.state s') :
      EnvStep obs strat cfg
        { state  := s'
          env    := (obs.stepEvents cfg.state s').foldl strat.onEvent cfg.env
          events := cfg.events ++ obs.stepEvents cfg.state s' }

/-- Reflexive-transitive closure of `EnvStep`. -/
inductive EnvSteps {Env Ev Out : Type} (obs : StepObserver Ev Out)
    (strat : EnvStrategy Env Ev) : EnvConfig Env Ev → EnvConfig Env Ev → Prop where
  | refl (cfg : EnvConfig Env Ev) : EnvSteps obs strat cfg cfg
  | step {c1 c2 c3 : EnvConfig Env Ev}
      (h1 : EnvStep obs strat c1 c2)
      (h2 : EnvSteps obs strat c2 c3) :
      EnvSteps obs strat c1 c3

/-- `cfg` is a fault, trap, panic, unmapped-halt, or stuck `.Running` closed-loop state. -/
def IsEnvWrongState {Env Ev Out : Type} (obs : StepObserver Ev Out)
    (strat : EnvStrategy Env Ev) (cfg : EnvConfig Env Ev) : Prop :=
  cfg.state.status = .Halted ∨
  cfg.state.status = .Panicked ∨
  (∃ msg, cfg.state.status = .Exception msg) ∨
  (cfg.state.status = .Running ∧ ¬ ∃ cfg', EnvStep obs strat cfg cfg')

/-- Closed-loop execution of `Program.linux` with `obs` and `strat` from `cfg0` exhibits 5-case
    observable behavior `beh : ProcessBehavior Ev Out`. -/
def HasEnvBehavior {Env Ev Out : Type} (obs : StepObserver Ev Out)
    (strat : EnvStrategy Env Ev) (cfg0 : EnvConfig Env Ev) : ProcessBehavior Ev Out → Prop
  | .terminates tr out =>
      ∃ cf rawOut,
        EnvSteps obs strat cfg0 cf ∧
        ProcessTerminatedOutcome cf.state rawOut ∧
        cf.events = tr ∧
        obs.outcome rawOut = out
  | .reacts stream =>
      ∃ run : Nat → EnvConfig Env Ev,
        run 0 = cfg0 ∧
        (∀ n, EnvStep obs strat (run n) (run (n + 1))) ∧
        (∀ n, (run n).events = (List.range (run n).events.length).map stream) ∧
        (∀ k, ∃ n, k ≤ (run n).events.length)
  | .diverges tr =>
      ∃ run : Nat → EnvConfig Env Ev,
        run 0 = cfg0 ∧
        (∀ n, EnvStep obs strat (run n) (run (n + 1))) ∧
        ∃ N, ∀ n, N ≤ n → (run n).events = tr
  | .oom tr =>
      ∃ cf,
        EnvSteps obs strat cfg0 cf ∧
        cf.state.status = .OutOfMemory ∧
        cf.events = tr
  | .wrong tr =>
      ∃ cf,
        EnvSteps obs strat cfg0 cf ∧
        IsEnvWrongState obs strat cf ∧
        cf.events = tr

/-- Whole-binary directional behavioral refinement `elfB ⊑ elfA` in closed loop under
    `Program.linux` with an adaptive environment strategy `strat : EnvStrategy Env Ev` and step
    observer `obs : StepObserver Ev Out`:
    1. Both `elfA` and `elfB` parse via `ElfImage.parse`.
    2. For every `(inputs, env0)` satisfying `pre inputs env0`, `elfA` loads cleanly (`s0A`), and
       there is a finite threshold `minB` within `budget inputs.init.physMemAvail` such that for
       every physical memory budget `mB ≥ minB`, `elfB` loads cleanly (`s0B`), is fault-free under
       `strat`, and whenever `elfA` neither faults nor OOMs under `strat`:
       - `elfB` never OOMs on `mB`, and
       - every observable 5-case behavior (`terminates`, `reacts`, `diverges`) of `(s0B, env0)` is
         an observable behavior of `(s0A, env0)`. -/
def ElfEnvRefines {Env Ev Out : Type}
    (elfB elfA : List (BitVec 8))
    (pre : ProcessInputs → Env → Prop)
    (obs : StepObserver Ev Out)
    (strat : EnvStrategy Env Ev)
    (budget : Nat → MemLimit := MemLimit.noLimit) : Prop :=
  ∃ imgA imgB,
    ElfImage.parse elfA = .ok imgA ∧
    ElfImage.parse elfB = .ok imgB ∧
    ∀ inputs env0, pre inputs env0 →
      ∃ s0A, imgA.loadState inputs = .ok s0A ∧
        let cfg0A : EnvConfig Env Ev := { state := s0A, env := env0 }
        let a_exec := HasEnvBehavior obs strat cfg0A
        -- Some finite threshold within `budget` suffices; any larger RAM budget `mB` also works.
        ∃ minB : Nat, MemLimit.finite minB ≤ budget inputs.init.physMemAvail ∧
          ∀ mB, minB ≤ mB →
            ∃ s0B, imgB.loadState (withPhysMem mB inputs) = .ok s0B ∧
              let cfg0B : EnvConfig Env Ev := { state := s0B, env := env0 }
              let b_exec := HasEnvBehavior obs strat cfg0B
              -- B never faults, traps, or gets stuck, even if A faults or OOMs.
              (∀ tr, ¬ b_exec (.wrong tr)) ∧
              -- Whenever A neither faults nor OOMs, B must not OOM and every behavior of B
              -- (terminating, reactive, or diverging) must also be a behavior of A.
              ((∀ tr, ¬ a_exec (.wrong tr)) →
               (∀ tr, ¬ a_exec (.oom tr)) →
                (∀ tr, ¬ b_exec (.oom tr)) ∧
                (∀ beh, b_exec beh → a_exec beh))

/-- Specialized closed-loop refinement for interactive chunked `stdin` arrival schedules
    (`loadStateInteractive` + `EnvStrategy.ofChunks`), typically instantiated with byte-level
    `StepObserver.channels` (`stdinByte`, `stdoutByte`, `stderrByte`). -/
def ElfChunkedRefines {Ev Out : Type}
    (elfB elfA : List (BitVec 8))
    (pre : ProcessInputs → List (List (BitVec 8)) → Prop)
    (obs : StepObserver Ev Out)
    (budget : Nat → MemLimit := MemLimit.noLimit) : Prop :=
  ElfEnvRefines elfB elfA
    (fun inputs' q => ∃ inputs chunks,
      pre inputs chunks ∧
      let (firstChunk, restChunks) :=
        match nextNonEmptyChunk chunks with
        | some p => p
        | none => ([], [])
      inputs' = { inputs with stdin := firstChunk } ∧
      q = restChunks)
    obs EnvStrategy.ofChunks budget

end Equivalence

end
