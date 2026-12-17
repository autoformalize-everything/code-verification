/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Process.Semantics
public import Arm64.Trusted.Process

/-!
# Non-Vacuity & Loophole Tests for `ProcessPartialRunsTo (always := Responsive ...)`

- **Layer / Role**: untrusted regression tests (definitions + theorems, no `sorry`, no
  `bv_decide`).
- **Purpose**: shows on a tiny toy `AsmCore.Process.Machine` (`toyM`) that the server
  specification `ProcessPartialRunsTo M prog s0 post (always := Responsive M prog ready handled)`
  is neither vacuous nor trivially loose:
  1. an echo server that replies to every byte satisfies it (`echo_responsive`);
  2. a server that never replies fails it (`silent_not_responsive`);
  3. a server that buffers a request and replies only after reading more input fails it
     (`buffering_not_responsive`);
  4. a `requestHandled` that is already true at the start point `(s, tr)` is satisfied by a
     zero-step match, even by the never-replying server (`zeroStep_handled_trivial`,
     `silent_passes_with_zeroStep_handled`), documenting why specs must make `requestHandled`
     false at `(s, tr)`;
  5. an unsatisfiable `requestReady` makes `Responsive` vacuous (`unsat_ready_vacuous`,
     `silent_passes_with_unsat_ready`);
  6. if the environment can stutter (a read that delivers nothing), even the echo server fails
     `Responsive` (`echoStutter_not_responsive`), so interactive reads must deliver ≥ 1 byte;
  7. under an always-delivering environment, an unguarded trace-only lock-step conjunct in
     `always` holds for the echo server (`echo_lockStep`) and catches the buffering server
     (`buffering_not_lockStep`).
- **Model**: `toyM` mirrors the shape of `arm64Machine` (`Arm64.StepsTrace` /
  `Arm64.StepReachesTrace`: traces of effects accumulated per step, demonic reachability with
  step-totality), with programs given as labelled step relations over `IOEv` effects. A `recv b`
  step models a blocking read whose byte `b` is chosen by the (adversarial) client; the predicates
  read only the effect trace, never server-controlled state.
-/

@[expose] public section

set_option autoImplicit false

namespace Arm64.Testing.ServerResponsive

open AsmCore AsmCore.Process

/-- Observable I/O events of the toy server. -/
inductive IOEv where
  | recv (b : Nat)
  | send (b : Nat)
  deriving DecidableEq

/-- Toy machine state: program counter, buffered bytes, and execution status. -/
structure St where
  pc : Nat
  buf : List Nat
  status : ExecStatus

/-- Toy programs are labelled step relations (`s → s'` emitting effects `e`). -/
abbrev ToyProg := St → St → List IOEv → Prop

/-- Traced reflexive-transitive closure (snoc form). -/
inductive ToySteps (p : ToyProg) : St → St → List IOEv → Prop where
  | refl (s : St) : ToySteps p s s []
  | snoc {s1 s2 s3 : St} {tr e : List IOEv} (h1 : ToySteps p s1 s2 tr) (h2 : p s2 s3 e) :
      ToySteps p s1 s3 (tr ++ e)

/-- Demonic reachability accumulating the effect trace (shape of `Arm64.StepReachesTrace`). -/
inductive ToyReaches (p : ToyProg) (done : St → List IOEv → Prop) : St → List IOEv → Prop where
  | here {s : St} {tr : List IOEv} (hdone : done s tr) : ToyReaches p done s tr
  | step {s : St} {tr : List IOEv} (hrun : s.status = .Running)
      (hprog : ∃ s' e, p s s' e)
      (hnext : ∀ s' e, p s s' e → ToyReaches p done s' (tr ++ e)) :
      ToyReaches p done s tr

/-- The toy machine. ELF parsing/loading are stubbed out (only the process-level relations are
    exercised here). -/
abbrev toyM : Machine where
  State := St
  Program := ToyProg
  defaultProg := fun _ _ _ => False
  Step := fun p s s' => ∃ e, p s s' e
  Steps := fun p s s' => ∃ e, ToySteps p s s' e
  StepReaches := fun p done s => ToyReaches p (fun s' _ => done s') s []
  Effect := IOEv
  StepsTrace := ToySteps
  StepReachesTrace := ToyReaches
  statusOf := St.status
  osOf := fun _ => default
  parseElf := fun _ => .error "toy"
  loadState := fun _ _ => .error "toy"
  inputsValid := fun _ => True

/-! ## Servers -/

/-- Idle state (waiting for a request). -/
def idle : St := ⟨0, [], .Running⟩

/-- Echo server: read one byte, write it back, repeat. -/
inductive echo : ToyProg where
  | read (b : Nat) : echo idle ⟨1, [b], .Running⟩ [.recv b]
  | write (b : Nat) : echo ⟨1, [b], .Running⟩ idle [.send b]

/-- Never-replying server: reads forever. -/
inductive silent : ToyProg where
  | read (b : Nat) : silent idle idle [.recv b]

/-- Buffering server: reads two bytes before echoing both. -/
inductive buffering : ToyProg where
  | read1 (b : Nat) : buffering idle ⟨1, [b], .Running⟩ [.recv b]
  | read2 (b c : Nat) : buffering ⟨1, [b], .Running⟩ ⟨2, [b, c], .Running⟩ [.recv c]
  | write (b c : Nat) : buffering ⟨2, [b, c], .Running⟩ idle [.send b, .send c]

/-! ## Request predicates (read only the I/O trace) -/

/-- Every byte received so far has been echoed, in order (a clean request boundary). -/
def Echoed : List IOEv → Prop
  | [] => True
  | .recv a :: .send b :: rest => a = b ∧ Echoed rest
  | _ => False

/-- `req` (one byte) may arrive next when the trace is at a clean boundary. -/
def ready (_ : St) (tr : List IOEv) (_ : Nat) : Prop := Echoed tr

/-- `req` is handled once the events emitted after `tr` start with `recv req, send req` (the reply
    comes right after the request, without first reading more input), or the client deviated by
    sending a different byte first. False at the start point (no new events). -/
def handled (_ : St) (tr : List IOEv) (req : Nat) (_ : St) (tr' : List IOEv) : Prop :=
  match tr'.drop tr.length with
  | .recv c :: rest => c ≠ req ∨ rest.head? = some (.send req)
  | _ => False

theorem handled_start (s : St) (tr : List IOEv) (req : Nat) : ¬ handled s tr req s tr := by
  simp [handled]

theorem echoed_append_recv : ∀ (t : List IOEv) (b : Nat), Echoed t → ¬ Echoed (t ++ [.recv b])
  | [], b, _, h => by simp [Echoed] at h
  | [.recv _], _, h, _ => by simp [Echoed] at h
  | [.send _], _, h, _ => by simp [Echoed] at h
  | .send _ :: _ :: _, _, h, _ => by simp [Echoed] at h
  | .recv _ :: .recv _ :: _, _, h, _ => by simp [Echoed] at h
  | .recv a :: .send c :: rest, b, h, h' => by
      simp only [Echoed, List.cons_append] at h h'
      exact echoed_append_recv rest b h.2 h'.2

theorem echoed_append_pair : ∀ (t : List IOEv) (b : Nat), Echoed t →
    Echoed (t ++ [.recv b] ++ [.send b])
  | [], _, _ => by simp [Echoed]
  | [.recv _], _, h => by simp [Echoed] at h
  | [.send _], _, h => by simp [Echoed] at h
  | .send _ :: _ :: _, _, h => by simp [Echoed] at h
  | .recv _ :: .recv _ :: _, _, h => by simp [Echoed] at h
  | .recv a :: .send c :: rest, b, h => by
      simp only [Echoed, List.cons_append] at h ⊢
      exact ⟨h.1, by simpa using echoed_append_pair rest b h.2⟩

/-! ## 1. Positive: the echo server is responsive at every reachable point -/

theorem echo_reach_inv {s : St} {tr : List IOEv} (h : ToySteps echo idle s tr) :
    (s = idle ∧ Echoed tr) ∨
      (∃ b t, s = ⟨1, [b], .Running⟩ ∧ Echoed t ∧ tr = t ++ [.recv b]) := by
  induction h with
  | refl => exact .inl ⟨rfl, trivial⟩
  | snoc _ h2 ih =>
    cases h2 with
    | read b =>
      rcases ih with ⟨_, hE⟩ | ⟨_, _, hs, _, _⟩
      · exact .inr ⟨b, _, rfl, hE, rfl⟩
      · cases hs
    | write b =>
      rcases ih with ⟨hs, _⟩ | ⟨b', t, hs, hE, rfl⟩
      · cases hs
      · cases hs; exact .inl ⟨rfl, echoed_append_pair t _ hE⟩

theorem echo_responsive :
    ProcessPartialRunsTo toyM echo idle (fun _ => False)
      (always := Responsive toyM echo ready handled) := by
  intro s tr h
  rcases echo_reach_inv h with ⟨rfl, hE⟩ | ⟨b, t, rfl, hE, rfl⟩
  · refine ⟨?_, .inr (.inr ⟨rfl, _, _, echo.read 0⟩)⟩
    intro req _
    refine ToyReaches.step rfl ⟨_, _, echo.read 0⟩ ?_
    intro s' e hstep
    cases hstep with
    | read b =>
      by_cases hb : b = req
      · subst hb
        refine ToyReaches.step rfl ⟨_, _, echo.write b⟩ ?_
        intro s'' e' hstep'
        cases hstep'
        exact .here (by simp [handled])
      · exact .here (by simp [handled, hb])
  · refine ⟨?_, .inr (.inr ⟨rfl, _, _, echo.write b⟩)⟩
    intro req hr
    exact absurd hr (echoed_append_recv t b hE)

/-! ## 2. Negative: a server that never replies is not responsive -/

theorem silent_never_handles {s : St} {tr : List IOEv}
    (h : ToyReaches silent (handled idle [] 0) s tr) :
    s = idle → (∀ x ∈ tr, x = .recv 0) → False := by
  induction h with
  | here hd =>
    intro _ hall
    rename_i tr' _
    simp only [handled, List.length_nil, List.drop_zero] at hd
    match tr', hd, hall with
    | [], hd, _ => exact hd
    | .send _ :: _, hd, _ => exact hd
    | .recv c :: rest, hd, hall =>
      have hc : c = 0 := by simpa using hall (.recv c) (by simp)
      rcases hd with hd | hd
      · exact hd hc
      · cases rest with
        | nil => simp at hd
        | cons y ys =>
          simp at hd; subst hd
          simpa using hall (.send 0) (by simp)
  | step _ _ _ ih =>
    intro hs hall
    subst hs
    exact ih _ _ (silent.read 0) rfl (by
      intro x hx
      simp only [List.mem_append, List.mem_singleton] at hx
      rcases hx with hx | hx
      · exact hall x hx
      · exact hx)

theorem silent_not_responsive (post : ProcessOutcome → Prop) :
    ¬ ProcessPartialRunsTo toyM silent idle post
      (always := Responsive toyM silent ready handled) := by
  intro h
  have hR := (h idle [] (ToySteps.refl idle)).1 0 trivial
  exact silent_never_handles hR rfl (by simp)

/-! ## 3. Negative: a server that waits for more input before replying is not responsive -/

/-- Adversarial branch for `buffering`: the client always sends `0`. -/
def BufBad (s : St) (tr : List IOEv) : Prop :=
  (s = idle ∧ tr = []) ∨ (s = ⟨1, [0], .Running⟩ ∧ tr = [.recv 0]) ∨
    ((s = idle ∨ s = ⟨1, [0], .Running⟩ ∨ s = ⟨2, [0, 0], .Running⟩) ∧
      ∃ rest, tr = .recv 0 :: .recv 0 :: rest)

theorem buffering_never_handles {s : St} {tr : List IOEv}
    (h : ToyReaches buffering (handled idle [] 0) s tr) : BufBad s tr → False := by
  induction h with
  | here hd =>
    intro hb
    simp only [handled, List.length_nil, List.drop_zero] at hd
    rcases hb with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rest, rfl⟩
    · exact hd
    · simp at hd
    · simp at hd
  | step _ _ _ ih =>
    intro hb
    rcases hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨hs, rest, rfl⟩
    · exact ih _ _ (buffering.read1 0) (.inr (.inl ⟨rfl, rfl⟩))
    · exact ih _ _ (buffering.read2 0 0) (.inr (.inr ⟨.inr (.inr rfl), [], rfl⟩))
    · rcases hs with rfl | rfl | rfl
      · exact ih _ _ (buffering.read1 0) (.inr (.inr ⟨.inr (.inl rfl), rest ++ [.recv 0], by simp⟩))
      · exact ih _ _ (buffering.read2 0 0) (.inr (.inr ⟨.inr (.inr rfl), rest ++ [.recv 0], by simp⟩))
      · exact ih _ _ (buffering.write 0 0) (.inr (.inr ⟨.inl rfl, rest ++ [.send 0, .send 0], by simp⟩))

theorem buffering_not_responsive (post : ProcessOutcome → Prop) :
    ¬ ProcessPartialRunsTo toyM buffering idle post
      (always := Responsive toyM buffering ready handled) := by
  intro h
  have hR := (h idle [] (ToySteps.refl idle)).1 0 trivial
  exact buffering_never_handles hR (.inl ⟨rfl, rfl⟩)

/-! ## 4. Loophole: a `requestHandled` already true at `(s, tr)` is met by zero steps -/

/-- A plausible-looking but loose predicate: "everything received has been echoed". It ignores the
    start point, so it already holds at every `ready` point. -/
def handledLoose (_ : St) (_ : List IOEv) (_ : Nat) (_ : St) (tr' : List IOEv) : Prop := Echoed tr'

/-- Any `requestHandled` true at the start point makes `Responsive` hold for every program. -/
theorem zeroStep_handled_trivial (p : ToyProg) {Request : Type}
    (rdy : St → List IOEv → Request → Prop)
    (hd : St → List IOEv → Request → St → List IOEv → Prop)
    (hstart : ∀ s tr req, rdy s tr req → hd s tr req s tr) (s : St) (tr : List IOEv) :
    Responsive toyM p rdy hd s tr :=
  fun req hr => ToyReaches.here (hstart s tr req hr)

/-- So the never-replying server passes with `handledLoose`. -/
theorem silent_passes_with_zeroStep_handled :
    ProcessPartialRunsTo toyM silent idle (fun _ => False)
      (always := Responsive toyM silent ready handledLoose) := by
  intro s tr h
  have hs : s = idle := by
    induction h with
    | refl => rfl
    | snoc _ h2 _ => cases h2; rfl
  subst hs
  exact ⟨zeroStep_handled_trivial silent ready handledLoose (fun _ _ _ hr => hr) idle tr,
    .inr (.inr ⟨rfl, _, _, silent.read 0⟩)⟩

/-! ## 5. Vacuity: an unsatisfiable `requestReady` makes `Responsive` trivially true -/

theorem unsat_ready_vacuous (p : ToyProg) {Request : Type}
    (hd : St → List IOEv → Request → St → List IOEv → Prop) (s : St) (tr : List IOEv) :
    Responsive toyM p (fun _ _ _ => False) hd s tr :=
  fun _ hr => hr.elim

theorem silent_passes_with_unsat_ready :
    ProcessPartialRunsTo toyM silent idle (fun _ => False)
      (always := Responsive toyM silent (fun _ _ (_ : Nat) => False) handled) := by
  intro s tr h
  have hs : s = idle := by
    induction h with
    | refl => rfl
    | snoc _ h2 _ => cases h2; rfl
  subst hs
  exact ⟨unsat_ready_vacuous silent handled idle tr, .inr (.inr ⟨rfl, _, _, silent.read 0⟩)⟩

/-! ## 6. A stuttering environment defeats `Responsive` even for the correct echo server

If a read may complete without delivering any byte (a step `idle → idle` emitting nothing), the
demonic `StepReachesTrace` has an infinite branch on which the request never arrives, so no
server can be `Responsive`. The interactive read relation must therefore always deliver at least
one byte (blocking reads), as `echo.read` does. -/

/-- `echo` plus a stuttering read that returns no data. -/
inductive echoStutter : ToyProg where
  | read (b : Nat) : echoStutter idle ⟨1, [b], .Running⟩ [.recv b]
  | write (b : Nat) : echoStutter ⟨1, [b], .Running⟩ idle [.send b]
  | stutter : echoStutter idle idle []

theorem echoStutter_never_handles {s : St} {tr : List IOEv}
    (h : ToyReaches echoStutter (handled idle [] 0) s tr) : s = idle → tr = [] → False := by
  induction h with
  | here hd => intro _ htr; subst htr; simp [handled] at hd
  | step _ _ _ ih => intro hs htr; subst hs htr; exact ih _ _ echoStutter.stutter rfl rfl

theorem echoStutter_not_responsive (post : ProcessOutcome → Prop) :
    ¬ ProcessPartialRunsTo toyM echoStutter idle post
      (always := Responsive toyM echoStutter ready handled) := by
  intro h
  have hR := (h idle [] (ToySteps.refl idle)).1 0 trivial
  exact echoStutter_never_handles hR rfl rfl

/-! ## 7. An unguarded, trace-only lock-step conjunct in `always` catches buffering

Under the always-delivering environment above, "no input byte past the current request is consumed
before its reply is complete" is a safety property of the trace alone: every reachable trace is
fully echoed, or fully echoed plus one pending request byte. It needs no `requestReady` guard. -/

/-- Lock-step: at most one received byte is pending a reply. -/
def LockStep (tr : List IOEv) : Prop :=
  Echoed tr ∨ ∃ t b, Echoed t ∧ tr = t ++ [.recv b]

theorem echo_lockStep :
    ProcessPartialRunsTo toyM echo idle (fun _ => False)
      (always := fun s tr => LockStep tr ∧ Responsive toyM echo ready handled s tr) := by
  intro s tr h
  have hR := echo_responsive s tr h
  refine ⟨⟨?_, hR.1⟩, hR.2⟩
  rcases echo_reach_inv h with ⟨_, hE⟩ | ⟨b, t, _, hE, rfl⟩
  · exact .inl hE
  · exact .inr ⟨t, b, hE, rfl⟩

theorem not_lockStep_recv_recv : ¬ LockStep [.recv 0, .recv 0] := by
  rintro (h | ⟨t, b, hE, h⟩)
  · simp [Echoed] at h
  · have hl := congrArg List.length h
    rcases t with _ | ⟨x, _ | ⟨y, _⟩⟩
    · simp at hl
    · simp at h; obtain ⟨rfl, _⟩ := h; simp [Echoed] at hE
    · simp at hl

theorem buffering_not_lockStep (post : ProcessOutcome → Prop) :
    ¬ ProcessPartialRunsTo toyM buffering idle post (always := fun _ tr => LockStep tr) := by
  intro h
  have h1 : ToySteps buffering idle ⟨1, [0], .Running⟩ [.recv 0] := by
    simpa using ToySteps.snoc (ToySteps.refl idle) (buffering.read1 0)
  have h2 := ToySteps.snoc h1 (buffering.read2 0 0)
  exact not_lockStep_recv_recv (h _ _ h2).1

/-! ## `Arm64.Process.Responsive` is the `arm64Machine` instance -/

example (prog : Arm64.Program) {Request : Type}
    (rdy : Arm64.State → List Arm64.Effect → Request → Prop)
    (hd : Arm64.State → List Arm64.Effect → Request → Arm64.State → List Arm64.Effect → Prop)
    (s : Arm64.State) (tr : List Arm64.Effect) :
    Arm64.Process.Responsive prog rdy hd s tr ↔
      AsmCore.Process.Responsive Arm64.Process.arm64Machine prog rdy hd s tr :=
  Iff.rfl

/-! ## Axiom audit (no `sorryAx`, no `bv_decide` / `native_decide` certificates) -/

/-- info: 'Arm64.Testing.ServerResponsive.echo_responsive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms echo_responsive
/-- info: 'Arm64.Testing.ServerResponsive.silent_not_responsive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms silent_not_responsive
/-- info: 'Arm64.Testing.ServerResponsive.buffering_not_responsive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms buffering_not_responsive
/--
info: 'Arm64.Testing.ServerResponsive.silent_passes_with_zeroStep_handled' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms silent_passes_with_zeroStep_handled
/--
info: 'Arm64.Testing.ServerResponsive.silent_passes_with_unsat_ready' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in #print axioms silent_passes_with_unsat_ready
/-- info: 'Arm64.Testing.ServerResponsive.echoStutter_not_responsive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms echoStutter_not_responsive
/-- info: 'Arm64.Testing.ServerResponsive.echo_lockStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms echo_lockStep
/-- info: 'Arm64.Testing.ServerResponsive.buffering_not_lockStep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms buffering_not_lockStep

end Arm64.Testing.ServerResponsive

end
