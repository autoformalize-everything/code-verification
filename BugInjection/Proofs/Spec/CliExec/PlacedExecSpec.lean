/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import ProofLib.Core.FastExec.FastFs
public import ProofLib.Arm64.FastExec.Runner
public import ProofLib.Arm64.FastExec.Chunked
public import LibsignalBinary.Specifications.SignalSession.CliProcess
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import BugInjection.Framework.DirectElfCompat
public import BugInjection.Proofs.Spec.CliExec.FastCliInputs

/-!
# Specification Bridge for `libsignal-cli` Fast Execution (`PlacedExecSpec`)

Connects `FastCliInputs` and `ProofLib.{Core,Arm64}.FastExec` (`FastFs`, `Arm64PartialFastState`,
`FastOutcomeAgrees`, `PartialReachable`, `checkPartialExitedExcluding`, `checkExitedOutcome`,
`checkPartialAborted`) to `CryptoVerification.SignalSession` (`Inputs`, `cliProcessInputs`,
`fsView`, `filesOf`, `OutcomeMatchesProcess`, `cliAbortStderrBanners`, `CliRunsTo`, `cliRun`, and
`cliRunElf`).
-/

namespace Symbolic.BugInjection.Proofs.CliExec.PlacedExecSpec

public section

set_option autoImplicit false

open Arm64 (Effect ExecStatus FsPath FsState Program State StepReaches StepReachesTrace Steps
  normalizePath)
open Arm64.Process (ElfImage ProcessExitsWith ProcessInputs ProcessOutcome ProcessRunsTo
  ProcessTerminatedOutcome initFsState)
open CryptoVerification.SignalSession (
  CliElfAddrs CliRunsTo Inputs Outcome OutcomeMatchesProcess cliAbortStderrBanners cliProcessInputs
  cliProgElf cliRun cliRunElf filesOf fsView rustPanicBanner stdioPaths
)
open ProofLib.Core.FastExec (FastFs)
open ProofLib.Arm64.FastExec (
  Arm64PartialFastState FastOutcomeAgrees PartialReachable checkExitedOutcome
  checkExitedOutcome_sound checkPartialAborted checkPartialAborted_sound
  checkPartialExitedExcluding checkPartialExitedExcluding_sound isTerminatedStatus
  processRunsTo_of_partialReachable_terminated processRunsTo_of_stepReaches_terminated
  stepReaches_mono
)
open Symbolic.BugInjection.Proofs.CliExec.FastCliInputs (FastCliInputs)

/-! ## 1. Input Conversion & Libsignal Constants -/

/-- Convert a spec-free `FastCliInputs` record to `CryptoVerification.SignalSession.Inputs`. -/
@[expose] def toCliInputs (r : FastCliInputs) : Inputs where
  argv  := r.argv
  dirs  := r.dirs
  files := r.files
  stdin := r.stdin

theorem cliProcessInputs_toCliInputs (r : FastCliInputs) :
    cliProcessInputs (toCliInputs r) = r.toProcessInputs := rfl

/-- Linux `SIGABRT` signal number (`6`). -/
@[expose] def sigAbrt : BitVec 7 := 6#7

/-- Spec-free copy of `stdioPaths` hidden by `fsView`. -/
@[expose] def fastStdioPaths : List String :=
  ["<stdin>", "<stdout>", "<stderr>"]

theorem fastStdioPaths_eq : fastStdioPaths = stdioPaths := rfl

/-- Libsignal Rust first-panic `stderr` banner matching `rustPanicBanner`. -/
@[expose] def fastRustPanicBanner (loc msg : String) : List (BitVec 8) :=
  rustPanicBanner loc msg

theorem fastRustPanicBanner_eq : fastRustPanicBanner = rustPanicBanner := rfl

/-- Finite set of allowed `SIGABRT` `stderr` banners matching `cliAbortStderrBanners`. -/
@[expose] def fastAbortStderrBanners : List (List (BitVec 8)) :=
  cliAbortStderrBanners

theorem fastAbortStderrBanners_eq : fastAbortStderrBanners = cliAbortStderrBanners := rfl

/-! ## 2. `FastFs` ↔ `fsView` / `filesOf` Bridges -/

private theorem fsView_eq_if_optEntryBytes (fs : FsState) (p : String) :
    fsView fs p =
      if (stdioPaths.map normalizePath).contains (normalizePath p) then none
      else FastFs.optEntryBytes? (fs.files p) := by
  unfold fsView
  simp only [List.contains_iff_mem]
  split
  · rfl
  · exact (FastFs.optEntryBytes?_eq_match (fs.files p)).symm

theorem fsView_eq_filesOf_of_matchesFiles {ff : FastFs} {fs : FsState}
    {expected : List (String × List (BitVec 8))}
    (hag : ff.Agrees fs) (hm : ff.matchesFiles expected = true) :
    fsView fs = filesOf expected := by
  funext p
  unfold filesOf
  rw [fsView_eq_if_optEntryBytes, fsView_eq_if_optEntryBytes,
    FastFs.matchesFiles_sound hag hm p]

theorem fsView_eq_filesOf_of_matchesFilesExcluding {ff : FastFs} {fs : FsState}
    {expected : List (String × List (BitVec 8))}
    (hag : ff.Agrees fs) (hm : ff.matchesFilesExcluding fastStdioPaths expected = true) :
    fsView fs = filesOf expected := by
  funext p
  unfold filesOf
  rw [fsView_eq_if_optEntryBytes, fsView_eq_if_optEntryBytes, ← fastStdioPaths_eq]
  exact FastFs.matchesFilesExcluding_sound hag hm p

/-! ## 3. Terminal Outcome Checkers & `OutcomeMatchesProcess` Bridges -/

/-- Decidable check that `ps` exited with `code`, wrote exact `expectedStdout` and empty `stderr`,
and left all non-stdio regular files matching `expectedFiles` (`fsView out.fs = filesOf expectedFiles`). -/
@[expose] def checkCliPartialExited (ps : Arm64PartialFastState) (code : BitVec 64)
    (expectedStdout : List (BitVec 8)) (expectedFiles : List (String × List (BitVec 8))) : Bool :=
  checkPartialExitedExcluding ps code expectedStdout fastStdioPaths expectedFiles &&
  FastFs.checkStderr ps.fs.trace []

/-- Decidable check that `ps` exited with code `0`, wrote exact `expectedStdout` and empty `stderr`,
and left all non-stdio regular files matching `expectedFiles`. -/
@[expose] def checkCliPartialExited0 (ps : Arm64PartialFastState)
    (expectedStdout : List (BitVec 8)) (expectedFiles : List (String × List (BitVec 8))) : Bool :=
  checkCliPartialExited ps 0#64 expectedStdout expectedFiles

/-- Decidable check that `ps` aborted via `SIGABRT` with empty `stdout` and `stderr` in
`cliAbortStderrBanners`. -/
@[expose] def checkCliPartialAborted (ps : Arm64PartialFastState) : Bool :=
  checkPartialAborted ps cliAbortStderrBanners &&
  FastFs.checkStdout ps.fs.trace []

theorem checkCliPartialExited_sound {ps : Arm64PartialFastState} {code : BitVec 64}
    {expectedStdout : List (BitVec 8)} {expectedFiles : List (String × List (BitVec 8))}
    (h : checkCliPartialExited ps code expectedStdout expectedFiles = true) :
    ps.fs.status = .Exited code ∧
    isTerminatedStatus ps.fs.status = true ∧
    ∀ out, FastOutcomeAgrees ps out →
      OutcomeMatchesProcess
        (.exited (code.toNat % 256) expectedStdout (filesOf expectedFiles)) out := by
  unfold checkCliPartialExited at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hex, herr⟩ := h
  obtain ⟨hst, hterm, hpost⟩ := checkPartialExitedExcluding_sound hex
  refine ⟨hst, hterm, fun out hoag => ?_⟩
  obtain ⟨hcode, hsig, hout, _⟩ := hpost out hoag
  have hfiles_chk : ps.fs.fs.matchesFilesExcluding fastStdioPaths expectedFiles = true := by
    unfold checkPartialExitedExcluding at hex
    simp only [Bool.and_eq_true] at hex
    exact hex.2
  refine ⟨hsig, ?_, hout, hoag.checkStderr_sound herr,
    fsView_eq_filesOf_of_matchesFilesExcluding hoag.fs_agrees hfiles_chk⟩
  rw [hcode]

theorem checkCliPartialExited0_sound {ps : Arm64PartialFastState}
    {expectedStdout : List (BitVec 8)} {expectedFiles : List (String × List (BitVec 8))}
    (h : checkCliPartialExited0 ps expectedStdout expectedFiles = true) :
    ps.fs.status = .Exited 0#64 ∧
    isTerminatedStatus ps.fs.status = true ∧
    ∀ out, FastOutcomeAgrees ps out →
      OutcomeMatchesProcess (.exited 0 expectedStdout (filesOf expectedFiles)) out :=
  checkCliPartialExited_sound h

theorem outcomeMatchesProcess_of_checkExitedOutcome {ps : Arm64PartialFastState}
    {code : BitVec 64} {expectedStdout : List (BitVec 8)}
    {expectedFiles : List (String × List (BitVec 8))}
    (h : checkExitedOutcome ps code expectedStdout [] expectedFiles = true) :
    ps.fs.status = .Exited code ∧
    isTerminatedStatus ps.fs.status = true ∧
    ∀ out, FastOutcomeAgrees ps out →
      OutcomeMatchesProcess
        (.exited (code.toNat % 256) expectedStdout (filesOf expectedFiles)) out := by
  obtain ⟨hst, hterm, hpost⟩ := checkExitedOutcome_sound h
  have hfiles_chk : ps.fs.fs.matchesFiles expectedFiles = true := by
    unfold checkExitedOutcome at h
    simp only [Bool.and_eq_true] at h
    exact h.2
  refine ⟨hst, hterm, fun out hoag => ?_⟩
  obtain ⟨hcode, hsig, hout, herr, _⟩ := hpost out hoag
  refine ⟨hsig, ?_, hout, herr, fsView_eq_filesOf_of_matchesFiles hoag.fs_agrees hfiles_chk⟩
  rw [hcode]

theorem checkCliPartialAborted_sound {ps : Arm64PartialFastState}
    (h : checkCliPartialAborted ps = true) :
    ps.fs.status = .Signaled sigAbrt ∧
    isTerminatedStatus ps.fs.status = true ∧
    ∀ out, FastOutcomeAgrees ps out → OutcomeMatchesProcess .aborted out := by
  unfold checkCliPartialAborted at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨hab, hout⟩ := h
  obtain ⟨hst, hterm, hpost⟩ := checkPartialAborted_sound hab
  refine ⟨hst, hterm, fun out hoag => ?_⟩
  obtain ⟨hcode, hsig, herr⟩ := hpost out hoag
  exact ⟨hsig, hcode, hoag.checkStdout_sound hout, herr⟩

/-! ## 4. `CliRunsTo` Uniqueness, `cliRun` / `cliRunElf`, and `ProcessExitsWith` Lifting -/

private theorem processTerminatedOutcome_unique {sf : State} {out₁ out₂ : ProcessOutcome}
    (h₁ : ProcessTerminatedOutcome sf out₁) (h₂ : ProcessTerminatedOutcome sf out₂) :
    out₁ = out₂ := by
  rcases h₁ with ⟨code₁, hst₁, rfl⟩ | ⟨sig₁, hst₁, rfl⟩ <;>
    rcases h₂ with ⟨code₂, hst₂, rfl⟩ | ⟨sig₂, hst₂, rfl⟩ <;>
    rw [hst₁] at hst₂ <;> cases hst₂ <;> rfl

private theorem processTerminatedOutcome_not_running {sf : State} {out : ProcessOutcome}
    (h : ProcessTerminatedOutcome sf out) : sf.status ≠ .Running := by
  rcases h with ⟨_, hst, _⟩ | ⟨_, hst, _⟩ <;>
    (intro hr; change sf.status = _ at hst; rw [hr] at hst; cases hst)

private theorem outcomeMatchesProcess_unique {o₁ o₂ : Outcome} {out : ProcessOutcome}
    (h₁ : OutcomeMatchesProcess o₁ out) (h₂ : OutcomeMatchesProcess o₂ out) : o₁ = o₂ := by
  cases o₁ <;> cases o₂
  · rcases h₁ with ⟨_, rfl, rfl, _, rfl⟩; rcases h₂ with ⟨_, rfl, rfl, _, rfl⟩; rfl
  · rcases h₁ with ⟨hs₁, _⟩; rcases h₂ with ⟨hs₂, _⟩; rw [hs₁] at hs₂; cases hs₂
  · rcases h₁ with ⟨hs₁, _⟩; rcases h₂ with ⟨hs₂, _⟩; rw [hs₁] at hs₂; cases hs₂
  · rfl

private theorem stepReachesTrace_outcome_unique {o₁ o₂ : Outcome} {s : State} {tr : List Effect}
    (h₁ : StepReachesTrace Program.pureMem
      (fun sf _ => (∃ out, ProcessTerminatedOutcome sf out ∧ OutcomeMatchesProcess o₁ out ∧ True) ∨
        (sf.status = .OutOfMemory ∧ False)) s tr)
    (h₂ : StepReachesTrace Program.pureMem
      (fun sf _ => (∃ out, ProcessTerminatedOutcome sf out ∧ OutcomeMatchesProcess o₂ out ∧ True) ∨
        (sf.status = .OutOfMemory ∧ False)) s tr) :
    o₁ = o₂ := by
  induction h₁ with
  | here hd1 =>
    rcases hd1 with ⟨out1, hterm1, hobs1, _⟩ | ⟨_, hfalse⟩
    · cases h₂ with
      | here hd2 =>
        rcases hd2 with ⟨out2, hterm2, hobs2, _⟩ | ⟨_, hfalse⟩
        · cases processTerminatedOutcome_unique hterm1 hterm2
          exact outcomeMatchesProcess_unique hobs1 hobs2
        · exact False.elim hfalse
      | step hrun2 _ _ => exact absurd hrun2 (processTerminatedOutcome_not_running hterm1)
    · exact False.elim hfalse
  | step hrun1 hprog1 _ ih =>
    cases h₂ with
    | here hd2 =>
      rcases hd2 with ⟨_, hterm2, _, _⟩ | ⟨_, hfalse⟩
      · exact absurd hrun1 (processTerminatedOutcome_not_running hterm2)
      · exact False.elim hfalse
    | step _ _ hnext2 =>
      obtain ⟨s', hs'⟩ := hprog1
      exact ih s' hs' (hnext2 s' hs')

/-- `CliRunsTo` uniquely determines the CLI `Outcome` for given `elf` and `inp`. -/
theorem cliRunsTo_unique {elf : ElfImage} {inp : Inputs} {o₁ o₂ : Outcome}
    (h₁ : CliRunsTo elf inp o₁) (h₂ : CliRunsTo elf inp o₂) : o₁ = o₂ := by
  rcases h₁ with ⟨s0, hLoad₁, hRuns₁⟩
  rcases h₂ with ⟨_, hLoad₂, hRuns₂⟩
  rw [hLoad₁] at hLoad₂; cases hLoad₂
  exact stepReachesTrace_outcome_unique hRuns₁ hRuns₂

theorem cliRun_eq_some {elf : ElfImage} {inp : Inputs} {o : Outcome}
    (h : CliRunsTo elf inp o) : cliRun elf inp = some o := by
  unfold cliRun
  split
  · next hex => exact congrArg some (cliRunsTo_unique (Classical.choose_spec hex) h)
  · next hne => exact absurd ⟨o, h⟩ hne

theorem cliRunElf_eq_some {elf : ElfImage} {addrs : CliElfAddrs} {inp : Inputs} {o : Outcome}
    (h : CliRunsTo elf inp o) : cliRunElf elf addrs inp = some o :=
  cliRun_eq_some h

/-- Extract a concrete `ProcessExitsWith` witness from any non-OOM `ProcessRunsTo` derivation. -/
theorem exists_processExitsWith_of_processRunsTo
    {s0 : State} {post : ProcessOutcome → Prop}
    (h : ProcessRunsTo Program.pureMem s0 post (fun _ => False)) :
    ∃ out, ProcessExitsWith Program.pureMem s0 out ∧ post out := by
  have haux : ∀ {s : State} {tr : List Effect},
      StepReachesTrace Program.pureMem
        (fun sf _ => (∃ out, ProcessTerminatedOutcome sf out ∧ post out ∧ True) ∨
          (sf.status = .OutOfMemory ∧ False)) s tr →
      ∃ out, ProcessExitsWith Program.pureMem s out ∧ post out := by
    intro s tr hsr
    induction hsr with
    | here hd =>
      rcases hd with ⟨out, hterm, hp, _⟩ | ⟨_, hfalse⟩
      · exact ⟨out, ⟨_, .refl _, hterm⟩, hp⟩
      · exact False.elim hfalse
    | step _ hprog _ ih =>
      obtain ⟨s', hstep⟩ := hprog
      obtain ⟨out, ⟨sf, hsteps, hterm⟩, hp⟩ := ih s' hstep
      exact ⟨out, ⟨sf, .step hstep hsteps, hterm⟩, hp⟩
  exact haux h

/-- Construct a `ProcessTerminatedOutcome` and `FastOutcomeAgrees` witness from `ps.Agrees ρ sf`
when `ps.fs.status` is `.Exited` or `.Signaled`. -/
theorem exists_terminatedOutcome_of_agrees {ρ : Nat → BitVec 64}
    {ps : Arm64PartialFastState} {sf : State}
    (hag : ps.Agrees ρ sf) (hterm : isTerminatedStatus ps.fs.status = true) :
    ∃ out : ProcessOutcome,
      ProcessTerminatedOutcome sf out ∧ FastOutcomeAgrees ps out := by
  cases hst : ps.fs.status with
  | Exited code =>
    refine ⟨ProcessOutcome.ofOsState code sf.os, Or.inl ⟨code, hag.status.trans hst, rfl⟩, ?_⟩
    refine ⟨?_, ?_, hag.fs, ?_, ?_⟩
    · simp [ProcessOutcome.ofOsState, hag.trace, FastFs.stdoutBytes_eq_traceStreamBytes]
    · simp [ProcessOutcome.ofOsState, hag.trace, FastFs.stderrBytes_eq_traceStreamBytes]
    · intro c hc
      rw [hst] at hc; injection hc with hc; subst hc
      exact ⟨rfl, rfl⟩
    · intro sig hs; rw [hst] at hs; cases hs
  | Signaled sig =>
    refine ⟨ProcessOutcome.ofOsSignal sig sf.os, Or.inr ⟨sig, hag.status.trans hst, rfl⟩, ?_⟩
    refine ⟨?_, ?_, hag.fs, ?_, ?_⟩
    · simp [ProcessOutcome.ofOsSignal, hag.trace, FastFs.stdoutBytes_eq_traceStreamBytes]
    · simp [ProcessOutcome.ofOsSignal, hag.trace, FastFs.stderrBytes_eq_traceStreamBytes]
    · intro c hc; rw [hst] at hc; cases hc
    · intro s' hs
      rw [hst] at hs; injection hs with hs; subst hs
      exact ⟨rfl, rfl⟩
  | _ => rw [hst] at hterm; cases hterm

/-- Lift a `StepReaches` derivation reaching `psFinal` (with terminated status and
`OutcomeMatchesProcess o`) to `cliRun elf inp = some o`. -/
theorem cliRun_of_stepReaches_terminated
    {elf : ElfImage} {inp : Inputs} {s0 : State} {psFinal : Arm64PartialFastState} {o : Outcome}
    (hload : elf.loadState (cliProcessInputs inp) = .ok s0)
    (hreach : StepReaches Program.pureMem (fun sf => ∃ ρ, psFinal.Agrees ρ sf) s0)
    (hterm : isTerminatedStatus psFinal.fs.status = true)
    (hpost : ∀ out, FastOutcomeAgrees psFinal out → OutcomeMatchesProcess o out) :
    cliRun elf inp = some o := by
  refine cliRun_eq_some ⟨s0, hload, processRunsTo_of_stepReaches_terminated ?_⟩
  refine stepReaches_mono ?_ hreach
  intro sf ⟨ρ, hag⟩
  obtain ⟨out, hto, hoag⟩ := exists_terminatedOutcome_of_agrees hag hterm
  exact Or.inl ⟨out, hto, hpost out hoag⟩

theorem cliRunElf_of_stepReaches_terminated
    {elf : ElfImage} {addrs : CliElfAddrs} {inp : Inputs} {s0 : State}
    {psFinal : Arm64PartialFastState} {o : Outcome}
    (hload : elf.loadState (cliProcessInputs inp) = .ok s0)
    (hreach : StepReaches Program.pureMem (fun sf => ∃ ρ, psFinal.Agrees ρ sf) s0)
    (hterm : isTerminatedStatus psFinal.fs.status = true)
    (hpost : ∀ out, FastOutcomeAgrees psFinal out → OutcomeMatchesProcess o out) :
    cliRunElf elf addrs inp = some o :=
  cliRun_of_stepReaches_terminated hload hreach hterm hpost

/-- Lift a composed `PartialReachable ps0 psFinal` chain to `cliRun elf inp = some o`. -/
theorem cliRun_of_partialReachable_terminated
    {elf : ElfImage} {inp : Inputs} {ρ0 : Nat → BitVec 64} {s0 : State}
    {ps0 psFinal : Arm64PartialFastState} {o : Outcome}
    (hload : elf.loadState (cliProcessInputs inp) = .ok s0)
    (hag0 : ps0.Agrees ρ0 s0)
    (hreach : PartialReachable ps0 psFinal)
    (hterm : isTerminatedStatus psFinal.fs.status = true)
    (hpost : ∀ out, FastOutcomeAgrees psFinal out → OutcomeMatchesProcess o out) :
    cliRun elf inp = some o :=
  cliRun_eq_some ⟨s0, hload,
    processRunsTo_of_partialReachable_terminated (oom := fun _ => False) hag0 hreach hterm hpost⟩

theorem cliRunElf_of_partialReachable_exited
    {elf : ElfImage} {addrs : CliElfAddrs} {inp : Inputs} {ρ0 : Nat → BitVec 64} {s0 : State}
    {ps0 psFinal : Arm64PartialFastState} {code : BitVec 64}
    {expectedStdout : List (BitVec 8)} {expectedFiles : List (String × List (BitVec 8))}
    (hload : elf.loadState (cliProcessInputs inp) = .ok s0)
    (hag0 : ps0.Agrees ρ0 s0)
    (hreach : PartialReachable ps0 psFinal)
    (hchk : checkCliPartialExited psFinal code expectedStdout expectedFiles = true) :
    cliRunElf elf addrs inp =
      some (.exited (code.toNat % 256) expectedStdout (filesOf expectedFiles)) := by
  obtain ⟨_, hterm, hpost⟩ := checkCliPartialExited_sound hchk
  exact cliRun_of_partialReachable_terminated hload hag0 hreach hterm hpost

theorem cliRunElf_of_partialReachable_exited0
    {elf : ElfImage} {addrs : CliElfAddrs} {inp : Inputs} {ρ0 : Nat → BitVec 64} {s0 : State}
    {ps0 psFinal : Arm64PartialFastState}
    {expectedStdout : List (BitVec 8)} {expectedFiles : List (String × List (BitVec 8))}
    (hload : elf.loadState (cliProcessInputs inp) = .ok s0)
    (hag0 : ps0.Agrees ρ0 s0)
    (hreach : PartialReachable ps0 psFinal)
    (hchk : checkCliPartialExited0 psFinal expectedStdout expectedFiles = true) :
    cliRunElf elf addrs inp = some (.exited 0 expectedStdout (filesOf expectedFiles)) :=
  cliRunElf_of_partialReachable_exited hload hag0 hreach hchk

theorem cliRunElf_of_partialReachable_aborted
    {elf : ElfImage} {addrs : CliElfAddrs} {inp : Inputs} {ρ0 : Nat → BitVec 64} {s0 : State}
    {ps0 psFinal : Arm64PartialFastState}
    (hload : elf.loadState (cliProcessInputs inp) = .ok s0)
    (hag0 : ps0.Agrees ρ0 s0)
    (hreach : PartialReachable ps0 psFinal)
    (hchk : checkCliPartialAborted psFinal = true) :
    cliRunElf elf addrs inp = some .aborted := by
  obtain ⟨_, hterm, hpost⟩ := checkCliPartialAborted_sound hchk
  exact cliRun_of_partialReachable_terminated hload hag0 hreach hterm hpost

end

end Symbolic.BugInjection.Proofs.CliExec.PlacedExecSpec
