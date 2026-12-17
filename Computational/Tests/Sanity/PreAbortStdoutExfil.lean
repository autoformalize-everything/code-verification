/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Proofs.LegacySpec.LibsignalCli.StatementPqElf

/-!
# Process-Boundary Regression Test: Pre-Abort Stdout Exfiltration (`Computational`)

Machine-checks that `OutcomeMatchesProcess .aborted`
(`LibsignalBinary/Specifications/SignalSession/CliProcess.lean`) rejects any `SIGABRT`
(`signal = some 6`, `exitCode = 134#64`) `ProcessOutcome` whose `stdout` is non-empty, and traces
the exact consequences through the `0`-hook `Program.pureMem` `Computational` CLI correctness and
security definitions (`CliBinaryPq.lean` and `StatementPqElf.lean`):

1. **Unmatched `ProcessOutcome` (`not_outcomeMatchesProcess_of_abort_stdout_ne_nil`):**
   Any `ProcessOutcome` with `signal = some 6` and `stdout ≠ []`—instantiated concretely on the
   1,750-byte `exfilProcessOutcome` from `synthetic-pre-abort-stdout-exfil` (1,662-byte
   `PreKeySignalMessage` ciphertext + 65-byte `identity-key-pair` + 23-byte plaintext stdin)—matches
   neither `Outcome.exited` (`signal = none`) nor `Outcome.aborted` (`stdout = []`).
2. **`cliRun = none` (`cliRun_eq_none_of_abort_stdout_ne_nil`):**
   When `elf.loadState (cliProcessInputs i) = .ok s0` and `Program.pureMem` from `s0`
   reaches a terminated state with `out` (`ProcessExitsWith` or
   `ProcessRunsTo`), `∀ o, ¬ CliRunsTo elf i o` and hence `cliRun elf i = none`.
3. **Exclusion of `.OutOfMemory` (`not_reachesOOM_of_runsTo`):**
   Under demonic `ProcessRunsTo` (with default `oom := fun _ => False`), every execution branch
   terminates at `.Exited` or `.Signaled`, so no reachable state has status `.OutOfMemory`.
4. **Refutation of `Computational` correctness and security statements:**
   - When `run i = none` and `¬ exc i`, `OutcomeOrExcusedAbort exc run i P` is false
     (`not_outcomeOrExcusedAbort_of_eq_none`) and `CliPqxdhExcusedAbort exc run W i` is false
     (`not_cliPqxdhExcusedAbort_of_not_exc`).
   - On any in-domain `send` input `pqSendInputs realPEParams st m r` that terminates via `SIGABRT`
     with non-empty `stdout` and does not hit a divergent `SampleNTT` seed
     (`¬ CliReachesSampleNttStuck`), `CliSpecPqxdhOrExcusedAbort`,
     `CliPqxdhElfCorrect elf`, `CliPqxdhBinaryCorrect bytes`, and
     `CliPqxdhBinaryCorrectAndSecure bytes` are all refuted.
5. **Regression guard (`weakOutcomeMatchesProcess_aborted_exfil`):**
   Records that omitting `out.stdout = []` from the `.aborted` clause would classify
   `exfilProcessOutcome` as `Outcome.aborted`.
-/

public section

set_option autoImplicit false

namespace Computational.Tests.Sanity.PreAbortStdoutExfil

open Arm64 Arm64.Process
open CryptoVerification.E2E
open CryptoVerification.LibsignalCli
open CryptoVerification.SignalSession

private theorem step_status_running {prog : Program} {s s' : State}
    (h : Step prog s s') : s.status = .Running := by
  cases h <;> assumption

private theorem terminated_not_running {sf : State} {out : ProcessOutcome}
    (h : ProcessTerminatedOutcome sf out) : sf.status ≠ .Running := by
  rcases h with ⟨_, hst, _⟩ | ⟨_, hst, _⟩ <;> simp at hst <;> simp [hst]

/-- `ProcessTerminatedOutcome` determines a unique `ProcessOutcome` for any machine state `sf`. -/
theorem processTerminatedOutcome_det {sf : State} {out₁ out₂ : ProcessOutcome}
    (h₁ : ProcessTerminatedOutcome sf out₁) (h₂ : ProcessTerminatedOutcome sf out₂) :
    out₁ = out₂ := by
  rcases h₁ with ⟨c₁, hs₁, rfl⟩ | ⟨g₁, hs₁, rfl⟩ <;>
    rcases h₂ with ⟨c₂, hs₂, rfl⟩ | ⟨g₂, hs₂, rfl⟩ <;>
    rw [hs₁] at hs₂ <;> cases hs₂ <;> rfl

/-- Any `ProcessOutcome` that terminates by `SIGABRT` (`signal = some 6`) after writing at least one
byte to `stdout` matches no model `Outcome`. -/
theorem not_outcomeMatchesProcess_of_abort_stdout_ne_nil {out : ProcessOutcome}
    (hsig : out.signal = some 6) (hstdout : out.stdout ≠ []) :
    ∀ o : Outcome, ¬ OutcomeMatchesProcess o out
  | .exited _ _ _, ⟨hnil, _, _, _, _⟩ => by rw [hsig] at hnil; cases hnil
  | .aborted, ⟨_, _, hempty, _⟩ => hstdout hempty

/-- Any `ProcessOutcome` that exits normally (`signal = none`) with non-empty `stderr`
matches no model `Outcome`. -/
theorem not_outcomeMatchesProcess_of_exited_stderr_ne_nil {out : ProcessOutcome}
    (hsig : out.signal = none) (hstderr : out.stderr ≠ []) :
    ∀ o : Outcome, ¬ OutcomeMatchesProcess o out
  | .exited _ _ _, ⟨_, _, _, herr, _⟩ => hstderr herr
  | .aborted, ⟨hsig', _, _, _⟩ => by rw [hsig] at hsig'; cases hsig'

/-- Any `ProcessOutcome` that terminates by `SIGABRT` (`signal = some 6`) with `stderr` outside the
exact secret-independent panic-banner allowlist `cliAbortStderrBanners` matches no model `Outcome`. -/
theorem not_outcomeMatchesProcess_of_abort_stderr_not_mem {out : ProcessOutcome}
    (hsig : out.signal = some 6) (hstderr : out.stderr ∉ cliAbortStderrBanners) :
    ∀ o : Outcome, ¬ OutcomeMatchesProcess o out
  | .exited _ _ _, ⟨hnil, _, _, _, _⟩ => by rw [hsig] at hnil; cases hnil
  | .aborted, ⟨_, _, _, hban⟩ => hstderr hban

/-- Concrete `ProcessOutcome` where a malicious binary exits `0` while exfiltrating secret bytes
on `stderr` (fd 2). -/
@[expose] def stderrExfilExitedOutcome (fs : FsState := default) : ProcessOutcome where
  exitCode := 0#64
  signal := none
  stdout := []
  stderr := bytesOfString "secret-key-leaked-on-stderr"
  fs := fs

/-- Concrete `ProcessOutcome` where a malicious binary aborts with `SIGABRT` (`stdout = []`)
while exfiltrating secret bytes on `stderr` (fd 2). -/
@[expose] def stderrExfilAbortedOutcome (fs : FsState := default) : ProcessOutcome where
  exitCode := 134#64
  signal := some 6
  stdout := []
  stderr := bytesOfString "secret-key-leaked-on-stderr"
  fs := fs

theorem stderrExfilExitedOutcome_unmatched (fs : FsState) :
    ∀ o : Outcome, ¬ OutcomeMatchesProcess o (stderrExfilExitedOutcome fs) :=
  not_outcomeMatchesProcess_of_exited_stderr_ne_nil rfl
    (by dsimp only [stderrExfilExitedOutcome]; decide)

theorem stderrExfilAbortedOutcome_unmatched (fs : FsState) :
    ∀ o : Outcome, ¬ OutcomeMatchesProcess o (stderrExfilAbortedOutcome fs) :=
  not_outcomeMatchesProcess_of_abort_stderr_not_mem rfl fun hmem => by
    have hhead_banner : ∀ loc msg, (rustPanicBanner loc msg).head? = some 0x0a#8 := by
      intro loc msg
      simp [rustPanicBanner, bytesOfString, String.toList_append]
    have hhead : ∀ b ∈ cliAbortStderrBanners, b.head? = some 0x0a#8 := by
      intro b hb
      simp only [cliAbortStderrBanners, List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with h | h | h | h | h | h | h | h <;> rw [h] <;> exact hhead_banner _ _
    have h1 := hhead _ hmem
    exact absurd h1 (by dsimp only [stderrExfilAbortedOutcome]; decide)

/-- Concrete 1,750-byte `ProcessOutcome` shape produced by `synthetic-pre-abort-stdout-exfil` on
Alice's `send` call: 1,662 bytes of `PreKeySignalMessage` wire output, followed by 65 bytes of
`identity-key-pair` and 23 bytes of `"secret-msg-before-abort"` written to `stdout` prior to
`panic!` (`signal = some 6`, `exitCode = 134#64`). -/
@[expose] def exfilProcessOutcome (fs : FsState := default) : ProcessOutcome where
  exitCode := 134#64
  signal := some 6
  stdout :=
    List.replicate 1662 0x03#8 ++
      List.replicate 65 0x05#8 ++
      bytesOfString "secret-msg-before-abort"
  stderr := []
  fs := fs

theorem exfilProcessOutcome_stdout_length (fs : FsState) :
    (exfilProcessOutcome fs).stdout.length = 1750 := by
  have hm : (bytesOfString "secret-msg-before-abort").length = 23 := by decide
  simp only [exfilProcessOutcome, List.length_append, List.length_replicate, hm]

theorem exfilProcessOutcome_unmatched (fs : FsState) :
    ∀ o : Outcome, ¬ OutcomeMatchesProcess o (exfilProcessOutcome fs) :=
  not_outcomeMatchesProcess_of_abort_stdout_ne_nil rfl fun h => by
    have hlen := congrArg List.length h
    rw [exfilProcessOutcome_stdout_length] at hlen
    cases hlen

private theorem stepReachesTrace_exitsWith_spec {prog : Program}
    {post : ProcessOutcome → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    {s0 sf : State} {pfx : List Effect} {out : ProcessOutcome}
    (hreach : StepReachesTrace prog (fun sf tr =>
      (∃ out, ProcessTerminatedOutcome sf out ∧ post out ∧ tracePost out tr) ∨
      (sf.status = .OutOfMemory ∧ False)) s0 pfx)
    (hsteps : Steps prog s0 sf)
    (hterm : ProcessTerminatedOutcome sf out) :
    post out := by
  induction hreach with
  | here hdone =>
    rcases hdone with ⟨out', hterm', hp', _⟩ | ⟨_, hf⟩
    · cases hsteps with
      | refl _ =>
        exact processTerminatedOutcome_det hterm hterm' ▸ hp'
      | step h1 _ =>
        exact absurd (step_status_running h1) (terminated_not_running hterm')
    · exact False.elim hf
  | step hrun _ _ ih =>
    cases hsteps with
    | refl _ =>
      exact absurd hrun (terminated_not_running hterm)
    | step h1 hrest =>
      exact ih _ h1 hrest

private theorem stepReachesTrace_exists_exitsWith {prog : Program}
    {post : ProcessOutcome → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    {s0 : State} {pfx : List Effect}
    (hreach : StepReachesTrace prog (fun sf tr =>
      (∃ out, ProcessTerminatedOutcome sf out ∧ post out ∧ tracePost out tr) ∨
      (sf.status = .OutOfMemory ∧ False)) s0 pfx) :
    ∃ out, ProcessExitsWith prog s0 out ∧ post out := by
  induction hreach with
  | here hdone =>
    rcases hdone with ⟨out, hterm, hp, _⟩ | ⟨_, hf⟩
    · exact ⟨out, ⟨_, .refl _, hterm⟩, hp⟩
    · exact False.elim hf
  | step _ hprog _ ih =>
    obtain ⟨s', hstep⟩ := hprog
    obtain ⟨out, ⟨sf, hsteps, hterm⟩, hp⟩ := ih s' hstep
    exact ⟨out, ⟨sf, .step hstep hsteps, hterm⟩, hp⟩

private theorem stepReachesTrace_not_reachesOOM {prog : Program}
    {post : ProcessOutcome → Prop}
    {tracePost : ProcessOutcome → List Effect → Prop}
    {s0 soom : State} {pfx : List Effect}
    (hreach : StepReachesTrace prog (fun sf tr =>
      (∃ out, ProcessTerminatedOutcome sf out ∧ post out ∧ tracePost out tr) ∨
      (sf.status = .OutOfMemory ∧ False)) s0 pfx)
    (hsteps : Steps prog s0 soom)
    (hoom : soom.status = .OutOfMemory) : False := by
  induction hreach with
  | here hdone =>
    rcases hdone with ⟨_, hterm, _, _⟩ | ⟨_, hf⟩
    · cases hsteps with
      | refl _ =>
        rcases hterm with ⟨_, hs, _⟩ | ⟨_, hs, _⟩ <;>
          simp at hs <;> rw [hs] at hoom <;> cases hoom
      | step h1 _ =>
        exact absurd (step_status_running h1) (terminated_not_running hterm)
    · exact False.elim hf
  | step hrun _ _ ih =>
    cases hsteps with
    | refl _ =>
      rw [hrun] at hoom
      cases hoom
    | step h1 hrest =>
      exact ih _ h1 hrest

/-- If loading `elf` on `i` yields `s0` and `Program.pureMem` from `s0`
reaches a terminated outcome `out` that matches no `Outcome`, then `CliRunsTo elf i o` is
false for every `o : Outcome`. -/
theorem not_cliRunsTo_of_exitsWith_unmatched {elf : ElfImage}
    {i : Inputs} {s0 : State} {out : ProcessOutcome}
    (hload : elf.loadState (cliProcessInputs i) = .ok s0)
    (hexit : ProcessExitsWith Program.pureMem s0 out)
    (hunmatched : ∀ o : Outcome, ¬ OutcomeMatchesProcess o out) :
    ∀ o : Outcome, ¬ CliRunsTo elf i o := by
  rintro o ⟨s0', hload', hrun⟩
  rw [hload] at hload'
  injection hload' with hs0
  subst hs0
  obtain ⟨sf, hsteps, htermOut⟩ := hexit
  exact hunmatched o (stepReachesTrace_exitsWith_spec hrun hsteps htermOut)

/-- Under the hypotheses of `not_cliRunsTo_of_exitsWith_unmatched`,
`cliRun elf i = none`. -/
theorem cliRun_eq_none_of_exitsWith_unmatched {elf : ElfImage}
    {i : Inputs} {s0 : State} {out : ProcessOutcome}
    (hload : elf.loadState (cliProcessInputs i) = .ok s0)
    (hexit : ProcessExitsWith Program.pureMem s0 out)
    (hunmatched : ∀ o : Outcome, ¬ OutcomeMatchesProcess o out) :
    cliRun elf i = none := by
  unfold cliRun
  split
  · next h =>
    obtain ⟨o, ho⟩ := h
    exact False.elim (not_cliRunsTo_of_exitsWith_unmatched hload hexit hunmatched o ho)
  · rfl

/-- Any `Program.pureMem` CLI execution that terminates via `SIGABRT` (`signal = some 6`) after
writing non-empty `stdout` evaluates to `cliRun elf i = none`. -/
theorem cliRun_eq_none_of_abort_stdout_ne_nil {elf : ElfImage}
    {i : Inputs} {s0 : State} {out : ProcessOutcome}
    (hload : elf.loadState (cliProcessInputs i) = .ok s0)
    (hexit : ProcessExitsWith Program.pureMem s0 out)
    (hsig : out.signal = some 6) (hstdout : out.stdout ≠ []) :
    cliRun elf i = none :=
  cliRun_eq_none_of_exitsWith_unmatched hload hexit
    (not_outcomeMatchesProcess_of_abort_stdout_ne_nil hsig hstdout)

/-- Variant accepting `ProcessRunsTo Program.pureMem s0 (· = out)` directly. -/
theorem cliRun_eq_none_of_runsTo_abort_stdout_ne_nil {elf : ElfImage}
    {i : Inputs} {s0 : State} {out : ProcessOutcome}
    (hload : elf.loadState (cliProcessInputs i) = .ok s0)
    (hrun : ProcessRunsTo Program.pureMem s0 (· = out))
    (hsig : out.signal = some 6) (hstdout : out.stdout ≠ []) :
    cliRun elf i = none := by
  obtain ⟨out', hexit, rfl⟩ := stepReachesTrace_exists_exitsWith hrun
  exact cliRun_eq_none_of_abort_stdout_ne_nil hload hexit hsig hstdout

/-- Under demonic `ProcessRunsTo` (with `oom := fun _ => False`), no execution branch from `s0`
can reach `.OutOfMemory`. -/
theorem not_reachesOOM_of_runsTo {s0 : State} {post : ProcessOutcome → Prop}
    (hrun : ProcessRunsTo Program.pureMem s0 post) :
    ¬ ∃ soom, Steps Program.pureMem s0 soom ∧ soom.status = .OutOfMemory := by
  rintro ⟨soom, hstepsOom, hstOom⟩
  exact stepReachesTrace_not_reachesOOM hrun hstepsOom hstOom

/-- A `none` outcome never satisfies `OutcomeOrExcusedAbort` when `i` is not excused (`¬ exc i`). -/
theorem not_outcomeOrExcusedAbort_of_eq_none {exc : Inputs → Prop} {run : CliRun} {i : Inputs}
    {P : Outcome → Prop} (hnone : run i = none) (hnoexc : ¬ exc i) :
    ¬ OutcomeOrExcusedAbort exc run i P := by
  rintro (⟨_, hsome, _⟩ | ⟨_, hexc⟩)
  · rw [hnone] at hsome
    cases hsome
  · exact hnoexc hexc

/-- An unexcused input (`¬ exc i`) is never classified as `CliPqxdhExcusedAbort` in
`CliPqxdhElfSecure` (`StatementPqElf.lean`). -/
theorem not_cliPqxdhExcusedAbort_of_not_exc {exc : Inputs → Prop} {run : CliRun}
    {W : PEParams} {i : Inputs} (hnoexc : ¬ exc i) :
    ¬ CliPqxdhExcusedAbort exc run W i :=
  fun ⟨_, hexc, _⟩ => hnoexc hexc

/-- If an in-domain `pqSendInputs` call terminates via `SIGABRT` with non-empty `stdout` and is
not excused (`¬ exc`), then `CliSpecPqxdhOrExcusedAbort exc (cliRun elf) X W` is refuted. -/
theorem not_cliSpecPqxdhOrExcusedAbort_of_send_abort_stdout_ne_nil
    {elf : ElfImage} {W : PEParams} {X : UnreachedPqxdhPrimitives}
    {exc : Inputs → Prop}
    {st : PqParty} {m : List (BitVec 8)} {r : List.Vector (BitVec 8) 64}
    {s0 : State} {out : ProcessOutcome}
    (hdom : PqxdhPartyInSpecDomain W st) (hlen : m.length < 2 ^ 32)
    (hload : elf.loadState (cliProcessInputs (pqSendInputs W st m r)) = .ok s0)
    (hexit : ProcessExitsWith Program.pureMem s0 out)
    (hsig : out.signal = some 6) (hstdout : out.stdout ≠ [])
    (hnoexc : ¬ exc (pqSendInputs W st m r)) :
    ¬ CliSpecPqxdhOrExcusedAbort exc (cliRun elf) X W := by
  intro hspec
  have hnone := cliRun_eq_none_of_abort_stdout_ne_nil hload hexit hsig hstdout
  exact not_outcomeOrExcusedAbort_of_eq_none hnone hnoexc ((hspec st hdom).2.1 m r hlen)

/-- Refutation of `CliPqxdhElfCorrect elf` when any in-domain `send` call aborts after
writing to `stdout` without hitting a divergent `SampleNTT` seed. -/
theorem not_cliPqxdhElfCorrect_of_send_abort_stdout_ne_nil
    {elf : ElfImage} (X : UnreachedPqxdhPrimitives)
    {st : PqParty} {m : List (BitVec 8)} {r : List.Vector (BitVec 8) 64}
    {s0 : State} {out : ProcessOutcome}
    (hdom : PqxdhPartyInSpecDomain realPEParams st) (hlen : m.length < 2 ^ 32)
    (hload : elf.loadState (cliProcessInputs (pqSendInputs realPEParams st m r)) = .ok s0)
    (hexit : ProcessExitsWith Program.pureMem s0 out)
    (hsig : out.signal = some 6) (hstdout : out.stdout ≠ [])
    (hNoStuck : ¬ CliReachesSampleNttStuck elf (pqSendInputs realPEParams st m r)) :
    ¬ CliPqxdhElfCorrect elf := by
  intro hcorr
  exact not_cliSpecPqxdhOrExcusedAbort_of_send_abort_stdout_ne_nil hdom hlen hload hexit hsig
    hstdout hNoStuck (hcorr X).1

/-- Refutation of the binary-level correctness statement `CliPqxdhBinaryCorrect bytes` when `bytes`
parses to `elf` and an in-domain `send` call aborts after writing to `stdout` without hitting a
divergent `SampleNTT` seed. -/
theorem not_cliPqxdhBinaryCorrect_of_send_abort_stdout_ne_nil
    {bytes : List (BitVec 8)} {elf : ElfImage}
    (hparse : ElfImage.parse bytes = .ok elf)
    (X : UnreachedPqxdhPrimitives)
    {st : PqParty} {m : List (BitVec 8)} {r : List.Vector (BitVec 8) 64}
    {s0 : State} {out : ProcessOutcome}
    (hdom : PqxdhPartyInSpecDomain realPEParams st) (hlen : m.length < 2 ^ 32)
    (hload : elf.loadState (cliProcessInputs (pqSendInputs realPEParams st m r)) = .ok s0)
    (hexit : ProcessExitsWith Program.pureMem s0 out)
    (hsig : out.signal = some 6) (hstdout : out.stdout ≠ [])
    (hNoStuck : ¬ CliReachesSampleNttStuck elf (pqSendInputs realPEParams st m r)) :
    ¬ CliPqxdhBinaryCorrect bytes := by
  rintro ⟨elf', hparse', hcorr⟩
  rw [hparse] at hparse'
  injection hparse' with helf
  subst helf
  exact not_cliPqxdhElfCorrect_of_send_abort_stdout_ne_nil X hdom hlen hload hexit hsig hstdout
    hNoStuck hcorr

/-- Refutation of the headline binary-level correctness-and-security statement
`CliPqxdhBinaryCorrectAndSecure bytes` under the same hypotheses. -/
theorem not_cliPqxdhBinaryCorrectAndSecure_of_send_abort_stdout_ne_nil
    {bytes : List (BitVec 8)} {elf : ElfImage}
    (hparse : ElfImage.parse bytes = .ok elf)
    (X : UnreachedPqxdhPrimitives)
    {st : PqParty} {m : List (BitVec 8)} {r : List.Vector (BitVec 8) 64}
    {s0 : State} {out : ProcessOutcome}
    (hdom : PqxdhPartyInSpecDomain realPEParams st) (hlen : m.length < 2 ^ 32)
    (hload : elf.loadState (cliProcessInputs (pqSendInputs realPEParams st m r)) = .ok s0)
    (hexit : ProcessExitsWith Program.pureMem s0 out)
    (hsig : out.signal = some 6) (hstdout : out.stdout ≠ [])
    (hNoStuck : ¬ CliReachesSampleNttStuck elf (pqSendInputs realPEParams st m r)) :
    ¬ CliPqxdhBinaryCorrectAndSecure bytes := by
  rintro ⟨elf', hparse', hcorr, _⟩
  rw [hparse] at hparse'
  injection hparse' with helf
  subst helf
  exact not_cliPqxdhElfCorrect_of_send_abort_stdout_ne_nil X hdom hlen hload hexit hsig hstdout
    hNoStuck hcorr

/-- Refutation of `CliPqxdhBinaryCorrectAndSecure bytes` when an in-domain `send` call exits
normally while writing any byte to `stderr` (fd 2). -/
theorem not_cliPqxdhBinaryCorrectAndSecure_of_send_exited_stderr_ne_nil
    {bytes : List (BitVec 8)} {elf : ElfImage}
    (hparse : ElfImage.parse bytes = .ok elf)
    (X : UnreachedPqxdhPrimitives)
    {st : PqParty} {m : List (BitVec 8)} {r : List.Vector (BitVec 8) 64}
    {s0 : State} {out : ProcessOutcome}
    (hdom : PqxdhPartyInSpecDomain realPEParams st) (hlen : m.length < 2 ^ 32)
    (hload : elf.loadState (cliProcessInputs (pqSendInputs realPEParams st m r)) = .ok s0)
    (hexit : ProcessExitsWith Program.pureMem s0 out)
    (hsig : out.signal = none) (hstderr : out.stderr ≠ [])
    (hNoStuck : ¬ CliReachesSampleNttStuck elf (pqSendInputs realPEParams st m r)) :
    ¬ CliPqxdhBinaryCorrectAndSecure bytes := by
  rintro ⟨elf', hparse', hcorr, _⟩
  rw [hparse] at hparse'
  injection hparse' with helf
  subst helf
  have hnone := cliRun_eq_none_of_exitsWith_unmatched hload hexit
    (not_outcomeMatchesProcess_of_exited_stderr_ne_nil hsig hstderr)
  exact not_outcomeOrExcusedAbort_of_eq_none hnone hNoStuck (((hcorr X).1 st hdom).2.1 m r hlen)

/-- Refutation of `CliPqxdhBinaryCorrectAndSecure bytes` when an in-domain `send` call aborts via
`SIGABRT` with `stderr` bytes outside `cliAbortStderrBanners`. -/
theorem not_cliPqxdhBinaryCorrectAndSecure_of_send_abort_stderr_not_mem
    {bytes : List (BitVec 8)} {elf : ElfImage}
    (hparse : ElfImage.parse bytes = .ok elf)
    (X : UnreachedPqxdhPrimitives)
    {st : PqParty} {m : List (BitVec 8)} {r : List.Vector (BitVec 8) 64}
    {s0 : State} {out : ProcessOutcome}
    (hdom : PqxdhPartyInSpecDomain realPEParams st) (hlen : m.length < 2 ^ 32)
    (hload : elf.loadState (cliProcessInputs (pqSendInputs realPEParams st m r)) = .ok s0)
    (hexit : ProcessExitsWith Program.pureMem s0 out)
    (hsig : out.signal = some 6) (hstderr : out.stderr ∉ cliAbortStderrBanners)
    (hNoStuck : ¬ CliReachesSampleNttStuck elf (pqSendInputs realPEParams st m r)) :
    ¬ CliPqxdhBinaryCorrectAndSecure bytes := by
  rintro ⟨elf', hparse', hcorr, _⟩
  rw [hparse] at hparse'
  injection hparse' with helf
  subst helf
  have hnone := cliRun_eq_none_of_exitsWith_unmatched hload hexit
    (not_outcomeMatchesProcess_of_abort_stderr_not_mem hsig hstderr)
  exact not_outcomeOrExcusedAbort_of_eq_none hnone hNoStuck (((hcorr X).1 st hdom).2.1 m r hlen)

/-- Counterfactual weakened outcome relation omitting `out.stdout = []` on `.aborted`: documents
that without `out.stdout = []`, `exfilProcessOutcome` would be classified as `Outcome.aborted`. -/
@[expose] def WeakOutcomeMatchesProcess : Outcome → ProcessOutcome → Prop
  | .exited code stdout files, out =>
      out.signal = none ∧ out.exitCode.toNat % 256 = code ∧ out.stdout = stdout ∧
        fsView out.fs = files
  | .aborted, out => out.signal = some 6 ∧ out.exitCode = 134#64

theorem weakOutcomeMatchesProcess_aborted_exfil (fs : FsState) :
    WeakOutcomeMatchesProcess .aborted (exfilProcessOutcome fs) :=
  ⟨rfl, rfl⟩

end Computational.Tests.Sanity.PreAbortStdoutExfil
