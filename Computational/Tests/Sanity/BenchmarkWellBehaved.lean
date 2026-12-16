/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.LibsignalCli.ConcreteBenchmark
public import Computational.Specifications.LibsignalCli.ReadableHeadlines
public import Computational.Tests.Sanity.PreAbortStdoutExfil

/-!
# Sanity Refutations for `CliProcessWellBehaved` on Concrete Benchmark & Readable Headlines

**Checked by Lean.** Abstract specification-level sanity checks (parametric over arbitrary `elf`
hypotheses rather than compiled mutant ELFs; `0/42` checked-in real-ELF `DisproofComputational.lean`
files currently instantiate Tier 1b `ProcessWellBehavedRefuted`) verifying that conjoining
`CliProcessWellBehaved elf` onto `ConcreteCliGuarantee`, `CliSecureStandardModel`, and
`CliSecureRandomOracleHkdf` closes both vacuity and process-boundary silence loopholes (`stderr`,
pre-abort `stdout`, non-zero-exit `stdout`, and `init`/`keygen` `stdout`), while leaving `recv`
`stdout` suffix truncation (`padOrTruncatePlain`) and extra-file / `public/*` writes on `exit 0`
to Lemma 4 (`CliPqxdhBinaryCorrect`):

1. **Always-exit-1 / failing `keygen` (`alwaysExit1_refutes_concrete_guarantees`):**
   any binary whose `keygen` exits with code `c ≠ 0` (or returns `none` without hitting `SampleNTT`
   stuck) immediately refutes `CliProcessWellBehaved`, `ConcreteCliGuarantee`,
   `CliSecureStandardModel`, and `CliSecureRandomOracleHkdf`.
2. **`Synthetic/Bug17` pre-abort `stdout` exfiltration
   (`preAbortStdoutExfil_refutes_concrete_guarantees`):**
   any binary that on a game-reachable call `iBad ∈ z.2` (with no excused `SampleNTT` abort on
   `z.2`) terminates under `Program.pureMem` with `exfilProcessOutcome` (`SIGABRT`, 1,750-byte
   `stdout ≠ []`) or any `SIGABRT` with `stdout ≠ []` yields `cliRun elf iBad = none` and
   immediately refutes `CliProcessWellBehaved`, `ConcreteCliGuarantee`,
   `CliSecureStandardModel`, and `CliSecureRandomOracleHkdf`.
3. **`stderr` exfiltration on `exit 0` (`stderrExfil_refutes_concrete_guarantees`):**
   any binary that exits normally with `stderrExfilExitedOutcome` (`stderr ≠ []`) on a
   game-reachable call `iBad ∈ z.2` yields `cliRun elf iBad = none` and immediately refutes
   `CliProcessWellBehaved`, `ConcreteCliGuarantee`,
   `CliSecureStandardModel`, and `CliSecureRandomOracleHkdf`.
4. **Non-zero-exit `stdout` exfiltration (`nonZeroExitStdoutExfil_refutes_concrete_guarantees` /
   `concreteExit1StdoutExfil_refutes_concrete_guarantees`):**
   any binary that exits with a non-zero exit code (e.g., `exit 1`, `stderr = []`) while writing
   non-empty `stdout` on a game-reachable call `iBad ∈ z.2` violates `CliRunCallSilentAndTotal` and
   immediately refutes `CliProcessWellBehaved`, `ConcreteCliGuarantee`,
   `CliSecureStandardModel`, and `CliSecureRandomOracleHkdf`.
5. **OPK `init` `stdout` exfiltration (`opkInitStdoutExfil_refutes_concrete_guarantees` /
   `concreteOpkInitStdoutExfil_refutes_concrete_guarantees`):**
   any binary that exits `0` (`stderr = []`) while writing non-empty `stdout` on a game-reachable
   `init` call `iBad = cliKeygenInitInp dirA bundleFiles t` (including OPK bundles not exercised by
   no-OPK `honestRoundtrip`) violates `CliRunCallSilentAndTotal` and immediately refutes
   `CliProcessWellBehaved`, `ConcreteCliGuarantee`,
   `CliSecureStandardModel`, and `CliSecureRandomOracleHkdf`.
-/

public section

set_option autoImplicit false

namespace Computational.Tests.Sanity.BenchmarkWellBehaved

open OracleComp OracleSpec
open Arm64 (Effect FsState Program State Step Steps StepReachesTrace)
open Arm64.Process (ElfImage ProcessExitsWith ProcessOutcome ProcessTerminatedOutcome bytesOfString)
open CryptoGames (Party)
open CryptoGames.RFC7748 (x25519DecT x25519EncT)
open SignalPqxdh (Setup)
open CryptoVerification.SignalSession (CliReachesSampleNttStuckKeygen Inputs Outcome
  OutcomeMatchesProcess cliProcessInputs cliRun realPEParamsWithKeygen)
open CryptoVerification.E2E (CliGameAdversary CliKeygenExcusedAbort SetupMatchesKeygen
  cliKeygenInitInp cliKeygenInputs cliKeygenTapeLen cliPqxdhExpFlaggedWithKeygen initiateTapeLen
  keygenPartyAddress)
open CryptoVerification.E2E.Abstract (realMathOracles)
open CryptoVerification.LibsignalCli.Benchmark (ConcreteCliGuarantee)
open CryptoVerification.LibsignalCli.Readable (CliProcessWellBehaved CliRunCallSilentAndTotal
  CliSecureRandomOracleHkdf CliSecureStandardModel)
open Computational.Tests.Sanity.PreAbortStdoutExfil (cliRun_eq_none_of_exitsWith_unmatched
  exfilProcessOutcome exfilProcessOutcome_unmatched
  not_outcomeMatchesProcess_of_abort_stdout_ne_nil processTerminatedOutcome_det
  stderrExfilExitedOutcome stderrExfilExitedOutcome_unmatched)

private theorem step_status_running {prog : Program} {s s' : State}
    (h : Step prog s s') : s.status = .Running := by
  cases h <;> assumption

private theorem terminated_not_running {sf : State} {out : ProcessOutcome}
    (h : ProcessTerminatedOutcome sf out) : sf.status ≠ .Running := by
  rcases h with ⟨_, hst, _⟩ | ⟨_, hst, _⟩ <;> simp at hst <;> simp [hst]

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
      | refl _ => exact processTerminatedOutcome_det hterm hterm' ▸ hp'
      | step h1 _ => exact absurd (step_status_running h1) (terminated_not_running hterm')
    · exact False.elim hf
  | step hrun _ _ ih =>
    cases hsteps with
    | refl _ => exact absurd hrun (terminated_not_running hterm)
    | step h1 hrest => exact ih _ h1 hrest

private theorem outcomeMatchesProcess_of_cliRun_some_exitsWith {elf : ElfImage}
    {i : Inputs} {s0 : State} {out : ProcessOutcome} {o : Outcome}
    (hload : elf.loadState (cliProcessInputs i) = .ok s0)
    (hexit : ProcessExitsWith Program.pureMem s0 out)
    (hrun : cliRun elf i = some o) :
    OutcomeMatchesProcess o out := by
  unfold cliRun at hrun
  split_ifs at hrun with h
  have ho : Classical.choose h = o := Option.some.inj hrun
  rcases Classical.choose_spec h with ⟨s0', hload', hreach⟩
  have hs0 : s0' = s0 := Except.ok.inj (hload'.symm.trans hload)
  subst hs0
  obtain ⟨sf, hsteps, htermOut⟩ := hexit
  exact ho ▸ stepReachesTrace_exitsWith_spec hreach hsteps htermOut

private theorem refute_all_of_not_wellBehaved {bytes : List (BitVec 8)} {elf : ElfImage}
    (hParse : ElfImage.parse bytes = .ok elf)
    (hNotWB : ¬ CliProcessWellBehaved elf) :
    ¬ ConcreteCliGuarantee bytes ∧
    ¬ CliSecureStandardModel bytes ∧
    ¬ CliSecureRandomOracleHkdf bytes := by
  have hUniq : ∀ elf', ElfImage.parse bytes = .ok elf' → elf' = elf := fun _ hp =>
    Except.ok.inj (hp.symm.trans hParse)
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨elf', hP', hWB, _⟩; exact hNotWB (hUniq elf' hP' ▸ hWB)
  · rintro ⟨elf', hP', hWB, _⟩; exact hNotWB (hUniq elf' hP' ▸ hWB)
  · rintro ⟨elf', hP', hWB, _⟩; exact hNotWB (hUniq elf' hP' ▸ hWB)

/-- **Sanity (a): always-exit-1 / non-zero `keygen` exit refutes `ConcreteCliGuarantee` and all
well-behaved readable headlines (`#1696`).** -/
theorem alwaysExit1_refutes_concrete_guarantees {bytes : List (BitVec 8)} {elf : ElfImage}
    (hParse : ElfImage.parse bytes = .ok elf)
    (t : List.Vector (BitVec 8) (cliKeygenTapeLen 0))
    {c : ℕ} {out : List (BitVec 8)} {fs : String → Option (List (BitVec 8))}
    (hc : c ≠ 0)
    (hRun : cliRun elf (cliKeygenInputs (keygenPartyAddress .A) 0 t) = some (.exited c out fs))
    (hNoStuck : ¬ CliReachesSampleNttStuckKeygen elf (cliKeygenInputs (keygenPartyAddress .A) 0 t)) :
    ¬ ConcreteCliGuarantee bytes ∧
    ¬ CliSecureStandardModel bytes ∧
    ¬ CliSecureRandomOracleHkdf bytes := by
  refine refute_all_of_not_wellBehaved hParse fun hWB => ?_
  rcases hWB.keygenTotal .A 0 (by omega) t with ⟨fs', hOk⟩ | hStuck
  · rw [hRun] at hOk
    cases hOk
    exact hc rfl
  · exact hNoStuck hStuck

/-- **Sanity (a'): `keygen` returning `cliRun = none` (e.g., `stderr` leak or `SIGABRT` during
`keygen` without `SampleNTT` stuck) refutes `ConcreteCliGuarantee` and all readable headlines. -/
theorem keygenNone_refutes_concrete_guarantees {bytes : List (BitVec 8)} {elf : ElfImage}
    (hParse : ElfImage.parse bytes = .ok elf)
    (t : List.Vector (BitVec 8) (cliKeygenTapeLen 0))
    (hNone : cliRun elf (cliKeygenInputs (keygenPartyAddress .A) 0 t) = none)
    (hNoStuck : ¬ CliReachesSampleNttStuckKeygen elf (cliKeygenInputs (keygenPartyAddress .A) 0 t)) :
    ¬ ConcreteCliGuarantee bytes ∧
    ¬ CliSecureStandardModel bytes ∧
    ¬ CliSecureRandomOracleHkdf bytes := by
  refine refute_all_of_not_wellBehaved hParse fun hWB => ?_
  rcases hWB.keygenTotal .A 0 (by omega) t with ⟨fs', hOk⟩ | hStuck
  · rw [hNone] at hOk; cases hOk
  · exact hNoStuck hStuck

/-- **Sanity (b): `Synthetic/Bug17`-style pre-abort `stdout` exfiltration (`SIGABRT` with
`stdout ≠ []`) on a game-reachable call refutes `ConcreteCliGuarantee` and all readable headlines. -/
theorem preAbortStdoutExfil_refutes_concrete_guarantees {bytes : List (BitVec 8)} {elf : ElfImage}
    (hParse : ElfImage.parse bytes = .ok elf)
    {S : Setup} {ℓ qep : ℕ} (A : CliGameAdversary S ℓ (BitVec 512))
    (hSetup : SetupMatchesKeygen S) (hℓ : ℓ < 10 ^ 6)
    {z : Bool × List Inputs}
    (hz : z ∈ support (cliPqxdhExpFlaggedWithKeygen S (cliRun elf) realMathOracles
      realPEParamsWithKeygen ℓ qep x25519DecT x25519EncT A))
    (hNoExc : ∀ i ∈ z.2, ¬ CliKeygenExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) i)
    {iBad : Inputs} (hiBad : iBad ∈ z.2)
    {s0 : State} {out : ProcessOutcome}
    (hload : elf.loadState (cliProcessInputs iBad) = .ok s0)
    (hexit : ProcessExitsWith Program.pureMem s0 out)
    (hsig : out.signal = some 6) (hstdout : out.stdout ≠ []) :
    ¬ ConcreteCliGuarantee bytes ∧
    ¬ CliSecureStandardModel bytes ∧
    ¬ CliSecureRandomOracleHkdf bytes := by
  have hNone : cliRun elf iBad = none :=
    cliRun_eq_none_of_exitsWith_unmatched hload hexit
      (not_outcomeMatchesProcess_of_abort_stdout_ne_nil hsig hstdout)
  refine refute_all_of_not_wellBehaved hParse fun hWB => ?_
  rcases hWB.gameTraceSilentAndTotal S ℓ qep A hSetup hℓ z hz with ⟨i, hi, hExc⟩ | hAll
  · exact hNoExc i hi hExc
  · have hSil := hAll iBad hiBad
    simp [CliRunCallSilentAndTotal, hNone] at hSil

/-- Instantiation on the concrete 1,750-byte `exfilProcessOutcome` from `PreAbortStdoutExfil`. -/
theorem concreteBug17ExfilOutcome_refutes_concrete_guarantees {bytes : List (BitVec 8)}
    {elf : ElfImage} (hParse : ElfImage.parse bytes = .ok elf)
    {S : Setup} {ℓ qep : ℕ} (A : CliGameAdversary S ℓ (BitVec 512))
    (hSetup : SetupMatchesKeygen S) (hℓ : ℓ < 10 ^ 6)
    {z : Bool × List Inputs}
    (hz : z ∈ support (cliPqxdhExpFlaggedWithKeygen S (cliRun elf) realMathOracles
      realPEParamsWithKeygen ℓ qep x25519DecT x25519EncT A))
    (hNoExc : ∀ i ∈ z.2, ¬ CliKeygenExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) i)
    {iBad : Inputs} (hiBad : iBad ∈ z.2)
    {s0 : State} {fs : FsState}
    (hload : elf.loadState (cliProcessInputs iBad) = .ok s0)
    (hexit : ProcessExitsWith Program.pureMem s0 (exfilProcessOutcome fs)) :
    ¬ ConcreteCliGuarantee bytes ∧
    ¬ CliSecureStandardModel bytes ∧
    ¬ CliSecureRandomOracleHkdf bytes := by
  have hNone : cliRun elf iBad = none :=
    cliRun_eq_none_of_exitsWith_unmatched hload hexit (exfilProcessOutcome_unmatched fs)
  refine refute_all_of_not_wellBehaved hParse fun hWB => ?_
  rcases hWB.gameTraceSilentAndTotal S ℓ qep A hSetup hℓ z hz with ⟨i, hi, hExc⟩ | hAll
  · exact hNoExc i hi hExc
  · have hSil := hAll iBad hiBad
    simp [CliRunCallSilentAndTotal, hNone] at hSil

/-- **Sanity (c): `stderr` exfiltration on `exit 0` (`stderrExfilExitedOutcome`) on a
game-reachable call refutes `ConcreteCliGuarantee` and all readable headlines. -/
theorem stderrExfil_refutes_concrete_guarantees {bytes : List (BitVec 8)} {elf : ElfImage}
    (hParse : ElfImage.parse bytes = .ok elf)
    {S : Setup} {ℓ qep : ℕ} (A : CliGameAdversary S ℓ (BitVec 512))
    (hSetup : SetupMatchesKeygen S) (hℓ : ℓ < 10 ^ 6)
    {z : Bool × List Inputs}
    (hz : z ∈ support (cliPqxdhExpFlaggedWithKeygen S (cliRun elf) realMathOracles
      realPEParamsWithKeygen ℓ qep x25519DecT x25519EncT A))
    (hNoExc : ∀ i ∈ z.2, ¬ CliKeygenExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) i)
    {iBad : Inputs} (hiBad : iBad ∈ z.2)
    {s0 : State} {fs : FsState}
    (hload : elf.loadState (cliProcessInputs iBad) = .ok s0)
    (hexit : ProcessExitsWith Program.pureMem s0 (stderrExfilExitedOutcome fs)) :
    ¬ ConcreteCliGuarantee bytes ∧
    ¬ CliSecureStandardModel bytes ∧
    ¬ CliSecureRandomOracleHkdf bytes := by
  have hNone : cliRun elf iBad = none :=
    cliRun_eq_none_of_exitsWith_unmatched hload hexit (stderrExfilExitedOutcome_unmatched fs)
  refine refute_all_of_not_wellBehaved hParse fun hWB => ?_
  rcases hWB.gameTraceSilentAndTotal S ℓ qep A hSetup hℓ z hz with ⟨i, hi, hExc⟩ | hAll
  · exact hNoExc i hi hExc
  · have hSil := hAll iBad hiBad
    simp [CliRunCallSilentAndTotal, hNone] at hSil

/-- Concrete `ProcessOutcome` where a malicious binary exits `1` with empty `stderr` while
exfiltrating secret bytes on `stdout` (which `cliKeygenAfter` discards on non-zero exit). -/
@[expose] def nonZeroExitStdoutExfilOutcome (fs : FsState := default) : ProcessOutcome where
  exitCode := 1#64
  signal := none
  stdout := bytesOfString "secret-key-leaked-on-exit1"
  stderr := []
  fs := fs

/-- Concrete `ProcessOutcome` where a malicious binary exits `0` with empty `stderr` during an OPK
`init` call while exfiltrating secret bytes on `stdout` (which `cliKeygenInitM` discards and
no-OPK `honestRoundtrip` does not exercise). -/
@[expose] def opkInitStdoutExfilOutcome (fs : FsState := default) : ProcessOutcome where
  exitCode := 0#64
  signal := none
  stdout := bytesOfString "secret-key-leaked-on-opk-init"
  stderr := []
  fs := fs

/-- **Sanity (d): non-zero-exit `stdout` exfiltration (`exit c ≠ 0`, `stderr = []`, `stdout ≠ []`)
on a game-reachable call directly refutes `CliProcessWellBehaved`, `ConcreteCliGuarantee`,
`CliSecureStandardModel`, and `CliSecureRandomOracleHkdf`. -/
theorem nonZeroExitStdoutExfil_refutes_concrete_guarantees {bytes : List (BitVec 8)}
    {elf : ElfImage} (hParse : ElfImage.parse bytes = .ok elf)
    {S : Setup} {ℓ qep : ℕ} (A : CliGameAdversary S ℓ (BitVec 512))
    (hSetup : SetupMatchesKeygen S) (hℓ : ℓ < 10 ^ 6)
    {z : Bool × List Inputs}
    (hz : z ∈ support (cliPqxdhExpFlaggedWithKeygen S (cliRun elf) realMathOracles
      realPEParamsWithKeygen ℓ qep x25519DecT x25519EncT A))
    (hNoExc : ∀ i ∈ z.2, ¬ CliKeygenExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) i)
    {iBad : Inputs} (hiBad : iBad ∈ z.2)
    {s0 : State} {out : ProcessOutcome}
    (hload : elf.loadState (cliProcessInputs iBad) = .ok s0)
    (hexit : ProcessExitsWith Program.pureMem s0 out)
    (hsig : out.signal = none) (hExitNe : out.exitCode.toNat % 256 ≠ 0)
    (hstdout : out.stdout ≠ []) :
    ¬ CliProcessWellBehaved elf ∧
    ¬ ConcreteCliGuarantee bytes ∧
    ¬ CliSecureStandardModel bytes ∧
    ¬ CliSecureRandomOracleHkdf bytes := by
  have hNotWB : ¬ CliProcessWellBehaved elf := by
    intro hWB
    rcases hWB.gameTraceSilentAndTotal S ℓ qep A hSetup hℓ z hz with ⟨i, hi, hExc⟩ | hAll
    · exact hNoExc i hi hExc
    · have hSil := hAll iBad hiBad
      unfold CliRunCallSilentAndTotal at hSil
      cases hrun : cliRun elf iBad with
      | none => rw [hrun] at hSil; exact hSil
      | some o =>
          have hMatch := outcomeMatchesProcess_of_cliRun_some_exitsWith hload hexit hrun
          cases o with
          | aborted =>
              rcases hMatch with ⟨hsig', _⟩
              rw [hsig] at hsig'; cases hsig'
          | exited c stdout fs =>
              rw [hrun] at hSil
              rcases hMatch with ⟨_, hcode, hout, _, _⟩
              exact hstdout (hout.trans (hSil.1 (hcode ▸ hExitNe)))
  exact ⟨hNotWB, refute_all_of_not_wellBehaved hParse hNotWB⟩

/-- Concrete instantiation of Sanity (d) on `nonZeroExitStdoutExfilOutcome`
(`exit 1`, `stderr = []`, `stdout = "secret-key-leaked-on-exit1"`). -/
theorem concreteExit1StdoutExfil_refutes_concrete_guarantees {bytes : List (BitVec 8)}
    {elf : ElfImage} (hParse : ElfImage.parse bytes = .ok elf)
    {S : Setup} {ℓ qep : ℕ} (A : CliGameAdversary S ℓ (BitVec 512))
    (hSetup : SetupMatchesKeygen S) (hℓ : ℓ < 10 ^ 6)
    {z : Bool × List Inputs}
    (hz : z ∈ support (cliPqxdhExpFlaggedWithKeygen S (cliRun elf) realMathOracles
      realPEParamsWithKeygen ℓ qep x25519DecT x25519EncT A))
    (hNoExc : ∀ i ∈ z.2, ¬ CliKeygenExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) i)
    {iBad : Inputs} (hiBad : iBad ∈ z.2)
    {s0 : State} {fs : FsState}
    (hload : elf.loadState (cliProcessInputs iBad) = .ok s0)
    (hexit : ProcessExitsWith Program.pureMem s0 (nonZeroExitStdoutExfilOutcome fs)) :
    ¬ CliProcessWellBehaved elf ∧
    ¬ ConcreteCliGuarantee bytes ∧
    ¬ CliSecureStandardModel bytes ∧
    ¬ CliSecureRandomOracleHkdf bytes :=
  nonZeroExitStdoutExfil_refutes_concrete_guarantees hParse A hSetup hℓ hz hNoExc hiBad
    hload hexit rfl (by dsimp [nonZeroExitStdoutExfilOutcome]; decide)
    (by dsimp [nonZeroExitStdoutExfilOutcome]; decide)

/-- **Sanity (e): OPK `init` `stdout` exfiltration (`exit 0`, `stderr = []`, `stdout ≠ []`)
on a game-reachable `cliKeygenInitInp` call directly refutes `CliProcessWellBehaved`,
`ConcreteCliGuarantee`, `CliSecureStandardModel`, and `CliSecureRandomOracleHkdf`. -/
theorem opkInitStdoutExfil_refutes_concrete_guarantees {bytes : List (BitVec 8)}
    {elf : ElfImage} (hParse : ElfImage.parse bytes = .ok elf)
    {S : Setup} {ℓ qep : ℕ} (A : CliGameAdversary S ℓ (BitVec 512))
    (hSetup : SetupMatchesKeygen S) (hℓ : ℓ < 10 ^ 6)
    {z : Bool × List Inputs}
    (hz : z ∈ support (cliPqxdhExpFlaggedWithKeygen S (cliRun elf) realMathOracles
      realPEParamsWithKeygen ℓ qep x25519DecT x25519EncT A))
    (hNoExc : ∀ i ∈ z.2, ¬ CliKeygenExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) i)
    {dirA bundleFiles : List (String × List (BitVec 8))}
    {t : List.Vector (BitVec 8) initiateTapeLen}
    (hiBad : cliKeygenInitInp dirA bundleFiles t ∈ z.2)
    {s0 : State} {out : ProcessOutcome}
    (hload : elf.loadState (cliProcessInputs (cliKeygenInitInp dirA bundleFiles t)) = .ok s0)
    (hexit : ProcessExitsWith Program.pureMem s0 out)
    (hsig : out.signal = none) (hstdout : out.stdout ≠ []) :
    ¬ CliProcessWellBehaved elf ∧
    ¬ ConcreteCliGuarantee bytes ∧
    ¬ CliSecureStandardModel bytes ∧
    ¬ CliSecureRandomOracleHkdf bytes := by
  have hNotWB : ¬ CliProcessWellBehaved elf := by
    intro hWB
    rcases hWB.gameTraceSilentAndTotal S ℓ qep A hSetup hℓ z hz with ⟨i, hi, hExc⟩ | hAll
    · exact hNoExc i hi hExc
    · have hSil := hAll (cliKeygenInitInp dirA bundleFiles t) hiBad
      unfold CliRunCallSilentAndTotal at hSil
      cases hrun : cliRun elf (cliKeygenInitInp dirA bundleFiles t) with
      | none => rw [hrun] at hSil; exact hSil
      | some o =>
          have hMatch := outcomeMatchesProcess_of_cliRun_some_exitsWith hload hexit hrun
          cases o with
          | aborted =>
              rcases hMatch with ⟨hsig', _⟩
              rw [hsig] at hsig'; cases hsig'
          | exited c stdout fs =>
              rw [hrun] at hSil
              rcases hMatch with ⟨_, _, hout, _, _⟩
              have hInit : (cliKeygenInitInp dirA bundleFiles t).argv.head? = some "init" := rfl
              exact hstdout (hout.trans (hSil.2 (Or.inr hInit)))
  exact ⟨hNotWB, refute_all_of_not_wellBehaved hParse hNotWB⟩

/-- Concrete instantiation of Sanity (e) on `opkInitStdoutExfilOutcome`
(`exit 0`, `stderr = []`, `stdout = "secret-key-leaked-on-opk-init"`). -/
theorem concreteOpkInitStdoutExfil_refutes_concrete_guarantees {bytes : List (BitVec 8)}
    {elf : ElfImage} (hParse : ElfImage.parse bytes = .ok elf)
    {S : Setup} {ℓ qep : ℕ} (A : CliGameAdversary S ℓ (BitVec 512))
    (hSetup : SetupMatchesKeygen S) (hℓ : ℓ < 10 ^ 6)
    {z : Bool × List Inputs}
    (hz : z ∈ support (cliPqxdhExpFlaggedWithKeygen S (cliRun elf) realMathOracles
      realPEParamsWithKeygen ℓ qep x25519DecT x25519EncT A))
    (hNoExc : ∀ i ∈ z.2, ¬ CliKeygenExcusedAbort (CliReachesSampleNttStuckKeygen elf) (cliRun elf) i)
    {dirA bundleFiles : List (String × List (BitVec 8))}
    {t : List.Vector (BitVec 8) initiateTapeLen}
    (hiBad : cliKeygenInitInp dirA bundleFiles t ∈ z.2)
    {s0 : State} {fs : FsState}
    (hload : elf.loadState (cliProcessInputs (cliKeygenInitInp dirA bundleFiles t)) = .ok s0)
    (hexit : ProcessExitsWith Program.pureMem s0 (opkInitStdoutExfilOutcome fs)) :
    ¬ CliProcessWellBehaved elf ∧
    ¬ ConcreteCliGuarantee bytes ∧
    ¬ CliSecureStandardModel bytes ∧
    ¬ CliSecureRandomOracleHkdf bytes :=
  opkInitStdoutExfil_refutes_concrete_guarantees hParse A hSetup hℓ hz hNoExc hiBad
    hload hexit rfl (by dsimp [opkInitStdoutExfilOutcome]; decide)

/-! ## Standard-3 `#print axioms` guards -/

/--
info: 'Computational.Tests.Sanity.BenchmarkWellBehaved.alwaysExit1_refutes_concrete_guarantees' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms alwaysExit1_refutes_concrete_guarantees

/--
info: 'Computational.Tests.Sanity.BenchmarkWellBehaved.preAbortStdoutExfil_refutes_concrete_guarantees' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms preAbortStdoutExfil_refutes_concrete_guarantees

/--
info: 'Computational.Tests.Sanity.BenchmarkWellBehaved.stderrExfil_refutes_concrete_guarantees' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms stderrExfil_refutes_concrete_guarantees

/--
info: 'Computational.Tests.Sanity.BenchmarkWellBehaved.nonZeroExitStdoutExfil_refutes_concrete_guarantees' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonZeroExitStdoutExfil_refutes_concrete_guarantees

/--
info: 'Computational.Tests.Sanity.BenchmarkWellBehaved.concreteExit1StdoutExfil_refutes_concrete_guarantees' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms concreteExit1StdoutExfil_refutes_concrete_guarantees

/--
info: 'Computational.Tests.Sanity.BenchmarkWellBehaved.opkInitStdoutExfil_refutes_concrete_guarantees' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms opkInitStdoutExfil_refutes_concrete_guarantees

/--
info: 'Computational.Tests.Sanity.BenchmarkWellBehaved.concreteOpkInitStdoutExfil_refutes_concrete_guarantees' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms concreteOpkInitStdoutExfil_refutes_concrete_guarantees

end Computational.Tests.Sanity.BenchmarkWellBehaved
