/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import ProofLib.Arm64.FastExec.Chunked
public import LibsignalBinary.Specifications.SignalSession.CliProcess
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import LibsignalBinary.Specifications.CryptoGames.KEM.MlKem
public import BugInjection.Framework.DirectElfCompat
public import BugInjection.Proofs.Spec.CliExec.PlacedExecSpec
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecDirect
public import BugInjection.Proofs.Spec.CliExec.AbortNonEmptyStdoutCore

/-!
# Sound Non-Empty-Stdout `SIGABRT` and `SampleNTT` PC-Avoidance Bridges (`AbortNonEmptyStdoutSound`)

Rewires the `PreAbortStdoutExfil` soundness bridge onto `ProofLib.Arm64.FastExec.Chunked`
(`PartialReachableSafe`, `checkPartialAbortedNonEmptyStdout`,
`processRunsTo_and_safe_of_partialReachableSafe_terminated`):
proves both `ProcessExitsWith` (`signal = some 6 ∧ stdout ≠ []`) and
`¬ CliReachesSampleNttStuckElf` under hook-free `Program.pureMem`.
-/

namespace Symbolic.BugInjection.Proofs.CliExec.AbortNonEmptyStdoutSound

public section

set_option autoImplicit false

open Arm64 (Program State)
open Arm64.Process (ElfImage ProcessExitsWith ProcessInputs ProcessOutcome)
open CryptoVerification.SignalSession (
  CliElfAddrs CliReachesSampleNttStuckElf Inputs MlKemSampleNttStuckAtElf
  cliProcessInputs cliProgElf
)
open ProofLib.Arm64.FastExec (
  Arm64PartialFastState PartialReachableSafe checkPartialAbortedNonEmptyStdout
  checkPartialAbortedNonEmptyStdout_sound fastRunChunkPartialAvoidPcs fastRunExactPartialAvoidPcs
  processRunsTo_and_safe_of_partialReachableSafe_terminated
)
open Symbolic.BugInjection.Proofs.CliExec.PlacedExecSpec (
  exists_processExitsWith_of_processRunsTo
)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecDirect (
  ElfFullSpecPlaced ElfFullValidElf MkPartialCkpt initPartialStateForElf
  initPartialStateForElf_sound partialCkptInit runPartialChunkRHS
)
open Symbolic.BugInjection.Proofs.CliExec.AbortNonEmptyStdoutCore (
  SampleNttAddrs SampleNttSafe checkMlkemSeed checkMlkemSeed_sound
  checkPartialChunkAbortedNonEmptyStdoutAvoidSampleNtt
  checkPartialExactAbortedNonEmptyStdoutAvoidSampleNtt guardMlkemSeed guardMlkemSeed_sound
  partialReachableSafe_of_avoidChunk partialReachableSafe_of_avoidExact
  partialReachableSafe_of_guardChunk partialReachableSafe_of_guardExact
  runPartialChunkAvoidSampleNtt runPartialChunkGuardMlkemSeed runPartialExactAvoidSampleNtt
  runPartialExactGuardMlkemSeed sampleNttSafe_of_avoidAllPcs
)

export Symbolic.BugInjection.Proofs.CliExec.AbortNonEmptyStdoutCore (
  SampleNttAddrs SampleNttSafe checkMlkemSeed checkMlkemSeed_sound
  checkPartialChunkAbortedNonEmptyStdoutAvoidSampleNtt
  checkPartialExactAbortedNonEmptyStdoutAvoidSampleNtt guardMlkemSeed guardMlkemSeed_sound
  partialReachableSafe_of_avoidChunk partialReachableSafe_of_avoidExact
  partialReachableSafe_of_guardChunk partialReachableSafe_of_guardExact
  runPartialChunkAvoidSampleNtt runPartialChunkGuardMlkemSeed runPartialExactAvoidSampleNtt
  runPartialExactGuardMlkemSeed sampleNttSafe_of_avoidAllPcs
)

/-! ## 1. `.symtab` Address Agreement & Non-Stuck Bridge -/

/-- Agreement between `.symtab`-resolved `addrs : CliElfAddrs` and `s : SampleNttAddrs`. -/
@[expose] def SampleNttAddrsMatch (addrs : CliElfAddrs) (s : SampleNttAddrs) : Prop :=
  addrs.kyberEncapsVa = s.kyberEncapsVa ∧
  addrs.kyberDecapsVa = s.kyberDecapsVa ∧
  addrs.mlkemFromSeedVa = s.mlkemFromSeedVa ∧
  addrs.mlkemEncaps1Va = s.mlkemEncaps1Va ∧
  addrs.mlkemDecapsVa = s.mlkemDecapsVa

theorem not_stuck_of_sampleNttSafe
    {addrs : CliElfAddrs} {s : SampleNttAddrs} {allowedSeed : List (BitVec 8)} {u : State}
    (hsntt : SampleNttAddrsMatch addrs s)
    (hSeedLen : allowedSeed.length = 64)
    (hTerm : CryptoGames.MLKEM.Mlkem768FromSeedTerminates ⟨allowedSeed, hSeedLen⟩)
    (hsafe : SampleNttSafe s allowedSeed u) :
    ¬ MlKemSampleNttStuckAtElf addrs u := by
  rcases hsntt with ⟨eqKe, eqKd, eqMf, eqMe, eqMd⟩
  rcases hsafe with ⟨hneKe, hneKd, hneMe, hneMd, hMf⟩
  rintro (⟨hpc, _⟩ | ⟨hpc, _⟩ | ⟨hpc, hnotTerm⟩ | ⟨hpc, _⟩ | ⟨hpc, _⟩)
  · exact hneKe (hpc.trans eqKe)
  · exact hneKd (hpc.trans eqKd)
  · have hbytes := hMf (hpc.trans eqMf)
    apply hnotTerm
    have hsub :
        (⟨u.mem.readBytes (u.readReg64 .x0) 64,
          CryptoVerification.SignalSession.readBytes_len_aux _ _ 64⟩ :
            { bs : List (BitVec 8) // bs.length = 64 }) =
        ⟨allowedSeed, hSeedLen⟩ :=
      Subtype.ext hbytes
    rw [hsub]
    exact hTerm
  · exact hneMe (hpc.trans eqMe)
  · exact hneMd (hpc.trans eqMd)

/-! ## 2. `ElfFullSpecPlaced`-Level Chunk Runners & Safe Reachability -/

/-- Non-final `2 ^ k`-step chunk runner avoiding all 5 `SampleNTT` entry points via `DecCache`. -/
@[expose] def runElfChunkAvoidSampleNttLHS (s : SampleNttAddrs) (fs : ElfFullSpecPlaced)
    (pinputs : ProcessInputs) (k : Nat) (src : MkPartialCkpt) : Option Arm64PartialFastState :=
  match initPartialStateForElf fs pinputs with
  | none => none
  | some ps0 => runPartialChunkAvoidSampleNtt s k (src ps0)

/-- Non-final exact `n`-step chunk runner avoiding all 5 `SampleNTT` entry points via `DecCache`. -/
@[expose] def runElfExactAvoidSampleNttLHS (s : SampleNttAddrs) (fs : ElfFullSpecPlaced)
    (pinputs : ProcessInputs) (n : Nat) (src : MkPartialCkpt) : Option Arm64PartialFastState :=
  match initPartialStateForElf fs pinputs with
  | none => none
  | some ps0 => runPartialExactAvoidSampleNtt s n (src ps0)

/-- Non-final `2 ^ k`-step chunk runner guarding `mlkemFromSeedVa` with `allowedSeed` and rejecting
the other 4 `SampleNTT` entry points. -/
@[expose] def runElfChunkGuardSeedLHS (s : SampleNttAddrs) (allowedSeed : List (BitVec 8))
    (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs) (k : Nat) (src : MkPartialCkpt) :
    Option Arm64PartialFastState :=
  match initPartialStateForElf fs pinputs with
  | none => none
  | some ps0 => runPartialChunkGuardMlkemSeed s allowedSeed k (src ps0)

/-- Non-final exact `n`-step chunk runner guarding `mlkemFromSeedVa` with `allowedSeed`. -/
@[expose] def runElfExactGuardSeedLHS (s : SampleNttAddrs) (allowedSeed : List (BitVec 8))
    (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs) (n : Nat) (src : MkPartialCkpt) :
    Option Arm64PartialFastState :=
  match initPartialStateForElf fs pinputs with
  | none => none
  | some ps0 => runPartialExactGuardMlkemSeed s allowedSeed n (src ps0)

/-- Final `2 ^ k`-step chunk checker verifying `SampleNTT` avoidance and `SIGABRT` with non-empty
`stdout`. -/
@[expose] def checkElfFinalChunkAbortedNonEmptyStdoutNoSampleNtt (s : SampleNttAddrs)
    (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs) (k : Nat) (src : MkPartialCkpt) : Bool :=
  match initPartialStateForElf fs pinputs with
  | none => false
  | some ps0 => checkPartialChunkAbortedNonEmptyStdoutAvoidSampleNtt s k (src ps0)

/-- Final exact `n`-step chunk checker verifying `SampleNTT` avoidance and `SIGABRT` with non-empty
`stdout`. -/
@[expose] def checkElfFinalExactAbortedNonEmptyStdoutNoSampleNtt (s : SampleNttAddrs)
    (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs) (n : Nat) (src : MkPartialCkpt) : Bool :=
  match initPartialStateForElf fs pinputs with
  | none => false
  | some ps0 => checkPartialExactAbortedNonEmptyStdoutAvoidSampleNtt s n (src ps0)

/-- Composable multi-chunk `PartialReachableSafe (SampleNttSafe s allowedSeed)` predicate from
`initPartialStateForElf` to `dst`. -/
@[expose] def ElfCkptSafeReachablePlaced (s : SampleNttAddrs) (allowedSeed : List (BitVec 8))
    (fs : ElfFullSpecPlaced) (pinputs : ProcessInputs) (dst : MkPartialCkpt) : Prop :=
  ∀ ps0, initPartialStateForElf fs pinputs = some ps0 →
    PartialReachableSafe (SampleNttSafe s allowedSeed) ps0 (dst ps0)

theorem ElfCkptSafeReachablePlaced.init (s : SampleNttAddrs) (allowedSeed : List (BitVec 8))
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs} :
    ElfCkptSafeReachablePlaced s allowedSeed fs pinputs partialCkptInit :=
  fun ps0 _ => PartialReachableSafe.refl (SampleNttSafe s allowedSeed) ps0

theorem ElfCkptSafeReachablePlaced.stepAvoidChunk
    {s : SampleNttAddrs} {allowedSeed : List (BitVec 8)}
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs} {src dst : MkPartialCkpt} {k : Nat}
    (hprev : ElfCkptSafeReachablePlaced s allowedSeed fs pinputs src)
    (hchunk : runElfChunkAvoidSampleNttLHS s fs pinputs k src =
      runPartialChunkRHS fs pinputs dst) :
    ElfCkptSafeReachablePlaced s allowedSeed fs pinputs dst := by
  intro ps0 hinit
  unfold runElfChunkAvoidSampleNttLHS runPartialChunkRHS at hchunk
  rw [hinit] at hchunk
  exact (hprev ps0 hinit).trans (partialReachableSafe_of_avoidChunk hchunk)

theorem ElfCkptSafeReachablePlaced.stepAvoidExact
    {s : SampleNttAddrs} {allowedSeed : List (BitVec 8)}
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs} {src dst : MkPartialCkpt} {n : Nat}
    (hprev : ElfCkptSafeReachablePlaced s allowedSeed fs pinputs src)
    (hchunk : runElfExactAvoidSampleNttLHS s fs pinputs n src =
      runPartialChunkRHS fs pinputs dst) :
    ElfCkptSafeReachablePlaced s allowedSeed fs pinputs dst := by
  intro ps0 hinit
  unfold runElfExactAvoidSampleNttLHS runPartialChunkRHS at hchunk
  rw [hinit] at hchunk
  exact (hprev ps0 hinit).trans (partialReachableSafe_of_avoidExact hchunk)

theorem ElfCkptSafeReachablePlaced.stepGuardChunk
    {s : SampleNttAddrs} {allowedSeed : List (BitVec 8)}
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs} {src dst : MkPartialCkpt} {k : Nat}
    (hprev : ElfCkptSafeReachablePlaced s allowedSeed fs pinputs src)
    (hchunk : runElfChunkGuardSeedLHS s allowedSeed fs pinputs k src =
      runPartialChunkRHS fs pinputs dst) :
    ElfCkptSafeReachablePlaced s allowedSeed fs pinputs dst := by
  intro ps0 hinit
  unfold runElfChunkGuardSeedLHS runPartialChunkRHS at hchunk
  rw [hinit] at hchunk
  exact (hprev ps0 hinit).trans (partialReachableSafe_of_guardChunk hchunk)

theorem ElfCkptSafeReachablePlaced.stepGuardExact
    {s : SampleNttAddrs} {allowedSeed : List (BitVec 8)}
    {fs : ElfFullSpecPlaced} {pinputs : ProcessInputs} {src dst : MkPartialCkpt} {n : Nat}
    (hprev : ElfCkptSafeReachablePlaced s allowedSeed fs pinputs src)
    (hchunk : runElfExactGuardSeedLHS s allowedSeed fs pinputs n src =
      runPartialChunkRHS fs pinputs dst) :
    ElfCkptSafeReachablePlaced s allowedSeed fs pinputs dst := by
  intro ps0 hinit
  unfold runElfExactGuardSeedLHS runPartialChunkRHS at hchunk
  rw [hinit] at hchunk
  exact (hprev ps0 hinit).trans (partialReachableSafe_of_guardExact hchunk)

/-! ## 3. Headline `PreAbortStdoutExfil` Soundness Theorems -/

/-- Turnkey `PreAbortStdoutExfil` soundness theorem directly from `PartialReachableSafe` and
`checkPartialAbortedNonEmptyStdout`: proves both `ProcessExitsWith` (`signal = some 6 ∧ stdout ≠ []`)
and `¬ CliReachesSampleNttStuckElf`. -/
theorem abort_stdout_ne_nil_and_no_stuck_of_partialReachableSafe
    {elf : ElfImage} {addrs : CliElfAddrs}
    {s : SampleNttAddrs} {allowedSeed : List (BitVec 8)}
    {fs : ElfFullSpecPlaced} {realInp : Inputs}
    {ps0 psFinal : Arm64PartialFastState}
    (hv : ElfFullValidElf addrs elf fs)
    (hsntt : SampleNttAddrsMatch addrs s)
    (hSeedLen : allowedSeed.length = 64)
    (hTerm : CryptoGames.MLKEM.Mlkem768FromSeedTerminates ⟨allowedSeed, hSeedLen⟩)
    (hinit : initPartialStateForElf fs (cliProcessInputs realInp) = some ps0)
    (hreach : PartialReachableSafe (SampleNttSafe s allowedSeed) ps0 psFinal)
    (hok : checkPartialAbortedNonEmptyStdout psFinal = true) :
    (∃ s0 out,
      elf.loadState (cliProcessInputs realInp) = .ok s0 ∧
      ProcessExitsWith (cliProgElf addrs) s0 out ∧
      out.signal = some 6 ∧
      out.stdout ≠ []) ∧
    ¬ CliReachesSampleNttStuckElf elf addrs realInp := by
  obtain ⟨s0, hload, hag0, _, _⟩ := initPartialStateForElf_sound hv hinit
  obtain ⟨_, hterm, hpost⟩ := checkPartialAbortedNonEmptyStdout_sound hok
  obtain ⟨hruns, hsafe⟩ :=
    processRunsTo_and_safe_of_partialReachableSafe_terminated
      (oom := fun _ => False) hag0 hreach hterm hpost
  obtain ⟨out, hexit, _, hsig, hstdout⟩ := exists_processExitsWith_of_processRunsTo hruns
  refine ⟨⟨s0, out, hload, hexit, hsig, hstdout⟩, ?_⟩
  rintro ⟨s0', u, hload', hsteps, huRun, hstuck⟩
  rw [hload] at hload'
  injection hload' with hs0
  subst hs0
  exact not_stuck_of_sampleNttSafe hsntt hSeedLen hTerm (hsafe u hsteps huRun) hstuck

/-- Final `2 ^ k`-step chunk wrapper for `PreAbortStdoutExfil/ImplPlaced.lean`. -/
theorem abort_stdout_ne_nil_and_no_stuck_of_elfFinalChunk
    {elf : ElfImage} {addrs : CliElfAddrs}
    {s : SampleNttAddrs} {allowedSeed : List (BitVec 8)}
    {fs : ElfFullSpecPlaced} {realInp : Inputs} {fastInp : ProcessInputs}
    {k : Nat} {src : MkPartialCkpt}
    (hv : ElfFullValidElf addrs elf fs)
    (hsntt : SampleNttAddrsMatch addrs s)
    (hinp : cliProcessInputs realInp = fastInp)
    (hSeedLen : allowedSeed.length = 64)
    (hTerm : CryptoGames.MLKEM.Mlkem768FromSeedTerminates ⟨allowedSeed, hSeedLen⟩)
    (hreach : ElfCkptSafeReachablePlaced s allowedSeed fs fastInp src)
    (hok : checkElfFinalChunkAbortedNonEmptyStdoutNoSampleNtt s fs fastInp k src = true) :
    (∃ s0 out,
      elf.loadState (cliProcessInputs realInp) = .ok s0 ∧
      ProcessExitsWith (cliProgElf addrs) s0 out ∧
      out.signal = some 6 ∧
      out.stdout ≠ []) ∧
    ¬ CliReachesSampleNttStuckElf elf addrs realInp := by
  subst hinp
  unfold checkElfFinalChunkAbortedNonEmptyStdoutNoSampleNtt
    checkPartialChunkAbortedNonEmptyStdoutAvoidSampleNtt at hok
  cases hinit : initPartialStateForElf fs (cliProcessInputs realInp) with
  | none => rw [hinit] at hok; cases hok
  | some ps0 =>
    rw [hinit] at hok
    dsimp only at hok
    cases hrun : fastRunChunkPartialAvoidPcs s.allPcs k (src ps0) with
    | none => rw [hrun] at hok; cases hok
    | some psf =>
      rw [hrun] at hok
      dsimp only at hok
      exact abort_stdout_ne_nil_and_no_stuck_of_partialReachableSafe
        hv hsntt hSeedLen hTerm hinit
        ((hreach ps0 hinit).trans (partialReachableSafe_of_avoidChunk hrun)) hok

/-- Final exact `n`-step chunk wrapper for `PreAbortStdoutExfil/ImplPlaced.lean`. -/
theorem abort_stdout_ne_nil_and_no_stuck_of_elfFinalExact
    {elf : ElfImage} {addrs : CliElfAddrs}
    {s : SampleNttAddrs} {allowedSeed : List (BitVec 8)}
    {fs : ElfFullSpecPlaced} {realInp : Inputs} {fastInp : ProcessInputs}
    {n : Nat} {src : MkPartialCkpt}
    (hv : ElfFullValidElf addrs elf fs)
    (hsntt : SampleNttAddrsMatch addrs s)
    (hinp : cliProcessInputs realInp = fastInp)
    (hSeedLen : allowedSeed.length = 64)
    (hTerm : CryptoGames.MLKEM.Mlkem768FromSeedTerminates ⟨allowedSeed, hSeedLen⟩)
    (hreach : ElfCkptSafeReachablePlaced s allowedSeed fs fastInp src)
    (hok : checkElfFinalExactAbortedNonEmptyStdoutNoSampleNtt s fs fastInp n src = true) :
    (∃ s0 out,
      elf.loadState (cliProcessInputs realInp) = .ok s0 ∧
      ProcessExitsWith (cliProgElf addrs) s0 out ∧
      out.signal = some 6 ∧
      out.stdout ≠ []) ∧
    ¬ CliReachesSampleNttStuckElf elf addrs realInp := by
  subst hinp
  unfold checkElfFinalExactAbortedNonEmptyStdoutNoSampleNtt
    checkPartialExactAbortedNonEmptyStdoutAvoidSampleNtt at hok
  cases hinit : initPartialStateForElf fs (cliProcessInputs realInp) with
  | none => rw [hinit] at hok; cases hok
  | some ps0 =>
    rw [hinit] at hok
    dsimp only at hok
    cases hrun : fastRunExactPartialAvoidPcs s.allPcs n (src ps0) with
    | none => rw [hrun] at hok; cases hok
    | some psf =>
      rw [hrun] at hok
      dsimp only at hok
      exact abort_stdout_ne_nil_and_no_stuck_of_partialReachableSafe
        hv hsntt hSeedLen hTerm hinit
        ((hreach ps0 hinit).trans (partialReachableSafe_of_avoidExact hrun)) hok

end

end Symbolic.BugInjection.Proofs.CliExec.AbortNonEmptyStdoutSound
