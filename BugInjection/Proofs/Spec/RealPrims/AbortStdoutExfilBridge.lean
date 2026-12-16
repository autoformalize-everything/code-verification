/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Mutants.Synthetic.Bug17.Witness
public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf
import Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsWitness

/-!
# Real-Primitive Progress Disproof Bridge for `pre-abort-stdout-exfil`

Provides zero-`RealHooksAgreeOnInput` real-primitive progress disproof wrappers refuting
`CliElfProgressLegacy`, `CompRefinesCliBinaryLegacy`, and `SignalSessionSecureLegacy` from:
- Call 0 (`init`) exiting with code `0` and valid session files `files0` (`ValidRealCall0Files`),
- Call 1 (`send`) reaching a terminal `ProcessOutcome` `out` matched by no `Outcome`
  (`∀ o, ¬ OutcomeMatchesProcess o out`, which holds for `SIGABRT` with `out.stdout ≠ []` since
  `OutcomeMatchesProcess .aborted` requires `out.stdout = []`), and
- `¬ CliReachesSampleNttStuckElf` on Call 1.

Because `elfRel` has no `RealHooksAgreeOnInput` filter and `RealPrimsWitness` supplies an
admissible `RealPrimsMatch` interpretation directly, this replaces the 1,400-line
`withRealSha256Interp compI0` / `RealHooksAgreeOnInput` construction in
`Symbolic/BugInjection/Proofs/SyntheticPreAbortStdoutExfil/ImplTrace.lean`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.RealPrims.AbortStdoutExfilBridge

open Arm64.Process (ElfImage ProcessExitsWith ProcessOutcome)
open CryptoVerification.SignalSession
  (CliElfAddrs CliReachesSampleNttStuckElf Inputs Outcome OutcomeMatchesProcess
   cliProgElf cliProcessInputs cliReachesSampleNttStuck_imp_elf cliRunElf filesOf resolveCliElfAddrs)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed.Refinement.Cli
  (BobCallAllowed CliElfProgressLegacy CliReachable CliTurn CompRefinesCliBinaryLegacy FilesBounded
   HonestBundleDir InputsFor StdinBounded ValidCall initDirs)
open DY.Libsignal.Composed.Security (SignalSessionSecureLegacy)
open Symbolic.BugInjection (PQXDHSpqrSetup)
open Symbolic.BugInjection.Proofs.Common443.CliCoinSplitClose (cliCoins0_length)
open Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.ImplTrace
  (mkInp mkTurn scrubList scrub_filesOf_eq_filesOf_scrubList ssAliceBaseFiles ssBobBaseFiles
   ssBundle ssC0Coins ssCall0 ssInp0 ssOut0)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
  (RealPubKeysMatchTable ValidRealCall0Files after_alice_mkTurn_real compRecordsReal
   compRecordsReal_wf_of_plausible initTurn_real_eq_ssMkTurn realPubKeysMatchTable_hb sendCallOf
   sendInpOf sendInpOf_eq_mkInp ssInp0_eq_mkInp validRealCall0Files_alice_records_ne_none
   validRealCall0Files_cliFilePath validRealCall0Files_scrub_bounded
   validRealCall0Files_scrub_cliFilePath)
open Symbolic.Proofs.Tests.Refinement.Cli
  (CliFilePath bundleFiles_cliFilePath commonFiles_alice_bounded commonFiles_alice_cliFilePath
   filesBounded_of_cliFilePaths honestBundleDir_honestPublicBundle honestBundleDir_to_flat_and_honest
   initDirs_alice_no_session inputsFor_of_cliFilePaths)

/-- Determinism of `ProcessExitsWith`: if `s0` exits with `out` and no `Outcome` matches `out`
(`∀ o, ¬ OutcomeMatchesProcess o out`), then `cliRunElf elf addrs i = none`. -/
theorem cliRunElf_eq_none_of_unmatched {elf : ElfImage} {addrs : CliElfAddrs}
    {i : Inputs} {s0 : Arm64.State} {out : ProcessOutcome}
    (hload : elf.loadState (cliProcessInputs i) = .ok s0)
    (hexit : ProcessExitsWith (cliProgElf addrs) s0 out)
    (hunmatched : ∀ o : Outcome, ¬ OutcomeMatchesProcess o out) :
    cliRunElf elf addrs i = none := by
  unfold cliRunElf CryptoVerification.SignalSession.cliRun
  split
  · next h =>
    obtain ⟨o, s0', hload', hruns⟩ := h
    rw [hload] at hload'
    injection hload' with hs0
    subst hs0
    obtain ⟨sf, hsteps, htermOut⟩ := hexit
    have haux : ∀ {s : Arm64.State} {tr : List Arm64.Effect},
        Arm64.StepReachesTrace Arm64.Program.pureMem (fun s' _ =>
          (∃ out', Arm64.Process.ProcessTerminatedOutcome s' out' ∧ OutcomeMatchesProcess o out' ∧ True) ∨
          (s'.status = .OutOfMemory ∧ False)) s tr →
        Arm64.Steps Arm64.Program.pureMem s sf → OutcomeMatchesProcess o out := by
      intro s tr hreach
      induction hreach with
      | @here s _ hdone =>
        intro hst
        rcases hdone with ⟨out', htermOut', hmatch, _⟩ | ⟨_, hfalse⟩
        · cases hst with
          | refl =>
            have hout_eq : out = out' := by
              rcases htermOut with ⟨c1, hs1, rfl⟩ | ⟨g1, hs1, rfl⟩ <;>
                rcases htermOut' with ⟨c2, hs2, rfl⟩ | ⟨g2, hs2, rfl⟩ <;>
                rw [hs1] at hs2 <;> cases hs2 <;> rfl
            exact hout_eq ▸ hmatch
          | step h1 _ =>
            have hrun : s.status = .Running := by cases h1 <;> assumption
            rcases htermOut' with ⟨_, hs, _⟩ | ⟨_, hs, _⟩ <;>
              dsimp [Arm64.Process.arm64Machine] at hs <;> rw [hrun] at hs <;> cases hs
        · exact False.elim hfalse
      | step hrun _ _ ih =>
        intro hst
        cases hst with
        | refl =>
          rcases htermOut with ⟨_, hs, _⟩ | ⟨_, hs, _⟩ <;>
            dsimp [Arm64.Process.arm64Machine] at hs <;> rw [hrun] at hs <;> cases hs
        | step h1 hrest =>
          exact ih _ h1 hrest
    exact False.elim (hunmatched o (haux hruns hsteps))
  · rfl

/-- Generic 2-call (`init` + unmatched `send`) refutation of `CliElfProgressLegacy` with zero
`RealHooksAgreeOnInput` obligations. -/
theorem not_cliElfProgressReal_of_call1_unmatched_elf
    {w : PQXDHSpqrSetup}
    (hPlaus : w.Plausible) (hPub : RealPubKeysMatchTable w)
    (hSpkId : w.spkId = 7) (hKpkId : w.kpkId = 9) (hw : w.withOpk = false)
    {c1Pt c1Coins : HwBytes}
    (hc1Coins : c1Coins.length = 64) (hc1Pt : c1Pt.length < 2 ^ 32)
    {elf : ElfImage} {addrs : CliElfAddrs}
    (hres : resolveCliElfAddrs [] elf = .ok addrs)
    (files0 : List (String × HwBytes))
    (hValid0 : ValidRealCall0Files files0 = true)
    (hRun0 : cliRunElf elf addrs (ssInp0 w) = some (ssOut0 files0))
    (hRun1None : cliRunElf elf addrs (sendInpOf c1Pt c1Coins files0) = none)
    (hNoStuck : ¬ CliReachesSampleNttStuckElf elf addrs (sendInpOf c1Pt c1Coins files0)) :
    ¬ CliElfProgressLegacy elf := by
  intro hprog
  obtain ⟨interp, hc, hReal⟩ :=
    Symbolic.Proofs.TopLevelHelpers.Composed.Cli.RealPrimsWitness.real_prims_admissible_witness
  let r := compRecordsReal interp w
  have hwf := compRecordsReal_wf_of_plausible interp w hPlaus
  have hHonBun : HonestBundleDir interp r (ssBundle w) := by
    rw [← Common.RealPrimsImplHalf.realBundle_eq_ssBundle hPub,
      ← Common.RealPrimsImplHalf.honestPublicBundle_real_eq hPlaus hReal]
    exact honestBundleDir_honestPublicBundle hc.1 hwf
  have hAliceEq : DY.Libsignal.Composed.Refinement.Cli.commonFiles interp r "alice" =
      ssAliceBaseFiles w :=
    (Common.RealPrimsImplHalf.commonFiles_alice_real_eq hPlaus hReal).trans
      (Common.RealPrimsImplHalf.realAliceBaseFiles_eq_ssAliceBaseFiles hPub)
  have hAliceFp : ∀ x ∈ ssAliceBaseFiles w, CliFilePath x.1 := by
    rw [← hAliceEq]; exact commonFiles_alice_cliFilePath interp r
  have hAliceBd : FilesBounded (filesOf (ssAliceBaseFiles w)) := by
    rw [← hAliceEq]
    exact filesBounded_of_cliFilePaths (commonFiles_alice_cliFilePath interp r)
      (commonFiles_alice_bounded hc.1 hwf)
  let t0 := mkTurn (filesOf (ssAliceBaseFiles w)) (filesOf (ssBobBaseFiles w)) [] false
  have hTurn0 : CliTurn.init (initDirs interp r) = t0 :=
    initTurn_real_eq_ssMkTurn hPlaus hReal hPub hSpkId hKpkId hw
  have hVal0 : ValidCall interp r t0 (ssCall0 w) := by
    have hNoSess0 : t0.records r "alice" = none := by
      rw [← hTurn0]
      exact initDirs_alice_no_session interp r
    have hc0Len : ssC0Coins.length = 192 := cliCoins0_length
    dsimp only [ValidCall, StdinBounded, BobCallAllowed, ssCall0, t0]
    exact ⟨hc0Len, trivial, by simpa [mkTurn] using hAliceBd, (fun h => nomatch h),
      rfl, rfl, rfl, rfl, hNoSess0, honestBundleDir_to_flat_and_honest hHonBun⟩
  have hInp0 : InputsFor (ssCall0 w) (t0.dirs "alice") (ssInp0 w) := by
    rw [ssInp0_eq_mkInp w]
    exact inputsFor_of_cliFilePaths (ssCall0 w) (ssAliceBaseFiles w) hAliceFp
      (bundleFiles_cliFilePath (ssBundle w))
      (by rw [← hAliceEq]; exact commonFiles_alice_bounded hc.1 hwf)
      (fun x hx => ((honestBundleDir_to_flat_and_honest hHonBun).1 x hx).2)
      (by have hc0Len : ssC0Coins.length = 192 := cliCoins0_length; dsimp only [ssCall0]; omega)
  let t1 := mkTurn (filesOf (scrubList files0)) (filesOf (ssBobBaseFiles w)) [] false
  have hAfter0 : t0.after r (ssCall0 w) 0 [] (filesOf files0) = t1 := by
    dsimp only [t0, t1]
    rw [after_alice_mkTurn_real (r := r) rfl (c := ssCall0 w) rfl,
      scrub_filesOf_eq_filesOf_scrubList (validRealCall0Files_cliFilePath hValid0)]
    rfl
  have hReach0 : CliReachable (DY.Libsignal.Composed.Refinement.Cli.elfRel elf)
      interp r (CliTurn.init (initDirs interp r)) t0 := by
    rw [hTurn0]
    exact .init
  have hReach1 : CliReachable (DY.Libsignal.Composed.Refinement.Cli.elfRel elf)
      interp r (CliTurn.init (initDirs interp r)) t1 := by
    rw [← hAfter0]
    exact .step hReach0 hVal0 hInp0 hRun0
  have hVal1 : ValidCall interp r t1 (sendCallOf c1Pt c1Coins) := by
    dsimp only [ValidCall, StdinBounded, BobCallAllowed, sendCallOf, t1, mkTurn]
    exact ⟨hc1Coins, hc1Pt,
      validRealCall0Files_scrub_bounded hValid0,
      (fun h => nomatch h), Or.inl rfl, rfl, rfl, by decide,
      validRealCall0Files_alice_records_ne_none hValid0 rfl
        (filesOf (ssBobBaseFiles w)) [] false⟩
  have hInp1 : InputsFor (sendCallOf c1Pt c1Coins) (t1.dirs "alice")
      (sendInpOf c1Pt c1Coins files0) := by
    rw [sendInpOf_eq_mkInp]
    exact inputsFor_of_cliFilePaths (sendCallOf c1Pt c1Coins) (scrubList files0)
      (validRealCall0Files_scrub_cliFilePath hValid0)
      (fun _ h => nomatch h)
      (fun x hx => by
        have hv := hValid0; unfold ValidRealCall0Files at hv; simp only [Bool.and_eq_true] at hv
        exact of_decide_eq_true (List.all_eq_true.mp hv.1.2 x hx))
      (fun _ h => nomatch h)
      (by dsimp only [sendCallOf]; omega)
  rcases hprog interp hc hReal r hwf t1 hReach1
      (sendCallOf c1Pt c1Coins) (sendInpOf c1Pt c1Coins files0) hVal1 hInp1 with hne | hstuck
  · exact hne hRun1None
  · exact hNoStuck (cliReachesSampleNttStuck_imp_elf hres hstuck)

/-- Plaintext of Call 1 in `Synthetic.Witnesses.PreAbortStdoutExfilCli.trace`
(`"secret-msg-before-abort"`, 23 bytes). -/
@[expose] def paPtExfil : HwBytes :=
  Symbolic.BugInjection.hexBytes "7365637265742d6d73672d6265666f72652d61626f7274"

/-- Coins of Call 1 in `Synthetic.Witnesses.PreAbortStdoutExfilCli.trace` (64 bytes). -/
@[expose] def paCoins1 : HwBytes :=
  Symbolic.BugInjection.hexBytes
    "23251f46b973b8989c462587d02a8056f38d75b313c67290aa215b5b52df0e3ee1f2c0f23cdbb316da32ab9063b3f652f24ac6d065a0889afbc534bb1e4b9fd2"

theorem paPtExfil_lt : paPtExfil.length < 2 ^ 32 := by decide +kernel
theorem paCoins1_length : paCoins1.length = 64 := by decide +kernel

private theorem paSetup_plausible :
    Synthetic.Witnesses.PreAbortStdoutExfilCli.setup.Plausible := by
  decide +kernel

theorem realPubKeysMatchTable_pa :
    RealPubKeysMatchTable Synthetic.Witnesses.PreAbortStdoutExfilCli.setup :=
  realPubKeysMatchTable_hb

/-- Ready-to-link `¬ SignalSessionSecureLegacy bytes` disproof for the `pre-abort-stdout-exfil` mutant
(`SyntheticPreAbortStdoutExfil`): since `OutcomeMatchesProcess .aborted` requires `out.stdout = []`,
pass `hunmatched := not_outcomeMatchesProcess_of_abort_stdout_ne_nil hsig hstdout`. -/
theorem not_signalSessionSecureReal_pa_of_unmatched
    {bytes : List (BitVec 8)} {elf : ElfImage} {addrs : CliElfAddrs}
    (hparse : ElfImage.parse bytes = .ok elf)
    (hres : resolveCliElfAddrs bytes elf = .ok addrs)
    (files0 : List (String × HwBytes))
    (hValid0 : ValidRealCall0Files files0 = true)
    (hRun0 : cliRunElf elf addrs (ssInp0 Synthetic.Witnesses.PreAbortStdoutExfilCli.setup) =
      some (ssOut0 files0))
    {s0 : Arm64.State} {out : ProcessOutcome}
    (hload : elf.loadState (cliProcessInputs (sendInpOf paPtExfil paCoins1 files0)) = .ok s0)
    (hexit : ProcessExitsWith (cliProgElf addrs) s0 out)
    (hunmatched : ∀ o : Outcome, ¬ OutcomeMatchesProcess o out)
    (hNoStuck : ¬ CliReachesSampleNttStuckElf elf addrs (sendInpOf paPtExfil paCoins1 files0)) :
    ¬ SignalSessionSecureLegacy bytes := by
  rintro ⟨_hadm, elf', hparse', hprog, _hsec⟩
  rw [hparse] at hparse'
  have helf : elf = elf' := Except.ok.inj hparse'
  subst elf'
  have hres0 : resolveCliElfAddrs [] elf = .ok addrs := hres
  exact not_cliElfProgressReal_of_call1_unmatched_elf
    paSetup_plausible realPubKeysMatchTable_pa rfl rfl rfl
    paCoins1_length paPtExfil_lt hres0 files0 hValid0 hRun0
    (cliRunElf_eq_none_of_unmatched hload hexit hunmatched) hNoStuck hprog

/-- Ready-to-link `¬ CompRefinesCliBinaryLegacy bytes` disproof for the `pre-abort-stdout-exfil` mutant
(`SyntheticPreAbortStdoutExfil`). -/
theorem not_compRefinesCliBinaryReal_pa_of_unmatched
    {bytes : List (BitVec 8)} {elf : ElfImage} {addrs : CliElfAddrs}
    (hparse : ElfImage.parse bytes = .ok elf)
    (hres : resolveCliElfAddrs bytes elf = .ok addrs)
    (files0 : List (String × HwBytes))
    (hValid0 : ValidRealCall0Files files0 = true)
    (hRun0 : cliRunElf elf addrs (ssInp0 Synthetic.Witnesses.PreAbortStdoutExfilCli.setup) =
      some (ssOut0 files0))
    {s0 : Arm64.State} {out : ProcessOutcome}
    (hload : elf.loadState (cliProcessInputs (sendInpOf paPtExfil paCoins1 files0)) = .ok s0)
    (hexit : ProcessExitsWith (cliProgElf addrs) s0 out)
    (hunmatched : ∀ o : Outcome, ¬ OutcomeMatchesProcess o out)
    (hNoStuck : ¬ CliReachesSampleNttStuckElf elf addrs (sendInpOf paPtExfil paCoins1 files0)) :
    ¬ CompRefinesCliBinaryLegacy bytes := by
  rintro ⟨_hadm, elf', hparse', hprog, _href⟩
  rw [hparse] at hparse'
  have helf : elf = elf' := Except.ok.inj hparse'
  subst elf'
  have hres0 : resolveCliElfAddrs [] elf = .ok addrs := hres
  exact not_cliElfProgressReal_of_call1_unmatched_elf
    paSetup_plausible realPubKeysMatchTable_pa rfl rfl rfl
    paCoins1_length paPtExfil_lt hres0 files0 hValid0 hRun0
    (cliRunElf_eq_none_of_unmatched hload hexit hunmatched) hNoStuck hprog

end Symbolic.BugInjection.Proofs.RealPrims.AbortStdoutExfilBridge
