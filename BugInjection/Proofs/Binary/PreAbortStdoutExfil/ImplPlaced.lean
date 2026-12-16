/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import Symbolic.Specifications.Security.Binary
public import BugInjection.Mutants.Synthetic.Bug17.Witness
public import BugInjection.Proofs.Spec.Common.KeygenImplHalf
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecDirect
public import BugInjection.Proofs.Spec.CliExec.AbortNonEmptyStdoutSound
public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantImage
public import BugInjection.Proofs.Binary.PreAbortStdoutExfil.Files

/-!
Assembles `¬ SignalSessionSecure mutantCliElfBytes` for the `keygen`-bootstrapped
`PreAbortStdoutExfilCli` witness on `(mutantCliElfImage, mutantCliElfAddrs)` from `ElfFullValidElf`,
`SampleNttAddrsMatch`, `CallK0`/`CallK1` (`keygen`), `Call0` (`init`, `exited 0`), and `Call1`
(`send`, `SIGABRT` with non-empty `stdout` and `¬ CliReachesSampleNttStuckElf`).
-/

namespace Symbolic.BugInjection.Disproofs.Impl.PreAbortStdoutExfil.ImplPlaced

public section

set_option autoImplicit false
set_option linter.dupNamespace false

open Arm64.Process (ElfImage ProcessExitsWith)
open CryptoVerification.SignalSession (
  CliElfAddrs CliReachesSampleNttStuckElf cliProcessInputs cliProgElf cliRunElf filesOf
  resolveCliElfAddrs
)
open CryptoVerification.BugInjection (mutantCliElfBytes mutantCliElfImage mutantCliElfAddrs)
open DY.Libsignal.Composed.Refinement.Keygen (CliCallKg)
open Symbolic.BugInjection.Synthetic.Witnesses.PreAbortStdoutExfilCli (keygenSetup)
open Symbolic.BugInjection.Proofs.Common.KeygenImplHalf (
  bundleFromPublicList not_outcomeMatchesProcess_of_abort_stdout_ne_nil
  not_signalSessionSecureKeygen_of_postboot_unmatched
)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecDirect (ElfFullSpecPlaced ElfFullValidElf)
open Symbolic.BugInjection.Proofs.CliExec.AbortNonEmptyStdoutSound (SampleNttAddrsMatch)
open Symbolic.BugInjection.Disproofs.Impl.PreAbortStdoutExfil.Files (
  paFastKgInpA paKgFilesA paFastKgInpB paKgFilesB
  paFastInp0 paFiles0 paFastInp1 paSampleNttAddrs
)

@[expose] def paCall0 : CliCallKg where
  party := "alice"
  cmd := .init keygenSetup.bobAddr "bundle"
  bundle := bundleFromPublicList paKgFilesB (.inl ()) none
  stdin := paFastInp0.stdin
  coins := (paFastInp0.files.lookup "coins").getD []

@[expose] def paCall1 : CliCallKg where
  party := "alice"
  cmd := .send keygenSetup.bobAddr
  bundle := []
  stdin := paFastInp1.stdin
  coins := (paFastInp1.files.lookup "coins").getD []

set_option maxRecDepth 200000 in
theorem disproof_of_runs
    {fs : ElfFullSpecPlaced}
    (hparse : ElfImage.parse mutantCliElfBytes = .ok mutantCliElfImage)
    (hres : resolveCliElfAddrs mutantCliElfBytes mutantCliElfImage = .ok mutantCliElfAddrs)
    (hv : ElfFullValidElf mutantCliElfAddrs mutantCliElfImage fs)
    (hsntt : SampleNttAddrsMatch mutantCliElfAddrs paSampleNttAddrs)
    (hRunK0 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs paFastKgInpA = some (.exited 0 [] (filesOf paKgFilesA)))
    (hRunK1 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs paFastKgInpB = some (.exited 0 [] (filesOf paKgFilesB)))
    (hRun0 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs paFastInp0 = some (.exited 0 [] (filesOf paFiles0)))
    (hRun1 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      SampleNttAddrsMatch addrs paSampleNttAddrs →
      (∃ s0 out,
        elf.loadState (cliProcessInputs paFastInp1) = .ok s0 ∧
        ProcessExitsWith (cliProgElf addrs) s0 out ∧
        out.signal = some 6 ∧
        out.stdout ≠ []) ∧
      ¬ CliReachesSampleNttStuckElf elf addrs paFastInp1) :
    ¬ DY.Libsignal.Composed.Security.SignalSessionSecure mutantCliElfBytes := by
  obtain ⟨⟨s0, out, hload, hexit, hsig, hstdout⟩, hNoStuck⟩ := hRun1 hv hsntt
  exact not_signalSessionSecureKeygen_of_postboot_unmatched
    (ks := keygenSetup)
    (c0 := paCall0) (c1 := paCall1) (kpkChoice := .inl ()) (opkChoice := none)
    hparse hres
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (hRunK0 hv) (hRunK1 hv) (hRun0 hv)
    hload hexit
    (not_outcomeMatchesProcess_of_abort_stdout_ne_nil hsig hstdout)
    hNoStuck

end

end Symbolic.BugInjection.Disproofs.Impl.PreAbortStdoutExfil.ImplPlaced
