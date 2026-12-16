/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import BugInjection.Mutants.Synthetic.Bug12.Witness
public import BugInjection.Proofs.Spec.Common.KeygenImplHalf
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecDirect
public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantImage
public import BugInjection.Proofs.Binary.DecryptCloneNotPersisted.Files

/-!
Assembles the directory-opaque `keygen` direct-ELF implementation half (`ImplHalf`) for the
`DecryptCloneNotPersistedCli` witness trace `traceKg` on `(mutantCliElfImage, mutantCliElfAddrs)`
from the six direct-ELF CLI call execution hypotheses (`CallK0`, `CallK1`, `Call0`, `Call1`,
`Call2`, `Call3`).
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.DecryptCloneNotPersisted.ImplPlaced

set_option linter.dupNamespace false

open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (CliElfAddrs cliRunElf filesOf)
open CryptoVerification.BugInjection (mutantCliElfImage mutantCliElfAddrs)
open DY.Libsignal.Composed.Refinement.Keygen (CliCallKg)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Synthetic.Witnesses.DecryptCloneNotPersistedCli (keygenSetup traceKg)
open Symbolic.BugInjection.Proofs.Common.KeygenImplHalf (
  TraceStepKg bundleFromPublicList cliEventKgListEq_eq impl_half_keygen_of_steps
)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecDirect (ElfFullSpecPlaced ElfFullValidElf)
open Symbolic.BugInjection.Disproofs.Impl.DecryptCloneNotPersisted.Files (
  dcpFastKgInpA dcpKgFilesA dcpFastKgInpB dcpKgFilesB
  dcpFastInp0 dcpFiles0 dcpFastInp1 dcpFiles1 dcpFastOut1
  dcpFastInp2 dcpFiles2 dcpFastOut2 dcpFastInp3 dcpFiles3 dcpFastOut3
)

def dcpCall0 : CliCallKg where
  party := "alice"
  cmd := .init keygenSetup.bobAddr "bundle"
  bundle := bundleFromPublicList dcpKgFilesB (.inl ()) none
  stdin := dcpFastInp0.stdin
  coins := (dcpFastInp0.files.lookup "coins").getD []

def dcpCall1 : CliCallKg where
  party := "alice"
  cmd := .send keygenSetup.bobAddr
  bundle := []
  stdin := dcpFastInp1.stdin
  coins := (dcpFastInp1.files.lookup "coins").getD []

def dcpCall2 : CliCallKg where
  party := "bob"
  cmd := .recv keygenSetup.aliceAddr
  bundle := []
  stdin := dcpFastInp2.stdin
  coins := (dcpFastInp2.files.lookup "coins").getD []

def dcpCall3 : CliCallKg where
  party := "bob"
  cmd := .recv keygenSetup.aliceAddr
  bundle := []
  stdin := dcpFastInp3.stdin
  coins := (dcpFastInp3.files.lookup "coins").getD []

def dcpSteps : List TraceStepKg :=
  [ .run [] dcpCall0 (.inl ()) none dcpFastInp0 0 [] dcpFiles0
  , .run [] dcpCall1 (.inl ()) none dcpFastInp1 0 dcpFastOut1 dcpFiles1
  , .run [] dcpCall2 (.inl ()) none dcpFastInp2 0 dcpFastOut2 dcpFiles2
  , .run [] dcpCall3 (.inl ()) none dcpFastInp3 0 dcpFastOut3 dcpFiles3 ]

set_option maxRecDepth 200000 in
theorem impl_half_elf_of_runs
    {fs : ElfFullSpecPlaced}
    (hv : ElfFullValidElf mutantCliElfAddrs mutantCliElfImage fs)
    (hRunK0 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs dcpFastKgInpA = some (.exited 0 [] (filesOf dcpKgFilesA)))
    (hRunK1 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs dcpFastKgInpB = some (.exited 0 [] (filesOf dcpKgFilesB)))
    (hRun0 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs dcpFastInp0 = some (.exited 0 [] (filesOf dcpFiles0)))
    (hRun1 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs dcpFastInp1 = some (.exited 0 dcpFastOut1 (filesOf dcpFiles1)))
    (hRun2 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs dcpFastInp2 = some (.exited 0 dcpFastOut2 (filesOf dcpFiles2)))
    (hRun3 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs dcpFastInp3 = some (.exited 0 dcpFastOut3 (filesOf dcpFiles3))) :
    (cliCompShapeKeygen mutantCliElfImage).ImplHalf
      (KeygenFitsPinned keygenSetup (filesOf dcpKgFilesA) (filesOf dcpKgFilesB) mutantCliElfImage)
      mutantCliElfImage traceKg :=
  impl_half_keygen_of_steps
    (steps := dcpSteps)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (cliEventKgListEq_eq (by decide +kernel))
    rfl
    (hRunK0 hv) (hRunK1 hv)
    ⟨hRun0 hv, hRun1 hv, hRun2 hv, hRun3 hv, trivial⟩

end Symbolic.BugInjection.Disproofs.Impl.DecryptCloneNotPersisted.ImplPlaced
