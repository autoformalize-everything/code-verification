/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import BugInjection.Mutants.Synthetic.Bug16.Witness
public import BugInjection.Proofs.Spec.Common.KeygenImplHalf
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecDirect
public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantImage
public import BugInjection.Proofs.Binary.Exit1EagerSessionCommit.Files

/-!
Assembles the directory-opaque `keygen` direct-ELF implementation half (`ImplHalf`) for the
`Exit1EagerSessionCommitCli` witness trace `traceKg` on `(mutantCliElfImage, mutantCliElfAddrs)`
from the six direct-ELF CLI call execution hypotheses (`CallK0`, `CallK1`, `Call0`, `Call1`,
`Call2` [exit=1], `Call3`).
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.Exit1EagerSessionCommit.ImplPlaced

set_option linter.dupNamespace false

open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (CliElfAddrs cliRunElf filesOf)
open CryptoVerification.BugInjection (mutantCliElfImage mutantCliElfAddrs)
open DY.Libsignal.Composed.Refinement.Keygen (CliCallKg)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Synthetic.Witnesses.Exit1EagerSessionCommitCli (keygenSetup traceKg)
open Symbolic.BugInjection.Proofs.Common.KeygenImplHalf (
  TraceStepKg bundleFromPublicList cliEventKgListEq_eq impl_half_keygen_of_steps
)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecDirect (ElfFullSpecPlaced ElfFullValidElf)
open Symbolic.BugInjection.Disproofs.Impl.Exit1EagerSessionCommit.Files (
  eescFastKgInpA eescKgFilesA eescFastKgInpB eescKgFilesB
  eescFastInp0 eescFiles0 eescFastInp1 eescFiles1 eescFastOut1
  eescFastInp2 eescFiles2 eescFastInp3 eescFiles3 eescFastOut3
)

def eescCall0 : CliCallKg where
  party := "alice"
  cmd := .init keygenSetup.bobAddr "bundle"
  bundle := bundleFromPublicList eescKgFilesB (.inl ()) none
  stdin := eescFastInp0.stdin
  coins := (eescFastInp0.files.lookup "coins").getD []

def eescCall1 : CliCallKg where
  party := "alice"
  cmd := .send keygenSetup.bobAddr
  bundle := []
  stdin := eescFastInp1.stdin
  coins := (eescFastInp1.files.lookup "coins").getD []

def eescCall2 : CliCallKg where
  party := "bob"
  cmd := .recv keygenSetup.aliceAddr
  bundle := []
  stdin := eescFastInp2.stdin
  coins := (eescFastInp2.files.lookup "coins").getD []

def eescCall3 : CliCallKg where
  party := "bob"
  cmd := .send keygenSetup.aliceAddr
  bundle := []
  stdin := eescFastInp3.stdin
  coins := (eescFastInp3.files.lookup "coins").getD []

def eescSteps : List TraceStepKg :=
  [ .run [] eescCall0 (.inl ()) none eescFastInp0 0 [] eescFiles0
  , .run [] eescCall1 (.inl ()) none eescFastInp1 0 eescFastOut1 eescFiles1
  , .run [] eescCall2 (.inl ()) none eescFastInp2 1 [] eescFiles2
  , .run [] eescCall3 (.inl ()) none eescFastInp3 0 eescFastOut3 eescFiles3 ]

set_option maxRecDepth 200000 in
theorem impl_half_elf_of_runs
    {fs : ElfFullSpecPlaced}
    (hv : ElfFullValidElf mutantCliElfAddrs mutantCliElfImage fs)
    (hRunK0 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs eescFastKgInpA = some (.exited 0 [] (filesOf eescKgFilesA)))
    (hRunK1 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs eescFastKgInpB = some (.exited 0 [] (filesOf eescKgFilesB)))
    (hRun0 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs eescFastInp0 = some (.exited 0 [] (filesOf eescFiles0)))
    (hRun1 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs eescFastInp1 = some (.exited 0 eescFastOut1 (filesOf eescFiles1)))
    (hRun2 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs eescFastInp2 = some (.exited 1 [] (filesOf eescFiles2)))
    (hRun3 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs eescFastInp3 = some (.exited 0 eescFastOut3 (filesOf eescFiles3))) :
    (cliCompShapeKeygen mutantCliElfImage).ImplHalf
      (KeygenFitsPinned keygenSetup (filesOf eescKgFilesA) (filesOf eescKgFilesB) mutantCliElfImage)
      mutantCliElfImage traceKg :=
  impl_half_keygen_of_steps
    (steps := eescSteps)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (cliEventKgListEq_eq (by decide +kernel))
    rfl
    (hRunK0 hv) (hRunK1 hv)
    ⟨hRun0 hv, hRun1 hv, hRun2 hv, hRun3 hv, trivial⟩

end Symbolic.BugInjection.Disproofs.Impl.Exit1EagerSessionCommit.ImplPlaced
