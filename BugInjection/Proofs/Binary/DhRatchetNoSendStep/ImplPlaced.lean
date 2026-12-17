/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import BugInjection.Mutants.Synthetic.Bug11.Witness
public import BugInjection.Proofs.Spec.Common.KeygenImplHalf
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecDirect
public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantImage
public import BugInjection.Proofs.Binary.DhRatchetNoSendStep.Files

/-!
Assembles the directory-opaque `keygen` direct-ELF implementation half (`ImplHalf`) for the
`DhRatchetNoSendStepCli` witness trace `traceKg` on `(mutantCliElfImage, mutantCliElfAddrs)`
from the seven direct-ELF CLI call execution hypotheses (`CallK0`, `CallK1`, `Call0`..`Call4`).
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.DhRatchetNoSendStep.ImplPlaced

set_option linter.dupNamespace false

open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (CliElfAddrs cliRunElf filesOf)
open CryptoVerification.BugInjection (mutantCliElfImage mutantCliElfAddrs)
open DY.Libsignal.Composed.Refinement.Keygen (CliCallKg)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Synthetic.Witnesses.DhRatchetNoSendStepCli (keygenSetup traceKg)
open Symbolic.BugInjection.Proofs.Common.KeygenImplHalf (
  TraceStepKg bundleFromPublicList cliEventKgListEq_eq impl_half_keygen_of_steps
)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecDirect (ElfFullSpecPlaced ElfFullValidElf)
open Symbolic.BugInjection.Disproofs.Impl.DhRatchetNoSendStep.Files (
  dhFastKgInpA dhKgFilesA dhFastKgInpB dhKgFilesB
  dhFastInp0 dhFiles0 dhFastInp1 dhFiles1 dhFastOut1
  dhFastInp2 dhFiles2 dhFastOut2 dhFastInp3 dhFiles3 dhFastOut3
  dhFastInp4 dhFiles4 dhFastOut4
)

def dhCall0 : CliCallKg where
  party := "alice"
  cmd := .init keygenSetup.bobAddr "bundle"
  bundle := bundleFromPublicList dhKgFilesB (.inl ()) none
  stdin := dhFastInp0.stdin
  coins := (dhFastInp0.files.lookup "coins").getD []

def dhCall1 : CliCallKg where
  party := "alice"
  cmd := .send keygenSetup.bobAddr
  bundle := []
  stdin := dhFastInp1.stdin
  coins := (dhFastInp1.files.lookup "coins").getD []

def dhCall2 : CliCallKg where
  party := "bob"
  cmd := .recv keygenSetup.aliceAddr
  bundle := []
  stdin := dhFastInp2.stdin
  coins := (dhFastInp2.files.lookup "coins").getD []

def dhCall3 : CliCallKg where
  party := "bob"
  cmd := .send keygenSetup.aliceAddr
  bundle := []
  stdin := dhFastInp3.stdin
  coins := (dhFastInp3.files.lookup "coins").getD []

def dhCall4 : CliCallKg where
  party := "alice"
  cmd := .recv keygenSetup.bobAddr
  bundle := []
  stdin := dhFastInp4.stdin
  coins := (dhFastInp4.files.lookup "coins").getD []

def dhSteps : List TraceStepKg :=
  [ .run [] dhCall0 (.inl ()) none dhFastInp0 0 [] dhFiles0
  , .run [] dhCall1 (.inl ()) none dhFastInp1 0 dhFastOut1 dhFiles1
  , .run [] dhCall2 (.inl ()) none dhFastInp2 0 dhFastOut2 dhFiles2
  , .run [] dhCall3 (.inl ()) none dhFastInp3 0 dhFastOut3 dhFiles3
  , .run [] dhCall4 (.inl ()) none dhFastInp4 0 dhFastOut4 dhFiles4 ]

set_option maxRecDepth 200000 in
theorem impl_half_elf_of_runs
    {fs : ElfFullSpecPlaced}
    (hv : ElfFullValidElf mutantCliElfAddrs mutantCliElfImage fs)
    (hRunK0 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs dhFastKgInpA = some (.exited 0 [] (filesOf dhKgFilesA)))
    (hRunK1 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs dhFastKgInpB = some (.exited 0 [] (filesOf dhKgFilesB)))
    (hRun0 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs dhFastInp0 = some (.exited 0 [] (filesOf dhFiles0)))
    (hRun1 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs dhFastInp1 = some (.exited 0 dhFastOut1 (filesOf dhFiles1)))
    (hRun2 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs dhFastInp2 = some (.exited 0 dhFastOut2 (filesOf dhFiles2)))
    (hRun3 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs dhFastInp3 = some (.exited 0 dhFastOut3 (filesOf dhFiles3)))
    (hRun4 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs dhFastInp4 = some (.exited 0 dhFastOut4 (filesOf dhFiles4))) :
    (cliCompShapeKeygen mutantCliElfImage).ImplHalf
      (KeygenFitsPinned keygenSetup (filesOf dhKgFilesA) (filesOf dhKgFilesB) mutantCliElfImage)
      mutantCliElfImage traceKg :=
  impl_half_keygen_of_steps
    (steps := dhSteps)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (cliEventKgListEq_eq (by decide +kernel))
    rfl
    (hRunK0 hv) (hRunK1 hv)
    ⟨hRun0 hv, hRun1 hv, hRun2 hv, hRun3 hv, hRun4 hv, trivial⟩

end Symbolic.BugInjection.Disproofs.Impl.DhRatchetNoSendStep.ImplPlaced
