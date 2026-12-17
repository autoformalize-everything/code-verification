/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import BugInjection.Mutants.Synthetic.Bug15.Witness
public import BugInjection.Proofs.Spec.Common.KeygenImplHalf
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecDirect
public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantImage
public import BugInjection.Proofs.Binary.SkippedKeyReplay.Files

/-!
Assembles the directory-opaque `keygen` direct-ELF implementation half (`ImplHalf`) for the
`SkippedKeyReplayCli` witness trace `traceKg` on `(mutantCliElfImage, mutantCliElfAddrs)`
from the eight direct-ELF CLI call execution hypotheses (`CallK0`, `CallK1`, `Call0`..`Call5`).
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.SkippedKeyReplay.ImplPlaced

set_option linter.dupNamespace false

open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (CliElfAddrs cliRunElf filesOf)
open CryptoVerification.BugInjection (mutantCliElfImage mutantCliElfAddrs)
open DY.Libsignal.Composed.Refinement.Keygen (CliCallKg)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Synthetic.Witnesses.SkippedKeyReplayCli (keygenSetup traceKg)
open Symbolic.BugInjection.Proofs.Common.KeygenImplHalf (
  TraceStepKg bundleFromPublicList cliEventKgListEq_eq impl_half_keygen_of_steps
)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecDirect (ElfFullSpecPlaced ElfFullValidElf)
open Symbolic.BugInjection.Disproofs.Impl.SkippedKeyReplay.Files (
  skrFastKgInpA skrKgFilesA skrFastKgInpB skrKgFilesB
  skrFastInp0 skrFiles0 skrFastInp1 skrFiles1 skrFastOut1
  skrFastInp2 skrFiles2 skrFastOut2 skrFastInp3 skrFiles3 skrFastOut3
  skrFastInp4 skrFiles4 skrFastOut4 skrFastInp5 skrFiles5 skrFastOut5
)

def skrCall0 : CliCallKg where
  party := "alice"
  cmd := .init keygenSetup.bobAddr "bundle"
  bundle := bundleFromPublicList skrKgFilesB (.inl ()) none
  stdin := skrFastInp0.stdin
  coins := (skrFastInp0.files.lookup "coins").getD []

def skrCall1 : CliCallKg where
  party := "alice"
  cmd := .send keygenSetup.bobAddr
  bundle := []
  stdin := skrFastInp1.stdin
  coins := (skrFastInp1.files.lookup "coins").getD []

def skrCall2 : CliCallKg where
  party := "alice"
  cmd := .send keygenSetup.bobAddr
  bundle := []
  stdin := skrFastInp2.stdin
  coins := (skrFastInp2.files.lookup "coins").getD []

def skrCall3 : CliCallKg where
  party := "bob"
  cmd := .recv keygenSetup.aliceAddr
  bundle := []
  stdin := skrFastInp3.stdin
  coins := (skrFastInp3.files.lookup "coins").getD []

def skrCall4 : CliCallKg where
  party := "bob"
  cmd := .recv keygenSetup.aliceAddr
  bundle := []
  stdin := skrFastInp4.stdin
  coins := (skrFastInp4.files.lookup "coins").getD []

def skrCall5 : CliCallKg where
  party := "bob"
  cmd := .recv keygenSetup.aliceAddr
  bundle := []
  stdin := skrFastInp5.stdin
  coins := (skrFastInp5.files.lookup "coins").getD []

def skrSteps : List TraceStepKg :=
  [ .run [] skrCall0 (.inl ()) none skrFastInp0 0 [] skrFiles0
  , .run [] skrCall1 (.inl ()) none skrFastInp1 0 skrFastOut1 skrFiles1
  , .run [] skrCall2 (.inl ()) none skrFastInp2 0 skrFastOut2 skrFiles2
  , .run [] skrCall3 (.inl ()) none skrFastInp3 0 skrFastOut3 skrFiles3
  , .run [] skrCall4 (.inl ()) none skrFastInp4 0 skrFastOut4 skrFiles4
  , .run [] skrCall5 (.inl ()) none skrFastInp5 0 skrFastOut5 skrFiles5 ]

set_option maxRecDepth 200000 in
theorem impl_half_elf_of_runs
    {fs : ElfFullSpecPlaced}
    (hv : ElfFullValidElf mutantCliElfAddrs mutantCliElfImage fs)
    (hRunK0 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs skrFastKgInpA = some (.exited 0 [] (filesOf skrKgFilesA)))
    (hRunK1 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs skrFastKgInpB = some (.exited 0 [] (filesOf skrKgFilesB)))
    (hRun0 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs skrFastInp0 = some (.exited 0 [] (filesOf skrFiles0)))
    (hRun1 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs skrFastInp1 = some (.exited 0 skrFastOut1 (filesOf skrFiles1)))
    (hRun2 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs skrFastInp2 = some (.exited 0 skrFastOut2 (filesOf skrFiles2)))
    (hRun3 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs skrFastInp3 = some (.exited 0 skrFastOut3 (filesOf skrFiles3)))
    (hRun4 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs skrFastInp4 = some (.exited 0 skrFastOut4 (filesOf skrFiles4)))
    (hRun5 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs skrFastInp5 = some (.exited 0 skrFastOut5 (filesOf skrFiles5))) :
    (cliCompShapeKeygen mutantCliElfImage).ImplHalf
      (KeygenFitsPinned keygenSetup (filesOf skrKgFilesA) (filesOf skrKgFilesB) mutantCliElfImage)
      mutantCliElfImage traceKg :=
  impl_half_keygen_of_steps
    (steps := skrSteps)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (cliEventKgListEq_eq (by decide +kernel))
    rfl
    (hRunK0 hv) (hRunK1 hv)
    ⟨hRun0 hv, hRun1 hv, hRun2 hv, hRun3 hv, hRun4 hv, hRun5 hv, trivial⟩

end Symbolic.BugInjection.Disproofs.Impl.SkippedKeyReplay.ImplPlaced
