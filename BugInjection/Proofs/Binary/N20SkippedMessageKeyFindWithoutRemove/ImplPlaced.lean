/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import BugInjection.Mutants.Natural.Bug20.Witness
public import BugInjection.Proofs.Spec.Common.KeygenImplHalf
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecDirect
public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantImage
public import BugInjection.Proofs.Binary.N20SkippedMessageKeyFindWithoutRemove.Files

/-!
Assembles the directory-opaque `keygen` direct-ELF implementation half (`ImplHalf`) for the
`N20SkippedMessageKeyFindWithoutRemoveCli` witness trace `traceKg` on
`(mutantCliElfImage, mutantCliElfAddrs)` from the eight direct-ELF CLI call execution hypotheses
(`CallK0`, `CallK1`, `Call0`..`Call5`) and two Bob session-record `.leak` events before `Call5`
(`exit = 1`).
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.N20SkippedMessageKeyFindWithoutRemove.ImplPlaced

set_option linter.dupNamespace false

open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (CliElfAddrs cliRunElf filesOf)
open CryptoVerification.BugInjection (mutantCliElfImage mutantCliElfAddrs)
open DY.Libsignal.Composed.Refinement.Keygen (CliCallKg CliEventKg)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.NaturalMutants.Witnesses.N20SkippedMessageKeyFindWithoutRemoveCli (
  keygenSetup traceKg
)
open Symbolic.BugInjection.Proofs.Common.KeygenImplHalf (
  TraceStepKg bundleFromPublicList cliEventKgListEq_eq impl_half_keygen_of_steps
)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecDirect (ElfFullSpecPlaced ElfFullValidElf)
open Symbolic.BugInjection.Disproofs.Impl.N20SkippedMessageKeyFindWithoutRemove.Files (
  n20FastKgInpA n20KgFilesA n20FastKgInpB n20KgFilesB
  n20FastInp0 n20Files0 n20FastInp1 n20Files1 n20FastOut1
  n20FastInp2 n20Files2 n20FastOut2 n20FastInp3 n20Files3 n20FastOut3
  n20FastInp4 n20Files4 n20FastOut4 n20FastInp5 n20Files5
)

def n20Call0 : CliCallKg where
  party := "alice"
  cmd := .init keygenSetup.bobAddr "bundle"
  bundle := bundleFromPublicList n20KgFilesB (.inl ()) none
  stdin := n20FastInp0.stdin
  coins := (n20FastInp0.files.lookup "coins").getD []

def n20Call1 : CliCallKg where
  party := "alice"
  cmd := .send keygenSetup.bobAddr
  bundle := []
  stdin := n20FastInp1.stdin
  coins := (n20FastInp1.files.lookup "coins").getD []

def n20Call2 : CliCallKg where
  party := "alice"
  cmd := .send keygenSetup.bobAddr
  bundle := []
  stdin := n20FastInp2.stdin
  coins := (n20FastInp2.files.lookup "coins").getD []

def n20Call3 : CliCallKg where
  party := "bob"
  cmd := .recv keygenSetup.aliceAddr
  bundle := []
  stdin := n20FastInp3.stdin
  coins := (n20FastInp3.files.lookup "coins").getD []

def n20Call4 : CliCallKg where
  party := "bob"
  cmd := .recv keygenSetup.aliceAddr
  bundle := []
  stdin := n20FastInp4.stdin
  coins := (n20FastInp4.files.lookup "coins").getD []

def n20Call5 : CliCallKg where
  party := "bob"
  cmd := .recv keygenSetup.aliceAddr
  bundle := []
  stdin := n20FastInp5.stdin
  coins := (n20FastInp5.files.lookup "coins").getD []

def n20Leaks5 : List CliEventKg :=
  (traceKg.drop 5).take 2

def n20Steps : List TraceStepKg :=
  [ .run [] n20Call0 (.inl ()) none n20FastInp0 0 [] n20Files0
  , .run [] n20Call1 (.inl ()) none n20FastInp1 0 n20FastOut1 n20Files1
  , .run [] n20Call2 (.inl ()) none n20FastInp2 0 n20FastOut2 n20Files2
  , .run [] n20Call3 (.inl ()) none n20FastInp3 0 n20FastOut3 n20Files3
  , .run [] n20Call4 (.inl ()) none n20FastInp4 0 n20FastOut4 n20Files4
  , .run n20Leaks5 n20Call5 (.inl ()) none n20FastInp5 1 [] n20Files5 ]

set_option maxRecDepth 200000 in
theorem impl_half_elf_of_runs
    {fs : ElfFullSpecPlaced}
    (hv : ElfFullValidElf mutantCliElfAddrs mutantCliElfImage fs)
    (hRunK0 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs n20FastKgInpA = some (.exited 0 [] (filesOf n20KgFilesA)))
    (hRunK1 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs n20FastKgInpB = some (.exited 0 [] (filesOf n20KgFilesB)))
    (hRun0 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs n20FastInp0 = some (.exited 0 [] (filesOf n20Files0)))
    (hRun1 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs n20FastInp1 = some (.exited 0 n20FastOut1 (filesOf n20Files1)))
    (hRun2 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs n20FastInp2 = some (.exited 0 n20FastOut2 (filesOf n20Files2)))
    (hRun3 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs n20FastInp3 = some (.exited 0 n20FastOut3 (filesOf n20Files3)))
    (hRun4 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs n20FastInp4 = some (.exited 0 n20FastOut4 (filesOf n20Files4)))
    (hRun5 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs n20FastInp5 = some (.exited 1 [] (filesOf n20Files5))) :
    (cliCompShapeKeygen mutantCliElfImage).ImplHalf
      (KeygenFitsPinned keygenSetup (filesOf n20KgFilesA) (filesOf n20KgFilesB) mutantCliElfImage)
      mutantCliElfImage traceKg :=
  impl_half_keygen_of_steps
    (steps := n20Steps)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (cliEventKgListEq_eq (by decide +kernel))
    rfl
    (hRunK0 hv) (hRunK1 hv)
    ⟨hRun0 hv, hRun1 hv, hRun2 hv, hRun3 hv, hRun4 hv, hRun5 hv, trivial⟩

end Symbolic.BugInjection.Disproofs.Impl.N20SkippedMessageKeyFindWithoutRemove.ImplPlaced
