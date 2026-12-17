/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import BugInjection.Mutants.Synthetic.Bug03.Witness
public import BugInjection.Proofs.Spec.Common.KeygenImplHalf
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecDirect
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.DefsI0
public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantImage
public import BugInjection.Proofs.Binary.RecvChainPrivRetained.Files

/-!
Assembles the directory-opaque `keygen` direct-ELF implementation half (`ImplHalf`) for the
`RecvChainPrivRetainedCli` carrier trace `rcprEventsKg` on `(mutantCliElfImage, mutantCliElfAddrs)`
from the eight direct-ELF CLI call execution hypotheses (`CallK0`, `CallK1`, `Call0`..`Call5`) and
two Alice session-record `.leak` events before `Call5` (`exit = 1`).
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.RecvChainPrivRetained.ImplPlaced

set_option linter.dupNamespace false

open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (CliElfAddrs cliRunElf filesOf)
open CryptoVerification.BugInjection (mutantCliElfImage mutantCliElfAddrs)
open DY.Libsignal.Composed.Refinement.Keygen (CliCallKg CliEventKg)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Synthetic.Witnesses.RecvChainPrivRetainedCli (keygenSetup)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.DefsI0 (
  rcprLeakKey1 rcprSpqrState1
)
open Symbolic.BugInjection.Proofs.Common.KeygenImplHalf (
  TraceStepKg bundleFromPublicList impl_half_keygen_of_steps runEventOfFastKg
)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecDirect (ElfFullSpecPlaced ElfFullValidElf)
open Symbolic.BugInjection.Disproofs.Impl.RecvChainPrivRetained.Files (
  rcprFastKgInpA rcprKgFilesA rcprFastKgInpB rcprKgFilesB
  rcprFastInp0 rcprFiles0 rcprFastInp1 rcprFiles1 rcprFastOut1
  rcprFastInp2 rcprFiles2 rcprFastOut2 rcprFastInp3 rcprFiles3 rcprFastOut3
  rcprFastInp4 rcprFiles4 rcprFastOut4 rcprFastInp5 rcprFiles5
)

def rcprCall0 : CliCallKg where
  party := "alice"
  cmd := .init keygenSetup.bobAddr "bundle"
  bundle := bundleFromPublicList rcprKgFilesB (.inl ()) none
  stdin := rcprFastInp0.stdin
  coins := (rcprFastInp0.files.lookup "coins").getD []

def rcprCall1 : CliCallKg where
  party := "alice"
  cmd := .send keygenSetup.bobAddr
  bundle := []
  stdin := rcprFastInp1.stdin
  coins := (rcprFastInp1.files.lookup "coins").getD []

def rcprCall2 : CliCallKg where
  party := "bob"
  cmd := .recv keygenSetup.aliceAddr
  bundle := []
  stdin := rcprFastInp2.stdin
  coins := (rcprFastInp2.files.lookup "coins").getD []

def rcprCall3 : CliCallKg where
  party := "bob"
  cmd := .send keygenSetup.aliceAddr
  bundle := []
  stdin := rcprFastInp3.stdin
  coins := (rcprFastInp3.files.lookup "coins").getD []

def rcprCall4 : CliCallKg where
  party := "alice"
  cmd := .recv keygenSetup.bobAddr
  bundle := []
  stdin := rcprFastInp4.stdin
  coins := (rcprFastInp4.files.lookup "coins").getD []

def rcprCall5 : CliCallKg where
  party := "bob"
  cmd := .recv keygenSetup.aliceAddr
  bundle := []
  stdin := rcprFastInp5.stdin
  coins := (rcprFastInp5.files.lookup "coins").getD []

def rcprLeaks5 : List CliEventKg :=
  [ .env (.leak "alice" rcprLeakKey1)
  , .env (.leak "alice" rcprSpqrState1) ]

def rcprSteps : List TraceStepKg :=
  [ .run [] rcprCall0 (.inl ()) none rcprFastInp0 0 [] rcprFiles0
  , .run [] rcprCall1 (.inl ()) none rcprFastInp1 0 rcprFastOut1 rcprFiles1
  , .run [] rcprCall2 (.inl ()) none rcprFastInp2 0 rcprFastOut2 rcprFiles2
  , .run [] rcprCall3 (.inl ()) none rcprFastInp3 0 rcprFastOut3 rcprFiles3
  , .run [] rcprCall4 (.inl ()) none rcprFastInp4 0 rcprFastOut4 rcprFiles4
  , .run rcprLeaks5 rcprCall5 (.inl ()) none rcprFastInp5 1 [] rcprFiles5 ]

def rcprEventsKg : List CliEventKg :=
  [ .run (runEventOfFastKg rcprCall0 (some (0, [])))
  , .run (runEventOfFastKg rcprCall1 (some (0, rcprFastOut1)))
  , .run (runEventOfFastKg rcprCall2 (some (0, rcprFastOut2)))
  , .run (runEventOfFastKg rcprCall3 (some (0, rcprFastOut3)))
  , .run (runEventOfFastKg rcprCall4 (some (0, rcprFastOut4)))
  , .env (.leak "alice" rcprLeakKey1)
  , .env (.leak "alice" rcprSpqrState1)
  , .run (runEventOfFastKg rcprCall5 (some (1, []))) ]

set_option maxRecDepth 200000 in
theorem impl_half_elf_of_runs
    {fs : ElfFullSpecPlaced}
    (hv : ElfFullValidElf mutantCliElfAddrs mutantCliElfImage fs)
    (hRunK0 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs rcprFastKgInpA = some (.exited 0 [] (filesOf rcprKgFilesA)))
    (hRunK1 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs rcprFastKgInpB = some (.exited 0 [] (filesOf rcprKgFilesB)))
    (hRun0 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs rcprFastInp0 = some (.exited 0 [] (filesOf rcprFiles0)))
    (hRun1 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs rcprFastInp1 = some (.exited 0 rcprFastOut1 (filesOf rcprFiles1)))
    (hRun2 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs rcprFastInp2 = some (.exited 0 rcprFastOut2 (filesOf rcprFiles2)))
    (hRun3 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs rcprFastInp3 = some (.exited 0 rcprFastOut3 (filesOf rcprFiles3)))
    (hRun4 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs rcprFastInp4 = some (.exited 0 rcprFastOut4 (filesOf rcprFiles4)))
    (hRun5 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs rcprFastInp5 = some (.exited 1 [] (filesOf rcprFiles5))) :
    (cliCompShapeKeygen mutantCliElfImage).ImplHalf
      (KeygenFitsPinned keygenSetup (filesOf rcprKgFilesA) (filesOf rcprKgFilesB) mutantCliElfImage)
      mutantCliElfImage rcprEventsKg :=
  impl_half_keygen_of_steps
    (steps := rcprSteps)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    rfl
    rfl
    (hRunK0 hv) (hRunK1 hv)
    ⟨hRun0 hv, hRun1 hv, hRun2 hv, hRun3 hv, hRun4 hv, hRun5 hv, trivial⟩

end Symbolic.BugInjection.Disproofs.Impl.RecvChainPrivRetained.ImplPlaced
