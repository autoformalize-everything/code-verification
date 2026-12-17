/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import BugInjection.Mutants.Synthetic.Bug06.Witness
public import BugInjection.Proofs.Spec.Common.KeygenImplHalf
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecDirect
public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantImage
public import BugInjection.Proofs.Binary.PromotedPrekeyHeaders.Files

/-!
Assembles the directory-opaque `keygen` direct-ELF implementation half (`ImplHalf`) for the
`PromotedPrekeyHeadersCli` witness trace `traceKg` on `(mutantCliElfImage, mutantCliElfAddrs)`
from the seven direct-ELF CLI call execution hypotheses (`CallK0`, `CallK1`, `Call0`..`Call4`).
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.PromotedPrekeyHeaders.ImplPlaced

set_option linter.dupNamespace false

open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (CliElfAddrs cliRunElf filesOf)
open CryptoVerification.BugInjection (mutantCliElfImage mutantCliElfAddrs)
open DY.Libsignal.Composed.Refinement.Keygen (CliCallKg)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Synthetic.Witnesses.PromotedPrekeyHeadersCli (keygenSetup traceKg)
open Symbolic.BugInjection.Proofs.Common.KeygenImplHalf (
  TraceStepKg bundleFromPublicList cliEventKgListEq_eq impl_half_keygen_of_steps
)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecDirect (ElfFullSpecPlaced ElfFullValidElf)
open Symbolic.BugInjection.Disproofs.Impl.PromotedPrekeyHeaders.Files (
  pphFastKgInpA pphKgFilesA pphFastKgInpB pphKgFilesB
  pphFastInp0 pphFiles0 pphFastInp1 pphFiles1 pphFastOut1
  pphFastInp2 pphFiles2 pphFastOut2 pphFastInp3 pphFiles3 pphFastOut3
  pphFastInp4 pphFiles4 pphFastOut4
)

def pphCall0 : CliCallKg where
  party := "alice"
  cmd := .init keygenSetup.bobAddr "bundle"
  bundle := bundleFromPublicList pphKgFilesB (.inl ()) none
  stdin := pphFastInp0.stdin
  coins := (pphFastInp0.files.lookup "coins").getD []

def pphCall1 : CliCallKg where
  party := "alice"
  cmd := .send keygenSetup.bobAddr
  bundle := []
  stdin := pphFastInp1.stdin
  coins := (pphFastInp1.files.lookup "coins").getD []

def pphCall2 : CliCallKg where
  party := "alice"
  cmd := .send keygenSetup.bobAddr
  bundle := []
  stdin := pphFastInp2.stdin
  coins := (pphFastInp2.files.lookup "coins").getD []

def pphCall3 : CliCallKg where
  party := "bob"
  cmd := .recv keygenSetup.aliceAddr
  bundle := []
  stdin := pphFastInp3.stdin
  coins := (pphFastInp3.files.lookup "coins").getD []

def pphCall4 : CliCallKg where
  party := "bob"
  cmd := .recv keygenSetup.aliceAddr
  bundle := []
  stdin := pphFastInp4.stdin
  coins := (pphFastInp4.files.lookup "coins").getD []

def pphSteps : List TraceStepKg :=
  [ .run [] pphCall0 (.inl ()) none pphFastInp0 0 [] pphFiles0
  , .run [] pphCall1 (.inl ()) none pphFastInp1 0 pphFastOut1 pphFiles1
  , .run [] pphCall2 (.inl ()) none pphFastInp2 0 pphFastOut2 pphFiles2
  , .run [] pphCall3 (.inl ()) none pphFastInp3 0 pphFastOut3 pphFiles3
  , .run [] pphCall4 (.inl ()) none pphFastInp4 0 pphFastOut4 pphFiles4 ]

set_option maxRecDepth 200000 in
theorem impl_half_elf_of_runs
    {fs : ElfFullSpecPlaced}
    (hv : ElfFullValidElf mutantCliElfAddrs mutantCliElfImage fs)
    (hRunK0 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs pphFastKgInpA = some (.exited 0 [] (filesOf pphKgFilesA)))
    (hRunK1 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs pphFastKgInpB = some (.exited 0 [] (filesOf pphKgFilesB)))
    (hRun0 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs pphFastInp0 = some (.exited 0 [] (filesOf pphFiles0)))
    (hRun1 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs pphFastInp1 = some (.exited 0 pphFastOut1 (filesOf pphFiles1)))
    (hRun2 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs pphFastInp2 = some (.exited 0 pphFastOut2 (filesOf pphFiles2)))
    (hRun3 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs pphFastInp3 = some (.exited 0 pphFastOut3 (filesOf pphFiles3)))
    (hRun4 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs pphFastInp4 = some (.exited 0 pphFastOut4 (filesOf pphFiles4))) :
    (cliCompShapeKeygen mutantCliElfImage).ImplHalf
      (KeygenFitsPinned keygenSetup (filesOf pphKgFilesA) (filesOf pphKgFilesB) mutantCliElfImage)
      mutantCliElfImage traceKg :=
  impl_half_keygen_of_steps
    (steps := pphSteps)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (cliEventKgListEq_eq (by decide +kernel))
    rfl
    (hRunK0 hv) (hRunK1 hv)
    ⟨hRun0 hv, hRun1 hv, hRun2 hv, hRun3 hv, hRun4 hv, trivial⟩

end Symbolic.BugInjection.Disproofs.Impl.PromotedPrekeyHeaders.ImplPlaced
