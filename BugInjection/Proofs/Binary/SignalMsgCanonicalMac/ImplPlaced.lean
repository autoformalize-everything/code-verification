/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import BugInjection.Mutants.Synthetic.Bug13.Witness
public import BugInjection.Proofs.Spec.Common.KeygenImplHalf
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecDirect
public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantImage
public import BugInjection.Proofs.Binary.SignalMsgCanonicalMac.Files

/-!
Assembles the directory-opaque `keygen` direct-ELF implementation half (`ImplHalf`) for the
`SignalMsgCanonicalMacCli` witness trace `traceKg` on `(mutantCliElfImage, mutantCliElfAddrs)`
from the seven direct-ELF CLI call execution hypotheses (`CallK0`, `CallK1`, `Call0`..`Call4`).
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.SignalMsgCanonicalMac.ImplPlaced

set_option linter.dupNamespace false

open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (CliElfAddrs cliRunElf filesOf)
open CryptoVerification.BugInjection (mutantCliElfImage mutantCliElfAddrs)
open DY.Libsignal.Composed.Refinement.Keygen (CliCallKg)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Synthetic.Witnesses.SignalMsgCanonicalMacCli (keygenSetup traceKg)
open Symbolic.BugInjection.Proofs.Common.KeygenImplHalf (
  TraceStepKg bundleFromPublicList cliEventKgListEq_eq impl_half_keygen_of_steps
)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecDirect (ElfFullSpecPlaced ElfFullValidElf)
open Symbolic.BugInjection.Disproofs.Impl.SignalMsgCanonicalMac.Files (
  smFastKgInpA smKgFilesA smFastKgInpB smKgFilesB
  smFastInp0 smFiles0 smFastInp1 smFiles1 smFastOut1
  smFastInp2 smFiles2 smFastOut2 smFastInp3 smFiles3 smFastOut3
  smFastInp4 smFiles4 smFastOut4
)

def smCall0 : CliCallKg where
  party := "alice"
  cmd := .init keygenSetup.bobAddr "bundle"
  bundle := bundleFromPublicList smKgFilesB (.inl ()) none
  stdin := smFastInp0.stdin
  coins := (smFastInp0.files.lookup "coins").getD []

def smCall1 : CliCallKg where
  party := "alice"
  cmd := .send keygenSetup.bobAddr
  bundle := []
  stdin := smFastInp1.stdin
  coins := (smFastInp1.files.lookup "coins").getD []

def smCall2 : CliCallKg where
  party := "bob"
  cmd := .recv keygenSetup.aliceAddr
  bundle := []
  stdin := smFastInp2.stdin
  coins := (smFastInp2.files.lookup "coins").getD []

def smCall3 : CliCallKg where
  party := "bob"
  cmd := .send keygenSetup.aliceAddr
  bundle := []
  stdin := smFastInp3.stdin
  coins := (smFastInp3.files.lookup "coins").getD []

def smCall4 : CliCallKg where
  party := "alice"
  cmd := .recv keygenSetup.bobAddr
  bundle := []
  stdin := smFastInp4.stdin
  coins := (smFastInp4.files.lookup "coins").getD []

def smSteps : List TraceStepKg :=
  [ .run [] smCall0 (.inl ()) none smFastInp0 0 [] smFiles0
  , .run [] smCall1 (.inl ()) none smFastInp1 0 smFastOut1 smFiles1
  , .run [] smCall2 (.inl ()) none smFastInp2 0 smFastOut2 smFiles2
  , .run [] smCall3 (.inl ()) none smFastInp3 0 smFastOut3 smFiles3
  , .run [] smCall4 (.inl ()) none smFastInp4 0 smFastOut4 smFiles4 ]

set_option maxRecDepth 200000 in
theorem impl_half_elf_of_runs
    {fs : ElfFullSpecPlaced}
    (hv : ElfFullValidElf mutantCliElfAddrs mutantCliElfImage fs)
    (hRunK0 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs smFastKgInpA = some (.exited 0 [] (filesOf smKgFilesA)))
    (hRunK1 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs smFastKgInpB = some (.exited 0 [] (filesOf smKgFilesB)))
    (hRun0 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs smFastInp0 = some (.exited 0 [] (filesOf smFiles0)))
    (hRun1 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs smFastInp1 = some (.exited 0 smFastOut1 (filesOf smFiles1)))
    (hRun2 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs smFastInp2 = some (.exited 0 smFastOut2 (filesOf smFiles2)))
    (hRun3 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs smFastInp3 = some (.exited 0 smFastOut3 (filesOf smFiles3)))
    (hRun4 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs smFastInp4 = some (.exited 0 smFastOut4 (filesOf smFiles4))) :
    (cliCompShapeKeygen mutantCliElfImage).ImplHalf
      (KeygenFitsPinned keygenSetup (filesOf smKgFilesA) (filesOf smKgFilesB) mutantCliElfImage)
      mutantCliElfImage traceKg :=
  impl_half_keygen_of_steps
    (steps := smSteps)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (cliEventKgListEq_eq (by decide +kernel))
    rfl
    (hRunK0 hv) (hRunK1 hv)
    ⟨hRun0 hv, hRun1 hv, hRun2 hv, hRun3 hv, hRun4 hv, trivial⟩

end Symbolic.BugInjection.Disproofs.Impl.SignalMsgCanonicalMac.ImplPlaced
