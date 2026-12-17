/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import BugInjection.Mutants.Synthetic.Bug05.Witness
public import BugInjection.Proofs.Spec.Common.KeygenImplHalf
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecDirect
public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantImage
public import BugInjection.Proofs.Binary.VerifyMacSkip.Files

/-!
Assembles the directory-opaque `keygen` direct-ELF implementation half (`ImplHalf`) for the
`VerifyMacSkipCli` carrier trace `vmsEventsKg` on `(mutantCliElfImage, mutantCliElfAddrs)` from
the five direct-ELF CLI call execution hypotheses (`CallK0`, `CallK1`, `Call0`, `Call1`, `Call2`).
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.VerifyMacSkip.ImplPlaced

set_option linter.dupNamespace false

open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (CliElfAddrs cliRunElf filesOf)
open CryptoVerification.BugInjection (mutantCliElfImage mutantCliElfAddrs)
open DY.Libsignal.Composed.Refinement.Keygen (CliCallKg CliEventKg)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Synthetic.Witnesses.VerifyMacSkipCli (keygenSetup)
open Symbolic.BugInjection.Proofs.Common.KeygenImplHalf (
  bundleFromPublicList impl_half_keygen_of_3_calls runEventOfFastKg
)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecDirect (ElfFullSpecPlaced ElfFullValidElf)
open Symbolic.BugInjection.Disproofs.Impl.VerifyMacSkip.Files (
  vmsFastKgInpA vmsKgFilesA vmsFastKgInpB vmsKgFilesB
  vmsFastInp0 vmsFiles0 vmsFastInp1 vmsFiles1 vmsFastOut1 vmsFastInp2 vmsFiles2 vmsFastOut2
)

def vmsCall0 : CliCallKg where
  party := "alice"
  cmd := .init keygenSetup.bobAddr "bundle"
  bundle := bundleFromPublicList vmsKgFilesB (.inl ()) none
  stdin := vmsFastInp0.stdin
  coins := (vmsFastInp0.files.lookup "coins").getD []

def vmsCall1 : CliCallKg where
  party := "alice"
  cmd := .send keygenSetup.bobAddr
  bundle := []
  stdin := vmsFastInp1.stdin
  coins := (vmsFastInp1.files.lookup "coins").getD []

def vmsCall2 : CliCallKg where
  party := "bob"
  cmd := .recv keygenSetup.aliceAddr
  bundle := []
  stdin := vmsFastInp2.stdin
  coins := (vmsFastInp2.files.lookup "coins").getD []

def vmsEventsKg : List CliEventKg :=
  [ .run (runEventOfFastKg vmsCall0 (some (0, [])))
  , .run (runEventOfFastKg vmsCall1 (some (0, vmsFastOut1)))
  , .run (runEventOfFastKg vmsCall2 (some (0, vmsFastOut2))) ]

set_option maxRecDepth 200000 in
theorem impl_half_elf_of_runs
    {fs : ElfFullSpecPlaced}
    (hv : ElfFullValidElf mutantCliElfAddrs mutantCliElfImage fs)
    (hRunK0 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs vmsFastKgInpA = some (.exited 0 [] (filesOf vmsKgFilesA)))
    (hRunK1 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs vmsFastKgInpB = some (.exited 0 [] (filesOf vmsKgFilesB)))
    (hRun0 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs vmsFastInp0 = some (.exited 0 [] (filesOf vmsFiles0)))
    (hRun1 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs vmsFastInp1 = some (.exited 0 vmsFastOut1 (filesOf vmsFiles1)))
    (hRun2 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs vmsFastInp2 = some (.exited 0 vmsFastOut2 (filesOf vmsFiles2))) :
    (cliCompShapeKeygen mutantCliElfImage).ImplHalf
      (KeygenFitsPinned keygenSetup (filesOf vmsKgFilesA) (filesOf vmsKgFilesB) mutantCliElfImage)
      mutantCliElfImage vmsEventsKg :=
  impl_half_keygen_of_3_calls
    (c0 := vmsCall0) (c1 := vmsCall1) (c2 := vmsCall2)
    (kpkChoice := .inl ()) (opkChoice := none)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    rfl
    (hRunK0 hv) (hRunK1 hv) (hRun0 hv) (hRun1 hv) (hRun2 hv)

end Symbolic.BugInjection.Disproofs.Impl.VerifyMacSkip.ImplPlaced
