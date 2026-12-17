/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import BugInjection.Historical.SmallSubgroup.Witness
public import BugInjection.Proofs.Spec.Common.KeygenImplHalf
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecDirect
public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantImage
public import BugInjection.Proofs.Binary.SmallSubgroup.Files

/-!
Assembles the directory-opaque `keygen` direct-ELF implementation half (`ImplHalf`) for the
`Cheval26SmallSubgroupHighBitCli` witness `traceKg` on `(mutantCliElfImage, mutantCliElfAddrs)`
from the five direct-ELF CLI call execution hypotheses (`CallK0`, `CallK1`, `Call0`, `Call1`,
`Call2`).
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.SmallSubgroup.ImplPlaced

set_option linter.dupNamespace false

open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (CliElfAddrs cliRunElf filesOf)
open CryptoVerification.BugInjection (mutantCliElfImage mutantCliElfAddrs)
open DY.Libsignal.Composed.Refinement.Keygen (CliCallKg)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Witnesses.Cheval26SmallSubgroupHighBitCli (keygenSetup traceKg)
open Symbolic.BugInjection.Proofs.Common.KeygenImplHalf (
  bundleFromPublicList cliEventKgListEq_eq impl_half_keygen_of_3_calls
)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecDirect (ElfFullSpecPlaced ElfFullValidElf)
open Symbolic.BugInjection.Disproofs.Impl.SmallSubgroup.Files (
  ssFastKgInpA ssKgFilesA ssFastKgInpB ssKgFilesB
  ssFastInp0 ssFiles0 ssFastInp1 ssFiles1 ssFastOut1 ssFastInp2 ssFiles2 ssFastOut2
)

def ssCall0 : CliCallKg where
  party := "alice"
  cmd := .init keygenSetup.bobAddr "bundle"
  bundle := bundleFromPublicList ssKgFilesB (.inl ()) none
  stdin := ssFastInp0.stdin
  coins := (ssFastInp0.files.lookup "coins").getD []

def ssCall1 : CliCallKg where
  party := "alice"
  cmd := .send keygenSetup.bobAddr
  bundle := []
  stdin := ssFastInp1.stdin
  coins := (ssFastInp1.files.lookup "coins").getD []

def ssCall2 : CliCallKg where
  party := "bob"
  cmd := .recv keygenSetup.aliceAddr
  bundle := []
  stdin := ssFastInp2.stdin
  coins := (ssFastInp2.files.lookup "coins").getD []

set_option maxRecDepth 200000 in
theorem impl_half_elf_of_runs
    {fs : ElfFullSpecPlaced}
    (hv : ElfFullValidElf mutantCliElfAddrs mutantCliElfImage fs)
    (hRunK0 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs ssFastKgInpA = some (.exited 0 [] (filesOf ssKgFilesA)))
    (hRunK1 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs ssFastKgInpB = some (.exited 0 [] (filesOf ssKgFilesB)))
    (hRun0 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs ssFastInp0 = some (.exited 0 [] (filesOf ssFiles0)))
    (hRun1 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs ssFastInp1 = some (.exited 0 ssFastOut1 (filesOf ssFiles1)))
    (hRun2 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs ssFastInp2 = some (.exited 0 ssFastOut2 (filesOf ssFiles2))) :
    (cliCompShapeKeygen mutantCliElfImage).ImplHalf
      (KeygenFitsPinned keygenSetup (filesOf ssKgFilesA) (filesOf ssKgFilesB) mutantCliElfImage)
      mutantCliElfImage traceKg :=
  impl_half_keygen_of_3_calls
    (c0 := ssCall0) (c1 := ssCall1) (c2 := ssCall2)
    (kpkChoice := .inl ()) (opkChoice := none)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (cliEventKgListEq_eq (by decide +kernel))
    (hRunK0 hv) (hRunK1 hv) (hRun0 hv) (hRun1 hv) (hRun2 hv)

end Symbolic.BugInjection.Disproofs.Impl.SmallSubgroup.ImplPlaced
