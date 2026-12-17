/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import BugInjection.Mutants.Natural.Bug19.Witness
public import BugInjection.Proofs.Spec.Common.KeygenImplHalf
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecDirect
public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantImage
public import BugInjection.Proofs.Binary.N19RootKeyCreateChainOmitsPriorRootSalt.Files

/-!
Assembles the directory-opaque `keygen` direct-ELF implementation half (`ImplHalf`) for the
`N19RootKeyCreateChainOmitsPriorRootSaltCli` witness trace `traceKg` on
`(mutantCliElfImage, mutantCliElfAddrs)` from the four direct-ELF CLI call execution hypotheses
(`CallK0`, `CallK1`, `Call0`, `Call1`).
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.N19RootKeyCreateChainOmitsPriorRootSalt.ImplPlaced

set_option linter.dupNamespace false

open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (CliElfAddrs cliRunElf filesOf)
open CryptoVerification.BugInjection (mutantCliElfImage mutantCliElfAddrs)
open DY.Libsignal.Composed.Refinement.Keygen (CliCallKg)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.NaturalMutants.Witnesses.N19RootKeyCreateChainOmitsPriorRootSaltCli (
  keygenSetup traceKg
)
open Symbolic.BugInjection.Proofs.Common.KeygenImplHalf (
  bundleFromPublicList cliEventKgListEq_eq impl_half_keygen_of_2_calls
)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecDirect (ElfFullSpecPlaced ElfFullValidElf)
open Symbolic.BugInjection.Disproofs.Impl.N19RootKeyCreateChainOmitsPriorRootSalt.Files (
  n19FastKgInpA n19KgFilesA n19FastKgInpB n19KgFilesB
  n19FastInp0 n19Files0 n19FastInp1 n19Files1 n19FastOut1
)

def n19Call0 : CliCallKg where
  party := "alice"
  cmd := .init keygenSetup.bobAddr "bundle"
  bundle := bundleFromPublicList n19KgFilesB (.inl ()) none
  stdin := n19FastInp0.stdin
  coins := (n19FastInp0.files.lookup "coins").getD []

def n19Call1 : CliCallKg where
  party := "alice"
  cmd := .send keygenSetup.bobAddr
  bundle := []
  stdin := n19FastInp1.stdin
  coins := (n19FastInp1.files.lookup "coins").getD []

set_option maxRecDepth 200000 in
theorem impl_half_elf_of_runs
    {fs : ElfFullSpecPlaced}
    (hv : ElfFullValidElf mutantCliElfAddrs mutantCliElfImage fs)
    (hRunK0 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs n19FastKgInpA = some (.exited 0 [] (filesOf n19KgFilesA)))
    (hRunK1 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs n19FastKgInpB = some (.exited 0 [] (filesOf n19KgFilesB)))
    (hRun0 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs n19FastInp0 = some (.exited 0 [] (filesOf n19Files0)))
    (hRun1 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs n19FastInp1 = some (.exited 0 n19FastOut1 (filesOf n19Files1))) :
    (cliCompShapeKeygen mutantCliElfImage).ImplHalf
      (KeygenFitsPinned keygenSetup (filesOf n19KgFilesA) (filesOf n19KgFilesB) mutantCliElfImage)
      mutantCliElfImage traceKg :=
  impl_half_keygen_of_2_calls
    (c0 := n19Call0) (c1 := n19Call1)
    (kpkChoice := .inl ()) (opkChoice := none)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (cliEventKgListEq_eq (by decide +kernel))
    (hRunK0 hv) (hRunK1 hv) (hRun0 hv) (hRun1 hv)

end Symbolic.BugInjection.Disproofs.Impl.N19RootKeyCreateChainOmitsPriorRootSalt.ImplPlaced
