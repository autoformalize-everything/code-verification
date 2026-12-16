/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import BugInjection.Mutants.Synthetic.Bug14.Witness
public import BugInjection.Proofs.Spec.Common.KeygenImplHalf
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecDirect
public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantImage
public import BugInjection.Proofs.Binary.PrekeyStartV3Accept.Files

/-!
Assembles the directory-opaque `keygen` direct-ELF implementation half (`ImplHalf`) for the
`PrekeyStartV3AcceptCli` witness trace `traceKg` on `(mutantCliElfImage, mutantCliElfAddrs)` from
the five direct-ELF CLI call execution hypotheses (`CallK0`, `CallK1`, `Call0`, `Call1`, `Call2`).
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.PrekeyStartV3Accept.ImplPlaced

set_option linter.dupNamespace false

open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (CliElfAddrs cliRunElf filesOf)
open CryptoVerification.BugInjection (mutantCliElfImage mutantCliElfAddrs)
open DY.Libsignal.Composed.Refinement.Keygen (CliCallKg)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Synthetic.Witnesses.PrekeyStartV3AcceptCli (keygenSetup traceKg)
open Symbolic.BugInjection.Proofs.Common.KeygenImplHalf (
  bundleFromPublicList cliEventKgListEq_eq impl_half_keygen_of_3_calls
)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecDirect (ElfFullSpecPlaced ElfFullValidElf)
open Symbolic.BugInjection.Disproofs.Impl.PrekeyStartV3Accept.Files (
  v3FastKgInpA v3KgFilesA v3FastKgInpB v3KgFilesB
  v3FastInp0 v3Files0 v3FastInp1 v3Files1 v3FastOut1 v3FastInp2 v3Files2 v3FastOut2
)

def v3Call0 : CliCallKg where
  party := "alice"
  cmd := .init keygenSetup.bobAddr "bundle"
  bundle := bundleFromPublicList v3KgFilesB (.inl ()) none
  stdin := v3FastInp0.stdin
  coins := (v3FastInp0.files.lookup "coins").getD []

def v3Call1 : CliCallKg where
  party := "alice"
  cmd := .send keygenSetup.bobAddr
  bundle := []
  stdin := v3FastInp1.stdin
  coins := (v3FastInp1.files.lookup "coins").getD []

def v3Call2 : CliCallKg where
  party := "bob"
  cmd := .recv keygenSetup.aliceAddr
  bundle := []
  stdin := v3FastInp2.stdin
  coins := (v3FastInp2.files.lookup "coins").getD []

set_option maxRecDepth 200000 in
theorem impl_half_elf_of_runs
    {fs : ElfFullSpecPlaced}
    (hv : ElfFullValidElf mutantCliElfAddrs mutantCliElfImage fs)
    (hRunK0 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs v3FastKgInpA = some (.exited 0 [] (filesOf v3KgFilesA)))
    (hRunK1 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs v3FastKgInpB = some (.exited 0 [] (filesOf v3KgFilesB)))
    (hRun0 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs v3FastInp0 = some (.exited 0 [] (filesOf v3Files0)))
    (hRun1 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs v3FastInp1 = some (.exited 0 v3FastOut1 (filesOf v3Files1)))
    (hRun2 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs v3FastInp2 = some (.exited 0 v3FastOut2 (filesOf v3Files2))) :
    (cliCompShapeKeygen mutantCliElfImage).ImplHalf
      (KeygenFitsPinned keygenSetup (filesOf v3KgFilesA) (filesOf v3KgFilesB) mutantCliElfImage)
      mutantCliElfImage traceKg :=
  impl_half_keygen_of_3_calls
    (c0 := v3Call0) (c1 := v3Call1) (c2 := v3Call2)
    (kpkChoice := .inl ()) (opkChoice := none)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (cliEventKgListEq_eq (by decide +kernel))
    (hRunK0 hv) (hRunK1 hv) (hRun0 hv) (hRun1 hv) (hRun2 hv)

end Symbolic.BugInjection.Disproofs.Impl.PrekeyStartV3Accept.ImplPlaced
