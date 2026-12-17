/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import BugInjection.Mutants.Synthetic.Bug09.Witness
public import BugInjection.Proofs.Spec.Common.KeygenImplHalf
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecDirect
public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantImage
public import BugInjection.Proofs.Binary.ZeroBaseKeyPqxdh.Files

/-!
Assembles the directory-opaque `keygen` direct-ELF implementation half (`ImplHalf`) for the
`ZeroBaseKeyPqxdhCli` witness `traceKg` on `(mutantCliElfImage, mutantCliElfAddrs)` from the
five direct-ELF CLI call execution hypotheses (`CallK0`, `CallK1`, `Call0`, `Call1`, `Call2`).
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.ZeroBaseKeyPqxdh.ImplPlaced

set_option linter.dupNamespace false

open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (CliElfAddrs cliRunElf filesOf)
open CryptoVerification.BugInjection (mutantCliElfImage mutantCliElfAddrs)
open DY.Libsignal.Composed.Refinement.Keygen (CliCallKg)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Synthetic.Witnesses.ZeroBaseKeyPqxdhCli (keygenSetup traceKg)
open Symbolic.BugInjection.Proofs.Common.KeygenImplHalf (
  bundleFromPublicList cliEventKgListEq_eq impl_half_keygen_of_3_calls
)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecDirect (ElfFullSpecPlaced ElfFullValidElf)
open Symbolic.BugInjection.Disproofs.Impl.ZeroBaseKeyPqxdh.Files (
  zbkFastKgInpA zbkKgFilesA zbkFastKgInpB zbkKgFilesB
  zbkFastInp0 zbkFiles0 zbkFastInp1 zbkFiles1 zbkFastOut1 zbkFastInp2 zbkFiles2 zbkFastOut2
)

def zbkCall0 : CliCallKg where
  party := "alice"
  cmd := .init keygenSetup.bobAddr "bundle"
  bundle := bundleFromPublicList zbkKgFilesB (.inl ()) none
  stdin := zbkFastInp0.stdin
  coins := (zbkFastInp0.files.lookup "coins").getD []

def zbkCall1 : CliCallKg where
  party := "alice"
  cmd := .send keygenSetup.bobAddr
  bundle := []
  stdin := zbkFastInp1.stdin
  coins := (zbkFastInp1.files.lookup "coins").getD []

def zbkCall2 : CliCallKg where
  party := "bob"
  cmd := .recv keygenSetup.aliceAddr
  bundle := []
  stdin := zbkFastInp2.stdin
  coins := (zbkFastInp2.files.lookup "coins").getD []

set_option maxRecDepth 200000 in
theorem impl_half_elf_of_runs
    {fs : ElfFullSpecPlaced}
    (hv : ElfFullValidElf mutantCliElfAddrs mutantCliElfImage fs)
    (hRunK0 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs zbkFastKgInpA = some (.exited 0 [] (filesOf zbkKgFilesA)))
    (hRunK1 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs zbkFastKgInpB = some (.exited 0 [] (filesOf zbkKgFilesB)))
    (hRun0 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs zbkFastInp0 = some (.exited 0 [] (filesOf zbkFiles0)))
    (hRun1 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs zbkFastInp1 = some (.exited 0 zbkFastOut1 (filesOf zbkFiles1)))
    (hRun2 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs zbkFastInp2 = some (.exited 0 zbkFastOut2 (filesOf zbkFiles2))) :
    (cliCompShapeKeygen mutantCliElfImage).ImplHalf
      (KeygenFitsPinned keygenSetup (filesOf zbkKgFilesA) (filesOf zbkKgFilesB) mutantCliElfImage)
      mutantCliElfImage traceKg :=
  impl_half_keygen_of_3_calls
    (c0 := zbkCall0) (c1 := zbkCall1) (c2 := zbkCall2)
    (kpkChoice := .inl ()) (opkChoice := none)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (cliEventKgListEq_eq (by decide +kernel))
    (hRunK0 hv) (hRunK1 hv) (hRun0 hv) (hRun1 hv) (hRun2 hv)

end Symbolic.BugInjection.Disproofs.Impl.ZeroBaseKeyPqxdh.ImplPlaced
