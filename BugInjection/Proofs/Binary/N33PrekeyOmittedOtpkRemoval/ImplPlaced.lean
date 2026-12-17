/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import BugInjection.Mutants.Natural.Bug33.Witness
public import BugInjection.Proofs.Spec.Common.KeygenImplHalf
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecDirect
public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantImage
public import BugInjection.Proofs.Binary.N33PrekeyOmittedOtpkRemoval.Files

/-!
Assembles the directory-opaque `keygen` direct-ELF implementation half (`ImplHalf`) for the
`N33PrekeyOmittedOtpkRemovalCli` witness trace `traceKg` on `(mutantCliElfImage, mutantCliElfAddrs)`
from the eight direct-ELF CLI call execution hypotheses (`CallK0`, `CallK1`, `Call0`..`Call5`) with
`.clear "alice"`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.N33PrekeyOmittedOtpkRemoval.ImplPlaced

set_option linter.dupNamespace false

open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (CliElfAddrs cliRunElf filesOf)
open CryptoVerification.BugInjection (mutantCliElfImage mutantCliElfAddrs)
open DY.Libsignal.Composed.Refinement.Keygen (CliCallKg)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.NaturalMutants.Witnesses.N33PrekeyOmittedOtpkRemovalCli (
  keygenSetup traceKg
)
open Symbolic.BugInjection.Proofs.Common.KeygenImplHalf (
  TraceStepKg bundleFromPublicList cliEventKgListEq_eq impl_half_keygen_of_steps
)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecDirect (ElfFullSpecPlaced ElfFullValidElf)
open Symbolic.BugInjection.Disproofs.Impl.N33PrekeyOmittedOtpkRemoval.Files (
  n33FastKgInpA n33KgFilesA n33FastKgInpB n33KgFilesB
  n33FastInp0 n33Files0 n33FastInp1 n33Files1 n33FastOut1
  n33FastInp2 n33Files2 n33FastOut2 n33FastInp3 n33Files3
  n33FastInp4 n33Files4 n33FastOut4 n33FastInp5 n33Files5 n33FastOut5
)

def n33Call0 : CliCallKg where
  party := "alice"
  cmd := .init keygenSetup.bobAddr "bundle"
  bundle := bundleFromPublicList n33KgFilesB (.inl ()) (some 1)
  stdin := n33FastInp0.stdin
  coins := (n33FastInp0.files.lookup "coins").getD []

def n33Call1 : CliCallKg where
  party := "alice"
  cmd := .send keygenSetup.bobAddr
  bundle := []
  stdin := n33FastInp1.stdin
  coins := (n33FastInp1.files.lookup "coins").getD []

def n33Call2 : CliCallKg where
  party := "bob"
  cmd := .recv keygenSetup.aliceAddr
  bundle := []
  stdin := n33FastInp2.stdin
  coins := (n33FastInp2.files.lookup "coins").getD []

def n33Call3 : CliCallKg where
  party := "alice"
  cmd := .init keygenSetup.bobAddr "bundle"
  bundle := bundleFromPublicList n33KgFilesB (.inl ()) (some 1)
  stdin := n33FastInp3.stdin
  coins := (n33FastInp3.files.lookup "coins").getD []

def n33Call4 : CliCallKg where
  party := "alice"
  cmd := .send keygenSetup.bobAddr
  bundle := []
  stdin := n33FastInp4.stdin
  coins := (n33FastInp4.files.lookup "coins").getD []

def n33Call5 : CliCallKg where
  party := "bob"
  cmd := .recv keygenSetup.aliceAddr
  bundle := []
  stdin := n33FastInp5.stdin
  coins := (n33FastInp5.files.lookup "coins").getD []

def n33Steps : List TraceStepKg :=
  [ .run [] n33Call0 (.inl ()) (some 1) n33FastInp0 0 [] n33Files0
  , .run [] n33Call1 (.inl ()) none n33FastInp1 0 n33FastOut1 n33Files1
  , .run [] n33Call2 (.inl ()) none n33FastInp2 0 n33FastOut2 n33Files2
  , .clearAlice
  , .run [] n33Call3 (.inl ()) (some 1) n33FastInp3 0 [] n33Files3
  , .run [] n33Call4 (.inl ()) none n33FastInp4 0 n33FastOut4 n33Files4
  , .run [] n33Call5 (.inl ()) none n33FastInp5 0 n33FastOut5 n33Files5 ]

set_option maxRecDepth 200000 in
theorem impl_half_elf_of_runs
    {fs : ElfFullSpecPlaced}
    (hv : ElfFullValidElf mutantCliElfAddrs mutantCliElfImage fs)
    (hRunK0 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs n33FastKgInpA = some (.exited 0 [] (filesOf n33KgFilesA)))
    (hRunK1 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs n33FastKgInpB = some (.exited 0 [] (filesOf n33KgFilesB)))
    (hRun0 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs n33FastInp0 = some (.exited 0 [] (filesOf n33Files0)))
    (hRun1 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs n33FastInp1 = some (.exited 0 n33FastOut1 (filesOf n33Files1)))
    (hRun2 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs n33FastInp2 = some (.exited 0 n33FastOut2 (filesOf n33Files2)))
    (hRun3 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs n33FastInp3 = some (.exited 0 [] (filesOf n33Files3)))
    (hRun4 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs n33FastInp4 = some (.exited 0 n33FastOut4 (filesOf n33Files4)))
    (hRun5 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs n33FastInp5 = some (.exited 0 n33FastOut5 (filesOf n33Files5))) :
    (cliCompShapeKeygen mutantCliElfImage).ImplHalf
      (KeygenFitsPinned keygenSetup (filesOf n33KgFilesA) (filesOf n33KgFilesB) mutantCliElfImage)
      mutantCliElfImage traceKg :=
  impl_half_keygen_of_steps
    (steps := n33Steps)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (cliEventKgListEq_eq (by decide +kernel))
    rfl
    (hRunK0 hv) (hRunK1 hv)
    ⟨hRun0 hv, hRun1 hv, hRun2 hv, hRun3 hv, hRun4 hv, hRun5 hv, trivial⟩

end Symbolic.BugInjection.Disproofs.Impl.N33PrekeyOmittedOtpkRemoval.ImplPlaced
