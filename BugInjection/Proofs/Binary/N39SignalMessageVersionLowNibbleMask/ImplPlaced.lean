/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import BugInjection.Mutants.Natural.Bug39.Witness
public import BugInjection.Proofs.Spec.Common.KeygenImplHalf
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecDirect
public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantImage
public import BugInjection.Proofs.Binary.N39SignalMessageVersionLowNibbleMask.Files

/-!
Assembles the directory-opaque `keygen` direct-ELF implementation half (`ImplHalf`) for the
`N39SignalMessageVersionLowNibbleMaskCli` witness trace `traceKg` on
`(mutantCliElfImage, mutantCliElfAddrs)` from the six direct-ELF CLI call execution hypotheses
(`CallK0`, `CallK1`, `Call0`..`Call3`) and two Alice session-record `.leak` events before `Call3`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.N39SignalMessageVersionLowNibbleMask.ImplPlaced

set_option linter.dupNamespace false

open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (CliElfAddrs cliRunElf filesOf)
open CryptoVerification.BugInjection (mutantCliElfImage mutantCliElfAddrs)
open DY.Libsignal.Composed.Refinement.Keygen (CliCallKg CliEventKg)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.NaturalMutants.Witnesses.N39SignalMessageVersionLowNibbleMaskCli (
  keygenSetup traceKg
)
open Symbolic.BugInjection.Proofs.Common.KeygenImplHalf (
  TraceStepKg bundleFromPublicList cliEventKgListEq_eq impl_half_keygen_of_steps
)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecDirect (ElfFullSpecPlaced ElfFullValidElf)
open Symbolic.BugInjection.Disproofs.Impl.N39SignalMessageVersionLowNibbleMask.Files (
  n39FastKgInpA n39KgFilesA n39FastKgInpB n39KgFilesB
  n39FastInp0 n39Files0 n39FastInp1 n39Files1 n39FastOut1
  n39FastInp2 n39Files2 n39FastOut2 n39FastInp3 n39Files3 n39FastOut3
)

def n39Call0 : CliCallKg where
  party := "alice"
  cmd := .init keygenSetup.bobAddr "bundle"
  bundle := bundleFromPublicList n39KgFilesB (.inl ()) none
  stdin := n39FastInp0.stdin
  coins := (n39FastInp0.files.lookup "coins").getD []

def n39Call1 : CliCallKg where
  party := "alice"
  cmd := .send keygenSetup.bobAddr
  bundle := []
  stdin := n39FastInp1.stdin
  coins := (n39FastInp1.files.lookup "coins").getD []

def n39Call2 : CliCallKg where
  party := "bob"
  cmd := .recv keygenSetup.aliceAddr
  bundle := []
  stdin := n39FastInp2.stdin
  coins := (n39FastInp2.files.lookup "coins").getD []

def n39Call3 : CliCallKg where
  party := "bob"
  cmd := .recv keygenSetup.aliceAddr
  bundle := []
  stdin := n39FastInp3.stdin
  coins := (n39FastInp3.files.lookup "coins").getD []

def n39Leaks3 : List CliEventKg :=
  (traceKg.drop 3).take 2

def n39Steps : List TraceStepKg :=
  [ .run [] n39Call0 (.inl ()) none n39FastInp0 0 [] n39Files0
  , .run [] n39Call1 (.inl ()) none n39FastInp1 0 n39FastOut1 n39Files1
  , .run [] n39Call2 (.inl ()) none n39FastInp2 0 n39FastOut2 n39Files2
  , .run n39Leaks3 n39Call3 (.inl ()) none n39FastInp3 0 n39FastOut3 n39Files3 ]

set_option maxRecDepth 200000 in
theorem impl_half_elf_of_runs
    {fs : ElfFullSpecPlaced}
    (hv : ElfFullValidElf mutantCliElfAddrs mutantCliElfImage fs)
    (hRunK0 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs n39FastKgInpA = some (.exited 0 [] (filesOf n39KgFilesA)))
    (hRunK1 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs n39FastKgInpB = some (.exited 0 [] (filesOf n39KgFilesB)))
    (hRun0 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs n39FastInp0 = some (.exited 0 [] (filesOf n39Files0)))
    (hRun1 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs n39FastInp1 = some (.exited 0 n39FastOut1 (filesOf n39Files1)))
    (hRun2 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs n39FastInp2 = some (.exited 0 n39FastOut2 (filesOf n39Files2)))
    (hRun3 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs n39FastInp3 = some (.exited 0 n39FastOut3 (filesOf n39Files3))) :
    (cliCompShapeKeygen mutantCliElfImage).ImplHalf
      (KeygenFitsPinned keygenSetup (filesOf n39KgFilesA) (filesOf n39KgFilesB) mutantCliElfImage)
      mutantCliElfImage traceKg :=
  impl_half_keygen_of_steps
    (steps := n39Steps)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (cliEventKgListEq_eq (by decide +kernel))
    rfl
    (hRunK0 hv) (hRunK1 hv)
    ⟨hRun0 hv, hRun1 hv, hRun2 hv, hRun3 hv, trivial⟩

end Symbolic.BugInjection.Disproofs.Impl.N39SignalMessageVersionLowNibbleMask.ImplPlaced
