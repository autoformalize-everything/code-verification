/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import BugInjection.Mutants.Natural.Bug22.Witness
public import BugInjection.Proofs.Spec.Common.KeygenImplHalf
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecDirect
public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantImage
public import BugInjection.Proofs.Binary.N22ConsumeMessageKeyOffByOneChainUpdate.Files

/-!
Assembles the directory-opaque `keygen` direct-ELF implementation half (`ImplHalf`) for the
`N22ConsumeMessageKeyOffByOneChainUpdateCli` witness trace `traceKg` on
`(mutantCliElfImage, mutantCliElfAddrs)` from the six direct-ELF CLI call execution hypotheses
(`CallK0`, `CallK1`, `Call0`..`Call3`) and two Bob session-record `.leak` events before `Call3`
(`exit = 1`).
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.N22ConsumeMessageKeyOffByOneChainUpdate.ImplPlaced

set_option linter.dupNamespace false

open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (CliElfAddrs cliRunElf filesOf)
open CryptoVerification.BugInjection (mutantCliElfImage mutantCliElfAddrs)
open DY.Libsignal.Composed.Refinement.Keygen (CliCallKg CliEventKg)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.NaturalMutants.Witnesses.N22ConsumeMessageKeyOffByOneChainUpdateCli (
  keygenSetup traceKg
)
open Symbolic.BugInjection.Proofs.Common.KeygenImplHalf (
  TraceStepKg bundleFromPublicList cliEventKgListEq_eq impl_half_keygen_of_steps
)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecDirect (ElfFullSpecPlaced ElfFullValidElf)
open Symbolic.BugInjection.Disproofs.Impl.N22ConsumeMessageKeyOffByOneChainUpdate.Files (
  n22FastKgInpA n22KgFilesA n22FastKgInpB n22KgFilesB
  n22FastInp0 n22Files0 n22FastInp1 n22Files1 n22FastOut1
  n22FastInp2 n22Files2 n22FastOut2 n22FastInp3 n22Files3
)

def n22Call0 : CliCallKg where
  party := "alice"
  cmd := .init keygenSetup.bobAddr "bundle"
  bundle := bundleFromPublicList n22KgFilesB (.inl ()) none
  stdin := n22FastInp0.stdin
  coins := (n22FastInp0.files.lookup "coins").getD []

def n22Call1 : CliCallKg where
  party := "alice"
  cmd := .send keygenSetup.bobAddr
  bundle := []
  stdin := n22FastInp1.stdin
  coins := (n22FastInp1.files.lookup "coins").getD []

def n22Call2 : CliCallKg where
  party := "bob"
  cmd := .recv keygenSetup.aliceAddr
  bundle := []
  stdin := n22FastInp2.stdin
  coins := (n22FastInp2.files.lookup "coins").getD []

def n22Call3 : CliCallKg where
  party := "bob"
  cmd := .recv keygenSetup.aliceAddr
  bundle := []
  stdin := n22FastInp3.stdin
  coins := (n22FastInp3.files.lookup "coins").getD []

def n22Leaks3 : List CliEventKg :=
  (traceKg.drop 3).take 2

def n22Steps : List TraceStepKg :=
  [ .run [] n22Call0 (.inl ()) none n22FastInp0 0 [] n22Files0
  , .run [] n22Call1 (.inl ()) none n22FastInp1 0 n22FastOut1 n22Files1
  , .run [] n22Call2 (.inl ()) none n22FastInp2 0 n22FastOut2 n22Files2
  , .run n22Leaks3 n22Call3 (.inl ()) none n22FastInp3 1 [] n22Files3 ]

set_option maxRecDepth 200000 in
theorem impl_half_elf_of_runs
    {fs : ElfFullSpecPlaced}
    (hv : ElfFullValidElf mutantCliElfAddrs mutantCliElfImage fs)
    (hRunK0 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs n22FastKgInpA = some (.exited 0 [] (filesOf n22KgFilesA)))
    (hRunK1 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs n22FastKgInpB = some (.exited 0 [] (filesOf n22KgFilesB)))
    (hRun0 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs n22FastInp0 = some (.exited 0 [] (filesOf n22Files0)))
    (hRun1 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs n22FastInp1 = some (.exited 0 n22FastOut1 (filesOf n22Files1)))
    (hRun2 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs n22FastInp2 = some (.exited 0 n22FastOut2 (filesOf n22Files2)))
    (hRun3 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs n22FastInp3 = some (.exited 1 [] (filesOf n22Files3))) :
    (cliCompShapeKeygen mutantCliElfImage).ImplHalf
      (KeygenFitsPinned keygenSetup (filesOf n22KgFilesA) (filesOf n22KgFilesB) mutantCliElfImage)
      mutantCliElfImage traceKg :=
  impl_half_keygen_of_steps
    (steps := n22Steps)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (cliEventKgListEq_eq (by decide +kernel))
    rfl
    (hRunK0 hv) (hRunK1 hv)
    ⟨hRun0 hv, hRun1 hv, hRun2 hv, hRun3 hv, trivial⟩

end Symbolic.BugInjection.Disproofs.Impl.N22ConsumeMessageKeyOffByOneChainUpdate.ImplPlaced
