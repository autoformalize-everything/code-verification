/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import BugInjection.Historical.WeakState.Witness
public import BugInjection.Proofs.Spec.Common.KeygenImplHalf
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecDirect
public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantImage
public import BugInjection.Proofs.Binary.WeakState.Files

/-!
Assembles the directory-opaque `keygen` direct-ELF implementation half (`ImplHalf`) for the
`Cheval26WeakStateIdx1Cli` witness trace `traceKg` on `(mutantCliElfImage, mutantCliElfAddrs)` from
the nine direct-ELF CLI call execution hypotheses (`CallK0`, `CallK1`, `Call0`..`Call6`) with
`.clear "alice"`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.WeakState.ImplPlaced

set_option linter.dupNamespace false

open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (CliElfAddrs cliRunElf filesOf)
open CryptoVerification.BugInjection (mutantCliElfImage mutantCliElfAddrs)
open DY.Libsignal.Composed.Refinement.Keygen (CliCallKg)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Witnesses.Cheval26WeakStateIdx1Cli (keygenSetup traceKg)
open Symbolic.BugInjection.Proofs.Common.KeygenImplHalf (
  TraceStepKg bundleFromPublicList cliEventKgListEq_eq impl_half_keygen_of_steps
)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecDirect (ElfFullSpecPlaced ElfFullValidElf)
open Symbolic.BugInjection.Disproofs.Impl.WeakState.Files (
  wsFastKgInpA wsKgFilesA wsFastKgInpB wsKgFilesB
  wsFastInp0 wsFiles0 wsFastInp1 wsFiles1 wsFastOut1
  wsFastInp2 wsFiles2 wsFastOut2 wsFastInp3 wsFiles3 wsFastOut3
  wsFastInp4 wsFiles4 wsFastInp5 wsFiles5 wsFastOut5
  wsFastInp6 wsFiles6 wsFastOut6
)

def wsCall0 : CliCallKg where
  party := "alice"
  cmd := .init keygenSetup.bobAddr "bundle"
  bundle := bundleFromPublicList wsKgFilesB (.inl ()) none
  stdin := wsFastInp0.stdin
  coins := (wsFastInp0.files.lookup "coins").getD []

def wsCall1 : CliCallKg where
  party := "alice"
  cmd := .send keygenSetup.bobAddr
  bundle := []
  stdin := wsFastInp1.stdin
  coins := (wsFastInp1.files.lookup "coins").getD []

def wsCall2 : CliCallKg where
  party := "alice"
  cmd := .send keygenSetup.bobAddr
  bundle := []
  stdin := wsFastInp2.stdin
  coins := (wsFastInp2.files.lookup "coins").getD []

def wsCall3 : CliCallKg where
  party := "bob"
  cmd := .recv keygenSetup.aliceAddr
  bundle := []
  stdin := wsFastInp3.stdin
  coins := (wsFastInp3.files.lookup "coins").getD []

def wsCall4 : CliCallKg where
  party := "alice"
  cmd := .init keygenSetup.bobAddr "bundle"
  bundle := bundleFromPublicList wsKgFilesB (.inl ()) none
  stdin := wsFastInp4.stdin
  coins := (wsFastInp4.files.lookup "coins").getD []

def wsCall5 : CliCallKg where
  party := "alice"
  cmd := .send keygenSetup.bobAddr
  bundle := []
  stdin := wsFastInp5.stdin
  coins := (wsFastInp5.files.lookup "coins").getD []

def wsCall6 : CliCallKg where
  party := "bob"
  cmd := .recv keygenSetup.aliceAddr
  bundle := []
  stdin := wsFastInp6.stdin
  coins := (wsFastInp6.files.lookup "coins").getD []

def wsSteps : List TraceStepKg :=
  [ .run [] wsCall0 (.inl ()) none wsFastInp0 0 [] wsFiles0
  , .run [] wsCall1 (.inl ()) none wsFastInp1 0 wsFastOut1 wsFiles1
  , .run [] wsCall2 (.inl ()) none wsFastInp2 0 wsFastOut2 wsFiles2
  , .run [] wsCall3 (.inl ()) none wsFastInp3 0 wsFastOut3 wsFiles3
  , .clearAlice
  , .run [] wsCall4 (.inl ()) none wsFastInp4 0 [] wsFiles4
  , .run [] wsCall5 (.inl ()) none wsFastInp5 0 wsFastOut5 wsFiles5
  , .run [] wsCall6 (.inl ()) none wsFastInp6 0 wsFastOut6 wsFiles6 ]

set_option maxRecDepth 200000 in
theorem impl_half_elf_of_runs
    {fs : ElfFullSpecPlaced}
    (hv : ElfFullValidElf mutantCliElfAddrs mutantCliElfImage fs)
    (hRunK0 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs wsFastKgInpA = some (.exited 0 [] (filesOf wsKgFilesA)))
    (hRunK1 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs wsFastKgInpB = some (.exited 0 [] (filesOf wsKgFilesB)))
    (hRun0 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs wsFastInp0 = some (.exited 0 [] (filesOf wsFiles0)))
    (hRun1 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs wsFastInp1 = some (.exited 0 wsFastOut1 (filesOf wsFiles1)))
    (hRun2 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs wsFastInp2 = some (.exited 0 wsFastOut2 (filesOf wsFiles2)))
    (hRun3 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs wsFastInp3 = some (.exited 0 wsFastOut3 (filesOf wsFiles3)))
    (hRun4 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs wsFastInp4 = some (.exited 0 [] (filesOf wsFiles4)))
    (hRun5 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs wsFastInp5 = some (.exited 0 wsFastOut5 (filesOf wsFiles5)))
    (hRun6 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs wsFastInp6 = some (.exited 0 wsFastOut6 (filesOf wsFiles6))) :
    (cliCompShapeKeygen mutantCliElfImage).ImplHalf
      (KeygenFitsPinned keygenSetup (filesOf wsKgFilesA) (filesOf wsKgFilesB) mutantCliElfImage)
      mutantCliElfImage traceKg :=
  impl_half_keygen_of_steps
    (steps := wsSteps)
    (by decide +kernel)
    (by decide +kernel)
    (by decide +kernel)
    (cliEventKgListEq_eq (by decide +kernel))
    rfl
    (hRunK0 hv) (hRunK1 hv)
    ⟨hRun0 hv, hRun1 hv, hRun2 hv, hRun3 hv, hRun4 hv, hRun5 hv, hRun6 hv, trivial⟩

end Symbolic.BugInjection.Disproofs.Impl.WeakState.ImplPlaced
