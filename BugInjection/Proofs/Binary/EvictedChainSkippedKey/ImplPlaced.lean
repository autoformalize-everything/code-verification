/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import BugInjection.Mutants.Synthetic.Bug08.Witness
public import BugInjection.Proofs.Spec.Common.KeygenImplHalf
public import BugInjection.Proofs.Spec.CliExec.ElfFullSpecDirect
public import GeneratedLean.BugInjectionMutant
public import GeneratedLean.BugInjectionMutantImage
public import BugInjection.Proofs.Binary.EvictedChainSkippedKey.Files

/-!
Assembles the directory-opaque `keygen` direct-ELF implementation half (`ImplHalf`) for the
`EvictedChainSkippedKeyCli` witness trace `traceKg` on `(mutantCliElfImage, mutantCliElfAddrs)`
from the 27 direct-ELF CLI call execution hypotheses (`CallK0`, `CallK1`, `Call0`..`Call24`).
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.ImplPlaced

set_option linter.dupNamespace false

open Arm64.Process (ElfImage)
open CryptoVerification.SignalSession (CliElfAddrs cliRunElf filesOf)
open CryptoVerification.BugInjection (mutantCliElfImage mutantCliElfAddrs)
open DY.Libsignal.Composed.Refinement.Keygen (CliCallKg KeygenSetup KeygenSetupWF)
open Symbolic.BugInjection (KeygenFitsPinned cliCompShapeKeygen)
open Symbolic.BugInjection.Synthetic.Witnesses.EvictedChainSkippedKeyCli (keygenSetup traceKg)
open Symbolic.BugInjection.Proofs.Common.KeygenImplHalf (
  FileListKg TraceStepKg TurnStateKg bundleFromPublicList checkBootKg checkTraceStepsKg
  cliEventKgListEq_eq eventsOfTraceStepsFastKg impl_half_keygen_of_steps initTurnStateKg
  isNotInvertEventKg runTurnStatesKg stepTurnStateKg
)
open Symbolic.BugInjection.Proofs.CliExec.ElfFullSpecDirect (ElfFullSpecPlaced ElfFullValidElf)
open Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.Files (
  evFastKgInpA evKgFilesA evFastKgInpB evKgFilesB
  evFastInp0 evFiles0 evFastInp1 evFiles1 evFastOut1
  evFastInp2 evFiles2 evFastOut2 evFastInp3 evFiles3 evFastOut3
  evFastInp4 evFiles4 evFastOut4 evFastInp5 evFiles5 evFastOut5
  evFastInp6 evFiles6 evFastOut6 evFastInp7 evFiles7 evFastOut7
  evFastInp8 evFiles8 evFastOut8 evFastInp9 evFiles9 evFastOut9
  evFastInp10 evFiles10 evFastOut10 evFastInp11 evFiles11 evFastOut11
  evFastInp12 evFiles12 evFastOut12 evFastInp13 evFiles13 evFastOut13
  evFastInp14 evFiles14 evFastOut14 evFastInp15 evFiles15 evFastOut15
  evFastInp16 evFiles16 evFastOut16 evFastInp17 evFiles17 evFastOut17
  evFastInp18 evFiles18 evFastOut18 evFastInp19 evFiles19 evFastOut19
  evFastInp20 evFiles20 evFastOut20 evFastInp21 evFiles21 evFastOut21
  evFastInp22 evFiles22 evFastOut22 evFastInp23 evFiles23 evFastOut23
  evFastInp24 evFiles24 evFastOut24
)

def evCall0 : CliCallKg where
  party := "alice"
  cmd := .init keygenSetup.bobAddr "bundle"
  bundle := bundleFromPublicList evKgFilesB (.inl ()) none
  stdin := evFastInp0.stdin
  coins := (evFastInp0.files.lookup "coins").getD []

def evCall1 : CliCallKg where
  party := "alice"
  cmd := .send keygenSetup.bobAddr
  bundle := []
  stdin := evFastInp1.stdin
  coins := (evFastInp1.files.lookup "coins").getD []

def evCall2 : CliCallKg where
  party := "alice"
  cmd := .send keygenSetup.bobAddr
  bundle := []
  stdin := evFastInp2.stdin
  coins := (evFastInp2.files.lookup "coins").getD []

def evCall3 : CliCallKg where
  party := "bob"
  cmd := .recv keygenSetup.aliceAddr
  bundle := []
  stdin := evFastInp3.stdin
  coins := (evFastInp3.files.lookup "coins").getD []

def evCall4 : CliCallKg where
  party := "bob"
  cmd := .send keygenSetup.aliceAddr
  bundle := []
  stdin := evFastInp4.stdin
  coins := (evFastInp4.files.lookup "coins").getD []

def evCall5 : CliCallKg where
  party := "alice"
  cmd := .recv keygenSetup.bobAddr
  bundle := []
  stdin := evFastInp5.stdin
  coins := (evFastInp5.files.lookup "coins").getD []

def evCall6 : CliCallKg where
  party := "alice"
  cmd := .send keygenSetup.bobAddr
  bundle := []
  stdin := evFastInp6.stdin
  coins := (evFastInp6.files.lookup "coins").getD []

def evCall7 : CliCallKg where
  party := "bob"
  cmd := .recv keygenSetup.aliceAddr
  bundle := []
  stdin := evFastInp7.stdin
  coins := (evFastInp7.files.lookup "coins").getD []

def evCall8 : CliCallKg where
  party := "bob"
  cmd := .send keygenSetup.aliceAddr
  bundle := []
  stdin := evFastInp8.stdin
  coins := (evFastInp8.files.lookup "coins").getD []

def evCall9 : CliCallKg where
  party := "alice"
  cmd := .recv keygenSetup.bobAddr
  bundle := []
  stdin := evFastInp9.stdin
  coins := (evFastInp9.files.lookup "coins").getD []

def evCall10 : CliCallKg where
  party := "alice"
  cmd := .send keygenSetup.bobAddr
  bundle := []
  stdin := evFastInp10.stdin
  coins := (evFastInp10.files.lookup "coins").getD []

def evCall11 : CliCallKg where
  party := "bob"
  cmd := .recv keygenSetup.aliceAddr
  bundle := []
  stdin := evFastInp11.stdin
  coins := (evFastInp11.files.lookup "coins").getD []

def evCall12 : CliCallKg where
  party := "bob"
  cmd := .send keygenSetup.aliceAddr
  bundle := []
  stdin := evFastInp12.stdin
  coins := (evFastInp12.files.lookup "coins").getD []

def evCall13 : CliCallKg where
  party := "alice"
  cmd := .recv keygenSetup.bobAddr
  bundle := []
  stdin := evFastInp13.stdin
  coins := (evFastInp13.files.lookup "coins").getD []

def evCall14 : CliCallKg where
  party := "alice"
  cmd := .send keygenSetup.bobAddr
  bundle := []
  stdin := evFastInp14.stdin
  coins := (evFastInp14.files.lookup "coins").getD []

def evCall15 : CliCallKg where
  party := "bob"
  cmd := .recv keygenSetup.aliceAddr
  bundle := []
  stdin := evFastInp15.stdin
  coins := (evFastInp15.files.lookup "coins").getD []

def evCall16 : CliCallKg where
  party := "bob"
  cmd := .send keygenSetup.aliceAddr
  bundle := []
  stdin := evFastInp16.stdin
  coins := (evFastInp16.files.lookup "coins").getD []

def evCall17 : CliCallKg where
  party := "alice"
  cmd := .recv keygenSetup.bobAddr
  bundle := []
  stdin := evFastInp17.stdin
  coins := (evFastInp17.files.lookup "coins").getD []

def evCall18 : CliCallKg where
  party := "alice"
  cmd := .send keygenSetup.bobAddr
  bundle := []
  stdin := evFastInp18.stdin
  coins := (evFastInp18.files.lookup "coins").getD []

def evCall19 : CliCallKg where
  party := "bob"
  cmd := .recv keygenSetup.aliceAddr
  bundle := []
  stdin := evFastInp19.stdin
  coins := (evFastInp19.files.lookup "coins").getD []

def evCall20 : CliCallKg where
  party := "bob"
  cmd := .send keygenSetup.aliceAddr
  bundle := []
  stdin := evFastInp20.stdin
  coins := (evFastInp20.files.lookup "coins").getD []

def evCall21 : CliCallKg where
  party := "alice"
  cmd := .recv keygenSetup.bobAddr
  bundle := []
  stdin := evFastInp21.stdin
  coins := (evFastInp21.files.lookup "coins").getD []

def evCall22 : CliCallKg where
  party := "alice"
  cmd := .send keygenSetup.bobAddr
  bundle := []
  stdin := evFastInp22.stdin
  coins := (evFastInp22.files.lookup "coins").getD []

def evCall23 : CliCallKg where
  party := "bob"
  cmd := .recv keygenSetup.aliceAddr
  bundle := []
  stdin := evFastInp23.stdin
  coins := (evFastInp23.files.lookup "coins").getD []

def evCall24 : CliCallKg where
  party := "bob"
  cmd := .recv keygenSetup.aliceAddr
  bundle := []
  stdin := evFastInp24.stdin
  coins := (evFastInp24.files.lookup "coins").getD []

def evSteps0 : List TraceStepKg :=
  [ .run [] evCall0 (.inl ()) none evFastInp0 0 [] evFiles0
  , .run [] evCall1 (.inl ()) none evFastInp1 0 evFastOut1 evFiles1
  , .run [] evCall2 (.inl ()) none evFastInp2 0 evFastOut2 evFiles2
  , .run [] evCall3 (.inl ()) none evFastInp3 0 evFastOut3 evFiles3
  , .run [] evCall4 (.inl ()) none evFastInp4 0 evFastOut4 evFiles4 ]

def evSteps1 : List TraceStepKg :=
  [ .run [] evCall5 (.inl ()) none evFastInp5 0 evFastOut5 evFiles5
  , .run [] evCall6 (.inl ()) none evFastInp6 0 evFastOut6 evFiles6
  , .run [] evCall7 (.inl ()) none evFastInp7 0 evFastOut7 evFiles7
  , .run [] evCall8 (.inl ()) none evFastInp8 0 evFastOut8 evFiles8
  , .run [] evCall9 (.inl ()) none evFastInp9 0 evFastOut9 evFiles9 ]

def evSteps2 : List TraceStepKg :=
  [ .run [] evCall10 (.inl ()) none evFastInp10 0 evFastOut10 evFiles10
  , .run [] evCall11 (.inl ()) none evFastInp11 0 evFastOut11 evFiles11
  , .run [] evCall12 (.inl ()) none evFastInp12 0 evFastOut12 evFiles12
  , .run [] evCall13 (.inl ()) none evFastInp13 0 evFastOut13 evFiles13
  , .run [] evCall14 (.inl ()) none evFastInp14 0 evFastOut14 evFiles14 ]

def evSteps3 : List TraceStepKg :=
  [ .run [] evCall15 (.inl ()) none evFastInp15 0 evFastOut15 evFiles15
  , .run [] evCall16 (.inl ()) none evFastInp16 0 evFastOut16 evFiles16
  , .run [] evCall17 (.inl ()) none evFastInp17 0 evFastOut17 evFiles17
  , .run [] evCall18 (.inl ()) none evFastInp18 0 evFastOut18 evFiles18
  , .run [] evCall19 (.inl ()) none evFastInp19 0 evFastOut19 evFiles19 ]

def evSteps4 : List TraceStepKg :=
  [ .run [] evCall20 (.inl ()) none evFastInp20 0 evFastOut20 evFiles20
  , .run [] evCall21 (.inl ()) none evFastInp21 0 evFastOut21 evFiles21
  , .run [] evCall22 (.inl ()) none evFastInp22 0 evFastOut22 evFiles22
  , .run [] evCall23 (.inl ()) none evFastInp23 0 evFastOut23 evFiles23
  , .run [] evCall24 (.inl ()) none evFastInp24 0 evFastOut24 evFiles24 ]

def evSteps : List TraceStepKg :=
  evSteps0 ++ (evSteps1 ++ (evSteps2 ++ (evSteps3 ++ evSteps4)))

private def evSt0 : TurnStateKg := initTurnStateKg keygenSetup evKgFilesA evKgFilesB
private def evSt1 : TurnStateKg := runTurnStatesKg keygenSetup evSt0 evSteps0
private def evSt2 : TurnStateKg := runTurnStatesKg keygenSetup evSt1 evSteps1
private def evSt3 : TurnStateKg := runTurnStatesKg keygenSetup evSt2 evSteps2
private def evSt4 : TurnStateKg := runTurnStatesKg keygenSetup evSt3 evSteps3

private theorem checkTraceStepsKg_append (ks : KeygenSetup) (kgFilesB : FileListKg)
    (st : TurnStateKg) (s1 s2 : List TraceStepKg)
    (h1 : checkTraceStepsKg ks kgFilesB st s1 = true)
    (h2 : checkTraceStepsKg ks kgFilesB (runTurnStatesKg ks st s1) s2 = true) :
    checkTraceStepsKg ks kgFilesB st (s1 ++ s2) = true := by
  induction s1 generalizing st with
  | nil => exact h2
  | cons s rest ih =>
    simp only [List.cons_append, checkTraceStepsKg, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, ih (stepTurnStateKg ks st s) h1.2 h2⟩

private theorem eventsOfTraceStepsFastKg_append (ks : KeygenSetup) (s1 s2 : List TraceStepKg) :
    eventsOfTraceStepsFastKg ks (s1 ++ s2) =
      eventsOfTraceStepsFastKg ks s1 ++ eventsOfTraceStepsFastKg ks s2 := by
  induction s1 with
  | nil => rfl
  | cons s rest ih =>
    cases s <;> simp [eventsOfTraceStepsFastKg, ih, List.append_assoc]

private theorem list_split5 {α : Type} (l : List α) :
    l = l.take 5 ++ ((l.drop 5).take 5 ++ ((l.drop 10).take 5 ++ ((l.drop 15).take 5 ++ l.drop 20))) := by
  have h1 : (l.drop 15).take 5 ++ l.drop 20 = l.drop 15 := by
    have : l.drop 20 = (l.drop 15).drop 5 := by simp [List.drop_drop]
    rw [this, List.take_append_drop]
  have h2 : (l.drop 10).take 5 ++ l.drop 15 = l.drop 10 := by
    have : l.drop 15 = (l.drop 10).drop 5 := by simp [List.drop_drop]
    rw [this, List.take_append_drop]
  have h3 : (l.drop 5).take 5 ++ l.drop 10 = l.drop 5 := by
    have : l.drop 10 = (l.drop 5).drop 5 := by simp [List.drop_drop]
    rw [this, List.take_append_drop]
  rw [h1, h2, h3, List.take_append_drop]

set_option maxRecDepth 200000 in
private theorem ev_hwf : KeygenSetupWF keygenSetup := by decide +kernel

set_option maxRecDepth 200000 in
private theorem ev_hboot :
    checkBootKg keygenSetup evFastKgInpA evFastKgInpB evKgFilesA evKgFilesB = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem ev_hsteps0 : checkTraceStepsKg keygenSetup evKgFilesB evSt0 evSteps0 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem ev_hsteps1 : checkTraceStepsKg keygenSetup evKgFilesB evSt1 evSteps1 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem ev_hsteps2 : checkTraceStepsKg keygenSetup evKgFilesB evSt2 evSteps2 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem ev_hsteps3 : checkTraceStepsKg keygenSetup evKgFilesB evSt3 evSteps3 = true := by
  decide +kernel

set_option maxRecDepth 200000 in
private theorem ev_hsteps4 : checkTraceStepsKg keygenSetup evKgFilesB evSt4 evSteps4 = true := by
  decide +kernel

private theorem ev_hsteps : checkTraceStepsKg keygenSetup evKgFilesB evSt0 evSteps = true :=
  checkTraceStepsKg_append keygenSetup evKgFilesB evSt0 evSteps0 _ ev_hsteps0 <|
    checkTraceStepsKg_append keygenSetup evKgFilesB evSt1 evSteps1 _ ev_hsteps1 <|
      checkTraceStepsKg_append keygenSetup evKgFilesB evSt2 evSteps2 _ ev_hsteps2 <|
        checkTraceStepsKg_append keygenSetup evKgFilesB evSt3 evSteps3 evSteps4 ev_hsteps3 ev_hsteps4

set_option maxRecDepth 200000 in
private theorem ev_hEvs0 : eventsOfTraceStepsFastKg keygenSetup evSteps0 = traceKg.take 5 :=
  cliEventKgListEq_eq (by decide +kernel)

set_option maxRecDepth 200000 in
private theorem ev_hEvs1 : eventsOfTraceStepsFastKg keygenSetup evSteps1 = (traceKg.drop 5).take 5 :=
  cliEventKgListEq_eq (by decide +kernel)

set_option maxRecDepth 200000 in
private theorem ev_hEvs2 : eventsOfTraceStepsFastKg keygenSetup evSteps2 = (traceKg.drop 10).take 5 :=
  cliEventKgListEq_eq (by decide +kernel)

set_option maxRecDepth 200000 in
private theorem ev_hEvs3 : eventsOfTraceStepsFastKg keygenSetup evSteps3 = (traceKg.drop 15).take 5 :=
  cliEventKgListEq_eq (by decide +kernel)

set_option maxRecDepth 200000 in
private theorem ev_hEvs4 : eventsOfTraceStepsFastKg keygenSetup evSteps4 = traceKg.drop 20 :=
  cliEventKgListEq_eq (by decide +kernel)

private theorem ev_hEvs : eventsOfTraceStepsFastKg keygenSetup evSteps = traceKg := by
  unfold evSteps
  rw [eventsOfTraceStepsFastKg_append, eventsOfTraceStepsFastKg_append,
      eventsOfTraceStepsFastKg_append, eventsOfTraceStepsFastKg_append,
      ev_hEvs0, ev_hEvs1, ev_hEvs2, ev_hEvs3, ev_hEvs4, ← list_split5]

private theorem ev_hNoInv : traceKg.all isNotInvertEventKg = true := rfl

theorem impl_half_elf_of_runs
    {fs : ElfFullSpecPlaced}
    (hv : ElfFullValidElf mutantCliElfAddrs mutantCliElfImage fs)
    (hRunK0 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs evFastKgInpA = some (.exited 0 [] (filesOf evKgFilesA)))
    (hRunK1 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs evFastKgInpB = some (.exited 0 [] (filesOf evKgFilesB)))
    (hRun0 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs evFastInp0 = some (.exited 0 [] (filesOf evFiles0)))
    (hRun1 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs evFastInp1 = some (.exited 0 evFastOut1 (filesOf evFiles1)))
    (hRun2 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs evFastInp2 = some (.exited 0 evFastOut2 (filesOf evFiles2)))
    (hRun3 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs evFastInp3 = some (.exited 0 evFastOut3 (filesOf evFiles3)))
    (hRun4 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs evFastInp4 = some (.exited 0 evFastOut4 (filesOf evFiles4)))
    (hRun5 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs evFastInp5 = some (.exited 0 evFastOut5 (filesOf evFiles5)))
    (hRun6 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs evFastInp6 = some (.exited 0 evFastOut6 (filesOf evFiles6)))
    (hRun7 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs evFastInp7 = some (.exited 0 evFastOut7 (filesOf evFiles7)))
    (hRun8 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs evFastInp8 = some (.exited 0 evFastOut8 (filesOf evFiles8)))
    (hRun9 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs evFastInp9 = some (.exited 0 evFastOut9 (filesOf evFiles9)))
    (hRun10 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs evFastInp10 = some (.exited 0 evFastOut10 (filesOf evFiles10)))
    (hRun11 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs evFastInp11 = some (.exited 0 evFastOut11 (filesOf evFiles11)))
    (hRun12 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs evFastInp12 = some (.exited 0 evFastOut12 (filesOf evFiles12)))
    (hRun13 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs evFastInp13 = some (.exited 0 evFastOut13 (filesOf evFiles13)))
    (hRun14 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs evFastInp14 = some (.exited 0 evFastOut14 (filesOf evFiles14)))
    (hRun15 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs evFastInp15 = some (.exited 0 evFastOut15 (filesOf evFiles15)))
    (hRun16 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs evFastInp16 = some (.exited 0 evFastOut16 (filesOf evFiles16)))
    (hRun17 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs evFastInp17 = some (.exited 0 evFastOut17 (filesOf evFiles17)))
    (hRun18 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs evFastInp18 = some (.exited 0 evFastOut18 (filesOf evFiles18)))
    (hRun19 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs evFastInp19 = some (.exited 0 evFastOut19 (filesOf evFiles19)))
    (hRun20 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs evFastInp20 = some (.exited 0 evFastOut20 (filesOf evFiles20)))
    (hRun21 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs evFastInp21 = some (.exited 0 evFastOut21 (filesOf evFiles21)))
    (hRun22 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs evFastInp22 = some (.exited 0 evFastOut22 (filesOf evFiles22)))
    (hRun23 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs evFastInp23 = some (.exited 0 evFastOut23 (filesOf evFiles23)))
    (hRun24 : ∀ {elf : ElfImage} {addrs : CliElfAddrs}, ElfFullValidElf addrs elf fs →
      cliRunElf elf addrs evFastInp24 = some (.exited 0 evFastOut24 (filesOf evFiles24))) :
    (cliCompShapeKeygen mutantCliElfImage).ImplHalf
      (KeygenFitsPinned keygenSetup (filesOf evKgFilesA) (filesOf evKgFilesB) mutantCliElfImage)
      mutantCliElfImage traceKg :=
  impl_half_keygen_of_steps
    (steps := evSteps)
    ev_hwf
    ev_hboot
    ev_hsteps
    ev_hEvs
    ev_hNoInv
    (hRunK0 hv) (hRunK1 hv)
    ⟨hRun0 hv, hRun1 hv, hRun2 hv, hRun3 hv, hRun4 hv,
     hRun5 hv, hRun6 hv, hRun7 hv, hRun8 hv, hRun9 hv,
     hRun10 hv, hRun11 hv, hRun12 hv, hRun13 hv, hRun14 hv,
     hRun15 hv, hRun16 hv, hRun17 hv, hRun18 hv, hRun19 hv,
     hRun20 hv, hRun21 hv, hRun22 hv, hRun23 hv, hRun24 hv, trivial⟩

end Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.ImplPlaced
