/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticExit1EagerSessionCommit.Defs
public import BugInjection.Proofs.Spec.SyntheticPrekeyStartV3Accept.Top
public import BugInjection.Proofs.Spec.Common.RealPrimsMemoInjGt
public import BugInjection.Proofs.Spec.Common.SendStepShared
import BugInjection.Proofs.Spec.Common443.CompRX0SS38

/-!
# Send-Collision Discharge for `synthetic-exit1-eager-session-commit`

Establishes `MemoInjNe9ExclAt` across the 2-call Alice prefix `[.run ev0, .run ev1]` for any
`(interp, W)` satisfying `ExternContractsHoldCli interp` and `HooksMatchPlaced interp W`,
and refutes `NextEventCollides` on Call 1 (`ev1`) and Call 3 (`ev3BobSend`, 9-byte `.send`),
delegating to `BugInjection.Proofs.Spec.Common.SendStepShared`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000

open scoped _root_.DY.Libsignal.Composed _root_.DY.Libsignal.Composed.Refinement
cref_hide_foreign_instances

namespace Symbolic.BugInjection.Proofs.SyntheticExit1EagerSessionCommit

open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.Refinement (ExternCryptoLawsHold)
open DY.Libsignal.Composed.Refinement
  (Explains Ghost OpaqueSymbolSemantics ProtocolSetup ProtocolSetupWF Step VisEntry
   plaintextTerms prefixTerms runTrace)
open DY.Libsignal.Composed.Refinement.Cli
  (ExternContractsHoldCli HooksMatchInterpretation HooksMatchPlaced NextEventCollides
   RealPrimsMatch)
open Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0 (compI0)
open Symbolic.BugInjection.Proofs.Common.CompFitsSatisfiable (compI0_hooksAgreePlaced)
open Symbolic.BugInjection.Proofs.Common.RealPrimsMemoInjGt
  (not_collisionAfterExplainedPrefix_init_send_lt32)
open Symbolic.BugInjection.Proofs.Common.SendStepShared
  (MemoInjSubterm not_nextEventCollides_send_of_memoLen_excl
   prefixTerms_memoInjSubterm_ev0_ev1)

@[expose] public section

attribute [local irreducible] Symbolic.BugInjection.hexBytes

export Symbolic.BugInjection.Proofs.Common.SendStepShared
  (stepIn_next stepIn_ok run_bind_isSome sendMessage_run genRand_run
   logEvent_tr_run logEvent_pq_run storeLocalState_tr_run storeLocalState_pq_run
   receiveMessage_run receiveMessage_some getLocalState_tr_some guard_some
   assumedInjective_trWire localEncState localEncMsg localEncTr
   newIndices_localEncTr newRandoms_localEncTr exposures_localEncTr
   lastSent_localEncTr messageEncrypt_ok_eq_localEncTr
   NoAliceDone noAliceDone_setupTrace aliceDone_on_tr2_eq
   pqEv_on_setupTrace_of_localAliceStartTr pqAt_kemPk_eq_setupPublic_6)

def MemoInjNe9ExclAt (interp : ExternInterpretation) (excl : List DY.Bytes)
    (S : OpaqueSymbolSemantics) (g : Ghost) (t : DY.Bytes) : Prop :=
  MemoInjSubterm (fun u n => u ∉ excl → n ≠ 9) interp S g t

abbrev MemoInjNe9Excl (excl : List DY.Bytes) (S : OpaqueSymbolSemantics)
    (g : Ghost) (t : DY.Bytes) : Prop :=
  MemoInjNe9ExclAt compI0 excl S g t

theorem prefixTerms_memoInjNe9Excl_ev0_ev1_placed
    {interp : ExternInterpretation} {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {vis : List VisEntry}
    (hc : ExternContractsHoldCli interp) (hhooks : HooksMatchPlaced interp W)
    (hwf : ProtocolSetupWF r)
    (hex : Explains interp r S g ss vis [.run ev0, .run ev1]) :
    ∀ t ∈ prefixTerms r (runTrace r ss) vis,
      MemoInjNe9ExclAt interp (plaintextTerms vis) S g t :=
  prefixTerms_memoInjSubterm_ev0_ev1
    (Q := fun vis u n => u ∉ plaintextTerms vis → n ≠ 9)
    hc.1 hhooks.1 (k := 9) (by decide) hwf
    (addr₀ := ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩) (pth₀ := "bundle")
    rfl no_runRejected_ev0
    (ev0_eq_prekey ▸ Symbolic.BugInjection.Proofs.SyntheticPrekeyStartV3Accept.ev0_input_getElem4_ne_one)
    (addr₁ := ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩)
    rfl no_runRejected_ev1 runWrapped_ev1_fast
    (fun _ _ h _ => by omega) (fun _ _ => by decide)
    (fun _ _ h _ => by omega) (fun _ _ => by decide)
    (fun _ hm _ hnot => False.elim <| hnot <|
      List.mem_flatMap.mpr ⟨_, List.mem_filter.mpr ⟨hm, rfl⟩, List.mem_singleton.mpr rfl⟩)
    hex

theorem prefixTerms_memoInjNe9Excl_ev0_ev1
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {vis : List VisEntry}
    (hwf : ProtocolSetupWF r)
    (hex : Explains compI0 r S g ss vis [.run ev0, .run ev1]) :
    ∀ t ∈ prefixTerms r (runTrace r ss) vis,
      MemoInjNe9Excl (plaintextTerms vis) S g t :=
  prefixTerms_memoInjNe9Excl_ev0_ev1_placed
    Common443.CompI0Laws.compI0_externContractsHoldCli compI0_hooksAgreePlaced hwf hex

theorem ev0_eq_hb_evInit :
    ev0 = Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge.evInit := by
  unfold ev0 Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge.evInit
    Symbolic.BugInjection.Synthetic.Witnesses.Exit1EagerSessionCommitCli.trace
  dsimp only
  rw [Symbolic.BugInjection.Proofs.Common443.CompRX0SS38.bunBytes_eq_hex,
      Symbolic.BugInjection.Proofs.Cheval26SmallSubgroupHighBitComp443.CliBridge.nil_eq_hexBytes]
  rfl

/-- Split 1 (`ev1`, `"hello bob"`, 9B `.send`) under any `(interp, W)` satisfying
`ExternCryptoLawsHold interp` and `HooksMatchInterpretation interp W`. -/
theorem not_nextEventCollides_ev1_hooks
    {interp : ExternInterpretation} {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {vis : List VisEntry}
    (hlaws : ExternCryptoLawsHold interp) (hhooks : HooksMatchInterpretation interp W)
    (hwf : ProtocolSetupWF r)
    (hex : Explains interp r S g ss vis [.run ev0]) :
    ¬ NextEventCollides interp r S g ss vis [.run ev0] ev1 := fun hcol =>
  not_collisionAfterExplainedPrefix_init_send_lt32
    hlaws hhooks hwf ev0_eq_hb_evInit
    (rfl : ev1.cmd = .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩)
    (by
      rw [ev1_eq_prekey, Symbolic.BugInjection.Proofs.SyntheticPrekeyStartV3Accept.ev1_input_len]
      decide)
    ⟨[.run ev0], ev1, [], g, ss, vis, rfl, hex, hcol⟩

/-- Split 1 (`ev1`, `"hello bob"`, 9B `.send`) under `ExternContractsHoldCli` and `RealPrimsMatch`. -/
theorem not_nextEventCollides_ev1_real
    {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {vis : List VisEntry}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hwf : ProtocolSetupWF r)
    (hex : Explains interp r S g ss vis [.run ev0]) :
    ¬ NextEventCollides interp r S g ss vis [.run ev0] ev1 :=
  not_nextEventCollides_ev1_hooks hc.1 hReal hwf hex

/-- Split 1 (`ev1`, `"hello bob"`, 9B `.send`) specialized to `compI0`. -/
theorem not_nextEventCollides_ev1 {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {vis : List VisEntry}
    (hwf : ProtocolSetupWF r)
    (hex : Explains compI0 r S g ss vis [.run ev0]) :
    ¬ NextEventCollides compI0 r S g ss vis [.run ev0] ev1 :=
  not_nextEventCollides_ev1_hooks
    Common443.CompI0Laws.compI0_externContractsHoldCli.1 compI0_hooksAgreePlaced.1 hwf hex

/-- Split 3 (`ev3BobSend`, `"hello bob"`, 9B `.send`) under `ExternContractsHoldCli` and
`HooksMatchPlaced`. -/
theorem not_nextEventCollides_ev3BobSend_placed
    {interp : ExternInterpretation} {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {vis : List VisEntry}
    (hc : ExternContractsHoldCli interp) (hhooks : HooksMatchPlaced interp W)
    (hwf : ProtocolSetupWF r)
    (hex : Explains interp r S g ss vis [.run ev0, .run ev1, .run ev2Rej]) :
    ¬ NextEventCollides interp r S g ss vis [.run ev0, .run ev1, .run ev2Rej] ev3BobSend :=
  not_nextEventCollides_send_of_memoLen_excl
    (addr := ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩)
    rfl ev3BobSend_input_len hex
    (prefixTerms_memoInjNe9Excl_ev0_ev1_placed hc hhooks hwf (explains_drop_rejected_recv hex))

/-- Split 3 (`ev3BobSend`, `"hello bob"`, 9B `.send`) specialized to `RealPrimsMatch`. -/
theorem not_nextEventCollides_ev3BobSend_real
    {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {vis : List VisEntry}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hwf : ProtocolSetupWF r)
    (hex : Explains interp r S g ss vis [.run ev0, .run ev1, .run ev2Rej]) :
    ¬ NextEventCollides interp r S g ss vis [.run ev0, .run ev1, .run ev2Rej] ev3BobSend :=
  not_nextEventCollides_ev3BobSend_placed hc ⟨hReal, rfl, rfl⟩ hwf hex

/-- Split 3 (`ev3BobSend`, `"hello bob"`, 9B `.send`) specialized to `compI0`. -/
theorem not_nextEventCollides_ev3BobSend {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {vis : List VisEntry}
    (hwf : ProtocolSetupWF r)
    (hex : Explains compI0 r S g ss vis [.run ev0, .run ev1, .run ev2Rej]) :
    ¬ NextEventCollides compI0 r S g ss vis [.run ev0, .run ev1, .run ev2Rej] ev3BobSend :=
  not_nextEventCollides_ev3BobSend_placed
    Common443.CompI0Laws.compI0_externContractsHoldCli compI0_hooksAgreePlaced hwf hex

end
end Symbolic.BugInjection.Proofs.SyntheticExit1EagerSessionCommit
