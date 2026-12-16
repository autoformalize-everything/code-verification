/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.NoFullExplains
public import BugInjection.Proofs.Spec.Common.SendStepShared

/-!
# Call-1 Send Collision Discharge (`¬ NextEventCollides` at `ev1`)
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay

open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (MachineEvent CliEvent RunEvent)
open DY DY.Libsignal.Composed DY.Libsignal.Composed.Refinement DY.Libsignal.Composed.Refinement.Cli
open DY.Libsignal.PQXDH.Refinement (PreKeyFields)
open Symbolic.Swarm.CREF
open Symbolic.BugInjection
open Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0 (compI0 compTag4 compSha256Rows)
open Symbolic.BugInjection.Proofs.Common.CompFitsSatisfiable
  (cliSetupMatchesPinned_satisfiable_of_plausible compHooks0 compRecordsI0)
open Symbolic.BugInjection.Proofs.Common443.CompI0Laws (compI0_kyberCorrectOn)
open ByteSpecs
open Symbolic.BugInjection.Proofs.Common443.CompRTag
open Symbolic.BugInjection.Proofs.Common443.CompRNbscTable
open Symbolic.BugInjection.Proofs.Common443.CompRI0ShaInj
open Symbolic.BugInjection.Proofs.Common443.CompRNbsc38MacKey
open Symbolic.BugInjection.Proofs.Common443.CompRPreKeyWire
open Symbolic.Swarm.COMPOSED

@[expose] public section

attribute [local irreducible] Symbolic.BugInjection.hexBytes

/-! ## Prefix Collision Excuse Dischargers (`¬ CollisionAfterExplainedPrefix`) -/

def ev0InWrap : HwBytes := ev0.input
def ev0InChars : List Char := chars_of_hex_def ev0InWrap
def ev0InFast : HwBytes := hexBytes.go hexDigit ev0InChars

theorem ev0_input_eq_fast : ev0.input = ev0InFast := by
  change hexBytes (str_of_hex_def ev0InWrap) = hexBytes.go hexDigit ev0InChars
  rw [show (str_of_hex_def ev0InWrap) = String.ofList ev0InChars from rfl, hexBytes_ofList]

theorem bundlePreKeyIds_ev0 : bundlePreKeyIds ev0.input = bundlePreKeyIds ev0InFast := by
  rw [ev0_input_eq_fast]

theorem ev0_input_getElem4_ne_one : ev0.input[4]? ≠ some 1 := by
  rw [ev0_input_eq_fast]; decide +kernel

theorem ev1_input_len : ev1.input.length = 5 := by
  have h : ev1.input = hexBytes.go hexDigit ['6','6','6','9','7','2','7','3','7','4'] := by
    change hexBytes "6669727374" = _
    rw [show "6669727374" = String.ofList ['6','6','6','9','7','2','7','3','7','4'] from rfl, hexBytes_ofList]
  rw [h]; rfl

theorem ev2_input_len : ev2.input.length = 6 := by
  have h : ev2.input = hexBytes.go hexDigit ['7','3','6','5','6','3','6','f','6','e','6','4'] := by
    change hexBytes "7365636f6e64" = _
    rw [show "7365636f6e64" = String.ofList ['7','3','6','5','6','3','6','f','6','e','6','4'] from rfl, hexBytes_ofList]
  rw [h]; rfl

export Symbolic.BugInjection.Proofs.Common.SendStepShared
  (bytes_rec_gAll gamma'_randTerm assumedInjective_lit assumedInjective_concat
   length_flatMap_toBEBytes4 length_byteSpecs_hmacWith
   localAliceStartState localAliceStartTr length_append_entry at?_append_eq_of_eq
   newIndices_localAliceStartTr newRandoms_localAliceStartTr
   getEventAt_pq_localAliceStartTr getEventAt_tr_localAliceStartTr
   eventIdx_isAliceDone_localAliceStartTr aliceVis_localAliceStartTr
   exposures_localAliceStartTr bind_aliceHandshake_at_local
   aliceStart_ok_eq_localAliceStartTr runSteps_append_local stepsWF_split
   reachable_of_stepsWF at?_append_other_eq at?_runSteps_invisible
   NoTRState noTRState_nil noTRState_append_other noTRState_setupTrace
   at?_trSt_localAliceStartTr_of_noTRState
   NoCompOrBreak noCompOrBreak_nil noCompOrBreak_append_other
   noCompOrBreak_append_pqEv noCompOrBreak_setupTrace
   getMessageSentAt_of_netMsgAt pqEv_before_localAliceStartTr
   randAt_before_localAliceStartTr)

theorem at?_pqSt_localAliceStartTr (tr : ExecTrace) (a b : DY.Participant)
    (o : DY.Libsignal.PQXDH.AliceHandshakeOut) (j : Nat) :
    ((localAliceStartTr tr a b o).at? j : Option CompTrace.PQXDHEntry) =
      ((localAliceStartTr tr a b o).at? j : Option CompTrace.PQXDHEntry) ∧
    ((localAliceStartTr tr a b o).at? j : Option CompTrace.PQXDHStEntry) =
      (tr.at? j : Option CompTrace.PQXDHStEntry) :=
  ⟨rfl, Symbolic.BugInjection.Proofs.Common.SendStepShared.at?_pqSt_localAliceStartTr tr a b o j⟩

end
end Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay
