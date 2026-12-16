/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticRecvCommon.PrefixPins7003B

/-!
# Clean-Prefix Dischargers for Seed 7003 (`MacLaws7003.lean`)

Provides:
1. `not_readCollisionCli_of_no_decrypt_and_kyber`: discharges `¬ ReadCollisionCli` on any clean
   prefix with no `.messageDecrypt`/`.messageDecryptSkipped` steps and no Kyber mismatch.
2. `not_signalMsgAcceptedOnlyViaCollision_of_no_explains`: discharges
   `¬ SignalMsgAcceptedOnlyViaCollision` when the extended trace has no `Explains` witness.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticRecvCommon.MacLaws7003

open CryptoProofLib.Refinement (ExternInterpretation)
open DY
open scoped DY.Libsignal.Composed
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (RunEvent CliEvent)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup OpaqueSymbolSemantics Ghost Step VisEntry
   runTrace honestSaltsOf recvRepresentationsOn KyberMismatchOn
   RecvCollisionOn ReselectCollisionOn Explains)
open DY.Libsignal.Composed.Refinement.Cli
  (StepReadsCollisionOn ReadCollisionCli SignalMsgAcceptedOnlyViaCollision)

theorem not_readCollisionCli_of_no_decrypt_and_kyber {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step}
    {evs : List CliEvent}
    (hno : ∀ m ∈ ss, m.decryptMsgIdx? = none)
    (hkyb : ∀ ss₁ ss₂ b a kh reg mh pq sp p ek ct msg,
      ss = ss₁ ++ Step.bobStart b a kh reg mh pq sp :: ss₂ →
      (runTrace r ss₁).getMessageSentAt mh.ek = some ek →
      (runTrace r ss₁).getMessageSentAt mh.ct = some ct →
      (runTrace r ss₁).getMessageSentAt mh.msg = some msg →
      ¬ KyberMismatchOn interp r S g p ⟨ek, ct, msg⟩) :
    ¬ ReadCollisionCli interp r S g ss evs := by
  rintro ⟨_, _, _, ss₁, ss₂, m, _, _, _, rfl, _, _, _, hstep⟩
  have hm : m ∈ ss₁ ++ m :: ss₂ := by simp
  have hnd := hno m hm
  cases m <;> simp [Step.decryptMsgIdx?] at hnd
  case bobStart b a kh reg mh pq sp =>
    dsimp only [StepReadsCollisionOn] at hstep
    obtain ⟨p, ek, ct, msg, _, hek, hct, hmsg, hkm⟩ := hstep
    exact hkyb ss₁ ss₂ b a kh reg mh pq sp p ek ct msg rfl hek hct hmsg hkm
  all_goals simp [StepReadsCollisionOn] at hstep

theorem not_signalMsgAcceptedOnlyViaCollision_of_no_explains {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {evs₁ : List CliEvent} {ev : RunEvent} {b : HwBytes}
    {g' : Ghost} {ss' : List Step} {vis' : List VisEntry} {t : DY.Bytes}
    (hExp : Explains interp r S g' ss' vis' evs₁)
    (hNoRead : ¬ ReadCollisionCli interp r S g' ss' evs₁)
    (ht : t ∈ recvRepresentationsOn interp S g' (runTrace r ss') b)
    (hNoExp : ∀ g₁ ss₁ vis₁, ¬ Explains interp r S g₁ ss₁ vis₁ (evs₁ ++ [.run ev]))
    (hNoRecv : ¬ RecvCollisionOn interp r S g' (runTrace r ss') vis' (honestSaltsOf r ss') t)
    (hNoResel : ¬ ReselectCollisionOn interp r S g' (runTrace r ss') vis' (honestSaltsOf r ss') t) :
    ¬ SignalMsgAcceptedOnlyViaCollision interp r S g ss evs₁ ev b := by
  rintro ⟨_, hall⟩
  rcases hall g' ss' vis' hExp hNoRead with
    hallColl | ⟨⟨_, _, _, _, _, g₁, vis₁, _, _, _, _, _, hex₁⟩, _⟩
  · rcases hallColl t ht with hrc | hrs
    · exact hNoRecv hrc
    · exact hNoResel hrs
  · exact hNoExp g₁ _ vis₁ hex₁

end Symbolic.BugInjection.Proofs.SyntheticRecvCommon.MacLaws7003
