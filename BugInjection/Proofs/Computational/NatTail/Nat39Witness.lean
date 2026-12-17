/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.ComputationalDisproof
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import BugInjection.Proofs.Computational.NatTail.SharedInitWitness
public import BugInjection.Proofs.Computational.NatTail.Bug35Witness
public import BugInjection.Proofs.Computational.Tier1b.WitnessCommon

/-!
# Image-Free Computational Witness for `Natural/Bug39` (`NatTail.Nat39Witness`)

Constructs a valid version-4 `SignalMessage` (`nat39MsgBytes`) whose version byte is `0x40`
(`hi nibble = 4 = currentVersion`, `lo nibble = 0 < 3`):
- Clean `pqRecvWhisperModel` accepts `2 || nat39MsgBytes` on `natStA1` (`exit 0`, stdout `[0x42#8]`).
- Under `Natural/Bug39` (`value[0] & 0x0F`), `SignalMessage::try_from` extracts `0 < 3` and exits `1`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Computational.NatTail.Nat39Witness

open Arm64.Process (ElfImage)
open CryptoVerification.E2E (wireWhisper)
open CryptoVerification.SignalSession (
  Cmd Inputs Outcome PqParty PqxdhPartyInSpecDomain cliRun partyAddress
  pqRecvInputs pqRecvWhisperModel pqxdhExpectedOutcome realPEParams stdinCapBytes
)
open BugInjection.Computational (BinaryRefinementRefuted)
open BugInjection.Proofs.Computational.NatTail.SharedInitWitness (natStA1)
open BugInjection.Proofs.Computational.NatTail.Bug35Witness (
  nat35IdB nat35Plaintext nat35PqMsg natWhisperContent natWhisperMsgBytes
  natWhisperMsgBytes_len natWhisper_tryDecryptFromRecord_ok natWhisper_tryFrom_ok
)

/-! ## 1. Single-Call `recv` Whisper Refutation Carrier -/

theorem binaryRefinementRefuted_of_recv_whisper_ne {bytes : List (BitVec 8)}
    {elf : ElfImage} (hParse : ElfImage.parse bytes = .ok elf)
    (st : PqParty) (hDom : PqxdhPartyInSpecDomain realPEParams st)
    (c : List (BitVec 8)) (hcCap : (wireWhisper :: c).length ≤ stdinCapBytes)
    (rc : BitVec 256) {o : Outcome}
    (hRun : cliRun elf (pqRecvInputs realPEParams st (wireWhisper :: c) rc) = some o)
    (hNe : o ≠ pqxdhExpectedOutcome realPEParams
      (pqRecvInputs realPEParams st (wireWhisper :: c) rc)
      (pqRecvWhisperModel realPEParams st c rc)) :
    BinaryRefinementRefuted bytes :=
  BugInjection.Proofs.Computational.Tier1b.WitnessCommon.binaryRefinementRefuted_of_recv_whisper_ne
    hParse st hDom c hcCap rc hRun hNe

/-! ## 2. Concrete Version-`0x40` Whisper Message (`nat39MsgBytes`) & Model Acceptance -/

@[expose] def nat39PqMsg : List (BitVec 8) := nat35PqMsg
@[expose] def nat39Plaintext : List (BitVec 8) := nat35Plaintext

/-- Concrete version-`0x40` `SignalMessage` wire bytes for `Natural/Bug39`. -/
noncomputable def nat39MsgBytes : List (BitVec 8) := natWhisperMsgBytes 0x40#8

/-- Concrete `recv` CLI input for `Natural/Bug39` (`2 || nat39MsgBytes`, coins `0`). -/
@[expose] noncomputable def nat39RecvInp : Inputs :=
  pqRecvInputs realPEParams natStA1 (wireWhisper :: nat39MsgBytes) 0#256

/-- `nat39RecvInp.argv` matches `Cmd.recv (partyAddress .B)`. -/
theorem nat39RecvInp_argv : nat39RecvInp.argv = (Cmd.recv (partyAddress .B)).argv := rfl

/-- Pure byte-length and version-nibble properties of `nat39MsgBytes`. -/
theorem nat39_msgBytes_props :
    9 ≤ nat39MsgBytes.length ∧
    (nat39MsgBytes.headD 0#8 &&& 0x0f#8) < 3#8 ∧
    nat39MsgBytes.length < 2 ^ 30 ∧
    (wireWhisper :: nat39MsgBytes).length ≤ stdinCapBytes := by
  have ⟨hge, hle⟩ := natWhisperMsgBytes_len 0x40#8
  have hlen_eq : nat39MsgBytes.length = (natWhisperMsgBytes 0x40#8).length := rfl
  have hhead : nat39MsgBytes.headD 0#8 = 0x40#8 := by
    simp [nat39MsgBytes, natWhisperMsgBytes, natWhisperContent]
  have hcap : stdinCapBytes = 1048576 := rfl
  exact ⟨hge, by rw [hhead]; decide, by omega, by simp only [List.length_cons]; omega⟩

/-- Clean `pqRecvWhisperModel` accepts `nat39MsgBytes` on `natStA1` and outputs `[0x42#8]`. -/
theorem nat39_whisper_model_ok :
    ∃ st', pqRecvWhisperModel realPEParams natStA1 nat39MsgBytes 0#256 =
      some (some (st', nat39Plaintext)) := by
  obtain ⟨s', _, htry, _, hrem, _⟩ := natWhisper_tryDecryptFromRecord_ok 0x40#8 .whisper
  unfold pqRecvWhisperModel; dsimp only [natStA1]
  rw [show nat39MsgBytes = natWhisperMsgBytes 0x40#8 from rfl, natWhisper_tryFrom_ok 0x40#8 rfl]
  dsimp only
  unfold CryptoVerification.SignalSession.pqxdhSessionDecryptModel
  rw [htry]; dsimp only; rw [hrem]; dsimp only
  have htr : natStA1.trusts nat35IdB = true := by simp [PqParty.trusts, natStA1, nat35IdB]
  dsimp only [natStA1] at htr; rw [htr]
  exact ⟨_, rfl⟩

/-- Any exit-`1` execution with empty stdout differs from `pqxdhExpectedOutcome` on `nat39RecvInp`. -/
theorem nat39_expected_ne_exit1 (fs : String → Option (List (BitVec 8))) :
    Outcome.exited 1 [] fs ≠
      pqxdhExpectedOutcome realPEParams nat39RecvInp
        (pqRecvWhisperModel realPEParams natStA1 nat39MsgBytes 0#256) := by
  obtain ⟨_, hmod⟩ := nat39_whisper_model_ok
  rw [hmod]
  intro h; dsimp only [pqxdhExpectedOutcome, CryptoVerification.SignalSession.observe, Option.map] at h
  cases h

end BugInjection.Proofs.Computational.NatTail.Nat39Witness
