/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.RngG.R3ModelInv -- proof-setup: allow-public-import
public import Symbolic.Proofs.Refinement.RecordBytesBridge -- proof-setup: allow-public-import
import LibsignalBinary.UntrustedSpecs.Wire.ConsumeMessageKey
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.R3StepExistingPure

/-!
# Skipped-Key Removal Helpers on Receiver Chains

Proves `publicKey_serialize_inj` and characterizes the remaining cached message keys in
receiver chains after `RatchetState.takeSkippedKey` succeeds.
-/

public section

set_option autoImplicit false

namespace Proofs.libsignal.RngG.CliPure.R3
open Proofs.libsignal.RngG.R3

open DY.Libsignal.Rust (ChainRec)
open CryptoGames.LibsignalSession (MessageKeyGenerator ReceiverChain PublicKey RatchetState Mut)
open LibsignalBinary.UntrustedSpecs.Wire.ConsumeMessageKey (mem_of_getElem?_some mem_of_mem_eraseIdx)
open Swarm.Phase0WholeFunctionBridge (sessionToRecordRec sessionToSessionRec
  receiverChainToChainRec)

theorem publicKey_serialize_inj {pk1 pk2 : PublicKey} (h : pk1.serialize = pk2.serialize) :
    pk1 = pk2 :=
  publicKey_ext_bytes_toList (by simpa [PublicKey.serialize] using h)

/-- Every cached key remaining after `takeSkippedKey pk counter` comes from an earlier receiver chain
and differs from `(pk.serialize, counter)` in either counter or sender ratchet key. -/
theorem takeSkippedKey_remaining_counter_ne_or_srk_ne
    {s s' : CryptoGames.LibsignalSessionApi.Session (List (BitVec 8))}
    {pk : PublicKey} {counter : BitVec 32} {mkGen : MessageKeyGenerator} {r2 : RatchetState}
    (hTake : Mut.exec (RatchetState.takeSkippedKey pk counter) (ratchetStateOf s.state) =
      (.ok (some mkGen), r2))
    (hs' : s'.state.receiverChains = r2.receiverChains)
    (hSrkNodup : (s.state.receiverChains.map ReceiverChain.senderRatchetKey).Nodup)
    (hMksNodup : ∀ ch ∈ s.state.receiverChains,
      (ch.messageKeys.map MessageKeyGenerator.counter).Nodup)
    {c_k : ChainRec} (hc_k : c_k ∈ (sessionToRecordRec s').current.receiverChains)
    {k : BitVec 32 × DY.Libsignal.HwBytes} (hk : k ∈ c_k.messageKeys) :
    ∃ c_old ∈ (sessionToRecordRec s).current.receiverChains,
      c_old.senderRatchetKey = c_k.senderRatchetKey ∧ k ∈ c_old.messageKeys ∧
      (UInt32.ofBitVec k.1 ≠ UInt32.ofBitVec counter ∨ c_old.senderRatchetKey ≠ pk.serialize) := by
  obtain ⟨ci, ch, pos, _, hch, hsrk, _, hpos, hCnt, _, hR2, _⟩ := takeSkippedKey_ok_some_inv hTake
  have hchMem := mem_of_getElem?_some s.state.receiverChains ci ch hch
  simp only [sessionToRecordRec, sessionToSessionRec, hs', hR2, List.mem_map] at hc_k
  rcases hc_k with ⟨rc', hrc', rfl⟩
  simp only [receiverChainToChainRec, List.mem_map] at hk
  rcases hk with ⟨mk, hmk, rfl⟩
  obtain ⟨cj, hcj_lt, hcj_eq⟩ := List.getElem_of_mem hrc'
  dsimp only [ratchetStateOf] at hch hcj_lt hcj_eq
  by_cases hci_eq : cj = ci
  · subst hci_eq
    simp only [List.getElem_set_self hcj_lt] at hcj_eq; subst hcj_eq
    have hmk_old := mem_of_mem_eraseIdx ch.messageKeys pos mk hmk
    obtain ⟨j, hj_lt, hj_eq⟩ := List.getElem_of_mem hmk
    have hpos_lt := (List.getElem?_eq_some_iff.mp hpos).1
    have hpos_eq := (List.getElem?_eq_some_iff.mp hpos).2
    have hne_bv : mk.counter ≠ counter := by
      intro heq
      rw [List.getElem_eraseIdx] at hj_eq
      split at hj_eq
      · rename_i hlt
        have := (List.Nodup.getElem_inj_iff (hMksNodup ch hchMem)).mp
          (by simp [hj_eq, hpos_eq, heq, hCnt] :
            (ch.messageKeys.map MessageKeyGenerator.counter)[j]'(by simpa using by omega) =
            (ch.messageKeys.map MessageKeyGenerator.counter)[pos]'(by simpa using hpos_lt))
        omega
      · rename_i hge
        have hlt2 : j + 1 < ch.messageKeys.length := by
          rw [List.length_eraseIdx_of_lt hpos_lt] at hj_lt; omega
        have := (List.Nodup.getElem_inj_iff (hMksNodup ch hchMem)).mp
          (by simp [hj_eq, hpos_eq, heq, hCnt] :
            (ch.messageKeys.map MessageKeyGenerator.counter)[j + 1]'(by simpa using hlt2) =
            (ch.messageKeys.map MessageKeyGenerator.counter)[pos]'(by simpa using hpos_lt))
        omega
    refine ⟨receiverChainToChainRec ch, List.mem_map_of_mem hchMem, rfl,
      List.mem_map_of_mem hmk_old, Or.inl fun h => hne_bv (congrArg UInt32.toBitVec h)⟩
  · rw [List.length_set] at hcj_lt
    rw [List.getElem_set_ne (Ne.symm hci_eq)] at hcj_eq
    have hcj_lt' : cj < s.state.receiverChains.length := hcj_lt
    have hci_lt : ci < s.state.receiverChains.length := (List.getElem?_eq_some_iff.mp hch).1
    have hci_eq' := (List.getElem?_eq_some_iff.mp hch).2
    have hsrk_ne : rc'.senderRatchetKey ≠ pk := fun heq => hci_eq <|
      (List.Nodup.getElem_inj_iff hSrkNodup).mp
        (by simp [hcj_eq, hci_eq', heq, hsrk] :
          (s.state.receiverChains.map ReceiverChain.senderRatchetKey)[cj]'(by simpa using hcj_lt') =
          (s.state.receiverChains.map ReceiverChain.senderRatchetKey)[ci]'(by simpa using hci_lt))
    refine ⟨receiverChainToChainRec rc', List.mem_map_of_mem (hcj_eq ▸ List.getElem_mem hcj_lt'),
      rfl, List.mem_map_of_mem hmk, Or.inr fun hEq => hsrk_ne (publicKey_serialize_inj hEq)⟩

end Proofs.libsignal.RngG.CliPure.R3
