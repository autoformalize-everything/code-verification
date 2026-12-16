/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.UntrustedSpecs.Wire.TripleRatchetDefs
public import Symbolic.Proofs.SR.ModelW -- proof-setup: allow-public-import
import LibsignalBinary.UntrustedSpecs.Wire.TripleRatchet
import Symbolic.Proofs.SpecLemmas.CliPureBytes
import Symbolic.Proofs.RngG.R3ModelInv

/-!
# State invariants preserved by `SessionState.tryDecryptFromRecordW`

Establishes preservation of `SessRepr`, 32-byte message-key seed lengths, receiver-chain count
bounds, and empty SPQR state across a successful `SessionState.tryDecryptFromRecordW` call
(`tryDecryptFromRecordW_ok_state_props`).
-/

public section

set_option autoImplicit false

namespace Proofs.libsignal.RngG.R3

open CryptoVerification.E2E.Reach
open CryptoVerification.LibsignalTripleRatchet (SeedsLen32)
open CryptoVerification.LibsignalTripleRatchet.Seeds (RatchetSeedsLen32)
open LibsignalBinary.UntrustedSpecs.Wire.TripleRatchet (
  consumeMessageKey_preserves ensureReceiverChain_preserves
)
open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open Proofs.libsignal.SR

/-- Session-state invariant bounding skipped message keys by `maxMessageKeys` per receiver chain
and requiring a clamped sender ratchet private key. -/
@[expose] def SessRepr {PQ : Type} (st : SessionState PQ) : Prop :=
  (∀ c ∈ st.receiverChains, c.messageKeys.length ≤ maxMessageKeys) ∧ (∀ sc, st.senderChain = some sc →
      Ratchet.clampScalar sc.ratchetKey.privateKey.bytes = sc.ratchetKey.privateKey.bytes)

/-- Structural equalities and invariant preservation across a successful
`SessionState.tryDecryptFromRecordW`. -/
theorem tryDecryptFromRecordW_ok_state_props {PQC : Type}
    {C : Crypto} {W : AesW} {spqr : Spqr (List (BitVec 8)) PQC}
    {expected : Option (List (BitVec 8))} {msg : SignalMessage} {msgType : MessageType}
    {coins : BitVec 256} {st st' : SessionState (List (BitVec 8))} {pt : List (BitVec 8)}
    (hok : SessionState.tryDecryptFromRecordW C W spqr expected msg msgType coins st = (.ok pt, st')) :
    st'.localIdentity = st.localIdentity ∧
    st'.remoteIdentity = st.remoteIdentity ∧
    st'.pendingPreKey = false ∧
    (SeedsLen32 st → SeedsLen32 st') ∧
    (st.receiverChains.length < 2 ^ 32 → st'.receiverChains.length < 2 ^ 32) ∧
    (st.receiverChains.length ≤ maxReceiverChains → st'.receiverChains.length ≤ maxReceiverChains) ∧
    (SessRepr st → SessRepr st') ∧
    (st.pqRatchetState = [] → (∀ m st'' k, spqr.recv [] m = .ok (st'', k) → st'' = []) →
      st'.pqRatchetState = []) := by
  obtain ⟨_, hWithState⟩ := tryDecryptFromRecordW_ok_inv hok
  obtain ⟨_, tr_out, _, hTr, hSt'⟩ := tryDecryptWithStateW_ok_inv hWithState
  obtain ⟨ck, r1, r2, _, newPqrState, pqrKey, hens, hcmk, hspqr, _, _, hTrOut⟩ :=
    tripleRatchet_decryptW_ok_inv hTr
  change Mut.exec (RatchetState.ensureReceiverChain C msg.senderRatchetKey coins) (ratchetStateOf st) =
    (.ok ck, r1) at hens
  rw [hSt', hTrOut]; dsimp only
  have hlen2 : r2.receiverChains.length = r1.receiverChains.length := by
    simpa [hcmk] using consumeMessageKey_receiverChains_length C.F msg.senderRatchetKey ck msg.counter msgType r1
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro hSeeds
    have h1 : RatchetSeedsLen32 r1 := by
      simpa [hens] using ensureReceiverChain_preserves C msg.senderRatchetKey coins (ratchetStateOf st) hSeeds
    simpa [SeedsLen32, RatchetSeedsLen32, hcmk] using
      consumeMessageKey_preserves C.F msg.senderRatchetKey ck msg.counter msgType r1 h1
  · intro hLt
    rcases ensureReceiverChain_ok_inv hens with ⟨_, rfl⟩ | ⟨_, hdh⟩
    · dsimp only [ratchetStateOf] at hlen2; omega
    · obtain ⟨_, _, _, _, _, _, _, rfl⟩ := dhRatchetStep_ok_inv hdh
      have hle := length_evictReceiverChains_le
        ((ratchetStateOf st).receiverChains ++ [⟨msg.senderRatchetKey, some ck, []⟩])
      unfold maxReceiverChains at hle; dsimp only at hlen2; omega
  · intro hLe
    have h1 : r1.receiverChains.length ≤ maxReceiverChains := by
      simpa [hens] using ensureReceiverChain_receiverChains_le C msg.senderRatchetKey coins (ratchetStateOf st) hLe
    omega
  · intro hRepr
    have h1 : RatchetRepr r1 := by
      simpa [hens] using ensureReceiverChain_ratchetRepr C msg.senderRatchetKey coins (ratchetStateOf st) hRepr
    simpa [SessRepr, RatchetRepr, hcmk] using
      consumeMessageKey_ratchetRepr C.F msg.senderRatchetKey ck msg.counter msgType r1 h1
  · intro hPq0 hPqRecv; rw [hPq0] at hspqr; exact hPqRecv msg.pqRatchet newPqrState pqrKey hspqr

end Proofs.libsignal.RngG.R3
