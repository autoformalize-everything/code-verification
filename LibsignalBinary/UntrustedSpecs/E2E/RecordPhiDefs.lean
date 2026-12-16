/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSessionApi
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSessionSM

/-!
# Untrusted Spec Definitions for Record `afterRecv` Bookkeeping

**Checked by Lean.** Pure proof-side definitions (`Bytes`, `GhostState.afterRecv`) extracted from
`LibsignalBinary/Proofs/E2E/Record/Support/Phi.lean`.
-/

public section

set_option autoImplicit false

namespace CryptoVerification.E2E.Record

open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi

abbrev Bytes := List (BitVec 8)

/-- Post-receive `GhostState` bookkeeping (`Params.receive` success branch): returns the updated
`GhostState`, chain epoch (`epoch + 1` on a new ratchet key), evicted receiver-chain epochs, and
message index `counter + 1`. -/
@[expose] def _root_.CryptoGames.LibsignalSession.GhostState.afterRecv {PQ : Type} (g : GhostState PQ)
    (rk : PublicKey) (counter : BitVec 32) (s : SessionState PQ) (m : Bytes) :
    GhostState PQ × ℕ × ℕ × Bytes :=
  let idx := g.session.receiverChains.findIdx? (·.senderRatchetKey == rk)
  let (t, epochs, cur) := match idx with
    | some i => (g.chainEpochs.getD i 0, g.chainEpochs, g.epoch)
    | none => (g.epoch + 1, g.chainEpochs ++ [g.epoch + 1], g.epoch + 1)
  let epochs := epochs.drop (epochs.length - s.receiverChains.length)
  ({ g with session := s, epoch := cur, chainEpochs := epochs }, t, counter.toNat + 1, m)

end CryptoVerification.E2E.Record
