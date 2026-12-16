/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.UntrustedSpecs.Wire.TripleRatchetDefs
import LibsignalBinary.Proofs.TripleRatchet.Seeds.Model
import LibsignalBinary.Proofs.Protocol.TripleRatchet4

set_option autoImplicit false

/-!
# Public Untrusted-Spec Theorems for Triple Ratchet Seeds & Key Conversion

**Checked by Lean.** Public theorem interface for `SeedsLen32` preservation
(`tryDecryptFromRecord_preserves`, backed privately by `LibsignalBinary.Proofs.TripleRatchet.Seeds.Model`)
and 32-byte key-conversion round-trips (`bytesToKey32_keyToBytes32`, `keyToBytes32_bytesToKey32`,
backed privately by `LibsignalBinary.Proofs.Protocol.TripleRatchet4`).
-/

public section

namespace LibsignalBinary.UntrustedSpecs.Wire.TripleRatchet

open CryptoGames CryptoGames.HMAC CryptoGames.HKDF CryptoGames.LibsignalSession
open CryptoVerification.LibsignalTripleRatchet

/-- `tryDecryptFromRecord` preserves `SeedsLen32` across all outcomes (rolling back state on error). -/
theorem tryDecryptFromRecord_preserves {PQ PQC : Type} [Inhabited PQ] (C : Crypto)
    (spqr : Spqr PQ PQC) (expected : Option (List (BitVec 8))) (m : SignalMessage)
    (msgType : MessageType) (coins : BitVec 256) (st : SessionState PQ) (h : SeedsLen32 st) :
    SeedsLen32 (SessionState.tryDecryptFromRecord C spqr expected m msgType coins st).2 :=
  CryptoVerification.LibsignalTripleRatchet.Seeds.tryDecryptFromRecord_preserves
    C spqr expected m msgType coins st h

/-- `RatchetState.ensureReceiverChain` preserves `Seeds.RatchetSeedsLen32`. -/
theorem ensureReceiverChain_preserves (C : Crypto) (their : PublicKey) (coins : BitVec 256)
    (r : RatchetState) (hr : Seeds.RatchetSeedsLen32 r) :
    Seeds.RatchetSeedsLen32 (Mut.exec (RatchetState.ensureReceiverChain C their coins) r).2 :=
  CryptoVerification.LibsignalTripleRatchet.Seeds.ensureReceiverChain_preserves
    C their coins r hr

/-- `RatchetState.consumeMessageKey` preserves `Seeds.RatchetSeedsLen32`. -/
theorem consumeMessageKey_preserves (F : ShaCompress) (their : PublicKey)
    (chainKey : ChainKey) (counter : BitVec 32) (msgType : MessageType)
    (r : RatchetState) (hr : Seeds.RatchetSeedsLen32 r) :
    Seeds.RatchetSeedsLen32
      (Mut.exec (RatchetState.consumeMessageKey F their chainKey counter msgType) r).2 :=
  CryptoVerification.LibsignalTripleRatchet.Seeds.consumeMessageKey_preserves
    F their chainKey counter msgType r hr

/-- `bytesToKey32` left-inverts `keyToBytes32`. -/
@[simp] theorem bytesToKey32_keyToBytes32 (k : BitVec 256) :
    bytesToKey32 (keyToBytes32 k) = k :=
  LibsignalBinary.Proofs.Protocol.TripleRatchet4.bytesToKey32_keyToBytes32 k

/-- `keyToBytes32` left-inverts `bytesToKey32` on 32-byte lists. -/
theorem keyToBytes32_bytesToKey32 {bs : List (BitVec 8)} (h : bs.length = 32) :
    keyToBytes32 (bytesToKey32 bs) = bs :=
  LibsignalBinary.Proofs.Protocol.TripleRatchet4.keyToBytes32_bytesToKey32 h

end LibsignalBinary.UntrustedSpecs.Wire.TripleRatchet
