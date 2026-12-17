/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalSignalMessage

set_option autoImplicit false

/-!
# Untrusted Spec Definitions for `protoSignalCodec` Round-Trip

**Checked by Lean.** Pure loop-invariant (`LoopsTo`) and field-length-bound (`LengthsFit`)
definitions for `protoSignalCodec` (`LibsignalSignalMessage.lean`), shared with `Symbolic/` and
`Computational/` without exposing proof-internal imports.
-/

public section

namespace CryptoVerification.LibsignalProtoCodec

open CryptoGames.LibsignalSession

/-- `decodeLoop` reaches `r` from `m` on `bs` with any fuel that covers the input. -/
@[expose] def LoopsTo (m : ProtoSignalMessage) (bs : List (BitVec 8)) (r : ProtoSignalMessage) : Prop :=
  ∀ n, bs.length ≤ n → decodeLoop n m bs = some r

/-- Every `bytes` field of `m` has length strictly less than `2^64`. -/
@[expose] def LengthsFit (m : ProtoSignalMessage) : Prop :=
  ∀ v, m.ratchetKey = some v ∨ m.ciphertext = some v ∨ m.pqRatchet = some v ∨ m.addresses = some v →
    v.length < 2 ^ 64

end CryptoVerification.LibsignalProtoCodec
