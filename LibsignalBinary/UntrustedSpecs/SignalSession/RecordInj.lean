/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalE2E.State
import LibsignalBinary.Proofs.SignalSession.SM.RecordInj.Primitives

/-!
# Protobuf Varint, Key, & Public-Key Injectivity Primitives

**Checked by Lean.** Public theorem facade for
`LibsignalBinary.Proofs.SignalSession.SM.RecordInj.Primitives`.
-/

public section

set_option autoImplicit false

namespace LibsignalBinary.UntrustedSpecs.SignalSession

open CryptoGames.LibsignalSession (PublicKey)
open CryptoVerification.LibsignalProtoCodec (WireType encodeKey encodeVarint)

theorem encodeVarint_append_inj {v₁ v₂ : BitVec 64} {r₁ r₂ : List (BitVec 8)}
    (h : encodeVarint v₁ ++ r₁ = encodeVarint v₂ ++ r₂) :
    v₁ = v₂ ∧ r₁ = r₂ :=
  CryptoVerification.SignalSession.SM.RecordInj.encodeVarint_append_inj h

theorem uint32_setWidth64_inj {v₁ v₂ : BitVec 32}
    (h : v₁.setWidth 64 = v₂.setWidth 64) : v₁ = v₂ :=
  CryptoVerification.SignalSession.SM.RecordInj.uint32_setWidth64_inj h

theorem encodeKey_append_inj {tag : ℕ} {wt : WireType} {r₁ r₂ : List (BitVec 8)}
    (h : encodeKey tag wt ++ r₁ = encodeKey tag wt ++ r₂) :
    r₁ = r₂ :=
  CryptoVerification.SignalSession.SM.RecordInj.encodeKey_append_inj h

theorem publicKey_serialize_inj {k₁ k₂ : PublicKey}
    (h : k₁.serialize = k₂.serialize) : k₁ = k₂ :=
  CryptoVerification.SignalSession.SM.RecordInj.publicKey_serialize_inj h

end LibsignalBinary.UntrustedSpecs.SignalSession
