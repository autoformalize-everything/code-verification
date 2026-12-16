/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalE2E.PqxdhSessionModel

/-!
# Signal Message MAC Length Helper (`SessionDecode`)

Pure `LibsignalBinary`-only lemma establishing `(computeMac F s r macKey msg).length = macLength`.
-/

@[expose] public section

set_option autoImplicit false

namespace BugInjection.Proofs.Computational.Tier1a.SessionDecode

open CryptoGames
open CryptoGames.LibsignalSession (IdentityKey ShaCompress computeMac macIds macLength)
open CryptoVerification.E2E (Bytes)

theorem computeMac_length (F : ShaCompress) (s r : IdentityKey)
    (macKey : BitVec 256) (msg : Bytes) :
    (computeMac F s r macKey msg).length = macLength := by
  unfold computeMac HMAC.hmacSha256Trunc8 macLength
  have hlen : (HMAC.hmacWith F (HMAC.keyToBytes32 macKey)
      ((macIds s r).toList ++ msg)).length = 32 := by
    unfold HMAC.hmacWith HMAC.sha256With; simp [HMAC.toBEBytes]
  rw [List.length_take, hlen]; rfl

end BugInjection.Proofs.Computational.Tier1a.SessionDecode
