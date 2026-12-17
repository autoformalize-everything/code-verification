/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.AEAD.CBCDefs
public import LibsignalBinary.Specifications.CryptoGames.AEAD.EffSalt
public import LibsignalBinary.Specifications.CryptoGames.AEAD.HMACDefs
public import Mathlib.Data.Vector.Basic
import LibsignalBinary.Proofs.SpecLemmas.HKDFProofDefs

/-!
# HKDF Helper Lemmas Interface

**Checked by Lean.** Untrusted public specification interface exposing the HKDF salt-padding
and `fit32` lemmas proved in `LibsignalBinary.Proofs.SpecLemmas.HKDFProofDefs`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.UntrustedSpecs.Crypto.Hkdf

open CryptoGames (fit32)
open CryptoGames.HMAC (ShaState hmacWith)

/-- `fit32 s` zero-pads lists of length at most `32` to `32` elements. -/
theorem fit32_toList_of_length_le {α : Type} [OfNat α 0] {s : List α} (h : s.length ≤ 32) :
    (fit32 s).toList = s ++ List.replicate (32 - s.length) 0 :=
  LibsignalBinary.Proofs.SpecLemmas.HKDFProofDefs.fit32_toList_of_length_le h

/-- HMAC zero-pads a key of at most 64 bytes, so appending zeros below 64 bytes is invisible. -/
theorem hmacWith_append_zeros (F : ShaState → List (BitVec 8) → ShaState) (k m : List (BitVec 8))
    (n : ℕ) (h : k.length + n ≤ 64) : hmacWith F (k ++ List.replicate n 0) m = hmacWith F k m :=
  LibsignalBinary.Proofs.SpecLemmas.HKDFProofDefs.hmacWith_append_zeros F k m n h

end LibsignalBinary.UntrustedSpecs.Crypto.Hkdf
