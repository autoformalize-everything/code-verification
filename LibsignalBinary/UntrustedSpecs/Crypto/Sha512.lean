/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Mathlib.Data.Vector.Defs
public import LibsignalBinary.Specifications.CryptoGames.Hash.Sha512
import LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Sha512Ref

/-!
# SHA-512 Reference Interface

**Checked by Lean.** Untrusted public specification interface re-exporting `CryptoGames.SHA512`
from `LibsignalBinary.Specifications.CryptoGames.Hash.Sha512` together with block-compression
helper lemmas proved in `LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Sha512Ref`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.UntrustedSpecs.Crypto.Sha512

export CryptoGames.SHA512 (sha512K beU64OfBytes sha512SmallSigma0 sha512SmallSigma1 sha512BigSigma0)
export CryptoGames.SHA512 (sha512BigSigma1 sha512Ch sha512Maj sha512Schedule sha512Round)
export CryptoGames.SHA512 (sha512CompressBlock sha512CompressState)

theorem sha512CompressBlock_length (st : List (BitVec 64)) (block : List (BitVec 8)) :
    (sha512CompressBlock st block).length = 8 :=
  LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Sha512Ref.sha512CompressBlock_length st block

@[simp]
theorem sha512CompressState_toList (st : List.Vector (BitVec 64) 8) (block : List (BitVec 8)) :
    (sha512CompressState st block).toList = sha512CompressBlock st.toList block :=
  LibsignalBinary.Proofs.HookDischarge.CryptoSha512.Sha512Ref.sha512CompressState_toList st block

end LibsignalBinary.UntrustedSpecs.Crypto.Sha512
