/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.AEAD.Aes256
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSession
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip

/-!
# AES-256 and AES-256-CBC Roundtrip Interface

**Checked by Lean.** Untrusted public specification interface exposing the FIPS 197 AES-256 block
inversion and PKCS#7-padded AES-256-CBC roundtrip theorems proved in
`LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.UntrustedSpecs.Crypto.Aes256

open CryptoGames.AES256 (aes256Enc aes256Dec)
open CryptoGames.CBC (AesKey Block)
open CryptoGames.LibsignalSession (aesCbcEncrypt aesCbcDecrypt)

/-- `aes256Dec k` inverts `aes256Enc k` on all 256-bit keys and 128-bit blocks. -/
@[simp]
theorem aes256Dec_aes256Enc (k : AesKey) (b : Block) :
    aes256Dec k (aes256Enc k b) = b :=
  LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip.aes256Dec_aes256Enc k b

/-- `aes256Enc k` inverts `aes256Dec k` on all 256-bit keys and 128-bit blocks. -/
@[simp]
theorem aes256Enc_aes256Dec (k : AesKey) (b : Block) :
    aes256Enc k (aes256Dec k b) = b :=
  LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip.aes256Enc_aes256Dec k b

/-- `aesCbcDecrypt aes256Dec` recovers every plaintext encrypted by `aesCbcEncrypt aes256Enc`. -/
theorem aesCbcDecrypt_aes256Enc (key : AesKey) (iv : Block) (ptext : List (BitVec 8)) :
    aesCbcDecrypt aes256Dec key iv (aesCbcEncrypt aes256Enc key iv ptext) = some ptext :=
  LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip.aesCbcDecrypt_aes256Enc
    key iv ptext

/-- Whenever `aesCbcDecrypt aes256Dec` accepts `ctext` with output `ptext`, re-encrypting `ptext`
under `(key, iv)` with `aesCbcEncrypt aes256Enc` yields `ctext`. -/
theorem aesCbcEncrypt_of_aesCbcDecrypt {key : AesKey} {iv : Block}
    {ctext ptext : List (BitVec 8)}
    (hdec : aesCbcDecrypt aes256Dec key iv ctext = some ptext) :
    aesCbcEncrypt aes256Enc key iv ptext = ctext :=
  LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip.aesCbcEncrypt_of_aesCbcDecrypt hdec

end LibsignalBinary.UntrustedSpecs.Crypto.Aes256
