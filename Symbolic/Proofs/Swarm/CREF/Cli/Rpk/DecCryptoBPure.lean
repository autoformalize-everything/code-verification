/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.SR.SendSpecWPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.RngG.R3ModelInv -- proof-setup: allow-public-import

/-!
# Success Inversions for Monadic Session Decrypt

Proves `.ok` inversion lemmas for `tryDecryptWithStateW`, `TripleRatchet.decryptW`,
`ensureReceiverChain`, `dhRatchetStep`, and `consumeMessageKey`, delegating to `RngG.R3`.
-/

public section

set_option autoImplicit false

namespace Proofs.libsignal.RngG.CliPure.DecCrypto

open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoGames CryptoGames.CBC CryptoGames.HMAC CryptoGames.HKDF
open CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open DY.Libsignal.Refinement (aesCbcDecryptSymbol)
open Proofs.libsignal.SR (AesW interpW)

theorem verifyMacWithAddresses_eq_true_iff (F : ShaCompress) (m : SignalMessage)
    (expected : Option (List (BitVec 8))) (sender receiver : IdentityKey) (macKey : BitVec 256) :
    m.verifyMacWithAddresses F expected sender receiver macKey = true ↔
      m.verifyMac F sender receiver macKey = true ∧
      CryptoGames.LibsignalAead.addressCheckPasses m.addresses expected = true := by
  simp [SignalMessage.verifyMacWithAddresses]

export Proofs.libsignal.RngG.R3 (tryDecryptWithStateW_ok_inv tripleRatchet_decryptW_ok_inv
  ensureReceiverChain_ok_inv dhRatchetStep_ok_inv consumeMessageKey_ok_inv
  rootCreateChain_ok_index_eq_zero dhRatchetStep_ok_index_eq_zero)

abbrev tryDecryptWithStateW_interpW_ok_inv {PQ PQC : Type} [Inhabited PQ]
    {C : Crypto} {interpretation : ExternInterpretation} {spqr : Spqr PQ PQC} :=
  @Proofs.libsignal.RngG.R3.tryDecryptWithStateW_ok_inv PQ PQC _ C (interpW interpretation) spqr

abbrev tripleRatchet_decryptW_interpW_ok_inv {PQ PQC : Type}
    {C : Crypto} {interpretation : ExternInterpretation} {spqr : Spqr PQ PQC} :=
  @Proofs.libsignal.RngG.R3.tripleRatchet_decryptW_ok_inv PQ PQC C (interpW interpretation) spqr

end Proofs.libsignal.RngG.CliPure.DecCrypto
