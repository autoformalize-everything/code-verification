/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.LibsignalSpqrV1.Init
import LibsignalBinary.Proofs.E2E.V1.SpqrV1FactsPure

/-!
# Untrusted Spec Theorems for Pure SPQR V1 Send-Message Bounds

**Checked by Lean.** Machine-free bounds on serialized SPQR V1 messages delegated to
`LibsignalBinary.Proofs.E2E.V1.SpqrV1FactsPure`.
-/

public section

set_option autoImplicit false

namespace LibsignalBinary.UntrustedSpecs.E2E.SpqrV1Facts

open CryptoGames.LibsignalSession (ShaCompress)
open CryptoGames.HKDF (Salt)
open CryptoVerification.LibsignalSpqrV1

/-- Every message of a successful `sendAfterStates` is `D.msgSerialize msg index` for some index. -/
theorem sendAfterStates_msg_eq (D : SpqrApiDeps) (hkdf : HkdfFn)
    (statePb : PqRatchetStatePB D.V1StatePB) (msg : D.MessageV1) (key : Option EpochSecret)
    (state : D.States) {s : Send} (h : sendAfterStates D hkdf statePb msg key state = .ok s) :
    ∃ index, s.msg = D.msgSerialize msg index :=
  CryptoVerification.E2E.V1.sendAfterStates_msg_eq D hkdf statePb msg key state h

/-- Every PQ ratchet message returned by `(spqrV1 F K).send` has length at most 64 bytes. -/
theorem spqrV1Send_msg_len_le (F : ShaCompress) (K : MlKem) (st tape : List (BitVec 8))
    (st' : List (BitVec 8)) (salt : Salt) (pm : List (BitVec 8))
    (h : (spqrV1 F K).send st tape = some (st', salt, pm)) : pm.length ≤ 64 :=
  CryptoVerification.E2E.V1.spqrV1Send_msg_len_le F K st tape st' salt pm h

end LibsignalBinary.UntrustedSpecs.E2E.SpqrV1Facts
