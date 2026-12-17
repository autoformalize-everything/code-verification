/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.UntrustedSpecs.E2E.RecordPhiDefs
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSessionApi
public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSessionSM
import LibsignalBinary.Proofs.E2E.Record.Support.Phi

/-!
# Untrusted Spec Theorems for Record `afterRecv` Bookkeeping

**Checked by Lean.** Exposes `receive_eq_afterRecv` from
`LibsignalBinary.Proofs.E2E.Record.Support.Phi` over a pure public import closure.
-/

public section

set_option autoImplicit false

namespace LibsignalBinary.UntrustedSpecs.E2E.RecordPhi

open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification.E2E.Record (Bytes)

/-- `Params.receive` unfolds to `GhostState.afterRecv` on `SignalMessage.tryFrom` and
`SessionState.tryDecryptFromRecord`. -/
theorem receive_eq_afterRecv {PQ PQC : Type} [Inhabited PQ] (P : Params PQ PQC)
    (g : GhostState PQ) (c : Bytes) (rc : BitVec 256) :
    P.receive g c rc =
      match SignalMessage.tryFrom P.codec c with
      | .error _ => none
      | .ok msg =>
        match SessionState.tryDecryptFromRecord P.C P.spqr (P.expectedAddrs g.party) msg .whisper
            rc g.session with
        | (.error _, _) => none
        | (.ok m, s) => some (g.afterRecv msg.senderRatchetKey msg.counter s m) :=
  CryptoVerification.E2E.Record.receive_eq_afterRecv P g c rc

end LibsignalBinary.UntrustedSpecs.E2E.RecordPhi
