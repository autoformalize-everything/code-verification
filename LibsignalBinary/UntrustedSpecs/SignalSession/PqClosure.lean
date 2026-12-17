/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.UntrustedSpecs.SignalSession.PqSessionDefs
public import LibsignalBinary.Specifications.SignalSession.PksmParse
public import LibsignalBinary.Specifications.SignalSession.SmDir
import LibsignalBinary.Proofs.SignalSession.PqClosure
import LibsignalBinary.Proofs.SignalSession.Closure.Promote
import LibsignalBinary.Proofs.SignalSession.Closure.Version
import LibsignalBinary.Proofs.SignalSession.Cli.Run.Proofs.PksmTryFrom.Model

/-!
# PQXDH Domain Closure, Promotion, Version Preservation, & `PksmParse` Theorems

**Checked by Lean.** Public theorem facade for `PqClosure`, `Closure.Promote`, `Closure.Version`,
and `Cli.Run.Proofs.PksmTryFrom.Model`.
-/

public section

set_option autoImplicit false

namespace LibsignalBinary.UntrustedSpecs.SignalSession

open CryptoGames.LibsignalSession (
  Crypto GhostState MessageType SessionState SignalMessage SignalMessageProtoCodec Spqr
)
open CryptoVerification.E2E (
  Bytes LocalIdentity PEParams ReachablePqxdhSession RecordExtras UnreachedPqxdhPrimitives
  encodeRecordUnderExtras pqxdhSessionParams pqxdhSpqrSession
)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.SignalSession (
  PqParty PqStep PqxdhPartyInSpecDomain fileCapBytes lastResortUses
)

export CryptoVerification.SignalSession (
  emptyProto mergeProtoField decodeProtoLoop decodeProto kyberOk kyberPayloadOf pksmParse
)

/-! ## Domain Closure (`PqClosure` & `Closure.Promote`) -/

/-- An accepted `PqStep` transition increases `lastResortUses` by at most `1` when
`st.kyberLastResort` has distinct pre-key IDs. -/
theorem pqStep_lastResortUses_le (X : UnreachedPqxdhPrimitives) (W : PEParams) (st st' : PqParty)
    (hnd : (st.kyberLastResort.map (·.1)).Nodup) (h : PqStep X W st st') :
    lastResortUses st' ≤ lastResortUses st + 1 :=
  CryptoVerification.SignalSession.pqStep_lastResortUses_le X W st st' hnd h

/-- Pre-key promotion preserves `ReachablePqxdhSession`: if `.preKey` decryption succeeds on a
reachable session of encoded length `< 2^31`, the resulting session matches a reachable state. -/
theorem reachPq_promote (W : PEParams) (me : LocalIdentity) (x : RecordExtras) (g : GhostState Bytes)
    (c : List (BitVec 8)) (msg : SignalMessage) (rc : BitVec 256) (pt : List (BitVec 8))
    (s : SessionState Bytes)
    (hR : ReachablePqxdhSession W me x g)
    (hlen : (encodeRecordUnderExtras (fun _ => x) g).length < 2 ^ 31)
    (hc : SignalMessage.tryFrom protoSignalCodec c = .ok msg)
    (hd : SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W)
      ((pqxdhSessionParams W).expectedAddrs g.party) msg .preKey rc g.session = (.ok pt, s)) :
    ∃ g₁ : GhostState Bytes, ReachablePqxdhSession W me x g₁ ∧ g₁.party = g.party ∧ g₁.session = s :=
  CryptoVerification.SignalSession.reachPq_promote W me x g c msg rc pt s hR hlen hc hd

/-- Direct promotion theorem from `Closure.Promote`. -/
theorem reachPq_promote_proof (W : PEParams) (me : LocalIdentity) (x : RecordExtras)
    (g : GhostState Bytes) (c : List (BitVec 8)) (msg : SignalMessage) (rc : BitVec 256)
    (pt : List (BitVec 8)) (s : SessionState Bytes)
    (hR : ReachablePqxdhSession W me x g)
    (hlen : (encodeRecordUnderExtras (fun _ => x) g).length < 2 ^ 31)
    (hc : SignalMessage.tryFrom protoSignalCodec c = .ok msg)
    (hd : SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W)
      ((pqxdhSessionParams W).expectedAddrs g.party) msg .preKey rc g.session = (.ok pt, s)) :
    ∃ g₁ : GhostState Bytes, ReachablePqxdhSession W me x g₁ ∧ g₁.party = g.party ∧ g₁.session = s :=
  CryptoVerification.SignalSession.Closure.Promote.reachPq_promote_proof
    W me x g c msg rc pt s hR hlen hc hd

/-- `PqxdhPartyInSpecDomain W` is closed under accepted `PqStep` transitions whenever
`lastResortUses st' < 2 ^ 25` and any stored session encodes to at most `fileCapBytes` bytes. -/
theorem wfPq_step (X : UnreachedPqxdhPrimitives) (W : PEParams) (st st' : PqParty)
    (hwf : PqxdhPartyInSpecDomain W st) (h : PqStep X W st st')
    (hlr : lastResortUses st' < 2 ^ 25)
    (hrec : ∀ x g, st'.session = some (x, g) →
      (encodeRecordUnderExtras (fun _ => x) g).length ≤ fileCapBytes) :
    PqxdhPartyInSpecDomain W st' :=
  CryptoVerification.SignalSession.wfPq_step X W st st' hwf h hlr hrec

/-! ## Version & Remote Identity Preservation (`Closure.Version`) -/

theorem tryDecryptFromRecord_sessionVersion_remoteIdentity {PQ PQC : Type} [Inhabited PQ]
    (C : Crypto) (spqr : Spqr PQ PQC) (expected : Option Bytes) (m : SignalMessage)
    (msgType : MessageType) (coins : BitVec 256) (record : SessionState PQ) :
    (SessionState.tryDecryptFromRecord C spqr expected m msgType coins record).2.sessionVersion =
      record.sessionVersion ∧
    (SessionState.tryDecryptFromRecord C spqr expected m msgType coins record).2.remoteIdentity =
      record.remoteIdentity :=
  CryptoVerification.SignalSession.Closure.Version.tryDecryptFromRecord_sessionVersion_remoteIdentity
    C spqr expected m msgType coins record

theorem tryDecryptFromRecord_remoteIdentity {PQ PQC : Type} [Inhabited PQ]
    (C : Crypto) (spqr : Spqr PQ PQC) (expected : Option Bytes) (m : SignalMessage)
    (msgType : MessageType) (coins : BitVec 256) (record : SessionState PQ) :
    (SessionState.tryDecryptFromRecord C spqr expected m msgType coins record).2.remoteIdentity =
      record.remoteIdentity :=
  CryptoVerification.SignalSession.Closure.Version.tryDecryptFromRecord_remoteIdentity
    C spqr expected m msgType coins record

/-! ## `SignalMessage.tryFrom` Serialized Bytes (`PksmTryFrom.Model`) -/

theorem tryFrom_serialized {codec : SignalMessageProtoCodec} {bs : List (BitVec 8)}
    {i : SignalMessage} (hi : SignalMessage.tryFrom codec bs = .ok i) : i.serialized = bs :=
  CryptoVerification.SignalSession.Cli.RunProofs.Pksm.tryFrom_serialized hi

end LibsignalBinary.UntrustedSpecs.SignalSession
