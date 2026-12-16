/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Specifications.Refinement.CliAddresses
public import LibsignalBinary.Specifications.RecordCodecs.Proto

/-!
**Checked by Lean.** Legacy `FromInit` specification moved out of `Symbolic/Specifications/`.

# Initial CLI Directories

Initial filesystem directory snapshots (`initDirs`) provisioned for Alice and Bob before any
`signal-session` CLI invocation in the legacy `FromInit` refinement statement, encoding the setup
keys and registration IDs of `ProtocolSetup` with no pre-existing session files. Protocol-address
helpers and `DirectorySnapshot` live in `CliAddresses.lean` (free of `RecordCodecs/Proto.lean`).
-/

public section

set_option autoImplicit false

namespace DY.Libsignal.Composed.Refinement.Cli

open DY DY.Comparse
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.Composed.Refinement
open CryptoVerification.SignalSession
  (filesOf addressFile identityKeyPairFile registrationIdFile identityFile signedPreKeyFile
   oneTimePreKeyFile lastResortKyberPreKeyFile baseKeysFile le32)
open CryptoVerification.RecordCodecs (IdentityKeyPairStructure SignedPreKeyRecordStructure
  PreKeyRecordStructure)

@[expose] def idSecret (r : ProtocolSetup) (p : Participant) : HwBytes :=
  if p = r.alice then r.ikASecBytes else r.ikBSecBytes

@[expose] def peerIdSecret (r : ProtocolSetup) (p : Participant) : HwBytes :=
  if p = r.alice then r.ikBSecBytes else r.ikASecBytes

@[expose] def regIdOf (r : ProtocolSetup) (p : Participant) : BitVec 32 := if p = r.alice then r.regIdA else r.regIdB

/-- Files provisioned for both Alice and Bob: `address`, `identity-key-pair`, `registration-id`,
and pinned `identities/<peer>`. -/
@[expose] def commonFiles (interp : ExternInterpretation) (r : ProtocolSetup) (p : Participant) :
    List (String × HwBytes) :=
  [(addressFile, textBytes (addrOf r p).text), (identityKeyPairFile,
     IdentityKeyPairStructure.encode ⟨ecKey (pubBytes interp (idSecret r p)), idSecret r p⟩),
   (registrationIdFile, le32 (regIdOf r p)),
   (identityFile (peerNameOf r p), ecKey (pubBytes interp (peerIdSecret r p)))]

/-- Bob's pre-key files: signed pre-key, last-resort Kyber pre-key with empty `.base-keys`, and
optional one-time pre-key when `r.withOpk` holds. -/
@[expose] def bobPreKeyFiles (interp : ExternInterpretation) (r : ProtocolSetup) : List (String × HwBytes) :=
  [(signedPreKeyFile r.spkId, SignedPreKeyRecordStructure.encode
      ⟨r.spkId, ecKey (pubBytes interp r.spkSecBytes), r.spkSecBytes, r.opaqueBytes r.spkSigTerm, 0⟩),
   (lastResortKyberPreKeyFile r.kpkId, SignedPreKeyRecordStructure.encode
      ⟨r.kpkId, kyberKey (r.opaqueBytes r.pqpkPubTerm), kyberKey (r.kyberSecB.drop 1),
        r.opaqueBytes r.pqpkSigTerm, 0⟩),
   (baseKeysFile r.kpkId, [])] ++
  (if r.withOpk then
    [(oneTimePreKeyFile r.opkId, PreKeyRecordStructure.encode
      ⟨r.opkId, ecKey (pubBytes interp r.opkSecBytes), r.opkSecBytes⟩)]
   else [])

/-- Initial directory snapshot for each participant (`commonFiles` for Alice, `commonFiles ++
bobPreKeyFiles` for Bob, empty otherwise). -/
@[expose] def initDirs (interp : ExternInterpretation) (r : ProtocolSetup) (p : Participant) : DirectorySnapshot :=
  if p = r.alice then filesOf (commonFiles interp r p)
  else if p = r.bob then filesOf (commonFiles interp r p ++ bobPreKeyFiles interp r)
  else fun _ => none

end DY.Libsignal.Composed.Refinement.Cli
