/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.UntrustedSpecs.Cli.AddressParamsDefs
import LibsignalBinary.Proofs.Cli.AddressParamDefs

/-!
# Address-Parametric PQXDH CLI Theorems

**Checked by Lean.** Pure public theorem facade for `LibsignalBinary.Proofs.Cli.AddressParamDefs`
(zero `ProofLib`, zero `VerifiedLibraries`, zero `GeneratedLean` in the public signature closure).
-/

public section

set_option autoImplicit false

namespace LibsignalBinary.UntrustedSpecs.Cli

open Arm64 (NAME_MAX)
open Arm64.Process (bytesOfString)
open CryptoGames (Party)
open CryptoGames.LibsignalSession (GhostState MessageType SignalMessage)
open CryptoVerification.E2E (
  LocalIdentity PEParams PreKeyBundleFields PreKeyMessageFields ReachablePqxdhSession RecordExtras
  ResponderPreKeySecrets UnreachedPqxdhPrimitives initiateTapeLen pqxdhSessionParams
  recvPrekeyState serializedPartyAddresses
)
open CryptoVerification.LibsignalTripleRatchetRepr (UuidParser uuidTryParse)
open CryptoVerification.SignalSession (
  Address Cmd Inputs Outcome OutcomeMatchesModelExceptPath PqParty PqxdhPartyInSpecDomain
  encodeDir keygenTapeLen partyAddress pqInitInputs pqInitModel pqInputs pqKeygenExpectedOutcome
  pqRecvInputs pqRecvPrekeyModel pqRecvWhisperModel pqSendInputs pqSendModel pqxdhExpectedOutcome
  pqxdhSessionDecryptModel textBytes
)

theorem validCliAddress_partyAddress (P : Party) : ValidCliAddress (partyAddress P) :=
  LibsignalBinary.Proofs.Cli.AddressParamDefs.validCliAddress_partyAddress P

theorem validAddressPair_partyAddress :
    ValidAddressPair (partyAddress .A) (partyAddress .B) :=
  LibsignalBinary.Proofs.Cli.AddressParamDefs.validAddressPair_partyAddress

theorem addrOfParty_partyAddress (P : Party) :
    addrOfParty (partyAddress .A) (partyAddress .B) P = partyAddress P :=
  LibsignalBinary.Proofs.Cli.AddressParamDefs.addrOfParty_partyAddress P

theorem serializedAddressesFor_partyAddress (uuidParse : UuidParser) (P Q : Party) :
    serializedAddressesFor uuidParse (partyAddress P) (partyAddress Q) =
      serializedPartyAddresses uuidParse P Q :=
  LibsignalBinary.Proofs.Cli.AddressParamDefs.serializedAddressesFor_partyAddress uuidParse P Q

theorem pqxdhSessionParamsFor_partyAddress (W : PEParams) :
    pqxdhSessionParamsFor W (partyAddress .A) (partyAddress .B) = pqxdhSessionParams W :=
  LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhSessionParamsFor_partyAddress W

theorem recvPrekeyStateFor_partyAddress (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (P : Party) (me : LocalIdentity) (k : ResponderPreKeySecrets) (m : PreKeyMessageFields)
    (rc : BitVec 256) :
    recvPrekeyStateFor X W (partyAddress .A) (partyAddress .B) P me k m rc =
      recvPrekeyState X W P me k m rc :=
  LibsignalBinary.Proofs.Cli.AddressParamDefs.recvPrekeyStateFor_partyAddress X W P me k m rc

theorem reachablePqxdhSessionFor_partyAddress_iff {W : PEParams} {me : LocalIdentity}
    {x : RecordExtras} {g : GhostState (List (BitVec 8))} :
    ReachablePqxdhSessionFor W (partyAddress .A) (partyAddress .B) me x g ↔
      ReachablePqxdhSession W me x g :=
  LibsignalBinary.Proofs.Cli.AddressParamDefs.reachablePqxdhSessionFor_partyAddress_iff

theorem encodeDirFor_partyAddress (W : PEParams) (st : PqParty) :
    encodeDirFor W (partyAddress .A) (partyAddress .B) st = encodeDir W st :=
  LibsignalBinary.Proofs.Cli.AddressParamDefs.encodeDirFor_partyAddress W st

theorem pqInputsFor_partyAddress (W : PEParams) (st : PqParty) (cmd : Cmd)
    (extra : List (String × List (BitVec 8))) (coins stdin : List (BitVec 8)) :
    pqInputsFor W (partyAddress .A) (partyAddress .B) st cmd extra coins stdin =
      pqInputs W st cmd extra coins stdin :=
  LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInputsFor_partyAddress W st cmd extra coins stdin

theorem pqInitInputsFor_partyAddress (W : PEParams) (st : PqParty)
    (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) initiateTapeLen) :
    pqInitInputsFor W (partyAddress .A) (partyAddress .B) st b t = pqInitInputs W st b t :=
  LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInitInputsFor_partyAddress W st b t

theorem pqSendInputsFor_partyAddress (W : PEParams) (st : PqParty)
    (m : List (BitVec 8)) (r : List.Vector (BitVec 8) 64) :
    pqSendInputsFor W (partyAddress .A) (partyAddress .B) st m r = pqSendInputs W st m r :=
  LibsignalBinary.Proofs.Cli.AddressParamDefs.pqSendInputsFor_partyAddress W st m r

theorem pqRecvInputsFor_partyAddress (W : PEParams) (st : PqParty)
    (c : List (BitVec 8)) (rc : BitVec 256) :
    pqRecvInputsFor W (partyAddress .A) (partyAddress .B) st c rc = pqRecvInputs W st c rc :=
  LibsignalBinary.Proofs.Cli.AddressParamDefs.pqRecvInputsFor_partyAddress W st c rc

theorem pqxdhExpectedOutcomeFor_partyAddress (W : PEParams) (i : Inputs)
    (r : Option (Option (PqParty × List (BitVec 8)))) :
    pqxdhExpectedOutcomeFor W (partyAddress .A) (partyAddress .B) i r =
      pqxdhExpectedOutcome W i r :=
  LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhExpectedOutcomeFor_partyAddress W i r

theorem outcomeMatchesModelExceptPathFor_partyAddress (W : PEParams) (i : Inputs) (p : String)
    (r : Option (Option (PqParty × List (BitVec 8)))) (o : Outcome) :
    OutcomeMatchesModelExceptPathFor W (partyAddress .A) (partyAddress .B) i p r o ↔
      OutcomeMatchesModelExceptPath W i p r o :=
  LibsignalBinary.Proofs.Cli.AddressParamDefs.outcomeMatchesModelExceptPathFor_partyAddress W i p r o

theorem pqInitModelFor_eq (X : UnreachedPqxdhPrimitives) (W : PEParams) (st : PqParty)
    (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) initiateTapeLen) :
    pqInitModelFor X W st b t = pqInitModel X W st b t :=
  LibsignalBinary.Proofs.Cli.AddressParamDefs.pqInitModelFor_eq X W st b t

theorem pqSendModelFor_partyAddress (W : PEParams) (st : PqParty) (m r : List (BitVec 8)) :
    pqSendModelFor W (partyAddress .A) (partyAddress .B) st m r = pqSendModel W st m r :=
  LibsignalBinary.Proofs.Cli.AddressParamDefs.pqSendModelFor_partyAddress W st m r

theorem pqxdhSessionDecryptModelFor_partyAddress (W : PEParams) (st : PqParty) (x : RecordExtras)
    (g : GhostState (List (BitVec 8))) (msg : SignalMessage) (ty : MessageType) (rc : BitVec 256) :
    pqxdhSessionDecryptModelFor W (partyAddress .A) (partyAddress .B) st x g msg ty rc =
      pqxdhSessionDecryptModel W st x g msg ty rc :=
  LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhSessionDecryptModelFor_partyAddress
    W st x g msg ty rc

theorem pqRecvWhisperModelFor_partyAddress (W : PEParams) (st : PqParty) (c : List (BitVec 8))
    (rc : BitVec 256) :
    pqRecvWhisperModelFor W (partyAddress .A) (partyAddress .B) st c rc =
      pqRecvWhisperModel W st c rc :=
  LibsignalBinary.Proofs.Cli.AddressParamDefs.pqRecvWhisperModelFor_partyAddress W st c rc

theorem pqRecvPrekeyModelFor_partyAddress (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (st : PqParty) (m : PreKeyMessageFields) (rc : BitVec 256) :
    pqRecvPrekeyModelFor X W (partyAddress .A) (partyAddress .B) st m rc =
      pqRecvPrekeyModel X W st m rc :=
  LibsignalBinary.Proofs.Cli.AddressParamDefs.pqRecvPrekeyModelFor_partyAddress X W st m rc

theorem pqxdhPartyInSpecDomainFor_partyAddress_iff {W : PEParams} {st : PqParty} :
    PqxdhPartyInSpecDomainFor W (partyAddress .A) (partyAddress .B) st ↔
      PqxdhPartyInSpecDomain W st :=
  LibsignalBinary.Proofs.Cli.AddressParamDefs.pqxdhPartyInSpecDomainFor_partyAddress_iff

theorem pqKeygenExpectedOutcomeFor_partyAddress (W : PEParams) (P : Party) (n : Nat)
    (t : List.Vector (BitVec 8) (keygenTapeLen n)) :
    pqKeygenExpectedOutcomeFor W P (partyAddress P) n t = pqKeygenExpectedOutcome W P n t :=
  LibsignalBinary.Proofs.Cli.AddressParamDefs.pqKeygenExpectedOutcomeFor_partyAddress W P n t

theorem validCliAddress_text_length {a : Address} (h : ValidCliAddress a) :
    38 ≤ a.text.length ∧ a.text.length ≤ 40 :=
  LibsignalBinary.Proofs.Cli.AddressParamDefs.validCliAddress_text_length h

theorem textBytes_validCliAddress {a : Address} (h : ValidCliAddress a) :
    textBytes a.text = bytesOfString a.text :=
  LibsignalBinary.Proofs.Cli.AddressParamDefs.textBytes_validCliAddress h

theorem validComp_validCliName {a : Address} (h : ValidCliAddress a) :
    a.name ≠ "" ∧ a.name ≠ "." ∧ a.name ≠ ".." ∧ '/' ∉ a.name.toList ∧ a.name.length ≤ NAME_MAX :=
  LibsignalBinary.Proofs.Cli.AddressParamDefs.validComp_validCliName h

theorem validComp_validCliAddressText {a : Address} (h : ValidCliAddress a) :
    a.text ≠ "" ∧ a.text ≠ "." ∧ a.text ≠ ".." ∧ '/' ∉ a.text.toList ∧ a.text.length ≤ NAME_MAX :=
  LibsignalBinary.Proofs.Cli.AddressParamDefs.validComp_validCliAddressText h

theorem parseUuidBytes_length {s : String} (h : isAciUuid s = true) :
    (parseUuidBytes s).length = 16 :=
  LibsignalBinary.Proofs.Cli.AddressParamDefs.parseUuidBytes_length h

theorem serializedAddressesFor_eq_serializeAddresses {s r : Address}
    (hs : ValidCliAddress s) (hr : ValidCliAddress r) :
    serializedAddressesFor uuidTryParse s r = some (serializeAddresses s r) :=
  LibsignalBinary.Proofs.Cli.AddressParamDefs.serializedAddressesFor_eq_serializeAddresses hs hr

end LibsignalBinary.UntrustedSpecs.Cli
