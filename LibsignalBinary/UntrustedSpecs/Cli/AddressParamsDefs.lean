/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq

/-!
# Address-Parametric PQXDH CLI Definitions (`ValidCliAddress` & Models)

**Checked by Lean.** Pure (zero `ProofLib`, zero `VerifiedLibraries`, zero `GeneratedLean`)
address-parametric PQXDH CLI models and validity predicates lifted from hardcoded
`partyAddress .A / .B` to arbitrary valid ACI protocol address pairs (`ValidAddressPair aA aB`).
-/

public section

set_option autoImplicit false

namespace LibsignalBinary.UntrustedSpecs.Cli

open CryptoGames (Party)
open CryptoGames.LibsignalSession (
  GhostState IdentityKey MessageType Params SessionState SignalMessage initializeRecipientSession
)
open CryptoGames.LibsignalSessionApi (PreKeySignalMessage)
open CryptoGames.XEdDSA (realXeddsaSignVec)
open CryptoVerification.E2E (
  LocalIdentity PEParams PreKeyBundleFields PreKeyMessageFields RecordExtras
  ResponderPreKeySecrets UnreachedPqxdhPrimitives acceptInput djbKey encStateUnderExtras
  encodeRecordUnderExtras firstMessageBody initiateState initiateTapeLen keyPairOf lenField
  modelPrims ofU8 partyIdentityKey pqxdhSpqrSession responderRecordExtras
)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalTripleRatchetRepr (
  UuidParser addrBytes serviceIdParse utf8 uuidTryParse
)
open CryptoVerification.SignalSession (
  Address CliRun Cmd Inputs Outcome OutcomeOrExcusedAbort PqParty PqSessionMatches addressFile
  baseKeysBytes baseKeysFile bundleDir coinsFile encodeKeygenOutFor fileCapBytes filesOf
  identityFile identityKeyPairFile keygenTapeLen kyberRecordBytes lastResortKyberPreKeyFile le32
  markKyberUsed observe oneTimeKyberPreKeyFile oneTimePreKeyFile oneTimeRecordBytes partyDirs
  pqInitModel pqKeygenInputsFor pqKeygenModel preKeysNamedBy publicBundleOf registrationIdFile
  removeOpk sessionFile signedPreKeyFile signedRecordBytes textBytes
)

/-! ## 1. `ValidCliAddress`, `ValidAddressPair`, & Canonical Binary Address Serialization -/

/-- Whether `c` is a canonical lowercase hexadecimal digit (`0-9` or `a-f`). -/
@[expose] def isLowerHexChar (c : Char) : Bool :=
  ('0' ≤ c && c ≤ '9') || ('a' ≤ c && c ≤ 'f')

/-- Whether `s` is a canonical lowercase hyphenated 36-character UUID (`8-4-4-4-12`). -/
@[expose] def isAciUuid (s : String) : Bool :=
  let cs := s.toList
  cs.length == 36 &&
    (List.range 36).all fun i =>
      let c := cs.getD i ' '
      if i == 8 || i == 13 || i == 18 || i == 23 then c == '-'
      else isLowerHexChar c

/-- Valid CLI ACI protocol address: canonical hyphenated lowercase UUID and `DeviceId ∈ 1..=127`. -/
@[expose] def ValidCliAddress (a : Address) : Prop :=
  isAciUuid a.name = true ∧ 1 ≤ a.device ∧ a.device ≤ 127

/-- Pair of valid CLI protocol addresses belonging to distinct accounts (`aA.name ≠ aB.name`). -/
@[expose] def ValidAddressPair (aA aB : Address) : Prop :=
  ValidCliAddress aA ∧ ValidCliAddress aB ∧ aA.name ≠ aB.name

/-- Address of party `P` in a two-party `(aA, aB)` address pair. -/
@[expose] def addrOfParty (aA aB : Address) : Party → Address
  | .A => aA
  | .B => aB

/-- Hexadecimal value (`0..15`) of a lowercase hex character (aligned with `CliAddresses`). -/
@[expose] def lowerHexVal (c : Char) : Nat :=
  if c.isDigit then c.toNat - '0'.toNat else c.toLower.toNat - 'a'.toNat + 10

/-- Decode consecutive hexadecimal character pairs into bytes (aligned with `CliAddresses`). -/
@[expose] def parseUuidPairs : List Char → List (BitVec 8)
  | a :: b :: rest => BitVec.ofNat 8 (16 * lowerHexVal a + lowerHexVal b) :: parseUuidPairs rest
  | _ => []

/-- Decode hexadecimal byte pairs from a hyphenated UUID string (aligned with `CliAddresses`). -/
@[expose] def parseUuidBytes (s : String) : List (BitVec 8) :=
  parseUuidPairs (s.toList.filter (· != '-'))

/-- Binary `ProtocolAddress` encoding (`0x00` ACI tag || 16-byte UUID || 1-byte device ID). -/
@[expose] def serializeAddress (a : Address) : List (BitVec 8) :=
  0x00#8 :: parseUuidBytes a.name ++ [BitVec.ofNat 8 a.device]

/-- Concatenated `(sender, recipient)` binary addresses written into `SignalMessage` field 6. -/
@[expose] def serializeAddresses (sender recipient : Address) : List (BitVec 8) :=
  serializeAddress sender ++ serializeAddress recipient

/-! ## 2. Address-Parametric PQXDH Session & CLI Directory Models -/

/-- `serialize_addresses(sender, recipient)` for arbitrary protocol addresses `(sender, recipient)`. -/
@[expose] def serializedAddressesFor (uuidParse : UuidParser) (sender recipient : Address) :
    Option (List (BitVec 8)) := do
  let s ← serviceIdParse uuidParse (utf8 sender.name)
  let r ← serviceIdParse uuidParse (utf8 recipient.name)
  return addrBytes s (BitVec.ofNat 8 sender.device) ++ addrBytes r (BitVec.ofNat 8 recipient.device)

/-- Address-parametric session-model parameters (`pqxdhSessionParams` generalized to `(aA, aB)`). -/
@[expose] def pqxdhSessionParamsFor (W : PEParams) (aA aB : Address) :
    Params (List (BitVec 8)) (List (BitVec 8)) :=
  ⟨W.C, protoSignalCodec, pqxdhSpqrSession W, partyIdentityKey .A, partyIdentityKey .B,
   serializedAddressesFor uuidTryParse aA aB,
   serializedAddressesFor uuidTryParse aB aA⟩

/-- Address-parametric Bob pre-key `recv` state (`recvPrekeyState` generalized to `(aA, aB)`). -/
@[expose] def recvPrekeyStateFor (X : UnreachedPqxdhPrimitives) (W : PEParams) (aA aB : Address)
    (P : Party) (me : LocalIdentity) (k : ResponderPreKeySecrets) (m : PreKeyMessageFields)
    (rc : BitVec 256) :
    Option (Option (RecordExtras × GhostState (List (BitVec 8)) × List (BitVec 8))) :=
  match SignalMessage.tryFrom protoSignalCodec m.inner with
  | .error _ => some none
  | .ok inner =>
    if m.spkId ≠ k.spkId ∨ m.kpkId ≠ k.kpkId then some none
    else
      match SignalPqxdh.Model.acceptKeys (modelPrims X W) (acceptInput W me k m) with
      | none => some none
      | some dk =>
        let st0 : SessionState (List (BitVec 8)) :=
          initializeRecipientSession (pqxdhSpqrSession W) ⟨(keyPairOf W.C me.idPriv).publicKey⟩
            ⟨⟨m.idPub⟩⟩ (keyPairOf W.C k.spkPriv) (CryptoGames.HKDF.bytesToKey32 (ofU8 dk.rootKey))
            (CryptoGames.HKDF.bytesToKey32 (ofU8 dk.chainKey))
            (CryptoGames.HKDF.bytesToKey32 (ofU8 dk.pqrKey))
        match SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W)
            ((pqxdhSessionParamsFor W aA aB).expectedAddrs P) inner .preKey rc st0 with
        | (.ok pt, st) => some (some (responderRecordExtras me m, ⟨P, st, 1, [1]⟩, pt))
        | (.error .panic, _) => none
        | (.error _, _) => some none

/-- Address-parametric reachable PQXDH sessions (`ReachablePqxdhSession` generalized to `(aA, aB)`). -/
inductive ReachablePqxdhSessionFor (W : PEParams) (aA aB : Address) :
    LocalIdentity → RecordExtras → GhostState (List (BitVec 8)) → Prop
  | initiate (X : UnreachedPqxdhPrimitives) (P : Party) (me : LocalIdentity) (b : PreKeyBundleFields)
      (t : List.Vector (BitVec 8) initiateTapeLen) (x : RecordExtras)
      (g : GhostState (List (BitVec 8))) :
      initiateState X W P me b t = some (x, g) →
      ReachablePqxdhSessionFor W aA aB me x g
  | recvPrekey (X : UnreachedPqxdhPrimitives) (P : Party) (me : LocalIdentity)
      (k : ResponderPreKeySecrets) (m : PreKeyMessageFields) (rc : BitVec 256)
      (x : RecordExtras) (g : GhostState (List (BitVec 8))) (pt : List (BitVec 8)) :
      recvPrekeyStateFor X W aA aB P me k m rc = some (some (x, g, pt)) →
      ReachablePqxdhSessionFor W aA aB me x g
  | send {me : LocalIdentity} {x : RecordExtras} {g : GhostState (List (BitVec 8))}
      (m r : List (BitVec 8)) :
      ReachablePqxdhSessionFor W aA aB me x g →
      (encodeRecordUnderExtras (fun _ => x) g).length < 2 ^ 31 →
      ReachablePqxdhSessionFor W aA aB me x ((pqxdhSessionParamsFor W aA aB).send g m r).1
  | recv {me : LocalIdentity} {x : RecordExtras} {g g' : GhostState (List (BitVec 8))}
      {c : List (BitVec 8)} {rc : BitVec 256} {r : ℕ × ℕ × List (BitVec 8)} :
      ReachablePqxdhSessionFor W aA aB me x g →
      (encodeRecordUnderExtras (fun _ => x) g).length < 2 ^ 31 →
      (pqxdhSessionParamsFor W aA aB).receive g c rc = some (g', r) →
      ReachablePqxdhSessionFor W aA aB me x g'

/-- Address-parametric party directory encoding (`encodeDir` generalized to `(aA, aB)`). -/
@[expose] def encodeDirFor (W : PEParams) (aA aB : Address) (st : PqParty) :
    List (String × List (BitVec 8)) :=
  let myAddr := addrOfParty aA aB st.party
  let peerAddr := addrOfParty aA aB st.party.other
  [(addressFile, textBytes myAddr.text),
   (identityKeyPairFile, CryptoVerification.RecordCodecs.IdentityKeyPairStructure.encode
      ⟨djbKey (keyPairOf W.C st.me.idPriv).publicKey.bytes, st.me.idPriv.toList⟩),
   (registrationIdFile, le32 st.me.regId)] ++
  (match st.peerId with
   | some k => [(identityFile peerAddr.name, k.serialize)]
   | none => []) ++
  (match st.session with
   | some (x, g) => [(sessionFile peerAddr, encodeRecordUnderExtras (fun _ => x) g)]
   | none => []) ++
  st.signed.map (fun (i, k) => (signedPreKeyFile i, signedRecordBytes W.C i k)) ++
  st.oneTime.map (fun (i, k) =>
    (oneTimePreKeyFile i, match k with | some sk => oneTimeRecordBytes W.C i sk | none => [])) ++
  st.kyberOneTime.map (fun (i, k) =>
    (oneTimeKyberPreKeyFile i, match k with | some k => kyberRecordBytes i k | none => [])) ++
  (st.kyberLastResort.map fun (i, k, seen) =>
    [(lastResortKyberPreKeyFile i, kyberRecordBytes i k), (baseKeysFile i, baseKeysBytes seen)]).flatten

/-- Address-parametric call inputs (`pqInputs` generalized to `(aA, aB)`). -/
@[expose] def pqInputsFor (W : PEParams) (aA aB : Address) (st : PqParty) (cmd : Cmd)
    (extra : List (String × List (BitVec 8))) (coins stdin : List (BitVec 8)) : Inputs :=
  { argv := cmd.argv
    dirs := partyDirs ++ (match cmd with | .init _ dir => [dir] | _ => [])
    files := encodeDirFor W aA aB st ++ extra ++ [(coinsFile, coins)]
    stdin := stdin }

/-- Address-parametric `init <peer> bundle` inputs for a typed bundle `b`. -/
@[expose] def pqInitInputsFor (W : PEParams) (aA aB : Address) (st : PqParty)
    (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) initiateTapeLen) : Inputs :=
  pqInputsFor W aA aB st (.init (addrOfParty aA aB st.party.other) bundleDir)
    ((publicBundleOf b).files bundleDir) t.toList []

/-- Address-parametric `init <peer> bundle` inputs for an arbitrary flat bundle file list `files`. -/
@[expose] def pqInitInputsFRawFor (W : PEParams) (aA aB : Address) (st : PqParty)
    (files : List (String × List (BitVec 8))) (t : List.Vector (BitVec 8) initiateTapeLen) : Inputs :=
  pqInputsFor W aA aB st (.init (addrOfParty aA aB st.party.other) bundleDir) files t.toList []

/-- Address-parametric `send <peer>` inputs. -/
@[expose] def pqSendInputsFor (W : PEParams) (aA aB : Address) (st : PqParty)
    (m : List (BitVec 8)) (r : List.Vector (BitVec 8) 64) : Inputs :=
  pqInputsFor W aA aB st (.send (addrOfParty aA aB st.party.other)) [] r.toList m

/-- Address-parametric `recv <peer>` inputs. -/
@[expose] def pqRecvInputsFor (W : PEParams) (aA aB : Address) (st : PqParty)
    (c : List (BitVec 8)) (rc : BitVec 256) : Inputs :=
  pqInputsFor W aA aB st (.recv (addrOfParty aA aB st.party.other)) []
    (CryptoGames.HMAC.keyToBytes32 rc) c

/-- Address-parametric expected CLI outcome (`pqxdhExpectedOutcome` generalized to `(aA, aB)`). -/
@[expose] def pqxdhExpectedOutcomeFor (W : PEParams) (aA aB : Address) (i : Inputs)
    (r : Option (Option (PqParty × List (BitVec 8)))) : Outcome :=
  observe i.files (r.map (Option.map fun (st', out) => (encodeDirFor W aA aB st', out)))

/-- Address-parametric `OutcomeMatchesModelExceptPath`. -/
@[expose] def OutcomeMatchesModelExceptPathFor (W : PEParams) (aA aB : Address) (i : Inputs)
    (p : String) (r : Option (Option (PqParty × List (BitVec 8)))) (o : Outcome) : Prop :=
  match r with
  | some (some _) => Outcome.AgreeExcept p o (pqxdhExpectedOutcomeFor W aA aB i r)
  | _ => o = pqxdhExpectedOutcomeFor W aA aB i r

/-- Address-parametric `init` model (address-independent; identical to `pqInitModel`). -/
@[expose] def pqInitModelFor (X : UnreachedPqxdhPrimitives) (W : PEParams) (st : PqParty)
    (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) initiateTapeLen) :
    Option (Option (PqParty × List (BitVec 8))) :=
  pqInitModel X W st b t

/-- Address-parametric `send` model (`pqSendModel` using `pqxdhSessionParamsFor W aA aB`). -/
@[expose] def pqSendModelFor (W : PEParams) (aA aB : Address) (st : PqParty)
    (m r : List (BitVec 8)) : Option (Option (PqParty × List (BitVec 8))) :=
  match st.session with
  | none => some none
  | some (x, g) =>
    match SessionState.messageEncrypt W.C protoSignalCodec (pqxdhSpqrSession W)
        ((pqxdhSessionParamsFor W aA aB).sendAddrs g.party) m r g.session with
    | (.ok msg, s) =>
      match g.session.remoteIdentity with
      | none => some none
      | some k =>
        if !st.trusts k then some none
        else
          let wire := if g.session.pendingPreKey then CryptoVerification.E2E.wirePrekey :: firstMessageBody x g.session msg
            else CryptoVerification.E2E.wireWhisper :: msg.serialized
          some (some ({ st with peerId := some k, session := some (x, { g with session := s }) },
            wire))
    | (.error .panic, _) => none
    | (.error _, _) => some none

/-- Address-parametric session decryption model (`pqxdhSessionDecryptModel` at `(aA, aB)`). -/
@[expose] def pqxdhSessionDecryptModelFor (W : PEParams) (aA aB : Address) (st : PqParty)
    (x : RecordExtras) (g : GhostState (List (BitVec 8))) (msg : SignalMessage) (ty : MessageType)
    (rc : BitVec 256) : Option (Option (PqParty × List (BitVec 8))) :=
  match SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W)
      ((pqxdhSessionParamsFor W aA aB).expectedAddrs g.party) msg ty rc g.session with
  | (.ok pt, s) =>
    match s.remoteIdentity with
    | none => some none
    | some k =>
      if !st.trusts k then some none
      else some (some ({ st with peerId := some k, session := some (x, { g with session := s }) },
        pt))
  | (.error .panic, _) => none
  | (.error _, _) => some none

/-- Address-parametric whisper `recv` model (`pqRecvWhisperModel` at `(aA, aB)`). -/
@[expose] def pqRecvWhisperModelFor (W : PEParams) (aA aB : Address) (st : PqParty)
    (c : List (BitVec 8)) (rc : BitVec 256) : Option (Option (PqParty × List (BitVec 8))) :=
  match st.session with
  | none => some none
  | some (x, g) =>
    match SignalMessage.tryFrom protoSignalCodec c with
    | .error _ => some none
    | .ok msg => pqxdhSessionDecryptModelFor W aA aB st x g msg .whisper rc

/-- Address-parametric pre-key `recv` model (`pqRecvPrekeyModel` at `(aA, aB)`). -/
@[expose] def pqRecvPrekeyModelFor (X : UnreachedPqxdhPrimitives) (W : PEParams) (aA aB : Address)
    (st : PqParty) (m : PreKeyMessageFields) (rc : BitVec 256) :
    Option (Option (PqParty × List (BitVec 8))) :=
  match SignalMessage.tryFrom protoSignalCodec m.inner with
  | .error _ => some none
  | .ok inner =>
    let idA : IdentityKey := ⟨⟨m.idPub⟩⟩
    if !st.trusts idA then some none
    else
      match st.session with
      | some (x, g) =>
        if PqSessionMatches x g m then
          if g.session.remoteIdentity ≠ some idA then some none
          else
            match SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W)
                ((pqxdhSessionParamsFor W aA aB).expectedAddrs g.party) inner .preKey rc g.session with
            | (.ok pt, s) =>
              some (some ({ st with peerId := some idA, session := some (x, { g with session := s }) },
                pt))
            | (.error .panic, _) => none
            | (.error _, _) => some none
        else some none
      | none =>
        match preKeysNamedBy st m with
        | none => some none
        | some k =>
          match recvPrekeyStateFor X W aA aB st.party st.me k m rc with
          | none => none
          | some none => some none
          | some (some (x, g, pt)) =>
            match markKyberUsed st m with
            | none => some none
            | some st1 =>
              some (some ({ removeOpk st1 m with peerId := some idA, session := some (x, g) }, pt))

/-- Address-parametric Path-B matching-session pre-key `recv` model on an arbitrary parsed
`PreKeySignalMessage` (generalizing `pqRecvMatchingPmModel`). -/
@[expose] def pqRecvMatchingPmModelFor (W : PEParams) (aA aB : Address) (st : PqParty)
    (x : RecordExtras) (g : GhostState (List (BitVec 8))) (pm : PreKeySignalMessage)
    (rc : BitVec 256) : Option (Option (PqParty × List (BitVec 8))) :=
  let idA := pm.identityKey
  if !st.trusts idA then some none
  else if g.session.remoteIdentity ≠ some idA then some none
  else
    match SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W)
        ((pqxdhSessionParamsFor W aA aB).expectedAddrs g.party) pm.message .preKey rc g.session with
    | (.ok pt, s') =>
      some (some ({ st with peerId := some idA, session := some (x, { g with session := s' }) }, pt))
    | (.error .panic, _) => none
    | (.error _, _) => some none

/-- Address-parametric session-file content postcondition on an accepted non-matching pre-key `recv`
over `(x, g)` (generalizing `NoMatchSessionFilePure`). -/
@[expose] def NoMatchSessionFilePureFor (X : UnreachedPqxdhPrimitives) (P : PEParams)
    (aA aB : Address) (st : PqParty) (x : RecordExtras) (g : GhostState (List (BitVec 8)))
    (m : PreKeyMessageFields) (rc : BitVec 256) (o : Outcome) : Prop :=
  ∀ st' out x' g',
    pqRecvPrekeyModelFor X P aA aB { st with session := none } m rc = some (some (st', out)) →
    st'.session = some (x', g') →
    ∀ code out' fs, o = .exited code out' fs →
      fs (sessionFile (addrOfParty aA aB st.party.other)) =
        some (encodeRecordUnderExtras (fun _ => x') g' ++
          lenField 2 (encStateUnderExtras x { g.session with pendingPreKey := false }))

/-- Address-parametric party domain (`PqxdhPartyInSpecDomain` generalized to `(aA, aB)`). -/
@[expose] def PqxdhPartyInSpecDomainFor (W : PEParams) (aA aB : Address) (st : PqParty) : Prop :=
  (∀ x g, st.session = some (x, g) →
    (∃ g₀ : GhostState (List (BitVec 8)),
      ReachablePqxdhSessionFor W aA aB st.me x g₀ ∧ g₀.party = g.party ∧ g₀.session = g.session) ∧
    g.party = st.party ∧ (encodeRecordUnderExtras (fun _ => x) g).length < 2 ^ 31) ∧
  (∀ f ∈ encodeDirFor W aA aB st, f.2.length < 2 ^ 31 ∧
    ((∀ i, f.1 ≠ baseKeysFile i) → f.2.length ≤ fileCapBytes)) ∧
  (st.signed.map (·.1)).Nodup ∧ (st.oneTime.map (·.1)).Nodup ∧
  (st.kyberOneTime.map (·.1)).Nodup ∧ (st.kyberLastResort.map (·.1)).Nodup

/-- Address-parametric expected outcome of `keygen <addr> <n>` with coin tape `t`. -/
@[expose] noncomputable def pqKeygenExpectedOutcomeFor (W : PEParams) (P : Party) (addr : Address)
    (n : Nat) (t : List.Vector (BitVec 8) (keygenTapeLen n)) : Outcome :=
  let (st, pub) := pqKeygenModel W realXeddsaSignVec P n t
  .exited 0 [] (filesOf (encodeKeygenOutFor W addr st pub t.toList))

/-- Address-parametric `keygen` functional specification (for every `ValidCliAddress addr` and
`0 ≤ n ≤ 100`). -/
@[expose] def CliSpecPqxdhKeygenForOrExcusedAbort (exc : Inputs → Prop) (run : CliRun)
    (W : PEParams) : Prop :=
  ∀ (P : Party) (addr : Address) (n : Nat),
    ValidCliAddress addr → n ≤ 100 →
    ∀ t : List.Vector (BitVec 8) (keygenTapeLen n),
      OutcomeOrExcusedAbort exc run (pqKeygenInputsFor addr n t)
        (· = pqKeygenExpectedOutcomeFor W P addr n t)

end LibsignalBinary.UntrustedSpecs.Cli
