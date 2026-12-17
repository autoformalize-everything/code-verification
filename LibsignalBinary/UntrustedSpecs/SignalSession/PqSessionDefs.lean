/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.SignalSession.PqDir

/-!
# PQXDH Session Model Definitions (`PqStep`, `pqModelRun`, Statements, & Session-Cap Models)

**Checked by Lean.** Pure definitions for PQXDH session non-vacuity (`emptyParty`), the model CLI
run (`InitWitness`, `SendWitness`, `RecvWhisperWitness`, `RecvPrekeyWitness`, `RecvOtherWitness`,
`RecvPrekeyRejectWitness`, `pqModelRun`), model-level steady-state and first-message statements
(`PqCliSteadyRefinesSM`, `keysAt`, `PqCliFirstMessageRoundtrip`), accepted transitions (`PqStep`,
`lastResortUses`), and address-parametric session-cap definitions (`pqxdhSessionParamsWithAddrs`,
`recvPrekeyStateWithAddrs`, `ReachablePqxdhSessionWithAddrs`, `encodeDirWithAddrs`).
-/

public section

set_option autoImplicit false

namespace CryptoVerification.SignalSession

open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification.E2E CryptoVerification.LibsignalProtoCodec

/-! ## Non-Vacuity Empty Party -/

/-- A party with no peer identity, no session and no pre-keys. -/
@[expose] def emptyParty : PqParty :=
  { party := .A, me := ⟨List.Vector.replicate 32 0#8, 0⟩, peerId := none, session := none,
    signed := [], oneTime := [], kyberOneTime := [], kyberLastResort := [] }

/-! ## Accepted Transitions (`PqStep` and `lastResortUses`) -/

/-- One accepted call of `CliSpecPqxdh`'s domain by the party `st`, leaving `st'` (the model
accepts; the run then exits `0` with `encodeDir W st'`): `init` on an empty session slot, `send`,
`recv` of `2 ‖ c`, and `recv` of `3 ‖ m.bytes` with no session or a matching one. -/
inductive PqStep (X : UnreachedPqxdhPrimitives) (W : PEParams) (st : PqParty) : PqParty → Prop
  | init (b : PreKeyBundleFields) (t : List.Vector (BitVec 8) initiateTapeLen) (st' : PqParty)
      (out : List (BitVec 8)) :
      st.session = none → pqInitModel X W st b t = some (some (st', out)) → PqStep X W st st'
  | send (m : List (BitVec 8)) (r : List.Vector (BitVec 8) 64) (st' : PqParty)
      (out : List (BitVec 8)) :
      m.length < 2 ^ 32 → pqSendModel W st m r.toList = some (some (st', out)) →
      PqStep X W st st'
  | recvWhisper (c : List (BitVec 8)) (rc : BitVec 256) (st' : PqParty) (out : List (BitVec 8)) :
      c.length < 2 ^ 32 → pqRecvWhisperModel W st c rc = some (some (st', out)) →
      PqStep X W st st'
  | recvPrekey (m : PreKeyMessageFields) (rc : BitVec 256) (st' : PqParty) (out : List (BitVec 8)) :
      m.inner.length + 2048 < 2 ^ 32 → (∀ x g, st.session = some (x, g) → PqSessionMatches x g m) →
      pqRecvPrekeyModel X W st m rc = some (some (st', out)) → PqStep X W st st'

/-- The last-resort uses: how many `(signed pre-key id, base key)` pairs the party's
last-resort Kyber pre-keys have accepted (the entries of their `.base-keys` files). -/
@[expose] def lastResortUses (st : PqParty) : ℕ :=
  (st.kyberLastResort.map fun e => e.2.2.length).sum

/-! ## Model-Level Statements (`PqCliSteadyRefinesSM`, `keysAt`, `PqCliFirstMessageRoundtrip`) -/

/-- Steady-state refinement of the CLI's session models (`pqSendModel`, `pqRecvWhisperModel`)
against the session model's `Params.send` / `Params.receive` at `pqxdhSessionParams W`. -/
@[expose] def PqCliSteadyRefinesSM (W : PEParams) : Prop :=
  ∀ (st : PqParty) (x : RecordExtras) (g : GhostState Bytes),
    st.session = some (x, g) → g.session.pendingPreKey = false →
    (∀ (m r : Bytes) (st' : PqParty) (out : Bytes), pqSendModel W st m r = some (some (st', out)) →
      ∃ k, g.session.remoteIdentity = some k ∧
        st' = { st with peerId := some k,
                        session := some (x, { g with session := ((pqxdhSessionParams W).send g m r).1.session }) } ∧
        out = wireWhisper :: ((pqxdhSessionParams W).send g m r).2) ∧
    (∀ (c : Bytes) (rc : BitVec 256) (st' : PqParty) (pt : Bytes),
      pqRecvWhisperModel W st c rc = some (some (st', pt)) →
      ∃ (g' : GhostState Bytes) (t i : ℕ) (k : IdentityKey),
        (pqxdhSessionParams W).receive g c rc = some (g', t, i, pt) ∧ g'.session.remoteIdentity = some k ∧
        st' = { st with peerId := some k, session := some (x, { g with session := g'.session }) }) ∧
    (∀ (k : IdentityKey), g.session.remoteIdentity = some k → st.trusts k = true →
      (∀ m r : Bytes,
        (pqSendModel W st m r).map (Option.map Prod.snd) =
          (sendModelPq (fun _ => x) W g m r).map (Option.map fun (_, w) => wireWhisper :: w)) ∧
      (∀ (c : Bytes) (rc : BitVec 256),
        (pqRecvWhisperModel W st c rc).map (Option.map Prod.snd) =
          (recvModelPq (fun _ => x) W g c rc).map (Option.map Prod.snd)))

/-- The keys `st` holds under the ids a bundle names (`ResponderPreKeySecrets`). -/
@[expose] def keysAt (st : PqParty) (spkId kpkId : BitVec 32) (opkId : Option (BitVec 32)) :
    Option ResponderPreKeySecrets :=
  preKeysNamedBy st
    { regId := 0, opkId := opkId, spkId := spkId, kpkId := kpkId,
      kyberCt := List.Vector.replicate 1568 0#8, baseKey := List.Vector.replicate 32 0#8,
      idPub := List.Vector.replicate 32 0#8, inner := [] }

/-- First-message roundtrip through the CLI's PQXDH models (the CLI counterpart of
`PqxdhFirstMessageRoundtrip`). -/
@[expose] def PqCliFirstMessageRoundtrip (X : UnreachedPqxdhPrimitives) (W : PEParams) : Prop :=
  ∀ (stA stB : PqParty) (k : ResponderPreKeySecrets) (spkSig kpkSig : List.Vector (BitVec 8) 64)
    (t : List.Vector (BitVec 8) initiateTapeLen) (rs : List.Vector (BitVec 8) 64)
    (rc : BitVec 256) (pt : Bytes) (stA₁ stA₂ : PqParty) (o w : Bytes),
    stA.party = .A → stB.party = .B → stB.peerId = none → stB.session = none →
    keysAt stB k.spkId k.kpkId (k.opk.map Prod.fst) = some k →
    (∀ a b, W.C.X (Ratchet.clampScalar a) (W.C.pubKey (Ratchet.clampScalar b)) =
      W.C.X (Ratchet.clampScalar b) (W.C.pubKey (Ratchet.clampScalar a))) →
    (∀ a b, W.C.X (Ratchet.clampScalar a) (W.C.pubKey (Ratchet.clampScalar b)) ≠
      List.Vector.replicate 32 0#8) →
    (∀ coins, W.Q.decaps k.kpkSec (W.Q.encaps k.kpkPub coins).1 = (W.Q.encaps k.kpkPub coins).2) →
    (∀ a, SignalPqxdh.isCanonicalRef (modelPrims X W)
      (vecU8 (W.C.pubKey (Ratchet.clampScalar a))) = true) →
    (∀ key blk, W.C.D key (W.C.E key blk) = blk) →
    pt.length + 2304 < 2 ^ 32 →
    (honestBundle W.C stB.me k spkSig kpkSig).signaturesVerify X W = true →
    pqInitModel X W stA (honestBundle W.C stB.me k spkSig kpkSig) t = some (some (stA₁, o)) →
    pqSendModel W stA₁ pt rs.toList = some (some (stA₂, w)) →
    ∃ m : PreKeyMessageFields, w = wirePrekey :: m.bytes ∧ m.inner.length + 2048 < 2 ^ 32 ∧
      m.spkId = k.spkId ∧ m.kpkId = k.kpkId ∧ m.opkId = k.opk.map Prod.fst ∧
      ∀ stB₁, markKyberUsed stB m = some stB₁ →
        (pqRecvPrekeyModel X W stB m rc).map (Option.map Prod.snd) = some (some pt)

/-! ## Witness Predicates & `pqModelRun` -/

/-- `(st, b, t)` witnesses an `init` input `i` in `CliSpecPqxdh`'s domain. -/
@[expose] def InitWitness (W : PEParams) (i : Inputs)
    (p : PqParty × PreKeyBundleFields × List.Vector (BitVec 8) initiateTapeLen) : Prop :=
  PqxdhPartyInSpecDomain W p.1 ∧ p.1.session = none ∧ pqInitInputs W p.1 p.2.1 p.2.2 = i

/-- `(st, m, r)` witnesses a `send` input `i` in `CliSpecPqxdh`'s domain. -/
@[expose] def SendWitness (W : PEParams) (i : Inputs)
    (p : PqParty × List (BitVec 8) × List.Vector (BitVec 8) 64) : Prop :=
  PqxdhPartyInSpecDomain W p.1 ∧ p.2.1.length < 2 ^ 32 ∧ pqSendInputs W p.1 p.2.1 p.2.2 = i

/-- `(st, c, rc)` witnesses a `recv` whisper (`2 ‖ c`) input `i` in `CliSpecPqxdh`'s domain. -/
@[expose] def RecvWhisperWitness (W : PEParams) (i : Inputs)
    (p : PqParty × List (BitVec 8) × BitVec 256) : Prop :=
  PqxdhPartyInSpecDomain W p.1 ∧ p.2.1.length < 2 ^ 32 ∧
    pqRecvInputs W p.1 (wireWhisper :: p.2.1) p.2.2 = i

/-- `(st, m, rc)` witnesses a `recv` pre-key (`3 ‖ m.bytes`) input `i` in `CliSpecPqxdh`'s domain. -/
@[expose] def RecvPrekeyWitness (W : PEParams) (i : Inputs)
    (p : PqParty × PreKeyMessageFields × BitVec 256) : Prop :=
  PqxdhPartyInSpecDomain W p.1 ∧ p.2.1.inner.length + 2048 < 2 ^ 32 ∧
    (∀ x g, p.1.session = some (x, g) → PqSessionMatches x g p.2.1) ∧
    pqRecvInputs W p.1 (wirePrekey :: p.2.1.bytes) p.2.2 = i

/-- `(st, c, rc)` witnesses a `recv` non-whisper / non-prekey input `i` in `CliSpecPqxdh`'s domain. -/
@[expose] def RecvOtherWitness (W : PEParams) (i : Inputs)
    (p : PqParty × List (BitVec 8) × BitVec 256) : Prop :=
  PqxdhPartyInSpecDomain W p.1 ∧ p.2.1.length < 2 ^ 32 ∧
    p.2.1.head? ≠ some wireWhisper ∧ p.2.1.head? ≠ some wirePrekey ∧
    pqRecvInputs W p.1 p.2.1 p.2.2 = i

/-- `(st, body, rc)` witnesses a rejected tag-3 pre-key (`3 ‖ body`, `PksmRejectedAt st body`)
input `i` in `CliSpecPqxdh`'s domain. -/
@[expose] def RecvPrekeyRejectWitness (W : PEParams) (i : Inputs)
    (p : PqParty × List (BitVec 8) × BitVec 256) : Prop :=
  PqxdhPartyInSpecDomain W p.1 ∧ p.2.1.length < 2 ^ 32 ∧
    PksmRejectedAt p.1 p.2.1 ∧
    pqRecvInputs W p.1 (wirePrekey :: p.2.1) p.2.2 = i

open Classical in
/-- Pure PQXDH directory model run: answers every input in `CliSpecPqxdh`'s domain with the
model's outcome, and `none` elsewhere. -/
@[expose] noncomputable def pqModelRun (X : UnreachedPqxdhPrimitives) (W : PEParams) : CliRun := fun i =>
  if h1 : ∃ p, InitWitness W i p then
    some (pqxdhExpectedOutcome W i
      (pqInitModel X W (Classical.choose h1).1 (Classical.choose h1).2.1 (Classical.choose h1).2.2))
  else if h2 : ∃ p, SendWitness W i p then
    if i.stdin.length > stdinCapBytes then
      some (.exited 2 [] (filesOf i.files))
    else if i.stdin.length > maxPlaintextBytes then
      some (.exited 1 [] (filesOf i.files))
    else
      some (pqxdhExpectedOutcome W i
        (pqSendModel W (Classical.choose h2).1 (Classical.choose h2).2.1
          (Classical.choose h2).2.2.toList))
  else if h3 : ∃ p, RecvWhisperWitness W i p then
    if i.stdin.length > stdinCapBytes then
      some (.exited 2 [] (filesOf i.files))
    else
      some (pqxdhExpectedOutcome W i
        (pqRecvWhisperModel W (Classical.choose h3).1 (Classical.choose h3).2.1
          (Classical.choose h3).2.2))
  else if h4 : ∃ p, RecvPrekeyWitness W i p then
    if i.stdin.length > stdinCapBytes then
      some (.exited 2 [] (filesOf i.files))
    else
      some (pqxdhExpectedOutcome W i
        (pqRecvPrekeyModel X W (Classical.choose h4).1 (Classical.choose h4).2.1
          (Classical.choose h4).2.2))
  else if _h5 : ∃ p, RecvOtherWitness W i p then
    if i.stdin.length > stdinCapBytes then
      some (.exited 2 [] (filesOf i.files))
    else
      some (.exited 1 [] (filesOf i.files))
  else if _h6 : ∃ p, RecvPrekeyRejectWitness W i p then
    if i.stdin.length > stdinCapBytes then
      some (.exited 2 [] (filesOf i.files))
    else
      some (.exited 1 [] (filesOf i.files))
  else none

end CryptoVerification.SignalSession

namespace LibsignalBinary.UntrustedSpecs.SignalSession

open CryptoGames (Party)
open CryptoGames.LibsignalSession (
  GhostState Params SessionState SignalMessage initializeRecipientSession
)
open CryptoVerification.E2E (
  Bytes LocalIdentity PEParams PreKeyBundleFields PreKeyMessageFields RecordExtras
  ResponderPreKeySecrets UnreachedPqxdhPrimitives acceptInput djbKey encodeRecordUnderExtras
  initiateState initiateTapeLen keyPairOf modelPrims ofU8 partyIdentityKey pqxdhSpqrSession
  responderRecordExtras
)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.SignalSession (
  Address PqParty addressFile baseKeysBytes baseKeysFile identityFile identityKeyPairFile
  kyberRecordBytes lastResortKyberPreKeyFile le32 oneTimeKyberPreKeyFile oneTimePreKeyFile
  oneTimeRecordBytes registrationIdFile sessionFile signedPreKeyFile signedRecordBytes textBytes
)

/-! ## Address-Parametric Session & Directory Definitions (`Cli`-Free) -/

/-- Session-model parameters for arbitrary binary address encodings `(addrsAB, addrsBA)`. -/
@[expose] def pqxdhSessionParamsWithAddrs (W : PEParams) (addrsAB addrsBA : Option Bytes) :
    Params Bytes Bytes :=
  ⟨W.C, protoSignalCodec, pqxdhSpqrSession W, partyIdentityKey .A, partyIdentityKey .B,
   addrsAB, addrsBA⟩

/-- Responder pre-key `recv` state for arbitrary binary address encodings `(addrsAB, addrsBA)`. -/
@[expose] def recvPrekeyStateWithAddrs (X : UnreachedPqxdhPrimitives) (W : PEParams)
    (addrsAB addrsBA : Option Bytes) (P : Party) (me : LocalIdentity)
    (k : ResponderPreKeySecrets) (m : PreKeyMessageFields) (rc : BitVec 256) :
    Option (Option (RecordExtras × GhostState Bytes × Bytes)) :=
  match SignalMessage.tryFrom protoSignalCodec m.inner with
  | .error _ => some none
  | .ok inner =>
    if m.spkId ≠ k.spkId ∨ m.kpkId ≠ k.kpkId then some none
    else
      match SignalPqxdh.Model.acceptKeys (modelPrims X W) (acceptInput W me k m) with
      | none => some none
      | some dk =>
        let st0 : SessionState Bytes :=
          initializeRecipientSession (pqxdhSpqrSession W) ⟨(keyPairOf W.C me.idPriv).publicKey⟩
            ⟨⟨m.idPub⟩⟩ (keyPairOf W.C k.spkPriv) (CryptoGames.HKDF.bytesToKey32 (ofU8 dk.rootKey))
            (CryptoGames.HKDF.bytesToKey32 (ofU8 dk.chainKey))
            (CryptoGames.HKDF.bytesToKey32 (ofU8 dk.pqrKey))
        match SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W)
            ((pqxdhSessionParamsWithAddrs W addrsAB addrsBA).expectedAddrs P) inner .preKey rc st0 with
        | (.ok pt, st) => some (some (responderRecordExtras me m, ⟨P, st, 1, [1]⟩, pt))
        | (.error .panic, _) => none
        | (.error _, _) => some none

/-- Reachable PQXDH sessions parameterized by arbitrary binary address encodings `(addrsAB, addrsBA)`. -/
inductive ReachablePqxdhSessionWithAddrs (W : PEParams) (addrsAB addrsBA : Option Bytes) :
    LocalIdentity → RecordExtras → GhostState Bytes → Prop
  | initiate (X : UnreachedPqxdhPrimitives) (P : Party) (me : LocalIdentity) (b : PreKeyBundleFields)
      (t : List.Vector (BitVec 8) initiateTapeLen) (x : RecordExtras) (g : GhostState Bytes) :
      initiateState X W P me b t = some (x, g) →
      ReachablePqxdhSessionWithAddrs W addrsAB addrsBA me x g
  | recvPrekey (X : UnreachedPqxdhPrimitives) (P : Party) (me : LocalIdentity)
      (k : ResponderPreKeySecrets) (m : PreKeyMessageFields) (rc : BitVec 256)
      (x : RecordExtras) (g : GhostState Bytes) (pt : Bytes) :
      recvPrekeyStateWithAddrs X W addrsAB addrsBA P me k m rc = some (some (x, g, pt)) →
      ReachablePqxdhSessionWithAddrs W addrsAB addrsBA me x g
  | send {me : LocalIdentity} {x : RecordExtras} {g : GhostState Bytes} (m r : Bytes) :
      ReachablePqxdhSessionWithAddrs W addrsAB addrsBA me x g →
      (encodeRecordUnderExtras (fun _ => x) g).length < 2 ^ 31 →
      ReachablePqxdhSessionWithAddrs W addrsAB addrsBA me x
        ((pqxdhSessionParamsWithAddrs W addrsAB addrsBA).send g m r).1
  | recv {me : LocalIdentity} {x : RecordExtras} {g g' : GhostState Bytes}
      {c : Bytes} {rc : BitVec 256} {r : ℕ × ℕ × Bytes} :
      ReachablePqxdhSessionWithAddrs W addrsAB addrsBA me x g →
      (encodeRecordUnderExtras (fun _ => x) g).length < 2 ^ 31 →
      (pqxdhSessionParamsWithAddrs W addrsAB addrsBA).receive g c rc = some (g', r) →
      ReachablePqxdhSessionWithAddrs W addrsAB addrsBA me x g'

/-- Party directory encoding for arbitrary local/peer addresses `(myAddr, peerAddr)`. -/
@[expose] def encodeDirWithAddrs (W : PEParams) (myAddr peerAddr : Address) (st : PqParty) :
    List (String × Bytes) :=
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

end LibsignalBinary.UntrustedSpecs.SignalSession
