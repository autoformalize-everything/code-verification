/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.RealParams
public import LibsignalBinary.Specifications.SignalSession.PqDir
public import LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap
public import BugInjection.Proofs.Computational.Tier1a.FastPEParams
public import BugInjection.Proofs.Computational.Tier1a.KyberFacts
public import BugInjection.Proofs.Computational.Tier1a.RefinementBridge
public import BugInjection.Proofs.Spec.CliExec.CompHooks0RealMlkemLits

/-!
# Shared Concrete Witnesses & Single-Call Refutation Theorems (`Witnesses`)

Defines the shared `setup_seed = 23209` keys, `PqParty` states (all proved in
`PqxdhPartyInSpecDomain realPEParams`), pre-key/whisper messages, certified fast
clean-model evaluations, and single-call `BinaryRefinementRefuted` lemmas for
all 13 in-scope Tier 1a historical and natural bugs (`0` `Symbolic.*` imports).
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Computational.Tier1a.Witnesses

open Arm64.Process (ElfImage ProcessOutcome)
open BugInjection.Computational (BinaryRefinementRefuted)
open BugInjection.Proofs.Computational.Tier1a.FastPEParams (
  fastCryptoFull fastExpectedAddrs fastExpectedAddrs_eq fastModelPrims
  fastModelPrims_eq_real fastPEParams fastPEParams_eq_realPEParams
  fastSendAddrs fastSendAddrs_eq
)
open BugInjection.Proofs.Computational.Tier1a.KyberFacts (compKyberSk_length)
open BugInjection.Proofs.Computational.Tier1a.RefinementBridge (
  dummyUnreached pqRecvPrekeyModel_none_of_highbit_baseKey
  refute_direct_recvPrekey refute_direct_recvPrekey_accept_vs_reject
  refute_direct_recvPrekey_noMatch refute_direct_recvWhisper refute_direct_send
)
open CryptoGames (Party)
open CryptoGames.LibsignalSession (
  GhostState IdentityKey SignalMessage initializeInitiatorSession
  initializeRecipientSession
)
open CryptoVerification.E2E (
  Bytes LocalIdentity PEParams PreKeyBundleFields PreKeyMessageFields
  ReachablePqxdhSession RecordExtras ResponderPreKeySecrets
  UnreachedPqxdhPrimitives acceptInput encodeRecordUnderExtras initiateInput
  initiateState initiateTapeLen initiatorRecordExtras keyPairOf ofU8
  pqxdhSessionParams pqxdhSpqrSession recvPrekeyState responderRecordExtras u8Vec
  wirePrekey wireWhisper
)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.SignalSession (
  OutcomeMatchesModelExceptPath PqKyberKey PqParty PqSessionMatches
  PqxdhPartyInSpecDomain baseKeysFile cliRun encodeDir fileCapBytes filesOf
  maxPlaintextBytes oneTimePreKeyFile partyAddress pqInitInputs pqRecvInputs
  pqRecvPrekeyModel pqRecvWhisperModel pqSendInputs pqSendModel
  pqxdhExpectedOutcome realPEParams sessionFile stdinCapBytes
)
open LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap (
  encodeDir_nonBaseKeys_length_le_fileCapBytes
  reachPq_encodeRecordX_length_lt_fileCapBytes
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (
  leBytesFast leBytesFast_length
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits (
  compKyberCt0 compKyberCt0_length compKyberCt1 compKyberCt1_length
  compKyberCt2 compKyberCt2_length compKyberPk compKyberPk_length compKyberSk
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealMlkemLits (
  mlkemSeed0 mlkemSeed0_length
)

/-! ## 1. Compact Byte-Chunk Helpers -/

def bytesOfChunks (cs : List (Nat × Nat)) : List (BitVec 8) :=
  cs.flatMap fun p => leBytesFast p.1 p.2

theorem bytesOfChunks_length :
    ∀ cs : List (Nat × Nat), (bytesOfChunks cs).length = (cs.map Prod.fst).sum
  | [] => rfl
  | (n, _) :: rest => by
    unfold bytesOfChunks
    simp only [List.flatMap_cons, List.length_append, leBytesFast_length, List.map_cons, List.sum_cons]
    exact congrArg (n + ·) (bytesOfChunks_length rest)

def vecOfChunks (n : Nat) (cs : List (Nat × Nat))
    (h : (cs.map Prod.fst).sum = n := by decide) : List.Vector (BitVec 8) n :=
  ⟨bytesOfChunks cs, (bytesOfChunks_length cs).trans h⟩

/-! ## 2. Shared `setup_seed = 23209` Keys, Bundles, Coins, & Messages -/

def aliceIdPriv : List.Vector (BitVec 8) 32 := vecOfChunks 32 [
  (16, 0x0682a12a5e17055929b1566240215318), (16, 0x65385b1d0d73750ca8125bca3c7e3bf7)]

def aliceIdPub : List.Vector (BitVec 8) 32 := vecOfChunks 32 [
  (16, 0x3effef89cb39f4513184d598b479f75a), (16, 0x3c01432d659f6956d79efdb84cf363bd)]

def bobIdPriv : List.Vector (BitVec 8) 32 := vecOfChunks 32 [
  (16, 0x50937b3041d5d4ac13ac2650f5f8df00), (16, 0x5e9c4282ed6763a8c28ebb7233e51d19)]

def bobIdPub : List.Vector (BitVec 8) 32 := vecOfChunks 32 [
  (16, 0xaa28244c58ceadfb6f2c8876f3506df7), (16, 0x627fac8bff0348b0c032b515e585e882)]

def spk7Priv : List.Vector (BitVec 8) 32 := vecOfChunks 32 [
  (16, 0x7a2af4f99132c5932ff0a06b4bd52080), (16, 0x6385622579df091d9039fcd19c5dd34f)]

def spk7Pub : List.Vector (BitVec 8) 32 := vecOfChunks 32 [
  (16, 0xa1ac17771cbf3a0572c2e6bc9688b8b6), (16, 0x1814e39f6c4912ea4cff03837272d451)]

def spk7Sig : List.Vector (BitVec 8) 64 := vecOfChunks 64 [
  (16, 0x7e75435627bb9c96abc674fb9158bd69), (16, 0x689653e280aa7564f9a4f48fd1437cb8),
  (16, 0x9df2297ff1af29c98244a78c3fcfea64), (16, 0x0ac1aa990a4cbd3b772e51b1e8e2656d)]

def kpk9Sig : List.Vector (BitVec 8) 64 := vecOfChunks 64 [
  (16, 0xf816e75b9f8efe23a88f6b6bb02019c7), (16, 0x5df9a41280bb4aba6ad40bf0575cb612),
  (16, 0x662ca6f6beb211de1200671c8323fe32), (16, 0x0575a2a18d250abc139a223a67c035f2)]

def opk3Priv : List.Vector (BitVec 8) 32 := vecOfChunks 32 [
  (16, 0xb3c25ee9f8d35e9b51c966e0e8fe9258), (16, 0x50d3ac1baf117679884e7a9ba22333d1)]

def opk3Pub : List.Vector (BitVec 8) 32 := vecOfChunks 32 [
  (16, 0xacb73b851d26c5847df4b32d74a1731a), (16, 0x6cba89463eb2e05bebc06390da60875a)]

def kpk9 : PqKyberKey :=
  ⟨⟨compKyberPk, compKyberPk_length⟩, ⟨compKyberSk, compKyberSk_length⟩, kpk9Sig, 0#64⟩

def aliceMe : LocalIdentity := ⟨aliceIdPriv, 1111#32⟩
def bobMe : LocalIdentity := ⟨bobIdPriv, 2222#32⟩

def bobBundle : PreKeyBundleFields where
  idPub := bobIdPub; regId := 2222#32; spkId := 7#32; spkPub := spk7Pub
  spkSig := spk7Sig; kpkId := 9#32; kpkPub := ⟨compKyberPk, compKyberPk_length⟩
  kpkSig := kpk9Sig; opk := none

def initCoins0 : List.Vector (BitVec 8) initiateTapeLen := vecOfChunks 192 [
  (16, 0x992ffac69a7acd4c118e846ea93bc949), (16, 0x9ebeb27d522a4e8b1b9ec6ebbda97281),
  (16, 0xafdd5412d90a34e6f2508b05e3101305), (16, 0x1f2a1aa46a997f38cc8b043bffce0a32),
  (16, 0x347a2a84d8fe373f947abafc34fa9643), (16, 0xbd7a37ba2d11d2f43afbc79de71abd84),
  (16, 0x41633107a522561e2ee31e14080ac5d5), (16, 0x194c2f1c9d341dfcb87821080bc6a13f),
  (16, 0xa7f0fd3fbac816d142a87c8c5ca00e06), (16, 0xb2daea269c83cedb4f7616bca4c120c0),
  (16, 0x206f8f36b8468efae8fb77c01904264a), (16, 0x26964f30e299608354c3ce2401e61e48)]

def sendCoins0 : List.Vector (BitVec 8) 64 := ⟨mlkemSeed0, mlkemSeed0_length⟩

def recvCoins0 : BitVec 256 := BitVec.ofNat 256
  (0xdc7f85979eaf14f7fb49936bd882f713 * 2 ^ 128 + 0x48114868c9e6902973986d357f2a7e27)

def recvCoins1a : BitVec 256 := BitVec.ofNat 256
  (0xe264601f3e57cc7b01d4d961486f4f76 * 2 ^ 128 + 0xc69227f456ddcf04d2fe0ce30504f8b2)

def recvCoins1b : BitVec 256 := BitVec.ofNat 256
  (0x7f62e60296fdfd995c0ef0e79e17027f * 2 ^ 128 + 0x62ee6dbfe35320b65c29f2075b719612)

def recvCoinsWeak : BitVec 256 := BitVec.ofNat 256
  (0xf3a8337d2e8afab34f706c15ac4bb27e * 2 ^ 128 + 0x43eefd6e2178cb07b9d9f3a798205663)

def baseKey0 : List.Vector (BitVec 8) 32 := vecOfChunks 32 [
  (16, 0xa1b1139305b83213f7868f2c4f90bbab), (16, 0x4dc349100e5b5e487b92852d337badcb)]

def highBitBaseKey0 : List.Vector (BitVec 8) 32 := vecOfChunks 32 [
  (16, 0xa1b1139305b83213f7868f2c4f90bbab), (16, 0xcdc349100e5b5e487b92852d337badcb)]

def inner0Bytes : List (BitVec 8) := bytesOfChunks [
  (16, 0x2fd4407213598fb0a385fc5b05210a44), (16, 0x0a6f0d82bce23a6bc81073a3968030a1),
  (16, 0xd3397ce8a4fc1022001800103fd3bf37), (16, 0x01010101252a7c6c2aec8510f4291f9d),
  (16, 0xf000fc44144b1638e063bc8c1218a500), (16, 0x8cdd0fe997174ce780528bf9ecc13020),
  (16, 0x2d1c0b9a5f4e4d3b2e1c6f8a0024320b), (16, 0x0f8e9d4c8b7a102f3e5d00016b5a4f3e),
  (15, 0x39aacfc7fb2629e901f6e5d4c3b2a1)]

def innerOpk0Bytes : List (BitVec 8) := bytesOfChunks [
  (16, 0x2fd4407213598fb0a385fc5b05210a44), (16, 0x0a6f0d82bce23a6bc81073a3968030a1),
  (16, 0x07851714acfa1022001800103fd3bf37), (16, 0x01010101252a5df0c6049f85a371e2ff),
  (16, 0xf000fc44144b1638e063bc8c1218a500), (16, 0x8cdd0fe997174ce780528bf9ecc13020),
  (16, 0x2d1c0b9a5f4e4d3b2e1c6f8a0024320b), (16, 0x0f8e9d4c8b7a102f3e5d00016b5a4f3e),
  (15, 0x522b28feb486d16a01f6e5d4c3b2a1)]

def baseKey1 : List.Vector (BitVec 8) 32 := vecOfChunks 32 [
  (16, 0xc189e4815c96aee21e8218cf997b078f), (16, 0x3876d0f225aa2d85682498e61e2fe97b)]

def inner20_0Bytes : List (BitVec 8) := bytesOfChunks [
  (16, 0x7411918dad639572eb5d162705210a44), (16, 0x133ecd4a8abe6ff58f162cef8c18ef9d),
  (16, 0x47a77c58d1f61022001800104ae020f0), (16, 0x01010101252ad153ffaca7b73d3f8087),
  (16, 0xb2386963aab9bcd113547372b8d67100), (16, 0x3846914a49bb4426876200e8a712484b),
  (16, 0x2d1c0b9a5f4e4d3b2e1c6f8a002432b0), (16, 0x0f8e9d4c8b7a102f3e5d00016b5a4f3e),
  (15, 0xb7bc12272d0cbd1901f6e5d4c3b2a1)]

def inner20_1Bytes : List (BitVec 8) := bytesOfChunks [
  (16, 0x7411918dad639572eb5d162705210a44), (16, 0x133ecd4a8abe6ff58f162cef8c18ef9d),
  (16, 0x2d49485b5ca01022001801104ae020f0), (16, 0x01020101252a884f40bdd047e1876728),
  (16, 0x060dfb58d3c7074b5508b4c4e5028601), (16, 0xdfa53708ac5adfa9c2afd695fb8d5722),
  (16, 0x2d1c0b9a5f4e4d3b2e1c6f8a002432c5), (16, 0x0f8e9d4c8b7a102f3e5d00016b5a4f3e),
  (15, 0x5901b31946bfa31b01f6e5d4c3b2a1)]

def baseKeyWeak : List.Vector (BitVec 8) 32 := vecOfChunks 32 [
  (16, 0x9f24128081a4b0215fcc626dfb5fa897), (16, 0x191933f5352eccec96182dee25cb6fc4)]

def helloBobBytes : List (BitVec 8) := leBytesFast 9 0x626f62206f6c6c6568

def cleanMsg0 : PreKeyMessageFields where
  regId := 1111#32; opkId := none; spkId := 7#32; kpkId := 9#32
  kyberCt := ⟨compKyberCt0, compKyberCt0_length⟩; baseKey := baseKey0
  idPub := aliceIdPub; inner := inner0Bytes

def highBitMsg0 : PreKeyMessageFields := { cleanMsg0 with baseKey := highBitBaseKey0 }

def cleanMsgOpk0 : PreKeyMessageFields :=
  { cleanMsg0 with opkId := some 3#32, inner := innerOpk0Bytes }

def cleanMsg20_0 : PreKeyMessageFields where
  regId := 1111#32; opkId := none; spkId := 7#32; kpkId := 9#32
  kyberCt := ⟨compKyberCt1, compKyberCt1_length⟩; baseKey := baseKey1
  idPub := aliceIdPub; inner := inner20_0Bytes

def cleanMsg20_1 : PreKeyMessageFields := { cleanMsg20_0 with inner := inner20_1Bytes }

def splicedMsgWeak : PreKeyMessageFields where
  regId := 1111#32; opkId := none; spkId := 7#32; kpkId := 9#32
  kyberCt := ⟨compKyberCt2, compKyberCt2_length⟩; baseKey := baseKeyWeak
  idPub := aliceIdPub; inner := inner20_0Bytes

/-! ## 3. Fast Model Wrappers Provably Equal to `realPEParams` -/

noncomputable def initiateStateFast (X : UnreachedPqxdhPrimitives) (P : Party)
    (me : LocalIdentity) (b : PreKeyBundleFields)
    (t : List.Vector (BitVec 8) initiateTapeLen) : Option (RecordExtras × GhostState Bytes) :=
  match SignalPqxdh.Model.initiateKeys (fastModelPrims X fastPEParams)
      (initiateInput fastPEParams me b t) with
  | none => none
  | some (dk, hdr) =>
    let idA := keyPairOf fastPEParams.C me.idPriv
    match initializeInitiatorSession fastPEParams.C (pqxdhSpqrSession fastPEParams)
        ⟨idA.publicKey⟩ ⟨⟨b.idPub⟩⟩ ⟨b.spkPub⟩
        (CryptoGames.HKDF.bytesToKey32 (ofU8 dk.rootKey))
        (CryptoGames.HKDF.bytesToKey32 (ofU8 dk.chainKey))
        (CryptoGames.HKDF.bytesToKey32 (ofU8 dk.pqrKey))
        (CryptoGames.HKDF.bytesToKey32 ((t.toList.drop 160).take 32)) with
    | .error _ => none
    | .ok st =>
      some (initiatorRecordExtras me b ⟨u8Vec 32 hdr.ekAPk⟩ (u8Vec 1568 hdr.kemCt),
        ⟨P, st.setUnacknowledgedPreKeyMessage, 0, [0]⟩)

theorem initiateStateFast_eq (X : UnreachedPqxdhPrimitives) (P : Party)
    (me : LocalIdentity) (b : PreKeyBundleFields)
    (t : List.Vector (BitVec 8) initiateTapeLen) :
    initiateStateFast X P me b t = initiateState X realPEParams P me b t := by
  unfold initiateStateFast initiateState
  rw [fastModelPrims_eq_real, fastPEParams_eq_realPEParams]; rfl

noncomputable def recvPrekeyStateFast (X : UnreachedPqxdhPrimitives) (P : Party)
    (me : LocalIdentity) (k : ResponderPreKeySecrets)
    (m : PreKeyMessageFields) (rc : BitVec 256) :
    Option (Option (RecordExtras × GhostState Bytes × Bytes)) :=
  match SignalMessage.tryFrom protoSignalCodec m.inner with
  | .error _ => some none
  | .ok inner =>
    if m.spkId ≠ k.spkId ∨ m.kpkId ≠ k.kpkId then some none
    else match SignalPqxdh.Model.acceptKeys (fastModelPrims X fastPEParams)
        (acceptInput fastPEParams me k m) with
      | none => some none
      | some dk =>
        let st0 := initializeRecipientSession (pqxdhSpqrSession fastPEParams)
          ⟨(keyPairOf fastPEParams.C me.idPriv).publicKey⟩ ⟨⟨m.idPub⟩⟩
          (keyPairOf fastPEParams.C k.spkPriv)
          (CryptoGames.HKDF.bytesToKey32 (ofU8 dk.rootKey))
          (CryptoGames.HKDF.bytesToKey32 (ofU8 dk.chainKey))
          (CryptoGames.HKDF.bytesToKey32 (ofU8 dk.pqrKey))
        match CryptoGames.LibsignalSession.SessionState.tryDecryptFromRecord
            fastPEParams.C (pqxdhSpqrSession fastPEParams)
            (fastExpectedAddrs P) inner .preKey rc st0 with
        | (.ok pt, st) => some (some (responderRecordExtras me m, ⟨P, st, 1, [1]⟩, pt))
        | (.error .panic, _) => none
        | (.error _, _) => some none

theorem recvPrekeyStateFast_eq (X : UnreachedPqxdhPrimitives) (P : Party)
    (me : LocalIdentity) (k : ResponderPreKeySecrets)
    (m : PreKeyMessageFields) (rc : BitVec 256) :
    recvPrekeyStateFast X P me k m rc = recvPrekeyState X realPEParams P me k m rc := by
  unfold recvPrekeyStateFast recvPrekeyState
  rw [fastModelPrims_eq_real, fastPEParams_eq_realPEParams, fastExpectedAddrs_eq realPEParams]; rfl

noncomputable def pqSendModelFast (st : PqParty) (m r : List (BitVec 8)) :
    Option (Option (PqParty × List (BitVec 8))) :=
  match st.session with
  | none => some none
  | some (x, g) =>
    match CryptoGames.LibsignalSession.SessionState.messageEncrypt
        fastPEParams.C protoSignalCodec (pqxdhSpqrSession fastPEParams)
        (fastSendAddrs g.party) m r g.session with
    | (.ok msg, s) =>
      match g.session.remoteIdentity with
      | none => some none
      | some k =>
        if !st.trusts k then some none
        else
          let wire := if g.session.pendingPreKey then
            wirePrekey :: CryptoVerification.E2E.firstMessageBody x g.session msg
            else wireWhisper :: msg.serialized
          some (some ({ st with peerId := some k, session := some (x, { g with session := s }) }, wire))
    | (.error .panic, _) => none
    | (.error _, _) => some none

theorem pqSendModelFast_eq (st : PqParty) (m r : List (BitVec 8)) :
    pqSendModelFast st m r = pqSendModel realPEParams st m r := by
  unfold pqSendModelFast pqSendModel
  cases st.session with
  | none => rfl
  | some xg =>
    rcases xg with ⟨x, g⟩; dsimp only
    rw [fastPEParams_eq_realPEParams, fastSendAddrs_eq realPEParams]; rfl

noncomputable def pqRecvWhisperModelFast (st : PqParty) (c : List (BitVec 8))
    (rc : BitVec 256) : Option (Option (PqParty × List (BitVec 8))) :=
  match st.session with
  | none => some none
  | some (x, g) =>
    match SignalMessage.tryFrom protoSignalCodec c with
    | .error _ => some none
    | .ok msg =>
      match CryptoGames.LibsignalSession.SessionState.tryDecryptFromRecord
          fastPEParams.C (pqxdhSpqrSession fastPEParams)
          (fastExpectedAddrs g.party) msg .whisper rc g.session with
      | (.ok pt, s) =>
        match s.remoteIdentity with
        | none => some none
        | some k =>
          if !st.trusts k then some none
          else some (some ({ st with peerId := some k, session := some (x, { g with session := s }) }, pt))
      | (.error .panic, _) => none
      | (.error _, _) => some none

theorem pqRecvWhisperModelFast_eq (st : PqParty) (c : List (BitVec 8)) (rc : BitVec 256) :
    pqRecvWhisperModelFast st c rc = pqRecvWhisperModel realPEParams st c rc := by
  unfold pqRecvWhisperModelFast pqRecvWhisperModel
    CryptoVerification.SignalSession.pqxdhSessionDecryptModel
  cases st.session with
  | none => rfl
  | some xg =>
    rcases xg with ⟨x, g⟩
    cases SignalMessage.tryFrom protoSignalCodec c with
    | error _ => rfl
    | ok _ => dsimp only; rw [fastPEParams_eq_realPEParams, fastExpectedAddrs_eq realPEParams]; rfl

/-! ## 4. Shared `PqParty` States & `PqxdhPartyInSpecDomain` Proofs -/

private theorem inSpecDomain_of_reach (st : PqParty)
    (hsess : ∀ x g, st.session = some (x, g) →
      ReachablePqxdhSession realPEParams st.me x g ∧ g.party = st.party)
    (hbk : ∀ e ∈ st.kyberLastResort, e.2.2.length ≤ 1)
    (hn1 : (st.signed.map (·.1)).Nodup) (hn2 : (st.oneTime.map (·.1)).Nodup)
    (hn3 : (st.kyberOneTime.map (·.1)).Nodup) (hn4 : (st.kyberLastResort.map (·.1)).Nodup) :
    PqxdhPartyInSpecDomain realPEParams st := by
  have hnonbk := encodeDir_nonBaseKeys_length_le_fileCapBytes realPEParams st
    (fun x g h => ⟨g, (hsess x g h).1, rfl⟩)
  refine ⟨fun x g h => ?_, fun f hf => ?_, hn1, hn2, hn3, hn4⟩
  · obtain ⟨hR, hp⟩ := hsess x g h
    have hlt := reachPq_encodeRecordX_length_lt_fileCapBytes hR
    unfold fileCapBytes at hlt; exact ⟨⟨g, hR, rfl, rfl⟩, hp, by omega⟩
  · by_cases hnotbk : ∀ i, f.1 ≠ baseKeysFile i
    · have hle := hnonbk f hf hnotbk; unfold fileCapBytes at hle; exact ⟨by omega, fun _ => hle⟩
    · refine ⟨?_, fun h => absurd h hnotbk⟩
      obtain ⟨i, hi⟩ : ∃ i, f.1 = baseKeysFile i := by
        by_contra h; exact hnotbk fun i hi => h ⟨i, hi⟩
      unfold encodeDir at hf
      simp only [List.mem_append, List.mem_map, List.mem_flatten] at hf
      have hni := congrArg Arm64.normalizePath hi; rw [FsEquiv.norm_baseKeysFile] at hni
      have hne_head : ∀ {a : String} {tl : List String},
          a :: tl = ["last-resort-kyber-pre-keys", toString i.toNat ++ ".base-keys"] →
          a ≠ "last-resort-kyber-pre-keys" → False := fun heq hne => by
        injection heq with hs; exact hne hs
      rcases hf with ((((((hf | hf) | hf) | hf) | hf) | hf) | hf)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
        rcases hf with rfl | rfl | rfl
        · exact absurd hni (fun h => by simp [(show Arm64.normalizePath
            CryptoVerification.SignalSession.addressFile = ["address"] by decide)] at h)
        · exact absurd hni (fun h => by simp [(show Arm64.normalizePath
            CryptoVerification.SignalSession.identityKeyPairFile = ["identity-key-pair"] by decide)] at h)
        · exact absurd hni (fun h => by simp [(show Arm64.normalizePath
            CryptoVerification.SignalSession.registrationIdFile = ["registration-id"] by decide)] at h)
      · cases hp : st.peerId <;> simp [hp] at hf; subst hf; dsimp only at hni
        rw [FsEquiv.norm_identityFile] at hni; exact absurd hni (fun h => hne_head h (by decide))
      · cases hs0 : st.session <;> simp [hs0] at hf; subst hf; dsimp only at hni
        rw [FsEquiv.norm_sessionFile] at hni; exact absurd hni (fun h => hne_head h (by decide))
      · rcases hf with ⟨⟨_, _⟩, _, rfl⟩; dsimp only at hni
        rw [FsEquiv.norm_signedPreKeyFile] at hni; exact absurd hni (fun h => hne_head h (by decide))
      · rcases hf with ⟨⟨_, _⟩, _, rfl⟩; dsimp only at hni
        rw [FsEquiv.norm_oneTimePreKeyFile] at hni; exact absurd hni (fun h => hne_head h (by decide))
      · rcases hf with ⟨⟨_, _⟩, _, rfl⟩; dsimp only at hni
        rw [FsEquiv.norm_oneTimeKyberPreKeyFile] at hni; exact absurd hni (fun h => hne_head h (by decide))
      · rcases hf with ⟨_, ⟨e, he, rfl⟩, hfl⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hfl
        rcases hfl with rfl | rfl
        · dsimp only at hni; rw [FsEquiv.norm_lastResortKyberPreKeyFile] at hni
          injection hni with _ htail; injection htail with hstr
          have hdot : '.' ∈ (toString i.toNat ++ ".base-keys").toList := by
            rw [String.toList_append, List.mem_append]; exact .inr (by decide)
          rw [← hstr, Nat.toString_eq_ofList_toDigits, String.toList_ofList] at hdot
          exact absurd (Nat.isDigit_of_mem_toDigits (by decide) (by decide) hdot) (by decide)
        · have hle1 := hbk e he
          have hbl : (CryptoVerification.SignalSession.baseKeysBytes e.2.2).length = 37 * e.2.2.length := by
            unfold CryptoVerification.SignalSession.baseKeysBytes
            induction e.2.2 with
            | nil => rfl
            | cons k ks ih =>
              simp only [List.map_cons, List.flatten_cons, List.length_append, ih, List.length_cons]
              have h4 : (CryptoVerification.SignalSession.le32 k.1).length = 4 := rfl
              have h33 : (CryptoVerification.E2E.djbKey k.2).length = 33 := by simp [CryptoVerification.E2E.djbKey]
              omega
          dsimp only; rw [hbl]; omega

def bobSt0 : PqParty where
  party := .B; me := bobMe; peerId := none; session := none
  signed := [(7#32, ⟨spk7Priv, spk7Sig, 0#64⟩)]; oneTime := []
  kyberOneTime := []; kyberLastResort := [(9#32, kpk9, [])]

def bobSt0Opk : PqParty := { bobSt0 with oneTime := [(3#32, some opk3Priv)] }

def bobPreKeys0 : ResponderPreKeySecrets where
  spkId := 7#32; spkPriv := spk7Priv; kpkId := 9#32
  kpkPub := ⟨compKyberPk, compKyberPk_length⟩; kpkSec := ⟨compKyberSk, compKyberSk_length⟩
  opk := none

def bobPreKeys0Opk : ResponderPreKeySecrets := { bobPreKeys0 with opk := some (3#32, opk3Priv) }

theorem bobSt0_inSpecDomain : PqxdhPartyInSpecDomain realPEParams bobSt0 :=
  inSpecDomain_of_reach bobSt0 (fun _ _ h => by cases h)
    (fun _ he => by simp [bobSt0] at he; subst he; decide)
    (by decide) (by decide) (by decide) (by decide)

theorem bobSt0Opk_inSpecDomain : PqxdhPartyInSpecDomain realPEParams bobSt0Opk :=
  inSpecDomain_of_reach bobSt0Opk (fun _ _ h => by cases h)
    (fun _ he => by simp [bobSt0Opk, bobSt0] at he; subst he; decide)
    (by decide) (by decide) (by decide) (by decide)

theorem aliceInit0_isSome :
    (initiateStateFast dummyUnreached .A aliceMe bobBundle initCoins0).isSome = true := by
  decide +kernel

noncomputable def aliceInit0Pair : RecordExtras × GhostState Bytes :=
  (initiateStateFast dummyUnreached .A aliceMe bobBundle initCoins0).get aliceInit0_isSome

theorem aliceInit0_eq :
    initiateState dummyUnreached realPEParams .A aliceMe bobBundle initCoins0 =
      some aliceInit0Pair := by
  rw [← initiateStateFast_eq]; exact (Option.some_get aliceInit0_isSome).symm

noncomputable def aliceSt0 : PqParty where
  party := .A; me := aliceMe; peerId := some ⟨⟨bobIdPub⟩⟩; session := some aliceInit0Pair
  signed := []; oneTime := []; kyberOneTime := []; kyberLastResort := []

theorem aliceSt0_inSpecDomain : PqxdhPartyInSpecDomain realPEParams aliceSt0 := by
  refine inSpecDomain_of_reach aliceSt0 ?_ (fun _ h => by cases h)
    (by decide) (by decide) (by decide) (by decide)
  intro x g h; simp only [aliceSt0, Option.some.injEq] at h
  have hinit : initiateState dummyUnreached realPEParams .A aliceMe bobBundle initCoins0 = some (x, g) :=
    h ▸ aliceInit0_eq
  refine ⟨ReachablePqxdhSession.initiate dummyUnreached .A aliceMe bobBundle initCoins0 x g hinit, ?_⟩
  unfold initiateState at hinit
  cases hik : SignalPqxdh.Model.initiateKeys (CryptoVerification.E2E.modelPrims dummyUnreached realPEParams)
      (initiateInput realPEParams aliceMe bobBundle initCoins0) with
  | none => simp [hik] at hinit
  | some _ =>
    simp only [hik] at hinit; split at hinit
    · cases hinit
    · simp only [Option.some.injEq, Prod.mk.injEq] at hinit; rw [← hinit.2]; rfl

def optOptIsSome {α : Type} : Option (Option α) → Bool
  | some (some _) => true
  | _ => false

def optOptGet {α : Type} : (x : Option (Option α)) → optOptIsSome x = true → α
  | some (some a), _ => a

theorem optOpt_some_get {α : Type} (x : Option (Option α)) (h : optOptIsSome x = true) :
    x = some (some (optOptGet x h)) := by
  cases x with | none => cases h | some o => cases o with | none => cases h | some _ => rfl

theorem bobRecv20_1_isSome :
    optOptIsSome (recvPrekeyStateFast dummyUnreached .B bobMe bobPreKeys0
      cleanMsg20_1 recvCoins1a) = true := by decide +kernel

noncomputable def bobSkippedTriple : RecordExtras × GhostState Bytes × Bytes :=
  optOptGet (recvPrekeyStateFast dummyUnreached .B bobMe bobPreKeys0
    cleanMsg20_1 recvCoins1a) bobRecv20_1_isSome

theorem bobRecv20_1_eq :
    recvPrekeyState dummyUnreached realPEParams .B bobMe bobPreKeys0
      cleanMsg20_1 recvCoins1a = some (some bobSkippedTriple) := by
  rw [← recvPrekeyStateFast_eq]; exact optOpt_some_get _ bobRecv20_1_isSome

noncomputable def bobStSkipped : PqParty where
  party := .B; me := bobMe; peerId := some ⟨⟨aliceIdPub⟩⟩
  session := some (bobSkippedTriple.1, bobSkippedTriple.2.1)
  signed := [(7#32, ⟨spk7Priv, spk7Sig, 0#64⟩)]; oneTime := []; kyberOneTime := []
  kyberLastResort := [(9#32, kpk9, [(7#32, baseKey1)])]

theorem bobStSkipped_inSpecDomain : PqxdhPartyInSpecDomain realPEParams bobStSkipped := by
  refine inSpecDomain_of_reach bobStSkipped ?_
    (fun _ he => by simp [bobStSkipped] at he; subst he; decide)
    (by decide) (by decide) (by decide) (by decide)
  intro x g h; simp only [bobStSkipped, Option.some.injEq] at h
  generalize ht : bobSkippedTriple = t at h ⊢
  have hrec : recvPrekeyState dummyUnreached realPEParams .B bobMe bobPreKeys0
      cleanMsg20_1 recvCoins1a = some (some t) := ht ▸ bobRecv20_1_eq
  rcases t with ⟨x0, g0, pt0⟩; rcases Prod.mk.inj h with ⟨rfl, rfl⟩
  refine ⟨ReachablePqxdhSession.recvPrekey dummyUnreached .B bobMe bobPreKeys0
    cleanMsg20_1 recvCoins1a x0 g0 pt0 hrec, ?_⟩
  unfold recvPrekeyState at hrec
  cases htf : SignalMessage.tryFrom protoSignalCodec cleanMsg20_1.inner with
  | error _ => simp [htf] at hrec
  | ok _ =>
    simp only [htf] at hrec; split at hrec
    · cases hrec
    · split at hrec
      · cases hrec
      · split at hrec
        · simp only [Option.some.injEq, Prod.mk.injEq] at hrec; rw [← hrec.2.1]; rfl
        · cases hrec
        · cases hrec

/-! ## 5. Certified Clean-Model Outcomes for All 13 Target Bugs -/

theorem clean_highBitMsg0_rejects :
    pqRecvPrekeyModel dummyUnreached realPEParams bobSt0 highBitMsg0 recvCoins0 = some none :=
  pqRecvPrekeyModel_none_of_highbit_baseKey dummyUnreached realPEParams
    bobSt0 rfl highBitMsg0 recvCoins0 (by decide)

theorem clean_cleanMsg0_isSome :
    optOptIsSome (recvPrekeyStateFast dummyUnreached .B bobMe bobPreKeys0
      cleanMsg0 recvCoins0) = true := by decide +kernel

theorem clean_cleanMsgOpk0_isSome :
    optOptIsSome (recvPrekeyStateFast dummyUnreached .B bobMe bobPreKeys0Opk
      cleanMsgOpk0 recvCoins0) = true := by decide +kernel

private theorem pqRecvPrekeyModel_bob_eq {st : PqParty} {pk : ResponderPreKeySecrets}
    {m : PreKeyMessageFields} {rc : BitVec 256}
    (hsome : optOptIsSome (recvPrekeyStateFast dummyUnreached .B bobMe pk m rc) = true)
    (htf : (SignalMessage.tryFrom protoSignalCodec m.inner).isOk = true)
    (hpk : CryptoVerification.SignalSession.preKeysNamedBy st m = some pk)
    (hmk : CryptoVerification.SignalSession.markKyberUsed st m =
      some { st with kyberLastResort := [(9#32, kpk9, [(7#32, baseKey0)])] })
    (htr : st.trusts ⟨⟨m.idPub⟩⟩ = true) (hsess : st.session = none)
    (hparty : st.party = .B) (hme : st.me = bobMe) :
    let res := optOptGet _ hsome
    pqRecvPrekeyModel dummyUnreached realPEParams st m rc =
      some (some ({ CryptoVerification.SignalSession.removeOpk
          { st with kyberLastResort := [(9#32, kpk9, [(7#32, baseKey0)])] } m with
        peerId := some ⟨⟨m.idPub⟩⟩, session := some (res.1, res.2.1) }, res.2.2)) := by
  dsimp only
  have hrec : recvPrekeyState dummyUnreached realPEParams .B bobMe pk m rc =
      some (some (optOptGet _ hsome)) := by
    rw [← recvPrekeyStateFast_eq]; exact optOpt_some_get _ hsome
  unfold pqRecvPrekeyModel
  cases hparse : SignalMessage.tryFrom protoSignalCodec m.inner with
  | error _ => rw [hparse] at htf; cases htf
  | ok _ => simp only [htr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hsess, hpk, hparty, hme, hrec, hmk]

private theorem clean_cleanMsg0_eq :
    let res := optOptGet _ clean_cleanMsg0_isSome
    pqRecvPrekeyModel dummyUnreached realPEParams bobSt0 cleanMsg0 recvCoins0 =
      some (some ({ bobSt0 with
        peerId := some ⟨⟨cleanMsg0.idPub⟩⟩, session := some (res.1, res.2.1),
        kyberLastResort := [(9#32, kpk9, [(7#32, baseKey0)])] }, res.2.2)) := by
  refine pqRecvPrekeyModel_bob_eq clean_cleanMsg0_isSome (by decide +kernel)
    (by simp [bobSt0, cleanMsg0, bobPreKeys0, CryptoVerification.SignalSession.preKeysNamedBy, kpk9])
    (by unfold CryptoVerification.SignalSession.markKyberUsed
        simp only [bobSt0, cleanMsg0, List.lookup, beq_self_eq_true, List.not_mem_nil, or_false,
          fileCapBytes, List.length_nil, Nat.mul_zero]
        have hcap : ¬ (0 > 2 ^ 21) := by decide
        simp only [hcap, ↓reduceIte, List.map_cons, List.map_nil, List.nil_append])
    rfl rfl rfl rfl

private theorem clean_cleanMsgOpk0_eq :
    let res := optOptGet _ clean_cleanMsgOpk0_isSome
    pqRecvPrekeyModel dummyUnreached realPEParams bobSt0Opk cleanMsgOpk0 recvCoins0 =
      some (some ({ CryptoVerification.SignalSession.removeOpk
          { bobSt0Opk with kyberLastResort := [(9#32, kpk9, [(7#32, baseKey0)])] } cleanMsgOpk0 with
        peerId := some ⟨⟨cleanMsgOpk0.idPub⟩⟩, session := some (res.1, res.2.1) }, res.2.2)) :=
  pqRecvPrekeyModel_bob_eq clean_cleanMsgOpk0_isSome (by decide +kernel)
    (by simp [bobSt0Opk, bobSt0, cleanMsgOpk0, cleanMsg0, bobPreKeys0Opk, bobPreKeys0,
      CryptoVerification.SignalSession.preKeysNamedBy, kpk9])
    (by unfold CryptoVerification.SignalSession.markKyberUsed
        simp only [bobSt0Opk, bobSt0, cleanMsgOpk0, cleanMsg0, List.lookup, beq_self_eq_true,
          List.not_mem_nil, or_false, fileCapBytes, List.length_nil, Nat.mul_zero]
        have hcap : ¬ (0 > 2 ^ 21) := by decide
        simp only [hcap, ↓reduceIte, List.map_cons, List.map_nil, List.nil_append])
    rfl rfl rfl rfl

theorem clean_cleanMsg0_accepts :
    ∃ st' out, pqRecvPrekeyModel dummyUnreached realPEParams bobSt0 cleanMsg0 recvCoins0 =
      some (some (st', out)) := ⟨_, _, clean_cleanMsg0_eq⟩

theorem clean_cleanMsgOpk0_accepts :
    ∃ st' out, pqRecvPrekeyModel dummyUnreached realPEParams bobSt0Opk cleanMsgOpk0 recvCoins0 =
      some (some (st', out)) := ⟨_, _, clean_cleanMsgOpk0_eq⟩

theorem clean_aliceSt0_send_isSome :
    optOptIsSome (pqSendModelFast aliceSt0 helloBobBytes sendCoins0.toList) = true := by
  decide +kernel

noncomputable def cleanAliceSend0Pair : PqParty × List (BitVec 8) :=
  optOptGet (pqSendModelFast aliceSt0 helloBobBytes sendCoins0.toList) clean_aliceSt0_send_isSome

theorem clean_aliceSt0_send_eq :
    pqSendModel realPEParams aliceSt0 helloBobBytes sendCoins0.toList =
      some (some cleanAliceSend0Pair) := by
  rw [← pqSendModelFast_eq]; exact optOpt_some_get _ clean_aliceSt0_send_isSome

theorem clean_bobStSkipped_whisper_isSome :
    optOptIsSome (pqRecvWhisperModelFast bobStSkipped cleanMsg20_0.inner recvCoins1b) = true := by
  decide +kernel

noncomputable def cleanBobWhisperPair : PqParty × List (BitVec 8) :=
  optOptGet (pqRecvWhisperModelFast bobStSkipped cleanMsg20_0.inner recvCoins1b)
    clean_bobStSkipped_whisper_isSome

theorem clean_bobStSkipped_whisper_eq :
    pqRecvWhisperModel realPEParams bobStSkipped cleanMsg20_0.inner recvCoins1b =
      some (some cleanBobWhisperPair) := by
  rw [← pqRecvWhisperModelFast_eq]; exact optOpt_some_get _ clean_bobStSkipped_whisper_isSome

def optOptIsSomeNone {α : Type} : Option (Option α) → Bool
  | some none => true
  | _ => false

theorem eq_some_none_of_optOptIsSomeNone {α : Type} (x : Option (Option α))
    (h : optOptIsSomeNone x = true) : x = some none := by
  cases x with | none => cases h | some o => cases o with | none => rfl | some _ => cases h

theorem clean_splicedMsgWeak_rejects_raw_bool :
    optOptIsSomeNone (recvPrekeyStateFast dummyUnreached .B bobMe bobPreKeys0
      splicedMsgWeak recvCoinsWeak) = true := by decide +kernel

theorem clean_splicedMsgWeak_rejects_raw :
    recvPrekeyStateFast dummyUnreached .B bobMe bobPreKeys0 splicedMsgWeak recvCoinsWeak =
      some none :=
  eq_some_none_of_optOptIsSomeNone _ clean_splicedMsgWeak_rejects_raw_bool

theorem clean_splicedMsgWeak_rejects :
    pqRecvPrekeyModel dummyUnreached realPEParams { bobStSkipped with session := none }
      splicedMsgWeak recvCoinsWeak = some none := by
  have hrec : recvPrekeyState dummyUnreached realPEParams .B bobMe bobPreKeys0
      splicedMsgWeak recvCoinsWeak = some none := by
    rw [← recvPrekeyStateFast_eq]; exact clean_splicedMsgWeak_rejects_raw
  unfold pqRecvPrekeyModel
  have htr : ({ bobStSkipped with session := none }).trusts ⟨⟨splicedMsgWeak.idPub⟩⟩ = true := by
    simp [bobStSkipped, splicedMsgWeak, PqParty.trusts]
  have hpk : CryptoVerification.SignalSession.preKeysNamedBy { bobStSkipped with session := none }
      splicedMsgWeak = some bobPreKeys0 := by
    simp [bobStSkipped, splicedMsgWeak, bobPreKeys0,
      CryptoVerification.SignalSession.preKeysNamedBy, kpk9]
  cases SignalMessage.tryFrom protoSignalCodec splicedMsgWeak.inner with
  | error _ => rfl
  | ok _ =>
    dsimp only; rw [htr, hpk]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      show bobStSkipped.party = .B from rfl, show bobStSkipped.me = bobMe from rfl, hrec]

theorem bobStSkipped_noMatch_splicedMsgWeak :
    ¬ PqSessionMatches bobSkippedTriple.1 bobSkippedTriple.2.1 splicedMsgWeak := by
  have hbase : bobSkippedTriple.1.aliceBaseKey = CryptoVerification.E2E.djbKey baseKey1 := by
    have hrec := bobRecv20_1_eq; unfold recvPrekeyState at hrec
    cases htf : SignalMessage.tryFrom protoSignalCodec cleanMsg20_1.inner with
    | error _ => simp [htf] at hrec
    | ok _ =>
      simp only [htf] at hrec; split at hrec
      · cases hrec
      · split at hrec
        · cases hrec
        · split at hrec
          · simp only [Option.some.injEq] at hrec; rw [← congrArg Prod.fst hrec]; rfl
          · cases hrec
          · cases hrec
  intro hm
  exact (by decide : CryptoVerification.E2E.djbKey baseKey1 ≠
    CryptoVerification.E2E.djbKey baseKeyWeak) (hbase ▸ hm.1)

/-! ## 6. Single-Call Tier 1a Refutation Entrypoints for All 13 Bugs -/

private theorem filesOf_pqRecvInputs_append_encodeDir_eq (st st' : PqParty) (inp : List (BitVec 8))
    (rc : BitVec 256) (p : String) {v : List (BitVec 8)}
    (hp : FsEquiv.isCliFsKeyBool (Arm64.normalizePath p) = true)
    (hv : FsEquiv.filesLookup (encodeDir realPEParams st') (Arm64.normalizePath p) = some v) :
    filesOf ((pqRecvInputs realPEParams st inp rc).files ++ encodeDir realPEParams st') p =
      some v := by
  have h1 : ∀ f ∈ (pqRecvInputs realPEParams st inp rc).files,
      FsEquiv.isCliFsKeyBool (Arm64.normalizePath f.1) = true := fun f hf => by
    unfold pqRecvInputs CryptoVerification.SignalSession.pqInputs at hf
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with hf | rfl
    · exact (FsEquiv.encodeDir_keys_valid realPEParams st f hf).1
    · dsimp only; decide
  have h2 : ∀ f ∈ encodeDir realPEParams st',
      FsEquiv.isCliFsKeyBool (Arm64.normalizePath f.1) = true :=
    fun f hf => (FsEquiv.encodeDir_keys_valid realPEParams st' f hf).1
  rw [FsEquiv.filesOf_append_cliKeys h1 h2, FsEquiv.filesOf_eq_filesLookup h2 hp, hv]

/-- `Natural/Bug03` & `Historical/SmallSubgroup`: mutant accepts `highBitMsg0`
(`exit 0`), while clean rejects (`exit 1`). -/
theorem refute_highBit_accept {bytes : List (BitVec 8)} {elf : ElfImage}
    (hParse : ElfImage.parse bytes = .ok elf)
    {out : List (BitVec 8)} {fs : String → Option (List (BitVec 8))}
    (hrun : cliRun elf (pqRecvInputs realPEParams bobSt0
      (wirePrekey :: highBitMsg0.bytes) recvCoins0) = some (.exited 0 out fs)) :
    BinaryRefinementRefuted bytes :=
  refute_direct_recvPrekey_accept_vs_reject hParse dummyUnreached bobSt0
    bobSt0_inSpecDomain highBitMsg0 recvCoins0 (by decide) (by decide +kernel)
    (fun _ _ h => by cases h) clean_highBitMsg0_rejects hrun

/-- `Natural/Bug02` & `Natural/Bug19`: mutant rejects `cleanMsg0` (`exit 1`),
while clean accepts (`exit 0`). -/
theorem refute_cleanMsg0_reject {bytes : List (BitVec 8)} {elf : ElfImage}
    (hParse : ElfImage.parse bytes = .ok elf)
    {out : List (BitVec 8)} {fs : String → Option (List (BitVec 8))}
    (hrun : cliRun elf (pqRecvInputs realPEParams bobSt0
      (wirePrekey :: cleanMsg0.bytes) recvCoins0) = some (.exited 1 out fs)) :
    BinaryRefinementRefuted bytes := by
  refine refute_direct_recvPrekey hParse dummyUnreached bobSt0 bobSt0_inSpecDomain
    cleanMsg0 recvCoins0 (by decide) (by decide +kernel) (fun _ _ h => by cases h) hrun ?_
  rw [clean_cleanMsg0_eq]; intro heq; cases heq

/-- `Natural/Bug31`: mutant rejects `cleanMsgOpk0` (`exit 1`), while clean
accepts (`exit 0`). -/
theorem refute_cleanMsgOpk0_reject {bytes : List (BitVec 8)} {elf : ElfImage}
    (hParse : ElfImage.parse bytes = .ok elf)
    {out : List (BitVec 8)} {fs : String → Option (List (BitVec 8))}
    (hrun : cliRun elf (pqRecvInputs realPEParams bobSt0Opk
      (wirePrekey :: cleanMsgOpk0.bytes) recvCoins0) = some (.exited 1 out fs)) :
    BinaryRefinementRefuted bytes := by
  refine refute_direct_recvPrekey hParse dummyUnreached bobSt0Opk bobSt0Opk_inSpecDomain
    cleanMsgOpk0 recvCoins0 (by decide) (by decide +kernel) (fun _ _ h => by cases h) hrun ?_
  rw [clean_cleanMsgOpk0_eq]; intro heq; cases heq

/-- `Natural/Bug25`, `Natural/Bug18`, `Historical/WrongSenderUks`, &
`Historical/WrongReceiverUks`: mutant `send` on `aliceSt0` produces stdout
different from `cleanAliceSend0Pair.2`. -/
theorem refute_aliceSt0_send_ne_wire {bytes : List (BitVec 8)} {elf : ElfImage}
    (hParse : ElfImage.parse bytes = .ok elf)
    {out : List (BitVec 8)} {fs : String → Option (List (BitVec 8))}
    (hrun : cliRun elf (pqSendInputs realPEParams aliceSt0 helloBobBytes sendCoins0) =
      some (.exited 0 out fs))
    (hne : out ≠ cleanAliceSend0Pair.2) : BinaryRefinementRefuted bytes := by
  refine refute_direct_send hParse aliceSt0 aliceSt0_inSpecDomain helloBobBytes
    sendCoins0 (by decide) hrun ?_
  rw [clean_aliceSt0_send_eq]; intro heq
  dsimp only [pqxdhExpectedOutcome, CryptoVerification.SignalSession.observe, Option.map] at heq
  injection heq with _ hout _; exact hne hout

private theorem filesLookup_encodeDir_opk3 (st' : PqParty)
    (hot : st'.oneTime = [(3#32, none)]) (hkot : st'.kyberOneTime = [])
    (hklr : st'.kyberLastResort = [(9#32, kpk9, [(7#32, baseKey0)])]) :
    FsEquiv.filesLookup (encodeDir realPEParams st')
      (Arm64.normalizePath (oneTimePreKeyFile 3#32)) = some [] := by
  unfold encodeDir; rw [hot, hkot, hklr]
  have h1 : (Arm64.normalizePath (baseKeysFile 9#32) ==
      Arm64.normalizePath (oneTimePreKeyFile 3#32)) = false := by
    rw [FsEquiv.norm_baseKeysFile, FsEquiv.norm_oneTimePreKeyFile]; rfl
  have h2 : (Arm64.normalizePath (CryptoVerification.SignalSession.lastResortKyberPreKeyFile 9#32) ==
      Arm64.normalizePath (oneTimePreKeyFile 3#32)) = false := by
    rw [FsEquiv.norm_lastResortKyberPreKeyFile, FsEquiv.norm_oneTimePreKeyFile]; rfl
  simp [FsEquiv.filesLookup_append, FsEquiv.filesLookup, h1, h2]

private theorem filesLookup_encodeDir_sessA (st' : PqParty)
    {ex : RecordExtras} {gs : GhostState Bytes}
    (hp : st'.party = .B) (hs : st'.session = some (ex, gs))
    (hsg : st'.signed = bobSt0.signed) (hot : st'.oneTime = [])
    (hkot : st'.kyberOneTime = [])
    (hklr : st'.kyberLastResort = [(9#32, kpk9, [(7#32, baseKey0)])]) :
    FsEquiv.filesLookup (encodeDir realPEParams st')
      (Arm64.normalizePath (sessionFile (partyAddress .A))) =
      some (encodeRecordUnderExtras (fun _ => ex) gs) := by
  unfold encodeDir; rw [hp, hs, hsg, hot, hkot, hklr]
  have h1 : (Arm64.normalizePath (baseKeysFile 9#32) ==
      Arm64.normalizePath (sessionFile (partyAddress .A))) = false := by
    rw [FsEquiv.norm_baseKeysFile, FsEquiv.norm_sessionFile]; rfl
  have h2 : (Arm64.normalizePath (CryptoVerification.SignalSession.lastResortKyberPreKeyFile 9#32) ==
      Arm64.normalizePath (sessionFile (partyAddress .A))) = false := by
    rw [FsEquiv.norm_lastResortKyberPreKeyFile, FsEquiv.norm_sessionFile]; rfl
  have h3 : (Arm64.normalizePath (CryptoVerification.SignalSession.signedPreKeyFile 7#32) ==
      Arm64.normalizePath (sessionFile (partyAddress .A))) = false := by
    rw [FsEquiv.norm_signedPreKeyFile, FsEquiv.norm_sessionFile]; rfl
  simp [Party.other, FsEquiv.filesLookup_append, FsEquiv.filesLookup, bobSt0, h1, h2, h3]

/-- `Natural/Bug33`: mutant accepts `cleanMsgOpk0` without clearing
`oneTimePreKeyFile 3#32` (`fs (oneTimePreKeyFile 3#32) ≠ some []`). -/
theorem refute_cleanMsgOpk0_keeps_opk {bytes : List (BitVec 8)} {elf : ElfImage}
    (hParse : ElfImage.parse bytes = .ok elf)
    {out : List (BitVec 8)} {fs : String → Option (List (BitVec 8))}
    (hrun : cliRun elf (pqRecvInputs realPEParams bobSt0Opk
      (wirePrekey :: cleanMsgOpk0.bytes) recvCoins0) = some (.exited 0 out fs))
    (hkeep : fs (oneTimePreKeyFile 3#32) ≠ some []) : BinaryRefinementRefuted bytes := by
  refine refute_direct_recvPrekey hParse dummyUnreached bobSt0Opk bobSt0Opk_inSpecDomain
    cleanMsgOpk0 recvCoins0 (by decide) (by decide +kernel) (fun _ _ h => by cases h) hrun ?_
  rw [clean_cleanMsgOpk0_eq]; intro heq
  dsimp only [pqxdhExpectedOutcome, CryptoVerification.SignalSession.observe, Option.map] at heq
  injection heq with _ _ hfs
  apply hkeep; rw [hfs]
  refine filesOf_pqRecvInputs_append_encodeDir_eq _ _ _ _ _
    (by rw [FsEquiv.norm_oneTimePreKeyFile]; rfl) ?_
  exact filesLookup_encodeDir_opk3 _
    (by simp [CryptoVerification.SignalSession.removeOpk, bobSt0Opk, bobSt0, cleanMsgOpk0]) rfl rfl

/-- `Natural/Bug22`: mutant accepts `cleanMsg0` with a session file differing
from clean `pqRecvPrekeyModel`'s session file. -/
theorem refute_cleanMsg0_session_ne {bytes : List (BitVec 8)} {elf : ElfImage}
    (hParse : ElfImage.parse bytes = .ok elf)
    {out : List (BitVec 8)} {fs : String → Option (List (BitVec 8))}
    (hrun : cliRun elf (pqRecvInputs realPEParams bobSt0
      (wirePrekey :: cleanMsg0.bytes) recvCoins0) = some (.exited 0 out fs))
    (hne : fs (sessionFile (partyAddress .A)) ≠
      some (encodeRecordUnderExtras
        (fun _ => (optOptGet _ clean_cleanMsg0_isSome).1)
        (optOptGet _ clean_cleanMsg0_isSome).2.1)) : BinaryRefinementRefuted bytes := by
  refine refute_direct_recvPrekey hParse dummyUnreached bobSt0 bobSt0_inSpecDomain
    cleanMsg0 recvCoins0 (by decide) (by decide +kernel) (fun _ _ h => by cases h) hrun ?_
  rw [clean_cleanMsg0_eq]; intro heq
  dsimp only [pqxdhExpectedOutcome, CryptoVerification.SignalSession.observe, Option.map] at heq
  injection heq with _ _ hfs
  apply hne; rw [hfs]
  refine filesOf_pqRecvInputs_append_encodeDir_eq _ _ _ _ _
    (by rw [FsEquiv.norm_sessionFile]; rfl) ?_
  exact filesLookup_encodeDir_sessA _ rfl rfl rfl rfl rfl rfl

/-- `Natural/Bug20`: mutant whisper-`recv` of delayed counter `0` on
`bobStSkipped` writes a session file different from clean
`cleanBobWhisperPair.1`. -/
theorem refute_bobStSkipped_session_ne {bytes : List (BitVec 8)} {elf : ElfImage}
    (hParse : ElfImage.parse bytes = .ok elf)
    {out : List (BitVec 8)} {fs : String → Option (List (BitVec 8))}
    (hrun : cliRun elf (pqRecvInputs realPEParams bobStSkipped
      (wireWhisper :: cleanMsg20_0.inner) recvCoins1b) = some (.exited 0 out fs))
    (hne : fs (sessionFile (partyAddress .A)) ≠
      filesOf ((pqRecvInputs realPEParams bobStSkipped
        (wireWhisper :: cleanMsg20_0.inner) recvCoins1b).files ++
        encodeDir realPEParams cleanBobWhisperPair.1) (sessionFile (partyAddress .A))) :
    BinaryRefinementRefuted bytes := by
  refine refute_direct_recvWhisper hParse bobStSkipped bobStSkipped_inSpecDomain
    cleanMsg20_0.inner recvCoins1b (by decide) hrun ?_
  rw [clean_bobStSkipped_whisper_eq]; intro heq
  dsimp only [pqxdhExpectedOutcome, CryptoVerification.SignalSession.observe, Option.map] at heq
  injection heq with _ _ hfs; exact hne (congrFun hfs _)

/-- `Historical/WeakState`: mutant accepts `splicedMsgWeak` (`exit 0`) on
`bobStSkipped` via old-session fallback, while clean rejects (`exit 1`). -/
theorem refute_splicedMsgWeak_accept {bytes : List (BitVec 8)} {elf : ElfImage}
    (hParse : ElfImage.parse bytes = .ok elf)
    {out : List (BitVec 8)} {fs : String → Option (List (BitVec 8))}
    (hrun : cliRun elf (pqRecvInputs realPEParams bobStSkipped
      (wirePrekey :: splicedMsgWeak.bytes) recvCoinsWeak) = some (.exited 0 out fs)) :
    BinaryRefinementRefuted bytes := by
  refine refute_direct_recvPrekey_noMatch hParse dummyUnreached bobStSkipped
    bobStSkipped_inSpecDomain rfl splicedMsgWeak recvCoinsWeak (by decide)
    (by decide +kernel) bobStSkipped_noMatch_splicedMsgWeak hrun ?_
  rw [clean_splicedMsgWeak_rejects]; intro hbad; cases hbad

end BugInjection.Proofs.Computational.Tier1a.Witnesses
