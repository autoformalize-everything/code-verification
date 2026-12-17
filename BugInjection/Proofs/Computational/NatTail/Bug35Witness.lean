/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.ComputationalDisproof
public import LibsignalBinary.Specifications.SignalSession.CliBinaryPq
public import BugInjection.Proofs.Computational.NatTail.SharedInitWitness
public import BugInjection.Proofs.Computational.Tier1b.WitnessCommon
import Computational.Proofs.SignalWireRoundTrip
import Computational.Proofs.E2E.Pqxdh.FirstMessageRoundtrip
import LibsignalBinary.Proofs.ProtoCodecRoundTrip
import LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip

/-!
# Image-Free Computational Witness for `Natural/Bug35` (`NatTail.Bug35Witness`)

Constructs an existing-session PreKey witness `(nat35StA, nat35Pksm)` and parameterized
initial-chain whisper/prekey messages (`natWhisperMsgBytes verByte`, shared with `Bug37Witness`
and `Nat39Witness`):
- `nat35StA` is Alice's post-`init` state `natStA1` with a rotated/untrusted stored peer identity
  (`nat35UntrustedId ≠ natBundleB.idPub`), still in `PqxdhPartyInSpecDomain realPEParams`.
- `nat35Pksm` wraps a valid version-4 `SignalMessage` (`nat35MsgBytes`, plaintext `[0x42#8]`) in
  a canonical `PreKeyMessageFields` matching `(natXA, natGA)` with `idPub = natBundleB.idPub`.
- Clean `pqRecvPrekeyModel` rejects immediately (`!nat35StA.trusts idB` → exit `1`, empty stdout),
  whereas `Natural/Bug35` promotes the existing session and decrypts `nat35MsgBytes` to `[0x42#8]`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Computational.NatTail.Bug35Witness

open Arm64.Process (ElfImage)
open CryptoGames.LibsignalSession (
  ChainKey IdentityKey MessageType Mut ProtoSignalMessage PublicKey
  SessionState SignalMessage TripleRatchet aesCbcDecrypt aesCbcEncrypt
  computeMac currentVersion macLength preKyberVersion
)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.E2E (
  Bytes PreKeyMessageFields UnreachedPqxdhPrimitives djbKey initiateState
  keyPairOf pqxdhSessionParams pqxdhSpqrSession wirePrekey
)
open CryptoVerification.SignalSession (
  Inputs Outcome PqParty PqSessionMatches PqxdhPartyInSpecDomain cliRun
  pqRecvInputs pqRecvPrekeyModel pqxdhExpectedOutcome realCrypto realPEParams stdinCapBytes
)
open CryptoVerification.LibsignalSession (
  publicKey_deserialize_serialize publicKey_serialize_length
)
open LibsignalBinary.Proofs.HookDischarge.CryptoAes.Aes256Roundtrip (aes256Dec_aes256Enc)
open BugInjection.Computational (BinaryRefinementRefuted)
open BugInjection.Proofs.Computational.Tier1b.WitnessCommon (
  computeMac_length_8 encodeBytesField_length_le encodeUint32Field_length_le
  mut_exec_bind mut_exec_consume0 mut_exec_ensure0 mut_exec_fromSessionState mut_exec_get
  mut_exec_liftE mut_exec_modify mut_exec_onRatchet mut_exec_pure
  pqParty_in_domain_of_reachable preKeyMessageFields_bytes_length_le spqr_recv_v1_empty_ok
)
open BugInjection.Proofs.Computational.NatTail.SharedInitWitness (
  natBundleB natGA natMeA natStA1 natXA nat_init_spec nat_stA1_in_domain
)

attribute [local irreducible] CryptoGames.MLKEM.kyber1024KeyPair
  CryptoGames.MLKEM.kyber1024KemKeyGen
  CryptoGames.MLKEM.kyber1024EncapsVec CryptoGames.MLKEM.kyber1024DecapsVec
  CryptoGames.MLKEM.mlkem768Incremental
  CryptoGames.RFC7748.x25519Ref CryptoGames.RFC7748.x25519PubFromSecretRef
  CryptoGames.XEdDSA.realXeddsaSign CryptoGames.SHA512.sha512CompressState
  CryptoVerification.LibsignalSpqrV1.sha256Compress
  CryptoGames.AES256.aes256Enc CryptoGames.AES256.aes256Dec
  CryptoGames.MLKEM.toByteVec CryptoVerification.E2E.fitVec
  CryptoVerification.LibsignalSpqrV1.spqrV1Init

/-! ## 1. Single-Call `recv` PreKey Refutation Carrier -/

/-- A single `recv` PreKey (`3 || m.bytes`) execution on a domain-valid `PqParty` whose session
matches `m` and whose `cliRun elf` outcome differs from `pqxdhExpectedOutcome` unconditionally
proves `BinaryRefinementRefuted bytes`. -/
theorem binaryRefinementRefuted_of_recv_prekey_ne {bytes : List (BitVec 8)}
    {elf : ElfImage} (hParse : ElfImage.parse bytes = .ok elf)
    (st : PqParty) (hDom : PqxdhPartyInSpecDomain realPEParams st)
    (m : PreKeyMessageFields) (hmIn : m.inner.length + 2048 < 2 ^ 32)
    (hMatch : ∀ x g, st.session = some (x, g) → PqSessionMatches x g m)
    (hmCap : (wirePrekey :: m.bytes).length ≤ stdinCapBytes)
    (rc : BitVec 256) {o : Outcome}
    (hRun : cliRun elf (pqRecvInputs realPEParams st (wirePrekey :: m.bytes) rc) = some o)
    (hNe : ∀ X : UnreachedPqxdhPrimitives,
      o ≠ pqxdhExpectedOutcome realPEParams
        (pqRecvInputs realPEParams st (wirePrekey :: m.bytes) rc)
        (pqRecvPrekeyModel X realPEParams st m rc)) :
    BinaryRefinementRefuted bytes :=
  BugInjection.Proofs.Computational.Tier1b.WitnessCommon.binaryRefinementRefuted_of_recv_prekey_ne
    hParse st hDom m hmIn hMatch hmCap rc hRun hNe

/-! ## 2. Untrusted Peer State (`nat35StA`) & Parameterized Inner `SignalMessage` -/

/-- Bit-flipped peer identity stored on disk (valid 33-byte DJB key, strictly distinct
from Bob's identity key `natBundleB.idPub` at byte 0). -/
@[expose] noncomputable def nat35UntrustedId : IdentityKey :=
  ⟨⟨List.Vector.ofFn fun i => natBundleB.idPub.get i ^^^ 1#8⟩⟩

/-- Alice's post-`init` state with rotated/untrusted `peerId = some nat35UntrustedId`. -/
@[expose] noncomputable def nat35StA : PqParty :=
  { natStA1 with peerId := some nat35UntrustedId }

private theorem nat35_idB_ne_untrusted :
    (⟨⟨natBundleB.idPub⟩⟩ : IdentityKey) ≠ nat35UntrustedId := by
  intro heq
  have hbytes := congrArg (fun k => k.publicKey.bytes.get ⟨0, by decide⟩) heq
  dsimp only [nat35UntrustedId] at hbytes
  rw [List.Vector.get_ofFn] at hbytes
  exact (by decide : ∀ b : BitVec 8, b ≠ b ^^^ 1#8) _ hbytes

/-- `nat35StA` rejects Bob's identity key `natBundleB.idPub` in `PqParty.trusts`. -/
theorem nat35_untrusted : nat35StA.trusts ⟨⟨natBundleB.idPub⟩⟩ = false := by
  unfold CryptoVerification.SignalSession.PqParty.trusts; dsimp only [nat35StA]
  exact decide_eq_false (Ne.symm nat35_idB_ne_untrusted)

/-- `nat35StA` lies in `PqxdhPartyInSpecDomain realPEParams`. -/
theorem nat35_stA_in_domain : PqxdhPartyInSpecDomain realPEParams nat35StA := by
  obtain ⟨_, _, _, _, hinit, hparty, _, _⟩ := nat_init_spec
  exact pqParty_in_domain_of_reachable .A natMeA nat35UntrustedId natXA natGA
    (.initiate _ .A natMeA natBundleB _ natXA natGA hinit) hparty

/-- Valid 4-byte V1 SPQR message (`version = 1, epoch = 1, index = 0, payload = .none`). -/
@[expose] def nat35PqMsg : List (BitVec 8) := [1#8, 1#8, 0#8, 0#8]

/-- Concrete 1-byte plaintext (`"B"`). -/
@[expose] def nat35Plaintext : List (BitVec 8) := [0x42#8]

@[expose] noncomputable def nat35Ck0 : BitVec 256 :=
  Classical.choose (Classical.choose_spec nat_init_spec)

theorem nat35_init_spec :
    ∃ (pA : CryptoGames.Ratchet.RootKey × CryptoGames.Ratchet.ChainKey)
      (pqr0 : BitVec 256) (ephA : CryptoGames.LibsignalSession.KeyPair),
      natGA.party = .A ∧
      natGA.session =
        (((SessionState.new currentVersion
            ⟨(keyPairOf realPEParams.C natMeA.idPriv).publicKey⟩
            ⟨⟨natBundleB.idPub⟩⟩ pA.1
            ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
          ⟨natBundleB.spkPub⟩ ⟨nat35Ck0, 0#32⟩).setSenderChain
          ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage := by
  obtain ⟨pqr0, ephA, _, hp, _, hs⟩ := Classical.choose_spec (Classical.choose_spec nat_init_spec)
  exact ⟨Classical.choose nat_init_spec, pqr0, ephA, hp, hs⟩

@[expose] noncomputable def nat35IdA : IdentityKey :=
  ⟨(keyPairOf realPEParams.C natMeA.idPriv).publicKey⟩

@[expose] noncomputable def nat35IdB : IdentityKey := ⟨⟨natBundleB.idPub⟩⟩

@[expose] noncomputable def nat35Mk : CryptoGames.LibsignalSession.MessageKeys :=
  ((⟨nat35Ck0, 0#32⟩ : ChainKey).messageKeys realCrypto.F).generateKeys realCrypto.F none

@[expose] noncomputable def nat35Ct : List (BitVec 8) :=
  aesCbcEncrypt realCrypto.E nat35Mk.cipherKey nat35Mk.iv nat35Plaintext

@[expose] noncomputable def nat35Proto : ProtoSignalMessage :=
  { ratchetKey := some (⟨natBundleB.spkPub⟩ : PublicKey).serialize
    counter := some 0#32, previousCounter := some 0#32
    ciphertext := some nat35Ct, pqRatchet := some nat35PqMsg, addresses := none }

/-- Pre-MAC bytes starting with version byte `verByte`. -/
@[expose] noncomputable def natWhisperContent (verByte : BitVec 8) : List (BitVec 8) :=
  verByte :: protoSignalCodec.encode nat35Proto

@[expose] noncomputable def natWhisperMac (verByte : BitVec 8) : List (BitVec 8) :=
  computeMac realCrypto.F nat35IdB nat35IdA nat35Mk.macKey (natWhisperContent verByte)

/-- Concrete `SignalMessage` wire bytes with leading version byte `verByte`. -/
@[expose] noncomputable def natWhisperMsgBytes (verByte : BitVec 8) : List (BitVec 8) :=
  natWhisperContent verByte ++ natWhisperMac verByte

/-- Parsed `SignalMessage` corresponding to `natWhisperMsgBytes verByte`. -/
@[expose] noncomputable def natWhisperInnerSm (verByte : BitVec 8) : SignalMessage :=
  { messageVersion := currentVersion
    senderRatchetKey := ⟨natBundleB.spkPub⟩
    counter := 0#32, previousCounter := 0#32
    ciphertext := nat35Ct, pqRatchet := nat35PqMsg, addresses := none
    serialized := natWhisperMsgBytes verByte }

/-- Concrete version-`0x44` `SignalMessage` wire bytes for `Natural/Bug35`. -/
@[expose] noncomputable def nat35MsgBytes : List (BitVec 8) := natWhisperMsgBytes 0x44#8

/-- Parsed `SignalMessage` corresponding to `nat35MsgBytes`. -/
@[expose] noncomputable def nat35InnerSm : SignalMessage := natWhisperInnerSm 0x44#8

theorem nat35InnerSm_version : nat35InnerSm.messageVersion = currentVersion := rfl
theorem nat35InnerSm_serialized : nat35InnerSm.serialized = nat35MsgBytes := rfl
theorem nat35InnerSm_pqRatchet : nat35InnerSm.pqRatchet = nat35PqMsg := rfl

private theorem nat35Ct_length : nat35Ct.length = 16 := by
  unfold nat35Ct; rw [CryptoVerification.E2E.aesCbcEncrypt_length]; decide

theorem nat35InnerSm_ciphertext_len : nat35InnerSm.ciphertext.length = 16 := nat35Ct_length

private theorem natWhisperMac_length (verByte : BitVec 8) : (natWhisperMac verByte).length = 8 :=
  computeMac_length_8 _ _ _ _ _

theorem natWhisperMsgBytes_len (verByte : BitVec 8) :
    9 ≤ (natWhisperMsgBytes verByte).length ∧ (natWhisperMsgBytes verByte).length ≤ 300 := by
  have hproto_le : (protoSignalCodec.encode nat35Proto).length ≤ 256 := by
    dsimp only [protoSignalCodec, CryptoVerification.LibsignalProtoCodec.encode, nat35Proto]
    have := encodeBytesField_length_le 1 (⟨natBundleB.spkPub⟩ : PublicKey).serialize
    have := encodeUint32Field_length_le 2 0#32
    have := encodeUint32Field_length_le 3 0#32
    have := encodeBytesField_length_le 4 nat35Ct
    have := encodeBytesField_length_le 5 nat35PqMsg
    have : (CryptoVerification.LibsignalProtoCodec.encodeBytesField 6 none).length = 0 := rfl
    have := publicKey_serialize_length ⟨natBundleB.spkPub⟩
    have := nat35Ct_length
    have : nat35PqMsg.length = 4 := rfl
    simp only [List.length_append]; omega
  simp only [natWhisperMsgBytes, natWhisperContent, List.length_append, List.length_cons,
    natWhisperMac_length]
  omega

/-- Length bounds on `nat35MsgBytes` (`9 ≤ len ≤ 300`). -/
theorem nat35MsgBytes_len : 9 ≤ nat35MsgBytes.length ∧ nat35MsgBytes.length ≤ 300 :=
  natWhisperMsgBytes_len 0x44#8

theorem natWhisper_tryFrom_ok (verByte : BitVec 8) (hv : verByte >>> 4 = currentVersion) :
    SignalMessage.tryFrom protoSignalCodec (natWhisperMsgBytes verByte) =
      .ok (natWhisperInnerSm verByte) := by
  have hlen : ¬ (natWhisperMsgBytes verByte).length < macLength + 1 := by
    have := (natWhisperMsgBytes_len verByte).1; dsimp only [macLength]; omega
  have hhead : (natWhisperMsgBytes verByte).headD 0 >>> 4 = currentVersion := by
    rw [show (natWhisperMsgBytes verByte).headD 0 = verByte by
      simp [natWhisperMsgBytes, natWhisperContent]]
    exact hv
  have hdec : protoSignalCodec.decode
      (((natWhisperMsgBytes verByte).take ((natWhisperMsgBytes verByte).length - macLength)).drop 1) =
      some nat35Proto := by
    have htake : (((natWhisperMsgBytes verByte).take
        ((natWhisperMsgBytes verByte).length - macLength)).drop 1) =
        protoSignalCodec.encode nat35Proto := by
      dsimp only [natWhisperMsgBytes, natWhisperContent, macLength]
      rw [List.length_append, natWhisperMac_length, Nat.add_sub_cancel, List.take_left]; rfl
    rw [htake]
    refine CryptoVerification.LibsignalProtoCodec.protoSignalCodec_roundTrip nat35Proto fun v hv => ?_
    rcases hv with hv | hv | hv | hv
    · simp only [nat35Proto, Option.some.injEq] at hv; subst hv; rw [publicKey_serialize_length]; decide
    · simp only [nat35Proto, Option.some.injEq] at hv; subst hv; rw [nat35Ct_length]; decide
    · simp only [nat35Proto, Option.some.injEq] at hv; subst hv; decide
    · simp only [nat35Proto] at hv; cases hv
  unfold SignalMessage.tryFrom
  simp only [hlen, hhead, show ¬ currentVersion < preKyberVersion by decide,
    show ¬ currentVersion < currentVersion by decide, hdec, nat35Proto,
    publicKey_deserialize_serialize, ↓reduceIte, Bind.bind, Except.bind, Pure.pure, Except.pure,
    Option.getD_some]
  rfl

/-- `SignalMessage.tryFrom` parses `nat35MsgBytes` into `nat35InnerSm`. -/
theorem nat35_tryFrom_ok :
    SignalMessage.tryFrom protoSignalCodec nat35MsgBytes = .ok nat35InnerSm :=
  natWhisper_tryFrom_ok 0x44#8 rfl

/-! ## 3. Matching `PreKeyMessageFields` (`nat35Pksm`) & Clean Model Rejection -/

private theorem initiateState_aliceBaseKey_exists
    {X : UnreachedPqxdhPrimitives} {W : CryptoVerification.E2E.PEParams}
    {P : CryptoGames.Party} {me : CryptoVerification.E2E.LocalIdentity}
    {b : CryptoVerification.E2E.PreKeyBundleFields}
    {t : List.Vector (BitVec 8) CryptoVerification.E2E.initiateTapeLen}
    {x : CryptoVerification.E2E.RecordExtras}
    {g : CryptoGames.LibsignalSession.GhostState Bytes}
    (hinit : initiateState X W P me b t = some (x, g)) :
    ∃ bk : List.Vector (BitVec 8) 32, x.aliceBaseKey = djbKey bk := by
  unfold initiateState at hinit
  cases hk : SignalPqxdh.Model.initiateKeys (CryptoVerification.E2E.modelPrims X W)
      (CryptoVerification.E2E.initiateInput W me b t) with
  | none => rw [hk] at hinit; cases hinit
  | some p =>
    rcases p with ⟨dk, hdr⟩; rw [hk] at hinit; dsimp only at hinit
    cases hi : CryptoGames.LibsignalSession.initializeInitiatorSession W.C (pqxdhSpqrSession W)
        ⟨(keyPairOf W.C me.idPriv).publicKey⟩ ⟨⟨b.idPub⟩⟩ ⟨b.spkPub⟩
        (CryptoGames.HKDF.bytesToKey32 (CryptoVerification.E2E.ofU8 dk.rootKey))
        (CryptoGames.HKDF.bytesToKey32 (CryptoVerification.E2E.ofU8 dk.chainKey))
        (CryptoGames.HKDF.bytesToKey32 (CryptoVerification.E2E.ofU8 dk.pqrKey))
        (CryptoGames.HKDF.bytesToKey32 ((t.toList.drop 160).take 32)) with
    | error _ => rw [hi] at hinit; cases hinit
    | ok st =>
      rw [hi] at hinit; dsimp only at hinit; injection hinit with hpair
      rcases Prod.mk.inj hpair with ⟨rfl, _⟩; exact ⟨CryptoVerification.E2E.u8Vec 32 hdr.ekAPk, rfl⟩

private theorem natXA_aliceBaseKey_exists :
    ∃ bk : List.Vector (BitVec 8) 32, natXA.aliceBaseKey = djbKey bk := by
  obtain ⟨_, _, _, _, hinit, _, _, _⟩ := nat_init_spec
  exact initiateState_aliceBaseKey_exists hinit

/-- Concrete 32-byte base key matching `natXA.aliceBaseKey`. -/
noncomputable def nat35BaseKey : List.Vector (BitVec 8) 32 := Classical.choose natXA_aliceBaseKey_exists

theorem nat35_aliceBaseKey_eq : natXA.aliceBaseKey = djbKey nat35BaseKey :=
  Classical.choose_spec natXA_aliceBaseKey_exists

/-- Canonical version-4 `PreKeyMessageFields` matching `(natXA, natGA)` and carrying
`nat35MsgBytes` with Bob's identity key `natBundleB.idPub`. -/
@[expose] noncomputable def nat35Pksm : PreKeyMessageFields :=
  { regId := 2#32, opkId := none, spkId := 1#32, kpkId := 1#32
    kyberCt := List.Vector.replicate 1568 0#8, baseKey := nat35BaseKey
    idPub := natBundleB.idPub, inner := nat35MsgBytes }

/-- Concrete `recv` CLI input for `Natural/Bug35` (`3 || nat35Pksm.bytes`, coins `0`). -/
@[expose] noncomputable def nat35RecvInp : Inputs :=
  pqRecvInputs realPEParams nat35StA (wirePrekey :: nat35Pksm.bytes) 0#256

/-- `nat35Pksm` matches `(natXA, natGA)`. -/
theorem nat35_session_matches : PqSessionMatches natXA natGA nat35Pksm := by
  obtain ⟨_, _, _, _, _, _, _, hs⟩ := nat_init_spec
  exact ⟨nat35_aliceBaseKey_eq, by rw [hs]; rfl⟩

/-- `nat35Pksm` satisfies the inner-length and `stdinCapBytes` bounds of `CliSpecPqxdh`. -/
theorem nat35_pksm_bounds :
    nat35Pksm.inner.length + 2048 < 2 ^ 32 ∧
    (wirePrekey :: nat35Pksm.bytes).length ≤ stdinCapBytes := by
  have hinner_le : nat35Pksm.inner.length ≤ 300 := nat35MsgBytes_len.2
  have h1 : nat35Pksm.inner.length + 2048 < 2 ^ 32 := by omega
  have hbytes_le := preKeyMessageFields_bytes_length_le nat35Pksm h1
  have hcap : stdinCapBytes = 1048576 := rfl
  refine ⟨h1, by simp only [List.length_cons]; omega⟩

/-- Clean `pqRecvPrekeyModel` rejects `nat35Pksm` on `nat35StA` (untrusted peer identity). -/
theorem nat35_model_rejects (X : UnreachedPqxdhPrimitives) :
    pqRecvPrekeyModel X realPEParams nat35StA nat35Pksm 0#256 = some none := by
  unfold pqRecvPrekeyModel
  rw [show nat35Pksm.inner = nat35MsgBytes from rfl, nat35_tryFrom_ok]
  dsimp only [nat35Pksm]; rw [nat35_untrusted]; rfl

/-- Any exit-`0` execution with stdout `nat35Plaintext` differs from `pqxdhExpectedOutcome`. -/
theorem nat35_expected_ne_exit0 (fs : String → Option (List (BitVec 8)))
    (X : UnreachedPqxdhPrimitives) :
    Outcome.exited 0 nat35Plaintext fs ≠
      pqxdhExpectedOutcome realPEParams nat35RecvInp
        (pqRecvPrekeyModel X realPEParams nat35StA nat35Pksm 0#256) := by
  rw [nat35_model_rejects X]
  intro h; dsimp only [pqxdhExpectedOutcome, CryptoVerification.SignalSession.observe, Option.map] at h
  cases h

/-! ## 4. Shared Existing-Session Decryption (`tryDecryptFromRecord`) -/

/-- `spqrV1.recv` accepts `nat35PqMsg` on a fresh `.a2b` SPQR state without panicking. -/
theorem nat35_spqr_recv_ok (pqr0 : BitVec 256) :
    (pqxdhSpqrSession realPEParams).recvPanics
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0) nat35PqMsg = false ∧
    ∃ st', (pqxdhSpqrSession realPEParams).recv
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0) nat35PqMsg = .ok (st', none) := by
  obtain ⟨st', hrec, hpan⟩ := spqr_recv_v1_empty_ok pqr0
  dsimp only [nat35PqMsg]
  exact ⟨hpan, st', hrec⟩

/-- Parametric decryption of `natWhisperInnerSm verByte` on `natGA.session` for any `MessageType`
(used by `Bug35Witness`, `Bug37Witness`, and `Nat39Witness`). -/
theorem natWhisper_tryDecryptFromRecord_ok (verByte : BitVec 8) (mt : MessageType) :
    ∃ s' ck1,
      SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
        ((pqxdhSessionParams realPEParams).expectedAddrs natGA.party)
        (natWhisperInnerSm verByte) mt 0#256 natGA.session = (.ok nat35Plaintext, s') ∧
      s'.version = currentVersion.zeroExtend 32 ∧
      s'.remoteIdentity = some nat35IdB ∧
      s'.receiverChains =
        [{ senderRatchetKey := ⟨natBundleB.spkPub⟩
           chainKey := some { key := ck1, index := 1#32 }
           messageKeys := [] }] := by
  obtain ⟨pA, pqr0, ephA, _, hsess⟩ := nat35_init_spec
  obtain ⟨hpan, stPq', hspqrRecv⟩ := nat35_spqr_recv_ok pqr0
  have hmac :
      (natWhisperInnerSm verByte).verifyMacWithAddresses realPEParams.C.F
        ((pqxdhSessionParams realPEParams).expectedAddrs natGA.party)
        nat35IdB nat35IdA nat35Mk.macKey = true := by
    unfold SignalMessage.verifyMacWithAddresses SignalMessage.verifyMac
    have hsplit : (natWhisperMsgBytes verByte).take ((natWhisperMsgBytes verByte).length - macLength) =
          natWhisperContent verByte ∧
        (natWhisperMsgBytes verByte).drop ((natWhisperMsgBytes verByte).length - macLength) =
          natWhisperMac verByte := by
      dsimp only [natWhisperMsgBytes, macLength]
      rw [List.length_append, natWhisperMac_length, Nat.add_sub_cancel]
      exact ⟨List.take_left, List.drop_left⟩
    dsimp only [natWhisperInnerSm]
    rw [show CryptoGames.LibsignalAead.addressCheckPasses none
      ((pqxdhSessionParams realPEParams).expectedAddrs natGA.party) = true from rfl,
      hsplit.1, hsplit.2]
    change ((natWhisperMac verByte == natWhisperMac verByte) && true) = true; simp
  have hdec_ct : aesCbcDecrypt realPEParams.C.D nat35Mk.cipherKey nat35Mk.iv nat35Ct =
      some nat35Plaintext :=
    CryptoVerification.E2E.aesCbcDecrypt_aesCbcEncrypt' aes256Dec_aes256Enc
      nat35Mk.cipherKey nat35Mk.iv nat35Plaintext
  rw [hsess]; unfold SessionState.tryDecryptFromRecord
  have hva : ¬ ((((SessionState.new currentVersion nat35IdA nat35IdB pA.1
      ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
      ⟨natBundleB.spkPub⟩ ⟨nat35Ck0, 0#32⟩).setSenderChain
      ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage.version.toNat ≠
      (natWhisperInnerSm verByte).messageVersion.toNat) := fun h => h rfl
  simp only [show (⟨(keyPairOf realPEParams.C natMeA.idPriv).publicKey⟩ : IdentityKey) = nat35IdA from rfl,
    show (⟨⟨natBundleB.idPub⟩⟩ : IdentityKey) = nat35IdB from rfl, hva, ↓reduceIte]
  unfold SessionState.tryDecryptWithState TripleRatchet.decrypt
  dsimp only [natWhisperInnerSm] at hmac ⊢
  simp only [mut_exec_bind, mut_exec_fromSessionState, mut_exec_onRatchet, mut_exec_get,
    mut_exec_pure, mut_exec_liftE, mut_exec_modify,
    SessionState.new, SessionState.addReceiverChain, SessionState.setSenderChain,
    SessionState.setUnacknowledgedPreKeyMessage, SessionState.clearUnacknowledgedPreKeyMessage,
    TripleRatchet.applyToSessionState, List.nil_append, List.length_singleton,
    show ¬ (CryptoGames.LibsignalSession.maxReceiverChains < 1) from by decide,
    mut_exec_ensure0, mut_exec_consume0, hpan, hspqrRecv, Bool.false_eq_true, ↓reduceIte,
    show (ChainKey.messageKeys realPEParams.C.F ⟨nat35Ck0, 0#32⟩).generateKeys
      realPEParams.C.F none = nat35Mk from rfl,
    hmac, Bool.not_true, hdec_ct]
  exact ⟨_, _, rfl, rfl, rfl, rfl⟩

/-- On the existing session `natGA.session`, `tryDecryptFromRecord` with `MessageType.preKey`
decrypts `nat35InnerSm` to `nat35Plaintext` (`[0x42#8]`). -/
theorem nat35_tryDecryptFromRecord_prekey_ok :
    ∃ s', SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
      ((pqxdhSessionParams realPEParams).expectedAddrs natGA.party)
      nat35InnerSm .preKey 0#256 natGA.session = (.ok nat35Plaintext, s') := by
  obtain ⟨s', _, h, _, _, _⟩ := natWhisper_tryDecryptFromRecord_ok 0x44#8 .preKey
  exact ⟨s', h⟩

end BugInjection.Proofs.Computational.NatTail.Bug35Witness
