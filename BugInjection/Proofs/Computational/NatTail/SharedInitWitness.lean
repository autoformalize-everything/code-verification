/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Cli.MainBridge3 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.AddressParamDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Init
import LibsignalBinary.Proofs.SpqrV1.InitFacts
import Computational.Specifications.LibsignalCli.RealUnreachedPrims
import Computational.Proofs.CryptoGames.Ratchet.SessionProofs.Correctness.Crypto
import Computational.Proofs.LibsignalCli.ConcreteX25519Group
import Computational.Proofs.LibsignalCli.ConcreteX25519Pow8
import Computational.Proofs.LibsignalCli.ConcreteX25519Prims
import Computational.Proofs.E2E.Pqxdh.FirstMessageRoundtrip
import LibsignalBinary.Proofs.Cli.MainBridge5

/-!
# Shared Concrete Post-`init` Initiator Witness (`NatTail.SharedInitWitness`)

Provides a clean, image-free post-`init` initiator `PqParty` (`natStA1`), its
`PqxdhPartyInSpecDomain` proof (`nat_stA1_in_domain`), its unfolded session
structure (`nat_init_spec`), and the SPQR state decoding lemma
(`nat_spqrDecodeState_initA`) for reuse across Natural bug disproofs.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace BugInjection.Proofs.Computational.NatTail.SharedInitWitness

open Arm64.Process (bytesOfString)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.Ratchet (clampScalar)
open CryptoGames.RFC7748 (x25519Dh x25519EncPt x25519EncT)
open CryptoGames.LibsignalSession (
  GhostState IdentityKey KeyPair PublicKey SessionState currentVersion
  initializeInitiatorSession
)
open CryptoVerification.LibsignalSpqrV1 (
  Authenticator PqRatchetState PqRatchetStatePB ProtoAuthenticator V1State
  VersionNegotiationPB initInner pbToPqRatchetState spqrDeps spqrV1Init
  spqrV1Init_eq
)
open CryptoVerification.E2E (
  Bytes LocalIdentity PreKeyBundleFields RecordExtras ResponderPreKeySecrets
  UnreachedPqxdhPrimitives djbKey honestBundle initiateInput initiateKemCoins
  initiateState initiateTapeLen initiatorRecordExtras keyPairOf kyberKey
  modelPrims ofU8 pqxdhSpqrSession realUnreachedPrims rootCreateChain_honest
  toU8 u8Vec vecU8
)
open CryptoVerification.SignalSession (
  PqParty PqxdhPartyInSpecDomain fileCapBytes partyAddress realCrypto
  realPEParams realPqxdhPrims
)
open CryptoGames.LibsignalSM.Proofs.Correctness (
  KeyPair_generate_publicKey dh_base_ne_zero encT_injective
)
open Computational.Proofs.LibsignalCli.ConcreteX25519Group (
  x25519Dh_inj x25519Dh_zero x25519RealizesDh_realCrypto
)
open Computational.Proofs.LibsignalCli.ConcreteX25519Pow8 (realX25519_canon_base)
open Computational.Proofs.LibsignalCli.ConcreteX25519Prims (
  realScalarAdd_len realXeddsaSign_correct
)
open LibsignalBinary.Proofs.Cli.MainBridge3 (
  reachPqFor_encodeRecord_le_1209331_of_eq
)
open LibsignalBinary.Proofs.Cli.AddressParamDefs (
  ReachablePqxdhSessionFor reachablePqxdhSessionFor_partyAddress_iff
)

/-! ## 1. SPQR Initial `.a2b` State Protobuf Decoding -/

/-- Canonical protobuf representation of a fresh `.a2b` `spqrV1Init` state. -/
@[expose] def initPbA (ak rk mk : Bytes) : PqRatchetStatePB V1State :=
  { inner := some { innerState := some (.keysUnsampled
      { uc := some { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } }) }
    versionNegotiation := some {
      authKey := ak, direction := 0#32, minVersion := 1#32,
      chainParams := some { maxJump := 0#32, maxOooKeys := 0#32 } }
    chain := none }

private theorem isEmpty_false_32 {bs : Bytes} (h : bs.length = 32) :
    bs.isEmpty = false := by
  cases bs with | nil => contradiction | cons _ _ => rfl

private theorem encodeBytesField_32 {tag : BitVec 32} {bs : Bytes}
    (h : bs.length = 32) :
    CryptoVerification.LibsignalSpqrV1.Proto.encodeBytesField tag bs =
      CryptoVerification.LibsignalSpqrV1.Proto.encodeKey tag .lengthDelimited ++
        [0x20#8] ++ bs := by
  simp only [CryptoVerification.LibsignalSpqrV1.Proto.encodeBytesField,
    isEmpty_false_32 h, Bool.false_eq_true, ↓reduceIte,
    CryptoVerification.LibsignalSpqrV1.Proto.encodeBytesUncond, h]
  rfl

private theorem takeExact_app :
    ∀ (xs ys : Bytes),
      CryptoVerification.LibsignalSpqrV1.Proto.takeExact xs.length (xs ++ ys) =
        .ok (xs, ys)
  | [], _ => rfl
  | _ :: xs, ys => by
    simp [CryptoVerification.LibsignalSpqrV1.Proto.takeExact, takeExact_app xs ys,
      Bind.bind, Except.bind]

private theorem mergeBytes_32 {bs : Bytes} (h : bs.length = 32) (after : Bytes) :
    CryptoVerification.LibsignalSpqrV1.Proto.mergeBytes .lengthDelimited
      (0x20#8 :: (bs ++ after)) = .ok (bs, after) := by
  unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeBytes
    CryptoVerification.LibsignalSpqrV1.Proto.checkWireType
  have hvar : CryptoVerification.LibsignalSpqrV1.Proto.decodeVarint
      (0x20#8 :: (bs ++ after)) = .ok (0x20#64, bs ++ after) := rfl
  rw [hvar]; dsimp only [Bind.bind, Except.bind]
  rw [show (0x20#64 : BitVec 64).toNat = bs.length from h.symm]
  exact takeExact_app bs after

private theorem decodeVarint_lt128 (b : BitVec 8) (rest : Bytes)
    (hb : b < 0x80#8) :
    CryptoVerification.LibsignalSpqrV1.Proto.decodeVarint (b :: rest) =
      .ok (b.zeroExtend 64, rest) := by
  have hacc : (0#64 ||| ((b &&& 0x7f#8).zeroExtend 64 <<< 0)) =
      b.zeroExtend 64 := by
    revert b hb; decide
  change (if b < 0x80#8 then
      Except.ok (0#64 ||| ((b &&& 0x7f#8).zeroExtend 64 <<< 0), rest) else _) = _
  simp only [hb, ↓reduceIte, hacc]

private theorem toNat_zext64_8 (b : BitVec 8) :
    (b.zeroExtend 64).toNat = b.toNat := by
  revert b; decide

private theorem mergeMsg_lt128 {M : Type}
    (mf : M → BitVec 32 → CryptoVerification.LibsignalSpqrV1.Proto.WireType →
      Bytes → Nat →
      Except CryptoVerification.LibsignalSpqrV1.Proto.DecodeErr (M × Bytes))
    (m m' : M) (b : BitVec 8) (sub after : Bytes) (d d' : Nat) (hd : d = d' + 1)
    (hb : b < 0x80#8) (hlen : sub.length = b.toNat)
    (hloop : CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
      mf b.toNat m sub d' = .ok m') :
    CryptoVerification.LibsignalSpqrV1.Proto.mergeMessage mf .lengthDelimited m
      (b :: (sub ++ after)) d = .ok (m', after) := by
  subst hd
  unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeMessage
    CryptoVerification.LibsignalSpqrV1.Proto.checkWireType
  have hwt : (CryptoVerification.LibsignalSpqrV1.Proto.WireType.lengthDelimited !=
      CryptoVerification.LibsignalSpqrV1.Proto.WireType.lengthDelimited) = false := rfl
  simp only [hwt, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind]
  rw [decodeVarint_lt128 b (sub ++ after) hb]; dsimp only
  rw [(toNat_zext64_8 b).trans hlen.symm, takeExact_app sub after]; dsimp only
  rw [hlen, hloop]

/-- Decodes a freshly initialized `.a2b` V1 SPQR state into `initPbA`. -/
theorem nat_spqrDecodeState_initA (pqr0 : BitVec 256) :
    let ak := keyToBytes32 pqr0
    let auth0 := Authenticator.new realCrypto.F ak 1#64
    CryptoVerification.LibsignalSpqrV1.Proto.spqrDecodeState
        ((pqxdhSpqrSession realPEParams).init .a2b pqr0) =
      .ok (pbToPqRatchetState (initPbA ak auth0.rootKey auth0.macKey)) := by
  intro ak auth0
  have hak : ak.length = 32 := rfl
  have hrk : auth0.rootKey.length = 32 := by
    simp [auth0, Authenticator.new, Authenticator.update,
      CryptoVerification.LibsignalSpqrV1.hkdfToVecUnchecked,
      CryptoVerification.LibsignalSpqrV1.hkdfToSliceUnchecked]
  have hmk : auth0.macKey.length = 32 := by
    simp [auth0, Authenticator.new, Authenticator.update,
      CryptoVerification.LibsignalSpqrV1.hkdfToVecUnchecked,
      CryptoVerification.LibsignalSpqrV1.hkdfToSliceUnchecked]
  have hInitA : (pqxdhSpqrSession realPEParams).init .a2b pqr0 =
      (spqrDeps realCrypto.F realPqxdhPrims.K).encodeState
        (initPbA ak auth0.rootKey auth0.macKey) := by
    obtain ⟨st, hok, hinit, _⟩ := spqrV1Init_eq realCrypto.F realPqxdhPrims.K .a2b pqr0
    change spqrV1Init realCrypto.F realPqxdhPrims.K .a2b pqr0 = _
    rw [hinit]
    dsimp only [CryptoVerification.LibsignalSpqrV1.initialState,
      CryptoVerification.LibsignalSpqrV1.libsignalSpqrParams,
      CryptoVerification.LibsignalSpqrV1.libsignalChainParams,
      CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofPanic,
      CryptoVerification.LibsignalSpqrV1.Direction.ofSpqrDirection,
      Bind.bind, Except.bind] at hok
    have hInnerA : initInner (spqrDeps realCrypto.F realPqxdhPrims.K) .v1 .a2b
        (keyToBytes32 pqr0) =
        .ok (some { innerState := some (.keysUnsampled
          { uc := some { epoch := 1#64,
                         auth := some { rootKey := auth0.rootKey,
                                        macKey := auth0.macKey } } }) }) := rfl
    rw [hInnerA] at hok
    exact (Except.ok.inj hok).symm
  rw [hInitA]
  set rk := auth0.rootKey
  set mk := auth0.macKey
  let authRaw := 0x0a#8 :: 0x20#8 :: (rk ++ (0x12#8 :: 0x20#8 :: mk))
  have hAuthEnc : ProtoAuthenticator.encodeRaw { rootKey := rk, macKey := mk } = authRaw := by
    have hk1 : CryptoVerification.LibsignalSpqrV1.Proto.encodeKey 1#32 .lengthDelimited =
        [0x0a#8] := rfl
    have hk2 : CryptoVerification.LibsignalSpqrV1.Proto.encodeKey 2#32 .lengthDelimited =
        [0x12#8] := rfl
    simp [ProtoAuthenticator.encodeRaw, encodeBytesField_32 hrk, encodeBytesField_32 hmk,
      hk1, hk2, authRaw]
  have hAuthLen : authRaw.length = 68 := by simp [authRaw, hrk, hmk]
  have hAuthLoop : CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
      ProtoAuthenticator.mergeField 68 default authRaw 96 =
      .ok { rootKey := rk, macKey := mk } := by
    dsimp only [authRaw]; unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
    have hk1 : CryptoVerification.LibsignalSpqrV1.Proto.decodeKey
        (0x0a#8 :: 0x20#8 :: (rk ++ (0x12#8 :: 0x20#8 :: mk))) =
        .ok ((1#32, .lengthDelimited), 0x20#8 :: (rk ++ (0x12#8 :: 0x20#8 :: mk))) := rfl
    rw [hk1]; dsimp only [Bind.bind, Except.bind, ProtoAuthenticator.mergeField]
    simp only [show (1#32 == (1#32 : BitVec 32)) = true from rfl, ↓reduceIte,
      mergeBytes_32 hrk]
    unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
    have hk2 : CryptoVerification.LibsignalSpqrV1.Proto.decodeKey (0x12#8 :: 0x20#8 :: mk) =
        .ok ((2#32, .lengthDelimited), 0x20#8 :: (mk ++ [])) := by
      simp [List.append_nil]; rfl
    rw [hk2]; dsimp only [Bind.bind, Except.bind, ProtoAuthenticator.mergeField]
    simp only [show (2#32 == (1#32 : BitVec 32)) = false from rfl,
      show (2#32 == (2#32 : BitVec 32)) = true from rfl, Bool.false_eq_true, ↓reduceIte,
      mergeBytes_32 hmk]
    rfl
  let vn : VersionNegotiationPB :=
    { authKey := ak, direction := 0#32, minVersion := 1#32,
      chainParams := some { maxJump := 0#32, maxOooKeys := 0#32 } }
  let vnRaw := 0x0a#8 :: 0x20#8 :: (ak ++ [0x18#8, 0x01#8, 0x22#8, 0x00#8])
  have hVnEnc : VersionNegotiationPB.encodeRaw vn = vnRaw := by
    have hk1 : CryptoVerification.LibsignalSpqrV1.Proto.encodeKey 1#32 .lengthDelimited =
        [0x0a#8] := rfl
    have hdir : CryptoVerification.LibsignalSpqrV1.Proto.encodeInt32Field 2#32 0#32 = [] := rfl
    have htail : CryptoVerification.LibsignalSpqrV1.Proto.encodeInt32Field 3#32 1#32 ++
        CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage
          CryptoVerification.LibsignalSpqrV1.ChainParamsPB.encodeRaw 4#32
          (some { maxJump := 0#32, maxOooKeys := 0#32 }) =
        [0x18#8, 0x01#8, 0x22#8, 0x00#8] := rfl
    simp [VersionNegotiationPB.encodeRaw, encodeBytesField_32 hak, hk1, hdir, htail,
      vn, vnRaw]
  have hVnLen : vnRaw.length = 38 := by simp [vnRaw, hak]
  have hVnLoop : CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
      VersionNegotiationPB.mergeField 38 default vnRaw 99 = .ok vn := by
    dsimp only [vnRaw]; unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
    have hk1 : CryptoVerification.LibsignalSpqrV1.Proto.decodeKey
        (0x0a#8 :: 0x20#8 :: (ak ++ [0x18#8, 0x01#8, 0x22#8, 0x00#8])) =
        .ok ((1#32, .lengthDelimited),
          0x20#8 :: (ak ++ [0x18#8, 0x01#8, 0x22#8, 0x00#8])) := rfl
    rw [hk1]; dsimp only [Bind.bind, Except.bind, VersionNegotiationPB.mergeField]
    simp only [show (1#32 == (1#32 : BitVec 32)) = true from rfl, ↓reduceIte,
      mergeBytes_32 hak]
    rfl
  let ucRaw := 0x08#8 :: 0x01#8 :: 0x12#8 :: 0x44#8 :: (authRaw ++ [])
  have hUcEnc : V1State.Unchunked.KeysUnsampled.encodeRaw
      { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } = ucRaw := by
    simp [V1State.Unchunked.KeysUnsampled.encodeRaw,
      CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage,
      CryptoVerification.LibsignalSpqrV1.Proto.encodeMessage,
      hAuthEnc, hAuthLen, ucRaw, authRaw]
    rfl
  have hUcLen : ucRaw.length = 72 := by simp [ucRaw, hAuthLen]
  have hUcLoop : CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
      V1State.Unchunked.KeysUnsampled.mergeField 72 default ucRaw 97 =
      .ok { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } := by
    dsimp only [ucRaw]; unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
    have hk1 : CryptoVerification.LibsignalSpqrV1.Proto.decodeKey
        (0x08#8 :: 0x01#8 :: 0x12#8 :: 0x44#8 :: (authRaw ++ [])) =
        .ok ((1#32, .varint), 0x01#8 :: 0x12#8 :: 0x44#8 :: (authRaw ++ [])) := rfl
    have hm1 : V1State.Unchunked.KeysUnsampled.mergeField default 1#32 .varint
        (0x01#8 :: 0x12#8 :: 0x44#8 :: (authRaw ++ [])) 97 =
        .ok ({ epoch := 1#64, auth := none }, 0x12#8 :: 0x44#8 :: (authRaw ++ [])) := rfl
    rw [hk1]; dsimp only [Bind.bind, Except.bind]; rw [hm1]; dsimp only [Bind.bind, Except.bind]
    unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
    have hk2 : CryptoVerification.LibsignalSpqrV1.Proto.decodeKey
        (0x12#8 :: 0x44#8 :: (authRaw ++ [])) =
        .ok ((2#32, .lengthDelimited), 0x44#8 :: (authRaw ++ [])) := rfl
    rw [hk2]; dsimp only [Bind.bind, Except.bind, V1State.Unchunked.KeysUnsampled.mergeField,
      CryptoVerification.LibsignalSpqrV1.Proto.mergeOptMessage, Option.getD]
    simp only [show (2#32 == (1#32 : BitVec 32)) = false from rfl,
      show (2#32 == (2#32 : BitVec 32)) = true from rfl, Bool.false_eq_true, ↓reduceIte]
    rw [mergeMsg_lt128 ProtoAuthenticator.mergeField default { rootKey := rk, macKey := mk }
      0x44#8 authRaw [] 97 96 rfl (by decide) hAuthLen hAuthLoop]
    rfl
  let chkRaw := 0x0a#8 :: 0x48#8 :: (ucRaw ++ [])
  have hChkEnc : V1State.Chunked.KeysUnsampled.encodeRaw
      { uc := some { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } } =
      chkRaw := by
    simp [V1State.Chunked.KeysUnsampled.encodeRaw,
      CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage,
      CryptoVerification.LibsignalSpqrV1.Proto.encodeMessage, hUcEnc, hUcLen, chkRaw]
    rfl
  have hChkLen : chkRaw.length = 74 := by simp [chkRaw, hUcLen]
  have hChkLoop : CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
      V1State.Chunked.KeysUnsampled.mergeField 74 default chkRaw 98 =
      .ok { uc := some { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } } := by
    dsimp only [chkRaw]; unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
    have hk1 : CryptoVerification.LibsignalSpqrV1.Proto.decodeKey
        (0x0a#8 :: 0x48#8 :: (ucRaw ++ [])) =
        .ok ((1#32, .lengthDelimited), 0x48#8 :: (ucRaw ++ [])) := rfl
    have hdef : (default : V1State.Chunked.KeysUnsampled).uc = none := rfl
    rw [hk1]; dsimp only [Bind.bind, Except.bind, V1State.Chunked.KeysUnsampled.mergeField,
      CryptoVerification.LibsignalSpqrV1.Proto.mergeOptMessage, Option.getD]
    simp only [hdef, show (1#32 == (1#32 : BitVec 32)) = true from rfl, ↓reduceIte]
    rw [mergeMsg_lt128 V1State.Unchunked.KeysUnsampled.mergeField default
      { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } }
      0x48#8 ucRaw [] 98 97 rfl (by decide) hUcLen hUcLoop]
    rfl
  let v1Raw := 0x0a#8 :: 0x4a#8 :: (chkRaw ++ [])
  have hV1Enc : V1State.encodeRaw
      { innerState := some (.keysUnsampled
          { uc := some { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } }) } =
      v1Raw := by
    simp [V1State.encodeRaw, V1State.InnerState.encode,
      CryptoVerification.LibsignalSpqrV1.Proto.encodeMessage, hChkEnc, hChkLen, v1Raw]
    rfl
  have hV1Len : v1Raw.length = 76 := by simp [v1Raw, hChkLen]
  have hV1Loop : CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
      V1State.mergeField 76 default v1Raw 99 =
      .ok { innerState := some (.keysUnsampled
          { uc := some { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } }) } := by
    dsimp only [v1Raw]; unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
    have hk1 : CryptoVerification.LibsignalSpqrV1.Proto.decodeKey
        (0x0a#8 :: 0x4a#8 :: (chkRaw ++ [])) =
        .ok ((1#32, .lengthDelimited), 0x4a#8 :: (chkRaw ++ [])) := rfl
    have hdef : (default : V1State).innerState = none := rfl
    rw [hk1]; dsimp only [Bind.bind, Except.bind, V1State.mergeField, V1State.InnerState.merge]
    simp only [hdef,
      show ((1#32 : BitVec 32) ≥ 1#32 && (1#32 : BitVec 32) ≤ 11#32) = true from rfl,
      show (1#32 == (1#32 : BitVec 32)) = true from rfl, ↓reduceIte]
    rw [mergeMsg_lt128 V1State.Chunked.KeysUnsampled.mergeField default
      { uc := some { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } }
      0x4a#8 chkRaw [] 99 98 rfl (by decide) hChkLen hChkLoop]
    rfl
  let topRaw := 0x0a#8 :: 0x26#8 :: (vnRaw ++ (0x1a#8 :: 0x4c#8 :: (v1Raw ++ [])))
  have hTopEnc : (spqrDeps realCrypto.F realPqxdhPrims.K).encodeState (initPbA ak rk mk) =
      topRaw := by
    simp [spqrDeps, pbToPqRatchetState, initPbA,
      CryptoVerification.LibsignalSpqrV1.Proto.encodeState, PqRatchetState.encode,
      PqRatchetState.encodeRaw, CryptoVerification.LibsignalSpqrV1.Proto.encodeOptMessage,
      PqRatchetState.Inner.encode, CryptoVerification.LibsignalSpqrV1.Proto.encodeMessage,
      hV1Enc, hV1Len, topRaw, vnRaw]
    rfl
  have hTopLen : topRaw.length = 118 := by simp [topRaw, vnRaw, hak, hV1Len]
  rw [hTopEnc]
  dsimp only [CryptoVerification.LibsignalSpqrV1.Proto.spqrDecodeState,
    PqRatchetState.decode, CryptoVerification.LibsignalSpqrV1.Proto.decodeTopLevelMessage,
    CryptoVerification.LibsignalSpqrV1.Proto.mergeTopLevelMessage,
    CryptoVerification.LibsignalSpqrV1.Proto.RECURSION_LIMIT]
  rw [show topRaw.isEmpty = false from rfl, hTopLen]
  dsimp only [Bool.false_eq_true, ↓reduceIte, topRaw]
  unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
  have hk1 : CryptoVerification.LibsignalSpqrV1.Proto.decodeKey
      (0x0a#8 :: 0x26#8 :: (vnRaw ++ (0x1a#8 :: 0x4c#8 :: (v1Raw ++ [])))) =
      .ok ((1#32, .lengthDelimited),
        0x26#8 :: (vnRaw ++ (0x1a#8 :: 0x4c#8 :: (v1Raw ++ [])))) := rfl
  have hdef_vn : (default : PqRatchetState).versionNegotiation = none := rfl
  have hdef_in : (default : PqRatchetState).inner = none := rfl
  rw [hk1]; dsimp only [Bind.bind, Except.bind, PqRatchetState.mergeField,
    CryptoVerification.LibsignalSpqrV1.Proto.mergeOptMessage, Option.getD]
  simp only [hdef_vn, show (1#32 == (1#32 : BitVec 32)) = true from rfl, ↓reduceIte]
  rw [mergeMsg_lt128 VersionNegotiationPB.mergeField default vn
    0x26#8 vnRaw (0x1a#8 :: 0x4c#8 :: (v1Raw ++ [])) 100 99 rfl (by decide) hVnLen hVnLoop]
  dsimp only; unfold CryptoVerification.LibsignalSpqrV1.Proto.mergeFieldsLoop
  have hk2 : CryptoVerification.LibsignalSpqrV1.Proto.decodeKey
      (0x1a#8 :: 0x4c#8 :: (v1Raw ++ [])) =
      .ok ((3#32, .lengthDelimited), 0x4c#8 :: (v1Raw ++ [])) := rfl
  rw [hk2]; dsimp only [Bind.bind, Except.bind, PqRatchetState.mergeField,
    PqRatchetState.Inner.merge]
  simp only [hdef_in, show (3#32 == (1#32 : BitVec 32)) = false from rfl,
    show (3#32 == (2#32 : BitVec 32)) = false from rfl,
    show (3#32 == (3#32 : BitVec 32)) = true from rfl, Bool.false_eq_true, ↓reduceIte]
  rw [mergeMsg_lt128 V1State.mergeField default
    { innerState := some (.keysUnsampled
        { uc := some { epoch := 1#64, auth := some { rootKey := rk, macKey := mk } } }) }
    0x4c#8 v1Raw [] 100 99 rfl (by decide) hV1Len hV1Loop]
  rfl

/-! ## 2. Concrete Post-`init` Initiator `PqParty` (`natStA1`) -/

/-- Honest X25519 DH between two clamped scalars is never all-zero. -/
theorem realCrypto_x25519_ne_zero (a b : List.Vector (BitVec 8) 32) :
    realPEParams.C.X (clampScalar a) (realPEParams.C.pubKey (clampScalar b)) ≠
      List.Vector.replicate 32 0#8 := by
  intro heq
  let kA := CryptoGames.HKDF.bytesToKey32 (clampScalar a).toList
  let kB := CryptoGames.HKDF.bytesToKey32 b.toList
  have hkb_rt : ∀ bs : List (BitVec 8), bs.length = 32 →
      keyToBytes32 (CryptoGames.HKDF.bytesToKey32 bs) = bs :=
    fun _ hbs => LibsignalBinary.Proofs.Cli.MainBridge5.keyToBytes32_bytesToKey32 hbs
  have hkv (v : List.Vector (BitVec 8) 32) :
      CryptoGames.Ratchet.keyToBytesVec32 (CryptoGames.HKDF.bytesToKey32 v.toList) = v :=
    List.Vector.eq _ _ (hkb_rt v.toList v.2)
  have hX := x25519RealizesDh_realCrypto
  have hpub : realPEParams.C.pubKey (clampScalar b) =
      (x25519EncT (x25519Dh.dh kB x25519Dh.base)).bytes := by
    have h1 := KeyPair_generate_publicKey hX kB
    change (⟨realPEParams.C.pubKey (clampScalar (CryptoGames.Ratchet.keyToBytesVec32 kB))⟩ :
      PublicKey) = _ at h1
    rw [hkv b] at h1
    exact congrArg PublicKey.bytes h1
  have hdh : realPEParams.C.X (clampScalar a)
      (x25519EncT (x25519Dh.dh kB x25519Dh.base)).bytes =
      (x25519EncT (x25519Dh.dh kA (x25519Dh.dh kB x25519Dh.base))).bytes := by
    have h2 := hX.1.hook kA (x25519Dh.dh kB x25519Dh.base)
    have hvec32 (v : List.Vector (BitVec 8) 32) :
        CryptoGames.Ratchet.LibsignalInst.vec32 v.toList = v := by
      apply List.Vector.eq; apply List.ext_getElem
      · simp [CryptoGames.Ratchet.LibsignalInst.vec32]
      · intro i _ _; simp [CryptoGames.Ratchet.LibsignalInst.vec32]
    have hka : CryptoGames.Ratchet.LibsignalInst.vec32 (keyToBytes32 kA) = clampScalar a := by
      rw [hkb_rt (clampScalar a).toList (clampScalar a).2]; exact hvec32 (clampScalar a)
    have hkb_vec : CryptoGames.Ratchet.LibsignalInst.vec32
        (x25519EncPt (x25519Dh.dh kB x25519Dh.base)) =
        (x25519EncT (x25519Dh.dh kB x25519Dh.base)).bytes := hvec32 _
    apply List.Vector.eq
    rw [← hka, ← hkb_vec, h2]; rfl
  rw [hpub, hdh] at heq
  have hzero : x25519EncT (x25519Dh.dh kA (x25519Dh.dh kB x25519Dh.base)) = x25519EncT 0 :=
    congrArg PublicKey.mk heq
  have h0 := encT_injective hX hzero
  rw [← x25519Dh_zero kA] at h0
  exact dh_base_ne_zero hX kB (x25519Dh_inj kA h0)

private theorem realXeddsaSign_len64 (sk m r : List UInt8) :
    (CryptoGames.XEdDSA.realXeddsaSign sk m r).length = 64 := by
  have hcomp : ∀ pt, (CryptoGames.XEdDSA.realXeddsaPrims.compress pt).length = 32 := fun pt => by
    change ((VerifiedLibraries.Common.encodeEd pt).map UInt8.ofBitVec).length = 32
    simp [VerifiedLibraries.Common.encodeEd, VerifiedLibraries.Common.natToLeBytes]
  have hadd : ∀ a b, (CryptoGames.XEdDSA.realXeddsaPrims.scalarAdd a b).length = 32 :=
    realScalarAdd_len
  unfold CryptoGames.XEdDSA.realXeddsaSign; dsimp only; simp [hcomp, hadd]

private theorem vecU8_u8Vec_of_len {n : Nat} {bs : List UInt8} (h : bs.length = n) :
    vecU8 (u8Vec n bs) = bs := by
  have hlen : (ofU8 bs).length = n := by simp [h]
  simp [vecU8, u8Vec, CryptoVerification.E2E.fitVec, List.Vector.toList, hlen]

/-- Unwraps `vecU8 (realXeddsaSignVec sk m r)` to `realXeddsaSign`. -/
theorem vecU8_realXeddsaSignVec (sk : List.Vector (BitVec 8) 32) (m : List (BitVec 8))
    (r : List.Vector (BitVec 8) 64) :
    vecU8 (CryptoGames.XEdDSA.realXeddsaSignVec sk m r) =
      CryptoGames.XEdDSA.realXeddsaSign (vecU8 sk) (toU8 m) (vecU8 r) :=
  vecU8_u8Vec_of_len (realXeddsaSign_len64 _ _ _)

attribute [local irreducible] CryptoGames.MLKEM.kyber1024KeyPair
  CryptoGames.MLKEM.kyber1024KemKeyGen
  CryptoGames.MLKEM.kyber1024EncapsVec CryptoGames.MLKEM.kyber1024DecapsVec
  CryptoGames.MLKEM.mlkem768Incremental
  CryptoGames.RFC7748.x25519Ref CryptoGames.RFC7748.x25519PubFromSecretRef
  CryptoGames.XEdDSA.realXeddsaSign CryptoGames.SHA512.sha512CompressState
  CryptoVerification.LibsignalSpqrV1.sha256Compress
  CryptoGames.AES256.aes256Enc CryptoGames.AES256.aes256Dec
  CryptoGames.MLKEM.toByteVec CryptoVerification.E2E.fitVec

@[expose] def natMeA : LocalIdentity :=
  { idPriv := clampScalar (List.Vector.replicate 32 1#8), regId := 1#32 }

@[expose] def natMeB : LocalIdentity :=
  { idPriv := clampScalar (List.Vector.replicate 32 2#8), regId := 2#32 }

@[expose] def natKlrPub : List.Vector (BitVec 8) 1568 :=
  List.Vector.replicate 1568 0#8

@[expose] def natKlrSec : List.Vector (BitVec 8) 3168 :=
  List.Vector.replicate 3168 0#8

@[expose] def natSpkPriv : List.Vector (BitVec 8) 32 :=
  clampScalar (List.Vector.replicate 32 3#8)

@[expose] def natKB : ResponderPreKeySecrets :=
  { spkId := 1#32, spkPriv := natSpkPriv, kpkId := 1#32,
    kpkPub := natKlrPub, kpkSec := natKlrSec, opk := none }

@[expose] def natTInit : List.Vector (BitVec 8) initiateTapeLen :=
  List.Vector.replicate initiateTapeLen 0#8

noncomputable def natX : UnreachedPqxdhPrimitives :=
  realUnreachedPrims (fun _ => (List.replicate 1568 0, List.replicate 3168 0))

noncomputable def natSpkSig : List.Vector (BitVec 8) 64 :=
  CryptoGames.XEdDSA.realXeddsaSignVec natMeB.idPriv
    (djbKey (keyPairOf realPEParams.C natSpkPriv).publicKey.bytes)
    (List.Vector.replicate 64 0#8)

noncomputable def natKlrSig : List.Vector (BitVec 8) 64 :=
  CryptoGames.XEdDSA.realXeddsaSignVec natMeB.idPriv
    (kyberKey natKlrPub) (List.Vector.replicate 64 0#8)

noncomputable def natBundleB : PreKeyBundleFields :=
  honestBundle realPEParams.C natMeB natKB natSpkSig natKlrSig

private theorem initiateState_some_abstract (X : UnreachedPqxdhPrimitives)
    (W : CryptoVerification.E2E.PEParams) (meA meB : LocalIdentity)
    (kb : ResponderPreKeySecrets) (spkSig klrSig : List.Vector (BitVec 8) 64)
    (tInit : List.Vector (BitVec 8) initiateTapeLen)
    (hXnz : ∀ a b, W.C.X (clampScalar a) (W.C.pubKey (clampScalar b)) ≠
      List.Vector.replicate 32 0#8)
    (hopk : kb.opk = none)
    (hsigs : (honestBundle W.C meB kb spkSig klrSig).signaturesVerify X W = true) :
    let bundleB := honestBundle W.C meB kb spkSig klrSig
    ∃ (xA : RecordExtras) (gA : GhostState Bytes)
      (pA : CryptoGames.Ratchet.RootKey × CryptoGames.Ratchet.ChainKey)
      (ck0 pqr0 : BitVec 256) (ephA : KeyPair),
      initiateState X W .A meA bundleB tInit = some (xA, gA) ∧
      gA.party = .A ∧
      gA.epoch = 0 ∧
      gA.session =
        (((SessionState.new currentVersion
            ⟨(keyPairOf W.C meA.idPriv).publicKey⟩
            ⟨⟨bundleB.idPub⟩⟩ pA.1
            ((pqxdhSpqrSession W).init .a2b pqr0)).addReceiverChain
          ⟨bundleB.spkPub⟩ ⟨ck0, 0#32⟩).setSenderChain
          ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage := by
  intro bundleB
  have hIK_ex : ∃ dk hdr, SignalPqxdh.Model.initiateKeys (modelPrims X W)
      (initiateInput W meA bundleB tInit) = some (dk, hdr) := by
    set P := modelPrims X W
    set inp := initiateInput W meA bundleB tInit
    have hsigs' := (Bool.and_eq_true _ _).mp hsigs
    have hsig1 : P.sigVerify inp.bundle.ikB (SignalPqxdh.encodeEC inp.bundle.spkB)
        inp.bundle.spkSig = true := hsigs'.1
    have hsig2 : P.sigVerify inp.bundle.ikB (SignalPqxdh.encodeKEM inp.bundle.pqspkB)
        inp.bundle.pqspkSig = true := hsigs'.2
    have henc : P.kemEncaps inp.bundle.pqspkB inp.kemCoins =
        some (vecU8 (W.Q.encaps kb.kpkPub (initiateKemCoins tInit)).2,
              vecU8 (W.Q.encaps kb.kpkPub (initiateKemCoins tInit)).1) := by
      dsimp only [P, inp, initiateInput, bundleB, honestBundle, modelPrims,
        CryptoVerification.E2E.blockLevelPrims]
      simp only [CryptoVerification.E2E.vecU8_length, SignalPqxdh.kyberPkLen,
        beq_self_eq_true, ↓reduceIte, CryptoVerification.E2E.u8Vec_vecU8]
    have hnz : ∀ (a : List UInt8) (b : List.Vector (BitVec 8) 32),
        (P.x25519 a (vecU8 (W.C.pubKey (clampScalar b))) !=
          List.replicate 32 0) = true := by
      intro a b
      apply bne_iff_ne.mpr
      intro h0
      have h1 : P.x25519 a (vecU8 (W.C.pubKey (clampScalar b))) =
          vecU8 (W.C.X (clampScalar (u8Vec 32 a)) (W.C.pubKey (clampScalar b))) := by
        dsimp only [P, modelPrims, CryptoVerification.E2E.blockLevelPrims]
        rw [CryptoVerification.E2E.u8Vec_vecU8]
      rw [h1] at h0
      have h0' : u8Vec 32 (List.replicate 32 0) = List.Vector.replicate 32 0#8 := by
        have hrep : vecU8 (List.Vector.replicate 32 (0#8 : BitVec 8)) =
            List.replicate 32 0 := by decide
        rw [← hrep, CryptoVerification.E2E.u8Vec_vecU8]
      have hv := congrArg (u8Vec 32) h0
      rw [CryptoVerification.E2E.u8Vec_vecU8, h0'] at hv
      exact hXnz (u8Vec 32 a) b hv
    have hdh1 : (P.x25519 inp.ikASk inp.bundle.spkB != List.replicate 32 0) = true :=
      hnz inp.ikASk kb.spkPriv
    have hdh2 : (P.x25519 inp.ekASk inp.bundle.ikB != List.replicate 32 0) = true :=
      hnz inp.ekASk meB.idPriv
    have hdh3 : (P.x25519 inp.ekASk inp.bundle.spkB != List.replicate 32 0) = true :=
      hnz inp.ekASk kb.spkPriv
    have hopkB : inp.bundle.opkB? = none := by
      simp [inp, initiateInput, bundleB, honestBundle, hopk]
    unfold SignalPqxdh.Model.initiateKeys
    simp only [bind, Option.bind, guard, Pure.pure, hsig1, hsig2, henc, hdh1, hdh2, hdh3,
      ↓reduceIte, show inp.trustedPeer = true from rfl, hopkB, Option.map_none,
      SignalPqxdh.dhOptNonZero]
    exact ⟨_, _, rfl⟩
  obtain ⟨dk, hdr, hIK⟩ := hIK_ex
  set rk0 := CryptoGames.HKDF.bytesToKey32 (ofU8 dk.rootKey)
  set ck0 := CryptoGames.HKDF.bytesToKey32 (ofU8 dk.chainKey)
  set pqr0 := CryptoGames.HKDF.bytesToKey32 (ofU8 dk.pqrKey)
  set coinsA := CryptoGames.HKDF.bytesToKey32 ((tInit.toList.drop 160).take 32)
  set ephA := KeyPair.generate W.C coinsA
  set pA := CryptoGames.Ratchet.rootKdf W.C.F rk0
    (W.C.X (clampScalar (CryptoGames.Ratchet.keyToBytesVec32 coinsA))
      (W.C.pubKey (clampScalar kb.spkPriv))).toList
  set idA_key : IdentityKey := ⟨(keyPairOf W.C meA.idPriv).publicKey⟩
  set idB_key : IdentityKey := ⟨⟨bundleB.idPub⟩⟩
  set sA0 := (((SessionState.new currentVersion idA_key idB_key pA.1
    ((pqxdhSpqrSession W).init .a2b pqr0)).addReceiverChain
    ⟨bundleB.spkPub⟩ ⟨ck0, 0#32⟩).setSenderChain
    ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage
  let xA := initiatorRecordExtras meA bundleB ⟨u8Vec 32 hdr.ekAPk⟩ (u8Vec 1568 hdr.kemCt)
  let gA : GhostState Bytes := ⟨.A, sA0, 0, [0]⟩
  refine ⟨xA, gA, pA, ck0, pqr0, ephA, ?_, rfl, rfl, rfl⟩
  unfold initiateState; rw [hIK]; dsimp only
  have hInitSess :
      initializeInitiatorSession W.C (pqxdhSpqrSession W) idA_key idB_key
        ⟨bundleB.spkPub⟩ rk0 ck0 pqr0 coinsA =
      .ok (((SessionState.new currentVersion idA_key idB_key pA.1
        ((pqxdhSpqrSession W).init .a2b pqr0)).addReceiverChain
        ⟨bundleB.spkPub⟩ ⟨ck0, 0#32⟩).setSenderChain ephA ⟨pA.2, 0#32⟩) := by
    dsimp only [initializeInitiatorSession, KeyPair.generate, bundleB, honestBundle,
      keyPairOf, pA]
    rw [rootCreateChain_honest W.C hXnz rk0 (CryptoGames.Ratchet.keyToBytesVec32 coinsA) kb.spkPriv]
    rfl
  rw [hInitSess]

private theorem nat_initiateState_some :
    ∃ (xA : RecordExtras) (gA : GhostState Bytes)
      (pA : CryptoGames.Ratchet.RootKey × CryptoGames.Ratchet.ChainKey)
      (ck0 pqr0 : BitVec 256) (ephA : KeyPair),
      initiateState natX realPEParams .A natMeA natBundleB natTInit = some (xA, gA) ∧
      gA.party = .A ∧
      gA.epoch = 0 ∧
      gA.session =
        (((SessionState.new currentVersion
            ⟨(keyPairOf realPEParams.C natMeA.idPriv).publicKey⟩
            ⟨⟨natBundleB.idPub⟩⟩ pA.1
            ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
          ⟨natBundleB.spkPub⟩ ⟨ck0, 0#32⟩).setSenderChain
          ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage := by
  refine initiateState_some_abstract natX realPEParams natMeA natMeB natKB natSpkSig natKlrSig
    natTInit realCrypto_x25519_ne_zero rfl ?_
  have hik_pk : vecU8 (keyPairOf realPEParams.C natMeB.idPriv).publicKey.bytes =
      natX.sigPkGen (vecU8 natMeB.idPriv) := by
    change vecU8 (CryptoGames.RFC7748.x25519PubFromSecretRef (clampScalar natMeB.idPriv)) =
      vecU8 (CryptoGames.RFC7748.x25519PubFromSecretRef
        (clampScalar (u8Vec 32 (vecU8 natMeB.idPriv))))
    rw [CryptoVerification.E2E.u8Vec_vecU8]
  unfold PreKeyBundleFields.signaturesVerify
  rw [Bool.and_eq_true]
  dsimp only [honestBundle, natKB, natSpkSig, natKlrSig, initiateInput]
  rw [vecU8_realXeddsaSignVec, vecU8_realXeddsaSignVec, hik_pk]
  have hec : SignalPqxdh.encodeEC (vecU8 (keyPairOf realPEParams.C natSpkPriv).publicKey.bytes) =
      toU8 (djbKey (keyPairOf realPEParams.C natSpkPriv).publicKey.bytes) := rfl
  have hkem : SignalPqxdh.encodeKEM (vecU8 natKlrPub) = toU8 (kyberKey natKlrPub) := rfl
  rw [hec, hkem]
  exact ⟨realXeddsaSign_correct _ _ _ _, realXeddsaSign_correct _ _ _ _⟩

/-- Concrete `RecordExtras` for Alice's post-`init` session. -/
noncomputable def natXA : RecordExtras :=
  Classical.choose nat_initiateState_some

/-- Concrete `GhostState` for Alice's post-`init` session. -/
noncomputable def natGA : GhostState Bytes :=
  Classical.choose (Classical.choose_spec nat_initiateState_some)

/-- Unfolded post-`init` session specification for `(natXA, natGA)`. -/
theorem nat_init_spec :
    ∃ (pA : CryptoGames.Ratchet.RootKey × CryptoGames.Ratchet.ChainKey)
      (ck0 pqr0 : BitVec 256) (ephA : KeyPair),
      initiateState natX realPEParams .A natMeA natBundleB natTInit =
        some (natXA, natGA) ∧
      natGA.party = .A ∧
      natGA.epoch = 0 ∧
      natGA.session =
        (((SessionState.new currentVersion
            ⟨(keyPairOf realPEParams.C natMeA.idPriv).publicKey⟩
            ⟨⟨natBundleB.idPub⟩⟩ pA.1
            ((pqxdhSpqrSession realPEParams).init .a2b pqr0)).addReceiverChain
          ⟨natBundleB.spkPub⟩ ⟨ck0, 0#32⟩).setSenderChain
          ephA ⟨pA.2, 0#32⟩).setUnacknowledgedPreKeyMessage :=
  Classical.choose_spec (Classical.choose_spec nat_initiateState_some)

/-- Concrete post-`init` initiator `PqParty`. -/
@[expose] noncomputable def natStA1 : PqParty :=
  { party := .A
    me := natMeA
    peerId := some ⟨⟨natBundleB.idPub⟩⟩
    session := some (natXA, natGA)
    signed := []
    oneTime := []
    kyberOneTime := []
    kyberLastResort := [] }

/-- `natStA1` lies in `PqxdhPartyInSpecDomain realPEParams`. -/
theorem nat_stA1_in_domain : PqxdhPartyInSpecDomain realPEParams natStA1 := by
  obtain ⟨pA, ck0, pqr0, ephA, hinit, hparty, _, _⟩ := nat_init_spec
  have hR : CryptoVerification.E2E.ReachablePqxdhSession realPEParams natMeA natXA natGA :=
    .initiate natX .A natMeA natBundleB natTInit natXA natGA hinit
  have hRfor : ReachablePqxdhSessionFor realPEParams (partyAddress .A) (partyAddress .B)
      natMeA natXA natGA :=
    reachablePqxdhSessionFor_partyAddress_iff.mpr hR
  have hrec_le :
      (CryptoVerification.E2E.encodeRecordUnderExtras (fun _ => natXA) natGA).length ≤
        1209331 :=
    reachPqFor_encodeRecord_le_1209331_of_eq hRfor rfl
  refine ⟨?_, ?_, List.nodup_nil, List.nodup_nil, List.nodup_nil, List.nodup_nil⟩
  · intro x g hEq
    simp only [natStA1, Option.some.injEq, Prod.mk.injEq] at hEq
    rcases hEq with ⟨rfl, rfl⟩
    exact ⟨⟨natGA, hR, rfl, rfl⟩, hparty, by omega⟩
  · intro f hf
    simp only [CryptoVerification.SignalSession.encodeDir, natStA1, List.map_nil,
      List.flatten_nil, List.append_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false] at hf
    have hcap : fileCapBytes = 2097152 := rfl
    rcases hf with ((rfl | rfl | rfl) | rfl) | rfl
    · dsimp only
      have htb : CryptoVerification.SignalSession.textBytes (partyAddress .A).text =
          bytesOfString (partyAddress .A).text :=
        LibsignalBinary.Proofs.Cli.AddressParamDefs.textBytes_validCliAddress
          (LibsignalBinary.Proofs.Cli.AddressParamDefs.validCliAddress_partyAddress .A)
      have hlen : (bytesOfString (partyAddress .A).text).length ≤ 8184 := by
        rw [bytesOfString, List.length_map, String.length_toList]
        have := (LibsignalBinary.Proofs.Cli.AddressParamDefs.validCliAddress_text_length
          (LibsignalBinary.Proofs.Cli.AddressParamDefs.validCliAddress_partyAddress .A)).2
        omega
      rw [hcap, htb]
      exact ⟨by omega, fun _ => by omega⟩
    · dsimp only; rw [hcap]
      have hl : (CryptoVerification.RecordCodecs.IdentityKeyPairStructure.encode
          ⟨djbKey (keyPairOf realPEParams.C natMeA.idPriv).publicKey.bytes,
           natMeA.idPriv.toList⟩).length < 256 := by
        have hlen1 :
            (djbKey (keyPairOf realPEParams.C natMeA.idPriv).publicKey.bytes).length = 33 := by
          simp [djbKey, List.Vector.toList_length]
        have hlen2 : natMeA.idPriv.toList.length = 32 := List.Vector.toList_length _
        have hne1 : djbKey (keyPairOf realPEParams.C natMeA.idPriv).publicKey.bytes ≠ [] := by
          intro h0; simp [h0] at hlen1
        have hne2 : natMeA.idPriv.toList ≠ [] := by
          intro h0; simp [h0] at hlen2
        dsimp only [CryptoVerification.RecordCodecs.IdentityKeyPairStructure.encode,
          CryptoVerification.RecordCodecs.encodeProto3BytesField]
        simp only [hne1, hne2, ↓reduceIte, CryptoVerification.LibsignalProtoCodec.encodeBytesField,
          List.length_append, hlen1, hlen2]
        decide
      exact ⟨by omega, fun _ => by omega⟩
    · dsimp only; rw [hcap]; exact ⟨by decide, fun _ => by decide⟩
    · dsimp only; rw [hcap]
      have hl : (⟨⟨natBundleB.idPub⟩⟩ : IdentityKey).serialize.length = 33 := by
        simp [IdentityKey.serialize, PublicKey.serialize]
      exact ⟨by omega, fun _ => by omega⟩
    · dsimp only; rw [hcap]; exact ⟨by omega, fun _ => by omega⟩

end BugInjection.Proofs.Computational.NatTail.SharedInitWitness
