/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.LegacyFromInit.TraceExplanation
public import Symbolic.Proofs.SpecLemmas.CliPureBytes -- proof-setup: allow-public-import
import Symbolic.Proofs.Refinement.Composed.Cli.Model -- shake: keep

/-!
# Bridge between `recordBytes` and `encodeRecord`

Proves `recordBytes_sessionToRecordRec_eq_encodeRecord`: `recordBytes` agrees with `encodeRecord`
on canonical sessions without pending pre-key fields.
-/

public section

set_option autoImplicit false

namespace Swarm.Phase0WholeFunctionBridge

open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (ChainKey IdentityKey MessageKeyGenerator PublicKey ReceiverChain SenderChain)
open CryptoGames.LibsignalSessionApi (Session)
open CryptoVerification
open CryptoVerification.LibsignalProtoCodec (WireType encodeKey encodeVarint encodeVarintAux)
open DY.Libsignal.Composed.Refinement (bytesField chainBytes msgField recordBytes u32Field)
open DY.Libsignal.Refinement (paddedVarint)

private theorem encodeVarintAux_length_le_rbb : ∀ (k : Nat) (v : BitVec 64),
    (encodeVarintAux k v).length ≤ k
  | 0, _ => by simp [encodeVarintAux]
  | k + 1, v => by
    unfold encodeVarintAux; split
    · simp
    · have ih := encodeVarintAux_length_le_rbb k (v >>> 7); simp only [List.length_cons]; omega

theorem paddedVarint_zero_of_lt_128 {n : Nat} (h : n < 128) :
    paddedVarint n 0 = [BitVec.ofNat 8 n] := by rw [paddedVarint]; simp [h]

theorem paddedVarint_zero_of_ge_128 {n : Nat} (h : 128 ≤ n) :
    paddedVarint n 0 = BitVec.ofNat 8 (n % 128 + 128) :: paddedVarint (n / 128) 0 := by
  rw [paddedVarint]; simp [show ¬(n < 128) by omega]

private theorem varint_cont_byte_eq (v : BitVec 64) :
    ((v &&& 0x7F) ||| 0x80).setWidth 8 = (v &&& 127#64).setWidth 8 + 128#8 := by
  have h1 : ((v &&& 0x7F) ||| 0x80).setWidth 8 = (v.setWidth 8 &&& 127#8) ||| 128#8 := by ext i hi; simp
  have h2 : (v &&& 127#64).setWidth 8 = v.setWidth 8 &&& 127#8 := by ext i hi; simp
  rw [h1, h2]; generalize v.setWidth 8 = b; revert b; decide

theorem paddedVarint_zero_eq_encodeVarintAux : ∀ (k : Nat) (n : Nat), k ≠ 0 → n < 2 ^ (7 * k) → n < 2 ^ 64 →
    paddedVarint n 0 = encodeVarintAux k (BitVec.ofNat 64 n)
  | 0, _, hk, _, _ => absurd rfl hk
  | k + 1, n, _, hpow, hn => by
    unfold encodeVarintAux
    have htoNat : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn]
    by_cases hlt : n < 128
    · rw [paddedVarint_zero_of_lt_128 hlt]
      simp only [show (BitVec.ofNat 64 n).toNat < 0x80 by omega, ↓reduceIte, List.cons.injEq, and_true]
      exact BitVec.eq_of_toNat_eq (by simp)
    · rw [paddedVarint_zero_of_ge_128 (by omega)]
      simp only [show ¬((BitVec.ofNat 64 n).toNat < 0x80) by omega, ↓reduceIte, List.cons.injEq]
      have hk_ne : k ≠ 0 := by rintro rfl; simp at hpow; omega
      have hdiv_pow : n / 128 < 2 ^ (7 * k) := by
        rw [Nat.div_lt_iff_lt_mul (by decide)]
        have : 2 ^ (7 * k) * 128 = 2 ^ (7 * (k + 1)) := by
          rw [show 7 * (k + 1) = 7 * k + 7 by omega, Nat.pow_add]
        omega
      refine ⟨?_, ?_⟩
      · rw [varint_cont_byte_eq]; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_add, BitVec.toNat_and, Nat.and_two_pow_sub_one_eq_mod _ 7]
      · rw [paddedVarint_zero_eq_encodeVarintAux k (n / 128) hk_ne hdiv_pow (by omega)]
        congr 1; apply BitVec.eq_of_toNat_eq
        simp [BitVec.toNat_ushiftRight, htoNat, Nat.shiftRight_eq_div_pow]; omega

theorem paddedVarint_zero_eq_encodeVarint (n : Nat) (hn : n < 2 ^ 64) :
    paddedVarint n 0 = encodeVarint (BitVec.ofNat 64 n) :=
  paddedVarint_zero_eq_encodeVarintAux 10 n (by decide) (by omega) hn

theorem u32Field_eq_uint32Field (tag : Nat) (v : BitVec 32) (htag : tag * 8 < 2 ^ 64 := by decide) :
    u32Field tag v = E2E.Record.uint32Field tag v := by
  unfold u32Field E2E.Record.uint32Field; split_ifs with hv
  · rfl
  · unfold DY.Libsignal.Refinement.encodeField encodeKey; dsimp [WireType.toNat]
    rw [paddedVarint_zero_eq_encodeVarint (tag * 8) htag,
      paddedVarint_zero_eq_encodeVarint v.toNat (by have := v.isLt; omega),
      show BitVec.ofNat 64 v.toNat = v.setWidth 64 from
        BitVec.eq_of_toNat_eq (by have := v.isLt; simp [BitVec.toNat_setWidth])]

theorem msgField_eq_lenField (tag : Nat) (body : List (BitVec 8))
    (hlen : body.length < 2 ^ 64) (htag : tag * 8 + 2 < 2 ^ 64 := by decide) :
    msgField tag body = E2E.Record.lenField tag body := by
  unfold msgField DY.Libsignal.Refinement.encodeField E2E.Record.lenField encodeKey
  dsimp [WireType.toNat]
  rw [paddedVarint_zero_eq_encodeVarint (tag * 8 + 2) htag, paddedVarint_zero_eq_encodeVarint body.length hlen]

theorem bytesField_eq_record_bytesField (tag : Nat) (b : List (BitVec 8))
    (hlen : b.length < 2 ^ 64) (htag : tag * 8 + 2 < 2 ^ 64 := by decide) :
    bytesField tag b = E2E.Record.bytesField tag b := by
  unfold bytesField E2E.Record.bytesField; split_ifs
  · rfl
  · exact msgField_eq_lenField tag b hlen htag

theorem encodeVarint_length_le_10 (v : BitVec 64) : (encodeVarint v).length ≤ 10 :=
  encodeVarintAux_length_le_rbb 10 v

theorem encodeKey_length_le_10 (tag : Nat) (wt : WireType) : (encodeKey tag wt).length ≤ 10 :=
  encodeVarint_length_le_10 _

theorem uint32Field_length_le_20 (tag : Nat) (v : BitVec 32) :
    (E2E.Record.uint32Field tag v).length ≤ 20 := by
  unfold E2E.Record.uint32Field; split_ifs
  · simp
  · have := encodeKey_length_le_10 tag .varint; have := encodeVarint_length_le_10 (v.setWidth 64)
    rw [List.length_append]; omega

theorem lenField_length_le (tag : Nat) (body : List (BitVec 8)) :
    (E2E.Record.lenField tag body).length ≤ body.length + 20 := by
  unfold E2E.Record.lenField
  have := encodeKey_length_le_10 tag .lengthDelimited
  have := encodeVarint_length_le_10 (BitVec.ofNat 64 body.length)
  simp only [List.length_append]; omega

theorem record_bytesField_length_le (tag : Nat) (b : List (BitVec 8)) :
    (E2E.Record.bytesField tag b).length ≤ b.length + 20 := by
  unfold E2E.Record.bytesField; split_ifs
  · simp
  · exact lenField_length_le tag b

theorem chainKey_field_eq_encChainKey (ck : ChainKey) :
    u32Field 1 ck.index ++ bytesField 2 (keyToBytes32 ck.key) = E2E.Record.encChainKey ck := by
  rw [u32Field_eq_uint32Field 1 ck.index, bytesField_eq_record_bytesField 2 _ (by simp [keyToBytes32])]; rfl

theorem encChainKey_length_lt (ck : ChainKey) : (E2E.Record.encChainKey ck).length < 128 := by
  unfold E2E.Record.encChainKey
  have := uint32Field_length_le_20 1 ck.index
  have := record_bytesField_length_le 2 (keyToBytes32 ck.key)
  have : (keyToBytes32 ck.key).length = 32 := by simp [keyToBytes32]
  rw [List.length_append]; omega

theorem chainBytes_sender_eq_encSenderChain (sc : SenderChain) :
    chainBytes
      { senderRatchetKey := sc.ratchetKey.publicKey.serialize
        senderRatchetKeyPrivate := sc.ratchetKey.privateKey.bytes.toList
        chainKey := some (sc.chainKey.index, keyToBytes32 sc.chainKey.key)
        messageKeys := [] } = E2E.Record.encSenderChain sc := by
  unfold chainBytes E2E.Record.encSenderChain
  dsimp only [Option.map_some, Option.getD_some, List.flatMap_nil, List.append_nil, E2E.Record.msgField]
  have : sc.ratchetKey.publicKey.serialize.length = 33 := by simp [PublicKey.serialize]
  have : sc.ratchetKey.privateKey.bytes.toList.length = 32 := List.Vector.toList_length _
  have := encChainKey_length_lt sc.chainKey
  rw [bytesField_eq_record_bytesField 1 _ (by omega), bytesField_eq_record_bytesField 2 _ (by omega),
    chainKey_field_eq_encChainKey sc.chainKey, msgField_eq_lenField 3 _ (by omega)]
  simp only [List.flatMap_nil, List.append_nil]

theorem messageKey_field_eq_encMessageKey (mk : MessageKeyGenerator) (hseed : mk.seed.length < 2 ^ 63) :
    u32Field 1 mk.counter ++ bytesField 5 mk.seed = E2E.Record.encMessageKey mk := by
  rw [u32Field_eq_uint32Field 1 mk.counter, bytesField_eq_record_bytesField 5 _ (by omega)]; rfl

theorem encMessageKey_length_le (mk : MessageKeyGenerator) :
    (E2E.Record.encMessageKey mk).length ≤ mk.seed.length + 40 := by
  unfold E2E.Record.encMessageKey
  have := uint32Field_length_le_20 1 mk.counter; have := record_bytesField_length_le 5 mk.seed
  rw [List.length_append]; omega

@[expose] def senderChainToChainRec (sc : SenderChain) : DY.Libsignal.Rust.ChainRec where
  senderRatchetKey := sc.ratchetKey.publicKey.serialize
  senderRatchetKeyPrivate := sc.ratchetKey.privateKey.bytes.toList
  chainKey := some (sc.chainKey.index, keyToBytes32 sc.chainKey.key)
  messageKeys := []

@[expose] def receiverChainToChainRec (rc : ReceiverChain) : DY.Libsignal.Rust.ChainRec where
  senderRatchetKey := rc.senderRatchetKey.serialize
  senderRatchetKeyPrivate := []
  chainKey := rc.chainKey.map fun ck => (ck.index, keyToBytes32 ck.key)
  messageKeys := rc.messageKeys.map fun mk => (mk.counter, mk.seed)

@[expose] def sessionToSessionRec (s : Session (List (BitVec 8))) : DY.Libsignal.Rust.SessionRec where
  sessionVersion := s.state.sessionVersion
  localIdentityPublic := s.state.localIdentity.serialize
  remoteIdentityPublic := (s.state.remoteIdentity.map IdentityKey.serialize).getD []
  rootKey := keyToBytes32 s.state.rootKey
  previousCounter := s.state.previousCounter
  senderChain := s.state.senderChain.map senderChainToChainRec
  receiverChains := s.state.receiverChains.map receiverChainToChainRec
  pendingPreKey := none
  remoteRegistrationId := s.remoteRegistrationId
  localRegistrationId := s.localRegistrationId
  aliceBaseKey := s.aliceBaseKey
  pendingKyberPreKey := none
  pqRatchetState := s.state.pqRatchetState

@[expose] def sessionToRecordRec (s : Session (List (BitVec 8))) : DY.Libsignal.Rust.RecordRec where
  current := sessionToSessionRec s
  previous := []

theorem chainBytes_receiver_eq_encReceiverChain (rc : ReceiverChain)
    (hseeds : ∀ mk ∈ rc.messageKeys, mk.seed.length < 2 ^ 63) :
    chainBytes (receiverChainToChainRec rc) = E2E.Record.encReceiverChain rc := by
  unfold chainBytes receiverChainToChainRec E2E.Record.encReceiverChain; dsimp only
  have : rc.senderRatchetKey.serialize.length = 33 := by simp [PublicKey.serialize]
  rw [show bytesField 2 [] = [] from rfl, List.append_nil, bytesField_eq_record_bytesField 1 _ (by omega)]
  have hck_opt : ((rc.chainKey.map fun ck => (ck.index, keyToBytes32 ck.key)).map fun k =>
        msgField 3 (u32Field 1 k.1 ++ bytesField 2 k.2)).getD [] =
      E2E.Record.msgField 3 (rc.chainKey.map E2E.Record.encChainKey) := by
    cases rc.chainKey with
    | none => rfl
    | some ck =>
      dsimp only [Option.map_some, Option.getD_some, E2E.Record.msgField]
      have := encChainKey_length_lt ck
      rw [chainKey_field_eq_encChainKey ck, msgField_eq_lenField 3 _ (by omega)]
  rw [hck_opt]; congr 1; rw [List.flatMap_map, List.flatMap_def]; congr 1
  refine List.map_congr_left fun mk hmk => ?_
  have := hseeds mk hmk; have := encMessageKey_length_le mk
  rw [messageKey_field_eq_encMessageKey mk ‹_›, msgField_eq_lenField 4 _ (by omega)]

/-- On a session with no pending pre-key fields and bounded field lengths, `recordBytes` agrees
with `encodeRecord`. -/
theorem recordBytes_sessionToRecordRec_eq_encodeRecord (s : Session (List (BitVec 8)))
    (hppk : s.pendingPreKey = none) (hpkp : s.pendingKyberPreKey = none)
    (halice : s.aliceBaseKey.length < 2 ^ 63) (hpq : s.state.pqRatchetState.length < 2 ^ 63)
    (hseeds : ∀ rc ∈ s.state.receiverChains, ∀ mk ∈ rc.messageKeys, mk.seed.length < 2 ^ 63)
    (hrc_len : ∀ rc ∈ s.state.receiverChains, (E2E.Record.encReceiverChain rc).length < 2 ^ 64)
    (hsess_len : (E2E.Record.encSession s).length < 2 ^ 64) :
    recordBytes (sessionToRecordRec s) = E2E.Record.encodeRecord ⟨some s⟩ := by
  unfold recordBytes sessionToRecordRec sessionToSessionRec E2E.Record.encodeRecord
  simp only [List.flatMap_nil, List.append_nil,
    Option.map_none, Option.getD_none, Option.map_some, E2E.Record.msgField]
  refine (congrArg (msgField 1) ?_).trans (msgField_eq_lenField 1 _ hsess_len)
  unfold E2E.Record.encSession; rw [hppk, hpkp]
  dsimp only [Option.map_none, E2E.Record.msgField, List.append_nil]
  have hrem_len : ((s.state.remoteIdentity.map IdentityKey.serialize).getD []).length < 2 ^ 64 := by
    cases s.state.remoteIdentity <;> simp [IdentityKey.serialize, PublicKey.serialize]
  have hsc_eq : ((Option.map senderChainToChainRec s.state.senderChain).map
        (msgField 6 ∘ chainBytes)).getD [] =
      E2E.Record.msgField 6 (s.state.senderChain.map E2E.Record.encSenderChain) := by
    cases s.state.senderChain with
    | none => rfl
    | some sc =>
      dsimp only [Option.map_some, Option.getD_some, Function.comp_apply,
        E2E.Record.msgField, senderChainToChainRec]
      rw [chainBytes_sender_eq_encSenderChain sc]
      refine msgField_eq_lenField 6 _ ?_
      unfold E2E.Record.encSenderChain; dsimp [E2E.Record.msgField]
      have := record_bytesField_length_le 1 sc.ratchetKey.publicKey.serialize
      have := record_bytesField_length_le 2 sc.ratchetKey.privateKey.bytes.toList
      have := lenField_length_le 3 (E2E.Record.encChainKey sc.chainKey)
      have := encChainKey_length_lt sc.chainKey
      have : sc.ratchetKey.publicKey.serialize.length = 33 := by simp [PublicKey.serialize]
      have : sc.ratchetKey.privateKey.bytes.toList.length = 32 := List.Vector.toList_length _
      simp only [List.length_append]; omega
  have hrc_eq : (List.map receiverChainToChainRec s.state.receiverChains).flatMap
        (msgField 7 ∘ chainBytes) =
      (s.state.receiverChains.map fun c => E2E.Record.lenField 7 (E2E.Record.encReceiverChain c)).flatten := by
    rw [List.flatMap_map, List.flatMap_def]; congr 1
    refine List.map_congr_left fun rc hrc => ?_
    dsimp only [Function.comp_apply]
    rw [chainBytes_receiver_eq_encReceiverChain rc (hseeds rc hrc), msgField_eq_lenField 7 _ (hrc_len rc hrc)]
  rw [u32Field_eq_uint32Field 1,
    bytesField_eq_record_bytesField 2 _ (by simp [IdentityKey.serialize, PublicKey.serialize]),
    bytesField_eq_record_bytesField 3 _ hrem_len,
    bytesField_eq_record_bytesField 4 _ (by simp [keyToBytes32]),
    u32Field_eq_uint32Field 5, hsc_eq, hrc_eq, u32Field_eq_uint32Field 10, u32Field_eq_uint32Field 11,
    bytesField_eq_record_bytesField 13 _ (by omega), bytesField_eq_record_bytesField 15 _ (by omega)]; simp [E2E.Record.msgField]

end Swarm.Phase0WholeFunctionBridge

namespace DY.Libsignal.TripleRatchet.Refinement
export DY.Libsignal.Composed.Refinement (
  vec32 bytesField u32Field msgField chainBytes recordBytes KeyInRecord
)
end DY.Libsignal.TripleRatchet.Refinement
