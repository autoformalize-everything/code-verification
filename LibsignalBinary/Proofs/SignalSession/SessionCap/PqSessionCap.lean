/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.UntrustedSpecs.SignalSession.PqSessionDefs
public import LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SignalSession.SessionCap.PqReachInv -- proof-setup: allow-public-import

/-!
# `ReachablePqxdhSession` Session-Record Byte Bound (`≤ 1,209,331 < fileCapBytes`)

Combines `ReachPqInvCli` (`≤ 923,135` B non-PQ overhead) with `TopStateTight` (`≤ 286,196` B SPQR V1
state) to bound every reachable PQXDH session encoding by `1,209,331` bytes
(`< fileCapBytes = 2^21`), both for arbitrary `(addrsAB, addrsBA : Option Bytes)`
(`ReachablePqxdhSessionWithAddrs`) and the legacy two-party specialization
(`ReachablePqxdhSession`), and extends the bound to all non-`.base-keys` files in
`encodeDirWithAddrs` / `encodeDir`.
-/

public section

set_option autoImplicit false

open CryptoGames (Party)
open CryptoGames.LibsignalSession (Crypto GhostState IdentityKey Params PublicKey SessionState SignalMessage)
open CryptoVerification.E2E (
  Bytes LocalIdentity PEParams PreKeyBundleFields PreKeyMessageFields ReachablePqxdhSession
  RecordExtras ResponderPreKeySecrets UnreachedPqxdhPrimitives djbKey encodeRecordUnderExtras
  initiateState initiateTapeLen keyPairOf kyberKey partyIdentityKey pqxdhSessionParams pqxdhSpqrSession
)
open CryptoVerification.LibsignalProtoCodec (encodeBytesField protoSignalCodec)
open CryptoVerification.RecordCodecs (
  IdentityKeyPairStructure PreKeyRecordStructure SignedPreKeyRecordStructure
  encodeProto3BytesField encodeProto3Fixed64Field encodeProto3Uint32Field le64Bytes
)
open CryptoVerification.SignalSession (
  Address PqKyberKey PqParty PqSignedKey addressFile baseKeysBytes baseKeysFile encodeDir
  fileCapBytes identityFile identityKeyPairFile kyberRecordBytes lastResortKyberPreKeyFile le32
  oneTimeKyberPreKeyFile oneTimePreKeyFile oneTimeRecordBytes partyAddress registrationIdFile
  sessionFile signedPreKeyFile signedRecordBytes textBytes
)

namespace LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap

open LibsignalBinary.Proofs.SignalSession.SessionCap.TopStateTight
  (TopStateTight topStateTight_init topStateTight_send topStateTight_recv topStateTight_length_le)
open LibsignalBinary.Proofs.SignalSession.SessionCap.PqReachInv
  (ReachPqInvCli recvPrekeyStateExpected initiateState_inv_ok recvPrekeyExpected_inv_ok
   params_send_inv_ok params_receive_inv_ok encodeVarint_length_le encodeKey_length_le)

/-! ## Address-Parametric Session & Directory Definitions (`Cli`-Free) -/

export LibsignalBinary.UntrustedSpecs.SignalSession (
  pqxdhSessionParamsWithAddrs recvPrekeyStateWithAddrs
  ReachablePqxdhSessionWithAddrs encodeDirWithAddrs
)

namespace ReachablePqxdhSessionWithAddrs
export LibsignalBinary.UntrustedSpecs.SignalSession.ReachablePqxdhSessionWithAddrs (
  initiate recvPrekey send recv
)
end ReachablePqxdhSessionWithAddrs

theorem encodeDirWithAddrs_partyAddress (W : PEParams) (st : PqParty) :
    encodeDirWithAddrs W (partyAddress st.party) (partyAddress st.party.other) st = encodeDir W st := by
  unfold encodeDirWithAddrs encodeDir; cases st.party <;> rfl

theorem reachablePqxdhSessionWithAddrs_of_reachPq {W : PEParams} {me : LocalIdentity}
    {x : RecordExtras} {g : GhostState Bytes} (hR : ReachablePqxdhSession W me x g) :
    ReachablePqxdhSessionWithAddrs W (pqxdhSessionParams W).addrAB (pqxdhSessionParams W).addrBA me x g := by
  have hp : pqxdhSessionParamsWithAddrs W (pqxdhSessionParams W).addrAB (pqxdhSessionParams W).addrBA =
      pqxdhSessionParams W := rfl
  induction hR with
  | initiate X P me b t x g hi => exact .initiate X P me b t x g hi
  | recvPrekey X P me k m rc x g pt hr => exact .recvPrekey X P me k m rc x g pt hr
  | send m r _ hlen ih => exact hp ▸ .send m r ih hlen
  | recv _ hlen hrec ih => exact .recv ih hlen (hp.symm ▸ hrec)

private theorem reachPqWithAddrs_inv_and_tight {W : PEParams} {addrsAB addrsBA : Option Bytes}
    {me : LocalIdentity} {x : RecordExtras} {g : GhostState Bytes}
    (hR : ReachablePqxdhSessionWithAddrs W addrsAB addrsBA me x g) :
    ReachPqInvCli W me x g ∧ TopStateTight W.C.F W.Q.K g.session.pqRatchetState := by
  induction hR with
  | initiate _ _ _ _ _ _ _ hi =>
    obtain ⟨hinv, seed, hpq⟩ := initiateState_inv_ok hi
    exact ⟨hinv, hpq ▸ topStateTight_init W.C.F W.Q.K .a2b seed⟩
  | recvPrekey _ _ _ _ _ _ _ _ _ hr =>
    obtain ⟨hinv, seed, msg, salt, hspqr⟩ := recvPrekeyExpected_inv_ok hr
    exact ⟨hinv, topStateTight_recv W.C.F W.Q.K (topStateTight_init W.C.F W.Q.K .b2a seed) hspqr⟩
  | send m r _ _ ih =>
    obtain ⟨hinv, hstep⟩ := params_send_inv_ok (p := pqxdhSessionParamsWithAddrs W addrsAB addrsBA) rfl m r ih.1
    exact ⟨hinv, hstep.elim (· ▸ ih.2) fun ⟨_, _, hspqr⟩ => topStateTight_send W.C.F W.Q.K ih.2 hspqr⟩
  | recv _ _ hrec ih =>
    obtain ⟨hinv, _, _, hspqr⟩ := params_receive_inv_ok rfl ih.1 hrec
    exact ⟨hinv, topStateTight_recv W.C.F W.Q.K ih.2 hspqr⟩

section Bounds
variable {W : PEParams} {addrsAB addrsBA : Option Bytes} {me : LocalIdentity}
  {x : RecordExtras} {g : GhostState Bytes}

theorem reachPqWithAddrs_invCli (hR : ReachablePqxdhSessionWithAddrs W addrsAB addrsBA me x g) :
    ReachPqInvCli W me x g := (reachPqWithAddrs_inv_and_tight hR).1

theorem reachPqWithAddrs_topStateTight (hR : ReachablePqxdhSessionWithAddrs W addrsAB addrsBA me x g) :
    TopStateTight W.C.F W.Q.K g.session.pqRatchetState := (reachPqWithAddrs_inv_and_tight hR).2

theorem reachPq_topStateTight (hR : ReachablePqxdhSession W me x g) :
    TopStateTight W.C.F W.Q.K g.session.pqRatchetState :=
  reachPqWithAddrs_topStateTight (reachablePqxdhSessionWithAddrs_of_reachPq hR)

theorem reachPqWithAddrs_pqLength_le_286196 (hR : ReachablePqxdhSessionWithAddrs W addrsAB addrsBA me x g) :
    g.session.pqRatchetState.length ≤ 286196 :=
  topStateTight_length_le W.C.F W.Q.K (reachPqWithAddrs_topStateTight hR)

theorem reachPq_pqLength_le_286196 (hR : ReachablePqxdhSession W me x g) :
    g.session.pqRatchetState.length ≤ 286196 :=
  reachPqWithAddrs_pqLength_le_286196 (reachablePqxdhSessionWithAddrs_of_reachPq hR)

theorem encodeRecordX_length_le_pq_add_923135_of_invCli (inv : ReachPqInvCli W me x g) :
    (encodeRecordUnderExtras (fun _ => x) g).length ≤ g.session.pqRatchetState.length + 923135 :=
  PqReachInv.encodeRecordX_length_le_pq_add_923135_of_invCli inv

theorem reachPqWithAddrs_encodeRecordX_length_le_pq_add_923135
    (hR : ReachablePqxdhSessionWithAddrs W addrsAB addrsBA me x g) :
    (encodeRecordUnderExtras (fun _ => x) g).length ≤ g.session.pqRatchetState.length + 923135 :=
  encodeRecordX_length_le_pq_add_923135_of_invCli (reachPqWithAddrs_invCli hR)

theorem reachPqWithAddrs_encodeRecordX_length_le_1209331
    (hR : ReachablePqxdhSessionWithAddrs W addrsAB addrsBA me x g) :
    (encodeRecordUnderExtras (fun _ => x) g).length ≤ 1209331 := by
  have hdr := reachPqWithAddrs_encodeRecordX_length_le_pq_add_923135 hR
  have hpq := reachPqWithAddrs_pqLength_le_286196 hR; omega

theorem reachPqWithAddrs_encodeRecordX_length_lt_fileCapBytes
    (hR : ReachablePqxdhSessionWithAddrs W addrsAB addrsBA me x g) :
    (encodeRecordUnderExtras (fun _ => x) g).length < fileCapBytes :=
  Nat.lt_of_le_of_lt (reachPqWithAddrs_encodeRecordX_length_le_1209331 hR) (by decide)

theorem reachPqWithAddrs_encodeRecordX_length_le_fileCapBytes
    (hR : ReachablePqxdhSessionWithAddrs W addrsAB addrsBA me x g) :
    (encodeRecordUnderExtras (fun _ => x) g).length ≤ fileCapBytes :=
  Nat.le_of_lt (reachPqWithAddrs_encodeRecordX_length_lt_fileCapBytes hR)

theorem reachPq_encodeRecordX_length_le_1209331 (hR : ReachablePqxdhSession W me x g) :
    (encodeRecordUnderExtras (fun _ => x) g).length ≤ 1209331 :=
  reachPqWithAddrs_encodeRecordX_length_le_1209331 (reachablePqxdhSessionWithAddrs_of_reachPq hR)

theorem reachPq_encodeRecordX_length_lt_fileCapBytes (hR : ReachablePqxdhSession W me x g) :
    (encodeRecordUnderExtras (fun _ => x) g).length < fileCapBytes :=
  reachPqWithAddrs_encodeRecordX_length_lt_fileCapBytes (reachablePqxdhSessionWithAddrs_of_reachPq hR)

theorem reachPq_encodeRecordX_length_le_fileCapBytes (hR : ReachablePqxdhSession W me x g) :
    (encodeRecordUnderExtras (fun _ => x) g).length ≤ fileCapBytes :=
  Nat.le_of_lt (reachPq_encodeRecordX_length_lt_fileCapBytes hR)

end Bounds

private theorem byteArray_loop_len (bs : ByteArray) (i : Nat) (acc : List UInt8) (hi : i ≤ bs.size) :
    (ByteArray.toList.loop bs i acc).length = acc.length + (bs.size - i) := by
  unfold ByteArray.toList.loop
  split
  · rw [byteArray_loop_len bs (i + 1) _ (by omega)]; simp; omega
  · simp; omega
termination_by bs.size - i
decreasing_by have : i < bs.size := ‹_›; omega

theorem textBytes_length_eq_utf8ByteSize (s : String) :
    (textBytes s).length = s.utf8ByteSize := by
  unfold textBytes CryptoVerification.LibsignalTripleRatchetRepr.utf8 ByteArray.toList
  rw [List.length_map, byteArray_loop_len _ 0 [] (Nat.zero_le _), String.toUTF8_eq_toByteArray]
  simp [String.size_toByteArray]

private theorem utf8ByteSize_ofList_le : ∀ cs : List Char,
    (String.ofList cs).utf8ByteSize ≤ 4 * cs.length
  | [] => by simp
  | c :: cs => by
    have hcons : String.ofList (c :: cs) = String.singleton c ++ String.ofList cs :=
      String.ext (by simp [String.toList_append, String.toList_ofList, String.toList_singleton])
    rw [hcons, String.utf8ByteSize_append, String.utf8ByteSize_singleton]
    have hc := Char.utf8Size_le_four c; have ih := utf8ByteSize_ofList_le cs
    simp only [List.length_cons]; omega

private theorem toDigits_length_le_three (n : Nat) (h : n < 1000) :
    (Nat.toDigits 10 n).length ≤ 3 := by
  rw [Nat.toDigits_eq_ite (by decide)]; split; · simp
  rw [List.length_append, List.length_singleton, Nat.toDigits_eq_ite (by decide)]; split; · simp
  rw [List.length_append, List.length_singleton, Nat.toDigits_eq_ite (by decide)]
  have h2 : (n / 10) / 10 < 10 := by omega
  simp [h2]

theorem textBytes_address_length_le_fileCapBytes
    (a : Address) (hn : a.name.utf8ByteSize ≤ 64) (hd : a.device ≤ 127) :
    (textBytes a.text).length ≤ fileCapBytes := by
  rw [textBytes_length_eq_utf8ByteSize]
  have hdot : ".".utf8ByteSize = 1 := by decide
  have hdev : (toString a.device).utf8ByteSize ≤ 12 := by
    rw [Nat.toString_eq_ofList_toDigits]
    have h1 := utf8ByteSize_ofList_le (Nat.toDigits 10 a.device)
    have h2 := toDigits_length_le_three a.device (by omega); omega
  simp only [Address.text, String.utf8ByteSize_append, fileCapBytes]; omega

theorem textBytes_partyAddress_length_le_fileCapBytes (P : Party) :
    (textBytes (partyAddress P).text).length ≤ fileCapBytes :=
  textBytes_address_length_le_fileCapBytes (partyAddress P)
    (by cases P <;> decide) (by cases P <;> decide)

theorem le32_length_le_fileCapBytes (v : BitVec 32) : (le32 v).length ≤ fileCapBytes := by
  simp [le32, fileCapBytes]

theorem identityKey_serialize_length_le_fileCapBytes (k : IdentityKey) :
    k.serialize.length ≤ fileCapBytes := by
  simp [IdentityKey.serialize, PublicKey.serialize, fileCapBytes]

private theorem encodeBytes3_length_le (tag : Nat) (v : List (BitVec 8)) :
    (encodeProto3BytesField tag v).length ≤ 20 + v.length := by
  unfold encodeProto3BytesField; split_ifs
  · simp
  · unfold encodeBytesField; simp only [List.length_append]
    have h1 := encodeKey_length_le tag .lengthDelimited
    have h2 := encodeVarint_length_le (BitVec.ofNat 64 v.length); omega

private theorem encodeUint32_3_length_le (tag : Nat) (v : BitVec 32) :
    (encodeProto3Uint32Field tag v).length ≤ 20 := by
  unfold encodeProto3Uint32Field; split_ifs
  · simp
  · have h1 := encodeKey_length_le tag .varint
    have h2 := encodeVarint_length_le (v.setWidth 64)
    change (CryptoVerification.LibsignalProtoCodec.encodeKey tag .varint ++
      CryptoVerification.LibsignalProtoCodec.encodeVarint (v.setWidth 64)).length ≤ 20
    simp only [List.length_append]; omega

private theorem encodeFixed64_3_length_le (tag : Nat) (v : BitVec 64) :
    (encodeProto3Fixed64Field tag v).length ≤ 18 := by
  unfold encodeProto3Fixed64Field; split_ifs
  · simp
  · have h1 := encodeKey_length_le tag .sixtyFourBit
    unfold le64Bytes; simp only [List.length_append, List.length_cons, List.length_nil]; omega

private theorem signedPreKeyStruct_encode_length_le (r : SignedPreKeyRecordStructure) :
    (SignedPreKeyRecordStructure.encode r).length ≤
      98 + r.publicKey.length + r.privateKey.length + r.signature.length := by
  unfold SignedPreKeyRecordStructure.encode; simp only [List.length_append]
  have h1 := encodeUint32_3_length_le 1 r.id; have h2 := encodeBytes3_length_le 2 r.publicKey
  have h3 := encodeBytes3_length_le 3 r.privateKey; have h4 := encodeBytes3_length_le 4 r.signature
  have h5 := encodeFixed64_3_length_le 5 r.timestamp; omega

theorem idKeyPair_encode_length_le_fileCapBytes (C : Crypto) (idPriv : List.Vector (BitVec 8) 32) :
    (IdentityKeyPairStructure.encode
      ⟨djbKey (keyPairOf C idPriv).publicKey.bytes, idPriv.toList⟩).length ≤ fileCapBytes := by
  unfold IdentityKeyPairStructure.encode; simp only [List.length_append]
  have h1 := encodeBytes3_length_le 1 (djbKey (keyPairOf C idPriv).publicKey.bytes)
  have h2 := encodeBytes3_length_le 2 idPriv.toList
  have hd : (djbKey (keyPairOf C idPriv).publicKey.bytes).length = 33 := by simp [djbKey]
  have hp : idPriv.toList.length = 32 := idPriv.2
  unfold fileCapBytes; omega

theorem signedRecordBytes_length_le_fileCapBytes (C : Crypto) (id : BitVec 32) (k : PqSignedKey) :
    (signedRecordBytes C id k).length ≤ fileCapBytes := by
  unfold signedRecordBytes
  have h := signedPreKeyStruct_encode_length_le
    ⟨id, djbKey (keyPairOf C k.priv).publicKey.bytes, k.priv.toList, k.sig.toList, k.timestamp⟩
  dsimp only at h
  have hd : (djbKey (keyPairOf C k.priv).publicKey.bytes).length = 33 := by simp [djbKey]
  have hp : k.priv.toList.length = 32 := k.priv.2
  have hs : k.sig.toList.length = 64 := k.sig.2
  unfold fileCapBytes; omega

theorem kyberRecordBytes_length_le_fileCapBytes (id : BitVec 32) (k : PqKyberKey) :
    (kyberRecordBytes id k).length ≤ fileCapBytes := by
  unfold kyberRecordBytes
  have h := signedPreKeyStruct_encode_length_le
    ⟨id, kyberKey k.pub, 0x08#8 :: k.sec.toList, k.sig.toList, k.timestamp⟩
  dsimp only at h
  have hpub : (kyberKey k.pub).length = 1569 := by simp [kyberKey]
  have hsec : (0x08#8 :: k.sec.toList).length = 3169 := by simp
  have hsig : k.sig.toList.length = 64 := k.sig.2
  unfold fileCapBytes; omega

theorem oneTimeRecordBytes_length_le_fileCapBytes (C : Crypto) (id : BitVec 32)
    (sk : List.Vector (BitVec 8) 32) :
    (oneTimeRecordBytes C id sk).length ≤ fileCapBytes := by
  unfold oneTimeRecordBytes PreKeyRecordStructure.encode; simp only [List.length_append]
  have h1 := encodeUint32_3_length_le 1 id
  have h2 := encodeBytes3_length_le 2 (djbKey (keyPairOf C sk).publicKey.bytes)
  have h3 := encodeBytes3_length_le 3 sk.toList
  have hd : (djbKey (keyPairOf C sk).publicKey.bytes).length = 33 := by simp [djbKey]
  have hp : sk.toList.length = 32 := sk.2
  unfold fileCapBytes; omega

theorem encodeDirWithAddrs_nonBaseKeys_length_le_fileCapBytes_of_textLen (W : PEParams)
    (myAddr peerAddr : Address) (ht : (textBytes myAddr.text).length ≤ fileCapBytes)
    (addrsAB addrsBA : Option Bytes) (st : PqParty)
    (hsess : ∀ x g, st.session = some (x, g) →
      ∃ g₀, ReachablePqxdhSessionWithAddrs W addrsAB addrsBA st.me x g₀ ∧ g₀.session = g.session) :
    ∀ f ∈ encodeDirWithAddrs W myAddr peerAddr st,
      (∀ i, f.1 ≠ baseKeysFile i) → f.2.length ≤ fileCapBytes := by
  intro f hf hne; unfold encodeDirWithAddrs at hf; simp only [List.mem_append] at hf
  rcases hf with ((((((hf | hf) | hf) | hf) | hf) | hf) | hf)
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact ht
    · exact idKeyPair_encode_length_le_fileCapBytes W.C st.me.idPriv
    · exact le32_length_le_fileCapBytes st.me.regId
  · cases hp : st.peerId with
    | none => simp [hp] at hf
    | some k => simp only [hp, List.mem_singleton] at hf; subst hf; exact identityKey_serialize_length_le_fileCapBytes k
  · cases hs : st.session with
    | none => simp [hs] at hf
    | some xg =>
      rcases xg with ⟨x, g⟩; simp only [hs, List.mem_singleton] at hf; subst hf
      obtain ⟨g₀, hR₀, hs₀⟩ := hsess x g hs
      have heq : encodeRecordUnderExtras (fun _ => x) g₀ = encodeRecordUnderExtras (fun _ => x) g := by
        unfold encodeRecordUnderExtras; rw [hs₀]
      exact heq ▸ reachPqWithAddrs_encodeRecordX_length_le_fileCapBytes hR₀
  · rcases List.mem_map.mp hf with ⟨⟨i, k⟩, -, rfl⟩; exact signedRecordBytes_length_le_fileCapBytes W.C i k
  · rcases List.mem_map.mp hf with ⟨⟨i, optSk⟩, -, rfl⟩
    cases optSk with
    | none => simp [fileCapBytes]
    | some sk => exact oneTimeRecordBytes_length_le_fileCapBytes W.C i sk
  · rcases List.mem_map.mp hf with ⟨⟨i, optK⟩, -, rfl⟩
    cases optK with
    | none => simp [fileCapBytes]
    | some k => exact kyberRecordBytes_length_le_fileCapBytes i k
  · rcases List.mem_flatten.mp hf with ⟨sub, hsub, hf_in⟩
    rcases List.mem_map.mp hsub with ⟨⟨i, k, _⟩, -, rfl⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf_in
    rcases hf_in with rfl | rfl
    · exact kyberRecordBytes_length_le_fileCapBytes i k
    · exact absurd rfl (hne i)

theorem encodeDirWithAddrs_nonBaseKeys_length_le_fileCapBytes (W : PEParams)
    (myAddr peerAddr : Address) (hn : myAddr.name.utf8ByteSize ≤ 64) (hd : myAddr.device ≤ 127)
    (addrsAB addrsBA : Option Bytes) (st : PqParty)
    (hsess : ∀ x g, st.session = some (x, g) →
      ∃ g₀, ReachablePqxdhSessionWithAddrs W addrsAB addrsBA st.me x g₀ ∧ g₀.session = g.session) :
    ∀ f ∈ encodeDirWithAddrs W myAddr peerAddr st,
      (∀ i, f.1 ≠ baseKeysFile i) → f.2.length ≤ fileCapBytes :=
  encodeDirWithAddrs_nonBaseKeys_length_le_fileCapBytes_of_textLen W myAddr peerAddr
    (textBytes_address_length_le_fileCapBytes myAddr hn hd) addrsAB addrsBA st hsess

theorem encodeDir_nonBaseKeys_length_le_fileCapBytes (W : PEParams) (st : PqParty)
    (hsess : ∀ x g, st.session = some (x, g) →
      ∃ g₀, ReachablePqxdhSession W st.me x g₀ ∧ g₀.session = g.session) :
    ∀ f ∈ encodeDir W st, (∀ i, f.1 ≠ baseKeysFile i) → f.2.length ≤ fileCapBytes := by
  rw [← encodeDirWithAddrs_partyAddress]
  exact encodeDirWithAddrs_nonBaseKeys_length_le_fileCapBytes_of_textLen W
    (partyAddress st.party) (partyAddress st.party.other)
    (textBytes_partyAddress_length_le_fileCapBytes st.party)
    (pqxdhSessionParams W).addrAB (pqxdhSessionParams W).addrBA st
    (fun x g hs => let ⟨g₀, hR₀, hs₀⟩ := hsess x g hs
      ⟨g₀, reachablePqxdhSessionWithAddrs_of_reachPq hR₀, hs₀⟩)

end LibsignalBinary.Proofs.SignalSession.SessionCap.PqSessionCap
