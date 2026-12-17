/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Sem -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.PQGamma -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Initiate.InitRej -- proof-setup: allow-public-import
public import Symbolic.Proofs.Hooks2.BridgeXPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.SpecLemmas.Model.PQXDH.StateMachine -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.SHARED.SpqrX.Prost.MessageMerge.AppendX
import Symbolic.Proofs.Refinement.LemmasPure

/-!
# SPQR State-Size Bounds and Root-Chain Gamma Lemmas

Upper bounds on encoded protobuf byte lengths for SPQR v1 state messages
(`encodeState_length_le_rawPqState`), together with Alice session constructors and `gamma`
correspondence for `rootCreateChain` (`rootCreateChain_eq_gamma_createChain_aliceLit`).
-/

public section

set_option autoImplicit false

namespace CryptoVerification.SpqrV1.Top.StateSize.SymP3

open CryptoVerification.LibsignalSpqrV1
open CryptoVerification.SpqrV1.Prost.MessageMerge.SymP3

theorem encodeVarintAux_length_le (fuel : Nat) (v : BitVec 64) :
    (Proto.encodeVarintAux fuel v).length ≤ fuel + 1 := by
  induction fuel generalizing v with
  | zero => simp [Proto.encodeVarintAux]
  | succ fuel ih =>
    simp only [Proto.encodeVarintAux]; split
    · simp
    · simp only [List.length_cons]; have := ih (v >>> 7); omega

theorem encodeVarint_length_le (v : BitVec 64) : (Proto.encodeVarint v).length ≤ 11 :=
  encodeVarintAux_length_le 10 v

theorem encodeKey_length_le (tag : BitVec 32) (wt : Proto.WireType) :
    (Proto.encodeKey tag wt).length ≤ 11 := encodeVarint_length_le _

theorem encodeUint32Field_length_le (tag : BitVec 32) (v : BitVec 32) :
    (Proto.encodeUint32Field tag v).length ≤ 22 := by
  unfold Proto.encodeUint32Field; split; · simp
  rw [List.length_append]
  have := encodeKey_length_le tag .varint; have := encodeVarint_length_le (v.zeroExtend 64); omega

theorem encodeUint64Field_length_le (tag : BitVec 32) (v : BitVec 64) :
    (Proto.encodeUint64Field tag v).length ≤ 22 := by
  unfold Proto.encodeUint64Field; split; · simp
  rw [List.length_append]
  have := encodeKey_length_le tag .varint; have := encodeVarint_length_le v; omega

theorem encodeInt32Field_length_le (tag : BitVec 32) (v : BitVec 32) :
    (Proto.encodeInt32Field tag v).length ≤ 22 := by
  unfold Proto.encodeInt32Field; split; · simp
  rw [List.length_append]
  have := encodeKey_length_le tag .varint; have := encodeVarint_length_le (v.signExtend 64); omega

theorem encodeBoolField_length_le (tag : BitVec 32) (v : Bool) :
    (Proto.encodeBoolField tag v).length ≤ 12 := by
  unfold Proto.encodeBoolField; split
  · rw [List.length_append]; have := encodeKey_length_le tag .varint; simp; omega
  · simp

private theorem encodeBytesUncond_le (tag : BitVec 32) (v : Bytes) :
    (Proto.encodeBytesUncond tag v).length ≤ v.length + 22 := by
  unfold Proto.encodeBytesUncond; simp only [List.length_append]
  have := encodeKey_length_le tag .lengthDelimited
  have := encodeVarint_length_le (BitVec.ofNat 64 v.length); omega

theorem encodeBytesField_length_le (tag : BitVec 32) (v : Bytes) :
    (Proto.encodeBytesField tag v).length ≤ v.length + 22 := by
  unfold Proto.encodeBytesField; split
  · simp
  · exact encodeBytesUncond_le tag v

private theorem encodeRepeatedBytes_le (tag : BitVec 32) (vs : List Bytes) :
    (Proto.encodeRepeatedBytes tag vs).length ≤ (vs.map (fun v => v.length + 22)).sum := by
  induction vs with
  | nil => simp [Proto.encodeRepeatedBytes]
  | cons v rest ih =>
    simp only [Proto.encodeRepeatedBytes, List.foldr_cons, List.length_append, List.map_cons, List.sum_cons]
    have := encodeBytesUncond_le tag v
    have : (List.foldr (fun v acc => Proto.encodeBytesUncond tag v ++ acc) [] rest).length ≤ _ := ih
    omega

theorem encodeMessage_length_le {M : Type} (encodeRaw : M → Bytes) (tag : BitVec 32) (m : M) :
    (Proto.encodeMessage encodeRaw tag m).length ≤ (encodeRaw m).length + 22 := by
  unfold Proto.encodeMessage; simp only [List.length_append]
  have := encodeKey_length_le tag .lengthDelimited
  have := encodeVarint_length_le (BitVec.ofNat 64 (encodeRaw m).length); omega

@[expose] def optRaw {α : Type} (f : α → Nat) : Option α → Nat
  | none => 0
  | some x => f x

@[simp] theorem optRaw_none {α : Type} (f : α → Nat) : optRaw f none = 0 := rfl
@[simp] theorem optRaw_some {α : Type} (f : α → Nat) (x : α) : optRaw f (some x) = f x := rfl

private theorem encodeOptMessage_le {M : Type} (encodeRaw : M → Bytes) (f : M → Nat) (C : Nat)
    (hle : ∀ m, (encodeRaw m).length ≤ f m + C) (tag : BitVec 32) (opt : Option M) :
    (Proto.encodeOptMessage encodeRaw tag opt).length ≤ optRaw f opt + (C + 22) := by
  cases opt with
  | none => simp [Proto.encodeOptMessage]
  | some m =>
    simp only [Proto.encodeOptMessage, optRaw_some]
    have := encodeMessage_length_le encodeRaw tag m; have := hle m; omega

private theorem encodeRepeatedMessage_le {M : Type} (encodeRaw : M → Bytes) (f : M → Nat) (C : Nat)
    (hle : ∀ m, (encodeRaw m).length + 22 ≤ f m + C) (tag : BitVec 32) (ms : List M) :
    (Proto.encodeRepeatedMessage encodeRaw tag ms).length ≤ (ms.map (fun m => f m + C)).sum := by
  induction ms with
  | nil => simp [Proto.encodeRepeatedMessage]
  | cons m rest ih =>
    simp only [Proto.encodeRepeatedMessage, List.foldr_cons, List.length_append, List.map_cons, List.sum_cons]
    have := encodeMessage_length_le encodeRaw tag m; have := hle m
    have : (List.foldr (fun m acc => Proto.encodeMessage encodeRaw tag m ++ acc) [] rest).length ≤ _ := ih
    omega

def rawEpochDir (ed : EpochDirectionPB) : Nat := ed.next.length + ed.prev.length
def rawChainEpoch (ep : ChainEpochPB) : Nat := optRaw rawEpochDir ep.send + optRaw rawEpochDir ep.recv
@[expose] def rawChain (ch : ChainPB) : Nat :=
  (ch.links.map (fun ep => rawChainEpoch ep + 200)).sum + ch.nextRoot.length
@[expose] def rawAuth (a : ProtoAuthenticator) : Nat := a.rootKey.length + a.macKey.length
@[expose] def rawPolyEnc (pe : PolynomialEncoder) : Nat :=
  (pe.pts.map (fun b => b.length + 22)).sum + (pe.polys.map (fun b => b.length + 22)).sum
@[expose] def rawPolyDec (pd : PolynomialDecoder) : Nat := (pd.pts.map (fun b => b.length + 22)).sum
@[expose] def rawUcKeysUnsampled (m : V1State.Unchunked.KeysUnsampled) : Nat := optRaw rawAuth m.auth
@[expose] def rawUcHeaderSent (m : V1State.Unchunked.HeaderSent) : Nat :=
  optRaw rawAuth m.auth + m.ek.length + m.dk.length
@[expose] def rawUcEkSent (m : V1State.Unchunked.EkSent) : Nat := optRaw rawAuth m.auth + m.dk.length
@[expose] def rawUcEkSentCt1Received (m : V1State.Unchunked.EkSentCt1Received) : Nat :=
  optRaw rawAuth m.auth + m.dk.length + m.ct1.length
@[expose] def rawUcNoHeaderReceived (m : V1State.Unchunked.NoHeaderReceived) : Nat := optRaw rawAuth m.auth
@[expose] def rawUcHeaderReceived (m : V1State.Unchunked.HeaderReceived) : Nat :=
  optRaw rawAuth m.auth + m.hdr.length
@[expose] def rawUcCt1Sent (m : V1State.Unchunked.Ct1Sent) : Nat :=
  optRaw rawAuth m.auth + m.hdr.length + m.es.length + m.ct1.length
@[expose] def rawUcCt1SentEkReceived (m : V1State.Unchunked.Ct1SentEkReceived) : Nat :=
  optRaw rawAuth m.auth + m.es.length + m.ek.length + m.ct1.length
@[expose] def rawUcCt2Sent (m : V1State.Unchunked.Ct2Sent) : Nat := optRaw rawAuth m.auth
@[expose] def rawChKeysUnsampled (m : V1State.Chunked.KeysUnsampled) : Nat := optRaw rawUcKeysUnsampled m.uc
@[expose] def rawChKeysSampled (m : V1State.Chunked.KeysSampled) : Nat :=
  optRaw rawUcHeaderSent m.uc + optRaw rawPolyEnc m.sendingHdr
@[expose] def rawChHeaderSent (m : V1State.Chunked.HeaderSent) : Nat :=
  optRaw rawUcEkSent m.uc + optRaw rawPolyEnc m.sendingEk + optRaw rawPolyDec m.receivingCt1
@[expose] def rawChCt1Received (m : V1State.Chunked.Ct1Received) : Nat :=
  optRaw rawUcEkSentCt1Received m.uc + optRaw rawPolyEnc m.sendingEk
@[expose] def rawChEkSentCt1Received (m : V1State.Chunked.EkSentCt1Received) : Nat :=
  optRaw rawUcEkSentCt1Received m.uc + optRaw rawPolyDec m.receivingCt2
@[expose] def rawChNoHeaderReceived (m : V1State.Chunked.NoHeaderReceived) : Nat :=
  optRaw rawUcNoHeaderReceived m.uc + optRaw rawPolyDec m.receivingHdr
@[expose] def rawChHeaderReceived (m : V1State.Chunked.HeaderReceived) : Nat :=
  optRaw rawUcHeaderReceived m.uc + optRaw rawPolyDec m.receivingEk
@[expose] def rawChCt1Sampled (m : V1State.Chunked.Ct1Sampled) : Nat :=
  optRaw rawUcCt1Sent m.uc + optRaw rawPolyEnc m.sendingCt1 + optRaw rawPolyDec m.receivingEk
@[expose] def rawChEkReceivedCt1Sampled (m : V1State.Chunked.EkReceivedCt1Sampled) : Nat :=
  optRaw rawUcCt1SentEkReceived m.uc + optRaw rawPolyEnc m.sendingCt1
@[expose] def rawChCt1Acknowledged (m : V1State.Chunked.Ct1Acknowledged) : Nat :=
  optRaw rawUcCt1Sent m.uc + optRaw rawPolyDec m.receivingEk
@[expose] def rawChCt2Sampled (m : V1State.Chunked.Ct2Sampled) : Nat :=
  optRaw rawUcCt2Sent m.uc + optRaw rawPolyEnc m.sendingCt2
@[expose] def rawInnerState : V1State.InnerState → Nat
  | .keysUnsampled v        => rawChKeysUnsampled v
  | .keysSampled v          => rawChKeysSampled v
  | .headerSent v           => rawChHeaderSent v
  | .ct1Received v          => rawChCt1Received v
  | .ekSentCt1Received v    => rawChEkSentCt1Received v
  | .noHeaderReceived v     => rawChNoHeaderReceived v
  | .headerReceived v       => rawChHeaderReceived v
  | .ct1Sampled v           => rawChCt1Sampled v
  | .ekReceivedCt1Sampled v => rawChEkReceivedCt1Sampled v
  | .ct1Acknowledged v      => rawChCt1Acknowledged v
  | .ct2Sampled v           => rawChCt2Sampled v
@[expose] def rawV1State (m : V1State) : Nat := optRaw rawInnerState m.innerState
@[expose] def rawPqInner : PqRatchetState.Inner → Nat | .v1 v => rawV1State v
@[expose] def rawVN (m : VersionNegotiationPB) : Nat := m.authKey.length
@[expose] def rawPqState (m : PqRatchetState) : Nat :=
  optRaw rawVN m.versionNegotiation + optRaw rawChain m.chain + optRaw rawPqInner m.inner

local macro "pb_add_le" : tactic => `(tactic| repeat first
  | apply Nat.add_le_add
  | exact encodeUint32Field_length_le _ _
  | exact encodeUint64Field_length_le _ _
  | exact encodeInt32Field_length_le _ _
  | exact encodeBoolField_length_le _ _
  | exact encodeBytesField_length_le _ _
  | exact encodeRepeatedBytes_le _ _
  | apply_assumption)

local macro "pb_base" : tactic => `(tactic| (
  simp only [List.length_append]
  apply Nat.le_trans
  · pb_add_le
  · omega))

private theorem optAuth_le (t : BitVec 32) (o : Option ProtoAuthenticator) :
    (Proto.encodeOptMessage ProtoAuthenticator.encodeRaw t o).length ≤ optRaw rawAuth o + 66 :=
  encodeOptMessage_le ProtoAuthenticator.encodeRaw rawAuth 44
    (fun m => by unfold ProtoAuthenticator.encodeRaw rawAuth; pb_base) t o

private theorem optPolyEnc_le (t : BitVec 32) (o : Option PolynomialEncoder) :
    (Proto.encodeOptMessage PolynomialEncoder.encodeRaw t o).length ≤ optRaw rawPolyEnc o + 44 :=
  encodeOptMessage_le PolynomialEncoder.encodeRaw rawPolyEnc 22
    (fun m => by unfold PolynomialEncoder.encodeRaw rawPolyEnc; pb_base) t o

private theorem optPolyDec_le (t : BitVec 32) (o : Option PolynomialDecoder) :
    (Proto.encodeOptMessage PolynomialDecoder.encodeRaw t o).length ≤ optRaw rawPolyDec o + 78 :=
  encodeOptMessage_le PolynomialDecoder.encodeRaw rawPolyDec 56
    (fun m => by unfold PolynomialDecoder.encodeRaw rawPolyDec; pb_base) t o

local macro "pb_uc" : tactic => `(tactic| (have := optAuth_le; pb_base))

theorem ucKeysUnsampled_encodeRaw_length_le (m : V1State.Unchunked.KeysUnsampled) :
    (V1State.Unchunked.KeysUnsampled.encodeRaw m).length ≤ rawUcKeysUnsampled m + 88 := by
  unfold V1State.Unchunked.KeysUnsampled.encodeRaw rawUcKeysUnsampled; pb_uc
theorem ucHeaderSent_encodeRaw_length_le (m : V1State.Unchunked.HeaderSent) :
    (V1State.Unchunked.HeaderSent.encodeRaw m).length ≤ rawUcHeaderSent m + 132 := by
  unfold V1State.Unchunked.HeaderSent.encodeRaw rawUcHeaderSent; pb_uc
theorem ucEkSent_encodeRaw_length_le (m : V1State.Unchunked.EkSent) :
    (V1State.Unchunked.EkSent.encodeRaw m).length ≤ rawUcEkSent m + 110 := by
  unfold V1State.Unchunked.EkSent.encodeRaw rawUcEkSent; pb_uc
theorem ucEkSentCt1Received_encodeRaw_length_le (m : V1State.Unchunked.EkSentCt1Received) :
    (V1State.Unchunked.EkSentCt1Received.encodeRaw m).length ≤ rawUcEkSentCt1Received m + 132 := by
  unfold V1State.Unchunked.EkSentCt1Received.encodeRaw rawUcEkSentCt1Received; pb_uc
theorem ucNoHeaderReceived_encodeRaw_length_le (m : V1State.Unchunked.NoHeaderReceived) :
    (V1State.Unchunked.NoHeaderReceived.encodeRaw m).length ≤ rawUcNoHeaderReceived m + 88 := by
  unfold V1State.Unchunked.NoHeaderReceived.encodeRaw rawUcNoHeaderReceived; pb_uc
theorem ucHeaderReceived_encodeRaw_length_le (m : V1State.Unchunked.HeaderReceived) :
    (V1State.Unchunked.HeaderReceived.encodeRaw m).length ≤ rawUcHeaderReceived m + 110 := by
  unfold V1State.Unchunked.HeaderReceived.encodeRaw rawUcHeaderReceived; pb_uc
theorem ucCt1Sent_encodeRaw_length_le (m : V1State.Unchunked.Ct1Sent) :
    (V1State.Unchunked.Ct1Sent.encodeRaw m).length ≤ rawUcCt1Sent m + 154 := by
  unfold V1State.Unchunked.Ct1Sent.encodeRaw rawUcCt1Sent; pb_uc
theorem ucCt1SentEkReceived_encodeRaw_length_le (m : V1State.Unchunked.Ct1SentEkReceived) :
    (V1State.Unchunked.Ct1SentEkReceived.encodeRaw m).length ≤ rawUcCt1SentEkReceived m + 154 := by
  unfold V1State.Unchunked.Ct1SentEkReceived.encodeRaw rawUcCt1SentEkReceived; pb_uc
theorem ucCt2Sent_encodeRaw_length_le (m : V1State.Unchunked.Ct2Sent) :
    (V1State.Unchunked.Ct2Sent.encodeRaw m).length ≤ rawUcCt2Sent m + 88 := by
  unfold V1State.Unchunked.Ct2Sent.encodeRaw rawUcCt2Sent; pb_uc

theorem v1State_encodeRaw_length_le (m : V1State) : (V1State.encodeRaw m).length ≤ rawV1State m + 400 := by
  unfold V1State.encodeRaw rawV1State
  rcases m.innerState with _ | is; · simp
  simp only [optRaw_some]
  have hpe := optPolyEnc_le; have hpd := optPolyDec_le
  have h1 := encodeOptMessage_le _ rawUcKeysUnsampled 88 ucKeysUnsampled_encodeRaw_length_le
  have h2 := encodeOptMessage_le _ rawUcHeaderSent 132 ucHeaderSent_encodeRaw_length_le
  have h3 := encodeOptMessage_le _ rawUcEkSent 110 ucEkSent_encodeRaw_length_le
  have h4 := encodeOptMessage_le _ rawUcEkSentCt1Received 132 ucEkSentCt1Received_encodeRaw_length_le
  have h5 := encodeOptMessage_le _ rawUcNoHeaderReceived 88 ucNoHeaderReceived_encodeRaw_length_le
  have h6 := encodeOptMessage_le _ rawUcHeaderReceived 110 ucHeaderReceived_encodeRaw_length_le
  have h7 := encodeOptMessage_le _ rawUcCt1Sent 154 ucCt1Sent_encodeRaw_length_le
  have h8 := encodeOptMessage_le _ rawUcCt1SentEkReceived 154 ucCt1SentEkReceived_encodeRaw_length_le
  have h9 := encodeOptMessage_le _ rawUcCt2Sent 88 ucCt2Sent_encodeRaw_length_le
  cases is <;>
    (apply Nat.le_trans (encodeMessage_length_le _ _ _)
     simp only [rawInnerState,
       V1State.Chunked.KeysUnsampled.encodeRaw, rawChKeysUnsampled,
       V1State.Chunked.KeysSampled.encodeRaw, rawChKeysSampled,
       V1State.Chunked.HeaderSent.encodeRaw, rawChHeaderSent,
       V1State.Chunked.Ct1Received.encodeRaw, rawChCt1Received,
       V1State.Chunked.EkSentCt1Received.encodeRaw, rawChEkSentCt1Received,
       V1State.Chunked.NoHeaderReceived.encodeRaw, rawChNoHeaderReceived,
       V1State.Chunked.HeaderReceived.encodeRaw, rawChHeaderReceived,
       V1State.Chunked.Ct1Sampled.encodeRaw, rawChCt1Sampled,
       V1State.Chunked.EkReceivedCt1Sampled.encodeRaw, rawChEkReceivedCt1Sampled,
       V1State.Chunked.Ct1Acknowledged.encodeRaw, rawChCt1Acknowledged,
       V1State.Chunked.Ct2Sampled.encodeRaw, rawChCt2Sampled, List.length_append]
     apply Nat.le_trans
     · apply Nat.add_le_add_right; pb_add_le
     · omega)

theorem encodeState_length_le_rawPqState (m : PqRatchetState) :
    (Proto.encodeState m).length ≤ rawPqState m + 752 := by
  have hcp : ∀ t o, (Proto.encodeOptMessage ChainParamsPB.encodeRaw t o).length ≤ 66 := fun t o => by
    have h := encodeOptMessage_le ChainParamsPB.encodeRaw (fun _ => 0) 44
      (fun c => by unfold ChainParamsPB.encodeRaw; pb_base) t o
    cases o <;> simp at h ⊢ <;> omega
  have hvn : ∀ v, (VersionNegotiationPB.encodeRaw v).length ≤ rawVN v + 132 := fun v => by
    unfold VersionNegotiationPB.encodeRaw rawVN; pb_base
  have hch : ∀ c, (ChainPB.encodeRaw c).length ≤ rawChain c + 154 := fun c => by
    have hed : ∀ ed, (EpochDirectionPB.encodeRaw ed).length ≤ rawEpochDir ed + 66 := fun ed => by
      unfold EpochDirectionPB.encodeRaw rawEpochDir; pb_base
    have hep : ∀ ep, (ChainEpochPB.encodeRaw ep).length + 22 ≤ rawChainEpoch ep + 200 := fun ep => by
      have hedOpt := encodeOptMessage_le _ rawEpochDir 66 hed
      have h : (ChainEpochPB.encodeRaw ep).length ≤ rawChainEpoch ep + 176 := by
        unfold ChainEpochPB.encodeRaw rawChainEpoch; pb_base
      omega
    have hrep := encodeRepeatedMessage_le _ rawChainEpoch 200 hep
    unfold ChainPB.encodeRaw rawChain; pb_base
  show (PqRatchetState.encodeRaw m).length ≤ rawPqState m + 752
  unfold PqRatchetState.encodeRaw rawPqState; simp only [List.length_append]
  have := encodeOptMessage_le _ rawVN 132 hvn 1#32 m.versionNegotiation
  have := encodeOptMessage_le _ rawChain 154 hch 2#32 m.chain
  cases m.inner with
  | none => simp only [optRaw_none, List.length_nil]; omega
  | some i =>
    cases i with | v1 v =>
      simp only [optRaw_some, rawPqInner, PqRatchetState.Inner.encode]
      have := encodeMessage_length_le V1State.encodeRaw 3#32 v
      have := v1State_encodeRaw_length_le v; omega

end CryptoVerification.SpqrV1.Top.StateSize.SymP3

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF

cref_open

open DY
open DY.Libsignal.PQXDH (HandshakeKeys aliceAgreement agree hkdfBlock1 createChain)
open DY.Libsignal.Refinement (ExternCryptoLawsHold sha256CompressFunction)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoGames CryptoGames.HMAC CryptoGames.HKDF
open CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi

@[expose] def aliceInitiatedStateV1 (ourIdentity theirIdentity : IdentityKey)
    (theirRatchetKey : PublicKey) (rk1 : RootKey) (ck0 : BitVec 256)
    (sendingKeyPair : CryptoGames.LibsignalSession.KeyPair) (ck1 : ChainKey)
    (pqBytes : List (BitVec 8)) : SessionState (List (BitVec 8)) :=
  { sessionVersion := 4#32, localIdentity := ourIdentity, remoteIdentity := some theirIdentity,
    rootKey := rk1, previousCounter := 0#32, senderChain := some ⟨sendingKeyPair, ck1⟩,
    receiverChains := [⟨theirRatchetKey, some ⟨ck0, 0#32⟩, []⟩],
    pendingPreKey := true, pqRatchetState := pqBytes }

@[expose] def aliceInitiatedSessionV1 (ourIdentity theirIdentity : IdentityKey)
    (theirRatchetKey baseKey : PublicKey) (rk1 : RootKey) (ck0 : BitVec 256)
    (sendingKeyPair : CryptoGames.LibsignalSession.KeyPair) (ck1 : ChainKey) (opkId? : Option (BitVec 32))
    (spkId kyberPreKeyId remoteRegId localRegId : BitVec 32)
    (kemCtSer pqBytes : List (BitVec 8)) : Session (List (BitVec 8)) :=
  { state := aliceInitiatedStateV1 ourIdentity theirIdentity theirRatchetKey rk1 ck0 sendingKeyPair ck1 pqBytes,
    pendingPreKey := some { preKeyId := opkId?, signedPreKeyId := spkId, baseKey := baseKey, timestamp := 0#64 },
    pendingKyberPreKey := some { preKeyId := kyberPreKeyId, ciphertext := kemCtSer },
    localRegistrationId := localRegId, remoteRegistrationId := remoteRegId, aliceBaseKey := baseKey.serialize }

abbrev hwLit (bs : HwBytes) : DY.Bytes := compHwLit bs

@[simp] theorem gamma_hwLit (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) (bs : HwBytes) :
    gamma i S g (hwLit bs) = bs := gamma_compHwLit i S g bs

@[expose] def aliceLitAgreement (r : ProtocolSetup) (bundle : HwBytes) (ds : List HwBytes) :
    DY.Bytes × HandshakeKeys :=
  aliceAgreement (hwLit (secretBytes r 0)) (hwLit (ds.getD 0 [])) (DY.DiffieHellman.dhPk (hwLit (secretBytes r 1)))
    (DY.DiffieHellman.dhPk (hwLit (secretBytes r 2))) (hwLit (r.opaqueBytes (setupPublic r 6)))
    (if bundle[4]? = some 1#8 then some (hwLit (slice bundle 10 32)) else none) (hwLit (entropyBytes ds))

abbrev createChainRootBytes (interpretation : ExternInterpretation) (rk theirPk ourSk : HwBytes) : HwBytes :=
  let F := sha256CompressFunction interpretation
  TR.hkdfBlock1Bytes F (ByteSpecs.hmacWith F rk (TR.dhAgreeBytes interpretation ourSk theirPk)) TR.whisperRatchetBytes

theorem gamma_createChain_fst (interpretation : ExternInterpretation) (hEq : ExternCryptoLawsHold interpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (rk theirPk ourSk : DY.Bytes) :
    gamma interpretation S g (createChain rk theirPk ourSk).1 = createChainRootBytes interpretation
        (gamma interpretation S g rk) (gamma interpretation S g theirPk) (gamma interpretation S g ourSk) := by
  change gamma interpretation S g (hkdfBlock1 (DY.Libsignal.PQXDH.hmac rk (agree theirPk ourSk))
    (DY.Libsignal.PQXDH.lit "WhisperRatchet")) = _
  rw [TR.gamma_hkdfBlock1, TR.gamma_hmac, TR.gamma_agree interpretation hEq, TR.gamma_whisperRatchet]; rfl

theorem gamma_pqxdh_createChain_snd (interpretation : ExternInterpretation)
    (hEq : ExternCryptoLawsHold interpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (rk theirPk ourSk : DY.Bytes) :
    gamma interpretation S g (createChain rk theirPk ourSk).2 = TR.createChainKeyBytes interpretation
        (gamma interpretation S g rk) (gamma interpretation S g theirPk) (gamma interpretation S g ourSk) :=
  TR.gamma_createChain_snd interpretation hEq S g rk theirPk ourSk

section RootCreateChainBridge

open CryptoVerification
open Proofs.libsignal.Hooks2 (cryptoOf' vec32_toList_of_length_32')

theorem clamp_clamp (bs : HwBytes) : clamp (clamp bs) = clamp bs :=
  DY.Libsignal.Composed.Refinement.clamp_clamp bs

private theorem extractLsb'_bytesToKey32_ph :
    ∀ (bs : List (BitVec 8)) (j : Nat) (hj : j < bs.length), j < 32 →
      (bytesToKey32 bs).extractLsb' (8 * j) 8 = bs[j]'hj
  | [], _, hj, _ => by simp at hj
  | b :: rest, 0, _, _ => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [bytesToKey32, List.foldr_cons, BitVec.getLsbD_extractLsb', Nat.mul_zero, Nat.zero_add,
      hi, decide_true, Bool.true_and, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft]
    have : i < 256 := by omega
    simp [hi, this]
  | b :: rest, j + 1, hj, h32 => by
    have hstep : ((bytesToKey32 rest <<< 8) ||| b.zeroExtend 256).extractLsb' (8 * (j + 1)) 8 =
        (bytesToKey32 rest).extractLsb' (8 * j) 8 := by
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.getLsbD_extractLsb', hi, decide_true, Bool.true_and, BitVec.getLsbD_or,
        BitVec.getLsbD_shiftLeft]
      have h1 : ¬ (8 * (j + 1) + i < 8) := by omega
      have h2 : 8 * (j + 1) + i < 256 := by omega
      have h3 : 8 * (j + 1) + i - 8 = 8 * j + i := by omega
      have hb : b.getLsbD (8 * (j + 1) + i) = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [h1, h2, h3, hb]
    exact hstep.trans (extractLsb'_bytesToKey32_ph rest j (by simpa using hj) (by omega))

private theorem keyToBytes32_eq_range (k : BitVec 256) :
    keyToBytes32 k = (List.range 32).map (fun j => k.extractLsb' (8 * j) 8) := rfl

private theorem keyToBytes32_bytesToKey32_ph (b : List (BitVec 8)) (hb : b.length = 32) :
    keyToBytes32 (bytesToKey32 b) = b := by
  rw [keyToBytes32_eq_range]
  refine List.ext_getElem (by simp [hb]) fun j _ h2 => ?_
  simpa using extractLsb'_bytesToKey32_ph b j h2 (by omega)

private theorem clampScalar_toList_eq_clamp_ph (v : List.Vector (BitVec 8) 32) :
    (Ratchet.clampScalar v).toList = clamp v.toList := by
  have hl : v.toList.length = 32 := v.2
  refine List.ext_getElem? fun i => ?_
  unfold Ratchet.clampScalar; rw [List.Vector.toList_set, List.Vector.toList_set]
  simp only [List.Vector.get, clamp, hl, ↓reduceIte, List.getElem?_set, List.getElem?_mapIdx]
  by_cases hi : i < 32
  · rw [List.getElem?_eq_getElem (by omega : i < v.toList.length)]
    by_cases h31 : 31 = i
    · subst h31; simp [clampByte, List.Vector.toList]
    · by_cases h0 : 0 = i
      · subst h0; simp [clampByte, List.Vector.toList]
      · simp [clampByte, h31, h0, Ne.symm h31, Ne.symm h0]
  · rw [List.getElem?_eq_none (by omega : v.toList.length ≤ i)]
    simp [show 31 ≠ i by omega, show 0 ≠ i by omega]

theorem rootCreateChain_eq_gamma_createChain_aliceLit (interpretation : ExternInterpretation)
    (hEq : ExternCryptoLawsHold interpretation) (r : ProtocolSetup) (bundle : HwBytes) (ds : List HwBytes)
    {E D : CryptoGames.CBC.AesKey → CryptoGames.CBC.Block → CryptoGames.CBC.Block}
    (rkBytes : HwBytes) (theirRatchetKey : PublicKey) (ephACoins : List.Vector (BitVec 8) 32)
    (rk1 : RootKey) (ck1 : ChainKey) (hrk : rkBytes = gamma interpretation (compSemOf interpretation r)
      { σ := fun _ _ => [], addr := fun _ => [] }
      (aliceLitAgreement r bundle ds).2.rk)
    (hrk_len : rkBytes.length = 32)
    (htheir : theirRatchetKey.bytes.toList = pubBytes interpretation (secretBytes r 2))
    (heph : (Ratchet.clampScalar ephACoins).toList = clamp (ds.getD 33 []))
    (hcc : rootCreateChain (cryptoOf' interpretation E D)
      (bytesToKey32 rkBytes) theirRatchetKey ⟨Ratchet.clampScalar ephACoins⟩ = .ok (rk1, ck1)) :
    let S := compSemOf interpretation r
    let g0 : Ghost := { σ := fun _ _ => [], addr := fun _ => [] }
    let agr0 := aliceLitAgreement r bundle ds
    let ccSym := createChain agr0.2.rk (DY.DiffieHellman.dhPk (hwLit (secretBytes r 2))) (hwLit (ds.getD 33 []))
    ck1.index = 0#32 ∧
    keyToBytes32 rk1 = gamma interpretation S g0 ccSym.1 ∧
    keyToBytes32 ck1.key = gamma interpretation S g0 ccSym.2 := by
  intro S g0 agr0 ccSym
  unfold rootCreateChain Ratchet.createChain at hcc; dsimp only at hcc; split_ifs at hcc
  rcases Prod.mk.inj (Except.ok.inj hcc) with ⟨rfl, rfl⟩
  let F := sha256CompressFunction interpretation
  let dhBytes := ((cryptoOf' interpretation E D).X
    (Ratchet.clampScalar (⟨Ratchet.clampScalar ephACoins⟩ : PrivateKey).bytes) theirRatchetKey.bytes).toList
  have hclamp_idem : Ratchet.clampScalar (Ratchet.clampScalar ephACoins) = Ratchet.clampScalar ephACoins :=
    Subtype.ext (by
      change (Ratchet.clampScalar (Ratchet.clampScalar ephACoins)).toList = (Ratchet.clampScalar ephACoins).toList
      rw [clampScalar_toList_eq_clamp_ph, clampScalar_toList_eq_clamp_ph, clamp_clamp])
  have hdh_eq : dhBytes = TR.dhAgreeBytes interpretation (ds.getD 33 [])
      (pubBytes interpretation (secretBytes r 2)) := by
    dsimp only [dhBytes, cryptoOf', TR.dhAgreeBytes]
    rw [vec32_toList_of_length_32' _ (hEq.x25519_agreement_length _ _), hclamp_idem, heph, htheir]
  have hprk_eq : hkdfExtract F (Ratchet.rootSalt (bytesToKey32 rkBytes)) dhBytes =
      ByteSpecs.hmacWith F rkBytes dhBytes := by
    change CryptoGames.HMAC.hmacWith F (keyToBytes32 (bytesToKey32 rkBytes)) dhBytes = _
    rw [keyToBytes32_bytesToKey32_ph rkBytes hrk_len]
  have hwr : Ratchet.whisperRatchetInfo = TR.whisperRatchetBytes := by
    unfold Ratchet.whisperRatchetInfo TR.whisperRatchetBytes
    rw [String.toUTF8_eq_toByteArray, ← String.ofList_toList (s := "WhisperRatchet"), String.toByteArray_ofList]; decide
  let prk := hkdfExtract F (Ratchet.rootSalt (bytesToKey32 rkBytes)) dhBytes
  let t1 := CryptoGames.HMAC.hmacWith F prk ([] ++ Ratchet.whisperRatchetInfo ++ [1#8])
  let t2 := CryptoGames.HMAC.hmacWith F prk (t1 ++ Ratchet.whisperRatchetInfo ++ [2#8])
  have ht1_len : t1.length = 32 := CryptoVerification.LibsignalSpqrV1.length_hmacWith F _ _
  have ht2_len : t2.length = 32 := CryptoVerification.LibsignalSpqrV1.length_hmacWith F _ _
  have h64 : hkdf F (Ratchet.rootSalt (bytesToKey32 rkBytes)) dhBytes Ratchet.whisperRatchetInfo 64 = t1 ++ t2 := by
    dsimp only [hkdf, hkdfExpand]
    rw [show (64 + 31) / 32 = 2 from rfl,
        show (hkdfBlocks F prk Ratchet.whisperRatchetInfo 2).flatten = t1 ++ t2 by simp [hkdfBlocks, prk, t1, t2, List.append_assoc],
        List.take_of_length_le (by simp [ht1_len, ht2_len])]
  refine ⟨rfl, ?_, ?_⟩
  · change keyToBytes32 (Ratchet.rootKdf F (bytesToKey32 rkBytes) dhBytes).1 = _
    dsimp only [Ratchet.rootKdf, ccSym]
    rw [h64, List.take_left' ht1_len, keyToBytes32_bytesToKey32_ph t1 ht1_len]
    dsimp only [t1, prk]
    rw [hprk_eq, hdh_eq, List.nil_append, hwr, gamma_createChain_fst interpretation hEq S g0,
        ← hrk, TR.gamma_dhPk, gamma_hwLit, gamma_hwLit]; rfl
  · change keyToBytes32 (Ratchet.rootKdf F (bytesToKey32 rkBytes) dhBytes).2 = _
    dsimp only [Ratchet.rootKdf, ccSym]
    rw [h64, List.drop_left' ht1_len, List.take_of_length_le (by omega), keyToBytes32_bytesToKey32_ph t2 ht2_len]
    dsimp only [t2, t1, prk]
    rw [hprk_eq, hdh_eq, List.nil_append, List.append_assoc, hwr, gamma_pqxdh_createChain_snd interpretation hEq S g0,
        ← hrk, TR.gamma_dhPk, gamma_hwLit, gamma_hwLit]; rfl

end RootCreateChainBridge

end Symbolic.Swarm.CREF

namespace CryptoVerification.SpqrV1.ProtoRepr
end CryptoVerification.SpqrV1.ProtoRepr
