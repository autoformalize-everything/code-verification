/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.UntrustedSpecs.Wire.ConsumeMessageKeyDefs
public import Symbolic.Proofs.Swarm.CREF.Cli.RecordBridge -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.DecCryptoAPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.PQGamma -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.SHARED.SpqrBytesDefs
import Batteries.Data.UInt
import LibsignalBinary.UntrustedSpecs.Wire.ConsumeMessageKey
import Symbolic.Proofs.Refinement.LemmasPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.DecCryptoBPure
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.SHARED.SpqrBytesOblig
import Symbolic.Proofs.Swarm.TRREF.GrowthOoo.State
import Symbolic.Proofs.Swarm.TRREF.SpqrSemOf

/-!
# Fresh Pre-Key Receive Decrypt Unpacking

Unpacks a successful `tryDecryptWithStateW` execution on a freshly initialized recipient session
(`st0.receiverChains = []`) into its DH-ratchet `rootCreateChain` step, `chainStepN` message key
derivation, SPQR V1 receive step, MAC verification, and AES-CBC decryption.
-/

public section

set_option autoImplicit false
cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.Cli.Slots

open CryptoGames.HKDF (Salt)
open CryptoVerification.LibsignalSpqrV1 (Authenticator Chain ChainPB ChainParamsPB
  DEFAULT_CHAIN_PARAMS Direction Epoch EpochSecret MAX_VARINT_BYTES_LEN Message MessageType MlKem
  MsgPreamble PolynomialDecoder PqRatchetState ProtoAuthenticator Recv SortedSetPt States V1State
  Version VersionNegotiationPB chainFrom chainStartInfo decodeState decodeVarintLoop decode_chunk
  decode_varint hkdfExtractBytes hkdfExtractBytes_of_salt hkdfToSliceUnchecked hkdfToVecUnchecked
  messageKeyToSalt? msgPreamble msg_preamble recvKeyToSalt? spqrHkdfWith spqrPolyApi stateVersion
  toSpqrModel toSpqrRecvModel)
open CryptoVerification.LibsignalSpqrV1.Proto (RECURSION_LIMIT WireType decodeTopLevelMessage
  encodeBytesField encodeBytesUncond encodeInt32Field encodeKey encodeMessage encodeOptMessage
  encodeUint64Field encodeVarint encodeVarintAux mergeFieldsLoop mergeMessage mergeOptMessage
  mergeTopLevelMessage)
open CryptoVerification.LibsignalSpqrV1.SpqrApiResult (ofError)
open CryptoVerification.SpqrV1.Prost.MessageMerge.SymP3
  (protoPrefixStep_chunked_noHeaderReceived_mergeField protoPrefixStep_pqRatchetState_mergeField
   protoPrefixStep_protoAuthenticator_mergeField protoPrefixStep_unchunked_noHeaderReceived_mergeField
   protoPrefixStep_v1State_mergeField)
open DY.Libsignal.Composed.Refinement (PreKeyFields OpaqueSymbolSemantics preKeySpqrIndex)
open DY.Libsignal.PQXDH.Refinement (spqrVarintAux)
open Symbolic.Swarm.SHARED.HookAuth (HmacFn hmacFnOf mlkemOf spqrAuthApiWithMac spqrDepsWithMac
  spqrV1RecvWithMac spqrV1WithMac)
open Symbolic.Swarm.SHARED.SpqrBytes (encodeBytesField_len_le encodeMessage_len_le
  protoAuthenticator_mergeFieldsLoop spqrChainKeyB spqrChainKeyOf spqrDirOfParams?
  spqrIdxOfBytes? spqrIdxOfBytes?_spqrLeBytes4 spqrInitB spqrLeBytes4)
open Symbolic.Swarm.TRREF.GrowthOoo (mergeFieldsLoop_encodeBytesField mergeFieldsLoop_encodeMessage
  mergeFieldsLoop_encodeOptMessage mergeFieldsLoop_encodeUint64Field mergeFieldsLoop_nil
  pqRatchetState_step_tag1)

cref_open
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoGames
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalTripleRatchet
open DY.Libsignal (HwBytes)
open DY.Libsignal.Refinement (sha256CompressFunction)
open Symbolic.Swarm.CREF

/-! ## Protobuf Length Bounds and Roundtrip for `spqrInitB` -/

@[expose] def b0HdrDecoderPb : PolynomialDecoder :=
  { ptsNeeded := 48#32, polys := 16#32, pts := List.replicate 16 [], isComplete := false }

@[expose] def b0VnPb (k : HwBytes) : VersionNegotiationPB :=
  { authKey := k, direction := Direction.b2a.toI32, minVersion := Version.v1.toI32,
    chainParams := some DEFAULT_CHAIN_PARAMS.intoPb }

@[expose] def b0V1StatePb (F : ShaCompress) (k : HwBytes) : V1State :=
  let a := (Authenticator.new F k 1#64).intoPb
  { innerState := some (.noHeaderReceived
      { uc := some { epoch := 1#64, auth := some a }, receivingHdr := some b0HdrDecoderPb }) }

private theorem unchunked_noHeader_mergeFieldsLoop (a : ProtoAuthenticator)
    (d : Nat) (hrk : a.rootKey.length < 2 ^ 64) (hmk : a.macKey.length < 2 ^ 64)
    (ha_len : (ProtoAuthenticator.encodeRaw a).length < 2 ^ 64) :
    let u : V1State.Unchunked.NoHeaderReceived := { epoch := 1#64, auth := some a }
    mergeFieldsLoop V1State.Unchunked.NoHeaderReceived.mergeField
      (V1State.Unchunked.NoHeaderReceived.encodeRaw u).length default
      (V1State.Unchunked.NoHeaderReceived.encodeRaw u) (d + 1) = .ok u := by
  intro u; unfold V1State.Unchunked.NoHeaderReceived.encodeRaw
  rw [← List.append_nil (encodeOptMessage ProtoAuthenticator.encodeRaw 2#32 u.auth),
    mergeFieldsLoop_encodeUint64Field protoPrefixStep_unchunked_noHeaderReceived_mergeField
      (fun m v => { m with epoch := v }) default 1#32 u.epoch _ (d + 1)
      (by decide) (by decide) (fun _ => rfl) (fun _ => rfl)]
  dsimp only [u]
  rw [mergeFieldsLoop_encodeOptMessage protoPrefixStep_unchunked_noHeaderReceived_mergeField
      ProtoAuthenticator.mergeField ProtoAuthenticator.encodeRaw
      (fun m => m.auth) (fun m v => { m with auth := v }) _ (some a) 2#32 [] d
      (by decide) (by decide) (fun _ hs => by cases hs; exact ha_len) (fun bs => by
        simp only [V1State.Unchunked.NoHeaderReceived.mergeField, mergeOptMessage]
        cases mergeMessage ProtoAuthenticator.mergeField .lengthDelimited
          ((default : V1State.Unchunked.NoHeaderReceived).auth.getD default) bs (d + 1) <;> rfl)]
  dsimp only
  rw [show ((default : V1State.Unchunked.NoHeaderReceived).auth.getD default) = default from rfl,
    protoAuthenticator_mergeFieldsLoop a d hrk hmk]
  dsimp only [Bind.bind, Except.bind]; rw [mergeFieldsLoop_nil]

private theorem chunked_noHeader_mergeFieldsLoop (a : ProtoAuthenticator) (d : Nat)
    (hrk : a.rootKey.length < 2 ^ 64) (hmk : a.macKey.length < 2 ^ 64)
    (ha_len : (ProtoAuthenticator.encodeRaw a).length < 2 ^ 64)
    (hu_len : (V1State.Unchunked.NoHeaderReceived.encodeRaw { epoch := 1#64, auth := some a }).length < 2 ^ 64) :
    let c : V1State.Chunked.NoHeaderReceived :=
      { uc := some { epoch := 1#64, auth := some a }, receivingHdr := some b0HdrDecoderPb }
    mergeFieldsLoop V1State.Chunked.NoHeaderReceived.mergeField
      (V1State.Chunked.NoHeaderReceived.encodeRaw c).length default
      (V1State.Chunked.NoHeaderReceived.encodeRaw c) (d + 2) = .ok c := by
  intro c; unfold V1State.Chunked.NoHeaderReceived.encodeRaw
  rw [← List.append_nil (encodeOptMessage PolynomialDecoder.encodeRaw 2#32 c.receivingHdr)]
  dsimp only [c]
  rw [mergeFieldsLoop_encodeOptMessage protoPrefixStep_chunked_noHeaderReceived_mergeField
      V1State.Unchunked.NoHeaderReceived.mergeField V1State.Unchunked.NoHeaderReceived.encodeRaw
      (fun m => m.uc) (fun m v => { m with uc := v })
      default (some { epoch := 1#64, auth := some a }) 1#32 _ (d + 1)
      (by decide) (by decide) (fun _ hs => by cases hs; exact hu_len) (fun bs => by
        simp only [V1State.Chunked.NoHeaderReceived.mergeField, mergeOptMessage]
        cases mergeMessage V1State.Unchunked.NoHeaderReceived.mergeField .lengthDelimited
          ((default : V1State.Chunked.NoHeaderReceived).uc.getD default) bs (d + 2) <;> rfl)]
  dsimp only
  rw [show ((default : V1State.Chunked.NoHeaderReceived).uc.getD default) = default from rfl,
    unchunked_noHeader_mergeFieldsLoop a d hrk hmk ha_len]
  dsimp only [Bind.bind, Except.bind]
  rw [mergeFieldsLoop_encodeOptMessage protoPrefixStep_chunked_noHeaderReceived_mergeField
      PolynomialDecoder.mergeField PolynomialDecoder.encodeRaw
      (fun m => m.receivingHdr) (fun m v => { m with receivingHdr := v })
      _ (some b0HdrDecoderPb) 2#32 [] (d + 1)
      (by decide) (by decide) (fun _ hs => by cases hs; decide) (fun bs => by
        simp only [V1State.Chunked.NoHeaderReceived.mergeField, mergeOptMessage]
        cases mergeMessage PolynomialDecoder.mergeField .lengthDelimited
          ((default : V1State.Chunked.NoHeaderReceived).receivingHdr.getD default) bs (d + 2) <;> rfl)]
  dsimp only
  rw [show ((default : V1State.Chunked.NoHeaderReceived).receivingHdr.getD default) = default from rfl,
    show mergeFieldsLoop PolynomialDecoder.mergeField (PolynomialDecoder.encodeRaw b0HdrDecoderPb).length
      default (PolynomialDecoder.encodeRaw b0HdrDecoderPb) (d + 1) = .ok b0HdrDecoderPb from rfl]
  dsimp only [Bind.bind, Except.bind]; rw [mergeFieldsLoop_nil]

private theorem v1State_noHeader_mergeFieldsLoop (a : ProtoAuthenticator) (d : Nat)
    (hrk : a.rootKey.length < 2 ^ 64) (hmk : a.macKey.length < 2 ^ 64)
    (ha_len : (ProtoAuthenticator.encodeRaw a).length < 2 ^ 64)
    (hu_len : (V1State.Unchunked.NoHeaderReceived.encodeRaw { epoch := 1#64, auth := some a }).length < 2 ^ 64)
    (hc_len : (V1State.Chunked.NoHeaderReceived.encodeRaw
      { uc := some { epoch := 1#64, auth := some a }, receivingHdr := some b0HdrDecoderPb }).length < 2 ^ 64) :
    let c : V1State.Chunked.NoHeaderReceived :=
      { uc := some { epoch := 1#64, auth := some a }, receivingHdr := some b0HdrDecoderPb }
    let v : V1State := { innerState := some (.noHeaderReceived c) }
    mergeFieldsLoop V1State.mergeField (V1State.encodeRaw v).length default
      (V1State.encodeRaw v) (d + 3) = .ok v := by
  intro c v; unfold V1State.encodeRaw; dsimp only [v, V1State.InnerState.encode]
  rw [← List.append_nil (encodeMessage V1State.Chunked.NoHeaderReceived.encodeRaw 6#32 c),
    show d + 3 = (d + 2) + 1 from rfl,
    mergeFieldsLoop_encodeMessage protoPrefixStep_v1State_mergeField
      V1State.Chunked.NoHeaderReceived.mergeField V1State.Chunked.NoHeaderReceived.encodeRaw
      (fun m x => { m with innerState := some (.noHeaderReceived x) }) default
      (match (default : V1State).innerState with | some (.noHeaderReceived v0) => v0 | _ => default)
      c 6#32 [] (d + 2) (by decide) (by decide) hc_len (fun bs => by
        dsimp only [V1State.mergeField, V1State.InnerState.merge]
        change (do
          let __x ← mergeMessage V1State.Chunked.NoHeaderReceived.mergeField .lengthDelimited
            (match (default : V1State).innerState with
             | some (.noHeaderReceived v0) => v0 | _ => default) bs (d + 2 + 1)
          Except.ok (some (V1State.InnerState.noHeaderReceived __x.1), __x.2)) >>=
          (fun __x => Except.ok (({ innerState := __x.1 } : V1State), __x.2)) = _
        cases mergeMessage V1State.Chunked.NoHeaderReceived.mergeField .lengthDelimited
          (match (default : V1State).innerState with
           | some (.noHeaderReceived v0) => v0 | _ => default) bs (d + 2 + 1) <;> rfl)]
  have hdef : (match (default : V1State).innerState with
      | some (.noHeaderReceived v0) => v0 | _ => default) =
      (default : V1State.Chunked.NoHeaderReceived) := rfl
  rw [hdef, chunked_noHeader_mergeFieldsLoop a d hrk hmk ha_len hu_len]
  dsimp only [Bind.bind, Except.bind]; rw [mergeFieldsLoop_nil]

theorem decodeState_spqrInitB_b2a_eq (F : ShaCompress) (K : MlKem) (mac : HmacFn)
    {k : HwBytes} (hk : k.length = 32) :
    decodeState (spqrDepsWithMac F K mac) (spqrInitB F K mac k [1#8]) =
    .ok { inner := some (b0V1StatePb F k), versionNegotiation := some (b0VnPb k), chain := none } := by
  set a := (Authenticator.new F k 1#64).intoPb
  set c : V1State.Chunked.NoHeaderReceived :=
    { uc := some { epoch := 1#64, auth := some a }, receivingHdr := some b0HdrDecoderPb }
  set v : V1State := { innerState := some (.noHeaderReceived c) }
  set m : PqRatchetState := { versionNegotiation := some (b0VnPb k), chain := none, inner := some (.v1 v) }
  rw [show spqrInitB F K mac k [1#8] = PqRatchetState.encodeRaw m from rfl]
  have hrk32 : a.rootKey.length ≤ 32 := List.length_take_le 32 _
  have hmk64 : a.macKey.length ≤ 64 := by
    dsimp only [a, Authenticator.intoPb, Authenticator.new, Authenticator.update,
      hkdfToSliceUnchecked, hkdfToVecUnchecked, CryptoGames.HKDF.hkdfExpand]
    rw [List.length_drop]; exact Nat.le_trans (Nat.sub_le _ _) (List.length_take_le 64 _)
  have ha_le : (ProtoAuthenticator.encodeRaw a).length ≤ 140 := by
    unfold ProtoAuthenticator.encodeRaw; rw [List.length_append]
    have := encodeBytesField_len_le 1#32 a.rootKey
    have := encodeBytesField_len_le 2#32 a.macKey; omega
  have hu_le : (V1State.Unchunked.NoHeaderReceived.encodeRaw { epoch := 1#64, auth := some a }).length ≤ 164 := by
    unfold V1State.Unchunked.NoHeaderReceived.encodeRaw encodeOptMessage; dsimp only; rw [List.length_append]
    have : (encodeUint64Field 1#32 1#64).length = 2 := rfl
    have := encodeMessage_len_le ProtoAuthenticator.encodeRaw 2#32 a; omega
  have hc_le : (V1State.Chunked.NoHeaderReceived.encodeRaw c).length ≤ 224 := by
    unfold V1State.Chunked.NoHeaderReceived.encodeRaw; dsimp only [c]; rw [List.length_append]
    have := encodeMessage_len_le V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32
      { epoch := 1#64, auth := some a }
    have : (encodeOptMessage PolynomialDecoder.encodeRaw 2#32 (some b0HdrDecoderPb)).length = 38 := rfl
    change (encodeMessage V1State.Unchunked.NoHeaderReceived.encodeRaw 1#32 _).length + _ ≤ _; omega
  have hv_le : (V1State.encodeRaw v).length ≤ 246 := by
    unfold V1State.encodeRaw; dsimp only [v, V1State.InnerState.encode]
    have := encodeMessage_len_le V1State.Chunked.NoHeaderReceived.encodeRaw 6#32 c; omega
  have hvn_le : (VersionNegotiationPB.encodeRaw (b0VnPb k)).length ≤ 84 := by
    unfold VersionNegotiationPB.encodeRaw b0VnPb; dsimp only; simp only [List.length_append]
    have := encodeBytesField_len_le 1#32 k
    have : (encodeInt32Field 2#32 Direction.b2a.toI32).length = 2 := rfl
    have : (encodeInt32Field 3#32 Version.v1.toI32).length = 2 := rfl
    have : (encodeOptMessage ChainParamsPB.encodeRaw 4#32 (some DEFAULT_CHAIN_PARAMS.intoPb)).length ≤ 12 := by
      decide
    omega
  have hm_enc : PqRatchetState.encodeRaw m =
      encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 (some (b0VnPb k)) ++
        encodeMessage V1State.encodeRaw 3#32 v := by
    unfold PqRatchetState.encodeRaw; dsimp only [m, PqRatchetState.Inner.encode]
    rw [show encodeOptMessage ChainPB.encodeRaw 2#32 none = [] from rfl, List.append_nil]
  have hm_le : (PqRatchetState.encodeRaw m).length ≤ 400 := by
    rw [hm_enc, List.length_append]
    have := encodeMessage_len_le VersionNegotiationPB.encodeRaw 1#32 (b0VnPb k)
    have := encodeMessage_len_le V1State.encodeRaw 3#32 v
    change (encodeMessage VersionNegotiationPB.encodeRaw 1#32 _).length + _ ≤ _; omega
  have hemp : (PqRatchetState.encodeRaw m).isEmpty = false := by
    unfold PqRatchetState.encodeRaw encodeOptMessage encodeMessage; rfl
  unfold decodeState; rw [hemp]
  dsimp only [Bool.false_eq_true, ↓reduceIte, spqrDepsWithMac,
    CryptoVerification.LibsignalSpqrV1.Proto.decodeState, PqRatchetState.decode,
    decodeTopLevelMessage, mergeTopLevelMessage]
  rw [show RECURSION_LIMIT = 99 + 1 from rfl, hm_enc,
    pqRatchetState_step_tag1 default (some (b0VnPb k)) (encodeMessage V1State.encodeRaw 3#32 v) 99 rfl
      (by rw [← hm_enc]; omega) (by decide),
    ← List.append_nil (encodeMessage V1State.encodeRaw 3#32 v),
    mergeFieldsLoop_encodeMessage protoPrefixStep_pqRatchetState_mergeField
      V1State.mergeField V1State.encodeRaw (fun st x => { st with inner := some (.v1 x) }) _
      (match ({ (default : PqRatchetState) with versionNegotiation := some (b0VnPb k) }).inner with
       | some (.v1 v0) => v0 | none => default) v 3#32 [] 99 (by decide) (by decide) (by omega)
      (fun bs => by
        dsimp only [PqRatchetState.mergeField, PqRatchetState.Inner.merge]
        change (do
          let __x ← mergeMessage V1State.mergeField .lengthDelimited
            (match ({ (default : PqRatchetState) with versionNegotiation := some (b0VnPb k) }).inner with
             | some (.v1 v0) => v0 | none => default) bs (99 + 1)
          Except.ok (some (PqRatchetState.Inner.v1 __x.1), __x.2)) >>=
          (fun __x => Except.ok ({ { (default : PqRatchetState) with
            versionNegotiation := some (b0VnPb k) } with inner := __x.1 }, __x.2)) = _
        cases mergeMessage V1State.mergeField .lengthDelimited
          (match ({ (default : PqRatchetState) with versionNegotiation := some (b0VnPb k) }).inner with
           | some (.v1 v0) => v0 | none => default) bs (99 + 1) <;> rfl)]
  have hdef : (match ({ (default : PqRatchetState) with versionNegotiation := some (b0VnPb k) }).inner with
      | some (.v1 v0) => v0 | none => default) = (default : V1State) := rfl
  rw [hdef, show (99 : Nat) = 96 + 3 from rfl,
    v1State_noHeader_mergeFieldsLoop a 96 (by omega) (by omega) (by omega)
      (by omega) (by dsimp only [c] at hc_le; omega)]
  dsimp only [Bind.bind, Except.bind]; rw [mergeFieldsLoop_nil]; rfl

/-! ## Initial Chain Key Extraction -/

private abbrev spqrIdxOfBytes?_spqrLeBytes4_eq := spqrIdxOfBytes?_spqrLeBytes4

private def b2aChain0 (F : ShaCompress) (k : HwBytes) : Chain :=
  let genr8r := spqrHkdfWith F (List.replicate 32 0#8) k chainStartInfo 96
  { dir := .b2a, currentEpoch := 0#64, sendEpoch := 0#64,
    links := [{ send := Chain.cedForDirection genr8r .b2a, recv := Chain.cedForDirection genr8r .a2b }],
    nextRoot := genr8r.take 32, params := DEFAULT_CHAIN_PARAMS.intoPb }

private theorem msgDeserialize_epoch_eq (F : ShaCompress) (K : MlKem) (mac : HmacFn)
    (ep : Epoch) (rem : HwBytes) (m : Message spqrPolyApi)
    (h : (spqrDepsWithMac F K mac).msgDeserialize ep rem = .ok m) :
    m.epoch = ep := by
  dsimp only [spqrDepsWithMac, Message.deserialize] at h
  rcases rem with _ | ⟨b0, rest⟩; · nomatch h
  dsimp only at h
  rcases htry : MessageType.tryFromU8 b0 with _ | msgType
  · rw [htry] at h; nomatch h
  rw [htry] at h; dsimp only at h
  cases msgType <;> dsimp only [Bind.bind, Except.bind] at h
  case cons.some.none | cons.some.ct1Ack => injection h with h; subst h; rfl
  all_goals
    rcases hd : decode_chunk spqrPolyApi rest with _ | _ <;> rw [hd] at h <;> dsimp only at h
    · nomatch h
    · injection h with h; subst h; rfl

private theorem statesRecv_noHeaderReceived_key (F : ShaCompress) (K : MlKem) (mac : HmacFn)
    (state : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived
      spqrPolyApi (spqrAuthApiWithMac F mac))
    (m : Message spqrPolyApi) (key : Option EpochSecret)
    (st1 : States spqrPolyApi (spqrAuthApiWithMac F mac))
    (h : (spqrDepsWithMac F K mac).statesRecv (.noHeaderReceived state) m = .ok (key, st1)) :
    m.epoch ≤ state.epoch ∧ key = none := by
  dsimp only [spqrDepsWithMac, States.recv] at h
  by_cases hgt : m.epoch > state.epoch; · simp [hgt] at h
  refine ⟨BitVec.not_lt.mp hgt, ?_⟩
  simp only [hgt, ↓reduceIte] at h
  by_cases hlt : m.epoch < state.epoch
  · simp only [hlt, ↓reduceIte, Except.ok.injEq, Prod.mk.injEq] at h; exact h.1.symm
  simp only [hlt, ↓reduceIte] at h
  cases hpay : m.payload <;> rw [hpay] at h <;> dsimp only [Bind.bind, Except.bind] at h
  case hdr chunk =>
    cases hchunk : state.recv_hdr_chunk m.epoch chunk <;> rw [hchunk] at h <;> dsimp only at h
    · rename_i se; cases se <;> nomatch h
    · rename_i res; cases res <;> dsimp only at h <;> (injection h with h; exact (Prod.mk.inj h).1.symm)
  all_goals injection h with h; exact (Prod.mk.inj h).1.symm

private theorem b2a_recv_ok_rawKey (F : ShaCompress) (K : MlKem) (mac : HmacFn)
    (pqr msg : HwBytes) (r : Recv) (pre : MsgPreamble) (hpqr_len : pqr.length = 32)
    (hpre : msgPreamble msg = .ok pre)
    (htop : CryptoVerification.LibsignalSpqrV1.recv (spqrDepsWithMac F K mac) (spqrHkdfWith F)
      (spqrInitB F K mac pqr [1#8]) msg = .ok r) :
    ∃ (c' : Chain) (rawKey : HwBytes),
      (b2aChain0 F pqr).recvKey (spqrHkdfWith F) 0#64 pre.index = .ok (c', rawKey) ∧
      (r.key = some rawKey ∨ (rawKey.isEmpty = true ∧ r.key = none)) := by
  unfold CryptoVerification.LibsignalSpqrV1.recv at htop
  rw [hpre, decodeState_spqrInitB_b2a_eq F K mac hpqr_len] at htop
  dsimp only [ofError, Bind.bind, Except.bind, stateVersion, Version.toU8] at htop
  simp only [show (b0VnPb pqr).minVersion.truncate 8 = 1#8 from rfl] at htop
  by_cases hlt : pre.version < 1#8; · simp [hlt] at htop
  simp only [hlt, ↓reduceIte] at htop
  rw [show (pre.version != 1#8 && !true) = false by simp, show (1#8 == 0#8) = false from rfl] at htop
  simp only [Bool.false_eq_true, ↓reduceIte] at htop
  have hcf : chainFrom (spqrHkdfWith F) none (some (b0VnPb pqr)) = .ok (b2aChain0 F pqr) := rfl
  by_cases hgt : pre.version > 1#8
  · simp only [hgt, ↓reduceIte, hcf] at htop
    rcases hrec : (b2aChain0 F pqr).recvKey (spqrHkdfWith F) 0#64 pre.index with ce | ⟨c1, rk⟩
    · rw [hrec] at htop; cases ce <;> nomatch htop
    · rw [hrec] at htop; injection htop with htop; subst htop; exact ⟨c1, rk, rfl, .inl rfl⟩
  · simp only [hgt, ↓reduceIte] at htop
    have heq : (pre.version == 1#8) = true :=
      beq_iff_eq.mpr (BitVec.le_antisymm (BitVec.not_lt.mp hgt) (BitVec.not_lt.mp hlt))
    rw [heq] at htop
    dsimp only [↓reduceIte, Pure.pure, Except.pure, Bind.bind, Except.bind] at htop
    rcases hdeser : (spqrDepsWithMac F K mac).msgDeserialize pre.epoch pre.remaining with _ | sckaMsg
    · rw [hdeser] at htop; nomatch htop
    rw [hdeser] at htop; dsimp only at htop
    let stInit : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived
        spqrPolyApi (spqrAuthApiWithMac F mac) :=
      { uc := { epoch := 1#64, auth := Authenticator.new F pqr 1#64 },
        receiving_hdr :=
          { ptsNeeded := 48,
            pts := List.replicate 16 (SortedSetPt.withCapacity 0),
            isComplete := false } }
    have hfrom : (spqrDepsWithMac F K mac).statesFromPb (b0V1StatePb F pqr) =
        .ok (.noHeaderReceived stInit) := rfl
    rw [hfrom] at htop; dsimp only at htop
    rcases hstRecv : (spqrDepsWithMac F K mac).statesRecv (.noHeaderReceived stInit) sckaMsg with
      _ | ⟨key, st1⟩
    · rw [hstRecv] at htop; nomatch htop
    rw [hstRecv] at htop; dsimp only at htop
    have hmsgEp := msgDeserialize_epoch_eq F K mac pre.epoch pre.remaining sckaMsg hdeser
    have ⟨hle1, hkeyNone⟩ := statesRecv_noHeaderReceived_key F K mac _ sckaMsg key st1 hstRecv
    subst hkeyNone
    by_cases hep0 : (pre.epoch == 0#64) = true; · simp [hep0] at htop
    simp only [hep0, Bool.false_eq_true, ↓reduceIte] at htop
    have hep1 : pre.epoch = 1#64 := by
      have hne0 : pre.epoch.toNat ≠ 0 := fun h => hep0 (beq_iff_eq.mpr (BitVec.eq_of_toNat_eq h))
      have hle : pre.epoch.toNat ≤ 1 := BitVec.le_def.mp (hmsgEp ▸ hle1)
      exact BitVec.eq_of_toNat_eq (by change pre.epoch.toNat = 1; omega)
    rw [hcf, hep1] at htop; dsimp only [ofError] at htop
    rw [show (1#64 - 1#64 : BitVec 64) = 0#64 from rfl] at htop
    rcases hrec : (b2aChain0 F pqr).recvKey (spqrHkdfWith F) 0#64 pre.index with ce | ⟨c2, mk⟩
    · rw [hrec] at htop; cases ce <;> nomatch htop
    · rw [hrec] at htop; injection htop with htop; subst htop
      by_cases hemp : mk.isEmpty = true
      · exact ⟨c2, mk, rfl, .inr ⟨hemp, by simp [hemp]⟩⟩
      · exact ⟨c2, mk, rfl, .inl (by simp [Bool.eq_false_iff.mpr hemp])⟩

/-! ## Preamble Index and Salt Equivalence -/

private theorem decodeVarintLoop_eq_spqrVarintAux : ∀ (bs : HwBytes) (i : Nat) (out : BitVec 64),
    decodeVarintLoop i out bs = spqrVarintAux i out bs
  | [], _, _ => rfl
  | b :: rest, i, out => by
    simp only [decodeVarintLoop, spqrVarintAux, MAX_VARINT_BYTES_LEN]; split
    · rfl
    · by_cases h10 : i + 1 = 10 <;> simp [h10, decodeVarintLoop_eq_spqrVarintAux rest]

private theorem spqrIdx_of_msgPreamble_ok (p : PreKeyFields) (pre : MsgPreamble)
    (hpre : msgPreamble p.inner.pqRatchet = .ok pre) :
    preKeySpqrIndex p = UInt32.ofNat pre.index.toNat := by
  unfold preKeySpqrIndex; revert hpre
  cases p.inner.pqRatchet with
  | nil =>
    intro hpre; simp [msgPreamble, msg_preamble, DY.Libsignal.PQXDH.Refinement.msgPreamble?] at hpre ⊢
    cases hpre; rfl
  | cons _ rest =>
    simp only [msgPreamble, msg_preamble, decode_varint, DY.Libsignal.PQXDH.Refinement.msgPreamble?,
      DY.Libsignal.PQXDH.Refinement.spqrDecodeVarint, decodeVarintLoop_eq_spqrVarintAux]
    rcases spqrVarintAux 0 0#64 rest with _ | ⟨ep, r1⟩; · intro h; cases h
    dsimp only [Bind.bind, Except.bind, pure, Except.pure]
    by_cases hEp : ep = 0#64
    · simp only [hEp, ↓reduceIte]; intro h; cases h
    simp only [hEp, ↓reduceIte]
    rcases spqrVarintAux 0 0#64 r1 with _ | ⟨idx64, _⟩; · intro h; cases h
    dsimp only [Bind.bind, Except.bind, pure, Except.pure]
    by_cases hIdx : idx64.toNat < 2 ^ 32 <;> simp only [hIdx, ↓reduceIte] <;>
      (intro h; cases h; try rfl)

private theorem spqrIdxBytes_ofNat_eq_spqrLeBytes4 (idx : BitVec 32) :
    TR.spqrIdxBytes (UInt32.ofNat idx.toNat) = spqrLeBytes4 idx := by
  have hsh : ∀ n, n < 4294967296 →
      (idx >>> BitVec.ofNat 32 n).setWidth 8 = BitVec.ofNat 8 (idx.toNat >>> n) := fun n hn =>
    BitVec.eq_of_toNat_eq (by simp [BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt hn])
  rw [show UInt32.ofNat idx.toNat = ⟨idx⟩ by ext; simp]
  change [idx.setWidth 8, (idx >>> 8#32).setWidth 8, (idx >>> 16#32).setWidth 8,
      (idx >>> 24#32).setWidth 8] =
    [idx.truncate 8, BitVec.ofNat 8 (idx.toNat >>> 8), BitVec.ofNat 8 (idx.toNat >>> 16),
      BitVec.ofNat 8 (idx.toNat >>> 24)]
  rw [hsh 8 (by decide), hsh 16 (by decide), hsh 24 (by decide)]

private theorem salt_bytes_eq_spqrKeyBytes {rKey : Option HwBytes} {rawKey : HwBytes}
    {saltVal : Salt} (hsalt : recvKeyToSalt? rKey = some saltVal)
    (hkey_cases : rKey = some rawKey ∨ (rawKey.isEmpty = true ∧ rKey = none)) :
    (saltVal.map List.Vector.toList).getD (List.replicate 32 0) = spqrKeyBytes rawKey := by
  rcases hkey_cases with rfl | ⟨hemp, rfl⟩
  · unfold recvKeyToSalt? at hsalt; split at hsalt
    · rename_i h; injection h with h; subst h; injection hsalt with hsalt; subst hsalt; rfl
    · dsimp only [messageKeyToSalt?] at hsalt; split at hsalt
      · rename_i hl; injection hsalt with hsalt; subst hsalt
        exact (Symbolic.Swarm.TRREF.SpqrSemOf.spqrKeyBytes_of_length_32 hl).symm
      · nomatch hsalt
  · unfold recvKeyToSalt? at hsalt; injection hsalt with hsalt; subst hsalt
    rw [List.isEmpty_iff.mp hemp]; rfl

theorem spqr_hkdfExtract_eq_hmacWith_spqrSaltBytes_sem (interpretation : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (hS_ck : S.chainKey = spqrChainKeyOf interpretation)
    (p : PreKeyFields) (pqr newPqrState : HwBytes) (pqrKey : Salt) (seed : HwBytes)
    (hpqr_len : pqr.length = 32)
    (hspqr : (spqrV1WithMac (sha256CompressFunction interpretation) (mlkemOf interpretation)
      (hmacFnOf interpretation)).recv
      (spqrInitB (sha256CompressFunction interpretation) (mlkemOf interpretation)
        (hmacFnOf interpretation) pqr [1#8]) p.inner.pqRatchet = .ok (newPqrState, pqrKey)) :
    CryptoGames.HKDF.hkdfExtract (sha256CompressFunction interpretation) pqrKey seed =
      CryptoGames.HMAC.hmacWith (sha256CompressFunction interpretation)
        (TR.spqrSaltBytes S pqr (preKeySpqrIndex p)) seed := by
  set F := sha256CompressFunction interpretation
  set K := mlkemOf interpretation; set mac := hmacFnOf interpretation
  unfold spqrV1WithMac toSpqrModel at hspqr; dsimp only at hspqr
  rcases htop : CryptoVerification.LibsignalSpqrV1.recv (spqrDepsWithMac F K mac) (spqrHkdfWith F)
      (spqrInitB F K mac pqr [1#8]) p.inner.pqRatchet with e | r
  · rw [htop] at hspqr; cases e <;> nomatch hspqr
  rw [htop] at hspqr; dsimp only at hspqr
  rcases hsalt : recvKeyToSalt? r.key with _ | saltVal; · rw [hsalt] at hspqr; nomatch hspqr
  rw [hsalt] at hspqr; injection hspqr with hpair
  have := (Prod.mk.inj hpair).2; subst this
  rcases hpre : msgPreamble p.inner.pqRatchet with _ | pre
  · unfold CryptoVerification.LibsignalSpqrV1.recv at htop
    simp [hpre, ofError, Bind.bind, Except.bind] at htop
  obtain ⟨_, rawKey, hrec, hkey_cases⟩ :=
    b2a_recv_ok_rawKey F K mac pqr p.inner.pqRatchet r pre hpqr_len hpre htop
  have hck_eq : spqrChainKeyB F pqr [0#8] (spqrLeBytes4 pre.index) = rawKey := by
    unfold spqrChainKeyB
    rw [show spqrDirOfParams? [0#8] = some .a2b from rfl, spqrIdxOfBytes?_spqrLeBytes4_eq]
    exact show (match (b2aChain0 F pqr).recvKey (spqrHkdfWith F) 0#64 pre.index with
      | .ok (_, key) => key | .error _ => []) = rawKey by rw [hrec]
  have hs_eq : TR.spqrSaltBytes S pqr (preKeySpqrIndex p) = spqrKeyBytes rawKey := by
    rw [spqrIdx_of_msgPreamble_ok p pre hpre]; unfold TR.spqrSaltBytes
    by_cases hidx0 : UInt32.ofNat pre.index.toNat = 0
    · simp only [hidx0, ↓reduceIte]
      have hpre0 : pre.index = 0#32 := by simpa using congrArg UInt32.toBitVec hidx0
      rw [hpre0, show spqrChainKeyB F pqr [0#8] (spqrLeBytes4 0#32) = [] from rfl] at hck_eq
      subst hck_eq; rfl
    · simp only [hidx0, ↓reduceIte, hS_ck, spqrChainKeyOf, spqrIdxBytes_ofNat_eq_spqrLeBytes4]
      exact congrArg spqrKeyBytes hck_eq
  rw [hs_eq, ← hkdfExtractBytes_of_salt]; unfold hkdfExtractBytes
  rw [salt_bytes_eq_spqrKeyBytes hsalt hkey_cases]

/-! ## Empty-Key Salt Lift -/

theorem spqrV1WithMacEmptyAsNone_recv_of_spqrV1WithMac_recv_ok
    {F : ShaCompress} {K : MlKem} {mac : HmacFn}
    {S' : CryptoGames.LibsignalSession.Spqr HwBytes HwBytes}
    {s m st' : HwBytes} {salt : Salt} (h : (spqrV1WithMac F K mac).recv s m = .ok (st', salt))
    (hrecv : S'.recv = (fun s m =>
      match (spqrV1RecvWithMac F K mac).recv s m with
      | .ok (st', key?) =>
        .ok (st', match key? with
                  | some k => if hk : k.length = 32 then some ⟨k, hk⟩ else none
                  | none => none)
      | .error b => .error b) := by rfl) :
    S'.recv s m = .ok (st', salt) := by
  unfold spqrV1WithMac toSpqrModel at h; rw [hrecv]
  unfold spqrV1RecvWithMac toSpqrRecvModel; dsimp only at h ⊢
  rcases htop : CryptoVerification.LibsignalSpqrV1.recv (spqrDepsWithMac F K mac) (spqrHkdfWith F)
      s m with e | r
  · rw [htop] at h; cases e <;> nomatch h
  rw [htop] at h; dsimp only at h ⊢
  rcases hsalt : recvKeyToSalt? r.key with _ | saltVal; · rw [hsalt] at h; nomatch h
  rw [hsalt] at h; injection h with hpair
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
  refine congrArg (fun x => Except.ok (r.state, x)) ?_
  rcases hkey : r.key with _ | (_ | ⟨b, bs⟩)
  · rw [hkey] at hsalt; simp [recvKeyToSalt?, messageKeyToSalt?] at hsalt; simp [← hsalt]
  · rw [hkey] at hsalt; simp [recvKeyToSalt?] at hsalt; simp [← hsalt]
  · rw [hkey] at hsalt; unfold recvKeyToSalt? at hsalt
    simp only [show (some (b :: bs) = (some ([] : HwBytes))) = False by simp, ↓reduceIte,
      messageKeyToSalt?] at hsalt
    by_cases hlen : (b :: bs).length = 32
    · simp only [hlen, ↓reduceDIte, Option.some.injEq] at hsalt ⊢; exact hsalt
    · simp only [hlen, ↓reduceDIte] at hsalt; nomatch hsalt

end Symbolic.Swarm.CREF.Cli.Slots

namespace Symbolic.Swarm.CREF.Cli.Slots

open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification CryptoVerification.LibsignalTripleRatchet
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Refinement (sha256CompressFunction aesCbcDecryptSymbol)
open DY.Libsignal.Composed.Refinement DY.Libsignal.Composed.Refinement.Cli
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.Cli
open CryptoGames.CBC (blockToBytesLE)
open CryptoGames.HKDF (Salt bytesToKey32 deriveMessageKeys hkdf hkdfExtract whisperMessageKeys)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.Ratchet (chainHmac)
open CryptoVerification.SessionModel (chainStepN)
open CryptoVerification.SessionModel.AdvanceAndFrame (step1)
open DY.Libsignal.TripleRatchet.Refinement (clamp)
open Proofs.libsignal.RngG.CliPure.DecCrypto

private theorem ofFn_getD_toList_32 {l : HwBytes} (hl : l.length = 32) :
    (List.Vector.ofFn (n := 32) (fun i => l.getD i.val 0#8)).toList = l := by
  rw [List.Vector.toList_ofFn]
  apply List.ext_getElem (by rw [List.length_ofFn, hl])
  intro j _ hj2
  rw [List.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj2, Option.getD_some]

theorem vector32_eq_ofFn_getD {v : List.Vector (BitVec 8) 32} {l : HwBytes} (h : v.toList = l) :
    v = List.Vector.ofFn (fun i => l.getD i.val 0#8) :=
  List.Vector.eq _ _ (by rw [h, ofFn_getD_toList_32 (h ▸ v.2)])

theorem clampScalar_idem (v : List.Vector (BitVec 8) 32) :
    Ratchet.clampScalar (Ratchet.clampScalar v) = Ratchet.clampScalar v :=
  List.Vector.eq _ _ (by
    rw [clampScalar_toList_eq_clamp_toList, clampScalar_toList_eq_clamp_toList,
      DY.Libsignal.TripleRatchet.Refinement.clamp_clamp])

theorem clampScalar_ofFn_clamp_toList {b : HwBytes} (hb : b.length = 32) :
    (Ratchet.clampScalar (List.Vector.ofFn (n := 32) (fun i => (clamp b).getD i.val 0#8))).toList =
      clamp b := by
  rw [clampScalar_toList_eq_clamp_toList, ofFn_getD_toList_32 (by simp [clamp, hb]),
    DY.Libsignal.TripleRatchet.Refinement.clamp_clamp]

private theorem updateReceiverChain_senderChain {their : PublicKey}
    {f : ReceiverChain → ReceiverChain} {e₁ e₂ : SignalProtocolError} {r_in r_out : RatchetState}
    (h : Mut.exec (do
        let st ← get
        let some idx := st.findReceiverChainIndex their | throw e₁
        let some c := st.receiverChains[idx]? | throw e₂
        set { st with receiverChains := st.receiverChains.set idx (f c) }) r_in = (.ok (), r_out)) :
    r_out.senderChain = r_in.senderChain := by
  rw [mut_exec_bind, mut_exec_get] at h; dsimp only at h
  rcases hidx : r_in.findReceiverChainIndex their with _ | ci
  · rw [hidx, mut_exec_throw] at h; cases h
  rw [hidx] at h; dsimp only at h
  rcases hrc : r_in.receiverChains[ci]? with _ | c
  · rw [hrc, mut_exec_throw] at h; cases h
  rw [hrc, mut_exec_set] at h; injection h with _ hr; rw [← hr]

private theorem advanceChain_ok_inv (F : ShaCompress) (their : PublicKey) (target : BitVec 32) :
    ∀ (steps : Nat) (ck ck_out : ChainKey) (r_in r_out : RatchetState),
      ck.index.toNat + steps = target.toNat →
      Mut.exec (RatchetState.advanceChain F their target steps ck) r_in = (.ok ck_out, r_out) →
      ck_out = chainStepN F steps ck ∧ r_out.senderChain = r_in.senderChain
  | 0, _, _, _, _, _, h => by
    unfold RatchetState.advanceChain at h; rw [mut_exec_pure] at h
    injection h with h1 h2; injection h1 with hck; subst hck h2; exact ⟨rfl, rfl⟩
  | n + 1, ck, ck_out, r_in, r_out, htgt, h => by
    have hlt : ck.index < target := by simp [BitVec.lt_def]; omega
    unfold RatchetState.advanceChain at h; simp only [hlt, ↓reduceIte, mut_exec_bind] at h
    rcases hs1 : Mut.exec (RatchetState.storeSkippedKey their (ck.messageKeys F)) r_in with ⟨_ | _, r1⟩
    · rw [hs1] at h; cases h
    rw [hs1] at h; dsimp only at h; rw [mut_exec_liftE] at h
    have hr1_sc : r1.senderChain = r_in.senderChain :=
      updateReceiverChain_senderChain (by unfold RatchetState.storeSkippedKey at hs1; exact hs1)
    rcases hn1 : ck.nextChainKey F with _ | ck1
    · rw [hn1] at h; cases h
    rw [hn1] at h; dsimp only at h; unfold ChainKey.nextChainKey at hn1
    split at hn1; · cases hn1
    injection hn1 with heq; rw [← heq] at h
    have hidx1 : (step1 F ck).index.toNat = ck.index.toNat + 1 := by
      have := target.isLt; change (ck.index + 1).toNat = _
      rw [BitVec.toNat_add]; change (ck.index.toNat + 1) % 2 ^ 32 = _; omega
    obtain ⟨hck_rec, hsc_rec⟩ :=
      advanceChain_ok_inv F their target n (step1 F ck) ck_out r1 r_out (by omega) h
    exact ⟨hck_rec, hsc_rec.trans hr1_sc⟩

/-- Any `.ok` SPQR V1 receive step on Bob's initial `spqrInitB` state requires a non-empty
`pqRatchet` payload (`[]` decodes as version `0 < 1`, failing `minimumVersion`). -/
theorem spqrV1WithMac_recv_spqrInitB_ok_pqRatchet_ne_nil
    {F : ShaCompress} {K : CryptoVerification.LibsignalSpqrV1.MlKem}
    {mac : Symbolic.Swarm.SHARED.HookAuth.HmacFn}
    {pqr pqRatchet st' : HwBytes} {salt : Salt} (hpqr : pqr.length = 32)
    (hok : (Symbolic.Swarm.SHARED.HookAuth.spqrV1WithMac F K mac).recv
      (Symbolic.Swarm.SHARED.SpqrBytes.spqrInitB F K mac pqr [1#8]) pqRatchet =
      .ok (st', salt)) :
    pqRatchet ≠ [] := by
  rintro rfl
  unfold Symbolic.Swarm.SHARED.HookAuth.spqrV1WithMac CryptoVerification.LibsignalSpqrV1.toSpqrModel
    CryptoVerification.LibsignalSpqrV1.recv at hok
  dsimp only at hok
  rw [show CryptoVerification.LibsignalSpqrV1.msgPreamble [] =
      .ok { version := 0#8, epoch := 0#64, index := 0#32, remaining := [] } from rfl,
    decodeState_spqrInitB_b2a_eq F K mac hpqr] at hok
  dsimp only [CryptoVerification.LibsignalSpqrV1.SpqrApiResult.ofError, Bind.bind, Except.bind] at hok
  simp [show (b0VnPb pqr).minVersion.truncate 8 = 1#8 from rfl] at hok

theorem generateKeys_eq_trMsgKeys_of_prk (F : ShaCompress) (mkg : MessageKeyGenerator)
    (pqrKey : Salt) (salt seed : HwBytes)
    (hprk : hkdfExtract F pqrKey mkg.seed = CryptoGames.HMAC.hmacWith F salt seed) :
    let mk := mkg.generateKeys F pqrKey
    keyToBytes32 mk.cipherKey = TR.trCipherKeyBytes F salt seed ∧
    keyToBytes32 mk.macKey = TR.trMacKeyBytes F salt seed ∧
    blockToBytesLE mk.iv = (TR.trIvBytes F salt seed).take 16 ∧
    mk.macKey = bytesToKey32 (TR.trMacKeyBytes F salt seed) := by
  set prk := hkdfExtract F pqrKey mkg.seed
  set t1 := CryptoGames.HMAC.hmacWith F prk ([] ++ whisperMessageKeys ++ [1#8])
  set t2 := CryptoGames.HMAC.hmacWith F prk (t1 ++ whisperMessageKeys ++ [2#8])
  set t3 := CryptoGames.HMAC.hmacWith F prk (t2 ++ whisperMessageKeys ++ [3#8])
  have ht1 : t1.length = 32 := TR.length_hmacWith F _ _
  have ht2 : t2.length = 32 := TR.length_hmacWith F _ _
  have ht3 : t3.length = 32 := TR.length_hmacWith F _ _
  have hokm : hkdf F pqrKey mkg.seed whisperMessageKeys 80 = t1 ++ t2 ++ t3.take 16 := by
    dsimp only [hkdf, CryptoGames.HKDF.hkdfExpand]
    have hblocks : (CryptoGames.HKDF.hkdfBlocks F prk whisperMessageKeys 3).flatten =
        (t1 ++ t2) ++ t3 := by simp [CryptoGames.HKDF.hkdfBlocks, t1, t2, t3, List.append_assoc]
    rw [show (80 + 31) / 32 = 3 from rfl, hblocks, List.take_append,
      List.take_of_length_le (by simp [ht1, ht2]), show (t1 ++ t2).length = 64 by simp [ht1, ht2]]
  have hinfo : whisperMessageKeys = TR.whisperMessageKeysBytes := by
    unfold whisperMessageKeys TR.whisperMessageKeysBytes
    rw [String.toUTF8_eq_toByteArray, ← String.ofList_toList (s := "WhisperMessageKeys"),
      String.toByteArray_ofList]; decide
  have ht1_eq : t1 = TR.trCipherKeyBytes F salt seed := by
    dsimp only [t1, TR.trCipherKeyBytes, TR.hkdfBlock1Bytes]; rw [hprk, hinfo]; simp
  have ht2_eq : t2 = TR.trMacKeyBytes F salt seed := by
    dsimp only [t2, TR.trMacKeyBytes, TR.hkdfBlock2Bytes]
    rw [ht1_eq, hprk, hinfo]; simp [TR.trCipherKeyBytes, TR.hkdfBlock1Bytes, List.append_assoc]
  have ht3_eq : t3 = TR.trIvBytes F salt seed := by
    dsimp only [t3, TR.trIvBytes, TR.hkdfBlock3Bytes]
    rw [ht2_eq, hprk, hinfo]; simp [TR.trMacKeyBytes, TR.hkdfBlock2Bytes, TR.hkdfBlock1Bytes]
  have hm_key : (mkg.generateKeys F pqrKey).macKey = bytesToKey32 t2 := by
    dsimp only [MessageKeyGenerator.generateKeys, deriveMessageKeys]
    rw [hokm, List.append_assoc, List.drop_left' ht1, List.take_left' ht2]
  refine ⟨?_, ?_, ?_, hm_key.trans (congrArg bytesToKey32 ht2_eq)⟩
  · dsimp only [MessageKeyGenerator.generateKeys, deriveMessageKeys]
    rw [hokm, List.append_assoc, List.take_left' ht1,
      keyToBytes32_bytesToKey32_of_length_eq_32 t1 ht1, ht1_eq]
  · rw [hm_key, keyToBytes32_bytesToKey32_of_length_eq_32 t2 ht2, ht2_eq]
  · dsimp only [MessageKeyGenerator.generateKeys, deriveMessageKeys]
    rw [hokm, show (64 : Nat) = (t1 ++ t2).length by simp [ht1, ht2], List.drop_left,
      List.take_take, Nat.min_self,
      blockToBytesLE_bytesToBlock_of_length_eq_16 _ (by simp [ht3]), ht3_eq]

private theorem chainStepN_key_eq (F : ShaCompress) : ∀ (n : Nat) (ck0 : HwBytes) (idx : BitVec 32),
    ck0.length = 32 →
    (chainStepN F n ⟨bytesToKey32 ck0, idx⟩).key = bytesToKey32 (TR.chainKeyAtBytes F ck0 n) ∧
    (TR.chainKeyAtBytes F ck0 n).length = 32
  | 0, _, _, hlen => ⟨rfl, hlen⟩
  | n + 1, ck0, idx, hlen => by
    have hstep : chainHmac F (bytesToKey32 ck0) CryptoGames.Ratchet.chainKeySeed =
        ByteSpecs.hmacWith F ck0 [0x02#8] := by
      unfold chainHmac CryptoGames.Ratchet.chainKeySeed
      rw [keyToBytes32_bytesToKey32_of_length_eq_32 ck0 hlen]; rfl
    simp only [chainStepN, TR.chainKeyAtBytes]
    change (chainStepN F n (step1 F ⟨bytesToKey32 ck0, idx⟩)).key = _ ∧ _
    unfold step1; rw [hstep]
    exact chainStepN_key_eq F n _ (idx + 1) (TR.length_hmacWith F _ _)

theorem chainStepN_messageKeys_seed_eq_recvSeedBytes
    (F : ShaCompress) (n : Nat) (ck0 : HwBytes) (idx : BitVec 32) (hlen : ck0.length = 32) :
    ((chainStepN F n ⟨bytesToKey32 ck0, idx⟩).messageKeys F).seed = TR.recvSeedBytes F ck0 n := by
  obtain ⟨hkey, hlen_n⟩ := chainStepN_key_eq F n ck0 idx hlen
  unfold ChainKey.messageKeys chainHmac CryptoGames.Ratchet.messageKeySeed TR.recvSeedBytes
  dsimp only; rw [hkey, keyToBytes32_bytesToKey32_of_length_eq_32 _ hlen_n]; rfl

/-- Inverts `rootCreateChain` on 32-byte keys, proving `their.bytes` is not low-order and
`ck` equals `(bytesToKey32 (TR.createChainKeyBytes interp rk their.bytes.toList ourSk), 0)`. -/
theorem rootCreateChain_ok_bytes_and_not_lowOrder
    {interp : ExternInterpretation} (hExt : ExternContractsHoldCli interp)
    {rk ourSk : HwBytes} {newRk : BitVec 256}
    {their : PublicKey} {our : PrivateKey} {ck : ChainKey}
    (hrk : rk.length = 32) (hourSk : ourSk.length = 32)
    (hcl : (Ratchet.clampScalar our.bytes).toList = clamp ourSk)
    (hok : rootCreateChain (Proofs.libsignal.Hooks2.cryptoOf' interp) (bytesToKey32 rk) their our =
      .ok (newRk, ck)) :
    DY.X25519.isLowOrderKey (their.bytes.toList.map BitVec.toNat) = false ∧
    ck = ⟨bytesToKey32 (TR.createChainKeyBytes interp rk their.bytes.toList ourSk), 0⟩ ∧
    (TR.createChainKeyBytes interp rk their.bytes.toList ourSk).length = 32 := by
  have hX_toList : ((Proofs.libsignal.Hooks2.cryptoOf' interp).X (Ratchet.clampScalar our.bytes)
      their.bytes).toList = TR.dhAgreeBytes interp ourSk their.bytes.toList := by
    unfold Proofs.libsignal.Hooks2.cryptoOf' TR.dhAgreeBytes; dsimp only; rw [hcl]
    exact vec32_toList_of_length_eq_32 _ (hExt.1.x25519_agreement_length _ _)
  have hlow : DY.X25519.isLowOrderKey (their.bytes.toList.map BitVec.toNat) = false := by
    cases hl : DY.X25519.isLowOrderKey (their.bytes.toList.map BitVec.toNat); · rfl
    have hz := (hExt.1.x25519_agreement_zero_iff_low_order (clamp ourSk) their.bytes.toList
      (by simp [clamp, hourSk]) their.bytes.2).mpr hl
    rw [rootCreateChain_of_rel_lowOrder interp _ _ _ _ _ (hX_toList.trans hz)] at hok; cases hok
  unfold rootCreateChain Ratchet.createChain Ratchet.rootKdf at hok; dsimp only at hok
  by_cases hzero : ((Proofs.libsignal.Hooks2.cryptoOf' interp).X (Ratchet.clampScalar our.bytes)
      their.bytes).toList = List.replicate 32 0#8
  · simp [hzero] at hok
  simp only [hzero, ↓reduceIte] at hok
  injection hok with hpair; obtain ⟨_, hck⟩ := Prod.mk.inj hpair; rw [← hck]
  let F := sha256CompressFunction interp
  have hsalt : hkdfExtract F (Ratchet.rootSalt (bytesToKey32 rk))
      ((Proofs.libsignal.Hooks2.cryptoOf' interp).X (Ratchet.clampScalar our.bytes)
        their.bytes).toList =
      CryptoGames.HMAC.hmacWith F rk (TR.dhAgreeBytes interp ourSk their.bytes.toList) := by
    unfold hkdfExtract
    rw [show (Ratchet.rootSalt (bytesToKey32 rk)).map List.Vector.toList =
          some (keyToBytes32 (bytesToKey32 rk)) from rfl, Option.getD_some,
      keyToBytes32_bytesToKey32_of_length_eq_32 rk hrk, hX_toList]
  have hwr : Ratchet.whisperRatchetInfo = TR.whisperRatchetBytes := by
    unfold Ratchet.whisperRatchetInfo TR.whisperRatchetBytes
    rw [String.toUTF8_eq_toByteArray, ← String.ofList_toList (s := "WhisperRatchet"),
      String.toByteArray_ofList]; decide
  have hck_bytes : ((hkdf F (Ratchet.rootSalt (bytesToKey32 rk))
        ((Proofs.libsignal.Hooks2.cryptoOf' interp).X (Ratchet.clampScalar our.bytes)
          their.bytes).toList Ratchet.whisperRatchetInfo 64).drop 32).take 32 =
      TR.createChainKeyBytes interp rk their.bytes.toList ourSk := by
    rw [(hkdf_64_whisperRatchet F _ _).2.2]
    unfold TR.createChainKeyBytes TR.hkdfBlock2Bytes TR.hkdfBlock1Bytes
    rw [hsalt, hwr]; simp [List.append_assoc, F]
  exact ⟨hlow, by
    change ChainKey.mk (bytesToKey32 (((hkdf F _ _ _ 64).drop 32).take 32)) 0 = _
    rw [hck_bytes], TR.length_hmacWith _ _ _⟩

/-- Unpack an `.ok` execution of `tryDecryptWithStateW` on a fresh session (`st0.receiverChains = []`)
into its DH-ratchet `rootCreateChain`, `chainStepN` message key generator, SPQR V1 `.recv`,
`verifyMac`, AES-CBC decryption, `pendingPreKey = false`, and clamped `st'.senderChain`. -/
theorem tryDecryptWithStateW_nil_unpack
    {interp : ExternInterpretation}
    {expected : Option HwBytes} {msg : SignalMessage} {msgType : MessageType}
    {coins : BitVec 256} {st0 st' : SessionState HwBytes} {pt : HwBytes}
    (hr0 : st0.receiverChains = [])
    (hok : Mut.exec (Proofs.libsignal.SR.SessionState.tryDecryptWithStateW
      (Proofs.libsignal.Hooks2.cryptoOf' interp) (Proofs.libsignal.SR.interpW interp)
      (Symbolic.Swarm.CREF.Cli.pureSpqrOf interp) expected msg msgType coins) st0 =
      (.ok pt, st')) :
    st'.pendingPreKey = false ∧
    (∀ sc1, st'.senderChain = some sc1 →
      Ratchet.clampScalar sc1.ratchetKey.privateKey.bytes = sc1.ratchetKey.privateKey.bytes) ∧
    msg.counter.toNat ≤ DY.Libsignal.TripleRatchet.maxForwardJumps ∧
    ∃ (remIk : IdentityKey) (sc0 : SenderChain) (newRk : BitVec 256) (ck : ChainKey)
      (newPqrState : HwBytes) (pqrKey : Salt),
      st0.remoteIdentity = some remIk ∧
      st0.senderChain = some sc0 ∧
      rootCreateChain (Proofs.libsignal.Hooks2.cryptoOf' interp) st0.rootKey
        msg.senderRatchetKey sc0.ratchetKey.privateKey = .ok (newRk, ck) ∧
      (Symbolic.Swarm.TRREF.SpqrSemOf.spqrModelOf interp).recv st0.pqRatchetState msg.pqRatchet =
        .ok (newPqrState, pqrKey) ∧
      let F := sha256CompressFunction interp
      let mkGen := (chainStepN F msg.counter.toNat ck).messageKeys F
      let mks := mkGen.generateKeys F pqrKey
      msg.verifyMac F remIk st0.localIdentity mks.macKey = true ∧
      interp aesCbcDecryptSymbol
        [msg.ciphertext, keyToBytes32 mks.cipherKey, blockToBytesLE mks.iv] = some pt := by
  obtain ⟨remIk, tr_out, hrem, htr, hst'⟩ := tryDecryptWithStateW_interpW_ok_inv hok
  obtain ⟨ck, r1, r2, mkGen, newPqrState, pqrKey, hens, hcmk, hspqr, hmac_addr, hdec, htr_out⟩ :=
    tripleRatchet_decryptW_interpW_ok_inv htr
  rcases ensureReceiverChain_ok_inv hens with ⟨hfind, _⟩ | ⟨_, hdh⟩
  · unfold RatchetState.findReceiverChainKey at hfind; rw [hr0] at hfind
    rcases hidx : RatchetState.findReceiverChainIndex
      ⟨st0.rootKey, st0.senderChain, [], st0.previousCounter, maxForwardJumps⟩
      msg.senderRatchetKey with _ | _ <;> simp [hidx] at hfind
  have hidx0 := dhRatchetStep_ok_index_eq_zero hdh
  obtain ⟨sc0, newRk, _, _, hsc0, hrc1, _, hr1⟩ := dhRatchetStep_ok_inv hdh
  rcases consumeMessageKey_ok_inv hcmk with ⟨hlt, _⟩ | ⟨_, hctr_le, ck_adv, _, r_adv, hadv, _, hset, hmk⟩
  · rw [hidx0] at hlt; simp [BitVec.lt_def] at hlt
  have hsub : msg.counter - ck.index = msg.counter := by rw [hidx0]; simp
  rw [hsub] at hctr_le hadv
  obtain ⟨hck_adv, hsc_adv⟩ := advanceChain_ok_inv _ msg.senderRatchetKey msg.counter
    msg.counter.toNat ck ck_adv r1 r_adv (by simp [hidx0]) hadv
  have hr2_sc : r2.senderChain = r1.senderChain :=
    (updateReceiverChain_senderChain (by unfold RatchetState.setReceiverChainKey at hset; exact hset)).trans
      hsc_adv
  have hmkGen : mkGen = (chainStepN (sha256CompressFunction interp) msg.counter.toNat ck).messageKeys
      (sha256CompressFunction interp) := hmk.trans (congrArg (ChainKey.messageKeys _) hck_adv)
  refine ⟨by rw [hst'], fun sc1 hsc1 => ?_, by rw [hr1] at hctr_le; exact hctr_le,
    remIk, sc0, newRk, ck, newPqrState, pqrKey, hrem, hsc0, hrc1, hspqr,
    by rw [← hmkGen]; exact (verifyMacWithAddresses_eq_true_iff _ _ _ _ _ _).mp hmac_addr |>.1,
    by rw [← hmkGen]; exact hdec⟩
  rw [hst', htr_out] at hsc1; dsimp only at hsc1; rw [hr2_sc, hr1] at hsc1
  injection hsc1 with hsc1_eq; rw [← hsc1_eq]; exact clampScalar_idem _

end Symbolic.Swarm.CREF.Cli.Slots
