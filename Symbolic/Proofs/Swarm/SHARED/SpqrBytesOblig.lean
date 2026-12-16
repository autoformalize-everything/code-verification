/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.SHARED.SpqrBytesDefs
import Symbolic.Proofs.Swarm.SHARED.SpqrX.Prost.MessageMerge.AppendX
import Symbolic.Proofs.Swarm.TRREF.GrowthOoo.State

/-!
# First-Send Key and Preamble on Initial SPQR V1 State

Proves that a successful `spqrSendB` on a fresh `.a2b` state `spqrInitB F K mac k [0#8]` (for
32-byte `k`) derives the epoch-0 chain key at index `1#32` independently of `c` and `mac`, and
produces a message preamble with `index = 1#32`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.SHARED.SpqrBytes

open CryptoGames.HMAC (toBEBytes)
open CryptoGames.HKDF (hkdfExpand)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1
open CryptoVerification.SpqrV1.Prost.MessageMerge.SymP3
open Symbolic.Swarm.SHARED.HookAuth
open Symbolic.Swarm.TRREF.GrowthOoo
open Chunked.SendEk.KeysUnsampled (send_hdr_chunk)

theorem spqrIdxOfBytes?_spqrLeBytes4 (idx : BitVec 32) :
    spqrIdxOfBytes? (spqrLeBytes4 idx) = some idx := by
  simp only [spqrLeBytes4, spqrIdxOfBytes?, Option.some.injEq]
  apply BitVec.eq_of_toNat_eq
  have hlt : idx.toNat < 2 ^ 32 := idx.isLt
  simp only [BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  omega

private theorem authenticator_new_lengths (F : ShaCompress) (k : Bytes) (ep : Epoch) :
    (Authenticator.new F k ep).rootKey.length = 32 ∧
    (Authenticator.new F k ep).macKey.length = 32 := by
  have h64 : (hkdfToVecUnchecked F (List.replicate 32 0) (List.replicate 32 0 ++ k)
      (Authenticator.updateLabel ++ toBEBytes 8 ep) 64).length = 64 := by
    unfold hkdfToVecUnchecked hkdfToSliceUnchecked hkdfExpand
    change ((CryptoGames.HKDF.hkdfBlocks F _ _ 2).flatten.take 64).length = 64
    dsimp only [CryptoGames.HKDF.hkdfBlocks, List.nil_append, List.cons_append,
      List.flatten_cons, List.flatten_nil]
    simp only [List.length_take, List.length_append, List.length_nil, length_hmacWith]; rfl
  change ((hkdfToVecUnchecked F _ _ _ 64).take 32).length = 32 ∧
    ((hkdfToVecUnchecked F _ _ _ 64).drop 32).length = 32
  rw [List.length_take, List.length_drop, h64]; exact ⟨rfl, rfl⟩

/-! ## Initial-State Protobuf Decode Roundtrip (Reusing `GrowthOoo`) -/

private theorem protoPrefixStep_ucKeysUnsampled (m : V1State.Unchunked.KeysUnsampled)
    (tag : BitVec 32) (wt : Proto.WireType) (depth : Nat) :
    ProtoPrefixStep (fun bs => V1State.Unchunked.KeysUnsampled.mergeField m tag wt bs depth) := by
  unfold V1State.Unchunked.KeysUnsampled.mergeField; close_proto_prefix_field

private theorem protoPrefixStep_ckKeysUnsampled (m : V1State.Chunked.KeysUnsampled)
    (tag : BitVec 32) (wt : Proto.WireType) (depth : Nat) :
    ProtoPrefixStep (fun bs => V1State.Chunked.KeysUnsampled.mergeField m tag wt bs depth) := by
  unfold V1State.Chunked.KeysUnsampled.mergeField; close_proto_prefix_field

private def vnInitPb (dir : Direction) (k : Bytes) : VersionNegotiationPB :=
  { authKey := k, direction := dir.toI32, minVersion := Version.v1.toI32,
    chainParams := some DEFAULT_CHAIN_PARAMS.intoPb }

private def ucKeysUnsampledPb (auth : Authenticator) : V1State.Unchunked.KeysUnsampled :=
  { epoch := 1#64, auth := some auth.intoPb }

private def v1StateA0Pb (auth : Authenticator) : V1State :=
  { innerState := some (.keysUnsampled { uc := some (ucKeysUnsampledPb auth) }) }

private def pqRatchetStateA0 (k : Bytes) (auth : Authenticator) : PqRatchetState :=
  { versionNegotiation := some (vnInitPb .a2b k), chain := none,
    inner := some (.v1 (v1StateA0Pb auth)) }

theorem encodeVarintAux_len_le : ∀ (n : Nat) (v : BitVec 64),
    (Proto.encodeVarintAux n v).length ≤ n + 1
  | 0, _ => by simp [Proto.encodeVarintAux]
  | n + 1, v => by
    unfold Proto.encodeVarintAux; split; · simp
    simp only [List.length_cons]; have := encodeVarintAux_len_le n (v >>> 7); omega

theorem encodeBytesField_len_le (tag : BitVec 32) (v : Bytes) :
    (Proto.encodeBytesField tag v).length ≤ v.length + 22 := by
  unfold Proto.encodeBytesField Proto.encodeBytesUncond; split; · simp
  simp only [List.length_append]
  have := encodeVarintAux_len_le 10 ((tag <<< 3 ||| Proto.WireType.lengthDelimited.toU32).zeroExtend 64)
  have := encodeVarintAux_len_le 10 (BitVec.ofNat 64 v.length)
  change (Proto.encodeVarintAux 10 _).length + (Proto.encodeVarintAux 10 _).length + v.length ≤ _; omega

theorem encodeMessage_len_le {S : Type} (enc : S → Bytes) (tag : BitVec 32) (s : S) :
    (Proto.encodeMessage enc tag s).length ≤ (enc s).length + 22 := by
  unfold Proto.encodeMessage; simp only [List.length_append]
  have := encodeVarintAux_len_le 10 ((tag <<< 3 ||| Proto.WireType.lengthDelimited.toU32).zeroExtend 64)
  have := encodeVarintAux_len_le 10 (BitVec.ofNat 64 (enc s).length)
  change (Proto.encodeVarintAux 10 _).length + (Proto.encodeVarintAux 10 _).length + (enc s).length ≤ _; omega

theorem protoAuthenticator_mergeFieldsLoop (a : ProtoAuthenticator) (d : Nat)
    (hrk : a.rootKey.length < 2 ^ 64) (hmk : a.macKey.length < 2 ^ 64) :
    Proto.mergeFieldsLoop ProtoAuthenticator.mergeField
      (ProtoAuthenticator.encodeRaw a).length default (ProtoAuthenticator.encodeRaw a) d = .ok a := by
  unfold ProtoAuthenticator.encodeRaw
  rw [← List.append_nil (Proto.encodeBytesField 2#32 a.macKey),
    mergeFieldsLoop_encodeBytesField protoPrefixStep_protoAuthenticator_mergeField
      (fun m v => { m with rootKey := v }) default 1#32 a.rootKey _ d
      (by decide) (by decide) hrk (fun _ => rfl) (fun _ => rfl),
    mergeFieldsLoop_encodeBytesField protoPrefixStep_protoAuthenticator_mergeField
      (fun m v => { m with macKey := v }) _ 2#32 a.macKey [] d
      (by decide) (by decide) hmk (fun _ => rfl) (fun _ => rfl),
    mergeFieldsLoop_nil]

private theorem mergeFieldsLoop_singleton_msg {M S : Type}
    {mf : M → BitVec 32 → Proto.WireType → Bytes → Nat → Except Proto.DecodeErr (M × Bytes)}
    (hmf : ∀ m tag wt depth', ProtoPrefixStep (fun bs => mf m tag wt bs depth'))
    {smf : S → BitVec 32 → Proto.WireType → Bytes → Nat → Except Proto.DecodeErr (S × Bytes)}
    (enc : S → Bytes) (upd : M → S → M) (m : M) (s0 sub : S) (tag : BitVec 32) (d : Nat)
    (h1 : 1#32 ≤ tag) (h2 : tag ≤ 0x1fffffff#32) (hsub : (enc sub).length < 2 ^ 64)
    (hrt : Proto.mergeFieldsLoop smf (enc sub).length s0 (enc sub) d = .ok sub)
    (hfield : ∀ bs, mf m tag .lengthDelimited bs (d + 1) =
      (do let (s', bs') ← Proto.mergeMessage smf .lengthDelimited s0 bs (d + 1); .ok (upd m s', bs'))) :
    Proto.mergeFieldsLoop mf (Proto.encodeMessage enc tag sub).length m
      (Proto.encodeMessage enc tag sub) (d + 1) = .ok (upd m sub) := by
  rw [← List.append_nil (Proto.encodeMessage enc tag sub),
    mergeFieldsLoop_encodeMessage hmf smf enc upd m s0 sub tag [] d h1 h2 hsub hfield, hrt]
  rfl

private theorem proto_decodeState_pqRatchetStateA0 {k : Bytes} (hk : k.length = 32)
    (auth : Authenticator) (hrk : auth.rootKey.length = 32) (hmk : auth.macKey.length = 32) :
    (Proto.encodeState (pqRatchetStateA0 k auth)).isEmpty = false ∧
    Proto.decodeState (Proto.encodeState (pqRatchetStateA0 k auth)) = .ok (pqRatchetStateA0 k auth) := by
  have ha_len : (ProtoAuthenticator.encodeRaw auth.intoPb).length ≤ 108 := by
    unfold ProtoAuthenticator.encodeRaw Authenticator.intoPb; simp only [List.length_append]
    have := encodeBytesField_len_le 1#32 auth.rootKey
    have := encodeBytesField_len_le 2#32 auth.macKey; omega
  have ha_rt := protoAuthenticator_mergeFieldsLoop auth.intoPb 96
    (by simp [Authenticator.intoPb, hrk]) (by simp [Authenticator.intoPb, hmk])
  have huc_rt : Proto.mergeFieldsLoop V1State.Unchunked.KeysUnsampled.mergeField
      (V1State.Unchunked.KeysUnsampled.encodeRaw (ucKeysUnsampledPb auth)).length default
      (V1State.Unchunked.KeysUnsampled.encodeRaw (ucKeysUnsampledPb auth)) 97 =
      .ok (ucKeysUnsampledPb auth) := by
    unfold V1State.Unchunked.KeysUnsampled.encodeRaw ucKeysUnsampledPb
    rw [mergeFieldsLoop_encodeUint64Field protoPrefixStep_ucKeysUnsampled
        (fun m v => { m with epoch := v }) default 1#32 1#64 _ 97
        (by decide) (by decide) (fun _ => rfl) (fun _ => rfl)]
    exact mergeFieldsLoop_singleton_msg protoPrefixStep_ucKeysUnsampled
      ProtoAuthenticator.encodeRaw (fun m a => { m with auth := some a })
      { epoch := 1#64, auth := none } default auth.intoPb 2#32 96 (by decide) (by decide)
      (by omega) ha_rt (fun bs => by
        cases h : Proto.mergeMessage ProtoAuthenticator.mergeField .lengthDelimited default bs 97 <;>
          simp [V1State.Unchunked.KeysUnsampled.mergeField, Proto.mergeOptMessage, h,
            Bind.bind, Except.bind])
  have huc_len : (V1State.Unchunked.KeysUnsampled.encodeRaw (ucKeysUnsampledPb auth)).length ≤ 140 := by
    unfold V1State.Unchunked.KeysUnsampled.encodeRaw ucKeysUnsampledPb Proto.encodeOptMessage
    dsimp only; simp only [List.length_append]
    have := encodeMessage_len_le ProtoAuthenticator.encodeRaw 2#32 auth.intoPb
    have : (Proto.encodeUint64Field 1#32 1#64).length = 2 := rfl; omega
  have hck_rt : Proto.mergeFieldsLoop V1State.Chunked.KeysUnsampled.mergeField
      (V1State.Chunked.KeysUnsampled.encodeRaw { uc := some (ucKeysUnsampledPb auth) }).length default
      (V1State.Chunked.KeysUnsampled.encodeRaw { uc := some (ucKeysUnsampledPb auth) }) 98 =
      .ok { uc := some (ucKeysUnsampledPb auth) } :=
    mergeFieldsLoop_singleton_msg protoPrefixStep_ckKeysUnsampled
      V1State.Unchunked.KeysUnsampled.encodeRaw (fun m u => { m with uc := some u })
      default default (ucKeysUnsampledPb auth) 1#32 97 (by decide) (by decide) (by omega) huc_rt
      (fun bs => by
        cases h : Proto.mergeMessage V1State.Unchunked.KeysUnsampled.mergeField
          .lengthDelimited default bs 98 <;>
          simp [V1State.Chunked.KeysUnsampled.mergeField, Proto.mergeOptMessage,
            show (default : V1State.Chunked.KeysUnsampled).uc = none from rfl, h,
            Bind.bind, Except.bind])
  have hck_len : (V1State.Chunked.KeysUnsampled.encodeRaw { uc := some (ucKeysUnsampledPb auth) }).length ≤
      170 := by
    unfold V1State.Chunked.KeysUnsampled.encodeRaw Proto.encodeOptMessage; dsimp only
    have := encodeMessage_len_le V1State.Unchunked.KeysUnsampled.encodeRaw 1#32 (ucKeysUnsampledPb auth)
    omega
  have hv1_rt : Proto.mergeFieldsLoop V1State.mergeField (V1State.encodeRaw (v1StateA0Pb auth)).length
      default (V1State.encodeRaw (v1StateA0Pb auth)) 99 = .ok (v1StateA0Pb auth) :=
    mergeFieldsLoop_singleton_msg protoPrefixStep_v1State_mergeField
      V1State.Chunked.KeysUnsampled.encodeRaw (fun m v => { m with innerState := some (.keysUnsampled v) })
      default default { uc := some (ucKeysUnsampledPb auth) } 1#32 98 (by decide) (by decide)
      (by omega) hck_rt (fun bs => by
        cases h : Proto.mergeMessage V1State.Chunked.KeysUnsampled.mergeField
          .lengthDelimited default bs 99 <;>
          simp [V1State.mergeField, V1State.InnerState.merge,
            show (default : V1State).innerState = none from rfl, h, Bind.bind, Except.bind])
  have hv1_len : (V1State.encodeRaw (v1StateA0Pb auth)).length ≤ 200 := by
    unfold V1State.encodeRaw v1StateA0Pb V1State.InnerState.encode; dsimp only
    have := encodeMessage_len_le V1State.Chunked.KeysUnsampled.encodeRaw 1#32
      { uc := some (ucKeysUnsampledPb auth) }; omega
  have hvn_len : (VersionNegotiationPB.encodeRaw (vnInitPb .a2b k)).length ≤ 64 := by
    unfold VersionNegotiationPB.encodeRaw vnInitPb; simp only [List.length_append]
    have := encodeBytesField_len_le 1#32 k
    have : (Proto.encodeInt32Field 2#32 Direction.a2b.toI32).length = 0 := rfl
    have : (Proto.encodeInt32Field 3#32 Version.v1.toI32).length = 2 := rfl
    have : (Proto.encodeOptMessage ChainParamsPB.encodeRaw 4#32
        (some DEFAULT_CHAIN_PARAMS.intoPb)).length = 2 := rfl; omega
  have htop_len : (PqRatchetState.encodeRaw (pqRatchetStateA0 k auth)).length < 2 ^ 64 := by
    unfold PqRatchetState.encodeRaw pqRatchetStateA0 PqRatchetState.Inner.encode
      Proto.encodeOptMessage; dsimp only; simp only [List.length_append, List.length_nil]
    have := encodeMessage_len_le VersionNegotiationPB.encodeRaw 1#32 (vnInitPb .a2b k)
    have := encodeMessage_len_le V1State.encodeRaw 3#32 (v1StateA0Pb auth); omega
  refine ⟨by simp [Proto.encodeState, PqRatchetState.encode, PqRatchetState.encodeRaw,
    pqRatchetStateA0, Proto.encodeOptMessage, Proto.encodeMessage, encodeKey_ne_nil], ?_⟩
  change Proto.mergeFieldsLoop PqRatchetState.mergeField
    (PqRatchetState.encodeRaw (pqRatchetStateA0 k auth)).length default
    (PqRatchetState.encodeRaw (pqRatchetStateA0 k auth)) (99 + 1) = .ok (pqRatchetStateA0 k auth)
  have henc : PqRatchetState.encodeRaw (pqRatchetStateA0 k auth) =
      Proto.encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 (some (vnInitPb .a2b k)) ++
      Proto.encodeMessage V1State.encodeRaw 3#32 (v1StateA0Pb auth) := by
    unfold PqRatchetState.encodeRaw pqRatchetStateA0 PqRatchetState.Inner.encode
    simp [Proto.encodeOptMessage]
  rw [henc] at htop_len ⊢
  rw [pqRatchetState_step_tag1 default (some (vnInitPb .a2b k)) _ 99 rfl htop_len (by decide)]
  exact mergeFieldsLoop_singleton_msg protoPrefixStep_pqRatchetState_mergeField
    V1State.encodeRaw (fun m v => { m with inner := some (.v1 v) }) _ default (v1StateA0Pb auth)
    3#32 99 (by decide) (by decide) (by omega) hv1_rt (fun bs => by
      cases h : Proto.mergeMessage V1State.mergeField .lengthDelimited default bs 100 <;>
        simp [PqRatchetState.mergeField, PqRatchetState.Inner.merge,
          show (default : PqRatchetState).inner = none from rfl, h, Bind.bind, Except.bind])

/-! ## Epoch-0 Chain Key and First-Send Agreement -/

private def firstA2BMk (F : ShaCompress) (k : Bytes) : Bytes :=
  let next0 := ((spqrHkdfWith F (List.replicate 32 0#8) k chainStartInfo 96).drop 32).take 32
  ((spqrHkdfWith F (List.replicate 32 0#8) next0 (toBEBytes 4 1#32 ++ chainNextInfo) 64).drop 32).take 32

private theorem firstA2BMk_length (F : ShaCompress) (k : Bytes) : (firstA2BMk F k).length = 32 := by
  simp [firstA2BMk, length_spqrHkdfWith]

private theorem ced0_a2b_nextKeyInternal (F : ShaCompress) (k : Bytes) :
    ChainEpochDirection.nextKeyInternal (spqrHkdfWith F)
      (((spqrHkdfWith F (List.replicate 32 0#8) k chainStartInfo 96).drop 32).take 32) 0#32 =
      .ok ((spqrHkdfWith F (List.replicate 32 0#8)
        (((spqrHkdfWith F (List.replicate 32 0#8) k chainStartInfo 96).drop 32).take 32)
        (toBEBytes 4 1#32 ++ chainNextInfo) 64).take 32, 1#32, (1#32, firstA2BMk F k)) := by
  unfold ChainEpochDirection.nextKeyInternal firstA2BMk
  rw [show (((spqrHkdfWith F (List.replicate 32 0#8) k chainStartInfo 96).drop 32).take 32).length =
      32 by simp [length_spqrHkdfWith]]; rfl

private def chain0 (F : ShaCompress) (k : Bytes) (dir : Direction) : Chain :=
  let genr8r := spqrHkdfWith F (List.replicate 32 0#8) k chainStartInfo 96
  { dir := dir, currentEpoch := 0#64, sendEpoch := 0#64,
    links := [{ send := Chain.cedForDirection genr8r dir,
                recv := Chain.cedForDirection genr8r dir.switch }],
    nextRoot := genr8r.take 32, params := DEFAULT_CHAIN_PARAMS.intoPb }

private theorem spqrChainKeyB_a2b_one (F : ShaCompress) (k : Bytes) :
    spqrChainKeyB F k [0#8] (spqrLeBytes4 1#32) = firstA2BMk F k := by
  let next0 := ((spqrHkdfWith F (List.replicate 32 0#8) k chainStartInfo 96).drop 32).take 32
  have hkey : ChainEpochDirection.key (spqrHkdfWith F)
        { ctr := 0#32, next := next0, prev := KeyHistory.new } 1#32 DEFAULT_CHAIN_PARAMS.intoPb =
      .ok ({ ctr := 1#32,
             next := (spqrHkdfWith F (List.replicate 32 0#8) next0
               (toBEBytes 4 1#32 ++ chainNextInfo) 64).take 32,
             prev := KeyHistory.new }, firstA2BMk F k) := by
    unfold ChainEpochDirection.key
    have h1 : ¬ (1#32 < 0#32) := by decide
    have h3 : ¬ (1#32 - 0#32 > DEFAULT_CHAIN_PARAMS.intoPb.maxJumpOrDefault) := by decide
    have h4 : ¬ ((0#32).toNat + DEFAULT_CHAIN_PARAMS.intoPb.maxOooKeysOrDefault.toNat ≥ 2 ^ 32) := by
      decide
    have h5 : ¬ (1#32 > 0#32 + DEFAULT_CHAIN_PARAMS.intoPb.maxOooKeysOrDefault) := by decide
    simp only [h1, show (1#32 == 0#32) = false from rfl, h3, h4, h5, Bool.false_eq_true,
      ↓reduceIte, Bind.bind, Except.bind]
    rw [show ChainEpochDirection.keyAdvanceLoop (spqrHkdfWith F)
      { ctr := 0#32, next := next0, prev := KeyHistory.new } 1#32 DEFAULT_CHAIN_PARAMS.intoPb =
      .ok { ctr := 0#32, next := next0, prev := KeyHistory.new } by
        unfold ChainEpochDirection.keyAdvanceLoop; rfl]
    dsimp only [KeyHistory.gc, KeyHistory.new, ChainResult.ofPanic, Pure.pure, Except.pure,
      ↓reduceIte]
    rw [ced0_a2b_nextKeyInternal F k]; rfl
  have hrecv : ∃ c', (chain0 F k .b2a).recvKey (spqrHkdfWith F) 0#64 1#32 = .ok (c', firstA2BMk F k) := by
    unfold Chain.recvKey
    have hep : (chain0 F k .b2a).epochIdx 0#64 = .ok 0 := by unfold Chain.epochIdx chain0; simp
    have hlink : (chain0 F k .b2a).links[0]? = some
        { send := Chain.cedForDirection (spqrHkdfWith F (List.replicate 32 0#8) k chainStartInfo 96) .b2a
          recv := { ctr := 0#32, next := next0, prev := KeyHistory.new } } := rfl
    simp only [show (0#64 == 0#64 && 1#32 == 0#32) = false from rfl, hep, Bool.false_eq_true,
      ↓reduceIte, ChainResult.ofError, Bind.bind, Except.bind]
    rw [hlink]; dsimp only
    rw [show (chain0 F k .b2a).params = DEFAULT_CHAIN_PARAMS.intoPb from rfl, hkey]
    exact ⟨_, rfl⟩
  unfold spqrChainKeyB
  rw [show spqrDirOfParams? [0#8] = some .a2b from rfl, spqrIdxOfBytes?_spqrLeBytes4]
  change (match (chain0 F k .b2a).recvKey (spqrHkdfWith F) 0#64 1#32 with
    | .ok (_, key) => key | .error _ => []) = _
  obtain ⟨_, hc'⟩ := hrecv; rw [hc']

private theorem chain0_a2b_sendKey_zero (F : ShaCompress) (k : Bytes) :
    ∃ c', (chain0 F k .a2b).sendKey (spqrHkdfWith F) 0#64 = .ok (c', (1#32, firstA2BMk F k)) := by
  let next0 := ((spqrHkdfWith F (List.replicate 32 0#8) k chainStartInfo 96).drop 32).take 32
  have hnk : ChainEpochDirection.nextKey (spqrHkdfWith F)
      { ctr := 0#32, next := next0, prev := KeyHistory.new } =
      .ok ({ ctr := 1#32,
             next := (spqrHkdfWith F (List.replicate 32 0#8) next0
               (toBEBytes 4 1#32 ++ chainNextInfo) 64).take 32,
             prev := KeyHistory.new }, (1#32, firstA2BMk F k)) := by
    unfold ChainEpochDirection.nextKey; dsimp only [Bind.bind, Except.bind, Pure.pure, Except.pure]
    rw [ced0_a2b_nextKeyInternal F k]
  unfold Chain.sendKey
  have hlt : ¬ (0#64 < (chain0 F k .a2b).sendEpoch) := by change ¬ (0#64 < 0#64); decide
  have hep : (chain0 F k .a2b).epochIdx 0#64 = .ok 0 := by unfold Chain.epochIdx chain0; simp
  have hlink : (chain0 F k .a2b).links[0]? = some
      { send := { ctr := 0#32, next := next0, prev := KeyHistory.new }
        recv := Chain.cedForDirection (spqrHkdfWith F (List.replicate 32 0#8) k chainStartInfo 96) .b2a } := rfl
  simp only [hlt, hep, show ((chain0 F k .a2b).sendEpoch != 0#64) = false from rfl,
    Bool.false_eq_true, ↓reduceIte, ChainResult.ofError, Bind.bind, Except.bind]
  rw [hlink]; dsimp only [ChainResult.ofPanic, Bind.bind, Except.bind]; rw [hnk]; exact ⟨_, rfl⟩

/-- If `spqrSendB` succeeds on `spqrInitB F K mac k [0#8]` with `k.length = 32`, the returned key
equals `spqrChainKeyB F k [0#8] (spqrLeBytes4 1#32)` (independent of `c` and `mac`) and
`msgPreamble msg` has `index = 1#32`. -/
theorem spqrSendB_fresh_first_of_some (F : ShaCompress) (K : MlKem) (mac : HmacFn)
    (k c st' key msg : Bytes) (hk : k.length = 32)
    (hsend : spqrSendB F K mac (spqrInitB F K mac k [0#8]) c = some (st', key, msg)) :
    key = spqrChainKeyB F k [0#8] (spqrLeBytes4 1#32) ∧
    ∃ p, msgPreamble msg = .ok p ∧ p.index = 1#32 := by
  have ⟨hrk, hmk⟩ := authenticator_new_lengths F k 1#64
  have hdec : decodeState (spqrDepsWithMac F K mac) (spqrInitB F K mac k [0#8]) =
      .ok (pqRatchetStateToPb (pqRatchetStateA0 k (Authenticator.new F k 1#64))) := by
    change decodeState (spqrDepsWithMac F K mac)
      (Proto.encodeState (pqRatchetStateA0 k (Authenticator.new F k 1#64))) = _
    obtain ⟨hemp, hrt⟩ := proto_decodeState_pqRatchetStateA0 hk (Authenticator.new F k 1#64) hrk hmk
    unfold decodeState; rw [hemp]; dsimp only [Bool.false_eq_true, ↓reduceIte, spqrDepsWithMac]
    rw [hrt]; rfl
  unfold spqrSendB spqrV1WithMac toSpqrModel at hsend; dsimp only at hsend
  have hstep : (send (spqrDepsWithMac F K mac) (spqrHkdfWith F) (spqrInitB F K mac k [0#8]) c).1 =
      let auth := Authenticator.new F k 1#64
      match send_hdr_chunk K spqrPolyApi
          ({ uc := { epoch := 1#64, auth := auth } } :
            Chunked.SendEk.KeysUnsampled (spqrAuthApiWithMac F mac)) c with
      | .error _ => .error (.panic .v1)
      | .ok (state', chunk, _) =>
        sendAfterStates (spqrDepsWithMac F K mac) (spqrHkdfWith F)
          (pqRatchetStateToPb (pqRatchetStateA0 k auth))
          { epoch := 1#64, payload := .hdr chunk } none (.keysSampled state') := by
    unfold send; rw [hdec]
    generalize Authenticator.new F k 1#64 = auth
    generalize sendAfterStates (spqrDepsWithMac F K mac) (spqrHkdfWith F)
      (pqRatchetStateToPb (pqRatchetStateA0 k auth)) = afterFn
    have hinner : (pqRatchetStateToPb (pqRatchetStateA0 k auth)).inner =
        some (v1StateA0Pb auth) := rfl
    have hfrom : (spqrDepsWithMac F K mac).statesFromPb (v1StateA0Pb auth) =
        .ok (.keysUnsampled { uc := { epoch := 1#64, auth := auth } }) := rfl
    dsimp only; rw [hinner]; dsimp only; rw [hfrom]
    dsimp only [spqrDepsWithMac, States.send, StatesResult.ofPanic, Bind.bind, Except.bind,
      Pure.pure, Except.pure]
    cases send_hdr_chunk K spqrPolyApi
        ({ uc := { epoch := 1#64, auth := auth } } :
          Chunked.SendEk.KeysUnsampled (spqrAuthApiWithMac F mac)) c with
    | error e => cases e <;> rfl
    | ok val => rcases val with ⟨_, _, _⟩; rfl
  rw [hstep] at hsend
  generalize Authenticator.new F k 1#64 = auth at hsend; dsimp only at hsend
  cases hhdr : send_hdr_chunk K spqrPolyApi
      ({ uc := { epoch := 1#64, auth := auth } } :
        Chunked.SendEk.KeysUnsampled (spqrAuthApiWithMac F mac)) c with
  | error p => rw [hhdr] at hsend; nomatch hsend
  | ok val =>
    rcases val with ⟨state', chunk, tape'⟩; rw [hhdr] at hsend; dsimp only at hsend
    obtain ⟨c2, hc2⟩ := chain0_a2b_sendKey_zero F k
    have hemp_mk : (firstA2BMk F k).isEmpty = false := by
      rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff, firstA2BMk_length]; decide
    have hafter : ∃ newSt, sendAfterStates (spqrDepsWithMac F K mac) (spqrHkdfWith F)
        (pqRatchetStateToPb (pqRatchetStateA0 k auth))
        { epoch := 1#64, payload := .hdr chunk } none (.keysSampled state') =
        .ok { state := newSt,
              msg := Message.serialize (P := spqrPolyApi)
                { epoch := 1#64, payload := .hdr chunk } 1#32,
              key := some (firstA2BMk F k) } := by
      unfold sendAfterStates
      have hcf : chainFromVersionNegotiation (spqrHkdfWith F) (vnInitPb .a2b k) =
          .ok (chain0 F k .a2b) := rfl
      simp only [show (pqRatchetStateToPb (pqRatchetStateA0 k auth)).chain = none from rfl,
        show (pqRatchetStateToPb (pqRatchetStateA0 k auth)).versionNegotiation =
          some (vnInitPb .a2b k) from rfl,
        show Version.v0.toI32.slt (vnInitPb .a2b k).minVersion = true from rfl, hcf,
        show (spqrDepsWithMac F K mac).msgEpoch { epoch := 1#64, payload := .hdr chunk } = 1#64
          from rfl,
        show (spqrDepsWithMac F K mac).msgSerialize { epoch := 1#64, payload := .hdr chunk } 1#32 =
          Message.serialize (P := spqrPolyApi) { epoch := 1#64, payload := .hdr chunk } 1#32 from rfl,
        show (1#64 == 0#64) = false from rfl, show (1#64 - 1#64 : BitVec 64) = 0#64 from rfl,
        hc2, hemp_mk, Bool.false_eq_true, ↓reduceIte, SpqrApiResult.ofError,
        SpqrApiResult.ofChainResult, Bind.bind, Except.bind, Pure.pure, Except.pure]
      exact ⟨_, rfl⟩
    obtain ⟨_, ha⟩ := hafter; rw [ha] at hsend; dsimp only at hsend
    simp only [messageKeyToSalt?, firstA2BMk_length, ↓reduceDIte] at hsend
    cases hsend
    refine ⟨(spqrChainKeyB_a2b_one F k).symm,
      { version := 1#8, epoch := 1#64, index := 1#32,
        remaining := 1#8 :: encodeVarintLoop 10 (chunk.index.zeroExtend 64) ++ chunk.data.toList },
      ?_, rfl⟩
    dsimp only [Message.serialize, spqrPolyApi, encode_chunk, encode_varint, List.cons_append,
      List.nil_append]; rfl

end Symbolic.Swarm.SHARED.SpqrBytes
