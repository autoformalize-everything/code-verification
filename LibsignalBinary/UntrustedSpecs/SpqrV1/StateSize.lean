/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.UntrustedSpecs.SpqrV1.StateSizeDefs
public import LibsignalBinary.Specifications.LibsignalTripleRatchet
import LibsignalBinary.Proofs.SpqrV1.Top.StateSizeBase
import LibsignalBinary.Proofs.SpqrV1.Top.StateSize
import LibsignalBinary.Proofs.SpqrV1.Top.StateSizeGrow
import LibsignalBinary.Proofs.SpqrV1.Top.StateSizeStep

/-!
# SPQR V1: Proto Wire Size Measures and Valid-State Growth Theorems

**Checked by Lean.** Public theorem facade for SPQR V1 state-size bounds and `ValidState`
one-step growth lemmas, delegating proofs privately to
`LibsignalBinary.Proofs.SpqrV1.Top.{StateSizeBase, StateSize, StateSizeGrow, StateSizeStep}`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.UntrustedSpecs.SpqrV1.StateSize

open CryptoGames.HKDF (Salt)
open CryptoGames.LibsignalSession (ShaCompress SpqrDirection)
open CryptoVerification.LibsignalSpqrV1
open CryptoVerification.SpqrV1.Top.StateSize

/-! ## Base Wire-Encoding and `optRaw` Lemmas -/

theorem encodeVarintAux_length_le (fuel : Nat) (v : BitVec 64) :
    (Proto.encodeVarintAux fuel v).length ≤ fuel + 1 :=
  CryptoVerification.SpqrV1.Top.StateSize.encodeVarintAux_length_le fuel v

theorem encodeVarint_length_le (v : BitVec 64) : (Proto.encodeVarint v).length ≤ 11 :=
  CryptoVerification.SpqrV1.Top.StateSize.encodeVarint_length_le v

theorem encodeKey_length_le (tag : BitVec 32) (wt : Proto.WireType) :
    (Proto.encodeKey tag wt).length ≤ 11 :=
  CryptoVerification.SpqrV1.Top.StateSize.encodeKey_length_le tag wt

@[simp] theorem optRaw_some {α : Type} (f : α → Nat) (x : α) : optRaw f (some x) = f x :=
  CryptoVerification.SpqrV1.Top.StateSize.optRaw_some f x

@[simp] theorem optRaw_none {α : Type} (f : α → Nat) : optRaw f none = 0 :=
  CryptoVerification.SpqrV1.Top.StateSize.optRaw_none f

theorem pqInner_encode_length_le (i : PqRatchetState.Inner) :
    (PqRatchetState.Inner.encode i).length ≤ rawPqInner i + 422 :=
  CryptoVerification.SpqrV1.Top.StateSize.pqInner_encode_length_le i

/-! ## Step Bounds (`Chain`, `Authenticator`, `PolyDecoder`, `PolyEncoder`) -/

theorem except_bind_eq_ok {ε α β : Type} {m : Except ε α} {f : α → Except ε β} {b : β}
    (h : (m >>= f) = Except.ok b) : ∃ a, m = Except.ok a ∧ f a = Except.ok b :=
  CryptoVerification.SpqrV1.Top.StateSize.except_bind_eq_ok h

theorem Chain.new_raw_le (hkdf : HkdfFn) (initialKey : Bytes) (dir : Direction)
    (params : ChainParamsPB) {c : Chain} (h : Chain.new hkdf initialKey dir params = .ok c) :
    rawChain c.intoPb ≤ 296 :=
  CryptoVerification.SpqrV1.Top.StateSize.Chain.new_raw_le hkdf initialKey dir params h

@[simp] theorem Authenticator.rawAuth_intoPb_fromPb (pb : ProtoAuthenticator) :
    rawAuth (Authenticator.fromPb pb).intoPb = rawAuth pb :=
  CryptoVerification.SpqrV1.Top.StateSize.Authenticator.rawAuth_intoPb_fromPb pb

theorem Authenticator.update_rawAuth_le
    (F : CryptoGames.HMAC.ShaState → List (BitVec 8) → CryptoGames.HMAC.ShaState)
    (self : Authenticator) (ep : Epoch) (k : Bytes) :
    rawAuth (self.update F ep k).intoPb ≤ 64 :=
  CryptoVerification.SpqrV1.Top.StateSize.Authenticator.update_rawAuth_le F self ep k

theorem PolyDecoder.new_raw_le {lenBytes : Nat} {dec : PolyDecoder}
    (h : PolyDecoder.new lenBytes = .ok (.ok dec)) :
    rawPolyDec (protoPolyDecoderToPb dec.intoPb) ≤ 352 :=
  CryptoVerification.SpqrV1.Top.StateSize.PolyDecoder.new_raw_le h

theorem PolyDecoder.addChunk_raw_le {dec dec' : PolyDecoder} {chunk : Chunk}
    (h : dec.addChunk chunk = .ok dec') :
    rawPolyDec (protoPolyDecoderToPb dec'.intoPb) ≤
      rawPolyDec (protoPolyDecoderToPb dec.intoPb) + 64 :=
  CryptoVerification.SpqrV1.Top.StateSize.PolyDecoder.addChunk_raw_le h

theorem PolyEncoder.distributeMsgChunks_sum_le (i : Nat) (msg : List (BitVec 8))
    (pts : List Point) {pts' : List Point}
    (h : PolyEncoder.distributeMsgChunks i msg pts = .ok pts') :
    (pts'.map pointRaw).sum ≤ (pts.map pointRaw).sum + msg.length :=
  CryptoVerification.SpqrV1.Top.StateSize.PolyEncoder.distributeMsgChunks_sum_le i msg pts h

theorem PolyEncoder.nextChunk_raw_le (self : PolyEncoder) {self' : PolyEncoder} {chunk : Chunk}
    (h : self.nextChunk = .ok (self', chunk)) :
    rawPolyEnc (protoPolyEncoderToPb self'.intoPb) ≤
      rawPolyEnc (protoPolyEncoderToPb self.intoPb) :=
  CryptoVerification.SpqrV1.Top.StateSize.PolyEncoder.nextChunk_raw_le self h

/-! ## `States` Bounds (`StateSize`) -/

theorem PolyDecoder.addChunk_ptsNeeded {self self' : PolyDecoder} {chunk : Chunk}
    (h : self.addChunk chunk = .ok self') : self'.ptsNeeded = self.ptsNeeded :=
  CryptoVerification.SpqrV1.Top.StateSize.PolyDecoder.addChunk_ptsNeeded h

theorem PolyDecoder.decodedMessage_length {self : PolyDecoder} {out : Bytes}
    (h : self.decodedMessage = .ok (some out)) : out.length = 2 * self.ptsNeeded :=
  CryptoVerification.SpqrV1.Top.StateSize.PolyDecoder.decodedMessage_length h

theorem expectDecoderNew_raw_le {site : String} {lenBytes : Nat} {dec : PolyDecoder}
    (h : expectDecoderNew spqrPolyApi site lenBytes = .ok dec) :
    rawPolyDec (protoPolyDecoderToPb dec.intoPb) ≤ 352 ∧ dec.ptsNeeded = lenBytes / 2 :=
  CryptoVerification.SpqrV1.Top.StateSize.expectDecoderNew_raw_le h

theorem generate_lengths {K : MlKem} {tape tape' : Bytes} {keys : Keys}
    (h : generate K tape = .ok (keys, tape')) :
    keys.ek.length = 1152 ∧ keys.dk.length = 2400 ∧ keys.hdr.length = 64 :=
  CryptoVerification.SpqrV1.Top.StateSize.generate_lengths h

theorem encaps1_lengths {K : MlKem} {hdr tape tape' : Bytes}
    {ct1 : Ciphertext1} {es : EncapsulationState} {ss : Secret}
    (h : encaps1 K hdr tape = .ok ((ct1, es, ss), tape')) :
    ct1.length = 960 ∧ es.length = 2080 ∧ ss.length = 32 :=
  CryptoVerification.SpqrV1.Top.StateSize.encaps1_lengths h

theorem ek_matches_header_length {K : MlKem} {ek : EncapsulationKey} {hdr : Header}
    (h : ek_matches_header K ek hdr = true) : ek.length = 1152 :=
  CryptoVerification.SpqrV1.Top.StateSize.ek_matches_header_length h

theorem States.from_pb_raw_le {F : ShaCompress} {pb : V1State}
    {st : States spqrPolyApi (spqrAuthApi F)}
    (h : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .ok st) :
    rawV1State st.into_pb ≤ rawV1State pb ∧ StatesPtsNeededBound st :=
  CryptoVerification.SpqrV1.Top.StateSize.States.from_pb_raw_le h

theorem initInner_spqrDeps_raw_le {F : ShaCompress} {K : MlKem}
    {v : Version} {dir : Direction} {authKey : Bytes} {inner? : Option V1State}
    (h : initInner (spqrDeps F K) v dir authKey = .ok inner?) :
    optRaw rawPqInner (inner?.map PqRatchetState.Inner.v1) ≤ 424 :=
  CryptoVerification.SpqrV1.Top.StateSize.initInner_spqrDeps_raw_le h

theorem States.send_raw_le {F : ShaCompress} {K : MlKem}
    {self : States spqrPolyApi (spqrAuthApi F)} {tape tape' : Bytes}
    {sendOut : V1Send spqrPolyApi (spqrAuthApi F)}
    (hpts : StatesPtsNeededBound self) (h : self.send K tape = .ok (sendOut, tape')) :
    rawV1State sendOut.state.into_pb ≤ rawV1State self.into_pb + 1052480 ∧
      StatesPtsNeededBound sendOut.state :=
  CryptoVerification.SpqrV1.Top.StateSize.States.send_raw_le hpts h

theorem States.recv_raw_le {F : ShaCompress} {K : MlKem}
    {self : States spqrPolyApi (spqrAuthApi F)} {msg : Message spqrPolyApi}
    {recvOut : V1Recv spqrPolyApi (spqrAuthApi F)}
    (hpts : StatesPtsNeededBound self) (h : self.recv K msg = .ok recvOut) :
    rawV1State recvOut.state.into_pb ≤ rawV1State self.into_pb + 1052480 ∧
      StatesPtsNeededBound recvOut.state :=
  CryptoVerification.SpqrV1.Top.StateSize.States.recv_raw_le hpts h

/-! ## Valid-State One-Step Growth Bounds (`StateSizeGrow`) -/

theorem ValidState.exists_encodeState {s : Bytes} (h : ValidState s) :
    ∃ st : PqRatchetState, s = Proto.encodeState st ∧ ValidPqState st :=
  CryptoVerification.SpqrV1.Top.StateSize.ValidState.exists_encodeState h

theorem validState_spqrV1Init (F : ShaCompress) (K : MlKem) (dir : SpqrDirection)
    (k : BitVec 256) :
    ValidState (spqrV1Init F K dir k) :=
  CryptoVerification.SpqrV1.Top.StateSize.validState_spqrV1Init F K dir k

theorem States.from_pb_rawV1State_le_encode {F : ShaCompress} {pb : V1State}
    {st : States spqrPolyApi (spqrAuthApi F)}
    (h : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .ok st) :
    rawV1State pb ≤ (Proto.encodeMessage V1State.encodeRaw 3#32 pb).length + 704 :=
  CryptoVerification.SpqrV1.Top.StateSize.States.from_pb_rawV1State_le_encode h

theorem chainWireCore_le_encodeOpt (opt : Option ChainPB) :
    optRaw chainWireCore opt ≤ (Proto.encodeOptMessage ChainPB.encodeRaw 2#32 opt).length :=
  CryptoVerification.SpqrV1.Top.StateSize.chainWireCore_le_encodeOpt opt

theorem encodeOpt_chain_le_chainWireCore (opt : Option ChainPB) :
    (Proto.encodeOptMessage ChainPB.encodeRaw 2#32 opt).length ≤ optRaw chainWireCore opt + 176 :=
  CryptoVerification.SpqrV1.Top.StateSize.encodeOpt_chain_le_chainWireCore opt

theorem chainFrom_wire_le (hkdf : HkdfFn) (pb : Option ChainPB)
    (vn : Option VersionNegotiationPB) {c : Chain} (h : chainFrom hkdf pb vn = .ok c) :
    chainWireCore c.intoPb ≤ optRaw chainWireCore pb + 294 ∧
      ((∃ cpb, pb = some cpb ∧ cpb.params = some c.params) ∨
       (∃ vnpb, vn = some vnpb ∧ vnpb.chainParams = some c.params)) :=
  CryptoVerification.SpqrV1.Top.StateSize.chainFrom_wire_le hkdf pb vn h

theorem Chain.addEpoch_wire_le (hkdf : HkdfFn) (c : Chain) (es : EpochSecret) {c' : Chain}
    (h : c.addEpoch hkdf es = .ok c') :
    chainWireCore c'.intoPb ≤ chainWireCore c.intoPb + 294 ∧ c'.params = c.params :=
  CryptoVerification.SpqrV1.Top.StateSize.Chain.addEpoch_wire_le hkdf c es h

theorem Chain.recvKey_wire_le (hkdf : HkdfFn) (c : Chain) (epoch : Epoch) (index : BitVec 32)
    {c' : Chain} {out : Bytes} (hval : ValidChainParams c.params)
    (h : c.recvKey hkdf epoch index = .ok (c', out)) :
    chainWireCore c'.intoPb ≤ chainWireCore c.intoPb + 72230 ∧ c'.params = c.params :=
  CryptoVerification.SpqrV1.Top.StateSize.Chain.recvKey_wire_le hkdf c epoch index hval h

theorem encodeState_length_eq (m : PqRatchetState) :
    (Proto.encodeState m).length =
      (Proto.encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 m.versionNegotiation).length +
      (Proto.encodeOptMessage ChainPB.encodeRaw 2#32 m.chain).length +
      (match m.inner with | none => 0 | some i => (PqRatchetState.Inner.encode i).length) :=
  CryptoVerification.SpqrV1.Top.StateSize.encodeState_length_eq m

theorem validChainParams_of_chainFrom {hkdf : HkdfFn} {st : PqRatchetState} {c : Chain}
    (hval : ValidPqState st)
    (h : chainFrom hkdf st.chain st.versionNegotiation = .ok c) :
    ValidChainParams c.params :=
  CryptoVerification.SpqrV1.Top.StateSize.validChainParams_of_chainFrom hval h

theorem sendAfterStates_wire_le {F : ShaCompress} {K : MlKem} {hkdf : HkdfFn}
    {st : PqRatchetState} {msg : Message spqrPolyApi} {key : Option EpochSecret}
    {st1 : States spqrPolyApi (spqrAuthApi F)} {out : Send}
    (hval : ValidPqState st)
    (h : sendAfterStates (spqrDeps F K) hkdf (pqRatchetStateToPb st) msg key st1 = .ok out) :
    ∃ chainPb : Option ChainPB,
      optRaw chainWireCore chainPb ≤ optRaw chainWireCore st.chain + 1016 ∧
      (∀ ch, chainPb = some ch → ∀ p, ch.params = some p → ValidChainParams p) ∧
      out.state = Proto.encodeState (pbToPqRatchetState {
        inner := some st1.into_pb, versionNegotiation := st.versionNegotiation, chain := chainPb }) :=
  CryptoVerification.SpqrV1.Top.StateSize.sendAfterStates_wire_le hval h

theorem send_validState_length_le (F : ShaCompress) (K : MlKem) (hkdf : HkdfFn)
    (s : SerializedState) (rng : Bytes) (out : Send)
    (hval : ValidState s) (hlen : s.length < 2 ^ 64)
    (hsend : (send (spqrDeps F K) hkdf s rng).1 = .ok out) :
    ValidState out.state ∧ out.state.length ≤ s.length + 1055000 :=
  CryptoVerification.SpqrV1.Top.StateSize.send_validState_length_le F K hkdf s rng out hval hlen hsend

theorem recv_validState_length_le (F : ShaCompress) (K : MlKem) (hkdf : HkdfFn)
    (s : SerializedState) (msgBytes : SerializedMessage) (out : Recv)
    (hval : ValidState s) (hlen : s.length < 2 ^ 64)
    (hrecv : recv (spqrDeps F K) hkdf s msgBytes = .ok out) :
    ValidState out.state ∧ out.state.length ≤ s.length + 1128000 :=
  CryptoVerification.SpqrV1.Top.StateSize.recv_validState_length_le F K hkdf s msgBytes out hval hlen hrecv

theorem spqrV1_send_validState_length_le (F : ShaCompress) (K : MlKem)
    (s : Bytes) (tape : Bytes) (s' : Bytes) (salt : Salt) (msg : Bytes)
    (hval : ValidState s) (hlen : s.length < 2 ^ 64)
    (h : (spqrV1 F K).send s tape = some (s', salt, msg)) :
    ValidState s' ∧ s'.length ≤ s.length + 1055000 :=
  CryptoVerification.SpqrV1.Top.StateSize.spqrV1_send_validState_length_le F K s tape s' salt msg hval hlen h

theorem spqrV1_recv_validState_length_le (F : ShaCompress) (K : MlKem)
    (s msg : Bytes) (s' : Bytes) (salt : Salt)
    (hval : ValidState s) (hlen : s.length < 2 ^ 64)
    (h : (spqrV1 F K).recv s msg = .ok (s', salt)) :
    ValidState s' ∧ s'.length ≤ s.length + 1128000 :=
  CryptoVerification.SpqrV1.Top.StateSize.spqrV1_recv_validState_length_le F K s msg s' salt hval hlen h

end LibsignalBinary.UntrustedSpecs.SpqrV1.StateSize
