/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Computational.Specifications.Session.StatementIdsModel
public import LibsignalBinary.Specifications.LibsignalE2E.PqxdhSessionModel
public import LibsignalBinary.UntrustedSpecs.SpqrV1.StateSizeDefs
import LibsignalBinary.UntrustedSpecs.SpqrV1.StateSize
import LibsignalBinary.UntrustedSpecs.SpqrV1.SyncCodec
import LibsignalBinary.UntrustedSpecs.E2E.RecordPhi
public import LibsignalBinary.UntrustedSpecs.Wire.TripleRatchet
public import LibsignalBinary.UntrustedSpecs.Crypto.RatchetDefs
import VCVio.EvalDist.Monad.Basic

/-!
# Helper lemmas for the `.ij` arm of the binary-harness adapter coupling

Proves tag-byte wire rejection, one-step SPQR-V1 state growth bounds (`+ 8000` send, `+ 80000`
receive), and session invariant preservation across accepted whisper-receive steps.
-/

public section

set_option autoImplicit false

namespace CryptoVerification.E2E.BhAdapterIjHelpersV1

open CryptoGames CryptoGames.LibsignalSession
open LibsignalBinary.UntrustedSpecs.SpqrV1.StateSize (pqInner_encode_length_le except_bind_eq_ok
  Authenticator.update_rawAuth_le PolyDecoder.new_raw_le PolyDecoder.addChunk_raw_le
  PolyEncoder.distributeMsgChunks_sum_le PolyEncoder.nextChunk_raw_le PolyDecoder.addChunk_ptsNeeded
  PolyDecoder.decodedMessage_length expectDecoderNew_raw_le generate_lengths encaps1_lengths
  ek_matches_header_length States.from_pb_raw_le initInner_spqrDeps_raw_le States.send_raw_le
  States.recv_raw_le States.from_pb_rawV1State_le_encode chainWireCore_le_encodeOpt
  encodeOpt_chain_le_chainWireCore chainFrom_wire_le Chain.addEpoch_wire_le Chain.recvKey_wire_le
  encodeState_length_eq validChainParams_of_chainFrom sendAfterStates_wire_le
  send_validState_length_le recv_validState_length_le optRaw_some optRaw_none
  Authenticator.rawAuth_intoPb_fromPb)
open LibsignalBinary.UntrustedSpecs.SpqrV1.SyncCodec (decodeState_spqrDeps_encodeState_pb)

private theorem tryFrom_error_of_head (codec : SignalMessageProtoCodec) (value : List (BitVec 8))
    (h : value = [] ∨ (value.headD 0) >>> 4 < preKyberVersion) :
    ∃ e, SignalMessage.tryFrom codec value = .error e := by
  unfold SignalMessage.tryFrom
  by_cases hlen : value.length < macLength + 1
  · simp only [hlen, ↓reduceIte]; exact ⟨_, rfl⟩
  · rcases h with rfl | hv
    · simp at hlen
    · simp only [hlen, ↓reduceIte, List.headD_eq_head?_getD] at hv ⊢
      simp only [hv, ↓reduceIte]; exact ⟨_, rfl⟩

private theorem wireWhisper_shr_lt : (wireWhisper : BitVec 8) >>> 4 < preKyberVersion := by
  unfold wireWhisper preKyberVersion; decide
private theorem wirePrekey_shr_lt : (wirePrekey : BitVec 8) >>> 4 < preKyberVersion := by
  unfold wirePrekey preKyberVersion; decide

private theorem params_receive_none_of_head {PQ PQC : Type} [Inhabited PQ] (P : Params PQ PQC)
    (g : GhostState PQ) (c : List (BitVec 8)) (rc : BitVec 256)
    (h : c = [] ∨ (c.headD 0) >>> 4 < preKyberVersion) : P.receive g c rc = none := by
  rcases tryFrom_error_of_head P.codec c h with ⟨e, he⟩; unfold Params.receive; rw [he]

theorem params_receive_nil {PQ PQC : Type} [Inhabited PQ] (P : Params PQ PQC)
    (g : GhostState PQ) (rc : BitVec 256) : P.receive g [] rc = none :=
  params_receive_none_of_head P g [] rc (Or.inl rfl)

theorem params_receive_wireWhisper_cons {PQ PQC : Type} [Inhabited PQ] (P : Params PQ PQC)
    (g : GhostState PQ) (rest : List (BitVec 8)) (rc : BitVec 256) :
    P.receive g (wireWhisper :: rest) rc = none :=
  params_receive_none_of_head P g _ rc (Or.inr wireWhisper_shr_lt)

theorem params_receive_wirePrekey_cons {PQ PQC : Type} [Inhabited PQ] (P : Params PQ PQC)
    (g : GhostState PQ) (rest : List (BitVec 8)) (rc : BitVec 256) :
    P.receive g (wirePrekey :: rest) rc = none :=
  params_receive_none_of_head P g _ rc (Or.inr wirePrekey_shr_lt)

section InjectR
open OracleComp OracleSpec
variable {Key St Msg Coins RCoins C : Type} [DecidableEq C] [SampleableType RCoins]

@[expose] def injectPost (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ)
    (cfg : SM.ConfigR St Msg C) (s : SM.GameState St Msg C) (P : Party) (c : C) (rc : RCoins) :
    Option (SM.RecvResult Msg) × SM.GameState St Msg C :=
  match sm.receive (s.st P) c rc with
  | none => (some .rejected, s)
  | some (st', t', i', m') =>
    if qep + 1 < t' then (some .rejected, s)
    else if s.trivial Δ ⟨P.other, t', i'⟩ then
      (some (.accepted t' i' (some m')), s.accept P st' ⟨P.other, t', i'⟩)
    else if cfg.base.injectFull t' then (some .rejected, { s with win := true })
    else (some .rejected, s)

theorem injectR_run [DecidableEq Msg] [SampleableType Coins]
    (sm : SMSchemeR Key St Msg Coins RCoins C) (Δ qep : ℕ) (cfg : SM.ConfigR St Msg C)
    (s : SM.GameState St Msg C) (P : Party) (c : C) :
    (SM.injectR sm Δ qep cfg ⟨P, c⟩).run s =
      if s.win || (s.inTransit P.other c).isSome || !(s.safeInj Δ) || !(cfg.injOK c) then
        pure (none, s)
      else ($ᵗ RCoins : ProbComp RCoins) >>= fun rc => pure (injectPost sm Δ qep cfg s P c rc) := by
  unfold SM.injectR; simp only [StateT.run_bind, StateT.run_get, pure_bind]
  split_ifs with h
  · simp
  · simp only [StateT.run_bind, StateT.run_monadLift, monadLift_self, bind_assoc, pure_bind]
    refine bind_congr fun rc => ?_; unfold injectPost
    rcases sm.receive (s.st P) c rc with _ | ⟨st', t', i', m'⟩
    · simp
    · simp only; split_ifs <;> simp

end InjectR

private theorem ratchetKeyOnCurve_of_head_lt {Pt : Type} [DecidableEq PublicKey]
    (codec : SignalMessageProtoCodec) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (t : BitVec 8) (rest : List (BitVec 8)) (ht : t >>> 4 < preKyberVersion) :
    Ratchet.LibsignalInst.ratchetKeyAdmissible codec decT encT (t :: rest) = true := by
  unfold Ratchet.LibsignalInst.ratchetKeyAdmissible
  split_ifs with hlen
  · rfl
  · have hpos : 0 < (t :: rest).length - 8 := by simp at hlen ⊢; omega
    obtain ⟨k, hk⟩ : ∃ k, (t :: rest).length - 8 = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hpos).symm⟩
    rw [hk]
    rcases tryFrom_error_of_head codec
        ((t :: rest).take (k + 1) ++ List.replicate macLength 0) (Or.inr (by simpa using ht)) with ⟨e, he⟩
    simp only [signalWireCodec, he]

theorem ratchetKeyOnCurve_wireWhisper_cons {Pt : Type} [DecidableEq PublicKey]
    (codec : SignalMessageProtoCodec) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (rest : List (BitVec 8)) :
    Ratchet.LibsignalInst.ratchetKeyAdmissible codec decT encT (wireWhisper :: rest) = true :=
  ratchetKeyOnCurve_of_head_lt codec decT encT _ rest wireWhisper_shr_lt

theorem ratchetKeyOnCurve_wirePrekey_cons {Pt : Type} [DecidableEq PublicKey]
    (codec : SignalMessageProtoCodec) (decT : PublicKey → Option Pt) (encT : Pt → PublicKey)
    (rest : List (BitVec 8)) :
    Ratchet.LibsignalInst.ratchetKeyAdmissible codec decT encT (wirePrekey :: rest) = true :=
  ratchetKeyOnCurve_of_head_lt codec decT encT _ rest wirePrekey_shr_lt

/-! ## One-step SPQR-V1 state growth bounds -/

section TightSpqrGrowth

open CryptoGames.LibsignalSession (ShaCompress)
open CryptoGames.HKDF (Salt)
open CryptoVerification.LibsignalSpqrV1
open CryptoVerification.SpqrV1.Top.StateSize

@[local simp] private theorem pure_bind_except {ε α β : Type} (x : α) (f : α → Except ε β) :
    (pure x >>= f) = f x := rfl
@[local simp] private theorem except_mapError_eq_ok_iff {ε ε' α : Type} {f : ε → ε'}
    {m : Except ε α} {a : α} : m.mapError f = .ok a ↔ m = .ok a := by cases m <;> simp [Except.mapError]
@[local simp] private theorem liftSpqrPanic_eq_ok {α : Type} {r : Except SpqrPanic α} {v : α} :
    liftSpqrPanic r = .ok v ↔ r = .ok v := by cases r <;> simp [liftSpqrPanic]
@[local simp] private theorem statesResult_ofPanic_eq_ok {ε α : Type} [ToStatesPanic ε]
    {r : Except ε α} {v : α} : StatesResult.ofPanic r = .ok v ↔ r = .ok v := by
  cases r <;> simp [StatesResult.ofPanic]

private theorem liftM_mapError_eq_ok {ε α : Type} {f : ε → SpqrPanic} {m : Except ε α} {v : α}
    (h : (liftM (m.mapError f) : Except StatesPanic α) = .ok v) : m = .ok v := by
  dsimp only [liftM, monadLift, MonadLift.monadLift] at h
  exact except_mapError_eq_ok_iff.mp (liftSpqrPanic_eq_ok.mp h)

private theorem poly_addChunk_ofPanic {dec dec' : PolyDecoder} {chunk : Chunk}
    (h : StatesResult.ofPanic (spqrPolyApi.add_chunk dec chunk) = .ok dec') :
    dec.addChunk chunk = .ok dec' := by
  unfold spqrPolyApi at h; dsimp only at h
  exact except_mapError_eq_ok_iff.mp (statesResult_ofPanic_eq_ok.mp h)

private theorem poly_decoderNew_ofPanic {lenBytes : Nat}
    {res : Except spqrPolyApi.EncodingError spqrPolyApi.PolyDecoder}
    (h : StatesResult.ofPanic (spqrPolyApi.decoder_new lenBytes) = .ok res) :
    PolyDecoder.new lenBytes = .ok res := by
  unfold spqrPolyApi at h; dsimp only at h
  exact except_mapError_eq_ok_iff.mp (statesResult_ofPanic_eq_ok.mp h)

theorem PolyEncoder.encodeBytes_raw_le_msg {msg : List (BitVec 8)} {enc : PolyEncoder}
    (h : PolyEncoder.encodeBytes msg = .ok (.ok enc)) :
    rawPolyEnc (protoPolyEncoderToPb enc.intoPb) ≤ msg.length + 352 := by
  have hflat : ∀ l : List GF16, (l.flatMap (fun g => u16ToBeBytes g.value)).length = 2 * l.length := by
    intro l; induction l with
    | nil => rfl
    | cons g gs ih =>
      simp only [List.flatMap_cons, List.length_append, ih, List.length_cons]
      have : (u16ToBeBytes g.value).length = 2 := rfl; omega
  have hmap : ∀ pts : List Point,
      ((pts.map (fun pt => pt.value.flatMap (fun g => u16ToBeBytes g.value))).map (fun b => b.length + 22)) =
        pts.map pointRaw := fun pts => by
    induction pts with | nil => rfl | cons pt ps ih => simp only [List.map_cons, ih, pointRaw, hflat]
  unfold PolyEncoder.encodeBytes PolyEncoder.encodeBytesBase at h; split at h
  · simp [Pure.pure, Except.pure] at h
  · split at h
    · simp [Pure.pure, Except.pure] at h
    · rcases hpts : PolyEncoder.distributeMsgChunks 0 msg (List.replicate NUM_POLYS { value := [] }) with e | pts
      · simp [hpts, Bind.bind, Except.bind] at h
      · simp only [hpts, Bind.bind, Except.bind, Pure.pure, Except.pure, Except.ok.injEq] at h; subst h
        have hsum := PolyEncoder.distributeMsgChunks_sum_le 0 msg (List.replicate NUM_POLYS { value := [] }) hpts
        have hinit : ((List.replicate NUM_POLYS ({ value := [] } : Point)).map pointRaw).sum = 352 := rfl
        simp only [PolyEncoder.intoPb, protoPolyEncoderToPb, rawPolyEnc, hmap, List.map_nil, List.sum_nil]; omega

theorem expectEncodeBytes_raw_le_msg {site : String} {msg : Bytes} {enc : PolyEncoder}
    (h : expectEncodeBytes spqrPolyApi site msg = .ok enc) :
    rawPolyEnc (protoPolyEncoderToPb enc.intoPb) ≤ msg.length + 352 := by
  unfold expectEncodeBytes spqrPolyApi at h
  rcases except_bind_eq_ok h with ⟨res, h1, h2⟩
  have h1' := liftM_mapError_eq_ok h1
  cases res with | error _ => contradiction | ok enc' => cases Except.ok.inj h2; exact PolyEncoder.encodeBytes_raw_le_msg h1'

private theorem encaps2_length {K : MlKem} {ek es ct2 : Bytes}
    (h : encaps2 K ek es = .ok ct2) : ct2.length = 128 := by
  unfold encaps2 at h; rcases except_bind_eq_ok h with ⟨_, _, h⟩; dsimp only [] at h
  split at h <;> try contradiction
  cases Except.ok.inj h; exact List.Vector.toList_length _

private theorem spqrAuthApi_macHdr_length {F : ShaCompress} {auth : Authenticator} {ep : Epoch}
    {hdr macB : Bytes}
    (h : (liftM ((spqrAuthApi F).mac_hdr auth ep hdr) : Except StatesPanic Bytes) = .ok macB) :
    macB.length = 32 := by
  unfold spqrAuthApi Authenticator.macHdr at h; dsimp only [liftM, monadLift, MonadLift.monadLift] at h
  rw [liftSpqrPanic_eq_ok] at h; split at h <;> [skip; contradiction]
  cases Except.ok.inj h; exact Authenticator.length_macHdrUnchecked F auth ep hdr

private theorem spqrAuthApi_macCt_length {F : ShaCompress} {auth : Authenticator} {ep : Epoch}
    {ct macB : Bytes}
    (h : (liftM ((spqrAuthApi F).mac_ct auth ep ct) : Except StatesPanic Bytes) = .ok macB) :
    macB.length = 32 := by
  unfold spqrAuthApi Authenticator.macCt at h; dsimp only [liftM, monadLift, MonadLift.monadLift] at h
  rw [liftSpqrPanic_eq_ok] at h; split at h <;> [skip; contradiction]
  cases Except.ok.inj h; exact Authenticator.length_macCtUnchecked F auth ep ct

@[local simp] private theorem spqrPolyApi_encoder_into_pb (enc : spqrPolyApi.PolyEncoder) :
    spqrPolyApi.encoder_into_pb enc = protoPolyEncoderToPb (PolyEncoder.intoPb enc) := rfl
@[local simp] private theorem spqrPolyApi_encoder_into_pb' (enc : PolyEncoder) :
    spqrPolyApi.encoder_into_pb enc = protoPolyEncoderToPb (PolyEncoder.intoPb enc) := rfl
@[local simp] private theorem spqrPolyApi_decoder_into_pb (dec : spqrPolyApi.PolyDecoder) :
    spqrPolyApi.decoder_into_pb dec = protoPolyDecoderToPb (PolyDecoder.intoPb dec) := rfl
@[local simp] private theorem spqrPolyApi_decoder_into_pb' (dec : PolyDecoder) :
    spqrPolyApi.decoder_into_pb dec = protoPolyDecoderToPb (PolyDecoder.intoPb dec) := rfl
@[local simp] private theorem spqrAuthApi_into_pb {F : ShaCompress}
    (a : (spqrAuthApi F).Authenticator) : (spqrAuthApi F).into_pb a = Authenticator.intoPb a := rfl
@[local simp] private theorem spqrAuthApi_into_pb' {F : ShaCompress} (a : Authenticator) :
    (spqrAuthApi F).into_pb a = Authenticator.intoPb a := rfl
@[local simp] private theorem spqrAuthApi_from_pb {F : ShaCompress} (pb : ProtoAuthenticator) :
    (spqrAuthApi F).from_pb pb = Authenticator.fromPb pb := rfl

attribute [local simp]
  States.into_pb Chunked.SendEk.KeysUnsampled.into_pb Chunked.SendEk.KeysSampled.into_pb
  Chunked.SendEk.HeaderSent.into_pb Chunked.SendEk.Ct1Received.into_pb
  Chunked.SendEk.EkSentCt1Received.into_pb Chunked.SendCt.NoHeaderReceived.into_pb
  Chunked.SendCt.HeaderReceived.into_pb Chunked.SendCt.Ct1Sampled.into_pb
  Chunked.SendCt.EkReceivedCt1Sampled.into_pb Chunked.SendCt.Ct1Acknowledged.into_pb
  Chunked.SendCt.Ct2Sampled.into_pb
  Unchunked.SendEk.KeysUnsampled.into_pb Unchunked.SendEk.HeaderSent.into_pb
  Unchunked.SendEk.EkSent.into_pb Unchunked.SendEk.EkSentCt1Received.into_pb
  Unchunked.SendCt.NoHeaderReceived.into_pb Unchunked.SendCt.HeaderReceived.into_pb
  Unchunked.SendCt.Ct1Sent.into_pb Unchunked.SendCt.Ct1SentEkReceived.into_pb
  Unchunked.SendCt.Ct2Sent.into_pb
  rawV1State rawInnerState rawChKeysUnsampled rawChKeysSampled
  rawChHeaderSent rawChCt1Received rawChEkSentCt1Received rawChNoHeaderReceived rawChHeaderReceived
  rawChCt1Sampled rawChEkReceivedCt1Sampled rawChCt1Acknowledged rawChCt2Sampled
  rawUcKeysUnsampled rawUcHeaderSent rawUcEkSent rawUcEkSentCt1Received
  rawUcNoHeaderReceived rawUcHeaderReceived rawUcCt1Sent rawUcCt1SentEkReceived rawUcCt2Sent
  Option.map optRaw_none optRaw_some Authenticator.rawAuth_intoPb_fromPb

private theorem nextChunk_raw_le_of_liftM {enc enc1 : PolyEncoder} {chunk : Chunk}
    (h : (liftM (spqrPolyApi.next_chunk enc) : Except StatesPanic (spqrPolyApi.PolyEncoder × spqrPolyApi.Chunk)) = .ok (enc1, chunk)) :
    rawPolyEnc (protoPolyEncoderToPb enc1.intoPb) ≤ rawPolyEnc (protoPolyEncoderToPb enc.intoPb) :=
  PolyEncoder.nextChunk_raw_le _ (liftM_mapError_eq_ok h)

private theorem send_nextChunk_raw_le {α β : Type} {enc : PolyEncoder}
    {f : PolyEncoder × Chunk → Except StatesPanic α} {g : α → Except StatesError β} {v : β}
    (h : (StatesResult.ofPanic (liftM (spqrPolyApi.next_chunk enc) >>= f) >>= g) = .ok v) :
    ∃ enc1 ch a, rawPolyEnc (protoPolyEncoderToPb enc1.intoPb) ≤ rawPolyEnc (protoPolyEncoderToPb enc.intoPb) ∧
      f (enc1, ch) = .ok a ∧ g a = .ok v := by
  rcases except_bind_eq_ok h with ⟨a, h1, h2⟩
  rw [statesResult_ofPanic_eq_ok] at h1
  rcases except_bind_eq_ok h1 with ⟨⟨enc1, ch⟩, hnext, hf⟩
  exact ⟨enc1, ch, a, nextChunk_raw_le_of_liftM hnext, hf, h2⟩

private theorem States.send_raw_le_tight {F : ShaCompress} {K : MlKem}
    {self : States spqrPolyApi (spqrAuthApi F)} {tape tape' : Bytes}
    {sendOut : V1Send spqrPolyApi (spqrAuthApi F)}
    (hpts : StatesPtsNeededBound self) (h : self.send K tape = .ok (sendOut, tape')) :
    rawV1State sendOut.state.into_pb ≤ rawV1State self.into_pb + 4960 ∧
      StatesPtsNeededBound sendOut.state := by
  refine ⟨?_, (States.send_raw_le hpts h).2⟩
  unfold States.send at h; cases self with
  | keysUnsampled state =>
    dsimp only [] at h; rcases except_bind_eq_ok h with ⟨⟨state', chunk, tape1⟩, h1, h2⟩
    rw [statesResult_ofPanic_eq_ok] at h1; cases (Prod.mk.inj (Except.ok.inj h2)).1
    unfold Chunked.SendEk.KeysUnsampled.send_hdr_chunk Unchunked.SendEk.KeysUnsampled.send_header at h1
    dsimp only [] at h1; rcases except_bind_eq_ok h1 with ⟨⟨uc, toSend, mac, tape2⟩, huc, h1b⟩
    rcases except_bind_eq_ok huc with ⟨⟨keys, tape3⟩, hgen, huc2⟩
    rcases except_bind_eq_ok huc2 with ⟨mac', hmac', huc3⟩
    have huc_inj := Prod.mk.inj (Except.ok.inj huc3)
    have huc_eq := huc_inj.1; have htoSend_eq : toSend = keys.hdr := (Prod.mk.inj huc_inj.2).1.symm
    have hmac_eq : mac = mac' := (Prod.mk.inj (Prod.mk.inj huc_inj.2).2).1.symm; subst huc_eq htoSend_eq hmac_eq
    rcases except_bind_eq_ok h1b with ⟨enc0, henc0, h1c⟩
    rcases except_bind_eq_ok h1c with ⟨⟨enc1, chunk1⟩, hnext, h1d⟩
    cases (Prod.mk.inj (Except.ok.inj h1d)).1; rcases generate_lengths hgen with ⟨hek, hdk, hhdr⟩
    have henc0_le := expectEncodeBytes_raw_le_msg henc0
    rw [List.length_append, hhdr, spqrAuthApi_macHdr_length hmac'] at henc0_le
    have hnext_le := nextChunk_raw_le_of_liftM hnext; simp [hek, hdk]; omega
  | headerReceived state =>
    dsimp only [] at h; rcases except_bind_eq_ok h with ⟨⟨state', chunk, sec, tape1⟩, h1, h2⟩
    rw [statesResult_ofPanic_eq_ok] at h1; cases (Prod.mk.inj (Except.ok.inj h2)).1
    unfold Chunked.SendCt.HeaderReceived.send_ct1_chunk Unchunked.SendCt.HeaderReceived.send_ct1 at h1
    dsimp only [] at h1; rcases except_bind_eq_ok h1 with ⟨⟨uc, ct1, sec1, tape2⟩, huc, h1b⟩
    rcases except_bind_eq_ok huc with ⟨⟨⟨ct1', es, ss⟩, tape3⟩, henc1, huc2⟩
    rcases except_bind_eq_ok huc2 with ⟨secret, _, huc3⟩
    rcases except_bind_eq_ok huc3 with ⟨auth, hauth, huc4⟩; unfold spqrAuthApi at hauth
    dsimp only [liftM, monadLift, MonadLift.monadLift, liftSpqrPanic] at hauth
    cases Except.ok.inj hauth; have huc_inj := Prod.mk.inj (Except.ok.inj huc4)
    have huc_eq := huc_inj.1; have hct1_eq := (Prod.mk.inj huc_inj.2).1; subst huc_eq hct1_eq
    rcases except_bind_eq_ok h1b with ⟨enc0, henc0, h1c⟩
    rcases except_bind_eq_ok h1c with ⟨⟨enc1, chunk1⟩, hnext, h1d⟩
    cases (Prod.mk.inj (Except.ok.inj h1d)).1; rcases encaps1_lengths henc1 with ⟨hct1_len, hes_len, _⟩
    have hauth_le := Authenticator.update_rawAuth_le F state.uc.auth state.uc.epoch secret
    have henc0_le := expectEncodeBytes_raw_le_msg henc0; rw [hct1_len] at henc0_le
    have hnext_le := nextChunk_raw_le_of_liftM hnext; simp [hct1_len, hes_len]; omega
  | ekSentCt1Received state | noHeaderReceived state | ct1Acknowledged state =>
    dsimp only [] at h; cases (Prod.mk.inj (Except.ok.inj h)).1; exact Nat.le_add_right _ _
  | keysSampled state =>
    dsimp only [] at h; unfold Chunked.SendEk.KeysSampled.send_hdr_chunk at h
    rcases send_nextChunk_raw_le h with ⟨enc1, _, _, hle, hf, hg⟩
    cases Except.ok.inj hf; cases (Prod.mk.inj (Except.ok.inj hg)).1; simp; omega
  | headerSent state =>
    dsimp only [] at h; unfold Chunked.SendEk.HeaderSent.send_ek_chunk at h
    rcases send_nextChunk_raw_le h with ⟨enc1, _, _, hle, hf, hg⟩
    cases Except.ok.inj hf; cases (Prod.mk.inj (Except.ok.inj hg)).1; simp; omega
  | ct1Received state =>
    dsimp only [] at h; unfold Chunked.SendEk.Ct1Received.send_ek_chunk at h
    rcases send_nextChunk_raw_le h with ⟨enc1, _, _, hle, hf, hg⟩
    cases Except.ok.inj hf; cases (Prod.mk.inj (Except.ok.inj hg)).1; simp; omega
  | ct1Sampled state =>
    dsimp only [] at h; unfold Chunked.SendCt.Ct1Sampled.send_ct1_chunk at h
    rcases send_nextChunk_raw_le h with ⟨enc1, _, _, hle, hf, hg⟩
    cases Except.ok.inj hf; cases (Prod.mk.inj (Except.ok.inj hg)).1; simp; omega
  | ekReceivedCt1Sampled state =>
    dsimp only [] at h; unfold Chunked.SendCt.EkReceivedCt1Sampled.send_ct1_chunk at h
    rcases send_nextChunk_raw_le h with ⟨enc1, _, _, hle, hf, hg⟩
    cases Except.ok.inj hf; cases (Prod.mk.inj (Except.ok.inj hg)).1; simp; omega
  | ct2Sampled state =>
    dsimp only [] at h; unfold Chunked.SendCt.Ct2Sampled.send_ct2_chunk at h
    rcases send_nextChunk_raw_le h with ⟨enc1, _, _, hle, hf, hg⟩
    cases Except.ok.inj hf; cases (Prod.mk.inj (Except.ok.inj hg)).1; simp; omega

private theorem send_ct2_encode_raw_le_tight {F : ShaCompress} {K : MlKem}
    {uc : Unchunked.SendCt.Ct1SentEkReceived (spqrAuthApi F)}
    {uc2 : Unchunked.SendCt.Ct2Sent (spqrAuthApi F)}
    {ct2 macB : Bytes} {sendingCt2 : PolyEncoder}
    (hct2 : uc.send_ct2 K = .ok (uc2, ct2, macB))
    (henc2 : expectEncodeBytes spqrPolyApi "v1/chunked/send_ct.rs:162" (ct2 ++ macB) = .ok sendingCt2) :
    uc2 = { epoch := uc.epoch, auth := uc.auth } ∧
      rawPolyEnc (protoPolyEncoderToPb sendingCt2.intoPb) ≤ 512 := by
  unfold Unchunked.SendCt.Ct1SentEkReceived.send_ct2 at hct2; dsimp only [] at hct2
  rcases except_bind_eq_ok hct2 with ⟨ct2', hcap, hct2b⟩
  rcases except_bind_eq_ok hct2b with ⟨mac', hmac, hct2c⟩
  have hinj := Except.ok.inj hct2c
  have huc2 : uc2 = { epoch := uc.epoch, auth := uc.auth } := (Prod.mk.inj hinj).1.symm
  have hct2_eq : ct2 = ct2' := (Prod.mk.inj (Prod.mk.inj hinj).2).1.symm
  have hmac_eq : macB = mac' := (Prod.mk.inj (Prod.mk.inj hinj).2).2.symm; subst huc2 hct2_eq hmac_eq
  have henc := expectEncodeBytes_raw_le_msg henc2
  rw [List.length_append, encaps2_length hcap, spqrAuthApi_macCt_length hmac] at henc; exact ⟨rfl, by omega⟩

private theorem recv_ek_ct1Sent_ok {F : ShaCompress} {K : MlKem}
    {uc0 : Unchunked.SendCt.Ct1Sent (spqrAuthApi F)} {ep : Epoch}
    {decoded : Bytes} {uc : Unchunked.SendCt.Ct1SentEkReceived (spqrAuthApi F)}
    (huc : uc0.recv_ek K ep decoded = .ok uc) :
    uc = { epoch := uc0.epoch, auth := uc0.auth, es := uc0.es, ek := decoded, ct1 := uc0.ct1 } ∧
      decoded.length = 1152 := by
  unfold Unchunked.SendCt.Ct1Sent.recv_ek at huc; split at huc <;> [contradiction; skip]
  split at huc <;> [skip; contradiction]; rename_i hmatch; cases Except.ok.inj huc
  exact ⟨rfl, ek_matches_header_length hmatch⟩

private theorem recv_headerSent_raw_le {F : ShaCompress} {K : MlKem}
    {state : Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F)}
    {msg : Message spqrPolyApi} {recvOut : V1Recv spqrPolyApi (spqrAuthApi F)}
    (hpts : StatesPtsNeededBound (.headerSent state))
    (h : (States.headerSent state).recv K msg = .ok recvOut) :
    rawV1State recvOut.state.into_pb ≤ rawV1State (States.headerSent state).into_pb + 4960 := by
  unfold States.recv at h; dsimp only [] at h
  split at h <;> [contradiction; skip]
  split at h; · (cases Except.ok.inj h; exact Nat.le_add_right _ _)
  split at h
  · rcases except_bind_eq_ok h with ⟨res, h1, h2⟩; rw [statesResult_ofPanic_eq_ok] at h1
    unfold Chunked.SendEk.HeaderSent.recv_ct1_chunk at h1; split at h1 <;> [contradiction; skip]
    rcases except_bind_eq_ok h1 with ⟨dec1, hadd, h1b⟩
    rcases except_bind_eq_ok h1b with ⟨decoded?, hmsg, h1c⟩
    have hadd' := liftM_mapError_eq_ok hadd; have hmsg' := liftM_mapError_eq_ok hmsg
    have hadd_le := PolyDecoder.addChunk_raw_le hadd'
    have hadd_pts := PolyDecoder.addChunk_ptsNeeded hadd'
    cases decoded? with
    | none => cases Except.ok.inj h1c; cases Except.ok.inj h2; simp; omega
    | some decoded =>
      rcases except_bind_eq_ok h1c with ⟨uc, huc, h1d⟩; cases Except.ok.inj h1d; cases Except.ok.inj h2
      unfold Unchunked.SendEk.EkSent.recv_ct1 at huc; split at huc <;> [contradiction; skip]
      cases Except.ok.inj huc; have hdec_len := PolyDecoder.decodedMessage_length hmsg'
      simp only [StatesPtsNeededBound] at hpts; simp [hdec_len, hadd_pts]; omega
  · cases Except.ok.inj h; exact Nat.le_add_right _ _

private theorem recv_ekSentCt1Received_raw_le {F : ShaCompress} {K : MlKem}
    {state : Chunked.SendEk.EkSentCt1Received spqrPolyApi (spqrAuthApi F)}
    {msg : Message spqrPolyApi} {recvOut : V1Recv spqrPolyApi (spqrAuthApi F)}
    (h : (States.ekSentCt1Received state).recv K msg = .ok recvOut) :
    rawV1State recvOut.state.into_pb ≤ rawV1State (States.ekSentCt1Received state).into_pb + 4960 := by
  unfold States.recv at h; dsimp only [] at h
  split at h <;> [contradiction; skip]
  split at h; · (cases Except.ok.inj h; exact Nat.le_add_right _ _)
  split at h
  · rcases except_bind_eq_ok h with ⟨res, h1, h2⟩
    unfold Chunked.SendEk.EkSentCt1Received.recv_ct2_chunk at h1; dsimp only [] at h1
    split at h1 <;> [contradiction; skip]
    rcases except_bind_eq_ok h1 with ⟨dec1, hadd, h1b⟩
    rcases except_bind_eq_ok h1b with ⟨decoded?, _, h1c⟩
    have hadd_le := PolyDecoder.addChunk_raw_le (poly_addChunk_ofPanic hadd)
    cases decoded? with
    | none => cases Except.ok.inj h1c; cases Except.ok.inj h2; simp; omega
    | some ct2Full =>
      dsimp only [] at h1c; split at h1c <;> [contradiction; skip]
      rcases except_bind_eq_ok h1c with ⟨⟨uc, sec⟩, huc, h1d⟩
      rcases except_bind_eq_ok h1d with ⟨receivingHdr, hdec0, h1e⟩
      rw [statesResult_ofPanic_eq_ok] at hdec0; cases Except.ok.inj h1e; cases Except.ok.inj h2
      unfold Unchunked.SendEk.EkSentCt1Received.recv_ct2 at huc; dsimp only [] at huc
      rcases except_bind_eq_ok huc with ⟨ss0, _, huc1⟩
      rcases except_bind_eq_ok huc1 with ⟨ss, _, huc2⟩
      rcases except_bind_eq_ok huc2 with ⟨auth, hauth, huc3⟩
      rcases except_bind_eq_ok huc3 with ⟨verifyRes, _, huc4⟩
      unfold spqrAuthApi at hauth; dsimp only [StatesResult.ofPanic] at hauth
      cases Except.ok.inj hauth; cases verifyRes with
      | error _ => contradiction
      | ok u =>
        cases u; dsimp only [] at huc4; split at huc4 <;> [contradiction; skip]
        cases (Prod.mk.inj (Except.ok.inj huc4)).1
        have hauth_le := Authenticator.update_rawAuth_le F state.uc.auth state.uc.epoch ss
        have hdec0_le := (expectDecoderNew_raw_le hdec0).1; simp; omega
  · cases Except.ok.inj h; exact Nat.le_add_right _ _

private theorem recv_noHeaderReceived_raw_le {F : ShaCompress} {K : MlKem}
    {state : Chunked.SendCt.NoHeaderReceived spqrPolyApi (spqrAuthApi F)}
    {msg : Message spqrPolyApi} {recvOut : V1Recv spqrPolyApi (spqrAuthApi F)}
    (h : (States.noHeaderReceived state).recv K msg = .ok recvOut) :
    rawV1State recvOut.state.into_pb ≤ rawV1State (States.noHeaderReceived state).into_pb + 4960 := by
  unfold States.recv at h; dsimp only [] at h
  split at h <;> [contradiction; skip]
  split at h; · (cases Except.ok.inj h; exact Nat.le_add_right _ _)
  split at h
  · rcases except_bind_eq_ok h with ⟨res, h1, h2⟩
    unfold Chunked.SendCt.NoHeaderReceived.recv_hdr_chunk at h1; dsimp only [] at h1
    split at h1 <;> [contradiction; skip]
    rcases except_bind_eq_ok h1 with ⟨dec1, hadd, h1b⟩
    rcases except_bind_eq_ok h1b with ⟨decoded?, _, h1c⟩
    have hadd_le := PolyDecoder.addChunk_raw_le (poly_addChunk_ofPanic hadd)
    cases decoded? with
    | none => cases Except.ok.inj h1c; cases Except.ok.inj h2; simp; omega
    | some hdrFull =>
      dsimp only [] at h1c; split at h1c <;> [contradiction; skip]
      rcases except_bind_eq_ok h1c with ⟨receivingEkRes, hek0, h1d⟩
      rcases except_bind_eq_ok h1d with ⟨uc, huc, h1e⟩
      have hek0' := poly_decoderNew_ofPanic hek0
      cases receivingEkRes with
      | error _ => contradiction
      | ok receivingEk =>
        cases Except.ok.inj h1e; cases Except.ok.inj h2
        unfold Unchunked.SendCt.NoHeaderReceived.recv_header at huc; split at huc <;> [contradiction; skip]
        rcases except_bind_eq_ok huc with ⟨verifyRes, _, huc2⟩
        cases verifyRes with
        | error _ => contradiction
        | ok u => cases u; cases Except.ok.inj huc2; have hek_le := PolyDecoder.new_raw_le hek0'; simp [HEADER_SIZE]; omega
  · cases Except.ok.inj h; exact Nat.le_add_right _ _

private theorem recv_ct1Sampled_raw_le {F : ShaCompress} {K : MlKem}
    {state : Chunked.SendCt.Ct1Sampled spqrPolyApi (spqrAuthApi F)}
    {msg : Message spqrPolyApi} {recvOut : V1Recv spqrPolyApi (spqrAuthApi F)}
    (h : (States.ct1Sampled state).recv K msg = .ok recvOut) :
    rawV1State recvOut.state.into_pb ≤ rawV1State (States.ct1Sampled state).into_pb + 4960 := by
  unfold States.recv at h; dsimp only [] at h
  split at h <;> [contradiction; skip]
  split at h; · (cases Except.ok.inj h; exact Nat.le_add_right _ _)
  split at h; · (cases Except.ok.inj h; exact Nat.le_add_right _ _)
  rcases except_bind_eq_ok h with ⟨res, h1, h2⟩
  unfold Chunked.SendCt.Ct1Sampled.recv_ek_chunk at h1; dsimp only [] at h1
  rcases except_bind_eq_ok h1 with ⟨receivingEk, hadd, h1b⟩
  rcases except_bind_eq_ok h1b with ⟨decoded?, _, h1c⟩
  have hadd_le := PolyDecoder.addChunk_raw_le (poly_addChunk_ofPanic hadd)
  cases decoded? with
  | none => dsimp only [] at h1c; split at h1c <;> (cases Except.ok.inj h1c; cases Except.ok.inj h2; simp; omega)
  | some decoded =>
    dsimp only [] at h1c; rcases except_bind_eq_ok h1c with ⟨uc, huc, h1d⟩
    obtain ⟨rfl, hek_len⟩ := recv_ek_ct1Sent_ok huc
    split at h1d
    · rcases except_bind_eq_ok h1d with ⟨⟨uc2, ct2, mac⟩, hct2, h1e⟩
      rcases except_bind_eq_ok h1e with ⟨sendingCt2, henc2, h1f⟩; rw [statesResult_ofPanic_eq_ok] at hct2 henc2
      cases Except.ok.inj h1f; cases Except.ok.inj h2
      obtain ⟨rfl, henc2_le⟩ := send_ct2_encode_raw_le_tight hct2 henc2; simp; omega
    · cases Except.ok.inj h1d; cases Except.ok.inj h2; simp [hek_len]; omega

private theorem States.recv_raw_le_tight {F : ShaCompress} {K : MlKem}
    {self : States spqrPolyApi (spqrAuthApi F)} {msg : Message spqrPolyApi}
    {recvOut : V1Recv spqrPolyApi (spqrAuthApi F)}
    (hpts : StatesPtsNeededBound self) (h : self.recv K msg = .ok recvOut) :
    rawV1State recvOut.state.into_pb ≤ rawV1State self.into_pb + 4960 ∧
      StatesPtsNeededBound recvOut.state := by
  refine ⟨?_, (States.recv_raw_le hpts h).2⟩
  cases self with
  | headerSent state => exact recv_headerSent_raw_le hpts h
  | ekSentCt1Received state => exact recv_ekSentCt1Received_raw_le h
  | noHeaderReceived state => exact recv_noHeaderReceived_raw_le h
  | ct1Sampled state => exact recv_ct1Sampled_raw_le h
  | keysUnsampled state | headerReceived state =>
    unfold States.recv at h; dsimp only [] at h; split at h <;> [contradiction; skip]
    cases Except.ok.inj h; exact Nat.le_add_right _ _
  | keysSampled state =>
    unfold States.recv at h; dsimp only [] at h; split at h <;> [contradiction; skip]
    split at h; · (cases Except.ok.inj h; exact Nat.le_add_right _ _)
    split at h
    · rcases except_bind_eq_ok h with ⟨s', h1, h2⟩; rw [statesResult_ofPanic_eq_ok] at h1; cases Except.ok.inj h2
      unfold Chunked.SendEk.KeysSampled.recv_ct1_chunk at h1; dsimp only [] at h1; split at h1 <;> [contradiction; skip]
      rcases except_bind_eq_ok h1 with ⟨dec0, hdec0, h1b⟩
      rcases except_bind_eq_ok h1b with ⟨dec1, hadd, h1c⟩
      rcases except_bind_eq_ok h1c with ⟨enc0, henc0, h1d⟩; cases Except.ok.inj h1d
      have hdec0_le := (expectDecoderNew_raw_le hdec0).1
      have hadd_le := PolyDecoder.addChunk_raw_le (liftM_mapError_eq_ok hadd)
      have henc0_le := expectEncodeBytes_raw_le_msg henc0
      simp [Unchunked.SendEk.HeaderSent.send_ek] at henc0_le ⊢; omega
    · cases Except.ok.inj h; exact Nat.le_add_right _ _
  | ct1Received state =>
    unfold States.recv at h; dsimp only [] at h; split at h <;> [contradiction; skip]
    split at h; · (cases Except.ok.inj h; exact Nat.le_add_right _ _)
    split at h
    · rcases except_bind_eq_ok h with ⟨s', h1, h2⟩; rw [statesResult_ofPanic_eq_ok] at h1; cases Except.ok.inj h2
      unfold Chunked.SendEk.Ct1Received.recv_ct2_chunk at h1; split at h1 <;> [contradiction; skip]
      rcases except_bind_eq_ok h1 with ⟨dec0, hdec0, h1b⟩
      rcases except_bind_eq_ok h1b with ⟨dec1, hadd, h1c⟩
      cases Except.ok.inj h1c; have hdec0_le := (expectDecoderNew_raw_le hdec0).1
      have hadd_le := PolyDecoder.addChunk_raw_le (liftM_mapError_eq_ok hadd); simp; omega
    · cases Except.ok.inj h; exact Nat.le_add_right _ _
  | ekReceivedCt1Sampled state =>
    unfold States.recv at h; dsimp only [] at h; split at h <;> [contradiction; skip]
    split at h; · (cases Except.ok.inj h; exact Nat.le_add_right _ _)
    have hisAck : ∀ b : Bool, (if b = true then do
        let s' ← StatesResult.ofPanic (state.recv_ct1_ack K msg.epoch)
        Except.ok ({ state := States.ct2Sampled s', key := none } : V1Recv spqrPolyApi (spqrAuthApi F))
      else Except.ok { state := States.ekReceivedCt1Sampled state, key := none }) = .ok recvOut →
      rawV1State recvOut.state.into_pb ≤ rawV1State (States.ekReceivedCt1Sampled state).into_pb + 4960 := by
      intro b hb; cases b
      · cases Except.ok.inj hb; exact Nat.le_add_right _ _
      · simp only [ite_true] at hb; rcases except_bind_eq_ok hb with ⟨s', h1, h2⟩
        rw [statesResult_ofPanic_eq_ok] at h1; cases Except.ok.inj h2
        unfold Chunked.SendCt.EkReceivedCt1Sampled.recv_ct1_ack at h1; dsimp only [] at h1
        split at h1 <;> [contradiction; skip]
        rcases except_bind_eq_ok h1 with ⟨⟨uc2, ct2, mac⟩, hct2, h1b⟩
        rcases except_bind_eq_ok h1b with ⟨sendingCt2, henc2, h1c⟩; cases Except.ok.inj h1c
        obtain ⟨rfl, henc2_le⟩ := send_ct2_encode_raw_le_tight hct2 henc2; simp; omega
    exact hisAck _ h
  | ct1Acknowledged state =>
    unfold States.recv at h; dsimp only [] at h; split at h <;> [contradiction; skip]
    split at h; · (cases Except.ok.inj h; exact Nat.le_add_right _ _)
    split at h; · (cases Except.ok.inj h; exact Nat.le_add_right _ _)
    rcases except_bind_eq_ok h with ⟨res, h1, h2⟩
    unfold Chunked.SendCt.Ct1Acknowledged.recv_ek_chunk at h1; dsimp only [] at h1
    rcases except_bind_eq_ok h1 with ⟨receivingEk, hadd, h1b⟩
    rcases except_bind_eq_ok h1b with ⟨decoded?, _, h1c⟩
    have hadd_le := PolyDecoder.addChunk_raw_le (poly_addChunk_ofPanic hadd)
    cases decoded? with
    | none => cases Except.ok.inj h1c; cases Except.ok.inj h2; simp; omega
    | some decoded =>
      dsimp only [] at h1c; rcases except_bind_eq_ok h1c with ⟨uc, huc, h1d⟩
      rcases except_bind_eq_ok h1d with ⟨⟨uc2, ct2, mac⟩, hct2, h1e⟩
      rcases except_bind_eq_ok h1e with ⟨sendingCt2, henc2, h1f⟩; rw [statesResult_ofPanic_eq_ok] at hct2 henc2
      cases Except.ok.inj h1f; cases Except.ok.inj h2
      obtain ⟨rfl, _⟩ := recv_ek_ct1Sent_ok huc
      obtain ⟨rfl, henc2_le⟩ := send_ct2_encode_raw_le_tight hct2 henc2; simp; omega
  | ct2Sampled state =>
    unfold States.recv at h; dsimp only [] at h; split at h
    · split at h <;> [skip; contradiction]; rcases except_bind_eq_ok h with ⟨s', h1, h2⟩
      rw [statesResult_ofPanic_eq_ok] at h1; cases Except.ok.inj h2
      unfold Chunked.SendCt.Ct2Sampled.recv_next_epoch Unchunked.SendCt.Ct2Sent.recv_next_epoch at h1
      dsimp only [] at h1; rcases except_bind_eq_ok h1 with ⟨uc, huc, h1b⟩; cases Except.ok.inj h1b
      split at huc <;> [contradiction; skip]; split at huc <;> [contradiction; skip]
      cases Except.ok.inj huc; simp; omega
    · cases Except.ok.inj h; exact Nat.le_add_right _ _

private theorem statesFromPb_eq_ok {F : ShaCompress} {K : MlKem} {pb : V1State}
    {st0 : States spqrPolyApi (spqrAuthApi F)}
    (h : (spqrDeps F K).statesFromPb pb = .ok st0) :
    States.from_pb spqrPolyApi (spqrAuthApi F) pb = .ok st0 ∧
      rawV1State st0.into_pb ≤ rawV1State pb ∧ StatesPtsNeededBound st0 := by
  unfold spqrDeps liftStatesResult at h; dsimp only [] at h
  cases hs0 : States.from_pb spqrPolyApi (spqrAuthApi F) pb with
  | error e => rw [hs0] at h; cases e <;> contradiction
  | ok st =>
    rw [hs0] at h; cases Except.ok.inj h
    exact ⟨rfl, States.from_pb_raw_le hs0⟩

private theorem send_validState_length_le_tight (F : ShaCompress) (K : MlKem) (hkdf : HkdfFn)
    (s : SerializedState) (rng : Bytes) (out : Send)
    (hval : ValidState s) (hlen : s.length < 2 ^ 64)
    (hsend : (send (spqrDeps F K) hkdf s rng).1 = .ok out) :
    ValidState out.state ∧ out.state.length ≤ s.length + 8000 := by
  refine ⟨(send_validState_length_le F K hkdf s rng out hval hlen hsend).1, ?_⟩
  obtain ⟨st, rfl, hst_val⟩ := LibsignalBinary.UntrustedSpecs.SpqrV1.StateSize.ValidState.exists_encodeState hval
  unfold send at hsend; rw [decodeState_spqrDeps_encodeState_pb F K st hlen] at hsend; dsimp only [] at hsend
  cases hinner : (pqRatchetStateToPb st).inner with
  | none => rw [hinner] at hsend; cases Except.ok.inj hsend; simp
  | some pb =>
    have hst_inner : st.inner = some (.v1 pb) := by
      cases hin : st.inner with
      | none => simp [pqRatchetStateToPb, hin] at hinner
      | some i => cases i with | v1 v => simp [pqRatchetStateToPb, hin] at hinner; subst hinner; rfl
    rw [hinner] at hsend; dsimp only [] at hsend
    cases hfrom : (spqrDeps F K).statesFromPb pb with
    | error _ => rw [hfrom] at hsend; contradiction
    | ok st0 =>
      rw [hfrom] at hsend; dsimp only [] at hsend
      obtain ⟨hs0, hst0_raw, hst0_pts⟩ := statesFromPb_eq_ok hfrom
      have hpb_enc := States.from_pb_rawV1State_le_encode hs0
      cases hsend_st : ((spqrDeps F K).statesSend st0 rng).1 with
      | error _ => rw [hsend_st] at hsend; contradiction
      | ok val =>
        rcases val with ⟨msg, key, st1⟩; rw [hsend_st] at hsend; dsimp only [] at hsend
        unfold spqrDeps at hsend_st; dsimp only [] at hsend_st
        cases hsend0 : st0.send K rng with
        | error se => rw [hsend0] at hsend_st; cases se <;> contradiction
        | ok p =>
          rcases p with ⟨sOut, tape'⟩; rw [hsend0] at hsend_st
          cases (Prod.mk.inj (Prod.mk.inj (Except.ok.inj hsend_st)).2).2
          have hst1_raw := (States.send_raw_le_tight hst0_pts hsend0).1
          rcases sendAfterStates_wire_le hst_val hsend with ⟨chainPb, hch_le, _, hout_eq⟩
          rw [hout_eq, encodeState_length_eq, encodeState_length_eq st]
          have hch_low := chainWireCore_le_encodeOpt st.chain
          have hch_up := encodeOpt_chain_le_chainWireCore chainPb
          have hin_up := pqInner_encode_length_le (.v1 sOut.state.into_pb)
          simp only [pbToPqRatchetState, Option.map, hst_inner, PqRatchetState.Inner.encode, rawPqInner] at hin_up ⊢; omega

private theorem if_error_eq_ok {ε α : Type} {c : Prop} [Decidable c] {e : ε} {rest : Except ε α}
    {v : α} (h : (if c then Except.error e else rest) = .ok v) : rest = .ok v := by
  by_cases hc : c <;> simp [hc] at h; exact h

private theorem if_eq_ok_cases {ε α : Type} {c : Prop} [Decidable c] {t f : Except ε α} {v : α}
    (h : (if c then t else f) = .ok v) : t = .ok v ∨ f = .ok v := by
  by_cases hc : c <;> simp [hc] at h <;> [exact Or.inl h; exact Or.inr h]

private theorem if_pure_bind_eq_ok {ε α β : Type} {c : Prop} [Decidable c]
    {a : α} {K : α → Except ε β} {f : Except ε β} {v : β}
    (h : (if c then (Pure.pure a >>= K) else f) = .ok v) (P : α → Prop) (ha : P a)
    (hf : f = .ok v → ∃ a', P a' ∧ K a' = .ok v) : ∃ a', P a' ∧ K a' = .ok v := by
  rcases if_eq_ok_cases h with h1 | h1
  · rw [pure_bind_except] at h1; exact ⟨a, ha, h1⟩
  · exact hf h1

private theorem recv_tail_length_le (F : ShaCompress) (K : MlKem) (hkdf : HkdfFn)
    (st : PqRatchetState) (ep : Epoch) (idx : BitVec 32) (out : Recv)
    {statePb : PqRatchetStatePB V1State} {pb : V1State} {rOut : V1Recv spqrPolyApi (spqrAuthApi F)}
    {chain0 chain1 : Chain}
    (hch_pb : optRaw chainWireCore statePb.chain ≤ optRaw chainWireCore st.chain + 294)
    (hpb_le : rawV1State pb ≤ (match st.inner with | none => 0 | some i => (PqRatchetState.Inner.encode i).length) + 704)
    (hst0_raw : rawV1State rOut.state.into_pb ≤ rawV1State pb + 4960 + 256)
    (hc0_le : chainWireCore chain0.intoPb ≤ optRaw chainWireCore statePb.chain + 294)
    (hc1_le : chainWireCore chain1.intoPb ≤ chainWireCore chain0.intoPb + 294)
    (hc1_val : ValidChainParams chain1.params)
    (h8 : (do
      let __x_1 ← SpqrApiResult.ofChainResult (Chain.recvKey hkdf chain1 (ep - 1#64) idx)
      Except.ok ({
        state := (spqrDeps F K).encodeState {
          inner := some ((spqrDeps F K).statesIntoPb rOut.state),
          versionNegotiation := none, chain := some __x_1.1.intoPb },
        key := if List.isEmpty __x_1.2 = true then none else some __x_1.2 } : Recv)) = .ok out) :
    out.state.length ≤ (Proto.encodeState st).length + 80000 := by
  rcases except_bind_eq_ok h8 with ⟨⟨chain2, msgKey⟩, hc2, h9⟩
  rw [SpqrApiResult.ofChainResult_eq_ok] at hc2; rw [← Except.ok.inj h9]
  obtain ⟨hc2_le, _⟩ := Chain.recvKey_wire_le hkdf chain1 (ep - 1#64) idx hc1_val hc2
  dsimp only [spqrDeps]; rw [encodeState_length_eq, encodeState_length_eq st]
  have hch_low := chainWireCore_le_encodeOpt st.chain
  have hch_up := encodeOpt_chain_le_chainWireCore (some chain2.intoPb)
  have hin_up := pqInner_encode_length_le (.v1 rOut.state.into_pb)
  have hvn_none : (Proto.encodeOptMessage VersionNegotiationPB.encodeRaw 1#32 none).length = 0 := rfl
  cases hin : st.inner <;>
    simp only [hin, pbToPqRatchetState, Option.map, hvn_none, optRaw_some, rawPqInner] at hpb_le hch_up hin_up ⊢ <;> omega

private theorem recv_validState_length_le_tight (F : ShaCompress) (K : MlKem) (hkdf : HkdfFn)
    (s : SerializedState) (msgBytes : SerializedMessage) (out : Recv)
    (hval : ValidState s) (hlen : s.length < 2 ^ 64)
    (hrecv : recv (spqrDeps F K) hkdf s msgBytes = .ok out) :
    ValidState out.state ∧ out.state.length ≤ s.length + 80000 := by
  refine ⟨(recv_validState_length_le F K hkdf s msgBytes out hval hlen hrecv).1, ?_⟩
  obtain ⟨st, rfl, hst_val⟩ := LibsignalBinary.UntrustedSpecs.SpqrV1.StateSize.ValidState.exists_encodeState hval
  have hdec_eq := decodeState_spqrDeps_encodeState_pb F K st hlen
  unfold recv at hrecv; dsimp only [] at hrecv
  rcases except_bind_eq_ok hrecv with ⟨msg, _, h1⟩; rcases except_bind_eq_ok h1 with ⟨prePb, hdec, h2⟩
  rw [SpqrApiResult.ofError_eq_ok, hdec_eq] at hdec; have hpre := Except.ok.inj hdec; subst hpre
  have hpre_vn : (pqRatchetStateToPb st).versionNegotiation = st.versionNegotiation := rfl
  have hpre_ch : (pqRatchetStateToPb st).chain = st.chain := rfl
  replace h2 := if_error_eq_ok (if_error_eq_ok h2); rcases if_eq_ok_cases h2 with h2 | h2
  · cases Except.ok.inj h2; simp
  · rcases if_eq_ok_cases h2 with h2 | h2
    · rcases except_bind_eq_ok h2 with ⟨chain0, hc0, h3⟩; rcases except_bind_eq_ok h3 with ⟨⟨chain1, rawKey⟩, hc1, h4⟩
      rw [SpqrApiResult.ofError_eq_ok] at hc0; rw [SpqrApiResult.ofChainResult_eq_ok] at hc1
      dsimp only [] at h4; cases Except.ok.inj h4; rw [hpre_ch, hpre_vn] at hc0
      have hc0_le := (chainFrom_wire_le hkdf st.chain st.versionNegotiation hc0).1
      obtain ⟨hc1_le, _⟩ := Chain.recvKey_wire_le hkdf chain0 0#64 msg.index (validChainParams_of_chainFrom hst_val hc0) hc1
      dsimp only [spqrDeps]; rw [encodeState_length_eq, encodeState_length_eq st]
      have hch_low := chainWireCore_le_encodeOpt st.chain
      have hch_up := encodeOpt_chain_le_chainWireCore (some chain1.intoPb)
      have hin_eq : ((pqRatchetStateToPb st).inner.map PqRatchetState.Inner.v1) = st.inner := by
        cases hin : st.inner with | none => simp [pqRatchetStateToPb, hin] | some i => cases i; simp [pqRatchetStateToPb, hin]
      simp only [pbToPqRatchetState, hin_eq, optRaw_some, hpre_vn] at hch_up ⊢; omega
    · have hinner_st : ∀ pb, (pqRatchetStateToPb st).inner = some pb →
          (Proto.encodeMessage V1State.encodeRaw 3#32 pb).length =
            (match st.inner with | none => 0 | some i => (PqRatchetState.Inner.encode i).length) := by
        intro pb hpb; cases hin : st.inner with
        | none => simp [pqRatchetStateToPb, hin] at hpb
        | some i => cases i with | v1 v => simp [pqRatchetStateToPb, hin] at hpb; subst hpb; rfl
      rcases if_pure_bind_eq_ok h2
        (fun statePb =>
          ValidPqState (pbToPqRatchetState statePb) ∧
          optRaw chainWireCore statePb.chain ≤ optRaw chainWireCore st.chain + 294 ∧
          (∀ pb, statePb.inner = some pb → ∀ st0, States.from_pb spqrPolyApi (spqrAuthApi F) pb = .ok st0 →
            rawV1State pb ≤ (match st.inner with | none => 0 | some i => (PqRatchetState.Inner.encode i).length) + 704))
        ⟨⟨hst_val.1, hst_val.2⟩, by simp [hpre_ch],
          fun pb hpb st0 hs0 => by rw [← hinner_st pb hpb]; exact States.from_pb_rawV1State_le_encode hs0⟩
        (by
          intro h2; rcases if_eq_ok_cases h2 with h2 | h2
          · dsimp only [Bind.bind, Except.bind] at h2; contradiction
          · rw [hpre_vn, hpre_ch] at h2
            cases hvn : st.versionNegotiation with
            | none => rw [hvn] at h2; dsimp only [Bind.bind, Except.bind] at h2; contradiction
            | some vn =>
              rw [hvn] at h2; dsimp only [] at h2; rw [pure_bind_except] at h2
              cases hv : Version.fromU8? msg.version with
              | none => rw [hv] at h2; dsimp only [Bind.bind, Except.bind] at h2; contradiction
              | some v =>
                rw [hv] at h2; dsimp only [] at h2; rw [pure_bind_except] at h2
                cases hd : Direction.fromI32? vn.direction with
                | none => rw [hd] at h2; dsimp only [Bind.bind, Except.bind] at h2; contradiction
                | some dir =>
                  rw [hd] at h2; dsimp only [] at h2; rw [pure_bind_except] at h2
                  rcases except_bind_eq_ok h2 with ⟨inner', hinit, hst4⟩
                  rcases except_bind_eq_ok hst4 with ⟨chain', hch', hst5⟩
                  rw [SpqrApiResult.ofPanic_eq_ok] at hinit; rw [SpqrApiResult.ofError_eq_ok] at hch'
                  have hinit_le := initInner_spqrDeps_raw_le hinit
                  obtain ⟨hc'_le, hsrc⟩ := chainFrom_wire_le hkdf st.chain (some vn) hch'
                  have hc'_val : ValidChainParams chain'.params := by
                    rcases hsrc with ⟨cpb, hch, hp⟩ | ⟨vnpb, hv_eq, hp⟩
                    · exact hst_val.2 cpb hch chain'.params hp
                    · cases hv_eq; exact hst_val.1 vn hvn chain'.params hp
                  rw [pure_bind_except] at hst5
                  refine ⟨{ inner := inner', versionNegotiation := none, chain := some chain'.intoPb },
                    ⟨⟨(by intro _ hnone; cases hnone), ?_⟩, by simp; omega, ?_⟩, hst5⟩
                  · intro ch hch p hp; cases hch; cases hp; exact hc'_val
                  · intro pb hpb _ _; have : rawV1State pb ≤ 424 := by dsimp only at hpb; subst hpb; exact hinit_le
                    omega)
        with ⟨statePb, ⟨hstPb_val, hstPb_ch, hstPb_in⟩, h3⟩
      cases hinner : statePb.inner with
      | none => rw [hinner] at h3; cases Except.ok.inj h3; simp
      | some pb =>
        rw [hinner] at h3; dsimp only [] at h3
        rcases except_bind_eq_ok h3 with ⟨sckaMsg, _, h4⟩
        rcases except_bind_eq_ok h4 with ⟨st0, hfrom, h5⟩
        rcases except_bind_eq_ok h5 with ⟨⟨key, st1⟩, hrecv_st, h6⟩
        obtain ⟨hs0, hst0_raw, hst0_pts⟩ := statesFromPb_eq_ok hfrom
        have hpb_le := hstPb_in pb hinner st0 hs0
        unfold spqrDeps at hrecv_st; dsimp only [] at hrecv_st
        cases hr0 : st0.recv K sckaMsg with
        | error se => rw [hr0] at hrecv_st; cases se <;> contradiction
        | ok rOut =>
          rw [hr0] at hrecv_st; cases (Prod.mk.inj (Except.ok.inj hrecv_st)).2
          have hst1_raw := (States.recv_raw_le_tight hst0_pts hr0).1
          dsimp only [] at h6; split at h6 <;> [contradiction; skip]
          rcases except_bind_eq_ok h6 with ⟨chain0, hc0, h7⟩; rw [SpqrApiResult.ofError_eq_ok] at hc0
          have hc0_le := (chainFrom_wire_le hkdf statePb.chain statePb.versionNegotiation hc0).1
          have hc0_val : ValidChainParams chain0.params := validChainParams_of_chainFrom hstPb_val hc0
          cases key with
          | none =>
            dsimp only [] at h7; rw [pure_bind_except] at h7
            exact recv_tail_length_le F K hkdf st msg.epoch msg.index out hstPb_ch hpb_le (by omega) hc0_le (by omega) hc0_val h7
          | some es =>
            dsimp only [] at h7; rcases except_bind_eq_ok h7 with ⟨chain1, hc1, h8⟩
            rw [SpqrApiResult.ofChainPanic_eq_ok] at hc1
            obtain ⟨hadd, hp1⟩ := Chain.addEpoch_wire_le hkdf chain0 es hc1
            exact recv_tail_length_le F K hkdf st msg.epoch msg.index out hstPb_ch hpb_le (by omega) hc0_le hadd (hp1 ▸ hc0_val) h8

theorem spqrV1_send_validState_length_le_tight (F : ShaCompress) (K : MlKem)
    (s : Bytes) (tape : Bytes) (s' : Bytes) (salt : Salt) (msg : Bytes)
    (hval : ValidState s) (hlen : s.length < 2 ^ 64)
    (h : (spqrV1 F K).send s tape = some (s', salt, msg)) :
    ValidState s' ∧ s'.length ≤ s.length + 8000 := by
  rw [spqrV1_eq] at h; unfold toSpqrModel at h; dsimp only at h
  cases hsend : (send (spqrDeps F K) (spqrHkdfWith F) s tape).1 with
  | error _ => rw [hsend] at h; contradiction
  | ok out =>
    rw [hsend] at h; dsimp only [] at h
    cases hsalt : messageKeyToSalt? out.key with
    | none => rw [hsalt] at h; contradiction
    | some _ =>
      rw [hsalt] at h; dsimp only [] at h; cases (Prod.mk.inj (Option.some.inj h)).1
      exact send_validState_length_le_tight F K (spqrHkdfWith F) s tape out hval hlen hsend

theorem spqrV1_recv_validState_length_le_tight (F : ShaCompress) (K : MlKem)
    (s msg : Bytes) (s' : Bytes) (salt : Salt)
    (hval : ValidState s) (hlen : s.length < 2 ^ 64)
    (h : (spqrV1 F K).recv s msg = .ok (s', salt)) :
    ValidState s' ∧ s'.length ≤ s.length + 80000 := by
  rw [spqrV1_eq] at h; unfold toSpqrModel at h; dsimp only at h
  cases hrecv : recv (spqrDeps F K) (spqrHkdfWith F) s msg with
  | error e => rw [hrecv] at h; cases e <;> contradiction
  | ok out =>
    rw [hrecv] at h; dsimp only [] at h
    cases hsalt : recvKeyToSalt? out.key with
    | none => rw [hsalt] at h; contradiction
    | some _ =>
      rw [hsalt] at h; dsimp only [] at h; cases (Prod.mk.inj (Except.ok.inj h)).1
      exact recv_validState_length_le_tight F K (spqrHkdfWith F) s msg out hval hlen hrecv

end TightSpqrGrowth

/-! ## Whisper-receive step properties -/

section WhisperProps

open CryptoVerification.E2E.Record
open CryptoVerification.LibsignalTripleRatchet (SeedsLen32)
open CryptoVerification.LibsignalSpqrV1 (spqrV1 spqrV1SessionUniformCoins)
open CryptoVerification.SpqrV1.Top.StateSize (ValidState)

@[local simp] private theorem exec_pure {σ α : Type} (a : α) (s : σ) : Mut.exec (pure a) s = (.ok a, s) := rfl
@[local simp] private theorem exec_throw {σ α : Type} (e : SignalProtocolError) (s : σ) :
    Mut.exec (throw e : Mut σ α) s = (.error e, s) := rfl
@[local simp] private theorem exec_get {σ : Type} (s : σ) : Mut.exec (get : Mut σ σ) s = (.ok s, s) := rfl
@[local simp] private theorem exec_set {σ : Type} (s' s : σ) : Mut.exec (set s' : Mut σ PUnit) s = (.ok (), s') := rfl
@[local simp] private theorem exec_modify {σ : Type} (f : σ → σ) (s : σ) :
    Mut.exec (modify f : Mut σ PUnit) s = (.ok (), f s) := rfl
@[local simp] private theorem exec_modifyGet {σ α : Type} (f : σ → α × σ) (s : σ) :
    Mut.exec (modifyGet f : Mut σ α) s = (.ok (f s).1, (f s).2) := rfl
@[local simp] private theorem exec_liftE {σ α : Type} (r : Except SignalProtocolError α) (s : σ) :
    Mut.exec (liftE r) s = (r, s) := by cases r <;> rfl

@[local simp] private theorem exec_bind {σ α β : Type} (m : Mut σ α) (f : α → Mut σ β) (s : σ) :
    Mut.exec (m >>= f) s = match Mut.exec m s with | (.ok a, s') => Mut.exec (f a) s' | (.error e, s') => (.error e, s') := by
  unfold Mut.exec; change (ExceptT.run (m >>= f)).run s = _
  rw [ExceptT.run_bind]; simp only [StateT.run_bind]; rcases (m.run).run s with ⟨r, s'⟩; cases r <;> rfl

@[local simp] private theorem exec_map {σ α β : Type} (f : α → β) (m : Mut σ α) (s : σ) :
    Mut.exec (f <$> m) s = match Mut.exec m s with | (.ok a, s') => (.ok (f a), s') | (.error e, s') => (.error e, s') := by
  rw [map_eq_bind_pure_comp]; simp only [exec_bind, Function.comp_apply, exec_pure]

@[local simp] private theorem exec_onRatchet {PQ α : Type} (m : Mut RatchetState α) (t : TripleRatchet PQ) :
    Mut.exec (TripleRatchet.onRatchet m) t = ((Mut.exec m t.ratchet).1, { t with ratchet := (Mut.exec m t.ratchet).2 }) := by
  unfold TripleRatchet.onRatchet zoom; simp

private theorem storeSkippedKey_receiverChains_length (their : PublicKey) (key : MessageKeyGenerator) (r : RatchetState) :
    (Mut.exec (RatchetState.storeSkippedKey their key) r).2.receiverChains.length = r.receiverChains.length := by
  unfold RatchetState.storeSkippedKey
  rcases h1 : r.findReceiverChainIndex their with _ | i
  · simp [h1]
  · rcases h2 : r.receiverChains[i]? with _ | c <;> simp [h1, h2]

private theorem advanceChain_receiverChains_length (F : ShaCompress) (their : PublicKey)
    (counter : BitVec 32) (fuel : ℕ) (ck : ChainKey) (r : RatchetState) :
    (Mut.exec (RatchetState.advanceChain F their counter fuel ck) r).2.receiverChains.length = r.receiverChains.length := by
  induction fuel generalizing ck r with
  | zero => rfl
  | succ fuel ih =>
    unfold RatchetState.advanceChain; split
    · rw [exec_bind]; have h1 := storeSkippedKey_receiverChains_length their (ck.messageKeys F) r
      rcases hs : Mut.exec (RatchetState.storeSkippedKey their (ck.messageKeys F)) r with ⟨_ | _, r1⟩
      · rw [hs] at h1; exact h1
      · rw [hs] at h1; simp only [exec_bind, exec_liftE]
        rcases ck.nextChainKey F with _ | ck'
        · exact h1
        · exact (ih ck' r1).trans h1
    · rfl

private theorem consumeMessageKey_receiverChains_length (F : ShaCompress) (their : PublicKey)
    (ck : ChainKey) (counter : BitVec 32) (msgType : MessageType) (r : RatchetState) :
    (Mut.exec (RatchetState.consumeMessageKey F their ck counter msgType) r).2.receiverChains.length =
      r.receiverChains.length := by
  unfold RatchetState.consumeMessageKey
  by_cases hlt : counter < ck.index
  · simp only [hlt, ↓reduceIte, exec_bind]
    have h1 : (Mut.exec (RatchetState.takeSkippedKey their counter) r).2.receiverChains.length = r.receiverChains.length := by
      unfold RatchetState.takeSkippedKey
      rcases h1 : r.findReceiverChainIndex their with _ | i
      · simp [h1]
      · rcases h2 : r.receiverChains[i]? with _ | c
        · simp [h1, h2]
        · rcases h3 : c.messageKeys.findIdx? (fun mk => mk.counter == counter) with _ | pos
          · simp [h1, h2, h3]
          · rcases h4 : c.messageKeys[pos]? with _ | key <;> simp [h1, h2, h3, h4]
    rcases ht : Mut.exec (RatchetState.takeSkippedKey their counter) r with ⟨_ | opt, r1⟩
    · rw [ht] at h1; exact h1
    · rw [ht] at h1; cases opt <;> simpa using h1
  · simp only [hlt, ↓reduceIte, exec_bind, exec_get]
    split
    · rfl
    · rw [exec_bind]
      have h1 := advanceChain_receiverChains_length F their counter (counter - ck.index).toNat ck r
      rcases ha : Mut.exec (RatchetState.advanceChain F their counter (counter - ck.index).toNat ck) r with ⟨_ | ck1, r1⟩
      · rw [ha] at h1; exact h1
      · rw [ha] at h1; simp only [exec_bind, exec_liftE]
        rcases ck1.nextChainKey F with _ | ck2
        · exact h1
        · simp only [exec_pure]
          have h2 : (Mut.exec (RatchetState.setReceiverChainKey their ck2) r1).2.receiverChains.length = r1.receiverChains.length := by
            unfold RatchetState.setReceiverChainKey
            rcases h1' : r1.findReceiverChainIndex their with _ | i
            · simp [h1']
            · rcases h2' : r1.receiverChains[i]? with _ | c <;> simp [h1', h2']
          rcases hs : Mut.exec (RatchetState.setReceiverChainKey their ck2) r1 with ⟨_ | _, r2⟩ <;>
            · rw [hs] at h2; exact h2.trans h1

private theorem ensureReceiverChain_ok_length (C : Crypto) (their : PublicKey)
    (coins : BitVec 256) (r r1 : RatchetState) (ck : ChainKey)
    (h : Mut.exec (RatchetState.ensureReceiverChain C their coins) r = (.ok ck, r1)) :
    match r.receiverChains.findIdx? (·.senderRatchetKey == their) with
    | some _ => r1.receiverChains.length = r.receiverChains.length
    | none => r1.receiverChains.length = (r.receiverChains.length + 1) - ((r.receiverChains.length + 1) - maxReceiverChains) := by
  unfold RatchetState.ensureReceiverChain RatchetState.findReceiverChainKey RatchetState.findReceiverChainIndex at h
  simp only [exec_bind, exec_get, exec_liftE] at h
  cases hidx : r.receiverChains.findIdx? (·.senderRatchetKey == their) with
  | some i =>
    rw [hidx] at h
    rcases hget : r.receiverChains[i]? with _ | c
    · simp [hget] at h
    · rcases hck : c.chainKey with _ | ck'
      · simp [hget, hck] at h
      · simp only [hget, hck, exec_pure, Prod.mk.injEq, Except.ok.injEq] at h; rcases h with ⟨_, rfl⟩; rfl
  | none =>
    rw [hidx] at h; unfold RatchetState.dhRatchetStep RatchetState.takeRootKey at h
    simp only [exec_bind, exec_get] at h
    rcases hsc : r.senderChain with _ | sc
    · simp [hsc] at h
    · simp only [hsc, exec_bind, exec_modifyGet, exec_liftE] at h
      rcases hrc1 : rootCreateChain C r.rootKey their sc.ratchetKey.privateKey with _ | ⟨newRootKey, receiverChainKey⟩
      · simp [hrc1] at h
      · simp only [hrc1, exec_modify, exec_pure] at h
        rcases hrc2 : rootCreateChain C newRootKey their (KeyPair.generate C coins).privateKey with _ | ⟨finalRootKey, senderChainKey⟩
        · simp [hrc2] at h
        · simp only [hrc2, Prod.mk.injEq, Except.ok.injEq] at h; rcases h with ⟨_, rfl⟩
          simp [RatchetState.evictReceiverChains, List.length_drop, List.length_append]

private theorem tryDecryptFromRecord_ok_core {PQ PQC : Type} [Inhabited PQ] (C : Crypto)
    (spqr : Spqr PQ PQC) (expected : Option Bytes) (msg : SignalMessage)
    (msgType : MessageType) (coins : BitVec 256) (st st' : SessionState PQ) (pt : Bytes)
    (h : SessionState.tryDecryptFromRecord C spqr expected msg msgType coins st = (.ok pt, st')) :
    st'.pendingPreKey = false ∧ st'.localIdentity = st.localIdentity ∧
    (∃ key, spqr.recv st.pqRatchetState msg.pqRatchet = .ok (st'.pqRatchetState, key)) ∧
    ∃ ck r1 mkg r2,
      Mut.exec (RatchetState.ensureReceiverChain C msg.senderRatchetKey coins)
        ⟨st.rootKey, st.senderChain, st.receiverChains, st.previousCounter, maxForwardJumps⟩ = (.ok ck, r1) ∧
      Mut.exec (RatchetState.consumeMessageKey C.F msg.senderRatchetKey ck msg.counter msgType) r1 = (.ok mkg, r2) ∧
      st'.receiverChains = r2.receiverChains := by
  unfold SessionState.tryDecryptFromRecord at h; split_ifs at h
  · simp at h
  · rcases hd : Mut.exec (SessionState.tryDecryptWithState C spqr expected msg msgType coins) st with ⟨_ | ptext, updated⟩
    · simp [hd] at h
    · rw [hd] at h; simp only [Prod.mk.injEq, Except.ok.injEq] at h; rcases h with ⟨_, rfl⟩
      unfold SessionState.tryDecryptWithState TripleRatchet.fromSessionState
        SessionState.takeRatchetState SessionState.takePqRatchetState at hd
      rcases hrem : st.remoteIdentity with _ | remote
      · simp [hrem] at hd
      · simp only [hrem, exec_bind, exec_modifyGet, exec_get, exec_pure] at hd
        rcases hdec : Mut.exec (TripleRatchet.decrypt C spqr expected msg msgType coins)
            ⟨⟨st.rootKey, st.senderChain, st.receiverChains, st.previousCounter, maxForwardJumps⟩,
              st.pqRatchetState, st.localIdentity, remote⟩ with ⟨_ | pt', tr'⟩
        · simp [hdec] at hd
        · rw [hdec] at hd; simp only [exec_liftE, exec_modify, Prod.mk.injEq, Except.ok.injEq] at hd; rcases hd with ⟨_, rfl⟩
          unfold TripleRatchet.decrypt at hdec; rw [exec_bind, exec_onRatchet] at hdec
          rcases he : Mut.exec (RatchetState.ensureReceiverChain C msg.senderRatchetKey coins)
              ⟨st.rootKey, st.senderChain, st.receiverChains, st.previousCounter, maxForwardJumps⟩ with ⟨_ | ck, r1⟩
          · simp [he] at hdec
          · simp only [he, exec_bind, exec_onRatchet] at hdec
            rcases hc : Mut.exec (RatchetState.consumeMessageKey C.F msg.senderRatchetKey ck msg.counter msgType) r1 with ⟨_ | mkg, r2⟩
            · simp [hc] at hdec
            · simp only [hc, exec_get] at hdec
              cases hpan : spqr.recvPanics st.pqRatchetState msg.pqRatchet
              case true => simp [hpan] at hdec
              simp only [hpan, Bool.false_eq_true, ↓reduceIte] at hdec
              rcases hspqr : spqr.recv st.pqRatchetState msg.pqRatchet with ⟨_ | _⟩ | ⟨newPqrState, pqrKey⟩
              · simp [hspqr] at hdec
              · simp [hspqr] at hdec
              · simp only [hspqr, exec_pure, exec_bind] at hdec; split_ifs at hdec
                · simp at hdec
                · rcases haes : aesCbcDecrypt C.D (mkg.generateKeys C.F pqrKey).cipherKey
                      (mkg.generateKeys C.F pqrKey).iv msg.ciphertext with _ | pt''
                  · simp [haes] at hdec
                  · simp only [haes] at hdec; rcases hdec with ⟨_, rfl⟩
                    exact ⟨rfl, rfl, ⟨pqrKey, rfl⟩, ck, r1, mkg, r2, rfl, hc, rfl⟩

/-- Accepted `paramsIdsWithSpqr` whisper-receive steps preserve session invariants and grow
`pqRatchetState` by at most `80000` bytes. -/
theorem paramsV1_receive_whisper_props
    (W : PEParams) (K : LibsignalSpqrV1.MlKem) (idA idB : IdentityKey)
    (g : GhostState Bytes) (body : Bytes) (rc : BitVec 256)
    {g' : GhostState Bytes} {t i : ℕ} {pt : Bytes}
    (hrcv : (paramsIdsWithSpqr W.C (spqrV1SessionUniformCoins W.C.F K) idA idB).receive g body rc =
      some (g', t, i, pt))
    (_hSeeds : SeedsLen32 g.session)
    (_hChains : g.session.receiverChains.length ≤ maxReceiverChains)
    (hAl : g.Aligned)
    (hVal : ValidState g.session.pqRatchetState)
    (hpq64 : g.session.pqRatchetState.length < 2 ^ 64) :
    g'.party = g.party ∧
    g'.session.pendingPreKey = false ∧
    g'.session.localIdentity = g.session.localIdentity ∧
    (g'.epoch = g.epoch ∨ g'.epoch = g.epoch + 1) ∧
    (g.session.receiverChains = [] → g'.epoch = g.epoch + 1) ∧
    g'.Aligned ∧
    ValidState g'.session.pqRatchetState ∧
    g'.session.pqRatchetState.length ≤ g.session.pqRatchetState.length + 80000 := by
  let P_v1 := paramsIdsWithSpqr W.C (spqrV1SessionUniformCoins W.C.F K) idA idB
  change P_v1.receive g body rc = some (g', t, i, pt) at hrcv
  rw [LibsignalBinary.UntrustedSpecs.E2E.RecordPhi.receive_eq_afterRecv] at hrcv
  rcases htf : SignalMessage.tryFrom P_v1.codec body with _ | msg
  · simp [htf] at hrcv
  rw [htf] at hrcv; dsimp only at hrcv
  rcases hd : SessionState.tryDecryptFromRecord P_v1.C P_v1.spqr
      (P_v1.expectedAddrs g.party) msg .whisper rc g.session with ⟨_ | pt', s⟩
  · simp [hd] at hrcv
  rw [hd] at hrcv; simp only [Option.some.injEq] at hrcv
  obtain ⟨hppk, hloc, ⟨key, hspqr⟩, ck, r1, mkg, r2, he, hc, hsrc⟩ :=
    tryDecryptFromRecord_ok_core P_v1.C P_v1.spqr (P_v1.expectedAddrs g.party) msg .whisper rc g.session s pt' hd
  obtain ⟨hval', hpq_le⟩ := spqrV1_recv_validState_length_le_tight W.C.F K
    g.session.pqRatchetState msg.pqRatchet s.pqRatchetState key hVal hpq64 hspqr
  have hc_len := consumeMessageKey_receiverChains_length P_v1.C.F msg.senderRatchetKey ck msg.counter .whisper r1
  rw [hc] at hc_len; have hs_r1 : s.receiverChains.length = r1.receiverChains.length := by rw [hsrc, hc_len]
  have hce : g.chainEpochs.length = g.session.receiverChains.length := hAl
  have hg' := congrArg Prod.fst hrcv; dsimp only at hg'; unfold GhostState.afterRecv at hg'
  have he_len := ensureReceiverChain_ok_length P_v1.C msg.senderRatchetKey rc _ r1 ck he
  rcases hidx : g.session.receiverChains.findIdx? (·.senderRatchetKey == msg.senderRatchetKey) with _ | j
  · simp only [hidx] at he_len hg'; subst hg'
    refine ⟨rfl, hppk, hloc, Or.inr rfl, fun _ => rfl, ?_, hval', hpq_le⟩
    unfold GhostState.Aligned; dsimp only; rw [List.length_drop, List.length_append, List.length_singleton, hce, hs_r1, he_len]; omega
  · simp only [hidx] at he_len hg'; subst hg'
    refine ⟨rfl, hppk, hloc, Or.inl rfl, fun hnil => by rw [hnil] at hidx; simp at hidx, ?_, hval', hpq_le⟩
    unfold GhostState.Aligned; dsimp only; rw [List.length_drop, hce, hs_r1, he_len]; omega

end WhisperProps

end CryptoVerification.E2E.BhAdapterIjHelpersV1
