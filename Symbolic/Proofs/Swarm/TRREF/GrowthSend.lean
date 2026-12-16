/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.TRREF.GrowthSend.Wire -- proof-setup: allow-public-import
public import Symbolic.Proofs.SpecLemmas.ProofHubsPure -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.SHARED.StateSizePure
import Symbolic.Proofs.Swarm.TRREF.GrowthOoo.State
import Symbolic.Proofs.Swarm.TRREF.GrowthRecvPure.BranchesBPure

/-!
# SPQR V1 `spqrSendB` OOO-Bound Preservation and Byte-Length Growth

Proves `spqr_send_growth`: for any `st coins st' k m : Bytes` with `SpqrOooBounded st`,
`st.length < 2^32`, and `spqrSendB F K mac st coins = some (st', k, m)`, `SpqrOooBounded st'`
holds and `st'.length ≤ st.length + 2^14`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.TRREF

open Symbolic.Swarm.CREF (SpqrOooBounded)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification
open CryptoVerification.LibsignalSpqrV1
open CryptoVerification.LibsignalTripleRatchet
open CryptoVerification.SpqrV1.ProtoRepr
open CryptoVerification.SpqrV1.Top.StateSize.SymP3
open Symbolic.Swarm.TRREF.SpqrSemOf
open Symbolic.Swarm.TRREF.GrowthRecv
open Symbolic.Swarm.TRREF.GrowthRecvPure

private theorem poly_nextChunk_liftM_eq_ok {enc enc' : PolyEncoder} {chunk : Chunk}
    (h : (liftM (spqrPolyApi.next_chunk enc) :
      Except StatesPanic (spqrPolyApi.PolyEncoder × spqrPolyApi.Chunk)) = .ok (enc', chunk)) :
    enc.nextChunk = .ok (enc', chunk) := by
  unfold spqrPolyApi at h; dsimp only [liftM, monadLift, MonadLift.monadLift] at h
  exact except_mapError_eq_ok_iff.mp (liftSpqrPanic_eq_ok.mp h)

private theorem states_send_raw_le {F : ShaCompress} {K : MlKem} {mac : HmacFn}
    {st0 : States spqrPolyApi (spqrAuthApiWithMac F mac)}
    {sOut : V1Send spqrPolyApi (spqrAuthApiWithMac F mac)} {coins tape' : Bytes}
    (hsend' : st0.send K coins = .ok (sOut, tape')) :
    rawV1State sOut.state.into_pb ≤ rawV1State st0.into_pb + 4500 := by
  rcases sOut with ⟨msg, key, st1⟩
  cases st0 with
  | keysUnsampled s =>
    unfold States.send at hsend'; dsimp only [] at hsend'
    rcases except_bind_eq_ok hsend' with ⟨⟨state', chunk, tape1⟩, hs1, hs2⟩
    rw [statesResult_ofPanic_eq_ok] at hs1; cases hs2
    unfold Chunked.SendEk.KeysUnsampled.send_hdr_chunk
      Unchunked.SendEk.KeysUnsampled.send_header at hs1; dsimp only [] at hs1
    rcases except_bind_eq_ok hs1 with ⟨⟨uc1, toSend, macB, tape2⟩, huc1, hs1b⟩
    rcases except_bind_eq_ok huc1 with ⟨⟨keys, tape3⟩, hgen, huc2⟩
    rcases except_bind_eq_ok huc2 with ⟨mac', hmac', huc3⟩; cases huc3
    rcases except_bind_eq_ok hs1b with ⟨enc0, henc0, hs1c⟩
    rcases except_bind_eq_ok hs1c with ⟨⟨enc1, chunk1⟩, hnext, hs1d⟩; cases hs1d
    rcases generate_lengths hgen with ⟨hek, hdk, hhdr⟩
    have hmac_le : macB.length ≤ 32 := by
      have hm : macHdrWithMac mac s.uc.auth s.uc.epoch keys.hdr = .ok macB :=
        liftSpqrPanic_eq_ok.mp hmac'
      unfold macHdrWithMac at hm; dsimp only [] at hm; split at hm; swap; · contradiction
      cases hmac : mac s.uc.auth.macKey _ with
      | none => rw [hmac] at hm; contradiction
      | some tag =>
        rw [hmac] at hm; dsimp only [] at hm; split at hm; swap; · contradiction
        cases hm; exact List.length_take_le 32 tag
    have henc0_le := expectEncodeBytes_raw_le_msg henc0
    dsimp only [] at henc0_le; rw [List.length_append, hhdr] at henc0_le
    have := PolyEncoder.nextChunk_raw_le _ (poly_nextChunk_liftM_eq_ok hnext)
    simp [hek, hdk]; omega
  | headerReceived s =>
    unfold States.send at hsend'; dsimp only [] at hsend'
    rcases except_bind_eq_ok hsend' with ⟨⟨state', chunk, sec, tape1⟩, hs1, hs2⟩
    rw [statesResult_ofPanic_eq_ok] at hs1; cases hs2
    unfold Chunked.SendCt.HeaderReceived.send_ct1_chunk
      Unchunked.SendCt.HeaderReceived.send_ct1 at hs1; dsimp only [] at hs1
    rcases except_bind_eq_ok hs1 with ⟨⟨uc1, ct1, sec1, tape2⟩, huc1, hs1b⟩
    rcases except_bind_eq_ok huc1 with ⟨⟨⟨ct1', es, ss⟩, tape3⟩, henc1, huc2⟩
    rcases except_bind_eq_ok huc2 with ⟨secret, _, huc3⟩
    rcases except_bind_eq_ok huc3 with ⟨auth, hauth, huc4⟩
    unfold spqrAuthApiWithMac at hauth
    dsimp only [liftM, monadLift, MonadLift.monadLift, liftSpqrPanic] at hauth; cases hauth; cases huc4
    rcases except_bind_eq_ok hs1b with ⟨enc0, henc0, hs1c⟩
    rcases except_bind_eq_ok hs1c with ⟨⟨enc1, chunk1⟩, hnext, hs1d⟩; cases hs1d
    rcases encaps1_lengths henc1 with ⟨hct1_len, hes_len, _⟩
    have := Authenticator.update_rawAuth_le F s.uc.auth s.uc.epoch secret
    have henc0_le := expectEncodeBytes_raw_le_msg henc0; rw [hct1_len] at henc0_le
    have := PolyEncoder.nextChunk_raw_le _ (poly_nextChunk_liftM_eq_ok hnext)
    simp [hct1_len, hes_len, spqrAuthApiWithMac]; omega
  | ekSentCt1Received s | noHeaderReceived s | ct1Acknowledged s =>
    unfold States.send at hsend'; dsimp only [] at hsend'; cases hsend'; dsimp only; omega
  | keysSampled s | headerSent s | ct1Received s | ct1Sampled s | ekReceivedCt1Sampled s
  | ct2Sampled s =>
    unfold States.send at hsend'; dsimp only [] at hsend'
    rcases except_bind_eq_ok hsend' with ⟨⟨state', chunk⟩, hs1, hs2⟩
    rw [statesResult_ofPanic_eq_ok] at hs1; cases hs2
    dsimp only [Chunked.SendEk.KeysSampled.send_hdr_chunk, Chunked.SendEk.HeaderSent.send_ek_chunk,
      Chunked.SendEk.Ct1Received.send_ek_chunk, Chunked.SendCt.Ct1Sampled.send_ct1_chunk,
      Chunked.SendCt.EkReceivedCt1Sampled.send_ct1_chunk, Chunked.SendCt.Ct2Sampled.send_ct2_chunk] at hs1
    rcases except_bind_eq_ok hs1 with ⟨⟨enc1, chunk1⟩, hnext, hs1b⟩; cases hs1b
    have := PolyEncoder.nextChunk_raw_le _ (poly_nextChunk_liftM_eq_ok hnext); simp; omega

private theorem sendAfterStates_chainWeight_and_ooo (F : ShaCompress) (K : MlKem) (mac : HmacFn)
    (statePb : PqRatchetStatePB (spqrDepsWithMac F K mac).V1StatePB)
    (msg : (spqrDepsWithMac F K mac).MessageV1) (key : Option EpochSecret)
    (st1 : (spqrDepsWithMac F K mac).States) (out : Send) (hooo : StatePbOooBounded statePb)
    (h : sendAfterStates (spqrDepsWithMac F K mac) (spqrHkdfWith F) statePb msg key st1 = .ok out) :
    ∃ chainPb : Option ChainPB,
      optChainWeight chainPb ≤ optChainWeight statePb.chain + 576 ∧
      (∀ c ∈ chainPb, ∀ p ∈ c.params, p.maxOooKeysOrDefault.toNat ≤ 2000) ∧
      out.state = (spqrDepsWithMac F K mac).encodeState {
        inner := some ((spqrDepsWithMac F K mac).statesIntoPb st1)
        versionNegotiation := statePb.versionNegotiation, chain := chainPb } := by
  unfold sendAfterStates at h; extract_lets jpT ep jpC1 jpC at h
  have hT : ∀ idx mk chainPb, jpT (idx, mk, chainPb) = .ok out →
      out.state = (spqrDepsWithMac F K mac).encodeState {
        inner := some ((spqrDepsWithMac F K mac).statesIntoPb st1)
        versionNegotiation := statePb.versionNegotiation, chain := chainPb } := by
    intro _ _ chainPb hj; simp only [jpT] at hj
    split at hj; · cases hj
    split at hj; · cases hj
    cases hj; rfl
  have hC1 : ∀ c1 : Chain, chainWeight c1.intoPb ≤ optChainWeight statePb.chain + 412 →
      c1.params.maxOooKeysOrDefault.toNat ≤ 2000 → jpC1 c1 = .ok out →
      ∃ chainPb : Option ChainPB,
        optChainWeight chainPb ≤ optChainWeight statePb.chain + 576 ∧
        (∀ c ∈ chainPb, ∀ p ∈ c.params, p.maxOooKeysOrDefault.toNat ≤ 2000) ∧
        out.state = (spqrDepsWithMac F K mac).encodeState {
          inner := some ((spqrDepsWithMac F K mac).statesIntoPb st1)
          versionNegotiation := statePb.versionNegotiation, chain := chainPb } := by
    intro c1 hw1 ho1 hj; simp only [jpC1] at hj
    split at hj; · simp [Bind.bind, Except.bind] at hj
    rcases except_bind_eq_ok hj with ⟨⟨chain2, idx, mk⟩, h2, hj⟩
    rcases chain_sendKey_weight_and_params (SpqrApiResult.ofChainResult_eq_ok.mp h2) with ⟨hw2, hp2⟩
    refine ⟨some chain2.intoPb, by change chainWeight chain2.intoPb ≤ _; omega,
      fun c hc p hp => by cases hc; cases hp; rw [hp2]; exact ho1, hT idx mk (some chain2.intoPb) hj⟩
  have hC : ∀ ch : Option Chain,
      (∀ c0 ∈ ch, chainWeight c0.intoPb ≤ optChainWeight statePb.chain + 206 ∧
        c0.params.maxOooKeysOrDefault.toNat ≤ 2000) → jpC ch = .ok out →
      ∃ chainPb : Option ChainPB,
        optChainWeight chainPb ≤ optChainWeight statePb.chain + 576 ∧
        (∀ c ∈ chainPb, ∀ p ∈ c.params, p.maxOooKeysOrDefault.toNat ≤ 2000) ∧
        out.state = (spqrDepsWithMac F K mac).encodeState {
          inner := some ((spqrDepsWithMac F K mac).statesIntoPb st1)
          versionNegotiation := statePb.versionNegotiation, chain := chainPb } := by
    intro ch hch hj
    cases ch with
    | none =>
      simp only [jpC] at hj; split at hj; swap; · simp [Bind.bind, Except.bind] at hj
      exact ⟨none, by simp [optChainWeight, optWeight], (fun _ h => nomatch h), hT _ _ none hj⟩
    | some c0 =>
      rcases hch c0 rfl with ⟨hw0, ho0⟩; simp only [jpC] at hj; split at hj
      · rcases except_bind_eq_ok hj with ⟨c1, h1, hj⟩
        have h1' := SpqrApiResult.ofChainPanic_eq_ok.mp h1
        exact hC1 c1 (by have := chain_addEpoch_weight_le h1'; omega)
          (by rw [chain_addEpoch_params _ _ _ _ h1']; exact ho0) hj
      · exact hC1 c0 (by omega) ho0 hj
  cases hpb : statePb.chain with
  | some pb =>
    simp only [hpb] at h; rcases except_bind_eq_ok h with ⟨c, hc, h⟩
    have hc' := SpqrApiResult.ofError_eq_ok.mp hc
    rw [← hpb]; exact hC (some c) (fun c0 hc0 => by
      cases hc0; refine ⟨?_, hooo.1 pb hpb _ (chain_fromPb_params pb c hc')⟩
      have := chain_fromPb_weight_eq hc'; simp only [optChainWeight, optWeight, hpb]; omega) h
  | none =>
    simp only [hpb] at h; split at h; swap; · simp [Bind.bind, Except.bind] at h
    rename_i vn hvn; split at h
    · rcases except_bind_eq_ok h with ⟨c, hc, h⟩
      have hc' := SpqrApiResult.ofError_eq_ok.mp hc
      have hp := chainFromVersionNegotiation_params _ vn c hc'
      have hw : chainWeight c.intoPb ≤ 206 := by
        unfold chainFromVersionNegotiation at hc'
        cases hd : Direction.fromI32? vn.direction <;> simp [hd, Bind.bind, Except.bind] at hc'
        cases hcp : vn.chainParams <;> simp [hcp] at hc'
        exact chain_new_weight_le hc'
      rw [← hpb]; exact hC (some c) (fun c0 hc0 => by cases hc0; exact ⟨by omega, hooo.2 vn hvn _ hp⟩) h
    · rw [← hpb]; exact hC none (fun _ h => nomatch h) h

theorem spqr_send_growth (F : ShaCompress) (K : MlKem) (mac : HmacFn) (st coins st' k m : Bytes)
    (hb : SpqrOooBounded st) (hlen : st.length < 2 ^ 32)
    (h : spqrSendB F K mac st coins = some (st', k, m)) :
    SpqrOooBounded st' ∧ st'.length ≤ st.length + 2^14 := by
  unfold spqrSendB spqrV1WithMac toSpqrModel send at h
  rcases hdec : decodeState (spqrDepsWithMac F K mac) st with _ | statePb
  · simp [hdec] at h
  rcases hinner : statePb.inner with _ | pb
  · simp [hdec, hinner, messageKeyToSalt?] at h; rcases h with ⟨rfl, _, _⟩
    exact spqr_send_inner_none_growth st
  rcases hfrom : (spqrDepsWithMac F K mac).statesFromPb pb with _ | st0
  · simp [hdec, hinner, hfrom] at h
  rcases hstep : (spqrDepsWithMac F K mac).statesSend st0 coins with ⟨_ | ⟨msg, key, st1⟩, tape'⟩
  · simp [hdec, hinner, hfrom, hstep] at h
  rcases hafter : sendAfterStates (spqrDepsWithMac F K mac) (spqrHkdfWith F) statePb msg key st1 with
    _ | out
  · simp [hdec, hinner, hfrom, hstep, hafter] at h
  rcases hsalt : messageKeyToSalt? out.key with _ | salt
  · simp [hdec, hinner, hfrom, hstep, hafter, hsalt] at h
  simp [hdec, hinner, hfrom, hstep, hafter, hsalt] at h; rcases h with ⟨rfl, _, _⟩
  have hdec_w := decodeState_weight_le F K mac st statePb hdec
  rw [hinner] at hdec_w; dsimp only [] at hdec_w
  have hfrom_w := statesFromPb_raw_le_v1Weight hfrom
  have hstep1 : ((spqrDepsWithMac F K mac).statesSend st0 coins).1 = .ok (msg, key, st1) := by rw [hstep]
  unfold spqrDepsWithMac at hstep1; dsimp only [] at hstep1
  rcases hsend0 : st0.send K coins with se | ⟨sOut, tape0⟩
  · rw [hsend0] at hstep1; cases se <;> contradiction
  rw [hsend0] at hstep1
  have hst1_eq : sOut.state = st1 := (Prod.mk.inj (Prod.mk.inj (Except.ok.inj hstep1)).2).2
  subst hst1_eq
  have hsend_w := states_send_raw_le hsend0
  have hooo := statePbOooBounded_of_decodeState F K mac st statePb hb hdec
  rcases sendAfterStates_chainWeight_and_ooo F K mac statePb msg key sOut.state out hooo hafter with
    ⟨chainPb, hch_w, hch_ooo, hout⟩
  have hlen_le : out.state.length ≤ st.length + 2^14 := by
    rw [hout]
    change (PqRatchetState.encodeRaw {
      versionNegotiation := statePb.versionNegotiation
      chain := chainPb, inner := some (.v1 sOut.state.into_pb)
    }).length ≤ st.length + 2^14
    unfold PqRatchetState.encodeRaw PqRatchetState.Inner.encode; dsimp only []
    rw [List.length_append, List.length_append]
    have := vnPB_encodeOptMessage_length_le statePb.versionNegotiation
    have hch_enc : (Proto.encodeOptMessage ChainPB.encodeRaw 2#32 chainPb).length ≤
        optChainWeight chainPb + 176 := by
      cases chainPb with
      | none => simp [Proto.encodeOptMessage, optChainWeight, optWeight]
      | some c => have := chainPB_encodeOptMessage_length_le c; simp only [optChainWeight, optWeight]; omega
    have := encodeMessage_length_le V1State.encodeRaw 3#32 sOut.state.into_pb
    have := v1State_encodeRaw_length_le sOut.state.into_pb; omega
  refine ⟨?_, hlen_le⟩
  rw [hout] at hlen_le ⊢
  exact GrowthOoo.ooo_of_decodeState (m := pbToPqRatchetState {
    inner := some ((spqrDepsWithMac F K mac).statesIntoPb sOut.state)
    versionNegotiation := statePb.versionNegotiation, chain := chainPb
  }) (Nat.lt_of_le_of_lt hlen_le (by omega)) hch_ooo hooo.2

end Symbolic.Swarm.TRREF
