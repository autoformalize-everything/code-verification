/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.TRREF.GrowthRecv.HelpersB -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.TRREF.GrowthRecvB.Defs
public import Symbolic.Proofs.Swarm.SHARED.StateSizePure -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.TRREF.GrowthOoo.State

/-!
# SPQR V1 State Decoding Weight, Receive Raw-Growth Bounds, and `spqr_recv_growth`

Bounds `rawV1State st0.into_pb` in terms of `v1Weight pb` across `statesFromPb`, bounds raw state
growth across all 11 constructors of `States.recv`, and proves `spqr_recv_growth` (preserving
`SpqrOooBounded` with at most `2^17` bytes of serialized state growth).
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.TRREF.GrowthRecvPure

open Symbolic.Swarm.CREF (SpqrOooBounded)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification
open CryptoVerification.LibsignalSpqrV1
open CryptoVerification.LibsignalTripleRatchet
open Symbolic.Swarm.TRREF
open Symbolic.Swarm.TRREF.SpqrSemOf
open Symbolic.Swarm.TRREF.GrowthRecv
open CryptoVerification.SpqrV1.Top.StateSize.SymP3
open CryptoVerification.SpqrV1.ProtoRepr

@[scoped simp] theorem spqrAuthApiWithMac_into_pb {F : ShaCompress} {mac : HmacFn}
    (a : (spqrAuthApiWithMac F mac).Authenticator) :
    (spqrAuthApiWithMac F mac).into_pb a = Authenticator.intoPb a := rfl
@[scoped simp] theorem spqrAuthApiWithMac_from_pb {F : ShaCompress} {mac : HmacFn}
    (pb : ProtoAuthenticator) : (spqrAuthApiWithMac F mac).from_pb pb = Authenticator.fromPb pb := rfl

attribute [scoped simp]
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

/-! ## Polynomial & Unchunked `from_pb` Weight Bounds -/

private theorem sum_map_add_const (xs : List Bytes) (c : Nat) :
    (xs.map (fun b => b.length + c)).sum = bytesSum xs + c * xs.length := by
  induction xs with
  | nil => simp [bytesSum]
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, bytesSum_cons, List.length_cons, Nat.mul_succ, ih]
    omega

private theorem encoderFromPbStateDecode_raw_le_weight {pb? : Option PolynomialEncoder}
    {enc : PolyEncoder} (h : encoderFromPbStateDecode spqrPolyApi pb? = .ok enc) :
    rawPolyEnc (protoPolyEncoderToPb enc.intoPb) ≤ optEncWeight pb? + 352 := by
  have hraw := encoderFromPbStateDecode_raw_le h
  unfold encoderFromPbStateDecode spqrPolyApi at h
  rcases pb? with _ | pb; · contradiction
  dsimp only [] at h; rcases except_bind_eq_ok h with ⟨res, h1, h2⟩
  have h1' := except_mapError_eq_ok_iff.mp (statesResult_ofPanic_eq_ok.mp h1)
  rcases res with _ | enc'; · contradiction
  cases h2
  have hpb : rawPolyEnc pb ≤ encWeight pb + 352 := by
    unfold PolyEncoder.fromPb at h1'
    split at h1'
    · split at h1'; · simp [pure, Except.pure] at h1'
      split at h1'; · simp [pure, Except.pure] at h1'
      rename_i _ h2p h3p
      have hpts : pb.pts.length = 16 := by
        simpa [pbToProtoPolyEncoder, NUM_POLYS, CHUNK_SIZE, bne_iff_ne] using h3p
      have hpolys : pb.polys.length = 0 := by
        cases hp : pb.polys with | nil => rfl | cons _ _ => simp [pbToProtoPolyEncoder, hp] at h2p
      simp only [rawPolyEnc, encWeight, sum_map_add_const, hpts, hpolys]; omega
    · split at h1'; swap; · simp [pure, Except.pure] at h1'
      rename_i h1p h2p
      have hpts : pb.pts.length = 0 := by
        cases hp : pb.pts with | nil => rfl | cons _ _ => simp [pbToProtoPolyEncoder, hp] at h1p
      have hpolys : pb.polys.length = 16 := by
        simpa [pbToProtoPolyEncoder, NUM_POLYS, CHUNK_SIZE, beq_iff_eq] using h2p
      simp only [rawPolyEnc, encWeight, sum_map_add_const, hpts, hpolys]; omega
  simp only [optRaw_some, optEncWeight, optWeight] at hraw ⊢; omega

private theorem decoderFromPbStateDecode_raw_le_weight {pb? : Option PolynomialDecoder}
    {dec : PolyDecoder} (h : decoderFromPbStateDecode spqrPolyApi pb? = .ok dec) :
    rawPolyDec (protoPolyDecoderToPb dec.intoPb) ≤ optDecWeight pb? + 352 := by
  have hraw := (decoderFromPbStateDecode_raw_le h).1
  unfold decoderFromPbStateDecode spqrPolyApi at h
  rcases pb? with _ | pb; · contradiction
  dsimp only [] at h; rcases except_bind_eq_ok h with ⟨res, h1, h2⟩
  have h1' := except_mapError_eq_ok_iff.mp (statesResult_ofPanic_eq_ok.mp h1)
  rcases res with _ | dec'; · contradiction
  cases h2
  have hpb : rawPolyDec pb ≤ decWeight pb + 352 := by
    unfold PolyDecoder.fromPb at h1'; split at h1'; · simp [pure, Except.pure] at h1'
    rename_i h1p
    have hpts : pb.pts.length = 16 := by
      simpa [pbToProtoPolyDecoder, NUM_POLYS, CHUNK_SIZE, bne_iff_ne] using h1p
    simp only [rawPolyDec, decWeight, sum_map_add_const, hpts]; omega
  simp only [optRaw_some, optDecWeight, optWeight] at hraw ⊢; omega

local macro "solve_uc_from_pb" fpb:ident ipb:ident raw:ident pb:ident h:ident : tactic => `(tactic| (
  unfold $fpb at $h:ident
  try (split at $h:ident <;> [skip; contradiction])
  cases hauth : ($pb:ident).auth <;> rw [hauth] at $h:ident
  · contradiction
  · have hinj := Except.ok.inj $h:ident; subst hinj
    unfold $ipb $raw
    simp only [spqrAuthApiWithMac, Option.map_some, optRaw_some, Authenticator.intoPb,
      Authenticator.fromPb, hauth, optAuthWeight, optWeight, rawAuth, authWeight]
    try simp only [Bool.and_eq_true, beq_iff_eq, ENCAPSULATION_KEY_SIZE, DECAPSULATION_KEY_SIZE,
      CIPHERTEXT1_SIZE, HEADER_SIZE, ENCAPSULATION_STATE_SIZE] at *
    omega))

local macro "decl_uc_from_pb" name:ident pbTy:ident stTy:ident fpb:ident ipb:ident raw:ident
    c:num : command =>
  `(private theorem $name {F : ShaCompress} {mac : HmacFn}
      {pb : $pbTy} {s : $stTy (spqrAuthApiWithMac F mac)}
      (h : $fpb (spqrAuthApiWithMac F mac) pb = .ok s) :
      $raw s.into_pb ≤ optAuthWeight pb.auth + $c := by
    solve_uc_from_pb $fpb $ipb $raw pb h)

decl_uc_from_pb ucKeysUnsampled_from_pb_le V1State.Unchunked.KeysUnsampled
  Unchunked.SendEk.KeysUnsampled Unchunked.SendEk.KeysUnsampled.from_pb
  Unchunked.SendEk.KeysUnsampled.into_pb rawUcKeysUnsampled 0
decl_uc_from_pb ucHeaderSent_from_pb_le V1State.Unchunked.HeaderSent
  Unchunked.SendEk.HeaderSent Unchunked.SendEk.HeaderSent.from_pb
  Unchunked.SendEk.HeaderSent.into_pb rawUcHeaderSent 3552
decl_uc_from_pb ucEkSent_from_pb_le V1State.Unchunked.EkSent
  Unchunked.SendEk.EkSent Unchunked.SendEk.EkSent.from_pb
  Unchunked.SendEk.EkSent.into_pb rawUcEkSent 2400
decl_uc_from_pb ucEkSentCt1Received_from_pb_le V1State.Unchunked.EkSentCt1Received
  Unchunked.SendEk.EkSentCt1Received Unchunked.SendEk.EkSentCt1Received.from_pb
  Unchunked.SendEk.EkSentCt1Received.into_pb rawUcEkSentCt1Received 3360
decl_uc_from_pb ucNoHeaderReceived_from_pb_le V1State.Unchunked.NoHeaderReceived
  Unchunked.SendCt.NoHeaderReceived Unchunked.SendCt.NoHeaderReceived.from_pb
  Unchunked.SendCt.NoHeaderReceived.into_pb rawUcNoHeaderReceived 0
decl_uc_from_pb ucHeaderReceived_from_pb_le V1State.Unchunked.HeaderReceived
  Unchunked.SendCt.HeaderReceived Unchunked.SendCt.HeaderReceived.from_pb
  Unchunked.SendCt.HeaderReceived.into_pb rawUcHeaderReceived 64
decl_uc_from_pb ucCt1Sent_from_pb_le V1State.Unchunked.Ct1Sent
  Unchunked.SendCt.Ct1Sent Unchunked.SendCt.Ct1Sent.from_pb
  Unchunked.SendCt.Ct1Sent.into_pb rawUcCt1Sent 3104
decl_uc_from_pb ucCt1SentEkReceived_from_pb_le V1State.Unchunked.Ct1SentEkReceived
  Unchunked.SendCt.Ct1SentEkReceived Unchunked.SendCt.Ct1SentEkReceived.from_pb
  Unchunked.SendCt.Ct1SentEkReceived.into_pb rawUcCt1SentEkReceived 4192
decl_uc_from_pb ucCt2Sent_from_pb_le V1State.Unchunked.Ct2Sent
  Unchunked.SendCt.Ct2Sent Unchunked.SendCt.Ct2Sent.from_pb
  Unchunked.SendCt.Ct2Sent.into_pb rawUcCt2Sent 0

/-! ## `statesFromPb` Weight Bound (0 `maxHeartbeats`) -/

private theorem statesFromPb_eq_ok {F : ShaCompress} {K : MlKem} {mac : HmacFn}
    {pb : V1State} {st0 : States spqrPolyApi (spqrAuthApiWithMac F mac)}
    (h : (spqrDepsWithMac F K mac).statesFromPb pb = .ok st0) :
    States.from_pb spqrPolyApi (spqrAuthApiWithMac F mac) pb = .ok st0 := by
  unfold spqrDepsWithMac SHARED.HookAuth.spqrDepsOfAuth liftStatesResult at h; dsimp only [] at h
  cases hs : States.from_pb spqrPolyApi (spqrAuthApiWithMac F mac) pb with
  | error e => rw [hs] at h; cases e <;> contradiction
  | ok s => rw [hs] at h; cases h; rfl

private theorem except_map_eq_ok {ε α β : Type} {f : α → β} {m : Except ε α} {b : β}
    (h : (f <$> m) = .ok b) : ∃ a, m = .ok a ∧ f a = b := by
  cases m with | error _ => nomatch h | ok a => exact ⟨a, rfl, Except.ok.inj h⟩

private theorem except_guard_ok {ε β : Type} {g : Except ε Unit} {body : Except ε β} {v : β}
    (h : (do let _ : Unit ← g; body) = .ok v) : body = .ok v := by
  cases g with | error _ => contradiction | ok _ => exact h

local macro "peel_opt_guard" h:ident : tactic => `(tactic| (
  dsimp +zetaHave only [] at $h:ident
  have $h:ident := by
    split at $h:ident
    · split at $h:ident
      · contradiction
      · exact except_guard_ok $h:ident
    · exact except_guard_ok $h:ident))

local macro "solve_ch_from_pb" fpb:ident ucLe:ident s:ident h:ident hinner:ident : tactic => `(tactic| (
  rcases except_map_eq_ok $h:ident with ⟨v, hv, heq⟩; subst heq
  unfold $fpb at hv
  try peel_opt_guard hv
  cases huc : ($s:ident).uc with
  | none => rw [huc] at hv; contradiction
  | some u =>
    rw [huc] at hv; dsimp only [Bind.bind, Except.bind] at hv
    rcases except_bind_eq_ok hv with ⟨uc, huc', hv⟩
    have := $ucLe huc'
    repeat' first
      | (rcases except_bind_eq_ok hv with ⟨enc, henc, hv'⟩
         have := encoderFromPbStateDecode_raw_le_weight henc
         have hv := hv'; clear hv')
      | (rcases except_bind_eq_ok hv with ⟨dec, hdec, hv'⟩
         have := decoderFromPbStateDecode_raw_le_weight hdec
         have hv := hv'; clear hv')
    cases hv
    simp [v1Weight, innerStateW, $hinner:ident, huc, optWeight] at *; omega))

theorem statesFromPb_raw_le_v1Weight {F : ShaCompress} {K : MlKem} {mac : HmacFn}
    {pb : V1State} {st0 : States spqrPolyApi (spqrAuthApiWithMac F mac)}
    (hfrom : (spqrDepsWithMac F K mac).statesFromPb pb = .ok st0) :
    rawV1State st0.into_pb ≤ v1Weight pb + 4800 := by
  have h := statesFromPb_eq_ok hfrom; unfold States.from_pb at h
  rcases hinner : pb.innerState with _ | inner <;> rw [hinner] at h
  · contradiction
  cases inner with
  | keysUnsampled s =>
    solve_ch_from_pb Chunked.SendEk.KeysUnsampled.from_pb ucKeysUnsampled_from_pb_le s h hinner
  | keysSampled s =>
    solve_ch_from_pb Chunked.SendEk.KeysSampled.from_pb ucHeaderSent_from_pb_le s h hinner
  | headerSent s =>
    solve_ch_from_pb Chunked.SendEk.HeaderSent.from_pb ucEkSent_from_pb_le s h hinner
  | ct1Received s =>
    solve_ch_from_pb Chunked.SendEk.Ct1Received.from_pb ucEkSentCt1Received_from_pb_le s h hinner
  | ekSentCt1Received s =>
    solve_ch_from_pb Chunked.SendEk.EkSentCt1Received.from_pb ucEkSentCt1Received_from_pb_le s h hinner
  | noHeaderReceived s =>
    solve_ch_from_pb Chunked.SendCt.NoHeaderReceived.from_pb ucNoHeaderReceived_from_pb_le s h hinner
  | headerReceived s =>
    solve_ch_from_pb Chunked.SendCt.HeaderReceived.from_pb ucHeaderReceived_from_pb_le s h hinner
  | ct1Sampled s =>
    solve_ch_from_pb Chunked.SendCt.Ct1Sampled.from_pb ucCt1Sent_from_pb_le s h hinner
  | ekReceivedCt1Sampled s =>
    solve_ch_from_pb Chunked.SendCt.EkReceivedCt1Sampled.from_pb ucCt1SentEkReceived_from_pb_le s h hinner
  | ct1Acknowledged s =>
    solve_ch_from_pb Chunked.SendCt.Ct1Acknowledged.from_pb ucCt1Sent_from_pb_le s h hinner
  | ct2Sampled s =>
    solve_ch_from_pb Chunked.SendCt.Ct2Sampled.from_pb ucCt2Sent_from_pb_le s h hinner

/-! ## `States.recv` Raw Size Growth Across All 11 Constructors -/

private theorem poly_liftM_eq_ok {ε α : Type} {f : ε → SpqrPanic} {r : Except ε α} {v : α}
    (h : (liftM (r.mapError f) : Except StatesPanic α) = .ok v) : r = .ok v := by
  dsimp only [liftM, monadLift, MonadLift.monadLift] at h
  exact except_mapError_eq_ok_iff.mp (liftSpqrPanic_eq_ok.mp h)

private theorem poly_ofPanic_eq_ok {ε α : Type} {f : ε → SpqrPanic} {r : Except ε α} {v : α}
    (h : StatesResult.ofPanic (r.mapError f) = .ok v) : r = .ok v :=
  except_mapError_eq_ok_iff.mp (statesResult_ofPanic_eq_ok.mp h)

private theorem send_ct2_encode_raw_le {F : ShaCompress} {K : MlKem} {mac : HmacFn}
    {uc : Unchunked.SendCt.Ct1SentEkReceived (spqrAuthApiWithMac F mac)}
    {uc2 : Unchunked.SendCt.Ct2Sent (spqrAuthApiWithMac F mac)}
    {ct2 macB : Bytes} {sendingCt2 : PolyEncoder} (hct2 : uc.send_ct2 K = .ok (uc2, ct2, macB))
    (henc2 : expectEncodeBytes spqrPolyApi "v1/chunked/send_ct.rs:162" (ct2 ++ macB) = .ok sendingCt2) :
    uc2 = { epoch := uc.epoch, auth := uc.auth } ∧
      rawPolyEnc (protoPolyEncoderToPb sendingCt2.intoPb) ≤ 512 := by
  unfold Unchunked.SendCt.Ct1SentEkReceived.send_ct2 at hct2; dsimp only [] at hct2
  rcases except_bind_eq_ok hct2 with ⟨ct2', hcap, hct2b⟩
  rcases except_bind_eq_ok hct2b with ⟨mac', hmac, hct2c⟩
  rcases Prod.mk.inj (Except.ok.inj hct2c) with ⟨huc2, h2⟩
  rcases Prod.mk.inj h2 with ⟨hct2_eq, hmac_eq⟩
  have hlen1 : ct2'.length = 128 := by
    unfold encaps2 at hcap; rcases except_bind_eq_ok hcap with ⟨_, _, hcap⟩
    dsimp only [] at hcap; split at hcap; swap; · contradiction
    cases hcap; exact List.Vector.toList_length _
  have hlen2 : mac'.length ≤ 32 := by
    have hm : macCtWithMac mac uc.auth uc.epoch (uc.ct1 ++ ct2') = .ok mac' :=
      liftSpqrPanic_eq_ok.mp hmac
    unfold macCtWithMac at hm; dsimp only at hm; split at hm; swap; · contradiction
    cases hm2 : mac uc.auth.macKey _ with
    | none => rw [hm2] at hm; contradiction
    | some tag =>
      rw [hm2] at hm; dsimp only [] at hm; split at hm; swap; · contradiction
      cases hm; exact List.length_take_le 32 tag
  rw [← hct2_eq, ← hmac_eq] at henc2
  have henc := expectEncodeBytes_raw_le_msg henc2
  rw [List.length_append] at henc; exact ⟨huc2.symm, by omega⟩

private theorem statesFromPb_headerSent_ptsNeeded {F : ShaCompress} {K : MlKem} {mac : HmacFn}
    {pb : V1State} {s0 : Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApiWithMac F mac)}
    (hfrom : (spqrDepsWithMac F K mac).statesFromPb pb = .ok (.headerSent s0)) :
    s0.receiving_ct1.ptsNeeded ≤ 480 := by
  have h := statesFromPb_eq_ok hfrom; unfold States.from_pb at h
  rcases hinner : pb.innerState with _ | inner <;> rw [hinner] at h
  · contradiction
  rcases inner with _ | _ | s | _ | _ | _ | _ | _ | _ | _ | _
  all_goals rcases except_map_eq_ok h with ⟨v, hv, ⟨⟩⟩
  unfold Chunked.SendEk.HeaderSent.from_pb at hv
  cases hrec : s.receivingCt1 with
  | none =>
    rw [hrec] at hv; dsimp only [Bind.bind, Except.bind] at hv
    cases huc : s.uc <;> rw [huc] at hv
    · contradiction
    · dsimp only [Bind.bind, Except.bind] at hv
      rcases except_bind_eq_ok hv with ⟨_, _, hv2⟩
      rcases except_bind_eq_ok hv2 with ⟨_, _, hv3⟩; contradiction
  | some d0 =>
    rw [hrec] at hv; dsimp only [] at hv; split at hv; · contradiction
    rename_i hchk
    have hd_pts : d0.ptsNeeded.toNat = CIPHERTEXT1_SIZE / 2 := by simpa [bne_iff_ne] using hchk
    cases huc : s.uc <;> rw [huc] at hv
    · contradiction
    · dsimp only [Bind.bind, Except.bind] at hv
      rcases except_bind_eq_ok hv with ⟨_, _, hv2⟩
      rcases except_bind_eq_ok hv2 with ⟨_, _, hv3⟩
      rcases except_bind_eq_ok hv3 with ⟨dec, hdec, hv4⟩; cases hv4
      rcases decoderFromPbStateDecode_raw_le hdec with ⟨_, d, hd, hpts⟩
      cases hd; simp only [hpts, hd_pts, CIPHERTEXT1_SIZE]; omega

local macro "peel_recv_prefix" h:ident : tactic => `(tactic| (
  unfold States.recv at $h:ident; dsimp only [] at $h:ident
  split at $h:ident <;> [contradiction; skip]
  split at $h:ident; · (cases $h:ident; simp)))

private theorem states_recv_raw_le {F : ShaCompress} {K : MlKem} {mac : HmacFn}
    {pb : V1State} {st0 : States spqrPolyApi (spqrAuthApiWithMac F mac)}
    {sckaMsg : Message spqrPolyApi} {recvOut : V1Recv spqrPolyApi (spqrAuthApiWithMac F mac)}
    (hfrom : (spqrDepsWithMac F K mac).statesFromPb pb = .ok st0)
    (h : st0.recv K sckaMsg = .ok recvOut) :
    rawV1State recvOut.state.into_pb ≤ rawV1State st0.into_pb + 1200 := by
  cases st0 with
  | keysUnsampled s0 | headerReceived s0 =>
    unfold States.recv at h; dsimp only [] at h; split at h <;> [contradiction; skip]
    cases h; simp
  | keysSampled s0 =>
    peel_recv_prefix h; split at h; swap; · (cases h; simp)
    rcases except_bind_eq_ok h with ⟨s', h1, h2⟩; rw [statesResult_ofPanic_eq_ok] at h1; cases h2
    unfold Chunked.SendEk.KeysSampled.recv_ct1_chunk at h1; dsimp only [] at h1
    split at h1 <;> [contradiction; skip]
    rcases except_bind_eq_ok h1 with ⟨dec0, hdec0, h1b⟩
    rcases except_bind_eq_ok h1b with ⟨dec1, hadd, h1c⟩
    rcases except_bind_eq_ok h1c with ⟨enc0, henc0, h1d⟩; cases h1d
    have := (expectDecoderNew_raw_le hdec0).1
    have := PolyDecoder.addChunk_raw_le (poly_liftM_eq_ok hadd)
    have := expectEncodeBytes_raw_le_msg henc0
    simp [Unchunked.SendEk.HeaderSent.send_ek] at this ⊢; omega
  | headerSent s0 =>
    have hpts := statesFromPb_headerSent_ptsNeeded hfrom
    peel_recv_prefix h; split at h; swap; · (cases h; simp)
    rcases except_bind_eq_ok h with ⟨res, h1, h2⟩; rw [statesResult_ofPanic_eq_ok] at h1
    unfold Chunked.SendEk.HeaderSent.recv_ct1_chunk at h1; split at h1 <;> [contradiction; skip]
    rcases except_bind_eq_ok h1 with ⟨dec1, hadd, h1b⟩
    rcases except_bind_eq_ok h1b with ⟨decoded?, hmsg, h1c⟩
    have hadd' := poly_liftM_eq_ok hadd
    have := PolyDecoder.addChunk_raw_le hadd'
    have hadd_pts := PolyDecoder.addChunk_ptsNeeded hadd'
    cases decoded? with
    | none => cases h1c; cases h2; simp; omega
    | some decoded =>
      rcases except_bind_eq_ok h1c with ⟨uc, huc, h1d⟩; cases h1d; cases h2
      unfold Unchunked.SendEk.EkSent.recv_ct1 at huc; split at huc <;> [contradiction; skip]
      cases huc
      have hdec_len := PolyDecoder.decodedMessage_length (poly_liftM_eq_ok hmsg)
      simp [hdec_len, hadd_pts]; omega
  | ct1Received s0 =>
    peel_recv_prefix h; split at h; swap; · (cases h; simp)
    rcases except_bind_eq_ok h with ⟨s', h1, h2⟩; rw [statesResult_ofPanic_eq_ok] at h1; cases h2
    unfold Chunked.SendEk.Ct1Received.recv_ct2_chunk at h1; split at h1 <;> [contradiction; skip]
    rcases except_bind_eq_ok h1 with ⟨dec0, hdec0, h1b⟩
    rcases except_bind_eq_ok h1b with ⟨dec1, hadd, h1c⟩; cases h1c
    have := (expectDecoderNew_raw_le hdec0).1
    have := PolyDecoder.addChunk_raw_le (poly_liftM_eq_ok hadd); simp; omega
  | ekSentCt1Received s0 =>
    peel_recv_prefix h; split at h; swap; · (cases h; simp)
    rcases except_bind_eq_ok h with ⟨res, h1, h2⟩
    unfold Chunked.SendEk.EkSentCt1Received.recv_ct2_chunk at h1; dsimp only [] at h1
    split at h1 <;> [contradiction; skip]
    rcases except_bind_eq_ok h1 with ⟨dec1, hadd, h1b⟩
    rcases except_bind_eq_ok h1b with ⟨decoded?, _, h1c⟩
    have := PolyDecoder.addChunk_raw_le (poly_ofPanic_eq_ok hadd)
    cases decoded? with
    | none => cases h1c; cases h2; simp; omega
    | some ct2Full =>
      dsimp only [] at h1c; split at h1c <;> [contradiction; skip]
      rcases except_bind_eq_ok h1c with ⟨⟨uc, sec⟩, huc, h1d⟩
      rcases except_bind_eq_ok h1d with ⟨receivingHdr, hdec0, h1e⟩
      rw [statesResult_ofPanic_eq_ok] at hdec0; cases h1e; cases h2
      unfold Unchunked.SendEk.EkSentCt1Received.recv_ct2 at huc; dsimp only [] at huc
      rcases except_bind_eq_ok huc with ⟨ss0, _, huc⟩
      rcases except_bind_eq_ok huc with ⟨ss, _, huc⟩
      rcases except_bind_eq_ok huc with ⟨auth, hauth, huc3⟩
      rcases except_bind_eq_ok huc3 with ⟨verifyRes, _, huc4⟩
      unfold spqrAuthApiWithMac at hauth; dsimp only [StatesResult.ofPanic] at hauth; cases hauth
      rcases verifyRes with _ | ⟨⟩; · contradiction
      dsimp only [] at huc4; split at huc4 <;> [contradiction; skip]
      rcases Prod.mk.inj (Except.ok.inj huc4) with ⟨rfl, _⟩
      have := Authenticator.update_rawAuth_le F s0.uc.auth s0.uc.epoch ss
      have := (expectDecoderNew_raw_le hdec0).1; simp [spqrAuthApiWithMac]; omega
  | noHeaderReceived s0 =>
    peel_recv_prefix h; split at h; swap; · (cases h; simp)
    rcases except_bind_eq_ok h with ⟨res, h1, h2⟩
    unfold Chunked.SendCt.NoHeaderReceived.recv_hdr_chunk at h1; dsimp only [] at h1
    split at h1 <;> [contradiction; skip]
    rcases except_bind_eq_ok h1 with ⟨dec1, hadd, h1b⟩
    rcases except_bind_eq_ok h1b with ⟨decoded?, _, h1c⟩
    have := PolyDecoder.addChunk_raw_le (poly_ofPanic_eq_ok hadd)
    cases decoded? with
    | none => cases h1c; cases h2; simp; omega
    | some hdrFull =>
      dsimp only [] at h1c; split at h1c <;> [contradiction; skip]
      rcases except_bind_eq_ok h1c with ⟨receivingEkRes, hek0, h1d⟩
      rcases except_bind_eq_ok h1d with ⟨uc, huc, h1e⟩
      have hek0' : PolyDecoder.new ENCAPSULATION_KEY_SIZE = .ok receivingEkRes := by
        unfold spqrPolyApi at hek0; dsimp only at hek0; exact poly_ofPanic_eq_ok hek0
      rcases receivingEkRes with _ | receivingEk; · contradiction
      cases h1e; cases h2
      unfold Unchunked.SendCt.NoHeaderReceived.recv_header at huc
      split at huc <;> [contradiction; skip]
      rcases except_bind_eq_ok huc with ⟨verifyRes, _, huc2⟩
      rcases verifyRes with _ | ⟨⟩; · contradiction
      cases huc2; have := PolyDecoder.new_raw_le hek0'; simp [HEADER_SIZE]; omega
  | ct1Sampled s0 =>
    peel_recv_prefix h; split at h; · (cases h; simp)
    rcases except_bind_eq_ok h with ⟨res, h1, h2⟩
    unfold Chunked.SendCt.Ct1Sampled.recv_ek_chunk at h1; dsimp only [] at h1
    rcases except_bind_eq_ok h1 with ⟨receivingEk, hadd_c, h1b⟩
    rcases except_bind_eq_ok h1b with ⟨decoded?, _, h1c⟩
    have := PolyDecoder.addChunk_raw_le (poly_ofPanic_eq_ok hadd_c)
    cases decoded? with
    | none => dsimp only [] at h1c; split at h1c <;> (cases h1c; cases h2; simp; omega)
    | some decoded =>
      dsimp only [] at h1c; rcases except_bind_eq_ok h1c with ⟨uc, huc, h1d⟩
      unfold Unchunked.SendCt.Ct1Sent.recv_ek at huc; split at huc <;> [contradiction; skip]
      split at huc <;> [skip; contradiction]; rename_i hek_match; cases huc
      have hek_len := ek_matches_header_length hek_match; split at h1d
      · rcases except_bind_eq_ok h1d with ⟨⟨uc2, ct2, macB⟩, hct2, h1e⟩
        rcases except_bind_eq_ok h1e with ⟨sendingCt2, henc2, h1f⟩
        rw [statesResult_ofPanic_eq_ok] at hct2 henc2; cases h1f; cases h2
        rcases send_ct2_encode_raw_le hct2 henc2 with ⟨rfl, _⟩; simp; omega
      · cases h1d; cases h2; simp [hek_len]; omega
  | ekReceivedCt1Sampled s0 =>
    peel_recv_prefix h
    have hcases : ((do
        let s' ← StatesResult.ofPanic (s0.recv_ct1_ack K sckaMsg.epoch)
        Except.ok { key := none, state := States.ct2Sampled s' }) :
          StatesResult (V1Recv spqrPolyApi (spqrAuthApiWithMac F mac))) = .ok recvOut ∨
        recvOut = { key := none, state := .ekReceivedCt1Sampled s0 } := by
      split at h <;> simp only [Bool.false_eq_true, ↓reduceIte] at h
      · exact Or.inl h
      · exact Or.inl h
      · exact Or.inr (Except.ok.inj h).symm
    rcases hcases with h | rfl
    · rcases except_bind_eq_ok h with ⟨s', h1, h2⟩; rw [statesResult_ofPanic_eq_ok] at h1; cases h2
      unfold Chunked.SendCt.EkReceivedCt1Sampled.recv_ct1_ack at h1; dsimp only [] at h1
      split at h1 <;> [contradiction; skip]
      rcases except_bind_eq_ok h1 with ⟨⟨uc2, ct2, macB⟩, hct2, h1b⟩
      rcases except_bind_eq_ok h1b with ⟨sendingCt2, henc2, h1c⟩; cases h1c
      rcases send_ct2_encode_raw_le hct2 henc2 with ⟨rfl, _⟩; simp; omega
    · simp
  | ct1Acknowledged s0 =>
    peel_recv_prefix h; split at h; · (cases h; simp)
    rcases except_bind_eq_ok h with ⟨res, h1, h2⟩
    unfold Chunked.SendCt.Ct1Acknowledged.recv_ek_chunk at h1; dsimp only [] at h1
    rcases except_bind_eq_ok h1 with ⟨receivingEk, hadd_c, h1b⟩
    rcases except_bind_eq_ok h1b with ⟨decoded?, _, h1c⟩
    have := PolyDecoder.addChunk_raw_le (poly_ofPanic_eq_ok hadd_c)
    cases decoded? with
    | none => cases h1c; cases h2; simp; omega
    | some decoded =>
      dsimp only [] at h1c; rcases except_bind_eq_ok h1c with ⟨uc, huc, h1d⟩
      rcases except_bind_eq_ok h1d with ⟨⟨uc2, ct2, macB⟩, hct2, h1e⟩
      rcases except_bind_eq_ok h1e with ⟨sendingCt2, henc2, h1f⟩
      rw [statesResult_ofPanic_eq_ok] at hct2 henc2; cases h1f; cases h2
      unfold Unchunked.SendCt.Ct1Sent.recv_ek at huc; split at huc <;> [contradiction; skip]
      split at huc <;> [skip; contradiction]; cases huc
      rcases send_ct2_encode_raw_le hct2 henc2 with ⟨rfl, _⟩; simp; omega
  | ct2Sampled s0 =>
    unfold States.recv at h; dsimp only [] at h; split at h; swap; · (cases h; simp)
    split at h <;> [skip; contradiction]
    rcases except_bind_eq_ok h with ⟨s', h1, h2⟩; rw [statesResult_ofPanic_eq_ok] at h1; cases h2
    unfold Chunked.SendCt.Ct2Sampled.recv_next_epoch Unchunked.SendCt.Ct2Sent.recv_next_epoch at h1
    dsimp only [] at h1; rcases except_bind_eq_ok h1 with ⟨uc, huc, h1b⟩; cases h1b
    split at huc <;> [contradiction; skip]; split at huc <;> [contradiction; skip]
    cases huc; simp; omega

/-! ## `initInner`, `PrenegotiatedStep`, and `spqr_recv_v1_length_le` -/

private theorem initInner_v1Weight_le {F : ShaCompress} {K : MlKem} {mac : HmacFn}
    {v : Version} {dir : Direction} {authKey : Bytes} {pb : V1State}
    (h : initInner (spqrDepsWithMac F K mac) v dir authKey = .ok (some pb)) :
    v1Weight pb ≤ 488 := by
  unfold initInner at h
  rcases v with _ | _; · simp at h
  rcases except_map_eq_ok h with ⟨v1pb, hv1, heq⟩; cases heq
  unfold spqrDepsWithMac SHARED.HookAuth.spqrDepsOfAuth liftStatesResult at hv1
  dsimp only [Functor.map, Except.map] at hv1
  have haw : ∀ a, authWeight a ≤ rawAuth a := fun _ => Nat.le_refl _
  have hdw : ∀ d, decWeight d ≤ rawPolyDec d := fun d => by
    simp only [rawPolyDec, decWeight, sum_map_add_const]; omega
  cases dir with
  | a2b =>
    rcases ha : States.init_a spqrPolyApi (spqrAuthApiWithMac F mac) authKey with _ | st <;>
      rw [ha] at hv1
    · contradiction
    cases hv1
    unfold States.init_a Chunked.SendEk.KeysUnsampled.new Unchunked.SendEk.KeysUnsampled.new
      spqrAuthApiWithMac at ha; dsimp only [Bind.bind, Except.bind] at ha; cases ha
    have := Authenticator.new_rawAuth_le F authKey 1#64
    have := haw (Authenticator.new F authKey 1#64).intoPb
    simp [spqrAuthApiWithMac, v1Weight, innerStateW, optAuthWeight, optWeight]; omega
  | b2a =>
    rcases hb : States.init_b spqrPolyApi (spqrAuthApiWithMac F mac) authKey with _ | st <;>
      rw [hb] at hv1
    · contradiction
    cases hv1; unfold States.init_b at hb; rcases except_bind_eq_ok hb with ⟨s, hs, hst⟩; cases hst
    unfold Chunked.SendCt.NoHeaderReceived.new Unchunked.SendCt.NoHeaderReceived.new at hs
    rcases except_bind_eq_ok hs with ⟨decRes, hdec, hs1⟩
    rcases except_bind_eq_ok hs1 with ⟨uc, huc, h2⟩
    unfold spqrAuthApiWithMac at huc; dsimp only [Bind.bind, Except.bind] at huc; cases huc
    have hdec' := poly_decoderNew_liftM_eq_ok hdec
    rcases decRes with _ | dec; · contradiction
    cases h2
    have := Authenticator.new_rawAuth_le F authKey 1#64
    have := haw (Authenticator.new F authKey 1#64).intoPb
    have := PolyDecoder.new_raw_le hdec'; have := hdw (protoPolyDecoderToPb dec.intoPb)
    simp [spqrAuthApiWithMac, v1Weight, innerStateW, optAuthWeight, optDecWeight, optWeight]; omega

private theorem chain_recvKey_params_eq {hkdf : HkdfFn} {c1 c2 : Chain} {ep : Epoch}
    {idx : BitVec 32} {out : Bytes} (h : c1.recvKey hkdf ep idx = .ok (c2, out)) :
    c2.params = c1.params := by
  unfold Chain.recvKey at h; split at h
  · rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, _⟩; rfl
  · rcases except_bind_eq_ok h with ⟨epochIndex, _, h⟩; dsimp only at h
    cases hget : c1.links[epochIndex]? with
    | none => simp [hget] at h
    | some link =>
      rw [hget] at h; dsimp only [Bind.bind, Except.bind] at h
      rcases except_bind_eq_ok h with ⟨⟨recv', out'⟩, _, h⟩
      rcases Prod.mk.inj (Except.ok.inj h) with ⟨rfl, rfl⟩; rfl

private theorem spqr_recv_v1_growth (F : ShaCompress) (K : MlKem) (mac : HmacFn) (st : Bytes)
    (prenegotiatedStatePb statePb : PqRatchetStatePB (spqrDepsWithMac F K mac).V1StatePB)
    (pb : (spqrDepsWithMac F K mac).V1StatePB) (st0 st1 : (spqrDepsWithMac F K mac).States)
    (sckaMsg : (spqrDepsWithMac F K mac).MessageV1) (key : Option EpochSecret)
    (chain0 chain1 chain2 : Chain) (msgKeyEpoch : Epoch) (idx : BitVec 32) (msgKey : Bytes)
    (hb : SpqrOooBounded st) (hlen : st.length < 2 ^ 32)
    (hdec : decodeState (spqrDepsWithMac F K mac) st = .ok prenegotiatedStatePb)
    (hpre : PrenegotiatedStep F K mac prenegotiatedStatePb statePb) (hinner : statePb.inner = some pb)
    (hfrom : (spqrDepsWithMac F K mac).statesFromPb pb = .ok st0)
    (hstep : (spqrDepsWithMac F K mac).statesRecv st0 sckaMsg = .ok (key, st1))
    (hcf : chainFrom (spqrHkdfWith F) statePb.chain statePb.versionNegotiation = .ok chain0)
    (hadd : recvAddEpochOpt (spqrHkdfWith F) chain0 key = .ok chain1)
    (hrk : chain1.recvKey (spqrHkdfWith F) msgKeyEpoch idx = .ok (chain2, msgKey)) :
    let out := (spqrDepsWithMac F K mac).encodeState {
      inner := some ((spqrDepsWithMac F K mac).statesIntoPb st1)
      versionNegotiation := none
      chain := some chain2.intoPb
    }
    SpqrOooBounded out ∧ out.length ≤ st.length + 2^17 := by
  have hdec_w := decodeState_weight_le F K mac st prenegotiatedStatePb hdec
  have hbo := statePbOooBounded_of_decodeState F K mac st prenegotiatedStatePb hb hdec
  have hc0 : v1Weight pb + chainWeight chain0.intoPb ≤ st.length + 700 ∧
      chain0.params.maxOooKeysOrDefault.toNat ≤ 2000 := by
    cases hpre with
    | equal =>
      rw [hinner] at hdec_w; dsimp only [] at hdec_w
      rcases chainFrom_weight_and_ooo hbo.1 hbo.2 hcf with ⟨hcw, hcooo⟩
      exact ⟨by omega, hcooo⟩
    | less vn v dir inner' chain' hvn hdir hinit hcf_pre =>
      dsimp only [] at hinner hcf; cases hinner
      have hv1 := initInner_v1Weight_le hinit
      have hv_ooo : ∀ vpb ∈ (some vn : Option VersionNegotiationPB),
          ∀ p ∈ vpb.chainParams, p.maxOooKeysOrDefault.toNat ≤ 2000 := by
        intro vpb hvpb p hp; cases hvpb; exact hbo.2 vn (by simp [hvn]) p hp
      rcases chainFrom_weight_and_ooo hbo.1 hv_ooo hcf_pre with ⟨hc'w, hc'ooo⟩
      unfold chainFrom at hcf
      have hc0_w := chain_fromPb_weight_eq hcf
      have hc0_p := chain_fromPb_params chain'.intoPb chain0 hcf
      have hc0_peq : chain0.params = chain'.params := (Option.some.inj hc0_p).symm
      rw [hvn] at hdec_w; simp only [optVnWeight, optWeight] at hdec_w
      exact ⟨by omega, by rw [hc0_peq]; exact hc'ooo⟩
  rcases hc0 with ⟨hc0_w, hc0_ooo⟩
  have hc1 : chainWeight chain1.intoPb ≤ chainWeight chain0.intoPb + 206 ∧
      chain1.params.maxOooKeysOrDefault.toNat ≤ 2000 := by
    unfold recvAddEpochOpt at hadd
    cases key with
    | none => cases hadd; exact ⟨by omega, hc0_ooo⟩
    | some es =>
      have hadd' := SpqrApiResult.ofChainPanic_eq_ok.mp hadd
      exact ⟨chain_addEpoch_weight_le hadd',
        by rw [chain_addEpoch_params _ _ _ _ hadd']; exact hc0_ooo⟩
  have hc2_w := chain_recvKey_weight_le hc1.2 hrk
  have hfrom_w := statesFromPb_raw_le_v1Weight hfrom
  have hrecv_w : rawV1State st1.into_pb ≤ rawV1State st0.into_pb + 1200 := by
    unfold spqrDepsWithMac SHARED.HookAuth.spqrDepsOfAuth liftStatesResult at hstep; dsimp only [] at hstep
    cases hr : st0.recv K sckaMsg with
    | error e => rw [hr] at hstep; cases e <;> contradiction
    | ok recvOut =>
      rw [hr] at hstep; rcases Prod.mk.inj (Except.ok.inj hstep) with ⟨_, rfl⟩
      exact states_recv_raw_le hfrom hr
  have hle : ((spqrDepsWithMac F K mac).encodeState {
      inner := some ((spqrDepsWithMac F K mac).statesIntoPb st1)
      versionNegotiation := none, chain := some chain2.intoPb }).length ≤ st.length + 2^17 := by
    change (PqRatchetState.encodeRaw {
      versionNegotiation := none, chain := some chain2.intoPb, inner := some (.v1 st1.into_pb)
    }).length ≤ st.length + 2^17
    unfold PqRatchetState.encodeRaw PqRatchetState.Inner.encode; dsimp only []
    rw [List.length_append, List.length_append]
    have := vnPB_encodeOptMessage_length_le none
    have := chainPB_encodeOptMessage_length_le chain2.intoPb
    have := encodeMessage_length_le V1State.encodeRaw 3#32 st1.into_pb
    have := v1State_encodeRaw_length_le st1.into_pb
    simp only [optVnWeight, optWeight] at *; omega
  refine ⟨GrowthOoo.ooo_of_decodeState (m := pbToPqRatchetState {
    inner := some ((spqrDepsWithMac F K mac).statesIntoPb st1)
    versionNegotiation := none, chain := some chain2.intoPb
  }) (Nat.lt_of_le_of_lt hle (by omega)) (fun ch hch p hp => by
    cases hch; cases hp; rw [chain_recvKey_params_eq hrk]; exact hc1.2)
    (fun _ h => nomatch h), hle⟩

private theorem spqr_recv_greater_growth (F : ShaCompress) (K : MlKem) (mac : HmacFn) (st : Bytes)
    (prenegotiatedStatePb : PqRatchetStatePB (spqrDepsWithMac F K mac).V1StatePB)
    (chain0 chain1 : Chain) (rawKey : Bytes) (idx : BitVec 32)
    (hb : SpqrOooBounded st) (hlen : st.length < 2 ^ 32)
    (hdec : decodeState (spqrDepsWithMac F K mac) st = .ok prenegotiatedStatePb)
    (hcf : chainFrom (spqrHkdfWith F) prenegotiatedStatePb.chain
      prenegotiatedStatePb.versionNegotiation = .ok chain0)
    (hrk : chain0.recvKey (spqrHkdfWith F) 0#64 idx = .ok (chain1, rawKey)) :
    let outSt := (spqrDepsWithMac F K mac).encodeState {
      chain := some chain1.intoPb
      versionNegotiation := prenegotiatedStatePb.versionNegotiation
      inner := prenegotiatedStatePb.inner
    }
    SpqrOooBounded outSt ∧ outSt.length ≤ st.length + 2^17 := by
  have hd := decodeState_fullWeight_le F K mac st prenegotiatedStatePb hdec
  rcases statePbOooBounded_of_decodeState F K mac st prenegotiatedStatePb hb hdec with
    ⟨hc_ooo, hvn_ooo⟩
  rcases chainFrom_weight_and_ooo hc_ooo hvn_ooo hcf with ⟨hcf_w, hooo0⟩
  have hrk_w := chain_recvKey_weight_le hooo0 hrk
  have hle : ((spqrDepsWithMac F K mac).encodeState {
      chain := some chain1.intoPb
      versionNegotiation := prenegotiatedStatePb.versionNegotiation
      inner := prenegotiatedStatePb.inner
    }).length ≤ st.length + 2^17 := by
    change (PqRatchetState.encodeRaw (pbToPqRatchetState {
      chain := some chain1.intoPb
      versionNegotiation := prenegotiatedStatePb.versionNegotiation
      inner := prenegotiatedStatePb.inner
    })).length ≤ st.length + 2^17
    unfold PqRatchetState.encodeRaw pbToPqRatchetState; simp only [List.length_append]
    have := vnPB_encodeOptMessage_length_le prenegotiatedStatePb.versionNegotiation
    have := chainPB_encodeOptMessage_length_le chain1.intoPb
    cases hinner : prenegotiatedStatePb.inner with
    | none => simp only [hinner, Option.map, optWeight, List.length_nil] at hd ⊢; omega
    | some v =>
      rw [hinner] at hd; dsimp only [Option.map, PqRatchetState.Inner.encode, optWeight] at hd ⊢
      have := encodeMessage_length_le V1State.encodeRaw 3#32 v
      have := v1State_encodeRaw_le_fullWeight v; omega
  refine ⟨GrowthOoo.ooo_of_decodeState (m := pbToPqRatchetState {
    chain := some chain1.intoPb
    versionNegotiation := prenegotiatedStatePb.versionNegotiation
    inner := prenegotiatedStatePb.inner
  }) (Nat.lt_of_le_of_lt hle (by omega)) (fun ch hch p hp => by
    cases hch; cases hp; rw [chain_recvKey_params_eq hrk]; exact hooo0) hvn_ooo, hle⟩

private theorem except_ite_error_eq_ok {ε α : Type} {c : Prop} [Decidable c]
    {e : ε} {b : Except ε α} {y : α} (h : (if c then Except.error e else b) = Except.ok y) :
    b = Except.ok y := by split at h <;> [cases h; exact h]

private theorem except_ite_or {ε α : Type} {c : Prop} [Decidable c]
    {a b : Except ε α} {y : α} (h : (if c then a else b) = Except.ok y) :
    a = Except.ok y ∨ b = Except.ok y := by split at h <;> [exact Or.inl h; exact Or.inr h]

local macro "finish_v1_branch" statePb:term "," hpre:term "," hrecv:ident : tactic => `(tactic| (
  cases hinner : ($statePb).inner with
  | none =>
    try dsimp only at hinner
    rw [hinner] at $hrecv:ident; cases $hrecv:ident; exact ⟨spqrOooBounded_nil, Nat.zero_le _⟩
  | some pb =>
    try dsimp only at hinner
    rw [hinner] at $hrecv:ident
    rcases except_bind_eq_ok $hrecv:ident with ⟨sckaMsg, _, $hrecv:ident⟩
    rcases except_bind_eq_ok $hrecv:ident with ⟨st0, hfrom, $hrecv:ident⟩
    rcases except_bind_eq_ok $hrecv:ident with ⟨⟨key, st1⟩, hstep, $hrecv:ident⟩
    have $hrecv:ident := except_ite_error_eq_ok $hrecv:ident
    rcases except_bind_eq_ok $hrecv:ident with ⟨chain0, hcf, $hrecv:ident⟩
    cases key with
    | none =>
      try dsimp only [pure_bind_except] at $hrecv:ident
      rcases except_bind_eq_ok $hrecv:ident with ⟨⟨chain2, msgKey⟩, hrk, $hrecv:ident⟩
      cases $hrecv:ident
      exact spqr_recv_v1_growth _ _ _ _ _ ($statePb) pb st0 st1 sckaMsg none chain0 chain0 chain2
        _ _ msgKey ‹_› ‹_› ‹_› ($hpre) hinner hfrom hstep
        (SpqrApiResult.ofError_eq_ok.mp hcf) rfl (SpqrApiResult.ofChainResult_eq_ok.mp hrk)
    | some es =>
      rcases except_bind_eq_ok $hrecv:ident with ⟨chain1, hadd, $hrecv:ident⟩
      rcases except_bind_eq_ok $hrecv:ident with ⟨⟨chain2, msgKey⟩, hrk, $hrecv:ident⟩
      cases $hrecv:ident
      exact spqr_recv_v1_growth _ _ _ _ _ ($statePb) pb st0 st1 sckaMsg (some es) chain0 chain1
        chain2 _ _ msgKey ‹_› ‹_› ‹_› ($hpre) hinner hfrom hstep
        (SpqrApiResult.ofError_eq_ok.mp hcf) hadd (SpqrApiResult.ofChainResult_eq_ok.mp hrk)))

/-- `spqrRecvB` preserves `SpqrOooBounded` and grows the serialized SPQR state by at most `2^17`
bytes. -/
theorem spqr_recv_growth (F : ShaCompress) (K : MlKem) (mac : HmacFn) (st msg st' : Bytes)
    (k? : Option Bytes) (hb : SpqrOooBounded st) (hlen : st.length < 2 ^ 32)
    (h : spqrRecvB F K mac st msg = some (st', k?)) :
    SpqrOooBounded st' ∧ st'.length ≤ st.length + 2^17 := by
  unfold spqrRecvB spqrV1RecvWithMac toSpqrRecvModel at h
  cases hrecv : recv (spqrDepsWithMac F K mac) (spqrHkdfWith F) st msg with
  | error e => cases e <;> simp [hrecv] at h
  | ok r =>
    rcases r with ⟨r_state, r_key⟩; simp [hrecv] at h; rcases h with ⟨rfl, rfl⟩
    unfold recv at hrecv
    rcases except_bind_eq_ok hrecv with ⟨mp, hpre, hrecv⟩
    rcases except_bind_eq_ok hrecv with ⟨prePb, hdec, hrecv⟩
    have hdec' := SpqrApiResult.ofError_eq_ok.mp hdec
    dsimp only [] at hrecv
    apply except_ite_error_eq_ok at hrecv; apply except_ite_error_eq_ok at hrecv
    rcases except_ite_or hrecv with hrecv | hrecv
    · cases hrecv; exact ⟨spqrOooBounded_nil, Nat.zero_le _⟩
    · rcases except_ite_or hrecv with hrecv | hrecv
      · rcases except_bind_eq_ok hrecv with ⟨chain0, hcf, hrecv⟩
        rcases except_bind_eq_ok hrecv with ⟨⟨chain1, rawKey⟩, hrk, hrecv⟩
        cases hrecv
        exact spqr_recv_greater_growth F K mac st prePb chain0 chain1 rawKey mp.index hb hlen
          hdec' (SpqrApiResult.ofError_eq_ok.mp hcf) (SpqrApiResult.ofChainResult_eq_ok.mp hrk)
      · rcases except_ite_or hrecv with hrecv | hrecv
        · try dsimp only [pure_bind_except] at hrecv
          finish_v1_branch prePb, PrenegotiatedStep.equal, hrecv
        · rcases except_ite_or hrecv with hrecv | hrecv
          · dsimp only [Bind.bind, Except.bind] at hrecv; contradiction
          · cases hvn : prePb.versionNegotiation with
            | none => rw [hvn] at hrecv; simp [Bind.bind, Except.bind] at hrecv
            | some vn =>
              rw [hvn] at hrecv; try dsimp only [pure_bind_except] at hrecv
              cases hv : Version.fromU8? mp.version with
              | none => rw [hv] at hrecv; simp [Bind.bind, Except.bind] at hrecv
              | some v =>
                rw [hv] at hrecv; try dsimp only [pure_bind_except] at hrecv
                cases hdir : Direction.fromI32? vn.direction with
                | none => rw [hdir] at hrecv; simp [Bind.bind, Except.bind] at hrecv
                | some dir =>
                  rw [hdir] at hrecv; try dsimp only [pure_bind_except] at hrecv
                  rcases except_bind_eq_ok hrecv with ⟨inner', hinit, hrecv⟩
                  rcases except_bind_eq_ok hrecv with ⟨chain', hcf_less, hrecv⟩
                  try dsimp only [pure_bind_except] at hrecv
                  finish_v1_branch
                    ({ inner := inner', versionNegotiation := none, chain := some chain'.intoPb } :
                      PqRatchetStatePB (spqrDepsWithMac F K mac).V1StatePB),
                    (PrenegotiatedStep.less vn v dir inner' chain' hvn hdir
                      (SpqrApiResult.ofPanic_eq_ok.mp hinit)
                      (SpqrApiResult.ofError_eq_ok.mp hcf_less)),
                    hrecv

end Symbolic.Swarm.TRREF.GrowthRecvPure
