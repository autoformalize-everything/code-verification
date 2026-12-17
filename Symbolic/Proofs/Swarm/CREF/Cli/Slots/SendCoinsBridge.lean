/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Cli.RecordBridge -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.SendWire.WhisperPureA -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.SendRetCoinsCliPureA -- proof-setup: allow-public-import

/-!
# Send Coin-Prefix and Pending-Flag Bridges

Relates the 64-byte CLI randomness of a `send` call to the variable-length hardware RNG draw
(`0`, `32`, or `64` bytes via `trSendDrawSizeOf`), and characterizes `PureRecPending` and
`SingleSession` on `encodeRecordUnderExtras` under `PqxdhPartyInSpecDomain`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.CREF.Cli.Slots
open Symbolic.Swarm.CREF.CliPure

open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (MachineEvent)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification.E2E
open CryptoVerification.SignalSession
open Proofs.libsignal.SR (AesW)
open Symbolic.Swarm.TRREF.SpqrSemOf
open Symbolic.Swarm.CREF.Cli
open Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure
  (recordBytes_sessionToRecordRecPending_of_canonical_Q sessionToRecordRecPending)

/-! ## `PureRecPending` and `SingleSession` on `encodeRecordUnderExtras` -/

theorem recPending_iff_pureRecPending {b : HwBytes} :
    Symbolic.Swarm.CREF.TR.PureRecPending b ↔ Symbolic.Swarm.CREF.CliPure.SndPure.PureRecPending b :=
  Iff.rfl

theorem singleSession_encodeRecordX_of_wfPq {W : PEParams} {st : PqParty}
    {x : RecordExtras} {g : GhostState HwBytes}
    (hwf : PqxdhPartyInSpecDomain W st) (hsess : st.session = some (x, g)) :
    DY.Libsignal.Composed.Refinement.SingleSession (encodeRecordUnderExtras (fun _ => x) g) := by
  have hrc := recordCanonical_Q_of_wfPq hwf hsess
  exact ⟨sessionToRecordRecPending (pqSession x g),
    hrc.1.trans (recordBytes_sessionToRecordRecPending_of_canonical_Q hrc).symm, rfl⟩

theorem recPending_encodeRecordX_iff {W : PEParams} {st : PqParty}
    {x : RecordExtras} {g : GhostState HwBytes}
    (hwf : PqxdhPartyInSpecDomain W st) (hsess : st.session = some (x, g)) :
    Symbolic.Swarm.CREF.TR.PureRecPending (encodeRecordUnderExtras (fun _ => x) g) ↔
      g.session.pendingPreKey = true := by
  have hrc_pq := recordCanonical_Q_of_wfPq hwf hsess
  constructor
  · rintro ⟨sess, hrc, his⟩
    cases hppk : g.session.pendingPreKey with
    | true => rfl
    | false =>
      exfalso
      have hb₁ := hrc.1.trans (recordBytes_sessionToRecordRecPending_of_canonical_Q hrc).symm
      have hb₂ := hrc_pq.1.trans (recordBytes_sessionToRecordRecPending_of_canonical_Q hrc_pq).symm
      have hcur := congrArg (fun r => r.current.pendingPreKey)
        (Symbolic.Swarm.CREF.TR.recordBytes_injective (hb₁.symm.trans hb₂))
      obtain ⟨p, hp_some⟩ := Option.isSome_iff_exists.mp his
      simp [Symbolic.Swarm.CREF.TR.normPending, Symbolic.Swarm.CREF.TR.normPendingS,
        TR.SendRetCoinsCliPure.sessionToRecordRecPending, hp_some] at hcur
      rw [hppk] at hcur
      exact Bool.noConfusion hcur.1
  · intro hppk; exact ⟨pqSession x g, hrc_pq, by simp [pqSession, hppk]⟩

/-! ## SPQR `send` Draw-Size Analysis -/

section SpqrDraw

open CryptoVerification.LibsignalSpqrV1
open DY.Libsignal.Refinement (sha256CompressFunction)

/-- Draw size of `States.send`: `64` on `keysUnsampled`, `32` on `headerReceived`, and `0` otherwise. -/
@[expose] def statesDrawSize {P : PolyApi} {Au : AuthApi} : States P Au → Nat
  | .keysUnsampled _ => 64
  | .headerReceived _ => 32
  | .keysSampled _ | .headerSent _ | .ct1Received _ | .ekSentCt1Received _
  | .noHeaderReceived _ | .ct1Sampled _ | .ekReceivedCt1Sampled _ | .ct1Acknowledged _
  | .ct2Sampled _ => 0

/-- State-only draw size of `spqr::send`. -/
@[expose] def trSendDrawSize (F : ShaCompress) (K : MlKem) (mac : HmacFn)
    (st : List (BitVec 8)) : Nat :=
  match decodeState (spqrDepsWithMac F K mac) st with
  | .error _ => 0
  | .ok pb =>
    match pb.inner with
    | none => 0
    | some v1 =>
      match (spqrDepsWithMac F K mac).statesFromPb v1 with
      | .error _ => 0
      | .ok st0 => statesDrawSize st0

/-- State-only SPQR `send` draw size induced by `interp`. -/
abbrev trSendDrawSizeOf (i : ExternInterpretation) : List (BitVec 8) → Nat :=
  trSendDrawSize (sha256CompressFunction i) (mlkemOf i) (hmacFnOf i)

private theorem length_take_of_le_sd {n : Nat} {tape : List (BitVec 8)} (h : n ≤ tape.length) :
    (tape.take n).length = n := by rw [List.length_take]; omega

private theorem generate_of_le_sd (K : MlKem) {tape : List (BitVec 8)} (h : 64 ≤ tape.length) :
    generate K tape =
      let (hdr, ek, dk) := K.fromSeed ⟨tape.take 64, length_take_of_le_sd h⟩
      .ok ({ ek := ek.toList, dk := dk.toList, hdr := hdr.toList }, tape.drop 64) := by
  unfold generate bytesToVector?
  have hlen : (tape.take KEY_GENERATION_SEED_SIZE).length = KEY_GENERATION_SEED_SIZE :=
    length_take_of_le_sd h
  rw [dite_eq_left hlen]; rfl

private theorem encaps1_of_le_sd (K : MlKem) (hdr : Header) {tape : List (BitVec 8)}
    (h : 32 ≤ tape.length) :
    encaps1 K hdr tape =
      match K.encaps1 hdr ⟨tape.take 32, length_take_of_le_sd h⟩ with
      | none => .error .encaps1Failed
      | some (ct1, es, ss) => .ok ((ct1.toList, es.toList, ss.toList), tape.drop 32) := by
  unfold encaps1 bytesToVector?
  have hlen : (tape.take SHARED_SECRET_SIZE).length = SHARED_SECRET_SIZE := length_take_of_le_sd h
  rw [dite_eq_left hlen]; rfl

private theorem ok_bind_sd {ε α β : Type} (x : α) (f : α → Except ε β) :
    (Except.ok x : Except ε α) >>= f = f x := rfl

private theorem liftM_spqr_ok_sd {α : Type} (v : α) :
    (liftM (Except.ok v : Except SpqrPanic α) : Except StatesPanic α) = .ok v := rfl

private theorem states_send_eq_sd {P : PolyApi} {Au : AuthApi} (K : MlKem) (s : States P Au)
    (tape : List (BitVec 8)) (h : statesDrawSize s ≤ tape.length) :
    s.send K tape = ((s.send K (tape.take (statesDrawSize s))).map Prod.fst).map
        (fun o => (o, tape.drop (statesDrawSize s))) := by
  cases s
  case keysUnsampled st =>
    simp only [statesDrawSize] at h ⊢
    have h' : 64 ≤ (tape.take 64).length := by rw [length_take_of_le_sd h]
    have hv : (⟨(tape.take 64).take 64, length_take_of_le_sd h'⟩ : List.Vector (BitVec 8) 64) =
        ⟨tape.take 64, length_take_of_le_sd h⟩ := Subtype.ext (by simp)
    simp only [States.send, Chunked.SendEk.KeysUnsampled.send_hdr_chunk,
      Unchunked.SendEk.KeysUnsampled.send_header, generate_of_le_sd K h, generate_of_le_sd K h',
      hv, ok_bind_sd]
    generalize K.fromSeed ⟨tape.take 64, length_take_of_le_sd h⟩ = kd
    rcases Au.mac_hdr st.uc.auth st.uc.epoch kd.1.toList with _ | mac; · rfl
    simp only [liftM_spqr_ok_sd, ok_bind_sd]
    rcases expectEncodeBytes P "v1/chunked/send_ek.rs:63" (kd.1.toList ++ mac) with _ | enc; · rfl
    simp only [ok_bind_sd]
    rcases P.next_chunk enc with _ | ⟨_, _⟩ <;> rfl
  case headerReceived st =>
    simp only [statesDrawSize] at h ⊢
    have h' : 32 ≤ (tape.take 32).length := by rw [length_take_of_le_sd h]
    have hv : (⟨(tape.take 32).take 32, length_take_of_le_sd h'⟩ : List.Vector (BitVec 8) 32) =
        ⟨tape.take 32, length_take_of_le_sd h⟩ := Subtype.ext (by simp)
    simp only [States.send, Chunked.SendCt.HeaderReceived.send_ct1_chunk,
      Unchunked.SendCt.HeaderReceived.send_ct1, encaps1_of_le_sd K _ h, encaps1_of_le_sd K _ h', hv]
    rcases K.encaps1 st.uc.hdr ⟨tape.take 32, length_take_of_le_sd h⟩ with _ | ⟨ct1, es, ss⟩; · rfl
    simp only [ok_bind_sd]
    rcases Au.hkdf_to_vec (List.replicate 32 0#8) ss.toList _ 32 with _ | secret; · rfl
    simp only [liftM_spqr_ok_sd, ok_bind_sd]
    rcases Au.update st.uc.auth st.uc.epoch secret with _ | auth; · rfl
    simp only [liftM_spqr_ok_sd, ok_bind_sd]
    rcases expectEncodeBytes P "v1/chunked/send_ct.rs:131" ct1.toList with _ | enc; · rfl
    simp only [ok_bind_sd]
    rcases P.next_chunk enc with _ | ⟨_, _⟩ <;> rfl
  all_goals
    simp only [statesDrawSize, List.take_zero, List.drop_zero]
    first | rfl | (simp only [States.send, bind, Except.bind]; split <;> rfl)

theorem trSendDrawSizeOf_cases (i : ExternInterpretation) (st : List (BitVec 8)) :
    trSendDrawSizeOf i st = 0 ∨ trSendDrawSizeOf i st = 32 ∨ trSendDrawSizeOf i st = 64 := by
  unfold trSendDrawSizeOf trSendDrawSize
  cases decodeState (spqrDepsWithMac (sha256CompressFunction i) (mlkemOf i) (hmacFnOf i)) st with
  | error _ => exact .inl rfl
  | ok pb =>
    dsimp only
    cases pb.inner with
    | none => exact .inl rfl
    | some v1 =>
      dsimp only
      cases (spqrDepsWithMac (sha256CompressFunction i) (mlkemOf i) (hmacFnOf i)).statesFromPb v1 with
      | error _ => exact .inl rfl
      | ok st0 => dsimp only; cases st0 <;> simp [statesDrawSize]

theorem send_take_trSendDrawSize_spqrModelOf (i : ExternInterpretation)
    (st tape : List (BitVec 8)) (hlen : trSendDrawSizeOf i st ≤ tape.length) :
    (spqrModelOf i).send st (tape.take (trSendDrawSizeOf i st)) = (spqrModelOf i).send st tape ∧
      ((spqrModelOf i).sendPanics st (tape.take (trSendDrawSizeOf i st)) ↔
        (spqrModelOf i).sendPanics st tape) := by
  let F := sha256CompressFunction i; let K := mlkemOf i; let mac := hmacFnOf i
  have hfst : (CryptoVerification.LibsignalSpqrV1.send (spqrDepsWithMac F K mac) (spqrHkdfWith F)
        st (tape.take (trSendDrawSize F K mac st))).1 =
      (CryptoVerification.LibsignalSpqrV1.send (spqrDepsWithMac F K mac) (spqrHkdfWith F) st tape).1 := by
    change trSendDrawSize F K mac st ≤ tape.length at hlen
    unfold trSendDrawSize at hlen ⊢; unfold CryptoVerification.LibsignalSpqrV1.send
    rcases hdec : decodeState (spqrDepsWithMac F K mac) st with _ | pb; · rfl
    rw [hdec] at hlen; dsimp only at hlen ⊢
    rcases hin : pb.inner with _ | v1; · rfl
    rw [hin] at hlen; dsimp only at hlen ⊢
    rcases hst0 : (spqrDepsWithMac F K mac).statesFromPb v1 with _ | st0; · rfl
    rw [hst0] at hlen; dsimp only at hlen ⊢
    have hss : ((spqrDepsWithMac F K mac).8 st0 (tape.take (statesDrawSize st0))).1 =
        ((spqrDepsWithMac F K mac).8 st0 tape).1 := by
      have h' : statesDrawSize st0 ≤ (tape.take (statesDrawSize st0)).length := by
        rw [length_take_of_le_sd hlen]
      dsimp only [spqrDepsWithMac]
      rw [states_send_eq_sd K st0 (tape.take _) h', List.take_take, Nat.min_self,
        states_send_eq_sd K st0 tape hlen]
      rcases st0.send K (tape.take (statesDrawSize st0)) with (_ | _) | ⟨_, _⟩ <;> rfl
    rw [hss]
    rcases ((spqrDepsWithMac F K mac).8 st0 tape).1 with _ | ⟨_, _, _⟩ <;> rfl
  refine ⟨?_, ?_⟩
  · change (toSpqrModel (spqrDepsWithMac F K mac) (spqrHkdfWith F)).send st _ =
      (toSpqrModel (spqrDepsWithMac F K mac) (spqrHkdfWith F)).send st tape
    unfold toSpqrModel; dsimp only; rw [hfst]
  · change (toSpqrModel (spqrDepsWithMac F K mac) (spqrHkdfWith F)).sendPanics st _ ↔
      (toSpqrModel (spqrDepsWithMac F K mac) (spqrHkdfWith F)).sendPanics st tape
    unfold toSpqrModel; dsimp only; unfold sendPanicsPureB; rw [hfst]

end SpqrDraw

/-! ## Drawn Coin Prefix (`sendCoinsOf`) -/

/-- Exact prefix (`0`, `32`, or `64` bytes) of `r_coins` consumed by SPQR `send` on `pq`. -/
@[expose] def sendCoinsOf (interp : ExternInterpretation) (pq r_coins : HwBytes) : HwBytes :=
  r_coins.take (trSendDrawSizeOf interp pq)

/-- Hardware RNG event list corresponding to `coins` (`[]` when empty, `[.rng coins]` otherwise). -/
@[expose] def sendMidOf (coins : HwBytes) : List MachineEvent :=
  if coins = [] then [] else [.rng coins]

theorem trSendDrawSizeOf_le_64 (interp : ExternInterpretation) (pq : HwBytes) :
    trSendDrawSizeOf interp pq ≤ 64 := by
  rcases trSendDrawSizeOf_cases interp pq with h | h | h <;> omega

theorem sendCoinsOf_prefix (interp : ExternInterpretation) (pq r_coins : HwBytes) :
    sendCoinsOf interp pq r_coins <+: r_coins :=
  List.take_prefix _ _

theorem sendMidOf_cases (coins : HwBytes) :
    (coins = [] ∧ sendMidOf coins = []) ∨ (coins ≠ [] ∧ sendMidOf coins = [.rng coins]) := by
  unfold sendMidOf; split_ifs with h <;> [exact .inl ⟨h, rfl⟩; exact .inr ⟨h, rfl⟩]

theorem sessionState_messageEncryptW_sendCoinsOf
    (interp : ExternInterpretation) (C : Crypto) (W_aes : AesW) (codec : SignalMessageProtoCodec)
    (addrs : Option HwBytes) (m : HwBytes) {r_coins : HwBytes} (hr : r_coins.length = 64)
    (st : SessionState HwBytes) :
    Proofs.libsignal.SR.SessionState.messageEncryptW C W_aes codec (pureSpqrOf interp)
        addrs m (sendCoinsOf interp st.pqRatchetState r_coins) st =
      Proofs.libsignal.SR.SessionState.messageEncryptW C W_aes codec (pureSpqrOf interp)
        addrs m r_coins st := by
  unfold Proofs.libsignal.SR.SessionState.messageEncryptW
  rcases hfrom : Mut.exec OutgoingTripleRatchet.fromSessionState st with ⟨_ | otr, taken⟩
  · rfl
  · have hpqr : otr.pqrState = st.pqRatchetState :=
      (Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure.mut_exec_fromSessionState_props
        st otr taken hfrom).1
    have hle64 : trSendDrawSizeOf interp otr.pqrState ≤ r_coins.length := by
      rcases trSendDrawSizeOf_cases interp otr.pqrState with h | h | h <;> omega
    obtain ⟨hsend, hpan⟩ := send_take_trSendDrawSize_spqrModelOf interp otr.pqrState r_coins hle64
    dsimp only; rw [← hpqr]
    unfold Proofs.libsignal.SR.OutgoingTripleRatchet.encryptW pureSpqrOf sendCoinsOf
    simp only [mut_exec_bind, mut_exec_get, Bool.eq_iff_iff.mpr hpan, hsend]

end Symbolic.Swarm.CREF.Cli.Slots
