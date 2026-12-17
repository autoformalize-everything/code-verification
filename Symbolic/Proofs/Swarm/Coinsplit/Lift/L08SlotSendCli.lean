/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Symbolic.Specifications.Model.EquationalTheory.TrWireMsg
import Symbolic.Proofs.Refinement.EncodeWithSound
import Symbolic.Proofs.Refinement.TripleRatchet.WireCovered
import Symbolic.Proofs.Swarm.CREF.BobRecBaseKeyTR
import Symbolic.Proofs.Swarm.CREF.CBad
import Symbolic.Proofs.Swarm.CREF.Cli.DirStepBridge
import Symbolic.Proofs.Swarm.CREF.SendWire.WhisperPureA
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyOverModel
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.SendEvalBridge
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.SendRecordInj
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.SendRetBridge
import Symbolic.Proofs.Swarm.CREF.Cli.TopSlotsSend
import Symbolic.Proofs.Swarm.CREF.ModelSplit
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptHypsPure
import Symbolic.Proofs.Swarm.CREF.CBadReadableBridge
import Symbolic.Proofs.Swarm.CREF.SendWire.PendingPure
import Symbolic.Proofs.Swarm.CREF.SendWire.RecvSimV3SendPure
import Symbolic.Proofs.Swarm.CREF.SendWire.StateInv
import Symbolic.Proofs.Swarm.CREF.SendWire.WhisperPure
import Symbolic.Proofs.Swarm.CREF.TR.GhostsPure
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigmaReach
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Swarm.CREF.TR.SendRetCoinsCliPureB
import Symbolic.Proofs.Swarm.CREF.TR.SrHonestVer
import Symbolic.Proofs.Swarm.CREF.Xpl.InvCommon
import Symbolic.Proofs.Swarm.Coinsplit.Lift.SlotCommonBase
import Symbolic.Proofs.Swarm.SHARED.HmacLen
import Symbolic.Proofs.Swarm.SharedHelpers
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptRecSizePure
import DyLeanLemmas.DY.Actions.ProtocolEvent
public import Symbolic.Proofs.Refinement.Composed.Cli.LeakRecordsCompat -- proof-setup: allow-public-import
public import Symbolic.Proofs.Refinement.Composed.Cli.Model -- proof-setup: allow-public-import
public import Symbolic.Proofs.Refinement.Composed.Cli.ParD3RpkSlot -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.DirInvBridge -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.HooksBridge -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.RecordBridge -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Slots.SendCoinsBridge -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Grow.Defs -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.Coinsplit.Lift.Defs

/-!
# Cut-Polymorphic `send` Slot Refinement

Proves `after_leakRecords_of_send_{ok,fail}`, `postSend_not_pending_of_model`, and
`slot_send_ok_cli_live` for accepted `Cmd.send` calls across all `CoinSplit` cuts.
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.Coinsplit.Lift.L08

open CryptoProofLib.Refinement (ExternInterpretation)
open _root_.DY (Participant ExecTrace)
open _root_.DY.Libsignal (HwBytes)
open _root_.DY.Libsignal.Rust (RecordRec)
open _root_.DY.Libsignal.HwEvents (MachineEvent)
open _root_.DY.Libsignal.Composed _root_.DY.Libsignal.Composed.Refinement
open _root_.DY.Libsignal.Composed.Refinement.Cli _root_.DY.Libsignal.Composed.Refinement.Cli.ParD3
open _root_.DY.Libsignal.TripleRatchet (TRState u32Max isCurrentSnapshot skippedKeyUsedB
  receiverKeyUsedB trMsgKeys kdfCk trHonestWireMsg)
open _root_.DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag trWireBytes_canonical)
open _root_.DY.Libsignal.PQXDH.Refinement (wirePrekeyTag)
open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoGames.CBC (AesKey Block blockToBytesLE)
open CryptoVerification.E2E CryptoVerification.E2E.RecordX CryptoVerification.SignalSession
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.LibsignalSpqrV1 (spqrHkdfWith toSpqrModel decodeState States
  bytesToVector? KEY_GENERATION_SEED_SIZE SHARED_SECRET_SIZE generate encaps1 sendAfterStates
  messageKeyToSalt?)
open CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled (send_hdr_chunk)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled (send_header)
open CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived (send_ct1_chunk)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived (send_ct1)
open DY.Libsignal.Refinement (encodeField encodeWith paddedVarint sha256CompressFunction)
open DY.PersistentLocalState (getLocalState)
open Proofs.libsignal.Hooks2 (cryptoOf' cryptoOf'_F)
open Proofs.libsignal.SR (interpW)
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure Symbolic.Swarm.CREF.CliPure.SndPure
open Symbolic.Swarm.CREF.Cli Symbolic.Swarm.CREF.Cli.Slots
open Symbolic.Swarm.CREF.SendWire (encMsg encWire encMac sendGhost sendPendingGhost setSendAddr
  clearSendAddr updateFreshAt pqHarnessAddrBytes trEntry visOf_encrypt_zero visOf_encrypt_ne_zero
  encTr encSt encrypt_wrap_next_of_some getLocalState_fst_encTr_new isCurrentSnapshot_encTr_new
  trKeyShape_encSt eventLoggedAt_encTr_of_lt skippedKeyUsedB_encTr receiverKeyUsedB_encTr)
open Symbolic.Swarm.CREF.TR (length_hmacWith)
open Symbolic.Swarm.CREF.TR.SrHonestVer (preKeySend_sentBody_strip_srhv)
open Symbolic.Swarm.CREF.TR.Pure (TRRecordCanon slots_RecordCanonical_Q slots_NonEmptyV1Q
  slots_RecordInScopeP slots_RecordScopeP)
open Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure (mut_exec_fromSessionState_props
  encodeRecord_lt_32_of_send_growth gamma_spqrSendMsg gamma_hkdfBlock1_tr gamma_hkdfBlock3_tr
  gamma_symEnc_tr gamma_trunc8_tr gamma_kdfExtract_tr gamma_concat_tr
  rec_eq_sessionToRecordRec_of_canonical_Q stateRel_sessionToRecordRecPending_iff
  stateRel_normPending_iff stateRel_sessionToRecordRec_extract_TR
  ratchetKey_publicKey_bytes_eq_gamma_dhPk_tr pureEvalSendWire_exec pureEvalSendWire_exec_pending
  ctext_and_pq_length_lt_of_serialized serializeContent_tr_eq_encodeWith pureEvalSendWire
  sessionToRecordRecPending recordBytes_sessionToRecordRecPending_of_canonical_Q)
open Symbolic.Swarm.CREF.TR.FreshSigma (traceEntriesLt_at?_st traceEntriesLt_of_reachable
  at?_eq_some_of_getLocalState_some)
open Symbolic.Swarm.TRREF.SpqrSemOf (spqrDepsWithMac spqrModelOf mlkemOf hmacFnOf)
open Symbolic.Swarm.Coinsplit.S1 (NoAdjRng callStarts_eq_of_coinSplit coinSplit_triple_rng_inv
  noAdjRng_append_triple_rng)
open Symbolic.Swarm.Coinsplit.Lift
open Symbolic.Proofs.Swarm.Coinsplit.Lift.SlotCommonBase
open Symbolic.Proofs.Swarm.SharedHelpers (coinSplit_append_inv)
open Symbolic.Swarm.TRREF.MacFormBridge (spqrSendMsgOf_spqrSemOf_eq_spqrBytes)
open Symbolic.Swarm.SHARED.HmacLen (hmacLen_of_ceh)

section
variable {interp : ExternInterpretation} {P W : PEParams} {r : ProtocolSetup}
  {S : OpaqueSymbolSemantics} {g : Ghost}

/-! ## `Cmd.send` Turn and Leak-Record Helpers -/

private theorem after_bobOff_of_send {t : CliTurn} {c : CliCall} {peer : Address}
    (hcmd : c.cmd = .send peer) (code : Nat) (out : HwBytes) (files : DirectorySnapshot) :
    (t.after r c code out files).bobOff = t.bobOff := by
  have hno : ¬ PreKeyNoMatch r t c := fun ⟨_, ⟨_, hr⟩, _⟩ => by rw [hcmd] at hr; cases hr
  simp [CliTurn.after, hno]

theorem after_leakRecords_of_send_ok {t : CliTurn} {c : CliCall} {peer : Address}
    {out : HwBytes} {files : DirectorySnapshot} {retState : HwBytes}
    (hnext : ValidCall interp r t c) (hcmd : c.cmd = .send peer)
    (hrec' : (t.after r c 0 out files).records r c.party = some retState) :
    (t.after r c 0 out files).leakRecords r =
      fun q => if q = c.party then some retState else t.leakRecords r q := by
  funext q; unfold CliTurn.leakRecords; rw [after_bobOff_of_send hcmd]
  by_cases hqc : q = c.party
  · subst hqc; simp only [↓reduceIte]; split
    · rename_i h; exact absurd h.2 (hnext.2.2.2.1 h.1)
    · exact hrec'
  · simp [CliTurn.records, CliTurn.after, hqc]

theorem after_leakRecords_of_send_fail {t : CliTurn} {c : CliCall} {peer : Address}
    {code : Nat} {out : HwBytes} {files : DirectorySnapshot} (hcmd : c.cmd = .send peer)
    (hrec_eq : (t.after r c code out files).records r c.party = t.records r c.party) :
    (t.after r c code out files).leakRecords r = t.leakRecords r := by
  funext q; unfold CliTurn.leakRecords; rw [after_bobOff_of_send hcmd]
  by_cases hqc : q = c.party
  · subst hqc; rw [hrec_eq]
  · simp [CliTurn.records, CliTurn.after, hqc]

/-! ## SPQR Draw-Size Lower Bound and Prefix Generalization -/

private theorem spqrModelOf_send_eq_none_of_lt_draw (interp : ExternInterpretation)
    (pq tape : HwBytes) (hlt : tape.length < trSendDrawSizeOf interp pq) :
    (spqrModelOf interp).send pq tape = none := by
  let F := sha256CompressFunction interp
  let D := spqrDepsWithMac F (mlkemOf interp) (hmacFnOf interp)
  change tape.length < trSendDrawSize F _ _ pq at hlt; unfold trSendDrawSize at hlt
  change (toSpqrModel D (spqrHkdfWith F)).send pq tape = none
  unfold toSpqrModel CryptoVerification.LibsignalSpqrV1.send; dsimp only [D] at *
  rcases hdec : decodeState (spqrDepsWithMac F _ _) pq with _ | pb; · rfl
  rw [hdec] at hlt; dsimp only at hlt ⊢
  rcases hin : pb.inner with _ | v1; · simp [hin] at hlt
  rw [hin] at hlt; dsimp only at hlt ⊢
  rcases hfr : (spqrDepsWithMac F _ _).statesFromPb v1 with _ | st0; · rfl
  rw [hfr] at hlt; dsimp only [spqrDepsWithMac] at hlt ⊢
  cases st0 with
  | keysUnsampled _ =>
    simp only [statesDrawSize] at hlt
    have hbv : bytesToVector? 64 (tape.take 64) = none := by simp [bytesToVector?]; exact hlt
    simp [States.send, send_hdr_chunk, send_header, generate, KEY_GENERATION_SEED_SIZE, hbv]; rfl
  | headerReceived _ =>
    simp only [statesDrawSize] at hlt
    have hbv : bytesToVector? 32 (tape.take 32) = none := by simp [bytesToVector?]; exact hlt
    simp [States.send, send_ct1_chunk, send_ct1, encaps1, SHARED_SECRET_SIZE, hbv]; rfl
  | _ => simp [statesDrawSize] at hlt

private theorem spqrModelOf_send_msg_ne_nil_of_draw_pos (interp : ExternInterpretation)
    {pq r_coins pq' pm : HwBytes} {salt : CryptoGames.HKDF.Salt}
    (hpos : 0 < trSendDrawSizeOf interp pq)
    (hsend : (spqrModelOf interp).send pq r_coins = some (pq', salt, pm)) : pm ≠ [] := by
  let F := sha256CompressFunction interp
  let D := spqrDepsWithMac F (mlkemOf interp) (hmacFnOf interp)
  change 0 < trSendDrawSize F _ _ pq at hpos; unfold trSendDrawSize at hpos
  change (toSpqrModel D (spqrHkdfWith F)).send pq r_coins = some (pq', salt, pm) at hsend
  unfold toSpqrModel at hsend; dsimp only at hsend
  rcases htop : (CryptoVerification.LibsignalSpqrV1.send D (spqrHkdfWith F) pq r_coins).1 with _ | out
  · simp [htop] at hsend
  · rw [htop] at hsend
    rcases hsalt : messageKeyToSalt? out.key with _ | s; · simp [hsalt] at hsend
    simp only [hsalt, Option.some.injEq, Prod.mk.injEq] at hsend; rcases hsend with ⟨_, _, rfl⟩
    unfold CryptoVerification.LibsignalSpqrV1.send at htop
    rcases hdec : decodeState D pq with _ | pb; · simp [D, hdec] at hpos
    rcases hin : pb.inner with _ | v1; · simp [D, hdec, hin] at hpos
    rcases hfr : D.statesFromPb v1 with _ | st0; · simp [D, hdec, hin, hfr] at hpos
    simp only [hdec, hin, hfr] at htop
    rcases hst : (D.8 st0 r_coins).1 with _ | ⟨msg, key, st1⟩; · simp [hst] at htop
    rw [hst] at htop; unfold sendAfterStates at htop
    simp only [bind, Except.bind, pure, Except.pure] at htop
    repeat (any_goals (split at htop <;> try (cases htop; done)))
    all_goals (injection htop with h; subst h; simp_all)

private theorem messageEncryptW_take_of_draw_le (interp : ExternInterpretation)
    (C : Crypto) (W_aes : Proofs.libsignal.SR.AesW) (codec : SignalMessageProtoCodec)
    (addrs : Option HwBytes) (m : HwBytes) {r_coins : HwBytes} {n : Nat}
    (hr : r_coins.length = 64) (hn_le : n ≤ 64) (st : SessionState HwBytes)
    (hd_le : trSendDrawSizeOf interp st.pqRatchetState ≤ n) :
    Proofs.libsignal.SR.SessionState.messageEncryptW C W_aes codec (Cli.pureSpqrOf interp)
        addrs m (r_coins.take n) st =
      Proofs.libsignal.SR.SessionState.messageEncryptW C W_aes codec (Cli.pureSpqrOf interp)
        addrs m r_coins st := by
  rw [← sessionState_messageEncryptW_sendCoinsOf interp C W_aes codec addrs m hr st]
  unfold Proofs.libsignal.SR.SessionState.messageEncryptW
  rcases hfrom : Mut.exec OutgoingTripleRatchet.fromSessionState st with ⟨_ | otr, taken⟩; · rfl
  have hpqr := (mut_exec_fromSessionState_props st otr taken hfrom).1
  obtain ⟨hsend, hpan⟩ := send_take_trSendDrawSize_spqrModelOf interp otr.pqrState (r_coins.take n)
    (by rw [hpqr, List.length_take_of_le (by omega)]; exact hd_le)
  have htake : (r_coins.take n).take (trSendDrawSizeOf interp otr.pqrState) =
      sendCoinsOf interp st.pqRatchetState r_coins := by
    rw [hpqr, List.take_take, Nat.min_eq_left hd_le]; rfl
  rw [htake] at hsend hpan
  unfold Proofs.libsignal.SR.OutgoingTripleRatchet.encryptW Cli.pureSpqrOf
  simp only [mut_exec_bind, mut_exec_get, Bool.eq_iff_iff.mpr hpan.symm, hsend.symm]

private theorem send_take_post_core (hb : ModelHookBridge interp W) {st st' : PqParty}
    {x : RecordExtras} {g : GhostState HwBytes} {pt r_coins wire : HwBytes} {n : Nat}
    (hwf : PqxdhPartyInSpecDomain W st) (hsess : st.session = some (x, g))
    (hparty : g.session.pendingPreKey = true → g.party = .A)
    (hooo : SpqrOooBounded g.session.pqRatchetState)
    (hrec_lt : (encodeRecordUnderExtras (fun _ => x) g).length < 2 ^ 32 - 2 ^ 20)
    (hrcoins : r_coins.length = 64) (hn_le : n ≤ 64)
    (hd_le : trSendDrawSizeOf interp g.session.pqRatchetState ≤ n)
    (hmodel : pqSendModel W st pt r_coins = some (some (st', wire))) :
    ∃ s, let ret := encodeRecordUnderExtras (fun _ => x) ((pqxdhSessionParams W).send g pt r_coins).1
      let g' := { g with session := s }
      ret = encodeRecordUnderExtras (fun _ => x) g' ∧ s.pendingPreKey = g.session.pendingPreKey ∧
      ret.length < 2 ^ 32 ∧ SpqrOooBounded s.pqRatchetState ∧
      slots_RecordCanonical_Q slots_NonEmptyV1Q (encodeRecordUnderExtras (fun _ => x) g') (pqSession x g') ∧
      slots_RecordInScopeP ⟨some (pqSession x g')⟩ ∧
      slots_RecordScopeP slots_NonEmptyV1Q ⟨some (pqSession x g')⟩ ∧
      (pqSession x g').state.remoteIdentity.isSome = true ∧
      pureEvalSendWire (cryptoOf' interp) (interpW interp) (spqrModelOf interp) (pqSession x g)
        (if g.session.pendingPreKey then some pqHarnessAddrBytes else none) pt (r_coins.take n) =
          some (encodeRecordUnderExtras (fun _ => x) g', wire) := by
  obtain ⟨msg, s, _, henc, _, _, hsend1, _, hwire⟩ := pqSendModel_eq_some_some hsess hmodel
  have hencW : Proofs.libsignal.SR.SessionState.messageEncryptW (cryptoOf' interp) (interpW interp)
      protoSignalCodec (Cli.pureSpqrOf interp) ((pqxdhSessionParams W).sendAddrs g.party) pt
      (r_coins.take n) g.session = (.ok msg, s) := by
    rw [messageEncryptW_take_of_draw_le interp _ _ _ _ pt hrcoins hn_le g.session hd_le]
    exact (messageEncrypt_eq_messageEncryptW_of_bridge hb _ pt r_coins g.session).symm.trans henc
  obtain ⟨heval, hs_pend, hs_rc, salt, msgPq, hsend⟩ :=
    pureEvalSendWire_of_messageEncryptW hwf hsess pt (r_coins.take n) msg s hparty hencW
  obtain ⟨hooo', hpost32⟩ := encodeRecord_lt_32_of_send_growth interp (pqSession x g) s
    (r_coins.take n) salt msgPq (recordCanonical_Q_of_wfPq hwf hsess).2.2 hooo
    (by rwa [← encodeRecordX_eq_encodeRecord_pqSession]) hs_rc hsend
  rw [show { pqSession x g with state := s } = pqSession x { g with session := s } by
    simp [pqSession, hs_pend], ← encodeRecordX_eq_encodeRecord_pqSession] at hpost32
  have hret_eq : encodeRecordUnderExtras (fun _ => x) ((pqxdhSessionParams W).send g pt r_coins).1 =
      encodeRecordUnderExtras (fun _ => x) { g with session := s } := by rw [hsend1]; rfl
  obtain ⟨_, hR', _, hs'⟩ := reachPq_afterSend_of_wfPq hwf hsess henc
  obtain ⟨hrc', hscope_in', hscope_q', hrem_some'⟩ := postSend_canon_of_reachPq hR' hs' hpost32
  exact ⟨s, hret_eq, hs_pend, by rw [hret_eq]; omega, hooo', hrc', hscope_in', hscope_q',
    hrem_some', by rw [hwire]; exact heval⟩

theorem postSend_not_pending_of_model (hb : ModelHookBridge interp W) {st st' : PqParty}
    {x : RecordExtras} {g : GhostState HwBytes} {pt r_coins wire : HwBytes}
    (hwf : PqxdhPartyInSpecDomain W st) (hsess : st.session = some (x, g))
    (hp_b : g.session.pendingPreKey = false) (hooo : SpqrOooBounded g.session.pqRatchetState)
    (hrec_lt : (encodeRecordUnderExtras (fun _ => x) g).length < 2 ^ 32 - 2 ^ 20)
    (hrcoins : r_coins.length = 64)
    (hmodel : pqSendModel W st pt r_coins = some (some (st', wire))) :
    ∀ sess, slots_RecordCanonical_Q slots_NonEmptyV1Q
        (encodeRecordUnderExtras (fun _ => x) ((pqxdhSessionParams W).send g pt r_coins).1)
        sess → sess.pendingPreKey = none := by
  obtain ⟨s, hret_eq, hs_pend, _, _, hrc', _, _, _, _⟩ :=
    send_take_post_core hb hwf hsess (fun hp => by rw [hp_b] at hp; cases hp) hooo hrec_lt
      hrcoins (Nat.le_refl 64) (trSendDrawSizeOf_le_64 interp _) hmodel
  intro sess hcan; rw [hret_eq] at hcan
  exact (recordCanonical_Q_inj hrc' hcan) ▸ by simp [pqSession, hs_pend, hp_b]

/-! ## Exit-0 `XplBlock` Draw-Size Lower Bound -/

private theorem aesCbcEncrypt_length_eq (E : AesKey → Block → Block)
    (k₁ k₂ : AesKey) (iv₁ iv₂ : Block) (pt : HwBytes) :
    (aesCbcEncrypt E k₁ iv₁ pt).length = (aesCbcEncrypt E k₂ iv₂ pt).length := by
  have hblk : ∀ l : List (BitVec 128), (l.flatMap blockToBytesLE).length = 16 * l.length := by
    intro l; induction l with | nil => rfl | cons _ _ ih => simp [blockToBytesLE, ih]; omega
  unfold aesCbcEncrypt; rw [hblk, hblk, List.Vector.toList_length, List.Vector.toList_length]

private theorem pq_not_nil_vs_nil_absurd {p₁ p₂ pq₁ a₁ a₂ mac₁ mac₂ : HwBytes}
    (heq : p₁ ++ (encodeField 5 0 0 (.bytes pq₁) ++ a₁ ++ mac₁) = p₂ ++ (a₂ ++ mac₂))
    (hlen_p : p₁.length = p₂.length) (hmac₁ : mac₁.length = 8) (hmac₂ : mac₂.length = 8)
    (hpq₁ : pq₁ ≠ []) (ha₂ : a₂ = [] ∨ ∃ b₂, a₂ = encodeField 6 0 0 (.bytes b₂)) : False := by
  have hd := congrArg (List.drop p₁.length) heq
  rw [List.drop_left' rfl, List.drop_left' hlen_p.symm] at hd
  have h42 : paddedVarint 42 0 = [42#8] := by unfold paddedVarint; decide
  rcases ha₂ with rfl | ⟨b₂, rfl⟩
  · have hlhs := congrArg List.length hd
    have := List.length_pos_of_ne_nil (DY.Libsignal.Refinement.paddedVarint_ne_nil pq₁.length 0)
    have := List.length_pos_of_ne_nil hpq₁
    simp [encodeField, h42, hmac₁, hmac₂] at hlhs; omega
  · have h50 : paddedVarint 50 0 = [50#8] := by unfold paddedVarint; decide
    have hh := congrArg List.head? hd; simp [encodeField, h42, h50] at hh

private theorem snd_encrypt_vis_match_full {tr : ExecTrace} {p : Participant}
    {stateIdx cLen : Nat} {wrap : Option (Nat × Nat)} {pt out coins body : HwBytes}
    {mid : List MachineEvent}
    (hm : List.Forall₂ (EventMatchesEntry interp r S g) ((.pt pt :: mid) ++ [.send out])
      ((Move.encrypt p stateIdx cLen (tr.length + 2) wrap).vis tr))
    (hmid : (coins = [] ∧ mid = []) ∨ (coins ≠ [] ∧ mid = [.rng coins]))
    (hout_lt : out.length < 2 ^ 64) (hsb : sentBody out = some body) :
    ∃ st, ((getLocalState p stateIdx : DY.Traceful TRState).run tr).1 = some st ∧
      st.ns ≠ u32Max ∧ gamma interp S g (randTerm tr.length 32) = pt ∧
      gamma interp S g (randTerm (tr.length + 1) cLen) = coins ∧
      body = gamma interp S g (encMsg st cLen tr.length) := by
  obtain ⟨⟨st, hst, hns⟩, hpt_gam, hcoins_gam⟩ := snd_encrypt_vis_match hm hmid
  let w := encMsg st cLen tr.length
  have hsend_m : EventMatchesEntry interp r S g (.send out)
      (wrapVisEntry tr wrap (Symbolic.Swarm.CREF.trEntry .send w)) := by
    rw [visOf_encrypt_wrap_eq] at hm
    by_cases hc0 : cLen = 0
    · subst hc0; rw [visOf_encrypt_zero hst hns] at hm
      rcases hmid with ⟨rfl, rfl⟩ | ⟨_, rfl⟩
      · simp only [List.nil_append, List.cons_append, List.map_cons, List.map_nil, List.forall₂_cons] at hm
        exact hm.2.1
      · have := hm.length_eq; simp at this
    · rw [visOf_encrypt_ne_zero hst hns hc0] at hm
      rcases hmid with ⟨rfl, rfl⟩ | ⟨_, rfl⟩
      · have := hm.length_eq; simp at this
      · simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil, List.forall₂_cons] at hm
        exact hm.2.2.1
  refine ⟨st, hst, hns, hpt_gam, hcoins_gam, ?_⟩
  cases wrap with
  | none =>
    obtain ⟨t, ht_eq, hout_eq⟩ : ∃ t, ([w] : List DY.Bytes) = [t] ∧
        out = wireWhisperTag :: gamma interp S g t := hsend_m.2
    have htw := List.singleton_injective ht_eq; subst htw; simpa [hout_eq, sentBody] using hsb.symm
  | some ec =>
    obtain ⟨ids, hsend⟩ : ∃ ids,
        SendMatches interp r S g (some ids) out (received tr [ec.1, ec.2] ++ [w]) := hsend_m.2
    rcases hterms : received tr [ec.1, ec.2] ++ [w] with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | _⟩⟩⟩
    all_goals rw [hterms] at hsend
    · cases hsend
    · cases hsend
    · cases hsend
    · obtain ⟨_, _, _, _, hm_eq⟩ := hsend
      have hlast := congrArg List.getLast? hterms
      simp [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil w [])] at hlast
      subst hlast; rw [hm_eq] at hsb hout_lt; exact preKeySend_sentBody_strip_srhv hout_lt hsb
    · cases hsend

private theorem gamma_encMsg_nil_pq_eq {st : TRState} {cLen ts : Nat} {pt coins : HwBytes}
    (hEq : DY.Libsignal.Refinement.ExternCryptoLawsHold interp) (hagree : ModelAgree interp P)
    (hpt_gam : gamma interp (compSemOf interp r) g (randTerm ts 32) = pt)
    (hcoins_gam : gamma interp (compSemOf interp r) g (randTerm (ts + 1) cLen) = coins)
    (hlt : coins.length < trSendDrawSizeOf interp (gamma interp (compSemOf interp r) g st.spqr)) :
    ∃ (ct_mod a_mod mac_mod : HwBytes) (k_mod : AesKey) (iv_mod : Block),
      gamma interp (compSemOf interp r) g (encMsg st cLen ts) =
        encodeWith DY.TrWire.canonicalVariation
          ⟨4, gamma interp (compSemOf interp r) g (DY.DiffieHellman.dhPk st.dhs),
            st.ns.toNat, st.pn.toNat, ct_mod⟩ ++ (a_mod ++ mac_mod) ∧
      ct_mod = aesCbcEncrypt P.C.E k_mod iv_mod pt ∧
      (a_mod = [] ∨ ∃ b₂, a_mod = encodeField 6 0 0 (.bytes b₂)) ∧ mac_mod.length = 8 := by
  let S := compSemOf interp r; let coinsTerm := randTerm (ts + 1) cLen
  let pqTerm := (DY.Spqr.spqrSend st.spqr coinsTerm).2.2
  let keys := trMsgKeys (DY.Spqr.spqrSend st.spqr coinsTerm).2.1 (kdfCk st.cks).2
  let ctTerm := DY.SymEnc.symEnc keys.cipherKey keys.iv (randTerm ts 32)
  let wireTerm := encWire st cLen ts; let macTerm := encMac st cLen ts
  have hpq_gam : gamma interp S g pqTerm = [] := by
    have h1 := gamma_spqrSendMsg interp S g st.spqr coinsTerm
    change gamma interp S g pqTerm = S.sendMsg (gamma interp S g st.spqr) (gamma interp S g coinsTerm) at h1
    rw [h1, hcoins_gam]
    change Swarm.SHARED.SpqrBytes.spqrSendMsgOf interp _ coins = []
    rw [show Swarm.SHARED.SpqrBytes.spqrSendMsgOf interp _ coins =
        Swarm.SHARED.SpqrBytes.spqrSendMsgB (sha256CompressFunction interp)
          (Swarm.SHARED.HookAuth.mlkemOf interp) (Swarm.SHARED.HookAuth.hmacFnOf interp) _ coins from rfl,
      ← spqrSendMsgOf_spqrSemOf_eq_spqrBytes interp (hmacLen_of_ceh hEq) _ coins]
    unfold Swarm.TRREF.SpqrSemOf.spqrSendMsgOf Swarm.TRREF.SpqrSemOf.spqrSendMsgB
      Swarm.TRREF.SpqrSemOf.spqrSendB
    have hnone := spqrModelOf_send_eq_none_of_lt_draw interp _ coins hlt
    unfold spqrModelOf at hnone; rw [hnone]
  have hlen_ck : (gamma interp S g keys.cipherKey).length = 32 := by
    dsimp only [keys, trMsgKeys]; rw [gamma_hkdfBlock1_tr]; exact length_hmacWith _ _ _
  have hlen_iv : ((gamma interp S g keys.iv).take 16).length = 16 := by
    have hiv32 : (gamma interp S g keys.iv).length = 32 := by
      dsimp only [keys, trMsgKeys]; rw [gamma_hkdfBlock3_tr]; exact length_hmacWith _ _ _
    rw [List.length_take]; omega
  let a_mod : HwBytes := if g.addr wireTerm = [] then [] else encodeField 6 0 0 (.bytes (g.addr wireTerm))
  have hwire_eq : gamma interp S g wireTerm = encodeWith DY.TrWire.canonicalVariation
      ⟨4, gamma interp S g (DY.DiffieHellman.dhPk st.dhs), st.ns.toNat, st.pn.toNat,
        gamma interp S g ctTerm⟩ ++ a_mod := by
    dsimp only [a_mod]; rw [show wireTerm = trHonestWireMsg (DY.DiffieHellman.dhPk st.dhs)
        st.ns st.pn ctTerm pqTerm from rfl, gamma_trHonestWireMsg_addr, trWireBytes_canonical, hpq_gam]
    simp only [↓reduceIte, List.append_nil]
  refine ⟨gamma interp S g ctTerm, a_mod, gamma interp S g macTerm, _, _, ?_,
    by dsimp only [ctTerm]; rw [gamma_symEnc_tr, hpt_gam, hagree.2.1 pt _ _ hlen_ck hlen_iv, Option.getD_some],
    by dsimp only [a_mod]; split_ifs <;> [exact Or.inl rfl; exact Or.inr ⟨_, rfl⟩],
    by change (gamma interp S g (DY.Trunc.trunc8 (DY.KdfExtract.kdfExtract keys.macKey _))).length = 8
       rw [gamma_trunc8_tr, gamma_kdfExtract_tr, List.length_take, length_hmacWith]; decide⟩
  change gamma interp S g (DY.Concat.concat wireTerm macTerm) = _
  rw [gamma_concat_tr, hwire_eq, List.append_assoc]

private theorem xplBlock_send_ret_unpack {who : List Participant} {ms₀ δ : List Move}
    {τ_pre : List MachineEvent} {p : Participant} {pt coins out : HwBytes}
    (hB : XplBlock interp r (compSemOf interp r) who g ms₀ δ τ_pre
      ((.pt pt :: sendMidOf coins) ++ [.send out]))
    (hdf : DeltaFaithful p (runTraceMoves r ms₀) δ)
    (hrole₀ : RoleSnapshots r (runTraceMoves r ms₀)) :
    ∃ pre stateIdx cLen wrap post,
      δ = pre ++ Move.encrypt p stateIdx cLen ((runTraceMoves r (ms₀ ++ pre)).length + 2) wrap :: post ∧
      RpkCli.XplQuiet.QuietExt (runTraceMoves r ms₀) (runTraceMoves r (ms₀ ++ pre)) ∧
      RoleSnapshots r (runTraceMoves r (ms₀ ++ pre)) ∧
      List.Forall₂ (EventMatchesEntry interp r (compSemOf interp r) g)
        ((.pt pt :: sendMidOf coins) ++ [.send out])
        ((Move.encrypt p stateIdx cLen ((runTraceMoves r (ms₀ ++ pre)).length + 2) wrap).vis
          (runTraceMoves r (ms₀ ++ pre))) := by
  obtain ⟨pre, m, post, rfl, hpre, ⟨hsb_me, hsend_mv⟩, hpost⟩ :=
    xplInv_send hB hdf (snd_ret_blockShape pt out (sendMidOf coins) ⟨coins, sendMidOf_cases coins⟩)
  obtain ⟨me, stateIdx, cLen, pqIdx, wrap, rfl⟩ := hsend_mv ⟨.send out, by simp, rfl⟩
  subst hsb_me
  have hpq_idx : pqIdx = (runTraceMoves r (ms₀ ++ pre)).length + 2 := snd_encrypt_pqIdx hB.run.2.2.2.2.1
  subst hpq_idx; rw [← TR.runTrace_append r ms₀ pre] at hpost
  refine ⟨pre, stateIdx, cLen, wrap, post, rfl,
    by rw [TR.runTrace_append]
       exact RpkCli.XplQuiet.quietExt_of_movesFrom _ pre (movesFrom_mono (fun _ _ h => h.2) _ _ hpre),
    snd_roleSnapshots_quiet (movesFrom_mono (fun _ _ h => h.2) _ _ hpre) hrole₀, ?_⟩
  have hfor := hB.matched
  rw [TR.runMoves_append, (snd_invisible_runMoves hpre).1, List.nil_append, ← TR.runTrace_append] at hfor
  simpa [runMoves, (snd_invisible_runMoves hpost).1] using hfor

private theorem send_exit0_pq_finish (hext : ExternContractsHoldCli interp)
    (hagree : ModelAgree interp P) (hb : ModelHookBridge interp P) {st_m : TRState}
    {cLen ts n : Nat} {pt coins r_coins pqMsgBytes msg_ser pqSt a_bin : HwBytes}
    {a_opt : Option HwBytes} {sc : SenderChain} {locIk remIk : IdentityKey} {pn : BitVec 32}
    {salt? : CryptoGames.HKDF.Salt} {s_pqr : HwBytes} {mk : MessageKeys}
    (hpt_gam : gamma interp (compSemOf interp r) g (randTerm ts 32) = pt)
    (hcoins_gam : gamma interp (compSemOf interp r) g (randTerm (ts + 1) cLen) = coins)
    (hcoins_eq : coins = r_coins.take n) (hlt_n : n < trSendDrawSizeOf interp pqSt)
    (hpq_gam : pqSt = gamma interp (compSemOf interp r) g st_m.spqr)
    (hsend_r : (spqrModelOf interp).send pqSt r_coins = some (s_pqr, salt?, pqMsgBytes))
    (hrk : sc.ratchetKey.publicKey.bytes.toList =
      gamma interp (compSemOf interp r) g (DY.DiffieHellman.dhPk st_m.dhs))
    (hidx : sc.chainKey.index = st_m.ns.toBitVec) (hpctr : pn = st_m.pn.toBitVec)
    (hbody_gam : msg_ser = gamma interp (compSemOf interp r) g (encMsg st_m cLen ts))
    (hmsg_ser : msg_ser = (SignalMessage.new (sha256CompressFunction interp) protoSignalCodec 4#8
      mk.macKey a_opt sc.ratchetKey.publicKey sc.chainKey.index pn
      ((interpW interp).enc mk.cipherKey mk.iv pt) locIk remIk pqMsgBytes).serialized)
    (hser_eq : pqMsgBytes ≠ [] → serializeContent protoSignalCodec 4#8 sc.ratchetKey.publicKey
        sc.chainKey.index pn ((interpW interp).enc mk.cipherKey mk.iv pt) pqMsgBytes a_opt =
      encodeWith DY.TrWire.canonicalVariation
        ⟨4, sc.ratchetKey.publicKey.bytes.toList, sc.chainKey.index.toNat, pn.toNat,
          (interpW interp).enc mk.cipherKey mk.iv pt⟩ ++
        (encodeField 5 0 0 (.bytes pqMsgBytes) ++ a_bin)) : False := by
  let F := sha256CompressFunction interp; let ctext_bin := (interpW interp).enc mk.cipherKey mk.iv pt
  have hpq_ne := spqrModelOf_send_msg_ne_nil_of_draw_pos interp (by omega) hsend_r
  obtain ⟨ct_mod, a_mod, mac_mod, _, _, hgam_exp, hct_mod, ha_mod, hmac_mod⟩ :=
    gamma_encMsg_nil_pq_eq hext.1 hagree hpt_gam hcoins_gam
      (by have := List.length_take_le n r_coins; rw [← hpq_gam, hcoins_eq]; omega)
  have hlen_p : (encodeWith DY.TrWire.canonicalVariation
      ⟨4, sc.ratchetKey.publicKey.bytes.toList, sc.chainKey.index.toNat, pn.toNat, ctext_bin⟩).length =
      (encodeWith DY.TrWire.canonicalVariation
      ⟨4, gamma interp (compSemOf interp r) g (DY.DiffieHellman.dhPk st_m.dhs),
        st_m.ns.toNat, st_m.pn.toNat, ct_mod⟩).length := by
    have hct_len : ctext_bin.length = ct_mod.length := by
      dsimp only [ctext_bin]; rw [hb.aesCbc, hct_mod]; exact aesCbcEncrypt_length_eq P.C.E _ _ _ _ pt
    simp [encodeWith, DY.TrWire.canonicalVariation, DY.TrWire.FieldItem.encode,
      DY.Libsignal.Refinement.knownValue?, encodeField, hrk,
      show sc.chainKey.index.toNat = st_m.ns.toNat by rw [hidx]; rfl,
      show pn.toNat = st_m.pn.toNat by rw [hpctr]; rfl, hct_len]
  have hbin : msg_ser = encodeWith DY.TrWire.canonicalVariation
      ⟨4, sc.ratchetKey.publicKey.bytes.toList, sc.chainKey.index.toNat, pn.toNat, ctext_bin⟩ ++
      (encodeField 5 0 0 (.bytes pqMsgBytes) ++ a_bin ++
        computeMac F locIk remIk mk.macKey (serializeContent protoSignalCodec 4#8
          sc.ratchetKey.publicKey sc.chainKey.index pn ctext_bin pqMsgBytes a_opt)) := by
    rw [hmsg_ser]; dsimp only [SignalMessage.new]
    change serializeContent _ _ _ _ _ _ _ _ ++ _ = _
    rw [hser_eq hpq_ne, List.append_assoc, List.append_assoc]
  exact pq_not_nil_vs_nil_absurd (hbin.symm.trans (hbody_gam.trans hgam_exp)) hlen_p
    (by unfold computeMac HMAC.hmacSha256Trunc8; simp [HMAC.hmacWith]) hmac_mod hpq_ne ha_mod

private theorem send_exit0_draw_le (hext : ExternContractsHoldCli interp)
    (hagree : ModelAgree interp P) (hb : ModelHookBridge interp P) {who : List Participant}
    {records : Participant → Option HwBytes} {sent accepted : List HwBytes}
    {τ_pre : List MachineEvent} {p : Participant} {st st' : PqParty} {x : RecordExtras}
    {g_st : GhostState HwBytes} {pt r_coins out : HwBytes} {n : Nat} {ms₀ δ : List Move}
    (hwf_st : PqxdhPartyInSpecDomain P st) (hsess : st.session = some (x, g_st))
    (hpartyA_fn : ∀ x₀ g₀, st.session = some (x₀, g₀) → p = r.alice → g₀.party = .A)
    (hpt : pt.length < 2 ^ 32) (hmodel : pqSendModel P st pt r_coins = some (some (st', out)))
    (hrec : records p = some (encodeRecordUnderExtras (fun _ => x) g_st))
    (hB : XplBlock interp r (compSemOf interp r) who g ms₀ δ τ_pre
      ((.pt pt :: sendMidOf (r_coins.take n)) ++ [.send out]))
    (hdf : DeltaFaithful p (runTraceMoves r ms₀) δ)
    (hrel₀ : PureCRelAt interp r (compSemOf interp r) g ms₀ records sent accepted τ_pre) :
    trSendDrawSizeOf interp g_st.session.pqRatchetState ≤ n := by
  by_contra hnot; have hlt_n := Nat.lt_of_not_ge hnot
  let S := compSemOf interp r; let recBytes := encodeRecordUnderExtras (fun _ => x) g_st
  let coins := r_coins.take n; let F := sha256CompressFunction interp
  obtain ⟨msg, s, _, henc, _, _, _, _, hwire⟩ := pqSendModel_eq_some_some hsess hmodel
  have hout_lt := pqSendModel_wire_lt_2_64 hwf_st hsess hpt hmodel
  have hencW₀ := (messageEncrypt_eq_messageEncryptW_of_bridge hb
    ((pqxdhSessionParams P).sendAddrs g_st.party) pt r_coins g_st.session).symm.trans henc
  obtain ⟨pre, stateIdx, cLen, wrap, post, rfl, hq1, hrole₁, hm_vis⟩ :=
    xplBlock_send_ret_unpack hB hdf hrel₀.2.2.2
  cases hp_b : g_st.session.pendingPreKey
  · obtain ⟨heval_r, _, _, salt?, pqMsgBytes, hsend_r⟩ :=
      pureEvalSendWire_of_messageEncryptW hwf_st hsess pt r_coins msg s
        (fun hp => by rw [hp_b] at hp; cases hp) hencW₀
    simp only [hp_b, Bool.false_eq_true, ↓reduceIte] at heval_r
    have hwire_w : out = wireWhisperTag :: msg.serialized := by
      have hw0 : out = wireWhisper :: msg.serialized := by simpa [hp_b] using hwire
      exact hw0
    obtain ⟨st_m, hst_m, hns_m, hpt_gam, hcoins_gam, hbody_gam⟩ :=
      snd_encrypt_vis_match_full (body := msg.serialized) hm_vis (sendMidOf_cases coins) hout_lt
        (by rw [hwire_w]; simp [sentBody])
    have hnpend : ¬ PureRecPending recBytes := fun hp_p => by
      have := (recPending_encodeRecordX_iff hwf_st hsess).mp (recPending_iff_pureRecPending.mpr hp_p)
      rw [hp_b] at this; cases this
    have hinv_p₀ := Or.resolve_right
      (SndPure.pureCRecRelH_single (hrel₀.1 p recBytes hrec).2.2 (singleSession_encodeRecordX_of_wfPq hwf_st hsess))
      (not_alice_and_aliceInitPending_of_not_recPending hnpend)
    obtain ⟨_, rec₀, st₀, stateIdx₀, hrecBytes₀, hst₀_0, hcur₀_0, hrel_st₀, _, _, hks₀, _⟩ :=
      hinv_p₀ p recBytes (by simp)
    obtain ⟨rfl, rfl⟩ := isCurrentSnapshot_unique_of_role hrole₁ hst_m
      (by rwa [RpkCli.XplQuiet.quiet_getLocalState hq1])
      (snd_isCurrentSnapshot_of_encrypt hB.run.2.2.1.1 hst_m hns_m)
      (by rwa [RpkCli.XplQuiet.quiet_isCurrentSnapshot hq1])
    let sess := pqSession x g_st
    obtain ⟨hnorm_eq, _, _⟩ := rec_eq_sessionToRecordRec_of_canonical_Q
      hrecBytes₀ (recordCanonical_Q_of_wfPq hwf_st hsess)
    have hrel_sess : Symbolic.Swarm.CREF.TR.StateRel interp S g st_m
        (Swarm.Phase0WholeFunctionBridge.sessionToRecordRec sess) := by
      rw [← stateRel_sessionToRecordRecPending_iff, ← stateRel_normPending_iff, ← hnorm_eq,
        stateRel_normPending_iff]; exact hrel_st₀
    obtain ⟨hver, hpctr, hpq_gam, _, ⟨remote, hrem, _⟩, ⟨sc, hsc, hpub, _, hidx, _⟩⟩ :=
      stateRel_sessionToRecordRec_extract_TR interp S g st_m sess hrel_sess
    obtain ⟨_, hout_exec⟩ := pureEvalSendWire_exec (cryptoOf' interp) (interpW interp)
      (spqrModelOf interp) sess none pt r_coins _ sc remote s.pqRatchetState pqMsgBytes salt?
      heval_r (by simp [sess, pqSession, hp_b]) hver hsc hrem (by rw [pqSession_state]; exact hsend_r)
    rw [cryptoOf'_F] at hout_exec; injection hout_exec with _ hmsg_exec
    have hmsg_ser := List.tail_eq_of_cons_eq hmsg_exec
    obtain ⟨hct_lt, hpq_lt⟩ := ctext_and_pq_length_lt_of_serialized F _ sc.ratchetKey.publicKey
      sc.chainKey.index sess.state.previousCounter _ pqMsgBytes sess.state.localIdentity remote
      (by rw [← hmsg_ser, ← hwire_w]; exact hout_lt)
    exact send_exit0_pq_finish (r := r) (r_coins := r_coins) (n := n) (a_bin := [])
      hext hagree hb hpt_gam hcoins_gam rfl hlt_n (by simpa [sess, pqSession_state] using hpq_gam)
      hsend_r (ratchetKey_publicKey_bytes_eq_gamma_dhPk_tr interp hext.1 S g st_m sc hks₀.dhs_len hpub)
      hidx hpctr hbody_gam hmsg_ser fun hpq_ne => by
        rw [serializeContent_tr_eq_encodeWith _ _ _ _ _ hct_lt hpq_lt]; simp [hpq_ne]
  · have hlen31 : recBytes.length < 2 ^ 31 := (reachPqInvPure_of_wfPq hwf_st hsess).2.2
    obtain ⟨hp_alice, hpend₀⟩ := recPending_imp_alice_pending_of_recRel interp r S p recBytes g ms₀
      (by omega) (recPending_iff_pureRecPending.mp ((recPending_encodeRecordX_iff hwf_st hsess).mpr hp_b))
      (hrel₀.1 p recBytes hrec).2.2
    subst hp_alice
    obtain ⟨sess, sc, remote, items, kpk, st₀, stateIdx₀, _, _, _, ct, hrc, _, _, hget, hcur,
      _, _, _, _, hreg, hver, hpn, _, hrem, _, hsc, hrk, _, hidx, hppk, _, _, hkpk, hct_ser,
      hpq_gam, _, _, _, _, _, _⟩ := RpkCli.XplQuiet.quiet_aliceInitPending hq1 hpend₀
    have hsess_eq := recordCanonical_Q_inj hrc (recordCanonical_Q_of_wfPq hwf_st hsess)
    obtain ⟨heval_r, _, _, salt?, pqMsgBytes, hsend_r⟩ :=
      pureEvalSendWire_of_messageEncryptW hwf_st hsess pt r_coins msg s
        (fun _ => hpartyA_fn x g_st hsess rfl) hencW₀
    simp only [hp_b, ↓reduceIte] at heval_r; rw [← hsess_eq] at heval_r
    obtain ⟨_, hexec⟩ := pureEvalSendWire_exec_pending (cryptoOf' interp) (interpW interp)
      (spqrModelOf interp) sess (some pqHarnessAddrBytes) pt r_coins _ sc remote items kpk
      s.pqRatchetState pqMsgBytes salt? heval_r hver hsc hrem hppk hkpk
      (by rw [hsess_eq, pqSession_state]; exact hsend_r)
    rw [cryptoOf'_F] at hexec; injection hexec with _ hmsg_eq
    let mk := (sc.chainKey.messageKeys F).generateKeys F salt?
    let ctext_bin := (interpW interp).enc mk.cipherKey mk.iv pt
    let innerMsg := SignalMessage.new F protoSignalCodec 4#8 mk.macKey (some pqHarnessAddrBytes)
      sc.ratchetKey.publicKey sc.chainKey.index sess.state.previousCounter ctext_bin
      sess.state.localIdentity remote pqMsgBytes
    have hout_eq' : out = wirePrekeyTag :: (PreKeySignalMessage.new 4#8 r.regIdA items.preKeyId
        items.signedPreKeyId (some ⟨kpk.preKeyId, kyberKey (gamma interp S g ct)⟩)
        items.baseKey sess.state.localIdentity innerMsg).serialized := by
      have hw_out : out = wirePrekey :: firstMessageBody x g_st.session msg := by simpa [hp_b] using hwire
      rw [hw_out, hmsg_eq, hreg, hct_ser]
    obtain ⟨body, hbody_tl⟩ := sentBody_pending_wire F r.regIdA items.preKeyId items.signedPreKeyId
      kpk.preKeyId (gamma interp S g ct) items.baseKey sess.state.localIdentity remote mk.macKey
      sc.ratchetKey.publicKey sc.chainKey.index sess.state.previousCounter ctext_bin pqMsgBytes
      (hout_eq' ▸ hout_lt)
    have hsb_some : sentBody out = some body := by
      rw [hout_eq']; cases hs : sentBody _ with
      | none => rw [hs] at hbody_tl; cases hbody_tl
      | some b => rw [hs] at hbody_tl; injection hbody_tl with hb_eq; subst hb_eq; rfl
    obtain ⟨hct_klt, hinner_lt⟩ := psm_field_lengths_lt_of_wire_lt r.regIdA items.preKeyId
      items.signedPreKeyId kpk.preKeyId (kyberKey (gamma interp S g ct)) items.baseKey
      sess.state.localIdentity innerMsg (hout_eq' ▸ hout_lt)
    have hpkw_eq := preKeySignalMessage_serialized_eq_preKeyWire r.regIdA items.preKeyId
      items.signedPreKeyId kpk.preKeyId items.baseKey.bytes.toList (gamma interp S g ct) items.baseKey
      sess.state.localIdentity (ecKey sess.state.localIdentity.publicKey.bytes.toList) innerMsg
      rfl rfl hct_klt hinner_lt
    have hbody_inner := preKeySend_sentBody_strip_srhv
      (by rw [← hpkw_eq, ← hout_eq']; exact hout_lt) (by rw [← hpkw_eq, ← hout_eq']; exact hsb_some)
    obtain ⟨st_m, hst_m, hns_m, hpt_gam, hcoins_gam, hbody_gam⟩ :=
      snd_encrypt_vis_match_full hm_vis (sendMidOf_cases coins) hout_lt (hbody_inner ▸ hsb_some)
    obtain ⟨rfl, rfl⟩ := isCurrentSnapshot_unique_of_role hrole₁ hst_m hget
      (snd_isCurrentSnapshot_of_encrypt hB.run.2.2.1.1 hst_m hns_m) hcur
    obtain ⟨hct_lt, hpq_lt⟩ := ctext_and_pq_length_lt_of_inner_lt F mk.macKey
      sc.ratchetKey.publicKey sc.chainKey.index sess.state.previousCounter ctext_bin pqMsgBytes
      sess.state.localIdentity remote hinner_lt
    exact send_exit0_pq_finish (r := r) (r_coins := r_coins) (n := n)
      (a_bin := encodeField 6 0 0 (.bytes pqHarnessAddrBytes)) hext hagree hb hpt_gam hcoins_gam rfl hlt_n
      (by rw [← pqSession_state x g_st, ← hsess_eq]; exact hpq_gam) hsend_r hrk hidx hpn hbody_gam
      rfl fun hpq_ne => by
        rw [serializeContent_pending_eq_trWireBytes _ _ _ _ _ hct_lt hpq_lt, trWireBytes_canonical]
        have ha_ne : pqHarnessAddrBytes ≠ [] := by decide
        simp [hpq_ne, ha_ne, List.append_assoc]; rfl

/-! ## `PureCRel` / `COpkRelC` Step Closure and Cut Classification -/

section StepClosure
variable {who : List Participant} {ok : Nat → Bool} {records : Participant → Option HwBytes}
  {sent accepted : List HwBytes} {acc mid : List MachineEvent} {p : Participant}
  {ms₀ δ : List Move}

private theorem pureCRel_and_opk_send_step {opkUsed : Bool}
    {records' : Participant → Option HwBytes} {pt retMessage coins : HwBytes}
    (hrel : PureCRel interp r S who ok records sent accepted acc)
    (hopk : COpkRelC interp r S who ok opkUsed acc)
    (hwho : who[(callStarts acc).length]? = some p) (hmsg_lt : retMessage.length < 2 ^ 64)
    (hmid : (coins = [] ∧ mid = []) ∨ (coins ≠ [] ∧ mid = [.rng coins]))
    (hooo' : COooAll records') (hbka' : BobRecordBaseKeyInAccepted r records' accepted)
    (hbkn' : PureBobKyberNone r records')
    (hbks_rec : ∀ rr', records' r.bob = some (recordBytes rr') →
      ∃ rr, records r.bob = some (recordBytes rr) ∧ rr'.current.aliceBaseKey = rr.current.aliceBaseKey)
    (hstep : ∀ g ms δ,
      XplBlock interp r S who g ms δ acc ((.pt pt :: mid) ++ [.send retMessage]) →
      DeltaFaithful p (runTraceMoves r ms) δ →
      PureCRelAt interp r S g ms records sent accepted acc →
      PureCRelAt interp r S g (ms ++ δ) records'
        (sent ++ (sentBody retMessage).toList) accepted (acc ++ ((.pt pt :: mid) ++ [.send retMessage]))) :
    PureCRel interp r S who ok records' (sent ++ (sentBody retMessage).toList) accepted
      (acc ++ ((.pt pt :: mid) ++ [.send retMessage])) ∧
    COpkRelC interp r S who ok opkUsed (acc ++ ((.pt pt :: mid) ++ [.send retMessage])) := by
  refine ⟨⟨hooo', TR.sendsFit_append hrel.sendsFit (snd_ret_sendsFit pt ⟨coins, hmid⟩ hmsg_lt),
      hbka', hbkn', fun g ms hc => ?_⟩,
    cOpkRelC_of_no_accept hopk id (snd_ret_blockHead pt retMessage mid)
      (fun _ _ h => matchedPrefix_prefix_reachable h) (snd_ret_noAccept pt retMessage mid ⟨coins, hmid⟩)⟩
  have hmp := hc.matched
  obtain ⟨ms₁, δ, rfl, hpre, hmatch⟩ :=
    matchedPrefix_split hmp (snd_ret_blockHead pt retMessage mid) (matchedPrefix_prefix_reachable hmp)
  obtain ⟨hrelAt₀, hbks₀⟩ := hrel.clean g ms₁ (cleanBy_prefix hc hpre.2.2.2.2.2.length_eq)
  have hB : XplBlock interp r S who g ms₁ δ acc ((.pt pt :: mid) ++ [.send retMessage]) := ⟨hpre, hmp.2.1, hmatch⟩
  have hdf := snd_deltaFaithful_of_roleFaithful (by simpa only [List.cons_append] using hB)
    (snd_ret_tail_kinds retMessage ⟨coins, hmid⟩) hmp.2.2.1 hwho
  exact ⟨hstep g ms₁ δ hB hdf hrelAt₀,
    bks_xplBlock_send hB hdf (snd_ret_blockShape pt retMessage mid ⟨coins, hmid⟩) hbks_rec hbks₀⟩

private theorem clean_snoc_encrypt_ret {g₀ g₁ : Ghost} {stateIdx₀ cLen pqIdx : Nat}
    {wrap : Option (Nat × Nat)} {pt coins retMessage : HwBytes}
    (hc₀ : Clean interp r S who ok g₀ ms₀ acc) (hc_sg : Clean interp r S who ok g₁ ms₀ acc)
    (hmid : (coins = [] ∧ mid = []) ∨ (coins ≠ [] ∧ mid = [.rng coins]))
    (hm_ext : MatchedPrefix interp r S who g₁ (ms₀ ++ [Move.encrypt p stateIdx₀ cLen pqIdx wrap])
      (acc ++ ((.pt pt :: mid) ++ [.send retMessage])))
    (hok_j : ok (callStarts acc).length = true) :
    Clean interp r S who ok g₁ (ms₀ ++ [Move.encrypt p stateIdx₀ cLen pqIdx wrap])
      (acc ++ ((.pt pt :: mid) ++ [.send retMessage])) :=
  ⟨⟨hm_ext, Stage1Wire.outcomeFaithful_snoc hc₀.1.2 (fun _ h => by cases h)
      (fun _ => by rw [Stage1Wire.callCount_of_forall₂_eventMatchesEntry hc₀.matched.2.2.2.2.2]; exact hok_j)⟩,
    CREF.not_readCollision_append_noAccept hc_sg.not_readCollision
      (fun e he _ heq => snd_ret_noAccept pt retMessage mid ⟨coins, hmid⟩ e he (by subst heq; rfl))
      (fun _ hm' pre e => List.mem_singleton.mp hm' ▸ snd_not_readColMove_encrypt pre e)⟩

private theorem cut_send_exit0_shape {τ_pre blk' : List MachineEvent} {pt r_coins out : HwBytes}
    (hcs : CoinSplit [.pt pt, .rng r_coins, .send out] blk')
    (hB : XplBlock interp r S who g ms₀ δ τ_pre blk')
    (hrf : RoleFaithful r who (ms₀ ++ δ)) (hwho : who[(callStarts τ_pre).length]? = some p) :
    ∃ n ≤ r_coins.length,
      blk' = (.pt pt :: sendMidOf (r_coins.take n)) ++ [.send out] ∧ DeltaFaithful p (runTraceMoves r ms₀) δ := by
  obtain ⟨pieces, hpieces_ne, hpref, rfl⟩ :=
    coinSplit_triple_rng_inv (by simp [eventKind]) (by simp [eventKind]) hcs
  have htail : ∀ e ∈ pieces.map MachineEvent.rng ++ [.send out],
      eventKind e ≠ .recv ∧ eventKind e ≠ .pt ∧ eventKind e ≠ .leak := fun e he => by
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at he
    rcases he with ⟨_, _, rfl⟩ | rfl <;> simp [eventKind]
  have hdf := snd_deltaFaithful_of_roleFaithful hB htail hrf hwho
  obtain ⟨pre, m, post, rfl, _, ⟨_, _, hm⟩, _⟩ := xpl_oneMove hB
    (fun e he => by simp at he; subst he; exact Or.inr rfl) (List.cons_ne_nil _ _) htail
  rw [(TR.runTrace_append r ms₀ pre).symm] at hm
  obtain ⟨v_s, hv_s, hev_s⟩ := xpl_forall₂_mem_left hm (.send out) (by simp)
  have hvs_k : v_s.kind = .send := by rw [xpl_kind_of_matches hev_s]; rfl
  obtain ⟨me, stateIdx, cLen, pqIdx, wrap, rfl⟩ : ∃ me s c q w, m = .encrypt me s c q w := by
    rcases xpl_vis_kind m _ hv_s with hl | ⟨_, hpt | hr | ⟨_, h⟩⟩ | ⟨_, h1 | h2 | h3⟩
    all_goals first | exact h | (rw [hvs_k] at *; cases ‹_›)
  have hpq_idx : pqIdx = (runTraceMoves r (ms₀ ++ pre)).length + 2 := snd_encrypt_pqIdx hB.run.2.2.2.2.1
  subst hpq_idx
  by_cases hst : ∃ st, ((getLocalState me stateIdx : DY.Traceful TRState).run
      (runTraceMoves r (ms₀ ++ pre))).1 = some st ∧ st.ns ≠ u32Max
  · obtain ⟨st, hst_s, hns⟩ := hst; rw [visOf_encrypt_wrap_eq] at hm
    by_cases hc0 : cLen = 0
    · subst hc0; rw [visOf_encrypt_zero hst_s hns] at hm
      have hlen := hm.length_eq; simp at hlen; subst hlen
      exact ⟨0, Nat.zero_le _, by simp [sendMidOf], hdf⟩
    · rw [visOf_encrypt_ne_zero hst_s hns hc0] at hm
      have hlen := hm.length_eq; simp at hlen
      rcases pieces with _ | ⟨d, _ | ⟨_, _⟩⟩ <;> try (simp at hlen; done)
      obtain ⟨rest, hr_eq⟩ := hpref; simp at hr_eq
      exact ⟨d.length, by rw [← hr_eq, List.length_append]; omega,
        by rw [← hr_eq, List.take_left]; simp [sendMidOf, hpieces_ne d List.mem_cons_self], hdf⟩
  · exfalso
    have hnext := snd_encrypt_next_eq_self_of_not (p := me) (stateIdx := stateIdx) (cLen := cLen)
      (pqIdx := (runTraceMoves r (ms₀ ++ pre)).length + 2) (wrap := wrap)
      fun st hst_s => Classical.byContradiction fun hns => hst ⟨st, hst_s, hns⟩
    have hvis_nil : (Move.encrypt me stateIdx cLen ((runTraceMoves r (ms₀ ++ pre)).length + 2)
        wrap).vis (runTraceMoves r (ms₀ ++ pre)) = [] := by
      rw [xpl_vis_eq]; dsimp only [xpl_ownVis]; rw [hnext]
      simp [encVis, encDraws, encSend, newRandoms, lastSent, exposures, newIndices]
    rw [hvis_nil] at hm; cases hm

end StepClosure

/-- Cut-polymorphic `CliLiveAtCli` and `PqTurnSim1A` step for an accepted (`code = 0`) `Cmd.send`. -/
theorem slot_send_ok_cli_live (hext : ExternContractsHoldCli interp) (hagree : ModelAgree interp P)
    (hwf : ProtocolSetupWF r) {t t_clean : CliTurn} {c : CliCall} {out : HwBytes}
    {files₀ : DirectorySnapshot} {st st' : PqParty} {x : RecordExtras} {g_st : GhostState HwBytes}
    {accepted : List HwBytes} {σ_pre : List MachineEvent}
    (hsim : PqTurnSim1A (interpOfParams interp P) P r t t_clean accepted)
    (hp : c.party = r.alice ∨ c.party = r.bob) (hcmd : c.cmd = .send (peerOf r c.party))
    (hcoins : c.coins.length = 64) (hsb : c.stdin.length < 2 ^ 32)
    (hbca : BobCallAllowed r t c) (hbca1 : BobCallAllowed r t_clean (toCliCallNone c))
    (hsent1 : t_clean.sent.length < 2 ^ 32 - 1) (hwf_st : PqxdhPartyInSpecDomain P st)
    (hsess : st.session = some (x, g_st))
    (hinvP : PqPartyInv (interpOfParams interp P) P r accepted (toCliCallNone c).party st
      (t_clean.dirs (toCliCallNone c).party))
    (hleak_rec : t_clean.leakRecords r c.party = some (encodeRecordUnderExtras (fun _ => x) g_st))
    (hmod' : pqSendModel P st c.stdin c.coins = some (some (st', out)))
    (hst' : PqPartyInv (interpOfParams interp P) P r accepted (toCliCallNone c).party st'
      (filesOf (encodeDir P st')))
    (hscr : scrub files₀ = filesOf (encodeDir P st'))
    (hlr_ok : (t_clean.after r (toCliCallNone c) 0 out files₀).leakRecords r =
      fun q => if q = (toCliCallNone c).party then
        some (encodeRecordUnderExtras (fun _ => x) ((pqxdhSessionParams P).send g_st c.stdin c.coins).1)
        else t_clean.leakRecords r q) :
    let interp' := interpOfParams interp P; let S := compSemOf interp' r
    let t_clean' := t_clean.after r (toCliCallNone c) 0 out files₀
    PqTurnSim1A interp' P r (CliTurn.after t r c 0 out files₀) t_clean' accepted ∧
    ∀ (who : List Participant) (ok : Nat → Bool),
      who[(callStarts σ_pre).length]? = some c.party →
      CliLiveAtCli interp' r S who ok t_clean accepted σ_pre →
      ok (callStarts σ_pre).length = true →
      CliLiveAtCli interp' r S who ok t_clean' accepted
        (σ_pre ++ (cliEntryEvents c ++ cliExitEvents c 0 out)) := by
  let interp' := interpOfParams interp P; let S := compSemOf interp' r; let c1 := toCliCallNone c
  have hext' := externContractsHoldCli_interpOfParams P hext
  have hagree' := (modelAgree_interpOfParams interp P).mpr hagree
  have hb' := modelHookBridge_interpOfParams hagree
  have hgA : ∀ x₀ g₀, st.session = some (x₀, g₀) → c1.party = r.alice → g₀.party = .A :=
    fun x₀ g₀ hs hpA => (hwf_st.1 x₀ g₀ hs).2.1.trans (hinvP.party_eq.trans (hpA ▸ partyOf_alice r))
  have hno : ∀ t' c', c'.cmd = c.cmd → ¬ PreKeyNoMatch r t' c' := fun _ _ he ⟨_, ⟨_, hc⟩, _⟩ => by
    rw [he, hcmd] at hc; cases hc
  have hparty_case : c1.party = r.alice ∨ (c1.party = r.bob ∧ t_clean.bobOff = false) :=
    hp.elim Or.inl fun hpB => by
      cases hbo : t_clean.bobOff
      · exact Or.inr ⟨hpB, rfl⟩
      · exact absurd hpB (hbca1 hbo)
  have hDir' := pqDirInv_after_accept_same (out := out) hwf.1 hsim.dirInv hparty_case (hno t_clean c1 rfl) hscr hst'
  have hsent_ok : (t_clean.after r c1 0 out files₀).sent = t_clean.sent ++ (sentBody out).toList := by
    simp [CliTurn.after, c1, toCliCallNone, hcmd]
  have hopk_ok : (t_clean.after r c1 0 out files₀).opkUsed r = t_clean.opkUsed r := by
    rcases hparty_case with hpA | ⟨hpB, hbo⟩
    · simp [CliTurn.opkUsed, CliTurn.after, hpA, hwf.1.symm]
    · have hbo' : (t_clean.after r c1 0 out files₀).bobOff = false := by simp [CliTurn.after, hbo, hno t_clean c1 rfl]
      exact (opkUsed_eq_of_pqBobInv_oneTime_eq hwf.1 (by unfold PqBobInv; rw [hbo]; exact hpB ▸ hinvP)
        (by unfold PqBobInv; rw [hbo']; dsimp only [CliTurn.after]
            simp only [Bool.false_eq_true, ↓reduceIte, hpB.symm]; exact hscr.symm ▸ hst')
        (pqSendModel_some_session_oneTime hsess hmod').1.symm).symm
  have hblk_eq : cliEntryEvents c ++ cliExitEvents c 0 out = [.pt c.stdin, .rng c.coins, .send out] := by
    simp [cliEntryEvents, cliExitEvents, hcmd]
  let rec_ := encodeRecordUnderExtras (fun _ => x) g_st
  let retState := encodeRecordUnderExtras (fun _ => x) ((pqxdhSessionParams P).send g_st c.stdin c.coins).1
  have hss := singleSession_encodeRecordX_of_wfPq hwf_st hsess
  have hreclen : rec_.length < 2 ^ 32 - 2 ^ 20 := by
    have : rec_.length < 2 ^ 31 := (reachPqInvPure_of_wfPq hwf_st hsess).2.2; omega
  refine ⟨pqTurnSim1A_caller_after hwf hsim hbca hp (hno t c rfl) (hno t_clean c1 rfl) hDir',
    fun who ok hwho hlive hok => ?_⟩
  obtain ⟨τ_acc, g₀, ms₀, hex₀, hnrc₀⟩ := hlive.witness
  have hc₀ := explainsCli_toClean hex₀ hnrc₀
  obtain ⟨hrel₀, _⟩ := hlive.cutRel τ_acc ⟨g₀, ms₀, hex₀, hnrc₀⟩
  have hcs_len₀ := congrArg List.length (callStarts_eq_of_coinSplit hex₀.1).symm
  have hwho₀ : who[(callStarts τ_acc).length]? = some c.party := by rwa [hcs_len₀]
  have hok₀ : ok (callStarts τ_acc).length = true := by rwa [hcs_len₀]
  let coins₀ := sendCoinsOf interp' g_st.session.pqRatchetState c.coins
  let mid₀ := sendMidOf coins₀; let blk_hw := (.pt c.stdin :: mid₀) ++ [.send out]
  have hcs_blk : CoinSplit (cliEntryEvents c ++ cliExitEvents c 0 out) blk_hw := by
    dsimp only [blk_hw]; rw [hblk_eq, List.cons_append]; refine .keep (fun _ h => by cases h) ?_
    have ht : CoinSplit [.send out] [.send out] := .keep (fun _ h => by cases h) .nil
    rcases sendMidOf_cases coins₀ with ⟨_, h⟩ | ⟨hne, h⟩
    · simpa [mid₀, h] using CoinSplit.split (pieces := []) (by simp) List.nil_prefix ht
    · simpa [mid₀, h] using CoinSplit.split (pieces := [coins₀]) (by simp [hne])
        (by simpa using sendCoinsOf_prefix interp' g_st.session.pqRatchetState c.coins) ht
  have hooo₀ : SpqrOooBounded g_st.session.pqRatchetState := by
    have h0 := hrel₀.oooAll c.party rec_ hleak_rec
    rwa [pqStateOf_of_canonical_Q_pend (recordCanonical_Q_of_wfPq hwf_st hsess)] at h0
  have hpend_iff : PureRecPending rec_ ↔ g_st.session.pendingPreKey = true :=
    recPending_iff_pureRecPending.symm.trans (recPending_encodeRecordX_iff hwf_st hsess)
  obtain ⟨g₁, δ₁, hsig_lt, hc₁⟩ : ∃ g₁ δ₁,
      (∀ ts < (runTraceMoves r ms₀).length, ∀ sz, g₁.σ ts sz = g₀.σ ts sz) ∧
      Clean interp' r S who ok g₁ (ms₀ ++ δ₁) (τ_acc ++ blk_hw) := by
    cases hp_b : g_st.session.pendingPreKey
    · have hnpend_pure : ¬ PureRecPending rec_ := fun hp_p => by
        have := hpend_iff.mp hp_p; rw [hp_b] at this; cases this
      obtain ⟨hinv₀, hbook₀, _, _⟩ := pureCRel_trRecordStateInv interp' r S who ok
        (t_clean.leakRecords r) t_clean.sent accepted τ_acc g₀ ms₀ c.party rec_ hrel₀ hc₀
        hleak_rec hss (not_alice_and_aliceInitPending_of_not_recPending hnpend_pure)
      obtain ⟨_, rec₀, st₀, stateIdx₀, hrecBytes₀, hst₀, hcur₀, hrel_st₀, _, hcanon0, hks₀, _⟩ :=
        hinv₀ c.party rec_ (by simp)
      obtain ⟨_, coins_w, hmid, _, heval⟩ := snd_ret_eval_clause interp' hext' r hwf S rfl g₀ ms₀
        (hcanon0 hreclen) hnpend_pure
        (sndWhisperRetOut_of_pqSendModel hb' r c.party hwf_st hsess hp_b hooo₀ hsb hcoins hmod')
      have hst_lt := traceEntriesLt_at?_st (traceEntriesLt_of_reachable interp' S g₀
        (runTraceMoves r ms₀).length hc₀.matched.2.1.2.2.1.1 (Nat.le_refl _))
        (at?_eq_some_of_getLocalState_some hst₀)
      obtain ⟨hrel_sg, hks_sg⟩ := snd_stateRel_keyShape_sendGhost (pt := c.stdin) (coins := coins_w)
        hst_lt hrel_st₀ hks₀
      obtain ⟨_, _, _, _, hmsg⟩ := heval rec₀ st₀ hrecBytes₀ hrel_sg hks_sg (TR.spqrInitA2BKdf_of_getLocalState hst₀)
      have hm_ext := by
        simpa only [List.append_nil, List.nil_append] using matchedPrefix_snoc_encrypt (evs := [])
          (by simpa only [List.append_nil] using hc₀.matched)
          (by simpa only [List.append_nil] using hwho₀) hst₀ hcur₀
          (ns_ne_u32Max_of_trNsBound hbook₀.2.1 hsent1 hst₀) hmid hmsg
      exact ⟨_, _, fun _ hlt _ => by unfold sendGhost clearSendAddr updateFreshAt; dsimp only; split_ifs <;> first | rfl | omega,
        clean_snoc_encrypt_ret hc₀ (clean_sendGhost c.stdin coins_w hc₀) hmid hm_ext hok₀⟩
    · obtain ⟨⟨hrecs₀, hbook₀, _, _⟩, _⟩ := hrel₀.clean g₀ ms₀ hc₀
      obtain ⟨hp_alice, hpend₀⟩ := recPending_imp_alice_pending_of_recRel interp' r S c.party rec_
        g₀ ms₀ hreclen (hpend_iff.mpr hp_b) (hrecs₀ c.party rec_ hleak_rec).2.2
      obtain ⟨_, _, _, coins_w, _, hmid, _, _, _, _, _, _, hm_ext⟩ :=
        snd_ret_eval_and_matchedPrefix interp' hext' r hwf S rfl who (t_clean.leakRecords r)
          t_clean.sent accepted rec_ c.stdin c.coins retState out τ_acc mid₀ g₀ ms₀ hc₀.matched
          (hp_alice ▸ hwho₀) hpend₀ hbook₀ hrel₀.oooAll (hp_alice ▸ hleak_rec) hreclen hsent1
          (sndPendingRetOut_of_pqSendModel hb' r hwf_st hsess hp_b (hgA x g_st hsess hp_alice) hsb hcoins hmod')
      exact ⟨_, _, fun _ hlt _ => by unfold sendPendingGhost setSendAddr updateFreshAt; dsimp only; split_ifs <;> first | rfl | omega,
        clean_snoc_encrypt_ret hc₀ (clean_sendPendingGhost c.stdin coins_w hc₀) hmid hm_ext hok₀⟩
  obtain ⟨hex₁, hnrc₁⟩ := L02.outcomeFaithfulCli_of_goodExit0Cut hex₀ hcs_blk
    (GoodStepCut.callSendOk
      (by dsimp only [mid₀]; rcases sendMidOf_cases coins₀ with ⟨_, h⟩ | ⟨_, h⟩ <;> simp [h, eventKind])
      rfl hok₀) (Or.inl rfl) hsig_lt hc₁
  refine ⟨hblk_eq ▸ noAdjRng_append_triple_rng hlive.noAdjRng (by simp [eventKind]) (by simp [eventKind]),
    ⟨τ_acc ++ blk_hw, g₁, ms₀ ++ δ₁, hex₁, hnrc₁⟩, fun τ' ⟨g', ms', hex', hnrc'⟩ => ?_⟩
  obtain ⟨τ'_pre, blk', rfl, hcs'_pre, hcs'_blk⟩ := coinSplit_append_inv hex'.1
  rw [hblk_eq] at hcs'_blk
  obtain ⟨ms'_pre, δ', rfl, hex'_pre, hc'_pre, _, hB_blk⟩ := explainsCli_prefix_of_split hcs'_pre
    (by cases hcs'_blk with | keep _ _ => intro _ he; simp at he; subst he; exact Or.inr rfl) hex' hnrc'
  obtain ⟨hrel'_pre, hopk'_pre⟩ := hlive.cutRel τ'_pre ⟨g', ms'_pre, hex'_pre, hc'_pre.2⟩
  have hwho'_pre : who[(callStarts τ'_pre).length]? = some c.party := by
    rwa [congrArg List.length (callStarts_eq_of_coinSplit hcs'_pre).symm]
  obtain ⟨n, hn_le, rfl, hdf'⟩ := cut_send_exit0_shape hcs'_blk hB_blk
    (explainsCli_toClean hex' hnrc').matched.2.2.1 hwho'_pre
  have hdraw_le := send_exit0_draw_le hext' hagree' hb' hwf_st hsess hgA hsb hmod'
    hleak_rec hB_blk hdf' (hrel'_pre.clean g' ms'_pre hc'_pre).1
  rw [hlr_ok, hsent_ok, hopk_ok]; dsimp only [toCliCallNone]
  have hwire_lt := pqSendModel_wire_lt_2_64 hwf_st hsess hsb hmod'
  have hrc₀ := recordCanonical_Q_of_wfPq hwf_st hsess
  cases hp_b : g_st.session.pendingPreKey
  · have hnpend_pure : ¬ PureRecPending rec_ := fun hp_p => by
      have := hpend_iff.mp hp_p; rw [hp_b] at this; cases this
    obtain ⟨s', hret_eq, hs_pend, hlen', hooo', hrc', hsc_in', hsc_q', hrem_some', heval'⟩ :=
      send_take_post_core hb' hwf_st hsess (fun hp => by rw [hp_b] at hp; cases hp) hooo₀ hreclen
        hcoins (by omega) hdraw_le hmod'
    have hretOut_n : SndWhisperRetOut interp' r c.party rec_ c.stdin c.coins
        (sendMidOf (c.coins.take n)) retState out :=
      ⟨by dsimp only [retState]; omega, hwire_lt, fun _ hfit => by
        dsimp only [retState] at hfit ⊢; rw [hret_eq] at hfit ⊢
        exact ⟨pqSession x { g_st with session := s' }, hrc', hsc_in', hsc_q', hrem_some',
          by omega, pqSession_pendingPreKey_of_false x { g_st with session := s' } (hs_pend.trans hp_b), hfit, hooo'⟩,
      fun _ => ⟨pqSession x g_st, c.coins.take n, hrc₀, sendMidOf_cases _, List.take_prefix n c.coins,
        by dsimp only [retState]; rw [hret_eq]; simpa [hp_b] using heval'⟩⟩
    obtain ⟨hinv', _, _, _⟩ := pureCRel_trRecordStateInv interp' r S who ok
      (t_clean.leakRecords r) t_clean.sent accepted τ'_pre g' ms'_pre c.party rec_ hrel'_pre hc'_pre
      hleak_rec hss (not_alice_and_aliceInitPending_of_not_recPending hnpend_pure)
    obtain ⟨_, _, _, _, _, _, _, _, _, hcanon0, _, _⟩ := hinv' c.party rec_ (by simp)
    have hcanon := hcanon0 hreclen
    obtain ⟨hcanon', coins_n, hmid_n, _, _⟩ :=
      snd_ret_eval_clause interp' hext' r hwf S rfl g' ms'_pre hcanon hnpend_pure hretOut_n
    let records' := fun q => if q = c.party then some retState else t_clean.leakRecords r q
    have hcooo' : COooAll records' := cOOO_step_update hrel'_pre.oooAll (by
      dsimp only [retState]; rw [hret_eq, pqStateOf_of_canonical_Q_pend hrc']; exact hooo')
    have hbob : (∀ rr', records' r.bob = some (recordBytes rr') →
        ∃ rr, t_clean.leakRecords r r.bob = some (recordBytes rr) ∧
          rr'.current.aliceBaseKey = rr.current.aliceBaseKey) ∧
        PureBobKyberNone r records' := by
      by_cases hbp : r.bob = c.party
      · have hrb₀ := (recordBytes_sessionToRecordRecPending_of_canonical_Q hrc₀).trans hrc₀.1.symm
        have hrb' := (recordBytes_sessionToRecordRecPending_of_canonical_Q hrc').trans (hrc'.1.symm.trans hret_eq.symm)
        refine ⟨fun rr' hrr' => ?_, fun rr hrr => ?_⟩
        · simp only [records', hbp, ↓reduceIte, Option.some.injEq] at hrr'
          refine ⟨_, by rw [hbp, hleak_rec, ← hrb₀], ?_⟩
          have h1 := congrArg (·.current.aliceBaseKey) (TR.recordBytes_injective (hrr'.symm.trans hrb'.symm))
          simpa [TR.normPending, TR.normPendingS, TR.SendRetCoinsCliPure.sessionToRecordRecPending,
            Swarm.Phase0WholeFunctionBridge.sessionToSessionRec, pqSession] using h1
        · simp only [records', hbp, ↓reduceIte, Option.some.injEq] at hrr
          have hp1 := congrArg (·.current.pendingKyberPreKey) (TR.recordBytes_injective (hrr.symm.trans hrb'.symm))
          simp only [TR.normPending, TR.normPendingS, TR.SendRetCoinsCliPure.sessionToRecordRecPending,
            Swarm.Phase0WholeFunctionBridge.sessionToSessionRec, pqSession, hs_pend, hp_b] at hp1
          cases h1 : rr.current.pendingKyberPreKey <;> simp [h1] at hp1 ⊢
      · exact ⟨fun rr' hrr' => ⟨rr', by simpa [records', hbp] using hrr', rfl⟩,
          fun rr hrr => hrel'_pre.bkn rr (by simpa [records', hbp] using hrr)⟩
    exact pureCRel_and_opk_send_step hrel'_pre hopk'_pre hwho'_pre hwire_lt hmid_n hcooo'
      (fun rr hrr => let ⟨rr₀, h₀, heq⟩ := hbob.1 rr hrr; heq ▸ hrel'_pre.bka rr₀ h₀)
      hbob.2 hbob.1 fun g₂ ms₂ δ₂ hB hdf hrel_pre => by
        refine snd_ret_pureCRelAt_core hp hmid_n hB hdf hrel_pre
          fun pre stateIdx cLen st_m hpre hst_m hns_m hcoins_gam hcur_m hrole₁ => ?_
        set tr₁ := runTraceMoves r (ms₂ ++ pre)
        have hq1 : IniSndPure.XplQuiet.QuietExt (runTraceMoves r ms₂) tr₁ := by
          rw [show tr₁ = runTraceMoves r (ms₂ ++ pre) from rfl, TR.runTrace_append]
          exact IniSndPure.XplQuiet.quietExt_of_movesFrom _ pre (movesFrom_mono (fun _ _ h => h.2) _ _ hpre)
        have hinv_p₀ := Or.resolve_right (pureCRecRelH_single (hrel_pre.1 c.party rec_ hleak_rec).2.2 hss)
          (not_alice_and_aliceInitPending_of_not_recPending hnpend_pure)
        obtain ⟨_, rec₀, st₀, stateIdx₀, hrecBytes₀, hst₀_0, hcur₀_0, hrel_st₀, hsk₀, _, hks₀, hnd₀⟩ :=
          hinv_p₀ c.party rec_ (by simp)
        obtain ⟨rfl, rfl⟩ := isCurrentSnapshot_unique_of_role hrole₁ hst_m
          (by rwa [IniSndPure.XplQuiet.quiet_getLocalState hq1]) hcur_m
          (by rwa [IniSndPure.XplQuiet.quiet_isCurrentSnapshot hq1])
        have hst_lt := traceEntriesLt_at?_st
          (traceEntriesLt_of_reachable interp' S g₂ _ hB.pre.2.1.2.2.1.1 (IniSndPure.XplQuiet.quietExt_len hq1))
          (at?_eq_some_of_getLocalState_some hst₀_0)
        obtain ⟨hrel_sg, hks_sg⟩ := snd_stateRel_keyShape_sendGhost (pt := c.stdin) (coins := coins_n)
          hst_lt hrel_st₀ hks₀
        obtain ⟨_, coins', hmid', _, heval⟩ :=
          snd_ret_eval_clause interp' hext' r hwf S rfl g₂ (ms₂ ++ pre) hcanon hnpend_pure hretOut_n
        have hceq := snd_coins_eq_of_mid hmid_n hmid'; subst hceq
        obtain ⟨rec', hnew, hrel'_sg, hchains, hmsg⟩ :=
          heval rec₀ st_m hrecBytes₀ hrel_sg hks_sg (TR.spqrInitA2BKdf_of_getLocalState hst_m)
        have htr : runTraceMoves r ((ms₂ ++ pre) ++ [.encrypt c.party stateIdx cLen (tr₁.length + 2) none]) =
            encTr tr₁ c.party stateIdx cLen st_m := by
          rw [TR.runTrace_snoc, encrypt_wrap_next_of_some (wrap := none) hst_m hns_m]
        refine ⟨by dsimp only [retState] at hnew; exact hnew ▸ snd_recordBytes_ne_nil rec',
          ⟨out.drop 1, by rw [hmsg]; rfl⟩, Or.inl fun q bq hqb => ?_⟩
        by_cases hqp : q = c.party
        · subst q; simp only [↓reduceIte, Option.some.injEq] at hqb; subst bq
          refine ⟨hp, rec', encSt st_m cLen tr₁.length, tr₁.length + 5, hnew,
            by rw [htr, getLocalState_fst_encTr_new], by rw [htr, isCurrentSnapshot_encTr_new],
            snd_stateRel_encSt_of_sendGhost hst_lt hcoins_gam hrel'_sg, fun rc hrc k hk => ?_, hcanon',
            trKeyShape_encSt hks₀ cLen tr₁.length, hchains ▸ hnd₀⟩
          obtain ⟨pk, rIdx, srcIdx, skIdx, seed, hlog, hsu, hru, hgam, hsrk, hfind⟩ := hsk₀ rc (hchains ▸ hrc) k hk
          have hlog1 := (IniSndPure.XplQuiet.quiet_eventLoggedAt hq1 _ _).mpr hlog
          have hlog1' := (DY.Trace.EventLoggedAt_eq_1 _ _ _).mp hlog1
          exact ⟨pk, rIdx, srcIdx, skIdx, seed,
            by rw [htr, eventLoggedAt_encTr_of_lt _ _ _ _ _ (lt_of_at?_some hlog1')]; exact hlog1,
            by rw [htr, skippedKeyUsedB_encTr]; unfold skippedKeyUsedB at hsu ⊢
               rwa [IniSndPure.XplQuiet.quiet_someEventOnTraceB hq1],
            by rw [htr, receiverKeyUsedB_encTr]; unfold receiverKeyUsedB at hru ⊢
               rwa [IniSndPure.XplQuiet.quiet_someEventOnTraceB hq1], hgam, hsrk, hfind⟩
        · simp [hqp] at hqb
  · have hpend_pure : PureRecPending rec_ := hpend_iff.mpr hp_b
    obtain ⟨⟨hrecs', _, _, _⟩, _⟩ := hrel'_pre.clean g' ms'_pre hc'_pre
    obtain ⟨hp_alice, hpend'⟩ := recPending_imp_alice_pending_of_recRel interp' r S c.party rec_
      g' ms'_pre hreclen hpend_pure (hrecs' c.party rec_ hleak_rec).2.2
    have hretOut_n : SndPendingRetOut interp' r rec_ c.stdin c.coins
        (sendMidOf (c.coins.take n)) retState out :=
      ⟨hwire_lt, fun sess hrc_s _ _ _ _ hrec_lt hooo_s => by
        have hse := recordCanonical_Q_inj hrc_s hrc₀; subst hse
        obtain ⟨s', hret_eq, _, hlen', _, hrc', hsc_in', hsc_q', hrem_some', heval'⟩ :=
          send_take_post_core hb' hwf_st hsess (fun _ => hgA x g_st hsess hp_alice) hooo_s hrec_lt
            hcoins (by omega) hdraw_le hmod'
        exact ⟨by dsimp only [retState]; rw [hret_eq]; exact ⟨pqSession x { g_st with session := s' },
            hrc', hsc_in', hsc_q', hrem_some', by rw [← hret_eq]; omega⟩,
          c.coins.take n, sendMidOf_cases _, List.take_prefix n c.coins,
          by dsimp only [retState]; rw [hret_eq]; simpa [hp_b] using heval'⟩⟩
    have hcanon := pendingRecordCanon_of_aliceInitPending interp' r S g' ms'_pre rec_ hpend'
      hreclen (hrel'_pre.oooAll c.party rec_ hleak_rec)
    have ⟨_, _, _, _, _, hlen62, _, _⟩ := hcanon
    obtain ⟨sess, _, _, _, _, _, _, _, _, _, _, hrc, hsc1, hsc2, _, _, _, _, _, _, _, _, _, _,
      hrem, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _⟩ := hpend'
    obtain ⟨hwc, coins_n, hmid_n, _, hev_n⟩ := hretOut_n.eval sess hrc hsc1 hsc2 (by rw [hrem]; rfl)
      hlen62 hreclen (pqStateOf_of_canonical_Q_pend hrc ▸ hrel'_pre.oooAll c.party rec_ hleak_rec)
    have hbob : (if r.bob = r.alice then some retState else t_clean.leakRecords r r.bob) =
        t_clean.leakRecords r r.bob := by simp [hwf.1.symm]
    exact hp_alice ▸ pureCRel_and_opk_send_step hrel'_pre hopk'_pre (hp_alice ▸ hwho'_pre)
      hwire_lt hmid_n (sndP_ret_cOooAll hrel'_pre.oooAll hcanon hrc hwc hev_n)
      (fun rr hrr => hrel'_pre.bka rr (hbob ▸ hrr)) (fun rr hrr => hrel'_pre.bkn rr (hbob ▸ hrr))
      (fun rr hrr => ⟨rr, hbob ▸ hrr, rfl⟩) fun _ _ _ hB hdf hrel_pre =>
        sndP_ret_pureCRelAt_of_faithful interp' hext' r S rfl (hp_alice ▸ hleak_rec) hpend_pure
          hreclen hretOut_n hcanon hwc hmid_n hdf hB hrel_pre

end

end Symbolic.Swarm.Coinsplit.Lift.L08
