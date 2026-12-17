/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.SendWire.WhisperPureA -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.FreshSigma -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.SendRetCoinsCliPure -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.SendRetCoinsCliPureB
import Symbolic.Proofs.Swarm.TRREF.EncodeRecordPqInj
import Symbolic.Proofs.Refinement.LemmasPure -- shake: keep
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Actions.Network
import Symbolic.Proofs.Refinement.TripleRatchet.WireCovered

/-!
# Pending-PreKey `SendWire` Model-to-Wire Bridge

Defines `PendingRecordCanon`, reduces `PureRecPending` under `PureCRecRelH` to
`PureAliceInitPending`, and proves `sendPendingGhost` transfer and inner-message `gamma`
correspondence on pending-prekey records.
-/

public section

set_option autoImplicit false
cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.CliPure.SndPure

open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure Symbolic.Swarm.CREF.SendWire
open Symbolic.Swarm.CREF.TR Symbolic.Swarm.CREF.CliPure.TR
open Symbolic.Swarm.CREF.TR.Pure (TRRecordCanon slots_RecordCanonical_Q slots_NonEmptyV1Q
  slots_RecordInScopeP slots_RecordScopeP)
open Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure (sessionToRecordRecPending
  recordBytes_sessionToRecordRecPending_of_canonical_Q pendingPreKey_eq_none_of_canon
  serializeContent_tr_eq_encodeWith serializeContent_eq_append_bytesField5
  SpqrInitA2BKdf gamma_spqrSend_bridge spqrInitA2B32_of_kdf gamma_kdfCk_fst_tr gamma_kdfCk_snd_tr
  gamma_trMsgKeys_eq_generateKeys gamma_symEnc_tr gamma_computeMac_tr gamma_concat_tr)
open Symbolic.Swarm.CREF.TR.FreshSigma (StampsLt TraceEntriesLt traceEntriesLt_at?_net)
open DY.Libsignal.TripleRatchet (trHonestWireMsg TRState trMsgKeys kdfCk)

cref_open
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.PQXDH.Refinement (wirePrekeyTag)
open DY.Libsignal.TripleRatchet.Refinement (trWireBytes)
open DY.Libsignal.Refinement (ExternCryptoLawsHold sha256CompressFunction encodeField)
open DY.TrWire (canonicalVariation)
open CryptoGames CryptoGames.HMAC CryptoGames.HKDF
open CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification.LibsignalProtoCodec
open Proofs.libsignal.SR (interpW)
open Symbolic.Swarm.TRREF.SpqrSemOf (spqrModelOf)

@[expose] def PendingRecordCanon (rec : HwBytes) : Prop :=
  ∃ sess : Session (List (BitVec 8)),
    slots_RecordCanonical_Q slots_NonEmptyV1Q rec sess ∧
    slots_RecordInScopeP ⟨some sess⟩ ∧
    slots_RecordScopeP slots_NonEmptyV1Q ⟨some sess⟩ ∧
    sess.state.remoteIdentity.isSome = true ∧
    rec.length < 2 ^ 62 ∧ rec.length < 2 ^ 32 - 2 ^ 20 ∧
    SpqrOooBounded sess.state.pqRatchetState

private theorem ooo_of_canon_aux {recBytes : HwBytes} {sess₀ gs : Session (List (BitVec 8))}
    (hrc₀ : slots_RecordCanonical_Q slots_NonEmptyV1Q recBytes sess₀)
    (h62 : recBytes.length < 2 ^ 62) (hooo₀ : SpqrOooBounded sess₀.state.pqRatchetState)
    (hrc : slots_RecordCanonical_Q slots_NonEmptyV1Q recBytes gs) :
    SpqrOooBounded gs.state.pqRatchetState ∧ gs.state.pqRatchetState.length < 2 ^ 32 :=
  ⟨Symbolic.Swarm.TRREF.EncodeRecordPqInj.encodeRecord_pq_inj_of_eq hrc₀.1 hrc.1 h62 ▸ hooo₀,
   hrc.2.2.2.2.2.2.2.1⟩

theorem ooo_of_pendingRecordCanon {recBytes : HwBytes} {gs : Session (List (BitVec 8))}
    (hcanon : PendingRecordCanon recBytes)
    (hrc : slots_RecordCanonical_Q slots_NonEmptyV1Q recBytes gs) :
    SpqrOooBounded gs.state.pqRatchetState ∧ gs.state.pqRatchetState.length < 2 ^ 32 :=
  let ⟨_, hrc₀, _, _, _, h62, _, hooo₀⟩ := hcanon; ooo_of_canon_aux hrc₀ h62 hooo₀ hrc

theorem pqStateOf_recordBytes_pure (rr : RecordRec) :
    pqStateOf (recordBytes rr) = rr.current.pqRatchetState := by
  rw [pqStateOf, DY.Libsignal.Rust.decodeRecordBytes?_recordBytes]; rfl

/-- Under `PureRecPending rec` and `PureCRecRelH`, the caller is Alice holding a
`PureAliceInitPending` record. -/
theorem recPending_imp_alice_pending_of_recRel
    (interpretation : ExternInterpretation) (r : ProtocolSetup) (S : OpaqueSymbolSemantics)
    (p : Participant) (rec : HwBytes) (g : Ghost) (ms : List Move)
    (hreclen : rec.length < 2 ^ 32 - 2 ^ 20)
    (hpend_rec : PureRecPending rec) (hrec_rel : PureCRecRelH interpretation r S g ms p rec) :
    p = r.alice ∧ PureAliceInitPending interpretation r S g ms rec := by
  rcases hpend_rec with ⟨sess_p, hrc_p, hppk_p⟩
  have hss : SingleSession rec :=
    ⟨sessionToRecordRecPending sess_p,
      hrc_p.1.trans (recordBytes_sessionToRecordRecPending_of_canonical_Q hrc_p).symm, rfl⟩
  rcases pureCRecRelH_single hrec_rel hss with htr | hpend
  · exfalso
    obtain ⟨_, _, _, _, _, _, _, _, _, hcanon_fn, _, _⟩ := htr p rec (by simp)
    have hcanon : TRRecordCanon r p rec := hcanon_fn hreclen
    rw [pendingPreKey_eq_none_of_canon hcanon hrc_p] at hppk_p; cases hppk_p
  · exact hpend

theorem pqStateOf_of_canonical_Q_pend {Q : HwBytes → Prop} {rec : HwBytes}
    {sess : Session (List (BitVec 8))} (hrc : slots_RecordCanonical_Q Q rec sess) :
    pqStateOf rec = sess.state.pqRatchetState := by
  rw [hrc.1.trans (recordBytes_sessionToRecordRecPending_of_canonical_Q hrc).symm,
      pqStateOf_recordBytes_pure]; rfl

theorem pendingRecordCanon_of_aliceInitPending
    (interpretation : ExternInterpretation) (r : ProtocolSetup) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ms : List Move) (rec : HwBytes)
    (hpend : PureAliceInitPending interpretation r S g ms rec)
    (hreclen : rec.length < 2 ^ 32 - 2 ^ 20) (hooo : SpqrOooBounded (pqStateOf rec)) :
    PendingRecordCanon rec := by
  obtain ⟨sess, _, _, _, _, _, _, _, _, _, _, hrc, hscope1, hscope2, _, _, _, _, _, _,
    _, _, _, _, hrem, _⟩ := hpend
  exact ⟨sess, hrc, hscope1, hscope2, by rw [hrem]; rfl, by omega, hreclen,
    pqStateOf_of_canonical_Q_pend hrc ▸ hooo⟩

theorem stampsLt_of_getMessageSentAt {i : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ts : Nat} {tr : ExecTrace} (htr : TraceEntriesLt i S g ts tr)
    {j : Nat} {x : DY.Bytes} (h : tr.getMessageSentAt j = some x) : StampsLt i S g ts x := by
  simp only [DY.Trace.getMessageSentAt_eq_1] at h
  rcases hat : (tr.at? j : Option DY.Network.ExecEntryT) with _ | ⟨m⟩
  · rw [hat] at h; cases h
  · rw [hat] at h; injection h with h; subst h; exact traceEntriesLt_at?_net htr hat

section PurePendingWire

theorem serializeContent_some_addr_eq (rk : PublicKey)
    (counter previousCounter : BitVec 32) (ctext pqMsgBytes addr : List (BitVec 8)) :
    serializeContent protoSignalCodec 4#8 rk counter previousCounter ctext pqMsgBytes (some addr) =
      serializeContent protoSignalCodec 4#8 rk counter previousCounter ctext pqMsgBytes none ++
        encodeBytesField 6 (some addr) := by
  cases pqMsgBytes <;>
    simp [serializeContent, protoSignalCodec, encode, encodeBytesField, List.append_assoc]

theorem serializeContent_pending_eq_trWireBytes (rk : PublicKey)
    (counter previousCounter : BitVec 32) (ctext pqMsgBytes : List (BitVec 8))
    (hct : ctext.length < 2 ^ 64) (hpq : pqMsgBytes.length < 2 ^ 64) :
    serializeContent protoSignalCodec 4#8 rk counter previousCounter ctext pqMsgBytes
        (some pqHarnessAddrBytes) =
      trWireBytes pqHarnessAddrBytes canonicalVariation
        ⟨4, rk.bytes.toList, counter.toNat, previousCounter.toNat, ctext⟩ pqMsgBytes := by
  rw [serializeContent_some_addr_eq,
      serializeContent_tr_eq_encodeWith rk counter previousCounter ctext pqMsgBytes hct hpq,
      show encodeBytesField 6 (some pqHarnessAddrBytes) =
        (if pqHarnessAddrBytes = [] then [] else encodeField 6 0 0 (.bytes pqHarnessAddrBytes)) by
          decide +kernel,
      DY.Libsignal.TripleRatchet.Refinement.trWireBytes_canonical]

theorem psm_field_lengths_lt_of_wire_lt (regId : BitVec 32) (preKeyId : Option (BitVec 32))
    (spkId kpkId : BitVec 32) (kpkCt : HwBytes) (baseKey : PublicKey) (localId : IdentityKey)
    (innerMsg : SignalMessage)
    (hw_lt : (wirePrekeyTag :: (PreKeySignalMessage.new 4#8 regId preKeyId spkId
      (some ⟨kpkId, kpkCt⟩) baseKey localId innerMsg).serialized).length < 2 ^ 64) :
    kpkCt.length < 2 ^ 64 ∧ innerMsg.serialized.length < 2 ^ 64 := by
  dsimp only [PreKeySignalMessage.new, Option.map_some, ProtoPreKeySignalMessage.encode] at hw_lt
  have hle : ∀ t (b : HwBytes), b.length ≤ (Prost.bytesField t (some b)).length := fun _ _ => by
    simp [Prost.bytesField]; omega
  have h4 := hle 4 innerMsg.serialized; have h8 := hle 8 kpkCt
  simp only [List.length_cons, List.length_append] at hw_lt; omega

theorem ctext_and_pq_length_lt_of_inner_lt (F : ShaCompress) (macKey : BitVec 256)
    (rk : PublicKey) (counter previousCounter : BitVec 32) (ctext pqMsgBytes : List (BitVec 8))
    (localId remote : IdentityKey)
    (hmsg : (SignalMessage.new F protoSignalCodec 4#8 macKey (some pqHarnessAddrBytes)
      rk counter previousCounter ctext localId remote pqMsgBytes).serialized.length < 2 ^ 64) :
    ctext.length < 2 ^ 64 ∧ pqMsgBytes.length < 2 ^ 64 := by
  dsimp only [SignalMessage.new] at hmsg
  rw [List.length_append, serializeContent_some_addr_eq, List.length_append,
      serializeContent_eq_append_bytesField5, List.length_append] at hmsg
  have h1 : ctext.length ≤
      (serializeContent protoSignalCodec 4#8 rk counter previousCounter ctext [] none).length := by
    dsimp [serializeContent, protoSignalCodec, encode, encodeBytesField]
    simp only [List.length_append]; omega
  have h2 : pqMsgBytes.length ≤ (CryptoVerification.E2E.Record.bytesField 5 pqMsgBytes).length := by
    unfold CryptoVerification.E2E.Record.bytesField CryptoVerification.E2E.Record.lenField
    split_ifs with h <;> simp [h]; omega
  omega

theorem gamma_trHonestWireMsg_addr (interpretation : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (rk : DY.Bytes) (c pc : UInt32) (ct pq : DY.Bytes) :
    gamma interpretation S g (trHonestWireMsg rk c pc ct pq) =
      trWireBytes (g.addr (trHonestWireMsg rk c pc ct pq)) canonicalVariation
        ⟨4, gamma interpretation S g rk, c.toNat, pc.toNat, gamma interpretation S g ct⟩
        (gamma interpretation S g pq) :=
  gamma_trWireMsg interpretation S g 4 rk c pc ct pq canonicalVariation

theorem sendMatches_of_preKeyWire_comp (interpretation : ExternInterpretation)
    (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost) (preKeyId : Option (BitVec 32))
    (spkId kpkId : BitVec 32) (ek ct msg : DY.Bytes) :
    SendMatches interpretation r S g (some (preKeyId, spkId, kpkId))
      (preKeyWire preKeyId spkId kpkId r.regIdA
        (ecKey (pubBytes interpretation (secretBytes r 0)))
        (gamma interpretation S g ek) (gamma interpretation S g ct)
        (gamma interpretation S g msg))
      [ek, ct, msg] :=
  ⟨preKeyId, spkId, kpkId, rfl, rfl⟩

end PurePendingWire

theorem innerMsg_serialized_eq_gamma_encMsg
    (interpretation : ExternInterpretation) (r₀ : ProtocolSetup)
    (hEq : ExternCryptoLawsHold interpretation) (g : Ghost) (ts : Nat) (pt coins : HwBytes)
    (st : TRState) (sc : SenderChain) (localId remote : IdentityKey) (previousCounter : BitVec 32)
    (newPqState pqMsgBytes : HwBytes) (salt?) (hinit : SpqrInitA2BKdf st.spqr)
    (hsend : (spqrModelOf interpretation).send (gamma interpretation (compSemOf interpretation r₀)
        (sendPendingGhost g ts pt coins) st.spqr)
      coins = some (newPqState, salt?, pqMsgBytes))
    (hidx : sc.chainKey.index = st.ns.toBitVec) (hpctr : previousCounter = st.pn.toBitVec)
    (hck : keyToBytes32 sc.chainKey.key = gamma interpretation (compSemOf interpretation r₀)
        (sendPendingGhost g ts pt coins) st.cks)
    (hrk : sc.ratchetKey.publicKey.bytes.toList = gamma interpretation (compSemOf interpretation r₀)
        (sendPendingGhost g ts pt coins) (DY.DiffieHellman.dhPk st.dhs))
    (hloc : localId.serialize = gamma interpretation (compSemOf interpretation r₀)
        (sendPendingGhost g ts pt coins) st.myIk)
    (hrem : remote.serialize = gamma interpretation (compSemOf interpretation r₀)
        (sendPendingGhost g ts pt coins) st.peerIk)
    (hinner_lt :
      let F := sha256CompressFunction interpretation
      let mk := (sc.chainKey.messageKeys F).generateKeys F salt?
      let ctext := (interpW interpretation).enc mk.cipherKey mk.iv pt
      (SignalMessage.new F protoSignalCodec 4#8 mk.macKey (some pqHarnessAddrBytes)
        sc.ratchetKey.publicKey sc.chainKey.index previousCounter ctext localId remote
        pqMsgBytes).serialized.length < 2 ^ 64) :
    let S := compSemOf interpretation r₀
    let g' := sendPendingGhost g ts pt coins
    let F := sha256CompressFunction interpretation
    let mk := (sc.chainKey.messageKeys F).generateKeys F salt?
    let ctext := (interpW interpretation).enc mk.cipherKey mk.iv pt
    let coinsTerm := randTerm (ts + 1) coins.length
    gamma interpretation S g' (DY.Spqr.spqrSend st.spqr coinsTerm).1 = newPqState ∧
    gamma interpretation S g' (kdfCk st.cks).1 =
      CryptoGames.Ratchet.chainHmac F sc.chainKey.key CryptoGames.Ratchet.chainKeySeed ∧
    (SignalMessage.new F protoSignalCodec 4#8 mk.macKey (some pqHarnessAddrBytes)
      sc.ratchetKey.publicKey sc.chainKey.index previousCounter ctext localId remote
      pqMsgBytes).serialized =
      gamma interpretation S g' (encMsg st coins.length ts) := by
  dsimp only
  set S := compSemOf interpretation r₀; set g' := sendPendingGhost g ts pt coins
  set F := sha256CompressFunction interpretation; set coinsTerm := randTerm (ts + 1) coins.length
  obtain ⟨hspqr1, hspqr2, hspqr3⟩ := gamma_spqrSend_bridge interpretation hEq r₀ g' st.spqr
    coinsTerm (spqrInitA2B32_of_kdf interpretation S g' hinit) (by
      cases coins with
      | nil => simpa [coinsTerm, g'] using gamma_randTerm_zero interpretation S g' (ts + 1) ▸ hsend
      | cons _ _ => rw [gamma_sendPendingGhost_coins _ _ _ _ _ _ (by simp)]; exact hsend)
  refine ⟨hspqr1, by rw [gamma_kdfCk_fst_tr, ← hck]; rfl, ?_⟩
  set seed := (kdfCk st.cks).2; set pqSalt := (DY.Spqr.spqrSend st.spqr coinsTerm).2.1
  set keys := trMsgKeys pqSalt seed; set mk := (sc.chainKey.messageKeys F).generateKeys F salt?
  set ctext := (interpW interpretation).enc mk.cipherKey mk.iv pt
  obtain ⟨hct_lt, hpq_lt⟩ := ctext_and_pq_length_lt_of_inner_lt F mk.macKey
    sc.ratchetKey.publicKey sc.chainKey.index previousCounter ctext pqMsgBytes localId remote
    hinner_lt
  have hmkg : sc.chainKey.messageKeys F = ⟨gamma interpretation S g' seed, sc.chainKey.index⟩ := by
    change MessageKeyGenerator.mk _ _ = _; congr 1; rw [gamma_kdfCk_snd_tr, ← hck]; rfl
  have hgen := gamma_trMsgKeys_eq_generateKeys interpretation S g' pqSalt seed sc.chainKey.index
    salt? hspqr2
  dsimp only at hgen; rw [← hmkg] at hgen
  have hct_gam : ctext =
      gamma interpretation S g' (DY.SymEnc.symEnc keys.cipherKey keys.iv (randTerm ts 32)) := by
    dsimp only [ctext, interpW]
    rw [← gamma_sendPendingGhost_pt interpretation S g ts pt coins,
        hgen.1, hgen.2.2.1, gamma_symEnc_tr]
  have hwire_gam : serializeContent protoSignalCodec 4#8 sc.ratchetKey.publicKey sc.chainKey.index
      previousCounter ctext pqMsgBytes (some pqHarnessAddrBytes) =
      gamma interpretation S g' (encWire st coins.length ts) := by
    have hwire_def : encWire st coins.length ts = trHonestWireMsg (DY.DiffieHellman.dhPk st.dhs)
        st.ns st.pn (DY.SymEnc.symEnc keys.cipherKey keys.iv (randTerm ts 32))
        (DY.Spqr.spqrSend st.spqr coinsTerm).2.2 := rfl
    rw [serializeContent_pending_eq_trWireBytes _ _ _ _ _ hct_lt hpq_lt, hwire_def,
        gamma_trHonestWireMsg_addr, ← hwire_def, sendPendingGhost_addr_encWire,
        hrk, hidx, hpctr, hct_gam, hspqr3]; rfl
  have hmac_gam := gamma_computeMac_tr interpretation S g' keys.macKey st.myIk st.peerIk
    (encWire st coins.length ts) localId remote mk.macKey hgen.2.1 hloc hrem _ hwire_gam
  dsimp only [SignalMessage.new, encMsg, encMac]
  rw [gamma_concat_tr, ← hwire_gam, ← hmac_gam]

end Symbolic.Swarm.CREF.CliPure.SndPure
