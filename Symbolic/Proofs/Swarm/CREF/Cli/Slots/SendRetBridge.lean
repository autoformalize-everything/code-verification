/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Cli.Slots.SendCoinsBridge -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.SendEvalBridge
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.SendRecordInj
public import Symbolic.Proofs.Swarm.CREF.SendWire.PendingPure -- proof-setup: allow-public-import
public import LibsignalBinary.UntrustedSpecs.Cli.AddressParamsDefs
import LibsignalBinary.UntrustedSpecs.Cli.AddressParams

/-!
# Send Evaluation and Canonical Post-State Bridge

Connects `SessionState.messageEncryptW` and `pqSendModel` under `ModelHookBridge interp W` and
`PqxdhPartyInSpecDomain W st` to `pureEvalSendWire`, `SndWhisperRetOut`, and `SndPendingRetOut`
under the coin prefix `sendCoinsOf interp g.session.pqRatchetState r_coins`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.CREF.Cli.Slots

open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification.LibsignalProtoCodec CryptoVerification.E2E
open CryptoVerification.E2E.Record CryptoVerification.E2E.RecordX
open CryptoVerification.SignalSession
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (Participant)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (MachineEvent)
open DY.Libsignal.Composed.Refinement
open Proofs.libsignal.Hooks2 (cryptoOf')
open Proofs.libsignal.SR (interpW)
open Symbolic.Swarm.TRREF.SpqrSemOf (spqrModelOf)
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure Symbolic.Swarm.CREF.Cli
open Symbolic.Swarm.CREF.SendWire (pqHarnessAddrBytes)
open Symbolic.Swarm.CREF.CliPure.SndPure
open Symbolic.Swarm.CREF.TR.Pure (PureRecordRepr slots_SessionScopeP slots_NonEmptyV1Q
  slots_DeserializeScopeP_Q slots_RecordScopeP slots_RecordInScopeP slots_RecordCanonical_Q)
open Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure (pureEvalSendWire spqrOfModel
  mut_exec_fromSessionState_props mut_exec_encryptW_ok_inv encodeRecord_lt_32_of_send_growth)
open LibsignalBinary.UntrustedSpecs.Cli
  (pqxdhSessionParamsFor pqSendModelFor serializeAddresses serializedAddressesFor_eq_serializeAddresses
   validAddressPair_partyAddress reachablePqxdhSessionFor_partyAddress_iff
   pqxdhPartyInSpecDomainFor_partyAddress_iff)

attribute [local simp] mut_exec_pure mut_exec_throw mut_exec_get mut_exec_set
  mut_exec_modify mut_exec_modifyGet mut_exec_liftE mut_exec_bind mut_exec_onRatchet

/-! ## `messageEncryptW` to `pureEvalSendWire` -/

private theorem sendAddrs_A_eq_serializeAddresses (W : PEParams) :
    (pqxdhSessionParams W).sendAddrs .A =
      some (serializeAddresses (partyAddress .A) (partyAddress .B)) :=
  serializedAddressesFor_eq_serializeAddresses
    validAddressPair_partyAddress.1 validAddressPair_partyAddress.2.1

theorem sendAddrs_A_getD_eq_serializeAddresses (W : PEParams) :
    ((pqxdhSessionParams W).sendAddrs .A).getD [] =
      DY.Libsignal.Composed.Refinement.Cli.serializeAddresses
        ⟨DY.Libsignal.Composed.Refinement.Cli.aliceUuid, 1⟩
        ⟨DY.Libsignal.Composed.Refinement.Cli.bobUuid, 1⟩ := by
  rw [sendAddrs_A_eq_serializeAddresses W]; rfl

private theorem fromSessionState_extra_props {PQ : Type} [Inhabited PQ] (s : SessionState PQ)
    (o : OutgoingTripleRatchet PQ) (taken : SessionState PQ)
    (h : Mut.exec OutgoingTripleRatchet.fromSessionState s = (.ok o, taken)) :
    o.localIdentityKey = s.localIdentity ∧ taken.pendingPreKey = s.pendingPreKey := by
  unfold OutgoingTripleRatchet.fromSessionState SessionState.takePqRatchetState at h
  rcases hs : s.senderChain with _ | sc
  · simp [hs] at h
  · simp only [hs, mut_exec_bind, mut_exec_get, mut_exec_modifyGet] at h
    split_ifs at h
    · simp at h
    · rcases hr : s.remoteIdentity with _ | k
      · simp [hr] at h
      · simp only [hr, mut_exec_pure, Prod.mk.injEq, Except.ok.injEq] at h
        rw [← h.1, ← h.2]; exact ⟨rfl, rfl⟩

/-- Relates `SessionState.messageEncryptW` on `g.session` to `pureEvalSendWire`, giving the updated
encoded `pqSession` and wire bytes for both acknowledged and Alice-pending sessions. -/
theorem pureEvalSendWire_of_messageEncryptW
    {interp : ExternInterpretation} {W : PEParams} {st : PqParty}
    {x : RecordExtras} {g : GhostState HwBytes}
    (hwf : PqxdhPartyInSpecDomain W st) (hsess : st.session = some (x, g))
    (pt coins : HwBytes) (msg : SignalMessage) (s : SessionState HwBytes)
    (hpend_party : g.session.pendingPreKey = true → g.party = .A)
    (hencW : Proofs.libsignal.SR.SessionState.messageEncryptW
      (cryptoOf' interp) (interpW interp) protoSignalCodec (pureSpqrOf interp)
      ((pqxdhSessionParams W).sendAddrs g.party) pt coins g.session = (.ok msg, s)) :
    let pendingAddrs := if g.session.pendingPreKey then some pqHarnessAddrBytes else none
    let wire := if g.session.pendingPreKey then wirePrekey :: firstMessageBody x g.session msg
      else wireWhisper :: msg.serialized
    pureEvalSendWire (cryptoOf' interp) (interpW interp) (spqrModelOf interp)
      (pqSession x g) pendingAddrs pt coins =
      some (encodeRecordUnderExtras (fun _ => x) { g with session := s }, wire) ∧
    s.pendingPreKey = g.session.pendingPreKey ∧ s.receiverChains = g.session.receiverChains ∧
    ∃ salt msgPq, (spqrModelOf interp).send g.session.pqRatchetState coins =
      some (s.pqRatchetState, salt, msgPq) := by
  intro pendingAddrs wire
  obtain ⟨⟨hver, _, _, _, _, _, _, _, _, _, _⟩, _, _⟩ :=
    reachPqInvPure_of_wfPqFor (pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hwf) hsess
  unfold Proofs.libsignal.SR.SessionState.messageEncryptW at hencW
  have hspqr_eq : spqrOfModel (spqrModelOf interp) = pureSpqrOf interp := rfl
  rcases hfrom : Mut.exec OutgoingTripleRatchet.fromSessionState g.session with ⟨_ | otr, taken⟩
  · rw [hfrom] at hencW; cases hencW
  · obtain ⟨hpqr, hrc_taken⟩ := mut_exec_fromSessionState_props g.session otr taken hfrom
    obtain ⟨hloc, hpend_taken⟩ := fromSessionState_extra_props g.session otr taken hfrom
    rw [hfrom] at hencW; dsimp only at hencW
    have had : g.session.encryptAddresses ((pqxdhSessionParams W).sendAddrs g.party) = pendingAddrs := by
      cases hp : g.session.pendingPreKey
      · simp [SessionState.encryptAddresses, pendingAddrs, hp]
      · simp [SessionState.encryptAddresses, pendingAddrs, hp, hpend_party hp,
          sendAddrs_A_eq_serializeAddresses W, show serializeAddresses (partyAddress .A)
            (partyAddress .B) = pqHarnessAddrBytes by decide]
    rw [had, ← hspqr_eq] at hencW
    rcases henc_otr : Mut.exec (Proofs.libsignal.SR.OutgoingTripleRatchet.encryptW
        (cryptoOf' interp) (interpW interp) protoSignalCodec
        (spqrOfModel (spqrModelOf interp)) pt pendingAddrs coins) otr with ⟨_ | sm, otr'⟩
    · rw [henc_otr] at hencW; cases hencW
    · rw [henc_otr] at hencW; dsimp only at hencW
      have hpair' : sm = msg ∧ otr'.applyToSessionState taken = s :=
        ⟨by injection hencW with h1 _; injection h1, by injection hencW⟩
      rcases hpair' with ⟨rfl, rfl⟩
      obtain ⟨_, salt, msgPq, hsend⟩ := mut_exec_encryptW_ok_inv henc_otr
      refine ⟨?_, hpend_taken, hrc_taken, salt, msgPq, hpqr ▸ hsend⟩
      have hs_pend : (otr'.applyToSessionState taken).pendingPreKey = g.session.pendingPreKey :=
        hpend_taken
      unfold pureEvalSendWire; rw [pqSession_state, hfrom]; dsimp only
      cases hp : g.session.pendingPreKey
      · simp only [pqSession, pendingAddrs, wire, hp, Bool.false_eq_true, ↓reduceIte] at henc_otr ⊢
        rw [henc_otr]; dsimp only; rw [encodeRecordX_eq_encodeRecord_pqSession]
        simp only [pqSession, hs_pend, hp, Bool.false_eq_true, ↓reduceIte]; rfl
      · have hver8 : BitVec.ofNat 8 g.session.version.toNat = 4#8 := by
          simp [SessionState.version, hver]
        simp only [pqSession, pendingAddrs, wire, hp, ↓reduceIte] at henc_otr ⊢
        rw [henc_otr]; dsimp only; rw [encodeRecordX_eq_encodeRecord_pqSession]
        simp only [pqSession, hs_pend, hp, ↓reduceIte, firstMessageBody, hver8, hloc]; rfl

/-! ## Post-Session Canonicality and Return Contracts -/

theorem postSend_canon_of_reachPq {W : PEParams} {me : LocalIdentity}
    {x : RecordExtras} {g g₀' : GhostState HwBytes} {s : SessionState HwBytes}
    (hR' : ReachablePqxdhSession W me x g₀') (hs' : g₀'.session = s)
    (hlen32 : (encodeRecordUnderExtras (fun _ => x) { g with session := s }).length < 2 ^ 32) :
    let sess' := pqSession x { g with session := s }
    let retState := encodeRecordUnderExtras (fun _ => x) { g with session := s }
    slots_RecordCanonical_Q slots_NonEmptyV1Q retState sess' ∧
    slots_RecordInScopeP ⟨some sess'⟩ ∧ slots_RecordScopeP slots_NonEmptyV1Q ⟨some sess'⟩ ∧
    sess'.state.remoteIdentity.isSome = true :=
  recordCanon_of_reachPqInv (reachPq_invFor (reachablePqxdhSessionFor_partyAddress_iff.mpr hR'))
    hs'.symm hlen32

private theorem pqSendModel_eval_setup
    {interp : ExternInterpretation} {W : PEParams} (hb : ModelHookBridge interp W)
    {st st' : PqParty} {x : RecordExtras} {g : GhostState HwBytes}
    {pt r_coins wire : HwBytes} (hwf : PqxdhPartyInSpecDomain W st) (hsess : st.session = some (x, g))
    (hpend_party : g.session.pendingPreKey = true → g.party = .A)
    (hpt : pt.length < 2 ^ 32) (hrcoins : r_coins.length = 64)
    (hmodel : pqSendModel W st pt r_coins = some (some (st', wire))) :
    let coins := sendCoinsOf interp g.session.pqRatchetState r_coins
    let pendingAddrs := if g.session.pendingPreKey then some pqHarnessAddrBytes else none
    let retState := encodeRecordUnderExtras (fun _ => x) ((pqxdhSessionParams W).send g pt r_coins).1
    ∃ (s : SessionState HwBytes) (salt : CryptoGames.HKDF.Salt) (msgPq : HwBytes)
      (g₀' : GhostState HwBytes),
      wire.length < 2 ^ 64 ∧
      retState = encodeRecordUnderExtras (fun _ => x) { g with session := s } ∧
      pureEvalSendWire (cryptoOf' interp) (interpW interp) (spqrModelOf interp) (pqSession x g)
        pendingAddrs pt coins = some (retState, wire) ∧
      s.pendingPreKey = g.session.pendingPreKey ∧ s.receiverChains = g.session.receiverChains ∧
      (spqrModelOf interp).send g.session.pqRatchetState coins = some (s.pqRatchetState, salt, msgPq) ∧
      ReachablePqxdhSession W st.me x g₀' ∧ g₀'.session = s ∧
      slots_RecordCanonical_Q slots_NonEmptyV1Q (encodeRecordUnderExtras (fun _ => x) g)
        (pqSession x g) := by
  intro coins pendingAddrs retState
  have hwfF := pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hwf
  change pqSendModelFor W (partyAddress .A) (partyAddress .B) st pt r_coins =
    some (some (st', wire)) at hmodel
  obtain ⟨msg, s, _, henc, _, _, hsend1, _, hwire⟩ := pqSendModelFor_eq_some_some hsess hmodel
  have hmsg_lt := pqSendModelFor_wire_lt_2_64 hwfF hsess hpt hmodel
  have hencW : Proofs.libsignal.SR.SessionState.messageEncryptW (cryptoOf' interp) (interpW interp)
      protoSignalCodec (pureSpqrOf interp) ((pqxdhSessionParams W).sendAddrs g.party) pt coins
      g.session = (.ok msg, s) := by
    rw [sessionState_messageEncryptW_sendCoinsOf interp (cryptoOf' interp) (interpW interp)
      protoSignalCodec ((pqxdhSessionParams W).sendAddrs g.party) pt hrcoins g.session]
    exact (messageEncrypt_eq_messageEncryptW_of_bridge hb
      ((pqxdhSessionParams W).sendAddrs g.party) pt r_coins g.session).symm.trans henc
  obtain ⟨heval, hs_pend, hs_rc, salt, msgPq, hsend⟩ :=
    pureEvalSendWire_of_messageEncryptW hwf hsess pt coins msg s hpend_party hencW
  have hret_eq : retState = encodeRecordUnderExtras (fun _ => x) { g with session := s } := by
    change encodeRecordUnderExtras (fun _ => x)
      ((pqxdhSessionParamsFor W (partyAddress .A) (partyAddress .B)).send g pt r_coins).1 = _
    rw [hsend1]; rfl
  obtain ⟨hinv, _, hlen31⟩ := reachPqInvPure_of_wfPqFor hwfF hsess
  obtain ⟨g₀', hR', _, hs'⟩ := reachPqFor_afterSend_of_wfPqFor hwfF hsess henc
  exact ⟨s, salt, msgPq, g₀', hmsg_lt, hret_eq, by rw [hret_eq, hwire]; exact heval,
    hs_pend, hs_rc, hsend, reachablePqxdhSessionFor_partyAddress_iff.mp hR', hs',
    (recordCanon_of_reachPqInv hinv rfl (by omega)).1⟩

private theorem postSend_growth_canon {interp : ExternInterpretation} {W : PEParams}
    {me : LocalIdentity} {x : RecordExtras} {g g₀' : GhostState HwBytes} {s : SessionState HwBytes}
    {coins msgPq : HwBytes} {salt : CryptoGames.HKDF.Salt}
    (hrc₀ : slots_RecordCanonical_Q slots_NonEmptyV1Q (encodeRecordUnderExtras (fun _ => x) g)
      (pqSession x g))
    (hooo : SpqrOooBounded g.session.pqRatchetState)
    (hrec_lt : (encodeRecordUnderExtras (fun _ => x) g).length < 2 ^ 32 - 2 ^ 20)
    (hs_pend : s.pendingPreKey = g.session.pendingPreKey)
    (hs_rc : s.receiverChains = g.session.receiverChains)
    (hsend : (spqrModelOf interp).send g.session.pqRatchetState coins =
      some (s.pqRatchetState, salt, msgPq))
    (hR' : ReachablePqxdhSession W me x g₀') (hs' : g₀'.session = s) :
    let sess' := pqSession x { g with session := s }
    let retState := encodeRecordUnderExtras (fun _ => x) { g with session := s }
    SpqrOooBounded s.pqRatchetState ∧ retState.length < 2 ^ 32 ∧
    slots_RecordCanonical_Q slots_NonEmptyV1Q retState sess' ∧
    slots_RecordInScopeP ⟨some sess'⟩ ∧ slots_RecordScopeP slots_NonEmptyV1Q ⟨some sess'⟩ ∧
    sess'.state.remoteIdentity.isSome = true := by
  obtain ⟨hooo', hpost32⟩ := encodeRecord_lt_32_of_send_growth interp (pqSession x g) s coins salt
    msgPq hrc₀.2.2 hooo (by rw [← encodeRecordX_eq_encodeRecord_pqSession]; exact hrec_lt) hs_rc hsend
  have hsess_upd : { pqSession x g with state := s } = pqSession x { g with session := s } := by
    simp [pqSession, hs_pend]
  rw [hsess_upd, ← encodeRecordX_eq_encodeRecord_pqSession] at hpost32
  exact ⟨hooo', hpost32, postSend_canon_of_reachPq hR' hs' hpost32⟩

/-- Establishes `SndWhisperRetOut` from a successful `pqSendModel` run on an acknowledged session. -/
theorem sndWhisperRetOut_of_pqSendModel
    {interp : ExternInterpretation} {W : PEParams} (hb : ModelHookBridge interp W)
    (r : ProtocolSetup) (p : Participant)
    {st st' : PqParty} {x : RecordExtras} {g : GhostState HwBytes}
    {pt r_coins wire : HwBytes} (hwf : PqxdhPartyInSpecDomain W st) (hsess : st.session = some (x, g))
    (hpfalse : g.session.pendingPreKey = false) (hooo : SpqrOooBounded g.session.pqRatchetState)
    (hpt : pt.length < 2 ^ 32) (hrcoins : r_coins.length = 64)
    (hmodel : pqSendModel W st pt r_coins = some (some (st', wire))) :
    let coins := sendCoinsOf interp g.session.pqRatchetState r_coins
    let retState := encodeRecordUnderExtras (fun _ => x) ((pqxdhSessionParams W).send g pt r_coins).1
    SndWhisperRetOut interp r p (encodeRecordUnderExtras (fun _ => x) g) pt r_coins
      (sendMidOf coins) retState wire := by
  intro coins retState
  obtain ⟨s, salt, msgPq, g₀', hmsg_lt, hret_eq, heval, hs_pend, hs_rc, hsend, hR', hs', hrc₀⟩ :=
    pqSendModel_eval_setup hb hwf hsess (fun hp => by rw [hpfalse] at hp; cases hp) hpt hrcoins hmodel
  have hlen31 := (reachPqInvPure_of_wfPqFor
    (pqxdhPartyInSpecDomainFor_partyAddress_iff.mpr hwf) hsess).2.2
  obtain ⟨hooo', hpost32, hrc', hscope_in', hscope_q', hrem_some'⟩ := postSend_growth_canon
    hrc₀ hooo (by omega) hs_pend hs_rc hsend hR' hs'
  refine ⟨by dsimp only [retState]; rw [hret_eq]; omega, hmsg_lt, fun _ hfit => ?_, fun _ => ?_⟩
  · dsimp only [retState] at hfit ⊢; rw [hret_eq] at hfit ⊢
    exact ⟨pqSession x { g with session := s }, hrc', hscope_in', hscope_q', hrem_some', by omega,
      pqSession_pendingPreKey_of_false x { g with session := s } (hs_pend.trans hpfalse), hfit, hooo'⟩
  · exact ⟨pqSession x g, coins, hrc₀, sendMidOf_cases coins,
      sendCoinsOf_prefix interp g.session.pqRatchetState r_coins, by simpa [hpfalse] using heval⟩

/-- Establishes `SndPendingRetOut` from a successful `pqSendModel` run on Alice's pending-prekey
session. -/
theorem sndPendingRetOut_of_pqSendModel
    {interp : ExternInterpretation} {W : PEParams} (hb : ModelHookBridge interp W)
    (r : ProtocolSetup)
    {st st' : PqParty} {x : RecordExtras} {g : GhostState HwBytes}
    {pt r_coins wire : HwBytes} (hwf : PqxdhPartyInSpecDomain W st) (hsess : st.session = some (x, g))
    (hpend : g.session.pendingPreKey = true) (hpartyA : g.party = .A)
    (hpt : pt.length < 2 ^ 32) (hrcoins : r_coins.length = 64)
    (hmodel : pqSendModel W st pt r_coins = some (some (st', wire))) :
    let coins := sendCoinsOf interp g.session.pqRatchetState r_coins
    let retState := encodeRecordUnderExtras (fun _ => x) ((pqxdhSessionParams W).send g pt r_coins).1
    SndPendingRetOut interp r (encodeRecordUnderExtras (fun _ => x) g) pt r_coins
      (sendMidOf coins) retState wire := by
  intro coins retState
  obtain ⟨s, salt, msgPq, g₀', hmsg_lt, hret_eq, heval, hs_pend, hs_rc, hsend, hR', hs', hrc₀⟩ :=
    pqSendModel_eval_setup hb hwf hsess (fun _ => hpartyA) hpt hrcoins hmodel
  refine ⟨hmsg_lt, fun sess hrc_sess _ _ _ _ hrec_lt hooo_sess => ?_⟩
  have hsess_eq : sess = pqSession x g := recordCanonical_Q_inj hrc_sess hrc₀; subst hsess_eq
  obtain ⟨_, hpost32, hrc', hscope_in', hscope_q', hrem_some'⟩ := postSend_growth_canon
    hrc₀ hooo_sess hrec_lt hs_pend hs_rc hsend hR' hs'
  exact ⟨by dsimp only [retState]; rw [hret_eq]; exact ⟨pqSession x { g with session := s }, hrc',
      hscope_in', hscope_q', hrem_some', by omega⟩,
    coins, sendMidOf_cases coins, sendCoinsOf_prefix interp g.session.pqRatchetState r_coins,
    by simpa [hpend] using heval⟩

end Symbolic.Swarm.CREF.Cli.Slots
