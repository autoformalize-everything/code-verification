/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Cli.RecordBridgeAux -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SessionPrimsPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.SR.SendSpecWPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Hooks2.BridgeXPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Refinement.RecordBytesBridge -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.TRREF.SpqrSemOf -- proof-setup: allow-public-import
public import LibsignalBinary.UntrustedSpecs.E2E.PqxdhDefs
public import LibsignalBinary.UntrustedSpecs.Wire.TripleRatchetDefs
import Symbolic.Proofs.Swarm.SharedHelpers

/-!
# Session-Record Canonicality and Primitive Bridges

Establishes canonical-scope properties for `PqxdhPartyInSpecDomain` sessions,
equates `encodeRecordUnderExtras` with `recordBytes`, and bridges `PEParams` encryption and
decryption primitives to `ExternInterpretation` via `ModelHookBridge`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.CREF.Cli

open DY.Libsignal (HwBytes)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification.E2E CryptoVerification.E2E.RecordX
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.SignalSession
open Proofs.libsignal.Hooks2 (cryptoOf')
open Proofs.libsignal.SR (AesW interpW cbcW)
open Symbolic.Swarm.CREF.TR.Pure (PureRecordRepr slots_SessionScopeP slots_NonEmptyV1Q
  slots_DeserializeScopeP_Q slots_RecordScopeP slots_RecordInScopeP slots_RecordCanonical_Q)
open Symbolic.Swarm.TRREF.SpqrSemOf (spqrModelOf)

attribute [local simp] mut_exec_pure mut_exec_throw mut_exec_get mut_exec_set
  mut_exec_modify mut_exec_modifyGet mut_exec_liftE mut_exec_bind mut_exec_onRatchet

/-! ## Canonical Scope under `PqxdhPartyInSpecDomain` -/

theorem recordCanon_of_reachPqInv {W : PEParams} {me : LocalIdentity}
    {x : RecordExtras} {g g₀ : GhostState HwBytes}
    (hinv : ReachPqInvPure W me x g₀) (hs : g.session = g₀.session)
    (hlen32 : (encodeRecordUnderExtras (fun _ => x) g).length < 2 ^ 32) :
    let sx := pqSession x g
    slots_RecordCanonical_Q slots_NonEmptyV1Q (encodeRecordUnderExtras (fun _ => x) g) sx ∧
    slots_RecordInScopeP ⟨some sx⟩ ∧
    slots_RecordScopeP slots_NonEmptyV1Q ⟨some sx⟩ ∧
    sx.state.remoteIdentity.isSome = true := by
  intro sx
  obtain ⟨_, hseeds, hrcLe, _, ⟨rem, hrem⟩, hrep, _, hts, _, habk, hkyb⟩ := hinv
  have hscope_in : slots_RecordInScopeP ⟨some sx⟩ := fun s h => by
    cases Option.some.inj h
    refine ⟨by rw [pqSession_state, hs]; exact hseeds,
      by rw [pqSession_state, hs]; unfold maxReceiverChains at hrcLe; omega, fun k hk => ?_⟩
    simp only [sx, pqSession_pendingKyberPreKey, hs] at hk
    split at hk; · have := hkyb k hk; omega
    · cases hk
  have hscope_q := recordScopeP_of_encodeRecordX_length x g hlen32
  have hrepr : PureRecordRepr ⟨some sx⟩ := fun s h => by
    cases Option.some.inj h
    refine ⟨by rw [pqSession_state, hs]; exact hrep.1, by rw [pqSession_state, hs]; exact hrep.2,
      by dsimp [Session.Wf, sx, pqSession]; cases g.session.pendingPreKey <;> rfl,
      by simp only [sx, pqSession_aliceBaseKey]; omega⟩
  have hsp : slots_SessionScopeP sx :=
    ⟨by rw [pqSession_state, hs]; exact hrcLe,
     (fun p hp => by
       simp only [sx, pqSession_pendingPreKey, hs] at hp
       split at hp; · cases Option.some.inj hp; exact hts
       · cases hp),
     (fun k hk => by
       simp only [sx, pqSession_pendingKyberPreKey, hs] at hk
       split at hk; · exact hkyb k hk
       · cases hk),
     Or.inr (by simpa only [sx, pqSession_aliceBaseKey] using habk)⟩
  have hdeser : slots_DeserializeScopeP_Q slots_NonEmptyV1Q ⟨some sx⟩ :=
    ⟨⟨hscope_in, hscope_q, hrepr⟩, sx, rfl, hsp⟩
  exact ⟨⟨encodeRecordX_eq_encodeRecord_pqSession x g, hdeser,
      pureBinCanonSession_of_deserializeScopeP_Q_any hdeser⟩,
    hscope_in, hscope_q, by change g.session.remoteIdentity.isSome = true; rw [hs, hrem]; rfl⟩

theorem recordScopeP_of_wfPq {W : PEParams} {st : PqParty}
    {x : RecordExtras} {g : GhostState HwBytes}
    (hwf : PqxdhPartyInSpecDomain W st) (hsess : st.session = some (x, g)) :
    slots_RecordScopeP slots_NonEmptyV1Q ⟨some (pqSession x g)⟩ :=
  recordScopeP_of_encodeRecordX_length x g (by have := (reachPqInvPure_of_wfPq hwf hsess).2.2; omega)

theorem recordInScopeP_of_wfPq {W : PEParams} {st : PqParty}
    {x : RecordExtras} {g : GhostState HwBytes}
    (hwf : PqxdhPartyInSpecDomain W st) (hsess : st.session = some (x, g)) :
    slots_RecordInScopeP ⟨some (pqSession x g)⟩ :=
  let ⟨hinv, _, hlen31⟩ := reachPqInvPure_of_wfPq hwf hsess
  (recordCanon_of_reachPqInv hinv rfl (by omega)).2.1

/-- Every session stored in a `PqxdhPartyInSpecDomain` state encodes canonically under
`slots_NonEmptyV1Q`. -/
theorem recordCanonical_Q_of_wfPq {W : PEParams} {st : PqParty}
    {x : RecordExtras} {g : GhostState HwBytes}
    (hwf : PqxdhPartyInSpecDomain W st) (hsess : st.session = some (x, g)) :
    slots_RecordCanonical_Q slots_NonEmptyV1Q (encodeRecordUnderExtras (fun _ => x) g)
      (pqSession x g) :=
  let ⟨hinv, _, hlen31⟩ := reachPqInvPure_of_wfPq hwf hsess
  (recordCanon_of_reachPqInv hinv rfl (by omega)).1

/-! ## Session-Record Serialization Bridges -/

/-- Converts a `Session HwBytes` (including any pending pre-key payloads) into a `RecordRec`
with `previous = []`. -/
@[expose] def sessionToRecordRecPending (s : Session HwBytes) : DY.Libsignal.Rust.RecordRec where
  current :=
    { Swarm.Phase0WholeFunctionBridge.sessionToSessionRec s with
      pendingPreKey := s.pendingPreKey.map fun p =>
        (CryptoVerification.E2E.Record.encPendingPreKey p, [])
      pendingKyberPreKey := s.pendingKyberPreKey.map fun p =>
        (CryptoVerification.E2E.Record.encPendingKyber p, []) }
  previous := []

theorem sessionToRecordRecPending_eq_sessionToRecordRec (s : Session HwBytes)
    (hppk : s.pendingPreKey = none) (hpkp : s.pendingKyberPreKey = none) :
    sessionToRecordRecPending s = Swarm.Phase0WholeFunctionBridge.sessionToRecordRec s := by
  simp [sessionToRecordRecPending, Swarm.Phase0WholeFunctionBridge.sessionToRecordRec,
    Swarm.Phase0WholeFunctionBridge.sessionToSessionRec, hppk, hpkp]

private theorem optPendingField_eq {α : Type} (tag : Nat) (enc : α → HwBytes) (o : Option α)
    (hbound : ∀ p, o = some p → (enc p).length < 2 ^ 64)
    (htag : tag * 8 + 2 < 2 ^ 64 := by decide) :
    ((o.map fun p => (enc p, ([] : HwBytes))).map
        fun p => DY.Libsignal.Composed.Refinement.msgField tag (p.1 ++ p.2)).getD [] =
      CryptoVerification.E2E.Record.msgField tag (o.map enc) := by
  cases ho : o with
  | none => rfl
  | some p =>
    dsimp only [Option.map_some, Option.getD_some, CryptoVerification.E2E.Record.msgField]
    rw [List.append_nil]
    exact Swarm.Phase0WholeFunctionBridge.msgField_eq_lenField tag _ (hbound p ho) htag

/-- Any session `s` with `(encSession s).length < 2 ^ 64` and receiver-chain message-key seeds
`< 2 ^ 63` satisfies `recordBytes (sessionToRecordRecPending s) = encodeRecord ⟨some s⟩`. -/
theorem recordBytes_sessionToRecordRecPending_of_encSession_lt (s : Session HwBytes)
    (hsess : (CryptoVerification.E2E.Record.encSession s).length < 2 ^ 64)
    (hseeds : ∀ rc ∈ s.state.receiverChains, ∀ mk ∈ rc.messageKeys, mk.seed.length < 2 ^ 63) :
    DY.Libsignal.Composed.Refinement.recordBytes (sessionToRecordRecPending s) =
      CryptoVerification.E2E.Record.encodeRecord ⟨some s⟩ := by
  have hbf_lt : ∀ (tag : Nat) (b : HwBytes),
      (CryptoVerification.E2E.Record.bytesField tag b).length ≤
        (CryptoVerification.E2E.Record.encSession s).length → b.length < 2 ^ 64 := fun tag b hle => by
    have := _root_.Symbolic.Proofs.Swarm.SharedHelpers.record_bytesField_payload_le tag b; omega
  have hmf_lt : ∀ (tag : Nat) (b : HwBytes),
      (CryptoVerification.E2E.Record.msgField tag (some b)).length ≤
        (CryptoVerification.E2E.Record.encSession s).length → b.length < 2 ^ 64 := fun tag b hle => by
    have := _root_.Symbolic.Proofs.Swarm.SharedHelpers.lenField_payload_le tag b
    dsimp only [CryptoVerification.E2E.Record.msgField] at hle; omega
  have hsc_eq : ((s.state.senderChain.map Swarm.Phase0WholeFunctionBridge.senderChainToChainRec).map
        fun sc => DY.Libsignal.Composed.Refinement.msgField 6
          (DY.Libsignal.Composed.Refinement.chainBytes sc)).getD [] =
      CryptoVerification.E2E.Record.msgField 6
        (s.state.senderChain.map CryptoVerification.E2E.Record.encSenderChain) := by
    cases hsc : s.state.senderChain with
    | none => rfl
    | some sc =>
      dsimp only [Option.map_some, Option.getD_some, CryptoVerification.E2E.Record.msgField]
      have hsc_len := hmf_lt 6 (CryptoVerification.E2E.Record.encSenderChain sc) (by
        simp only [CryptoVerification.E2E.Record.encSession, hsc, Option.map_some, List.length_append]
        omega)
      unfold Swarm.Phase0WholeFunctionBridge.senderChainToChainRec
      rw [Swarm.Phase0WholeFunctionBridge.chainBytes_sender_eq_encSenderChain sc,
        Swarm.Phase0WholeFunctionBridge.msgField_eq_lenField 6 _ hsc_len]
  have hrc_eq : ((s.state.receiverChains.map Swarm.Phase0WholeFunctionBridge.receiverChainToChainRec).flatMap
        fun rc => DY.Libsignal.Composed.Refinement.msgField 7 (DY.Libsignal.Composed.Refinement.chainBytes rc)) =
      (s.state.receiverChains.map fun c =>
        CryptoVerification.E2E.Record.lenField 7 (CryptoVerification.E2E.Record.encReceiverChain c)).flatten := by
    rw [List.flatMap_map, List.flatMap_def]; congr 1
    refine List.map_congr_left fun rc hrc => ?_
    have h1 := _root_.Symbolic.Proofs.Swarm.SharedHelpers.encReceiverChain_le_encSession s rc hrc
    rw [Swarm.Phase0WholeFunctionBridge.chainBytes_receiver_eq_encReceiverChain rc (hseeds rc hrc),
      Swarm.Phase0WholeFunctionBridge.msgField_eq_lenField 7 _ (by omega)]
  have hppk_eq := optPendingField_eq 9 CryptoVerification.E2E.Record.encPendingPreKey s.pendingPreKey
    fun p hp => hmf_lt 9 (CryptoVerification.E2E.Record.encPendingPreKey p) (by
      simp only [CryptoVerification.E2E.Record.encSession, hp, Option.map_some, List.length_append]
      omega)
  have hpkp_eq := optPendingField_eq 14 CryptoVerification.E2E.Record.encPendingKyber s.pendingKyberPreKey
    fun p hp => hmf_lt 14 (CryptoVerification.E2E.Record.encPendingKyber p) (by
      simp only [CryptoVerification.E2E.Record.encSession, hp, Option.map_some, List.length_append]
      omega)
  unfold DY.Libsignal.Composed.Refinement.recordBytes sessionToRecordRecPending
    Swarm.Phase0WholeFunctionBridge.sessionToSessionRec
    CryptoVerification.E2E.Record.encodeRecord CryptoVerification.E2E.Record.msgField
  simp only [List.flatMap_nil, List.append_nil, Option.map_some, Function.comp_def]
  refine (congrArg (DY.Libsignal.Composed.Refinement.msgField 1) ?_).trans
    (Swarm.Phase0WholeFunctionBridge.msgField_eq_lenField 1 _ (by omega))
  unfold CryptoVerification.E2E.Record.encSession
  rw [Swarm.Phase0WholeFunctionBridge.u32Field_eq_uint32Field 1,
    Swarm.Phase0WholeFunctionBridge.bytesField_eq_record_bytesField 2 _
      (hbf_lt 2 _ (by unfold CryptoVerification.E2E.Record.encSession; simp only [List.length_append]; omega)),
    Swarm.Phase0WholeFunctionBridge.bytesField_eq_record_bytesField 3 _
      (hbf_lt 3 _ (by unfold CryptoVerification.E2E.Record.encSession; simp only [List.length_append]; omega)),
    Swarm.Phase0WholeFunctionBridge.bytesField_eq_record_bytesField 4 _
      (hbf_lt 4 _ (by unfold CryptoVerification.E2E.Record.encSession; simp only [List.length_append]; omega)),
    Swarm.Phase0WholeFunctionBridge.u32Field_eq_uint32Field 5,
    hsc_eq, hrc_eq, hppk_eq,
    Swarm.Phase0WholeFunctionBridge.u32Field_eq_uint32Field 10,
    Swarm.Phase0WholeFunctionBridge.u32Field_eq_uint32Field 11,
    Swarm.Phase0WholeFunctionBridge.bytesField_eq_record_bytesField 13 _
      (hbf_lt 13 _ (by unfold CryptoVerification.E2E.Record.encSession; simp only [List.length_append]; omega)),
    hpkp_eq,
    Swarm.Phase0WholeFunctionBridge.bytesField_eq_record_bytesField 15 _
      (hbf_lt 15 _ (by unfold CryptoVerification.E2E.Record.encSession; simp only [List.length_append]; omega))]

theorem recordBytes_sessionToRecordRecPending_of_encodeRecord_lt (s : Session HwBytes)
    (hlen : (CryptoVerification.E2E.Record.encodeRecord ⟨some s⟩).length < 2 ^ 63) :
    DY.Libsignal.Composed.Refinement.recordBytes (sessionToRecordRecPending s) =
      CryptoVerification.E2E.Record.encodeRecord ⟨some s⟩ := by
  have hsess : (CryptoVerification.E2E.Record.encSession s).length < 2 ^ 63 :=
    Nat.lt_of_le_of_lt (_root_.Symbolic.Proofs.Swarm.SharedHelpers.encSession_le_encodeRecord s) hlen
  exact recordBytes_sessionToRecordRecPending_of_encSession_lt s (by omega) fun rc hrc mk hmk => by
    have := _root_.Symbolic.Proofs.Swarm.SharedHelpers.encReceiverChain_le_encSession s rc hrc
    have := _root_.Symbolic.Proofs.Swarm.SharedHelpers.seed_le_encReceiverChain rc mk hmk
    omega

theorem encodeRecordX_eq_recordBytesPending_of_wfPq
    {W : PEParams} {st : PqParty} {x : RecordExtras} {g : GhostState HwBytes}
    (hwf : PqxdhPartyInSpecDomain W st) (hsess : st.session = some (x, g)) :
    encodeRecordUnderExtras (fun _ => x) g =
      DY.Libsignal.Composed.Refinement.recordBytes (sessionToRecordRecPending (pqSession x g)) := by
  have hlen31 := (reachPqInvPure_of_wfPq hwf hsess).2.2
  have henc := encodeRecordX_eq_encodeRecord_pqSession x g
  rw [henc, recordBytes_sessionToRecordRecPending_of_encodeRecord_lt (pqSession x g) (by rw [← henc]; omega)]

theorem encodeRecordX_eq_recordBytes_of_wfPq
    {W : PEParams} {st : PqParty} {x : RecordExtras} {g : GhostState HwBytes}
    (hwf : PqxdhPartyInSpecDomain W st) (hsess : st.session = some (x, g))
    (hppk : g.session.pendingPreKey = false) :
    encodeRecordUnderExtras (fun _ => x) g =
      DY.Libsignal.Composed.Refinement.recordBytes
        (Swarm.Phase0WholeFunctionBridge.sessionToRecordRec (pqSession x g)) := by
  rw [encodeRecordX_eq_recordBytesPending_of_wfPq hwf hsess,
    sessionToRecordRecPending_eq_sessionToRecordRec _
      (pqSession_pendingPreKey_of_false x g hppk) (pqSession_pendingKyberPreKey_of_false x g hppk)]

/-! ## Primitive Hook Bridge and Coin Irrelevance -/

/-- Agreement of cryptographic, AES-CBC, and SPQR primitives between `interp` and `W`. -/
structure ModelHookBridge (interp : ExternInterpretation) (W : PEParams) : Prop where
  crypto    : W.C = cryptoOf' interp W.C.E W.C.D
  aesCbc    : interpW interp = cbcW W.C
  spqrModel : pqxdhSpqrModel W = spqrModelOf interp

/-- Pure `Spqr` record induced by `spqrModelOf interp`. -/
@[expose] def pureSpqrOf (interp : ExternInterpretation) : Spqr HwBytes HwBytes :=
  let M := spqrModelOf interp
  ⟨fun _ _ => [], M.send, M.recv, M.sendPanics, M.recvPanics⟩

theorem tryDecryptFromRecord_eq_tryDecryptFromRecordW_of_bridge
    {interp : ExternInterpretation} {W : PEParams} (hb : ModelHookBridge interp W)
    (expected : Option HwBytes) (msg : SignalMessage) (ty : MessageType)
    (coins : BitVec 256) (st : SessionState HwBytes) :
    SessionState.tryDecryptFromRecord W.C (pqxdhSpqrSession W) expected msg ty coins st =
      Proofs.libsignal.SR.SessionState.tryDecryptFromRecordW (cryptoOf' interp)
        (interpW interp) (pureSpqrOf interp) expected msg ty coins st := by
  have hcongr : ∀ {C₁ C₂ : Crypto}, C₁.F = C₂.F → C₁.X = C₂.X → C₁.pubKey = C₂.pubKey →
      Proofs.libsignal.SR.SessionState.tryDecryptFromRecordW C₁ (interpW interp)
        (pqxdhSpqrSession W) expected msg ty coins st =
      Proofs.libsignal.SR.SessionState.tryDecryptFromRecordW C₂ (interpW interp)
        (pqxdhSpqrSession W) expected msg ty coins st := by
    rintro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ rfl rfl rfl; rfl
  rw [← Proofs.libsignal.SR.SessionState.tryDecryptFromRecordW_cbcW, ← hb.aesCbc,
    hcongr (C₂ := cryptoOf' interp) (by rw [hb.crypto]; rfl) (by rw [hb.crypto]; rfl)
      (by rw [hb.crypto]; rfl)]
  have hrecv : (pqxdhSpqrSession W).recv = (pureSpqrOf interp).recv := by
    change (pqxdhSpqrModel W).recv = (spqrModelOf interp).recv; rw [hb.spqrModel]
  have hpan : (pqxdhSpqrSession W).recvPanics = (pureSpqrOf interp).recvPanics := by
    change (pqxdhSpqrModel W).recvPanics = (spqrModelOf interp).recvPanics; rw [hb.spqrModel]
  unfold Proofs.libsignal.SR.SessionState.tryDecryptFromRecordW; split; · rfl
  congr 1; unfold Proofs.libsignal.SR.SessionState.tryDecryptWithStateW
    Proofs.libsignal.SR.TripleRatchet.decryptW; simp only [hrecv, hpan]

theorem messageEncrypt_eq_messageEncryptW_of_bridge
    {interp : ExternInterpretation} {W : PEParams} (hb : ModelHookBridge interp W)
    (addrs : Option HwBytes) (m r : HwBytes) (st : SessionState HwBytes) :
    SessionState.messageEncrypt W.C protoSignalCodec (pqxdhSpqrSession W) addrs m r st =
      Proofs.libsignal.SR.SessionState.messageEncryptW (cryptoOf' interp)
        (interpW interp) protoSignalCodec (pureSpqrOf interp) addrs m r st := by
  have hcongr : ∀ {C₁ C₂ : Crypto}, C₁.F = C₂.F →
      Proofs.libsignal.SR.SessionState.messageEncryptW C₁ (interpW interp) protoSignalCodec
        (pqxdhSpqrSession W) addrs m r st =
      Proofs.libsignal.SR.SessionState.messageEncryptW C₂ (interpW interp) protoSignalCodec
        (pqxdhSpqrSession W) addrs m r st := by
    rintro ⟨_, _, _, _, _⟩ ⟨_, _, _, _, _⟩ rfl; rfl
  rw [← Proofs.libsignal.SR.SessionState.messageEncryptW_cbcW, ← hb.aesCbc,
    hcongr (C₂ := cryptoOf' interp) (by rw [hb.crypto]; rfl)]
  have hsend : (pqxdhSpqrSession W).send = (pureSpqrOf interp).send := by
    change (pqxdhSpqrModel W).send = (spqrModelOf interp).send; rw [hb.spqrModel]
  have hpan : (pqxdhSpqrSession W).sendPanics = (pureSpqrOf interp).sendPanics := by
    change (pqxdhSpqrModel W).sendPanics = (spqrModelOf interp).sendPanics; rw [hb.spqrModel]
  unfold Proofs.libsignal.SR.SessionState.messageEncryptW
  rcases Mut.exec OutgoingTripleRatchet.fromSessionState st with ⟨_ | session, taken⟩; · rfl
  dsimp only; congr 1
  unfold Proofs.libsignal.SR.OutgoingTripleRatchet.encryptW; simp only [hsend, hpan]

/-- Predicate characterizing when `tryDecryptWithState` draws fresh DH ratchet coins. -/
abbrev drawsCoins {PQ : Type} (C : Crypto) (st : SessionState PQ) (their : PublicKey) : Bool :=
  Symbolic.Swarm.CREF.CliPure.pureDrawsCoins C st their

/-- When `drawsCoins C st msg.senderRatchetKey = false` and `st.remoteIdentity.isSome = true`,
`SessionState.tryDecryptFromRecordW` is independent of the coin input. -/
theorem tryDecryptFromRecordW_coins_irrel_of_drawsCoins_false {PQ PQC : Type} [Inhabited PQ]
    (C : Crypto) (W_aes : AesW) (spqr : Spqr PQ PQC)
    (expected : Option (List (BitVec 8))) (msg : SignalMessage) (msgType : MessageType)
    (c₁ c₂ : BitVec 256) (st : SessionState PQ) (hrem : st.remoteIdentity.isSome = true)
    (hno : drawsCoins C st msg.senderRatchetKey = false) :
    Proofs.libsignal.SR.SessionState.tryDecryptFromRecordW C W_aes spqr expected msg msgType c₁ st =
      Proofs.libsignal.SR.SessionState.tryDecryptFromRecordW C W_aes spqr expected msg msgType c₂ st := by
  let r0 : RatchetState :=
    ⟨st.rootKey, st.senderChain, st.receiverChains, st.previousCounter, maxForwardJumps⟩
  have hens : Mut.exec (RatchetState.ensureReceiverChain C msg.senderRatchetKey c₁) r0 =
      Mut.exec (RatchetState.ensureReceiverChain C msg.senderRatchetKey c₂) r0 := by
    unfold drawsCoins Symbolic.Swarm.CREF.CliPure.pureDrawsCoins at hno
    rw [hrem, Bool.true_and] at hno
    unfold RatchetState.ensureReceiverChain; simp only [mut_exec_bind, mut_exec_get, mut_exec_liftE]
    rcases hf : r0.findReceiverChainKey msg.senderRatchetKey with _ | (_ | _)
    · rfl
    · simp only [r0] at hf; simp only [hf] at hno
      unfold RatchetState.dhRatchetStep; simp only [mut_exec_bind, mut_exec_get]
      rcases hsc : st.senderChain with _ | sc; · simp only [r0, hsc]
      simp only [hsc] at hno
      simp only [r0, hsc, RatchetState.takeRootKey, mut_exec_modifyGet, mut_exec_bind, mut_exec_liftE]
      rcases hrc : rootCreateChain C st.rootKey msg.senderRatchetKey sc.ratchetKey.privateKey with _ | _
      · rfl
      · rw [hrc] at hno; cases hno
    · rfl
  unfold Proofs.libsignal.SR.SessionState.tryDecryptFromRecordW; split; · rfl
  congr 1; rcases hrem_opt : st.remoteIdentity with _ | remIk
  · rw [hrem_opt] at hrem; cases hrem
  unfold Proofs.libsignal.SR.SessionState.tryDecryptWithStateW
    TripleRatchet.fromSessionState SessionState.takeRatchetState SessionState.takePqRatchetState
  simp only [hrem_opt, mut_exec_bind, mut_exec_modifyGet, mut_exec_get, mut_exec_pure]
  have htr : ∀ (tr : TripleRatchet PQ), tr.ratchet = r0 →
      Mut.exec (Proofs.libsignal.SR.TripleRatchet.decryptW C W_aes spqr expected msg msgType c₁) tr =
        Mut.exec (Proofs.libsignal.SR.TripleRatchet.decryptW C W_aes spqr expected msg msgType c₂) tr := by
    intro tr htr_eq; unfold Proofs.libsignal.SR.TripleRatchet.decryptW
    simp only [mut_exec_bind, mut_exec_onRatchet]; rw [htr_eq, hens]
  rw [htr _ rfl]

end Symbolic.Swarm.CREF.Cli
