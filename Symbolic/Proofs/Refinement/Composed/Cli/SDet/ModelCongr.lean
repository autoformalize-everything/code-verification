/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Refinement.Composed.Cli.SDet.Defs
public import Symbolic.Proofs.Refinement.Composed.Cli.SDet.FilesOfAlg -- proof-setup: allow-public-import
import Symbolic.Proofs.Refinement.Composed.Cli.ParD3OverlapGates
import Symbolic.Proofs.Refinement.Composed.Cli.ParD7PureGates
import Symbolic.Proofs.Refinement.Composed.Cli.SDet.ModelCongrD7
import Symbolic.Proofs.Refinement.Composed.Cli.SDet.XIndep
import Symbolic.Proofs.Refinement.Composed.Cli.Transfer

/-!
# Model Congruence and Determinism Assembly

Defines `SDetBridges`, proves congruence of the PQXDH CLI models under `PqPartyEquiv`, and
derives `PqModelPost` from `Draft.PqModelRel` (`sdet_of_bridges`).
-/

public section

set_option autoImplicit false

namespace DY.Libsignal.Composed.Refinement.Cli.SDet

open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open CryptoGames.LibsignalSession (GhostState SessionState OutgoingTripleRatchet TripleRatchet
  SignalMessage MessageType IdentityKey)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.E2E (PreKeyBundleFields PreKeyMessageFields UnreachedPqxdhPrimitives PEParams
  RecordExtras initiateTapeLen wireWhisper wirePrekey initiateState recvPrekeyState pqxdhSpqrSession
  pqxdhSessionParams firstMessageBody)
open CryptoVerification.SignalSession
open DY.Libsignal.Composed.Refinement.Cli (ScrubAgree pqRecvPrekeyModel_eq_some_none_of_parsePreKey_bytes_none
  a2_untyped_vacuous_on_bytes preKeyOfBody?_bytes_of_parsePreKey_some
  pqRecvMatchingFieldsModel_eq_pqRecvPrekeyModel eq_of_preKeyOfBody?_bytes_some
  publicBundleOf_injective)

structure SDetBridges : Prop where
  init_send_false : ∀ {P : PEParams} {st₀ st₁ : PqParty} {b₀ : PreKeyBundleFields}
      {t₀ : List.Vector (BitVec 8) initiateTapeLen} {m₁ : HwBytes} {r₁ : List.Vector (BitVec 8) 64},
    InputsEquiv (pqInitInputs P st₀ b₀ t₀) (pqSendInputs P st₁ m₁ r₁) → False
  init_recv_false : ∀ {P : PEParams} {st₀ st₁ : PqParty} {b₀ : PreKeyBundleFields}
      {t₀ : List.Vector (BitVec 8) initiateTapeLen} {c₁ : HwBytes} {rc₁ : BitVec 256},
    InputsEquiv (pqInitInputs P st₀ b₀ t₀) (pqRecvInputs P st₁ c₁ rc₁) → False
  send_recv_false : ∀ {P : PEParams} {st₀ st₁ : PqParty} {m₀ : HwBytes}
      {r₀ : List.Vector (BitVec 8) 64} {c₁ : HwBytes} {rc₁ : BitVec 256},
    InputsEquiv (pqSendInputs P st₀ m₀ r₀) (pqRecvInputs P st₁ c₁ rc₁) → False
  whisper_prekey_false : ∀ {P : PEParams} {st₀ st₁ : PqParty} {body₀ : HwBytes}
      {rc₀ : BitVec 256} {m₁ : PreKeyMessageFields} {rc₁ : BitVec 256},
    InputsEquiv (pqRecvInputs P st₀ (wireWhisper :: body₀) rc₀)
                (pqRecvInputs P st₁ (wirePrekey :: m₁.bytes) rc₁) → False
  whisper_other_false : ∀ {P : PEParams} {st₀ st₁ : PqParty} {body₀ : HwBytes}
      {rc₀ : BitVec 256} {c₁ : HwBytes} {rc₁ : BitVec 256},
    c₁.head? ≠ some wireWhisper →
    InputsEquiv (pqRecvInputs P st₀ (wireWhisper :: body₀) rc₀)
                (pqRecvInputs P st₁ c₁ rc₁) → False
  prekey_other_false : ∀ {P : PEParams} {st₀ st₁ : PqParty} {m₀ : PreKeyMessageFields}
      {rc₀ : BitVec 256} {c₁ : HwBytes} {rc₁ : BitVec 256},
    c₁.head? ≠ some wirePrekey →
    InputsEquiv (pqRecvInputs P st₀ (wirePrekey :: m₀.bytes) rc₀)
                (pqRecvInputs P st₁ c₁ rc₁) → False
  init_extract : ∀ {P : PEParams} {st₀ st₁ : PqParty} {b₀ b₁ : PreKeyBundleFields}
      {t₀ t₁ : List.Vector (BitVec 8) initiateTapeLen},
    InputsEquiv (pqInitInputs P st₀ b₀ t₀) (pqInitInputs P st₁ b₁ t₁) →
    b₀ = b₁ ∧ t₀ = t₁ ∧ ∀ p, filesOf (encodeDir P st₀) p = filesOf (encodeDir P st₁) p
  send_extract : ∀ {P : PEParams} {st₀ st₁ : PqParty} {m₀ m₁ : HwBytes}
      {r₀ r₁ : List.Vector (BitVec 8) 64},
    InputsEquiv (pqSendInputs P st₀ m₀ r₀) (pqSendInputs P st₁ m₁ r₁) →
    m₀ = m₁ ∧ r₀ = r₁ ∧ ∀ p, filesOf (encodeDir P st₀) p = filesOf (encodeDir P st₁) p
  whisper_extract : ∀ {P : PEParams} {st₀ st₁ : PqParty} {body₀ body₁ : HwBytes}
      {rc₀ rc₁ : BitVec 256},
    InputsEquiv (pqRecvInputs P st₀ (wireWhisper :: body₀) rc₀)
                (pqRecvInputs P st₁ (wireWhisper :: body₁) rc₁) →
    body₀ = body₁ ∧ rc₀ = rc₁ ∧ ∀ p, filesOf (encodeDir P st₀) p = filesOf (encodeDir P st₁) p
  prekey_extract : ∀ {P : PEParams} {st₀ st₁ : PqParty} {m₀ m₁ : PreKeyMessageFields}
      {rc₀ rc₁ : BitVec 256},
    m₀.inner.length + 2048 < 2 ^ 32 →
    m₁.inner.length + 2048 < 2 ^ 32 →
    InputsEquiv (pqRecvInputs P st₀ (wirePrekey :: m₀.bytes) rc₀)
                (pqRecvInputs P st₁ (wirePrekey :: m₁.bytes) rc₁) →
    m₀ = m₁ ∧ rc₀ = rc₁ ∧ ∀ p, filesOf (encodeDir P st₀) p = filesOf (encodeDir P st₁) p
  party_equiv_of_files : ∀ {P : PEParams} {st st' : PqParty},
    PqxdhPartyInSpecDomain P st → PqxdhPartyInSpecDomain P st' →
    (∀ p, filesOf (encodeDir P st) p = filesOf (encodeDir P st') p) →
    PqPartyEquiv st st'
  files_of_party_equiv : ∀ (P : PEParams) {st st' : PqParty},
    PqPartyEquiv st st' → ∀ p, filesOf (encodeDir P st) p = filesOf (encodeDir P st') p

theorem pqRecvWhisper_wirePrekey_false {P : PEParams} {st₀ st₁ : PqParty}
    {body₀ body₁ : HwBytes} {rc₀ rc₁ : BitVec 256}
    (h : InputsEquiv (pqRecvInputs P st₀ (wireWhisper :: body₀) rc₀)
                     (pqRecvInputs P st₁ (wirePrekey :: body₁) rc₁)) : False := by
  have h0 : wireWhisper = wirePrekey := (List.cons.inj h.2.2.1).1; revert h0; decide

/-! ## Basic congruence for `trusts`, `PqSessionMatches`, and store maps -/

theorem PqPartyEquiv.trusts_eq {st st' : PqParty} (h : PqPartyEquiv st st') (k : IdentityKey) :
    st.trusts k = st'.trusts k := by unfold PqParty.trusts; rw [h.peerId_eq]

theorem PqSessionEquiv.matches_iff {x x' : RecordExtras} {g g' : GhostState HwBytes}
    (h : PqSessionEquiv x g x' g') (m : PreKeyMessageFields) :
    PqSessionMatches x g m ↔ PqSessionMatches x' g' m := by
  unfold PqSessionMatches; rw [h.aliceBase_eq, h.session_eq]

private theorem map_fst_assoc_update {α : Type} (l : List (BitVec 32 × α))
    (j : BitVec 32) (f : α → α) :
    ((l.map fun (i, v) => if i = j then (i, f v) else (i, v)).map (·.1)) = l.map (·.1) := by
  induction l with
  | nil => rfl
  | cons p ps ih => rcases p with ⟨i, v⟩; by_cases hij : i = j <;> simp [hij, ih]

private theorem lookup_assoc_update {α : Type} (l : List (BitVec 32 × α))
    (j : BitVec 32) (f : α → α) (id : BitVec 32) :
    List.lookup id (l.map fun (i, v) => if i = j then (i, f v) else (i, v)) =
      if id = j then (List.lookup id l).map f else List.lookup id l := by
  induction l with
  | nil => simp
  | cons p ps ih =>
    rcases p with ⟨i, v⟩
    by_cases hid : id = i
    · subst hid; by_cases hij : id = j <;> simp [List.lookup, hij]
    · by_cases hij : i = j
      · subst hij; simp [List.lookup, beq_false_of_ne hid, ih, hid]
      · simp [List.lookup, hij, beq_false_of_ne hid, ih]

private theorem assoc_update_congr {α : Type} {l l' : List (BitVec 32 × α)}
    (hlk : ∀ id, List.lookup id l = List.lookup id l')
    (hnd : (l.map (·.1)).Nodup ∧ (l'.map (·.1)).Nodup) (j : BitVec 32) (f : α → α) :
    (∀ id, List.lookup id (l.map fun (i, v) => if i = j then (i, f v) else (i, v)) =
           List.lookup id (l'.map fun (i, v) => if i = j then (i, f v) else (i, v))) ∧
    ((l.map fun (i, v) => if i = j then (i, f v) else (i, v)).map (·.1)).Nodup ∧
    ((l'.map fun (i, v) => if i = j then (i, f v) else (i, v)).map (·.1)).Nodup :=
  ⟨fun id => by rw [lookup_assoc_update, lookup_assoc_update, hlk],
   by rw [map_fst_assoc_update]; exact hnd.1, by rw [map_fst_assoc_update]; exact hnd.2⟩

theorem keysFor_eq_of_pqPartyEquiv {st st' : PqParty} (h : PqPartyEquiv st st')
    (m : PreKeyMessageFields) : preKeysNamedBy st m = preKeysNamedBy st' m := by
  simp only [preKeysNamedBy, h.signed_lookup, h.kyberOneTime_lookup, h.kyberLastResort_lookup,
    h.oneTime_lookup]

theorem markKyberUsed_congr {st st' : PqParty} (h : PqPartyEquiv st st') (m : PreKeyMessageFields) :
    Option.Rel PqPartyEquiv (markKyberUsed st m) (markKyberUsed st' m) := by
  let lr (s : PqParty) : Option PqParty :=
    match List.lookup m.kpkId s.kyberLastResort with
    | none => none
    | some (_, seen) =>
      if 37 * seen.length > fileCapBytes ∨ (m.spkId, m.baseKey) ∈ seen then none
      else some { s with kyberLastResort := s.kyberLastResort.map fun (i, k, sn) =>
        if i = m.kpkId then (i, k, sn ++ [(m.spkId, m.baseKey)]) else (i, k, sn) }
  have hlr : Option.Rel PqPartyEquiv (lr st) (lr st') := by
    dsimp only [lr]; rw [← h.kyberLastResort_lookup m.kpkId]
    cases List.lookup m.kpkId st.kyberLastResort with
    | none => exact .none
    | some ks =>
      rcases ks with ⟨_, seen⟩; dsimp only; split_ifs; · exact .none
      let f : PqKyberKey × List (BitVec 32 × List.Vector (BitVec 8) 32) → _ :=
        fun v => (v.1, v.2 ++ [(m.spkId, m.baseKey)])
      have hfn : (fun (x : BitVec 32 × PqKyberKey × List (BitVec 32 × List.Vector (BitVec 8) 32)) =>
          match x with | (i, k, s) => if i = m.kpkId then (i, k, s ++ [(m.spkId, m.baseKey)]) else (i, k, s)) =
          (fun (i, v) => if i = m.kpkId then (i, f v) else (i, v)) := by funext ⟨_, _, _⟩; rfl
      have ⟨hlk, hnd⟩ := assoc_update_congr h.kyberLastResort_lookup h.kyberLastResort_nodup m.kpkId f
      exact .some ⟨h.party_eq, h.me_eq, h.peerId_eq, h.session_rel, h.signed_lookup,
        h.oneTime_lookup, h.kyberOneTime_lookup, fun id => by dsimp only; rw [hfn]; exact hlk id,
        h.signed_nodup, h.oneTime_nodup, h.kyberOneTime_nodup, by dsimp only; rw [hfn]; exact hnd⟩
  unfold markKyberUsed; rw [← h.kyberOneTime_lookup m.kpkId]
  rcases List.lookup m.kpkId st.kyberOneTime with _ | (_ | _)
  · exact hlr
  · exact hlr
  · have ⟨hlk, hnd⟩ := assoc_update_congr h.kyberOneTime_lookup h.kyberOneTime_nodup m.kpkId (fun _ => none)
    exact .some ⟨h.party_eq, h.me_eq, h.peerId_eq, h.session_rel, h.signed_lookup,
      h.oneTime_lookup, hlk, h.kyberLastResort_lookup,
      h.signed_nodup, h.oneTime_nodup, hnd, h.kyberLastResort_nodup⟩

theorem removeOpk_congr {st st' : PqParty} (h : PqPartyEquiv st st') (m : PreKeyMessageFields) :
    PqPartyEquiv (removeOpk st m) (removeOpk st' m) := by
  unfold removeOpk
  cases m.opkId with
  | none => exact h
  | some j =>
    have ⟨hlk, hnd⟩ := assoc_update_congr h.oneTime_lookup h.oneTime_nodup j (fun _ => none)
    exact ⟨h.party_eq, h.me_eq, h.peerId_eq, h.session_rel, h.signed_lookup,
      hlk, h.kyberOneTime_lookup, h.kyberLastResort_lookup,
      h.signed_nodup, hnd, h.kyberOneTime_nodup, h.kyberLastResort_nodup⟩

private theorem pqPartyEquiv_with_peer_session {st₀ st₁ : PqParty}
    (hst : PqPartyEquiv st₀ st₁) (k : IdentityKey)
    {x₀ x₁ : RecordExtras} {g₀ g₁ : GhostState HwBytes} (hse : PqSessionEquiv x₀ g₀ x₁ g₁) :
    PqPartyEquiv { st₀ with peerId := some k, session := some (x₀, g₀) }
                 { st₁ with peerId := some k, session := some (x₁, g₁) } :=
  ⟨hst.party_eq, hst.me_eq, rfl, .some hse, hst.signed_lookup, hst.oneTime_lookup,
    hst.kyberOneTime_lookup, hst.kyberLastResort_lookup, hst.signed_nodup, hst.oneTime_nodup,
    hst.kyberOneTime_nodup, hst.kyberLastResort_nodup⟩

/-! ## `pendingPreKey` invariants across `messageEncrypt` and `tryDecryptFromRecord` -/

private theorem messageEncrypt_pendingPreKey {PQ PQC : Type} [Inhabited PQ]
    (C : CryptoGames.LibsignalSession.Crypto) (codec : CryptoGames.LibsignalSession.SignalMessageProtoCodec)
    (spqr : CryptoGames.LibsignalSession.Spqr PQ PQC)
    (addresses : Option (List (BitVec 8))) (ptext : List (BitVec 8)) (coins : PQC)
    (record s : SessionState PQ) (msg : SignalMessage)
    (h : SessionState.messageEncrypt C codec spqr addresses ptext coins record = (.ok msg, s)) :
    s.pendingPreKey = record.pendingPreKey := by
  unfold SessionState.messageEncrypt at h
  rcases hf : CryptoGames.LibsignalSession.Mut.exec OutgoingTripleRatchet.fromSessionState record with ⟨_ | session, taken⟩
  · rw [hf] at h; cases h
  · rw [hf] at h; dsimp only at h
    rcases he : CryptoGames.LibsignalSession.Mut.exec
        (OutgoingTripleRatchet.encrypt C codec spqr ptext (record.encryptAddresses addresses) coins) session with ⟨_ | _, _⟩
    · rw [he] at h; cases h
    · rw [he] at h; cases h
      unfold OutgoingTripleRatchet.fromSessionState SessionState.takePqRatchetState
        CryptoGames.LibsignalSession.Mut.exec at hf
      cases hsc : record.senderChain <;> cases hrm : record.remoteIdentity <;>
        simp [hsc, hrm, bind, ExceptT.bind, ExceptT.mk, ExceptT.run, ExceptT.bindCont, get, getThe,
          MonadStateOf.get, StateT.get, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
          StateT.bind, StateT.pure, StateT.run, pure, ExceptT.pure, throw, throwThe,
          MonadExceptOf.throw, liftM, monadLift, MonadLift.monadLift, ExceptT.lift,
          Functor.map, StateT.map] at hf <;>
        (split at hf <;> simp [bind, pure, StateT.bind, StateT.pure, ExceptT.bindCont] at hf)
      rcases hf with ⟨_, rfl⟩; rfl

theorem tryDecryptFromRecord_pendingPreKey {PQ PQC : Type} [Inhabited PQ]
    (C : CryptoGames.LibsignalSession.Crypto) (spqr : CryptoGames.LibsignalSession.Spqr PQ PQC)
    (expected : Option (List (BitVec 8))) (ciphertext : SignalMessage) (msgType : MessageType)
    (coins : BitVec 256) (record s : SessionState PQ) (pt : List (BitVec 8))
    (h : SessionState.tryDecryptFromRecord C spqr expected ciphertext msgType coins record =
      (.ok pt, s)) : s.pendingPreKey = false := by
  unfold SessionState.tryDecryptFromRecord at h; split at h; · cases h
  rcases hd : CryptoGames.LibsignalSession.Mut.exec
      (SessionState.tryDecryptWithState C spqr expected ciphertext msgType coins) record with ⟨_ | _, _⟩
  · rw [hd] at h; cases h
  · rw [hd] at h; cases h
    unfold SessionState.tryDecryptWithState CryptoGames.LibsignalSession.Mut.exec at hd
    dsimp only [bind, ExceptT.bind, ExceptT.mk, ExceptT.run, StateT.run, StateT.bind] at hd
    rcases hf : TripleRatchet.fromSessionState record with ⟨_ | tr0, _⟩ <;> rw [hf] at hd; · cases hd
    dsimp only [ExceptT.bindCont] at hd
    rcases hdec : TripleRatchet.decrypt C spqr expected ciphertext msgType coins tr0 with ⟨_ | _, _⟩ <;>
      rw [hdec] at hd
    · dsimp only [CryptoGames.LibsignalSession.liftE] at hd; cases hd
    · dsimp only [CryptoGames.LibsignalSession.liftE, pure, ExceptT.pure, StateT.pure,
        ExceptT.bindCont, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet,
        StateT.bind] at hd
      cases hd; rfl

/-! ## Congruence of the four `pq*Model`s and `pqxdhExpectedOutcome` -/

inductive PqModelResultEquiv :
    Option (Option (PqParty × HwBytes)) → Option (Option (PqParty × HwBytes)) → Prop
  | panic : PqModelResultEquiv none none
  | reject : PqModelResultEquiv (some none) (some none)
  | accept {st₀ st₁ : PqParty} {out : HwBytes} :
      PqPartyEquiv st₀ st₁ → PqModelResultEquiv (some (some (st₀, out))) (some (some (st₁, out)))

theorem pqInitModel_congr (X : UnreachedPqxdhPrimitives) (P : PEParams) {st₀ st₁ : PqParty}
    (hst : PqPartyEquiv st₀ st₁) (b : PreKeyBundleFields)
    (t : List.Vector (BitVec 8) initiateTapeLen) :
    PqModelResultEquiv (pqInitModel X P st₀ b t) (pqInitModel X P st₁ b t) := by
  have hini : initiateState X P st₀.party st₀.me b t = initiateState X P st₁.party st₁.me b t := by
    rw [hst.party_eq, hst.me_eq]
  unfold pqInitModel; rw [hst.trusts_eq, hini]
  cases st₁.trusts ⟨⟨b.idPub⟩⟩; · exact .reject
  rcases initiateState X P st₁.party st₁.me b t with _ | ⟨x, g⟩
  · exact .reject
  · exact .accept (pqPartyEquiv_with_peer_session hst _ (PqSessionEquiv.refl x g))

theorem pqSendModel_congr (P : PEParams) {st₀ st₁ : PqParty}
    (hst : PqPartyEquiv st₀ st₁) (m r : HwBytes) :
    PqModelResultEquiv (pqSendModel P st₀ m r) (pqSendModel P st₁ m r) := by
  unfold pqSendModel; have hr := hst.session_rel
  cases hs₀ : st₀.session <;> cases hs₁ : st₁.session <;> rw [hs₀, hs₁] at hr <;> cases hr
  · exact .reject
  · rename_i xg₀ xg₁ hse; rcases xg₀ with ⟨x₀, g₀⟩; rcases xg₁ with ⟨x₁, g₁⟩; dsimp only at hse ⊢
    rw [← hse.party_eq, ← hse.session_eq]
    rcases hm : SessionState.messageEncrypt P.C protoSignalCodec (pqxdhSpqrSession P)
        ((pqxdhSessionParams P).sendAddrs g₀.party) m r g₀.session with ⟨err | msg, s⟩
    · cases err <;> first | exact .panic | exact .reject
    · dsimp only; rcases g₀.session.remoteIdentity with _ | k; · exact .reject
      dsimp only; rw [hst.trusts_eq k]; cases st₁.trusts k; · exact .reject
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hwire : (if g₀.session.pendingPreKey then wirePrekey :: firstMessageBody x₀ g₀.session msg
          else wireWhisper :: msg.serialized) =
          (if g₀.session.pendingPreKey then wirePrekey :: firstMessageBody x₁ g₀.session msg
          else wireWhisper :: msg.serialized) := by
        cases hp : g₀.session.pendingPreKey <;> simp [hp, hse.pending_eq]
      rw [hwire]
      have hppk := messageEncrypt_pendingPreKey P.C protoSignalCodec (pqxdhSpqrSession P)
        ((pqxdhSessionParams P).sendAddrs g₀.party) m r g₀.session s msg hm
      exact .accept (pqPartyEquiv_with_peer_session hst k
        ⟨rfl, rfl, hse.remoteReg_eq, hse.localReg_eq, hse.aliceBase_eq,
          fun hp => hse.pending_eq (hppk ▸ hp)⟩)

private theorem pqDecryptOk_congr {st₀ st₁ : PqParty} (hst : PqPartyEquiv st₀ st₁)
    {x₀ x₁ : RecordExtras} {g₀ g₁ : GhostState HwBytes} (hse : PqSessionEquiv x₀ g₀ x₁ g₁)
    {P : PEParams} {msg : SignalMessage} {ty : MessageType} {rc : BitVec 256}
    {s : SessionState HwBytes} {pt : HwBytes} (k : IdentityKey)
    (hd : SessionState.tryDecryptFromRecord P.C (pqxdhSpqrSession P)
      ((pqxdhSessionParams P).expectedAddrs g₀.party) msg ty rc g₀.session = (.ok pt, s)) :
    PqModelResultEquiv
      (some (some ({ st₀ with peerId := some k, session := some (x₀, { g₀ with session := s }) }, pt)))
      (some (some ({ st₁ with peerId := some k, session := some (x₁, { g₁ with party := g₀.party, session := s }) }, pt))) :=
  let hpf := tryDecryptFromRecord_pendingPreKey P.C (pqxdhSpqrSession P)
    ((pqxdhSessionParams P).expectedAddrs g₀.party) msg ty rc g₀.session s pt hd
  .accept (pqPartyEquiv_with_peer_session hst k
    ⟨rfl, rfl, hse.remoteReg_eq, hse.localReg_eq, hse.aliceBase_eq,
      fun hp => by rw [hpf] at hp; cases hp⟩)

theorem pqDecryptWith_congr (P : PEParams) {st₀ st₁ : PqParty}
    (hst : PqPartyEquiv st₀ st₁) {x₀ x₁ : RecordExtras} {g₀ g₁ : GhostState HwBytes}
    (hse : PqSessionEquiv x₀ g₀ x₁ g₁) (msg : SignalMessage) (ty : MessageType) (rc : BitVec 256) :
    PqModelResultEquiv (pqxdhSessionDecryptModel P st₀ x₀ g₀ msg ty rc)
                       (pqxdhSessionDecryptModel P st₁ x₁ g₁ msg ty rc) := by
  unfold pqxdhSessionDecryptModel; rw [← hse.party_eq, ← hse.session_eq]
  rcases hd : SessionState.tryDecryptFromRecord P.C (pqxdhSpqrSession P)
      ((pqxdhSessionParams P).expectedAddrs g₀.party) msg ty rc g₀.session with ⟨err | pt, s⟩
  · cases err <;> first | exact .panic | exact .reject
  · dsimp only; cases s.remoteIdentity with
    | none => exact .reject
    | some k =>
      dsimp only; rw [hst.trusts_eq k]; split_ifs
      · exact .reject
      · exact pqDecryptOk_congr hst hse k hd

theorem pqRecvWhisperModel_congr (P : PEParams) {st₀ st₁ : PqParty}
    (hst : PqPartyEquiv st₀ st₁) (c : HwBytes) (rc : BitVec 256) :
    PqModelResultEquiv (pqRecvWhisperModel P st₀ c rc) (pqRecvWhisperModel P st₁ c rc) := by
  unfold pqRecvWhisperModel; have hr := hst.session_rel
  cases hs₀ : st₀.session <;> cases hs₁ : st₁.session <;> rw [hs₀, hs₁] at hr <;> cases hr
  · exact .reject
  · rename_i hse; dsimp only at hse ⊢
    cases SignalMessage.tryFrom protoSignalCodec c with
    | error _ => exact .reject
    | ok msg => exact pqDecryptWith_congr P hst hse msg .whisper rc

theorem pqRecvPrekeyModel_congr (X : UnreachedPqxdhPrimitives) (P : PEParams) {st₀ st₁ : PqParty}
    (hst : PqPartyEquiv st₀ st₁) (m : PreKeyMessageFields) (rc : BitVec 256) :
    PqModelResultEquiv (pqRecvPrekeyModel X P st₀ m rc) (pqRecvPrekeyModel X P st₁ m rc) := by
  unfold pqRecvPrekeyModel
  cases SignalMessage.tryFrom protoSignalCodec m.inner with
  | error _ => exact .reject
  | ok inner =>
    dsimp only; rw [hst.trusts_eq]; split_ifs; · exact .reject
    have hr := hst.session_rel
    cases hs₀ : st₀.session <;> cases hs₁ : st₁.session <;> rw [hs₀, hs₁] at hr <;> cases hr
    · dsimp only; rw [keysFor_eq_of_pqPartyEquiv hst m]
      rcases preKeysNamedBy st₁ m with _ | k; · exact .reject
      dsimp only; rw [hst.party_eq, hst.me_eq]
      rcases recvPrekeyState X P st₁.party st₁.me k m rc with _ | _ | ⟨x, g, _⟩
      · exact .panic
      · exact .reject
      · dsimp only; have hmku := markKyberUsed_congr hst m
        cases hm₀ : markKyberUsed st₀ m <;> cases hm₁ : markKyberUsed st₁ m <;>
          rw [hm₀, hm₁] at hmku <;> cases hmku
        · exact .reject
        · rename_i hst1
          exact .accept (pqPartyEquiv_with_peer_session (removeOpk_congr hst1 m) _ (PqSessionEquiv.refl x g))
    · rename_i xg₀ xg₁ hse; rcases xg₀ with ⟨x₀, g₀⟩; rcases xg₁ with ⟨x₁, g₁⟩; dsimp only at hse ⊢
      by_cases hmat₀ : PqSessionMatches x₀ g₀ m
      · simp only [hmat₀, (hse.matches_iff m).mp hmat₀, ↓reduceIte, ← hse.session_eq, ← hse.party_eq]
        split_ifs; · exact .reject
        rcases hd : SessionState.tryDecryptFromRecord P.C (pqxdhSpqrSession P)
            ((pqxdhSessionParams P).expectedAddrs g₀.party) inner .preKey rc g₀.session with ⟨err | pt, s⟩
        · cases err <;> first | exact .panic | exact .reject
        · exact pqDecryptOk_congr hst hse ⟨⟨m.idPub⟩⟩ hd
      · have hmat₁ : ¬ PqSessionMatches x₁ g₁ m := fun h1 => hmat₀ ((hse.matches_iff m).mpr h1)
        simp only [hmat₀, hmat₁, ↓reduceIte]; exact .reject

theorem pqObserve_congr (B : SDetBridges) (P : PEParams) {i₀ i₁ : Inputs}
    {r₀ r₁ : Option (Option (PqParty × HwBytes))}
    (hreg₀ : RegularFileList i₀.files) (hreg₁ : RegularFileList i₁.files)
    (heq : InputsEquiv i₀ i₁) (hr : PqModelResultEquiv r₀ r₁) :
    pqxdhExpectedOutcome P i₀ r₀ = pqxdhExpectedOutcome P i₁ r₁ := by
  cases hr with
  | panic => rfl
  | reject =>
    simp only [pqxdhExpectedOutcome, Option.map, observe, Outcome.exited.injEq, true_and]
    exact funext heq.2.2.2
  | accept hst =>
    simp only [pqxdhExpectedOutcome, Option.map, observe, Outcome.exited.injEq, true_and]
    funext p
    rw [filesOf_append_of_regular hreg₀ (regularFileList_encodeDir P _),
      filesOf_append_of_regular hreg₁ (regularFileList_encodeDir P _),
      B.files_of_party_equiv P hst p, heq.2.2.2 p]

/-! ## Assembling `PqModelPost` from `Draft.PqModelRel` and `SDetBridges` -/

private theorem noMatch_absurd {st₀ st₁ : PqParty} {x₁ : RecordExtras} {g₁ : GhostState HwBytes}
    {m : PreKeyMessageFields} (hst : PqPartyEquiv st₀ st₁) (hs₁ : st₁.session = some (x₁, g₁))
    (hmatch₀ : ∀ x₀ g₀, st₀.session = some (x₀, g₀) → PqSessionMatches x₀ g₀ m)
    (hnomatch₁ : ¬ PqSessionMatches x₁ g₁ m) : False := by
  have hrel := hst.session_rel; rw [hs₁] at hrel
  cases hs₀ : st₀.session <;> rw [hs₀] at hrel <;> cases hrel
  · rename_i xg₀ hse; exact hnomatch₁ ((hse.matches_iff m).mp (hmatch₀ xg₀.1 xg₀.2 hs₀))

theorem sdet_of_bridges (B : SDetBridges)
    (Xof : ExternInterpretation → UnreachedPqxdhPrimitives) (Wof : ExternInterpretation → PEParams)
    (interp : ExternInterpretation) (i : Inputs) (o : Outcome)
    (h : Draft.PqModelRel Xof Wof interp i o) : PqModelPost interp (Wof interp) i o := by
  obtain ⟨st₀, i₀, hwf₀, heq₀_d, hcall⟩ := h
  have heq₀ : InputsEquiv i i₀ := heq₀_d
  set P := Wof interp; set X₀ := Xof interp
  have hpk_only : ∀ {st₁ : PqParty} {body₁ : HwBytes} {rc₁ : BitVec 256},
      InputsEquiv i₀ (pqRecvInputs P st₁ (wirePrekey :: body₁) rc₁) →
      ∃ m₀ rc₀, m₀.inner.length + 2048 < 2 ^ 32 ∧
        (∀ x g, st₀.session = some (x, g) → PqSessionMatches x g m₀) ∧
        i₀ = pqRecvInputs P st₀ (wirePrekey :: m₀.bytes) rc₀ ∧
        o = pqxdhExpectedOutcome P i₀ (pqRecvPrekeyModel X₀ P st₀ m₀ rc₀) ∧ body₁ = m₀.bytes := by
    intro st₁ body₁ rc₁ heq
    rcases hcall with ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ | ⟨m₀, rc₀, hm₀, hmatch₀, rfl, rfl⟩
    · exact absurd heq B.init_recv_false
    · exact absurd heq B.send_recv_false
    · exact absurd heq pqRecvWhisper_wirePrekey_false
    · exact ⟨m₀, rc₀, hm₀, hmatch₀, rfl, rfl, ((List.cons.inj heq.2.2.1).2).symm⟩
  have hinitF_only : ∀ {st₁ : PqParty} {files₁ : List (String × HwBytes)}
      {t₁ : List.Vector (BitVec 8) initiateTapeLen},
      BundleFilesFlat files₁ → InputsEquiv i₀ (pqInitInputsF P st₁ files₁ t₁) →
      ∃ b₀ t₀, i₀ = pqInitInputs P st₀ b₀ t₀ ∧
        o = pqxdhExpectedOutcome P i₀ (pqInitModel X₀ P st₀ b₀ t₀) ∧
        parseBundleFiles (filesOf files₁) = some (publicBundleOf b₀) ∧ t₀ = t₁ ∧
        ∀ p, filesOf (encodeDir P st₀) p = filesOf (encodeDir P st₁) p := by
    intro st₁ files₁ t₁ hflat₁ heq
    rcases hcall with ⟨b₀, t₀, _, rfl, rfl⟩ | ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩
    · obtain ⟨hpb, rfl, hfiles⟩ := pqInitInputs_pqInitInputsF_extract hflat₁ heq
      exact ⟨b₀, t₀, rfl, rfl, hpb, rfl, hfiles⟩
    · exact absurd heq pqSendInputs_pqInitInputsF_false
    · exact absurd heq pqRecvInputs_pqInitInputsF_false
    · exact absurd heq pqRecvInputs_pqInitInputsF_false
  have hpk_obs : ∀ {X₁ st₁ m₁ rc₁}, PqxdhPartyInSpecDomain P st₁ → m₁.inner.length + 2048 < 2 ^ 32 →
      InputsEquiv i (pqRecvInputs P st₁ (wirePrekey :: m₁.bytes) rc₁) →
      o = pqxdhExpectedOutcome P (pqRecvInputs P st₁ (wirePrekey :: m₁.bytes) rc₁)
        (pqRecvPrekeyModel X₁ P st₁ m₁ rc₁) := fun {X₁ st₁ m₁ rc₁} hwf₁ hm₁ heq₁ => by
    have heq := heq₀.symm.trans heq₁
    obtain ⟨m₀, rc₀, hm₀, _, rfl, rfl, _⟩ := hpk_only heq
    obtain ⟨rfl, rfl, hfiles⟩ := B.prekey_extract hm₀ hm₁ heq
    rw [pqRecvPrekeyModel_xindep X₀ X₁ P st₀ m₀ rc₀]
    exact pqObserve_congr B P (regularFileList_pqRecvInputs P st₀ (wirePrekey :: m₀.bytes) rc₀)
      (regularFileList_pqRecvInputs P st₁ (wirePrekey :: m₀.bytes) rc₀) heq
      (pqRecvPrekeyModel_congr X₁ P (B.party_equiv_of_files hwf₀ hwf₁ hfiles) m₀ rc₀)
  have hpk_nm : ∀ {st₁ x₁ g₁ m₁ rc₁}, PqxdhPartyInSpecDomain P st₁ →
      st₁.session = some (x₁, g₁) → m₁.inner.length + 2048 < 2 ^ 32 → ¬ PqSessionMatches x₁ g₁ m₁ →
      InputsEquiv i (pqRecvInputs P st₁ (wirePrekey :: m₁.bytes) rc₁) → False :=
    fun hwf₁ hs₁ hm₁ hnomatch₁ heq₁ => by
      have heq := heq₀.symm.trans heq₁
      obtain ⟨m₀, _, hm₀, hmatch₀, rfl, _, _⟩ := hpk_only heq
      obtain ⟨rfl, _, hfiles⟩ := B.prekey_extract hm₀ hm₁ heq
      exact noMatch_absurd (B.party_equiv_of_files hwf₀ hwf₁ hfiles) hs₁ hmatch₀ hnomatch₁
  refine
    { init := fun X₁ st₁ b₁ t₁ hwf₁ _ heq₁ => by
        have heq := heq₀.symm.trans heq₁
        rcases hcall with ⟨b₀, t₀, _, rfl, rfl⟩ | ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩
        · obtain ⟨rfl, rfl, hfiles⟩ := B.init_extract heq
          rw [pqInitModel_xindep X₀ X₁ P st₀ b₀ t₀]
          exact pqObserve_congr B P (regularFileList_pqInitInputs P st₀ b₀ t₀)
            (regularFileList_pqInitInputs P st₁ b₀ t₀) heq
            (pqInitModel_congr X₁ P (B.party_equiv_of_files hwf₀ hwf₁ hfiles) b₀ t₀)
        · exact absurd heq.symm B.init_send_false
        · exact absurd heq.symm B.init_recv_false
        · exact absurd heq.symm B.init_recv_false
      send := fun st₁ m₁ r₁ hwf₁ _ heq₁ => by
        have heq := heq₀.symm.trans heq₁
        rcases hcall with ⟨_, _, _, rfl, _⟩ | ⟨m₀, r₀, _, rfl, rfl⟩ | ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩
        · exact absurd heq B.init_send_false
        · obtain ⟨rfl, rfl, hfiles⟩ := B.send_extract heq
          exact pqObserve_congr B P (regularFileList_pqSendInputs P st₀ m₀ r₀)
            (regularFileList_pqSendInputs P st₁ m₀ r₀) heq
            (pqSendModel_congr P (B.party_equiv_of_files hwf₀ hwf₁ hfiles) m₀ r₀.toList)
        · exact absurd heq.symm B.send_recv_false
        · exact absurd heq.symm B.send_recv_false
      recvWhisper := fun st₁ body₁ rc₁ hwf₁ _ heq₁ => by
        have heq := heq₀.symm.trans heq₁
        rcases hcall with ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ | ⟨body₀, rc₀, _, rfl, rfl⟩ | ⟨_, _, _, _, rfl, _⟩
        · exact absurd heq B.init_recv_false
        · exact absurd heq B.send_recv_false
        · obtain ⟨rfl, rfl, hfiles⟩ := B.whisper_extract heq
          exact pqObserve_congr B P (regularFileList_pqRecvInputs P st₀ (wireWhisper :: body₀) rc₀)
            (regularFileList_pqRecvInputs P st₁ (wireWhisper :: body₀) rc₀) heq
            (pqRecvWhisperModel_congr P (B.party_equiv_of_files hwf₀ hwf₁ hfiles) body₀ rc₀)
        · exact absurd heq.symm B.whisper_prekey_false
      recvPrekey := fun _ _ _ _ hwf₁ hm₁ _ heq₁ => hpk_obs hwf₁ hm₁ heq₁
      recvPrekeyNoMatch := fun _ _ _ _ _ _ hwf₁ hs₁ hm₁ hnm heq₁ => (hpk_nm hwf₁ hs₁ hm₁ hnm heq₁).elim
      recvOther := fun _ _ _ _ _ hnw hnp heq₁ => by
        have heq := heq₀.symm.trans heq₁
        rcases hcall with ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, rfl, _⟩ | ⟨_, _, _, _, rfl, _⟩
        · exact absurd heq B.init_recv_false
        · exact absurd heq B.send_recv_false
        · exact absurd heq (B.whisper_other_false hnw)
        · exact absurd heq (B.prekey_other_false hnp)
      recvPrekeyNoMatchSession := fun _ _ _ _ _ _ hwf₁ hs₁ hm₁ hnm heq₁ =>
        (hpk_nm hwf₁ hs₁ hm₁ hnm heq₁).elim
      recvPrekeyReject := fun _ _ _ _ _ hparse₁ heq₁ => by
        have heq := heq₀.symm.trans heq₁
        obtain ⟨m₀, rc₀, hm₀, _, rfl, rfl, rfl⟩ := hpk_only heq
        rw [pqRecvPrekeyModel_eq_some_none_of_parsePreKey_bytes_none X₀ P st₀ m₀ rc₀ hm₀ hparse₁]
        exact congrArg (Outcome.exited 1 []) (funext heq.2.2.2)
      recvPrekeyUntyped := fun _ _ q₁ _ _ _ hq₁ hpk₁ _ heq₁ => by
        obtain ⟨m₀, _, hm₀, _, rfl, _, rfl⟩ := hpk_only (heq₀.symm.trans heq₁)
        exact (a2_untyped_vacuous_on_bytes m₀ q₁ hm₀ hq₁ hpk₁).elim
      recvPrekeyMatching := fun st₁ x₁ g₁ _ q₁ rc₁ hwf₁ hs₁ _ hq₁ hfm₁ heq₁ => by
        obtain ⟨m₀, _, hm₀, _, rfl, _, rfl⟩ := hpk_only (heq₀.symm.trans heq₁)
        rw [pqRecvMatchingFieldsModel_eq_pqRecvPrekeyModel X₀ P st₁ x₁ g₁ rc₁ hwf₁ hs₁ hq₁
          (preKeyOfBody?_bytes_of_parsePreKey_some hm₀ hq₁) hfm₁]
        exact hpk_obs hwf₁ hm₀ heq₁
      recvPrekeyParsed := fun _ _ _ _ _ hwf₁ _ hpk₁ hm₁ _ heq₁ => by
        obtain ⟨m₀, _, hm₀, _, rfl, _, rfl⟩ := hpk_only (heq₀.symm.trans heq₁)
        obtain rfl := eq_of_preKeyOfBody?_bytes_some hm₀ hpk₁
        exact hpk_obs hwf₁ hm₁ heq₁
      recvPrekeyParsedNoMatch := fun _ _ _ _ _ _ _ hwf₁ hs₁ _ hpk₁ hm₁ hnm heq₁ => by
        obtain ⟨m₀, _, hm₀, _, rfl, _, rfl⟩ := hpk_only (heq₀.symm.trans heq₁)
        obtain rfl := eq_of_preKeyOfBody?_bytes_some hm₀ hpk₁
        exact (hpk_nm hwf₁ hs₁ hm₁ hnm heq₁).elim
      initFiles := fun X₁ st₁ files₁ b₁ t₁ hwf₁ _ hflat₁ hparse₁ heq₁ => by
        have heq := heq₀.symm.trans heq₁
        obtain ⟨b₀, t₀, rfl, rfl, hpb, rfl, hfiles⟩ := hinitF_only hflat₁ heq
        rw [hparse₁, Option.some.injEq] at hpb
        obtain rfl := (publicBundleOf_injective hpb).symm
        rw [pqInitModel_xindep X₀ X₁ P st₀ b₀ t₀,
          pqObserve_congr B P (regularFileList_pqInitInputs P st₀ b₀ t₀)
            (regularFileList_pqInitInputsF P st₁ hflat₁ t₀) heq
            (pqInitModel_congr X₁ P (B.party_equiv_of_files hwf₀ hwf₁ hfiles) b₀ t₀)]
        exact ScrubAgree.refl _
      initReject := fun _ _ _ _ _ hflat₁ hparse₁ heq₁ => by
        obtain ⟨_, _, _, _, hpb, _, _⟩ := hinitF_only hflat₁ (heq₀.symm.trans heq₁)
        rw [hparse₁] at hpb; cases hpb }

end DY.Libsignal.Composed.Refinement.Cli.SDet
