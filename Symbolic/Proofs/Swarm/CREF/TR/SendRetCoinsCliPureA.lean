/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.GhostsPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.PureCanon -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecordBytesInj -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.TRREF.SpqrSemOf -- proof-setup: allow-public-import
public import Symbolic.Proofs.Refinement.RecordBytesBridge -- proof-setup: allow-public-import
public import Symbolic.Proofs.SR.ModelW -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Cli.RecordBridge
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.TRREF.GrowthRecord.DRBound
import Symbolic.Proofs.Swarm.TRREF.GrowthSend
import Symbolic.Proofs.Swarm.CREF.SendWire.Ghosts -- shake: keep
public import Symbolic.Proofs.Swarm.CREF.Grow.Defs

/-!
# Pure Send-Wire Execution, Growth Bounds, and Record Canonicity

Defines `pureEvalSendWire` and `sessionToRecordRecPending`, and proves BitVec key/block
round-trip identities, SPQR send growth bounds, and canonical record-bytes correspondence.
-/

public section

cref_hide_foreign_instances

set_option autoImplicit false

namespace Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure
open Symbolic.Swarm.CREF.TR hiding PureBinCanonSession

open CryptoGames.CBC (blockToBytesLE bytesToBlock)
open CryptoGames.HKDF (bytesToKey32)
open CryptoVerification.E2E.Record (encodeRecord lenField encSession encSenderChain
  encReceiverChain encPendingPreKey encPendingKyber)
open Swarm.Phase0WholeFunctionBridge (bytesField_eq_record_bytesField msgField_eq_lenField
  senderChainToChainRec receiverChainToChainRec u32Field_eq_uint32Field)
open Symbolic.Swarm.TRREF.SpqrSemOf (spqrSendB spqrModelOf)

cref_open
open DY.Libsignal.Refinement (sha256CompressFunction)
open DY.Libsignal.TripleRatchet
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.PQXDH.Refinement (wirePrekeyTag)
open CryptoVerification CryptoGames CryptoGames.HMAC CryptoGames.HKDF
open CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification.LibsignalProtoCodec CryptoVerification.LibsignalTripleRatchet
open CryptoProofLib.Refinement (ExternInterpretation)
open Proofs.libsignal.SR
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure Symbolic.Swarm.CREF.CliPure.TR
open Symbolic.Swarm.CREF.TR.Pure
  (PureBinCanonSession slots_NonEmptyV1Q slots_RecordCanonical_Q TRRecordCanon)

abbrev SpqrSem := OpaqueSymbolSemantics

private theorem extractLsb'_of_pack {w : Nat} (f : List (BitVec 8) → BitVec (8 * w))
    (hf : ∀ b rest, f (b :: rest) = (f rest <<< 8) ||| b.zeroExtend (8 * w))
    (bs : List (BitVec 8)) (j : Nat) (hj : j < bs.length) (hw : j < w) :
    (f bs).extractLsb' (8 * j) 8 = bs[j] := by
  induction bs generalizing j with
  | nil => simp at hj
  | cons b rest ih =>
    rw [hf]
    cases j with
    | zero =>
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      have h8 : i < 8 * w := by omega
      simp [hi, h8]
    | succ j =>
      have hstep : ((f rest <<< 8) ||| b.zeroExtend (8 * w)).extractLsb' (8 * (j + 1)) 8 =
          (f rest).extractLsb' (8 * j) 8 := by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        have h1 : ¬ (8 * (j + 1) + i < 8) := by omega
        have h2 : 8 * (j + 1) + i < 8 * w := by omega
        have h3 : 8 * (j + 1) + i - 8 = 8 * j + i := by omega
        have h4 : 8 * j + i < 8 * w := by omega
        have hb : b.getLsbD (8 * (j + 1) + i) = false :=
          Nat.testBit_lt_two_pow (lt_of_lt_of_le b.isLt (Nat.pow_le_pow_right (by decide) (by omega)))
        simp [hi, h1, h2, h3, h4, hb]
      rw [hstep, List.getElem_cons_succ]
      exact ih j (by simpa using hj) (by omega)

theorem keyToBytes32_bytesToKey32_c (bs : List (BitVec 8)) (h : bs.length = 32) :
    CryptoGames.HMAC.keyToBytes32 (bytesToKey32 bs) = bs := by
  refine List.ext_getElem (by simp [CryptoGames.HMAC.keyToBytes32, h]) fun j _ h2 => ?_
  simp only [CryptoGames.HMAC.keyToBytes32, List.getElem_ofFn]
  exact extractLsb'_of_pack (w := 32) bytesToKey32 (fun _ _ => rfl) bs j h2 (by omega)

theorem blockToBytesLE_bytesToBlock_c (bs : List (BitVec 8)) (h : bs.length = 16) :
    blockToBytesLE (bytesToBlock bs) = bs := by
  refine List.ext_getElem (by simp [blockToBytesLE, h]) fun j _ h2 => ?_
  simp only [blockToBytesLE, List.getElem_ofFn]
  exact extractLsb'_of_pack (w := 16) bytesToBlock (fun _ _ => rfl) bs j h2 (by omega)

/-! ## `pureEvalSendWire` and SPQR Growth Bounds -/

theorem mut_exec_pure {σ α : Type} (a : α) (s : σ) :
    Mut.exec (pure a) s = (.ok a, s) := rfl
theorem mut_exec_throw {σ α : Type} (e : SignalProtocolError) (s : σ) :
    Mut.exec (throw e : Mut σ α) s = (.error e, s) := rfl
theorem mut_exec_get {σ : Type} (s : σ) :
    Mut.exec (get : Mut σ σ) s = (.ok s, s) := rfl
theorem mut_exec_set {σ : Type} (s' s : σ) :
    Mut.exec (set s' : Mut σ PUnit) s = (.ok (), s') := rfl
theorem mut_exec_modifyGet {σ α : Type} (f : σ → α × σ) (s : σ) :
    Mut.exec (modifyGet f : Mut σ α) s = (.ok (f s).1, (f s).2) := rfl
theorem mut_exec_liftE {σ α : Type} (r : Except SignalProtocolError α) (s : σ) :
    Mut.exec (liftE r) s = (r, s) := by cases r <;> rfl
theorem mut_exec_bind {σ α β : Type} (m : Mut σ α) (f : α → Mut σ β) (s : σ) :
    Mut.exec (m >>= f) s = match Mut.exec m s with
      | (.ok a, s') => Mut.exec (f a) s' | (.error e, s') => (.error e, s') := by
  unfold Mut.exec; change (ExceptT.run (m >>= f)).run s = _
  rw [ExceptT.run_bind]; simp only [StateT.run_bind]
  rcases (m.run).run s with ⟨r, s'⟩; cases r <;> rfl

/-- Pure `Spqr` view of `S : SpqrModel` without referencing `SpqrModel.spqr` or `S.draws`. -/
@[expose] def spqrOfModel (S : SpqrModel) : Spqr HwBytes HwBytes :=
  { init := fun _ _ => [], send := S.send, recv := S.recv,
    sendPanics := S.sendPanics, recvPanics := S.recvPanics }

/-- Pure machine-free `send_wire` evaluation on `sess : Session HwBytes` with associated-data
`pendingAddrs : Option HwBytes` used when `sess.pendingPreKey = some _`. -/
@[expose] def pureEvalSendWire (C : Crypto) (W : AesW) (S : SpqrModel)
    (sess : Session HwBytes) (pendingAddrs : Option HwBytes) (ptext coins : HwBytes) :
    Option (HwBytes × HwBytes) :=
  match Mut.exec OutgoingTripleRatchet.fromSessionState sess.state with
  | (.error _, _) => none
  | (.ok otr, taken) =>
    match sess.pendingPreKey with
    | none =>
      match Mut.exec (OutgoingTripleRatchet.encryptW C W protoSignalCodec
          (spqrOfModel S) ptext none coins) otr with
      | (.error _, _) => none
      | (.ok signalMessage, otr') =>
        some (encodeRecord ⟨some { sess with state := otr'.applyToSessionState taken }⟩,
          wireWhisperTag :: signalMessage.serialized)
    | some items =>
      match Mut.exec (OutgoingTripleRatchet.encryptW C W protoSignalCodec
          (spqrOfModel S) ptext pendingAddrs coins) otr with
      | (.error _, _) => none
      | (.ok signalMessage, otr') =>
        let kyberPayload := sess.pendingKyberPreKey.map fun k => ⟨k.preKeyId, k.ciphertext⟩
        let psm := PreKeySignalMessage.new 4#8 sess.localRegistrationId items.preKeyId
          items.signedPreKeyId kyberPayload items.baseKey otr.localIdentityKey signalMessage
        some (encodeRecord ⟨some { sess with state := otr'.applyToSessionState taken }⟩,
          wirePrekeyTag :: psm.serialized)

theorem mut_exec_fromSessionState_v4 {PQ : Type} [Inhabited PQ] (s : SessionState PQ)
    (sc : SenderChain) (remote : IdentityKey) (hver : s.sessionVersion = 4#32)
    (hsc : s.senderChain = some sc) (hrem : s.remoteIdentity = some remote) :
    Mut.exec OutgoingTripleRatchet.fromSessionState s =
      (.ok ⟨sc.ratchetKey, sc.chainKey, s.previousCounter, s.pqRatchetState, 4#8,
          s.localIdentity, remote⟩, { s with pqRatchetState := default }) := by
  unfold OutgoingTripleRatchet.fromSessionState SessionState.takePqRatchetState SessionState.version
  simp only [mut_exec_bind, mut_exec_get, mut_exec_modifyGet, hsc, hver, hrem]
  rfl

theorem mut_exec_fromSessionState_props {PQ : Type} [Inhabited PQ] (s : SessionState PQ)
    (o : OutgoingTripleRatchet PQ) (taken : SessionState PQ)
    (h : Mut.exec OutgoingTripleRatchet.fromSessionState s = (.ok o, taken)) :
    o.pqrState = s.pqRatchetState ∧ taken.receiverChains = s.receiverChains := by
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

theorem mut_exec_encryptW_ok_inv {C : Crypto} {W : AesW} {S : SpqrModel}
    {ptext : HwBytes} {ad : Option HwBytes} {coins : HwBytes}
    {o o' : OutgoingTripleRatchet HwBytes} {sm : SignalMessage}
    (h : Mut.exec (OutgoingTripleRatchet.encryptW C W protoSignalCodec
      (spqrOfModel S) ptext ad coins) o = (.ok sm, o')) :
    ¬ S.sendPanics o.pqrState coins ∧
    ∃ salt msgPq, S.send o.pqrState coins = some (o'.pqrState, salt, msgPq) := by
  unfold OutgoingTripleRatchet.encryptW at h
  by_cases hpan : S.sendPanics o.pqrState coins = true
  · simp [spqrOfModel, hpan] at h
  · simp only [mut_exec_bind, mut_exec_get, spqrOfModel, hpan, Bool.false_eq_true, ↓reduceIte] at h
    rcases hsend : S.send o.pqrState coins with _ | ⟨pq', salt, msgPq⟩
    · simp [hsend] at h
    · simp only [hsend] at h
      rcases hnck : o.senderChainKey.nextChainKey C.F with e | ck'
      · simp [hnck] at h
      · simp only [hnck, mut_exec_bind, mut_exec_liftE, mut_exec_set, mut_exec_pure,
          Prod.mk.injEq, Except.ok.injEq] at h
        rcases h with ⟨_, rfl⟩; exact ⟨hpan, salt, msgPq, rfl⟩

/-- Inversion of a returning `pureEvalSendWire` call: extracts non-panicking `S.send`, preserved
`receiverChains`, and the updated `encodeRecord` bytes. -/
theorem pureEvalSendWire_some_inv {C : Crypto} {W : AesW} {S : SpqrModel}
    {sess : Session HwBytes} {pendingAddrs : Option HwBytes} {ptext coins : HwBytes}
    {retState retMessage : HwBytes}
    (hev : pureEvalSendWire C W S sess pendingAddrs ptext coins = some (retState, retMessage)) :
    ¬ S.sendPanics sess.state.pqRatchetState coins ∧
    ∃ (st' : SessionState HwBytes) (salt : Salt) (msgPq : HwBytes),
      S.send sess.state.pqRatchetState coins = some (st'.pqRatchetState, salt, msgPq) ∧
      st'.receiverChains = sess.state.receiverChains ∧
      retState = encodeRecord ⟨some { sess with state := st' }⟩ := by
  unfold pureEvalSendWire at hev
  rcases hfrom : Mut.exec OutgoingTripleRatchet.fromSessionState sess.state with ⟨e | otr, taken⟩
  · simp [hfrom] at hev
  · obtain ⟨hpqr, hrc_taken⟩ := mut_exec_fromSessionState_props sess.state otr taken hfrom
    simp only [hfrom] at hev
    cases hppk : sess.pendingPreKey with
    | none =>
      simp only [hppk] at hev
      rcases henc : Mut.exec (OutgoingTripleRatchet.encryptW C W protoSignalCodec
          (spqrOfModel S) ptext none coins) otr with ⟨_ | sm, otr'⟩
      · simp [henc] at hev
      · simp only [henc, Option.some.injEq, Prod.mk.injEq] at hev
        obtain ⟨hnp, salt, msgPq, hsend⟩ := mut_exec_encryptW_ok_inv henc
        exact ⟨hpqr ▸ hnp, otr'.applyToSessionState taken, salt, msgPq,
          hpqr ▸ hsend, hrc_taken, hev.1.symm⟩
    | some items =>
      simp only [hppk] at hev
      rcases henc : Mut.exec (OutgoingTripleRatchet.encryptW C W protoSignalCodec
          (spqrOfModel S) ptext pendingAddrs coins) otr with ⟨_ | sm, otr'⟩
      · simp [henc] at hev
      · simp only [henc, Option.some.injEq, Prod.mk.injEq] at hev
        obtain ⟨hnp, salt, msgPq, hsend⟩ := mut_exec_encryptW_ok_inv henc
        exact ⟨hpqr ▸ hnp, otr'.applyToSessionState taken, salt, msgPq,
          hpqr ▸ hsend, hrc_taken, hev.1.symm⟩

theorem pureEvalSendWire_some_send_isSome (C : Crypto) (W : AesW) (S : SpqrModel)
    (sess : Session HwBytes) (pendingAddrs : Option HwBytes) (ptext coins : HwBytes)
    (out : HwBytes × HwBytes)
    (hev : pureEvalSendWire C W S sess pendingAddrs ptext coins = some out) :
    (S.send sess.state.pqRatchetState coins).isSome := by
  obtain ⟨_, _, _, _, hsend, _, _⟩ := pureEvalSendWire_some_inv hev
  rw [hsend]; rfl

/-- One `send` step at `spqrModelOf i` keeps `SpqrOooBounded` and grows the pq state by `≤ 2^17`. -/
theorem spqrModelOf_send_growth_pure (i : ExternInterpretation) (pq rest pq' : List (BitVec 8))
    (salt : Salt) (msgPq : List (BitVec 8)) (hb : SpqrOooBounded pq) (hlen : pq.length < 2 ^ 32)
    (h : (spqrModelOf i).send pq rest = some (pq', salt, msgPq)) :
    SpqrOooBounded pq' ∧ pq'.length ≤ pq.length + 2 ^ 17 := by
  have h' : (Symbolic.Swarm.TRREF.SpqrSemOf.spqrV1WithMac (sha256CompressFunction i)
      (Symbolic.Swarm.TRREF.SpqrSemOf.mlkemOf i)
      (Symbolic.Swarm.TRREF.SpqrSemOf.hmacFnOf i)).send pq rest = some (pq', salt, msgPq) := h
  obtain ⟨k, hB⟩ : ∃ k, spqrSendB (sha256CompressFunction i)
      (Symbolic.Swarm.TRREF.SpqrSemOf.mlkemOf i)
      (Symbolic.Swarm.TRREF.SpqrSemOf.hmacFnOf i) pq rest = some (pq', k, msgPq) := by
    cases salt with
    | none => exact ⟨[], by simp only [spqrSendB, h']⟩
    | some v => exact ⟨v.toList, by simp only [spqrSendB, h']⟩
  have hg := Symbolic.Swarm.TRREF.spqr_send_growth _ _ _ pq rest pq' k msgPq hb hlen hB
  have h14 : (2 : Nat) ^ 14 ≤ 2 ^ 17 := Nat.pow_le_pow_right (by norm_num) (by norm_num)
  exact ⟨hg.1, le_trans hg.2 (Nat.add_le_add_left h14 _)⟩

/-- Post-encrypt `SpqrOooBounded` preservation and `< 2^32` record-length bound over `PureBinCanonSession`. -/
theorem encodeRecord_lt_32_of_send_growth (i : ExternInterpretation)
    (sess : Session HwBytes) (st' : SessionState HwBytes) (coins : HwBytes)
    (salt : Salt) (msgPq : HwBytes)
    (hcaps : PureBinCanonSession sess) (hooo : SpqrOooBounded sess.state.pqRatchetState)
    (hrec : (encodeRecord ⟨some sess⟩).length < 2 ^ 32 - 2 ^ 20)
    (hrc_eq : st'.receiverChains = sess.state.receiverChains)
    (hsend : (spqrModelOf i).send sess.state.pqRatchetState coins = some (st'.pqRatchetState, salt, msgPq)) :
    SpqrOooBounded st'.pqRatchetState ∧
    (encodeRecord ⟨some { sess with state := st' }⟩).length < 2 ^ 32 := by
  have hpq_le := Symbolic.Swarm.TRREF.GrowthRecord.extLen_add_pq_le_encodeRecord sess
  obtain ⟨hooo', hgrow⟩ := spqrModelOf_send_growth_pure i _ coins _ salt msgPq hooo (by omega) hsend
  exact ⟨hooo', Symbolic.Swarm.TRREF.GrowthRecord.encodeRecord_lt_of_growth sess
    { sess with state := st' } ⟨by simpa [hrc_eq] using hcaps.2.1, by simpa [hrc_eq] using hcaps.2.2.1⟩
    (Symbolic.Swarm.TRREF.GrowthRecord.extLen_applyState_eq sess st').le hgrow hrec⟩

export Symbolic.Swarm.CREF.SendWire (encWire encMac encMsg encSt isFreshSendWire updateFreshAt
  clearSendAddr sendGhost isFreshSendWire_encWire sendGhost_addr_encWire gamma_sendGhost_pt
  gamma_sendGhost_coins)

/-! ## Record Byte Canonicity and `sessionToRecordRecPending` -/

open Swarm.Phase0WholeFunctionBridge

@[expose] def sessionToRecordRecPending (s : Session (List (BitVec 8))) : RecordRec :=
  { current :=
      { sessionToSessionRec s with
        pendingPreKey := s.pendingPreKey.map fun p => (encPendingPreKey p, []),
        pendingKyberPreKey := s.pendingKyberPreKey.map fun p => (encPendingKyber p, []) },
    previous := [] }

theorem stateRel_normPending_iff (interpretation : ExternInterpretation) (S : SpqrSem) (g : Ghost)
    (st : TRState) (rec : RecordRec) :
    StateRel interpretation S g st (normPending rec) ↔ StateRel interpretation S g st rec := Iff.rfl

theorem stateRel_sessionToRecordRecPending_iff (interpretation : ExternInterpretation)
    (S : SpqrSem) (g : Ghost) (st : TRState) (s : Session (List (BitVec 8))) :
    StateRel interpretation S g st (sessionToRecordRecPending s) ↔
      StateRel interpretation S g st (sessionToRecordRec s) := Iff.rfl

theorem recordBytes_sessionToRecordRecPending_eq_encodeRecord_64
    (s : Session (List (BitVec 8))) (_halice : s.aliceBaseKey.length < 2 ^ 64)
    (_hpq : s.state.pqRatchetState.length < 2 ^ 64)
    (hseeds : ∀ rc ∈ s.state.receiverChains, ∀ mk ∈ rc.messageKeys, mk.seed.length < 2 ^ 63)
    (hsess_len : (encSession s).length < 2 ^ 64) :
    recordBytes (sessionToRecordRecPending s) = encodeRecord ⟨some s⟩ :=
  Symbolic.Swarm.CREF.Cli.recordBytes_sessionToRecordRecPending_of_encSession_lt s hsess_len hseeds

theorem recordBytes_sessionToRecordRecPending_of_canonical_Q
    {Q : List (BitVec 8) → Prop} {bs : HwBytes} {s : Session (List (BitVec 8))}
    (hc : slots_RecordCanonical_Q Q bs s) :
    recordBytes (sessionToRecordRecPending s) = encodeRecord ⟨some s⟩ := by
  obtain ⟨_, _, ⟨_, _, hchains_sc, halice_lt, _, hpq_lt, hsess_lt⟩⟩ := hc
  exact recordBytes_sessionToRecordRecPending_eq_encodeRecord_64 s (by omega) (by omega)
    (fun rc hrc mk hmk => by have := (hchains_sc rc hrc).2 mk hmk; omega) (by omega)

theorem rec_eq_sessionToRecordRec_of_canonical_Q
    {Q : List (BitVec 8) → Prop} {rec : RecordRec} {recBytes : HwBytes} {s : Session (List (BitVec 8))}
    (hrecBytes : recBytes = recordBytes rec) (hc : slots_RecordCanonical_Q Q recBytes s) :
    normPending rec = normPending (sessionToRecordRecPending s) ∧ s.aliceBaseKey.length < 2 ^ 63 ∧
    (∀ rc ∈ s.state.receiverChains, ∀ mk ∈ rc.messageKeys, mk.seed.length < 2 ^ 63) := by
  have hb := recordBytes_sessionToRecordRecPending_of_canonical_Q hc
  obtain ⟨hc1, _, ⟨_, _, hchains_sc, halice_lt, _, _, _⟩⟩ := hc
  exact ⟨Symbolic.Swarm.CREF.TR.recordBytes_injective (by rw [← hrecBytes, hc1, hb]), by omega,
    fun rc hrc mk hmk => by have := (hchains_sc rc hrc).2 mk hmk; omega⟩

theorem pendingPreKey_eq_none_of_canon {r₀ : ProtocolSetup} {p : Participant}
    {recBytes : HwBytes} {s : Session (List (BitVec 8))}
    (hcanon : TRRecordCanon r₀ p recBytes) (hrc : slots_RecordCanonical_Q slots_NonEmptyV1Q recBytes s) :
    s.pendingPreKey = none := by
  obtain ⟨sess₀, hc₀, _, _, _, _, hppk₀, _, _⟩ := hcanon
  have hnorm : normPending (sessionToRecordRecPending s) = normPending (sessionToRecordRecPending sess₀) :=
    Symbolic.Swarm.CREF.TR.recordBytes_injective (by
      rw [recordBytes_sessionToRecordRecPending_of_canonical_Q hrc,
          recordBytes_sessionToRecordRecPending_of_canonical_Q hc₀, ← hrc.1, ← hc₀.1])
  have hp := congrArg (fun r => r.current.pendingPreKey) hnorm
  dsimp only [normPending, normPendingS, sessionToRecordRecPending] at hp; rw [hppk₀] at hp
  rcases hppk : s.pendingPreKey with _ | ppk
  · rfl
  · rw [hppk] at hp; cases hp

end Symbolic.Swarm.CREF.CliPure.TR.SendRetCoinsCliPure
