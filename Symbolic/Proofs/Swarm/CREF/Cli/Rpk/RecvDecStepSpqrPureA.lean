/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.GhostsPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecordBytesInj -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.TRREF.SpqrSemOf -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepSkippedG1LeavesPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Refinement.RecordBytesBridge -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.PureCanon -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.SendRetCoinsCliPureA

/-!
# SPQR State Agreement Across Canonical Session Records

Relates `pqRatchetState` and `sessionVersion` across `StateRel`, canonical session
records with optional pending pre-key fields, and `SpqrRecvStepOut`.
-/

public section

cref_hide_foreign_instances

set_option autoImplicit false

namespace Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep
open Symbolic.Swarm.CREF.TR hiding PureBinCanonSession PureRecordRepr
  runMoves_append runTrace_append runTrace_snoc runVis_append runVis_snoc

open CryptoVerification.LibsignalSpqrV1 (recvKeyToSalt?)

cref_open
cref_open_tr

open DY DY.Comparse DY.Literal DY.Libsignal DY.Libsignal.TripleRatchet
open DY.Libsignal.HwEvents DY.Libsignal.Rust
open CryptoVerification CryptoVerification.LibsignalTripleRatchet
  CryptoVerification.LibsignalProtoCodec
open CryptoVerification.E2E.Bin hiding RecordCanonical recordDeserializeOpenSpec encodeRecord
open CryptoVerification.E2E.Pqxdh.WireEntries
open CryptoVerification.E2E.Pqxdh.WireEntries.SymP3 hiding encodeRecord
open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure
  Symbolic.Swarm.CREF.CliPure.TR Symbolic.Swarm.CREF.TR.Pure
open Symbolic.Swarm.TRREF.SpqrSemOf (saltToBytes)
open Swarm.Phase0WholeFunctionBridge (sessionToSessionRec sessionToRecordRec)

/-! ## Field preservation and pending-pre-key normalization -/

@[simp] theorem eraseSkipped_pqRatchetState (s : SessionRec) :
    (eraseSkipped s).pqRatchetState = s.pqRatchetState := rfl

@[simp] theorem eraseUnmodelled_pqRatchetState (s : SessionRec) :
    (eraseUnmodelled s).pqRatchetState = s.pqRatchetState := rfl

@[simp] theorem sessionOf_pqRatchetState
    (i : ExternInterpretation) (gam : DY.Bytes → HwBytes) (st : TRState) :
    (sessionOf i gam st).pqRatchetState = gam st.spqr := rfl

@[simp] theorem eraseSkipped_sessionVersion (s : SessionRec) :
    (eraseSkipped s).sessionVersion = s.sessionVersion := rfl

@[simp] theorem eraseUnmodelled_sessionVersion (s : SessionRec) :
    (eraseUnmodelled s).sessionVersion = s.sessionVersion := rfl

@[simp] theorem sessionOf_sessionVersion
    (i : ExternInterpretation) (gam : DY.Bytes → HwBytes) (st : TRState) :
    (sessionOf i gam st).sessionVersion = 4#32 := rfl

@[simp] theorem eraseSkipped_pendingPreKey (s : SessionRec) :
    (eraseSkipped s).pendingPreKey = s.pendingPreKey := rfl

@[simp] theorem eraseUnmodelled_pendingPreKey (s : SessionRec) :
    (eraseUnmodelled s).pendingPreKey = none := rfl

@[simp] theorem sessionOf_pendingPreKey
    (i : ExternInterpretation) (gam : DY.Bytes → HwBytes) (st : TRState) :
    (sessionOf i gam st).pendingPreKey = none := rfl

@[simp] theorem eraseSkipped_pendingKyberPreKey (s : SessionRec) :
    (eraseSkipped s).pendingKyberPreKey = s.pendingKyberPreKey := rfl

@[simp] theorem eraseUnmodelled_pendingKyberPreKey (s : SessionRec) :
    (eraseUnmodelled s).pendingKyberPreKey = none := rfl

@[simp] theorem sessionOf_pendingKyberPreKey
    (i : ExternInterpretation) (gam : DY.Bytes → HwBytes) (st : TRState) :
    (sessionOf i gam st).pendingKyberPreKey = none := rfl

@[simp] theorem sessionToSessionRec_pqRatchetState (s : Session (List (BitVec 8))) :
    (sessionToSessionRec s).pqRatchetState = s.state.pqRatchetState := rfl

@[simp] theorem sessionToSessionRec_sessionVersion (s : Session (List (BitVec 8))) :
    (sessionToSessionRec s).sessionVersion = s.state.sessionVersion := rfl

@[simp] theorem sessionToRecordRec_current (s : Session (List (BitVec 8))) :
    (sessionToRecordRec s).current = sessionToSessionRec s := rfl

@[simp] theorem sessionToRecordRec_previous (s : Session (List (BitVec 8))) :
    (sessionToRecordRec s).previous = [] := rfl

/-- `sessionToRecordRecPending` preserves `pendingPreKey` (field 9) and `pendingKyberPreKey`
(field 14) as `(encPendingPreKey p, [])` and `(encPendingKyber p, [])` so composed `recordBytes`
matches `encodeRecord ⟨some s⟩` without any no-pending hypothesis. -/
@[expose] def sessionToRecordRecPending (s : Session (List (BitVec 8))) : RecordRec :=
  { current :=
      { (sessionToSessionRec s) with
        pendingPreKey :=
          s.pendingPreKey.map fun p => (CryptoVerification.E2E.Record.encPendingPreKey p, []),
        pendingKyberPreKey :=
          s.pendingKyberPreKey.map fun p => (CryptoVerification.E2E.Record.encPendingKyber p, []) },
    previous := [] }

@[simp] theorem normPendingS_pqRatchetState (s : SessionRec) :
    (normPendingS s).pqRatchetState = s.pqRatchetState := rfl

@[simp] theorem normPendingS_sessionVersion (s : SessionRec) :
    (normPendingS s).sessionVersion = s.sessionVersion := rfl

@[simp] theorem normPendingS_receiverChains (s : SessionRec) :
    (normPendingS s).receiverChains = s.receiverChains := rfl

@[simp] theorem normPending_current (rec : RecordRec) :
    (normPending rec).current = normPendingS rec.current := rfl

@[simp] theorem normPending_previous (rec : RecordRec) :
    (normPending rec).previous = rec.previous := rfl

@[simp] theorem eraseUnmodelled_normPendingS (s : SessionRec) :
    eraseUnmodelled (normPendingS s) = eraseUnmodelled s := rfl

@[simp] theorem eraseUnmodelled_sessionToRecordRecPending (s : Session (List (BitVec 8))) :
    eraseUnmodelled (sessionToRecordRecPending s).current =
      eraseUnmodelled (sessionToSessionRec s) := rfl

theorem stateRel_normPending_iff
    (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (st : TRState) (rec : RecordRec) :
    StateRel interpretation S g st (normPending rec) ↔
      StateRel interpretation S g st rec := Iff.rfl

theorem stateRel_sessionToRecordRecPending_iff
    (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (st : TRState) (s : Session (List (BitVec 8))) :
    StateRel interpretation S g st (sessionToRecordRecPending s) ↔
      StateRel interpretation S g st (sessionToRecordRec s) := Iff.rfl

theorem stateRel_pqRatchetState_and_sessionVersion
    {interpretation : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {st : TRState} {rec : RecordRec} (hrel : StateRel interpretation S g st rec) :
    rec.current.pqRatchetState = gamma interpretation S g st.spqr ∧
    rec.current.sessionVersion = 4#32 :=
  ⟨congrArg SessionRec.pqRatchetState hrel.2, congrArg SessionRec.sessionVersion hrel.2⟩

/-! ## Canonical record encoding bridge -/

theorem recordBytes_sessionToRecordRecPending_eq_encodeRecord (s : Session (List (BitVec 8)))
    (halice : s.aliceBaseKey.length < 2 ^ 63) (hpq : s.state.pqRatchetState.length < 2 ^ 63)
    (hseeds : ∀ rc ∈ s.state.receiverChains, ∀ mk ∈ rc.messageKeys, mk.seed.length < 2 ^ 63)
    (_hrc_len : ∀ rc ∈ s.state.receiverChains,
      (CryptoVerification.E2E.Record.encReceiverChain rc).length < 2 ^ 64)
    (hsess_len : (CryptoVerification.E2E.Record.encSession s).length < 2 ^ 64) :
    recordBytes (sessionToRecordRecPending s) =
      CryptoVerification.E2E.Record.encodeRecord ⟨some s⟩ :=
  SendRetCoinsCliPure.recordBytes_sessionToRecordRecPending_eq_encodeRecord_64
    s (by omega) (by omega) hseeds hsess_len

theorem recordBytes_sessionToRecordRecPending_of_canonical_Q
    {Q : List (BitVec 8) → Prop} {bs : HwBytes} {s : Session (List (BitVec 8))}
    (hc : Pure.slots_RecordCanonical_Q Q bs s) :
    recordBytes (sessionToRecordRecPending s) =
      CryptoVerification.E2E.Record.encodeRecord ⟨some s⟩ := by
  obtain ⟨_, _, ⟨_, _, hchains_sc, halice_lt, _, hpq_lt, hsess_lt⟩⟩ := hc
  refine SendRetCoinsCliPure.recordBytes_sessionToRecordRecPending_eq_encodeRecord_64
    s (by omega) (by omega) (fun rc hrc mk hmk => ?_) (by omega)
  have h32 := (hchains_sc rc hrc).2 mk hmk
  omega

theorem rec_eq_sessionToRecordRec_of_canonical_Q
    {Q : List (BitVec 8) → Prop} {rec : RecordRec} {recBytes : HwBytes}
    {s : Session (List (BitVec 8))}
    (hrecBytes : recBytes = recordBytes rec) (hc : Pure.slots_RecordCanonical_Q Q recBytes s) :
    normPending rec = normPending (sessionToRecordRecPending s) :=
  Symbolic.Swarm.CREF.TR.recordBytes_injective
    (by rw [← hrecBytes, hc.1, recordBytes_sessionToRecordRecPending_of_canonical_Q hc])

/-! ## Pre-call and post-call SPQR step witnesses -/

theorem pqRatchetState_eq_gamma_pending
    (interpretation : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (recBytes : HwBytes) (rec : RecordRec) (st st_in : TRState) (g_rw : RecvWireGhost)
    (hrecBytes : recBytes = recordBytes rec) (hrel : StateRel interpretation S g st rec)
    (hcanon_q : Pure.slots_RecordCanonical_Q Pure.slots_NonEmptyV1Q recBytes g_rw.sess)
    (hspqr_in : st_in.spqr = st.spqr) :
    normPending rec = normPending (sessionToRecordRecPending g_rw.sess) ∧
    StateRel interpretation S g st (sessionToRecordRec g_rw.sess) ∧
    g_rw.sess.state.pqRatchetState = gamma interpretation S g st.spqr ∧
    g_rw.sess.state.pqRatchetState = gamma interpretation S g st_in.spqr ∧
    gamma interpretation S g st_in.spqr =
      (sessionOf interpretation (gamma interpretation S g) st_in).pqRatchetState ∧
    g_rw.sess.state.sessionVersion = 4#32 ∧
    (∃ r : RecordRec, recBytes = recordBytes r ∧ r.current.sessionVersion = 4#32) := by
  obtain ⟨hpq, hver⟩ := stateRel_pqRatchetState_and_sessionVersion hrel
  have hrec_eq := rec_eq_sessionToRecordRec_of_canonical_Q hrecBytes hcanon_q
  have hpq_sess : g_rw.sess.state.pqRatchetState = gamma interpretation S g st.spqr :=
    (congrArg (fun r => r.current.pqRatchetState) hrec_eq).symm.trans hpq
  have hver_sess : g_rw.sess.state.sessionVersion = 4#32 :=
    (congrArg (fun r => r.current.sessionVersion) hrec_eq).symm.trans hver
  refine ⟨hrec_eq, ?_, hpq_sess, by rw [hpq_sess, hspqr_in], rfl, hver_sess, ⟨rec, hrecBytes, hver⟩⟩
  rw [← stateRel_sessionToRecordRecPending_iff, ← stateRel_normPending_iff, ← hrec_eq]
  exact hrel

/-- Relational output witness connecting `(spqrModelOf interpretation).recv` to
symbolic `Spqr.spqrRecv` on pre-state, post-state, and derived key bytes. -/
structure SpqrRecvStepOut (interpretation : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost)
    (st_in : TRState) (msg : TRSignalMsg) (newPqrState : HwBytes) (pqrKey : HKDF.Salt) : Prop where
  pre_pq_eq : gamma interpretation S g st_in.spqr =
    (sessionOf interpretation (gamma interpretation S g) st_in).pqRatchetState
  exists_step : ∃ (spqrMsgIdx : UInt32) (spqr' key : DY.Bytes),
      Spqr.spqrRecv st_in.spqr msg.pqRatchet spqrMsgIdx = some (spqr', key) ∧
      gamma interpretation S g spqr' = newPqrState ∧
      gamma interpretation S g
          (({ st := st_in.spqr, msg := msg.pqRatchet } : DY.Spqr.RecvKey.SubF DY.Bytes).pack) =
        spqrKeyBytes (saltToBytes pqrKey)

/-- When `(spqrModelOf i).recv stBytes msgBytes = .ok (st', salt?)`, `spqrRecvStateOf i` and
`spqrRecvKeyOf i` evaluate to `st'` and `saltToBytes salt?`. -/
theorem spqrRecvOf_of_recv_ok (i : ExternInterpretation)
    {stBytes msgBytes st' : HwBytes} {salt? : HKDF.Salt}
    (hrecv : (Symbolic.Swarm.TRREF.SpqrSemOf.spqrModelOf i).recv stBytes msgBytes =
      .ok (st', salt?)) :
    Symbolic.Swarm.TRREF.SpqrSemOf.spqrRecvStateOf i stBytes msgBytes = st' ∧
    Symbolic.Swarm.TRREF.SpqrSemOf.spqrRecvKeyOf i stBytes msgBytes = saltToBytes salt? := by
  dsimp only [Symbolic.Swarm.TRREF.SpqrSemOf.spqrModelOf,
    Symbolic.Swarm.TRREF.SpqrSemOf.spqrV1WithMac,
    CryptoVerification.LibsignalSpqrV1.toSpqrModel] at hrecv
  unfold Symbolic.Swarm.TRREF.SpqrSemOf.spqrRecvStateOf
    Symbolic.Swarm.TRREF.SpqrSemOf.spqrRecvKeyOf Symbolic.Swarm.TRREF.SpqrSemOf.spqrRecvStateB
    Symbolic.Swarm.TRREF.SpqrSemOf.spqrRecvKeyB Symbolic.Swarm.TRREF.SpqrSemOf.spqrRecvB
    Symbolic.Swarm.TRREF.SpqrSemOf.spqrV1RecvWithMac
    CryptoVerification.LibsignalSpqrV1.toSpqrRecvModel
  dsimp only
  cases htop : CryptoVerification.LibsignalSpqrV1.recv
      (Symbolic.Swarm.TRREF.SpqrSemOf.spqrDepsWithMac
        (DY.Libsignal.Refinement.sha256CompressFunction i)
        (Symbolic.Swarm.TRREF.SpqrSemOf.mlkemOf i)
        (Symbolic.Swarm.TRREF.SpqrSemOf.hmacFnOf i))
      (CryptoVerification.LibsignalSpqrV1.spqrHkdfWith
        (DY.Libsignal.Refinement.sha256CompressFunction i))
      stBytes msgBytes with
  | error e => rw [htop] at hrecv; cases e <;> cases hrecv
  | ok r =>
    rw [htop] at hrecv; dsimp only at hrecv ⊢
    rcases hkey : r.key with _ | (_ | ⟨b, bs⟩)
    · rw [hkey] at hrecv
      dsimp only [recvKeyToSalt?, CryptoVerification.LibsignalSpqrV1.messageKeyToSalt?] at hrecv
      injection hrecv with hpair; injection hpair with hst hsalt
      subst hst hsalt; exact ⟨rfl, rfl⟩
    · rw [hkey] at hrecv
      dsimp only [recvKeyToSalt?] at hrecv
      injection hrecv with hpair; injection hpair with hst hsalt
      subst hst hsalt; exact ⟨rfl, rfl⟩
    · rw [hkey] at hrecv
      dsimp only [recvKeyToSalt?, CryptoVerification.LibsignalSpqrV1.messageKeyToSalt?] at hrecv
      by_cases hk : (b :: bs).length = 32
      · simp only [hk, ↓reduceDIte] at hrecv
        injection hrecv with hpair; injection hpair with hst hsalt
        subst hst hsalt; exact ⟨rfl, rfl⟩
      · simp only [hk, ↓reduceDIte] at hrecv; cases hrecv

/-- When `DY.Spqr.spqrEmptyMsg msg = false` and any `InitState.SubF` view of `st` has valid
`spqrParamsDir?`, `DY.Spqr.spqrRecv st msg 0` returns `some (st', key)`. -/
theorem spqrRecv_zero_isSome_of_not_empty_of_initDir
    {st msg : DY.Bytes} (hempty : DY.Spqr.spqrEmptyMsg msg = false)
    (hinit : ∀ authKey params,
      st.view? DY.Spqr.InitState.SubF = some ⟨authKey, params⟩ →
      (DY.Spqr.spqrParamsDir? params).isSome = true) :
    ∃ spqr' key, DY.Spqr.spqrRecv st msg 0 = some (spqr', key) := by
  rcases hview : st.view? DY.Spqr.InitState.SubF with _ | ⟨authKey, params⟩
  · exact ⟨({ st := st, msg := msg } : DY.Spqr.RecvState.SubF DY.Bytes).pack,
      ({ st := st, msg := msg } : DY.Spqr.RecvKey.SubF DY.Bytes).pack,
      by simp [DY.Spqr.spqrRecv, hempty, hview]⟩
  · obtain ⟨dir, hpdir⟩ := Option.isSome_iff_exists.mp (hinit authKey params hview)
    exact ⟨({ st := st, msg := msg } : DY.Spqr.RecvState.SubF DY.Bytes).pack, DY.Spqr.zeroKey,
      by simp [DY.Spqr.spqrRecv, hempty, hview, hpdir]⟩

end Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep
