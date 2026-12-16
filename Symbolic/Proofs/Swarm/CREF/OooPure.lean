/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Specifications.CryptoGames.Ratchet.LibsignalSessionApi
public import Symbolic.Proofs.Refinement.RecordBytesBridge -- proof-setup: allow-public-import
public import Symbolic.Proofs.SpecLemmas.CliPureBytes -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptRecRelPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.RecordBridge -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredModelTraces -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RelPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.GhostsPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.SHARED.SpqrBytesDefs
public import Symbolic.Specifications.Concrete.MachineEvents
public import Symbolic.Specifications.Concrete.SessionRecord
import Symbolic.Proofs.Swarm.CREF.Grow.PqInit
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.RecordBytesInj
import Symbolic.Proofs.Swarm.CREF.TR.RecvHistStepTR2
import Symbolic.Proofs.Swarm.SharedHelpers

/-!
# Session Record Serialization and Initial Out-of-Order SPQR Bounds

Relates `recordBytes`, `pqStateOf`, and `encodeRecord` for pending sessions, and establishes
`SpqrOooBounded` and length bounds for Alice's initial SPQR state.
-/

public section

set_option autoImplicit false
cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF

open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession.IdentityKey (serialize)
open CryptoVerification.E2E.Record (lenField)
open Swarm.Phase0WholeFunctionBridge (bytesField_eq_record_bytesField msgField_eq_lenField
  senderChainToChainRec u32Field_eq_uint32Field)
open DY.Libsignal.TripleRatchet (TRState RecvChain setRecvChain pushRecvChain)
open Symbolic.Swarm.CREF.TR.RecvHistStep2 (traceStatesP_move_next
  traceStatesP_runTraceMoves traceStatesP_of_getLocalState)

cref_open
open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification.E2E.Record (encodeRecord encSession encSenderChain encReceiverChain
  encMessageKey encPendingPreKey encPendingKyber)
open Symbolic.Proofs.Swarm.SharedHelpers (lenField_payload_le record_bytesField_payload_le
  flatten_map_lenField_ge)

/-- Converts a `Session HwBytes` (including `pendingPreKey` and `pendingKyberPreKey` payloads)
into a `RecordRec` with `previous = []`. -/
abbrev sessionToRecordRecPending (s : Session HwBytes) : RecordRec :=
  Symbolic.Swarm.CREF.Cli.sessionToRecordRecPending s

/-- Any session `s` whose encoded record has length `< 2 ^ 63` satisfies
`recordBytes (sessionToRecordRecPending s) = encodeRecord ⟨some s⟩`. -/
theorem recordBytes_sessionToRecordRecPending_of_encodeRecord_lt
    (s : Session HwBytes) (hlen : (encodeRecord ⟨some s⟩).length < 2 ^ 63) :
    recordBytes (sessionToRecordRecPending s) = encodeRecord ⟨some s⟩ :=
  Symbolic.Swarm.CREF.Cli.recordBytes_sessionToRecordRecPending_of_encodeRecord_lt s hlen

/-- `recordBytes` uniquely determines whether `current.pendingKyberPreKey` is `none`. -/
theorem recordBytes_pendingKyberPreKey_eq_none_iff {r₁ r₂ : RecordRec}
    (h : recordBytes r₁ = recordBytes r₂) :
    r₁.current.pendingKyberPreKey = none ↔ r₂.current.pendingKyberPreKey = none := by
  have hp := congrArg (fun r => r.current.pendingKyberPreKey) (TR.recordBytes_injective h)
  dsimp only [TR.normPending, TR.normPendingS] at hp
  constructor <;> intro hnone <;> rw [hnone] at hp
  · exact Option.map_eq_none_iff.mp hp.symm
  · exact Option.map_eq_none_iff.mp hp

@[simp] theorem sessionToRecordRecPending_pendingKyberPreKey_eq_none_iff (s : Session HwBytes) :
    (sessionToRecordRecPending s).current.pendingKyberPreKey = none ↔ s.pendingKyberPreKey = none :=
  Option.map_eq_none_iff

/-- Post-state bridge: if `bs = encodeRecord ⟨some s'⟩`, `bs.length < 2 ^ 63`, and
`s'.pendingKyberPreKey = none`, then every `rr : RecordRec` with `bs = recordBytes rr` has
`rr.current.pendingKyberPreKey = none`. -/
theorem pendingKyberPreKey_eq_none_of_encodeRecord_lt
    {bs : HwBytes} {s' : Session HwBytes} {rr : RecordRec} (henc : bs = encodeRecord ⟨some s'⟩)
    (hlen : bs.length < 2 ^ 63) (hkyb : s'.pendingKyberPreKey = none) (hrr : bs = recordBytes rr) :
    rr.current.pendingKyberPreKey = none :=
  (recordBytes_pendingKyberPreKey_eq_none_iff (hrr.symm.trans (henc.trans
    (recordBytes_sessionToRecordRecPending_of_encodeRecord_lt s' (henc ▸ hlen)).symm))).mpr
    ((sessionToRecordRecPending_pendingKyberPreKey_eq_none_iff s').mpr hkyb)

private theorem setRecvChain_ne_nil {recv : List RecvChain} {c' : RecvChain}
    (h : recv ≠ []) : setRecvChain recv c' ≠ [] := by
  cases recv with
  | nil => exact absurd rfl h
  | cons _ _ => intro hnil; cases hnil

private theorem pushRecvChain_ne_nil (l : List RecvChain) (c : RecvChain) :
    pushRecvChain l c ≠ [] := by
  unfold DY.Libsignal.TripleRatchet.pushRecvChain
  have hm : DY.Libsignal.TripleRatchet.maxReceiverChains = 5 := rfl
  rw [List.ne_nil_iff_length_pos, List.length_drop, List.length_append, List.length_singleton, hm]
  omega

private theorem recv_ne_nil_of_getLocalState {r₀ : ProtocolSetup} {ms : List Move}
    {p : Participant} {stateIdx : Nat} {st : TRState}
    (hst : ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run
      (runTraceMoves r₀ ms)).1 = some st) : st.recv ≠ [] :=
  traceStatesP_of_getLocalState (traceStatesP_runTraceMoves (fun m tr htr =>
    traceStatesP_move_next (P := fun s : TRState => s.recv ≠ [])
      (fun _ _ _ _ _ _ _ _ _ => List.cons_ne_nil _ _)
      (fun _ _ _ _ _ _ _ _ _ _ c _ _ _ _ _ _ _ => setRecvChain_ne_nil (pushRecvChain_ne_nil [] c))
      (fun _ _ h => h) (fun st _ _ _ c _ _ _ => pushRecvChain_ne_nil st.recv c)
      (fun _ _ _ _ _ _ h _ => setRecvChain_ne_nil h) (fun _ _ _ _ _ h _ => h) m tr htr)
    r₀ ms) hst

end Symbolic.Swarm.CREF

namespace Symbolic.Swarm.CREF.CliPure.RpkCli

cref_open
open CryptoProofLib.Refinement (ExternInterpretation)

abbrev sessionToRecordRecPending := Symbolic.Swarm.CREF.sessionToRecordRecPending
abbrev recordBytes_sessionToRecordRecPending_of_encodeRecord_lt :=
  @Symbolic.Swarm.CREF.recordBytes_sessionToRecordRecPending_of_encodeRecord_lt
abbrev recordBytes_pendingKyberPreKey_eq_none_iff :=
  @Symbolic.Swarm.CREF.recordBytes_pendingKyberPreKey_eq_none_iff
abbrev sessionToRecordRecPending_pendingKyberPreKey_eq_none_iff :=
  @Symbolic.Swarm.CREF.sessionToRecordRecPending_pendingKyberPreKey_eq_none_iff
abbrev pendingKyberPreKey_eq_none_of_encodeRecord_lt :=
  @Symbolic.Swarm.CREF.pendingKyberPreKey_eq_none_of_encodeRecord_lt

/-- Discharges `rr.current.receiverChains ≠ [] ∧ rr.current.pendingKyberPreKey = none` from
`PureBobKyberNone`, a stored `TRState` snapshot for Bob, and `TR.StateRel`. -/
theorem hp3_of_bobKyberNone
    {interpretation : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ms : List Move} {records : Participant → Option HwBytes}
    {rec : HwBytes} {rr : RecordRec} {stateIdx : Nat} {st : DY.Libsignal.TripleRatchet.TRState}
    (hbob : PureBobKyberNone r records) (hrec : records r.bob = some rec)
    (hrr : rec = recordBytes rr)
    (hloc : ((PersistentLocalState.getLocalState r.bob stateIdx :
      Traceful DY.Libsignal.TripleRatchet.TRState).run (runTraceMoves r ms)).1 = some st)
    (hrel : TR.StateRel interpretation S g st rr) :
    rr.current.receiverChains ≠ [] ∧ rr.current.pendingKyberPreKey = none := by
  have hlen : rr.current.receiverChains.length = st.recv.length := by
    simpa [TR.eraseSkipped, TR.eraseUnmodelled, TR.sessionOf] using
      congrArg (fun s => s.receiverChains.length) hrel.2
  exact ⟨fun hnil => recv_ne_nil_of_getLocalState hloc
    (List.eq_nil_of_length_eq_zero (by rw [hnil, List.length_nil] at hlen; exact hlen.symm)),
    hbob rr (hrr ▸ hrec)⟩

end Symbolic.Swarm.CREF.CliPure.RpkCli

namespace Symbolic.Swarm.CREF

open CryptoVerification.E2E.Record (lenField)
open DY.Libsignal.TripleRatchet.Refinement (bytesField u32Field)

cref_open
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoGames CryptoGames.LibsignalSession CryptoGames.LibsignalSessionApi
open CryptoVerification.LibsignalTripleRatchet CryptoVerification.LibsignalProtoCodec
open CryptoVerification.E2E.Record
  (encodeRecord encSession encSenderChain encReceiverChain encChainKey encPendingPreKey encPendingKyber)
open Swarm.Phase0WholeFunctionBridge
  (senderChainToChainRec receiverChainToChainRec sessionToSessionRec sessionToRecordRec
   u32Field_eq_uint32Field msgField_eq_lenField bytesField_eq_record_bytesField
   lenField_length_le record_bytesField_length_le encChainKey_length_lt
   chainBytes_sender_eq_encSenderChain chainBytes_receiver_eq_encReceiverChain)

@[scoped simp] theorem sessionToRecordRecPending_pqRatchetState (s : Session HwBytes) :
    (sessionToRecordRecPending s).current.pqRatchetState = s.state.pqRatchetState := rfl

@[scoped simp] theorem sessionToRecordRec_pqRatchetState (s : Session HwBytes) :
    (sessionToRecordRec s).current.pqRatchetState = s.state.pqRatchetState := rfl

@[scoped simp] theorem pqStateOf_recordBytes (r : RecordRec) :
    pqStateOf (recordBytes r) = r.current.pqRatchetState := by
  rw [pqStateOf, DY.Libsignal.Rust.decodeRecordBytes?_recordBytes]; rfl

/-- `recordBytes (sessionToRecordRecPending s)` equals `encodeRecord ⟨some s⟩` for any session `s`
satisfying the 64-bit field-length bounds. -/
theorem recordBytes_sessionToRecordRecPending_eq_encodeRecord (s : Session HwBytes)
    (_halice : s.aliceBaseKey.length < 2 ^ 64) (_hpq : s.state.pqRatchetState.length < 2 ^ 64)
    (hseeds : ∀ rc ∈ s.state.receiverChains, ∀ mk ∈ rc.messageKeys, mk.seed.length < 2 ^ 63)
    (_hrc_len : ∀ rc ∈ s.state.receiverChains, (encReceiverChain rc).length < 2 ^ 64)
    (hsess_len : (encSession s).length < 2 ^ 64) :
    recordBytes (sessionToRecordRecPending s) = encodeRecord ⟨some s⟩ :=
  Symbolic.Swarm.CREF.Cli.recordBytes_sessionToRecordRecPending_of_encSession_lt s hsess_len hseeds

/-- `SpqrOooBounded` and `< 2 ^ 32` length for Alice's initial SPQR state `spqrInitOf i k [0#8]`,
when `1176 + k.length < 2 ^ 32`. -/
theorem spqrOooBounded_spqrInitOf_a2b (i : ExternInterpretation) (k : HwBytes) (hk : 1176 + k.length < 2 ^ 32) :
    SpqrOooBounded (Symbolic.Swarm.SHARED.SpqrBytes.spqrInitOf i k [0#8]) ∧
      (Symbolic.Swarm.SHARED.SpqrBytes.spqrInitOf i k [0#8]).length < 2 ^ 32 := by
  rw [Grow.spqrInitOf_a2b_eq_is1StateRaw]
  exact ⟨Grow.spqrOooBounded_is1StateRaw _ .a2b k (by omega), is1StateRaw_encodeRaw_length_lt_2_32 _ .a2b k hk⟩

end Symbolic.Swarm.CREF
