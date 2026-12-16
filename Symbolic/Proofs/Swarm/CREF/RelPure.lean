/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.SpecLemmas.Refinement.Composed.MatchedPrefix -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Grow.Defs
public import Symbolic.Proofs.Swarm.CREF.RoleSnapshots -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvFresh -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.ByteChainReselect.C16 -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvHistStepTR2 -- proof-setup: allow-public-import
public import Symbolic.Specifications.Concrete.SessionRecordDecidable
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Symbolic.Proofs.Swarm.CREF.Prelude
import VCVio.Prelude.Core

/-!
# Pure Composed Refinement Relation Predicates

Defines `Clean` accessors, `pqStateOf`, `COooAll`, `CBook`, `BobRecordBaseKeyInAccepted`, `CHist`,
and `CHistRole`.
-/

public section

set_option autoImplicit false
cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.TR

cref_open

open DY DY.Libsignal
open DY.Libsignal.TripleRatchet (SessionInfo RecvChain recvChainFor)
open DY.Libsignal.TripleRatchet
open DY.Libsignal.HwEvents DY.Libsignal.Rust
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.TR
open Symbolic.Swarm.CREF.TR.RecvHistStep2 (StEntry)

abbrev SpqrSem := OpaqueSymbolSemantics

abbrev TRStateStoredAt (p : Participant) (st : TRState) (idx : Nat) (tr : ExecTrace) : Prop :=
  (tr.at? idx : Option StEntry) = some ⟨⟨p, st⟩⟩

theorem mem_availableStates_of_trStateStoredAt (r₀ : ProtocolSetup) (ms : List Move)
    {p : Participant} {st : TRState} {idx : Nat} (h : TRStateStoredAt p st idx (runTraceMoves r₀ ms)) :
    st ∈ availableStates r₀ (runTraceMoves r₀ ms) :=
  RecvHistStep2.mem_availableStates_of_at? r₀ ms h

@[expose] def RecvRkLensAll (interpretation : ExternInterpretation) (S : SpqrSem) (g : Ghost)
    (r₀ : ProtocolSetup) (ms : List Move) : Prop :=
  ∀ st ∈ availableStates r₀ (runTraceMoves r₀ ms), ∀ c ∈ st.recv, (gamma interpretation S g c.ratchetKey).length = 32

/-- At the source state `st₀` of any `SkippedKeyStored` event taking the fresh-chain branch
(`recvChainFor st₀.toDRState pk = some (c₀, true)`), no existing chain `c ∈ st₀.recv` has the same
concretized ratchet-key bytes as `pk`. -/
@[expose] def SkippedInstallByteFresh (interpretation : ExternInterpretation) (S : SpqrSem) (g : Ghost)
    (r₀ : ProtocolSetup) (ms : List Move) : Prop :=
  ∀ (s : SessionInfo) (pk : DY.Bytes) (n : UInt32) (seed : DY.Bytes) (rIdx src i : Nat)
    (p₀ : Participant) (st₀ : TRState) (c₀ : RecvChain),
    (runTraceMoves r₀ ms).EventLoggedAt (TREvent.SkippedKeyStored s pk n seed rIdx src) i →
    TRStateStoredAt p₀ st₀ src (runTraceMoves r₀ ms) →
    recvChainFor st₀.toDRState pk = some (c₀, true) →
    ∀ c ∈ st₀.recv, gamma interpretation S g c.ratchetKey ≠ gamma interpretation S g pk

/-- Every receiver chain of `st` has a non-low-order concretized ratchet key. -/
@[expose] def RecvRkNotLowP (interpretation : ExternInterpretation) (S : SpqrSem) (g : Ghost) (st : TRState) : Prop :=
  ∀ c ∈ st.recv, DY.X25519.isLowOrderKey ((gamma interpretation S g c.ratchetKey).map BitVec.toNat) = false

theorem recvDetermined_recvRkNotLowP (interpretation : ExternInterpretation) (S : SpqrSem)
    (g : Ghost) : RecvHistStep2.RecvDetermined (RecvRkNotLowP interpretation S g) := by
  intro st st' heq h c hc
  rw [heq] at hc
  exact h c hc

/-- Every receiver chain of every available `TRState` has a non-low-order concretized ratchet key. -/
@[expose] def RecvRkNotLowAll (interpretation : ExternInterpretation) (S : SpqrSem) (g : Ghost)
    (r₀ : ProtocolSetup) (ms : List Move) : Prop :=
  ∀ st ∈ availableStates r₀ (runTraceMoves r₀ ms), ∀ c ∈ st.recv,
    DY.X25519.isLowOrderKey ((gamma interpretation S g c.ratchetKey).map BitVec.toNat) = false

end Symbolic.Swarm.CREF.TR

namespace Symbolic.Swarm.CREF.CliPure.TR.RecvDecStepAt

/-- Per-explanation receiver invariant bundle at `(g, ms)`. -/
structure RecvAtFacts (interpretation : CryptoProofLib.Refinement.ExternInterpretation)
    (r₀ : DY.Libsignal.Composed.Refinement.ProtocolSetup)
    (S : DY.Libsignal.Composed.Refinement.OpaqueSymbolSemantics)
    (g : DY.Libsignal.Composed.Refinement.Ghost)
    (ms : List DY.Libsignal.Composed.Refinement.Move) : Prop where
  lens : Symbolic.Swarm.CREF.TR.RecvRkLensAll interpretation S g r₀ ms
  notLow : Symbolic.Swarm.CREF.TR.RecvRkNotLowAll interpretation S g r₀ ms
  byteFresh : Symbolic.Swarm.CREF.TR.SkippedInstallByteFresh interpretation S g r₀ ms
  hist : Symbolic.Swarm.CREF.TR.G1.RecvHistInvTR interpretation S g r₀ ms
  fresh : Symbolic.Swarm.CREF.TR.TRRecvFreshAll r₀ ms

end Symbolic.Swarm.CREF.CliPure.TR.RecvDecStepAt

namespace Symbolic.Swarm.CREF

cref_open
open CryptoProofLib.Refinement (ExternInterpretation)

section CleanAccessors
variable {interpretation : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
  {who : List Participant} {ok : Nat → Bool} {g : Ghost} {ms : List Move} {τ : List MachineEvent}

theorem _root_.DY.Libsignal.Composed.Refinement.Clean.not_readCollision (h : Clean interpretation r S who ok g ms τ) :
    ¬ ReadCollision interpretation r S g ms τ := h.2

theorem _root_.DY.Libsignal.Composed.Refinement.Clean.matched (h : Clean interpretation r S who ok g ms τ) :
    MatchedPrefix interpretation r S who g ms τ := h.1.1

theorem _root_.DY.Libsignal.Composed.Refinement.Clean.role (h : Clean interpretation r S who ok g ms τ) :
    RoleFaithful r who ms := h.1.1.2.2.1

theorem _root_.DY.Libsignal.Composed.Refinement.Clean.path (h : Clean interpretation r S who ok g ms τ) :
    PathFaithful interpretation r S g ms τ := h.1.1.2.2.2.1

end CleanAccessors

/-- Extracts the SPQR state bytes from raw record bytes `b` via `DY.Libsignal.Rust.decodeRecordBytes?`
(`[]` outside the image of `recordBytes`; see `Symbolic.Swarm.CREF.pqStateOf_eq_classical` in
`Symbolic/Proofs/Swarm/CREF/OooPure.lean` for pointwise agreement with the `Classical.choose` definition). -/
@[expose] def pqStateOf (b : HwBytes) : HwBytes :=
  match DY.Libsignal.Rust.decodeRecordBytes? b with
  | some rr => rr.current.pqRatchetState
  | none => []

/-- Every held record in `records` satisfies `SpqrOooBounded (pqStateOf rec)`. -/
@[expose] def COooAll (records : Participant → Option HwBytes) : Prop :=
  ∀ p rec, records p = some rec → SpqrOooBounded (pqStateOf rec)

theorem cOOO_step_update {records : Participant → Option HwBytes} {caller : Participant}
    {rec' : HwBytes} (hall : COooAll records) (hnew : SpqrOooBounded (pqStateOf rec')) :
    COooAll (fun q => if q = caller then some rec' else records q) := by
  intro p _rec hrec
  by_cases hpc : p = caller
  · simp only [hpc, ↓reduceIte, Option.some.injEq] at hrec
    subst hrec
    exact hnew
  · simp only [hpc, ↓reduceIte] at hrec
    exact hall p _rec hrec

/-- Trace bookkeeping against one explanation: `sent` equals `TR.sentBodies acc` and bounds every
stored sender index (`DEV-TR-NS`), and `accepted` matches `ecKey` applied to `gamma` of the run's
`BobDone` base keys. -/
@[expose] def CBook (interpretation : ExternInterpretation) (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ms : List Move) (sent accepted : List HwBytes) (acc : List MachineEvent) : Prop :=
  sent = TR.sentBodies acc ∧
  TR.TRNsBound r ms sent ∧
  (∀ k ∈ accepted, ∃ ek ∈ bobDoneBaseKeys (runTraceMoves r ms), k = ecKey (gamma interpretation S g ek)) ∧
  (∀ ek ∈ bobDoneBaseKeys (runTraceMoves r ms), ecKey (gamma interpretation S g ek) ∈ accepted)

/-- Bob's held record has its `aliceBaseKey` in `accepted`. -/
@[expose] def BobRecordBaseKeyInAccepted (r : ProtocolSetup) (records : Participant → Option HwBytes)
    (accepted : List HwBytes) : Prop :=
  ∀ rr, records r.bob = some (recordBytes rr) → rr.current.aliceBaseKey ∈ accepted

/-- Receiver-chain history invariants on `runTraceMoves r ms`: 32-byte non-low-order ratchet keys,
byte-fresh skipped-key installs, and `Nodup` receiver keys. -/
@[expose] def CHist (interpretation : ExternInterpretation) (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ms : List Move) : Prop :=
  TR.RecvRkLensAll interpretation S g r ms ∧
  TR.RecvRkNotLowAll interpretation S g r ms ∧
  TR.SkippedInstallByteFresh interpretation S g r ms ∧
  TR.G1.RecvHistInvTR interpretation S g r ms

/-- Receiver-chain history invariants together with `RoleSnapshots`. -/
@[expose] def CHistRole (interpretation : ExternInterpretation) (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ms : List Move) : Prop :=
  CHist interpretation r S g ms ∧ RoleSnapshots r (runTraceMoves r ms)

abbrev CHistBy := CHistRole

end Symbolic.Swarm.CREF

namespace CryptoVerification.E2E.InMem
end CryptoVerification.E2E.InMem
