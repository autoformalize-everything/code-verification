/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.RecvDec -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvFresh -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.COMPOSED.CompTrace -- proof-setup: allow-public-import
import DY.Actions.PersistentLocalState
import DY.Actions.ProtocolEvent
import DY.Trace.Basic
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Trace.Basic
import Symbolic.Proofs.Swarm.CREF.Prelude

/-!
# Frame Preservation of Receiver Freshness

Defines the trace-level predicate `rfs_RF` for `TRRecvFreshAll` and proves frame preservation
across non-state/non-TR-event appends and `Move.reject`.
-/

public section

cref_hide_foreign_instances

set_option autoImplicit false

namespace Symbolic.Swarm.CREF.TR

open DY.TraceEntryHas (proj)

cref_open

open DY DY.Libsignal
open DY.Libsignal.TripleRatchet (TRState TREvent isCurrentSnapshot)
open Symbolic.Swarm.CREF.TR.RecvDec (StEntry TREntry at?_append_non_entry
  isCurrentSnapshot_append_non_st getLocalState_fst)

/-- `TRRecvFreshAll r₀` stated as a predicate on an arbitrary execution trace. -/
@[expose] def rfs_RF (r₀ : ProtocolSetup) (tr : ExecTrace) : Prop :=
  ∀ q stateIdx st, (q = r₀.alice ∨ q = r₀.bob) →
    ((PersistentLocalState.getLocalState q stateIdx : Traceful TRState).run tr).1 = some st →
    isCurrentSnapshot tr stateIdx = true →
    TRRecvCountersFresh tr q st ∧ TRSkippedRIdxChainRel tr q st

theorem rfs_RF_iff (r₀ : ProtocolSetup) (ms : List Move) :
    TRRecvFreshAll r₀ ms ↔ rfs_RF r₀ (runTraceMoves r₀ ms) := Iff.rfl

theorem rfs_RF_append_non {E : Type} [ExecTraceTypes.Has E] {r₀ : ProtocolSetup} {tr : ExecTrace} (e : E)
    (hnone_st : (proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option StEntry) = none)
    (hnone_tr : (proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option TREntry) = none)
    (h : rfs_RF r₀ tr) : rfs_RF r₀ (tr.append e) := by
  have hev : ∀ (ev : TREvent) i, (tr.append e).EventLoggedAt ev i → tr.EventLoggedAt ev i := by
    intro ev i hl
    simp only [DY.Trace.EventLoggedAt_eq_1] at hl ⊢
    rwa [at?_append_non_entry tr e hnone_tr i] at hl
  intro q stateIdx st hq hget hcur
  rw [getLocalState_fst, at?_append_non_entry _ e hnone_st, ← getLocalState_fst] at hget
  rw [isCurrentSnapshot_append_non_st _ e hnone_st] at hcur
  obtain ⟨hcf, hsk⟩ := h q stateIdx st hq hget hcur
  exact ⟨trRecvCountersFresh_of_imp (fun _ _ _ _ _ i => hev _ i) (fun _ _ _ _ _ i => hev _ i) hcf,
    trSkippedRIdxChainRel_of_imp (fun _ _ _ _ _ i => hev _ i) hsk⟩

end Symbolic.Swarm.CREF.TR
