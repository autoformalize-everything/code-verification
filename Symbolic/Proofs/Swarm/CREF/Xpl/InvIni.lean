/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.BobRecBaseKeyMono -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Xpl.InvCommon
import Symbolic.Proofs.Swarm.CREF.Xpl.StepsMix

/-!
# Session-Initiation Block Inversion

Defines `IniBlockShape` and `IniStep` and proves `xplStep_ini`: any anchored non-setup move acting
for `p` (or nobody) whose visible entries match a `session_initiate` block (`recv` followed only by
`rng` events) either satisfies `IniKind` or has `NoSessionEffect`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Swarm.CREF

open DY
open DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement
open DY.Libsignal.HwEvents (MachineEvent)
open CryptoProofLib.Refinement (ExternInterpretation)

namespace XplIniPrivate

theorem exposures_kind {tr tr' : ExecTrace} {v : VisEntry} (h : v ∈ exposures tr tr') : v.kind = .leak :=
  xpl_exposures_kind h

end XplIniPrivate

/-! ## Session-Initiation Inversion -/

/-- Event shape of a `session_initiate` call: `recv b` followed only by `rng` events. -/
structure IniBlockShape (blk : List MachineEvent) : Prop where
  head : ∃ b, blk.head? = some (.recv b)
  tail : ∀ e ∈ blk.tail, eventKind e = .rng

/-- Step conclusion for a `session_initiate` block: a move acting for `p` (or nobody) that either
satisfies `IniKind` or has `NoSessionEffect`. -/
@[expose] def IniStep (p : Participant) (_blk : List MachineEvent) (tr : ExecTrace) (m : Move) : Prop :=
  ActorIn p m ∧ (IniKind m ∨ NoSessionEffect tr m)

/-- Single-move inversion for a `session_initiate` block. -/
theorem xplStep_ini {interpretation : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {p : Participant} {blk : List MachineEvent} {m : Move} {tr : ExecTrace}
    (_hs : m.isSetup = false) (ha : m.LogsSessionCompletion tr)
    (hm : List.Forall₂ (EventMatchesEntry interpretation r S g) blk (m.vis tr))
    (hshape : IniBlockShape blk) (hact : ActorIn p m) : IniStep p blk tr m := by
  obtain ⟨b, hb⟩ := hshape.head
  cases blk with
  | nil => simp at hb
  | cons e₀ t =>
    simp only [List.head?_cons, Option.some.injEq] at hb; subst hb
    obtain ⟨v, _, hv, _, hvis⟩ := xpl_forall₂_cons_left hm
    have hrk := xpl_recvHeadKind m tr (hvis ▸ List.mem_cons_self) (xpl_kind_of_matches hv)
    have hnoacc : ∀ w ∈ m.vis tr, w.kind ≠ .accept := by
      intro w hw hwk
      obtain ⟨e, he, hew⟩ := xpl_forall₂_mem_right hm w hw
      have hek : eventKind e = .accept := by rw [← xpl_kind_of_matches hew, hwk]
      rcases List.mem_cons.1 he with rfl | he'
      · cases hek
      · have := (hshape.tail e he').symm.trans hek; cases this
    refine ⟨hact, ?_⟩
    cases m
    case aliceStart => exact Or.inl trivial
    case reject => exact Or.inl trivial
    case bobStart => exact Or.inr (noSessionEffect_of_no_accept trivial ha hnoacc)
    case decrypt => exact Or.inr (noSessionEffect_of_no_accept trivial ha hnoacc)
    case decryptSkipped => exact Or.inr (noSessionEffect_of_no_accept trivial ha hnoacc)
    all_goals exact False.elim hrk

end Symbolic.Swarm.CREF
