/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.SpecLemmas.Refinement.Composed.ModelTraces -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredTraceExplanation -- proof-setup: allow-public-import
import Batteries.Data.List.Lemmas
import Mathlib.Data.List.Forall2
import Symbolic.Proofs.Swarm.CREF.ModelBridge
import Symbolic.Proofs.Swarm.CREF.ModelMono
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.Xpl.Steps

/-!
# Matched-Prefix Splitting at Call Boundaries

Splits a `MatchedPrefix` on `acc ++ blk` into `ms = ms₀ ++ δ` with `MatchedPrefix` on `(ms₀, acc)`
and `blk` matched by `δ`, whenever the cut before `blk` cannot fall strictly inside a single move's
visible entries (in particular when `blk` starts with a `.recv` or `.pt` event).
-/

public section

set_option autoImplicit false
cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF

open DY
open DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement
open DY.Libsignal.HwEvents (MachineEvent)
open CryptoProofLib.Refinement (ExternInterpretation)

theorem matchedPrefix_prefix_reachable {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost} {ms : List Move} {τ : List MachineEvent}
    (h : MatchedPrefix interpretation r S who g ms τ) :
    ∀ ms₀ δ, ms = ms₀ ++ δ → (runTraceMoves r ms₀).Reachable reachability := by
  intro ms₀ δ he
  have hreach := h.2.1.2.2.1.2.2 ms₀.length
  rwa [he, List.take_left] at hreach

end Symbolic.Swarm.CREF

namespace Symbolic.Swarm.CREF

cref_open
open CryptoProofLib.Refinement (ExternInterpretation)

/-- The read condition of one (event, entry) pair against representation sets `R`, `P` (the body
of `ReadFaithful`). -/
@[expose] def ReadOKWith (R : HwBytes → Set DY.Bytes) (P : HwBytes → Set PreKeyRep)
    (e : MachineEvent) (v : VisEntry) : Prop :=
  match v.layout, v.terms, eventBytes e with
  | .whisper, [t], _ :: body => t ∈ R body
  | .preKeyInner _, [t], b => ∀ p, parsePreKeyWire b = some p → t ∈ R p.message
  | .preKeyRecv, ek :: ct :: msg :: _, b => ⟨ek, ct, msg⟩ ∈ P b
  | _, _, _ => True

theorem readFaithful_iff {interpretation : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ms : List Move} {τ₁ : List MachineEvent} :
    ReadFaithful interpretation r S g ms τ₁ ↔ ∀ ev ∈ τ₁.zip (runVis r ms), ev.2.kind = .recv →
        ReadOKWith (recvRepresentations interpretation r S g ms)
          (preKeyRepresentations interpretation r S g ms) ev.1 ev.2 := Iff.rfl

theorem ReadOKWith.mono {R R' : HwBytes → Set DY.Bytes} {P P' : HwBytes → Set PreKeyRep}
    (hR : ∀ b, R b ⊆ R' b) (hP : ∀ b, P b ⊆ P' b) {e : MachineEvent} {v : VisEntry}
    (h : ReadOKWith R P e v) : ReadOKWith R' P' e v := by
  revert h
  unfold ReadOKWith
  generalize v.layout = l
  generalize v.terms = ts
  generalize eventBytes e = b
  cases l <;> try exact id
  case whisper =>
    rcases ts with _ | ⟨t, _ | ⟨_, _⟩⟩ <;> try exact id
    rcases b with _ | ⟨_, body⟩
    · exact id
    · exact fun h => hR _ h
  case preKeyInner =>
    rcases ts with _ | ⟨t, _ | ⟨_, _⟩⟩ <;> try exact id
    exact fun h p hp => hR _ (h p hp)
  case preKeyRecv =>
    rcases ts with _ | ⟨ek, _ | ⟨ct, _ | ⟨msg, _⟩⟩⟩ <;> try exact id
    exact fun h => hP _ h

theorem recvRepresentations_append_subset (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ms ms' : List Move) (b : HwBytes) :
    recvRepresentations interpretation r S g ms b ⊆ recvRepresentations interpretation r S g (ms ++ ms') b := by
  rintro t ⟨hk, hrest⟩
  exact ⟨attackerKnows_append ms' hk, hrest⟩

theorem preKeyRepresentations_append_subset (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ms ms' : List Move) (b : HwBytes) :
    preKeyRepresentations interpretation r S g ms b ⊆ preKeyRepresentations interpretation r S g (ms ++ ms') b := by
  rintro x ⟨h1, h2, h3, hrest⟩
  exact ⟨attackerKnows_append ms' h1, attackerKnows_append ms' h2, attackerKnows_append ms' h3, hrest⟩

/-- `ReadFaithful` extends by a block `(ms', blk)` whose `.recv` entries satisfy `ReadOKWith` at
`ms ++ ms'`. -/
theorem readFaithful_append {interpretation : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ms ms' : List Move} {acc blk : List MachineEvent} (hlen : acc.length = (runVis r ms).length)
    (h : ReadFaithful interpretation r S g ms acc)
    (hblk : ∀ ev ∈ blk.zip (runMoves ms' (runTraceMoves r ms)).2, ev.2.kind = .recv →
      ReadOKWith (recvRepresentations interpretation r S g (ms ++ ms'))
        (preKeyRepresentations interpretation r S g (ms ++ ms')) ev.1 ev.2) :
    ReadFaithful interpretation r S g (ms ++ ms') (acc ++ blk) := by
  intro ev hev hk
  rw [runVis_append, List.zip_append hlen] at hev
  rcases List.mem_append.mp hev with h1 | h2
  · exact ReadOKWith.mono (recvRepresentations_append_subset interpretation r S g ms ms')
      (preKeyRepresentations_append_subset interpretation r S g ms ms') (h ev h1 hk)
  · exact hblk ev h2 hk

private theorem mem_snd_of_mem_zip : ∀ {α β : Type} {xs : List α} {ys : List β} {p : α × β}, p ∈ xs.zip ys → p.2 ∈ ys
  | _, _, [], _, _, h => by cases h
  | _, _, _ :: _, [], _, h => by cases h
  | _, _, _ :: _, _ :: _, _, h => by
    rcases List.mem_cons.mp h with rfl | h'
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (mem_snd_of_mem_zip h')

/-- A `.recv` entry visible at `ms₁` retains `ReadOKWith` when restricted from `ms₁ ++ ms₂` to `ms₁`. -/
theorem readOKWith_of_visKnown {interpretation : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ms₁ ms₂ : List Move} {e : MachineEvent} {v : VisEntry}
    (hk : v.kind = .recv) (hvis : VisKnown (runTraceMoves r ms₁) v)
    (hok : ReadOKWith (recvRepresentations interpretation r S g (ms₁ ++ ms₂))
      (preKeyRepresentations interpretation r S g (ms₁ ++ ms₂)) e v) :
    ReadOKWith (recvRepresentations interpretation r S g ms₁)
      (preKeyRepresentations interpretation r S g ms₁) e v := by
  have hknown : ∀ t ∈ v.terms, t.AttackerKnows (runTraceMoves r ms₁) := hvis (Or.inr (Or.inl hk))
  revert hok hknown
  unfold ReadOKWith
  generalize v.layout = l
  generalize v.terms = ts
  generalize eventBytes e = b
  intro hok hknown
  cases l <;> try trivial
  case whisper =>
    rcases ts with _ | ⟨t, _ | ⟨_, _⟩⟩ <;> try trivial
    rcases b with _ | ⟨_, body⟩
    · trivial
    · exact ⟨hknown t List.mem_cons_self, hok.2⟩
  case preKeyInner =>
    rcases ts with _ | ⟨t, _ | ⟨_, _⟩⟩ <;> try trivial
    intro p hp
    exact ⟨hknown t List.mem_cons_self, (hok p hp).2⟩
  case preKeyRecv =>
    rcases ts with _ | ⟨ek, _ | ⟨ct, _ | ⟨msg, rest⟩⟩⟩ <;> try trivial
    exact ⟨hknown ek List.mem_cons_self, hknown ct (List.mem_cons_of_mem _ List.mem_cons_self),
      hknown msg (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)),
      hok.2.2.2⟩

/-- `ReadFaithful` restricts from `(ms₁ ++ ms₂, acc₁ ++ acc₂)` to `(ms₁, acc₁)` when
`acc₁.length = (runVis r ms₁).length`. -/
theorem readFaithful_prefix {interpretation : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ms₁ ms₂ : List Move} {acc₁ acc₂ : List MachineEvent} (hlen : acc₁.length = (runVis r ms₁).length)
    (h : ReadFaithful interpretation r S g (ms₁ ++ ms₂) (acc₁ ++ acc₂)) :
    ReadFaithful interpretation r S g ms₁ acc₁ := by
  intro ev hev hk
  have hev' : ev ∈ (acc₁ ++ acc₂).zip (runVis r (ms₁ ++ ms₂)) := by
    rw [runVis_append, List.zip_append hlen]
    exact List.mem_append_left _ hev
  have hv_mem : ev.2 ∈ runVis r ms₁ := mem_snd_of_mem_zip hev
  exact readOKWith_of_visKnown hk (runVis_known hv_mem) (h ev hev' hk)

end Symbolic.Swarm.CREF

namespace Symbolic.Swarm.CREF

cref_open
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)

theorem exposures_kind_ne_recv {tr tr' : ExecTrace} {v : VisEntry} (hv : v ∈ exposures tr tr') : v.kind ≠ .recv := by
  have hk := xpl_exposures_kind hv
  intro h; rw [h] at hk; cases hk

/-- Extending by a move with `m.vis (runTraceMoves r ms) = []` preserves `ReadFaithful`. -/
theorem readFaithful_snoc_hidden {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List Move} {m : Move} {acc : List MachineEvent}
    (hrf : ReadFaithful interpretation r S g ms acc) (hvis : m.vis (runTraceMoves r ms) = []) :
    ReadFaithful interpretation r S g (ms ++ [m]) acc := by
  intro ev hev hk
  rw [runVis_snoc, hvis, List.append_nil] at hev
  exact ReadOKWith.mono (recvRepresentations_append_subset interpretation r S g ms [m])
    (preKeyRepresentations_append_subset interpretation r S g ms [m]) (hrf ev hev hk)

theorem readFaithful_snoc_attackerSend {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List Move} {msg : DY.Bytes} {acc : List MachineEvent}
    (hrf : ReadFaithful interpretation r S g ms acc) :
    ReadFaithful interpretation r S g (ms ++ [.attackerSend msg]) acc :=
  readFaithful_snoc_hidden hrf (vis_attackerSend_nil msg _)

theorem decVis_cons_of_getMessageSentAt_some {tr tr' : ExecTrace} {stateIdx msgIdx : Nat}
    {wrapped : Bool} {t : DY.Bytes} (ht : tr.getMessageSentAt msgIdx = some t) :
    decVis tr tr' stateIdx msgIdx wrapped =
      ⟨.recv, [t], if wrapped then .preKeyInner (sessionBaseKeys tr stateIdx) else .whisper, none⟩ ::
        ((newRandoms tr tr').map (fun r => rngEntry r.1) ++
          ((receivedPlaintext tr tr').map fun m => (⟨.accept, [m], .single, none⟩ : VisEntry)).toList) := by
  simp [decVis, ht, List.cons_append]

theorem parsePreKeyWire_whisperTag_none (body : HwBytes) : parsePreKeyWire (wireWhisperTag :: body) = none := rfl

private theorem append_split_of_mem_not_mem {α : Type} : ∀ {acc blk τ₁ : List α} {e x : α} {τ₂ : List α},
      acc ++ blk = τ₁ ++ e :: τ₂ → x ∈ τ₂ → x ∉ blk → ∃ τ₂₀, acc = τ₁ ++ e :: τ₂₀ ∧ τ₂ = τ₂₀ ++ blk
  | [], _, _, _, _, _, h, hx, hnb => by
    rw [List.nil_append] at h; subst h
    exact absurd (List.mem_append_right _ (List.mem_cons_of_mem _ hx)) hnb
  | a :: acc', _, [], _, _, _, h, _, _ => by
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    exact ⟨acc', by rw [h.1]; rfl, h.2.symm⟩
  | a :: acc', _, b :: τ₁', _, _, _, h, hx, hnb => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨τ₂₀, hacc', hτ₂⟩ := append_split_of_mem_not_mem h.2 hx hnb
    exact ⟨τ₂₀, by rw [h.1, hacc']; rfl, hτ₂⟩

/-- Extending `(ms, acc)` by `(ms', blk)` where `blk` contains no `.accept` event and `ms'`
contains no `MoveReadsCollidingMsg`-capable move preserves `¬ ReadCollision`. -/
theorem not_readCollision_append_noAccept {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms ms' : List Move} {acc blk : List MachineEvent}
    (hnoRc : ¬ ReadCollision interpretation r S g ms acc) (hnoAcc : ∀ e ∈ blk, ∀ pt, e ≠ .accept pt)
    (hnoCol : ∀ m ∈ ms', ∀ pre e, ¬ MoveReadsCollidingMsg interpretation r S g pre e m) :
    ¬ ReadCollision interpretation r S g (ms ++ ms') (acc ++ blk) := by
  rintro ⟨i, τ₁, e, τ₂, m, hsplit, hmi, hF₁, ⟨pt, hpt⟩, hcol⟩
  by_cases hlt : i < ms.length
  · rw [List.getElem?_append_left hlt] at hmi
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hF₁ hcol
    have hmem_τ₂ : MachineEvent.accept pt ∈ τ₂ := (List.mem_filter.mp (List.mem_of_head? hpt)).1
    obtain ⟨τ₂₀, hacc_eq, hτ₂_eq⟩ := append_split_of_mem_not_mem hsplit hmem_τ₂ (fun hb => hnoAcc _ hb pt rfl)
    rw [hτ₂_eq, List.filter_append] at hpt
    have hpt₀ : (τ₂₀.filter fun ev => eventKind ev != .rng).head? = some (.accept pt) := by
      rcases hf : τ₂₀.filter (fun ev => eventKind ev != .rng) with _ | _
      · rw [hf, List.nil_append] at hpt
        exact absurd rfl (hnoAcc _ (List.mem_filter.mp (List.mem_of_head? hpt)).1 pt)
      · rw [hf, List.cons_append] at hpt; exact hpt
    exact hnoRc ⟨i, τ₁, e, τ₂₀, m, hacc_eq, hmi, hF₁, ⟨pt, hpt₀⟩, hcol⟩
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hmi
    exact hnoCol m (List.mem_of_getElem? hmi) _ e hcol

end Symbolic.Swarm.CREF

namespace Symbolic.Swarm.Leaves.IC12Stage1MP

open DY DY.Libsignal DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open DY.Libsignal.HwEvents (MachineEvent)
open CryptoProofLib.Refinement (ExternInterpretation)
open Symbolic.Swarm.CREF

@[simp] theorem runMoves_nil (tr : ExecTrace) : runMoves [] tr = (tr, []) := rfl
theorem runMoves_cons_fst (m : Move) (ms : List Move) (tr : ExecTrace) :
    (runMoves (m :: ms) tr).1 = (runMoves ms (m.next tr)).1 := rfl
theorem runTrace_append (r : ProtocolSetup) (ms₁ ms₂ : List Move) :
    runTraceMoves r (ms₁ ++ ms₂) = (runMoves ms₂ (runTraceMoves r ms₁)).1 :=
  CREF.runTrace_append r ms₁ ms₂
theorem runTrace_snoc (r : ProtocolSetup) (ms : List Move) (m : Move) :
    runTraceMoves r (ms ++ [m]) = m.next (runTraceMoves r ms) :=
  CREF.runTrace_snoc r ms m
theorem runVis_append (r : ProtocolSetup) (ms₁ ms₂ : List Move) :
    runVis r (ms₁ ++ ms₂) = runVis r ms₁ ++ (runMoves ms₂ (runTraceMoves r ms₁)).2 :=
  CREF.runVis_append r ms₁ ms₂
theorem setupTrace_le_runTrace (r : ProtocolSetup) (ms : List Move) :
    setupTrace r ≤ runTraceMoves r ms :=
  DY.Libsignal.Composed.Refinement.setupTrace_le_runTrace r ms

@[expose] def MoveOK (r : ProtocolSetup) (m : Move) (tr : ExecTrace) : Prop :=
  m.isSetup = false ∧ m.LogsSessionCompletion tr ∧ m.MatchesSetupPeer r ∧
  (match m with
   | .exposeKey _ s _ | .exposeSpqr _ s => TripleRatchet.isCurrentSnapshot tr s = true
   | _ => True) ∧
  (match m with | .encrypt _ _ _ pqIdx _ => pqIdx = tr.length + 2 | _ => True)

@[simp] theorem reject_next (draws : List Nat) (tr : ExecTrace) :
    (Move.reject draws).next tr = tr := CREF.b5_reject_next draws tr
@[simp] theorem attackerSend_next (msg : DY.Bytes) (tr : ExecTrace) :
    (Move.attackerSend msg).next tr = tr.append ({ msg := msg } : Network.ExecEntryT) :=
  CREF.b5_attackerSend_next msg tr
@[simp] theorem callCount_nil : callCount [] = 0 := rfl
@[simp] theorem callStarts_nil : callStarts [] = [] := rfl

theorem outcomeFaithful_snoc_reject {r : ProtocolSetup} {ok : Nat → Bool} {ms : List Move}
    (draws : List Nat) (h : OutcomeFaithful r ok ms)
    (hok : ok (callCount (runVis r ms)) = false) :
    OutcomeFaithful r ok (ms ++ [.reject draws]) :=
  CREF.outcomeFaithful_snoc_reject draws h hok

theorem not_readCollision_append_noAccept {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ms ms' : List Move}
    {acc blk : List MachineEvent} (hnoRc : ¬ ReadCollision interpretation r S g ms acc)
    (hnoAcc : ∀ e ∈ blk, ∀ pt, e ≠ .accept pt)
    (hnoCol : ∀ m ∈ ms', ∀ pre e, ¬ MoveReadsCollidingMsg interpretation r S g pre e m) :
    ¬ ReadCollision interpretation r S g (ms ++ ms') (acc ++ blk) :=
  CREF.not_readCollision_append_noAccept hnoRc hnoAcc hnoCol

@[expose] def Clean (interpretation : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (who : List Participant) (ok : Nat → Bool) (g : Ghost)
    (ms : List Move) (τ₁ : List MachineEvent) : Prop :=
  ExplainsMoves interpretation r S who ok g ms τ₁ ∧ ¬ ReadCollision interpretation r S g ms τ₁

theorem matchedPrefix_length_eq {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost} {ms : List Move}
    {τ : List MachineEvent} (h : MatchedPrefix interpretation r S who g ms τ) :
    τ.length = (runVis r ms).length := h.2.2.2.2.2.length_eq

theorem matchedPrefix_callCount_eq {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost} {ms : List Move}
    {τ : List MachineEvent} (h : MatchedPrefix interpretation r S who g ms τ) :
    callCount (runVis r ms) = (callStarts τ).length :=
  CREF.callCount_eq_callStarts_length h.2.2.2.2.2

theorem matchedPrefix_snoc_hidden {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost} {ms : List Move} {m : Move}
    {τ : List MachineEvent} (hmp : MatchedPrefix interpretation r S who g ms τ)
    (hmok : MoveOK r m (runTraceMoves r ms))
    (hreach : (runTraceMoves r (ms ++ [m])).Reachable reachability)
    (hvis : m.vis (runTraceMoves r ms) = []) (hparty : m.party? = none)
    (hpath : m.prekeyPath? = none) (hload : m.stateLoad? = none) :
    MatchedPrefix interpretation r S who g (ms ++ [m]) τ := by
  obtain ⟨hns, hanc, hpeer, hcomp, hown⟩ := hmok
  refine CREF.matchedPrefix_snoc_hidden hmp
    ⟨hns, CREF.runTrace_snoc r ms m ▸ hreach, hanc, ?_, ?_, hpeer,
      fun _ _ _ hm => by rw [hload] at hm; cases hm⟩ hvis hparty hpath
  · cases m <;> simp_all [compromisesCurrentFrom]
  · cases m <;> simp_all [ownSaltsFrom]

theorem matchedPrefix_attackerSend {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost} {ms : List Move}
    {msg : DY.Bytes} {τ : List MachineEvent} (hmp : MatchedPrefix interpretation r S who g ms τ)
    (hreach : (runTraceMoves r (ms ++ [.attackerSend msg])).Reachable reachability) :
    MatchedPrefix interpretation r S who g (ms ++ [.attackerSend msg]) τ :=
  matchedPrefix_snoc_hidden hmp ⟨rfl, trivial, trivial, trivial, trivial⟩ hreach
    (CREF.vis_attackerSend_nil msg _) rfl rfl rfl

private theorem forall₂_append {α β : Type} {R : α → β → Prop} : ∀ {l₁ l₂ : List α} {m₁ m₂ : List β},
    List.Forall₂ R l₁ m₁ → List.Forall₂ R l₂ m₂ → List.Forall₂ R (l₁ ++ l₂) (m₁ ++ m₂)
  | _, _, _, _, .nil, h₂ => h₂
  | _, _, _, _, .cons hab h₁, h₂ => .cons hab (forall₂_append h₁ h₂)

theorem matchedPrefix_snoc_reject {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost} {ms : List Move}
    {acc : List MachineEvent} (b : HwBytes) (ds : List HwBytes)
    (hmp : MatchedPrefix interpretation r S who g ms acc)
    (hpath : PathFaithful interpretation r S g ms (acc ++ (.recv b :: ds.map .rng))) :
    MatchedPrefix interpretation r S who g (ms ++ [.reject (ds.map List.length)])
      (acc ++ (.recv b :: ds.map .rng)) := by
  have hF_blk : List.Forall₂ (EventMatchesEntry interpretation r S g) (.recv b :: ds.map .rng)
      (runMoves [.reject (ds.map List.length)] (runTraceMoves r ms)).2 := by
    simp only [runMoves, List.append_nil, Move.vis, reject_next, exposures, newIndices,
      Nat.sub_self, List.range'_zero, List.filterMap_nil]
    refine .cons ⟨rfl, trivial⟩
      (List.forall₂_iff_get.mpr ⟨by simp, fun i _ _ => by simp; exact ⟨rfl, rfl⟩⟩)
  refine ⟨hmp.1, CREF.modelRun_snoc_reject hmp.2.1 _, CREF.roleFaithful_snoc_none hmp.2.2.1 rfl,
    CREF.pathFaithful_snoc_none hpath rfl,
    CREF.readFaithful_append (matchedPrefix_length_eq hmp) hmp.2.2.2.2.1 fun ev hev hk => ?_,
    by rw [CREF.runVis_append]; exact forall₂_append hmp.2.2.2.2.2 hF_blk⟩
  have hv := (List.of_mem_zip hev).2
  simp only [runMoves, List.append_nil, Move.vis, reject_next, exposures, newIndices,
    Nat.sub_self, List.range'_zero, List.filterMap_nil, List.mem_cons] at hv
  rcases hv with heq | hv
  · rw [heq]; trivial
  · obtain ⟨_, _, heq⟩ := List.mem_map.mp hv; rw [← heq] at hk; cases hk

theorem clean_snoc_reject {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool} {g : Ghost}
    {ms : List Move} {acc : List MachineEvent} (b : HwBytes) (ds : List HwBytes)
    (hcl : Clean interpretation r S who ok g ms acc)
    (hpath : PathFaithful interpretation r S g ms (acc ++ (.recv b :: ds.map .rng)))
    (hok : ok (callStarts acc).length = false) :
    Clean interpretation r S who ok g (ms ++ [.reject (ds.map List.length)])
      (acc ++ (.recv b :: ds.map .rng)) := by
  refine ⟨⟨matchedPrefix_snoc_reject b ds hcl.1.1 hpath,
    CREF.outcomeFaithful_snoc_reject _ hcl.1.2 (by rwa [matchedPrefix_callCount_eq hcl.1.1])⟩,
    CREF.not_readCollision_append_noAccept hcl.2 (fun e he _ heq => ?_)
      (fun m hm _ _ hc => by rcases List.mem_singleton.mp hm with rfl; exact hc)⟩
  rcases List.mem_cons.mp he with rfl | he
  · cases heq
  · obtain ⟨_, _, h'⟩ := List.mem_map.mp he; rw [← h'] at heq; cases heq

end Symbolic.Swarm.Leaves.IC12Stage1MP

namespace Symbolic.Swarm.CREF

open DY DY.Libsignal DY.Libsignal.Composed DY.Libsignal.Composed.Refinement
open DY.Libsignal.HwEvents (MachineEvent)
open CryptoProofLib.Refinement (ExternInterpretation)

/-! ## List helpers -/

private theorem b5_mem_tail_append {α : Type} {l₁ l₂ : List α} {v : α} (h : v ∈ (l₁ ++ l₂).tail) :
    v ∈ l₁.tail ∨ v ∈ l₂ := by
  cases l₁ with
  | nil => exact Or.inr (List.mem_of_mem_tail h)
  | cons _ _ => simpa using h

private theorem b5_mem_tail_take {α : Type} {l : List α} {n : Nat} {v : α} (h : v ∈ (l.take n).tail) :
    v ∈ l.tail := by
  cases l with
  | nil => simp at h
  | cons _ _ =>
    cases n with
    | zero => simp at h
    | succ _ => exact List.mem_of_mem_take (by simpa using h)

theorem b5_mem_tail_of_getElem? {α : Type} {l : List α} {k : Nat} {b : α} (hk : 0 < k)
    (h : l[k]? = some b) : b ∈ l.tail := by
  cases l with
  | nil => simp at h
  | cons _ _ =>
    obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    exact List.mem_of_getElem? (by simpa using h)

theorem b5_getElem?_append_length {α : Type} (l₁ l₂ : List α) : (l₁ ++ l₂)[l₁.length]? = l₂.head? := by
  rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.head?_eq_getElem?]

theorem b5_forall₂_getElem? {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β} (h : List.Forall₂ R xs ys) :
    ∀ {i : Nat} {y : β}, ys[i]? = some y → ∃ x, xs[i]? = some x ∧ R x y := by
  induction h with
  | nil => intro _ _ hy; simp at hy
  | cons hxy _ ih =>
    intro i y hy
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hy; subst hy; exact ⟨_, rfl, hxy⟩
    | succ i => simpa using ih hy

theorem b5_forall₂_length {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) : xs.length = ys.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-! ## Entry kinds of a move -/

private theorem b5_exposures_kind {tr tr' : ExecTrace} {v : VisEntry} (h : v ∈ exposures tr tr') : v.kind = .leak := by
  simp only [exposures, List.mem_append, List.mem_filterMap] at h
  rcases h with ⟨j, _, hj⟩ | ⟨j, _, hj⟩
  · unfold pqExposureAt at hj; split at hj <;> (try simp only [Option.some.injEq] at hj; subst hj) <;> first | rfl | cases hj
  · unfold trExposureAt at hj; split at hj <;> (try simp only [Option.some.injEq] at hj; subst hj) <;> first | rfl | cases hj

/-- The setup's entries are all `leak`s (it has no own entries). -/
theorem b5_setup_vis_leak (r : ProtocolSetup) (tr : ExecTrace) : ∀ v ∈ r.setupMove.vis tr, v.kind = .leak :=
  fun _ hv => b5_exposures_kind hv

/-- `.recv` and `.pt` entries appear only as the first visible entry of a move. -/
theorem vis_tail_not_recv_pt (m : Move) (tr : ExecTrace) : ∀ v ∈ (m.vis tr).tail, v.kind ≠ .recv ∧ v.kind ≠ .pt := by
  have hexp : ∀ {tr' : ExecTrace} {v : VisEntry}, v ∈ exposures tr tr' → v.kind ≠ .recv ∧ v.kind ≠ .pt :=
    fun hv => by rw [b5_exposures_kind hv]; exact ⟨by decide, by decide⟩
  have hrec : ∀ {tr' : ExecTrace} {anc : Option Nat} {v : VisEntry},
      v ∈ ((receivedPlaintext tr tr').map fun m => (⟨.accept, [m], .single, anc⟩ : VisEntry)).toList →
      v.kind ≠ .recv ∧ v.kind ≠ .pt := fun {tr'} {anc} {v} hv => by
    rcases hp : receivedPlaintext tr tr' with _ | m
    · simp [hp] at hv
    · simp only [hp, Option.map_some, Option.toList_some, List.mem_singleton] at hv; subst hv; simp
  have hdec : ∀ {tr' : ExecTrace} {si i : Nat} {w : Bool} {v : VisEntry},
      v ∈ (decVis tr tr' si i w).tail → v.kind ≠ .recv ∧ v.kind ≠ .pt := fun {tr'} {si} {i} {w} {v} hv => by
    simp only [decVis] at hv
    rcases b5_mem_tail_append hv with hv | hv
    · rcases b5_mem_tail_append hv with hv | hv
      · rcases hm : tr.getMessageSentAt i with _ | b <;> simp [hm] at hv
      · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv; simp [rngEntry]
    · exact hrec hv
  have henc : ∀ {tr' : ExecTrace} {wrap : Option (Nat × Nat)} {ws : Bool} {v : VisEntry},
      v ∈ (encVis tr tr' wrap ws).tail → v.kind ≠ .recv ∧ v.kind ≠ .pt := fun {tr'} {wrap} {ws} {v} hv => by
    simp only [encVis] at hv
    rcases b5_mem_tail_append hv with hv | hv
    · rcases hnr : newRandoms tr tr' with _ | ⟨_, rest⟩
      · simp [hnr, encDraws] at hv
      · rw [hnr] at hv; obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv; simp [rngEntry]
    · cases ws with
      | false => simp at hv
      | true =>
        simp only [encSend, ite_true] at hv
        split at hv
        · split at hv <;> simp at hv <;> subst hv <;> simp
        · simp at hv
  intro v hv
  cases m with
  | aliceStart _ _ _ _ h shown =>
    rcases b5_mem_tail_append hv with hv | hv
    · have hv := b5_mem_tail_take hv
      simp only [aliceVis, List.tail_cons] at hv
      rcases hrs : (newRandoms tr _).map (·.1) with _ | ⟨ek, _ | ⟨e, rest⟩⟩ <;> rw [hrs] at hv
      · simp [aliceDraws] at hv
      · simp only [aliceDraws, List.mem_singleton] at hv; subst hv; simp [rngEntry]
      · simp only [aliceDraws, List.cons_append, List.mem_cons, List.mem_append, List.mem_map, kyberCoinEntries] at hv
        rcases hv with rfl | ⟨_, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp [rngEntry]
    · exact hexp hv
  | bobStart _ _ _ _ _ _ _ shown =>
    rcases b5_mem_tail_append hv with hv | hv
    · have hv := b5_mem_tail_take hv
      simp only [bobVis, List.cons_append, List.tail_cons, List.mem_append, List.mem_map] at hv
      rcases hv with ⟨_, _, rfl⟩ | hv
      · simp [rngEntry]
      · exact hrec hv
    · exact hexp hv
  | encrypt _ _ _ _ _ | encryptAbort _ _ | encryptFail _ _ _ =>
    exact (b5_mem_tail_append hv).elim henc hexp
  | decrypt _ _ _ _ _ _ | decryptSkipped _ _ _ _ _ _ _ =>
    exact (b5_mem_tail_append hv).elim hdec hexp
  | reject draws =>
    rcases b5_mem_tail_append hv with hv | hv
    · simp only [List.tail_cons, List.mem_map] at hv; obtain ⟨_, _, rfl⟩ := hv; simp
    · exact hexp hv
  | _ => exact hexp (List.mem_of_mem_tail hv)

/-! ## The generic split -/

/-- No cut admissible for `B` falls strictly inside the entry list `l`. -/
@[expose] def b5_NoCutMove (B : VisEntry → VisEntry → Prop) (l : List VisEntry) : Prop :=
  ∀ (k : Nat) (a b : VisEntry), 0 < k → l[k - 1]? = some a → l[k]? = some b → ¬ B a b

/-- No cut admissible for `B` falls strictly inside one move's entries, along the run. -/
@[expose] def b5_NoCutFrom (B : VisEntry → VisEntry → Prop) : List Move → ExecTrace → Prop
  | [], _ => True
  | m :: ms, tr => b5_NoCutMove B (m.vis tr) ∧ b5_NoCutFrom B ms (m.next tr)

theorem b5_noCutFrom_of_mem (B : VisEntry → VisEntry → Prop) :
    ∀ (L : List Move), (∀ m ∈ L, ∀ tr, b5_NoCutMove B (m.vis tr)) → ∀ tr, b5_NoCutFrom B L tr
  | [], _, _ => trivial
  | m :: L, h, tr =>
    ⟨h m List.mem_cons_self tr, b5_noCutFrom_of_mem B L (fun m' hm' => h m' (List.mem_cons_of_mem _ hm')) _⟩

/-- An admissible cut at position `n` of a run's visible entries occurs at a move boundary. -/
theorem b5_split_core (B : VisEntry → VisEntry → Prop) :
    ∀ (L : List Move) (tr : ExecTrace) (n : Nat), b5_NoCutFrom B L tr → n ≤ (runMoves L tr).2.length →
      (∀ a b, 0 < n → (runMoves L tr).2[n - 1]? = some a → (runMoves L tr).2[n]? = some b → B a b) →
      ∃ L₀ L₁, L = L₀ ++ L₁ ∧ (runMoves L₀ tr).2.length = n
  | [], _, n, _, hn, _ => ⟨[], [], rfl, by simp [runMoves] at hn ⊢; omega⟩
  | m :: L, tr, n, ⟨hnc1, hnc2⟩, hn, hcut => by
    have hV : (runMoves (m :: L) tr).2 = m.vis tr ++ (runMoves L (m.next tr)).2 := rfl
    rw [hV, List.length_append] at hn; rw [hV] at hcut
    by_cases ha : (m.vis tr).length ≤ n
    · obtain ⟨L₀, L₁, rfl, hlen⟩ := b5_split_core B L (m.next tr) (n - (m.vis tr).length) hnc2 (by omega)
        (fun a b hpos ha' hb' => hcut a b (by omega)
          (by rw [List.getElem?_append_right (by omega), show n - 1 - (m.vis tr).length = n - (m.vis tr).length - 1 by omega]; exact ha')
          (by rw [List.getElem?_append_right ha]; exact hb'))
      exact ⟨m :: L₀, L₁, rfl, by show (m.vis tr ++ (runMoves L₀ (m.next tr)).2).length = n; rw [List.length_append, hlen]; omega⟩
    · by_cases h0 : n = 0
      · subst h0; exact ⟨[], m :: L, rfl, rfl⟩
      · exfalso
        have hlt : n < (m.vis tr).length := by omega
        have ea := List.getElem?_eq_getElem (l := m.vis tr) (i := n - 1) (by omega)
        have eb := List.getElem?_eq_getElem (l := m.vis tr) (i := n) hlt
        exact hnc1 n _ _ (by omega) ea eb
          (hcut _ _ (by omega) ((List.getElem?_append_left (by omega)).trans ea) ((List.getElem?_append_left hlt).trans eb))

theorem modelRun_prefix_of_reachable {r : ProtocolSetup} {ms₀ δ : List Move}
    (h : ModelRun r (ms₀ ++ δ)) (_hr : (runTraceMoves r ms₀).Reachable reachability) :
    ModelRun r ms₀ := modelRun_prefix h

/-- If no `B`-cut falls strictly inside a move and the cut before `blk` satisfies `B`, the matched
run splits at a move boundary. -/
theorem matchedPrefix_split_of_noCut
    {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost} {ms : List Move}
    {acc blk : List MachineEvent} (B : VisEntry → VisEntry → Prop)
    (h : MatchedPrefix interpretation r S who g ms (acc ++ blk)) (hnc : b5_NoCutFrom B (r.setupMove :: ms) Trace.nil)
    (hcut : ∀ a b, 0 < acc.length → (runVis r ms)[acc.length - 1]? = some a →
      (runVis r ms)[acc.length]? = some b → B a b)
    (hnil : acc = [] → runVis r [] = [])
    (_hreach : ∀ ms₀ δ, ms = ms₀ ++ δ → (runTraceMoves r ms₀).Reachable reachability :=
      fun ms₀ δ he => by have hk := h.2.1.2.2.1.2.2 ms₀.length; rwa [he, List.take_left] at hk) :
    ∃ ms₀ δ, ms = ms₀ ++ δ ∧ MatchedPrefix interpretation r S who g ms₀ acc ∧
      List.Forall₂ (EventMatchesEntry interpretation r S g) blk (runMoves δ (runTraceMoves r ms₀)).2 := by
  obtain ⟨hc, hrun, hrole, hpath, hread, hfor⟩ := h
  obtain ⟨L₀, L₁, hL, hL₀⟩ := b5_split_core B (r.setupMove :: ms) Trace.nil acc.length hnc
    (by rw [show (runMoves (r.setupMove :: ms) Trace.nil).2 = runVis r ms from rfl, ← b5_forall₂_length hfor,
      List.length_append]; omega) hcut
  cases L₀ with
  | nil =>
    obtain rfl : acc = [] := List.eq_nil_of_length_eq_zero hL₀.symm
    have h0 := hnil rfl
    have hsplit := runVis_append r [] ms; rw [List.nil_append, h0, List.nil_append] at hsplit
    exact ⟨[], ms, rfl, ⟨hc, modelRun_prefix (ms₀ := []) (δ := ms) hrun, roleFaithful_nil r who,
      pathFaithful_nil interpretation r S g [], fun _ hev => by simp at hev, by rw [h0]; exact .nil⟩,
      by rwa [← hsplit]⟩
  | cons m L₀ =>
    simp only [List.cons_append, List.cons.injEq] at hL; obtain ⟨rfl, rfl⟩ := hL
    have hlen₀ : (runVis r L₀).length = acc.length := hL₀
    obtain ⟨h1, h2⟩ := eventsMatch_append_split hfor
    rw [hlen₀, List.take_left] at h1; rw [hlen₀, List.drop_left] at h2
    exact ⟨L₀, L₁, rfl, ⟨hc, modelRun_prefix hrun, roleFaithful_prefix hrole, pathFaithful_prefix hpath,
      readFaithful_prefix hlen₀.symm hread, h1⟩, h2⟩

/-! ## Call-boundary split forms -/

/-- A matched run on `acc ++ blk` splits at a move boundary when `blk` starts with a `.recv` or
`.pt` event (or is empty). -/
theorem matchedPrefix_split {interpretation : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost} {ms : List Move}
    {acc blk : List MachineEvent} (h : MatchedPrefix interpretation r S who g ms (acc ++ blk))
    (hblk : ∀ e ∈ blk.head?, eventKind e = .recv ∨ eventKind e = .pt)
    (hreach : ∀ ms₀ δ, ms = ms₀ ++ δ → (runTraceMoves r ms₀).Reachable reachability :=
      fun ms₀ δ he => by have hk := h.2.1.2.2.1.2.2 ms₀.length; rwa [he, List.take_left] at hk) :
    ∃ ms₀ δ, ms = ms₀ ++ δ ∧ MatchedPrefix interpretation r S who g ms₀ acc ∧
      List.Forall₂ (EventMatchesEntry interpretation r S g) blk (runMoves δ (runTraceMoves r ms₀)).2 := by
  have hfor := h.2.2.2.2.2
  refine matchedPrefix_split_of_noCut (fun _ b => b.kind = .recv ∨ b.kind = .pt) h
    (b5_noCutFrom_of_mem _ _ (fun m _ tr k _ b hk _ hb hB =>
      let ⟨h1, h2⟩ := vis_tail_not_recv_pt m tr b (b5_mem_tail_of_getElem? hk hb)
      hB.elim h1 h2) _)
    (fun _ _ _ _ hb => by
      obtain ⟨e, he, hk, -⟩ := b5_forall₂_getElem? hfor hb
      rw [b5_getElem?_append_length] at he
      exact hk ▸ hblk e (Option.mem_def.2 he))
    (fun hacc => by
      subst hacc
      cases hv : runVis r [] with
      | nil => rfl
      | cons x rest =>
        exfalso
        have hsplit := runVis_append r [] ms; rw [List.nil_append] at hsplit
        obtain ⟨e, he, hk, -⟩ := b5_forall₂_getElem? hfor
          (by rw [hsplit, hv, List.cons_append, List.getElem?_cons_zero] : (runVis r ms)[0]? = some x)
        have hxl : x.kind = .leak := b5_setup_vis_leak r _ x
          (by have : x ∈ runVis r [] := hv ▸ List.mem_cons_self; simpa [runVis, runMoves] using this)
        have := hblk e (Option.mem_def.2 ((b5_getElem?_append_length [] blk).symm.trans he))
        rw [hk, hxl] at this; simp at this) hreach

end Symbolic.Swarm.CREF
