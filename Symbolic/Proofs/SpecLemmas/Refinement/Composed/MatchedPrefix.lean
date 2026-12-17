/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredTraceExplanation -- proof-setup: allow-public-import
import Mathlib.Data.List.Forall2
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.ModelTraces
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.ProtocolEvent

/-!
# Composed Trace-Prefix Explanation Combinators

Prefix-cutting and single-step extension lemmas for `runMoves`, `ModelRun`, `RoleFaithful`,
`PathFaithful`, `ReadFaithful`, `OutcomeFaithful`, `ReadCollision`, `MatchedPrefix`,
`ExplainsMoves`, and `Clean`.
-/

public section

set_option autoImplicit false

namespace DY.Libsignal.Composed.Refinement

open DY DY.Comparse DY.Libsignal DY.Libsignal.Composed
open DY.Libsignal.PQXDH (PQXDHEvent)
open DY.Libsignal.TripleRatchet (TREvent)
open DY.Libsignal.HwEvents (MachineEvent)
open CryptoProofLib.Refinement (ExternInterpretation)

/-! ## Trace Execution and `MoveOK` Steppers -/

theorem runMoves_append : ∀ (ms₁ ms₂ : List Move) (tr : ExecTrace), runMoves (ms₁ ++ ms₂) tr =
      ((runMoves ms₂ (runMoves ms₁ tr).1).1,
       (runMoves ms₁ tr).2 ++ (runMoves ms₂ (runMoves ms₁ tr).1).2)
  | [], _, _ => by simp [runMoves]
  | m :: ms₁, ms₂, tr => by
    simp only [List.cons_append, runMoves, runMoves_append ms₁ ms₂ (m.next tr), List.append_assoc]

theorem runTrace_nil (r : ProtocolSetup) : runTraceMoves r [] = setupTrace r := rfl

theorem runTrace_append (r : ProtocolSetup) (ms₁ ms₂ : List Move) :
    runTraceMoves r (ms₁ ++ ms₂) = (runMoves ms₂ (runTraceMoves r ms₁)).1 := by
  unfold runTraceMoves
  change (runMoves ((r.setupMove :: ms₁) ++ ms₂) Trace.nil).1 = _
  rw [runMoves_append]

theorem runTrace_snoc (r : ProtocolSetup) (ms : List Move) (m : Move) :
    runTraceMoves r (ms ++ [m]) = m.next (runTraceMoves r ms) := by rw [runTrace_append]; rfl

theorem runVis_append (r : ProtocolSetup) (ms₁ ms₂ : List Move) :
    runVis r (ms₁ ++ ms₂) = runVis r ms₁ ++ (runMoves ms₂ (runTraceMoves r ms₁)).2 := by
  unfold runVis runTraceMoves
  change (runMoves ((r.setupMove :: ms₁) ++ ms₂) Trace.nil).2 = _
  rw [runMoves_append]

theorem runVis_snoc (r : ProtocolSetup) (ms : List Move) (m : Move) :
    runVis r (ms ++ [m]) = runVis r ms ++ m.vis (runTraceMoves r ms) := by
  rw [runVis_append]; simp [runMoves]

theorem runTrace_le_append (r : ProtocolSetup) (ms₁ ms₂ : List Move) :
    runTraceMoves r ms₁ ≤ runTraceMoves r (ms₁ ++ ms₂) := by
  rw [runTrace_append]; exact runMoves_le ms₂ _

theorem attackerKnows_append {r : ProtocolSetup} {ms : List Move} (ms' : List Move) {t : DY.Bytes}
    (hk : t.AttackerKnows (runTraceMoves r ms)) : t.AttackerKnows (runTraceMoves r (ms ++ ms')) :=
  Bytes.AttackerKnows_le _ _ _ (runTrace_le_append r ms ms') hk

/-- Pointwise single-move well-formedness side conditions on `tr` for `modelRun_snoc`. -/
@[expose] def MoveOK (r : ProtocolSetup) (m : Move) (tr : ExecTrace) : Prop :=
  m.isSetup = false ∧ m.LogsSessionCompletion tr ∧ m.MatchesSetupPeer r ∧
  (match m with
   | .exposeKey _ s _ | .exposeSpqr _ s => TripleRatchet.isCurrentSnapshot tr s = true
   | _ => True) ∧
  (match m with
   | .encrypt _ _ _ pqIdx _ => pqIdx = tr.length + 2
   | _ => True)

private theorem snoc_getElem?_last {α : Type} {ms : List α} {m x : α} {j : Nat}
    (h : (ms ++ [m])[j]? = some x) (hge : ms.length ≤ j) : j = ms.length ∧ x = m := by
  rw [List.getElem?_append_right hge] at h
  rcases h0 : j - ms.length with _ | _
  · rw [h0, List.getElem?_cons_zero, Option.some.injEq] at h; exact ⟨by omega, h.symm⟩
  · rw [h0] at h; simp at h

theorem modelRun_snoc {r : ProtocolSetup} {ms : List Move} {m : Move}
    (hrun : ModelRun r ms) (hm : MoveOK r m (runTraceMoves r ms))
    (hreach : (runTraceMoves r (ms ++ [m])).Reachable reachability)
    (hstate : ∀ (i : Nat) (mi : Move) (p : Participant) (k : Nat) (b : Bool),
      ms[i]? = some mi → mi.stateLoad? = some (p, k, true) →
      (mi.act.run (runTraceMoves r (ms.take i))).1.isSome = true →
      m.stateLoad? = some (p, k, b) → False) :
    ModelRun r (ms ++ [m]) := by
  obtain ⟨hsetup, hnosetup, ⟨_, hanc, hreach_all⟩, hcomp, hown, hpeer, hst⟩ := hrun
  obtain ⟨hms, hmanc, hmpeer, hmcomp, hmown⟩ := hm
  refine ⟨hsetup, fun x hx => (List.mem_append.mp hx).elim (hnosetup x)
      (fun h1 => by rcases List.mem_singleton.mp h1 with rfl; exact hms),
    ⟨hreach, (movesAnchored_append _ _ _).mpr ⟨hanc, hmanc, trivial⟩,
      runTrace_take_reach_snoc hreach_all hreach⟩,
    ?_, ?_, peerFaithful_snoc hpeer hmpeer, fun i j mi mj p k b hij hi hj hli hok hlj => ?_⟩
  · rw [compromisesCurrentFrom_append, Bool.and_eq_true]; refine ⟨hcomp, ?_⟩
    cases m <;> simp_all [compromisesCurrentFrom, setupTrace, setupMove_next_nil', runTraceMoves, runMoves]
  · rw [ownSaltsFrom_append, Bool.and_eq_true]; refine ⟨hown, ?_⟩
    cases m <;> simp_all [ownSaltsFrom, setupTrace, setupMove_next_nil', runTraceMoves, runMoves]
  · by_cases hj1 : j < ms.length
    · have hi1 := Nat.lt_trans hij hj1
      rw [List.getElem?_append_left hi1] at hi; rw [List.getElem?_append_left hj1] at hj
      rw [List.take_append_of_le_length (Nat.le_of_lt hi1)] at hok
      exact hst i j mi mj p k b hij hi hj hli hok hlj
    · obtain ⟨rfl, rfl⟩ := snoc_getElem?_last hj (Nat.le_of_not_lt hj1)
      rw [List.getElem?_append_left hij] at hi
      rw [List.take_append_of_le_length (Nat.le_of_lt hij)] at hok
      exact hstate i mi p k b hi hli hok hlj

@[scoped simp] theorem reject_next (draws : List Nat) (tr : ExecTrace) :
    (Move.reject draws).next tr = tr := by
  unfold Move.next Move.act; rw [Traceful.run_pure]

@[scoped simp] theorem attackerSend_next (msg : DY.Bytes) (tr : ExecTrace) :
    (Move.attackerSend msg).next tr = tr.append ({ msg := msg } : Network.ExecEntryT) := by
  unfold Move.next Move.act; dsimp only
  rw [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, Traceful.run_bind, Traceful.run_mk]
  dsimp only; rw [Traceful.run_pure]

theorem modelRun_snoc_reject {r : ProtocolSetup} {ms : List Move} (draws : List Nat)
    (hrun : ModelRun r ms) : ModelRun r (ms ++ [.reject draws]) :=
  modelRun_snoc hrun ⟨rfl, trivial, trivial, trivial, trivial⟩
    (by rw [runTrace_snoc, reject_next]; exact hrun.2.2.1.1) (fun _ _ _ _ _ _ _ _ hm => nomatch hm)

/-! ## Faithfulness Predicates -/

@[scoped simp] theorem callCount_nil : callCount [] = 0 := rfl
@[scoped simp] theorem callStarts_nil : callStarts [] = [] := rfl

theorem callCount_append (vs₁ vs₂ : List VisEntry) :
    callCount (vs₁ ++ vs₂) = callCount vs₁ + callCount vs₂ := by
  unfold callCount; rw [List.filter_append, List.length_append]

theorem callStarts_append (τ₁ τ₂ : List MachineEvent) :
    callStarts (τ₁ ++ τ₂) = callStarts τ₁ ++ callStarts τ₂ := by
  unfold callStarts; rw [List.filter_append]

theorem callCount_eq_callStarts_length {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {τ : List MachineEvent} {vs : List VisEntry}
    (h : List.Forall₂ (EventMatchesEntry interpretation r S g) τ vs) :
    callCount vs = (callStarts τ).length := by
  induction h with
  | nil => rfl
  | @cons _ _ _ _ hm _ ih =>
    unfold callCount callStarts at ih ⊢; simp only [List.filter_cons, hm.1]; split <;> simp [ih]

/-! ### `RoleFaithful` and `PathFaithful` -/

theorem roleFaithful_prefix {r : ProtocolSetup} {who : List Participant} {ms₁ ms₂ : List Move}
    (h : RoleFaithful r who (ms₁ ++ ms₂)) : RoleFaithful r who ms₁ := fun i m p hi hp => by
  have hlt := (List.getElem?_eq_some_iff.mp hi).1
  simpa [List.take_append_of_le_length (Nat.le_of_lt hlt)] using
    h i m p ((List.getElem?_append_left hlt).trans hi) hp

theorem roleFaithful_append {r : ProtocolSetup} {who : List Participant} {ms₁ ms₂ : List Move}
    (h₁ : RoleFaithful r who ms₁) (h₂ : ∀ j m p, ms₂[j]? = some m → m.party? = some p →
      who[callCount (runVis r (ms₁ ++ ms₂.take j))]? = some p) :
    RoleFaithful r who (ms₁ ++ ms₂) := fun i m p hi hp => by
  by_cases hlt : i < ms₁.length
  · rw [List.getElem?_append_left hlt] at hi
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)]; exact h₁ i m p hi hp
  · have hge := Nat.le_of_not_lt hlt
    rw [List.getElem?_append_right hge] at hi
    rw [List.take_append, List.take_of_length_le hge]; exact h₂ (i - ms₁.length) m p hi hp

theorem roleFaithful_snoc_none {r : ProtocolSetup} {who : List Participant} {ms : List Move}
    {m : Move} (h : RoleFaithful r who ms) (hm : m.party? = none) :
    RoleFaithful r who (ms ++ [m]) :=
  roleFaithful_append h fun j _ _ hj hp => by
    rcases j with _ | _ <;> simp at hj; subst hj; rw [hm] at hp; cases hp

theorem roleFaithful_snoc_party {r : ProtocolSetup} {who : List Participant} {ms : List Move}
    {m : Move} {p : Participant} (h : RoleFaithful r who ms) (hm : m.party? = some p)
    (hwho : who[callCount (runVis r ms)]? = some p) : RoleFaithful r who (ms ++ [m]) :=
  roleFaithful_append h fun j _ _ hj hq => by
    rcases j with _ | _ <;> simp at hj; subst hj; rw [hm, Option.some.injEq] at hq; subst hq; simpa using hwho

theorem pathFaithful_prefix {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms₁ ms₂ : List Move} {acc₁ acc₂ : List MachineEvent}
    (h : PathFaithful interpretation r S g (ms₁ ++ ms₂) (acc₁ ++ acc₂)) :
    PathFaithful interpretation r S g ms₁ acc₁ := fun i m promote b p hi hpath hcall hparse => by
  have hlt_i := (List.getElem?_eq_some_iff.mp hi).1
  have hlt_k := (List.getElem?_eq_some_iff.mp hcall).1
  have htake : (ms₁ ++ ms₂).take i = ms₁.take i := List.take_append_of_le_length (Nat.le_of_lt hlt_i)
  have hcall' : (callStarts (acc₁ ++ acc₂))[callCount (runVis r ((ms₁ ++ ms₂).take i))]? =
      some (.recv b) := by rw [htake, callStarts_append, List.getElem?_append_left hlt_k]; exact hcall
  simpa [htake] using h i m promote b p ((List.getElem?_append_left hlt_i).trans hi) hpath hcall' hparse

theorem pathFaithful_snoc_none {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms : List Move} {m : Move} {τ₁ : List MachineEvent}
    (h : PathFaithful interpretation r S g ms τ₁) (hm : m.prekeyPath? = none) :
    PathFaithful interpretation r S g (ms ++ [m]) τ₁ :=
  fun i m' promote b p hi hpath hcall hparse => by
  by_cases hlt : i < ms.length
  · rw [List.getElem?_append_left hlt] at hi
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hcall ⊢
    exact h i m' promote b p hi hpath hcall hparse
  · obtain ⟨_, rfl⟩ := snoc_getElem?_last hi (Nat.le_of_not_lt hlt); rw [hm] at hpath; cases hpath

/-! ### `ReadFaithful`, `OutcomeFaithful`, and `ReadCollision` -/

/-- Pointwise `.recv` entry read-representation predicate parameterized by `(R, P)`. -/
@[expose] def ReadOKWith (R : HwBytes → Set DY.Bytes) (P : HwBytes → Set PreKeyRep)
    (e : MachineEvent) (v : VisEntry) : Prop :=
  match v.layout, v.terms, eventBytes e with
  | .whisper, [t], _ :: body => t ∈ R body
  | .preKeyInner _, [t], b => ∀ p, parsePreKeyWire b = some p → t ∈ R p.message
  | .preKeyRecv, ek :: ct :: msg :: _, b => ⟨ek, ct, msg⟩ ∈ P b
  | _, _, _ => True

theorem ReadOKWith.mono {R R' : HwBytes → Set DY.Bytes} {P P' : HwBytes → Set PreKeyRep}
    (hR : ∀ b, R b ⊆ R' b) (hP : ∀ b, P b ⊆ P' b) {e : MachineEvent} {v : VisEntry}
    (h : ReadOKWith R P e v) : ReadOKWith R' P' e v := by
  revert h; unfold ReadOKWith
  generalize v.layout = l; generalize v.terms = ts; generalize eventBytes e = b
  cases l <;> try exact id
  case whisper =>
    rcases ts with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> try exact id
    rcases b with _ | ⟨_, _⟩; · exact id
    · exact fun h => hR _ h
  case preKeyInner =>
    rcases ts with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> try exact id
    exact fun h p hp => hR _ (h p hp)
  case preKeyRecv =>
    rcases ts with _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩ <;> try exact id
    exact fun h => hP _ h

theorem recvRepresentations_append_subset (interpretation : ExternInterpretation)
    (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost) (ms ms' : List Move) (b : HwBytes) :
    recvRepresentations interpretation r S g ms b ⊆
      recvRepresentations interpretation r S g (ms ++ ms') b :=
  fun _ ⟨hk, hrest⟩ => ⟨attackerKnows_append ms' hk, hrest⟩

theorem preKeyRepresentations_append_subset (interpretation : ExternInterpretation)
    (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost) (ms ms' : List Move) (b : HwBytes) :
    preKeyRepresentations interpretation r S g ms b ⊆
      preKeyRepresentations interpretation r S g (ms ++ ms') b :=
  fun _ ⟨h1, h2, h3, hrest⟩ =>
    ⟨attackerKnows_append ms' h1, attackerKnows_append ms' h2, attackerKnows_append ms' h3, hrest⟩

theorem readFaithful_append {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms ms' : List Move} {acc blk : List MachineEvent}
    (hlen : acc.length = (runVis r ms).length) (h : ReadFaithful interpretation r S g ms acc)
    (hblk : ∀ ev ∈ blk.zip (runMoves ms' (runTraceMoves r ms)).2, ev.2.kind = .recv →
      ReadOKWith (recvRepresentations interpretation r S g (ms ++ ms'))
        (preKeyRepresentations interpretation r S g (ms ++ ms')) ev.1 ev.2) :
    ReadFaithful interpretation r S g (ms ++ ms') (acc ++ blk) := fun ev hev hk => by
  rw [runVis_append, List.zip_append hlen] at hev
  exact (List.mem_append.mp hev).elim
    (fun h1 => ReadOKWith.mono (recvRepresentations_append_subset interpretation r S g ms ms')
      (preKeyRepresentations_append_subset interpretation r S g ms ms') (h ev h1 hk))
    (fun h2 => hblk ev h2 hk)

/-- Restricts `ReadFaithful` from `(ms₁ ++ ms₂, acc₁ ++ acc₂)` to `(ms₁, acc₁)`. -/
theorem readFaithful_prefix {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms₁ ms₂ : List Move} {acc₁ acc₂ : List MachineEvent}
    (hlen : acc₁.length = (runVis r ms₁).length)
    (h : ReadFaithful interpretation r S g (ms₁ ++ ms₂) (acc₁ ++ acc₂)) :
    ReadFaithful interpretation r S g ms₁ acc₁ := fun ev hev hk => by
  have hknown := runVis_known (List.of_mem_zip hev).2 (Or.inr (Or.inl hk))
  have hok := h ev (by rw [runVis_append, List.zip_append hlen]; exact List.mem_append_left _ hev) hk
  revert hok hknown
  generalize ev.2.layout = l; generalize ev.2.terms = ts; generalize eventBytes ev.1 = b
  intro hknown hok; cases l <;> try trivial
  case whisper =>
    rcases ts with _ | ⟨t, _ | ⟨_, _⟩⟩ <;> try trivial
    rcases b with _ | ⟨_, _⟩; · trivial
    · exact ⟨hknown t List.mem_cons_self, hok.2⟩
  case preKeyInner =>
    rcases ts with _ | ⟨t, _ | ⟨_, _⟩⟩ <;> try trivial
    exact fun p hp => ⟨hknown t List.mem_cons_self, (hok p hp).2⟩
  case preKeyRecv =>
    rcases ts with _ | ⟨ek, _ | ⟨ct, _ | ⟨msg, _⟩⟩⟩ <;> try trivial
    exact ⟨hknown ek List.mem_cons_self, hknown ct (List.mem_cons_of_mem _ List.mem_cons_self),
      hknown msg (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)), hok.2.2.2⟩

theorem outcomeFaithful_append {r : ProtocolSetup} {ok : Nat → Bool} {ms₁ ms₂ : List Move}
    (h₁ : OutcomeFaithful r ok ms₁) (h₂ : ∀ j m, ms₂[j]? = some m →
      let k := callCount (runVis r (ms₁ ++ ms₂.take j))
      (∀ ds, m = .reject ds → ok k = false) ∧
      ((eventIdx isAliceDone (runTraceMoves r (ms₁ ++ ms₂.take j))
        (m.next (runTraceMoves r (ms₁ ++ ms₂.take j)))).isSome → ok k = true)) :
    OutcomeFaithful r ok (ms₁ ++ ms₂) := fun i m hi => by
  by_cases hlt : i < ms₁.length
  · rw [List.getElem?_append_left hlt] at hi
    simpa [List.take_append_of_le_length (Nat.le_of_lt hlt)] using h₁ i m hi
  · have hge := Nat.le_of_not_lt hlt
    rw [List.getElem?_append_right hge] at hi
    simpa [List.take_append, List.take_of_length_le hge] using h₂ (i - ms₁.length) m hi

theorem outcomeFaithful_snoc_neutral {r : ProtocolSetup} {ok : Nat → Bool} {ms : List Move}
    {m : Move} (h : OutcomeFaithful r ok ms) (hnotRej : ∀ ds, m ≠ .reject ds)
    (hnoDone : eventIdx isAliceDone (runTraceMoves r ms) (m.next (runTraceMoves r ms)) = none) :
    OutcomeFaithful r ok (ms ++ [m]) :=
  outcomeFaithful_append h fun j _ hj => by
    rcases j with _ | _ <;> simp at hj; subst hj; simp only [List.take_zero, List.append_nil]
    exact ⟨fun ds hrej => absurd hrej (hnotRej ds), fun hs => by rw [hnoDone] at hs; cases hs⟩

theorem outcomeFaithful_snoc_reject {r : ProtocolSetup} {ok : Nat → Bool} {ms : List Move}
    (draws : List Nat) (h : OutcomeFaithful r ok ms) (hok : ok (callCount (runVis r ms)) = false) :
    OutcomeFaithful r ok (ms ++ [.reject draws]) :=
  outcomeFaithful_append h fun j _ hj => by
    rcases j with _ | _ <;> simp at hj; subst hj; simp only [List.take_zero, List.append_nil]
    exact ⟨fun _ _ => hok, fun hs => by simp [reject_next, eventIdx, newIndices] at hs⟩

private theorem mp_append_split_of_mem_not_mem {α : Type} :
    ∀ {acc blk τ₁ : List α} {e x : α} {τ₂ : List α},
      acc ++ blk = τ₁ ++ e :: τ₂ → x ∈ τ₂ → x ∉ blk → ∃ τ₂₀, acc = τ₁ ++ e :: τ₂₀ ∧ τ₂ = τ₂₀ ++ blk
  | [], _, _, _, _, _, h, hx, hnb => by
    rw [List.nil_append] at h; subst h
    exact absurd (List.mem_append_right _ (List.mem_cons_of_mem _ hx)) hnb
  | _ :: acc', _, [], _, _, _, h, _, _ => by
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
    exact ⟨acc', by rw [h.1]; rfl, h.2.symm⟩
  | _ :: _, _, _ :: _, _, _, _, h, hx, hnb => by
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨τ₂₀, hacc', hτ₂⟩ := mp_append_split_of_mem_not_mem h.2 hx hnb
    exact ⟨τ₂₀, by rw [h.1, hacc']; rfl, hτ₂⟩

theorem not_readCollision_append_noAccept {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ms ms' : List Move} {acc blk : List MachineEvent}
    (hnoRc : ¬ ReadCollision interpretation r S g ms acc) (hnoAcc : ∀ e ∈ blk, ∀ pt, e ≠ .accept pt)
    (hnoCol : ∀ m ∈ ms', ∀ pre e, ¬ MoveReadsCollidingMsg interpretation r S g pre e m) :
    ¬ ReadCollision interpretation r S g (ms ++ ms') (acc ++ blk) := by
  rintro ⟨i, τ₁, e, τ₂, m, hsplit, hmi, hF₁, ⟨pt, hpt⟩, hcol⟩
  by_cases hlt : i < ms.length
  · rw [List.getElem?_append_left hlt] at hmi
    rw [List.take_append_of_le_length (Nat.le_of_lt hlt)] at hF₁ hcol
    have hmem_τ₂ := (List.mem_filter.mp (List.mem_of_head? hpt)).1
    obtain ⟨τ₂₀, hacc_eq, hτ₂_eq⟩ :=
      mp_append_split_of_mem_not_mem hsplit hmem_τ₂ (fun hb => hnoAcc _ hb pt rfl)
    rw [hτ₂_eq, List.filter_append] at hpt
    have hpt₀ : (τ₂₀.filter fun ev => eventKind ev != .rng).head? = some (.accept pt) := by
      rcases hf : τ₂₀.filter (fun ev => eventKind ev != .rng) with _ | _
      · rw [hf, List.nil_append] at hpt
        exact absurd rfl (hnoAcc _ (List.mem_filter.mp (List.mem_of_head? hpt)).1 pt)
      · rw [hf, List.cons_append] at hpt; exact hpt
    exact hnoRc ⟨i, τ₁, e, τ₂₀, m, hacc_eq, hmi, hF₁, ⟨pt, hpt₀⟩, hcol⟩
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hmi
    exact hnoCol m (List.mem_of_getElem? hmi) _ e hcol

/-! ## `MatchedPrefix`, `ExplainsMoves`, and `Clean` Combinators -/

/-- Collision-free trace explanation: `ExplainsMoves` together with `¬ ReadCollision`. -/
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
    callCount (runVis r ms) = (callStarts τ).length := callCount_eq_callStarts_length h.2.2.2.2.2

private theorem mp_forall₂_append {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ l₂ : List α} {r₁ r₂ : List β},
      List.Forall₂ R l₁ r₁ → List.Forall₂ R l₂ r₂ → List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂)
  | _, _, _, _, .nil, h₂ => h₂
  | _, _, _, _, .cons h hr, h₂ => .cons h (mp_forall₂_append hr h₂)

private theorem mp_forall₂_append_split {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ l₂ : List α} {r₁ r₂ : List β}, l₁.length = r₁.length →
      List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) → List.Forall₂ R l₁ r₁ ∧ List.Forall₂ R l₂ r₂
  | [], _, [], _, _, h => ⟨.nil, h⟩
  | _ :: _, _, _ :: _, _, hlen, .cons hab h =>
    let ⟨h₁, h₂⟩ := mp_forall₂_append_split (Nat.succ.inj hlen) h
    ⟨.cons hab h₁, h₂⟩

/-- Restricts `MatchedPrefix` on `(ms₁ ++ ms₂, τ₁ ++ τ₂)` to `(ms₁, τ₁)` and yields the suffix
`Forall₂` alignment. -/
theorem matchedPrefix_prefix {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost} {ms₁ ms₂ : List Move}
    {τ₁ τ₂ : List MachineEvent} (hlen : τ₁.length = (runVis r ms₁).length)
    (h : MatchedPrefix interpretation r S who g (ms₁ ++ ms₂) (τ₁ ++ τ₂)) :
    MatchedPrefix interpretation r S who g ms₁ τ₁ ∧
      List.Forall₂ (EventMatchesEntry interpretation r S g) τ₂
        (runMoves ms₂ (runTraceMoves r ms₁)).2 := by
  obtain ⟨hcompat, hrun, hrole, hpath, hread, hF⟩ := h
  rw [runVis_append] at hF
  obtain ⟨hF₁, hF₂⟩ := mp_forall₂_append_split hlen hF
  exact ⟨⟨hcompat, modelRun_prefix hrun, roleFaithful_prefix hrole,
    pathFaithful_prefix hpath, readFaithful_prefix hlen hread, hF₁⟩, hF₂⟩

theorem clean_prefix {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool} {g : Ghost}
    {ms₁ ms₂ : List Move} {τ₁ τ₂ : List MachineEvent} (hlen : τ₁.length = (runVis r ms₁).length)
    (h : Clean interpretation r S who ok g (ms₁ ++ ms₂) (τ₁ ++ τ₂)) :
    Clean interpretation r S who ok g ms₁ τ₁ :=
  ⟨⟨(matchedPrefix_prefix hlen h.1.1).1, fun i m hi => by
      have hlt := (List.getElem?_eq_some_iff.mp hi).1
      simpa [List.take_append_of_le_length (Nat.le_of_lt hlt)] using
        h.1.2 i m ((List.getElem?_append_left hlt).trans hi)⟩,
   fun ⟨i, τa, e, τb, m, hsp, hmi, hF₁, ⟨pt, hpt⟩, hcol⟩ => by
     have hlt := (List.getElem?_eq_some_iff.mp hmi).1
     have htake : (ms₁ ++ ms₂).take i = ms₁.take i :=
       List.take_append_of_le_length (Nat.le_of_lt hlt)
     refine h.2 ⟨i, τa, e, τb ++ τ₂, m, by rw [hsp]; simp [List.append_assoc],
       (List.getElem?_append_left hlt).trans hmi, htake ▸ hF₁, ⟨pt, ?_⟩, htake ▸ hcol⟩
     rw [List.filter_append]
     cases hf : τb.filter (fun ev => eventKind ev != .rng) <;> rw [hf] at hpt <;> simp at hpt ⊢
     exact hpt⟩

theorem matchedPrefix_append {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost} {ms ms' : List Move}
    {acc blk : List MachineEvent} (hmp : MatchedPrefix interpretation r S who g ms acc)
    (hrun : ModelRun r (ms ++ ms')) (hrole : RoleFaithful r who (ms ++ ms'))
    (hpath : PathFaithful interpretation r S g (ms ++ ms') (acc ++ blk))
    (hread_blk : ∀ ev ∈ blk.zip (runMoves ms' (runTraceMoves r ms)).2, ev.2.kind = .recv →
      ReadOKWith (recvRepresentations interpretation r S g (ms ++ ms'))
        (preKeyRepresentations interpretation r S g (ms ++ ms')) ev.1 ev.2)
    (hF_blk : List.Forall₂ (EventMatchesEntry interpretation r S g) blk
      (runMoves ms' (runTraceMoves r ms)).2) :
    MatchedPrefix interpretation r S who g (ms ++ ms') (acc ++ blk) :=
  ⟨hmp.1, hrun, hrole, hpath, readFaithful_append (matchedPrefix_length_eq hmp) hmp.2.2.2.2.1
    hread_blk, by rw [runVis_append]; exact mp_forall₂_append hmp.2.2.2.2.2 hF_blk⟩

theorem matchedPrefix_snoc_hidden {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost} {ms : List Move} {m : Move}
    {τ : List MachineEvent} (hmp : MatchedPrefix interpretation r S who g ms τ)
    (hmok : MoveOK r m (runTraceMoves r ms))
    (hreach : (runTraceMoves r (ms ++ [m])).Reachable reachability)
    (hvis : m.vis (runTraceMoves r ms) = []) (hparty : m.party? = none)
    (hpath : m.prekeyPath? = none) (hload : m.stateLoad? = none) :
    MatchedPrefix interpretation r S who g (ms ++ [m]) τ := by
  have hrun' := modelRun_snoc hmp.2.1 hmok hreach
    (fun _ _ _ _ _ _ _ _ hl => by rw [hload] at hl; cases hl)
  simpa using matchedPrefix_append (blk := []) hmp hrun' (roleFaithful_snoc_none hmp.2.2.1 hparty)
    (by simpa using pathFaithful_snoc_none hmp.2.2.2.1 hpath) (by simp) (by simp [runMoves, hvis])

private theorem mp_attackerSend_newIndices (msg : DY.Bytes) (tr : ExecTrace) :
    newIndices tr ((Move.attackerSend msg).next tr) = [tr.length] := by
  simp [attackerSend_next, newIndices, DY.Trace.append_eq_1, DY.Trace.length_eq_2]

private theorem mp_attackerSend_at?_none {E : Type} [DY.TraceEntryHas E ExecTrace.Entry]
    (msg : DY.Bytes) (tr : ExecTrace)
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj ({ msg := msg } : Network.ExecEntryT) :
      ExecTrace.Entry) : Option E) = none) :
    ((tr.append ({ msg := msg } : Network.ExecEntryT)).at? tr.length : Option E) = none := by
  have hlt : tr.length < (tr.append ({ msg := msg } : Network.ExecEntryT)).length := by
    simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega
  simp only [DY.Trace.at?, hlt, ↓reduceDIte]
  simp only [DY.Trace.append_eq_1, DY.Trace.at_eq_2, ↓reduceDIte]; exact hnone

theorem matchedPrefix_attackerSend {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost} {ms : List Move}
    {msg : DY.Bytes} {τ : List MachineEvent} (hmp : MatchedPrefix interpretation r S who g ms τ)
    (hreach : (runTraceMoves r (ms ++ [.attackerSend msg])).Reachable reachability) :
    MatchedPrefix interpretation r S who g (ms ++ [.attackerSend msg]) τ :=
  matchedPrefix_snoc_hidden hmp ⟨rfl, trivial, trivial, trivial, trivial⟩ hreach (by
    unfold Move.vis; dsimp only [List.nil_append]; unfold exposures
    rw [mp_attackerSend_newIndices, attackerSend_next]
    simp [pqExposureAt, trExposureAt, DY.Trace.getEventAt_eq_1,
      mp_attackerSend_at?_none (E := ProtocolEvent.ExecEntryT PQXDHEvent) _ _ rfl,
      mp_attackerSend_at?_none (E := ProtocolEvent.ExecEntryT TREvent) _ _ rfl]) rfl rfl rfl

theorem explains_attackerSend {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool} {g : Ghost}
    {ms : List Move} {msg : DY.Bytes} {τ : List MachineEvent}
    (hex : ExplainsMoves interpretation r S who ok g ms τ)
    (hreach : (runTraceMoves r (ms ++ [.attackerSend msg])).Reachable reachability) :
    ExplainsMoves interpretation r S who ok g (ms ++ [.attackerSend msg]) τ :=
  ⟨matchedPrefix_attackerSend hex.1 hreach, outcomeFaithful_snoc_neutral hex.2 (fun _ h => nomatch h)
    (by unfold eventIdx; rw [mp_attackerSend_newIndices, attackerSend_next]
        simp [DY.Trace.getEventAt_eq_1,
          mp_attackerSend_at?_none (E := ProtocolEvent.ExecEntryT PQXDHEvent) _ _ rfl])⟩

theorem clean_attackerSend {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool} {g : Ghost}
    {ms : List Move} {msg : DY.Bytes} {τ : List MachineEvent}
    (hcl : Clean interpretation r S who ok g ms τ)
    (hreach : (runTraceMoves r (ms ++ [.attackerSend msg])).Reachable reachability) :
    Clean interpretation r S who ok g (ms ++ [.attackerSend msg]) τ :=
  ⟨explains_attackerSend hcl.1 hreach, by
    simpa using not_readCollision_append_noAccept (ms' := [.attackerSend msg]) (blk := []) hcl.2
      (fun _ he => nomatch he) (fun m hm _ _ hc => by rcases List.mem_singleton.mp hm with rfl; exact hc)⟩

theorem matchedPrefix_snoc_reject {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {g : Ghost} {ms : List Move}
    {acc : List MachineEvent} (b : HwBytes) (ds : List HwBytes)
    (hmp : MatchedPrefix interpretation r S who g ms acc)
    (hpath : PathFaithful interpretation r S g ms (acc ++ (.recv b :: ds.map .rng))) :
    MatchedPrefix interpretation r S who g
      (ms ++ [.reject (ds.map List.length)]) (acc ++ (.recv b :: ds.map .rng)) := by
  have hrng : ∀ l : List HwBytes, List.Forall₂ (EventMatchesEntry interpretation r S g) (l.map .rng)
      ((l.map List.length).map fun n => ⟨.rng, [], .fresh n, none⟩) := by
    intro l; induction l with | nil => exact .nil | cons _ _ ih => exact .cons ⟨rfl, rfl⟩ ih
  have hF_blk : List.Forall₂ (EventMatchesEntry interpretation r S g) (.recv b :: ds.map .rng)
      (runMoves [.reject (ds.map List.length)] (runTraceMoves r ms)).2 := by
    simp only [runMoves, List.append_nil, Move.vis, reject_next, exposures, newIndices,
      Nat.sub_self, List.range'_zero, List.filterMap_nil]
    exact .cons ⟨rfl, trivial⟩ (hrng ds)
  exact matchedPrefix_append hmp (modelRun_snoc_reject _ hmp.2.1)
    (roleFaithful_snoc_none hmp.2.2.1 rfl) (pathFaithful_snoc_none hpath rfl) (fun ev hev hk => by
      simp only [runMoves, List.append_nil] at hev
      have hv := (List.of_mem_zip hev).2
      simp only [Move.vis, reject_next, exposures, newIndices, Nat.sub_self, List.range'_zero,
        List.filterMap_nil, List.append_nil, List.mem_cons] at hv
      rcases hv with heq | hv
      · rw [heq]; trivial
      · obtain ⟨_, _, heq⟩ := List.mem_map.mp hv; rw [← heq] at hk; cases hk) hF_blk

theorem explains_snoc_reject {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool} {g : Ghost}
    {ms : List Move} {acc : List MachineEvent} (b : HwBytes) (ds : List HwBytes)
    (hex : ExplainsMoves interpretation r S who ok g ms acc)
    (hpath : PathFaithful interpretation r S g ms (acc ++ (.recv b :: ds.map .rng)))
    (hok : ok (callStarts acc).length = false) :
    ExplainsMoves interpretation r S who ok g
      (ms ++ [.reject (ds.map List.length)]) (acc ++ (.recv b :: ds.map .rng)) :=
  ⟨matchedPrefix_snoc_reject b ds hex.1 hpath,
    outcomeFaithful_snoc_reject _ hex.2 (by rwa [matchedPrefix_callCount_eq hex.1])⟩

theorem clean_snoc_reject {interpretation : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {who : List Participant} {ok : Nat → Bool} {g : Ghost}
    {ms : List Move} {acc : List MachineEvent} (b : HwBytes) (ds : List HwBytes)
    (hcl : Clean interpretation r S who ok g ms acc)
    (hpath : PathFaithful interpretation r S g ms (acc ++ (.recv b :: ds.map .rng)))
    (hok : ok (callStarts acc).length = false) :
    Clean interpretation r S who ok g
      (ms ++ [.reject (ds.map List.length)]) (acc ++ (.recv b :: ds.map .rng)) := by
  refine ⟨explains_snoc_reject b ds hcl.1 hpath hok, not_readCollision_append_noAccept hcl.2
    (fun e he _ heq => ?_)
    (fun m hm _ _ hc => by rcases List.mem_singleton.mp hm with rfl; exact hc)⟩
  rcases List.mem_cons.mp he with rfl | he
  · cases heq
  · obtain ⟨_, _, h'⟩ := List.mem_map.mp he; rw [← h'] at heq; cases heq

end DY.Libsignal.Composed.Refinement
