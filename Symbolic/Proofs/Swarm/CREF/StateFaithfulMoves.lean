/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredModelTraces -- proof-setup: allow-public-import
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Actions.ProtocolEvent
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.SharedLowHelpers
import Symbolic.Proofs.Swarm.SharedTactics
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad

/-!
# Current-Snapshot Preservation of `StateFaithful` and `StepsStateFaithful`

Proves `not_isCurrentSnapshot_of_stateLoad_true_ok`, `stateFaithful_snoc_of_isCurrentSnapshot`,
and `stepsStateFaithful_snoc_of_isCurrentSnapshot_gen`: appending a move or step whose loaded
session snapshot (if any) satisfies `isCurrentSnapshot` preserves `StateFaithful` /
`StepsStateFaithful`, because every successful state-storing action appends a child snapshot for
the same participant and initiator flag and therefore invalidates `isCurrentSnapshot` at the
parent index.
-/

public section

set_option autoImplicit false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF

open DY.Libsignal.TripleRatchet (messageDecrypt_eq_inline)

cref_open

open DY
open TripleRatchet (TREvent TRState)
open Symbolic.Proofs.Swarm.SharedLowHelpers (TRStEntry StoresChildOf at?_le_some
  run_bind_some_decomp storesChildOf_bind_right storesChildOf_bind_left
  storesChildOf_logMessageKeyAndStore ensureReceiverChain_initiator_eq getLocalState_some_at?)

private theorem sf_runMoves_le (ms : List Move) (tr : ExecTrace) : tr ≤ (runMoves ms tr).1 := by
  induction ms generalizing tr with
  | nil => exact Trace.le_refl tr
  | cons m ms ih => exact Trace.le_trans _ _ _ (m.act.run tr).2.property (ih (m.next tr))

private theorem sf_runMoves_append_fst (ms₁ ms₂ : List Move) (tr : ExecTrace) :
    (runMoves (ms₁ ++ ms₂) tr).1 = (runMoves ms₂ (runMoves ms₁ tr).1).1 := by
  induction ms₁ generalizing tr with
  | nil => rfl
  | cons m ms₁ ih => exact ih (m.next tr)

private theorem sf_split_getElem? {α : Type} {xs : List α} {i : Nat} {x : α} (h : xs[i]? = some x) :
    xs = xs.take i ++ x :: xs.drop (i + 1) := by
  obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp h
  conv_lhs => rw [← List.take_append_drop i xs, List.drop_eq_getElem_cons hi, hget]

private theorem sf_bind_pure_unit {α : Type} (x : Traceful α) (tr : ExecTrace) :
    ((x >>= fun _ => (pure () : Traceful Unit)).run tr).2.val = (x.run tr).2.val ∧
    ((x >>= fun _ => (pure () : Traceful Unit)).run tr).1.isSome = (x.run tr).1.isSome := by
  rw [Traceful.run_bind]
  rcases x.run tr with ⟨_ | _, _⟩
  · exact ⟨rfl, rfl⟩
  · dsimp only; rw [Traceful.run_pure]; exact ⟨rfl, rfl⟩

private theorem sf_stores_apply {α : Type} {me : Participant} {b : Bool} {x : Traceful α} {tr : ExecTrace}
    (hok : (x.run tr).1.isSome = true) (h : StoresChildOf me b x) :
    ∃ j : Nat, tr.length ≤ j ∧ j < (x.run tr).2.val.length ∧ ∃ st' : TRState, st'.initiator = b ∧
      ((x.run tr).2.val.at? j : Option TRStEntry) = some ⟨⟨me, st'⟩⟩ :=
  h tr hok

private theorem sf_stores_failure {α : Type} (me : Participant) (b : Bool) :
    StoresChildOf me b (failure : Traceful α) := fun _ h => by
  rw [Traceful.run_failure] at h; cases h

/-- Once `mi` loads snapshot `k` with `stateLoad? = some (p, k, true)` and succeeds on `tr₀`,
snapshot `k` is not current on any trace extending `mi.next tr₀`. -/
theorem not_isCurrentSnapshot_of_stateLoad_true_ok {mi : Move} {p : Participant}
    {k : Nat} {tr₀ tr₁ : ExecTrace} (hmi : mi.stateLoad? = some (p, k, true))
    (hok : (mi.act.run tr₀).1.isSome = true) (hle : mi.next tr₀ ≤ tr₁) :
    TripleRatchet.isCurrentSnapshot tr₁ k = false := by
  suffices h : ∃ (st₀ : TRState) (j : Nat) (st' : TRState), (tr₀.at? k : Option TRStEntry) = some ⟨⟨p, st₀⟩⟩ ∧
      tr₀.length ≤ j ∧ j < (mi.next tr₀).length ∧ st'.initiator = st₀.initiator ∧
      ((mi.next tr₀).at? j : Option TRStEntry) = some ⟨⟨p, st'⟩⟩ by
    obtain ⟨st₀, j, st', hat_k₀, hj_ge, hj_lt₀, hinit, hat_j₀⟩ := h
    have hk_lt₀ : k < tr₀.length := by
      have hk := Trace.at?_eq_some_implies_length_le (EntryT := TRStEntry) tr₀ k; rwa [hat_k₀] at hk
    have hat_k₁ : (tr₁.at? k : Option TRStEntry) = some ⟨⟨p, st₀⟩⟩ :=
      at?_le_some (Trace.le_trans _ _ _ (mi.act.run tr₀).2.property hle) hat_k₀
    have hat_j₁ : (tr₁.at? j : Option TRStEntry) = some ⟨⟨p, st'⟩⟩ := at?_le_some hle hat_j₀
    have hj_lt₁ : j < tr₁.length := Nat.lt_of_lt_of_le hj_lt₀ (Trace.length_le _ _ hle)
    sym_zeta_simp [DY.Libsignal.TripleRatchet.isCurrentSnapshot_eq_at?]
    rw [hat_k₁]; dsimp only; rw [Bool.eq_false_iff]; intro hall
    have hj_ok := List.all_eq_true.mp hall j (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
    rw [hat_j₁] at hj_ok; simp [hinit] at hj_ok
  cases mi with
  | encrypt me stateIdx coinsLen pqIdx wrap =>
    simp only [Move.stateLoad?, Option.some.injEq, Prod.mk.injEq] at hmi; rcases hmi with ⟨rfl, rfl, -⟩
    have ⟨hval, hok_eq⟩ := sf_bind_pure_unit (TripleRatchet.messageEncrypt me stateIdx coinsLen pqIdx) tr₀
    have henc_ok : ((TripleRatchet.messageEncrypt me stateIdx coinsLen pqIdx).run tr₀).1.isSome = true :=
      hok_eq.symm.trans hok
    unfold TripleRatchet.messageEncrypt at henc_ok
    obtain ⟨st₀, hget, hrest_ok, hrest_val⟩ := run_bind_some_decomp _ _ tr₀ henc_ok
    obtain ⟨hat_k, hget_val⟩ := getLocalState_some_at? hget; rw [hget_val] at hrest_ok hrest_val
    obtain ⟨j, hj1, hj2, st', hinit, hat_j⟩ := sf_stores_apply hrest_ok <|
      storesChildOf_bind_right _ fun _ => storesChildOf_bind_right _ fun _ =>
      storesChildOf_bind_right _ fun _ => storesChildOf_bind_right _ fun _ =>
      storesChildOf_bind_right _ fun _ => storesChildOf_bind_right _ fun _ =>
      storesChildOf_bind_left _ (storesChildOf_logMessageKeyAndStore me _ _ _ _ _ _ _ rfl)
    have hnext : (Move.encrypt me stateIdx coinsLen pqIdx wrap).next tr₀ = _ :=
      hval.trans (by unfold TripleRatchet.messageEncrypt; exact hrest_val)
    exact ⟨st₀, j, st', hat_k, hj1, hnext ▸ hj2, hinit, hnext ▸ hat_j⟩
  | decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped =>
    simp only [Move.stateLoad?, Option.some.injEq, Prod.mk.injEq] at hmi; rcases hmi with ⟨rfl, rfl, -⟩
    have ⟨hval, hok_eq⟩ := sf_bind_pure_unit (TripleRatchet.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx) tr₀
    have hdec_ok : ((TripleRatchet.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).run tr₀).1.isSome = true :=
      hok_eq.symm.trans hok
    sym_zeta_simp [messageDecrypt_eq_inline] at hdec_ok
    obtain ⟨st₀, hget, hrest_ok, hrest_val⟩ := run_bind_some_decomp _ _ tr₀ hdec_ok
    obtain ⟨hat_k, hget_val⟩ := getLocalState_some_at? hget; rw [hget_val] at hrest_ok hrest_val
    obtain ⟨msg, _, hrest2_ok, hrest2_val⟩ := run_bind_some_decomp _ _ tr₀ hrest_ok
    obtain ⟨⟨st₁, c, rat⟩, hens, hrest3_ok, hrest3_val⟩ :=
      run_bind_some_decomp (TripleRatchet.ensureReceiverChain st₀ msg.ratchetKey) _ _ hrest2_ok
    have hinit₁ := ensureReceiverChain_initiator_eq hens
    obtain ⟨j, hj1, hj2, st', hinit, hat_j⟩ := sf_stores_apply hrest3_ok (by
      dsimp only
      rcases TripleRatchet.consumeMessageKey c msg.counter with _ | ⟨seed, c'⟩
      · exact sf_stores_failure me st₀.initiator
      · rcases DY.Spqr.spqrRecv st₁.spqr msg.pqRatchet spqrMsgIdx with _ | ⟨spqr', key⟩
        · exact sf_stores_failure me st₀.initiator
        · refine storesChildOf_bind_right _ fun _ => storesChildOf_bind_right _ fun _ =>
            storesChildOf_bind_right _ fun _ => ?_
          split
          · exact storesChildOf_bind_right _ fun _ => storesChildOf_bind_right _ fun _ =>
              storesChildOf_bind_right _ fun _ => storesChildOf_bind_right _ fun _ =>
              storesChildOf_logMessageKeyAndStore me _ _ _ _ _ _ _ hinit₁
          · exact storesChildOf_bind_right _ fun _ => storesChildOf_bind_right _ fun _ =>
              storesChildOf_logMessageKeyAndStore me _ _ _ _ _ _ _ hinit₁)
    have hle03 : tr₀.length ≤ _ := Nat.le_trans
      (Trace.length_le _ _ ((TripleRatchet.receiveSignalMsg msgIdx).run tr₀).2.property)
      (Trace.length_le _ _ ((TripleRatchet.ensureReceiverChain st₀ msg.ratchetKey).run _).2.property)
    have hnext : (Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped).next tr₀ = _ :=
      hval.trans (by sym_zeta_simp [messageDecrypt_eq_inline]; rw [hrest_val, hrest2_val, hrest3_val])
    exact ⟨st₀, j, st', hat_k, Nat.le_trans hle03 hj1, hnext ▸ hj2, hinit, hnext ▸ hat_j⟩
  | decryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped =>
    simp only [Move.stateLoad?, Option.some.injEq, Prod.mk.injEq] at hmi; rcases hmi with ⟨rfl, rfl, -⟩
    have ⟨hval, hok_eq⟩ := sf_bind_pure_unit
      (TripleRatchet.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx) tr₀
    have hdec_ok : ((TripleRatchet.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).run
        tr₀).1.isSome = true := hok_eq.symm.trans hok
    unfold TripleRatchet.messageDecryptSkipped at hdec_ok
    obtain ⟨st₀, hget, hrest_ok, hrest_val⟩ := run_bind_some_decomp _ _ tr₀ hdec_ok
    obtain ⟨hat_k, hget_val⟩ := getLocalState_some_at? hget; rw [hget_val] at hrest_ok hrest_val
    obtain ⟨msg, _, hrest2_ok, hrest2_val⟩ := run_bind_some_decomp _ _ tr₀ hrest_ok
    obtain ⟨e, _, hrest3_ok, hrest3_val⟩ := run_bind_some_decomp _ _ _ hrest2_ok
    obtain ⟨j, hj1, hj2, st', hinit, hat_j⟩ := sf_stores_apply hrest3_ok (by
      rcases e.ev with _ | _ | _ | _ | _ | _ | ⟨s, pk, n, seed, rIdx, srcIdx⟩ | _ | _ | _ | _
      all_goals try exact sf_stores_failure me st₀.initiator
      refine storesChildOf_bind_right _ fun _ => storesChildOf_bind_right _ fun _ => ?_
      rcases DY.Spqr.spqrRecv st₀.spqr msg.pqRatchet spqrMsgIdx with _ | ⟨spqr', key⟩
      · exact sf_stores_failure me st₀.initiator
      · exact storesChildOf_bind_right _ fun _ => storesChildOf_bind_right _ fun _ =>
          storesChildOf_bind_right _ fun _ => storesChildOf_bind_right _ fun _ =>
          storesChildOf_bind_right _ fun _ => storesChildOf_logMessageKeyAndStore me _ _ _ _ _ _ _ rfl)
    have hle03 : tr₀.length ≤ _ := Nat.le_trans
      (Trace.length_le _ _ ((TripleRatchet.receiveSignalMsg msgIdx).run tr₀).2.property)
      (Trace.length_le _ _ ((DY.getEntry skIdx : Traceful (ProtocolEvent.ExecEntryT TREvent)).run _).2.property)
    have hnext : (Move.decryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped).next tr₀ = _ :=
      hval.trans (by unfold TripleRatchet.messageDecryptSkipped; rw [hrest_val, hrest2_val, hrest3_val])
    exact ⟨st₀, j, st', hat_k, Nat.le_trans hle03 hj1, hnext ▸ hj2, hinit, hnext ▸ hat_j⟩
  | _ => simp [Move.stateLoad?] at hmi

/-- Appending any move `m` whose loaded snapshot (if any) satisfies
`isCurrentSnapshot (runTraceMoves r ms) k = true` preserves `StateFaithful r`. -/
theorem stateFaithful_snoc_of_isCurrentSnapshot {r : ProtocolSetup} {ms : List Move} {m : Move}
    (hsf : StateFaithful r ms) (hcur : ∀ p k b, m.stateLoad? = some (p, k, b) →
      TripleRatchet.isCurrentSnapshot (runTraceMoves r ms) k = true) :
    StateFaithful r (ms ++ [m]) := by
  intro i j mi mj p k b hij hi hj hli hok hlj
  by_cases hjlt : j < ms.length
  · have hilt : i < ms.length := Nat.lt_trans hij hjlt
    rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
    rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hok
    exact hsf i j mi mj p k b hij hi hj hli hok hlj
  · obtain rfl : j = ms.length := by
      have := (List.getElem?_eq_some_iff.mp hj).1; simp only [List.length_append, List.length_singleton] at this; omega
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hj
    subst hj; rw [List.getElem?_append_left hij] at hi
    rw [List.take_append_of_le_length (Nat.le_of_lt hij)] at hok
    have hle : mi.next (runTraceMoves r (ms.take i)) ≤ runTraceMoves r ms := by
      unfold runTraceMoves
      conv_rhs => rw [sf_split_getElem? hi, ← List.cons_append, sf_runMoves_append_fst]
      exact sf_runMoves_le (ms.drop (i + 1)) (mi.next (runTraceMoves r (ms.take i)))
    have hfalse := not_isCurrentSnapshot_of_stateLoad_true_ok hli hok hle
    rw [hcur p k b hlj] at hfalse; cases hfalse

private def loadMove : Step → Move
  | .messageEncrypt me si cl pq => .encrypt me si cl pq none
  | .messageDecrypt me si mi pq sp => .decrypt me si mi pq sp false
  | .messageDecryptSkipped me si mi sk pq sp => .decryptSkipped me si mi sk pq sp false
  | _ => .reject []

private theorem stepIn_next_eq (c : ReachabilityConfig) [inst : ReachabilityConfig.HasStep c reachability]
    (x : c.Input) (tr : ExecTrace) :
    ((reachability.step (stepIn c x)).2.run tr).2.val = ((c.step x).2.run tr).2.val :=
  congrArg (fun s => (s.2.run tr).2.val) (inst.pf_step x).symm

private theorem stepIn_ok_eq (c : ReachabilityConfig) [inst : ReachabilityConfig.HasStep c reachability]
    (x : c.Input) (tr : ExecTrace) :
    ((reachability.step (stepIn c x)).2.run tr).1.isSome = ((c.step x).2.run tr).1.isSome :=
  congrArg (fun s => (s.2.run tr).1.isSome) (inst.pf_step x).symm

private theorem loadMove_spec {s : Step} {p : Participant} {k : Nat}
    (h : s.stateLoad? = some (p, k, true)) (tr : ExecTrace) :
    (loadMove s).stateLoad? = some (p, k, true) ∧ (loadMove s).next tr = s.next tr ∧
      ((loadMove s).act.run tr).1.isSome = s.ok tr := by
  cases s <;> simp only [Step.stateLoad?, reduceCtorEq, Option.some.injEq, Prod.mk.injEq,
    Bool.false_eq_true, and_false, and_true] at h
  all_goals
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨rfl, ?_, ?_⟩
    · dsimp only [loadMove, Move.next, Move.act, Step.next, Step.toInput]
      symm; exact (stepIn_next_eq _ _ tr).trans (sf_bind_pure_unit _ tr).1.symm
    · dsimp only [loadMove, Move.act, Step.ok, Step.toInput]
      symm; exact (stepIn_ok_eq _ _ tr).trans (sf_bind_pure_unit _ tr).2.symm

private theorem runSteps_append' : ∀ (a b : List Step) (tr : ExecTrace),
    runSteps (a ++ b) tr = runSteps b (runSteps a tr)
  | [], _, _ => rfl
  | s :: a, b, tr => runSteps_append' a b (s.next tr)

private theorem runSteps_le : ∀ (ss : List Step) (tr : ExecTrace), tr ≤ runSteps ss tr
  | [], tr => Trace.le_refl tr
  | s :: ss, tr =>
    Trace.le_trans tr (s.next tr) (runSteps ss (s.next tr))
      ((reachability.step s.toInput).2.run tr).2.property (runSteps_le ss (s.next tr))

/-- Appending a step `s` whose loaded snapshot is current on `runTrace r ss` preserves
`StepsStateFaithful` for any step prefix `ss`. -/
theorem stepsStateFaithful_snoc_of_isCurrentSnapshot_gen {r : ProtocolSetup} {ss : List Step} {s : Step}
    (hsf : DY.Libsignal.Composed.Refinement.StepsStateFaithful r ss) (hcur : ∀ p k b, s.stateLoad? = some (p, k, b) →
      TripleRatchet.isCurrentSnapshot (runTrace r ss) k = true) :
    DY.Libsignal.Composed.Refinement.StepsStateFaithful r (ss ++ [s]) := by
  intro i j si sj p k b hij hi hj hli hok hlj
  by_cases hjlt : j < ss.length
  · have hilt : i < ss.length := Nat.lt_trans hij hjlt
    rw [List.getElem?_append_left hilt] at hi; rw [List.getElem?_append_left hjlt] at hj
    rw [List.take_append_of_le_length (Nat.le_of_lt hilt)] at hok
    exact hsf i j si sj p k b hij hi hj hli hok hlj
  · obtain rfl : j = ss.length := by
      have := (List.getElem?_eq_some_iff.mp hj).1; simp only [List.length_append, List.length_singleton] at this; omega
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hj
    subst hj; rw [List.getElem?_append_left hij] at hi
    rw [List.take_append_of_le_length (Nat.le_of_lt hij)] at hok
    obtain ⟨hml, hmn, hmo⟩ := loadMove_spec hli (runTrace r (ss.take i))
    have hle : (loadMove si).next (runTrace r (ss.take i)) ≤ runTrace r ss := by
      rw [hmn, show runTrace r ss = runSteps (ss.drop (i + 1)) (si.next (runTrace r (ss.take i))) by
        conv_lhs => rw [sf_split_getElem? hi]
        unfold runTrace; rw [runSteps_append']; rfl]
      exact runSteps_le _ _
    have hfalse := not_isCurrentSnapshot_of_stateLoad_true_ok hml (hmo ▸ hok) hle
    rw [hcur p k b hlj] at hfalse; cases hfalse

end Symbolic.Swarm.CREF
