/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.RecvDec -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvFresh -- proof-setup: allow-public-import
import DY.Actions.ProtocolEvent
import DY.Trace.Basic
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Trace.Basic
import Symbolic.Proofs.Swarm.CREF.Prelude

/-!
# Existing-Chain Preservation of Receiver Freshness

Proves preservation of `TRRecvCountersFresh` and `TRSkippedRIdxChainRel` across `decTailTr` on
an existing receiver chain.
-/

public section

cref_hide_foreign_instances

set_option autoImplicit false

namespace Symbolic.Swarm.CREF.TR

cref_open

open DY.Libsignal.TripleRatchet (SessionInfo KeyDir RecvChain setRecvChain consumeMessageKey kdfCk chainKeyAt)
open DY.Libsignal.TripleRatchet
open Symbolic.Swarm.CREF.TR.RecvDec (StEntry TREntry logSkippedKeysTr decTailTr at?_append_of_lt
  at?_eq_none_of_le at?_append_non_entry logSkippedKeysTr_length at?_trEntry_logSkippedKeysTr_lt
  at?_trEntry_logSkippedKeysTr_add)

/-! ## Event Classification Helpers for `logSkippedKeysTr` and `decTailTr` -/

theorem eventLoggedAt_append_stEntry (tr : ExecTrace) (e : StEntry) (ev : TREvent) (i : Nat) :
    (tr.append e).EventLoggedAt ev i ↔ tr.EventLoggedAt ev i := by
  simp only [DY.Trace.EventLoggedAt_eq_1]; rw [at?_append_non_entry tr e rfl i]

theorem eventLoggedAt_append_trEntry_iff (tr : ExecTrace) (e : TREntry) (ev : TREvent) (i : Nat) :
    (tr.append e).EventLoggedAt ev i ↔ (tr.EventLoggedAt ev i ∨ (i = tr.length ∧ e.ev = ev)) := by
  simp only [DY.Trace.EventLoggedAt_eq_1]
  by_cases hlt : i < tr.length
  · rw [at?_append_of_lt tr e hlt]; simp [Nat.ne_of_lt hlt]
  · by_cases heq : i = tr.length
    · subst heq; rw [Trace.at?_append tr e, at?_eq_none_of_le tr (Nat.le_refl _)]
      cases e; simp [eq_comm]
    · have hgt : (tr.append e).length ≤ i := by
        rw [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega
      rw [at?_eq_none_of_le (tr.append e) hgt, at?_eq_none_of_le tr (by omega)]; simp [heq]

theorem eventLoggedAt_logSkippedKeysTr_iff (s : SessionInfo) (pk : DY.Bytes) (rIdx stateIdx : Nat)
    (ck : DY.Bytes) (base : UInt32) (count : Nat) (tr : ExecTrace) (ev : TREvent) (i : Nat) :
    (logSkippedKeysTr s pk rIdx stateIdx ck base count tr).EventLoggedAt ev i ↔
      (tr.EventLoggedAt ev i ∨ ∃ j < count, i = tr.length + j ∧
        ev = TREvent.SkippedKeyStored s pk (base + UInt32.ofNat j) (kdfCk (chainKeyAt ck j)).2 rIdx stateIdx) := by
  simp only [DY.Trace.EventLoggedAt_eq_1]
  by_cases hlt : i < tr.length
  · rw [at?_trEntry_logSkippedKeysTr_lt s pk rIdx stateIdx ck base count tr hlt]
    exact ⟨Or.inl, fun h => h.elim id fun ⟨_, _, _, _⟩ => by omega⟩
  · by_cases hlt2 : i < tr.length + count
    · have hj : i - tr.length < count := by omega
      have hij : i = tr.length + (i - tr.length) := by omega
      rw [hij, at?_trEntry_logSkippedKeysTr_add s pk rIdx stateIdx ck base count tr hj,
          at?_eq_none_of_le tr (by omega)]
      refine ⟨fun h => ?_, ?_⟩
      · cases h; exact Or.inr ⟨i - tr.length, hj, rfl, rfl⟩
      · rintro (h | ⟨j, _, hij', rfl⟩)
        · nomatch h
        · have : i - tr.length = j := by omega
          rw [this]
    · rw [at?_eq_none_of_le _ (by rw [logSkippedKeysTr_length]; omega),
          at?_eq_none_of_le tr (by omega)]
      constructor
      · intro h; nomatch h
      · rintro (h | ⟨_, _, _, _⟩)
        · nomatch h
        · omega

theorem eventLoggedAt_decTailTr_messageKey
    {tr_pre : ExecTrace} {q : Participant} {stateIdx : Nat} {st1 : TRState} {c c' : RecvChain}
    {pk seed pqSalt ptTerm spqr' : DY.Bytes} {n : UInt32}
    {s : SessionInfo} {dir : KeyDir} {seed' pqSalt' : DY.Bytes} {n' : UInt32}
    {r' pIdx' i : Nat} (hlog : (decTailTr tr_pre q stateIdx st1 c c' pk seed pqSalt ptTerm spqr' n).EventLoggedAt
      (TREvent.MessageKey s dir seed' pqSalt' n' r' pIdx') i) :
    tr_pre.EventLoggedAt (TREvent.MessageKey s dir seed' pqSalt' n' r' pIdx') i ∨
      (s = st1.sessionInfo q ∧ dir = .receiver ∧ seed' = seed ∧ pqSalt' = pqSalt ∧ n' = n ∧ r' = c.rIdx) := by
  unfold decTailTr at hlog; rw [eventLoggedAt_append_stEntry] at hlog
  rcases (eventLoggedAt_append_trEntry_iff _ _ _ i).mp hlog with hlog2 | ⟨_, heq⟩
  · rcases (eventLoggedAt_append_trEntry_iff _ _ _ i).mp hlog2 with hlog1 | ⟨_, heq⟩
    · rcases (eventLoggedAt_logSkippedKeysTr_iff _ _ _ _ _ _ _ _ _ i).mp hlog1 with h0 | ⟨_, _, _, heq⟩
      · exact Or.inl h0
      · nomatch heq
    · nomatch heq
  · cases heq; exact Or.inr ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem eventLoggedAt_decTailTr_skippedKeyStored
    {tr_pre : ExecTrace} {q : Participant} {stateIdx : Nat} {st1 : TRState} {c c' : RecvChain}
    {pk seed pqSalt ptTerm spqr' : DY.Bytes} {n : UInt32}
    {s : SessionInfo} {pk' : DY.Bytes} {n' : UInt32} {seed' : DY.Bytes} {r' srcIdx' i : Nat}
    (hlog : (decTailTr tr_pre q stateIdx st1 c c' pk seed pqSalt ptTerm spqr' n).EventLoggedAt
      (TREvent.SkippedKeyStored s pk' n' seed' r' srcIdx') i) :
    tr_pre.EventLoggedAt (TREvent.SkippedKeyStored s pk' n' seed' r' srcIdx') i ∨
      (∃ j < n.toNat - c.index.toNat,
        s = st1.sessionInfo q ∧ pk' = pk ∧ n' = c.index + UInt32.ofNat j ∧ r' = c.rIdx) := by
  unfold decTailTr at hlog; rw [eventLoggedAt_append_stEntry] at hlog
  rcases (eventLoggedAt_append_trEntry_iff _ _ _ i).mp hlog with hlog2 | ⟨_, heq⟩
  · rcases (eventLoggedAt_append_trEntry_iff _ _ _ i).mp hlog2 with hlog1 | ⟨_, heq⟩
    · rcases (eventLoggedAt_logSkippedKeysTr_iff _ _ _ _ _ _ _ _ _ i).mp hlog1 with h0 | ⟨j, hj, _, heq⟩
      · exact Or.inl h0
      · cases heq; exact Or.inr ⟨j, hj, rfl, rfl, rfl, rfl⟩
    · nomatch heq
  · nomatch heq

/-! ## `setRecvChain`, `consumeMessageKey`, and `UInt32` Helpers -/

private theorem eq_of_mem_of_nodup_map {α β : Type} {f : α → β} {l : List α}
    (hNodup : (l.map f).Nodup) {x y : α} (hx : x ∈ l) (hy : y ∈ l) (heq : f x = f y) : x = y := by
  induction l with
  | nil => nomatch hx
  | cons a tl ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hNodup
    rcases List.mem_cons.mp hx with rfl | hx_tl <;> rcases List.mem_cons.mp hy with rfl | hy_tl
    · rfl
    · exact absurd ⟨y, hy_tl, heq.symm⟩ hNodup.1
    · exact absurd ⟨x, hx_tl, heq⟩ hNodup.1
    · exact ih hNodup.2 hx_tl hy_tl

private theorem map_rIdx_setRecvChain {chains : List RecvChain} {c c' : RecvChain}
    (hc : c ∈ chains) (hNodup : (chains.map RecvChain.ratchetKey).Nodup)
    (hrk : c'.ratchetKey = c.ratchetKey) (hrIdx : c'.rIdx = c.rIdx) :
    (setRecvChain chains c').map RecvChain.rIdx = chains.map RecvChain.rIdx := by
  unfold setRecvChain; rw [List.map_map]
  apply List.map_congr_left; intro d hd; dsimp only [Function.comp_def]; split
  · next hEq =>
    rw [hrIdx, eq_of_mem_of_nodup_map hNodup hd hc ((beq_iff_eq.mp hEq).trans hrk)]
  · rfl

theorem mem_setRecvChain_iff_of_nodup {chains : List RecvChain} {c c' d : RecvChain}
    (h : d ∈ setRecvChain chains c') (hrk : c'.ratchetKey = c.ratchetKey) :
    d = c' ∨ (d ∈ chains ∧ d ≠ c) := by
  unfold setRecvChain at h; obtain ⟨d0, hd0, rfl⟩ := List.mem_map.mp h; split
  · exact Or.inl rfl
  · next hNe => exact Or.inr ⟨hd0, fun hEq => hNe (beq_iff_eq.mpr (hEq ▸ hrk.symm))⟩

private theorem uint32_add_ofNat_lt {base n : UInt32} {j : Nat} (hj : j < n.toNat - base.toNat) :
    base + UInt32.ofNat j < n := by
  have hn_lt := n.toNat_lt
  have hadd : (base + UInt32.ofNat j).toNat = base.toNat + j := by
    change (base.toNat + (UInt32.ofNat j).toNat) % 2 ^ 32 = base.toNat + j
    have : (UInt32.ofNat j).toNat = j := Nat.mod_eq_of_lt (by omega)
    rw [this, Nat.mod_eq_of_lt (by omega)]
  exact UInt32.lt_iff_toNat_lt.mpr (by omega)

theorem consumeMessageKey_props {c c' : RecvChain} {n : UInt32} {seed : DY.Bytes}
    (hcons : consumeMessageKey c n = some (seed, c')) :
    c.index ≤ n ∧ c'.ratchetKey = c.ratchetKey ∧ c'.rIdx = c.rIdx ∧ c'.index = n + 1 := by
  unfold consumeMessageKey at hcons
  split at hcons; · nomatch hcons
  next hnot_lt =>
  split at hcons; · nomatch hcons
  split at hcons; · nomatch hcons
  cases hcons; exact ⟨UInt32.not_lt.mp hnot_lt, rfl, rfl, rfl⟩

/-! ## Existing-Chain Preservation of `TRRecvCountersFresh` and `TRSkippedRIdxChainRel` -/

theorem trRecvCountersFresh_decTailTr_consumeMessageKey
    {tr_pre : ExecTrace} {p : Participant} {stateIdx : Nat} {st1 : TRState} {c c' : RecvChain}
    {pk seed pqSalt ptTerm spqr' : DY.Bytes} {n : UInt32} (hFresh : TRRecvCountersFresh tr_pre p st1)
    (hc_mem : c ∈ st1.recv) (hNodupRk : (st1.recv.map RecvChain.ratchetKey).Nodup)
    (hcons : consumeMessageKey c n = some (seed, c')) (hn_bound : n.toNat + 1 < 2 ^ 32) :
    TRRecvCountersFresh (decTailTr tr_pre p stateIdx st1 c c' pk seed pqSalt ptTerm spqr' n) p
      { st1 with recv := setRecvChain st1.recv c', spqr := spqr' } := by
  obtain ⟨hc_le, hrk, hrIdx, hc'_idx⟩ := consumeMessageKey_props hcons
  have hn_lt : n < c'.index := by
    rw [hc'_idx]; exact UInt32.lt_iff_toNat_lt.mpr
      (by change n.toNat < (n.toNat + 1) % 2 ^ 32; rw [Nat.mod_eq_of_lt hn_bound]; omega)
  rcases hFresh with ⟨hF1, hF2a, hF2b, hF3, hF4⟩
  have hc_rIdx_le : c.rIdx ≤ st1.rIdx := hF3 c hc_mem
  refine ⟨fun d hd => ?_, fun _ _ _ _ _ i hlog => ?_, fun _ _ _ _ _ i hlog => ?_,
    fun d hd => ?_, by dsimp only; rw [map_rIdx_setRecvChain hc_mem hNodupRk hrk hrIdx]; exact hF4⟩
  · rcases mem_setRecvChain_iff_of_nodup hd hrk with rfl | ⟨hd_mem, hd_ne⟩
    · refine ⟨fun _ _ _ _ i hlog => ?_, fun _ _ _ _ i hlog => ?_⟩
      · rw [hrIdx] at hlog
        rcases eventLoggedAt_decTailTr_messageKey hlog with h0 | ⟨_, _, _, _, rfl, _⟩
        · exact UInt32.lt_trans ((hF1 c hc_mem).1 _ _ _ _ i h0) (UInt32.lt_of_le_of_lt hc_le hn_lt)
        · exact hn_lt
      · rw [hrIdx] at hlog
        rcases eventLoggedAt_decTailTr_skippedKeyStored hlog with h0 | ⟨j, hj, _, _, rfl, _⟩
        · exact UInt32.lt_trans ((hF1 c hc_mem).2 _ _ _ _ i h0) (UInt32.lt_of_le_of_lt hc_le hn_lt)
        · exact UInt32.lt_trans (uint32_add_ofNat_lt hj) hn_lt
    · have hne : d.rIdx ≠ c.rIdx := fun hEq => hd_ne (eq_of_mem_of_nodup_map hF4 hd_mem hc_mem hEq)
      exact ⟨fun _ _ _ _ i hlog =>
          (eventLoggedAt_decTailTr_messageKey hlog).elim ((hF1 d hd_mem).1 _ _ _ _ i)
            fun h => absurd h.2.2.2.2.2 hne,
        fun _ _ _ _ i hlog =>
          (eventLoggedAt_decTailTr_skippedKeyStored hlog).elim ((hF1 d hd_mem).2 _ _ _ _ i)
            fun ⟨_, _, _, _, _, hr⟩ => absurd hr hne⟩
  · exact (eventLoggedAt_decTailTr_messageKey hlog).elim (hF2a _ _ _ _ _ i) fun h => h.2.2.2.2.2 ▸ hc_rIdx_le
  · exact (eventLoggedAt_decTailTr_skippedKeyStored hlog).elim (hF2b _ _ _ _ _ i)
      fun ⟨_, _, _, _, _, hr⟩ => hr ▸ hc_rIdx_le
  · rcases mem_setRecvChain_iff_of_nodup hd hrk with rfl | ⟨hd_mem, _⟩
    · rw [hrIdx]; exact hc_rIdx_le
    · exact hF3 d hd_mem

theorem trSkippedRIdxChainRel_decTailTr_existing
    {tr_pre : ExecTrace} {p : Participant} {stateIdx : Nat} {st1 : TRState}
    {c c' : RecvChain} {seed pqSalt ptTerm spqr' : DY.Bytes} {n : UInt32}
    (hF : TRRecvCountersFresh tr_pre p st1) (hRel : TRSkippedRIdxChainRel tr_pre p st1)
    (hc : c ∈ st1.recv) (hrk : c'.ratchetKey = c.ratchetKey) (hrIdx : c'.rIdx = c.rIdx) :
    TRSkippedRIdxChainRel (decTailTr tr_pre p stateIdx st1 c c' c.ratchetKey seed pqSalt ptTerm spqr' n) p
      { st1 with recv := setRecvChain st1.recv c', spqr := spqr' } := by
  have hpk : ∀ {pk₁ n₁ seed₁ srcIdx₁ i₁},
      (decTailTr tr_pre p stateIdx st1 c c' c.ratchetKey seed pqSalt ptTerm spqr' n).EventLoggedAt
        (TREvent.SkippedKeyStored (st1.sessionInfo p) pk₁ n₁ seed₁ c.rIdx srcIdx₁) i₁ →
      pk₁ = c.ratchetKey := fun hlog =>
    (eventLoggedAt_decTailTr_skippedKeyStored hlog).elim (hRel.2 c hc _ _ _ _ _)
      fun ⟨_, _, _, hp, _, _⟩ => hp
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ => ?_, fun d hd _ _ _ _ _ hlog => ?_⟩
  · rcases eventLoggedAt_decTailTr_skippedKeyStored h₁ with hOld₁ | ⟨_, _, _, rfl, _, rfl⟩
    · rcases eventLoggedAt_decTailTr_skippedKeyStored h₂ with hOld₂ | ⟨_, _, _, rfl, _, rfl⟩
      · exact hRel.1 _ _ _ _ _ _ _ _ _ _ _ hOld₁ hOld₂
      · exact hRel.2 c hc _ _ _ _ _ hOld₁
    · exact (hpk h₂).symm
  · rcases mem_setRecvChain_iff_of_nodup hd hrk with rfl | ⟨hd_old, _⟩
    · rw [hrIdx] at hlog; rw [hrk]; exact hpk hlog
    · rcases eventLoggedAt_decTailTr_skippedKeyStored hlog with hOld | ⟨_, _, _, rfl, _, hRIdxEq⟩
      · exact hRel.2 d hd_old _ _ _ _ _ hOld
      · rw [← eq_of_mem_of_nodup_map hF.2.2.2.2 hc hd_old hRIdxEq.symm]

end Symbolic.Swarm.CREF.TR
