/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.RecvFresh -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvDec -- proof-setup: allow-public-import
import DY.Actions.PersistentLocalState
import DY.Actions.ProtocolEvent
import DY.Trace.Basic
import DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.FreshSigma
import Symbolic.Proofs.Swarm.CREF.TR.RecvFreshDecA
import Symbolic.Proofs.Swarm.SharedTactics

/-!
# DH-Ratchet Preservation of Receiver Freshness

Proves preservation of `TRRecvCountersFresh`, `TRSkippedRIdxChainRel`, and `TRRecvFreshAll`
across `decRatchetPreTr`, `trDhRatchetState`, `decTailTr`, and full DH-ratchet `Move.decrypt`
steps.
-/

public section

cref_hide_foreign_instances

set_option autoImplicit false

namespace Symbolic.Swarm.CREF.TR

cref_open

open DY.Libsignal.TripleRatchet
  (SessionInfo KeyDir RecvChain findRecvChain setRecvChain consumeMessageKey chainKeyAt kdfCk
   maxForwardJumps u32Max createChain maxReceiverChains TRState TREvent isCurrentSnapshot)
open Symbolic.Swarm.CREF.TR.RecvDec
  (StEntry TREntry at?_append_of_lt at?_append_non_entry logSkippedKeysTr logSkippedKeysTr_length
   logSkippedKeysTr_le decTailTr trDhRatchetState at?_stEntry_logSkippedKeysTr decRatchetPreTr)

/-! ## Event Classification and Delegation to `RecvFreshDecA` -/

theorem eventLoggedAt_append_non_tr_rfb1 {E : Type} [ExecTraceTypes.Has E] (tr : ExecTrace) (e : E)
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option TREntry) = none)
    (ev : TREvent) (i : Nat) :
    (tr.append e).EventLoggedAt ev i ↔ tr.EventLoggedAt ev i := by
  simp only [DY.Trace.EventLoggedAt_eq_1]; rw [at?_append_non_entry tr e hnone]

theorem eventLoggedAt_append_trEntry_iff_rfb1 (tr : ExecTrace) (e : TREntry) (ev : TREvent) (i : Nat) :
    (tr.append e).EventLoggedAt ev i ↔ (tr.EventLoggedAt ev i ∨ (i = tr.length ∧ e.ev = ev)) :=
  eventLoggedAt_append_trEntry_iff tr e ev i

private theorem eventLoggedAt_decRatchetPreTr_of_ne {tr : ExecTrace} {q : Participant}
    {st1 : TRState} {pk_dh key : DY.Bytes} {ev : TREvent} {i : Nat}
    (hne1 : ∀ p q' pk rk, ev ≠ TREvent.DHRatchet p q' pk rk)
    (hne2 : ∀ s d r, ev ≠ TREvent.HonestDH s d r)
    (hlog : (decRatchetPreTr tr q st1 pk_dh key).EventLoggedAt ev i) : tr.EventLoggedAt ev i := by
  unfold decRatchetPreTr at hlog
  rcases (eventLoggedAt_append_trEntry_iff _ _ _ i).mp hlog with h1 | ⟨_, heq⟩
  · rcases (eventLoggedAt_append_trEntry_iff _ _ _ i).mp h1 with h0 | ⟨_, heq⟩
    · rwa [eventLoggedAt_append_non_tr_rfb1 _ _ rfl, eventLoggedAt_append_non_tr_rfb1 _ _ rfl] at h0
    · exact absurd heq.symm (hne1 _ _ _ _)
  · exact absurd heq.symm (hne2 _ _ _)

theorem eventLoggedAt_decRatchetPreTr_messageKey_rfb1
    {tr : ExecTrace} {q : Participant} {st1 : TRState} {pk_dh key : DY.Bytes}
    {ses : SessionInfo} {seed pqSalt : DY.Bytes} {n : UInt32} {r pIdx i : Nat}
    (hlog : (decRatchetPreTr tr q st1 pk_dh key).EventLoggedAt
      (TREvent.MessageKey ses .receiver seed pqSalt n r pIdx) i) :
    tr.EventLoggedAt (TREvent.MessageKey ses .receiver seed pqSalt n r pIdx) i :=
  eventLoggedAt_decRatchetPreTr_of_ne (by intros; rintro ⟨⟩) (by intros; rintro ⟨⟩) hlog

theorem eventLoggedAt_decRatchetPreTr_skippedKeyStored_rfb1
    {tr : ExecTrace} {q : Participant} {st1 : TRState} {pk_dh key : DY.Bytes}
    {s : SessionInfo} {pk' : DY.Bytes} {n' : UInt32} {seed' : DY.Bytes} {r' srcIdx' i : Nat}
    (hlog : (decRatchetPreTr tr q st1 pk_dh key).EventLoggedAt
      (TREvent.SkippedKeyStored s pk' n' seed' r' srcIdx') i) :
    tr.EventLoggedAt (TREvent.SkippedKeyStored s pk' n' seed' r' srcIdx') i :=
  eventLoggedAt_decRatchetPreTr_of_ne (by intros; rintro ⟨⟩) (by intros; rintro ⟨⟩) hlog

theorem eventLoggedAt_decTailTr_messageKey_rfb1
    {tr_pre : ExecTrace} {q : Participant} {stateIdx : Nat} {st1 : TRState} {c c' : RecvChain}
    {pk seed pqSalt ptTerm spqr' : DY.Bytes} {n : UInt32}
    {s : SessionInfo} {dir : KeyDir} {mk' pqSalt' : DY.Bytes} {n' : UInt32} {r' pIdx' i : Nat}
    (hlog : (decTailTr tr_pre q stateIdx st1 c c' pk seed pqSalt ptTerm spqr' n).EventLoggedAt
      (TREvent.MessageKey s dir mk' pqSalt' n' r' pIdx') i) :
    tr_pre.EventLoggedAt (TREvent.MessageKey s dir mk' pqSalt' n' r' pIdx') i ∨
      (s = st1.sessionInfo q ∧ dir = .receiver ∧ mk' = seed ∧ pqSalt' = pqSalt ∧ n' = n ∧ r' = c.rIdx) :=
  eventLoggedAt_decTailTr_messageKey hlog

theorem eventLoggedAt_decTailTr_skippedKeyStored_rfb1
    {tr_pre : ExecTrace} {q : Participant} {stateIdx : Nat} {st1 : TRState} {c c' : RecvChain}
    {pk seed pqSalt ptTerm spqr' : DY.Bytes} {n : UInt32}
    {s : SessionInfo} {pk' : DY.Bytes} {n' : UInt32} {seed' : DY.Bytes} {r' srcIdx' i : Nat}
    (hlog : (decTailTr tr_pre q stateIdx st1 c c' pk seed pqSalt ptTerm spqr' n).EventLoggedAt
      (TREvent.SkippedKeyStored s pk' n' seed' r' srcIdx') i) :
    tr_pre.EventLoggedAt (TREvent.SkippedKeyStored s pk' n' seed' r' srcIdx') i ∨
      (∃ j < n.toNat - c.index.toNat,
        s = st1.sessionInfo q ∧ pk' = pk ∧ n' = c.index + UInt32.ofNat j ∧ r' = c.rIdx) :=
  eventLoggedAt_decTailTr_skippedKeyStored hlog

/-! ## `trDhRatchetState` and `TRRecvCountersFresh` / `TRSkippedRIdxChainRel` Preservation -/

theorem mem_trDhRatchetState_recv {st : TRState} {pk : DY.Bytes} {rngIdx : Nat} {d : RecvChain}
    (hd : d ∈ (trDhRatchetState st pk rngIdx).1.recv) :
    d ∈ st.recv ∨ d = (trDhRatchetState st pk rngIdx).2 := by
  rcases List.mem_append.mp (List.mem_of_mem_drop hd) with h1 | h2
  · exact Or.inl h1
  · exact Or.inr (List.mem_singleton.mp h2)

private theorem nodup_map_drop {α β : Type} (f : α → β) (l : List α) (k : Nat)
    (h : (l.map f).Nodup) : ((l.drop k).map f).Nodup := by
  rw [List.map_drop]; exact h.sublist (List.drop_sublist k _)

theorem trRecvCountersFresh_decTailTr_ratchet_consumeMessageKey
    {tr : ExecTrace} {p : Participant} {stateIdx rngIdx : Nat} {st : TRState} {c' : RecvChain}
    {pk seed key pqSalt ptTerm spqr' : DY.Bytes} {n : UInt32} (hFresh : TRRecvCountersFresh tr p st)
    (hNodupRk : (st.recv.map RecvChain.ratchetKey).Nodup) (hFindNone : findRecvChain st.recv pk = none)
    (hcons : consumeMessageKey (trDhRatchetState st pk rngIdx).2 n = some (seed, c'))
    (hn_bound : n.toNat + 1 < 2 ^ 32) :
    let st1 := (trDhRatchetState st pk rngIdx).1
    let c := (trDhRatchetState st pk rngIdx).2
    TRRecvCountersFresh
      (decTailTr (decRatchetPreTr tr p st1 pk key) p stateIdx st1 c c' pk seed pqSalt ptTerm spqr' n) p
      { st1 with recv := setRecvChain st1.recv c', spqr := spqr' } := by
  intro st1 c
  obtain ⟨hF1, hF2a, hF2b, hF3, hF4⟩ :=
    trRecvCountersFresh_of_imp (fun _ _ _ _ _ _ => eventLoggedAt_decRatchetPreTr_messageKey_rfb1)
      (fun _ _ _ _ _ _ => eventLoggedAt_decRatchetPreTr_skippedKeyStored_rfb1) hFresh
  have hFreshSt1 : TRRecvCountersFresh (decRatchetPreTr tr p st1 pk key) p st1 := by
    refine ⟨fun d hd => ?_,
      fun _ _ _ _ _ i hl => by have := hF2a _ _ _ _ _ i hl; show _ ≤ st.rIdx + 2; omega,
      fun _ _ _ _ _ i hl => by have := hF2b _ _ _ _ _ i hl; show _ ≤ st.rIdx + 2; omega,
      fun d hd => (mem_trDhRatchetState_recv hd).elim
        (fun h => by have := hF3 d h; show _ ≤ st.rIdx + 2; omega) (fun h => by rw [h]; exact Nat.le_refl _),
      nodup_map_drop RecvChain.rIdx (st.recv ++ [c]) _ ?_⟩
    · rcases mem_trDhRatchetState_recv hd with hd_old | rfl
      · exact hF1 d hd_old
      · exact ⟨fun _ _ _ _ i hl => by have := hF2a _ _ _ _ _ i hl; change st.rIdx + 2 ≤ st.rIdx at this; omega,
          fun _ _ _ _ i hl => by have := hF2b _ _ _ _ _ i hl; change st.rIdx + 2 ≤ st.rIdx at this; omega⟩
    · rw [List.map_append, List.map_singleton, List.nodup_append]
      refine ⟨hF4, by simp, fun _ hx _ hy hxy => ?_⟩
      obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx; rw [List.mem_singleton] at hy
      have := hF3 d hd; change _ = st.rIdx + 2 at hy; omega
  have hc_mem : c ∈ st1.recv := by
    change c ∈ (st.recv ++ [c]).drop (st.recv.length + 1 - maxReceiverChains)
    rw [List.drop_append_of_le_length (by unfold maxReceiverChains; omega)]
    exact List.mem_append_right _ (List.mem_singleton_self c)
  have hNotMem : pk ∉ st.recv.map RecvChain.ratchetKey := by
    unfold findRecvChain at hFindNone; rw [List.find?_eq_none] at hFindNone
    simpa [List.mem_map, beq_iff_eq] using hFindNone
  have hNodupRk1 : (st1.recv.map RecvChain.ratchetKey).Nodup := by
    refine nodup_map_drop RecvChain.ratchetKey (st.recv ++ [c]) _ ?_
    rw [List.map_append, List.map_singleton, List.nodup_append]
    refine ⟨hNodupRk, by simp, fun _ hx _ hy hxy => ?_⟩
    rw [List.mem_singleton] at hy; subst hy; subst hxy; exact hNotMem hx
  exact trRecvCountersFresh_decTailTr_consumeMessageKey hFreshSt1 hc_mem hNodupRk1 hcons hn_bound

theorem trSkippedRIdxChainRel_ratchet
    {tr : ExecTrace} {p : Participant} {stateIdx : Nat} {st st1 st' : TRState}
    {pk_dh key : DY.Bytes} {c_new c' : RecvChain} {seed pqSalt pt spqr' : DY.Bytes} {n : UInt32}
    (hF : TRRecvCountersFresh tr p st) (hRel : TRSkippedRIdxChainRel tr p st)
    (hrk : c'.ratchetKey = c_new.ratchetKey) (hrIdx_new : c_new.rIdx = st.rIdx + 2)
    (hrIdx' : c'.rIdx = st.rIdx + 2) (hsinfo' : st'.sessionInfo p = st.sessionInfo p)
    (hrecv : ∀ c_post ∈ st'.recv, c_post = c' ∨ c_post ∈ st.recv) :
    TRSkippedRIdxChainRel (decTailTr (decRatchetPreTr tr p st1 pk_dh key) p stateIdx st1 c_new c'
        c_new.ratchetKey seed pqSalt pt spqr' n) p st' := by
  refine ⟨fun _ _ _ _ _ _ _ _ _ _ _ h₁ h₂ => ?_, fun d hd _ _ _ _ _ hlog => ?_⟩
  · rw [hsinfo'] at h₁ h₂
    rcases eventLoggedAt_decTailTr_skippedKeyStored h₁ with hPre₁ | ⟨_, _, _, rfl, _, rfl⟩
    · have hOld₁ := eventLoggedAt_decRatchetPreTr_skippedKeyStored_rfb1 hPre₁
      have hle₁ := hF.2.2.1 _ _ _ _ _ _ hOld₁
      rcases eventLoggedAt_decTailTr_skippedKeyStored h₂ with hPre₂ | ⟨_, _, _, rfl, _, _⟩
      · exact hRel.1 _ _ _ _ _ _ _ _ _ _ _ hOld₁ (eventLoggedAt_decRatchetPreTr_skippedKeyStored_rfb1 hPre₂)
      · omega
    · rcases eventLoggedAt_decTailTr_skippedKeyStored h₂ with hPre₂ | ⟨_, _, _, rfl, _, _⟩
      · have := hF.2.2.1 _ _ _ _ _ _ (eventLoggedAt_decRatchetPreTr_skippedKeyStored_rfb1 hPre₂); omega
      · rfl
  · rw [hsinfo'] at hlog
    rcases hrecv d hd with rfl | hd_old
    · rcases eventLoggedAt_decTailTr_skippedKeyStored hlog with hPre | ⟨_, _, _, rfl, _, _⟩
      · have := hF.2.2.1 _ _ _ _ _ _ (eventLoggedAt_decRatchetPreTr_skippedKeyStored_rfb1 hPre); omega
      · exact hrk.symm
    · have := hF.2.2.2.1 d hd_old
      rcases eventLoggedAt_decTailTr_skippedKeyStored hlog with hPre | ⟨_, _, _, rfl, _, _⟩
      · exact hRel.2 d hd_old _ _ _ _ _ (eventLoggedAt_decRatchetPreTr_skippedKeyStored_rfb1 hPre)
      · omega

/-! ## `TRRecvFreshAll` Step Preservation Helpers -/

theorem mem_setRecvChain_iff_of_nodup_rfb1 {chains : List RecvChain} {c c' d : RecvChain}
    (h : d ∈ setRecvChain chains c') (hrk : c'.ratchetKey = c.ratchetKey) :
    d = c' ∨ (d ∈ chains ∧ d ≠ c) :=
  mem_setRecvChain_iff_of_nodup h hrk

theorem consumeMessageKey_eq_some_iff_rfb1 (c : RecvChain) (counter : UInt32) (seed : DY.Bytes)
    (c' : RecvChain) :
    consumeMessageKey c counter = some (seed, c') ↔ ¬ counter < c.index ∧
      counter.toNat - c.index.toNat ≤ maxForwardJumps ∧ counter ≠ u32Max ∧
      seed = (kdfCk (chainKeyAt c.chainKey (counter.toNat - c.index.toNat))).2 ∧
      c' = { c with
        chainKey := (kdfCk (chainKeyAt c.chainKey (counter.toNat - c.index.toNat))).1
        index := counter + 1 } := by
  unfold consumeMessageKey
  split; · next h1 => simp only [reduceCtorEq, false_iff, not_and]; intro h; exact absurd h1 h
  next h1 =>
  split; · next h2 => simp only [reduceCtorEq, false_iff, not_and]; intro _ h; omega
  next h2 =>
  split; · next h3 => simp only [reduceCtorEq, false_iff, not_and]; intro _ _ h; exact absurd h3 h
  next h3 =>
  rw [Option.some.injEq, Prod.mk.injEq]
  exact ⟨fun ⟨hs, hc⟩ => ⟨h1, by omega, h3, hs.symm, hc.symm⟩, fun ⟨_, _, _, hs, hc⟩ => ⟨hs.symm, hc.symm⟩⟩

theorem consumeMessageKey_ratchetKey_rfb1 {c c' : RecvChain} {counter : UInt32} {seed : DY.Bytes}
    (h : consumeMessageKey c counter = some (seed, c')) : c'.ratchetKey = c.ratchetKey :=
  (consumeMessageKey_props h).2.1

theorem consumeMessageKey_rIdx_eq_rfb1 {c c' : RecvChain} {counter : UInt32} {seed : DY.Bytes}
    (h : consumeMessageKey c counter = some (seed, c')) : c'.rIdx = c.rIdx :=
  (consumeMessageKey_props h).2.2.1

theorem consumeMessageKey_counter_lt_rfb1 {c c' : RecvChain} {counter : UInt32} {seed : DY.Bytes}
    (h : consumeMessageKey c counter = some (seed, c')) : counter.toNat + 1 < 2 ^ 32 := by
  obtain ⟨-, -, hne, -, -⟩ := (consumeMessageKey_eq_some_iff_rfb1 c counter seed c').mp h
  have hlt := counter.toNat_lt
  have : counter.toNat ≠ 2 ^ 32 - 1 := fun hEq =>
    hne (UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq hEq))
  omega

theorem getLocalState_fst_rfb1 (me : Participant) (stH : Nat) (tr : ExecTrace) :
    ((PersistentLocalState.getLocalState me stH : Traceful TRState).run tr).1 =
    match (tr.at? stH : Option StEntry) with
    | some ⟨⟨p, st⟩⟩ => if p = me then some st else none
    | none => none :=
  RecvDec.getLocalState_fst me stH tr

theorem at?_of_getLocalState_rfb1 {tr : ExecTrace} {me : Participant} {stH : Nat} {st : TRState}
    (h : ((PersistentLocalState.getLocalState me stH : Traceful TRState).run tr).1 = some st) :
    (tr.at? stH : Option StEntry) = some ⟨⟨me, st⟩⟩ :=
  FreshSigma.at?_eq_some_of_getLocalState_some h

private theorem at?_ext_lt_rfb1 {E : Type} [ExecTraceTypes.Has E] {t T : ExecTrace} (hle : t ≤ T)
    {j : Nat} (hj : j < t.length) : (T.at? j : Option E) = (t.at? j : Option E) := by
  have hj' : j < T.length := Nat.lt_of_lt_of_le hj (Trace.length_le t T hle)
  simp only [Trace.at?, hj, hj', ↓reduceDIte]; rw [← Trace.at_le t T j hj hle]

theorem isCurrentSnapshot_of_le_rfb1 {t T : ExecTrace} (hle : t ≤ T) {j : Nat} (hj : j < t.length)
    (h : isCurrentSnapshot T j = true) : isCurrentSnapshot t j = true := by
  have hL := Trace.length_le t T hle
  sym_zeta_simp [DY.Libsignal.TripleRatchet.isCurrentSnapshot_eq_at?] at h ⊢
  rw [at?_ext_lt_rfb1 hle hj] at h
  rcases he : (t.at? j : Option StEntry) with _ | e
  · rwa [he] at h
  · rw [he] at h; dsimp only at h ⊢; rw [List.all_eq_true] at h ⊢
    intro k hk; obtain ⟨m, hm, hkm⟩ := List.mem_range'.mp hk
    have hk' := h k (List.mem_range'.mpr ⟨m, by omega, hkm⟩)
    rwa [at?_ext_lt_rfb1 hle (show k < t.length by omega)] at hk'

theorem part_or_init_ne_of_current_rfb1 {T : ExecTrace} {j k : Nat} {q p : Participant} {s st : TRState}
    (hcur : isCurrentSnapshot T j = true) (hj : (T.at? j : Option StEntry) = some ⟨⟨q, s⟩⟩)
    (hk : (T.at? k : Option StEntry) = some ⟨⟨p, st⟩⟩) (hjk : j < k) :
    p ≠ q ∨ st.initiator ≠ s.initiator := by
  have hklt : k < T.length := by
    have := Trace.at?_eq_some_implies_length_le (EntryT := StEntry) T k; rwa [hk] at this
  sym_zeta_simp [DY.Libsignal.TripleRatchet.isCurrentSnapshot_eq_at?] at hcur
  rw [hj] at hcur; dsimp only at hcur; rw [List.all_eq_true] at hcur
  have h2 := hcur k (List.mem_range'.mpr ⟨k - (j + 1), by omega, by omega⟩)
  rw [hk] at h2; dsimp only at h2
  by_cases hpq : p = q
  · subst hpq; exact Or.inr fun hinit => by simp [hinit] at h2
  · exact Or.inl hpq

theorem sinfo_ne_of_part_or_init_ne_rfb1 {p q : Participant} {s st : TRState}
    (h : p ≠ q ∨ st.initiator ≠ s.initiator) : s.sessionInfo q ≠ st.sessionInfo p := fun heq =>
  h.elim (fun h' => h' (congrArg SessionInfo.me heq).symm)
    (fun h' => h' (congrArg SessionInfo.initiator heq).symm)

theorem decRatchetPreTr_le_rfb1 (tr : ExecTrace) (me : Participant) (st1 : TRState) (pk key : DY.Bytes) :
    tr ≤ decRatchetPreTr tr me st1 pk key :=
  Trace.le_trans _ _ _ (Trace.le_trans _ _ _ (Trace.le_trans _ _ _ (Trace.append_le _ _)
    (Trace.append_le _ _)) (Trace.append_le _ _)) (Trace.append_le _ _)

theorem decTailTr_le_rfb1 (tr_pre : ExecTrace) (me : Participant) (stateIdx : Nat)
    (st1 : TRState) (c c' : RecvChain) (pk seed pqSalt ptTerm spqr' : DY.Bytes) (n : UInt32) :
    tr_pre ≤ decTailTr tr_pre me stateIdx st1 c c' pk seed pqSalt ptTerm spqr' n :=
  Trace.le_trans _ _ _ (Trace.le_trans _ _ _ (Trace.le_trans _ _ _
    (logSkippedKeysTr_le _ _ _ _ _ _ _ tr_pre) (Trace.append_le _ _))
    (Trace.append_le _ _)) (Trace.append_le _ _)

theorem at?_stEntry_decRatchetPreTr_rfb1 (tr : ExecTrace) (me : Participant) (st1 : TRState)
    (pk key : DY.Bytes) (i : Nat) :
    ((decRatchetPreTr tr me st1 pk key).at? i : Option StEntry) = (tr.at? i : Option StEntry) := by
  unfold decRatchetPreTr
  rw [at?_append_non_entry _ _ rfl, at?_append_non_entry _ _ rfl,
      at?_append_non_entry _ _ rfl, at?_append_non_entry _ _ rfl]

theorem at?_stEntry_decTailTr_lt_rfb1 (tr_pre : ExecTrace) (me : Participant) (stateIdx : Nat)
    (st1 : TRState) (c c' : RecvChain) (pk seed pqSalt ptTerm spqr' : DY.Bytes)
    (n : UInt32) {i : Nat} (hi : i < tr_pre.length + (n.toNat - c.index.toNat) + 2) :
    ((decTailTr tr_pre me stateIdx st1 c c' pk seed pqSalt ptTerm spqr' n).at? i : Option StEntry) =
      (tr_pre.at? i : Option StEntry) := by
  unfold decTailTr; dsimp only
  have hlen := logSkippedKeysTr_length (st1.sessionInfo me) pk c.rIdx stateIdx c.chainKey c.index
    (n.toNat - c.index.toNat) tr_pre
  rw [at?_append_of_lt _ _ (by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega),
      at?_append_non_entry _ _ rfl, at?_append_non_entry _ _ rfl, at?_stEntry_logSkippedKeysTr]

theorem at?_stEntry_decTailTr_last_rfb1 (tr_pre : ExecTrace) (me : Participant) (stateIdx : Nat)
    (st1 : TRState) (c c' : RecvChain) (pk seed pqSalt ptTerm spqr' : DY.Bytes) (n : UInt32) :
    ((decTailTr tr_pre me stateIdx st1 c c' pk seed pqSalt ptTerm spqr' n).at?
        (tr_pre.length + (n.toNat - c.index.toNat) + 2) : Option StEntry) =
      some ⟨⟨me, { st1 with recv := setRecvChain st1.recv c', spqr := spqr' }⟩⟩ := by
  unfold decTailTr; dsimp only
  have hlen := logSkippedKeysTr_length (st1.sessionInfo me) pk c.rIdx stateIdx c.chainKey c.index
    (n.toNat - c.index.toNat) tr_pre
  let tr_mid := ((logSkippedKeysTr (st1.sessionInfo me) pk c.rIdx stateIdx c.chainKey c.index
    (n.toNat - c.index.toNat) tr_pre).append (⟨TREvent.Received me st1.peer pk n ptTerm⟩ : TREntry)).append
    (⟨TREvent.MessageKey (st1.sessionInfo me) .receiver seed pqSalt n c.rIdx stateIdx⟩ : TREntry)
  have hmid : tr_pre.length + (n.toNat - c.index.toNat) + 2 = tr_mid.length := by
    dsimp only [tr_mid]; simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega
  rw [hmid]; exact Trace.at?_append tr_mid _

end Symbolic.Swarm.CREF.TR
