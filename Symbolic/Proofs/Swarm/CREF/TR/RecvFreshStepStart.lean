/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.RecvFreshStepPQ -- proof-setup: allow-public-import
import DY.Actions.PersistentLocalState
import DY.Actions.ProtocolEvent
import DY.Trace.Basic
import DY.Trace.Manipulation
import DY.Trace.Monad
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Monad
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.BobSessionSidInv
import Symbolic.Proofs.Swarm.CREF.TR.RecvFreshDecA
import Symbolic.Proofs.Swarm.SharedTactics

/-!
# Receiver Freshness Preservation Across Initiator Start

Establishes the store-extension lemma `rfs_RF_append_store` and proves
`trRecvFreshAll_snoc_aliceStart`: `Move.aliceStart` preserves `TRRecvFreshAll r₀` when no
session descriptor built from a fresh random draw has prior receiver events.
-/

public section

cref_hide_foreign_instances

set_option autoImplicit false

namespace Symbolic.Swarm.CREF.TR

cref_open

open DY DY.Libsignal
open DY.Libsignal.TripleRatchet (SessionInfo RecvChain TRState TREvent isCurrentSnapshot)
open Symbolic.Swarm.CREF.TR.RecvDec (StEntry TREntry at?_append_non_entry at?_append_of_lt
  isCurrentSnapshot_append_non_st getLocalState_fst getLocalState_append_stEntry_ne_or_old)
open Symbolic.Swarm.COMPOSED.CompTrace (Preserves Preserves.bind Preserves.pure mkRand)
open Symbolic.Proofs.Swarm.CREF.TR.G1.StepWP (preserves_aliceStart_at)

/-! ## Appending a State Store -/

private theorem rfs_isCurrentSnapshot_of_append_stEntry_lt (tr₀ : ExecTrace) (p : Participant)
    (st' : TRState) {idx : Nat} (hlt : idx < tr₀.length)
    (hcur : isCurrentSnapshot (tr₀.append (⟨⟨p, st'⟩⟩ : StEntry)) idx = true) :
    isCurrentSnapshot tr₀ idx = true := by
  sym_zeta_simp [DY.Libsignal.TripleRatchet.isCurrentSnapshot_eq_at?] at hcur ⊢
  rw [at?_append_of_lt tr₀ (⟨⟨p, st'⟩⟩ : StEntry) hlt] at hcur
  rcases hat : (tr₀.at? idx : Option StEntry) with _ | ⟨⟨q, st_q⟩⟩
  · rw [hat] at hcur; cases hcur
  · rw [hat] at hcur; dsimp only at hcur ⊢
    have hlen : (tr₀.append (⟨⟨p, st'⟩⟩ : StEntry)).length - (idx + 1) =
        (tr₀.length - (idx + 1)) + 1 := by
      simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega
    have hsum : (idx + 1) + 1 * (tr₀.length - (idx + 1)) = tr₀.length := by omega
    rw [hlen, List.range'_concat, hsum, List.all_append, Bool.and_eq_true] at hcur
    rw [List.all_eq_true] at hcur ⊢
    intro j hj
    have hj_lt : j < tr₀.length := by
      rw [List.mem_range'] at hj; rcases hj with ⟨i, hi, rfl⟩; omega
    have hj_step := hcur.1 j hj
    rwa [at?_append_of_lt tr₀ (⟨⟨p, st'⟩⟩ : StEntry) hj_lt] at hj_step

/-- Storing `st'` for `p` preserves `rfs_RF` when `st'` satisfies `TRRecvCountersFresh` and
`TRSkippedRIdxChainRel` on the pre-store trace. -/
theorem rfs_RF_append_store {r₀ : ProtocolSetup} {tr : ExecTrace} (p : Participant) (st' : TRState)
    (hcf' : TRRecvCountersFresh tr p st') (hsk' : TRSkippedRIdxChainRel tr p st')
    (h : rfs_RF r₀ tr) : rfs_RF r₀ (tr.append (⟨⟨p, st'⟩⟩ : StEntry)) := by
  have hev : ∀ (ev : TREvent) i,
      (tr.append (⟨⟨p, st'⟩⟩ : StEntry)).EventLoggedAt ev i → tr.EventLoggedAt ev i := fun _ i h => by
    simp only [DY.Trace.EventLoggedAt_eq_1] at h ⊢; rwa [at?_append_non_entry tr _ rfl i] at h
  have lift : ∀ {q' st''}, TRRecvCountersFresh tr q' st'' ∧ TRSkippedRIdxChainRel tr q' st'' →
      TRRecvCountersFresh (tr.append (⟨⟨p, st'⟩⟩ : StEntry)) q' st'' ∧
      TRSkippedRIdxChainRel (tr.append (⟨⟨p, st'⟩⟩ : StEntry)) q' st'' := fun ⟨hc, hs⟩ =>
    ⟨trRecvCountersFresh_of_imp (fun _ _ _ _ _ i => hev _ i) (fun _ _ _ _ _ i => hev _ i) hc,
      trSkippedRIdxChainRel_of_imp (fun _ _ _ _ _ i => hev _ i) hs⟩
  intro q idx st_q hq hget hcur
  rcases getLocalState_append_stEntry_ne_or_old (tr := tr) (fun _ => rfl) p st' q idx st_q hget with
    ⟨rfl, _, rfl⟩ | hold
  · exact lift ⟨hcf', hsk'⟩
  · have hlt : idx < tr.length := by
      rw [getLocalState_fst] at hold
      rcases h1 : (tr.at? idx : Option StEntry) with _ | ⟨⟨_, _⟩⟩
      · rw [h1] at hold; cases hold
      · have := Trace.at?_eq_some_implies_length_le (EntryT := StEntry) tr idx
        rwa [h1] at this
    exact lift (h q idx st_q hq hold (rfs_isCurrentSnapshot_of_append_stEntry_lt tr p st' hlt hcur))

/-- No receiver `MessageKey` or `SkippedKeyStored` event of descriptor `s` is logged on `tr`. -/
@[expose] def rfs_NoRecvEv (tr : ExecTrace) (s : SessionInfo) : Prop :=
  (∀ seed pqSalt n r pIdx i, ¬ tr.EventLoggedAt (TREvent.MessageKey s .receiver seed pqSalt n r pIdx) i) ∧
  (∀ pk n seed r srcIdx i, ¬ tr.EventLoggedAt (TREvent.SkippedKeyStored s pk n seed r srcIdx) i)

/-- No stored `TRState` on `tr` has session descriptor `s`. -/
@[expose] def rfs_NoStored (tr : ExecTrace) (s : SessionInfo) : Prop :=
  ∀ q j st, ((PersistentLocalState.getLocalState q j : Traceful TRState).run tr).1 = some st →
    st.sessionInfo q ≠ s

/-- Walk invariant of `aliceStart` from base length `lb`: `rfs_RF`, `lb ≤ tr.length`, and no
descriptor whose `sid` is built from a draw at index `L ≥ lb` has receiver events on `tr`. -/
def rfs_AInv (r₀ : ProtocolSetup) (lb : Nat) (tr : ExecTrace) : Prop :=
  rfs_RF r₀ tr ∧ lb ≤ tr.length ∧
  ∀ L, lb ≤ L → ∀ (rk : DY.Bytes) (s : SessionInfo),
    s.sid = DY.Concat.concat (DY.DiffieHellman.dhPk (mkRand L 32)) rk → rfs_NoRecvEv tr s

private theorem rfs_AInv_append_non {E : Type} [ExecTraceTypes.Has E] {r₀ : ProtocolSetup} {lb : Nat}
    {tr : ExecTrace} (e : E)
    (hnone_st : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option StEntry) = none)
    (hnone_tr : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option TREntry) = none)
    (h : rfs_AInv r₀ lb tr) : rfs_AInv r₀ lb (tr.append e) := by
  obtain ⟨hrf, hlen, hno⟩ := h
  have hev : ∀ (ev : TREvent) i, (tr.append e).EventLoggedAt ev i → tr.EventLoggedAt ev i := fun _ i hl => by
    simp only [DY.Trace.EventLoggedAt_eq_1] at hl ⊢; rwa [at?_append_non_entry tr e hnone_tr i] at hl
  refine ⟨rfs_RF_append_non e hnone_st hnone_tr hrf,
    Nat.le_trans hlen (DY.Trace.length_le _ _ (DY.Trace.append_le tr e)),
    fun L hL rk s hs => ⟨fun _ _ _ _ _ i hl => (hno L hL rk s hs).1 _ _ _ _ _ i (hev _ i hl),
      fun _ _ _ _ _ i hl => (hno L hL rk s hs).2 _ _ _ _ _ i (hev _ i hl)⟩⟩

private theorem rfs_AInv_append_initSession {r₀ : ProtocolSetup} {lb : Nat} {tr : ExecTrace}
    {a b : Participant} {pk1 pk2 : DY.Bytes} (h : rfs_AInv r₀ lb tr) :
    rfs_AInv r₀ lb (tr.append (⟨TREvent.InitSession a b pk1 pk2⟩ : TREntry)) := by
  obtain ⟨hrf, hlen, hno⟩ := h
  have hmk : ∀ s seed pqSalt n r pIdx i,
      (tr.append (⟨TREvent.InitSession a b pk1 pk2⟩ : TREntry)).EventLoggedAt
        (TREvent.MessageKey s .receiver seed pqSalt n r pIdx) i →
      tr.EventLoggedAt (TREvent.MessageKey s .receiver seed pqSalt n r pIdx) i := fun _ _ _ _ _ _ i hl => by
    rcases (eventLoggedAt_append_trEntry_iff tr _ _ i).mp hl with hl | ⟨_, he⟩
    · exact hl
    · cases he
  have hsk : ∀ s pk n seed r srcIdx i,
      (tr.append (⟨TREvent.InitSession a b pk1 pk2⟩ : TREntry)).EventLoggedAt
        (TREvent.SkippedKeyStored s pk n seed r srcIdx) i →
      tr.EventLoggedAt (TREvent.SkippedKeyStored s pk n seed r srcIdx) i := fun _ _ _ _ _ _ i hl => by
    rcases (eventLoggedAt_append_trEntry_iff tr _ _ i).mp hl with hl | ⟨_, he⟩
    · exact hl
    · cases he
  refine ⟨fun q idx st hq hget hcur => ?_,
    Nat.le_trans hlen (DY.Trace.length_le _ _ (DY.Trace.append_le tr _)),
    fun L hL rk s hs => ⟨fun _ _ _ _ _ i hl => (hno L hL rk s hs).1 _ _ _ _ _ i (hmk _ _ _ _ _ _ _ hl),
      fun _ _ _ _ _ i hl => (hno L hL rk s hs).2 _ _ _ _ _ i (hsk _ _ _ _ _ _ _ hl)⟩⟩
  rw [getLocalState_fst, at?_append_non_entry _ _ rfl, ← getLocalState_fst] at hget
  rw [isCurrentSnapshot_append_non_st _ _ rfl] at hcur
  obtain ⟨hcf, hskr⟩ := hrf q idx st hq hget hcur
  exact ⟨trRecvCountersFresh_of_imp (fun _ _ _ _ _ _ => hmk _ _ _ _ _ _ _)
      (fun _ _ _ _ _ _ => hsk _ _ _ _ _ _ _) hcf,
    trSkippedRIdxChainRel_of_imp (fun _ _ _ _ _ _ => hsk _ _ _ _ _ _ _) hskr⟩

theorem rfs_ainv_aliceStart {r₀ : ProtocolSetup} {lb : Nat} (a b : Participant)
    (idStateIdx regIdxB : Nat) (h : DY.Libsignal.PQXDH.BundleHandles) :
    Preserves (rfs_AInv r₀ lb) (aliceStart a b idStateIdx regIdxB h) := by
  intro tr hA
  refine preserves_aliceStart_at a b idStateIdx regIdxB h hA
    (rfs_AInv_append_non (Symbolic.Swarm.COMPOSED.CompTrace.RndE 32) rfl rfl hA)
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ => ?_
  have hstore : ∀ {tr' : ExecTrace} {stA : TRState} {L : Nat} {rk : DY.Bytes},
      lb ≤ L → stA.sid = DY.Concat.concat (DY.DiffieHellman.dhPk (mkRand L 32)) rk →
      (∀ c ∈ stA.recv, c.rIdx ≤ stA.rIdx) → (stA.recv.map RecvChain.rIdx).Nodup →
      rfs_AInv r₀ lb tr' → rfs_AInv r₀ lb (tr'.append (⟨⟨a, stA⟩⟩ : StEntry)) := by
    intro tr' stA L rk hL hsid hle hnd ⟨hrf, hlen, hno⟩
    obtain ⟨hmk, hsk⟩ := hno L hL rk (stA.sessionInfo a) hsid
    have hcf : TRRecvCountersFresh tr' a stA :=
      ⟨fun c _ => ⟨fun _ _ _ _ i hl => absurd hl (hmk _ _ _ _ _ i),
          fun _ _ _ _ i hl => absurd hl (hsk _ _ _ _ _ i)⟩,
        fun _ _ _ _ _ i hl => absurd hl (hmk _ _ _ _ _ i),
        fun _ _ _ _ _ i hl => absurd hl (hsk _ _ _ _ _ i), hle, hnd⟩
    have hskr : TRSkippedRIdxChainRel tr' a stA :=
      ⟨fun _ _ _ _ i₁ _ _ _ _ _ rIdx h₁ _ => absurd h₁ (hsk _ _ _ rIdx _ i₁),
        fun _ _ _ _ _ _ i hl => absurd hl (hsk _ _ _ _ _ i)⟩
    have hev : ∀ (ev : TREvent) i,
        (tr'.append (⟨⟨a, stA⟩⟩ : StEntry)).EventLoggedAt ev i → tr'.EventLoggedAt ev i := fun _ i hl => by
      simp only [DY.Trace.EventLoggedAt_eq_1] at hl ⊢; rwa [at?_append_non_entry _ _ rfl i] at hl
    exact ⟨rfs_RF_append_store a stA hcf hskr hrf,
      Nat.le_trans hlen (DY.Trace.length_le _ _ (DY.Trace.append_le _ _)),
      fun L' hL' rk' s hs => ⟨fun _ _ _ _ _ i hl => (hno L' hL' rk' s hs).1 _ _ _ _ _ i (hev _ i hl),
        fun _ _ _ _ _ i hl => (hno L' hL' rk' s hs).2 _ _ _ _ _ i (hev _ i hl)⟩⟩
  refine hstore (L := ((tr.append (Symbolic.Swarm.COMPOSED.CompTrace.RndE 32)).append
      (Symbolic.Swarm.COMPOSED.CompTrace.RndE 32)).length)
    (by have := hA.2.1; simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega)
    rfl (fun c hc => by
        simp only [Symbolic.Proofs.Swarm.CREF.TR.G1.StepWP.aliceInitSt, List.mem_singleton] at hc
        subst hc; exact Nat.le_refl _)
    (by simp [Symbolic.Proofs.Swarm.CREF.TR.G1.StepWP.aliceInitSt]) ?_
  exact rfs_AInv_append_non _ rfl rfl (rfs_AInv_append_initSession
    (rfs_AInv_append_non _ rfl rfl (rfs_AInv_append_non _ rfl rfl
      (rfs_AInv_append_non _ rfl rfl (rfs_AInv_append_non _ rfl rfl
        (rfs_AInv_append_non _ rfl rfl (rfs_AInv_append_non _ rfl rfl hA)))))))

/-- Trace-general `aliceStart` preservation of `rfs_RF`. -/
theorem rfs_RF_aliceStart (r₀ : ProtocolSetup) (tr : ExecTrace) (a b : Participant)
    (idStateIdx regIdxB : Nat) (bh : DY.Libsignal.PQXDH.BundleHandles) (h : rfs_RF r₀ tr)
    (hA : ∀ L, tr.length ≤ L → ∀ (rk : DY.Bytes) (s : SessionInfo),
      s.sid = DY.Concat.concat (DY.DiffieHellman.dhPk (mkRand L 32)) rk → rfs_NoRecvEv tr s) :
    rfs_RF r₀ ((aliceStart a b idStateIdx regIdxB bh).run tr).2.val :=
  (rfs_ainv_aliceStart a b idStateIdx regIdxB bh tr ⟨h, Nat.le_refl _, hA⟩).1

/-- `Move.aliceStart` preserves `TRRecvFreshAll r₀` when no session descriptor built from a draw
at index `L ≥ (runTraceMoves r₀ ms).length` has prior receiver events (`trRecvSid_fresh_alice`). -/
theorem trRecvFreshAll_snoc_aliceStart (r₀ : ProtocolSetup) (ms : List Move) (a b : Participant)
    (idStateIdx regIdxB : Nat) (bh : DY.Libsignal.PQXDH.BundleHandles) (shown : Nat)
    (h : TRRecvFreshAll r₀ ms)
    (hA : ∀ L, (runTraceMoves r₀ ms).length ≤ L → ∀ (rk : DY.Bytes) (s : SessionInfo),
      s.sid = DY.Concat.concat (DY.DiffieHellman.dhPk (mkRand L 32)) rk →
      rfs_NoRecvEv (runTraceMoves r₀ ms) s) :
    TRRecvFreshAll r₀ (ms ++ [Move.aliceStart a b idStateIdx regIdxB bh shown]) := by
  rw [rfs_RF_iff, runTrace_snoc]
  exact (Preserves.bind (rfs_ainv_aliceStart a b idStateIdx regIdxB bh) (fun _ => Preserves.pure _)
    _ ⟨h, Nat.le_refl _, hA⟩).1

end Symbolic.Swarm.CREF.TR
