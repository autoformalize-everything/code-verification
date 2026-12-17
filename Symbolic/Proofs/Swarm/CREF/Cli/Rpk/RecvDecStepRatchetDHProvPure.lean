/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.CREF.TR.RecvFresh -- proof-setup: allow-public-import
import DY.Trace.Basic
import DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Trace.Basic
import Symbolic.Proofs.Swarm.COMPOSED.CompPresTRExp
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Swarm.Compress.CompPres
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptNewRecTieSeedEqPure
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.TR.RecvDec

/-!
# Freshness of Ratchet Indices and Skipped-Key Usage Bounds on Reachable Traces

Proves that receiver keys and cached skipped keys above the current ratchet index are unused, and
establishes the reachable-trace invariant `TRSkippedUsedLt` bounding `SkippedKeyUsed` event handles
by the trace length.
-/

public section

cref_hide_foreign_instances
set_option autoImplicit false

namespace Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep
open Symbolic.Swarm.CREF.TR (TRRecvCountersFresh)
open DY.TraceEntryHas (proj)

cref_open
cref_open_tr

open DY DY.Libsignal DY.Libsignal.TripleRatchet
open Symbolic.Swarm.CREF Symbolic.Swarm.CREF.CliPure Symbolic.Swarm.CREF.CliPure.TR
open Symbolic.Swarm.COMPOSED.CompTrace (NetE RndE PQEvE PQStE TRStE TREvE CEvE
  eventLoggedAt_append_other eventLoggedAt_append_same)
open Symbolic.Proofs.Swarm.COMPOSED.CompStep
open Symbolic.Proofs.Swarm.Compress.CompPres (QuietAppendPres)

private theorem exists_eventLoggedAt_of_someEventOnTraceB_tr {tr : ExecTrace} {q : TREvent → Bool}
    (h : (anyEventOnTrace TREvent) tr q = true) : ∃ ev i, tr.EventLoggedAt ev i ∧ q ev = true := by
  rw [anyEventOnTrace_eq_at?, List.any_eq_true] at h
  obtain ⟨i, _, hi⟩ := h; revert hi
  cases he : (tr.at? i : Option TREntry) with
  | none => intro hi; cases hi
  | some e => intro hi; exact ⟨e.ev, i, (DY.Trace.EventLoggedAt_eq_1 _ _ _).mpr he, hi⟩

theorem receiverKeyUsedB_false_of_gt_rIdx_tr {tr : ExecTrace} {p : Participant} {st : TRState}
    (hF : TRRecvCountersFresh tr p st) {r : Nat} (hr : st.rIdx < r) (seed : DY.Bytes) (n : UInt32) :
    receiverKeyUsedB tr (st.sessionInfo p) seed n r = false := by
  rcases hb : receiverKeyUsedB tr (st.sessionInfo p) seed n r with _ | _
  · rfl
  · exfalso; unfold receiverKeyUsedB at hb
    obtain ⟨ev, i, hev, hq⟩ := exists_eventLoggedAt_of_someEventOnTraceB_tr hb
    cases ev with
    | MessageKey s' dir seed' pqSalt' n' r' pa' =>
      cases dir with
      | receiver =>
        simp only [decide_eq_true_eq] at hq; obtain ⟨rfl, _, rfl, rfl⟩ := hq
        have hle := hF.2.1 seed' pqSalt' n' r' pa' i hev; omega
      | sender => simp at hq
    | _ => simp at hq

theorem not_consumed_of_skippedKeyStored_gt_rIdx_tr {tr : ExecTrace} {p : Participant} {st : TRState}
    (hF : TRRecvCountersFresh tr p st) {r : Nat} (hr : st.rIdx < r)
    {seed pk_k seed_k : DY.Bytes} {n n_k : UInt32} {rIdx_k srcIdx_k skIdx_k : Nat}
    (hlog : tr.EventLoggedAt
      (TREvent.SkippedKeyStored (st.sessionInfo p) pk_k n_k seed_k rIdx_k srcIdx_k) skIdx_k) :
    ¬ (seed = seed_k ∧ n = n_k ∧ r = rIdx_k) := by
  rintro ⟨_, _, hEq⟩; have hle := hF.2.2.1 pk_k n_k seed_k rIdx_k srcIdx_k skIdx_k hlog; omega

@[expose] def TRSkippedUsedLt (tr : ExecTrace) : Prop :=
  ∀ s k i, tr.EventLoggedAt (TREvent.SkippedKeyUsed s k) i → k < tr.length

private theorem TRSkippedUsedLt.append_other {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace}
    {e : E} (hnone : (proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option TREntry) = none := by rfl)
    (h : TRSkippedUsedLt tr) : TRSkippedUsedLt (tr.append e) := fun s k i hi => by
  have hk := h s k i (eventLoggedAt_append_other hnone hi)
  simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega

private theorem TRSkippedUsedLt.append_tr {tr : ExecTrace} {ev : TREvent}
    (hev : ∀ s k, ev = .SkippedKeyUsed s k → k < tr.length)
    (h : TRSkippedUsedLt tr) : TRSkippedUsedLt (tr.append (TREvE ev)) := fun s k i hi => by
  rcases eventLoggedAt_append_same hi with ⟨_, hi'⟩ | ⟨_, heq⟩
  · have hk := h s k i hi'; simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega
  · have hk := hev s k heq; simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega

private theorem TRSkippedUsedLt.append_tr_ne {tr : ExecTrace} {ev : TREvent}
    (hev : ∀ s k, ev ≠ .SkippedKeyUsed s k := by intros; rintro ⟨⟩)
    (h : TRSkippedUsedLt tr) : TRSkippedUsedLt (tr.append (TREvE ev)) :=
  h.append_tr fun s k heq => absurd heq (hev s k)

private theorem TRSkippedUsedLt.decryptTail {tr : ExecTrace} (h : TRSkippedUsedLt tr)
    (me : Participant) (srcIdx : Nat) (st : TRState) (msg : TRSignalMsg) (c c' : RecvChain)
    (seed pqSalt m spqr' : DY.Bytes) (hcons : consumeMessageKey c msg.counter = some (seed, c')) :
    TRSkippedUsedLt ((decryptTailAct me srcIdx st msg c c' seed pqSalt m spqr').run tr).2.val :=
  step_decryptTail me srcIdx st msg c c' seed pqSalt m spqr' hcons h
    (fun _ _ _ _ _ _ h' => h'.append_tr_ne)
    (fun _ _ _ h' => ((h'.append_tr_ne).append_tr_ne).append_other)

theorem trSkippedUsedLt_reachable {tr : ExecTrace} (h : tr.Reachable reachability) :
    TRSkippedUsedLt tr :=
  QuietAppendPres.reachable_induction
    (fun _ _ _ hi => by simp [DY.Trace.EventLoggedAt_eq_1, Trace.at?, DY.Trace.length_eq_1] at hi)
    { net := fun _ h => h.append_other, rnd := fun _ h => h.append_other
      pqEv := fun _ _ h => h.append_other, pqSpk := fun _ _ h => h.append_other
      pqSt := fun _ _ h => h.append_other
      trExpose := fun ev htr h => h.append_tr_ne (by rintro _ _ rfl; cases htr) }
    (fun a b idH regB bh _ ih => step_aliceStart a b idH regB bh ih ih.append_other
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
        ih.append_other.append_other.append_other.append_other.append_other.append_other.append_tr_ne.append_other.append_other)
    (fun b a kh regA mh pq sp _ ih => step_bobStart b a kh regA mh pq sp ih ih.append_other
      (fun _ _ _ _ _ => ih.append_other.append_other)
      (fun _ _ _ _ _ _ _ => ih.append_other.append_other.append_other)
      fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcons _ _ _ _ _ h4 _ =>
        h4.append_other.append_tr_ne.append_tr_ne.append_other.decryptTail _ _ _ _ _ _ _ _ _ _ hcons)
    (fun me stH cLen pq _ ih => step_messageEncrypt me stH cLen pq ih
      (fun _ _ _ => ih.append_other.append_other.append_other)
      fun _ _ _ _ _ _ =>
        ih.append_other.append_other.append_other.append_tr_ne.append_tr_ne.append_other.append_other)
    (fun me stH msgH pq sp _ ih => step_messageDecrypt me stH msgH pq sp ih ih.append_other
      (fun _ _ _ _ _ ht _ =>
        ht.elim (fun h => h ▸ ih.append_other) (fun h => h ▸ ih.append_other.append_other))
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcons _ _ _ _ =>
        ih.append_other.decryptTail _ _ _ _ _ _ _ _ _ _ hcons)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hcons _ _ _ _ =>
        ih.append_other.append_other.append_tr_ne.append_tr_ne.decryptTail _ _ _ _ _ _ _ _ _ _ hcons))
    (fun me stH msgH evH pq sp tr ih => step_messageDecryptSkipped me stH msgH evH pq sp ih
      (fun _ _ _ _ _ => ih.append_other)
      fun _ _ _ s _ _ _ _ _ _ key _ _ _ _ _ _ hlog _ _ _ _ _ _ _ _ => by
        have hlt : evH < tr.length := by
          have := Trace.at?_eq_some_implies_length_le (EntryT := TREntry) tr evH
          rwa [(DY.Trace.EventLoggedAt_eq_1 _ _ _).mp hlog] at this
        have h1 : TRSkippedUsedLt ((tr.append (NetE key)).append
            (TREvE (TREvent.SkippedKeyUsed s evH))) :=
          ih.append_other.append_tr fun _ _ heq => by
            injection heq with _ hk; subst hk
            simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega
        exact h1.append_tr_ne.append_tr_ne.append_other)
    h

theorem skippedKeyUsedB_of_ge_length_tr {tr : ExecTrace} (hreach : tr.Reachable reachability)
    {k : Nat} (hle : tr.length ≤ k) : skippedKeyUsedB tr k = false := by
  have hsu := trSkippedUsedLt_reachable hreach
  rcases hb : skippedKeyUsedB tr k with _ | _
  · rfl
  · exfalso; unfold skippedKeyUsedB at hb
    obtain ⟨ev, i, hev, hq⟩ := exists_eventLoggedAt_of_someEventOnTraceB_tr hb
    cases ev with
    | SkippedKeyUsed s k' =>
      simp only [beq_iff_eq] at hq; subst hq; have hlt := hsu s k' i hev; omega
    | _ => simp at hq

end Symbolic.Swarm.CREF.CliPure.TR.RecvDecStep
