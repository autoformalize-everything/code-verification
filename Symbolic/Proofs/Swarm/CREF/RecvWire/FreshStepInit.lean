/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import DY.ALaCarte.Basic
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
import DY.Actions.Random
public import Symbolic.Proofs.Swarm.CREF.TR.RecvDec -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.TR.RecvFresh -- proof-setup: allow-public-import
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.BobRecBaseKeyTR
import Symbolic.Proofs.Swarm.CREF.TR.RecvFreshDecA
import Symbolic.Proofs.Swarm.CREF.TR.RecvFreshDecB1
import Symbolic.Proofs.Swarm.CREF.TR.RecvHistStepTR2
public import Symbolic.Proofs.Swarm.Compress.CompPres -- proof-setup: allow-public-import
import VCVio.Prelude.Core
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.Random
import Symbolic.Proofs.Swarm.SharedLowHelpers
import Symbolic.Proofs.Swarm.SharedTactics
import Symbolic.Proofs.DyWP.ComposedWP

/-!
# `TRRecvFreshAll` Initialization and Single-Move Preservation

Proves `trRecvFreshAll_nil` on the initial setup trace and single-move preservation of
`TRRecvFreshAllAt` across `decryptSkipped`, `decrypt`, `encrypt`, `encryptFail`, and all
non-setup actions via `CompPres.NonSetupAppendPres`.
-/

public section

set_option autoImplicit false
set_option linter.unusedVariables false

cref_hide_foreign_instances

namespace Symbolic.Swarm.CREF.TR

open DY.PersistentGlobalState (storeGlobalState_eq_1)
open DY.PersistentLocalState (storeLocalState_eq_1)
open DY.ProtocolEvent (logEvent_eq_1)
open DY.TraceEntryHas (proj)

cref_open

open DY DY.Libsignal DY.Libsignal.Composed
open DY.Libsignal.Composed.Refinement
open DY.Libsignal.TripleRatchet (TRState TREvent TRSignalMsg isCurrentSnapshot receiveSignalMsg
  ensureReceiverChain verifyMacAndDecrypt logSkippedKeys logMessageKeyAndStore messageDecrypt
  messageDecryptSkipped messageEncrypt messageEncryptAbort exposeKey exposeSpqr exposeSkipped
  guardTrace SessionInfo KeyDir KeyComponent RecvChain findRecvChain setRecvChain
  consumeMessageKey x25519LowOrder kdfCk)
open Symbolic.Swarm.CREF.TR.RecvDec (StEntry TREntry logSkippedKeysTr decSkippedTr decTailTr
  decRatchetPreTr trDhRatchetState at?_append_of_lt at?_eq_none_of_le at?_append_non_entry
  isCurrentSnapshot_append_non_st getLocalState_fst getLocalState_snd run_bind_pure_val
  getLocalState_append_stEntry_ne_or_old logSkippedKeysTr_le decSkippedTr_length decTailTr_length)
open Symbolic.Proofs.Swarm.Compress.CompPres (NonSetupAppendPres)

/-- `TRRecvFreshAll` holds on the initial setup trace since `setupTrace r₀` stores no `TRState`
snapshots. -/
theorem trRecvFreshAll_nil (r₀ : ProtocolSetup) : TRRecvFreshAll r₀ [] := fun q stateIdx st _ hst _ =>
  False.elim (RecvHistStep2.traceStatesP_at?_st
    (RecvHistStep2.traceStatesP_setupTrace (P := fun _ => False) r₀) (at?_of_getLocalState_rfb1 hst))

/-- Trace-indexed form of `TRRecvFreshAll`. -/
@[expose] def TRRecvFreshAllAt (r₀ : ProtocolSetup) (tr : ExecTrace) : Prop :=
  ∀ q stateIdx st, (q = r₀.alice ∨ q = r₀.bob) →
    ((PersistentLocalState.getLocalState q stateIdx : Traceful TRState).run tr).1 = some st →
    isCurrentSnapshot tr stateIdx = true →
    TRRecvCountersFresh tr q st ∧ TRSkippedRIdxChainRel tr q st

private theorem trRecvCountersFresh_append_non {E : Type} [ExecTraceTypes.Has E]
    {tr : ExecTrace} (e : E) (hnone : (proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option TREntry) = none)
    {p : Participant} {st : TRState} (h : TRRecvCountersFresh tr p st) :
    TRRecvCountersFresh (tr.append e) p st :=
  trRecvCountersFresh_of_imp (fun _ _ _ _ _ i hev => (eventLoggedAt_append_non_tr_rfb1 tr e hnone _ i).mp hev)
    (fun _ _ _ _ _ i hev => (eventLoggedAt_append_non_tr_rfb1 tr e hnone _ i).mp hev) h

private theorem trSkippedRIdxChainRel_append_non {E : Type} [ExecTraceTypes.Has E]
    {tr : ExecTrace} (e : E) (hnone : (proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option TREntry) = none)
    {p : Participant} {st : TRState} (h : TRSkippedRIdxChainRel tr p st) :
    TRSkippedRIdxChainRel (tr.append e) p st :=
  trSkippedRIdxChainRel_of_imp (fun _ _ _ _ _ i hev => (eventLoggedAt_append_non_tr_rfb1 tr e hnone _ i).mp hev) h

theorem trRecvFreshAllAt_append_non {E : Type} [ExecTraceTypes.Has E] {r₀ : ProtocolSetup}
    {tr : ExecTrace} (e : E)
    (hnone_st : (proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option StEntry) = none)
    (hnone_tr : (proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option TREntry) = none)
    (h : TRRecvFreshAllAt r₀ tr) : TRRecvFreshAllAt r₀ (tr.append e) := fun q stateIdx st hq hget hcur => by
  rw [getLocalState_fst, at?_append_non_entry _ e hnone_st, ← getLocalState_fst] at hget
  rw [isCurrentSnapshot_append_non_st _ e hnone_st] at hcur
  obtain ⟨hcf, hsk⟩ := h q stateIdx st hq hget hcur
  exact ⟨trRecvCountersFresh_append_non e hnone_tr hcf, trSkippedRIdxChainRel_append_non e hnone_tr hsk⟩

private theorem trRecvCountersFresh_append_tr_other {tr : ExecTrace} {ev : TREvent}
    {p : Participant} {st : TRState}
    (hNoMK : ∀ seed pqSalt n r pIdx, ev ≠ TREvent.MessageKey (st.sessionInfo p) .receiver seed pqSalt n r pIdx)
    (hNoSK : ∀ pk n seed r srcIdx, ev ≠ TREvent.SkippedKeyStored (st.sessionInfo p) pk n seed r srcIdx)
    (hFresh : TRRecvCountersFresh tr p st) :
    TRRecvCountersFresh (tr.append (⟨ev⟩ : TREntry)) p st :=
  trRecvCountersFresh_of_imp
    (fun _ _ _ _ _ i hl => ((eventLoggedAt_append_trEntry_iff_rfb1 tr ⟨ev⟩ _ i).mp hl).elim id fun ⟨_, h⟩ =>
      False.elim (hNoMK _ _ _ _ _ h))
    (fun _ _ _ _ _ i hl => ((eventLoggedAt_append_trEntry_iff_rfb1 tr ⟨ev⟩ _ i).mp hl).elim id fun ⟨_, h⟩ =>
      False.elim (hNoSK _ _ _ _ _ h))
    hFresh

theorem trRecvFreshAllAt_append_tr_other {r₀ : ProtocolSetup} {tr : ExecTrace} (ev : TREvent)
    (hNoMK : ∀ sinfo seed pqSalt n r pIdx, ev ≠ TREvent.MessageKey sinfo .receiver seed pqSalt n r pIdx)
    (hNoSK : ∀ sinfo pk n seed r srcIdx, ev ≠ TREvent.SkippedKeyStored sinfo pk n seed r srcIdx)
    (h : TRRecvFreshAllAt r₀ tr) : TRRecvFreshAllAt r₀ (tr.append (⟨ev⟩ : TREntry)) :=
  fun q stateIdx st hq hget hcur => by
    rw [getLocalState_fst, at?_append_non_entry _ (⟨ev⟩ : TREntry) rfl, ← getLocalState_fst] at hget
    rw [isCurrentSnapshot_append_non_st _ (⟨ev⟩ : TREntry) rfl] at hcur
    obtain ⟨hcf, hsk⟩ := h q stateIdx st hq hget hcur
    exact ⟨trRecvCountersFresh_append_tr_other (hNoMK _) (hNoSK _) hcf,
      trSkippedRIdxChainRel_of_imp (fun _ _ _ _ _ i hl =>
        ((eventLoggedAt_append_trEntry_iff_rfb1 tr ⟨ev⟩ _ i).mp hl).elim id fun ⟨_, h⟩ =>
          False.elim (hNoSK _ _ _ _ _ _ h)) hsk⟩

theorem trRecvFreshAllAt_nonSetup (r₀ : ProtocolSetup) :
    NonSetupAppendPres (TRRecvFreshAllAt r₀) where
  net := fun _ => trRecvFreshAllAt_append_non _ rfl rfl
  rnd := fun _ => trRecvFreshAllAt_append_non _ rfl rfl
  pqEv := fun _ _ => trRecvFreshAllAt_append_non _ rfl rfl
  trExpose := fun ev hev => trRecvFreshAllAt_append_tr_other ev
    (fun _ _ _ _ _ _ h => by subst h; exact hev)
    (fun _ _ _ _ _ _ h => by subst h; exact hev)

/-! ## Generic Reachability, Frame, and Read-Only Bind Helpers -/

private theorem isCurrentSnapshot_of_mk_reachable {tr T : ExecTrace} {me : Participant}
    {stateIdx mkIdx rIdx : Nat} {st : TRState} {s : SessionInfo} {dir : KeyDir}
    {seed pqSalt : DY.Bytes} {n : UInt32}
    (hst : ((PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 = some st)
    (hle : tr ≤ T) (hlen : tr.length ≤ mkIdx)
    (hlog : T.EventLoggedAt (TREvent.MessageKey s dir seed pqSalt n rIdx stateIdx) mkIdx)
    (hreach : T.Reachable reachability) :
    isCurrentSnapshot tr stateIdx = true := by
  have hat_st := at?_of_getLocalState_rfb1 hst
  have hplt : stateIdx < tr.length := by
    have := Trace.at?_eq_some_implies_length_le (EntryT := StEntry) tr stateIdx
    rw [hat_st] at this; exact this
  exact isCurrentSnapshot_of_isCurrentSnapshotBefore hle hlen hplt
    (messageKeyCurrentInv_reachable hreach s dir seed pqSalt n rIdx stateIdx mkIdx hlog (by omega))

private theorem trRecvFreshAllAt_of_step {r₀ : ProtocolSetup} {tr T : ExecTrace}
    {p : Participant} {st' : TRState} {k : Nat} (hFreshAll : TRRecvFreshAllAt r₀ tr)
    (hle : tr ≤ T) (hTlen : T.length = k + 1) (hk_at : (T.at? k : Option StEntry) = some ⟨⟨p, st'⟩⟩)
    (hlt_at : ∀ j < k, (T.at? j : Option StEntry) = (tr.at? j : Option StEntry))
    (hnew : (p = r₀.alice ∨ p = r₀.bob) → TRRecvCountersFresh T p st' ∧ TRSkippedRIdxChainRel T p st')
    (hold : ∀ q (s : TRState), (p ≠ q ∨ st'.initiator ≠ s.initiator) →
      (∀ seed' pqSalt' n' r' pIdx' i,
        T.EventLoggedAt (TREvent.MessageKey (s.sessionInfo q) .receiver seed' pqSalt' n' r' pIdx') i →
        tr.EventLoggedAt (TREvent.MessageKey (s.sessionInfo q) .receiver seed' pqSalt' n' r' pIdx') i) ∧
      (∀ pk' n' seed' r' src' i,
        T.EventLoggedAt (TREvent.SkippedKeyStored (s.sessionInfo q) pk' n' seed' r' src') i →
        tr.EventLoggedAt (TREvent.SkippedKeyStored (s.sessionInfo q) pk' n' seed' r' src') i)) :
    TRRecvFreshAllAt r₀ T := fun q j s hq_mem hget hcurj => by
  have hget' := at?_of_getLocalState_rfb1 hget
  have hjlt : j < T.length := by
    have := Trace.at?_eq_some_implies_length_le (EntryT := StEntry) T j; rw [hget'] at this; exact this
  by_cases hjk : j = k
  · subst hjk; rw [hk_at] at hget'
    injection hget' with h1; injection h1 with h2; injection h2 with hqp hs_eq
    subst hqp; subst hs_eq; exact hnew hq_mem
  · have hjk_lt : j < k := by omega
    have hj_tr : (tr.at? j : Option StEntry) = some ⟨⟨q, s⟩⟩ := (hlt_at j hjk_lt).symm.trans hget'
    have hjlt₀ : j < tr.length := by
      have := Trace.at?_eq_some_implies_length_le (EntryT := StEntry) tr j; rw [hj_tr] at this; exact this
    obtain ⟨hcf_q, hrel_q⟩ := hFreshAll q j s hq_mem (by rw [getLocalState_fst_rfb1, hj_tr]; simp)
      (isCurrentSnapshot_of_le_rfb1 hle hjlt₀ hcurj)
    obtain ⟨hmk, hsk⟩ := hold q s (part_or_init_ne_of_current_rfb1 hcurj hget' hk_at hjk_lt)
    exact ⟨trRecvCountersFresh_of_imp hmk hsk hcf_q, trSkippedRIdxChainRel_of_imp hsk hrel_q⟩

private theorem bind_ro {α β : Type} {P : ExecTrace → Prop} {f : Traceful α}
    {k : α → Traceful β} {tr : ExecTrace}
    (hro : (f.run tr).2.val = tr) (hP : P tr)
    (hk : ∀ a, (f.run tr).1 = some a → ((k a).run tr).2.val.Reachable reachability →
      P ((k a).run tr).2.val)
    (hreach : ((f >>= k).run tr).2.val.Reachable reachability) :
    P ((f >>= k).run tr).2.val := by
  rw [RecvHistStep2.run_bind_snd, hro] at hreach ⊢
  rcases hf : (f.run tr).1 with _ | a
  · exact hP
  · rw [hf] at hreach; exact hk a hf hreach

private theorem genRand_run (n : Nat) (tr : ExecTrace) :
    ((DY.Random.genRand n).run tr).1 = some (randTerm tr.length n) ∧
    ((DY.Random.genRand n).run tr).2.val = tr.append (⟨n⟩ : DY.Random.ExecEntryT) := by
  simp only [DY.Random.genRand_eq_1, DY.appendEntry_eq_1, Traceful.run_bind, Traceful.run_mk,
    Traceful.run_pure, randTerm, and_self]

private theorem sendMessage_run (msg : DY.Bytes) (tr : ExecTrace) :
    ((DY.Network.sendMessage msg).run tr).1 = some tr.length ∧
    ((DY.Network.sendMessage msg).run tr).2.val = tr.append (⟨msg⟩ : DY.Network.ExecEntryT) := by
  simp only [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, Traceful.run_mk, and_self]

private theorem receiveMessage_snd (idx : Nat) (tr : ExecTrace) :
    ((DY.Network.receiveMessage idx).run tr).2.val = tr := by
  rw [DY.Network.receiveMessage_eq_1, RecvHistStep2.run_bind_snd]
  have hge : ((DY.getEntry idx : Traceful DY.Network.ExecEntryT).run tr).2.val = tr := by
    rw [DY.getEntry_eq_1, Traceful.run_mk]
  rcases ((DY.getEntry idx : Traceful DY.Network.ExecEntryT).run tr).1 <;>
    simp only [Traceful.run_pure, hge]

private theorem verifyMacAndDecrypt_snd (st : TRState) (msg : TRSignalMsg)
    (pqSalt seed : DY.Bytes) (tr : ExecTrace) :
    ((verifyMacAndDecrypt st msg pqSalt seed).run tr).2.val = tr := by
  have hg : ∀ (p : Prop) [Decidable p], ((_root_.guard p : Traceful Unit).run tr).2.val = tr := by
    intro p _; unfold _root_.guard; split <;> simp only [Traceful.run_pure, Traceful.run_failure]
  unfold verifyMacAndDecrypt; rw [RecvHistStep2.run_bind_snd, hg]
  rcases ((_root_.guard _ : Traceful Unit).run tr).1 with _ | ⟨⟩
  · rfl
  · dsimp only [liftM, MonadLiftT.monadLift, MonadLift.monadLift]; rw [Traceful.run_mk]

private theorem bind_dec_prefix {P : ExecTrace → Prop} {st1 : TRState} {msg : TRSignalMsg}
    {key seed : DY.Bytes} {pqIdx : Nat} {tr : ExecTrace}
    {k : DY.Bytes → DY.Bytes → Traceful Nat}
    (hFk : P (tr.append (⟨key⟩ : Network.ExecEntryT)))
    (hk : ∀ pqSalt ptTerm,
      ((k pqSalt ptTerm).run (tr.append (⟨key⟩ : Network.ExecEntryT))).2.val.Reachable reachability →
      P ((k pqSalt ptTerm).run (tr.append (⟨key⟩ : Network.ExecEntryT))).2.val)
    (hreach : ((DY.Network.sendMessage key >>= fun _ =>
        DY.Network.receiveMessage pqIdx >>= fun pqSalt =>
        verifyMacAndDecrypt st1 msg pqSalt seed >>= fun ptTerm =>
        k pqSalt ptTerm).run tr).2.val.Reachable reachability) :
    P ((DY.Network.sendMessage key >>= fun _ =>
        DY.Network.receiveMessage pqIdx >>= fun pqSalt =>
        verifyMacAndDecrypt st1 msg pqSalt seed >>= fun ptTerm =>
        k pqSalt ptTerm).run tr).2.val := by
  rw [RecvHistStep2.run_bind_snd, (sendMessage_run key tr).1, (sendMessage_run key tr).2] at hreach ⊢
  dsimp only at hreach ⊢
  exact bind_ro (receiveMessage_snd ..) hFk (fun pqSalt _ =>
    bind_ro (verifyMacAndDecrypt_snd ..) hFk fun ptTerm _ => hk pqSalt ptTerm) hreach

/-! ## `Move.decryptSkipped` Freshness Preservation -/

private theorem trRecvFreshAllAt_decSkippedTr {r₀ : ProtocolSetup} {tr : ExecTrace}
    {p : Participant} {stateIdx skIdx rIdx srcIdx : Nat} {st : TRState}
    {pk seed key pqSalt ptTerm spqr' : DY.Bytes} {n : UInt32}
    (hFreshAll : TRRecvFreshAllAt r₀ tr)
    (hst : ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run tr).1 = some st)
    (hsk : tr.EventLoggedAt (TREvent.SkippedKeyStored (st.sessionInfo p) pk n seed rIdx srcIdx) skIdx)
    (hreach : (decSkippedTr tr p stateIdx skIdx rIdx srcIdx st pk seed key pqSalt ptTerm spqr' n).Reachable
      reachability) :
    TRRecvFreshAllAt r₀ (decSkippedTr tr p stateIdx skIdx rIdx srcIdx st pk seed key pqSalt ptTerm spqr' n) := by
  let tr2 := ((tr.append (⟨key⟩ : Network.ExecEntryT)).append
    (⟨TREvent.SkippedKeyUsed (st.sessionInfo p) skIdx⟩ : TREntry)).append
    (⟨TREvent.Received p st.peer pk n ptTerm⟩ : TREntry)
  have hcur := isCurrentSnapshot_of_mk_reachable (mkIdx := tr2.length) hst (by unfold decSkippedTr; dy_le)
    (Trace.length_le _ _ (by dy_le))
    (by rw [DY.Trace.EventLoggedAt_eq_1]; unfold decSkippedTr; dsimp only
        rw [at?_append_non_entry _ _ rfl]; exact Trace.at?_append tr2 _) hreach
  have hsk_iff : ∀ {sinfo pk' n' seed' r' src' i},
      (decSkippedTr tr p stateIdx skIdx rIdx srcIdx st pk seed key pqSalt ptTerm spqr' n).EventLoggedAt
        (TREvent.SkippedKeyStored sinfo pk' n' seed' r' src') i →
      tr.EventLoggedAt (TREvent.SkippedKeyStored sinfo pk' n' seed' r' src') i := by
    intro _ _ _ _ _ _ _ hl
    unfold decSkippedTr at hl; dsimp only at hl
    rw [eventLoggedAt_append_non_tr_rfb1 _ _ rfl, eventLoggedAt_append_trEntry_iff_rfb1,
        eventLoggedAt_append_trEntry_iff_rfb1, eventLoggedAt_append_trEntry_iff_rfb1,
        eventLoggedAt_append_non_tr_rfb1 _ _ rfl] at hl
    rcases hl with (((h | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩) <;> first | exact h | nomatch h
  refine trRecvFreshAllAt_of_step hFreshAll (by unfold decSkippedTr; dy_le) (decSkippedTr_length ..)
    (by unfold decSkippedTr; dsimp only
        have hm : tr.length + 4 = (tr2.append
            (⟨TREvent.MessageKey (st.sessionInfo p) .receiver seed pqSalt n rIdx stateIdx⟩ : TREntry)).length := by
          simp only [tr2, DY.Trace.append_eq_1, DY.Trace.length_eq_2]
        rw [hm]; exact Trace.at?_append _ _)
    (fun j hj => by
      unfold decSkippedTr; dsimp only
      rw [at?_append_of_lt _ _ (by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega),
          at?_append_non_entry _ _ rfl, at?_append_non_entry _ _ rfl,
          at?_append_non_entry _ _ rfl, at?_append_non_entry _ _ rfl])
    (fun hq => by
      obtain ⟨hcf, hrel⟩ := hFreshAll p stateIdx st hq hst hcur
      have h3 : TRRecvCountersFresh tr2 p st :=
        trRecvCountersFresh_append_tr_other (fun _ _ _ _ _ h => by nomatch h) (fun _ _ _ _ _ h => by nomatch h)
          (trRecvCountersFresh_append_tr_other (fun _ _ _ _ _ h => by nomatch h) (fun _ _ _ _ _ h => by nomatch h)
            (trRecvCountersFresh_append_non _ rfl hcf))
      rcases h3 with ⟨hF1, hF2a, hF2b, hF3, hF4⟩; rcases hcf with ⟨hF1_0, _, hF2b_0, _, _⟩
      refine ⟨?_, trSkippedRIdxChainRel_of_imp (fun _ _ _ _ _ _ h => hsk_iff h) hrel⟩
      change TRRecvCountersFresh (decSkippedTr tr p stateIdx skIdx rIdx srcIdx st pk seed key pqSalt ptTerm spqr' n) p st
      unfold decSkippedTr; dsimp only
      refine trRecvCountersFresh_append_non _ rfl ⟨?_, ?_, ?_, hF3, hF4⟩
      · intro c hc; refine ⟨fun _ _ _ _ i hl => ?_, fun _ _ _ _ i hl => ?_⟩
        · rcases (eventLoggedAt_append_trEntry_iff_rfb1 _ _ _ i).mp hl with h | ⟨_, heq⟩
          · exact (hF1 c hc).1 _ _ _ _ i h
          · injection heq with _ _ hs hp hn hr _; subst hs hp hn hr; exact (hF1_0 c hc).2 pk n seed srcIdx skIdx hsk
        · rcases (eventLoggedAt_append_trEntry_iff_rfb1 _ _ _ i).mp hl with h | ⟨_, h⟩
          · exact (hF1 c hc).2 _ _ _ _ i h
          · nomatch h
      · intro _ _ _ _ _ i hl
        rcases (eventLoggedAt_append_trEntry_iff_rfb1 _ _ _ i).mp hl with h | ⟨_, heq⟩
        · exact hF2a _ _ _ _ _ i h
        · injection heq with _ _ _ _ _ hr _; subst hr; exact hF2b_0 pk n seed rIdx srcIdx skIdx hsk
      · intro _ _ _ _ _ i hl
        rcases (eventLoggedAt_append_trEntry_iff_rfb1 _ _ _ i).mp hl with h | ⟨_, h⟩
        · exact hF2b _ _ _ _ _ i h
        · nomatch h)
    (fun q s hpi =>
      ⟨fun _ _ _ _ _ _ hl => by
         unfold decSkippedTr at hl; dsimp only at hl
         rw [eventLoggedAt_append_non_tr_rfb1 _ _ rfl, eventLoggedAt_append_trEntry_iff_rfb1,
             eventLoggedAt_append_trEntry_iff_rfb1, eventLoggedAt_append_trEntry_iff_rfb1,
             eventLoggedAt_append_non_tr_rfb1 _ _ rfl] at hl
         rcases hl with (((h | ⟨_, h⟩) | ⟨_, h⟩) | ⟨_, h⟩)
         · exact h
         · nomatch h
         · nomatch h
         · injection h with hs; exact False.elim (sinfo_ne_of_part_or_init_ne_rfb1 hpi hs.symm),
       fun _ _ _ _ _ _ hl => hsk_iff hl⟩)

theorem trRecvFreshAllAt_decryptSkipped_next
    {r₀ : ProtocolSetup} {tr : ExecTrace} {me : Participant}
    {stateIdx msgIdx skIdx pqIdx : Nat} {spqrMsgIdx : UInt32} {wrapped : Bool}
    (hreach : ((Move.decryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped).next tr).Reachable
      reachability)
    (hFreshAll : TRRecvFreshAllAt r₀ tr) :
    TRRecvFreshAllAt r₀ ((Move.decryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx wrapped).next tr) := by
  revert hreach; unfold Move.next Move.act; rw [run_bind_pure_val]; unfold messageDecryptSkipped
  intro hreach
  refine bind_ro (getLocalState_snd ..) hFreshAll (fun st hst =>
    bind_ro (_root_.Symbolic.Proofs.Swarm.SharedLowHelpers.receiveSignalMsg_snd ..) hFreshAll fun msg _ =>
    bind_ro (by rw [DY.getEntry_eq_1, Traceful.run_mk]) hFreshAll fun (e : TREntry) hev => ?_) hreach
  rcases e with ⟨ev⟩; cases ev with
  | SkippedKeyStored s pk n seed rIdx srcIdx =>
    refine bind_ro (by unfold _root_.guard; split <;> simp only [Traceful.run_pure, Traceful.run_failure])
      hFreshAll fun _ hg => ?_
    obtain ⟨rfl, rfl, rfl, _⟩ : s = st.sessionInfo me ∧ pk = msg.ratchetKey ∧ n = msg.counter ∧
        (TripleRatchet.findRecvChain st.toDRState.recv pk).isSome = true := by
      unfold _root_.guard at hg; split at hg
      · assumption
      · simp [Traceful.run_failure] at hg
    refine bind_ro (by unfold guardTrace; rw [Traceful.run_mk]) hFreshAll fun _ _ => ?_
    rcases Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx with _ | ⟨spqr', key⟩
    · intro _; rw [Traceful.run_failure]; exact hFreshAll
    · exact bind_dec_prefix (trRecvFreshAllAt_append_non (⟨key⟩ : Network.ExecEntryT) rfl rfl hFreshAll)
        fun pqSalt ptTerm => by
          unfold logMessageKeyAndStore
          simp only [logEvent_eq_1, storeLocalState_eq_1, storeGlobalState_eq_1, DY.appendEntry_eq_1,
            Traceful.run_bind, Traceful.run_mk, Traceful.run_pure]
          have hsk : tr.EventLoggedAt (TREvent.SkippedKeyStored (st.sessionInfo me) msg.ratchetKey
              msg.counter seed rIdx srcIdx) skIdx := by
            rw [DY.Trace.EventLoggedAt_eq_1]; simpa [DY.getEntry_eq_1, Traceful.run_mk] using hev
          exact fun hreach => trRecvFreshAllAt_decSkippedTr hFreshAll hst hsk hreach
  | _ => intro _; dsimp only; rw [Traceful.run_failure]; exact hFreshAll

/-! ## `Move.decrypt` Freshness Preservation -/

private theorem trRecvFreshAllAt_decTailTr {r₀ : ProtocolSetup} {tr tr_pre : ExecTrace}
    {p : Participant} {stateIdx : Nat} {st₀ st1 : TRState} {c c' : RecvChain}
    {pk seed pqSalt ptTerm spqr' : DY.Bytes} {n : UInt32}
    (hFreshAll : TRRecvFreshAllAt r₀ tr) (hle_pre : tr ≤ tr_pre)
    (hst : ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run tr).1 = some st₀)
    (hlt_pre : ∀ j, (tr_pre.at? j : Option StEntry) = (tr.at? j : Option StEntry))
    (hmk_pre : ∀ {s seed' pqSalt' n' r' pIdx' i},
      tr_pre.EventLoggedAt (TREvent.MessageKey s .receiver seed' pqSalt' n' r' pIdx') i →
      tr.EventLoggedAt (TREvent.MessageKey s .receiver seed' pqSalt' n' r' pIdx') i)
    (hsk_pre : ∀ {s pk' n' seed' r' src' i},
      tr_pre.EventLoggedAt (TREvent.SkippedKeyStored s pk' n' seed' r' src') i →
      tr.EventLoggedAt (TREvent.SkippedKeyStored s pk' n' seed' r' src') i)
    (hnew : (p = r₀.alice ∨ p = r₀.bob) → isCurrentSnapshot tr stateIdx = true →
      TRRecvCountersFresh (decTailTr tr_pre p stateIdx st1 c c' pk seed pqSalt ptTerm spqr' n) p
        { st1 with recv := setRecvChain st1.recv c', spqr := spqr' } ∧
      TRSkippedRIdxChainRel (decTailTr tr_pre p stateIdx st1 c c' pk seed pqSalt ptTerm spqr' n) p
        { st1 with recv := setRecvChain st1.recv c', spqr := spqr' })
    (hreach : (decTailTr tr_pre p stateIdx st1 c c' pk seed pqSalt ptTerm spqr' n).Reachable reachability) :
    TRRecvFreshAllAt r₀ (decTailTr tr_pre p stateIdx st1 c c' pk seed pqSalt ptTerm spqr' n) := by
  let tr_rcv := (logSkippedKeysTr (st1.sessionInfo p) pk c.rIdx stateIdx c.chainKey c.index
    (n.toNat - c.index.toNat) tr_pre).append (⟨TREvent.Received p st1.peer pk n ptTerm⟩ : TREntry)
  have hle_tail := decTailTr_le_rfb1 tr_pre p stateIdx st1 c c' pk seed pqSalt ptTerm spqr' n
  have hcur := isCurrentSnapshot_of_mk_reachable (mkIdx := tr_rcv.length) hst
    (Trace.le_trans _ _ _ hle_pre hle_tail)
    (Trace.length_le _ _ (Trace.le_trans _ _ _ hle_pre
      (Trace.le_trans _ _ _ (logSkippedKeysTr_le ..) (Trace.append_le _ _))))
    (by rw [DY.Trace.EventLoggedAt_eq_1]; unfold decTailTr; dsimp only
        rw [at?_append_non_entry _ _ rfl]; exact Trace.at?_append tr_rcv _) hreach
  refine trRecvFreshAllAt_of_step hFreshAll (Trace.le_trans _ _ _ hle_pre hle_tail) (decTailTr_length ..)
    (at?_stEntry_decTailTr_last_rfb1 ..)
    (fun j hj => by rw [at?_stEntry_decTailTr_lt_rfb1 _ _ _ _ _ _ _ _ _ _ _ _ hj, hlt_pre])
    (fun hq => hnew hq hcur)
    (fun q s hpi =>
      ⟨fun _ _ _ _ _ _ hl => (eventLoggedAt_decTailTr_messageKey_rfb1 hl).elim hmk_pre
          (fun ⟨h, _⟩ => False.elim (sinfo_ne_of_part_or_init_ne_rfb1 hpi h)),
       fun _ _ _ _ _ _ hl => (eventLoggedAt_decTailTr_skippedKeyStored_rfb1 hl).elim hsk_pre
          (fun ⟨_, _, h, _⟩ => False.elim (sinfo_ne_of_part_or_init_ne_rfb1 hpi h))⟩)

theorem trRecvFreshAllAt_decrypt_next
    {r₀ : ProtocolSetup} {tr : ExecTrace} {me : Participant}
    {stateIdx msgIdx pqIdx : Nat} {spqrMsgIdx : UInt32} {wrapped : Bool}
    (hNodup : ∀ st,
      ((PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr).1 = some st →
      (st.recv.map RecvChain.ratchetKey).Nodup)
    (hreach : ((Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped).next tr).Reachable reachability)
    (hFreshAll : TRRecvFreshAllAt r₀ tr) :
    TRRecvFreshAllAt r₀ ((Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped).next tr) := by
  revert hreach; unfold Move.next Move.act; rw [run_bind_pure_val]
  sym_zeta_simp [DY.Libsignal.TripleRatchet.messageDecrypt_eq_inline]
  intro hreach
  refine bind_ro (getLocalState_snd ..) hFreshAll (fun st hst =>
    bind_ro (_root_.Symbolic.Proofs.Swarm.SharedLowHelpers.receiveSignalMsg_snd ..) hFreshAll fun msg _ => ?_) hreach
  have hNodupRk := hNodup st hst
  have hlog : ∀ ev tr', ((ProtocolEvent.logEvent ev).run tr').1 = some () ∧
      ((ProtocolEvent.logEvent ev).run tr').2.val = tr'.append (⟨ev⟩ : TREntry) := fun ev tr' => by
    simp only [logEvent_eq_1, DY.appendEntry_eq_1, Traceful.run_bind, Traceful.run_mk, Traceful.run_pure, and_self]
  rcases hfind : findRecvChain st.recv msg.ratchetKey with _ | c
  · cases hlow : x25519LowOrder msg.ratchetKey
    · obtain ⟨hens1, hens2⟩ := RecvDec.ensureReceiverChain_run_ratchet tr hfind hlow
      let st1 := (trDhRatchetState st msg.ratchetKey tr.length).1
      let c := (trDhRatchetState st msg.ratchetKey tr.length).2
      have hFr := trRecvFreshAllAt_append_non (⟨32⟩ : DY.Random.ExecEntryT) rfl rfl hFreshAll
      rw [RecvHistStep2.run_bind_snd, hens1, hens2]; dsimp only
      rcases hcons : consumeMessageKey c msg.counter with _ | ⟨seed, c'⟩
      · intro _; rw [Traceful.run_failure]; exact hFr
      · rcases Spqr.spqrRecv st1.spqr msg.pqRatchet spqrMsgIdx with _ | ⟨spqr', key⟩
        · intro _; rw [Traceful.run_failure]; exact hFr
        · exact bind_dec_prefix (trRecvFreshAllAt_append_non (⟨key⟩ : Network.ExecEntryT) rfl rfl hFr)
            fun pqSalt ptTerm => by
              simp only [↓reduceIte]
              rw [RecvHistStep2.run_bind_snd, (hlog _ _).1, (hlog _ _).2]; dsimp only
              rw [RecvHistStep2.run_bind_snd, (hlog _ _).1, (hlog _ _).2]; dsimp only
              obtain ⟨hsk1, hsk2⟩ := RecvDec.logSkippedKeys_run (st1.sessionInfo me) msg.ratchetKey
                c.rIdx stateIdx c.chainKey c.index (msg.counter.toNat - c.index.toNat)
                (decRatchetPreTr tr me st1 msg.ratchetKey key)
              have hpre : (((tr.append (⟨32⟩ : DY.Random.ExecEntryT)).append (⟨key⟩ : Network.ExecEntryT)).append
                  (⟨TREvent.DHRatchet me st1.peer msg.ratchetKey (DY.DiffieHellman.dhPk st1.dhs)⟩ : TREntry)).append
                  (⟨TREvent.HonestDH (st1.sessionInfo me) st1.dhs (st1.rIdx - 2)⟩ : TREntry) =
                  decRatchetPreTr tr me st1 msg.ratchetKey key := rfl
              rw [hpre, RecvHistStep2.run_bind_snd, hsk1, hsk2]; dsimp only; unfold logMessageKeyAndStore
              simp only [logEvent_eq_1, storeLocalState_eq_1, storeGlobalState_eq_1, DY.appendEntry_eq_1,
                Traceful.run_bind, Traceful.run_mk, Traceful.run_pure]
              exact trRecvFreshAllAt_decTailTr hFreshAll (decRatchetPreTr_le_rfb1 tr me st1 msg.ratchetKey key) hst
                (fun j => at?_stEntry_decRatchetPreTr_rfb1 ..)
                (fun h => eventLoggedAt_decRatchetPreTr_messageKey_rfb1 h)
                (fun h => eventLoggedAt_decRatchetPreTr_skippedKeyStored_rfb1 h)
                fun hq hcur => by
                  obtain ⟨hcf₀, hrel₀⟩ := hFreshAll me stateIdx st hq hst hcur
                  have hrk' := consumeMessageKey_ratchetKey_rfb1 hcons
                  refine ⟨trRecvCountersFresh_decTailTr_ratchet_consumeMessageKey hcf₀ hNodupRk hfind hcons
                    (consumeMessageKey_counter_lt_rfb1 hcons),
                    trSkippedRIdxChainRel_ratchet hcf₀ hrel₀ hrk' rfl
                      ((consumeMessageKey_rIdx_eq_rfb1 hcons).trans rfl) rfl fun d hd => ?_⟩
                  rcases mem_setRecvChain_iff_of_nodup_rfb1 hd hrk' with h | ⟨hd1, hdc⟩
                  · exact .inl h
                  · exact (mem_trDhRatchetState_recv hd1).elim .inr fun h => absurd h hdc
    · have hens_fail : ((ensureReceiverChain st msg.ratchetKey).run tr).1 = none ∧
          ((ensureReceiverChain st msg.ratchetKey).run tr).2.val = tr := by
        sym_zeta_simp [DY.Libsignal.TripleRatchet.ensureReceiverChain_eq_recvChainFor]
        unfold DY.Libsignal.TripleRatchet.recvChainFor TRState.toDRState
        dsimp only; rw [hfind]; simp only [hlow, ↓reduceIte, Traceful.run_failure, and_self]
      rw [RecvHistStep2.run_bind_snd, hens_fail.1, hens_fail.2]; exact fun _ => hFreshAll
  · obtain ⟨hens1, hens2⟩ := RecvDec.ensureReceiverChain_run_noRatchet tr hfind
    rw [RecvHistStep2.run_bind_snd, hens1, hens2]; dsimp only
    rcases hcons : consumeMessageKey c msg.counter with _ | ⟨seed, c'⟩
    · intro _; rw [Traceful.run_failure]; exact hFreshAll
    · rcases Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx with _ | ⟨spqr', key⟩
      · intro _; rw [Traceful.run_failure]; exact hFreshAll
      · exact bind_dec_prefix (trRecvFreshAllAt_append_non (⟨key⟩ : Network.ExecEntryT) rfl rfl hFreshAll)
          fun pqSalt ptTerm => by
            simp only [Bool.false_eq_true, ↓reduceIte]
            obtain ⟨hsk1, hsk2⟩ := RecvDec.logSkippedKeys_run (st.sessionInfo me) msg.ratchetKey
              c.rIdx stateIdx c.chainKey c.index (msg.counter.toNat - c.index.toNat)
              (tr.append (⟨key⟩ : Network.ExecEntryT))
            rw [RecvHistStep2.run_bind_snd, hsk1, hsk2]; dsimp only; unfold logMessageKeyAndStore
            simp only [logEvent_eq_1, storeLocalState_eq_1, storeGlobalState_eq_1, DY.appendEntry_eq_1,
              Traceful.run_bind, Traceful.run_mk, Traceful.run_pure]
            exact trRecvFreshAllAt_decTailTr hFreshAll (Trace.append_le tr _) hst
              (fun j => at?_append_non_entry tr (⟨key⟩ : Network.ExecEntryT) rfl j)
              (fun h => (eventLoggedAt_append_non_tr_rfb1 _ _ rfl _ _).mp h)
              (fun h => (eventLoggedAt_append_non_tr_rfb1 _ _ rfl _ _).mp h)
              fun hq hcur => by
                obtain ⟨hcf₀, hrel₀⟩ := hFreshAll me stateIdx st hq hst hcur
                have hcf_pre := trRecvCountersFresh_append_non (⟨key⟩ : Network.ExecEntryT) rfl hcf₀
                have hrel_pre := trSkippedRIdxChainRel_append_non (⟨key⟩ : Network.ExecEntryT) rfl hrel₀
                have hc_mem := List.mem_of_find?_eq_some hfind
                have hprops := consumeMessageKey_props hcons
                have hrk : c.ratchetKey = msg.ratchetKey :=
                  beq_iff_eq.mp (List.find?_some (p := fun x : RecvChain => x.ratchetKey == msg.ratchetKey) hfind)
                refine ⟨trRecvCountersFresh_decTailTr_consumeMessageKey hcf_pre hc_mem hNodupRk hcons
                  (consumeMessageKey_counter_lt_rfb1 hcons), ?_⟩
                change TRSkippedRIdxChainRel (decTailTr _ me stateIdx st c c' msg.ratchetKey seed pqSalt ptTerm spqr' msg.counter) me _
                rw [← hrk]; exact trSkippedRIdxChainRel_decTailTr_existing hcf_pre hrel_pre hc_mem hprops.2.1 hprops.2.2.1

/-! ## `encrypt`, `encryptFail`, and `encryptAbort` Freshness Preservation -/

private theorem trRecvFreshAllAt_messageEncrypt {r₀ : ProtocolSetup} {tr : ExecTrace}
    (p : Participant) (stateIdx coinsLen pqIdx : Nat) (hFresh₀ : TRRecvFreshAllAt r₀ tr)
    (P : ExecTrace → Prop) (hP : P ((messageEncrypt p stateIdx coinsLen pqIdx).run tr).2.val)
    (hcur_fn : ∀ (st st' : TRState) (pqSalt wireMsg : DY.Bytes),
      ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run tr).1 = some st →
      st.ns ≠ TripleRatchet.u32Max →
      let tr3 := ((tr.append (⟨32⟩ : DY.Random.ExecEntryT)).append
        (⟨coinsLen⟩ : DY.Random.ExecEntryT)).append
        (⟨(Spqr.spqrSend st.spqr (randTerm (tr.length + 1) coinsLen)).2.1⟩ : DY.Network.ExecEntryT)
      ((DY.Network.receiveMessage pqIdx).run tr3).1 = some pqSalt →
      P ((((tr3.append
          (⟨TREvent.Sent p st.peer (DY.DiffieHellman.dhPk st.dhs) st.ns (randTerm tr.length 32)⟩ :
            TREntry)).append
          (⟨TREvent.MessageKey (st.sessionInfo p) .sender (kdfCk st.cks).2 pqSalt st.ns
            st.rIdx stateIdx⟩ : TREntry)).append
          (⟨⟨p, st'⟩⟩ : StEntry)).append (⟨wireMsg⟩ : DY.Network.ExecEntryT)) →
      isCurrentSnapshot tr stateIdx = true) :
    TRRecvFreshAllAt r₀ ((messageEncrypt p stateIdx coinsLen pqIdx).run tr).2.val := by
  unfold messageEncrypt at hP ⊢; rw [RecvHistStep2.run_bind_snd, getLocalState_snd] at hP ⊢
  rcases hst : ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run tr).1 with
    _ | st
  · exact hFresh₀
  · rw [hst] at hP; dsimp only at hP ⊢; rw [RecvHistStep2.run_bind_snd] at hP ⊢
    have hg : ((_root_.guard (st.ns ≠ TripleRatchet.u32Max) : Traceful Unit).run tr).2.val = tr := by
      unfold _root_.guard; split <;> simp only [Traceful.run_pure, Traceful.run_failure]
    rw [hg] at hP ⊢
    rcases hns_g : ((_root_.guard (st.ns ≠ TripleRatchet.u32Max) : Traceful Unit).run tr).1 with
      _ | ⟨⟩
    · exact hFresh₀
    · rw [hns_g] at hP
      have hns : st.ns ≠ TripleRatchet.u32Max := by
        unfold _root_.guard at hns_g; split at hns_g
        · assumption
        · simp [Traceful.run_failure] at hns_g
      dsimp only at hP ⊢
      let tr1 := tr.append (⟨32⟩ : DY.Random.ExecEntryT)
      let tr2 := tr1.append (⟨coinsLen⟩ : DY.Random.ExecEntryT)
      let key := (Spqr.spqrSend st.spqr (randTerm (tr.length + 1) coinsLen)).2.1
      let tr3 := tr2.append (⟨key⟩ : DY.Network.ExecEntryT)
      have hFresh₃ : TRRecvFreshAllAt r₀ tr3 :=
        trRecvFreshAllAt_append_non _ rfl rfl (trRecvFreshAllAt_append_non _ rfl rfl
          (trRecvFreshAllAt_append_non _ rfl rfl hFresh₀))
      have htr1 : tr1.length = tr.length + 1 := by
        simp [tr1, DY.Trace.append_eq_1, DY.Trace.length_eq_2]
      rw [RecvHistStep2.run_bind_snd, (genRand_run 32 tr).1, (genRand_run 32 tr).2] at hP ⊢
      dsimp only at hP ⊢
      rw [RecvHistStep2.run_bind_snd, (genRand_run coinsLen tr1).1, (genRand_run coinsLen tr1).2,
        htr1] at hP ⊢
      dsimp only at hP ⊢
      rw [RecvHistStep2.run_bind_snd, (sendMessage_run key tr2).1, (sendMessage_run key tr2).2] at hP ⊢
      dsimp only at hP ⊢; rw [RecvHistStep2.run_bind_snd, receiveMessage_snd] at hP ⊢
      rcases hpq : ((DY.Network.receiveMessage pqIdx).run tr3).1 with _ | pqSalt
      · exact hFresh₃
      · rw [hpq] at hP; dsimp only at hP ⊢; unfold logMessageKeyAndStore at hP ⊢
        simp only [logEvent_eq_1, storeLocalState_eq_1, storeGlobalState_eq_1,
          DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1, Traceful.run_bind, Traceful.run_mk,
          Traceful.run_pure] at hP ⊢
        have hcur := hcur_fn st _ pqSalt _ hst hns hpq hP
        let tr5 := (tr3.append
            (⟨TREvent.Sent p st.peer (DY.DiffieHellman.dhPk st.dhs) st.ns
              (randTerm tr.length 32)⟩ : TREntry)).append
            (⟨TREvent.MessageKey (st.sessionInfo p) .sender (kdfCk st.cks).2 pqSalt st.ns
              st.rIdx stateIdx⟩ : TREntry)
        have hFresh₅ : TRRecvFreshAllAt r₀ tr5 := trRecvFreshAllAt_append_tr_other _
            (fun _ _ _ _ _ _ h => by nomatch h) (fun _ _ _ _ _ _ h => by nomatch h)
          (trRecvFreshAllAt_append_tr_other _ (fun _ _ _ _ _ _ h => by nomatch h)
            (fun _ _ _ _ _ _ h => by nomatch h) hFresh₃)
        have hget₅ : ((PersistentLocalState.getLocalState p stateIdx : Traceful TRState).run
            tr5).1 = some st := by
          rw [getLocalState_fst]; repeat rw [at?_append_non_entry _ _ rfl]
          rw [← getLocalState_fst]; exact hst
        have hcur₅ : isCurrentSnapshot tr5 stateIdx = true := by
          dsimp only [tr5, tr3, tr2, tr1]
          repeat rw [isCurrentSnapshot_append_non_st _ _ rfl]
          exact hcur
        refine trRecvFreshAllAt_append_non _ rfl rfl fun q idx st_q hq hget hcur_q => ?_
        rcases getLocalState_append_stEntry_ne_or_old (tr := tr5) (fun _ => rfl) p _ q idx st_q
            hget with ⟨hqp, _, hst_eq⟩ | hold
        · subst hqp hst_eq
          exact ⟨trRecvCountersFresh_append_non _ rfl (hFresh₅ q stateIdx st hq hget₅ hcur₅).1,
            trSkippedRIdxChainRel_append_non _ rfl (hFresh₅ q stateIdx st hq hget₅ hcur₅).2⟩
        · have hlt : idx < tr5.length := by
            have := Trace.at?_eq_some_implies_length_le (EntryT := StEntry) tr5 idx
            rw [at?_of_getLocalState_rfb1 hold] at this; exact this
          obtain ⟨hcf, hsk⟩ := hFresh₅ q idx st_q hq hold
            (isCurrentSnapshot_of_le_rfb1 (Trace.append_le tr5 _) hlt hcur_q)
          exact ⟨trRecvCountersFresh_append_non _ rfl hcf,
            trSkippedRIdxChainRel_append_non _ rfl hsk⟩

theorem trRecvFreshAllAt_encrypt_next
    {r₀ : ProtocolSetup} {tr : ExecTrace} (p : Participant) (stateIdx coinsLen pqIdx : Nat)
    (wrap : Option (Nat × Nat) := none)
    (hreach : ((Move.encrypt p stateIdx coinsLen pqIdx wrap).next tr).Reachable reachability)
    (hFresh₀ : TRRecvFreshAllAt r₀ tr) :
    TRRecvFreshAllAt r₀ ((Move.encrypt p stateIdx coinsLen pqIdx wrap).next tr) := by
  unfold Move.next Move.act at hreach ⊢; rw [run_bind_pure_val] at hreach ⊢
  exact trRecvFreshAllAt_messageEncrypt p stateIdx coinsLen pqIdx hFresh₀
    (fun T => T.Reachable reachability) hreach fun st _ _ _ hst _ _ hreach' =>
      let tr4 := (((tr.append (⟨32⟩ : DY.Random.ExecEntryT)).append
        (⟨coinsLen⟩ : DY.Random.ExecEntryT)).append
        (⟨(Spqr.spqrSend st.spqr (randTerm (tr.length + 1) coinsLen)).2.1⟩ :
          DY.Network.ExecEntryT)).append
        (⟨TREvent.Sent p st.peer (DY.DiffieHellman.dhPk st.dhs) st.ns
          (randTerm tr.length 32)⟩ : TREntry)
      isCurrentSnapshot_of_mk_reachable (mkIdx := tr4.length) hst (by dy_le)
        (Trace.length_le _ _ (by dy_le))
        (by rw [DY.Trace.EventLoggedAt_eq_1]
            rw [at?_append_non_entry _ _ rfl, at?_append_non_entry _ _ rfl]
            exact Trace.at?_append tr4 _) hreach'

theorem trRecvFreshAllAt_encryptAbort_next
    {r₀ : ProtocolSetup} {tr : ExecTrace} (p : Participant) (stateIdx : Nat)
    (h : TRRecvFreshAllAt r₀ tr) :
    TRRecvFreshAllAt r₀ ((Move.encryptAbort p stateIdx).next tr) := by
  unfold Move.next Move.act; rw [run_bind_pure_val]
  exact (trRecvFreshAllAt_nonSetup r₀).messageEncryptAbort p stateIdx tr h

theorem trRecvFreshAllAt_encryptFail_next
    {r₀ : ProtocolSetup} {tr : ExecTrace} (p : Participant) (stateIdx coinsLen : Nat)
    (h : TRRecvFreshAllAt r₀ tr) :
    TRRecvFreshAllAt r₀ ((Move.encryptFail p stateIdx coinsLen).next tr) := by
  unfold Move.next Move.act; dsimp only
  rw [RecvHistStep2.run_bind_snd,
      show (TripleRatchet.traceLength.run tr).1 = some tr.length by
        unfold TripleRatchet.traceLength; rw [Traceful.run_mk],
      show (TripleRatchet.traceLength.run tr).2.val = tr by
        unfold TripleRatchet.traceLength; rw [Traceful.run_mk]]
  dsimp only; rw [run_bind_pure_val]
  refine trRecvFreshAllAt_messageEncrypt p stateIdx coinsLen (tr.length + 3) h
    (fun _ => True) trivial fun st _ _ _ _ _ hpq _ => ?_
  have hnone : (((((tr.append (⟨32⟩ : DY.Random.ExecEntryT)).append
      (⟨coinsLen⟩ : DY.Random.ExecEntryT)).append
      (⟨(Spqr.spqrSend st.spqr (randTerm (tr.length + 1) coinsLen)).2.1⟩ :
        DY.Network.ExecEntryT)).at? (tr.length + 3) : Option DY.Network.ExecEntryT)) = none :=
    at?_eq_none_of_le _ (by simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]; omega)
  simp only [DY.Network.receiveMessage_eq_1, DY.getEntry_eq_1, Traceful.run_bind, Traceful.run_mk,
    hnone] at hpq
  cases hpq

end Symbolic.Swarm.CREF.TR
