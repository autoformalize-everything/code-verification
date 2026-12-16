/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DY.Actions.Network
import DY.Actions.PersistentLocalState
import DY.Actions.PersistentGlobalState
import DY.Actions.ProtocolEvent
public import Symbolic.Proofs.Swarm.UA.Core.VariantDefs
public import Symbolic.Proofs.Swarm.UA.Defs
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Swarm.CREF.ModelBridge
import Symbolic.Proofs.Swarm.CREF.ModelSplit
import Symbolic.Proofs.Swarm.CREF.StateFaithfulMoves
import Symbolic.Proofs.Swarm.CREF.BobRecBaseKeyTR
import Symbolic.Proofs.Swarm.CREF.TR.RecvDec
import Symbolic.Proofs.Swarm.Coinsplit.Probe.P3SuffixExcuses
import Symbolic.Proofs.Swarm.UA.Base
import Symbolic.Proofs.Swarm.UA.SlotInitTransfer
import Symbolic.Proofs.Swarm.UA.XlateSteps
import Symbolic.Proofs.Swarm.UA.XlateInv -- shake: keep
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import DyLeanLemmas.DY.Actions.ProtocolEvent
public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredClassical -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.RetiredStatement -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Sem -- proof-setup: allow-public-import
import Symbolic.Proofs.Swarm.CREF.Xpl.Steps
import Symbolic.Proofs.Swarm.SharedTactics

/-!
# Forward Acceptance Bridge from Moves to Steps

Proves `acceptsViaMatchedPrefix_to_acceptsViaCliM`, `acceptsViaCoinSplit_to_acceptsViaCliM`,
`acceptsViaCliMoves_to_acceptsViaCliM`, and `acceptsViaCliMoves_to_acceptsViaCli`: on an accepted
32-byte-coins `recv` run `ev`, any move-level acceptance extension lifts to a `Step`-level
`ModelAcceptsTermAfterAttackerSendsM` extension.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Swarm.UA.XlateMovesToCli

open CryptoProofLib.Refinement (ExternInterpretation)
open _root_.DY (Bytes Participant ExecTrace Traceful ExecTraceTypes)
open _root_.DY.Network (sendMessage receiveMessage)
open _root_.DY.ProtocolEvent (logEvent)
open _root_.DY.Libsignal (HwBytes)
open _root_.DY.Libsignal.HwEvents (MachineEvent RunEvent CliEvent)
open _root_.DY.Libsignal.Composed
open _root_.DY.Libsignal.Composed.Refinement
open _root_.DY.Libsignal.Composed.Refinement.Cli
open CryptoVerification.SignalSession (Address)
open Symbolic.Swarm.CREF (SemReady)
open Symbolic.Swarm.COMPOSED.CompTrace (TREntry run_bind_fst run_bind_snd)
open _root_.DY.Libsignal.TripleRatchet (TRState TRSignalMsg SessionInfo KeyDir parseTrSignalMsg
  receiveSignalMsg verifyMacAndDecrypt logSkippedKeys logMessageKeyAndStore ensureReceiverChain
  consumeMessageKey setRecvChain isCurrentSnapshot)
open Symbolic.Swarm.CREF.XplSteps (XQuiet xquiet_of_fix xfix_getEntry xfix_guard xfix_guardTrace
  xfix_receiveMessage xquiet_receiveSignalMsg xquiet_ensureReceiverChain)
open Symbolic.Swarm.CREF.TR.RecvDec (getLocalState_snd at?_eq_none_of_le at?_append_non_entry
  logSkippedKeys_run exposures_attackerSend)
open Symbolic.Proofs.Swarm.UA.Base (runSteps_append callStarts_flatEvents_length callsOf_append)
open Symbolic.Proofs.Swarm.UA.SlotInitTransfer (step_le_next runSteps_reachable
  matchesEventsM_visStampsLt ghostWF_transfer matchesEventsM_transfer stepsWF_append_iff
  stepsStateFaithful_append_noLoad matchesEventsM_snoc_run1)
open Symbolic.Proofs.Swarm.UA.Defs (runOk failedSend flatEvents callsOf SchedFits UAMode
  ExplainsM MatchesEventsM ModelAcceptsTermAfterAttackerSendsM)
open Symbolic.Proofs.Swarm.UA.XlateSteps (
  stepIn_next stepIn_ok stepIn_pre network_preCond attackerSend_next_eq_network
  eventMatchesEntry_recv_iff eventMatchesEntry_rng_iff eventMatchesEntry_accept_iff
  gamma_randTerm_eq exposures_kind exposures_layout_ne_preKeySend decVis_layout_ne_preKeySend
  exposures_layout_ne_preKeyInner decVis_layout_ne_preKeyInner_of_kind_ne_recv
  run_bind_pure_snd messageDecrypt_newRandoms_32 messageDecryptSkipped_newRandoms_32
  callStarts_eq_of_coinSplit)
open Symbolic.Proofs.Swarm.UA.Core.VariantDefs (explainsM_iff modelAcceptsM_iff)

private theorem stepsWF_network_map :
    ∀ (ext : List Bytes) (tr : ExecTrace),
      (∀ x ∈ ext, x.AttackerKnows tr) → StepsWF (ext.map .network) tr
  | [], _, _ => trivial
  | x :: xs, tr, hkn =>
    ⟨(network_preCond x tr).mpr (hkn x (List.mem_cons_self ..)), trivial,
      stepsWF_network_map xs ((Step.network x).next tr) fun y hy =>
        Bytes.AttackerKnows_le y tr _ (step_le_next (.network x) tr)
          (hkn y (List.mem_cons_of_mem _ hy))⟩

private theorem runMoves_fst_attackerSend :
    ∀ (ext : List Bytes) (tr : ExecTrace),
      (runMoves (ext.map .attackerSend) tr).1 = runSteps (ext.map .network) tr ∧
        (runMoves (ext.map .attackerSend) tr).2 = []
  | [], _ => ⟨rfl, rfl⟩
  | x :: xs, tr => by
    obtain ⟨h1, h2⟩ := runMoves_fst_attackerSend xs ((Step.network x).next tr)
    have hvis0 : (Move.attackerSend x).vis tr = [] := exposures_attackerSend tr x
    simp only [List.map_cons, runMoves, runSteps, hvis0, attackerSend_next_eq_network, List.nil_append]
    exact ⟨h1, h2⟩

private theorem runTrace_vis_attackerSend (r : ProtocolSetup) (ms : List Move) (ext : List Bytes) :
    runTraceMoves r (ms ++ ext.map .attackerSend) = runSteps (ext.map .network) (runTraceMoves r ms) ∧
      runVis r (ms ++ ext.map .attackerSend) = runVis r ms := by
  have hrm := Symbolic.Swarm.CREF.runMoves_append (r.setupMove :: ms) (ext.map .attackerSend)
    _root_.DY.Trace.nil
  obtain ⟨hf, hs⟩ := runMoves_fst_attackerSend ext (runTraceMoves r ms)
  refine ⟨?_, ?_⟩
  · unfold runTraceMoves; rw [← List.cons_append, hrm]; exact hf
  · unfold runVis; rw [← List.cons_append, hrm]; dsimp only
    change runVis r ms ++ (runMoves (ext.map .attackerSend) (runTraceMoves r ms)).2 = runVis r ms
    rw [hs, List.append_nil]

private theorem sf_at?_eq_of_le_of_lt {E : Type} [ExecTraceTypes.Has E]
    {tr tr' : ExecTrace} (hle : tr ≤ tr') {i : Nat} (hi : i < tr.length) :
    (tr'.at? i : Option E) = (tr.at? i : Option E) := by
  have hi' := Nat.lt_of_lt_of_le hi (_root_.DY.Trace.length_le _ _ hle)
  simp only [_root_.DY.Trace.at?, hi, hi', ↓reduceDIte]
  rw [← _root_.DY.Trace.at_le tr tr' i hi hle]

private def NoNewTREvent (tr t : ExecTrace) : Prop :=
  ∀ i, tr.length ≤ i → (t.at? i : Option TREntry) = none

private theorem noNewTREvent_refl (tr : ExecTrace) : NoNewTREvent tr tr :=
  fun _ hi => at?_eq_none_of_le tr hi

private theorem noNewTREvent_trans {tr t₁ t₂ : ExecTrace} (hle : t₁ ≤ t₂)
    (h1 : NoNewTREvent tr t₁) (h2 : NoNewTREvent t₁ t₂) : NoNewTREvent tr t₂ := fun i hi => by
  by_cases hlt : i < t₁.length
  · rw [sf_at?_eq_of_le_of_lt hle hlt]; exact h1 i hi
  · exact h2 i (by omega)

private theorem noNewTREvent_of_xquiet {α : Type} {x : Traceful α}
    (hx : XQuiet x) (tr : ExecTrace) : NoNewTREvent tr (x.run tr).2.val := fun i hi => (hx tr i hi).2.2.1

private theorem fail_bind_noNewTREvent {α β : Type} {x : Traceful α}
    {f : α → Traceful β} {tr : ExecTrace}
    (hx : NoNewTREvent tr (x.run tr).2.val)
    (hf : ∀ a, ((f a).run (x.run tr).2.val).1 = none →
      NoNewTREvent (x.run tr).2.val ((f a).run (x.run tr).2.val).2.val)
    (hnone : ((x >>= f).run tr).1 = none) :
    NoNewTREvent tr ((x >>= f).run tr).2.val := by
  rw [run_bind_fst] at hnone; rw [run_bind_snd]
  cases hxr : (x.run tr).1 with
  | none => exact hx
  | some a =>
    rw [hxr] at hnone
    exact noNewTREvent_trans ((f a).run (x.run tr).2.val).2.property hx (hf a hnone)

private theorem fail_bind_fix {α β : Type} {x : Traceful α} {f : α → Traceful β} {tr : ExecTrace}
    (hfix : (x.run tr).2.val = tr)
    (hf : ∀ a, ((f a).run tr).1 = none → NoNewTREvent tr ((f a).run tr).2.val)
    (hnone : ((x >>= f).run tr).1 = none) : NoNewTREvent tr ((x >>= f).run tr).2.val := by
  refine fail_bind_noNewTREvent ?_ ?_ hnone
  · rw [hfix]; exact noNewTREvent_refl tr
  · intro a; rw [hfix]; exact hf a

private theorem not_accept_of_noNewTREvent {tr t : ExecTrace} (stateIdx msgIdx : Nat)
    (wrapped : Bool) (h : NoNewTREvent tr t) :
    ¬ ∃ v ∈ decVis tr t stateIdx msgIdx wrapped ++ exposures tr t, v.kind = .accept := by
  have hrp : receivedPlaintext tr t = none := by
    unfold receivedPlaintext; rw [List.findSome?_eq_none_iff]
    intro i hi; simp only [DY.Trace.getEventAt_eq_1]; rw [h i (List.mem_range'_1.mp hi).1]
  rintro ⟨v, hv, hk⟩
  rcases List.mem_append.mp hv with hv | hv
  · unfold decVis at hv; rw [hrp] at hv
    simp only [Option.map_none, Option.toList_none, List.append_nil, List.mem_append,
      List.mem_map] at hv
    rcases hv with hv | ⟨_, _, rfl⟩
    · rcases hm : tr.getMessageSentAt msgIdx with _ | b
      · simp [hm] at hv
      · simp only [hm, Option.map_some, Option.toList_some, List.mem_singleton] at hv
        subst hv; cases hk
    · cases hk
  · have hk' := exposures_kind hv; rw [hk] at hk'; cases hk'

private theorem receiveSignalMsg_snd (msgIdx : Nat) (tr : ExecTrace) :
    ((receiveSignalMsg msgIdx).run tr).2.val = tr :=
  Symbolic.Swarm.COMPOSED.CompTrace.Preserves.receiveSignalMsg (Inv := fun t => t = tr) msgIdx tr rfl

private theorem verifyMacAndDecrypt_snd {st : TRState} {msg : TRSignalMsg} {pqSalt seed : Bytes}
    (tr : ExecTrace) : ((verifyMacAndDecrypt st msg pqSalt seed).run tr).2.val = tr :=
  Symbolic.Swarm.COMPOSED.CompTrace.verifyMacAndDecrypt_trace st msg pqSalt seed tr

private theorem logEvent_fst {E : Type} [ExecTraceTypes.Has (_root_.DY.ProtocolEvent.ExecEntryT E)]
    (e : E) (tr : ExecTrace) : ((logEvent e).run tr).1 = some () := by
  simp only [DY.ProtocolEvent.logEvent_eq_1, Traceful.run_bind, DY.appendEntry_eq_1]
  erw [Traceful.run_mk]; dsimp only; erw [Traceful.run_pure]

private theorem logMessageKeyAndStore_fst (me : Participant) (s : SessionInfo) (dir : KeyDir)
    (seed pqSalt : Bytes) (n : UInt32) (rIdx par : Nat) (st : TRState) (tr : ExecTrace) :
    ((logMessageKeyAndStore me s dir seed pqSalt n rIdx par st).run tr).1 = some (tr.length + 1) := by
  unfold logMessageKeyAndStore; rw [run_bind_fst, logEvent_fst]
  have hlog_snd : ((logEvent (_root_.DY.Libsignal.TripleRatchet.TREvent.MessageKey s dir seed pqSalt
      n rIdx par)).run tr).2.val =
      tr.append (⟨_root_.DY.Libsignal.TripleRatchet.TREvent.MessageKey s dir seed pqSalt n rIdx par⟩ :
        TREntry) := by
    simp only [DY.ProtocolEvent.logEvent_eq_1, Traceful.run_bind, DY.appendEntry_eq_1]
    erw [Traceful.run_mk]; dsimp only; erw [Traceful.run_pure]
  rw [hlog_snd]
  simp only [DY.PersistentLocalState.storeLocalState_eq_1,
    DY.PersistentGlobalState.storeGlobalState_eq_1, DY.appendEntry_eq_1]
  erw [Traceful.run_mk]; dsimp only; simp only [DY.Trace.append_eq_1, DY.Trace.length_eq_2]

private theorem fail_send_recv_verify_noNewTREvent {β : Type} {st : TRState} {msg : TRSignalMsg}
    {key seed : Bytes} {pqIdx : Nat} {f : Bytes → Bytes → Traceful β} {tr : ExecTrace}
    (hf : ∀ pqSalt ptTerm t, ((f pqSalt ptTerm).run t).1 ≠ none)
    (hnone : ((do
      let _ ← sendMessage key
      let pqSalt ← receiveMessage pqIdx
      let ptTerm ← verifyMacAndDecrypt st msg pqSalt seed
      f pqSalt ptTerm).run tr).1 = none) :
    NoNewTREvent tr ((do
      let _ ← sendMessage key
      let pqSalt ← receiveMessage pqIdx
      let ptTerm ← verifyMacAndDecrypt st msg pqSalt seed
      f pqSalt ptTerm).run tr).2.val := by
  have hnet : NoNewTREvent tr ((sendMessage key).run tr).2.val := by
    have hsend : ((sendMessage key).run tr).2.val =
        tr.append ({ msg := key } : _root_.DY.Network.ExecEntryT) := by
      simp only [DY.Network.sendMessage_eq_1, DY.appendEntry_eq_1]; erw [Traceful.run_mk]
    rw [hsend]; intro i hi
    rw [at?_append_non_entry _ _ rfl]; exact at?_eq_none_of_le tr hi
  refine fail_bind_noNewTREvent hnet (fun _ => ?_) hnone
  let tr₂ := ((sendMessage key).run tr).2.val
  refine fail_bind_fix (xfix_receiveMessage pqIdx tr₂) fun pqSalt =>
    fail_bind_fix (verifyMacAndDecrypt_snd tr₂) fun ptTerm hn => (hf pqSalt ptTerm tr₂ hn).elim

private theorem step_ok_of_fail_noNewTREvent {tr : ExecTrace} {s : Step} (m : Move)
    {stateIdx msgIdx : Nat} {wrapped : Bool} {α : Type} (act : Traceful α)
    (hok : s.ok tr = (act.run tr).1.isSome)
    (hnext : m.next tr = (act.run tr).2.val)
    (hvis : m.vis tr = decVis tr (m.next tr) stateIdx msgIdx wrapped ++ exposures tr (m.next tr))
    (hacc : ∃ v ∈ m.vis tr, v.kind = .accept)
    (hfail : (act.run tr).1 = none → NoNewTREvent tr (act.run tr).2.val) :
    s.ok tr = true := by
  rw [hok]
  rcases hfst : (act.run tr).1 with _ | u
  · exfalso; rw [hvis] at hacc
    exact not_accept_of_noNewTREvent stateIdx msgIdx wrapped (hnext ▸ hfail hfst) hacc
  · rfl

private theorem decrypt_ok_of_accept {tr : ExecTrace} {me : Participant}
    {stateIdx msgIdx pqIdx : Nat} {spqrMsgIdx : UInt32} {wrapped : Bool}
    (hacc : ∃ v ∈ (Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped).vis tr, v.kind = .accept) :
    (Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).ok tr = true := by
  refine step_ok_of_fail_noNewTREvent (Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped)
    (_root_.DY.Libsignal.TripleRatchet.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx)
    (by dsimp only [Step.ok, Step.toInput]; erw [stepIn_ok])
    (run_bind_pure_snd _ tr) rfl hacc fun hfst => ?_
  revert hfst; sym_zeta_simp [_root_.DY.Libsignal.TripleRatchet.messageDecrypt_eq_inline]
  refine fail_bind_fix (getLocalState_snd me stateIdx tr) fun st₀ =>
    fail_bind_fix (receiveSignalMsg_snd msgIdx tr) fun msg =>
    fail_bind_noNewTREvent (noNewTREvent_of_xquiet (xquiet_ensureReceiverChain st₀ msg.ratchetKey) tr)
      fun ⟨st, c, ratcheted⟩ => ?_
  dsimp only
  let tr₁ := ((ensureReceiverChain st₀ msg.ratchetKey).run tr).2.val
  rcases consumeMessageKey c msg.counter with _ | ⟨seed, c'⟩
  · intro _; dsimp only; erw [Traceful.run_failure]; exact noNewTREvent_refl tr₁
  · dsimp only
    rcases _root_.DY.Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx with _ | ⟨spqr', key⟩
    · intro _; dsimp only; erw [Traceful.run_failure]; exact noNewTREvent_refl tr₁
    · dsimp only
      refine fail_send_recv_verify_noNewTREvent fun pqSalt ptTerm t₃ => ?_
      cases ratcheted <;> simp only [Bool.false_eq_true, ↓reduceIte]
      all_goals
        try (rw [run_bind_fst, logEvent_fst, run_bind_fst, logEvent_fst])
        rw [run_bind_fst, (logSkippedKeys_run _ _ _ _ _ _ _ _).1]
        dsimp only; rw [run_bind_fst, logEvent_fst, logMessageKeyAndStore_fst]; nofun

private theorem decryptSkipped_ok_of_accept {tr : ExecTrace} {me : Participant}
    {stateIdx msgIdx evIdx pqIdx : Nat} {spqrMsgIdx : UInt32} {wrapped : Bool}
    (hacc : ∃ v ∈ (Move.decryptSkipped me stateIdx msgIdx evIdx pqIdx spqrMsgIdx wrapped).vis tr,
      v.kind = .accept) :
    (Step.messageDecryptSkipped me stateIdx msgIdx evIdx pqIdx spqrMsgIdx).ok tr = true := by
  refine step_ok_of_fail_noNewTREvent (Move.decryptSkipped me stateIdx msgIdx evIdx pqIdx spqrMsgIdx wrapped)
    (_root_.DY.Libsignal.TripleRatchet.messageDecryptSkipped me stateIdx msgIdx evIdx pqIdx spqrMsgIdx)
    (by dsimp only [Step.ok, Step.toInput]; erw [stepIn_ok])
    (run_bind_pure_snd _ tr) rfl hacc fun hfst => ?_
  revert hfst; unfold _root_.DY.Libsignal.TripleRatchet.messageDecryptSkipped
  refine fail_bind_fix (getLocalState_snd me stateIdx tr) fun st =>
    fail_bind_fix (receiveSignalMsg_snd msgIdx tr) fun msg =>
    fail_bind_fix (xfix_getEntry evIdx tr) fun ⟨ev⟩ => ?_
  cases ev with
  | SkippedKeyStored s pk n seed rIdx sourceStateIdx =>
    dsimp only
    refine fail_bind_fix (xfix_guard _ tr) fun _ => fail_bind_fix (xfix_guardTrace _ tr) fun _ => ?_
    rcases _root_.DY.Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx with _ | ⟨spqr', key⟩
    · intro _; dsimp only; erw [Traceful.run_failure]; exact noNewTREvent_refl tr
    · dsimp only
      refine fail_send_recv_verify_noNewTREvent fun pqSalt ptTerm t₃ => ?_
      rw [run_bind_fst, logEvent_fst, run_bind_fst, logEvent_fst, logMessageKeyAndStore_fst]; nofun
  | _ => intro _; dsimp only; erw [Traceful.run_failure]; exact noNewTREvent_refl tr

private theorem forall₂_append_cancel_left {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ l₂ : List α} {r₁ r₂ : List β},
      l₁.length = r₁.length → List.Forall₂ R (l₁ ++ l₂) (r₁ ++ r₂) →
      List.Forall₂ R l₁ r₁ ∧ List.Forall₂ R l₂ r₂
  | [], _, [], _, _, h => ⟨.nil, h⟩
  | _ :: _, _, [], _, hlen, _ => by cases hlen
  | [], _, _ :: _, _, hlen, _ => by cases hlen
  | _ :: _, _, _ :: _, _, hlen, .cons hhd htl =>
    let ⟨h1, h2⟩ := forall₂_append_cancel_left (Nat.succ.inj hlen) htl
    ⟨.cons hhd h1, h2⟩

private theorem forall₂_append_inv {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ l₂ : List α} {rs : List β},
      List.Forall₂ R (l₁ ++ l₂) rs →
      ∃ r₁ r₂, rs = r₁ ++ r₂ ∧ List.Forall₂ R l₁ r₁ ∧ List.Forall₂ R l₂ r₂
  | [], _, rs, h => ⟨[], rs, rfl, .nil, h⟩
  | _ :: _, _, _ :: _, .cons hhd htl =>
    let ⟨r₁, r₂, heq, h1, h2⟩ := forall₂_append_inv htl
    ⟨_ :: r₁, r₂, congrArg (_ :: ·) heq, .cons hhd h1, h2⟩

private theorem decVis_rng_mem_inv {tr tr' : ExecTrace} {stateIdx msgIdx : Nat}
    {wrapped : Bool} {v : VisEntry}
    (hv : v ∈ decVis tr tr' stateIdx msgIdx wrapped ++ exposures tr tr') (hk : v.kind = .rng) :
    ∃ x ∈ newRandoms tr tr', v = ⟨.rng, [x.1], .single, none⟩ := by
  rcases List.mem_append.mp hv with hv | hv
  · unfold decVis at hv; simp only [List.mem_append, List.mem_map] at hv
    rcases hv with (hv | ⟨x, hx, rfl⟩) | hv
    · rcases hm : tr.getMessageSentAt msgIdx with _ | b
      · simp [hm] at hv
      · simp only [hm, Option.map_some, Option.toList_some, List.mem_singleton] at hv
        subst hv; cases hk
    · exact ⟨x, hx, rfl⟩
    · rcases hr : receivedPlaintext tr tr' with _ | m
      · simp [hr] at hv
      · simp only [hr, Option.map_some, Option.toList_some, List.mem_singleton] at hv
        subst hv; cases hk
  · exfalso; have hk' := exposures_kind hv; rw [hk] at hk'; cases hk'

private theorem parsePreKeyWire_head_ne_whisper {b : HwBytes} {p : PreKeyFields}
    (hp : parsePreKeyWire b = some p) :
    (b.head? != some _root_.DY.Libsignal.TripleRatchet.Refinement.wireWhisperTag) = true := by
  cases b with
  | nil => cases hp
  | cons hd tl =>
    dsimp only [parsePreKeyWire] at hp
    by_cases htag : hd = _root_.DY.Libsignal.PQXDH.Refinement.wirePrekeyTag
    · subst htag; dsimp only [List.head?]; decide
    · simp [htag] at hp

private theorem decrypt_move_facts {interp' : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g₁ : Ghost} {tr_net : ExecTrace} {peer : Address}
    {ev : RunEvent} {m : Move} {msgIdx : Nat}
    (hdec_m : m.decryptMsgIdx? = some msgIdx)
    (hreach_m_next : (m.next tr_net).Reachable reachability)
    (hacc_vis : ∃ v ∈ m.vis tr_net, v.kind = .accept) :
    ∃ (s_dec : Step) (me : Participant) (stateIdx : Nat) (wrapped : Bool),
      s_dec.decryptMsgIdx? = some msgIdx ∧ s_dec.cls = .party ∧
      m.party? = some me ∧ s_dec.party? = some me ∧
      s_dec.FitsCmd (.recv peer) ∧ s_dec.MatchesSetupPeer r ∧
      s_dec.ok tr_net = true ∧ s_dec.PreCond tr_net ∧ s_dec.LocalOk tr_net ∧
      (∀ p' k' b', s_dec.stateLoad? = some (p', k', b') → isCurrentSnapshot tr_net k' = true) ∧
      m.next tr_net = s_dec.next tr_net ∧
      m.vis tr_net = decVis tr_net (s_dec.next tr_net) stateIdx msgIdx wrapped ++
        exposures tr_net (s_dec.next tr_net) ∧
      stepView s_dec tr_net wrapped = m.vis tr_net ∧
      (∀ x ∈ newRandoms tr_net (s_dec.next tr_net), ∃ ts', x.1 = randTerm ts' 32) ∧
      m.prekeyPath? = (if wrapped then some true else none) ∧
      (∀ p, parsePreKeyWire ev.input = some p →
        (∃ ek ∈ bobDoneBaseKeys tr_net, ecKey (gamma interp' S g₁ ek) = p.baseKey.take 33) →
        PathFaithfulAt interp' S g₁ tr_net s_dec ev.input) := by
  cases m <;> try cases hdec_m
  case' decrypt.refl me stateIdx pqIdx spqrMsgIdx wrapped =>
    have hnext : (Move.decrypt me stateIdx msgIdx pqIdx spqrMsgIdx wrapped).next tr_net =
        (Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).next tr_net := by
      dsimp only [Move.next, Move.act, Step.next, Step.toInput]; erw [stepIn_next]
      exact run_bind_pure_snd _ tr_net
    refine ⟨.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx, me, stateIdx, wrapped,
      rfl, rfl, rfl, rfl, trivial, trivial, decrypt_ok_of_accept hacc_vis, ?_, trivial, ?_, hnext,
      by dsimp only [Move.vis]; rw [hnext],
      by dsimp only [stepView, Move.vis]; rw [decrypt_ok_of_accept hacc_vis]; simp only [↓reduceIte]; rw [hnext],
      fun x hx => (by
        obtain ⟨_, h⟩ := messageDecrypt_newRandoms_32 me stateIdx msgIdx pqIdx spqrMsgIdx tr_net x hx
        exact ⟨_, congrArg Prod.fst h⟩),
      rfl, fun _ hp₀ hex _ hp' => Option.some.inj (hp'.symm.trans hp₀) ▸ hex⟩
  case' decryptSkipped.refl me stateIdx evIdx pqIdx spqrMsgIdx wrapped =>
    have hnext : (Move.decryptSkipped me stateIdx msgIdx evIdx pqIdx spqrMsgIdx wrapped).next tr_net =
        (Step.messageDecryptSkipped me stateIdx msgIdx evIdx pqIdx spqrMsgIdx).next tr_net := by
      dsimp only [Move.next, Move.act, Step.next, Step.toInput]; erw [stepIn_next]
      exact run_bind_pure_snd _ tr_net
    refine ⟨.messageDecryptSkipped me stateIdx msgIdx evIdx pqIdx spqrMsgIdx, me, stateIdx, wrapped,
      rfl, rfl, rfl, rfl, trivial, trivial, decryptSkipped_ok_of_accept hacc_vis, ?_, trivial, ?_, hnext,
      by dsimp only [Move.vis]; rw [hnext],
      by dsimp only [stepView, Move.vis]; rw [decryptSkipped_ok_of_accept hacc_vis]; simp only [↓reduceIte]; rw [hnext],
      fun x hx => (by
        obtain ⟨_, h⟩ := messageDecryptSkipped_newRandoms_32 me stateIdx msgIdx evIdx pqIdx
          spqrMsgIdx tr_net x hx
        exact ⟨_, congrArg Prod.fst h⟩),
      rfl, fun _ hp₀ hex _ hp' => Option.some.inj (hp'.symm.trans hp₀) ▸ hex⟩
  all_goals
    first
    | (dsimp only [Step.PreCond, Step.toInput]; erw [stepIn_pre]
       first
       | exact Symbolic.Swarm.CREF.TR.isCurrentSnapshot_of_decrypt_accept hreach_m_next hacc_vis
       | exact Symbolic.Swarm.CREF.TR.isCurrentSnapshot_of_decryptSkipped_accept hreach_m_next hacc_vis)
    | (intro _ _ _ hl
       have hcur : isCurrentSnapshot tr_net stateIdx = true := by
         first
         | exact Symbolic.Swarm.CREF.TR.isCurrentSnapshot_of_decrypt_accept hreach_m_next hacc_vis
         | exact Symbolic.Swarm.CREF.TR.isCurrentSnapshot_of_decryptSkipped_accept hreach_m_next hacc_vis
       exact (Prod.mk.inj (Prod.mk.inj (Option.some.inj hl)).2).1 ▸ hcur)

/-- Core forward acceptance bridge from a `MatchedPrefix` decrypt extension directly to
`ModelAcceptsTermAfterAttackerSendsM`. Shared across whisper, promoted prekey, and CLI bridges. -/
theorem acceptsViaMatchedPrefix_to_acceptsViaCliM {mode : UAMode}
    {interp' : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {who : List Participant} {evs : List CliEvent} {ev : RunEvent}
    {g' g₁ : Ghost} {ss' : List Step} {vis' : List VisEntry}
    {τ₁' : List MachineEvent} {ms' : List Move} {pieces : List HwBytes}
    {ext : List _root_.DY.Bytes} {m : Move} {msgIdx : Nat}
    {peer : Address} {out : HwBytes} {t : _root_.DY.Bytes}
    (hexp : ExplainsM mode interp' r S g' ss' vis' evs)
    (hf₂₀ : List.Forall₂ (EventMatchesEntry interp' r S g') τ₁' (runVis r ms'))
    (htr' : runTraceMoves r ms' = runTrace r ss')
    (hcmd : ev.cmd = .recv peer) (hexit : ev.exit = some (0, out))
    (hcoins : ev.coins.length = 32)
    (hpk_hdr : ∀ p, parsePreKeyWire ev.input = some p →
      p.version = 4 ∧ p.identityKey.take 33 = ecKey (pubBytes interp' (secretBytes r 0)))
    (hpieces_cases : pieces = [] ∨ pieces = [ev.coins])
    (hext_m : ∀ x ∈ ext, x.AttackerKnows (runTraceMoves r ms'))
    (hdec_m : m.decryptMsgIdx? = some msgIdx)
    (hparty_m : m.party? = some ev.party)
    (haddr : g₁.addr = g'.addr)
    (hσ_m : ∀ i, i < (runTraceMoves r ms').length → g₁.σ i = g'.σ i)
    (hmsg_m : (runTraceMoves r (ms' ++ ext.map .attackerSend)).getMessageSentAt msgIdx = some t)
    (hmp₁ : MatchedPrefix interp' r S who g₁ (ms' ++ ext.map .attackerSend ++ [m])
      (τ₁' ++ (.recv ev.input :: (pieces.map .rng ++ [.accept out])))) :
    ModelAcceptsTermAfterAttackerSendsM mode interp' r S g' ss' evs ev t := by
  obtain ⟨_, hgwf₀, ⟨hsetup_len, hsetup_reach, hswf₀, hssf₀⟩, hmev₀⟩ :=
    (explainsM_iff (m := mode)).mp hexp
  have hext : ∀ x ∈ ext, x.AttackerKnows (runTrace r ss') := htr' ▸ hext_m
  have hσ : ∀ i, i < (runTrace r ss').length → g₁.σ i = g'.σ i := htr' ▸ hσ_m
  let ms_net := ms' ++ ext.map Move.attackerSend
  let ss_net := ss' ++ ext.map Step.network
  let tr_net := runTrace r ss_net
  have htr_net_eq : tr_net = runSteps (ext.map Step.network) (runSteps ss' (setupTrace r)) :=
    runSteps_append ss' (ext.map Step.network) (setupTrace r)
  obtain ⟨htr_m_net0, hvis_m_net⟩ := runTrace_vis_attackerSend r ms' ext
  have htr_m_net : runTraceMoves r ms_net = tr_net := by rw [htr_m_net0, htr', htr_net_eq]; rfl
  have hmsg : tr_net.getMessageSentAt msgIdx = some t := htr_m_net ▸ hmsg_m
  have hrm_split₂ := Symbolic.Swarm.CREF.runMoves_append (r.setupMove :: ms_net) [m] _root_.DY.Trace.nil
  have htr_full : runTraceMoves r (ms_net ++ [m]) = m.next tr_net := by
    unfold runTraceMoves; rw [← List.cons_append, hrm_split₂]; dsimp only
    change (runMoves [m] (runTraceMoves r ms_net)).1 = m.next tr_net; rw [htr_m_net]; rfl
  have hvis_full : runVis r (ms_net ++ [m]) = runVis r ms' ++ m.vis tr_net := by
    unfold runVis; rw [← List.cons_append, hrm_split₂]; dsimp only
    change runVis r ms_net ++ (runMoves [m] (runTraceMoves r ms_net)).2 = runVis r ms' ++ m.vis tr_net
    rw [hvis_m_net, htr_m_net]; simp [runMoves]
  obtain ⟨hcompat₁, hmr₁, _, hpath₁, hread₁, hf₂_all⟩ := hmp₁
  rw [hvis_full] at hf₂_all
  have hf₂_step := (forall₂_append_cancel_left hf₂₀.length_eq hf₂_all).2
  generalize hm_vis_eq : m.vis tr_net = vis_m at hf₂_step
  cases hf₂_step with
  | cons hinp_ev hf₂_tail =>
    rename_i inp v_tail
    obtain ⟨drs, outs, hv_tail, hf₂_drs, hf₂_outs⟩ := forall₂_append_inv hf₂_tail
    cases hf₂_outs with
    | cons hvacc_ev hf₂_nil =>
      rename_i v_acc _; cases hf₂_nil; subst hv_tail
      have hvacc_mem : v_acc ∈ m.vis tr_net := by rw [hm_vis_eq]; simp
      obtain ⟨s_dec, me, stateIdx, wrapped, hs_dec_idx, hs_cls, hm_party, hs_party, hs_fits,
        hs_peer, hs_ok, hs_pre, hs_loc, hs_cur, _, hm_vis_dec, hstepView, hnr_32, hm_pp,
        hs_path⟩ := decrypt_move_facts (interp' := interp') (r := r) (S := S) (g₁ := g₁)
          (peer := peer) (ev := ev) hdec_m (htr_full ▸ hmr₁.2.2.1.1) ⟨v_acc, hvacc_mem, hvacc_ev.1.symm⟩
      have hme_eq : me = ev.party := Option.some.inj (hm_party.symm.trans hparty_m)
      have hm_vis_npre : ∀ v ∈ m.vis tr_net, v.layout ≠ .preKeySend := fun v hv =>
        (List.mem_append.mp (hm_vis_dec ▸ hv)).elim
          decVis_layout_ne_preKeySend exposures_layout_ne_preKeySend
      have hm_vis_npki : ∀ v ∈ m.vis tr_net, v.kind ≠ .recv → ∀ eks, v.layout ≠ .preKeyInner eks :=
        fun v hv hk eks => (List.mem_append.mp (hm_vis_dec ▸ hv)).elim
          (fun h => decVis_layout_ne_preKeyInner_of_kind_ne_recv h hk eks)
          (fun h => exposures_layout_ne_preKeyInner h eks)
      have hvacc_bm : BytesMatchEntry interp' r S g₁ .accept out v_acc :=
        (eventMatchesEntry_accept_iff (hm_vis_npre v_acc hvacc_mem)
          (hm_vis_npki v_acc hvacc_mem (by rw [← hvacc_ev.1]; nofun))).mp hvacc_ev
      have hdec_cons := Symbolic.Swarm.CREF.decVis_cons_of_getMessageSentAt_some
        (tr' := s_dec.next tr_net) (stateIdx := stateIdx) (wrapped := wrapped) hmsg
      have hinp_eq : inp = ⟨.recv, [t],
          if wrapped then .preKeyInner (sessionBaseKeys tr_net stateIdx) else .whisper, none⟩ := by
        have h1 := hm_vis_eq.symm.trans hm_vis_dec
        rw [hdec_cons, List.cons_append] at h1; exact (List.cons.inj h1).1
      have hinp_bm : BytesMatchEntry interp' r S g₁ .recv ev.input inp :=
        (eventMatchesEntry_recv_iff (hm_vis_npre inp (by rw [hm_vis_eq]; simp))
          (fun _ _ => hpk_hdr)).mp hinp_ev
      have hwrap_eq : wrapped = runWrapped ev := by
        have hbm := hinp_bm.2; rw [hinp_eq] at hbm
        rw [show runWrapped ev = (ev.input.head? !=
          some _root_.DY.Libsignal.TripleRatchet.Refinement.wireWhisperTag) by unfold runWrapped; rw [hcmd]]
        cases wrapped
        · obtain ⟨_, _, hb_eq⟩ := hbm; rw [hb_eq]; simp
        · obtain ⟨_, _, _, hp_wire, _⟩ := hbm; exact (parsePreKeyWire_head_ne_whisper hp_wire).symm
      have hcc_ms := Symbolic.Swarm.CREF.callCount_eq_callStarts_length hf₂₀
      have ht_kn := getMessageSentAt_attackerKnows hmsg
      let τ_all : List MachineEvent :=
        τ₁' ++ (MachineEvent.recv ev.input :: (pieces.map MachineEvent.rng ++ [MachineEvent.accept out]))
      have hzip_mem : (MachineEvent.recv ev.input, inp) ∈ τ_all.zip (runVis r (ms_net ++ [m])) := by
        dsimp only [τ_all]
        rw [hvis_full, hm_vis_eq, List.zip_append hf₂₀.length_eq]
        exact List.mem_append_right _ (List.mem_cons_self ..)
      have hrf_step : ReadsFaithfully interp' r S g₁ tr_net inp ev.input := by
        have hrd := hread₁ (MachineEvent.recv ev.input, inp) hzip_mem (by rw [hinp_eq])
        dsimp only [ReadsFaithfully, eventBytes] at hrd ⊢; rw [hinp_eq] at hrd ⊢
        cases wrapped
        · simp only [Bool.false_eq_true, ↓reduceIte] at hrd ⊢
          cases h_in : ev.input with
          | nil => trivial
          | cons _ _ => rw [h_in] at hrd; exact ⟨ht_kn, hrd.2⟩
        · simp only [↓reduceIte] at hrd ⊢; exact fun p hp => ⟨ht_kn, (hrd p hp).2⟩
      have htake_ms : (ms_net ++ [m]).take ms_net.length = ms_net := List.take_left' rfl
      have hpf_step : PathFaithfulAt interp' S g₁ tr_net s_dec ev.input := fun p hp => by
        have hw_true : wrapped = true := by
          rw [hwrap_eq, show runWrapped ev = (ev.input.head? !=
            some _root_.DY.Libsignal.TripleRatchet.Refinement.wireWhisperTag) by unfold runWrapped; rw [hcmd]]
          exact parsePreKeyWire_head_ne_whisper hp
        have hcs_app : (callStarts τ_all)[callCount (runVis r ((ms_net ++ [m]).take ms_net.length))]? =
            some (.recv ev.input) := by
          dsimp only [τ_all]
          rw [htake_ms, hvis_m_net, hcc_ms]
          unfold callStarts
          rw [List.filter_append, List.filter_cons_of_pos rfl,
            List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]; rfl
        have hiff := hpath₁ ms_net.length m true ev.input p (by simp [ms_net])
          (by rw [hm_pp, hw_true]; rfl) hcs_app hp
        rw [htake_ms, htr_m_net] at hiff
        exact hs_path p hp (hiff.mp rfl) p hp
      have hdrs_f2_bm : List.Forall₂ (BytesMatchEntry interp' r S g₁ .rng) pieces drs := by
        rcases hpieces_cases with rfl | rfl
        · rw [List.map_nil] at hf₂_drs; cases hf₂_drs; exact .nil
        · rw [List.map_cons, List.map_nil] at hf₂_drs
          cases hf₂_drs with
          | @cons _ v_rng _ _ hd_rng htl_rng =>
            cases htl_rng
            have hv_mem : v_rng ∈ m.vis tr_net := by rw [hm_vis_eq]; simp
            exact .cons ((eventMatchesEntry_rng_iff (hm_vis_npre v_rng hv_mem)
              (hm_vis_npki v_rng hv_mem (by rw [← hd_rng.1]; nofun))).mp hd_rng) .nil
      have hdrs_match : DrawsMatch interp' r S g₁ drs ev.coins :=
        ⟨pieces,
         (fun p hp => by rcases hpieces_cases with rfl | rfl
                         · cases hp
                         · rcases List.mem_singleton.mp hp with rfl; intro hnil; rw [hnil] at hcoins; cases hcoins),
         (by rcases hpieces_cases with rfl | rfl; exact List.nil_prefix; simp), hdrs_f2_bm⟩
      have hfr : Symbolic.Swarm.CREF.CBadSigmaFrame g' g₁ (runTrace r ss').length :=
        ⟨fun i hi len => congrFun (hσ i hi) len, haddr⟩
      have hreach_ss' := runSteps_reachable ss' hsetup_reach hswf₀
      have htr_lt := Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_of_reachable interp' S g'
        (runTrace r ss').length hreach_ss' (Nat.le_refl _)
      have hvis_lt := matchesEventsM_visStampsLt hmev₀ hsetup_reach hswf₀ (Nat.le_refl _) htr_lt
      have hgwf₁_pre := ghostWF_transfer hfr hvis_lt hgwf₀
      have hgwf₁ : GhostWF g₁ (vis' ++ m.vis tr_net) := by
        refine ⟨fun v hv => (List.mem_append.mp hv).elim (hgwf₁_pre.1 v) fun hv_m hk ts n _ hrt => ?_,
          hgwf₁_pre.2.1, fun v hv hk => (List.mem_append.mp hv).elim (fun h1 => hgwf₁_pre.2.2 v h1 hk)
            fun hv_m => False.elim ?_⟩
        · obtain ⟨x, hx_nr, hv_eq⟩ := decVis_rng_mem_inv (hm_vis_dec ▸ hv_m) hk
          obtain ⟨ts', hts'⟩ := hnr_32 x hx_nr
          rw [hv_eq, hts'] at hrt; simp only [List.mem_singleton] at hrt
          obtain ⟨hts_eq, hn_eq⟩ := Symbolic.Proofs.Swarm.Leaves.IC13_Stage1Kyber.randTerm_inj hrt
          have hv_drs : v ∈ drs := by
            rw [hm_vis_eq] at hv_m
            rcases List.mem_cons.mp hv_m with rfl | h2
            · rw [hinp_eq] at hk; cases hk
            · rcases List.mem_append.mp h2 with hd | ha
              · exact hd
              · rcases List.mem_singleton.mp ha with rfl; have h1 := hvacc_bm.1; rw [hk] at h1; cases h1
          rcases hpieces_cases with rfl | rfl
          · cases hdrs_f2_bm; cases hv_drs
          · cases hdrs_f2_bm with
            | cons hbm_rng htl =>
              cases htl; rcases List.mem_singleton.mp hv_drs with rfl
              have hgam : gamma interp' S g₁ (randTerm ts' 32) = ev.coins := by
                have hbm := hbm_rng.2; rw [hv_eq, hts'] at hbm; exact (List.cons.inj hbm).1
              rw [gamma_randTerm_eq interp' S g₁ ts' 32 (by decide)] at hgam
              rw [hts_eq, hn_eq, hgam, hcoins]
        · rw [hm_vis_eq] at hv_m
          rcases List.mem_cons.mp hv_m with rfl | h2
          · exact absurd (hinp_ev.1.trans hk) (by intro h; cases h)
          · rcases List.mem_append.mp h2 with hd | ha
            · rcases hpieces_cases with rfl | rfl
              · cases hdrs_f2_bm; cases hd
              · cases hdrs_f2_bm with
                | cons hbm_rng htl =>
                  cases htl; rcases List.mem_singleton.mp hd with rfl
                  exact absurd (hbm_rng.1.trans hk) (by decide)
            · rcases List.mem_singleton.mp ha with rfl
              exact absurd (hvacc_ev.1.trans hk) (by intro h; cases h)
      have hmev₁_pre := matchesEventsM_transfer hfr hmev₀ hsetup_reach hswf₀ (Nat.le_refl _)
      have hswf_net := (stepsWF_append_iff ss' (ext.map Step.network) (setupTrace r)).mpr
        ⟨hswf₀, stepsWF_network_map ext (runTrace r ss') hext⟩
      have hswf_all := (stepsWF_append_iff ss_net [s_dec] (setupTrace r)).mpr
        ⟨hswf_net, ⟨hs_pre, hs_loc, trivial⟩⟩
      have hssf_net := stepsStateFaithful_append_noLoad (δ := ext.map Step.network) hssf₀
        fun x hx => by rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rfl
      have hssf_all := Symbolic.Swarm.CREF.stepsStateFaithful_snoc_of_isCurrentSnapshot_gen hssf_net hs_cur
      have hrm_ev : RunMatches interp' r S g₁ tr_net s_dec ev (m.vis tr_net) (activeBundleIds evs) :=
        ⟨hs_cls, by rw [hs_party, hme_eq], by rw [hcmd]; exact hs_fits, hs_peer, hs_ok,
          ⟨out, hexit⟩, by rw [← hwrap_eq, hstepView], inp, drs, [v_acc], hm_vis_eq,
          by rw [show inputKind ev = .recv by unfold inputKind; rw [hcmd]]; exact hinp_bm,
          hdrs_match, by unfold OutputsMatch; rw [hexit, hcmd]; exact ⟨v_acc, rfl, hvacc_bm⟩,
          hrf_step, hpf_step⟩
      have hmev_all := matchesEventsM_snoc_run1 hmev₁_pre
        (fun x hx => by rcases List.mem_map.mp hx with ⟨_, _, rfl⟩; rfl) (htr_net_eq ▸ hrm_ev)
      exact (modelAcceptsM_iff (m := mode)).mpr
        ⟨ext, s_dec, msgIdx, g₁, vis' ++ m.vis tr_net, hext, hs_dec_idx, haddr, hσ, hmsg,
          (explainsM_iff (m := mode)).mpr
            ⟨hcompat₁, hgwf₁, ⟨hsetup_len, hsetup_reach, hswf_all, hssf_all⟩,
              htr_net_eq ▸ hmev_all⟩⟩

/-- Lifts a `ModelAcceptsTermAfterCoinSplit` witness on `(τ₁', g', ms')` with `pieces ∈ {[], [ev.coins]}`
to `ModelAcceptsTermAfterAttackerSendsM` on `(g', ss')`. -/
theorem acceptsViaCoinSplit_to_acceptsViaCliM {mode : UAMode}
    {interp' : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {who : List Participant} {ok : Nat → Bool} {evs : List CliEvent} {ev : RunEvent}
    {g' : Ghost} {ss' : List Step} {vis' : List VisEntry}
    {τ₁' : List MachineEvent} {ms' : List Move} {pieces : List HwBytes}
    {peer : Address} {out : HwBytes} {t : _root_.DY.Bytes}
    (hexp : ExplainsM mode interp' r S g' ss' vis' evs)
    (hf₂₀ : List.Forall₂ (EventMatchesEntry interp' r S g') τ₁' (runVis r ms'))
    (htr' : runTraceMoves r ms' = runTrace r ss')
    (hwho_ev : who[(callStarts τ₁').length]? = some ev.party)
    (hcmd : ev.cmd = .recv peer) (hexit : ev.exit = some (0, out))
    (hcoins : ev.coins.length = 32)
    (hpk_hdr : ∀ p, parsePreKeyWire ev.input = some p →
      p.version = 4 ∧ p.identityKey.take 33 = ecKey (pubBytes interp' (secretBytes r 0)))
    (hpieces_cases : pieces = [] ∨ pieces = [ev.coins])
    (hacc_cs : ModelAcceptsTermAfterCoinSplit interp' r S who ok g' ms' τ₁' (.recv ev.input)
      (pieces.map .rng ++ [.accept out]) t) :
    ModelAcceptsTermAfterAttackerSendsM mode interp' r S g' ss' evs ev t := by
  obtain ⟨ext, m, msgIdx, k, pt, g₁, hext_m, hdec_m, haddr, hσ_m, hmsg_m, hk_acc, _, hexm₁⟩ := hacc_cs
  have htake_eq : out = pt ∧
      (pieces.map MachineEvent.rng ++ [MachineEvent.accept pt]).take (k + 1) =
        pieces.map MachineEvent.rng ++ [MachineEvent.accept pt] := by
    rcases hpieces_cases with rfl | rfl
    · cases k with
      | zero => simp only [List.map_nil, List.nil_append, List.getElem?_cons_zero, Option.some.injEq,
          MachineEvent.accept.injEq] at hk_acc; exact ⟨hk_acc, rfl⟩
      | succ _ => simp at hk_acc
    · rcases k with _ | _ | _
      · simp at hk_acc
      · simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
          List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
          MachineEvent.accept.injEq] at hk_acc; exact ⟨hk_acc, rfl⟩
      · simp at hk_acc
  rcases htake_eq with ⟨rfl, htake_k⟩
  rw [htake_k] at hexm₁
  let ms_net := ms' ++ ext.map Move.attackerSend
  have hvis_m_net : runVis r ms_net = runVis r ms' := (runTrace_vis_attackerSend r ms' ext).2
  have hparty_m : m.party? = some ev.party := by
    cases hm : m with
    | decrypt me _ _ _ _ _ | decryptSkipped me _ _ _ _ _ _ =>
      have hr := hexm₁.1.2.2.1 ms_net.length m me (by simp [ms_net]) (by rw [hm]; rfl)
      have htk : (ms_net ++ [m]).take ms_net.length = ms_net := List.take_left' rfl
      rw [htk, hvis_m_net, Symbolic.Swarm.CREF.callCount_eq_callStarts_length hf₂₀] at hr
      exact congrArg some (Option.some.inj (hr.symm.trans hwho_ev))
    | _ => rw [hm] at hdec_m; cases hdec_m
  exact acceptsViaMatchedPrefix_to_acceptsViaCliM hexp hf₂₀ htr' hcmd hexit hcoins hpk_hdr
    hpieces_cases hext_m hdec_m hparty_m haddr hσ_m hmsg_m hexm₁.1

/-- Parametric forward acceptance bridge from move-level to step-level explanations. -/
theorem acceptsViaCliMoves_to_acceptsViaCliM {mode : UAMode}
    {interp' : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {who : List Participant} {ok : Nat → Bool} {evs : List CliEvent} {ev : RunEvent}
    {g' : Ghost} {ss' : List Step} {vis' : List VisEntry}
    {τ₁' : List MachineEvent} {ms' : List Move}
    {peer : Address} {out : HwBytes} {σ_rest : List MachineEvent} {t : Bytes}
    (_hwf : ProtocolSetupWF r) (_hS : SemReady interp' r S)
    (hsched : SchedFits (callsOf (evs ++ [.run ev])) who ok)
    (hexp : ExplainsM mode interp' r S g' ss' vis' evs)
    (hexp_c : ExplainsCli interp' r S who ok (flatEvents evs) τ₁' g' ms')
    (htr' : runTraceMoves r ms' = runTrace r ss')
    (hcmd : ev.cmd = .recv peer) (hexit : ev.exit = some (0, out))
    (hcoins : ev.coins.length = 32)
    (hpk_hdr : ∀ p, parsePreKeyWire ev.input = some p →
      p.version = 4 ∧ p.identityKey.take 33 = ecKey (pubBytes interp' (secretBytes r 0)))
    (hacc_m : ModelAcceptsTermAfterAttackerSendsMoves interp' r S who ok g' ms' τ₁' (.recv ev.input)
      (.rng ev.coins :: .accept out :: σ_rest) t) :
    ModelAcceptsTermAfterAttackerSendsM mode interp' r S g' ss' evs ev t := by
  have hwho_ev : who[(callStarts τ₁').length]? = some ev.party := by
    rw [callStarts_eq_of_coinSplit hexp_c.1, callStarts_flatEvents_length]
    have hfs : failedSend ev = false := by unfold failedSend; rw [hcmd]
    have hc_eq : callsOf (evs ++ [.run ev]) = callsOf evs ++ [(ev.party, runOk ev)] := by
      rw [callsOf_append]; simp [callsOf, hfs]
    obtain ⟨_, hwho_eq⟩ := hsched.1
    rw [hc_eq, List.map_append, List.append_assoc] at hwho_eq
    have hlen : ((callsOf evs).map Prod.fst).length = (callsOf evs).length := List.length_map ..
    rw [← hwho_eq, List.getElem?_append_right (by rw [hlen]), hlen, Nat.sub_self]; rfl
  rcases (Symbolic.Swarm.Coinsplit.P3.acceptsViaCli_iff_two_mids hcoins).mp hacc_m with h0 | h1
  · exact acceptsViaCoinSplit_to_acceptsViaCliM hexp hexp_c.2.1.2.2.2.2.2 htr' hwho_ev hcmd hexit
      hcoins hpk_hdr (Or.inl rfl) h0
  · exact acceptsViaCoinSplit_to_acceptsViaCliM hexp hexp_c.2.1.2.2.2.2.2 htr' hwho_ev hcmd hexit
      hcoins hpk_hdr (Or.inr rfl) h1

/-- On an accepted 32-byte-coins `recv` run `ev`, any `ModelAcceptsTermAfterAttackerSendsMoves`
extension of `(τ₁', g', ms')` lifts to a `Step`-level `ModelAcceptsTermAfterAttackerSendsClassical`
extension of `(g', ss')`. -/
theorem acceptsViaCliMoves_to_acceptsViaCli
    {interp' : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    {who : List Participant} {ok : Nat → Bool} {evs : List CliEvent} {ev : RunEvent}
    {g' : Ghost} {ss' : List Step} {vis' : List VisEntry}
    {τ₁' : List MachineEvent} {ms' : List Move}
    {peer : Address} {out : HwBytes} {σ_rest : List MachineEvent} {t : _root_.DY.Bytes}
    (hwf : ProtocolSetupWF r) (hS : SemReady interp' r S)
    (hsched : SchedFits (callsOf (evs ++ [.run ev])) who ok)
    (hexp : ExplainsClassical interp' r S g' ss' vis' evs)
    (hexp_c : ExplainsCli interp' r S who ok (flatEvents evs) τ₁' g' ms')
    (htr' : runTraceMoves r ms' = runTrace r ss')
    (hcmd : ev.cmd = .recv peer) (hexit : ev.exit = some (0, out))
    (hcoins : ev.coins.length = 32)
    (hpk_hdr : ∀ p, parsePreKeyWire ev.input = some p →
      p.version = 4 ∧ p.identityKey.take 33 = ecKey (pubBytes interp' (secretBytes r 0)))
    (hacc_m : ModelAcceptsTermAfterAttackerSendsMoves interp' r S who ok g' ms' τ₁' (.recv ev.input)
      (.rng ev.coins :: .accept out :: σ_rest) t) :
    ModelAcceptsTermAfterAttackerSendsClassical interp' r S g' ss' evs ev t :=
  acceptsViaCliMoves_to_acceptsViaCliM (mode := .classical)
    hwf hS hsched hexp hexp_c htr' hcmd hexit hcoins hpk_hdr hacc_m

end Symbolic.Proofs.Swarm.UA.XlateMovesToCli
