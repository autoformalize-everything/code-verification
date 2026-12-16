/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.DefsI0
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.NfeParse
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.NfeRealRand
public import Symbolic.Proofs.Swarm.COMPOSED.CompTrace -- proof-setup: allow-public-import
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.NfeTrace
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.NfeStepInv
import BugInjection.Proofs.Spec.SyntheticRecvCommon.PeelAgreeKit
import BugInjection.Proofs.Spec.SyntheticRecvCommon.EncMsgRepKit
import Symbolic.Proofs.Swarm.CREF.TRView
import Symbolic.Proofs.Swarm.CREF.BobRecBaseKeyMono
import Symbolic.Proofs.Swarm.CREF.BobRecBaseKeyStart
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptTie
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptExplainPureA
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.BobStartRun
import Symbolic.Proofs.Swarm.CREF.TR.RecvDec
import DY.Trace.Basic
import DY.Trace.Monad
import DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Manipulation

/-!
# Polymorphic Prefix Invariants and Call 23 Fresh-`dhs` Extraction
-/

public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeRealStep

open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (Participant Traceful ExecTrace ExecTraceTypes)
open DY.Libsignal.HwEvents (RunEvent CliEvent)
open DY.Libsignal.TripleRatchet
  (TRState TRSignalMsg TREvent RecvChain isCurrentSnapshot findRecvChain setRecvChain
   maxReceiverChains receiveSignalMsg messageDecrypt messageDecryptSkipped)
open DY.Libsignal.Composed (reachability)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup OpaqueSymbolSemantics Ghost Step VisEntry BundlePreKeyIds Move
   gamma ecKey randTerm bobDoneBaseKeys received receivedPlaintext
   bobOpkPk bobVis decVis exposures stepView setupTrace runSteps StepsWF RunRejected
   RunMatches OutputsMatch ReadsFaithfully PreKeyRecvMatches PreKeyRecvOpkMatches
   nextBundleIds MatchesEventsAt runWrapped)
open Symbolic.Swarm.COMPOSED.CompTrace
  (TRStEntry TREvE TRStE at?_le_some at?_append_cases proj_inj_eq run_bind_fst)
open Symbolic.Swarm.CREF
  (bks_stored_of_getLocalState rpkT_bobStart_inv rpkT_bobDoneBaseKeys_bobStartTr
   rpkR_finalSt rpkR_bobStartTr_last rpkBH_trStateStoredAt_bobStartTr
   rpkT_getMessageSentAt_of_at? rpkT_receiveSignalMsg_some
   bobRatchetedSt bobRatchetedChain at?_append_length)
open Symbolic.Swarm.CREF.TR.RecvDec
  (getLocalState_snd at?_append_of_lt at?_eq_none_of_le at?_append_non_entry
   at?_stEntry_logSkippedKeysTr trDhRatchetState decRatchetPreTr
   logSkippedKeysTr logSkippedKeysTr_length decRatchetPreTr_length
   decTailTr decrypt_next_ratchet_eq)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (StT encSt rnd)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CleanTraceKit
  (append_len at?_append_at encTrGen encTrGen_le)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PeelAgreeKit
  (pin_current_snapshot step_messageEncrypt_inv findRecvChain_none_of_map_inj
   encTrGen_at_and_unique decrypt_noPartyState_absurd decryptSkipped_noPartyState_absurd
   bobStart_accept_inv bobStart_whisper_absurd decryptStep_unpack decTailTr_at_and_unique)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.EncMsgRepKit (recv_outputs_accept)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.DefsI0 (evictedPubOfIdx)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeParse
  (ev evictedPubOfIdx_inj ev_not_rejected ev_alice ev_bob_send ev_bob_recv
   ev3_preKey_fields WhisperInputSpec
   ev7_whisper ev11_whisper ev15_whisper ev19_whisper ev23_whisper)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeTrace
  (NoBobState noBobState_setupTrace NoNewBobState noNewBobState_trans
   noNewBobState_runSteps_network noNewBobState_step_alice noBobState_of_noNew
   bobDoneBaseKeys_mono setRecvChain_map_ratchetKey step_le_next runSteps_append
   stepsWF_append_right step_invisible_eq_network preCond_messageEncrypt
   preCond_messageDecrypt preCond_messageDecryptSkipped step_next_bobStart
   step_ok_encryptAbort_false step_ok_decrypt step_next_decrypt step_ok_decryptSkipped)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeStepInv
  (not_decryptSkipped_of_find_none decrypt_ratchet_inv exposures_kind_leak)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeRealRand
  (NetRandAt netRandAt_decTailTr_ratchet)

attribute [local irreducible] Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeParse.ev

@[expose] def BobActiveReal (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (recvIdxs : List (Fin 16)) (dhsOpt : Option DY.Bytes)
    (tr : ExecTrace) : Prop :=
  (∀ i st, (tr.at? i : Option TRStEntry) = some ⟨⟨"bob", st⟩⟩ → st.initiator = false) ∧
  (∃ idxB stB,
    (tr.at? idxB : Option TRStEntry) = some ⟨⟨"bob", stB⟩⟩ ∧
    (∀ j st, idxB < j → (tr.at? j : Option TRStEntry) ≠ some ⟨⟨"bob", st⟩⟩) ∧
    stB.recv.map (fun c => gamma interp S g c.ratchetKey) = recvIdxs.map evictedPubOfIdx ∧
    (∀ d, dhsOpt = some d → stB.dhs = d)) ∧
  (∃ ek ∈ bobDoneBaseKeys tr,
    ecKey (gamma interp S g ek) = ecKey (evictedPubOfIdx ⟨3, by decide⟩))

private theorem bobActiveReal_forget_dhs {interp S g recvIdxs dhsOpt tr}
    (h : BobActiveReal interp S g recvIdxs dhsOpt tr) :
    BobActiveReal interp S g recvIdxs none tr :=
  let ⟨hrole, ⟨idxB, stB, hatB, hmaxB, hrecv, _⟩, hdone⟩ := h
  ⟨hrole, ⟨idxB, stB, hatB, hmaxB, hrecv, fun _ hd => nomatch hd⟩, hdone⟩

private theorem at?_of_le_lt_local {E : Type} [ExecTraceTypes.Has E] {tr tr' : ExecTrace}
    (hle : tr ≤ tr') {i : Nat} (hi : i < tr.length) :
    (tr'.at? i : Option E) = (tr.at? i : Option E) := by
  have hi' : i < tr'.length := Nat.lt_of_lt_of_le hi (DY.Trace.length_le tr tr' hle)
  unfold DY.Trace.at?; simp only [hi, hi', ↓reduceDIte, DY.Trace.at_le tr tr' i hi hle]

theorem noNewBobState_preserves_active_real {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {recvIdxs : List (Fin 16)}
    {dhsOpt : Option DY.Bytes} {tr tr' : ExecTrace}
    (hnew : NoNewBobState tr tr') (hinv : BobActiveReal interp S g recvIdxs dhsOpt tr) :
    BobActiveReal interp S g recvIdxs dhsOpt tr' := by
  obtain ⟨hrole, ⟨idxB, stB, hatB, hmaxB, hrecv, hdhs⟩, ⟨ek, hek, hek_eq⟩⟩ := hinv
  refine ⟨fun i st hat => ?_, ⟨idxB, stB, at?_le_some hnew.1 hatB, fun j st hj hat => ?_, hrecv, hdhs⟩,
    ⟨ek, bobDoneBaseKeys_mono hnew.1 hek, hek_eq⟩⟩
  · by_cases hlt : i < tr.length
    · rw [at?_of_le_lt_local hnew.1 hlt] at hat; exact hrole i st hat
    · exact False.elim (hnew.2 i st (Nat.le_of_not_lt hlt) hat)
  · by_cases hlt : j < tr.length
    · rw [at?_of_le_lt_local hnew.1 hlt] at hat; exact hmaxB j st hj hat
    · exact hnew.2 j st (Nat.le_of_not_lt hlt) hat

theorem bobActiveReal_pin_state {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {recvIdxs : List (Fin 16)}
    {dhsOpt : Option DY.Bytes} {tr : ExecTrace} {stateIdx : Nat} {st : TRState}
    (hinv : BobActiveReal interp S g recvIdxs dhsOpt tr)
    (hst : ((DY.PersistentLocalState.getLocalState "bob" stateIdx : Traceful TRState).run tr).1 =
      some st)
    (hcur : isCurrentSnapshot tr stateIdx = true) :
    st.initiator = false ∧
    st.recv.map (fun c => gamma interp S g c.ratchetKey) = recvIdxs.map evictedPubOfIdx ∧
    (∀ d, dhsOpt = some d → st.dhs = d) := by
  obtain ⟨hrole, ⟨idxB, stB, hatB, hmaxB, hrecv, hdhs⟩, _⟩ := hinv
  obtain ⟨rfl, rfl⟩ := pin_current_snapshot hatB hmaxB hrole hst hcur
  exact ⟨hrole _ _ hatB, hrecv, hdhs⟩

private theorem bobActiveReal_of_unique_new {interp S g recvIdxs recvIdxs' dhsOpt dhsOpt' tr tr'}
    (hinv : BobActiveReal interp S g recvIdxs dhsOpt tr) (hle : tr ≤ tr')
    {idxB' : Nat} {stB' : TRState} (hge : tr.length ≤ idxB')
    (hat' : (tr'.at? idxB' : Option TRStEntry) = some ⟨⟨"bob", stB'⟩⟩)
    (huniq : ∀ j st, tr.length ≤ j →
      (tr'.at? j : Option TRStEntry) = some ⟨⟨"bob", st⟩⟩ → j = idxB' ∧ st = stB')
    (hinit' : stB'.initiator = false)
    (hrecv' : stB'.recv.map (fun c => gamma interp S g c.ratchetKey) = recvIdxs'.map evictedPubOfIdx)
    (hdhs' : ∀ d, dhsOpt' = some d → stB'.dhs = d) :
    BobActiveReal interp S g recvIdxs' dhsOpt' tr' := by
  obtain ⟨hrole, _, ⟨ek, hek, hek_eq⟩⟩ := hinv
  refine ⟨fun i st hat => ?_, ⟨idxB', stB', hat', fun j st hj hat => ?_, hrecv', hdhs'⟩,
    ⟨ek, bobDoneBaseKeys_mono hle hek, hek_eq⟩⟩
  · by_cases hlt : i < tr.length
    · rw [at?_of_le_lt_local hle hlt] at hat; exact hrole i st hat
    · obtain ⟨_, rfl⟩ := huniq i st (Nat.le_of_not_lt hlt) hat; exact hinit'
  · obtain ⟨hj_eq, _⟩ := huniq j st (by omega) hat; omega

theorem findRecvChain_none_of_not_mem_real {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {recv : List RecvChain} {recvIdxs : List (Fin 16)} {pk : DY.Bytes} {pkIdx : Fin 16}
    (hrecv : recv.map (fun c => gamma interp S g c.ratchetKey) = recvIdxs.map evictedPubOfIdx)
    (hpk : gamma interp S g pk = evictedPubOfIdx pkIdx) (hnotMem : pkIdx ∉ recvIdxs) :
    findRecvChain recv pk = none :=
  findRecvChain_none_of_map_inj evictedPubOfIdx_inj hrecv hpk hnotMem

private theorem stepsWF_append_left :
    ∀ (pre : List Step) {ss : List Step} {tr : ExecTrace},
      StepsWF (pre ++ ss) tr → StepsWF pre tr
  | [], _, _, _ => trivial
  | _ :: xs, _, _, ⟨hpre, hlok, hwf⟩ => ⟨hpre, hlok, stepsWF_append_left xs hwf⟩

private theorem runSteps_reachable_local :
    ∀ (ss : List Step) {tr : ExecTrace},
      tr.Reachable reachability → StepsWF ss tr → (runSteps ss tr).Reachable reachability
  | [], _, h, _ => h
  | s :: ss, _, h, ⟨hpre, _, hwf⟩ =>
    runSteps_reachable_local ss (DY.Trace.Reachable.Step s.toInput hpre h) hwf

private theorem peel_with_lok {interp r S g initIds tr ss ev evs vis}
    (hnotRej : ¬ RunRejected ev) (hreach : tr.Reachable reachability) (hwf : StepsWF ss tr)
    (hm : MatchesEventsAt interp r S g initIds tr ss (.run ev :: evs) vis) :
    ∃ pre s ss' v vs,
      (∀ x ∈ pre, ∃ msg, x = .network msg) ∧ StepsWF pre tr ∧
      (runSteps pre tr).Reachable reachability ∧ s.PreCond (runSteps pre tr) ∧
      s.LocalOk (runSteps pre tr) ∧ (s.next (runSteps pre tr)).Reachable reachability ∧
      StepsWF ss' (s.next (runSteps pre tr)) ∧ runSteps ss tr = runSteps ss' (s.next (runSteps pre tr)) ∧
      RunMatches interp r S g (runSteps pre tr) s ev v initIds ∧
      MatchesEventsAt interp r S g (nextBundleIds initIds ev) (s.next (runSteps pre tr)) ss' evs vs := by
  cases hm with
  | run0 _ hrej _ => exact False.elim (hnotRej hrej)
  | @run1 _ _ pre s ss' _ _ v vs hinv hrm hrest =>
    have hwf_pre := stepsWF_append_left pre hwf
    have hreach_pre := runSteps_reachable_local pre hreach hwf_pre
    obtain ⟨hpre, hlok, hwf_tail⟩ := stepsWF_append_right pre hwf
    exact ⟨pre, s, ss', v, vs, fun x hx => step_invisible_eq_network (hinv x hx),
      hwf_pre, hreach_pre, hpre, hlok, DY.Trace.Reachable.Step s.toInput hpre hreach_pre,
      hwf_tail, runSteps_append pre (s :: ss') tr, hrm, hrest⟩

theorem matchesEventsAt_run_peel_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {ss : List Step}
    {ev : RunEvent} {evs : List CliEvent} {vis : List VisEntry}
    (hnotRej : ¬ RunRejected ev) (hreach : tr.Reachable reachability) (hwf : StepsWF ss tr)
    (hm : MatchesEventsAt interp r S g initIds tr ss (.run ev :: evs) vis) :
    ∃ pre s ss' v vs,
      (∀ x ∈ pre, ∃ msg, x = .network msg) ∧ StepsWF pre tr ∧
      (runSteps pre tr).Reachable reachability ∧ s.PreCond (runSteps pre tr) ∧
      (s.next (runSteps pre tr)).Reachable reachability ∧
      StepsWF ss' (s.next (runSteps pre tr)) ∧
      runSteps ss tr = runSteps ss' (s.next (runSteps pre tr)) ∧
      RunMatches interp r S g (runSteps pre tr) s ev v initIds ∧
      MatchesEventsAt interp r S g (nextBundleIds initIds ev)
        (s.next (runSteps pre tr)) ss' evs vs := by
  obtain ⟨pre, s, ss', v, vs, h1, h2, h3, h4, _, h5, h6, h7, h8, h9⟩ :=
    peel_with_lok hnotRej hreach hwf hm
  exact ⟨pre, s, ss', v, vs, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

private theorem alice_step_noBobState_real {interp r S g initIds tr pre s e v}
    (h0 : NoBobState tr) (hnet : ∀ x ∈ pre, ∃ msg, x = .network msg) (halice : e.party = "alice")
    (hrm : RunMatches interp r S g (runSteps pre tr) s e v initIds) :
    NoBobState (s.next (runSteps pre tr)) :=
  noBobState_of_noNew (noNewBobState_trans (noNewBobState_runSteps_network pre tr hnet)
    (noNewBobState_step_alice (runSteps pre tr) hrm.1 (hrm.2.1.trans (congrArg some halice)))) h0

private theorem alice_step_active_real {interp r S g recvIdxs dhsOpt initIds tr pre s e v}
    (hinv : BobActiveReal interp S g recvIdxs dhsOpt tr)
    (hnet : ∀ x ∈ pre, ∃ msg, x = .network msg) (halice : e.party = "alice")
    (hrm : RunMatches interp r S g (runSteps pre tr) s e v initIds) :
    BobActiveReal interp S g recvIdxs dhsOpt (s.next (runSteps pre tr)) :=
  noNewBobState_preserves_active_real (noNewBobState_trans (noNewBobState_runSteps_network pre tr hnet)
    (noNewBobState_step_alice (runSteps pre tr) hrm.1 (hrm.2.1.trans (congrArg some halice)))) hinv

private theorem bob_call3_step_real {interp r S g initIds tr pre s v}
    (halice_r : r.alice = "alice") (hnoBob : NoBobState tr)
    (hnet : ∀ x ∈ pre, ∃ msg, x = .network msg)
    (hrm : RunMatches interp r S g (runSteps pre tr) s (ev 3) v initIds) :
    BobActiveReal interp S g [⟨4, by decide⟩] none (s.next (runSteps pre tr)) := by
  set tr₃ := runSteps pre tr
  have hnoBob₃ := noBobState_of_noNew (noNewBobState_runSteps_network pre tr hnet) hnoBob
  obtain ⟨_, hparty, hfits, hpeer, hok, hexit, hvis_eq, inp, _, outs, hv_split, _, _, hout, hrf, _⟩ := hrm
  obtain ⟨hbob, peer₃, hcmd₃⟩ := ev_bob_recv 3 (by decide)
  rw [hbob] at hparty; rw [hcmd₃] at hfits
  obtain ⟨w_out, rfl, hw_accept⟩ := recv_outputs_accept hexit ⟨peer₃, hcmd₃⟩ hout
  cases s with
  | messageDecrypt me stateIdx _ _ _ =>
    simp only [Step.party?, Option.some.injEq] at hparty; subst hparty
    exact (decrypt_noPartyState_absurd hnoBob₃ hok).elim
  | messageDecryptSkipped me stateIdx _ _ _ _ =>
    simp only [Step.party?, Option.some.injEq] at hparty; subst hparty
    exact (decryptSkipped_noPartyState_absurd hnoBob₃ hok).elim
  | bobStart b a kh regA mh pqIdx spqr =>
    simp only [Step.party?, Option.some.injEq] at hparty; subst hparty
    have ha : a = "alice" := by simpa [Step.MatchesSetupPeer, halice_r] using hpeer
    subst ha
    obtain ⟨w, htr', hinp_eq, _⟩ := bobStart_accept_inv hok hv_split hvis_eq hw_accept
    obtain ⟨_, p₃, hp₃, hp₃_bk, hp₃_rk, _⟩ := ev3_preKey_fields
    rw [hinp_eq] at hrf; dsimp only [ReadsFaithfully, List.cons_append] at hrf
    obtain ⟨_, _, _, ⟨p₃'', hp₃'', hbk_eq, _⟩, p₃', hp₃', msg', hparse', _, _, _, _, hrk_eq, _⟩ := hrf
    rw [hp₃] at hp₃' hp₃''; cases hp₃'; cases hp₃''; rw [w.hparse] at hparse'; cases hparse'
    have hek_eq := hbk_eq.symm.trans hp₃_bk; have hrk4 := hrk_eq.trans hp₃_rk
    rw [htr']
    obtain ⟨tr₀, hlast⟩ := rpkR_bobStartTr_last w
    have hat_final : ((Symbolic.Swarm.CREF.bobStartTr tr₃ "bob" "alice"
        w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m).at? tr₀.length : Option TRStEntry) =
        some ⟨⟨"bob", rpkR_finalSt w⟩⟩ := by rw [hlast, at?_append_length]; rfl
    have hchild_eq := (rpkBH_trStateStoredAt_bobStartTr w hat_final).elim (fun ⟨_, h0⟩ => (hnoBob₃ _ _ h0).elim) (·.1)
    have huniq_all : ∀ i st, ((Symbolic.Swarm.CREF.bobStartTr tr₃ "bob" "alice"
        w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m).at? i : Option TRStEntry) =
        some ⟨⟨"bob", st⟩⟩ → i = tr₀.length ∧ st = rpkR_finalSt w := fun _ _ hat =>
      (rpkBH_trStateStoredAt_bobStartTr w hat).elim (fun ⟨_, h0⟩ => (hnoBob₃ _ _ h0).elim)
        fun ⟨hi, _, hst⟩ => ⟨hi.trans hchild_eq.symm, hst⟩
    refine ⟨fun i st hat => by obtain ⟨_, rfl⟩ := huniq_all i st hat; rfl,
      ⟨tr₀.length, rpkR_finalSt w, hat_final, fun j st hj hat => by obtain ⟨hj_eq, _⟩ := huniq_all j st hat; omega,
        ?_, fun _ hd => nomatch hd⟩,
      ⟨w.ek, by rw [rpkT_bobDoneBaseKeys_bobStartTr]; exact List.mem_append_right _ (List.mem_singleton_self _), hek_eq⟩⟩
    unfold rpkR_finalSt; dsimp only
    have hmap0 := congrArg (List.map (gamma interp S g))
      (setRecvChain_map_ratchetKey (bobRatchetedSt "alice" w.out.ikB w.out.ikA w.out.keys w.out.spkSk
        w.msg.ratchetKey (randTerm tr₃.length 32)).recv w.c')
    rw [List.map_map, List.map_map] at hmap0
    refine hmap0.trans ?_; unfold bobRatchetedSt bobRatchetedChain; dsimp only [List.map]
    exact congrArg (· :: []) hrk4
  | _ => cases hfits

private theorem bob_send_step_real {interp r S g recvIdxs dhsOpt initIds tr pre s e v}
    (hinv : BobActiveReal interp S g recvIdxs dhsOpt tr)
    (hnet : ∀ x ∈ pre, ∃ msg, x = .network msg)
    (hpre : s.PreCond (runSteps pre tr)) (hlok : s.LocalOk (runSteps pre tr))
    (hbob : e.party = "bob" ∧ ∃ peer, e.cmd = .send peer)
    (hrm : RunMatches interp r S g (runSteps pre tr) s e v initIds) :
    BobActiveReal interp S g recvIdxs dhsOpt (s.next (runSteps pre tr)) := by
  set tr₁ := runSteps pre tr
  have hinv₁ := noNewBobState_preserves_active_real (noNewBobState_runSteps_network pre tr hnet) hinv
  obtain ⟨_, hparty, hfits, _, hok, _⟩ := hrm
  obtain ⟨hparty_bob, _, hcmd⟩ := hbob
  rw [hparty_bob] at hparty; rw [hcmd] at hfits
  cases s with
  | messageEncryptAbort _ _ => rw [step_ok_encryptAbort_false] at hok; cases hok
  | messageEncrypt me stateIdx cl pq =>
    simp only [Step.party?, Option.some.injEq] at hparty; subst hparty
    obtain ⟨rfl, st, hst, hnext_eq⟩ := step_messageEncrypt_inv hlok hok
    obtain ⟨hinit, hrecv, hdhs⟩ := bobActiveReal_pin_state hinv₁ hst (preCond_messageEncrypt hpre)
    let pqSalt := (DY.Spqr.spqrSend st.spqr (rnd (tr₁.length + 1) cl)).2.1
    obtain ⟨hat_new, huniq⟩ := encTrGen_at_and_unique tr₁ "bob" stateIdx cl st pqSalt
    exact hnext_eq ▸ bobActiveReal_of_unique_new hinv₁ (encTrGen_le tr₁ "bob" stateIdx cl st pqSalt)
      (Nat.le_add_right tr₁.length 5) hat_new huniq hinit hrecv hdhs
  | _ => cases hfits

private theorem bob_whisper_recv_step_real {interp r S g recvIdxs dhsOpt pkIdx initIds tr pre s e v}
    (hinv : BobActiveReal interp S g recvIdxs dhsOpt tr)
    (hnet : ∀ x ∈ pre, ∃ msg, x = .network msg) (hreach_pre : (runSteps pre tr).Reachable reachability)
    (hpre : s.PreCond (runSteps pre tr)) (hbob : e.party = "bob" ∧ ∃ peer, e.cmd = .recv peer)
    (hwh : WhisperInputSpec e pkIdx) (hnotMem : pkIdx ∉ recvIdxs)
    (hrm : RunMatches interp r S g (runSteps pre tr) s e v initIds) :
    BobActiveReal interp S g ((recvIdxs ++ [pkIdx]).drop ((recvIdxs.length + 1) - 5))
      (some (randTerm (runSteps pre tr).length 32)) (s.next (runSteps pre tr)) ∧
    NetRandAt interp S g (runSteps pre tr) (s.next (runSteps pre tr)) := by
  set tr₁ := runSteps pre tr
  have hinv₁ := noNewBobState_preserves_active_real (noNewBobState_runSteps_network pre tr hnet) hinv
  obtain ⟨_, hparty, hfits, _, hok, _, hvis_eq, inp, _, _, hv_split, hbm_in, _, _, hrf, _⟩ := hrm
  obtain ⟨hparty_bob, _, hcmd⟩ := hbob
  obtain ⟨hwrap, hnpk, body, m_wire, hin_eq, htry, hm_rk, _⟩ := hwh
  rw [hparty_bob] at hparty; rw [hcmd] at hfits
  have hdec_rk : ∀ {msg : TRSignalMsg} {t : DY.Bytes},
      DY.Libsignal.TripleRatchet.parseTrSignalMsg t = some msg →
      inp = ⟨.recv, [t], .whisper, none⟩ →
      gamma interp S g msg.ratchetKey = evictedPubOfIdx pkIdx := fun hparse hinp => by
    rw [hinp, hin_eq] at hrf; dsimp only [ReadsFaithfully] at hrf
    exact ((hrf.2.2.2 _ hparse).2.2.2 m_wire htry).2.1.trans hm_rk
  cases s with
  | bobStart b _ kh _ mh _ _ =>
    exact (bobStart_whisper_absurd hok hv_split hvis_eq
      (by unfold DY.Libsignal.Composed.Refinement.inputKind at hbm_in; rwa [hcmd] at hbm_in) hnpk).elim
  | messageDecryptSkipped me stateIdx msgIdx sk pq spqr =>
    exfalso; simp only [Step.party?, Option.some.injEq] at hparty; subst hparty
    obtain ⟨st, msg, t, hst, hmsg_run, _, hparse, hinp⟩ :=
      decryptStep_unpack (.inr ⟨sk, rfl⟩) hok hv_split (hwrap ▸ hvis_eq)
    obtain ⟨_, hrecv_map, _⟩ := bobActiveReal_pin_state hinv₁ hst (preCond_messageDecryptSkipped hpre)
    have hfind := findRecvChain_none_of_not_mem_real hrecv_map (hdec_rk hparse hinp) hnotMem
    rw [not_decryptSkipped_of_find_none hst hmsg_run hfind] at hok; cases hok
  | messageDecrypt me stateIdx msgIdx pq spqr =>
    simp only [Step.party?, Option.some.injEq] at hparty; subst hparty
    have hle_next := step_le_next (.messageDecrypt "bob" stateIdx msgIdx pq spqr) tr₁
    obtain ⟨st, msg, t₀, hst, hmsg_run, _, hparse₀, hinp⟩ :=
      decryptStep_unpack (.inl rfl) hok hv_split (hwrap ▸ hvis_eq)
    obtain ⟨hinit, hrecv_map, _⟩ := bobActiveReal_pin_state hinv₁ hst (preCond_messageDecrypt hpre)
    have hrk_eq := hdec_rk hparse₀ hinp
    have hfind := findRecvChain_none_of_not_mem_real hrecv_map hrk_eq hnotMem
    obtain ⟨w, hw_msg⟩ := decrypt_ratchet_inv hok hst hmsg_run hfind
    have hrk_w : gamma interp S g w.msg.ratchetKey = evictedPubOfIdx pkIdx := hw_msg ▸ hrk_eq
    let st1 := (trDhRatchetState st w.msg.ratchetKey tr₁.length).1
    let c := (trDhRatchetState st w.msg.ratchetKey tr₁.length).2
    let tr_pre := decRatchetPreTr tr₁ "bob" st1 w.msg.ratchetKey w.key
    have htr' : (Step.messageDecrypt "bob" stateIdx msgIdx pq spqr).next tr₁ =
        decTailTr tr_pre "bob" stateIdx st1 c w.c' w.msg.ratchetKey w.seed
          w.pqSalt w.ptTerm w.spqr' w.msg.counter :=
      (step_next_decrypt "bob" stateIdx msgIdx pq spqr tr₁).trans
        (decrypt_next_ratchet_eq hst w.hmsg w.hparse w.hver (hw_msg ▸ hfind) w.hlow
          w.hcons w.hspqr w.hpqSalt w.hmac_eq w.hdec)
    refine ⟨?_, htr' ▸ netRandAt_decTailTr_ratchet hreach_pre hst w⟩
    obtain ⟨idx', hge, hat', huniq⟩ := decTailTr_at_and_unique tr₁ "bob" stateIdx st1 c w.c'
      w.msg.ratchetKey w.key w.seed w.pqSalt w.ptTerm w.spqr' w.msg.counter
    have hrecv_new : ({ st1 with recv := setRecvChain st1.recv w.c', spqr := w.spqr' } : TRState).recv.map
        (fun x => gamma interp S g x.ratchetKey) =
        ((recvIdxs ++ [pkIdx]).drop ((recvIdxs.length + 1) - 5)).map evictedPubOfIdx := by
      have hmap0 := congrArg (List.map (gamma interp S g)) (setRecvChain_map_ratchetKey st1.recv w.c')
      rw [List.map_map, List.map_map] at hmap0; refine hmap0.trans ?_
      have hlen : st.recv.length = recvIdxs.length := by simpa only [List.length_map] using congrArg List.length hrecv_map
      dsimp only [st1, trDhRatchetState, maxReceiverChains]; simp only [Function.comp_def]
      rw [List.map_drop, List.map_append, hrecv_map, hlen]; dsimp only [List.map]; rw [hrk_w]
      symm; rw [List.map_drop, List.map_append]; rfl
    rw [htr']
    exact bobActiveReal_of_unique_new hinv₁ (htr' ▸ hle_next) hge hat' huniq hinit hrecv_new
      (fun _ hd => by cases hd; rfl)
  | _ => cases hfits

private theorem pingPong_round_real {interp r S g recvIdxs dhsOpt pkIdx initIds tr ss e1 e2 e3 e4 evs vis}
    (hinv : BobActiveReal interp S g recvIdxs dhsOpt tr) (hreach : tr.Reachable reachability)
    (hwf : StepsWF ss tr)
    (hm : MatchesEventsAt interp r S g initIds tr ss (.run e1 :: .run e2 :: .run e3 :: .run e4 :: evs) vis)
    (hnr1 : ¬ RunRejected e1) (hb1 : e1.party = "bob" ∧ ∃ peer, e1.cmd = .send peer)
    (hnr2 : ¬ RunRejected e2) (ha2 : e2.party = "alice")
    (hnr3 : ¬ RunRejected e3) (ha3 : e3.party = "alice")
    (hnr4 : ¬ RunRejected e4) (hb4 : e4.party = "bob" ∧ ∃ peer, e4.cmd = .recv peer)
    (hwh : WhisperInputSpec e4 pkIdx) (hnotMem : pkIdx ∉ recvIdxs) :
    ∃ (T : ExecTrace) (initIds' : Option BundlePreKeyIds) (tr' : ExecTrace)
      (ss' : List Step) (vs : List VisEntry),
      BobActiveReal interp S g ((recvIdxs ++ [pkIdx]).drop ((recvIdxs.length + 1) - 5))
        (some (randTerm T.length 32)) tr' ∧
      NetRandAt interp S g T tr' ∧ tr'.Reachable reachability ∧ StepsWF ss' tr' ∧
      runSteps ss tr = runSteps ss' tr' ∧ MatchesEventsAt interp r S g initIds' tr' ss' evs vs := by
  obtain ⟨pre1, s1, ss1, _, _, hnet1, _, _, hpre1, hlok1, hreach1, hwf1, hrun1, hrm1, hm1⟩ :=
    peel_with_lok hnr1 hreach hwf hm
  have hinv1 := bob_send_step_real hinv hnet1 hpre1 hlok1 hb1 hrm1
  obtain ⟨pre2, s2, ss2, _, _, hnet2, _, _, _, _, hreach2, hwf2, hrun2, hrm2, hm2⟩ :=
    peel_with_lok hnr2 hreach1 hwf1 hm1
  have hinv2 := alice_step_active_real hinv1 hnet2 ha2 hrm2
  obtain ⟨pre3, s3, ss3, _, _, hnet3, _, _, _, _, hreach3, hwf3, hrun3, hrm3, hm3⟩ :=
    peel_with_lok hnr3 hreach2 hwf2 hm2
  have hinv3 := alice_step_active_real hinv2 hnet3 ha3 hrm3
  obtain ⟨pre4, s4, ss4, _, vs4, hnet4, _, hreach_pre4, hpre4, _, hreach4, hwf4, hrun4, hrm4, hm4⟩ :=
    peel_with_lok hnr4 hreach3 hwf3 hm3
  obtain ⟨hinv4, hnet_rand4⟩ :=
    bob_whisper_recv_step_real hinv3 hnet4 hreach_pre4 hpre4 hb4 hwh hnotMem hrm4
  exact ⟨runSteps pre4 (s3.next (runSteps pre3 _)), _, _, ss4, vs4,
    hinv4, hnet_rand4, hreach4, hwf4, hrun1.trans (hrun2.trans (hrun3.trans hrun4)), hm4⟩

theorem prefix_24_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {vis : List VisEntry} {evs_rest : List CliEvent}
    (halice_r : r.alice = "alice") (hreach0 : (setupTrace r).Reachable reachability)
    (hwf0 : StepsWF ss (setupTrace r))
    (hm0 : MatchesEventsAt interp r S g none (setupTrace r) ss
      ([ .run (ev 0), .run (ev 1), .run (ev 2), .run (ev 3), .run (ev 4),
         .run (ev 5), .run (ev 6), .run (ev 7), .run (ev 8), .run (ev 9),
         .run (ev 10), .run (ev 11), .run (ev 12), .run (ev 13), .run (ev 14),
         .run (ev 15), .run (ev 16), .run (ev 17), .run (ev 18), .run (ev 19),
         .run (ev 20), .run (ev 21), .run (ev 22), .run (ev 23) ] ++ evs_rest) vis) :
    ∃ (T : ExecTrace) (initIds₂₄ : Option BundlePreKeyIds) (tr₂₃_post : ExecTrace)
      (ss₂₄ : List Step) (vs₂₄ : List VisEntry),
      BobActiveReal interp S g
        [⟨6, by decide⟩, ⟨8, by decide⟩, ⟨10, by decide⟩, ⟨12, by decide⟩, ⟨14, by decide⟩]
        (some (randTerm T.length 32)) tr₂₃_post ∧
      NetRandAt interp S g T tr₂₃_post ∧ tr₂₃_post.Reachable reachability ∧
      StepsWF ss₂₄ tr₂₃_post ∧ runSteps ss (setupTrace r) = runSteps ss₂₄ tr₂₃_post ∧
      MatchesEventsAt interp r S g initIds₂₄ tr₂₃_post ss₂₄ evs_rest vs₂₄ := by
  dsimp only [List.cons_append, List.nil_append] at hm0
  obtain ⟨_, _, _, _, _, hnet0, _, _, _, _, hreach1, hwf1, hrun0, hrm0, hm1⟩ :=
    peel_with_lok (ev_not_rejected 0 (by decide)) hreach0 hwf0 hm0
  have hnoBob1 := alice_step_noBobState_real (noBobState_setupTrace r) hnet0 (ev_alice 0 (by decide)) hrm0
  obtain ⟨_, _, _, _, _, hnet1, _, _, _, _, hreach2, hwf2, hrun1, hrm1, hm2⟩ :=
    peel_with_lok (ev_not_rejected 1 (by decide)) hreach1 hwf1 hm1
  have hnoBob2 := alice_step_noBobState_real hnoBob1 hnet1 (ev_alice 1 (by decide)) hrm1
  obtain ⟨_, _, _, _, _, hnet2, _, _, _, _, hreach3, hwf3, hrun2, hrm2, hm3⟩ :=
    peel_with_lok (ev_not_rejected 2 (by decide)) hreach2 hwf2 hm2
  have hnoBob3 := alice_step_noBobState_real hnoBob2 hnet2 (ev_alice 2 (by decide)) hrm2
  obtain ⟨_, _, _, _, _, hnet3, _, _, _, _, hreach4, hwf4, hrun3, hrm3, hm4⟩ :=
    peel_with_lok (ev_not_rejected 3 (by decide)) hreach3 hwf3 hm3
  have hinv3 := bob_call3_step_real halice_r hnoBob3 hnet3 hrm3
  obtain ⟨_, _, tr7, ss7, _, hinv7', _, hreach7, hwf7, hrun7, hm7⟩ :=
    pingPong_round_real hinv3 hreach4 hwf4 hm4
      (ev_not_rejected 4 (by decide)) (ev_bob_send 4 (by decide))
      (ev_not_rejected 5 (by decide)) (ev_alice 5 (by decide))
      (ev_not_rejected 6 (by decide)) (ev_alice 6 (by decide))
      (ev_not_rejected 7 (by decide)) (ev_bob_recv 7 (by decide)) ev7_whisper (by decide)
  obtain ⟨_, _, tr11, ss11, _, hinv11', _, hreach11, hwf11, hrun11, hm11⟩ :=
    pingPong_round_real (bobActiveReal_forget_dhs hinv7') hreach7 hwf7 hm7
      (ev_not_rejected 8 (by decide)) (ev_bob_send 8 (by decide))
      (ev_not_rejected 9 (by decide)) (ev_alice 9 (by decide))
      (ev_not_rejected 10 (by decide)) (ev_alice 10 (by decide))
      (ev_not_rejected 11 (by decide)) (ev_bob_recv 11 (by decide)) ev11_whisper (by decide)
  obtain ⟨_, _, tr15, ss15, _, hinv15', _, hreach15, hwf15, hrun15, hm15⟩ :=
    pingPong_round_real (bobActiveReal_forget_dhs hinv11') hreach11 hwf11 hm11
      (ev_not_rejected 12 (by decide)) (ev_bob_send 12 (by decide))
      (ev_not_rejected 13 (by decide)) (ev_alice 13 (by decide))
      (ev_not_rejected 14 (by decide)) (ev_alice 14 (by decide))
      (ev_not_rejected 15 (by decide)) (ev_bob_recv 15 (by decide)) ev15_whisper (by decide)
  obtain ⟨_, _, tr19, ss19, _, hinv19', _, hreach19, hwf19, hrun19, hm19⟩ :=
    pingPong_round_real (bobActiveReal_forget_dhs hinv15') hreach15 hwf15 hm15
      (ev_not_rejected 16 (by decide)) (ev_bob_send 16 (by decide))
      (ev_not_rejected 17 (by decide)) (ev_alice 17 (by decide))
      (ev_not_rejected 18 (by decide)) (ev_alice 18 (by decide))
      (ev_not_rejected 19 (by decide)) (ev_bob_recv 19 (by decide)) ev19_whisper (by decide)
  obtain ⟨T23, initIds24, tr23, ss24, vs24, hinv23, hnet23, hreach23, hwf23, hrun23, hm23⟩ :=
    pingPong_round_real (bobActiveReal_forget_dhs hinv19') hreach19 hwf19 hm19
      (ev_not_rejected 20 (by decide)) (ev_bob_send 20 (by decide))
      (ev_not_rejected 21 (by decide)) (ev_alice 21 (by decide))
      (ev_not_rejected 22 (by decide)) (ev_alice 22 (by decide))
      (ev_not_rejected 23 (by decide)) (ev_bob_recv 23 (by decide)) ev23_whisper (by decide)
  exact ⟨T23, initIds24, tr23, ss24, vs24, hinv23, hnet23, hreach23, hwf23,
    hrun0.trans (hrun1.trans (hrun2.trans (hrun3.trans
      (hrun7.trans (hrun11.trans (hrun15.trans (hrun19.trans hrun23))))))), hm23⟩

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeRealStep
