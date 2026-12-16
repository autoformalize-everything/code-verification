/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticKeepOpk.RecvNoCollision.CleanPrefixC
public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptTie -- proof-setup: allow-public-import
import BugInjection.Proofs.Spec.Common443.CompRPreKeyWire
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.BobStartRun
import Symbolic.Proofs.Swarm.UA.XlateSteps
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Basic

/-!
# Clean-Prefix Extraction & `¬ KnownBaseKeyOn` (`CleanPrefix.lean`)

Exports the clean-prefix theorems for `RecvNoCollision` and `PtNoCollision`:
1. `BksEq`, `bksEq_t4Opk`, `bksEq_bob_call2`, and `not_knownBaseKeyOn_5`
2. `t4Opk_alice_role`, `extract_clean_2`, and `extract_clean_5`
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanPrefix

open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (Bytes Participant Traceful ExecTrace ExecTraceTypes TraceEntryHas)
open DY.Libsignal.HwEvents (RunEvent)
open DY.Libsignal.PQXDH (BobKeyHandles PreKeyMsgHandles)
open DY.Libsignal.TripleRatchet
  (TRState TREvent logMessageKeyAndStore messageEncrypt messageEncryptAbort)
open DY.Libsignal.Composed (ComposedEvent aliceStart)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup OpaqueSymbolSemantics Ghost GhostWF GhostAndSemMatchSetup Step VisEntry
   BundlePreKeyIds Move nextBundleIds
   gamma ecKey pubBytes secretBytes preKeyWire received receivedPlaintext bobOpkPk bobVis
   exposures stepView bobDoneBaseKeys setupTrace runTrace runSteps
   RunMatches OutputsMatch BytesMatchEntry PreKeyRecvOpkMatches KnownBaseKeyOn
   Explains runWrapped preKeyRepresentationsOn)
open Symbolic.BugInjection (cliCompShape)
open Symbolic.Swarm.COMPOSED
open Symbolic.Swarm.COMPOSED.CompTrace
  (PQXDHEntry TRStEntry RndE NetE TRStE TREvE CEvE)
open Symbolic.Swarm.CREF
  (BobStartOk bobOpkPk_eq bobStartTr rpkT_bobStart_inv rpkT_bobDoneBaseKeys_append_other
   rpkT_bobDoneBaseKeys_append_pq rpkT_bobDoneBaseKeys_bobStartTr rpkT_getMessageSentAt_of_at?)
open Symbolic.Swarm.CREF.TR (Runs)
open Symbolic.Proofs.Swarm.UA.XlateSteps (stepIn_next)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (storeLocalState_tr_snd_eq logEvent_snd_eq)
open Symbolic.Proofs.Tests.Shared.Composed.Runs
  (registerIdentityTr genSignedPrekeyTr genPQPrekeyTr genOneTimePrekeyTr)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession
  (oOpk dhsAOpk stA0Opk t4Opk t7Opk t4Opk_length t7Opk_length)
open Symbolic.BugInjection.Proofs.Common443.CompRPreKeyWire (parsePreKeyWire_preKeyWire_inv)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RealSetup (keepOpkCompFitsRealPinned)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.RealTableBridge (RealSpqrMatch)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.WitnessParse
  (trace0 ev ev0_cmd_and_exit ev3_cmd_and_exit ev3_in_eq_ev0 ev0_bundle_base
   nextBundleIds_ev1 nextBundleIds_ev2
   ev0KyberEnt ev0_coins_base ev3KyberEnt ev3_coins_base
   ev1_facts ev2_facts ev4_facts ev1_to_ev2 ev4_to_ev5
   ev2In_eq ev5In_eq p2 p5 parse_ev2 parse_ev5 p2_ne_p5_baseKey)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanTrace
  (ValidCoinLens t4_entry_facts setupTrace_eq_t4Opk ssClean
   m0Clean o2Clean dhsA2Clean stA2_0Clean m1Clean cleanPreKeyRep)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanVis (visClean)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanGhost
  (r_facts_of_fit gClean gClean_sigma_26 gClean_sigma_27 gClean_sigma_28
   gClean_sigma_35 gClean_sigma_36 gClean_sigma_52 gClean_sigma_53 gClean_sigma_54
   gClean_sigma_61 gClean_sigma_62)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PeelAgreeKit (runSteps_append PeeledCall)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanPrefixB
  (trace0_take_eq_evsRange peel_evsRange clsOfCalls validCoinLens_clsOfCalls stepCoinLen
   PkiUnchanged HSSidBound pkiUnchanged_t4Opk hsSidBound_t4Opk)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanPrefixC
  (alice_init_agree alice_send_agree bob_call2_preserve
   explains_ssClean_2 explains_ssClean_5)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.MemoCheck
  (cleanPreKeyRep_2_mem cleanPreKeyRep_5_mem)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon

attribute [local irreducible] WitnessParse.ev

/-! ## 1. `bobDoneBaseKeys` Tracking & `not_knownBaseKeyOn_5` -/

@[expose] public def BksEq (L : List Bytes) (tr : ExecTrace) : Prop :=
  bobDoneBaseKeys tr = L

private theorem bksEq_append_non {E : Type} [ExecTraceTypes.Has E] {L : List Bytes}
    {tr : ExecTrace} (h : BksEq L tr) (e : E)
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) : Option PQXDHEntry) = none) :
    BksEq L (tr.append e) :=
  (rpkT_bobDoneBaseKeys_append_other tr e hnone).trans h

public theorem bksEq_t4Opk : BksEq [] t4Opk := by
  obtain ⟨ht1, ht2, ht3, ht4, _⟩ := t4_entry_facts
  unfold BksEq; dsimp only [t4Opk, genOneTimePrekeyTr]
  repeat (first | rw [rpkT_bobDoneBaseKeys_append_other _ _ rfl]
                | rw [rpkT_bobDoneBaseKeys_append_pq, List.append_nil]
                | (rw [ht4]; dsimp only [genPQPrekeyTr])
                | (rw [ht3]; dsimp only [genSignedPrekeyTr])
                | (rw [ht2]; dsimp only [registerIdentityTr])
                | (rw [ht1]; dsimp only [registerIdentityTr]))
  unfold bobDoneBaseKeys; rw [DY.Trace.length_eq_1]; rfl

public theorem bksEq_runSteps_network {L : List Bytes} :
    ∀ (pre : List Step) {tr : ExecTrace},
      (∀ x ∈ pre, ∃ msg, x = .network msg) → BksEq L tr → BksEq L (runSteps pre tr) :=
  PeelAgreeKit.runSteps_network_preserves fun m _ h => bksEq_append_non h (NetE m) rfl

public theorem bksEq_alice_step {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {L : List Bytes} {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {c : PeeledCall}
    {e : RunEvent} (h : BksEq L tr) (hnet : ∀ x ∈ c.pre, ∃ msg, x = .network msg)
    (hcmd : (∃ peer bp, e.cmd = .init peer bp) ∨ (∃ peer, e.cmd = .send peer))
    (hrm : RunMatches interp r S g (runSteps c.pre tr) c.s e c.v initIds) :
    BksEq L (c.s.next (runSteps c.pre tr)) := by
  set tr₁ := runSteps c.pre tr; have h₁ := bksEq_runSteps_network c.pre hnet h
  have hRnd : ∀ n, CompTrace.Preserves (BksEq L) (DY.Random.genRand n : Traceful Bytes) :=
    fun n t ht => (Runs.genRand t n).2.symm ▸ bksEq_append_non ht (RndE n) rfl
  have hNet : ∀ m, CompTrace.Preserves (BksEq L) (DY.Network.sendMessage m) :=
    fun m t ht => (Runs.sendMessage t m).2.symm ▸ bksEq_append_non ht (NetE m) rfl
  have hTr : ∀ ev0 : TREvent, CompTrace.Preserves (BksEq L) (DY.ProtocolEvent.logEvent ev0) :=
    fun ev0 t ht => by rw [logEvent_snd_eq]; exact bksEq_append_non ht (TREvE ev0) rfl
  have hC : ∀ ev0 : ComposedEvent, CompTrace.Preserves (BksEq L) (DY.ProtocolEvent.logEvent ev0) :=
    fun ev0 t ht => by rw [logEvent_snd_eq]; exact bksEq_append_non ht (CEvE ev0) rfl
  have hSt : ∀ me (st : TRState), CompTrace.Preserves (BksEq L) (DY.PersistentLocalState.storeLocalState me st) :=
    fun me st t ht => by rw [storeLocalState_tr_snd_eq]; exact bksEq_append_non ht (TRStE me st) rfl
  have hfits := hrm.2.2.1
  rcases hcmd with ⟨_, _, hc⟩ | ⟨_, hc⟩
  · rw [hc] at hfits; cases hs : c.s <;> rw [hs] at hfits <;> try cases hfits
    rename_i a b idIdx regB bh
    dsimp only [Step.next, Step.toInput]; erw [stepIn_next]; dsimp only [aliceStart.reachability]; unfold aliceStart
    refine CompTrace.bind_aliceHandshake_at a b idIdx regB bh tr₁ h₁ (bksEq_append_non h₁ (RndE 32) rfl) ?_
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    have h2 := bksEq_append_non (bksEq_append_non h₁ (RndE 32) rfl) (RndE 32) rfl
    exact (CompTrace.Preserves.bind (hRnd 32) fun _ =>
      CompTrace.Preserves.bind (hNet _) fun _ => CompTrace.Preserves.bind (hNet _) fun _ =>
      CompTrace.Preserves.bind CompTrace.Preserves.traceLength fun _ =>
      CompTrace.Preserves.bind (fun t ht => by
        rw [(Runs.logEvent t _).2]; unfold BksEq at ht ⊢
        rw [rpkT_bobDoneBaseKeys_append_pq, ht, List.append_nil]) fun _ =>
      CompTrace.Preserves.bind (hTr _) fun _ => CompTrace.Preserves.bind (hC _) fun _ => hSt a _) _ h2
  · rw [hc] at hfits; cases hs : c.s <;> rw [hs] at hfits <;> try cases hfits
    · rename_i me stH cl pq
      dsimp only [Step.next, Step.toInput]; erw [stepIn_next]
      exact (show CompTrace.Preserves (BksEq L) (messageEncrypt me stH cl pq) by
        unfold messageEncrypt logMessageKeyAndStore
        exact CompTrace.Preserves.bind (CompTrace.Preserves.getLocalState_tr me stH) fun _ =>
          CompTrace.Preserves.bind (CompTrace.Preserves.guardP _) fun _ =>
          CompTrace.Preserves.bind (hRnd 32) fun _ => CompTrace.Preserves.bind (hRnd cl) fun _ =>
          CompTrace.Preserves.bind (hNet _) fun _ => CompTrace.Preserves.bind (CompTrace.Preserves.receiveMessage pq) fun _ =>
          CompTrace.Preserves.bind (hTr _) fun _ =>
          CompTrace.Preserves.bind (CompTrace.Preserves.bind (hTr _) fun _ => hSt me _) fun _ => hNet _) tr₁ h₁
    · rename_i me stH
      dsimp only [Step.next, Step.toInput]; erw [stepIn_next]
      exact (show CompTrace.Preserves (BksEq L) (messageEncryptAbort me stH) by
        unfold messageEncryptAbort
        exact CompTrace.Preserves.bind (CompTrace.Preserves.getLocalState_tr me stH) fun _ =>
          CompTrace.Preserves.bind (hRnd 32) fun _ => CompTrace.Preserves.failure) tr₁ h₁

public theorem bksEq_bob_call2 {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {c : PeeledCall}
    (hnil : BksEq [] tr) (hnet : ∀ x ∈ c.pre, ∃ msg, x = .network msg)
    (hrm : RunMatches interp r S g (runSteps c.pre tr) c.s (ev 2) c.v initIds) :
    ∃ (ek₂ : Bytes) (a : Participant) (kh : BobKeyHandles) (regA : Nat)
      (mh : PreKeyMsgHandles) (pqIdx : Nat) (spqr : UInt32)
      (w : BobStartOk (runSteps c.pre tr) "bob" a kh regA mh pqIdx spqr),
      ecKey (gamma interp S g ek₂) = p2.baseKey.take 33 ∧
      BksEq [ek₂] (c.s.next (runSteps c.pre tr)) ∧
      c.s.next (runSteps c.pre tr) =
        bobStartTr (runSteps c.pre tr) "bob" a w.out w.msg w.c' w.spqr'
          w.key w.seed w.pqSalt w.m := by
  set tr₁ := runSteps c.pre tr
  have hnil₁ := bksEq_runSteps_network c.pre hnet hnil
  obtain ⟨hp_bob, hcmd2, _, _⟩ := ev2_facts
  obtain ⟨_, hparty, hfits, _, hok, hexit, hvis_eq, inp, _, _, hv_split, hbm_in, _, hout, _, hpf⟩ := hrm
  have hnot_known : ¬ ∃ ek ∈ bobDoneBaseKeys tr₁, ecKey (gamma interp S g ek) = p2.baseKey.take 33 := by
    rw [hnil₁]; rintro ⟨_, ⟨⟩, _⟩
  have hpath := hpf p2 parse_ev2; rw [hcmd2] at hfits
  cases hs : c.s <;> rw [hs] at hfits hparty hok hvis_eq hpath <;> try cases hfits
  case messageDecrypt => exact False.elim (hnot_known hpath)
  case messageDecryptSkipped => exact False.elim (hnot_known hpath)
  case bobStart b a kh regA mh pqIdx spqr =>
    rw [hp_bob] at hparty; rcases Option.some.inj hparty with rfl
    obtain ⟨w_out, rfl, hw_accept⟩ := EncMsgRepKit.recv_outputs_accept hexit ⟨_, hcmd2⟩ hout
    obtain ⟨w, htr', hinp_eq, _⟩ := PeelAgreeKit.bobStart_accept_inv hok hv_split hvis_eq hw_accept
    rw [bobOpkPk_eq tr₁ "bob" kh w.opk w.hopk] at hinp_eq
    have hbm_opk : PreKeyRecvOpkMatches interp r S g (ev 2).input
        ([w.ek, w.ct, w.raw] ++ (w.opk.map DY.DiffieHellman.dhPk).toList) := by
      unfold BytesMatchEntry at hbm_in; rw [hinp_eq] at hbm_in; exact hbm_in.2
    have hprm : DY.Libsignal.Composed.Refinement.PreKeyRecvMatches interp r S g (ev 2).input [w.ek, w.ct, w.raw] := by
      rcases hw : w.opk with _ | o <;> (rw [hw] at hbm_opk; exact hbm_opk.1)
    obtain ⟨p', hp', hbk_eq, _⟩ := hprm; rw [parse_ev2] at hp'; cases hp'
    exact ⟨w.ek, a, kh, regA, mh, pqIdx, spqr, w, hbk_eq.symm,
      by unfold BksEq at hnil₁ ⊢; rw [htr', rpkT_bobDoneBaseKeys_bobStartTr, hnil₁]; rfl, htr'⟩

public theorem not_knownBaseKeyOn_5 {iw : cliCompShape.Interp}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {vis : List VisEntry}
    (hfit : keepOpkCompFitsRealPinned iw r)
    (hex : Explains iw.1 r S g ss vis (trace0.take 5)) :
    ¬ KnownBaseKeyOn iw.1 S g (runTrace r ss) p5 := by
  have hf := r_facts_of_fit hfit; obtain ⟨_, _, hwf_run, hme⟩ := hex
  rw [trace0_take_eq_evsRange (by decide)] at hme
  obtain ⟨cs, hlen, hpv⟩ := peel_evsRange 5 0 (by decide) hwf_run.2.2.1 hme (fun _ hw => hw)
  rcases hpv with _ | ⟨hnet0, _, _, hrm0, _, hpv1⟩; · cases hlen
  rcases hpv1 with _ | ⟨hnet1, _, _, hrm1, _, hpv2⟩; · simp at hlen
  rcases hpv2 with _ | ⟨hnet2, _, _, hrm2, _, hpv3⟩; · simp at hlen
  rcases hpv3 with _ | ⟨hnet3, _, _, hrm3, _, hpv4⟩; · simp at hlen
  rcases hpv4 with _ | ⟨hnet4, _, _, hrm4, _, hpv5⟩; · simp at hlen
  rcases hpv5 with hnet_tail | _; swap; · simp at hlen
  have hbks0 : BksEq [] (setupTrace r) := (setupTrace_eq_t4Opk hf.alice_eq hf.bob_eq hf.withOpk_eq) ▸ bksEq_t4Opk
  have hbks1 := bksEq_alice_step hbks0 hnet0 (Or.inl ⟨_, _, ev0_cmd_and_exit.2.1⟩) hrm0
  have hbks2 := bksEq_alice_step hbks1 hnet1 (Or.inr ⟨_, ev1_facts.2.1⟩) hrm1
  obtain ⟨ek₂, _, _, _, _, _, _, _, hek₂, hbks3, _⟩ := bksEq_bob_call2 hbks2 hnet2 hrm2
  have hbks4 := bksEq_alice_step hbks3 hnet3 (Or.inl ⟨_, _, ev3_cmd_and_exit.2.1⟩) hrm3
  have hbks5 := bksEq_alice_step hbks4 hnet4 (Or.inr ⟨_, ev4_facts.2.1⟩) hrm4
  have hbks_end := bksEq_runSteps_network _ hnet_tail hbks5
  rintro ⟨ek, hek_mem, hbk5⟩
  unfold runTrace at hek_mem; simp only [runSteps_append, runSteps] at hek_mem
  rw [hbks_end] at hek_mem; rcases List.mem_singleton.mp hek_mem with rfl
  exact p2_ne_p5_baseKey (hek₂.symm.trans hbk5.symm)

/-! ## 2. Clean-Prefix Extraction (`extract_clean_2` and `extract_clean_5`) -/

public theorem t4Opk_alice_role :
    ∀ i st, (t4Opk.at? i : Option TRStEntry) = some ⟨⟨"alice", st⟩⟩ → st.initiator = true :=
  fun _ _ hat => False.elim (PeelAgreeKit.t4Opk_no_entry
    (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ => rfl) hat)

private theorem peel_calls01 {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {visAll : List VisEntry}
    {c0 c1 : PeeledCall} {cls : Nat → Nat}
    (hfit : keepOpkCompFitsRealPinned iw r) (hCompat : GhostAndSemMatchSetup iw.1 r S g)
    (hgwf : GhostWF g visAll) (hcl0 : cls 0 = stepCoinLen c1.s)
    (hnet0 : ∀ x ∈ c0.pre, ∃ msg, x = .network msg)
    (hrm0 : RunMatches iw.1 r S g (runSteps c0.pre (setupTrace r)) c0.s (ev 0) c0.v none)
    (hsub0 : ∀ w ∈ c0.v, w ∈ visAll)
    (hnet1 : ∀ x ∈ c1.pre, ∃ msg, x = .network msg)
    (hpre1 : c1.s.PreCond (runSteps c1.pre (c0.s.next (runSteps c0.pre (setupTrace r)))))
    (hlok1 : c1.s.LocalOk (runSteps c1.pre (c0.s.next (runSteps c0.pre (setupTrace r)))))
    (hrm1 : RunMatches iw.1 r S g (runSteps c1.pre (c0.s.next (runSteps c0.pre (setupTrace r))))
      c1.s (ev 1) c1.v (nextBundleIds none (ev 0)))
    (hsub1 : ∀ w ∈ c1.v, w ∈ visAll) :
    let tr₂ := c1.s.next (runSteps c1.pre (c0.s.next (runSteps c0.pre (setupTrace r))))
    PkiUnchanged tr₂ ∧ HSSidBound tr₂ ∧
    (∀ i st, (tr₂.at? i : Option TRStEntry) = some ⟨⟨"alice", st⟩⟩ → st.initiator = true) ∧
    nextBundleIds none (ev 0) = some (some 3#32, 7#32, 9#32) ∧
    (ev 1).exit = some (0, preKeyWire (some 3#32) 7#32 9#32 r.regIdA
      (ecKey (pubBytes iw.1 (secretBytes r 0)))
      (gamma iw.1 S (gClean r cls) oOpk.ek) (gamma iw.1 S (gClean r cls) oOpk.ct)
      (gamma iw.1 S (gClean r cls) (m0Clean cls))) ∧
    gamma iw.1 S (gClean r cls) (m0Clean cls) = p2.message := by
  have hf := r_facts_of_fit hfit
  have htr0 := setupTrace_eq_t4Opk hf.alice_eq hf.bob_eq hf.withOpk_eq
  obtain ⟨ek0, ct0, hek0, hct0, hpki1, hSid1, hAct1, hids1, _⟩ :=
    alice_init_agree cls (callIdx := 0) (trClean := t4Opk) (dhsClean := dhsAOpk)
      (kyberEnt := ev0KyberEnt) hfit hCompat hgwf
      (htr0 ▸ pkiUnchanged_t4Opk) (htr0 ▸ hsSidBound_t4Opk) (htr0 ▸ t4Opk_alice_role)
      ⟨ev0_cmd_and_exit.1, ev0_cmd_and_exit.2.1, ev0_cmd_and_exit.2.2.1⟩
      rfl ev0_bundle_base.2.2.1 ⟨ev0_coins_base.1, ev0_coins_base.2.1, ev0_coins_base.2.2.2⟩
      (by rw [t4Opk_length]; exact gClean_sigma_26 r cls 32)
      (by rw [t4Opk_length]; exact gClean_sigma_27 r cls 32)
      (by rw [t4Opk_length])
      (by rw [t4Opk_length]; exact gClean_sigma_28 r cls 32) hnet0 hrm0 hsub0
  rw [hids1] at hrm1
  obtain ⟨hpki2, hSid2, hrole2, hev1_out, _⟩ :=
    alice_send_agree cls (oClean := oOpk) (stClean := stA0Opk) (sIdx := 0) (tsPt := 35) (tsCoins := 36)
      hgwf hpki1 hSid1 hek0 hct0 hAct1 ⟨ev1_facts.1, ⟨_, ev1_facts.2.1⟩, ev1_facts.2.2.2.2⟩
      hcl0 (gClean_sigma_35 r cls 32) (gClean_sigma_36 r cls) hnet1 hpre1 hlok1 hrm1 hsub1
  have hm0 := (parsePreKeyWire_preKeyWire_inv
    (Prod.mk.inj (Option.some.inj (ev1_to_ev2.symm.trans hev1_out))).2
    (by rw [ev2In_eq]; decide +kernel) parse_ev2).2.2.2.symm
  exact ⟨hpki2, hSid2, hrole2, hids1, hev1_out, hm0⟩

public theorem extract_clean_2 {iw : cliCompShape.Interp}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {vis : List VisEntry}
    (hfit : keepOpkCompFitsRealPinned iw r) (hSpqr : RealSpqrMatch S)
    (hex : Explains iw.1 r S g ss vis (trace0.take 2)) :
    ∃ cls : Nat → Nat,
      ValidCoinLens cls ∧
      Explains iw.1 r S (gClean r cls) (ssClean cls 2) (visClean r cls 2) (trace0.take 2) ∧
      cleanPreKeyRep cls 2 ∈
        preKeyRepresentationsOn iw.1 r S (gClean r cls) (runTrace r (ssClean cls 2))
          (WitnessParse.ev 2).input ∧
      gamma iw.1 S (gClean r cls) (m0Clean cls) = p2.message := by
  obtain ⟨hCompat, hgwf, hwf_run, hme⟩ := hex
  rw [trace0_take_eq_evsRange (by decide)] at hme
  obtain ⟨cs, hlen, hpv⟩ := peel_evsRange 2 0 (by decide) hwf_run.2.2.1 hme (fun _ hw => hw)
  have hv := validCoinLens_clsOfCalls hpv; set cls := clsOfCalls cs
  rcases hpv with _ | ⟨hnet0, _, _, hrm0, hsub0, hpv1⟩; · cases hlen
  rcases hpv1 with _ | ⟨hnet1, hpre1, hlok1, hrm1, hsub1, hpv2⟩; · simp at hlen
  rcases hpv2 with _ | _; swap; · simp at hlen
  obtain ⟨_, _, _, _, hev1_out, hm0⟩ :=
    peel_calls01 (cls := cls) hfit hCompat hgwf rfl hnet0 hrm0 hsub0 hnet1 hpre1 hlok1 hrm1 hsub1
  have hexClean2 := explains_ssClean_2 hfit hv hCompat hev1_out
  exact ⟨cls, hv, hexClean2, cleanPreKeyRep_2_mem hfit hSpqr hv hexClean2, hm0⟩

public theorem extract_clean_5 {iw : cliCompShape.Interp}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {vis : List VisEntry}
    (hfit : keepOpkCompFitsRealPinned iw r) (hSpqr : RealSpqrMatch S)
    (hex : Explains iw.1 r S g ss vis (trace0.take 5)) :
    ∃ cls : Nat → Nat,
      ValidCoinLens cls ∧
      Explains iw.1 r S (gClean r cls) (ssClean cls 5) (visClean r cls 5) (trace0.take 5) ∧
      cleanPreKeyRep cls 5 ∈
        preKeyRepresentationsOn iw.1 r S (gClean r cls) (runTrace r (ssClean cls 5))
          (WitnessParse.ev 5).input ∧
      gamma iw.1 S (gClean r cls) (m0Clean cls) = p2.message ∧
      gamma iw.1 S (gClean r cls) (m1Clean cls) = p5.message := by
  obtain ⟨hCompat, hgwf, hwf_run, hme⟩ := hex
  rw [trace0_take_eq_evsRange (by decide)] at hme
  obtain ⟨cs, hlen, hpv⟩ := peel_evsRange 5 0 (by decide) hwf_run.2.2.1 hme (fun _ hw => hw)
  have hv := validCoinLens_clsOfCalls hpv; set cls := clsOfCalls cs
  rcases hpv with _ | ⟨hnet0, _, _, hrm0, hsub0, hpv1⟩; · cases hlen
  rcases hpv1 with _ | ⟨hnet1, hpre1, hlok1, hrm1, hsub1, hpv2⟩; · simp at hlen
  rcases hpv2 with _ | ⟨hnet2, _, _, hrm2, _, hpv3⟩; · simp at hlen
  rcases hpv3 with _ | ⟨hnet3, _, _, hrm3, hsub3, hpv4⟩; · simp at hlen
  rcases hpv4 with _ | ⟨hnet4, hpre4, hlok4, hrm4, hsub4, hpv5⟩; · simp at hlen
  rcases hpv5 with _ | _; swap; · simp at hlen
  obtain ⟨hpki2, hSid2, hrole2, hids1, hev1_out, hm0⟩ :=
    peel_calls01 (cls := cls) hfit hCompat hgwf rfl hnet0 hrm0 hsub0 hnet1 hpre1 hlok1 hrm1 hsub1
  rw [hids1] at hrm2 hrm3 hrm4
  obtain ⟨hpki3, hSid3, hrole3⟩ := bob_call2_preserve hpki2 hSid2 hrole2 hnet2 hrm2
  rw [nextBundleIds_ev1, nextBundleIds_ev2] at hrm3 hrm4
  obtain ⟨ek3, ct3, hek3, hct3, hpki4, hSid4, hAct4, hids4, _⟩ :=
    alice_init_agree cls (callIdx := 3) (trClean := t7Opk) (dhsClean := dhsA2Clean)
      (kyberEnt := ev3KyberEnt) hfit hCompat hgwf hpki3 hSid3 hrole3
      ⟨ev3_cmd_and_exit.1, ev3_cmd_and_exit.2.1, ev3_cmd_and_exit.2.2.1⟩
      ev3_in_eq_ev0 ev0_bundle_base.2.2.2.1 ⟨ev3_coins_base.1, ev3_coins_base.2.1, ev3_coins_base.2.2⟩
      (by rw [t7Opk_length]; exact gClean_sigma_52 r cls 32)
      (by rw [t7Opk_length]; exact gClean_sigma_53 r cls 32)
      (by rw [t7Opk_length]; rfl)
      (by rw [t7Opk_length]; exact gClean_sigma_54 r cls 32) hnet3 hrm3 hsub3
  rw [hids4] at hrm4
  obtain ⟨_, _, _, hev4_out, _⟩ :=
    alice_send_agree cls (oClean := o2Clean) (stClean := stA2_0Clean) (sIdx := 1) (tsPt := 61) (tsCoins := 62)
      hgwf hpki4 hSid4 hek3 hct3 hAct4 ⟨ev4_facts.1, ⟨_, ev4_facts.2.1⟩, ev4_facts.2.2.2.2⟩
      rfl (gClean_sigma_61 r cls 32) (gClean_sigma_62 r cls) hnet4 hpre4 hlok4 hrm4 hsub4
  have hexClean5 := explains_ssClean_5 hfit hSpqr hv hCompat hev1_out hev4_out
  have hm1 := (parsePreKeyWire_preKeyWire_inv
    (Prod.mk.inj (Option.some.inj (ev4_to_ev5.symm.trans hev4_out))).2
    (by rw [ev5In_eq]; decide +kernel) parse_ev5).2.2.2.symm
  exact ⟨cls, hv, hexClean5, cleanPreKeyRep_5_mem hfit hSpqr hv hexClean5, hm0, hm1⟩

end Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanPrefix
