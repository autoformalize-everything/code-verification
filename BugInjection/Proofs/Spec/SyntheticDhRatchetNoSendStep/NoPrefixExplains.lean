/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticDhRatchetNoSendStep.DefsI0
public import BugInjection.Proofs.Spec.Common443.CompRGamma
public import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Swarm.CREF.BobRecBaseKeyMono
import Symbolic.Proofs.Swarm.CREF.BobRecBaseKeyStart
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import Symbolic.Proofs.Swarm.CREF.TR.RecvHistStepTR2
import Symbolic.Proofs.Swarm.CREF.TR.RecvDec
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptTie
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptExplainPureA
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.BobStartRun
import Symbolic.Proofs.Swarm.CREF.SendWire.PendingPureA
import Symbolic.Proofs.Swarm.UA.XlateSteps
import Symbolic.Proofs.Refinement.EncodeWithCovered
import Symbolic.Proofs.Refinement.TripleRatchet.WireCovered
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.SyntheticRecvCommon.CleanVisKit
public import BugInjection.Proofs.Spec.SyntheticRecvCommon.PeelAgreeKit
import DY.Trace.Basic
import DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad

/-!
# Send-Path Prefix Refutation for `DhRatchetNoSendStepCli` (`NoPrefixExplains.lean`)

Proves `not_explains_prefix4`: for every `S : OpaqueSymbolSemantics`, `g : Ghost`, `ss`, `vis`,
and suffix `tail`, `[.run dhEv0, .run dhEv1, .run dhEv2, .run dhEv3] ++ tail` has no `Explains`
witness under `dhRatchetI0` when `r.alice = "alice"`:
1. Calls 0 (`alice init`) and 1 (`alice send`) preserve `NoBobState` from `setupTrace r`.
2. At Call 2 (`dhEv2`, `bob recv`), `NoBobState` rules out `messageDecrypt` and
   `messageDecryptSkipped`, forcing `Step.bobStart "bob" "alice" ...`. `DrawsMatch` on Bob's
   32-byte ratchet coin draw pins `γ st.dhs = dhCoins2` (index `5`, public key
   `compPubOfIdx ⟨5, by decide⟩`) on the unique `"bob"` state stored on the trace.
3. Invisible `.network` steps before Call 3 (`dhEv3`, `bob send`) preserve `BobDhsInv`, so the
   `messageEncrypt "bob"` step at `dhEv3` emits a `SignalMessage` whose `sender_ratchet_key`
   bytes `(out.drop 5).take 32` equal `compPubOfIdx ⟨5, by decide⟩` (for **all** `S`),
   contradicting `dhOut3`'s recorded unratcheted SPK (`compPubOfIdx ⟨3, by decide⟩`).
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.NoPrefixExplains

open CryptoProofLib.Refinement (ExternInterpretation)
open scoped DY.Libsignal.Composed
open DY (Participant Traceful ExecTrace ExecTraceTypes)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (RunEvent CliEvent)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Refinement
  (WireFields FieldItem paddedVarint encodeField knownValue? canonicalVariation)
open DY.Libsignal.TripleRatchet
  (TRState TREvent kdfCk trMsgKeys computeMac trHonestWireMsg
   messageEncrypt messageDecrypt messageDecryptSkipped logMessageKeyAndStore u32Max)
open DY.Libsignal.Composed (ComposedEvent reachability)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup OpaqueSymbolSemantics Ghost Step VisEntry BundlePreKeyIds Move
   gamma clamp randTerm rngEntry received receivedPlaintext newRandoms
   bobOpkPk bobVis encDraws encSendEntry pqExposureAt trExposureAt exposures
   lastSent pendingPreKey stepView trItemEncode honestTrItems trFields trWireBytes
   setupTrace runSteps StepsWF RunMatches RunRejected DrawsMatch OutputsMatch BytesMatchEntry
   GhostWF nextBundleIds MatchesEventsAt Explains runWrapped stepIn)
open Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0 (compPubOfIdx)
open Symbolic.BugInjection.Proofs.Common443.CompRGamma (gamma_dhPk)
open Symbolic.Swarm.COMPOSED.CompTrace
  (Preserves TRStEntry RndE NetE TRStE PQStE CEvE TREvE PQEvE
   run_bind_fst run_bind_snd receiveMessage_snd at?_le_some)
open Symbolic.Swarm.CREF
  (bks_stored_of_getLocalState bks_lt_length_of_at?
   rpkT_bobStart_inv rpkR_finalSt rpkR_bobStartTr_last rpkBH_trStateStoredAt_bobStartTr
   rpkT_receiveMessage_fst rpkT_getMessageSentAt_of_at? bobRatchetedSt bobRatchetedChain)
open Symbolic.Swarm.CREF.CliPure (newRandoms_bobStartTr receivedPlaintext_bobStartTr)
open Symbolic.Swarm.CREF.CliPure.SndPure (gamma_trHonestWireMsg_addr)
open Symbolic.Swarm.CREF.TR (Runs)
open Symbolic.Swarm.CREF.TR.RecvHistStep2 (traceStatesP_setupTrace traceStatesP_at?_st)
open Symbolic.Swarm.CREF.TR.RecvDec (getLocalState_snd)
open Symbolic.Proofs.Swarm.UA.XlateSteps (gamma_randTerm_eq stepIn_next run_bind_pure_snd)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CleanTraceKit (append_len)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CleanVisKit (encTrGen_lastSent)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.EncMsgRepKit
  (exposures_kind_leak recv_outputs_accept split_vis_recv_rng)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PeelAgreeKit
  (stepsWF_append_right step_invisible_eq_network drawsMatch_single_pin at?_of_le_lt
   NoPartyState noPartyState_setupTrace NoNewPartyState noNewPartyState_trans
   noNewPartyState_runSteps_network noNewPartyState_step_other noPartyState_of_noNew
   step_next_bobStart step_ok_encrypt step_next_encrypt step_ok_encryptAbort_false
   step_ok_decrypt step_ok_decryptSkipped)

/-! ## 1. `MatchesEventsAt` Peeling & `NoBobState` / `NoNewBobState` -/

private theorem matchesEventsAt_run_peel {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {ss : List Step}
    {ev : RunEvent} {evs : List CliEvent} {vis visAll : List VisEntry}
    (hnotRej : ¬ RunRejected ev)
    (hwf : StepsWF ss tr)
    (hm : MatchesEventsAt interp r S g initIds tr ss (.run ev :: evs) vis)
    (hsub : ∀ w ∈ vis, w ∈ visAll) :
    ∃ pre s ss' v vs,
      (∀ x ∈ pre, ∃ msg, x = .network msg) ∧
      StepsWF ss' (s.next (runSteps pre tr)) ∧
      RunMatches interp r S g (runSteps pre tr) s ev v initIds ∧
      (∀ w ∈ v, w ∈ visAll) ∧
      (∀ w ∈ vs, w ∈ visAll) ∧
      MatchesEventsAt interp r S g (nextBundleIds initIds ev)
        (s.next (runSteps pre tr)) ss' evs vs := by
  cases hm with
  | run0 _ hrej _ => exact False.elim (hnotRej hrej)
  | run1 hinv hrm hrest =>
    obtain ⟨_, _, hwf_tail⟩ := stepsWF_append_right _ hwf
    refine ⟨_, _, _, _, _, fun x hx => step_invisible_eq_network (hinv x hx),
      hwf_tail, hrm,
      fun w hw => hsub w (List.mem_append_left _ hw),
      fun w hw => hsub w (List.mem_append_right _ hw), hrest⟩

def NoBobState (tr : ExecTrace) : Prop := NoPartyState "bob" tr

theorem noBobState_setupTrace (r : ProtocolSetup) : NoBobState (setupTrace r) :=
  noPartyState_setupTrace "bob" r

def NoNewBobState (tr₀ tr : ExecTrace) : Prop := NoNewPartyState "bob" tr₀ tr

private theorem alice_step_noBobState {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {pre : List Step} {s : Step}
    {e : RunEvent} {v : List VisEntry}
    (h0 : NoBobState tr)
    (hnet : ∀ x ∈ pre, ∃ msg, x = .network msg)
    (halice : e.party = "alice")
    (hrm : RunMatches interp r S g (runSteps pre tr) s e v initIds) :
    NoBobState (s.next (runSteps pre tr)) := by
  have hp : s.party? = some "alice" := hrm.2.1.trans (congrArg some halice)
  exact noPartyState_of_noNew
    (noNewPartyState_trans (noNewPartyState_runSteps_network pre tr hnet)
      (noNewPartyState_step_other (runSteps pre tr) hrm.1 (by rw [hp]; decide)))
    h0

/-! ## 2. Call 2 (`bob recv`) `BobDhsInv` & Call 3 (`bob send`) Wire Header Mismatch -/

def BobDhsInv (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (coins : HwBytes) (tr : ExecTrace) : Prop :=
  ∀ i st, (tr.at? i : Option TRStEntry) = some ⟨⟨"bob", st⟩⟩ →
    gamma interp S g st.dhs = coins.take 32

private theorem bobDhsInv_of_noNew {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {coins : HwBytes}
    {tr tr' : ExecTrace} (hnew : NoNewBobState tr tr')
    (hinv : BobDhsInv interp S g coins tr) : BobDhsInv interp S g coins tr' := by
  intro i st hat
  by_cases hlt : i < tr.length
  · rw [at?_of_le_lt hnew.1 hlt] at hat
    exact hinv i st hat
  · exact False.elim (hnew.2 i st (Nat.le_of_not_lt hlt) hat)

private theorem bob_recv_step_dhsInv {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {pre : List Step} {s : Step}
    {e : RunEvent} {v visAll : List VisEntry}
    (halice_r : r.alice = "alice")
    (hgwf : GhostWF g visAll)
    (hnoBob : NoBobState tr)
    (hnet : ∀ x ∈ pre, ∃ msg, x = .network msg)
    (hbob : e.party = "bob")
    (hcmd : ∃ peer, e.cmd = .recv peer)
    (hrm : RunMatches interp r S g (runSteps pre tr) s e v initIds)
    (hsub : ∀ w ∈ v, w ∈ visAll) :
    BobDhsInv interp S g e.coins (s.next (runSteps pre tr)) := by
  set tr₂ := runSteps pre tr
  have hnoBob₂ : NoBobState tr₂ :=
    noPartyState_of_noNew (noNewPartyState_runSteps_network pre tr hnet) hnoBob
  obtain ⟨_hcls, hparty, hfits, hpeer, hok, hexit, hvis_eq,
    inp, drs, outs, hv_split, _hbm_in, hdr, hout, _hrf, _hpf⟩ := hrm
  obtain ⟨peer₂, hcmd₂⟩ := hcmd
  rw [hbob] at hparty; rw [hcmd₂] at hfits
  obtain ⟨w_out, rfl, hw_accept⟩ := recv_outputs_accept hexit ⟨peer₂, hcmd₂⟩ hout
  cases s with
  | messageDecrypt me stateIdx msgIdx pq spqr =>
    exfalso
    simp only [Step.party?, Option.some.injEq] at hparty; subst hparty
    rw [step_ok_decrypt] at hok; unfold messageDecrypt at hok; rw [run_bind_fst] at hok
    rcases hst : ((DY.PersistentLocalState.getLocalState "bob" stateIdx :
        Traceful TRState).run tr₂).1 with _ | st
    · rw [hst] at hok; cases hok
    · exact hnoBob₂ stateIdx st (bks_stored_of_getLocalState hst)
  | messageDecryptSkipped me stateIdx msgIdx sk pq spqr =>
    exfalso
    simp only [Step.party?, Option.some.injEq] at hparty; subst hparty
    rw [step_ok_decryptSkipped] at hok; unfold messageDecryptSkipped at hok; rw [run_bind_fst] at hok
    rcases hst : ((DY.PersistentLocalState.getLocalState "bob" stateIdx :
        Traceful TRState).run tr₂).1 with _ | st
    · rw [hst] at hok; cases hok
    · exact hnoBob₂ stateIdx st (bks_stored_of_getLocalState hst)
  | bobStart b a kh regA mh pqIdx spqr =>
    simp only [Step.party?, Option.some.injEq] at hparty; subst hparty
    have ha : a = "alice" := by simpa [Step.MatchesSetupPeer, halice_r] using hpeer
    subst ha
    have hnext_mv := step_next_bobStart "bob" "alice" kh regA mh pqIdx spqr tr₂
    have hview : stepView (.bobStart "bob" "alice" kh regA mh pqIdx spqr) tr₂ (runWrapped e) =
        bobVis tr₂ ((Move.bobStart "bob" "alice" kh regA mh pqIdx spqr 0).next tr₂)
          mh (bobOpkPk "bob" kh tr₂) ++
        exposures tr₂ ((Move.bobStart "bob" "alice" kh regA mh pqIdx spqr 0).next tr₂) := by
      unfold stepView; simp only [hok, ↓reduceIte]; rw [hnext_mv]
    have hpt_some : ∃ pt,
        receivedPlaintext tr₂
          ((Move.bobStart "bob" "alice" kh regA mh pqIdx spqr 0).next tr₂) = some pt := by
      rcases hpt : receivedPlaintext tr₂
          ((Move.bobStart "bob" "alice" kh regA mh pqIdx spqr 0).next tr₂) with _ | pt
      · exfalso
        have hw_mem : w_out ∈ v := by rw [hv_split]; simp
        rw [hvis_eq, hview, List.mem_append] at hw_mem
        rcases hw_mem with hw_bob | hw_exp
        · simp only [bobVis, hpt, Option.map_none, Option.toList_none, List.append_nil,
            List.mem_cons, List.mem_map] at hw_bob
          rcases hw_bob with rfl | ⟨_, _, rfl⟩ <;> simp [rngEntry] at hw_accept
        · have := exposures_kind_leak hw_exp
          rw [hw_accept] at this; cases this
      · exact ⟨pt, rfl⟩
    obtain ⟨pt, hpt⟩ := hpt_some
    obtain ⟨w⟩ := rpkT_bobStart_inv hpt
    have htr' : (Step.bobStart "bob" "alice" kh regA mh pqIdx spqr).next tr₂ =
        Symbolic.Swarm.CREF.bobStartTr tr₂ "bob" "alice" w.out w.msg w.c'
          w.spqr' w.key w.seed w.pqSalt w.m :=
      hnext_mv.trans (w.next_eq 0)
    have hrec_terms : received tr₂ [mh.ek, mh.ct, mh.msg] = [w.ek, w.ct, w.raw] := by
      simp only [received, List.filterMap_cons, List.filterMap_nil,
        rpkT_getMessageSentAt_of_at? w.hek, rpkT_getMessageSentAt_of_at? w.hct,
        rpkT_getMessageSentAt_of_at? w.hmsg]
    have hvis_full : v =
        ⟨.recv, [w.ek, w.ct, w.raw] ++ (bobOpkPk "bob" kh tr₂).toList, .preKeyRecv, none⟩ ::
        rngEntry (randTerm tr₂.length 32) ::
        ⟨.accept, [w.m], .single,
          DY.Libsignal.Composed.Refinement.eventIdx DY.Libsignal.Composed.Refinement.isBobDone tr₂
            (Symbolic.Swarm.CREF.bobStartTr tr₂ "bob" "alice"
              w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m)⟩ ::
        exposures tr₂ (Symbolic.Swarm.CREF.bobStartTr tr₂ "bob" "alice"
          w.out w.msg w.c' w.spqr' w.key w.seed w.pqSalt w.m) := by
      rw [hvis_eq, hview, w.next_eq 0]
      unfold bobVis
      rw [hrec_terms, newRandoms_bobStartTr, receivedPlaintext_bobStartTr]
      rfl
    obtain ⟨_, drs_rest, hdrs_eq⟩ :=
      split_vis_recv_rng (hv_split.symm.trans hvis_full) hw_accept
    have hrng_mem : rngEntry (randTerm tr₂.length 32) ∈ visAll := by
      apply hsub; rw [hv_split, hdrs_eq]; simp
    rw [hdrs_eq] at hdr
    have hdhs_bytes := drawsMatch_single_pin hgwf hrng_mem hdr
    rw [htr']
    intro i st hat
    rcases rpkBH_trStateStoredAt_bobStartTr w hat with ⟨_, h0⟩ | ⟨_, _, rfl⟩
    · exact False.elim (hnoBob₂ _ _ h0)
    · unfold rpkR_finalSt bobRatchetedSt
      exact hdhs_bytes
  | _ => cases hfits

private theorem not_send_mem_encDraws {nr : List (DY.Bytes × Nat)} {v : VisEntry}
    (hv : v ∈ encDraws nr) (hk : v.kind = .send) : False := by
  unfold encDraws at hv; split at hv
  · cases hv
  · rcases List.mem_cons.mp hv with rfl | hrest
    · cases hk
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hrest; cases hk

private theorem messageEncrypt_lastSent {me : Participant} {stateIdx cl pq : Nat} {tr₁ : ExecTrace}
    (hok : (Step.messageEncrypt me stateIdx cl pq).ok tr₁ = true) :
    ∃ st ctTerm pqTerm mac,
      (tr₁.at? stateIdx : Option TRStEntry) = some ⟨⟨me, st⟩⟩ ∧
      lastSent tr₁ ((Step.messageEncrypt me stateIdx cl pq).next tr₁) =
        some (DY.Concat.concat (trHonestWireMsg (DY.DiffieHellman.dhPk st.dhs) st.ns st.pn ctTerm pqTerm) mac) := by
  rw [step_ok_encrypt] at hok; unfold messageEncrypt at hok; rw [run_bind_fst] at hok
  rcases hst : ((DY.PersistentLocalState.getLocalState me stateIdx : Traceful TRState).run tr₁).1 with _ | st
  · rw [hst] at hok; cases hok
  · have hat_st := bks_stored_of_getLocalState hst
    rw [hst, getLocalState_snd] at hok; dsimp only at hok
    have hns : st.ns ≠ u32Max := fun hm => by
      rw [run_bind_fst] at hok
      simp only [_root_.guard, hm, ne_eq, not_true_eq_false, ↓reduceIte, DY.Traceful.run_failure] at hok
      cases hok
    rw [run_bind_fst, show (_root_.guard (st.ns ≠ u32Max) : Traceful Unit) = pure () by
      unfold _root_.guard; simp [hns], DY.Traceful.run_pure] at hok; dsimp only at hok
    rw [run_bind_fst, (Runs.genRand tr₁ 32).1, (Runs.genRand tr₁ 32).2] at hok; dsimp only at hok
    rw [run_bind_fst, (Runs.genRand _ cl).1, (Runs.genRand _ cl).2] at hok; dsimp only at hok
    rw [run_bind_fst, (Runs.sendMessage _ _).1, (Runs.sendMessage _ _).2] at hok; dsimp only at hok
    rw [run_bind_fst, rpkT_receiveMessage_fst] at hok
    rcases hpq : (((tr₁.append (RndE 32)).append (RndE cl)).append (NetE _)).getMessageSentAt pq with _ | pqSalt
    · rw [hpq] at hok; cases hok
    · have hpq_at : (((tr₁.append (RndE 32)).append (RndE cl)).append
          (NetE (DY.Spqr.spqrSend st.spqr
            (Symbolic.Proofs.Tests.Shared.Composed.Runs.rnd (tr₁.length + 1) cl)).2.1)).at? pq =
          some (NetE pqSalt) := by
        have h := Symbolic.Swarm.CREF.rpkT_at?_of_getMessageSentAt hpq
        rw [append_len] at h
        exact h
      have hnext := (step_next_encrypt me stateIdx cl pq tr₁).trans
        (Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CleanTraceKit.Runs.messageEncryptGen hat_st hns hpq_at).2
      rw [hnext, encTrGen_lastSent]
      exact ⟨st, _, _, _, hat_st, rfl⟩

private theorem whisper_ratchetKey_slice (addr rkB ctB pqB macB : HwBytes) (c pc : Nat) (hrk_len : rkB.length = 32) :
    ((wireWhisperTag :: (trWireBytes addr canonicalVariation ⟨4, rkB, c, pc, ctB⟩ pqB ++ macB)).drop 5).take 32 = rkB := by
  have hp10 : paddedVarint 10 0 = [0x0a#8] := by rw [paddedVarint]; simp
  have hp33 : paddedVarint 33 0 = [0x21#8] := by rw [paddedVarint]; simp
  have hf1 : encodeField 1 0 0 (.bytes (0x05#8 :: rkB)) = 0x0a#8 :: 0x21#8 :: 0x05#8 :: rkB := by
    simp only [encodeField, Nat.reduceMul, Nat.reduceAdd, hp10, show (0x05#8 :: rkB).length = 33 by simp [hrk_len], hp33, List.cons_append, List.nil_append]
  rw [DY.Libsignal.Composed.Refinement.trWireBytes_canonical]
  simp only [wireWhisperTag, DY.Libsignal.Refinement.encodeWith, canonicalVariation, FieldItem.encode, knownValue?,
    Option.map_some, Option.getD_some, List.append_nil, hf1, List.flatMap_cons, List.cons_append, List.drop_succ_cons, List.drop_zero, List.append_assoc]
  exact List.take_left' hrk_len

/-! ## 4. Concrete Events of `DhRatchetNoSendStepCli` & `not_explains_prefix4` -/

def dummyRunEvent : RunEvent := { party := "", cmd := .send ⟨"", 0⟩, input := [], coins := [], exit := none }
def dhEv0 : RunEvent := match Symbolic.BugInjection.Synthetic.Witnesses.DhRatchetNoSendStepCli.trace with | .run e0 :: _ => e0 | _ => dummyRunEvent
def dhEv1 : RunEvent := match Symbolic.BugInjection.Synthetic.Witnesses.DhRatchetNoSendStepCli.trace with | _ :: .run e1 :: _ => e1 | _ => dummyRunEvent
def dhEv2 : RunEvent := match Symbolic.BugInjection.Synthetic.Witnesses.DhRatchetNoSendStepCli.trace with | _ :: _ :: .run e2 :: _ => e2 | _ => dummyRunEvent
def dhEv3 : RunEvent := match Symbolic.BugInjection.Synthetic.Witnesses.DhRatchetNoSendStepCli.trace with | _ :: _ :: _ :: .run e3 :: _ => e3 | _ => dummyRunEvent
def dhEv4 : RunEvent := match Symbolic.BugInjection.Synthetic.Witnesses.DhRatchetNoSendStepCli.trace with | _ :: _ :: _ :: _ :: .run e4 :: _ => e4 | _ => dummyRunEvent

def dhCoins2 : HwBytes := Symbolic.BugInjection.hexBytes "277e2a7f356d98732990e6c96848114813f782d86b9349fbf714af9e97857fdc"
def dhOut3 : HwBytes := Symbolic.BugInjection.hexBytes "02440a2105b6b88896bce6c272053abf1c7717aca151d472728303ff4cea12496c9fe31418100018002220980ab9bf08c186fb0e3a7ed92b0887c33e423c0532b631994d79e05942b84b502a040101010004dfc7ff1396cd12"

theorem not_explains_prefix4_of_pub2
    {interp : ExternInterpretation} (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ss : List Step) (vis : List VisEntry) (tail : List CliEvent)
    (hpub2 : (interp DY.Libsignal.Refinement.x25519PublicKeySymbol [clamp (dhCoins2.take 32)]).getD [] = compPubOfIdx ⟨5, by decide⟩)
    (halice_r : r.alice = "alice")
    (hex : Explains interp r S g ss vis (.run dhEv0 :: .run dhEv1 :: .run dhEv2 :: .run dhEv3 :: tail)) : False := by
  obtain ⟨_, hgwf, ⟨_, _, hwf_ss, _⟩, hme⟩ := hex
  obtain ⟨pre₀, s₀, _, _, _, hnet₀, hwf₁, hrm₀, _, hvs₁_sub, hme₁⟩ := matchesEventsAt_run_peel (fun h => h _ rfl) hwf_ss hme (fun _ h => h)
  have hnb₁ := alice_step_noBobState (noBobState_setupTrace r) hnet₀ rfl hrm₀
  obtain ⟨pre₁, s₁, _, _, _, hnet₁, hwf₂, hrm₁, _, hvs₂_sub, hme₂⟩ := matchesEventsAt_run_peel (fun h => h _ rfl) hwf₁ hme₁ hvs₁_sub
  have hnb₂ := alice_step_noBobState hnb₁ hnet₁ rfl hrm₁
  obtain ⟨pre₂, s₂, _, _, _, hnet₂, hwf₃, hrm₂, hv₂_sub, hvs₃_sub, hme₃⟩ := matchesEventsAt_run_peel (fun h => h _ rfl) hwf₂ hme₂ hvs₂_sub
  have hdhs₃ := bob_recv_step_dhsInv halice_r hgwf hnb₂ hnet₂ rfl ⟨_, rfl⟩ hrm₂ hv₂_sub
  obtain ⟨pre₃, s₃, _, v₃, _, hnet₃, _, hrm₃, _, _, _⟩ := matchesEventsAt_run_peel (fun h => h _ rfl) hwf₃ hme₃ hvs₃_sub
  set tr₃ := runSteps pre₃ (s₂.next (runSteps pre₂ (s₁.next (runSteps pre₁ (s₀.next (runSteps pre₀ (setupTrace r)))))))
  have hdhs_tr₃ := bobDhsInv_of_noNew (noNewPartyState_runSteps_network pre₃ _ hnet₃) hdhs₃
  obtain ⟨_, hparty₃, hfits₃, _, hok₃, _, hv₃_eq, _, _, outs₃, hv₃_split, _, _, houts₃, _, _⟩ := hrm₃
  have hcmd₃ : dhEv3.cmd = .send ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩ := rfl
  have hexit₃ : dhEv3.exit = some (0, dhOut3) := rfl
  rw [show dhEv3.party = "bob" from rfl] at hparty₃; rw [hcmd₃] at hfits₃
  cases s₃ with
  | messageEncryptAbort _ _ => rw [step_ok_encryptAbort_false] at hok₃; cases hok₃
  | messageEncrypt me stateIdx cl pq =>
    simp only [Step.party?, Option.some.injEq] at hparty₃; subst hparty₃
    obtain ⟨st, ctTerm, pqTerm, mac, hat_st, hls⟩ := messageEncrypt_lastSent hok₃
    have hdhPk_st : gamma interp S g (DY.DiffieHellman.dhPk st.dhs) = compPubOfIdx ⟨5, by decide⟩ := by
      have hdhs_st : gamma interp S g st.dhs = dhCoins2.take 32 := hdhs_tr₃ stateIdx st hat_st
      rw [gamma_dhPk, hdhs_st, hpub2]
    unfold OutputsMatch at houts₃; rw [hexit₃, hcmd₃] at houts₃; obtain ⟨v_out, rfl, hbme_out⟩ := houts₃
    have hv_in_v₃ : v_out ∈ v₃ := by rw [hv₃_split]; exact List.mem_cons_of_mem _ (List.mem_append_right _ List.mem_cons_self)
    rw [hv₃_eq] at hv_in_v₃; unfold stepView at hv_in_v₃; simp only [hok₃, ↓reduceIte] at hv_in_v₃
    have hv_in_enc : v_out ∈ encSendEntry tr₃ ((Step.messageEncrypt "bob" stateIdx cl pq).next tr₃) stateIdx (runWrapped dhEv3) := by
      rcases List.mem_append.mp hv_in_v₃ with hown | hexp
      · rcases List.mem_append.mp hown with hdr | henc
        · exact False.elim (not_send_mem_encDraws hdr hbme_out.1.symm)
        · exact henc
      · exact False.elim (by have := exposures_kind_leak hexp; rw [hbme_out.1.symm] at this; cases this)
    rw [show runWrapped dhEv3 = false by unfold runWrapped; rw [hexit₃]; decide +kernel] at hv_in_enc
    unfold encSendEntry at hv_in_enc; rw [hls] at hv_in_enc; dsimp only at hv_in_enc
    rcases hppk : pendingPreKey tr₃ stateIdx with _ | ⟨_, _⟩ <;> rw [hppk] at hv_in_enc
    · rcases List.mem_singleton.mp hv_in_enc with rfl
      obtain ⟨_, t, ht_eq, hout_eq⟩ := hbme_out; rcases List.singleton_inj.mp ht_eq with rfl
      rw [Symbolic.Swarm.CREF.TR.gamma_concat, gamma_trHonestWireMsg_addr, hdhPk_st] at hout_eq
      have hslice := whisper_ratchetKey_slice (g.addr (trHonestWireMsg (DY.DiffieHellman.dhPk st.dhs) st.ns st.pn ctTerm pqTerm))
        (compPubOfIdx ⟨5, by decide⟩) (gamma interp S g ctTerm) (gamma interp S g pqTerm) (gamma interp S g mac) st.ns.toNat st.pn.toNat (by decide)
      rw [← hout_eq] at hslice
      exact (by decide +kernel : (dhOut3.drop 5).take 32 ≠ compPubOfIdx ⟨5, by decide⟩) hslice
    · cases hv_in_enc
  | _ => cases hfits₃

theorem not_explains_prefix4_real
    {interp : ExternInterpretation} (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost)
    (ss : List Step) (vis : List VisEntry) (tail : List CliEvent)
    (hReal : DY.Libsignal.Composed.Refinement.Cli.RealPrimsMatch interp) (halice_r : r.alice = "alice")
    (hex : Explains interp r S g ss vis (.run dhEv0 :: .run dhEv1 :: .run dhEv2 :: .run dhEv3 :: tail)) : False :=
  not_explains_prefix4_of_pub2 r S g ss vis tail
    (by rw [Symbolic.BugInjection.Proofs.RealPrims.CryptoEval.interp_x25519Pub_real hReal (by decide)]; decide +kernel) halice_r hex

end Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.NoPrefixExplains
