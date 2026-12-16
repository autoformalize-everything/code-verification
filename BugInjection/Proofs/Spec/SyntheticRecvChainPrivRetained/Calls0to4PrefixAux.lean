/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.AuxA
public import BugInjection.Proofs.Spec.SyntheticRecvCommon.CleanVisKit
public import BugInjection.Proofs.Spec.SyntheticRecvCommon.EncMsgRepKit
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptExplainPureA
import DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Actions.ProtocolEvent

/-! # `NoSkippedKeyStored`, `NoNewPartyState`, & Step-View Helpers (`Calls0to4PrefixAux.lean`) -/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained

open scoped DY.Libsignal.Composed
open DY (Bytes Participant Trace ExecTrace ExecTraceTypes TraceEntryHas)
open DY.Libsignal.HwEvents (RunEvent)
open DY.Libsignal.PQXDH (AliceHandshakeOut)
open DY.Libsignal.TripleRatchet (TRState TRSignalMsg TREvent RecvChain)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup OpaqueSymbolSemantics Ghost Step VisEntry BundlePreKeyIds runSteps OutputsMatch)
open Symbolic.Swarm.COMPOSED.CompTrace (NetE TREvE at?_append_cases proj_inj_eq)
open Symbolic.Swarm.CREF (bobRatchetedChain bobStartPreSkipTr bobStartTr)
open Symbolic.Swarm.CREF.TR.RecvDec
  (decRatchetPreTr decTailTr logSkippedKeysTr getEventAt_append_non_entry getEventAt_eq_none_of_le)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession (t4)
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice (iniAliceStartTr)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.DefsI0 (rcprI0)

attribute [local irreducible] ev

/-! ## 1. `NoSkippedKeyStored` and Preservation Across Honest Prefix Steps -/

/-- No `TREvent.SkippedKeyStored` entry exists anywhere on `tr`. -/
def NoSkippedKeyStored (tr : ExecTrace) : Prop :=
  ∀ idx s pk n seed rIdx src,
    tr.getEventAt TREvent idx ≠ some (.SkippedKeyStored s pk n seed rIdx src)

theorem noSkippedKeyStored_nil : NoSkippedKeyStored Trace.nil := by
  intro idx s pk n seed rIdx src
  rw [getEventAt_eq_none_of_le TREvent Trace.nil (by rw [DY.Trace.length_eq_1]; omega)]
  rintro ⟨⟩

theorem noSkippedKeyStored_append_non_tr {E : Type} [ExecTraceTypes.Has E]
    {tr : ExecTrace} (h : NoSkippedKeyStored tr) (e : E)
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (DY.ProtocolEvent.ExecEntryT TREvent)) = none) :
    NoSkippedKeyStored (tr.append e) := by
  intro idx s pk n seed rIdx src
  rw [getEventAt_append_non_entry TREvent tr e hnone idx]
  exact h idx s pk n seed rIdx src

theorem noSkippedKeyStored_append_trEv {tr : ExecTrace} (h : NoSkippedKeyStored tr)
    (ev : TREvent)
    (hnskip : ∀ s pk n seed rIdx src, ev ≠ .SkippedKeyStored s pk n seed rIdx src) :
    NoSkippedKeyStored (tr.append (TREvE ev)) := by
  intro idx s pk n seed rIdx src hget
  simp only [DY.Trace.getEventAt_eq_1] at hget
  rcases hat : ((tr.append (TREvE ev)).at? idx : Option (DY.ProtocolEvent.ExecEntryT TREvent)) with
    _ | ⟨⟨ev'⟩⟩
  · rw [hat] at hget; cases hget
  · rw [hat] at hget; dsimp only at hget; injection hget with hget'; subst hget'
    rcases at?_append_cases hat with ⟨_, hat0⟩ | ⟨_, hproj⟩
    · exact h idx s pk n seed rIdx src (by simp [DY.Trace.getEventAt_eq_1, hat0])
    · simp only [TREvE, proj_inj_eq, Option.some.injEq] at hproj
      injection hproj with hev; exact hnskip s pk n seed rIdx src hev

theorem noSkippedKeyStored_t4 : NoSkippedKeyStored t4 := by
  obtain ⟨ht1, ht2, ht3, ht4⟩ := t1_t2_t3_t4_eq
  rw [ht4]; dsimp only [Symbolic.Proofs.Tests.Shared.Composed.Runs.genPQPrekeyTr]
  iterate 6 refine noSkippedKeyStored_append_non_tr ?_ _ rfl
  rw [ht3]; dsimp only [Symbolic.Proofs.Tests.Shared.Composed.Runs.genSignedPrekeyTr]
  iterate 6 refine noSkippedKeyStored_append_non_tr ?_ _ rfl
  rw [ht2]; dsimp only [Symbolic.Proofs.Tests.Shared.Composed.Runs.registerIdentityTr]
  iterate 5 refine noSkippedKeyStored_append_non_tr ?_ _ rfl
  rw [ht1]; dsimp only [Symbolic.Proofs.Tests.Shared.Composed.Runs.registerIdentityTr]
  iterate 5 refine noSkippedKeyStored_append_non_tr ?_ _ rfl
  exact noSkippedKeyStored_nil

theorem noSkippedKeyStored_runSteps_network :
    ∀ (pre : List Step) {tr : ExecTrace},
      (∀ x ∈ pre, ∃ msg, x = .network msg) →
      NoSkippedKeyStored tr → NoSkippedKeyStored (runSteps pre tr) :=
  PeelAgreeKit.runSteps_network_preserves fun m _ h => noSkippedKeyStored_append_non_tr h (NetE m) rfl

theorem noSkippedKeyStored_iniAliceStartTr {tr : ExecTrace} {a b : Participant}
    {o : AliceHandshakeOut} (h : NoSkippedKeyStored tr) :
    NoSkippedKeyStored (iniAliceStartTr tr a b o) := by
  unfold iniAliceStartTr; dsimp only
  refine noSkippedKeyStored_append_non_tr ?_ _ rfl
  refine noSkippedKeyStored_append_non_tr ?_ _ rfl
  refine noSkippedKeyStored_append_trEv ?_ _ (by intros; rintro ⟨⟩)
  iterate 6 refine noSkippedKeyStored_append_non_tr ?_ _ rfl
  exact h

theorem noSkippedKeyStored_encTrGen {tr : ExecTrace} {me : Participant} {stH cl : Nat}
    {st : TRState} {pq : Bytes} (h : NoSkippedKeyStored tr) :
    NoSkippedKeyStored (encTrGen tr me stH cl st pq) := by
  unfold encTrGen; dsimp only
  refine noSkippedKeyStored_append_non_tr ?_ _ rfl
  refine noSkippedKeyStored_append_non_tr ?_ _ rfl
  refine noSkippedKeyStored_append_trEv ?_ _ (by intros; rintro ⟨⟩)
  refine noSkippedKeyStored_append_trEv ?_ _ (by intros; rintro ⟨⟩)
  iterate 3 refine noSkippedKeyStored_append_non_tr ?_ _ rfl
  exact h

theorem noSkippedKeyStored_bobStartTr {tr : ExecTrace} {b a : Participant}
    {o : DY.Libsignal.PQXDH.BobHandshakeOut} {msg : TRSignalMsg} {c' : RecvChain}
    {spqr' key seed pqSalt m : Bytes}
    (h : NoSkippedKeyStored tr) (hcnt : msg.counter.toNat = 0) :
    NoSkippedKeyStored (bobStartTr tr b a o msg c' spqr' key seed pqSalt m) := by
  have hpre : NoSkippedKeyStored (bobStartPreSkipTr tr b a o msg key) := by
    unfold bobStartPreSkipTr; dsimp only
    refine noSkippedKeyStored_append_non_tr ?_ _ rfl
    refine noSkippedKeyStored_append_trEv ?_ _ (by intros; rintro ⟨⟩)
    refine noSkippedKeyStored_append_trEv ?_ _ (by intros; rintro ⟨⟩)
    refine noSkippedKeyStored_append_non_tr ?_ _ rfl
    cases o.opk with
    | none => exact noSkippedKeyStored_append_non_tr (noSkippedKeyStored_append_non_tr h _ rfl) _ rfl
    | some _ =>
      exact noSkippedKeyStored_append_non_tr
        (noSkippedKeyStored_append_non_tr (noSkippedKeyStored_append_non_tr h _ rfl) _ rfl) _ rfl
  unfold bobStartTr; dsimp only
  have hskip0 : msg.counter.toNat - (bobRatchetedChain o.keys msg.ratchetKey o.spkSk).index.toNat = 0 := by
    rw [hcnt]; rfl
  rw [hskip0]; simp only [DY.Libsignal.TripleRatchet.logSkippedKeys, DY.Traceful.run_pure]
  refine noSkippedKeyStored_append_non_tr ?_ _ rfl
  refine noSkippedKeyStored_append_trEv ?_ _ (by intros; rintro ⟨⟩)
  exact noSkippedKeyStored_append_trEv hpre _ (by intros; rintro ⟨⟩)

theorem noSkippedKeyStored_decRatchet {tr : ExecTrace} {me : Participant} {stateIdx : Nat}
    {st1 : TRState} {c c' : RecvChain} {pk key seed pqSalt ptTerm spqr' : Bytes} {n : UInt32}
    (h : NoSkippedKeyStored tr) (hcnt : n.toNat - c.index.toNat = 0) :
    NoSkippedKeyStored
      (decTailTr (decRatchetPreTr tr me st1 pk key) me stateIdx st1 c c'
        pk seed pqSalt ptTerm spqr' n) := by
  have hpre : NoSkippedKeyStored (decRatchetPreTr tr me st1 pk key) := by
    unfold decRatchetPreTr
    refine noSkippedKeyStored_append_trEv ?_ _ (by intros; rintro ⟨⟩)
    refine noSkippedKeyStored_append_trEv ?_ _ (by intros; rintro ⟨⟩)
    exact noSkippedKeyStored_append_non_tr (noSkippedKeyStored_append_non_tr h _ rfl) _ rfl
  unfold decTailTr; dsimp only; rw [hcnt]; dsimp only [logSkippedKeysTr]
  refine noSkippedKeyStored_append_non_tr ?_ _ rfl
  refine noSkippedKeyStored_append_trEv ?_ _ (by intros; rintro ⟨⟩)
  exact noSkippedKeyStored_append_trEv hpre _ (by intros; rintro ⟨⟩)

/-! ## 2. Re-exported Party-State, Step-View, and Decrypt Helpers -/

abbrev NoPartyState := PeelAgreeKit.NoPartyState
abbrev noPartyState_setupTrace := @PeelAgreeKit.noPartyState_setupTrace
abbrev NoNewPartyState := PeelAgreeKit.NoNewPartyState
abbrev noNewPartyState_refl := @PeelAgreeKit.noNewPartyState_refl
abbrev noNewPartyState_trans := @PeelAgreeKit.noNewPartyState_trans
abbrev noPartyState_of_noNew := @PeelAgreeKit.noPartyState_of_noNew
abbrev noNewPartyState_runSteps_network := @PeelAgreeKit.noNewPartyState_runSteps_network
abbrev noNewPartyState_step_other := @PeelAgreeKit.noNewPartyState_step_other

abbrev encTrGen_exposures := @CleanVisKit.encTrGen_exposures
abbrev encSendList := CleanVisKit.encSendList
abbrev encTrGen_stepView_ok := @CleanVisKit.encTrGen_stepView_ok
abbrev not_decryptSkipped_of_find_none := @EncMsgRepKit.not_decryptSkipped_of_find_none
abbrev DecryptRatchetWitness := EncMsgRepKit.DecryptRatchetWitness
abbrev decrypt_ratchet_inv := @EncMsgRepKit.decrypt_ratchet_inv
abbrev exposures_kind_leak := @EncMsgRepKit.exposures_kind_leak
abbrev split_vis_recv_rng := @EncMsgRepKit.split_vis_recv_rng

theorem recv_outputs_accept {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {e : RunEvent} {outs : List VisEntry} {initIds : Option BundlePreKeyIds}
    (hexit : ∃ out, e.exit = some (0, out)) (hcmd : ∃ peer, e.cmd = .recv peer)
    (hout : OutputsMatch rcprI0 r S g e outs initIds) :
    ∃ w_out, outs = [w_out] ∧ w_out.kind = .accept :=
  EncMsgRepKit.recv_outputs_accept hexit hcmd hout

end Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained
