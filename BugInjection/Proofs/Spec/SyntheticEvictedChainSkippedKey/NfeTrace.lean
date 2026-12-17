/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.DefsI0
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.NfeParse
public import BugInjection.Proofs.Spec.SyntheticRecvCommon.PeelAgreeKit
public import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Swarm.CREF.BobRecBaseKeyMono
import Symbolic.Proofs.Swarm.UA.BI.Step
import DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Basic

/-!
# Trace and Bob-State Step Invariants (`NfeTrace.lean`)

Instantiates `NoBobState`, `NoNewBobState`, `BobActiveInv`, and step projections for
`EvictedChainSkippedKeyCli` on top of `SyntheticRecvCommon.PeelAgreeKit`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeTrace

open scoped DY.Libsignal.Composed
open DY (Participant Traceful ExecTrace ExecTraceTypes)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (RunEvent CliEvent)
open DY.Libsignal.TripleRatchet (TRState RecvChain isCurrentSnapshot setRecvChain)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup OpaqueSymbolSemantics Ghost Step VisEntry BundlePreKeyIds
   gamma ecKey clamp randTerm rngEntry bobDoneBaseKeys setupTrace runSteps
   StepsWF RunMatches RunRejected DrawsMatch GhostWF nextBundleIds MatchesEventsAt)
open Symbolic.Swarm.COMPOSED.CompTrace (TRStEntry NetE TRStE at?_le_some proj_inj_eq at?_append_cases)
open Symbolic.Swarm.CREF (bks_getEventAt_of_le)
open Symbolic.Proofs.Swarm.UA.BI.Step (stepIn_ok next_network)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.DefsI0
  (evictedI0 evictedHooks0 evictedCompFitsPinned evictedPubOfIdx evictedSecretIdx)

theorem r_names_of_fit {r : ProtocolSetup}
    (hfit : evictedCompFitsPinned (evictedI0, evictedHooks0) r) :
    r.alice = "alice" ∧ r.bob = "bob" :=
  hfit.1.2.2.2.1

abbrev step_le_next := @PeelAgreeKit.step_le_next
abbrev runSteps_le := @PeelAgreeKit.runSteps_le
abbrev runSteps_append := @PeelAgreeKit.runSteps_append
abbrev stepsWF_append_right := @PeelAgreeKit.stepsWF_append_right
abbrev preCond_of_stepIn := @PeelAgreeKit.preCond_of_stepIn
abbrev preCond_messageEncrypt := @PeelAgreeKit.preCond_messageEncrypt
abbrev preCond_messageDecrypt := @PeelAgreeKit.preCond_messageDecrypt
abbrev preCond_messageDecryptSkipped := @PeelAgreeKit.preCond_messageDecryptSkipped
abbrev step_invisible_eq_network := @PeelAgreeKit.step_invisible_eq_network
abbrev step_next_bobStart := @PeelAgreeKit.step_next_bobStart
abbrev step_ok_encrypt := @PeelAgreeKit.step_ok_encrypt
abbrev step_next_encrypt := @PeelAgreeKit.step_next_encrypt
abbrev step_ok_encryptAbort_false := @PeelAgreeKit.step_ok_encryptAbort_false
abbrev step_ok_decrypt := @PeelAgreeKit.step_ok_decrypt
abbrev step_next_decrypt := @PeelAgreeKit.step_next_decrypt
abbrev step_ok_decryptSkipped := @PeelAgreeKit.step_ok_decryptSkipped

theorem preCond_messageEncryptAbort {me : Participant} {stateIdx : Nat} {tr : ExecTrace}
    (h : (Step.messageEncryptAbort me stateIdx).PreCond tr) :
    isCurrentSnapshot tr stateIdx = true :=
  preCond_of_stepIn DY.Libsignal.TripleRatchet.messageEncryptAbort.reachability (me, stateIdx) tr h

theorem step_ok_bobStart (b a : Participant) (kh : DY.Libsignal.PQXDH.BobKeyHandles)
    (regA : Nat) (mh : DY.Libsignal.PQXDH.PreKeyMsgHandles) (pqIdx : Nat) (spqr : UInt32)
    (tr : ExecTrace) :
    (Step.bobStart b a kh regA mh pqIdx spqr).ok tr =
      ((DY.Libsignal.Composed.bobStart b a kh regA mh pqIdx spqr).run tr).1.isSome :=
  stepIn_ok DY.Libsignal.Composed.bobStart.reachability (b, a, kh, regA, mh, pqIdx, spqr) tr

theorem matchesEventsAt_run_peel {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {ss : List Step}
    {ev : RunEvent} {evs : List CliEvent} {vis visAll : List VisEntry}
    (hnotRej : ¬ RunRejected ev) (hwf : StepsWF ss tr)
    (hm : MatchesEventsAt evictedI0 r S g initIds tr ss (.run ev :: evs) vis)
    (hsub : ∀ w ∈ vis, w ∈ visAll) :
    ∃ pre s ss' v vs,
      (∀ x ∈ pre, ∃ msg, x = .network msg) ∧ s.PreCond (runSteps pre tr) ∧
      StepsWF ss' (s.next (runSteps pre tr)) ∧
      RunMatches evictedI0 r S g (runSteps pre tr) s ev v initIds ∧
      (∀ w ∈ v, w ∈ visAll) ∧ (∀ w ∈ vs, w ∈ visAll) ∧
      MatchesEventsAt evictedI0 r S g (nextBundleIds initIds ev)
        (s.next (runSteps pre tr)) ss' evs vs := by
  cases hm with
  | run0 _ hrej _ => exact False.elim (hnotRej hrej)
  | run1 hinv hrm hrest =>
    obtain ⟨hpre, _, hwf_tail⟩ := stepsWF_append_right _ hwf
    exact ⟨_, _, _, _, _, fun x hx => step_invisible_eq_network (hinv x hx),
      hpre, hwf_tail, hrm, fun w hw => hsub w (List.mem_append_left _ hw),
      fun w hw => hsub w (List.mem_append_right _ hw), hrest⟩

theorem drawsMatch_single_pin {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {visAll rest : List VisEntry} {ts : Nat} {coins : HwBytes}
    (hgwf : GhostWF g visAll) (hmem : rngEntry (randTerm ts 32) ∈ visAll)
    (hdr : DrawsMatch evictedI0 r S g (rngEntry (randTerm ts 32) :: rest) coins) :
    gamma evictedI0 S g (randTerm ts 32) = coins.take 32 :=
  PeelAgreeKit.drawsMatch_single_pin hgwf hmem hdr

abbrev NoBobState : ExecTrace → Prop := PeelAgreeKit.NoPartyState "bob"
theorem noBobState_setupTrace (r : ProtocolSetup) : NoBobState (setupTrace r) :=
  PeelAgreeKit.noPartyState_setupTrace "bob" r

abbrev NoNewBobState : ExecTrace → ExecTrace → Prop := PeelAgreeKit.NoNewPartyState "bob"
theorem noNewBobState_refl (tr : ExecTrace) : NoNewBobState tr tr :=
  PeelAgreeKit.noNewPartyState_refl "bob" tr
theorem noNewBobState_trans {tr₀ tr₁ tr₂ : ExecTrace}
    (h01 : NoNewBobState tr₀ tr₁) (h12 : NoNewBobState tr₁ tr₂) : NoNewBobState tr₀ tr₂ :=
  PeelAgreeKit.noNewPartyState_trans h01 h12

theorem noNewBobState_append_other {E : Type} [ExecTraceTypes.Has E] {tr₀ tr : ExecTrace}
    (h : NoNewBobState tr₀ tr) (e : E)
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option TRStEntry) = none) :
    NoNewBobState tr₀ (tr.append e) :=
  noNewBobState_trans h ⟨DY.Trace.append_le tr e, fun _ _ hj hat => by
    rcases at?_append_cases hat with ⟨hlt, _⟩ | ⟨_, hp⟩
    · omega
    · rw [hnone] at hp; cases hp⟩

theorem noNewBobState_append_trSt_ne {tr₀ tr : ExecTrace} (h : NoNewBobState tr₀ tr)
    (p : Participant) (hp : p ≠ "bob") (st₀ : TRState) :
    NoNewBobState tr₀ (tr.append (TRStE p st₀)) :=
  noNewBobState_trans h ⟨DY.Trace.append_le tr _, fun _ _ hj hat => by
    rcases at?_append_cases hat with ⟨hlt, _⟩ | ⟨rfl, hproj⟩
    · omega
    · simp only [TRStE, proj_inj_eq, Option.some.injEq] at hproj
      injection hproj with h1; injection h1 with hp_eq _; exact hp hp_eq⟩

theorem noNewBobState_step_network (m : DY.Bytes) (tr : ExecTrace) :
    NoNewBobState tr ((Step.network m).next tr) := by
  rw [next_network]; exact noNewBobState_append_other (noNewBobState_refl tr) (NetE m) rfl

theorem noNewBobState_runSteps_network (pre : List Step) (tr : ExecTrace)
    (hnet : ∀ x ∈ pre, ∃ msg, x = .network msg) : NoNewBobState tr (runSteps pre tr) :=
  PeelAgreeKit.noNewPartyState_runSteps_network pre tr hnet

theorem noNewBobState_step_alice {s : Step} (tr : ExecTrace)
    (hcls : s.cls = .party) (hp : s.party? = some "alice") : NoNewBobState tr (s.next tr) :=
  PeelAgreeKit.noNewPartyState_step_other tr hcls (by rw [hp]; decide)

theorem noBobState_of_noNew {tr tr' : ExecTrace}
    (hnew : NoNewBobState tr tr') (h0 : NoBobState tr) : NoBobState tr' :=
  PeelAgreeKit.noPartyState_of_noNew hnew h0

def BobActiveInv (S : OpaqueSymbolSemantics) (g : Ghost)
    (recvIdxs : List (Fin 16)) (skIdx : Fin 16) (tr : ExecTrace) : Prop :=
  (∀ i st, (tr.at? i : Option TRStEntry) = some ⟨⟨"bob", st⟩⟩ → st.initiator = false) ∧
  (∃ idxB stB,
    (tr.at? idxB : Option TRStEntry) = some ⟨⟨"bob", stB⟩⟩ ∧
    (∀ j st, idxB < j → (tr.at? j : Option TRStEntry) ≠ some ⟨⟨"bob", st⟩⟩) ∧
    stB.recv.map (fun c => gamma evictedI0 S g c.ratchetKey) = recvIdxs.map evictedPubOfIdx ∧
    evictedSecretIdx (clamp (gamma evictedI0 S g stB.dhs)) = some skIdx) ∧
  (∃ ek ∈ bobDoneBaseKeys tr,
    ecKey (gamma evictedI0 S g ek) = ecKey (evictedPubOfIdx ⟨3, by decide⟩))

theorem bobDoneBaseKeys_mono {tr tr' : ExecTrace} (hle : tr ≤ tr') :
    bobDoneBaseKeys tr ⊆ bobDoneBaseKeys tr' := by
  intro ek hek; unfold bobDoneBaseKeys at hek ⊢
  obtain ⟨i, hi_mem, hfind⟩ := List.mem_filterMap.mp hek
  have hi : i < tr.length := List.mem_range.mp hi_mem
  refine List.mem_filterMap.mpr
    ⟨i, List.mem_range.mpr (Nat.lt_of_lt_of_le hi (DY.Trace.length_le tr tr' hle)), ?_⟩
  rwa [bks_getEventAt_of_le DY.Libsignal.PQXDH.PQXDHEvent hle hi]

theorem noNewBobState_preserves_active {S : OpaqueSymbolSemantics} {g : Ghost}
    {recvIdxs : List (Fin 16)} {skIdx : Fin 16} {tr tr' : ExecTrace}
    (hnew : NoNewBobState tr tr') (hinv : BobActiveInv S g recvIdxs skIdx tr) :
    BobActiveInv S g recvIdxs skIdx tr' := by
  obtain ⟨hrole, ⟨idxB, stB, hatB, hmaxB, hrecv, hdhs⟩, ⟨ek, hek, hek_eq⟩⟩ := hinv
  refine ⟨fun i st hat => ?_, ⟨idxB, stB, at?_le_some hnew.1 hatB, fun j st hj hat => ?_, hrecv, hdhs⟩,
    ⟨ek, bobDoneBaseKeys_mono hnew.1 hek, hek_eq⟩⟩
  · by_cases hlt : i < tr.length
    · rw [PeelAgreeKit.at?_of_le_lt hnew.1 hlt] at hat; exact hrole i st hat
    · exact False.elim (hnew.2 i st (Nat.le_of_not_lt hlt) hat)
  · by_cases hlt : j < tr.length
    · rw [PeelAgreeKit.at?_of_le_lt hnew.1 hlt] at hat; exact hmaxB j st hj hat
    · exact hnew.2 j st (Nat.le_of_not_lt hlt) hat

theorem bobActiveInv_pin_state {S : OpaqueSymbolSemantics} {g : Ghost}
    {recvIdxs : List (Fin 16)} {skIdx : Fin 16} {tr : ExecTrace}
    {stateIdx : Nat} {st : TRState} (hinv : BobActiveInv S g recvIdxs skIdx tr)
    (hst : ((DY.PersistentLocalState.getLocalState "bob" stateIdx : Traceful TRState).run tr).1 =
      some st)
    (hcur : isCurrentSnapshot tr stateIdx = true) :
    st.initiator = false ∧
    st.recv.map (fun c => gamma evictedI0 S g c.ratchetKey) = recvIdxs.map evictedPubOfIdx ∧
    evictedSecretIdx (clamp (gamma evictedI0 S g st.dhs)) = some skIdx := by
  obtain ⟨hrole, ⟨idxB, stB, hatB, hmaxB, hrecv, hdhs⟩, _⟩ := hinv
  obtain ⟨rfl, rfl⟩ := PeelAgreeKit.pin_current_snapshot hatB hmaxB hrole hst hcur
  exact ⟨hrole _ _ hatB, hrecv, hdhs⟩

theorem bobActiveInv_of_unique_new {S : OpaqueSymbolSemantics} {g : Ghost}
    {recvIdxs recvIdxs' : List (Fin 16)} {skIdx skIdx' : Fin 16} {tr tr' : ExecTrace}
    (hinv : BobActiveInv S g recvIdxs skIdx tr) (hle : tr ≤ tr')
    {idxB' : Nat} {stB' : TRState} (hge : tr.length ≤ idxB')
    (hat' : (tr'.at? idxB' : Option TRStEntry) = some ⟨⟨"bob", stB'⟩⟩)
    (huniq : ∀ j st, tr.length ≤ j →
      (tr'.at? j : Option TRStEntry) = some ⟨⟨"bob", st⟩⟩ → j = idxB' ∧ st = stB')
    (hinit' : stB'.initiator = false)
    (hrecv' : stB'.recv.map (fun c => gamma evictedI0 S g c.ratchetKey) =
      recvIdxs'.map evictedPubOfIdx)
    (hdhs' : evictedSecretIdx (clamp (gamma evictedI0 S g stB'.dhs)) = some skIdx') :
    BobActiveInv S g recvIdxs' skIdx' tr' := by
  obtain ⟨hrole, _, ⟨ek, hek, hek_eq⟩⟩ := hinv
  refine ⟨fun i st hat => ?_, ⟨idxB', stB', hat', fun j st hj hat => ?_, hrecv', hdhs'⟩,
    ⟨ek, bobDoneBaseKeys_mono hle hek, hek_eq⟩⟩
  · by_cases hlt : i < tr.length
    · rw [PeelAgreeKit.at?_of_le_lt hle hlt] at hat; exact hrole i st hat
    · obtain ⟨_, rfl⟩ := huniq i st (Nat.le_of_not_lt hlt) hat; exact hinit'
  · obtain ⟨hj_eq, _⟩ := huniq j st (by omega) hat; omega

theorem setRecvChain_map_ratchetKey (recv : List RecvChain) (c' : RecvChain) :
    (setRecvChain recv c').map (·.ratchetKey) = recv.map (·.ratchetKey) := by
  unfold setRecvChain
  induction recv with
  | nil => rfl
  | cons x xs ih =>
    dsimp only [List.map]; rw [ih]; split
    · next h => rw [beq_iff_eq.mp h]
    · rfl

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeTrace
