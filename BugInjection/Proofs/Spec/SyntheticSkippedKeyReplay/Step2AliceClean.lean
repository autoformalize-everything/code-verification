/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.Step2Trials
import BugInjection.Proofs.Spec.SyntheticRecvCommon.CleanTraceKit
import BugInjection.Proofs.Spec.SyntheticRecvCommon.CleanVisKit
import BugInjection.Proofs.Spec.SyntheticRecvCommon.EncMsgRepKit

/-!
# Clean 3-Call Alice Prefix Explanation & `m2Clean` Representation Membership
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay

open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (MachineEvent CliEvent RunEvent)
open DY DY.Libsignal.Composed DY.Libsignal.Composed.Refinement DY.Libsignal.Composed.Refinement.Cli
open DY.Libsignal.PQXDH.Refinement (PreKeyFields)
open Symbolic.Swarm.CREF
open Symbolic.BugInjection
open Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0 (compI0 compTag4 compSha256Rows)
open Symbolic.BugInjection.Proofs.Common.CompFitsSatisfiable
  (cliSetupMatchesPinned_satisfiable_of_plausible compHooks0 compRecordsI0)
open Symbolic.BugInjection.Proofs.Common443.CompI0Laws (compI0_kyberCorrectOn)
open ByteSpecs
open Symbolic.BugInjection.Proofs.Common443.CompRTag
open Symbolic.BugInjection.Proofs.Common443.CompRNbscTable
open Symbolic.BugInjection.Proofs.Common443.CompRI0ShaInj
open Symbolic.BugInjection.Proofs.Common443.CompRNbsc38MacKey
open Symbolic.BugInjection.Proofs.Common443.CompRPreKeyWire
open Symbolic.Swarm.COMPOSED
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CleanTraceKit
  (append_len le_append_of_le at?_mono at?_append_at isCurrentSnapshot_self isCurrentSnapshot_non
   t4_entry_facts)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CleanVisKit (t4_bundle_msgs)

@[expose] public section

attribute [local irreducible] Symbolic.BugInjection.hexBytes

noncomputable section Step2Part2D

open Symbolic.Swarm.COMPOSED
open DY.Libsignal.Composed
open Symbolic.Proofs.Tests.Shared.Composed
open Symbolic.Proofs.Tests.Shared.Composed.Runs
open ByteSpecs (hmacWith sha256With)
open _root_.Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0 (compTag4)
open _root_.Symbolic.BugInjection.Proofs.Common443.CompRNbscTable
open _root_.Symbolic.BugInjection.Proofs.Common443.CompRNbsc38MacKey

theorem setupTrace_r0_eq_t4 : setupTrace r0 = HonestSession.t4 := by
  rw [setupTrace_r0_eq]
  obtain ⟨h1, h2, h3, h4, _⟩ := t4_entry_facts
  rw [h4, h3, h2, h1]; rfl

theorem localEncTr_le (tr : ExecTrace) (me : Participant) (stIdx cl : Nat)
    (st : DY.Libsignal.TripleRatchet.TRState) (pqSalt : DY.Bytes) :
    tr ≤ localEncTr tr me stIdx cl st pqSalt := by
  unfold localEncTr; iterate 6 refine le_append_of_le ?_ _
  exact Trace.append_le _ _

theorem tr0_le_tr1Clean : setupTrace r0 ≤ tr1Clean := by
  unfold tr1Clean localAliceStartTr; iterate 8 refine le_append_of_le ?_ _
  exact Trace.append_le _ _

theorem tr1_le_tr2Clean (cl1 : Nat) : tr1Clean ≤ tr2Clean cl1 := localEncTr_le ..
theorem tr2_le_tr3Clean (cl1 cl2 : Nat) : tr2Clean cl1 ≤ tr3Clean cl1 cl2 := localEncTr_le ..

theorem hat25_tr1Clean :
    (tr1Clean.at? 25 : Option DY.Network.ExecEntryT) = some (CompTrace.NetE oClean.ek) := by
  unfold tr1Clean localAliceStartTr
  exact at?_mono (le_append_of_le (le_append_of_le (le_append_of_le (le_append_of_le
      (Trace.append_le _ _) _) _) _) _)
    (at?_append_at _ _ (by simp only [append_len, setupTrace_r0_len]))

theorem hat26_tr1Clean :
    (tr1Clean.at? 26 : Option DY.Network.ExecEntryT) = some (CompTrace.NetE oClean.ct) := by
  unfold tr1Clean localAliceStartTr
  exact at?_mono (le_append_of_le (le_append_of_le (le_append_of_le
      (Trace.append_le _ _) _) _) _)
    (at?_append_at _ _ (by simp only [append_len, setupTrace_r0_len]))

theorem hat44_tr3Clean (cl1 cl2 : Nat) :
    ((tr3Clean cl1 cl2).at? 44 : Option DY.Network.ExecEntryT) =
      some (CompTrace.NetE (m2Clean cl1 cl2)) := by
  unfold tr3Clean m2Clean coins2Clean localEncTr
  have h39 : 39 = (tr2Clean cl1).length + 1 := by rw [tr2Clean_len]
  have h38 : 38 = (tr2Clean cl1).length := (tr2Clean_len cl1).symm
  rw [h39, h38]; exact at?_append_at _ _ (by simp only [append_len, tr2Clean_len])

theorem stepsStateFaithful_ss3Clean (r : ProtocolSetup) (cl1 cl2 : Nat) :
    StepsStateFaithful r (ss3Clean cl1 cl2) := by
  intro i j si sj p k b hij hsi hsj hl1 _ hl2
  have hj_lt : j < 3 := by
    by_contra hge; rw [List.getElem?_eq_none (by simp [ss3Clean]; omega)] at hsj; cases hsj
  have hi : i = 0 ∨ i = 1 := by omega
  rcases hi with rfl | rfl
  · simp [ss3Clean, s0Clean, Step.stateLoad?] at hsi hl1; subst hsi; cases hl1
  · obtain rfl : j = 2 := by omega
    simp only [ss3Clean, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hsi hsj
    subst hsi hsj; simp [s1Clean, s2Clean, Step.stateLoad?] at hl1 hl2; omega

theorem cleanAddrBs_eq_serializeAddresses :
    cleanAddrBs = DY.Libsignal.Composed.Refinement.Cli.serializeAddresses
      ⟨DY.Libsignal.Composed.Refinement.Cli.aliceUuid, 1⟩
      ⟨DY.Libsignal.Composed.Refinement.Cli.bobUuid, 1⟩ := by
  decide +kernel

theorem stepView_s0Clean_eq :
    stepView s0Clean (setupTrace r0) (runWrapped ev0) =
      { kind := .recv,
        terms := [spkBPkClean, setupPublic r0 5, pqpkBClean, setupPublic r0 7],
        layout := .bundle, anchor := none } ::
      rngEntry (randTerm 22 32) ::
      (kyberCoinEntries (randTerm 23 32) ++
        [{ rngEntry (randTerm 24 32) with anchor := some 27 }]) := by
  unfold stepView
  simp only [s0Clean_runs.1, ↓reduceIte, s0Clean_runs.2]
  dsimp only [s0Clean]; unfold tr1Clean
  rw [exposures_localAliceStartTr, List.append_nil, aliceVis_localAliceStartTr, setupTrace_r0_len]
  obtain ⟨h14, h15, h20, h21⟩ := t4_bundle_msgs
  have hrec : received (setupTrace r0) [14, 15, 20, 21] =
      [spkBPkClean, setupPublic r0 5, pqpkBClean, setupPublic r0 7] := by
    rw [setupTrace_r0_eq_t4, setupPublic_r0_5, setupPublic_r0_7]
    simp only [received, List.filterMap_cons, List.filterMap_nil, h14, h15, h20, h21]; rfl
  change ({ kind := .recv, terms := received (setupTrace r0) [14, 15, 20, 21], layout := .bundle, anchor := none } : VisEntry) :: _ = _
  rw [hrec]

theorem stepView_s1Clean_eq (cl1 : Nat) :
    stepView (s1Clean cl1) tr1Clean (runWrapped ev1) =
      (⟨.pt, [randTerm 31 32], .single, none⟩ : VisEntry) ::
      (([(randTerm 32 cl1, cl1)].filter fun r => r.2 != 0).map (fun r => rngEntry r.1) ++
        [⟨.send, [oClean.ek, oClean.ct, m1Clean cl1], .preKeySend, none⟩]) := by
  unfold stepView; simp only [(s1Clean_runs cl1).1, ↓reduceIte, (s1Clean_runs cl1).2]
  dsimp only [s1Clean]; unfold tr2Clean
  rw [exposures_localEncTr, List.append_nil, newRandoms_localEncTr, tr1Clean_len,
    runWrapped_ev1_fast]
  unfold encDraws encSendEntry
  rw [lastSent_localEncTr, tr1Clean_len, pendingPreKey_tr1Clean]; rfl

theorem stepView_s2Clean_eq (cl1 cl2 : Nat) :
    stepView (s2Clean cl2) (tr2Clean cl1) (runWrapped ev2) =
      (⟨.pt, [randTerm 38 32], .single, none⟩ : VisEntry) ::
      (([(randTerm 39 cl2, cl2)].filter fun r => r.2 != 0).map (fun r => rngEntry r.1) ++
        [⟨.send, [oClean.ek, oClean.ct, m2Clean cl1 cl2], .preKeySend, none⟩]) := by
  unfold stepView; simp only [(s2Clean_runs cl1 cl2).1, ↓reduceIte, (s2Clean_runs cl1 cl2).2]
  dsimp only [s2Clean]; unfold tr3Clean
  rw [exposures_localEncTr, List.append_nil, newRandoms_localEncTr, tr2Clean_len,
    runWrapped_ev2_fast]
  unfold encDraws encSendEntry
  rw [lastSent_localEncTr, tr2Clean_len, pendingPreKey_tr2Clean]; rfl

private theorem gClean_rng_enc {g : Ghost} {v : VisEntry} {ts n idx cl : Nat} {m : DY.Bytes}
    (hcl : cl = 0 ∨ cl = 32 ∨ cl = 64)
    (h32 : ((gClean g).σ idx 32).length = 32) (h64 : ((gClean g).σ idx 64).length = 64)
    (hv : v ∈ (⟨.pt, [randTerm (idx - 1) 32], .single, none⟩ : VisEntry) ::
      (([(randTerm idx cl, cl)].filter fun r => r.2 != 0).map (fun r => rngEntry r.1) ++
        [⟨.send, [oClean.ek, oClean.ct, m], .preKeySend, none⟩]))
    (hkind : v.kind = .rng) (hne : n ≠ 0) (hmem : randTerm ts n ∈ v.terms) :
    ((gClean g).σ ts n).length = n := by
  simp only [List.mem_cons, List.mem_append, List.mem_map, List.mem_filter,
    List.not_mem_nil, or_false] at hv
  rcases hv with rfl | ⟨_, ⟨rfl, _⟩, rfl⟩ | rfl
  · cases hkind
  · simp only [rngEntry, List.mem_singleton] at hmem
    obtain ⟨rfl, rfl⟩ := randTerm_inj_loc hmem
    rcases hcl with rfl | rfl | rfl; exacts [absurd rfl hne, h32, h64]
  · cases hkind

theorem ghostWF_gClean_vis3Clean (g : Ghost) {cl1 cl2 : Nat}
    (hcl1 : cl1 = 0 ∨ cl1 = 32 ∨ cl1 = 64)
    (hcl2 : cl2 = 0 ∨ cl2 = 32 ∨ cl2 = 64) :
    GhostWF (gClean g) (vis3Clean cl1 cl2) := by
  refine ⟨?_, fun _ => Or.inr cleanAddrBs_eq_serializeAddresses, ?_⟩
  · intro v hv hkind ts n hne hmem
    unfold vis3Clean at hv
    rw [stepView_s0Clean_eq, stepView_s1Clean_eq, stepView_s2Clean_eq] at hv
    rcases List.mem_append.mp hv with hv01 | hv2
    · rcases List.mem_append.mp hv01 with hv0 | hv1
      · simp only [kyberCoinEntries, List.mem_cons, List.mem_append, List.mem_map,
          List.not_mem_nil, or_false] at hv0
        rcases hv0 with rfl | rfl | ⟨_, _, rfl⟩ | rfl
        · cases hkind
        · obtain ⟨rfl, rfl⟩ := randTerm_inj_loc (by simpa [rngEntry] using hmem)
          change (dagBytes 67).length = 32; decide +kernel
        · obtain ⟨rfl, rfl⟩ := randTerm_inj_loc (by simpa using hmem)
          change (dagBytes 69).length = 32; decide +kernel
        · obtain ⟨rfl, rfl⟩ := randTerm_inj_loc (by simpa [rngEntry] using hmem)
          change (dagBytes 72).length = 32; decide +kernel
      · exact gClean_rng_enc (idx := 32) hcl1 (by change (ev1.coins.take 32).length = 32; decide +kernel)
          (by change (ev1.coins.take 64).length = 64; decide +kernel) hv1 hkind hne hmem
    · exact gClean_rng_enc (idx := 39) hcl2 (by change (ev2.coins.take 32).length = 32; decide +kernel)
        (by change (ev2.coins.take 64).length = 64; decide +kernel) hv2 hkind hne hmem
  · intro v hv hkind
    refine ⟨fun _ _ _ _ _ _ _ => cleanAddrBs_eq_serializeAddresses, fun hwh => ?_⟩
    unfold vis3Clean at hv
    rw [stepView_s0Clean_eq, stepView_s1Clean_eq, stepView_s2Clean_eq] at hv
    simp only [kyberCoinEntries, List.mem_append, List.mem_cons, List.mem_map,
      List.not_mem_nil, or_false] at hv
    rcases hv with ((rfl | rfl | ⟨_, _, rfl⟩ | rfl) | (rfl | ⟨_, _, rfl⟩ | rfl)) |
        (rfl | ⟨_, _, rfl⟩ | rfl) <;> first | (cases hkind; done) | (dsimp only at hwh; cases hwh)

theorem forall2_append_loc {α β : Type _} {R : α → β → Prop}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h1 : List.Forall₂ R xs₁ ys₁) (h2 : List.Forall₂ R xs₂ ys₂) :
    List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h1 with
  | nil => exact h2
  | cons ha _ ih => exact .cons ha ih

theorem spqrHeaded_computeMac_false (mk a b w : DY.Bytes) :
    spqrHeaded (DY.Libsignal.TripleRatchet.computeMac mk a b w) = false :=
  Symbolic.BugInjection.Proofs.SyntheticRecvCommon.EncMsgRepKit.spqrHeaded_computeMac_false mk a b w

theorem isCurrentSnapshot_tr1Clean :
    DY.Libsignal.TripleRatchet.isCurrentSnapshot tr1Clean 30 = true := by
  unfold tr1Clean localAliceStartTr
  exact isCurrentSnapshot_self _ "alice" stA0Clean (by simp only [append_len, setupTrace_r0_len])

theorem isCurrentSnapshot_tr2Clean (cl1 : Nat) :
    DY.Libsignal.TripleRatchet.isCurrentSnapshot (tr2Clean cl1) 36 = true := by
  unfold tr2Clean localEncTr
  exact isCurrentSnapshot_non _ rfl
    (isCurrentSnapshot_self _ "alice" _ (by simp only [append_len, tr1Clean_len]))

theorem fitsCmd_s012Clean (cl1 cl2 : Nat) :
    s0Clean.FitsCmd ev0.cmd ∧ (s1Clean cl1).FitsCmd ev1.cmd ∧ (s2Clean cl2).FitsCmd ev2.cmd :=
  ⟨trivial, trivial, trivial⟩

theorem matchesSetupPeer_s012Clean {r : ProtocolSetup} (hp : FitsPins r) (cl1 cl2 : Nat) :
    s0Clean.MatchesSetupPeer r ∧ (s1Clean cl1).MatchesSetupPeer r ∧ (s2Clean cl2).MatchesSetupPeer r :=
  ⟨hp.hb.symm, trivial, trivial⟩

theorem ikASecBytes_eq_of_fits {r : ProtocolSetup} (hp : FitsPins r) :
    r.ikASecBytes = setup.aliceId := hp.hsec0

theorem localOk_s1Clean {cl1 : Nat} (hcl1 : cl1 = 0 ∨ cl1 = 32 ∨ cl1 = 64) :
    (s1Clean cl1).LocalOk tr1Clean :=
  ⟨hcl1, Or.inl (by unfold encryptOwnSpqrKeyIdx; rw [tr1Clean_len])⟩

theorem localOk_s2Clean (cl1 : Nat) {cl2 : Nat} (hcl2 : cl2 = 0 ∨ cl2 = 32 ∨ cl2 = 64) :
    (s2Clean cl2).LocalOk (tr2Clean cl1) :=
  ⟨hcl2, Or.inl (by unfold encryptOwnSpqrKeyIdx; rw [tr2Clean_len])⟩

theorem opkNamed_ev3_false {r : ProtocolSetup} : OpkNamed r ev3.input false :=
  ⟨p_c2, parsePreKeyWire_ev3, by simp only [Bool.false_eq_true, ↓reduceIte]; decide +kernel⟩

theorem stepsWF_ss3Clean {r : ProtocolSetup} (hp : FitsPins r)
    {cl1 cl2 : Nat} (hcl1 : cl1 = 0 ∨ cl1 = 32 ∨ cl1 = 64) (hcl2 : cl2 = 0 ∨ cl2 = 32 ∨ cl2 = 64) :
    StepsWF (ss3Clean cl1 cl2) (setupTrace r) := by
  rw [setupTrace_eq_of_fits hp]; unfold ss3Clean
  refine ⟨Symbolic.Proofs.Swarm.UA.BI.Step.stepIn_preCond_of
      DY.Libsignal.Composed.aliceStart.reachability
      ("alice", "bob", 4, 6, (⟨14, 15, 20, 21, none⟩ : DY.Libsignal.PQXDH.BundleHandles))
      (setupTrace r0) trivial, trivial, ?_⟩
  rw [s0Clean_runs.2]
  refine ⟨Symbolic.Proofs.Swarm.UA.BI.Step.stepIn_preCond_of
      DY.Libsignal.TripleRatchet.messageEncrypt.reachability
      ("alice", 30, cl1, 33) tr1Clean isCurrentSnapshot_tr1Clean, localOk_s1Clean hcl1, ?_⟩
  rw [(s1Clean_runs cl1).2]
  exact ⟨Symbolic.Proofs.Swarm.UA.BI.Step.stepIn_preCond_of
      DY.Libsignal.TripleRatchet.messageEncrypt.reachability
      ("alice", 36, cl2, 40) (tr2Clean cl1) (isCurrentSnapshot_tr2Clean cl1),
    localOk_s2Clean cl1 hcl2, trivial⟩

theorem attackerKnows_c2_tr3Clean (cl1 cl2 : Nat) :
    oClean.ek.AttackerKnows (tr3Clean cl1 cl2) ∧
    oClean.ct.AttackerKnows (tr3Clean cl1 cl2) ∧
    (m2Clean cl1 cl2).AttackerKnows (tr3Clean cl1 cl2) := by
  have h13 : tr1Clean ≤ tr3Clean cl1 cl2 :=
    Trace.le_trans _ _ _ (tr1_le_tr2Clean cl1) (tr2_le_tr3Clean cl1 cl2)
  exact ⟨DY.Trace.MessageSentAt_implies_AttackerKnows _ _ 25
      (by rw [DY.Trace.MessageSentAt_eq_1]; exact at?_mono h13 hat25_tr1Clean),
    DY.Trace.MessageSentAt_implies_AttackerKnows _ _ 26
      (by rw [DY.Trace.MessageSentAt_eq_1]; exact at?_mono h13 hat26_tr1Clean),
    DY.Trace.MessageSentAt_implies_AttackerKnows _ _ 44
      (by rw [DY.Trace.MessageSentAt_eq_1]; exact hat44_tr3Clean cl1 cl2)⟩

end Step2Part2D

end
end Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay
