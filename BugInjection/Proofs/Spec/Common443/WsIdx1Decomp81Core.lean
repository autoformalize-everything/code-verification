/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common443.WsIdx1Decomp81CoreAux
public import BugInjection.Proofs.Spec.Common443.CompPrefixInvFresh
public import BugInjection.Proofs.Spec.Common443.CompSetupSecrecy
public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.BobDone
public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.NoFull
public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.PtPrefixInv78a
public import BugInjection.Proofs.Spec.Common443.WsIdx1Decomp40
public import Symbolic.Proofs.Swarm.CREF.ModelBridge

@[expose] public section
set_option autoImplicit false
cref_hide_foreign_instances

namespace Symbolic.BugInjection.Proofs.Common443.WsIdx1Decomp81Core

open DY DY.Libsignal.Composed DY.Libsignal.Composed.Refinement DY.Libsignal.HwEvents
open Symbolic.Swarm.CREF Symbolic.Swarm.COMPOSED Symbolic.Swarm.COMPOSED.CompTrace
open Symbolic.BugInjection.Proofs.Common443.CompSetupSecrecy
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvStruct
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvEnc
open Symbolic.BugInjection.Proofs.Common443.CompPrefixInvBundle
open Symbolic.BugInjection.Disproofs.Hyp.FrozenSSC.Interp0
open Symbolic.BugInjection.Proofs.Common443
open DY.Libsignal (HwBytes)
open CryptoProofLib.Refinement (ExternInterpretation)

export Symbolic.BugInjection.Proofs.Common443.WsIdx1Decomp40
  (at?_trSt_encNextTr' runMoves_cons_fst₀ aliceStartState_ns_zero
   aliceStartState_pn_zero a_tr_eq)

export Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.PtPrefixInv78a
  (bobOutOf bobStartPreSkipTr bobFinalSt bobStartSkipTr bobStartTr
   bobStart_next_eq at?_pqSt_bobStartTr at?_trSt_bobStartTr at?_rnd_bobStartTr
   length_lt_bobStartTr gamma_rng_of_bobVis_forall2 bundle_pin_of_reachable)

theorem bobFinalSt_ns_eq {tr : ExecTrace} {a b : Participant}
    {kh : DY.Libsignal.PQXDH.BobKeyHandles} {regA : Nat}
    {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    (w : BobStartOk tr b a kh regA mh pqIdx spqrMsgIdx) :
    (bobFinalSt tr a w).ns = 0 := rfl

theorem bobFinalSt_pn_eq {tr : ExecTrace} {a b : Participant}
    {kh : DY.Libsignal.PQXDH.BobKeyHandles} {regA : Nat}
    {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    (w : BobStartOk tr b a kh regA mh pqIdx spqrMsgIdx) :
    (bobFinalSt tr a w).pn = 0 := rfl

theorem bobFinalSt_dhs_eq {tr : ExecTrace} {a b : Participant}
    {kh : DY.Libsignal.PQXDH.BobKeyHandles} {regA : Nat}
    {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles} {pqIdx : Nat} {spqrMsgIdx : UInt32}
    (w : BobStartOk tr b a kh regA mh pqIdx spqrMsgIdx) :
    (bobFinalSt tr a w).dhs = randTerm tr.length 32 := rfl

theorem encSt_ns_eq (tr : ExecTrace) (st : DY.Libsignal.TripleRatchet.TRState)
    (cl : Nat) : (encSt tr st cl).ns = st.ns + 1 := rfl

theorem encSt_pn_eq (tr : ExecTrace) (st : DY.Libsignal.TripleRatchet.TRState)
    (cl : Nat) : (encSt tr st cl).pn = st.pn := rfl

attribute [local irreducible] DY.Libsignal.Composed.reachability in
theorem pia_bundle_inv_of_reachable
    {i : ExternInterpretation} {r : Records} {S : Sem} {g : Ghost}
    {ms_pre : List Move} {tr : ExecTrace} {a b : Participant} {idS regB : Nat}
    {hb : DY.Libsignal.PQXDH.BundleHandles} {shown : Nat} {bun : HwBytes}
    {rs : List MachineEvent}
    (hNe : r.alice ≠ r.bob) (htr : tr = runTraceMoves r ms_pre)
    (hns : ∀ m ∈ ms_pre, m.isSetup = false)
    (hreach : (runTraceMoves r ms_pre).Reachable DY.Libsignal.Composed.reachability)
    (hnoleak : ∀ v ∈ runVis r ms_pre, v.kind ≠ .leak)
    (hnb : CompSetupSecrecy.NoBrk r ms_pre)
    (hpqSt : ∀ j : Nat,
      (tr.at? j : Option PQXDHStEntry) = ((setupTrace r).at? j : Option PQXDHStEntry))
    (hdone : (eventIdx isAliceDone tr
      ((Move.aliceStart a b idS regB hb shown).next tr)).isSome = true)
    (hm_vis : List.Forall₂ (EventMatchesEntry i r S g) (.recv bun :: rs)
      (aliceVis tr ((Move.aliceStart a b idS regB hb shown).next tr) hb))
    (hbun4 : bun[4]? ≠ some 1#8) :
    let m := Move.aliceStart a b idS regB hb shown
    regB = 6 ∧ b = r.bob ∧ hb.opk = none ∧ bun[4]? = some 0#8 ∧
    ∃ (ikA : DY.Bytes),
      ((idS = 4 ∧ a = r.alice ∧ ikA = setupSecret r 0) ∨
        (idS = 9 ∧ a = r.bob ∧ ikA = setupSecret r 1)) ∧
      m.next tr = CompPrefixInvAlice.iniAliceStartTr tr a r.bob
        (CompPrefixInvAlice.iniAliceOut tr ikA (setupPublic r 2)
          (setupPublic r 4) (setupPublic r 6) none) := by
  obtain ⟨ikA, ikB, vkB, spk, spkSig, pqpk, pqpkSig, opk, honest,
    hstA, hregB, hspk, hspkSig, hpq, hpqSig, hv1, hv2, hopk, _, _, hnext⟩ :=
    CompPrefixInvAlice.aliceStart_inv_of_isAliceDone hdone
  obtain ⟨hhb_opk, hopk_eq, _, hbun0⟩ :=
    CompPrefixInvAlice.hb_opk_eq_none_of_bun_byte4
      hspk hspkSig hpq hpqSig hopk hm_vis hbun4
  obtain ⟨hregB_eq, hb_eq, hikB_eq, _, _, hspk_eq, hpq_eq⟩ :=
    bundle_pin_of_reachable hNe hns hreach hnoleak hnb
      (htr ▸ hregB) (htr ▸ hspkSig) (htr ▸ hpqSig) hv1 hv2
  subst hb_eq
  rw [hikB_eq, hspk_eq, hpq_eq, hopk_eq] at hnext
  have hstA_setup :
      PQXDHStoredAt (setupTrace r) a { kind := .identity, sk := ikA } idS := by
    unfold PQXDHStoredAt at hstA ⊢
    rw [← hpqSt idS]
    exact hstA
  exact ⟨hregB_eq, rfl, hhb_opk, hbun0, ikA,
    CompPrefixInvBundle.setupTrace_pqxdhStoredAt_identity hNe hstA_setup, hnext⟩

open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.TraceFacts in
theorem take40_split_not_knownBaseKey
    {i : ExternInterpretation} {r : Records} {S : Sem} {g : Ghost}
    {ms : List Move} {p : PreKeyFields} {b1 b2 : List MachineEvent}
    (hc1 : DY.Libsignal.Composed.Refinement.Cli.CoinSplit
      [.pt (ptAt 35), .rng (rngAt 36), .send (sendAt 37)] b1)
    (hc2 : DY.Libsignal.Composed.Refinement.Cli.CoinSplit
      WsIdx1CensusDefs.seg38SplitSrc b2)
    (hmp : Symbolic.Swarm.CREF.MatchedPrefix i r S g ms ((seg 0 35 ++ b1) ++ b2)) :
    ¬ KnownBaseKey i r S g ms p := by
  obtain ⟨pieces, _, _, rfl⟩ := CliCoinSplit.coinSplit_send_exit0_inv hc1
  obtain ⟨pieces₂, _, _, rfl⟩ := CliCoinSplit.coinSplit_send_exit0_inv hc2
  have htail :
      ∀ e ∈ pieces.map MachineEvent.rng ++ [MachineEvent.send (sendAt 37)],
        eventKind e = .rng ∨ eventKind e = .send := by
    intro e he
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at he
    rcases he with ⟨_, _, rfl⟩ | rfl <;> simp [eventKind]
  have htail₂ :
      ∀ e ∈ pieces₂.map MachineEvent.rng ++
          [MachineEvent.send (WsIdx1CensusDefs.sendAt 39)],
        eventKind e = .rng ∨ eventKind e = .send := by
    intro e he
    simp only [List.mem_append, List.mem_map, List.mem_singleton] at he
    rcases he with ⟨_, _, rfl⟩ | rfl <;> simp [eventKind]
  have h38 : ∀ ms₃₈,
      Symbolic.Swarm.CREF.MatchedPrefix i r S g ms₃₈
        (seg 0 35 ++
          (.pt (ptAt 35) :: (pieces.map MachineEvent.rng ++ [.send (sendAt 37)]))) →
      AllBobDone (fun _ => False) (runTraceMoves r ms₃₈) :=
    fun ms₃₈ hmp₃₈ =>
      Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.BobDone.allBobDone_matchedPrefix_send_tail
        htail
        (fun ms₃₅ h35 =>
          Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.BobDone.take35_allBobDone
            (by rw [take35_eq, List.nil_append]; exact h35))
        hmp₃₈
  exact not_knownBaseKey_of_allBobDone_false
    (Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.BobDone.allBobDone_matchedPrefix_send_tail
      htail₂ h38 hmp)

theorem at?_pqSt_iniAliceStartTr (tr : ExecTrace) (a b : Participant)
    (o : DY.Libsignal.PQXDH.AliceHandshakeOut) (j : Nat) :
    ((iniAliceStartTr tr a b o).at? j : Option PQXDHStEntry) =
      (tr.at? j : Option PQXDHStEntry) := by
  unfold iniAliceStartTr
  dsimp only
  rw [CompPrefixInvAlice.at?_append_other_eq _ (TRStE _ _) rfl,
    CompPrefixInvAlice.at?_append_other_eq _ (CEvE _) rfl,
    CompPrefixInvAlice.at?_append_other_eq _ (TREvE _) rfl,
    CompPrefixInvAlice.at?_append_other_eq _ (PQEvE _) rfl,
    CompPrefixInvAlice.at?_append_other_eq _ (NetE _) rfl,
    CompPrefixInvAlice.at?_append_other_eq _ (NetE _) rfl,
    CompPrefixInvAlice.at?_append_other_eq _ (RndE _) rfl,
    CompPrefixInvAlice.at?_append_other_eq _ (RndE _) rfl,
    CompPrefixInvAlice.at?_append_other_eq _ (RndE _) rfl]

theorem at?_pqSt_aliceStartTrOfOut (tr : ExecTrace) (a b : Participant)
    (o : DY.Libsignal.PQXDH.AliceHandshakeOut) (j : Nat) :
    ((aliceStartTrOfOut tr a b o).at? j : Option PQXDHStEntry) =
      (tr.at? j : Option PQXDHStEntry) :=
  at?_pqSt_iniAliceStartTr tr a b o j

theorem at?_pqSt_encNextTr (tr₂ : ExecTrace) (me : Participant) (sIdx : Nat)
    (stA : DY.Libsignal.TripleRatchet.TRState) (cl pq j : Nat) :
    ((encNextTr tr₂ me sIdx stA cl pq).at? j : Option PQXDHStEntry) =
      (tr₂.at? j : Option PQXDHStEntry) := by
  unfold encNextTr encPreSaltTr
  dsimp only
  rw [CompPrefixInvAlice.at?_append_other_eq _ (NetE _) rfl,
    CompPrefixInvAlice.at?_append_other_eq _ (TRStE _ _) rfl,
    CompPrefixInvAlice.at?_append_other_eq _ (TREvE _) rfl,
    CompPrefixInvAlice.at?_append_other_eq _ (TREvE _) rfl,
    CompPrefixInvAlice.at?_append_other_eq _ (NetE _) rfl,
    CompPrefixInvAlice.at?_append_other_eq _ (RndE _) rfl,
    CompPrefixInvAlice.at?_append_other_eq _ (RndE _) rfl]

theorem prefix_hyps_of_modelRun {r : Records} {ms P Q : List Move}
    (hrun : ModelRun r ms) (hms : ms = P ++ Q) :
    (∀ m ∈ P, m.isSetup = false) ∧ MovesAnchored P (setupTrace r) := by
  obtain ⟨_, hns, ⟨_, hanc, _⟩, _, _⟩ := hrun
  rw [hms, b5_movesAnchored_append] at hanc
  exact ⟨fun m hm => hns m (hms ▸ List.mem_append_left _ hm), hanc.1⟩

theorem at?_pqSt_of_movesFrom_invisible {tr : ExecTrace} {δ : List Move}
    (hs : ∀ m ∈ δ, m.isSetup = false) (ha : MovesAnchored δ tr)
    (hδ : MovesFrom InvisibleNoEffect tr δ) (j : Nat) :
    (((runMoves δ tr).1).at? j : Option PQXDHStEntry) =
      (tr.at? j : Option PQXDHStEntry) := by
  induction δ generalizing tr with
  | nil => rfl
  | cons m δ ih =>
    simp only [runMoves]
    rw [ih (fun m' hm' => hs m' (List.mem_cons_of_mem _ hm')) ha.2 hδ.2]
    rcases CompPrefixInvBundle.next_of_isSetup_false_vis_nil
        (hs m (List.mem_cons_self ..)) ha.1 hδ.1.1 with
      h | ⟨t, h⟩ | ⟨ev, h⟩
    · rw [h]
    · rw [h, CompPrefixInvAlice.at?_append_other_eq tr
        (⟨t⟩ : DY.Network.ExecEntryT) rfl j]
    · rw [h, CompPrefixInvAlice.at?_append_other_eq tr
        (⟨ev⟩ : DY.ProtocolEvent.ExecEntryT DY.Libsignal.PQXDH.PQXDHEvent) rfl j]

theorem at?_pqSt_step {tr tr' : ExecTrace} {δ rest : List Move} {m : Move}
    (hs : ∀ x ∈ δ ++ m :: rest, x.isSetup = false)
    (ha : MovesAnchored (δ ++ m :: rest) tr)
    (hδ : MovesFrom InvisibleNoEffect tr δ) (htr' : tr' = (runMoves δ tr).1) :
    (∀ j, (tr'.at? j : Option PQXDHStEntry) = (tr.at? j : Option PQXDHStEntry)) ∧
      (∀ x ∈ rest, x.isSetup = false) ∧ MovesAnchored rest (m.next tr') := by
  rw [b5_movesAnchored_append, ← htr'] at ha
  refine ⟨fun j => ?_,
    fun x hx => hs x (List.mem_append_right _ (List.mem_cons_of_mem _ hx)), ha.2.2⟩
  rw [htr']
  exact at?_pqSt_of_movesFrom_invisible
    (fun x hx => hs x (List.mem_append_left _ hx)) ha.1 hδ j

theorem at?_pqSt_tr4_of_chain {r : Records} {pre₀ mid₁ mid₂ mid₃ mid₄ : List Move}
    {m₀ m₁ m₂ m₃ : Move} {tr₁ tr₂ tr₃ tr_bob tr₄ : ExecTrace}
    {o₁ : DY.Libsignal.PQXDH.AliceHandshakeOut}
    {stA₁ : DY.Libsignal.TripleRatchet.TRState} {cl₁ cl₂ : Nat}
    {b_bob a_bob : Participant} {kh : DY.Libsignal.PQXDH.BobKeyHandles}
    {regIdxA : Nat} {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles}
    {pqIdx : Nat} {spqrMsgIdx : UInt32}
    (w_bob : BobStartOk tr_bob b_bob a_bob kh regIdxA mh pqIdx spqrMsgIdx)
    (hs₀ : ∀ x ∈ pre₀ ++ (m₀ :: (mid₁ ++ (m₁ :: (mid₂ ++ (m₂ :: (mid₃ ++
      (m₃ :: mid₄))))))), x.isSetup = false)
    (ha₀ : MovesAnchored
      (pre₀ ++ (m₀ :: (mid₁ ++ (m₁ :: (mid₂ ++ (m₂ :: (mid₃ ++ (m₃ :: mid₄))))))))
      (setupTrace r))
    (htr₁ : tr₁ = (runMoves pre₀ (setupTrace r)).1)
    (htr₂ : tr₂ = (runMoves mid₁ (m₀.next tr₁)).1)
    (htr₃ : tr₃ = (runMoves mid₂ (m₁.next tr₂)).1)
    (htr_bob : tr_bob = (runMoves mid₃ (m₂.next tr₃)).1)
    (htr₄ : tr₄ = (runMoves mid₄ (m₃.next tr_bob)).1)
    (hm₀ : m₀.next tr₁ = aliceStartTrOfOut tr₁ r.alice r.bob o₁)
    (hE₁ : m₁.next tr₂ =
      encNextTr tr₂ r.alice (tr₁.length + 8) stA₁ cl₁ (tr₂.length + 2))
    (hE₂ : m₂.next tr₃ =
      encNextTr tr₃ r.alice (tr₂.length + 5) (encSt tr₂ stA₁ cl₁) cl₂
        (tr₃.length + 2))
    (hnext_bob : m₃.next tr_bob = bobStartTr tr_bob b_bob a_bob w_bob)
    (hpre₀ : MovesFrom InvisibleNoEffect (setupTrace r) pre₀)
    (hmid₁ : MovesFrom InvisibleNoEffect (m₀.next tr₁) mid₁)
    (hmid₂ : MovesFrom InvisibleNoEffect (m₁.next tr₂) mid₂)
    (hmid₃ : MovesFrom InvisibleNoEffect (m₂.next tr₃) mid₃)
    (hmid₄ : MovesFrom InvisibleNoEffect (m₃.next tr_bob) mid₄) (j : Nat) :
    (tr₄.at? j : Option PQXDHStEntry) =
      ((setupTrace r).at? j : Option PQXDHStEntry) := by
  obtain ⟨hpq₁, hs₁, ha₁⟩ := at?_pqSt_step hs₀ ha₀ hpre₀ htr₁
  obtain ⟨hpq₂, hs₂, ha₂⟩ := at?_pqSt_step hs₁ ha₁ hmid₁ htr₂
  obtain ⟨hpq₃, hs₃, ha₃⟩ := at?_pqSt_step hs₂ ha₂ hmid₂ htr₃
  obtain ⟨hpq_bob, hs₄, ha₄⟩ := at?_pqSt_step hs₃ ha₃ hmid₃ htr_bob
  have hpq₄ :
      (tr₄.at? j : Option PQXDHStEntry) =
        ((m₃.next tr_bob).at? j : Option PQXDHStEntry) := by
    rw [htr₄]
    exact at?_pqSt_of_movesFrom_invisible hs₄ ha₄ hmid₄ j
  rw [hpq₄, hnext_bob, at?_pqSt_bobStartTr w_bob j, hpq_bob j, hE₂,
    at?_pqSt_encNextTr _ _ _ _ _ _ j, hpq₃ j, hE₁,
    at?_pqSt_encNextTr _ _ _ _ _ _ j, hpq₂ j, hm₀,
    at?_pqSt_aliceStartTrOfOut _ _ _ _ j, hpq₁ j]

theorem a_out_eq : @CompPrefixInvAlice.iniAliceOut = @CompTrace.aliceOut := rfl

theorem a_st_eq :
    @CompPrefixInvAlice.iniAliceStartState =
      @CompPrefixInvBundle.aliceStartState := rfl

theorem at?_trSt_tr4_of_chain {r : Records} {pre₀ mid₁ mid₂ mid₃ mid₄ : List Move}
    {m₀ m₁ m₂ m₃ : Move} {tr₁ tr₂ tr₃ tr_bob tr₄ : ExecTrace}
    {o₁ : DY.Libsignal.PQXDH.AliceHandshakeOut}
    {stA₁ : DY.Libsignal.TripleRatchet.TRState} {cl₁ cl₂ : Nat}
    {b_bob a_bob : Participant} {kh : DY.Libsignal.PQXDH.BobKeyHandles}
    {regIdxA : Nat} {mh : DY.Libsignal.PQXDH.PreKeyMsgHandles}
    {pqIdx : Nat} {spqrMsgIdx : UInt32}
    (w_bob : BobStartOk tr_bob b_bob a_bob kh regIdxA mh pqIdx spqrMsgIdx)
    (htr₁ : tr₁ = (runMoves pre₀ (setupTrace r)).1)
    (hstA₁ : stA₁ = aliceStartState tr₁ r.bob o₁)
    (htr₂ : tr₂ = (runMoves mid₁ (m₀.next tr₁)).1)
    (htr₃ : tr₃ = (runMoves mid₂ (m₁.next tr₂)).1)
    (htr_bob : tr_bob = (runMoves mid₃ (m₂.next tr₃)).1)
    (htr₄ : tr₄ = (runMoves mid₄ (m₃.next tr_bob)).1)
    (hm₀ : m₀.next tr₁ = aliceStartTrOfOut tr₁ r.alice r.bob o₁)
    (hE₁ : m₁.next tr₂ =
      encNextTr tr₂ r.alice (tr₁.length + 8) stA₁ cl₁ (tr₂.length + 2))
    (hE₂ : m₂.next tr₃ =
      encNextTr tr₃ r.alice (tr₂.length + 5) (encSt tr₂ stA₁ cl₁) cl₂
        (tr₃.length + 2))
    (hnext_bob : m₃.next tr_bob = bobStartTr tr_bob b_bob a_bob w_bob)
    (hpre₀ : MovesFrom InvisibleNoEffect (setupTrace r) pre₀)
    (hmid₁ : MovesFrom InvisibleNoEffect (m₀.next tr₁) mid₁)
    (hmid₂ : MovesFrom InvisibleNoEffect (m₁.next tr₂) mid₂)
    (hmid₃ : MovesFrom InvisibleNoEffect (m₂.next tr₃) mid₃)
    (hmid₄ : MovesFrom InvisibleNoEffect (m₃.next tr_bob) mid₄) (j : Nat) :
    (tr₄.at? j : Option TRStEntry) =
      if j = (bobStartTr tr_bob b_bob a_bob w_bob).length - 1 then
        some (TRStE b_bob (bobFinalSt tr_bob a_bob w_bob))
      else if j = tr₃.length + 5 then
        some (TRStE r.alice (encSt tr₃ (encSt tr₂ stA₁ cl₁) cl₂))
      else if j = tr₂.length + 5 then
        some (TRStE r.alice (encSt tr₂ stA₁ cl₁))
      else if j = tr₁.length + 8 then
        some (TRStE r.alice stA₁)
      else none := by
  have hntr₁ : NoTRState tr₁ := by
    rw [htr₁]
    exact noTRState_of_movesFrom_invisibleNoEffect (noTRState_setupTrace r) hpre₀
  have h0 : ((aliceStartTrOfOut tr₁ r.alice r.bob o₁).at? j : Option TRStEntry) =
      if j = tr₁.length + 8 then some (TRStE r.alice stA₁) else none := by
    rw [← a_tr_eq, hstA₁, ← a_st_eq]
    exact at?_trSt_iniAliceStartTr_of_noTRState hntr₁ r.alice r.bob o₁ j
  have hat_tr_bob : (tr_bob.at? j : Option TRStEntry) =
      if j = tr₃.length + 5 then
        some (TRStE r.alice (encSt tr₃ (encSt tr₂ stA₁ cl₁) cl₂))
      else if j = tr₂.length + 5 then
        some (TRStE r.alice (encSt tr₂ stA₁ cl₁))
      else if j = tr₁.length + 8 then
        some (TRStE r.alice stA₁)
      else none := by
    rw [htr_bob, at?_trSt_of_movesFrom_invisibleNoEffect hmid₃, hE₂,
      at?_trSt_encNextTr', htr₃, at?_trSt_of_movesFrom_invisibleNoEffect hmid₂,
      hE₁, at?_trSt_encNextTr', htr₂,
      at?_trSt_of_movesFrom_invisibleNoEffect hmid₁, hm₀, h0]
  rw [htr₄, at?_trSt_of_movesFrom_invisibleNoEffect hmid₄, hnext_bob,
    at?_trSt_bobStartTr w_bob, hat_tr_bob]

theorem coinSplit_send_no_leak {pt c w : HwBytes} {b : List MachineEvent}
    (hc : DY.Libsignal.Composed.Refinement.Cli.CoinSplit
      [.pt pt, .rng c, .send w] b) :
    ∀ e ∈ b, eventKind e ≠ .leak := by
  obtain ⟨pieces, _, _, rfl⟩ := CliCoinSplit.coinSplit_send_exit0_inv hc
  intro e he
  simp only [List.mem_cons, List.mem_append, List.mem_map,
    List.not_mem_nil, or_false] at he
  rcases he with rfl | ⟨_, _, rfl⟩ | rfl <;> nofun

open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.TraceFacts in
theorem seg_no_leak (k n : Nat) : ∀ e ∈ seg k n, eventKind e ≠ .leak :=
  fun e he =>
    Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.NoFull.trace_no_leak e
      (List.mem_of_mem_drop (List.mem_of_mem_take he))

open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.TraceFacts in
theorem split81_no_leak {b1 b2 b5 : List MachineEvent}
    (hc1 : DY.Libsignal.Composed.Refinement.Cli.CoinSplit
      [.pt (ptAt 35), .rng (rngAt 36), .send (sendAt 37)] b1)
    (hc2 : DY.Libsignal.Composed.Refinement.Cli.CoinSplit
      WsIdx1CensusDefs.seg38SplitSrc b2)
    (hc5 : DY.Libsignal.Composed.Refinement.Cli.CoinSplit
      [.pt (ptAt 78), .rng (rngAt 79), .send (sendAt 80)] b5) :
    ∀ e ∈ (((((seg 0 35 ++ b1) ++ b2) ++ seg 40 3) ++ seg 43 35) ++ b5),
      eventKind e ≠ .leak := by
  intro e he
  simp only [List.mem_append] at he
  rcases he with (((((h | h) | h) | h) | h) | h)
  · exact seg_no_leak 0 35 e h
  · exact coinSplit_send_no_leak hc1 e h
  · exact coinSplit_send_no_leak hc2 e h
  · exact seg_no_leak 40 3 e h
  · exact seg_no_leak 43 35 e h
  · exact coinSplit_send_no_leak hc5 e h

end Symbolic.BugInjection.Proofs.Common443.WsIdx1Decomp81Core
