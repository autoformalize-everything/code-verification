/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticKeepOpk.RecvNoCollision.CleanPrefixB
public import BugInjection.Proofs.Spec.SyntheticKeepOpk.RecvNoCollision.MemoCheck
import Symbolic.Proofs.Swarm.CREF.BobRecBaseKeyStart
import Symbolic.Proofs.Swarm.CREF.SendWire.ModelSteps
import Symbolic.Proofs.Swarm.UA.XlateSteps
import Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollisionAux

/-!
# Clean-Prefix Step Agreement and Clean `Explains` (`CleanPrefixC.lean`)

1. Re-exports `alice_draws_pin` and `DrawsMatch` helpers from `PeelAgreeKit` / `EncMsgRepKit`.
2. `alice_init_agree` (Calls 0 & 3), `alice_send_agree` (Calls 1 & 4), `bob_call2_preserve`.
3. Clean `RunMatches` and `explains_ssClean_2` / `explains_ssClean_5`.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanPrefixC

open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (Bytes Participant ExecTrace)
open DY.DiffieHellman (dhPk)
open DY.PQKem (kemPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH (AliceHandshakeOut PQXDHEvent)
open DY.Libsignal.TripleRatchet (TRState)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup OpaqueSymbolSemantics Ghost Step VisEntry BundlePreKeyIds
   gamma slice ecKey pubBytes secretBytes preKeyWire setupTrace setupPublic runTrace runSteps
   stepView received pendingPreKey rngEntry kyberCoinEntries randTerm
   GhostAndSemMatchSetup GhostWF DrawsMatch OutputsMatch RunMatches Explains
   runWrapped inputKind nextBundleIds)
open Symbolic.BugInjection (cliCompShape)
open Symbolic.Swarm.COMPOSED.CompTrace (TRStEntry TRStE RndE)
open Symbolic.Swarm.CREF
  (bks_stored_of_getLocalState aliceStartState aliceStartTrOfOut length_aliceStartTrOfOut)
open Symbolic.Swarm.CREF.TR (gamma_rand gamma_dhPk)
open Symbolic.Proofs.Swarm.UA.XlateSteps (stepIn_next)
open Symbolic.Proofs.Tests.Shared.Composed.Runs
  (rnd encMsg encSig parse_encMsg aliceOutOpk aliceSt StT)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession
  (ikA ikB spkB pqskB opkB spkNonce pqNonce oOpk)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RealSetup (keepOpkCompFitsRealPinned)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.RealTableBridge (RealSpqrMatch)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.WitnessParse
  (w0 trace0 ev trace0_take_succ ev0_cmd_and_exit ev3_cmd_and_exit ev3_in_eq_ev0
   ev0_bundle_base nextBundleIds_ev1 nextBundleIds_ev2 nextBundleIds_ev4
   ev0_coins_base ev3_coins_base ev1_facts ev2_facts ev4_facts ev2_pt_eq_ev1 p2 parse_ev2)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanTrace
  (ValidCoinLens setupTrace_eq_t4Opk encTrGen append_len ssClean ssClean_succ
   s0Clean s1Clean s2Clean s3Clean s4Clean pt0Clean m0Clean o2Clean m1Clean
   s0_next_ok s1_next_ok s2_next_ok s3_next_ok s4_next_ok
   runTrace_ssClean_eqs modelRunWF_ssClean)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanVis
  (visClean visClean_succ stepView_s0 stepView_s1 stepView_s2 stepView_s3 stepView_s4
   encSendList encTrGen_stepView_ok)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanGhost
  (r_facts_of_fit setupRandomsAt_of_fit pqAddrBytes gClean gClean_addr
   gClean_sigma_lt26 gClean_sigma_26 gClean_sigma_27 gClean_sigma_28
   gClean_sigma_35 gClean_sigma_36 gClean_sigma_42
   gClean_sigma_52 gClean_sigma_53 gClean_sigma_54 gClean_sigma_61 gClean_sigma_62
   ghostAndSemMatchSetup_gClean ghostWF_visClean ev0_bundle_opk_spk gamma_dhPk_ts)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PeelAgreeKit
  (stateBytesAgree_encrypt PeeledCall)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanPrefixB
  (stateBytesAgree_aliceStartOpk sendCallOf stepCoinLen
   PkiUnchanged pkiUnchanged_runSteps_network pkiUnchanged_step_party pki_pin_st pki_pin_reg
   noNewPartyState_runSteps_network noNewPartyState_step_other
   HSSidBound hsSidBound_runSteps_network hsSidBound_aliceStartTrOfOut
   hsSidBound_encTrGen hsSidBound_step_other
   sessionAliceDone_aliceStartTrOfOut pendingPreKey_eq_of_sessionAliceDone
   ActiveAliceSt activeAliceSt_pin_state activeAliceSt_init activeAliceSt_runSteps_network
   aliceAllInit_encTrGen at?_of_le_lt)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.MemoCheck (cleanPreKeyRep_2_mem)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon

attribute [local irreducible] WitnessParse.ev

/-! ## 1. `alice_draws_pin` and Setup Key Agreement -/

abbrev alice_draws_pin := @PeelAgreeKit.alice_draws_pin

theorem gamma_setup_rnd_eq {iw : cliCompShape.Interp}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    (cls : Nat → Nat) {ts n : Nat}
    (hfit : keepOpkCompFitsRealPinned iw r) (hCompat : GhostAndSemMatchSetup iw.1 r S g)
    (hmem : (ts, n) ∈ [(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64), (22, 32)])
    (hn : n ≠ 0) :
    gamma iw.1 S g (rnd ts n) = gamma iw.1 S (gClean r cls) (rnd ts n) := by
  have hmem' : (ts, n) ∈ DY.Libsignal.Composed.Refinement.setupRandomsAt r :=
    (setupRandomsAt_of_fit hfit) ▸ hmem
  have hlt : ts < 26 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      decide
  unfold rnd; rw [gamma_rand, gamma_rand]; simp only [hn, ↓reduceIte]
  exact (hCompat.1 (ts, n) hmem').trans (gClean_sigma_lt26 r cls hlt).symm

theorem gamma_kemPk_pqskB_eq {iw : cliCompShape.Interp}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    (hfit : keepOpkCompFitsRealPinned iw r) (hCompat : GhostAndSemMatchSetup iw.1 r S g) :
    gamma iw.1 S g (kemPk pqskB) = w0.kyberPk := by
  have hf := r_facts_of_fit hfit
  have h6 : r.opaqueBytes (setupPublic r 6) = gamma iw.1 S g (setupPublic r 6) :=
    (hCompat.2.1 r.pqpkPubTerm (by simp)).symm
  rw [hf.pub6_eq, Symbolic.Swarm.CREF.b1_setupPublic_6 r (by rw [hf.alice_eq, hf.bob_eq]; decide)] at h6
  exact h6.symm

theorem gamma_kemPk_pqskB_gClean {iw : cliCompShape.Interp}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} (cls : Nat → Nat)
    (hfit : keepOpkCompFitsRealPinned iw r) (hCompat : GhostAndSemMatchSetup iw.1 r S g) :
    gamma iw.1 S (gClean r cls) (kemPk pqskB) = w0.kyberPk :=
  gamma_kemPk_pqskB_eq hfit (ghostAndSemMatchSetup_gClean cls hfit hCompat)

/-! ## 2. Unified `alice_init_agree` (Calls 0 & 3), `alice_send_agree` (Calls 1 & 4), `bob_call2_preserve` -/

theorem alice_init_agree {iw : cliCompShape.Interp}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {visAll : List VisEntry} (cls : Nat → Nat)
    {callIdx : Nat} {tr trClean : ExecTrace} {dhsClean : Bytes} {kyberEnt : HwBytes}
    {initIds : Option BundlePreKeyIds} {c : PeeledCall}
    (hfit : keepOpkCompFitsRealPinned iw r) (hCompat : GhostAndSemMatchSetup iw.1 r S g)
    (hgwf : GhostWF g visAll) (hpki : PkiUnchanged tr) (hSid : HSSidBound tr)
    (hrole : ∀ i st, (tr.at? i : Option TRStEntry) = some ⟨⟨"alice", st⟩⟩ → st.initiator = true)
    (he_cmd : (ev callIdx).party = "alice" ∧
      (ev callIdx).cmd = .init ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ "bundle" ∧
      (ev callIdx).exit = some (0, []))
    (he_in : (ev callIdx).input = (ev 0).input)
    (he_ids : nextBundleIds initIds (ev callIdx) = some (some 3#32, 7#32, 9#32))
    (hcoins : (ev callIdx).coins.length = 192 ∧ kyberEnt.length = 32 ∧
      (∀ j < 32, kyberEnt[j]? = ((ev callIdx).coins.drop (32 + 4 * j)).head?))
    (hsig0 : (gClean r cls).σ trClean.length 32 = slice (ev callIdx).coins 0 32)
    (hsig1 : (gClean r cls).σ (trClean.length + 1) 32 = kyberEnt)
    (hdhs_eq : dhsClean = rnd (trClean.length + 2) 32)
    (hsig2 : (gClean r cls).σ (trClean.length + 2) 32 = slice (ev callIdx).coins 160 32)
    (hnet : ∀ x ∈ c.pre, ∃ msg, x = .network msg)
    (hrm : RunMatches iw.1 r S g (runSteps c.pre tr) c.s (ev callIdx) c.v initIds)
    (hsub : ∀ w ∈ c.v, w ∈ visAll) :
    let tr₁ := c.s.next (runSteps c.pre tr)
    let o_cl := aliceOutOpk trClean ikA (dhPk ikB) (dhPk spkB) (kemPk pqskB) (dhPk opkB)
    let st_cl := aliceSt "bob" o_cl dhsClean
    ∃ ek0 ct0 : Bytes,
      gamma iw.1 S g ek0 = gamma iw.1 S (gClean r cls) o_cl.ek ∧
      gamma iw.1 S g ct0 = gamma iw.1 S (gClean r cls) o_cl.ct ∧
      PkiUnchanged tr₁ ∧ HSSidBound tr₁ ∧
      ActiveAliceSt iw.1 S g (gClean r cls) ek0 ct0 st_cl tr₁ ∧
      nextBundleIds initIds (ev callIdx) = some (some 3#32, 7#32, 9#32) ∧
      ∃ o_ss : AliceHandshakeOut,
        tr₁ = aliceStartTrOfOut (runSteps c.pre tr) "alice" "bob" o_ss ∧
        o_ss = Symbolic.Swarm.COMPOSED.CompTrace.aliceOut (runSteps c.pre tr)
          ikA (dhPk ikB) o_ss.spk o_ss.pqpk o_ss.opk ∧
        gamma iw.1 S g o_ss.pqpk = w0.kyberPk := by
  set tr₀ := runSteps c.pre tr; have hf := r_facts_of_fit hfit
  have hpki₀ := pkiUnchanged_runSteps_network c.pre hnet hpki
  have hSid₀ := hsSidBound_runSteps_network c.pre hnet hSid
  have hnn₀ := noNewPartyState_runSteps_network (party := "alice") c.pre tr hnet
  have hrole₀ : ∀ i st, (tr₀.at? i : Option TRStEntry) = some ⟨⟨"alice", st⟩⟩ → st.initiator = true := fun i st hat => by
    by_cases hlt : i < tr.length
    · rw [at?_of_le_lt hnn₀.1 hlt] at hat; exact hrole i st hat
    · exact False.elim (hnn₀.2 i st (Nat.le_of_not_lt hlt) hat)
  obtain ⟨hparty_e, hcmd_e, hexit_e⟩ := he_cmd
  obtain ⟨_, hparty, hfits, hpeer, hok, _, hvis_eq, inp, drs, outs, hv_split, hbm_in, hdr, hout, _, _⟩ := hrm
  rw [hparty_e] at hparty; rw [hcmd_e] at hfits
  cases hs : c.s with
  | aliceStart a b idS regB bh =>
    rw [hs] at hparty hpeer hok hvis_eq; rcases Option.some.inj hparty with rfl
    have hb_eq : b = "bob" := by simpa [Step.MatchesSetupPeer, hf.bob_eq] using hpeer
    subst hb_eq
    have hout_nil : outs = [] := by unfold OutputsMatch at hout; rw [hexit_e, hcmd_e] at hout; exact hout
    rw [hout_nil, List.append_nil] at hv_split
    obtain ⟨ik_a, ik_b, _, spk, spkSig, pqpk, pqpkSig, opk, _, hstA, hregB_at, hspk, hspkSig,
      hpq, hpqSig, hopk, htr'_ofOut, hinp_eq, hdrs_eq⟩ :=
      PeelAgreeKit.aliceStart_step_inv hok hv_split hvis_eq
    have hikA_pin : ik_a = ikA := by
      rcases pki_pin_st hpki₀ hstA with ⟨_, hst_eq⟩ | ⟨hfb, _⟩ | ⟨hfb, _⟩ | ⟨hfb, _⟩ | ⟨hfb, _⟩
      · cases hst_eq; rfl
      all_goals exact absurd hfb (by decide)
    subst hikA_pin
    have hikB_pin : ik_b = dhPk ikB := by
      rcases pki_pin_reg hpki₀ hregB_at with ⟨hfa, _⟩ | ⟨_, hpk, _⟩
      · exact absurd hfa (by decide)
      · exact hpk
    subst hikB_pin
    have hbun_b4 := ev0_bundle_base.2.1; have hbun_pq := ev0_bundle_base.2.2.2.2.2.1; obtain ⟨hbun_opk, hbun_spk⟩ := ev0_bundle_opk_spk
    obtain ⟨opkIdx, u, hbh_opk, hopk_eq, hu⟩ : ∃ idx u, bh.opk = some idx ∧ opk = some u ∧ Symbolic.Swarm.COMPOSED.CompTrace.NetMsgAt u idx tr₀ := by
      rcases hopk with ⟨h1, _⟩ | hsome
      · exfalso
        have hrec4 : received tr₀ ([bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] ++ bh.opk.toList) = [spk, spkSig, pqpk, pqpkSig] := by
          rw [h1]; change received tr₀ [bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] = _
          simp only [received, List.filterMap_cons, List.filterMap_nil,
            Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice.getMessageSentAt_of_netMsgAt hspk,
            Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice.getMessageSentAt_of_netMsgAt hspkSig,
            Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice.getMessageSentAt_of_netMsgAt hpq,
            Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice.getMessageSentAt_of_netMsgAt hpqSig]
        rw [hinp_eq] at hbm_in; have hplm := hbm_in.2; dsimp only at hplm; rw [hrec4, he_in] at hplm
        dsimp only [DY.Libsignal.Composed.Refinement.PreKeyBundleLayoutMatches, DY.Libsignal.PQXDH.Refinement.BundleBlob.hasOpkByte] at hplm
        rw [hbun_b4] at hplm; cases hplm.2
      · exact hsome
    subst hopk_eq
    have hrec5 : received tr₀ ([bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig] ++ bh.opk.toList) = [spk, spkSig, pqpk, pqpkSig, u] := by
      rw [hbh_opk]; change received tr₀ [bh.spk, bh.spkSig, bh.pqpk, bh.pqpkSig, opkIdx] = _
      simp only [received, List.filterMap_cons, List.filterMap_nil,
        Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice.getMessageSentAt_of_netMsgAt hspk,
        Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice.getMessageSentAt_of_netMsgAt hspkSig,
        Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice.getMessageSentAt_of_netMsgAt hpq,
        Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice.getMessageSentAt_of_netMsgAt hpqSig,
        Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice.getMessageSentAt_of_netMsgAt hu]
    rw [hinp_eq] at hbm_in; have hplm := hbm_in.2; dsimp only at hplm; rw [hrec5, he_in] at hplm
    obtain ⟨⟨_, hspk_sl, _, hpq_sl, _⟩, _, hopk_sl⟩ := hplm
    have hspk_gam : gamma iw.1 S g spk = gamma iw.1 S (gClean r cls) (dhPk spkB) :=
      (List.cons.inj (hspk_sl.symm.trans hbun_spk)).2.trans (gamma_dhPk_ts (S := S) (cls := cls) (ts := 10) hfit (by decide)).symm
    have hopk_gam : gamma iw.1 S g u = gamma iw.1 S (gClean r cls) (dhPk opkB) :=
      (List.cons.inj (hopk_sl.symm.trans hbun_opk)).2.trans (gamma_dhPk_ts (S := S) (cls := cls) (ts := 22) hfit (by decide)).symm
    have hpq_kyb : gamma iw.1 S g pqpk = w0.kyberPk := (List.cons.inj (hpq_sl.symm.trans hbun_pq)).2
    have hpq_gam : gamma iw.1 S g pqpk = gamma iw.1 S (gClean r cls) (kemPk pqskB) :=
      hpq_kyb.trans (gamma_kemPk_pqskB_gClean cls hfit hCompat).symm
    have hsub_drs : ∀ w ∈ drs, w ∈ visAll := fun w hw => hsub w (hv_split ▸ List.mem_cons_of_mem _ hw)
    rw [hdrs_eq] at hdr hsub_drs
    obtain ⟨hek_coins, he_coins, hdhs_coins⟩ := alice_draws_pin hcoins.1 hcoins.2.1 hcoins.2.2 hgwf hsub_drs hdr
    have hek_gam : gamma iw.1 S g (rnd tr₀.length 32) = gamma iw.1 S (gClean r cls) (rnd trClean.length 32) := by
      change gamma iw.1 S g (randTerm tr₀.length 32) = gamma iw.1 S (gClean r cls) (randTerm trClean.length 32)
      rw [hek_coins, EncMsgRepKit.gamma_randTerm_ne_zero _ _ _ (by decide), hsig0]
    have he_gam : gamma iw.1 S g (rnd (tr₀.length + 1) 32) = gamma iw.1 S (gClean r cls) (rnd (trClean.length + 1) 32) := by
      change gamma iw.1 S g (randTerm (tr₀.length + 1) 32) = gamma iw.1 S (gClean r cls) (randTerm (trClean.length + 1) 32)
      rw [he_coins, EncMsgRepKit.gamma_randTerm_ne_zero _ _ _ (by decide), hsig1]
    have hdhs_gam : gamma iw.1 S g (randTerm (tr₀.length + 2) 32) = gamma iw.1 S (gClean r cls) dhsClean := by
      rw [hdhs_eq]; change gamma iw.1 S g (randTerm (tr₀.length + 2) 32) = gamma iw.1 S (gClean r cls) (randTerm (trClean.length + 2) 32)
      rw [hdhs_coins, EncMsgRepKit.gamma_randTerm_ne_zero _ _ _ (by decide), hsig2]
    have hikA_gam := gamma_setup_rnd_eq cls hfit hCompat (ts := 0) (n := 32) (by decide) (by decide)
    have hikB_gam : gamma iw.1 S g (dhPk ikB) = gamma iw.1 S (gClean r cls) (dhPk ikB) := by
      rw [gamma_dhPk, gamma_dhPk, gamma_setup_rnd_eq cls hfit hCompat (ts := 5) (n := 32) (by decide) (by decide)]
    obtain ⟨hek_pk, hct_eq, hst_agree⟩ := stateBytesAgree_aliceStartOpk hfit.1.2.1.1 (tr := tr₀) (trClean := trClean)
      hikA_gam hikB_gam hspk_gam hpq_gam hopk_gam hek_gam he_gam hdhs_gam
    let o_ss := aliceOutOpk tr₀ ikA (dhPk ikB) spk pqpk u
    have htr₁_ofOut : (Step.aliceStart "alice" "bob" idS regB bh).next tr₀ = aliceStartTrOfOut tr₀ "alice" "bob" o_ss := htr'_ofOut
    have htr₁_ini : (Step.aliceStart "alice" "bob" idS regB bh).next tr₀ =
        Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice.iniAliceStartTr tr₀ "alice" "bob" o_ss := htr'_ofOut
    refine ⟨o_ss.ek, o_ss.ct, hek_pk, hct_eq, pkiUnchanged_step_party rfl hpki₀,
      htr₁_ofOut ▸ hsSidBound_aliceStartTrOfOut hSid₀, ?_, he_ids, o_ss, htr₁_ofOut, rfl, hpq_kyb⟩
    have hle_tr₁ : tr₀ ≤ (Step.aliceStart "alice" "bob" idS regB bh).next tr₀ :=
      PeelAgreeKit.step_le_next _ tr₀
    have hat_stA : (((Step.aliceStart "alice" "bob" idS regB bh).next tr₀).at? (tr₀.length + 8) : Option TRStEntry) =
        some ⟨⟨"alice", aliceStartState tr₀ "bob" o_ss⟩⟩ := by
      rw [htr₁_ini, Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice.at?_trSt_iniAliceStartTr]
      simp only [↓reduceIte]; rfl
    refine activeAliceSt_init hrole₀ hle_tr₁ (by omega) hat_stA ?_ rfl hst_agree
      (htr₁_ofOut ▸ sessionAliceDone_aliceStartTrOfOut hSid₀)
    intro j st hj hat_j
    rw [htr₁_ini, Symbolic.BugInjection.Proofs.Common443.CompPrefixInvAlice.at?_trSt_iniAliceStartTr] at hat_j
    by_cases hjeq : j = tr₀.length + 8
    · subst hjeq; simp only [↓reduceIte, TRStE, Option.some.injEq] at hat_j
      injection hat_j with h1; injection h1 with _ h2; exact ⟨rfl, h2.symm⟩
    · simp only [hjeq, ↓reduceIte] at hat_j
      have h := DY.Trace.at?_eq_some_implies_length_le (EntryT := TRStEntry) tr₀ j
      rw [hat_j] at h; simp at h; omega
  | _ => rw [hs] at hfits; cases hfits

private theorem append_singleton_inj {α : Type} :
    ∀ {xs₁ xs₂ : List α} {y₁ y₂ : α}, xs₁ ++ [y₁] = xs₂ ++ [y₂] → xs₁ = xs₂ ∧ y₁ = y₂
  | [], [], _, _, h => ⟨rfl, by simpa using h⟩
  | [], _ :: _, _, _, h | _ :: _, [], _, _, h => by simp at h
  | x :: xs₁, _ :: xs₂, _, _, h => by
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨hxs, hy⟩ := append_singleton_inj h.2; exact ⟨congrArg₂ List.cons h.1 hxs, hy⟩

theorem alice_send_agree {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {visAll : List VisEntry} (cls : Nat → Nat)
    {oClean : AliceHandshakeOut} {stClean : TRState}
    {ek0 ct0 : Bytes} {sIdx tsPt tsCoins : Nat} {tr : ExecTrace} {c : PeeledCall}
    (hgwf : GhostWF g visAll) (hpki : PkiUnchanged tr) (hSid : HSSidBound tr)
    (hek0 : gamma interp S g ek0 = gamma interp S (gClean r cls) oClean.ek)
    (hct0 : gamma interp S g ct0 = gamma interp S (gClean r cls) oClean.ct)
    (hAct : ActiveAliceSt interp S g (gClean r cls) ek0 ct0 stClean tr)
    (he_party : (ev (sendCallOf sIdx)).party = "alice" ∧
      (∃ peer, (ev (sendCallOf sIdx)).cmd = .send peer) ∧
      runWrapped (ev (sendCallOf sIdx)) = true)
    (hcl_eq : cls sIdx = stepCoinLen c.s)
    (hpt_clean : (gClean r cls).σ tsPt 32 = (ev (sendCallOf sIdx)).input)
    (hcoins_clean : ∀ n, (gClean r cls).σ tsCoins n = (ev (sendCallOf sIdx)).coins.take n)
    (hnet : ∀ x ∈ c.pre, ∃ msg, x = .network msg)
    (hpre : c.s.PreCond (runSteps c.pre tr)) (hlok : c.s.LocalOk (runSteps c.pre tr))
    (hrm : RunMatches interp r S g (runSteps c.pre tr) c.s (ev (sendCallOf sIdx)) c.v
      (some (some 3#32, 7#32, 9#32)))
    (hsub : ∀ w ∈ c.v, w ∈ visAll) :
    let tr' := c.s.next (runSteps c.pre tr)
    let coins' := rnd tsCoins (cls sIdx)
    let pt' := rnd tsPt 32
    let mClean := encMsg stClean coins' (DY.Spqr.spqrSend stClean.spqr coins').2.1 pt'
    PkiUnchanged tr' ∧ HSSidBound tr' ∧
    (∀ i st, (tr'.at? i : Option TRStEntry) = some ⟨⟨"alice", st⟩⟩ → st.initiator = true) ∧
    (ev (sendCallOf sIdx)).exit = some (0, preKeyWire (some 3#32) 7#32 9#32 r.regIdA
      (ecKey (pubBytes interp (secretBytes r 0)))
      (gamma interp S (gClean r cls) oClean.ek)
      (gamma interp S (gClean r cls) oClean.ct)
      (gamma interp S (gClean r cls) mClean)) ∧
    ∃ stateIdx cl st pqSalt,
      (runSteps c.pre tr).at? stateIdx = some (StT "alice" st) ∧
      tr' = encTrGen (runSteps c.pre tr) "alice" stateIdx cl st pqSalt := by
  set e := ev (sendCallOf sIdx); set tr₁ := runSteps c.pre tr
  have hpki₁ := pkiUnchanged_runSteps_network c.pre hnet hpki
  have hSid₁ := hsSidBound_runSteps_network c.pre hnet hSid
  have hAct₁ := activeAliceSt_runSteps_network hnet hAct
  obtain ⟨hparty_e, ⟨peer, hcmd_e⟩, hw_true⟩ := he_party
  obtain ⟨_, hparty, hfits, _, hok, hexit_some, hvis_eq, inp, drs, outs, hv_split, hbm_in, hdr, hout, _, _⟩ := hrm
  rw [hparty_e] at hparty; rw [hcmd_e] at hfits
  cases hs : c.s with
  | messageEncryptAbort _ _ => exfalso; rw [hs, PeelAgreeKit.step_ok_encryptAbort_false] at hok; cases hok
  | messageEncrypt me stateIdx cl pq =>
    rw [hs] at hparty hpre hlok hok hvis_eq hcl_eq; dsimp only [stepCoinLen] at hcl_eq
    rcases Option.some.inj hparty.symm with rfl
    obtain ⟨rfl, st, hst, hnext_eq⟩ := PeelAgreeKit.step_messageEncrypt_inv hlok hok
    obtain ⟨hinit, hagree, hsad⟩ := activeAliceSt_pin_state hAct₁ hst (PeelAgreeKit.preCond_messageEncrypt hpre)
    have hat_st := bks_stored_of_getLocalState hst
    let pqSalt := (DY.Spqr.spqrSend st.spqr (rnd (tr₁.length + 1) cl)).2.1
    have hview := encTrGen_stepView_ok (wrapped := runWrapped e) hok hnext_eq
    obtain ⟨out, hexit_e⟩ := hexit_some
    unfold OutputsMatch at hout; rw [hexit_e, hcmd_e] at hout; obtain ⟨v_out, rfl, hbm_out⟩ := hout
    injection hv_split.symm.trans (hvis_eq.trans hview) with hinp_eq hdrs_out_eq
    have hpt_gam : gamma interp S g (rnd tr₁.length 32) = gamma interp S (gClean r cls) (rnd tsPt 32) := by
      rw [show inputKind e = .pt by unfold inputKind; rw [hcmd_e], hinp_eq] at hbm_in
      have h1 : gamma interp S g (randTerm tr₁.length 32) = e.input := by simpa using hbm_in.2
      have h2 : gamma interp S (gClean r cls) (rnd tsPt 32) = e.input := by
        unfold rnd; rw [gamma_rand]; simp [hpt_clean]
      exact h1.trans h2.symm
    rw [hw_true] at hdrs_out_eq
    rcases hppk : pendingPreKey tr₁ stateIdx with _ | ⟨ek, ct⟩
    · exfalso; rw [hppk] at hdrs_out_eq; dsimp only [encSendList] at hdrs_out_eq; rw [List.append_nil] at hdrs_out_eq
      have hmem : v_out ∈ (if cl != 0 then [rngEntry (randTerm (tr₁.length + 1) cl)] else []) := by
        rw [← hdrs_out_eq]; exact List.mem_append_right _ (List.mem_singleton_self _)
      by_cases hcl0 : cl = 0 <;> simp [hcl0, rngEntry] at hmem; subst hmem; cases hbm_out.1
    · rw [hppk] at hdrs_out_eq; dsimp only [encSendList] at hdrs_out_eq
      obtain ⟨hdrs_eq, rfl⟩ := append_singleton_inj hdrs_out_eq
      obtain ⟨rfl, rfl⟩ := pendingPreKey_eq_of_sessionAliceDone hat_st hsad hppk
      have hc_gam : gamma interp S g (rnd (tr₁.length + 1) cl) =
          gamma interp S (gClean r cls) (rnd tsCoins (cls sIdx)) := by
        rw [hcl_eq]; by_cases hcl0 : cl = 0
        · subst hcl0; unfold rnd; rw [gamma_rand, gamma_rand]; simp
        · have hdrs_1 : drs = [rngEntry (randTerm (tr₁.length + 1) cl)] := by simpa [hcl0] using hdrs_eq
          rw [hdrs_1] at hdr
          have h1 := PeelAgreeKit.drawsMatch_single_pin_n hcl0 hgwf
            (hsub _ (by rw [hv_split, hdrs_1]; simp)) hdr
          have hg_clean : gamma interp S (gClean r cls) (rnd tsCoins cl) = e.coins.take cl := by
            unfold rnd; rw [gamma_rand]; simp [hcl0, hcoins_clean]
          exact h1.trans hg_clean.symm
      have haddr_ss : g.addr (encSig st (rnd (tr₁.length + 1) cl) pqSalt (rnd tr₁.length 32)).wire = pqAddrBytes :=
        (hgwf.2.2 ⟨.send, [ek, ct, encMsg st (rnd (tr₁.length + 1) cl) pqSalt (rnd tr₁.length 32)], .preKeySend, none⟩
          (hsub _ (by rw [hv_split]; simp [pqSalt])) rfl).1 rfl _ _ _ _ rfl (parse_encMsg _ _ _ _)
      obtain ⟨_, hm_eq⟩ := stateBytesAgree_encrypt hagree hc_gam hpt_gam (haddr_ss.trans (gClean_addr r cls _).symm)
      obtain ⟨_, _, _, hids_eq, hout_wire⟩ := hbm_out.2
      injection hids_eq with hprod; obtain ⟨rfl, hprod2⟩ := Prod.mk.inj hprod; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hprod2
      rw [hek0, hct0, hm_eq] at hout_wire
      exact ⟨pkiUnchanged_step_party rfl hpki₁, hnext_eq ▸ hsSidBound_encTrGen hSid₁,
        hnext_eq ▸ aliceAllInit_encTrGen hAct₁.1 hinit,
        hexit_e.trans (congrArg (some ∘ (0, ·)) hout_wire), stateIdx, cl, st, pqSalt, hat_st, hnext_eq⟩
  | _ => rw [hs] at hfits; cases hfits

theorem bob_call2_preserve {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr : ExecTrace} {initIds : Option BundlePreKeyIds} {c : PeeledCall}
    (hpki : PkiUnchanged tr) (hSid : HSSidBound tr)
    (hrole : ∀ i st, (tr.at? i : Option TRStEntry) = some ⟨⟨"alice", st⟩⟩ → st.initiator = true)
    (hnet : ∀ x ∈ c.pre, ∃ msg, x = .network msg)
    (hrm : RunMatches interp r S g (runSteps c.pre tr) c.s (ev 2) c.v initIds) :
    let tr' := c.s.next (runSteps c.pre tr)
    PkiUnchanged tr' ∧ HSSidBound tr' ∧
    (∀ i st, (tr'.at? i : Option TRStEntry) = some ⟨⟨"alice", st⟩⟩ → st.initiator = true) := by
  set tr₁ := runSteps c.pre tr; have hcls := hrm.1
  have hne : c.s.party? ≠ some "alice" := by rw [hrm.2.1, ev2_facts.1]; decide
  have hnn₀ := noNewPartyState_runSteps_network (party := "alice") c.pre tr hnet
  have hnn₁ := noNewPartyState_step_other (party := "alice") tr₁ hcls hne
  refine ⟨pkiUnchanged_step_party hcls (pkiUnchanged_runSteps_network c.pre hnet hpki),
    hsSidBound_step_other hcls hne (hsSidBound_runSteps_network c.pre hnet hSid), fun i st hat => ?_⟩
  by_cases hlt₁ : i < tr₁.length
  · rw [at?_of_le_lt hnn₁.1 hlt₁] at hat
    by_cases hlt₀ : i < tr.length
    · rw [at?_of_le_lt hnn₀.1 hlt₀] at hat; exact hrole i st hat
    · exact False.elim (hnn₀.2 i st (Nat.le_of_not_lt hlt₀) hat)
  · exact False.elim (hnn₁.2 i st (Nat.le_of_not_lt hlt₁) hat)

/-! ## 3. Clean `DrawsMatch`, `RunMatches`, and `Explains` on `ssClean` -/

theorem drawsMatch_alice_init (interp : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (cls : Nat → Nat) {tsEk tsE tsDhs anchor : Nat}
    {coins ent : HwBytes} (hlen192 : coins.length = 192) (hent_len : ent.length = 32)
    (hent_at : ∀ j < 32, ent[j]? = (coins.drop (32 + 4 * j)).head?)
    (hsig_ek : (gClean r cls).σ tsEk 32 = slice coins 0 32)
    (hsig_e : (gClean r cls).σ tsE 32 = ent)
    (hsig_dhs : (gClean r cls).σ tsDhs 32 = slice coins 160 32) :
    DrawsMatch interp r S (gClean r cls)
      (rngEntry (randTerm tsEk 32) :: (kyberCoinEntries (randTerm tsE 32) ++
        [{ rngEntry (randTerm tsDhs 32) with anchor := some anchor }])) coins :=
  EncMsgRepKit.drawsMatch_alice_init interp r S (gClean r cls) hlen192 hent_len hent_at hsig_ek hsig_e hsig_dhs

theorem drawsMatch_single32 (interp : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (cls : Nat → Nat) {ts : Nat} {coins : HwBytes}
    (hlen : 32 ≤ coins.length) (hsig : (gClean r cls).σ ts 32 = coins.take 32) :
    DrawsMatch interp r S (gClean r cls) [rngEntry (randTerm ts 32)] coins :=
  EncMsgRepKit.drawsMatch_take interp r S (gClean r cls) (by omega) hlen hsig

theorem drawsMatch_enc (interp : ExternInterpretation) (r : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (cls : Nat → Nat) {ts cl : Nat} {coins : HwBytes}
    (hcl : cl = 0 ∨ cl = 32 ∨ cl = 64) (hlen : 64 ≤ coins.length)
    (hsig : (gClean r cls).σ ts cl = coins.take cl) :
    DrawsMatch interp r S (gClean r cls)
      (if cl != 0 then [rngEntry (randTerm ts cl)] else []) coins := by
  rcases hcl with rfl | rfl | rfl
  · exact ⟨[], by simp, List.nil_prefix, .nil⟩
  · exact EncMsgRepKit.drawsMatch_take interp r S (gClean r cls) (by omega) (by omega) hsig
  · exact EncMsgRepKit.drawsMatch_take interp r S (gClean r cls) (by omega) hlen hsig

private theorem bundleMatches_ev0 {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {cls : Nat → Nat}
    (hfit : keepOpkCompFitsRealPinned iw r) (hCompat : GhostAndSemMatchSetup iw.1 r S (gClean r cls)) :
    DY.Libsignal.Composed.Refinement.PreKeyBundleLayoutMatches iw.1 S (gClean r cls) (ev 0).input
      [dhPk spkB, DY.Signature.sign ikB spkNonce (DY.Libsignal.PQXDH.encodeEC (dhPk spkB)),
       kemPk pqskB, DY.Signature.sign ikB pqNonce (DY.Libsignal.PQXDH.encodeKEM (kemPk pqskB)), dhPk opkB] := by
  have hf := r_facts_of_fit hfit
  have hNe : r.alice ≠ r.bob := by rw [hf.alice_eq, hf.bob_eq]; decide
  obtain ⟨hlen_in, hbyte4, _, _, hsl79, hsl147, hsl1716⟩ := ev0_bundle_base
  obtain ⟨hsl9, hsl46⟩ := ev0_bundle_opk_spk
  refine ⟨⟨hlen_in, ?_, ?_, ?_, ?_⟩, hbyte4, ?_⟩
  · dsimp only [DY.Libsignal.PQXDH.Refinement.BundleBlob.spkPub]
    rw [hsl46, gamma_dhPk_ts (S := S) (cls := cls) hfit (by decide)]; rfl
  · dsimp only [DY.Libsignal.PQXDH.Refinement.BundleBlob.spkSig]
    have h5 : r.opaqueBytes (setupPublic r 5) = gamma iw.1 S (gClean r cls) (setupPublic r 5) :=
      (hCompat.2.1 r.spkSigTerm (by simp)).symm
    rw [hf.pub5_eq, Symbolic.Swarm.CREF.b1_setupPublic_5 r hNe] at h5; rw [hsl79]; exact h5
  · dsimp only [DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkPub]
    have h6 : r.opaqueBytes (setupPublic r 6) = gamma iw.1 S (gClean r cls) (setupPublic r 6) :=
      (hCompat.2.1 r.pqpkPubTerm (by simp)).symm
    rw [hf.pub6_eq, Symbolic.Swarm.CREF.b1_setupPublic_6 r hNe] at h6; rw [hsl147, h6]; rfl
  · dsimp only [DY.Libsignal.PQXDH.Refinement.BundleBlob.kpkSig]
    have h7 : r.opaqueBytes (setupPublic r 7) = gamma iw.1 S (gClean r cls) (setupPublic r 7) :=
      (hCompat.2.1 r.pqpkSigTerm (by simp)).symm
    rw [hf.pub7_eq, Symbolic.Swarm.CREF.b1_setupPublic_7 r hNe] at h7; rw [hsl1716]; exact h7
  · dsimp only [DY.Libsignal.PQXDH.Refinement.BundleBlob.opkPub]
    rw [hsl9, gamma_dhPk_ts (S := S) (cls := cls) hfit (by decide)]; rfl

private theorem runMatches_aliceInitClean {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {cls : Nat → Nat} {tr : ExecTrace} {idx : Nat}
    {initIds : Option BundlePreKeyIds} {ts0 : Nat} {ent : HwBytes}
    (hfit : keepOpkCompFitsRealPinned iw r) (hCompat : GhostAndSemMatchSetup iw.1 r S (gClean r cls))
    (hs_peer : "bob" = r.bob) (hs_ok : s0Clean.ok tr = true)
    (he_cmd : (ev idx).party = "alice" ∧ (ev idx).cmd = .init ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ "bundle" ∧
      (ev idx).exit = some (0, []))
    (he_in : (ev idx).input = (ev 0).input)
    (hcoins : (ev idx).coins.length = 192 ∧ ent.length = 32 ∧
      ∀ j < 32, ent[j]? = ((ev idx).coins.drop (32 + 4 * j)).head?)
    (hsig0 : (gClean r cls).σ ts0 32 = slice (ev idx).coins 0 32)
    (hsig1 : (gClean r cls).σ (ts0 + 1) 32 = ent)
    (hsig2 : (gClean r cls).σ (ts0 + 2) 32 = slice (ev idx).coins 160 32)
    (hview : stepView s0Clean tr (runWrapped (ev idx)) =
      ⟨.recv, [dhPk spkB, DY.Signature.sign ikB spkNonce (DY.Libsignal.PQXDH.encodeEC (dhPk spkB)),
        kemPk pqskB, DY.Signature.sign ikB pqNonce (DY.Libsignal.PQXDH.encodeKEM (kemPk pqskB)), dhPk opkB], .bundle, none⟩ ::
      rngEntry (randTerm ts0 32) :: (kyberCoinEntries (randTerm (ts0 + 1) 32) ++ [{ rngEntry (randTerm (ts0 + 2) 32) with anchor := some (ts0 + 5) }])) :
    RunMatches iw.1 r S (gClean r cls) tr s0Clean (ev idx) (stepView s0Clean tr (runWrapped (ev idx))) initIds :=
  ⟨rfl, by rw [he_cmd.1]; rfl, by rw [he_cmd.2.1]; trivial, hs_peer, hs_ok, ⟨[], he_cmd.2.2⟩, rfl,
   ⟨⟨.recv, [dhPk spkB, DY.Signature.sign ikB spkNonce (DY.Libsignal.PQXDH.encodeEC (dhPk spkB)),
      kemPk pqskB, DY.Signature.sign ikB pqNonce (DY.Libsignal.PQXDH.encodeKEM (kemPk pqskB)), dhPk opkB], .bundle, none⟩,
    rngEntry (randTerm ts0 32) :: (kyberCoinEntries (randTerm (ts0 + 1) 32) ++ [{ rngEntry (randTerm (ts0 + 2) 32) with anchor := some (ts0 + 5) }]),
    [], by rw [hview, List.append_nil],
    ⟨by unfold inputKind; rw [he_cmd.2.1], by rw [he_in]; exact bundleMatches_ev0 hfit hCompat⟩,
    drawsMatch_alice_init iw.1 r S cls hcoins.1 hcoins.2.1 hcoins.2.2 hsig0 hsig1 hsig2,
    by unfold OutputsMatch; rw [he_cmd.2.2, he_cmd.2.1]; rfl, trivial, fun _ _ => trivial⟩⟩

private theorem runMatches_aliceSendClean {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {cls : Nat → Nat} {tr : ExecTrace} {idx stIdx pqIdx sIdx tsPt : Nat}
    {o : AliceHandshakeOut} {m : Bytes}
    (hv : cls sIdx = 0 ∨ cls sIdx = 32 ∨ cls sIdx = 64)
    (hs_ok : (Step.messageEncrypt "alice" stIdx (cls sIdx) pqIdx).ok tr = true)
    (he_f : (ev idx).party = "alice" ∧ (∃ peer, (ev idx).cmd = .send peer) ∧ (ev idx).coins.length = 64 ∧ runWrapped (ev idx) = true)
    (he_out : (ev idx).exit = some (0, preKeyWire (some 3#32) 7#32 9#32 r.regIdA
      (ecKey (pubBytes iw.1 (secretBytes r 0)))
      (gamma iw.1 S (gClean r cls) o.ek) (gamma iw.1 S (gClean r cls) o.ct) (gamma iw.1 S (gClean r cls) m)))
    (hpt : (gClean r cls).σ tsPt 32 = (ev idx).input)
    (hcoins : (gClean r cls).σ (tsPt + 1) (cls sIdx) = (ev idx).coins.take (cls sIdx))
    (hview : stepView (Step.messageEncrypt "alice" stIdx (cls sIdx) pqIdx) tr true =
      ⟨.pt, [rnd tsPt 32], .single, none⟩ ::
      ((if cls sIdx != 0 then [rngEntry (randTerm (tsPt + 1) (cls sIdx))] else []) ++
        [⟨.send, [o.ek, o.ct, m], .preKeySend, none⟩])) :
    RunMatches iw.1 r S (gClean r cls) tr (Step.messageEncrypt "alice" stIdx (cls sIdx) pqIdx) (ev idx)
      (stepView (Step.messageEncrypt "alice" stIdx (cls sIdx) pqIdx) tr (runWrapped (ev idx)))
      (some (some 3#32, 7#32, 9#32)) := by
  obtain ⟨hp, ⟨peer, hcmd⟩, hclen, hw⟩ := he_f
  refine ⟨rfl, by rw [hp]; rfl, by rw [hcmd]; trivial, trivial, hs_ok, ⟨_, he_out⟩, rfl,
    ⟨⟨.pt, [rnd tsPt 32], .single, none⟩,
     if cls sIdx != 0 then [rngEntry (randTerm (tsPt + 1) (cls sIdx))] else [],
     [⟨.send, [o.ek, o.ct, m], .preKeySend, none⟩],
     by rw [hw]; exact hview,
     ⟨by unfold inputKind; rw [hcmd], by simp only [List.map_cons, List.map_nil]; unfold rnd; rw [gamma_rand]; simp [hpt]⟩,
     drawsMatch_enc iw.1 r S cls hv (Nat.le_of_eq hclen.symm) hcoins,
     by unfold OutputsMatch; rw [he_out, hcmd]; exact ⟨_, rfl, rfl, some 3#32, 7#32, 9#32, rfl, rfl⟩,
     trivial, fun _ _ => trivial⟩⟩

private theorem cleanStepsMatch_2 {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {cls : Nat → Nat}
    (hfit : keepOpkCompFitsRealPinned iw r) (hv : ValidCoinLens cls)
    (hCompatClean : GhostAndSemMatchSetup iw.1 r S (gClean r cls))
    (hev1_out : (ev 1).exit = some (0, preKeyWire (some 3#32) 7#32 9#32 r.regIdA
      (ecKey (pubBytes iw.1 (secretBytes r 0)))
      (gamma iw.1 S (gClean r cls) oOpk.ek) (gamma iw.1 S (gClean r cls) oOpk.ct)
      (gamma iw.1 S (gClean r cls) (m0Clean cls)))) :
    EncMsgRepKit.CleanStepsMatch iw.1 r S (gClean r cls) none (some (some 3#32, 7#32, 9#32))
      (setupTrace r) (ssClean cls 2) (trace0.take 2) (visClean r cls 2) := by
  have hf := r_facts_of_fit hfit
  have hrun := runTrace_ssClean_eqs cls hf.alice_eq hf.bob_eq hf.withOpk_eq
  have csm1 : EncMsgRepKit.CleanStepsMatch iw.1 r S (gClean r cls) none (some (some 3#32, 7#32, 9#32))
      (setupTrace r) (ssClean cls 1) (trace0.take 1) (visClean r cls 1) := by
    rw [ssClean_succ (s := s0Clean) rfl, trace0_take_succ (by decide), visClean_succ (by decide) (s := s0Clean) rfl]
    refine (EncMsgRepKit.CleanStepsMatch.nil none (setupTrace r)).snoc ev0_bundle_base.2.2.1.symm ?_
    dsimp only [runTrace, ssClean, runSteps]
    rw [setupTrace_eq_t4Opk hf.alice_eq hf.bob_eq hf.withOpk_eq]
    exact runMatches_aliceInitClean hfit hCompatClean hf.bob_eq.symm s0_next_ok.2
      ⟨ev0_cmd_and_exit.1, ev0_cmd_and_exit.2.1, ev0_cmd_and_exit.2.2.1⟩ rfl
      ⟨ev0_coins_base.1, ev0_coins_base.2.1, ev0_coins_base.2.2.2⟩
      (gClean_sigma_26 r cls 32) (gClean_sigma_27 r cls 32) (gClean_sigma_28 r cls 32) (stepView_s0 _)
  rw [ssClean_succ (s := s1Clean cls) rfl, trace0_take_succ (by decide), visClean_succ (by decide) (s := s1Clean cls) rfl]
  refine csm1.snoc (nextBundleIds_ev1 _).symm ?_
  change RunMatches _ _ _ _ (runTrace r (ssClean cls 1)) _ _ _ _; rw [hrun.2.1]
  exact runMatches_aliceSendClean (sIdx := 0) (tsPt := 35) hv.1 (s1_next_ok cls).2
    ⟨ev1_facts.1, ⟨_, ev1_facts.2.1⟩, ev1_facts.2.2.2.1, ev1_facts.2.2.2.2⟩ hev1_out
    (gClean_sigma_35 r cls 32) (gClean_sigma_36 r cls (cls 0)) (stepView_s1 cls)

theorem explains_ssClean_2 {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {cls : Nat → Nat}
    (hfit : keepOpkCompFitsRealPinned iw r) (hv : ValidCoinLens cls)
    (hCompat : GhostAndSemMatchSetup iw.1 r S g)
    (hev1_out : (ev 1).exit = some (0, preKeyWire (some 3#32) 7#32 9#32 r.regIdA
      (ecKey (pubBytes iw.1 (secretBytes r 0)))
      (gamma iw.1 S (gClean r cls) oOpk.ek) (gamma iw.1 S (gClean r cls) oOpk.ct)
      (gamma iw.1 S (gClean r cls) (m0Clean cls)))) :
    Explains iw.1 r S (gClean r cls) (ssClean cls 2) (visClean r cls 2) (trace0.take 2) :=
  have hf := r_facts_of_fit hfit
  have hCompatClean := ghostAndSemMatchSetup_gClean cls hfit hCompat
  ⟨hCompatClean, ghostWF_visClean hfit hv (by decide),
   modelRunWF_ssClean 2 hf.alice_eq hf.bob_eq hf.withOpk_eq hv,
   (cleanStepsMatch_2 hfit hv hCompatClean hev1_out).toMatchesEventsAt⟩

theorem explains_ssClean_5 {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {cls : Nat → Nat}
    (hfit : keepOpkCompFitsRealPinned iw r) (hSpqr : RealSpqrMatch S)
    (hv : ValidCoinLens cls) (hCompat : GhostAndSemMatchSetup iw.1 r S g)
    (hev1_out : (ev 1).exit = some (0, preKeyWire (some 3#32) 7#32 9#32 r.regIdA
      (ecKey (pubBytes iw.1 (secretBytes r 0)))
      (gamma iw.1 S (gClean r cls) oOpk.ek) (gamma iw.1 S (gClean r cls) oOpk.ct)
      (gamma iw.1 S (gClean r cls) (m0Clean cls))))
    (hev4_out : (ev 4).exit = some (0, preKeyWire (some 3#32) 7#32 9#32 r.regIdA
      (ecKey (pubBytes iw.1 (secretBytes r 0)))
      (gamma iw.1 S (gClean r cls) o2Clean.ek) (gamma iw.1 S (gClean r cls) o2Clean.ct)
      (gamma iw.1 S (gClean r cls) (m1Clean cls)))) :
    Explains iw.1 r S (gClean r cls) (ssClean cls 5) (visClean r cls 5) (trace0.take 5) := by
  have hf := r_facts_of_fit hfit
  have hrun := runTrace_ssClean_eqs cls hf.alice_eq hf.bob_eq hf.withOpk_eq
  have hCompatClean := ghostAndSemMatchSetup_gClean cls hfit hCompat
  have csm2 := cleanStepsMatch_2 hfit hv hCompatClean hev1_out
  have hex2 := explains_ssClean_2 hfit hv hCompat hev1_out
  have csm3 : EncMsgRepKit.CleanStepsMatch iw.1 r S (gClean r cls) none (some (some 3#32, 7#32, 9#32))
      (setupTrace r) (ssClean cls 3) (trace0.take 3) (visClean r cls 3) := by
    rw [ssClean_succ (s := s2Clean) rfl, trace0_take_succ (by decide), visClean_succ (by decide) (s := s2Clean) rfl]
    refine csm2.snoc (nextBundleIds_ev2 _).symm ?_
    obtain ⟨hp2, hcmd2, hc2_len, _⟩ := ev2_facts
    have hrep2 := cleanPreKeyRep_2_mem hfit hSpqr hv hex2; rw [hrun.2.2.1] at hrep2
    have hbks_nil := Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollisionAux.bobDoneBaseKeys_eq_nil_of_no_recv
      hfit.1.1.1 hex2 WitnessParse.noRecvEvent_take2
    change RunMatches _ _ _ _ (runTrace r (ssClean cls 2)) _ _ _ _; rw [hrun.2.2.1]
    refine ⟨rfl, by rw [hp2]; rfl, by rw [hcmd2]; trivial, hf.alice_eq.symm,
      (s2_next_ok cls).2, ⟨_, ev2_pt_eq_ev1⟩, rfl,
      ⟨⟨.recv, [oOpk.ek, oOpk.ct, m0Clean cls, dhPk opkB], .preKeyRecv, none⟩, [rngEntry (randTerm 42 32)],
       [⟨.accept, [pt0Clean], .single, some 45⟩], stepView_s2 cls (runWrapped (ev 2)),
       ⟨by unfold inputKind; rw [hcmd2], hrep2.2.2.2.1,
        ⟨p2, parse_ev2, by rw [hf.opkId_eq, hf.withOpk_eq]; exact ⟨WitnessParse.p2_fields_base.2.1, rfl⟩⟩⟩,
       drawsMatch_single32 iw.1 r S cls (Nat.le_of_eq hc2_len.symm) (gClean_sigma_42 r cls 32),
       by unfold OutputsMatch; rw [ev2_pt_eq_ev1, hcmd2]
          exact ⟨_, rfl, rfl, by simp only [List.map_cons, List.map_nil]; unfold pt0Clean rnd; rw [gamma_rand]; simp [gClean_sigma_35]⟩,
       hrep2, fun _ _ => by dsimp only; rw [← hrun.2.2.1, hbks_nil]; rintro ⟨_, ⟨⟩, _⟩⟩⟩
  have csm4 : EncMsgRepKit.CleanStepsMatch iw.1 r S (gClean r cls) none (some (some 3#32, 7#32, 9#32))
      (setupTrace r) (ssClean cls 4) (trace0.take 4) (visClean r cls 4) := by
    rw [ssClean_succ (s := s3Clean) rfl, trace0_take_succ (by decide), visClean_succ (by decide) (s := s3Clean) rfl]
    refine csm3.snoc ev0_bundle_base.2.2.2.1.symm ?_
    change RunMatches _ _ _ _ (runTrace r (ssClean cls 3)) _ _ _ _; rw [hrun.2.2.2.1]
    exact runMatches_aliceInitClean hfit hCompatClean hf.bob_eq.symm (s3_next_ok cls).2
      ⟨ev3_cmd_and_exit.1, ev3_cmd_and_exit.2.1, ev3_cmd_and_exit.2.2.1⟩ ev3_in_eq_ev0
      ev3_coins_base (gClean_sigma_52 r cls 32) (gClean_sigma_53 r cls 32) (gClean_sigma_54 r cls 32) (stepView_s3 cls _)
  have csm5 : EncMsgRepKit.CleanStepsMatch iw.1 r S (gClean r cls) none (some (some 3#32, 7#32, 9#32))
      (setupTrace r) (ssClean cls 5) (trace0.take 5) (visClean r cls 5) := by
    rw [ssClean_succ (s := s4Clean cls) rfl, trace0_take_succ (by decide), visClean_succ (by decide) (s := s4Clean cls) rfl]
    refine csm4.snoc (nextBundleIds_ev4 _).symm ?_
    change RunMatches _ _ _ _ (runTrace r (ssClean cls 4)) _ _ _ _; rw [hrun.2.2.2.2.1]
    exact runMatches_aliceSendClean (sIdx := 1) (tsPt := 61) hv.2 (s4_next_ok cls).2
      ⟨ev4_facts.1, ⟨_, ev4_facts.2.1⟩, ev4_facts.2.2.2.1, ev4_facts.2.2.2.2⟩ hev4_out
      (gClean_sigma_61 r cls 32) (gClean_sigma_62 r cls (cls 1)) (stepView_s4 cls)
  exact ⟨hCompatClean, ghostWF_visClean hfit hv (by decide),
    modelRunWF_ssClean 5 hf.alice_eq hf.bob_eq hf.withOpk_eq hv, csm5.toMatchesEventsAt⟩

end Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanPrefixC
