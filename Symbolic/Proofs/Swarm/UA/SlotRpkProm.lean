/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Swarm.UA.Core.VariantDefs
public import Symbolic.Proofs.Swarm.UA.Defs
import Symbolic.Proofs.Refinement.Composed.Cli.Model
import Symbolic.Proofs.Refinement.Composed.Cli.ParD3PureGates
import Symbolic.Proofs.Refinement.Composed.Cli.ParD3RpkSlot
import Symbolic.Proofs.SpecLemmas.Refinement.Composed.ModelTraces
import Symbolic.Proofs.Swarm.CREF.Cli.DirStepAux
import Symbolic.Proofs.Swarm.CREF.Cli.DirStepBridge
import Symbolic.Proofs.Swarm.CREF.Cli.ModelRel
import Symbolic.Proofs.Swarm.CREF.SendWire.WhisperPure
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyPromReject
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyPromSlot
import Symbolic.Proofs.Swarm.CREF.Cli.TopSlotsSend
import Symbolic.Proofs.Swarm.CREF.Cli.World.TurnPure
import Symbolic.Proofs.Swarm.CREF.ModelBridge
import Symbolic.Proofs.Swarm.CREF.ModelSplit
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyProm.HxplG2W.BranchesPure
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyProm.PromDecTiePure
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyProm.Tie.AcceptFramePure
import Symbolic.Proofs.Swarm.CREF.TR.G1.WireShapeInj
import Symbolic.Proofs.Swarm.CREF.Xpl.InvCommon
import Symbolic.Proofs.Swarm.Coinsplit.Lift.Defs
import Symbolic.Proofs.Swarm.Coinsplit.Lift.SlotCommonBase
import Symbolic.Proofs.Swarm.UA.SlotRpkPromAux
import Symbolic.Proofs.Swarm.UA.XlateInv
import Symbolic.Proofs.Swarm.UA.XlateSteps

/-!
# Bob Session-Promotion Pre-Key Receive Slot

Proves `slot_rpk_prom_ua_of_xlateM` (parameterized by `UAMode`) and its classical instantiation
`slot_rpk_prom_ua_of_exc_w`, showing that Bob's matching-session promotion `recv` slot preserves
`PqTurnSim1A` and `UAInvM`/`UAInv`.
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Swarm.UA.SlotRpkProm

open CryptoProofLib.Refinement (ExternInterpretation)
open _root_.DY (Participant)
open _root_.DY.Libsignal (HwBytes)
open _root_.DY.Libsignal.HwEvents (MachineEvent StateAndMessage CliEvent)
open _root_.DY.Libsignal.Composed
open _root_.DY.Libsignal.Composed.Refinement
open _root_.DY.Libsignal.Composed.Refinement.Cli
open _root_.DY.Libsignal.Composed.Refinement.Cli.ParD3
open _root_.DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.HMAC (keyToBytes32)
open CryptoGames.LibsignalSession (GhostState)
open CryptoGames.LibsignalSessionApi (Session)
open CryptoVerification.E2E (PEParams RecordExtras encodeRecordUnderExtras wirePrekey)
open CryptoVerification.SignalSession (PqParty PqxdhPartyInSpecDomain encodeDir filesOf
  pqRecvInputs)
open Symbolic.Swarm.CREF (COpkRelC PureCRel SemReady XplBlock callStarts_append
  compSemOf compSemOf_ready movesFrom_mono parsePreKeyWire_inner_tryFrom
  prom_recvRepresentations_nonempty_of_parsePreKeyWire)
open Symbolic.Swarm.CREF.Sanitize (sanitizeMoves)
open Symbolic.Swarm.CREF.Cli (ModelHookBridge PqBobInv PqDirInv PqPartyInv
  bobPromDirInv_of_pqPartyInv encodeDir_sub_of_fields exited_eq_pqObserve_iff
  externContractsHoldCli_interpOfParams interpOfParams keyToBytes32_bytesToKey32
  modelAgree_interpOfParams modelHookBridge_interpOfParams opkUsed_eq_of_pqBobInv_oneTime_eq
  pqDirInv_after_accept_same pqSession_sessionVersion_of_wfPq records_of_pqPartyInv rpkPromMid
  rpkProm_reachPq_promote rpkProm_sanitize_clean rpkProm_sanitize_path_fail
  scrub_filesOf_pqInputs_accept)
open Symbolic.Swarm.CREF.CliPure (PromAcceptCall PromTurn cbadG2_cleanBy_transfer
  coinSplit_callStarts_length_eq leakRecords_eq_records_of_bobOff_false promAccBlk
  promXpl_hbka_of_acceptCallBy₂ promXpl_knownBaseKey_of_acceptCallBy₂
  promXpl_tag_ne_wireWhisperTag_of_parsePreKeyWire prom_accept_cRel prom_cHist_step
  prom_currentRead_of_not_dirtyAt₂ prom_decSel_cases_out prom_entry_hyps_pure
  prom_newRecBy₂_of_sel prom_noDrawOK_proved prom_not_recvCollision_of_not_dirtyAt₂
  prom_opkUnused_of_cOpkRelC prom_rawKnWitness_at_clean)
open Symbolic.Swarm.CREF.CliPure.RpkCli.XplQuiet
  (QuietExt quietExt_of_movesFrom quiet_bobDoneBaseKeys)
open Symbolic.Swarm.Coinsplit.Lift (BinarySessionDecryptOk explainsCli_toClean)
open Symbolic.Proofs.Swarm.Coinsplit.Lift.SlotCommonBase (invisible_vis_nil
  session_cut_tau2_eq_mid)
open Symbolic.Proofs.Swarm.UA.Defs (UASlotRpkPromSpec XlateInvSpec XlateExcWSpec flatEvents
  UAMode UASlotRpkPromSpecM XlateInvSpecM XlateExcWSpecM SignalMsgAcceptedOnlyViaCollisionM
  CollisionAfterExplainedPrefixM UAInvM)
open Symbolic.Proofs.Swarm.UA.Core.VariantDefs (collisionAtCliM_append collisionAfterM_iff
  nextEventCollidesM_iff)
open Symbolic.Proofs.Swarm.UA.SlotRpkPromAux (schedFits_recv_call knownBaseKey_iff_on
  aliceRecordPendingInSession_bob_recvM bob_recv_setup bob_recv_ua_reject_step
  recv_accept_live_and_cleanM)
open Symbolic.Proofs.Swarm.UA.XlateSteps (recvRepresentations_eq)
open Symbolic.Proofs.Swarm.UA.XlateInv (xlate_inv)

/-! ## Promotion Reject and Accept Helpers -/

section Accept

cref_open

private theorem prom_cut_tau2_eq_mid
    {interp : ExternInterpretation} {P : PEParams} {r : ProtocolSetup}
    {who : List Participant} {ok : Nat → Bool}
    {e' : PromTurn} {τ'_pre τ₂ mid : List MachineEvent}
    {stB st' : PqParty} {d_bob : DirectorySnapshot} {x : RecordExtras}
    {g_st : GhostState HwBytes} {rec_ body out : HwBytes} {sm : StateAndMessage}
    {q : PreKeyFields} {sess sess' : Session HwBytes} {coins_out rc : BitVec 256}
    {expected : Option HwBytes} {g' : Ghost} {ms'_pre δ : List Move}
    (hext : ExternContractsHoldCli interp) (hagree : ModelAgree interp P)
    (hwf : ProtocolSetupWF r) (hwho : who[(callStarts τ'_pre).length]? = some r.bob)
    (hC_τ' : PromAcceptCall (interpOfParams interp P) r (compSemOf (interpOfParams interp P) r)
      who ok (callStarts τ'_pre).length e' mid τ'_pre rec_ (wirePrekey :: body)
      sm q sess sess' coins_out expected out)
    (hc'_pre : Clean (interpOfParams interp P) r (compSemOf (interpOfParams interp P) r)
      who ok g' ms'_pre τ'_pre)
    (hc_ext : Clean (interpOfParams interp P) r (compSemOf (interpOfParams interp P) r)
      who ok g' (ms'_pre ++ δ) (τ'_pre ++ (.recv (wirePrekey :: body) :: τ₂)))
    (hB_blk : XplBlock (interpOfParams interp P) r (compSemOf (interpOfParams interp P) r)
      who g' ms'_pre δ τ'_pre (.recv (wirePrekey :: body) :: τ₂))
    (hrng_cli : RngLengthsFaithfulCli (interpOfParams interp P) r
      (compSemOf (interpOfParams interp P) r) g' (ms'_pre ++ δ))
    (hcs₂ : CoinSplit [.rng (keyToBytes32 rc), .accept out] τ₂)
    (hbin : BinarySessionDecryptOk (interpOfParams interp P) P r e'.accepted e'.sent e'.records
      r.bob stB st' d_bob x g_st (wirePrekey :: body) q.message out q.inner rc) :
    τ₂ = rpkPromMid (interpOfParams interp P) x g_st q.inner (keyToBytes32 rc) ++
      [.accept out] := by
  let interp' := interpOfParams interp P
  let S := compSemOf interp' r
  refine session_cut_tau2_eq_mid hext hagree hwf hwho hC_τ'.entry.ready.2.1 hc_ext hB_blk
    hrng_cli hcs₂ hbin ?_ ?_
  · intro pre post b pbk otpk pqpk msgIdx w spIdx opIdx pieces hδ hτ₂_eq hpre _
    subst hδ
    let mb : Move := .bobStart b pbk otpk pqpk msgIdx w spIdx opIdx
    have hi : (ms'_pre ++ (pre ++ mb :: post))[ms'_pre.length + pre.length]? = some mb := by
      rw [← List.append_assoc, List.getElem?_append_right (by simp)]; simp
    have htake : (ms'_pre ++ (pre ++ mb :: post)).take (ms'_pre.length + pre.length) =
        ms'_pre ++ pre := by rw [← List.append_assoc]; exact List.take_left' (by simp)
    have hcc : callCount (runVis r ((ms'_pre ++ (pre ++ mb :: post)).take
        (ms'_pre.length + pre.length))) = (callStarts τ'_pre).length := by
      rw [htake, Symbolic.Swarm.CREF.TR.runVis_append, invisible_vis_nil pre _ hpre, List.append_nil]
      exact matchedPrefix_callCount_eq hB_blk.pre
    have hcs_tail : ∀ ps : List HwBytes, callStarts (ps.map MachineEvent.rng ++ [.accept out]) = [] :=
      fun ps => by induction ps with | nil => rfl | cons _ _ ih => exact ih
    have hcall : (callStarts (τ'_pre ++ (.recv (wirePrekey :: body) :: τ₂)))[
        callCount (runVis r ((ms'_pre ++ (pre ++ mb :: post)).take
          (ms'_pre.length + pre.length)))]? = some (.recv (wirePrekey :: body)) := by
      rw [hcc, Symbolic.Swarm.CREF.callStarts_append, show callStarts (.recv (wirePrekey :: body) :: τ₂) =
          [.recv (wirePrekey :: body)] by rw [hτ₂_eq]; exact congrArg (_ :: ·) (hcs_tail pieces),
        List.getElem?_append_right (le_refl _), Nat.sub_self, List.getElem?_cons_zero]
    obtain ⟨ek, hek, heq⟩ := promXpl_hbka_of_acceptCallBy₂ hC_τ' hc'_pre
    have hq1 : QuietExt (runTraceMoves r ms'_pre) (runTraceMoves r (ms'_pre ++ pre)) := by
      rw [Symbolic.Swarm.CREF.TR.runTrace_append]
      exact quietExt_of_movesFrom _ pre (movesFrom_mono (fun _ _ h => h.2) _ _ hpre)
    exact Symbolic.Swarm.CREF.TR.G1.Spine.not_bobStart_of_bobDone hc_ext.path hi hcall hC_τ'.out.hpf
      (by rw [htake, quiet_bobDoneBaseKeys hq1]; exact ⟨ek, hek, heq⟩) rfl
  · intro pre post m mid_ev t_rep hmid_or hδ hτ₂ hpre hpost hm_dec hrcv_term
    subst hδ; subst hτ₂
    have hmid_prom : mid_ev = [] ∨ ∃ d : HwBytes, mid_ev = [.rng d] ∧ d.length = 32 :=
      hmid_or.imp id fun h => ⟨keyToBytes32 rc, h, by simp [keyToBytes32]⟩
    have hcur := prom_currentRead_of_not_dirtyAt₂ interp' hC_τ'.out.hpf hc_ext hB_blk
      hpre hpost hmid_prom
    refine ⟨?_, prom_not_recvCollision_of_not_dirtyAt₂ interp' hC_τ'.out.hpf hc_ext hB_blk
      hpre hmid_prom hrcv_term⟩
    rcases hm_dec with ⟨_, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, rfl⟩ <;>
      exact hcur.2 t_rep hrcv_term

private theorem rpk_prom_after_turn
    {interp : ExternInterpretation} {P : PEParams} {r : ProtocolSetup}
    (hagree : ModelAgree interp P) (hwf : ProtocolSetupWF r)
    {t : CliTurn} {c : CliCall} {stB st' : PqParty}
    {x : RecordExtras} {g_st : GhostState HwBytes} {rec_ body out : HwBytes} {q : PreKeyFields}
    {accepted : List HwBytes}
    (hDir : PqDirInv (interpOfParams interp P) P r t accepted)
    (hoff : t.bobOff = false) (hbob : c.party = r.bob) (hcmd : c.cmd = .recv (peerOf r r.bob))
    (hfb_bob : FilesBounded (t.dirs r.bob))
    (hinvB : PqPartyInv (interpOfParams interp P) P r accepted r.bob stB (t.dirs r.bob))
    (hwfB : PqxdhPartyInSpecDomain P stB) (hsess : stB.session = some (x, g_st))
    (hrec_bob : t.records r r.bob = some rec_) (hstdin : c.stdin = wirePrekey :: body)
    (hq : parsePreKey body = some q) (hpm : EligibleForSessionPromotion rec_ (wirePrekey :: body))
    (hok_mod : pqRecvMatchingFieldsModel P stB x g_st q (bytesToKey32 c.coins) =
      some (some (st', out))) :
    let interp' := interpOfParams interp P
    let c1 := toCliCallNone c
    let files_acc := filesOf ((pqRecvInputs P stB (wirePrekey :: body)
      (bytesToKey32 c.coins)).files ++ encodeDir P st')
    ∃ s,
      st' = { stB with session := some (x, { g_st with session := s }) } ∧
      PqTurnSim1A interp' P r (CliTurn.after t r c 0 out files_acc)
        (t.after r c1 0 out files_acc) accepted ∧
      t.leakRecords r r.bob = some rec_ ∧
      (t.after r c1 0 out files_acc).leakRecords r =
        (fun p => if p = r.bob then some (encodeRecordUnderExtras (fun _ => x) { g_st with session := s })
          else t.leakRecords r p) ∧
      (t.after r c1 0 out files_acc).sent = t.sent ∧
      (t.after r c1 0 out files_acc).opkUsed r = t.opkUsed r := by
  let interp' := interpOfParams interp P
  let c1 := toCliCallNone c
  have hnnm : ∀ c', c'.stdin = c.stdin → ¬ PreKeyNoMatch r t c' :=
    fun c' hst ⟨_, _, _, _, hrec₁, hnprom⟩ =>
      hnprom (hst ▸ Option.some.inj (hrec_bob.symm.trans hrec₁) ▸ hstdin.symm ▸ hpm)
  have hbinv := bobPromDirInv_of_pqPartyInv hwf ((modelAgree_interpOfParams interp P).mpr hagree)
    hinvB hfb_bob hrec_bob
  obtain ⟨s, htrusts, _, hdec, hst'_raw⟩ := pqRecvMatchingFieldsModel_ok_inv hok_mod
  obtain ⟨_, hpeer_eq⟩ := honestIdentity_of_matching_trusts hbinv hq htrusts
  have hst'_eq : st' = { stB with session := some (x, { g_st with session := s }) } := by
    rw [hst'_raw, ← hpeer_eq]
  obtain ⟨_, _, htry, _⟩ := parsePreKey_some_inv hq
  obtain ⟨g₁_pq, hrpq₁, hp₁, hs₁⟩ := rpkProm_reachPq_promote hwfB hsess htry hdec
  have hst'_inv : PqPartyInv interp' P r accepted r.bob st' (filesOf (encodeDir P st')) :=
    { party_eq := hst'_eq ▸ hinvB.party_eq, me_eq := hst'_eq ▸ hinvB.me_eq
      peerId_eq := hst'_eq ▸ hinvB.peerId_eq, alice_stores := fun h => absurd h.symm hwf.1
      bob_stores := fun h => hst'_eq ▸ hinvB.bob_stores h
      session_reach := fun x₀ g₀ hs₀ => by
        rw [hst'_eq] at hs₀ ⊢; rcases Prod.mk.inj (Option.some.inj hs₀) with ⟨rfl, rfl⟩
        exact ⟨⟨g₁_pq, hrpq₁, hp₁, hs₁⟩, (hinvB.session_reach x g_st hsess).2⟩
      dir_eq := rfl }
  have hkot := (hinvB.bob_stores hwf.1.symm).2.1
  have hsub : ∀ f ∈ encodeDir P stB, ∃ g₀ ∈ encodeDir P st', f.1 = g₀.1 :=
    hst'_eq ▸ encodeDir_sub_of_fields rfl rfl rfl rfl rfl hkot hkot rfl
  let files_acc := filesOf ((pqRecvInputs P stB (wirePrekey :: body)
    (bytesToKey32 c.coins)).files ++ encodeDir P st')
  have hscr : scrub files_acc = filesOf (encodeDir P st') :=
    scrub_filesOf_pqInputs_accept P stB st' _ [] _ _ (fun _ h => nomatch h) (fun _ h => nomatch h) hsub
  have hnnm1 := hnnm c1 rfl
  have hDir' := pqDirInv_after_accept_same (out := out) hwf.1 hDir (Or.inr ⟨hbob, hoff⟩) hnnm1 hscr
    (by simpa [c1, toCliCallNone, hbob] using hst'_inv)
  have hbo' : (t.after r c1 0 out files_acc).bobOff = false := by simp [CliTurn.after, hoff, hnnm1]
  have hst'_after : PqPartyInv interp' P r accepted r.bob st'
      ((t.after r c1 0 out files_acc).dirs r.bob) := by
    simpa [CliTurn.after, c1, toCliCallNone, hbob, hscr] using hst'_inv
  refine ⟨s, hst'_eq,
    by rw [afterD3_eq_after_of_not_noMatch (hnnm c rfl) hnnm1]; exact pqTurnSim1A_refl hDir' hbo',
    by rw [leakRecords_eq_records_of_bobOff_false r hoff, hrec_bob], ?_,
    by simp [CliTurn.after, toCliCallNone, hcmd],
    opkUsed_eq_of_pqBobInv_oneTime_eq hwf.1
      (by unfold PqBobInv; rw [hbo']; exact hst'_after)
      (by unfold PqBobInv; rw [hoff]; exact hinvB) (by rw [hst'_eq])⟩
  rw [leakRecords_eq_records_of_bobOff_false r hbo', leakRecords_eq_records_of_bobOff_false r hoff]
  funext p; by_cases hpb : p = r.bob
  · subst hpb; rw [records_of_pqPartyInv hst'_after, hst'_eq]; simp
  · have hpc1 : p ≠ c1.party := by simpa [c1, toCliCallNone, hbob] using hpb
    simp [CliTurn.records, CliTurn.after, hpb, hpc1]

/-! ## Promotion Receive Slot Theorems -/

/-- Bob's matching-session promotion `recv` slot preserves `PqTurnSim1A` and `UAInvM`, given
`XlateInvSpecM` and `XlateExcWSpecM`. -/
theorem slot_rpk_prom_ua_of_xlateM {mode : UAMode} (hInv : XlateInvSpecM mode)
    (hExcW : XlateExcWSpecM mode) : UASlotRpkPromSpecM mode := by
  intro interp P r hext hagree hwf t t_clean c i rec_ q code out files accepted evs_pre
    hsim hbob hcmd hbun hcoins hsb hfb hbca hrec_bob hq_wire hpm hpqh hin hRel
  let interp' := interpOfParams interp P
  let S := compSemOf interp' r
  have hSem : SemReady interp' r S := compSemOf_ready interp' r hwf
  have hext' : ExternContractsHoldCli interp' := externContractsHoldCli_interpOfParams P hext
  have hagree' : ModelAgree interp' P := (modelAgree_interpOfParams interp P).mpr hagree
  have hmb : ModelHookBridge interp' P := modelHookBridge_interpOfParams hagree
  obtain ⟨hoff, htc, hDir, stB, hinvB, hwfB, heq_recv⟩ :=
    bob_recv_setup hsim hbob hcmd hbun hcoins hfb hbca hin
  subst t_clean
  let hrej_ua (s_in : HwBytes) (rc : BitVec 256) :=
    bob_recv_ua_reject_step (mode := mode) (evs_pre := evs_pre) hwf hDir hoff hbob hcmd hinvB
      s_in rc fun _ _ _ _ _ hc₀ hok₀ =>
        let hc_s := rpkProm_sanitize_clean hc₀
        let hc' := Symbolic.Swarm.Leaves.IC12Stage1MP.clean_snoc_reject c.stdin []
          ⟨hc_s.1, hc_s.2⟩ (rpkProm_sanitize_path_fail c.stdin [] hc₀) hok₀
        ⟨hc'.1, hc'.2⟩
  let c1 := toCliCallNone c
  let rc := bytesToKey32 c.coins
  have hcoins_rc : c.coins = keyToBytes32 rc := (keyToBytes32_bytesToKey32 hcoins).symm
  have hp := PqModelRel.exited_iff.mp hRel
  have hrec_map := hrec_bob; rw [records_of_pqPartyInv hinvB] at hrec_map
  rcases hsess : stB.session with _ | ⟨x, g_st⟩
  · rw [hsess] at hrec_map; cases hrec_map
  have hrec_eq : rec_ = encodeRecordUnderExtras (fun _ => x) g_st := by
    rw [hsess] at hrec_map; exact (Option.some.inj hrec_map).symm
  obtain ⟨body, hstdin, hq⟩ : ∃ body, c.stdin = wirePrekey :: body ∧ parsePreKey body = some q := by
    rcases hcs : c.stdin with _ | ⟨tag, body⟩
    · rw [hcs] at hq_wire; cases hq_wire
    · rw [hcs] at hq_wire; unfold parsePreKeyWire at hq_wire; dsimp only at hq_wire
      split_ifs at hq_wire with htag; exact ⟨body, by rw [htag]; rfl, hq_wire⟩
  have hnw_tag : c.stdin.head? ≠ some wireWhisperTag := by
    rw [hstdin, List.head?_cons, ne_eq, Option.some.injEq]
    unfold wirePrekey wireWhisperTag; decide
  unfold StdinBounded at hsb; rw [hcmd] at hsb
  have hbody_lt : body.length < 2 ^ 32 := by
    have hlt := hsb.2.1 hnw_tag; rw [hstdin, List.length_cons] at hlt; omega
  have hpm_b : EligibleForSessionPromotion rec_ (wirePrekey :: body) := hstdin ▸ hpm
  by_cases hfm : PqFieldsMatch x g_st q
  · have hobs := hp.recvPrekeyMatching stB x g_st body q rc hwfB hsess hbody_lt hq hfm
      (hstdin ▸ heq_recv)
    rcases exited_eq_pqObserve_iff.mp hobs with
        ⟨_, rfl, rfl, rfl⟩ | ⟨st', _, hok_mod, rfl, rfl, rfl⟩
    · exact hrej_ua _ _
    · have hlen_rec_bound : rec_.length < 2 ^ 32 - 2 ^ 20 :=
        Nat.lt_trans (hrec_eq ▸ (hwfB.1 x g_st hsess).2.2) (by decide)
      have hbinv := bobPromDirInv_of_pqPartyInv hwf hagree' hinvB (hbob ▸ hfb) hrec_bob
      have hq_ver : q.version = 4 := by
        have hv : (Symbolic.Swarm.CREF.Cli.pqSession x g_st).state.sessionVersion.toNat = q.version :=
          hfm.2
        rw [pqSession_sessionVersion_of_wfPq hwfB hsess] at hv; exact hv.symm
      obtain ⟨s, hst'_eq, hsim', hleak_bob, hleak_after, hsent_after, hopk_after⟩ :=
        rpk_prom_after_turn hagree hwf hDir hoff hbob hcmd (hbob ▸ hfb) hinvB hwfB hsess hrec_bob
          hstdin hq hpm_b hok_mod
      let files_acc := filesOf ((pqRecvInputs P stB (wirePrekey :: body) rc).files ++ encodeDir P st')
      refine ⟨t.after r c1 0 out files_acc, accepted, hsim', fun who ok hsched hua => ?_⟩
      let ev := runEventOf c (some (0, out))
      obtain ⟨hsched_pre, hwho_k, hok_k, hflat_eq⟩ := schedFits_recv_call hcmd hsched
      have hwho_b : who[(callStarts (flatEvents evs_pre)).length]? = some r.bob := hbob ▸ hwho_k
      have hok_b : ok (callStarts (flatEvents evs_pre)).length = true := by simpa using hok_k
      rcases hua with hcol_pre | ⟨hlive_pre, hpend_pre, ⟨g₀, ss₀, vis₀, hex₀, hnrc₀⟩⟩
      · exact Or.inl (collisionAtCliM_append [.run ev] hcol_pre)
      by_cases hcol : CollisionAfterExplainedPrefixM mode interp' r S (evs_pre ++ [.run ev])
      · exact Or.inl hcol
      have hpqh_b : ∀ q₀, parsePreKeyWire (wirePrekey :: body) = some q₀ →
          PqFromHonest t.sent q₀.message := hstdin ▸ hpqh
      have hev_cmd : ev.cmd = .recv (peerOf r r.bob) := by simp [ev, runEventOf, hcmd]
      have hev_in : ev.input = wirePrekey :: body := by simp [ev, runEventOf, runInput, hcmd, hstdin]
      obtain ⟨τ₀, ms₀, hex₀_cli, hnrc₀_cli, htr₀, _, _, _⟩ := hInv hwf hSem hsched_pre hex₀ hnrc₀
      have hc₀ := explainsCli_toClean hex₀_cli hnrc₀_cli
      obtain ⟨hrel₀, hopk₀⟩ := hlive_pre.cutRel τ₀ ⟨g₀, ms₀, hex₀_cli, hnrc₀_cli⟩
      have hwho₀ : who[(callStarts τ₀).length]? = some r.bob :=
        (coinSplit_callStarts_length_eq hex₀_cli.1) ▸ hwho_b
      obtain ⟨s', _, coins_out, sess, sess', hst'_eq', _, _, _, hhon_wire, hout⟩ :=
        pqRecvMatchingFieldsModel_accept_eval hmb hbinv hsess hrec_eq hleak_bob
          hrel₀.oooAll hrel₀.bkn hcoins hq hok_mod
      have hs_eq : s' = s := by have h := hst'_eq'.symm.trans hst'_eq; cases h; rfl
      let rec' := encodeRecordUnderExtras (fun _ => x) { g_st with session := s' }
      let mid := rpkPromMid interp' x g_st q.inner c.coins
      let e' : PromTurn := ⟨t.leakRecords r, t.sent, accepted, t.opkUsed r⟩
      let sm : StateAndMessage := { state := rec', message := List.replicate 47 0#8 ++ out }
      have hq_ik : q.identityKey.take 33 = ecKey (pubBytes interp' (secretBytes r 0)) :=
        hhon_wire q hout.hpf
      let mkC : ∀ {τ_c g_c ms_c}, who[(callStarts τ_c).length]? = some r.bob →
          Clean interp' r S who ok g_c ms_c τ_c →
          PureCRel interp' r S who ok (t.leakRecords r) t.sent accepted τ_c →
          COpkRelC interp' r S who ok (t.opkUsed r) τ_c →
          PromAcceptCall interp' r S who ok (callStarts τ_c).length e' mid τ_c rec_
            (wirePrekey :: body) sm q sess sess' coins_out _ out := fun hwho_c hc_c hrel_c hopk_c =>
        { entry := prom_entry_hyps_pure hwf ⟨⟨_, _, hc_c⟩, hrel_c, hopk_c⟩ hwho_c hleak_bob
            hlen_rec_bound hpm_b hhon_wire hpqh_b
          hj := rfl
          out := { hout with hmsg := rfl }
          ver := hout.hver, nodraw := hout.hnodraw }
      have hkb₀ : KnownBaseKeyOn interp' S g₀ (runTrace r ss₀) q :=
        (knownBaseKey_iff_on htr₀).mp
          (promXpl_knownBaseKey_of_acceptCallBy₂ (mkC hwho₀ hc₀ hrel₀ hopk₀) hc₀)
      obtain ⟨t₀, ht₀_mv⟩ :=
        prom_recvRepresentations_nonempty_of_parsePreKeyWire interp' r S g₀ ms₀ hout.hpf
      have ht₀ : t₀ ∈ recvRepresentationsOn interp' S g₀ (runTrace r ss₀) q.message :=
        recvRepresentations_eq htr₀ q.message ▸ ht₀_mv
      have hmid_rc : mid = rpkPromMid interp' x g_st q.inner (keyToBytes32 rc) := by
        dsimp [mid]; rw [hcoins_rc]
      have htag_ne := promXpl_tag_ne_wireWhisperTag_of_parsePreKeyWire hout.hpf
      have hbin : BinarySessionDecryptOk interp' P r accepted t.sent (t.leakRecords r) r.bob
          stB st' (t.dirs r.bob) x g_st (wirePrekey :: body) q.message out q.inner rc :=
        ⟨Or.inr rfl, hinvB, hwfB, hsess, hrec_eq ▸ hleak_bob, hrec_eq ▸ hlen_rec_bound,
          hpqh_b q hout.hpf, parsePreKeyWire_inner_tryFrom hout.hpf,
          Or.inr ⟨q, hout.hpf, rfl, hfm, hok_mod⟩⟩
      have hblk_eq : cliEntryEvents c ++ cliExitEvents c 0 out =
          [.recv (wirePrekey :: body), .rng (keyToBytes32 rc), .accept out] := by
        rw [cliEntryEvents_eq_recv hcmd, cliExitEvents_eq]
        simp [cliEntryEvents, cliExitEvents, toCliCallNone, hcmd, hstdin, hcoins_rc]
      have hnot_exc : ¬ SignalMsgAcceptedOnlyViaCollisionMoves interp' r S who ok g₀ ms₀
          (flatEvents evs_pre) (.recv (wirePrekey :: body))
          [.rng (keyToBytes32 rc), .accept out] q.message := by
        have hnw := hExcW hwf hSem hsched hlive_pre hex₀ hnrc₀ hev_cmd rfl hcoins ⟨t₀, ht₀⟩
          (Or.inr ⟨q, hev_in ▸ hout.hpf, rfl, hq_ver, hq_ik, hkb₀⟩) hcol τ₀ g₀ ms₀
          hex₀_cli hnrc₀_cli
        rwa [hev_in, show ev.coins = c.coins from rfl, hcoins_rc] at hnw
      have hnexc : ¬ SignalMsgAcceptedOnlyViaCollisionM mode interp' r S g₀ ss₀
          evs_pre ev q.message := fun hexc => hcol ((collisionAfterM_iff (m := mode)).mpr
        ⟨evs_pre, ev, [], g₀, ss₀, vis₀, rfl, hex₀, by
          rw [nextEventCollidesM_iff, hev_cmd, hev_in]
          exact ⟨⟨out, rfl⟩, Or.inr ⟨q, hout.hpf, Or.inl ⟨hkb₀, hq_ver, hq_ik, hexc⟩⟩⟩⟩)
      have hpk_hdr : ∀ pf, parsePreKeyWire (wirePrekey :: body) = some pf →
          pf.version = 4 ∧ pf.identityKey.take 33 = ecKey (pubBytes interp' (secretBytes r 0)) := by
        intro pf hpf; cases Option.some.inj (hpf.symm.trans hout.hpf); exact ⟨hq_ver, hq_ik⟩
      obtain ⟨hlive', hex_post_clean⟩ := recv_accept_live_and_cleanM rfl rfl hext hagree hwf hSem hInv
        hsched_pre hlive_pre hwho_b hok_b hbob hcmd hstdin hcoins hcoins_rc hmid_rc hblk_eq hbin
        ht₀_mv ht₀ hnot_exc hnexc hpk_hdr
        (fun τ_c g_c ms_c t_c hc_c hrel_c hopk_c hwho_c ht_c hnc_c hnrs_c hnac_c =>
          let hC_c := mkC hwho_c hc_c hrel_c hopk_c
          let ⟨g₁, sIdx, spIdx, pqSalt, t_m, m_step, hfr, ht_m, hpq_kn, _, hm_step, hraw⟩ :=
            prom_rawKnWitness_at_clean hext' hwf rfl hC_c hc_c ht_c hnc_c ⟨hnrs_c, hnac_c⟩
          ⟨g₁, sIdx, spIdx, pqSalt, t_m, m_step, hfr, ht_m, hpq_kn, hm_step,
            Or.inr ⟨htag_ne, q, hout.hpf, rfl,
              promXpl_hbka_of_acceptCallBy₂ hC_c (cbadG2_cleanBy_transfer hfr hc_c)⟩, hraw⟩)
        (fun τ'_pre _ _ _ _ hwho_τ' hrel'_pre hopk'_pre hc'_pre hc_ext' hB_blk hrng hcs₂ =>
          hmid_rc ▸ prom_cut_tau2_eq_mid hext hagree hwf hwho_τ' (mkC hwho_τ' hc'_pre hrel'_pre hopk'_pre)
            hc'_pre hc_ext' hB_blk hrng hcs₂ hbin)
        (fun τ'_pre _ _ hwho_τ' hc'_pre hrel'_pre hopk'_pre => by
          let hC_τ' := mkC hwho_τ' hc'_pre hrel'_pre hopk'_pre
          have hsel_τ' := prom_decSel_cases_out hC_τ'.out fun hnil =>
            prom_noDrawOK_proved _ e' τ'_pre rec_ (wirePrekey :: body) sm q sess sess' coins_out
              _ out (hnil ▸ hC_τ')
          have hrel_post := prom_accept_cRel hC_τ'
            (prom_newRecBy₂_of_sel hext' hwf rfl hC_τ' hsel_τ')
            (prom_cHist_step hext' hwf hC_τ')
          rw [hleak_after, hsent_after, hopk_after]
          dsimp only [sm, rec'] at hrel_post; rw [hs_eq] at hrel_post
          exact ⟨hrel_post, prom_opkUnused_of_cOpkRelC hC_τ'⟩)
      exact Or.inr ⟨hflat_eq ▸ hlive',
        aliceRecordPendingInSession_bob_recvM hwf hbob hcmd hsim hsim' hpend_pre,
        hex_post_clean⟩
  · have hno_fm : ∀ x₀ g₀, stB.session = some (x₀, g₀) → ¬ PqFieldsMatch x₀ g₀ q := fun x₀ g₀ hs₀ => by
      rw [hsess] at hs₀; rcases Prod.mk.inj (Option.some.inj hs₀) with ⟨rfl, rfl⟩; exact hfm
    cases hm : preKeyOfBody? body with
    | none =>
      have hobs := hp.recvPrekeyUntyped stB body q rc hwfB hbody_lt hq hm hno_fm (hstdin ▸ heq_recv)
      injection hobs with hcode hout hfiles; subst hcode hout hfiles
      exact hrej_ua _ _
    | some m =>
      obtain ⟨q₁, hq₁, hv4, _⟩ := preKeyOfBody?_some_inv hm
      cases Option.some.inj (hq.symm.trans hq₁)
      exact absurd (pqFieldsMatch_of_promoteMatch_v4 hwfB hsess hq hv4 (hrec_eq ▸ hpm_b)) hfm

end Accept

/-- Bob's matching-session promote `recv` slot preserves `PqTurnSim1A` and `UAInv`, parameterized
over `XlateExcWSpec`. -/
theorem slot_rpk_prom_ua_of_exc_w (hExcW : XlateExcWSpec) : UASlotRpkPromSpec :=
  slot_rpk_prom_ua_of_xlateM (mode := .classical) xlate_inv hExcW

end Symbolic.Proofs.Swarm.UA.SlotRpkProm
