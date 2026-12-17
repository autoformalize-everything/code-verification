/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.DefsI0
public import BugInjection.Proofs.Spec.RealPrims.SpqrEval -- proof-setup: allow-public-import
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.RealPrims.NoCollision
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits
import BugInjection.Proofs.Spec.Common443.CompRPreKeyWire
import BugInjection.Proofs.Spec.SyntheticRecvCommon.CleanTraceKit
import BugInjection.Proofs.Spec.SyntheticRecvCommon.EncMsgRepKit
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.Parse
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.Schedule
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.Gamma
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.Calls0to4Prefix.RealLeak
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.DagData
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.HandshakeWalk
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.SendTrials
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.CleanStepView -- proof-setup: allow-public-import
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.TraceSummary
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.RealDag
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.FastHex
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.RealSpqrDefs
import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.RealSpqrCert2
public import BugInjection.Proofs.Spec.SyntheticRecvChainPrivRetained.RecvNoCollision.RealWalk -- proof-setup: allow-public-import
import Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollisionAux
import Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Spqr
import Symbolic.Proofs.Swarm.CREF.TR.PQGamma
import DyLeanLemmas.DY.Bytes.Basic

/-!
# Real-Primitive + Real-SPQR Receive Collision Absence (`RealRecvNoCollision.lean`)
-/

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RealRecvNoCollision

open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (CliHooks)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoGames.LibsignalSession (SignalMessage)
open DY (Bytes ExecTrace)
open DY.DiffieHellman (dhPk)
open DY.PQKem (kemPk kemEncap)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (RunEvent CliEvent)
open DY.Libsignal.PQXDH (serializedIk)
open DY.Libsignal.PQXDH.Refinement (wirePrekeyTag)
open DY.Libsignal.PQXDH.Refinement.BundleBlob (spkPub spkSig kpkPub kpkSig)
open DY.Libsignal.TripleRatchet
  (TRState TREvent RecvChain TRSignalMsg messageVersion hmac kdfCk createChain
   trMsgKeys computeMac parseTrSignalMsg findRecvChain consumeMessageKey
   recvHalfStep x25519LowOrder u32Max spqrB2A)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup OpaqueSymbolSemantics Ghost Step VisEntry BundlePreKeyIds PreKeyFields PreKeyRep
   TrialCtx GhostAndSemMatchSetup GhostWF StepsWF StepsStateFaithful ModelRunWF
   OutputsMatch ReadsFaithfully RunMatches Explains KyberMismatchOn RecvCollisionOn
   ReselectCollisionOn BobSessionStartCollidesOrImplicitRejectsOn OpkNamed MemoCollisionOn
   preKeyWire parsePreKeyWire parsePreKey decodePreKey preKeySpqrIndex
   ecKey pubBytes secretBytes slice kyberEncapsBytes kyberDecapsBytes
   setupTrace runTrace runSteps stepView rngEntry kyberCoinEntries randTerm spqrKeyBytes
   gamma runWrapped inputKind nextBundleIds storedStates availableStates storedRatchetKeys
   ownKeys principalTerms plaintextTerms prefixTerms trialTerms honestSaltsOf
   bobDoneBaseKeys bobTrials whisperTrials preKeyRepresentationsOn recvRepresentationsOn
   getMessageSentAt_attackerKnows)
open DY.Libsignal.Composed.Refinement.Cli
  (RealPrimsMatch ReadCollisionCli ModelAcceptsTermAfterAttackerSends NextEventCollides)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (rnd encSig parse_encMsg)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession
  (ikA ikB spkB pqskB spkNonce pqNonce dhsA t4 t4_length t4_reach t5 o1 keys1 stA0)
open Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollisionAux
  (noRecvEvent bobDoneBaseKeys_eq_nil_of_no_recv not_knownBaseKeyOn_of_no_recv)
open Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision
  (extractMacSeed? extractMacSeed?_computeMac nextEventCollides_AutoFalse
   not_preKeyStartCollidesOrRejects_of_clean
   not_nextEventCollides_accepted_prekey not_nextEventCollides_accepted_whisper)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberCt1 compKyberCt1_length compKyberSs1)
open Symbolic.BugInjection.Proofs.Common443.CompRPreKeyWire (parsePreKeyWire_preKeyWire_inv)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval (gamma_hmac_real)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval
  (RealSpqrSemantics spqrRecvFuelOk spqrRecvKeyFast gamma'_spqrRecvKey_real)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision
  (kemEncap_fst_inj gamma_hkdfBlock1_real gamma_hkdfBlock2_real
   gamma_hkdfBlock3_real gamma_computeMac_trMsgKeys_real not_macTagForgeryOrCollision_nil)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CleanTraceKit (stateFaithfulBool)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.EncMsgRepKit
  (CleanStepsMatch drawsMatch_alice_init drawsMatch_take
   gamma_randTerm_ne_zero encMsg_mem_recvRepresentationsOn encMsg_faithfulInner)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.DefsI0
  (rcprSetup rcprLeakKey1 rcprSpqrState1 rcprStopEv rcprTrace rcprPubOfIdx CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained
  (cliTrace rcprTrace_take5 rcprTrace_take_succ ev
   ev0KyberEnt ev0_cmd_and_exit ev0_bundle_slices ev0_coins_facts
   ev1_to_ev2 ev2_pt_eq_ev1 ev3_to_ev4 ev4_pt_eq_ev3
   ev1_party_cmd ev2_party_cmd ev3_party_cmd ev4_party_cmd
   send_coins_ge_64 ev1_runWrapped ev3_runWrapped
   ev2_input_len_lt_2pow63 ev2_coins_ge_32 ev4_coins_ge_32 ev2_has_preKey ev2_full_fields
   ev4_whisper nextBundleIds_non_init
   pt0Clean coins0Clean key0Clean pqm0Clean m0Clean stA1Clean trClean2
   dhsB1Clean cB'Clean stB2Clean pt1Clean coins1Clean key1Clean pqm1Clean m1Clean stB3Clean
   cA0Clean trClean3 trClean4
   s0Clean s1Clean s2Clean s3Clean s4Clean cleanCallSteps ssClean ssClean_succ
   s0_next_ok s1_next_ok s2_next_ok s3_next_ok s4_next_ok runSteps_ssClean stepsWF_cleanCallSteps
   pqAddrBytes gClean gClean_sigma_22 gClean_sigma_23 gClean_sigma_24
   gClean_sigma_31 gClean_sigma_32 gClean_sigma_38 gClean_sigma_47 gClean_sigma_48 gClean_sigma_54
   gClean_addr_m0 gClean_addr_m1
   setupTrace_eq_t4_real setupRandoms_len_eq_real
   ghostAndSemMatchSetup_gClean_real interp_kyberEncaps_rcpr interp_kyberDecaps_rcpr)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.DagData
  (sendPtTs sendPtBytes getSendRow)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.HandshakeWalk
  (r0 setupTrace_r0_eq_t4)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.SendTrials
  (sendPtBytes_len_lt8 allSeedTuples)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision
  (visOfSteps visClean visClean_succ stepView_s0 stepView_s1 stepView_s2 stepView_s3 stepView_s4
   trClean2_sent_eqs trClean4_sent_53 summary_at_2 summary_at_4 bobCtx2 bobTrials_at_2)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.RealDag
  (realDagBytes SafeMemoReal SafeMemo2Real TermAtReal safeMemoReal_plaintext
   safeMemoReal_toSafeMemo2Real not_memoCollisionOn_of_safeMemo2_real
   safeMemo2Real_trState_of_dr termAtReal_lit_b)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.FastHex
  (ev1In_eq ev2In_eq ev3In_eq ev2InFast_ver_eq_4 ev2InFast_spqrIdx_eq_1)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.RealSpqrDefs
  (aliceOwnSalt0Bytes aliceOwnSalt1Bytes bobOwnSalt2Bytes bobOwnSalt3Bytes
   computeTrMacPureFast_eq aliceSaltCovered bobSaltNeMac)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.RealSpqrCert2
  (spqr_recv4_fuel spqr_recv4_keys call4_mac_certs)
open Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RecvNoCollision.RealWalk
  (cls₀ validCoinLens_cls₀ runTrace_eq_r0_real availableStates_eq_r0_real honestSaltsOf_eq_r0_real
   memoCollisionOn_eq_r0_real bobTrials_eq_r0_real recvCollisionOn_eq_r0_real
   HandshakeAtReal handshake_termAtReal pqSecrets_safeMemoReal spqr_send0_real
   send_step_at_real safeMemoReal_of_seedTrialOk walk_calls_0_to_3_real
   ikA_pub_eq_real ev1_exit_real ev3_exit_real)

attribute [local irreducible] Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.ev

/-! ## 1. Scoped `¬ KyberMismatchOn` & `¬ ReadCollisionCli` on `ssClean cls₀` -/

public theorem not_kyberMismatchOn_o1_real {interp : ExternInterpretation} {W : CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {p : PreKeyFields} {x : PreKeyRep}
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp, W) r) (hxct : x.ct = o1.ct) :
    ¬ KyberMismatchOn interp r S (gClean r cls₀) p x := by
  rintro ⟨_, _, _, hct_eq, _, _, henc, hndec⟩
  have hpqpk : r.pqpkPubTerm = kemPk pqskB :=
    Symbolic.Swarm.CREF.b1_setupPublic_6 r (by rw [hfit.2.2.1, hfit.2.2.2]; decide)
  have ho1_ct : o1.ct = (kemEncap (kemPk pqskB) (rnd 23 32)).1 := by
    dsimp only [o1, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOut,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOutOpt,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOut,
      Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt,
      DY.Libsignal.PQXDH.aliceAgreement]; rw [t4_length]; rfl
  rw [hxct, ho1_ct, hpqpk] at hct_eq
  obtain ⟨_, rfl⟩ := kemEncap_fst_inj hct_eq.symm
  have hr23 : gamma interp S (gClean r cls₀) (rnd 23 32) = ev0KyberEnt :=
    (gamma_randTerm_ne_zero interp S (gClean r cls₀) (by decide : 32 ≠ 0)).trans
      (gClean_sigma_23 r cls₀ 32)
  have henc_rcpr : kyberEncapsBytes interp r (gamma interp S (gClean r cls₀) (rnd 23 32)) =
      some (compKyberCt1, compKyberSs1) := by
    unfold kyberEncapsBytes
    have henc_k : interp DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol
        [rcprSetup.kyberPk, ev0KyberEnt] = some (compKyberCt1 ++ compKyberSs1) :=
      interp_kyberEncaps_rcpr hfit.1.2.2
    rw [show r.opaqueBytes r.pqpkPubTerm = rcprSetup.kyberPk from
        hfit.1.1.2.2.2.2.2.2.2.2.2.2.1, hr23, henc_k]
    simp [List.take_left' compKyberCt1_length, List.drop_left' compKyberCt1_length]
  rw [henc_rcpr] at henc; injection henc with hp; obtain ⟨rfl, rfl⟩ := Prod.mk.inj hp
  exact hndec (by
    unfold kyberDecapsBytes; rw [hfit.1.1.2.2.2.2.2.2.2.2.2.2.2.2.1]
    exact interp_kyberDecaps_rcpr hfit.1.2.2)

private theorem not_readCollisionCli_ssClean_2_real {interp : ExternInterpretation}
    (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (evs : List CliEvent) :
    ¬ ReadCollisionCli interp r S (gClean r cls₀) (ssClean cls₀ 2) evs := by
  rintro ⟨_, _, _, ss₁, _, m, _, _, _, hss_eq, _, _, _, hscol⟩
  have hm : m ∈ [s0Clean, s1Clean cls₀] :=
    (show [s0Clean, s1Clean cls₀] = ss₁ ++ m :: _ from hss_eq) ▸
      List.mem_append_right _ List.mem_cons_self
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl <;> exact hscol

private theorem not_readCollisionCli_ssClean_4_real {interp : ExternInterpretation} {W : CliHooks}
    {r : ProtocolSetup} (S : OpaqueSymbolSemantics) (evs : List CliEvent)
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp, W) r) :
    ¬ ReadCollisionCli interp r S (gClean r cls₀) (ssClean cls₀ 4) evs := by
  rintro ⟨_, _, _, ss₁, _, _, _, _, _, hss_eq, _, _, _, hscol⟩
  change [s0Clean, s1Clean cls₀, s2Clean, s3Clean cls₀] = ss₁ ++ _ :: _ at hss_eq
  rcases ss₁ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;>
    simp only [List.cons_append, List.nil_append, List.cons.injEq] at hss_eq
  · rcases hss_eq with ⟨rfl, _⟩; exact hscol
  · rcases hss_eq with ⟨_, rfl, _⟩; exact hscol
  · rcases hss_eq with ⟨rfl, rfl, rfl, _⟩
    rw [show runTrace r [s0Clean, s1Clean cls₀] = trClean2 cls₀ by
      unfold runTrace; rw [setupTrace_eq_t4_real hfit]; exact (runSteps_ssClean cls₀).2.2.1] at hscol
    rcases hscol with ⟨_, _, _, _, _, _, hget_ct, _, hkm⟩
    exact not_kyberMismatchOn_o1_real hfit
      (Option.some.inj (hget_ct.symm.trans (trClean2_sent_eqs cls₀).2.1)) hkm
  · rcases hss_eq with ⟨_, _, _, rfl, _⟩; exact hscol
  · have hlen := congrArg List.length hss_eq.2.2.2.2; simp at hlen

/-! ## 2. Clean `Explains` & `ModelAcceptsTermAfterAttackerSends` on `cls₀` -/

private theorem filter_kyber_kind (t : Bytes) {k : DY.Libsignal.Composed.Refinement.VisEventKind}
    (hne : (.rng == k) = false) : ((kyberCoinEntries t).filter (·.kind == k)) = [] :=
  List.filter_eq_nil_iff.mpr fun _ hv => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hv; simp [hne]

public theorem visClean_2_terms_real {iw : ExternInterpretation × CliHooks} {r : ProtocolSetup}
    (hfit : CliSetupMatchesRealPinned rcprSetup iw r) :
    plaintextTerms (visClean r cls₀ 2) = [randTerm 31 32] ∧
    ((visClean r cls₀ 2).filter (·.kind == .send)).flatMap (·.terms) =
      [o1.ek, o1.ct, m0Clean cls₀] := by
  have hv2 : visClean r cls₀ 2 =
      stepView s0Clean t4 (runWrapped (ev 0)) ++ stepView (s1Clean cls₀) t5 true := by
    unfold visClean ssClean cleanCallSteps; rw [setupTrace_eq_t4_real hfit]
    dsimp only [List.take, visOfSteps]; rw [s0_next_ok.1, ev1_runWrapped, List.append_nil]
  rw [hv2, stepView_s0, stepView_s1]; unfold plaintextTerms
  simp [cls₀, rngEntry, filter_kyber_kind _ (k := .pt) rfl,
    filter_kyber_kind _ (k := .send) rfl, List.filter_append]

public theorem visClean_4_terms_real {iw : ExternInterpretation × CliHooks} {r : ProtocolSetup}
    (hfit : CliSetupMatchesRealPinned rcprSetup iw r) :
    plaintextTerms (visClean r cls₀ 4) = [randTerm 31 32, randTerm 47 32] ∧
    ((visClean r cls₀ 4).filter (·.kind == .send)).flatMap (·.terms) =
      [o1.ek, o1.ct, m0Clean cls₀, m1Clean cls₀] := by
  obtain ⟨hpt2, hs2⟩ := visClean_2_terms_real hfit
  have hv3 : visClean r cls₀ 3 =
      visClean r cls₀ 2 ++ stepView s2Clean (trClean2 cls₀) (runWrapped (ev 2)) := by
    rw [visClean_succ (by decide) (s := s2Clean) rfl]; unfold runTrace
    rw [setupTrace_eq_t4_real hfit, (runSteps_ssClean cls₀).2.2.1]
  have hv4 : visClean r cls₀ 4 =
      visClean r cls₀ 3 ++ stepView (s3Clean cls₀) (trClean3 cls₀) false := by
    rw [visClean_succ (by decide) (s := s3Clean cls₀) rfl]; unfold runTrace
    rw [setupTrace_eq_t4_real hfit, (runSteps_ssClean cls₀).2.2.2.1, ev3_runWrapped]
  rw [hv4, hv3, stepView_s2, stepView_s3]; unfold plaintextTerms at hpt2 ⊢
  simp [cls₀, rngEntry, List.filter_append, hpt2, hs2]

private theorem stepsWF_of_append : ∀ {a b : List Step} {tr : ExecTrace},
    StepsWF (a ++ b) tr → StepsWF a tr
  | [], _, _, _ => trivial
  | _ :: _, _, _, h => ⟨h.1, h.2.1, stepsWF_of_append h.2.2⟩

private theorem modelRunWF_ssClean_real {iw : ExternInterpretation × CliHooks} {r : ProtocolSetup}
    (hfit : CliSetupMatchesRealPinned rcprSetup iw r) (k : Nat) :
    ModelRunWF r (ssClean cls₀ k) := by
  have hsf : StepsStateFaithful r (cleanCallSteps cls₀) := by
    have hbool : stateFaithfulBool (cleanCallSteps cls₀) = true := by decide +kernel
    intro i j si sj p m b hij hsi hsj hli _ hlj
    have hjlt := (List.getElem?_eq_some_iff.mp hsj).1
    have hj := List.all_eq_true.mp (List.all_eq_true.mp hbool i
      (List.mem_range.mpr (Nat.lt_trans hij hjlt))) j (List.mem_range.mpr hjlt)
    rw [hsi, hsj] at hj; dsimp only at hj; rw [hli, hlj] at hj; simp [hij] at hj
  have hfull : ModelRunWF r (cleanCallSteps cls₀) :=
    ⟨setupRandoms_len_eq_real hfit, setupTrace_eq_t4_real hfit ▸ t4_reach,
     setupTrace_eq_t4_real hfit ▸ stepsWF_cleanCallSteps validCoinLens_cls₀, hsf⟩
  rw [← List.take_append_drop k (cleanCallSteps cls₀)] at hfull
  refine ⟨hfull.1, hfull.2.1, stepsWF_of_append hfull.2.2.1,
    fun i j si sj p m bb hij hi hj hload hok hload' => ?_⟩
  have hilt := (List.getElem?_eq_some_iff.mp hi).1; have hjlt := (List.getElem?_eq_some_iff.mp hj).1
  unfold ssClean at hi hj hok hilt hjlt
  exact hfull.2.2.2 i j si sj p m bb hij (by rw [List.getElem?_append_left hilt]; exact hi)
    (by rw [List.getElem?_append_left hjlt]; exact hj) hload
    (by rwa [List.take_append_of_le_length (Nat.le_of_lt hilt)]) hload'

private theorem ssClean_succ_of_get {k : Nat} {s : Step} (hk : k < 5)
    (hs : (cleanCallSteps cls₀)[k]? = some s) :
    ssClean cls₀ (k + 1) = ssClean cls₀ k ++ [s] := by
  obtain ⟨s', hs', heq⟩ := ssClean_succ cls₀ hk; rw [hs] at hs'; cases hs'; exact heq

private theorem ghostWF_visClean_real {iw : ExternInterpretation × CliHooks} {r : ProtocolSetup}
    (m : Nat) (hm : m ≤ 5) (hfit : CliSetupMatchesRealPinned rcprSetup iw r) :
    GhostWF (gClean r cls₀) (visClean r cls₀ m) := by
  have hrs := runSteps_ssClean cls₀
  have hrun : ∀ k, runTrace r (ssClean cls₀ k) = runSteps (ssClean cls₀ k) t4 := fun _ => by
    unfold runTrace; rw [setupTrace_eq_t4_real hfit]
  have hrandInj : ∀ {a b c d : Nat}, randTerm a b = randTerm c d → a = c ∧ b = d := fun h =>
    have h' := DY.BytesView.pack_inj.mp h
    ⟨congrArg DY.Random.Random.timestamp h', congrArg DY.Random.Random.size h'⟩
  let RngOk (v : VisEntry) : Prop :=
    v.kind = .rng → ∀ ts n, n ≠ 0 → randTerm ts n ∈ v.terms → ((gClean r cls₀).σ ts n).length = n
  let SendOk (v : VisEntry) : Prop :=
    v.kind = .send →
      (v.layout = .preKeySend → ∀ ek ct msg pm, v.terms = [ek, ct, msg] →
        parseTrSignalMsg msg = some pm → (gClean r cls₀).addr pm.wire = pqAddrBytes) ∧
      (v.layout = .whisper → ∀ msg pm, v.terms = [msg] →
        parseTrSignalMsg msg = some pm → (gClean r cls₀).addr pm.wire = [])
  have mk3 : ∀ {v1 v3 : VisEntry} {ts n : Nat}, v1.kind ≠ .rng → v1.kind ≠ .send →
      ((gClean r cls₀).σ ts n).length = n → v3.kind ≠ .rng → SendOk v3 →
      (∀ v ∈ [v1, rngEntry (randTerm ts n), v3], RngOk v) ∧
      (∀ v ∈ [v1, rngEntry (randTerm ts n), v3], SendOk v) :=
    fun h1r h1s hr h3r h3s =>
      ⟨fun _ hv hk _ _ _ hm => by
         simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
         rcases hv with rfl | rfl | rfl
         · exact absurd hk h1r
         · obtain ⟨rfl, rfl⟩ := hrandInj (by simpa [rngEntry] using hm); exact hr
         · exact absurd hk h3r,
       fun _ hv hk => by
         simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
         rcases hv with rfl | rfl | rfl
         · exact absurd hk h1s
         · cases hk
         · exact h3s hk⟩
  have hstep : ∀ k < 5, ∀ s, (cleanCallSteps cls₀)[k]? = some s →
      (∀ v ∈ stepView s (runTrace r (ssClean cls₀ k)) (runWrapped (ev k)), RngOk v) ∧
      (∀ v ∈ stepView s (runTrace r (ssClean cls₀ k)) (runWrapped (ev k)), SendOk v) := by
    intro k hk s hs
    match k with
    | 0 =>
      injection hs with hs0; subst hs0; rw [hrun 0, hrs.1, stepView_s0]
      refine ⟨fun v hv hk ts n _ hmem => ?_, fun v hv hks => by
        simp only [kyberCoinEntries, List.mem_cons, List.mem_append, List.mem_map,
          List.not_mem_nil, or_false, rngEntry] at hv
        rcases hv with rfl | rfl | ⟨_, _, rfl⟩ | rfl <;> cases hks⟩
      simp only [kyberCoinEntries, List.mem_cons, List.mem_append, List.mem_map,
        List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | ⟨_, _, rfl⟩ | rfl
      · cases hk
      · obtain ⟨rfl, rfl⟩ := hrandInj (by simpa [rngEntry] using hmem)
        rw [gClean_sigma_22]; exact List.length_take_of_le (by simp [ev0_coins_facts.1])
      · obtain ⟨rfl, rfl⟩ := hrandInj (by simpa using hmem)
        rw [gClean_sigma_23]; exact ev0_coins_facts.2.2.2.1
      · obtain ⟨rfl, rfl⟩ := hrandInj (by simpa [rngEntry] using hmem)
        rw [gClean_sigma_24]; exact List.length_take_of_le (by simp [ev0_coins_facts.1])
    | 1 =>
      injection hs with hs1; subst hs1
      rw [hrun 1, hrs.2.1, ev1_runWrapped, stepView_s1]
      dsimp only [cls₀, List.cons_append, List.nil_append]
      refine mk3 (fun h => by cases h) (fun h => by cases h)
        (by rw [gClean_sigma_32]; exact List.length_take_of_le (send_coins_ge_64 (s := 0) (by decide)))
        (fun h => by cases h) fun _ => ⟨fun _ _ _ _ pm ht hp => ?_, fun h => (by cases h)⟩
      rcases (List.cons.inj ht).2 |> List.cons.inj |> And.right |> List.singleton_inj.mp with rfl
      rw [m0Clean, parse_encMsg] at hp; injection hp with hpm; subst hpm; exact gClean_addr_m0 r cls₀
    | 2 =>
      injection hs with hs2; subst hs2
      rw [hrun 2, hrs.2.2.1, stepView_s2]
      exact mk3 (fun h => by cases h) (fun h => by cases h)
        (by rw [gClean_sigma_38]; exact List.length_take_of_le ev2_coins_ge_32)
        (fun h => by cases h) (fun h => (by cases h))
    | 3 =>
      injection hs with hs3; subst hs3
      rw [hrun 3, hrs.2.2.2.1, ev3_runWrapped, stepView_s3]
      dsimp only [cls₀, List.cons_append, List.nil_append]
      refine mk3 (fun h => by cases h) (fun h => by cases h)
        (by rw [gClean_sigma_48]; exact List.length_take_of_le (send_coins_ge_64 (s := 1) (by decide)))
        (fun h => by cases h) fun _ => ⟨fun h => (by cases h), fun _ _ pm ht hp => ?_⟩
      rcases List.singleton_inj.mp ht with rfl
      rw [m1Clean, parse_encMsg] at hp; injection hp with hpm; subst hpm; exact gClean_addr_m1 r cls₀
    | 4 =>
      injection hs with hs4; subst hs4
      rw [hrun 4, hrs.2.2.2.2.1, ev4_whisper.1, stepView_s4]
      exact mk3 (fun h => by cases h) (fun h => by cases h)
        (by rw [gClean_sigma_54]; exact List.length_take_of_le ev4_coins_ge_32)
        (fun h => by cases h) (fun h => (by cases h))
    | _ + 5 => omega
  have hsteps : ∀ j ≤ 5,
      (∀ v ∈ visClean r cls₀ j, RngOk v) ∧ (∀ v ∈ visClean r cls₀ j, SendOk v) := fun j hj => by
    induction j with
    | zero => exact ⟨fun _ hv => (by cases hv), fun _ hv => (by cases hv)⟩
    | succ k ih =>
      obtain ⟨s, hs, _⟩ := ssClean_succ cls₀ (k := k) (by omega); rw [visClean_succ (by omega) hs]
      have h1 := ih (by omega); have h2 := hstep k (by omega) s hs
      exact ⟨fun v hv => (List.mem_append.mp hv).elim (h1.1 v) (h2.1 v),
             fun v hv => (List.mem_append.mp hv).elim (h1.2 v) (h2.2 v)⟩
  obtain ⟨hrng, hsend⟩ := hsteps m hm
  exact ⟨hrng, fun _ => by unfold gClean; dsimp only; split <;> [exact .inr rfl; exact .inl rfl], hsend⟩

private theorem parsePreKeyWire_cons_and_tryFrom {b : HwBytes} {p : PreKeyFields}
    (hp : parsePreKeyWire b = some p) :
    (∃ body, b = wirePrekeyTag :: body) ∧
    SignalMessage.tryFrom protoSignalCodec p.message = .ok p.inner := by
  unfold parsePreKeyWire at hp; rcases b with _ | ⟨tag, body⟩; · cases hp
  dsimp only at hp; split at hp; swap; · cases hp
  subst tag; refine ⟨⟨body, rfl⟩, ?_⟩
  unfold parsePreKey at hp; rcases body with _ | ⟨_, rest⟩; · cases hp
  dsimp only at hp; split at hp; · cases hp
  rcases hdec : decodePreKey rest with _ | m <;> rw [hdec] at hp; · cases hp
  dsimp only at hp
  rcases h1 : m.baseKey with _ | bk <;> rcases h2 : m.identityKey with _ | ik <;>
    rcases h3 : m.message with _ | msg <;> rcases h4 : m.signedPreKeyId with _ | sid <;>
    simp [h1, h2, h3, h4] at hp
  rcases htr : SignalMessage.tryFrom protoSignalCodec msg with _ | inner <;> rw [htr] at hp
  · cases hp.2
  · injection hp.2 with hp'; subst hp'; exact htr

public theorem cleanPreKeyRep_mem_2_real {interp : ExternInterpretation} {W : CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp, W) r) (hSpqr : RealSpqrSemantics S)
    (hghost : GhostAndSemMatchSetup interp r S (gClean r cls₀)) :
    ⟨o1.ek, o1.ct, m0Clean cls₀⟩ ∈
      preKeyRepresentationsOn interp r S (gClean r cls₀) (runTrace r (ssClean cls₀ 2)) (ev 2).input ∧
    OpkNamed r (ev 2).input false := by
  have hh := handshake_termAtReal ([] : List Bytes) hfit hghost
  rw [show runTrace r (ssClean cls₀ 2) = trClean2 cls₀ by
    unfold runTrace; rw [setupTrace_eq_t4_real hfit, (runSteps_ssClean cls₀).2.2.1]]
  obtain ⟨hs25, hs26, hs37⟩ := trClean2_sent_eqs cls₀
  obtain ⟨p₂, hp₂⟩ := ev2_has_preKey; have hfull := ev2_full_fields hp₂
  have hev2_in : (ev 2).input = preKeyWire none 7#32 9#32 r.regIdA
      (ecKey (pubBytes interp (secretBytes r 0))) (gamma interp S (gClean r cls₀) o1.ek)
      (gamma interp S (gClean r cls₀) o1.ct) (gamma interp S (gClean r cls₀) (m0Clean cls₀)) := by
    injection (ev1_to_ev2.symm.trans (ev1_exit_real hfit hSpqr hghost)) with hpair
    exact (Prod.mk.inj hpair).2
  obtain ⟨_, hp₂_ct, hp₂_bk, hp₂_msg⟩ :=
    parsePreKeyWire_preKeyWire_inv hev2_in ev2_input_len_lt_2pow63 hp₂
  have hopk : OpkNamed r (ev 2).input false := ⟨p₂, hp₂, hfull.2.2.1⟩
  have hrk_len : (gamma interp S (gClean r cls₀) (dhPk stA0.dhs)).length = 32 := by
    change (gamma interp S (gClean r cls₀) (dhPk dhsA)).length = 32; rw [hh.pk4.gamma_eq]; decide +kernel
  have hver : p₂.version = 4 := by
    have hc := ev2InFast_ver_eq_4; rw [← ev2In_eq, hp₂, Option.map_some] at hc; exact Option.some.inj hc
  refine ⟨⟨getMessageSentAt_attackerKnows hs25, getMessageSentAt_attackerKnows hs26,
    getMessageSentAt_attackerKnows hs37,
    ⟨p₂, hp₂, by rw [List.take_of_length_le (Nat.le_of_eq (by rw [hfull.2.2.2.2.2.1]; decide)), hp₂_bk],
      hp₂_ct, hp₂_msg, hver, by rw [hfull.2.1, hfit.1.1.2.2.2.2.1]; rfl,
      by rw [hfull.2.2.2.1, hfit.1.1.2.2.2.2.2.1]; rfl,
      by dsimp only [ProtocolSetup.ikASecBytes]; rw [hfull.2.2.2.2.2.2.1, ikA_pub_eq_real hfit]
         exact List.take_of_length_le (Nat.le_of_eq (by decide : (ecKey (rcprPubOfIdx ⟨0, by decide⟩)).length = 33)),
      false, hopk⟩,
    p₂, hp₂, encMsg_faithfulInner hp₂_msg.symm hrk_len (parsePreKeyWire_cons_and_tryFrom hp₂).2⟩, hopk⟩

public theorem m1Clean_mem_recvRepresentationsOn_4_real {interp : ExternInterpretation} {W : CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp, W) r) (hSpqr : RealSpqrSemantics S)
    (hghost : GhostAndSemMatchSetup interp r S (gClean r cls₀)) :
    m1Clean cls₀ ∈ recvRepresentationsOn interp S (gClean r cls₀)
      (runTrace r (ssClean cls₀ 4)) ((ev 4).input.drop 1) := by
  have w := walk_calls_0_to_3_real (pts := [randTerm (sendPtTs 0) 32, randTerm (sendPtTs 1) 32])
    hfit hSpqr hghost List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
  rw [show runTrace r (ssClean cls₀ 4) = trClean4 cls₀ by
    unfold runTrace; rw [setupTrace_eq_t4_real hfit, (runSteps_ssClean cls₀).2.2.2.2.1]]
  have hin4 : (ev 4).input = wireWhisperTag :: gamma interp S (gClean r cls₀) (m1Clean cls₀) := by
    injection (ev3_to_ev4.symm.trans (ev3_exit_real hfit hSpqr hghost)) with hpair
    exact (Prod.mk.inj hpair).2
  have hrk_len : (gamma interp S (gClean r cls₀) (dhPk (stB2Clean cls₀).dhs)).length = 32 := by
    change (gamma interp S (gClean r cls₀) (dhPk dhsB1Clean)).length = 32; rw [w.t_pk5.gamma_eq]; decide +kernel
  exact encMsg_mem_recvRepresentationsOn (getMessageSentAt_attackerKnows (trClean4_sent_53 cls₀))
    (show (ev 4).input.drop 1 = _ by rw [hin4]; rfl).symm hrk_len

private def cleanInitIds (m : Nat) : Option BundlePreKeyIds :=
  if m = 0 then none else some (none, 7#32, 9#32)

private theorem noRecv_take2 : (rcprTrace.take 2).all noRecvEvent = true := by
  rw [rcprTrace_take_succ (by decide : 1 < 5), rcprTrace_take_succ (by decide : 0 < 5)]
  change ([.run (ev 0), .run (ev 1)] : List CliEvent).all _ = true
  simp [noRecvEvent, ev0_cmd_and_exit.2.1, ev1_party_cmd.2]

private theorem runMatches_clean_0_real {interp W r S}
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp, W) r)
    (hghost : GhostAndSemMatchSetup interp r S (gClean r cls₀)) :
    RunMatches interp r S (gClean r cls₀) (setupTrace r) s0Clean (ev 0)
      (stepView s0Clean (setupTrace r) (runWrapped (ev 0))) none := by
  obtain ⟨hp0, hcmd0, hex0, _⟩ := ev0_cmd_and_exit
  obtain ⟨hlen_in, hbyte4, _, hsl46, hsl79, hsl147, hsl1716, _⟩ := ev0_bundle_slices
  have hNe : r.alice ≠ r.bob := by rw [hfit.2.2.1, hfit.2.2.2]; decide
  have hh := handshake_termAtReal ([] : List Bytes) hfit hghost
  rw [setupTrace_eq_t4_real hfit]
  refine ⟨rfl, by rw [hp0]; rfl, by rw [hcmd0]; trivial, hfit.2.2.2.symm, s0_next_ok.2,
    ⟨[], hex0⟩, rfl,
    ⟨.recv, [dhPk spkB, DY.Signature.sign ikB spkNonce (DY.Libsignal.PQXDH.encodeEC (dhPk spkB)),
        kemPk pqskB, DY.Signature.sign ikB pqNonce (DY.Libsignal.PQXDH.encodeKEM (kemPk pqskB))],
        .bundle, none⟩,
    rngEntry (randTerm 22 32) :: (kyberCoinEntries (randTerm 23 32) ++
      [{ rngEntry (randTerm 24 32) with anchor := some 27 }]),
    [], by rw [stepView_s0, List.append_nil],
    ⟨by unfold inputKind; rw [hcmd0], ⟨hlen_in, ?_, ?_, ?_, ?_⟩, hbyte4⟩,
    drawsMatch_alice_init interp r S (gClean r cls₀) ev0_coins_facts.1
      ev0_coins_facts.2.2.2.1 ev0_coins_facts.2.2.2.2.2
      (gClean_sigma_22 r cls₀ 32) (gClean_sigma_23 r cls₀ 32) (gClean_sigma_24 r cls₀ 32),
    by unfold OutputsMatch; rw [hex0, hcmd0]; rfl, trivial, fun _ _ => trivial⟩
  · unfold spkPub; rw [hsl46, hh.pk2.gamma_eq]; decide +kernel
  · unfold spkSig; rw [hsl79, ← hfit.1.1.2.2.2.2.2.2.2.2.2.1]
    erw [← hghost.2.1 r.spkSigTerm (by simp)]
    exact congrArg (gamma interp S (gClean r cls₀)) (Symbolic.Swarm.CREF.b1_setupPublic_5 r hNe)
  · unfold kpkPub; rw [hsl147, ← hfit.1.1.2.2.2.2.2.2.2.2.2.2.1]
    erw [← hghost.2.1 r.pqpkPubTerm (by simp)]
    exact congrArg (fun x => DY.Libsignal.Composed.Refinement.kyberKey (gamma interp S (gClean r cls₀) x))
      (Symbolic.Swarm.CREF.b1_setupPublic_6 r hNe)
  · unfold kpkSig; rw [hsl1716, ← hfit.1.1.2.2.2.2.2.2.2.2.2.2.2.1]
    erw [← hghost.2.1 r.pqpkSigTerm (by simp)]
    exact congrArg (gamma interp S (gClean r cls₀)) (Symbolic.Swarm.CREF.b1_setupPublic_7 r hNe)

private theorem outputsMatch_recv_pt {interp r S g evR ts ptBytes anc}
    (hex : evR.exit = some (0, ptBytes)) (hcmd : ∃ p, evR.cmd = .recv p)
    (hgam : g.σ ts 32 = ptBytes) :
    OutputsMatch interp r S g evR [⟨.accept, [rnd ts 32], .single, anc⟩] (some (none, 7#32, 9#32)) := by
  obtain ⟨_, hcmd⟩ := hcmd; unfold OutputsMatch; rw [hex, hcmd]; refine ⟨_, rfl, rfl, ?_⟩
  simp only [List.map_cons, List.map_nil]; unfold rnd
  rw [Symbolic.Swarm.CREF.TR.gamma_rand]; simp only [show (32 : Nat) ≠ 0 by decide, ↓reduceIte, hgam]

private theorem runMatches_clean_send {interp r S tr me stH cl pq e outV tsPt tsC peer outB}
    (hp : some me = some e.party)
    (hcmd : e.cmd = .send peer)
    (hok : (Step.messageEncrypt me stH cl pq).ok tr = true) (hex : e.exit = some (0, outB))
    (hview : stepView (.messageEncrypt me stH cl pq) tr (runWrapped e) =
      ⟨.pt, [randTerm tsPt 32], .single, none⟩ :: ([rngEntry (randTerm tsC 64)] ++ [outV]))
    (hpt : (gClean r cls₀).σ tsPt 32 = e.input)
    (hcLen : 64 ≤ e.coins.length) (hc : (gClean r cls₀).σ tsC 64 = e.coins.take 64)
    (hout : OutputsMatch interp r S (gClean r cls₀) e [outV] (some (none, 7#32, 9#32))) :
    RunMatches interp r S (gClean r cls₀) tr (.messageEncrypt me stH cl pq) e
      (stepView (.messageEncrypt me stH cl pq) tr (runWrapped e)) (some (none, 7#32, 9#32)) :=
  ⟨rfl, hp, by rw [hcmd]; trivial, trivial, hok, ⟨outB, hex⟩, rfl,
   ⟨.pt, [randTerm tsPt 32], .single, none⟩, [rngEntry (randTerm tsC 64)], [outV], hview,
   ⟨by unfold inputKind; rw [hcmd],
    by simp [gamma_randTerm_ne_zero interp S (gClean r cls₀) (by decide : 32 ≠ 0), hpt]⟩,
   drawsMatch_take interp r S (gClean r cls₀) (by decide) hcLen hc, hout, trivial, fun _ _ => trivial⟩

private theorem cleanStepsMatch_upto_real {interp W r S}
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp, W) r) (hSpqr : RealSpqrSemantics S)
    (hghost : GhostAndSemMatchSetup interp r S (gClean r cls₀)) :
    ∀ k ≤ 5, CleanStepsMatch interp r S (gClean r cls₀) none (cleanInitIds k) (setupTrace r)
        (ssClean cls₀ k) (rcprTrace.take k) (visClean r cls₀ k)
  | 0, _ => .nil none (setupTrace r)
  | j + 1, hle => by
    have hj5 : j < 5 := by omega
    have hm_prev := cleanStepsMatch_upto_real hfit hSpqr hghost j (by omega)
    obtain ⟨s, hs, _⟩ := ssClean_succ cls₀ hj5
    rw [ssClean_succ_of_get hj5 hs, rcprTrace_take_succ hj5, visClean_succ hj5 hs]
    have hids_pos : ∀ {m : Nat}, 0 < m → m < 5 →
        cleanInitIds (m + 1) = nextBundleIds (cleanInitIds m) (ev m) := fun {m} h0 h5 => by
      have hm : m ≠ 0 := by omega
      simp only [cleanInitIds, hm, ↓reduceIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
      rw [nextBundleIds_non_init hm h5]
    have hrun := fun (m : Nat) => show runSteps (ssClean cls₀ m) (setupTrace r) =
      runSteps (ssClean cls₀ m) t4 by rw [setupTrace_eq_t4_real hfit]
    have hrs := runSteps_ssClean cls₀
    match j with
    | 0 =>
      injection hs with hs0; subst hs0
      exact hm_prev.snoc ev0_bundle_slices.2.2.1.symm (runMatches_clean_0_real hfit hghost)
    | 1 =>
      injection hs with hs1; subst hs1
      refine hm_prev.snoc (hids_pos (by decide) (by decide)) ?_
      have hev1_out := ev1_exit_real hfit hSpqr hghost; obtain ⟨hp1, hcmd1⟩ := ev1_party_cmd
      dsimp only [runTrace]; rw [hrun 1, hrs.2.1]
      exact runMatches_clean_send (by rw [hp1]) hcmd1
        (s1_next_ok cls₀).2 hev1_out (by rw [ev1_runWrapped]; exact stepView_s1 cls₀)
        (gClean_sigma_31 r cls₀ 32) (send_coins_ge_64 (s := 0) (by decide))
        (gClean_sigma_32 r cls₀ 64)
        (by unfold OutputsMatch; rw [hev1_out, hcmd1]; exact ⟨_, rfl, rfl, none, 7#32, 9#32, rfl, rfl⟩)
    | 2 =>
      injection hs with hs2; subst hs2
      refine hm_prev.snoc (hids_pos (by decide) (by decide)) ?_
      have hrun2 : runSteps (ssClean cls₀ 2) (setupTrace r) = trClean2 cls₀ := (hrun 2).trans hrs.2.2.1
      obtain ⟨hp2, hcmd2⟩ := ev2_party_cmd
      obtain ⟨hrep2, hopk2⟩ := cleanPreKeyRep_mem_2_real hfit hSpqr hghost
      have hbks_nil := bobDoneBaseKeys_eq_nil_of_no_recv hfit.1.1.1
        ⟨hghost, ghostWF_visClean_real 2 (by decide) hfit, modelRunWF_ssClean_real hfit 2,
          hm_prev.toMatchesEventsAt⟩ noRecv_take2
      exact ⟨rfl, by rw [hp2]; rfl, by rw [hcmd2]; trivial, hfit.2.2.1.symm,
        by rw [hrun2]; exact (s2_next_ok cls₀).2, ⟨_, ev2_pt_eq_ev1⟩, rfl,
        ⟨.recv, [o1.ek, o1.ct, m0Clean cls₀], .preKeyRecv, none⟩, [rngEntry (randTerm 38 32)],
        [⟨.accept, [pt0Clean], .single, some 40⟩],
        by dsimp only [runTrace]; rw [hrun2]; exact stepView_s2 cls₀ (runWrapped (ev 2)),
        ⟨by unfold inputKind; rw [hcmd2], hrep2.2.2.2.1, hopk2⟩,
        drawsMatch_take interp r S (gClean r cls₀) (by decide) ev2_coins_ge_32 (gClean_sigma_38 r cls₀ 32),
        outputsMatch_recv_pt ev2_pt_eq_ev1 ⟨_, hcmd2⟩ (gClean_sigma_31 r cls₀ 32), hrep2,
        fun _ _ => by
          dsimp only [s2Clean]; change ¬ ∃ ek ∈ bobDoneBaseKeys (runTrace r (ssClean cls₀ 2)), _
          rw [hbks_nil]; rintro ⟨_, ⟨⟩, _⟩⟩
    | 3 =>
      injection hs with hs3; subst hs3
      refine hm_prev.snoc (hids_pos (by decide) (by decide)) ?_
      have hev3_out := ev3_exit_real hfit hSpqr hghost; obtain ⟨hp3, hcmd3⟩ := ev3_party_cmd
      dsimp only [runTrace]; rw [hrun 3, hrs.2.2.2.1]
      exact runMatches_clean_send (by rw [hp3]) hcmd3
        (s3_next_ok cls₀).2 hev3_out (by rw [ev3_runWrapped]; exact stepView_s3 cls₀)
        (gClean_sigma_47 r cls₀ 32) (send_coins_ge_64 (s := 1) (by decide))
        (gClean_sigma_48 r cls₀ 64)
        (by unfold OutputsMatch; rw [hev3_out, hcmd3]; exact ⟨_, rfl, rfl, _, rfl, rfl⟩)
    | 4 =>
      injection hs with hs4; subst hs4
      refine hm_prev.snoc (hids_pos (by decide) (by decide)) ?_
      have hrun4 : runSteps (ssClean cls₀ 4) (setupTrace r) = trClean4 cls₀ := (hrun 4).trans hrs.2.2.2.2.1
      obtain ⟨hp4, hcmd4⟩ := ev4_party_cmd
      have hmem4 := m1Clean_mem_recvRepresentationsOn_4_real hfit hSpqr hghost
      have hin4 : (ev 4).input = wireWhisperTag :: gamma interp S (gClean r cls₀) (m1Clean cls₀) := by
        injection (ev3_to_ev4.symm.trans (ev3_exit_real hfit hSpqr hghost)) with hpair
        exact (Prod.mk.inj hpair).2
      exact ⟨rfl, by rw [hp4]; rfl, by rw [hcmd4]; trivial, trivial,
        by rw [hrun4]; exact (s4_next_ok cls₀).2, ⟨_, ev4_pt_eq_ev3⟩, rfl,
        ⟨.recv, [m1Clean cls₀], .whisper, none⟩, [rngEntry (randTerm 54 32)],
        [⟨.accept, [pt1Clean], .single, none⟩],
        by dsimp only [runTrace]; rw [hrun4, ev4_whisper.1]; exact stepView_s4 cls₀,
        ⟨by unfold inputKind; rw [hcmd4], _, rfl, hin4⟩,
        drawsMatch_take interp r S (gClean r cls₀) (by decide) ev4_coins_ge_32 (gClean_sigma_54 r cls₀ 32),
        outputsMatch_recv_pt ev4_pt_eq_ev3 ⟨_, hcmd4⟩ (gClean_sigma_47 r cls₀ 32),
        by unfold ReadsFaithfully; rw [hin4]
           change m1Clean cls₀ ∈ recvRepresentationsOn interp S (gClean r cls₀) (runTrace r (ssClean cls₀ 4)) _
           simpa [hin4] using hmem4,
        fun _ hp_pk => by rw [ev4_whisper.2.1] at hp_pk; cases hp_pk⟩
    | _ + 5 => omega

public theorem explains_ssClean_le5_real {interp : ExternInterpretation} {W : CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {k : Nat} (hk : k ≤ 5)
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp, W) r) (hSpqr : RealSpqrSemantics S)
    (hghost : GhostAndSemMatchSetup interp r S (gClean r cls₀)) :
    Explains interp r S (gClean r cls₀) (ssClean cls₀ k) (visClean r cls₀ k) (rcprTrace.take k) :=
  ⟨hghost, ghostWF_visClean_real k hk hfit, modelRunWF_ssClean_real hfit k,
    (cleanStepsMatch_upto_real hfit hSpqr hghost k hk).toMatchesEventsAt⟩

/-! ## 3. Shared `SafeMemo2Real` Bundles & Real Memo/MAC Dischargers at Calls 2 and 4 -/

public theorem storedStates_r_eq_r0_real {iw : ExternInterpretation × CliHooks} {r : ProtocolSetup}
    (hfit : CliSetupMatchesRealPinned rcprSetup iw r) (tr : ExecTrace) :
    storedStates r tr = storedStates r0 tr := by
  unfold storedStates; rw [setupTrace_eq_t4_real hfit, ← setupTrace_r0_eq_t4]

private theorem safeMemo2Real_trState_single {interp S g pts me peer} {st : TRState} {cLast : RecvChain}
    (hme : me = "alice" ∨ me = "bob") (hp_eq : st.peer = peer) (hpeer : peer = "alice" ∨ peer = "bob")
    (hmy : SafeMemoReal interp S g pts st.myIk) (hpe : SafeMemoReal interp S g pts st.peerIk)
    (hrk : SafeMemoReal interp S g pts st.rk) (hdhs : SafeMemoReal interp S g pts st.dhs)
    (hcks : SafeMemoReal interp S g pts st.cks) (hsid : SafeMemoReal interp S g pts st.sid)
    (hspqr : SafeMemoReal interp S g pts st.spqr) (hrecv : st.recv = [cLast])
    (hcrk : SafeMemoReal interp S g pts cLast.ratchetKey)
    (hcck : SafeMemoReal interp S g pts cLast.chainKey) (hidx : 1 ≤ cLast.rIdx) :
    SafeMemo2Real interp S g pts
      (DY.Comparse.serialize (⟨me, st⟩ : DY.PersistentLocalState.LocalState TRState)) :=
  safeMemo2Real_trState_of_dr (ls₀ := ⟨me, st⟩) (cLast := cLast) rfl rfl hme (hp_eq ▸ hpeer) hspqr
    (fun _ hu => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl; exacts [hmy, hpe, hrk, hdhs, hcks, hsid])
    (fun _ hc => by dsimp only at hc; rw [hrecv, List.mem_singleton] at hc; subst hc; exact ⟨hcrk, hcck⟩)
    (by dsimp only; rw [hrecv]; rfl) hidx

private theorem safeMemo2Real_alice_pair {interp S g pts} (hh : HandshakeAtReal interp S g pts)
    (hspqr0 : SafeMemoReal interp S g pts stA0.spqr)
    (hcks1 : SafeMemoReal interp S g pts (stA1Clean cls₀).cks)
    (hspqr1 : SafeMemoReal interp S g pts (stA1Clean cls₀).spqr) :
    SafeMemo2Real interp S g pts
      (DY.Comparse.serialize (⟨"alice", stA0⟩ : DY.PersistentLocalState.LocalState TRState)) ∧
    SafeMemo2Real interp S g pts
      (DY.Comparse.serialize (⟨"alice", stA1Clean cls₀⟩ : DY.PersistentLocalState.LocalState TRState)) :=
  ⟨safeMemo2Real_trState_single (.inl rfl) rfl (.inr rfl) hh.ik0s.safeMemo hh.ik1s.safeMemo
     hh.stA0_rk.safeMemo hh.t_dhsA.safeMemo hh.stA0_cks.safeMemo hh.stA0_sid.safeMemo hspqr0
     rfl hh.pk2.safeMemo hh.ck_init.safeMemo (by decide),
   safeMemo2Real_trState_single (.inl rfl) rfl (.inr rfl) hh.ik0s.safeMemo hh.ik1s.safeMemo
     hh.stA0_rk.safeMemo hh.t_dhsA.safeMemo hcks1 hh.stA0_sid.safeMemo hspqr1
     rfl hh.pk2.safeMemo hh.ck_init.safeMemo (by decide)⟩

private theorem safeMemo2Real_pt_send {interp S r pts} {j ts : Nat} (hj : j < 2)
    (hmem : randTerm ts 32 ∈ pts) (hsig : (gClean r cls₀).σ ts 32 = sendPtBytes j) :
    SafeMemo2Real interp S (gClean r cls₀) pts (randTerm ts 32) :=
  safeMemoReal_toSafeMemo2Real (safeMemoReal_plaintext hmem (hsig ▸ sendPtBytes_len_lt8 hj))

private theorem not_memoCollisionOn_of_bundle_r0 {interp W r S k newTerms}
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp, W) r)
    (hPref : ∀ t ∈ prefixTerms r (runTrace r (ssClean cls₀ k)) (visClean r cls₀ k),
      SafeMemo2Real interp S (gClean r cls₀) (plaintextTerms (visClean r cls₀ k)) t)
    (hNew : ∀ t ∈ newTerms,
      SafeMemo2Real interp S (gClean r cls₀) (plaintextTerms (visClean r cls₀ k)) t) :
    ¬ MemoCollisionOn interp r S (gClean r cls₀)
        (fun u => u.AttackerKnows (runTrace r (ssClean cls₀ k)))
        (runTrace r (ssClean cls₀ k)) (visClean r cls₀ k) newTerms [] := fun hmemo => by
  rw [memoCollisionOn_eq_r0_real hfit] at hmemo
  refine not_memoCollisionOn_of_safeMemo2_real (fun t ht => ?_) (fun t ht => ?_) hmemo
  · rw [List.append_nil]; refine hPref t ?_
    unfold prefixTerms principalTerms at ht ⊢; rwa [storedStates_r_eq_r0_real hfit]
  · rw [List.append_nil]; exact hNew t ht

public theorem safeMemo2Real_call2_bundle {interp : ExternInterpretation} {W : CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {p : PreKeyFields}
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp, W) r) (hSpqr : RealSpqrSemantics S)
    (hghost : GhostAndSemMatchSetup interp r S (gClean r cls₀)) (hpId : p.preKeyId = none) :
    (∀ t ∈ prefixTerms r (runTrace r (ssClean cls₀ 2)) (visClean r cls₀ 2),
      SafeMemo2Real interp S (gClean r cls₀) (plaintextTerms (visClean r cls₀ 2)) t) ∧
    (∀ t ∈ [o1.ek, o1.ct, m0Clean cls₀] ++
        (bobTrials r (runTrace r (ssClean cls₀ 2)) p ⟨o1.ek, o1.ct, m0Clean cls₀⟩
          (encSig stA0 (coins0Clean cls₀) (key0Clean cls₀) pt0Clean)).flatMap
          (trialTerms (honestSaltsOf r (ssClean cls₀ 2))
            (encSig stA0 (coins0Clean cls₀) (key0Clean cls₀) pt0Clean)),
      SafeMemo2Real interp S (gClean r cls₀) (plaintextTerms (visClean r cls₀ 2)) t) := by
  set g := gClean r cls₀; set vis := visClean r cls₀ 2; have hReal := hfit.1.2.2
  obtain ⟨hpts_eq, hsends_eq⟩ := visClean_2_terms_real hfit; set pts := plaintextTerms vis
  have hpt0_mem : randTerm (sendPtTs 0) 32 ∈ pts := hpts_eq ▸ List.mem_cons_self
  have hh := handshake_termAtReal pts hfit hghost
  obtain ⟨hspqr0, hspqr1, _, _, tkey0, tpqm0⟩ := spqr_send0_real hSpqr hh
  have hs0 := send_step_at_real hReal (by decide) hpt0_mem rfl hspqr1 tkey0 tpqm0
    hh.pk4 hh.ik0s hh.ik1s hh.stA0_cks rfl rfl
  obtain ⟨htr2, hst2, hsec2, hsalts2⟩ := summary_at_2 cls₀
  have hrun_eq : runTrace r (ssClean cls₀ 2) = trClean2 cls₀ :=
    (runTrace_eq_r0_real hfit (ssClean cls₀ 2)).trans htr2
  have hsalts_eq : honestSaltsOf r (ssClean cls₀ 2) = [DY.Spqr.zeroKey, key0Clean cls₀] :=
    (honestSaltsOf_eq_r0_real hfit (ssClean cls₀ 2)).trans hsalts2
  obtain ⟨hA0, hA1⟩ := safeMemo2Real_alice_pair hh hspqr0 hs0.cks_next.safeMemo hs0.spqr_sm
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · rw [hrun_eq] at ht; unfold prefixTerms principalTerms at ht; simp only [List.mem_append] at ht
    rcases ht with ((hsend | hstate) | hsec) | hpt
    · rw [hsends_eq] at hsend; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsend
      rcases hsend with rfl | rfl | rfl
      exacts [safeMemoReal_toSafeMemo2Real hh.ek.safeMemo,
        safeMemoReal_toSafeMemo2Real hh.ct.safeMemo, safeMemoReal_toSafeMemo2Real hs0.wmac.safeMemo]
    · rw [storedStates_r_eq_r0_real hfit, hst2] at hstate
      simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at hstate
      rcases hstate with rfl | rfl; exacts [hA0, hA1]
    · exact safeMemoReal_toSafeMemo2Real (pqSecrets_safeMemoReal hh t (hsec2 ▸ hsec))
    · have hpt' : t ∈ [randTerm 31 32] := hpts_eq ▸ hpt
      rw [List.mem_singleton.mp hpt']
      exact safeMemo2Real_pt_send (j := 0) (by decide) hpt0_mem (by rw [gClean_sigma_31, ev1In_eq]; decide +kernel)
  · rw [bobTrials_eq_r0_real hfit, hrun_eq, hsalts_eq] at ht
    have ht_full : t ∈ [o1.ek, o1.ct, m0Clean cls₀] ++
        ([bobCtx2 cls₀ p]).flatMap (trialTerms [DY.Spqr.zeroKey, key0Clean cls₀]
          (encSig stA0 (coins0Clean cls₀) (key0Clean cls₀) pt0Clean)) := by
      rcases bobTrials_at_2 cls₀ (trClean2 cls₀) p hpId with hbt | hbt <;> rw [hbt] at ht
      · simp only [List.flatMap_nil, List.append_nil] at ht; exact List.mem_append_left _ ht
      · exact ht
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
      List.flatMap_cons, List.flatMap_nil] at ht_full
    rcases ht_full with (rfl | rfl | rfl) | htrial
    exacts [safeMemoReal_toSafeMemo2Real hh.ek.safeMemo, safeMemoReal_toSafeMemo2Real hh.ct.safeMemo,
      safeMemoReal_toSafeMemo2Real hs0.wmac.safeMemo,
      safeMemoReal_toSafeMemo2Real (safeMemoReal_of_seedTrialOk hReal
        (salts := [DY.Spqr.zeroKey, key0Clean cls₀]) (ctx := bobCtx2 cls₀ p) (nSalts := 2)
        (seed_id := 98) (pIk_id := 30) (mIk_id := 31) (wire_id := 109) (by decide)
        (fun _ hsalt => by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hsalt
          rcases hsalt with rfl | rfl
          exacts [⟨8, by decide, termAtReal_lit_b (by decide +kernel)⟩, ⟨100, by decide, hs0.pqKey⟩])
        (fun _ hu => by
          dsimp only [bobCtx2] at hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl | rfl | rfl
          exacts [hh.rk_init.safeMemo, hh.ck_init.safeMemo, hh.pqr.safeMemo,
            hh.stA0_cks.safeMemo, hs0.cks_next.safeMemo])
        hs0.ct.safeMemo hh.ik0s hh.ik1s hs0.wire (fun _ h => by cases h; exact hs0.seed) t htrial)]

private theorem bobCtx2_ownSalts_eq {p : PreKeyFields} (hidx : preKeySpqrIndex p = 1) :
    (bobCtx2 cls₀ p).ownSalts = [key0Clean cls₀] := by
  unfold bobCtx2; dsimp only; rw [hidx]
  unfold DY.Spqr.spqrRecv DY.Spqr.spqrEmptyMsg pqm0Clean
  rw [Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.bytesToLiteral_spqrSendMsg]
  have hinit : (DY.Spqr.spqrInit keys1.pqr spqrB2A).view? DY.Spqr.InitState.SubF =
      some { authKey := keys1.pqr, params := spqrB2A } := DY.BytesView.view_pack _
  rw [hinit]; dsimp only; rw [DY.Spqr.spqrParamsDir?_spqrParams .b2a]
  dsimp only [key0Clean, DY.Spqr.spqrSend, stA0, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceSt,
    DY.Spqr.spqrInit, DY.Libsignal.TripleRatchet.spqrA2B, DY.Spqr.Direction.flip]
  rw [DY.BytesView.view_pack]; simp

public theorem not_bobStartCollides_real {interp : ExternInterpretation} {W : CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {p : PreKeyFields}
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp, W) r) (hSpqr : RealSpqrSemantics S)
    (hghost : GhostAndSemMatchSetup interp r S (gClean r cls₀))
    (hp : parsePreKeyWire (ev 2).input = some p) :
    ¬ BobSessionStartCollidesOrImplicitRejectsOn interp r S (gClean r cls₀)
        (runTrace r (ssClean cls₀ 2)) (visClean r cls₀ 2) (honestSaltsOf r (ssClean cls₀ 2))
        p ⟨o1.ek, o1.ct, m0Clean cls₀⟩ := by
  have hpId : p.preKeyId = none := (ev2_full_fields hp).2.2.1
  obtain ⟨htr2, _, _, hsalts2⟩ := summary_at_2 cls₀
  unfold BobSessionStartCollidesOrImplicitRejectsOn; dsimp only
  rw [show parseTrSignalMsg (m0Clean cls₀) =
    some (encSig stA0 (coins0Clean cls₀) (key0Clean cls₀) pt0Clean) from parse_encMsg ..]
  dsimp only; rintro (hkm | hmemo | hmac_forg)
  · exact not_kyberMismatchOn_o1_real hfit rfl hkm
  · obtain ⟨hPref, hNew⟩ := safeMemo2Real_call2_bundle hfit hSpqr hghost hpId
    exact not_memoCollisionOn_of_bundle_r0 hfit hPref hNew hmemo
  · rw [bobTrials_eq_r0_real hfit, (runTrace_eq_r0_real hfit (ssClean cls₀ 2)).trans htr2,
        (honestSaltsOf_eq_r0_real hfit (ssClean cls₀ 2)).trans hsalts2] at hmac_forg
    rcases bobTrials_at_2 cls₀ (trClean2 cls₀) p hpId with hbt | hbt <;> rw [hbt] at hmac_forg
    · exact not_macTagForgeryOrCollision_nil hmac_forg
    · have hidx : preKeySpqrIndex p = 1 := by
        have hc := ev2InFast_spqrIdx_eq_1; rw [← ev2In_eq, hp, Option.map_some] at hc
        exact Option.some.inj hc
      rcases hmac_forg with ⟨ctx, hctx, _, _, k, hk, _, _, hnoHonest⟩ |
          ⟨ctx, hctx, _, hseed, _, _, _, ctx₀, hctx₀, _, hseed₀, hne_seed, _⟩
      · simp only [List.mem_singleton] at hctx; subst hctx
        rw [bobCtx2_ownSalts_eq hidx, List.mem_singleton] at hk; subst hk
        exact hnoHonest (key0Clean cls₀) (List.mem_cons_of_mem _ List.mem_cons_self) rfl
      · simp only [List.mem_singleton] at hctx hctx₀; subst hctx hctx₀
        rw [hseed] at hseed₀; injection hseed₀ with hs_eq; subst hs_eq; exact hne_seed rfl

public theorem pk29_pk69_ne_pk116_real :
    realDagBytes 29 ≠ realDagBytes 116 ∧ realDagBytes 69 ≠ realDagBytes 116 := by decide +kernel

private theorem trClean4_no_skipped {i : Nat} (hi : i ∈ List.range (trClean4 cls₀).length)
    {s pk n seed rIdx src}
    (hev : (trClean4 cls₀).getEventAt TREvent i = some (.SkippedKeyStored s pk n seed rIdx src)) : False := by
  have hnone := List.filterMap_eq_nil_iff.mp (summary_at_4 cls₀).2.2.2.1 i hi
  rw [hev] at hnone; cases hnone

public theorem storedRatchetKeys_trClean4_real {iw : ExternInterpretation × CliHooks}
    {r : ProtocolSetup} {msg : TRSignalMsg} (hfit : CliSetupMatchesRealPinned rcprSetup iw r)
    {rk : Bytes} (hrk : rk ∈ storedRatchetKeys r (trClean4 cls₀) msg) :
    rk = dhPk spkB ∨ rk = dhPk dhsA := by
  obtain ⟨_, hst4, _, _, _⟩ := summary_at_4 cls₀
  unfold storedRatchetKeys at hrk
  rcases List.mem_append.mp hrk with hrk1 | hrk2
  · rw [availableStates_eq_r0_real hfit, availableStates, hst4] at hrk1
    simp only [List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil, List.append_nil] at hrk1
    rw [show stA0.toDRState.recv = [cA0Clean] from rfl,
        show (stA1Clean cls₀).toDRState.recv = [cA0Clean] from rfl,
        show (stB2Clean cls₀).toDRState.recv = [cB'Clean] from rfl,
        show (stB3Clean cls₀).toDRState.recv = [cB'Clean] from rfl] at hrk1
    simp only [List.map_cons, List.map_nil, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hrk1
    rcases hrk1 with rfl | rfl | rfl | rfl <;> [exact .inl rfl; exact .inl rfl; exact .inr rfl; exact .inr rfl]
  · obtain ⟨i, hi, hge⟩ := List.mem_filterMap.mp hrk2
    cases hev : (trClean4 cls₀).getEventAt TREvent i with
    | none => rw [hev] at hge; cases hge
    | some e => rw [hev] at hge; cases e <;> first | cases hge | exact (trClean4_no_skipped hi hev).elim

@[expose] public def recvKeyPack (spqr msg : Bytes) : Bytes :=
  ({ st := spqr, msg := msg } : DY.Spqr.RecvKey.SubF Bytes).pack

private theorem consumeMessageKey_zero_zero {c : RecvChain} (h0 : c.index = 0) :
    consumeMessageKey c 0 =
      some ((kdfCk c.chainKey).2, { c with chainKey := (kdfCk c.chainKey).1, index := 1 }) := by
  unfold consumeMessageKey; rw [h0]
  simp only [show ¬ ((0 : UInt32) < 0) by decide, show ¬ ((0 : UInt32) = u32Max) by decide,
    ↓reduceIte, Nat.sub_self]; rfl

public theorem whisperTrials_trClean4_cases_real {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    (hne29 : gamma interp S g (dhPk spkB) ≠ gamma interp S g (dhPk dhsB1Clean))
    (hne69 : gamma interp S g (dhPk dhsA) ≠ gamma interp S g (dhPk dhsB1Clean))
    {ctx : TrialCtx}
    (hctx : ctx ∈ whisperTrials interp r0 S g (trClean4 cls₀)
      (encSig (stB2Clean cls₀) (coins1Clean cls₀) (key1Clean cls₀) pt1Clean)) :
    (let ck := (createChain stA0.rk (dhPk dhsB1Clean) dhsA).2
     ctx.peerIk = serializedIk (dhPk ikB) ∧ ctx.myIk = serializedIk (dhPk ikA) ∧
     ctx.extra = [ck, (kdfCk ck).1] ∧
     ctx.ownSalts =
       [recvKeyPack stA0.spqr (pqm1Clean cls₀), recvKeyPack (stA1Clean cls₀).spqr (pqm1Clean cls₀)] ∧
     ctx.seed? = some (kdfCk ck).2) ∨
    (let ck := (createChain (stB2Clean cls₀).rk (dhPk dhsB1Clean) dhsB1Clean).2
     ctx.peerIk = serializedIk (dhPk ikA) ∧ ctx.myIk = serializedIk (dhPk ikB) ∧
     ctx.extra = [ck, (kdfCk ck).1] ∧
     ctx.ownSalts = [recvKeyPack (stB2Clean cls₀).spqr (pqm1Clean cls₀),
       recvKeyPack (stB3Clean cls₀).spqr (pqm1Clean cls₀)] ∧
     ctx.seed? = some (kdfCk ck).2) := by
  set msg := encSig (stB2Clean cls₀) (coins1Clean cls₀) (key1Clean cls₀) pt1Clean
  obtain ⟨_, hst4, _, _, _⟩ := summary_at_4 cls₀
  unfold whisperTrials at hctx; simp only [show msg.version = messageVersion from rfl, ↓reduceIte] at hctx
  obtain ⟨st, hst_mem, hctx_st⟩ := List.mem_flatMap.mp hctx
  rcases List.mem_append.mp hctx_st with hctx_ch | hctx_sk
  swap
  · obtain ⟨i, hi, hge⟩ := List.mem_filterMap.mp hctx_sk
    cases hev : (trClean4 cls₀).getEventAt TREvent i with
    | none => rw [hev] at hge; cases hge
    | some e => rw [hev] at hge; cases e <;> first | cases hge | exact (trClean4_no_skipped hi hev).elim
  obtain ⟨c, hc_mem, hctx_eq⟩ := List.mem_map.mp hctx_ch
  rw [availableStates, hst4] at hst_mem
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hst_mem
  have hchain : ∀ (st₀ : TRState) (c₀ : RecvChain), st₀.recv = [c₀] →
      gamma interp S g c₀.ratchetKey ≠ gamma interp S g (dhPk dhsB1Clean) →
      c ∈ (st₀.recv.filter fun x => decide (gamma interp S g x.ratchetKey = gamma interp S g msg.ratchetKey)) ++
          (match findRecvChain st₀.recv msg.ratchetKey, recvHalfStep st₀.toDRState msg.ratchetKey with
           | none, some (_, x) => [x] | _, _ => []) →
      c = { ratchetKey := dhPk dhsB1Clean,
            chainKey := (createChain st₀.rk (dhPk dhsB1Clean) st₀.dhs).2,
            index := 0, rIdx := st₀.rIdx + 2 } := fun st₀ c₀ hrecv hne hmem => by
    have hmrk : msg.ratchetKey = dhPk dhsB1Clean := rfl
    rw [show (st₀.recv.filter fun x => decide (gamma interp S g x.ratchetKey = gamma interp S g msg.ratchetKey)) = [] by
          rw [hrecv, hmrk]; simp [hne], List.nil_append, hmrk] at hmem
    unfold recvHalfStep at hmem
    rcases hfind : findRecvChain st₀.recv (dhPk dhsB1Clean) with _ | _ <;> rw [hfind] at hmem
    · dsimp only at hmem
      rcases hlo : x25519LowOrder (dhPk dhsB1Clean) with _ | _ <;> rw [hlo] at hmem
      · simpa using hmem
      · cases hmem
    · cases hmem
  rcases hst_mem with rfl | rfl | rfl | rfl <;>
    first
    | (rw [hchain _ cA0Clean rfl hne29 hc_mem, show msg.counter = 0 from rfl, consumeMessageKey_zero_zero rfl] at hctx_eq
       exact hctx_eq ▸ .inl ⟨rfl, rfl, rfl, by unfold ownKeys availableStates; rw [hst4]; rfl, rfl⟩)
    | (rw [hchain _ cB'Clean rfl hne69 hc_mem, show msg.counter = 0 from rfl, consumeMessageKey_zero_zero rfl] at hctx_eq
       exact hctx_eq ▸ .inr ⟨rfl, rfl, rfl, by unfold ownKeys availableStates; rw [hst4]; rfl, rfl⟩)

public theorem safeMemo2Real_call4_bundle {interp : ExternInterpretation} {W : CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp, W) r) (hSpqr : RealSpqrSemantics S)
    (hghost : GhostAndSemMatchSetup interp r S (gClean r cls₀)) :
    (∀ t ∈ prefixTerms r (runTrace r (ssClean cls₀ 4)) (visClean r cls₀ 4),
      SafeMemo2Real interp S (gClean r cls₀) (plaintextTerms (visClean r cls₀ 4)) t) ∧
    (∀ t ∈ m1Clean cls₀ ::
        (whisperTrials interp r S (gClean r cls₀) (runTrace r (ssClean cls₀ 4))
          (encSig (stB2Clean cls₀) (coins1Clean cls₀) (key1Clean cls₀) pt1Clean)).flatMap
          (trialTerms (honestSaltsOf r (ssClean cls₀ 4))
            (encSig (stB2Clean cls₀) (coins1Clean cls₀) (key1Clean cls₀) pt1Clean)),
      SafeMemo2Real interp S (gClean r cls₀) (plaintextTerms (visClean r cls₀ 4)) t) := by
  set g := gClean r cls₀; set vis := visClean r cls₀ 4; have hReal := hfit.1.2.2
  obtain ⟨hpts_eq, hsends_eq⟩ := visClean_4_terms_real hfit; set pts := plaintextTerms vis
  have hpt0_mem : randTerm (sendPtTs 0) 32 ∈ pts := hpts_eq ▸ List.mem_cons_self
  have hpt1_mem : randTerm (sendPtTs 1) 32 ∈ pts := hpts_eq ▸ List.mem_cons_of_mem _ List.mem_cons_self
  have w := walk_calls_0_to_3_real (pts := pts) hfit hSpqr hghost hpt0_mem hpt1_mem
  have hne29 : gamma interp S g (dhPk spkB) ≠ gamma interp S g (dhPk dhsB1Clean) := by
    rw [w.hh.pk2.gamma_eq, w.t_pk5.gamma_eq]; exact pk29_pk69_ne_pk116_real.1
  have hne69 : gamma interp S g (dhPk dhsA) ≠ gamma interp S g (dhPk dhsB1Clean) := by
    rw [w.hh.pk4.gamma_eq, w.t_pk5.gamma_eq]; exact pk29_pk69_ne_pk116_real.2
  obtain ⟨htr4, hst4, hsec4, _, hsalts4⟩ := summary_at_4 cls₀
  have hrun_eq : runTrace r (ssClean cls₀ 4) = trClean4 cls₀ :=
    (runTrace_eq_r0_real hfit (ssClean cls₀ 4)).trans htr4
  have hsalts_eq : honestSaltsOf r (ssClean cls₀ 4) = [DY.Spqr.zeroKey, key0Clean cls₀, key1Clean cls₀] :=
    (honestSaltsOf_eq_r0_real hfit (ssClean cls₀ 4)).trans hsalts4
  have hwt_r0 : whisperTrials interp r S g (trClean4 cls₀)
      (encSig (stB2Clean cls₀) (coins1Clean cls₀) (key1Clean cls₀) pt1Clean) =
      whisperTrials interp r0 S g (trClean4 cls₀)
        (encSig (stB2Clean cls₀) (coins1Clean cls₀) (key1Clean cls₀) pt1Clean) := by
    unfold whisperTrials ownKeys availableStates; rw [storedStates_r_eq_r0_real hfit]
  obtain ⟨hA0, hA1⟩ := safeMemo2Real_alice_pair w.hh w.spqr_stA0 w.out0.cks_next.safeMemo w.out0.spqr_sm
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · rw [hrun_eq] at ht; unfold prefixTerms principalTerms at ht; simp only [List.mem_append] at ht
    rcases ht with ((hsend | hstate) | hsec) | hpt
    · rw [hsends_eq] at hsend; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsend
      rcases hsend with rfl | rfl | rfl | rfl
      exacts [safeMemoReal_toSafeMemo2Real w.hh.ek.safeMemo, safeMemoReal_toSafeMemo2Real w.hh.ct.safeMemo,
        safeMemoReal_toSafeMemo2Real w.out0.wmac.safeMemo, safeMemoReal_toSafeMemo2Real w.out1.wmac.safeMemo]
    · rw [storedStates_r_eq_r0_real hfit, hst4] at hstate
      simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at hstate
      rcases hstate with rfl | rfl | rfl | rfl
      exacts [hA0, hA1,
        safeMemo2Real_trState_single (.inr rfl) rfl (.inl rfl) w.hh.ik1s.safeMemo w.hh.ik0s.safeMemo
          w.t_stB2_rk.safeMemo w.t_dhsB1.safeMemo w.t_stB2_cks.safeMemo w.t_stB2_sid.safeMemo
          w.spqr_stB2 rfl w.hh.pk4.safeMemo w.t_cB'_ck.safeMemo (by decide),
        safeMemo2Real_trState_single (.inr rfl) rfl (.inl rfl) w.hh.ik1s.safeMemo w.hh.ik0s.safeMemo
          w.t_stB2_rk.safeMemo w.t_dhsB1.safeMemo w.out1.cks_next.safeMemo w.t_stB2_sid.safeMemo
          w.out1.spqr_sm rfl w.hh.pk4.safeMemo w.t_cB'_ck.safeMemo (by decide)]
    · exact safeMemoReal_toSafeMemo2Real (pqSecrets_safeMemoReal w.hh t (hsec4 ▸ hsec))
    · have hpt' : t ∈ [randTerm 31 32, randTerm 47 32] := hpts_eq ▸ hpt
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt'
      rcases hpt' with rfl | rfl
      exacts [safeMemo2Real_pt_send (j := 0) (by decide) hpt0_mem (by rw [gClean_sigma_31, ev1In_eq]; decide +kernel),
        safeMemo2Real_pt_send (j := 1) (by decide) hpt1_mem (by rw [gClean_sigma_47, ev3In_eq]; decide +kernel)]
  · rw [hrun_eq, hwt_r0, hsalts_eq] at ht; simp only [List.mem_cons] at ht
    rcases ht with rfl | hflat
    · exact safeMemoReal_toSafeMemo2Real w.out1.wmac.safeMemo
    · obtain ⟨ctx, hctx, htrial⟩ := List.mem_flatMap.mp hflat
      have hsalts_ok : ∀ salt ∈ [DY.Spqr.zeroKey, key0Clean cls₀, key1Clean cls₀],
          ∃ s_id ∈ [8, 100, 126], TermAtReal interp S g pts salt s_id := fun _ hsalt => by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsalt
        rcases hsalt with rfl | rfl | rfl
        exacts [⟨8, by decide, termAtReal_lit_b (by decide +kernel)⟩,
          ⟨100, by decide, w.out0.pqKey⟩, ⟨126, by decide, w.out1.pqKey⟩]
      have mkTrial : ∀ {sd_id p_id m_id : Nat} {ck0 nck0 sd0 : Bytes},
          (3, sd_id, p_id, m_id, 135) ∈ allSeedTuples →
          ctx.extra = [ck0, nck0] → ctx.seed? = some sd0 →
          SafeMemoReal interp S g pts ck0 → SafeMemoReal interp S g pts nck0 →
          TermAtReal interp S g pts ctx.peerIk p_id → TermAtReal interp S g pts ctx.myIk m_id →
          TermAtReal interp S g pts sd0 sd_id → SafeMemo2Real interp S g pts t :=
        fun hok hextra hsd mck mnck tp tm tsd =>
          safeMemoReal_toSafeMemo2Real (safeMemoReal_of_seedTrialOk hReal
            (salts := [DY.Spqr.zeroKey, key0Clean cls₀, key1Clean cls₀]) (ctx := ctx) (nSalts := 3)
            hok hsalts_ok
            (fun _ hu => by rw [hextra] at hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
                            rcases hu with rfl | rfl; exacts [mck, mnck])
            w.out1.ct.safeMemo tp tm w.out1.wire (fun _ h => by rw [hsd] at h; cases h; exact tsd) t htrial)
      rcases whisperTrials_trClean4_cases_real hne29 hne69 hctx with
        ⟨hpIk, hmIk, hextra, _, hseed⟩ | ⟨hpIk, hmIk, hextra, _, hseed⟩
      · exact mkTrial (by decide) hextra hseed w.t_aliceNew_ck.safeMemo w.t_aliceNew_nck.safeMemo
          (hpIk ▸ w.hh.ik1s) (hmIk ▸ w.hh.ik0s) w.t_aliceNew_seed
      · exact mkTrial (by decide) hextra hseed w.t_selfB_ck.safeMemo w.t_selfB_nck.safeMemo
          (hpIk ▸ w.hh.ik0s) (hmIk ▸ w.hh.ik1s) w.t_selfB_seed

private theorem trMsgKeys_gamma_congr_salt {interp S g} (hReal : RealPrimsMatch interp)
    {s₁ s₂ seed : Bytes} (hs : gamma interp S g s₁ = gamma interp S g s₂) :
    let mk₁ := trMsgKeys s₁ seed; let mk₂ := trMsgKeys s₂ seed
    (gamma interp S g mk₁.cipherKey, gamma interp S g mk₁.macKey, gamma interp S g mk₁.iv) =
      (gamma interp S g mk₂.cipherKey, gamma interp S g mk₂.macKey, gamma interp S g mk₂.iv) := by
  dsimp only [trMsgKeys]
  have hprk : gamma interp S g (hmac s₁ seed) = gamma interp S g (hmac s₂ seed) := by
    rw [gamma_hmac_real S g hReal, gamma_hmac_real S g hReal, hs]
  rw [gamma_hkdfBlock1_real S g hReal, gamma_hkdfBlock1_real S g hReal,
      gamma_hkdfBlock2_real S g hReal, gamma_hkdfBlock2_real S g hReal,
      gamma_hkdfBlock3_real S g hReal, gamma_hkdfBlock3_real S g hReal, hprk]

private theorem gamma_recvKeyPack_real {interp S g} (hSpqr : RealSpqrSemantics S)
    {st msg : Bytes} {stBs msgBs outBs : HwBytes} (hst : gamma interp S g st = stBs)
    (hmsg : gamma interp S g msg = msgBs) (hok : spqrRecvFuelOk 4 stBs msgBs = true)
    (hout : spqrKeyBytes (spqrRecvKeyFast 4 stBs msgBs) = outBs) :
    gamma interp S g (recvKeyPack st msg) = outBs := by
  unfold gamma recvKeyPack
  rw [gamma'_spqrRecvKey_real interp g hSpqr (by rw [hst, hmsg]; exact hok)]
  change spqrKeyBytes (spqrRecvKeyFast 4 (gamma interp S g st) (gamma interp S g msg)) = _
  rw [hst, hmsg, hout]

private theorem not_macForgery_call4_real {interp : ExternInterpretation} {W : CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {known : Bytes → Prop}
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp, W) r) (hSpqr : RealSpqrSemantics S)
    (hghost : GhostAndSemMatchSetup interp r S (gClean r cls₀)) :
    let msg1 := encSig (stB2Clean cls₀) (coins1Clean cls₀) (key1Clean cls₀) pt1Clean
    ¬ DY.Libsignal.Composed.Refinement.MacTagForgeryOrCollision interp S (gClean r cls₀)
        known [DY.Spqr.zeroKey, key0Clean cls₀, key1Clean cls₀] msg1
        (whisperTrials interp r0 S (gClean r cls₀) (trClean4 cls₀) msg1) := by
  intro msg1 hmac_forg
  set g := gClean r cls₀; set vis := visClean r cls₀ 4; have hReal := hfit.1.2.2
  obtain ⟨hpts_eq, _⟩ := visClean_4_terms_real hfit; set pts := plaintextTerms vis
  have w := walk_calls_0_to_3_real (pts := pts) hfit hSpqr hghost
    (hpts_eq ▸ List.mem_cons_self) (hpts_eq ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  have hne29 : gamma interp S g (dhPk spkB) ≠ gamma interp S g (dhPk dhsB1Clean) := by
    rw [w.hh.pk2.gamma_eq, w.t_pk5.gamma_eq]; exact pk29_pk69_ne_pk116_real.1
  have hne69 : gamma interp S g (dhPk dhsA) ≠ gamma interp S g (dhPk dhsB1Clean) := by
    rw [w.hh.pk4.gamma_eq, w.t_pk5.gamma_eq]; exact pk29_pk69_ne_pk116_real.2
  have tzKey : TermAtReal interp S g pts DY.Spqr.zeroKey 8 := termAtReal_lit_b (by decide +kernel)
  have hwire1 : gamma interp S g msg1.wire = realDagBytes 135 := w.out1.wire.gamma_eq
  have hmac1 : gamma interp S g msg1.mac = realDagBytes 139 := w.out1.mac.gamma_eq
  have hspqr_f := spqr_recv4_fuel; have hspqr_k := spqr_recv4_keys; have hmac_c := call4_mac_certs
  have hrk_a0 : gamma interp S g (recvKeyPack stA0.spqr (pqm1Clean cls₀)) = aliceOwnSalt0Bytes :=
    gamma_recvKeyPack_real hSpqr w.hstA0_g w.out1.pqMsg.gamma_eq hspqr_f.1 hspqr_k.1
  have hrk_a1 : gamma interp S g (recvKeyPack (stA1Clean cls₀).spqr (pqm1Clean cls₀)) = aliceOwnSalt1Bytes :=
    gamma_recvKeyPack_real hSpqr w.hstA1_g w.out1.pqMsg.gamma_eq hspqr_f.2.1 hspqr_k.2.1
  have hrk_b2 : gamma interp S g (recvKeyPack (stB2Clean cls₀).spqr (pqm1Clean cls₀)) = bobOwnSalt2Bytes :=
    gamma_recvKeyPack_real hSpqr w.hstB2_g w.out1.pqMsg.gamma_eq hspqr_f.2.2.1 hspqr_k.2.2.1
  have hrk_b3 : gamma interp S g (recvKeyPack (stB3Clean cls₀).spqr (pqm1Clean cls₀)) = bobOwnSalt3Bytes :=
    gamma_recvKeyPack_real hSpqr w.hstB3_g w.out1.pqMsg.gamma_eq hspqr_f.2.2.2 hspqr_k.2.2.2
  let selfBSeed := (kdfCk (createChain (stB2Clean cls₀).rk (dhPk dhsB1Clean) dhsB1Clean).2).2
  have hbob_ne : ∀ {s : Bytes} {bs : HwBytes}, gamma interp S g s = bs → bobSaltNeMac bs = true →
      gamma interp S g (computeMac (trMsgKeys s selfBSeed).macKey
        (serializedIk (dhPk ikA)) (serializedIk (dhPk ikB)) msg1.wire) ≠ gamma interp S g msg1.mac :=
    fun hs hbad htag => by
      rw [gamma_computeMac_trMsgKeys_real S g hReal, hs, w.t_selfB_seed.gamma_eq, w.hh.ik0s.gamma_eq,
          w.hh.ik1s.gamma_eq, hwire1, hmac1] at htag
      unfold bobSaltNeMac at hbad; rw [computeTrMacPureFast_eq, htag] at hbad; simp at hbad
  have hbob_own : ∀ {k : Bytes},
      k ∈ [recvKeyPack (stB2Clean cls₀).spqr (pqm1Clean cls₀),
           recvKeyPack (stB3Clean cls₀).spqr (pqm1Clean cls₀)] →
      gamma interp S g (computeMac (trMsgKeys k selfBSeed).macKey
        (serializedIk (dhPk ikA)) (serializedIk (dhPk ikB)) msg1.wire) = gamma interp S g msg1.mac →
      False := fun hk htag => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl; exacts [hbob_ne hrk_b2 hmac_c.2.2.1 htag, hbob_ne hrk_b3 hmac_c.2.2.2.1 htag]
  rcases hmac_forg with ⟨ctx, hctx, seed, hseed, k, hk, htag, _, hnoHonest⟩ |
      ⟨ctx, hctx, seed, hseed, k, hk, htag, ctx₀, hctx₀, seed₀, hseed₀, hne_seed, hcol0⟩
  · rcases whisperTrials_trClean4_cases_real hne29 hne69 hctx with
      ⟨hpIk, hmIk, _, hown, hsd⟩ | ⟨hpIk, hmIk, _, hown, hsd⟩
    · rw [hsd] at hseed; injection hseed with hsd_eq; subst hsd_eq
      rw [hown] at hk; simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
      have hcov : aliceSaltCovered (gamma interp S g k) = true := by
        rcases hk with rfl | rfl
        · rw [hrk_a0]; exact hmac_c.1
        · rw [hrk_a1]; exact hmac_c.2.1
      unfold aliceSaltCovered at hcov
      simp only [Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq, beq_eq_false_iff_ne] at hcov
      rcases hcov with ((hs8 | hs100) | hs126) | hmac_ne
      · exact hnoHonest DY.Spqr.zeroKey List.mem_cons_self
          (trMsgKeys_gamma_congr_salt hReal (tzKey.gamma_eq.trans hs8.symm))
      · exact hnoHonest (key0Clean cls₀) (List.mem_cons_of_mem _ List.mem_cons_self)
          (trMsgKeys_gamma_congr_salt hReal (w.out0.pqKey.gamma_eq.trans hs100.symm))
      · exact hnoHonest (key1Clean cls₀) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          (trMsgKeys_gamma_congr_salt hReal (w.out1.pqKey.gamma_eq.trans hs126.symm))
      · rw [computeTrMacPureFast_eq] at hmac_ne
        rw [hpIk, hmIk, gamma_computeMac_trMsgKeys_real S g hReal, w.t_aliceNew_seed.gamma_eq,
            w.hh.ik1s.gamma_eq, w.hh.ik0s.gamma_eq, hwire1, hmac1] at htag
        exact hmac_ne htag
    · rw [hsd] at hseed; injection hseed with hsd_eq; subst hsd_eq
      rw [hpIk, hmIk] at htag; rw [hown] at hk; exact hbob_own hk htag
  · have hctx_alice : seed = (kdfCk (createChain stA0.rk (dhPk dhsB1Clean) dhsA).2).2 := by
      rcases whisperTrials_trClean4_cases_real hne29 hne69 hctx with
        ⟨_, _, _, _, hsd⟩ | ⟨hpIk, hmIk, _, hown, hsd⟩
      · rw [hsd] at hseed; exact Option.some.inj hseed.symm
      · rw [hsd] at hseed; have hsd_eq := Option.some.inj hseed; subst hsd_eq
        rw [hpIk, hmIk] at htag; rw [hown] at hk; exact (hbob_own hk htag).elim
    subst hctx_alice
    rcases whisperTrials_trClean4_cases_real hne29 hne69 hctx₀ with
      ⟨_, _, _, _, hsd₀⟩ | ⟨hpIk₀, hmIk₀, _, hown₀, hsd₀⟩
    · rw [hsd₀] at hseed₀; exact hne_seed (congrArg _ (Option.some.inj hseed₀))
    · rw [hsd₀] at hseed₀; have hsd₀_eq := Option.some.inj hseed₀
      rcases hcol0 with ⟨salt₀, hsalt₀, htag₀⟩ | ⟨_, _, _, _, hmac_eq, _⟩
      · subst hsd₀_eq; rw [hpIk₀, hmIk₀] at htag₀; rw [hown₀] at hsalt₀
        simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hsalt₀
        rcases hsalt₀ with (rfl | rfl) | (rfl | rfl | rfl)
        exacts [hbob_ne hrk_b2 hmac_c.2.2.1 htag₀, hbob_ne hrk_b3 hmac_c.2.2.2.1 htag₀,
          hbob_ne tzKey.gamma_eq hmac_c.2.2.2.2.1 htag₀,
          hbob_ne w.out0.pqKey.gamma_eq hmac_c.2.2.2.2.2.1 htag₀,
          hbob_ne w.out1.pqKey.gamma_eq hmac_c.2.2.2.2.2.2.1 htag₀]
      · have hex1 : extractMacSeed? msg1.mac = some (kdfCk (stB2Clean cls₀).cks).2 :=
          extractMacSeed?_computeMac _ _ _ _ _
        have hex2 : extractMacSeed? msg1.mac = some seed₀ := by
          rw [hmac_eq]; exact extractMacSeed?_computeMac _ _ _ _ _
        have hseed1_g : gamma interp S g (kdfCk (stB2Clean cls₀).cks).2 = realDagBytes 124 := w.out1.seed.gamma_eq
        exact bne_iff_ne.mp hmac_c.2.2.2.2.2.2.2 (by
          rw [← hseed1_g, Option.some.inj (hex1.symm.trans hex2), ← hsd₀_eq, w.t_selfB_seed.gamma_eq])

public theorem not_recvCollisionOn_real {interp : ExternInterpretation} {W : CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp, W) r) (hSpqr : RealSpqrSemantics S)
    (hghost : GhostAndSemMatchSetup interp r S (gClean r cls₀)) :
    ¬ RecvCollisionOn interp r S (gClean r cls₀) (runTrace r (ssClean cls₀ 4))
        (visClean r cls₀ 4) (honestSaltsOf r (ssClean cls₀ 4)) (m1Clean cls₀) := by
  set msg1 := encSig (stB2Clean cls₀) (coins1Clean cls₀) (key1Clean cls₀) pt1Clean
  unfold RecvCollisionOn
  rw [show parseTrSignalMsg (m1Clean cls₀) = some msg1 from parse_encMsg ..]; dsimp only
  rintro (hmemo | hmac_forg)
  · obtain ⟨hPref, hNew⟩ := safeMemo2Real_call4_bundle hfit hSpqr hghost
    exact not_memoCollisionOn_of_bundle_r0 hfit hPref hNew hmemo
  · obtain ⟨htr4, _, _, _, hsalts4⟩ := summary_at_4 cls₀
    have hwt_r0 : whisperTrials interp r S (gClean r cls₀) (trClean4 cls₀) msg1 =
        whisperTrials interp r0 S (gClean r cls₀) (trClean4 cls₀) msg1 := by
      unfold whisperTrials ownKeys availableStates; rw [storedStates_r_eq_r0_real hfit]
    rw [(runTrace_eq_r0_real hfit (ssClean cls₀ 4)).trans htr4, hwt_r0,
        (honestSaltsOf_eq_r0_real hfit (ssClean cls₀ 4)).trans hsalts4] at hmac_forg
    exact not_macForgery_call4_real hfit hSpqr hghost hmac_forg

/-! ## 4. Top-Level `.recv` Non-Collision Across `rcprTrace` -/

private theorem not_nextEventCollides_ev2_real {interp : ExternInterpretation} {W : CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp, W) r) (hSpqr : RealSpqrSemantics S)
    (hex : Explains interp r S g ss vis (rcprTrace.take 2)) :
    ¬ NextEventCollides interp r S g ss vis (rcprTrace.take 2) (ev 2) := by
  obtain ⟨p2, hp2⟩ := ev2_has_preKey
  obtain ⟨⟨_, hin2⟩, _⟩ := parsePreKeyWire_cons_and_tryFrom hp2
  have hghost := ghostAndSemMatchSetup_gClean_real cls₀ hfit hex.1
  exact not_nextEventCollides_accepted_prekey ev2_party_cmd.2 hin2 (hin2 ▸ hp2)
    (not_knownBaseKeyOn_of_no_recv (p := p2) hfit.1.1.1 hex noRecv_take2)
    (not_preKeyStartCollidesOrRejects_of_clean
      (explains_ssClean_le5_real (k := 2) (by decide) hfit hSpqr hghost)
      (not_readCollisionCli_ssClean_2_real r S (rcprTrace.take 2))
      (hin2 ▸ (cleanPreKeyRep_mem_2_real hfit hSpqr hghost).1)
      (not_bobStartCollides_real hfit hSpqr hghost hp2))

private theorem not_nextEventCollides_ev4_real {interp : ExternInterpretation} {W : CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp, W) r) (hSpqr : RealSpqrSemantics S)
    (hex : Explains interp r S g ss vis (rcprTrace.take 4)) :
    ¬ NextEventCollides interp r S g ss vis (rcprTrace.take 4) (ev 4) := by
  obtain ⟨_, _, _, _, hin4, _, _, _⟩ := ev4_whisper
  have hghost := ghostAndSemMatchSetup_gClean_real cls₀ hfit hex.1
  have hm4 := m1Clean_mem_recvRepresentationsOn_4_real hfit hSpqr hghost
  rw [hin4, List.drop_succ_cons, List.drop_zero] at hm4
  have hacc4 : ModelAcceptsTermAfterAttackerSends interp r S (gClean r cls₀) (ssClean cls₀ 4)
      (rcprTrace.take 4) (ev 4) (m1Clean cls₀) :=
    ⟨[], s4Clean, 53, gClean r cls₀, visClean r cls₀ 5, by simp, rfl, rfl, fun _ _ => rfl,
     by rw [List.map_nil, List.append_nil]; unfold runTrace
        rw [setupTrace_eq_t4_real hfit, (runSteps_ssClean cls₀).2.2.2.2.1]; exact trClean4_sent_53 cls₀,
     by rw [List.map_nil, List.append_nil, ← ssClean_succ_of_get (by decide : 4 < 5) (s := s4Clean) rfl,
          ← rcprTrace_take_succ (by decide : 4 < 5)]
        exact explains_ssClean_le5_real (Nat.le_refl 5) hfit hSpqr hghost⟩
  have hresel : ¬ ReselectCollisionOn interp r S (gClean r cls₀) (runTrace r (ssClean cls₀ 4))
      (visClean r cls₀ 4) (honestSaltsOf r (ssClean cls₀ 4)) (m1Clean cls₀) := by
    rw [runTrace_eq_r0_real hfit, (summary_at_4 cls₀).1]
    have w := walk_calls_0_to_3_real (pts := [randTerm (sendPtTs 0) 32, randTerm (sendPtTs 1) 32])
      hfit hSpqr hghost List.mem_cons_self (List.mem_cons_of_mem _ List.mem_cons_self)
    rintro ⟨msg, hparse, rk, hrk, hgamEq, _⟩
    rw [show parseTrSignalMsg (m1Clean cls₀) = some _ from parse_encMsg ..] at hparse
    injection hparse with hmsg; subst hmsg
    rw [show (encSig (stB2Clean cls₀) (coins1Clean cls₀) (key1Clean cls₀) pt1Clean).ratchetKey =
      dhPk dhsB1Clean from rfl] at hgamEq
    rcases storedRatchetKeys_trClean4_real hfit hrk with rfl | rfl
    · exact pk29_pk69_ne_pk116_real.1 (by simpa [w.hh.pk2.gamma_eq, w.t_pk5.gamma_eq] using hgamEq)
    · exact pk29_pk69_ne_pk116_real.2 (by simpa [w.hh.pk4.gamma_eq, w.t_pk5.gamma_eq] using hgamEq)
  exact not_nextEventCollides_accepted_whisper ev4_party_cmd.2 hin4
    (explains_ssClean_le5_real (k := 4) (by decide) hfit hSpqr hghost)
    (not_readCollisionCli_ssClean_4_real S (rcprTrace.take 4) hfit) hm4
    hacc4 (not_recvCollisionOn_real hfit hSpqr hghost) hresel

public theorem rcprTrace_eq_list :
    rcprTrace = [.run (ev 0), .run (ev 1), .run (ev 2), .run (ev 3), .run (ev 4),
      .env (.leak "alice" rcprLeakKey1), .env (.leak "alice" rcprSpqrState1), .run rcprStopEv] := by
  change cliTrace.take 5 ++ _ = _
  rw [show cliTrace.take 5 = rcprTrace.take 5 from rfl, rcprTrace_take5]; rfl

public theorem not_nextEventCollides_recv_real
    {interp : ExternInterpretation} {W : CliHooks} (r : ProtocolSetup) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ss : List Step) (vis : List VisEntry) (evs₁ : List CliEvent) (ev₀ : RunEvent)
    (evs₂ : List CliEvent)
    (hfit : CliSetupMatchesRealPinned rcprSetup (interp, W) r) (hSpqr : RealSpqrSemantics S)
    (hsplit : rcprTrace = evs₁ ++ .run ev₀ :: evs₂) (hex : Explains interp r S g ss vis evs₁)
    (hrecv : ∃ peer, ev₀.cmd = .recv peer) :
    ¬ NextEventCollides interp r S g ss vis evs₁ ev₀ := by
  have hlist := rcprTrace_eq_list.symm.trans hsplit
  have htake : ∀ k ≤ 5, (rcprTrace.take 5).take k = rcprTrace.take k := fun k hk => by
    rw [List.take_take, Nat.min_eq_left hk]
  have hnoR : ∀ {e : RunEvent}, (∀ p, e.cmd ≠ .recv p) → e = ev₀ → False := fun hne heq =>
    let ⟨_, hc⟩ := hrecv; hne _ (heq ▸ hc)
  rcases evs₁ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.cons_append, List.nil_append, List.cons.injEq, CliEvent.run.injEq] at hlist
  · exact (hnoR (fun _ hc => by rw [ev0_cmd_and_exit.2.1] at hc; cases hc) hlist.1).elim
  · exact (hnoR (fun _ hc => by rw [ev1_party_cmd.2] at hc; cases hc) hlist.2.1).elim
  · rcases hlist with ⟨rfl, rfl, rfl, _⟩
    rw [show [.run (ev 0), .run (ev 1)] = rcprTrace.take 2 by rw [← htake 2 (by decide), rcprTrace_take5]; rfl] at hex ⊢
    exact not_nextEventCollides_ev2_real hfit hSpqr hex
  · exact (hnoR (fun _ hc => by rw [ev3_party_cmd.2] at hc; cases hc) hlist.2.2.2.1).elim
  · rcases hlist with ⟨rfl, rfl, rfl, rfl, rfl, _⟩
    rw [show [.run (ev 0), .run (ev 1), .run (ev 2), .run (ev 3)] = rcprTrace.take 4 by
      rw [← htake 4 (by decide), rcprTrace_take5]; rfl] at hex ⊢
    exact not_nextEventCollides_ev4_real hfit hSpqr hex
  · cases hlist.2.2.2.2.2.1
  · cases hlist.2.2.2.2.2.2.1
  · rcases hlist with ⟨_, _, _, _, _, _, _, rfl, _⟩; exact nextEventCollides_AutoFalse rfl
  · have hlen := congrArg List.length hlist.2.2.2.2.2.2.2.2; simp at hlen

end Symbolic.BugInjection.Proofs.SyntheticRecvChainPrivRetained.RealRecvNoCollision
