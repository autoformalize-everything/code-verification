/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Historical.WeakState.Witness
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd
public import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealBsc
public import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealStep2
public import BugInjection.Proofs.Binary.SkippedKeyReplay.NodesHelper
import BugInjection.Proofs.Binary.NodesMemoCommon
import BugInjection.Proofs.Binary.WeakState.NodesCert
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesInd
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.RealPrims.NoCollision
import BugInjection.Proofs.Spec.RealPrims.SpqrEval
import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealBscDefs
import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealBscVals
import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealBscPrefix
import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealBsc81
import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealX25519Certs
import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealKdfCerts
import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.RealSpqrCerts
import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.TraceFacts
import BugInjection.Proofs.Spec.Cheval26WeakStateIdx1.Wire80
import DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Basic
import Symbolic.Proofs.Swarm.COMPOSED.CompTrace
import Symbolic.Proofs.Swarm.CREF.Stage1Kyber
import Symbolic.Proofs.Swarm.CREF.TRView
import Symbolic.Proofs.Swarm.UA.XlateSteps
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue
import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
import Symbolic.Proofs.Tests.Shared.Composed.Runs

/-!
Auxiliary lemmas for the `keygen` specification half of `Cheval26WeakStateIdx1Cli`:
1. Bridge from `WeakState.setup` to `SkippedKeyReplay.setup` / `FitsPins`, reusing Calls 0–3.
2. Single-ghost `¬ MemoCollisionOn` at Call 5 (`ev5`, `"other"`) via `RealPtDead.not_pt_cli_13_self_real`.
3. 6-step clean prefix `(gClean6 g, ss6WsClean, vis6WsClean)` explaining `ev0..ev5`, extending
   `ss4Clean 64 64` with `s4WsClean` (`aliceStart`) and `s5WsClean` (`messageEncrypt`).
4. Real-primitive `S1Covers` + `S2Covers` bundle for `gClean6 g`, certifying:
   - `x81Clean ∈ preKeyRepresentationsOn ... tr6WsClean (wireAt 81)`,
   - `¬ BobSessionStartCollidesOrImplicitRejectsOn` for `x81Clean` via `RealBsc81.noCandCollision_81_cert`,
   - `ExtraLeavesDisjoint` for `x81Clean` + `bobTrials` against `shiftExtraLeavesKg keygenSetup false`,
   - `ShiftTermOk` / `DhFlipKeysOk` and `DhKeysDisjoint` for all Call-6 terms, sends, stored states, and plaintexts.
-/

public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Disproofs.Impl.WeakState.NodesHelper

open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (ExecTrace)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.PQXDH (PQXDHState)
open DY.Libsignal.PQXDH.Refinement (PreKeyFields parsePreKeyWire)
open DY.Libsignal.TripleRatchet
  (RecvChain TRSignalMsg TRState chainKeyAt computeMac consumeMessageKey createChain kdfCk kdfRk
   maxForwardJumps messageVersion parseTrSignalMsg skippedSeeds spqrA2B spqrB2A trMsgKeys u32Max)
open DY.Libsignal.Composed.Refinement
  (BobSessionStartCollidesOrImplicitRejectsOn BytesMatchEntry DrawsMatch EventMatchesEntry
   Explains FaithfulInner Ghost GhostAndSemMatchSetup GhostWF MatchesEvents MatchesEventsAt
   MemoCollisionOn OpaqueSymbolSemantics OutputsMatch PathFaithfulAt PreKeyRecvMatches PreKeyRep
   ProtocolSetup ReadsFaithfully RunMatches SendMatches Step StepsStateFaithful StepsWF VisEntry
   bobChain bobDoneBaseKeys bobKeys bobTerms bobTrials bundlePreKeyIds encDraws encSendEntry
   gamma gamma' honestKeysOf honestSaltsOf kyberCoinEntries lastSent newRandoms pendingPreKey
   plaintextTerms preKeyRepresentationsOn prefixTerms principalTerms ptEntryOfNextEncrypt
   pubBytes randTerm received rngEntry runSteps runTrace runTraceMoves runWrapped
   sessionHandshakeEvents sessionHasDecrypted setupPublic setupSecret setupTrace stepView
   storedSecrets storedStates trWireBytes trialTerms)
open DY.Libsignal.Composed.Refinement.Cli
  (ExternContractsHoldCli RealPrimsMatch RealSpqrMatch realCliHooks)
open DY.Libsignal.Composed.Refinement.Keygen (KeygenSetup)
open Symbolic.BugInjection (PQXDHSpqrSetup)
open Symbolic.BugInjection.Witnesses.Cheval26WeakStateIdx1Cli (keygenSetup setup)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberCt1 compKyberCt2 compKyberCt2_length compKyberE1 compKyberE2 compKyberPk
   compKyberPk_length compKyberSs1 compKyberSs2)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (gamma'_concat gamma'_kemPk gamma'_literalToBytes gamma'_randTerm_nz gamma'_sign gamma'_trWireMsg
   gamma'_trunc8 gamma'_vk gamma_dhPk_real gamma_randTerm_nz interp_x25519Pub_real
   x25519PubBytesFast)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision
  (CandEntry EntryCovered ListCovers candPairSafe listCovers_mono)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval (RealSpqrSemantics)
open Symbolic.BugInjection.Proofs.Common443.CompExcuse
  (bobTrials_eq_nil_or_raw bobTrials_flatMap_trialTerms_sub_bobTerms
   memoCollisionOn_bobTrials_to_bobTerms memoCollisionOn_mono_new)
open Symbolic.BugInjection.Proofs.Common443.Census443Defs (encSt)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.TraceFacts
  (wire40Fast wire81Fast wireAt wireAt40_eq_fast wireAt40_parses wireAt81_eq_fast wireAt81_parses)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.Wire80
  (sendAt80_eq_fast sendAt80_parses wire80Fast)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealSpqrCerts
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealX25519Certs
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealKdfCerts
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealDecomp40
  (compKyberE2_length compKyberRow2_encaps_decaps)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBscDefs
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBscVals
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBsc81
  (anchorSfxs81 baseVals81 newCs81 newVals81 noCandCollision_81_cert proxyCs81)
open Symbolic.BugInjection.Disproofs.Impl.WeakState.NodesCert
  (dhCandsWs8 ws81DhCerts ws81Extra_cert)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBsc
  (not_readCollisionCliClassical_take5_real)
open Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealPtDead
  (not_pt_cli_13_self_real)
open Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay
  (FitsPins cleanAddrBs cleanAddrBs_eq_serializeAddresses cleanPts cleanTmplBundle_of_fits
   coins1Clean coins2Clean ev0InFast explains_clean_ev0123_real filterMap_newIndices_trSt_append
   filterMap_range_pqSt_append fitsPins_of_realPinned gClean
   ghostWF_gClean_vis4Clean ikAPkClean ikASkClean ikBPkClean ikBSkClean length_append_entry
   localAliceStartState localAliceStartTr localEncMsg localEncState localEncTr m1Clean m2Clean
   messageEncrypt_clean_runs msg1Clean msg2Clean oClean parse_m1Clean pqm1Clean pqm2Clean
   pqpkBClean pqskBClean r0 recvChainB3Clean runTrace_ss4Clean s0Clean s0Clean_runs s1Clean
   s1Clean_runs s2Clean s2Clean_runs s3Clean s3Clean_runs salt1Clean salt2Clean
   setupPublic_eq_of_fits setupPublic_r0_5 setupPublic_r0_6 setupPublic_r0_7
   setupRandomsAt_eq_of_fits setupRandomsAt_r0_eq setupTrace_eq_of_fits setupTrace_r0_eq
   setupTrace_r0_len spkBPkClean
   spkBSkClean spqrA1Clean spqrB0Clean spqrB3Clean ss4Clean stA0Clean stA1Clean stA2Clean
   stB3Clean stepView_s0Clean_eq stepView_s1Clean_eq stepView_s2Clean_eq stepView_s3Clean_eq
   stepsWF_ss4Clean storedSecrets_tr3Clean_eq storedSecrets_tr4Clean_eq storedStates_tr4Clean_eq
   tr1Clean tr1Clean_len tr2Clean tr2Clean_len tr3Clean tr3Clean_len tr4Clean tr4Clean_len
   vis3Clean vis4Clean
   aliceVis_localAliceStartTr at?_append_eq_of_eq at?_append_other_eq bobDoneBaseKeys_tr3Clean_nil
   exposures_localAliceStartTr exposures_localEncTr getEventAt_pq_localAliceStartTr hat37_tr4Clean
   isCurrentSnapshot_tr1Clean isCurrentSnapshot_tr2Clean lastSent_localEncTr localOk_s1Clean
   localOk_s2Clean newRandoms_localEncTr setupTr0 setupTr1 setupTr2 setupTr3)
open Symbolic.BugInjection.Disproofs.Impl.SkippedKeyReplay.NodesHelper
  (dhFlipKeysOk6_proxyRoots_all dhKeysSkr6 noPostPqSt_tr4Clean shiftTermOk_proxyRoots_all)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (serialize_localTR_memo stateAnchorPair suffix_drop_eq trStateProxyRoots)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore
  (transparent_dhPk transparent_randTerm)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftMemo
  (ExtraLeavesDisjoint extraLeavesDisjoint_of_bytesBool shiftExtraLeavesDisjointBool
   shiftExtraLeavesKg shiftPqxdhSerNameBytes)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd
  (DhFlipKeysOk DhKeysDisjoint ShiftTermOk dhFlipKeysOk_agree_dhPk dhFlipKeysOk_computeMac
   dhFlipKeysOk_concat dhFlipKeysOk_dhPk dhFlipKeysOk_hkdfBlock1 dhFlipKeysOk_hkdfBlock2
   dhFlipKeysOk_hmac dhFlipKeysOk_kdfCk dhFlipKeysOk_kemEncap dhFlipKeysOk_kemPk
   dhFlipKeysOk_kemSS dhFlipKeysOk_lit dhFlipKeysOk_mono dhFlipKeysOk_pqxdhIkm
   dhFlipKeysOk_pqxdhKdf dhFlipKeysOk_randTerm dhFlipKeysOk_serializedIk dhFlipKeysOk_spqrChainKey
   dhFlipKeysOk_spqrInit dhFlipKeysOk_spqrRecvSt dhFlipKeysOk_spqrSend dhFlipKeysOk_sym
   dhFlipKeysOk_trHonestWireMsg dhFlipKeysOk_trMsgKeys dhFlipKeysOk_trStateProxyRoots
   shiftTermOk_agree_of_transparent shiftTermOk_computeMac shiftTermOk_concat
   shiftTermOk_createChain_of_transparent shiftTermOk_dhPk shiftTermOk_kdfCk shiftTermOk_kemEncap
   shiftTermOk_kemPk_16 shiftTermOk_kemSS shiftTermOk_lit shiftTermOk_pqxdhIkm
   shiftTermOk_pqxdhKdf shiftTermOk_randTerm_of_ok shiftTermOk_serializedIk
   shiftTermOk_spqrChainKey shiftTermOk_spqrInit shiftTermOk_spqrRecvSt shiftTermOk_spqrSend
   shiftTermOk_sym shiftTermOk_trHonestWireMsg shiftTermOk_trMsgKeys
   shiftTermOk_trStateProxyRoots)

attribute [local instance]
  DY.Libsignal.Composed.instBytesFunctor_symbolic
  DY.Libsignal.Composed.instBytesLength_symbolic
  DY.Libsignal.Composed.instAttackerKnowledge_symbolic
  DY.Libsignal.Composed.instExecTraceTypes_symbolic
  DY.Libsignal.Composed.instBaseAttackerKnowledge_symbolic
  DY.Libsignal.Composed.instHasExecBytes
  DY.Libsignal.Composed.instHasExecEntryT
  DY.Libsignal.Composed.instHasExecEntryTBaseAttackerKnowledge
  DY.Libsignal.Composed.instHasExecTrace
  DY.Libsignal.Composed.instHasSubF
  DY.Libsignal.Composed.instHasSubFAttackerKnowledge
  DY.Libsignal.Composed.instHasSubFLength

/-! ## 1. Setup Bridge (`WeakState` ↔ `SkippedKeyReplay`) & Call 5 Send Refutation -/

abbrev wsEv0 := Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev0
abbrev wsEv1 := Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev1
abbrev wsEv2 := Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev2
abbrev wsEv3 := Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev3
abbrev wsEv4 := Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev4
abbrev wsEv5 := Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev5
abbrev wsEv6 := Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev6

theorem ws_setup_to_skr {interp : ExternInterpretation} {r : ProtocolSetup}
    (hf : CliSetupMatchesRealPinned setup (interp, realCliHooks) r) :
    CliSetupMatchesRealPinned
      Symbolic.BugInjection.Synthetic.Witnesses.SkippedKeyReplayCli.setup
      (interp, realCliHooks) r := by
  rcases hf with ⟨⟨⟨hwf, hopk, hrA, hrB, hsId, hkId, hs0, hs1, hs2, hsig1, hpub, hsig2, hksec,
    hlaws, hcan, _⟩, hec, hreal⟩, hs345, hab⟩
  exact ⟨⟨⟨hwf, hopk, hrA, hrB, hsId, hkId, hs0, hs1, hs2, hsig1, hpub, hsig2, hksec,
    hlaws, hcan, fun _ h => nomatch h⟩, hec, hreal⟩, hs345, hab⟩

theorem fitsPins_of_ws {interp : ExternInterpretation} {r : ProtocolSetup}
    (hf : CliSetupMatchesRealPinned setup (interp, realCliHooks) r) : FitsPins r :=
  fitsPins_of_realPinned (ws_setup_to_skr hf)

section
attribute [local irreducible] Symbolic.BugInjection.hexBytes

theorem not_memoCollisionOn_ev5_ws_real
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {ss : List Step} {vis : List VisEntry}
    (hf : CliSetupMatchesRealPinned setup (interp, realCliHooks) r)
    (hex : Explains interp r S g ss vis
      [.run wsEv0, .run wsEv1, .run wsEv2, .run wsEv3, .run wsEv4])
    (hpt : g.σ (runTrace r ss).length 32 = wsEv5.input) :
    ¬ MemoCollisionOn interp r S g (fun u => u.AttackerKnows (runTrace r ss))
        (runTrace r ss) vis [randTerm (runTrace r ss).length 32]
        [randTerm (runTrace r ss).length 32] := by
  intro hmemo
  have hex_cl := Symbolic.Proofs.Swarm.UA.ClassicalBridge.explainsClassical_of hex
    (by simp [Symbolic.Proofs.Swarm.UA.ClassicalBridge.BreakFree])
  have hsched := Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.schedFits_prefix_cliEvents
    (evs₁ := [.run wsEv0, .run wsEv1, .run wsEv2, .run wsEv3, .run wsEv4])
    (evs₂ := [.run wsEv5, .run wsEv6]) rfl
  obtain ⟨_, ms, hex_cli, _, hnb, htr, _, hpre, hpt_vis⟩ :=
    Symbolic.BugInjection.Proofs.Common443.CliEventBridge.xlate_inv_with_noBrk
      hf.1.1.1 hsched hex_cl (not_readCollisionCliClassical_take5_real hf hex_cl)
  have hem : EventMatchesEntry interp r S g
      (.pt (Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.SpecTop.ptAt 78))
      (ptEntryOfNextEncrypt r ms) := by
    refine ⟨rfl, ?_⟩
    simp only [ptEntryOfNextEncrypt, DY.Libsignal.Composed.Refinement.eventBytes, List.map]
    rw [gamma_randTerm_nz interp S g (by decide), htr]
    exact congrArg (fun x => [x]) hpt
  have hm1 := Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.memoCollisionOn_mono_prefixTerms
    (fun _ hu => hpre ▸ hu) hpt_vis hmemo
  rw [← htr] at hm1
  exact not_pt_cli_13_self_real hf hnb hex_cli hem hm1
end

/-! ## 2. Clean 6-Step Ghost `gClean6` and `< 55` Term Agreement -/

def gClean6 (g : Ghost) : Ghost where
  σ t n :=
    if t < 55 then (gClean g).σ t n
    else if t = 55 ∧ n = 32 then rng44Fast
    else if t = 56 ∧ n = 32 then compKyberE2
    else if t = 57 ∧ n = 32 then rng77Fast
    else if t = 64 ∧ n = 32 then pt78Fast
    else if t = 65 then rng79Fast.take n
    else List.replicate n 0
  addr _ := cleanAddrBs

private theorem gClean6_σ_lt55 (g : Ghost) {t n : Nat} (ht : t < 55) :
    (gClean6 g).σ t n = (gClean g).σ t n := by unfold gClean6; simp [ht]
private theorem gClean6_55 (g : Ghost) : (gClean6 g).σ 55 32 = rng44Fast := by unfold gClean6; simp
private theorem gClean6_56 (g : Ghost) : (gClean6 g).σ 56 32 = compKyberE2 := by unfold gClean6; simp
private theorem gClean6_57 (g : Ghost) : (gClean6 g).σ 57 32 = rng77Fast := by unfold gClean6; simp
private theorem gClean6_64 (g : Ghost) : (gClean6 g).σ 64 32 = pt78Fast := by unfold gClean6; simp
private theorem gClean6_65 (g : Ghost) (n : Nat) : (gClean6 g).σ 65 n = rng79Fast.take n := by
  unfold gClean6; simp

private def AgreesG6 (t : DY.Bytes) : Prop :=
  ∀ interp S g, gamma' interp S (gClean6 g) t = gamma' interp S (gClean g) t

private theorem gamma_gClean6_eq_gClean (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) {t : DY.Bytes} (h : AgreesG6 t) :
    gamma interp S (gClean6 g) t = gamma interp S (gClean g) t :=
  congrArg (·.bytes) (h interp S g)

section AgreesG6Comb
open DY.Libsignal.Composed.Refinement
  (concretizeDh concretizeDhPk concretizeKdf concretizeKemEncap concretizeKemSS
   concretizeRandom concretizeSpqrChainKey concretizeSpqrInit concretizeSpqrSendKey
   concretizeSpqrSendMsg concretizeSpqrSendState concretizeSym)

private theorem agreesG6_randTerm {ts sz : Nat} (h : ts < 55) : AgreesG6 (randTerm ts sz) :=
  fun i S g => by
    by_cases h0 : sz = 0
    · subst h0; unfold gamma' randTerm
      rw [DY.Bytes.rec_eq (concretizeRandom (gClean6 g)), DY.Bytes.rec_eq (concretizeRandom (gClean g))]
      simp [concretizeRandom]
    · rw [gamma'_randTerm_nz i S (gClean6 g) h0, gamma'_randTerm_nz i S (gClean g) h0, gClean6_σ_lt55 g h]

private theorem agreesG6_lit (ba : ByteArray) : AgreesG6 (DY.Literal.literalToBytes ba) :=
  fun i S g => by rw [gamma'_literalToBytes, gamma'_literalToBytes]

private theorem agreesG6_concat {a b : DY.Bytes} (ha : AgreesG6 a) (hb : AgreesG6 b) :
    AgreesG6 (DY.Concat.concat a b) :=
  fun i S g => by rw [gamma'_concat, gamma'_concat, ha i S g, hb i S g]

private theorem agreesG6_dhPk {sk : DY.Bytes} (hsk : AgreesG6 sk) :
    AgreesG6 (DY.DiffieHellman.dhPk sk) := fun i S g => by
  unfold gamma'
  change ({ sk } : DY.DiffieHellman.DhPk.SubF _).pack.rec _ =
    ({ sk } : DY.DiffieHellman.DhPk.SubF _).pack.rec _
  rw [DY.Bytes.rec_eq (concretizeDhPk i), DY.Bytes.rec_eq (concretizeDhPk i)]
  dsimp only [concretizeDhPk]; have h := hsk i S g; unfold gamma' at h; rw [h]

private theorem agreesG6_dh_pack {p s : DY.Bytes} (hp : AgreesG6 p) (hs : AgreesG6 s) :
    AgreesG6 (({ pk := p, sk := s } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack) := fun i S g => by
  unfold gamma'
  rw [DY.Bytes.rec_eq (concretizeDh i), DY.Bytes.rec_eq (concretizeDh i)]
  dsimp only [concretizeDh]; have h1 := hp i S g; have h2 := hs i S g; unfold gamma' at h1 h2; rw [h1, h2]

private theorem agreesG6_agree_dhPk {a b : DY.Bytes} (ha : AgreesG6 a) (hb : AgreesG6 b) :
    AgreesG6 (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk a) b) := by
  unfold DY.Libsignal.PQXDH.agree
  rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.x25519Key_dhPk_eq]
  dsimp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh, DY.DiffieHellman.instCanDHBytes]
  rw [show (DY.DiffieHellman.dhPk a).view? DY.DiffieHellman.DhPk.SubF = some ⟨a⟩ from DY.BytesView.view_pack _]
  dsimp only; split
  · exact agreesG6_dh_pack (agreesG6_dhPk ha) hb
  · exact agreesG6_dh_pack (agreesG6_dhPk hb) ha

private theorem agreesG6_hmac {k d : DY.Bytes} (hk : AgreesG6 k) (hd : AgreesG6 d) :
    AgreesG6 (DY.Libsignal.TripleRatchet.hmac k d) := fun i S g => by
  unfold gamma' DY.Libsignal.TripleRatchet.hmac
  change ({ salt := k, ikm := d } : DY.KdfExtract.KdfExtract.SubF _).pack.rec _ =
    ({ salt := k, ikm := d } : DY.KdfExtract.KdfExtract.SubF _).pack.rec _
  rw [DY.Bytes.rec_eq (concretizeKdf i), DY.Bytes.rec_eq (concretizeKdf i)]
  dsimp only [concretizeKdf]; have h1 := hk i S g; have h2 := hd i S g; unfold gamma' at h1 h2; rw [h1, h2]

private theorem agreesG6_symEnc {k iv m : DY.Bytes}
    (hk : AgreesG6 k) (hiv : AgreesG6 iv) (hm : AgreesG6 m) : AgreesG6 (DY.SymEnc.symEnc k iv m) :=
  fun i S g => by
    unfold gamma'
    change ({ key := k, iv, msg := m } : DY.SymEnc.Enc.SubF _).pack.rec _ =
      ({ key := k, iv, msg := m } : DY.SymEnc.Enc.SubF _).pack.rec _
    rw [DY.Bytes.rec_eq (concretizeSym i), DY.Bytes.rec_eq (concretizeSym i)]
    dsimp only [concretizeSym]
    have h1 := hk i S g; have h2 := hiv i S g; have h3 := hm i S g; unfold gamma' at h1 h2 h3; rw [h1, h2, h3]

private theorem agreesG6_trunc8 {a : DY.Bytes} (ha : AgreesG6 a) : AgreesG6 (DY.Trunc.trunc8 a) :=
  fun i S g => by rw [gamma'_trunc8, gamma'_trunc8, ha i S g]

private theorem agreesG6_trWireMsg {v : UInt8} {rk ct pq : DY.Bytes} {c pc : UInt32}
    {ev : DY.TrWire.EncodingVariation} (hrk : AgreesG6 rk) (hct : AgreesG6 ct) (hpq : AgreesG6 pq) :
    AgreesG6 (DY.TrWire.trWireMsg v rk c pc ct pq ev) :=
  fun i S g => by rw [gamma'_trWireMsg, gamma'_trWireMsg, hrk i S g, hct i S g, hpq i S g]; rfl

private theorem agreesG6_kemPk {sk : DY.Bytes} (hsk : AgreesG6 sk) : AgreesG6 (DY.PQKem.kemPk sk) :=
  fun i S g => by rw [gamma'_kemPk, gamma'_kemPk, hsk i S g]

private theorem agreesG6_kemEncap {pk e : DY.Bytes} (hpk : AgreesG6 pk) (he : AgreesG6 e) :
    AgreesG6 (DY.PQKem.kemEncap pk e).1 ∧ AgreesG6 (DY.PQKem.kemEncap pk e).2 :=
  ⟨fun i S g => by
    unfold gamma'
    change ({ pk, entropy := e } : DY.PQKem.Encap.SubF _).pack.rec _ =
      ({ pk, entropy := e } : DY.PQKem.Encap.SubF _).pack.rec _
    rw [DY.Bytes.rec_eq (concretizeKemEncap i), DY.Bytes.rec_eq (concretizeKemEncap i)]
    dsimp only [concretizeKemEncap]
    have h1 := hpk i S g; have h2 := he i S g; unfold gamma' at h1 h2; simp only [h1, h2],
   fun i S g => by
    unfold gamma'
    change ({ pk, entropy := e } : DY.PQKem.SharedSecret.SubF _).pack.rec _ =
      ({ pk, entropy := e } : DY.PQKem.SharedSecret.SubF _).pack.rec _
    rw [DY.Bytes.rec_eq (concretizeKemSS i S), DY.Bytes.rec_eq (concretizeKemSS i S)]
    dsimp only [concretizeKemSS]
    have h1 := hpk i S g; have h2 := he i S g; unfold gamma' at h1 h2; simp only [h1, h2]⟩

private theorem agreesG6_sign {sk n m : DY.Bytes}
    (hsk : AgreesG6 sk) (hn : AgreesG6 n) (hm : AgreesG6 m) : AgreesG6 (DY.Signature.sign sk n m) :=
  fun i S g => by rw [gamma'_sign, gamma'_sign]; unfold gamma; rw [hsk i S g, hn i S g, hm i S g]

private theorem agreesG6_spqrInit {a p : DY.Bytes} (ha : AgreesG6 a) (hp : AgreesG6 p) :
    AgreesG6 (DY.Spqr.spqrInit a p) := fun i S g => by
  unfold gamma' DY.Spqr.spqrInit
  rw [DY.Bytes.rec_eq (concretizeSpqrInit S), DY.Bytes.rec_eq (concretizeSpqrInit S)]
  dsimp only [concretizeSpqrInit]
  have h1 := ha i S g; have h2 := hp i S g; unfold gamma' at h1 h2; rw [h1, h2]

private theorem agreesG6_spqrChainKey {a p k : DY.Bytes}
    (ha : AgreesG6 a) (hp : AgreesG6 p) (hk : AgreesG6 k) : AgreesG6 (DY.Spqr.spqrChainKey a p k) :=
  fun i S g => by
    unfold gamma' DY.Spqr.spqrChainKey
    rw [DY.Bytes.rec_eq (concretizeSpqrChainKey S), DY.Bytes.rec_eq (concretizeSpqrChainKey S)]
    dsimp only [concretizeSpqrChainKey]
    have h1 := ha i S g; have h2 := hp i S g; have h3 := hk i S g; unfold gamma' at h1 h2 h3; rw [h1, h2, h3]

private theorem agreesG6_spqrSend_st_msg {st c : DY.Bytes} (hst : AgreesG6 st) (hc : AgreesG6 c) :
    AgreesG6 (DY.Spqr.spqrSend st c).1 ∧ AgreesG6 (DY.Spqr.spqrSend st c).2.2 :=
  ⟨fun i S g => by
    unfold gamma' DY.Spqr.spqrSend
    rw [DY.Bytes.rec_eq (concretizeSpqrSendState S), DY.Bytes.rec_eq (concretizeSpqrSendState S)]
    dsimp only [concretizeSpqrSendState]
    have h1 := hst i S g; have h2 := hc i S g; unfold gamma' at h1 h2; rw [h1, h2],
   fun i S g => by
    unfold gamma' DY.Spqr.spqrSend
    rw [DY.Bytes.rec_eq (concretizeSpqrSendMsg S), DY.Bytes.rec_eq (concretizeSpqrSendMsg S)]
    dsimp only [concretizeSpqrSendMsg]
    have h1 := hst i S g; have h2 := hc i S g; unfold gamma' at h1 h2; rw [h1, h2]⟩

private theorem agreesG6_spqrSend_init {a p c : DY.Bytes}
    (ha : AgreesG6 a) (hp : AgreesG6 p) (hc : AgreesG6 c) :
    AgreesG6 (DY.Spqr.spqrSend (DY.Spqr.spqrInit a p) c).1 ∧
    AgreesG6 (DY.Spqr.spqrSend (DY.Spqr.spqrInit a p) c).2.1 ∧
    AgreesG6 (DY.Spqr.spqrSend (DY.Spqr.spqrInit a p) c).2.2 :=
  let ⟨h1, h3⟩ := agreesG6_spqrSend_st_msg (agreesG6_spqrInit ha hp) hc
  ⟨h1, by unfold DY.Spqr.spqrSend DY.Spqr.spqrInit; dsimp only; rw [DY.BytesView.view_pack]
          exact agreesG6_spqrChainKey ha hp (agreesG6_lit _), h3⟩

private theorem agreesG6_spqrSend_step {st c : DY.Bytes}
    (hnone : st.view? DY.Spqr.InitState.SubF = none) (hst : AgreesG6 st) (hc : AgreesG6 c) :
    AgreesG6 (DY.Spqr.spqrSend st c).1 ∧ AgreesG6 (DY.Spqr.spqrSend st c).2.1 ∧
    AgreesG6 (DY.Spqr.spqrSend st c).2.2 :=
  let ⟨h1, h3⟩ := agreesG6_spqrSend_st_msg hst hc
  ⟨h1, fun i S g => by
    unfold gamma' DY.Spqr.spqrSend; dsimp only; rw [hnone]
    rw [DY.Bytes.rec_eq (concretizeSpqrSendKey S), DY.Bytes.rec_eq (concretizeSpqrSendKey S)]
    dsimp only [concretizeSpqrSendKey]
    have ha := hst i S g; have hb := hc i S g; unfold gamma' at ha hb; rw [ha, hb], h3⟩

private theorem agreesG6_hkdf1 {prk lbl : DY.Bytes} (hp : AgreesG6 prk) (hl : AgreesG6 lbl) :
    AgreesG6 (DY.Libsignal.TripleRatchet.hkdfBlock1 prk lbl) :=
  agreesG6_hmac hp (agreesG6_concat hl (agreesG6_lit _))
private theorem agreesG6_hkdf2 {prk lbl : DY.Bytes} (hp : AgreesG6 prk) (hl : AgreesG6 lbl) :
    AgreesG6 (DY.Libsignal.TripleRatchet.hkdfBlock2 prk lbl) :=
  agreesG6_hmac hp (agreesG6_concat (agreesG6_hkdf1 hp hl) (agreesG6_concat hl (agreesG6_lit _)))
private theorem agreesG6_hkdf3 {prk lbl : DY.Bytes} (hp : AgreesG6 prk) (hl : AgreesG6 lbl) :
    AgreesG6 (DY.Libsignal.TripleRatchet.hkdfBlock3 prk lbl) :=
  agreesG6_hmac hp (agreesG6_concat (agreesG6_hkdf2 hp hl) (agreesG6_concat hl (agreesG6_lit _)))
private theorem agreesG6_createChain_dhPk {rk a b : DY.Bytes}
    (hrk : AgreesG6 rk) (ha : AgreesG6 a) (hb : AgreesG6 b) :
    AgreesG6 (createChain rk (DY.DiffieHellman.dhPk a) b).1 ∧
    AgreesG6 (createChain rk (DY.DiffieHellman.dhPk a) b).2 :=
  let hp := agreesG6_hmac hrk (agreesG6_agree_dhPk ha hb)
  ⟨agreesG6_hkdf1 hp (agreesG6_lit _), agreesG6_hkdf2 hp (agreesG6_lit _)⟩
private theorem agreesG6_trMsgKeys {salt seed : DY.Bytes} (hs : AgreesG6 salt) (hd : AgreesG6 seed) :
    AgreesG6 (trMsgKeys salt seed).cipherKey ∧ AgreesG6 (trMsgKeys salt seed).macKey ∧
    AgreesG6 (trMsgKeys salt seed).iv :=
  let hp := agreesG6_hmac hs hd
  ⟨agreesG6_hkdf1 hp (agreesG6_lit _), agreesG6_hkdf2 hp (agreesG6_lit _),
   agreesG6_hkdf3 hp (agreesG6_lit _)⟩
private theorem agreesG6_computeMac {mk a b w : DY.Bytes}
    (hmk : AgreesG6 mk) (ha : AgreesG6 a) (hb : AgreesG6 b) (hw : AgreesG6 w) :
    AgreesG6 (computeMac mk a b w) :=
  agreesG6_trunc8 (agreesG6_hmac hmk (agreesG6_concat ha (agreesG6_concat hb hw)))

private theorem gClean6_σ_lt22 (g : Ghost) {t n : Nat} (ht : t < 22) :
    (gClean6 g).σ t n = g.σ t n := by
  rw [gClean6_σ_lt55 g (by omega)]; unfold gClean; simp [ht]

private theorem gamma'_gClean6_rand_lt22 (i : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) {t n : Nat} (ht : t < 22) :
    gamma' i S (gClean6 g) (randTerm t n) = gamma' i S g (randTerm t n) := by
  by_cases h0 : n = 0
  · subst h0; unfold gamma' randTerm
    rw [DY.Bytes.rec_eq (concretizeRandom (gClean6 g)), DY.Bytes.rec_eq (concretizeRandom g)]
    simp [concretizeRandom]
  · rw [gamma'_randTerm_nz i S (gClean6 g) h0, gamma'_randTerm_nz i S g h0, gClean6_σ_lt22 g ht]

private theorem gamma'_gClean6_dhPk_lt22 (i : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) {t n : Nat} (ht : t < 22) :
    gamma' i S (gClean6 g) (DY.DiffieHellman.dhPk (randTerm t n)) =
      gamma' i S g (DY.DiffieHellman.dhPk (randTerm t n)) := by
  unfold gamma'
  change ({ sk := randTerm t n } : DY.DiffieHellman.DhPk.SubF _).pack.rec _ =
    ({ sk := randTerm t n } : DY.DiffieHellman.DhPk.SubF _).pack.rec _
  rw [DY.Bytes.rec_eq (concretizeDhPk i), DY.Bytes.rec_eq (concretizeDhPk i)]
  dsimp only [concretizeDhPk]; have h := gamma'_gClean6_rand_lt22 (n := n) i S g ht
  unfold gamma' at h; rw [h]
end AgreesG6Comb

private theorem ghostAndSemMatchSetup_gClean6_real {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    (hp : FitsPins r) (hsetup : GhostAndSemMatchSetup interp r S g) :
    GhostAndSemMatchSetup interp r S (gClean6 g) := by
  refine ⟨?_, ?_, hsetup.2.2⟩
  · intro p hp_mem
    have hp_r0 : p ∈ [(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64)] := by
      rwa [setupRandomsAt_eq_of_fits hp, setupRandomsAt_r0_eq] at hp_mem
    have hlt : p.1 < 22 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_r0
      rcases hp_r0 with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [gClean6_σ_lt22 g hlt]; exact hsetup.1 p hp_mem
  · intro t ht
    have h1 := hsetup.2.1 t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    suffices hEq : gamma' interp S (gClean6 g) t = gamma' interp S g t by
      unfold gamma at h1 ⊢; rw [hEq]; exact h1
    have hr := fun {k n} (hk : k < 22) => gamma'_gClean6_rand_lt22 (n := n) interp S g hk
    rcases ht with rfl | rfl | rfl
    · unfold ProtocolSetup.spkSigTerm; rw [setupPublic_eq_of_fits hp 5, setupPublic_r0_5]
      rw [gamma'_sign, gamma'_sign]; unfold gamma
      rw [hr (by decide), hr (by decide)]
      unfold DY.Libsignal.PQXDH.encodeEC DY.Libsignal.TripleRatchet.litByte
      rw [gamma'_concat, gamma'_concat, gamma'_literalToBytes, gamma'_literalToBytes,
          gamma'_gClean6_dhPk_lt22 interp S g (by decide)]
    · unfold ProtocolSetup.pqpkPubTerm; rw [setupPublic_eq_of_fits hp 6, setupPublic_r0_6]
      rw [gamma'_kemPk, gamma'_kemPk, hr (by decide)]
    · unfold ProtocolSetup.pqpkSigTerm; rw [setupPublic_eq_of_fits hp 7, setupPublic_r0_7]
      rw [gamma'_sign, gamma'_sign]; unfold gamma
      rw [hr (by decide), hr (by decide)]
      unfold DY.Libsignal.PQXDH.encodeKEM DY.Libsignal.TripleRatchet.litByte
      rw [gamma'_concat, gamma'_concat, gamma'_literalToBytes, gamma'_literalToBytes,
          gamma'_kemPk, gamma'_kemPk, hr (by decide)]

/-! ## 3. Steps `s4WsClean`, `s5WsClean`, Traces `tr5WsClean`, `tr6WsClean`, and Pure Forms -/

@[expose] def s4WsClean : Step := s0Clean

@[expose] def s5WsClean : Step := .messageEncrypt "alice" 63 64 66

@[expose] def ss6WsClean : List Step :=
  [s0Clean, s1Clean 64, s2Clean 64, s3Clean, s4WsClean, s5WsClean]

noncomputable def o2WsClean : DY.Libsignal.PQXDH.AliceHandshakeOut :=
  Symbolic.Swarm.COMPOSED.CompTrace.aliceOut (tr4Clean 64 64)
    ikASkClean ikBPkClean spkBPkClean pqpkBClean none

noncomputable def stA2WsClean : TRState :=
  localAliceStartState (tr4Clean 64 64) "bob" o2WsClean

noncomputable def tr5WsClean : ExecTrace :=
  localAliceStartTr (tr4Clean 64 64) "alice" "bob" o2WsClean

noncomputable def salt5WsClean : DY.Bytes :=
  (DY.Spqr.spqrSend stA2WsClean.spqr (randTerm 65 64)).2.1

noncomputable def stA2'WsClean : TRState :=
  localEncState stA2WsClean (randTerm 65 64)

noncomputable def m5WsClean : DY.Bytes :=
  localEncMsg stA2WsClean (randTerm 65 64) salt5WsClean (randTerm 64 32)

noncomputable def tr6WsClean : ExecTrace :=
  localEncTr tr5WsClean "alice" 63 64 stA2WsClean salt5WsClean

noncomputable def vis6WsClean : List VisEntry :=
  vis4Clean 64 64 ++
    stepView s4WsClean (tr4Clean 64 64)
      (runWrapped Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev4) ++
    stepView s5WsClean tr5WsClean
      (runWrapped Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev5)

noncomputable def x81Clean : PreKeyRep :=
  ⟨o2WsClean.ek, o2WsClean.ct, m1Clean 64⟩

theorem x81Clean_msg : x81Clean.msg = m1Clean 64 := by unfold x81Clean; rfl

-- Self-contained pure computable counterparts (concrete trace lengths 22, 55, 64)
private def mkAliceOutPure (t : Nat) : DY.Libsignal.PQXDH.AliceHandshakeOut :=
  let ek := randTerm t 32
  let e := randTerm (t + 1) 32
  let (ct, keys) := DY.Libsignal.PQXDH.aliceAgreement ikASkClean ek ikBPkClean spkBPkClean pqpkBClean none e
  { ikA := DY.DiffieHellman.dhPk ikASkClean, ikB := ikBPkClean, spk := spkBPkClean,
    pqpk := pqpkBClean, opk := none, ek := DY.DiffieHellman.dhPk ek, ct, keys }

private def mkStA0Pure (o : DY.Libsignal.PQXDH.AliceHandshakeOut) (t : Nat) : TRState :=
  let dhsA := randTerm t 32
  let (rkA, cksA) := createChain o.keys.rk o.spk dhsA
  { peer := "bob", myIk := DY.Libsignal.PQXDH.serializedIk o.ikA,
    peerIk := DY.Libsignal.PQXDH.serializedIk o.ikB,
    rk := rkA, dhs := dhsA, cks := cksA, ns := 0, pn := 0,
    sid := DY.Concat.concat (DY.DiffieHellman.dhPk dhsA) o.keys.rk,
    initiator := true, rIdx := 1,
    recv := [{ ratchetKey := o.spk, chainKey := o.keys.ck, index := 0, rIdx := 1 }],
    spqr := DY.Spqr.spqrInit o.keys.pqr spqrA2B }

private abbrev o1Pure := mkAliceOutPure 22
private abbrev stA0Pure := mkStA0Pure o1Pure 24
private def salt1Pure : DY.Bytes := (DY.Spqr.spqrSend stA0Pure.spqr (randTerm 32 64)).2.1
private def stA1Pure : TRState := localEncState stA0Pure (randTerm 32 64)
private def msg1Pure : TRSignalMsg :=
  Symbolic.Proofs.Tests.Shared.Composed.Runs.encSig stA0Pure (randTerm 32 64) salt1Pure (randTerm 31 32)
private def m1Pure : DY.Bytes := localEncMsg stA0Pure (randTerm 32 64) salt1Pure (randTerm 31 32)
private def salt2Pure : DY.Bytes := (DY.Spqr.spqrSend stA1Pure.spqr (randTerm 39 64)).2.1
private def msg2Pure : TRSignalMsg :=
  Symbolic.Proofs.Tests.Shared.Composed.Runs.encSig stA1Pure (randTerm 39 64) salt2Pure (randTerm 38 32)
private def m2Pure : DY.Bytes := localEncMsg stA1Pure (randTerm 39 64) salt2Pure (randTerm 38 32)
private abbrev o2WsPure := mkAliceOutPure 55
private abbrev stA2WsPure := mkStA0Pure o2WsPure 57
private def salt5WsPure : DY.Bytes := (DY.Spqr.spqrSend stA2WsPure.spqr (randTerm 65 64)).2.1
private def stA2'WsPure : TRState := localEncState stA2WsPure (randTerm 65 64)
private def m5WsPure : DY.Bytes := localEncMsg stA2WsPure (randTerm 65 64) salt5WsPure (randTerm 64 32)

private theorem o1_eq_pure : oClean = o1Pure := by
  unfold oClean Symbolic.Swarm.COMPOSED.CompTrace.aliceOut Symbolic.Swarm.COMPOSED.CompTrace.mkRand
    o1Pure mkAliceOutPure
  rw [setupTrace_r0_len]; rfl
private theorem stA0_eq_pure : stA0Clean = stA0Pure := by
  unfold stA0Clean localAliceStartState stA0Pure mkStA0Pure; rw [setupTrace_r0_len, o1_eq_pure]
private theorem salt1_eq_pure : salt1Clean 64 = salt1Pure := by
  unfold salt1Clean salt1Pure coins1Clean; rw [stA0_eq_pure]
private theorem stA1_eq_pure : stA1Clean 64 = stA1Pure := by
  unfold stA1Clean stA1Pure coins1Clean; rw [stA0_eq_pure]
private theorem msg1_eq_pure : msg1Clean 64 = msg1Pure := by
  unfold msg1Clean msg1Pure coins1Clean; rw [stA0_eq_pure, salt1_eq_pure]
private theorem m1_eq_pure : m1Clean 64 = m1Pure := by
  unfold m1Clean m1Pure coins1Clean; rw [stA0_eq_pure, salt1_eq_pure]
private theorem salt2_eq_pure : salt2Clean 64 64 = salt2Pure := by
  unfold salt2Clean salt2Pure spqrA1Clean coins1Clean coins2Clean; rw [stA0_eq_pure]; rfl
private theorem msg2_eq_pure : msg2Clean 64 64 = msg2Pure := by
  unfold msg2Clean msg2Pure coins2Clean; rw [stA1_eq_pure, salt2_eq_pure]
private theorem m2_eq_pure : m2Clean 64 64 = m2Pure := by
  unfold m2Clean m2Pure coins2Clean; rw [stA1_eq_pure, salt2_eq_pure]

private theorem agreesG6_s1_bundle :
    AgreesG6 oClean.ek ∧ AgreesG6 oClean.ct ∧
    AgreesG6 (DY.DiffieHellman.dhPk stA0Clean.dhs) ∧
    AgreesG6 (pqm1Clean 64) ∧
    AgreesG6 (msg1Clean 64).wire ∧ AgreesG6 (msg1Clean 64).mac ∧
    AgreesG6 (msg1Clean 64).ciphertext ∧ AgreesG6 (m1Clean 64) ∧
    AgreesG6 (msg2Clean 64 64).wire ∧ AgreesG6 (msg2Clean 64 64).mac ∧
    AgreesG6 (msg2Clean 64 64).ciphertext ∧ AgreesG6 (msg2Clean 64 64).ratchetKey ∧
    AgreesG6 (msg2Clean 64 64).pqRatchet ∧ AgreesG6 (m2Clean 64 64) := by
  have hr : ∀ {t s}, t < 55 → AgreesG6 (randTerm t s) := fun h => agreesG6_randTerm h
  have h0 : AgreesG6 ikASkClean := hr (by decide)
  have h5 : AgreesG6 ikBSkClean := hr (by decide)
  have h10 : AgreesG6 spkBSkClean := hr (by decide)
  have h22 := hr (s := 32) (t := 22) (by decide)
  have h24 := hr (s := 32) (t := 24) (by decide)
  have hserA : AgreesG6 stA0Pure.myIk := agreesG6_concat (agreesG6_lit _) (agreesG6_dhPk h0)
  have hserB : AgreesG6 stA0Pure.peerIk := agreesG6_concat (agreesG6_lit _) (agreesG6_dhPk h5)
  have ⟨hct, hss⟩ := agreesG6_kemEncap (agreesG6_kemPk (hr (t := 16) (s := 64) (by decide)))
    (hr (t := 23) (s := 32) (by decide))
  have hpqPrk : AgreesG6
      (DY.Libsignal.TripleRatchet.hmac DY.Libsignal.TripleRatchet.zeroSalt
        (DY.Libsignal.PQXDH.pqxdhIkm
          (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk spkBSkClean) ikASkClean)
          (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk ikBSkClean) (randTerm 22 32))
          (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk spkBSkClean) (randTerm 22 32))
          none (DY.PQKem.kemEncap pqpkBClean (randTerm 23 32)).2)) :=
    agreesG6_hmac (agreesG6_lit _)
      (agreesG6_concat (agreesG6_lit _)
        (agreesG6_concat (agreesG6_agree_dhPk h10 h0)
          (agreesG6_concat (agreesG6_agree_dhPk h5 h22)
            (agreesG6_concat (agreesG6_agree_dhPk h10 h22) hss))))
  have hrk : AgreesG6 o1Pure.keys.rk := agreesG6_hkdf1 hpqPrk (agreesG6_lit _)
  have hpqr : AgreesG6 o1Pure.keys.pqr := agreesG6_hkdf3 hpqPrk (agreesG6_lit _)
  have ⟨_, hcks0⟩ := agreesG6_createChain_dhPk hrk h10 h24
  have hseed1 : AgreesG6 (kdfCk stA0Pure.cks).2 := agreesG6_hmac hcks0 (agreesG6_lit _)
  have hcks1 : AgreesG6 stA1Pure.cks := agreesG6_hmac hcks0 (agreesG6_lit _)
  have hseed2 : AgreesG6 (kdfCk stA1Pure.cks).2 := agreesG6_hmac hcks1 (agreesG6_lit _)
  have ⟨hspqr1, hsalt1, hpqm1⟩ : AgreesG6 stA1Pure.spqr ∧ AgreesG6 salt1Pure ∧
      AgreesG6 (DY.Spqr.spqrSend stA0Pure.spqr (randTerm 32 64)).2.2 :=
    agreesG6_spqrSend_init hpqr (agreesG6_lit _) (hr (by decide))
  have ⟨_, hsalt2, hpqm2⟩ := agreesG6_spqrSend_step
    (DY.BytesView.view?_pack_eq_none DY.Spqr.InitState.SubF
      ({ st := DY.Spqr.spqrInit o1Pure.keys.pqr spqrA2B, coins := randTerm 32 64 } :
        DY.Spqr.SendState.SubF DY.Bytes)) hspqr1 (hr (t := 39) (s := 64) (by decide))
  have ⟨hmk1_ck, hmk1_mk, hmk1_iv⟩ := agreesG6_trMsgKeys hsalt1 hseed1
  have ⟨hmk2_ck, hmk2_mk, hmk2_iv⟩ := agreesG6_trMsgKeys hsalt2 hseed2
  have hdhsPk := agreesG6_dhPk h24
  have hct1 := agreesG6_symEnc hmk1_ck hmk1_iv (hr (t := 31) (s := 32) (by decide))
  have hwire1 := agreesG6_trWireMsg (v := messageVersion) (c := 0) (pc := 0)
    (ev := DY.TrWire.canonicalVariation) hdhsPk hct1 hpqm1
  have hmac1 := agreesG6_computeMac hmk1_mk hserA hserB hwire1
  have hct2 := agreesG6_symEnc hmk2_ck hmk2_iv (hr (t := 38) (s := 32) (by decide))
  have hwire2 := agreesG6_trWireMsg (v := messageVersion) (c := 1) (pc := 0)
    (ev := DY.TrWire.canonicalVariation) hdhsPk hct2 hpqm2
  have hmac2 := agreesG6_computeMac hmk2_mk hserA hserB hwire2
  exact ⟨o1_eq_pure ▸ agreesG6_dhPk h22, o1_eq_pure ▸ hct, stA0_eq_pure ▸ hdhsPk,
    by unfold pqm1Clean coins1Clean; rw [stA0_eq_pure]; exact hpqm1,
    msg1_eq_pure ▸ hwire1, msg1_eq_pure ▸ hmac1, msg1_eq_pure ▸ hct1,
    m1_eq_pure ▸ agreesG6_concat hwire1 hmac1,
    msg2_eq_pure ▸ hwire2, msg2_eq_pure ▸ hmac2, msg2_eq_pure ▸ hct2,
    msg2_eq_pure ▸ hdhsPk, msg2_eq_pure ▸ hpqm2, m2_eq_pure ▸ agreesG6_concat hwire2 hmac2⟩

private theorem o2WsClean_eq_pure : o2WsClean = o2WsPure := by
  unfold o2WsClean Symbolic.Swarm.COMPOSED.CompTrace.aliceOut Symbolic.Swarm.COMPOSED.CompTrace.mkRand
    o2WsPure mkAliceOutPure
  rw [tr4Clean_len]; rfl
private theorem stA2WsClean_eq_pure : stA2WsClean = stA2WsPure := by
  unfold stA2WsClean localAliceStartState stA2WsPure mkStA0Pure; rw [tr4Clean_len, o2WsClean_eq_pure]
private theorem salt5WsClean_eq_pure : salt5WsClean = salt5WsPure := by
  unfold salt5WsClean salt5WsPure; rw [stA2WsClean_eq_pure]
private theorem stA2'WsClean_eq_pure : stA2'WsClean = stA2'WsPure := by
  unfold stA2'WsClean stA2'WsPure; rw [stA2WsClean_eq_pure]
private theorem m5WsClean_eq_pure : m5WsClean = m5WsPure := by
  unfold m5WsClean m5WsPure; rw [stA2WsClean_eq_pure, salt5WsClean_eq_pure]

private theorem rawOut_setup_eq : rawOut (setupTrace r0) = oClean := by
  rw [o1_eq_pure]
  unfold rawOut Symbolic.BugInjection.Proofs.Common443.Census443Defs.iniAliceOut o1Pure mkAliceOutPure
    ikASkClean ikBPkClean spkBPkClean pqpkBClean
  rw [setupTrace_r0_len]
private theorem rawSt0_setup_eq : rawSt0 (setupTrace r0) = stA0Clean := by
  rw [stA0_eq_pure]
  unfold rawSt0 Symbolic.BugInjection.Proofs.Common443.Census443Defs.iniAliceStartState stA0Pure mkStA0Pure
  rw [rawOut_setup_eq, o1_eq_pure, setupTrace_r0_len]
private theorem rawOut_tr4_eq : rawOut (tr4Clean 64 64) = o2WsClean := by
  rw [o2WsClean_eq_pure]
  unfold rawOut Symbolic.BugInjection.Proofs.Common443.Census443Defs.iniAliceOut o2WsPure mkAliceOutPure
    ikASkClean ikBPkClean spkBPkClean pqpkBClean
  rw [tr4Clean_len]
private theorem rawSt0_tr4_eq : rawSt0 (tr4Clean 64 64) = stA2WsClean := by
  rw [stA2WsClean_eq_pure]
  unfold rawSt0 Symbolic.BugInjection.Proofs.Common443.Census443Defs.iniAliceStartState stA2WsPure mkStA0Pure
  rw [rawOut_tr4_eq, o2WsClean_eq_pure, tr4Clean_len]
private theorem stA1Clean_eq_encSt : stA1Clean 64 = encSt tr1Clean stA0Clean 64 := by
  unfold stA1Clean localEncState coins1Clean encSt; rw [tr1Clean_len]
private theorem stA2Clean_eq_encSt : stA2Clean 64 64 = encSt (tr2Clean 64) (stA1Clean 64) 64 := by
  unfold stA2Clean localEncState coins2Clean encSt; rw [tr2Clean_len]
private theorem m1Clean_eq_raw : m1Clean 64 = rawEncOut tr1Clean stA0Clean 64 := by
  unfold m1Clean localEncMsg coins1Clean salt1Clean rawEncOut rawEncMac rawEncWire
  dsimp only [rawEncWire]; rw [tr1Clean_len]
private theorem m2Clean_eq_raw : m2Clean 64 64 = rawEncOut (tr2Clean 64) (stA1Clean 64) 64 := by
  have hsp : spqrA1Clean 64 = (stA1Clean 64).spqr := rfl
  unfold m2Clean localEncMsg coins2Clean salt2Clean rawEncOut rawEncMac rawEncWire
  dsimp only [rawEncWire]; rw [hsp, tr2Clean_len]
theorem tr5WsClean_len : tr5WsClean.length = 64 := by
  have h := tr4Clean_len 64 64; simp only [tr5WsClean, localAliceStartTr, length_append_entry]; omega
theorem tr6WsClean_len : tr6WsClean.length = 71 := by
  have h := tr5WsClean_len; simp only [tr6WsClean, localEncTr, length_append_entry]; omega
private theorem stA2'WsClean_eq_encSt : stA2'WsClean = encSt tr5WsClean stA2WsClean 64 := by
  unfold stA2'WsClean localEncState encSt; rw [tr5WsClean_len]
private theorem m5WsClean_eq_raw : m5WsClean = rawEncOut tr5WsClean stA2WsClean 64 := by
  unfold m5WsClean localEncMsg salt5WsClean rawEncOut rawEncMac rawEncWire
  dsimp only [rawEncWire]; rw [tr5WsClean_len]

private theorem lift04 {E : Type} [DY.ExecTraceTypes.Has E] {i : Nat} {e : E}
    (h : ((setupTrace r0).at? i : Option E) = some e) :
    ((tr4Clean 64 64).at? i : Option E) = some e := by
  have hle : setupTrace r0 ≤ tr4Clean 64 64 := by
    unfold tr4Clean tr3Clean tr2Clean tr1Clean localEncTr localAliceStartTr; dsimp only
    repeat refine DY.Trace.le_trans _ _ _ ?_ (DY.Trace.append_le _ _)
    exact DY.Trace.le_refl _
  have hlt : i < (setupTrace r0).length := by
    by_contra hge; rw [Symbolic.Swarm.CREF.at?_ge_length _ (Nat.le_of_not_lt hge)] at h; cases h
  have hlt4 : i < (tr4Clean 64 64).length := by
    have := setupTrace_r0_len; have := tr4Clean_len 64 64; omega
  simp only [DY.Trace.at?, hlt, hlt4, ↓reduceDIte] at h ⊢
  rwa [← DY.Trace.at_le (setupTrace r0) (tr4Clean 64 64) i hlt hle]

private theorem tr4_setup_at :
    ((tr4Clean 64 64).at? 4 =
      some (Symbolic.Proofs.Tests.Shared.Composed.Runs.StP "alice" { kind := .identity, sk := ikASkClean })) ∧
    ((tr4Clean 64 64).at? 6 =
      some (Symbolic.Proofs.Tests.Shared.Composed.Runs.EvP
        (.IdentityRegistered "bob" ikBPkClean (DY.Signature.vk ikBSkClean) true))) ∧
    ((tr4Clean 64 64).at? 14 = some (Symbolic.Proofs.Tests.Shared.Composed.Runs.NetE spkBPkClean)) ∧
    ((tr4Clean 64 64).at? 15 = some (Symbolic.Proofs.Tests.Shared.Composed.Runs.NetE (setupPublic r0 5))) ∧
    ((tr4Clean 64 64).at? 20 = some (Symbolic.Proofs.Tests.Shared.Composed.Runs.NetE pqpkBClean)) ∧
    ((tr4Clean 64 64).at? 21 = some (Symbolic.Proofs.Tests.Shared.Composed.Runs.NetE (setupPublic r0 7))) := by
  have hl1 : setupTr1.length = 5 := by
    simp [setupTr1, Symbolic.Proofs.Tests.Shared.Composed.Runs.registerIdentityTr, DY.Trace.length_eq_1]
  have hl2 : setupTr2.length = 10 := by
    unfold setupTr2 Symbolic.Proofs.Tests.Shared.Composed.Runs.registerIdentityTr; simp [hl1]
  have hl3 : setupTr3.length = 16 := by
    unfold setupTr3 Symbolic.Proofs.Tests.Shared.Composed.Runs.genSignedPrekeyTr; simp [hl2]
  refine ⟨lift04 ?_, lift04 ?_, lift04 ?_, lift04 ?_, lift04 ?_, lift04 ?_⟩
  · rw [setupTrace_r0_eq]
    unfold setupTr0 Symbolic.Proofs.Tests.Shared.Composed.Runs.genPQPrekeyTr setupTr3
      Symbolic.Proofs.Tests.Shared.Composed.Runs.genSignedPrekeyTr setupTr2
      Symbolic.Proofs.Tests.Shared.Composed.Runs.registerIdentityTr; dsimp only
    repeat (rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [hl1, length_append_entry]; omega)])
    unfold setupTr1 Symbolic.Proofs.Tests.Shared.Composed.Runs.registerIdentityTr; dsimp only
    rw [DY.Trace.length_eq_1]
    exact at?_append_eq_of_eq _ _ (by simp only [DY.Trace.length_eq_1, length_append_entry])
  · rw [setupTrace_r0_eq]
    unfold setupTr0 Symbolic.Proofs.Tests.Shared.Composed.Runs.genPQPrekeyTr setupTr3
      Symbolic.Proofs.Tests.Shared.Composed.Runs.genSignedPrekeyTr; dsimp only
    repeat (rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [hl2, length_append_entry]; omega)])
    unfold setupTr2 Symbolic.Proofs.Tests.Shared.Composed.Runs.registerIdentityTr; dsimp only; rw [hl1]
    repeat (rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [hl1, length_append_entry]; omega)])
    exact at?_append_eq_of_eq _ _ (by simp only [hl1, length_append_entry])
  · rw [setupTrace_r0_eq]
    unfold setupTr0 Symbolic.Proofs.Tests.Shared.Composed.Runs.genPQPrekeyTr; dsimp only
    repeat (rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [hl3, length_append_entry]; omega)])
    unfold setupTr3 Symbolic.Proofs.Tests.Shared.Composed.Runs.genSignedPrekeyTr; dsimp only; rw [hl2]
    rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [hl2, length_append_entry]; omega)]
    exact at?_append_eq_of_eq _ _ (by simp only [hl2, length_append_entry])
  · rw [setupPublic_r0_5, setupTrace_r0_eq]
    unfold setupTr0 Symbolic.Proofs.Tests.Shared.Composed.Runs.genPQPrekeyTr; dsimp only
    repeat (rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [hl3, length_append_entry]; omega)])
    unfold setupTr3 Symbolic.Proofs.Tests.Shared.Composed.Runs.genSignedPrekeyTr; dsimp only; rw [hl2]
    exact at?_append_eq_of_eq _ _ (by simp only [hl2, length_append_entry])
  · rw [setupTrace_r0_eq]
    unfold setupTr0 Symbolic.Proofs.Tests.Shared.Composed.Runs.genPQPrekeyTr; dsimp only; rw [hl3]
    rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [hl3, length_append_entry]; omega)]
    exact at?_append_eq_of_eq _ _ (by simp only [hl3, length_append_entry])
  · rw [setupPublic_r0_7, setupTrace_r0_eq]
    unfold setupTr0 Symbolic.Proofs.Tests.Shared.Composed.Runs.genPQPrekeyTr; dsimp only; rw [hl3]
    exact at?_append_eq_of_eq _ _ (by simp only [hl3, length_append_entry])

theorem s4WsClean_runs :
    s4WsClean.ok (tr4Clean 64 64) = true ∧ s4WsClean.next (tr4Clean 64 64) = tr5WsClean := by
  obtain ⟨hat4, hat6, hat14, hat15, hat20, hat21⟩ := tr4_setup_at
  have hv_spk : DY.Signature.verify (DY.Signature.vk ikBSkClean)
      (DY.Libsignal.PQXDH.encodeEC spkBPkClean) (setupPublic r0 5) = true := by
    rw [setupPublic_r0_5]; exact DY.Signature.verify_sign _ _ _
  have hv_pq : DY.Signature.verify (DY.Signature.vk ikBSkClean)
      (DY.Libsignal.PQXDH.encodeKEM pqpkBClean) (setupPublic r0 7) = true := by
    rw [setupPublic_r0_7]; exact DY.Signature.verify_sign _ _ _
  have hlow : DY.X25519.x25519LowOrder spkBPkClean = false := by
    change DY.X25519.x25519LowOrder (DY.DiffieHellman.dhPk spkBSkClean) = false
    have hv_var : (DY.DiffieHellman.dhPk spkBSkClean).view? DY.X25519.Variant.SubF = none :=
      DY.BytesView.view?_pack_eq_none DY.X25519.Variant.SubF ({ sk := spkBSkClean } : DY.DiffieHellman.DhPk.SubF _)
    have hv_lit : (DY.DiffieHellman.dhPk spkBSkClean).view? DY.Literal.Literal.SubF = none :=
      DY.BytesView.view?_pack_eq_none DY.Literal.Literal.SubF ({ sk := spkBSkClean } : DY.DiffieHellman.DhPk.SubF _)
    unfold DY.X25519.x25519LowOrder DY.X25519.normalizeX25519Key
    dsimp only [DY.Literal.bytesToLiteral, DY.Literal.CanMkLiteral.bytesToLiteral]
    rw [hv_var, hv_lit]
  have hrun := Symbolic.Proofs.Tests.Shared.Composed.Runs.Runs.aliceStart
    (h := (⟨14, 15, 20, 21, none⟩ : DY.Libsignal.PQXDH.BundleHandles))
    hat4 hat6 hat14 hat15 hat20 hat21 hv_spk hv_pq rfl hlow
  have hok_eq := Symbolic.Proofs.Swarm.UA.XlateSteps.stepIn_ok
    DY.Libsignal.Composed.aliceStart.reachability
    ("alice", "bob", 4, 6, (⟨14, 15, 20, 21, none⟩ : DY.Libsignal.PQXDH.BundleHandles))
    (tr4Clean 64 64)
  have hnext_eq := Symbolic.Proofs.Swarm.UA.XlateSteps.stepIn_next
    DY.Libsignal.Composed.aliceStart.reachability
    ("alice", "bob", 4, 6, (⟨14, 15, 20, 21, none⟩ : DY.Libsignal.PQXDH.BundleHandles))
    (tr4Clean 64 64)
  exact ⟨hok_eq.trans (show ((DY.Libsignal.Composed.aliceStart "alice" "bob" 4 6 ⟨14, 15, 20, 21, none⟩).run
      (tr4Clean 64 64)).1.isSome = true by rw [hrun.1]; rfl), hnext_eq.trans hrun.2⟩

theorem s5WsClean_runs :
    s5WsClean.ok tr5WsClean = true ∧ s5WsClean.next tr5WsClean = tr6WsClean := by
  have hst : (tr5WsClean.at? 63 : Option Symbolic.Swarm.COMPOSED.CompTrace.TRStEntry) =
      some (Symbolic.Swarm.COMPOSED.CompTrace.TRStE "alice" stA2WsClean) := by
    unfold tr5WsClean localAliceStartTr stA2WsClean
    exact at?_append_eq_of_eq _ _ (by simp [tr4Clean_len])
  simpa [s5WsClean, tr6WsClean, salt5WsClean, tr5WsClean_len] using
    messageEncrypt_clean_runs (cl := 64) (pqIdx := 66) hst (by decide) (by rw [tr5WsClean_len])

theorem runTrace_ss6WsClean {r : ProtocolSetup} (hp : FitsPins r) :
    runTrace r ss6WsClean = tr6WsClean := by
  unfold runTrace ss6WsClean; rw [setupTrace_eq_of_fits hp]; dsimp only [runSteps]
  rw [s0Clean_runs.2, (s1Clean_runs 64).2, (s2Clean_runs 64 64).2, (s3Clean_runs 64 64).2,
      s4WsClean_runs.2, s5WsClean_runs.2]

theorem honestSaltsOf_ss6WsClean {r : ProtocolSetup} (hp : FitsPins r) :
    honestSaltsOf r ss6WsClean = [DY.Spqr.zeroKey, salt1Clean 64, salt2Clean 64 64, salt5WsClean] := by
  have hpub : ∀ {tr : ExecTrace} {stIdx pqIdx : Nat} {st : TRState} {salt : DY.Bytes},
      pqIdx = tr.length + 2 →
      (DY.Spqr.spqrSend st.spqr (randTerm (tr.length + 1) 64)).2.1 = salt →
      (Step.messageEncrypt "alice" stIdx 64 pqIdx).next tr = localEncTr tr "alice" stIdx 64 st salt →
      (Step.messageEncrypt "alice" stIdx 64 pqIdx).publishedSpqrKey? tr = some salt := by
    intro tr stIdx pqIdx st salt hpq hsalt hnext
    unfold Step.publishedSpqrKey?; dsimp only
    have hne : pqIdx ≠ DY.Libsignal.Composed.Refinement.encryptAbortAfterSpqrIdx tr := by
      unfold DY.Libsignal.Composed.Refinement.encryptAbortAfterSpqrIdx; omega
    have hidx : DY.Libsignal.Composed.Refinement.encryptOwnSpqrKeyIdx tr = pqIdx := by
      unfold DY.Libsignal.Composed.Refinement.encryptOwnSpqrKeyIdx; omega
    rw [ite_eq_right_iff.mpr (fun h => absurd h hne), hidx]
    change ((Step.messageEncrypt "alice" stIdx 64 pqIdx).next tr).getMessageSentAt pqIdx = some salt
    rw [hnext, DY.Trace.getMessageSentAt_eq_1]; unfold localEncTr; dsimp only
    repeat (rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [length_append_entry]; omega)])
    rw [at?_append_eq_of_eq _ _ (by simp only [length_append_entry]; omega)]
    exact congrArg some hsalt
  unfold honestSaltsOf ss6WsClean; rw [setupTrace_eq_of_fits hp]
  rw [honestKeysOf.eq_2, honestKeysOf.eq_2, honestKeysOf.eq_2, honestKeysOf.eq_2,
      honestKeysOf.eq_2, honestKeysOf.eq_2, honestKeysOf.eq_1]
  rw [s0Clean_runs.2, (s1Clean_runs 64).2, (s2Clean_runs 64 64).2, (s3Clean_runs 64 64).2, s4WsClean_runs.2]
  have hp1 : (s1Clean 64).publishedSpqrKey? tr1Clean = some (salt1Clean 64) :=
    hpub (tr := tr1Clean) (st := stA0Clean) (salt := salt1Clean 64)
      (by rw [tr1Clean_len]) (by unfold salt1Clean coins1Clean; rw [tr1Clean_len]) (s1Clean_runs 64).2
  have hp2 : (s2Clean 64).publishedSpqrKey? (tr2Clean 64) = some (salt2Clean 64 64) :=
    hpub (tr := tr2Clean 64) (st := stA1Clean 64) (salt := salt2Clean 64 64)
      (by rw [tr2Clean_len]) (by unfold salt2Clean coins2Clean spqrA1Clean; rw [tr2Clean_len]; rfl) (s2Clean_runs 64 64).2
  have hp5 : s5WsClean.publishedSpqrKey? tr5WsClean = some salt5WsClean :=
    hpub (tr := tr5WsClean) (st := stA2WsClean) (salt := salt5WsClean)
      (by rw [tr5WsClean_len]) (by unfold salt5WsClean; rw [tr5WsClean_len]) s5WsClean_runs.2
  simp [show s0Clean.publishedSpqrKey? (setupTrace r0) = none from rfl,
        show s3Clean.publishedSpqrKey? (tr3Clean 64 64) = none from rfl,
        show s4WsClean.publishedSpqrKey? (tr4Clean 64 64) = none from rfl,
        hp1, hp2, hp5]

theorem storedSecrets_tr6WsClean_eq : storedSecrets tr6WsClean = setupSecrets4 := by
  have hnone : ∀ {E : Type} [DY.ExecTraceTypes.Has E] (tr : ExecTrace) (e : E),
      (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
        Option (DY.PersistentGlobalState.State.ExecEntryT (DY.PersistentLocalState.LocalState PQXDHState))) = none →
      storedSecrets (tr.append e) = storedSecrets tr := fun tr e h => by
    unfold storedSecrets; rw [filterMap_range_pqSt_append]; simp [h]
  unfold tr6WsClean tr5WsClean localEncTr localAliceStartTr; dsimp only
  repeat rw [hnone _ _ rfl]
  rw [storedSecrets_tr4Clean_eq, storedSecrets_tr3Clean_eq]; rfl

theorem storedStates_tr6WsClean_eq :
    storedStates r0 tr6WsClean =
      [⟨"alice", stA0Clean⟩, ⟨"alice", stA1Clean 64⟩, ⟨"alice", stA2Clean 64 64⟩,
       ⟨"bob", stB3Clean 64 64⟩, ⟨"alice", stA2WsClean⟩, ⟨"alice", stA2'WsClean⟩] := by
  have hnone : ∀ {E : Type} [DY.ExecTraceTypes.Has E] (tr : ExecTrace) (e : E),
      (setupTrace r0).length ≤ tr.length →
      (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
          Option Symbolic.Swarm.COMPOSED.CompTrace.TRStEntry) = none →
      storedStates r0 (tr.append e) = storedStates r0 tr := fun tr e h hp => by
    unfold storedStates; rw [filterMap_newIndices_trSt_append (setupTrace r0) tr e h, hp]; simp
  have hsome : ∀ (tr : ExecTrace) (p : String) (st : TRState),
      (setupTrace r0).length ≤ tr.length →
      storedStates r0 (tr.append (Symbolic.Swarm.COMPOSED.CompTrace.TRStE p st)) =
        storedStates r0 tr ++ [⟨p, st⟩] := fun tr p st h => by
    unfold storedStates; rw [filterMap_newIndices_trSt_append (setupTrace r0) tr _ h]; rfl
  have hlen0 := setupTrace_r0_len; have hlen4 := tr4Clean_len 64 64; have hlen5 := tr5WsClean_len
  unfold tr6WsClean localEncTr; dsimp only
  repeat (first
    | rw [hsome _ _ _ (by simp (config := { failIfUnchanged := false }) only [length_append_entry, hlen0, hlen5]; omega)]
    | rw [hnone _ _ (by simp (config := { failIfUnchanged := false }) only [length_append_entry, hlen0, hlen5]; omega) rfl])
  unfold tr5WsClean localAliceStartTr; dsimp only
  repeat (first
    | rw [hsome _ _ _ (by simp (config := { failIfUnchanged := false }) only [length_append_entry, hlen0, hlen4]; omega)]
    | rw [hnone _ _ (by simp (config := { failIfUnchanged := false }) only [length_append_entry, hlen0, hlen4]; omega) rfl])
  rw [storedStates_tr4Clean_eq]
  simp only [List.nil_append, List.cons_append, length_append_entry, hlen4]; rfl

private theorem pqSt_append_ne_ws {E : Type} [DY.ExecTraceTypes.Has E]
    (tr : ExecTrace) (e : E) (i : Nat)
    (hprev : (tr.at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState PQXDHState))) = none)
    (hnone : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState PQXDHState))) = none) :
    ((tr.append e).at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState PQXDHState))) = none := by
  by_cases hlt : i < tr.length
  · rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt tr e hlt]; exact hprev
  · by_cases heq : i = tr.length
    · rw [at?_append_eq_of_eq tr e heq]; exact hnone
    · exact Symbolic.Swarm.CREF.at?_ge_length (tr.append e) (by rw [length_append_entry]; omega)

theorem noPostPqSt_tr6WsClean (i : Nat) (hi : 22 ≤ i) :
    tr6WsClean.getLocalStateAt PQXDHState i = none := by
  have h4 : ((tr4Clean 64 64).at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState PQXDHState))) = none := by
    have h := noPostPqSt_tr4Clean i hi; unfold DY.ExecTrace.getLocalStateAt at h
    cases hq : ((tr4Clean 64 64).at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState PQXDHState))) with
    | none => rfl | some _ => rw [hq] at h; cases h
  have h6 : (tr6WsClean.at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
      (DY.PersistentLocalState.LocalState PQXDHState))) = none := by
    unfold tr6WsClean tr5WsClean localEncTr localAliceStartTr; dsimp only
    repeat (first | exact h4 | refine pqSt_append_ne_ws _ _ i ?_ rfl)
  unfold DY.ExecTrace.getLocalStateAt; rw [h6]; rfl

theorem stepView_s4WsClean_eq :
    stepView s4WsClean (tr4Clean 64 64) (runWrapped wsEv4) =
      { kind := .recv,
        terms := [spkBPkClean, setupPublic r0 5, pqpkBClean, setupPublic r0 7],
        layout := .bundle, anchor := none } ::
      rngEntry (randTerm 55 32) ::
      (kyberCoinEntries (randTerm 56 32) ++
        [{ rngEntry (randTerm 57 32) with anchor := some 60 }]) := by
  unfold stepView; simp only [s4WsClean_runs.1, ↓reduceIte, s4WsClean_runs.2]
  dsimp only [s4WsClean, s0Clean]; unfold tr5WsClean
  rw [exposures_localAliceStartTr, List.append_nil, aliceVis_localAliceStartTr, tr4Clean_len]
  obtain ⟨_, _, h14, h15, h20, h21⟩ := tr4_setup_at
  have hrec : received (tr4Clean 64 64) [14, 15, 20, 21] =
      [spkBPkClean, setupPublic r0 5, pqpkBClean, setupPublic r0 7] := by
    simp [received, DY.Trace.getMessageSentAt_eq_1, h14, h15, h20, h21]
  exact congrArg (· :: _) (show (⟨.recv, received (tr4Clean 64 64) [14, 15, 20, 21], .bundle, none⟩ : VisEntry) = _ by rw [hrec])

private theorem sessionInfo_stA0_ne_stA2Ws :
    stA0Clean.sessionInfo "alice" ≠ stA2WsClean.sessionInfo "alice" := by
  intro heq
  have hsid : stA0Clean.sid = stA2WsClean.sid := congrArg DY.Libsignal.TripleRatchet.SessionInfo.sid heq
  rw [stA0_eq_pure, stA2WsClean_eq_pure] at hsid
  have h1 := congrArg (fun b : DY.Bytes => b.view? DY.Concat.Concat.SubF) hsid
  dsimp only [stA0Pure, stA2WsPure, mkStA0Pure] at h1
  rw [show (DY.Concat.concat (DY.DiffieHellman.dhPk (randTerm 24 32)) o1Pure.keys.rk).view? DY.Concat.Concat.SubF =
        some ⟨DY.DiffieHellman.dhPk (randTerm 24 32), o1Pure.keys.rk⟩ from DY.BytesView.view_pack _,
      show (DY.Concat.concat (DY.DiffieHellman.dhPk (randTerm 57 32)) o2WsPure.keys.rk).view? DY.Concat.Concat.SubF =
        some ⟨DY.DiffieHellman.dhPk (randTerm 57 32), o2WsPure.keys.rk⟩ from DY.BytesView.view_pack _] at h1
  have h3 := congrArg (fun b : DY.Bytes => b.view? DY.DiffieHellman.DhPk.SubF)
    (congrArg DY.Concat.Concat.SubF.lhs (Option.some.inj h1))
  rw [show (DY.DiffieHellman.dhPk (randTerm 24 32)).view? DY.DiffieHellman.DhPk.SubF =
        some ⟨randTerm 24 32⟩ from DY.BytesView.view_pack _,
      show (DY.DiffieHellman.dhPk (randTerm 57 32)).view? DY.DiffieHellman.DhPk.SubF =
        some ⟨randTerm 57 32⟩ from DY.BytesView.view_pack _] at h3
  have h4 := Symbolic.Swarm.CREF.Stage1Kyber.randTerm_inj (congrArg DY.DiffieHellman.DhPk.SubF.sk (Option.some.inj h3))
  omega

private theorem sessionInfo_stB3_ne_stA2Ws :
    (stB3Clean 64 64).sessionInfo "bob" ≠ stA2WsClean.sessionInfo "alice" :=
  fun heq => absurd (congrArg DY.Libsignal.TripleRatchet.SessionInfo.me heq) (by decide)

private theorem at?_append_pred {E : Type} [DY.ExecTraceTypes.Has E] (P : E → Prop)
    (tr : ExecTrace) (e : E) (j : Nat)
    (hproj : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) : Option E) = some e)
    (hprev : ∀ x, (tr.at? j : Option E) = some x → P x) (hcur : P e) :
    ∀ x, ((tr.append e).at? j : Option E) = some x → P x := fun x hx => by
  by_cases hlt : j < tr.length
  · rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ hlt] at hx; exact hprev x hx
  · by_cases heq : j = tr.length
    · rw [at?_append_eq_of_eq _ _ heq, hproj] at hx; exact Option.some.inj hx ▸ hcur
    · rw [Symbolic.Swarm.CREF.at?_ge_length _ (by rw [length_append_entry]; omega)] at hx; cases hx

private theorem pendingPreKey_tr5WsClean :
    pendingPreKey tr5WsClean 63 = some (o2WsClean.ek, o2WsClean.ct) := by
  have hlen4 := tr4Clean_len 64 64
  have hat63 : tr5WsClean.getLocalStateAt TRState 63 = some ⟨"alice", stA2WsClean⟩ := by
    unfold DY.ExecTrace.getLocalStateAt tr5WsClean localAliceStartTr stA2WsClean
    rw [at?_append_eq_of_eq _ _ (by simp only [hlen4, length_append_entry])]; rfl
  have hdecF : sessionHasDecrypted tr5WsClean (stA2WsClean.sessionInfo "alice") 63 = false := by
    unfold sessionHasDecrypted; rw [List.any_eq_false]; intro j _
    simp only [DY.Trace.getEventAt_eq_1]
    let P : Symbolic.Swarm.COMPOSED.CompTrace.TREntry → Prop := fun e =>
      match e.1 with | .MessageKey s .receiver _ _ _ _ _ => (s == stA2WsClean.sessionInfo "alice") = false | _ => True
    have h5 : ∀ x, (tr5WsClean.at? j : Option Symbolic.Swarm.COMPOSED.CompTrace.TREntry) = some x → P x := by
      unfold tr5WsClean tr4Clean tr3Clean tr2Clean tr1Clean localAliceStartTr localEncTr; dsimp only
      repeat (first
        | rw [at?_append_other_eq (E' := Symbolic.Swarm.COMPOSED.CompTrace.TREntry) _ _ rfl]
        | refine at?_append_pred P _ _ j rfl ?_ trivial
        | refine at?_append_pred P _ _ j rfl ?_ (beq_eq_false_iff_ne.mpr sessionInfo_stB3_ne_stA2Ws))
      rw [setupTrace_r0_eq]; unfold setupTr0 Symbolic.Proofs.Tests.Shared.Composed.Runs.genPQPrekeyTr
        setupTr3 Symbolic.Proofs.Tests.Shared.Composed.Runs.genSignedPrekeyTr setupTr2 setupTr1
        Symbolic.Proofs.Tests.Shared.Composed.Runs.registerIdentityTr
      repeat rw [at?_append_other_eq (E' := Symbolic.Swarm.COMPOSED.CompTrace.TREntry) _ _ rfl]
      intro x hx; rw [Symbolic.Swarm.CREF.at?_ge_length DY.Trace.nil (by simp [DY.Trace.length_eq_1])] at hx; cases hx
    cases hat : (tr5WsClean.at? j : Option Symbolic.Swarm.COMPOSED.CompTrace.TREntry) with
    | none => simp
    | some e =>
      have hp := h5 e hat; rcases e with ⟨ev⟩
      cases ev with
      | MessageKey s dir _ _ _ _ _ => cases dir with | sender => simp | receiver => simpa [P] using hp
      | _ => simp
  have hpq60 : tr5WsClean.getEventAt DY.Libsignal.PQXDH.PQXDHEvent 60 =
      some (.AliceDone "alice" "bob" o2WsClean.ikA o2WsClean.ikB o2WsClean.spk
        o2WsClean.pqpk o2WsClean.opk o2WsClean.ek o2WsClean.ct o2WsClean.keys) := by
    have hp := (getEventAt_pq_localAliceStartTr (tr4Clean 64 64) "alice" "bob" o2WsClean).2.2.2.2.2.1
    rwa [hlen4] at hp
  have hce_at : ∀ i < 64,
      (match tr5WsClean.getEventAt DY.Libsignal.Composed.ComposedEvent i with
       | some (.HandshakeSession s d) =>
         if s = stA2WsClean.sessionInfo "alice" then tr5WsClean.getEventAt DY.Libsignal.PQXDH.PQXDHEvent d else none
       | none => none) =
      if i = 62 then
        some (.AliceDone "alice" "bob" o2WsClean.ikA o2WsClean.ikB o2WsClean.spk
          o2WsClean.pqpk o2WsClean.opk o2WsClean.ek o2WsClean.ct o2WsClean.keys)
      else none := by
    intro i hi
    let Q : Symbolic.Swarm.COMPOSED.CompTrace.CEntry → Prop := fun e =>
      match e.1 with | .HandshakeSession info _ => info ≠ stA2WsClean.sessionInfo "alice"
    have hce_tr4 : ∀ x, ((tr4Clean 64 64).at? i : Option Symbolic.Swarm.COMPOSED.CompTrace.CEntry) = some x → Q x := by
      unfold tr4Clean tr3Clean tr2Clean tr1Clean localEncTr localAliceStartTr; dsimp only
      repeat (first
        | rw [at?_append_other_eq (E' := Symbolic.Swarm.COMPOSED.CompTrace.CEntry) _ _ rfl]
        | refine at?_append_pred Q _ _ i rfl ?_ sessionInfo_stB3_ne_stA2Ws
        | refine at?_append_pred Q _ _ i rfl ?_ sessionInfo_stA0_ne_stA2Ws)
      rw [setupTrace_r0_eq]; unfold setupTr0 Symbolic.Proofs.Tests.Shared.Composed.Runs.genPQPrekeyTr
        setupTr3 Symbolic.Proofs.Tests.Shared.Composed.Runs.genSignedPrekeyTr setupTr2 setupTr1
        Symbolic.Proofs.Tests.Shared.Composed.Runs.registerIdentityTr
      repeat rw [at?_append_other_eq (E' := Symbolic.Swarm.COMPOSED.CompTrace.CEntry) _ _ rfl]
      intro x hx; rw [Symbolic.Swarm.CREF.at?_ge_length DY.Trace.nil (by simp [DY.Trace.length_eq_1])] at hx; cases hx
    by_cases h62 : i = 62
    · subst h62; simp only [↓reduceIte]
      have hat62 : (tr5WsClean.at? 62 : Option Symbolic.Swarm.COMPOSED.CompTrace.CEntry) =
          some (Symbolic.Swarm.COMPOSED.CompTrace.CEvE (.HandshakeSession (stA2WsClean.sessionInfo "alice") 60)) := by
        unfold tr5WsClean localAliceStartTr stA2WsClean
        rw [at?_append_other_eq _ _ rfl, at?_append_eq_of_eq _ _ (by simp only [hlen4, length_append_entry]), hlen4]; rfl
      rw [DY.Trace.getEventAt_eq_1, hat62]; simp only [↓reduceIte]; exact hpq60
    · simp only [h62, ↓reduceIte]
      have hat_eq : (tr5WsClean.at? i : Option Symbolic.Swarm.COMPOSED.CompTrace.CEntry) =
          ((tr4Clean 64 64).at? i : Option Symbolic.Swarm.COMPOSED.CompTrace.CEntry) := by
        unfold tr5WsClean localAliceStartTr; rw [at?_append_other_eq _ _ rfl]
        by_cases h63 : i = 63
        · subst h63; rw [Symbolic.Swarm.CREF.at?_ge_length _ (by simp only [hlen4, length_append_entry]; omega),
            Symbolic.Swarm.CREF.at?_ge_length _ (by omega)]
        · rw [Symbolic.Swarm.COMPOSED.CompTrace.at?_append_of_lt _ _ (by simp only [hlen4, length_append_entry]; omega)]
          repeat rw [at?_append_other_eq _ _ rfl]
      rw [DY.Trace.getEventAt_eq_1, hat_eq]
      cases hq : ((tr4Clean 64 64).at? i : Option Symbolic.Swarm.COMPOSED.CompTrace.CEntry) with
      | none => rfl | some e => have hp := hce_tr4 e hq; rcases e with ⟨⟨info, _⟩⟩; simp [Q] at hp; simp [hp]
  unfold pendingPreKey; rw [hat63]; dsimp only; rw [hdecF]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hsh : sessionHandshakeEvents tr5WsClean (stA2WsClean.sessionInfo "alice") =
      [.AliceDone "alice" "bob" o2WsClean.ikA o2WsClean.ikB o2WsClean.spk
        o2WsClean.pqpk o2WsClean.opk o2WsClean.ek o2WsClean.ct o2WsClean.keys] := by
    unfold sessionHandshakeEvents; rw [tr5WsClean_len]
    refine (List.filterMap_congr (g := fun i => if i = 62 then
        some (.AliceDone "alice" "bob" o2WsClean.ikA o2WsClean.ikB o2WsClean.spk
          o2WsClean.pqpk o2WsClean.opk o2WsClean.ek o2WsClean.ct o2WsClean.keys)
      else none) fun i hi => ?_).trans rfl
    have h := hce_at i (List.mem_range.mp hi)
    cases hce : tr5WsClean.getEventAt DY.Libsignal.Composed.ComposedEvent i with
    | none => rwa [hce] at h
    | some e => rw [hce] at h; rcases e with ⟨s, d⟩
                by_cases hs : s = stA2WsClean.sessionInfo "alice" <;> simp only [hs, ↓reduceIte] at h ⊢ <;> exact h
  rw [hsh]; rfl

theorem stepView_s5WsClean_eq :
    stepView s5WsClean tr5WsClean (runWrapped wsEv5) =
      (⟨.pt, [randTerm 64 32], .single, none⟩ : VisEntry) ::
      ([rngEntry (randTerm 65 64)] ++
        [⟨.send, [o2WsClean.ek, o2WsClean.ct, m5WsClean], .preKeySend, none⟩]) := by
  unfold stepView; simp only [s5WsClean_runs.1, ↓reduceIte, s5WsClean_runs.2]
  dsimp only [s5WsClean]; unfold tr6WsClean
  have hrw : runWrapped wsEv5 = true := by
    unfold runWrapped wsEv5 Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev5
    rw [sendAt80_eq_fast]; decide +kernel
  rw [exposures_localEncTr, List.append_nil, newRandoms_localEncTr, tr5WsClean_len, hrw]
  unfold encDraws encSendEntry; rw [lastSent_localEncTr, tr5WsClean_len, pendingPreKey_tr5WsClean]; rfl

theorem sendTerms_vis6WsClean :
    (vis6WsClean.filter (·.kind == .send)).flatMap (·.terms) =
      [oClean.ek, oClean.ct, m1Clean 64, oClean.ek, oClean.ct, m2Clean 64 64,
       o2WsClean.ek, o2WsClean.ct, m5WsClean] := by
  have hfk : ∀ t, (kyberCoinEntries t).filter (·.kind == .send) = [] := fun t => by
    unfold kyberCoinEntries; rw [List.filter_map]; simp [Function.comp_def]
  unfold vis6WsClean vis4Clean vis3Clean
  rw [stepView_s0Clean_eq, stepView_s1Clean_eq, stepView_s2Clean_eq, stepView_s3Clean_eq,
      stepView_s4WsClean_eq, stepView_s5WsClean_eq]; simp [hfk, rngEntry]

theorem plaintextTerms_vis6WsClean :
    plaintextTerms vis6WsClean = [randTerm 31 32, randTerm 38 32, randTerm 64 32] := by
  have hfk : ∀ t, (kyberCoinEntries t).filter (·.kind == .pt) = [] := fun t => by
    unfold kyberCoinEntries; rw [List.filter_map]; simp [Function.comp_def]
  unfold plaintextTerms vis6WsClean vis4Clean vis3Clean
  rw [stepView_s0Clean_eq, stepView_s1Clean_eq, stepView_s2Clean_eq, stepView_s3Clean_eq,
      stepView_s4WsClean_eq, stepView_s5WsClean_eq]; simp [hfk, rngEntry]

private theorem isCurrentSnapshot_tr5WsClean :
    DY.Libsignal.TripleRatchet.isCurrentSnapshot tr5WsClean 63 = true := by
  rw [DY.Libsignal.TripleRatchet.isCurrentSnapshot_eq_at?]
  have hst : (tr5WsClean.at? 63 : Option Symbolic.Swarm.COMPOSED.CompTrace.TRStEntry) =
      some (Symbolic.Swarm.COMPOSED.CompTrace.TRStE "alice" stA2WsClean) := by
    unfold tr5WsClean localAliceStartTr stA2WsClean
    exact at?_append_eq_of_eq _ _ (by simp [tr4Clean_len])
  rw [hst, tr5WsClean_len]; rfl

theorem stepsWF_ss6WsClean {r : ProtocolSetup} (hp : FitsPins r) : StepsWF ss6WsClean (setupTrace r) := by
  rw [setupTrace_eq_of_fits hp]; unfold ss6WsClean
  refine ⟨Symbolic.Proofs.Swarm.UA.BI.Step.stepIn_preCond_of DY.Libsignal.Composed.aliceStart.reachability
    ("alice", "bob", 4, 6, ⟨14, 15, 20, 21, none⟩) (setupTrace r0) trivial, trivial, ?_⟩
  rw [s0Clean_runs.2]
  refine ⟨Symbolic.Proofs.Swarm.UA.BI.Step.stepIn_preCond_of DY.Libsignal.TripleRatchet.messageEncrypt.reachability
    ("alice", 30, 64, 33) tr1Clean isCurrentSnapshot_tr1Clean, localOk_s1Clean (Or.inr (Or.inr rfl)), ?_⟩
  rw [(s1Clean_runs 64).2]
  refine ⟨Symbolic.Proofs.Swarm.UA.BI.Step.stepIn_preCond_of DY.Libsignal.TripleRatchet.messageEncrypt.reachability
    ("alice", 36, 64, 40) (tr2Clean 64) (isCurrentSnapshot_tr2Clean 64), localOk_s2Clean 64 (Or.inr (Or.inr rfl)), ?_⟩
  rw [(s2Clean_runs 64 64).2]
  refine ⟨Symbolic.Proofs.Swarm.UA.BI.Step.stepIn_preCond_of DY.Libsignal.Composed.bobStart.reachability
    ("bob", "alice", ⟨9, 13, 19, none⟩, 1, ⟨25, 26, 44⟩, 40, (1 : UInt32)) (tr3Clean 64 64) trivial, trivial, ?_⟩
  rw [(s3Clean_runs 64 64).2]
  refine ⟨Symbolic.Proofs.Swarm.UA.BI.Step.stepIn_preCond_of DY.Libsignal.Composed.aliceStart.reachability
    ("alice", "bob", 4, 6, ⟨14, 15, 20, 21, none⟩) (tr4Clean 64 64) trivial, trivial, ?_⟩
  rw [s4WsClean_runs.2]
  exact ⟨Symbolic.Proofs.Swarm.UA.BI.Step.stepIn_preCond_of DY.Libsignal.TripleRatchet.messageEncrypt.reachability
    ("alice", 63, 64, 66) tr5WsClean isCurrentSnapshot_tr5WsClean,
    ⟨Or.inr (Or.inr rfl), Or.inl (by unfold DY.Libsignal.Composed.Refinement.encryptOwnSpqrKeyIdx; rw [tr5WsClean_len])⟩,
    trivial⟩

theorem stepsStateFaithful_ss6WsClean (r : ProtocolSetup) : StepsStateFaithful r ss6WsClean := by
  intro i j si sj p k b hij hsi hsj hl1 _ hl2
  have hj_lt : j < 6 := by
    by_contra hge; rw [List.getElem?_eq_none (by simp [ss6WsClean]; omega)] at hsj; cases hsj
  have hi_c : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases hi_c with rfl | rfl | rfl | rfl | rfl
  · simp [ss6WsClean, s0Clean, Step.stateLoad?] at hsi hl1; subst hsi; cases hl1
  · have hj_c : j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases hj_c with rfl | rfl | rfl | rfl <;>
      (simp only [ss6WsClean, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hsi hsj
       subst hsi hsj; simp [s1Clean, s2Clean, s3Clean, s4WsClean, s0Clean, s5WsClean, Step.stateLoad?] at hl1 hl2; try omega)
  · have hj_c : j = 3 ∨ j = 4 ∨ j = 5 := by omega
    rcases hj_c with rfl | rfl | rfl <;>
      (simp only [ss6WsClean, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hsi hsj
       subst hsi hsj; simp [s2Clean, s3Clean, s4WsClean, s0Clean, s5WsClean, Step.stateLoad?] at hl1 hl2; try omega)
  · simp only [ss6WsClean, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hsi
    subst hsi; simp [s3Clean, Step.stateLoad?] at hl1
  · simp only [ss6WsClean, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at hsi
    subst hsi; simp [s4WsClean, s0Clean, Step.stateLoad?] at hl1

theorem ghostWF_gClean6_vis6WsClean (g : Ghost) : GhostWF (gClean6 g) vis6WsClean := by
  have hwf4 := ghostWF_gClean_vis4Clean g (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl))
  refine ⟨?_, fun _ => Or.inr cleanAddrBs_eq_serializeAddresses, ?_⟩
  · intro v hv hkind ts n hne hmem
    unfold vis6WsClean at hv
    rcases List.mem_append.mp hv with hv04 | hv5
    · rcases List.mem_append.mp hv04 with hv03 | hv4
      · have hlt55 : ts < 55 := by
          unfold vis4Clean vis3Clean at hv03
          rw [stepView_s0Clean_eq, stepView_s1Clean_eq, stepView_s2Clean_eq, stepView_s3Clean_eq] at hv03
          simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, kyberCoinEntries,
            List.mem_map, rngEntry] at hv03
          rcases hv03 with (((rfl | rfl | ⟨_, _, rfl⟩ | rfl) | (rfl | ⟨_, hfm, rfl⟩ | rfl)) |
              (rfl | ⟨_, hfm, rfl⟩ | rfl)) | (rfl | rfl | rfl)
          all_goals first
            | (cases hkind; done)
            | (obtain ⟨rfl, _⟩ := Symbolic.Swarm.CREF.Stage1Kyber.randTerm_inj (List.mem_singleton.mp hmem); omega)
            | (have hpeq := List.mem_singleton.mp (List.mem_filter.mp hfm).1; subst hpeq
               obtain ⟨rfl, _⟩ := Symbolic.Swarm.CREF.Stage1Kyber.randTerm_inj (List.mem_singleton.mp hmem); omega)
        rw [gClean6_σ_lt55 g hlt55]; exact hwf4.1 v hv03 hkind ts n hne hmem
      · rw [stepView_s4WsClean_eq] at hv4
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, kyberCoinEntries, List.mem_map] at hv4
        rcases hv4 with rfl | rfl | ⟨_, _, rfl⟩ | rfl
        · cases hkind
        · obtain ⟨rfl, rfl⟩ := Symbolic.Swarm.CREF.Stage1Kyber.randTerm_inj (List.mem_singleton.mp hmem)
          rw [gClean6_55]; decide +kernel
        · obtain ⟨rfl, rfl⟩ := Symbolic.Swarm.CREF.Stage1Kyber.randTerm_inj (List.mem_singleton.mp hmem)
          rw [gClean6_56]; decide +kernel
        · obtain ⟨rfl, rfl⟩ := Symbolic.Swarm.CREF.Stage1Kyber.randTerm_inj (List.mem_singleton.mp hmem)
          rw [gClean6_57]; decide +kernel
    · rw [stepView_s5WsClean_eq] at hv5
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv5
      rcases hv5 with rfl | rfl | rfl
      · cases hkind
      · obtain ⟨rfl, rfl⟩ := Symbolic.Swarm.CREF.Stage1Kyber.randTerm_inj (List.mem_singleton.mp hmem)
        rw [gClean6_65]; decide +kernel
      · cases hkind
  · intro v hv hkind
    unfold vis6WsClean at hv
    rcases List.mem_append.mp hv with hv04 | hv5
    · rcases List.mem_append.mp hv04 with hv03 | hv4
      · exact hwf4.2.2 v hv03 hkind
      · rw [stepView_s4WsClean_eq] at hv4
        simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false, kyberCoinEntries, List.mem_map] at hv4
        rcases hv4 with rfl | rfl | ⟨_, _, rfl⟩ | rfl <;> cases hkind
    · rw [stepView_s5WsClean_eq] at hv5
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hv5
      rcases hv5 with rfl | rfl | rfl
      · cases hkind
      · cases hkind
      · exact ⟨fun _ _ _ _ _ _ _ => cleanAddrBs_eq_serializeAddresses, fun h => nomatch h⟩

/-! ## 4. Real-Primitive `S1Covers` + `S2Covers` Bundle for `gClean6 g` -/

private theorem ws_s1s2_raw_pins {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    (hf : CliSetupMatchesRealPinned setup (interp, realCliHooks) r)
    (hSpqr : RealSpqrSemantics S)
    (hsetup : GhostAndSemMatchSetup interp r S g) :
    S1Covers interp S (gClean6 g) (plaintextTerms vis6WsClean ++ [])
      (bscShapeFn interp S (gClean6 g) (setupTrace r0) tr1Clean (tr2Clean 64)
        (tr3Clean 64 64) (tr4Clean 64 64) tr5WsClean 64 64 64)
      (setupTrace r0) tr1Clean (tr2Clean 64) 64 64 innerWire81Fast ∧
    S2Covers interp S (gClean6 g) (plaintextTerms vis6WsClean ++ [])
      (bscShapeFn interp S (gClean6 g) (setupTrace r0) tr1Clean (tr2Clean 64)
        (tr3Clean 64 64) (tr4Clean 64 64) tr5WsClean 64 64 64)
      (setupTrace r0) tr1Clean (tr2Clean 64) (tr3Clean 64 64) (tr4Clean 64 64) tr5WsClean
      64 64 64 (spqrB3Clean 64 64) := by
  have hp := fitsPins_of_ws hf
  have hsetup6 := ghostAndSemMatchSetup_gClean6_real hp hsetup
  have hcompat6 : DY.Libsignal.Composed.Refinement.Compat interp r S (gClean6 g) := ⟨hsetup6.1, hsetup6.2⟩
  have hb := cleanTmplBundle_of_fits (pts := cleanPts) hf.1.2.1 hf.1.2.2 hSpqr hp hsetup (by simp) (by simp)
  have hlen0 := setupTrace_r0_len; have hlen1 := tr1Clean_len; have hlen2 := tr2Clean_len 64
  have hlen3 := tr3Clean_len 64 64; have hlen4 := tr4Clean_len 64 64; have hlen5 := tr5WsClean_len
  have hwire1 : gamma interp S (gClean6 g) (rawEncWire tr1Clean (rawSt0 (setupTrace r0)) 64) = innerWire81Fast := by
    have heq : rawEncWire tr1Clean (rawSt0 (setupTrace r0)) 64 = (msg1Clean 64).wire := by
      unfold rawEncWire msg1Clean Symbolic.Proofs.Tests.Shared.Composed.Runs.encSig salt1Clean coins1Clean
      rw [hlen1]; rfl
    rw [heq, gamma_gClean6_eq_gClean interp S g agreesG6_s1_bundle.2.2.2.2.1, hb.wire1.1]; decide +kernel
  have hwire2 : gamma interp S (gClean6 g)
      (rawEncWire (tr2Clean 64) (encSt tr1Clean (rawSt0 (setupTrace r0)) 64) 64) = innerWire40Fast := by
    have heq : rawEncWire (tr2Clean 64) (encSt tr1Clean (rawSt0 (setupTrace r0)) 64) 64 = (msg2Clean 64 64).wire := by
      unfold rawEncWire msg2Clean Symbolic.Proofs.Tests.Shared.Composed.Runs.encSig salt2Clean coins2Clean
      rw [rawSt0_setup_eq, hlen2, ← stA1Clean_eq_encSt]; rfl
    rw [heq, gamma_gClean6_eq_gClean interp S g agreesG6_s1_bundle.2.2.2.2.2.2.2.2.1, hb.wire2.1]; decide +kernel
  have hpq1_ne : gamma interp S (gClean6 g)
      (DY.Spqr.spqrSend (rawSt0 (setupTrace r0)).spqr (randTerm (tr1Clean.length + 1) 64)).2.2 ≠ [] := by
    rw [hlen1]; change gamma interp S (gClean6 g) (pqm1Clean 64) ≠ []
    rw [gamma_gClean6_eq_gClean interp S g agreesG6_s1_bundle.2.2.2.1, hb.pqm1.1]; decide +kernel
  have hγLt : ∀ {t s : Nat} {v : HwBytes}, t < 55 → s ≠ 0 → (gClean g).σ t s = v →
      gamma interp S (gClean6 g) (randTerm t s) = v := fun ht hs h => by
    rw [gamma_randTerm_nz interp S (gClean6 g) hs, gClean6_σ_lt55 g ht, h]
  have hs1 := build_s1Covers (pts := plaintextTerms vis6WsClean ++ [])
    (tr₁ := setupTrace r0) (tr₂ := tr1Clean) (tr₃ := tr2Clean 64)
    (tr_bob := tr3Clean 64 64) (tr₄ := tr4Clean 64 64) (tr₅ := tr5WsClean)
    (cl₁ := 64) (cl₂ := 64) (cl₅ := 64) (wire1Bs := innerWire81Fast) hf hSpqr hcompat6
    (hlen0 ▸ hγLt (by omega) (by decide) (by change Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.dagBytes 67 = rng1Fast; decide +kernel))
    (hlen0 ▸ hγLt (by omega) (by decide) (by change Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.dagBytes 69 = compKyberE1; decide +kernel))
    (hlen0 ▸ hγLt (by omega) (by decide) (by change Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.dagBytes 72 = rng34Fast; decide +kernel))
    (hlen1 ▸ hγLt (by omega) (by decide) (by change Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.ev1.input = pt35Fast; decide +kernel))
    (by rw [hlen1, plaintextTerms_vis6WsClean]; simp)
    (Or.inr ⟨by decide, 64, by decide, by decide +kernel, hlen1 ▸ hγLt (by omega) (by decide)
      (by change Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.ev1.coins.take 64 = rng36Fast.take 64; decide +kernel)⟩)
    hpq1_ne hwire1 innerWire81Fast_eq_cert
    (hlen2 ▸ hγLt (by omega) (by decide) (by change Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.ev2.input = pt38Fast; decide +kernel))
    (by rw [hlen2, plaintextTerms_vis6WsClean]; simp)
    (Or.inr ⟨by decide, 64, by decide, by decide +kernel, hlen2 ▸ hγLt (by omega) (by decide)
      (by change Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.ev2.coins.take 64 =
          Symbolic.BugInjection.Proofs.Common443.WsIdx1CensusDefs.cliCoins2Fast.take 64; decide +kernel)⟩)
    hwire2
  let pts := plaintextTerms vis6WsClean ++ []
  have hek2_g : gamma interp S (gClean6 g) (randTerm (tr4Clean 64 64).length 32) = rng44Fast := by
    rw [hlen4, gamma_randTerm_nz interp S (gClean6 g) (by decide), gClean6_55]
  have hent2_g : gamma interp S (gClean6 g) (randTerm ((tr4Clean 64 64).length + 1) 32) = compKyberE2 := by
    rw [hlen4, gamma_randTerm_nz interp S (gClean6 g) (by decide), gClean6_56]
  have hdhs2_g : gamma interp S (gClean6 g) (randTerm ((tr4Clean 64 64).length + 2) 32) = rng77Fast := by
    rw [hlen4, gamma_randTerm_nz interp S (gClean6 g) (by decide), gClean6_57]
  have hpt5_g : gamma interp S (gClean6 g) (randTerm tr5WsClean.length 32) = pt78Fast := by
    rw [hlen5, gamma_randTerm_nz interp S (gClean6 g) (by decide), gClean6_64]
  have hcoins5_g : gamma interp S (gClean6 g) (randTerm (tr5WsClean.length + 1) 64) = rng79Fast := by
    rw [hlen5, gamma_randTerm_nz interp S (gClean6 g) (by decide), gClean6_65,
        List.take_of_length_le (by rw [rng79Fast_len])]
  have hpre2 := build_s2PreWire_pin hf hSpqr hcompat6 hs1.pqpk hek2_g hent2_g hdhs2_g hpt5_g
    (by rw [hlen5, plaintextTerms_vis6WsClean]; simp)
    (fun _ => ⟨by decide, hcoins5_g⟩)
  have hpq5_ne : gamma interp S (gClean6 g)
      (DY.Spqr.spqrSend (rawSt0 (tr4Clean 64 64)).spqr (randTerm (tr5WsClean.length + 1) 64)).2.2 ≠ [] := by
    rw [hpre2.pqMsg1.1.trans (forceListBV8_eq _ _)]; decide +kernel
  have hwire5 : gamma interp S (gClean6 g) (rawEncWire tr5WsClean (rawSt0 (tr4Clean 64 64)) 64) = innerWire80Fast := by
    unfold rawEncWire; dsimp only
    rw [show (DY.Spqr.spqrSend (rawSt0 (tr4Clean 64 64)).spqr (randTerm (tr5WsClean.length + 1) 64)).2.1 =
        DY.Spqr.spqrChainKey (rawOut (tr4Clean 64 64)).keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1) from
      Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.spqrSend_spqrInit_key_eq _ _ _]
    unfold DY.Libsignal.TripleRatchet.trHonestWireMsg gamma
    rw [gamma'_trWireMsg]; dsimp only [DY.Libsignal.Composed.Refinement.node]
    have hd := hpre2.dhsPk.1.trans (forceListBV8_eq _ _)
    have hs := hpre2.sym.1.trans (forceListBV8_eq _ _)
    have hp := hpre2.pqMsg1.1.trans (forceListBV8_eq _ _)
    unfold gamma at hd hs hp
    rw [hd, hs, hp, rawSt0_tr4_eq,
        show (gClean6 g).addr _ = cleanAddrBs from rfl,
        show stA2WsClean.ns = 0 from rfl, show stA2WsClean.pn = 0 from rfl]
    decide +kernel
  have hbob_spqr : (DY.Spqr.spqrRecv (DY.Spqr.spqrInit (rawOut (setupTrace r0)).keys.pqr spqrB2A)
      (DY.Spqr.spqrSend (encSt tr1Clean (rawSt0 (setupTrace r0)) 64).spqr
        (randTerm ((tr2Clean 64).length + 1) 64)).2.2 (1 : UInt32)).map Prod.fst =
      some (spqrB3Clean 64 64) := by
    rw [rawSt0_setup_eq, hlen2, ← stA1Clean_eq_encSt]
    change (DY.Spqr.spqrRecv spqrB0Clean (pqm2Clean 64 64) 1).map Prod.fst = some (spqrB3Clean 64 64)
    unfold DY.Spqr.spqrRecv spqrB0Clean DY.Spqr.spqrInit pqm2Clean
    rw [Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.spqrEmptyMsg_sendMsg_false]
    simp only [Bool.false_eq_true, ↓reduceIte, _root_.DY.BytesView.view_pack]
    have hdir : DY.Spqr.spqrParamsDir? spqrB2A = some .b2a := by
      simp [DY.Spqr.spqrParamsDir?, spqrB2A, DY.Spqr.encodeSpqrDirectionParams,
        DY.Literal.bytesToLiteral, DY.Literal.CanMkLiteral.bytesToLiteral,
        DY.Literal.literalToBytes, DY.Literal.CanMkLiteral.literalToBytes,
        _root_.DY.BytesView.view_pack, DY.Spqr.Direction.toByte]
    rw [hdir]; rfl
  exact ⟨hs1, build_s2Covers (pts := pts) hf hSpqr hcompat6 hs1
    (hlen3 ▸ hγLt (by omega) (by decide) (by change Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.dagBytes 127 = rng41Fast; decide +kernel))
    hbob_spqr hek2_g hent2_g hdhs2_g hpt5_g
    (by dsimp only [pts]; rw [hlen5, plaintextTerms_vis6WsClean]; simp)
    (Or.inr ⟨by decide, 64, by decide, by rw [rng79Fast_len], by
      rw [hcoins5_g, List.take_of_length_le (by rw [rng79Fast_len])]⟩)
    hpq5_ne hwire5⟩

/-! ## 5. `explains_clean6_ws_real` and `x81Clean ∈ preKeyRepresentationsOn` -/

@[expose] def wsEv4CoinsLit : HwBytes :=
  Symbolic.BugInjection.natBytes 192
    0xe40de9c22005555e9f5bc5f1de78c1a837ccef0b2752c025b10c76f4432be21b4a9358674577eb5ea6d6f32c42c16ddf58550dd3958234d2e9abc6e5e1f3cf2d3de55509bf90f7ae18f15022a2d94605099995307f9307ca704dc723aa9e6172568e928bed38f4e4c069c4bf75f9cee40a148425d5b5a06f03f3a0db474468bf966434c9dbb41302a21eb546e895c794875a9fcc0cb15203bd466e973f645c877f62e60296fdfd995c0ef0e79e17027f62ee6dbfe35320b65c29f2075b719612

private def wsEv4CoinsChars : List Char := [
  '1','2','9','6','7','1','5','b','0','7','f','2','2','9','5','c','b','6','2','0','5','3','e','3','b','f','6','d','e','e','6','2',
  '7','f','0','2','1','7','9','e','e','7','f','0','0','e','5','c','9','9','f','d','f','d','9','6','0','2','e','6','6','2','7','f',
  '8','7','5','c','6','4','3','f','9','7','6','e','4','6','b','d','0','3','5','2','b','1','0','c','c','c','9','f','5','a','8','7',
  '9','4','c','7','9','5','e','8','4','6','b','5','1','e','a','2','0','2','1','3','b','4','d','b','c','9','3','4','6','4','9','6',
  'b','f','6','8','4','4','4','7','d','b','a','0','f','3','0','3','6','f','a','0','b','5','d','5','2','5','8','4','1','4','0','a',
  'e','4','c','e','f','9','7','5','b','f','c','4','6','9','c','0','e','4','f','4','3','8','e','d','8','b','9','2','8','e','5','6',
  '7','2','6','1','9','e','a','a','2','3','c','7','4','d','7','0','c','a','0','7','9','3','7','f','3','0','9','5','9','9','0','9',
  '0','5','4','6','d','9','a','2','2','2','5','0','f','1','1','8','a','e','f','7','9','0','b','f','0','9','5','5','e','5','3','d',
  '2','d','c','f','f','3','e','1','e','5','c','6','a','b','e','9','d','2','3','4','8','2','9','5','d','3','0','d','5','5','5','8',
  'd','f','6','d','c','1','4','2','2','c','f','3','d','6','a','6','5','e','e','b','7','7','4','5','6','7','5','8','9','3','4','a',
  '1','b','e','2','2','b','4','3','f','4','7','6','0','c','b','1','2','5','c','0','5','2','2','7','0','b','e','f','c','c','3','7',
  'a','8','c','1','7','8','d','e','f','1','c','5','5','b','9','f','5','e','5','5','0','5','2','0','c','2','e','9','0','d','e','4']

section
attribute [local irreducible] Symbolic.BugInjection.hexBytes

theorem wsEv4_coins_eq_lit : wsEv4.coins = wsEv4CoinsLit := by
  have h1 : wsEv4.coins = Symbolic.BugInjection.hexBytes (String.ofList wsEv4CoinsChars) := rfl
  rw [h1, Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.TraceFacts.hexBytes_ofList]; decide +kernel

theorem wsEv4_input_eq_fast : wsEv4.input = ev0InFast :=
  Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.ev0_input_eq_fast
end

private theorem forall₂_append_ws {α β : Type} {R : α → β → Prop}
    {xs₁ xs₂ : List α} {ys₁ ys₂ : List β}
    (h₁ : List.Forall₂ R xs₁ ys₁) (h₂ : List.Forall₂ R xs₂ ys₂) :
    List.Forall₂ R (xs₁ ++ xs₂) (ys₁ ++ ys₂) := by
  induction h₁ with | nil => exact h₂ | cons hr _ ih => exact .cons hr ih

private theorem drawsMatch_s4WsClean_real (interp : ExternInterpretation)
    (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost) :
    DrawsMatch interp r S (gClean6 g)
      (rngEntry (randTerm 55 32) ::
        (kyberCoinEntries (randTerm 56 32) ++ [{ rngEntry (randTerm 57 32) with anchor := some 60 }]))
      wsEv4.coins := by
  let kcPieces : List HwBytes := (List.range 32).map fun j => (wsEv4CoinsLit.drop (32 + 4 * j)).take 4
  refine ⟨[rng44Fast] ++ kcPieces ++ [rng77Fast],
    fun p hp => (by decide +kernel : ∀ q ∈ ([rng44Fast] ++ kcPieces ++ [rng77Fast] : List HwBytes), q ≠ []) p hp,
    by rw [wsEv4_coins_eq_lit]; exact ⟨[], by rw [List.append_nil]; decide +kernel⟩, ?_⟩
  simp only [List.singleton_append]
  refine .cons ⟨rfl, by simp only [rngEntry, List.map]; rw [gamma_randTerm_nz interp S (gClean6 g) (by decide), gClean6_55]⟩
    (forall₂_append_ws ?_ (.cons ⟨rfl, by simp only [rngEntry, List.map]; rw [gamma_randTerm_nz interp S (gClean6 g) (by decide), gClean6_57]⟩ .nil))
  unfold kcPieces kyberCoinEntries
  rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
  refine List.forall₂_same.mpr fun j hj => ⟨rfl,
    (by decide +kernel : ∀ k ∈ List.range 32, ((wsEv4CoinsLit.drop (32 + 4 * k)).take 4).length = 4) j hj,
    randTerm 56 32, rfl,
    by rw [gamma_randTerm_nz interp S (gClean6 g) (by decide), gClean6_56]; exact compKyberE2_length,
    by rw [gamma_randTerm_nz interp S (gClean6 g) (by decide), gClean6_56]
       exact (by decide +kernel : ∀ k ∈ List.range 32, ((wsEv4CoinsLit.drop (32 + 4 * k)).take 4).head? = compKyberE2[k]?) j hj⟩

private theorem drawsMatch_s5WsClean_real (interp : ExternInterpretation)
    (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost) :
    DrawsMatch interp r S (gClean6 g) [rngEntry (randTerm 65 64)] wsEv5.coins :=
  ⟨[rng79Fast], fun p hp => by rcases List.mem_singleton.mp hp with rfl; decide +kernel,
   ⟨[], by rw [List.append_nil]; simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
           change Symbolic.BugInjection.Proofs.Common443.WsIdx1Decomp40.rngAt 79 = rng79Fast; decide +kernel⟩,
   .cons ⟨rfl, by simp only [rngEntry, List.map]; rw [gamma_randTerm_nz interp S (gClean6 g) (by decide), gClean6_65,
     List.take_of_length_le (by rw [rng79Fast_len])]⟩ .nil⟩

private theorem bytesMatchEntry_congr_g {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g₁ g₂ : Ghost} {k : DY.Libsignal.Composed.Refinement.VisEventKind}
    {bs : HwBytes} {v : VisEntry}
    {initIds : Option DY.Libsignal.Composed.Refinement.BundlePreKeyIds}
    (hgam : ∀ t ∈ v.terms, gamma interp S g₁ t = gamma interp S g₂ t)
    (hgam_eks : ∀ eks, v.layout = .preKeyInner eks → ∀ ek ∈ eks, gamma interp S g₁ ek = gamma interp S g₂ ek)
    (h : BytesMatchEntry interp r S g₁ k bs v initIds) :
    BytesMatchEntry interp r S g₂ k bs v initIds := by
  unfold BytesMatchEntry at h ⊢; rcases h with ⟨hk, hbody⟩; refine ⟨hk, ?_⟩
  cases hlay : v.layout with
  | single => rw [hlay] at hbody; dsimp only at hbody ⊢; rwa [← List.map_congr_left hgam]
  | whisper => rw [hlay] at hbody; rcases hbody with ⟨t, ht, hbs⟩; exact ⟨t, ht, hgam t (by simp [ht]) ▸ hbs⟩
  | bundle =>
    rw [hlay] at hbody; dsimp only at hbody ⊢
    rcases hts : v.terms with _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | ⟨t5, _ | _⟩⟩⟩⟩⟩
    all_goals rw [hts] at hbody
    all_goals try exact hbody
    · dsimp only [DY.Libsignal.Composed.Refinement.PreKeyBundleLayoutMatches,
        DY.Libsignal.Composed.Refinement.BundleSignedKeysMatch] at hbody ⊢
      rw [← hgam t1 (by simp [hts]), ← hgam t2 (by simp [hts]),
          ← hgam t3 (by simp [hts]), ← hgam t4 (by simp [hts])]; exact hbody
    · dsimp only [DY.Libsignal.Composed.Refinement.PreKeyBundleLayoutMatches,
        DY.Libsignal.Composed.Refinement.BundleSignedKeysMatch] at hbody ⊢
      rw [← hgam t1 (by simp [hts]), ← hgam t2 (by simp [hts]), ← hgam t3 (by simp [hts]),
          ← hgam t4 (by simp [hts]), ← hgam t5 (by simp [hts])]; exact hbody
  | preKeySend =>
    rw [hlay] at hbody; dsimp only at hbody ⊢
    rcases hts : v.terms with _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | _⟩⟩⟩
    all_goals rw [hts] at hbody
    all_goals try exact hbody
    dsimp only [SendMatches] at hbody ⊢
    rw [← hgam t1 (by simp [hts]), ← hgam t2 (by simp [hts]), ← hgam t3 (by simp [hts])]; exact hbody
  | preKeyRecv =>
    rw [hlay] at hbody; dsimp only at hbody ⊢
    rcases hts : v.terms with _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, _ | _⟩⟩⟩⟩
    all_goals rw [hts] at hbody
    all_goals try exact hbody
    all_goals dsimp only [DY.Libsignal.Composed.Refinement.PreKeyRecvOpkMatches, PreKeyRecvMatches] at hbody ⊢
    all_goals rw [← hgam t1 (by simp [hts]), ← hgam t2 (by simp [hts]), ← hgam t3 (by simp [hts])]; exact hbody
  | preKeyInner eks =>
    rw [hlay] at hbody
    exact hbody.imp fun t ⟨p, ht, hp, hv4, hik, ⟨ek, hek, hbk⟩, hmsg⟩ =>
      ⟨p, ht, hp, hv4, hik, ⟨ek, hek, hgam_eks eks hlay ek hek ▸ hbk⟩, hgam t (by simp [ht]) ▸ hmsg⟩
  | fresh _ => rwa [hlay] at hbody
  | kyberCoin _ =>
    rw [hlay] at hbody; rcases hbody with ⟨hlen, t, ht, hlen_t, hhd⟩
    exact ⟨hlen, t, ht, hgam t (by simp [ht]) ▸ hlen_t, hgam t (by simp [ht]) ▸ hhd⟩
  | unconstrained => trivial
  | leakPq pq =>
    rw [hlay] at hbody; cases pq with
    | true => exact hbody
    | false => dsimp only at hbody ⊢; rwa [← List.map_congr_left hgam]
  | leakRecord => rw [hlay] at hbody; rcases hbody with ⟨t, ht, hcl⟩; exact ⟨t, ht, hgam t (by simp [ht]) ▸ hcl⟩

private theorem skr_ev0123_eq_ws :
    ([.run Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.ev0,
      .run Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.ev1,
      .run Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.ev2,
      .run Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.ev3] : List CliEvent) =
    [.run wsEv0, .run wsEv1, .run wsEv2, .run wsEv3] := by
  have h0 : Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.ev0 = wsEv0 := by
    unfold Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.ev0 wsEv0
      Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.CliBridge.ev0
    dsimp only [Symbolic.BugInjection.Synthetic.Witnesses.SkippedKeyReplayCli.trace]; congr 1
  rw [h0]; rfl

private theorem matchesEventsAt_ev0123_gClean6 {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    (hM4 : MatchesEventsAt interp r S (gClean g) none (setupTrace r) (ss4Clean 64 64)
      [.run Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.ev0,
       .run Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.ev1,
       .run Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.ev2,
       .run Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.ev3]
      (vis4Clean 64 64))
    (hp : FitsPins r) :
    MatchesEventsAt interp r S (gClean6 g) none (setupTrace r) (ss4Clean 64 64)
      [.run wsEv0, .run wsEv1, .run wsEv2, .run wsEv3] (vis4Clean 64 64) := by
  rw [← skr_ev0123_eq_ws]
  have hgam55 : ∀ {t : DY.Bytes}, AgreesG6 t → gamma interp S (gClean g) t = gamma interp S (gClean6 g) t :=
    fun h => (gamma_gClean6_eq_gClean interp S g h).symm
  have hall_vis4 : ∀ v ∈ vis4Clean 64 64,
      (∀ t ∈ v.terms, AgreesG6 t) ∧ (∀ eks, v.layout ≠ .preKeyInner eks) ∧
      v.layout ≠ .whisper ∧ (v.layout = .preKeyRecv → v = ⟨.recv, [oClean.ek, oClean.ct, m2Clean 64 64], .preKeyRecv, none⟩) := by
    intro v hv; unfold vis4Clean vis3Clean at hv
    rw [stepView_s0Clean_eq, stepView_s1Clean_eq, stepView_s2Clean_eq, stepView_s3Clean_eq] at hv
    have ho_lt := agreesG6_s1_bundle
    have hsp5 : AgreesG6 (setupPublic r0 5) := by
      rw [setupPublic_r0_5]
      exact agreesG6_sign (agreesG6_randTerm (by decide)) (agreesG6_randTerm (by decide))
        (agreesG6_concat (agreesG6_lit _) (agreesG6_dhPk (agreesG6_randTerm (by decide))))
    have hsp7 : AgreesG6 (setupPublic r0 7) := by
      rw [setupPublic_r0_7]
      exact agreesG6_sign (agreesG6_randTerm (by decide)) (agreesG6_randTerm (by decide))
        (agreesG6_concat (agreesG6_lit _) (agreesG6_kemPk (agreesG6_randTerm (by decide))))
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, kyberCoinEntries,
      List.mem_map, rngEntry] at hv
    rcases hv with (((rfl | rfl | ⟨_, _, rfl⟩ | rfl) | (rfl | ⟨_, hfm, rfl⟩ | rfl)) |
        (rfl | ⟨_, hfm, rfl⟩ | rfl)) | (rfl | rfl | rfl)
    · refine ⟨fun t ht => (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        rcases ht with rfl | rfl | rfl | rfl
        · exact agreesG6_dhPk (agreesG6_randTerm (by decide))
        · exact hsp5
        · exact agreesG6_kemPk (agreesG6_randTerm (by decide))
        · exact hsp7), fun _ h => (by cases h), by decide, fun h => (by cases h)⟩
    all_goals first
      | exact ⟨fun t ht => (by rw [List.mem_singleton.mp ht]; exact agreesG6_randTerm (by decide)),
          fun _ h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩
      | (have hpeq := List.mem_singleton.mp (List.mem_filter.mp hfm).1; subst hpeq
         exact ⟨fun t ht => (by rw [List.mem_singleton.mp ht]; exact agreesG6_randTerm (by decide)),
          fun _ h => (by cases h), fun h => (by cases h), fun h => (by cases h)⟩)
      | exact ⟨fun t ht => (by
          simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
          rcases ht with rfl | rfl | rfl <;> first | exact ho_lt.1 | exact ho_lt.2.1 | exact ho_lt.2.2.2.2.2.2.2.1 | exact ho_lt.2.2.2.2.2.2.2.2.2.2.2.2.2),
          fun _ h => (by cases h), fun h => (by cases h), fun h => (by first | rfl | cases h)⟩
  have hrf_congr : ∀ {tr : ExecTrace} {inp : VisEntry} {b : HwBytes},
      inp ∈ vis4Clean 64 64 →
      ReadsFaithfully interp r S (gClean g) tr inp b →
      ReadsFaithfully interp r S (gClean6 g) tr inp b := by
    intro tr inp b hinp hrf
    obtain ⟨_, hnoPre, hnoWh, hpreEq⟩ := hall_vis4 inp hinp
    unfold ReadsFaithfully at hrf ⊢
    cases hlay : inp.layout with
    | whisper => exact absurd hlay hnoWh
    | preKeyInner eks => exact absurd hlay (hnoPre eks)
    | preKeyRecv =>
      have hinp_eq := hpreEq hlay
      cases hts : inp.terms with
      | nil => trivial
      | cons ek rest1 =>
        cases rest1 with
        | nil => trivial
        | cons ct rest2 =>
          cases rest2 with
          | nil => trivial
          | cons m rest3 =>
            rw [hlay, hts] at hrf; rw [hinp_eq] at hts
            injection hts with hek hts1; injection hts1 with hct hts2; injection hts2 with hm hts3
            subst hek hct hm hts3
            obtain ⟨hak1, hak2, hak3, ⟨p1, hp1, hbk, hct_p, hmsg_p, hv4, hspk, hkpk, hik, hopk⟩,
                    p0, hp0, msg, hpm_msg, hfi⟩ := hrf
            have ha := agreesG6_s1_bundle
            have hmsg_eq : msg = msg2Clean 64 64 := by
              rw [Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.parse_m2Clean] at hpm_msg
              exact (Option.some.inj hpm_msg).symm
            subst hmsg_eq
            obtain ⟨hw, hmac, hns, f1, f2, f3, f4, f5⟩ := hfi
            exact ⟨hak1, hak2, hak3,
              ⟨p1, hp1, hgam55 ha.1 ▸ hbk, hgam55 ha.2.1 ▸ hct_p,
               hgam55 ha.2.2.2.2.2.2.2.2.2.2.2.2.2 ▸ hmsg_p, hv4, hspk, hkpk, hik, hopk⟩,
              p0, hp0, msg2Clean 64 64, hpm_msg,
              hgam55 ha.2.2.2.2.2.2.2.2.1 ▸ hw, hgam55 ha.2.2.2.2.2.2.2.2.2.1 ▸ hmac, hns,
              hgam55 ha.2.2.2.2.2.2.2.2.2.2.1 ▸ f1, hgam55 ha.2.2.2.2.2.2.2.2.2.2.2.1 ▸ f2,
              hgam55 ha.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ f3, f4, f5⟩
    | _ => trivial
  have hrm_congr : ∀ {tr : ExecTrace} {s : Step} {ev : RunEvent} {v : List VisEntry}
      {ids : Option DY.Libsignal.Composed.Refinement.BundlePreKeyIds},
      (∀ e ∈ v, e ∈ vis4Clean 64 64) →
      (PathFaithfulAt interp S (gClean g) tr s ev.input → PathFaithfulAt interp S (gClean6 g) tr s ev.input) →
      RunMatches interp r S (gClean g) tr s ev v ids → RunMatches interp r S (gClean6 g) tr s ev v ids := by
    intro tr s ev v ids hv_sub hpath hrm
    obtain ⟨h1, h2, h3, h4, h5, h6, hv_eq, inp, drs, outs, hsplit, hbm, ⟨ps, hne, hpref, hfa⟩, hom, hrf, hpf⟩ := hrm
    have hv_lt : ∀ e ∈ v, ∀ t ∈ e.terms, gamma interp S (gClean g) t = gamma interp S (gClean6 g) t :=
      fun e he t ht => hgam55 ((hall_vis4 e (hv_sub e he)).1 t ht)
    have hv_noPre : ∀ e ∈ v, ∀ eks, e.layout = .preKeyInner eks →
        ∀ ek ∈ eks, gamma interp S (gClean g) ek = gamma interp S (gClean6 g) ek :=
      fun e he eks hlay => absurd hlay ((hall_vis4 e (hv_sub e he)).2.1 eks)
    have hinp_mem : inp ∈ v := by rw [hsplit]; simp
    have hdrs_sub : ∀ d ∈ drs, d ∈ v := fun d hd => by rw [hsplit]; simp [hd]
    have houts_sub : ∀ o ∈ outs, o ∈ v := fun o ho => by rw [hsplit]; simp [ho]
    have hconv : ∀ {ps : List HwBytes} {ds : List VisEntry}, (∀ d ∈ ds, d ∈ v) →
        List.Forall₂ (fun p d => BytesMatchEntry interp r S (gClean g) .rng p d) ps ds →
        List.Forall₂ (fun p d => BytesMatchEntry interp r S (gClean6 g) .rng p d) ps ds := by
      intro ps ds hsub hfa'; induction hfa' with
      | nil => exact .nil
      | cons hr _ ih =>
          exact .cons
            (bytesMatchEntry_congr_g (hv_lt _ (hsub _ (.head _))) (hv_noPre _ (hsub _ (.head _))) hr)
            (ih fun d hd => hsub d (.tail _ hd))
    refine ⟨h1, h2, h3, h4, h5, h6, hv_eq, inp, drs, outs, hsplit,
      bytesMatchEntry_congr_g (hv_lt inp hinp_mem) (hv_noPre inp hinp_mem) hbm,
      ⟨ps, hne, hpref, hconv hdrs_sub hfa⟩, ?_, hrf_congr (hv_sub inp hinp_mem) hrf, hpath hpf⟩
    unfold OutputsMatch at hom ⊢
    cases hexit : ev.exit with
    | none => rwa [hexit] at hom
    | some ro =>
      rw [hexit] at hom; rcases ro with ⟨code, out⟩
      cases code with
      | succ _ => exact hom
      | zero =>
        cases hcmd : ev.cmd with
        | init _ _ | keygen _ _ => rwa [hcmd] at hom
        | send _ | recv _ =>
          rw [hcmd] at hom; obtain ⟨vo, hvo_eq, hbm_o⟩ := hom
          have hvo_mem : vo ∈ v := houts_sub vo (by rw [hvo_eq]; simp)
          exact ⟨vo, hvo_eq, bytesMatchEntry_congr_g (hv_lt vo hvo_mem) (hv_noPre vo hvo_mem) hbm_o⟩
  have hcons_run : ∀ {ids tr s ss' ev evs vis},
      MatchesEventsAt interp r S (gClean g) ids tr (s :: ss') (.run ev :: evs) vis →
      s.cls = .party → (∃ out, ev.exit = some (0, out)) →
      ∃ v vs, vis = v ++ vs ∧ RunMatches interp r S (gClean g) tr s ev v ids ∧
        MatchesEventsAt interp r S (gClean g)
          (DY.Libsignal.Composed.Refinement.nextBundleIds ids ev) (s.next tr) ss' evs vs := by
    intro ids tr s ss' ev evs vis h hs hacc
    generalize hss : s :: ss' = ss_all at h
    generalize hevs : (CliEvent.run ev :: evs : List CliEvent) = evs_all at h
    cases h with
    | nil _ => cases hevs
    | env _ => cases hevs
    | run1 hinv hrm hrest =>
      rename_i pre s' ss'' ev' evs' v vs
      injection hevs with hev_eq hevs_eq
      injection hev_eq with hev_eq; subst hev_eq hevs_eq
      cases pre with
      | nil =>
        injection hss with hs_eq hss_eq; subst hs_eq hss_eq
        exact ⟨v, vs, rfl, hrm, hrest⟩
      | cons hd _ =>
        injection hss with hhd _; subst hhd
        have h1 := hinv s (.head _); rw [h1] at hs; cases hs
    | run0 _ hrej _ =>
      injection hevs with hev_eq _
      injection hev_eq with hev_eq; subst hev_eq
      obtain ⟨out, hout⟩ := hacc; exact absurd hout (hrej out)
  rw [setupTrace_eq_of_fits hp] at hM4 ⊢
  obtain ⟨v0', vs1', hvis0, hrm0, hM1⟩ := hcons_run hM4 rfl ⟨_, rfl⟩
  obtain ⟨v1', vs2', hvis1, hrm1, hM2⟩ := hcons_run hM1 rfl ⟨_, rfl⟩
  obtain ⟨v2', vs3', hvis2, hrm2, hM3⟩ := hcons_run hM2 rfl ⟨_, rfl⟩
  obtain ⟨v3', vs4', hvis3, hrm3, hM4_end⟩ := hcons_run hM3 rfl ⟨_, rfl⟩
  have hinv4 : vs4' = [] ∧ ∀ s ∈ ([] : List Step), s.cls = .invisible := by
    generalize hss : ([] : List Step) = ss_e at hM4_end
    generalize hevs : ([] : List CliEvent) = evs_e at hM4_end
    cases hM4_end with
    | nil h => exact ⟨rfl, hss ▸ h⟩
    | env _ => cases hevs
    | run1 _ _ _ => cases hevs
    | run0 _ _ _ => cases hevs
  rcases hinv4 with ⟨hvs4, hinv4⟩
  subst hvs4 hvis3 hvis2 hvis1; rw [hvis0]
  refine .run1 (pre := []) (fun _ h => nomatch h) (hrm_congr (fun e he => by rw [hvis0]; simp [he]) (fun _ _ _ => trivial) hrm0)
    (.run1 (pre := []) (fun _ h => nomatch h) (hrm_congr (fun e he => by rw [hvis0]; simp [he]) (fun _ _ _ => trivial) hrm1)
      (.run1 (pre := []) (fun _ h => nomatch h) (hrm_congr (fun e he => by rw [hvis0]; simp [he]) (fun _ _ _ => trivial) hrm2)
        (.run1 (pre := []) (fun _ h => nomatch h) (hrm_congr (fun e he => by rw [hvis0]; simp [he]) ?_ hrm3) (.nil hinv4))))
  intro _ _ _; dsimp only [s3Clean]; rintro ⟨ek, hek, _⟩
  dsimp only [runSteps] at hek
  rw [s0Clean_runs.2, (s1Clean_runs 64).2, (s2Clean_runs 64 64).2, bobDoneBaseKeys_tr3Clean_nil] at hek
  cases hek

private theorem runSteps_append_ws (ss₁ ss₂ : List Step) (tr : ExecTrace) :
    runSteps (ss₁ ++ ss₂) tr = runSteps ss₂ (runSteps ss₁ tr) := by
  induction ss₁ generalizing tr with | nil => rfl | cons s ss ih => exact ih (s.next tr)

private theorem matchesEventsAt_snoc_run2 {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr0 : ExecTrace} {ss : List Step} {evs : List CliEvent} {vis : List VisEntry}
    {ids0 : Option DY.Libsignal.Composed.Refinement.BundlePreKeyIds}
    {s₁ s₂ : Step} {ev₁ ev₂ : RunEvent} {v₁ v₂ : List VisEntry}
    (hM : MatchesEventsAt interp r S g ids0 tr0 ss evs vis)
    (hRun1 : ∀ ids, RunMatches interp r S g (runSteps ss tr0) s₁ ev₁ v₁ ids)
    (hRun2 : ∀ ids, RunMatches interp r S g (s₁.next (runSteps ss tr0)) s₂ ev₂ v₂
      (DY.Libsignal.Composed.Refinement.nextBundleIds ids ev₁)) :
    MatchesEventsAt interp r S g ids0 tr0 (ss ++ [s₁, s₂]) (evs ++ [.run ev₁, .run ev₂]) (vis ++ v₁ ++ v₂) := by
  induction hM with
  | @nil ids tr ss_i hinv =>
    simp only [List.nil_append]
    have h1 := MatchesEventsAt.run1 (pre := []) (fun _ h => nomatch h) (hRun2 ids) (.nil (ss := []) (fun _ h => nomatch h))
    simp only [List.nil_append, List.append_nil] at h1
    exact .run1 hinv (hRun1 ids) h1
  | @run1 ids tr pre s ss' ev evs' v vs hinv hrm _ ih =>
    simp only [List.append_assoc, List.cons_append]
    rw [runSteps_append_ws] at hRun1 hRun2
    exact .run1 hinv hrm (by simpa only [List.append_assoc] using ih hRun1 hRun2)
  | @run0 ids tr pre ss' ev evs' vs hinv hrej _ ih =>
    simp only [List.append_assoc, List.cons_append]
    rw [runSteps_append_ws] at hRun1 hRun2
    exact .run0 hinv hrej (by simpa only [List.append_assoc] using ih hRun1 hRun2)
  | @env ids tr pre s ss' e evs' v vs hinv hem _ ih =>
    simp only [List.append_assoc, List.cons_append]
    rw [runSteps_append_ws] at hRun1 hRun2
    exact .env hinv hem (by simpa only [List.append_assoc] using ih hRun1 hRun2)

theorem explains_clean6_ws_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hf : CliSetupMatchesRealPinned setup (interp, realCliHooks) r)
    (hSpqr : RealSpqrSemantics S)
    (hex3 : Explains interp r S g ss vis [.run wsEv0, .run wsEv1, .run wsEv2]) :
    Explains interp r S (gClean6 g) ss6WsClean vis6WsClean
      [.run wsEv0, .run wsEv1, .run wsEv2, .run wsEv3, .run wsEv4, .run wsEv5] := by
  have hp := fitsPins_of_ws hf
  have hex4 := explains_clean_ev0123_real hf.1.2.1 hf.1.2.2 hSpqr hp hex3
  obtain ⟨hs1, hs2⟩ := ws_s1s2_raw_pins hf hSpqr hex3.1
  have hM03 := matchesEventsAt_ev0123_gClean6 hex4.2.2.2 hp
  have hsetup6 := ghostAndSemMatchSetup_gClean6_real hp hex3.1
  have hspkSig_g6 : gamma interp S (gClean6 g) (setupPublic r0 5) = setup.spkSig := by
    have h5 := hsetup6.2.1 r.spkSigTerm (by simp)
    unfold DY.Libsignal.Composed.Refinement.ProtocolSetup.spkSigTerm at h5
    rwa [hp.hspkSig, setupPublic_eq_of_fits hp 5] at h5
  have hpqpkSig_g6 : gamma interp S (gClean6 g) (setupPublic r0 7) = setup.kyberPkSig := by
    have h7 := hsetup6.2.1 r.pqpkSigTerm (by simp)
    unfold DY.Libsignal.Composed.Refinement.ProtocolSetup.pqpkSigTerm at h7
    rwa [hp.hpqpkSig, setupPublic_eq_of_fits hp 7] at h7
  have hpub_alice : pubBytes interp setup.aliceId = ikAPkCert := by
    unfold pubBytes
    rw [show setup.aliceId = aliceIdFast by decide +kernel,
        interp_x25519Pub_real hf.1.2.2 (by decide +kernel), ikAPkCert_eq]
  refine ⟨hsetup6, ghostWF_gClean6_vis6WsClean g,
          ⟨hex3.2.2.1.1, hex3.2.2.1.2.1, stepsWF_ss6WsClean hp, stepsStateFaithful_ss6WsClean r⟩, ?_⟩
  unfold MatchesEvents
  change MatchesEventsAt interp r S (gClean6 g) none (setupTrace r) (ss4Clean 64 64 ++ [s4WsClean, s5WsClean])
    ([.run wsEv0, .run wsEv1, .run wsEv2, .run wsEv3] ++ [.run wsEv4, .run wsEv5])
    (vis4Clean 64 64 ++ stepView s4WsClean (tr4Clean 64 64) (runWrapped wsEv4) ++
      stepView s5WsClean tr5WsClean (runWrapped wsEv5))
  refine matchesEventsAt_snoc_run2 hM03 (fun _ => ?_) (fun ids => ?_)
  · rw [show runSteps (ss4Clean 64 64) (setupTrace r) = tr4Clean 64 64 from runTrace_ss4Clean hp 64 64]
    refine ⟨rfl, rfl, trivial, hp.hb.symm, s4WsClean_runs.1, ⟨[], rfl⟩, rfl,
      ⟨{ kind := .recv, terms := [spkBPkClean, setupPublic r0 5, pqpkBClean, setupPublic r0 7],
         layout := .bundle, anchor := none }, _, [], by rw [List.append_nil]; exact stepView_s4WsClean_eq,
       ⟨rfl, ?_⟩, drawsMatch_s4WsClean_real interp r S g, rfl, trivial, fun _ _ => trivial⟩⟩
    dsimp only [DY.Libsignal.Composed.Refinement.PreKeyBundleLayoutMatches,
      DY.Libsignal.Composed.Refinement.BundleSignedKeysMatch]
    rw [wsEv4_input_eq_fast, hs1.spkBPk.1.trans (forceListBV8_eq _ _), hspkSig_g6,
        hs1.pqpk.1.trans (forceListBV8_eq _ _), hpqpkSig_g6]; decide +kernel
  · rw [show runSteps (ss4Clean 64 64) (setupTrace r) = tr4Clean 64 64 from runTrace_ss4Clean hp 64 64,
        s4WsClean_runs.2]
    have hexit5 : wsEv5.exit = some (0, wire80Fast) := by
      change some (0, Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.Wire80.sendAt 80) = _
      rw [sendAt80_eq_fast]
    refine ⟨rfl, rfl, trivial, trivial, s5WsClean_runs.1, ⟨wire80Fast, hexit5⟩, rfl,
      ⟨⟨.pt, [randTerm 64 32], .single, none⟩, _, _, stepView_s5WsClean_eq, ⟨rfl, ?_⟩,
       drawsMatch_s5WsClean_real interp r S g, ?_, trivial, fun _ _ => trivial⟩⟩
    · dsimp only [List.map]; rw [gamma_randTerm_nz interp S (gClean6 g) (by decide), gClean6_64]
      change [pt78Fast] = [Symbolic.BugInjection.Proofs.Common443.WsIdx1Decomp40.ptAt 78]; decide +kernel
    · unfold OutputsMatch; rw [hexit5, show wsEv5.cmd = .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ from rfl]
      refine ⟨_, rfl, rfl, (bundlePreKeyIds ev0InFast).1, (bundlePreKeyIds ev0InFast).2.1,
        (bundlePreKeyIds ev0InFast).2.2, ?_, ?_⟩
      · unfold DY.Libsignal.Composed.Refinement.nextBundleIds
        rw [show wsEv4.cmd = .init ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ "bundle" from rfl, wsEv4_input_eq_fast]
      · have hm5_eq : gamma interp S (gClean6 g) m5WsClean = innerWire80Fast ++ mac5HmacCert.take 8 := by
          rw [m5WsClean_eq_raw, ← rawSt0_tr4_eq, hs2.encOut5.1]
          simp only [vEncOut5, vDedup, vConcat, vWire5, vMac5, vComputeMac, vTrWireKnown,
            vTrunc8, vKdfKnown, id_eq, forceListBV8_eq]
        rw [hp.hregA, show r.ikASecBytes = setup.aliceId from hp.hsec0, hpub_alice, ← rawOut_tr4_eq,
            hs2.ek2Pk.1.trans (forceListBV8_eq _ _), hs2.ct2.1.trans (forceListBV8_eq _ _), hm5_eq]
        decide +kernel

theorem x81Clean_mem_preKeyReps_ws_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    (hf : CliSetupMatchesRealPinned setup (interp, realCliHooks) r)
    (hSpqr : RealSpqrSemantics S)
    (hsetup : GhostAndSemMatchSetup interp r S g) :
    x81Clean ∈ preKeyRepresentationsOn interp r S (gClean6 g) tr6WsClean (wireAt 81) := by
  have hp := fitsPins_of_ws hf
  obtain ⟨_, hs2⟩ := ws_s1s2_raw_pins hf hSpqr hsetup
  have hb := cleanTmplBundle_of_fits (pts := cleanPts) hf.1.2.1 hf.1.2.2 hSpqr hp hsetup (by simp) (by simp)
  have hlen4 := tr4Clean_len 64 64
  have liftNet : ∀ {tr : ExecTrace} {i : Nat} {e : DY.Network.ExecEntryT},
      (tr.at? i : Option DY.Network.ExecEntryT) = some e →
      ((localEncTr tr "alice" 63 64 stA2WsClean salt5WsClean).at? i : Option DY.Network.ExecEntryT) = some e := by
    intro tr i e h; unfold localEncTr
    repeat refine Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.at?_append_of_some_loc ?_
    exact h
  have hak_ek : o2WsClean.ek.AttackerKnows tr6WsClean := by
    refine DY.Trace.MessageSentAt_implies_AttackerKnows _ _ 58 ?_
    rw [DY.Trace.MessageSentAt_eq_1]; unfold tr6WsClean; refine liftNet ?_
    unfold tr5WsClean localAliceStartTr
    iterate 5 refine Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.at?_append_of_some_loc ?_
    exact at?_append_eq_of_eq _ _ (by simp only [hlen4, length_append_entry])
  have hak_ct : o2WsClean.ct.AttackerKnows tr6WsClean := by
    refine DY.Trace.MessageSentAt_implies_AttackerKnows _ _ 59 ?_
    rw [DY.Trace.MessageSentAt_eq_1]; unfold tr6WsClean; refine liftNet ?_
    unfold tr5WsClean localAliceStartTr
    iterate 4 refine Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.at?_append_of_some_loc ?_
    exact at?_append_eq_of_eq _ _ (by simp only [hlen4, length_append_entry])
  have hak_m1 : (m1Clean 64).AttackerKnows tr6WsClean := by
    refine DY.Trace.MessageSentAt_implies_AttackerKnows _ _ 37 ?_
    rw [DY.Trace.MessageSentAt_eq_1]; unfold tr6WsClean; refine liftNet ?_
    unfold tr5WsClean localAliceStartTr
    repeat (first | exact hat37_tr4Clean 64 64 | refine Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.at?_append_of_some_loc ?_)
  obtain ⟨p81, hp81⟩ := wireAt81_parses
  have hp81_fast : parsePreKeyWire wire81Fast = some p81 := by rwa [← wireAt81_eq_fast]
  have hpub_alice : pubBytes interp setup.aliceId = ikAPkCert := by
    unfold pubBytes
    rw [show setup.aliceId = aliceIdFast by decide +kernel,
        interp_x25519Pub_real hf.1.2.2 (by decide +kernel), ikAPkCert_eq]
  have hcheck :
      (match parsePreKeyWire wire81Fast with
       | some p =>
         (p.baseKey.take 33 == DY.Libsignal.Composed.Refinement.ecKey ek2PkCert) &&
         (p.kyberCiphertext == some (DY.Libsignal.Composed.Refinement.kyberKey compKyberCt2)) &&
         (p.message == Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.dagBytes 111) &&
         (p.version == 4) && (p.signedPreKeyId == setup.spkId) &&
         (p.kyberPreKeyId == some setup.kpkId) &&
         (p.identityKey.take 33 == DY.Libsignal.Composed.Refinement.ecKey ikAPkCert) &&
         p.preKeyId.isNone &&
         (p.message.take (p.message.length - 8) == Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.dagBytes 106) &&
         (p.message.drop (p.message.length - 8) == Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.dagBytes 110) &&
         (p.inner.ciphertext == Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.dagBytes 105) &&
         (p.inner.senderRatchetKey.bytes.toList == Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.dagBytes 73) &&
         (p.inner.pqRatchet == Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.dagBytes 22) &&
         ((0 : UInt32).toNat == p.inner.counter.toNat) && (messageVersion.toNat == p.inner.messageVersion.toNat)
       | none => false) = true := by decide +kernel
  rw [hp81_fast] at hcheck
  simp only [Bool.and_eq_true, beq_iff_eq, Option.isNone_iff_eq_none] at hcheck
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩ := hcheck
  have ha := agreesG6_s1_bundle
  refine ⟨hak_ek, hak_ct, hak_m1,
    ⟨p81, hp81,
     by dsimp only [x81Clean]; rw [← rawOut_tr4_eq, hs2.ek2Pk.1.trans (forceListBV8_eq _ _)]; exact h1,
     by dsimp only [x81Clean]; rw [← rawOut_tr4_eq, hs2.ct2.1.trans (forceListBV8_eq _ _)]; exact h2,
     by dsimp only [x81Clean]; rw [gamma_gClean6_eq_gClean interp S g ha.2.2.2.2.2.2.2.1, hb.m1.1]; exact h3,
     h4, hp.hspkId ▸ h5, hp.hkpkId ▸ h6,
     by rw [show r.ikASecBytes = setup.aliceId from hp.hsec0, hpub_alice]; exact h7,
     false, ⟨p81, hp81, h8⟩⟩,
    p81, hp81, msg1Clean 64, parse_m1Clean 64,
    ⟨by rw [gamma_gClean6_eq_gClean interp S g ha.2.2.2.2.1, hb.wire1.1]; exact h9.symm,
     by rw [gamma_gClean6_eq_gClean interp S g ha.2.2.2.2.2.1, hb.mac1.1]; exact h10.symm,
     Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.spqrHeaded_computeMac_false _ _ _ _,
     by rw [gamma_gClean6_eq_gClean interp S g ha.2.2.2.2.2.2.1, hb.ct1.1]; exact h11.symm,
     by change gamma interp S (gClean6 g) (DY.DiffieHellman.dhPk stA0Clean.dhs) = _
        rw [gamma_gClean6_eq_gClean interp S g ha.2.2.1, hb.dhsAPk.1]; exact h12.symm,
     by change gamma interp S (gClean6 g) (pqm1Clean 64) = _
        rw [gamma_gClean6_eq_gClean interp S g ha.2.2.2.1, hb.pqm1.1]; exact h13.symm,
     h14, h15⟩⟩

/-! ## 6. `¬ BobSessionStartCollidesOrImplicitRejectsOn` & `ExtraLeavesDisjoint` at Call 6 -/

/-- The 8 DH secret keys appearing across Call 6 (`tr6WsClean`, `vis6WsClean`, `newTerms81WsClean`). -/
@[expose] def dhKeysWs8 : List DY.Bytes :=
  [ikASkClean, ikBSkClean, spkBSkClean, randTerm 22 32, randTerm 24 32,
   Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.dhsBClean,
   randTerm 55 32, randTerm 57 32]

private noncomputable def newTerms81WsClean : List DY.Bytes :=
  let salt₁ := DY.Spqr.spqrChainKey oClean.keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1)
  let salt₅ := DY.Spqr.spqrChainKey o2WsClean.keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1)
  let wire₁ := rawEncWire tr1Clean stA0Clean 64
  let dh_s1 := DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk (randTerm 10 32)) stA0Clean.dhs
  let c81Ck := (kdfRk o2WsClean.keys.rk dh_s1).2
  let c81'Ck := (kdfCk c81Ck).1
  let seed₈₁ := (kdfCk c81Ck).2
  let mk4 := fun s => let mk := trMsgKeys s seed₈₁
    [mk.cipherKey, mk.macKey, mk.iv, computeMac mk.macKey stA0Clean.myIk stA0Clean.peerIk wire₁]
  [o2WsClean.ek, o2WsClean.ct, rawEncOut tr1Clean stA0Clean 64] ++
  ([o2WsClean.keys.rk, o2WsClean.keys.ck, o2WsClean.keys.pqr, c81Ck, c81'Ck, randTerm tr1Clean.length 32] ++
   mk4 DY.Spqr.zeroKey ++ mk4 salt₁ ++ mk4 (salt2Clean 64 64) ++ mk4 salt₅)

private theorem bobTerms_sub_newTerms81WsClean {r : ProtocolSetup} {p : PreKeyFields}
    (hp : FitsPins r) (hp81 : parsePreKeyWire (wireAt 81) = some p) :
    [x81Clean.ek, x81Clean.ct, x81Clean.msg] ++
      bobTerms r (honestSaltsOf r ss6WsClean) p x81Clean ⊆ newTerms81WsClean := by
  have hNe : r.alice ≠ r.bob := hp.hwf.1
  obtain ⟨hp_none, _, _, _⟩ := wireAt81_fields hp81
  have hbkeys : bobKeys r p x81Clean = some o2WsClean.keys := by
    have hk := bobKeys_iniAliceOut_eq (r := r) (p := p) (tr := tr4Clean 64 64) (msgTerm := m1Clean 64) hNe hp_none
    rwa [iniAliceOut_eq_rawOut hNe] at hk
  have hs_eq := honestSaltsOf_ss6WsClean hp
  have hs1_eq : salt1Clean 64 = DY.Spqr.spqrChainKey oClean.keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1) := by
    unfold salt1Clean stA0Clean localAliceStartState coins1Clean
    exact Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.spqrSend_spqrInit_key_eq _ _ _
  have hs5_eq : salt5WsClean = DY.Spqr.spqrChainKey o2WsClean.keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1) := by
    unfold salt5WsClean stA2WsClean localAliceStartState
    exact Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.spqrSend_spqrInit_key_eq _ _ _
  let dh_s1 := DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk (randTerm 10 32)) stA0Clean.dhs
  let c81Ck := (kdfRk o2WsClean.keys.rk dh_s1).2
  let c81'Ck := (kdfCk c81Ck).1
  let seed₈₁ := (kdfCk c81Ck).2
  let wire₁ := rawEncWire tr1Clean stA0Clean 64
  have hcc : (createChain o2WsClean.keys.rk (DY.DiffieHellman.dhPk stA0Clean.dhs) (setupSecret r 2)).2 = c81Ck := by
    rw [Symbolic.BugInjection.Proofs.Common443.CompMemoInjGt.setupSecret_2 hNe,
        Symbolic.Proofs.Tests.Shared.Composed.Runs.createChain_comm o2WsClean.keys.rk stA0Clean.dhs (randTerm 10 32)]; rfl
  have hbkeys' : bobKeys r p ⟨o2WsClean.ek, o2WsClean.ct, rawEncOut tr1Clean stA0Clean 64⟩ =
      some o2WsClean.keys := by simpa only [x81Clean, m1Clean_eq_raw] using hbkeys
  have hbterms := Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBscPrefix.bobTerms_rawEncOut_ns0_eq
    (salts := honestSaltsOf r ss6WsClean) hNe hbkeys' hcc rfl rfl rfl
  intro u hu; dsimp only [x81Clean] at hu; rw [m1Clean_eq_raw, hbterms] at hu
  simp only [Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBscPrefix.bobTermsFlatMap,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at hu
  rcases hu with (rfl | rfl | rfl) | ((rfl | rfl | rfl | rfl) | (rfl | ⟨salt, hs_mem, hs_u⟩))
  all_goals try simp [newTerms81WsClean, c81Ck, dh_s1]
  rw [hs_eq] at hs_mem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs_mem
  rcases hs_u with h4 | hdec
  · rcases hs_mem with rfl | rfl | rfl | rfl
    · rcases h4 with rfl | rfl | rfl | rfl <;> simp [c81Ck, dh_s1]
    · rcases h4 with rfl | rfl | rfl | rfl <;> simp [c81Ck, dh_s1, hs1_eq]
    · rcases h4 with rfl | rfl | rfl | rfl <;> simp [c81Ck, dh_s1]
    · rcases h4 with rfl | rfl | rfl | rfl <;> simp [c81Ck, dh_s1, hs5_eq]
  · rw [List.mem_singleton.mp (symDec_symEnc_toList_sub _ _ _ _ _ hdec)]; simp

section
attribute [local irreducible] dedupCands dedupCandsAcc singleRecvTrStateCands

private theorem ws81_covers_bundle {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    (hf : CliSetupMatchesRealPinned setup (interp, realCliHooks) r)
    (hSpqr : RealSpqrSemantics S)
    (hsetup : GhostAndSemMatchSetup interp r S g) :
    let pts := plaintextTerms vis6WsClean ++ []
    let shapeFn := bscShapeFn interp S (gClean6 g) (setupTrace r0) tr1Clean (tr2Clean 64)
      (tr3Clean 64 64) (tr4Clean 64 64) tr5WsClean 64 64 64
    let baseTerms :=
      [oClean.ek, oClean.ct, rawEncOut tr1Clean stA0Clean 64,
       rawEncOut (tr2Clean 64) (stA1Clean 64) 64,
       o2WsClean.ek, o2WsClean.ct, rawEncOut tr5WsClean stA2WsClean 64,
       randTerm tr1Clean.length 32, randTerm (tr2Clean 64).length 32, randTerm tr5WsClean.length 32] ++
      setupSecrets4
    let sts : List (DY.PersistentLocalState.LocalState TRState) :=
      [⟨"alice", stA0Clean⟩, ⟨"alice", stA1Clean 64⟩, ⟨"alice", stA2Clean 64 64⟩,
       ⟨"alice", stA2WsClean⟩, ⟨"alice", stA2'WsClean⟩, ⟨"bob", stB3Clean 64 64⟩]
    ListCovers pts shapeFn newCs81
      (newTerms81WsClean.flatMap fun t => (gamma' interp S (gClean6 g) t).memo) ∧
    ListCovers pts shapeFn proxyCs81
      ((baseTerms ++ sts.flatMap trStateProxyRoots).flatMap
        fun t => (gamma' interp S (gClean6 g) t).memo) ∧
    (∀ ls ∈ sts,
      (gamma interp S (gClean6 g) (stateAnchorPair ls).1 ++
       gamma interp S (gClean6 g) (stateAnchorPair ls).2) ∈ anchorSfxs81) := by
  have hReal := hf.1.2.2
  obtain ⟨hs1, hs2⟩ := ws_s1s2_raw_pins hf hSpqr hsetup
  let pts := plaintextTerms vis6WsClean ++ []
  let shapeFn := bscShapeFn interp S (gClean6 g) (setupTrace r0) tr1Clean (tr2Clean 64)
    (tr3Clean 64 64) (tr4Clean 64 64) tr5WsClean 64 64 64
  have hNew : ListCovers pts shapeFn newCs81
      (newTerms81WsClean.flatMap fun t => (gamma' interp S (gClean6 g) t).memo) := by
    have hEq : Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBscPrefix.newTerms81Of
        (setupTrace r0) tr1Clean (tr2Clean 64) (tr4Clean 64 64) 64 64 = newTerms81WsClean := by
      unfold Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBscPrefix.newTerms81Of newTerms81WsClean
      dsimp only
      rw [rawOut_tr4_eq, rawSt0_setup_eq, ← stA1Clean_eq_encSt, tr2Clean_len]; rfl
    exact hEq ▸ Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBscPrefix.covers_newVals81 hReal hs1 hs2
  obtain ⟨hls1, hls2, hls3⟩ := Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBscPrefix.s1AliceStates_covers hs1
  obtain ⟨hls4, hls5⟩ := Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBscPrefix.s2AliceStates_covers hs1 hs2
  rw [rawSt0_setup_eq] at hls1 hls2 hls3
  rw [← stA1Clean_eq_encSt] at hls2 hls3
  rw [← stA2Clean_eq_encSt] at hls3
  rw [rawSt0_tr4_eq] at hls4 hls5
  rw [← stA2'WsClean_eq_encSt] at hls5
  have hls6 := covers_singleRecvTrStateProxyRoots (ls := ⟨"bob", stB3Clean 64 64⟩)
    (cLast := recvChainB3Clean 64 64) (partIsAlice := false) (peerIsAlice := true)
    rfl rfl rfl (.inl rfl) (.inl rfl) (.inr (.inr rfl)) hs1.serIkB hs1.serIkA
    (by change ValCovers interp S (gClean6 g) pts shapeFn vBobRk2
          (createChain stA0Clean.rk (DY.DiffieHellman.dhPk stA0Clean.dhs) (randTerm 45 32)).1
        rw [← tr3Clean_len 64 64]; exact hs2.bobRk2)
    (by change ValCovers interp S (gClean6 g) pts shapeFn vDhsBob (randTerm 45 32)
        rw [← tr3Clean_len 64 64]; exact hs2.dhsBob)
    (by change ValCovers interp S (gClean6 g) pts shapeFn vBobCks
          (createChain stA0Clean.rk (DY.DiffieHellman.dhPk stA0Clean.dhs) (randTerm 45 32)).2
        rw [← tr3Clean_len 64 64]; exact hs2.bobCks)
    hs1.sid1 hs2.spqrBob1 hs1.dhs1Pk
    (by change ValCovers interp S (gClean6 g) pts shapeFn vStA1''Cks (stA2Clean 64 64).cks
        rw [stA2Clean_eq_encSt, stA1Clean_eq_encSt]; exact hs1.stA1''Cks)
  have henc2 : ValCovers interp S (gClean6 g) pts shapeFn vEncOut2 (rawEncOut (tr2Clean 64) (stA1Clean 64) 64) := by
    rw [stA1Clean_eq_encSt]; exact hs1.encOut2
  refine ⟨hNew, Symbolic.BugInjection.Proofs.Cheval26WeakStateIdx1.RealBscPrefix.listCovers_proxy_of_sts
    (forall₂_append_ws
      (.cons hs1.ek1Pk (.cons hs1.ct1 (.cons hs1.encOut1 (.cons henc2
        (.cons hs2.ek2Pk (.cons hs2.ct2 (.cons hs2.encOut5 (.cons hs1.pt1 (.cons hs1.pt2 (.cons hs2.pt5 .nil))))))))))
      hs1.secrets4)
    (.cons hls1.2 (.cons hls2.2 (.cons hls3.2 (.cons hls4.2 (.cons hls5.2 (.cons hls6.2 .nil))))))
    (fun _ hc => List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
      (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hc))))))
    (fun cs hcs _ hc => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcs
      rcases hcs with rfl | rfl | rfl | rfl | rfl | rfl
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hc)))))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_right _ hc))))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_right _ hc)))
      · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ hc))
      · exact List.mem_append_left _ (List.mem_append_right _ hc)
      · exact List.mem_append_right _ hc),
    fun ls hls => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
      rcases hls with rfl | rfl | rfl | rfl | rfl | rfl
      · exact List.mem_append_left _ (List.mem_append_left _ hls1.1)
      · exact List.mem_append_left _ (List.mem_append_left _ hls2.1)
      · exact List.mem_append_left _ (List.mem_append_left _ hls3.1)
      · exact List.mem_append_left _ (List.mem_append_right _ hls4.1)
      · exact List.mem_append_left _ (List.mem_append_right _ hls5.1)
      · exact List.mem_append_right _ hls6.1⟩

end

theorem not_bobStartCollides_clean6_ws_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {p : PreKeyFields}
    (hf : CliSetupMatchesRealPinned setup (interp, realCliHooks) r)
    (hSpqr : RealSpqrSemantics S)
    (hsetup : GhostAndSemMatchSetup interp r S g)
    (hp81 : parsePreKeyWire (wireAt 81) = some p) :
    ¬ BobSessionStartCollidesOrImplicitRejectsOn interp r S (gClean6 g)
        tr6WsClean vis6WsClean (honestSaltsOf r ss6WsClean) p x81Clean := by
  have hp := fitsPins_of_ws hf
  have hsetup6 := ghostAndSemMatchSetup_gClean6_real hp hsetup
  have hcompat6 : DY.Libsignal.Composed.Refinement.Compat interp r S (gClean6 g) := ⟨hsetup6.1, hsetup6.2⟩
  have hNe : r.alice ≠ r.bob := hp.hwf.1
  unfold BobSessionStartCollidesOrImplicitRejectsOn; dsimp only
  rintro (h1 | hrest)
  · have hx_eq : x81Clean = Symbolic.BugInjection.Proofs.Common443.WsIdx1CensusDefs.x81Idx1
        r (setupTrace r0) tr1Clean (tr4Clean 64 64) 64 := by
      unfold x81Clean Symbolic.BugInjection.Proofs.Common443.WsIdx1CensusDefs.x81Idx1; dsimp only
      rw [iniAliceOut_eq_rawOut hNe, iniAliceStartState_eq_rawSt0 hNe hp.hb,
          encOut_self_eq_raw, rawOut_tr4_eq, rawSt0_setup_eq, ← m1Clean_eq_raw]
    rw [hx_eq] at h1
    exact not_kyberMismatchOn_x81_real hf hcompat6
      (by rw [tr4Clean_len, gamma_randTerm_nz interp S (gClean6 g) (by decide), gClean6_56]) h1
  · rw [show x81Clean.msg = m1Clean 64 from rfl, parse_m1Clean 64] at hrest
    rcases hrest with hmc | hmac
    · obtain ⟨hNew, hProxy, hAnchors⟩ := ws81_covers_bundle hf hSpqr hsetup
      refine not_memoCollisionOn_of_enum_candHsBool ?_ hNew hProxy hAnchors noCandCollision_81_cert
        (memoCollisionOn_mono_new (bobTerms_sub_newTerms81WsClean hp hp81)
          (memoCollisionOn_bobTrials_to_bobTerms (parse_m1Clean 64) hmc))
      intro u hu
      have hst_eq : storedStates r tr6WsClean = storedStates r0 tr6WsClean := by
        unfold storedStates; rw [setupTrace_eq_of_fits hp]
      unfold prefixTerms principalTerms at hu
      rw [sendTerms_vis6WsClean, plaintextTerms_vis6WsClean, hst_eq,
          storedStates_tr6WsClean_eq, storedSecrets_tr6WsClean_eq] at hu
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hu
      rcases hu with (((hsend | ⟨ls, hls, rfl⟩) | hsec) | hpt)
      · rcases hsend with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          exact Or.inl (List.mem_append_left _ (by simp [m1Clean_eq_raw, m2Clean_eq_raw, m5WsClean_eq_raw]))
      · rcases hls with rfl | rfl | rfl | rfl | rfl | rfl <;> exact Or.inr ⟨_, by simp, rfl⟩
      · exact Or.inl (List.mem_append_right _ hsec)
      · rcases hpt with rfl | rfl | rfl
        · exact Or.inl (by rw [tr1Clean_len]; simp)
        · exact Or.inl (by rw [tr2Clean_len]; simp)
        · exact Or.inl (by rw [tr5WsClean_len]; simp)
    · obtain ⟨hp_none, hp_idx, _, _⟩ := wireAt81_fields hp81
      have hkeys0 : bobKeys r p x81Clean = some o2WsClean.keys := by
        have hk := bobKeys_iniAliceOut_eq (r := r) (p := p) (tr := tr4Clean 64 64) (msgTerm := m1Clean 64) hNe hp_none
        rwa [iniAliceOut_eq_rawOut hNe] at hk
      rcases bobTrials_eq_nil_or_raw r tr6WsClean p x81Clean (msg1Clean 64) with hnil | hraw
      · rcases hmac with ⟨ctx, hctx, _⟩ | ⟨ctx, hctx, _⟩ <;> (rw [hnil] at hctx; cases hctx)
      · rw [hraw] at hmac
        have hcons_eq : consumeMessageKey (bobChain r o2WsClean.keys (msg1Clean 64)) (msg1Clean 64).counter =
            some ((kdfCk (kdfRk o2WsClean.keys.rk
              (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk (randTerm 10 32)) stA0Clean.dhs)).2).2,
              { ratchetKey := DY.DiffieHellman.dhPk stA0Clean.dhs,
                chainKey := (kdfCk (kdfRk o2WsClean.keys.rk
                  (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk (randTerm 10 32)) stA0Clean.dhs)).2).1,
                index := 1, rIdx := 2 }) := by
          unfold bobChain
          change consumeMessageKey
            { ratchetKey := DY.DiffieHellman.dhPk stA0Clean.dhs,
              chainKey := (createChain o2WsClean.keys.rk (DY.DiffieHellman.dhPk stA0Clean.dhs) (setupSecret r 2)).2,
              index := 0, rIdx := 2 } 0 = _
          rw [Symbolic.BugInjection.Proofs.Common443.CompMemoInjGt.setupSecret_2 hNe,
              Symbolic.Proofs.Tests.Shared.Composed.Runs.createChain_comm o2WsClean.keys.rk stA0Clean.dhs (randTerm 10 32)]
          rfl
        have hs5_mem : DY.Spqr.spqrChainKey o2WsClean.keys.pqr spqrA2B
            (DY.Spqr.encodeSpqrIndexTerm 1) ∈ honestSaltsOf r ss6WsClean := by
          rw [honestSaltsOf_ss6WsClean hp]
          have hs5_eq : salt5WsClean = DY.Spqr.spqrChainKey o2WsClean.keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1) := by
            unfold salt5WsClean stA2WsClean localAliceStartState
            exact Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.spqrSend_spqrInit_key_eq _ _ _
          rw [← hs5_eq]; simp
        rcases hmac with ⟨ctx, hctx, seed, hseed, own, hown, _, _, hne_all⟩ |
            ⟨ctx, hctx, seed, hseed, _, _, _, ctx0, hctx0, seed0, hseed0, hne_seed, _⟩
        · unfold Symbolic.BugInjection.Proofs.Common443.CompExcuse.bobTrialsRaw at hctx
          rw [hkeys0] at hctx; dsimp only at hctx; rw [hcons_eq] at hctx
          simp only [List.mem_singleton] at hctx; subst hctx; dsimp only at hseed hown
          injection hseed with hseed_eq; subst hseed_eq
          have hspqrIdx_eq : DY.Libsignal.Composed.Refinement.spqrIdx p = 1 := hp_idx.trans spqrIdx81Fast_eq
          rw [hspqrIdx_eq] at hown
          rcases hrecv : DY.Spqr.spqrRecv (DY.Spqr.spqrInit o2WsClean.keys.pqr spqrB2A) (msg1Clean 64).pqRatchet 1 with _ | ⟨st', own'⟩
          · rw [hrecv] at hown; cases hown
          · rw [hrecv] at hown; simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hown
            subst hown; have hown_eq := spqrRecv_init_b2a_snd (by decide) hrecv
            subst hown_eq; exact hne_all _ hs5_mem rfl
        · unfold Symbolic.BugInjection.Proofs.Common443.CompExcuse.bobTrialsRaw at hctx hctx0
          rw [hkeys0] at hctx hctx0; dsimp only at hctx hctx0; rw [hcons_eq] at hctx hctx0
          simp only [List.mem_singleton] at hctx hctx0; subst hctx hctx0; dsimp only at hseed hseed0
          injection hseed with hs1; injection hseed0 with hs2; exact hne_seed (hs1 ▸ hs2 ▸ rfl)

theorem not_kyberMismatchOn_c2_gClean6_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {p : PreKeyFields}
    (hf : CliSetupMatchesRealPinned setup (interp, realCliHooks) r)
    (hsetup : GhostAndSemMatchSetup interp r S g) :
    ¬ DY.Libsignal.Composed.Refinement.KyberMismatchOn interp r S (gClean6 g) p
        ⟨oClean.ek, oClean.ct, m2Clean 64 64⟩ := by
  have hp := fitsPins_of_ws hf
  have hsetup6 := ghostAndSemMatchSetup_gClean6_real hp hsetup
  have hent1_g : gamma interp S (gClean6 g) (randTerm ((setupTrace r0).length + 1) 32) = compKyberE1 := by
    rw [setupTrace_r0_len, gamma_randTerm_nz interp S (gClean6 g) (by decide), gClean6_σ_lt55 g (by omega)]
    change Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.dagBytes 69 = compKyberE1; decide +kernel
  have hct_eq : oClean.ct =
      (Symbolic.BugInjection.Proofs.Common443.WsIdx1CensusDefs.x40Idx1 r (setupTrace r0) tr1Clean (tr2Clean 64) 64 64).ct := by
    dsimp only [Symbolic.BugInjection.Proofs.Common443.WsIdx1CensusDefs.x40Idx1]
    rw [iniAliceOut_eq_rawOut hp.hwf.1]; rfl
  rintro ⟨eTerm, c', s', hct, heTerm, hpct, henc', hndec'⟩
  exact not_kyberMismatchOn_x40_real (tr₁ := setupTrace r0) (tr₂ := tr1Clean) (tr₃ := tr2Clean 64)
    (cl₁ := 64) (cl₂ := 64) hf ⟨hsetup6.1, hsetup6.2⟩ hent1_g
    ⟨eTerm, c', s', hct_eq.symm.trans hct, heTerm, hpct, henc', hndec'⟩

section
open DY.Libsignal.Composed.Refinement
  (concretizeAll concretizeConcat concretizeDh concretizeDhPk concretizeKdf concretizeKemEncap
   concretizeKemPk concretizeKemRej concretizeKemSS concretizeLit concretizeRandom concretizeSign
   concretizeSpqrChainKey concretizeSpqrInit concretizeSpqrRecvKey concretizeSpqrRecvState
   concretizeSpqrSendKey concretizeSpqrSendMsg concretizeSpqrSendState concretizeSym
   concretizeTrWire concretizeTrunc concretizeVariant concretizeVk node opaqueNode)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesInd (composedBytes_ind)

private theorem memo_entry_self (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost) (t : DY.Bytes) :
    ∀ y ∈ (gamma' i S g t).memo, y.2.1 = (gamma' i S g y.1).shape ∧ y.2.2 = (gamma' i S g y.1).bytes := by
  let P (u : DY.Bytes) := ∀ y ∈ (gamma' i S g u).memo, y.2.1 = (gamma' i S g y.1).shape ∧ y.2.2 = (gamma' i S g y.1).bytes
  have hN : ∀ {u bs sh} {kids : List DY.Bytes}, gamma' i S g u = node bs u sh (kids.map (gamma' i S g)) → (∀ k ∈ kids, P k) → P u := by
    intro u bs sh kids hr hk y hy; rw [hr] at hy; simp only [node, List.mem_cons, List.mem_flatMap, List.mem_map] at hy
    rcases hy with rfl | ⟨_, ⟨k, hkm, rfl⟩, hyk⟩
    · rw [hr]; exact ⟨rfl, rfl⟩
    · exact hk k hkm y hyk
  have hO : ∀ {u bs} {kids : List DY.Bytes}, gamma' i S g u = opaqueNode bs (kids.map (gamma' i S g)) → (∀ k ∈ kids, P k) → P u := by
    intro u bs kids hr hk y hy; rw [hr] at hy; simp only [opaqueNode, List.mem_flatMap, List.mem_map] at hy
    obtain ⟨_, ⟨k, hkm, rfl⟩, hyk⟩ := hy; exact hk k hkm y hyk
  have hk0 : ∀ k ∈ ([] : List DY.Bytes), P k := fun _ h => nomatch h
  have hk1 : ∀ {a}, P a → ∀ k ∈ [a], P k := fun h _ hk => List.mem_singleton.mp hk ▸ h
  have hk2 : ∀ {a b}, P a → P b → ∀ k ∈ [a, b], P k := fun ha hb _ hk => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl <;> assumption
  have hk3 : ∀ {a b c}, P a → P b → P c → ∀ k ∈ [a, b, c], P k := fun ha hb hc _ hk => by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk; rcases hk with rfl | rfl | rfl <;> assumption
  refine composedBytes_ind (P := P) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro x; have h := DY.Bytes.rec_eq (concretizeRandom g) (concretizeAll i S g) x; change gamma' i S g x.pack = _ at h
    dsimp only [concretizeRandom] at h; split at h
    · intro y hy; rw [h] at hy; cases hy
    · exact hN (kids := []) h hk0
  · intro x; exact hN (kids := []) (DY.Bytes.rec_eq concretizeLit (concretizeAll i S g) x) hk0
  · intro x h1 h2; exact hN (kids := [x.lhs, x.rhs]) (DY.Bytes.rec_eq concretizeConcat (concretizeAll i S g) x) (hk2 h1 h2)
  · intro x h1; exact hN (kids := [x.sk]) (DY.Bytes.rec_eq (concretizeDhPk i) (concretizeAll i S g) x) (hk1 h1)
  · intro x h1 h2; exact hN (kids := [x.pk, x.sk]) (DY.Bytes.rec_eq (concretizeDh i) (concretizeAll i S g) x) (hk2 h1 h2)
  · intro x h1 h2; exact hN (kids := [x.salt, x.ikm]) (DY.Bytes.rec_eq (concretizeKdf i) (concretizeAll i S g) x) (hk2 h1 h2)
  · intro x h1 h2 h3; exact hN (kids := [x.key, x.iv, x.msg]) (DY.Bytes.rec_eq (concretizeSym i) (concretizeAll i S g) x) (hk3 h1 h2 h3)
  · intro x h1; exact hN (kids := [x.input]) (DY.Bytes.rec_eq concretizeTrunc (concretizeAll i S g) x) (hk1 h1)
  · intro x h1; exact hN (kids := [x.key]) (DY.Bytes.rec_eq (concretizeVariant i) (concretizeAll i S g) x) (hk1 h1)
  · intro x h1; exact hO (kids := [x.sk]) (DY.Bytes.rec_eq (concretizeKemPk S) (concretizeAll i S g) x) (hk1 h1)
  · intro x h1 h2; have h := DY.Bytes.rec_eq (concretizeKemEncap i) (concretizeAll i S g) x; change gamma' i S g x.pack = _ at h
    dsimp only [concretizeKemEncap] at h; split at h
    · exact hN (kids := [x.pk, x.entropy]) h (hk2 h1 h2)
    · exact hO (kids := [x.pk, x.entropy]) h (hk2 h1 h2)
  · intro x h1 h2; have h := DY.Bytes.rec_eq (concretizeKemSS i S) (concretizeAll i S g) x; change gamma' i S g x.pack = _ at h
    dsimp only [concretizeKemSS] at h; split at h
    · exact hN (kids := [x.pk, x.entropy]) h (hk2 h1 h2)
    · exact hO (kids := [x.pk, x.entropy]) h (hk2 h1 h2)
  · intro x h1 h2; exact hN (kids := [x.sk, x.cipher]) (DY.Bytes.rec_eq (concretizeKemRej S) (concretizeAll i S g) x) (hk2 h1 h2)
  · intro x h1; exact hO (kids := [x.sk]) (DY.Bytes.rec_eq (concretizeVk S) (concretizeAll i S g) x) (hk1 h1)
  · intro x h1 h2 h3; exact hO (kids := [x.sk, x.nonce, x.msg]) (DY.Bytes.rec_eq (concretizeSign S) (concretizeAll i S g) x) (hk3 h1 h2 h3)
  · intro x h1 h2; exact hO (kids := [x.authKey, x.params]) (DY.Bytes.rec_eq (concretizeSpqrInit S) (concretizeAll i S g) x) (hk2 h1 h2)
  · intro x h1 h2; exact hO (kids := [x.st, x.coins]) (DY.Bytes.rec_eq (concretizeSpqrSendState S) (concretizeAll i S g) x) (hk2 h1 h2)
  · intro x h1 h2; exact hO (kids := [x.st, x.coins]) (DY.Bytes.rec_eq (concretizeSpqrSendKey S) (concretizeAll i S g) x) (hk2 h1 h2)
  · intro x h1 h2; exact hO (kids := [x.st, x.coins]) (DY.Bytes.rec_eq (concretizeSpqrSendMsg S) (concretizeAll i S g) x) (hk2 h1 h2)
  · intro x h1 h2; exact hO (kids := [x.st, x.msg]) (DY.Bytes.rec_eq (concretizeSpqrRecvState S) (concretizeAll i S g) x) (hk2 h1 h2)
  · intro x h1 h2; exact hO (kids := [x.st, x.msg]) (DY.Bytes.rec_eq (concretizeSpqrRecvKey S) (concretizeAll i S g) x) (hk2 h1 h2)
  · intro x h1 h2 h3; exact hO (kids := [x.authKey, x.params, x.idx]) (DY.Bytes.rec_eq (concretizeSpqrChainKey S) (concretizeAll i S g) x) (hk3 h1 h2 h3)
  · intro x h1 h2 h3; exact hN (kids := [x.senderRatchetKey, x.ciphertext, x.pqRatchet]) (DY.Bytes.rec_eq (concretizeTrWire g) (concretizeAll i S g) x) (hk3 h1 h2 h3)
end

private theorem ws81_cov_parts {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {p : PreKeyFields}
    (hf : CliSetupMatchesRealPinned setup (interp, realCliHooks) r)
    (hSpqr : RealSpqrSemantics S)
    (hsetup : GhostAndSemMatchSetup interp r S g)
    (hp81 : parsePreKeyWire (wireAt 81) = some p) :
    let pts := plaintextTerms vis6WsClean ++ []
    let shapeFn := bscShapeFn interp S (gClean6 g) (setupTrace r0) tr1Clean (tr2Clean 64)
      (tr3Clean 64 64) (tr4Clean 64 64) tr5WsClean 64 64 64
    ListCovers pts shapeFn (newCs81 ++ proxyCs81)
      (([x81Clean.ek, x81Clean.ct, x81Clean.msg] ++
          (bobTrials r tr6WsClean p x81Clean (msg1Clean 64)).flatMap
            (trialTerms (honestSaltsOf r ss6WsClean) (msg1Clean 64))).flatMap
        fun t => (gamma' interp S (gClean6 g) t).memo) ∧
    ListCovers pts shapeFn (newCs81 ++ proxyCs81)
      ((((vis6WsClean.filter (·.kind == .send)).flatMap (·.terms)) ++
        (storedStates r tr6WsClean).flatMap trStateProxyRoots ++
        storedSecrets tr6WsClean ++
        plaintextTerms vis6WsClean).flatMap fun t => (gamma' interp S (gClean6 g) t).memo) ∧
    (∀ ls ∈ storedStates r tr6WsClean,
      (gamma interp S (gClean6 g) (stateAnchorPair ls).1 ++
       gamma interp S (gClean6 g) (stateAnchorPair ls).2) ∈ anchorSfxs81) := by
  have hp := fitsPins_of_ws hf
  obtain ⟨hNew81, hProxy81, hAnchors81⟩ := ws81_covers_bundle hf hSpqr hsetup
  have hsub_new : [x81Clean.ek, x81Clean.ct, x81Clean.msg] ++
      (bobTrials r tr6WsClean p x81Clean (msg1Clean 64)).flatMap
        (trialTerms (honestSaltsOf r ss6WsClean) (msg1Clean 64)) ⊆ newTerms81WsClean :=
    List.Subset.trans (List.append_subset.mpr ⟨List.subset_append_left _ _,
      List.Subset.trans (bobTrials_flatMap_trialTerms_sub_bobTerms r tr6WsClean
        (honestSaltsOf r ss6WsClean) p x81Clean (parse_m1Clean 64)) (List.subset_append_right _ _)⟩)
      (bobTerms_sub_newTerms81WsClean hp hp81)
  have hst_eq : storedStates r tr6WsClean = storedStates r0 tr6WsClean := by
    unfold storedStates; rw [setupTrace_eq_of_fits hp]
  refine ⟨fun y hy => ?_, fun y hy => ?_, fun ls hls => ?_⟩
  · obtain ⟨t, ht, hyt⟩ := List.mem_flatMap.mp hy
    exact listCovers_mono (List.subset_append_left newCs81 proxyCs81) hNew81 y (List.mem_flatMap.mpr ⟨t, hsub_new ht, hyt⟩)
  · obtain ⟨t, ht, hyt⟩ := List.mem_flatMap.mp hy
    rw [sendTerms_vis6WsClean, hst_eq, storedStates_tr6WsClean_eq, storedSecrets_tr6WsClean_eq, plaintextTerms_vis6WsClean] at ht
    refine listCovers_mono (List.subset_append_right newCs81 proxyCs81) hProxy81 y (List.mem_flatMap.mpr ⟨t, ?_, hyt⟩)
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_flatMap] at ht ⊢
    rcases ht with (((hsend | ⟨ls, hls, htp⟩) | hsec) | hpt)
    · rcases hsend with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact Or.inl (Or.inl (by simp [m1Clean_eq_raw, m2Clean_eq_raw, m5WsClean_eq_raw]))
    · refine Or.inr ⟨ls, ?_, htp⟩; rcases hls with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
    · exact Or.inl (Or.inr hsec)
    · rcases hpt with rfl | rfl | rfl
      · exact Or.inl (Or.inl (by rw [tr1Clean_len]; simp))
      · exact Or.inl (Or.inl (by rw [tr2Clean_len]; simp))
      · exact Or.inl (Or.inl (by rw [tr5WsClean_len]; simp))
  · rw [hst_eq, storedStates_tr6WsClean_eq] at hls
    refine hAnchors81 ls ?_; simp only [List.mem_cons, List.not_mem_nil, or_false] at hls ⊢
    rcases hls with rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem extraLeavesDisjoint_ev6_ws_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {p : PreKeyFields}
    (hf : CliSetupMatchesRealPinned setup (interp, realCliHooks) r)
    (hSpqr : RealSpqrSemantics S)
    (hsetup : GhostAndSemMatchSetup interp r S g)
    (hp81 : parsePreKeyWire (wireAt 81) = some p) :
    ExtraLeavesDisjoint interp r S (gClean6 g) tr6WsClean vis6WsClean
      ([x81Clean.ek, x81Clean.ct, x81Clean.msg] ++
        (bobTrials r tr6WsClean p x81Clean (msg1Clean 64)).flatMap
          (trialTerms (honestSaltsOf r ss6WsClean) (msg1Clean 64)))
      (shiftExtraLeavesKg keygenSetup false) := by
  obtain ⟨hNew, hProxy, hAnchors⟩ := ws81_cov_parts hf hSpqr hsetup hp81
  refine extraLeavesDisjoint_of_bytesBool ?_ ?_ ?_ ?_ ?_ ws81Extra_cert
  · intro y hy; obtain ⟨c, hc, hcov⟩ := hNew y hy
    refine ⟨List.mem_map.mpr ⟨c, hc, hcov.1⟩, fun hinj =>
      List.mem_map.mpr ⟨c, List.mem_filter.mpr ⟨hc, ?_⟩, hcov.1⟩⟩
    rw [hcov.2.1 hinj, Bool.true_and, Bool.not_eq_true']
    by_cases h41 : (c.shapeTag == 41 && c.bytes.length == 1) = true
    · exfalso; simp only [Bool.and_eq_true, beq_iff_eq] at h41
      obtain ⟨htag, hlen1⟩ := h41
      have hsh : y.2.1 = randTerm ((tr2Clean 64).length + 1) 64 := by
        have h := hcov.2.2.1 (by omega); rw [htag] at h; exact h
      obtain ⟨t, _, hmy⟩ := List.mem_flatMap.mp hy
      obtain ⟨hysh, hybs⟩ := memo_entry_self interp S (gClean6 g) t y hmy
      have hy1 := (Symbolic.Swarm.CREF.Stage1Kyber.shape_eq_randTerm_iff interp S (gClean6 g) y.1 (by decide)).mp (hysh ▸ hsh)
      have hbs64 : y.2.2.length = 64 := by
        rw [hybs, hy1, tr2Clean_len 64]
        change (gamma interp S (gClean6 g) (randTerm (38 + 1) 64)).length = 64
        rw [gamma_randTerm_nz interp S (gClean6 g) (by decide), gClean6_σ_lt55 g (by omega)]
        change (Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.ev2.coins.take 64).length = 64; decide +kernel
      rw [← hcov.1, hlen1] at hbs64; exact absurd hbs64 (by decide)
    · exact Bool.eq_false_iff.mpr h41
  · intro t ht y hy; obtain ⟨c, hc, hcov⟩ := hProxy y (List.mem_flatMap.mpr ⟨t, by simp [ht], hy⟩)
    exact List.mem_map.mpr ⟨c, hc, hcov.1⟩
  · intro ls hls; refine ⟨fun p hp y hy => ?_, hAnchors ls hls⟩
    obtain ⟨c, hc, hcov⟩ := hProxy y (List.mem_flatMap.mpr ⟨p, by
      simp only [List.mem_append, List.mem_flatMap]; exact Or.inl (Or.inl (Or.inr ⟨ls, hls, hp⟩)), hy⟩)
    exact List.mem_map.mpr ⟨c, hc, hcov.1⟩
  · intro t ht y hy; obtain ⟨c, hc, hcov⟩ := hProxy y (List.mem_flatMap.mpr ⟨t, by simp [ht], hy⟩)
    exact Or.inl (List.mem_map.mpr ⟨c, hc, hcov.1⟩)
  · intro t ht y hy; obtain ⟨c, hc, hcov⟩ := hProxy y (List.mem_flatMap.mpr ⟨t, by simp [ht], hy⟩)
    exact List.mem_map.mpr ⟨c, hc, hcov.1⟩

theorem dhKeysDisjoint_ev6_ws_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {p : PreKeyFields}
    (hf : CliSetupMatchesRealPinned setup (interp, realCliHooks) r)
    (hSpqr : RealSpqrSemantics S)
    (hsetup : GhostAndSemMatchSetup interp r S g)
    (hp81 : parsePreKeyWire (wireAt 81) = some p) :
    DhKeysDisjoint interp r S (gClean6 g) tr6WsClean vis6WsClean
      ([x81Clean.ek, x81Clean.ct, x81Clean.msg] ++
        (bobTrials r tr6WsClean p x81Clean (msg1Clean 64)).flatMap
          (trialTerms (honestSaltsOf r ss6WsClean) (msg1Clean 64)))
      (shiftExtraLeavesKg keygenSetup false) dhKeysWs8 := by
  have hReal := hf.1.2.2; have hp := fitsPins_of_ws hf
  have hb := cleanTmplBundle_of_fits (pts := cleanPts) hf.1.2.1 hReal hSpqr hp hsetup (by simp) (by simp)
  obtain ⟨hNew, hProxy, hAnchors⟩ := ws81_cov_parts hf hSpqr hsetup hp81
  obtain ⟨hDhAll, hDhSelf, hDhEx⟩ := ws81DhCerts
  let pts := plaintextTerms vis6WsClean ++ []
  let shapeFn := bscShapeFn interp S (gClean6 g) (setupTrace r0) tr1Clean (tr2Clean 64)
    (tr3Clean 64 64) (tr4Clean 64 64) tr5WsClean 64 64 64
  have mkDhCov : ∀ {s : DY.Bytes} {tag : Nat} {bs skBs : HwBytes},
      ({ shapeTag := tag, ai := true, isPt := false, bytes := bs } : CandEntry) ∈ dhCandsWs8 →
      gamma interp S (gClean6 g) s = skBs → skBs.length = 32 → x25519PubBytesFast skBs = bs →
      (tag ≠ 0 → (gamma' interp S (gClean6 g) (DY.DiffieHellman.dhPk s)).shape = shapeFn tag) →
      ∃ c ∈ dhCandsWs8, c.ai = true ∧ c.isPt = false ∧
        EntryCovered pts shapeFn c (DY.DiffieHellman.dhPk s, (gamma' interp S (gClean6 g) (DY.DiffieHellman.dhPk s)).shape,
          gamma interp S (gClean6 g) (DY.DiffieHellman.dhPk s)) := fun hmem hγ hlen hpub hsh =>
    ⟨_, hmem, rfl, rfl, by rw [gamma_dhPk_real S (gClean6 g) hReal (hγ ▸ hlen), hγ, hpub],
     fun _ => rfl, hsh, fun h => Bool.noConfusion h⟩
  have hDhCov : ∀ s ∈ dhKeysWs8,
      ∃ c ∈ dhCandsWs8, c.ai = true ∧ c.isPt = false ∧
        EntryCovered pts shapeFn c (DY.DiffieHellman.dhPk s, (gamma' interp S (gClean6 g) (DY.DiffieHellman.dhPk s)).shape,
          gamma interp S (gClean6 g) (DY.DiffieHellman.dhPk s)) := by
    intro s hs; simp only [dhKeysWs8, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact mkDhCov (tag := 5) (bs := ikAPkCert) (by unfold dhCandsWs8; simp)
        (by rw [gamma_gClean6_eq_gClean interp S g (agreesG6_randTerm (by decide)), hb.ikASk.1]; decide +kernel)
        (by decide +kernel) ikAPkCert_eq (fun _ => rfl)
    · exact mkDhCov (tag := 6) (bs := ikBPkCert) (by unfold dhCandsWs8; simp)
        (by rw [gamma_gClean6_eq_gClean interp S g (agreesG6_randTerm (by decide)), hb.ikBSk.1]; decide +kernel)
        (by decide +kernel) ikBPkCert_eq (fun _ => rfl)
    · exact mkDhCov (tag := 7) (bs := spkBPkCert) (by unfold dhCandsWs8; simp)
        (by rw [gamma_gClean6_eq_gClean interp S g (agreesG6_randTerm (by decide)), hb.spkBSk.1]; decide +kernel)
        (by decide +kernel) spkBPkCert_eq (fun _ => rfl)
    · exact mkDhCov (tag := 11) (bs := ek1PkCert) (by unfold dhCandsWs8; simp)
        (by rw [gamma_randTerm_nz interp S (gClean6 g) (by decide), gClean6_σ_lt55 g (by decide)]
            change Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.dagBytes 67 = rng1Fast; decide +kernel)
        (by decide +kernel) ek1PkCert_eq (fun _ => by dsimp only [shapeFn, bscShapeFn, aliceSessionShapeAt]; rw [setupTrace_r0_len]; rfl)
    · exact mkDhCov (tag := 22) (bs := dhs1PkCert) (by unfold dhCandsWs8; simp)
        (by rw [gamma_randTerm_nz interp S (gClean6 g) (by decide), gClean6_σ_lt55 g (by decide)]
            change Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.dagBytes 72 = rng34Fast; decide +kernel)
        (by decide +kernel) dhs1PkCert_eq (fun _ => by dsimp only [shapeFn, bscShapeFn, aliceSessionShapeAt]; rw [setupTrace_r0_len]; rfl)
    · exact mkDhCov (tag := 63) (bs := dhsBobPkCert) (by unfold dhCandsWs8; simp)
        (by unfold Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.dhsBClean
            rw [gamma_randTerm_nz interp S (gClean6 g) (by decide), gClean6_σ_lt55 g (by decide)]
            change Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay.dagBytes 127 = rng41Fast; decide +kernel)
        (by decide +kernel) dhsBobPkCert_eq (fun _ => by dsimp only [shapeFn, bscShapeFn]; rw [tr3Clean_len]; rfl)
    · exact mkDhCov (tag := 69) (bs := ek2PkCert) (by unfold dhCandsWs8; simp)
        (by rw [gamma_randTerm_nz interp S (gClean6 g) (by decide), gClean6_55])
        (by decide +kernel) ek2PkCert_eq (fun _ => by dsimp only [shapeFn, bscShapeFn, aliceSessionShapeAt]; rw [tr4Clean_len]; rfl)
    · exact mkDhCov (tag := 80) (bs := dhs2PkCert) (by unfold dhCandsWs8; simp)
        (by rw [gamma_randTerm_nz interp S (gClean6 g) (by decide), gClean6_57])
        (by decide +kernel) dhs2PkCert_eq (fun _ => by dsimp only [shapeFn, bscShapeFn, aliceSessionShapeAt]; rw [tr4Clean_len]; rfl)
  have hDisj : ∀ c ∈ dhCandsWs8, c.ai = true →
      (∀ e ∈ shiftExtraLeavesKg keygenSetup false, ¬ List.IsSuffix e.2.2 c.bytes) ∧
      (∀ sfx ∈ anchorSfxs81, ¬ List.IsSuffix sfx c.bytes) ∧
      c.bytes.length ≠ 1 ∧ (∀ lb ∈ shiftPqxdhSerNameBytes, c.bytes ≠ lb) := by
    intro c hc hai; have hb' := hDhEx; unfold shiftExtraLeavesDisjointBool at hb'
    simp only [Bool.and_eq_true] at hb'
    have h1 := List.all_eq_true.mp hb'.2 c hc
    simp only [hai, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h1
    refine ⟨fun e he hsub => ?_, fun sfx hsfx hsub => ?_,
      bne_iff_ne.mp h1.1.2, fun lb hlb => bne_iff_ne.mp (List.all_eq_true.mp h1.2 lb hlb)⟩
    · have h2 := List.all_eq_true.mp h1.1.1.1 e he; obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsub
      rw [decide_eq_true hlen, Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne] at h2; exact h2 hdrop
    · have h2 := List.all_eq_true.mp h1.1.1.2 sfx hsfx; obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsub
      rw [decide_eq_true hlen, Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne] at h2; exact h2 hdrop
  have hShapeEq : ∀ {c₁ c₂ : CandEntry} {x₁ x₂ : DY.Bytes × DY.Bytes × HwBytes},
      c₁.ai = true → c₁.isPt = false → EntryCovered pts shapeFn c₁ x₁ → EntryCovered pts shapeFn c₂ x₂ →
      x₁.2.2 = x₂.2.2 → candPairSafe c₁ c₂ = true → x₁.2.1 = x₂.2.1 := by
    intro c₁ c₂ x₁ x₂ hai₁ hnpt₁ hc₁ hc₂ hbytes hsafe; unfold candPairSafe at hsafe
    simp only [hai₁, hnpt₁, Bool.not_true, Bool.false_and, Bool.and_false, Bool.or_false,
      Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne, Nat.beq_eq,
      decide_eq_true_eq] at hsafe
    rcases hsafe with hne | ⟨hnz, htag⟩
    · exact absurd (hc₁.1.trans (hbytes.trans hc₂.1.symm)) hne
    · exact (hc₁.2.2.1 hnz).trans (htag ▸ (hc₂.2.2.1 (htag ▸ hnz)).symm)
  refine ⟨fun s hs y hy hbytes => ?_, fun s₁ hs₁ s₂ hs₂ hbytes => ?_, fun s hs => ?_⟩
  · obtain ⟨c₁, hc₁, hai₁, hnpt₁, hcov₁⟩ := hDhCov s hs; rw [List.flatMap_append] at hy
    rcases List.mem_append.mp hy with hy_pref | hy_new
    · obtain ⟨t, ht, hmy⟩ := List.mem_flatMap.mp hy_pref
      dsimp only [prefixTerms, principalTerms] at ht; simp only [List.mem_append, List.mem_map] at ht
      rcases ht with ((hsend | ⟨ls, hls, rfl⟩) | hsec) | hpt
      · obtain ⟨c₂, hc₂, hcov₂⟩ := hProxy y (List.mem_flatMap.mpr ⟨t, by simp [hsend], hmy⟩)
        exact hShapeEq hai₁ hnpt₁ hcov₁ hcov₂ hbytes (hDhAll c₁ hc₁ c₂ hc₂)
      · rcases serialize_localTR_memo interp S (gClean6 g) ls hmy with ⟨q, hq, hmq⟩ | ⟨_, hsfx⟩
        · obtain ⟨c₂, hc₂, hcov₂⟩ := hProxy y (List.mem_flatMap.mpr ⟨q, by
            simp only [List.mem_append, List.mem_flatMap]; exact Or.inl (Or.inl (Or.inr ⟨ls, hls, hq⟩)), hmq⟩)
          exact hShapeEq hai₁ hnpt₁ hcov₁ hcov₂ hbytes (hDhAll c₁ hc₁ c₂ hc₂)
        · have hno := (hDisj c₁ hc₁ hai₁).2.1 _ (hAnchors ls hls); rw [hcov₁.1, hbytes] at hno; exact absurd hsfx hno
      · obtain ⟨c₂, hc₂, hcov₂⟩ := hProxy y (List.mem_flatMap.mpr ⟨t, by simp [hsec], hmy⟩)
        exact hShapeEq hai₁ hnpt₁ hcov₁ hcov₂ hbytes (hDhAll c₁ hc₁ c₂ hc₂)
      · obtain ⟨c₂, hc₂, hcov₂⟩ := hProxy y (List.mem_flatMap.mpr ⟨t, by simp [hpt], hmy⟩)
        exact hShapeEq hai₁ hnpt₁ hcov₁ hcov₂ hbytes (hDhAll c₁ hc₁ c₂ hc₂)
    · obtain ⟨c₂, hc₂, hcov₂⟩ := hNew y hy_new; exact hShapeEq hai₁ hnpt₁ hcov₁ hcov₂ hbytes (hDhAll c₁ hc₁ c₂ hc₂)
  · obtain ⟨c₁, hc₁, hai₁, hnpt₁, hcov₁⟩ := hDhCov s₁ hs₁; obtain ⟨c₂, hc₂, _, _, hcov₂⟩ := hDhCov s₂ hs₂
    exact hShapeEq hai₁ hnpt₁ hcov₁ hcov₂ hbytes (hDhSelf c₁ hc₁ c₂ hc₂)
  · obtain ⟨c₁, hc₁, hai₁, _, hcov₁⟩ := hDhCov s hs; obtain ⟨h1, h2, h3, h4⟩ := hDisj c₁ hc₁ hai₁
    rw [hcov₁.1] at h1 h2 h3 h4; exact ⟨h1, fun ls hls => h2 _ (hAnchors ls hls), h3, h4⟩

/-! ## 7. Structural `ShiftTermOk` & `DhFlipKeysOk (· ∈ dhKeysWs8)` for Call 6 -/

private def newTerms81Pure : List DY.Bytes :=
  let salt₁ := DY.Spqr.spqrChainKey o1Pure.keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1)
  let salt₅ := DY.Spqr.spqrChainKey o2WsPure.keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1)
  let dh_s1 := DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk (randTerm 10 32)) stA0Pure.dhs
  let c81Ck := (kdfRk o2WsPure.keys.rk dh_s1).2
  let seed₈₁ := (kdfCk c81Ck).2
  let mk4 := fun s => let mk := trMsgKeys s seed₈₁
    [mk.cipherKey, mk.macKey, mk.iv, computeMac mk.macKey stA0Pure.myIk stA0Pure.peerIk msg1Pure.wire]
  [o2WsPure.ek, o2WsPure.ct, m1Pure] ++
  ([o2WsPure.keys.rk, o2WsPure.keys.ck, o2WsPure.keys.pqr, c81Ck, (kdfCk c81Ck).1, randTerm 31 32] ++
   mk4 DY.Spqr.zeroKey ++ mk4 salt₁ ++ mk4 salt2Pure ++ mk4 salt₅)

private theorem newTerms81WsClean_eq_pure : newTerms81WsClean = newTerms81Pure := by
  have hw1 : rawEncWire tr1Clean stA0Clean 64 = msg1Pure.wire := by
    rw [← msg1_eq_pure]; unfold rawEncWire msg1Clean Symbolic.Proofs.Tests.Shared.Composed.Runs.encSig salt1Clean coins1Clean
    rw [tr1Clean_len]
  unfold newTerms81WsClean newTerms81Pure; dsimp only
  rw [← m1Clean_eq_raw, m1_eq_pure, hw1, o1_eq_pure, stA0_eq_pure, o2WsClean_eq_pure, salt2_eq_pure, tr1Clean_len]

private abbrev BothOkWs6 := BugInjection.Proofs.Binary.NodesMemoCommon.ShiftBothOk (· ∈ dhKeysWs8)

private theorem bothOk_ws6_bundle :
    BothOkWs6 o1Pure.ek ∧ BothOkWs6 o1Pure.ct ∧ BothOkWs6 o1Pure.keys.pqr ∧
    BothOkWs6 stA0Pure.myIk ∧ BothOkWs6 stA0Pure.peerIk ∧
    BothOkWs6 msg1Pure.wire ∧ BothOkWs6 m1Pure ∧ BothOkWs6 salt2Pure ∧ BothOkWs6 m2Pure ∧
    BothOkWs6 o2WsPure.ek ∧ BothOkWs6 o2WsPure.ct ∧
    BothOkWs6 o2WsPure.keys.rk ∧ BothOkWs6 o2WsPure.keys.ck ∧ BothOkWs6 o2WsPure.keys.pqr ∧
    BothOkWs6 stA2WsPure.myIk ∧ BothOkWs6 stA2WsPure.peerIk ∧
    BothOkWs6 stA2WsPure.rk ∧ BothOkWs6 stA2WsPure.dhs ∧ BothOkWs6 stA2WsPure.cks ∧
    BothOkWs6 stA2'WsPure.cks ∧ BothOkWs6 stA2WsPure.sid ∧
    BothOkWs6 stA2WsPure.spqr ∧ BothOkWs6 stA2'WsPure.spqr ∧
    BothOkWs6 o2WsPure.spk ∧ BothOkWs6 m5WsPure := by
  open BugInjection.Proofs.Binary.NodesMemoCommon in
  have hr : ∀ {t s}, (t = 0 ∨ t = 5 ∨ t = 10 ∨ 18 ≤ t) → BothOkWs6 (randTerm t s) := fun h => shiftBothOk_rand (by omega)
  have h0 : BothOkWs6 ikASkClean := hr (by decide)
  have h5 : BothOkWs6 ikBSkClean := hr (by decide)
  have h10 : BothOkWs6 spkBSkClean := hr (by decide)
  have h22 := hr (t := 22) (s := 32) (by decide)
  have h24 := hr (t := 24) (s := 32) (by decide)
  have h55 := hr (t := 55) (s := 32) (by decide)
  have h57 := hr (t := 57) (s := 32) (by decide)
  have hmyIk : BothOkWs6 stA0Pure.myIk := shiftBothOk_serializedIk (shiftBothOk_dhPk h0)
  have hpeerIk : BothOkWs6 stA0Pure.peerIk := shiftBothOk_serializedIk (shiftBothOk_dhPk h5)
  have hdh1 := shiftBothOk_agree_rand h10 h0 (by simp [dhKeysWs8, spkBSkClean]) (by simp [dhKeysWs8, ikASkClean])
  have mkPqxdh : ∀ {ekTs entTs : Nat} (hek : BothOkWs6 (randTerm ekTs 32)) (hent : BothOkWs6 (randTerm entTs 32)),
      randTerm ekTs 32 ∈ dhKeysWs8 →
      let ct := (DY.PQKem.kemEncap pqpkBClean (randTerm entTs 32)).1
      let keys := DY.Libsignal.PQXDH.pqxdhKdf (DY.Libsignal.PQXDH.pqxdhIkm
        (DY.Libsignal.PQXDH.agree spkBPkClean ikASkClean)
        (DY.Libsignal.PQXDH.agree ikBPkClean (randTerm ekTs 32))
        (DY.Libsignal.PQXDH.agree spkBPkClean (randTerm ekTs 32))
        none (DY.PQKem.kemEncap pqpkBClean (randTerm entTs 32)).2)
      BothOkWs6 ct ∧ BothOkWs6 keys.rk ∧ BothOkWs6 keys.ck ∧ BothOkWs6 keys.pqr := by
    intro ekTs entTs hek hent hinEk
    have hkem := shiftBothOk_kemEncap (P := (· ∈ dhKeysWs8)) shiftBothOk_kemPk_16 hent
    have hkdf := shiftBothOk_pqxdhKdf (shiftBothOk_pqxdhIkm (d4 := none) hdh1
      (shiftBothOk_agree_rand h5 hek (by simp [dhKeysWs8, ikBSkClean]) hinEk)
      (shiftBothOk_agree_rand h10 hek (by simp [dhKeysWs8, spkBSkClean]) hinEk) (fun _ h => nomatch h) hkem.2)
    exact ⟨hkem.1, hkdf.1, hkdf.2.1, hkdf.2.2⟩
  have ⟨hct1, hrk1, _, hpqr1⟩ := mkPqxdh h22 (hr (t := 23) (s := 32) (by decide)) (by simp [dhKeysWs8])
  have ⟨_, hcks0⟩ := shiftBothOk_createChain_rand hrk1 h10 h24 (by simp [dhKeysWs8, spkBSkClean]) (by simp [dhKeysWs8])
  have ⟨hcks1, hseed1⟩ := shiftBothOk_kdfCk hcks0; have ⟨_, hseed2⟩ := shiftBothOk_kdfCk hcks1
  have hspqr0_1 : BothOkWs6 stA0Pure.spqr := shiftBothOk_spqrInit hpqr1 (shiftBothOk_lit _)
  have ⟨hspqr1, hsalt1, hpqm1⟩ := shiftBothOk_spqrSend hspqr0_1 (hr (t := 32) (s := 64) (by decide))
  have ⟨_, hsalt2, hpqm2⟩ := shiftBothOk_spqrSend hspqr1 (hr (t := 39) (s := 64) (by decide))
  have ⟨hmk1_ck, hmk1_mk, hmk1_iv⟩ := shiftBothOk_trMsgKeys hsalt1 hseed1
  have ⟨hmk2_ck, hmk2_mk, hmk2_iv⟩ := shiftBothOk_trMsgKeys hsalt2 hseed2
  have hwire1 : BothOkWs6 msg1Pure.wire :=
    shiftBothOk_trHonestWireMsg 0 0 (shiftBothOk_dhPk h24) (shiftBothOk_sym hmk1_ck hmk1_iv (hr (t := 31) (s := 32) (by decide))) hpqm1
  have hwire2 : BothOkWs6 msg2Pure.wire :=
    shiftBothOk_trHonestWireMsg 1 0 (shiftBothOk_dhPk h24) (shiftBothOk_sym hmk2_ck hmk2_iv (hr (t := 38) (s := 32) (by decide))) hpqm2
  have ⟨hct2, hrk2, hck2, hpqr2⟩ := mkPqxdh h55 (hr (t := 56) (s := 32) (by decide)) (by simp [dhKeysWs8])
  have ⟨hst2Rk, hst2Cks⟩ := shiftBothOk_createChain_rand hrk2 h10 h57 (by simp [dhKeysWs8, spkBSkClean]) (by simp [dhKeysWs8])
  have ⟨hst2'Cks, hseed5⟩ := shiftBothOk_kdfCk hst2Cks
  have hspqr0_2 : BothOkWs6 stA2WsPure.spqr := shiftBothOk_spqrInit hpqr2 (shiftBothOk_lit _)
  have ⟨hspqr1_2, hsalt5, hpqm5⟩ := shiftBothOk_spqrSend hspqr0_2 (hr (t := 65) (s := 64) (by decide))
  have ⟨hmk5_ck, hmk5_mk, hmk5_iv⟩ := shiftBothOk_trMsgKeys hsalt5 hseed5
  have hwire5 : BothOkWs6 (Symbolic.Proofs.Tests.Shared.Composed.Runs.encSig stA2WsPure (randTerm 65 64) salt5WsPure (randTerm 64 32)).wire :=
    shiftBothOk_trHonestWireMsg 0 0 (shiftBothOk_dhPk h57) (shiftBothOk_sym hmk5_ck hmk5_iv (hr (t := 64) (s := 32) (by decide))) hpqm5
  exact ⟨shiftBothOk_dhPk h22, hct1, hpqr1, hmyIk, hpeerIk, hwire1,
    shiftBothOk_concat hwire1 (shiftBothOk_computeMac hmk1_mk hmyIk hpeerIk hwire1), hsalt2,
    shiftBothOk_concat hwire2 (shiftBothOk_computeMac hmk2_mk hmyIk hpeerIk hwire2),
    shiftBothOk_dhPk h55, hct2, hrk2, hck2, hpqr2, hmyIk, hpeerIk, hst2Rk, h57, hst2Cks,
    hst2'Cks, shiftBothOk_concat (shiftBothOk_dhPk h57) hrk2, hspqr0_2, hspqr1_2, shiftBothOk_dhPk h10,
    shiftBothOk_concat hwire5 (shiftBothOk_computeMac hmk5_mk hmyIk hpeerIk hwire5)⟩

private theorem bothOk_newTerms_ws6 {r : ProtocolSetup} {p : PreKeyFields}
    (hp : FitsPins r) (hp81 : parsePreKeyWire (wireAt 81) = some p) :
    ∀ u ∈ ([x81Clean.ek, x81Clean.ct, x81Clean.msg] ++
        (bobTrials r tr6WsClean p x81Clean (msg1Clean 64)).flatMap
          (trialTerms (honestSaltsOf r ss6WsClean) (msg1Clean 64))),
      BothOkWs6 u := by
  open BugInjection.Proofs.Binary.NodesMemoCommon in
  have ⟨_, _, hpqr1, hmyIk, hpeerIk, hwire1, hm1, hsalt2, _, hek2, hct2, hrk2, hck2, hpqr2, _⟩ := bothOk_ws6_bundle
  have ⟨_, hc81Ck⟩ := shiftBothOk_createChain_rand hrk2
    (shiftBothOk_rand (ts := 10) (by decide)) (shiftBothOk_rand (ts := 24) (by decide))
    (by simp [dhKeysWs8, spkBSkClean]) (by simp [dhKeysWs8])
  have ⟨hc81'Ck, hseed81⟩ := shiftBothOk_kdfCk hc81Ck
  have mk4 : ∀ {s}, BothOkWs6 s →
      BothOkWs6 (trMsgKeys s (kdfCk (createChain o2WsPure.keys.rk
        (DY.DiffieHellman.dhPk (randTerm 10 32)) (randTerm 24 32)).2).2).cipherKey ∧
      BothOkWs6 (trMsgKeys s (kdfCk (createChain o2WsPure.keys.rk
        (DY.DiffieHellman.dhPk (randTerm 10 32)) (randTerm 24 32)).2).2).macKey ∧
      BothOkWs6 (trMsgKeys s (kdfCk (createChain o2WsPure.keys.rk
        (DY.DiffieHellman.dhPk (randTerm 10 32)) (randTerm 24 32)).2).2).iv ∧
      BothOkWs6 (computeMac (trMsgKeys s (kdfCk (createChain o2WsPure.keys.rk
        (DY.DiffieHellman.dhPk (randTerm 10 32)) (randTerm 24 32)).2).2).macKey
        stA0Pure.myIk stA0Pure.peerIk msg1Pure.wire) := fun hs =>
    let ⟨a, b, c⟩ := shiftBothOk_trMsgKeys hs hseed81
    ⟨a, b, c, shiftBothOk_computeMac b hmyIk hpeerIk hwire1⟩
  have hz := mk4 (s := DY.Spqr.zeroKey) (shiftBothOk_lit _)
  have hs1 := mk4 (s := DY.Spqr.spqrChainKey o1Pure.keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1))
    (shiftBothOk_spqrChainKey hpqr1 (shiftBothOk_lit _) (shiftBothOk_lit _))
  have hs2 := mk4 hsalt2
  have hs5 := mk4 (s := DY.Spqr.spqrChainKey o2WsPure.keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1))
    (shiftBothOk_spqrChainKey hpqr2 (shiftBothOk_lit _) (shiftBothOk_lit _))
  intro u hu
  have hu' : u ∈ newTerms81WsClean :=
    bobTerms_sub_newTerms81WsClean hp hp81 ((List.append_subset.mpr ⟨List.subset_append_left _ _,
      List.Subset.trans (bobTrials_flatMap_trialTerms_sub_bobTerms r tr6WsClean
        (honestSaltsOf r ss6WsClean) p x81Clean (parse_m1Clean 64)) (List.subset_append_right _ _)⟩) hu)
  rw [newTerms81WsClean_eq_pure] at hu'; unfold newTerms81Pure at hu'
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hu'
  rcases hu' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact hek2 | exact hct2 | exact hm1 | exact hrk2 | exact hck2 | exact hpqr2
    | exact hc81Ck | exact hc81'Ck | exact shiftBothOk_rand (by decide)
    | exact hz.1 | exact hz.2.1 | exact hz.2.2.1 | exact hz.2.2.2
    | exact hs1.1 | exact hs1.2.1 | exact hs1.2.2.1 | exact hs1.2.2.2
    | exact hs2.1 | exact hs2.2.1 | exact hs2.2.2.1 | exact hs2.2.2.2
    | exact hs5.1 | exact hs5.2.1 | exact hs5.2.2.1 | exact hs5.2.2.2

theorem shiftTermOk_newTerms_ws6 {r : ProtocolSetup} {p : PreKeyFields}
    (hp : FitsPins r) (hp81 : parsePreKeyWire (wireAt 81) = some p) :
    ∀ u ∈ ([x81Clean.ek, x81Clean.ct, x81Clean.msg] ++
        (bobTrials r tr6WsClean p x81Clean (msg1Clean 64)).flatMap
          (trialTerms (honestSaltsOf r ss6WsClean) (msg1Clean 64))), ShiftTermOk u :=
  fun u hu => (bothOk_newTerms_ws6 hp hp81 u hu).1

theorem dhFlipKeysOk_newTerms_ws6 {r : ProtocolSetup} {p : PreKeyFields}
    (hp : FitsPins r) (hp81 : parsePreKeyWire (wireAt 81) = some p) :
    ∀ u ∈ ([x81Clean.ek, x81Clean.ct, x81Clean.msg] ++
        (bobTrials r tr6WsClean p x81Clean (msg1Clean 64)).flatMap
          (trialTerms (honestSaltsOf r ss6WsClean) (msg1Clean 64))), DhFlipKeysOk (· ∈ dhKeysWs8) u :=
  fun u hu => (bothOk_newTerms_ws6 hp hp81 u hu).2

theorem shiftTermOk_x81Clean :
    ShiftTermOk x81Clean.ek ∧ ShiftTermOk x81Clean.ct ∧ ShiftTermOk x81Clean.msg := by
  have ⟨_, _, _, _, _, _, hm1, _, _, hek2, hct2, _⟩ := bothOk_ws6_bundle
  dsimp only [x81Clean]; rw [o2WsClean_eq_pure, m1_eq_pure]; exact ⟨hek2.1, hct2.1, hm1.1⟩

private theorem bothOk_sends_ws6 :
    ∀ u ∈ (vis6WsClean.filter (·.kind == .send)).flatMap (·.terms), BothOkWs6 u := by
  have ⟨hek1, hct1, _, _, _, _, hm1, _, hm2, hek2, hct2, _, _, _, _, _, _, _, _, _, _, _, _, _, hm5⟩ := bothOk_ws6_bundle
  rw [sendTerms_vis6WsClean, o1_eq_pure, m1_eq_pure, m2_eq_pure, o2WsClean_eq_pure, m5WsClean_eq_pure]
  intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | exact hek1 | exact hct1 | exact hm1 | exact hm2 | exact hek2 | exact hct2 | exact hm5

theorem shiftTermOk_sends_ws6 :
    ∀ u ∈ (vis6WsClean.filter (·.kind == .send)).flatMap (·.terms), ShiftTermOk u :=
  fun u hu => (bothOk_sends_ws6 u hu).1

theorem dhFlipKeysOk_sends_ws6 :
    ∀ u ∈ (vis6WsClean.filter (·.kind == .send)).flatMap (·.terms), DhFlipKeysOk (· ∈ dhKeysWs8) u :=
  fun u hu => (bothOk_sends_ws6 u hu).2

theorem shiftTermOk_pts_ws6 : ∀ u ∈ plaintextTerms vis6WsClean, ShiftTermOk u := by
  rw [plaintextTerms_vis6WsClean]; intro u hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl <;> exact shiftTermOk_randTerm_of_ok (by decide)

theorem dhFlipKeysOk_pts_ws6 : ∀ u ∈ plaintextTerms vis6WsClean, DhFlipKeysOk (· ∈ dhKeysWs8) u := by
  rw [plaintextTerms_vis6WsClean]; intro u hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl <;> exact dhFlipKeysOk_randTerm _ _ _

private theorem bothOk_storedStates_ws6 {r : ProtocolSetup} (hp : FitsPins r) :
    ∀ ls ∈ storedStates r tr6WsClean, ∀ t ∈ trStateProxyRoots ls, BothOkWs6 t := by
  have hsub68 : ∀ x, x ∈ dhKeysSkr6 → x ∈ dhKeysWs8 := fun x hx => by
    simp only [dhKeysSkr6, Symbolic.BugInjection.Disproofs.Impl.SkippedKeyReplay.NodesHelper.dhKeysSkr5,
      dhKeysWs8, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx ⊢
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  have hst_eq : storedStates r tr6WsClean = storedStates r0 tr6WsClean := by
    unfold storedStates; rw [setupTrace_eq_of_fits hp]
  rw [hst_eq, storedStates_tr6WsClean_eq]
  have ⟨_, _, _, _, _, _, _, _, _, _, _, _, hck2, _, hmyIk, hpeerIk, hrk, hdhs, hcks, hcks',
        hsid, hspqr, hspqr', hspk, _⟩ := bothOk_ws6_bundle
  intro ls hls; simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
  rcases hls with rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun t ht => ⟨shiftTermOk_proxyRoots_all (Or.inl rfl) t ht,
      dhFlipKeysOk_mono hsub68 (dhFlipKeysOk6_proxyRoots_all (Or.inl rfl) t ht)⟩
  · exact fun t ht => ⟨shiftTermOk_proxyRoots_all (Or.inr (Or.inl rfl)) t ht,
      dhFlipKeysOk_mono hsub68 (dhFlipKeysOk6_proxyRoots_all (Or.inr (Or.inl rfl)) t ht)⟩
  · exact fun t ht => ⟨shiftTermOk_proxyRoots_all (Or.inr (Or.inr (Or.inl rfl))) t ht,
      dhFlipKeysOk_mono hsub68 (dhFlipKeysOk6_proxyRoots_all (Or.inr (Or.inr (Or.inl rfl))) t ht)⟩
  · exact fun t ht => ⟨shiftTermOk_proxyRoots_all (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) t ht,
      dhFlipKeysOk_mono hsub68 (dhFlipKeysOk6_proxyRoots_all (Or.inr (Or.inr (Or.inr (Or.inl rfl)))) t ht)⟩
  · rw [stA2WsClean_eq_pure]
    exact BugInjection.Proofs.Binary.NodesMemoCommon.shiftBothOk_trStateProxyRoots _
      hmyIk hpeerIk hrk hdhs hcks hsid hspqr fun c hc => by rcases List.mem_singleton.mp hc with rfl; exact ⟨hspk, hck2⟩
  · rw [stA2'WsClean_eq_pure]
    exact BugInjection.Proofs.Binary.NodesMemoCommon.shiftBothOk_trStateProxyRoots _
      hmyIk hpeerIk hrk hdhs hcks' hsid hspqr' fun c hc => by rcases List.mem_singleton.mp hc with rfl; exact ⟨hspk, hck2⟩

theorem shiftTermOk_storedStates_ws6 {r : ProtocolSetup} (hp : FitsPins r) :
    ∀ ls ∈ storedStates r tr6WsClean, ∀ t ∈ trStateProxyRoots ls, ShiftTermOk t :=
  fun ls hls t ht => (bothOk_storedStates_ws6 hp ls hls t ht).1

theorem dhFlipKeysOk_storedStates_ws6 {r : ProtocolSetup} (hp : FitsPins r) :
    ∀ ls ∈ storedStates r tr6WsClean, ∀ t ∈ trStateProxyRoots ls, DhFlipKeysOk (· ∈ dhKeysWs8) t :=
  fun ls hls t ht => (bothOk_storedStates_ws6 hp ls hls t ht).2

end Symbolic.BugInjection.Disproofs.Impl.WeakState.NodesHelper
