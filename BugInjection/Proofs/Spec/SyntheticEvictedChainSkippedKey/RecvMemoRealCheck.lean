/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Lean
meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.DefsReal -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDefs -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvSpqrReal -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunGhost -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunVis -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.NfeParse -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvSetup -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoTrace -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoRealWalk0 -- proof-setup: allow-public-import
import Symbolic.Proofs.Tests.Shared.Composed.PrunedSpecLemmas
import Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.RealPrims.NoCollision
import BugInjection.Proofs.Spec.Common443.CompSetupSecrecy
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunGamma
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunParse
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunTraceBase
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoSetup
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoTrace0
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoTraceTop
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoTrials
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoDagWalk0
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoDagWalk1
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoDagWalk2
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoWhisperTrialsB
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoRealSetup
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoRealTermAt
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoRealWalk1
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoRealExtraDefs
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoRealExtra0
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoRealExtra1
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoRealExtra2

/-!
# Real-Primitive `bobStart` and `whisperTrials` Non-Collision & MAC Non-Forgery

Proves `safeMemo2_bobStart3_real`, `not_bobStartCollides_clean_real` (Call 3 `bobStart`),
`safeMemo2_whisper_real`, and `not_recvCollisionOn_clean_real` (`k ∈ whisperOrReplayIndices`) on
`(gClean r clsReal, ssClean clsReal cleanSpqrIdxs, visClean r clsReal)` under
`evictedCompFitsReal (interp, W) r` and `RealSpqrMatch S`.
-/

namespace Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealCheck

open scoped LibsignalBinary.Proofs.Common.RflKernel
open scoped DY.Libsignal.Composed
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

open CryptoProofLib.Refinement (ExternInterpretation)
open DY (Bytes ExecTrace)
open DY.DiffieHellman (dhPk)
open DY.PQKem (kemDecap kemEncap kemPk kemRejKey)
open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH (agree errToOption pqxdhIkm pqxdhKdf serializedIk)
open DY.Libsignal.TripleRatchet
  (RecvChain TRSignalMsg TRState computeMac consumeMessageKey createChain findRecvChain
   hkdfBlock1 hkdfBlock2 hkdfBlock3 hmac kdfCk lit litByte messageVersion parseTrSignalMsg
   recvChainFor skippedSeeds spqrA2B spqrB2A trMsgKeys)
open DY.Libsignal.Composed.Refinement
  (BobSessionStartCollidesOrImplicitRejectsOn Ghost GhostAndSemMatchSetup MacTagForgeryOrCollision
   OpaqueSymbolSemantics PreKeyFields PreKeyRep ProtocolSetup RecvCollisionOn TrialCtx VisEntry
   availableStates bobTrials gamma honestSaltsOf ownKeys parsePreKeyWire plaintextTerms
   preKeySpqrIndex prefixTerms principalTerms randTerm runTrace setupPublic setupSecret
   storedStates trialTerms whisperTrials)
open DY.Libsignal.Composed.Refinement.Cli
  (ExternContractsHoldCli RealPrimsMatch RealSpqrMatch)
open Symbolic.BugInjection (hexBytes)
open Symbolic.Proofs.Swarm.Leaves.IC13_Stage1Kyber (kemDecap_kemEncap)
open Symbolic.Proofs.Tests.Shared.Composed.Runs
  (agree_comm createChain_comm dhPk_rnd_ne encMsg encSig parse_encMsg rnd)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession
  (dhsA ikA ikB keys1 o1 pqskB seedB0 spkB stA0)
open Symbolic.Proofs.Tests.Shared.Composed.PrunedSpecLemmas (spqrRecv_init_pos)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionCollisionsAux (pqSecretsList)
open Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision
  (extractMacSeed? extractMacSeed?_computeMac)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits
  (compKyberE0 compKyberPk compKyberSk)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (gamma_hmac_real gamma_randTerm_nz hkdfBlock1Fast hkdfBlock2Fast hmacSha256Fast)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval (RealSpqrSemantics)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision
  (computeTrMacFast gamma_computeMac_trMsgKeys_real gamma_hkdfBlock1_real gamma_hkdfBlock2_real
   gamma_hkdfBlock3_real not_kyberMismatchOn_compKyberRow0 whisperMessageKeysBytes)
open Symbolic.BugInjection.Proofs.Common443.CompSetupSecrecy
  (setupPublic_0 setupPublic_2 setupSecret_1 setupSecret_2)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.DefsReal (evictedCompFitsReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeParse
  (ev hexBytes_ofList hexDigit)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSetup (r0 w0)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDefs
  (cleanPreKeyRep cleanRecvTerm ssClean whisperOrReplayIndices)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagData
  (dagOp dagSize honestSaltIds wmkInfo1Id wmkInfo2Id)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagFastSha
  (bytesEq bytesEq_eq_beq)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealDefs
  (dagNodeOkReal dagOpBytesOkReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealData (dagBytesReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealBuckets
  (dag_no_collision_real dag_nodes_ok_real)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealTermAt
  (SafeMemoReal TermAtReal safeMemoReal_lit_short safeMemoReal_plaintext safeMemoReal_spqrInit
   safeMemoReal_trialTerms)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoTrialsData0 (TrialRow)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoTrials
  (allSeedEntries allSeedTuples all_seed_entries_ok getTrialRow isConcatOp isKdfOp isTrunc8Op
   seedEntryOk trialRowMatches)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoSetup (setupSecret_r0_4)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealSetup
  (bobTrials_eq_r0_real cleanPreKeyRep_eq_r0_real cleanRecvTerm_eq_r0_real honestSaltsOf_eq_r0_real
   memoCollisionOn_eq_r0_real recvCollisionOn_eq_r0_real runTrace_eq_r0_real setupPublic_eq_r0_real
   setupTrace_eq_r0_real)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoTrace0
  (skippedStoredEvents)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoTrace
  (allSalts13 allStates24 bobSkipEntry cleanSendMsg pqKey0 pqKey1 pqKeyOf pqMsgOf sendMsgOf
   stA1c stA2c)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoTraceTop
  (summary_at_3 summary_at_whisperOrReplay whisperTrials_eq_of_skipped)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoPinsEv0
  (sendPtBytes_len_lt8 sendPtTs)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoDagWalk0 (createChain_dhPk)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoDagWalkSend (getSendRow)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoDagWalk1
  (forall₂_mem_left meta0 stateMetas)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoDagWalk2 (whisperMsgMeta)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoWhisperTrialsB
  (lookupNewChain newChainCheck)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealExtraDefs
  (checkExtraSlice computeTrMacFast_eq_ground whisperMessageKeysBytes_eq wmkBytesLit)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealExtra0
  (extraOwnSalt_ok_7 extraOwnSalt_ok_11 extraOwnSalt_ok_15)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealExtra1
  (extraOwnSalt_ok_19)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealExtra2
  (extraOwnSalt_ok_23)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSpqrReal
  (allSpqrBytes24 clsReal extraOwnSaltFor gamma_bob3_chainKey2_real
    gamma_ownKey_in_honestSalts_real gamma_spqrInit_a2b_real not_initState_sendStOf
    realSpqrSemantics_of_match stA0SpqrBytes)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunParse (ev3_full_fields)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunTraceBase
  (bytesToLiteral_spqrSendMsg cleanSpqrIdxs)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunGhost (gClean)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunGamma (o1_ct_eq)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunVis (visClean)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealWalk0
  (HandshakeAtReal SafeMemo2Real SendStepOutReal gClean_pinned_real handshake_termAt_real
   not_memoCollisionOn_of_safeMemo2_real pqSecrets_safeMemo_real safeMemo2_trState_of_dr_real
   safeMemoReal_of_seedTrialOk safeMemoReal_toSafeMemo2Real send_step_at_real
   termAtReal_concat_b termAtReal_dh_b termAtReal_dh_symm_b termAtReal_kdf_b termAtReal_lit_b
   termAtReal_strLit)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealWalk1
  (StateWitnessReal WhisperPrefixBundleReal getD_take_of_lt_real prefix_safe_at_whisper_real
   visClean_eq_r0_real visClean_pts_and_sends)

public section

set_option autoImplicit false
set_option maxRecDepth 200000

/-! ## 1. Real MAC Congruence and Kernel Seed-Uniqueness Certificate -/

theorem gamma_trMsgKeys_congr_salt_real {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    (hReal : RealPrimsMatch interp) {salt₁ salt₂ : Bytes} (seed : Bytes)
    (hsalt : gamma interp S g salt₁ = gamma interp S g salt₂) :
    let γ := gamma interp S g
    let mk₁ := trMsgKeys salt₁ seed
    let mk₂ := trMsgKeys salt₂ seed
    (γ mk₁.cipherKey, γ mk₁.macKey, γ mk₁.iv) = (γ mk₂.cipherKey, γ mk₂.macKey, γ mk₂.iv) := by
  dsimp only [trMsgKeys]
  rw [gamma_hkdfBlock1_real S g hReal, gamma_hkdfBlock1_real S g hReal,
      gamma_hkdfBlock2_real S g hReal, gamma_hkdfBlock2_real S g hReal,
      gamma_hkdfBlock3_real S g hReal, gamma_hkdfBlock3_real S g hReal,
      gamma_hmac_real S g hReal, gamma_hmac_real S g hReal, hsalt]

private theorem dag_kdf_bytes_eq {id a b : Nat} (hid : id < dagSize)
    (hop : isKdfOp (dagOp id) a b = true) :
    dagBytesReal id = hmacSha256Fast (dagBytesReal a) (dagBytesReal b) := by
  have hok := dag_nodes_ok_real id hid
  have hop' : dagOp id = .kdf a b := by
    cases h : dagOp id <;> simp [isKdfOp, h] at hop; obtain ⟨rfl, rfl⟩ := hop; rfl
  unfold dagNodeOkReal dagOpBytesOkReal at hok; rw [hop'] at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok; exact hok.1.2

private theorem dag_concat_bytes_eq {id l r : Nat} (hid : id < dagSize)
    (hop : isConcatOp (dagOp id) l r = true) :
    dagBytesReal id = dagBytesReal l ++ dagBytesReal r := by
  have hok := dag_nodes_ok_real id hid
  have hop' : dagOp id = .concat l r := by
    cases h : dagOp id <;> simp [isConcatOp, h] at hop; obtain ⟨rfl, rfl⟩ := hop; rfl
  unfold dagNodeOkReal dagOpBytesOkReal at hok; rw [hop'] at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok; exact hok.1.2

private theorem dag_trunc8_bytes_eq {id a : Nat} (hid : id < dagSize)
    (hop : isTrunc8Op (dagOp id) a = true) :
    dagBytesReal id = (dagBytesReal a).take 8 := by
  have hok := dag_nodes_ok_real id hid
  have hop' : dagOp id = .trunc8 a := by
    cases h : dagOp id <;> simp [isTrunc8Op, h] at hop; subst hop; rfl
  unfold dagNodeOkReal dagOpBytesOkReal at hok; rw [hop'] at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok; exact hok.1.2

private theorem wmkInfo_bytes_eq_real :
    (bytesEq (dagBytesReal wmkInfo1Id) (wmkBytesLit ++ [1#8]) &&
     bytesEq (dagBytesReal wmkInfo2Id) (wmkBytesLit ++ [2#8])) = true := by decide +kernel

private theorem dagBytesReal_trialRow_mac_eq {s_id seed_id pIk_id mIk_id wire_id : Nat}
    {row : TrialRow} (hrow : trialRowMatches s_id seed_id pIk_id mIk_id wire_id row = true) :
    dagBytesReal row.mac = computeTrMacFast (dagBytesReal s_id) (dagBytesReal seed_id)
      (dagBytesReal pIk_id) (dagBytesReal mIk_id) (dagBytesReal wire_id) := by
  unfold trialRowMatches at hrow; simp only [Bool.and_eq_true, decide_eq_true_eq] at hrow
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩,
    hprk_lt⟩, hprk_op⟩, hck_lt⟩, hck_op⟩, hc2_lt⟩, hc2_op⟩, hmk_lt⟩, hmk_op⟩,
    _⟩, _⟩, _⟩, _⟩, hmiR_lt⟩, hmiR_op⟩, hmi_lt⟩, hmi_op⟩,
    hfmac_lt⟩, hfmac_op⟩, hmac_lt⟩, hmac_op⟩ := hrow
  have hw := wmkInfo_bytes_eq_real; simp only [Bool.and_eq_true, bytesEq_eq_beq, beq_iff_eq] at hw
  unfold computeTrMacFast hkdfBlock2Fast hkdfBlock1Fast
  simp only [forceListBV8_eq, whisperMessageKeysBytes_eq]
  rw [dag_trunc8_bytes_eq hmac_lt hmac_op, dag_kdf_bytes_eq hfmac_lt hfmac_op,
      dag_concat_bytes_eq hmi_lt hmi_op, dag_concat_bytes_eq hmiR_lt hmiR_op,
      dag_kdf_bytes_eq hmk_lt hmk_op, dag_concat_bytes_eq hc2_lt hc2_op,
      dag_kdf_bytes_eq hck_lt hck_op, dag_kdf_bytes_eq hprk_lt hprk_op, hw.1, hw.2]

private theorem seedEntries_unique_mac_real :
    ((List.range 12).all fun j =>
      allSeedEntries.all fun (_, seed_id, _, _, wire_id, ris) =>
        (wire_id != (getSendRow j).wire_id) ||
        ris.all fun ri =>
          !(bytesEq (dagBytesReal (getTrialRow ri).mac) (dagBytesReal (getSendRow j).mac_id)) ||
          (seed_id == (getSendRow j).seed_id)) = true := by rfl_kernel

private theorem unique_seed_of_mac_eq_real
    {j nSalts seed_id pIk_id mIk_id s_id : Nat} (hj : j < 12)
    (htup : (nSalts, seed_id, pIk_id, mIk_id, (getSendRow j).wire_id) ∈ allSeedTuples)
    (hsalt : s_id ∈ honestSaltIds.take nSalts)
    (hmac : computeTrMacFast (dagBytesReal s_id) (dagBytesReal seed_id)
        (dagBytesReal pIk_id) (dagBytesReal mIk_id)
        (dagBytesReal (getSendRow j).wire_id) = dagBytesReal (getSendRow j).mac_id) :
    seed_id = (getSendRow j).seed_id := by
  unfold allSeedTuples at htup
  obtain ⟨⟨n', sd', p', m', w', ris⟩, hent, heq⟩ := List.mem_map.mp htup
  simp only [Prod.mk.injEq] at heq; obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := heq
  have hok := all_seed_entries_ok _ hent; unfold seedEntryOk at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok; obtain ⟨hmap, hall⟩ := hok
  rw [← hmap] at hsalt; obtain ⟨ri, hri_mem, rfl⟩ := List.mem_map.mp hsalt
  have hmac_id_eq := (dagBytesReal_trialRow_mac_eq (List.all_eq_true.mp hall ri hri_mem)).trans hmac
  have h2 := List.all_eq_true.mp
    (List.all_eq_true.mp seedEntries_unique_mac_real j (List.mem_range.mpr hj)) _ hent
  dsimp only at h2; rw [bne_self_eq_false, Bool.false_or] at h2
  have h3 := List.all_eq_true.mp h2 ri hri_mem
  rw [bytesEq_eq_beq, beq_iff_eq.mpr hmac_id_eq, Bool.not_true, Bool.false_or] at h3
  exact beq_iff_eq.mp h3

/-! ## 2. Whisper Trials: `SafeMemoReal` and Active-Trial Characterization -/

private theorem stateMetas_chains_pk_ai_local :
    stateMetas.all (fun m =>
      m.chains.all (fun cm => decide (cm.pk_id < dagSize) && (dagOp cm.pk_id).isAI)) = true := by
  decide +kernel

private theorem exist_chains_idx_or_ne_local :
    whisperOrReplayIndices.all (fun k =>
      let j := if k = 24 then 0 else (k - 5) / 2 + 2
      (List.range k).all (fun i =>
        (stateMetas.getD i meta0).chains.all (fun cm =>
          decide (cm.pk_id ≠ (getSendRow j).pk_id) || decide ((0 : UInt32) < cm.index)))) = true := by
  decide

private theorem alice_chains_ts_ne_24_local :
    stateMetas.all (fun m => m.isBob || m.chains.all (fun cm => decide (cm.ts ≠ 24))) = true := by
  decide

private theorem pk69_only_at_24_local :
    whisperOrReplayIndices.all (fun k =>
      decide ((getSendRow (if k = 24 then 0 else (k - 5) / 2 + 2)).pk_id ≠ 69) ||
        decide (k = 24)) = true := by decide

private theorem sendRows_pk_lt_local :
    (List.range 12).all (fun j => decide ((getSendRow j).pk_id < dagSize)) = true := by decide

private theorem pk69_ai_local : 69 < dagSize ∧ (dagOp 69).isAI = true :=
  ⟨by decide, by decide +kernel⟩

private theorem skip24_seedTuple_mem_local : (13, 104, 30, 31, 113) ∈ allSeedTuples := by decide

private theorem all_new_chains_ok_local :
    whisperOrReplayIndices.all (fun k => (List.range k).all (fun i => newChainCheck k i)) = true := by
  decide +kernel

private theorem getD_mem_of_lt_local {α : Type} :
    ∀ (l : List α) (i : Nat) (d : α), i < l.length → l.getD i d ∈ l
  | [], _, _, hi => absurd hi (Nat.not_lt_zero _)
  | _ :: _, 0, _, _ => List.mem_cons_self
  | _ :: xs, i + 1, d, hi => List.mem_cons_of_mem _ (getD_mem_of_lt_local xs i d (Nat.lt_of_succ_lt_succ hi))

private theorem exists_idx_of_mem_local {α : Type} {x : α} {l : List α} (d : α) (hx : x ∈ l) :
    ∃ i < l.length, l.getD i d = x := by
  induction l with
  | nil => cases hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with rfl | hrest
    · exact ⟨0, Nat.zero_lt_succ _, rfl⟩
    · obtain ⟨i, hi, hget⟩ := ih hrest; exact ⟨i + 1, Nat.succ_lt_succ hi, hget⟩

private theorem forall₂_mem_right_local {α β : Type} {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {y : β} (hy : y ∈ ys) : ∃ x ∈ xs, R x y := by
  induction h with
  | nil => cases hy
  | cons hr _ ih =>
    rcases List.mem_cons.mp hy with rfl | hy'
    · exact ⟨_, List.mem_cons_self, hr⟩
    · obtain ⟨x, hx, hrx⟩ := ih hy'; exact ⟨x, List.mem_cons_of_mem _ hx, hrx⟩

private theorem consumeMessageKey_zero_of_pos_local {c : RecvChain} (h : (0 : UInt32) < c.index) :
    consumeMessageKey c 0 = none := by unfold consumeMessageKey; simp only [h, ↓reduceIte]

private theorem consumeMessageKey_zero_zero_local {c : RecvChain} (h0 : c.index = 0) :
    consumeMessageKey c 0 =
      some ((kdfCk c.chainKey).2, { c with chainKey := (kdfCk c.chainKey).1, index := 1 }) := by
  unfold consumeMessageKey; rw [h0]
  have h1 : ¬ ((0 : UInt32) < 0) := by decide
  have h3 : ¬ ((0 : UInt32) = DY.Libsignal.TripleRatchet.u32Max) := by decide
  simp only [h1, h3, ↓reduceIte, Nat.sub_self]; rfl

private theorem termAtReal_pk69_of_bundle {k : Nat}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost} {vis : List VisEntry}
    (hk : k ∈ whisperOrReplayIndices) (wb : WhisperPrefixBundleReal k interp S g vis) :
    TermAtReal dagSize dagOp dagBytesReal interp S g (plaintextTerms vis) (dhPk dhsA) 69 := by
  have hk_pos : 0 < k := by
    simp only [whisperOrReplayIndices, List.mem_cons, List.not_mem_nil, or_false] at hk; omega
  have htk_len : (stateMetas.take k).length = k := by
    rw [List.length_take, show stateMetas.length = 24 from rfl]; have := wb.hk_le; omega
  have sw0 := wb.hstates.2.2.2 0 (by omega)
  have hm0 : (stateMetas.take k).getD 0 meta0 = meta0 := by cases k with | zero => omega | succ _ => rfl
  rw [hm0] at sw0; rw [show dhsA = rnd meta0.dhs_ts 32 from rfl, ← sw0.hdhs_eq]; exact sw0.t_pk

private def ActiveWhisperCtxReal (k : Nat) (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ctx : TrialCtx) : Prop :=
  let j := if k = 24 then 0 else (k - 5) / 2 + 2
  let nSalts := if k = 24 then 13 else (k - 5) / 2 + 4
  ∀ seed, ctx.seed? = some seed →
    (∃ seed_id pIk_id mIk_id,
      (nSalts, seed_id, pIk_id, mIk_id, (getSendRow j).wire_id) ∈ allSeedTuples ∧
      gamma interp S g seed = dagBytesReal seed_id ∧
      gamma interp S g ctx.peerIk = dagBytesReal pIk_id ∧
      gamma interp S g ctx.myIk = dagBytesReal mIk_id) ∧
    (∀ u ∈ ctx.ownSalts,
      (∃ s_id ∈ honestSaltIds.take nSalts, gamma interp S g u = dagBytesReal s_id) ∨
      (∃ eb, extraOwnSaltFor k = some eb ∧ gamma interp S g u = eb))

section IrredCheckExtra
attribute [local irreducible] checkExtraSlice

private theorem checkExtraOwnSaltAt_of_some {k : Nat} {eb : HwBytes}
    (heb : extraOwnSaltFor k = some eb) : checkExtraSlice k 0 74 eb = true := by
  unfold extraOwnSaltFor at heb
  split_ifs at heb with h7 h11 h15 h19 h23
  · cases heb; subst h7; exact extraOwnSalt_ok_7
  · cases heb; subst h11; exact extraOwnSalt_ok_11
  · cases heb; subst h15; exact extraOwnSalt_ok_15
  · cases heb; subst h19; exact extraOwnSalt_ok_19
  · cases heb; subst h23; exact extraOwnSalt_ok_23

end IrredCheckExtra

private theorem not_extraOwnSalt_of_mac_eq_real {k seed_id pIk_id mIk_id : Nat} {eb : HwBytes}
    (heb : extraOwnSaltFor k = some eb)
    (htup :
      (if k = 24 then 13 else (k - 5) / 2 + 4,
       seed_id, pIk_id, mIk_id,
       (getSendRow (if k = 24 then 0 else (k - 5) / 2 + 2)).wire_id) ∈ allSeedTuples)
    (hmac :
      computeTrMacFast eb (dagBytesReal seed_id) (dagBytesReal pIk_id) (dagBytesReal mIk_id)
        (dagBytesReal (getSendRow (if k = 24 then 0 else (k - 5) / 2 + 2)).wire_id) =
        dagBytesReal (getSendRow (if k = 24 then 0 else (k - 5) / 2 + 2)).mac_id) :
    False := by
  rw [computeTrMacFast_eq_ground] at hmac
  have hok := checkExtraOwnSaltAt_of_some heb; unfold checkExtraSlice at hok
  have hlen74 : allSeedTuples.length ≤ 74 := by decide
  simp only [forceListBV8_eq, List.drop_zero, List.take_of_length_le hlen74] at hok
  have ht := List.all_eq_true.mp hok _ htup; dsimp only at ht
  rw [bne_self_eq_false, bne_self_eq_false, Bool.false_or, Bool.false_or,
      bytesEq_eq_beq, beq_iff_eq.mpr hmac] at ht
  cases ht

private theorem ownKeys_in_honestSalts_real {k : Nat}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost} {vis : List VisEntry}
    {st sSt : TRState} (hSpqr : RealSpqrSemantics S) (hk : k ∈ whisperOrReplayIndices)
    (wb : WhisperPrefixBundleReal k interp S g vis)
    (hout : SendStepOutReal interp S g (plaintextTerms vis) sSt
      (if k = 24 then 0 else (k - 5) / 2 + 2)) :
    let j := if k = 24 then 0 else (k - 5) / 2 + 2
    let nSalts := if k = 24 then 13 else (k - 5) / 2 + 4
    let tr := runTrace r0 (ssClean clsReal cleanSpqrIdxs k)
    let msg := encSig sSt (rnd (sendPtTs j + 1) (clsReal j))
      (pqKeyOf sSt (clsReal j) (sendPtTs j)) (rnd (sendPtTs j) 32)
    ∀ u ∈ ownKeys r0 tr st msg,
      (∃ s_id ∈ honestSaltIds.take nSalts, gamma interp S g u = dagBytesReal s_id) ∨
      (∃ eb, extraOwnSaltFor k = some eb ∧ gamma interp S g u = eb) := by
  intro j nSalts tr msg u hu; unfold ownKeys at hu
  obtain ⟨st', hst'_filt, rfl⟩ := List.mem_map.mp hu
  obtain ⟨hst'_avail, _⟩ := List.mem_filter.mp hst'_filt
  unfold availableStates at hst'_avail
  obtain ⟨ls, hls_mem, rfl⟩ := List.mem_map.mp hst'_avail
  obtain ⟨idx, hidx_l, hls_get⟩ := exists_idx_of_mem_local ⟨"alice", stA0⟩ hls_mem
  have htk_len : (stateMetas.take k).length = k := by
    rw [List.length_take, show stateMetas.length = 24 from rfl]; have := wb.hk_le; omega
  have hidx_tk : idx < (stateMetas.take k).length := wb.hstates.1 ▸ hidx_l
  have hidx : idx < k := htk_len ▸ hidx_tk
  have sw_idx := wb.hstates.2.2.2 idx hidx_tk
  rw [hls_get, getD_take_of_lt_real k allSpqrBytes24 idx [] hidx] at sw_idx
  exact gamma_ownKey_in_honestSalts_real interp g hSpqr hk hidx sw_idx.spqr_bs hout.pqMsg.gamma_eq

private theorem existing_and_skipped_trials_real {k i : Nat}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost} {vis : List VisEntry}
    {ls ls₀ : DY.PersistentLocalState.LocalState TRState} {spqrBs : HwBytes} {sSt : TRState}
    (hReal : RealPrimsMatch interp) (hSpqr : RealSpqrSemantics S)
    (hk : k ∈ whisperOrReplayIndices) (wb : WhisperPrefixBundleReal k interp S g vis)
    (hi : i < k)
    (sw : StateWitnessReal interp S g (plaintextTerms vis) ls ls₀ (stateMetas.getD i meta0) spqrBs)
    (hsSt_dhs : sSt.dhs = rnd (whisperMsgMeta k).1 32) (hsSt_ns : sSt.ns = 0)
    (hout : SendStepOutReal interp S g (plaintextTerms vis) sSt
      (if k = 24 then 0 else (k - 5) / 2 + 2)) :
    let j := if k = 24 then 0 else (k - 5) / 2 + 2
    let msg := encSig sSt (rnd (sendPtTs j + 1) (clsReal j))
      (pqKeyOf sSt (clsReal j) (sendPtTs j)) (rnd (sendPtTs j) 32)
    let st := ls.state
    let tr := runTrace r0 (ssClean clsReal cleanSpqrIdxs k)
    let salts := honestSaltsOf r0 (ssClean clsReal cleanSpqrIdxs k)
    let γ := gamma interp S g
    let own := ownKeys r0 tr st msg
    let existCtxs :=
      (st.toDRState.recv.filter fun c => decide (γ c.ratchetKey = γ msg.ratchetKey)).map fun c =>
        match consumeMessageKey c msg.counter with
        | none => ({ peerIk := st.peerIk, myIk := st.myIk, extra := [c.chainKey],
                     ownSalts := [], seed? := none } : TrialCtx)
        | some (seed, c') =>
          ({ peerIk := st.peerIk, myIk := st.myIk,
             extra := [c.chainKey, c'.chainKey] ++ skippedSeeds c msg.counter,
             ownSalts := own, seed? := some seed } : TrialCtx)
    let skipCtxs :=
      (skippedStoredEvents tr).filterMap fun (s, pk, n, seed) =>
        if (findRecvChain st.toDRState.recv pk).isSome ∧ γ pk = γ msg.ratchetKey ∧ n = msg.counter then
          some ({ peerIk := st.peerIk, myIk := st.myIk, extra := [],
                  ownSalts := if st.sessionInfo s.me = s then own else [], seed? := some seed } : TrialCtx)
        else none
    ∀ ctx ∈ existCtxs ++ skipCtxs,
      (∀ t ∈ trialTerms salts msg ctx,
        SafeMemoReal dagSize dagOp dagBytesReal interp S g (plaintextTerms vis) t) ∧
      ActiveWhisperCtxReal k interp S g ctx := by
  intro j msg st tr salts γ own existCtxs skipCtxs ctx hctx
  have hm_mem : stateMetas.getD i meta0 ∈ stateMetas :=
    getD_mem_of_lt_local stateMetas i meta0 (by rw [show stateMetas.length = 24 from rfl]; exact Nat.lt_of_lt_of_le hi wb.hk_le)
  have hrpk_lt : (getSendRow j).pk_id < dagSize :=
    of_decide_eq_true (List.all_eq_true.mp sendRows_pk_lt_local j (List.mem_range.mpr wb.hj_lt))
  have t_mpk : TermAtReal dagSize dagOp dagBytesReal interp S g (plaintextTerms vis) msg.ratchetKey
      (getSendRow j).pk_id := by
    show TermAtReal _ _ _ _ _ _ _ (dhPk sSt.dhs) (getSendRow j).pk_id; rw [hsSt_dhs]; exact wb.t_msg_pk
  rcases List.mem_append.mp hctx with hctx_ex | hctx_sk
  · obtain ⟨c, hc_filt, hctx_eq⟩ := List.mem_map.mp hctx_ex
    obtain ⟨hc_mem, hgamma_dec⟩ := List.mem_filter.mp hc_filt
    obtain ⟨cm, hcm_mem, hcr⟩ :=
      forall₂_mem_left sw.hchains ((congrArg DY.Libsignal.TripleRatchet.DRState.recv sw.hdr) ▸ hc_mem)
    have hcm_ai := List.all_eq_true.mp (List.all_eq_true.mp stateMetas_chains_pk_ai_local _ hm_mem) cm hcm_mem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcm_ai
    have hex_chk := List.all_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp exist_chains_idx_or_ne_local k hk) i (List.mem_range.mpr hi)) cm hcm_mem
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hex_chk
    rcases hex_chk with hne | hpos
    · exact absurd (dag_no_collision_real cm.pk_id hcm_ai.1 (getSendRow j).pk_id hrpk_lt (Or.inl hcm_ai.2)
        (hcr.2.2.2.1.gamma_eq.symm.trans ((of_decide_eq_true hgamma_dec).trans t_mpk.gamma_eq))) hne
    · have hcmk : consumeMessageKey c msg.counter = none := by
        change consumeMessageKey c sSt.ns = none; rw [hsSt_ns]
        exact consumeMessageKey_zero_of_pos_local (hcr.2.1 ▸ hpos)
      rw [hcmk] at hctx_eq; subst hctx_eq
      refine ⟨fun t ht => safeMemoReal_trialTerms
        (fun u hu => by rw [List.mem_singleton] at hu; subst hu; exact hcr.2.2.2.2.safeMemo)
        hout.ct.safeMemo (fun _ hs => by cases hs) t ht, fun _ hseed => by cases hseed⟩
  · change ctx ∈ (skippedStoredEvents tr).filterMap _ at hctx_sk
    rw [wb.hskip] at hctx_sk
    obtain ⟨entry, hentry, hsome⟩ := List.mem_filterMap.mp hctx_sk
    rw [List.mem_singleton] at hentry; subst hentry
    unfold bobSkipEntry at hsome; dsimp only at hsome
    split at hsome
    · next hcond =>
      obtain ⟨hfind_some, hgamma69, _⟩ := hcond; injection hsome with hctx_sk
      have hid69 : 69 = (getSendRow j).pk_id :=
        dag_no_collision_real 69 pk69_ai_local.1 (getSendRow j).pk_id hrpk_lt (Or.inl pk69_ai_local.2)
          ((termAtReal_pk69_of_bundle hk wb).gamma_eq.symm.trans (hgamma69.trans t_mpk.gamma_eq))
      have hk24_or := List.all_eq_true.mp pk69_only_at_24_local k hk
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hk24_or
      have hk24 : k = 24 := hk24_or.resolve_left (not_not.mpr hid69.symm)
      unfold findRecvChain at hfind_some
      obtain ⟨c, hfind_eq⟩ := Option.isSome_iff_exists.mp hfind_some
      obtain ⟨cm, hcm_mem, hcr⟩ :=
        forall₂_mem_left sw.hchains
          ((congrArg DY.Libsignal.TripleRatchet.DRState.recv sw.hdr) ▸ List.mem_of_find?_eq_some hfind_eq)
      have hc_pk : c.ratchetKey = dhPk dhsA :=
        beq_iff_eq.mp (List.find?_some (p := fun x : RecvChain => x.ratchetKey == dhPk dhsA) hfind_eq)
      have halice_chk := List.all_eq_true.mp alice_chains_ts_ne_24_local _ hm_mem
      simp only [Bool.or_eq_true, List.all_eq_true, decide_eq_true_eq] at halice_chk
      have hbob : (stateMetas.getD i meta0).isBob = true := halice_chk.elim id fun hts_ne =>
        absurd (hcr.1.symm.trans hc_pk) (dhPk_rnd_ne (hts_ne cm hcm_mem))
      have tp : TermAtReal dagSize dagOp dagBytesReal interp S g (plaintextTerms vis) st.peerIk 30 := by
        rw [congrArg (·.peerIk) sw.hdr]; have tp0 := sw.t_peerIk; rw [hbob] at tp0; exact tp0
      have tm : TermAtReal dagSize dagOp dagBytesReal interp S g (plaintextTerms vis) st.myIk 31 := by
        rw [congrArg (·.myIk) sw.hdr]; have tm0 := sw.t_myIk; rw [hbob] at tm0; exact tm0
      have hwid : (getSendRow j).wire_id = 113 := by rw [show j = 0 by simp [j, hk24]]; rfl
      subst hctx_sk
      refine ⟨fun t ht => safeMemoReal_of_seedTrialOk hReal (salts := salts) (msg := msg)
          (nSalts := 13) (seed_id := 104) (pIk_id := 30) (mIk_id := 31) (wire_id := 113)
          skip24_seedTuple_mem_local
          (fun salt hsalt => by have hs := wb.hsalts salt hsalt; simp only [hk24, ↓reduceIte] at hs; exact hs)
          (fun _ hu => by cases hu) hout.ct.safeMemo tp tm (hwid ▸ hout.wire)
          (fun _ hseed => by dsimp only at hseed; cases hseed; exact wb.t_seedB0) t ht,
        fun seed hseed => by
          dsimp only at hseed; injection hseed with hseed_eq; subst hseed_eq
          refine ⟨⟨104, 30, 31, by simp only [hk24, ↓reduceIte]; exact skip24_seedTuple_mem_local,
            wb.t_seedB0.gamma_eq, tp.gamma_eq, tm.gamma_eq⟩, fun u hu => ?_⟩
          dsimp only at hu; split at hu
          · rcases ownKeys_in_honestSalts_real (st := st) hSpqr hk wb hout u hu with hhon | ⟨eb, heb, _⟩
            · left; simpa only [hk24, ↓reduceIte] using hhon
            · rw [hk24, show extraOwnSaltFor 24 = none from rfl] at heb; cases heb
          · cases hu⟩
    · nomatch hsome

private theorem new_chain_trials_real {k i : Nat}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost} {vis : List VisEntry}
    {ls ls₀ : DY.PersistentLocalState.LocalState TRState} {spqrBs : HwBytes} {sSt : TRState}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp) (hSpqr : RealSpqrSemantics S)
    (hk : k ∈ whisperOrReplayIndices) (wb : WhisperPrefixBundleReal k interp S g vis) (hi : i < k)
    (sw : StateWitnessReal interp S g (plaintextTerms vis) ls ls₀ (stateMetas.getD i meta0) spqrBs)
    (hsSt_dhs : sSt.dhs = rnd (whisperMsgMeta k).1 32) (hsSt_ns : sSt.ns = 0)
    (hout : SendStepOutReal interp S g (plaintextTerms vis) sSt
      (if k = 24 then 0 else (k - 5) / 2 + 2)) :
    let j := if k = 24 then 0 else (k - 5) / 2 + 2
    let msg := encSig sSt (rnd (sendPtTs j + 1) (clsReal j))
      (pqKeyOf sSt (clsReal j) (sendPtTs j)) (rnd (sendPtTs j) 32)
    let st := ls.state
    let tr := runTrace r0 (ssClean clsReal cleanSpqrIdxs k)
    let salts := honestSaltsOf r0 (ssClean clsReal cleanSpqrIdxs k)
    let own := ownKeys r0 tr st msg
    let newCtxs :=
      (match recvChainFor st.toDRState msg.ratchetKey with
       | some (c, true) => [c]
       | _ => []).map fun c =>
        match consumeMessageKey c msg.counter with
        | none => ({ peerIk := st.peerIk, myIk := st.myIk, extra := [c.chainKey],
                     ownSalts := [], seed? := none } : TrialCtx)
        | some (seed, c') =>
          ({ peerIk := st.peerIk, myIk := st.myIk,
             extra := [c.chainKey, c'.chainKey] ++ skippedSeeds c msg.counter,
             ownSalts := own, seed? := some seed } : TrialCtx)
    ∀ ctx ∈ newCtxs,
      (∀ t ∈ trialTerms salts msg ctx,
        SafeMemoReal dagSize dagOp dagBytesReal interp S g (plaintextTerms vis) t) ∧
      ActiveWhisperCtxReal k interp S g ctx := by
  intro j msg st tr salts own newCtxs ctx hctx
  set pts := plaintextTerms vis; set m := stateMetas.getD i meta0
  set msg_ts := (whisperMsgMeta k).1; set msg_sk := (whisperMsgMeta k).2
  obtain ⟨c, hc_mem, hctx_eq⟩ := List.mem_map.mp hctx
  have hmsg_rk : msg.ratchetKey = dhPk (rnd msg_ts 32) := by
    change dhPk sSt.dhs = dhPk (rnd msg_ts 32); rw [hsSt_dhs]
  rw [sw.hdr, hmsg_rk] at hc_mem; unfold recvChainFor at hc_mem
  have ⟨hfind_none, hc_def⟩ :
      findRecvChain ls₀.state.recv (dhPk (rnd msg_ts 32)) = none ∧
      c = { ratchetKey := dhPk (rnd msg_ts 32),
            chainKey := (createChain ls₀.state.rk (dhPk (rnd msg_ts 32)) ls₀.state.dhs).2,
            index := 0, rIdx := ls₀.state.rIdx + 2 } := by
    cases hfind : findRecvChain ls₀.state.recv (dhPk (rnd msg_ts 32)) with
    | some _ => rw [hfind] at hc_mem; cases hc_mem
    | none =>
      rw [hfind] at hc_mem; dsimp only at hc_mem
      cases hlo : DY.Libsignal.TripleRatchet.x25519LowOrder (dhPk (rnd msg_ts 32)) with
      | true => rw [hlo] at hc_mem; cases hc_mem
      | false =>
        rw [hlo] at hc_mem; simp only [Bool.false_eq_true, ↓reduceIte] at hc_mem
        rw [List.mem_singleton] at hc_mem; exact ⟨rfl, hc_mem⟩
  have hany_false : m.chains.any (fun cm => decide (cm.ts = msg_ts)) = false := by
    rw [Bool.eq_false_iff]; intro hany
    obtain ⟨cm, hcm_mem, hts_dec⟩ := List.any_eq_true.mp hany
    obtain ⟨c₀, hc₀_mem, hcr⟩ := forall₂_mem_right_local sw.hchains hcm_mem
    unfold findRecvChain at hfind_none
    have hneq := List.find?_eq_none.mp hfind_none c₀ hc₀_mem
    have hcr1 := hcr.1
    rw [of_decide_eq_true hts_dec] at hcr1
    rw [hcr1, beq_self_eq_true] at hneq; exact hneq rfl
  have hchk := List.all_eq_true.mp (List.all_eq_true.mp all_new_chains_ok_local k hk) i (List.mem_range.mpr hi)
  unfold newChainCheck at hchk
  change (m.chains.any (fun cm => decide (cm.ts = msg_ts)) || _) = true at hchk
  rw [hany_false, Bool.false_or] at hchk
  rcases hlk : lookupNewChain m.rk_id m.sk_id msg_sk with ⟨sym, dh_id, prk_id, rk2_id, c2_id, cks_id, nck_id, seed_id⟩
  rw [hlk] at hchk; dsimp only at hchk; simp only [Bool.and_eq_true] at hchk
  obtain ⟨⟨⟨⟨⟨⟨⟨hdh_chk, hprk_lt, hprk_op⟩, hrk2_lt, hrk2_op⟩, hc2_lt, hc2_op⟩,
    hcks_lt, hcks_op⟩, hseed_lt, hseed_op⟩, hnck_lt, hnck_op⟩, htup_dec⟩ := hchk
  have htup := of_decide_eq_true htup_dec
  have tsk_st : TermAtReal dagSize dagOp dagBytesReal interp S g pts (rnd m.dhs_ts 32) m.sk_id := sw.hdhs_eq ▸ sw.t_dhs
  have tpk_st : TermAtReal dagSize dagOp dagBytesReal interp S g pts (dhPk (rnd m.dhs_ts 32)) m.pk_id := sw.hdhs_eq ▸ sw.t_pk
  have tdh : TermAtReal dagSize dagOp dagBytesReal interp S g pts
      (DY.DiffieHellman.dh (dhPk (rnd msg_ts 32)) (rnd m.dhs_ts 32)) dh_id := by
    cases sym
    · exact termAtReal_dh_b hc hReal hdh_chk wb.t_msg_sk wb.t_msg_pk tsk_st tpk_st
    · exact termAtReal_dh_symm_b hc hReal hdh_chk tsk_st tpk_st wb.t_msg_sk wb.t_msg_pk
  have tb01 : TermAtReal dagSize dagOp dagBytesReal interp S g pts (litByte 1) 2 := termAtReal_lit_b (id := 2) (by decide +kernel)
  have tb02 : TermAtReal dagSize dagOp dagBytesReal interp S g pts (litByte 2) 3 := termAtReal_lit_b (id := 3) (by decide +kernel)
  have twrlbl : TermAtReal dagSize dagOp dagBytesReal interp S g pts (lit "WhisperRatchet") 10 :=
    termAtReal_strLit (by decide) (by decide +kernel)
  have tprk := termAtReal_kdf_b hReal (Bool.and_eq_true_iff.mpr ⟨hprk_lt, hprk_op⟩) sw.t_rk tdh
  have trk2 := termAtReal_kdf_b hReal (Bool.and_eq_true_iff.mpr ⟨hrk2_lt, hrk2_op⟩) tprk
    (termAtReal_concat_b (id := 16) (by decide +kernel) twrlbl tb01)
  have tcks := termAtReal_kdf_b hReal (Bool.and_eq_true_iff.mpr ⟨hcks_lt, hcks_op⟩) tprk
    (termAtReal_concat_b (Bool.and_eq_true_iff.mpr ⟨hc2_lt, hc2_op⟩) trk2
      (termAtReal_concat_b (id := 17) (by decide +kernel) twrlbl tb02))
  have t_cck : TermAtReal dagSize dagOp dagBytesReal interp S g pts c.chainKey cks_id := by
    rw [hc_def]; dsimp only; rw [sw.hdhs_eq, createChain_dhPk ls₀.state.rk (rnd msg_ts 32) (rnd m.dhs_ts 32)]
    exact tcks
  have t_seed := termAtReal_kdf_b hReal (Bool.and_eq_true_iff.mpr ⟨hseed_lt, hseed_op⟩) t_cck tb01
  have t_nck := termAtReal_kdf_b hReal (Bool.and_eq_true_iff.mpr ⟨hnck_lt, hnck_op⟩) t_cck tb02
  have hc_idx : c.index = 0 := by rw [hc_def]
  rw [show msg.counter = 0 from hsSt_ns, consumeMessageKey_zero_zero_local hc_idx,
      show skippedSeeds c 0 = [] by unfold skippedSeeds; rw [hc_idx]; rfl] at hctx_eq
  dsimp only at hctx_eq; subst hctx_eq
  have tpIk : TermAtReal dagSize dagOp dagBytesReal interp S g pts st.peerIk (if m.isBob then 30 else 31) := by
    rw [congrArg (·.peerIk) sw.hdr]; exact sw.t_peerIk
  have tmIk : TermAtReal dagSize dagOp dagBytesReal interp S g pts st.myIk (if m.isBob then 31 else 30) := by
    rw [congrArg (·.myIk) sw.hdr]; exact sw.t_myIk
  refine ⟨fun t ht => safeMemoReal_of_seedTrialOk hReal htup wb.hsalts (fun u hu => by
      simp only [List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl; exact t_cck.safeMemo; exact t_nck.safeMemo)
      hout.ct.safeMemo tpIk tmIk hout.wire (fun _ hseed => by cases hseed; exact t_seed) t ht,
    fun seed hseed => by
      dsimp only at hseed; injection hseed with hseed_eq; subst hseed_eq
      exact ⟨⟨seed_id, if m.isBob then 30 else 31, if m.isBob then 31 else 30,
        htup, t_seed.gamma_eq, tpIk.gamma_eq, tmIk.gamma_eq⟩,
        ownKeys_in_honestSalts_real (st := st) hSpqr hk wb hout⟩⟩

private theorem not_macTagForgery_whisper_real {k : Nat}
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost} {vis : List VisEntry}
    {known : Bytes → Prop} {ctxs : List TrialCtx} {sSt : TRState}
    (hReal : RealPrimsMatch interp)
    (wb : WhisperPrefixBundleReal k interp S g vis)
    (hout : SendStepOutReal interp S g (plaintextTerms vis) sSt (if k = 24 then 0 else (k - 5) / 2 + 2))
    (hAct : ∀ ctx ∈ ctxs, ActiveWhisperCtxReal k interp S g ctx) :
    let j := if k = 24 then 0 else (k - 5) / 2 + 2
    let salts := honestSaltsOf r0 (ssClean clsReal cleanSpqrIdxs k)
    let msg := encSig sSt (rnd (sendPtTs j + 1) (clsReal j))
      (pqKeyOf sSt (clsReal j) (sendPtTs j)) (rnd (sendPtTs j) 32)
    ¬ MacTagForgeryOrCollision interp S g known salts msg ctxs := by
  intro j salts msg hmac_forg
  have hmac_fast := fun {salt seed pIk mIk : Bytes} {bsSalt : HwBytes} {seed_id pIk_id mIk_id : Nat}
      (hm : gamma interp S g (computeMac (trMsgKeys salt seed).macKey pIk mIk msg.wire) = gamma interp S g msg.mac)
      (h1 : gamma interp S g salt = bsSalt) (h2 : gamma interp S g seed = dagBytesReal seed_id)
      (h3 : gamma interp S g pIk = dagBytesReal pIk_id) (h4 : gamma interp S g mIk = dagBytesReal mIk_id) => by
    rw [gamma_computeMac_trMsgKeys_real S g hReal, h1, h2, h3, h4, hout.wire.gamma_eq, hout.mac.gamma_eq] at hm
    exact hm
  have hown_honest := fun {ctx : TrialCtx} {seed salt : Bytes} {seed_id pIk_id mIk_id : Nat}
      (htup : (if k = 24 then 13 else (k - 5) / 2 + 4, seed_id, pIk_id, mIk_id, (getSendRow j).wire_id) ∈ allSeedTuples)
      (h2 : gamma interp S g seed = dagBytesReal seed_id)
      (h3 : gamma interp S g ctx.peerIk = dagBytesReal pIk_id)
      (h4 : gamma interp S g ctx.myIk = dagBytesReal mIk_id)
      (hm : gamma interp S g (computeMac (trMsgKeys salt seed).macKey ctx.peerIk ctx.myIk msg.wire) = gamma interp S g msg.mac)
      (hor : (∃ s_id ∈ honestSaltIds.take (if k = 24 then 13 else (k - 5) / 2 + 4), gamma interp S g salt = dagBytesReal s_id) ∨
        (∃ eb, extraOwnSaltFor k = some eb ∧ gamma interp S g salt = eb)) =>
    hor.elim id fun ⟨eb, heb, h1⟩ => False.elim (not_extraOwnSalt_of_mac_eq_real heb htup (hmac_fast hm h1 h2 h3 h4))
  rcases hmac_forg with
    ⟨ctx, hctx, seed, hseed, k_salt, hk_salt, hmac_eq, _, hnoHonest⟩ |
    ⟨ctx, hctx, seed, hseed, k_salt, hk_salt, hmac_eq, ctx₀, hctx₀, seed₀, hseed₀, hne_seed, hcol⟩
  · obtain ⟨⟨seed_id, pIk_id, mIk_id, htup, hseed_bs, hpIk_bs, hmIk_bs⟩, hown⟩ := hAct ctx hctx seed hseed
    obtain ⟨s_id, hs_id, hk_eq⟩ := hown_honest htup hseed_bs hpIk_bs hmIk_bs hmac_eq (hown k_salt hk_salt)
    obtain ⟨hsalt, hsalt_mem, tsalt⟩ := wb.hsalts_rev s_id hs_id
    exact hnoHonest hsalt hsalt_mem (gamma_trMsgKeys_congr_salt_real hReal seed (tsalt.gamma_eq.trans hk_eq.symm))
  · obtain ⟨⟨seed_id, pIk_id, mIk_id, htup, hseed_bs, hpIk_bs, hmIk_bs⟩, hown⟩ := hAct ctx hctx seed hseed
    obtain ⟨s_id, hs_id, hk_bs⟩ := hown_honest htup hseed_bs hpIk_bs hmIk_bs hmac_eq (hown k_salt hk_salt)
    have hseed_target : gamma interp S g seed = dagBytesReal (getSendRow j).seed_id :=
      unique_seed_of_mac_eq_real wb.hj_lt htup hs_id (hmac_fast hmac_eq hk_bs hseed_bs hpIk_bs hmIk_bs) ▸ hseed_bs
    rcases hcol with ⟨salt₀, hsalt₀_mem, hmac₀_eq⟩ | ⟨peerIk₀, myIk₀, salt₀, w, hmac_term_eq, _⟩
    · obtain ⟨⟨seed_id₀, pIk_id₀, mIk_id₀, htup₀, hseed₀_bs, hpIk₀_bs, hmIk₀_bs⟩, hown₀⟩ :=
        hAct ctx₀ hctx₀ seed₀ hseed₀
      obtain ⟨s_id₀, hs_id₀, hsalt₀_bs⟩ :
          ∃ s_id₀ ∈ honestSaltIds.take (if k = 24 then 13 else (k - 5) / 2 + 4),
            gamma interp S g salt₀ = dagBytesReal s_id₀ := by
        rcases List.mem_append.mp hsalt₀_mem with hown_s | hhon_s
        · exact hown_honest htup₀ hseed₀_bs hpIk₀_bs hmIk₀_bs hmac₀_eq (hown₀ salt₀ hown_s)
        · obtain ⟨id₀, hid₀, tid₀⟩ := wb.hsalts salt₀ hhon_s; exact ⟨id₀, hid₀, tid₀.gamma_eq⟩
      have hseed₀_id_eq := unique_seed_of_mac_eq_real wb.hj_lt htup₀ hs_id₀
        (hmac_fast hmac₀_eq hsalt₀_bs hseed₀_bs hpIk₀_bs hmIk₀_bs)
      exact hne_seed (hseed_target.trans (hseed₀_id_eq ▸ hseed₀_bs).symm)
    · have hextr := congrArg extractMacSeed? hmac_term_eq
      change extractMacSeed? (computeMac (trMsgKeys (pqKeyOf sSt (clsReal j) (sendPtTs j)) (kdfCk sSt.cks).2).macKey
        sSt.myIk sSt.peerIk msg.wire) = _ at hextr
      rw [extractMacSeed?_computeMac, extractMacSeed?_computeMac] at hextr
      injection hextr with hseed₀_eq; subst hseed₀_eq
      exact hne_seed (hseed_target.trans hout.seed.gamma_eq.symm)

/-! ## 3. Call 3 (`bobStart`) and Whisper/Replay Clean Non-Collision Theorems -/

@[expose] def bobCtx3 (cls : Nat → Nat) (p : PreKeyFields) : TrialCtx :=
  let own := ((DY.Spqr.spqrRecv (DY.Spqr.spqrInit keys1.pqr spqrB2A)
    (pqMsgOf (stA1c cls) (cls 1) 38) (preKeySpqrIndex p)).map (·.2)).toList
  { peerIk := serializedIk (dhPk ikA)
    myIk := serializedIk (dhPk ikB)
    extra := [keys1.rk, keys1.ck, keys1.pqr, stA0.cks, (stA2c cls).cks, (kdfCk stA0.cks).2]
    ownSalts := own
    seed? := some (kdfCk (stA1c cls).cks).2 }

theorem bobTrials_at_3_or_nil_real (cls : Nat → Nat) (tr : ExecTrace) (p : PreKeyFields)
    (hpId : p.preKeyId = none) :
    let x : PreKeyRep := ⟨o1.ek, o1.ct, cleanSendMsg cls 1⟩
    let msg1 := encSig (stA1c cls) (rnd 39 (cls 1)) (pqKey1 cls) (rnd 38 32)
    bobTrials r0 tr p x msg1 = [] ∨ bobTrials r0 tr p x msg1 = [bobCtx3 cls p] := by
  dsimp only
  unfold bobTrials ProtocolSetup.ikAPubTerm ProtocolSetup.ikBPubTerm ProtocolSetup.spkSecTerm
    ProtocolSetup.ikBSecTerm ProtocolSetup.pqskSecTerm
  rw [hpId]; dsimp only; split
  · exact .inl rfl
  · right
    rw [setupPublic_0 (r := r0) (by decide), setupPublic_2 (r := r0) (by decide),
        setupSecret_1 (r := r0) (by decide), setupSecret_2 (r := r0) (by decide), setupSecret_r0_4]
    have hek_eq : o1.ek = dhPk (rnd 22 32) := by
      dsimp only [o1, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOut,
        Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOutOpt,
        Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOut,
        Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt]
      rw [Symbolic.Proofs.Tests.Shared.Composed.HonestSession.t4_length]; rfl
    have hss : (errToOption (kemDecap pqskB o1.ct)).getD (kemRejKey pqskB o1.ct) =
        (kemEncap (kemPk pqskB) (rnd 23 32)).2 := by rw [o1_ct_eq, kemDecap_kemEncap]; rfl
    have hkeys : pqxdhKdf (pqxdhIkm (agree (dhPk (randTerm 0 32)) (randTerm 10 32))
        (agree o1.ek (randTerm 5 32)) (agree o1.ek (randTerm 10 32))
        (Option.map (fun x => agree o1.ek x) none)
        (kemEncap (kemPk pqskB) (rnd 23 32)).2) = keys1 := by
      rw [hek_eq]
      dsimp only [Option.map, keys1, o1, Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOut,
        Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceOutOpt,
        Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOut,
        Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt,
        DY.Libsignal.PQXDH.aliceAgreement]
      rw [Symbolic.Proofs.Tests.Shared.Composed.HonestSession.t4_length,
          agree_comm (randTerm 0 32) (randTerm 10 32), agree_comm (rnd 22 32) (randTerm 5 32),
          agree_comm (rnd 22 32) (randTerm 10 32)]; rfl
    have hcc : (createChain keys1.rk (dhPk dhsA) (randTerm 10 32)).2 = stA0.cks := by
      change (createChain keys1.rk (dhPk dhsA) spkB).2 = (createChain keys1.rk (dhPk spkB) dhsA).2
      rw [createChain_comm keys1.rk dhsA spkB]
    rw [hss, hkeys,
        show (encSig (stA1c cls) (rnd 39 (cls 1)) (pqKey1 cls) (rnd 38 32)).ratchetKey = dhPk dhsA from rfl,
        show (encSig (stA1c cls) (rnd 39 (cls 1)) (pqKey1 cls) (rnd 38 32)).counter = 1 from rfl,
        show (encSig (stA1c cls) (rnd 39 (cls 1)) (pqKey1 cls) (rnd 38 32)).pqRatchet =
          pqMsgOf (stA1c cls) (cls 1) 38 from rfl, hcc]; rfl

private theorem safeMemo2_alice_init_state_real
    {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List Bytes}
    {st : TRState} (hh : HandshakeAtReal interp S g pts) (hpart_peer : st.peer = "bob")
    (hcore_eq : st.myIk = serializedIk (dhPk ikA) ∧ st.peerIk = serializedIk (dhPk ikB) ∧
                st.rk = stA0.rk ∧ st.dhs = dhsA ∧ st.sid = stA0.sid)
    (hrecv_eq : st.recv = [{ ratchetKey := dhPk spkB, chainKey := keys1.ck, index := 0, rIdx := 1 }])
    (hspqr : SafeMemoReal dagSize dagOp dagBytesReal interp S g pts st.spqr)
    (hcks : SafeMemoReal dagSize dagOp dagBytesReal interp S g pts st.cks) :
    SafeMemo2Real interp S g pts
      (DY.Comparse.serialize (⟨"alice", st⟩ : DY.PersistentLocalState.LocalState TRState)) := by
  refine safeMemo2_trState_of_dr_real (ls₀ := ⟨"alice", st⟩)
    (cLast := { ratchetKey := dhPk spkB, chainKey := keys1.ck, index := 0, rIdx := 1 })
    rfl rfl (Or.inl rfl) (Or.inr hpart_peer) hspqr (fun u hu => ?_)
    (fun c hc => by dsimp only at hc; rw [hrecv_eq, List.mem_singleton] at hc; subst hc; exact ⟨hh.pk2.safeMemo, hh.ck_init.safeMemo⟩)
    (by dsimp only; rw [hrecv_eq]; rfl) (by decide)
  dsimp only at hu
  rw [hcore_eq.1, hcore_eq.2.1, hcore_eq.2.2.1, hcore_eq.2.2.2.1, hcore_eq.2.2.2.2] at hu
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
  · exact hh.ik0s.safeMemo
  · exact hh.ik1s.safeMemo
  · exact hh.stA0_rk.safeMemo
  · exact hh.t_dhsA.safeMemo
  · exact hcks
  · exact hh.stA0_sid.safeMemo

attribute [local irreducible] Symbolic.BugInjection.hexBytes

private def ev3InFastLocal : HwBytes := hexBytes.go hexDigit (nfe_chars_of_hex (ev 3).input)

private theorem ev3In_eq_local : (ev 3).input = ev3InFastLocal := by
  rw [show (ev 3).input = hexBytes (nfe_str_of_hex (ev 3).input) from rfl,
      show (nfe_str_of_hex (ev 3).input) = String.ofList (nfe_chars_of_hex (ev 3).input) from rfl,
      hexBytes_ofList]; rfl

private theorem ev3_spqrIndex_check : ((parsePreKeyWire ev3InFastLocal).map preKeySpqrIndex) = some 2 := by
  decide +kernel

private theorem w0_kyber_row0_eq :
    ((w0.kyberPk == compKyberPk) && (w0.kyberSec.drop 1 == compKyberSk) &&
     (dagBytesReal 66 == compKyberE0)) = true := by decide +kernel

theorem kyberRow0_setup_eq_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hfit : evictedCompFitsReal (interp, W) r)
    (hCompat : GhostAndSemMatchSetup interp r S (gClean r clsReal)) :
    r.pqpkPubTerm = kemPk pqskB ∧ r.opaqueBytes r.pqpkPubTerm = compKyberPk ∧
    r.kyberSecB.drop 1 = compKyberSk ∧ gamma interp S (gClean r clsReal) (rnd 23 32) = compKyberE0 := by
  have hp := gClean_pinned_real hfit hCompat; have hrow := w0_kyber_row0_eq
  simp only [Bool.and_eq_true] at hrow
  exact ⟨by change setupPublic r 6 = kemPk pqskB; rw [setupPublic_eq_r0_real hfit 6]
            exact Symbolic.Swarm.CREF.b1_setupPublic_6 r0 (by decide),
    hfit.1.1.2.2.2.2.2.2.2.2.2.2.1.trans (beq_iff_eq.mp hrow.1.1),
    (congrArg (List.drop 1) hfit.1.1.2.2.2.2.2.2.2.2.2.2.2.2.1).trans (beq_iff_eq.mp hrow.1.2),
    by rw [show rnd 23 32 = randTerm 23 32 from rfl,
           gamma_randTerm_nz interp S (gClean r clsReal) (by decide : 32 ≠ 0), hp.base.sig23]
       exact beq_iff_eq.mp hrow.2⟩

private structure Bob3StepsReal (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (pts : List Bytes) : Prop where
  hh : HandshakeAtReal interp S g pts
  hspqr0 : SafeMemoReal dagSize dagOp dagBytesReal interp S g pts stA0.spqr
  hs0 : SendStepOutReal interp S g pts stA0 0
  hs1 : SendStepOutReal interp S g pts (stA1c clsReal) 1

private theorem bob3_steps_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {pts : List Bytes}
    (hfit : evictedCompFitsReal (interp, W) r) (hSpqr : RealSpqrSemantics S)
    (hCompat : GhostAndSemMatchSetup interp r S (gClean r clsReal))
    (hpt0 : randTerm (sendPtTs 0) 32 ∈ pts) (hpt1 : randTerm (sendPtTs 1) 32 ∈ pts) :
    Bob3StepsReal interp S (gClean r clsReal) pts := by
  have hpinned := gClean_pinned_real hfit hCompat
  have hh := handshake_termAt_real (pts := pts) hfit.1.2.1 hfit.1.2.2 hpinned.base
  have hspqr0 : SafeMemoReal dagSize dagOp dagBytesReal interp S (gClean r clsReal) pts stA0.spqr :=
    safeMemoReal_spqrInit hh.pqr.safeMemo (safeMemoReal_lit_short (by decide))
  have hs0 : SendStepOutReal interp S (gClean r clsReal) pts stA0 0 :=
    send_step_at_real hfit.1.2.2 hSpqr hpinned (by decide) hpt0 rfl hspqr0
      (gamma_spqrInit_a2b_real interp (gClean r clsReal) hSpqr hh.pqr.gamma_eq)
      ⟨fun _ => ⟨rfl, hh.pqr.gamma_eq⟩, fun h => absurd h (by decide)⟩
      hh.pk4 hh.ik0s hh.ik1s hh.stA0_cks rfl rfl
  have hs1 : SendStepOutReal interp S (gClean r clsReal) pts (stA1c clsReal) 1 :=
    send_step_at_real hfit.1.2.2 hSpqr hpinned (by decide) hpt1 rfl hs0.spqr_sm hs0.spqr_bytes
      ⟨fun h => absurd h (by decide), fun _ => not_initState_sendStOf _ _ _⟩
      hh.pk4 hh.ik0s hh.ik1s hs0.cks_next rfl rfl
  exact ⟨hh, hspqr0, hs0, hs1⟩

theorem safeMemo2_bobStart3_real
    {interp : ExternInterpretation} {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {p : PreKeyFields} {msg1 : TRSignalMsg}
    (hfit : evictedCompFitsReal (interp, W) r) (hSpqrMatch : RealSpqrMatch S)
    (hCompat : GhostAndSemMatchSetup interp r S (gClean r clsReal))
    (hpId : p.preKeyId = none)
    (hparse : parseTrSignalMsg (cleanPreKeyRep r clsReal cleanSpqrIdxs).msg = some msg1) :
    let g := gClean r clsReal
    let tr := runTrace r (ssClean clsReal cleanSpqrIdxs 3)
    let vis := visClean r clsReal 3
    let salts := honestSaltsOf r (ssClean clsReal cleanSpqrIdxs 3)
    let x := cleanPreKeyRep r clsReal cleanSpqrIdxs
    (∀ t ∈ prefixTerms r tr vis, SafeMemo2Real interp S g (plaintextTerms vis) t) ∧
    (∀ t ∈ [x.ek, x.ct, x.msg] ++ (bobTrials r tr p x msg1).flatMap (trialTerms salts msg1),
      SafeMemo2Real interp S g (plaintextTerms vis) t) := by
  dsimp only
  have hReal : RealPrimsMatch interp := hfit.1.2.2
  have hpinned := gClean_pinned_real hfit hCompat
  obtain ⟨hst_sum, hsec_sum, hsalts_sum, hrep_eq⟩ := summary_at_3 clsReal cleanSpqrIdxs
  have hrep_r : cleanPreKeyRep r clsReal cleanSpqrIdxs = ⟨o1.ek, o1.ct, cleanSendMsg clsReal 1⟩ :=
    (cleanPreKeyRep_eq_r0_real hfit clsReal cleanSpqrIdxs).trans hrep_eq
  have htr_eq : runTrace r (ssClean clsReal cleanSpqrIdxs 3) =
      runTrace r0 (ssClean clsReal cleanSpqrIdxs 3) := runTrace_eq_r0_real hfit _
  have hsalts_r0 : honestSaltsOf r (ssClean clsReal cleanSpqrIdxs 3) =
      honestSaltsOf r0 (ssClean clsReal cleanSpqrIdxs 3) := honestSaltsOf_eq_r0_real hfit _
  have hmsg_eq : msg1 = encSig (stA1c clsReal) (rnd 39 (clsReal 1)) (pqKey1 clsReal) (rnd 38 32) := by
    rw [hrep_r] at hparse; dsimp only at hparse
    have hp1 : parseTrSignalMsg (cleanSendMsg clsReal 1) =
        some (encSig (stA1c clsReal) (rnd 39 (clsReal 1)) (pqKey1 clsReal) (rnd 38 32)) := parse_encMsg _ _ _ _
    rw [hp1] at hparse; injection hparse with h; exact h.symm
  obtain ⟨hvis_pts0, hvis_sends0⟩ := visClean_pts_and_sends 3 (by decide)
  have hvis_eq := visClean_eq_r0_real hfit clsReal 3
  set pts := plaintextTerms (visClean r clsReal 3)
  have hpts_eq : pts = [randTerm (sendPtTs 0) 32, randTerm (sendPtTs 1) 32] := by
    change plaintextTerms (visClean r clsReal 3) = _; rw [hvis_eq, hvis_pts0]; rfl
  have hpt0_mem : randTerm (sendPtTs 0) 32 ∈ pts := by rw [hpts_eq]; simp
  have hpt1_mem : randTerm (sendPtTs 1) 32 ∈ pts := by rw [hpts_eq]; simp
  obtain ⟨hh, hspqr0, hs0, hs1⟩ :=
    bob3_steps_real hfit (realSpqrSemantics_of_match hSpqrMatch) hCompat hpt0_mem hpt1_mem
  have hbt3 := bobTrials_at_3_or_nil_real clsReal (runTrace r0 (ssClean clsReal cleanSpqrIdxs 3)) p hpId
  refine ⟨fun t ht => ?_, fun t ht => ?_⟩
  · unfold prefixTerms principalTerms storedStates at ht
    rw [htr_eq, setupTrace_eq_r0_real hfit] at ht; simp only [List.mem_append] at ht
    rcases ht with ((hsend | hstate) | hsec) | hpt
    · rw [hvis_eq] at hsend
      rcases hvis_sends0 t hsend with rfl | rfl | ⟨j, hj, rfl⟩
      · exact safeMemoReal_toSafeMemo2Real hh.ek.safeMemo
      · exact safeMemoReal_toSafeMemo2Real hh.ct.safeMemo
      · rcases (show j = 0 ∨ j = 1 by dsimp [RecvMemoRealWalk1.nSendsClean] at hj; omega) with rfl | rfl
        · exact safeMemoReal_toSafeMemo2Real hs0.wmac.safeMemo
        · exact safeMemoReal_toSafeMemo2Real hs1.wmac.safeMemo
    · change t ∈ (storedStates r0 (runTrace r0 (ssClean clsReal cleanSpqrIdxs 3))).map DY.Comparse.serialize at hstate
      rw [hst_sum, show (allStates24 clsReal).take 3 = [⟨"alice", stA0⟩, ⟨"alice", stA1c clsReal⟩, ⟨"alice", stA2c clsReal⟩] from rfl] at hstate
      simp only [List.map, List.mem_cons, List.not_mem_nil, or_false] at hstate
      rcases hstate with rfl | rfl | rfl
      · exact safeMemo2_alice_init_state_real hh rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl hspqr0 hh.stA0_cks.safeMemo
      · exact safeMemo2_alice_init_state_real hh rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl hs0.spqr_sm hs0.cks_next.safeMemo
      · exact safeMemo2_alice_init_state_real hh rfl ⟨rfl, rfl, rfl, rfl, rfl⟩ rfl hs1.spqr_sm hs1.cks_next.safeMemo
    · rw [hsec_sum] at hsec; exact safeMemoReal_toSafeMemo2Real (pqSecrets_safeMemo_real hh t hsec)
    · have hpt' : t ∈ [randTerm (sendPtTs 0) 32, randTerm (sendPtTs 1) 32] := hpts_eq ▸ hpt
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt'
      rcases hpt' with rfl | rfl
      · exact safeMemoReal_toSafeMemo2Real (safeMemoReal_plaintext hpt0_mem
          (by rw [hpinned.send_pt 0 (by decide)]; exact sendPtBytes_len_lt8 (by decide)))
      · exact safeMemoReal_toSafeMemo2Real (safeMemoReal_plaintext hpt1_mem
          (by rw [hpinned.send_pt 1 (by decide)]; exact sendPtBytes_len_lt8 (by decide)))
  · rw [hrep_r, bobTrials_eq_r0_real hfit, htr_eq, hsalts_r0, hmsg_eq] at ht
    have ht_full : t ∈ [o1.ek, o1.ct, cleanSendMsg clsReal 1] ++
        ([bobCtx3 clsReal p]).flatMap (trialTerms (honestSaltsOf r0 (ssClean clsReal cleanSpqrIdxs 3))
          (encSig (stA1c clsReal) (rnd 39 (clsReal 1)) (pqKey1 clsReal) (rnd 38 32))) := by
      rcases hbt3 with hbt | hbt <;> rw [hbt] at ht
      · simp only [List.flatMap_nil, List.append_nil] at ht; exact List.mem_append_left _ ht
      · exact ht
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.flatMap_cons, List.flatMap_nil] at ht_full
    rcases ht_full with (rfl | rfl | rfl) | htrial
    · exact safeMemoReal_toSafeMemo2Real hh.ek.safeMemo
    · exact safeMemoReal_toSafeMemo2Real hh.ct.safeMemo
    · exact safeMemoReal_toSafeMemo2Real hs1.wmac.safeMemo
    · refine safeMemoReal_toSafeMemo2Real (safeMemoReal_of_seedTrialOk hReal
        (salts := honestSaltsOf r0 (ssClean clsReal cleanSpqrIdxs 3)) (ctx := bobCtx3 clsReal p)
        (nSalts := 3) (seed_id := 124) (pIk_id := 30) (mIk_id := 31) (wire_id := 133)
        (by decide) ?_ ?_ hs1.ct.safeMemo hh.ik0s hh.ik1s hs1.wire
        (fun _ hseed => by dsimp only [bobCtx3] at hseed; cases hseed; exact hs1.seed) t htrial)
      · intro salt hsalt
        rw [hsalts_sum, show (allSalts13 clsReal).take 3 = [DY.Spqr.zeroKey, pqKey0 clsReal, pqKey1 clsReal] from rfl] at hsalt
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsalt
        rcases hsalt with rfl | rfl | rfl
        · exact ⟨8, by decide, termAtReal_lit_b (by decide +kernel)⟩
        · exact ⟨100, by decide, hs0.pqKey⟩
        · exact ⟨120, by decide, hs1.pqKey⟩
      · intro u hu; dsimp only [bobCtx3] at hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hh.rk_init.safeMemo
        · exact hh.ck_init.safeMemo
        · exact hh.pqr.safeMemo
        · exact hh.stA0_cks.safeMemo
        · exact hs1.cks_next.safeMemo
        · exact hs0.seed.safeMemo

theorem not_bobStartCollides_clean_real
    {interp : ExternInterpretation} {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {p : PreKeyFields}
    (hfit : evictedCompFitsReal (interp, W) r) (hSpqrMatch : RealSpqrMatch S)
    (hCompat : GhostAndSemMatchSetup interp r S (gClean r clsReal))
    (hp : parsePreKeyWire (ev 3).input = some p) :
    ¬ BobSessionStartCollidesOrImplicitRejectsOn interp r S (gClean r clsReal)
        (runTrace r (ssClean clsReal cleanSpqrIdxs 3)) (visClean r clsReal 3)
        (honestSaltsOf r (ssClean clsReal cleanSpqrIdxs 3)) p (cleanPreKeyRep r clsReal cleanSpqrIdxs) := by
  have hReal : RealPrimsMatch interp := hfit.1.2.2
  have hSpqr : RealSpqrSemantics S := realSpqrSemantics_of_match hSpqrMatch
  obtain ⟨_, _, hsalts_sum, hrep_eq⟩ := summary_at_3 clsReal cleanSpqrIdxs
  obtain ⟨hpq_term, hpq_bytes, hsk_bytes, he_bytes⟩ := kyberRow0_setup_eq_real hfit hCompat
  have hrep_r : cleanPreKeyRep r clsReal cleanSpqrIdxs = ⟨o1.ek, o1.ct, cleanSendMsg clsReal 1⟩ :=
    (cleanPreKeyRep_eq_r0_real hfit clsReal cleanSpqrIdxs).trans hrep_eq
  have hparse1 : parseTrSignalMsg (cleanPreKeyRep r clsReal cleanSpqrIdxs).msg =
      some (encSig (stA1c clsReal) (rnd 39 (clsReal 1)) (pqKey1 clsReal) (rnd 38 32)) := by
    rw [hrep_r]; exact parse_encMsg _ _ _ _
  have hpId : p.preKeyId = none := (ev3_full_fields hp).2.2.1
  unfold BobSessionStartCollidesOrImplicitRejectsOn; rw [hparse1]; dsimp only
  rintro (hkm | hmemo | hmac_forg)
  · rw [hrep_r] at hkm
    exact not_kyberMismatchOn_compKyberRow0 hReal (by dsimp only; rw [o1_ct_eq, hpq_term])
      hpq_bytes hsk_bytes he_bytes hkm
  · obtain ⟨hPref, hNew⟩ := safeMemo2_bobStart3_real hfit hSpqrMatch hCompat hpId hparse1
    rw [memoCollisionOn_eq_r0_real hfit] at hmemo
    refine not_memoCollisionOn_of_safeMemo2_real
      (fun t ht => by
        rw [List.append_nil]
        exact hPref t (by unfold prefixTerms principalTerms storedStates at ht ⊢; rwa [setupTrace_eq_r0_real hfit]))
      (fun t ht => by rw [List.append_nil]; exact hNew t ht) hmemo
  · rw [hrep_r, bobTrials_eq_r0_real hfit, runTrace_eq_r0_real hfit, honestSaltsOf_eq_r0_real hfit] at hmac_forg
    have hidx2 : preKeySpqrIndex p = 2 := by
      have hc_idx := ev3_spqrIndex_check
      rw [← ev3In_eq_local, hp, Option.map_some, Option.some.injEq] at hc_idx; exact hc_idx
    rcases bobTrials_at_3_or_nil_real clsReal (runTrace r0 (ssClean clsReal cleanSpqrIdxs 3)) p hpId with hbt | hbt
    · rw [hbt] at hmac_forg; rcases hmac_forg with ⟨_, ⟨⟩, _⟩ | ⟨_, ⟨⟩, _⟩
    · rw [hbt] at hmac_forg
      obtain ⟨hh, _, _, hs1⟩ := bob3_steps_real (pts := [randTerm (sendPtTs 0) 32, randTerm (sendPtTs 1) 32])
        hfit hSpqr hCompat (by simp) (by simp)
      rcases hmac_forg with
        ⟨ctx, hctx, seed, hseed, k_salt, hk_salt, _, _, hnoHonest⟩ |
        ⟨ctx, hctx, seed, hseed, _, _, _, ctx₀, hctx₀, seed₀, hseed₀, hne_seed, _⟩
      · rw [List.mem_singleton] at hctx; subst hctx; dsimp only [bobCtx3] at hk_salt; rw [hidx2] at hk_salt
        have hrecv2 := spqrRecv_init_pos keys1.pqr (pqMsgOf (stA1c clsReal) (clsReal 1) 38)
          .b2a 2 (by decide) (bytesToLiteral_spqrSendMsg _ _)
        rw [show DY.Spqr.encodeSpqrDirectionParams .b2a = spqrB2A from rfl] at hrecv2
        rw [hrecv2] at hk_salt; simp only [Option.map_some, Option.toList_some, List.mem_singleton] at hk_salt
        subst hk_salt
        rw [show DY.Spqr.encodeSpqrDirectionParams DY.Spqr.Direction.b2a.flip = spqrA2B from rfl] at hnoHonest
        exact hnoHonest (pqKey1 clsReal) (by rw [hsalts_sum]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          (gamma_trMsgKeys_congr_salt_real hReal seed
            (hs1.pqKey.gamma_eq.trans (gamma_bob3_chainKey2_real interp (gClean r clsReal) hSpqr hh.pqr.gamma_eq).symm))
      · rw [List.mem_singleton] at hctx hctx₀; subst hctx hctx₀
        rw [hseed] at hseed₀; injection hseed₀ with hseed_eq
        exact hne_seed (congrArg (gamma interp S (gClean r clsReal)) hseed_eq)

private theorem whisper_ctxs_both_real
    {interp : ExternInterpretation} {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {k : Nat} {sSt : TRState}
    (hfit : evictedCompFitsReal (interp, W) r) (hSpqrMatch : RealSpqrMatch S)
    (hk : k ∈ whisperOrReplayIndices)
    (wb : WhisperPrefixBundleReal k interp S (gClean r clsReal) (visClean r clsReal k))
    (hsSt_dhs : sSt.dhs = rnd (whisperMsgMeta k).1 32) (hsSt_ns : sSt.ns = 0)
    (hout : SendStepOutReal interp S (gClean r clsReal) (plaintextTerms (visClean r clsReal k)) sSt
      (if k = 24 then 0 else (k - 5) / 2 + 2)) :
    let j := if k = 24 then 0 else (k - 5) / 2 + 2
    let g := gClean r clsReal
    let vis := visClean r clsReal k
    let tr := runTrace r0 (ssClean clsReal cleanSpqrIdxs k)
    let salts := honestSaltsOf r0 (ssClean clsReal cleanSpqrIdxs k)
    let msg := encSig sSt (rnd (sendPtTs j + 1) (clsReal j))
      (pqKeyOf sSt (clsReal j) (sendPtTs j)) (rnd (sendPtTs j) 32)
    ∀ ctx ∈ whisperTrials interp r0 S g tr msg,
      (∀ t ∈ trialTerms salts msg ctx,
        SafeMemoReal dagSize dagOp dagBytesReal interp S g (plaintextTerms vis) t) ∧
      ActiveWhisperCtxReal k interp S g ctx := by
  have hSpqr := realSpqrSemantics_of_match hSpqrMatch
  intro j g vis tr salts msg ctx hctx
  rw [whisperTrials_eq_of_skipped] at hctx
  simp only [show msg.version = messageVersion from rfl, ↓reduceIte] at hctx
  obtain ⟨st, hst_avail, hctx_st⟩ := List.mem_flatMap.mp hctx
  unfold availableStates at hst_avail
  obtain ⟨ls, hls_mem, rfl⟩ := List.mem_map.mp hst_avail
  obtain ⟨i, hi_l, hls_get⟩ := exists_idx_of_mem_local ⟨"alice", stA0⟩ hls_mem
  have htk_len : (stateMetas.take k).length = k := by
    rw [List.length_take, show stateMetas.length = 24 from rfl]; have := wb.hk_le; omega
  have hi_tk : i < (stateMetas.take k).length := wb.hstates.1 ▸ hi_l
  have hi : i < k := htk_len ▸ hi_tk
  have sw := wb.hstates.2.2.2 i hi_tk
  rw [hls_get, getD_take_of_lt_real k stateMetas i meta0 hi] at sw
  rw [List.map_append] at hctx_st
  rcases List.mem_append.mp hctx_st with hchains | hskip_c
  · rcases List.mem_append.mp hchains with hexist | hnew
    · exact existing_and_skipped_trials_real hfit.1.2.2 hSpqr hk wb hi sw hsSt_dhs hsSt_ns hout ctx (List.mem_append_left _ hexist)
    · exact new_chain_trials_real hfit.1.2.1 hfit.1.2.2 hSpqr hk wb hi sw hsSt_dhs hsSt_ns hout ctx hnew
  · exact existing_and_skipped_trials_real hfit.1.2.2 hSpqr hk wb hi sw hsSt_dhs hsSt_ns hout ctx (List.mem_append_right _ hskip_c)

theorem safeMemo2_whisper_real
    {interp : ExternInterpretation} {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {k : Nat} {msg : TRSignalMsg}
    (hfit : evictedCompFitsReal (interp, W) r) (hSpqrMatch : RealSpqrMatch S)
    (hk : k ∈ whisperOrReplayIndices)
    (hCompat : GhostAndSemMatchSetup interp r S (gClean r clsReal))
    (hparse : parseTrSignalMsg (cleanRecvTerm r clsReal cleanSpqrIdxs k) = some msg) :
    let g := gClean r clsReal
    let tr := runTrace r (ssClean clsReal cleanSpqrIdxs k)
    let vis := visClean r clsReal k
    let salts := honestSaltsOf r (ssClean clsReal cleanSpqrIdxs k)
    (∀ t ∈ prefixTerms r tr vis, SafeMemo2Real interp S g (plaintextTerms vis) t) ∧
    (∀ t ∈ cleanRecvTerm r clsReal cleanSpqrIdxs k ::
        (whisperTrials interp r S g tr msg).flatMap (trialTerms salts msg),
      SafeMemo2Real interp S g (plaintextTerms vis) t) := by
  dsimp only
  have wb := prefix_safe_at_whisper_real hfit hSpqrMatch hk hCompat
  obtain ⟨sSt, hrecv_eq, _, hsSt_dhs, hsSt_ns, hout⟩ := wb.sender
  set j := if k = 24 then 0 else (k - 5) / 2 + 2
  set msg' := encSig sSt (rnd (sendPtTs j + 1) (clsReal j)) (pqKeyOf sSt (clsReal j) (sendPtTs j)) (rnd (sendPtTs j) 32)
  have htr_eq := runTrace_eq_r0_real hfit (ssClean clsReal cleanSpqrIdxs k)
  have ht0_eq := cleanRecvTerm_eq_r0_real hfit clsReal cleanSpqrIdxs k
  have hmsg_eq : msg = msg' := by
    rw [ht0_eq, hrecv_eq] at hparse
    have hp : parseTrSignalMsg (sendMsgOf sSt (clsReal j) (sendPtTs j)) = some msg' := parse_encMsg _ _ _ _
    rw [hp] at hparse; injection hparse with h; exact h.symm
  have hpref_eq : prefixTerms r (runTrace r (ssClean clsReal cleanSpqrIdxs k)) (visClean r clsReal k) =
      prefixTerms r0 (runTrace r0 (ssClean clsReal cleanSpqrIdxs k)) (visClean r clsReal k) := by
    unfold prefixTerms principalTerms storedStates; rw [htr_eq, setupTrace_eq_r0_real hfit]
  have htr_w : whisperTrials interp r S (gClean r clsReal) (runTrace r (ssClean clsReal cleanSpqrIdxs k)) msg' =
      whisperTrials interp r0 S (gClean r clsReal) (runTrace r0 (ssClean clsReal cleanSpqrIdxs k)) msg' := by
    unfold whisperTrials ownKeys availableStates storedStates; rw [htr_eq, setupTrace_eq_r0_real hfit]
  have hctxs := whisper_ctxs_both_real hfit hSpqrMatch hk wb hsSt_dhs hsSt_ns hout
  refine ⟨fun t ht => wb.hPref t (hpref_eq ▸ ht), fun t ht => ?_⟩
  rw [ht0_eq, hmsg_eq, htr_w, honestSaltsOf_eq_r0_real hfit] at ht
  rcases List.mem_cons.mp ht with rfl | hflat
  · rw [(summary_at_whisperOrReplay clsReal cleanSpqrIdxs hk).2.2.2.2]
    exact safeMemoReal_toSafeMemo2Real hout.wmac.safeMemo
  · obtain ⟨ctx, hctx, ht_trial⟩ := List.mem_flatMap.mp hflat
    exact safeMemoReal_toSafeMemo2Real ((hctxs ctx hctx).1 t ht_trial)

theorem not_recvCollisionOn_clean_real
    {interp : ExternInterpretation} {W : CryptoVerification.SignalSession.CliHooks}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {k : Nat}
    (hfit : evictedCompFitsReal (interp, W) r) (hSpqrMatch : RealSpqrMatch S)
    (hk : k ∈ whisperOrReplayIndices)
    (hCompat : GhostAndSemMatchSetup interp r S (gClean r clsReal)) :
    ¬ RecvCollisionOn interp r S (gClean r clsReal)
        (runTrace r (ssClean clsReal cleanSpqrIdxs k)) (visClean r clsReal k)
        (honestSaltsOf r (ssClean clsReal cleanSpqrIdxs k))
        (cleanRecvTerm r clsReal cleanSpqrIdxs k) := by
  rw [recvCollisionOn_eq_r0_real hfit, runTrace_eq_r0_real hfit,
      honestSaltsOf_eq_r0_real hfit, cleanRecvTerm_eq_r0_real hfit]
  have wb := prefix_safe_at_whisper_real hfit hSpqrMatch hk hCompat
  obtain ⟨sSt, hrecv_eq, _, hsSt_dhs, hsSt_ns, hout⟩ := wb.sender
  set j := if k = 24 then 0 else (k - 5) / 2 + 2
  set msg := encSig sSt (rnd (sendPtTs j + 1) (clsReal j)) (pqKeyOf sSt (clsReal j) (sendPtTs j)) (rnd (sendPtTs j) 32)
  have hparse : parseTrSignalMsg (cleanRecvTerm r0 clsReal cleanSpqrIdxs k) = some msg := by
    rw [hrecv_eq]; exact parse_encMsg _ _ _ _
  have hctxs := whisper_ctxs_both_real hfit hSpqrMatch hk wb hsSt_dhs hsSt_ns hout
  unfold RecvCollisionOn; dsimp only; rw [hparse]; dsimp only
  rintro (hmemo | hmac_forg)
  · refine not_memoCollisionOn_of_safeMemo2_real
      (fun t ht => by rw [List.append_nil]; exact wb.hPref t ht)
      (fun t ht => by
        rw [List.append_nil]
        rcases List.mem_cons.mp ht with rfl | hflat
        · rw [(summary_at_whisperOrReplay clsReal cleanSpqrIdxs hk).2.2.2.2]
          exact safeMemoReal_toSafeMemo2Real hout.wmac.safeMemo
        · obtain ⟨ctx, hctx, ht_trial⟩ := List.mem_flatMap.mp hflat
          exact safeMemoReal_toSafeMemo2Real ((hctxs ctx hctx).1 t ht_trial)) hmemo
  · exact not_macTagForgery_whisper_real hfit.1.2.2 wb hout (fun ctx hctx => (hctxs ctx hctx).2) hmac_forg

end

end Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealCheck
