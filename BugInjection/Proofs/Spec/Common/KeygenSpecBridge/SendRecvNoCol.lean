/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Framework.CliShapePlaced
public import BugInjection.Framework.KeygenShape
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Trunc
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.SymEnc
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.TrWireMsg
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.EquationalTheory.Concat
import DyLeanLemmas.DY.EquationalTheory.Literal
import DyLeanLemmas.DY.EquationalTheory.Sign
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import Symbolic.Proofs.Swarm.COMPOSED.CompPresPQXDH
import Symbolic.Proofs.Swarm.CREF.TR.PQModelRunNil
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionBase
import Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase

/-!
# Blocks 2 & 3: Trivial Non-Collisions, Shared `MemoInv` Kit, and `.send` Memo Projection

Proves:
1. Unconditional `NextEventCollidesKeygen` refutations on `.init`, `.keygen`, non-exit-0 `.recv`,
   and non-v4 `.recv`;
2. Parametric `MemoInv` closure kit (including `memoInv_attackerKnows` and key-schedule closure)
   shared with `SendLift`;
3. Unconditional `.send` memo-collision projection `memoCollisionOnKeygen_send_to_legacy` and
   `not_nextEventCollidesKeygen_send_of_legacy_noMemo`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 400000

namespace BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendRecvNoCol

open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (Cmd Inputs Outcome)
open DY (ExecTrace ExecTraceTypes Participant ReachabilityConfig Trace Traceful)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent EnvEvent RunEvent)
open DY.Libsignal.PQXDH
  (BobKeyHandles BundleHandles HandshakeKeys KeyKind PQXDHState PQXDHEvent PreKeyMsgHandles
   agree aliceAgreement aliceHandshake bobAgreement bobHandshake encodeEC encodeKEM errToOption
   getKey lookupIdentity pqxdhIkm pqxdhKdf serializedIk)
open DY.Libsignal.PQXDH.Refinement (PreKeyFields parsePreKeyWire)
open DY.Libsignal.TripleRatchet
  (KeyComponent PendingDecrypt RecvChain SessionInfo TREvent TRSignalMsg TRState chainKeyAt
   computeMac consumeMessageKey createChain decryptInMemory dhRatchetStep ensureReceiverChain
   findRecvChain guardTrace hkdfBlock1 hkdfBlock2 hkdfBlock3 hmac initAliceState initBobState
   kdfCk kdfRk logMessageKeyAndStore logSkippedKeys messageDecrypt messageDecryptSkipped
   messageEncrypt parseTrSignalMsg receiveSignalMsg recvHalfStep setRecvChain trHonestWireMsg
   trMsgKeys verifyMacAndDecrypt)
open DY.Libsignal.TripleRatchet.Refinement (wireWhisperTag)
open DY.Libsignal.Composed (ComposedEvent aliceStart bobStart)
open DY.Libsignal.Composed.Refinement
  (BundlePreKeyIds BytesMatchEntry ConcretizedTerm Explains Ghost GhostWF MatchesEventsAt
   MemoCollisionOn OpaqueSymbolSemantics ProtocolSetup RunMatches Step StepsWF VisByteLayout
   VisEntry VisEventKind aliceDraws aliceVis assumedInjective concretizeAll concretizeConcat
   concretizeDh concretizeDhPk concretizeKdf concretizeKemEncap concretizeKemPk concretizeKemRej
   concretizeKemSS concretizeLit concretizeRandom concretizeSign concretizeSpqrChainKey
   concretizeSpqrInit concretizeSpqrRecvKey concretizeSpqrRecvState concretizeSpqrSendKey
   concretizeSpqrSendMsg concretizeSpqrSendState concretizeSym concretizeTrWire concretizeTrunc
   concretizeVariant concretizeVk encDraws encSendEntry exposures gamma gamma' lastSent litOf
   newIndices newRandoms node opaqueNode pendingPreKey plaintextTerms prefixTerms principalTerms
   ptEntryAt randTerm rngEntry runSteps runTrace setupTrace spqrKeyNode stepIn stepView
   storedStates)
open DY.Libsignal.Composed.Refinement.Cli (RealSpqrMatch realCliHooks)
open DY.Libsignal.Composed.Refinement.Keygen
  (BundlePreKeyIdsKg BytesMatchEntryKeygen CliEventKg ExplainsKeygen ExternContractsHoldKeygen
   GhostWFKeygen KeygenBoot KeygenSetup MatchesEventsAtKeygen MemoCollisionOnKeygen
   NextEventCollidesKeygen RealPrimsMatchKg assumedInjectiveKg keygenCoinsLen keygenRegId
   plaintextTermsKg prefixTermsKeygen principalTermsKeygen ptEntryAtKg realOpaqueSem runTraceN
   setupRandomsAtN setupTraceN)
open Symbolic.BugInjection (PQXDHSpqrSetup)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
  (CliSetupMatchesRealPinned compRecordsReal)
open Symbolic.Swarm.COMPOSED.CompPresPQXDH
  (at?_append_cases at?_append_eq at?_append_of_lt baseAttackerKnows_append_cEv
   baseAttackerKnows_append_ev baseAttackerKnows_append_net baseAttackerKnows_append_rnd
   baseAttackerKnows_append_st baseAttackerKnows_append_trEv baseAttackerKnows_append_trSt)
open Symbolic.Swarm.CREF.TR (EvE NetE RndE setupTr4 setupTr5)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (bool_serialize_singleton concatPrefixes_append_eq concatPrefixes_cons concatPrefixes_nil
   recvChain_serialize_eq recvList_serialize_cons recvList_serialize_nil
   serialize_local_pqxdh_eq_bridge serialize_local_tr_eq_bridge slowBytes_serialize_eq
   slowNat_serialize_succ slowNat_serialize_zero slowString_serialize_eq
   uint32_serialize_singleton)
open Symbolic.Proofs.Tests.CliNonvacuity.PtNoCollisionBase
  (runSteps_append runSteps_le step_le_next)
open Symbolic.Proofs.Tests.CliNonvacuity.WitnessBase (length_hmacWith_32)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (KeygenCompatLegacy appendGenPq appendGenSpk checkEnvEventClean checkEventsCompat
   checkEventsCompatAt checkRunEventCompat cliSetupMatchesRealPinned_of_keygen cmdEq_eq_true_iff
   envEventEq_eq_true_iff patchInterpForKeygen_externContracts realKemPk_length
   realSpqrMatch_bridgeSem setupRandomsAtN_eq setupTr4_length setupTr5_length setupTraceNExplicit
   setupTraceN_eq_explicit setupTrace_eq_explicit)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TraceRunKit
  (CEvE TREvE TRStE aliceStart_newRandoms aliceStart_run_shape appendGenPq_len appendGenSpk_len
   append_length at?_le_some at?_of_ge at?_setupTr4_none at?_setupTr5_none
   at?_setupTraceNExplicit_none baseAttackerKnows_appendGenPq baseAttackerKnows_appendGenSpk
   baseAttackerKnows_setupTr4 baseAttackerKnows_setupTr5 bobStart_run_shape expose_step_cases
   exposures_kind_leak getEventAt_append_other getEventAt_eq_map getLocalStateAt_le
   getLocalStateAt_lt_len getMessageSentAt_eq_map messageDecryptSkipped_run_shape
   messageDecrypt_run_shape messageEncrypt_run_shape run_bind_some run_bind_tr_eq run_genRand_eq
   run_getEntry_trEv_some run_getKey_some run_getLocalState_some run_guardTrace_some run_guard_some
   run_logEvent_eq run_lookupIdentity_some run_receiveMessage_some run_receiveSignalMsg_some
   run_sendMessage_eq run_storeLocalState_eq run_traceLength_eq run_verifyMacAndDecrypt_tr
   stepIn_next_eq stepIn_ok_exists stepsWF_append)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesInd
  (composedBytes_ind rec_eq_concretizeAll termDepth termDepth_concat termDepth_dhPk
   termDepth_dh_pack termDepth_kdf termDepth_kemEncap termDepth_kemPk termDepth_kemRej
   termDepth_kemSS termDepth_rand termDepth_sign termDepth_spqrChainKey termDepth_spqrInit
   termDepth_spqrRecvKey termDepth_spqrRecvSt termDepth_spqrSendKey termDepth_spqrSendMsg
   termDepth_spqrSendSt termDepth_sym termDepth_trWire termDepth_trunc termDepth_var termDepth_vk)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProjDefs
  (ProjCfg SafeTerm isFillKemPk isFillKemRej isFillSign projGhost projTerm projTerm_concat
   projTerm_dhPk projTerm_dh_pack projTerm_kdf projTerm_kemEncap projTerm_kemPk projTerm_kemRej
   projTerm_kemSS projTerm_rand projTerm_sign projTerm_spqrChainKey projTerm_spqrInit
   projTerm_spqrRecvKey projTerm_spqrRecvSt projTerm_spqrSendKey projTerm_spqrSendMsg
   projTerm_spqrSendSt projTerm_sym projTerm_trWire projTerm_trunc projTerm_var projTerm_vk
   safeTerm_concat safeTerm_dhPk safeTerm_dh_pack safeTerm_kdf safeTerm_kemEncap safeTerm_kemPk
   safeTerm_kemRej safeTerm_kemSS safeTerm_lit safeTerm_rand safeTerm_sign safeTerm_spqrChainKey
   safeTerm_spqrInit safeTerm_spqrRecvKey safeTerm_spqrRecvSt safeTerm_spqrSendKey
   safeTerm_spqrSendMsg safeTerm_spqrSendSt safeTerm_sym safeTerm_trWire safeTerm_trunc
   safeTerm_var safeTerm_vk)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProj
  (FillAllowed ProjHyps fillAllowed_concat fillAllowed_dhPk fillAllowed_dh_pack fillAllowed_kdf
   fillAllowed_kemEncap fillAllowed_kemPk fillAllowed_kemRej fillAllowed_kemSS fillAllowed_rand
   fillAllowed_sign fillAllowed_spqrChainKey fillAllowed_spqrInit fillAllowed_spqrRecvKey
   fillAllowed_spqrRecvSt fillAllowed_spqrSendKey fillAllowed_spqrSendMsg fillAllowed_spqrSendSt
   fillAllowed_sym fillAllowed_trWire fillAllowed_trunc fillAllowed_var fillAllowed_vk
   gamma_projTerm projTerm_inj projTerm_randTerm safeTerm_randTerm unprojTerm_projTerm)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.TermProjAlg
  (ExtraSetupKnown composed_attackerKnows_ind fillAllowed_computeMac fillAllowed_kdfCk
   fillAllowed_mono fillAllowed_spqrSend fillAllowed_trMsgKeys kemDecap_eq_some_iff projTRState)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.StepSim
  (TRStateSafe TermSafe TraceDepthLe TraceRel baseTotal maxDepthTRState padNetSteps projStep
   projVisEntry parseTrSignalMsg_subterms safeTerm_ne_baseA safeTerm_randTerm_ge step_network_next
   step_network_preCond termSafe_mono trState_field_depths traceDepthLe_of_le
   traceRel_attackerKnows_bwd traceRel_getMessageSentAt_inv traceRel_setup visEntry_term_depth)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.StepSimRuns
  (messageEncryptAbort_ok_false sim_network)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ForwardProj
  (ProjectedExplainsAt checkRunEventCompat_exit0_iff envMatches_proj env_leak_is_expose
   explainsKeygen_to_legacy expose_ok_of_stepView_cons projHyps_sigma_base runMatches_proj
   stepView_terms_safe)

/-! ## 1. Unconditional `NextEventCollidesKeygen` Refutations -/

theorem not_nextEventCollidesKeygen_init {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs₁ : List CliEventKg} {ev : RunEvent}
    {peer : CryptoVerification.SignalSession.Address} {dir : String}
    (hcmd : ev.cmd = .init peer dir) :
    ¬ NextEventCollidesKeygen interp kemKeyGen ks kb S g ss vis evs₁ ev := by
  unfold NextEventCollidesKeygen; rw [hcmd]; exact id

theorem not_nextEventCollidesKeygen_keygen {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs₁ : List CliEventKg} {ev : RunEvent}
    {me : CryptoVerification.SignalSession.Address} {n : Nat}
    (hcmd : ev.cmd = .keygen me n) :
    ¬ NextEventCollidesKeygen interp kemKeyGen ks kb S g ss vis evs₁ ev := by
  unfold NextEventCollidesKeygen; rw [hcmd]; exact id

theorem not_nextEventCollidesKeygen_recv_rejected {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs₁ : List CliEventKg} {ev : RunEvent}
    {peer : CryptoVerification.SignalSession.Address}
    (hcmd : ev.cmd = .recv peer) (hrej : ∀ out, ev.exit ≠ some (0, out)) :
    ¬ NextEventCollidesKeygen interp kemKeyGen ks kb S g ss vis evs₁ ev := by
  unfold NextEventCollidesKeygen; rw [hcmd]; rintro ⟨⟨out, hout⟩, _⟩; exact hrej out hout

theorem not_nextEventCollidesKeygen_recv_nonV4 {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics}
    {g : Ghost} {ss : List Step} {vis : List VisEntry} {evs₁ : List CliEventKg} {ev : RunEvent}
    {peer : CryptoVerification.SignalSession.Address}
    (hcmd : ev.cmd = .recv peer) (hnow : ev.input.head? ≠ some wireWhisperTag)
    (hnonV4 : ∀ p, parsePreKeyWire ev.input = some p → p.version ≠ 4) :
    ¬ NextEventCollidesKeygen interp kemKeyGen ks kb S g ss vis evs₁ ev := by
  unfold NextEventCollidesKeygen; rw [hcmd]; rintro ⟨_, hbody⟩
  cases hinp : ev.input with
  | nil => rw [hinp] at hbody; exact hbody
  | cons tag body =>
    rw [hinp] at hbody hnow hnonV4
    rcases hbody with ⟨rfl, _⟩ | ⟨p, hp, hcase⟩
    · exact hnow rfl
    · have hne4 := hnonV4 p hp
      rcases hcase with ⟨⟨_, hv4⟩, _⟩ | ⟨_, _, ⟨⟨_, _, _, _, hpm, _⟩, _⟩⟩
      · exact hne4 hv4
      · obtain ⟨p', hp', _, _, _, hv4', _⟩ := hpm
        rw [hp] at hp'; injection hp' with heq; subst heq; exact hne4 hv4'

/-! ## 2. `gamma'` Unfolding, Memo Helpers, `assumedInjectiveKg`, and `Comparse` Memo -/

private abbrev MemoE := DY.Bytes × DY.Bytes × HwBytes

private theorem mem_node1 {y : MemoE} {b : HwBytes} {t sh : DY.Bytes} {c1 : ConcretizedTerm} :
    y ∈ (node b t sh [c1]).memo ↔ y = (t, sh, b) ∨ y ∈ c1.memo := by
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons]

private theorem mem_node2 {y : MemoE} {b : HwBytes} {t sh : DY.Bytes} {c1 c2 : ConcretizedTerm} :
    y ∈ (node b t sh [c1, c2]).memo ↔ y = (t, sh, b) ∨ y ∈ c1.memo ∨ y ∈ c2.memo := by
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.mem_append]

private theorem mem_node3 {y : MemoE} {b : HwBytes} {t sh : DY.Bytes} {c1 c2 c3 : ConcretizedTerm} :
    y ∈ (node b t sh [c1, c2, c3]).memo ↔
      y = (t, sh, b) ∨ y ∈ c1.memo ∨ y ∈ c2.memo ∨ y ∈ c3.memo := by
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_cons, List.mem_append]

private theorem mem_op1 {y : MemoE} {b : HwBytes} {c1 : ConcretizedTerm} :
    y ∈ (opaqueNode b [c1]).memo ↔ y ∈ c1.memo := by
  simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil]

private theorem mem_op2 {y : MemoE} {b : HwBytes} {c1 c2 : ConcretizedTerm} :
    y ∈ (opaqueNode b [c1, c2]).memo ↔ y ∈ c1.memo ∨ y ∈ c2.memo := by
  simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]

private theorem mem_op3 {y : MemoE} {b : HwBytes} {c1 c2 c3 : ConcretizedTerm} :
    y ∈ (opaqueNode b [c1, c2, c3]).memo ↔ y ∈ c1.memo ∨ y ∈ c2.memo ∨ y ∈ c3.memo := by
  simp only [opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]

private theorem mem_sk2 {y : MemoE} {b : HwBytes} {c1 c2 : ConcretizedTerm} :
    y ∈ (spqrKeyNode b [c1, c2]).memo ↔ y ∈ c1.memo ∨ y ∈ c2.memo := by
  simp only [spqrKeyNode, opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]

private theorem mem_sk3 {y : MemoE} {b : HwBytes} {c1 c2 c3 : ConcretizedTerm} :
    y ∈ (spqrKeyNode b [c1, c2, c3]).memo ↔ y ∈ c1.memo ∨ y ∈ c2.memo ∨ y ∈ c3.memo := by
  simp only [spqrKeyNode, opaqueNode, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.mem_append]

section GammaPrimeUnfold
unseal DY.Bytes

variable (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)

theorem gamma'_randTerm_nz (ts n : Nat) (hn : n ≠ 0) :
    gamma' i S g (randTerm ts n) =
      { bytes := g.σ ts n, shape := randTerm ts n,
        memo := [(randTerm ts n, randTerm ts n, g.σ ts n)] } := by
  unfold gamma'
  change ({ timestamp := ts, size := n } : DY.Random.Random DY.Bytes).pack.rec
    (concretizeAll i S g) = _
  rw [rec_eq_concretizeAll (concretizeRandom g)]
  simp only [concretizeRandom, hn, ↓reduceIte, node, List.flatMap_nil]; rfl

theorem gamma'_randTerm_zero (ts : Nat) :
    gamma' i S g (randTerm ts 0) = { bytes := [], shape := litOf [], memo := [] } := by
  unfold gamma'
  change ({ timestamp := ts, size := 0 } : DY.Random.Random DY.Bytes).pack.rec
    (concretizeAll i S g) = _
  rw [rec_eq_concretizeAll (concretizeRandom g)]; simp [concretizeRandom]

private theorem gamma'_lit_eq (x : DY.Literal.Literal.SubF DY.Bytes) :
    gamma' i S g x.pack =
      node (DY.Libsignal.Composed.Refinement.ofByteArray x.lit) x.pack x.pack [] := by
  unfold gamma'; rw [rec_eq_concretizeAll concretizeLit]; rfl

private theorem gamma'_concat_eq (l r : DY.Bytes) :
    gamma' i S g (DY.Concat.concat l r) =
      node ((gamma' i S g l).bytes ++ (gamma' i S g r).bytes) (DY.Concat.concat l r)
        (DY.Concat.concat (gamma' i S g l).shape (gamma' i S g r).shape)
        [gamma' i S g l, gamma' i S g r] := by
  unfold gamma'
  change ({ lhs := l, rhs := r } : DY.Concat.Concat.SubF DY.Bytes).pack.rec
    (concretizeAll i S g) = _
  rw [rec_eq_concretizeAll concretizeConcat]; rfl

theorem gamma'_dhPk_eq (sk : DY.Bytes) :
    gamma' i S g (DY.DiffieHellman.dhPk sk) =
      node ((i DY.Libsignal.Refinement.x25519PublicKeySymbol
              [DY.Libsignal.Composed.Refinement.clamp (gamma' i S g sk).bytes]).getD [])
        (DY.DiffieHellman.dhPk sk) (DY.DiffieHellman.dhPk (gamma' i S g sk).shape)
        [gamma' i S g sk] := by
  unfold gamma'
  change ({ sk } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack.rec (concretizeAll i S g) = _
  rw [rec_eq_concretizeAll (concretizeDhPk i)]; rfl

private theorem gamma'_dh_pack_eq (x : DY.DiffieHellman.Dh.SubF DY.Bytes) :
    gamma' i S g x.pack =
      node ((i DY.Libsignal.Refinement.x25519AgreementSymbol
              [DY.Libsignal.Composed.Refinement.clamp (gamma' i S g x.sk).bytes,
               (gamma' i S g x.pk).bytes]).getD [])
        x.pack
        ({ pk := (gamma' i S g x.pk).shape, sk := (gamma' i S g x.sk).shape } :
          DY.DiffieHellman.Dh.SubF DY.Bytes).pack
        [gamma' i S g x.pk, gamma' i S g x.sk] := by
  unfold gamma'; rw [rec_eq_concretizeAll (concretizeDh i)]; rfl

private theorem gamma'_kdf_eq (salt ikm : DY.Bytes) :
    gamma' i S g (DY.KdfExtract.kdfExtract salt ikm) =
      node (ByteSpecs.hmacWith (DY.Libsignal.Refinement.sha256CompressFunction i)
              (gamma' i S g salt).bytes (gamma' i S g ikm).bytes)
        (DY.KdfExtract.kdfExtract salt ikm)
        (DY.KdfExtract.kdfExtract (gamma' i S g salt).shape (gamma' i S g ikm).shape)
        [gamma' i S g salt, gamma' i S g ikm] := by
  unfold gamma'
  change ({ salt, ikm } : DY.KdfExtract.KdfExtract.SubF DY.Bytes).pack.rec
    (concretizeAll i S g) = _
  rw [rec_eq_concretizeAll (concretizeKdf i)]; rfl

private theorem gamma'_sym_eq (k iv m : DY.Bytes) :
    gamma' i S g (DY.SymEnc.symEnc k iv m) =
      node ((i DY.Libsignal.Refinement.aesCbcEncryptSymbol
              [(gamma' i S g m).bytes, (gamma' i S g k).bytes,
               (gamma' i S g iv).bytes.take 16]).getD [])
        (DY.SymEnc.symEnc k iv m)
        (DY.SymEnc.symEnc (gamma' i S g k).shape (gamma' i S g iv).shape (gamma' i S g m).shape)
        [gamma' i S g k, gamma' i S g iv, gamma' i S g m] := by
  unfold gamma'
  change ({ key := k, iv, msg := m } : DY.SymEnc.Enc.SubF DY.Bytes).pack.rec
    (concretizeAll i S g) = _
  rw [rec_eq_concretizeAll (concretizeSym i)]; rfl

private theorem gamma'_trunc_eq (a : DY.Bytes) :
    gamma' i S g (DY.Trunc.trunc8 a) =
      node ((gamma' i S g a).bytes.take 8) (DY.Trunc.trunc8 a)
        (DY.Trunc.trunc8 (gamma' i S g a).shape) [gamma' i S g a] := by
  unfold gamma'
  change ({ input := a } : DY.Trunc.Trunc8.SubF DY.Bytes).pack.rec (concretizeAll i S g) = _
  rw [rec_eq_concretizeAll concretizeTrunc]; rfl

private theorem gamma'_var_eq (x : DY.X25519.Variant.SubF DY.Bytes) :
    gamma' i S g x.pack =
      node (DY.Libsignal.Composed.Refinement.variantBytes
              (DY.Libsignal.Refinement.torsionShift i (gamma' i S g x.key).bytes x.torsion)
              x.variation)
        x.pack ({ x with key := (gamma' i S g x.key).shape } : DY.X25519.Variant.SubF DY.Bytes).pack
        [gamma' i S g x.key] := by
  unfold gamma'; rw [rec_eq_concretizeAll (concretizeVariant i)]; rfl

private theorem gamma'_kemPk_eq (sk : DY.Bytes) :
    gamma' i S g (DY.PQKem.kemPk sk) =
      opaqueNode (S.kemPk (gamma' i S g sk).bytes) [gamma' i S g sk] := by
  unfold gamma'
  change ({ sk } : DY.PQKem.Pk.SubF DY.Bytes).pack.rec (concretizeAll i S g) = _
  rw [rec_eq_concretizeAll (concretizeKemPk S)]; rfl

private theorem gamma'_kemEncap_eq (x : DY.PQKem.Encap.SubF DY.Bytes) :
    gamma' i S g x.pack =
      if (gamma' i S g x.entropy).bytes.length = 32 then
        node (((i DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol
                [(gamma' i S g x.pk).bytes, (gamma' i S g x.entropy).bytes]).getD []).take 1568)
          x.pack
          ({ pk := (gamma' i S g x.pk).shape, entropy := (gamma' i S g x.entropy).shape } :
            DY.PQKem.Encap.SubF DY.Bytes).pack
          [gamma' i S g x.pk, gamma' i S g x.entropy]
      else opaqueNode [] [gamma' i S g x.pk, gamma' i S g x.entropy] := by
  unfold gamma'; rw [rec_eq_concretizeAll (concretizeKemEncap i)]; rfl

private theorem gamma'_kemSS_eq (x : DY.PQKem.SharedSecret.SubF DY.Bytes) :
    gamma' i S g x.pack =
      if (gamma' i S g x.entropy).bytes.length = 32 then
        node (((i DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol
                [(gamma' i S g x.pk).bytes, (gamma' i S g x.entropy).bytes]).getD []).drop 1568)
          x.pack
          ({ pk := (gamma' i S g x.pk).shape, entropy := (gamma' i S g x.entropy).shape } :
            DY.PQKem.SharedSecret.SubF DY.Bytes).pack
          [gamma' i S g x.pk, gamma' i S g x.entropy]
      else opaqueNode [] [gamma' i S g x.pk, gamma' i S g x.entropy] := by
  unfold gamma'; rw [rec_eq_concretizeAll (concretizeKemSS i S)]; rfl

private theorem gamma'_kemRej_eq (x : DY.PQKem.RejKey.SubF DY.Bytes) :
    gamma' i S g x.pack =
      node (S.kemDecap (gamma' i S g x.sk).bytes (gamma' i S g x.cipher).bytes) x.pack
        ({ sk := (gamma' i S g x.sk).shape, cipher := (gamma' i S g x.cipher).shape } :
          DY.PQKem.RejKey.SubF DY.Bytes).pack
        [gamma' i S g x.sk, gamma' i S g x.cipher] := by
  unfold gamma'; rw [rec_eq_concretizeAll (concretizeKemRej S)]; rfl

private theorem gamma'_vk_eq (sk : DY.Bytes) :
    gamma' i S g (DY.Signature.vk sk) =
      opaqueNode (S.vk (gamma' i S g sk).bytes) [gamma' i S g sk] := by
  unfold gamma'
  change ({ sk } : DY.Signature.Vk.SubF DY.Bytes).pack.rec (concretizeAll i S g) = _
  rw [rec_eq_concretizeAll (concretizeVk S)]; rfl

private theorem gamma'_sign_eq (x : DY.Signature.Sign.SubF DY.Bytes) :
    gamma' i S g x.pack =
      opaqueNode (S.sign (gamma' i S g x.sk).bytes (gamma' i S g x.nonce).bytes
        (gamma' i S g x.msg).bytes)
        [gamma' i S g x.sk, gamma' i S g x.nonce, gamma' i S g x.msg] := by
  unfold gamma'; rw [rec_eq_concretizeAll (concretizeSign S)]; rfl

private theorem gamma'_spqrInit_eq (x : DY.Spqr.InitState.SubF DY.Bytes) :
    gamma' i S g x.pack =
      opaqueNode (S.init (gamma' i S g x.authKey).bytes (gamma' i S g x.params).bytes)
        [gamma' i S g x.authKey, gamma' i S g x.params] := by
  unfold gamma'; rw [rec_eq_concretizeAll (concretizeSpqrInit S)]; rfl

private theorem gamma'_spqrSendSt_eq (x : DY.Spqr.SendState.SubF DY.Bytes) :
    gamma' i S g x.pack =
      opaqueNode (S.sendState (gamma' i S g x.st).bytes (gamma' i S g x.coins).bytes)
        [gamma' i S g x.st, gamma' i S g x.coins] := by
  unfold gamma'; rw [rec_eq_concretizeAll (concretizeSpqrSendState S)]; rfl

private theorem gamma'_spqrSendKey_eq (x : DY.Spqr.SendKey.SubF DY.Bytes) :
    gamma' i S g x.pack =
      spqrKeyNode (S.sendKey (gamma' i S g x.st).bytes (gamma' i S g x.coins).bytes)
        [gamma' i S g x.st, gamma' i S g x.coins] := by
  unfold gamma'; rw [rec_eq_concretizeAll (concretizeSpqrSendKey S)]; rfl

private theorem gamma'_spqrSendMsg_eq (x : DY.Spqr.SendMsg.SubF DY.Bytes) :
    gamma' i S g x.pack =
      opaqueNode (S.sendMsg (gamma' i S g x.st).bytes (gamma' i S g x.coins).bytes)
        [gamma' i S g x.st, gamma' i S g x.coins] := by
  unfold gamma'; rw [rec_eq_concretizeAll (concretizeSpqrSendMsg S)]; rfl

private theorem gamma'_spqrRecvSt_eq (x : DY.Spqr.RecvState.SubF DY.Bytes) :
    gamma' i S g x.pack =
      opaqueNode (S.recvState (gamma' i S g x.st).bytes (gamma' i S g x.msg).bytes)
        [gamma' i S g x.st, gamma' i S g x.msg] := by
  unfold gamma'; rw [rec_eq_concretizeAll (concretizeSpqrRecvState S)]; rfl

private theorem gamma'_spqrRecvKey_eq (x : DY.Spqr.RecvKey.SubF DY.Bytes) :
    gamma' i S g x.pack =
      spqrKeyNode (S.recvKey (gamma' i S g x.st).bytes (gamma' i S g x.msg).bytes)
        [gamma' i S g x.st, gamma' i S g x.msg] := by
  unfold gamma'; rw [rec_eq_concretizeAll (concretizeSpqrRecvKey S)]; rfl

private theorem gamma'_spqrChainKey_eq (x : DY.Spqr.ChainKey.SubF DY.Bytes) :
    gamma' i S g x.pack =
      spqrKeyNode (S.chainKey (gamma' i S g x.authKey).bytes (gamma' i S g x.params).bytes
        (gamma' i S g x.idx).bytes)
        [gamma' i S g x.authKey, gamma' i S g x.params, gamma' i S g x.idx] := by
  unfold gamma'; rw [rec_eq_concretizeAll (concretizeSpqrChainKey S)]; rfl

private theorem gamma'_trWire_eq (x : DY.TrWire.TrWireMsg.SubF DY.Bytes) :
    gamma' i S g x.pack =
      let rk := gamma' i S g x.senderRatchetKey
      let ct := gamma' i S g x.ciphertext
      let pq := gamma' i S g x.pqRatchet
      let ev := { x.encodingVariation with
        fields := .extra 6 (.bytes (g.addr x.pack)) 0 0 :: x.encodingVariation.fields }
      node (DY.Libsignal.Refinement.trWireBytes (g.addr x.pack) x.encodingVariation
          { version := x.version.toNat, ratchetKey := rk.bytes, counter := x.counter.toNat,
            previousCounter := x.previousCounter.toNat, ciphertext := ct.bytes } pq.bytes)
        x.pack
        ({ x with senderRatchetKey := rk.shape, ciphertext := ct.shape, pqRatchet := pq.shape,
                  encodingVariation := ev } : DY.TrWire.TrWireMsg.SubF DY.Bytes).pack
        [rk, ct, pq] := by
  unfold gamma'; rw [rec_eq_concretizeAll (concretizeTrWire g)]; rfl

end GammaPrimeUnfold

private theorem assumedInjective_eq_false_of_proj_none {F : Type → Type}
    [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F] (x : F DY.Bytes)
    (h1 : DY.ALaCarte.SubFunctorTC.proj (f := DY.Random.Random)
      (DY.ALaCarte.SubFunctorTC.inj (f := F) (g := DY.BytesF) x) = none := by rfl)
    (h2 : DY.ALaCarte.SubFunctorTC.proj (f := DY.DiffieHellman.DhPk.SubF)
      (DY.ALaCarte.SubFunctorTC.inj (f := F) (g := DY.BytesF) x) = none := by rfl)
    (h3 : DY.ALaCarte.SubFunctorTC.proj (f := DY.DiffieHellman.Dh.SubF)
      (DY.ALaCarte.SubFunctorTC.inj (f := F) (g := DY.BytesF) x) = none := by rfl)
    (h4 : DY.ALaCarte.SubFunctorTC.proj (f := DY.KdfExtract.KdfExtract.SubF)
      (DY.ALaCarte.SubFunctorTC.inj (f := F) (g := DY.BytesF) x) = none := by rfl)
    (h5 : DY.ALaCarte.SubFunctorTC.proj (f := DY.SymEnc.Enc.SubF)
      (DY.ALaCarte.SubFunctorTC.inj (f := F) (g := DY.BytesF) x) = none := by rfl)
    (h6 : DY.ALaCarte.SubFunctorTC.proj (f := DY.Trunc.Trunc8.SubF)
      (DY.ALaCarte.SubFunctorTC.inj (f := F) (g := DY.BytesF) x) = none := by rfl)
    (h7 : DY.ALaCarte.SubFunctorTC.proj (f := DY.PQKem.Encap.SubF)
      (DY.ALaCarte.SubFunctorTC.inj (f := F) (g := DY.BytesF) x) = none := by rfl)
    (h8 : DY.ALaCarte.SubFunctorTC.proj (f := DY.PQKem.SharedSecret.SubF)
      (DY.ALaCarte.SubFunctorTC.inj (f := F) (g := DY.BytesF) x) = none := by rfl) :
    assumedInjectiveKg (DY.BytesView.pack x) = false := by
  unfold assumedInjectiveKg
  rw [DY.BytesView.view?_pack_eq_none DY.Random.Random x h1,
      DY.BytesView.view?_pack_eq_none DY.DiffieHellman.DhPk.SubF x h2,
      DY.BytesView.view?_pack_eq_none DY.DiffieHellman.Dh.SubF x h3,
      DY.BytesView.view?_pack_eq_none DY.KdfExtract.KdfExtract.SubF x h4,
      DY.BytesView.view?_pack_eq_none DY.SymEnc.Enc.SubF x h5,
      DY.BytesView.view?_pack_eq_none DY.Trunc.Trunc8.SubF x h6,
      DY.BytesView.view?_pack_eq_none DY.PQKem.Encap.SubF x h7,
      DY.BytesView.view?_pack_eq_none DY.PQKem.SharedSecret.SubF x h8]
  rfl

theorem assumedInjectiveKg_lit (x : DY.Literal.Literal.SubF DY.Bytes) :
    assumedInjectiveKg x.pack = false := assumedInjective_eq_false_of_proj_none x

theorem assumedInjectiveKg_concat (l r : DY.Bytes) :
    assumedInjectiveKg (DY.Concat.concat l r) = false :=
  assumedInjective_eq_false_of_proj_none ({ lhs := l, rhs := r } : DY.Concat.Concat.SubF DY.Bytes)

private theorem assumedInjectiveKg_var (x : DY.X25519.Variant.SubF DY.Bytes) :
    assumedInjectiveKg x.pack = false := assumedInjective_eq_false_of_proj_none x

private theorem assumedInjectiveKg_kemRej (x : DY.PQKem.RejKey.SubF DY.Bytes) :
    assumedInjectiveKg x.pack = false := assumedInjective_eq_false_of_proj_none x

private theorem assumedInjectiveKg_trWire (x : DY.TrWire.TrWireMsg.SubF DY.Bytes) :
    assumedInjectiveKg x.pack = false := assumedInjective_eq_false_of_proj_none x

private theorem assumedInjective_randTerm_nz (ts n : Nat) (hn : n ≠ 0) :
    assumedInjective (randTerm ts n) = true := by
  unfold assumedInjective randTerm; rw [DY.BytesView.view_pack]; simp [hn]

private theorem assumedInjective_dh (a b : DY.Bytes) :
    assumedInjective (DY.DiffieHellman.dh a b) = true := by
  have hp : ∀ x : DY.DiffieHellman.Dh.SubF DY.Bytes, assumedInjective x.pack = true := fun x => by
    unfold assumedInjective; rw [DY.BytesView.view_pack]; simp
  simp only [DY.DiffieHellman.dh]
  cases a.view? DY.DiffieHellman.DhPk.SubF with
  | none => exact hp _
  | some _ => dsimp only; split <;> exact hp _

private theorem assumedInjective_projTerm (cfg : ProjCfg) {trN : ExecTrace}
    (hExtra : ExtraSetupKnown cfg trN) {t : DY.Bytes}
    (hnk : ¬ t.AttackerKnows trN) (hinj : assumedInjectiveKg t = true) :
    assumedInjective (projTerm cfg t) = true := by
  unfold assumedInjectiveKg at hinj; simp only [Bool.or_eq_true] at hinj
  rcases hinj with (((((((h | h) | h) | h) | h) | h) | h) | h)
  · cases hv : t.view? DY.Random.Random with
    | none => rw [hv] at h; cases h
    | some x =>
      have hp := DY.Bytes.pack_view? DY.Random.Random t; rw [hv] at hp h; rw [← hp, projTerm_rand]
      simp only [Option.map_some, Option.getD_some, bne_iff_ne, ne_eq] at h
      exact assumedInjective_randTerm_nz x.timestamp x.size h
  · cases hv : t.view? DY.DiffieHellman.DhPk.SubF with
    | none => rw [hv] at h; cases h
    | some x =>
      have hp := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF t; rw [hv] at hp
      rw [← hp] at hnk ⊢; change assumedInjective (projTerm cfg (DY.DiffieHellman.dhPk x.sk)) = true
      rw [projTerm_dhPk]; split
      · next heq =>
        exact False.elim (hnk (by change (DY.DiffieHellman.dhPk x.sk).AttackerKnows trN; rw [heq]; exact hExtra.1))
      · unfold assumedInjective
        rw [show (DY.DiffieHellman.dhPk (projTerm cfg x.sk)).view? DY.DiffieHellman.DhPk.SubF = some _
          from DY.BytesView.view_pack ({ sk := projTerm cfg x.sk } : DY.DiffieHellman.DhPk.SubF DY.Bytes)]; simp
  · cases hv : t.view? DY.DiffieHellman.Dh.SubF with
    | none => rw [hv] at h; cases h
    | some x =>
      have hp := DY.Bytes.pack_view? DY.DiffieHellman.Dh.SubF t; rw [hv] at hp
      rw [← hp, projTerm_dh_pack]; split <;> [split <;> exact assumedInjective_dh _ _; exact assumedInjective_dh _ _]
  · cases hv : t.view? DY.KdfExtract.KdfExtract.SubF with
    | none => rw [hv] at h; cases h
    | some x =>
      have hp := DY.Bytes.pack_view? DY.KdfExtract.KdfExtract.SubF t; rw [hv] at hp; rw [← hp]
      change assumedInjective (projTerm cfg (DY.KdfExtract.kdfExtract x.salt x.ikm)) = true
      rw [projTerm_kdf]; unfold assumedInjective
      rw [show (DY.KdfExtract.kdfExtract (projTerm cfg x.salt) (projTerm cfg x.ikm)).view?
          DY.KdfExtract.KdfExtract.SubF = some _ from
        DY.BytesView.view_pack ({ salt := _, ikm := _ } : DY.KdfExtract.KdfExtract.SubF DY.Bytes)]; simp
  · cases hv : t.view? DY.SymEnc.Enc.SubF with
    | none => rw [hv] at h; cases h
    | some x =>
      have hp := DY.Bytes.pack_view? DY.SymEnc.Enc.SubF t; rw [hv] at hp; rw [← hp]
      change assumedInjective (projTerm cfg (DY.SymEnc.symEnc x.key x.iv x.msg)) = true
      rw [projTerm_sym]; unfold assumedInjective
      rw [show (DY.SymEnc.symEnc (projTerm cfg x.key) (projTerm cfg x.iv) (projTerm cfg x.msg)).view?
          DY.SymEnc.Enc.SubF = some _ from
        DY.BytesView.view_pack ({ key := _, iv := _, msg := _ } : DY.SymEnc.Enc.SubF DY.Bytes)]; simp
  · cases hv : t.view? DY.Trunc.Trunc8.SubF with
    | none => rw [hv] at h; cases h
    | some x =>
      have hp := DY.Bytes.pack_view? DY.Trunc.Trunc8.SubF t; rw [hv] at hp; rw [← hp]
      change assumedInjective (projTerm cfg (DY.Trunc.trunc8 x.input)) = true
      rw [projTerm_trunc]; unfold assumedInjective
      rw [show (DY.Trunc.trunc8 (projTerm cfg x.input)).view? DY.Trunc.Trunc8.SubF = some _ from
        DY.BytesView.view_pack ({ input := _ } : DY.Trunc.Trunc8.SubF DY.Bytes)]; simp
  · cases hv : t.view? DY.PQKem.Encap.SubF with
    | none => rw [hv] at h; cases h
    | some x =>
      have hp := DY.Bytes.pack_view? DY.PQKem.Encap.SubF t; rw [hv] at hp
      rw [← hp, projTerm_kemEncap]; unfold assumedInjective; rw [DY.BytesView.view_pack]; simp
  · cases hv : t.view? DY.PQKem.SharedSecret.SubF with
    | none => rw [hv] at h; cases h
    | some x =>
      have hp := DY.Bytes.pack_view? DY.PQKem.SharedSecret.SubF t; rw [hv] at hp
      rw [← hp, projTerm_kemSS]; unfold assumedInjective; rw [DY.BytesView.view_pack]; simp

private theorem pack_ne_randTerm {F : Type → Type} [DY.SubBytesFunctor F] [DY.BytesFunctor.Has F]
    (x : F DY.Bytes) (ts n : Nat)
    (h : DY.ALaCarte.SubFunctorTC.proj (f := DY.Random.Random)
      (DY.ALaCarte.SubFunctorTC.inj (f := F) (g := DY.BytesF) x) = none := by rfl) :
    DY.BytesView.pack x ≠ randTerm ts n :=
  fun heq => DY.BytesView.pack_ne_pack_of_proj_none (F1 := F) (F2 := DY.Random.Random) heq h

private theorem gamma'_shape_eq_rand_imp (i : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (t : DY.Bytes) {ts n : Nat} :
    (gamma' i S g t).shape = randTerm ts n → t = randTerm ts n := by
  refine composedBytes_ind (P := fun u => (gamma' i S g u).shape = randTerm ts n → u = randTerm ts n)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro x h
    by_cases hs : x.size = 0
    · have hx : x.pack = randTerm x.timestamp 0 := by cases x; dsimp only at hs; subst hs; rfl
      rw [hx, gamma'_randTerm_zero] at h; exact absurd h (pack_ne_randTerm _ ts n)
    · have hx : x.pack = randTerm x.timestamp x.size := rfl
      rw [hx, gamma'_randTerm_nz i S g _ _ hs] at h; exact h
  · intro x h; rw [gamma'_lit_eq] at h; exact absurd h (pack_ne_randTerm x ts n)
  · intro x _ _ h; change (gamma' i S g (DY.Concat.concat x.lhs x.rhs)).shape = _ at h
    rw [gamma'_concat_eq] at h
    exact absurd h (pack_ne_randTerm ({ lhs := _, rhs := _ } : DY.Concat.Concat.SubF DY.Bytes) ts n)
  · intro x _ h; change (gamma' i S g (DY.DiffieHellman.dhPk x.sk)).shape = _ at h
    rw [gamma'_dhPk_eq] at h
    exact absurd h (pack_ne_randTerm ({ sk := _ } : DY.DiffieHellman.DhPk.SubF DY.Bytes) ts n)
  · intro x _ _ h; rw [gamma'_dh_pack_eq] at h; exact absurd h (pack_ne_randTerm _ ts n)
  · intro x _ _ h; change (gamma' i S g (DY.KdfExtract.kdfExtract x.salt x.ikm)).shape = _ at h
    rw [gamma'_kdf_eq] at h
    exact absurd h (pack_ne_randTerm ({ salt := _, ikm := _ } : DY.KdfExtract.KdfExtract.SubF DY.Bytes) ts n)
  · intro x _ _ _ h; change (gamma' i S g (DY.SymEnc.symEnc x.key x.iv x.msg)).shape = _ at h
    rw [gamma'_sym_eq] at h
    exact absurd h (pack_ne_randTerm ({ key := _, iv := _, msg := _ } : DY.SymEnc.Enc.SubF DY.Bytes) ts n)
  · intro x _ h; change (gamma' i S g (DY.Trunc.trunc8 x.input)).shape = _ at h
    rw [gamma'_trunc_eq] at h
    exact absurd h (pack_ne_randTerm ({ input := _ } : DY.Trunc.Trunc8.SubF DY.Bytes) ts n)
  · intro x _ h; rw [gamma'_var_eq] at h; exact absurd h (pack_ne_randTerm _ ts n)
  · intro x _ h; change (gamma' i S g (DY.PQKem.kemPk x.sk)).shape = _ at h
    rw [gamma'_kemPk_eq] at h; exact absurd h (pack_ne_randTerm _ ts n)
  · intro x _ _ h; rw [gamma'_kemEncap_eq] at h; split at h <;> exact absurd h (pack_ne_randTerm _ ts n)
  · intro x _ _ h; rw [gamma'_kemSS_eq] at h; split at h <;> exact absurd h (pack_ne_randTerm _ ts n)
  · intro x _ _ h; rw [gamma'_kemRej_eq] at h; exact absurd h (pack_ne_randTerm _ ts n)
  · intro x _ h; change (gamma' i S g (DY.Signature.vk x.sk)).shape = _ at h
    rw [gamma'_vk_eq] at h; exact absurd h (pack_ne_randTerm _ ts n)
  · intro x _ _ _ h; rw [gamma'_sign_eq] at h; exact absurd h (pack_ne_randTerm _ ts n)
  · intro x _ _ h; rw [gamma'_spqrInit_eq] at h; exact absurd h (pack_ne_randTerm _ ts n)
  · intro x _ _ h; rw [gamma'_spqrSendSt_eq] at h; exact absurd h (pack_ne_randTerm _ ts n)
  · intro x _ _ h; rw [gamma'_spqrSendKey_eq] at h; exact absurd h (pack_ne_randTerm _ ts n)
  · intro x _ _ h; rw [gamma'_spqrSendMsg_eq] at h; exact absurd h (pack_ne_randTerm _ ts n)
  · intro x _ _ h; rw [gamma'_spqrRecvSt_eq] at h; exact absurd h (pack_ne_randTerm _ ts n)
  · intro x _ _ h; rw [gamma'_spqrRecvKey_eq] at h; exact absurd h (pack_ne_randTerm _ ts n)
  · intro x _ _ _ h; rw [gamma'_spqrChainKey_eq] at h; exact absurd h (pack_ne_randTerm _ ts n)
  · intro x _ _ _ h; rw [gamma'_trWire_eq] at h; exact absurd h (pack_ne_randTerm _ ts n)

local macro "memo_self_node" eq:term:max lem:term:max y:ident hy:ident ihs:ident* : tactic => do
  let body ← match ihs.size with
    | 1 => `(tactic| (rcases $hy:ident with h0 | h1
                      · subst h0; rw [$eq:term]; exact ⟨rfl, rfl⟩
                      · exact $(ihs[0]!) $y h1))
    | 2 => `(tactic| (rcases $hy:ident with h0 | h1 | h2
                      · subst h0; rw [$eq:term]; exact ⟨rfl, rfl⟩
                      · exact $(ihs[0]!) $y h1
                      · exact $(ihs[1]!) $y h2))
    | _ => `(tactic| (rcases $hy:ident with h0 | h1 | h2 | h3
                      · subst h0; rw [$eq:term]; exact ⟨rfl, rfl⟩
                      · exact $(ihs[0]!) $y h1
                      · exact $(ihs[1]!) $y h2
                      · exact $(ihs[2]!) $y h3))
  `(tactic| (rw [$eq:term, $lem:term] at $hy:ident; $body))

local macro "memo_self_op" eq:term:max lem:term:max y:ident hy:ident ihs:ident* : tactic => do
  let body ← match ihs.size with
    | 1 => `(tactic| exact $(ihs[0]!) $y $hy:ident)
    | 2 => `(tactic| exact ($hy:ident).elim ($(ihs[0]!) $y) ($(ihs[1]!) $y))
    | _ => `(tactic| (rcases $hy:ident with h1 | h2 | h3
                      · exact $(ihs[0]!) $y h1
                      · exact $(ihs[1]!) $y h2
                      · exact $(ihs[2]!) $y h3))
  `(tactic| (rw [$eq:term, $lem:term] at $hy:ident; $body))

local macro "memo_self_kem" eq:term:max y:ident hy:ident ih1:ident ih2:ident : tactic =>
  `(tactic| (
    rw [$eq:term] at $hy:ident; revert $hy:ident; split
    · next h32 =>
      intro hy'; rw [mem_node2] at hy'
      rcases hy' with h0 | h1 | h2
      · subst h0; rw [$eq:term]; simp only [h32, ↓reduceIte]; exact ⟨rfl, rfl⟩
      · exact $ih1 $y h1
      · exact $ih2 $y h2
    · intro hy'; rw [mem_op2] at hy'; exact hy'.elim ($ih1 $y) ($ih2 $y)))

private theorem memo_entry_self (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (t : DY.Bytes) :
    ∀ x ∈ (gamma' i S g t).memo,
      x.2.1 = (gamma' i S g x.1).shape ∧ x.2.2 = (gamma' i S g x.1).bytes := by
  refine composedBytes_ind (P := fun u => ∀ x ∈ (gamma' i S g u).memo,
      x.2.1 = (gamma' i S g x.1).shape ∧ x.2.2 = (gamma' i S g x.1).bytes)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro x y hy
    by_cases hs : x.size = 0
    · have hx : x.pack = randTerm x.timestamp 0 := by cases x; dsimp only at hs; subst hs; rfl
      rw [hx, gamma'_randTerm_zero] at hy; cases hy
    · have hx : x.pack = randTerm x.timestamp x.size := rfl
      rw [hx, gamma'_randTerm_nz i S g _ _ hs] at hy
      simp only [List.mem_singleton] at hy; subst hy; rw [gamma'_randTerm_nz i S g _ _ hs]; exact ⟨rfl, rfl⟩
  · intro x y hy; rw [gamma'_lit_eq] at hy
    simp only [node, List.flatMap_nil, List.mem_singleton] at hy; subst hy; rw [gamma'_lit_eq]; exact ⟨rfl, rfl⟩
  · intro x ih1 ih2 y hy; change y ∈ (gamma' i S g (DY.Concat.concat x.lhs x.rhs)).memo at hy
    memo_self_node gamma'_concat_eq mem_node2 y hy ih1 ih2
  · intro x ih y hy; change y ∈ (gamma' i S g (DY.DiffieHellman.dhPk x.sk)).memo at hy
    memo_self_node gamma'_dhPk_eq mem_node1 y hy ih
  · intro x ih1 ih2 y hy; memo_self_node gamma'_dh_pack_eq mem_node2 y hy ih1 ih2
  · intro x ih1 ih2 y hy; change y ∈ (gamma' i S g (DY.KdfExtract.kdfExtract x.salt x.ikm)).memo at hy
    memo_self_node gamma'_kdf_eq mem_node2 y hy ih1 ih2
  · intro x ih1 ih2 ih3 y hy; change y ∈ (gamma' i S g (DY.SymEnc.symEnc x.key x.iv x.msg)).memo at hy
    memo_self_node gamma'_sym_eq mem_node3 y hy ih1 ih2 ih3
  · intro x ih y hy; change y ∈ (gamma' i S g (DY.Trunc.trunc8 x.input)).memo at hy
    memo_self_node gamma'_trunc_eq mem_node1 y hy ih
  · intro x ih y hy; memo_self_node gamma'_var_eq mem_node1 y hy ih
  · intro x ih y hy; change y ∈ (gamma' i S g (DY.PQKem.kemPk x.sk)).memo at hy
    memo_self_op gamma'_kemPk_eq mem_op1 y hy ih
  · intro x ih1 ih2 y hy; memo_self_kem gamma'_kemEncap_eq y hy ih1 ih2
  · intro x ih1 ih2 y hy; memo_self_kem gamma'_kemSS_eq y hy ih1 ih2
  · intro x ih1 ih2 y hy; memo_self_node gamma'_kemRej_eq mem_node2 y hy ih1 ih2
  · intro x ih y hy; change y ∈ (gamma' i S g (DY.Signature.vk x.sk)).memo at hy
    memo_self_op gamma'_vk_eq mem_op1 y hy ih
  · intro x ih1 ih2 ih3 y hy; memo_self_op gamma'_sign_eq mem_op3 y hy ih1 ih2 ih3
  · intro x ih1 ih2 y hy; memo_self_op gamma'_spqrInit_eq mem_op2 y hy ih1 ih2
  · intro x ih1 ih2 y hy; memo_self_op gamma'_spqrSendSt_eq mem_op2 y hy ih1 ih2
  · intro x ih1 ih2 y hy; memo_self_op gamma'_spqrSendKey_eq mem_sk2 y hy ih1 ih2
  · intro x ih1 ih2 y hy; memo_self_op gamma'_spqrSendMsg_eq mem_op2 y hy ih1 ih2
  · intro x ih1 ih2 y hy; memo_self_op gamma'_spqrRecvSt_eq mem_op2 y hy ih1 ih2
  · intro x ih1 ih2 y hy; memo_self_op gamma'_spqrRecvKey_eq mem_sk2 y hy ih1 ih2
  · intro x ih1 ih2 ih3 y hy; memo_self_op gamma'_spqrChainKey_eq mem_sk3 y hy ih1 ih2 ih3
  · intro x ih1 ih2 ih3 y hy; memo_self_node gamma'_trWire_eq mem_node3 y hy ih1 ih2 ih3

/-! ### `Comparse` Serialization Memo Decomposition (`TRState` and `PQXDHState`) -/

@[expose] def trStateFields (st : TRState) : List DY.Bytes :=
  [st.myIk, st.peerIk, st.rk, st.dhs, st.cks, st.sid, st.spqr] ++
    st.recv.flatMap fun c => [c.ratchetKey, c.chainKey]

private theorem serialize_recvList_eq :
    ∀ (cs : List RecvChain),
      (Comparse.ExtensibleMessageFormat.list
        (DY.Comparse.ParseableSerializeableNE.mf (a := RecvChain))).serialize cs =
      Comparse.concatPrefixes
        (cs.flatMap (DY.Comparse.ParseableSerializeableNE.mf (a := RecvChain)).serialize)
        (DY.Literal.literalToBytes ByteArray.empty)
  | [] => by rw [recvList_serialize_nil, List.flatMap_nil, concatPrefixes_nil]
  | c :: cs => by
    rw [recvList_serialize_cons, serialize_recvList_eq cs, List.flatMap_cons,
      ← concatPrefixes_append_eq]

private theorem serialize_localTR_eq_concatPrefixes (ls : DY.PersistentLocalState.LocalState TRState) :
    (DY.Comparse.serialize ls : DY.Bytes) =
      Comparse.concatPrefixes
        (Comparse.NonExtensibleMessageFormat.slowString.serialize ls.participant ++
         Comparse.NonExtensibleMessageFormat.slowString.serialize ls.state.peer ++
         Comparse.NonExtensibleMessageFormat.slowBytes.serialize ls.state.myIk ++
         Comparse.NonExtensibleMessageFormat.slowBytes.serialize ls.state.peerIk ++
         Comparse.NonExtensibleMessageFormat.slowBytes.serialize ls.state.rk ++
         Comparse.NonExtensibleMessageFormat.slowBytes.serialize ls.state.dhs ++
         Comparse.NonExtensibleMessageFormat.slowBytes.serialize ls.state.cks ++
         Comparse.NonExtensibleMessageFormat.uint32.serialize ls.state.ns ++
         Comparse.NonExtensibleMessageFormat.uint32.serialize ls.state.pn ++
         Comparse.NonExtensibleMessageFormat.slowBytes.serialize ls.state.sid ++
         Comparse.NonExtensibleMessageFormat.bool.serialize ls.state.initiator ++
         Comparse.NonExtensibleMessageFormat.slowNat.serialize ls.state.rIdx ++
         Comparse.NonExtensibleMessageFormat.slowBytes.serialize ls.state.spqr ++
         ls.state.recv.flatMap (DY.Comparse.ParseableSerializeableNE.mf (a := RecvChain)).serialize)
        (DY.Literal.literalToBytes ByteArray.empty) := by
  rw [serialize_local_tr_eq_bridge ls, serialize_recvList_eq, concatPrefixes_append_eq]
  simp only [List.append_assoc]

section ComparseMemo

variable (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)

private theorem concatPrefixes_memo_sub :
    ∀ (xs : List DY.Bytes) (s : DY.Bytes) {r : DY.Bytes}, r ∈ s :: xs →
      ∀ y ∈ (gamma' i S g r).memo, y ∈ (gamma' i S g (Comparse.concatPrefixes xs s)).memo
  | [], s, r, hr, y, hy => by
    rw [concatPrefixes_nil]; simp only [List.mem_singleton] at hr; subst hr; exact hy
  | x :: xs, s, r, hr, y, hy => by
    rw [concatPrefixes_cons, gamma'_concat_eq, mem_node2]; simp only [List.mem_cons] at hr
    rcases hr with rfl | rfl | hrest
    · exact Or.inr (Or.inr (concatPrefixes_memo_sub xs r (List.mem_cons_self ..) y hy))
    · exact Or.inr (Or.inl hy)
    · exact Or.inr (Or.inr (concatPrefixes_memo_sub xs s (List.mem_cons_of_mem _ hrest) y hy))

private theorem concatPrefixes_memo_elim :
    ∀ (xs : List DY.Bytes) (s : DY.Bytes) {y : MemoE},
      y ∈ (gamma' i S g (Comparse.concatPrefixes xs s)).memo →
      assumedInjectiveKg y.1 = true → ∃ r ∈ s :: xs, y ∈ (gamma' i S g r).memo
  | [], s, y, hy, _ => by rw [concatPrefixes_nil] at hy; exact ⟨s, List.mem_cons_self .., hy⟩
  | x :: xs, s, y, hy, hinj => by
    rw [concatPrefixes_cons, gamma'_concat_eq, mem_node2] at hy
    rcases hy with rfl | h1 | h2
    · rw [assumedInjectiveKg_concat] at hinj; cases hinj
    · exact ⟨x, List.mem_cons_of_mem _ (List.mem_cons_self ..), h1⟩
    · obtain ⟨r, hr, hyr⟩ := concatPrefixes_memo_elim xs s h2 hinj
      rcases List.mem_cons.mp hr with rfl | hrest
      · exact ⟨r, List.mem_cons_self .., hyr⟩
      · exact ⟨r, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hrest), hyr⟩

private theorem literalToBytes_memo_not_inj (bs : ByteArray) {y : MemoE}
    (hy : y ∈ (gamma' i S g (DY.Literal.literalToBytes bs)).memo)
    (hinj : assumedInjectiveKg y.1 = true) : False := by
  change y ∈ (gamma' i S g ({ lit := bs } : DY.Literal.Literal.SubF DY.Bytes).pack).memo at hy
  rw [gamma'_lit_eq] at hy; simp only [node, List.flatMap_nil, List.mem_singleton] at hy
  subst hy; rw [assumedInjectiveKg_lit] at hinj; cases hinj

private theorem bool_serialize_no_inj (b : Bool) {r : DY.Bytes}
    (hr : r ∈ (Comparse.NonExtensibleMessageFormat.bool.serialize b : List DY.Bytes))
    {y : MemoE} (hy : y ∈ (gamma' i S g r).memo) (hinj : assumedInjectiveKg y.1 = true) : False := by
  obtain ⟨ba, _, hser⟩ := bool_serialize_singleton b
  rw [hser, List.mem_singleton] at hr; subst hr; exact literalToBytes_memo_not_inj i S g ba hy hinj

private theorem slowNat_serialize_no_inj :
    ∀ (n : Nat) {r : DY.Bytes},
      r ∈ (Comparse.NonExtensibleMessageFormat.slowNat.serialize n : List DY.Bytes) →
      ∀ {y : MemoE}, y ∈ (gamma' i S g r).memo → assumedInjectiveKg y.1 = true → False
  | 0, _, hr, _, hy, hinj => by
    rw [slowNat_serialize_zero] at hr; exact bool_serialize_no_inj i S g false hr hy hinj
  | n + 1, _, hr, _, hy, hinj => by
    rw [slowNat_serialize_succ] at hr
    exact (List.mem_append.mp hr).elim (fun h1 => bool_serialize_no_inj i S g true h1 hy hinj)
      (fun h2 => slowNat_serialize_no_inj n h2 hy hinj)

private theorem uint32_serialize_no_inj (u : UInt32) {r : DY.Bytes}
    (hr : r ∈ (Comparse.NonExtensibleMessageFormat.uint32.serialize u : List DY.Bytes))
    {y : MemoE} (hy : y ∈ (gamma' i S g r).memo) (hinj : assumedInjectiveKg y.1 = true) : False := by
  obtain ⟨ba, _, hser⟩ := uint32_serialize_singleton u
  rw [hser, List.mem_singleton] at hr; subst hr; exact literalToBytes_memo_not_inj i S g ba hy hinj

private theorem slowString_serialize_no_inj (s : String) {r : DY.Bytes}
    (hr : r ∈ (Comparse.NonExtensibleMessageFormat.slowString.serialize s : List DY.Bytes))
    {y : MemoE} (hy : y ∈ (gamma' i S g r).memo) (hinj : assumedInjectiveKg y.1 = true) : False := by
  rw [slowString_serialize_eq] at hr
  rcases List.mem_append.mp hr with h1 | h2
  · exact slowNat_serialize_no_inj i S g _ h1 hy hinj
  · simp only [List.mem_singleton] at h2; subst h2; exact literalToBytes_memo_not_inj i S g _ hy hinj

theorem serialize_localTR_memo_fields (ls : DY.PersistentLocalState.LocalState TRState)
    {y : DY.Bytes × DY.Bytes × HwBytes}
    (hy : y ∈ (gamma' i S g (DY.Comparse.serialize ls)).memo)
    (hinj : assumedInjectiveKg y.1 = true) :
    ∃ f ∈ trStateFields ls.state, y ∈ (gamma' i S g f).memo := by
  rw [serialize_localTR_eq_concatPrefixes] at hy
  obtain ⟨r, hr, hyr⟩ := concatPrefixes_memo_elim i S g _ _ hy hinj
  rcases List.mem_cons.mp hr with rfl | hr
  · exact False.elim (literalToBytes_memo_not_inj i S g ByteArray.empty hyr hinj)
  · have hsb : ∀ b : DY.Bytes,
        r ∈ (Comparse.NonExtensibleMessageFormat.slowBytes.serialize b : List DY.Bytes) → r = b := by
      intro b hrb; rw [slowBytes_serialize_eq] at hrb
      exact (List.mem_append.mp hrb).elim
        (fun hnat => False.elim (slowNat_serialize_no_inj i S g _ hnat hyr hinj))
        List.mem_singleton.mp
    simp only [List.mem_append] at hr
    rcases hr with (((((((((((((h | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h) | h14)
    · exact False.elim (slowString_serialize_no_inj i S g _ h hyr hinj)
    · exact False.elim (slowString_serialize_no_inj i S g _ h hyr hinj)
    · exact ⟨_, by simp [trStateFields], hsb _ h ▸ hyr⟩
    · exact ⟨_, by simp [trStateFields], hsb _ h ▸ hyr⟩
    · exact ⟨_, by simp [trStateFields], hsb _ h ▸ hyr⟩
    · exact ⟨_, by simp [trStateFields], hsb _ h ▸ hyr⟩
    · exact ⟨_, by simp [trStateFields], hsb _ h ▸ hyr⟩
    · exact False.elim (uint32_serialize_no_inj i S g _ h hyr hinj)
    · exact False.elim (uint32_serialize_no_inj i S g _ h hyr hinj)
    · exact ⟨_, by simp [trStateFields], hsb _ h ▸ hyr⟩
    · exact False.elim (bool_serialize_no_inj i S g _ h hyr hinj)
    · exact False.elim (slowNat_serialize_no_inj i S g _ h hyr hinj)
    · exact ⟨_, by simp [trStateFields], hsb _ h ▸ hyr⟩
    · obtain ⟨c, hc, hrc⟩ := List.mem_flatMap.mp h14
      rw [recvChain_serialize_eq] at hrc; simp only [List.mem_append] at hrc
      rcases hrc with h1 | h2 | h3 | h4
      · exact ⟨c.ratchetKey, List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, by simp⟩), hsb _ h1 ▸ hyr⟩
      · exact ⟨c.chainKey, List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, by simp⟩), hsb _ h2 ▸ hyr⟩
      · exact False.elim (uint32_serialize_no_inj i S g _ h3 hyr hinj)
      · exact False.elim (slowNat_serialize_no_inj i S g _ h4 hyr hinj)

private theorem serialize_localTR_field_memo_sub (ls : DY.PersistentLocalState.LocalState TRState)
    {f : DY.Bytes} (hf : f ∈ trStateFields ls.state) :
    ∀ y ∈ (gamma' i S g f).memo, y ∈ (gamma' i S g (DY.Comparse.serialize ls)).memo := by
  intro y hy; rw [serialize_localTR_eq_concatPrefixes]
  refine concatPrefixes_memo_sub i S g _ _ (List.mem_cons_of_mem _ ?_) y hy
  have hsb : ∀ b : DY.Bytes,
      b ∈ (Comparse.NonExtensibleMessageFormat.slowBytes.serialize b : List DY.Bytes) := fun b => by
    rw [slowBytes_serialize_eq]; exact List.mem_append_right _ (List.mem_singleton_self b)
  rcases List.mem_append.mp hf with hbase | hrecv
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbase
    rcases hbase with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hsb]
  · obtain ⟨c, hc, hcf⟩ := List.mem_flatMap.mp hrecv
    refine List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc, ?_⟩)
    rw [recvChain_serialize_eq]; simp only [List.mem_cons, List.not_mem_nil, or_false] at hcf
    rcases hcf with rfl | rfl <;> simp [hsb]

theorem serialize_pqxdh_memo_elim (ls : DY.PersistentLocalState.LocalState PQXDHState)
    {y : DY.Bytes × DY.Bytes × HwBytes}
    (hy : y ∈ (gamma' i S g (DY.Comparse.serialize ls)).memo)
    (hinj : assumedInjectiveKg y.1 = true) :
    y ∈ (gamma' i S g ls.state.sk).memo := by
  rw [serialize_local_pqxdh_eq_bridge ls] at hy
  obtain ⟨r, hr, hyr⟩ := concatPrefixes_memo_elim i S g _ _ hy hinj
  rcases List.mem_cons.mp hr with rfl | hr
  · exact hyr
  · simp only [List.mem_append] at hr
    rcases hr with h1 | h2 | h3
    · exact False.elim (slowString_serialize_no_inj i S g _ h1 hyr hinj)
    · exact False.elim (bool_serialize_no_inj i S g _ h2 hyr hinj)
    · exact False.elim (bool_serialize_no_inj i S g _ h3 hyr hinj)

end ComparseMemo

/-! ## 3. Shared Parametric `MemoInv` Kit (Reused by `SendLift`) -/

/-- Generic invariant over all injective, non-attacker-known memo entries of `gamma' i S g t`. -/
@[expose] def MemoInv (i : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (trN : ExecTrace) (P : DY.Bytes × DY.Bytes × HwBytes → Prop) (t : DY.Bytes) : Prop :=
  ∀ x ∈ (gamma' i S g t).memo, assumedInjectiveKg x.1 = true → ¬ x.1.AttackerKnows trN → P x

section MemoInvKit

variable {i : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
  {trN : ExecTrace} {P : DY.Bytes × DY.Bytes × HwBytes → Prop}

theorem memoInv_rand {ts n : Nat}
    (h : n ≠ 0 → P (randTerm ts n, randTerm ts n, g.σ ts n)) :
    MemoInv i S g trN P (randTerm ts n) := by
  intro x hx _ _
  by_cases hn : n = 0
  · subst hn; rw [gamma'_randTerm_zero] at hx; cases hx
  · rw [gamma'_randTerm_nz i S g ts n hn] at hx
    simp only [List.mem_singleton] at hx; subst hx; exact h hn

private theorem memoInv_lit (x : DY.Literal.Literal.SubF DY.Bytes) : MemoInv i S g trN P x.pack :=
  fun _ hy hinj _ => False.elim (literalToBytes_memo_not_inj i S g x.lit hy hinj)

theorem memoInv_literalToBytes (bs : ByteArray) :
    MemoInv i S g trN P (DY.Literal.literalToBytes bs) := memoInv_lit { lit := bs }

theorem memoInv_concat {l r : DY.Bytes} (hl : MemoInv i S g trN P l) (hr : MemoInv i S g trN P r) :
    MemoInv i S g trN P (DY.Concat.concat l r) := fun y hy hinj hnk => by
  rw [gamma'_concat_eq, mem_node2] at hy
  rcases hy with rfl | h1 | h2
  · rw [assumedInjectiveKg_concat] at hinj; cases hinj
  · exact hl y h1 hinj hnk
  · exact hr y h2 hinj hnk

theorem memoInv_dhPk (hc : ExternContractsHoldKeygen i)
    (h32 : ∀ x, x.2.2.length = 32 → P x) {sk : DY.Bytes} (hsk : MemoInv i S g trN P sk) :
    MemoInv i S g trN P (DY.DiffieHellman.dhPk sk) := fun y hy hinj hnk => by
  rw [gamma'_dhPk_eq, mem_node1] at hy
  rcases hy with rfl | h1
  · exact h32 _ (hc.1.x25519_public_key_length _)
  · exact hsk y h1 hinj hnk

theorem memoInv_of_dhPk {sk : DY.Bytes} (h : MemoInv i S g trN P (DY.DiffieHellman.dhPk sk)) :
    MemoInv i S g trN P sk := fun y hy hinj hnk =>
  h y (by rw [gamma'_dhPk_eq, mem_node1]; exact Or.inr hy) hinj hnk

theorem memoInv_kemPk {sk : DY.Bytes} (hsk : MemoInv i S g trN P sk) :
    MemoInv i S g trN P (DY.PQKem.kemPk sk) := fun y hy hinj hnk => by
  rw [gamma'_kemPk_eq, mem_op1] at hy; exact hsk y hy hinj hnk

theorem memoInv_of_kemPk {sk : DY.Bytes} (h : MemoInv i S g trN P (DY.PQKem.kemPk sk)) :
    MemoInv i S g trN P sk := fun y hy hinj hnk =>
  h y (by rw [gamma'_kemPk_eq, mem_op1]; exact hy) hinj hnk

theorem memoInv_vk {sk : DY.Bytes} (hsk : MemoInv i S g trN P sk) :
    MemoInv i S g trN P (DY.Signature.vk sk) := fun y hy hinj hnk => by
  rw [gamma'_vk_eq, mem_op1] at hy; exact hsk y hy hinj hnk

theorem memoInv_sign {sk nonce msg : DY.Bytes}
    (h1 : MemoInv i S g trN P sk) (h2 : MemoInv i S g trN P nonce) (h3 : MemoInv i S g trN P msg) :
    MemoInv i S g trN P (DY.Signature.sign sk nonce msg) := fun y hy hinj hnk => by
  change y ∈ (gamma' i S g ({ sk, nonce, msg } : DY.Signature.Sign.SubF DY.Bytes).pack).memo at hy
  rw [gamma'_sign_eq, mem_op3] at hy
  rcases hy with ha | hb | hc'
  · exact h1 y ha hinj hnk
  · exact h2 y hb hinj hnk
  · exact h3 y hc' hinj hnk

private theorem memoInv_kdfExtract (h32 : ∀ x, x.2.2.length = 32 → P x) {s ikm : DY.Bytes}
    (hs : MemoInv i S g trN P s) (hi : MemoInv i S g trN P ikm) :
    MemoInv i S g trN P (DY.KdfExtract.kdfExtract s ikm) := fun y hy hinj hnk => by
  rw [gamma'_kdf_eq, mem_node2] at hy
  rcases hy with rfl | h1 | h2
  · exact h32 _ (length_hmacWith_32 _ _ _)
  · exact hs y h1 hinj hnk
  · exact hi y h2 hinj hnk

private theorem memoInv_hkdfBlock1 (h32 : ∀ x, x.2.2.length = 32 → P x) {prk info : DY.Bytes}
    (h1 : MemoInv i S g trN P prk) (h2 : MemoInv i S g trN P info) :
    MemoInv i S g trN P (hkdfBlock1 prk info) :=
  memoInv_kdfExtract h32 h1 (memoInv_concat h2 (memoInv_literalToBytes _))

private theorem memoInv_hkdfBlock2 (h32 : ∀ x, x.2.2.length = 32 → P x) {prk info : DY.Bytes}
    (h1 : MemoInv i S g trN P prk) (h2 : MemoInv i S g trN P info) :
    MemoInv i S g trN P (hkdfBlock2 prk info) :=
  memoInv_kdfExtract h32 h1 (memoInv_concat (memoInv_hkdfBlock1 h32 h1 h2)
    (memoInv_concat h2 (memoInv_literalToBytes _)))

private theorem memoInv_hkdfBlock3 (h32 : ∀ x, x.2.2.length = 32 → P x) {prk info : DY.Bytes}
    (h1 : MemoInv i S g trN P prk) (h2 : MemoInv i S g trN P info) :
    MemoInv i S g trN P (hkdfBlock3 prk info) :=
  memoInv_kdfExtract h32 h1 (memoInv_concat (memoInv_hkdfBlock2 h32 h1 h2)
    (memoInv_concat h2 (memoInv_literalToBytes _)))

theorem memoInv_normalizeX25519Key {pk : DY.Bytes} (h : MemoInv i S g trN P pk) :
    MemoInv i S g trN P (DY.X25519.normalizeX25519Key pk) := by
  unfold DY.X25519.normalizeX25519Key
  cases hv : pk.view? DY.X25519.Variant.SubF with
  | none => exact h
  | some x =>
    have hp := DY.Bytes.pack_view? DY.X25519.Variant.SubF pk; rw [hv] at hp
    exact fun y hy hinj hnk => h y (by rw [← hp, gamma'_var_eq, mem_node1]; exact Or.inr hy) hinj hnk

private theorem memoInv_dh (hc : ExternContractsHoldKeygen i) (h32 : ∀ x, x.2.2.length = 32 → P x)
    {a b : DY.Bytes} (ha : MemoInv i S g trN P a) (hb : MemoInv i S g trN P b) :
    MemoInv i S g trN P (DY.DiffieHellman.dh a b) := fun y hy hinj hnk => by
  simp only [DY.DiffieHellman.dh] at hy
  cases hv : a.view? DY.DiffieHellman.DhPk.SubF with
  | none =>
    rw [hv] at hy; dsimp only at hy; rw [gamma'_dh_pack_eq, mem_node2] at hy
    rcases hy with rfl | h1 | h2
    · exact h32 _ (hc.1.x25519_agreement_length _ _)
    · exact ha y h1 hinj hnk
    · exact hb y h2 hinj hnk
  | some x =>
    have hp := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF a; rw [hv] at hp hy; dsimp only at hy
    by_cases hle : b ≤ x.sk
    · simp only [hle, ↓reduceIte] at hy; rw [gamma'_dh_pack_eq, mem_node2] at hy
      rcases hy with rfl | h1 | h2
      · exact h32 _ (hc.1.x25519_agreement_length _ _)
      · cases x with | mk xsk =>
        dsimp only at hp h1
        have h1' : y ∈ (gamma' i S g
            (DY.BytesView.pack ({ sk := xsk } : DY.DiffieHellman.DhPk.SubF DY.Bytes))).memo := h1
        rw [hp] at h1'; exact ha y h1' hinj hnk
      · exact hb y h2 hinj hnk
    · simp only [hle, ↓reduceIte] at hy; rw [gamma'_dh_pack_eq, mem_node2] at hy
      rcases hy with rfl | h1 | h2
      · exact h32 _ (hc.1.x25519_agreement_length _ _)
      · exact memoInv_dhPk hc h32 hb y h1 hinj hnk
      · dsimp only at hp
        exact memoInv_of_dhPk (by rw [← hp] at ha; exact ha) y h2 hinj hnk

theorem memoInv_agree (hc : ExternContractsHoldKeygen i) (h32 : ∀ x, x.2.2.length = 32 → P x)
    {pk sk : DY.Bytes} (hpk : MemoInv i S g trN P pk) (hsk : MemoInv i S g trN P sk) :
    MemoInv i S g trN P (agree pk sk) :=
  memoInv_dh hc h32 (memoInv_normalizeX25519Key hpk) hsk

theorem memoInv_createChain (hc : ExternContractsHoldKeygen i) (h32 : ∀ x, x.2.2.length = 32 → P x)
    {rk theirPk ourSk : DY.Bytes} (hrk : MemoInv i S g trN P rk)
    (hpk : MemoInv i S g trN P theirPk) (hsk : MemoInv i S g trN P ourSk) :
    MemoInv i S g trN P (createChain rk theirPk ourSk).1 ∧
    MemoInv i S g trN P (createChain rk theirPk ourSk).2 :=
  let hprk := memoInv_kdfExtract h32 hrk (memoInv_agree hc h32 hpk hsk)
  ⟨memoInv_hkdfBlock1 h32 hprk (memoInv_literalToBytes _),
   memoInv_hkdfBlock2 h32 hprk (memoInv_literalToBytes _)⟩

private theorem memoInv_kdfCk (h32 : ∀ x, x.2.2.length = 32 → P x) {ck : DY.Bytes}
    (hck : MemoInv i S g trN P ck) :
    MemoInv i S g trN P (kdfCk ck).1 ∧ MemoInv i S g trN P (kdfCk ck).2 :=
  ⟨memoInv_kdfExtract h32 hck (memoInv_literalToBytes _),
   memoInv_kdfExtract h32 hck (memoInv_literalToBytes _)⟩

private theorem memoInv_kemRej {sk ct : DY.Bytes}
    (hsk : MemoInv i S g trN P sk) (hct : MemoInv i S g trN P ct) :
    MemoInv i S g trN P (DY.PQKem.kemRejKey sk ct) := fun y hy hinj hnk => by
  change y ∈ (gamma' i S g ({ sk, cipher := ct } : DY.PQKem.RejKey.SubF DY.Bytes).pack).memo at hy
  rw [gamma'_kemRej_eq, mem_node2] at hy
  rcases hy with rfl | h1 | h2
  · rw [assumedInjectiveKg_kemRej] at hinj; cases hinj
  · exact hsk y h1 hinj hnk
  · exact hct y h2 hinj hnk

private theorem kemEncaps_lens (hreal : RealPrimsMatchKg i) {pk ent : DY.Bytes}
    (hpk_len : (gamma i S g pk).length = 1568) (h32e : (gamma' i S g ent).bytes.length = 32) :
    (((i DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol
        [(gamma' i S g pk).bytes, (gamma' i S g ent).bytes]).getD []).take 1568).length = 1568 ∧
    (((i DY.Libsignal.PQXDH.Refinement.kyberEncapsSymbol
        [(gamma' i S g pk).bytes, (gamma' i S g ent).bytes]).getD []).drop 1568).length = 32 := by
  have henc := hreal.2.2.2.2.2.1 ⟨(gamma' i S g pk).bytes, hpk_len⟩ ⟨(gamma' i S g ent).bytes, h32e⟩
  simp only [List.Vector.toList] at henc; rw [henc]
  have h1 := (DY.Libsignal.Composed.Refinement.Keygen.realCliHooksKg.Q.encaps
    ⟨(gamma' i S g pk).bytes, hpk_len⟩ ⟨(gamma' i S g ent).bytes, h32e⟩).1.property
  have h2 := (DY.Libsignal.Composed.Refinement.Keygen.realCliHooksKg.Q.encaps
    ⟨(gamma' i S g pk).bytes, hpk_len⟩ ⟨(gamma' i S g ent).bytes, h32e⟩).2.property
  simp only [Option.getD_some, List.length_take, List.length_drop, List.length_append]
  exact ⟨by omega, by omega⟩

private theorem memoInv_kemSS (hreal : RealPrimsMatchKg i) (h32 : ∀ x, x.2.2.length = 32 → P x)
    {pk ent : DY.Bytes} (hpk_len : (gamma i S g pk).length = 1568)
    (hpk : MemoInv i S g trN P pk) (hent : MemoInv i S g trN P ent) :
    MemoInv i S g trN P (DY.PQKem.kemEncap pk ent).2 := fun y hy hinj hnk => by
  change y ∈ (gamma' i S g ({ pk, entropy := ent } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack).memo at hy
  rw [gamma'_kemSS_eq] at hy; split at hy
  · next h32e =>
    rw [mem_node2] at hy
    rcases hy with rfl | h1 | h2
    · exact h32 _ (kemEncaps_lens hreal hpk_len h32e).2
    · exact hpk y h1 hinj hnk
    · exact hent y h2 hinj hnk
  · rw [mem_op2] at hy; exact hy.elim (fun h1 => hpk y h1 hinj hnk) (fun h2 => hent y h2 hinj hnk)

theorem memoInv_kemEncap (hreal : RealPrimsMatchKg i)
    (h1568 : ∀ x, x.2.2.length = 1568 → P x) (h32 : ∀ x, x.2.2.length = 32 → P x)
    {pk ent : DY.Bytes} (hpk_len : (gamma i S g pk).length = 1568)
    (hpk : MemoInv i S g trN P pk) (hent : MemoInv i S g trN P ent) :
    MemoInv i S g trN P (DY.PQKem.kemEncap pk ent).1 ∧
    MemoInv i S g trN P (DY.PQKem.kemEncap pk ent).2 := by
  refine ⟨fun y hy hinj hnk => ?_, memoInv_kemSS hreal h32 hpk_len hpk hent⟩
  change y ∈ (gamma' i S g ({ pk, entropy := ent } : DY.PQKem.Encap.SubF DY.Bytes).pack).memo at hy
  rw [gamma'_kemEncap_eq] at hy; split at hy
  · next h32e =>
    rw [mem_node2] at hy
    rcases hy with rfl | h1 | h2
    · exact h1568 _ (kemEncaps_lens hreal hpk_len h32e).1
    · exact hpk y h1 hinj hnk
    · exact hent y h2 hinj hnk
  · rw [mem_op2] at hy; exact hy.elim (fun h1 => hpk y h1 hinj hnk) (fun h2 => hent y h2 hinj hnk)

private theorem memoInv_kemDecap (hreal : RealPrimsMatchKg i)
    (hpk_len : ∀ b, (S.kemPk b).length = 1568) (h32 : ∀ x, x.2.2.length = 32 → P x)
    {sk ct ss : DY.Bytes} (hsk : MemoInv i S g trN P sk) (hct : MemoInv i S g trN P ct)
    (hdec : errToOption (DY.PQKem.kemDecap sk ct) = some ss) :
    MemoInv i S g trN P ss := by
  obtain ⟨e, hct_eq, rfl⟩ := kemDecap_eq_some_iff.mp hdec
  have he : MemoInv i S g trN P e := fun z hz hinj hnk => hct z (by
    rw [hct_eq]
    change z ∈ (gamma' i S g ({ pk := DY.PQKem.kemPk sk, entropy := e } : DY.PQKem.Encap.SubF DY.Bytes).pack).memo
    rw [gamma'_kemEncap_eq]; split
    · rw [mem_node2]; exact Or.inr (Or.inr hz)
    · rw [mem_op2]; exact Or.inr hz) hinj hnk
  exact memoInv_kemSS hreal h32 (by unfold gamma; rw [gamma'_kemPk_eq]; exact hpk_len _) (memoInv_kemPk hsk) he

theorem memoInv_encodeEC {k : DY.Bytes} (h : MemoInv i S g trN P k) :
    MemoInv i S g trN P (encodeEC k) := memoInv_concat (memoInv_literalToBytes _) h

theorem memoInv_encodeKEM {k : DY.Bytes} (h : MemoInv i S g trN P k) :
    MemoInv i S g trN P (encodeKEM k) := memoInv_concat (memoInv_literalToBytes _) h

theorem memoInv_serializedIk {k : DY.Bytes} (h : MemoInv i S g trN P k) :
    MemoInv i S g trN P (serializedIk k) := memoInv_encodeEC h

theorem memoInv_pqxdhIkm {dh1 dh2 dh3 ss : DY.Bytes} {dh4 : Option DY.Bytes}
    (h1 : MemoInv i S g trN P dh1) (h2 : MemoInv i S g trN P dh2) (h3 : MemoInv i S g trN P dh3)
    (h4 : ∀ d, dh4 = some d → MemoInv i S g trN P d) (hss : MemoInv i S g trN P ss) :
    MemoInv i S g trN P (pqxdhIkm dh1 dh2 dh3 dh4 ss) := by
  unfold pqxdhIkm
  refine memoInv_concat (memoInv_literalToBytes _)
    (memoInv_concat h1 (memoInv_concat h2 (memoInv_concat h3 ?_)))
  cases dh4 with | none => exact hss | some d => exact memoInv_concat (h4 d rfl) hss

theorem memoInv_pqxdhKdf (h32 : ∀ x, x.2.2.length = 32 → P x) {ikm : DY.Bytes}
    (hikm : MemoInv i S g trN P ikm) :
    MemoInv i S g trN P (pqxdhKdf ikm).rk ∧ MemoInv i S g trN P (pqxdhKdf ikm).ck ∧
    MemoInv i S g trN P (pqxdhKdf ikm).pqr :=
  let hprk := memoInv_kdfExtract h32 (memoInv_literalToBytes _) hikm
  ⟨memoInv_hkdfBlock1 h32 hprk (memoInv_literalToBytes _),
   memoInv_hkdfBlock2 h32 hprk (memoInv_literalToBytes _),
   memoInv_hkdfBlock3 h32 hprk (memoInv_literalToBytes _)⟩

theorem memoInv_spqrInit {a p : DY.Bytes}
    (ha : MemoInv i S g trN P a) (hp : MemoInv i S g trN P p) :
    MemoInv i S g trN P (DY.Spqr.spqrInit a p) := fun y hy hinj hnk => by
  change y ∈ (gamma' i S g ({ authKey := a, params := p } : DY.Spqr.InitState.SubF DY.Bytes).pack).memo at hy
  rw [gamma'_spqrInit_eq, mem_op2] at hy
  exact hy.elim (fun h1 => ha y h1 hinj hnk) (fun h2 => hp y h2 hinj hnk)

private theorem memoInv_spqrSendKey {st coins : DY.Bytes}
    (hst : MemoInv i S g trN P st) (hcoins : MemoInv i S g trN P coins) :
    MemoInv i S g trN P (DY.Spqr.spqrSend st coins).2.1 := fun y hy hinj hnk => by
  unfold DY.Spqr.spqrSend at hy; dsimp only at hy
  cases hv : st.view? DY.Spqr.InitState.SubF with
  | none =>
    rw [hv, gamma'_spqrSendKey_eq, mem_sk2] at hy
    exact hy.elim (fun h1 => hst y h1 hinj hnk) (fun h2 => hcoins y h2 hinj hnk)
  | some x =>
    have hp := DY.Bytes.pack_view? DY.Spqr.InitState.SubF st; rw [hv] at hp hy; dsimp only at hy
    unfold DY.Spqr.spqrChainKey DY.Spqr.encodeSpqrIndexTerm at hy
    rw [gamma'_spqrChainKey_eq, mem_sk3] at hy
    rcases hy with h1 | h2 | h3
    · exact hst y (by rw [← hp, gamma'_spqrInit_eq, mem_op2]; exact Or.inl h1) hinj hnk
    · exact hst y (by rw [← hp, gamma'_spqrInit_eq, mem_op2]; exact Or.inr h2) hinj hnk
    · exact False.elim (literalToBytes_memo_not_inj i S g _ h3 hinj)

private theorem memoInv_spqrRecvKey {st msg : DY.Bytes} {idx : UInt32} {r : DY.Bytes × DY.Bytes}
    (hrecv : DY.Spqr.spqrRecv st msg idx = some r)
    (hst : MemoInv i S g trN P st) (hmsg : MemoInv i S g trN P msg) :
    MemoInv i S g trN P r.2 := fun y hy hinj hnk => by
  unfold DY.Spqr.spqrRecv at hrecv; split at hrecv; cases hrecv
  cases hv : st.view? DY.Spqr.InitState.SubF with
  | none =>
    rw [hv] at hrecv; injection hrecv with hr'; rw [← hr', gamma'_spqrRecvKey_eq, mem_sk2] at hy
    exact hy.elim (fun h1 => hst y h1 hinj hnk) (fun h2 => hmsg y h2 hinj hnk)
  | some x =>
    have hp := DY.Bytes.pack_view? DY.Spqr.InitState.SubF st; rw [hv] at hp hrecv; dsimp only at hrecv
    cases hd : DY.Spqr.spqrParamsDir? x.params with
    | none => rw [hd] at hrecv; cases hrecv
    | some _ =>
      rw [hd] at hrecv; injection hrecv with hr'; rw [← hr'] at hy; dsimp only at hy
      split at hy
      · exact False.elim (literalToBytes_memo_not_inj i S g _ hy hinj)
      · unfold DY.Spqr.spqrChainKey DY.Spqr.encodeSpqrDirectionParams DY.Spqr.encodeSpqrIndexTerm at hy
        rw [gamma'_spqrChainKey_eq, mem_sk3] at hy
        rcases hy with h1 | h2 | h3
        · exact hst y (by rw [← hp, gamma'_spqrInit_eq, mem_op2]; exact Or.inl h1) hinj hnk
        · exact False.elim (literalToBytes_memo_not_inj i S g _ h2 hinj)
        · exact False.elim (literalToBytes_memo_not_inj i S g _ h3 hinj)

local macro "mi_node" eq:term:max lem:term:max y:ident hy:ident hinj:ident hnk:ident hself:term:max hs:ident* : tactic => do
  let body ← match hs.size with
    | 1 => `(tactic| (rcases $hy:ident with h0 | h1
                      · subst h0; exact $hself
                      · exact $(hs[0]!) $y h1 $hinj $hnk))
    | 2 => `(tactic| (rcases $hy:ident with h0 | h1 | h2
                      · subst h0; exact $hself
                      · exact $(hs[0]!) $y h1 $hinj $hnk
                      · exact $(hs[1]!) $y h2 $hinj $hnk))
    | _ => `(tactic| (rcases $hy:ident with h0 | h1 | h2 | h3
                      · subst h0; exact $hself
                      · exact $(hs[0]!) $y h1 $hinj $hnk
                      · exact $(hs[1]!) $y h2 $hinj $hnk
                      · exact $(hs[2]!) $y h3 $hinj $hnk))
  `(tactic| (rw [$eq:term, $lem:term] at $hy:ident; $body))

local macro "mi_op2" eq:term:max y:ident hy:ident hinj:ident hnk:ident h1:ident h2:ident : tactic =>
  `(tactic| (rw [$eq:term, mem_op2] at $hy:ident
             exact ($hy:ident).elim (fun ha => $h1 $y ha $hinj $hnk) (fun hb => $h2 $y hb $hinj $hnk)))

local macro "mi_elim_op2" eq:term:max h1:ident : tactic =>
  `(tactic| refine ⟨⟨?_, fun y hy hinj hnk => $h1 y (by rw [$eq:term, mem_op2]; exact Or.inl hy) hinj hnk⟩,
      ⟨?_, fun y hy hinj hnk => $h1 y (by rw [$eq:term, mem_op2]; exact Or.inr hy) hinj hnk⟩⟩)

/-- **Universal Attacker-Knowledge Closure for `MemoInv` (ZERO hypotheses on `P`!):**
Every self-node derived by the attacker on `tr_k ≤ trN` is already attacker-known on `trN`,
contradicting `¬ x.1.AttackerKnows trN`, and non-injective self-nodes fail `assumedInjectiveKg`. -/
theorem memoInv_attackerKnows {tr_k : ExecTrace} (hle : tr_k ≤ trN)
    (hBase : ∀ b, tr_k.BaseAttackerKnows b → MemoInv i S g trN P b)
    {b : DY.Bytes} (hk : b.AttackerKnows tr_k) : MemoInv i S g trN P b := by
  have hInv : ∀ t, t.AttackerKnows tr_k → t.AttackerKnows tr_k ∧ MemoInv i S g trN P t := fun t ht => by
    refine composed_attackerKnows_ind (tr := tr_k)
      (P := fun u => u.AttackerKnows tr_k ∧ MemoInv i S g trN P u)
      ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ht
    · intro x hx; exact ⟨DY.Bytes.AttackerKnows.prove_from_base x tr_k hx, hBase x hx⟩
    · intro bs
      exact ⟨DY.Bytes.AttackerKnows.prove DY.Literal.literalToBytes.attackerKnowledge _ tr_k
          (by rw [DY.Literal.literalToBytes.attackerKnowledge_pred]; exact ⟨bs, rfl⟩),
        memoInv_literalToBytes bs⟩
    · intro l r ⟨hkl, h1⟩ ⟨hkr, h2⟩
      exact ⟨DY.Concat.attacker_knows_concat l r tr_k hkl hkr, memoInv_concat h1 h2⟩
    · intro l r ⟨hkc, h⟩
      refine ⟨by have hs := DY.Concat.attacker_knows_split (DY.Concat.concat l r) l.length tr_k hkc; rw [DY.Concat.split_concat] at hs; exact hs.1,
        fun y hy hinj hnk => h y (by rw [gamma'_concat_eq, mem_node2]; exact Or.inr (Or.inl hy)) hinj hnk⟩
    · intro l r ⟨hkc, h⟩
      refine ⟨by have hs := DY.Concat.attacker_knows_split (DY.Concat.concat l r) l.length tr_k hkc; rw [DY.Concat.split_concat] at hs; exact hs.2,
        fun y hy hinj hnk => h y (by rw [gamma'_concat_eq, mem_node2]; exact Or.inr (Or.inr hy)) hinj hnk⟩
    · intro sk ⟨hksk, h1⟩
      have hkn := DY.DiffieHellman.attacker_knows_dhPk sk tr_k hksk
      refine ⟨hkn, fun y hy hinj hnk => ?_⟩
      mi_node gamma'_dhPk_eq mem_node1 y hy hinj hnk (absurd (DY.Bytes.AttackerKnows_le _ tr_k trN hle hkn) hnk) h1
    · intro pk sk ⟨hkpk, h1⟩ ⟨hksk, h2⟩
      have hkn := DY.DiffieHellman.attacker_knows_dh pk sk tr_k hkpk hksk
      refine ⟨hkn, fun y hy hinj hnk => ?_⟩
      have hdh_ak := DY.Bytes.AttackerKnows_le _ tr_k trN hle hkn
      cases hvp : pk.view? DY.DiffieHellman.DhPk.SubF with
      | none =>
        simp only [DY.DiffieHellman.dh, hvp] at hy hdh_ak
        mi_node gamma'_dh_pack_eq mem_node2 y hy hinj hnk (absurd hdh_ak hnk) h1 h2
      | some sp =>
        have hpk_eq := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF pk; rw [hvp] at hpk_eq
        by_cases hle' : sk ≤ sp.sk
        · simp only [DY.DiffieHellman.dh, hvp, hle', ↓reduceIte] at hy hdh_ak
          rw [gamma'_dh_pack_eq, mem_node2] at hy
          rcases hy with rfl | ha | hb
          · exact absurd hdh_ak hnk
          · exact h1 y (by dsimp only at hpk_eq; rw [← hpk_eq]; exact ha) hinj hnk
          · exact h2 y hb hinj hnk
        · simp only [DY.DiffieHellman.dh, hvp, hle', ↓reduceIte] at hy hdh_ak
          rw [gamma'_dh_pack_eq, mem_node2] at hy
          rcases hy with rfl | ha | hb
          · exact absurd hdh_ak hnk
          · have hkn_pk := DY.DiffieHellman.attacker_knows_dhPk sk tr_k hksk
            change y ∈ (gamma' i S g (DY.DiffieHellman.dhPk sk)).memo at ha
            mi_node gamma'_dhPk_eq mem_node1 y ha hinj hnk (absurd (DY.Bytes.AttackerKnows_le _ tr_k trN hle hkn_pk) hnk) h2
          · dsimp only at hpk_eq
            exact memoInv_of_dhPk (by rw [← hpk_eq] at h1; exact h1) y hb hinj hnk
    · intro s ikm ⟨hks, h1⟩ ⟨hki, h2⟩
      have hkn := DY.KdfExtract.attacker_knows_kdfExtract s ikm tr_k hks hki
      refine ⟨hkn, fun y hy hinj hnk => ?_⟩
      mi_node gamma'_kdf_eq mem_node2 y hy hinj hnk (absurd (DY.Bytes.AttackerKnows_le _ tr_k trN hle hkn) hnk) h1 h2
    · intro k iv m ⟨hkk, h1⟩ ⟨hkiv, h2⟩ ⟨hkm, h3⟩
      have hkn := DY.SymEnc.attacker_knows_symEnc k iv m tr_k hkk hkiv hkm
      refine ⟨hkn, fun y hy hinj hnk => ?_⟩
      mi_node gamma'_sym_eq mem_node3 y hy hinj hnk (absurd (DY.Bytes.AttackerKnows_le _ tr_k trN hle hkn) hnk) h1 h2 h3
    · intro k iv m ⟨hkk, _⟩ ⟨hkiv, _⟩ ⟨hkct, h3⟩
      refine ⟨DY.SymEnc.attacker_knows_symDec k iv _ m tr_k hkk hkiv hkct (DY.SymEnc.symDec_symEnc _ _ _),
        fun y hy hinj hnk => h3 y (by rw [gamma'_sym_eq, mem_node3]; exact Or.inr (Or.inr (Or.inr hy))) hinj hnk⟩
    · intro m ⟨hkm, h1⟩
      have hkn := DY.Trunc.attacker_knows_trunc8 m tr_k hkm
      refine ⟨hkn, fun y hy hinj hnk => ?_⟩
      mi_node gamma'_trunc_eq mem_node1 y hy hinj hnk (absurd (DY.Bytes.AttackerKnows_le _ tr_k trN hle hkn) hnk) h1
    · intro k v t ⟨hkk, h1⟩
      have hnorm := memoInv_normalizeX25519Key h1
      refine ⟨DY.Bytes.AttackerKnows.prove DY.X25519.x25519Variant.attackerKnowledge _ tr_k ⟨k, v, t, rfl, hkk⟩, ?_⟩
      unfold DY.X25519.x25519TorsionVariant; split
      · exact hnorm
      · intro y hy hinj hnk
        mi_node gamma'_var_eq mem_node1 y hy hinj hnk (by rw [assumedInjectiveKg_var] at hinj; cases hinj) hnorm
    · intro x ⟨hkx, h1⟩
      exact ⟨DY.Bytes.AttackerKnows.prove DY.X25519.normalizeX25519Key.attackerKnowledge _ tr_k ⟨x, hkx, rfl⟩,
        fun y hy hinj hnk => h1 y (by rw [gamma'_var_eq, mem_node1]; exact Or.inr hy) hinj hnk⟩
    · intro sk ⟨hksk, h1⟩
      exact ⟨DY.Bytes.AttackerKnows.prove DY.PQKem.kemPk.attackerKnowledge _ tr_k ⟨sk, rfl, hksk⟩, memoInv_kemPk h1⟩
    · intro pk e ⟨hkpk, h1⟩ ⟨hke, h2⟩
      have hkn : (DY.PQKem.kemEncap pk e).1.AttackerKnows tr_k :=
        DY.Bytes.AttackerKnows.prove DY.PQKem.kemEncapCipher.attackerKnowledge _ tr_k ⟨pk, e, (DY.PQKem.kemEncap pk e).2, rfl, hkpk, hke⟩
      refine ⟨hkn, fun y hy hinj hnk => ?_⟩
      change y ∈ (gamma' i S g ({ pk, entropy := e } : DY.PQKem.Encap.SubF DY.Bytes).pack).memo at hy
      rw [gamma'_kemEncap_eq] at hy; split at hy
      · rw [mem_node2] at hy
        rcases hy with rfl | ha | hb
        · exact absurd (DY.Bytes.AttackerKnows_le _ tr_k trN hle hkn) hnk
        · exact h1 y ha hinj hnk
        · exact h2 y hb hinj hnk
      · rw [mem_op2] at hy; exact hy.elim (fun ha => h1 y ha hinj hnk) (fun hb => h2 y hb hinj hnk)
    · intro pk e ⟨hkpk, h1⟩ ⟨hke, h2⟩
      have hkn : (DY.PQKem.kemEncap pk e).2.AttackerKnows tr_k :=
        DY.Bytes.AttackerKnows.prove DY.PQKem.kemEncapSS.attackerKnowledge _ tr_k ⟨pk, e, (DY.PQKem.kemEncap pk e).1, rfl, hkpk, hke⟩
      refine ⟨hkn, fun y hy hinj hnk => ?_⟩
      change y ∈ (gamma' i S g ({ pk, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack).memo at hy
      rw [gamma'_kemSS_eq] at hy; split at hy
      · rw [mem_node2] at hy
        rcases hy with rfl | ha | hb
        · exact absurd (DY.Bytes.AttackerKnows_le _ tr_k trN hle hkn) hnk
        · exact h1 y ha hinj hnk
        · exact h2 y hb hinj hnk
      · rw [mem_op2] at hy; exact hy.elim (fun ha => h1 y ha hinj hnk) (fun hb => h2 y hb hinj hnk)
    · intro sk e ⟨hksk, _⟩ ⟨hkc, h2⟩
      have hkn : (DY.PQKem.kemEncap (DY.PQKem.kemPk sk) e).2.AttackerKnows tr_k :=
        DY.Bytes.AttackerKnows.prove DY.PQKem.kemDecap.attackerKnowledge _ tr_k
          ⟨sk, (DY.PQKem.kemEncap (DY.PQKem.kemPk sk) e).1, (kemDecap_eq_some_iff.mpr ⟨e, rfl, rfl⟩).symm, hksk, hkc⟩
      refine ⟨hkn, fun y hy hinj hnk => ?_⟩
      change y ∈ (gamma' i S g ({ pk := DY.PQKem.kemPk sk, entropy := e } : DY.PQKem.SharedSecret.SubF DY.Bytes).pack).memo at hy
      have hch : ∀ z, (z ∈ (gamma' i S g (DY.PQKem.kemPk sk)).memo ∨ z ∈ (gamma' i S g e).memo) →
          z ∈ (gamma' i S g ({ pk := DY.PQKem.kemPk sk, entropy := e } : DY.PQKem.Encap.SubF DY.Bytes).pack).memo := by
        intro z hz; rw [gamma'_kemEncap_eq]; split
        · rw [mem_node2]; exact Or.inr hz
        · rw [mem_op2]; exact hz
      rw [gamma'_kemSS_eq] at hy; split at hy
      · rw [mem_node2] at hy
        rcases hy with rfl | ha | hb
        · exact absurd (DY.Bytes.AttackerKnows_le _ tr_k trN hle hkn) hnk
        · exact h2 y (hch y (Or.inl ha)) hinj hnk
        · exact h2 y (hch y (Or.inr hb)) hinj hnk
      · rw [mem_op2] at hy; exact h2 y (hch y hy) hinj hnk
    · intro sk ct ⟨hksk, h1⟩ ⟨hkct, h2⟩
      exact ⟨DY.Bytes.AttackerKnows.prove DY.PQKem.kemRejKey.attackerKnowledge _ tr_k ⟨sk, ct, rfl, hksk, hkct⟩,
        memoInv_kemRej h1 h2⟩
    · intro sk ⟨hksk, h1⟩; exact ⟨DY.Signature.attacker_knows_vk sk tr_k hksk, memoInv_vk h1⟩
    · intro sk nonce msg ⟨hksk, h1⟩ ⟨hknon, h2⟩ ⟨hkmsg, h3⟩
      exact ⟨DY.Signature.attacker_knows_sign sk nonce msg tr_k hksk hknon hkmsg, memoInv_sign h1 h2 h3⟩
    · intro a p ⟨hka, h1⟩ ⟨hkp, h2⟩
      exact ⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrInit.attackerKnowledge _ tr_k ⟨a, p, rfl, hka, hkp⟩,
        memoInv_spqrInit h1 h2⟩
    · intro a p idx ⟨hka, h1⟩ ⟨hkp, h2⟩ ⟨hki, h3⟩
      refine ⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrChainKey.attackerKnowledge _ tr_k ⟨a, p, idx, rfl, hka, hkp, hki⟩, fun y hy hinj hnk => ?_⟩
      change y ∈ (gamma' i S g ({ authKey := a, params := p, idx } : DY.Spqr.ChainKey.SubF DY.Bytes).pack).memo at hy
      rw [gamma'_spqrChainKey_eq, mem_sk3] at hy
      rcases hy with ha | hb | hc'
      · exact h1 y ha hinj hnk
      · exact h2 y hb hinj hnk
      · exact h3 y hc' hinj hnk
    · intro st c ⟨hkst, h1⟩ ⟨hkc, h2⟩
      refine ⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrSendState.attackerKnowledge _ tr_k ⟨st, c, rfl, hkst, hkc⟩, fun y hy hinj hnk => ?_⟩
      change y ∈ (gamma' i S g ({ st, coins := c } : DY.Spqr.SendState.SubF DY.Bytes).pack).memo at hy
      mi_op2 gamma'_spqrSendSt_eq y hy hinj hnk h1 h2
    · intro st c ⟨hkst, h1⟩ ⟨hkc, h2⟩
      exact ⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrSendKey.attackerKnowledge _ tr_k ⟨st, c, rfl, hkst, hkc⟩,
        memoInv_spqrSendKey h1 h2⟩
    · intro st c ⟨hkst, h1⟩ ⟨hkc, h2⟩
      refine ⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrSendMsg.attackerKnowledge _ tr_k ⟨st, c, rfl, hkst, hkc⟩, fun y hy hinj hnk => ?_⟩
      change y ∈ (gamma' i S g ({ st, coins := c } : DY.Spqr.SendMsg.SubF DY.Bytes).pack).memo at hy
      mi_op2 gamma'_spqrSendMsg_eq y hy hinj hnk h1 h2
    · intro st m idx r hrecv ⟨hkst, h1⟩ ⟨hkm, h2⟩
      have hr1 : r.1 = ({ st, msg := m } : DY.Spqr.RecvState.SubF DY.Bytes).pack := by
        unfold DY.Spqr.spqrRecv at hrecv; split at hrecv; cases hrecv
        cases hv : st.view? DY.Spqr.InitState.SubF with
        | none => rw [hv] at hrecv; injection hrecv with h'; rw [← h']
        | some x =>
          rw [hv] at hrecv; dsimp only at hrecv
          cases hd : DY.Spqr.spqrParamsDir? x.params with
          | none => rw [hd] at hrecv; cases hrecv
          | some _ => rw [hd] at hrecv; injection hrecv with h'; rw [← h']
      refine ⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrRecvState.attackerKnowledge _ tr_k ⟨st, m, idx, r, hrecv, rfl, hkst, hkm⟩, fun y hy hinj hnk => ?_⟩
      rw [hr1] at hy; mi_op2 gamma'_spqrRecvSt_eq y hy hinj hnk h1 h2
    · intro st m idx r hrecv ⟨hkst, h1⟩ ⟨hkm, h2⟩
      exact ⟨DY.Bytes.AttackerKnows.prove DY.Spqr.spqrRecvKey.attackerKnowledge _ tr_k ⟨st, m, idx, r, hrecv, rfl, hkst, hkm⟩,
        memoInv_spqrRecvKey hrecv h1 h2⟩
    · intro x ⟨hkx, h1⟩; mi_elim_op2 gamma'_spqrInit_eq h1
      · exact DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ tr_k (Or.inl ⟨x, hkx, Or.inl rfl⟩)
      · exact DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ tr_k (Or.inl ⟨x, hkx, Or.inr rfl⟩)
    · intro x ⟨hkx, h1⟩; mi_elim_op2 gamma'_spqrSendSt_eq h1
      · exact DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ tr_k (Or.inr (Or.inl ⟨x, hkx, Or.inl rfl⟩))
      · exact DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ tr_k (Or.inr (Or.inl ⟨x, hkx, Or.inr rfl⟩))
    · intro x ⟨hkx, h1⟩; mi_elim_op2 gamma'_spqrRecvSt_eq h1
      · exact DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ tr_k (Or.inr (Or.inr ⟨x, hkx, Or.inl rfl⟩))
      · exact DY.Bytes.AttackerKnows.prove DY.Spqr.spqrStateArg.attackerKnowledge _ tr_k (Or.inr (Or.inr ⟨x, hkx, Or.inr rfl⟩))
    · intro x ⟨hk1, h1⟩ ⟨hk2, h2⟩ ⟨hk3, h3⟩
      refine ⟨DY.TrWire.attacker_knows_trWireMsg _ _ _ _ _ _ _ tr_k hk1 hk2 hk3, fun y hy hinj hnk => ?_⟩
      mi_node gamma'_trWire_eq mem_node3 y hy hinj hnk (by rw [assumedInjectiveKg_trWire] at hinj; cases hinj) h1 h2 h3
    · intro x ⟨hkx, h1⟩
      have ⟨hk1, hk2, hk3⟩ := DY.TrWire.attacker_knows_trWireMsg_args _ _ _ _ _ _ _ tr_k hkx
      refine ⟨⟨hk1, fun y hy hinj hnk => h1 y (by rw [gamma'_trWire_eq, mem_node3]; exact Or.inr (Or.inl hy)) hinj hnk⟩,
        ⟨hk2, fun y hy hinj hnk => h1 y (by rw [gamma'_trWire_eq, mem_node3]; exact Or.inr (Or.inr (Or.inl hy))) hinj hnk⟩,
        ⟨hk3, fun y hy hinj hnk => h1 y (by rw [gamma'_trWire_eq, mem_node3]; exact Or.inr (Or.inr (Or.inr hy))) hinj hnk⟩⟩
  exact (hInv b hk).2

end MemoInvKit

/-! ## 4. `MemoProjectsToPrefix` & Structural Projection (`memoProjects_of_projMemo`) -/

private def SendColProj (cfg : ProjCfg) (r0 : ProtocolSetup)
    (trN tr0 : ExecTrace) (vis0 : List VisEntry) (x : MemoE) : Prop :=
  x.2.2.length ≠ 32 → x.2.2.length ≠ 64 →
    SafeTerm cfg x.1 ∧ termDepth x.1 ≤ cfg.M ∧ FillAllowed cfg (·.AttackerKnows trN) x.1 ∧
    (projTerm cfg x.1, (gamma' cfg.interp' cfg.S0 (projGhost cfg) (projTerm cfg x.1)).shape, x.2.2) ∈
      (prefixTerms r0 tr0 vis0).flatMap fun w => (gamma' cfg.interp' cfg.S0 (projGhost cfg) w).memo

private abbrev MP (cfg : ProjCfg) (r0 : ProtocolSetup) (trN tr0 : ExecTrace) (vis0 : List VisEntry) :
    DY.Bytes → Prop :=
  MemoInv cfg.interp cfg.SN cfg.gN trN (SendColProj cfg r0 trN tr0 vis0)

private abbrev BSI (cfg : ProjCfg) (r0 : ProtocolSetup) (trN tr0 : ExecTrace) (vis0 : List VisEntry)
    (tr_k : ExecTrace) : Prop :=
  (∀ b, tr_k.BaseAttackerKnows b → MP cfg r0 trN tr0 vis0 b) ∧
  (∀ i s pk n seed rIdx srcIdx,
    tr_k.getEventAt TREvent i = some (.SkippedKeyStored s pk n seed rIdx srcIdx) →
    MP cfg r0 trN tr0 vis0 seed)

private theorem sendColProj_of_32 {cfg : ProjCfg} {r0 : ProtocolSetup}
    {trN tr0 : ExecTrace} {vis0 : List VisEntry} (x : MemoE) (h : x.2.2.length = 32) :
    SendColProj cfg r0 trN tr0 vis0 x := fun hne _ => absurd h hne

private theorem randTerm_mp_of_len {cfg : ProjCfg} {r0 : ProtocolSetup}
    {trN tr0 : ExecTrace} {vis0 : List VisEntry} {ts n : Nat}
    (hlen : (cfg.gN.σ ts n).length = 32 ∨ (cfg.gN.σ ts n).length = 64) :
    MP cfg r0 trN tr0 vis0 (randTerm ts n) :=
  memoInv_rand fun _ h32 h64 => hlen.elim (fun h => absurd h h32) (fun h => absurd h h64)

private theorem projHyps_setup_rand_lens {cfg : ProjCfg} (h : ProjHyps cfg) :
    (cfg.gN.σ 0 32).length = 32 ∧ (cfg.gN.σ 5 32).length = 32 ∧
    (cfg.gN.σ 10 32).length = 32 ∧ (cfg.gN.σ 11 64).length = 64 ∧
    (cfg.gN.σ 16 64).length = 64 ∧ (cfg.gN.σ 17 64).length = 64 ∧
    (cfg.gN.σ cfg.baseA 32).length = 32 ∧ (cfg.gN.σ (cfg.baseA + 1) 64).length = 64 ∧
    (cfg.gN.σ (cfg.baseA + 6) 64).length = 64 ∧ (cfg.gN.σ (cfg.baseA + 7) 64).length = 64 ∧
    (cfg.w.withOpk = true →
      (cfg.gN.σ 22 32).length = 32 ∧ (cfg.gN.σ 26 64).length = 64 ∧
      (cfg.gN.σ 27 64).length = 64) := by
  have hs := projHyps_sigma_base cfg h
  have hcl : ∀ xs : HwBytes, xs.length = 32 → (DY.Libsignal.Composed.Refinement.clamp xs).length = 32 :=
    fun xs hxs => by simp [DY.Libsignal.Composed.Refinement.clamp, hxs]
  have hsl : ∀ (xs : HwBytes) (off k : Nat), off + k ≤ xs.length →
      (DY.Libsignal.Refinement.slice xs off k).length = k := fun _ _ _ _ => by
    simp only [DY.Libsignal.Refinement.slice, List.length_take, List.length_drop]; omega
  have hst : ∀ (xs : HwBytes) (off k : Nat),
      (DY.Libsignal.Composed.Refinement.Keygen.stride4Bytes xs off k).length = k :=
    fun _ _ _ => by simp [DY.Libsignal.Composed.Refinement.Keygen.stride4Bytes]
  have hlenA : cfg.ks.coinsA.length = 452 := by rw [h.hcoinsA, keygenCoinsLen, h.hnA]
  have hlenB : cfg.ks.coinsB.length = 452 + 352 * (if cfg.w.withOpk then 1 else 0) := by
    rw [h.hcoinsB, keygenCoinsLen, h.hnB]
  have hB452 : 452 ≤ cfg.ks.coinsB.length := by rw [hlenB]; omega
  refine ⟨by rw [hs.1]; exact hcl _ (hsl _ 0 32 (by omega)),
    by rw [hs.2.1]; exact hcl _ (hsl _ 0 32 (by omega)),
    by rw [hs.2.2.1]; exact hcl _ (hsl _ 36 32 (by omega)),
    by rw [hs.2.2.2.1]; exact hsl _ 68 64 (by omega),
    by rw [hs.2.2.2.2.1]; exact hst _ 132 64,
    by rw [hs.2.2.2.2.2.1]; exact hsl _ 388 64 (by omega),
    by rw [hs.2.2.2.2.2.2.1]; exact hcl _ (hsl _ 36 32 (by omega)),
    by rw [hs.2.2.2.2.2.2.2.1]; exact hsl _ 68 64 (by omega),
    by rw [hs.2.2.2.2.2.2.2.2.1]; exact hst _ 132 64,
    by rw [hs.2.2.2.2.2.2.2.2.2.1]; exact hsl _ 388 64 (by omega), fun hw => ?_⟩
  simp only [hw, ↓reduceIte] at hlenB; have h22 := hs.2.2.2.2.2.2.2.2.2.2 hw
  exact ⟨by rw [h22.1]; exact hcl _ (hsl _ 452 32 (by omega)),
    by rw [h22.2.1]; exact hst _ (452 + 32) 64,
    by rw [h22.2.2]; exact hsl _ (452 + 288) 64 (by omega)⟩

local macro "mp_sub_op2" cfg:ident M0:ident proj_eq:term:max gam_eq:term:max mem_lem:term:max
    safe_lem:term:max dep_lem:term:max fill_lem:term:max : tactic =>
  `(tactic| (
    intro x ih1 ih2 hSub hs hd hf y hy hinj hnk
    rw [$gam_eq:term, $mem_lem:term] at hy
    have hs' := ($safe_lem $cfg x).mp hs; rw [$dep_lem:term] at hd; have hf' := ($fill_lem $cfg _ x).mp hf
    rcases hy with h1 | h2
    · exact ih1 (fun z hz h32 h64 => hSub z (by dsimp only [$M0:ident]; rw [$proj_eq:term, $gam_eq:term, $mem_lem:term]; exact Or.inl hz) h32 h64) hs'.1 (by omega) hf'.1 y h1 hinj hnk
    · exact ih2 (fun z hz h32 h64 => hSub z (by dsimp only [$M0:ident]; rw [$proj_eq:term, $gam_eq:term, $mem_lem:term]; exact Or.inr hz) h32 h64) hs'.2 (by omega) hf'.2 y h2 hinj hnk))

local macro "mp_sub_kem" cfg:ident M0:ident Pre:ident hHyps:ident hFillMono:ident proj_eq:term:max gam_eq:term:max
    safe_lem:term:max dep_lem:term:max fill_lem:term:max : tactic =>
  `(tactic| (
    intro x ih1 ih2 hSub hs hd hf y hy hinj hnk
    have hs' := ($safe_lem $cfg x).mp hs
    have hd' : termDepth x.pk ≤ ($cfg).M ∧ termDepth x.entropy ≤ ($cfg).M := by rw [$dep_lem:term] at hd; omega
    have hf' := ($fill_lem $cfg _ x).mp hf
    have he_gam := gamma_projTerm $cfg $hHyps x.entropy hs'.2 hd'.2
    have hSubC : ∀ z, (z ∈ $M0 (projTerm $cfg x.pk) ∨ z ∈ $M0 (projTerm $cfg x.entropy)) →
        z.2.2.length ≠ 32 → z.2.2.length ≠ 64 → z ∈ $Pre := fun z hz h32 h64 => hSub z (by
      dsimp only [$M0:ident]; rw [$proj_eq:term, $gam_eq:term]; split
      · rw [mem_node2]; exact Or.inr hz
      · rw [mem_op2]; exact hz) h32 h64
    rw [$gam_eq:term] at hy; split at hy
    · next h32e =>
      rw [mem_node2] at hy
      rcases hy with h0 | h1 | h2
      · subst h0; intro h32 h64; refine ⟨hs, hd, $hFillMono _ hf, ?_⟩
        have h32e0 : (gamma' ($cfg).interp' ($cfg).S0 (projGhost $cfg) (projTerm $cfg x.entropy)).bytes.length = 32 := by
          change (gamma ($cfg).interp' ($cfg).S0 (projGhost $cfg) (projTerm $cfg x.entropy)).length = 32; rw [he_gam]; exact h32e
        have hb : (gamma' ($cfg).interp' ($cfg).S0 (projGhost $cfg) (projTerm $cfg x.pack)).bytes =
            (gamma' ($cfg).interp ($cfg).SN ($cfg).gN x.pack).bytes := gamma_projTerm $cfg $hHyps x.pack hs hd
        rw [$proj_eq:term, $gam_eq:term] at hb; simp only [h32e0, ↓reduceIte, node] at hb
        rw [$gam_eq:term] at hb; simp only [h32e, ↓reduceIte, node] at hb
        exact hSub _ (by dsimp only [$M0:ident]; rw [$proj_eq:term, $gam_eq:term]; simp only [h32e0, ↓reduceIte, node, List.mem_cons]; left; rw [hb]) h32 h64
      · exact ih1 (fun z hz => hSubC z (Or.inl hz)) hs'.1 hd'.1 hf'.1 y h1 hinj hnk
      · exact ih2 (fun z hz => hSubC z (Or.inr hz)) hs'.2 hd'.2 hf'.2 y h2 hinj hnk
    · rw [mem_op2] at hy
      exact hy.elim (fun h1 => ih1 (fun z hz => hSubC z (Or.inl hz)) hs'.1 hd'.1 hf'.1 y h1 hinj hnk)
        (fun h2 => ih2 (fun z hz => hSubC z (Or.inr hz)) hs'.2 hd'.2 hf'.2 y h2 hinj hnk)))

private theorem memoProjects_of_projMemo {cfg : ProjCfg} {r0 : ProtocolSetup}
    {trN tr0 tr_k : ExecTrace} {vis0 : List VisEntry}
    (hc : ExternContractsHoldKeygen cfg.interp) (hHyps : ProjHyps cfg) (hle : tr_k ≤ trN)
    (hFill : ∀ u, u.AttackerKnows tr_k → MP cfg r0 trN tr0 vis0 u)
    (t : DY.Bytes) :
    (∀ y ∈ (gamma' cfg.interp' cfg.S0 (projGhost cfg) (projTerm cfg t)).memo,
      y.2.2.length ≠ 32 → y.2.2.length ≠ 64 →
      y ∈ (prefixTerms r0 tr0 vis0).flatMap fun w =>
        (gamma' cfg.interp' cfg.S0 (projGhost cfg) w).memo) →
    SafeTerm cfg t → termDepth t ≤ cfg.M → FillAllowed cfg (·.AttackerKnows tr_k) t →
    MP cfg r0 trN tr0 vis0 t := by
  let M0 (w : DY.Bytes) := (gamma' cfg.interp' cfg.S0 (projGhost cfg) w).memo
  let Pre := (prefixTerms r0 tr0 vis0).flatMap M0
  let Sub (u : DY.Bytes) : Prop := ∀ y ∈ M0 (projTerm cfg u), y.2.2.length ≠ 32 → y.2.2.length ≠ 64 → y ∈ Pre
  have hrl := projHyps_setup_rand_lens hHyps
  have hc' : DY.Libsignal.Composed.Refinement.Cli.ExternContractsHoldCli cfg.interp' :=
    patchInterpForKeygen_externContracts hc
  have hFillMono : ∀ u, FillAllowed cfg (·.AttackerKnows tr_k) u → FillAllowed cfg (·.AttackerKnows trN) u :=
    fun u hu => fillAllowed_mono cfg (fun _ hk => DY.Bytes.AttackerKnows_le _ tr_k trN hle hk) u hu
  refine composedBytes_ind (P := fun u => Sub u → SafeTerm cfg u → termDepth u ≤ cfg.M →
      FillAllowed cfg (·.AttackerKnows tr_k) u → MP cfg r0 trN tr0 vis0 u)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  · intro x hSub hs hd hf y hy _ _ h32 h64
    by_cases hsz : x.size = 0
    · have hx : x.pack = randTerm x.timestamp 0 := by cases x; dsimp only at hsz; subst hsz; rfl
      rw [hx, gamma'_randTerm_zero] at hy; cases hy
    · have hx : x.pack = randTerm x.timestamp x.size := rfl
      rw [hx, gamma'_randTerm_nz _ _ _ _ _ hsz] at hy; simp only [List.mem_singleton] at hy; subst hy
      have hgam := gamma_projTerm cfg hHyps (randTerm x.timestamp x.size) hs hd
      have hpt := projTerm_randTerm cfg x.timestamp x.size; rw [hpt] at hgam
      have hbytes0 : (projGhost cfg).σ x.timestamp x.size = cfg.gN.σ x.timestamp x.size := by
        unfold gamma at hgam
        rw [gamma'_randTerm_nz _ _ _ _ _ hsz, gamma'_randTerm_nz _ _ _ _ _ hsz] at hgam; exact hgam
      refine ⟨hs, hd, hFillMono _ hf, hSub _ ?_ h32 h64⟩
      change _ ∈ M0 (projTerm cfg (randTerm x.timestamp x.size))
      rw [hpt]; dsimp only [M0]; rw [gamma'_randTerm_nz _ _ _ _ _ hsz, hbytes0]; exact List.mem_singleton_self _
  · intro x _ _ _ _; exact memoInv_lit x
  · intro x ihl ihr hSub hs hd hf
    have hs' := (safeTerm_concat cfg x.lhs x.rhs).mp hs
    have hd' : termDepth x.lhs ≤ cfg.M ∧ termDepth x.rhs ≤ cfg.M := by
      have := termDepth_concat x.lhs x.rhs; change termDepth (DY.Concat.concat x.lhs x.rhs) ≤ cfg.M at hd; omega
    have hf' := (fillAllowed_concat cfg _ x.lhs x.rhs).mp hf
    have hSub' : ∀ y, (y ∈ M0 (projTerm cfg x.lhs) ∨ y ∈ M0 (projTerm cfg x.rhs)) →
        y.2.2.length ≠ 32 → y.2.2.length ≠ 64 → y ∈ Pre := fun y hy h32 h64 => hSub y (by
      change y ∈ M0 (projTerm cfg (DY.Concat.concat x.lhs x.rhs))
      rw [projTerm_concat]; dsimp only [M0]; rw [gamma'_concat_eq, mem_node2]; exact Or.inr hy) h32 h64
    exact memoInv_concat (ihl (fun y hy => hSub' y (Or.inl hy)) hs'.1 hd'.1 hf'.1)
      (ihr (fun y hy => hSub' y (Or.inr hy)) hs'.2 hd'.2 hf'.2)
  · intro x ih hSub hs hd hf; apply memoInv_dhPk hc sendColProj_of_32
    by_cases hba : x.sk = randTerm cfg.baseA 32
    · rw [hba]; exact randTerm_mp_of_len (Or.inl hrl.2.2.2.2.2.2.1)
    · have hs' : SafeTerm cfg x.sk := ((safeTerm_dhPk cfg x.sk).mp hs).resolve_left hba
      have hd' : termDepth x.sk ≤ cfg.M := by
        change termDepth (DY.DiffieHellman.dhPk x.sk) ≤ cfg.M at hd; rw [termDepth_dhPk] at hd; omega
      refine ih (fun y hy h32 h64 => hSub y ?_ h32 h64) hs' hd' ((fillAllowed_dhPk cfg _ x.sk).mp hf)
      change y ∈ M0 (projTerm cfg (DY.DiffieHellman.dhPk x.sk))
      rw [projTerm_dhPk]; simp only [hba, ↓reduceIte]; dsimp only [M0]; rw [gamma'_dhPk_eq, mem_node1]; exact Or.inr hy
  · intro x ih1 ih2 hSub hs hd hf y hy hinj hnk
    rw [gamma'_dh_pack_eq, mem_node2] at hy
    have hd' : termDepth x.pk ≤ cfg.M ∧ termDepth x.sk ≤ cfg.M := by rw [termDepth_dh_pack] at hd; omega
    have hf' := (fillAllowed_dh_pack cfg _ x).mp hf
    rcases hy with rfl | h1 | h2
    · exact sendColProj_of_32 _ (hc.1.x25519_agreement_length _ _)
    · rcases ((safeTerm_dh_pack cfg x).mp hs).2 with ⟨hsk_ba, s, hpk_eq, hspk, hs_ne⟩ | ⟨hspk, hssk⟩
      · refine ih1 (fun z hz h32 h64 => ?_) hspk hd'.1 hf'.1 y h1 hinj hnk
        rw [hpk_eq, projTerm_dhPk] at hz; simp only [hs_ne, ↓reduceIte] at hz
        dsimp only [M0] at hz; rw [gamma'_dhPk_eq, mem_node1] at hz
        rcases hz with rfl | hzs
        · exact absurd (hc'.1.x25519_public_key_length _) h32
        · apply hSub z _ h32 h64; dsimp only [M0]; rw [projTerm_dh_pack]; simp only [hsk_ba, ↓reduceIte, hpk_eq]
          change z ∈ (gamma' cfg.interp' cfg.S0 (projGhost cfg)
            (match (({ sk := s } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack).view? DY.DiffieHellman.DhPk.SubF with
              | some { sk := s' } => DY.DiffieHellman.dh cfg.tSpkA (projTerm cfg s') | none => _)).memo
          rw [DY.BytesView.view_pack]
          have hvt : cfg.tSpkA.view? DY.DiffieHellman.DhPk.SubF = none :=
            BugInjection.Proofs.Spec.Common.KeygenSpecBridge.BytesInd.tagTerm_view?_none DY.DiffieHellman.DhPk.SubF _ _ _
          simp only [DY.DiffieHellman.dh, hvt]; rw [gamma'_dh_pack_eq, mem_node2]; exact Or.inr (Or.inr hzs)
      · have hdh_eq : projTerm cfg x.pack = DY.DiffieHellman.dh (projTerm cfg x.pk) (projTerm cfg x.sk) := by
          rw [projTerm_dh_pack]; simp only [safeTerm_ne_baseA cfg hssk, ↓reduceIte]
        refine ih1 (fun z hz h32 h64 => ?_) hspk hd'.1 hf'.1 y h1 hinj hnk
        cases hvp : (projTerm cfg x.pk).view? DY.DiffieHellman.DhPk.SubF with
        | none =>
          apply hSub z _ h32 h64; dsimp only [M0]; rw [hdh_eq]; simp only [DY.DiffieHellman.dh, hvp]
          rw [gamma'_dh_pack_eq, mem_node2]; exact Or.inr (Or.inl hz)
        | some sp =>
          have hpk0 := DY.Bytes.pack_view? DY.DiffieHellman.DhPk.SubF (projTerm cfg x.pk); rw [hvp] at hpk0
          by_cases hle' : projTerm cfg x.sk ≤ sp.sk
          · apply hSub z _ h32 h64; dsimp only [M0]; rw [hdh_eq]; simp only [DY.DiffieHellman.dh, hvp, hle', ↓reduceIte]
            rw [gamma'_dh_pack_eq, mem_node2]; cases sp with | mk spsk =>
            dsimp only at hpk0 ⊢
            exact Or.inr (Or.inl (by change z ∈ M0 (DY.BytesView.pack ({ sk := spsk } : DY.DiffieHellman.DhPk.SubF DY.Bytes)); rw [hpk0]; exact hz))
          · rw [← hpk0] at hz; dsimp only [M0] at hz
            change z ∈ (gamma' cfg.interp' cfg.S0 (projGhost cfg) (DY.DiffieHellman.dhPk sp.sk)).memo at hz
            rw [gamma'_dhPk_eq, mem_node1] at hz
            rcases hz with rfl | hzsp
            · exact absurd (hc'.1.x25519_public_key_length _) h32
            · apply hSub z _ h32 h64; dsimp only [M0]; rw [hdh_eq]; simp only [DY.DiffieHellman.dh, hvp, hle', ↓reduceIte]
              rw [gamma'_dh_pack_eq, mem_node2]; exact Or.inr (Or.inr hzsp)
    · rcases ((safeTerm_dh_pack cfg x).mp hs).2 with ⟨hsk_ba, _⟩ | ⟨_, hssk⟩
      · rw [hsk_ba] at h2; exact randTerm_mp_of_len (Or.inl hrl.2.2.2.2.2.2.1) y h2 hinj hnk
      · have hdh_eq : projTerm cfg x.pack = DY.DiffieHellman.dh (projTerm cfg x.pk) (projTerm cfg x.sk) := by
          rw [projTerm_dh_pack]; simp only [safeTerm_ne_baseA cfg hssk, ↓reduceIte]
        refine ih2 (fun z hz h32 h64 => hSub z ?_ h32 h64) hssk hd'.2 hf'.2 y h2 hinj hnk
        dsimp only [M0]; rw [hdh_eq]
        cases hvp : (projTerm cfg x.pk).view? DY.DiffieHellman.DhPk.SubF with
        | none => simp only [DY.DiffieHellman.dh, hvp]; rw [gamma'_dh_pack_eq, mem_node2]; exact Or.inr (Or.inr hz)
        | some sp =>
          by_cases hle' : projTerm cfg x.sk ≤ sp.sk
          · simp only [DY.DiffieHellman.dh, hvp, hle', ↓reduceIte]; rw [gamma'_dh_pack_eq, mem_node2]; exact Or.inr (Or.inr hz)
          · simp only [DY.DiffieHellman.dh, hvp, hle', ↓reduceIte]; rw [gamma'_dh_pack_eq, mem_node2]
            refine Or.inr (Or.inl ?_)
            change z ∈ (gamma' cfg.interp' cfg.S0 (projGhost cfg) (DY.DiffieHellman.dhPk (projTerm cfg x.sk))).memo
            rw [gamma'_dhPk_eq, mem_node1]; exact Or.inr hz
  · intro x ih1 ih2 hSub hs hd hf
    have hs' := (safeTerm_kdf cfg x.salt x.ikm).mp hs
    have hd' : termDepth x.salt ≤ cfg.M ∧ termDepth x.ikm ≤ cfg.M := by
      change termDepth (DY.KdfExtract.kdfExtract x.salt x.ikm) ≤ cfg.M at hd; rw [termDepth_kdf] at hd; omega
    have hf' := (fillAllowed_kdf cfg _ x.salt x.ikm).mp hf
    have hSubC : ∀ z, (z ∈ M0 (projTerm cfg x.salt) ∨ z ∈ M0 (projTerm cfg x.ikm)) →
        z.2.2.length ≠ 32 → z.2.2.length ≠ 64 → z ∈ Pre := fun z hz h32 h64 => hSub z (by
      change z ∈ M0 (projTerm cfg (DY.KdfExtract.kdfExtract x.salt x.ikm))
      rw [projTerm_kdf]; dsimp only [M0]; rw [gamma'_kdf_eq, mem_node2]; exact Or.inr hz) h32 h64
    exact memoInv_kdfExtract sendColProj_of_32
      (ih1 (fun z hz => hSubC z (Or.inl hz)) hs'.1 hd'.1 hf'.1)
      (ih2 (fun z hz => hSubC z (Or.inr hz)) hs'.2 hd'.2 hf'.2)
  · intro x ih1 ih2 ih3 hSub hs hd hf y hy hinj hnk
    change y ∈ (gamma' cfg.interp cfg.SN cfg.gN (DY.SymEnc.symEnc x.key x.iv x.msg)).memo at hy
    rw [gamma'_sym_eq, mem_node3] at hy
    have hs' := (safeTerm_sym cfg x.key x.iv x.msg).mp hs
    have hd' : termDepth x.key ≤ cfg.M ∧ termDepth x.iv ≤ cfg.M ∧ termDepth x.msg ≤ cfg.M := by
      change termDepth (DY.SymEnc.symEnc x.key x.iv x.msg) ≤ cfg.M at hd; rw [termDepth_sym] at hd; omega
    have hf' := (fillAllowed_sym cfg _ x.key x.iv x.msg).mp hf
    have hSubC : ∀ z, (z ∈ M0 (projTerm cfg x.key) ∨ z ∈ M0 (projTerm cfg x.iv) ∨ z ∈ M0 (projTerm cfg x.msg)) →
        z.2.2.length ≠ 32 → z.2.2.length ≠ 64 → z ∈ Pre := fun z hz h32 h64 => hSub z (by
      change z ∈ M0 (projTerm cfg (DY.SymEnc.symEnc x.key x.iv x.msg))
      rw [projTerm_sym]; dsimp only [M0]; rw [gamma'_sym_eq, mem_node3]; exact Or.inr hz) h32 h64
    rcases hy with rfl | h1 | h2 | h3
    · intro h32 h64; refine ⟨hs, hd, hFillMono _ hf, ?_⟩
      have hb : (gamma' cfg.interp' cfg.S0 (projGhost cfg)
          (DY.SymEnc.symEnc (projTerm cfg x.key) (projTerm cfg x.iv) (projTerm cfg x.msg))).bytes =
          (gamma' cfg.interp cfg.SN cfg.gN (DY.SymEnc.symEnc x.key x.iv x.msg)).bytes := by
        simpa [gamma, projTerm_sym] using gamma_projTerm cfg hHyps (DY.SymEnc.symEnc x.key x.iv x.msg) hs hd
      rw [gamma'_sym_eq, gamma'_sym_eq] at hb; simp only [node] at hb
      exact hSub _ (by
        change _ ∈ M0 (projTerm cfg (DY.SymEnc.symEnc x.key x.iv x.msg))
        rw [projTerm_sym]; dsimp only [M0]; rw [gamma'_sym_eq, mem_node3]; left; rw [hb]; rfl) h32 h64
    · exact ih1 (fun z hz => hSubC z (Or.inl hz)) hs'.1 hd'.1 hf'.1 y h1 hinj hnk
    · exact ih2 (fun z hz => hSubC z (Or.inr (Or.inl hz))) hs'.2.1 hd'.2.1 hf'.2.1 y h2 hinj hnk
    · exact ih3 (fun z hz => hSubC z (Or.inr (Or.inr hz))) hs'.2.2 hd'.2.2 hf'.2.2 y h3 hinj hnk
  · intro x ih hSub hs hd hf y hy hinj hnk
    change y ∈ (gamma' cfg.interp cfg.SN cfg.gN (DY.Trunc.trunc8 x.input)).memo at hy
    rw [gamma'_trunc_eq, mem_node1] at hy
    have hs' := (safeTerm_trunc cfg x.input).mp hs
    have hd' : termDepth x.input ≤ cfg.M := by
      change termDepth (DY.Trunc.trunc8 x.input) ≤ cfg.M at hd; rw [termDepth_trunc] at hd; omega
    have hf' := (fillAllowed_trunc cfg _ x.input).mp hf
    rcases hy with rfl | h1
    · intro h32 h64; refine ⟨hs, hd, hFillMono _ hf, ?_⟩
      have hb : (gamma' cfg.interp' cfg.S0 (projGhost cfg) (DY.Trunc.trunc8 (projTerm cfg x.input))).bytes =
          (gamma' cfg.interp cfg.SN cfg.gN (DY.Trunc.trunc8 x.input)).bytes := by
        simpa [gamma, projTerm_trunc] using gamma_projTerm cfg hHyps (DY.Trunc.trunc8 x.input) hs hd
      rw [gamma'_trunc_eq, gamma'_trunc_eq] at hb; simp only [node] at hb
      exact hSub _ (by
        change _ ∈ M0 (projTerm cfg (DY.Trunc.trunc8 x.input))
        rw [projTerm_trunc]; dsimp only [M0]; rw [gamma'_trunc_eq, mem_node1]; left; rw [hb]; rfl) h32 h64
    · exact ih (fun z hz h32 h64 => hSub z (by
        change z ∈ M0 (projTerm cfg (DY.Trunc.trunc8 x.input))
        rw [projTerm_trunc]; dsimp only [M0]; rw [gamma'_trunc_eq, mem_node1]; exact Or.inr hz) h32 h64) hs' hd' hf' y h1 hinj hnk
  · intro x ih hSub hs hd hf y hy hinj hnk
    rw [gamma'_var_eq, mem_node1] at hy
    rcases hy with rfl | h1
    · rw [assumedInjectiveKg_var] at hinj; cases hinj
    · exact ih (fun z hz h32 h64 => hSub z (by
        dsimp only [M0]; rw [projTerm_var, gamma'_var_eq, mem_node1]; exact Or.inr hz) h32 h64)
        ((safeTerm_var cfg x).mp hs) (by rw [termDepth_var] at hd; omega) ((fillAllowed_var cfg _ x).mp hf) y h1 hinj hnk
  · intro x ih hSub hs hd hf
    by_cases h16 : x.sk = randTerm 16 64
    · exact memoInv_kemPk (h16 ▸ randTerm_mp_of_len (Or.inr hrl.2.2.2.2.1))
    · by_cases ha6 : x.sk = randTerm (cfg.baseA + 6) 64
      · exact memoInv_kemPk (ha6 ▸ randTerm_mp_of_len (Or.inr hrl.2.2.2.2.2.2.2.2.1))
      · by_cases h26 : cfg.w.withOpk = true ∧ x.sk = randTerm 26 64
        · exact memoInv_kemPk (h26.2 ▸ randTerm_mp_of_len (Or.inr (hrl.2.2.2.2.2.2.2.2.2.2 h26.1).2.1))
        · by_cases hfill : isFillKemPk cfg x.sk
          · exact hFill _ (((fillAllowed_kemPk cfg _ x.sk).mp hf).1 hfill)
          · have hs' : SafeTerm cfg x.sk := by
              rcases (safeTerm_kemPk cfg x.sk).mp hs with h | h | h | h
              · exact absurd h h16
              · exact absurd h ha6
              · exact absurd h h26
              · exact h
            have hd' : termDepth x.sk ≤ cfg.M := by
              change termDepth (DY.PQKem.kemPk x.sk) ≤ cfg.M at hd; rw [termDepth_kemPk] at hd; omega
            apply memoInv_kemPk
            refine ih (fun z hz h32 h64 => hSub z ?_ h32 h64) hs' hd' ((fillAllowed_kemPk cfg _ x.sk).mp hf).2
            change z ∈ M0 (projTerm cfg (DY.PQKem.kemPk x.sk))
            rw [projTerm_kemPk]; simp only [ha6, h26, hfill, ↓reduceIte]; dsimp only [M0]; rw [gamma'_kemPk_eq, mem_op1]; exact hz
  · mp_sub_kem cfg M0 Pre hHyps hFillMono projTerm_kemEncap gamma'_kemEncap_eq safeTerm_kemEncap termDepth_kemEncap fillAllowed_kemEncap
  · mp_sub_kem cfg M0 Pre hHyps hFillMono projTerm_kemSS gamma'_kemSS_eq safeTerm_kemSS termDepth_kemSS fillAllowed_kemSS
  · intro x ih1 ih2 hSub hs hd hf y hy hinj hnk
    by_cases hfill : isFillKemRej cfg x.sk
    · exact hFill _ (((fillAllowed_kemRej cfg _ x).mp hf).1 hfill) y hy hinj hnk
    · rw [gamma'_kemRej_eq, mem_node2] at hy
      have hs' := (safeTerm_kemRej cfg x).mp hs
      have hd' : termDepth x.sk ≤ cfg.M ∧ termDepth x.cipher ≤ cfg.M := by rw [termDepth_kemRej] at hd; omega
      have hf' := (fillAllowed_kemRej cfg _ x).mp hf
      rcases hy with rfl | h1 | h2
      · rw [assumedInjectiveKg_kemRej] at hinj; cases hinj
      · rcases hs'.1 with h16 | hssk
        · rw [h16] at h1; exact randTerm_mp_of_len (Or.inr hrl.2.2.2.2.1) y h1 hinj hnk
        · exact ih1 (fun z hz h32 h64 => hSub z (by
            dsimp only [M0]; rw [projTerm_kemRej]; simp only [hfill, ↓reduceIte]
            rw [gamma'_kemRej_eq, mem_node2]; exact Or.inr (Or.inl hz)) h32 h64) hssk hd'.1 hf'.2.1 y h1 hinj hnk
      · exact ih2 (fun z hz h32 h64 => hSub z (by
          dsimp only [M0]; rw [projTerm_kemRej]; simp only [hfill, ↓reduceIte]
          rw [gamma'_kemRej_eq, mem_node2]; exact Or.inr (Or.inr hz)) h32 h64) hs'.2 hd'.2 hf'.2.2 y h2 hinj hnk
  · intro x ih hSub hs hd hf; apply memoInv_vk
    have hd' : termDepth x.sk ≤ cfg.M := by
      change termDepth (DY.Signature.vk x.sk) ≤ cfg.M at hd; rw [termDepth_vk] at hd; omega
    refine ih (fun z hz h32 h64 => hSub z ?_ h32 h64) ((safeTerm_vk cfg x.sk).mp hs) hd' ((fillAllowed_vk cfg _ x.sk).mp hf)
    change z ∈ M0 (projTerm cfg (DY.Signature.vk x.sk))
    rw [projTerm_vk]; dsimp only [M0]; rw [gamma'_vk_eq, mem_op1]; exact hz
  · intro x ih1 ih2 ih3 hSub hs hd hf
    rcases (safeTerm_sign cfg x).mp hs with h1 | h2 | h3 | h4 | h5 | ⟨_, hsk, hnon, hmsg⟩
    · rw [h1]; exact memoInv_sign (randTerm_mp_of_len (Or.inl hrl.1)) (randTerm_mp_of_len (Or.inr hrl.2.2.2.2.2.2.2.1))
        (memoInv_encodeEC (memoInv_dhPk hc sendColProj_of_32 (randTerm_mp_of_len (Or.inl hrl.2.2.2.2.2.2.1))))
    · rw [h2]; exact memoInv_sign (randTerm_mp_of_len (Or.inl hrl.1)) (randTerm_mp_of_len (Or.inr hrl.2.2.2.2.2.2.2.2.2.1))
        (memoInv_encodeKEM (memoInv_kemPk (randTerm_mp_of_len (Or.inr hrl.2.2.2.2.2.2.2.2.1))))
    · rw [h3.2]; exact memoInv_sign (randTerm_mp_of_len (Or.inl hrl.2.1)) (randTerm_mp_of_len (Or.inr (hrl.2.2.2.2.2.2.2.2.2.2 h3.1).2.2))
        (memoInv_encodeKEM (memoInv_kemPk (randTerm_mp_of_len (Or.inr (hrl.2.2.2.2.2.2.2.2.2.2 h3.1).2.1))))
    · rw [h4]; exact memoInv_sign (randTerm_mp_of_len (Or.inl hrl.2.1)) (randTerm_mp_of_len (Or.inr hrl.2.2.2.1))
        (memoInv_encodeEC (memoInv_dhPk hc sendColProj_of_32 (randTerm_mp_of_len (Or.inl hrl.2.2.1))))
    · rw [h5]; exact memoInv_sign (randTerm_mp_of_len (Or.inl hrl.2.1)) (randTerm_mp_of_len (Or.inr hrl.2.2.2.2.2.1))
        (memoInv_encodeKEM (memoInv_kemPk (randTerm_mp_of_len (Or.inr hrl.2.2.2.2.1))))
    · by_cases hfill : isFillSign cfg x.nonce
      · exact hFill _ (((fillAllowed_sign cfg _ x).mp hf).1 hfill)
      · have hne1 : x.pack ≠ cfg.extraSigSpkA := fun heq => by
          have := congrArg DY.Signature.Sign.SubF.nonce (DY.BytesView.pack_inj.mp heq); rw [this, safeTerm_randTerm] at hnon; exact hnon.2.2.2.2.1 rfl
        have hne2 : x.pack ≠ cfg.extraSigPqA := fun heq => by
          have := congrArg DY.Signature.Sign.SubF.nonce (DY.BytesView.pack_inj.mp heq); rw [this, safeTerm_randTerm] at hnon; exact hnon.2.2.2.2.2.2.1 rfl
        have hne3 : ¬ (cfg.w.withOpk = true ∧ x.pack = ProjCfg.extraSigOtB) := by
          rintro ⟨hw, heq⟩; have := congrArg DY.Signature.Sign.SubF.nonce (DY.BytesView.pack_inj.mp heq); rw [this, safeTerm_randTerm] at hnon; exact (hnon.2.2.2.2.2.2.2 hw).2 rfl
        have hd' : termDepth x.sk ≤ cfg.M ∧ termDepth x.nonce ≤ cfg.M ∧ termDepth x.msg ≤ cfg.M := by rw [termDepth_sign] at hd; omega
        have hf' := ((fillAllowed_sign cfg _ x).mp hf).2
        have hproj : projTerm cfg x.pack = DY.Signature.sign (projTerm cfg x.sk) (projTerm cfg x.nonce) (projTerm cfg x.msg) := by
          rw [projTerm_sign]; simp only [hne1, hne2, hne3, hfill, ↓reduceIte]
        have hSubC : ∀ z, (z ∈ M0 (projTerm cfg x.sk) ∨ z ∈ M0 (projTerm cfg x.nonce) ∨ z ∈ M0 (projTerm cfg x.msg)) →
            z.2.2.length ≠ 32 → z.2.2.length ≠ 64 → z ∈ Pre := fun z hz h32 h64 => hSub z (by
          dsimp only [M0]; rw [hproj]
          change z ∈ (gamma' cfg.interp' cfg.S0 (projGhost cfg)
            ({ sk := projTerm cfg x.sk, nonce := projTerm cfg x.nonce, msg := projTerm cfg x.msg } : DY.Signature.Sign.SubF DY.Bytes).pack).memo
          rw [gamma'_sign_eq, mem_op3]; exact hz) h32 h64
        exact memoInv_sign (ih1 (fun z hz => hSubC z (Or.inl hz)) hsk hd'.1 hf'.1)
          (ih2 (fun z hz => hSubC z (Or.inr (Or.inl hz))) hnon hd'.2.1 hf'.2.1)
          (ih3 (fun z hz => hSubC z (Or.inr (Or.inr hz))) hmsg hd'.2.2 hf'.2.2)
  · mp_sub_op2 cfg M0 projTerm_spqrInit gamma'_spqrInit_eq mem_op2 safeTerm_spqrInit termDepth_spqrInit fillAllowed_spqrInit
  · mp_sub_op2 cfg M0 projTerm_spqrSendSt gamma'_spqrSendSt_eq mem_op2 safeTerm_spqrSendSt termDepth_spqrSendSt fillAllowed_spqrSendSt
  · mp_sub_op2 cfg M0 projTerm_spqrSendKey gamma'_spqrSendKey_eq mem_sk2 safeTerm_spqrSendKey termDepth_spqrSendKey fillAllowed_spqrSendKey
  · mp_sub_op2 cfg M0 projTerm_spqrSendMsg gamma'_spqrSendMsg_eq mem_op2 safeTerm_spqrSendMsg termDepth_spqrSendMsg fillAllowed_spqrSendMsg
  · mp_sub_op2 cfg M0 projTerm_spqrRecvSt gamma'_spqrRecvSt_eq mem_op2 safeTerm_spqrRecvSt termDepth_spqrRecvSt fillAllowed_spqrRecvSt
  · mp_sub_op2 cfg M0 projTerm_spqrRecvKey gamma'_spqrRecvKey_eq mem_sk2 safeTerm_spqrRecvKey termDepth_spqrRecvKey fillAllowed_spqrRecvKey
  · intro x ih1 ih2 ih3 hSub hs hd hf y hy hinj hnk
    rw [gamma'_spqrChainKey_eq, mem_sk3] at hy
    have hs' := (safeTerm_spqrChainKey cfg x).mp hs
    have hd' : termDepth x.authKey ≤ cfg.M ∧ termDepth x.params ≤ cfg.M ∧ termDepth x.idx ≤ cfg.M := by rw [termDepth_spqrChainKey] at hd; omega
    have hf' := (fillAllowed_spqrChainKey cfg _ x).mp hf
    have hSubC : ∀ z, (z ∈ M0 (projTerm cfg x.authKey) ∨ z ∈ M0 (projTerm cfg x.params) ∨ z ∈ M0 (projTerm cfg x.idx)) →
        z.2.2.length ≠ 32 → z.2.2.length ≠ 64 → z ∈ Pre := fun z hz h32 h64 => hSub z (by
      dsimp only [M0]; rw [projTerm_spqrChainKey, gamma'_spqrChainKey_eq, mem_sk3]; exact hz) h32 h64
    rcases hy with h1 | h2 | h3
    · exact ih1 (fun z hz => hSubC z (Or.inl hz)) hs'.1 hd'.1 hf'.1 y h1 hinj hnk
    · exact ih2 (fun z hz => hSubC z (Or.inr (Or.inl hz))) hs'.2.1 hd'.2.1 hf'.2.1 y h2 hinj hnk
    · exact ih3 (fun z hz => hSubC z (Or.inr (Or.inr hz))) hs'.2.2 hd'.2.2 hf'.2.2 y h3 hinj hnk
  · intro x ih1 ih2 ih3 hSub hs hd hf y hy hinj hnk
    rw [gamma'_trWire_eq, mem_node3] at hy
    have hs' := (safeTerm_trWire cfg x).mp hs
    have hd' : termDepth x.senderRatchetKey ≤ cfg.M ∧ termDepth x.ciphertext ≤ cfg.M ∧ termDepth x.pqRatchet ≤ cfg.M := by
      rw [termDepth_trWire] at hd; omega
    have hf' := (fillAllowed_trWire cfg _ x).mp hf
    have hSubC : ∀ z, (z ∈ M0 (projTerm cfg x.senderRatchetKey) ∨ z ∈ M0 (projTerm cfg x.ciphertext) ∨ z ∈ M0 (projTerm cfg x.pqRatchet)) →
        z.2.2.length ≠ 32 → z.2.2.length ≠ 64 → z ∈ Pre := fun z hz h32 h64 => hSub z (by
      dsimp only [M0]; rw [projTerm_trWire, gamma'_trWire_eq, mem_node3]; exact Or.inr hz) h32 h64
    rcases hy with rfl | h1 | h2 | h3
    · rw [assumedInjectiveKg_trWire] at hinj; cases hinj
    · exact ih1 (fun z hz => hSubC z (Or.inl hz)) hs'.1 hd'.1 hf'.1 y h1 hinj hnk
    · exact ih2 (fun z hz => hSubC z (Or.inr (Or.inl hz))) hs'.2.1 hd'.2.1 hf'.2.1 y h2 hinj hnk
    · exact ih3 (fun z hz => hSubC z (Or.inr (Or.inr hz))) hs'.2.2 hd'.2.2 hf'.2.2 y h3 hinj hnk

/-! ## 5. `BSI` (`BaseAndSkippedInv`) Along `MatchesEventsAtKeygen` -/

section BaseInv

variable {cfg : ProjCfg} {r0 : ProtocolSetup} {trN tr0 : ExecTrace} {vis0 : List VisEntry}

private theorem trStateFields_projTRState (cfg : ProjCfg) (st : TRState) :
    trStateFields (projTRState cfg st) = (trStateFields st).map (projTerm cfg) := by
  simp only [trStateFields, projTRState, TermProjAlg.projDRState, List.map_append,
    List.map_cons, List.map_nil, List.flatMap_map, List.map_flatMap, TermProjAlg.projRecvChain]

private theorem trStateFields_safe_and_depth {st : TRState}
    (hs : TRStateSafe cfg trN tr0 st) (hd : maxDepthTRState st ≤ cfg.M)
    {f : DY.Bytes} (hf : f ∈ trStateFields st) :
    SafeTerm cfg f ∧ termDepth f ≤ cfg.M ∧ FillAllowed cfg (·.AttackerKnows trN) f := by
  have hds := trState_field_depths hd
  rcases List.mem_append.mp hf with hbase | hrecv
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hbase
    rcases hbase with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨hs.1.1, hds.1, hs.1.2.2.1⟩
    · exact ⟨hs.2.1.1, hds.2.1, hs.2.1.2.2.1⟩
    · exact ⟨hs.2.2.1.1, hds.2.2.1, hs.2.2.1.2.2.1⟩
    · exact ⟨hs.2.2.2.1.1, hds.2.2.2.1, hs.2.2.2.1.2.2.1⟩
    · exact ⟨hs.2.2.2.2.1.1, hds.2.2.2.2.1, hs.2.2.2.2.1.2.2.1⟩
    · exact ⟨hs.2.2.2.2.2.1.1, hds.2.2.2.2.2.1, hs.2.2.2.2.2.1.2.2.1⟩
    · exact ⟨hs.2.2.2.2.2.2.1.1, hds.2.2.2.2.2.2.1, hs.2.2.2.2.2.2.1.2.2.1⟩
  · obtain ⟨c, hc, hcf⟩ := List.mem_flatMap.mp hrecv
    have hcs := hs.2.2.2.2.2.2.2 c hc; have hcd := hds.2.2.2.2.2.2.2 c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hcf
    rcases hcf with rfl | rfl
    · exact ⟨hcs.1.1, hcd.1, hcs.1.2.2.1⟩
    · exact ⟨hcs.2.1, hcd.2, hcs.2.2.2.1⟩

private theorem stored_trState_in_prefixTerms {tr_k tr0_k : ExecTrace}
    (hNe0 : r0.alice ≠ r0.bob) (hsetup0 : setupTrace r0 ≤ tr0)
    (hr_k : TraceRel cfg tr_k tr0_k) (hle0 : tr0_k ≤ tr0)
    {i : Nat} {ls : DY.PersistentLocalState.LocalState TRState}
    (hget : tr_k.getLocalStateAt TRState i = some ls) :
    DY.Comparse.serialize ({ ls with state := projTRState cfg ls.state } :
      DY.PersistentLocalState.LocalState TRState) ∈ prefixTerms r0 tr0 vis0 := by
  have hget0 : tr0.getLocalStateAt TRState i = some { ls with state := projTRState cfg ls.state } :=
    getLocalStateAt_le hle0 (by rw [hr_k.trSt_eq i, hget]; rfl)
  have hi_lt := getLocalStateAt_lt_len hget0
  have hi_ge : (setupTrace r0).length ≤ i := by
    by_contra hlt
    have hnone : ((setupTrace r0).at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState TRState))) = none := by
      rw [setupTrace_eq_explicit r0 hNe0]
      cases r0.withOpk
      · exact at?_setupTr4_none (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) _ _ i
      · exact at?_setupTr5_none (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl) _ _ i
    unfold DY.ExecTrace.getLocalStateAt at hget0
    have hlt' := Nat.lt_of_not_le hlt
    have heq : (tr0.at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState TRState))) =
        ((setupTrace r0).at? i : Option (DY.PersistentGlobalState.State.ExecEntryT
          (DY.PersistentLocalState.LocalState TRState))) := by
      simp only [DY.Trace.at?, hlt', hi_lt, ↓reduceDIte, DY.Trace.at_le _ _ i hlt' hsetup0]
    rw [heq, hnone] at hget0; cases hget0
  have hmem_st : { ls with state := projTRState cfg ls.state } ∈ storedStates r0 tr0 :=
    List.mem_filterMap.mpr ⟨i, by unfold newIndices; rw [List.mem_range']; exact ⟨i - (setupTrace r0).length, by omega, by omega⟩, hget0⟩
  unfold prefixTerms principalTerms
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨_, hmem_st, rfl⟩)))

private theorem stored_trState_fields_mp {tr_k tr0_k : ExecTrace}
    (hc : ExternContractsHoldKeygen cfg.interp) (hHyps : ProjHyps cfg)
    (hNe0 : r0.alice ≠ r0.bob) (hsetup0 : setupTrace r0 ≤ tr0)
    (hr_k : TraceRel cfg tr_k tr0_k) (hleN : tr_k ≤ trN) (hle0 : tr0_k ≤ tr0)
    (hDepth : TraceDepthLe cfg.M trN)
    (hBase : ∀ b, tr_k.BaseAttackerKnows b → MP cfg r0 trN tr0 vis0 b)
    {i : Nat} {ls : DY.PersistentLocalState.LocalState TRState}
    (hget : tr_k.getLocalStateAt TRState i = some ls)
    {f : DY.Bytes} (hf : f ∈ trStateFields ls.state) : MP cfg r0 trN tr0 vis0 f := by
  obtain ⟨hsf, hdf, hff⟩ :=
    trStateFields_safe_and_depth (hr_k.trSt_safe i ls hget) (hDepth.2.1 i ls (getLocalStateAt_le hleN hget)) hf
  refine memoProjects_of_projMemo hc hHyps hleN (fun _ hu => memoInv_attackerKnows hleN hBase hu) f ?_ hsf hdf hff
  intro y hy _ _
  refine List.mem_flatMap.mpr ⟨_, stored_trState_in_prefixTerms (vis0 := vis0) hNe0 hsetup0 hr_k hle0 hget,
    serialize_localTR_field_memo_sub cfg.interp' cfg.S0 (projGhost cfg) { ls with state := projTRState cfg ls.state } ?_ y hy⟩
  rw [trStateFields_projTRState]; exact List.mem_map.mpr ⟨f, hf, rfl⟩

private theorem pqSt_sk_mp {tr_k tr0_k : ExecTrace} (hHyps : ProjHyps cfg)
    (hr_k : TraceRel cfg tr_k tr0_k) {idx : Nat} {ls : DY.PersistentLocalState.LocalState PQXDHState}
    (hget : tr_k.getLocalStateAt PQXDHState idx = some ls) : MP cfg r0 trN tr0 vis0 ls.state.sk := by
  have hrl := projHyps_setup_rand_lens hHyps
  rcases hr_k.pqSt_trN idx ls hget with
    ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨hw, _, rfl⟩ | ⟨hw, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact randTerm_mp_of_len (Or.inl hrl.1)
  · exact randTerm_mp_of_len (Or.inl hrl.2.1)
  · exact randTerm_mp_of_len (Or.inl hrl.2.2.1)
  · exact randTerm_mp_of_len (Or.inr hrl.2.2.2.2.1)
  · exact randTerm_mp_of_len (Or.inl (hrl.2.2.2.2.2.2.2.2.2.2 hw).1)
  · exact randTerm_mp_of_len (Or.inr (hrl.2.2.2.2.2.2.2.2.2.2 hw).2.1)
  · exact randTerm_mp_of_len (Or.inl hrl.2.2.2.2.2.2.1)
  · exact randTerm_mp_of_len (Or.inr hrl.2.2.2.2.2.2.2.2.1)

private theorem mp_of_net {tr_k : ExecTrace} (hleN : tr_k ≤ trN)
    (hBase : ∀ b, tr_k.BaseAttackerKnows b → MP cfg r0 trN tr0 vis0 b)
    {idx : Nat} {m : DY.Bytes} (hnet : tr_k.getMessageSentAt idx = some m) :
    MP cfg r0 trN tr0 vis0 m :=
  memoInv_attackerKnows hleN hBase (DY.Trace.MessageSentAt_implies_AttackerKnows tr_k m idx
    ((DY.Trace.MessageSentAt_eq_getMessageSentAt m idx tr_k).mpr hnet))

private theorem bsi_nonTrEv {E : Type} [ExecTraceTypes.Has E] {tr : ExecTrace} (e : E)
    (h : BSI cfg r0 trN tr0 vis0 tr)
    (hBase : ∀ b, (tr.append e).BaseAttackerKnows b → MP cfg r0 trN tr0 vis0 b)
    (hp : (DY.TraceEntryHas.proj (DY.TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (DY.ProtocolEvent.ExecEntryT TREvent)) = none := by rfl) :
    BSI cfg r0 trN tr0 vis0 (tr.append e) :=
  ⟨hBase, fun i s pk cnt seed rIdx srcIdx hev => by
    rw [getEventAt_append_other tr e hp i] at hev; exact h.2 i s pk cnt seed rIdx srcIdx hev⟩

private theorem bsi_net {tr : ExecTrace} {m : DY.Bytes}
    (h : BSI cfg r0 trN tr0 vis0 tr) (hm : MP cfg r0 trN tr0 vis0 m) :
    BSI cfg r0 trN tr0 vis0 (tr.append (NetE m)) :=
  bsi_nonTrEv (NetE m) h (fun b hb => ((baseAttackerKnows_append_net tr m b).mp hb).elim (· ▸ hm) (h.1 b))

private theorem bsi_rnd {tr : ExecTrace} (sz : Nat) (h : BSI cfg r0 trN tr0 vis0 tr) :
    BSI cfg r0 trN tr0 vis0 (tr.append (RndE sz)) :=
  bsi_nonTrEv (RndE sz) h (fun b hb => h.1 b ((baseAttackerKnows_append_rnd tr sz b).mp hb))

private theorem bsi_ev {tr : ExecTrace} (ev : PQXDHEvent) (h : BSI cfg r0 trN tr0 vis0 tr) :
    BSI cfg r0 trN tr0 vis0 (tr.append (EvE ev)) :=
  bsi_nonTrEv (EvE ev) h (fun b hb => h.1 b ((baseAttackerKnows_append_ev tr ev b).mp hb))

private theorem bsi_cEv {tr : ExecTrace} (ev : ComposedEvent) (h : BSI cfg r0 trN tr0 vis0 tr) :
    BSI cfg r0 trN tr0 vis0 (tr.append (CEvE ev)) :=
  bsi_nonTrEv (CEvE ev) h (fun b hb => h.1 b ((baseAttackerKnows_append_cEv tr ev b).mp hb))

private theorem bsi_trSt {tr : ExecTrace} (me : Participant) (st : TRState)
    (h : BSI cfg r0 trN tr0 vis0 tr) :
    BSI cfg r0 trN tr0 vis0 (tr.append (TRStE me st)) :=
  bsi_nonTrEv (TRStE me st) h (fun b hb => h.1 b ((baseAttackerKnows_append_trSt tr me st b).mp hb))

private theorem bsi_trEv {tr : ExecTrace} {ev : TREvent} (h : BSI cfg r0 trN tr0 vis0 tr)
    (hev_ok : ∀ s pk n seed rIdx srcIdx, ev = .SkippedKeyStored s pk n seed rIdx srcIdx →
      MP cfg r0 trN tr0 vis0 seed := by intro _ _ _ _ _ _ hc; cases hc) :
    BSI cfg r0 trN tr0 vis0 (tr.append (TREvE ev)) := by
  refine ⟨fun b hb => h.1 b ((baseAttackerKnows_append_trEv tr ev b).mp hb), fun i s pk cnt seed rIdx srcIdx hev => ?_⟩
  rw [DY.Trace.getEventAt_eq_1] at hev
  cases hat : ((tr.append (TREvE ev)).at? i : Option (DY.ProtocolEvent.ExecEntryT TREvent)) with
  | none => rw [hat] at hev; cases hev
  | some x =>
    rw [hat] at hev
    rcases at?_append_cases hat with ⟨_, htr⟩ | ⟨_, hproj⟩
    · exact h.2 i s pk cnt seed rIdx srcIdx (by rw [DY.Trace.getEventAt_eq_1, htr]; exact hev)
    · rcases x with ⟨ev'⟩
      have hev' : ev = ev' := congrArg DY.ProtocolEvent.ExecEntryT.ev
        (Option.some.inj (hproj : (some (TREvE ev) : Option (DY.ProtocolEvent.ExecEntryT TREvent)) = some ⟨ev'⟩))
      subst hev'; exact hev_ok s pk cnt seed rIdx srcIdx (Option.some.inj hev)

private theorem bsi_setup (hc : ExternContractsHoldKeygen cfg.interp) (hHyps : ProjHyps cfg) :
    BSI cfg r0 trN tr0 vis0 (setupTraceN cfg.ks) := by
  have hrl := projHyps_setup_rand_lens hHyps
  have h0 : MP cfg r0 trN tr0 vis0 (randTerm 0 32) := randTerm_mp_of_len (Or.inl hrl.1)
  have h5 : MP cfg r0 trN tr0 vis0 (randTerm 5 32) := randTerm_mp_of_len (Or.inl hrl.2.1)
  have h10 : MP cfg r0 trN tr0 vis0 (randTerm 10 32) := randTerm_mp_of_len (Or.inl hrl.2.2.1)
  have h11 : MP cfg r0 trN tr0 vis0 (randTerm 11 64) := randTerm_mp_of_len (Or.inr hrl.2.2.2.1)
  have h16 : MP cfg r0 trN tr0 vis0 (randTerm 16 64) := randTerm_mp_of_len (Or.inr hrl.2.2.2.2.1)
  have h17 : MP cfg r0 trN tr0 vis0 (randTerm 17 64) := randTerm_mp_of_len (Or.inr hrl.2.2.2.2.2.1)
  have hA : MP cfg r0 trN tr0 vis0 (randTerm cfg.baseA 32) := randTerm_mp_of_len (Or.inl hrl.2.2.2.2.2.2.1)
  have hA1 : MP cfg r0 trN tr0 vis0 (randTerm (cfg.baseA + 1) 64) := randTerm_mp_of_len (Or.inr hrl.2.2.2.2.2.2.2.1)
  have hA6 : MP cfg r0 trN tr0 vis0 (randTerm (cfg.baseA + 6) 64) := randTerm_mp_of_len (Or.inr hrl.2.2.2.2.2.2.2.2.1)
  have hA7 : MP cfg r0 trN tr0 vis0 (randTerm (cfg.baseA + 7) 64) := randTerm_mp_of_len (Or.inr hrl.2.2.2.2.2.2.2.2.2.1)
  have hmp4 : ∀ m, (setupTr4 cfg.ks.alice cfg.ks.bob).BaseAttackerKnows m → MP cfg r0 trN tr0 vis0 m := fun m hm => by
    rcases (baseAttackerKnows_setupTr4 _ _ m).mp hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact memoInv_dhPk hc sendColProj_of_32 h0
    · exact memoInv_vk h0
    · exact memoInv_dhPk hc sendColProj_of_32 h5
    · exact memoInv_vk h5
    · exact memoInv_dhPk hc sendColProj_of_32 h10
    · exact memoInv_sign h5 h11 (memoInv_encodeEC (memoInv_dhPk hc sendColProj_of_32 h10))
    · exact memoInv_kemPk h16
    · exact memoInv_sign h5 h17 (memoInv_encodeKEM (memoInv_kemPk h16))
  have hspk_of : ∀ {tr : ExecTrace} {p ik m}, (∀ x, tr.BaseAttackerKnows x → MP cfg r0 trN tr0 vis0 x) →
      MP cfg r0 trN tr0 vis0 ik → MP cfg r0 trN tr0 vis0 (randTerm tr.length 32) →
      MP cfg r0 trN tr0 vis0 (randTerm (tr.length + 1) 64) →
      (appendGenSpk tr p ik).BaseAttackerKnows m → MP cfg r0 trN tr0 vis0 m := fun htr hik hs0 hs1 hm => by
    rcases (baseAttackerKnows_appendGenSpk _ _ _ _).mp hm with rfl | rfl | h
    · exact memoInv_dhPk hc sendColProj_of_32 hs0
    · exact memoInv_sign hik hs1 (memoInv_encodeEC (memoInv_dhPk hc sendColProj_of_32 hs0))
    · exact htr _ h
  have hpq_of : ∀ {tr : ExecTrace} {p ik m}, (∀ x, tr.BaseAttackerKnows x → MP cfg r0 trN tr0 vis0 x) →
      MP cfg r0 trN tr0 vis0 ik → MP cfg r0 trN tr0 vis0 (randTerm tr.length 64) →
      MP cfg r0 trN tr0 vis0 (randTerm (tr.length + 1) 64) →
      (appendGenPq tr p ik).BaseAttackerKnows m → MP cfg r0 trN tr0 vis0 m := fun htr hik hs0 hs1 hm => by
    rcases (baseAttackerKnows_appendGenPq _ _ _ _).mp hm with rfl | rfl | h
    · exact memoInv_kemPk hs0
    · exact memoInv_sign hik hs1 (memoInv_encodeKEM (memoInv_kemPk hs0))
    · exact htr _ h
  refine ⟨fun b hb => ?_, fun i _ _ _ _ _ _ hev => ?_⟩
  · rw [setupTraceN_eq_explicit cfg.ks hHyps.hNe hHyps.hnA hHyps.hnB] at hb; unfold setupTraceNExplicit at hb
    cases hw : cfg.w.withOpk <;> simp only [hw, Bool.false_eq_true, ↓reduceIte] at hb
    · have hba : cfg.baseA = 22 := by simp [ProjCfg.baseA, hw]
      have hl4 := setupTr4_length cfg.ks.alice cfg.ks.bob
      have hl1 : (appendGenSpk (setupTr4 cfg.ks.alice cfg.ks.bob) cfg.ks.alice (randTerm 0 32)).length = 28 := by
        rw [appendGenSpk_len, hl4]
      exact hpq_of (fun _ hx => hspk_of hmp4 h0 (by rw [hl4, ← hba]; exact hA) (by rw [hl4, ← hba]; exact hA1) hx)
        h0 (by rw [hl1, show (28 : Nat) = cfg.baseA + 6 by omega]; exact hA6)
        (by rw [hl1, show (28 + 1 : Nat) = cfg.baseA + 7 by omega]; exact hA7) hb
    · have hba : cfg.baseA = 32 := by simp [ProjCfg.baseA, hw]
      have ⟨h22, h26, h27⟩ := hrl.2.2.2.2.2.2.2.2.2.2 hw
      have hl5 := setupTr5_length cfg.ks.alice cfg.ks.bob
      have hl_ot : (appendGenPq (setupTr5 cfg.ks.alice cfg.ks.bob) cfg.ks.bob (randTerm 5 32)).length = 32 := by
        rw [appendGenPq_len, hl5]
      have hl_as : (appendGenSpk (appendGenPq (setupTr5 cfg.ks.alice cfg.ks.bob) cfg.ks.bob (randTerm 5 32))
          cfg.ks.alice (randTerm 0 32)).length = 38 := by rw [appendGenSpk_len, hl_ot]
      have hmp5 : ∀ m, (setupTr5 cfg.ks.alice cfg.ks.bob).BaseAttackerKnows m → MP cfg r0 trN tr0 vis0 m :=
        fun m hm => ((baseAttackerKnows_setupTr5 _ _ m).mp hm).elim (hmp4 m)
          (fun he => he ▸ memoInv_dhPk hc sendColProj_of_32 (randTerm_mp_of_len (Or.inl h22)))
      exact hpq_of (fun _ hx => hspk_of (fun _ hx2 => hpq_of hmp5 h5
        (by rw [hl5]; exact randTerm_mp_of_len (Or.inr h26))
        (by rw [hl5]; exact randTerm_mp_of_len (Or.inr h27)) hx2)
        h0 (by rw [hl_ot]; rw [hba] at hA; exact hA) (by rw [hl_ot]; rw [hba] at hA1; exact hA1) hx)
        h0 (by rw [hl_as, show (38 : Nat) = cfg.baseA + 6 by omega]; exact hA6)
        (by rw [hl_as, show (38 + 1 : Nat) = cfg.baseA + 7 by omega]; exact hA7) hb
  · rw [setupTraceN_eq_explicit cfg.ks hHyps.hNe hHyps.hnA hHyps.hnB, getEventAt_eq_map,
      at?_setupTraceNExplicit_none (fun _ => rfl) (fun _ => rfl) (fun _ => rfl) (fun _ _ => rfl)] at hev
    cases hev

local macro "sr_step" h:ident htr:ident lem:term:max : tactic =>
  `(tactic| (obtain ⟨_, h1_, $h:ident, htr_⟩ := run_bind_some $h:ident
             rw [($lem h1_).2] at $h:ident htr_; have $htr:ident := ($htr:ident).trans htr_))

local macro "sr_step_eq" h:ident htr:ident eqterm:term:max : tactic =>
  `(tactic| (obtain ⟨_, _, $h:ident, htr_⟩ := run_bind_some $h:ident
             rw [($eqterm).2] at $h:ident htr_; have $htr:ident := ($htr:ident).trans htr_))

private theorem bsi_logSkippedKeys (s : SessionInfo) (pk : DY.Bytes) (rIdx srcIdx : Nat) :
    ∀ (k : Nat) (ck : DY.Bytes) (n : UInt32) (tr : ExecTrace),
      BSI cfg r0 trN tr0 vis0 tr → MP cfg r0 trN tr0 vis0 ck →
      BSI cfg r0 trN tr0 vis0 ((logSkippedKeys s pk rIdx srcIdx ck n k).run tr).2.val
  | 0, _, _, _, hinv, _ => by simp only [logSkippedKeys, DY.Traceful.run_pure]; exact hinv
  | k + 1, ck, n, tr, hinv, hck => by
    have ⟨h1, h2⟩ := run_logEvent_eq (TREvent.SkippedKeyStored s pk n (kdfCk ck).2 rIdx srcIdx) tr
    simp only [logSkippedKeys]; rw [run_bind_tr_eq h1 h2]
    exact bsi_logSkippedKeys s pk rIdx srcIdx k (kdfCk ck).1 (n + 1) _
      (bsi_trEv hinv (fun _ _ _ seed _ _ heq => by
        injection heq with _ _ _ hseed _ _; subst hseed; exact (memoInv_kdfCk sendColProj_of_32 hck).2))
      (memoInv_kdfCk sendColProj_of_32 hck).1

private theorem rawMsg_fields_mp {tr_k : ExecTrace} (hleN : tr_k ≤ trN)
    (hBase : ∀ b, tr_k.BaseAttackerKnows b → MP cfg r0 trN tr0 vis0 b)
    {msgIdx : Nat} {raw : DY.Bytes} {msg : TRSignalMsg}
    (hnet : tr_k.getMessageSentAt msgIdx = some raw) (hp : parseTrSignalMsg raw = some msg) :
    MP cfg r0 trN tr0 vis0 msg.ratchetKey ∧ MP cfg r0 trN tr0 vis0 msg.pqRatchet := by
  have hk_raw : raw.AttackerKnows tr_k :=
    DY.Trace.MessageSentAt_implies_AttackerKnows tr_k raw msgIdx
      ((DY.Trace.MessageSentAt_eq_getMessageSentAt raw msgIdx tr_k).mpr hnet)
  obtain ⟨hcat, x, hwire, hrk, _, hpq⟩ := parseTrSignalMsg_subterms hp; rw [hcat] at hk_raw
  have hk_wire : msg.wire.AttackerKnows tr_k := by
    refine DY.Bytes.AttackerKnows.prove DY.Concat.splitLeft.attackerKnowledge msg.wire tr_k ?_
    rw [DY.Concat.splitLeft.attackerKnowledge_pred]
    exact ⟨DY.Concat.concat msg.wire msg.mac, msg.mac, msg.wire.length, (DY.Concat.split_concat msg.wire msg.mac).symm, hk_raw⟩
  rw [hwire] at hk_wire
  have ⟨hk_rk, _, hk_pq⟩ := DY.TrWire.attacker_knows_trWireMsg_args _ _ _ _ _ _ _ tr_k hk_wire
  rw [hrk] at hk_rk; rw [hpq] at hk_pq
  exact ⟨memoInv_attackerKnows hleN hBase hk_rk, memoInv_attackerKnows hleN hBase hk_pq⟩

private theorem bsi_decryptInMemory {tr_k : ExecTrace}
    (hc : ExternContractsHoldKeygen cfg.interp)
    {st0 : TRState} {msg : TRSignalMsg} {pqIdx : Nat} {spqrMsgIdx : UInt32} {p : PendingDecrypt}
    (hinv : BSI cfg r0 trN tr0 vis0 tr_k)
    (hst0_rk : MP cfg r0 trN tr0 vis0 st0.rk) (hst0_dhs : MP cfg r0 trN tr0 vis0 st0.dhs)
    (hst0_spqr : MP cfg r0 trN tr0 vis0 st0.spqr)
    (hst0_recv : ∀ c ∈ st0.recv, MP cfg r0 trN tr0 vis0 c.chainKey)
    (hmsg_rk : MP cfg r0 trN tr0 vis0 msg.ratchetKey) (hmsg_pq : MP cfg r0 trN tr0 vis0 msg.pqRatchet)
    (hrun : ((decryptInMemory st0 msg pqIdx spqrMsgIdx).run tr_k).1 = some p) :
    BSI cfg r0 trN tr0 vis0 ((decryptInMemory st0 msg pqIdx spqrMsgIdx).run tr_k).2.val ∧
    MP cfg r0 trN tr0 vis0 p.c.chainKey := by
  unfold decryptInMemory at hrun ⊢
  obtain ⟨⟨st, c, ratcheted⟩, h1, h2, htr1⟩ := run_bind_some hrun
  have hens : BSI cfg r0 trN tr0 vis0 ((ensureReceiverChain st0 msg.ratchetKey).run tr_k).2.val ∧
      st.spqr = st0.spqr ∧ MP cfg r0 trN tr0 vis0 c.chainKey := by
    unfold ensureReceiverChain at h1 ⊢
    cases hfind : findRecvChain st0.recv msg.ratchetKey with
    | some c0 =>
      rw [hfind] at h1; dsimp only at h1 ⊢; rw [DY.Traceful.run_pure] at h1 ⊢; injection h1 with heq
      have hst : st = st0 := (congrArg Prod.fst heq).symm; have hc' : c = c0 := (congrArg (fun x => x.2.1) heq).symm
      subst hst; subst hc'; exact ⟨hinv, rfl, hst0_recv c (List.mem_of_find?_eq_some hfind)⟩
    | none =>
      rw [hfind] at h1; dsimp only at h1 ⊢; obtain ⟨⟨st', c'⟩, hd1, hd2, htrd⟩ := run_bind_some h1
      rw [DY.Traceful.run_pure] at hd2 htrd; injection hd2 with heq
      have hst : st = st' := (congrArg Prod.fst heq).symm; have hc' : c = c' := (congrArg (fun x => x.2.1) heq).symm
      subst hst; subst hc'; unfold dhRatchetStep at hd1 htrd
      cases hrhs : recvHalfStep st0.toDRState msg.ratchetKey with
      | none => rw [hrhs, DY.Traceful.run_failure] at hd1; cases hd1
      | some rc =>
        rw [hrhs] at hd1 htrd; obtain ⟨dhs', hr1, hr2, htrr⟩ := run_bind_some hd1
        have ⟨hg1, hg2⟩ := run_genRand_eq 32 tr_k; rw [hg1] at hr1; injection hr1 with hdhs_eq; subst hdhs_eq
        rw [hg2, DY.Traceful.run_pure] at hr2 htrr; injection hr2 with hpair
        have hst_spqr : st.spqr = st0.spqr := (congrArg (fun x => x.1.spqr) hpair).symm
        have hc_def : c = rc.2 := (congrArg Prod.snd hpair).symm
        have htr_eq : ((do let __x ← dhRatchetStep st0 msg.ratchetKey; pure (__x.1, __x.2, true)).run tr_k).2.val =
            tr_k.append (RndE 32) := by unfold dhRatchetStep; rw [hrhs]; exact htrd.trans htrr
        rw [htr_eq]; unfold recvHalfStep at hrhs; split at hrhs; cases hrhs
        injection hrhs with hrc_eq; rw [← hrc_eq] at hc_def; dsimp only at hc_def
        exact ⟨bsi_rnd 32 hinv, hst_spqr, hc_def ▸ (memoInv_createChain hc sendColProj_of_32 hst0_rk hmsg_rk hst0_dhs).2⟩
  set tr1 := ((ensureReceiverChain st0 msg.ratchetKey).run tr_k).2.val
  dsimp only at h2 htr1
  cases hcon : consumeMessageKey c msg.counter with
  | none => rw [hcon, DY.Traceful.run_failure] at h2; cases h2
  | some sc =>
    rw [hcon] at h2 htr1
    cases hsp : DY.Spqr.spqrRecv st.spqr msg.pqRatchet spqrMsgIdx with
    | none => rw [hsp, DY.Traceful.run_failure] at h2; cases h2
    | some sk =>
      rw [hsp] at h2 htr1; sr_step_eq h2 htr1 (run_sendMessage_eq sk.2 tr1); sr_step h2 htr1 run_receiveMessage_some
      obtain ⟨pt, h7, h8, htr4⟩ := run_bind_some h2
      rw [run_verifyMacAndDecrypt_tr h7, DY.Traceful.run_pure] at h8 htr4
      injection h8 with hp_eq; subst hp_eq; rw [htr1, htr4]
      exact ⟨bsi_net hens.1 (memoInv_spqrRecvKey hsp (hens.2.1 ▸ hst0_spqr) hmsg_pq), hens.2.2⟩

private theorem bsi_pendingLogRatchet {tr : ExecTrace} (p : PendingDecrypt) (me : Participant)
    (h : BSI cfg r0 trN tr0 vis0 tr) : BSI cfg r0 trN tr0 vis0 ((p.logRatchet me).run tr).2.val := by
  unfold PendingDecrypt.logRatchet; split
  · have ⟨h1, h2⟩ := run_logEvent_eq (TREvent.DHRatchet me p.st.peer p.msg.ratchetKey (DY.DiffieHellman.dhPk p.st.dhs)) tr
    rw [run_bind_tr_eq h1 h2, (run_logEvent_eq _ _).2]; exact bsi_trEv (bsi_trEv h)
  · rw [DY.Traceful.run_pure]; exact h

private theorem bsi_pendingCommit {tr : ExecTrace} (p : PendingDecrypt) (me : Participant)
    (parentIdx : Option Nat) (h : BSI cfg r0 trN tr0 vis0 tr) (hck : MP cfg r0 trN tr0 vis0 p.c.chainKey) :
    BSI cfg r0 trN tr0 vis0 ((p.commit me parentIdx).run tr).2.val := by
  have htail : ∀ (lin : Nat) (tr' : ExecTrace), BSI cfg r0 trN tr0 vis0 tr' →
      BSI cfg r0 trN tr0 vis0 ((do
        logSkippedKeys (p.st.sessionInfo me) p.msg.ratchetKey p.c.rIdx lin p.c.chainKey p.c.index (p.msg.counter.toNat - p.c.index.toNat)
        DY.ProtocolEvent.logEvent (TREvent.Received me p.st.peer p.msg.ratchetKey p.msg.counter p.plaintext)
        logMessageKeyAndStore me (p.st.sessionInfo me) .receiver p.seed p.pqSalt p.msg.counter p.c.rIdx lin
          { p.st with recv := setRecvChain p.st.recv p.c', spqr := p.spqr' }).run tr').2.val := by
    intro lin tr' h'; rw [DY.Traceful.run_bind]
    have hlog := bsi_logSkippedKeys (p.st.sessionInfo me) p.msg.ratchetKey p.c.rIdx lin
      (p.msg.counter.toNat - p.c.index.toNat) p.c.chainKey p.c.index tr' h' hck
    cases hr1 : (logSkippedKeys (p.st.sessionInfo me) p.msg.ratchetKey p.c.rIdx lin p.c.chainKey p.c.index
        (p.msg.counter.toNat - p.c.index.toNat)).run tr' with
    | mk o1 tr1 =>
      rw [hr1] at hlog; dsimp only at hlog ⊢
      cases o1 with
      | none => exact hlog
      | some _ =>
        dsimp only; unfold logMessageKeyAndStore
        have ⟨he1, he2⟩ := run_logEvent_eq (TREvent.Received me p.st.peer p.msg.ratchetKey p.msg.counter p.plaintext) tr1.val
        rw [run_bind_tr_eq he1 he2]
        have ⟨hm1, hm2⟩ := run_logEvent_eq (TREvent.MessageKey (p.st.sessionInfo me) .receiver p.seed p.pqSalt p.msg.counter p.c.rIdx lin)
          (tr1.val.append (TREvE (TREvent.Received me p.st.peer p.msg.ratchetKey p.msg.counter p.plaintext)))
        rw [run_bind_tr_eq hm1 hm2, (run_storeLocalState_eq me _ _).2]
        exact bsi_trSt me _ (bsi_trEv (bsi_trEv hlog))
  unfold PendingDecrypt.commit
  cases parentIdx with
  | some pIdx => exact htail pIdx tr h
  | none => have ⟨ht1, ht2⟩ := run_traceLength_eq tr; rw [run_bind_tr_eq ht1 ht2]; exact htail _ tr h

private theorem bsi_aliceStart {tr_k : ExecTrace} (hc : ExternContractsHoldKeygen cfg.interp)
    {a b : Participant} {idStateIdx regIdxB : Nat} {h : BundleHandles}
    (hinv : BSI cfg r0 trN tr0 vis0 tr_k)
    (hok : (Step.aliceStart a b idStateIdx regIdxB h).ok tr_k = true)
    (hle_next : (Step.aliceStart a b idStateIdx regIdxB h).next tr_k ≤ trN)
    (hlen1 : (cfg.gN.σ tr_k.length 32).length = 32) (hlen2 : (cfg.gN.σ (tr_k.length + 1) 32).length = 32) :
    BSI cfg r0 trN tr0 vis0 ((Step.aliceStart a b idStateIdx regIdxB h).next tr_k) := by
  have hle_k := DY.Trace.le_trans _ _ _ (step_le_next _ _) hle_next
  obtain ⟨_, _, _, _, _, pqpk, _, _, _, ev1, ev2, ev3, _, hev2_ne, _, _, _, _, hpq_net, _, _, _, _, htr_final⟩ :=
    aliceStart_run_shape hok
  dsimp only [aliceAgreement] at htr_final; rw [htr_final] at hle_next ⊢
  set ek := DY.DiffieHellman.dhPk (randTerm tr_k.length 32)
  set ct := (DY.PQKem.kemEncap pqpk (randTerm (tr_k.length + 1) 32)).1
  have hct_knows : ct.AttackerKnows trN := by
    set t_pre := (((tr_k.append (RndE 32)).append (RndE 32)).append (RndE 32)).append (NetE ek)
    have hle_ct : t_pre.append (NetE ct) ≤ trN :=
      DY.Trace.le_trans _ _ _ (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _)
        (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) (DY.Trace.le_trans _ _ _ (DY.Trace.append_le _ _) (DY.Trace.append_le _ _)))) hle_next
    exact DY.Bytes.AttackerKnows_le _ _ trN hle_ct (DY.Trace.MessageSentAt_implies_AttackerKnows _ ct t_pre.length
      ((DY.Trace.MessageSentAt_eq_getMessageSentAt ct t_pre.length _).mpr (by rw [DY.Trace.getMessageSentAt_eq_1, at?_append_eq])))
  have hmp_pqpk := mp_of_net hle_k hinv.1 hpq_net
  have hmp_ct : MP cfg r0 trN tr0 vis0 ct := fun y hy hinj hnk => by
    change y ∈ (gamma' cfg.interp cfg.SN cfg.gN ({ pk := pqpk, entropy := randTerm (tr_k.length + 1) 32 } : DY.PQKem.Encap.SubF DY.Bytes).pack).memo at hy
    rw [gamma'_kemEncap_eq] at hy; split at hy
    · rw [mem_node2] at hy
      rcases hy with rfl | h1 | h2
      · exact absurd hct_knows hnk
      · exact hmp_pqpk y h1 hinj hnk
      · exact randTerm_mp_of_len (Or.inl hlen2) y h2 hinj hnk
    · rw [mem_op2] at hy; exact hy.elim (fun h1 => hmp_pqpk y h1 hinj hnk) (fun h2 => randTerm_mp_of_len (Or.inl hlen2) y h2 hinj hnk)
  exact bsi_trSt a _ (bsi_cEv ev3 (bsi_trEv (bsi_ev ev1 (bsi_net (bsi_net (bsi_rnd 32 (bsi_rnd 32 (bsi_rnd 32 hinv)))
    (memoInv_dhPk hc sendColProj_of_32 (randTerm_mp_of_len (Or.inl hlen1)))) hmp_ct))
    (fun s pk n seed rIdx srcIdx heq => absurd heq (hev2_ne s pk n seed rIdx srcIdx))))

private theorem aliceStart_newRandoms_lens {tr_k : ExecTrace}
    {a b : Participant} {idStateIdx regIdxB : Nat} {h : BundleHandles} {visN : List VisEntry}
    (hok : (Step.aliceStart a b idStateIdx regIdxB h).ok tr_k = true)
    (hgwfN : GhostWFKeygen cfg.ks cfg.gN visN)
    (hvis_sub : ∀ u ∈ stepView (.aliceStart a b idStateIdx regIdxB h) tr_k false, u ∈ visN) :
    (cfg.gN.σ tr_k.length 32).length = 32 ∧ (cfg.gN.σ (tr_k.length + 1) 32).length = 32 := by
  have hnr := aliceStart_newRandoms hok
  have hv1 : rngEntry (randTerm tr_k.length 32) ∈ stepView (.aliceStart a b idStateIdx regIdxB h) tr_k false := by
    simp only [stepView, hok, ↓reduceIte]; exact List.mem_append_left _ (by unfold aliceVis; rw [hnr]; simp [aliceDraws])
  have hv2 : (⟨.rng, [randTerm (tr_k.length + 1) 32], .kyberCoin 0, none⟩ : VisEntry) ∈
      stepView (.aliceStart a b idStateIdx regIdxB h) tr_k false := by
    simp only [stepView, hok, ↓reduceIte]
    exact List.mem_append_left _ (by unfold aliceVis; rw [hnr]; simp [aliceDraws, DY.Libsignal.Composed.Refinement.kyberCoinEntries])
  exact ⟨hgwfN.1 _ (hvis_sub _ hv1) rfl tr_k.length 32 (by decide) (by simp [rngEntry]),
         hgwfN.1 _ (hvis_sub _ hv2) rfl (tr_k.length + 1) 32 (by decide) (by simp)⟩

private theorem bsi_bobStart {tr_k tr0_k : ExecTrace}
    (hc : ExternContractsHoldKeygen cfg.interp) (hreal : RealPrimsMatchKg cfg.interp)
    (hHyps : ProjHyps cfg) (hr_k : TraceRel cfg tr_k tr0_k) (hleN : tr_k ≤ trN)
    {b a : Participant} {kh : BobKeyHandles} {regIdxA : Nat} {mh : PreKeyMsgHandles}
    {pqIdx : Nat} {spqrMsgIdx : UInt32} (hinv : BSI cfg r0 trN tr0 vis0 tr_k)
    (hok : (Step.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).ok tr_k = true) :
    BSI cfg r0 trN tr0 vis0 ((Step.bobStart b a kh regIdxA mh pqIdx spqrMsgIdx).next tr_k) := by
  have hrl := projHyps_setup_rand_lens hHyps
  obtain ⟨ikB, spkSk, pqsk, ikA, _, ek, ct, raw, opkSk, hon, o, msg, pending, trO, doneIdx,
    hikB_at, hspk_at, hpqsk_at, _, hopk_s, hopk_n, hikA_ev, hek_net, hct_net, hraw_net, hraw_p,
    hba, ho_eq, h5, htrO, hnext⟩ := bobStart_run_shape hok
  have hmp_ikA : MP cfg r0 trN tr0 vis0 ikA := by
    rcases hr_k.idReg_eq regIdxA a ikA _ hon hikA_ev with ⟨_, _, rfl, _, _⟩ | ⟨_, _, rfl, _, _⟩
    · exact memoInv_dhPk hc sendColProj_of_32 (randTerm_mp_of_len (Or.inl hrl.1))
    · exact memoInv_dhPk hc sendColProj_of_32 (randTerm_mp_of_len (Or.inl hrl.2.1))
  have hmp_ikB : MP cfg r0 trN tr0 vis0 ikB := pqSt_sk_mp hHyps hr_k hikB_at
  have hmp_spk : MP cfg r0 trN tr0 vis0 spkSk := pqSt_sk_mp hHyps hr_k hspk_at
  have hmp_pqsk : MP cfg r0 trN tr0 vis0 pqsk := pqSt_sk_mp hHyps hr_k hpqsk_at
  have hmp_ek := mp_of_net hleN hinv.1 hek_net
  have hmp_ct := mp_of_net hleN hinv.1 hct_net
  have hopk_mp : ∀ s, opkSk = some s → MP cfg r0 trN tr0 vis0 s := fun s hs => by
    cases hko : kh.opk with
    | none => rw [hopk_n hko] at hs; cases hs
    | some i =>
      obtain ⟨s', hs1, hStO, _⟩ := hopk_s i hko
      rw [hs1] at hs; injection hs with hs'; subst hs'; exact pqSt_sk_mp hHyps hr_k hStO
  have hmp_ss : MP cfg r0 trN tr0 vis0 ((errToOption (DY.PQKem.kemDecap pqsk ct)).getD (DY.PQKem.kemRejKey pqsk ct)) := by
    cases hdec : errToOption (DY.PQKem.kemDecap pqsk ct) with
    | none => exact memoInv_kemRej hmp_pqsk hmp_ct
    | some _ => exact memoInv_kemDecap hreal (fun _ => realKemPk_length _) sendColProj_of_32 hmp_pqsk hmp_ct hdec
  have ⟨hrk, _, hpqr⟩ : MP cfg r0 trN tr0 vis0 o.keys.rk ∧ MP cfg r0 trN tr0 vis0 o.keys.ck ∧
      MP cfg r0 trN tr0 vis0 o.keys.pqr := by
    unfold bobAgreement at hba; simp only [Option.pure_def, Option.some.injEq] at hba; rw [← hba]
    exact memoInv_pqxdhKdf sendColProj_of_32 (memoInv_pqxdhIkm (dh4 := opkSk.map (agree ek ·))
      (memoInv_agree hc sendColProj_of_32 hmp_ikA hmp_spk) (memoInv_agree hc sendColProj_of_32 hmp_ek hmp_ikB)
      (memoInv_agree hc sendColProj_of_32 hmp_ek hmp_spk)
      (fun d hd => by cases opkSk with | none => cases hd | some s => cases hd; exact memoInv_agree hc sendColProj_of_32 hmp_ek (hopk_mp s rfl)) hmp_ss)
  have ⟨hmsg_rk, hmsg_pq⟩ := rawMsg_fields_mp hleN hinv.1 hraw_net hraw_p
  have hdec := bsi_decryptInMemory hc hinv hrk (by rw [ho_eq]; exact hmp_spk)
    (memoInv_spqrInit hpqr (memoInv_literalToBytes _)) (fun _ hc' => by cases hc') hmsg_rk hmsg_pq h5
  have hopk_inv : BSI cfg r0 trN tr0 vis0 trO := by
    rw [htrO]; cases o.opk with | none => exact hdec.1 | some opk => exact bsi_ev (.OPKUsed b opk) hdec.1
  rw [hnext]
  exact bsi_pendingCommit pending b none
    (bsi_cEv _ (bsi_pendingLogRatchet pending b (bsi_ev _ hopk_inv))) hdec.2

private theorem bsi_messageEncrypt {tr_k tr0_k : ExecTrace}
    (hc : ExternContractsHoldKeygen cfg.interp) (hHyps : ProjHyps cfg)
    (hNe0 : r0.alice ≠ r0.bob) (hsetup0 : setupTrace r0 ≤ tr0) (hr_k : TraceRel cfg tr_k tr0_k)
    {me : Participant} {stateIdx coinsLen pqIdx : Nat}
    (hr_next : TraceRel cfg ((Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr_k)
      ((projStep cfg (.messageEncrypt me stateIdx coinsLen pqIdx)).next tr0_k))
    (hleN_next : (Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr_k ≤ trN)
    (hle0_next : (projStep cfg (.messageEncrypt me stateIdx coinsLen pqIdx)).next tr0_k ≤ tr0)
    (hDepth : TraceDepthLe cfg.M trN) (hinv : BSI cfg r0 trN tr0 vis0 tr_k)
    (hok : (Step.messageEncrypt me stateIdx coinsLen pqIdx).ok tr_k = true)
    (hsend_mem : ∀ msg, lastSent tr_k ((Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr_k) = some msg →
      projTerm cfg msg ∈ prefixTerms r0 tr0 vis0) :
    BSI cfg r0 trN tr0 vis0 ((Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr_k) := by
  have hleN := DY.Trace.le_trans _ _ _ (step_le_next _ _) hleN_next
  have hle0 := DY.Trace.le_trans _ _ _ (step_le_next _ _) hle0_next
  obtain ⟨st, pqSalt, hst_at, hpq_net, htr_final⟩ := messageEncrypt_run_shape hok
  set tr2 := (tr_k.append (RndE 32)).append (RndE coinsLen)
  set coinsT := randTerm (tr_k.append (RndE 32)).length coinsLen
  set spqrOut := DY.Spqr.spqrSend st.spqr coinsT
  set tr3 := tr2.append (NetE spqrOut.2.1)
  set ck' := (kdfCk st.cks).1; set seed := (kdfCk st.cks).2; set keys := trMsgKeys pqSalt seed
  set wire := trHonestWireMsg (DY.DiffieHellman.dhPk st.dhs) st.ns st.pn
    (DY.SymEnc.symEnc keys.cipherKey keys.iv (randTerm tr_k.length 32)) spqrOut.2.2
  set mac := computeMac keys.macKey st.myIk st.peerIk wire
  set st' : TRState := { st with cks := ck', ns := st.ns + 1, spqr := spqrOut.1 }
  set tr_st := (tr3.append (TREvE (.Sent me st.peer (DY.DiffieHellman.dhPk st.dhs) st.ns (randTerm tr_k.length 32)))).append
    (TREvE (.MessageKey (st.sessionInfo me) .sender seed pqSalt st.ns st.rIdx stateIdx))
  rw [htr_final] at hr_next hleN_next hsend_mem ⊢
  have hmp_spqr := stored_trState_fields_mp hc hHyps hNe0 hsetup0 hr_k hleN hle0 hDepth hinv.1 hst_at (f := st.spqr) (by simp [trStateFields])
  have hFill_k : ∀ u, u.AttackerKnows tr_k → MP cfg r0 trN tr0 vis0 u := fun _ hu => memoInv_attackerKnows hleN hinv.1 hu
  have hst'_at : DY.ExecTrace.getLocalStateAt TRState ((tr_st.append (TRStE me st')).append (NetE (DY.Concat.concat wire mac))) tr_st.length = some ⟨me, st'⟩ := by
    unfold DY.ExecTrace.getLocalStateAt; rw [at?_append_of_lt _ _ (by simp), at?_append_eq]; rfl
  have hcoins_ge : baseTotal cfg.w.withOpk ≤ (tr_k.append (RndE 32)).length := by
    have := hr_k.base_le; simp only [append_length]; omega
  have hFill_r : ∀ ts n, FillAllowed cfg (·.AttackerKnows tr_k) (randTerm ts n) := fun ts n => by
    change FillAllowed cfg _ ({ timestamp := ts, size := n } : DY.Random.Random DY.Bytes).pack; rw [fillAllowed_rand]; trivial
  have hmp_coins : MP cfg r0 trN tr0 vis0 coinsT := by
    refine memoProjects_of_projMemo hc hHyps hleN hFill_k coinsT ?_ (safeTerm_randTerm_ge cfg hcoins_ge)
      (by dsimp only [coinsT, randTerm]; rw [termDepth_rand]; exact hHyps.hM) (hFill_r _ _)
    intro y hy _ _
    refine List.mem_flatMap.mpr ⟨_, stored_trState_in_prefixTerms (vis0 := vis0) hNe0 hsetup0 hr_next hle0_next hst'_at,
      serialize_localTR_field_memo_sub cfg.interp' cfg.S0 (projGhost cfg) { participant := me, state := projTRState cfg st' }
        (f := projTerm cfg spqrOut.1) (by simp [trStateFields, projTRState, st']) y ?_⟩
    have hsp1 : spqrOut.1 = ({ st := st.spqr, coins := coinsT } : DY.Spqr.SendState.SubF DY.Bytes).pack := rfl
    rw [hsp1, projTerm_spqrSendSt, gamma'_spqrSendSt_eq, mem_op2]; exact Or.inr hy
  have hst_safe := hr_k.trSt_safe stateIdx ⟨me, st⟩ hst_at
  have hFill_spqr := fillAllowed_spqrSend cfg (·.AttackerKnows tr_k)
    hst_safe.2.2.2.2.2.2.1.2.2.1 (hFill_r (tr_k.append (RndE 32)).length coinsLen)
  have hFill_pqSalt : FillAllowed cfg (·.AttackerKnows tr_k) pqSalt := by
    rw [DY.Trace.getMessageSentAt_eq_1] at hpq_net
    cases hat1 : (tr3.at? pqIdx : Option DY.Network.ExecEntryT) with
    | none => rw [hat1] at hpq_net; cases hpq_net
    | some e1 =>
      rw [hat1] at hpq_net; injection hpq_net with hpq_eq; subst hpq_eq
      rcases at?_append_cases hat1 with ⟨_, htr2⟩ | ⟨_, hproj1⟩
      · rcases at?_append_cases htr2 with ⟨_, htr1⟩ | ⟨_, hproj2⟩
        · rcases at?_append_cases htr1 with ⟨_, htr0'⟩ | ⟨_, hproj3⟩
          · exact (traceRel_getMessageSentAt_inv hr_k (by rw [DY.Trace.getMessageSentAt_eq_1, htr0'])).2.2.1
          · cases hproj3
        · cases hproj2
      · have he1 : e1 = NetE spqrOut.2.1 := (Option.some.inj (hproj1 : (some (NetE spqrOut.2.1) : Option DY.Network.ExecEntryT) = some e1)).symm
        subst he1; exact hFill_spqr.2.1
  have hFill_keys := fillAllowed_trMsgKeys cfg _ hFill_pqSalt (fillAllowed_kdfCk cfg _ hst_safe.2.2.2.2.1.2.2.1).2
  have hFill_wire : FillAllowed cfg (·.AttackerKnows tr_k) wire := by
    change FillAllowed cfg (·.AttackerKnows tr_k)
      ({ version := DY.Libsignal.TripleRatchet.messageVersion, senderRatchetKey := DY.DiffieHellman.dhPk st.dhs,
         counter := st.ns, previousCounter := st.pn, ciphertext := DY.SymEnc.symEnc keys.cipherKey keys.iv (randTerm tr_k.length 32),
         pqRatchet := spqrOut.2.2, encodingVariation := DY.TrWire.canonicalVariation } : DY.TrWire.TrWireMsg.SubF DY.Bytes).pack
    rw [fillAllowed_trWire]; exact ⟨(fillAllowed_dhPk cfg _ st.dhs).mpr hst_safe.2.2.2.1.2.2.1,
      (fillAllowed_sym cfg _ keys.cipherKey keys.iv (randTerm tr_k.length 32)).mpr ⟨hFill_keys.1, hFill_keys.2.2, hFill_r _ _⟩, hFill_spqr.2.2⟩
  have hFill_msg : FillAllowed cfg (·.AttackerKnows tr_k) (DY.Concat.concat wire mac) :=
    (fillAllowed_concat cfg _ wire mac).mpr ⟨hFill_wire, fillAllowed_computeMac cfg _ hFill_keys.2.1 hst_safe.1.2.2.1 hst_safe.2.1.2.2.1 hFill_wire⟩
  have hlast_eq : lastSent tr_k ((tr_st.append (TRStE me st')).append (NetE (DY.Concat.concat wire mac))) =
      some (DY.Concat.concat wire mac) := by
    unfold lastSent
    have hlt : tr_k.length < ((tr_st.append (TRStE me st')).append (NetE (DY.Concat.concat wire mac))).length := by
      simp [tr_st, tr3, tr2]; omega
    simp only [hlt, ↓reduceIte]; rw [DY.Trace.getMessageSentAt_eq_1]
    have hsub : ((tr_st.append (TRStE me st')).append (NetE (DY.Concat.concat wire mac))).length - 1 =
        (tr_st.append (TRStE me st')).length := by simp
    rw [hsub, at?_append_eq]
  have hmsg_at : ((tr_st.append (TRStE me st')).append (NetE (DY.Concat.concat wire mac))).getMessageSentAt
      (tr_st.append (TRStE me st')).length = some (DY.Concat.concat wire mac) := by
    rw [DY.Trace.getMessageSentAt_eq_1, at?_append_eq]
  have hmsg_dep : termDepth (DY.Concat.concat wire mac) ≤ cfg.M :=
    hDepth.1 _ _ (by rw [getMessageSentAt_eq_map] at hmsg_at ⊢; exact Option.map_eq_some_iff.mpr ⟨_, at?_le_some hleN_next (by rw [at?_append_eq]), rfl⟩)
  have hmp_msg : MP cfg r0 trN tr0 vis0 (DY.Concat.concat wire mac) :=
    memoProjects_of_projMemo hc hHyps hleN hFill_k _ (fun y hy _ _ => List.mem_flatMap.mpr ⟨_, hsend_mem _ hlast_eq, hy⟩)
      (traceRel_getMessageSentAt_inv hr_next hmsg_at).1 hmsg_dep hFill_msg
  exact bsi_net (bsi_trSt me st' (bsi_trEv (bsi_trEv (bsi_net (bsi_rnd coinsLen (bsi_rnd 32 hinv))
    (memoInv_spqrSendKey hmp_spqr hmp_coins))))) hmp_msg

private theorem bsi_messageDecrypt {tr_k tr0_k : ExecTrace}
    (hc : ExternContractsHoldKeygen cfg.interp) (hHyps : ProjHyps cfg)
    (hNe0 : r0.alice ≠ r0.bob) (hsetup0 : setupTrace r0 ≤ tr0)
    (hr_k : TraceRel cfg tr_k tr0_k) (hleN : tr_k ≤ trN) (hle0 : tr0_k ≤ tr0) (hDepth : TraceDepthLe cfg.M trN)
    {me : Participant} {stateIdx msgIdx pqIdx : Nat} {spqrMsgIdx : UInt32}
    (hinv : BSI cfg r0 trN tr0 vis0 tr_k)
    (hok : (Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).ok tr_k = true) :
    BSI cfg r0 trN tr0 vis0 ((Step.messageDecrypt me stateIdx msgIdx pqIdx spqrMsgIdx).next tr_k) := by
  obtain ⟨st0, raw, msg, pending, hst_at, hraw_net, hraw_p, h5, hnext⟩ := messageDecrypt_run_shape hok
  have ⟨hmsg_rk, hmsg_pq⟩ := rawMsg_fields_mp hleN hinv.1 hraw_net hraw_p
  have hst_f : ∀ {f}, f ∈ trStateFields st0 → MP cfg r0 trN tr0 vis0 f :=
    fun hf => stored_trState_fields_mp hc hHyps hNe0 hsetup0 hr_k hleN hle0 hDepth hinv.1 hst_at hf
  have hdec := bsi_decryptInMemory hc hinv (hst_f (by simp [trStateFields])) (hst_f (by simp [trStateFields]))
    (hst_f (by simp [trStateFields])) (fun c hc' => hst_f (List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc', by simp⟩)))
    hmsg_rk hmsg_pq h5
  rw [hnext]; exact bsi_pendingCommit pending me (some stateIdx) (bsi_pendingLogRatchet pending me hdec.1) hdec.2

private theorem bsi_messageDecryptSkipped {tr_k tr0_k : ExecTrace}
    (hc : ExternContractsHoldKeygen cfg.interp) (hHyps : ProjHyps cfg)
    (hNe0 : r0.alice ≠ r0.bob) (hsetup0 : setupTrace r0 ≤ tr0)
    (hr_k : TraceRel cfg tr_k tr0_k) (hleN : tr_k ≤ trN) (hle0 : tr0_k ≤ tr0) (hDepth : TraceDepthLe cfg.M trN)
    {me : Participant} {stateIdx msgIdx skIdx pqIdx : Nat} {spqrMsgIdx : UInt32}
    (hinv : BSI cfg r0 trN tr0 vis0 tr_k)
    (hok : (Step.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).ok tr_k = true) :
    BSI cfg r0 trN tr0 vis0 ((Step.messageDecryptSkipped me stateIdx msgIdx skIdx pqIdx spqrMsgIdx).next tr_k) := by
  obtain ⟨st, raw, msg, _, _, _, _, _, _, _, _, _, _, hst_at, hraw_net, hraw_p, _, _, hsp, _, _, hnext⟩ :=
    messageDecryptSkipped_run_shape hok
  have ⟨_, hmsg_pq⟩ := rawMsg_fields_mp hleN hinv.1 hraw_net hraw_p
  have hmp_spqr := stored_trState_fields_mp hc hHyps hNe0 hsetup0 hr_k hleN hle0 hDepth hinv.1 hst_at (f := st.spqr) (by simp [trStateFields])
  rw [hnext]; exact bsi_trSt me _ (bsi_trEv (bsi_trEv (bsi_trEv (bsi_net hinv (memoInv_spqrRecvKey hsp hmp_spqr hmsg_pq)))))

private theorem bsi_expose {tr_k tr0_k : ExecTrace}
    (hc : ExternContractsHoldKeygen cfg.interp) (hHyps : ProjHyps cfg)
    (hNe0 : r0.alice ≠ r0.bob) (hsetup0 : setupTrace r0 ≤ tr0)
    (hr_k : TraceRel cfg tr_k tr0_k) (hleN : tr_k ≤ trN) (hle0 : tr0_k ≤ tr0) (hDepth : TraceDepthLe cfg.M trN)
    (hinv : BSI cfg r0 trN tr0 vis0 tr_k)
    {s : Step} (hs : (∃ me idx k, s = .exposeKey me idx k) ∨ (∃ me idx, s = .exposeSpqr me idx) ∨ (∃ skIdx, s = .exposeSkipped skIdx))
    (hok : s.ok tr_k = true) : BSI cfg r0 trN tr0 vis0 (s.next tr_k) := by
  rcases expose_step_cases (tr := tr_k) hs with ⟨hno, _⟩ | ⟨_, ev, val, hnext, hne, hsrc⟩
  · rw [hok] at hno; cases hno
  · rw [hnext]
    have hval : MP cfg r0 trN tr0 vis0 val := by
      rcases hsrc with ⟨me, idx, st, hst, hf⟩ | ⟨idx, si, pk, n, rIdx, srcIdx, hev⟩
      · refine stored_trState_fields_mp hc hHyps hNe0 hsetup0 hr_k hleN hle0 hDepth hinv.1 hst ?_
        rcases hf with rfl | rfl | rfl | rfl | ⟨c, hc', rfl⟩
        · simp [trStateFields]
        · simp [trStateFields]
        · simp [trStateFields]
        · simp [trStateFields]
        · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨c, hc', by simp⟩)
      · exact hinv.2 idx si pk n val rIdx srcIdx hev
    exact bsi_net (bsi_trEv hinv (fun _ _ _ _ _ _ heq => absurd heq (hne _ _ _ _ _ _))) hval

private theorem bsi_invisible {tr_k tr0_k : ExecTrace} {pre : List Step}
    (hinv_step : ∀ x ∈ pre, x.cls = .invisible) (hwf : StepsWF pre tr_k)
    (hr_k : TraceRel cfg tr_k tr0_k) (hleN : runSteps pre tr_k ≤ trN) (hDepth : TraceDepthLe cfg.M trN)
    (hbi : BSI cfg r0 trN tr0 vis0 tr_k) :
    BSI cfg r0 trN tr0 vis0 (runSteps pre tr_k) ∧
    TraceRel cfg (runSteps pre tr_k) (runSteps (pre.map (projStep cfg)) tr0_k) := by
  induction pre generalizing tr_k tr0_k with
  | nil => exact ⟨hbi, hr_k⟩
  | cons s ss ih =>
    obtain ⟨hpre, _, hwf_rest⟩ := hwf; have hcls := hinv_step s (by simp)
    cases s with
    | network msg =>
      have hle_next := DY.Trace.le_trans _ _ _ (runSteps_le ss _) hleN
      have hle_k := DY.Trace.le_trans _ _ _ (step_le_next _ _) hle_next
      obtain ⟨_, _, _, hr1⟩ := sim_network hr_k hpre (traceDepthLe_of_le hle_next hDepth)
      rw [step_network_preCond] at hpre
      exact ih (fun x hx => hinv_step x (by right; exact hx)) hwf_rest hr1 hleN
        (by rw [step_network_next]; exact bsi_net hbi (memoInv_attackerKnows hle_k hbi.1 hpre))
    | _ => cases hcls

end BaseInv

private theorem encSendEntry_msg_mem {tr tr' : ExecTrace} {stateIdx : Nat} {wrapped : Bool} {msg : DY.Bytes}
    (hlast : lastSent tr tr' = some msg) {u : VisEntry} (hu : u ∈ encSendEntry tr tr' stateIdx wrapped) :
    u.kind = .send ∧ msg ∈ u.terms := by
  unfold encSendEntry at hu; rw [hlast] at hu; dsimp only at hu
  cases wrapped <;> cases hpend : pendingPreKey tr stateIdx <;> simp only [hpend] at hu <;>
    first | (cases hu; done) | (simp only [List.mem_singleton] at hu; subst hu; exact ⟨rfl, by simp⟩)

private theorem messageEncrypt_pt_term {me : Participant} {stateIdx coinsLen pqIdx : Nat}
    {tr : ExecTrace} (hok : (Step.messageEncrypt me stateIdx coinsLen pqIdx).ok tr = true) :
    ∀ u ∈ stepView (.messageEncrypt me stateIdx coinsLen pqIdx) tr true ++
           stepView (.messageEncrypt me stateIdx coinsLen pqIdx) tr false,
      u.kind = .pt → u.terms = [randTerm tr.length 32] := by
  obtain ⟨_, _, _, _, hnext⟩ := messageEncrypt_run_shape hok
  have hlen : ((Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr).length = tr.length + 7 := by
    rw [hnext]; simp
  have hat_tr : (((Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr).at? tr.length :
      Option DY.Random.ExecEntryT) = some (RndE 32) := by
    rw [hnext]
    repeat (rw [at?_append_of_lt]; swap; (simp only [append_length]; omega))
    exact at?_append_eq tr (RndE 32)
  have hnr : ∃ rest, newRandoms tr ((Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr) =
      (randTerm tr.length 32, 32) :: rest := by
    unfold newRandoms newIndices; rw [hlen, show tr.length + 7 - tr.length = 7 by omega]
    rw [show List.range' tr.length 7 = tr.length :: List.range' (tr.length + 1) 6 by rfl,
      List.filterMap_cons, hat_tr]; exact ⟨_, rfl⟩
  obtain ⟨rest, hnr⟩ := hnr
  intro u hu hpt
  have hchk : ∀ w : Bool, u ∈ stepView (.messageEncrypt me stateIdx coinsLen pqIdx) tr w → u.terms = [randTerm tr.length 32] := by
    intro w huw; simp only [stepView, hok, ↓reduceIte, hnr, encDraws] at huw
    rcases List.mem_append.mp huw with hmain | hexp
    · rcases List.mem_append.mp hmain with hdraws | hsend
      · rcases List.mem_cons.mp hdraws with rfl | hrest
        · rfl
        · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hrest; simp [rngEntry] at hpt
      · unfold encSendEntry at hsend
        cases hlast : lastSent tr ((Step.messageEncrypt me stateIdx coinsLen pqIdx).next tr) with
        | none => rw [hlast] at hsend; cases hsend
        | some msg => rw [(encSendEntry_msg_mem hlast hsend).1] at hpt; cases hpt
    · rw [exposures_kind_leak hexp] at hpt; cases hpt
  exact (List.mem_append.mp hu).elim (hchk true) (hchk false)

private theorem bsi_of_matchesEventsAtKeygen {cfg : ProjCfg}
    (hc : ExternContractsHoldKeygen cfg.interp) (hreal : RealPrimsMatchKg cfg.interp)
    (hHyps : ProjHyps cfg) (hM4 : 4 ≤ cfg.M)
    (hA : cfg.ks.alice = "alice") (hB : cfg.ks.bob = "bob")
    (hregA : keygenRegId cfg.ks.coinsA = cfg.w.regIdA)
    {trN tr0 : ExecTrace} {visN : List VisEntry}
    (hsetup0 : setupTrace (compRecordsReal cfg.interp' cfg.w) ≤ tr0)
    (hgwfN : GhostWFKeygen cfg.ks cfg.gN visN) (hDepth : TraceDepthLe cfg.M trN)
    (hVisDep : ForwardProj.VisDepthOk cfg.M visN)
    {idsKg : Option BundlePreKeyIdsKg} {bobBk : Option HwBytes}
    {tr_k : ExecTrace} {ss_rem : List Step} {evs_rem : List CliEventKg} {vis_rem : List VisEntry}
    (hm : MatchesEventsAtKeygen cfg.interp CryptoGames.MLKEM.kyber1024KeyPair cfg.ks cfg.SN
      cfg.gN idsKg bobBk tr_k ss_rem evs_rem vis_rem) :
    ∀ {tr0_k : ExecTrace} {ids0 : Option BundlePreKeyIds} {evs0_rem : List CliEvent},
      TraceRel cfg tr_k tr0_k → StepsWF ss_rem tr_k →
      runSteps ss_rem tr_k ≤ trN → runSteps (ss_rem.map (projStep cfg)) tr0_k ≤ tr0 →
      (∀ u ∈ vis_rem, u ∈ visN) →
      checkEventsCompatAt cfg.ks cfg.w idsKg ids0 evs_rem evs0_rem = true →
      BSI cfg (compRecordsReal cfg.interp' cfg.w) trN tr0 (visN.map (projVisEntry cfg)) tr_k →
      BSI cfg (compRecordsReal cfg.interp' cfg.w) trN tr0 (visN.map (projVisEntry cfg)) (runSteps ss_rem tr_k) ∧
      (∀ v ∈ vis_rem, v.kind = .pt → ∀ t ∈ v.terms, ∃ ts, t = randTerm ts 32 ∧ baseTotal cfg.w.withOpk ≤ ts) ∧
      (∀ v ∈ vis_rem, ∀ t ∈ v.terms, TermSafe cfg trN tr0 t) := by
  let r0 := compRecordsReal cfg.interp' cfg.w
  have hNe0 : r0.alice ≠ r0.bob := by dsimp only [r0, compRecordsReal]; decide
  induction hm with
  | nil hss =>
    intro tr0_k ids0 evs0_rem hr_k hwf hleN _ _ hcompat hbi
    cases evs0_rem with
    | cons _ _ => simp [checkEventsCompatAt] at hcompat
    | nil =>
      exact ⟨(bsi_invisible hss hwf hr_k hleN hDepth hbi).1, (fun _ hv => nomatch hv), (fun _ hv => nomatch hv)⟩
  | run1 hpre hrun hrest ih =>
    rename_i idsKg' bobBk' tr_k' pre s ss' evKg evsKg' v vs
    intro tr0_k ids0 evs0_rem hr_k hwf hleN hle0 hvis_sub hcompat hbi
    rcases evs0_rem with _ | ⟨ev0 | _, rest0⟩ <;> try (simp [checkEventsCompatAt] at hcompat; done)
    simp only [checkEventsCompatAt, Bool.and_eq_true] at hcompat; obtain ⟨hrun_c, hrest_c⟩ := hcompat
    obtain ⟨hwf_pre, hpre_s, hloc_s, hwf_ss⟩ := stepsWF_append.mp hwf
    rw [runSteps_append, runSteps] at hleN; rw [List.map_append, List.map_cons, runSteps_append, runSteps] at hle0
    have hleN_next := DY.Trace.le_trans _ _ _ (runSteps_le ss' _) hleN
    have hleN_pre := DY.Trace.le_trans _ _ _ (step_le_next s _) hleN_next
    have hle0_next := DY.Trace.le_trans _ _ _ (runSteps_le (ss'.map (projStep cfg)) _) hle0
    have hle0_pre := DY.Trace.le_trans _ _ _ (step_le_next (projStep cfg s) _) hle0_next
    obtain ⟨hbi_pre, hr_pre⟩ := bsi_invisible hpre hwf_pre hr_k hleN_pre hDepth hbi
    have hv_sub : ∀ u ∈ v, u ∈ visN := fun u hu => hvis_sub u (List.mem_append_left _ hu)
    have hvs_sub : ∀ u ∈ vs, u ∈ visN := fun u hu => hvis_sub u (List.mem_append_right _ hu)
    obtain ⟨_, _, _, hr_next, _, _, _⟩ :=
      runMatches_proj hHyps hM4 hA hB hregA hr_pre hpre_s hloc_s (traceDepthLe_of_le hleN_next hDepth)
        (fun u hu => hVisDep u (hv_sub u hu)) hrun hrun_c
    obtain ⟨hcls, _, hfits, _, hok, hexit, hvis_eq, inp, drs, outs, hv_eq, hbme_inp, hdrs, houts, _, _⟩ := hrun
    have hbi_next : BSI cfg r0 trN tr0 (visN.map (projVisEntry cfg)) (s.next (runSteps pre tr_k')) := by
      cases s with
      | aliceStart a b idIdx regIdx h =>
        obtain ⟨hl1, hl2⟩ := aliceStart_newRandoms_lens hok hgwfN (fun u hu => hv_sub u (hvis_eq ▸ hu))
        exact bsi_aliceStart hc hbi_pre hok hleN_next hl1 hl2
      | bobStart _ _ _ _ _ _ _ => exact bsi_bobStart hc hreal hHyps hr_pre hleN_pre hbi_pre hok
      | messageEncrypt me stIdx cLen pqIdx =>
        refine bsi_messageEncrypt hc hHyps hNe0 hsetup0 hr_pre hr_next hleN_next hle0_next hDepth hbi_pre hok ?_
        intro msg hlast; cases hcmd : evKg.cmd <;> rw [hcmd] at hfits <;> (try cases hfits)
        obtain ⟨out, hout⟩ := hexit
        unfold DY.Libsignal.Composed.Refinement.Keygen.OutputsMatchKeygen at houts; rw [hout, hcmd] at houts
        obtain ⟨u, hu_eq, hbme_u⟩ := houts
        have hu_vis : u ∈ v := by rw [hv_eq, hu_eq]; simp
        have hu_in_sv : u ∈ stepView (.messageEncrypt me stIdx cLen pqIdx) (runSteps pre tr_k')
            (DY.Libsignal.Composed.Refinement.Keygen.runWrappedKg evKg) := by rw [← hvis_eq]; exact hu_vis
        simp only [stepView, hok, ↓reduceIte, List.mem_append] at hu_in_sv
        have hu_send_mem : u ∈ encSendEntry (runSteps pre tr_k')
            ((Step.messageEncrypt me stIdx cLen pqIdx).next (runSteps pre tr_k')) stIdx
            (DY.Libsignal.Composed.Refinement.Keygen.runWrappedKg evKg) := by
          have hk_u : u.kind = .send := hbme_u.1.symm
          rcases hu_in_sv with (hdraw | hse) | hexp_u
          · exfalso
            cases hnr : newRandoms (runSteps pre tr_k') ((Step.messageEncrypt me stIdx cLen pqIdx).next (runSteps pre tr_k')) with
            | nil => rw [hnr, encDraws] at hdraw; cases hdraw
            | cons hd tl =>
              rcases hd with ⟨_, _⟩; rw [hnr, encDraws, List.mem_cons] at hdraw
              rcases hdraw with rfl | htl
              · simp at hk_u
              · obtain ⟨_, _, rfl⟩ := List.mem_map.mp htl; simp [rngEntry] at hk_u
          · exact hse
          · rw [exposures_kind_leak hexp_u] at hk_u; cases hk_u
        obtain ⟨huk, hmsg_u⟩ := encSendEntry_msg_mem hlast hu_send_mem
        unfold prefixTerms principalTerms
        refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_flatMap.mpr ⟨projVisEntry cfg u, ?_, List.mem_map.mpr ⟨msg, hmsg_u, rfl⟩⟩)))
        rw [List.mem_filter]; exact ⟨List.mem_map.mpr ⟨u, hv_sub u hu_vis, rfl⟩, by simp [projVisEntry, huk]⟩
      | messageEncryptAbort _ _ => rw [messageEncryptAbort_ok_false] at hok; cases hok
      | messageDecrypt _ _ _ _ _ => exact bsi_messageDecrypt hc hHyps hNe0 hsetup0 hr_pre hleN_pre hle0_pre hDepth hbi_pre hok
      | messageDecryptSkipped _ _ _ _ _ _ => exact bsi_messageDecryptSkipped hc hHyps hNe0 hsetup0 hr_pre hleN_pre hle0_pre hDepth hbi_pre hok
      | _ => cases hcls
    have hids_next : (match evKg.exit, evKg.cmd with | some (0, _), .init _ _ => some (DY.Libsignal.Composed.Refinement.Keygen.bundlePreKeyIdsKg evKg.input) | _, _ => idsKg') =
          DY.Libsignal.Composed.Refinement.Keygen.nextBundleIdsKg idsKg' evKg ∧
        (match ev0.exit, ev0.cmd with | some (0, _), .init _ _ => some (DY.Libsignal.Composed.Refinement.bundlePreKeyIds ev0.input) | _, _ => ids0) =
          DY.Libsignal.Composed.Refinement.nextBundleIds ids0 ev0 := by
      obtain ⟨_, hexKg⟩ := hexit; obtain ⟨_, hex0⟩ := (checkRunEventCompat_exit0_iff hrun_c).mp ⟨_, hexKg⟩
      unfold DY.Libsignal.Composed.Refinement.Keygen.nextBundleIdsKg DY.Libsignal.Composed.Refinement.nextBundleIds
      rw [hexKg, hex0]; exact ⟨by cases evKg.cmd <;> rfl, by cases ev0.cmd <;> rfl⟩
    obtain ⟨hbi_end, hpt_vs, hts_vs⟩ :=
      ih (ids0 := DY.Libsignal.Composed.Refinement.nextBundleIds ids0 ev0) (evs0_rem := rest0)
        hr_next hwf_ss hleN hle0 hvs_sub (by rw [← hids_next.1, ← hids_next.2]; exact hrest_c) hbi_next
    have hpt_v : ∀ u ∈ v, u.kind = .pt → ∀ t ∈ u.terms, ∃ ts, t = randTerm ts 32 ∧ baseTotal cfg.w.withOpk ≤ ts := by
      intro u hu huk t ht
      have hno_pt : (∀ p, evKg.cmd ≠ .send p) → False := fun hnsend => by
        rw [hv_eq, List.mem_cons, List.mem_append] at hu
        rcases hu with rfl | hdr | hout
        · have hk_inp := hbme_inp.1; rw [huk] at hk_inp
          unfold DY.Libsignal.Composed.Refinement.Keygen.inputKindKg at hk_inp
          cases hcmd : evKg.cmd <;> [ (rw [hcmd] at hk_inp; cases hk_inp); (rw [hcmd] at hk_inp; cases hk_inp);
            exact hnsend _ hcmd; (rw [hcmd] at hk_inp; cases hk_inp) ]
        · rcases hdrs with ⟨_, -, -, hf2⟩
          have : u.kind = .rng := by
            clear hv_eq; induction hf2 with
            | nil => cases hdr
            | cons hbme_d _ ihd => rcases List.mem_cons.mp hdr with rfl | htl; exact hbme_d.1.symm; exact ihd htl
          rw [this] at huk; cases huk
        · obtain ⟨_, hex⟩ := hexit; unfold DY.Libsignal.Composed.Refinement.Keygen.OutputsMatchKeygen at houts
          cases hcmd : evKg.cmd with
          | send p => exact hnsend p hcmd
          | init _ _ | keygen _ _ => rw [hex, hcmd] at houts; rw [houts] at hout; cases hout
          | recv _ =>
            rw [hex, hcmd] at houts; obtain ⟨o, ho, hbme_o⟩ := houts
            rw [ho, List.mem_singleton] at hout; subst hout; rw [← hbme_o.1] at huk; cases huk
      cases s with
      | messageEncrypt me stIdx cLen pqIdx =>
        have hu_in : u ∈ stepView (.messageEncrypt me stIdx cLen pqIdx) (runSteps pre tr_k') true ++
            stepView (.messageEncrypt me stIdx cLen pqIdx) (runSteps pre tr_k') false := by
          rw [hvis_eq] at hu
          cases hwr : DY.Libsignal.Composed.Refinement.Keygen.runWrappedKg evKg <;> rw [hwr] at hu
          · exact List.mem_append_right _ hu
          · exact List.mem_append_left _ hu
        rw [messageEncrypt_pt_term hok u hu_in huk, List.mem_singleton] at ht; subst ht
        exact ⟨(runSteps pre tr_k').length, rfl, hr_pre.base_le⟩
      | messageEncryptAbort _ _ => rw [messageEncryptAbort_ok_false] at hok; cases hok
      | aliceStart _ _ _ _ _ | bobStart _ _ _ _ _ _ _ | messageDecrypt _ _ _ _ _ | messageDecryptSkipped _ _ _ _ _ _ =>
        exact False.elim (hno_pt fun _ hp => by rw [hp] at hfits; cases hfits)
      | _ => cases hcls
    rw [runSteps_append, runSteps]
    exact ⟨hbi_end,
      fun u hu huk t ht => (List.mem_append.mp hu).elim (fun h1 => hpt_v u h1 huk t ht) (fun h2 => hpt_vs u h2 huk t ht),
      fun u hu t ht => (List.mem_append.mp hu).elim
        (fun h1 => termSafe_mono cfg hleN_next hle0_next ((stepView_terms_safe _ hr_pre hr_next hok u (hvis_eq ▸ h1)).1 t ht))
        (fun h2 => hts_vs u h2 t ht)⟩
  | run0 hpre hrej hrest ih =>
    rename_i idsKg' bobBk' tr_k' pre ss' evKg evsKg' vs
    intro tr0_k ids0 evs0_rem hr_k hwf hleN hle0 hvis_sub hcompat hbi
    rcases evs0_rem with _ | ⟨ev0 | _, rest0⟩ <;> try (simp [checkEventsCompatAt] at hcompat; done)
    simp only [checkEventsCompatAt, Bool.and_eq_true] at hcompat; obtain ⟨hrun_c, hrest_c⟩ := hcompat
    obtain ⟨hwf_pre, hwf_ss⟩ := stepsWF_append.mp hwf
    rw [runSteps_append] at hleN ⊢; rw [List.map_append, runSteps_append] at hle0
    obtain ⟨hbi_pre, hr_pre⟩ := bsi_invisible hpre hwf_pre hr_k (DY.Trace.le_trans _ _ _ (runSteps_le ss' _) hleN) hDepth hbi
    have hne0 : ∀ out, ev0.exit ≠ some (0, out) := fun out h0 =>
      let ⟨o, ho⟩ := (checkRunEventCompat_exit0_iff hrun_c).mpr ⟨out, h0⟩; hrej o ho
    have hids_same : ∀ {α : Type} (ev : RunEvent) (hre : ∀ o, ev.exit ≠ some (0, o)) (f : HwBytes → α) (x : Option α),
        (match ev.exit, ev.cmd with | some (0, _), .init _ _ => some (f ev.input) | _, _ => x) = x :=
      fun ev hre _ _ => by rcases hex : ev.exit with _ | ⟨_ | _, o⟩ <;> first | rfl | exact absurd hex (hre o)
    exact ih (ids0 := ids0) (evs0_rem := rest0) hr_pre hwf_ss hleN hle0 hvis_sub
      (by rw [← hids_same evKg hrej _ idsKg', ← hids_same ev0 hne0 _ ids0]; exact hrest_c) hbi_pre
  | env hpre henv hrest ih =>
    rename_i idsKg' bobBk' tr_k' pre s ss' eKg evsKg' v vs
    intro tr0_k ids0 evs0_rem hr_k hwf hleN hle0 hvis_sub hcompat hbi
    rcases evs0_rem with _ | ⟨_ | e0, rest0⟩ <;> try (simp [checkEventsCompatAt] at hcompat; done)
    simp only [checkEventsCompatAt, Bool.and_eq_true, envEventEq_eq_true_iff] at hcompat
    obtain ⟨⟨heq_e, hclean⟩, hrest_c⟩ := hcompat
    obtain ⟨hwf_pre, _, hloc_s, hwf_ss⟩ := stepsWF_append.mp hwf
    rw [runSteps_append, runSteps] at hleN ⊢; rw [List.map_append, List.map_cons, runSteps_append, runSteps] at hle0
    have hleN_next := DY.Trace.le_trans _ _ _ (runSteps_le ss' _) hleN
    have hleN_pre := DY.Trace.le_trans _ _ _ (step_le_next s _) hleN_next
    have hle0_next := DY.Trace.le_trans _ _ _ (runSteps_le (ss'.map (projStep cfg)) _) hle0
    have hle0_pre := DY.Trace.le_trans _ _ _ (step_le_next (projStep cfg s) _) hle0_next
    obtain ⟨hbi_pre, hr_pre⟩ := bsi_invisible hpre hwf_pre hr_k hleN_pre hDepth hbi
    have hv_sub : ∀ u ∈ v, u ∈ visN := fun u hu => hvis_sub u (List.mem_append_left _ hu)
    have hvs_sub : ∀ u ∈ vs, u ∈ visN := fun u hu => hvis_sub u (List.mem_append_right _ hu)
    obtain ⟨_, _, _, hr_next, _, _⟩ :=
      envMatches_proj hHyps hM4 hregA hr_pre hloc_s (traceDepthLe_of_le hleN_next hDepth)
        (fun u hu => (hVisDep u (hv_sub u hu)).1) henv heq_e hclean
    cases eKg with
    | leak p k =>
      have hexp := env_leak_is_expose hHyps hr_pre hclean henv
      obtain ⟨_, _, _, hvis_eq, u0, hu0_eq, hbme_u0⟩ := henv
      have hok := expose_ok_of_stepView_cons hexp (hu0_eq ▸ hvis_eq.symm)
      obtain ⟨hbi_end, hpt_vs, hts_vs⟩ := ih hr_next hwf_ss hleN hle0 hvs_sub hrest_c
        (bsi_expose hc hHyps hNe0 hsetup0 hr_pre hleN_pre hle0_pre hDepth hbi_pre hexp hok)
      exact ⟨hbi_end,
        fun u hu huk t ht => (List.mem_append.mp hu).elim
          (fun h1 => by rw [hu0_eq, List.mem_singleton] at h1; subst h1; rw [← hbme_u0.1] at huk; cases huk)
          (fun h2 => hpt_vs u h2 huk t ht),
        fun u hu t ht => (List.mem_append.mp hu).elim
          (fun h1 => termSafe_mono cfg hleN_next hle0_next ((stepView_terms_safe false hr_pre hr_next hok u (hvis_eq ▸ h1)).1 t ht))
          (fun h2 => hts_vs u h2 t ht)⟩
    | _ => simp [checkEnvEventClean] at hclean
  | clear _ ih =>
    intro tr0_k ids0 evs0_rem hr_k hwf hleN hle0 hvis_sub hcompat hbi
    exact ih hr_k hwf hleN hle0 hvis_sub hcompat hbi

/-! ## 6. Main `.send` Memo Collision Projection (`MemoCollisionOnKeygen → MemoCollisionOn`) -/

private theorem memoCollisionOnKeygen_send_to_legacy_core {Rel : Inputs → Option Outcome → Prop}
    (cfg : ProjCfg) {kb : KeygenBoot Rel cfg.ks} {ssN : List Step} {visN : List VisEntry}
    {evs₁Kg : List CliEventKg} {evs₁0 : List CliEvent} {ptBytes : HwBytes}
    (hc : ExternContractsHoldKeygen cfg.interp) (hreal : RealPrimsMatchKg cfg.interp)
    (hcompat : KeygenCompatLegacy cfg.ks cfg.w kb.rawDirA kb.rawDirB)
    (hevs : checkEventsCompat cfg.ks cfg.w evs₁Kg evs₁0 = true)
    (hexp : ExplainsKeygen cfg.interp CryptoGames.MLKEM.kyber1024KeyPair cfg.ks kb cfg.SN cfg.gN ssN visN evs₁Kg)
    (hHyps : ProjHyps cfg) (hM4 : 4 ≤ cfg.M)
    (hDepth : TraceDepthLe cfg.M (runTraceN cfg.ks ssN))
    (hVisDepth : ForwardProj.VisDepthOk cfg.M visN)
    (hRel : TraceRel cfg (runTraceN cfg.ks ssN)
      (runTrace (compRecordsReal cfg.interp' cfg.w) (padNetSteps cfg ++ ssN.map (projStep cfg))))
    (hpt_eq : cfg.gN.σ (runTraceN cfg.ks ssN).length 32 = ptBytes)
    (hpt_len32 : ptBytes.length ≠ 32) (hpt_len64 : ptBytes.length ≠ 64)
    (hcolKg : MemoCollisionOnKeygen cfg.interp cfg.ks cfg.SN cfg.gN
      (fun u => u.AttackerKnows (runTraceN cfg.ks ssN)) (runTraceN cfg.ks ssN) visN
      [randTerm (runTraceN cfg.ks ssN).length 32] [randTerm (runTraceN cfg.ks ssN).length 32]) :
    let r0 := compRecordsReal cfg.interp' cfg.w
    let ss0 := padNetSteps cfg ++ ssN.map (projStep cfg)
    let tr0 := runTrace r0 ss0
    let vis0 := visN.map (projVisEntry cfg)
    MemoCollisionOn cfg.interp' r0 cfg.S0 (projGhost cfg)
      (fun u => u.AttackerKnows tr0) tr0 vis0
      [randTerm tr0.length 32] [randTerm tr0.length 32] := by
  intro r0 ss0 tr0 vis0; let trN := runTraceN cfg.ks ssN
  have hNe0 : r0.alice ≠ r0.bob := by dsimp only [r0, compRecordsReal]; decide
  have hsetup0 : setupTrace r0 ≤ tr0 := runSteps_le ss0 (setupTrace r0)
  have hr_setup := traceRel_setup cfg r0 hcompat.1 hcompat.2.1 hNe0 rfl hcompat.2.2.2.2.1 hcompat.2.2.2.2.2.1 hM4
  obtain ⟨hbi_end, hpt_vis, hts_vis⟩ :=
    bsi_of_matchesEventsAtKeygen (cfg := cfg) hc hreal hHyps hM4 hcompat.1 hcompat.2.1
      hcompat.2.2.2.2.2.2.2.2.2.1 hsetup0 hexp.2.2.1 hDepth hVisDepth hexp.2.2.2.2 hr_setup
      hexp.2.2.2.1.2.2.1 (DY.Trace.le_refl _) (by dsimp only [tr0, runTrace, ss0]; rw [runSteps_append])
      (fun _ hu => hu) hevs (bsi_setup hc hHyps)
  have hlen_eq : tr0.length = trN.length := hRel.len_eq
  have hbase_le : baseTotal cfg.w.withOpk ≤ trN.length := hRel.base_le
  obtain ⟨x₁, hx₁_new, x₂, hx₂_terms, hne_sh, _, hx₁_pt, _, hbytes_eq⟩ := hcolKg
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hx₁_new
  rw [gamma'_randTerm_nz _ _ _ _ _ (by decide : (32 : Nat) ≠ 0)] at hx₁_new
  simp only [List.mem_singleton] at hx₁_new; subst hx₁_new; dsimp only at hne_sh hx₁_pt hbytes_eq
  have hx₁_in_pts : randTerm trN.length 32 ∈ plaintextTermsKg visN ++ [randTerm trN.length 32] :=
    List.mem_append_right _ (List.mem_singleton_self _)
  obtain ⟨hx₂_not_pt, hx₂_inj, hx₂_not_know⟩ := hx₁_pt hx₁_in_pts
  have hx₂_pre : x₂ ∈ (prefixTermsKeygen cfg.ks trN visN).flatMap (fun t => (gamma' cfg.interp cfg.SN cfg.gN t).memo) :=
    (List.mem_append.mp hx₂_terms).elim id fun hmem => by
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil] at hmem
      rw [gamma'_randTerm_nz _ _ _ _ _ (by decide : (32 : Nat) ≠ 0)] at hmem
      simp only [List.mem_singleton] at hmem; subst hmem; exact absurd hx₁_in_pts hx₂_not_pt
  obtain ⟨w_t, hw_mem, hx₂_in_w⟩ := List.mem_flatMap.mp hx₂_pre
  have hlen32 : x₂.2.2.length ≠ 32 := by rw [← hbytes_eq, hpt_eq]; exact hpt_len32
  have hlen64 : x₂.2.2.length ≠ 64 := by rw [← hbytes_eq, hpt_eq]; exact hpt_len64
  have hFill_end : ∀ u, u.AttackerKnows trN → MP cfg r0 trN tr0 vis0 u :=
    fun _ hu => memoInv_attackerKnows (DY.Trace.le_refl trN) hbi_end.1 hu
  obtain ⟨hs_x₂, hd_x₂, hf_x₂, hy₂_in⟩ : SafeTerm cfg x₂.1 ∧ termDepth x₂.1 ≤ cfg.M ∧
      FillAllowed cfg (·.AttackerKnows trN) x₂.1 ∧
      (projTerm cfg x₂.1, (gamma' cfg.interp' cfg.S0 (projGhost cfg) (projTerm cfg x₂.1)).shape, x₂.2.2) ∈
        (prefixTerms r0 tr0 vis0).flatMap fun w => (gamma' cfg.interp' cfg.S0 (projGhost cfg) w).memo := by
    unfold prefixTermsKeygen principalTermsKeygen at hw_mem
    rcases List.mem_append.mp hw_mem with hprin | hpt_m
    · rcases List.mem_append.mp hprin with hss_m | hsec_m
      · rcases List.mem_append.mp hss_m with hsend_m | hst_m
        · obtain ⟨v, hv_f, ht_v⟩ := List.mem_flatMap.mp hsend_m; rw [List.mem_filter] at hv_f
          have hts := hts_vis v hv_f.1 w_t ht_v
          refine memoProjects_of_projMemo hc hHyps (DY.Trace.le_refl trN) hFill_end w_t ?_ hts.1 ((hVisDepth v hv_f.1).1 w_t ht_v) hts.2.2.1 x₂ hx₂_in_w hx₂_inj hx₂_not_know hlen32 hlen64
          intro y hy _ _; refine List.mem_flatMap.mpr ⟨projTerm cfg w_t, ?_, hy⟩
          unfold prefixTerms principalTerms
          refine List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
            (List.mem_flatMap.mpr ⟨projVisEntry cfg v, ?_, List.mem_map.mpr ⟨w_t, ht_v, rfl⟩⟩)))
          rw [List.mem_filter]; exact ⟨List.mem_map.mpr ⟨v, hv_f.1, rfl⟩, by simpa [projVisEntry] using hv_f.2⟩
        · obtain ⟨ls, hls_in, rfl⟩ := List.mem_map.mp hst_m; obtain ⟨i, _, hget⟩ := List.mem_filterMap.mp hls_in
          obtain ⟨f, hf_in, hx₂_f⟩ := serialize_localTR_memo_fields cfg.interp cfg.SN cfg.gN ls hx₂_in_w hx₂_inj
          exact stored_trState_fields_mp hc hHyps hNe0 hsetup0 hRel (DY.Trace.le_refl trN) (DY.Trace.le_refl tr0)
            hDepth hbi_end.1 hget hf_in x₂ hx₂_f hx₂_inj hx₂_not_know hlen32 hlen64
      · obtain ⟨i, _, hi⟩ := List.mem_filterMap.mp hsec_m
        cases hget : trN.getLocalStateAt PQXDHState i with
        | none => rw [hget] at hi; cases hi
        | some ls =>
          rw [hget] at hi; injection hi with hser; subst hser
          exact pqSt_sk_mp hHyps hRel hget x₂ (serialize_pqxdh_memo_elim cfg.interp cfg.SN cfg.gN ls hx₂_in_w hx₂_inj) hx₂_inj hx₂_not_know hlen32 hlen64
    · exfalso; obtain ⟨v, hv_f, ht_v⟩ := List.mem_flatMap.mp hpt_m; rw [List.mem_filter] at hv_f
      obtain ⟨ts, rfl, _⟩ := hpt_vis v hv_f.1 (beq_iff_eq.mp hv_f.2) w_t ht_v
      rw [gamma'_randTerm_nz _ _ _ _ _ (by decide : (32 : Nat) ≠ 0)] at hx₂_in_w
      simp only [List.mem_singleton] at hx₂_in_w
      exact hx₂_not_pt (List.mem_append_left _ ((congrArg Prod.fst hx₂_in_w) ▸ hpt_m))
  have hnot11 : (trN.length, 32) ≠ (11, 64) ∧ (trN.length, 32) ≠ (16, 64) ∧ (trN.length, 32) ≠ (17, 64) :=
    ⟨fun h => by injection h; omega, fun h => by injection h; omega, fun h => by injection h; omega⟩
  have hσ0 : (projGhost cfg).σ tr0.length 32 = cfg.gN.σ trN.length 32 := by
    rw [hlen_eq]; simp only [projGhost, hnot11.1, hnot11.2.1, hnot11.2.2, ↓reduceIte]
  let y₁ : MemoE := (randTerm tr0.length 32, randTerm tr0.length 32, cfg.gN.σ trN.length 32)
  let y₂ : MemoE := (projTerm cfg x₂.1, (gamma' cfg.interp' cfg.S0 (projGhost cfg) (projTerm cfg x₂.1)).shape, x₂.2.2)
  have hy₂_not_pt : y₂.1 ∉ plaintextTerms vis0 ++ [randTerm tr0.length 32] := by
    intro hy₂_pt
    rcases List.mem_append.mp hy₂_pt with hvis0_pt | hnew0_pt
    · obtain ⟨v0, hv0_f, ht0_v⟩ := List.mem_flatMap.mp hvis0_pt; rw [List.mem_filter] at hv0_f
      obtain ⟨v, hv_in, rfl⟩ := List.mem_map.mp hv0_f.1; obtain ⟨t, ht_in, ht_proj⟩ := List.mem_map.mp ht0_v
      have hvk : v.kind = .pt := beq_iff_eq.mp hv0_f.2
      obtain ⟨ts, rfl, hge_ts⟩ := hpt_vis v hv_in hvk t ht_in
      have hx₂_eq_t : x₂.1 = randTerm ts 32 := projTerm_inj cfg (by omega) hs_x₂ hd_x₂
        (safeTerm_randTerm_ge cfg hge_ts) (by unfold randTerm; rw [termDepth_rand]; omega) ht_proj.symm
      exact hx₂_not_pt (List.mem_append_left _ (List.mem_flatMap.mpr ⟨v, by rw [List.mem_filter]; exact ⟨hv_in, by simp [hvk]⟩, hx₂_eq_t ▸ ht_in⟩))
    · simp only [List.mem_singleton] at hnew0_pt
      have hx₂1_eq : x₂.1 = randTerm trN.length 32 := projTerm_inj cfg (by omega) hs_x₂ hd_x₂
        (safeTerm_randTerm_ge cfg hbase_le) (by unfold randTerm; rw [termDepth_rand]; omega)
        (hnew0_pt.trans (by rw [projTerm_randTerm, hlen_eq]))
      exact hx₂_not_pt (List.mem_append_right _ (by dsimp only [trN] at hx₂1_eq; simp [hx₂1_eq]))
  refine ⟨y₁, ?_, y₂, List.mem_append_left _ hy₂_in, ?_, Or.inl (assumedInjective_randTerm_nz _ 32 (by decide)), ?_, fun h => absurd h hy₂_not_pt, hbytes_eq⟩
  · simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [gamma'_randTerm_nz _ _ _ _ _ (by decide : (32 : Nat) ≠ 0), hσ0]; exact List.mem_singleton_self _
  · intro hsh_eq
    have hx₂1_eq : x₂.1 = randTerm trN.length 32 := projTerm_inj cfg (by omega) hs_x₂ hd_x₂
      (safeTerm_randTerm_ge cfg hbase_le) (by unfold randTerm; rw [termDepth_rand]; omega)
      ((gamma'_shape_eq_rand_imp _ _ _ _ hsh_eq.symm).trans (by rw [projTerm_randTerm, hlen_eq]))
    have hself := (memo_entry_self cfg.interp cfg.SN cfg.gN w_t x₂ hx₂_in_w).1
    rw [hx₂1_eq, gamma'_randTerm_nz _ _ _ _ _ (by decide : (32 : Nat) ≠ 0)] at hself; exact hne_sh hself.symm
  · intro _
    refine ⟨hy₂_not_pt, assumedInjective_projTerm cfg hRel.extra_known hx₂_not_know hx₂_inj, fun hk0 => ?_⟩
    have hkN := traceRel_attackerKnows_bwd (by omega) hRel hk0
    rw [unprojTerm_projTerm cfg _ (by omega) x₂.1 hs_x₂ hd_x₂ hf_x₂] at hkN; exact hx₂_not_know hkN

/-- **Block 2 Core Theorem (`.send` Memo-Collision Projection, Unconditional Across All 31 Bugs):**
If `ev.input` on a `.send` event has length `∉ {32, 64}` and `(gN, ssN, visN)` explains `evs₁Kg`
(compatible with `evs₁0`), then a keygen `MemoCollisionOnKeygen` on `ptEntryAtKg (runTraceN ks ssN)`
projects directly to a legacy `MemoCollisionOn` on `ptEntryAt (runTrace r0 ss0)` under
`(projGhost cfg, ss0, vis0)`. -/
theorem memoCollisionOnKeygen_send_to_legacy {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {kb : KeygenBoot Rel ks} {gN : Ghost} {ssN : List Step} {visN : List VisEntry}
    {evs₁Kg : List CliEventKg} {evs₁0 : List CliEvent} {M : Nat} {ptBytes : HwBytes}
    (hc : ExternContractsHoldKeygen interp) (hreal : RealPrimsMatchKg interp)
    (hcompat : KeygenCompatLegacy ks w kb.rawDirA kb.rawDirB)
    (hevs : checkEventsCompat ks w evs₁Kg evs₁0 = true)
    (hexp : ExplainsKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks kb (realOpaqueSem interp)
      gN ssN visN evs₁Kg)
    (hp : ProjectedExplainsAt M interp ks w gN ssN visN evs₁0)
    (hpt_eq : gN.σ (runTraceN ks ssN).length 32 = ptBytes)
    (hpt_len32 : ptBytes.length ≠ 32) (hpt_len64 : ptBytes.length ≠ 64)
    (hcolKg : MemoCollisionOnKeygen interp ks (realOpaqueSem interp) gN
      (fun u => u.AttackerKnows (runTraceN ks ssN)) (runTraceN ks ssN) visN
      [randTerm (runTraceN ks ssN).length 32] [randTerm (runTraceN ks ssN).length 32]) :
    let cfg : ProjCfg := ⟨interp, ks, w, gN, M⟩
    let r0 := compRecordsReal cfg.interp' w
    let ss0 := padNetSteps cfg ++ ssN.map (projStep cfg)
    let tr0 := runTrace r0 ss0
    let vis0 := visN.map (projVisEntry cfg)
    MemoCollisionOn cfg.interp' r0 cfg.S0 (projGhost cfg)
      (fun u => u.AttackerKnows tr0) tr0 vis0
      [randTerm tr0.length 32] [randTerm tr0.length 32] :=
  memoCollisionOnKeygen_send_to_legacy_core ⟨interp, ks, w, gN, M⟩ hc hreal hcompat hevs hexp
    hp.hHyps hp.hM4 hp.hDepth
    (fun _ hv => ⟨fun _ ht => Nat.le_trans (visEntry_term_depth hv ht) hp.hVisDepth,
      fun _ hl _ hek => Nat.le_trans (StepSim.visEntry_preKeyInner_depth hv hl hek) hp.hVisDepth⟩)
    hp.hRel hpt_eq hpt_len32 hpt_len64 hcolKg

/-- Direct refutation of `NextEventCollidesKeygen` on `.send` whenever legacy `MemoCollisionOn` is
known to be false on the projected `(projGhost cfg, ss0, vis0)`. -/
theorem not_nextEventCollidesKeygen_send_of_legacy_noMemo {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {ks : KeygenSetup} {w : PQXDHSpqrSetup}
    {kb : KeygenBoot Rel ks} {gN : Ghost} {ssN : List Step} {visN : List VisEntry}
    {evs₁Kg : List CliEventKg} {evs₁0 : List CliEvent} {ev : RunEvent}
    {peer : CryptoVerification.SignalSession.Address}
    (hc : ExternContractsHoldKeygen interp) (hreal : RealPrimsMatchKg interp)
    (hcompat : KeygenCompatLegacy ks w kb.rawDirA kb.rawDirB)
    (hevs : checkEventsCompat ks w evs₁Kg evs₁0 = true)
    (hcmd : ev.cmd = .send peer)
    (hpt_len32 : ev.input.length ≠ 32) (hpt_len64 : ev.input.length ≠ 64)
    (hexp : ExplainsKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks kb (realOpaqueSem interp)
      gN ssN visN evs₁Kg)
    (hnoMemo : ∀ (interp' : ExternInterpretation) (r0 : ProtocolSetup)
      (S : OpaqueSymbolSemantics) (g0 : Ghost) (ss0 : List Step) (vis0 : List VisEntry),
      CliSetupMatchesRealPinned w (interp', realCliHooks) r0 → RealSpqrMatch S →
      Explains interp' r0 S g0 ss0 vis0 evs₁0 → g0.σ (runTrace r0 ss0).length 32 = ev.input →
      ¬ MemoCollisionOn interp' r0 S g0 (fun u => u.AttackerKnows (runTrace r0 ss0))
          (runTrace r0 ss0) vis0 [randTerm (runTrace r0 ss0).length 32]
          [randTerm (runTrace r0 ss0).length 32]) :
    ¬ NextEventCollidesKeygen interp CryptoGames.MLKEM.kyber1024KeyPair ks kb
      (realOpaqueSem interp) gN ssN visN evs₁Kg ev := by
  intro hnext; unfold NextEventCollidesKeygen at hnext; rw [hcmd] at hnext
  obtain ⟨⟨_, hmap⟩, hcol_all⟩ := hnext
  have hcol_gN := hcol_all gN ⟨rfl, visN, hexp⟩
  simp only [ptEntryAtKg, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hmap
  have hpt_eq : gN.σ (runTraceN ks ssN).length 32 = ev.input := by
    rw [← hmap]; unfold gamma; rw [gamma'_randTerm_nz _ _ _ _ _ (by decide : (32 : Nat) ≠ 0)]
  obtain ⟨M, hp⟩ := explainsKeygen_to_legacy hc hreal hcompat hevs hexp
  have hcol0 := memoCollisionOnKeygen_send_to_legacy hc hreal hcompat hevs hexp hp hpt_eq hpt_len32 hpt_len64 hcol_gN
  have hσ0 : (projGhost ⟨interp, ks, w, gN, M⟩).σ
      (runTrace (compRecordsReal (ProjCfg.interp' ⟨interp, ks, w, gN, M⟩) w)
        (padNetSteps ⟨interp, ks, w, gN, M⟩ ++ ssN.map (projStep ⟨interp, ks, w, gN, M⟩))).length 32 = ev.input := by
    rw [hp.hRel.len_eq]
    have hnot : ((runTraceN ks ssN).length, 32) ≠ (11, 64) ∧ ((runTraceN ks ssN).length, 32) ≠ (16, 64) ∧
        ((runTraceN ks ssN).length, 32) ≠ (17, 64) :=
      ⟨fun h => by injection h; omega, fun h => by injection h; omega, fun h => by injection h; omega⟩
    simp only [projGhost, hnot.1, hnot.2.1, hnot.2.2, ↓reduceIte]; exact hpt_eq
  exact hnoMemo _ _ _ _ _ _ (cliSetupMatchesRealPinned_of_keygen hc hreal hcompat)
    (realSpqrMatch_bridgeSem interp ks) hp.hExp0 hσ0 hcol0

end BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SendRecvNoCol
