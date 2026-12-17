/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Binary.KeepOpk.NodesDag
public import BugInjection.Proofs.Spec.SyntheticKeepOpk.RecvNoCollision.CleanPrefix
import BugInjection.Proofs.Binary.NodesCommon
import BugInjection.Proofs.Binary.NodesDagShiftKit
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.PtTrunc8
import BugInjection.Proofs.Spec.SyntheticKeepOpk.NoFullExplains.PtSymKem
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic

/-!
# Clean-Prefix Send & PreKey-Start Non-Collision Helpers for `KeepOpkCli` (`NodesHelper.lean`)

Provides the `SignalSessionSecure` non-collision helpers consumed by `KeepOpk/Nodes.lean`:
1. `not_memoCollisionOn_send_real`: single-ghost `.send` non-collision matching
   `ShiftLift.noCollisionFromKg_send_of_legacy` for `ev 1` and `ev 4`.
2. `stepsNetSafe_ssClean`, `ssClean_clean_bool`, `trClean2_mhOpk_at`, and
   `strictShiftSafe_and_macLenOk_cleanPreKeyRep_{2,5}`.
3. `not_bobStartCollidesKeygen_2` and `not_bobStartCollidesKeygen_5`: full M1/M2/M3
   `BobSessionStartCollidesOrImplicitRejectsOnKeygen` refutations using `KeepOpk.NodesDag`,
   `NodesDagShiftKit`, and `SyntheticKeepOpk.RecvNoCollision.MemoCheck`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 400000

namespace Symbolic.BugInjection.Disproofs.Impl.KeepOpk.NodesHelper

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
open CryptoVerification.SignalSession (Inputs Outcome)
open DY (Bytes ExecTrace Trace ExecTraceTypes TraceEntryHas)
open DY.DiffieHellman (dhPk)
open DY.PQKem (kemPk kemEncap)
open DY.Spqr (spqrInit spqrSend zeroKey)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY.Libsignal.PQXDH (PQXDHState serializedIk agree pqxdhIkm pqxdhKdf)
open DY.Libsignal.PQXDH.Refinement (PreKeyFields)
open DY.Libsignal.TripleRatchet
  (TRState TRSignalMsg RecvChain createChain kdfCk trMsgKeys computeMac parseTrSignalMsg spqrA2B)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup OpaqueSymbolSemantics Ghost Step VisEntry PreKeyRep TrialCtx
   MemoCollisionOn Explains gamma gamma' pubBytes randTerm runTrace secretBytes
   honestSaltsOf plaintextTerms prefixTerms principalTerms storedStates storedSecrets
   bobTrials trialTerms KyberMismatchOn)
open DY.Libsignal.Composed.Refinement.Cli (RealPrimsMatch RealSpqrMatch realCliHooks)
open DY.Libsignal.Composed.Refinement.Keygen
  (BobSessionStartCollidesOrImplicitRejectsOnKeygen ExternContractsHoldKeygen KeygenBoot
   KeygenPublicMatches MacTagForgeryOrCollisionKg RealPrimsMatchKg TrialCtxKg
   bobTrialsKeygen honestSaltsOfKeygen keygenLrKyberSeed plaintextTermsKg prefixTermsKeygen
   principalTermsKeygen realOpaqueSem runTraceN storedStatesN trialTermsKg)
open Symbolic.BugInjection (cliCompShape fillFresh)
open Symbolic.BugInjection.Synthetic.Witnesses.KeepOpkCli (keygenSetup)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf
  (CliSetupMatchesRealPinned compRecordsReal)
open Symbolic.Proofs.Tests.Shared.Composed.Runs
  (rnd encMsg encSig encSt parse_encMsg createChain_comm NetE aliceOutOpk aliceOutOpt
   aliceTrOpk aliceTrOpt aliceSt)
open Symbolic.Proofs.Tests.Shared.Composed.HonestSession
  (ikA ikB spkB pqskB opkB mhOpk oOpk keysOpk dhsAOpk stA0Opk key0Opk
   dhsB1Opk cB'Opk t4Opk t5Opk t7Opk t4Opk_length t5Opk_length t7Opk_length)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.PtTrunc8
  (prefixTerms_trunc8OK)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RealSetup (keepOpkCompFitsRealPinned)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.NoFullExplains.PtSymKem
  (prefixTerms_symKemOK)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.WitnessParse
  (w0 trace0 ev ev1In_eq ev4In_eq p2 p5)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanTrace
  (ValidCoinLens append_len le_append_of_le at?_mono at?_append_at at?_append_of_lt
   at?_append_self_proj cleanCallSteps ssClean s0Clean s1Clean s2Clean s3Clean s4Clean
   pt0Clean coins0Clean key0Clean pqm0Clean stA1Clean m0Clean trClean2 key0Clean_eq
   stB1Clean trClean3 o2Clean keys2Clean dhsA2Clean stA2_0Clean trClean4
   pt1Clean coins1Clean key1Opk key1Clean pqm1Clean stA2_1Clean m1Clean trClean5 key1Clean_eq
   encTrGen encTrGen_le runTrace_ssClean_eqs honestSaltsOf_2 honestSaltsOf_5
   storedStatesClean2 storedStatesClean5 storedStates_2 storedStates_5
   storedSecretsOpk storedSecrets_2 storedSecrets_5
   cleanPreKeyRep bobCtx2 bobCtx5 bobTrials_2 bobTrials_5)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanVis
  (visClean sendTerms_visClean_2 sendTerms_visClean_5
   plaintextTerms_visClean_2 plaintextTerms_visClean_5)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.CleanGhost
  (r_facts_of_fit setupRandomsAt_of_fit gClean
   gClean_sigma_lt26 gClean_sigma_35 gClean_sigma_61
   not_kyberMismatchOn_2 not_kyberMismatchOn_5)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.DagData
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.DagDataReal (dagBytesReal)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.DagDefs (dagShape)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.DagDefsReal
  (SafeMemoR safeMemoR_plaintext safeMemoR_toSafeMemo2R safeMemoR_trialTerms)
open Symbolic.BugInjection.Proofs.SyntheticKeepOpk.RecvNoCollision.MemoCheck
  (KoSafeMemoR SetupDag setupDag_of_fit SessIds sess1Ids sess2Ids SessionDag session1Dag_of_m0
   StB1Dag stB1Dag_of_s1 stB1Clean_sm2 session2Dag_of_m1 safeMemoR_of_trialRowOk)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (KeygenCompatLegacy baseLen bridgeSem patchInterpForKeygen
   cliSetupMatchesRealPinned_of_keygen realSpqrMatch_bridgeSem)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore
  (DhNormalized transparent_randTerm shiftGhost shiftTerm shiftTRSignalMsg)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftTrace
  (shiftLocalTR shiftStep shiftVisEntry shiftTraceRel_storedStates)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe
  (IsCleanShiftStep MacLenOk StepsNetSafe StrictShiftSafe
   macLenOk_computeMac shiftTerm_parseTrSignalMsg_of_macLenOk)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftMemo
  (shiftExtraLeavesKg storedSecretsKg_decomp)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol
  (shiftPreKeyRep shiftTrialCtx isCleanShiftStep_of_bool shift_context_of_explains
   bobTrialsKeygen_eq_map_shift trialTermsKg_eq_map_shift not_kyberMismatchOnKeygen_of_shift)
open BugInjection.Proofs.Binary.NodesCommon
  (hasInfix hasInfix_of_isInfix nonRandom_assumedInjective_lt8 not_memoCollisionOn_send_of_rand)
open BugInjection.Proofs.Binary.NodesShiftReadyCommon
  (ShiftTermReady filter_vis_flatMap_shift_local shiftTermReady_mono
   shiftBaseOk_of_shiftMemoTermOk shiftTermReady_rand shiftTermReady_rand_32
   shiftTermReady_lit shiftTermReady_concat shiftTermReady_dhPk shiftTermReady_agree_dhPk
   shiftTermReady_sym shiftTermReady_kemPk_16 shiftTermReady_kemEncap shiftTermReady_trWire
   shiftTermReady_spqrInit shiftTermReady_spqrSend shiftTermReady_spqrRecvSt
   shiftTermReady_kdfCk shiftTermReady_createChain_dhPk shiftTermReady_trMsgKeys
   shiftTermReady_computeMac shiftTermReady_pqxdhKdf shiftTermReady_serializedIk
   shiftTermReady_trStateProxyRoots_oneRecv)
open BugInjection.Proofs.Binary.NodesDagShiftKit (shiftTermReady_trialTerms)
open Symbolic.BugInjection.Disproofs.Impl.KeepOpk.NodesDag
  (dhSkSubterms_storedSecretsOpk ko_extraLeaves_ok not_memoCollisionOnKeygen_of_safeEntryKg
   safeEntryKg_of_shiftTermReady serialize_pqxdh_extra_safeEntryKg dhPk_dag_hit
   safeEntryKg_shiftLocalTR_of_sm2)

attribute [local irreducible] ev

noncomputable abbrev koInterp' (interp : ExternInterpretation) : ExternInterpretation :=
  patchInterpForKeygen interp w0 (keygenLrKyberSeed keygenSetup.coinsB)

noncomputable abbrev koR0 (interp : ExternInterpretation) : ProtocolSetup :=
  compRecordsReal (koInterp' interp) w0

noncomputable abbrev koS0 (interp : ExternInterpretation) : OpaqueSymbolSemantics :=
  bridgeSem interp keygenSetup

noncomputable abbrev koG0 (interp : ExternInterpretation) (cls : Nat → Nat) : Ghost :=
  gClean (koR0 interp) cls

/-! ## 1. Single-Ghost `.send` Non-Collision for `ShiftLift.noCollisionFromKg_send_of_legacy` -/

private def keepOpkSendInputsValid : Bool :=
  let tr := Symbolic.BugInjection.Synthetic.Witnesses.KeepOpkCli.trace
  tr.all fun e => match e with
    | .env _ => true
    | .run ev => match ev.cmd with
      | .send _ => decide (0 < ev.input.length ∧ ev.input.length < 8) &&
        tr.all fun e2 => match e2 with | .env _ => true | .run rEv => !(hasInfix ev.input rEv.coins)
      | _ => true

private theorem keepOpkSendInputsValid_eq_true : keepOpkSendInputsValid = true := by decide +kernel

private theorem keepOpk_send_input_facts
    {evs₁ : List CliEvent} {ev : RunEvent} {evs₂ : List CliEvent}
    (hsplit : Symbolic.BugInjection.Synthetic.Witnesses.KeepOpkCli.trace = evs₁ ++ .run ev :: evs₂)
    (hsend : ∃ peer, ev.cmd = .send peer) :
    (0 < ev.input.length ∧ ev.input.length < 8) ∧
      ∀ rEv, .run rEv ∈ evs₁ → ¬ (ev.input <:+: rEv.coins) := by
  obtain ⟨peer, hcmd⟩ := hsend
  have hv := List.all_eq_true.mp keepOpkSendInputsValid_eq_true (.run ev)
    (hsplit ▸ List.mem_append_right _ List.mem_cons_self)
  dsimp only at hv; rw [hcmd] at hv; dsimp only at hv; rw [Bool.and_eq_true] at hv
  refine ⟨of_decide_eq_true hv.1, fun rEv hrEv hinf => ?_⟩
  have hc := List.all_eq_true.mp hv.2 (.run rEv) (hsplit ▸ List.mem_append_left _ hrEv)
  dsimp only at hc; rw [hasInfix_of_isInfix hinf] at hc; cases hc

/-- Single-ghost `.send` non-collision matching `ShiftLift.noCollisionFromKg_send_of_legacy`. -/
theorem not_memoCollisionOn_send_real
    {evs₁ : List CliEvent} {ev : RunEvent} {evs₂ : List CliEvent}
    (hsplit : Symbolic.BugInjection.Synthetic.Witnesses.KeepOpkCli.trace = evs₁ ++ .run ev :: evs₂)
    (hsend : ∃ peer, ev.cmd = .send peer)
    (interp' : ExternInterpretation) (r0 : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g0 : Ghost) (ss0 : List Step) (vis0 : List VisEntry)
    (hfit : CliSetupMatchesRealPinned Symbolic.BugInjection.Synthetic.Witnesses.KeepOpkCli.setup
      (interp', realCliHooks) r0)
    (_hSpqr : RealSpqrMatch S)
    (hex : Explains interp' r0 S g0 ss0 vis0 evs₁)
    (hσ : g0.σ (runTrace r0 ss0).length 32 = ev.input) :
    ¬ MemoCollisionOn interp' r0 S g0 (fun u => u.AttackerKnows (runTrace r0 ss0))
        (runTrace r0 ss0) vis0 [randTerm (runTrace r0 ss0).length 32]
        [randTerm (runTrace r0 ss0).length 32] := by
  have hfit' : keepOpkCompFitsRealPinned (interp', realCliHooks) r0 := hfit
  obtain ⟨⟨hlen_pos, hlen_lt8⟩, hno_infix⟩ := keepOpk_send_input_facts hsplit hsend
  exact not_memoCollisionOn_send_of_rand hfit'.1.1.1 hex (by omega) hno_infix hσ
    fun _ ht₀ u sh hmemo hinj hnk hgam hss32 =>
      have hsk := hgam ▸ prefixTerms_symKemOK hfit' hsplit hex ht₀ (u, sh, ev.input) hmemo
      nonRandom_assumedInjective_lt8 hfit'.1.2.1.1 hfit'.1.2.2 S g0 (runTrace r0 ss0) u sh
        hinj hnk hss32 (hgam ▸ prefixTerms_trunc8OK hex ht₀ (u, sh, ev.input) hmemo)
        hsk.1 hsk.2.1 hsk.2.2 (hgam ▸ hlen_pos) (hgam ▸ hlen_lt8)

/-! ## 2. Clean-Schedule Properties, `mhOpk` Lookups, and Post-Setup `PQXDHState` Absence -/

theorem stepsNetSafe_ssClean (cls : Nat → Nat) (k : Nat) :
    StepsNetSafe (ssClean cls k) := fun s hs _ hnet => by
  have hm := List.mem_of_mem_take hs
  simp only [cleanCallSteps, s0Clean, s1Clean, s2Clean, s3Clean, s4Clean,
    List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl <;> cases hnet

theorem ssClean_clean_bool (cls : Nat → Nat) (k : Nat) :
    ∀ s ∈ ssClean cls k, IsCleanShiftStep s := fun s hs => by
  have hm := List.mem_of_mem_take hs
  simp only [cleanCallSteps, s0Clean, s1Clean, s2Clean, s3Clean, s4Clean,
    List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl <;> exact isCleanShiftStep_of_bool rfl

theorem trClean2_mhOpk_at (cls : Nat → Nat) :
    (trClean2 cls).getMessageSentAt mhOpk.ek = some (cleanPreKeyRep cls 2).ek ∧
    (trClean2 cls).getMessageSentAt mhOpk.ct = some (cleanPreKeyRep cls 2).ct ∧
    (trClean2 cls).getMessageSentAt mhOpk.msg = some (cleanPreKeyRep cls 2).msg := by
  have h5_2 : t5Opk ≤ trClean2 cls := encTrGen_le _ _ _ _ _ _
  have hek : (trClean2 cls).at? 29 = some (NetE oOpk.ek) := at?_mono h5_2 (by
    dsimp only [t5Opk, aliceTrOpk, aliceTrOpt]
    exact at?_mono (le_append_of_le (le_append_of_le (le_append_of_le (le_append_of_le
      (Trace.append_le _ _) _) _) _) _)
      (at?_append_at _ _ (by simp only [append_len, t4Opk_length])))
  have hct : (trClean2 cls).at? 30 = some (NetE oOpk.ct) := at?_mono h5_2 (by
    dsimp only [t5Opk, aliceTrOpk, aliceTrOpt]
    exact at?_mono (le_append_of_le (le_append_of_le (le_append_of_le
      (Trace.append_le _ _) _) _) _)
      (at?_append_at _ _ (by simp only [append_len, t4Opk_length])))
  have hmsg : (trClean2 cls).at? 41 = some (NetE (m0Clean cls)) := by
    dsimp only [trClean2, encTrGen, m0Clean]
    rw [show rnd t5Opk.length 32 = pt0Clean by rw [t5Opk_length]; rfl,
      show rnd (t5Opk.length + 1) (cls 0) = coins0Clean cls by rw [t5Opk_length]; rfl]
    exact at?_append_at _ _ (by simp only [append_len, t5Opk_length])
  exact ⟨by change (trClean2 cls).getMessageSentAt 29 = some oOpk.ek; simp [DY.Trace.getMessageSentAt_eq_1, hek],
    by change (trClean2 cls).getMessageSentAt 30 = some oOpk.ct; simp [DY.Trace.getMessageSentAt_eq_1, hct],
    by change (trClean2 cls).getMessageSentAt 41 = some (m0Clean cls); simp [DY.Trace.getMessageSentAt_eq_1, hmsg]⟩

private theorem getLocalStateAt_pq_append_non {E1 : Type} [ExecTraceTypes.Has E1]
    (tr : ExecTrace) (e : E1) {i : Nat}
    (hnone : (TraceEntryHas.proj (TraceEntryHas.inj e : ExecTrace.Entry) :
      Option (DY.PersistentGlobalState.State.ExecEntryT
        (DY.PersistentLocalState.LocalState PQXDHState))) = none)
    (h : tr.getLocalStateAt PQXDHState i = none) :
    DY.ExecTrace.getLocalStateAt PQXDHState (tr.append e) i = none := by
  unfold DY.ExecTrace.getLocalStateAt at h ⊢
  by_cases hlt : i < tr.length
  · rw [at?_append_of_lt tr e hlt]; exact h
  · by_cases heq : i = tr.length
    · subst heq; rw [at?_append_self_proj, hnone]; rfl
    · have hge : ¬ (i < (tr.append e).length) := by rw [append_len]; omega
      simp only [Trace.at?, hge, ↓reduceDIte, Option.map_none]

private theorem getLocalStateAt_pq_encTrGen (tr : ExecTrace) (me : DY.Participant)
    (stH cl : Nat) (st : TRState) (pq : Bytes) {i : Nat}
    (h : tr.getLocalStateAt PQXDHState i = none) :
    (encTrGen tr me stH cl st pq).getLocalStateAt PQXDHState i = none := by
  unfold encTrGen; dsimp only
  iterate 7 refine getLocalStateAt_pq_append_non _ _ rfl ?_
  exact h

private theorem getLocalStateAt_pq_aliceTrOpt (tr : ExecTrace) (a b : DY.Participant)
    (ikA' ikBPk spkPk pqPk : Bytes) (opkPk : Option Bytes) {i : Nat}
    (h : tr.getLocalStateAt PQXDHState i = none) :
    (aliceTrOpt tr a b ikA' ikBPk spkPk pqPk opkPk).getLocalStateAt PQXDHState i = none := by
  unfold aliceTrOpt; dsimp only
  iterate 9 refine getLocalStateAt_pq_append_non _ _ rfl ?_
  exact h

private theorem noPostPqSt_trClean2 (cls : Nat → Nat) :
    ∀ i, 26 ≤ i → (trClean2 cls).getLocalStateAt PQXDHState i = none := fun i hi =>
  getLocalStateAt_pq_encTrGen _ _ _ _ _ _ (getLocalStateAt_pq_aliceTrOpt _ _ _ _ _ _ _ _ (by
    have hge : ¬ (i < t4Opk.length) := by rw [t4Opk_length]; omega
    unfold DY.ExecTrace.getLocalStateAt; simp only [Trace.at?, hge, ↓reduceDIte, Option.map_none]))

private theorem noPostPqSt_trClean5 (cls : Nat → Nat) :
    ∀ i, 26 ≤ i → (trClean5 cls).getLocalStateAt PQXDHState i = none := fun i hi => by
  refine getLocalStateAt_pq_encTrGen _ _ _ _ _ _ (getLocalStateAt_pq_aliceTrOpt _ _ _ _ _ _ _ _ ?_)
  dsimp only [trClean3]; iterate 10 refine getLocalStateAt_pq_append_non _ _ rfl ?_
  exact noPostPqSt_trClean2 cls i hi

/-! ## 3. Honest DH Secret Sets `P2` / `P5`, DAG Hits, and `ShiftTermReady` Instances -/

private def P2 (b : Bytes) : Prop :=
  b = ikA ∨ b = ikB ∨ b = spkB ∨ b = opkB ∨ b = rnd 26 32 ∨ b = rnd 28 32

private def P5 (b : Bytes) : Prop :=
  P2 b ∨ b = rnd 42 32 ∨ b = rnd 52 32 ∨ b = rnd 54 32

private theorem p2_dag_hit {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {cls : Nat → Nat} {pts : List Bytes}
    (sd : SetupDag interp S g pts)
    (s1 : SessionDag interp S g pts sess1Ids oOpk dhsAOpk stA0Opk (stA1Clean cls)
      (coins0Clean cls) (key0Clean cls) key0Opk (pqm0Clean cls) pt0Clean (m0Clean cls)) :
    ∀ b, P2 b → ∃ id < dagSize, dagShape dagOp dagSize id = dhPk b ∧
      pubBytes interp (gamma interp S g b) = dagBytesReal id ∧ (dagOp id).isAI = true := by
  intro b hb; rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact dhPk_dag_hit (s := id_ikA) (id := id_ikAPk) (by decide) (by decide) rfl rfl sd.ikAPk
  · exact dhPk_dag_hit (s := id_ikB) (id := id_ikBPk) (by decide) (by decide) rfl rfl sd.ikBPk
  · exact dhPk_dag_hit (s := id_spkB) (id := id_spkBPk) (by decide) (by decide) rfl rfl sd.spkBPk
  · exact dhPk_dag_hit (s := id_opkB) (id := id_opkBPk) (by decide) (by decide) rfl rfl sd.opkBPk
  · exact dhPk_dag_hit (s := id_s1_ek) (id := id_s1_ekPk) (by decide) (by decide) rfl rfl s1.ekPk_raw
  · exact dhPk_dag_hit (s := id_s1_dhsA) (id := id_s1_dhsAPk) (by decide) (by decide) rfl rfl s1.dhsAPk

private theorem p5_dag_hit {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {cls : Nat → Nat} {pts : List Bytes}
    (sd : SetupDag interp S g pts)
    (s1 : SessionDag interp S g pts sess1Ids oOpk dhsAOpk stA0Opk (stA1Clean cls)
      (coins0Clean cls) (key0Clean cls) key0Opk (pqm0Clean cls) pt0Clean (m0Clean cls))
    (sb1 : StB1Dag interp S g cls pts)
    (s2 : SessionDag interp S g pts sess2Ids o2Clean dhsA2Clean stA2_0Clean (stA2_1Clean cls)
      (coins1Clean cls) (key1Clean cls) key1Opk (pqm1Clean cls) pt1Clean (m1Clean cls)) :
    ∀ b, P5 b → ∃ id < dagSize, dagShape dagOp dagSize id = dhPk b ∧
      pubBytes interp (gamma interp S g b) = dagBytesReal id ∧ (dagOp id).isAI = true := by
  intro b hb; rcases hb with h2 | rfl | rfl | rfl
  · exact p2_dag_hit sd s1 b h2
  · exact dhPk_dag_hit (s := id_dhsB1) (id := id_dhsB1Pk) (by decide) (by decide) rfl rfl sb1.dhsB1Pk
  · exact dhPk_dag_hit (s := id_s2_ek) (id := id_s2_ekPk) (by decide) (by decide) rfl rfl s2.ekPk_raw
  · exact dhPk_dag_hit (s := id_s2_dhsA) (id := id_s2_dhsAPk) (by decide) (by decide) rfl rfl s2.dhsAPk

private structure RdyAliceOpk (P : Bytes → Prop)
    (o : DY.Libsignal.PQXDH.AliceHandshakeOut) (st0 : TRState) (coins key keyC pt : Bytes) : Prop where
  ek : ShiftTermReady P o.ek
  ct : ShiftTermReady P o.ct
  rk0 : ShiftTermReady P o.keys.rk
  ck0 : ShiftTermReady P o.keys.ck
  pqr : ShiftTermReady P o.keys.pqr
  st_rk : ShiftTermReady P st0.rk
  st_cks : ShiftTermReady P st0.cks
  st_sid : ShiftTermReady P st0.sid
  spqrA0 : ShiftTermReady P st0.spqr
  spqrA1 : ShiftTermReady P (spqrSend st0.spqr coins).1
  key : ShiftTermReady P key
  ctM : ShiftTermReady P (encSig st0 coins keyC pt).ciphertext
  wireM : ShiftTermReady P (encSig st0 coins keyC pt).wire
  msg : ShiftTermReady P (encMsg st0 coins keyC pt)

private theorem rdy_alice_opk_mono {P Q : Bytes → Prop} (h : ∀ b, P b → Q b)
    {o st0 coins key keyC pt} (r : RdyAliceOpk P o st0 coins key keyC pt) :
    RdyAliceOpk Q o st0 coins key keyC pt :=
  ⟨shiftTermReady_mono h r.ek, shiftTermReady_mono h r.ct, shiftTermReady_mono h r.rk0,
   shiftTermReady_mono h r.ck0, shiftTermReady_mono h r.pqr, shiftTermReady_mono h r.st_rk,
   shiftTermReady_mono h r.st_cks, shiftTermReady_mono h r.st_sid, shiftTermReady_mono h r.spqrA0,
   shiftTermReady_mono h r.spqrA1, shiftTermReady_mono h r.key, shiftTermReady_mono h r.ctM,
   shiftTermReady_mono h r.wireM, shiftTermReady_mono h r.msg⟩

private theorem rdy_alice_opk_step {P : Bytes → Prop}
    {ekIdx eIdx dhsIdx ptIdx : Nat} {coins key keyC : Bytes}
    {o : DY.Libsignal.PQXDH.AliceHandshakeOut}
    (hP0 : P ikA) (hP5 : P ikB) (hP10 : P spkB) (hP22 : P opkB)
    (hPek : P (rnd ekIdx 32)) (hPdhs : P (rnd dhsIdx 32)) (hc : ShiftTermReady P coins)
    (ho : o = (
      { ek := dhPk (rnd ekIdx 32)
        ct := (kemEncap (kemPk pqskB) (rnd eIdx 32)).1
        keys := pqxdhKdf (pqxdhIkm (agree (dhPk spkB) ikA) (agree (dhPk ikB) (rnd ekIdx 32))
          (agree (dhPk spkB) (rnd ekIdx 32)) (some (agree (dhPk opkB) (rnd ekIdx 32)))
          (kemEncap (kemPk pqskB) (rnd eIdx 32)).2)
        ikA := dhPk ikA, ikB := dhPk ikB, spk := dhPk spkB,
        pqpk := kemPk pqskB, opk := some (dhPk opkB) } : DY.Libsignal.PQXDH.AliceHandshakeOut))
    (hkey : keyC = key) (hkeyC : keyC = (spqrSend (spqrInit o.keys.pqr spqrA2B) coins).2.1) :
    RdyAliceOpk P o (aliceSt "bob" o (rnd dhsIdx 32)) coins key keyC (rnd ptIdx 32) := by
  set st := aliceSt "bob" o (rnd dhsIdx 32); subst ho
  have hikA : ShiftTermReady P ikA := shiftTermReady_rand_32 0
  have hikB : ShiftTermReady P ikB := shiftTermReady_rand_32 5
  have hspk : ShiftTermReady P spkB := shiftTermReady_rand_32 10
  have hopk : ShiftTermReady P opkB := shiftTermReady_rand_32 22
  have hek : ShiftTermReady P (rnd ekIdx 32) := shiftTermReady_rand_32 ekIdx
  have hdhsA : ShiftTermReady P (rnd dhsIdx 32) := shiftTermReady_rand_32 dhsIdx
  have ht := fun n => (transparent_randTerm n 32).mpr (by decide)
  have hkem := shiftTermReady_kemEncap (P := P) shiftTermReady_kemPk_16 (shiftTermReady_rand_32 eIdx)
  have hikm : ShiftTermReady P (pqxdhIkm (agree (dhPk spkB) ikA) (agree (dhPk ikB) (rnd ekIdx 32))
      (agree (dhPk spkB) (rnd ekIdx 32)) (some (agree (dhPk opkB) (rnd ekIdx 32)))
      (kemEncap (kemPk pqskB) (rnd eIdx 32)).2) := by
    unfold pqxdhIkm DY.Libsignal.PQXDH.discontinuity
    exact shiftTermReady_concat (shiftTermReady_lit _)
      (shiftTermReady_concat (shiftTermReady_agree_dhPk hspk hikA (ht 10) (ht 0) hP10 hP0)
        (shiftTermReady_concat (shiftTermReady_agree_dhPk hikB hek (ht 5) (ht ekIdx) hP5 hPek)
          (shiftTermReady_concat (shiftTermReady_agree_dhPk hspk hek (ht 10) (ht ekIdx) hP10 hPek)
            (shiftTermReady_concat (shiftTermReady_agree_dhPk hopk hek (ht 22) (ht ekIdx) hP22 hPek) hkem.2))))
  have hkeys := shiftTermReady_pqxdhKdf hikm
  have hcc := shiftTermReady_createChain_dhPk hkeys.1 hspk hdhsA (ht 10) (ht dhsIdx) hP10 hPdhs
  have hspqr : ShiftTermReady P (spqrInit _ spqrA2B) := shiftTermReady_spqrInit hkeys.2.2 (shiftTermReady_lit _)
  have hspqr_s := shiftTermReady_spqrSend hspqr hc
  have hkeyC_rdy : ShiftTermReady P keyC := hkeyC ▸ hspqr_s.2.1
  have hmk := shiftTermReady_trMsgKeys hkeyC_rdy (shiftTermReady_kdfCk hcc.2).2
  have hctM := shiftTermReady_sym hmk.1 hmk.2.2 (shiftTermReady_rand_32 ptIdx)
  have hwireM : ShiftTermReady P (encSig st coins keyC (rnd ptIdx 32)).wire :=
    shiftTermReady_trWire (shiftTermReady_dhPk hdhsA) hctM hspqr_s.2.2
  have hmacM := shiftTermReady_computeMac hmk.2.1
    (shiftTermReady_serializedIk (shiftTermReady_dhPk hikA))
    (shiftTermReady_serializedIk (shiftTermReady_dhPk hikB)) hwireM
  exact ⟨shiftTermReady_dhPk hek, hkem.1, hkeys.1, hkeys.2.1, hkeys.2.2,
    hcc.1, hcc.2, shiftTermReady_concat (shiftTermReady_dhPk hdhsA) hkeys.1,
    hspqr, hspqr_s.1, hkey ▸ hkeyC_rdy, hctM, hwireM, shiftTermReady_concat hwireM hmacM⟩

private theorem rdy_s1_bundle (cls : Nat → Nat) :
    RdyAliceOpk P2 oOpk stA0Opk (coins0Clean cls) key0Opk (key0Clean cls) pt0Clean :=
  rdy_alice_opk_step (P := P2) (o := oOpk) (ekIdx := 26) (eIdx := 27) (dhsIdx := 28) (ptIdx := 35)
    (Or.inl rfl) (Or.inr (Or.inl rfl)) (Or.inr (Or.inr (Or.inl rfl)))
    (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
    (shiftTermReady_rand (Or.inr (by omega)) (by omega))
    (by dsimp only [oOpk, aliceOutOpk, aliceOutOpt,
          Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt,
          Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.rnd,
          DY.Libsignal.PQXDH.aliceAgreement, Option.map]; rw [t4Opk_length]; rfl)
    (key0Clean_eq cls) rfl

private structure RdyS2 (cls : Nat → Nat) : Prop where
  b1_rk : ShiftTermReady P5 (stB1Clean cls).rk
  b1_cks : ShiftTermReady P5 (stB1Clean cls).cks
  b1_spqr : ShiftTermReady P5 (stB1Clean cls).spqr
  a2 : RdyAliceOpk P5 o2Clean stA2_0Clean (coins1Clean cls) key1Opk (key1Clean cls) pt1Clean

private theorem rdy_s2_bundle (cls : Nat → Nat) : RdyS2 cls := by
  have hs1 := rdy_alice_opk_mono (Q := P5) (fun _ h => Or.inl h) (rdy_s1_bundle cls)
  have hrk1_eq : (createChain keysOpk.rk (dhPk dhsAOpk) spkB).1 = stA0Opk.rk := by
    show (createChain keysOpk.rk (dhPk dhsAOpk) spkB).1 = (createChain keysOpk.rk (dhPk spkB) dhsAOpk).1
    rw [createChain_comm keysOpk.rk dhsAOpk spkB]
  have hcc_b1 := shiftTermReady_createChain_dhPk hs1.st_rk
    (shiftTermReady_rand_32 28) (shiftTermReady_rand_32 42)
    ((transparent_randTerm 28 32).mpr (by decide)) ((transparent_randTerm 42 32).mpr (by decide))
    (Or.inl (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))) (Or.inr (Or.inl rfl))
  have hb1_spqr : ShiftTermReady P5 (stB1Clean cls).spqr :=
    shiftTermReady_spqrRecvSt (shiftTermReady_spqrInit hs1.pqr (shiftTermReady_lit _))
      (shiftTermReady_spqrSend hs1.spqrA0 (shiftTermReady_rand (Or.inr (by omega)) (by omega))).2.2
  have ha2 := rdy_alice_opk_step (P := P5) (o := o2Clean) (ekIdx := 52) (eIdx := 53) (dhsIdx := 54) (ptIdx := 61)
    (Or.inl (Or.inl rfl)) (Or.inl (Or.inr (Or.inl rfl))) (Or.inl (Or.inr (Or.inr (Or.inl rfl))))
    (Or.inl (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    (Or.inr (Or.inr (Or.inl rfl))) (Or.inr (Or.inr (Or.inr rfl)))
    (shiftTermReady_rand (Or.inr (by omega)) (by omega))
    (by dsimp only [o2Clean, aliceOutOpk, aliceOutOpt,
          Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.aliceOutOpt,
          Symbolic.Proofs.Tests.Shared.Composed.Runs.ComposedRuns.rnd,
          DY.Libsignal.PQXDH.aliceAgreement, Option.map]; rw [t7Opk_length]; rfl)
    (key1Clean_eq cls) rfl
  exact ⟨by change ShiftTermReady P5 (createChain (createChain keysOpk.rk (dhPk dhsAOpk) spkB).1 (dhPk dhsAOpk) dhsB1Opk).1
            rw [hrk1_eq]; exact hcc_b1.1,
         by change ShiftTermReady P5 (createChain (createChain keysOpk.rk (dhPk dhsAOpk) spkB).1 (dhPk dhsAOpk) dhsB1Opk).2
            rw [hrk1_eq]; exact hcc_b1.2,
         hb1_spqr, ha2⟩

private theorem strictShiftSafe_of_rdyAlice {P : Bytes → Prop}
    {o : DY.Libsignal.PQXDH.AliceHandshakeOut} {st0 : TRState} {coins key keyC pt : Bytes}
    (hb : RdyAliceOpk P o st0 coins key keyC pt) :
    DhNormalized o.ct ∧ StrictShiftSafe o.ek ∧ StrictShiftSafe o.ct ∧
    StrictShiftSafe (encMsg st0 coins keyC pt) ∧
    (∀ msg, parseTrSignalMsg (encMsg st0 coins keyC pt) = some msg → MacLenOk msg.mac) :=
  ⟨hb.ct.1.1, hb.ek.1.2.2.1, hb.ct.1.2.2.1, hb.msg.1.2.2.1, fun _ hm => by
    rw [parse_encMsg] at hm; injection hm with h; subst h; exact macLenOk_computeMac _ _ _ _⟩

theorem strictShiftSafe_and_macLenOk_cleanPreKeyRep_2 (cls : Nat → Nat) :
    DhNormalized (cleanPreKeyRep cls 2).ct ∧ StrictShiftSafe (cleanPreKeyRep cls 2).ek ∧
    StrictShiftSafe (cleanPreKeyRep cls 2).ct ∧ StrictShiftSafe (cleanPreKeyRep cls 2).msg ∧
    (∀ msg, parseTrSignalMsg (cleanPreKeyRep cls 2).msg = some msg → MacLenOk msg.mac) :=
  strictShiftSafe_of_rdyAlice (rdy_s1_bundle cls)

theorem strictShiftSafe_and_macLenOk_cleanPreKeyRep_5 (cls : Nat → Nat) :
    DhNormalized (cleanPreKeyRep cls 5).ct ∧ StrictShiftSafe (cleanPreKeyRep cls 5).ek ∧
    StrictShiftSafe (cleanPreKeyRep cls 5).ct ∧ StrictShiftSafe (cleanPreKeyRep cls 5).msg ∧
    (∀ msg, parseTrSignalMsg (cleanPreKeyRep cls 5).msg = some msg → MacLenOk msg.mac) :=
  strictShiftSafe_of_rdyAlice (rdy_s2_bundle cls).a2

/-! ## 4. Unified Shifted PreKey-Start Non-Collision Core (`m = 2` and `m = 5`) -/

private theorem not_macTagForgeryOrCollisionKg_singleton {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {known : Bytes → Prop}
    {honest : List Bytes} {msg : TRSignalMsg} {ctx : TrialCtxKg} {ownSalt : Bytes}
    (hown : ctx.ownSalts = [ownSalt]) (hmem : ownSalt ∈ honest) :
    ¬ MacTagForgeryOrCollisionKg interp S g known honest msg [ctx] := by
  rintro (⟨c, hc, _, _, k, hk, _, _, hneq⟩ |
          ⟨c, hc, _, hseed, _, _, _, c₀, hc₀, _, hseed₀, hne_seed, _⟩)
  · rw [List.mem_singleton] at hc; subst hc; rw [hown, List.mem_singleton] at hk; subst hk
    exact hneq k hmem rfl
  · rw [List.mem_singleton] at hc hc₀; subst hc hc₀
    rw [hseed] at hseed₀; injection hseed₀ with h_eq; subst h_eq; exact hne_seed rfl

private theorem gClean_11_16_17 {iw : cliCompShape.Interp} {r0 : ProtocolSetup} {cls : Nat → Nat}
    (hfit : keepOpkCompFitsRealPinned iw r0) :
    (gClean r0 cls).σ 11 64 = fillFresh 11 64 ∧
    (gClean r0 cls).σ 16 64 = fillFresh 16 64 ∧
    (gClean r0 cls).σ 17 64 = fillFresh 17 64 := by
  have hf := r_facts_of_fit hfit; have hrandAt := setupRandomsAt_of_fit hfit
  have hsec := fun {k ts} (h1 : secretBytes r0 k = fillFresh ts 64)
      (h2 : secretBytes r0 k = r0.fresh ts 64) (hlt : ts < 26) =>
    (gClean_sigma_lt26 r0 cls hlt).trans (h2.symm.trans h1)
  exact ⟨hsec hf.sec3_eq (by unfold secretBytes; rw [hrandAt]; rfl) (by decide),
         hsec hf.sec4_eq (by unfold secretBytes; rw [hrandAt]; rfl) (by decide),
         hsec hf.sec5_eq (by unfold secretBytes; rw [hrandAt]; rfl) (by decide)⟩

private theorem aliceProxyRoots_ready {P : Bytes → Prop} {st : TRState} {dhs ck0 : Bytes}
    (hmy : st.myIk = serializedIk (dhPk ikA)) (hpeer : st.peerIk = serializedIk (dhPk ikB))
    (hdhs_eq : st.dhs = dhs)
    (hrecv : st.recv = [{ ratchetKey := dhPk spkB, chainKey := ck0, index := 0, rIdx := 1 }])
    (hrk : ShiftTermReady P st.rk) (hdhs : ShiftTermReady P dhs)
    (hcks : ShiftTermReady P st.cks) (hsid : ShiftTermReady P st.sid)
    (hspqr : ShiftTermReady P st.spqr) (hck0 : ShiftTermReady P ck0) :
    ∀ u ∈ Symbolic.Proofs.Tests.CliNonvacuity.SessionDag.trStateProxyRoots ⟨"alice", st⟩,
      ShiftTermReady P u := by
  refine shiftTermReady_trStateProxyRoots_oneRecv "alice" st
    { ratchetKey := dhPk spkB, chainKey := ck0, index := 0, rIdx := 1 } hrecv fun t ht => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [hmy]; exact shiftTermReady_serializedIk (shiftTermReady_dhPk (shiftTermReady_rand_32 0))
  · rw [hpeer]; exact shiftTermReady_serializedIk (shiftTermReady_dhPk (shiftTermReady_rand_32 5))
  · exact hrk
  · rw [hdhs_eq]; exact hdhs
  · exact hcks
  · exact hsid
  · exact hspqr
  · exact shiftTermReady_dhPk (shiftTermReady_rand_32 10)
  · exact hck0

private theorem not_bobStartCollidesKeygen_core {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kb : KeygenBoot Rel keygenSetup}
    {cls : Nat → Nat} {m : Nat} {pKg p0 : PreKeyFields} {I : SessIds}
    {o : DY.Libsignal.PQXDH.AliceHandshakeOut} {dhsA : Bytes} {st0 st1 : TRState}
    {coins keyOpk keyC pqm pt : Bytes} {pts0 salts0 : List Bytes}
    {bCtx : TrialCtx} {P : Bytes → Prop}
    (hc : ExternContractsHoldKeygen interp) (hreal : RealPrimsMatchKg interp)
    (hPub : KeygenPublicMatches interp keygenSetup (realOpaqueSem interp) kb)
    (hcompat : KeygenCompatLegacy keygenSetup w0 kb.rawDirA kb.rawDirB)
    (hex0 : Explains (koInterp' interp) (koR0 interp) (koS0 interp) (koG0 interp cls)
      (ssClean cls m) (visClean (koR0 interp) cls m) (trace0.take m))
    (hkpk : pKg.kyberPreKeyId = some 1#32) (hopk : pKg.preKeyId = some 1#32)
    (hpopk0 : p0.preKeyId = some w0.opkId) (hbk : pKg.baseKey.take 33 = p0.baseKey.take 33)
    (hct : pKg.kyberCiphertext = p0.kyberCiphertext) (hinner : pKg.inner = p0.inner)
    (hrep : cleanPreKeyRep cls m = ⟨o.ek, o.ct, encMsg st0 coins keyC pt⟩)
    (hNoKyber : ¬ KyberMismatchOn (koInterp' interp) (koR0 interp) (koS0 interp) (koG0 interp cls)
      p0 (cleanPreKeyRep cls m))
    (hrdy : RdyAliceOpk P o st0 coins keyOpk keyC pt)
    (hbt : bobTrials (koR0 interp) (runTrace (koR0 interp) (ssClean cls m)) p0 (cleanPreKeyRep cls m)
        (encSig st0 coins keyC pt) = [] ∨
      bobTrials (koR0 interp) (runTrace (koR0 interp) (ssClean cls m)) p0 (cleanPreKeyRep cls m)
        (encSig st0 coins keyC pt) = [bCtx])
    (hsalts : honestSaltsOf (koR0 interp) (ssClean cls m) = salts0)
    (hown : bCtx.ownSalts = [keyOpk]) (hown_mem : keyOpk ∈ salts0)
    (hpts0 : plaintextTerms (visClean (koR0 interp) cls m) = pts0)
    (hNoPost : ∀ i, baseLen w0.withOpk ≤ i →
      (runTrace (koR0 interp) (ssClean cls m)).getLocalStateAt PQXDHState i = none)
    (hsec0 : storedSecrets (runTrace (koR0 interp) (ssClean cls m)) = storedSecretsOpk)
    (hP_dag : ∀ b, P b → ∃ id < dagSize, dagShape dagOp dagSize id = dhPk b ∧
      pubBytes (koInterp' interp) (gamma (koInterp' interp) (koS0 interp) (koG0 interp cls) b) =
        dagBytesReal id ∧ (dagOp id).isAI = true)
    (sd : SetupDag (koInterp' interp) (koS0 interp) (koG0 interp cls) pts0)
    (sCur : SessionDag (koInterp' interp) (koS0 interp) (koG0 interp cls)
      pts0 I o dhsA st0 st1 coins keyC keyOpk pqm pt (encMsg st0 coins keyC pt))
    (hSends : ∀ t ∈ ((visClean (koR0 interp) cls m).filter (·.kind == .send)).flatMap (·.terms),
      KoSafeMemoR (koInterp' interp) (koS0 interp) (koG0 interp cls) pts0 t ∧ ShiftTermReady P t)
    (hStates : ∀ ls ∈ storedStates (koR0 interp) (runTrace (koR0 interp) (ssClean cls m)),
      ∀ z ∈ (gamma' interp (realOpaqueSem interp) (shiftGhost keygenSetup 26 18 (koG0 interp cls))
        (DY.Comparse.serialize (shiftLocalTR 26 18 ls))).memo,
        NodesDag.SafeEntryKg (shiftExtraLeavesKg keygenSetup true) (pts0.map (shiftTerm 26 18)) z)
    (hPts : ∀ t ∈ pts0,
      KoSafeMemoR (koInterp' interp) (koS0 interp) (koG0 interp cls) pts0 t ∧ ShiftTermReady P t)
    (hSaltsRdy : ∀ s ∈ salts0, ShiftTermReady P s)
    (hCtxPeer : bCtx.peerIk = serializedIk (dhPk ikA))
    (hCtxMy : bCtx.myIk = serializedIk (dhPk ikB))
    (hCtxExtra : bCtx.extra = [o.keys.rk, o.keys.ck, o.keys.pqr, st0.cks, (kdfCk st0.cks).1])
    (hCtxSeed : bCtx.seed? = some (kdfCk st0.cks).2)
    (hCtxTrial : ∀ salt ∈ salts0,
      KoSafeMemoR (koInterp' interp) (koS0 interp) (koG0 interp cls) pts0 (trMsgKeys salt (kdfCk st0.cks).2).cipherKey ∧
      KoSafeMemoR (koInterp' interp) (koS0 interp) (koG0 interp cls) pts0 (trMsgKeys salt (kdfCk st0.cks).2).macKey ∧
      KoSafeMemoR (koInterp' interp) (koS0 interp) (koG0 interp cls) pts0 (trMsgKeys salt (kdfCk st0.cks).2).iv ∧
      KoSafeMemoR (koInterp' interp) (koS0 interp) (koG0 interp cls) pts0
        (computeMac (trMsgKeys salt (kdfCk st0.cks).2).macKey bCtx.peerIk bCtx.myIk
          (encSig st0 coins keyC pt).wire)) :
    ¬ BobSessionStartCollidesOrImplicitRejectsOnKeygen interp CryptoGames.MLKEM.kyber1024KeyPair
        keygenSetup (realOpaqueSem interp) (shiftGhost keygenSetup 26 18 (koG0 interp cls))
        (runTraceN keygenSetup ((ssClean cls m).map (shiftStep 26 18)))
        ((visClean (koR0 interp) cls m).map (shiftVisEntry 26 18))
        (honestSaltsOfKeygen keygenSetup ((ssClean cls m).map (shiftStep 26 18)))
        pKg (shiftPreKeyRep 26 18 (cleanPreKeyRep cls m)) := by
  have hfit0 : keepOpkCompFitsRealPinned (koInterp' interp, realCliHooks) (koR0 interp) :=
    cliSetupMatchesRealPinned_of_keygen hc hreal hcompat
  have hf := r_facts_of_fit hfit0
  have hNe : (koR0 interp).alice ≠ (koR0 interp).bob := by rw [hf.alice_eq, hf.bob_eq]; decide
  obtain ⟨h11, h16, h17⟩ := gClean_11_16_17 (cls := cls) hfit0
  obtain ⟨hr, _, hsaltsKg, _, hpref0, hprefN⟩ :=
    shift_context_of_explains hcompat (ssClean_clean_bool cls m) (stepsNetSafe_ssClean cls m) hex0
  have hstr := strictShiftSafe_of_rdyAlice hrdy
  unfold BobSessionStartCollidesOrImplicitRejectsOnKeygen
  rintro (hKyber | hRest)
  · exact not_kyberMismatchOnKeygen_of_shift hc hreal hPub hcompat hex0.1 hkpk hct
      (hrep ▸ hstr.1) (hrep ▸ hstr.2.2.1) hNoKyber hKyber
  · have hpN := shiftTerm_parseTrSignalMsg_of_macLenOk 26 18
      (parse_encMsg st0 coins keyC pt) (macLenOk_computeMac _ _ _ _)
    have hmsg_eq : (shiftPreKeyRep 26 18 (cleanPreKeyRep cls m)).msg =
        shiftTerm 26 18 (encMsg st0 coins keyC pt) := by rw [hrep]; rfl
    rw [hmsg_eq, hpN] at hRest; dsimp only at hRest
    have hbtKg : bobTrialsKeygen keygenSetup (runTraceN keygenSetup ((ssClean cls m).map (shiftStep 26 18)))
        pKg (shiftPreKeyRep 26 18 (cleanPreKeyRep cls m)) (shiftTRSignalMsg 26 18 (encSig st0 coins keyC pt)) =
        (bobTrials (koR0 interp) (runTrace (koR0 interp) (ssClean cls m)) p0 (cleanPreKeyRep cls m)
          (encSig st0 coins keyC pt)).map (shiftTrialCtx 26 18) :=
      bobTrialsKeygen_eq_map_shift (interp' := koInterp' interp) (ks := keygenSetup) (w := w0)
        (p0 := p0) (pKg := pKg) (x0 := cleanPreKeyRep cls m) (msg0 := encSig st0 coins keyC pt)
        hcompat.1 hcompat.2.1 hcompat.2.2.2.2.1 hcompat.2.2.2.2.2.1 hr
        hkpk (Or.inr ⟨rfl, hopk, hpopk0⟩) hbk hinner (hrep ▸ hstr.1)
    have hsalts_eq : honestSaltsOfKeygen keygenSetup ((ssClean cls m).map (shiftStep 26 18)) =
        salts0.map (shiftTerm 26 18) := hsaltsKg.trans (congrArg (List.map (shiftTerm 26 18)) hsalts)
    rcases hRest with hMemo | hMac
    · have hptsN : plaintextTermsKg ((visClean (koR0 interp) cls m).map (shiftVisEntry 26 18)) =
          pts0.map (shiftTerm 26 18) := by
        change ((visClean (koR0 interp) cls m).map (shiftVisEntry 26 18) |>.filter (·.kind == .pt)).flatMap (·.terms) = _
        rw [filter_vis_flatMap_shift_local]; exact congrArg (List.map (shiftTerm 26 18)) hpts0
      have hSafe := fun {t0 : Bytes} hsm htr =>
        safeEntryKg_of_shiftTermReady (pts0 := pts0) (t0 := t0) hc h11 h16 h17 hP_dag hsm htr
      have hseed_rdy : ShiftTermReady P (kdfCk st0.cks).2 := (shiftTermReady_kdfCk hrdy.st_cks).2
      have hExtra : ∀ v ∈ bCtx.extra,
          SafeMemoR (koInterp' interp) dagSize dagOp dagBytesReal (koS0 interp) (koG0 interp cls) pts0 v ∧
          ShiftTermReady P v := fun v hv => by
        rw [hCtxExtra] at hv; simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
        rcases hv with rfl | rfl | rfl | rfl | rfl
        · exact ⟨sCur.rk0.2.2.2, hrdy.rk0⟩
        · exact ⟨sCur.ck0.2.2.2, hrdy.ck0⟩
        · exact ⟨sCur.pqr.2.2.2, hrdy.pqr⟩
        · exact ⟨sCur.st_cks.2.2.2, hrdy.st_cks⟩
        · exact ⟨sCur.nck.2.2.2, (shiftTermReady_kdfCk hrdy.st_cks).1⟩
      refine not_memoCollisionOnKeygen_of_safeEntryKg ko_extraLeaves_ok ?_ ?_ hMemo
      · intro t ht; rw [hptsN]; unfold prefixTermsKeygen principalTermsKeygen at ht
        rcases List.mem_append.mp ht with hp | hpt
        · rcases List.mem_append.mp hp with hs_st | hsec
          · rcases List.mem_append.mp hs_st with hsend | hst
            · rw [filter_vis_flatMap_shift_local] at hsend
              obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp hsend
              exact hSafe (safeMemoR_toSafeMemo2R (hSends t0 ht0).1) (hSends t0 ht0).2
            · have hstN : storedStatesN keygenSetup (runTraceN keygenSetup ((ssClean cls m).map (shiftStep 26 18))) =
                  (storedStates (koR0 interp) (runTrace (koR0 interp) (ssClean cls m))).map (shiftLocalTR 26 18) :=
                shiftTraceRel_storedStates keygenSetup (koR0 interp) hcompat.1 hcompat.2.1 hNe
                  hcompat.2.2.2.2.1 hcompat.2.2.2.2.2.1 hr
              rw [hstN] at hst
              obtain ⟨lsN, hlsN, rfl⟩ := List.mem_map.mp hst
              obtain ⟨ls, hls, rfl⟩ := List.mem_map.mp hlsN; exact hStates ls hls
          · rcases storedSecretsKg_decomp hcompat.1 hcompat.2.1 hcompat.2.2.2.2.1
                hcompat.2.2.2.2.2.1 hpref0 hprefN hr hNoPost hsec with
              ⟨t0, ht0_mem, rfl, hok0⟩ | ⟨ls, rfl, hpart, ts, sz, hsz, hsk, hmem⟩
            · rw [hsec0] at ht0_mem
              exact hSafe (safeMemoR_toSafeMemo2R (sd.secrets_sm t0 ht0_mem))
                ⟨shiftBaseOk_of_shiftMemoTermOk hok0,
                  fun _ hb => by rw [dhSkSubterms_storedSecretsOpk t0 ht0_mem] at hb; cases hb⟩
            · exact serialize_pqxdh_extra_safeEntryKg hpart hsz hsk hmem
        · rw [hptsN] at hpt; obtain ⟨t0, ht0, rfl⟩ := List.mem_map.mp hpt
          exact hSafe (safeMemoR_toSafeMemo2R (hPts t0 ht0).1) (hPts t0 ht0).2
      · intro t ht; rw [hptsN]; rw [hbtKg, hrep] at ht
        have ht_full : t ∈ [shiftTerm 26 18 o.ek, shiftTerm 26 18 o.ct,
              shiftTerm 26 18 (encMsg st0 coins keyC pt)] ++
            ([shiftTrialCtx 26 18 bCtx]).flatMap
              (trialTermsKg (honestSaltsOfKeygen keygenSetup ((ssClean cls m).map (shiftStep 26 18)))
                (shiftTRSignalMsg 26 18 (encSig st0 coins keyC pt))) := by
          rcases hbt with hbt' | hbt' <;> rw [hrep] at hbt' <;> rw [hbt'] at ht
          · simp only [List.map_nil, List.flatMap_nil, List.append_nil] at ht
            exact List.mem_append_left _ ht
          · exact ht
        simp only [List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil,
          List.append_nil, List.mem_cons] at ht_full
        rcases ht_full with rfl | rfl | rfl | ht_trial
        · exact hSafe (safeMemoR_toSafeMemo2R sCur.ekPk.2.2.2) hrdy.ek
        · exact hSafe (safeMemoR_toSafeMemo2R sCur.ct.2.2.2) hrdy.ct
        · exact hSafe (safeMemoR_toSafeMemo2R sCur.wmac.2.2.2) hrdy.msg
        · rw [hsalts_eq, trialTermsKg_eq_map_shift 26 18
              (fun s hs => (hSaltsRdy s hs).1.1)
              (fun sd0 hsd0 => by rw [hCtxSeed] at hsd0; injection hsd0 with h; subst h; exact hseed_rdy.1.1)
              hrdy.ctM.1.1] at ht_trial
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht_trial
          exact hSafe
            (safeMemoR_toSafeMemo2R (safeMemoR_trialTerms (fun v hv => (hExtra v hv).1) sCur.ct0.2.2.2
              (fun seed hseed salt hsalt => by
                rw [hCtxSeed] at hseed; injection hseed with h; subst h; exact hCtxTrial salt hsalt) u hu))
            (shiftTermReady_trialTerms
              (hCtxPeer ▸ shiftTermReady_serializedIk (shiftTermReady_dhPk (shiftTermReady_rand_32 0)))
              (hCtxMy ▸ shiftTermReady_serializedIk (shiftTermReady_dhPk (shiftTermReady_rand_32 5)))
              (fun v hv => (hExtra v hv).2) hSaltsRdy
              (fun sd0 hsd0 => by rw [hCtxSeed] at hsd0; injection hsd0 with h; subst h; exact hseed_rdy)
              hrdy.wireM hrdy.ctM u hu)
    · rw [hbtKg, hsalts_eq] at hMac
      rcases hbt with hbt' | hbt' <;> rw [hbt'] at hMac
      · rcases hMac with ⟨_, ⟨⟩, _⟩ | ⟨_, ⟨⟩, _⟩
      · exact not_macTagForgeryOrCollisionKg_singleton (ownSalt := shiftTerm 26 18 keyOpk)
          (by dsimp [shiftTrialCtx]; rw [hown]; rfl) (List.mem_map_of_mem hown_mem) hMac

theorem not_bobStartCollidesKeygen_2 {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kb : KeygenBoot Rel keygenSetup}
    {cls : Nat → Nat} {pKg : PreKeyFields}
    (hc : ExternContractsHoldKeygen interp) (hreal : RealPrimsMatchKg interp)
    (hPub : KeygenPublicMatches interp keygenSetup (realOpaqueSem interp) kb)
    (hcompat : KeygenCompatLegacy keygenSetup w0 kb.rawDirA kb.rawDirB)
    (hv : ValidCoinLens cls)
    (hex0 : Explains (koInterp' interp) (koR0 interp) (koS0 interp) (koG0 interp cls)
      (ssClean cls 2) (visClean (koR0 interp) cls 2) (trace0.take 2))
    (hm0 : gamma (koInterp' interp) (koS0 interp) (koG0 interp cls) (m0Clean cls) = p2.message)
    (hkpk : pKg.kyberPreKeyId = some 1#32) (hopk : pKg.preKeyId = some 1#32)
    (hbk : pKg.baseKey.take 33 = p2.baseKey.take 33)
    (hct : pKg.kyberCiphertext = p2.kyberCiphertext) (hinner : pKg.inner = p2.inner) :
    ¬ BobSessionStartCollidesOrImplicitRejectsOnKeygen interp CryptoGames.MLKEM.kyber1024KeyPair
        keygenSetup (realOpaqueSem interp) (shiftGhost keygenSetup 26 18 (koG0 interp cls))
        (runTraceN keygenSetup ((ssClean cls 2).map (shiftStep 26 18)))
        ((visClean (koR0 interp) cls 2).map (shiftVisEntry 26 18))
        (honestSaltsOfKeygen keygenSetup ((ssClean cls 2).map (shiftStep 26 18)))
        pKg (shiftPreKeyRep 26 18 (cleanPreKeyRep cls 2)) := by
  have hfit0 : keepOpkCompFitsRealPinned (koInterp' interp, realCliHooks) (koR0 interp) :=
    cliSetupMatchesRealPinned_of_keygen hc hreal hcompat
  have hf := r_facts_of_fit hfit0
  obtain ⟨h11, h16, h17⟩ := gClean_11_16_17 (cls := cls) hfit0
  have htr2 := (runTrace_ssClean_eqs cls hf.alice_eq hf.bob_eq hf.withOpk_eq).2.2.1
  have sd := setupDag_of_fit (pts := [pt0Clean]) hfit0 hex0.1
  have s1 := session1Dag_of_m0 hfit0.1.2.2 (realSpqrMatch_bridgeSem interp keygenSetup) sd
    hv.1 List.mem_cons_self hm0
  have hrdy := rdy_s1_bundle cls; have hP2 := p2_dag_hit sd s1
  refine not_bobStartCollidesKeygen_core (m := 2) (p0 := p2) (I := sess1Ids)
    (pts0 := [pt0Clean]) (salts0 := [zeroKey, key0Opk]) (bCtx := bobCtx2) (P := P2)
    hc hreal hPub hcompat hex0 hkpk hopk (by decide +kernel) hbk hct hinner rfl
    (not_kyberMismatchOn_2 p2 hfit0) hrdy
    (bobTrials_2 cls _ hf.alice_eq hf.bob_eq hf.withOpk_eq hf.opkId_eq)
    (honestSaltsOf_2 cls hf.alice_eq hf.bob_eq hf.withOpk_eq) rfl (by simp)
    (plaintextTerms_visClean_2 cls hf.alice_eq hf.bob_eq hf.withOpk_eq)
    (by rw [htr2]; exact noPostPqSt_trClean2 cls) (by rw [htr2]; exact storedSecrets_2 cls)
    hP2 sd s1 ?_ ?_ ?_ ?_ rfl rfl rfl rfl ?_
  · intro t ht; rw [sendTerms_visClean_2 cls hf.alice_eq hf.bob_eq hf.withOpk_eq] at ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · exact ⟨s1.ekPk.2.2.2, hrdy.ek⟩
    · exact ⟨s1.ct.2.2.2, hrdy.ct⟩
    · exact ⟨s1.wmac.2.2.2, hrdy.msg⟩
  · intro ls hls; rw [htr2, storedStates_2 cls hf.alice_eq hf.bob_eq hf.withOpk_eq] at hls
    simp only [storedStatesClean2, List.mem_cons, List.not_mem_nil, or_false] at hls
    rcases hls with rfl | rfl
    · exact safeEntryKg_shiftLocalTR_of_sm2 (P := P2) hc h11 h16 h17 hP2 s1.stA0_sm2
        (aliceProxyRoots_ready rfl rfl rfl rfl hrdy.st_rk (shiftTermReady_rand_32 28)
          hrdy.st_cks hrdy.st_sid hrdy.spqrA0 hrdy.ck0) rfl (by decide)
    · exact safeEntryKg_shiftLocalTR_of_sm2 (P := P2) hc h11 h16 h17 hP2 s1.stA1_sm2
        (aliceProxyRoots_ready rfl rfl rfl rfl hrdy.st_rk (shiftTermReady_rand_32 28)
          (shiftTermReady_kdfCk hrdy.st_cks).1 hrdy.st_sid hrdy.spqrA1 hrdy.ck0) rfl (by decide)
  · intro t ht; rw [List.mem_singleton] at ht; subst ht
    exact ⟨safeMemoR_plaintext List.mem_cons_self (by rw [gClean_sigma_35, ev1In_eq]; decide +kernel),
      shiftTermReady_rand_32 35⟩
  · intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact shiftTermReady_lit _
    · exact hrdy.key
  · intro salt hsalt; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsalt
    rcases hsalt with rfl | rfl
    · exact safeMemoR_of_trialRowOk hfit0.1.2.2 sd trow2_zero_ok sd.zeroK s1.seed sd.ikASer sd.ikBSer s1.wire
    · exact safeMemoR_of_trialRowOk hfit0.1.2.2 sd trow2_s0_ok s1.salt_opk s1.seed sd.ikASer sd.ikBSer s1.wire

theorem not_bobStartCollidesKeygen_5 {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kb : KeygenBoot Rel keygenSetup}
    {cls : Nat → Nat} {pKg : PreKeyFields}
    (hc : ExternContractsHoldKeygen interp) (hreal : RealPrimsMatchKg interp)
    (hPub : KeygenPublicMatches interp keygenSetup (realOpaqueSem interp) kb)
    (hcompat : KeygenCompatLegacy keygenSetup w0 kb.rawDirA kb.rawDirB)
    (hv : ValidCoinLens cls)
    (hex0 : Explains (koInterp' interp) (koR0 interp) (koS0 interp) (koG0 interp cls)
      (ssClean cls 5) (visClean (koR0 interp) cls 5) (trace0.take 5))
    (hm0 : gamma (koInterp' interp) (koS0 interp) (koG0 interp cls) (m0Clean cls) = p2.message)
    (hm1 : gamma (koInterp' interp) (koS0 interp) (koG0 interp cls) (m1Clean cls) = p5.message)
    (hkpk : pKg.kyberPreKeyId = some 1#32) (hopk : pKg.preKeyId = some 1#32)
    (hbk : pKg.baseKey.take 33 = p5.baseKey.take 33)
    (hct : pKg.kyberCiphertext = p5.kyberCiphertext) (hinner : pKg.inner = p5.inner) :
    ¬ BobSessionStartCollidesOrImplicitRejectsOnKeygen interp CryptoGames.MLKEM.kyber1024KeyPair
        keygenSetup (realOpaqueSem interp) (shiftGhost keygenSetup 26 18 (koG0 interp cls))
        (runTraceN keygenSetup ((ssClean cls 5).map (shiftStep 26 18)))
        ((visClean (koR0 interp) cls 5).map (shiftVisEntry 26 18))
        (honestSaltsOfKeygen keygenSetup ((ssClean cls 5).map (shiftStep 26 18)))
        pKg (shiftPreKeyRep 26 18 (cleanPreKeyRep cls 5)) := by
  have hfit0 : keepOpkCompFitsRealPinned (koInterp' interp, realCliHooks) (koR0 interp) :=
    cliSetupMatchesRealPinned_of_keygen hc hreal hcompat
  have hf := r_facts_of_fit hfit0
  obtain ⟨h11, h16, h17⟩ := gClean_11_16_17 (cls := cls) hfit0
  have htr5 := (runTrace_ssClean_eqs cls hf.alice_eq hf.bob_eq hf.withOpk_eq).2.2.2.2.2
  have sd := setupDag_of_fit (pts := [pt0Clean, pt1Clean]) hfit0 hex0.1
  have s1 := session1Dag_of_m0 hfit0.1.2.2 (realSpqrMatch_bridgeSem interp keygenSetup) sd
    hv.1 List.mem_cons_self hm0
  have sb1 := stB1Dag_of_s1 hfit0.1.2.2 sd s1
  have sb1_sm2 := stB1Clean_sm2 hfit0.1.2.2 sd s1
  have s2 := session2Dag_of_m1 hfit0.1.2.2 (realSpqrMatch_bridgeSem interp keygenSetup) sd
    hv.2 (List.mem_cons_of_mem _ List.mem_cons_self) hm1
  have hrdy1 := rdy_alice_opk_mono (Q := P5) (fun _ h => Or.inl h) (rdy_s1_bundle cls)
  have hrdy2 := rdy_s2_bundle cls; have hP5 := p5_dag_hit sd s1 sb1 s2
  refine not_bobStartCollidesKeygen_core (m := 5) (p0 := p5) (I := sess2Ids)
    (pts0 := [pt0Clean, pt1Clean]) (salts0 := [zeroKey, key0Opk, key1Opk]) (bCtx := bobCtx5) (P := P5)
    hc hreal hPub hcompat hex0 hkpk hopk (by decide +kernel) hbk hct hinner rfl
    (not_kyberMismatchOn_5 p5 hfit0) hrdy2.a2
    (bobTrials_5 cls _ hf.alice_eq hf.bob_eq hf.withOpk_eq hf.opkId_eq)
    (honestSaltsOf_5 cls hf.alice_eq hf.bob_eq hf.withOpk_eq) rfl (by simp)
    (plaintextTerms_visClean_5 cls hf.alice_eq hf.bob_eq hf.withOpk_eq)
    (by rw [htr5]; exact noPostPqSt_trClean5 cls) (by rw [htr5]; exact storedSecrets_5 cls)
    hP5 sd s2 ?_ ?_ ?_ ?_ rfl rfl rfl rfl ?_
  · intro t ht; rw [sendTerms_visClean_5 cls hf.alice_eq hf.bob_eq hf.withOpk_eq] at ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨s1.ekPk.2.2.2, hrdy1.ek⟩
    · exact ⟨s1.ct.2.2.2, hrdy1.ct⟩
    · exact ⟨s1.wmac.2.2.2, hrdy1.msg⟩
    · exact ⟨s2.ekPk.2.2.2, hrdy2.a2.ek⟩
    · exact ⟨s2.ct.2.2.2, hrdy2.a2.ct⟩
    · exact ⟨s2.wmac.2.2.2, hrdy2.a2.msg⟩
  · intro ls hls; rw [htr5, storedStates_5 cls hf.alice_eq hf.bob_eq hf.withOpk_eq] at hls
    simp only [storedStatesClean5, List.mem_cons, List.not_mem_nil, or_false] at hls
    rcases hls with rfl | rfl | rfl | rfl | rfl
    · exact safeEntryKg_shiftLocalTR_of_sm2 (P := P5) hc h11 h16 h17 hP5 s1.stA0_sm2
        (aliceProxyRoots_ready rfl rfl rfl rfl hrdy1.st_rk (shiftTermReady_rand_32 28)
          hrdy1.st_cks hrdy1.st_sid hrdy1.spqrA0 hrdy1.ck0) rfl (by decide)
    · exact safeEntryKg_shiftLocalTR_of_sm2 (P := P5) hc h11 h16 h17 hP5 s1.stA1_sm2
        (aliceProxyRoots_ready rfl rfl rfl rfl hrdy1.st_rk (shiftTermReady_rand_32 28)
          (shiftTermReady_kdfCk hrdy1.st_cks).1 hrdy1.st_sid hrdy1.spqrA1 hrdy1.ck0) rfl (by decide)
    · refine safeEntryKg_shiftLocalTR_of_sm2 (P := P5) hc h11 h16 h17 hP5 sb1_sm2 ?_ rfl (by decide)
      refine shiftTermReady_trStateProxyRoots_oneRecv "bob" (stB1Clean cls) cB'Opk rfl fun t ht => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact shiftTermReady_serializedIk (shiftTermReady_dhPk (shiftTermReady_rand_32 5))
      · exact shiftTermReady_serializedIk (shiftTermReady_dhPk (shiftTermReady_rand_32 0))
      · exact hrdy2.b1_rk
      · exact shiftTermReady_rand_32 42
      · exact hrdy2.b1_cks
      · rw [sb1.b1_sid_eq]; exact hrdy1.st_sid
      · exact hrdy2.b1_spqr
      · exact shiftTermReady_dhPk (shiftTermReady_rand_32 28)
      · rw [sb1.cB'_ck_eq]; exact (shiftTermReady_kdfCk hrdy1.st_cks).1
    · exact safeEntryKg_shiftLocalTR_of_sm2 (P := P5) hc h11 h16 h17 hP5 s2.stA0_sm2
        (aliceProxyRoots_ready rfl rfl rfl rfl hrdy2.a2.st_rk (shiftTermReady_rand_32 54)
          hrdy2.a2.st_cks hrdy2.a2.st_sid hrdy2.a2.spqrA0 hrdy2.a2.ck0) rfl (by decide)
    · exact safeEntryKg_shiftLocalTR_of_sm2 (P := P5) hc h11 h16 h17 hP5 s2.stA1_sm2
        (aliceProxyRoots_ready rfl rfl rfl rfl hrdy2.a2.st_rk (shiftTermReady_rand_32 54)
          (shiftTermReady_kdfCk hrdy2.a2.st_cks).1 hrdy2.a2.st_sid hrdy2.a2.spqrA1 hrdy2.a2.ck0)
        rfl (by decide)
  · intro t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl
    · exact ⟨safeMemoR_plaintext List.mem_cons_self (by rw [gClean_sigma_35, ev1In_eq]; decide +kernel),
        shiftTermReady_rand_32 35⟩
    · exact ⟨safeMemoR_plaintext (List.mem_cons_of_mem _ List.mem_cons_self)
        (by rw [gClean_sigma_61, ev4In_eq]; decide +kernel), shiftTermReady_rand_32 61⟩
  · intro s hs; simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact shiftTermReady_lit _
    · exact hrdy1.key
    · exact hrdy2.a2.key
  · intro salt hsalt; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsalt
    rcases hsalt with rfl | rfl | rfl
    · exact safeMemoR_of_trialRowOk hfit0.1.2.2 sd trow5_zero_ok sd.zeroK s2.seed sd.ikASer sd.ikBSer s2.wire
    · exact safeMemoR_of_trialRowOk hfit0.1.2.2 sd trow5_s0_ok s1.salt_opk s2.seed sd.ikASer sd.ikBSer s2.wire
    · exact safeMemoR_of_trialRowOk hfit0.1.2.2 sd trow5_s1_ok s2.salt_opk s2.seed sd.ikASer sd.ikBSer s2.wire

end Symbolic.BugInjection.Disproofs.Impl.KeepOpk.NodesHelper
