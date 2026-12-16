/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Binary.EvictedChainSkippedKey.NodesCerts
public import BugInjection.Proofs.Binary.EvictedChainSkippedKey.NodesShiftOk
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol
public import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunGhost
import BugInjection.Proofs.Binary.NodesDagShiftKit
import BugInjection.Proofs.Binary.NodesShiftReadyCommon
import BugInjection.Proofs.Binary.EvictedChainSkippedKey.NodesSend
import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftGamma
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvDagRealBuckets
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoTrace
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoTraceTop
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoPinsEv0
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoDagWalk0
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoRealSetup
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoRealWalk0
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvMemoRealCheck
import BugInjection.Proofs.Spec.SyntheticEvictedChainSkippedKey.RecvCleanRunReal
import Symbolic.Proofs.Tests.Shared.Composed.Runs
import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag

/-!
# `NoDhFlip`-Free `MemoCollisionOnKeygen`, `BobStart`, and `RecvCollision` Refutations

Refutes `BobSessionStartCollidesOrImplicitRejectsOnKeygen` (Call 3) and `RecvCollisionOnKeygen`
(all `k ∈ whisperOrReplayIndices`) uniformly for `EvictedChainSkippedKey` using
`NodesDagShiftKit`, `NodesShiftReadyCommon`, and `RecvMemoRealCheck`.
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.NodesMemoCol

open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.SignalSession (Inputs Outcome)
open DY (Bytes ExecTrace)
open DY.DiffieHellman (dhPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH (PQXDHState)
open DY.Libsignal.TripleRatchet (TRState)
open DY.Libsignal.Composed.Refinement
  (BobSessionStartCollidesOrImplicitRejectsOn Ghost GhostAndSemMatchSetup
   OpaqueSymbolSemantics PreKeyFields ProtocolSetup RecvCollisionOn VisEntry
   bobTrials gamma gamma' honestSaltsOf parsePreKeyWire plaintextTerms prefixTerms principalTerms
   pubBytes randTerm runTrace setupTrace storedStates trialTerms whisperTrials)
open DY.Libsignal.Composed.Refinement.Cli (RealPrimsMatch)
open DY.Libsignal.Composed.Refinement.Keygen
  (BobSessionStartCollidesOrImplicitRejectsOnKeygen ExternContractsHoldKeygen KeygenBoot
   KeygenPublicMatches MemoCollisionOnKeygen RealPrimsMatchKg RecvCollisionOnKeygen
   bobTrialsKeygen honestSaltsOfKeygen keygenLrKyberSeed plaintextTermsKg prefixTermsKeygen
   principalTermsKeygen realOpaqueSem runTraceN setupTraceN storedStatesN trialTermsKg
   whisperTrialsKeygen)
open Symbolic.BugInjection (fillFresh)
open Symbolic.BugInjection.Synthetic.Witnesses.EvictedChainSkippedKeyCli (keygenSetup setup)
open Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.NodesCerts
  (allDhTs ev_extraLeaves_dag_disjoint ev_extraLeaves_self_ok)
open Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.NodesSend
  (evictedCompFitsReal_of_pinned)
open Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.NodesShiftOk
  (ShiftOkEv allStates24_anchor_ends0100 allStates24_trStateProxyRoots_shiftOk
   cleanPreKeyRep_at_3_shift_props cleanRecvTerm_whisper_shift_props
   noPostPqSt_ssClean_3 noPostPqSt_ssClean_whisper visClean_sends_and_pts_shiftOk)
open Symbolic.Proofs.Tests.Shared.Composed.Runs (encSig rnd)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (serialize_localTR_memo stateAnchorPair trStateProxyRoots)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (compRecordsReal)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval (gamma_dhPk_real interp_x25519Pub_real)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.NfeParse (ev)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDefs
  (cleanPreKeyRep cleanRecvTerm ssClean whisperOrReplayIndices)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagData (dagOp dagSize)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealDefs (dagNodeOkReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealData (dagBytesReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvDagRealBuckets
  (dag_no_collision_real dag_nodes_ok_real)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoCombinators (dagShape)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealSetup
  (runTrace_eq_r0_real setupTrace_eq_r0_real)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoTrace
  (allStates24 pqKey1 stA1c)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoTraceTop
  (summary_at_3 summary_at_whisperOrReplay)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoPinsEv0
  (recvDhsTs recvSkId)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoDagWalk0
  (isDhPkOp isRandOp)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunTraceBase
  (cleanSpqrIdxs)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunGhost (gClean)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunVis (visClean)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvCleanRunReal
  (explains_ssClean_real)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvSpqrReal (clsReal)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealWalk0
  (CleanGhostPinnedReal SafeMemo2Real dag_no_ai_0100_real gClean_pinned_real
   termAtReal_dhPk_b termAtReal_rand_b)
open Symbolic.BugInjection.Proofs.SyntheticEvictedChainSkippedKey.RecvMemoRealCheck
  (not_bobStartCollides_clean_real not_recvCollisionOn_clean_real
   safeMemo2_bobStart3_real safeMemo2_whisper_real)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.SetupBridge
  (KeygenCompatLegacy baseLen bridgeSem cliSetupMatchesRealPinned_of_keygen extraDelta
   gamma'_patchInterpForKeygen patchInterpForKeygen realSpqrMatch_bridgeSem)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore
  (gamma'_shape_of_transparent shiftGhost shiftTRSignalMsg shiftTerm
   transparent_dhPk transparent_randTerm)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftGamma (gamma_shiftTerm)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftTrace
  (ShiftTraceRel dhNormalized_parseTrSignalMsg shiftLocalTR shiftStep shiftVisEntry
   shiftTraceRel_storedStates)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftSafe
  (IsCleanShiftStep StepsNetSafe shiftTerm_parseTrSignalMsg_of_macLenOk
   strictShiftSafe_parseTrSignalMsg strictShiftSafe_to_shiftSafe)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftMemo
  (shiftExtraLeavesKg stateAnchorPair_shiftLocalTR storedSecretsKg_decomp
   trStateProxyRoots_shiftLocalTR)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoCol
  (bobTrialsKeygen_eq_map_shift not_kyberMismatchOnKeygen_of_shift
   not_macTagForgeryOrCollisionKg_of_shift shiftPreKeyRep shift_context_of_explains
   trialTermsKg_eq_map_shift whisperTrialsKeygen_eq_map_shift)
open BugInjection.Proofs.Binary.NodesShiftReadyCommon
  (ShiftTermReady filter_vis_flatMap_shift_local trStateProxyRoots_memo_sub_serialize_local)
open BugInjection.Proofs.Binary.NodesDagShiftKit
  (DagExtraDisjoint DagSafeEntryKg dagSafeEntryKg_of_noFlip dagSafeEntryKg_of_shiftTermReady
   dagSafeEntryKg_shiftLocalTR_of_sm2 not_memoCollisionOnKeygen_of_dagSafeEntry
   serialize_pqxdh_extra_dagSafeEntry)

/-! ## 1. All 16 `allDhTs` Public Keys Live in `dagBytesReal` (for M3 Flipped `dhPk` Entries) -/

private def dhPkDagTable : List (Nat × Nat × Nat) :=
  [(0, 21, 27), (5, 22, 28), (10, 23, 29), (22, 65, 68), (24, 67, 69)] ++
  (List.range 11).map fun m => (recvDhsTs m, recvSkId m, recvSkId m + 1)

private theorem dhPkDagTable_ok :
    dhPkDagTable.all (fun e =>
      decide (e.2.1 < dagSize) && isRandOp (dagOp e.2.1) e.1 32 &&
      decide ((dagBytesReal e.2.1).length = 32) &&
      decide (e.2.2 < dagSize) && isDhPkOp (dagOp e.2.2) e.2.1 &&
      (dagOp e.2.2).isAI) = true := by
  decide +kernel

private theorem dhPkDagEntry_of_mem {ts : Nat} (hts : ts ∈ allDhTs)
    {interp' : ExternInterpretation} {S0 : OpaqueSymbolSemantics} {g0 : Ghost}
    (hpinned : CleanGhostPinnedReal interp' S0 g0) :
    ∃ sk_id pk_id, (ts, sk_id, pk_id) ∈ dhPkDagTable ∧ g0.σ ts 32 = dagBytesReal sk_id := by
  simp only [allDhTs, List.mem_cons, List.not_mem_nil, or_false] at hts
  rcases hts with rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨21, 27, by decide, hpinned.base.sig0⟩
  · exact ⟨22, 28, by decide, hpinned.base.sig5⟩
  · exact ⟨23, 29, by decide, hpinned.base.sig10⟩
  · exact ⟨65, 68, by decide, hpinned.base.sig22⟩
  · exact ⟨67, 69, by decide, hpinned.base.sig24⟩
  · exact ⟨recvSkId 0, recvSkId 0 + 1, by decide, hpinned.recv_dhs 0 (by decide)⟩
  · exact ⟨recvSkId 1, recvSkId 1 + 1, by decide, hpinned.recv_dhs 1 (by decide)⟩
  · exact ⟨recvSkId 2, recvSkId 2 + 1, by decide, hpinned.recv_dhs 2 (by decide)⟩
  · exact ⟨recvSkId 3, recvSkId 3 + 1, by decide, hpinned.recv_dhs 3 (by decide)⟩
  · exact ⟨recvSkId 4, recvSkId 4 + 1, by decide, hpinned.recv_dhs 4 (by decide)⟩
  · exact ⟨recvSkId 5, recvSkId 5 + 1, by decide, hpinned.recv_dhs 5 (by decide)⟩
  · exact ⟨recvSkId 6, recvSkId 6 + 1, by decide, hpinned.recv_dhs 6 (by decide)⟩
  · exact ⟨recvSkId 7, recvSkId 7 + 1, by decide, hpinned.recv_dhs 7 (by decide)⟩
  · exact ⟨recvSkId 8, recvSkId 8 + 1, by decide, hpinned.recv_dhs 8 (by decide)⟩
  · exact ⟨recvSkId 9, recvSkId 9 + 1, by decide, hpinned.recv_dhs 9 (by decide)⟩
  · exact ⟨recvSkId 10, recvSkId 10 + 1, by decide, hpinned.recv_dhs 10 (by decide)⟩

private theorem allDhTs_dhPk_dag {interp' : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {g0 : Ghost} {b : Bytes}
    (hReal : RealPrimsMatch interp') (hpinned : CleanGhostPinnedReal interp' S0 g0)
    (hb : ∃ ts ∈ allDhTs, b = randTerm ts 32) :
    ∃ pk_id < dagSize,
      dagShape dagOp dagSize pk_id = dhPk b ∧
      pubBytes interp' (gamma interp' S0 g0 b) = dagBytesReal pk_id ∧
      (dagOp pk_id).isAI = true := by
  obtain ⟨ts, hts, rfl⟩ := hb
  obtain ⟨sk_id, pk_id, hmem, hsig⟩ := dhPkDagEntry_of_mem hts hpinned
  have hchk := List.all_eq_true.mp dhPkDagTable_ok (ts, sk_id, pk_id) hmem
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  obtain ⟨⟨⟨⟨⟨hsk_lt, hsk_op⟩, hsk_len32⟩, hpk_lt⟩, hpk_op⟩, hpk_ai⟩ := hchk
  have t_sk := termAtReal_rand_b (interp := interp') (S := S0) (g := g0) (pts := [])
    hsig (Bool.and_eq_true_iff.mpr ⟨decide_eq_true hsk_lt, hsk_op⟩)
  have t_pk := termAtReal_dhPk_b hReal
    (Bool.and_eq_true_iff.mpr ⟨decide_eq_true hpk_lt, hpk_op⟩) t_sk
  have hsh : dagShape dagOp dagSize pk_id = dhPk (randTerm ts 32) := by
    rw [← t_pk.2.2.1]
    exact gamma'_shape_of_transparent interp' S0 g0
      (transparent_dhPk.mpr ((transparent_randTerm ts 32).mpr (by decide)))
  have hsk_len : (gamma interp' S0 g0 (randTerm ts 32)).length = 32 := by
    rw [show randTerm ts 32 = rnd ts 32 from rfl, t_sk.gamma_eq]; exact hsk_len32
  have hpub : pubBytes interp' (gamma interp' S0 g0 (randTerm ts 32)) = dagBytesReal pk_id := by
    unfold pubBytes
    rw [interp_x25519Pub_real hReal hsk_len, ← gamma_dhPk_real S0 g0 hReal hsk_len]
    exact t_pk.gamma_eq
  exact ⟨pk_id, hpk_lt, hsh, hpub, hpk_ai⟩

/-! ## 2. Direct `NoDhFlip`-Free `MemoCollisionOnKeygen` Refutation via `NodesDagShiftKit` -/

noncomputable abbrev evInterp' (interp : ExternInterpretation) : ExternInterpretation :=
  patchInterpForKeygen interp setup (keygenLrKyberSeed keygenSetup.coinsB)

noncomputable abbrev evR0 (interp : ExternInterpretation) : ProtocolSetup :=
  compRecordsReal (evInterp' interp) setup

noncomputable abbrev evS0 (interp : ExternInterpretation) : OpaqueSymbolSemantics :=
  bridgeSem interp keygenSetup

noncomputable abbrev evG0 (interp : ExternInterpretation) : Ghost :=
  gClean (evR0 interp) clsReal

private theorem ev_dagExtraDisjoint :
    DagExtraDisjoint dagSize dagBytesReal (fun id => (dagOp id).isAI)
      (shiftExtraLeavesKg keygenSetup false) := by
  obtain ⟨hExSelf, hExPair⟩ := ev_extraLeaves_self_ok
  refine ⟨fun e he => (hExSelf e he).1, fun e he => (hExSelf e he).2,
    fun e he id hid => (ev_extraLeaves_dag_disjoint hid e he).1, hExPair,
    fun id hid hai e he => (ev_extraLeaves_dag_disjoint hid e he).2 hai, ?_,
    fun hid hai => dag_no_ai_0100_real hid hai, dag_no_collision_real⟩
  intro id hid hai
  have hn := dag_nodes_ok_real id hid
  unfold dagNodeOkReal at hn
  simp only [hai, Bool.not_true, Bool.false_or, Bool.and_eq_true, decide_eq_true_eq] at hn
  exact hn.2.1

private theorem not_memoCollisionOnKeygen_evicted
    {interp : ExternInterpretation}
    {rawDirA rawDirB : DY.Libsignal.Composed.Refinement.Cli.DirectorySnapshot}
    {g0 : Ghost} {tr0 trN : ExecTrace} {vis0 : List VisEntry} {newTerms0 : List Bytes}
    (hc : ExternContractsHoldKeygen interp)
    (hcompat : KeygenCompatLegacy keygenSetup setup rawDirA rawDirB)
    (hgs0 : GhostAndSemMatchSetup (evInterp' interp) (evR0 interp) (evS0 interp) g0)
    (hpref0 : setupTrace (evR0 interp) ≤ tr0) (hprefN : setupTraceN keygenSetup ≤ trN)
    (hr : ShiftTraceRel 22 12 tr0 trN)
    (hNoPost : ∀ i, 22 ≤ i → tr0.getLocalStateAt PQXDHState i = none)
    (hReal : RealPrimsMatch (evInterp' interp))
    (hpinned : CleanGhostPinnedReal (evInterp' interp) (evS0 interp) g0)
    (hAnc : ∀ ls ∈ storedStates (evR0 interp) tr0,
      [0x01#8, 0x00#8] <:+
        gamma (evInterp' interp) (evS0 interp) g0 (stateAnchorPair ls).1 ++
        gamma (evInterp' interp) (evS0 interp) g0 (stateAnchorPair ls).2)
    (hOkNew : ∀ t ∈ newTerms0, ShiftOkEv t)
    (hOkSends : ∀ t ∈ (vis0.filter (·.kind == .send)).flatMap (·.terms), ShiftOkEv t)
    (hOkSts : ∀ ls ∈ storedStates (evR0 interp) tr0, ∀ r ∈ trStateProxyRoots ls, ShiftOkEv r)
    (hOkPts : ∀ t ∈ plaintextTerms vis0, ShiftOkEv t)
    (hPref : ∀ t ∈ prefixTerms (evR0 interp) tr0 vis0,
      SafeMemo2Real (evInterp' interp) (evS0 interp) g0 (plaintextTerms vis0) t)
    (hNew : ∀ t ∈ newTerms0,
      SafeMemo2Real (evInterp' interp) (evS0 interp) g0 (plaintextTerms vis0) t) :
    ¬ MemoCollisionOnKeygen interp keygenSetup (realOpaqueSem interp)
      (shiftGhost keygenSetup 22 12 g0) (fun u => u.AttackerKnows trN) trN
      (vis0.map (shiftVisEntry 22 12)) (newTerms0.map (shiftTerm 22 12)) [] := by
  let interp' := evInterp' interp; let r0c := evR0 interp
  let S0 := evS0 interp; let SN := realOpaqueSem interp
  let gN := shiftGhost keygenSetup 22 12 g0; let pts0 := plaintextTerms vis0
  have hA := hcompat.1; have hB := hcompat.2.1
  have hnA := hcompat.2.2.2.2.1; have hnB := hcompat.2.2.2.2.2.1
  have hNeR : r0c.alice ≠ r0c.bob := by simp [r0c, compRecordsReal]
  have hr0_rnd := Symbolic.Swarm.CREF.b1_setupRandomsAt_eq r0c hNeR
  have hσ_eq : ∀ ts, (ts, 64) ∈ [(11, 64), (16, 64), (17, 64)] → g0.σ ts 64 = fillFresh ts 64 :=
    fun ts hmem => by
      have h := hgs0.1 (ts, 64) (by
        rw [hr0_rnd]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with h1 | h1 | h1 <;>
          (injection h1 with hts _; subst hts; simp [r0c, compRecordsReal]))
      simpa [r0c, compRecordsReal, Symbolic.BugInjection.PQXDHSpqrSetup.fresh] using h
  have h11 := hσ_eq 11 (by simp); have h16 := hσ_eq 16 (by simp); have h17 := hσ_eq 17 (by simp)
  have h16_in : (16, 64, keygenLrKyberSeed keygenSetup.coinsB) ∈ shiftExtraLeavesKg keygenSetup false := by
    simp [shiftExtraLeavesKg]
  have hshift_safe : ∀ t0, ShiftOkEv t0 → SafeMemo2Real interp' S0 g0 pts0 t0 →
      ∀ z ∈ (gamma' interp SN gN (shiftTerm 22 12 t0)).memo,
        DagSafeEntryKg 22 12 dagSize (dagShape dagOp dagSize) dagBytesReal (fun id => (dagOp id).isAI)
          (shiftExtraLeavesKg keygenSetup false) (pts0.map (shiftTerm 22 12)) z :=
    fun t0 hok hsm => dagSafeEntryKg_of_shiftTermReady hc (by decide) h11 h16 h17 h16_in
      (fun _ hb => allDhTs_dhPk_dag hReal hpinned hb) hsm
      ⟨⟨hok.1, hok.2.1, hok.2.2.1, hok.2.2.2.1⟩, hok.2.2.2.2⟩
  have hsendsN := filter_vis_flatMap_shift_local 22 12 .send vis0
  have hptsN : plaintextTermsKg (vis0.map (shiftVisEntry 22 12)) = pts0.map (shiftTerm 22 12) :=
    filter_vis_flatMap_shift_local 22 12 .pt vis0
  have hstsN : storedStatesN keygenSetup trN = (storedStates r0c tr0).map (shiftLocalTR 22 12) :=
    shiftTraceRel_storedStates keygenSetup r0c hA hB hNeR hnA hnB hr
  refine not_memoCollisionOnKeygen_of_dagSafeEntry (L₀ := 22) (Δ := 12)
    (dagShapeOf := dagShape dagOp dagSize) ev_dagExtraDisjoint ?_ ?_
  · intro tN htN z hz; rw [hptsN]
    dsimp only [prefixTermsKeygen, principalTermsKeygen] at htN
    rw [hsendsN, hstsN, hptsN] at htN
    simp only [List.mem_append, List.mem_map] at htN
    rcases htN with ((⟨t₂, hsend, rfl⟩ | ⟨lsN, ⟨ls, hls, rfl⟩, rfl⟩) | hsec) | ⟨t₂, hpt, rfl⟩
    · exact hshift_safe t₂ (hOkSends t₂ hsend)
        (hPref t₂ (by simp [prefixTerms, principalTerms, hsend])) z hz
    · exact dagSafeEntryKg_shiftLocalTR_of_sm2 hc (by decide) h11 h16 h17 h16_in
        (fun _ hb => allDhTs_dhPk_dag hReal hpinned hb)
        (hPref (DY.Comparse.serialize ls) (by
          simp only [prefixTerms, principalTerms, List.mem_append, List.mem_map]
          exact Or.inl (Or.inl (Or.inr ⟨ls, hls, rfl⟩))))
        (fun r hr => let h := hOkSts ls hls r hr; ⟨⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩, h.2.2.2.2⟩)
        (hAnc ls hls) z hz
    · rcases storedSecretsKg_decomp hA hB hnA hnB hpref0 hprefN hr hNoPost hsec with
          ⟨t0, ht0_sec, rfl, hok_t0⟩ | ⟨ls, rfl, hpart, ts, sz, hsz, hsk_eq, hmem_ex⟩
      · exact dagSafeEntryKg_of_noFlip hc (by decide) h11 h16 h17 h16_in
          (hPref t0 (by simp [prefixTerms, principalTerms, ht0_sec])) hok_t0 z hz
      · exact serialize_pqxdh_extra_dagSafeEntry hpart hsz hsk_eq hmem_ex z hz
    · exact hshift_safe t₂ (hOkPts t₂ hpt)
        (hPref t₂ (by simp only [prefixTerms, List.mem_append]; exact Or.inr hpt)) z hz
  · intro tN htN z hz; rw [hptsN]
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp htN
    exact hshift_safe t (hOkNew t ht) (hNew t ht) z hz

/-! ## 3. Exported Call-3 (`bobStart`) and Whisper/Replay Non-Collision Theorems -/

theorem not_bobStartCollides_clean3_keygen {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kb : KeygenBoot Rel keygenSetup}
    {pKg p0 : PreKeyFields}
    (hc : ExternContractsHoldKeygen interp) (hreal : RealPrimsMatchKg interp)
    (hPub : KeygenPublicMatches interp keygenSetup (realOpaqueSem interp) kb)
    (hcompat : KeygenCompatLegacy keygenSetup setup kb.rawDirA kb.rawDirB)
    (hCompatClean : GhostAndSemMatchSetup
      (evInterp' interp) (evR0 interp) (evS0 interp) (evG0 interp))
    (hClean : ∀ s ∈ ssClean clsReal cleanSpqrIdxs 3, IsCleanShiftStep s)
    (hNetSafe : StepsNetSafe (ssClean clsReal cleanSpqrIdxs 3))
    (hp0 : parsePreKeyWire (ev 3).input = some p0)
    (hkpk : pKg.kyberPreKeyId = some 1#32)
    (hpkKg : pKg.preKeyId = none) (hpk0 : p0.preKeyId = none)
    (hbk : pKg.baseKey = p0.baseKey) (hct : pKg.kyberCiphertext = p0.kyberCiphertext)
    (hinner : pKg.inner = p0.inner) :
    let rC := evR0 interp
    ¬ BobSessionStartCollidesOrImplicitRejectsOnKeygen interp CryptoGames.MLKEM.kyber1024KeyPair
      keygenSetup (realOpaqueSem interp)
      (shiftGhost keygenSetup 22 12 (gClean rC clsReal))
      (runTraceN keygenSetup ((ssClean clsReal cleanSpqrIdxs 3).map (shiftStep 22 12)))
      ((visClean rC clsReal 3).map (shiftVisEntry 22 12))
      (honestSaltsOfKeygen keygenSetup ((ssClean clsReal cleanSpqrIdxs 3).map (shiftStep 22 12)))
      pKg (shiftPreKeyRep 22 12 (cleanPreKeyRep rC clsReal cleanSpqrIdxs)) := by
  dsimp only
  let rC := evR0 interp; let g := evG0 interp
  let tr0 := runTrace rC (ssClean clsReal cleanSpqrIdxs 3)
  let trN := runTraceN keygenSetup ((ssClean clsReal cleanSpqrIdxs 3).map (shiftStep 22 12))
  let vis0 := visClean rC clsReal 3
  let salts0 := honestSaltsOf rC (ssClean clsReal cleanSpqrIdxs 3)
  let x0 := cleanPreKeyRep rC clsReal cleanSpqrIdxs
  let msg1 := encSig (stA1c clsReal) (rnd 39 (clsReal 1)) (pqKey1 clsReal) (rnd 38 32)
  have hfit0 := evictedCompFitsReal_of_pinned (cliSetupMatchesRealPinned_of_keygen hc hreal hcompat)
  have hSpqrMatch := realSpqrMatch_bridgeSem interp keygenSetup
  have hex0 := explains_ssClean_real hfit0 hSpqrMatch hCompatClean (m := 3) (by decide)
  obtain ⟨hr, _, hsalts_eq, hsalts_ok, hpref0, hprefN⟩ :=
    shift_context_of_explains hcompat hClean hNetSafe hex0
  have hL0 : baseLen setup.withOpk = 22 := rfl; have hD0 : extraDelta setup.withOpk = 12 := rfl
  rw [hL0, hD0] at hr hsalts_eq
  obtain ⟨_, hct_ok, hmsg_ok, hp_msg, hmac_ok, hOkNew, hctxs_ok⟩ :=
    cleanPreKeyRep_at_3_shift_props hfit0 hpk0
  obtain ⟨hOkSends, hOkPts⟩ := visClean_sends_and_pts_shiftOk hfit0 (k := 3) (by decide)
  have hNoBob0 := not_bobStartCollides_clean_real hfit0 hSpqrMatch hCompatClean hp0
  have hpN := shiftTerm_parseTrSignalMsg_of_macLenOk 22 12 hp_msg hmac_ok
  have hm_dh := dhNormalized_parseTrSignalMsg hmsg_ok.1 hp_msg
  have hm_s := strictShiftSafe_parseTrSignalMsg hp_msg hmsg_ok.2.2.1
  have hbt := bobTrialsKeygen_eq_map_shift (interp' := evInterp' interp) (msg0 := msg1)
    hcompat.1 hcompat.2.1 hcompat.2.2.2.2.1 hcompat.2.2.2.2.2.1 hr hkpk
    (Or.inl ⟨hpkKg, hpk0⟩) (congrArg (List.take 33) hbk) hinner hct_ok.1
  rw [hL0, hD0] at hbt
  have hnew_eq :
      [(shiftPreKeyRep 22 12 x0).ek, (shiftPreKeyRep 22 12 x0).ct, (shiftPreKeyRep 22 12 x0).msg] ++
        (bobTrialsKeygen keygenSetup trN pKg (shiftPreKeyRep 22 12 x0) (shiftTRSignalMsg 22 12 msg1)).flatMap
          (trialTermsKg (salts0.map (shiftTerm 22 12)) (shiftTRSignalMsg 22 12 msg1)) =
      ([x0.ek, x0.ct, x0.msg] ++ (bobTrials rC tr0 p0 x0 msg1).flatMap (trialTerms salts0 msg1)).map
        (shiftTerm 22 12) := by
    dsimp only [trN, x0, tr0, rC, evR0, evInterp']
    rw [hbt, List.map_append, List.flatMap_map, List.map_flatMap]
    simp only [shiftPreKeyRep, List.map_cons, List.map_nil]
    refine congrArg (List.append _) (List.flatMap_congr fun ctx0 hctx0 => ?_)
    exact trialTermsKg_eq_map_shift 22 12 (fun s hs => (hsalts_ok s hs).1)
      (fun sd hsd => ((hctxs_ok ctx0 hctx0).2.2.2.2.2 sd hsd).1) hm_dh.2.2.2.1
  rw [hsalts_eq]
  unfold BobSessionStartCollidesOrImplicitRejectsOnKeygen; dsimp only [shiftPreKeyRep]; rw [hpN]
  unfold BobSessionStartCollidesOrImplicitRejectsOn at hNoBob0; rw [hp_msg] at hNoBob0
  rintro (hKyberKg | hMemoKg | hMacKg)
  · exact not_kyberMismatchOnKeygen_of_shift hc hreal hPub hcompat hCompatClean
      hkpk hct hct_ok.1 hct_ok.2.2.1 (fun h => hNoBob0 (Or.inl h)) hKyberKg
  · change MemoCollisionOnKeygen interp keygenSetup (realOpaqueSem interp)
        (shiftGhost keygenSetup 22 12 g) (fun u => u.AttackerKnows trN) trN
        (vis0.map (shiftVisEntry 22 12)) _ [] at hMemoKg
    dsimp only [shiftPreKeyRep] at hnew_eq
    rw [hnew_eq] at hMemoKg
    have hst_r : storedStates rC tr0 = (allStates24 clsReal).take 3 := by
      unfold storedStates; dsimp only [tr0]
      rw [runTrace_eq_r0_real hfit0, setupTrace_eq_r0_real hfit0]
      exact (summary_at_3 clsReal cleanSpqrIdxs).1
    obtain ⟨hPref, hNew⟩ := safeMemo2_bobStart3_real hfit0 hSpqrMatch hCompatClean hpk0 hp_msg
    exact not_memoCollisionOnKeygen_evicted hc hcompat hCompatClean hpref0 hprefN hr
      (noPostPqSt_ssClean_3 hfit0) hfit0.1.2.2 (gClean_pinned_real hfit0 hCompatClean)
      (fun ls hls => allStates24_anchor_ends0100 (List.mem_of_mem_take (hst_r ▸ hls)))
      hOkNew hOkSends
      (fun ls hls => allStates24_trStateProxyRoots_shiftOk (List.mem_of_mem_take (hst_r ▸ hls)))
      hOkPts hPref hNew hMemoKg
  · change DY.Libsignal.Composed.Refinement.Keygen.MacTagForgeryOrCollisionKg interp
        (realOpaqueSem interp) (shiftGhost keygenSetup 22 12 g) (fun u => u.AttackerKnows trN)
        (salts0.map (shiftTerm 22 12)) (shiftTRSignalMsg 22 12 msg1)
        (bobTrialsKeygen keygenSetup trN pKg (shiftPreKeyRep 22 12 x0) (shiftTRSignalMsg 22 12 msg1)) at hMacKg
    dsimp only [trN, x0] at hMacKg; rw [hbt] at hMacKg
    exact not_macTagForgeryOrCollisionKg_of_shift hc hCompatClean hr hm_dh.1 hm_s.1 hm_dh.2.1 hm_s.2.1
      hsalts_ok hctxs_ok (fun h => hNoBob0 (Or.inr (Or.inr h))) hMacKg

theorem not_recvCollisionOnKeygen_clean {Rel : Inputs → Option Outcome → Prop}
    {interp : ExternInterpretation} {kb : KeygenBoot Rel keygenSetup} {k : Nat}
    (hc : ExternContractsHoldKeygen interp) (hreal : RealPrimsMatchKg interp)
    (hcompat : KeygenCompatLegacy keygenSetup setup kb.rawDirA kb.rawDirB)
    (hCompatClean : GhostAndSemMatchSetup
      (evInterp' interp) (evR0 interp) (evS0 interp) (evG0 interp))
    (hClean : ∀ s ∈ ssClean clsReal cleanSpqrIdxs k, IsCleanShiftStep s)
    (hNetSafe : StepsNetSafe (ssClean clsReal cleanSpqrIdxs k))
    (hk : k ∈ whisperOrReplayIndices) :
    let rC := evR0 interp
    ¬ RecvCollisionOnKeygen interp keygenSetup (realOpaqueSem interp)
      (shiftGhost keygenSetup 22 12 (gClean rC clsReal))
      (runTraceN keygenSetup ((ssClean clsReal cleanSpqrIdxs k).map (shiftStep 22 12)))
      ((visClean rC clsReal k).map (shiftVisEntry 22 12))
      (honestSaltsOfKeygen keygenSetup ((ssClean clsReal cleanSpqrIdxs k).map (shiftStep 22 12)))
      (shiftTerm 22 12 (cleanRecvTerm rC clsReal cleanSpqrIdxs k)) := by
  dsimp only
  let rC := evR0 interp; let g := evG0 interp
  let tr0 := runTrace rC (ssClean clsReal cleanSpqrIdxs k)
  let trN := runTraceN keygenSetup ((ssClean clsReal cleanSpqrIdxs k).map (shiftStep 22 12))
  let vis0 := visClean rC clsReal k
  let salts0 := honestSaltsOf rC (ssClean clsReal cleanSpqrIdxs k)
  let t0 := cleanRecvTerm rC clsReal cleanSpqrIdxs k
  have hk24 : k ≤ 24 := by
    simp only [whisperOrReplayIndices, List.mem_cons, List.not_mem_nil, or_false] at hk; omega
  have hfit0 := evictedCompFitsReal_of_pinned (cliSetupMatchesRealPinned_of_keygen hc hreal hcompat)
  have hSpqrMatch := realSpqrMatch_bridgeSem interp keygenSetup
  have hex0 := explains_ssClean_real hfit0 hSpqrMatch hCompatClean hk24
  obtain ⟨hr, hts, hsalts_eq, hsalts_ok, hpref0, hprefN⟩ :=
    shift_context_of_explains hcompat hClean hNetSafe hex0
  have hL0 : baseLen setup.withOpk = 22 := rfl; have hD0 : extraDelta setup.withOpk = 12 := rfl
  obtain ⟨msg0, ht0_ok, hp0, hmac_ok, hOkNew, hctxs_ok⟩ :=
    cleanRecvTerm_whisper_shift_props (S := evS0 interp) (g := g) hfit0 hk
  obtain ⟨hOkSends, hOkPts⟩ := visClean_sends_and_pts_shiftOk hfit0 hk24
  have hNoRecv0 := not_recvCollisionOn_clean_real hfit0 hSpqrMatch hk hCompatClean
  have hpN := shiftTerm_parseTrSignalMsg_of_macLenOk 22 12 hp0 hmac_ok
  have hmsg_dh := dhNormalized_parseTrSignalMsg ht0_ok.1 hp0
  have hmsg_s := strictShiftSafe_parseTrSignalMsg hp0 ht0_ok.2.2.1
  have htr := whisperTrialsKeygen_eq_map_shift hc hcompat hCompatClean hr hts
    hmsg_dh.2.2.1 hmsg_s.2.2.1
  rw [hL0] at hts; rw [hL0, hD0] at hr hsalts_eq htr
  have hnew_eq :
      shiftTerm 22 12 t0 ::
        (whisperTrialsKeygen interp keygenSetup (realOpaqueSem interp) (shiftGhost keygenSetup 22 12 g)
          trN (shiftTRSignalMsg 22 12 msg0)).flatMap
          (trialTermsKg (salts0.map (shiftTerm 22 12)) (shiftTRSignalMsg 22 12 msg0)) =
      (t0 :: (whisperTrials (evInterp' interp) rC (evS0 interp) g tr0 msg0).flatMap
        (trialTerms salts0 msg0)).map (shiftTerm 22 12) := by
    dsimp only [g, trN, tr0, rC, evG0, evR0, evS0, evInterp']
    rw [htr, List.flatMap_map, List.map_cons, List.map_flatMap]
    refine congrArg (List.cons _) (List.flatMap_congr fun ctx0 hctx0 => ?_)
    exact trialTermsKg_eq_map_shift 22 12 (fun s hs => (hsalts_ok s hs).1)
      (fun sd hsd => ((hctxs_ok ctx0 hctx0).2.2.2.2.2 sd hsd).1) hmsg_dh.2.2.2.1
  rw [hsalts_eq]; unfold RecvCollisionOnKeygen; rw [hpN]
  unfold RecvCollisionOn at hNoRecv0; rw [hp0] at hNoRecv0
  rintro (hMemoKg | hMacKg)
  · change MemoCollisionOnKeygen interp keygenSetup (realOpaqueSem interp)
        (shiftGhost keygenSetup 22 12 g) (fun u => u.AttackerKnows trN) trN
        (vis0.map (shiftVisEntry 22 12)) _ [] at hMemoKg
    rw [hnew_eq] at hMemoKg
    have hst_r : storedStates rC tr0 = (allStates24 clsReal).take k := by
      unfold storedStates; dsimp only [tr0]
      rw [runTrace_eq_r0_real hfit0, setupTrace_eq_r0_real hfit0]
      exact (summary_at_whisperOrReplay clsReal cleanSpqrIdxs hk).1
    obtain ⟨hPref, hNew⟩ := safeMemo2_whisper_real hfit0 hSpqrMatch hk hCompatClean hp0
    exact not_memoCollisionOnKeygen_evicted hc hcompat hCompatClean hpref0 hprefN hr
      (noPostPqSt_ssClean_whisper hfit0 hk) hfit0.1.2.2 (gClean_pinned_real hfit0 hCompatClean)
      (fun ls hls => allStates24_anchor_ends0100 (List.mem_of_mem_take (hst_r ▸ hls)))
      hOkNew hOkSends
      (fun ls hls => allStates24_trStateProxyRoots_shiftOk (List.mem_of_mem_take (hst_r ▸ hls)))
      hOkPts hPref hNew hMemoKg
  · rw [htr] at hMacKg
    exact not_macTagForgeryOrCollisionKg_of_shift hc hCompatClean hr hmsg_dh.1 hmsg_s.1
      hmsg_dh.2.1 hmsg_s.2.1 hsalts_ok hctxs_ok (fun h => hNoRecv0 (Or.inr h)) hMacKg

end Symbolic.BugInjection.Disproofs.Impl.EvictedChainSkippedKey.NodesMemoCol
