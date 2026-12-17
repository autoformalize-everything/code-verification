/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Mutants.Synthetic.Bug12.Witness
public import BugInjection.Proofs.Binary.Nodes7003Common
public import BugInjection.Proofs.Binary.NodesShiftReadyCommon
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
public import BugInjection.Proofs.Spec.SyntheticDecryptCloneNotPersisted.RealDag7003
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import DyLeanLemmas.DY.Bytes.Basic

/-!
# Keygen Shift-Lift Helpers for `DecryptCloneNotPersisted` (`NodesHelper.lean`)

Provides `extraLeavesDisjoint_of_realSafeMemo`, `dcp_m3_of_realSafeMemo`, kernel certificates
discharging `ShiftLiftMemo.ExtraLeavesDisjoint` from `RealDag7003.RealSafeMemo`, and the
DCP-specific `ShiftTermReady` / `NoRand32_1` bundles on top of `Nodes7003Common`.
-/

public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 400000

namespace Symbolic.BugInjection.Disproofs.Impl.DecryptCloneNotPersisted.NodesHelper

open scoped LibsignalBinary.Proofs.Common.RflKernel
open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (ExecTrace)
open DY.DiffieHellman (dhPk)
open DY.PQKem (kemPk kemEncap)
open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH (agree pqxdhIkm)
open DY.Libsignal.TripleRatchet (createChain kdfCk)
open DY.Libsignal.Composed.Refinement
  (Ghost OpaqueSymbolSemantics ProtocolSetup VisEntry gamma gamma' plaintextTerms prefixTerms
   principalTerms randTerm storedSecrets storedStates)
open Symbolic.BugInjection.Synthetic.Witnesses.DecryptCloneNotPersistedCli (keygenSetup)
open BugInjection.Proofs.Binary.NodesShiftReadyCommon
  (ShiftTermReady shiftTermReady_createChain_dhPk shiftTermReady_kdfCk shiftTermReady_rand_32)
open BugInjection.Proofs.Binary.Nodes7003Common
  (IsDhSk7003 NoRand32_1 base7003TermsReady noRand32_1_agree_dhPk noRand32_1_computeMac
   noRand32_1_concat noRand32_1_createChain_dhPk noRand32_1_dhPk noRand32_1_kdfCk
   noRand32_1_kemEncap noRand32_1_kemPk noRand32_1_lit noRand32_1_pqxdhKdf noRand32_1_rand
   noRand32_1_spqrChainKey noRand32_1_spqrInit noRand32_1_spqrSend noRand32_1_sym
   noRand32_1_trMsgKeys noRand32_1_trWire)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag (stateAnchorPair)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm (tRnd)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.TraceEvents7003
  (pt1M1Bytes pt1M2Bytes pt3M2Bytes)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Data
  (ckInitId dhsAId dhsBId ekId ikAId ikBId opOf pk0Id pk1Id pk2Id pk4Id pk5Id pqskBId r22Id spkBId
   stA1CksId)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Defs
  (dagPairwiseOkExcept_eq_of_ai dagShape IsU32SmallBytes)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Nodes
  (cB'Pure cB'Pure_chainKey_eq encMsg1Pure encSig1Pure gClean7003 key0Pure o1Pure stA0Pure stA1Pure)
open Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.RealDag7003
  (RealCommonNodes RealNonAiSafeBytes RealSafeEntry RealSafeMemo gamma_of_realTermAt realBytesOf
   realDagPairwiseNoCollide realDagSize realNotAnyAiNodeBytes_ne)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftCore (transparent_randTerm)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftMemo
  (ExtraLeavesDisjoint shiftExtraLeavesBytesDisjointBool shiftExtraLeavesKg shiftPqxdhSerNameBytes)

/-! ## 1. `RealSafeMemo` → `ExtraLeavesDisjoint` Builder & Kernel Certificates -/

@[expose] def dcpU32SmallList : List HwBytes :=
  [ [0#8, 0#8, 0#8, 0#8], [0#8, 0#8, 0#8, 1#8], [1#8, 0#8, 0#8, 0#8],
    [0#8, 0#8, 0#8, 2#8], [2#8, 0#8, 0#8, 0#8] ]

@[expose] def dcpAnchorSfxs : List HwBytes :=
  dcpU32SmallList.map (fun u => realBytesOf ckInitId ++ (u ++ [1#8, 0#8])) ++
  dcpU32SmallList.map (fun u => realBytesOf stA1CksId ++ (u ++ [1#8, 1#8, 0#8]))

@[expose] def dcpAllDagBytes : List HwBytes :=
  (List.range realDagSize).map realBytesOf ++ [pt1M1Bytes, pt1M2Bytes, pt3M2Bytes]

@[expose] def dcpInjDagBytes : List HwBytes :=
  ((List.range realDagSize).filter (fun i => i != 57 && (opOf i).isAI)).map realBytesOf ++
    [pt1M1Bytes, pt1M2Bytes, pt3M2Bytes]

private theorem shapeOf_57_eq :
    Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Data.shapeOf 57 = randTerm 32 1 := by
  unfold Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Data.shapeOf dagShape
  rw [show opOf 57 = .rand 32 1 by decide]; rfl

@[expose] def dcpExtraLeavesNonAiOk (extraLeaves : List (Nat × Nat × HwBytes)) : Bool :=
  extraLeaves.all fun e =>
    decide (8 ≤ e.2.2.length) &&
    ([ikAId, ikBId, spkBId, pqskBId].all fun id =>
      let sfx := realBytesOf id
      !(decide (sfx.length ≤ e.2.2.length) &&
        (e.2.2.drop (e.2.2.length - sfx.length) == sfx)))

private theorem not_suffix_of_check {a b : HwBytes}
    (h : (!(decide (a.length ≤ b.length) && (b.drop (b.length - a.length) == a))) = true) :
    ¬ List.IsSuffix a b := by
  rintro ⟨p, rfl⟩
  have hlen : a.length ≤ (p ++ a).length := by simp
  have hdrop : (p ++ a).drop ((p ++ a).length - a.length) = a := by
    rw [show (p ++ a).length - a.length = p.length by simp, List.drop_left]
  rw [decide_eq_true hlen, Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne] at h
  exact h hdrop

private theorem mem_dcpU32SmallList_of_isU32SmallBytes {u : HwBytes} (hu : IsU32SmallBytes u) :
    u ∈ dcpU32SmallList := by
  rcases hu with rfl | rfl | rfl | rfl | rfl <;> simp [dcpU32SmallList]

theorem extraLeavesDisjoint_of_realSafeMemo
    {interp' : ExternInterpretation} {r0 : ProtocolSetup} {S0 : OpaqueSymbolSemantics} {g0 : Ghost}
    {tr0 : ExecTrace} {vis0 : List VisEntry} {pts newTerms0 : List DY.Bytes}
    {extraLeaves : List (Nat × Nat × HwBytes)}
    (hpts : plaintextTerms vis0 = pts)
    (hsend : ∀ t ∈ (vis0.filter (·.kind == .send)).flatMap (·.terms), RealSafeMemo interp' S0 g0 pts t)
    (hsts : ∀ ls ∈ storedStates r0 tr0, RealSafeMemo interp' S0 g0 pts (DY.Comparse.serialize ls))
    (hsec : ∀ t ∈ storedSecrets tr0, RealSafeMemo interp' S0 g0 pts t)
    (hpt_safe : ∀ t ∈ pts, RealSafeMemo interp' S0 g0 pts t)
    (hnew : ∀ t ∈ newTerms0, RealSafeMemo interp' S0 g0 pts t)
    (hNo57 : ∀ t ∈ newTerms0, NoRand32_1 t)
    (hAnc : ∀ ls ∈ storedStates r0 tr0,
      (gamma interp' S0 g0 (stateAnchorPair ls).1 ++
       gamma interp' S0 g0 (stateAnchorPair ls).2) ∈ dcpAnchorSfxs)
    (hb1 : shiftExtraLeavesBytesDisjointBool dcpAllDagBytes dcpInjDagBytes dcpAnchorSfxs extraLeaves = true)
    (hb2 : dcpExtraLeavesNonAiOk extraLeaves = true) :
    ExtraLeavesDisjoint interp' r0 S0 g0 tr0 vis0 newTerms0 extraLeaves := by
  unfold shiftExtraLeavesBytesDisjointBool at hb1
  simp only [Bool.and_eq_true] at hb1
  obtain ⟨⟨⟨⟨hExAll, hExAnc⟩, hExPair⟩, hExLit⟩, hInjEx⟩ := hb1
  have h_ex_ne_b : ∀ e ∈ extraLeaves, ∀ b ∈ dcpAllDagBytes, e.2.2 ≠ b := fun e he b hb' =>
    bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp hExAll e he) b hb')
  have h_ex_no_anc : ∀ e ∈ extraLeaves, ∀ sfx ∈ dcpAnchorSfxs, ¬ List.IsSuffix sfx e.2.2 :=
    fun e he sfx hsfx => not_suffix_of_check (List.all_eq_true.mp (List.all_eq_true.mp hExAnc e he) sfx hsfx)
  have h_ex_nonAi : ∀ e ∈ extraLeaves, ∀ bs, RealNonAiSafeBytes bs → e.2.2 ≠ bs := by
    intro e he bs hnb heq; subst heq
    have h1 := List.all_eq_true.mp hb2 e he
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    rcases hnb with hlt8 | ⟨id, hid, hsfx⟩ | ⟨u, hu, hsfx | hsfx⟩
    · omega
    · exact not_suffix_of_check (List.all_eq_true.mp h1.2 id hid) hsfx
    · exact h_ex_no_anc e he _
        (List.mem_append_left _ (List.mem_map_of_mem (mem_dcpU32SmallList_of_isU32SmallBytes hu))) hsfx
    · exact h_ex_no_anc e he _
        (List.mem_append_right _ (List.mem_map_of_mem (mem_dcpU32SmallList_of_isU32SmallBytes hu))) hsfx
  have h_safe_ne_ex : ∀ e ∈ extraLeaves, ∀ y, RealSafeEntry pts y → e.2.2 ≠ y.2.2 := by
    intro e he y hy
    rcases hy with ⟨_, hpt⟩ | ⟨_, _, hnb⟩ | ⟨id, hid, _, hb_eq, _⟩
    · refine h_ex_ne_b e he y.2.2 (List.mem_append_right _ ?_)
      rcases hpt with h | h | h <;> rw [h] <;> simp
    · exact h_ex_nonAi e he y.2.2 hnb
    · rw [hb_eq]; exact h_ex_ne_b e he _ (List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr hid)))
  refine ⟨?_, fun e he ls hls => h_ex_no_anc e he _ (hAnc ls hls), ?_, ?_, ?_⟩
  · intro e he y hy
    rcases List.mem_append.mp hy with hy_pref | hy_new
    · obtain ⟨t, ht, hmy⟩ := List.mem_flatMap.mp hy_pref
      dsimp only [prefixTerms, principalTerms] at ht; rw [hpts] at ht
      simp only [List.mem_append, List.mem_map] at ht
      rcases ht with ((hsnd | ⟨ls, hls, rfl⟩) | hsc) | hpt
      · exact h_safe_ne_ex e he y (hsend t hsnd y hmy)
      · exact h_safe_ne_ex e he y (hsts ls hls y hmy)
      · exact h_safe_ne_ex e he y (hsec t hsc y hmy)
      · exact h_safe_ne_ex e he y (hpt_safe t hpt y hmy)
    · obtain ⟨t, ht, hmy⟩ := List.mem_flatMap.mp hy_new
      exact h_safe_ne_ex e he y (hnew t ht y hmy)
  · intro e₁ he₁ e₂ he₂ hsub
    have h1 := List.all_eq_true.mp (List.all_eq_true.mp hExPair e₁ he₁) e₂ he₂
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h1
    rcases h1 with ⟨⟨h1a, h1b⟩, h1c⟩ | h
    · exact ⟨h1a, h1b, h1c⟩
    · exact absurd hsub (not_suffix_of_check h)
  · intro e he
    have h1 := List.all_eq_true.mp hExLit e he
    simp only [Bool.and_eq_true] at h1
    exact ⟨bne_iff_ne.mp h1.1, fun lb hlb => bne_iff_ne.mp (List.all_eq_true.mp h1.2 lb hlb)⟩
  · intro y hy hinj
    obtain ⟨t, ht, hmy⟩ := List.mem_flatMap.mp hy
    have hb_in : y.2.2 ∈ dcpInjDagBytes := by
      rcases hnew t ht y hmy with ⟨_, hpt⟩ | ⟨hn, _, _⟩ | ⟨id, hid, hsh_eq, hb_eq, hai⟩
      · refine List.mem_append_right _ ?_
        rcases hpt with h | h | h <;> rw [h] <;> simp
      · rw [hn] at hinj; cases hinj
      · have hne57 : id ≠ 57 := by
          rintro rfl; rw [shapeOf_57_eq] at hsh_eq
          exact hNo57 t ht interp' S0 g0 y hmy hsh_eq
        rw [hb_eq]
        exact List.mem_append_left _
          (List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr hid,
            Bool.and_eq_true _ _ |>.mpr ⟨bne_iff_ne.mpr hne57, hai hinj⟩⟩))
    have h1 := List.all_eq_true.mp hInjEx y.2.2 hb_in
    simp only [Bool.and_eq_true] at h1
    exact ⟨fun e he => not_suffix_of_check (List.all_eq_true.mp h1.1.1.1 e he),
      fun ls hls => not_suffix_of_check (List.all_eq_true.mp h1.1.1.2 _ (hAnc ls hls)),
      bne_iff_ne.mp h1.1.2, fun lb hlb => bne_iff_ne.mp (List.all_eq_true.mp h1.2 lb hlb)⟩

private theorem dcp_extraLeaves_disj_forced :
    (forceListBV8 keygenSetup.coinsA fun cA =>
     forceListBV8 keygenSetup.coinsB fun cB =>
     forceListBV8 (DY.Libsignal.Composed.Refinement.Keygen.keygenLrKyberSeed cB) fun b0 =>
     forceListBV8 (DY.Libsignal.Composed.Refinement.Keygen.keygenSpkSec cA) fun b1 =>
     forceListBV8 (DY.Libsignal.Composed.Refinement.Keygen.keygenLrKyberSeed cA) fun b2 =>
      shiftExtraLeavesBytesDisjointBool dcpAllDagBytes dcpInjDagBytes dcpAnchorSfxs
        [(16, 64, b0), (22, 32, b1), (28, 64, b2)] &&
      dcpExtraLeavesNonAiOk [(16, 64, b0), (22, 32, b1), (28, 64, b2)]) = true := by
  rfl_kernel

theorem dcp_extraLeaves_disj :
    shiftExtraLeavesBytesDisjointBool dcpAllDagBytes dcpInjDagBytes dcpAnchorSfxs
      (shiftExtraLeavesKg keygenSetup false) = true ∧
    dcpExtraLeavesNonAiOk (shiftExtraLeavesKg keygenSetup false) = true := by
  have h := dcp_extraLeaves_disj_forced
  simp only [forceListBV8_eq] at h
  exact Bool.and_eq_true _ _ |>.mp h

/-! ## 2. Seed-7003 M3 Hypotheses & DCP-Specific `ShiftTermReady` / `NoRand32_1` -/

private theorem shapeOf_pk_eq (pkId skId ts : Nat) (hlt : skId < pkId)
    (hopPk : opOf pkId = .dhPk skId) (hopSk : opOf skId = .rand ts 32) :
    Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Data.shapeOf pkId =
      dhPk (tRnd ts 32) := by
  unfold Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Data.shapeOf
  rw [dagShape, hopPk]; simp only [hlt, ↓reduceIte]; rw [dagShape, hopSk]; rfl

private theorem dcp_dhSk_info {interp' : ExternInterpretation} {S0 : OpaqueSymbolSemantics}
    {pts : List DY.Bytes} (cn : RealCommonNodes interp' S0 pts 64)
    {b : DY.Bytes} (hb : IsDhSk7003 b) :
    ∃ id : Nat, id ∈ [pk0Id, pk1Id, pk2Id, ekId, pk4Id, pk5Id] ∧
      id < realDagSize ∧ (opOf id).isAI = true ∧ id ≠ 57 ∧
      Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Data.shapeOf id = dhPk b ∧
      gamma interp' S0 (gClean7003 false 64 0) (dhPk b) = realBytesOf id := by
  rcases hb with rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨pk0Id, by simp, cn.pk0.1, by decide, by decide,
      shapeOf_pk_eq pk0Id ikAId 0 (by decide) (by decide) (by decide), gamma_of_realTermAt cn.pk0⟩
  · exact ⟨pk1Id, by simp, cn.pk1.1, by decide, by decide,
      shapeOf_pk_eq pk1Id ikBId 5 (by decide) (by decide) (by decide), gamma_of_realTermAt cn.pk1⟩
  · exact ⟨pk2Id, by simp, cn.pk2.1, by decide, by decide,
      shapeOf_pk_eq pk2Id spkBId 10 (by decide) (by decide) (by decide), gamma_of_realTermAt cn.pk2⟩
  · exact ⟨ekId, by simp, cn.ek.1, by decide, by decide,
      shapeOf_pk_eq ekId r22Id 22 (by decide) (by decide) (by decide), gamma_of_realTermAt cn.ek⟩
  · exact ⟨pk4Id, by simp, cn.pk4.1, by decide, by decide,
      shapeOf_pk_eq pk4Id dhsAId 24 (by decide) (by decide) (by decide), gamma_of_realTermAt cn.pk4⟩
  · exact ⟨pk5Id, by simp, cn.pk5.1, by decide, by decide,
      shapeOf_pk_eq pk5Id dhsBId 38 (by decide) (by decide) (by decide), gamma_of_realTermAt cn.pk5⟩

private theorem dcp_pk_ne_pts :
    ([pk0Id, pk1Id, pk2Id, ekId, pk4Id, pk5Id].all fun id =>
      (realBytesOf id != pt1M1Bytes) &&
      (realBytesOf id != pt1M2Bytes) &&
      (realBytesOf id != pt3M2Bytes)) = true := by
  decide

private theorem dcp_pk_pairwise_ne :
    let ids := [pk0Id, pk1Id, pk2Id, ekId, pk4Id, pk5Id]
    (ids.all fun i => ids.all fun j => (i == j) || (realBytesOf i != realBytesOf j)) = true := by
  decide

/-- Bundles all 4 M3 hypotheses (`hM3_eq_shape`, `hM3_ne_extra`, `hM3_no_bad`, `hM3_inj`) for
`IsDhSk7003` from `RealCommonNodes`, `RealSafeMemo`, and `dcp_extraLeaves_disj`. -/
theorem dcp_m3_of_realSafeMemo
    {interp' : ExternInterpretation} {r0 : ProtocolSetup} {S0 : OpaqueSymbolSemantics}
    {tr0 : ExecTrace} {vis0 : List VisEntry} {pts newTerms0 : List DY.Bytes}
    {extraLeaves : List (Nat × Nat × HwBytes)}
    (cn : RealCommonNodes interp' S0 pts 64)
    (hpts : plaintextTerms vis0 = pts)
    (hsend : ∀ t ∈ (vis0.filter (·.kind == .send)).flatMap (·.terms),
      RealSafeMemo interp' S0 (gClean7003 false 64 0) pts t)
    (hsts : ∀ ls ∈ storedStates r0 tr0,
      RealSafeMemo interp' S0 (gClean7003 false 64 0) pts (DY.Comparse.serialize ls))
    (hsec : ∀ t ∈ storedSecrets tr0,
      RealSafeMemo interp' S0 (gClean7003 false 64 0) pts t)
    (hpt_safe : ∀ t ∈ pts,
      RealSafeMemo interp' S0 (gClean7003 false 64 0) pts t)
    (hnew : ∀ t ∈ newTerms0,
      RealSafeMemo interp' S0 (gClean7003 false 64 0) pts t)
    (hAnc : ∀ ls ∈ storedStates r0 tr0,
      (gamma interp' S0 (gClean7003 false 64 0) (stateAnchorPair ls).1 ++
       gamma interp' S0 (gClean7003 false 64 0) (stateAnchorPair ls).2) ∈ dcpAnchorSfxs)
    (hb1 : shiftExtraLeavesBytesDisjointBool dcpAllDagBytes dcpInjDagBytes dcpAnchorSfxs extraLeaves = true) :
    (∀ b, IsDhSk7003 b →
      ∀ y ∈ ((prefixTerms r0 tr0 vis0).flatMap (fun t => (gamma' interp' S0 (gClean7003 false 64 0) t).memo)) ++
            (newTerms0.flatMap (fun t => (gamma' interp' S0 (gClean7003 false 64 0) t).memo)),
        y.2.2 = gamma interp' S0 (gClean7003 false 64 0) (dhPk b) → y.2.1 = dhPk b) ∧
    (∀ b, IsDhSk7003 b → ∀ e ∈ extraLeaves,
      e.2.2 ≠ gamma interp' S0 (gClean7003 false 64 0) (dhPk b)) ∧
    (∀ b, IsDhSk7003 b →
      let bs := gamma interp' S0 (gClean7003 false 64 0) (dhPk b)
      (∀ e ∈ extraLeaves, ¬ List.IsSuffix e.2.2 bs) ∧
      (∀ ls ∈ storedStates r0 tr0,
        ¬ List.IsSuffix
          (gamma interp' S0 (gClean7003 false 64 0) (stateAnchorPair ls).1 ++
           gamma interp' S0 (gClean7003 false 64 0) (stateAnchorPair ls).2) bs) ∧
      bs.length ≠ 1 ∧
      (∀ lb ∈ shiftPqxdhSerNameBytes, bs ≠ lb)) ∧
    (∀ b₁ b₂, IsDhSk7003 b₁ → IsDhSk7003 b₂ →
      gamma interp' S0 (gClean7003 false 64 0) (dhPk b₁) =
      gamma interp' S0 (gClean7003 false 64 0) (dhPk b₂) → b₁ = b₂) := by
  unfold shiftExtraLeavesBytesDisjointBool at hb1
  simp only [Bool.and_eq_true] at hb1
  obtain ⟨⟨⟨⟨hExAll, _⟩, _⟩, _⟩, hInjEx⟩ := hb1
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b hb y hy hyb
    obtain ⟨id, hid_mem, hid, hai, _, hsh_id, hgam_id⟩ := dcp_dhSk_info cn hb
    rw [hgam_id] at hyb
    have hsafe : RealSafeEntry pts y := by
      rcases List.mem_append.mp hy with hy_pref | hy_new
      · obtain ⟨t, ht, hmy⟩ := List.mem_flatMap.mp hy_pref
        dsimp only [prefixTerms, principalTerms] at ht; rw [hpts] at ht
        simp only [List.mem_append, List.mem_map] at ht
        rcases ht with ((hsnd | ⟨ls, hls, rfl⟩) | hsc) | hpt
        · exact hsend t hsnd y hmy
        · exact hsts ls hls y hmy
        · exact hsec t hsc y hmy
        · exact hpt_safe t hpt y hmy
      · obtain ⟨t, ht, hmy⟩ := List.mem_flatMap.mp hy_new
        exact hnew t ht y hmy
    rcases hsafe with ⟨_, hpt⟩ | ⟨_, hnotAi, _⟩ | ⟨id₂, hid₂, hsh₂, hb₂, _⟩
    · have hne := List.all_eq_true.mp dcp_pk_ne_pts id hid_mem
      simp only [Bool.and_eq_true, bne_iff_ne] at hne
      rcases hpt with h | h | h
      · exact absurd (hyb.symm.trans h) hne.1.1
      · exact absurd (hyb.symm.trans h) hne.1.2
      · exact absurd (hyb.symm.trans h) hne.2
    · exact absurd hyb (realNotAnyAiNodeBytes_ne hnotAi hid hai)
    · have hid_eq := dagPairwiseOkExcept_eq_of_ai realDagPairwiseNoCollide
        hid (by unfold realDagSize at hid; omega)
        hid₂ (by unfold realDagSize at hid₂; omega)
        (Or.inl hai) (hyb.symm.trans hb₂)
      rw [hsh₂, ← hid_eq, hsh_id]
  · intro b hb e he
    obtain ⟨id, _, hid, _, _, _, hgam_id⟩ := dcp_dhSk_info cn hb
    rw [hgam_id]
    exact bne_iff_ne.mp (List.all_eq_true.mp (List.all_eq_true.mp hExAll e he) _
      (List.mem_append_left _ (List.mem_map_of_mem (List.mem_range.mpr hid))))
  · intro b hb
    obtain ⟨id, _, hid, hai, hne57, _, hgam_id⟩ := dcp_dhSk_info cn hb
    dsimp only; rw [hgam_id]
    have hmem : realBytesOf id ∈ dcpInjDagBytes :=
      List.mem_append_left _
        (List.mem_map_of_mem (List.mem_filter.mpr ⟨List.mem_range.mpr hid,
          Bool.and_eq_true _ _ |>.mpr ⟨bne_iff_ne.mpr hne57, hai⟩⟩))
    have h1 := List.all_eq_true.mp hInjEx _ hmem
    simp only [Bool.and_eq_true] at h1
    exact ⟨fun e he => not_suffix_of_check (List.all_eq_true.mp h1.1.1.1 e he),
      fun ls hls => not_suffix_of_check (List.all_eq_true.mp h1.1.1.2 _ (hAnc ls hls)),
      bne_iff_ne.mp h1.1.2, fun lb hlb => bne_iff_ne.mp (List.all_eq_true.mp h1.2 lb hlb)⟩
  · intro b₁ b₂ hb₁ hb₂ hgam
    obtain ⟨id₁, hmem₁, _, _, _, hsh₁, hgam₁⟩ := dcp_dhSk_info cn hb₁
    obtain ⟨id₂, hmem₂, _, _, _, hsh₂, hgam₂⟩ := dcp_dhSk_info cn hb₂
    rw [hgam₁, hgam₂] at hgam
    have hcheck := List.all_eq_true.mp (List.all_eq_true.mp dcp_pk_pairwise_ne id₁ hmem₁) id₂ hmem₂
    simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hcheck
    rcases hcheck with rfl | hne
    · have hdh : dhPk b₁ = dhPk b₂ := hsh₁.symm.trans hsh₂
      change ({ sk := b₁ } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack =
        ({ sk := b₂ } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack at hdh
      exact congrArg DY.DiffieHellman.DhPk.SubF.sk (DY.BytesView.pack_inj.mp hdh)
    · exact absurd hgam hne

theorem dcp_aa_ready :
    ShiftTermReady IsDhSk7003 (createChain stA0Pure.rk (dhPk (tRnd 24 32)) (tRnd 24 32)).2 ∧
    ShiftTermReady IsDhSk7003 (kdfCk (createChain stA0Pure.rk (dhPk (tRnd 24 32)) (tRnd 24 32)).2).1 ∧
    ShiftTermReady IsDhSk7003 (kdfCk (createChain stA0Pure.rk (dhPk (tRnd 24 32)) (tRnd 24 32)).2).2 := by
  have hr24 : ShiftTermReady IsDhSk7003 (tRnd 24 32) := shiftTermReady_rand_32 24
  have hP24 : IsDhSk7003 (tRnd 24 32) := Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
  have hT24 := (transparent_randTerm 24 32).mpr (by decide)
  have ⟨_, hckAA0⟩ := shiftTermReady_createChain_dhPk base7003TermsReady.stA0Rk hr24 hr24 hT24 hT24 hP24 hP24
  have ⟨hckAA1, hseedAA0⟩ := shiftTermReady_kdfCk hckAA0
  exact ⟨hckAA0, hckAA1, hseedAA0⟩

structure DcpNoRand32_1 : Prop where
  ek : NoRand32_1 o1Pure.ek
  ct : NoRand32_1 o1Pure.ct
  rkInit : NoRand32_1 o1Pure.keys.rk
  ckInit : NoRand32_1 o1Pure.keys.ck
  pqrInit : NoRand32_1 o1Pure.keys.pqr
  stA0MyIk : NoRand32_1 stA0Pure.myIk
  stA0PeerIk : NoRand32_1 stA0Pure.peerIk
  stA0Cks : NoRand32_1 stA0Pure.cks
  stA1Cks : NoRand32_1 (stA1Pure 64).cks
  key0 : NoRand32_1 key0Pure
  wire1 : NoRand32_1 (encSig1Pure 64).2.wire
  encMsg1 : NoRand32_1 (encMsg1Pure 64)
  seedA0 : NoRand32_1 (kdfCk stA0Pure.cks).2
  cB'Ck : NoRand32_1 (cB'Pure 64).chainKey
  ckAA0 : NoRand32_1 (createChain stA0Pure.rk (dhPk (tRnd 24 32)) (tRnd 24 32)).2
  ckAA1 : NoRand32_1 (kdfCk (createChain stA0Pure.rk (dhPk (tRnd 24 32)) (tRnd 24 32)).2).1
  seedAA0 : NoRand32_1 (kdfCk (createChain stA0Pure.rk (dhPk (tRnd 24 32)) (tRnd 24 32)).2).2

theorem dcpNoRand32_1 : DcpNoRand32_1 := by
  have hn0 : NoRand32_1 (tRnd 0 32) := noRand32_1_rand (by decide)
  have hn5 : NoRand32_1 (tRnd 5 32) := noRand32_1_rand (by decide)
  have hn10 : NoRand32_1 (tRnd 10 32) := noRand32_1_rand (by decide)
  have hn16 : NoRand32_1 (tRnd 16 64) := noRand32_1_rand (by decide)
  have hn22 : NoRand32_1 (tRnd 22 32) := noRand32_1_rand (by decide)
  have hn23 : NoRand32_1 (tRnd 23 32) := noRand32_1_rand (by decide)
  have hn24 : NoRand32_1 (tRnd 24 32) := noRand32_1_rand (by decide)
  have hn31 : NoRand32_1 (tRnd 31 32) := noRand32_1_rand (by decide)
  have hn32 : NoRand32_1 (tRnd 32 64) := noRand32_1_rand (by decide)
  have ⟨hnct, hnss⟩ := noRand32_1_kemEncap (noRand32_1_kemPk hn16) hn23
  have hnikm : NoRand32_1 (pqxdhIkm (agree (dhPk (tRnd 10 32)) (tRnd 0 32))
      (agree (dhPk (tRnd 5 32)) (tRnd 22 32)) (agree (dhPk (tRnd 10 32)) (tRnd 22 32))
      none (kemEncap (kemPk (tRnd 16 64)) (tRnd 23 32)).2) := by
    unfold pqxdhIkm; dsimp only
    exact noRand32_1_concat (noRand32_1_lit _)
      (noRand32_1_concat (noRand32_1_agree_dhPk hn10 hn0)
        (noRand32_1_concat (noRand32_1_agree_dhPk hn5 hn22)
          (noRand32_1_concat (noRand32_1_agree_dhPk hn10 hn22) hnss)))
  have ⟨hnrkI, hnckI, hnpqrI⟩ := noRand32_1_pqxdhKdf hnikm
  have hnmyIkA : NoRand32_1 stA0Pure.myIk := noRand32_1_concat (noRand32_1_lit _) (noRand32_1_dhPk hn0)
  have hnpeerIkA : NoRand32_1 stA0Pure.peerIk := noRand32_1_concat (noRand32_1_lit _) (noRand32_1_dhPk hn5)
  have ⟨hnstA0Rk, hnstA0Cks⟩ := noRand32_1_createChain_dhPk hnrkI hn10 hn24
  have hnstA0Spqr : NoRand32_1 stA0Pure.spqr := noRand32_1_spqrInit hnpqrI (noRand32_1_lit _)
  have hnkey0 : NoRand32_1 key0Pure := noRand32_1_spqrChainKey hnpqrI (noRand32_1_lit _) (noRand32_1_lit _)
  have ⟨_, hnpqMsg1⟩ := noRand32_1_spqrSend hnstA0Spqr hn32
  have ⟨hnstA1Cks, hnseedA0⟩ := noRand32_1_kdfCk hnstA0Cks
  have ⟨hna0Ck, hna0Mk, hna0Iv⟩ := noRand32_1_trMsgKeys hnkey0 hnseedA0
  have hnwire1 : NoRand32_1 (encSig1Pure 64).2.wire :=
    noRand32_1_trWire (noRand32_1_dhPk hn24) (noRand32_1_sym hna0Ck hna0Iv hn31) hnpqMsg1
  have hnencMsg1 : NoRand32_1 (encMsg1Pure 64) :=
    noRand32_1_concat hnwire1 (noRand32_1_computeMac hna0Mk hnmyIkA hnpeerIkA hnwire1)
  have ⟨_, hnckAA0⟩ := noRand32_1_createChain_dhPk hnstA0Rk hn24 hn24
  have ⟨hnckAA1, hnseedAA0⟩ := noRand32_1_kdfCk hnckAA0
  exact {
    ek := noRand32_1_dhPk hn22, ct := hnct, rkInit := hnrkI, ckInit := hnckI, pqrInit := hnpqrI,
    stA0MyIk := hnmyIkA, stA0PeerIk := hnpeerIkA, stA0Cks := hnstA0Cks, stA1Cks := hnstA1Cks,
    key0 := hnkey0, wire1 := hnwire1, encMsg1 := hnencMsg1, seedA0 := hnseedA0,
    cB'Ck := (cB'Pure_chainKey_eq 64).symm ▸ hnstA1Cks,
    ckAA0 := hnckAA0, ckAA1 := hnckAA1, seedAA0 := hnseedAA0
  }

end Symbolic.BugInjection.Disproofs.Impl.DecryptCloneNotPersisted.NodesHelper
