/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

meta import LibsignalBinary.Proofs.Common.RflKernel
public import BugInjection.Mutants.Synthetic.Bug11.Witness
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLift
public import BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd
public import BugInjection.Proofs.Spec.SyntheticDhRatchetNoSendStep.NoPrefixExplains
public import BugInjection.Proofs.Spec.SyntheticDhRatchetNoSendStep.RecvCleanExplain
public import BugInjection.Proofs.Spec.SyntheticDhRatchetNoSendStep.RecvMemoBobStart
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKyberLits
import BugInjection.Proofs.Binary.NodesCommon
import BugInjection.Proofs.Spec.Common.RealDagTermKit
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.SyntheticDhRatchetNoSendStep.PtSymKem
import DY.Bytes.Basic
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue
import Symbolic.Proofs.Tests.CliNonvacuity.SessionDag

/-!
Auxiliary lemmas for the `keygen` specification half of `DhRatchetNoSendStepCli`:
1. `not_memoCollisionOn_dhEv3_real`: single-ghost `¬ MemoCollisionOn` at Call 3 (`dhEv3`, 21B).
2. `extraLeavesDisjoint_dhEv2` & `dhKeysDisjoint_dhEv2`: kernel-certified disjointness at
   Call 2 (`dhEv2`, fresh PreKey) covering all 181 DAG nodes, `TRState` proxy roots,
   `PQXDHState` secrets, and `shiftExtraLeavesKg keygenSetup false`.
-/

public section

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 200000

namespace Symbolic.BugInjection.Disproofs.Impl.DhRatchetNoSendStep.NodesHelper

open scoped LibsignalBinary.Proofs.Common.RflKernel
open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent)
open DY.Libsignal.TripleRatchet (TRState computeMac kdfCk spqrA2B trMsgKeys)
open DY.Libsignal.Composed.Refinement
  (Explains Ghost MemoCollisionOn OpaqueSymbolSemantics ProtocolSetup Step VisEntry
   assumedInjective bobTrials gamma gamma' honestSaltsOf ofByteArray plaintextTerms prefixTerms
   principalTerms randTerm runTrace spqrKeyBytes storedSecrets storedStates)
open DY.Libsignal.Composed.Refinement.Cli (RealPrimsMatch RealSpqrMatch realCliHooks)
open Symbolic.BugInjection.Synthetic.Witnesses.DhRatchetNoSendStepCli (keygenSetup setup)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKyberLits (compKyberCt0_length)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (gamma'_concat gamma'_dhPk_real gamma'_randTerm_nz gamma_concat x25519DhBytesFast)
open Symbolic.BugInjection.Proofs.Common.RealSafeMemoKit (MemoOKP)
open Symbolic.BugInjection.Proofs.Common.RealDagTermKit
  (DagBytes DagBytes.toDagAt interp_kyberEncaps_row0 dagAt_lit dagAt_rand dagAt_concat
   dagAt_dhPk_real dagBytes_dh_dhPk_real dagAt_kdf_real dagAt_trunc8 dagAt_symEncPt_real
   dagAt_trWire dagAt_kemEncap_interp dagAt_kemSS_interp memoP_plaintext opaque_kemPk
   opaque_spqrInit memoP_spqrSendState opaque_spqrSendMsg opaque_spqrChainKey memoP_lit_of
   memoP_concat_of memoP_mem_bool_of memoP_mem_slowNat_of memoP_mem_slowString_of
   memoP_mem_uint32_small_of memoP_recvTailTerm_0_1_of)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.DefsI0 (dhAesPt0)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.NoPrefixExplains
  (dhEv0 dhEv1 dhEv2 dhEv3)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.PtSymKem (prefixTerms_symKemOK)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvDagData
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoCombinators
  (bOfFor bOfFor_eq_bytesOf bytesOfReal dagOpRealBytesOk dagPairwiseOk_eq_of_ai_for dagRealNodeOk
   dagRealNodeOkWith dagRealNodeOk_of_id withRealZ withRealZ_eq)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoTermAt
  (safeMemoFor_recvTailTerm_0_1)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvPeelPins
  (dhEv1CoinsFast dhP0 ofByteArray_alice ofByteArray_bob ofByteArray_pqxdhLabel
   ofByteArray_whisperMsgKeys ofByteArray_whisperRatchet)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvCleanExplain
  (bobTrialTermsClean bobTrialTerms_clean2 bobTrials_clean2 gClean honestSaltsOf_ssClean2
   plaintextTerms_visClean2 pqAddrBytes_eq_serialize runTrace_ssClean2 sendTerms_visClean2
   ssClean2 storedSecretsClean storedSecrets_t6Clean storedStatesClean storedStates_t6Clean
   t6Clean visClean2 xClean)
open Symbolic.BugInjection.Proofs.SyntheticDhRatchetNoSendStep.RecvMemoBobStart
  (encMacPure encMac_clean_eq encOutPure encOut_clean_eq encWirePure encWire_clean_eq
   key0Pure key0_eq keys1_eq o1Pure o1_eq pqMsgPure pts0 stA0Pure stA0_eq)
open Symbolic.Proofs.Tests.Shared.Composed
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (ai_concat_eq ai_lit_pack_eq ai_trWire_pack_eq concatPrefixes_cons concatPrefixes_nil
   serialize_local_pqxdh_eq_bridge x25519Key_dhPk_eq)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue (bool_serialize_singleton_head)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (recvTailTerm serialize_localTR_memo stateAnchorPair suffix_drop_eq trStateProxyRoots)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm (tCat tDhPk tKdf tRnd tSSendM tSym tTr8 tTrW)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftMemo
  (ExtraLeavesDisjoint extraLeavesDisjoint_of_bytesBool shiftExtraLeavesBytesDisjointBool
   shiftExtraLeavesKg)
open BugInjection.Proofs.Spec.Common.KeygenSpecBridge.ShiftLiftNoOrd
  (DhKeysDisjoint dhKeysDisjoint_of_bytesBool)

/-! ## 1. Single-Ghost `¬ MemoCollisionOn` for Call 3 (`dhEv3`) -/

open BugInjection.Proofs.Binary.NodesCommon
  (hasInfix hasInfix_of_isInfix nonRandom_assumedInjective_of_bounds
   not_memoCollisionOn_send_of_rand)

private theorem dhEv3_len_eq : dhEv3.input.length = 21 := by decide +kernel
private theorem dhEv3_no_infix_0 : hasInfix dhEv3.input dhEv0.coins = false := by decide +kernel
private theorem dhEv3_no_infix_1 : hasInfix dhEv3.input dhEv1.coins = false := by decide +kernel
private theorem dhEv3_no_infix_2 : hasInfix dhEv3.input dhEv2.coins = false := by decide +kernel

theorem not_memoCollisionOn_dhEv3_real
    (interp' : ExternInterpretation) (r0 : ProtocolSetup)
    (S : OpaqueSymbolSemantics) (g0 : Ghost) (ss0 : List Step) (vis0 : List VisEntry)
    (hfit : CliSetupMatchesRealPinned setup (interp', realCliHooks) r0)
    (_hSpqr : RealSpqrMatch S)
    (hex : Explains interp' r0 S g0 ss0 vis0 [.run dhEv0, .run dhEv1, .run dhEv2])
    (hpt : g0.σ (runTrace r0 ss0).length 32 = dhEv3.input) :
    ¬ MemoCollisionOn interp' r0 S g0 (fun u => u.AttackerKnows (runTrace r0 ss0))
        (runTrace r0 ss0) vis0 [randTerm (runTrace r0 ss0).length 32]
        [randTerm (runTrace r0 ss0).length 32] := by
  obtain ⟨⟨hcf, hc, hReal⟩, _, _⟩ := hfit
  have hlen21 := dhEv3_len_eq
  refine not_memoCollisionOn_send_of_rand hcf.1 hex (by omega) (fun rEv hrEv hinf => ?_) hpt
    fun _ ht₀ u sh hmemo hinj hnk hgam hss32 => ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, CliEvent.run.injEq] at hrEv
    have ht := hasInfix_of_isInfix hinf
    rcases hrEv with rfl | rfl | rfl
    · rw [dhEv3_no_infix_0] at ht; cases ht
    · rw [dhEv3_no_infix_1] at ht; cases ht
    · rw [dhEv3_no_infix_2] at ht; cases ht
  · have hrow := prefixTerms_symKemOK hcf.1 hex ht₀ (u, sh, dhEv3.input) hmemo
    exact nonRandom_assumedInjective_of_bounds hc.1 hReal S g0 (runTrace r0 ss0) u hinj hnk hss32
      hrow.1 hrow.2.1 hrow.2.2 (fun _ h_eq hle => by dsimp only at hle; rw [← h_eq, hgam] at hle; omega)
      (by rw [hgam]; omega) (by rw [hgam]; omega) (by rw [hgam]; omega)
      (fun ⟨_, hm⟩ => by rw [hgam, hlen21] at hm; omega)

/-! ## 2. Exact DAG-Bytes Coverage & `ExtraLeavesDisjoint` for Call 2 (`dhEv2`) -/

section Unsealed
unseal DY.Bytes

private def extraTinyBytes : List HwBytes :=
  [ dhAesPt0, [], [0#8], [1#8],
    [0x61#8, 0x6c#8, 0x69#8, 0x63#8, 0x65#8], [0x62#8, 0x6f#8, 0x62#8], [1#8, 0#8],
    [0#8, 0#8, 0#8, 0#8], [0#8, 0#8, 0#8, 1#8], [1#8, 0#8, 0#8, 0#8],
    [0#8, 0#8, 0#8, 2#8], [2#8, 0#8, 0#8, 0#8],
    [0#8, 0#8, 0#8, 0#8, 1#8, 0#8], [0#8, 0#8, 0#8, 1#8, 1#8, 0#8],
    [1#8, 0#8, 0#8, 0#8, 1#8, 0#8], [0#8, 0#8, 0#8, 2#8, 1#8, 0#8],
    [2#8, 0#8, 0#8, 0#8, 1#8, 0#8] ]

private def allBytesDhWith (bOf : Nat → HwBytes) : List HwBytes :=
  ((List.range dagSize).map bOf) ++ extraTinyBytes

private def injBytesDhWith (bOf : Nat → HwBytes) : List HwBytes :=
  dhAesPt0 :: ((List.range dagSize).filter (fun id => (opOf id).isAI && id != 92)).map bOf

private def anchorSfxsDhWith (bOf : Nat → HwBytes) : List HwBytes :=
  [ bOf ckInitId ++ [0#8, 0#8, 0#8, 0#8, 1#8, 0#8],
    bOf ckInitId ++ [0#8, 0#8, 0#8, 1#8, 1#8, 0#8],
    bOf ckInitId ++ [1#8, 0#8, 0#8, 0#8, 1#8, 0#8],
    bOf ckInitId ++ [0#8, 0#8, 0#8, 2#8, 1#8, 0#8],
    bOf ckInitId ++ [2#8, 0#8, 0#8, 0#8, 1#8, 0#8],
    [0#8] ++ bOf ikAId, [1#8] ++ bOf ikAId,
    [0#8] ++ bOf ikBId, [1#8] ++ bOf ikBId,
    [0#8] ++ bOf spkBId, [1#8] ++ bOf spkBId,
    [0#8] ++ bOf pqskBId, [1#8] ++ bOf pqskBId ]

private abbrev allBytesDh : List HwBytes := allBytesDhWith bytesOfReal
private abbrev injBytesDh : List HwBytes := injBytesDhWith bytesOfReal
private abbrev anchorSfxsDh : List HwBytes := anchorSfxsDhWith bytesOfReal

set_option maxRecDepth 400000 in
private theorem dh_extra_disjoint_fast :
    withRealZ (fun bOf =>
      forceListBV8 keygenSetup.coinsA fun cA =>
      forceListBV8 keygenSetup.coinsB fun cB =>
        shiftExtraLeavesBytesDisjointBool
          (allBytesDhWith bOf) (injBytesDhWith bOf) (anchorSfxsDhWith bOf)
          (shiftExtraLeavesKg
            ⟨keygenSetup.alice, keygenSetup.bob, keygenSetup.aliceAddr, keygenSetup.bobAddr,
              keygenSetup.nA, keygenSetup.nB, cA, cB⟩ false)) = true := by
  rfl_kernel

private theorem dh_extra_disjoint_bool :
    shiftExtraLeavesBytesDisjointBool allBytesDh injBytesDh anchorSfxsDh
      (shiftExtraLeavesKg keygenSetup false) = true := by
  have h := dh_extra_disjoint_fast
  rw [withRealZ_eq, forceListBV8_eq, forceListBV8_eq] at h; exact h

/-- Secret keys appearing in `Dh.SubF` subterms of Call 2 (`dhEv2`) clean terms. -/
@[expose] def dhKeysDh : List DY.Bytes :=
  [HonestSession.ikA, HonestSession.ikB, HonestSession.spkB, randTerm 22 32, HonestSession.dhsA]

private def DhPkMatchOk (x : DY.Bytes × DY.Bytes × HwBytes) : Prop :=
  (x.2.2 = bytesOfReal pk0Id → x.2.1 = DY.DiffieHellman.dhPk HonestSession.ikA) ∧
  (x.2.2 = bytesOfReal pk1Id → x.2.1 = DY.DiffieHellman.dhPk HonestSession.ikB) ∧
  (x.2.2 = bytesOfReal pk2Id → x.2.1 = DY.DiffieHellman.dhPk HonestSession.spkB) ∧
  (x.2.2 = bytesOfReal ekId → x.2.1 = DY.DiffieHellman.dhPk (randTerm 22 32)) ∧
  (x.2.2 = bytesOfReal pk4Id → x.2.1 = DY.DiffieHellman.dhPk HonestSession.dhsA)

private def EntryInDag (x : DY.Bytes × DY.Bytes × HwBytes) : Prop :=
  x.2.2 ∈ allBytesDh ∧ (assumedInjective x.1 = true → x.2.2 ∈ injBytesDh) ∧ DhPkMatchOk x

private abbrev MemoInDag (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (t : DY.Bytes) : Prop :=
  MemoOKP interp S g EntryInDag t

private def DagBytesAt (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (t : DY.Bytes) (id : Nat) : Prop :=
  id < dagSize ∧ DagBytes interp S g EntryInDag (bytesOfReal id) t

private theorem mem_allBytesDh_of_id {id : Nat} (hid : id < dagSize) : bytesOfReal id ∈ allBytesDh :=
  List.mem_append_left _ (List.mem_map.mpr ⟨id, List.mem_range.mpr hid, rfl⟩)

private theorem mem_injBytesDh_of_id {id : Nat} (hid : id < dagSize) (hai : (opOf id).isAI = true)
    (hne92 : id ≠ 92) : bytesOfReal id ∈ injBytesDh :=
  List.mem_cons_of_mem _ (List.mem_map.mpr ⟨id, List.mem_filter.mpr
    ⟨List.mem_range.mpr hid, Bool.and_eq_true_iff.mpr ⟨hai, bne_iff_ne.mpr hne92⟩⟩, rfl⟩)

private theorem dagRealOpBytesOk_of_id {id : Nat} (hid : id < dagSize) :
    dagOpRealBytesOk bytesOfReal id (opOf id) (bytesOfReal id) = true := by
  have h := dagRealNodeOk_of_id hid; unfold dagRealNodeOk dagRealNodeOkWith at h
  exact ((Bool.and_eq_true _ _).mp h).1

private theorem bytesOfReal_eq_bytesOf {id : Nat} (hid : id < zPrkId) :
    bytesOfReal id = bytesOf id := bOfFor_eq_bytesOf true hid

private theorem dhPk_bytes_len32 :
    (bytesOfReal pk0Id).length = 32 ∧ (bytesOfReal pk1Id).length = 32 ∧
    (bytesOfReal pk2Id).length = 32 ∧ (bytesOfReal ekId).length = 32 ∧
    (bytesOfReal pk4Id).length = 32 := by
  rw [bytesOfReal_eq_bytesOf (id := pk0Id) (by decide), bytesOfReal_eq_bytesOf (id := pk1Id) (by decide),
      bytesOfReal_eq_bytesOf (id := pk2Id) (by decide), bytesOfReal_eq_bytesOf (id := ekId) (by decide),
      bytesOfReal_eq_bytesOf (id := pk4Id) (by decide)]
  exact ⟨by decide, by decide, by decide, by decide, by decide⟩

private theorem dhPkMatchOk_of_len_ne32 {x : DY.Bytes × DY.Bytes × HwBytes}
    (hne : x.2.2.length ≠ 32) : DhPkMatchOk x := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := dhPk_bytes_len32
  exact ⟨fun h => absurd (h ▸ h0) hne, fun h => absurd (h ▸ h1) hne,
    fun h => absurd (h ▸ h2) hne, fun h => absurd (h ▸ h3) hne, fun h => absurd (h ▸ h4) hne⟩

private theorem ne_bytesOfReal_of_ne {i j : Nat} (hi : i < dagSize) (hj : j < dagSize)
    (hai : (opOf j).isAI = true) (hne : i ≠ j) : bytesOfReal i ≠ bytesOfReal j :=
  fun h => hne (dagPairwiseOk_eq_of_ai_for true hi hj (Or.inr hai) h)

private theorem dhPkMatchOk_of_id_ne {id : Nat} (hid : id < dagSize)
    (h0 : id ≠ pk0Id) (h1 : id ≠ pk1Id) (h2 : id ≠ pk2Id)
    (h3 : id ≠ ekId) (h4 : id ≠ pk4Id) (t sh : DY.Bytes) :
    DhPkMatchOk (t, sh, bytesOfReal id) :=
  ⟨fun h => absurd h (ne_bytesOfReal_of_ne hid (by decide) (by decide) h0),
   fun h => absurd h (ne_bytesOfReal_of_ne hid (by decide) (by decide) h1),
   fun h => absurd h (ne_bytesOfReal_of_ne hid (by decide) (by decide) h2),
   fun h => absurd h (ne_bytesOfReal_of_ne hid (by decide) (by decide) h3),
   fun h => absurd h (ne_bytesOfReal_of_ne hid (by decide) (by decide) h4)⟩

private theorem no_anchor_suffix_of_injBytesDh {b sfx : HwBytes}
    (hb : b ∈ injBytesDh) (hsfx : sfx ∈ anchorSfxsDh) : ¬ List.IsSuffix sfx b := by
  have hd := dh_extra_disjoint_bool; unfold shiftExtraLeavesBytesDisjointBool at hd
  simp only [Bool.and_eq_true] at hd
  have h1 := List.all_eq_true.mp hd.2 b hb; simp only [Bool.and_eq_true] at h1
  have h2 := List.all_eq_true.mp h1.1.1.2 sfx hsfx
  intro hsub; obtain ⟨hlen, hdrop⟩ := suffix_drop_eq hsub
  rw [decide_eq_true hlen, Bool.true_and, Bool.not_eq_true', beq_eq_false_iff_ne] at h2
  exact h2 hdrop

private theorem dhPkMatchOk_of_anchor_sfx {x : DY.Bytes × DY.Bytes × HwBytes} {sfx : HwBytes}
    (hsfx : sfx ∈ anchorSfxsDh) (hsub : sfx <:+ x.2.2) : DhPkMatchOk x :=
  ⟨fun h => absurd (h ▸ hsub) (no_anchor_suffix_of_injBytesDh (mem_injBytesDh_of_id (id := pk0Id) (by decide) (by decide) (by decide)) hsfx),
   fun h => absurd (h ▸ hsub) (no_anchor_suffix_of_injBytesDh (mem_injBytesDh_of_id (id := pk1Id) (by decide) (by decide) (by decide)) hsfx),
   fun h => absurd (h ▸ hsub) (no_anchor_suffix_of_injBytesDh (mem_injBytesDh_of_id (id := pk2Id) (by decide) (by decide) (by decide)) hsfx),
   fun h => absurd (h ▸ hsub) (no_anchor_suffix_of_injBytesDh (mem_injBytesDh_of_id (id := ekId) (by decide) (by decide) (by decide)) hsfx),
   fun h => absurd (h ▸ hsub) (no_anchor_suffix_of_injBytesDh (mem_injBytesDh_of_id (id := pk4Id) (by decide) (by decide) (by decide)) hsfx)⟩

private theorem dhPkMatchOk_dhPk_self {id : Nat} (hid : id < dagSize) (t : DY.Bytes)
    (hs : (id = pk0Id ∧ t = HonestSession.ikA) ∨ (id = pk1Id ∧ t = HonestSession.ikB) ∨
          (id = pk2Id ∧ t = HonestSession.spkB) ∨ (id = ekId ∧ t = randTerm 22 32) ∨
          (id = pk4Id ∧ t = HonestSession.dhsA)) :
    DhPkMatchOk (tDhPk t, tDhPk t, bytesOfReal id) := by
  have hne : ∀ j, j < dagSize → (opOf j).isAI = true → id ≠ j → bytesOfReal id ≠ bytesOfReal j :=
    fun _ hj hai h => ne_bytesOfReal_of_ne hid hj hai h
  rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    exact ⟨fun h => by first | rfl | exact absurd h (hne _ (by decide) (by decide) (by decide)),
           fun h => by first | rfl | exact absurd h (hne _ (by decide) (by decide) (by decide)),
           fun h => by first | rfl | exact absurd h (hne _ (by decide) (by decide) (by decide)),
           fun h => by first | rfl | exact absurd h (hne _ (by decide) (by decide) (by decide)),
           fun h => by first | rfl | exact absurd h (hne _ (by decide) (by decide) (by decide))⟩

private theorem gamma'_shape_rand32 (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (ts : Nat) : (gamma' interp S g (randTerm ts 32)).shape = randTerm ts 32 := by
  rw [gamma'_randTerm_nz interp S g (by decide)]; rfl

private theorem gamma'_shape_dhPk_rand32 {interp : ExternInterpretation}
    (hReal : RealPrimsMatch interp) (S : OpaqueSymbolSemantics) {g : Ghost} {ts : Nat}
    (hlen : (gamma interp S g (randTerm ts 32)).length = 32) :
    (gamma' interp S g (DY.DiffieHellman.dhPk (randTerm ts 32))).shape =
      DY.DiffieHellman.dhPk (randTerm ts 32) := by
  rw [gamma'_dhPk_real S g hReal hlen]; dsimp only [DY.Libsignal.Composed.Refinement.node]
  rw [gamma'_shape_rand32]

private theorem entry_of_nonDhPk {id : Nat} (hid : id < dagSize) {t sh : DY.Bytes}
    (hai : assumedInjective t = true → (opOf id).isAI = true ∧ id ≠ 92)
    (h0 : id ≠ pk0Id) (h1 : id ≠ pk1Id) (h2 : id ≠ pk2Id) (h3 : id ≠ ekId) (h4 : id ≠ pk4Id) :
    EntryInDag (t, sh, bytesOfReal id) :=
  ⟨mem_allBytesDh_of_id hid, fun h => let ⟨a, b⟩ := hai h; mem_injBytesDh_of_id hid a b,
   dhPkMatchOk_of_id_ne hid h0 h1 h2 h3 h4 t sh⟩

private theorem dba_congr {interp S g} {t₁ t₂ : DY.Bytes} {id : Nat}
    (heq : t₁ = t₂) (h : DagBytesAt interp S g t₂ id) : DagBytesAt interp S g t₁ id := heq ▸ h

private theorem dba_litByteArray {interp S g} {id : Nat} {ba : ByteArray} {bs : HwBytes}
    (hba : ofByteArray ba = bs)
    (hop : opOf id = .lit bs := by decide) (hid : id < dagSize := by decide) :
    DagBytesAt interp S g (DY.Literal.literalToBytes ba) id := by
  have hok := dagRealOpBytesOk_of_id hid; rw [hop] at hok
  have h := dagAt_lit (interp := interp) (S := S) (g := g) (hba.trans (beq_iff_eq.mp hok)) rfl
    (entry_of_nonDhPk hid (fun h => by cases h.symm.trans (ai_lit_pack_eq _))
      (by rintro rfl; cases hop) (by rintro rfl; cases hop) (by rintro rfl; cases hop)
      (by rintro rfl; cases hop) (by rintro rfl; cases hop))
  exact ⟨hid, h.1, h.2.2⟩

private theorem dba_rand {interp S g} {id ts sz : Nat}
    (hop : opOf id = .rand ts sz := by decide) (hid : id < dagSize := by decide)
    (hne92 : id ≠ 92 := by decide) (hg : g.σ ts sz = bytesOfReal id) :
    DagBytesAt interp S g (tRnd ts sz) id := by
  have hok := dagRealOpBytesOk_of_id hid; rw [hop] at hok
  have h := dagAt_rand (interp := interp) (S := S) (g := g) (Nat.ne_of_gt (of_decide_eq_true hok)) hg rfl
    (entry_of_nonDhPk hid (fun _ => ⟨by rw [hop]; rfl, hne92⟩)
      (by rintro rfl; cases hop) (by rintro rfl; cases hop) (by rintro rfl; cases hop)
      (by rintro rfl; cases hop) (by rintro rfl; cases hop))
  exact ⟨hid, h.1, h.2.2⟩

private theorem dba_concat {interp S g} {id l r : Nat} {tl tr : DY.Bytes}
    (hop : opOf id = .concat l r := by decide) (hid : id < dagSize := by decide)
    (hl : DagBytesAt interp S g tl l) (hr : DagBytesAt interp S g tr r) :
    DagBytesAt interp S g (tCat tl tr) id := by
  have hok := dagRealOpBytesOk_of_id hid; rw [hop] at hok
  simp only [dagOpRealBytesOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  have h := dagAt_concat hl.2.toDagAt hr.2.toDagAt hok.2 rfl
    (entry_of_nonDhPk hid (fun h => by rw [ai_concat_eq] at h; cases h)
      (by rintro rfl; cases hop) (by rintro rfl; cases hop) (by rintro rfl; cases hop)
      (by rintro rfl; cases hop) (by rintro rfl; cases hop))
  exact ⟨hid, h.1, h.2.2⟩

private theorem dba_dhPk {interp S g} {id sk : Nat} {tsk : DY.Bytes}
    (hReal : RealPrimsMatch interp)
    (hop : opOf id = .dhPk sk := by decide) (hid : id < dagSize := by decide)
    (hsh : (gamma' interp S g tsk).shape = tsk)
    (hself : (id = pk0Id ∧ tsk = HonestSession.ikA) ∨ (id = pk1Id ∧ tsk = HonestSession.ikB) ∨
             (id = pk2Id ∧ tsk = HonestSession.spkB) ∨ (id = ekId ∧ tsk = randTerm 22 32) ∨
             (id = pk4Id ∧ tsk = HonestSession.dhsA))
    (hsk : DagBytesAt interp S g tsk sk) : DagBytesAt interp S g (tDhPk tsk) id := by
  have hok := dagRealOpBytesOk_of_id hid; rw [hop] at hok
  simp only [dagOpRealBytesOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  have h := dagAt_dhPk_real hReal ⟨hsk.2.1, hsh, hsk.2.2⟩ (Nat.beq_eq.mp hok.1.2) hok.2 rfl
    ⟨mem_allBytesDh_of_id hid,
     fun _ => mem_injBytesDh_of_id hid (by rw [hop]; rfl) (fun h => by subst h; cases hop),
     dhPkMatchOk_dhPk_self hid tsk hself⟩
  exact ⟨hid, h.1, h.2.2⟩

private theorem dba_dh_dhPk {interp S g} {id pk1 sk1 pk2 sk2 : Nat} {tsk1 tsk2 : DY.Bytes}
    (hReal : RealPrimsMatch interp)
    (hop : opOf id = .dh pk1 sk2 := by decide) (hid : id < dagSize := by decide)
    (hcomm : (bytesOfReal sk1).length = 32 ∧ (bytesOfReal pk2).length = 32 ∧
      x25519DhBytesFast (bytesOfReal sk1) (bytesOfReal pk2) = bytesOfReal id)
    (hsk1 : DagBytesAt interp S g tsk1 sk1) (hpk1 : DagBytesAt interp S g (DY.DiffieHellman.dhPk tsk1) pk1)
    (hsk2 : DagBytesAt interp S g tsk2 sk2) (hpk2 : DagBytesAt interp S g (DY.DiffieHellman.dhPk tsk2) pk2) :
    DagBytesAt interp S g (DY.DiffieHellman.dh (DY.DiffieHellman.dhPk tsk1) tsk2) id := by
  have hok := dagRealOpBytesOk_of_id hid; rw [hop] at hok
  simp only [dagOpRealBytesOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  obtain ⟨⟨⟨_, hsk2_len⟩, hpk1_len⟩, hb_eq⟩ := hok
  exact ⟨hid, dagBytes_dh_dhPk_real hReal hcomm.1 (Nat.beq_eq.mp hsk2_len) (Nat.beq_eq.mp hpk1_len)
    hcomm.2.1 hb_eq hcomm.2.2 hsk1.2 hpk1.2 hsk2.2 hpk2.2 fun _ =>
    entry_of_nonDhPk hid (fun _ => ⟨by rw [hop]; rfl, fun h => by subst h; cases hop⟩)
      (by rintro rfl; cases hop) (by rintro rfl; cases hop) (by rintro rfl; cases hop)
      (by rintro rfl; cases hop) (by rintro rfl; cases hop)⟩

private theorem dba_kdf {interp S g} {id salt ikm : Nat} {tsalt tikm : DY.Bytes}
    (hReal : RealPrimsMatch interp)
    (hop : opOf id = .kdf salt ikm := by decide) (hid : id < dagSize := by decide)
    (hsalt : DagBytesAt interp S g tsalt salt) (hikm : DagBytesAt interp S g tikm ikm) :
    DagBytesAt interp S g (tKdf tsalt tikm) id := by
  have hok := dagRealOpBytesOk_of_id hid; rw [hop] at hok
  simp only [dagOpRealBytesOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  have h := dagAt_kdf_real hReal hsalt.2.toDagAt hikm.2.toDagAt hok.2 rfl
    (entry_of_nonDhPk hid (fun _ => ⟨by rw [hop]; rfl, fun h => by subst h; cases hop⟩)
      (by rintro rfl; cases hop) (by rintro rfl; cases hop) (by rintro rfl; cases hop)
      (by rintro rfl; cases hop) (by rintro rfl; cases hop))
  exact ⟨hid, h.1, h.2.2⟩

private theorem dba_trunc8 {interp S g} {id inp : Nat} {tinp : DY.Bytes}
    (hop : opOf id = .trunc8 inp := by decide) (hid : id < dagSize := by decide)
    (hinp : DagBytesAt interp S g tinp inp) : DagBytesAt interp S g (tTr8 tinp) id := by
  have hok := dagRealOpBytesOk_of_id hid; rw [hop] at hok
  simp only [dagOpRealBytesOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  have h := dagAt_trunc8 hinp.2.toDagAt hok.2 rfl
    (entry_of_nonDhPk hid (fun _ => ⟨by rw [hop]; rfl, fun h => by subst h; cases hop⟩)
      (by rintro rfl; cases hop) (by rintro rfl; cases hop) (by rintro rfl; cases hop)
      (by rintro rfl; cases hop) (by rintro rfl; cases hop))
  exact ⟨hid, h.1, h.2.2⟩

private theorem memoInDag_plaintext {interp S g} {ts : Nat} (hg : g.σ ts 32 = dhAesPt0) :
    MemoInDag interp S g (tRnd ts 32) :=
  memoP_plaintext hg
    ⟨List.mem_append_right _ List.mem_cons_self, fun _ => List.mem_cons_self,
     dhPkMatchOk_of_len_ne32 (by show dhAesPt0.length ≠ 32; decide)⟩

private theorem dba_symEncPt {interp S g} {id key iv ts : Nat} {tkey tiv : DY.Bytes}
    (hReal : RealPrimsMatch interp)
    (hop : opOf id = .symEncPt key iv ts dhAesPt0 := by decide) (hid : id < dagSize := by decide)
    (hkey : DagBytesAt interp S g tkey key) (hiv : DagBytesAt interp S g tiv iv)
    (hg_pt : g.σ ts 32 = dhAesPt0) : DagBytesAt interp S g (tSym tkey tiv (tRnd ts 32)) id := by
  have hok := dagRealOpBytesOk_of_id hid; rw [hop] at hok
  simp only [dagOpRealBytesOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  have h := dagAt_symEncPt_real hReal hkey.2.toDagAt hiv.2.toDagAt (Nat.beq_eq.mp hok.1.1.2) hok.1.2
    hg_pt (memoInDag_plaintext hg_pt) hok.2 rfl
    (entry_of_nonDhPk hid (fun _ => ⟨by rw [hop]; rfl, fun h => by subst h; cases hop⟩)
      (by rintro rfl; cases hop) (by rintro rfl; cases hop) (by rintro rfl; cases hop)
      (by rintro rfl; cases hop) (by rintro rfl; cases hop))
  exact ⟨hid, h.1, h.2.2⟩

private theorem dba_trWire {interp S g} {id : Nat} {ver : UInt8} {rk : Nat} {cnt prev : UInt32}
    {ct pq : Nat} {addr : HwBytes} {trk tct tpq : DY.Bytes}
    (hop : opOf id = .trWire ver rk cnt prev ct pq addr := by decide) (hid : id < dagSize := by decide)
    (hrk : DagBytesAt interp S g trk rk) (hct : DagBytesAt interp S g tct ct)
    (hpq : DagBytesAt interp S g tpq pq)
    (haddr : g.addr (tTrW ver trk cnt prev tct tpq DY.TrWire.canonicalVariation) = addr) :
    DagBytesAt interp S g (tTrW ver trk cnt prev tct tpq DY.TrWire.canonicalVariation) id := by
  have hok := dagRealOpBytesOk_of_id hid; rw [hop] at hok
  simp only [dagOpRealBytesOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  have h := dagAt_trWire hrk.2.toDagAt hct.2.toDagAt hpq.2.toDagAt haddr hok.2 rfl
    (entry_of_nonDhPk hid (fun h => by cases h.symm.trans (ai_trWire_pack_eq _))
      (by rintro rfl; cases hop) (by rintro rfl; cases hop) (by rintro rfl; cases hop)
      (by rintro rfl; cases hop) (by rintro rfl; cases hop))
  exact ⟨hid, h.1, h.2.2⟩

private theorem dba_kemEncap {interp S g} {id pk ent : Nat} {tpk tent : DY.Bytes}
    (hReal : RealPrimsMatch interp)
    (hop : opOf id = .kemEncap pk ent := by decide) (hid : id < dagSize := by decide)
    (hpk : DagBytesAt interp S g tpk pk) (hent : DagBytesAt interp S g tent ent) :
    DagBytesAt interp S g (DY.PQKem.kemEncap tpk tent).1 id := by
  have hok := dagRealOpBytesOk_of_id hid; rw [hop] at hok
  simp only [dagOpRealBytesOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  obtain ⟨⟨⟨_, hpk_eq⟩, hent_eq⟩, hv_eq⟩ := hok
  have h := dagAt_kemEncap_interp hpk.2.toDagAt hent.2.toDagAt (by rw [hent_eq]; decide)
    (by rw [hpk_eq, hent_eq, interp_kyberEncaps_row0 hReal, Option.getD_some,
          List.take_left' compKyberCt0_length, hv_eq]) rfl
    (entry_of_nonDhPk hid (fun _ => ⟨by rw [hop]; rfl, fun h => by subst h; cases hop⟩)
      (by rintro rfl; cases hop) (by rintro rfl; cases hop) (by rintro rfl; cases hop)
      (by rintro rfl; cases hop) (by rintro rfl; cases hop))
  exact ⟨hid, h.1, h.2.2⟩

private theorem dba_kemSS {interp S g} {id pk ent : Nat} {tpk tent : DY.Bytes}
    (hReal : RealPrimsMatch interp)
    (hop : opOf id = .kemSS pk ent := by decide) (hid : id < dagSize := by decide)
    (hpk : DagBytesAt interp S g tpk pk) (hent : DagBytesAt interp S g tent ent) :
    DagBytesAt interp S g (DY.PQKem.kemEncap tpk tent).2 id := by
  have hok := dagRealOpBytesOk_of_id hid; rw [hop] at hok
  simp only [dagOpRealBytesOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
  obtain ⟨⟨⟨_, hpk_eq⟩, hent_eq⟩, hv_eq⟩ := hok
  have h := dagAt_kemSS_interp hpk.2.toDagAt hent.2.toDagAt (by rw [hent_eq]; decide)
    (by rw [hpk_eq, hent_eq, interp_kyberEncaps_row0 hReal, Option.getD_some,
          List.drop_left' compKyberCt0_length, hv_eq]) rfl
    (entry_of_nonDhPk hid (fun _ => ⟨by rw [hop]; rfl, fun h => by subst h; cases hop⟩)
      (by rintro rfl; cases hop) (by rintro rfl; cases hop) (by rintro rfl; cases hop)
      (by rintro rfl; cases hop) (by rintro rfl; cases hop))
  exact ⟨hid, h.1, h.2.2⟩

private theorem ofByteArray_zero32_dh : ofByteArray { data := Array.replicate 32 0 } = bytesOf zero32Id := by decide +kernel
private theorem ofByteArray_ff32_dh : ofByteArray { data := Array.replicate 32 255 } = bytesOf ff32Id := by decide +kernel
private theorem gClean_coins32_eq : (gClean 64).σ 32 64 = bytesOf 155 := by decide +kernel
private theorem coins64_dag_eq : bytesOf 155 = dhEv1CoinsFast.take 64 := by decide +kernel

private theorem agree_dhPk_dh (a b : DY.Bytes) :
    DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk a) b =
      DY.DiffieHellman.dh (DY.DiffieHellman.dhPk a) b := by
  unfold DY.Libsignal.PQXDH.agree; rw [x25519Key_dhPk_eq]

private abbrev AllEntry (y : DY.Bytes × DY.Bytes × HwBytes) : Prop :=
  y.2.2 ∈ allBytesDh ∧ DhPkMatchOk y

private theorem mem_allBytesDh_tiny {b : HwBytes} (hb : b ∈ extraTinyBytes) : b ∈ allBytesDh :=
  List.mem_append_right _ hb

private abbrev TinyQ (b : HwBytes) : Prop :=
  b ∈ allBytesDh ∧ b.length ≠ 32

private theorem allEntry_of_Q (x : DY.Bytes × DY.Bytes × HwBytes) (_ : assumedInjective x.1 = false)
    (h : TinyQ x.2.2) : AllEntry x :=
  ⟨h.1, dhPkMatchOk_of_len_ne32 h.2⟩

private theorem tiny_Q {b : HwBytes} (hb : b ∈ extraTinyBytes) (hne : b.length ≠ 32) :
    TinyQ b := ⟨mem_allBytesDh_tiny hb, hne⟩

private theorem memo_concatPrefixes_suffix {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} (sfx : HwBytes) (hsfx_in : sfx ∈ anchorSfxsDh) :
    ∀ (ps : List DY.Bytes) (tail : DY.Bytes),
      (∀ p ∈ ps, MemoOKP interp S g AllEntry p) →
      (∀ y ∈ (gamma' interp S g tail).memo, (y.2.2 ∈ allBytesDh ∨ sfx <:+ y.2.2) ∧ DhPkMatchOk y) →
      sfx <:+ gamma interp S g tail →
      (∀ y ∈ (gamma' interp S g (_root_.Comparse.concatPrefixes ps tail)).memo,
        (y.2.2 ∈ allBytesDh ∨ sfx <:+ y.2.2) ∧ DhPkMatchOk y) ∧
      sfx <:+ gamma interp S g (_root_.Comparse.concatPrefixes ps tail)
  | [], tail, _, htail, hsuf => by rw [concatPrefixes_nil]; exact ⟨htail, hsuf⟩
  | p :: ps, tail, hps, htail, hsuf => by
    rw [concatPrefixes_cons]
    obtain ⟨hrest, hsuf_r⟩ := memo_concatPrefixes_suffix sfx hsfx_in ps tail
      (fun q hq => hps q (List.mem_cons_of_mem _ hq)) htail hsuf
    have hsuf' : sfx <:+ gamma interp S g (DY.Concat.concat p (_root_.Comparse.concatPrefixes ps tail)) := by
      rw [gamma_concat]; exact hsuf_r.trans (List.suffix_append _ _)
    refine ⟨fun y hy => ?_, hsuf'⟩
    rw [gamma'_concat] at hy
    simp only [DY.Libsignal.Composed.Refinement.node, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_cons, List.mem_append] at hy
    rcases hy with rfl | hyp | hyr
    · have hs := hsuf_r.trans (List.suffix_append (gamma interp S g p) _)
      exact ⟨Or.inr hs, dhPkMatchOk_of_anchor_sfx hsfx_in hs⟩
    · exact ⟨Or.inl (hps p List.mem_cons_self y hyp).1, (hps p List.mem_cons_self y hyp).2⟩
    · exact hrest y hyr

private theorem memo_serialize_pqxdh_cov {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost}
    (ls : DY.PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState) {skId : Nat}
    (hpart : ofByteArray ls.participant.toUTF8 ∈ allBytesDh)
    (hpart_ne32 : (ofByteArray ls.participant.toUTF8).length ≠ 32)
    (hpart_pos : 0 < (ofByteArray ls.participant.toUTF8).length)
    (hsk : DagBytesAt interp S g ls.state.sk skId)
    (hsfx0 : [0#8] ++ bytesOfReal skId ∈ anchorSfxsDh)
    (hsfx1 : [1#8] ++ bytesOfReal skId ∈ anchorSfxsDh) :
    ∀ y ∈ (gamma' interp S g (DY.Comparse.serialize ls)).memo,
      (y.2.2 ∈ allBytesDh ∨ ∃ sfx ∈ anchorSfxsDh, sfx <:+ y.2.2) ∧ DhPkMatchOk y := by
  rw [serialize_local_pqxdh_eq_bridge ls]
  obtain ⟨ba2, _, _, hser2⟩ := bool_serialize_singleton_head ls.state.kind.toBits.2
  have hb2 := memoP_mem_bool_of (interp := interp) (S := S) (g := g) (Q := TinyQ) allEntry_of_Q
    (tiny_Q (b := [0#8]) (by simp [extraTinyBytes]) (by decide))
    (tiny_Q (b := [1#8]) (by simp [extraTinyBytes]) (by decide))
    ls.state.kind.toBits.2 (by rw [hser2]; exact List.mem_singleton.mpr rfl)
  have hcp_app : ∀ (ps : List DY.Bytes) (b t : DY.Bytes),
      _root_.Comparse.concatPrefixes (ps ++ [b]) t =
        _root_.Comparse.concatPrefixes ps (DY.Concat.concat b t) := by
    intro ps b t; induction ps with
    | nil => simp [concatPrefixes_cons, concatPrefixes_nil]
    | cons p qs ih => simp [concatPrefixes_cons, ih]
  rw [show _root_.Comparse.NonExtensibleMessageFormat.slowString.serialize ls.participant ++
        (_root_.Comparse.NonExtensibleMessageFormat.bool.serialize ls.state.kind.toBits.1 ++
         _root_.Comparse.NonExtensibleMessageFormat.bool.serialize ls.state.kind.toBits.2) =
      (_root_.Comparse.NonExtensibleMessageFormat.slowString.serialize ls.participant ++
        _root_.Comparse.NonExtensibleMessageFormat.bool.serialize ls.state.kind.toBits.1) ++
        [DY.Literal.literalToBytes ba2] by rw [hser2, List.append_assoc], hcp_app]
  let sfx := gamma interp S g (DY.Literal.literalToBytes ba2) ++ bytesOfReal skId
  have hsfx_in : sfx ∈ anchorSfxsDh := by
    dsimp only [sfx]; rw [hb2.2.1]; cases ls.state.kind.toBits.2 <;> assumption
  have htail_g : sfx <:+ gamma interp S g (DY.Concat.concat (DY.Literal.literalToBytes ba2) ls.state.sk) := by
    rw [gamma_concat]; change sfx <:+ _ ++ (gamma' interp S g ls.state.sk).bytes; rw [hsk.2.1]
  have htail_m : ∀ y ∈ (gamma' interp S g (DY.Concat.concat (DY.Literal.literalToBytes ba2) ls.state.sk)).memo,
      (y.2.2 ∈ allBytesDh ∨ sfx <:+ y.2.2) ∧ DhPkMatchOk y := fun y hy => by
    rw [gamma'_concat] at hy
    simp only [DY.Libsignal.Composed.Refinement.node, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_cons, List.mem_append] at hy
    rcases hy with rfl | hyb | hysk
    · have hs : sfx <:+ gamma interp S g (DY.Literal.literalToBytes ba2) ++
          (gamma' interp S g ls.state.sk).bytes := by rw [hsk.2.1]
      exact ⟨Or.inr hs, dhPkMatchOk_of_anchor_sfx hsfx_in hs⟩
    · exact ⟨Or.inl (hb2.1 y hyb).1, (hb2.1 y hyb).2⟩
    · exact ⟨Or.inl (hsk.2.2 y hysk).1, (hsk.2.2 y hysk).2.2⟩
  have hps_m : ∀ p ∈ _root_.Comparse.NonExtensibleMessageFormat.slowString.serialize ls.participant ++
        _root_.Comparse.NonExtensibleMessageFormat.bool.serialize ls.state.kind.toBits.1,
      MemoOKP interp S g AllEntry p := fun p hp => by
    rcases List.mem_append.mp hp with hs | hb1
    · exact (memoP_mem_slowString_of (Q := TinyQ) allEntry_of_Q
        (tiny_Q (b := [0#8]) (by simp [extraTinyBytes]) (by decide))
        (tiny_Q (b := [1#8]) (by simp [extraTinyBytes]) (by decide))
        ⟨hpart, hpart_ne32⟩ hpart_pos hs).1
    · exact (memoP_mem_bool_of (Q := TinyQ) allEntry_of_Q
        (tiny_Q (b := [0#8]) (by simp [extraTinyBytes]) (by decide))
        (tiny_Q (b := [1#8]) (by simp [extraTinyBytes]) (by decide)) _ hb1).1
  have hres := (memo_concatPrefixes_suffix sfx hsfx_in _ _ hps_m htail_m htail_g).1
  exact fun y hy => let ⟨h, hd⟩ := hres y hy; ⟨h.elim Or.inl (fun hs => Or.inr ⟨sfx, hsfx_in, hs⟩), hd⟩

private theorem trState_cov_clean {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {st : TRState}
    (hpeer : st.peer = "bob") (hmIk : st.myIk = stA0Pure.myIk) (hpIk : st.peerIk = stA0Pure.peerIk)
    (hrk : st.rk = stA0Pure.rk) (hdhs : st.dhs = HonestSession.dhsA)
    (hik0s : MemoInDag interp S (gClean 64) stA0Pure.myIk)
    (hik1s : MemoInDag interp S (gClean 64) stA0Pure.peerIk)
    (hstRk : MemoInDag interp S (gClean 64) stA0Pure.rk)
    (hdhsA : MemoInDag interp S (gClean 64) HonestSession.dhsA)
    (hcks : MemoInDag interp S (gClean 64) st.cks)
    (hns : st.ns = 0 ∨ st.ns = 1 ∨ st.ns = 2) (hpn : st.pn = 0) (hsid_eq : st.sid = stA0Pure.sid)
    (hsid : MemoInDag interp S (gClean 64) stA0Pure.sid)
    (hspqr : MemoInDag interp S (gClean 64) st.spqr)
    (hpk2 : MemoInDag interp S (gClean 64) (DY.DiffieHellman.dhPk HonestSession.spkB))
    (hck : DagBytesAt interp S (gClean 64) o1Pure.keys.ck ckInitId)
    (hrecv : st.recv = [{ ratchetKey := DY.DiffieHellman.dhPk HonestSession.spkB,
                          chainKey := o1Pure.keys.ck, index := 0, rIdx := 1 }]) :
    let ls : DY.PersistentLocalState.LocalState TRState := { participant := "alice", state := st }
    (∀ p ∈ trStateProxyRoots ls, MemoOKP interp S (gClean 64) AllEntry p) ∧
    (gamma interp S (gClean 64) (stateAnchorPair ls).1 ++
     gamma interp S (gClean 64) (stateAnchorPair ls).2) ∈ anchorSfxsDh := by
  let ls : DY.PersistentLocalState.LocalState TRState := { participant := "alice", state := st }
  have hanc_eq : stateAnchorPair ls =
      (o1Pure.keys.ck, recvTailTerm { ratchetKey := DY.DiffieHellman.dhPk HonestSession.spkB,
                                      chainKey := o1Pure.keys.ck, index := 0, rIdx := 1 }) := by
    unfold stateAnchorPair; dsimp only [ls]; rw [hrecv]; rfl
  obtain ⟨_, u, hu, hrt_gam⟩ := safeMemoFor_recvTailTerm_0_1
    (real := true) (interp := interp) (S := S) (g := gClean 64) (pts := pts0)
    (DY.DiffieHellman.dhPk HonestSession.spkB) o1Pure.keys.ck
  have h0Q := tiny_Q (b := [0#8]) (by simp [extraTinyBytes]) (by decide)
  have h1Q := tiny_Q (b := [1#8]) (by simp [extraTinyBytes]) (by decide)
  have hUQ : ∀ u, Symbolic.BugInjection.Proofs.Common.RealDagTermKit.IsU32Small u →
      u ∈ allBytesDh ∧ u.length ≠ 32 := fun _ h => by
    rcases h with rfl | rfl | rfl | rfl | rfl <;> exact tiny_Q (by simp [extraTinyBytes]) (by decide)
  have halice : ofByteArray "alice".toUTF8 ∈ allBytesDh ∧ (ofByteArray "alice".toUTF8).length ≠ 32 := by
    rw [ofByteArray_alice]
    exact ⟨(bytesOfReal_eq_bytesOf (id := aliceLitId) (by decide)) ▸ mem_allBytesDh_of_id (id := aliceLitId) (by decide), by decide⟩
  have hbob : ofByteArray "bob".toUTF8 ∈ allBytesDh ∧ (ofByteArray "bob".toUTF8).length ≠ 32 := by
    rw [ofByteArray_bob]
    exact ⟨(bytesOfReal_eq_bytesOf (id := bobLitId) (by decide)) ▸ mem_allBytesDh_of_id (id := bobLitId) (by decide), by decide⟩
  have proj : ∀ {t}, MemoInDag interp S (gClean 64) t → MemoOKP interp S (gClean 64) AllEntry t :=
    fun h y hy => ⟨(h y hy).1, (h y hy).2.2⟩
  refine ⟨fun p hp => ?_, ?_⟩
  · unfold trStateProxyRoots at hp; rw [hanc_eq] at hp; dsimp only [ls] at hp
    rw [hpeer, hmIk, hpIk, hrk, hdhs, hpn, hsid_eq, hrecv] at hp
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc, List.mem_append] at hp
    rcases hp with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10 | h11 | h12 | h13
    · exact (memoP_mem_bool_of (Q := TinyQ) allEntry_of_Q h0Q h1Q true h1).1
    · exact (memoP_mem_bool_of (Q := TinyQ) allEntry_of_Q h0Q h1Q false h2).1
    · exact (memoP_mem_slowString_of (Q := TinyQ) allEntry_of_Q h0Q h1Q halice (by rw [ofByteArray_alice]; decide) h3).1
    · exact (memoP_mem_slowString_of (Q := TinyQ) allEntry_of_Q h0Q h1Q hbob (by rw [ofByteArray_bob]; decide) h4).1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h5
      rcases h5 with rfl | rfl | rfl | rfl | rfl <;> exact proj ‹_›
    · exact (memoP_mem_uint32_small_of (Q := TinyQ) allEntry_of_Q hUQ hns h6).1
    · exact (memoP_mem_uint32_small_of (Q := TinyQ) allEntry_of_Q hUQ (Or.inl rfl) h7).1
    · rcases List.mem_singleton.mp h8 with rfl; exact proj hsid
    · exact (memoP_mem_slowNat_of (Q := TinyQ) allEntry_of_Q h0Q h1Q _ h9).1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h10
      rcases h10 with rfl | rfl | rfl | rfl
      · exact proj hspqr
      · exact memoP_lit_of (Q := TinyQ) allEntry_of_Q (ba := .empty)
          (tiny_Q (b := []) (by simp [extraTinyBytes]) (by decide))
      · exact proj hck.2.2
      · exact (memoP_recvTailTerm_0_1_of (Q := TinyQ) allEntry_of_Q
          (tiny_Q (b := []) (by simp [extraTinyBytes]) (by decide)) h0Q h1Q
          (tiny_Q (b := [1#8, 0#8]) (by simp [extraTinyBytes]) (by decide)) hUQ
          (fun _ h => by rcases h with rfl | rfl | rfl | rfl | rfl <;> exact tiny_Q (by simp [extraTinyBytes]) (by decide))
          _ _).1
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h11
      rcases h11 with rfl | rfl; exact proj hpk2; exact proj hck.2.2
    · exact (memoP_mem_uint32_small_of (Q := TinyQ) allEntry_of_Q hUQ (Or.inl rfl) h12).1
    · exact (memoP_mem_slowNat_of (Q := TinyQ) allEntry_of_Q h0Q h1Q _ h13).1
  · rw [hanc_eq]; dsimp only
    change (gamma' interp S (gClean 64) o1Pure.keys.ck).bytes ++ gamma interp S (gClean 64) _ ∈ anchorSfxsDh
    rw [hck.2.1, hrt_gam]; rcases hu with rfl | rfl | rfl | rfl | rfl <;> simp [anchorSfxsDh, anchorSfxsDhWith]

private theorem dhEv2_cov_bundle
    {interp' : ExternInterpretation} {r0 : ProtocolSetup} {S0 : OpaqueSymbolSemantics}
    (hReal : RealPrimsMatch interp')
    (ha : r0.alice = "alice") (hb : r0.bob = "bob") (hopk : r0.withOpk = false)
    (hpqpk : S0.kemPk (bytesOf pqskBId) = bytesOf pqpkId)
    (hck : spqrKeyBytes (S0.chainKey (bytesOf pqrInitId) [0#8] [1#8, 0#8, 0#8, 0#8]) = bytesOf pqKey0Id)
    (hpqm : S0.sendMsg (S0.init (bytesOf pqrInitId) [0#8]) (dhEv1CoinsFast.take 64) = bytesOf pqMsg0Id) :
    (∀ y ∈ ([(xClean 64).ek, (xClean 64).ct, (xClean 64).msg] ++ bobTrialTermsClean 64).flatMap
        (fun t => (gamma' interp' S0 (gClean 64) t).memo), EntryInDag y) ∧
    (∀ t ∈ ((visClean2 64).filter (·.kind == .send)).flatMap (·.terms), MemoInDag interp' S0 (gClean 64) t) ∧
    (∀ ls ∈ storedStates r0 (t6Clean 64),
      (∀ p ∈ trStateProxyRoots ls, MemoOKP interp' S0 (gClean 64) AllEntry p) ∧
      (gamma interp' S0 (gClean 64) (stateAnchorPair ls).1 ++
       gamma interp' S0 (gClean 64) (stateAnchorPair ls).2) ∈ anchorSfxsDh) ∧
    (∀ t ∈ storedSecrets (t6Clean 64),
      ∀ y ∈ (gamma' interp' S0 (gClean 64) t).memo,
        (y.2.2 ∈ allBytesDh ∨ ∃ sfx ∈ anchorSfxsDh, sfx <:+ y.2.2) ∧ DhPkMatchOk y) ∧
    (∀ t ∈ plaintextTerms (visClean2 64), MemoInDag interp' S0 (gClean 64) t) ∧
    (gamma' interp' S0 (gClean 64) (DY.DiffieHellman.dhPk HonestSession.ikA)).bytes = bytesOfReal pk0Id ∧
    (gamma' interp' S0 (gClean 64) (DY.DiffieHellman.dhPk HonestSession.ikB)).bytes = bytesOfReal pk1Id ∧
    (gamma' interp' S0 (gClean 64) (DY.DiffieHellman.dhPk HonestSession.spkB)).bytes = bytesOfReal pk2Id ∧
    (gamma' interp' S0 (gClean 64) o1Pure.ek).bytes = bytesOfReal ekId ∧
    (gamma' interp' S0 (gClean 64) (DY.DiffieHellman.dhPk HonestSession.dhsA)).bytes = bytesOfReal pk4Id ∧
    (gamma interp' S0 (gClean 64) HonestSession.ikA).length = 32 ∧
    (gamma interp' S0 (gClean 64) HonestSession.ikB).length = 32 ∧
    (gamma interp' S0 (gClean 64) HonestSession.spkB).length = 32 ∧
    (gamma interp' S0 (gClean 64) (randTerm 22 32)).length = 32 ∧
    (gamma interp' S0 (gClean 64) HonestSession.dhsA).length = 32 := by
  let g := gClean 64
  have hb00 : DagBytesAt interp' S0 g spqrA2B b00Id := dba_litByteArray (bs := [0#8]) rfl
  have hb01 : DagBytesAt interp' S0 g (DY.Libsignal.TripleRatchet.litByte 1) b01Id := dba_litByteArray (bs := [1#8]) rfl
  have hb02 : DagBytesAt interp' S0 g (DY.Libsignal.TripleRatchet.litByte 2) b02Id := dba_litByteArray (bs := [2#8]) rfl
  have hb03 : DagBytesAt interp' S0 g (DY.Libsignal.TripleRatchet.litByte 3) b03Id := dba_litByteArray (bs := [3#8]) rfl
  have hb05 : DagBytesAt interp' S0 g (DY.Literal.literalToBytes ⟨#[5]⟩) b05Id := dba_litByteArray (bs := [5#8]) rfl
  have hu32 : DagBytesAt interp' S0 g (DY.Literal.literalToBytes ⟨#[1, 0, 0, 0]⟩) u32_1Id := dba_litByteArray (bs := [1#8, 0#8, 0#8, 0#8]) rfl
  have hff32 : DagBytesAt interp' S0 g DY.Libsignal.PQXDH.discontinuity ff32Id := dba_litByteArray ofByteArray_ff32_dh
  have hzSalt : DagBytesAt interp' S0 g DY.Libsignal.TripleRatchet.zeroSalt zero32Id := dba_litByteArray ofByteArray_zero32_dh
  have hzKey : DagBytesAt interp' S0 g DY.Spqr.zeroKey zero32Id := dba_litByteArray ofByteArray_zero32_dh
  have hwrLbl : DagBytesAt interp' S0 g (DY.Libsignal.TripleRatchet.lit "WhisperRatchet") wrLblId := dba_litByteArray ofByteArray_whisperRatchet
  have hwmkLbl : DagBytesAt interp' S0 g (DY.Libsignal.TripleRatchet.lit "WhisperMessageKeys") wmkLblId := dba_litByteArray ofByteArray_whisperMsgKeys
  have hpqLbl : DagBytesAt interp' S0 g DY.Libsignal.PQXDH.pqxdhLabel pqxdhLblId := dba_litByteArray ofByteArray_pqxdhLabel
  have hwmk1 := dba_concat (id := wmkInfo1Id) (by decide) (by decide) hwmkLbl hb01
  have hwmk2 := dba_concat (id := wmkInfo2Id) (by decide) (by decide) hwmkLbl hb02
  have hwmk3 := dba_concat (id := wmkInfo3Id) (by decide) (by decide) hwmkLbl hb03
  have hwr1 := dba_concat (id := wrInfo1Id) (by decide) (by decide) hwrLbl hb01
  have hwr2 := dba_concat (id := wrInfo2Id) (by decide) (by decide) hwrLbl hb02
  have hpqi1 := dba_concat (id := pqxdhInfo1Id) (by decide) (by decide) hpqLbl hb01
  have hpqi2 := dba_concat (id := pqxdhInfo2Id) (by decide) (by decide) hpqLbl hb02
  have hpqi3 := dba_concat (id := pqxdhInfo3Id) (by decide) (by decide) hpqLbl hb03
  have hikA : DagBytesAt interp' S0 g HonestSession.ikA ikAId := dba_rand (by decide) (by decide) (by decide) (bytesOfReal_eq_bytesOf (id := ikAId) (by decide)).symm
  have hikB : DagBytesAt interp' S0 g HonestSession.ikB ikBId := dba_rand (by decide) (by decide) (by decide) (bytesOfReal_eq_bytesOf (id := ikBId) (by decide)).symm
  have hspkB : DagBytesAt interp' S0 g HonestSession.spkB spkBId := dba_rand (by decide) (by decide) (by decide) (bytesOfReal_eq_bytesOf (id := spkBId) (by decide)).symm
  have hpqskB : DagBytesAt interp' S0 g HonestSession.pqskB pqskBId := dba_rand (by decide) (by decide) (by decide) (bytesOfReal_eq_bytesOf (id := pqskBId) (by decide)).symm
  have hr22 : DagBytesAt interp' S0 g (randTerm 22 32) r22Id := dba_rand (by decide) (by decide) (by decide) (bytesOfReal_eq_bytesOf (id := r22Id) (by decide)).symm
  have hr23 : DagBytesAt interp' S0 g (randTerm 23 32) r23Id := dba_rand (by decide) (by decide) (by decide) (bytesOfReal_eq_bytesOf (id := r23Id) (by decide)).symm
  have hdhsA : DagBytesAt interp' S0 g HonestSession.dhsA dhsAId := dba_rand (by decide) (by decide) (by decide) (bytesOfReal_eq_bytesOf (id := dhsAId) (by decide)).symm
  have hc32 : DagBytesAt interp' S0 g (randTerm 32 64) 155 :=
    dba_rand (id := 155) (by decide) (by decide) (by decide) (gClean_coins32_eq.trans (bytesOfReal_eq_bytesOf (id := 155) (by decide)).symm)
  have hpk0 := dba_dhPk (id := pk0Id) hReal (by decide) (by decide) (gamma'_shape_rand32 interp' S0 g 0) (Or.inl ⟨rfl, rfl⟩) hikA
  have hpk1 := dba_dhPk (id := pk1Id) hReal (by decide) (by decide) (gamma'_shape_rand32 interp' S0 g 5) (Or.inr (Or.inl ⟨rfl, rfl⟩)) hikB
  have hpk2 := dba_dhPk (id := pk2Id) hReal (by decide) (by decide) (gamma'_shape_rand32 interp' S0 g 10) (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))) hspkB
  have hek : DagBytesAt interp' S0 g o1Pure.ek ekId :=
    dba_dhPk (id := ekId) hReal (by decide) (by decide) (gamma'_shape_rand32 interp' S0 g 22) (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))) hr22
  have hpk4 := dba_dhPk (id := pk4Id) hReal (by decide) (by decide) (gamma'_shape_rand32 interp' S0 g 24) (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))) hdhsA
  have hik0s := dba_concat (id := ik0sId) (by decide) (by decide) hb05 hpk0
  have hik1s := dba_concat (id := ik1sId) (by decide) (by decide) hb05 hpk1
  have hpqpk : DagBytesAt interp' S0 g (DY.PQKem.kemPk HonestSession.pqskB) pqpkId := by
    have h := opaque_kemPk hpqskB.2.2
    refine ⟨by decide, ?_, h.2.1⟩
    change gamma interp' S0 g (DY.PQKem.kemPk HonestSession.pqskB) = bytesOfReal pqpkId
    rw [h.2.2, show gamma interp' S0 g HonestSession.pqskB = bytesOf pqskBId from
      hpqskB.2.1.trans (bytesOfReal_eq_bytesOf (id := pqskBId) (by decide)),
      hpqpk, ← bytesOfReal_eq_bytesOf (id := pqpkId) (by decide)]
  have hctKem : DagBytesAt interp' S0 g o1Pure.ct ctKemId := dba_kemEncap hReal (by decide) (by decide) hpqpk hr23
  have hssKem := dba_kemSS (id := ssKemId) hReal (by decide) (by decide) hpqpk hr23
  have hdh02 : DagBytesAt interp' S0 g (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk HonestSession.spkB) HonestSession.ikA) dh02Id :=
    dba_congr (agree_dhPk_dh _ _) (dba_dh_dhPk hReal (by decide) (by decide)
      (by rw [bytesOfReal_eq_bytesOf (id := spkBId) (by decide), bytesOfReal_eq_bytesOf (id := pk0Id) (by decide), bytesOfReal_eq_bytesOf (id := dh02Id) (by decide)]; decide +kernel)
      hspkB hpk2 hikA hpk0)
  have hdh13 : DagBytesAt interp' S0 g (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk HonestSession.ikB) (randTerm 22 32)) dh13Id :=
    dba_congr ((agree_dhPk_dh _ _).trans (DY.DiffieHellman.dh_commutes _ _)) (dba_dh_dhPk hReal (by decide) (by decide)
      (by rw [bytesOfReal_eq_bytesOf (id := r22Id) (by decide), bytesOfReal_eq_bytesOf (id := pk1Id) (by decide), bytesOfReal_eq_bytesOf (id := dh13Id) (by decide)]; decide +kernel)
      hr22 hek hikB hpk1)
  have hdh23 : DagBytesAt interp' S0 g (DY.Libsignal.PQXDH.agree (DY.DiffieHellman.dhPk HonestSession.spkB) (randTerm 22 32)) dh23Id :=
    dba_congr ((agree_dhPk_dh _ _).trans (DY.DiffieHellman.dh_commutes _ _)) (dba_dh_dhPk hReal (by decide) (by decide)
      (by rw [bytesOfReal_eq_bytesOf (id := r22Id) (by decide), bytesOfReal_eq_bytesOf (id := pk2Id) (by decide), bytesOfReal_eq_bytesOf (id := dh23Id) (by decide)]; decide +kernel)
      hr22 hek hspkB hpk2)
  have hprkPq := dba_kdf (id := prkPqId) hReal (by decide) (by decide) hzSalt
    (dba_concat (id := ikmId) (by decide) (by decide) hff32
      (dba_concat (id := c1Id) (by decide) (by decide) hdh02
        (dba_concat (id := c2Id) (by decide) (by decide) hdh13
          (dba_concat (id := c3Id) (by decide) (by decide) hdh23 hssKem))))
  have hrkInit : DagBytesAt interp' S0 g o1Pure.keys.rk rkInitId := dba_kdf hReal (by decide) (by decide) hprkPq hpqi1
  have hckInit : DagBytesAt interp' S0 g o1Pure.keys.ck ckInitId :=
    dba_kdf hReal (by decide) (by decide) hprkPq (dba_concat (id := pqi2CId) (by decide) (by decide) hrkInit hpqi2)
  have hpqrInit : DagBytesAt interp' S0 g o1Pure.keys.pqr pqrInitId :=
    dba_kdf hReal (by decide) (by decide) hprkPq (dba_concat (id := pqi3CId) (by decide) (by decide) hckInit hpqi3)
  have hsid : DagBytesAt interp' S0 g stA0Pure.sid sidId := dba_concat (by decide) (by decide) hpk4 hrkInit
  have hdh24 := dba_congr (DY.DiffieHellman.dh_commutes _ _) (dba_dh_dhPk (id := dh24Id) hReal (by decide) (by decide)
    (by rw [bytesOfReal_eq_bytesOf (id := dhsAId) (by decide), bytesOfReal_eq_bytesOf (id := pk2Id) (by decide), bytesOfReal_eq_bytesOf (id := dh24Id) (by decide)]; decide +kernel)
    hdhsA hpk4 hspkB hpk2)
  have hprkA := dba_kdf (id := prkAId) hReal (by decide) (by decide) hrkInit hdh24
  have hstRk : DagBytesAt interp' S0 g stA0Pure.rk stA0RkId := by
    unfold stA0Pure Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceSt
      DY.Libsignal.TripleRatchet.createChain DY.Libsignal.TripleRatchet.kdfRk DY.X25519.agree
    dsimp only [o1Pure]; rw [x25519Key_dhPk_eq]; exact dba_kdf hReal (by decide) (by decide) hprkA hwr1
  have hstCks : DagBytesAt interp' S0 g stA0Pure.cks stA0CksId := by
    have hr := hstRk
    unfold stA0Pure Symbolic.Proofs.Tests.Shared.Composed.Runs.aliceSt
      DY.Libsignal.TripleRatchet.createChain DY.Libsignal.TripleRatchet.kdfRk DY.X25519.agree at hr ⊢
    dsimp only [o1Pure] at hr ⊢; rw [x25519Key_dhPk_eq] at hr ⊢
    exact dba_kdf hReal (by decide) (by decide) hprkA (dba_concat (id := wri2CId) (by decide) (by decide) hr hwr2)
  have hseed0 := dba_kdf (id := seed0Id) hReal (by decide) (by decide) hstCks hb01
  have hnck0 := dba_kdf (id := nck0Id) hReal (by decide) (by decide) hstCks hb02
  have hspqr0 := opaque_spqrInit hpqrInit.2.2 hb00.2.2
  have hkey0 : DagBytesAt interp' S0 g key0Pure pqKey0Id := by
    have h := opaque_spqrChainKey hpqrInit.2.2 hb00.2.2 hu32.2.2
    refine ⟨by decide, ?_, h.2.1⟩
    change gamma interp' S0 g
      (DY.Spqr.spqrChainKey o1Pure.keys.pqr spqrA2B (DY.Literal.literalToBytes ⟨#[1, 0, 0, 0]⟩)) =
        bytesOfReal pqKey0Id
    rw [h.2.2.1, show gamma interp' S0 g o1Pure.keys.pqr = bytesOf pqrInitId from hpqrInit.2.1.trans (bytesOfReal_eq_bytesOf (id := pqrInitId) (by decide)),
        show gamma interp' S0 g spqrA2B = [0#8] from (hb00.2.1.trans (bytesOfReal_eq_bytesOf (id := b00Id) (by decide))).trans (by decide +kernel),
        show gamma interp' S0 g (DY.Literal.literalToBytes ⟨#[1, 0, 0, 0]⟩) = [1#8, 0#8, 0#8, 0#8] from
          (hu32.2.1.trans (bytesOfReal_eq_bytesOf (id := u32_1Id) (by decide))).trans (by decide +kernel),
        hck, ← bytesOfReal_eq_bytesOf (id := pqKey0Id) (by decide)]
  have hpqMsg0 : DagBytesAt interp' S0 g (pqMsgPure 64) pqMsg0Id := by
    have h := opaque_spqrSendMsg hspqr0.1 hc32.2.2
    refine ⟨by decide, ?_, h.2.1⟩
    change gamma interp' S0 g
      (({ st := DY.Spqr.spqrInit o1Pure.keys.pqr spqrA2B,
          coins := randTerm 32 64 } : DY.Spqr.SendMsg.SubF DY.Bytes).pack) = bytesOfReal pqMsg0Id
    rw [h.2.2, hspqr0.2, show gamma interp' S0 g o1Pure.keys.pqr = bytesOf pqrInitId from hpqrInit.2.1.trans (bytesOfReal_eq_bytesOf (id := pqrInitId) (by decide)),
        show gamma interp' S0 g spqrA2B = [0#8] from (hb00.2.1.trans (bytesOfReal_eq_bytesOf (id := b00Id) (by decide))).trans (by decide +kernel),
        show gamma interp' S0 g (randTerm 32 64) = dhEv1CoinsFast.take 64 from (hc32.2.1.trans (bytesOfReal_eq_bytesOf (id := 155) (by decide))).trans coins64_dag_eq,
        hpqm, ← bytesOfReal_eq_bytesOf (id := pqMsg0Id) (by decide)]
  have hprk := dba_kdf (id := prk0Id) hReal (by decide) (by decide) hkey0 hseed0
  have hckey := dba_kdf (id := ckey0Id) hReal (by decide) (by decide) hprk hwmk1
  have hmkey := dba_kdf (id := mkey0Id) hReal (by decide) (by decide) hprk (dba_concat (id := wmki2_0Id) (by decide) (by decide) hckey hwmk2)
  have hiv := dba_kdf (id := iv0Id) hReal (by decide) (by decide) hprk (dba_concat (id := wmki3_0Id) (by decide) (by decide) hmkey hwmk3)
  have hct := dba_symEncPt (id := ct0Id) (ts := 31) hReal (by decide +kernel) (by decide) hckey hiv rfl
  have hwire := dba_trWire (id := wire0Id) (ver := 4) (cnt := 0) (prev := 0) (addr := pqAddrBytes) (by decide +kernel) (by decide) hpk4 hct hpqMsg0 pqAddrBytes_eq_serialize
  have hmi := dba_concat (id := mi0Id) (by decide) (by decide) hik0s (dba_concat (id := miR0Id) (by decide) (by decide) hik1s hwire)
  have hmac := dba_trunc8 (id := mac0Id) (by decide) (by decide) (dba_kdf (id := fmac0Id) hReal (by decide) (by decide) hmkey hmi)
  have hout := dba_concat (id := wmac0Id) (by decide) (by decide) hwire hmac
  have hzprk := dba_kdf (id := zPrkId) hReal (by decide) (by decide) hzKey hseed0
  have hzckey := dba_kdf (id := zCkeyId) hReal (by decide) (by decide) hzprk hwmk1
  have hzmkey := dba_kdf (id := zMkeyId) hReal (by decide) (by decide) hzprk (dba_concat (id := zWmki2Id) (by decide) (by decide) hzckey hwmk2)
  have hziv := dba_kdf (id := zIvId) hReal (by decide) (by decide) hzprk (dba_concat (id := zWmki3Id) (by decide) (by decide) hzmkey hwmk3)
  have hzmac := dba_trunc8 (id := zMacId) (by decide) (by decide) (dba_kdf (id := zFmacId) hReal (by decide) (by decide) hzmkey hmi)
  have hpt31 := memoInDag_plaintext (interp := interp') (S := S0) (g := g) (ts := 31) rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, hpk0.2.1, hpk1.2.1, hpk2.2.1, hek.2.1, hpk4.2.1,
    by change (gamma' interp' S0 g _).bytes.length = 32; rw [hikA.2.1, bytesOfReal_eq_bytesOf (id := ikAId) (by decide)]; decide,
    by change (gamma' interp' S0 g _).bytes.length = 32; rw [hikB.2.1, bytesOfReal_eq_bytesOf (id := ikBId) (by decide)]; decide,
    by change (gamma' interp' S0 g _).bytes.length = 32; rw [hspkB.2.1, bytesOfReal_eq_bytesOf (id := spkBId) (by decide)]; decide,
    by change (gamma' interp' S0 g _).bytes.length = 32; rw [hr22.2.1, bytesOfReal_eq_bytesOf (id := r22Id) (by decide)]; decide,
    by change (gamma' interp' S0 g _).bytes.length = 32; rw [hdhsA.2.1, bytesOfReal_eq_bytesOf (id := dhsAId) (by decide)]; decide⟩
  · intro y hy; obtain ⟨t, ht, hmy⟩ := List.mem_flatMap.mp hy
    dsimp only [bobTrialTermsClean, xClean, Symbolic.BugInjection.Proofs.Common443.CompRFaithfulInner.encParsedMsg] at ht
    rw [encWire_clean_eq, encOut_clean_eq, o1_eq, keys1_eq, stA0_eq, key0_eq] at ht
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact hek.2.2 y hmy
    · exact hctKem.2.2 y hmy
    · exact hout.2.2 y hmy
    · exact hrkInit.2.2 y hmy
    · exact hckInit.2.2 y hmy
    · exact hpqrInit.2.2 y hmy
    · exact hstCks.2.2 y hmy
    · exact hnck0.2.2 y hmy
    · exact hzckey.2.2 y hmy
    · exact hzmkey.2.2 y hmy
    · exact hziv.2.2 y hmy
    · exact hzmac.2.2 y hmy
    · exact hckey.2.2 y hmy
    · exact hmkey.2.2 y hmy
    · exact hiv.2.2 y hmy
    · exact hmac.2.2 y hmy
    · exact hpt31 y hmy
  · intro t ht; rw [sendTerms_visClean2, o1_eq] at ht
    simp only [xClean, encOut_clean_eq, List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl; exact hek.2.2; exact hctKem.2.2; exact hout.2.2
  · intro ls hls; rw [storedStates_t6Clean ha hb hopk] at hls
    dsimp only [storedStatesClean] at hls; simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
    rcases hls with rfl | rfl
    · rw [stA0_eq]; exact trState_cov_clean rfl rfl rfl rfl rfl hik0s.2.2 hik1s.2.2 hstRk.2.2 hdhsA.2.2
        hstCks.2.2 (Or.inl rfl) rfl rfl hsid.2.2 hspqr0.1 hpk2.2.2 hckInit rfl
    · unfold Symbolic.BugInjection.Proofs.Common443.Census443Defs.encSt
      rw [HonestSession.t5_length, stA0_eq]
      exact trState_cov_clean rfl rfl rfl rfl rfl hik0s.2.2 hik1s.2.2 hstRk.2.2 hdhsA.2.2
        hnck0.2.2 (Or.inr (Or.inl rfl)) rfl rfl hsid.2.2 (memoP_spqrSendState hspqr0.1 hc32.2.2) hpk2.2.2 hckInit rfl
  · intro t ht; rw [storedSecrets_t6Clean] at ht
    dsimp only [storedSecretsClean, Symbolic.Proofs.Tests.CliNonvacuity.SessionCollisionsAux.pqSecretsList] at ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    have halice : ofByteArray "alice".toUTF8 ∈ allBytesDh := by
      rw [ofByteArray_alice, ← bytesOfReal_eq_bytesOf (id := aliceLitId) (by decide)]; exact mem_allBytesDh_of_id (id := aliceLitId) (by decide)
    have hbob : ofByteArray "bob".toUTF8 ∈ allBytesDh := by
      rw [ofByteArray_bob, ← bytesOfReal_eq_bytesOf (id := bobLitId) (by decide)]; exact mem_allBytesDh_of_id (id := bobLitId) (by decide)
    rcases ht with rfl | rfl | rfl | rfl
    · exact memo_serialize_pqxdh_cov _ halice (by rw [ofByteArray_alice]; decide) (by rw [ofByteArray_alice]; decide) hikA (by simp [anchorSfxsDh, anchorSfxsDhWith]) (by simp [anchorSfxsDh, anchorSfxsDhWith])
    · exact memo_serialize_pqxdh_cov _ hbob (by rw [ofByteArray_bob]; decide) (by rw [ofByteArray_bob]; decide) hikB (by simp [anchorSfxsDh, anchorSfxsDhWith]) (by simp [anchorSfxsDh, anchorSfxsDhWith])
    · exact memo_serialize_pqxdh_cov _ hbob (by rw [ofByteArray_bob]; decide) (by rw [ofByteArray_bob]; decide) hspkB (by simp [anchorSfxsDh, anchorSfxsDhWith]) (by simp [anchorSfxsDh, anchorSfxsDhWith])
    · exact memo_serialize_pqxdh_cov _ hbob (by rw [ofByteArray_bob]; decide) (by rw [ofByteArray_bob]; decide) hpqskB (by simp [anchorSfxsDh, anchorSfxsDhWith]) (by simp [anchorSfxsDh, anchorSfxsDhWith])
  · intro t ht; rw [plaintextTerms_visClean2] at ht; rcases List.mem_singleton.mp ht with rfl; exact hpt31

/-- Kernel-certified `ExtraLeavesDisjoint` for `DhRatchetNoSendStepCli` Call 2 (`dhEv2`). -/
theorem extraLeavesDisjoint_dhEv2
    {interp' : ExternInterpretation} {r0 : ProtocolSetup} {S0 : OpaqueSymbolSemantics}
    (hReal : RealPrimsMatch interp')
    (ha : r0.alice = "alice") (hb : r0.bob = "bob") (hopk : r0.withOpk = false)
    (hpqpk : S0.kemPk (bytesOf pqskBId) = bytesOf pqpkId)
    (hck : spqrKeyBytes (S0.chainKey (bytesOf pqrInitId) [0#8] [1#8, 0#8, 0#8, 0#8]) = bytesOf pqKey0Id)
    (hpqm : S0.sendMsg (S0.init (bytesOf pqrInitId) [0#8]) (dhEv1CoinsFast.take 64) = bytesOf pqMsg0Id) :
    ExtraLeavesDisjoint interp' r0 S0 (gClean 64)
      (runTrace r0 (ssClean2 64)) (visClean2 64)
      ([(xClean 64).ek, (xClean 64).ct, (xClean 64).msg] ++
        (bobTrials r0 (runTrace r0 (ssClean2 64)) dhP0 (xClean 64)
          (Symbolic.BugInjection.Proofs.Common443.CompRFaithfulInner.encParsedMsg
            HonestSession.t5 HonestSession.stA0 64 33)).flatMap
          (DY.Libsignal.Composed.Refinement.trialTerms (honestSaltsOf r0 (ssClean2 64))
            (Symbolic.BugInjection.Proofs.Common443.CompRFaithfulInner.encParsedMsg
              HonestSession.t5 HonestSession.stA0 64 33)))
      (shiftExtraLeavesKg keygenSetup false) := by
  rw [runTrace_ssClean2 ha hb hopk, bobTrials_clean2 ha hb hopk (t6Clean 64),
      honestSaltsOf_ssClean2 ha hb hopk, bobTrialTerms_clean2]
  obtain ⟨hNew, hSend, hSts, hSecs, hPts, _⟩ := dhEv2_cov_bundle hReal ha hb hopk hpqpk hck hpqm
  exact extraLeavesDisjoint_of_bytesBool (allBytes := allBytesDh) (injBytes := injBytesDh)
    (anchorSfxs := anchorSfxsDh)
    (fun y hy => ⟨(hNew y hy).1, (hNew y hy).2.1⟩) (fun t ht y hy => (hSend t ht y hy).1)
    (fun ls hls => ⟨fun p hp y hy => ((hSts ls hls).1 p hp y hy).1, (hSts ls hls).2⟩)
    (fun t ht y hy => (hSecs t ht y hy).1) (fun t ht y hy => (hPts t ht y hy).1)
    dh_extra_disjoint_bool

/-- Kernel-certified `DhKeysDisjoint` for `DhRatchetNoSendStepCli` Call 2 (`dhEv2`), reusing
`dh_extra_disjoint_bool` and `dagRealPairwiseNoCollide` with zero additional certificates. -/
theorem dhKeysDisjoint_dhEv2
    {interp' : ExternInterpretation} {r0 : ProtocolSetup} {S0 : OpaqueSymbolSemantics}
    (hReal : RealPrimsMatch interp')
    (ha : r0.alice = "alice") (hb : r0.bob = "bob") (hopk : r0.withOpk = false)
    (hpqpk : S0.kemPk (bytesOf pqskBId) = bytesOf pqpkId)
    (hck : spqrKeyBytes (S0.chainKey (bytesOf pqrInitId) [0#8] [1#8, 0#8, 0#8, 0#8]) = bytesOf pqKey0Id)
    (hpqm : S0.sendMsg (S0.init (bytesOf pqrInitId) [0#8]) (dhEv1CoinsFast.take 64) = bytesOf pqMsg0Id) :
    DhKeysDisjoint interp' r0 S0 (gClean 64)
      (runTrace r0 (ssClean2 64)) (visClean2 64)
      ([(xClean 64).ek, (xClean 64).ct, (xClean 64).msg] ++
        (bobTrials r0 (runTrace r0 (ssClean2 64)) dhP0 (xClean 64)
          (Symbolic.BugInjection.Proofs.Common443.CompRFaithfulInner.encParsedMsg
            HonestSession.t5 HonestSession.stA0 64 33)).flatMap
          (DY.Libsignal.Composed.Refinement.trialTerms (honestSaltsOf r0 (ssClean2 64))
            (Symbolic.BugInjection.Proofs.Common443.CompRFaithfulInner.encParsedMsg
              HonestSession.t5 HonestSession.stA0 64 33)))
      (shiftExtraLeavesKg keygenSetup false) dhKeysDh := by
  rw [runTrace_ssClean2 ha hb hopk, bobTrials_clean2 ha hb hopk (t6Clean 64),
      honestSaltsOf_ssClean2 ha hb hopk, bobTrialTerms_clean2]
  obtain ⟨hNew, hSend, hSts, hSecs, hPts, hpk0, hpk1, hpk2, hek, hpk4, hl0, hl1, hl2, hl3, hl4⟩ :=
    dhEv2_cov_bundle hReal ha hb hopk hpqpk hck hpqm
  have hAllMatch : ∀ y ∈ (prefixTerms r0 (t6Clean 64) (visClean2 64) ++
      ([(xClean 64).ek, (xClean 64).ct, (xClean 64).msg] ++ bobTrialTermsClean 64)).flatMap
        (fun t => (gamma' interp' S0 (gClean 64) t).memo),
      DhPkMatchOk y := fun y hy => by
    rw [List.flatMap_append] at hy
    rcases List.mem_append.mp hy with hy_pref | hy_new
    · obtain ⟨t, ht, hmy⟩ := List.mem_flatMap.mp hy_pref
      dsimp only [prefixTerms, principalTerms] at ht; simp only [List.mem_append, List.mem_map] at ht
      rcases ht with ((hsend | ⟨ls, hls, rfl⟩) | hsec) | hpt
      · exact (hSend t hsend y hmy).2.2
      · rcases serialize_localTR_memo interp' S0 (gClean 64) ls hmy with ⟨p, hp, hmp⟩ | ⟨_, hsfx⟩
        · exact ((hSts ls hls).1 p hp y hmp).2
        · exact dhPkMatchOk_of_anchor_sfx (hSts ls hls).2 hsfx
      · exact (hSecs t hsec y hmy).2
      · exact (hPts t hpt y hmy).2.2
    · exact (hNew y hy_new).2.2
  refine dhKeysDisjoint_of_bytesBool (allBytes := allBytesDh) (injBytes := injBytesDh)
    (anchorSfxs := anchorSfxsDh) ?_ ?_ ?_ (fun ls hls => (hSts ls hls).2) dh_extra_disjoint_bool
  · intro s hs; simp only [dhKeysDh, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · unfold gamma; rw [hpk0]; exact mem_injBytesDh_of_id (id := pk0Id) (by decide) (by decide) (by decide)
    · unfold gamma; rw [hpk1]; exact mem_injBytesDh_of_id (id := pk1Id) (by decide) (by decide) (by decide)
    · unfold gamma; rw [hpk2]; exact mem_injBytesDh_of_id (id := pk2Id) (by decide) (by decide) (by decide)
    · change (gamma' _ _ _ o1Pure.ek).bytes ∈ injBytesDh; rw [hek]
      exact mem_injBytesDh_of_id (id := ekId) (by decide) (by decide) (by decide)
    · unfold gamma; rw [hpk4]; exact mem_injBytesDh_of_id (id := pk4Id) (by decide) (by decide) (by decide)
  · intro s hs y hy hbytes; have hm := hAllMatch y hy
    simp only [dhKeysDh, List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · exact (gamma'_shape_dhPk_rand32 hReal S0 hl0).trans (hm.1 (hbytes.symm.trans hpk0)).symm
    · exact (gamma'_shape_dhPk_rand32 hReal S0 hl1).trans (hm.2.1 (hbytes.symm.trans hpk1)).symm
    · exact (gamma'_shape_dhPk_rand32 hReal S0 hl2).trans (hm.2.2.1 (hbytes.symm.trans hpk2)).symm
    · exact (gamma'_shape_dhPk_rand32 hReal S0 hl3).trans (hm.2.2.2.1 (hbytes.symm.trans hek)).symm
    · exact (gamma'_shape_dhPk_rand32 hReal S0 hl4).trans (hm.2.2.2.2 (hbytes.symm.trans hpk4)).symm
  · intro s₁ hs₁ s₂ hs₂ hbytes; simp only [dhKeysDh, List.mem_cons, List.not_mem_nil, or_false] at hs₁ hs₂
    have hneq : ∀ {i j : Nat}, i < dagSize → j < dagSize → (opOf i).isAI = true → i ≠ j →
        bytesOfReal i ≠ bytesOfReal j := fun hi hj hai hne h =>
      hne (dagPairwiseOk_eq_of_ai_for true hi hj (Or.inl hai) h)
    rcases hs₁ with rfl | rfl | rfl | rfl | rfl <;> rcases hs₂ with rfl | rfl | rfl | rfl | rfl
    all_goals first
      | rfl
      | (change (gamma' interp' S0 (gClean 64) _).bytes = (gamma' interp' S0 (gClean 64) _).bytes at hbytes
         (try rw [hpk0] at hbytes); (try rw [hpk1] at hbytes); (try rw [hpk2] at hbytes)
         (try (change (gamma' interp' S0 (gClean 64) o1Pure.ek).bytes = _ at hbytes; rw [hek] at hbytes))
         (try (change _ = (gamma' interp' S0 (gClean 64) o1Pure.ek).bytes at hbytes; rw [hek] at hbytes))
         (try rw [hpk4] at hbytes)
         exact absurd hbytes (hneq (by decide) (by decide) (by decide) (by decide)))

end Unsealed

end Symbolic.BugInjection.Disproofs.Impl.DhRatchetNoSendStep.NodesHelper
