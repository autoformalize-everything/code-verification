/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticDecryptCloneNotPersisted.RealDag7003
public import BugInjection.Proofs.Spec.SyntheticDecryptCloneNotPersisted.RealNoExplains
public import BugInjection.Proofs.Spec.SyntheticRecvCommon.Clean2BobStart7003
public import BugInjection.Proofs.Spec.SyntheticRecvCommon.MacLaws7003
public import Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision
import BugInjection.Proofs.Spec.SyntheticDecryptCloneNotPersisted.RealSpqr7003
import DY.Bytes.Basic
import DY.Trace.Basic
import Symbolic.Proofs.Tests.Shared.Composed.PrunedSpecLemmas
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic

/-!
# Real-Primitive Clean-Prefix Non-Collision at Step 2 (`RealCleanNoCol2.lean`)

Establishes under `CliSetupMatchesRealPinned setup7003 (interp, W) r` and `RealSpqrMatch S`
(at fixed SPQR coin draw length `cl₁ = 64`, with zero `compTag4` HMAC inversion):
1. `not_kyberMismatchOn_xClean_real`: refutes `KyberMismatchOn` on `xClean 64` using the certified
   row-0 real Kyber-1024 roundtrip (`interp_kyberEncaps_7003`, `interp_kyberDecaps_7003`).
2. `xClean_mem_real`, `runMatches_clean0_real`, `runMatches_clean1_real`, `explains_clean2_real`.
3. `not_nextEventCollides_ev2_m1_real`: refutes `NextEventCollides` at `ev2_m1` (`bobStart`),
   refuting `MacTagForgeryOrCollision` purely symbolically (`ownSalts = [key0Pure]` inside
   `honestSaltsOf = [zeroKey, key0Pure]`).
-/

public section

set_option autoImplicit false
set_option maxRecDepth 200000
set_option linter.unusedSimpArgs false

namespace Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted

unseal DY.Bytes

open scoped DY.Libsignal.Composed
open CryptoProofLib.Refinement (ExternInterpretation)
open DY (ExecTrace)
open DY.DiffieHellman (dhPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH.Refinement (wirePrekeyTag)
open DY.Libsignal.TripleRatchet
  (messageVersion parseTrSignalMsg consumeMessageKey skippedSeeds createChain kdfCk spqrB2A)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup ProtocolSetupWF OpaqueSymbolSemantics Ghost Step VisEntry
   PreKeyFields gamma secretBytes preKeySpqrIndex parsePreKeyWire
   randTerm setupTrace setupSecret setupPublic runTrace newRandoms received
   rngEntry kyberCoinEntries aliceVis
   exposures stepView storedSecrets storedStates honestSaltsOf
   plaintextTerms trialTerms bobTrials
   getMessageSentAt_attackerKnows preKeyRepresentationsOn
   kyberEncapsBytes kyberDecapsBytes KyberMismatchOn
   GhostAndSemMatchSetup OutputsMatch RunMatches MatchesEventsAt Explains
   BobSessionStartCollidesOrImplicitRejectsOn lastSent)
open DY.Libsignal.Composed.Refinement.Cli
  (ExternContractsHoldCli RealPrimsMatch RealSpqrMatch ReadCollisionCli NextEventCollides)
open Symbolic.Swarm.CREF
  (b1_setupTr4 b1_setupPublic_5 b1_setupPublic_6 b1_setupPublic_7)
open Symbolic.Proofs.Tests.Shared.Composed
open Symbolic.Proofs.Tests.Shared.Composed.Runs (aliceSt encSig parse_encMsg recvSt)
open Symbolic.Proofs.Tests.Shared.Composed.PrunedSpecLemmas (spqrRecv_init_pos)
open Symbolic.Proofs.Tests.CliNonvacuity.Defs (matchesEvents_run1)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeSteps
  (m0Of setupTrace_false_eq m0_ok_false m0_next_false vis_m0_false visStep visEncStep)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
  (getMessageSentAt_eq_at? setupPublic_0_bridge setupPublic_2_bridge)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm (tRnd)
open Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision
  (not_preKeyStartCollidesOrRejects_of_clean not_nextEventCollides_accepted_prekey)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval (gamma_randTerm_nz)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.TraceEvents7003
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PrefixPins7003 (SemPinned2)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Data hiding
  dagDepth dagSize bytesOf
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Nodes
  (gClean7003 o1Pure stA0Pure key0Pure pqMsg1Pure stA1Pure encMsg1Pure encSig1Pure)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003States (symDec_symEnc_mem_eq)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.MacLaws7003
  (not_readCollisionCli_of_no_decrypt_and_kyber)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Real7003KyberLits
  (compKyber7003Pk compKyber7003Sk compKyber7003E0 compKyber7003Ct0_length)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean2BobStart7003
  (r0 setupTrace_eq_t4 setupSecret_eq_r0 setupPublic_eq_r0
   m1Clean ssClean2 t6Clean visClean2 xClean p1Of parse_out1Of eq_cons_tail_of_head?
   getMessageSentAt_le spqrHeaded_computeMac forall₂_append ev0_nextBundleIds
   t5_sent_25_26 lastSent_t5_t6Clean exposures_t4_t5 newRandoms_t4_t5
   m1Clean_props vis_m1Clean newRandoms_t5_t6Clean exposures_t5_t6Clean
   runTrace_ssClean2 storedStates_t6Clean storedSecrets_t6Clean honestSaltsOf_ssClean2
   plaintextTerms_visClean2 sendTerms_visClean2 ghostWF_clean2 modelRunWF_clean2)
open Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.RealDag7003
  (realBytesOf realSafeMemo_of_termAt gamma_of_realTermAt
   not_memoCollisionOn_of_realSafeMemo interp_kyberEncaps_7003 interp_kyberDecaps_7003
   realSafeMemo_plaintext realCoins32_safe_and_gamma
   mkRealCommonNodes mkRealM1Nodes
   ghostAndSemMatchSetup_gClean7003_real
   realSafeMemo_pqSecrets7003 realSafeMemo_stA0 realSafeMemo_stA1)
open Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.RealSpqr7003
  (semPinned2_64_of_realSpqrMatch hikA_pub_eq_pk0)

attribute [local irreducible] Symbolic.BugInjection.hexBytes

/-! ## 1. `fits_extract_7003` and `¬ KyberMismatchOn` -/

theorem fits_extract_7003 {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks} {r : ProtocolSetup}
    (hfits : CliSetupMatchesRealPinned setup7003 (interp, W) r) :
    ProtocolSetupWF r ∧
    r.alice = "alice" ∧
    r.bob = "bob" ∧
    r.withOpk = false ∧
    r.regIdA = 1111 ∧
    r.spkId = 7#32 ∧
    r.kpkId = 9#32 ∧
    secretBytes r 0 = setup7003.aliceId ∧
    r.opaqueBytes r.spkSigTerm = setup7003.spkSig ∧
    r.opaqueBytes r.pqpkPubTerm = setup7003.kyberPk ∧
    r.opaqueBytes r.pqpkSigTerm = setup7003.kyberPkSig ∧
    r.kyberSecB = setup7003.kyberSec ∧
    ExternContractsHoldCli interp ∧
    RealPrimsMatch interp := by
  obtain ⟨⟨hwf, hopk, hregA, _hregB, hspkId, hkpkId, hs0, _hs1, _hs2, ho5, ho6, ho7, hks, _⟩,
    hc, hReal⟩ := hfits.1
  obtain ⟨_, ha, hb⟩ := hfits.2
  exact ⟨hwf, ha, hb, hopk, hregA, hspkId, hkpkId, hs0, ho5, ho6, ho7, hks, hc, hReal⟩

theorem not_kyberMismatchOn_xClean_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} (p : PreKeyFields)
    (hfits : CliSetupMatchesRealPinned setup7003 (interp, W) r) :
    ¬ KyberMismatchOn interp r S (gClean7003 false 64 0) p (xClean 64) := by
  obtain ⟨hwf, _, _, _, _, _, _, _, _, ho6, _, hks, _, hReal⟩ := fits_extract_7003 hfits
  rintro ⟨eTerm, ct', ss', hct_eq, _, _, henc', hndec'⟩
  have hp6 : r.pqpkPubTerm = DY.PQKem.kemPk (tRnd 16 64) := b1_setupPublic_6 r hwf.1
  have hct_clean : (xClean 64).ct =
      (DY.PQKem.kemEncap (DY.PQKem.kemPk (tRnd 16 64)) (tRnd 23 32)).1 := rfl
  rw [hct_clean, hp6] at hct_eq
  have hv := congrArg (fun b : DY.Bytes => b.view? DY.PQKem.Encap.SubF) hct_eq
  dsimp only [DY.PQKem.kemEncap] at hv
  rw [DY.BytesView.view_pack, DY.BytesView.view_pack] at hv
  injection hv with hsub
  have he_eq : tRnd 23 32 = eTerm := congrArg DY.PQKem.Encap.SubF.entropy hsub
  subst he_eq
  have he_gam : gamma interp S (gClean7003 false 64 0) (tRnd 23 32) = compKyber7003E0 := by
    change gamma interp S (gClean7003 false 64 0) (randTerm 23 32) = compKyber7003E0
    rw [gamma_randTerm_nz interp S _ (by decide)]
    decide +kernel
  have ho6_eq : r.opaqueBytes r.pqpkPubTerm = compKyber7003Pk :=
    ho6.trans (by decide +kernel)
  have hsk_eq : r.kyberSecB.drop 1 = compKyber7003Sk := by
    rw [hks]; decide +kernel
  unfold kyberEncapsBytes at henc'
  rw [ho6_eq, he_gam, interp_kyberEncaps_7003 hReal] at henc'
  dsimp only [Option.map] at henc'
  rw [List.take_left' compKyber7003Ct0_length, List.drop_left' compKyber7003Ct0_length] at henc'
  injection henc' with hpair
  injection hpair with hct'_eq hss'_eq
  subst hct'_eq hss'_eq
  unfold kyberDecapsBytes at hndec'
  rw [hsk_eq, interp_kyberDecaps_7003 hReal] at hndec'
  exact hndec' rfl

/-! ## 2. Clean 2-Step `Explains` under Real Primitives (`cl₁ = 64`) -/

theorem p1_false_message_eq : (p1Of false).message = msg1M1Bytes := by
  decide +kernel

attribute [local irreducible] p1Of

private theorem setupTr4_net_at_real (i : Nat) :
    ((b1_setupTr4 "alice" "bob").at? i : Option DY.Network.ExecEntryT) =
    if i = 21 then some (Symbolic.Swarm.CREF.b1_NetE (DY.Signature.sign (randTerm 5 32) (randTerm 17 64)
      (DY.Libsignal.PQXDH.encodeKEM (DY.PQKem.kemPk (randTerm 16 64)))))
    else if i = 20 then some (Symbolic.Swarm.CREF.b1_NetE (DY.PQKem.kemPk (randTerm 16 64)))
    else if i = 15 then some (Symbolic.Swarm.CREF.b1_NetE (DY.Signature.sign (randTerm 5 32) (randTerm 11 64)
      (DY.Libsignal.PQXDH.encodeEC (dhPk (randTerm 10 32)))))
    else if i = 14 then some (Symbolic.Swarm.CREF.b1_NetE (dhPk (randTerm 10 32)))
    else if i = 8 then some (Symbolic.Swarm.CREF.b1_NetE (DY.Signature.vk (randTerm 5 32)))
    else if i = 7 then some (Symbolic.Swarm.CREF.b1_NetE (dhPk (randTerm 5 32)))
    else if i = 3 then some (Symbolic.Swarm.CREF.b1_NetE (DY.Signature.vk (randTerm 0 32)))
    else if i = 2 then some (Symbolic.Swarm.CREF.b1_NetE (dhPk (randTerm 0 32)))
    else none := by
  unfold b1_setupTr4 Symbolic.Swarm.CREF.b1_setupTr3 Symbolic.Swarm.CREF.b1_setupTr2
    Symbolic.Swarm.CREF.b1_setupTr1 Symbolic.Swarm.CREF.b1_RndE Symbolic.Swarm.CREF.b1_NetE
    Symbolic.Swarm.CREF.b1_EvE Symbolic.Swarm.CREF.b1_StE
  repeat first
    | rw [Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PrefixPins7003.at?_append_other_eq
        (E₂ := DY.Network.ExecEntryT) rfl]
    | rw [Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PrefixPins7003.at?_append_same_eq
        (fun _ => rfl)]
  rw [Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PrefixPins7003.at?_nil_eq]
  simp only [Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PrefixPins7003.length_append_eq]
  have hnil : (DY.Trace.nil : ExecTrace).length = 0 := DY.Trace.length_eq_1
  rw [hnil]

private def realInitCoinsPieces7003 : List HwBytes :=
  [realBytesOf r22Id] ++
    ((List.range 32).map fun j => (coins0Bytes.drop (32 + 4 * j)).take 4) ++
    [realBytesOf dhsAId]

private theorem realInitCoinsPieces7003_spec :
    realInitCoinsPieces7003.all (· != []) = true ∧
    realInitCoinsPieces7003.flatten = coins0Bytes ∧
    ((List.range 32).all fun j =>
      let p := (coins0Bytes.drop (32 + 4 * j)).take 4
      (p.length == 4) && (p.head? == (realBytesOf r23Id)[j]?)) = true := by
  decide +kernel

theorem xClean_mem_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics}
    (hfits : CliSetupMatchesRealPinned setup7003 (interp, W) r)
    (hkpk : S.kemPk (realBytesOf pqskBId) = realBytesOf pqpkId)
    (hsem2 : SemPinned2 S 64) :
    xClean 64 ∈ preKeyRepresentationsOn interp r S (gClean7003 false 64 0)
      (runTrace r (ssClean2 64)) out1M1Bytes := by
  obtain ⟨_, ha, hb, hopk, _, hspkId, hkpkId, hs0, _, _, _, _, hc, hReal⟩ :=
    fits_extract_7003 hfits
  let g := gClean7003 false 64 0
  have cn := mkRealCommonNodes (pts := [tRnd 31 32]) (cl₁ := 64) hc hReal hkpk hsem2
  have mn := mkRealM1Nodes hc hReal cn List.mem_cons_self
  rw [runTrace_ssClean2 ha hb hopk]
  obtain ⟨hs25, hs26⟩ := t5_sent_25_26
  have hle56 : HonestSession.t5 ≤ t6Clean 64 := (m1Clean_props 64).2.2.2.2.1
  have hkek : (xClean 64).ek.AttackerKnows (t6Clean 64) :=
    getMessageSentAt_attackerKnows (getMessageSentAt_le hle56 hs25)
  have hkct : (xClean 64).ct.AttackerKnows (t6Clean 64) :=
    getMessageSentAt_attackerKnows (getMessageSentAt_le hle56 hs26)
  have hkmsg : (xClean 64).msg.AttackerKnows (t6Clean 64) := by
    have hls := lastSent_t5_t6Clean 64
    unfold lastSent at hls
    split at hls
    · exact getMessageSentAt_attackerKnows hls
    · cases hls
  have hp : parsePreKeyWire out1M1Bytes = some (p1Of false) := parse_out1Of false
  have hp_opk : (p1Of false).preKeyId = none := by decide +kernel
  have hikA_pub : DY.Libsignal.Composed.Refinement.pubBytes interp r.ikASecBytes =
      realBytesOf pk0Id := hikA_pub_eq_pk0 hs0 hReal
  refine ⟨hkek, hkct, hkmsg,
    ⟨p1Of false, hp, ?_, ?_, ?_, by decide +kernel, ?_, ?_, ?_,
      ⟨false, p1Of false, hp, hp_opk⟩⟩,
    ⟨p1Of false, hp, ⟨(encSig1Pure 64).2, parse_encMsg _ _ _ _, ?_, ?_,
      spqrHeaded_computeMac _ _ _ _, ?_, ?_, ?_,
      by change (0 : UInt32).toNat = _; decide +kernel,
      by change (4 : UInt8).toNat = _; decide +kernel⟩⟩⟩
  · dsimp only [xClean]; rw [gamma_of_realTermAt cn.ek]; decide +kernel
  · dsimp only [xClean]; rw [gamma_of_realTermAt cn.ctKem]; decide +kernel
  · dsimp only [xClean]; rw [gamma_of_realTermAt mn.out1]; decide +kernel
  · rw [hspkId]; decide +kernel
  · rw [hkpkId]; decide +kernel
  · rw [hikA_pub]; decide +kernel
  · rw [gamma_of_realTermAt mn.wire1]; decide +kernel
  · rw [gamma_of_realTermAt mn.mac1]; decide +kernel
  · rw [gamma_of_realTermAt mn.ct1]; decide +kernel
  · dsimp only [encSig1Pure, encSig, stA0Pure, aliceSt]
    rw [gamma_of_realTermAt cn.pk4]; decide +kernel
  · dsimp only [encSig1Pure, encSig]; change gamma interp S g (pqMsg1Pure 64) = _
    rw [gamma_of_realTermAt cn.pqMsg1]; decide +kernel

theorem runMatches_clean0_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics}
    (hfits : CliSetupMatchesRealPinned setup7003 (interp, W) r)
    (hgc : GhostAndSemMatchSetup interp r S (gClean7003 false 64 0))
    (hkpk : S.kemPk (realBytesOf pqskBId) = realBytesOf pqpkId)
    (hsem2 : SemPinned2 S 64) :
    RunMatches interp r S (gClean7003 false 64 0) (setupTrace r) (m0Of false) ev0
      (stepView (m0Of false) HonestSession.t4 false) none := by
  obtain ⟨hwf, ha, hb, hopk, _, _, _, _, ho5, ho6, ho7, _, hc, hReal⟩ :=
    fits_extract_7003 hfits
  let g := gClean7003 false 64 0
  have cn := mkRealCommonNodes (pts := [tRnd 31 32]) (cl₁ := 64) hc hReal hkpk hsem2
  have hst_eq := setupTrace_eq_t4 ha hb hopk
  have ht4_b1 : HonestSession.t4 = b1_setupTr4 "alice" "bob" :=
    setupTrace_false_eq.symm.trans
      (Symbolic.Swarm.CREF.b1_setupTrace_eq r0 (by show "alice" ≠ "bob"; decide))
  have hrec_eq : received HonestSession.t4 [14, 15, 20, 21] =
      [dhPk (tRnd 10 32), setupPublic r 5, setupPublic r 6, setupPublic r 7] := by
    rw [ht4_b1, b1_setupPublic_5 r hwf.1, b1_setupPublic_6 r hwf.1, b1_setupPublic_7 r hwf.1]
    simp only [received, List.filterMap_cons, List.filterMap_nil, getMessageSentAt_eq_at?,
      setupTr4_net_at_real, Symbolic.Swarm.CREF.b1_NetE, tRnd, randTerm]
    rfl
  let inp0 : VisEntry :=
    ⟨.recv, [dhPk (tRnd 10 32), setupPublic r 5, setupPublic r 6, setupPublic r 7], .bundle, none⟩
  let done0 := DY.Libsignal.Composed.Refinement.eventIdx
    DY.Libsignal.Composed.Refinement.isAliceDone HonestSession.t4 HonestSession.t5
  let drs0 : List VisEntry :=
    [rngEntry (randTerm 22 32)] ++ kyberCoinEntries (randTerm 23 32) ++
      [{ rngEntry HonestSession.dhsA with anchor := done0 }]
  have hvis0 : stepView (m0Of false) HonestSession.t4 false = inp0 :: (drs0 ++ []) := by
    rw [vis_m0_false, List.append_nil]; unfold visStep; rw [exposures_t4_t5, List.append_nil]
    simp only [m0Of, Bool.false_eq_true, ↓reduceIte, aliceVis, HonestSession.bh1,
      Option.toList, List.append_nil]
    have hnr0 : (newRandoms HonestSession.t4 HonestSession.t5).map (·.1) =
        [randTerm 22 32, randTerm 23 32, HonestSession.dhsA] := by rw [newRandoms_t4_t5]; rfl
    rw [hrec_eq, hnr0]; rfl
  refine ⟨rfl, rfl, trivial, hb.symm, by rw [hst_eq]; exact m0_ok_false, ⟨out0Raw, rfl⟩,
    by rw [hst_eq, vis_m0_false (DY.Libsignal.Composed.Refinement.runWrapped ev0), vis_m0_false false],
    inp0, drs0, [], hvis0, ?_, ?_, ?_, trivial, fun _ _ => trivial⟩
  · refine ⟨rfl, ?_, by dsimp only [ev0]; rw [bun0Raw_eq]; decide +kernel⟩
    dsimp only [ev0]; rw [bun0Raw_eq]
    have hg4 : gamma interp S g (dhPk (tRnd 10 32)) = realBytesOf pk2Id := gamma_of_realTermAt cn.pk2
    have hg5 : gamma interp S g (setupPublic r 5) = setup7003.spkSig :=
      (hgc.2.1 r.spkSigTerm (by simp)).trans ho5
    have hg6 : gamma interp S g (setupPublic r 6) = setup7003.kyberPk :=
      (hgc.2.1 r.pqpkPubTerm (by simp)).trans ho6
    have hg7 : gamma interp S g (setupPublic r 7) = setup7003.kyberPkSig :=
      (hgc.2.1 r.pqpkSigTerm (by simp)).trans ho7
    refine ⟨by decide +kernel, by rw [hg4]; decide +kernel, by rw [hg5]; decide +kernel,
      by rw [hg6]; decide +kernel, by rw [hg7]; decide +kernel⟩
  · refine ⟨realInitCoinsPieces7003,
      fun p hp => bne_iff_ne.mp (List.all_eq_true.mp realInitCoinsPieces7003_spec.1 p hp),
      by dsimp only [ev0]; rw [coins0Raw_eq, realInitCoinsPieces7003_spec.2.1], ?_⟩
    dsimp only [realInitCoinsPieces7003, drs0]
    refine forall₂_append (forall₂_append ?_ ?_) ?_
    · refine .cons ⟨rfl, ?_⟩ .nil
      dsimp only [rngEntry, List.map]
      exact congrArg (· :: []) (gamma_of_realTermAt cn.r22)
    · have hr23_gam : gamma interp S g (randTerm 23 32) = realBytesOf r23Id :=
        gamma_of_realTermAt cn.r23
      have hr23_len : (realBytesOf r23Id).length = 32 := by decide
      unfold kyberCoinEntries
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      intro j hj
      have hok := List.all_eq_true.mp realInitCoinsPieces7003_spec.2.2 j hj
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      exact ⟨rfl, hok.1, randTerm 23 32, rfl, by rw [hr23_gam, hr23_len],
        by rw [hr23_gam]; exact hok.2⟩
    · refine .cons ⟨rfl, ?_⟩ .nil
      dsimp only [rngEntry, List.map]
      exact congrArg (· :: []) (gamma_of_realTermAt cn.dhsA)
  · dsimp only [OutputsMatch, ev0]; rw [out0Raw_eq]; rfl

theorem runMatches_clean1_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics}
    (hfits : CliSetupMatchesRealPinned setup7003 (interp, W) r)
    (hkpk : S.kemPk (realBytesOf pqskBId) = realBytesOf pqpkId)
    (hsem2 : SemPinned2 S 64) :
    RunMatches interp r S (gClean7003 false 64 0)
      ((m0Of false).next (setupTrace r)) (m1Clean 64) ev1_m1
      (stepView (m1Clean 64) HonestSession.t5 true) (some (none, 7#32, 9#32)) := by
  obtain ⟨_, ha, hb, hopk, hregA, _, _, hs0, _, _, _, _, hc, hReal⟩ :=
    fits_extract_7003 hfits
  let g := gClean7003 false 64 0
  have cn := mkRealCommonNodes (pts := [tRnd 31 32]) (cl₁ := 64) hc hReal hkpk hsem2
  have mn := mkRealM1Nodes hc hReal cn List.mem_cons_self
  have htr1 : (m0Of false).next (setupTrace r) = HonestSession.t5 := by
    rw [setupTrace_eq_t4 ha hb hopk, m0_next_false]
  have hw1 : DY.Libsignal.Composed.Refinement.runWrapped ev1_m1 = true := by
    unfold DY.Libsignal.Composed.Refinement.runWrapped
    dsimp [ev1_m1]; rw [out1M1Raw_eq]; decide +kernel
  let inp1 : VisEntry := ⟨.pt, [tRnd 31 32], .single, none⟩
  let drs1 : List VisEntry := [rngEntry (randTerm 32 64)]
  let out1 : VisEntry := ⟨.send, [o1Pure.ek, o1Pure.ct, encMsg1Pure 64], .preKeySend, none⟩
  have hvis1 : stepView (m1Clean 64) HonestSession.t5 true = inp1 :: (drs1 ++ [out1]) := by
    rw [vis_m1Clean, visEncStep, newRandoms_t5_t6Clean, lastSent_t5_t6Clean,
        exposures_t5_t6Clean, List.append_nil]
    rfl
  have hikA_pub : DY.Libsignal.Composed.Refinement.pubBytes interp r.ikASecBytes =
      realBytesOf pk0Id := hikA_pub_eq_pk0 hs0 hReal
  refine ⟨rfl, rfl, trivial, trivial,
    by rw [htr1]; exact (m1Clean_props 64).2.1, ⟨out1M1Raw, rfl⟩,
    by rw [htr1, hw1], inp1, drs1, [out1], hvis1, ?_, ?_, ?_, trivial, fun _ _ => trivial⟩
  · refine ⟨rfl, ?_⟩
    have hm0_gam : gamma interp S g (tRnd 31 32) = pt1M1Bytes := by
      change gamma interp S g (randTerm 31 32) = pt1M1Bytes
      rw [gamma_randTerm_nz interp S g (by decide)]
      rfl
    dsimp only [inp1, List.map]; rw [hm0_gam]
    dsimp [ev1_m1]; rw [pt1M1Raw_eq]
  · refine ⟨[coins1Bytes.take 64], fun p hp => by rcases List.mem_singleton.mp hp with rfl; decide,
      by dsimp [ev1_m1]; rw [coins1Raw_eq, List.append_nil]; exact List.take_prefix _ _, ?_⟩
    refine List.Forall₂.cons ⟨rfl, ?_⟩ List.Forall₂.nil
    dsimp only [rngEntry, List.map]
    exact congrArg (· :: [])
      (realCoins32_safe_and_gamma (interp := interp) (S := S) (pts := [tRnd 31 32]) (Nat.le_refl 64)).2
  · dsimp only [OutputsMatch, ev1_m1]; rw [out1M1Raw_eq]
    refine ⟨out1, rfl, rfl, none, 7#32, 9#32, rfl, ?_⟩
    rw [gamma_of_realTermAt cn.ek, gamma_of_realTermAt cn.ctKem, gamma_of_realTermAt mn.out1,
        hregA, hikA_pub]
    decide +kernel

theorem explains_clean2_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g₀ : Ghost} {ss₀ : List Step} {vis₀ : List VisEntry}
    (hfits : CliSetupMatchesRealPinned setup7003 (interp, W) r)
    (hSpqr : RealSpqrMatch S)
    (hex : Explains interp r S g₀ ss₀ vis₀ [.run ev0, .run ev1_m1]) :
    Explains interp r S (gClean7003 false 64 0) (ssClean2 64) (visClean2 64)
      [.run ev0, .run ev1_m1] := by
  have hsem2 := semPinned2_64_of_realSpqrMatch hSpqr
  obtain ⟨hgc, hkpk⟩ := ghostAndSemMatchSetup_gClean7003_real 64 hfits hex.1
  obtain ⟨_, ha, hb, hopk, _⟩ := fits_extract_7003 hfits
  refine ⟨hgc, ghostWF_clean2 false 64 0, modelRunWF_clean2 ha hb hopk 64 hsem2.1, ?_⟩
  have hnil : MatchesEventsAt interp r S (gClean7003 false 64 0)
      (DY.Libsignal.Composed.Refinement.nextBundleIds (some (none, 7#32, 9#32)) ev1_m1)
      ((m1Clean 64).next ((m0Of false).next (setupTrace r))) [] [] [] :=
    MatchesEventsAt.nil (fun _ h => nomatch h)
  have h1 := matchesEvents_run1 (runMatches_clean1_real hfits hkpk hsem2) hnil
  rw [List.append_nil, ← ev0_nextBundleIds] at h1
  exact matchesEvents_run1 (runMatches_clean0_real hfits hgc hkpk hsem2) h1

/-! ## 3. Call 2 (`ev2_m1`, `bobStart`) Non-Collision -/

theorem bobTrials_clean2_exact {r : ProtocolSetup}
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false)
    (tr : ExecTrace) :
    bobTrials r tr (p1Of false) (xClean 64) (encSig1Pure 64).2 =
      [{ peerIk := stA0Pure.myIk
         myIk := stA0Pure.peerIk
         extra := [o1Pure.keys.rk, o1Pure.keys.ck, o1Pure.keys.pqr,
                   stA0Pure.cks, (stA1Pure 64).cks]
         ownSalts := [key0Pure]
         seed? := some (kdfCk stA0Pure.cks).2 }] := by
  have hp_opk : (p1Of false).preKeyId = none := by decide +kernel
  have hp_idx : preKeySpqrIndex (p1Of false) = 1 := by decide +kernel
  unfold bobTrials DY.Libsignal.Composed.Refinement.ProtocolSetup.ikAPubTerm
    DY.Libsignal.Composed.Refinement.ProtocolSetup.ikBPubTerm
    DY.Libsignal.Composed.Refinement.ProtocolSetup.ikBSecTerm
    DY.Libsignal.Composed.Refinement.ProtocolSetup.spkSecTerm
    DY.Libsignal.Composed.Refinement.ProtocolSetup.pqskSecTerm
  rw [hp_opk, hp_idx,
      setupSecret_eq_r0 ha hb hopk 1, setupSecret_eq_r0 ha hb hopk 2,
      setupSecret_eq_r0 ha hb hopk 4,
      setupPublic_eq_r0 ha hb hopk 0, setupPublic_eq_r0 ha hb hopk 2]
  have hp0 : setupPublic r0 0 = dhPk (tRnd 0 32) :=
    setupPublic_0_bridge r0 (by show "alice" ≠ "bob"; decide)
  have hp2 : setupPublic r0 2 = dhPk (tRnd 5 32) :=
    setupPublic_2_bridge r0 (by show "alice" ≠ "bob"; decide)
  have hsr := Symbolic.Swarm.CREF.TR.setupRandoms_eq r0 (by show "alice" ≠ "bob"; decide)
  have hs1 : setupSecret r0 1 = tRnd 5 32 := by unfold setupSecret; rw [hsr]; rfl
  have hs2 : setupSecret r0 2 = tRnd 10 32 := by unfold setupSecret; rw [hsr]; rfl
  have hs4 : setupSecret r0 4 = tRnd 16 64 := by unfold setupSecret; rw [hsr]; rfl
  dsimp only
  rw [hp0, hp2, hs1, hs2, hs4]
  have hct : (xClean 64).ct = (DY.PQKem.kemEncap (DY.PQKem.kemPk (tRnd 16 64)) (tRnd 23 32)).1 := rfl
  have hss : (DY.Libsignal.PQXDH.errToOption
      (DY.PQKem.kemDecap (tRnd 16 64) (xClean 64).ct)).getD
      (DY.PQKem.kemRejKey (tRnd 16 64) (xClean 64).ct) =
      (DY.PQKem.kemEncap (DY.PQKem.kemPk (tRnd 16 64)) (tRnd 23 32)).2 := by
    rw [hct, Symbolic.Proofs.Tests.Shared.Composed.Runs.kemDecap_kemEncap]; rfl
  rw [hss]
  have hkeys : DY.Libsignal.PQXDH.pqxdhKdf (DY.Libsignal.PQXDH.pqxdhIkm
      (DY.X25519.agree (dhPk (tRnd 0 32)) (tRnd 10 32))
      (DY.X25519.agree (xClean 64).ek (tRnd 5 32))
      (DY.X25519.agree (xClean 64).ek (tRnd 10 32))
      (Option.map (fun x => DY.X25519.agree (xClean 64).ek x) none)
      (DY.PQKem.kemEncap (DY.PQKem.kemPk (tRnd 16 64)) (tRnd 23 32)).2) = o1Pure.keys := by
    dsimp only [xClean, o1Pure, Option.map_none, DY.Libsignal.PQXDH.aliceAgreement]
    rw [Symbolic.Proofs.Tests.Shared.Composed.Runs.agree_comm (tRnd 0 32) (tRnd 10 32),
        Symbolic.Proofs.Tests.Shared.Composed.Runs.agree_comm (tRnd 22 32) (tRnd 5 32),
        Symbolic.Proofs.Tests.Shared.Composed.Runs.agree_comm (tRnd 22 32) (tRnd 10 32)]
  rw [hkeys]
  have hc_eq : (createChain o1Pure.keys.rk (encSig1Pure 64).2.ratchetKey (tRnd 10 32)).2 =
      stA0Pure.cks := by
    show (createChain o1Pure.keys.rk (dhPk (tRnd 24 32)) (tRnd 10 32)).2 =
      (createChain o1Pure.keys.rk (dhPk (tRnd 10 32)) (tRnd 24 32)).2
    rw [Symbolic.Proofs.Tests.Shared.Composed.Runs.createChain_comm]
  rw [hc_eq]
  have hcnt : (encSig1Pure 64).2.counter = 0 := rfl
  have hv_var : ∀ sk : DY.Bytes, ((dhPk sk).view? DY.X25519.Variant.SubF) = none := fun sk =>
    DY.BytesView.view?_pack_eq_none DY.X25519.Variant.SubF
      ({ sk := sk } : DY.DiffieHellman.DhPk.SubF DY.Bytes)
  have hv_lit : ∀ sk : DY.Bytes, ((dhPk sk).view? DY.Literal.Literal.SubF) = none := fun sk =>
    DY.BytesView.view?_pack_eq_none DY.Literal.Literal.SubF
      ({ sk := sk } : DY.DiffieHellman.DhPk.SubF DY.Bytes)
  have hlow_dhPk : ∀ sk : DY.Bytes, DY.X25519.x25519LowOrder (dhPk sk) = false := fun sk => by
    simp only [DY.X25519.x25519LowOrder, DY.X25519.normalizeX25519Key,
      hv_var, DY.Literal.bytesToLiteral, DY.Literal.CanMkLiteral.bytesToLiteral, hv_lit]
  have hpb1 : decide (DY.X25519.leValue
      (List.map BitVec.toNat (List.drop 1 (List.take 33 (p1Of false).baseKey))) < DY.X25519.p25519) = true := by
    decide +kernel
  have hpb2 : DY.X25519.isLowOrderKey
      (List.map BitVec.toNat (List.drop 1 (List.take 33 (p1Of false).baseKey))) = false := by
    decide +kernel
  have hpb3 : DY.X25519.isLowOrderKey
      (List.map BitVec.toNat (p1Of false).inner.senderRatchetKey.bytes.toList) = false := by
    decide +kernel
  have hek_lo : DY.X25519.x25519LowOrder (xClean 64).ek = false := hlow_dhPk (tRnd 22 32)
  have hrk_lo : DY.X25519.x25519LowOrder (encSig1Pure 64).2.ratchetKey = false := hlow_dhPk (tRnd 24 32)
  have hver : decide ((encSig1Pure 64).2.version = messageVersion) = true := rfl
  have hcmk : consumeMessageKey
      { ratchetKey := (encSig1Pure 64).2.ratchetKey, chainKey := stA0Pure.cks, index := 0, rIdx := 2 } 0 =
      some ((kdfCk stA0Pure.cks).2,
        { ratchetKey := (encSig1Pure 64).2.ratchetKey, chainKey := (stA1Pure 64).cks, index := 1, rIdx := 2 }) := rfl
  have hsk : skippedSeeds
      { ratchetKey := (encSig1Pure 64).2.ratchetKey, chainKey := stA0Pure.cks, index := 0, rIdx := 2 } 0 = [] := rfl
  have hspqr_recv : DY.Spqr.spqrRecv (DY.Spqr.spqrInit o1Pure.keys.pqr spqrB2A)
      (encSig1Pure 64).2.pqRatchet 1 =
      some (recvSt (DY.Spqr.spqrInit o1Pure.keys.pqr spqrB2A) (pqMsg1Pure 64), key0Pure) := by
    refine spqrRecv_init_pos o1Pure.keys.pqr (pqMsg1Pure 64) .b2a 1 (by decide) ?_
    have hl0 : ((pqMsg1Pure 64).view? DY.Literal.Literal.SubF) = none :=
      DY.BytesView.view?_pack_eq_none DY.Literal.Literal.SubF _
    simp [DY.Literal.bytesToLiteral, DY.Literal.CanMkLiteral.bytesToLiteral, hl0]
  rw [hpb1, hpb2, hek_lo, hver, hpb3, hrk_lo, hcnt, hcmk, hsk, hspqr_recv]
  rfl

theorem not_bobStartCollides_clean2_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics}
    (hfits : CliSetupMatchesRealPinned setup7003 (interp, W) r)
    (hkpk : S.kemPk (realBytesOf pqskBId) = realBytesOf pqpkId)
    (hsem2 : SemPinned2 S 64) :
    ¬ BobSessionStartCollidesOrImplicitRejectsOn interp r S (gClean7003 false 64 0)
      (runTrace r (ssClean2 64)) (visClean2 64) (honestSaltsOf r (ssClean2 64))
      (p1Of false) (xClean 64) := by
  obtain ⟨_, ha, hb, hopk, _, _, _, _, _, _, _, _, hc, hReal⟩ := fits_extract_7003 hfits
  let g := gClean7003 false 64 0
  let pts := [tRnd 31 32]
  have cn := mkRealCommonNodes (pts := pts) (cl₁ := 64) hc hReal hkpk hsem2
  have mn := mkRealM1Nodes hc hReal cn List.mem_cons_self
  unfold BobSessionStartCollidesOrImplicitRejectsOn; dsimp only
  have hparse : parseTrSignalMsg (xClean 64).msg = some (encSig1Pure 64).2 :=
    parse_encMsg stA0Pure (tRnd 32 64) key0Pure (tRnd 31 32)
  rw [hparse]; dsimp only
  rw [runTrace_ssClean2 ha hb hopk, bobTrials_clean2_exact ha hb hopk (t6Clean 64),
      honestSaltsOf_ssClean2 ha hb hopk]
  rintro (hkm | hmemo | hmac)
  · exact not_kyberMismatchOn_xClean_real (p1Of false) hfits hkm
  · refine not_memoCollisionOn_of_realSafeMemo (pts := pts)
      (plaintextTerms_visClean2 64) ?_ ?_ ?_ ?_ ?_ hmemo
    · intro t ht
      rw [sendTerms_visClean2] at ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact realSafeMemo_of_termAt cn.ek
      · exact realSafeMemo_of_termAt cn.ctKem
      · exact realSafeMemo_of_termAt mn.out1
    · rw [storedStates_t6Clean ha hb hopk]
      intro ls hls
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
      rcases hls with rfl | rfl
      · exact realSafeMemo_stA0 cn
      · exact realSafeMemo_stA1 cn
    · rw [storedSecrets_t6Clean]; exact realSafeMemo_pqSecrets7003 cn
    · intro t ht
      rcases List.mem_singleton.mp ht with rfl
      exact realSafeMemo_plaintext List.mem_cons_self (Or.inl rfl) rfl
    · intro t ht
      simp only [xClean, trialTerms, List.flatMap_cons, List.flatMap_nil,
        List.cons_append, List.nil_append, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | hdec0 | rfl | rfl | rfl | rfl | hdec1
      · exact realSafeMemo_of_termAt cn.ek
      · exact realSafeMemo_of_termAt cn.ctKem
      · exact realSafeMemo_of_termAt mn.out1
      · exact realSafeMemo_of_termAt cn.rkInit
      · exact realSafeMemo_of_termAt cn.ckInit
      · exact realSafeMemo_of_termAt cn.pqrInit
      · exact realSafeMemo_of_termAt cn.stA0Cks
      · exact realSafeMemo_of_termAt cn.stA1Cks
      · exact realSafeMemo_of_termAt cn.zA0Ckey
      · exact realSafeMemo_of_termAt cn.zA0Mkey
      · exact realSafeMemo_of_termAt cn.zA0Iv
      · exact realSafeMemo_of_termAt mn.zMac1
      · rw [symDec_symEnc_mem_eq hdec0]
        exact realSafeMemo_plaintext List.mem_cons_self (Or.inl rfl) rfl
      · exact realSafeMemo_of_termAt cn.a0Ckey
      · exact realSafeMemo_of_termAt cn.a0Mkey
      · exact realSafeMemo_of_termAt cn.a0Iv
      · exact realSafeMemo_of_termAt mn.mac1
      · rw [symDec_symEnc_mem_eq hdec1]
        exact realSafeMemo_plaintext List.mem_cons_self (Or.inl rfl) rfl
  · rcases hmac with
      ⟨ctx, hctx, seed, _, k_own, hk_own, _, _, hne⟩ |
      ⟨ctx, hctx, seed, hseed, _, _, _, ctx₀, hctx₀, seed₀, hseed₀, hseedNe, _⟩
    · rcases List.mem_singleton.mp hctx with rfl
      rcases List.mem_singleton.mp hk_own with rfl
      exact hne key0Pure (List.mem_cons_of_mem _ List.mem_cons_self) rfl
    · rcases List.mem_singleton.mp hctx with rfl
      rcases List.mem_singleton.mp hctx₀ with rfl
      cases hseed.symm.trans hseed₀
      exact hseedNe rfl

theorem not_nextEventCollides_ev2_m1_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hfits : CliSetupMatchesRealPinned setup7003 (interp, W) r)
    (hSpqr : RealSpqrMatch S)
    (hex : Explains interp r S g ss vis [.run ev0, .run ev1_m1]) :
    ¬ NextEventCollides interp r S g ss vis [.run ev0, .run ev1_m1] ev2_m1 := by
  obtain ⟨hwf, _⟩ := fits_extract_7003 hfits
  obtain ⟨_, hkpk⟩ := ghostAndSemMatchSetup_gClean7003_real 64 hfits hex.1
  have hsem2 := semPinned2_64_of_realSpqrMatch hSpqr
  have hbd := bobDone_nil_of_explains_m1_2_real hwf.1 hex
  have hhd : out1M1Bytes.head? = some wirePrekeyTag := by decide +kernel
  obtain ⟨body, hcons⟩ : ∃ body, out1M1Bytes = wirePrekeyTag :: body :=
    ⟨_, eq_cons_tail_of_head? hhd⟩
  have hin : ev2_m1.input = wirePrekeyTag :: body := out1M1Raw_eq.trans hcons
  have hp : parsePreKeyWire (wirePrekeyTag :: body) = some (p1Of false) := by
    rw [← hcons]; exact parse_out1Of false
  have hnrc : ¬ ReadCollisionCli interp r S (gClean7003 false 64 0) (ssClean2 64)
      [.run ev0, .run ev1_m1] := by
    refine not_readCollisionCli_of_no_decrypt_and_kyber
      (fun m hm => by simp [ssClean2, m0Of, m1Clean] at hm; rcases hm with rfl | rfl <;> rfl)
      fun ss₁ ss₂ b a kh reg mh pq sp _ _ _ _ heq _ _ _ => ?_
    have hm : Step.bobStart b a kh reg mh pq sp ∈ ssClean2 64 := by rw [heq]; simp
    simp [ssClean2, m0Of, m1Clean] at hm
  exact not_nextEventCollides_accepted_prekey rfl hin hp
    (by rintro ⟨ek, hek, _⟩; rw [hbd] at hek; cases hek)
    (not_preKeyStartCollidesOrRejects_of_clean
      (explains_clean2_real hfits hSpqr hex)
      hnrc
      (by rw [← hcons]; exact xClean_mem_real hfits hkpk hsem2)
      (not_bobStartCollides_clean2_real hfits hkpk hsem2))

end Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted
