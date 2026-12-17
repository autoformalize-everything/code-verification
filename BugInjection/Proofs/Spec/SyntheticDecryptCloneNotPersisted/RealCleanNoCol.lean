/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.SyntheticDecryptCloneNotPersisted.RealCleanNoCol2
public import BugInjection.Proofs.Spec.SyntheticRecvCommon.Clean3BobStart7003
import BugInjection.Proofs.Spec.SyntheticDecryptCloneNotPersisted.RealSpqr7003
import DY.Bytes.Basic
import DY.Trace.Basic
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic

/-!
# Real-Primitive Clean-Prefix Non-Collision at Step 3 (`RealCleanNoCol.lean`)

Re-exports Step 2 (`RealCleanNoCol2`) and establishes under
`CliSetupMatchesRealPinned setup7003 (interp, W) r` and `RealSpqrMatch S` (`cl₁ = 64`):
1. `explains_clean3_real`: 3-step clean prefix explanation `[ev0, ev1_m1, ev2_m1]`.
2. `not_nextEventCollides_ev3_m1_real`: refutes `NextEventCollides` at `ev3_m1` (`recv` replay)
   using `RealSpqr7003.gamma_computeMac_ownA_ne_mac1`.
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
open DY.Libsignal.PQXDH.Refinement (wirePrekeyTag)
open DY.Libsignal.TripleRatchet
  (TRState TREvent TRSignalMsg messageVersion parseTrSignalMsg
   recvChainFor findRecvChain consumeMessageKey skippedSeeds createChain kdfCk)
open DY.Libsignal.Composed.Refinement
  (ProtocolSetup OpaqueSymbolSemantics Ghost Step VisEntry TrialCtx
   gamma parsePreKeyWire
   randTerm setupTrace runTrace
   rngEntry
   stepView storedSecrets storedStates honestSaltsOf availableStates ownKeys
   plaintextTerms trialTerms whisperTrials storedRatchetKeys
   getMessageSentAt_attackerKnows recvRepresentationsOn
   OutputsMatch RunMatches MatchesEventsAt Explains
   RecvCollisionOn ReselectCollisionOn lastSent)
open DY.Libsignal.Composed.Refinement.Cli
  (ExternContractsHoldCli RealPrimsMatch RealSpqrMatch ReadCollisionCli NextEventCollides)
open Symbolic.Proofs.Tests.Shared.Composed
open Symbolic.Proofs.Tests.Shared.Composed.Runs (aliceSt encSig parse_encMsg)
open Symbolic.Proofs.Tests.CliNonvacuity.Defs (matchesEvents_run1)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeSteps (m0Of m0_next_false)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm (tRnd)
open Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision (not_nextEventCollides_accepted_recv)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval (gamma_randTerm_nz)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.TraceEvents7003
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PrefixPins7003 (SemPinned2 if_pos')
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.TraceState7003 (NoSkippedKeys)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Data hiding
  dagDepth dagSize bytesOf
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Nodes
  (gClean7003 o1Pure stA0Pure key0Pure pqMsg1Pure
   stA1Pure encMsg1Pure encSig1Pure cB'Pure stB1Pure cB'Pure_chainKey_eq)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003States (symDec_symEnc_mem_eq)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.MacLaws7003
  (not_readCollisionCli_of_no_decrypt_and_kyber not_signalMsgAcceptedOnlyViaCollision_of_no_explains)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean2BobStart7003
  (setupTrace_eq_t4 m1Clean ssClean2 t6Clean visClean2 p1Of parse_out1Of eq_cons_tail_of_head?
   getMessageSentAt_le spqrHeaded_computeMac ev0_nextBundleIds
   t5_sent_25_26 lastSent_t5_t6Clean m1Clean_props runTrace_ssClean2)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean3BobStart7003
  (m2Clean ssClean3 t7Clean visClean3 t6Clean_length t6Clean_le_t7Clean
   m2Clean_ok vis_m2Clean runTrace_ssClean3 storedStates_t7Clean storedSecrets_t7Clean
   honestSaltsOf_ssClean3 plaintextTerms_visClean3 sendTerms_visClean3
   noSkippedKeys_t7Clean bobDoneBaseKeys_t6Clean ghostWF_clean3 modelRunWF_clean3)
open Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.RealDag7003
  (realBytesOf RealSafeMemo realSafeMemo_of_termAt gamma_of_realTermAt
   not_memoCollisionOn_of_realSafeMemo realSafeMemo_plaintext
   mkRealCommonNodes RealM1Nodes mkRealM1Nodes
   ghostAndSemMatchSetup_gClean7003_real
   realSafeMemo_pqSecrets7003 realSafeMemo_stA0 realSafeMemo_stA1 realSafeMemo_stB1)
open Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted.RealSpqr7003
  (semPinned2_64_of_realSpqrMatch gamma_computeMac_ownA_ne_mac1)

attribute [local irreducible] Symbolic.BugInjection.hexBytes
attribute [local irreducible] p1Of

/-! ## 1. Clean 3-Step `Explains` under Real Primitives (`cl₁ = 64`) -/

private theorem runMatches_clean2_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics}
    (hfits : CliSetupMatchesRealPinned setup7003 (interp, W) r)
    (hkpk : S.kemPk (realBytesOf pqskBId) = realBytesOf pqpkId)
    (hsem2 : SemPinned2 S 64) :
    RunMatches interp r S (gClean7003 false 64 0)
      ((m1Clean 64).next ((m0Of false).next (setupTrace r))) m2Clean ev2_m1
      (stepView m2Clean (t6Clean 64) true) (some (none, 7#32, 9#32)) := by
  obtain ⟨_, ha, hb, hopk, _, _, _, _, _, _, _, _, hc, hReal⟩ :=
    fits_extract_7003 hfits
  let g := gClean7003 false 64 0
  have cn := mkRealCommonNodes (pts := [tRnd 31 32]) (cl₁ := 64) hc hReal hkpk hsem2
  have htr2 : (m1Clean 64).next ((m0Of false).next (setupTrace r)) = t6Clean 64 := by
    rw [setupTrace_eq_t4 ha hb hopk, m0_next_false, (m1Clean_props 64).2.2.1]
  have hx := xClean_mem_real hfits hkpk hsem2
  rw [runTrace_ssClean2 ha hb hopk] at hx
  have hin2 : ev2_m1.input = out1M1Bytes := out1M1Raw_eq
  let inp2 : VisEntry := ⟨.recv, [o1Pure.ek, o1Pure.ct, encMsg1Pure 64], .preKeyRecv, none⟩
  let drs2 : List VisEntry := [rngEntry (randTerm 38 32)]
  let out2 : VisEntry :=
    ⟨.accept, [tRnd 31 32], .single,
      DY.Libsignal.Composed.Refinement.eventIdx DY.Libsignal.Composed.Refinement.isBobDone
        (t6Clean 64) (t7Clean 64)⟩
  refine ⟨rfl, rfl, trivial, ha.symm,
    by rw [htr2]; exact m2Clean_ok 64, ⟨pt1M1Raw, rfl⟩,
    by rw [htr2, vis_m2Clean 64 (DY.Libsignal.Composed.Refinement.runWrapped ev2_m1), vis_m2Clean 64 true],
    inp2, drs2, [out2], by rw [vis_m2Clean]; rfl, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨rfl, ?_⟩
    rw [hin2]
    refine ⟨hx.2.2.2.1, p1Of false, parse_out1Of false, ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    decide +kernel
  · refine ⟨[realBytesOf dhsBId], fun p hp => by rcases List.mem_singleton.mp hp with rfl; decide,
      by dsimp [ev2_m1]; rw [coins2Raw_eq]; decide +kernel, List.Forall₂.cons ⟨rfl, ?_⟩ List.Forall₂.nil⟩
    dsimp only [rngEntry, List.map]
    exact congrArg (· :: []) (gamma_of_realTermAt cn.dhsB)
  · have hm0_gam : gamma interp S g (tRnd 31 32) = pt1M1Bytes := by
      change gamma interp S g (randTerm 31 32) = pt1M1Bytes
      rw [gamma_randTerm_nz interp S g (by decide)]
      rfl
    dsimp only [OutputsMatch, ev2_m1]; rw [pt1M1Raw_eq]
    exact ⟨out2, rfl, rfl, congrArg (· :: []) hm0_gam⟩
  · rw [htr2, hin2]; exact hx
  · rw [htr2]; dsimp only [DY.Libsignal.Composed.Refinement.PathFaithfulAt, m2Clean]
    intro p _ ⟨ek, hek, _⟩; rw [bobDoneBaseKeys_t6Clean] at hek; cases hek

theorem explains_clean3_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g₀ : Ghost} {ss₀ : List Step} {vis₀ : List VisEntry}
    (hfits : CliSetupMatchesRealPinned setup7003 (interp, W) r)
    (hSpqr : RealSpqrMatch S)
    (hex : Explains interp r S g₀ ss₀ vis₀ [.run ev0, .run ev1_m1, .run ev2_m1]) :
    Explains interp r S (gClean7003 false 64 0) (ssClean3 64) (visClean3 64)
      [.run ev0, .run ev1_m1, .run ev2_m1] := by
  have hsem2 := semPinned2_64_of_realSpqrMatch hSpqr
  obtain ⟨hgc, hkpk⟩ := ghostAndSemMatchSetup_gClean7003_real 64 hfits hex.1
  obtain ⟨_, ha, hb, hopk, _⟩ := fits_extract_7003 hfits
  refine ⟨hgc, ghostWF_clean3 false 64 0, modelRunWF_clean3 ha hb hopk 64 hsem2.1, ?_⟩
  unfold DY.Libsignal.Composed.Refinement.MatchesEvents ssClean3
  have hnb1 : DY.Libsignal.Composed.Refinement.nextBundleIds (some (none, 7#32, 9#32)) ev1_m1 =
      some (none, 7#32, 9#32) := rfl
  have hnil : MatchesEventsAt interp r S (gClean7003 false 64 0)
      (DY.Libsignal.Composed.Refinement.nextBundleIds (some (none, 7#32, 9#32)) ev2_m1)
      (m2Clean.next ((m1Clean 64).next ((m0Of false).next (setupTrace r)))) [] [] [] :=
    MatchesEventsAt.nil (fun _ h => nomatch h)
  have h2 := matchesEvents_run1 (runMatches_clean2_real hfits hkpk hsem2) hnil
  rw [List.append_nil, ← hnb1] at h2
  have h1 := matchesEvents_run1 (runMatches_clean1_real hfits hkpk hsem2) h2
  rw [← ev0_nextBundleIds] at h1
  simpa [visClean3, visClean2, List.append_assoc] using
    matchesEvents_run1 (runMatches_clean0_real hfits hgc hkpk hsem2) h1

/-! ## 2. Call 3 (`ev3_m1`, `recv` Replay) Non-Collision -/

private def checkMsg1M1WhisperReal : Bool :=
  match CryptoGames.LibsignalSession.SignalMessage.tryFrom
      CryptoVerification.LibsignalProtoCodec.protoSignalCodec msg1M1Bytes with
  | .ok m =>
    decide (m.ciphertext = ct1M1Bytes) &&
    decide (m.senderRatchetKey.bytes.toList = realBytesOf pk4Id) &&
    decide (m.pqRatchet = pqMsg1Bytes) &&
    decide (m.counter = 0) &&
    decide (m.messageVersion = 4)
  | .error _ => false

private theorem checkMsg1M1WhisperReal_eq : checkMsg1M1WhisperReal = true := by
  decide +kernel

theorem encMsg1_mem_recvReps_clean3_real {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hkpk : S.kemPk (realBytesOf pqskBId) = realBytesOf pqpkId) (hsem2 : SemPinned2 S 64) :
    encMsg1Pure 64 ∈ recvRepresentationsOn interp S (gClean7003 false 64 0)
      (t7Clean 64) msg1M1Bytes := by
  let g := gClean7003 false 64 0
  have cn := mkRealCommonNodes (pts := [tRnd 31 32]) (cl₁ := 64) hc hReal hkpk hsem2
  have mn := mkRealM1Nodes hc hReal cn List.mem_cons_self
  have h37 : (t6Clean 64).getMessageSentAt 37 = some (encMsg1Pure 64) := by
    have hls := lastSent_t5_t6Clean 64
    unfold lastSent at hls
    rw [t6Clean_length, if_pos' (by rw [HonestSession.t5_length]; omega)] at hls
    exact hls
  have hknow : (encMsg1Pure 64).AttackerKnows (t7Clean 64) :=
    getMessageSentAt_attackerKnows (getMessageSentAt_le (t6Clean_le_t7Clean 64) h37)
  have hparse_pure : parseTrSignalMsg (encMsg1Pure 64) = some (encSig1Pure 64).2 :=
    parse_encMsg stA0Pure (tRnd 32 64) key0Pure (tRnd 31 32)
  refine ⟨hknow, by rw [gamma_of_realTermAt mn.out1]; decide +kernel,
    by rw [hparse_pure]; rfl, ?_⟩
  intro msg hparse
  rw [hparse_pure] at hparse
  injection hparse with hparse; subst hparse
  refine ⟨by rw [gamma_of_realTermAt mn.wire1]; decide +kernel,
    by rw [gamma_of_realTermAt mn.mac1]; decide +kernel,
    spqrHeaded_computeMac _ _ _ _, ?_⟩
  intro m hm
  have hc_w := checkMsg1M1WhisperReal_eq
  unfold checkMsg1M1WhisperReal at hc_w
  rw [hm] at hc_w
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc_w
  obtain ⟨⟨⟨⟨hct, hrk⟩, hpq⟩, hcnt⟩, hver⟩ := hc_w
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [gamma_of_realTermAt mn.ct1, hct]; decide +kernel
  · dsimp only [encSig1Pure, encSig, stA0Pure, aliceSt]
    rw [gamma_of_realTermAt cn.pk4, hrk]
  · dsimp only [encSig1Pure, encSig]; change gamma interp S g (pqMsg1Pure 64) = _
    rw [gamma_of_realTermAt cn.pqMsg1, hpq]; decide +kernel
  · rw [hcnt]; rfl
  · rw [hver]; rfl

private theorem storedRatchetKeys_of_noSkippedKeys_real {r : ProtocolSetup} {tr : ExecTrace}
    (hno : NoSkippedKeys tr) (msg : TRSignalMsg) :
    storedRatchetKeys r tr msg =
      (availableStates r tr).flatMap fun st => st.toDRState.recv.map (·.ratchetKey) := by
  unfold storedRatchetKeys
  refine List.append_right_eq_self.mpr (List.filterMap_eq_nil_iff.mpr fun i _ => ?_)
  rcases he : tr.getEventAt TREvent i with _ | e
  · rfl
  · cases e with
    | SkippedKeyStored s pk n seed rIdx child => exact absurd he (hno i s pk n seed rIdx child)
    | _ => rfl

private theorem not_reselectCollisionOn_clean3_m1_real {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false)
    (hkpk : S.kemPk (realBytesOf pqskBId) = realBytesOf pqpkId) (hsem2 : SemPinned2 S 64) :
    ¬ ReselectCollisionOn interp r S (gClean7003 false 64 0)
      (t7Clean 64) (visClean3 64) [DY.Spqr.zeroKey, key0Pure] (encMsg1Pure 64) := by
  have cn := mkRealCommonNodes (pts := [tRnd 31 32]) (cl₁ := 64) hc hReal hkpk hsem2
  have hparse_pure : parseTrSignalMsg (encMsg1Pure 64) = some (encSig1Pure 64).2 :=
    parse_encMsg stA0Pure (tRnd 32 64) key0Pure (tRnd 31 32)
  rintro ⟨msg, hparse, rk, hrk, hgamEq, hrkNe, _⟩
  rw [hparse_pure] at hparse; injection hparse with hparse; subst hparse
  rw [storedRatchetKeys_of_noSkippedKeys_real (noSkippedKeys_t7Clean 64)] at hrk
  have hav : availableStates r (t7Clean 64) = [stA0Pure, stA1Pure 64, stB1Pure 64] := by
    unfold availableStates; rw [storedStates_t7Clean ha hb hopk]; rfl
  rw [hav] at hrk
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_eq, List.cons_append,
    List.nil_append, List.append_nil, List.map,
    stA0Pure, stA1Pure, stB1Pure, cB'Pure, Symbolic.Proofs.Tests.Shared.Composed.Runs.encSt,
    Symbolic.Proofs.Tests.Shared.Composed.Runs.ratchetState,
    Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Nodes.cBPure, aliceSt, o1Pure,
    TRState.toDRState, List.mem_cons, List.not_mem_nil, or_false] at hrk
  have hmrk : (encSig1Pure 64).2.ratchetKey = dhPk (tRnd 24 32) := rfl
  rw [hmrk] at hgamEq hrkNe
  rcases hrk with rfl | rfl | rfl
  · rw [gamma_of_realTermAt cn.pk2, gamma_of_realTermAt cn.pk4] at hgamEq
    exact absurd hgamEq (by decide)
  · rw [gamma_of_realTermAt cn.pk2, gamma_of_realTermAt cn.pk4] at hgamEq
    exact absurd hgamEq (by decide)
  · exact hrkNe rfl

private theorem x25519LowOrder_dhPk_real (sk : DY.Bytes) :
    DY.Libsignal.TripleRatchet.x25519LowOrder (dhPk sk) = false := by
  have hv1 : ((dhPk sk).view? DY.X25519.Variant.SubF) = none :=
    DY.BytesView.view?_pack_eq_none DY.X25519.Variant.SubF
      ({ sk := sk } : DY.DiffieHellman.DhPk.SubF DY.Bytes)
  have hv2 : ((dhPk sk).view? DY.Literal.Literal.SubF) = none :=
    DY.BytesView.view?_pack_eq_none DY.Literal.Literal.SubF
      ({ sk := sk } : DY.DiffieHellman.DhPk.SubF DY.Bytes)
  simp only [DY.Libsignal.TripleRatchet.x25519LowOrder, DY.X25519.normalizeX25519Key, hv1,
    DY.Literal.bytesToLiteral, DY.Literal.CanMkLiteral.bytesToLiteral, hv2]

private theorem whisperTrials_of_noSkippedKeys_real {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {msg : TRSignalMsg}
    (hno : NoSkippedKeys tr) (hver : msg.version = messageVersion) :
    whisperTrials interp r S g tr msg =
      (availableStates r tr).flatMap fun st =>
        let own := ownKeys r tr st msg
        let chains :=
          (st.toDRState.recv.filter fun c =>
            decide (gamma interp S g c.ratchetKey = gamma interp S g msg.ratchetKey)) ++
          match recvChainFor st.toDRState msg.ratchetKey with
          | some (c, true) => [c]
          | _ => []
        chains.map fun c =>
          match consumeMessageKey c msg.counter with
          | none =>
            { peerIk := st.peerIk, myIk := st.myIk, extra := [c.chainKey],
              ownSalts := [], seed? := none }
          | some (seed, c') =>
            { peerIk := st.peerIk, myIk := st.myIk,
              extra := [c.chainKey, c'.chainKey] ++ skippedSeeds c msg.counter,
              ownSalts := own, seed? := some seed } := by
  unfold whisperTrials
  rw [if_pos' hver]
  dsimp only
  congr 1; funext st
  refine (List.append_right_eq_self.mpr (List.filterMap_eq_nil_iff.mpr fun i _ => ?_)).trans ?_
  · rcases he : tr.getEventAt TREvent i with _ | e
    · rfl
    · cases e with
      | SkippedKeyStored s pk n seed rIdx child => exact absurd he (hno i s pk n seed rIdx child)
      | _ => rfl
  · congr 2
    unfold recvChainFor DY.Libsignal.TripleRatchet.recvHalfStep
    cases findRecvChain st.recv msg.ratchetKey <;>
      cases DY.Libsignal.TripleRatchet.x25519LowOrder msg.ratchetKey <;> rfl

private theorem consumeMessageKey_0_0_real (rk ck : DY.Bytes) (rIdx : Nat) :
    consumeMessageKey { ratchetKey := rk, chainKey := ck, index := 0, rIdx := rIdx } 0 =
      some ((kdfCk ck).2, { ratchetKey := rk, chainKey := (kdfCk ck).1, index := 1, rIdx := rIdx }) := rfl

private theorem consumeMessageKey_1_0_real (rk ck : DY.Bytes) (rIdx : Nat) :
    consumeMessageKey { ratchetKey := rk, chainKey := ck, index := 1, rIdx := rIdx } 0 = none := rfl

private theorem skippedSeeds_0_0_real (rk ck : DY.Bytes) (rIdx : Nat) :
    skippedSeeds { ratchetKey := rk, chainKey := ck, index := 0, rIdx := rIdx } 0 = [] := rfl

theorem whisperTrials_clean3_m1_real {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false)
    (hkpk : S.kemPk (realBytesOf pqskBId) = realBytesOf pqpkId) (hsem2 : SemPinned2 S 64) :
    let ckAA0 := (createChain stA0Pure.rk (dhPk (tRnd 24 32)) (tRnd 24 32)).2
    let ownA :=
      [ ({ st := stA0Pure.spqr, msg := pqMsg1Pure 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack,
        ({ st := (stA1Pure 64).spqr, msg := pqMsg1Pure 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack ]
    whisperTrials interp r S (gClean7003 false 64 0) (t7Clean 64) (encSig1Pure 64).2 =
      [ { peerIk := stA0Pure.peerIk, myIk := stA0Pure.myIk,
          extra := [ckAA0, (kdfCk ckAA0).1], ownSalts := ownA, seed? := some (kdfCk ckAA0).2 },
        { peerIk := stA0Pure.peerIk, myIk := stA0Pure.myIk,
          extra := [ckAA0, (kdfCk ckAA0).1], ownSalts := ownA, seed? := some (kdfCk ckAA0).2 },
        { peerIk := (stB1Pure 64).peerIk, myIk := (stB1Pure 64).myIk,
          extra := [(cB'Pure 64).chainKey], ownSalts := [], seed? := none } ] := by
  let g := gClean7003 false 64 0
  have cn := mkRealCommonNodes (pts := [tRnd 31 32]) (cl₁ := 64) hc hReal hkpk hsem2
  rw [whisperTrials_of_noSkippedKeys_real (noSkippedKeys_t7Clean 64) rfl]
  have hav : availableStates r (t7Clean 64) = [stA0Pure, stA1Pure 64, stB1Pure 64] := by
    unfold availableStates; rw [storedStates_t7Clean ha hb hopk]; rfl
  have hown0 : ownKeys r (t7Clean 64) stA0Pure (encSig1Pure 64).2 =
      [ ({ st := stA0Pure.spqr, msg := pqMsg1Pure 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack,
        ({ st := (stA1Pure 64).spqr, msg := pqMsg1Pure 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack ] := by
    unfold ownKeys; rw [hav]; rfl
  have hown1 : ownKeys r (t7Clean 64) (stA1Pure 64) (encSig1Pure 64).2 =
      [ ({ st := stA0Pure.spqr, msg := pqMsg1Pure 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack,
        ({ st := (stA1Pure 64).spqr, msg := pqMsg1Pure 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack ] := by
    unfold ownKeys; rw [hav]; rfl
  rw [hav]
  have hmrk : (encSig1Pure 64).2.ratchetKey = dhPk (tRnd 24 32) := rfl
  have hmcnt : (encSig1Pure 64).2.counter = 0 := rfl
  have hgam_ne : gamma interp S g (dhPk (tRnd 10 32)) ≠ gamma interp S g (dhPk (tRnd 24 32)) := by
    rw [gamma_of_realTermAt cn.pk2, gamma_of_realTermAt cn.pk4]; decide
  have hpk_ne : dhPk (tRnd 10 32) ≠ dhPk (tRnd 24 32) := fun h => hgam_ne (congrArg _ h)
  have hdec_ne : decide (gamma interp S g (dhPk (tRnd 10 32)) =
      gamma interp S g (dhPk (tRnd 24 32))) = false := decide_eq_false hgam_ne
  have hbeq_ne : (dhPk (tRnd 10 32) == dhPk (tRnd 24 32)) = false := beq_eq_false_iff_ne.mpr hpk_ne
  have hdec_eq : decide (gamma interp S g (dhPk (tRnd 24 32)) =
      gamma interp S g (dhPk (tRnd 24 32))) = true := decide_eq_true rfl
  have hbeq_eq : (dhPk (tRnd 24 32) == dhPk (tRnd 24 32)) = true := beq_self_eq_true _
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  rw [hown0, hown1, hmrk, hmcnt]
  dsimp only [recvChainFor, findRecvChain, List.find?, List.filter,
    stA0Pure, stA1Pure, stB1Pure, cB'Pure, Symbolic.Proofs.Tests.Shared.Composed.Runs.encSt,
    Symbolic.Proofs.Tests.Shared.Composed.Runs.ratchetState,
    Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Nodes.cBPure, aliceSt, o1Pure]
  rw [hdec_ne, hbeq_ne, hdec_eq, hbeq_eq, x25519LowOrder_dhPk_real]
  simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append, List.append_nil, List.cons_append,
    List.map, consumeMessageKey_0_0_real, consumeMessageKey_1_0_real, skippedSeeds_0_0_real]

theorem realSafeMemo_trialAA {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics}
    (mn : RealM1Nodes interp S [tRnd 31 32] 64) (own : List DY.Bytes) :
    let ckAA0 := (createChain stA0Pure.rk (dhPk (tRnd 24 32)) (tRnd 24 32)).2
    ∀ t ∈ trialTerms [DY.Spqr.zeroKey, key0Pure] (encSig1Pure 64).2
      { peerIk := stA0Pure.peerIk, myIk := stA0Pure.myIk,
        extra := [ckAA0, (kdfCk ckAA0).1], ownSalts := own, seed? := some (kdfCk ckAA0).2 },
      RealSafeMemo interp S (gClean7003 false 64 0) [tRnd 31 32] t := by
  intro ckAA0 t ht
  have hpt : RealSafeMemo interp S (gClean7003 false 64 0) [tRnd 31 32] (tRnd 31 32) :=
    realSafeMemo_plaintext List.mem_cons_self (Or.inl rfl) rfl
  simp only [trialTerms, List.flatMap_cons, List.flatMap_nil, List.cons_append, List.nil_append,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | hdec0 | rfl | rfl | rfl | rfl | hdec1
  · exact realSafeMemo_of_termAt mn.ckAA0
  · exact realSafeMemo_of_termAt mn.ckAA1
  · exact realSafeMemo_of_termAt mn.zAACkey
  · exact realSafeMemo_of_termAt mn.zAAMkey
  · exact realSafeMemo_of_termAt mn.zAAIv
  · exact realSafeMemo_of_termAt mn.zAAMac
  · rw [symDec_symEnc_mem_eq hdec0]; exact hpt
  · exact realSafeMemo_of_termAt mn.p1AACkey
  · exact realSafeMemo_of_termAt mn.p1AAMkey
  · exact realSafeMemo_of_termAt mn.p1AAIv
  · exact realSafeMemo_of_termAt mn.p1AAMac
  · rw [symDec_symEnc_mem_eq hdec1]; exact hpt

theorem not_recvCollisionOn_clean3_m1_real {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrMatch S)
    (ha : r.alice = "alice") (hb : r.bob = "bob") (hopk : r.withOpk = false)
    (hkpk : S.kemPk (realBytesOf pqskBId) = realBytesOf pqpkId) (hsem2 : SemPinned2 S 64) :
    ¬ RecvCollisionOn interp r S (gClean7003 false 64 0)
      (t7Clean 64) (visClean3 64) [DY.Spqr.zeroKey, key0Pure] (encMsg1Pure 64) := by
  let g := gClean7003 false 64 0
  let pts := [tRnd 31 32]
  have cn := mkRealCommonNodes (pts := pts) (cl₁ := 64) hc hReal hkpk hsem2
  have mn := mkRealM1Nodes hc hReal cn List.mem_cons_self
  unfold RecvCollisionOn; dsimp only
  have hparse : parseTrSignalMsg (encMsg1Pure 64) = some (encSig1Pure 64).2 :=
    parse_encMsg _ _ _ _
  rw [hparse]; dsimp only
  rw [whisperTrials_clean3_m1_real hc hReal ha hb hopk hkpk hsem2]
  rintro (hmemo | hmac)
  · refine not_memoCollisionOn_of_realSafeMemo (pts := pts)
      (plaintextTerms_visClean3 64) ?_ ?_ ?_ ?_ ?_ hmemo
    · intro t ht; rw [sendTerms_visClean3] at ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl
      · exact realSafeMemo_of_termAt cn.ek
      · exact realSafeMemo_of_termAt cn.ctKem
      · exact realSafeMemo_of_termAt mn.out1
    · rw [storedStates_t7Clean ha hb hopk]
      intro ls hls; simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
      rcases hls with rfl | rfl | rfl
      · exact realSafeMemo_stA0 cn
      · exact realSafeMemo_stA1 cn
      · exact realSafeMemo_stB1 cn
    · rw [storedSecrets_t7Clean]; exact realSafeMemo_pqSecrets7003 cn
    · intro t ht; rcases List.mem_singleton.mp ht with rfl
      exact realSafeMemo_plaintext List.mem_cons_self (Or.inl rfl) rfl
    · intro t ht
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.mem_cons, List.mem_append] at ht
      rcases ht with rfl | ht0 | ht1 | htB
      · exact realSafeMemo_of_termAt mn.out1
      · exact realSafeMemo_trialAA mn _ t ht0
      · exact realSafeMemo_trialAA mn _ t ht1
      · simp only [trialTerms, List.append_nil, List.mem_singleton] at htB
        rw [htB, cB'Pure_chainKey_eq]; exact realSafeMemo_of_termAt cn.stA1Cks
  · rcases hmac with
      ⟨ctx, hctx, seed, hseed, k_own, hk_own, hmacEq, _, _⟩ |
      ⟨ctx, hctx, seed, hseed, _, _, _, ctx₀, hctx₀, seed₀, hseed₀, hseedNe, _⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hctx
      rcases hctx with rfl | rfl | rfl
      · injection hseed with hseed; subst hseed
        exact gamma_computeMac_ownA_ne_mac1 hc hReal hSpqr hkpk hsem2 cn mn hk_own hmacEq
      · injection hseed with hseed; subst hseed
        exact gamma_computeMac_ownA_ne_mac1 hc hReal hSpqr hkpk hsem2 cn mn hk_own hmacEq
      · cases hseed
    · have hseed_pin : ∀ {c : TrialCtx} {s : DY.Bytes},
          c ∈ [ { peerIk := stA0Pure.peerIk, myIk := stA0Pure.myIk,
                  extra := [(createChain stA0Pure.rk (dhPk (tRnd 24 32)) (tRnd 24 32)).2,
                            (kdfCk (createChain stA0Pure.rk (dhPk (tRnd 24 32)) (tRnd 24 32)).2).1],
                  ownSalts := [({ st := stA0Pure.spqr, msg := pqMsg1Pure 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack,
                               ({ st := (stA1Pure 64).spqr, msg := pqMsg1Pure 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack],
                  seed? := some (kdfCk (createChain stA0Pure.rk (dhPk (tRnd 24 32)) (tRnd 24 32)).2).2 },
                { peerIk := stA0Pure.peerIk, myIk := stA0Pure.myIk,
                  extra := [(createChain stA0Pure.rk (dhPk (tRnd 24 32)) (tRnd 24 32)).2,
                            (kdfCk (createChain stA0Pure.rk (dhPk (tRnd 24 32)) (tRnd 24 32)).2).1],
                  ownSalts := [({ st := stA0Pure.spqr, msg := pqMsg1Pure 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack,
                               ({ st := (stA1Pure 64).spqr, msg := pqMsg1Pure 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack],
                  seed? := some (kdfCk (createChain stA0Pure.rk (dhPk (tRnd 24 32)) (tRnd 24 32)).2).2 },
                { peerIk := (stB1Pure 64).peerIk, myIk := (stB1Pure 64).myIk,
                  extra := [(cB'Pure 64).chainKey], ownSalts := [], seed? := none } ] →
          c.seed? = some s →
          s = (kdfCk (createChain stA0Pure.rk (dhPk (tRnd 24 32)) (tRnd 24 32)).2).2 := by
        intro c s hmem hs
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
        rcases hmem with rfl | rfl | rfl
        · exact Option.some.inj hs.symm
        · exact Option.some.inj hs.symm
        · cases hs
      have hs1 := hseed_pin hctx hseed
      have hs0 := hseed_pin hctx₀ hseed₀
      rw [hs1, hs0] at hseedNe
      exact hseedNe rfl

theorem not_nextEventCollides_ev3_m1_real {interp : ExternInterpretation}
    {W : CryptoVerification.SignalSession.CliHooks} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hfits : CliSetupMatchesRealPinned setup7003 (interp, W) r)
    (hSpqr : RealSpqrMatch S)
    (hex : Explains interp r S g ss vis [.run ev0, .run ev1_m1, .run ev2_m1]) :
    ¬ NextEventCollides interp r S g ss vis [.run ev0, .run ev1_m1, .run ev2_m1] ev3_m1 := by
  obtain ⟨_, ha, hb, hopk, _, _, _, _, _, _, _, _, hc, hReal⟩ := fits_extract_7003 hfits
  obtain ⟨_, hkpk⟩ := ghostAndSemMatchSetup_gClean7003_real 64 hfits hex.1
  have hsem2 := semPinned2_64_of_realSpqrMatch hSpqr
  have hkb := knownBaseKeyOn_of_explains_m1_3_real ha hb hopk hex
  have hhd : out1M1Bytes.head? = some wirePrekeyTag := by decide +kernel
  obtain ⟨body, hcons⟩ : ∃ body, out1M1Bytes = wirePrekeyTag :: body :=
    ⟨_, eq_cons_tail_of_head? hhd⟩
  have hin : ev3_m1.input = wirePrekeyTag :: body := out1M1Raw_eq.trans hcons
  have hnrc3 : ¬ ReadCollisionCli interp r S (gClean7003 false 64 0) (ssClean3 64)
      [.run ev0, .run ev1_m1, .run ev2_m1] := by
    refine not_readCollisionCli_of_no_decrypt_and_kyber
      (fun m hm => by simp [ssClean3, m0Of, m1Clean, m2Clean] at hm; rcases hm with rfl | rfl | rfl <;> rfl)
      fun ss₁ ss₂ b a kh reg mh pq sp p ek ct msg heq hek hct hmsg => ?_
    have hsplit : ss₁ = [m0Of false, m1Clean 64] ∧ mh = HonestSession.mh1 := by
      rcases ss₁ with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, rest⟩⟩⟩
      · injection heq with h0 _; unfold m0Of at h0; cases h0
      · simp only [ssClean3, List.cons_append, List.nil_append, List.cons.injEq] at heq
        have h1 := heq.2.1; unfold m1Clean at h1; cases h1
      · simp only [ssClean3, List.cons_append, List.nil_append, List.cons.injEq] at heq
        have h2 := heq.2.2.1
        dsimp only [m2Clean] at h2
        injection h2 with _ _ _ _ hmh _ _
        exact ⟨by rw [heq.1, heq.2.1], hmh.symm⟩
      · have hlen := congrArg List.length heq
        simp [ssClean3] at hlen
    rcases hsplit with ⟨rfl, rfl⟩
    change (runTrace r (ssClean2 64)).getMessageSentAt 25 = some ek at hek
    change (runTrace r (ssClean2 64)).getMessageSentAt 26 = some ct at hct
    change (runTrace r (ssClean2 64)).getMessageSentAt 37 = some msg at hmsg
    rw [runTrace_ssClean2 ha hb hopk] at hek hct hmsg
    have hle56 : HonestSession.t5 ≤ t6Clean 64 := (m1Clean_props 64).2.2.2.2.1
    have hek0 := getMessageSentAt_le hle56 t5_sent_25_26.1
    have hct0 := getMessageSentAt_le hle56 t5_sent_25_26.2
    have hmsg0 : (t6Clean 64).getMessageSentAt 37 = some (encMsg1Pure 64) := by
      have hls := lastSent_t5_t6Clean 64
      unfold lastSent at hls
      rw [t6Clean_length, if_pos' (by rw [HonestSession.t5_length]; omega)] at hls
      exact hls
    cases hek.symm.trans hek0
    cases hct.symm.trans hct0
    cases hmsg.symm.trans hmsg0
    exact not_kyberMismatchOn_xClean_real p hfits
  refine not_nextEventCollides_accepted_recv rfl hin
    (fun htag => absurd htag (by decide)) (fun p hp => ⟨fun _ => ?_, fun hnkb => ?_⟩)
  · have hp0 : parsePreKeyWire (wirePrekeyTag :: body) = some (p1Of false) := by
      rw [← hcons]; exact parse_out1Of false
    cases hp.symm.trans hp0
    rw [p1_false_message_eq]
    exact not_signalMsgAcceptedOnlyViaCollision_of_no_explains
      (explains_clean3_real hfits hSpqr hex)
      hnrc3
      (by rw [runTrace_ssClean3 ha hb hopk]
          exact encMsg1_mem_recvReps_clean3_real hc hReal hkpk hsem2)
      (fun _ _ _ => not_explains_m1_real ha hb hopk)
      (by rw [runTrace_ssClean3 ha hb hopk, honestSaltsOf_ssClean3 ha hb hopk]
          exact not_recvCollisionOn_clean3_m1_real hc hReal hSpqr ha hb hopk hkpk hsem2)
      (by rw [runTrace_ssClean3 ha hb hopk, honestSaltsOf_ssClean3 ha hb hopk]
          exact not_reselectCollisionOn_clean3_m1_real hc hReal ha hb hopk hkpk hsem2)
  · exact absurd (hkb p (by rwa [out1M1Raw_eq, hcons])) hnkb

end Symbolic.BugInjection.Proofs.SyntheticDecryptCloneNotPersisted
