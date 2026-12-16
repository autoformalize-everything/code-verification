/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.RealPrimsImplHalf -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.Defs -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.RealHelpers -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.RealEval -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticSignalMsgCanonicalMac.RealEvalSpqr -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticRecvCommon.Clean2BobStart7003 -- proof-setup: allow-public-import
import DY.Bytes.Basic
import DY.Trace.Monad
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Actions.ProtocolEvent
import Symbolic.Proofs.Swarm.CREF.Sem
import Symbolic.Proofs.Tests.CliNonvacuity.Defs
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeSteps
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse
import Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue
import Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision
import BugInjection.Proofs.Spec.CliExec.CompHooks0RealKeccak
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
import BugInjection.Proofs.Spec.RealPrims.SpqrEval
import BugInjection.Proofs.Spec.SyntheticRecvCommon.Dag7003Nodes
import BugInjection.Proofs.Spec.SyntheticRecvCommon.Gamma7003
import BugInjection.Proofs.Spec.SyntheticRecvCommon.MacLaws7003
import BugInjection.Proofs.Spec.SyntheticRecvCommon.PrefixPins7003
import BugInjection.Proofs.Spec.SyntheticRecvCommon.PrefixPins7003B
import BugInjection.Proofs.Spec.SyntheticRecvCommon.TraceState7003

/-!
# Call-2 (`bob recv` PreKey) Real-Primitive Non-Collision (`RealClean2.lean`)
-/

namespace Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealClean2

open CryptoProofLib.Refinement (ExternInterpretation)
open DY (ExecTrace Traceful)
open scoped DY.Libsignal.Composed
open DY.DiffieHellman (dhPk)
open DY.Libsignal (HwBytes)
open DY.Libsignal.PQXDH (PQXDHState agree encodeEC encodeKEM pqxdhIkm pqxdhKdf)
open DY.Libsignal.PQXDH.Refinement (parsePreKeyWire wirePrekeyTag)
open DY.Libsignal.Refinement (canonicalVariation)
open DY.Libsignal.TripleRatchet (
  TRState computeMac createChain hmac kdfCk lit litByte parseTrSignalMsg spqrA2B spqrB2A
  trHonestWireMsg trMsgKeys zeroSalt
)
open DY.Libsignal.Composed.Refinement (
  BobSessionStartCollidesOrImplicitRejectsOn Explains Ghost GhostAndSemMatchSetup MatchesEventsAt
  OpaqueSymbolSemantics OutputsMatch ProtocolSetup RunMatches Step VisEntry bobDoneBaseKeys ecKey
  eventIdx gamma gamma' getMessageSentAt_attackerKnows honestSaltsOf isAliceDone kyberCoinEntries
  lastSent newRandoms node ofByteArray opaqueNode plaintextTerms pubBytes randTerm received
  rngEntry runSteps runTrace runWrapped secretBytes setupPublic setupRandomsAt setupTrace
  spqrKeyBytes spqrKeyNode stepView storedSecrets storedStates trWireBytes trialTerms
)
open DY.Libsignal.Composed.Refinement.Cli (
  ExternContractsHoldCli NextEventCollides RealPrimsMatch RealSpqrMatch
)
open Symbolic.BugInjection (cliCompShape fillFresh)
open Symbolic.BugInjection.Synthetic.Witnesses.SignalMsgCanonicalMacCli (setup)
open Symbolic.Swarm.CREF (
  b1_EvE b1_NetE b1_RndE b1_StE b1_setupPublic_5 b1_setupPublic_6 b1_setupPublic_7
  b1_setupRandomsAt_eq b1_setupTr1 b1_setupTr2 b1_setupTr3 b1_setupTr4
)
open Symbolic.Swarm.CREF.TR (setupRandoms_eq)
open Symbolic.Proofs.Tests.Shared.Composed
open Symbolic.Proofs.Tests.Shared.Composed.Runs (aliceTr encSig parse_encMsg)
open Symbolic.Proofs.Tests.CliNonvacuity.Defs (matchesEvents_run1)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeSteps (
  m0Of m0_next_false m0_ok_false setupTrace_false_eq visEncStep visStep vis_m0_false
)
open Symbolic.Proofs.Tests.CliNonvacuity.Table.MkTerm (tRnd)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag (recvTailTerm stateAnchorPair trStateProxyRoots)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse (
  concatPrefixes_cons concatPrefixes_nil getMessageSentAt_eq_at? serialize_local_pqxdh_eq_bridge
  setupPublic_0_bridge setupPublic_2_bridge slowNat_serialize_succ slowNat_serialize_zero
  slowString_serialize_eq
)
open Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsTrue (
  bool_serialize_singleton_head uint32_serialize_singleton_head
)
open Symbolic.Proofs.Tests.CliNonvacuity.RecvNoCollision (
  not_nextEventCollides_accepted_prekey not_preKeyStartCollidesOrRejects_of_clean
)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8_eq)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval (
  aesCbcEncryptFast gamma'_concat gamma'_dhPk_real gamma'_dh_pack_real gamma'_kdfExtract_real
  gamma'_kemEncap_fst_real gamma'_kemEncap_snd_real gamma'_kemPk gamma'_literalToBytes
  gamma'_randTerm_nz gamma'_randTerm_zero gamma'_sign gamma'_symEnc_real gamma'_trWireMsg
  gamma'_trunc8 gamma_agree_dhPk_real gamma_concat gamma_dhPk_real gamma_hmac_real
  gamma_randTerm_nz gamma_symEnc_real gamma_trunc8 hkdfBlock1Fast hkdfBlock2Fast hkdfBlock3Fast
  hmacSha256Fast interp_x25519Dh_real interp_x25519Pub_real x25519DhBytesFast x25519PubBytesFast
  x25519PubBytesFast_length
)
open Symbolic.BugInjection.Proofs.RealPrims.KyberEval (defaultKyberFuel kyber1024EncapsBounded)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval (
  RealSpqrSemantics gamma'_spqrChainKey_real gamma'_spqrInit_real gamma'_spqrRecvState_real
  gamma'_spqrSendKey_real gamma'_spqrSendMsg_real gamma'_spqrSendState_real spqrChainKeyFast
  spqrInitFast spqrRecvFuelOk spqrRecvStateFast spqrSendFuelOk spqrSendKeyFast spqrSendMsgFast
  spqrSendStateFast
)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.CompI7003 (compPubOfIdx)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Data (
  bytesOf dhsAId ikAId ikBId pqskBId r22Id r23Id spkBId
)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Dag7003Nodes (
  encMsg1Pure encSig1Pure gClean7003 isAliceWire_tTrW_dhPk_rnd key0Pure o1Pure pqMsg1Pure stA0Pure
  stA1Pure
)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Gamma7003 (
  runSteps_invisible_at?_pqxdhState runSteps_invisible_bobDoneBaseKeys
  runSteps_invisible_getEventAt_pqxdh
)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PrefixPins7003 (
  at?_append_other_eq at?_append_same_eq at?_nil_eq bind_some_inv getKey_some_inv
  getMessageSentAt_of_at?_net guard_some_inv if_pos' isSome_iff_exists length_append_eq
  lookupIdentity_some_inv matchesEventsAt_run_exit0_inv messageEncrypt_pin_aux
  receiveMessage_some_inv setupTr4_bobDone_nil setupTr4_pqxdhEvent_eq setupTr4_pqxdhState_eq
  stepsWF_append
)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.PrefixPins7003B (
  aliceTr_bobDone_eq encTrCl_bobDone_eq
)
open Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean2BobStart7003 (
  bobTrials_clean2_exists eq_cons_tail_of_head? ev0_nextBundleIds exposures_t4_t5
  exposures_t5_t6Clean forall₂_append getMessageSentAt_le ghostWF_clean2 honestSaltsOf_ssClean2
  lastSent_t5_t6Clean m1Clean m1Clean_props modelRunWF_clean2 newRandoms_t4_t5
  newRandoms_t5_t6Clean p1Of parse_out1Of plaintextTerms_visClean2 r0 runTrace_ssClean2
  sendTerms_visClean2 setupPublic_eq_r0 setupSecret_eq_r0 setupTrace_eq_t4 spqrHeaded_computeMac
  ssClean2 storedSecrets_t6Clean storedStates_t6Clean t5_sent_25_26 t6Clean visClean2 vis_m1Clean
  xClean
)
open Symbolic.BugInjection.Proofs.Common443.CliEventBridge (runMatches_filter_send_send)
open Symbolic.Proofs.Swarm.UA.XlateSteps (stepIn_next stepIn_ok)
open Symbolic.BugInjection.Proofs.Common.RealPrimsImplHalf (CliSetupMatchesRealPinned)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.Defs (
  addr1Bytes bun0Bytes bun0Raw_eq checkPreKey7003_m2 ck0Bytes cksA0Bytes cksA1Bytes coins0Bytes
  coins0Raw_eq coins1Bytes coins1Raw_eq ct1M2Bytes dhsA0Bytes ek0Bytes encKey1Bytes ent0Bytes ev0
  ev1_m2 ev2_m2 iv1Bytes kyberCt0Bytes kyberSs0Bytes mac1M2Bytes macKey1Bytes msg1M2Bytes out0Raw
  out0Raw_eq out1M2Bytes out1M2Raw out1M2Raw_eq peerAddrBob pqrBytes pqMsg1Bytes pt1M2Bytes
  pt1M2Raw pt1M2Raw_eq rk0Bytes rk1Bytes salt1Bytes seedA0Bytes wire1M2Bytes
)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealHelpers (
  CandEntry EntryCovered ListCovers assumedInjective_concat assumedInjective_lit
  assumedInjective_trWireMsg listCovers_append listCovers_cons listCovers_nil
  noCandCollisionHsBool not_kyberMismatchOn_of_kemEncap_bounded not_memoCollisionOn_of_candHsBool
)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEval (
  bun0_props coins_slice_props dh13Bytes dh20Bytes dh23Bytes dh24Bytes infoMessageKeysBytes
  ivBlock1Bytes kyber_decaps_7003 kyber_encaps_7003 kyber_lengths_7003 leBytes_eq_leBytesFast
  natBytes_eq_leBytesFast ofByteArray_info_labels pqxdh_kdf_facts_real ratchet_a_facts_real
  x25519_dh_comm_facts x25519_pub_facts
)
open Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealEvalSpqr (
  spqrStA0Bytes spqrStA1Bytes spqr_call1_facts spqr_init_facts
)

public section
set_option autoImplicit false
set_option maxRecDepth 200000

attribute [local irreducible] Symbolic.BugInjection.hexBytes
attribute [local irreducible] ByteSpecs.hmacWith
set_option linter.unusedSimpArgs false

@[instance_reducible, expose] def decEqCandEntry (a b : CandEntry) : Decidable (a = b) :=
  match a, b with
  | ⟨s1, a1, p1, b1⟩, ⟨s2, a2, p2, b2⟩ =>
    if hs : s1 = s2 then
      if ha : a1 = a2 then
        if hp : p1 = p2 then
          if hb : b1 = b2 then isTrue (by subst hs ha hp hb; rfl)
          else isFalse (by intro h; cases h; exact hb rfl)
        else isFalse (by intro h; cases h; exact hp rfl)
      else isFalse (by intro h; cases h; exact ha rfl)
    else isFalse (by intro h; cases h; exact hs rfl)

attribute [local instance 2000] decEqCandEntry

/-! ## 1. Concrete Clean Ghost (`gClean`) & `GhostAndSemMatchSetup` Transfer -/

@[expose] def gClean : Ghost := gClean7003 true 64 0

set_option maxHeartbeats 2000000 in
theorem gClean_σ_facts :
    gClean.σ 0 32 = setup.aliceId ∧ gClean.σ 5 32 = setup.bobId ∧ gClean.σ 10 32 = setup.spk ∧
    gClean.σ 11 64 = fillFresh 11 64 ∧ gClean.σ 16 64 = fillFresh 16 64 ∧
    gClean.σ 17 64 = fillFresh 17 64 ∧ gClean.σ 22 32 = ek0Bytes ∧ gClean.σ 23 32 = ent0Bytes ∧
    gClean.σ 24 32 = dhsA0Bytes ∧ gClean.σ 31 32 = pt1M2Bytes ∧ gClean.σ 32 64 = coins1Bytes ∧
    gClean.σ 38 32 = Defs.coins2Bytes ∧ gClean.σ 47 32 = Defs.pt3M2Bytes := by
  dsimp only [gClean, gClean7003, setup, ek0Bytes, ent0Bytes, dhsA0Bytes, pt1M2Bytes,
    coins1Bytes, Defs.coins2Bytes, Defs.pt3M2Bytes, bytesOf, ikAId, ikBId, spkBId, pqskBId,
    r22Id, r23Id, dhsAId]
  simp only [natBytes_eq_leBytesFast, leBytes_eq_leBytesFast]
  refine ⟨?_, ?_, ?_, rfl, ?_, rfl, ?_, ?_, ?_, rfl, ?_, ?_, rfl⟩ <;> decide +kernel

theorem ghostAndSemMatchSetup_gClean_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g₀ : Ghost}
    (hFits : CliSetupMatchesRealPinned setup iw r)
    (hgs₀ : GhostAndSemMatchSetup iw.1 r S g₀) :
    GhostAndSemMatchSetup iw.1 r S gClean ∧ S.kemPk (fillFresh 16 64) = setup.kyberPk := by
  obtain ⟨interp, _⟩ := iw; dsimp only at hgs₀ ⊢
  have hReal := hFits.1.2.2; have hwf := hFits.1.1.1; have hopk := hFits.1.1.2.1
  have hsr : setupRandomsAt r = [(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64)] := by
    rw [b1_setupRandomsAt_eq r hwf.1, hopk]; rfl
  obtain ⟨hs3, hs4, hs5⟩ := hFits.2.1
  have hr0 : r.fresh 0 32 = setup.aliceId := by simpa [secretBytes, hsr] using hFits.1.1.2.2.2.2.2.2.1
  have hr5 : r.fresh 5 32 = setup.bobId := by simpa [secretBytes, hsr] using hFits.1.1.2.2.2.2.2.2.2.1
  have hr10 : r.fresh 10 32 = setup.spk := by simpa [secretBytes, hsr] using hFits.1.1.2.2.2.2.2.2.2.2.1
  have hr11 : r.fresh 11 64 = fillFresh 11 64 := by simpa [secretBytes, hsr] using hs3
  have hr16 : r.fresh 16 64 = fillFresh 16 64 := by simpa [secretBytes, hsr] using hs4
  have hr17 : r.fresh 17 64 = fillFresh 17 64 := by simpa [secretBytes, hsr] using hs5
  have hσ_eq : ∀ p ∈ setupRandomsAt r, gClean.σ p.1 p.2 = r.fresh p.1 p.2 := by
    rw [hsr]; intro p hp; simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    · exact gClean_σ_facts.1.trans hr0.symm
    · exact gClean_σ_facts.2.1.trans hr5.symm
    · exact gClean_σ_facts.2.2.1.trans hr10.symm
    · exact gClean_σ_facts.2.2.2.1.trans hr11.symm
    · exact gClean_σ_facts.2.2.2.2.1.trans hr16.symm
    · exact gClean_σ_facts.2.2.2.2.2.1.trans hr17.symm
  have h5_eq := b1_setupPublic_5 r hwf.1
  have h6_eq := b1_setupPublic_6 r hwf.1
  have h7_eq := b1_setupPublic_7 r hwf.1
  have hkpk : S.kemPk (fillFresh 16 64) = setup.kyberPk := by
    have hg₀_pq := (hgs₀.2.1 r.pqpkPubTerm (by simp)).trans hFits.1.1.2.2.2.2.2.2.2.2.2.2.1
    dsimp only [DY.Libsignal.Composed.Refinement.ProtocolSetup.pqpkPubTerm] at hg₀_pq
    rw [h6_eq] at hg₀_pq; unfold gamma at hg₀_pq; rw [gamma'_kemPk] at hg₀_pq
    change S.kemPk (gamma interp S g₀ (randTerm 16 64)) = setup.kyberPk at hg₀_pq
    rwa [gamma_randTerm_nz interp S g₀ (by decide), hgs₀.1 (16, 64) (by rw [hsr]; simp), hr16] at hg₀_pq
  have hg_same : ∀ ts sz, (ts, sz) ∈ setupRandomsAt r → sz ≠ 0 →
      gamma interp S gClean (randTerm ts sz) = gamma interp S g₀ (randTerm ts sz) := fun ts sz hm hnz => by
    rw [gamma_randTerm_nz interp S gClean hnz, gamma_randTerm_nz interp S g₀ hnz,
        hσ_eq (ts, sz) hm, hgs₀.1 (ts, sz) hm]
  have hkp : gamma interp S gClean (DY.PQKem.kemPk (randTerm 16 64)) =
      gamma interp S g₀ (DY.PQKem.kemPk (randTerm 16 64)) := by
    unfold gamma; rw [gamma'_kemPk, gamma'_kemPk]; dsimp only [opaqueNode]
    change S.kemPk (gamma interp S gClean (randTerm 16 64)) = S.kemPk (gamma interp S g₀ (randTerm 16 64))
    rw [hg_same 16 64 (by rw [hsr]; simp) (by decide)]
  have hop_eq : ∀ t ∈ [r.spkSigTerm, r.pqpkPubTerm, r.pqpkSigTerm],
      gamma interp S gClean t = r.opaqueBytes t := fun t ht => by
    have ht₀ := hgs₀.2.1 t ht; simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    rcases ht with rfl | rfl | rfl
    · rw [← ht₀]; dsimp only [DY.Libsignal.Composed.Refinement.ProtocolSetup.spkSigTerm]
      rw [h5_eq]; unfold gamma; rw [gamma'_sign, gamma'_sign]; dsimp only [opaqueNode]
      congr 1
      · exact hg_same 5 32 (by rw [hsr]; simp) (by decide)
      · exact hg_same 11 64 (by rw [hsr]; simp) (by decide)
      · unfold encodeEC litByte DY.Libsignal.PQXDH.ecKeyType; rw [gamma_concat, gamma_concat]
        have hl5 : gamma interp S gClean (DY.Literal.literalToBytes ⟨#[5]⟩) =
            gamma interp S g₀ (DY.Literal.literalToBytes ⟨#[5]⟩) := by
          unfold gamma; rw [gamma'_literalToBytes, gamma'_literalToBytes]
        have hlen10 : (gamma interp S gClean (randTerm 10 32)).length = 32 := by
          rw [gamma_randTerm_nz interp S gClean (by decide), gClean_σ_facts.2.2.1]
          exact coins_slice_props.2.2.2.2.2.2.2.2.2.2.2.2.2
        have h10 := hg_same 10 32 (by rw [hsr]; simp) (by decide)
        rw [hl5, gamma_dhPk_real S gClean hReal hlen10, gamma_dhPk_real S g₀ hReal (h10 ▸ hlen10), h10]
    · rw [← ht₀]; dsimp only [DY.Libsignal.Composed.Refinement.ProtocolSetup.pqpkPubTerm]; rw [h6_eq]; exact hkp
    · rw [← ht₀]; dsimp only [DY.Libsignal.Composed.Refinement.ProtocolSetup.pqpkSigTerm]
      rw [h7_eq]; unfold gamma; rw [gamma'_sign, gamma'_sign]; dsimp only [opaqueNode]
      congr 1
      · exact hg_same 5 32 (by rw [hsr]; simp) (by decide)
      · exact hg_same 17 64 (by rw [hsr]; simp) (by decide)
      · unfold encodeKEM litByte DY.Libsignal.PQXDH.kemKeyType; rw [gamma_concat, gamma_concat]
        have hl8 : gamma interp S gClean (DY.Literal.literalToBytes ⟨#[8]⟩) =
            gamma interp S g₀ (DY.Literal.literalToBytes ⟨#[8]⟩) := by
          unfold gamma; rw [gamma'_literalToBytes, gamma'_literalToBytes]
        rw [hl8, hkp]
  exact ⟨⟨hσ_eq, hop_eq, hgs₀.2.2⟩, hkpk⟩

/-! ## 2. Compositional Zero-Recomputation `CoversTerm` Combinators -/

@[expose] noncomputable def shapeFnOf (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (aiTerms : List DY.Bytes) (tag : Nat) : DY.Bytes :=
  match aiTerms[tag - 1]? with
  | some t => (gamma' interp S g t).shape
  | none => randTerm 0 0

@[expose] def CoversTerm (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (pts : List DY.Bytes) (sf : Nat → DY.Bytes)
    (bs : HwBytes) (cs : List CandEntry) (t : DY.Bytes) : Prop :=
  gamma interp S g t = bs ∧ ListCovers pts sf cs (gamma' interp S g t).memo

theorem covers_rand_nz {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {sf : Nat → DY.Bytes} {tag ts sz : Nat} {isPt : Bool} {bs : HwBytes}
    (hsz : sz ≠ 0) (hg : g.σ ts sz = bs) (hsh : tag ≠ 0 → randTerm ts sz = sf tag)
    (hpt : isPt = true → randTerm ts sz ∈ pts) :
    CoversTerm interp S g pts sf bs
      [{ shapeTag := tag, ai := true, isPt := isPt, bytes := bs }] (randTerm ts sz) := by
  refine ⟨by rw [gamma_randTerm_nz interp S g hsz, hg], ?_⟩
  rw [gamma'_randTerm_nz interp S g hsz]; dsimp only [node, List.map, List.flatten]
  exact listCovers_cons ⟨hg.symm, fun _ => rfl, hsh, hpt⟩ (listCovers_nil _ _ _)

theorem covers_rand_zero (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (pts : List DY.Bytes) (sf : Nat → DY.Bytes) (ts : Nat) :
    CoversTerm interp S g pts sf [] [] (randTerm ts 0) :=
  ⟨by unfold gamma; rw [gamma'_randTerm_zero], by rw [gamma'_randTerm_zero]; exact listCovers_nil _ _ _⟩

theorem covers_litBytes {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {sf : Nat → DY.Bytes} {b : ByteArray} {bs : HwBytes}
    (hb : ofByteArray b = bs) :
    CoversTerm interp S g pts sf bs
      [{ shapeTag := 0, ai := false, isPt := false, bytes := bs }] (DY.Literal.literalToBytes b) := by
  refine ⟨by unfold gamma; rw [gamma'_literalToBytes]; exact hb, ?_⟩
  rw [gamma'_literalToBytes]; dsimp only [node, List.map, List.flatten]
  exact listCovers_cons ⟨hb.symm, (fun h => by rw [assumedInjective_lit] at h; cases h),
    (fun h => absurd rfl h), (fun h => Bool.noConfusion h)⟩ (listCovers_nil _ _ _)

theorem covers_concat {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {sf : Nat → DY.Bytes} {bsA bsB bs : HwBytes}
    {csA csB : List CandEntry} {a b : DY.Bytes}
    (ha : CoversTerm interp S g pts sf bsA csA a) (hb : CoversTerm interp S g pts sf bsB csB b)
    (heq : bsA ++ bsB = bs := by rfl) :
    CoversTerm interp S g pts sf bs
      ({ shapeTag := 0, ai := false, isPt := false, bytes := bs } :: (csA ++ csB))
      (DY.Concat.concat a b) := by
  refine ⟨by rw [gamma_concat, ha.1, hb.1, heq], ?_⟩
  rw [gamma'_concat]; simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have h1 : (gamma' interp S g a).bytes ++ (gamma' interp S g b).bytes = bs := by
    change gamma interp S g a ++ gamma interp S g b = bs; rw [ha.1, hb.1, heq]
  exact listCovers_cons ⟨h1.symm, (fun h => by rw [assumedInjective_concat] at h; cases h),
    (fun h => absurd rfl h), (fun h => Bool.noConfusion h)⟩ (listCovers_append ha.2 hb.2)

theorem covers_dhPk {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {sf : Nat → DY.Bytes} (hReal : RealPrimsMatch interp)
    {tag : Nat} {bsSk bsPk : HwBytes} {csSk : List CandEntry} {sk : DY.Bytes}
    (hsk : CoversTerm interp S g pts sf bsSk csSk sk) (hlen : bsSk.length = 32)
    (hpk : x25519PubBytesFast bsSk = bsPk)
    (hsh : tag ≠ 0 → (gamma' interp S g (dhPk sk)).shape = sf tag) :
    CoversTerm interp S g pts sf bsPk
      ({ shapeTag := tag, ai := true, isPt := false, bytes := bsPk } :: csSk) (dhPk sk) := by
  have hlen' : (gamma interp S g sk).length = 32 := hsk.1 ▸ hlen
  refine ⟨by rw [gamma_dhPk_real S g hReal hlen', hsk.1, hpk], ?_⟩
  rw [gamma'_dhPk_real S g hReal hlen'] at hsh ⊢
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact listCovers_cons
    ⟨Eq.symm (by change x25519PubBytesFast (gamma interp S g sk) = bsPk; rw [hsk.1, hpk]),
     fun _ => rfl, hsh, fun h => Bool.noConfusion h⟩ hsk.2

private theorem covers_dh_pack_mem {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {sf : Nat → DY.Bytes} (hReal : RealPrimsMatch interp)
    {tag pkTag : Nat} {bsSk bsPk bsDh : HwBytes} {csSk csPk : List CandEntry} {sk skOther : DY.Bytes}
    (hsk : CoversTerm interp S g pts sf bsSk csSk sk)
    (hpk : CoversTerm interp S g pts sf bsPk ({ shapeTag := pkTag, ai := true, isPt := false, bytes := bsPk } :: csPk) (dhPk skOther))
    (hlSk : bsSk.length = 32) (hlPk : bsPk.length = 32)
    (hdh : x25519DhBytesFast bsSk bsPk = bsDh)
    (hsh : tag ≠ 0 → (gamma' interp S g (({ pk := dhPk skOther, sk := sk } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack)).shape = sf tag) :
    ListCovers pts sf
      ([{ shapeTag := tag, ai := true, isPt := false, bytes := bsDh },
        { shapeTag := pkTag, ai := true, isPt := false, bytes := bsPk }] ++ csSk ++ csPk)
      (gamma' interp S g (({ pk := dhPk skOther, sk := sk } : DY.DiffieHellman.Dh.SubF DY.Bytes).pack)).memo := by
  have hd := gamma'_dh_pack_real S g hReal (hpk.1 ▸ hlPk : (gamma interp S g (dhPk skOther)).length = 32) (hsk.1 ▸ hlSk)
  rw [hd] at hsh ⊢; simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx'
  · exact ⟨{ shapeTag := tag, ai := true, isPt := false, bytes := bsDh }, by simp,
      Eq.symm (by change x25519DhBytesFast (gamma interp S g sk) (gamma interp S g (dhPk skOther)) = bsDh; rw [hsk.1, hpk.1, hdh]),
      fun _ => rfl, hsh, fun h => Bool.noConfusion h⟩
  · rcases List.mem_append.mp hx' with hx2 | hx1
    · obtain ⟨c, hc_m, hc_cov⟩ := hpk.2 x hx2
      rcases List.mem_cons.mp hc_m with rfl | hc_s
      · exact ⟨_, by simp, hc_cov⟩
      · exact ⟨c, by simp [hc_s], hc_cov⟩
    · obtain ⟨c, hc_m, hc_cov⟩ := hsk.2 x hx1
      exact ⟨c, by simp [hc_m], hc_cov⟩

theorem covers_agree_dhPk {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {sf : Nat → DY.Bytes}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    {tag pkTag1 pkTag2 : Nat} {bs1 bs2 bsPk1 bsPk2 bsDh : HwBytes}
    {cs1 cs2 : List CandEntry} {sk1 sk2 : DY.Bytes}
    (h1 : CoversTerm interp S g pts sf bs1 cs1 sk1) (h2 : CoversTerm interp S g pts sf bs2 cs2 sk2)
    (hl1 : bs1.length = 32) (hl2 : bs2.length = 32)
    (hpk1 : x25519PubBytesFast bs1 = bsPk1) (hpk2 : x25519PubBytesFast bs2 = bsPk2)
    (hdh : x25519DhBytesFast bs1 bsPk2 = bsDh)
    (hsh : tag ≠ 0 → (gamma' interp S g (agree (dhPk sk2) sk1)).shape = sf tag)
    (hsh1 : pkTag1 ≠ 0 → (gamma' interp S g (dhPk sk1)).shape = sf pkTag1)
    (hsh2 : pkTag2 ≠ 0 → (gamma' interp S g (dhPk sk2)).shape = sf pkTag2) :
    CoversTerm interp S g pts sf bsDh
      ([{ shapeTag := tag, ai := true, isPt := false, bytes := bsDh },
        { shapeTag := pkTag1, ai := true, isPt := false, bytes := bsPk1 },
        { shapeTag := pkTag2, ai := true, isPt := false, bytes := bsPk2 }] ++ cs1 ++ cs2)
      (agree (dhPk sk2) sk1) := by
  have hl1' : (gamma interp S g sk1).length = 32 := h1.1 ▸ hl1
  have hl2' : (gamma interp S g sk2).length = 32 := h2.1 ▸ hl2
  refine ⟨by rw [gamma_agree_dhPk_real S g hc hReal hl1' hl2', h1.1, h2.1, hpk2, hdh], ?_⟩
  have hcov1 := covers_dhPk hReal h1 hl1 hpk1 hsh1
  have hcov2 := covers_dhPk hReal h2 hl2 hpk2 hsh2
  dsimp only [DY.Libsignal.PQXDH.agree, DY.X25519.agree] at hsh ⊢
  rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.x25519Key_dhPk_eq sk2] at hsh ⊢
  dsimp only [DY.DiffieHellman.dh, DY.DiffieHellman.CanDH.dh, DY.DiffieHellman.instCanDHBytes] at hsh ⊢
  rw [show (dhPk sk2).view? DY.DiffieHellman.DhPk.SubF = some ⟨sk2⟩ from DY.BytesView.view_pack _] at hsh ⊢
  dsimp only at hsh ⊢
  split
  · rename_i hord; rw [ite_eq_left_iff.mpr fun h => absurd hord h] at hsh
    exact fun x hx =>
      let ⟨c, hm, hcov⟩ := covers_dh_pack_mem hReal h1 hcov2 hl1 (hpk2 ▸ x25519PubBytesFast_length _) hdh hsh x hx
      ⟨c, by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; rcases hm with ((rfl | rfl) | h) | h <;> simp [*], hcov⟩
  · rename_i hord; rw [ite_eq_right_iff.mpr fun h => absurd h hord] at hsh
    have hcomm : x25519DhBytesFast bs2 bsPk1 = bsDh := by
      rw [← hdh, ← hpk1, ← hpk2, ← interp_x25519Dh_real hReal hl2 (x25519PubBytesFast_length _),
          ← interp_x25519Pub_real hReal hl1,
          hc.1.x25519_agreement_commutes (DY.Libsignal.Composed.Refinement.clamp bs2)
            (DY.Libsignal.Composed.Refinement.clamp bs1),
          interp_x25519Pub_real hReal hl2, interp_x25519Dh_real hReal hl1 (x25519PubBytesFast_length _)]
    exact fun x hx =>
      let ⟨c, hm, hcov⟩ := covers_dh_pack_mem hReal h2 hcov1 hl2 (hpk1 ▸ x25519PubBytesFast_length _) hcomm hsh x hx
      ⟨c, by simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hm ⊢; rcases hm with ((rfl | rfl) | h) | h <;> simp [*], hcov⟩

theorem covers_kdf {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {sf : Nat → DY.Bytes} (hReal : RealPrimsMatch interp)
    {tag : Nat} {bsS bsM bsOut : HwBytes} {csS csM : List CandEntry} {s m : DY.Bytes}
    (hs : CoversTerm interp S g pts sf bsS csS s) (hm : CoversTerm interp S g pts sf bsM csM m)
    (hout : hmacSha256Fast bsS bsM = bsOut)
    (hsh : tag ≠ 0 → (gamma' interp S g (DY.KdfExtract.kdfExtract s m)).shape = sf tag) :
    CoversTerm interp S g pts sf bsOut
      ({ shapeTag := tag, ai := true, isPt := false, bytes := bsOut } :: (csS ++ csM))
      (DY.KdfExtract.kdfExtract s m) := by
  refine ⟨by change gamma interp S g (hmac s m) = bsOut; rw [gamma_hmac_real S g hReal, hs.1, hm.1, hout], ?_⟩
  rw [gamma'_kdfExtract_real S g hReal] at hsh ⊢
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact listCovers_cons
    ⟨Eq.symm (by change hmacSha256Fast (gamma interp S g s) (gamma interp S g m) = bsOut; rw [hs.1, hm.1, hout]),
     fun _ => rfl, hsh, fun h => Bool.noConfusion h⟩ (listCovers_append hs.2 hm.2)

theorem covers_symEnc {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {sf : Nat → DY.Bytes} (hReal : RealPrimsMatch interp)
    {tag : Nat} {bsK bsIv bsM bsCt : HwBytes} {csK csIv csM : List CandEntry} {k iv m : DY.Bytes}
    (hk : CoversTerm interp S g pts sf bsK csK k) (hiv : CoversTerm interp S g pts sf bsIv csIv iv)
    (hm : CoversTerm interp S g pts sf bsM csM m)
    (hlk : bsK.length = 32) (hliv : 16 ≤ bsIv.length) (hct : aesCbcEncryptFast bsK bsIv bsM = bsCt)
    (hsh : tag ≠ 0 → (gamma' interp S g (DY.SymEnc.symEnc k iv m)).shape = sf tag) :
    CoversTerm interp S g pts sf bsCt
      ({ shapeTag := tag, ai := true, isPt := false, bytes := bsCt } :: (csK ++ csIv ++ csM))
      (DY.SymEnc.symEnc k iv m) := by
  have hlk' : (gamma interp S g k).length = 32 := hk.1 ▸ hlk
  have hliv' : 16 ≤ (gamma interp S g iv).length := hiv.1 ▸ hliv
  refine ⟨by rw [gamma_symEnc_real S g hReal hlk' hliv', hk.1, hiv.1, hm.1, hct], ?_⟩
  rw [gamma'_symEnc_real S g hReal hlk' hliv'] at hsh ⊢
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hcs := listCovers_append hk.2 (listCovers_append hiv.2 hm.2)
  rw [← List.append_assoc] at hcs
  exact listCovers_cons
    ⟨Eq.symm (by change aesCbcEncryptFast (gamma interp S g k) (gamma interp S g iv) (gamma interp S g m) = bsCt
                 rw [hk.1, hiv.1, hm.1, hct]),
     fun _ => rfl, hsh, fun h => Bool.noConfusion h⟩ hcs

theorem covers_trunc8 {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {sf : Nat → DY.Bytes}
    {tag : Nat} {bsA bsOut : HwBytes} {csA : List CandEntry} {a : DY.Bytes}
    (ha : CoversTerm interp S g pts sf bsA csA a) (hout : bsA.take 8 = bsOut)
    (hsh : tag ≠ 0 → (gamma' interp S g (DY.Trunc.trunc8 a)).shape = sf tag) :
    CoversTerm interp S g pts sf bsOut
      ({ shapeTag := tag, ai := true, isPt := false, bytes := bsOut } :: csA)
      (DY.Trunc.trunc8 a) := by
  refine ⟨by rw [gamma_trunc8, ha.1, hout], ?_⟩
  rw [gamma'_trunc8] at hsh ⊢
  simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact listCovers_cons
    ⟨Eq.symm (by change (gamma interp S g a).take 8 = bsOut; rw [ha.1, hout]),
     fun _ => rfl, hsh, fun h => Bool.noConfusion h⟩ ha.2

theorem covers_trWire {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {sf : Nat → DY.Bytes}
    {v : UInt8} {c pc : UInt32} {ev : DY.TrWire.EncodingVariation}
    {bsRk bsCt bsPq bsW : HwBytes} {csRk csCt csPq : List CandEntry} {rk ct pq : DY.Bytes}
    (hrk : CoversTerm interp S g pts sf bsRk csRk rk)
    (hct : CoversTerm interp S g pts sf bsCt csCt ct)
    (hpq : CoversTerm interp S g pts sf bsPq csPq pq)
    (hw : trWireBytes (g.addr (DY.TrWire.trWireMsg v rk c pc ct pq ev)) ev
      { version := v.toNat, ratchetKey := bsRk, counter := c.toNat,
        previousCounter := pc.toNat, ciphertext := bsCt } bsPq = bsW) :
    CoversTerm interp S g pts sf bsW
      ({ shapeTag := 0, ai := false, isPt := false, bytes := bsW } :: (csRk ++ csCt ++ csPq))
      (DY.TrWire.trWireMsg v rk c pc ct pq ev) := by
  have hbs : trWireBytes (g.addr (DY.TrWire.trWireMsg v rk c pc ct pq ev)) ev
      { version := v.toNat, ratchetKey := (gamma' interp S g rk).bytes, counter := c.toNat,
        previousCounter := pc.toNat, ciphertext := (gamma' interp S g ct).bytes }
      (gamma' interp S g pq).bytes = bsW := by
    rw [show (gamma' interp S g rk).bytes = bsRk from hrk.1,
        show (gamma' interp S g ct).bytes = bsCt from hct.1,
        show (gamma' interp S g pq).bytes = bsPq from hpq.1, hw]
  refine ⟨by unfold gamma; rw [gamma'_trWireMsg]; exact hbs, ?_⟩
  rw [gamma'_trWireMsg]; simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hcs := listCovers_append hrk.2 (listCovers_append hct.2 hpq.2)
  rw [← List.append_assoc] at hcs
  exact listCovers_cons ⟨hbs.symm, (fun h => by rw [assumedInjective_trWireMsg] at h; cases h),
    (fun h => absurd rfl h), (fun h => Bool.noConfusion h)⟩ hcs

theorem covers_kemPk {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {sf : Nat → DY.Bytes}
    {bsSk bsPk : HwBytes} {csSk : List CandEntry} {sk : DY.Bytes}
    (hsk : CoversTerm interp S g pts sf bsSk csSk sk) (hpk : S.kemPk bsSk = bsPk) :
    CoversTerm interp S g pts sf bsPk csSk (DY.PQKem.kemPk sk) :=
  ⟨by unfold gamma; rw [gamma'_kemPk]; change S.kemPk (gamma interp S g sk) = bsPk; rw [hsk.1, hpk],
   by rw [gamma'_kemPk]; simpa [opaqueNode] using hsk.2⟩

theorem covers_kemEncap_fst {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {sf : Nat → DY.Bytes} (hReal : RealPrimsMatch interp)
    {tag : Nat} {bsPk bsE bsCt bsSs : HwBytes} {csPk csE : List CandEntry} {pk e : DY.Bytes}
    (hpk : CoversTerm interp S g pts sf bsPk csPk pk) (he : CoversTerm interp S g pts sf bsE csE e)
    (hlpk : bsPk.length = 1568) (hle : bsE.length = 32)
    (hb : kyber1024EncapsBounded defaultKyberFuel bsPk bsE = some (bsCt, bsSs))
    (hsh : tag ≠ 0 → (gamma' interp S g (DY.PQKem.kemEncap pk e).1).shape = sf tag) :
    CoversTerm interp S g pts sf bsCt
      ({ shapeTag := tag, ai := true, isPt := false, bytes := bsCt } :: (csPk ++ csE))
      (DY.PQKem.kemEncap pk e).1 := by
  have hg' := gamma'_kemEncap_fst_real S g hReal (hpk.1 ▸ hlpk) (he.1 ▸ hle) (hpk.1.symm ▸ he.1.symm ▸ hb)
  rw [hg'] at hsh
  refine ⟨by unfold gamma; rw [hg']; rfl, ?_⟩
  rw [hg']; simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact listCovers_cons ⟨rfl, fun _ => rfl, hsh, fun h => Bool.noConfusion h⟩ (listCovers_append hpk.2 he.2)

theorem covers_kemEncap_snd {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {sf : Nat → DY.Bytes} (hReal : RealPrimsMatch interp)
    {tag : Nat} {bsPk bsE bsCt bsSs : HwBytes} {csPk csE : List CandEntry} {pk e : DY.Bytes}
    (hpk : CoversTerm interp S g pts sf bsPk csPk pk) (he : CoversTerm interp S g pts sf bsE csE e)
    (hlpk : bsPk.length = 1568) (hle : bsE.length = 32)
    (hb : kyber1024EncapsBounded defaultKyberFuel bsPk bsE = some (bsCt, bsSs))
    (hsh : tag ≠ 0 → (gamma' interp S g (DY.PQKem.kemEncap pk e).2).shape = sf tag) :
    CoversTerm interp S g pts sf bsSs
      ({ shapeTag := tag, ai := true, isPt := false, bytes := bsSs } :: (csPk ++ csE))
      (DY.PQKem.kemEncap pk e).2 := by
  have hg' := gamma'_kemEncap_snd_real S g hReal (hpk.1 ▸ hlpk) (he.1 ▸ hle) (hpk.1.symm ▸ he.1.symm ▸ hb)
  rw [hg'] at hsh
  refine ⟨by unfold gamma; rw [hg']; rfl, ?_⟩
  rw [hg']; simp only [node, List.flatMap_cons, List.flatMap_nil, List.append_nil]
  exact listCovers_cons ⟨rfl, fun _ => rfl, hsh, fun h => Bool.noConfusion h⟩ (listCovers_append hpk.2 he.2)

theorem covers_spqrInit {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {sf : Nat → DY.Bytes} (hSpqr : RealSpqrSemantics S)
    {bsA bsP bsOut : HwBytes} {csA csP : List CandEntry} {a p : DY.Bytes}
    (ha : CoversTerm interp S g pts sf bsA csA a) (hp : CoversTerm interp S g pts sf bsP csP p)
    (hout : spqrInitFast bsA bsP = bsOut) :
    CoversTerm interp S g pts sf bsOut (csA ++ csP) (DY.Spqr.spqrInit a p) := by
  have hg' := gamma'_spqrInit_real interp g hSpqr a p
  refine ⟨by unfold gamma; rw [hg']; change spqrInitFast (gamma interp S g a) (gamma interp S g p) = bsOut; rw [ha.1, hp.1, hout],
    by rw [hg']; simpa [opaqueNode] using listCovers_append ha.2 hp.2⟩

theorem covers_spqrChainKey {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {sf : Nat → DY.Bytes} (hSpqr : RealSpqrSemantics S)
    {bsA bsP bsI bsOut : HwBytes} {csA csP csI : List CandEntry} {a p idx : DY.Bytes}
    (ha : CoversTerm interp S g pts sf bsA csA a) (hp : CoversTerm interp S g pts sf bsP csP p)
    (hi : CoversTerm interp S g pts sf bsI csI idx)
    (hout : spqrKeyBytes (spqrChainKeyFast bsA bsP bsI) = bsOut) :
    CoversTerm interp S g pts sf bsOut (csA ++ csP ++ csI) (DY.Spqr.spqrChainKey a p idx) := by
  have hg' := gamma'_spqrChainKey_real interp g hSpqr a p idx
  refine ⟨by unfold gamma; rw [hg']; change spqrKeyBytes (spqrChainKeyFast (gamma interp S g a) (gamma interp S g p) (gamma interp S g idx)) = bsOut; rw [ha.1, hp.1, hi.1, hout],
    by rw [hg']; simpa [spqrKeyNode, opaqueNode, List.append_assoc] using listCovers_append (listCovers_append ha.2 hp.2) hi.2⟩

theorem covers_spqrSendState {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {sf : Nat → DY.Bytes} (hSpqr : RealSpqrSemantics S)
    {bsSt bsC bsOut : HwBytes} {csSt csC : List CandEntry} {st c : DY.Bytes}
    (hst : CoversTerm interp S g pts sf bsSt csSt st) (hc : CoversTerm interp S g pts sf bsC csC c)
    (hok : spqrSendFuelOk defaultKyberFuel bsSt bsC = true)
    (hout : spqrSendStateFast defaultKyberFuel bsSt bsC = bsOut) :
    CoversTerm interp S g pts sf bsOut (csSt ++ csC)
      (({ st := st, coins := c } : DY.Spqr.SendState.SubF DY.Bytes).pack) := by
  have hg' := gamma'_spqrSendState_real interp g hSpqr (hst.1.symm ▸ hc.1.symm ▸ hok)
  refine ⟨by unfold gamma; rw [hg']; change spqrSendStateFast defaultKyberFuel (gamma interp S g st) (gamma interp S g c) = bsOut; rw [hst.1, hc.1, hout],
    by rw [hg']; simpa [opaqueNode] using listCovers_append hst.2 hc.2⟩

theorem covers_spqrSendKey {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {sf : Nat → DY.Bytes} (hSpqr : RealSpqrSemantics S)
    {bsSt bsC bsOut : HwBytes} {csSt csC : List CandEntry} {st c : DY.Bytes}
    (hst : CoversTerm interp S g pts sf bsSt csSt st) (hc : CoversTerm interp S g pts sf bsC csC c)
    (hok : spqrSendFuelOk defaultKyberFuel bsSt bsC = true)
    (hout : spqrKeyBytes (spqrSendKeyFast defaultKyberFuel bsSt bsC) = bsOut) :
    CoversTerm interp S g pts sf bsOut (csSt ++ csC)
      (({ st := st, coins := c } : DY.Spqr.SendKey.SubF DY.Bytes).pack) := by
  have hg' := gamma'_spqrSendKey_real interp g hSpqr (hst.1.symm ▸ hc.1.symm ▸ hok)
  refine ⟨by unfold gamma; rw [hg']; change spqrKeyBytes (spqrSendKeyFast defaultKyberFuel (gamma interp S g st) (gamma interp S g c)) = bsOut; rw [hst.1, hc.1, hout],
    by rw [hg']; simpa [spqrKeyNode, opaqueNode] using listCovers_append hst.2 hc.2⟩

theorem covers_spqrSendMsg {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {sf : Nat → DY.Bytes} (hSpqr : RealSpqrSemantics S)
    {bsSt bsC bsOut : HwBytes} {csSt csC : List CandEntry} {st c : DY.Bytes}
    (hst : CoversTerm interp S g pts sf bsSt csSt st) (hc : CoversTerm interp S g pts sf bsC csC c)
    (hok : spqrSendFuelOk defaultKyberFuel bsSt bsC = true)
    (hout : spqrSendMsgFast defaultKyberFuel bsSt bsC = bsOut) :
    CoversTerm interp S g pts sf bsOut (csSt ++ csC)
      (({ st := st, coins := c } : DY.Spqr.SendMsg.SubF DY.Bytes).pack) := by
  have hg' := gamma'_spqrSendMsg_real interp g hSpqr (hst.1.symm ▸ hc.1.symm ▸ hok)
  refine ⟨by unfold gamma; rw [hg']; change spqrSendMsgFast defaultKyberFuel (gamma interp S g st) (gamma interp S g c) = bsOut; rw [hst.1, hc.1, hout],
    by rw [hg']; simpa [opaqueNode] using listCovers_append hst.2 hc.2⟩

theorem covers_spqrRecvState {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {sf : Nat → DY.Bytes} (hSpqr : RealSpqrSemantics S)
    {bsSt bsM bsOut : HwBytes} {csSt csM : List CandEntry} {st m : DY.Bytes}
    (hst : CoversTerm interp S g pts sf bsSt csSt st) (hm : CoversTerm interp S g pts sf bsM csM m)
    (hok : spqrRecvFuelOk defaultKyberFuel bsSt bsM = true)
    (hout : spqrRecvStateFast defaultKyberFuel bsSt bsM = bsOut) :
    CoversTerm interp S g pts sf bsOut (csSt ++ csM)
      (({ st := st, msg := m } : DY.Spqr.RecvState.SubF DY.Bytes).pack) := by
  have hg' := gamma'_spqrRecvState_real interp g hSpqr (hst.1.symm ▸ hm.1.symm ▸ hok)
  refine ⟨by unfold gamma; rw [hg']; change spqrRecvStateFast defaultKyberFuel (gamma interp S g st) (gamma interp S g m) = bsOut; rw [hst.1, hm.1, hout],
    by rw [hg']; simpa [opaqueNode] using listCovers_append hst.2 hm.2⟩

theorem covers_list {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {sf : Nat → DY.Bytes} :
    ∀ {pairs : List (HwBytes × List CandEntry)} {terms : List DY.Bytes},
      List.Forall₂ (fun p t => CoversTerm interp S g pts sf p.1 p.2 t) pairs terms →
      ListCovers pts sf (pairs.flatMap (·.2)) (terms.flatMap fun t => (gamma' interp S g t).memo)
  | [], [], .nil => listCovers_nil _ _ _
  | _ :: _, _ :: _, .cons h hrest => listCovers_append h.2 (covers_list hrest)

/-! ## 3. Shared Handshake + Call-1 `CandEntry` Bundles (Reused by `RealClean4`) -/

@[expose] def prkZ1Bytes : HwBytes := hmacSha256Fast (List.replicate 32 0#8) seedA0Bytes
@[expose] def encKeyZ1Bytes : HwBytes := hkdfBlock1Fast prkZ1Bytes infoMessageKeysBytes
@[expose] def macKeyZ1Bytes : HwBytes := hkdfBlock2Fast prkZ1Bytes infoMessageKeysBytes
@[expose] def ivBlockZ1Bytes : HwBytes := hkdfBlock3Fast prkZ1Bytes infoMessageKeysBytes
@[expose] def macZ1Bytes : HwBytes :=
  (hmacSha256Fast macKeyZ1Bytes (ecKey (compPubOfIdx 0) ++ (ecKey (compPubOfIdx 1) ++ wire1M2Bytes))).take 8

@[expose] noncomputable def aiTerms24 : List DY.Bytes :=
  [ tRnd 0 32, tRnd 5 32, tRnd 10 32, tRnd 16 64,
    tRnd 22 32, tRnd 23 32, tRnd 24 32, tRnd 31 32, tRnd 32 64, tRnd 38 32, tRnd 47 32,
    dhPk (tRnd 0 32), dhPk (tRnd 5 32), dhPk (tRnd 10 32),
    dhPk (tRnd 22 32), dhPk (tRnd 24 32), dhPk (tRnd 38 32),
    agree (dhPk (tRnd 10 32)) (tRnd 0 32), agree (dhPk (tRnd 5 32)) (tRnd 22 32),
    agree (dhPk (tRnd 10 32)) (tRnd 22 32), agree (dhPk (tRnd 10 32)) (tRnd 24 32),
    agree (dhPk (tRnd 24 32)) (tRnd 38 32), agree (dhPk (tRnd 38 32)) (tRnd 38 32),
    o1Pure.ct, (DY.PQKem.kemEncap (DY.PQKem.kemPk (tRnd 16 64)) (tRnd 23 32)).2,
    hmac zeroSalt (pqxdhIkm (agree (dhPk (tRnd 10 32)) (tRnd 0 32))
      (agree (dhPk (tRnd 5 32)) (tRnd 22 32)) (agree (dhPk (tRnd 10 32)) (tRnd 22 32)) none
      (DY.PQKem.kemEncap (DY.PQKem.kemPk (tRnd 16 64)) (tRnd 23 32)).2),
    o1Pure.keys.rk, o1Pure.keys.ck, o1Pure.keys.pqr,
    hmac o1Pure.keys.rk (agree (dhPk (tRnd 10 32)) (tRnd 24 32)),
    stA0Pure.rk, stA0Pure.cks, (kdfCk stA0Pure.cks).2, (stA1Pure 64).cks,
    hmac key0Pure (kdfCk stA0Pure.cks).2,
    (trMsgKeys key0Pure (kdfCk stA0Pure.cks).2).cipherKey,
    (trMsgKeys key0Pure (kdfCk stA0Pure.cks).2).macKey,
    (trMsgKeys key0Pure (kdfCk stA0Pure.cks).2).iv,
    (encSig1Pure 64).2.ciphertext,
    hmac (trMsgKeys key0Pure (kdfCk stA0Pure.cks).2).macKey
      (DY.Concat.concat stA0Pure.myIk (DY.Concat.concat stA0Pure.peerIk (encSig1Pure 64).2.wire)),
    (encSig1Pure 64).2.mac,
    hmac DY.Spqr.zeroKey (kdfCk stA0Pure.cks).2,
    (trMsgKeys DY.Spqr.zeroKey (kdfCk stA0Pure.cks).2).cipherKey,
    (trMsgKeys DY.Spqr.zeroKey (kdfCk stA0Pure.cks).2).macKey,
    (trMsgKeys DY.Spqr.zeroKey (kdfCk stA0Pure.cks).2).iv,
    hmac (trMsgKeys DY.Spqr.zeroKey (kdfCk stA0Pure.cks).2).macKey
      (DY.Concat.concat stA0Pure.myIk (DY.Concat.concat stA0Pure.peerIk (encSig1Pure 64).2.wire)),
    computeMac (trMsgKeys DY.Spqr.zeroKey (kdfCk stA0Pure.cks).2).macKey
      stA0Pure.myIk stA0Pure.peerIk (encSig1Pure 64).2.wire ]

@[expose] def litCand (bs : HwBytes) : CandEntry := ⟨0, false, false, bs⟩
@[expose] def aiCand (tag : Nat) (bs : HwBytes) : CandEntry := ⟨tag, true, false, bs⟩
@[expose] def ptCand (tag : Nat) (bs : HwBytes) : CandEntry := ⟨tag, true, true, bs⟩

theorem listCovers_subset {pts : List DY.Bytes} {sf : Nat → DY.Bytes}
    {cs₁ cs₂ : List CandEntry} {ms : List (DY.Bytes × DY.Bytes × HwBytes)}
    (hsub : ∀ c ∈ cs₁, c ∈ cs₂) (h : ListCovers pts sf cs₁ ms) : ListCovers pts sf cs₂ ms :=
  fun x hx => let ⟨c, hc, he⟩ := h x hx; ⟨c, hsub c hc, he⟩

@[expose] def concatPrefixesCands : List HwBytes → HwBytes → List CandEntry → HwBytes × List CandEntry
  | [], skBytes, csSk => (skBytes, csSk)
  | p :: ps, skBytes, csSk =>
    let (restBs, restCs) := concatPrefixesCands ps skBytes csSk
    (p ++ restBs, litCand (p ++ restBs) :: (litCand p :: restCs))

theorem covers_concatPrefixes_lits {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {sf : Nat → DY.Bytes} :
    ∀ {ts : List DY.Bytes} {ps : List HwBytes} {skBytes : HwBytes} {csSk : List CandEntry} {sk : DY.Bytes},
      List.Forall₂ (fun t bs => CoversTerm interp S g pts sf bs [litCand bs] t) ts ps →
      CoversTerm interp S g pts sf skBytes csSk sk →
      CoversTerm interp S g pts sf (concatPrefixesCands ps skBytes csSk).1
        (concatPrefixesCands ps skBytes csSk).2 (_root_.Comparse.concatPrefixes ts sk)
  | _, _, _, _, _, .nil, hsk => by rwa [concatPrefixes_nil]
  | _ :: _, _ :: _, _, _, _, .cons ht hrest, hsk => by
    rw [concatPrefixes_cons]
    simpa [concatPrefixesCands, litCand] using covers_concat ht (covers_concatPrefixes_lits hrest hsk) rfl

private theorem forall₂_bool_lit {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {sf : Nat → DY.Bytes} (b : Bool) :
    List.Forall₂ (fun t bs => CoversTerm interp S g pts sf bs [litCand bs] t)
      ((_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize b)
      [if b then [1#8] else [0#8]] := by
  obtain ⟨ba, _, hba, hser⟩ := bool_serialize_singleton_head b
  rw [hser]; refine .cons ?_ .nil; cases b <;> subst hba <;> exact covers_litBytes rfl

private theorem forall₂_slowNat_lits {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {sf : Nat → DY.Bytes} :
    ∀ n : Nat, List.Forall₂ (fun t bs => CoversTerm interp S g pts sf bs [litCand bs] t)
        ((_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize n)
        (List.replicate n [1#8] ++ [[0#8]])
  | 0 => by rw [slowNat_serialize_zero]; exact forall₂_bool_lit false
  | n + 1 => by
    rw [slowNat_serialize_succ, List.replicate_succ, List.cons_append]
    exact forall₂_append (forall₂_bool_lit true) (forall₂_slowNat_lits n)

@[expose] def pqSecretCands (pBytes : HwBytes) (b1 b2 : Bool) (skBytes : HwBytes)
    (csSk : List CandEntry) : List CandEntry :=
  let ps := (List.replicate pBytes.length [1#8] ++ [[0#8]] ++ [pBytes]) ++
    ([if b1 then [1#8] else [0#8]] ++ [if b2 then [1#8] else [0#8]])
  (concatPrefixesCands ps skBytes csSk).2

theorem covers_pqSecret {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {sf : Nat → DY.Bytes}
    (ls : DY.PersistentLocalState.LocalState PQXDHState)
    (pBytes skBytes : HwBytes) (csSk : List CandEntry)
    (hp : ofByteArray ls.participant.toUTF8 = pBytes) (hsz : ls.participant.utf8ByteSize = pBytes.length)
    (hsk : CoversTerm interp S g pts sf skBytes csSk ls.state.sk) :
    CoversTerm interp S g pts sf
      (concatPrefixesCands
        ((List.replicate pBytes.length [1#8] ++ [[0#8]] ++ [pBytes]) ++
          ([if ls.state.kind.toBits.1 then [1#8] else [0#8]] ++
           [if ls.state.kind.toBits.2 then [1#8] else [0#8]])) skBytes csSk).1
      (pqSecretCands pBytes ls.state.kind.toBits.1 ls.state.kind.toBits.2 skBytes csSk)
      (DY.Comparse.serialize ls) := by
  rw [serialize_local_pqxdh_eq_bridge ls]
  have hstr : List.Forall₂ (fun t bs => CoversTerm interp S g pts sf bs [litCand bs] t)
      (_root_.Comparse.NonExtensibleMessageFormat.slowString.serialize ls.participant)
      (List.replicate pBytes.length [1#8] ++ [[0#8]] ++ [pBytes]) := by
    rw [slowString_serialize_eq, hsz]
    exact forall₂_append (forall₂_slowNat_lits pBytes.length) (.cons (covers_litBytes hp) .nil)
  exact covers_concatPrefixes_lits (forall₂_append hstr
    (forall₂_append (forall₂_bool_lit ls.state.kind.toBits.1) (forall₂_bool_lit ls.state.kind.toBits.2))) hsk

@[expose] def u32SmallBytesList : List HwBytes :=
  [[0#8, 0#8, 0#8, 0#8], [0#8, 0#8, 0#8, 1#8], [1#8, 0#8, 0#8, 0#8],
   [0#8, 0#8, 0#8, 2#8], [2#8, 0#8, 0#8, 0#8]]

@[expose] def comparseSmallCands : List CandEntry :=
  ([ ([] : HwBytes), [0#8], [1#8], [1#8, 0#8], [1#8, 1#8, 0#8],
     [0x61#8, 0x6c#8, 0x69#8, 0x63#8, 0x65#8], [0x62#8, 0x6f#8, 0x62#8] ] ++
   u32SmallBytesList ++ u32SmallBytesList.map (· ++ [1#8, 0#8]) ++
   u32SmallBytesList.map (· ++ [1#8, 1#8, 0#8])).map litCand

private theorem listCovers_comparse_bool {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {sf : Nat → DY.Bytes} (b : Bool) {p : DY.Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize b) :
    ListCovers pts sf comparseSmallCands (gamma' interp S g p).memo := by
  obtain ⟨ba, _, hba, hser⟩ := bool_serialize_singleton_head b
  rw [hser] at hp; rcases List.mem_singleton.mp hp with rfl
  cases b <;> subst hba <;>
    exact listCovers_subset (fun c hc => by rcases List.mem_singleton.mp hc with rfl; decide) (covers_litBytes rfl).2

private theorem listCovers_comparse_slowNat {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {sf : Nat → DY.Bytes} :
    ∀ (n : Nat) {p : DY.Bytes},
      p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize n →
      ListCovers pts sf comparseSmallCands (gamma' interp S g p).memo
  | 0, _, hp => by rw [slowNat_serialize_zero] at hp; exact listCovers_comparse_bool false hp
  | n + 1, _, hp => by
    rw [slowNat_serialize_succ] at hp
    exact (List.mem_append.mp hp).elim (listCovers_comparse_bool true) (listCovers_comparse_slowNat n)

private theorem listCovers_comparse_slowString {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {sf : Nat → DY.Bytes} {str : String}
    (hstr : str = "alice" ∨ str = "bob") {p : DY.Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.slowString (Bytes := DY.Bytes)).serialize str) :
    ListCovers pts sf comparseSmallCands (gamma' interp S g p).memo := by
  rw [slowString_serialize_eq] at hp
  rcases List.mem_append.mp hp with h1 | h2
  · exact listCovers_comparse_slowNat _ h1
  · rcases List.mem_singleton.mp h2 with rfl
    rcases hstr with rfl | rfl
    · exact listCovers_subset (fun c hc => by rcases List.mem_singleton.mp hc with rfl; decide)
        (covers_litBytes (bs := [0x61#8, 0x6c#8, 0x69#8, 0x63#8, 0x65#8])
          (by simp [String.toUTF8_eq_toByteArray]; decide)).2
    · exact listCovers_subset (fun c hc => by rcases List.mem_singleton.mp hc with rfl; decide)
        (covers_litBytes (bs := [0x62#8, 0x6f#8, 0x62#8])
          (by simp [String.toUTF8_eq_toByteArray]; decide)).2

private theorem listCovers_comparse_uint32 {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {sf : Nat → DY.Bytes} {x : UInt32}
    (hx : x = 0 ∨ x = 1 ∨ x = 2) {p : DY.Bytes}
    (hp : p ∈ (_root_.Comparse.NonExtensibleMessageFormat.uint32 (Bytes := DY.Bytes)).serialize x) :
    ∃ u ∈ u32SmallBytesList,
      CoversTerm interp S g pts sf u [litCand u] p ∧
      ListCovers pts sf comparseSmallCands (gamma' interp S g p).memo := by
  obtain ⟨ba, _, hba, hser⟩ := uint32_serialize_singleton_head x hx
  rw [hser] at hp; rcases List.mem_singleton.mp hp with rfl
  rcases hba with rfl | rfl | rfl | rfl | rfl <;>
    exact ⟨_, by decide, covers_litBytes rfl,
      listCovers_subset (fun c hc => by rcases List.mem_singleton.mp hc with rfl; decide) (covers_litBytes rfl).2⟩

theorem covers_recvTailTerm_0_1 {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {sf : Nat → DY.Bytes}
    (c : DY.Libsignal.TripleRatchet.RecvChain) (hi : c.index = 0) (hr : c.rIdx = 1) :
    ListCovers pts sf comparseSmallCands (gamma' interp S g (recvTailTerm c)).memo ∧
    ∃ u ∈ u32SmallBytesList, gamma interp S g (recvTailTerm c) = u ++ [1#8, 0#8] := by
  unfold recvTailTerm; rw [hi, hr]
  obtain ⟨_, _, _, hu0⟩ := uint32_serialize_singleton_head 0 (Or.inl rfl)
  obtain ⟨_, _, hbat, hbt⟩ := bool_serialize_singleton_head true
  obtain ⟨_, _, hbaf, hbf⟩ := bool_serialize_singleton_head false
  rw [hu0, slowNat_serialize_succ, slowNat_serialize_zero, hbt, hbf]
  simp only [List.cons_append, List.nil_append, concatPrefixes_cons, concatPrefixes_nil]
  obtain ⟨u, hu_mem, hcu, _⟩ := listCovers_comparse_uint32 (interp := interp) (S := S) (g := g)
    (pts := pts) (sf := sf) (x := 0) (Or.inl rfl) (by rw [hu0]; exact List.mem_singleton.mpr rfl)
  subst hbat hbaf
  have hc3 := covers_concat hcu (covers_concat (covers_litBytes (b := ⟨#[1]⟩) rfl)
    (covers_concat (covers_litBytes (b := ⟨#[0]⟩) rfl) (covers_litBytes (b := ByteArray.empty) rfl) rfl) rfl) rfl
  refine ⟨listCovers_subset (fun x hx => ?_) hc3.2, u, hu_mem, hc3.1⟩
  simp only [u32SmallBytesList, List.mem_cons, List.not_mem_nil, or_false] at hu_mem
  rcases hu_mem with rfl | rfl | rfl | rfl | rfl <;>
    (simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx;
     rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)

theorem covers_recvTailTerm_1_2 {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {sf : Nat → DY.Bytes}
    (c : DY.Libsignal.TripleRatchet.RecvChain) (hi : c.index = 1) (hr : c.rIdx = 2) :
    ListCovers pts sf comparseSmallCands (gamma' interp S g (recvTailTerm c)).memo ∧
    ∃ u ∈ u32SmallBytesList, gamma interp S g (recvTailTerm c) = u ++ [1#8, 1#8, 0#8] := by
  unfold recvTailTerm; rw [hi, hr]
  obtain ⟨_, _, _, hu1⟩ := uint32_serialize_singleton_head 1 (Or.inr (Or.inl rfl))
  obtain ⟨_, _, hbat, hbt⟩ := bool_serialize_singleton_head true
  obtain ⟨_, _, hbaf, hbf⟩ := bool_serialize_singleton_head false
  rw [hu1, slowNat_serialize_succ, slowNat_serialize_succ, slowNat_serialize_zero, hbt, hbf]
  simp only [List.cons_append, List.nil_append, concatPrefixes_cons, concatPrefixes_nil]
  obtain ⟨u, hu_mem, hcu, _⟩ := listCovers_comparse_uint32 (interp := interp) (S := S) (g := g)
    (pts := pts) (sf := sf) (x := 1) (Or.inr (Or.inl rfl)) (by rw [hu1]; exact List.mem_singleton.mpr rfl)
  subst hbat hbaf
  have hct : CoversTerm interp S g pts sf [1#8] [litCand [1#8]] (DY.Literal.literalToBytes ⟨#[1]⟩) := covers_litBytes rfl
  have hc4 := covers_concat hcu (covers_concat hct (covers_concat hct
    (covers_concat (covers_litBytes (b := ⟨#[0]⟩) rfl) (covers_litBytes (b := ByteArray.empty) rfl) rfl) rfl) rfl) rfl
  refine ⟨listCovers_subset (fun x hx => ?_) hc4.2, u, hu_mem, hc4.1⟩
  simp only [u32SmallBytesList, List.mem_cons, List.not_mem_nil, or_false] at hu_mem
  rcases hu_mem with rfl | rfl | rfl | rfl | rfl <;>
    (simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx;
     rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)

theorem listCovers_trStateProxyRoots_oneRecv {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {sf : Nat → DY.Bytes}
    (me : DY.Participant) (st : TRState) (c : DY.Libsignal.TripleRatchet.RecvChain)
    {bsMyIk bsPeerIk bsRk bsDhs bsCks bsSid bsSpqr bsCrk bsCck : HwBytes}
    {csMyIk csPeerIk csRk csDhs csCks csSid csSpqr csCrk csCck : List CandEntry}
    (hme : me = "alice" ∨ me = "bob") (hpeer : st.peer = "alice" ∨ st.peer = "bob")
    (hns : st.ns = 0 ∨ st.ns = 1 ∨ st.ns = 2) (hpn : st.pn = 0 ∨ st.pn = 1 ∨ st.pn = 2)
    (hc_idx : c.index = 0 ∨ c.index = 1 ∨ c.index = 2) (hrecv : st.recv = [c])
    (hmyIk : CoversTerm interp S g pts sf bsMyIk csMyIk st.myIk)
    (hpeerIk : CoversTerm interp S g pts sf bsPeerIk csPeerIk st.peerIk)
    (hrk : CoversTerm interp S g pts sf bsRk csRk st.rk)
    (hdhs : CoversTerm interp S g pts sf bsDhs csDhs st.dhs)
    (hcks : CoversTerm interp S g pts sf bsCks csCks st.cks)
    (hsid : CoversTerm interp S g pts sf bsSid csSid st.sid)
    (hspqr : CoversTerm interp S g pts sf bsSpqr csSpqr st.spqr)
    (hcrk : CoversTerm interp S g pts sf bsCrk csCrk c.ratchetKey)
    (hcck : CoversTerm interp S g pts sf bsCck csCck c.chainKey)
    (htail : ListCovers pts sf comparseSmallCands (gamma' interp S g (recvTailTerm c)).memo) :
    ListCovers pts sf
      (csMyIk ++ csPeerIk ++ csRk ++ csDhs ++ csCks ++ csSid ++ csSpqr ++ csCrk ++ csCck ++
        comparseSmallCands)
      ((trStateProxyRoots (⟨me, st⟩ : DY.PersistentLocalState.LocalState TRState)).flatMap
        fun t => (gamma' interp S g t).memo) := fun x hx => by
  let bigCs := csMyIk ++ csPeerIk ++ csRk ++ csDhs ++ csCks ++ csSid ++ csSpqr ++ csCrk ++ csCck ++ comparseSmallCands
  have hsub_comp : ∀ y ∈ comparseSmallCands, y ∈ bigCs := fun _ hy => by simp [bigCs, hy]
  obtain ⟨p, hp, hxp⟩ := List.mem_flatMap.mp hx
  dsimp only [trStateProxyRoots, stateAnchorPair] at hp; rw [hrecv] at hp
  simp only [List.getLast?_singleton, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with (((((((((hb1 | hb2) | hs_me) | hs_peer) | h5) | hu_ns) | hu_pn) | rfl) | hsn_r) | h4) | hrc
  · exact listCovers_subset hsub_comp (listCovers_comparse_bool true hb1) x hxp
  · exact listCovers_subset hsub_comp (listCovers_comparse_bool false hb2) x hxp
  · exact listCovers_subset hsub_comp (listCovers_comparse_slowString hme hs_me) x hxp
  · exact listCovers_subset hsub_comp (listCovers_comparse_slowString hpeer hs_peer) x hxp
  · rcases h5 with rfl | rfl | rfl | rfl | rfl <;>
      · refine listCovers_subset ?_ (by first | exact hmyIk.2 | exact hpeerIk.2 | exact hrk.2 | exact hdhs.2 | exact hcks.2) x hxp
        intro _ h; simp [bigCs, h]
  · exact listCovers_subset hsub_comp (listCovers_comparse_uint32 (interp := interp) (S := S) (g := g) (pts := pts) (sf := sf) hns hu_ns).choose_spec.2.2 x hxp
  · exact listCovers_subset hsub_comp (listCovers_comparse_uint32 (interp := interp) (S := S) (g := g) (pts := pts) (sf := sf) hpn hu_pn).choose_spec.2.2 x hxp
  · exact listCovers_subset (fun _ h => by simp [bigCs, h]) hsid.2 x hxp
  · exact listCovers_subset hsub_comp (listCovers_comparse_slowNat st.rIdx hsn_r) x hxp
  · rcases h4 with rfl | rfl | rfl | rfl
    · exact listCovers_subset (fun _ h => by simp [bigCs, h]) hspqr.2 x hxp
    · exact listCovers_subset (fun y hy => hsub_comp y (by rcases List.mem_singleton.mp hy with rfl; decide)) (covers_litBytes (b := ByteArray.empty) rfl).2 x hxp
    · exact listCovers_subset (fun _ h => by simp [bigCs, h]) hcck.2 x hxp
    · exact listCovers_subset hsub_comp htail x hxp
  · rcases hrc with ((rfl | rfl) | hu_ci) | hsn_cr
    · exact listCovers_subset (fun _ h => by simp [bigCs, h]) hcrk.2 x hxp
    · exact listCovers_subset (fun _ h => by simp [bigCs, h]) hcck.2 x hxp
    · exact listCovers_subset hsub_comp (listCovers_comparse_uint32 (interp := interp) (S := S) (g := g) (pts := pts) (sf := sf) hc_idx hu_ci).choose_spec.2.2 x hxp
    · exact listCovers_subset hsub_comp (listCovers_comparse_slowNat c.rIdx hsn_cr) x hxp

theorem covers_msgKeys {interp : ExternInterpretation} {S : OpaqueSymbolSemantics} {g : Ghost}
    {pts : List DY.Bytes} {sf : Nat → DY.Bytes} (hReal : RealPrimsMatch interp)
    {tPrk tCk tMk tIv : Nat} {bsSalt bsSeed bsPrk bsCk bsMk bsIv : HwBytes}
    {csSalt csSeed : List CandEntry} {salt seed : DY.Bytes}
    (hsalt : CoversTerm interp S g pts sf bsSalt csSalt salt)
    (hseed : CoversTerm interp S g pts sf bsSeed csSeed seed)
    (hprk : hmacSha256Fast bsSalt bsSeed = bsPrk)
    (hck : hkdfBlock1Fast bsPrk infoMessageKeysBytes = bsCk)
    (hmk : hkdfBlock2Fast bsPrk infoMessageKeysBytes = bsMk)
    (hiv : hkdfBlock3Fast bsPrk infoMessageKeysBytes = bsIv)
    (hsPrk : tPrk ≠ 0 → (gamma' interp S g (hmac salt seed)).shape = sf tPrk)
    (hsCk : tCk ≠ 0 → (gamma' interp S g (trMsgKeys salt seed).cipherKey).shape = sf tCk)
    (hsMk : tMk ≠ 0 → (gamma' interp S g (trMsgKeys salt seed).macKey).shape = sf tMk)
    (hsIv : tIv ≠ 0 → (gamma' interp S g (trMsgKeys salt seed).iv).shape = sf tIv) :
    let csPrk := aiCand tPrk bsPrk :: (csSalt ++ csSeed)
    let csInfo := [litCand infoMessageKeysBytes]
    let cs1 := [litCand [1#8]]
    let cs2 := [litCand [2#8]]
    let cs3 := [litCand [3#8]]
    let csCat1 := litCand (infoMessageKeysBytes ++ [1#8]) :: (csInfo ++ cs1)
    let csCk := aiCand tCk bsCk :: (csPrk ++ csCat1)
    let csCat2a := litCand (infoMessageKeysBytes ++ [2#8]) :: (csInfo ++ cs2)
    let csCat2 := litCand (bsCk ++ (infoMessageKeysBytes ++ [2#8])) :: (csCk ++ csCat2a)
    let csMk := aiCand tMk bsMk :: (csPrk ++ csCat2)
    let csCat3a := litCand (infoMessageKeysBytes ++ [3#8]) :: (csInfo ++ cs3)
    let csCat3 := litCand (bsMk ++ (infoMessageKeysBytes ++ [3#8])) :: (csMk ++ csCat3a)
    let csIv := aiCand tIv bsIv :: (csPrk ++ csCat3)
    CoversTerm interp S g pts sf bsCk csCk (trMsgKeys salt seed).cipherKey ∧
    CoversTerm interp S g pts sf bsMk csMk (trMsgKeys salt seed).macKey ∧
    CoversTerm interp S g pts sf bsIv csIv (trMsgKeys salt seed).iv := by
  intro csPrk csInfo cs1 cs2 cs3 csCat1 csCk csCat2a csCat2 csMk csCat3a csCat3 csIv
  have hcPrk : CoversTerm interp S g pts sf bsPrk csPrk (hmac salt seed) := covers_kdf hReal hsalt hseed hprk hsPrk
  have hcInfo : CoversTerm interp S g pts sf infoMessageKeysBytes csInfo (lit "WhisperMessageKeys") :=
    covers_litBytes ofByteArray_info_labels.2.2
  have hcCk : CoversTerm interp S g pts sf bsCk csCk (trMsgKeys salt seed).cipherKey :=
    covers_kdf hReal hcPrk (covers_concat hcInfo (covers_litBytes (bs := [1#8]) (b := ByteArray.mk #[1]) (by decide)) rfl) hck hsCk
  have hcMk : CoversTerm interp S g pts sf bsMk csMk (trMsgKeys salt seed).macKey :=
    covers_kdf hReal hcPrk (covers_concat hcCk (covers_concat hcInfo (covers_litBytes (bs := [2#8]) (b := ByteArray.mk #[2]) (by decide)) rfl) rfl)
      (by unfold hkdfBlock2Fast at hmk; rwa [forceListBV8_eq, hck] at hmk) hsMk
  have hcIv : CoversTerm interp S g pts sf bsIv csIv (trMsgKeys salt seed).iv :=
    covers_kdf hReal hcPrk (covers_concat hcMk (covers_concat hcInfo (covers_litBytes (bs := [3#8]) (b := ByteArray.mk #[3]) (by decide)) rfl) rfl)
      (by unfold hkdfBlock3Fast at hiv; rwa [forceListBV8_eq, hmk] at hiv) hsIv
  exact ⟨hcCk, hcMk, hcIv⟩

/-! ## 4. Clean 2-Call Explanation (`explains_clean2_real`) & `xClean_mem_real` -/

private def initCoinsPieces : List HwBytes :=
  [ek0Bytes] ++ ((List.range 32).map fun j => (coins0Bytes.drop (32 + 4 * j)).take 4) ++ [dhsA0Bytes]

private theorem initCoinsPieces_spec :
    initCoinsPieces.all (· != []) = true ∧ initCoinsPieces.flatten = coins0Bytes ∧
    ((List.range 32).all fun j =>
      let p := (coins0Bytes.drop (32 + 4 * j)).take 4
      (p.length == 4) && (p.head? == ent0Bytes[j]?)) = true := by
  dsimp only [initCoinsPieces, ek0Bytes, coins0Bytes, dhsA0Bytes, ent0Bytes]
  simp only [leBytes_eq_leBytesFast]; decide +kernel

private theorem setupTr4_net_at_real (i : Nat) :
    ((b1_setupTr4 "alice" "bob").at? i : Option DY.Network.ExecEntryT) =
    if i = 21 then some (b1_NetE (DY.Signature.sign (randTerm 5 32) (randTerm 17 64) (encodeKEM (DY.PQKem.kemPk (randTerm 16 64)))))
    else if i = 20 then some (b1_NetE (DY.PQKem.kemPk (randTerm 16 64)))
    else if i = 15 then some (b1_NetE (DY.Signature.sign (randTerm 5 32) (randTerm 11 64) (encodeEC (dhPk (randTerm 10 32)))))
    else if i = 14 then some (b1_NetE (dhPk (randTerm 10 32)))
    else if i = 8 then some (b1_NetE (DY.Signature.vk (randTerm 5 32)))
    else if i = 7 then some (b1_NetE (dhPk (randTerm 5 32)))
    else if i = 3 then some (b1_NetE (DY.Signature.vk (randTerm 0 32)))
    else if i = 2 then some (b1_NetE (dhPk (randTerm 0 32)))
    else none := by
  unfold b1_setupTr4 b1_setupTr3 b1_setupTr2 b1_setupTr1 b1_RndE b1_NetE b1_EvE b1_StE
  repeat first | rw [at?_append_other_eq (E₂ := DY.Network.ExecEntryT) rfl] | rw [at?_append_same_eq (fun _ => rfl)]
  rw [at?_nil_eq]; simp only [length_append_eq, DY.Trace.length_eq_1]

structure HandshakeBundle (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (pts : List DY.Bytes) (sf : Nat → DY.Bytes) where
  csEk : List CandEntry
  csCtKem : List CandEntry
  csRk0 : List CandEntry
  csCk0 : List CandEntry
  csPqr : List CandEntry
  csRk1 : List CandEntry
  csCksA0 : List CandEntry
  csSeedA0 : List CandEntry
  csCksA1 : List CandEntry
  csIk0s : List CandEntry
  csIk1s : List CandEntry
  csPk2 : List CandEntry
  csPk4 : List CandEntry
  csDhsA : List CandEntry
  csKey0 : List CandEntry
  csStA0Spqr : List CandEntry
  csStA1Spqr : List CandEntry
  csPqMsg1 : List CandEntry
  csOut1 : List CandEntry
  csWire1 : List CandEntry
  csCt1 : List CandEntry
  csMac1 : List CandEntry
  csCk1 : List CandEntry
  csMk1 : List CandEntry
  csIv1 : List CandEntry
  csZCk1 : List CandEntry
  csZMk1 : List CandEntry
  csZIv1 : List CandEntry
  csZMac1 : List CandEntry
  cEk : CoversTerm interp S gClean pts sf (compPubOfIdx 3) csEk o1Pure.ek
  cCtKem : CoversTerm interp S gClean pts sf kyberCt0Bytes csCtKem o1Pure.ct
  cRk0 : CoversTerm interp S gClean pts sf rk0Bytes csRk0 o1Pure.keys.rk
  cCk0 : CoversTerm interp S gClean pts sf ck0Bytes csCk0 o1Pure.keys.ck
  cPqr : CoversTerm interp S gClean pts sf pqrBytes csPqr o1Pure.keys.pqr
  cRk1 : CoversTerm interp S gClean pts sf rk1Bytes csRk1 stA0Pure.rk
  cCksA0 : CoversTerm interp S gClean pts sf cksA0Bytes csCksA0 stA0Pure.cks
  cSeedA0 : CoversTerm interp S gClean pts sf seedA0Bytes csSeedA0 (kdfCk stA0Pure.cks).2
  cCksA1 : CoversTerm interp S gClean pts sf Defs.cksA1Bytes csCksA1 (stA1Pure 64).cks
  cIk0s : CoversTerm interp S gClean pts sf (ecKey (compPubOfIdx 0)) csIk0s stA0Pure.myIk
  cIk1s : CoversTerm interp S gClean pts sf (ecKey (compPubOfIdx 1)) csIk1s stA0Pure.peerIk
  cPk2 : CoversTerm interp S gClean pts sf (compPubOfIdx 2) csPk2 (dhPk (tRnd 10 32))
  cPk4 : CoversTerm interp S gClean pts sf (compPubOfIdx 4) csPk4 (dhPk (tRnd 24 32))
  cDhsA : CoversTerm interp S gClean pts sf dhsA0Bytes csDhsA HonestSession.dhsA
  cKey0 : CoversTerm interp S gClean pts sf salt1Bytes csKey0 key0Pure
  cStA0Spqr : CoversTerm interp S gClean pts sf spqrStA0Bytes csStA0Spqr stA0Pure.spqr
  cStA1Spqr : CoversTerm interp S gClean pts sf spqrStA1Bytes csStA1Spqr (stA1Pure 64).spqr
  cPqMsg1 : CoversTerm interp S gClean pts sf pqMsg1Bytes csPqMsg1 (pqMsg1Pure 64)
  cOut1 : CoversTerm interp S gClean pts sf Defs.msg1M2Bytes csOut1 (encMsg1Pure 64)
  cWire1 : CoversTerm interp S gClean pts sf wire1M2Bytes csWire1 (encSig1Pure 64).2.wire
  cCt1 : CoversTerm interp S gClean pts sf ct1M2Bytes csCt1 (encSig1Pure 64).2.ciphertext
  cMac1 : CoversTerm interp S gClean pts sf mac1M2Bytes csMac1 (encSig1Pure 64).2.mac
  cCk1 : CoversTerm interp S gClean pts sf encKey1Bytes csCk1 (trMsgKeys key0Pure (kdfCk stA0Pure.cks).2).cipherKey
  cMk1 : CoversTerm interp S gClean pts sf macKey1Bytes csMk1 (trMsgKeys key0Pure (kdfCk stA0Pure.cks).2).macKey
  cIv1 : CoversTerm interp S gClean pts sf ivBlock1Bytes csIv1 (trMsgKeys key0Pure (kdfCk stA0Pure.cks).2).iv
  cZCk1 : CoversTerm interp S gClean pts sf encKeyZ1Bytes csZCk1 (trMsgKeys DY.Spqr.zeroKey (kdfCk stA0Pure.cks).2).cipherKey
  cZMk1 : CoversTerm interp S gClean pts sf macKeyZ1Bytes csZMk1 (trMsgKeys DY.Spqr.zeroKey (kdfCk stA0Pure.cks).2).macKey
  cZIv1 : CoversTerm interp S gClean pts sf ivBlockZ1Bytes csZIv1 (trMsgKeys DY.Spqr.zeroKey (kdfCk stA0Pure.cks).2).iv
  cZMac1 : CoversTerm interp S gClean pts sf macZ1Bytes csZMac1
    (computeMac (trMsgKeys DY.Spqr.zeroKey (kdfCk stA0Pure.cks).2).macKey stA0Pure.myIk stA0Pure.peerIk (encSig1Pure 64).2.wire)

theorem shape_tRnd_eq {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {sf : Nat → DY.Bytes} {ts sz tag : Nat} (hsz : sz ≠ 0)
    (h : (gamma' interp S g (tRnd ts sz)).shape = sf tag) : randTerm ts sz = sf tag := by
  change (gamma' interp S g (randTerm ts sz)).shape = sf tag at h
  rwa [gamma'_randTerm_nz interp S g hsz] at h

theorem covers_pts_nil {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {sf : Nat → DY.Bytes} {bs : HwBytes}
    {cs : List CandEntry} {t : DY.Bytes} (h : CoversTerm interp S g pts sf bs cs t) :
    CoversTerm interp S g (pts ++ []) sf bs cs t := by rwa [List.append_nil]

theorem listCovers_flatMap_nil (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (pts : List DY.Bytes) (sf : Nat → DY.Bytes) :
    ListCovers pts sf [] (([] : List DY.Bytes).flatMap fun x => (gamma' interp S g x).memo) :=
  listCovers_nil pts sf []

theorem listCovers_flatMap_cons {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {sf : Nat → DY.Bytes}
    {bs : HwBytes} {cs1 cs2 : List CandEntry} {t : DY.Bytes} {ts : List DY.Bytes}
    (h1 : CoversTerm interp S g pts sf bs cs1 t)
    (h2 : ListCovers pts sf cs2 (ts.flatMap fun x => (gamma' interp S g x).memo)) :
    ListCovers pts sf (cs1 ++ cs2) ((t :: ts).flatMap fun x => (gamma' interp S g x).memo) := by
  simp only [List.flatMap_cons]; exact listCovers_append h1.2 h2

theorem listCovers_of_eq {pts : List DY.Bytes} {sf : Nat → DY.Bytes} {cs : List CandEntry}
    {xs ys : List (DY.Bytes × DY.Bytes × HwBytes)}
    (h : ListCovers pts sf cs xs) (heq : ys = xs) : ListCovers pts sf cs ys := heq ▸ h

set_option maxHeartbeats 2000000 in
@[expose] noncomputable def mkHandshakeBundle {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {pts : List DY.Bytes} {aiList : List DY.Bytes}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S) (hkpk : S.kemPk (fillFresh 16 64) = setup.kyberPk)
    (hpt31 : tRnd 31 32 ∈ pts) (hai : aiTerms24.IsPrefix aiList) :
    HandshakeBundle interp S pts (shapeFnOf interp S gClean aiList) := by
  let sf := shapeFnOf interp S gClean aiList
  have hget : ∀ (k : Nat) (hk : k < aiTerms24.length),
      (k + 1 ≠ 0 → (gamma' interp S gClean (aiTerms24[k]'hk)).shape = sf (k + 1)) := fun k hk _ => by
    obtain ⟨_, h_eq⟩ := hai; unfold sf shapeFnOf
    rw [Nat.add_sub_cancel, ← h_eq, List.getElem?_append_left hk, List.getElem?_eq_getElem hk]
  have hr0 := covers_rand_nz (interp := interp) (S := S) (g := gClean) (pts := pts) (sf := sf)
    (tag := 1) (isPt := false) (by decide) gClean_σ_facts.1 (fun _ => shape_tRnd_eq (by decide) (hget 0 (by decide) (by decide))) (fun h => Bool.noConfusion h)
  have hr5 := covers_rand_nz (interp := interp) (S := S) (g := gClean) (pts := pts) (sf := sf)
    (tag := 2) (isPt := false) (by decide) gClean_σ_facts.2.1 (fun _ => shape_tRnd_eq (by decide) (hget 1 (by decide) (by decide))) (fun h => Bool.noConfusion h)
  have hr10 := covers_rand_nz (interp := interp) (S := S) (g := gClean) (pts := pts) (sf := sf)
    (tag := 3) (isPt := false) (by decide) gClean_σ_facts.2.2.1 (fun _ => shape_tRnd_eq (by decide) (hget 2 (by decide) (by decide))) (fun h => Bool.noConfusion h)
  have hr16 := covers_rand_nz (interp := interp) (S := S) (g := gClean) (pts := pts) (sf := sf)
    (tag := 4) (isPt := false) (by decide) gClean_σ_facts.2.2.2.2.1 (fun _ => shape_tRnd_eq (by decide) (hget 3 (by decide) (by decide))) (fun h => Bool.noConfusion h)
  have hr22 := covers_rand_nz (interp := interp) (S := S) (g := gClean) (pts := pts) (sf := sf)
    (tag := 5) (isPt := false) (by decide) gClean_σ_facts.2.2.2.2.2.2.1 (fun _ => shape_tRnd_eq (by decide) (hget 4 (by decide) (by decide))) (fun h => Bool.noConfusion h)
  have hr23 := covers_rand_nz (interp := interp) (S := S) (g := gClean) (pts := pts) (sf := sf)
    (tag := 6) (isPt := false) (by decide) gClean_σ_facts.2.2.2.2.2.2.2.1 (fun _ => shape_tRnd_eq (by decide) (hget 5 (by decide) (by decide))) (fun h => Bool.noConfusion h)
  have hr24 := covers_rand_nz (interp := interp) (S := S) (g := gClean) (pts := pts) (sf := sf)
    (tag := 7) (isPt := false) (by decide) gClean_σ_facts.2.2.2.2.2.2.2.2.1 (fun _ => shape_tRnd_eq (by decide) (hget 6 (by decide) (by decide))) (fun h => Bool.noConfusion h)
  have hr31 := covers_rand_nz (interp := interp) (S := S) (g := gClean) (pts := pts) (sf := sf)
    (tag := 8) (isPt := true) (by decide) gClean_σ_facts.2.2.2.2.2.2.2.2.2.1 (fun _ => shape_tRnd_eq (by decide) (hget 7 (by decide) (by decide))) (fun _ => hpt31)
  have hr32 := covers_rand_nz (interp := interp) (S := S) (g := gClean) (pts := pts) (sf := sf)
    (tag := 9) (isPt := false) (by decide) gClean_σ_facts.2.2.2.2.2.2.2.2.2.2.1 (fun _ => shape_tRnd_eq (by decide) (hget 8 (by decide) (by decide))) (fun h => Bool.noConfusion h)
  have hpk0 := covers_dhPk hReal hr0 coins_slice_props.2.2.2.2.2.2.2.2.2.2.2.1 x25519_pub_facts.1 (hget 11 (by decide))
  have hpk1 := covers_dhPk hReal hr5 coins_slice_props.2.2.2.2.2.2.2.2.2.2.2.2.1 x25519_pub_facts.2.1 (hget 12 (by decide))
  have hpk2 := covers_dhPk hReal hr10 coins_slice_props.2.2.2.2.2.2.2.2.2.2.2.2.2 x25519_pub_facts.2.2.1 (hget 13 (by decide))
  have hpk3 := covers_dhPk hReal hr22 coins_slice_props.2.2.2.2.2.2.2.2.1 x25519_pub_facts.2.2.2.1 (hget 14 (by decide))
  have hpk4 := covers_dhPk hReal hr24 coins_slice_props.2.2.2.2.2.2.2.2.2.2.1 x25519_pub_facts.2.2.2.2.1 (hget 15 (by decide))
  have hdh20 := covers_agree_dhPk hc hReal hr0 hr10 coins_slice_props.2.2.2.2.2.2.2.2.2.2.2.1 coins_slice_props.2.2.2.2.2.2.2.2.2.2.2.2.2
    x25519_pub_facts.1 x25519_pub_facts.2.2.1 x25519_dh_comm_facts.2.1 (hget 17 (by decide)) (hget 11 (by decide)) (hget 13 (by decide))
  have hdh13 := covers_agree_dhPk hc hReal hr22 hr5 coins_slice_props.2.2.2.2.2.2.2.2.1 coins_slice_props.2.2.2.2.2.2.2.2.2.2.2.2.1
    x25519_pub_facts.2.2.2.1 x25519_pub_facts.2.1 x25519_dh_comm_facts.2.2.2.2.2.1 (hget 18 (by decide)) (hget 14 (by decide)) (hget 12 (by decide))
  have hdh23 := covers_agree_dhPk hc hReal hr22 hr10 coins_slice_props.2.2.2.2.2.2.2.2.1 coins_slice_props.2.2.2.2.2.2.2.2.2.2.2.2.2
    x25519_pub_facts.2.2.2.1 x25519_pub_facts.2.2.1 x25519_dh_comm_facts.2.2.2.2.2.2.2.2.2.1 (hget 19 (by decide)) (hget 14 (by decide)) (hget 13 (by decide))
  have hdh24 := covers_agree_dhPk hc hReal hr24 hr10 coins_slice_props.2.2.2.2.2.2.2.2.2.2.1 coins_slice_props.2.2.2.2.2.2.2.2.2.2.2.2.2
    x25519_pub_facts.2.2.2.2.1 x25519_pub_facts.2.2.1 x25519_dh_comm_facts.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (hget 20 (by decide)) (hget 15 (by decide)) (hget 13 (by decide))
  have hkemPk := covers_kemPk hr16 hkpk
  have hctKem := covers_kemEncap_fst hReal hkemPk hr23 kyber_lengths_7003.1 kyber_lengths_7003.2.2.1 kyber_encaps_7003 (hget 23 (by decide))
  have hssKem := covers_kemEncap_snd hReal hkemPk hr23 kyber_lengths_7003.1 kyber_lengths_7003.2.2.1 kyber_encaps_7003 (hget 24 (by decide))
  have hdisc := covers_litBytes (interp := interp) (S := S) (g := gClean) (pts := pts) (sf := sf) (bs := List.replicate 32 0xff#8) (b := ⟨Array.replicate 32 0xFF⟩) (by decide)
  have hikm : CoversTerm interp S gClean pts sf (List.replicate 32 0xff#8 ++ dh20Bytes ++ dh13Bytes ++ dh23Bytes ++ kyberSs0Bytes) _ _ :=
    covers_concat hdisc (covers_concat hdh20 (covers_concat hdh13 (covers_concat hdh23 hssKem rfl) rfl) rfl) (by simp [List.append_assoc])
  have hzSalt := covers_litBytes (interp := interp) (S := S) (g := gClean) (pts := pts) (sf := sf) (bs := List.replicate 32 0#8) (b := ⟨Array.replicate 32 0⟩) (by decide)
  have hprk0 := covers_kdf hReal hzSalt hikm pqxdh_kdf_facts_real.1 (hget 25 (by decide))
  have hlPq := covers_litBytes (interp := interp) (S := S) (g := gClean) (pts := pts) (sf := sf) ofByteArray_info_labels.1
  have hl1 := covers_litBytes (interp := interp) (S := S) (g := gClean) (pts := pts) (sf := sf) (bs := [1#8]) (b := ⟨#[1]⟩) (by decide)
  have hl2 := covers_litBytes (interp := interp) (S := S) (g := gClean) (pts := pts) (sf := sf) (bs := [2#8]) (b := ⟨#[2]⟩) (by decide)
  have hl3 := covers_litBytes (interp := interp) (S := S) (g := gClean) (pts := pts) (sf := sf) (bs := [3#8]) (b := ⟨#[3]⟩) (by decide)
  have hrk0 := covers_kdf hReal hprk0 (covers_concat hlPq hl1 rfl) pqxdh_kdf_facts_real.2.1 (hget 26 (by decide))
  have hck0 : CoversTerm interp S gClean pts sf ck0Bytes _ o1Pure.keys.ck :=
    covers_kdf hReal hprk0 (covers_concat hrk0 (covers_concat hlPq hl2 rfl) rfl)
      (by have h := pqxdh_kdf_facts_real.2.2.1; unfold hkdfBlock2Fast at h; rwa [forceListBV8_eq, pqxdh_kdf_facts_real.2.1] at h) (hget 27 (by decide))
  have hpqr : CoversTerm interp S gClean pts sf pqrBytes _ o1Pure.keys.pqr :=
    covers_kdf hReal hprk0 (covers_concat hck0 (covers_concat hlPq hl3 rfl) rfl)
      (by have h := pqxdh_kdf_facts_real.2.2.2; unfold hkdfBlock3Fast at h; rwa [forceListBV8_eq, pqxdh_kdf_facts_real.2.2.1] at h) (hget 28 (by decide))
  have hprkA1 := covers_kdf hReal hrk0 hdh24 ratchet_a_facts_real.1 (hget 29 (by decide))
  have hlRat := covers_litBytes (interp := interp) (S := S) (g := gClean) (pts := pts) (sf := sf) ofByteArray_info_labels.2.1
  have hrk1 := covers_kdf hReal hprkA1 (covers_concat hlRat hl1 rfl) ratchet_a_facts_real.2.1 (hget 30 (by decide))
  have hcksA0 : CoversTerm interp S gClean pts sf cksA0Bytes _ stA0Pure.cks :=
    covers_kdf hReal hprkA1 (covers_concat hrk1 (covers_concat hlRat hl2 rfl) rfl)
      (by have h := ratchet_a_facts_real.2.2.1; unfold hkdfBlock2Fast at h; rwa [forceListBV8_eq, ratchet_a_facts_real.2.1] at h) (hget 31 (by decide))
  have hseedA0 := covers_kdf hReal hcksA0 hl1 ratchet_a_facts_real.2.2.2.1 (hget 32 (by decide))
  have hcksA1 := covers_kdf hReal hcksA0 hl2 ratchet_a_facts_real.2.2.2.2.1 (hget 33 (by decide))
  have hl5 := covers_litBytes (interp := interp) (S := S) (g := gClean) (pts := pts) (sf := sf) (bs := [5#8]) (b := ⟨#[5]⟩) (by decide)
  have hik0s := covers_concat hl5 hpk0 rfl; have hik1s := covers_concat hl5 hpk1 rfl
  have hlA2B := covers_litBytes (interp := interp) (S := S) (g := gClean) (pts := pts) (sf := sf) (bs := [0#8]) (b := ⟨#[0]⟩) (by decide)
  have hlIdx1 := covers_litBytes (interp := interp) (S := S) (g := gClean) (pts := pts) (sf := sf) (bs := [1#8, 0#8, 0#8, 0#8]) (b := ⟨#[1, 0, 0, 0]⟩) (by decide)
  have hstA0Spqr := covers_spqrInit hSpqr hpqr hlA2B spqr_init_facts.1
  have hkey0 : CoversTerm interp S gClean pts sf salt1Bytes _ key0Pure :=
    covers_spqrChainKey (bsOut := salt1Bytes) hSpqr hpqr hlA2B hlIdx1 (by rw [spqr_call1_facts.1]; decide +kernel)
  have hstA1Spqr : CoversTerm interp S gClean pts sf spqrStA1Bytes _ (stA1Pure 64).spqr :=
    covers_spqrSendState hSpqr hstA0Spqr hr32 spqr_call1_facts.2.1 spqr_call1_facts.2.2.2.1
  have hpqMsg1 : CoversTerm interp S gClean pts sf pqMsg1Bytes _ (pqMsg1Pure 64) :=
    covers_spqrSendMsg hSpqr hstA0Spqr hr32 spqr_call1_facts.2.1 spqr_call1_facts.2.2.2.2.2
  obtain ⟨hCk1, hMk1, hIv1⟩ := covers_msgKeys hReal hkey0 hseedA0
    ratchet_a_facts_real.2.2.2.2.2.1 ratchet_a_facts_real.2.2.2.2.2.2.1
    ratchet_a_facts_real.2.2.2.2.2.2.2.1 ratchet_a_facts_real.2.2.2.2.2.2.2.2.1
    (hget 34 (by decide)) (hget 35 (by decide)) (hget 36 (by decide)) (hget 37 (by decide))
  have hCt1 : CoversTerm interp S gClean pts sf ct1M2Bytes _ (encSig1Pure 64).2.ciphertext :=
    covers_symEnc hReal hCk1 hIv1 hr31 (by decide) (by decide)
      (by unfold aesCbcEncryptFast; rw [forceListBV8_eq, forceListBV8_eq, ratchet_a_facts_real.2.2.2.2.2.2.2.2.2.1]
          have h := ratchet_a_facts_real.2.2.2.2.2.2.2.2.2.2.1
          unfold aesCbcEncryptFast at h; rw [forceListBV8_eq, forceListBV8_eq] at h
          rwa [(by decide : iv1Bytes.take 16 = iv1Bytes)] at h) (hget 38 (by decide))
  have hWire1 := covers_trWire (v := 4) (c := 0) (pc := 0) (ev := canonicalVariation) (bsW := wire1M2Bytes)
    hpk4 hCt1 hpqMsg1 (by
      have haddr : gClean.addr (encSig1Pure 64).2.wire = addr1Bytes := by
        dsimp only [gClean, gClean7003, encSig1Pure, encSig, trHonestWireMsg, stA0Pure, Runs.aliceSt]
        erw [isAliceWire_tTrW_dhPk_rnd]; rfl
      exact haddr ▸ Defs.trWireBytes_m2_1_eq)
  have hMi1 := covers_concat hik0s (covers_concat hik1s hWire1 rfl) rfl
  have hMac1 : CoversTerm interp S gClean pts sf mac1M2Bytes _ (encSig1Pure 64).2.mac :=
    covers_trunc8 (covers_kdf hReal hMk1 hMi1 rfl (hget 39 (by decide)))
      ratchet_a_facts_real.2.2.2.2.2.2.2.2.2.2.2.2 (hget 40 (by decide))
  have hOut1 : CoversTerm interp S gClean pts sf Defs.msg1M2Bytes _ (encMsg1Pure 64) :=
    covers_concat hWire1 hMac1 (by decide +kernel)
  obtain ⟨hZCk1, hZMk1, hZIv1⟩ := covers_msgKeys hReal hzSalt hseedA0 rfl rfl rfl rfl
    (hget 41 (by decide)) (hget 42 (by decide)) (hget 43 (by decide)) (hget 44 (by decide))
  have hZMac1 := covers_trunc8 (covers_kdf hReal hZMk1 hMi1 rfl (hget 45 (by decide))) rfl (hget 46 (by decide))
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    hpk3, hctKem, hrk0, hck0, hpqr, hrk1, hcksA0, hseedA0, hcksA1, hik0s, hik1s, hpk2, hpk4, hr24,
    hkey0, hstA0Spqr, hstA1Spqr, hpqMsg1, hOut1, hWire1, hCt1, hMac1, hCk1, hMk1, hIv1,
    hZCk1, hZMk1, hZIv1, hZMac1⟩

attribute [local irreducible] DY.Libsignal.Composed.Refinement.leBytes Symbolic.BugInjection.natBytes

theorem runMatches_clean0_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} (hFits : CliSetupMatchesRealPinned setup iw r)
    (hSpqr : RealSpqrMatch S) (hgc : GhostAndSemMatchSetup iw.1 r S gClean)
    (hkpk : S.kemPk (fillFresh 16 64) = setup.kyberPk) :
    RunMatches iw.1 r S gClean (setupTrace r) (m0Of false) ev0
      (stepView (m0Of false) HonestSession.t4 false) none := by
  let interp := iw.1
  have hb := mkHandshakeBundle hFits.1.2.1 hFits.1.2.2 hSpqr hkpk (pts := [tRnd 31 32]) (aiList := aiTerms24)
    List.mem_cons_self ⟨[], List.append_nil _⟩
  have hwf := hFits.1.1.1; have ha := hFits.2.2.1; have hbob := hFits.2.2.2; have hopk := hFits.1.1.2.1
  have hst_eq := setupTrace_eq_t4 ha hbob hopk
  have ht4_b1 : HonestSession.t4 = b1_setupTr4 "alice" "bob" :=
    setupTrace_false_eq.symm.trans (Symbolic.Swarm.CREF.b1_setupTrace_eq r0 (by decide))
  have hrec_eq : received HonestSession.t4 [14, 15, 20, 21] =
      [dhPk (tRnd 10 32), setupPublic r 5, setupPublic r 6, setupPublic r 7] := by
    rw [ht4_b1, b1_setupPublic_5 r hwf.1, b1_setupPublic_6 r hwf.1, b1_setupPublic_7 r hwf.1]
    simp only [received, List.filterMap_cons, List.filterMap_nil, getMessageSentAt_eq_at?,
      setupTr4_net_at_real, b1_NetE, tRnd, randTerm]; rfl
  let inp0 : VisEntry := ⟨.recv, [dhPk (tRnd 10 32), setupPublic r 5, setupPublic r 6, setupPublic r 7], .bundle, none⟩
  let drs0 : List VisEntry := [rngEntry (randTerm 22 32)] ++ kyberCoinEntries (randTerm 23 32) ++
    [{ rngEntry HonestSession.dhsA with anchor := eventIdx isAliceDone HonestSession.t4 HonestSession.t5 }]
  have hvis0 : stepView (m0Of false) HonestSession.t4 false = inp0 :: (drs0 ++ []) := by
    rw [vis_m0_false, List.append_nil]; unfold visStep; rw [exposures_t4_t5, List.append_nil]
    simp only [m0Of, Bool.false_eq_true, ↓reduceIte, DY.Libsignal.Composed.Refinement.aliceVis,
      HonestSession.bh1, Option.toList, List.append_nil]
    rw [hrec_eq, show (newRandoms HonestSession.t4 HonestSession.t5).map (·.1) =
      [randTerm 22 32, randTerm 23 32, HonestSession.dhsA] by rw [newRandoms_t4_t5]; rfl]; rfl
  refine ⟨rfl, rfl, trivial, hbob.symm, by rw [hst_eq]; exact m0_ok_false, ⟨out0Raw, rfl⟩,
    by rw [hst_eq, vis_m0_false (runWrapped ev0), vis_m0_false false],
    inp0, drs0, [], hvis0, ?_, ?_, by dsimp only [OutputsMatch, ev0]; rw [out0Raw_eq]; rfl, trivial, fun _ _ => trivial⟩
  · refine ⟨rfl, ?_, by dsimp only [ev0]; rw [bun0Raw_eq]; exact bun0_props.2.1⟩
    dsimp only [ev0]; rw [bun0Raw_eq]
    refine ⟨bun0_props.1, by rw [hb.cPk2.1]; exact bun0_props.2.2.2.1,
      by change _ = gamma interp S gClean r.spkSigTerm; rw [(hgc.2.1 r.spkSigTerm (by simp)).trans hFits.1.1.2.2.2.2.2.2.2.2.2.1]; exact bun0_props.2.2.2.2.1,
      by change _ = DY.Libsignal.Composed.Refinement.kyberKey (gamma interp S gClean r.pqpkPubTerm); rw [(hgc.2.1 r.pqpkPubTerm (by simp)).trans hFits.1.1.2.2.2.2.2.2.2.2.2.2.1]; exact bun0_props.2.2.2.2.2.1,
      by change _ = gamma interp S gClean r.pqpkSigTerm; rw [(hgc.2.1 r.pqpkSigTerm (by simp)).trans hFits.1.1.2.2.2.2.2.2.2.2.2.2.2.1]; exact bun0_props.2.2.2.2.2.2.1⟩
  · refine ⟨initCoinsPieces, fun p hp => bne_iff_ne.mp (List.all_eq_true.mp initCoinsPieces_spec.1 p hp),
      by dsimp only [ev0]; rw [coins0Raw_eq, initCoinsPieces_spec.2.1], ?_⟩
    refine forall₂_append (forall₂_append (.cons ⟨rfl, ?_⟩ .nil) ?_) (.cons ⟨rfl, ?_⟩ .nil)
    · dsimp only [rngEntry, List.map]; rw [gamma_randTerm_nz interp S gClean (by decide), gClean_σ_facts.2.2.2.2.2.2.1]
    · have hr23 : gamma interp S gClean (randTerm 23 32) = ent0Bytes := by
        rw [gamma_randTerm_nz interp S gClean (by decide), gClean_σ_facts.2.2.2.2.2.2.2.1]
      unfold kyberCoinEntries; rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff, List.forall₂_same]
      intro j hj; have hok := List.all_eq_true.mp initCoinsPieces_spec.2.2 j hj
      simp only [Bool.and_eq_true, beq_iff_eq] at hok
      exact ⟨rfl, hok.1, randTerm 23 32, rfl, hr23 ▸ coins_slice_props.2.2.2.2.2.2.2.2.2.1, hr23 ▸ hok.2⟩
    · dsimp only [rngEntry, List.map]; rw [hb.cDhsA.1]

theorem runMatches_clean1_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} (hFits : CliSetupMatchesRealPinned setup iw r)
    (hSpqr : RealSpqrMatch S) (hkpk : S.kemPk (fillFresh 16 64) = setup.kyberPk) :
    RunMatches iw.1 r S gClean ((m0Of false).next (setupTrace r)) (m1Clean 64) ev1_m2
      (stepView (m1Clean 64) HonestSession.t5 true) (some (none, 7#32, 9#32)) := by
  let interp := iw.1
  have hb := mkHandshakeBundle hFits.1.2.1 hFits.1.2.2 hSpqr hkpk (pts := [tRnd 31 32]) (aiList := aiTerms24)
    List.mem_cons_self ⟨[], List.append_nil _⟩
  have htr1 : (m0Of false).next (setupTrace r) = HonestSession.t5 := by
    rw [setupTrace_eq_t4 hFits.2.2.1 hFits.2.2.2 hFits.1.1.2.1, m0_next_false]
  have hw1 : runWrapped ev1_m2 = true := by dsimp [runWrapped, ev1_m2]; rw [out1M2Raw_eq]; decide +kernel
  let inp1 : VisEntry := ⟨.pt, [tRnd 31 32], .single, none⟩
  let drs1 : List VisEntry := [rngEntry (randTerm 32 64)]
  let out1 : VisEntry := ⟨.send, [o1Pure.ek, o1Pure.ct, encMsg1Pure 64], .preKeySend, none⟩
  have hvis1 : stepView (m1Clean 64) HonestSession.t5 true = inp1 :: (drs1 ++ [out1]) := by
    rw [vis_m1Clean, visEncStep, newRandoms_t5_t6Clean, lastSent_t5_t6Clean, exposures_t5_t6Clean, List.append_nil]; rfl
  refine ⟨rfl, rfl, trivial, trivial, by rw [htr1]; exact (m1Clean_props 64).2.1,
    ⟨out1M2Raw, rfl⟩, by rw [htr1, hw1], inp1, drs1, [out1], hvis1, ?_, ?_, ?_, trivial, fun _ _ => trivial⟩
  · refine ⟨rfl, ?_⟩; dsimp only [inp1, List.map, ev1_m2]
    rw [pt1M2Raw_eq, show tRnd 31 32 = randTerm 31 32 from rfl,
        gamma_randTerm_nz interp S gClean (by decide), gClean_σ_facts.2.2.2.2.2.2.2.2.2.1]
  · refine ⟨[coins1Bytes], (fun p hp => by rcases List.mem_singleton.mp hp with rfl; intro h; have hl := coins_slice_props.2.2.2.2.1; rw [h] at hl; cases hl),
      (by dsimp [ev1_m2]; rw [coins1Raw_eq, List.append_nil]), .cons ⟨rfl, ?_⟩ .nil⟩
    dsimp only [rngEntry, List.map]; rw [gamma_randTerm_nz interp S gClean (by decide), gClean_σ_facts.2.2.2.2.2.2.2.2.2.2.1]
  · dsimp only [OutputsMatch, ev1_m2]; rw [out1M2Raw_eq]
    have hpub_ikA : pubBytes interp r.ikASecBytes = compPubOfIdx 0 := by
      unfold pubBytes; dsimp only [DY.Libsignal.Composed.Refinement.ProtocolSetup.ikASecBytes]
      rw [hFits.1.1.2.2.2.2.2.2.1, interp_x25519Pub_real hFits.1.2.2 coins_slice_props.2.2.2.2.2.2.2.2.2.2.2.1, x25519_pub_facts.1]
    refine ⟨out1, rfl, rfl, none, 7#32, 9#32, rfl, ?_⟩
    rw [hFits.1.1.2.2.1, hpub_ikA, hb.cEk.1, hb.cCtKem.1, hb.cOut1.1]; exact Defs.out1M2_preKeyWire_eq

theorem explains_clean2_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g₀ : Ghost} {ss₀ : List Step} {vis₀ : List VisEntry}
    (hFits : CliSetupMatchesRealPinned setup iw r) (hSpqr : RealSpqrMatch S)
    (hex : Explains iw.1 r S g₀ ss₀ vis₀ [.run ev0, .run ev1_m2]) :
    Explains iw.1 r S gClean (ssClean2 64) (visClean2 64) [.run ev0, .run ev1_m2] := by
  obtain ⟨hgc, hkpk⟩ := ghostAndSemMatchSetup_gClean_real hFits hex.1
  refine ⟨hgc, ghostWF_clean2 true 64 0, modelRunWF_clean2 hFits.2.2.1 hFits.2.2.2 hFits.1.1.2.1 64 (.inr (.inr rfl)), ?_⟩
  have h1 := matchesEvents_run1 (runMatches_clean1_real hFits hSpqr hkpk)
    (MatchesEventsAt.nil (ss := []) (fun _ h => by cases h))
  rw [List.append_nil, ← ev0_nextBundleIds] at h1
  exact matchesEvents_run1 (runMatches_clean0_real hFits hSpqr hgc hkpk) h1

private theorem out1Of_true_eq :
    Symbolic.BugInjection.Proofs.SyntheticRecvCommon.Clean2BobStart7003.out1Of true =
      out1M2Bytes := by decide +kernel

theorem xClean_mem_real {iw : cliCompShape.Interp} {r : ProtocolSetup} {S : OpaqueSymbolSemantics}
    (hFits : CliSetupMatchesRealPinned setup iw r) (hSpqr : RealSpqrMatch S)
    (hkpk : S.kemPk (fillFresh 16 64) = setup.kyberPk) :
    xClean 64 ∈ DY.Libsignal.Composed.Refinement.preKeyRepresentationsOn iw.1 r S gClean
      (runTrace r (ssClean2 64)) out1M2Bytes := by
  let interp := iw.1
  have hb := mkHandshakeBundle hFits.1.2.1 hFits.1.2.2 hSpqr hkpk (pts := [tRnd 31 32]) (aiList := aiTerms24)
    List.mem_cons_self ⟨[], List.append_nil _⟩
  rw [runTrace_ssClean2 hFits.2.2.1 hFits.2.2.2 hFits.1.1.2.1]
  obtain ⟨hs25, hs26⟩ := t5_sent_25_26
  have hle56 := (m1Clean_props 64).2.2.2.2.1
  have hkmsg : (xClean 64).msg.AttackerKnows (t6Clean 64) := by
    have hls := lastSent_t5_t6Clean 64; unfold lastSent at hls; split at hls
    · exact getMessageSentAt_attackerKnows hls
    · cases hls
  have hp_out1 : parsePreKeyWire out1M2Bytes = some (p1Of true) :=
    out1Of_true_eq ▸ parse_out1Of true
  have hpub_ikA : pubBytes interp r.ikASecBytes = compPubOfIdx 0 := by
    unfold pubBytes; dsimp only [DY.Libsignal.Composed.Refinement.ProtocolSetup.ikASecBytes]
    rw [hFits.1.1.2.2.2.2.2.2.1, interp_x25519Pub_real hFits.1.2.2 coins_slice_props.2.2.2.2.2.2.2.2.2.2.2.1, x25519_pub_facts.1]
  have hchk := checkPreKey7003_m2
  unfold Defs.checkPreKey7003 at hchk
  change (match parsePreKeyWire out1M2Bytes with | some _ => _ | none => false) = true at hchk
  rw [hp_out1] at hchk; simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
  rcases hchk with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hv, _⟩, hspk⟩, hkpk'⟩, hkct'⟩, _⟩, hbk33⟩, _⟩, hik33⟩, hmsg⟩,
    hwire⟩, hmac⟩, hct⟩, hrk⟩, hcnt⟩, _⟩, hmver⟩, hpq⟩, _⟩
  refine ⟨getMessageSentAt_attackerKnows (getMessageSentAt_le hle56 hs25),
    getMessageSentAt_attackerKnows (getMessageSentAt_le hle56 hs26), hkmsg,
    ⟨p1Of true, hp_out1, hb.cEk.1 ▸ hbk33, hb.cCtKem.1 ▸ hkct', hb.cOut1.1 ▸ hmsg, hv,
      hFits.1.1.2.2.2.2.1 ▸ hspk, hFits.1.1.2.2.2.2.2.1 ▸ hkpk', hpub_ikA ▸ hik33,
      ⟨false, p1Of true, hp_out1, show (p1Of true).preKeyId = none by decide +kernel⟩⟩,
    ⟨p1Of true, hp_out1, ⟨(encSig1Pure 64).2, parse_encMsg _ _ _ _,
      by rw [hb.cWire1.1, hmsg]; exact hwire.symm, by rw [hb.cMac1.1, hmsg]; exact hmac.symm,
      spqrHeaded_computeMac _ _ _ _, hb.cCt1.1 ▸ hct.symm,
      by dsimp only [encSig1Pure, encSig, stA0Pure, Runs.aliceSt]; rw [hb.cPk4.1]; exact hrk.symm,
      by dsimp only [encSig1Pure, encSig]; change gamma interp S gClean (pqMsg1Pure 64) = _; rw [hb.cPqMsg1.1]; exact hpq.symm,
      by change (0 : UInt32).toNat = _; rw [hcnt]; rfl,
      by change (4 : UInt8).toNat = _; rw [hmver]; rfl⟩⟩⟩

/-! ## 5. Call-2 Non-Collision (`not_bobStartCollides_clean2_real` & `not_nextEventCollides_ev2_real`) -/

theorem bobDone_nil_of_explains_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hFits : CliSetupMatchesRealPinned setup iw r)
    (hex : Explains iw.1 r S g ss vis [.run ev0, .run ev1_m2]) :
    bobDoneBaseKeys (runTrace r ss) = [] := by
  have hst_b1 : setupTrace r = b1_setupTr4 "alice" "bob" := by
    rw [setupTrace_eq_t4 hFits.2.2.1 hFits.2.2.2 hFits.1.1.2.1, ← setupTrace_false_eq]
    exact Symbolic.Swarm.CREF.b1_setupTrace_eq _ (by decide)
  obtain ⟨_, _, ⟨_, _, hswf, _⟩, hm⟩ := hex
  obtain ⟨pre₀, s₀, ss₁, _, _, rfl, rfl, hinv₀, hrm₀, hm₁⟩ :=
    matchesEventsAt_run_exit0_inv (rfl : ev0.exit = some (0, out0Raw)) hm
  obtain ⟨_, _, _, hswf₁⟩ := (stepsWF_append pre₀ (s₀ :: ss₁) (setupTrace r)).mp hswf
  set tr₀ := runSteps pre₀ (setupTrace r)
  have hs₀_next : ∃ spkPk pqPk, s₀.next tr₀ =
      aliceTr tr₀ "alice" "bob" (randTerm 0 32) (dhPk (randTerm 5 32)) spkPk pqPk := by
    obtain ⟨_, hparty, hfits, hpeer, hok, _, hv_eq, inp, _, _, hv_split, hinp, _, _, _, _⟩ := hrm₀
    cases s₀ with
    | aliceStart a b idH regB bh =>
      obtain rfl : a = "alice" := Option.some.inj hparty
      dsimp only [Step.MatchesSetupPeer] at hpeer; rw [hFits.2.2.2] at hpeer; subst hpeer
      have hok' : ((DY.Libsignal.Composed.aliceStart "alice" "bob" idH regB bh).run tr₀).1.isSome = true := by
        dsimp only [Step.ok, Step.toInput] at hok; erw [stepIn_ok] at hok; exact hok
      obtain ⟨_, hrun⟩ := isSome_iff_exists.mp hok'
      simp (config := { zeta := false, beta := false, eta := false, proj := false, iota := false, failIfUnchanged := false })
        only [DY.Libsignal.Composed.aliceStart_eq_inline] at hrun
      obtain ⟨_, _, hhs, _, _⟩ := bind_some_inv hrun; unfold DY.Libsignal.PQXDH.aliceHandshake at hhs
      obtain ⟨ikA, _, hik, htr_ik, hhs1, _⟩ := bind_some_inv hhs
      obtain ⟨hat_ik, htr_ik'⟩ := getKey_some_inv hik; rw [htr_ik'] at htr_ik; subst htr_ik
      obtain ⟨⟨ikBPk, vkB⟩, _, hreg, htr_reg, hhs2, _⟩ := bind_some_inv hhs1
      obtain ⟨honB, hat_reg, htr_reg'⟩ := lookupIdentity_some_inv hreg; rw [htr_reg'] at htr_reg; subst htr_reg
      obtain ⟨spkPk, _, hspk, htr_spk, hhs3, _⟩ := bind_some_inv hhs2
      obtain ⟨hat_spk, htr_spk'⟩ := receiveMessage_some_inv hspk; rw [htr_spk'] at htr_spk; subst htr_spk
      obtain ⟨spkSig, _, hss, htr_ss, hhs4, _⟩ := bind_some_inv hhs3
      obtain ⟨hat_ss, htr_ss'⟩ := receiveMessage_some_inv hss; rw [htr_ss'] at htr_ss; subst htr_ss
      obtain ⟨pqPk, _, hpq, htr_pq, hhs5, _⟩ := bind_some_inv hhs4
      obtain ⟨hat_pq, htr_pq'⟩ := receiveMessage_some_inv hpq; rw [htr_pq'] at htr_pq; subst htr_pq
      obtain ⟨pqSig, _, hps, htr_ps, hhs6, _⟩ := bind_some_inv hhs5
      obtain ⟨hat_ps, htr_ps'⟩ := receiveMessage_some_inv hps; rw [htr_ps'] at htr_ps; subst htr_ps
      obtain ⟨_, _, hgd1, htr_g1, hhs7, _⟩ := bind_some_inv hhs6
      have hv1 := guard_some_inv hgd1; rw [_root_.guard, if_pos' hv1, Traceful.run_pure] at htr_g1; subst htr_g1
      obtain ⟨_, _, hgd2, htr_g2, hhs8, _⟩ := bind_some_inv hhs7
      have hv2 := guard_some_inv hgd2; rw [_root_.guard, if_pos' hv2, Traceful.run_pure] at htr_g2; subst htr_g2
      have hikA_eq : ikA = randTerm 0 32 := by
        dsimp only [tr₀] at hat_ik; rw [runSteps_invisible_at?_pqxdhState hinv₀, hst_b1, setupTr4_pqxdhState_eq] at hat_ik
        split at hat_ik <;> try (split at hat_ik <;> try (split at hat_ik <;> try (split at hat_ik)))
        all_goals simp [Runs.StP] at hat_ik
        exact hat_ik.symm
      have hikB_eq : ikBPk = dhPk (randTerm 5 32) := by
        have hat_ev : (tr₀.getEventAt DY.Libsignal.PQXDH.PQXDHEvent regB) = some (.IdentityRegistered "bob" ikBPk vkB honB) := by
          rw [DY.Trace.getEventAt_eq_1, hat_reg]
        rw [runSteps_invisible_getEventAt_pqxdh hinv₀, hst_b1, DY.Trace.getEventAt_eq_1, setupTr4_pqxdhEvent_eq] at hat_ev
        by_cases h18 : regB = 18 <;> simp [h18, Runs.EvP] at hat_ev
        by_cases h12 : regB = 12 <;> simp [h12, Runs.EvP] at hat_ev
        by_cases h6 : regB = 6 <;> simp [h6, Runs.EvP] at hat_ev
        · exact hat_ev.1.symm
        · by_cases h1 : regB = 1 <;> simp [h1, Runs.EvP] at hat_ev
      subst hikA_eq hikB_eq
      have hopk_none : bh.opk = none := by
        cases hopk_bh : bh.opk with
        | none => rfl
        | some oi =>
          rw [hopk_bh] at hhs8; obtain ⟨_, _, hopk_m, _, _, _⟩ := bind_some_inv hhs8
          obtain ⟨hat_opk, _⟩ := receiveMessage_some_inv hopk_m
          dsimp only [stepView] at hv_eq; rw [ite_eq_left_iff.mpr (fun h => absurd hok h)] at hv_eq
          dsimp only [DY.Libsignal.Composed.Refinement.aliceVis] at hv_eq; rw [List.cons_append] at hv_eq
          rw [(List.cons.inj (hv_split.symm.trans hv_eq)).1, hopk_bh] at hinp
          simp only [DY.Libsignal.Composed.Refinement.BytesMatchEntry, received, Option.toList,
            List.cons_append, List.nil_append, List.filterMap,
            getMessageSentAt_of_at?_net hat_spk, getMessageSentAt_of_at?_net hat_ss,
            getMessageSentAt_of_at?_net hat_pq, getMessageSentAt_of_at?_net hat_ps,
            getMessageSentAt_of_at?_net hat_opk, DY.Libsignal.Composed.Refinement.PreKeyBundleLayoutMatches, ev0] at hinp
          rw [bun0Raw_eq] at hinp
          have h1 := hinp.2.2.1; unfold DY.Libsignal.PQXDH.Refinement.BundleBlob.hasOpkByte at h1
          rw [bun0_props.2.1] at h1; cases h1
      rw [hopk_none] at hhs8
      obtain ⟨_, _, _, htr_p, hhs9, _⟩ := bind_some_inv hhs8; rw [Traceful.run_pure] at htr_p; subst htr_p
      obtain ⟨_, _, _, htr_ek, hhs10, _⟩ := bind_some_inv hhs9; rw [(Runs.Runs.genRand tr₀ 32).2] at htr_ek; subst htr_ek
      obtain ⟨_, _, hgd_lo, _, _, _⟩ := bind_some_inv hhs10
      have hlow_b := guard_some_inv hgd_lo
      have hlow : DY.Libsignal.PQXDH.x25519LowOrder spkPk = false := by
        cases hx : DY.Libsignal.PQXDH.x25519LowOrder spkPk <;> simp [hx] at hlow_b ⊢
      exact ⟨spkPk, pqPk, by dsimp only [Step.next, Step.toInput]; erw [stepIn_next]; exact (Runs.Runs.aliceStart hat_ik hat_reg hat_spk hat_ss hat_pq hat_ps hv1 hv2 hopk_none hlow).2⟩
    | _ => simp [Step.FitsCmd, ev0] at hfits
  obtain ⟨spkPk, pqPk, hnext₀⟩ := hs₀_next; rw [hnext₀] at hswf₁ hm₁
  obtain ⟨pre₁, s₁, ss₂, _, _, rfl, rfl, hinv₁, hrm₁, hm₂⟩ :=
    matchesEventsAt_run_exit0_inv (rfl : ev1_m2.exit = some (0, out1M2Raw)) hm₁
  obtain ⟨_, _, hs₁_lok, _⟩ := (stepsWF_append pre₁ (s₁ :: ss₂) _).mp hswf₁
  obtain ⟨stH₁, cl₁, pqH₁, _, hs₁_eq, _, _, _⟩ := runMatches_filter_send_send (rfl : ev1_m2.cmd = .send peerAddrBob) hrm₁
  dsimp only [ev1_m2] at hs₁_eq; subst hs₁_eq
  obtain ⟨st₁, _, rfl, hnext₁, _, _, _⟩ := messageEncrypt_pin_aux hs₁_lok hrm₁.2.2.2.2.1
  cases hm₂ with
  | nil hinv₂ =>
    have hrun_split : ∀ (a b : List Step) (t : ExecTrace), runSteps (a ++ b) t = runSteps b (runSteps a t) := by
      intro a b t; induction a generalizing t with | nil => rfl | cons x xs ih => exact ih (x.next t)
    unfold runTrace
    rw [hrun_split pre₀, runSteps, hnext₀, hrun_split pre₁, runSteps, hnext₁,
        runSteps_invisible_bobDoneBaseKeys hinv₂, encTrCl_bobDone_eq,
        runSteps_invisible_bobDoneBaseKeys hinv₁, aliceTr_bobDone_eq,
        runSteps_invisible_bobDoneBaseKeys hinv₀, hst_b1, setupTr4_bobDone_nil]

set_option maxHeartbeats 2000000 in
theorem not_bobStartCollides_clean2_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} (hFits : CliSetupMatchesRealPinned setup iw r)
    (hSpqr : RealSpqrMatch S) (hkpk : S.kemPk (fillFresh 16 64) = setup.kyberPk) :
    ¬ BobSessionStartCollidesOrImplicitRejectsOn iw.1 r S gClean
      (runTrace r (ssClean2 64)) (visClean2 64) (honestSaltsOf r (ssClean2 64))
      (p1Of true) (xClean 64) := by
  rcases iw with ⟨interp, hooks⟩
  have hc := hFits.1.2.1; have hReal := hFits.1.2.2; have hwf := hFits.1.1.1
  have ha := hFits.2.2.1; have hbob := hFits.2.2.2; have hopk := hFits.1.1.2.1
  have ho6 := hFits.1.1.2.2.2.2.2.2.2.2.2.2.1; have hksec := hFits.1.1.2.2.2.2.2.2.2.2.2.2.2.2.1
  let pts := [tRnd 31 32]
  let hb := mkHandshakeBundle hc hReal hSpqr hkpk (pts := pts) (aiList := aiTerms24)
    List.mem_cons_self ⟨[], List.append_nil _⟩
  unfold BobSessionStartCollidesOrImplicitRejectsOn; dsimp only
  have hparse_x : parseTrSignalMsg (xClean 64).msg = some (encSig1Pure 64).2 :=
    parse_encMsg stA0Pure (tRnd 32 64) key0Pure (tRnd 31 32)
  rw [hparse_x]; dsimp only
  obtain ⟨own, htrials⟩ := bobTrials_clean2_exists ha hbob hopk (t6Clean 64) true 64
  rw [runTrace_ssClean2 ha hbob hopk, htrials, honestSaltsOf_ssClean2 ha hbob hopk]
  rintro (hkm | hmemo | hmac)
  · have h6_eq := b1_setupPublic_6 r hwf.1
    have he_gam : gamma interp S gClean (randTerm 23 32) = ent0Bytes := by
      rw [gamma_randTerm_nz interp S gClean (by decide), gClean_σ_facts.2.2.2.2.2.2.2.1]
    exact not_kyberMismatchOn_of_kemEncap_bounded hReal
      (by dsimp only [DY.Libsignal.Composed.Refinement.ProtocolSetup.pqpkPubTerm]; rw [h6_eq]; rfl)
      (ho6 ▸ kyber_lengths_7003.1) (hksec ▸ kyber_lengths_7003.2.1) (he_gam ▸ kyber_lengths_7003.2.2.1)
      (by dsimp only [DY.Libsignal.Composed.Refinement.ProtocolSetup.pqpkPubTerm]; rw [ho6, he_gam]; exact kyber_encaps_7003)
      (hksec ▸ kyber_decaps_7003) hkm
  · let sf := shapeFnOf interp S gClean aiTerms24
    let rPt := ptCand 8 pt1M2Bytes
    have hget24 : ∀ (k : Nat) (hk : k < aiTerms24.length),
        (k + 1 ≠ 0 → (gamma' interp S gClean (aiTerms24[k]'hk)).shape = sf (k + 1)) := fun k hk _ => by
      unfold sf shapeFnOf; rw [Nat.add_sub_cancel, List.getElem?_eq_getElem hk]
    have hcPt : CoversTerm interp S gClean pts sf pt1M2Bytes [rPt] (tRnd 31 32) :=
      covers_rand_nz (interp := interp) (S := S) (g := gClean) (pts := pts) (sf := sf)
        (tag := 8) (isPt := true) (by decide) gClean_σ_facts.2.2.2.2.2.2.2.2.2.1
        (fun _ => shape_tRnd_eq (by decide) (hget24 7 (by decide) (by decide))) (fun _ => List.mem_cons_self)
    have hr0_c := covers_rand_nz (interp := interp) (S := S) (g := gClean) (pts := pts ++ []) (sf := sf)
      (tag := 1) (isPt := false) (by decide) gClean_σ_facts.1 (fun _ => shape_tRnd_eq (by decide) (hget24 0 (by decide) (by decide))) (fun h => Bool.noConfusion h)
    have hr5_c := covers_rand_nz (interp := interp) (S := S) (g := gClean) (pts := pts ++ []) (sf := sf)
      (tag := 2) (isPt := false) (by decide) gClean_σ_facts.2.1 (fun _ => shape_tRnd_eq (by decide) (hget24 1 (by decide) (by decide))) (fun h => Bool.noConfusion h)
    have hr10_c := covers_rand_nz (interp := interp) (S := S) (g := gClean) (pts := pts ++ []) (sf := sf)
      (tag := 3) (isPt := false) (by decide) gClean_σ_facts.2.2.1 (fun _ => shape_tRnd_eq (by decide) (hget24 2 (by decide) (by decide))) (fun h => Bool.noConfusion h)
    have hr16_c := covers_rand_nz (interp := interp) (S := S) (g := gClean) (pts := pts ++ []) (sf := sf)
      (tag := 4) (isPt := false) (by decide) gClean_σ_facts.2.2.2.2.1 (fun _ => shape_tRnd_eq (by decide) (hget24 3 (by decide) (by decide))) (fun h => Bool.noConfusion h)
    have hc_alice : ofByteArray "alice".toUTF8 = [0x61#8, 0x6c#8, 0x69#8, 0x63#8, 0x65#8] := by simp [String.toUTF8_eq_toByteArray]; decide
    have hc_bob : ofByteArray "bob".toUTF8 = [0x62#8, 0x6f#8, 0x62#8] := by simp [String.toUTF8_eq_toByteArray]; decide
    have hsecs_cov :=
      listCovers_flatMap_cons (covers_pqSecret (pts := pts ++ []) (⟨"alice", ⟨.identity, tRnd 0 32⟩⟩ : DY.PersistentLocalState.LocalState PQXDHState) _ setup.aliceId _ hc_alice (by decide) hr0_c) <|
      listCovers_flatMap_cons (covers_pqSecret (pts := pts ++ []) (⟨"bob", ⟨.identity, tRnd 5 32⟩⟩ : DY.PersistentLocalState.LocalState PQXDHState) _ setup.bobId _ hc_bob (by decide) hr5_c) <|
      listCovers_flatMap_cons (covers_pqSecret (pts := pts ++ []) (⟨"bob", ⟨.signedPrekey, tRnd 10 32⟩⟩ : DY.PersistentLocalState.LocalState PQXDHState) _ setup.spk _ hc_bob (by decide) hr10_c) <|
      listCovers_flatMap_cons (covers_pqSecret (pts := pts ++ []) (⟨"bob", ⟨.pqPrekey, tRnd 16 64⟩⟩ : DY.PersistentLocalState.LocalState PQXDHState) _ (fillFresh 16 64) _ hc_bob (by decide) hr16_c) <|
      listCovers_flatMap_nil interp S gClean (pts ++ []) sf
    have hcSidA := covers_concat (pts := pts ++ []) (covers_pts_nil hb.cPk4) (covers_pts_nil hb.cRk0) rfl
    let cAInit : DY.Libsignal.TripleRatchet.RecvChain := ⟨dhPk (tRnd 10 32), o1Pure.keys.ck, 0, 1⟩
    obtain ⟨htailA, uA, huA_mem, huA_gam⟩ := covers_recvTailTerm_0_1 (interp := interp) (S := S) (g := gClean) (pts := pts ++ []) (sf := sf) cAInit rfl rfl
    have hstA0_cov := listCovers_trStateProxyRoots_oneRecv (pts := pts ++ []) (sf := sf) "alice" stA0Pure cAInit
      (.inl rfl) (.inr rfl) (.inl rfl) (.inl rfl) (.inl rfl) rfl
      (covers_pts_nil hb.cIk0s) (covers_pts_nil hb.cIk1s) (covers_pts_nil hb.cRk1)
      (covers_pts_nil hb.cDhsA) (covers_pts_nil hb.cCksA0) hcSidA
      (covers_pts_nil hb.cStA0Spqr) (covers_pts_nil hb.cPk2) (covers_pts_nil hb.cCk0) htailA
    have hstA1_cov := listCovers_trStateProxyRoots_oneRecv (pts := pts ++ []) (sf := sf) "alice" (stA1Pure 64) cAInit
      (.inl rfl) (.inr rfl) (.inr (.inl rfl)) (.inl rfl) (.inl rfl) rfl
      (covers_pts_nil hb.cIk0s) (covers_pts_nil hb.cIk1s) (covers_pts_nil hb.cRk1)
      (covers_pts_nil hb.cDhsA) (covers_pts_nil hb.cCksA1) hcSidA
      (covers_pts_nil hb.cStA1Spqr) (covers_pts_nil hb.cPk2) (covers_pts_nil hb.cCk0) htailA
    let anchorSfxs2 : List HwBytes := u32SmallBytesList.map (fun u => ck0Bytes ++ (u ++ [1#8, 0#8]))
    have hanc0 : gamma interp S gClean (stateAnchorPair ⟨"alice", stA0Pure⟩).1 ++
        gamma interp S gClean (stateAnchorPair ⟨"alice", stA0Pure⟩).2 ∈ anchorSfxs2 := by
      change gamma interp S gClean cAInit.chainKey ++ gamma interp S gClean (recvTailTerm cAInit) ∈ anchorSfxs2
      rw [hb.cCk0.1, huA_gam]; exact List.mem_map_of_mem huA_mem
    have hdec_z : DY.SymEnc.symDec (trMsgKeys DY.Spqr.zeroKey (kdfCk stA0Pure.cks).2).cipherKey
        (trMsgKeys DY.Spqr.zeroKey (kdfCk stA0Pure.cks).2).iv (encSig1Pure 64).2.ciphertext = none := by
      dsimp [encSig1Pure, encSig, DY.SymEnc.symDec, DY.SymEnc.CanSymEnc.symDec, DY.SymEnc.symEnc, DY.SymEnc.CanSymEnc.symEnc]
      erw [DY.BytesView.view_pack]; dsimp only; split; swap; · rfl
      rename_i heq
      have hkdf_inj : ∀ {s₁ m₁ s₂ m₂ : DY.Bytes}, DY.KdfExtract.kdfExtract s₁ m₁ = DY.KdfExtract.kdfExtract s₂ m₂ → s₁ = s₂ := fun h => by
        have hv := congrArg (fun b : DY.Bytes => b.view? DY.KdfExtract.KdfExtract.SubF) h
        dsimp [DY.KdfExtract.kdfExtract, DY.KdfExtract.CanKdfExtract.kdfExtract] at hv
        erw [DY.BytesView.view_pack, DY.BytesView.view_pack] at hv; injection hv with hv'; cases hv'; rfl
      have h2 := hkdf_inj (hkdf_inj heq.1)
      have hv' := congrArg (fun b : DY.Bytes => b.view? DY.Literal.Literal.SubF) h2
      dsimp [DY.Spqr.zeroKey, DY.Literal.literalToBytes, key0Pure, stA0Pure, Runs.aliceSt,
        DY.Spqr.spqrSend, DY.Spqr.spqrInit, DY.Spqr.spqrChainKey] at hv'
      erw [DY.BytesView.view_pack] at hv'
      rw [DY.BytesView.view?_pack_eq_none DY.Literal.Literal.SubF] at hv'; cases hv'
    have hdec_k : DY.SymEnc.symDec (trMsgKeys key0Pure (kdfCk stA0Pure.cks).2).cipherKey
        (trMsgKeys key0Pure (kdfCk stA0Pure.cks).2).iv (encSig1Pure 64).2.ciphertext = some (tRnd 31 32) := by
      dsimp [encSig1Pure, encSig, DY.SymEnc.symDec, DY.SymEnc.CanSymEnc.symDec, DY.SymEnc.symEnc, DY.SymEnc.CanSymEnc.symEnc]
      erw [DY.BytesView.view_pack]; simp only [and_self, ↓reduceIte]
    have hnew_eq : ([ (xClean 64).ek, (xClean 64).ct, (xClean 64).msg ] ++
        ([{ peerIk := stA0Pure.myIk, myIk := stA0Pure.peerIk,
            extra := [o1Pure.keys.rk, o1Pure.keys.ck, o1Pure.keys.pqr, stA0Pure.cks, (stA1Pure 64).cks],
            ownSalts := own, seed? := some (kdfCk stA0Pure.cks).2 }] : List DY.Libsignal.Composed.Refinement.TrialCtx).flatMap
          (trialTerms [DY.Spqr.zeroKey, key0Pure] (encSig1Pure 64).2)) =
        [ o1Pure.ek, o1Pure.ct, encMsg1Pure 64, o1Pure.keys.rk, o1Pure.keys.ck, o1Pure.keys.pqr,
          stA0Pure.cks, (stA1Pure 64).cks,
          (trMsgKeys DY.Spqr.zeroKey (kdfCk stA0Pure.cks).2).cipherKey,
          (trMsgKeys DY.Spqr.zeroKey (kdfCk stA0Pure.cks).2).macKey,
          (trMsgKeys DY.Spqr.zeroKey (kdfCk stA0Pure.cks).2).iv,
          computeMac (trMsgKeys DY.Spqr.zeroKey (kdfCk stA0Pure.cks).2).macKey stA0Pure.myIk stA0Pure.peerIk (encSig1Pure 64).2.wire,
          (trMsgKeys key0Pure (kdfCk stA0Pure.cks).2).cipherKey,
          (trMsgKeys key0Pure (kdfCk stA0Pure.cks).2).macKey,
          (trMsgKeys key0Pure (kdfCk stA0Pure.cks).2).iv, (encSig1Pure 64).2.mac, tRnd 31 32 ] := by
      simp only [xClean, trialTerms, List.flatMap_cons, List.flatMap_nil, hdec_z, hdec_k, Option.toList, List.append_nil]; rfl
    rw [hnew_eq] at hmemo
    have hnew_cov :=
      listCovers_flatMap_cons (covers_pts_nil hb.cEk) <| listCovers_flatMap_cons (covers_pts_nil hb.cCtKem) <|
      listCovers_flatMap_cons (covers_pts_nil hb.cOut1) <| listCovers_flatMap_cons (covers_pts_nil hb.cRk0) <|
      listCovers_flatMap_cons (covers_pts_nil hb.cCk0) <| listCovers_flatMap_cons (covers_pts_nil hb.cPqr) <|
      listCovers_flatMap_cons (covers_pts_nil hb.cCksA0) <| listCovers_flatMap_cons (covers_pts_nil hb.cCksA1) <|
      listCovers_flatMap_cons (covers_pts_nil hb.cZCk1) <| listCovers_flatMap_cons (covers_pts_nil hb.cZMk1) <|
      listCovers_flatMap_cons (covers_pts_nil hb.cZIv1) <| listCovers_flatMap_cons (covers_pts_nil hb.cZMac1) <|
      listCovers_flatMap_cons (covers_pts_nil hb.cCk1) <| listCovers_flatMap_cons (covers_pts_nil hb.cMk1) <|
      listCovers_flatMap_cons (covers_pts_nil hb.cIv1) <| listCovers_flatMap_cons (covers_pts_nil hb.cMac1) <|
      listCovers_flatMap_cons (covers_pts_nil hcPt) <| listCovers_flatMap_nil interp S gClean (pts ++ []) sf
    have hsends_cov := listCovers_flatMap_cons (covers_pts_nil hb.cEk) <|
      listCovers_flatMap_cons (covers_pts_nil hb.cCtKem) <| listCovers_flatMap_cons (covers_pts_nil hb.cOut1) <|
      listCovers_flatMap_nil interp S gClean (pts ++ []) sf
    have hsts_cov := listCovers_of_eq
      (ys := (([⟨"alice", stA0Pure⟩, ⟨"alice", stA1Pure 64⟩] : List (DY.PersistentLocalState.LocalState TRState)).flatMap trStateProxyRoots).flatMap fun t => (gamma' interp S gClean t).memo)
      (listCovers_append hstA0_cov hstA1_cov) (by simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.flatMap_append])
    have hproxy_cov := listCovers_of_eq
      (ys := (([o1Pure.ek, o1Pure.ct, encMsg1Pure 64] ++
          ([⟨"alice", stA0Pure⟩, ⟨"alice", stA1Pure 64⟩] : List (DY.PersistentLocalState.LocalState TRState)).flatMap trStateProxyRoots ++
          ([DY.Comparse.serialize (⟨"alice", ⟨.identity, tRnd 0 32⟩⟩ : DY.PersistentLocalState.LocalState PQXDHState),
            DY.Comparse.serialize (⟨"bob", ⟨.identity, tRnd 5 32⟩⟩ : DY.PersistentLocalState.LocalState PQXDHState),
            DY.Comparse.serialize (⟨"bob", ⟨.signedPrekey, tRnd 10 32⟩⟩ : DY.PersistentLocalState.LocalState PQXDHState),
            DY.Comparse.serialize (⟨"bob", ⟨.pqPrekey, tRnd 16 64⟩⟩ : DY.PersistentLocalState.LocalState PQXDHState)]) ++
          [tRnd 31 32]).flatMap fun t => (gamma' interp S gClean t).memo))
      (listCovers_append (listCovers_append (listCovers_append hsends_cov hsts_cov) hsecs_cov)
        (listCovers_flatMap_cons (covers_pts_nil hcPt) (listCovers_flatMap_nil interp S gClean (pts ++ []) sf)))
      (by simp only [List.flatMap_append])
    refine not_memoCollisionOn_of_candHsBool (storedStates_t6Clean ha hbob hopk 64)
      (sendTerms_visClean2 64) (storedSecrets_t6Clean 64) (plaintextTerms_visClean2 64)
      hnew_cov hproxy_cov (fun ls hls => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hls; rcases hls with rfl | rfl <;> exact hanc0)
      ?_ hmemo
    dsimp only [hb, mkHandshakeBundle, rPt, anchorSfxs2, prkZ1Bytes, encKeyZ1Bytes, macKeyZ1Bytes,
      ivBlockZ1Bytes, macZ1Bytes, setup, compPubOfIdx, ek0Bytes, ent0Bytes, dhsA0Bytes, kyberCt0Bytes,
      kyberSs0Bytes, rk0Bytes, ck0Bytes, pqrBytes, rk1Bytes, cksA0Bytes, seedA0Bytes, Defs.cksA1Bytes,
      salt1Bytes, pqMsg1Bytes, encKey1Bytes, macKey1Bytes, iv1Bytes, ct1M2Bytes, wire1M2Bytes,
      mac1M2Bytes, Defs.msg1M2Bytes, pt1M2Bytes, coins1Bytes]
    simp only [natBytes_eq_leBytesFast, leBytes_eq_leBytesFast]; decide +kernel
  · rcases hmac with ⟨ctx, hctx, seed, hseed, k, hk, _, _, hneq⟩ | ⟨ctx, hctx, seed, hseed, _, _, _, ctx₀, hctx₀, seed₀, hseed₀, hne_seed, _⟩
    · rcases List.mem_singleton.mp hctx with rfl; injection hseed with hseed_eq; subst hseed_eq
      have hbt := htrials.symm
      unfold DY.Libsignal.Composed.Refinement.bobTrials DY.Libsignal.Composed.Refinement.ProtocolSetup.ikAPubTerm
        DY.Libsignal.Composed.Refinement.ProtocolSetup.ikBPubTerm DY.Libsignal.Composed.Refinement.ProtocolSetup.ikBSecTerm
        DY.Libsignal.Composed.Refinement.ProtocolSetup.spkSecTerm DY.Libsignal.Composed.Refinement.ProtocolSetup.pqskSecTerm at hbt
      have hsr := setupRandoms_eq r0 (by decide)
      rw [(by decide +kernel : (p1Of true).preKeyId = none),
          setupSecret_eq_r0 ha hbob hopk 1, setupSecret_eq_r0 ha hbob hopk 2, setupSecret_eq_r0 ha hbob hopk 4,
          setupPublic_eq_r0 ha hbob hopk 0, setupPublic_eq_r0 ha hbob hopk 2,
          setupPublic_0_bridge r0 (by decide), setupPublic_2_bridge r0 (by decide),
          show DY.Libsignal.Composed.Refinement.setupSecret r0 1 = tRnd 5 32 by unfold DY.Libsignal.Composed.Refinement.setupSecret; rw [hsr]; rfl,
          show DY.Libsignal.Composed.Refinement.setupSecret r0 2 = tRnd 10 32 by unfold DY.Libsignal.Composed.Refinement.setupSecret; rw [hsr]; rfl,
          show DY.Libsignal.Composed.Refinement.setupSecret r0 4 = tRnd 16 64 by unfold DY.Libsignal.Composed.Refinement.setupSecret; rw [hsr]; rfl] at hbt
      have hss : (DY.Libsignal.PQXDH.errToOption (DY.PQKem.kemDecap (tRnd 16 64) (xClean 64).ct)).getD
          (DY.PQKem.kemRejKey (tRnd 16 64) (xClean 64).ct) = (DY.PQKem.kemEncap (DY.PQKem.kemPk (tRnd 16 64)) (tRnd 23 32)).2 := by
        change (DY.Libsignal.PQXDH.errToOption (DY.PQKem.kemDecap (tRnd 16 64) (DY.PQKem.kemEncap (DY.PQKem.kemPk (tRnd 16 64)) (tRnd 23 32)).1)).getD _ = _
        rw [Runs.kemDecap_kemEncap]; rfl
      dsimp only at hbt; split at hbt; · cases hbt
      have hkeys : pqxdhKdf (pqxdhIkm (DY.X25519.agree (dhPk (randTerm 0 32)) (tRnd 10 32))
          (DY.X25519.agree (xClean 64).ek (tRnd 5 32)) (DY.X25519.agree (xClean 64).ek (tRnd 10 32))
          (Option.map (fun x => DY.X25519.agree (xClean 64).ek x) none)
          (DY.PQKem.kemEncap (DY.PQKem.kemPk (tRnd 16 64)) (tRnd 23 32)).2) = o1Pure.keys := by
        dsimp only [xClean, o1Pure, Option.map_none, DY.Libsignal.PQXDH.aliceAgreement]
        rw [show randTerm 0 32 = tRnd 0 32 from rfl, Runs.agree_comm (tRnd 0 32) (tRnd 10 32), Runs.agree_comm (tRnd 22 32) (tRnd 5 32), Runs.agree_comm (tRnd 22 32) (tRnd 10 32)]
      have hc' : (createChain o1Pure.keys.rk (encSig1Pure 64).2.ratchetKey (tRnd 10 32)).2 = stA0Pure.cks :=
        congrArg Prod.snd (Runs.createChain_comm o1Pure.keys.rk (tRnd 24 32) (tRnd 10 32))
      rw [hss, hkeys, hc'] at hbt
      have hcmk : DY.Libsignal.TripleRatchet.consumeMessageKey
          ⟨(encSig1Pure 64).2.ratchetKey, stA0Pure.cks, 0, 2⟩ 0 =
          some ((kdfCk stA0Pure.cks).2, ⟨(encSig1Pure 64).2.ratchetKey, (stA1Pure 64).cks, 1, 2⟩) := rfl
      rw [show (encSig1Pure 64).2.counter = 0 from rfl, hcmk] at hbt; dsimp only at hbt
      injection hbt with hctx_eq
      have hown_eq := congrArg DY.Libsignal.Composed.Refinement.TrialCtx.ownSalts hctx_eq; dsimp only at hown_eq; subst hown_eq
      rw [(by decide +kernel : DY.Libsignal.PQXDH.Refinement.preKeySpqrIndex (p1Of true) = 1)] at hk
      dsimp only [DY.Spqr.spqrRecv, DY.Spqr.spqrInit] at hk
      split at hk; · cases hk
      rw [DY.BytesView.view_pack] at hk
      dsimp only [DY.Spqr.spqrParamsDir?, spqrB2A, DY.Spqr.encodeSpqrDirectionParams] at hk
      erw [DY.Literal.bytesToLiteral_literalToBytes] at hk
      dsimp only [DY.Spqr.Direction.toByte, DY.Spqr.Direction.flip, ↓reduceIte, Option.map, Option.toList] at hk
      have hk_eq : k = key0Pure := List.mem_singleton.mp hk
      subst hk_eq; exact hneq key0Pure (List.mem_cons_of_mem _ List.mem_cons_self) rfl
    · rcases List.mem_singleton.mp hctx with rfl; rcases List.mem_singleton.mp hctx₀ with rfl
      rw [hseed] at hseed₀; injection hseed₀ with hs_eq
      exact hne_seed (congrArg (gamma interp S gClean) hs_eq)

theorem not_nextEventCollides_ev2_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hFits : CliSetupMatchesRealPinned setup iw r) (hSpqr : RealSpqrMatch S)
    (hex : Explains iw.1 r S g ss vis [.run ev0, .run ev1_m2]) :
    ¬ NextEventCollides iw.1 r S g ss vis [.run ev0, .run ev1_m2] ev2_m2 := by
  obtain ⟨_, hkpk⟩ := ghostAndSemMatchSetup_gClean_real hFits hex.1
  have hbd := bobDone_nil_of_explains_real hFits hex
  obtain ⟨body, hcons⟩ : ∃ body, out1M2Bytes = wirePrekeyTag :: body :=
    ⟨_, eq_cons_tail_of_head? (by decide +kernel)⟩
  exact not_nextEventCollides_accepted_prekey rfl (out1M2Raw_eq.trans hcons)
    (by rw [← hcons]; exact out1Of_true_eq ▸ parse_out1Of true)
    (by rintro ⟨ek, hek, _⟩; rw [hbd] at hek; cases hek)
    (not_preKeyStartCollidesOrRejects_of_clean (explains_clean2_real hFits hSpqr hex)
      (by rintro ⟨_, _, _, ss₁, _, m, _, _, _, heq, _, _, _, hscol⟩
          have hm : m ∈ ssClean2 64 := heq ▸ List.mem_append_right ss₁ List.mem_cons_self
          simp only [ssClean2, m0Of, m1Clean, List.mem_cons, List.not_mem_nil, or_false] at hm
          rcases hm with rfl | rfl <;> exact hscol)
      (by rw [← hcons]; exact xClean_mem_real hFits hSpqr hkpk)
      (not_bobStartCollides_clean2_real hFits hSpqr hkpk))

end

end Symbolic.BugInjection.Proofs.SyntheticSignalMsgCanonicalMac.RealClean2
