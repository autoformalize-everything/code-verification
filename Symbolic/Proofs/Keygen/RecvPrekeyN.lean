/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Symbolic.Proofs.Keygen.PqPartyInvN -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.HooksBridge -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptTieAuxPure -- proof-setup: allow-public-import
public import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.SessionPrimsPure -- proof-setup: allow-public-import
import DyLeanLemmas.DY.Bytes.Basic
import DyLeanLemmas.DY.Trace.Basic
import DyLeanLemmas.DY.Trace.Monad
import DyLeanLemmas.DY.Trace.Manipulation
import DyLeanLemmas.DY.Trace.BaseAttackerKnowledge
import DyLeanLemmas.DY.EquationalTheory.KdfExtract
import DyLeanLemmas.DY.Actions.Random
import DyLeanLemmas.DY.Actions.Network
import DyLeanLemmas.DY.Actions.ProtocolEvent
import DyLeanLemmas.DY.Actions.PersistentLocalState
import DyLeanLemmas.DY.Actions.PersistentGlobalState
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.SymEnc
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.TrWireMsg
import Symbolic.Proofs.SpecLemmas.Model.EquationalTheory.Trunc
import Symbolic.Proofs.DyWP.GhostFrame
import Symbolic.Proofs.Keygen.MultiKeySetup
import Symbolic.Proofs.Keygen.SlotCommon
import Symbolic.Proofs.Swarm.COMPOSED.CompHsClass
import Symbolic.Proofs.Swarm.COMPOSED.CompInv
import Symbolic.Proofs.Swarm.COMPOSED.CompTermAlgebra
import Symbolic.Proofs.Swarm.CREF.CBadG2.Stamps
import Symbolic.Proofs.Swarm.CREF.CBadG2.StampsReach
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptExplainG1bPure
import Symbolic.Proofs.Swarm.CREF.Cli.Rpk.AcceptExplainG1cPureA
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyNewContract
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyNewModel
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyNewTie
import Symbolic.Proofs.Swarm.CREF.Cli.Slots.RecvPrekeyNewTieBundle
import Symbolic.Proofs.Swarm.CREF.Prelude
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptExplainG1bAux
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptExplainLeafA
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptExplainPure
import Symbolic.Proofs.Swarm.CREF.RecvPrekeyNew.AcceptExplainPureA
import Symbolic.Proofs.Swarm.CREF.TR.G1.DhSafe
import Symbolic.Proofs.Swarm.CREF.TR.G1.G1RepPtAtomsTR
import Symbolic.Proofs.Swarm.CREF.TR.G1.NotOpaqueMac
import Symbolic.Proofs.Swarm.CREF.TR.G1.OneSidedPeelDefs
import Symbolic.Proofs.Swarm.CREF.TR.G1.RatchetDHRkSwapPeelTR
import Symbolic.Proofs.Swarm.CREF.TR.G1.ShapeAddr
import Symbolic.Proofs.Swarm.CREF.TR.RecvDecStepMac
import Symbolic.Proofs.Swarm.CREF.TR.RecvRep
import Symbolic.Proofs.Swarm.SharedLowHelpers

/-!
# Multi-Key Bob Pre-Key Receive Explanation (`0 ≤ nB ≤ 100`, `S06`)

Generalizes Bob-side `RecvPrekeyNew` / `bobTrials` / `KyberMismatchOn` / `KeyInDir` /
`InvertsGuarded` to dispatch `kpkId = 1` (last-resort Kyber, `.base-keys` replay log) versus
`kpkId ∈ 2..=nB+1` (one-time Kyber, checking non-empty file before consumption and emptying
afterward) and `opkId ∈ 1..=nB` (one-time X25519 pre-key, checking consumption).
-/

public section

set_option autoImplicit false

namespace Symbolic.Proofs.Keygen.RecvPrekeyN

open scoped DY.Libsignal.Composed
open CryptoGames.HKDF (bytesToKey32)
open CryptoGames.LibsignalSession (
  IdentityKey SessionState SignalMessage initializeRecipientSession
)
open CryptoGames.MLKEM (kyber1024KeyPair toByteVec)
open CryptoProofLib.Refinement (ExternInterpretation)
open CryptoVerification.E2E (
  LocalIdentity PreKeyMessageFields ResponderPreKeySecrets UnreachedPqxdhPrimitives
  acceptInput djbKey keyPairOf modelPrims ofU8 pqxdhSpqrSession toU8 u8Vec vecU8 wirePrekey
)
open CryptoVerification.LibsignalProtoCodec (protoSignalCodec)
open CryptoVerification.SignalSession (
  Inputs Outcome PqParty markKyberUsed preKeysNamedBy realPEParams
)
open DY (Bytes ExecTrace Participant Trace)
open DY.Concat (concat)
open DY.DiffieHellman (attacker_knows_dh dh dhPk)
open DY.KdfExtract (kdfExtract)
open DY.Libsignal (HwBytes)
open DY.Libsignal.Composed (reachability)
open DY.Libsignal.Composed.Refinement
  (Ghost OpaqueSymbolSemantics Step StepsWF VisEntry clamp concretizeRandom ecKey gamma gamma'
   kyberDecapsBytes kyberKey litOf node pubBytes randTerm secretBytes stepView)
open DY.Libsignal.Composed.Refinement.Cli (ModelAgree)
open DY.Libsignal.Composed.Refinement.Keygen
  (ActiveBobBaseKeyMatchesKg BobSessionStartCollidesOrImplicitRejectsOnKeygen BytesMatchEntryKeygen
   CliCallKg CliEventKg ExplainsKeygen ExternContractsHoldKeygen FaithfulInnerKg FreshKyberPreKeyOnKg
   GhostAndSemMatchKeygenSetup GhostWFKeygen KeygenBoot KeygenSetup KeygenSetupWF KyberMismatchOnKeygen
   MacTagForgeryOrCollisionKg MatchesEventsAtKeygen MemoCollisionOnKeygen ModelRunWFN
   NextEventCollidesKeygen PreKeyRepKg ReadCollisionKeygen RealPrimsMatchKg RunMatchesKeygen
   RunRejectedKg TrialCtxKg activeBobBaseKeyKg allKeygenKemSeeds availableStatesKeygen
   bobDoneLrBaseKeysKg bobDonePqPksKg bobOpkTerm? bobPqskTerm? bobTrialsKeygen honestSaltsOfKeygen
   inputKindKg keygenCoinsLen keygenIkSec keygenKyberSeed? keygenLrKyberNonce keygenLrKyberSeed
   keygenOpkSec keygenOtKyberNonce keygenOtKyberSeed keygenRegId keygenSpkNonce keygenSpkSec
   partyKemSeeds plaintextTermsKg preKeyRepresentationsOnKeygen realOpaqueSem realXeddsaSignSym
   runEventOfKg runTraceN setupTraceN spqrHeadedKg trialTermsKg)
open DY.Libsignal.HwEvents (RunEvent)
open DY.Libsignal.PQXDH (
  BobKeyHandles HandshakeKeys PQXDHEvent PQXDHState PreKeyMsgHandles agree errToOption
  isCanonicalKey opkUsedB pqxdhIkm pqxdhKdf pqxdhLabel serializedIk
)
open DY.Libsignal.PQXDH.Refinement (
  PreKeyFields X25519TorsionFree kyberDecapsSymbol kyberEncapsSymbol parsePreKey parsePreKeyWire
  preKeySpqrIndex
)
open DY.Libsignal.Refinement (aesCbcDecryptSymbol sha256CompressFunction)
open DY.Libsignal.TripleRatchet (
  RecvChain TRSignalMsg TRState chainKeyAt computeMac consumeMessageKey createChain hkdfBlock1
  hmac kdfCk kdfRk litByte maxForwardJumps messageVersion parseTrSignalMsg skippedSeeds
  spqrB2A trHonestWireMsg trMsgKeys zeroSalt
)
open DY.PQKem (kemDecap kemEncap kemPk kemRejKey)
open DY.Trunc (trunc8)
open DY.X25519 (isLowOrderKey leValue normalizeX25519Key p25519)
open SignalPqxdh.Model (acceptKeys)
open Symbolic.Proofs.DyWP.GhostFrame (
  finalInitIdsKg gammaAgreeLt_of_addr_sigma gammaAgreeLt_rev_of_addr_sigma
  kyberMismatchOnKeygen_congr_of_gammaAgree
  lt_of_stampsLt_randTerm matchesEventsAtKeygen_congr_of_stampsLt
  preKeyRepresentationsOnKeygen_congr_of_traceEntriesLt readCollisionKeygen_congr_of_gammaAgree
  stampsLt_bobDoneLrBaseKeysKg visStampsLt_of_matchesEventsAtKeygen
)
open Symbolic.Proofs.DyWP.TraceWP (
  aliceKemLen32_of_matchesEventsKeygen hmac_wire_attackerKnows_inv_memo_of_kdf
  macKdfSafe_kg_trunc8_inv_strong noCorruptReg_of_matchesEventsAtKeygen
  ptEntry_mem_vis_is_randTerm32 runSteps_reachable traceIkOk_runTraceN traceOkR_runTraceN
  trStateStoredAt_of_mem_availableStatesKeygen trunc8_not_mem_plaintextTermsKg
)
open Symbolic.Proofs.Keygen.BootBridge (toByteVec_toList_of_len)
open Symbolic.Proofs.Keygen.PqPartyInvN (expectedKyberKey)
open Symbolic.Proofs.Keygen.SlotCommon (
  assumedInjectiveKg_trunc8 exists_trWire_rep_with_pqTerm_kg getKey_eq_some_of_at?_kg
  le_append_of_le lt_length_of_mem_setupRandomsAtN mem_of_lookup_eq_some pqEvents_append_nonPQ
  randTerm_inj spqrHeadedKg_litOf spqrHeadedKg_trunc8 trMsgKeys_attackerKnows
)
open Symbolic.Proofs.Keygen.SlotEnv (
  at?_some_of_le explainsKeygen_snoc_rejected_run gamma_randTerm_pos mem_setupRandomsAtN_of_at?
  modelRunWFN_append_noLoad not_readCollisionKeygen_snoc_rejected runSteps_append runSteps_le
  setupTraceN_full_layout stepIn_next stepIn_ok stepIn_preCond_of step_le_next stepsWF_append_iff
)
open Symbolic.Swarm.COMPOSED.CompInv (AliceSlot spqrInv_of_reachable)
open Symbolic.Swarm.COMPOSED.CompTermAlgebra (
  kemRejKey_ne_kemEncap_snd view_concat_kemEncap_snd view_concat_kemRejKey
)
open Symbolic.Swarm.CREF
  (CBadSigmaFrame StOpt bobOpkPk_eq bobStartTr cBadSigmaFrame_updateFreshAt
   cbadG2_gammaAgree_of_sigmaFrame cbadG2_gamma_eq cbadG2_stampsLt_getMessageSentAt_of_entries)
open Symbolic.Swarm.CREF.Cli (
  ecKey_pubBytes_eq_djbKey_keyPairOf externContractsHoldCli_interpOfParams
  hmacFnOf_interpOfParams interpOfParams interpOfParams_other kyberDecapsBytes_interpOfParams
  mlkemOf_interpOfParams modelAgree_interpOfParams pubBytes_interpOfParams
  sha256CompressFunction_interpOfParams
)
open Symbolic.Swarm.CREF.Cli.Slots (
  acceptSt0ModelInvs_of_initializeRecipientSession bobSaltSeed_keys_of_st0Invs
  isCanonical_modelPrims_inv keyPairOf_bytesToVec_privateKey_eq_ofFn ofU8_toU8_id
  rpkModelHookBridge_interpOfParams rpkNew_acceptKeys_eq_pqxdhKdfBytes
  rpkNew_acceptKeys_some_guards signalMessage_tryFrom_ok_serialized_and_len
  spqrPq_init_b2a_eq_spqrInitOf theirId_eq_of_idPub_toList toU8_ofU8_id
  tryDecryptFromRecord_ok_to_emptyAsNone u8Vec_toU8_of_length vector_eq_ofFn_getD_of_toList_eq
  verifyMac_true_imp_bobExpectedMacBytes version_eq_four_of_st0_eq
  x25519_modelPrims_keyPairOf_bytesToVec
)
open Symbolic.Swarm.CREF.CliPure (
  ckOut ckOut_align ckOut_hkdfBlock2_split_of_ak ckOut_ne_hkdfBlock1 createChain_snd_eq
  pqxdhKdf_ck_eq rpk_getMessageSentAt_of_at? spineRk_chainKeyAt spineRk_ckOut spineRk_mono
  stored_rk_form x25519LowOrder_false_of_gamma_notLow
)
open Symbolic.Swarm.CREF.G1bAux (spineRk_of_chainKeyAt)
open Symbolic.Swarm.CREF.Stage1Kyber (
  errToOption_kemDecap_eq_some_iff gamma'_pack_random gamma_kemEncap_fst gamma_kemEncap_snd
  gamma_kemPk_eq gamma_kemRejKey_eq
)
open Symbolic.Swarm.CREF.TR (
  EvE NetE RndE StE at?_append_eq attackerKnows_of_at?_network
  attackerKnows_ratchetKey_and_wire_of_parseTrSignalMsg bobExpectedMacBytes bobSaltSeedBytes
  consumeMessageKey_index_zero createChainKeyBytes dhAgreeBytes ekBytes gamma_agree
  gamma_chainKeyAt gamma_computeMac gamma_concat gamma_createChain_snd gamma_dhPk
  gamma_kdfCk_snd gamma_pqxdhIkm gamma_pqxdhKdf gamma_serializedIk gamma_trMsgKeys_cipherKey
  gamma_trMsgKeys_iv gamma_trMsgKeys_macKey gamma_trunc8 pqxdhIkmBytes
  spqrRecv_init_b2a_of_gamma_ne_nil
)
open Symbolic.Swarm.CREF.TR.FreshSigma (StampsLt traceEntriesLt_of_reachable)
open Symbolic.Swarm.CREF.TR.G1 (
  HonestKdfOut RecvChainSpine activeRecvChainSpine_imp_recvChainSpine attackerKnows_chainKeyAt_srk
  chainKeyAt_succ_eq_kdfCk_fst concat_injective consumeMessageKey_eq_spine gamma_eq_of_shape_eq
  gamma_kdfExtract_tr jRkSpine_reachable kdfExtract_injective notSpqrHeaded
  stCksIsCreateChain_of_stored stRkSpine_of_stored
)
open Symbolic.Swarm.CREF.TR.G1.ShapeModKem (KemLeaf)
open Symbolic.Swarm.CREF.TR.G1.Spine (
  AliceKemLen32 EkAt IkAt IkmRoleHoles LoggedIkmRk OpkAt SkippedSeedLogged SpineRk SpkAt ak_concat
  ak_hkdfBlock1 ak_hkdfBlock2 ak_hmac ak_lit ak_split attackerKnows_x25519Key ekAt_ikAt_false
  ekAt_opkAt_false ekAt_spkAt_false ikAt_spkAt_false loggedIkmRk_roleHoles no7_lit no7_wr2 no7_x1
  peel_outer randTerm32_injective shape_concat_ne_dh shape_lit_wr_ne_pq shape_literal_ne_dh
  spStateRk_of_trStoredAt
)
open Symbolic.Swarm.CREF.TR.RecvRep (
  gamma_litOf gamma_x25519KeyTerm knows_litOf knows_x25519KeyTerm length_litOf x25519KeyTerm
)
open Symbolic.Swarm.TRREF.SpqrSemOf (bytesToVec)

/-! ## 1. Coin-Slice Lengths, Index Dispatch, and `bobKeyHandlesOf` -/

private theorem clamp_length (xs : HwBytes) : (clamp xs).length = xs.length := by
  unfold clamp; split <;> simp

private theorem slice_clamp_len (xs : HwBytes) (off len : Nat) (h : off + len ≤ xs.length) :
    (clamp (DY.Libsignal.Refinement.slice xs off len)).length = len := by
  rw [clamp_length]; unfold DY.Libsignal.Refinement.slice; simp; omega

theorem keygenIkSec_length {coins : HwBytes} {n : Nat} (h : coins.length = keygenCoinsLen n) :
    (keygenIkSec coins).length = 32 :=
  slice_clamp_len coins 0 32 (by simp [keygenCoinsLen] at h; omega)

theorem keygenSpkSec_length {coins : HwBytes} {n : Nat} (h : coins.length = keygenCoinsLen n) :
    (keygenSpkSec coins).length = 32 :=
  slice_clamp_len coins 36 32 (by simp [keygenCoinsLen] at h; omega)

private theorem keygenOpkSec_length {coins : HwBytes} {n k : Nat}
    (h : coins.length = keygenCoinsLen n) (hk : k < n) :
    (keygenOpkSec coins k).length = 32 :=
  slice_clamp_len coins (452 + 352 * k) 32 (by simp [keygenCoinsLen] at h; omega)

private theorem bv32_toNat_ofNat_small {k : Nat} (hk : k < 2 ^ 32) :
    (BitVec.ofNat 32 k).toNat = k := by
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk]

private theorem bobPqskTerm?_ot (ks : KeygenSetup) {idx : Nat} (hn : ks.nB ≤ 100) (hidx : idx < ks.nB) :
    bobPqskTerm? ks (BitVec.ofNat 32 (idx + 2)) = some (randTerm (26 + 10 * idx) 64) := by
  have hto : (BitVec.ofNat 32 (idx + 2)).toNat = idx + 2 := bv32_toNat_ofNat_small (by omega)
  have hne : BitVec.ofNat 32 (idx + 2) ≠ 1#32 := fun heq => by
    have := congrArg BitVec.toNat heq; rw [hto] at this; simp at this
  unfold bobPqskTerm?
  simp only [hne, ↓reduceIte, hto, show 2 ≤ idx + 2 ∧ idx + 2 ≤ ks.nB + 1 by omega,
    Nat.add_sub_cancel, and_self]

private theorem keygenKyberSeed?_eq_some_iff {coins : HwBytes} {n : Nat} {kid : BitVec 32}
    {seed : HwBytes} :
    keygenKyberSeed? coins n kid = some seed ↔
      (kid = 1#32 ∧ seed = keygenLrKyberSeed coins) ∨
      (2 ≤ kid.toNat ∧ kid.toNat ≤ n + 1 ∧ seed = keygenOtKyberSeed coins (kid.toNat - 2)) := by
  unfold keygenKyberSeed?; split_ifs with h1 h2
  · subst h1; simp [eq_comm]
  · simp [h1, h2.1, h2.2, eq_comm]
  · exact ⟨(by rintro ⟨⟩), by rintro (⟨rfl, _⟩ | ⟨_, _, _⟩) <;> tauto⟩

private theorem bobPqskTerm?_eq_some_iff {ks : KeygenSetup} {kid : BitVec 32} {t : Bytes} :
    bobPqskTerm? ks kid = some t ↔
      (kid = 1#32 ∧ t = randTerm 16 64) ∨
      (2 ≤ kid.toNat ∧ kid.toNat ≤ ks.nB + 1 ∧ t = randTerm (26 + 10 * (kid.toNat - 2)) 64) := by
  unfold bobPqskTerm?; split_ifs with h1 h2
  · subst h1; simp [eq_comm]
  · simp [h1, h2.1, h2.2, eq_comm]
  · exact ⟨(by rintro ⟨⟩), by rintro (⟨rfl, _⟩ | ⟨_, _, _⟩) <;> tauto⟩

private theorem bobOpkTerm?_eq_some_iff {ks : KeygenSetup} {opkId : BitVec 32} {t : Bytes} :
    bobOpkTerm? ks opkId = some t ↔
      1 ≤ opkId.toNat ∧ opkId.toNat ≤ ks.nB ∧ t = randTerm (22 + 10 * (opkId.toNat - 1)) 32 := by
  unfold bobOpkTerm?; split_ifs with h
  · simp [h.1, h.2, eq_comm]
  · exact ⟨(fun h => nomatch h), fun ⟨h1, h2, _⟩ => h ⟨h1, h2⟩⟩

private theorem keygenKyberSeed?_mem_allKeygenKemSeeds {ks : KeygenSetup} {kid : BitVec 32}
    {seed : HwBytes} (h : keygenKyberSeed? ks.coinsB ks.nB kid = some seed) :
    seed ∈ allKeygenKemSeeds ks := by
  unfold allKeygenKemSeeds partyKemSeeds; rw [List.mem_append]; right
  rcases keygenKyberSeed?_eq_some_iff.mp h with ⟨_, rfl⟩ | ⟨hge, hle, rfl⟩
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_map.mpr ⟨kid.toNat - 2, List.mem_range.mpr (by omega), rfl⟩)

private theorem ks_fresh_opkB (ks : KeygenSetup) {k : Nat} (hk : k < ks.nB) :
    ks.fresh (22 + 10 * k) 32 = keygenOpkSec ks.coinsB k := by
  unfold KeygenSetup.fresh; simp [show 22 + 10 * k < 22 + 10 * ks.nB by omega,
    show 22 + 10 * k ≠ 5 ∧ 22 + 10 * k ≠ 10 ∧ 22 + 10 * k ≠ 11 ∧ 22 + 10 * k ≠ 16 ∧ 22 + 10 * k ≠ 17 by omega]

private theorem ks_fresh_otKyberB (ks : KeygenSetup) {k : Nat} (hk : k < ks.nB) :
    ks.fresh (26 + 10 * k) 64 = keygenOtKyberSeed ks.coinsB k := by
  unfold KeygenSetup.fresh; simp [show 26 + 10 * k < 22 + 10 * ks.nB by omega,
    show 26 + 10 * k ≠ 5 ∧ 26 + 10 * k ≠ 10 ∧ 26 + 10 * k ≠ 11 ∧ 26 + 10 * k ≠ 16 ∧ 26 + 10 * k ≠ 17 by omega,
    show (26 + 10 * k - 22) / 10 = k by omega, show (26 + 10 * k - 22) % 10 = 4 by omega]

/-- Exact `BobKeyHandles` in `setupTraceN ks` for Bob's `(kpkId, opkId)` pair. -/
@[expose] def bobKeyHandlesOf (kpkId : BitVec 32) (opkId : Option (BitVec 32)) : BobKeyHandles where
  ik := 9
  spk := 13
  pqspk := if kpkId = 1#32 then 19 else 29 + 10 * (kpkId.toNat - 2)
  opk := opkId.map fun j => 24 + 10 * (j.toNat - 1)

/-! ## 2. Multi-Key `gamma` Concretization, `bobTrialsKeygen`, and Clamped `.leakPq` -/

private theorem gamma_randTerm_of_setup {interp : ExternInterpretation}
    {ks : KeygenSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    (hsetup : GhostAndSemMatchKeygenSetup interp kyber1024KeyPair ks S g)
    {ts n : Nat} (hn : n ≠ 0) (hat : (setupTraceN ks).at? ts = some (RndE n)) :
    gamma interp S g (randTerm ts n) = ks.fresh ts n := by
  rw [gamma_randTerm_pos _ _ _ _ _ hn, hsetup.1 (ts, n) (mem_setupRandomsAtN_of_at? hat)]

/-- Multi-key generalization of `IC13_Stage1Kyber.gamma_bobKemShare` across all `1 + ks.nB` Bob
Kyber pre-keys (`kpkId = 1` last-resort and `kpkId ∈ 2..=ks.nB+1` one-time). -/
theorem gamma_bobKemShareN {interp : ExternInterpretation}
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {S : OpaqueSymbolSemantics} {g : Ghost}
    {p : PreKeyFields} {x : PreKeyRepKg} {kid : BitVec 32} {pqskTerm : Bytes} {seed : HwBytes}
    (hsetup : GhostAndSemMatchKeygenSetup interp kyber1024KeyPair ks S g)
    (hnkm : ¬ KyberMismatchOnKeygen interp kyber1024KeyPair ks S g p x)
    (hkid : p.kyberPreKeyId = some kid) (hterm : bobPqskTerm? ks kid = some pqskTerm)
    (hseed : keygenKyberSeed? ks.coinsB ks.nB kid = some seed)
    (hct_p : p.kyberCiphertext = some (kyberKey (gamma interp S g x.ct)))
    (hct_len : (gamma interp S g x.ct).length = 1568) :
    gamma interp S g ((errToOption (kemDecap pqskTerm x.ct)).getD (kemRejKey pqskTerm x.ct)) =
      (interp kyberDecapsSymbol [(kyber1024KeyPair seed).2, gamma interp S g x.ct]).getD [] := by
  have hseed_mem := keygenKyberSeed?_mem_allKeygenKemSeeds hseed
  have hg_pqsk : gamma interp S g pqskTerm = seed := by
    have L := setupTraceN_full_layout ks hwf
    rcases bobPqskTerm?_eq_some_iff.mp hterm with ⟨rfl, rfl⟩ | ⟨hge, hle, rfl⟩
    · rcases keygenKyberSeed?_eq_some_iff.mp hseed with ⟨_, rfl⟩ | ⟨hge', _, _⟩
      · exact gamma_randTerm_of_setup hsetup (by decide) L.rnd_lrB
      · simp at hge'
    · rcases keygenKyberSeed?_eq_some_iff.mp hseed with ⟨h1, _⟩ | ⟨_, _, rfl⟩
      · subst h1; simp at hge
      · rw [gamma_randTerm_of_setup hsetup (by decide) (L.bob_pairs _ (by omega)).2.2.2.1,
          ks_fresh_otKyberB ks (by omega)]
  have hpk_gamma : gamma interp S g (kemPk pqskTerm) = (kyber1024KeyPair seed).1 := by
    rw [gamma_kemPk_eq, hg_pqsk]; exact (hsetup.2 seed hseed_mem).1
  cases hdec : errToOption (kemDecap pqskTerm x.ct) with
  | none =>
    dsimp only [Option.getD]; rw [gamma_kemRejKey_eq, hg_pqsk]
    exact (hsetup.2 seed hseed_mem).2 _ hct_len
  | some ss =>
    dsimp only [Option.getD]
    obtain ⟨eTerm, hct_eq, hss_eq⟩ := errToOption_kemDecap_eq_some_iff.mp hdec
    have hct_gamma : (if (gamma interp S g eTerm).length = 32 then
          ((interp kyberEncapsSymbol [(kyber1024KeyPair seed).1, gamma interp S g eTerm]).getD []).take 1568
        else []) = gamma interp S g x.ct := by
      conv_rhs => rw [hct_eq, gamma_kemEncap_fst, hpk_gamma]
    have hss_gamma : gamma interp S g ss = if (gamma interp S g eTerm).length = 32 then
          ((interp kyberEncapsSymbol [(kyber1024KeyPair seed).1, gamma interp S g eTerm]).getD []).drop 1568
        else [] := by
      rw [hss_eq, gamma_kemEncap_snd, hpk_gamma]
    have he_len : (gamma interp S g eTerm).length = 32 := by
      by_contra hne; simp only [hne, ↓reduceIte] at hct_gamma; rw [← hct_gamma] at hct_len; simp at hct_len
    simp only [he_len, ↓reduceIte] at hct_gamma hss_gamma
    have henc : (interp kyberEncapsSymbol [(kyber1024KeyPair seed).1, gamma interp S g eTerm]).map
          (fun out => (out.take 1568, out.drop 1568)) =
        some (gamma interp S g x.ct, gamma interp S g ss) := by
      rcases hout : interp kyberEncapsSymbol [(kyber1024KeyPair seed).1, gamma interp S g eTerm] with _ | out <;>
        rw [hout] at hct_gamma hss_gamma
      · simp at hct_gamma; rw [hct_gamma] at hct_len; simp at hct_len
      · dsimp only [Option.getD] at hct_gamma hss_gamma; rw [← hct_gamma, hss_gamma]; rfl
    rw [Classical.byContradiction fun hne => hnkm
      ⟨kid, pqskTerm, seed, eTerm, gamma interp S g x.ct, gamma interp S g ss,
        hkid, hterm, hseed, hct_eq, he_len, hct_p, henc, hne⟩]

private theorem kyberMismatchOnKeygen_congr_ct {interp : ExternInterpretation}
    {kemKeyGen : HwBytes → HwBytes × HwBytes} {ks : KeygenSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {p : PreKeyFields} {x y : PreKeyRepKg}
    (h : x.ct = y.ct) :
    KyberMismatchOnKeygen interp kemKeyGen ks S g p x ↔
    KyberMismatchOnKeygen interp kemKeyGen ks S g p y := by
  unfold KyberMismatchOnKeygen; rw [h]

@[expose] def bobOpkKg? (ks : KeygenSetup) (p : PreKeyFields) : Option (Option Bytes) :=
  match p.preKeyId with
  | none => some none
  | some id => (bobOpkTerm? ks id).map some

@[expose] def bobPqskKg? (ks : KeygenSetup) (p : PreKeyFields) : Option Bytes :=
  p.kyberPreKeyId.bind (bobPqskTerm? ks)

@[expose] def bobTrialGuardKg (ks : KeygenSetup) (tr : ExecTrace) (p : PreKeyFields)
    (x : PreKeyRepKg) (msg : TRSignalMsg) (opk : Option Bytes) : Bool :=
  let ekBytes := ((p.baseKey.take 33).drop 1).map BitVec.toNat
  let rkBytes := p.inner.senderRatchetKey.bytes.toList.map BitVec.toNat
  decide (leValue ekBytes < p25519) && !isLowOrderKey ekBytes &&
    !DY.Libsignal.PQXDH.x25519LowOrder x.ek &&
    decide (msg.version = messageVersion) &&
    !isLowOrderKey rkBytes &&
    !DY.Libsignal.TripleRatchet.x25519LowOrder msg.ratchetKey &&
    opk.all fun s => !opkUsedB tr ks.bob (dhPk s)

@[expose] def bobHandshakeKeysKg (pqsk : Bytes) (opk : Option Bytes) (x : PreKeyRepKg) :
    HandshakeKeys :=
  let ss := (errToOption (kemDecap pqsk x.ct)).getD (kemRejKey pqsk x.ct)
  pqxdhKdf (pqxdhIkm (agree (dhPk (randTerm 0 32)) (randTerm 10 32))
    (agree x.ek (randTerm 5 32)) (agree x.ek (randTerm 10 32)) (opk.map (agree x.ek ·)) ss)

@[expose] def bobInitChainKg (keys : HandshakeKeys) (msg : TRSignalMsg) : RecvChain :=
  { ratchetKey := msg.ratchetKey,
    chainKey := (createChain keys.rk msg.ratchetKey (randTerm 10 32)).2,
    index := 0, rIdx := 2 }

private theorem bobTrialsKeygen_some_some {ks : KeygenSetup} {tr : ExecTrace} {p : PreKeyFields}
    {x : PreKeyRepKg} {msg : TRSignalMsg} {opk : Option Bytes} {pqsk seed : Bytes} {c' : RecvChain}
    (hopk : bobOpkKg? ks p = some opk) (hpq : bobPqskKg? ks p = some pqsk)
    (hguard : bobTrialGuardKg ks tr p x msg opk = true)
    (hcmk : consumeMessageKey (bobInitChainKg (bobHandshakeKeysKg pqsk opk x) msg) msg.counter =
      some (seed, c')) :
    let keys := bobHandshakeKeysKg pqsk opk x
    let c := bobInitChainKg keys msg
    let own := ((DY.Spqr.spqrRecv (DY.Spqr.spqrInit keys.pqr spqrB2A)
      msg.pqRatchet (preKeySpqrIndex p)).map (·.2)).toList
    bobTrialsKeygen ks tr p x msg =
      [{ peerIk := serializedIk (dhPk (randTerm 0 32)),
         myIk := serializedIk (dhPk (randTerm 5 32)),
         extra := [keys.rk, keys.ck, keys.pqr, c.chainKey, c'.chainKey] ++ skippedSeeds c msg.counter,
         ownSalts := own, seed? := some seed }] := by
  unfold bobTrialsKeygen
  change (match bobOpkKg? ks p, bobPqskKg? ks p with
    | some opk0, some pqsk0 =>
      if !bobTrialGuardKg ks tr p x msg opk0 then ([] : List TrialCtxKg)
      else
        let keys := bobHandshakeKeysKg pqsk0 opk0 x; let c := bobInitChainKg keys msg
        match consumeMessageKey c msg.counter with
        | none =>
            [TrialCtxKg.mk (serializedIk (dhPk (randTerm 0 32)))
              (serializedIk (dhPk (randTerm 5 32)))
              [keys.rk, keys.ck, keys.pqr, c.chainKey] [] none]
        | some (s, c') =>
            [TrialCtxKg.mk (serializedIk (dhPk (randTerm 0 32)))
              (serializedIk (dhPk (randTerm 5 32)))
              ([keys.rk, keys.ck, keys.pqr, c.chainKey, c'.chainKey] ++
                skippedSeeds c msg.counter)
              ((DY.Spqr.spqrRecv (DY.Spqr.spqrInit keys.pqr spqrB2A)
                msg.pqRatchet (preKeySpqrIndex p)).map Prod.snd).toList (some s)]
    | _, _ => []) = _
  rw [hopk, hpq]; simp only [hguard, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hcmk]

/-! ## 3. Multi-Key Bob Pre-Key Coupling Seam (`BobKeyStoreInvN`, `BobRecvStepInvN`, `BobPrekeyRecvContract`) -/

/-- Minimal address-agnostic Bob key-store invariant (8 pure `PqParty` fields). -/
structure BobKeyStoreInvN (interp : ExternInterpretation) (ks : KeygenSetup)
    (accepted : List HwBytes) (st : PqParty) : Prop where
  me_eq : st.me = ⟨toByteVec 32 (keygenIkSec ks.coinsB), keygenRegId ks.coinsB⟩
  peerId_eq : st.peerId = some ⟨⟨toByteVec 32 (pubBytes interp (keygenIkSec ks.coinsA))⟩⟩
  signed_eq :
    let spkSec := keygenSpkSec ks.coinsB
    let spkSig := realXeddsaSignSym (keygenIkSec ks.coinsB) (keygenSpkNonce ks.coinsB)
      (0x05#8 :: pubBytes interp spkSec)
    st.signed = [(1#32, ⟨toByteVec 32 spkSec, toByteVec 64 spkSig, 0#64⟩)]
  oneTime_len : st.oneTime.length = ks.nB
  oneTime_entries : ∀ k, k < ks.nB →
      st.oneTime[k]? = some (BitVec.ofNat 32 (k + 1), some (toByteVec 32 (keygenOpkSec ks.coinsB k))) ∨
      st.oneTime[k]? = some (BitVec.ofNat 32 (k + 1), none)
  kyberOneTime_len : st.kyberOneTime.length = ks.nB
  kyberOneTime_entries : ∀ k, k < ks.nB → st.kyberOneTime[k]? = some (BitVec.ofNat 32 (k + 2),
          some (expectedKyberKey (keygenIkSec ks.coinsB) (keygenOtKyberSeed ks.coinsB k)
            (keygenOtKyberNonce ks.coinsB k))) ∨
      st.kyberOneTime[k]? = some (BitVec.ofNat 32 (k + 2), none)
  kyberLastResort_inv : ∃ seen, st.kyberLastResort =
        [(1#32, expectedKyberKey (keygenIkSec ks.coinsB) (keygenLrKyberSeed ks.coinsB)
          (keygenLrKyberNonce ks.coinsB), seen)] ∧
      (∀ q ∈ seen, q.1 = 1#32) ∧
      (∀ bk : HwBytes, bk ∈ accepted ↔ ∃ v : List.Vector (BitVec 8) 32, bk = djbKey v ∧ (1#32, v) ∈ seen)

private theorem peerId_eq_of_trusts_bobKeyStore {interp : ExternInterpretation} {ks : KeygenSetup}
    {accepted : List HwBytes} {st : PqParty} {k : IdentityKey}
    (hinv : BobKeyStoreInvN interp ks accepted st) (ht : st.trusts k = true) :
    some k = st.peerId := by
  rw [hinv.peerId_eq]
  unfold CryptoVerification.SignalSession.PqParty.trusts at ht
  rw [hinv.peerId_eq] at ht
  exact congrArg some (of_decide_eq_true ht).symm

private theorem lookup_ot_some_inv {α : Type} {l : List (BitVec 32 × Option α)}
    {base n : Nat} {f : Nat → α} (hlen : l.length = n)
    (hent : ∀ k, k < n →
      l[k]? = some (BitVec.ofNat 32 (k + base), some (f k)) ∨
      l[k]? = some (BitVec.ofNat 32 (k + base), none))
    {id : BitVec 32} {val : α} (hlk : List.lookup id l = some (some val)) :
    ∃ idx, idx < n ∧ id = BitVec.ofNat 32 (idx + base) ∧
      l[idx]? = some (BitVec.ofNat 32 (idx + base), some (f idx)) ∧ val = f idx := by
  obtain ⟨idx, hidx_len, hidx_eq⟩ := List.getElem_of_mem (mem_of_lookup_eq_some hlk)
  have hidx : idx < n := hlen ▸ hidx_len
  have hget : l[idx]? = some (id, some val) := by rw [List.getElem?_eq_getElem hidx_len, hidx_eq]
  rcases hent idx hidx with hsome | hnone
  · rw [hget] at hsome
    obtain ⟨rfl, hv⟩ := Prod.mk.inj (Option.some.inj hsome)
    exact ⟨idx, hidx, rfl, (Option.some.inj hv) ▸ hget, Option.some.inj hv⟩
  · rw [hget] at hnone
    cases (Prod.mk.inj (Option.some.inj hnone)).2

theorem preKeysNamedBy_of_bobKeyStore {interp : ExternInterpretation}
    {ks : KeygenSetup} {accepted : List HwBytes} {st : PqParty}
    (h : BobKeyStoreInvN interp ks accepted st)
    {m : PreKeyMessageFields} {k : ResponderPreKeySecrets} (hk : preKeysNamedBy st m = some k) :
    m.spkId = 1#32 ∧ k.spkId = 1#32 ∧ k.spkPriv = toByteVec 32 (keygenSpkSec ks.coinsB) ∧
    ((m.kpkId = 1#32 ∧ k.kpkId = 1#32 ∧
      k.kpkPub = (expectedKyberKey (keygenIkSec ks.coinsB) (keygenLrKyberSeed ks.coinsB)
        (keygenLrKyberNonce ks.coinsB)).pub ∧
      k.kpkSec = (expectedKyberKey (keygenIkSec ks.coinsB) (keygenLrKyberSeed ks.coinsB)
        (keygenLrKyberNonce ks.coinsB)).sec) ∨
     (∃ idx, idx < ks.nB ∧ m.kpkId = BitVec.ofNat 32 (idx + 2) ∧ k.kpkId = BitVec.ofNat 32 (idx + 2) ∧
      st.kyberOneTime[idx]? = some (BitVec.ofNat 32 (idx + 2),
          some (expectedKyberKey (keygenIkSec ks.coinsB) (keygenOtKyberSeed ks.coinsB idx)
            (keygenOtKyberNonce ks.coinsB idx))) ∧
      k.kpkPub = (expectedKyberKey (keygenIkSec ks.coinsB) (keygenOtKyberSeed ks.coinsB idx)
        (keygenOtKyberNonce ks.coinsB idx)).pub ∧
      k.kpkSec = (expectedKyberKey (keygenIkSec ks.coinsB) (keygenOtKyberSeed ks.coinsB idx)
        (keygenOtKyberNonce ks.coinsB idx)).sec)) ∧
    ((m.opkId = none ∧ k.opk = none) ∨ (∃ idx, idx < ks.nB ∧ m.opkId = some (BitVec.ofNat 32 (idx + 1)) ∧
      st.oneTime[idx]? = some (BitVec.ofNat 32 (idx + 1), some (toByteVec 32 (keygenOpkSec ks.coinsB idx))) ∧
      k.opk = some (BitVec.ofNat 32 (idx + 1), toByteVec 32 (keygenOpkSec ks.coinsB idx)))) := by
  obtain ⟨seen, hklr, _, _⟩ := h.kyberLastResort_inv
  unfold preKeysNamedBy at hk
  rw [h.signed_eq] at hk; simp only [List.lookup] at hk
  cases hsp : m.spkId == 1#32
  · simp [hsp] at hk
  · have hsp_eq : m.spkId = 1#32 := eq_of_beq hsp
    simp only [hsp] at hk
    split at hk
    · cases hk
    · rename_i kyber hky_eq
      have hlr_case : (List.lookup m.kpkId st.kyberLastResort).map Prod.fst = some kyber →
          m.kpkId = 1#32 ∧ kyber = expectedKyberKey (keygenIkSec ks.coinsB)
            (keygenLrKyberSeed ks.coinsB) (keygenLrKyberNonce ks.coinsB) := fun hl => by
        rw [hklr] at hl; simp only [List.lookup] at hl
        cases hkp : m.kpkId == 1#32
        · simp [hkp] at hl
        · simp only [hkp, Option.map_some, Option.some.injEq] at hl
          exact ⟨eq_of_beq hkp, hl.symm⟩
      have hky_cases : (m.kpkId = 1#32 ∧
            kyber = expectedKyberKey (keygenIkSec ks.coinsB) (keygenLrKyberSeed ks.coinsB)
              (keygenLrKyberNonce ks.coinsB)) ∨
          (∃ idx, idx < ks.nB ∧ m.kpkId = BitVec.ofNat 32 (idx + 2) ∧ st.kyberOneTime[idx]? =
              some (BitVec.ofNat 32 (idx + 2),
                some (expectedKyberKey (keygenIkSec ks.coinsB) (keygenOtKyberSeed ks.coinsB idx)
                  (keygenOtKyberNonce ks.coinsB idx))) ∧
            kyber = expectedKyberKey (keygenIkSec ks.coinsB) (keygenOtKyberSeed ks.coinsB idx)
              (keygenOtKyberNonce ks.coinsB idx)) := by
        rcases hlk : List.lookup m.kpkId st.kyberOneTime with _ | _ | ky <;> rw [hlk] at hky_eq
        case some.some => cases Option.some.inj hky_eq; exact Or.inr (lookup_ot_some_inv h.kyberOneTime_len h.kyberOneTime_entries hlk)
        all_goals exact Or.inl (hlr_case hky_eq)
      obtain ⟨opk, rfl, hop_out⟩ : ∃ opk,
          k = ⟨m.spkId, toByteVec 32 (keygenSpkSec ks.coinsB), m.kpkId, kyber.pub, kyber.sec, opk⟩ ∧
          ((m.opkId = none ∧ opk = none) ∨ (∃ idx, idx < ks.nB ∧ m.opkId = some (BitVec.ofNat 32 (idx + 1)) ∧
            st.oneTime[idx]? = some (BitVec.ofNat 32 (idx + 1), some (toByteVec 32 (keygenOpkSec ks.coinsB idx))) ∧
            opk = some (BitVec.ofNat 32 (idx + 1), toByteVec 32 (keygenOpkSec ks.coinsB idx)))) := by
        rcases hop : m.opkId with _ | j <;> rw [hop] at hk
        · simp only [Option.map_some, Option.some.injEq] at hk; exact ⟨none, hk.symm, Or.inl ⟨rfl, rfl⟩⟩
        · dsimp only at hk
          rcases hlk_o : List.lookup j st.oneTime with _ | _ | sk <;> rw [hlk_o] at hk <;> [cases hk; cases hk; skip]
          simp only [Option.map_some, Option.some.injEq] at hk
          obtain ⟨idx, hidx, hj_eq, hget, rfl⟩ := lookup_ot_some_inv h.oneTime_len h.oneTime_entries hlk_o
          exact ⟨_, hk.symm, Or.inr ⟨idx, hidx, congrArg some hj_eq, hget, by rw [hj_eq]⟩⟩
      exact ⟨hsp_eq, hsp_eq, rfl,
        hky_cases.imp (fun ⟨h1, hr⟩ => ⟨h1, h1, hr ▸ rfl, hr ▸ rfl⟩)
          (fun ⟨idx, hi, h2, hg, hr⟩ => ⟨idx, hi, h2, h2, hg, hr ▸ rfl, hr ▸ rfl⟩), hop_out⟩

/-- Coupling invariant between Bob's on-disk pre-key store (`stB`, `accepted`) and every clean
explained prefix `(g', ss', vis')` of `evs₁`. -/
structure BobRecvStepInvN {Rel : Inputs → Option Outcome → Prop}
    (interp : ExternInterpretation) (ks : KeygenSetup) (kb : KeygenBoot Rel ks)
    (S : OpaqueSymbolSemantics) (stB : PqParty) (accepted : List HwBytes) (evs₁ : List CliEventKg) :
    Prop where
  lr_baseKeys_in_accepted : ∀ g' ss' vis',
      ExplainsKeygen interp kyber1024KeyPair ks kb S g' ss' vis' evs₁ →
      ¬ ReadCollisionKeygen interp kyber1024KeyPair ks S g' ss' evs₁ →
      ∀ ek ∈ bobDoneLrBaseKeysKg (runTraceN ks ss'), ecKey (gamma interp S g' ek) ∈ accepted
  ot_kyber_fresh_of_unused : ∀ g' ss' vis',
      ExplainsKeygen interp kyber1024KeyPair ks kb S g' ss' vis' evs₁ →
      ¬ ReadCollisionKeygen interp kyber1024KeyPair ks S g' ss' evs₁ →
      ∀ kidx, kidx < ks.nB →
        (∃ ky, stB.kyberOneTime[kidx]? = some (BitVec.ofNat 32 (kidx + 2), some ky)) →
        kemPk (randTerm (26 + 10 * kidx) 64) ∉ bobDonePqPksKg (runTraceN ks ss')
  opk_unused_of_present : ∀ g' ss' vis',
      ExplainsKeygen interp kyber1024KeyPair ks kb S g' ss' vis' evs₁ →
      ¬ ReadCollisionKeygen interp kyber1024KeyPair ks S g' ss' evs₁ →
      ∀ oidx, oidx < ks.nB →
        (∃ sk, stB.oneTime[oidx]? = some (BitVec.ofNat 32 (oidx + 1), some sk)) →
        opkUsedB (runTraceN ks ss') ks.bob (dhPk (randTerm (22 + 10 * oidx) 32)) = false

/-- Post-boot functional-correctness contract for a non-promote Bob pre-key `recv` call `c`. -/
structure BobPrekeyRecvContract (stB : PqParty) (c : CliCallKg) (code : Nat) (out : HwBytes) :
    Prop where
  exit_zero_model : code = 0 → ∃ (body : HwBytes) (q : PreKeyFields) (m : PreKeyMessageFields)
      (k : ResponderPreKeySecrets) (dk : SignalPqxdh.DRKey)
      (st1 : PqParty) (expected : Option HwBytes)
      (st_dec : SessionState HwBytes) (X : UnreachedPqxdhPrimitives),
      c.stdin = wirePrekey :: body ∧
      parsePreKey body = some q ∧
      q.version = 4 ∧
      m.inner = q.message ∧
      q.preKeyId = m.opkId ∧
      q.signedPreKeyId = m.spkId ∧
      q.kyberPreKeyId = some m.kpkId ∧
      q.kyberCiphertext = some (kyberKey m.kyberCt.toList) ∧
      q.baseKey.take 33 = djbKey m.baseKey ∧
      q.identityKey.take 33 = djbKey m.idPub ∧
      SignalMessage.tryFrom protoSignalCodec m.inner = .ok q.inner ∧
      stB.trusts ⟨⟨m.idPub⟩⟩ = true ∧
      preKeysNamedBy stB m = some k ∧
      m.spkId = k.spkId ∧ m.kpkId = k.kpkId ∧
      acceptKeys (modelPrims X realPEParams) (acceptInput realPEParams stB.me k m) = some dk ∧
      SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams) expected
        q.inner .preKey (bytesToKey32 c.coins)
        (initializeRecipientSession (pqxdhSpqrSession realPEParams)
          ⟨(keyPairOf realPEParams.C stB.me.idPriv).publicKey⟩
          ⟨⟨m.idPub⟩⟩ (keyPairOf realPEParams.C k.spkPriv)
          (bytesToKey32 (ofU8 dk.rootKey))
          (bytesToKey32 (ofU8 dk.chainKey))
          (bytesToKey32 (ofU8 dk.pqrKey))) = (.ok out, st_dec) ∧
      markKyberUsed stB m = some st1

/-! ## 4. Multi-Key Binary-to-Crypto Contract, `gamma` Agreement, and Representation Non-Emptiness -/

private theorem toByteVec_eq_bytesToVec_of_len {n : Nat} {b : HwBytes} (h : b.length = n) :
    toByteVec n b = bytesToVec n b := by
  apply List.Vector.eq
  rw [toByteVec_toList_of_len h]
  unfold bytesToVec
  change b = (b ++ List.replicate n 0#8).take n
  rw [List.take_append_of_le_length (Nat.le_of_eq h.symm), List.take_of_length_le (Nat.le_of_eq h)]

private theorem kyber1024KeyPair_snd_len (seed : HwBytes) : (kyber1024KeyPair seed).2.length = 3168 := by
  dsimp only [kyber1024KeyPair]; exact List.Vector.toList_length _

/-- Synthetic single-key `ProtocolSetup` carrying Bob's chosen `(kseed, opkSec?)`. -/
@[expose] noncomputable def syntheticSetupKg (ks : KeygenSetup) (kseed : HwBytes)
    (opkSec? : Option HwBytes) : DY.Libsignal.Composed.Refinement.ProtocolSetup where
  alice := ks.alice
  bob := ks.bob
  withOpk := opkSec?.isSome
  regIdA := keygenRegId ks.coinsA
  regIdB := keygenRegId ks.coinsB
  spkId := 1#32
  kpkId := 1#32
  opkId := 1#32
  kyberSecB := kyberKey (kyber1024KeyPair kseed).2
  fresh := fun ts n =>
    if ts = 0 ∧ n = 32 then keygenIkSec ks.coinsA
    else if ts = 5 ∧ n = 32 then keygenIkSec ks.coinsB
    else if ts = 10 ∧ n = 32 then keygenSpkSec ks.coinsB
    else if ts = 16 ∧ n = 64 then kseed
    else if ts = 22 ∧ n = 32 then opkSec?.getD (List.replicate 32 0#8)
    else List.replicate n 0#8
  opaqueBytes := fun _ => []

theorem syntheticSetupKg_secretBytes (ks : KeygenSetup) (hwf : KeygenSetupWF ks)
    (kseed : HwBytes) (opkSec? : Option HwBytes) :
    let r := syntheticSetupKg ks kseed opkSec?
    secretBytes r 0 = keygenIkSec ks.coinsA ∧
    secretBytes r 1 = keygenIkSec ks.coinsB ∧
    secretBytes r 2 = keygenSpkSec ks.coinsB ∧
    (∀ sk, opkSec? = some sk → secretBytes r 6 = sk) := by
  have hs := Symbolic.Swarm.CREF.TR.secretBytes_eq (syntheticSetupKg ks kseed opkSec?) hwf.1
  refine ⟨by rw [hs.1]; rfl, by rw [hs.2.1]; rfl, by rw [hs.2.2.1]; rfl, fun sk hsk => ?_⟩
  have hw : (syntheticSetupKg ks kseed opkSec?).withOpk = true := by simp [syntheticSetupKg, hsk]
  rw [hs.2.2.2.2 hw]; simp [syntheticSetupKg, hsk]

theorem syntheticSetupKg_kyberDecapsBytes (interp : ExternInterpretation)
    (ks : KeygenSetup) (kseed : HwBytes) (opkSec? : Option HwBytes) (ct : HwBytes) :
    kyberDecapsBytes interp (syntheticSetupKg ks kseed opkSec?) ct =
      interp kyberDecapsSymbol [(kyber1024KeyPair kseed).2, ct] := rfl

private structure RecvAcceptContractKg (interp : ExternInterpretation) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (stB : PqParty) (b pt : HwBytes) (q : PreKeyFields)
    (kpkId : BitVec 32) (pqskTerm : Bytes) (kseed ct_wire : HwBytes)
    (opkTerm? : Option Bytes) (opkSec? : Option HwBytes) : Prop where
  parse_eq : parsePreKeyWire b = some q
  ver_eq : q.version = 4
  spk_eq : q.signedPreKeyId = 1#32
  id_eq : q.identityKey.take 33 = ecKey (pubBytes interp (keygenIkSec ks.coinsA))
  kpk_q : q.kyberPreKeyId = some kpkId
  kpk_range : 1 ≤ kpkId.toNat ∧ kpkId.toNat ≤ ks.nB + 1
  pqsk_eq : bobPqskTerm? ks kpkId = some pqskTerm
  kseed_eq : keygenKyberSeed? ks.coinsB ks.nB kpkId = some kseed
  ct_q : q.kyberCiphertext = some (kyberKey ct_wire)
  ct_len : ct_wire.length = 1568
  opk_cases : (q.preKeyId = none ∧ opkTerm? = none ∧ opkSec? = none) ∨
    (∃ oidx, oidx < ks.nB ∧ q.preKeyId = some (BitVec.ofNat 32 (oidx + 1)) ∧
      opkTerm? = some (randTerm (22 + 10 * oidx) 32) ∧
      opkSec? = some (keygenOpkSec ks.coinsB oidx) ∧
      stB.oneTime[oidx]? =
        some (BitVec.ofNat 32 (oidx + 1), some (toByteVec 32 (keygenOpkSec ks.coinsB oidx))))
  tryFrom_ok : SignalMessage.tryFrom protoSignalCodec q.message = .ok q.inner
  inner_ver : q.inner.messageVersion = BitVec.ofNat 8 messageVersion.toNat
  ctr_le : q.inner.counter.toNat ≤ maxForwardJumps
  pqRatchet_ne : q.inner.pqRatchet ≠ []
  baseKey_ec : q.baseKey.take 33 = ecKey ((q.baseKey.take 33).drop 1)
  baseKey_ok : ((q.baseKey.take 33).drop 1).length = 32 ∧
      leValue (((q.baseKey.take 33).drop 1).map BitVec.toNat) < p25519 ∧
      isLowOrderKey (((q.baseKey.take 33).drop 1).map BitVec.toNat) = false ∧
      X25519TorsionFree ((q.baseKey.take 33).drop 1)
  rk_not_low : isLowOrderKey (q.inner.senderRatchetKey.bytes.toList.map BitVec.toNat) = false
  mac_eq : bobExpectedMacBytes interp (syntheticSetupKg ks kseed opkSec?) S q ct_wire =
      q.message.drop (q.message.length - 8)
  dec_eq : interp aesCbcDecryptSymbol [q.inner.ciphertext,
       Symbolic.Swarm.CREF.TR.trCipherKeyBytes (sha256CompressFunction interp)
         (bobSaltSeedBytes interp (syntheticSetupKg ks kseed opkSec?) S q ct_wire).1
         (bobSaltSeedBytes interp (syntheticSetupKg ks kseed opkSec?) S q ct_wire).2,
       (Symbolic.Swarm.CREF.TR.trIvBytes (sha256CompressFunction interp)
         (bobSaltSeedBytes interp (syntheticSetupKg ks kseed opkSec?) S q ct_wire).1
         (bobSaltSeedBytes interp (syntheticSetupKg ks kseed opkSec?) S q ct_wire).2).take 16] =
      some pt

/-- Shared `syntheticSetupKg` → `AcceptSt0ModelInvs` + `tryDecryptWithStateW` derivation for
arbitrary `0 ≤ nB ≤ 100`, reused by both `rpkKg_accept_contract_core` and `SlotRecvNo`. -/
theorem rpkKg_acceptSt0_and_decrypt {interp : ExternInterpretation}
    (hcontracts : ExternContractsHoldKeygen interp) (hmatch : RealPrimsMatchKg interp)
    {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {me : LocalIdentity} {pt : HwBytes}
    {q : PreKeyFields} {m : PreKeyMessageFields} {k : ResponderPreKeySecrets}
    {dk : SignalPqxdh.DRKey} {expected : Option HwBytes} {coins : BitVec 256}
    {st_dec : SessionState HwBytes} {X : UnreachedPqxdhPrimitives} {kseed : HwBytes}
    {opkSec? : Option HwBytes} (hq_msg : m.inner = q.message) (hq_opk : q.preKeyId = m.opkId)
    (hq_ct : q.kyberCiphertext = some (kyberKey m.kyberCt.toList))
    (hq_bk : q.baseKey.take 33 = djbKey m.baseKey)
    (htry : SignalMessage.tryFrom protoSignalCodec m.inner = .ok q.inner)
    (hid_pub : m.idPub.toList = pubBytes interp (keygenIkSec ks.coinsA))
    (hme_id : me.idPriv = toByteVec 32 (keygenIkSec ks.coinsB))
    (hspk_priv : k.spkPriv = toByteVec 32 (keygenSpkSec ks.coinsB))
    (hk_kpkSec : k.kpkSec = toByteVec 3168 (kyber1024KeyPair kseed).2)
    (hopk_cases :
      (m.opkId = none ∧ k.opk = none ∧ opkSec? = none) ∨
      (∃ oidx, oidx < ks.nB ∧ m.opkId = some (BitVec.ofNat 32 (oidx + 1)) ∧
        k.opk = some (BitVec.ofNat 32 (oidx + 1), toByteVec 32 (keygenOpkSec ks.coinsB oidx)) ∧
        opkSec? = some (keygenOpkSec ks.coinsB oidx)))
    (hacc : acceptKeys (modelPrims X realPEParams) (acceptInput realPEParams me k m) = some dk)
    (hdec : SessionState.tryDecryptFromRecord realPEParams.C (pqxdhSpqrSession realPEParams)
      expected q.inner .preKey coins
      (initializeRecipientSession (pqxdhSpqrSession realPEParams)
        ⟨(keyPairOf realPEParams.C me.idPriv).publicKey⟩ ⟨⟨m.idPub⟩⟩
        (keyPairOf realPEParams.C k.spkPriv) (bytesToKey32 (ofU8 dk.rootKey))
        (bytesToKey32 (ofU8 dk.chainKey)) (bytesToKey32 (ofU8 dk.pqrKey))) = (.ok pt, st_dec)) :
    let interp' := interpOfParams interp realPEParams
    let r := syntheticSetupKg ks kseed opkSec?
    let st0 := initializeRecipientSession (pqxdhSpqrSession realPEParams)
      ⟨(keyPairOf realPEParams.C me.idPriv).publicKey⟩ ⟨⟨m.idPub⟩⟩
      (keyPairOf realPEParams.C k.spkPriv) (bytesToKey32 (ofU8 dk.rootKey))
      (bytesToKey32 (ofU8 dk.chainKey)) (bytesToKey32 (ofU8 dk.pqrKey))
    let pqrBytes := (Symbolic.Swarm.CREF.TR.pqxdhKdfBytes (sha256CompressFunction interp')
      (pqxdhIkmBytes
        (dhAgreeBytes interp' (secretBytes r 2) (pubBytes interp' (secretBytes r 0)))
        (dhAgreeBytes interp' (secretBytes r 1) (ekBytes q))
        (dhAgreeBytes interp' (secretBytes r 2) (ekBytes q))
        (q.preKeyId.map fun _ => dhAgreeBytes interp' (secretBytes r 6) (ekBytes q))
        ((kyberDecapsBytes interp' r m.kyberCt.toList).getD []))).2.2
    (((q.baseKey.take 33).drop 1).length = 32 ∧
      leValue (((q.baseKey.take 33).drop 1).map BitVec.toNat) < p25519 ∧
      isLowOrderKey (((q.baseKey.take 33).drop 1).map BitVec.toNat) = false ∧
      X25519TorsionFree ((q.baseKey.take 33).drop 1)) ∧
    (q.inner.serialized = q.message ∧ q.message.length ≥ 8) ∧
    (secretBytes r 2).length = 32 ∧
    pqrBytes.length = 32 ∧
    (pqxdhSpqrSession realPEParams).init .b2a (bytesToKey32 (ofU8 dk.pqrKey)) =
      Symbolic.Swarm.SHARED.SpqrBytes.spqrInitOf interp' pqrBytes [1#8] ∧
    Symbolic.Swarm.CREF.CliPure.AcceptSt0ModelInvs interp' r q st0 ∧
    (∀ sc, st0.senderChain = some sc → sc.ratchetKey.privateKey.bytes =
      List.Vector.ofFn (fun i => (clamp (secretBytes r 2)).getD i.val 0#8)) ∧
    st0.version.toNat = q.inner.messageVersion.toNat ∧
    CryptoGames.LibsignalSession.Mut.exec (Proofs.libsignal.SR.SessionState.tryDecryptWithStateW
        (Proofs.libsignal.Hooks2.cryptoOf' interp') (Proofs.libsignal.SR.interpW interp')
        (Symbolic.Swarm.CREF.Cli.pureSpqrOf interp') expected q.inner .preKey coins) st0 = (.ok pt, st_dec) ∧
    CryptoGames.LibsignalSession.Mut.exec (Proofs.libsignal.SR.SessionState.tryDecryptWithStateW
        (Proofs.libsignal.Hooks2.cryptoOf' interp') (Proofs.libsignal.SR.interpW interp')
        (Symbolic.Swarm.CREF.CliPure.pureSpqrEmptyAsNone (sha256CompressFunction interp')
          (Symbolic.Swarm.SHARED.HookAuth.mlkemOf interp')
          (Symbolic.Swarm.SHARED.HookAuth.hmacFnOf interp')) expected q.inner .preKey coins) st0 = (.ok pt, st_dec) := by
  intro interp' r st0 pqrBytes
  have hAgree' : ModelAgree interp' realPEParams := (modelAgree_interpOfParams interp realPEParams).mpr hmatch
  have hExt' := externContractsHoldCli_interpOfParams realPEParams hcontracts
  have hsec := syntheticSetupKg_secretBytes ks hwf kseed opkSec?
  have hikB_len := keygenIkSec_length hwf.2.2.2.2.2
  have hspk_len := keygenSpkSec_length hwf.2.2.2.2.2
  have hme_btv := hme_id.trans (toByteVec_eq_bytesToVec_of_len hikB_len)
  have hspk_btv := hspk_priv.trans (toByteVec_eq_bytesToVec_of_len hspk_len)
  have hdh_k : ∀ {sk : HwBytes} (hsk : sk.length = 32) (pk : List.Vector (BitVec 8) 32),
      ofU8 ((modelPrims X realPEParams).x25519
        (vecU8 (keyPairOf realPEParams.C (bytesToVec 32 sk)).privateKey.bytes) (vecU8 pk)) =
        dhAgreeBytes interp' sk pk.toList := fun hsk pk => x25519_modelPrims_keyPairOf_bytesToVec hAgree' X hsk pk
  have hek_q : ekBytes q = m.baseKey.toList := by
    unfold ekBytes; change (q.baseKey.drop 1).take (33 - 1) = m.baseKey.toList; rw [← List.drop_take, hq_bk]; rfl
  have hdh2 : ofU8 ((modelPrims X realPEParams).x25519
      (acceptInput realPEParams me k m).ikBSk (acceptInput realPEParams me k m).hdr.ekAPk) =
      dhAgreeBytes interp' (secretBytes r 1) (ekBytes q) := by
    change ofU8 ((modelPrims X realPEParams).x25519 (vecU8 (keyPairOf realPEParams.C me.idPriv).privateKey.bytes) (vecU8 m.baseKey)) = _
    rw [hme_btv, hdh_k hikB_len m.baseKey, hek_q, hsec.2.1]
  have hbase : ((q.baseKey.take 33).drop 1).length = 32 ∧
      leValue (((q.baseKey.take 33).drop 1).map BitVec.toNat) < p25519 ∧
      isLowOrderKey (((q.baseKey.take 33).drop 1).map BitVec.toNat) = false ∧
      X25519TorsionFree ((q.baseKey.take 33).drop 1) := by
    obtain ⟨hcanon, hdh2_ne⟩ := rpkNew_acceptKeys_some_guards hacc
    rw [hq_bk]; dsimp only [djbKey, List.drop]
    obtain ⟨hlt, htf⟩ := isCanonical_modelPrims_inv hAgree' X m.baseKey hcanon
    refine ⟨m.baseKey.toList_length, hlt, ?_, htf⟩
    cases hl : isLowOrderKey (m.baseKey.toList.map BitVec.toNat)
    · rfl
    · have hz := (hExt'.1.x25519_agreement_zero_iff_low_order (clamp (keygenIkSec ks.coinsB))
        m.baseKey.toList (by rw [clamp_length, hikB_len]) m.baseKey.toList_length).mpr hl
      have h := congrArg toU8 ((hdh2.trans (by rw [hsec.2.1, hek_q])).trans (by simpa [dhAgreeBytes] using hz))
      rw [toU8_ofU8_id] at h; exact False.elim (hdh2_ne (by simpa [toU8] using h))
  have hdh1 : ofU8 ((modelPrims X realPEParams).x25519
      (acceptInput realPEParams me k m).spkBSk (acceptInput realPEParams me k m).hdr.ikAPk) =
      dhAgreeBytes interp' (secretBytes r 2) (pubBytes interp' (secretBytes r 0)) := by
    change ofU8 ((modelPrims X realPEParams).x25519 (vecU8 (keyPairOf realPEParams.C k.spkPriv).privateKey.bytes) (vecU8 m.idPub)) = _
    rw [hspk_btv, hdh_k hspk_len m.idPub, hid_pub, hsec.2.2.1, hsec.1, pubBytes_interpOfParams]
  have hdh3 : ofU8 ((modelPrims X realPEParams).x25519
      (acceptInput realPEParams me k m).spkBSk (acceptInput realPEParams me k m).hdr.ekAPk) =
      dhAgreeBytes interp' (secretBytes r 2) (ekBytes q) := by
    change ofU8 ((modelPrims X realPEParams).x25519 (vecU8 (keyPairOf realPEParams.C k.spkPriv).privateKey.bytes) (vecU8 m.baseKey)) = _
    rw [hspk_btv, hdh_k hspk_len m.baseKey, hek_q, hsec.2.2.1]
  have hopk_inp : (q.preKeyId = none ∧ (acceptInput realPEParams me k m).hdr.opkId? = none ∧
        (acceptInput realPEParams me k m).opkBSk? = none) ∨
      (∃ id1 id2 opkSk, q.preKeyId = some id1 ∧ (acceptInput realPEParams me k m).hdr.opkId? = some id2 ∧
        (acceptInput realPEParams me k m).opkBSk? = some opkSk ∧
        ofU8 ((modelPrims X realPEParams).x25519 opkSk (acceptInput realPEParams me k m).hdr.ekAPk) =
          dhAgreeBytes interp' (secretBytes r 6) (ekBytes q)) := by
    rcases hopk_cases with ⟨hm0, hk0, _⟩ | ⟨oidx, hoidx, hm1, hk1, hsec1⟩
    · exact Or.inl ⟨hq_opk.trans hm0, by simp [acceptInput, hm0], by simp [acceptInput, hk0, hm0]⟩
    · have hopk_len := keygenOpkSec_length hwf.2.2.2.2.2 hoidx
      refine Or.inr ⟨BitVec.ofNat 32 (oidx + 1), CryptoVerification.E2E.u32 (BitVec.ofNat 32 (oidx + 1)),
        vecU8 (keyPairOf realPEParams.C (bytesToVec 32 (keygenOpkSec ks.coinsB oidx))).privateKey.bytes,
        hq_opk.trans hm1, by simp [acceptInput, hm1],
        by simp [acceptInput, hk1, hm1, toByteVec_eq_bytesToVec_of_len hopk_len], ?_⟩
      change ofU8 ((modelPrims X realPEParams).x25519 _ (vecU8 m.baseKey)) = _
      rw [hdh_k hopk_len m.baseKey, hek_q, hsec.2.2.2 _ hsec1]
  have hkem : ((modelPrims X realPEParams).kemDecaps
      (acceptInput realPEParams me k m).pqspkBSk (acceptInput realPEParams me k m).hdr.kemCt).map ofU8 =
      some ((kyberDecapsBytes interp' r m.kyberCt.toList).getD []) := by
    let kpkSec := toByteVec 3168 (kyber1024KeyPair kseed).2
    change (if (vecU8 m.kyberCt).length == SignalPqxdh.kyberCtLen then
      some (vecU8 (realPEParams.Q.decaps (u8Vec 3168 (vecU8 k.kpkSec))
        (u8Vec 1568 (vecU8 m.kyberCt)))) else none).map ofU8 = _
    rw [hk_kpkSec]; simp only [show ((vecU8 m.kyberCt).length == SignalPqxdh.kyberCtLen) = true by
      simp [vecU8, toU8, SignalPqxdh.kyberCtLen], ↓reduceIte]
    have hu : ∀ {n} (v : List.Vector (BitVec 8) n), u8Vec n (vecU8 v) = v := fun v => u8Vec_toU8_of_length v.2
    rw [hu kpkSec, hu m.kyberCt, Option.map_some, show ofU8 (vecU8 (realPEParams.Q.decaps kpkSec m.kyberCt)) =
      (realPEParams.Q.decaps kpkSec m.kyberCt).toList from ofU8_toU8_id _]
    have hk := hAgree'.2.2.2.2.2.2 kpkSec m.kyberCt
    rw [toByteVec_toList_of_len (kyber1024KeyPair_snd_len kseed)] at hk
    rw [syntheticSetupKg_kyberDecapsBytes, hk]; rfl
  obtain ⟨hrk_eq, hck_eq, hpqr_eq, _, _, hpqr_len⟩ :=
    rpkNew_acceptKeys_eq_pqxdhKdfBytes hAgree' hdh1 hdh2 hdh3 hopk_inp hkem hacc
  have hmsg_ser := signalMessage_tryFrom_ok_serialized_and_len (hq_msg ▸ htry)
  have htheir : (⟨⟨m.idPub⟩⟩ : IdentityKey) =
      ⟨⟨List.Vector.ofFn (fun i => (pubBytes interp' (secretBytes r 0)).getD i.val 0#8)⟩⟩ :=
    theirId_eq_of_idPub_toList (by rw [hsec.1, pubBytes_interpOfParams, hid_pub])
  have hour : (⟨(keyPairOf realPEParams.C me.idPriv).publicKey⟩ : IdentityKey) =
      ⟨⟨List.Vector.ofFn (fun i => (pubBytes interp' (secretBytes r 1)).getD i.val 0#8)⟩⟩ := by
    rw [hsec.2.1, hme_btv]
    have htl := (List.cons.inj (ecKey_pubBytes_eq_djbKey_keyPairOf hAgree' hikB_len).symm).2
    exact congrArg IdentityKey.mk (congrArg CryptoGames.LibsignalSession.PublicKey.mk
      (vector_eq_ofFn_getD_of_toList_eq _ _ htl))
  have hspk_p : (keyPairOf realPEParams.C k.spkPriv).privateKey.bytes =
      List.Vector.ofFn (fun i => (clamp (secretBytes r 2)).getD i.val 0#8) := by
    rw [hspk_btv, hsec.2.2.1]; exact keyPairOf_bytesToVec_privateKey_eq_ofFn realPEParams.C hspk_len
  have hspqr_init : (pqxdhSpqrSession realPEParams).init .b2a (bytesToKey32 (ofU8 dk.pqrKey)) =
      Symbolic.Swarm.SHARED.SpqrBytes.spqrInitOf interp' pqrBytes [1#8] := by
    rw [hpqr_eq]
    exact spqrPq_init_b2a_eq_spqrInitOf hAgree'
      (mlkemOf_interpOfParams interp realPEParams) (hmacFnOf_interpOfParams interp realPEParams) hpqr_len
  obtain ⟨hst0_inv, hsc0⟩ := acceptSt0ModelInvs_of_initializeRecipientSession
    (pqxdhSpqrSession realPEParams) hq_ct m.kyberCt.2 hbase hmsg_ser htheir hour hspk_p
    ⟨hrk_eq, hck_eq, hspqr_init⟩
  obtain ⟨hver_st0, hdecW, hdec_empty⟩ :=
    tryDecryptFromRecord_ok_to_emptyAsNone hExt' (rpkModelHookBridge_interpOfParams hmatch) hdec
  exact ⟨hbase, hmsg_ser, by rw [hsec.2.2.1]; exact hspk_len, hpqr_len, hspqr_init,
    hst0_inv, hsc0, hver_st0, hdecW, hdec_empty⟩

section PrivateRecvPrekeyN
variable {Rel : Inputs → Option Outcome → Prop} {interp : ExternInterpretation}
  {ks : KeygenSetup} {kb : KeygenBoot Rel ks} {S : OpaqueSymbolSemantics} {g g' : Ghost}
  {ss ss' : List Step} {evs evs₁ : List CliEventKg} {vis vis' : List VisEntry} {tr : ExecTrace}
  {accepted : List HwBytes} {stB : PqParty} {b pt : HwBytes} {q : PreKeyFields}
  {kpkId : BitVec 32} {pqskTerm : Bytes} {kseed ct_wire : HwBytes}
  {opkTerm? : Option Bytes} {opkSec? : Option HwBytes} {x x' : PreKeyRepKg}

private theorem rpkKg_accept_contract (hcontracts : ExternContractsHoldKeygen interp)
    (hmatch : RealPrimsMatchKg interp) (hwf : KeygenSetupWF ks) {c : CliCallKg} {out : HwBytes}
    (hB : BobKeyStoreInvN interp ks accepted stB)
    (hstepInv : BobRecvStepInvN interp ks kb (realOpaqueSem interp) stB accepted evs₁)
    (hrecvContract : BobPrekeyRecvContract stB c 0 out) :
    ∃ (body : HwBytes) (q : PreKeyFields) (kpkId : BitVec 32) (pqskTerm : Bytes)
      (kseed ct_wire : HwBytes) (opkTerm? : Option Bytes) (opkSec? : Option HwBytes),
      c.stdin = wirePrekey :: body ∧
      RecvAcceptContractKg interp ks (realOpaqueSem interp) stB c.stdin out q
        kpkId pqskTerm kseed ct_wire opkTerm? opkSec? ∧
      ∀ g' ss' vis',
        ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g' ss' vis' evs₁ →
        ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g' ss' evs₁ →
        FreshKyberPreKeyOnKg interp ks (realOpaqueSem interp) g' (runTraceN ks ss') q := by
  obtain ⟨body, q, m, k, dk, st1, expected, st_dec, X, hstdin, hparse, hq_ver, hq_msg, hq_opk,
    hq_spk, hq_kpk, hq_ct, hq_bk, hq_ik, htry, htrust, hpre, _, _, hacc, hdec, hmk⟩ :=
    hrecvContract.exit_zero_model rfl
  have hparse_w : parsePreKeyWire c.stdin = some q := hstdin ▸ hparse
  have hpeer := peerId_eq_of_trusts_bobKeyStore hB htrust
  rw [hB.peerId_eq] at hpeer
  have hid_pub : m.idPub.toList = pubBytes interp (keygenIkSec ks.coinsA) := by
    have hvec : m.idPub = toByteVec 32 (pubBytes interp (keygenIkSec ks.coinsA)) :=
      congrArg (fun x : IdentityKey => x.publicKey.bytes) (Option.some.inj hpeer)
    have hpA_len : (pubBytes interp (keygenIkSec ks.coinsA)).length = 32 :=
      hcontracts.1.x25519_public_key_length (clamp (keygenIkSec ks.coinsA))
    rw [hvec, toByteVec_toList_of_len hpA_len]
  have hme_id : stB.me.idPriv = toByteVec 32 (keygenIkSec ks.coinsB) :=
    congrArg LocalIdentity.idPriv hB.me_eq
  obtain ⟨hspk_id, _, hspk_priv, hkpk_cases, hopk_inv⟩ := preKeysNamedBy_of_bobKeyStore hB hpre
  obtain ⟨pqskTerm, kseed, hkpk_ge, hkpk_le, hpqsk, hkseed, hk_kpkSec⟩ :
      ∃ pqskTerm kseed, 1 ≤ m.kpkId.toNat ∧ m.kpkId.toNat ≤ ks.nB + 1 ∧
        bobPqskTerm? ks m.kpkId = some pqskTerm ∧
        keygenKyberSeed? ks.coinsB ks.nB m.kpkId = some kseed ∧
        k.kpkSec = toByteVec 3168 (kyber1024KeyPair kseed).2 := by
    rcases hkpk_cases with ⟨hk1, _, _, hsec1⟩ | ⟨kidx, hkidx, hkid_eq, _, _, _, hsec2⟩
    · dsimp only [expectedKyberKey] at hsec1
      refine ⟨randTerm 16 64, keygenLrKyberSeed ks.coinsB, by rw [hk1]; decide,
        by rw [hk1]; simp, by rw [hk1]; exact bobPqskTerm?_eq_some_iff.mpr (Or.inl ⟨rfl, rfl⟩),
        by rw [hk1]; exact keygenKyberSeed?_eq_some_iff.mpr (Or.inl ⟨rfl, rfl⟩), hsec1⟩
    · dsimp only [expectedKyberKey] at hsec2
      have hnat2 : (BitVec.ofNat 32 (kidx + 2)).toNat = kidx + 2 :=
        bv32_toNat_ofNat_small (by have := hwf.2.2.2.1; omega)
      refine ⟨randTerm (26 + 10 * kidx) 64, keygenOtKyberSeed ks.coinsB kidx,
        by rw [hkid_eq, hnat2]; omega, by rw [hkid_eq, hnat2]; omega,
        by rw [hkid_eq]; exact bobPqskTerm?_eq_some_iff.mpr (Or.inr ⟨by omega, by omega, by simp [hnat2]⟩),
        by rw [hkid_eq]; exact keygenKyberSeed?_eq_some_iff.mpr (Or.inr ⟨by omega, by omega, by simp [hnat2]⟩),
        hsec2⟩
  obtain ⟨opkTerm?, opkSec?, hopk_s, hopk_out⟩ :
      ∃ opkTerm? opkSec?,
        ((m.opkId = none ∧ k.opk = none ∧ opkSec? = none) ∨
         (∃ oidx, oidx < ks.nB ∧ m.opkId = some (BitVec.ofNat 32 (oidx + 1)) ∧
           k.opk = some (BitVec.ofNat 32 (oidx + 1), toByteVec 32 (keygenOpkSec ks.coinsB oidx)) ∧
           opkSec? = some (keygenOpkSec ks.coinsB oidx))) ∧
        ((q.preKeyId = none ∧ opkTerm? = none ∧ opkSec? = none) ∨
         (∃ oidx, oidx < ks.nB ∧ q.preKeyId = some (BitVec.ofNat 32 (oidx + 1)) ∧
           opkTerm? = some (randTerm (22 + 10 * oidx) 32) ∧
           opkSec? = some (keygenOpkSec ks.coinsB oidx) ∧
           stB.oneTime[oidx]? =
             some (BitVec.ofNat 32 (oidx + 1), some (toByteVec 32 (keygenOpkSec ks.coinsB oidx))))) := by
    rcases hopk_inv with ⟨hm0, hk0⟩ | ⟨oidx, hoidx, hm1, hget, hk1⟩
    · exact ⟨none, none, Or.inl ⟨hm0, hk0, rfl⟩, Or.inl ⟨hq_opk.trans hm0, rfl, rfl⟩⟩
    · exact ⟨some (randTerm (22 + 10 * oidx) 32), some (keygenOpkSec ks.coinsB oidx),
        Or.inr ⟨oidx, hoidx, hm1, hk1, rfl⟩,
        Or.inr ⟨oidx, hoidx, hq_opk.trans hm1, rfl, rfl, hget⟩⟩
  let interp' := interpOfParams interp realPEParams
  let r := syntheticSetupKg ks kseed opkSec?
  have hExt' := externContractsHoldCli_interpOfParams realPEParams hcontracts
  have hsec := syntheticSetupKg_secretBytes ks hwf kseed opkSec?
  obtain ⟨hbase, hmsg_ser, hspk_r_len, _, _, hst0_inv, _, hver_st0, hdecW, _⟩ :=
    rpkKg_acceptSt0_and_decrypt hcontracts hmatch hwf hq_msg hq_opk hq_ct hq_bk htry
      hid_pub hme_id hspk_priv hk_kpkSec hopk_s hacc hdec
  obtain ⟨_, _, hctr_le, hpq_ne, _, hrk_low, _, ct_w, hct_w, _, hmac_fn, hdec_fn⟩ :=
    bobSaltSeed_keys_of_st0Invs hExt' hspk_r_len hst0_inv hdecW
  have hct_eq : ct_w = m.kyberCt.toList := by
    rw [hq_ct] at hct_w; injection hct_w with h1; injection h1 with _ h2; exact h2.symm
  subst hct_eq
  have hS_ck : (realOpaqueSem interp).chainKey =
      Symbolic.Swarm.SHARED.SpqrBytes.spqrChainKeyOf interp' := by
    unfold Symbolic.Swarm.SHARED.SpqrBytes.spqrChainKeyOf; rw [sha256CompressFunction_interpOfParams]
    exact congrArg Symbolic.Swarm.SHARED.SpqrBytes.spqrChainKeyB hmatch.1
  have hp0 : (pubBytes interp' (secretBytes r 0)).length = 32 := by
    rw [pubBytes_interpOfParams, hsec.1]; exact hcontracts.1.x25519_public_key_length _
  have hp1 : (pubBytes interp' (secretBytes r 1)).length = 32 := by
    rw [pubBytes_interpOfParams, hsec.2.1]; exact hcontracts.1.x25519_public_key_length _
  have hmac' := verifyMac_true_imp_bobExpectedMacBytes hp0 hp1 hmsg_ser.1
    (hmac_fn (realOpaqueSem interp) hS_ck)
  have hdec' := hdec_fn (realOpaqueSem interp) hS_ck
  have hdhAgree_eq : ∀ sk pk, dhAgreeBytes interp' sk pk = dhAgreeBytes interp sk pk := fun _ _ =>
    congrArg (·.getD []) (interpOfParams_other interp realPEParams DY.Libsignal.Refinement.x25519AgreementSymbol _ (by decide))
  have hcc_eq : ∀ rk pk sk, createChainKeyBytes interp' rk pk sk = createChainKeyBytes interp rk pk sk :=
    fun _ _ _ => by unfold createChainKeyBytes; rw [sha256CompressFunction_interpOfParams, hdhAgree_eq]
  simp only [bobSaltSeedBytes, bobExpectedMacBytes, hdhAgree_eq, hcc_eq, interp',
    sha256CompressFunction_interpOfParams, pubBytes_interpOfParams, kyberDecapsBytes_interpOfParams] at hmac' hdec'
  rw [interpOfParams_other interp realPEParams aesCbcDecryptSymbol _ (by decide)] at hdec'
  refine ⟨body, q, m.kpkId, pqskTerm, kseed, m.kyberCt.toList, opkTerm?, opkSec?, hstdin,
    { parse_eq := hparse_w, ver_eq := hq_ver, spk_eq := hq_spk.trans hspk_id
      id_eq := by rw [hq_ik]; exact congrArg ecKey hid_pub
      kpk_q := hq_kpk, kpk_range := ⟨hkpk_ge, hkpk_le⟩, pqsk_eq := hpqsk, kseed_eq := hkseed
      ct_q := hq_ct, ct_len := m.kyberCt.2, opk_cases := hopk_out
      tryFrom_ok := hq_msg ▸ htry, inner_ver := version_eq_four_of_st0_eq hver_st0
      ctr_le := hctr_le, pqRatchet_ne := hpq_ne, baseKey_ec := by rw [hq_bk]; rfl
      baseKey_ok := hbase, rk_not_low := hrk_low, mac_eq := hmac', dec_eq := hdec' },
    fun g' ss' vis' hex' hnrc' => by
      unfold FreshKyberPreKeyOnKg; rw [hq_kpk]
      have hmk_cases : (∃ idx, idx < ks.nB ∧ m.kpkId = BitVec.ofNat 32 (idx + 2) ∧
            stB.kyberOneTime[idx]? = some (BitVec.ofNat 32 (idx + 2),
              some (expectedKyberKey (keygenIkSec ks.coinsB) (keygenOtKyberSeed ks.coinsB idx)
                (keygenOtKyberNonce ks.coinsB idx)))) ∨ (m.kpkId = 1#32 ∧ djbKey m.baseKey ∉ accepted) := by
        obtain ⟨seen₀, hklr, _, hseen_acc⟩ := hB.kyberLastResort_inv
        unfold markKyberUsed at hmk
        rcases hlk : List.lookup m.kpkId stB.kyberOneTime with _ | _ | ky <;> rw [hlk] at hmk
        case some.some =>
          obtain ⟨idx, hidx, hkpk_eq, hget, _⟩ :=
            lookup_ot_some_inv hB.kyberOneTime_len hB.kyberOneTime_entries hlk
          exact Or.inl ⟨idx, hidx, hkpk_eq, hget⟩
        all_goals
          dsimp only at hmk; rw [hklr] at hmk; simp only [List.lookup] at hmk
          cases hkp : m.kpkId == 1#32
          · simp [hkp] at hmk
          · simp only [hkp, hspk_id] at hmk; split_ifs at hmk with hover
            refine Or.inr ⟨eq_of_beq hkp, fun hm => ?_⟩
            obtain ⟨v, hv, hvs⟩ := (hseen_acc (djbKey m.baseKey)).mp hm
            exact hover (Or.inr ((Subtype.ext (List.cons.inj hv).2) ▸ hvs))
      rcases hmk_cases with ⟨kidx, hkidx, hkpk_eq, hkot_some⟩ | ⟨hkpk1, hfresh⟩
      · have hne1 : BitVec.ofNat 32 (kidx + 2) ≠ 1#32 := fun h => by
          have h1 := congrArg BitVec.toNat h
          rw [bv32_toNat_ofNat_small (by have := hwf.2.2.2.1; omega)] at h1; simp at h1
        dsimp only; rw [hkpk_eq]; simp only [hne1, ↓reduceIte, bobPqskTerm?_ot ks hwf.2.2.2.1 hkidx]
        exact hstepInv.ot_kyber_fresh_of_unused g' ss' vis' hex' hnrc' kidx hkidx ⟨_, hkot_some⟩
      · simp only [hkpk1, ↓reduceIte]; intro ek hek heq
        have hmem := hstepInv.lr_baseKeys_in_accepted g' ss' vis' hex' hnrc' ek hek
        rw [← heq, hq_bk] at hmem; exact hfresh hmem⟩

private theorem rpkKg_rep_ek_ct_gamma (hp : parsePreKeyWire b = some q)
    (hct_q : q.kyberCiphertext = some (kyberKey ct_wire))
    (hx : x ∈ preKeyRepresentationsOnKeygen interp ks S g tr b) :
    gamma interp S g x.ek = ekBytes q ∧
    gamma interp S g x.ct = ct_wire ∧
    FaithfulInnerKg interp S g x.msg q := by
  rcases hx with ⟨_, _, _, ⟨p₁, hp₁, hbk₁, hct₁, _⟩, p₂, hp₂, hFaith⟩
  cases hp.symm.trans hp₁; cases hp.symm.trans hp₂
  have hek : gamma interp S g x.ek = ekBytes q := by
    have hdrop := congrArg (List.drop 1) hbk₁; rw [List.drop_take] at hdrop; exact hdrop.symm
  have hct : gamma interp S g x.ct = ct_wire := by
    rw [hct_q] at hct₁; unfold kyberKey at hct₁; injection hct₁ with h1; injection h1 with _ h2
    exact h2.symm
  exact ⟨hek, hct, hFaith⟩

private theorem rpkKg_bobSaltSeed_gamma (hcontracts : ExternContractsHoldKeygen interp)
    (hwf : KeygenSetupWF ks) (hsetup : GhostAndSemMatchKeygenSetup interp kyber1024KeyPair ks S g)
    (hc : RecvAcceptContractKg interp ks S stB b pt q kpkId pqskTerm kseed ct_wire opkTerm? opkSec?)
    {msg : TRSignalMsg} (hnk : ¬ KyberMismatchOnKeygen interp kyber1024KeyPair ks S g q x)
    (hx : x ∈ preKeyRepresentationsOnKeygen interp ks S g tr b)
    (hparse0 : parseTrSignalMsg x.msg = some msg) :
    let keys := bobHandshakeKeysKg pqskTerm opkTerm? x
    let r := syntheticSetupKg ks kseed opkSec?
    ∃ (c' : RecvChain) (stSpqr salt seed : Bytes),
      consumeMessageKey (bobInitChainKg keys msg) msg.counter = some (seed, c') ∧
      DY.Spqr.spqrRecv (DY.Spqr.spqrInit keys.pqr spqrB2A) msg.pqRatchet (preKeySpqrIndex q) =
        some (stSpqr, salt) ∧
      gamma interp S g salt = (bobSaltSeedBytes interp r S q ct_wire).1 ∧
      gamma interp S g seed = (bobSaltSeedBytes interp r S q ct_wire).2 ∧
      gamma interp S g msg.ciphertext = q.inner.ciphertext ∧
      gamma interp S g (computeMac (trMsgKeys salt seed).macKey
          (serializedIk (dhPk (randTerm 0 32))) (serializedIk (dhPk (randTerm 5 32))) msg.wire) =
        gamma interp S g msg.mac ∧
      interp aesCbcDecryptSymbol [gamma interp S g msg.ciphertext,
        gamma interp S g (trMsgKeys salt seed).cipherKey,
        (gamma interp S g (trMsgKeys salt seed).iv).take 16] = some pt := by
  intro keys r
  obtain ⟨hek_gamma, hct_gamma, ⟨msg₁, hparse₁, hwire_g, hmac_g, _, hcipher_g, hrk_g, hpq_g, hctr_eq, _⟩⟩ :=
    rpkKg_rep_ek_ct_gamma hc.parse_eq hc.ct_q hx
  rw [hparse0] at hparse₁; cases Option.some.inj hparse₁
  obtain ⟨c', hcmk⟩ := consumeMessageKey_index_zero msg.ratchetKey
    (createChain keys.rk msg.ratchetKey (randTerm 10 32)).2 msg.counter (hctr_eq ▸ hc.ctr_le) 2
  obtain ⟨stSpqr, salt, hspqr, hsalt_gamma⟩ := spqrRecv_init_b2a_of_gamma_ne_nil
    interp S g keys.pqr msg.pqRatchet (preKeySpqrIndex q) (hpq_g ▸ hc.pqRatchet_ne)
  set seed := (kdfCk (chainKeyAt (createChain keys.rk msg.ratchetKey (randTerm 10 32)).2 msg.counter.toNat)).2
  have L := setupTraceN_full_layout ks hwf
  have hg0 := gamma_randTerm_of_setup hsetup (by decide) L.rnd_ikA
  have hg5 := gamma_randTerm_of_setup hsetup (by decide) L.rnd_ikB
  have hg10 := gamma_randTerm_of_setup hsetup (by decide) L.rnd_spkB
  have hpk0 : gamma interp S g (dhPk (randTerm 0 32)) = pubBytes interp (keygenIkSec ks.coinsA) := by rw [gamma_dhPk, hg0]; rfl
  have hpk5 : gamma interp S g (dhPk (randTerm 5 32)) = pubBytes interp (keygenIkSec ks.coinsB) := by rw [gamma_dhPk, hg5]; rfl
  have hss_gamma : gamma interp S g ((errToOption (kemDecap pqskTerm x.ct)).getD (kemRejKey pqskTerm x.ct)) =
      (interp kyberDecapsSymbol [(kyber1024KeyPair kseed).2, ct_wire]).getD [] := by
    rw [← hct_gamma]
    exact gamma_bobKemShareN hwf hsetup hnk hc.kpk_q hc.pqsk_eq hc.kseed_eq
      (hct_gamma.symm ▸ hc.ct_q) (hct_gamma.symm ▸ hc.ct_len)
  have hsec := syntheticSetupKg_secretBytes ks hwf kseed opkSec?
  have hopk_gamma : Option.map (gamma interp S g) (opkTerm?.map (agree x.ek ·)) =
      q.preKeyId.map fun _ => dhAgreeBytes interp (secretBytes r 6) (ekBytes q) := by
    rcases hc.opk_cases with ⟨hp0, ht0, _⟩ | ⟨oidx, hoidx, hp1, ht1, hs1, _⟩
    · simp [hp0, ht0]
    · simp only [hp1, ht1, Option.map_some, gamma_agree interp hcontracts.1, hek_gamma,
        gamma_randTerm_of_setup hsetup (by decide) (L.bob_pairs oidx hoidx).1, ks_fresh_opkB ks hoidx]
      dsimp only [r]; rw [hsec.2.2.2 _ hs1]; rfl
  let ikm := pqxdhIkm (agree (dhPk (randTerm 0 32)) (randTerm 10 32))
    (agree x.ek (randTerm 5 32)) (agree x.ek (randTerm 10 32)) (opkTerm?.map (agree x.ek ·))
    ((errToOption (kemDecap pqskTerm x.ct)).getD (kemRejKey pqskTerm x.ct))
  have hikm_gamma : gamma interp S g ikm =
      pqxdhIkmBytes (dhAgreeBytes interp (secretBytes r 2) (pubBytes interp (secretBytes r 0)))
        (dhAgreeBytes interp (secretBytes r 1) (ekBytes q))
        (dhAgreeBytes interp (secretBytes r 2) (ekBytes q))
        (q.preKeyId.map fun _ => dhAgreeBytes interp (secretBytes r 6) (ekBytes q))
        ((kyberDecapsBytes interp r ct_wire).getD []) := by
    dsimp only [ikm]
    rw [gamma_pqxdhIkm, hopk_gamma, gamma_agree interp hcontracts.1, gamma_agree interp hcontracts.1,
      gamma_agree interp hcontracts.1, hpk0, hg5, hg10, hek_gamma, hss_gamma, hsec.1, hsec.2.1,
      hsec.2.2.1, syntheticSetupKg_kyberDecapsBytes]; rfl
  obtain ⟨hrk_kdf, _, hpqr_kdf⟩ := by have hk := gamma_pqxdhKdf interp S g ikm; rwa [hikm_gamma] at hk
  have hck0_gamma : gamma interp S g (createChain keys.rk msg.ratchetKey (randTerm 10 32)).2 =
      createChainKeyBytes interp (Symbolic.Swarm.CREF.TR.pqxdhKdfBytes (sha256CompressFunction interp)
        (gamma interp S g ikm)).1 q.inner.senderRatchetKey.bytes.toList (secretBytes r 2) := by
    rw [gamma_createChain_snd interp hcontracts.1, show keys.rk = (pqxdhKdf ikm).rk from rfl,
      hrk_kdf, hikm_gamma, hrk_g, hg10, hsec.2.2.1]; rfl
  have hsalt_eq : gamma interp S g salt = (bobSaltSeedBytes interp r S q ct_wire).1 := by
    rw [hsalt_gamma, show keys.pqr = (pqxdhKdf ikm).pqr from rfl, hpqr_kdf]; rfl
  have hseed_eq : gamma interp S g seed = (bobSaltSeedBytes interp r S q ct_wire).2 := by
    dsimp only [seed]; rw [gamma_kdfCk_snd, gamma_chainKeyAt, hctr_eq, hck0_gamma, hikm_gamma]; rfl
  refine ⟨c', stSpqr, salt, seed, hcmk, hspqr, hsalt_eq, hseed_eq, hcipher_g, ?_, ?_⟩
  · rw [gamma_computeMac, gamma_trMsgKeys_macKey, hsalt_eq, hseed_eq,
      gamma_serializedIk, gamma_serializedIk, hpk0, hpk5, hwire_g, hmac_g, ← hsec.1, ← hsec.2.1]
    exact hc.mac_eq
  · rw [hcipher_g, gamma_trMsgKeys_cipherKey, gamma_trMsgKeys_iv, hsalt_eq, hseed_eq]
    exact hc.dec_eq

/-! ## 5A. Shared `DyWP` Trace Invariants on `runTraceN ks ss'` -/

private theorem ekBytes_eq_drop_kg (q : PreKeyFields) :
    ekBytes q = (q.baseKey.take 33).drop 1 := by
  unfold ekBytes; change (q.baseKey.drop 1).take (33 - 1) = _; exact List.drop_take.symm

private abbrev NoCorruptKg (ss : List Step) : Prop :=
  ∀ s ∈ ss, ∀ p skIdx, s ≠ .registerCorruptIdentity p skIdx

private abbrev OpkValidKg (ks : KeygenSetup) (opkTerm? : Option Bytes) : Prop :=
  opkTerm? = none ∨ ∃ oidx, oidx < ks.nB ∧ opkTerm? = some (randTerm (22 + 10 * oidx) 32)

private theorem opkValidKg_of_contract
    (hc : RecvAcceptContractKg interp ks S stB b pt q kpkId pqskTerm kseed ct_wire opkTerm? opkSec?) :
    OpkValidKg ks opkTerm? :=
  hc.opk_cases.imp (·.2.1) fun ⟨oidx, hoidx, _, h1, _, _⟩ => ⟨oidx, hoidx, h1⟩

private theorem aliceSlotLen32_of_aliceKemLen32 {T : ExecTrace}
    (h : AliceKemLen32 interp S g T) (t : Nat) (hs : AliceSlot T t) :
    (gamma interp S g (randTerm (t + 1) 32)).length = 32 := by
  rcases hs with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hevA⟩
  exact h _ _ _ _ _ _ _ _ _ _ _ hevA

private theorem spStateRk_runTraceN (hnc : NoCorruptKg ss)
    {st : TRState} (hst : st ∈ availableStatesKeygen ks (runTraceN ks ss)) :
    Symbolic.Swarm.CREF.TR.G1.Spine.SpStateRk (LoggedIkmRk (runTraceN ks ss))
      (runTraceN ks ss).length st := by
  obtain ⟨p, j, hat⟩ := trStateStoredAt_of_mem_availableStatesKeygen hst
  change ((runTraceN ks ss).at? j : Option Symbolic.Swarm.CREF.TR.G1.Ik.IkStEntry) =
    some ⟨⟨p, st⟩⟩ at hat
  unfold Trace.at? at hat
  split at hat
  · next hj => exact ((traceOkR_runTraceN ks ss hnc j hj).1 ⟨⟨p, st⟩⟩ hat).mono_idx (Nat.le_of_lt hj)
  · cases hat

private theorem pqSkAt_of_runTraceN_at? (hnc : NoCorruptKg ss)
    {j : Nat} {me : Participant} {st : PQXDHState}
    (h : (runTraceN ks ss).at? j = some (StE me st)) :
    Symbolic.Swarm.CREF.TR.G1.Spine.PQSkAt (runTraceN ks ss) j st := by
  change ((runTraceN ks ss).at? j : Option Symbolic.Swarm.CREF.TR.G1.Ik.IkPQStEntry) =
    some ⟨⟨me, st⟩⟩ at h
  unfold Trace.at? at h
  split at h
  · next hj => exact (traceOkR_runTraceN ks ss hnc j hj).2 ⟨⟨me, st⟩⟩ h
  · cases h

/-! ## 5B. Multi-Key Canonical Exact Representation (`rpkKg_exactRep_of_not_bobStartCollision`) -/

private def bobKemShareKg (pqskTerm ct : Bytes) : Bytes :=
  (errToOption (kemDecap pqskTerm ct)).getD (kemRejKey pqskTerm ct)

private theorem kemLeaf_bobKemShareKg (pqskTerm ct : Bytes) : KemLeaf (bobKemShareKg pqskTerm ct) := by
  unfold bobKemShareKg
  cases hd : errToOption (kemDecap pqskTerm ct) with
  | none => exact .inr ⟨pqskTerm, ct, rfl⟩
  | some ss =>
    obtain ⟨e, _, rfl⟩ := errToOption_kemDecap_eq_some_iff.mp hd
    exact .inl ⟨kemPk pqskTerm, e, rfl⟩

private def BobPreKeyIkmKg (pqskTerm : Bytes) (opkTerm? : Option Bytes)
    (x : PreKeyRepKg) (ikm : Bytes) : Prop :=
  ikm = pqxdhIkm (agree (dhPk (randTerm 0 32)) (randTerm 10 32)) (agree x.ek (randTerm 5 32))
    (agree x.ek (randTerm 10 32)) (opkTerm?.map (agree x.ek ·)) (bobKemShareKg pqskTerm x.ct)

private def LoggedOrBobIkmRkKg (T : ExecTrace) (pqskTerm : Bytes)
    (opkTerm? : Option Bytes) (x : PreKeyRepKg) (c : Bool) (ikm : Bytes) : Prop :=
  LoggedIkmRk T c ikm ∨ (c = true ∧ BobPreKeyIkmKg pqskTerm opkTerm? x ikm)

private def ExactRepKg (interp : ExternInterpretation) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ss : List Step) (b pt : HwBytes)
    (q : PreKeyFields) (pqskTerm : Bytes) (opkTerm? : Option Bytes) (x' : PreKeyRepKg) : Prop :=
  ∃ (x : PreKeyRepKg) (msg : TRSignalMsg) (c_out : RecvChain) (spqr_out salt seed pqSalt m : Bytes),
    x.ct = x'.ct ∧
    x ∈ preKeyRepresentationsOnKeygen interp ks S g (runTraceN ks ss) b ∧
    isCanonicalKey x.ek = true ∧
    parseTrSignalMsg x.msg = some msg ∧
    DY.Libsignal.TripleRatchet.x25519LowOrder msg.ratchetKey = false ∧
    consumeMessageKey (bobInitChainKg (bobHandshakeKeysKg pqskTerm opkTerm? x) msg) msg.counter =
      some (seed, c_out) ∧
    DY.Spqr.spqrRecv (DY.Spqr.spqrInit (bobHandshakeKeysKg pqskTerm opkTerm? x).pqr spqrB2A)
      msg.pqRatchet (preKeySpqrIndex q) = some (spqr_out, salt) ∧
    pqSalt.AttackerKnows (runTraceN ks ss) ∧
    msg.mac = computeMac (trMsgKeys pqSalt seed).macKey
      (serializedIk (dhPk (randTerm 0 32))) (serializedIk (dhPk (randTerm 5 32))) msg.wire ∧
    errToOption (DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey
      (trMsgKeys pqSalt seed).iv msg.ciphertext) = some m ∧
    gamma interp S g m = pt

private theorem ikAt_bob_runTraceN (hwf : KeygenSetupWF ks)
    (hnc : NoCorruptKg ss) : IkAt (runTraceN ks ss) 5 := by
  obtain ⟨_, _, hsk, h⟩ := pqSkAt_of_runTraceN_at? hnc
    (at?_some_of_le (runSteps_le ss _) (setupTraceN_full_layout ks hwf).st_ikB)
  exact randTerm32_injective hsk ▸ h

private theorem spkAt_bob_runTraceN (hwf : KeygenSetupWF ks)
    (hnc : NoCorruptKg ss) : SpkAt (runTraceN ks ss) 10 := by
  obtain ⟨_, _, hsk, h⟩ := pqSkAt_of_runTraceN_at? hnc
    (at?_some_of_le (runSteps_le ss _) (setupTraceN_full_layout ks hwf).st_spkB)
  exact randTerm32_injective hsk ▸ h

private theorem loggedOrBobIkmRkKg_roleHoles (hwf : KeygenSetupWF ks)
    (hnc : NoCorruptKg ss) (hopk_valid : OpkValidKg ks opkTerm?) {c : Bool} {m : Bytes}
    (h : LoggedOrBobIkmRkKg (runTraceN ks ss) pqskTerm opkTerm? x c m) :
    ∃ (a b e : Bytes) (d : Option Bytes) (ss_k : Bytes), m = pqxdhIkm a b e d ss_k ∧
      IkmRoleHoles (IkAt (runTraceN ks ss)) (SpkAt (runTraceN ks ss))
        (OpkAt (runTraceN ks ss)) (EkAt (runTraceN ks ss)) c a b e d ∧ KemLeaf ss_k := by
  rcases h with hlog | ⟨rfl, rfl⟩
  · exact loggedIkmRk_roleHoles hlog
  · refine ⟨_, _, _, opkTerm?.map (agree x.ek ·), bobKemShareKg pqskTerm x.ct, rfl,
      ⟨⟨normalizeX25519Key (dhPk (randTerm 0 32)), 10, rfl, spkAt_bob_runTraceN hwf hnc⟩,
       ⟨normalizeX25519Key x.ek, 5, rfl, ikAt_bob_runTraceN hwf hnc⟩,
       ⟨normalizeX25519Key x.ek, 10, rfl, spkAt_bob_runTraceN hwf hnc⟩, fun v hv => ?_⟩,
      kemLeaf_bobKemShareKg pqskTerm x.ct⟩
    rcases hopk_valid with rfl | ⟨oidx, hoidx, rfl⟩
    · cases hv
    · injection hv with hv; subst hv
      obtain ⟨_, _, hsk, hopk⟩ := pqSkAt_of_runTraceN_at? hnc
        (at?_some_of_le (runSteps_le ss _) ((setupTraceN_full_layout ks hwf).bob_pairs oidx hoidx).2.1)
      exact ⟨normalizeX25519Key x.ek, 22 + 10 * oidx, rfl, randTerm32_injective hsk ▸ hopk⟩

private theorem spineRk_bobChainKg_ckOut {T : ExecTrace} {msg₀ : TRSignalMsg} (j : Nat) (b : Bool) :
    SpineRk (LoggedOrBobIkmRkKg T pqskTerm opkTerm? x) false
      (ckOut b (chainKeyAt (createChain (bobHandshakeKeysKg pqskTerm opkTerm? x).rk
        msg₀.ratchetKey (randTerm 10 32)).2 j)) := by
  let keys := bobHandshakeKeysKg pqskTerm opkTerm? x
  have hrk0 : SpineRk (LoggedOrBobIkmRkKg T pqskTerm opkTerm? x) true keys.rk :=
    .hsRk (Or.inr ⟨rfl, rfl⟩)
  have hh : Symbolic.Swarm.CREF.TR.G1.Spine.RkHole true keys.rk
      (dh (normalizeX25519Key msg₀.ratchetKey) (randTerm 10 32)) :=
    Symbolic.Swarm.CREF.TR.G1.Spine.rkHole_true_intro
      (Symbolic.Swarm.CREF.TR.G1.Spine.topDhSecret_pqxdh
        (pk' := normalizeX25519Key (dhPk (randTerm 0 32))) (t := 10))
  exact spineRk_ckOut b (spineRk_chainKeyAt (.rkStep2 hrk0 hh) j)

private theorem kemLeaf_ne_concat_kg {ss l r : Bytes} (hss : KemLeaf ss) :
    ss ≠ concat l r := fun h => by
  have hv := congrArg (fun b : Bytes => b.view? DY.Concat.Concat.SubF) h
  have hsome : (concat l r).view? DY.Concat.Concat.SubF = some { lhs := l, rhs := r } :=
    DY.BytesView.view_pack (SubF := DY.Concat.Concat.SubF) { lhs := l, rhs := r }
  rcases hss with ⟨pk, e, rfl⟩ | ⟨sk, ct, rfl⟩
  · rw [view_concat_kemEncap_snd, hsome] at hv; cases hv
  · rw [view_concat_kemRejKey, hsome] at hv; cases hv

private theorem pqxdhIkm_kemLeaf_eq_kg {a₁ b₁ e₁ a₂ b₂ e₂ ss₁ ss₂ : Bytes} {d₁ d₂ : Option Bytes}
    (hss₁ : KemLeaf ss₁) (hss₂ : KemLeaf ss₂)
    (h : pqxdhIkm a₁ b₁ e₁ d₁ ss₁ = pqxdhIkm a₂ b₂ e₂ d₂ ss₂) : ss₁ = ss₂ := by
  unfold pqxdhIkm at h
  have h' := (concat_injective (concat_injective (concat_injective (concat_injective h).2).2).2).2
  cases d₁ <;> cases d₂ <;> dsimp only at h'
  · exact h'
  · exact absurd h' (kemLeaf_ne_concat_kg hss₁)
  · exact absurd h'.symm (kemLeaf_ne_concat_kg hss₂)
  · exact (concat_injective h').2

private theorem oppParity_of_spineRk_bobKg (hwf : KeygenSetupWF ks)
    (hnc : NoCorruptKg ss) (hopk_valid : OpkValidKg ks opkTerm?)
    (hreach : (runTraceN ks ss).Reachable reachability)
    (hx_ct_ak : x.ct.AttackerKnows (runTraceN ks ss))
    (halice_len32 : ∀ t, AliceSlot (runTraceN ks ss) t →
      (gamma interp S g (randTerm (t + 1) 32)).length = 32)
    {b' c' : Bool} {u' v' : Bytes}
    (hu' : SpineRk (LoggedOrBobIkmRkKg (runTraceN ks ss) pqskTerm opkTerm? x) b' u')
    (hv' : SpineRk (LoggedOrBobIkmRkKg (runTraceN ks ss) pqskTerm opkTerm? x) c' v')
    (hsh : (gamma' interp S g u').shape = (gamma' interp S g v').shape)
    (hp : (b' ^^ c') = true) : u' = v' := by
  let T := runTraceN ks ss
  have hrk_inj : ∀ {m₁ m₂ : Bytes}, (pqxdhKdf m₁).rk = (pqxdhKdf m₂).rk → m₁ = m₂ :=
    fun h => (kdfExtract_injective (kdfExtract_injective h).1).2
  have kem_eq : ∀ {a b e : Bytes} {d : Option Bytes} {ss₁ ss₂ : Bytes},
      LoggedOrBobIkmRkKg T pqskTerm opkTerm? x false (pqxdhIkm a b e d ss₁) →
      LoggedOrBobIkmRkKg T pqskTerm opkTerm? x true (pqxdhIkm a b e d ss₂) →
      (gamma' interp S g ss₁).shape = (gamma' interp S g ss₂).shape → ss₁ = ss₂ := by
    intro a b e d ss₁ ss₂ hA hB hsh_ss
    have hinv := spqrInv_of_reachable T hreach
    have hA_log : LoggedIkmRk T false (pqxdhIkm a b e d ss₁) :=
      hA.resolve_right fun ⟨hf, _⟩ => by cases hf
    obtain ⟨t, a₀, b₀, ikA₀, ikB₀, spk₀, pqpk₀, opk₀, ek₀, ct₀, keys₀, a₁, b₁, e₁, d₁, hs, hevA,
        hroles₁, hikm₁⟩ :
        ∃ (t : Nat) (a₀ b₀ : Participant) (ikA₀ ikB₀ spk₀ pqpk₀ : Bytes)
          (opk₀ : Option Bytes) (ek₀ ct₀ : Bytes) (keys₀ : HandshakeKeys)
          (a₁ b₁ e₁ : Bytes) (d₁ : Option Bytes),
          AliceSlot T t ∧
          T.EventLoggedAt (PQXDHEvent.AliceDone a₀ b₀ ikA₀ ikB₀ spk₀ pqpk₀ opk₀ ek₀ ct₀ keys₀) (t + 5) ∧
          IkmRoleHoles (IkAt T) (SpkAt T) (OpkAt T) (EkAt T) false a₁ b₁ e₁ d₁ ∧
          pqxdhIkm a b e d ss₁ = pqxdhIkm a₁ b₁ e₁ d₁ (kemEncap pqpk₀ (randTerm (t + 1) 32)).2 := by
      rcases hA_log with ⟨ev, ⟨j, e0, hat, rfl⟩, hdone⟩
      cases hev : e0.ev <;> rw [hev] at hdone
      case AliceDone a₀ b₀ ikA₀ ikB₀ spk₀ pqpk₀ opk₀ ek₀ ct₀ keys₀ =>
        obtain ⟨pk', ent', a₁, b₁, e₁, d₁, _, hikm₁, hkeys₁, hroles₁⟩ := hdone
        have hevA : T.EventLoggedAt (PQXDHEvent.AliceDone a₀ b₀ ikA₀ ikB₀ spk₀ pqpk₀ opk₀ ek₀ ct₀ keys₀) j := by
          rw [Trace.EventLoggedAt_eq_1]; cases e0; dsimp only at hev; subst hev; exact hat
        obtain ⟨t, sA, rfl, hs, -, -, -, hag, -⟩ := hinv.aliceDone _ _ _ _ _ _ _ _ _ _ _ hevA
        rcases hk : kemEncap pqpk₀ (Symbolic.Swarm.COMPOSED.CompKeyInversion.rnd (t + 1) 32) with ⟨c₀, s₀⟩
        unfold DY.Libsignal.PQXDH.aliceAgreement at hag
        rw [hk] at hag; simp only [Prod.mk.injEq] at hag
        have hrnd : Symbolic.Swarm.COMPOSED.CompKeyInversion.rnd (t + 1) 32 = randTerm (t + 1) 32 := rfl
        rw [hrnd] at hk
        have hikm_eq := hrk_inj ((congrArg HandshakeKeys.rk (hikm₁ ▸ hkeys₁)).symm.trans
          (congrArg HandshakeKeys.rk hag.2))
        have hss_eq := pqxdhIkm_kemLeaf_eq_kg (.inl ⟨_, _, rfl⟩) (.inl ⟨_, _, by rw [hk]⟩) hikm_eq
        exact ⟨t, a₀, b₀, ikA₀, ikB₀, spk₀, pqpk₀, opk₀, ek₀, ct₀, keys₀, a₁, b₁, e₁, d₁,
          hs, hevA, hroles₁, by rw [hk]; exact hss_eq ▸ hikm₁⟩
      all_goals cases hdone
    have kem_cases : ∀ (sk ct : Bytes), ct.AttackerKnows T →
        (∃ pk₂ ent₂, (errToOption (kemDecap sk ct)).getD (kemRejKey sk ct) = (kemEncap pk₂ ent₂).2 ∧
          (ent₂.AttackerKnows T ∨ (kemEncap pk₂ ent₂).1.AttackerKnows T)) ∨
        (∃ sk₂ ct₂, (errToOption (kemDecap sk ct)).getD (kemRejKey sk ct) = kemRejKey sk₂ ct₂) := by
      intro sk ct hct_ak
      cases hd : errToOption (kemDecap sk ct) with
      | none => exact .inr ⟨sk, ct, rfl⟩
      | some s =>
        obtain ⟨ent₂, hct_eq, hs_eq⟩ := errToOption_kemDecap_eq_some_iff.mp hd
        exact .inl ⟨kemPk sk, ent₂, hs_eq, Or.inr (hct_eq ▸ hct_ak)⟩
    obtain ⟨a₂, b₂, e₂, d₂, ss₂', hroles₂, hleaf₂, hikm₂, hB_ss⟩ :
        ∃ (a₂ b₂ e₂ : Bytes) (d₂ : Option Bytes) (ss₂' : Bytes),
          IkmRoleHoles (IkAt T) (SpkAt T) (OpkAt T) (EkAt T) true a₂ b₂ e₂ d₂ ∧
          KemLeaf ss₂' ∧ pqxdhIkm a b e d ss₂ = pqxdhIkm a₂ b₂ e₂ d₂ ss₂' ∧
          ((∃ pk₂ ent₂, ss₂' = (kemEncap pk₂ ent₂).2 ∧
              (ent₂.AttackerKnows T ∨ (kemEncap pk₂ ent₂).1.AttackerKnows T)) ∨
            (∃ sk₂ ct₂, ss₂' = kemRejKey sk₂ ct₂)) := by
      rcases hB with hlog | ⟨_, hbob⟩
      · rcases hlog with ⟨ev, ⟨j, e0, hat, rfl⟩, hdone⟩
        cases hev : e0.ev <;> rw [hev] at hdone
        case BobDone b₁ a₁ ikB₁ ikA₁ spk₁ pqpk₁ opk₁ ek₁ ct₁ keys₁ =>
          obtain ⟨ss₂', a₂, b₂, e₂, d₂, hleaf₂, hikm₂, hkeys₁, hroles₂⟩ := hdone
          have hevB : T.EventLoggedAt (PQXDHEvent.BobDone b₁ a₁ ikB₁ ikA₁ spk₁ pqpk₁ opk₁ ek₁ ct₁ keys₁) j := by
            rw [Trace.EventLoggedAt_eq_1]; cases e0; dsimp only at hev; subst hev; exact hat
          obtain ⟨_, _, pqsk, _, _, -, -, -, -, -, -, -, -, -, hss₀, hkeys₀, -⟩ :=
            hinv.bobDone _ _ _ _ _ _ _ _ _ _ j hevB
          have hikm_eq := hrk_inj ((congrArg HandshakeKeys.rk (hikm₂ ▸ hkeys₁)).symm.trans
            (congrArg HandshakeKeys.rk (hss₀ ▸ hkeys₀)))
          have hss₂_eq := pqxdhIkm_kemLeaf_eq_kg hleaf₂ (kemLeaf_bobKemShareKg pqsk ct₁) hikm_eq
          exact ⟨a₂, b₂, e₂, d₂, ss₂', hroles₂, hleaf₂, hikm₂,
            hss₂_eq ▸ kem_cases pqsk ct₁
              (Symbolic.Swarm.CREF.TR.G1.Spine.bobDone_ct_pqpk_attackerKnows_of_reachable hreach hevB).1⟩
        all_goals cases hdone
      · obtain ⟨a₂, b₂, e₂, d₂, ss₂', hikm₂, hroles₂, hleaf₂⟩ :=
          loggedOrBobIkmRkKg_roleHoles hwf hnc hopk_valid (Or.inr ⟨rfl, hbob⟩)
        have hss₂_eq := pqxdhIkm_kemLeaf_eq_kg hleaf₂ (kemLeaf_bobKemShareKg pqskTerm x.ct) (hikm₂.symm.trans hbob)
        exact ⟨a₂, b₂, e₂, d₂, ss₂', hroles₂, hleaf₂, hikm₂, hss₂_eq ▸ kem_cases pqskTerm x.ct hx_ct_ak⟩
    have hleaf_eq : (gamma' interp S g (kemEncap pqpk₀ (randTerm (t + 1) 32)).2).shape =
        (gamma' interp S g ss₂').shape → (kemEncap pqpk₀ (randTerm (t + 1) 32)).2 = ss₂' := fun hsh' => by
      obtain ⟨pk₂', e₂', hu_eq, _, _, he_sh⟩ :=
        Symbolic.Swarm.CREF.Stage1Kyber.eq_kemSS_of_shape_eq_kemSS_len32 interp S g
          (halice_len32 t hs) hsh'.symm
      rcases hB_ss with ⟨pk₂, ent₂, rfl, hB_ak⟩ | ⟨sk₂, ct₂, rfl⟩
      · obtain ⟨_, rfl⟩ := Symbolic.Swarm.CREF.Stage1Kyber.kemEncap_snd_inj hu_eq
        have hsz : (32 : Nat) ≠ 0 := by decide
        rw [(Symbolic.Swarm.CREF.Stage1Kyber.shape_eq_randTerm_iff interp S g _ hsz).mpr rfl] at he_sh
        have hent_eq := (Symbolic.Swarm.CREF.Stage1Kyber.shape_eq_randTerm_iff interp S g ent₂ hsz).mp he_sh
        subst hent_eq
        have hnot_pub := Symbolic.Swarm.COMPOSED.CompInv.not_pub_coins_of_spqrInv hinv hs
        have hrnd : Symbolic.Swarm.COMPOSED.CompKeyInversion.rnd (t + 1) 32 = randTerm (t + 1) 32 := rfl
        rw [hrnd] at hnot_pub
        rcases hB_ak with hent_ak | hct_ak
        · exact absurd (Symbolic.Swarm.COMPOSED.CompInv.CompPubInv.Pub.of_attackerKnows hinv hent_ak) hnot_pub
        · rcases Symbolic.Swarm.CREF.TR.G1.Spine.kemEncap_fst_attackerKnows_inv hreach hct_ak with hent_ak |
            ⟨t', _, _, _, _, _, pqpk', _, _, _, _, hevA', rfl, hr_eq⟩
          · exact absurd (Symbolic.Swarm.COMPOSED.CompInv.CompPubInv.Pub.of_attackerKnows hinv hent_ak) hnot_pub
          · have ht_eq : t = t' := by have := randTerm32_injective hr_eq; omega
            subst ht_eq
            injection Symbolic.Swarm.COMPOSED.CompInv.CompPresBob.evAt_unique hevA hevA' with
              _ _ _ _ _ hpq _ _ _ _
            rw [hpq]
      · exact absurd hu_eq (kemRejKey_ne_kemEncap_snd sk₂ ct₂ pk₂' e₂')
    unfold pqxdhIkm at hikm₁ hikm₂
    have htail₁ := (concat_injective (concat_injective (concat_injective (concat_injective hikm₁).2).2).2).2
    have htail₂ := (concat_injective (concat_injective (concat_injective (concat_injective hikm₂).2).2).2).2
    cases d <;> cases d₁ <;> cases d₂ <;> dsimp only at htail₁ htail₂
    · rw [htail₁, htail₂] at hsh_ss ⊢; exact hleaf_eq hsh_ss
    · rw [htail₁, htail₂] at hsh_ss
      exact absurd hsh_ss (Symbolic.Swarm.CREF.TR.G1.ShapeModKem.shape_kemLeaf_ne_concat interp S g (.inl ⟨_, _, rfl⟩))
    · rw [htail₁, htail₂] at hsh_ss
      exact absurd hsh_ss.symm (Symbolic.Swarm.CREF.TR.G1.ShapeModKem.shape_kemLeaf_ne_concat interp S g hleaf₂)
    · rename_i x₁ x₂; rw [htail₁, htail₂] at hsh_ss ⊢
      obtain ⟨hx_sh, hss_sh⟩ := Symbolic.Swarm.CREF.TR.G1.ShapeModKem.shape_concat_inj interp S g hsh_ss
      obtain ⟨pk₁', t_ek, rfl, hek⟩ := hroles₁.2.2.2 x₁ rfl
      obtain ⟨pk₂', t_opk, rfl, hopk⟩ := hroles₂.2.2.2 x₂ rfl
      rw [Symbolic.Swarm.CREF.TR.G1.Spine.eq_of_dh_randTerm32_shape_eq_of_ne interp S g pk₁' pk₂' t_ek t_opk
        (fun h => ekAt_opkAt_false T t_ek hek (h ▸ hopk)) hx_sh, hleaf_eq hss_sh]
    · exact absurd htail₁.symm (kemLeaf_ne_concat_kg (.inl ⟨_, _, rfl⟩))
    · exact absurd htail₁.symm (kemLeaf_ne_concat_kg (.inl ⟨_, _, rfl⟩))
    · exact absurd htail₂.symm (kemLeaf_ne_concat_kg hleaf₂)
    · rw [(concat_injective htail₁).2, (concat_injective htail₂).2] at hsh_ss ⊢; exact hleaf_eq hsh_ss
  exact Symbolic.Swarm.CREF.TR.G1.Spine.eq_of_shape_eq_of_spineRk interp S g
    (ikAt_spkAt_false _) (ekAt_ikAt_false _) (ekAt_spkAt_false _) (ekAt_opkAt_false _)
    (fun _ _ => loggedOrBobIkmRkKg_roleHoles hwf hnc hopk_valid)
    (fun c₁ c₂ _ _ _ _ _ _ _ hB₁ hB₂ hc hss_sh => by
      cases c₁ <;> cases c₂ <;> try cases hc
      · exact kem_eq hB₁ hB₂ hss_sh
      · exact (kem_eq hB₂ hB₁ hss_sh.symm).symm)
    hu' hv' hsh hp

/-! ### 5B.1 Unified `BobQKg` Peeling + Case A (`rpkKg_seed_ak_exactRep`) -/

private def BobQKg (keys' : HandshakeKeys) (msg' : TRSignalMsg) (v : Bytes) : Prop :=
  (∃ (j : Nat) (b : Bool), v = ckOut b (chainKeyAt (createChain keys'.rk msg'.ratchetKey (randTerm 10 32)).2 j)) ∨
  v = keys'.rk

private theorem ek_eq_dhPk_of_spineRk_keys_rk (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (hwf : KeygenSetupWF ks)
    (hnc : NoCorruptKg ss)
    (hrk : SpineRk (LoggedIkmRk (runTraceN ks ss)) false (bobHandshakeKeysKg pqskTerm opkTerm? x').rk) :
    ∃ t, normalizeX25519Key x'.ek = dhPk (randTerm t 32) := by
  have hlog : LoggedIkmRk (runTraceN ks ss) false
      (pqxdhIkm (agree (dhPk (randTerm 0 32)) (randTerm 10 32))
        (agree x'.ek (randTerm 5 32)) (agree x'.ek (randTerm 10 32))
        (opkTerm?.map (agree x'.ek ·)) (bobKemShareKg pqskTerm x'.ct)) :=
    Symbolic.Swarm.CREF.TR.G1.Spine.spineRk_pqxdhKdf_rk_inv interp S g hrk
  obtain ⟨_, b, _, _, _, hm, hroles, _⟩ := loggedIkmRk_roleHoles hlog
  have hb : agree x'.ek (randTerm 5 32) = b := by
    unfold pqxdhIkm at hm; exact (concat_injective (concat_injective (concat_injective hm).2).2).1
  obtain ⟨_, ⟨pk', t, hbdh, hek⟩, _, _⟩ := hroles
  have hne_t : 5 ≠ t := fun h => ekAt_ikAt_false _ t hek (h ▸ ikAt_bob_runTraceN hwf hnc)
  exact ⟨t, Symbolic.Swarm.CREF.G1bAux.dh_eq_dh_of_ne hne_t (by rw [← hbdh, ← hb]; rfl)⟩

private abbrev BobCkCaseKg (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (T : ExecTrace) (keys' : HandshakeKeys) (msg' : TRSignalMsg)
    (P : Bytes → Bytes → Prop) : Prop :=
  ∀ {u j_v b_v}, SpineRk (LoggedIkmRk T) true u →
    (gamma' interp S g u).shape =
      (gamma' interp S g (ckOut b_v (chainKeyAt (createChain keys'.rk msg'.ratchetKey (randTerm 10 32)).2 j_v))).shape →
    P u (ckOut b_v (chainKeyAt (createChain keys'.rk msg'.ratchetKey (randTerm 10 32)).2 j_v))

private theorem bobHandshakeKeysKg_rk_def (pqsk : Bytes) (opk : Option Bytes) (x : PreKeyRepKg) :
    (bobHandshakeKeysKg pqsk opk x).rk = hkdfBlock1 (hmac zeroSalt
      (pqxdhIkm (agree (dhPk (randTerm 0 32)) (randTerm 10 32)) (agree x.ek (randTerm 5 32))
        (agree x.ek (randTerm 10 32)) (opk.map (agree x.ek ·)) (bobKemShareKg pqsk x.ct))) pqxdhLabel := rfl

/-- Shared `RecvChainSpine` separation kernel powering both Case A (`view? DhPk = none`) and
Case B2 (`SeedSepAKBobKg`). -/
private theorem bobQ_sep_of_recvChainSpine (hnc : NoCorruptKg ss) (msg' : TRSignalMsg)
    {P : Bytes → Bytes → Prop}
    (hck_case : BobCkCaseKg interp S g (runTraceN ks ss) (bobHandshakeKeysKg pqskTerm opkTerm? x') msg' P)
    {c : RecvChain} (hc : RecvChainSpine (runTraceN ks ss) c) (b_u : Bool) {v' : Bytes}
    (hv : BobQKg (bobHandshakeKeysKg pqskTerm opkTerm? x') msg' v')
    (hsh : (gamma' interp S g (ckOut b_u c.chainKey)).shape = (gamma' interp S g v').shape) :
    P (ckOut b_u c.chainKey) v' ∨
    ∃ s i₀, ckOut b_u c.chainKey = kdfExtract s i₀ ∧
      s.AttackerKnows (runTraceN ks ss) ∧ i₀.AttackerKnows (runTraceN ks ss) := by
  have hrk_def := bobHandshakeKeysKg_rk_def pqskTerm opkTerm? x'
  rcases hc with ⟨rk', t, j_u, -, -, hcj, hH | hprk⟩ | ⟨_, _, _, _, _, _, j_u, hcj, _⟩
  · rcases hv with ⟨j_v, b_v, rfl⟩ | rfl
    · obtain ⟨_, st', _, j', hst', hcks, _⟩ := hH
      have hsp0 : SpineRk (LoggedIkmRk (runTraceN ks ss)) true (createChain rk' c.ratchetKey (randTerm t 32)).2 :=
        spineRk_of_chainKeyAt interp S g j' (hcks ▸ (spStateRk_of_trStoredAt (traceOkR_runTraceN ks ss hnc) hst').cks)
      exact .inl (hck_case (hcj ▸ spineRk_ckOut b_u (spineRk_chainKeyAt hsp0 j_u)) hsh)
    · rw [hcj, createChain_snd_eq, hrk_def] at hsh
      exact absurd hsh (ckOut_ne_hkdfBlock1 b_u _ _ _ _ j_u)
  · rw [hcj, createChain_snd_eq]
    exact .inr (ckOut_hkdfBlock2_split_of_ak hprk b_u j_u)
  · rcases hv with ⟨j_v, b_v, rfl⟩ | rfl
    · rw [hcj, pqxdhKdf_ck_eq, createChain_snd_eq] at hsh
      exact absurd (Symbolic.Swarm.CREF.CliPure.hkdfBlock2_inj (ckOut_align hsh).2.2).2.symm
        (shape_lit_wr_ne_pq interp S g)
    · rw [hcj, pqxdhKdf_ck_eq, hrk_def] at hsh
      exact absurd hsh (ckOut_ne_hkdfBlock1 b_u _ _ _ _ j_u)

/-- Shared `HonestKdfOut ∨ SkippedSeedLogged` separation kernel powering both Case A and Case B2. -/
private theorem bobQ_sep_of_honestKdf (hreach : (runTraceN ks ss).Reachable reachability)
    (hnc : NoCorruptKg ss) (msg' : TRSignalMsg) {P : Bytes → Bytes → Prop}
    (hck_case : BobCkCaseKg interp S g (runTraceN ks ss) (bobHandshakeKeysKg pqskTerm opkTerm? x') msg' P)
    {u' v' : Bytes}
    (hu : HonestKdfOut (runTraceN ks ss) u' ∨ SkippedSeedLogged (runTraceN ks ss) u')
    (hv : BobQKg (bobHandshakeKeysKg pqskTerm opkTerm? x') msg' v')
    (hsh : (gamma' interp S g u').shape = (gamma' interp S g v').shape) :
    P u' v' ∨
    ∃ s i₀, u' = kdfExtract s i₀ ∧
      s.AttackerKnows (runTraceN ks ss) ∧ i₀.AttackerKnows (runTraceN ks ss) := by
  have hrk_def := bobHandshakeKeysKg_rk_def pqskTerm opkTerm? x'
  rcases hu with ⟨me, st, idx, hst, rfl | rfl | ⟨c, hc, rfl⟩⟩ | ⟨k, ses, pk, n, rIdx, src, hev⟩
  · obtain ⟨prk, hrk⟩ := stored_rk_form hreach hst
    rcases hv with ⟨j_v, b_v, rfl⟩ | rfl
    · rw [hrk, createChain_snd_eq] at hsh
      exact absurd hsh.symm (ckOut_ne_hkdfBlock1 b_v _ _ _ _ j_v)
    · rw [hrk, hrk_def] at hsh
      exact absurd (Symbolic.Swarm.CREF.CliPure.hkdfBlock1_inj hsh).2 (shape_lit_wr_ne_pq interp S g)
  · rcases hv with ⟨j_v, b_v, rfl⟩ | rfl
    · exact .inl (hck_case (spStateRk_of_trStoredAt (traceOkR_runTraceN ks ss hnc) hst).cks hsh)
    · obtain ⟨rk1, k, j_u, hcks, _⟩ := stCksIsCreateChain_of_stored hreach hst
      have hsh' : (gamma' interp S g (ckOut false (chainKeyAt (createChain rk1 k st.dhs).2 j_u))).shape =
          (gamma' interp S g (bobHandshakeKeysKg pqskTerm opkTerm? x').rk).shape := by simpa [ckOut, ← hcks] using hsh
      rw [createChain_snd_eq, hrk_def] at hsh'
      exact absurd hsh' (ckOut_ne_hkdfBlock1 false _ _ _ _ j_u)
  · exact bobQ_sep_of_recvChainSpine hnc msg' hck_case ((stRkSpine_of_stored hreach hst).2 c hc) false hv hsh
  · obtain ⟨c, hc, rfl⟩ := (jRkSpine_reachable hreach (Trace.le_refl _)).2 k ses pk n u' rIdx src hev
    exact bobQ_sep_of_recvChainSpine hnc msg' hck_case (activeRecvChainSpine_imp_recvChainSpine hc) true hv hsh

private theorem rpkKg_forged_exactRep_of_ek (hcontracts : ExternContractsHoldKeygen interp)
    (hwf : KeygenSetupWF ks)
    (hsetup : GhostAndSemMatchKeygenSetup interp kyber1024KeyPair ks S g)
    (hc : RecvAcceptContractKg interp ks S stB b pt q kpkId pqskTerm kseed ct_wire opkTerm? opkSec?)
    {msg' : TRSignalMsg} {c'_orig : RecvChain} {stSpqr' salt' seed' : Bytes}
    (hnk : ¬ KyberMismatchOnKeygen interp kyber1024KeyPair ks S g q x')
    (hx' : x' ∈ preKeyRepresentationsOnKeygen interp ks S g (runTraceN ks ss) b)
    (hparse : parseTrSignalMsg x'.msg = some msg')
    (hcmk' : consumeMessageKey (bobInitChainKg (bobHandshakeKeysKg pqskTerm opkTerm? x') msg')
      msg'.counter = some (seed', c'_orig))
    (hspqr' : DY.Spqr.spqrRecv (DY.Spqr.spqrInit (bobHandshakeKeysKg pqskTerm opkTerm? x').pqr spqrB2A)
      msg'.pqRatchet (preKeySpqrIndex q) = some (stSpqr', salt'))
    (hlow' : DY.Libsignal.TripleRatchet.x25519LowOrder msg'.ratchetKey = false)
    {ek_x : Bytes} {c0 : RecvChain} {st0 salt0 seed0 : Bytes}
    (hek_x_ak : ek_x.AttackerKnows (runTraceN ks ss))
    (hek_x_gam : gamma interp S g ek_x = gamma interp S g x'.ek)
    (hek_x_can : isCanonicalKey ek_x = true)
    (hcmk0 : consumeMessageKey (bobInitChainKg (bobHandshakeKeysKg pqskTerm opkTerm? ⟨ek_x, x'.ct, x'.msg⟩) msg')
      msg'.counter = some (seed0, c0))
    (hspqr0 : DY.Spqr.spqrRecv (DY.Spqr.spqrInit (bobHandshakeKeysKg pqskTerm opkTerm? ⟨ek_x, x'.ct, x'.msg⟩).pqr
        spqrB2A) msg'.pqRatchet (preKeySpqrIndex q) = some (st0, salt0))
    (hseed_x_ak : seed0.AttackerKnows (runTraceN ks ss)) :
    ExactRepKg interp ks S g ss b pt q pqskTerm opkTerm? x' := by
  let tr := runTraceN ks ss
  have ⟨_, hct_ak, hmsg_ak, ⟨p₁, hp₁, hbase₁, hkyb₁, hmsgb₁, hv4₁, hspk₁, hkpk₁, hik₁, hopk₁⟩,
    p₀, hp₀, ⟨msg₀, hparse₀, hw₀, hm₀, hspqr₀, hct₀, hrk₀, hpq₀, hcnt₀, hv₀'⟩⟩ := hx'
  cases hc.parse_eq.symm.trans hp₁; cases hc.parse_eq.symm.trans hp₀
  rw [hparse] at hparse₀; cases Option.some.inj hparse₀
  let x₀ : PreKeyRepKg := ⟨ek_x, x'.ct, x'.msg⟩
  have hx₀ : x₀ ∈ preKeyRepresentationsOnKeygen interp ks S g tr b :=
    ⟨hek_x_ak, hct_ak, hmsg_ak, ⟨q, hc.parse_eq, by dsimp [x₀]; rw [hek_x_gam]; exact hbase₁,
        hkyb₁, hmsgb₁, hv4₁, hspk₁, hkpk₁, hik₁, hopk₁⟩,
      q, hc.parse_eq, ⟨msg', hparse, hw₀, hm₀, hspqr₀, hct₀, hrk₀, hpq₀, hcnt₀, hv₀'⟩⟩
  obtain ⟨_, _, _, _, hcmk'_a, hspqr'_a, hsalt'_g, hseed'_g, _, hmac_T_gamma, hdec_wire⟩ :=
    rpkKg_bobSaltSeed_gamma hcontracts hwf hsetup hc hnk hx' hparse
  rw [hcmk'] at hcmk'_a; rcases Prod.mk.inj (Option.some.inj hcmk'_a) with ⟨rfl, rfl⟩
  rw [hspqr'] at hspqr'_a; rcases Prod.mk.inj (Option.some.inj hspqr'_a) with ⟨rfl, rfl⟩
  obtain ⟨_, _, _, _, hcmk0_a, hspqr0_a, _, hseed0_g, _, _, _⟩ :=
    rpkKg_bobSaltSeed_gamma hcontracts hwf hsetup hc
      ((kyberMismatchOnKeygen_congr_ct (x := x₀) (y := x') rfl).not.mpr hnk) hx₀ hparse
  rw [hcmk0] at hcmk0_a; rcases Prod.mk.inj (Option.some.inj hcmk0_a) with ⟨rfl, rfl⟩
  rw [hspqr0] at hspqr0_a; rcases Prod.mk.inj (Option.some.inj hspqr0_a) with ⟨rfl, rfl⟩
  let pqSalt := litOf (gamma interp S g salt')
  let m := litOf pt
  let ct_term := DY.SymEnc.symEnc (trMsgKeys pqSalt seed0).cipherKey (trMsgKeys pqSalt seed0).iv m
  obtain ⟨hck_gam, hmk_gam, hiv_gam⟩ :=
    Symbolic.Swarm.CREF.TR.G1.gamma_trMsgKeys_eq_of_gamma_eq interp S g
      (gamma_litOf interp S g _) (hseed0_g.trans hseed'_g.symm)
  obtain ⟨hck_kn, hmk_kn, hiv_kn⟩ := trMsgKeys_attackerKnows (knows_litOf _ tr) hseed_x_ak
  have hct_kn : ct_term.AttackerKnows tr :=
    DY.SymEnc.attacker_knows_symEnc _ _ _ tr hck_kn hiv_kn (knows_litOf pt _)
  obtain ⟨tw₀, _, _, hpack, hrk_eq, _, hpq_eq⟩ := Symbolic.Swarm.CREF.TR.G1.parseTrSignalMsg_unpack_c hparse
  have hpack_wire : msg'.wire = DY.TrWire.trWireMsg tw₀.version tw₀.senderRatchetKey
      tw₀.counter tw₀.previousCounter tw₀.ciphertext tw₀.pqRatchet tw₀.encodingVariation := hpack
  have hargs₀ := DY.TrWire.attacker_knows_trWireMsg_args tw₀.version tw₀.senderRatchetKey
    tw₀.counter tw₀.previousCounter tw₀.ciphertext tw₀.pqRatchet tw₀.encodingVariation tr
    (hpack_wire ▸ (attackerKnows_ratchetKey_and_wire_of_parseTrSignalMsg hmsg_ak hparse).2)
  have hck_len : (gamma interp S g (trMsgKeys salt' seed').cipherKey).length = 32 := by
    unfold trMsgKeys hkdfBlock1 hmac; rw [gamma_kdfExtract_tr]; exact Symbolic.Swarm.CREF.TR.length_hmacWith _ _ _
  have hiv_len : ((gamma interp S g (trMsgKeys salt' seed').iv).take 16).length = 16 := by
    have h32 : (gamma interp S g (trMsgKeys salt' seed').iv).length = 32 := by
      unfold trMsgKeys DY.Libsignal.TripleRatchet.hkdfBlock3 hmac
      rw [gamma_kdfExtract_tr]; exact Symbolic.Swarm.CREF.TR.length_hmacWith _ _ _
    rw [List.length_take, h32]; decide
  have hct_gam : gamma interp S g ct_term = q.inner.ciphertext := by
    rw [← hct₀]; dsimp only [ct_term, m]
    rw [Symbolic.Swarm.CREF.TR.G1.gamma_symEnc_tr, gamma_litOf, hck_gam, hiv_gam,
      hcontracts.1.aes_cbc_encrypt_of_decrypt _ _ _ _ hck_len hiv_len hdec_wire, Option.getD_some]
  obtain ⟨v, _, hwire_forged_kn, hwire_forged_take, _, _, hforged⟩ :=
    exists_trWire_rep_with_pqTerm_kg hc.tryFrom_ok msg'.ratchetKey ct_term msg'.pqRatchet
      (hrk_eq ▸ hargs₀.1) hct_kn (hpq_eq ▸ hargs₀.2.2) hrk₀ hct_gam
  let wire_forged := DY.TrWire.trWireMsg (UInt8.ofBitVec q.inner.messageVersion)
    msg'.ratchetKey (UInt32.ofBitVec q.inner.counter) (UInt32.ofBitVec q.inner.previousCounter)
    ct_term msg'.pqRatchet v
  let mac_forged := computeMac (trMsgKeys pqSalt seed0).macKey
    (serializedIk (dhPk (randTerm 0 32))) (serializedIk (dhPk (randTerm 5 32))) wire_forged
  have L := setupTraceN_full_layout ks hwf
  have hmac_forged_kn : mac_forged.AttackerKnows tr :=
    DY.Trunc.attacker_knows_trunc8 _ _ (ak_hmac hmk_kn (ak_concat
      (ak_concat (ak_lit _) (attackerKnows_of_at?_network (at?_some_of_le (runSteps_le ss _) L.net_ikA)))
      (ak_concat (ak_concat (ak_lit _) (attackerKnows_of_at?_network (at?_some_of_le (runSteps_le ss _) L.net_ikB)))
        hwire_forged_kn)))
  have hmac_forged_gam : gamma interp S g mac_forged = q.message.drop (q.message.length - 8) := by
    rw [← hm₀, ← hmac_T_gamma]; dsimp only [mac_forged]; unfold computeMac hmac
    rw [gamma_trunc8, gamma_trunc8, gamma_kdfExtract_tr, gamma_kdfExtract_tr,
      gamma_concat, gamma_concat, gamma_concat, gamma_concat, hmk_gam, hwire_forged_take.trans hw₀.symm]
  obtain ⟨ht_forged_kn, ht_forged_gam, hparse_forged, hver_forged, _, hctr_forged, _, _, _⟩ :=
    hforged mac_forged hmac_forged_kn (Symbolic.Swarm.CREF.TR.G1.length_computeMac_tr _ _ _ _)
      hmac_forged_gam (spqrHeadedKg_trunc8 _)
  have hctr_eq : UInt32.ofBitVec q.inner.counter = msg'.counter :=
    UInt32.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (hctr_forged.trans hcnt₀.symm))
  exact ⟨⟨ek_x, x'.ct, concat wire_forged mac_forged⟩, _, c0, st0, salt0, seed0, pqSalt, m, rfl,
    ⟨hek_x_ak, hct_ak, ht_forged_kn,
      ⟨q, hc.parse_eq, by dsimp; rw [hek_x_gam]; exact hbase₁,
        hkyb₁, ht_forged_gam.symm, hv4₁, hspk₁, hkpk₁, hik₁, hopk₁⟩,
      q, hc.parse_eq, ⟨_, hparse_forged, hwire_forged_take, hmac_forged_gam,
        spqrHeadedKg_trunc8 _, hct_gam, hrk₀, hpq₀, hctr_forged, hver_forged⟩⟩,
    hek_x_can, hparse_forged, hlow', hctr_eq ▸ hcmk0, hspqr0, knows_litOf _ _, rfl,
    by dsimp only [ct_term]; rw [DY.SymEnc.symDec_symEnc]; rfl, gamma_litOf interp S g pt⟩

private theorem rpkKg_peel_bobQ_of_view_none (hwf : KeygenSetupWF ks)
    (hnc : NoCorruptKg ss) (msg' : TRSignalMsg)
    (hreach : (runTraceN ks ss).Reachable reachability)
    (hv : (normalizeX25519Key x'.ek).view? DY.DiffieHellman.DhPk.SubF = none)
    {s₁ i₁ : Bytes} (hu : (kdfExtract s₁ i₁).AttackerKnows (runTraceN ks ss))
    (hQ : BobQKg (bobHandshakeKeysKg pqskTerm opkTerm? x') msg' (kdfExtract s₁ i₁))
    (h7 : ∀ b1, (gamma' interp S g (concat b1 (concat pqxdhLabel (litByte 3)))).shape ≠
      (gamma' interp S g i₁).shape) :
    s₁.AttackerKnows (runTraceN ks ss) ∧ i₁.AttackerKnows (runTraceN ks ss) := by
  obtain ⟨s', i', hu_eq, _, hi, hprov⟩ := peel_outer interp S g hreach hu rfl
  obtain ⟨rfl, rfl⟩ := kdfExtract_injective hu_eq.symm
  rcases hprov with hH | ⟨b1, rfl⟩ | ⟨hs', hi'⟩
  · rcases bobQ_sep_of_honestKdf (interp := interp) (S := S) (g := g) hreach hnc msg'
      (P := fun u v => u = v → False)
      (fun {u j_v b_v} hsp _ heq => by
        have hsp_ck : SpineRk (LoggedIkmRk (runTraceN ks ss)) true
            (chainKeyAt (createChain (bobHandshakeKeysKg pqskTerm opkTerm? x').rk
              msg'.ratchetKey (randTerm 10 32)).2 j_v) := by
          cases b_v <;> (unfold ckOut at heq; dsimp only at heq)
          · exact heq ▸ hsp
          · exact Symbolic.Swarm.CREF.TR.G1.Spine.spineRk_kdfCk_snd_inv interp S g (heq ▸ hsp)
        obtain ⟨hrk, _⟩ := Symbolic.Swarm.CREF.TR.G1.Spine.spineRk_kdfRk_snd_inv interp S g
          (spineRk_of_chainKeyAt interp S g j_v hsp_ck)
        obtain ⟨t, ht⟩ := ek_eq_dhPk_of_spineRk_keys_rk interp S g hwf hnc hrk
        rw [ht] at hv; dsimp only [dhPk] at hv; rw [DY.BytesView.view_pack] at hv; cases hv)
      hH hQ rfl with hf | ⟨s'', i'', heq, hs'', hi''⟩
    · exact False.elim (hf rfl)
    · obtain ⟨rfl, rfl⟩ := kdfExtract_injective heq; exact ⟨hs'', hi''⟩
  · exact absurd hi (h7 b1)
  · exact ⟨hs', hi'⟩

private theorem isCanonical_and_keys_of_norm_dhPk {pqskTerm : Bytes} {opkTerm? : Option Bytes}
    {x : PreKeyRepKg} {sk t' : Bytes} (h : normalizeX25519Key x.ek = dhPk sk) :
    isCanonicalKey (normalizeX25519Key x.ek) = true ∧
    bobHandshakeKeysKg pqskTerm opkTerm? ⟨normalizeX25519Key x.ek, x.ct, t'⟩ =
      bobHandshakeKeysKg pqskTerm opkTerm? x := by
  have hv : (dhPk sk).view? DY.X25519.Variant.SubF = none := DY.BytesView.view?_pack_eq_none _ _
  have hl : (dhPk sk).view? DY.Literal.Literal.SubF = none := DY.BytesView.view?_pack_eq_none _ _
  refine ⟨by rw [h]; simp only [isCanonicalKey, DY.Libsignal.PQXDH.x25519LowOrder, normalizeX25519Key,
      hv, DY.Literal.bytesToLiteral, DY.Literal.CanMkLiteral.bytesToLiteral, hl]; rfl, ?_⟩
  have hidem : normalizeX25519Key (normalizeX25519Key x.ek) = normalizeX25519Key x.ek := by
    rw [h]; simp only [normalizeX25519Key, hv]
  unfold bobHandshakeKeysKg agree; simp only [hidem]

private theorem rpkKg_seed_ak_exactRep (hcontracts : ExternContractsHoldKeygen interp)
    (hwf : KeygenSetupWF ks) (hreach : (runTraceN ks ss).Reachable reachability)
    (hnc : NoCorruptKg ss) (hsetup : GhostAndSemMatchKeygenSetup interp kyber1024KeyPair ks S g)
    (hc : RecvAcceptContractKg interp ks S stB b pt q kpkId pqskTerm kseed ct_wire opkTerm? opkSec?)
    {msg' : TRSignalMsg} {c' : RecvChain} {stSpqr' salt' seed' : Bytes}
    (hnk : ¬ KyberMismatchOnKeygen interp kyber1024KeyPair ks S g q x')
    (hx' : x' ∈ preKeyRepresentationsOnKeygen interp ks S g (runTraceN ks ss) b)
    (hparse : parseTrSignalMsg x'.msg = some msg')
    (hcmk : consumeMessageKey (bobInitChainKg (bobHandshakeKeysKg pqskTerm opkTerm? x') msg')
      msg'.counter = some (seed', c'))
    (hspqr : DY.Spqr.spqrRecv (DY.Spqr.spqrInit (bobHandshakeKeysKg pqskTerm opkTerm? x').pqr spqrB2A)
      msg'.pqRatchet (preKeySpqrIndex q) = some (stSpqr', salt'))
    (hlow' : DY.Libsignal.TripleRatchet.x25519LowOrder msg'.ratchetKey = false)
    (hseed_ak : seed'.AttackerKnows (runTraceN ks ss)) :
    ExactRepKg interp ks S g ss b pt q pqskTerm opkTerm? x' := by
  obtain ⟨hek_g, _, ⟨msg₁, hparse₁, _, _, _, _, _, hpq_g, hcnt_eq, _⟩⟩ :=
    rpkKg_rep_ek_ct_gamma hc.parse_eq hc.ct_q hx'
  rw [hparse] at hparse₁; cases Option.some.inj hparse₁
  cases hv : (normalizeX25519Key x'.ek).view? DY.DiffieHellman.DhPk.SubF with
  | some s =>
    have hek_key : normalizeX25519Key x'.ek = dhPk s.sk := by
      have hpv := Bytes.pack_view? DY.DiffieHellman.DhPk.SubF (normalizeX25519Key x'.ek)
      rw [hv] at hpv; exact hpv.symm
    have hek_x_gam : gamma interp S g (normalizeX25519Key x'.ek) = gamma interp S g x'.ek :=
      Symbolic.Swarm.CREF.leaf_gamma_x25519Key_eq interp S g hcontracts.1 hcontracts.2.1
        hcontracts.2.2 x'.ek s.sk hek_key (by rw [hek_g, ekBytes_eq_drop_kg]; exact hc.baseKey_ok.2.1)
        (by rw [hek_g, ekBytes_eq_drop_kg]; exact hc.baseKey_ok.2.2.2)
    obtain ⟨hek_x_can, hkeys_eq⟩ := isCanonical_and_keys_of_norm_dhPk (pqskTerm := pqskTerm) (opkTerm? := opkTerm?)
      (t' := x'.msg) hek_key
    exact rpkKg_forged_exactRep_of_ek hcontracts hwf hsetup hc hnk hx' hparse hcmk hspqr hlow'
      (attackerKnows_x25519Key hx'.1) hek_x_gam hek_x_can (hkeys_eq ▸ hcmk) (hkeys_eq ▸ hspqr) hseed_ak
  | none =>
    let ek_x := litOf (gamma interp S g x'.ek)
    have hek_x_can := Symbolic.Swarm.CREF.leaf_isCanonicalKey_litOf (gamma interp S g x'.ek)
      (by rw [hek_g, ekBytes_eq_drop_kg]; exact hc.baseKey_ok.2.2.1)
    let T := runTraceN ks ss
    let keys' := bobHandshakeKeysKg pqskTerm opkTerm? x'
    let keys0 := bobHandshakeKeysKg pqskTerm opkTerm? ⟨ek_x, x'.ct, x'.msg⟩
    have hseed0_ak : (kdfCk (chainKeyAt (createChain keys0.rk msg'.ratchetKey
        (randTerm 10 32)).2 msg'.counter.toNat)).2.AttackerKnows T := by
      let hpeel := fun {s₁ i₁} => rpkKg_peel_bobQ_of_view_none (interp := interp) (S := S) (g := g)
        (pqskTerm := pqskTerm) (opkTerm? := opkTerm?) hwf hnc msg' hreach hv (s₁ := s₁) (i₁ := i₁)
      have hckj_ak := (hpeel ((consumeMessageKey_eq_spine hcmk).1 ▸ hseed_ak)
        (.inl ⟨msg'.counter.toNat - (bobInitChainKg keys' msg').index.toNat, true, rfl⟩)
        (no7_lit interp S g (ByteArray.mk #[1]))).1
      have hcc_ak : (createChain keys'.rk msg'.ratchetKey (randTerm 10 32)).2.AttackerKnows T := by
        generalize msg'.counter.toNat - (bobInitChainKg keys' msg').index.toNat = j at hckj_ak
        induction j with
        | zero => exact hckj_ak
        | succ j ih =>
          rw [chainKeyAt_succ_eq_kdfCk_fst] at hckj_ak
          exact ih (hpeel hckj_ak (.inl ⟨j + 1, false, (chainKeyAt_succ_eq_kdfCk_fst _ j).symm⟩)
            (no7_lit interp S g (ByteArray.mk #[2]))).1
      have hrkd_ak := (hpeel hcc_ak (.inl ⟨0, false, rfl⟩) (no7_wr2 interp S g _)).1
      have hrk_d_pair : keys'.rk.AttackerKnows T ∧
          (dh (normalizeX25519Key msg'.ratchetKey) (randTerm 10 32)).AttackerKnows T := by
        rcases Symbolic.Swarm.CREF.TR.G1.kdfInputValidProv_of_attackerKnows_reachable hreach hrkd_ak with
          ⟨h1, h2⟩ | ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨_, heq, _⟩ | ⟨_, heq, _⟩ | ⟨_, heq⟩
        · exact ⟨h1, h2⟩
        all_goals
          have hsh := congrArg (fun t => (gamma' interp S g t).shape) heq.symm
          first | exact absurd hsh (shape_literal_ne_dh interp S g _ _ _)
                | exact absurd hsh (shape_concat_ne_dh interp S g _ _ _ _)
      have hprk_ak := (hpeel hrk_d_pair.1 (.inr rfl) (no7_x1 interp S g pqxdhLabel)).1
      have hikm'_ak : (pqxdhIkm (agree (dhPk (randTerm 0 32)) (randTerm 10 32))
          (agree x'.ek (randTerm 5 32)) (agree x'.ek (randTerm 10 32))
          (opkTerm?.map (agree x'.ek ·)) (bobKemShareKg pqskTerm x'.ct)).AttackerKnows T := by
        unfold pqxdhIkm agree at hprk_ak ⊢
        rcases Symbolic.Swarm.CREF.TR.G1.kdfInputValidProv_of_attackerKnows_reachable hreach hprk_ak with
          ⟨_, hk'⟩ | ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨heq, _⟩ | ⟨_, heq, _⟩ | ⟨_, heq, _⟩ | ⟨_, heq⟩
        · exact hk'
        all_goals
          have hsh := congrArg (fun t => (gamma' interp S g t).shape) heq.symm
          first
            | exact absurd hsh (Symbolic.Swarm.CREF.TR.G1.Spine.shape_literal_ne_concat interp S g _ _ _)
            | exact absurd (Symbolic.Swarm.CREF.TR.G1.Spine.shape_concat_inj interp S g hsh).1
                (Symbolic.Swarm.CREF.TR.G1.Spine.shape_lit_wr_ne_disc interp S g)
            | exact absurd (Symbolic.Swarm.CREF.TR.G1.Spine.shape_concat_inj interp S g
                (Symbolic.Swarm.CREF.TR.G1.Spine.shape_concat_inj interp S g hsh).2).1
                (shape_literal_ne_dh interp S g _ _ _)
      have sk_ak : ∀ {sk : Bytes}, (agree x'.ek sk).AttackerKnows T → sk.AttackerKnows T := fun h => by
        rcases Symbolic.Swarm.CREF.TR.G1.agree_attackerKnows_inv hreach h with hsk | ⟨s, hs, _⟩
        · exact hsk.2
        · rw [hs] at hv; dsimp only [dhPk] at hv; rw [DY.BytesView.view_pack] at hv; cases hv
      obtain ⟨hdisc_ak, hk1⟩ := ak_split hikm'_ak
      obtain ⟨hdh1_ak, hk2⟩ := ak_split hk1
      obtain ⟨hdh2_ak, hk3⟩ := ak_split hk2
      obtain ⟨hdh3_ak, hR_ak⟩ := ak_split hk3
      have hek_x_key_ak := attackerKnows_x25519Key (knows_litOf (gamma interp S g x'.ek) T)
      have hikm0_ak : (pqxdhIkm (agree (dhPk (randTerm 0 32)) (randTerm 10 32))
          (agree ek_x (randTerm 5 32)) (agree ek_x (randTerm 10 32))
          (opkTerm?.map (agree ek_x ·)) (bobKemShareKg pqskTerm x'.ct)).AttackerKnows T := by
        have h20 := attacker_knows_dh _ _ _ hek_x_key_ak (sk_ak hdh2_ak)
        have h30 := attacker_knows_dh _ _ _ hek_x_key_ak (sk_ak hdh3_ak)
        cases opkTerm? with
        | none => exact ak_concat hdisc_ak (ak_concat hdh1_ak (ak_concat h20 (ak_concat h30 hR_ak)))
        | some o =>
          obtain ⟨hdh4_ak, hss_ak⟩ := ak_split hR_ak
          exact ak_concat hdisc_ak (ak_concat hdh1_ak (ak_concat h20 (ak_concat h30
            (ak_concat (attacker_knows_dh _ _ _ hek_x_key_ak (sk_ak hdh4_ak)) hss_ak))))
      exact ak_hmac (attackerKnows_chainKeyAt_srk msg'.counter.toNat (ak_hkdfBlock2
        (ak_hmac (ak_hkdfBlock1 (ak_hmac (ak_lit _) hikm0_ak) (ak_lit _)) hrk_d_pair.2) (ak_lit _))) (ak_lit _)
    obtain ⟨c0, hcmk0⟩ := consumeMessageKey_index_zero msg'.ratchetKey
      (createChain keys0.rk msg'.ratchetKey (randTerm 10 32)).2 msg'.counter (hcnt_eq ▸ hc.ctr_le) 2
    obtain ⟨st0, salt0, hspqr0, _⟩ := spqrRecv_init_b2a_of_gamma_ne_nil
      interp S g keys0.pqr msg'.pqRatchet (preKeySpqrIndex q) (hpq_g ▸ hc.pqRatchet_ne)
    exact rpkKg_forged_exactRep_of_ek hcontracts hwf hsetup hc hnk hx' hparse hcmk hspqr hlow'
      (knows_litOf _ _) (gamma_litOf interp S g _) hek_x_can hcmk0 hspqr0 hseed0_ak

/-! ### 5B.2 Case B Split (`bsKg_g1a_case_split`) -/

private abbrev TrKeysGammaEq (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (s₁ s₂ seed : Bytes) : Prop :=
  gamma interp S g (trMsgKeys s₁ seed).cipherKey = gamma interp S g (trMsgKeys s₂ seed).cipherKey ∧
  gamma interp S g (trMsgKeys s₁ seed).macKey = gamma interp S g (trMsgKeys s₂ seed).macKey ∧
  gamma interp S g (trMsgKeys s₁ seed).iv = gamma interp S g (trMsgKeys s₂ seed).iv

private def BsG1bHonestSendCaseKg (interp : ExternInterpretation) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ss : List Step) (msg₀ : TRSignalMsg)
    (seed' salt' : Bytes) : Prop :=
  ∃ salt₁ ∈ honestSaltsOfKeygen ks ss, TrKeysGammaEq interp S g salt₁ salt' seed' ∧
    ∃ (pqSalt_s seed_s myIk_s peerIk_s a_s m_s pqMsg_s : Bytes) (ns_s pn_s : UInt32) (t_s : Nat) (st_s : TRState),
      let wire_s := trHonestWireMsg (dhPk a_s) ns_s pn_s
        (DY.SymEnc.symEnc (trMsgKeys pqSalt_s seed_s).cipherKey (trMsgKeys pqSalt_s seed_s).iv m_s) pqMsg_s
      let inp₀ := hmac (trMsgKeys pqSalt_s seed_s).macKey (concat myIk_s (concat peerIk_s wire_s))
      msg₀.mac = trunc8 inp₀ ∧ (trunc8 inp₀).AttackerKnows (runTraceN ks ss) ∧
      pqSalt_s.AttackerKnows (runTraceN ks ss) ∧ (concat wire_s (trunc8 inp₀)).AttackerKnows (runTraceN ks ss) ∧
      a_s = randTerm t_s 32 ∧ st_s ∈ availableStatesKeygen ks (runTraceN ks ss) ∧
      st_s.myIk = myIk_s ∧ st_s.peerIk = peerIk_s ∧ (kdfCk st_s.cks).2 = seed_s ∧
      (gamma' interp S g inp₀).shape = (gamma' interp S g
        (hmac (trMsgKeys salt₁ seed').macKey (concat (serializedIk (dhPk (randTerm 0 32)))
          (concat (serializedIk (dhPk (randTerm 5 32))) msg₀.wire)))).shape

private def BsG1cOwnKeyCaseKg (interp : ExternInterpretation) (ks : KeygenSetup)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ss : List Step) (msg₀ : TRSignalMsg)
    (seed' salt' : Bytes) : Prop :=
  ∃ salt₁ ∈ honestSaltsOfKeygen ks ss, ∃ inp₀ : Bytes, TrKeysGammaEq interp S g salt₁ salt' seed' ∧
    msg₀.mac = trunc8 inp₀ ∧ inp₀.AttackerKnows (runTraceN ks ss) ∧
    (gamma' interp S g inp₀).shape = (gamma' interp S g
      (hmac (trMsgKeys salt₁ seed').macKey (concat (serializedIk (dhPk (randTerm 0 32)))
        (concat (serializedIk (dhPk (randTerm 5 32))) msg₀.wire)))).shape

private theorem bsKg_g1a_case_split {kemKeyGen : HwBytes → HwBytes × HwBytes}
    {p : PreKeyFields} {msg₀ : TRSignalMsg} {st' salt' seed' : Bytes} {c' : RecvChain}
    (hreach : (runTraceN ks ss).Reachable reachability)
    (hM : MatchesEventsAtKeygen interp kemKeyGen ks S g none none (setupTraceN ks) ss evs vis)
    (hx'_msg_ak : x'.msg.AttackerKnows (runTraceN ks ss))
    (hopk : bobOpkKg? ks p = some opkTerm?) (hpq : bobPqskKg? ks p = some pqskTerm)
    (hguard : bobTrialGuardKg ks (runTraceN ks ss) p x' msg₀ opkTerm? = true)
    (hparse₀ : parseTrSignalMsg x'.msg = some msg₀)
    (hcmk' : consumeMessageKey (bobInitChainKg (bobHandshakeKeysKg pqskTerm opkTerm? x') msg₀)
      msg₀.counter = some (seed', c'))
    (hspqr' : DY.Spqr.spqrRecv (DY.Spqr.spqrInit (bobHandshakeKeysKg pqskTerm opkTerm? x').pqr spqrB2A)
      msg₀.pqRatchet (preKeySpqrIndex p) = some (st', salt'))
    (hmac_ne_nil : gamma interp S g msg₀.mac ≠ []) (hns_mac : notSpqrHeaded msg₀.mac)
    (hpt_mac : msg₀.mac ∉ plaintextTermsKg vis)
    (hNotMemo : ¬ MemoCollisionOnKeygen interp ks S g
      (fun u => u.AttackerKnows (runTraceN ks ss)) (runTraceN ks ss) vis
      ([x'.ek, x'.ct, x'.msg] ++ (bobTrialsKeygen ks (runTraceN ks ss) p x' msg₀).flatMap
          (trialTermsKg (honestSaltsOfKeygen ks ss) msg₀)) [])
    (hNotOwn : ¬ MacTagForgeryOrCollisionKg interp S g (fun u => u.AttackerKnows (runTraceN ks ss))
      (honestSaltsOfKeygen ks ss) msg₀ (bobTrialsKeygen ks (runTraceN ks ss) p x' msg₀))
    (hMacBytes : gamma interp S g (computeMac (trMsgKeys salt' seed').macKey
        (serializedIk (dhPk (randTerm 0 32))) (serializedIk (dhPk (randTerm 5 32))) msg₀.wire) =
      gamma interp S g msg₀.mac) :
    seed'.AttackerKnows (runTraceN ks ss) ∨
    BsG1bHonestSendCaseKg interp ks S g ss msg₀ seed' salt' ∨
    BsG1cOwnKeyCaseKg interp ks S g ss msg₀ seed' salt' := by
  by_cases hSeedKnows : seed'.AttackerKnows (runTraceN ks ss)
  · exact Or.inl hSeedKnows
  · obtain ⟨salt₁, hsalt₁, hck₁_eq, hmk₁_eq, hiv₁_eq⟩ :
        ∃ salt₁ ∈ honestSaltsOfKeygen ks ss, TrKeysGammaEq interp S g salt₁ salt' seed' := by
      by_contra hno; push Not at hno
      apply hNotOwn; left
      have hmem_ctx : TrialCtxKg.mk (serializedIk (dhPk (randTerm 0 32)))
          (serializedIk (dhPk (randTerm 5 32)))
          ([(bobHandshakeKeysKg pqskTerm opkTerm? x').rk,
            (bobHandshakeKeysKg pqskTerm opkTerm? x').ck,
            (bobHandshakeKeysKg pqskTerm opkTerm? x').pqr,
            (bobInitChainKg (bobHandshakeKeysKg pqskTerm opkTerm? x') msg₀).chainKey,
            c'.chainKey] ++ skippedSeeds (bobInitChainKg (bobHandshakeKeysKg pqskTerm opkTerm? x') msg₀) msg₀.counter)
          [salt'] (some seed') ∈ bobTrialsKeygen ks (runTraceN ks ss) p x' msg₀ := by
        rw [bobTrialsKeygen_some_some hopk hpq hguard hcmk', hspqr']; simp
      exact ⟨_, hmem_ctx, seed', rfl, salt', by simp, hMacBytes, hSeedKnows, fun salt hs htri =>
        hno salt hs ⟨congrArg Prod.fst htri, congrArg (fun p => p.2.1) htri, congrArg (fun p => p.2.2) htri⟩⟩
    let cmac := computeMac (trMsgKeys salt₁ seed').macKey (serializedIk (dhPk (randTerm 0 32)))
      (serializedIk (dhPk (randTerm 5 32))) msg₀.wire
    have hMacEq : gamma interp S g msg₀.mac = gamma interp S g cmac :=
      hMacBytes.symm.trans (Symbolic.Swarm.CREF.TR.G1.gamma_computeMac_congr_macKey
        interp S g _ _ _ _ _ hmk₁_eq).symm
    have hShMac : (gamma' interp S g msg₀.mac).shape = (gamma' interp S g cmac).shape := by
      by_contra hne_sh
      have hself_mac := Symbolic.Swarm.CREF.TR.G1.self_mem_memo_of_notSpqrHeaded interp S g msg₀.mac
        hmac_ne_nil hns_mac (Symbolic.Swarm.CREF.TR.G1.notOpaqueHeaded_mac_of_parseTrSignalMsg hparse₀)
      have hmac_in_msg : (msg₀.mac, (gamma' interp S g msg₀.mac).shape, gamma interp S g msg₀.mac) ∈
          (gamma' interp S g x'.msg).memo := by
        rw [Symbolic.Swarm.CREF.TR.G1.parseTrSignalMsg_eq_concat hparse₀]
        exact Symbolic.Swarm.CREF.TR.G1.Spine.memo_mem_of_concat_right interp S g _ _ hself_mac
      have hself_cmac := Symbolic.Swarm.CREF.TR.G1.self_mem_memo_of_notSpqrHeaded interp S g cmac
        (hMacEq ▸ hmac_ne_nil) (Symbolic.Swarm.CREF.TR.G1.notSpqrHeaded_computeMac _ _ _ _)
        (Symbolic.Swarm.CREF.TR.G1.notOpaqueHeaded_computeMac _ _ _ _)
      apply hNotMemo
      refine ⟨(msg₀.mac, _, _), List.mem_flatMap.mpr ⟨x'.msg, by simp, hmac_in_msg⟩,
        (cmac, _, _), List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr ⟨cmac,
          List.mem_append_right _ (by
            rw [bobTrialsKeygen_some_some hopk hpq hguard hcmk']
            simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, trialTermsKg,
              List.mem_append, List.mem_flatMap]
            exact Or.inr ⟨salt₁, hsalt₁, by simp [cmac]⟩), hself_cmac⟩)),
        hne_sh, Or.inr (assumedInjectiveKg_trunc8 _),
        (fun hm => by simp [List.append_nil] at hm; exact False.elim (hpt_mac hm)),
        (fun hm => by simp [List.append_nil] at hm; exact False.elim (trunc8_not_mem_plaintextTermsKg hM _ hm)), hMacEq⟩
    let rhsHmac := hmac (trMsgKeys salt₁ seed').macKey
      (concat (serializedIk (dhPk (randTerm 0 32))) (concat (serializedIk (dhPk (randTerm 5 32))) msg₀.wire))
    have hview : Bytes.view? (gamma' interp S g msg₀.mac).shape DY.Trunc.Trunc8.SubF =
        some { input := (gamma' interp S g rhsHmac).shape } := by
      rw [hShMac]; unfold cmac computeMac; rw [Symbolic.Swarm.CREF.TR.RecvDecStep.shape_trunc8_tr]
      exact DY.BytesView.view_pack (SubF := DY.Trunc.Trunc8.SubF) _
    obtain ⟨inp₀, hmac_eq, hshape_eq⟩ :=
      (Symbolic.Swarm.CREF.TR.RecvDecStep.view?_trunc8_shape_eq_some_iff interp S g msg₀.mac _).mp hview
    have hmac_knows : (trunc8 inp₀).AttackerKnows (runTraceN ks ss) :=
      hmac_eq ▸ Symbolic.Swarm.CREF.TR.G1.attackerKnows_mac_of_parseTrSignalMsg hx'_msg_ak hparse₀
    rcases macKdfSafe_kg_trunc8_inv_strong ks ss inp₀ hreach hmac_knows with
      hinp_knows | ⟨pqSalt_s, seed_s, myIk_s, peerIk_s, a_s, ns_s, pn_s, m_s, pqMsg_s, t_s, st_s,
        rfl, hpqSalt_ak, hmsg_s_ak, ha_eq, hst_s, hmyIk, hpeerIk, hseed_s⟩
    · exact Or.inr (Or.inr ⟨salt₁, hsalt₁, inp₀, ⟨hck₁_eq, hmk₁_eq, hiv₁_eq⟩, hmac_eq, hinp_knows, hshape_eq⟩)
    · exact Or.inr (Or.inl ⟨salt₁, hsalt₁, ⟨hck₁_eq, hmk₁_eq, hiv₁_eq⟩,
        pqSalt_s, seed_s, myIk_s, peerIk_s, a_s, m_s, pqMsg_s, ns_s, pn_s, t_s, st_s,
        hmac_eq, hmac_knows, hpqSalt_ak, hmsg_s_ak, ha_eq, hst_s, hmyIk, hpeerIk, hseed_s, hshape_eq⟩)

/-! ### 5B.3 Subcase B1: Honest-Send MAC Branch (`rpkKg_bsG1bHonestSendCase`) -/

private theorem rpkKg_bsG1bHonestSendCase (hcontracts : ExternContractsHoldKeygen interp)
    (hwf : KeygenSetupWF ks) (hreach : (runTraceN ks ss).Reachable reachability)
    (hnc : NoCorruptKg ss)
    (halice_len32 : ∀ t, AliceSlot (runTraceN ks ss) t →
      (gamma interp S g (randTerm (t + 1) 32)).length = 32)
    (hc : RecvAcceptContractKg interp ks S stB b pt q kpkId pqskTerm kseed ct_wire opkTerm? opkSec?)
    {msg' : TRSignalMsg} {c' : RecvChain} {stSpqr' salt' seed' : Bytes}
    (hx' : x' ∈ preKeyRepresentationsOnKeygen interp ks S g (runTraceN ks ss) b)
    (hparse : parseTrSignalMsg x'.msg = some msg')
    (hcmk : consumeMessageKey (bobInitChainKg (bobHandshakeKeysKg pqskTerm opkTerm? x') msg')
      msg'.counter = some (seed', c'))
    (hspqr : DY.Spqr.spqrRecv (DY.Spqr.spqrInit (bobHandshakeKeysKg pqskTerm opkTerm? x').pqr spqrB2A)
      msg'.pqRatchet (preKeySpqrIndex q) = some (stSpqr', salt'))
    (hlow' : DY.Libsignal.TripleRatchet.x25519LowOrder msg'.ratchetKey = false)
    (hdec_wire : interp aesCbcDecryptSymbol [gamma interp S g msg'.ciphertext,
       gamma interp S g (trMsgKeys salt' seed').cipherKey,
       (gamma interp S g (trMsgKeys salt' seed').iv).take 16] = some pt)
    (hCase : BsG1bHonestSendCaseKg interp ks S g ss msg' seed' salt') :
    ExactRepKg interp ks S g ss b pt q pqskTerm opkTerm? x' := by
  let keys' := bobHandshakeKeysKg pqskTerm opkTerm? x'
  obtain ⟨salt₁, _, ⟨hck_eq, _, hiv_eq⟩, pqSalt_s, seed_s, myIk_s, peerIk_s, a_s, m_s,
    pqMsg_s, ns_s, pn_s, t_s, st_s, hmac_eq, _, hpq_ak, ht'_ak, ha_eq, hst_s, hmyIk_s,
    hpeerIk_s, hseed_s, hsh_inp⟩ := hCase
  obtain ⟨hpq_sh, hseed_sh, hmyIk_sh, hpeerIk_sh, hwire_sh⟩ :=
    Symbolic.Swarm.CREF.TR.G1.shape_inp_honest_inj interp S g hsh_inp
  have ⟨hek_ak, hct_ak, _, hmatch, p₀, hp₀, hfaith⟩ := hx'
  obtain ⟨hek_g, _, ⟨msg₁_f, hparse₁_f, _, _, _, _, _, hpq_g, _, _⟩⟩ :=
    rpkKg_rep_ek_ct_gamma hc.parse_eq hc.ct_q hx'
  rw [hparse] at hparse₁_f; cases Option.some.inj hparse₁_f
  have hseed_eq : seed_s = seed' := by
    have hu := (Symbolic.Swarm.CREF.TR.G1.Spine.spineRk_consumeMessageKey
      (spineRk_bobChainKg_ckOut (T := runTraceN ks ss) (pqskTerm := pqskTerm)
        (opkTerm? := opkTerm?) (x := x') (msg₀ := msg') 0 false) hcmk).1
    have hv : SpineRk (LoggedOrBobIkmRkKg (runTraceN ks ss) pqskTerm opkTerm? x') true seed_s :=
      hseed_s ▸ spineRk_mono (fun _ _ h => Or.inl h) (.ckStep2 (spStateRk_runTraceN hnc hst_s).cks)
    exact oppParity_of_spineRk_bobKg hwf hnc (opkValidKg_of_contract hc)
      hreach hct_ak halice_len32 hv hu hseed_sh rfl
  have hIk := Symbolic.Swarm.CREF.TR.G1.Ik.shapeId_of_traceIkOk_stored
    (traceIkOk_runTraceN ks ss hnc) (trStateStoredAt_of_mem_availableStatesKeygen hst_s).choose_spec.choose_spec
  let mkIkEq := fun {u} (k : Nat) (hu : Symbolic.Swarm.CREF.TR.G1.TermShapeId u)
      (hsh : (gamma' interp S g u).shape = (gamma' interp S g (serializedIk (dhPk (randTerm k 32)))).shape) =>
    Symbolic.Swarm.CREF.TR.G1.eq_of_shape_eq_of_shapeId hu
      (Symbolic.Swarm.CREF.TR.G1.Ik.shapeId_serializedIk
        (Symbolic.Swarm.CREF.TR.G1.termShapeId_dhPk (Symbolic.Swarm.CREF.TR.G1.termShapeId_randTerm32 k))) hsh
  have hmyIk_eq := mkIkEq 0 (hmyIk_s ▸ hIk.1) hmyIk_sh
  have hpeerIk_eq := mkIkEq 5 (hpeerIk_s ▸ hIk.2) hpeerIk_sh
  obtain ⟨t_e, hek_key⟩ : ∃ t, normalizeX25519Key x'.ek = dhPk (randTerm t 32) := by
    have hck_eq := (kdfExtract_injective ((hseed_s.trans hseed_eq).trans (consumeMessageKey_eq_spine hcmk).1)).1
    have hsp1 := spineRk_of_chainKeyAt interp S g _ (hck_eq ▸ (spStateRk_runTraceN hnc hst_s).cks)
    obtain ⟨hrk, _⟩ := Symbolic.Swarm.CREF.TR.G1.Spine.spineRk_kdfRk_snd_inv interp S g
      (show SpineRk (LoggedIkmRk (runTraceN ks ss)) true
        (kdfRk keys'.rk (dh (normalizeX25519Key msg'.ratchetKey) (randTerm 10 32))).2 from hsp1)
    exact ek_eq_dhPk_of_spineRk_keys_rk interp S g hwf hnc hrk
  have hek_gamma := Symbolic.Swarm.CREF.leaf_gamma_x25519Key_eq interp S g hcontracts.1 hcontracts.2.1
    hcontracts.2.2 x'.ek (randTerm t_e 32) hek_key
    (by rw [hek_g, ekBytes_eq_drop_kg]; exact hc.baseKey_ok.2.1)
    (by rw [hek_g, ekBytes_eq_drop_kg]; exact hc.baseKey_ok.2.2.2)
  let ct_s := DY.SymEnc.symEnc (trMsgKeys pqSalt_s seed_s).cipherKey (trMsgKeys pqSalt_s seed_s).iv m_s
  let wire_s := trHonestWireMsg (dhPk a_s) ns_s pn_s ct_s pqMsg_s
  let t' := concat wire_s msg'.mac
  let msg₁ : TRSignalMsg :=
    { wire := wire_s, mac := msg'.mac, version := messageVersion,
      ratchetKey := dhPk a_s, counter := ns_s, ciphertext := ct_s, pqRatchet := pqMsg_s }
  obtain ⟨hver_eq, hsh_rk, hctr_eq, hsh_ct, hsh_pq⟩ : messageVersion = msg'.version ∧
      (gamma' interp S g (dhPk a_s)).shape = (gamma' interp S g msg'.ratchetKey).shape ∧
      ns_s = msg'.counter ∧ (gamma' interp S g ct_s).shape = (gamma' interp S g msg'.ciphertext).shape ∧
      (gamma' interp S g pqMsg_s).shape = (gamma' interp S g msg'.pqRatchet).shape := by
    unfold parseTrSignalMsg at hparse
    simp only [Bind.bind, Option.bind_eq_some_iff, Pure.pure, Option.some.injEq] at hparse
    rcases hparse with ⟨⟨w₀, mac₀⟩, _, x₀, hx₀, rfl⟩
    have hpack : w₀ = x₀.pack := DY.TrWire.trWireMsg_of_fields? hx₀
    rw [hpack] at hwire_sh
    obtain ⟨_, hv_eq, hsh_rk, hctr_eq, _, hsh_ct, hsh_pq, _⟩ :=
      Symbolic.Swarm.CREF.TR.G1.trWireMsg_shape_eq_imp_addr_eq interp interp S S g g
        messageVersion (dhPk a_s) ns_s pn_s ct_s pqMsg_s DY.TrWire.canonicalVariation
        x₀.version x₀.senderRatchetKey x₀.counter x₀.previousCounter x₀.ciphertext
        x₀.pqRatchet x₀.encodingVariation hwire_sh
    exact ⟨by dsimp only; rw [← hv_eq]; decide, hsh_rk, hctr_eq, hsh_ct, hsh_pq⟩
  have hrk_eq : dhPk a_s = msg'.ratchetKey := by
    rw [ha_eq] at hsh_rk ⊢
    exact Symbolic.Swarm.CREF.TR.G1.eq_dhPk_randTerm32_of_shape_eq interp S g t_s hsh_rk
  have hct_gamma := gamma_eq_of_shape_eq interp S g ct_s msg'.ciphertext hsh_ct
  have hpq_gamma := gamma_eq_of_shape_eq interp S g pqMsg_s msg'.pqRatchet hsh_pq
  have hwire_gamma := gamma_eq_of_shape_eq interp S g wire_s msg'.wire hwire_sh
  have hparse₁ : parseTrSignalMsg t' = some msg₁ := by
    dsimp only [t', msg₁]; rw [hmac_eq]
    exact Symbolic.Swarm.CREF.TR.G1.parseTrSignalMsg_trHonestWireMsg_computeMac _ _ _ _ _ _ _ _
  have ht'_gamma : gamma interp S g t' = gamma interp S g x'.msg := by
    rw [Symbolic.Swarm.CREF.TR.G1.parseTrSignalMsg_eq_concat hparse]
    dsimp only [t']; rw [gamma_concat, gamma_concat, hwire_gamma]
  obtain ⟨hcan₁, hkeys₁⟩ := isCanonical_and_keys_of_norm_dhPk (pqskTerm := pqskTerm) (opkTerm? := opkTerm?)
    (t' := t') hek_key
  have hcmk₁ : consumeMessageKey (bobInitChainKg keys' msg₁) msg₁.counter = some (seed', c') := by
    have hch : bobInitChainKg keys' msg₁ = bobInitChainKg keys' msg' := by
      unfold bobInitChainKg; dsimp only [msg₁]; rw [hrk_eq]
    rw [hch]; dsimp only [msg₁]; rw [hctr_eq]; exact hcmk
  have hpq_ne_s := Symbolic.Swarm.CREF.TR.spqrEmptyMsg_false_of_gamma_ne_nil interp S g msg₁.pqRatchet
    (by dsimp only [msg₁]; rw [hpq_gamma, hpq_g]; exact hc.pqRatchet_ne)
  obtain ⟨st₁, hspqr₁⟩ : ∃ st₁, DY.Spqr.spqrRecv (DY.Spqr.spqrInit keys'.pqr spqrB2A)
      msg₁.pqRatchet (preKeySpqrIndex q) = some (st₁, salt') := by
    unfold DY.Spqr.spqrRecv at hspqr ⊢; rw [hpq_ne_s]
    split at hspqr; · cases hspqr
    simp only [Bool.false_eq_true, ↓reduceIte, DY.Spqr.spqrInit, DY.BytesView.view_pack] at hspqr ⊢
    rcases hd : DY.Spqr.spqrParamsDir? spqrB2A with _ | dir <;> rw [hd] at hspqr
    · cases hspqr
    · exact ⟨_, by rw [← (Prod.mk.inj (Option.some.inj hspqr)).2]⟩
  refine ⟨⟨normalizeX25519Key x'.ek, x'.ct, t'⟩, msg₁, c', st₁, salt', seed', pqSalt_s, m_s, rfl,
    ⟨attackerKnows_x25519Key hek_ak, hct_ak, by dsimp [t']; rw [hmac_eq]; exact ht'_ak,
      by obtain ⟨p₁, hp₁, hb1, hkyb, hmb⟩ := hmatch
         exact ⟨p₁, hp₁, by rw [hek_gamma]; exact hb1, hkyb, by rw [ht'_gamma]; exact hmb⟩,
      p₀, hp₀, by
        obtain ⟨msg₀, hparse₀, hw₀, hm₀, hspqr₀, hct₀, hrk₀, hpq₀, hcnt₀, hv₀'⟩ := hfaith
        rw [hparse] at hparse₀; cases hparse₀
        exact ⟨msg₁, hparse₁, hwire_gamma.trans hw₀, hm₀, hspqr₀, hct_gamma.trans hct₀,
          by dsimp [msg₁]; rw [hrk_eq]; exact hrk₀, hpq_gamma.trans hpq₀,
          by dsimp [msg₁]; rw [hctr_eq]; exact hcnt₀, by dsimp [msg₁]; rw [hver_eq]; exact hv₀'⟩⟩,
    hcan₁, hparse₁, by dsimp [msg₁]; rw [hrk_eq]; exact hlow', hkeys₁.symm ▸ hcmk₁, hkeys₁.symm ▸ hspqr₁,
    hpq_ak, by dsimp [msg₁]; rw [hmac_eq, ← hseed_eq, ← hmyIk_eq, ← hpeerIk_eq]; rfl,
    by dsimp [msg₁, ct_s]; rw [← hseed_eq]; exact DY.SymEnc.symDec_symEnc _ _ _, ?_⟩
  rw [← hck_eq, ← hiv_eq] at hdec_wire
  exact Symbolic.Swarm.CREF.TR.G1.gamma_m_eq_ptext_of_decOk interp hcontracts.1 S g
    (gamma_eq_of_shape_eq interp S g pqSalt_s salt₁ hpq_sh) (by rw [hseed_eq]) hct_gamma hdec_wire

/-! ### 5B.4 Subcase B2: Own-Key MAC Branch Exclusion (`rpkKg_not_bsG1cOwnKeyCase`) -/

private theorem peel_stepAK_bobKg (hwf : KeygenSetupWF ks)
    (hreach : (runTraceN ks ss).Reachable reachability) (hnc : NoCorruptKg ss)
    (hopk_valid : OpkValidKg ks opkTerm?) (msg' : TRSignalMsg)
    (hct_ak : x'.ct.AttackerKnows (runTraceN ks ss))
    (halice_slot : ∀ t, AliceSlot (runTraceN ks ss) t →
      (gamma interp S g (randTerm (t + 1) 32)).length = 32)
    {s₁ i₁ u : Bytes} (hQv : BobQKg (bobHandshakeKeysKg pqskTerm opkTerm? x') msg' (kdfExtract s₁ i₁))
    (h7 : ∀ b1, (gamma' interp S g (concat b1 (concat pqxdhLabel (litByte 3)))).shape ≠
      (gamma' interp S g i₁).shape)
    (hu : u.AttackerKnows (runTraceN ks ss))
    (hsh : (gamma' interp S g u).shape = (gamma' interp S g (kdfExtract s₁ i₁)).shape) :
    (kdfExtract s₁ i₁).AttackerKnows (runTraceN ks ss) ∨
    ∃ s' i', u = kdfExtract s' i' ∧
      (gamma' interp S g s').shape = (gamma' interp S g s₁).shape ∧
      (gamma' interp S g i').shape = (gamma' interp S g i₁).shape ∧
      s'.AttackerKnows (runTraceN ks ss) ∧ i'.AttackerKnows (runTraceN ks ss) := by
  obtain ⟨s', i', hu_eq, hs, hi, hprov⟩ := peel_outer interp S g hreach hu hsh
  rcases hprov with hH | ⟨b1, rfl⟩ | ⟨hs', hi'⟩
  · rcases bobQ_sep_of_honestKdf hreach hnc msg' (P := Eq)
      (fun hsp hsh' => oppParity_of_spineRk_bobKg hwf hnc hopk_valid hreach hct_ak
        halice_slot (spineRk_mono (fun _ _ h => Or.inl h) hsp)
        (spineRk_bobChainKg_ckOut (T := runTraceN ks ss) (pqskTerm := pqskTerm)
          (opkTerm? := opkTerm?) (x := x') (msg₀ := msg') _ _) hsh' rfl)
      hH hQv hsh with h | ⟨s'', i'', hu'', hs'', hi''⟩
    · exact .inl (h ▸ hu)
    · obtain ⟨h1, h2⟩ := kdfExtract_injective (hu_eq.symm.trans hu'')
      exact .inr ⟨s', i', hu_eq, hs, hi, h1 ▸ hs'', h2 ▸ hi''⟩
  · exact absurd hi (h7 b1)
  · exact .inr ⟨s', i', hu_eq, hs, hi, hs', hi'⟩

private theorem rpkKg_not_bsG1cOwnKeyCase (hwf : KeygenSetupWF ks)
    (hreach : (runTraceN ks ss).Reachable reachability) (hnc : NoCorruptKg ss)
    (halice_len32 : AliceKemLen32 interp S g (runTraceN ks ss))
    {kid : BitVec 32} (hpq : bobPqskTerm? ks kid = some pqskTerm)
    (hopk_valid : OpkValidKg ks opkTerm?) {msg' : TRSignalMsg} {seed' salt' : Bytes} {c' : RecvChain}
    (hek_ak : x'.ek.AttackerKnows (runTraceN ks ss)) (hct_ak : x'.ct.AttackerKnows (runTraceN ks ss))
    (hmsg_ak : x'.msg.AttackerKnows (runTraceN ks ss)) (hparse : parseTrSignalMsg x'.msg = some msg')
    (hcmk : consumeMessageKey (bobInitChainKg (bobHandshakeKeysKg pqskTerm opkTerm? x') msg')
      msg'.counter = some (seed', c'))
    (hseed_ak : ¬ seed'.AttackerKnows (runTraceN ks ss))
    (hCase : BsG1cOwnKeyCaseKg interp ks S g ss msg' seed' salt') : False := by
  let T := runTraceN ks ss
  let keys' := bobHandshakeKeysKg pqskTerm opkTerm? x'
  have hrk_ak := (attackerKnows_ratchetKey_and_wire_of_parseTrSignalMsg hmsg_ak hparse).1
  obtain ⟨_, _, inp₀, _, _, hinp_ak, hsh⟩ := hCase
  obtain ⟨ck₁, hseed'_kdf, _⟩ := Symbolic.Swarm.CREF.MacInv.consumeMessageKey_eq_some_kdfExtract _ _ _ _ hcmk
  obtain ⟨_, seed₀, _, hseed₀_ak, _, hseed₀_sh, _⟩ :=
    hmac_wire_attackerKnows_inv_memo_of_kdf hreach hparse ⟨ck₁, hseed'_kdf⟩ hinp_ak hsh
  have halice_slot := aliceSlotLen32_of_aliceKemLen32 halice_len32
  let j₀ := msg'.counter.toNat - (bobInitChainKg keys' msg').index.toNat
  have hseed_eq := (consumeMessageKey_eq_spine hcmk).1
  let hpeel := fun {s₁ i₁ u} => peel_stepAK_bobKg (interp := interp) (S := S) (g := g)
    (pqskTerm := pqskTerm) hwf hreach hnc hopk_valid msg' hct_ak halice_slot (s₁ := s₁) (i₁ := i₁) (u := u)
  rcases hpeel (.inl ⟨j₀, true, rfl⟩) (no7_lit interp S g _) hseed₀_ak (hseed_eq ▸ hseed₀_sh) with
      h | ⟨s₁, _, _, hs₁_sh, -, hs₁_ak, -⟩
  · exact hseed_ak (hseed_eq ▸ h)
  have hchain : ∀ (j : Nat) (s : Bytes), s.AttackerKnows T →
      (gamma' interp S g s).shape =
        (gamma' interp S g (chainKeyAt (createChain keys'.rk msg'.ratchetKey (randTerm 10 32)).2 j)).shape →
      (chainKeyAt (createChain keys'.rk msg'.ratchetKey (randTerm 10 32)).2 j).AttackerKnows T ∨
      ∃ u₀ : Bytes, u₀.AttackerKnows T ∧ (gamma' interp S g u₀).shape =
        (gamma' interp S g (createChain keys'.rk msg'.ratchetKey (randTerm 10 32)).2).shape := by
    intro j
    induction j with
    | zero => exact fun s hs_ak hs_sh => .inr ⟨s, hs_ak, hs_sh⟩
    | succ j ih =>
      intro s hs_ak hs_sh
      rw [chainKeyAt_succ_eq_kdfCk_fst] at hs_sh ⊢
      rcases hpeel (.inl ⟨j + 1, false, (chainKeyAt_succ_eq_kdfCk_fst _ j).symm⟩)
          (no7_lit interp S g _) hs_ak hs_sh with h | ⟨s', _, _, hs, -, hs', -⟩
      · exact .inl h
      · exact (ih s' hs' hs).imp (fun h => ak_hmac h (ak_lit _)) id
  rcases hchain j₀ s₁ hs₁_ak hs₁_sh with hck_ak | ⟨u₀, hu₀_ak, hu₀_sh⟩
  · exact hseed_ak (hseed_eq ▸ ak_hmac hck_ak (ak_lit _))
  rcases hpeel (.inl ⟨0, false, rfl⟩) (no7_wr2 interp S g _) hu₀_ak hu₀_sh with
      hcc_ak | ⟨s₂, _, _, hs₂_sh, -, hs₂_ak, -⟩
  · exact hseed_ak (hseed_eq ▸ ak_hmac (attackerKnows_chainKeyAt_srk j₀ hcc_ak) (ak_lit _))
  obtain ⟨rk', _, _, hrk'_sh, hrk'_ak, hd_ak⟩ := Symbolic.Swarm.CREF.TR.G1.Spine.peel_rk interp S g hreach
    ⟨normalizeX25519Key msg'.ratchetKey, 10, rfl, attackerKnows_x25519Key hrk_ak⟩ hs₂_ak hs₂_sh
  let ikm := pqxdhIkm (agree (dhPk (randTerm 0 32)) (randTerm 10 32))
    (agree x'.ek (randTerm 5 32)) (agree x'.ek (randTerm 10 32))
    (opkTerm?.map (agree x'.ek ·)) (bobKemShareKg pqskTerm x'.ct)
  have hrk_eq : keys'.rk = kdfExtract (hmac zeroSalt ikm) (concat pqxdhLabel (litByte 1)) := rfl
  have finish : keys'.rk.AttackerKnows T → False := fun hrk =>
    hseed_ak (hseed_eq ▸ ak_hmac (attackerKnows_chainKeyAt_srk j₀
      (ak_hkdfBlock2 (ak_hmac hrk hd_ak) (ak_lit _))) (ak_lit _))
  rcases hpeel (.inr hrk_eq.symm) (no7_x1 interp S g _) hrk'_ak hrk'_sh with
      hrk_ak' | ⟨s₃, _, _, hs₃_sh, -, hs₃_ak, -⟩
  · exact finish (hrk_eq ▸ hrk_ak')
  obtain ⟨⟨t_pq, hpq_eq⟩, hpqpk_ak⟩ : (∃ t, pqskTerm = randTerm t 64) ∧ (kemPk pqskTerm).AttackerKnows T := by
    have L := setupTraceN_full_layout ks hwf
    rcases bobPqskTerm?_eq_some_iff.mp hpq with ⟨_, rfl⟩ | ⟨hge, hle, rfl⟩
    · exact ⟨⟨16, rfl⟩, attackerKnows_of_at?_network (at?_some_of_le (runSteps_le ss _) L.net_lrB)⟩
    · exact ⟨⟨26 + 10 * (kid.toNat - 2), rfl⟩, attackerKnows_of_at?_network
        (at?_some_of_le (runSteps_le ss _) (L.bob_pairs (kid.toNat - 2) (by omega)).2.2.2.2.2.2.1)⟩
  have hholes : Symbolic.Swarm.CREF.TR.G1.Spine.IkmHolesKemK interp S g T ikm := by
    refine ⟨_, _, _, opkTerm?.map (agree x'.ek ·), bobKemShareKg pqskTerm x'.ct, rfl,
      ⟨normalizeX25519Key (dhPk (randTerm 0 32)), 10, rfl, attackerKnows_x25519Key
        (attackerKnows_of_at?_network (at?_some_of_le (runSteps_le ss _) (setupTraceN_full_layout ks hwf).net_ikA))⟩,
      ⟨normalizeX25519Key x'.ek, 5, rfl, attackerKnows_x25519Key hek_ak⟩,
      ⟨normalizeX25519Key x'.ek, 10, rfl, attackerKnows_x25519Key hek_ak⟩, fun d hd => ?_,
      Symbolic.Swarm.CREF.TR.G1.Spine.kemKnownFromTwin_bobKemShare interp S g hreach
        halice_len32 hpq_eq hct_ak hpqpk_ak⟩
    rcases hopk_valid with rfl | ⟨oidx, _, rfl⟩
    · cases hd
    · injection hd with hd; subst hd
      exact ⟨normalizeX25519Key x'.ek, 22 + 10 * oidx, rfl, attackerKnows_x25519Key hek_ak⟩
  exact finish (hrk_eq ▸ ak_hkdfBlock1 (ak_hmac (ak_lit _)
    (Symbolic.Swarm.CREF.TR.G1.Spine.peel_ikm interp S g hreach hholes hs₃_ak hs₃_sh)) (ak_lit _))

/-! ### 5B.5 Assembly (`rpkKg_exactRep_of_not_bobStartCollision`) -/

private theorem bobOpkTerm?_of_lt {ks : KeygenSetup} (hwf : KeygenSetupWF ks) {oidx : Nat}
    (hoidx : oidx < ks.nB) :
    bobOpkTerm? ks (BitVec.ofNat 32 (oidx + 1)) = some (randTerm (22 + 10 * oidx) 32) := by
  have hnat := bv32_toNat_ofNat_small (k := oidx + 1) (by have := hwf.2.2.2.1; omega)
  exact bobOpkTerm?_eq_some_iff.mpr ⟨by omega, by omega, by simp [hnat]⟩

private theorem version_eq_messageVersion_kg {v : UInt8} {bv : BitVec 8}
    (h1 : v.toNat = bv.toNat) (h2 : bv = BitVec.ofNat 8 messageVersion.toNat) : v = messageVersion :=
  UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq (show v.toNat = messageVersion.toNat by rw [h1, h2]; decide))

private theorem rpkKg_exactRep_of_not_bobStartCollision (hcontracts : ExternContractsHoldKeygen interp)
    (hwf : KeygenSetupWF ks)
    (hstepInv : BobRecvStepInvN interp ks kb (realOpaqueSem interp) stB accepted evs₁)
    (hc : RecvAcceptContractKg interp ks (realOpaqueSem interp) stB b pt q
      kpkId pqskTerm kseed ct_wire opkTerm? opkSec?)
    (hex' : ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g' ss' vis' evs₁)
    (hnrc' : ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g' ss' evs₁)
    (hx' : x' ∈ preKeyRepresentationsOnKeygen interp ks (realOpaqueSem interp) g' (runTraceN ks ss') b)
    (hnbsc : ¬ BobSessionStartCollidesOrImplicitRejectsOnKeygen interp kyber1024KeyPair ks
      (realOpaqueSem interp) g' (runTraceN ks ss') vis' (honestSaltsOfKeygen ks ss') q x') :
    ExactRepKg interp ks (realOpaqueSem interp) g' ss' b pt q pqskTerm opkTerm? x' := by
  have hreach := runSteps_reachable ss' hex'.2.2.2.1.2.1 hex'.2.2.2.1.2.2.1
  have hnc := noCorruptReg_of_matchesEventsAtKeygen hex'.2.2.2.2
  have ⟨hek'_ak, hct'_ak, hmsg'_ak, _, _, _, _⟩ := hx'
  obtain ⟨hek_g, _, ⟨msg', hparse, _, hm_g, hspqr_f, _, hrk_g, _, _, hver_eq⟩⟩ :=
    rpkKg_rep_ek_ct_gamma hc.parse_eq hc.ct_q hx'
  have hnk : ¬ KyberMismatchOnKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g' q x' :=
    fun h => hnbsc (Or.inl h)
  have hnbsc_m : ¬ (MemoCollisionOnKeygen interp ks (realOpaqueSem interp) g'
        (fun u => u.AttackerKnows (runTraceN ks ss')) (runTraceN ks ss') vis'
        ([x'.ek, x'.ct, x'.msg] ++ (bobTrialsKeygen ks (runTraceN ks ss') q x' msg').flatMap
            (trialTermsKg (honestSaltsOfKeygen ks ss') msg')) [] ∨
      MacTagForgeryOrCollisionKg interp (realOpaqueSem interp) g'
        (fun u => u.AttackerKnows (runTraceN ks ss'))
        (honestSaltsOfKeygen ks ss') msg' (bobTrialsKeygen ks (runTraceN ks ss') q x' msg')) :=
    fun h => hnbsc (Or.inr (by rw [hparse]; exact h))
  have hopk_q : bobOpkKg? ks q = some opkTerm? := by
    unfold bobOpkKg?
    rcases hc.opk_cases with ⟨hp0, ht0, _⟩ | ⟨oidx, hoidx, hp1, ht1, _, _⟩
    · rw [hp0, ht0]
    · rw [hp1, ht1]; dsimp only; rw [bobOpkTerm?_of_lt hwf hoidx]; rfl
  have hpq_q : bobPqskKg? ks q = some pqskTerm := by unfold bobPqskKg?; rw [hc.kpk_q]; exact hc.pqsk_eq
  have hlow' := x25519LowOrder_false_of_gamma_notLow interp hcontracts.1
    (realOpaqueSem interp) g' (by rw [hrk_g]; exact hc.rk_not_low)
  have hguard : bobTrialGuardKg ks (runTraceN ks ss') q x' msg' opkTerm? = true := by
    have hek_low := x25519LowOrder_false_of_gamma_notLow interp hcontracts.1
      (realOpaqueSem interp) g' (by rw [hek_g, ekBytes_eq_drop_kg]; exact hc.baseKey_ok.2.2.1)
    have hmsg_ver := version_eq_messageVersion_kg hver_eq hc.inner_ver
    have hopk_unused : opkTerm?.all (fun s => !opkUsedB (runTraceN ks ss') ks.bob (dhPk s)) = true := by
      rcases hc.opk_cases with ⟨_, ht0, _⟩ | ⟨oidx, hoidx, _, ht1, _, hget⟩
      · rw [ht0]; rfl
      · rw [ht1]; simp only [Option.all, Bool.not_eq_true']
        exact hstepInv.opk_unused_of_present g' ss' vis' hex' hnrc' oidx hoidx ⟨_, hget⟩
    unfold bobTrialGuardKg
    simp only [hc.baseKey_ok.2.1, decide_true, hc.baseKey_ok.2.2.1, hek_low, hmsg_ver,
      hc.rk_not_low, hlow', hopk_unused, Bool.not_false, Bool.and_self]
  obtain ⟨c', stSpqr', salt', seed', hcmk', hspqr', _, _, _, hmac_T_gamma, hdec_wire⟩ :=
    rpkKg_bobSaltSeed_gamma hcontracts hwf hex'.2.1 hc hnk hx' hparse
  have hmac_ne_nil : gamma interp (realOpaqueSem interp) g' msg'.mac ≠ [] := fun hnil => by
    have hlen : (gamma interp (realOpaqueSem interp) g' msg'.mac).length = 8 := by
      rw [hm_g, List.length_drop]
      have := (signalMessage_tryFrom_ok_serialized_and_len hc.tryFrom_ok).2; omega
    rw [hnil] at hlen; cases hlen
  have hns_mac : notSpqrHeaded msg'.mac := by
    unfold spqrHeadedKg at hspqr_f
    simp only [Bool.or_eq_false_iff, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at hspqr_f
    unfold notSpqrHeaded; simp [hspqr_f]
  have hpt_mac : msg'.mac ∉ plaintextTermsKg vis' := fun hmem => by
    obtain ⟨v, hv_filt, hv_t⟩ := List.mem_flatMap.mp hmem
    obtain ⟨hv1, hv2⟩ := List.mem_filter.mp hv_filt
    obtain ⟨idx, hterms⟩ := ptEntry_mem_vis_is_randTerm32 hex'.2.2.2.2 v hv1 (by simpa using hv2)
    rw [hterms, List.mem_singleton] at hv_t
    have hle8 := (Symbolic.Swarm.CREF.TR.G1.parseTrSignalMsg_eq_some_concat_and_mac_length_le_8_tr32 hparse).2
    rw [hv_t, Symbolic.Swarm.CREF.TR.G1.length_randTerm32_tr32] at hle8; omega
  have halice_len32 := aliceKemLen32_of_matchesEventsKeygen hex'.2.2.1 hex'.2.2.2.2
  rcases bsKg_g1a_case_split hreach hex'.2.2.2.2 hmsg'_ak hopk_q hpq_q hguard hparse hcmk' hspqr'
      hmac_ne_nil hns_mac hpt_mac (fun h => hnbsc_m (Or.inl h)) (fun h => hnbsc_m (Or.inr h))
      hmac_T_gamma with hseed_ak | hG1b | hG1c
  · exact rpkKg_seed_ak_exactRep hcontracts hwf hreach hnc hex'.2.1 hc hnk hx' hparse hcmk' hspqr' hlow' hseed_ak
  · exact rpkKg_bsG1bHonestSendCase hcontracts hwf hreach hnc
      (aliceSlotLen32_of_aliceKemLen32 halice_len32) hc hx' hparse hcmk' hspqr' hlow' hdec_wire hG1b
  · by_cases hseed_ak : seed'.AttackerKnows (runTraceN ks ss')
    · exact rpkKg_seed_ak_exactRep hcontracts hwf hreach hnc hex'.2.1 hc hnk hx' hparse hcmk' hspqr' hlow' hseed_ak
    · exact False.elim (rpkKg_not_bsG1cOwnKeyCase hwf hreach hnc halice_len32 hc.pqsk_eq
        (opkValidKg_of_contract hc) hek'_ak hct'_ak hmsg'_ak hparse hcmk' hseed_ak hG1c)

/-! ## 6. Step Execution, `CBadSigmaFrame` Transfer, and `rpkKg_bobStart_step_explains` -/

private theorem rpkKg_bobStart_step_explains (hwf : KeygenSetupWF ks)
    {c : CliCallKg} {out : HwBytes} (hbob : c.party = ks.bob) (hcmd : ∃ peer, c.cmd = .recv peer)
    (hcoins : c.coins.length = 32)
    (hnotActive : ∀ p, parsePreKeyWire c.stdin = some p → ¬ ActiveBobBaseKeyMatchesKg (activeBobBaseKeyKg ks evs₁) p)
    (hstepInv : BobRecvStepInvN interp ks kb (realOpaqueSem interp) stB accepted evs₁)
    (hc : RecvAcceptContractKg interp ks (realOpaqueSem interp) stB c.stdin out q
      kpkId pqskTerm kseed ct_wire opkTerm? opkSec?)
    (hex' : ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g' ss' vis' evs₁)
    (hnrc' : ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g' ss' evs₁)
    (hfresh : FreshKyberPreKeyOnKg interp ks (realOpaqueSem interp) g' (runTraceN ks ss') q)
    {msg : TRSignalMsg} {c_out : RecvChain} {spqr_out salt seed pqSalt m : Bytes}
    (hnkm : ¬ KyberMismatchOnKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g' q x)
    (hx_mem : x ∈ preKeyRepresentationsOnKeygen interp ks (realOpaqueSem interp) g' (runTraceN ks ss') c.stdin)
    (hcan : isCanonicalKey x.ek = true) (hparse : parseTrSignalMsg x.msg = some msg)
    (hlow : DY.Libsignal.TripleRatchet.x25519LowOrder msg.ratchetKey = false)
    (hcmk : consumeMessageKey (bobInitChainKg (bobHandshakeKeysKg pqskTerm opkTerm? x) msg) msg.counter =
      some (seed, c_out))
    (hspqr : DY.Spqr.spqrRecv (DY.Spqr.spqrInit (bobHandshakeKeysKg pqskTerm opkTerm? x).pqr spqrB2A)
      msg.pqRatchet (preKeySpqrIndex q) = some (spqr_out, salt))
    (hpq_ak : pqSalt.AttackerKnows (runTraceN ks ss'))
    (hmac : msg.mac = computeMac (trMsgKeys pqSalt seed).macKey
      (serializedIk (dhPk (randTerm 0 32))) (serializedIk (dhPk (randTerm 5 32))) msg.wire)
    (hdec : errToOption (DY.SymEnc.symDec (trMsgKeys pqSalt seed).cipherKey
      (trMsgKeys pqSalt seed).iv msg.ciphertext) = some m)
    (hm_g : gamma interp (realOpaqueSem interp) g' m = out) :
    let ev : RunEvent := runEventOfKg c (some (0, out))
    ∃ g_out ss_out vis_out,
      ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g_out ss_out vis_out (evs₁ ++ [.run ev]) ∧
      ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g_out ss_out (evs₁ ++ [.run ev]) := by
  intro ev
  let S := realOpaqueSem interp
  let tr0 := runTraceN ks ss'
  let tr1 := (Step.network x.ek).next tr0
  let tr2 := (Step.network x.ct).next tr1
  let tr3 := (Step.network x.msg).next tr2
  let tr4 := (Step.network pqSalt).next tr3
  let pre : List Step := [.network x.ek, .network x.ct, .network x.msg, .network pqSalt]
  let kh := bobKeyHandlesOf kpkId q.preKeyId
  let mh : PreKeyMsgHandles := ⟨tr0.length, tr1.length, tr2.length⟩
  let pqIdx : Nat := tr3.length
  let sBob : Step := Step.bobStart ks.bob ks.alice kh 1 mh pqIdx (preKeySpqrIndex q)
  let g_out : Ghost := { g' with σ := Symbolic.Swarm.CREF.TR.FreshSigma.updateFreshAt g'.σ tr4.length 32 c.coins }
  have htr1 : tr1 = tr0.append (NetE x.ek) := Symbolic.Proofs.DyWP.GhostFrame.step_network_next tr0 x.ek
  have htr2 : tr2 = tr1.append (NetE x.ct) := Symbolic.Proofs.DyWP.GhostFrame.step_network_next tr1 x.ct
  have htr3 : tr3 = tr2.append (NetE x.msg) := Symbolic.Proofs.DyWP.GhostFrame.step_network_next tr2 x.msg
  have htr4 : tr4 = tr3.append (NetE pqSalt) := Symbolic.Proofs.DyWP.GhostFrame.step_network_next tr3 pqSalt
  have hle34 : tr3 ≤ tr4 := step_le_next _ _
  have hle24 : tr2 ≤ tr4 := Trace.le_trans _ _ _ (step_le_next _ _) hle34
  have hle14 : tr1 ≤ tr4 := Trace.le_trans _ _ _ (step_le_next _ _) hle24
  have hle04 : tr0 ≤ tr4 := Trace.le_trans _ _ _ (step_le_next _ _) hle14
  have hlen04 : tr0.length ≤ tr4.length := Trace.length_le _ _ hle04
  have hfr : CBadSigmaFrame g' g_out tr4.length := cBadSigmaFrame_updateFreshAt g' (Nat.le_refl _) 32 c.coins
  have hga := cbadG2_gammaAgree_of_sigmaFrame interp S hfr
  have hReach0 := runSteps_reachable ss' hex'.2.2.2.1.2.1 hex'.2.2.2.1.2.2.1
  have ⟨hek_ak0, hct_ak0, hmsg_ak0, hmatch0, p_f, hp_f, hfaith0⟩ := hx_mem
  cases hc.parse_eq.symm.trans hp_f
  have ⟨msg_f, hparse_f, _, _, _, _, _, _, _, hver_f⟩ := hfaith0
  rw [hparse] at hparse_f; cases hparse_f
  have hver := version_eq_messageVersion_kg hver_f hc.inner_ver
  have hwf_pre : StepsWF (pre ++ [sBob]) tr0 :=
    (stepsWF_append_iff pre [sBob] tr0).mpr
      ⟨Symbolic.Proofs.DyWP.GhostFrame.stepsWF_map_network [x.ek, x.ct, x.msg, pqSalt] tr0
          (fun _ hx => by simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl <;> assumption),
       stepIn_preCond_of DY.Libsignal.Composed.bobStart.reachability
         (ks.bob, ks.alice, kh, 1, mh, pqIdx, preKeySpqrIndex q) tr4 trivial, trivial, trivial⟩
  have hReach4 := runSteps_reachable pre hReach0 ((stepsWF_append_iff pre [sBob] tr0).mp hwf_pre).1
  have htr4_lt := traceEntriesLt_of_reachable interp S g' tr4.length hReach4 (Nat.le_refl _)
  have htr0_lt := traceEntriesLt_of_reachable interp S g' tr4.length hReach0 hlen04
  have hle_s4 := Trace.le_trans _ _ _ (runSteps_le ss' _) hle04
  have L := setupTraceN_full_layout ks hwf
  have hik4 := at?_some_of_le hle_s4 L.st_ikB
  have hspk4 := at?_some_of_le hle_s4 L.st_spkB
  have hreg4 := at?_some_of_le hle_s4 L.ev_ikA
  have hpq4 : tr4.at? kh.pqspk = some (StE ks.bob { kind := .pqPrekey, sk := pqskTerm }) := by
    rcases bobPqskTerm?_eq_some_iff.mp hc.pqsk_eq with ⟨rfl, rfl⟩ | ⟨hge, hle_n, rfl⟩
    · exact at?_some_of_le hle_s4 L.st_lrB
    · have hne1 : kpkId ≠ 1#32 := fun h => by subst h; simp at hge
      simp only [kh, bobKeyHandlesOf, hne1, ↓reduceIte]
      exact at?_some_of_le hle_s4 (L.bob_pairs (kpkId.toNat - 2) (by omega)).2.2.2.2.2.1
  have hopk4 : StOpt tr4 ks.bob kh.opk opkTerm? := by
    rcases hc.opk_cases with ⟨hp0, ho0, _⟩ | ⟨oidx, hoidx, hp1, ho1, _, _⟩
    · simp only [kh, bobKeyHandlesOf, hp0, ho0]; trivial
    · have hnat := bv32_toNat_ofNat_small (k := oidx + 1) (by have := hwf.2.2.2.1; omega)
      simp only [kh, bobKeyHandlesOf, hp1, ho1, Option.map_some, hnat, Nat.add_sub_cancel]
      exact at?_some_of_le hle_s4 (L.bob_pairs oidx hoidx).2.1
  have hbobOpk4 := bobOpkPk_eq tr4 ks.bob kh opkTerm? hopk4
  have hek4 : tr4.at? mh.ek = some (NetE x.ek) := at?_some_of_le hle14 (htr1 ▸ at?_append_eq tr0 _ rfl)
  have hct4 : tr4.at? mh.ct = some (NetE x.ct) := at?_some_of_le hle24 (htr2 ▸ at?_append_eq tr1 _ rfl)
  have hmsg4 : tr4.at? mh.msg = some (NetE x.msg) := at?_some_of_le hle34 (htr3 ▸ at?_append_eq tr2 _ rfl)
  have hpqSalt4 : ((tr4.append (RndE 32)).append (NetE salt)).at? pqIdx = some (NetE pqSalt) :=
    at?_some_of_le (le_append_of_le (Trace.append_le tr4 _) _) (htr4 ▸ at?_append_eq tr3 _ rfl)
  have hpq_tr4 : bobDoneLrBaseKeysKg tr4 = bobDoneLrBaseKeysKg tr0 ∧
      bobDonePqPksKg tr4 = bobDonePqPksKg tr0 ∧ ∀ p o, opkUsedB tr4 p o = opkUsedB tr0 p o := by
    have hnp := fun t m => pqEvents_append_nonPQ t (NetE m) rfl
    exact ⟨by simp only [htr4, htr3, htr2, htr1, (hnp _ _).1],
      by simp only [htr4, htr3, htr2, htr1, (hnp _ _).2.1],
      fun p o => by simp only [htr4, htr3, htr2, htr1, (hnp _ _).2.2]⟩
  have hused4 : ∀ o, opkTerm? = some o →
      opkUsedB ((tr4.append (RndE 32)).append (NetE salt)) ks.bob (dhPk o) = false := fun o ho => by
    rw [(pqEvents_append_nonPQ _ (NetE salt) rfl).2.2, (pqEvents_append_nonPQ _ (RndE 32) rfl).2.2, hpq_tr4.2.2]
    rcases hc.opk_cases with ⟨_, hnone, _⟩ | ⟨oidx, hoidx, _, hsome, _, hget⟩
    · rw [hnone] at ho; cases ho
    · rw [hsome] at ho; cases Option.some.inj ho
      exact hstepInv.opk_unused_of_present g' ss' vis' hex' hnrc' oidx hoidx ⟨_, hget⟩
  have hbobRuns := Symbolic.Swarm.CREF.Runs.bobStart
    hik4 hspk4 hpq4 hopk4 hreg4 hek4 hct4 hcan rfl hmsg4 hparse hver hlow hcmk hspqr hpqSalt4 hmac hdec hused4
  have hok_s : sBob.ok tr4 = true :=
    (stepIn_ok DY.Libsignal.Composed.bobStart.reachability
      (ks.bob, ks.alice, kh, 1, mh, pqIdx, preKeySpqrIndex q) tr4).trans (by
      change ((DY.Libsignal.Composed.bobStart _ _ _ _ _ _ _).run tr4).1.isSome = true
      rw [hbobRuns.1]; rfl)
  have hnext_s : sBob.next tr4 = _ :=
    (stepIn_next DY.Libsignal.Composed.bobStart.reachability
      (ks.bob, ks.alice, kh, 1, mh, pqIdx, preKeySpqrIndex q) tr4).trans hbobRuns.2
  have hnext_m : (DY.Libsignal.Composed.Refinement.Move.bobStart ks.bob ks.alice kh 1 mh pqIdx
        (preKeySpqrIndex q) 3).next tr4 =
      bobStartTr tr4 ks.bob ks.alice (Symbolic.Swarm.CREF.bobOut (randTerm 5 32) (randTerm 10 32) pqskTerm opkTerm?
        (dhPk (randTerm 0 32)) x.ek x.ct (bobHandshakeKeysKg pqskTerm opkTerm? x)) msg c_out spqr_out salt seed pqSalt m :=
    (Symbolic.Swarm.CREF.TR.Runs.bind hbobRuns (Symbolic.Swarm.CREF.TR.Runs.pure () _)).2
  let vBob := stepView sBob tr4 (DY.Libsignal.Composed.Refinement.Keygen.runWrappedKg ev)
  have hvBob_eq : vBob =
      [⟨.recv, [x.ek, x.ct, x.msg] ++ (opkTerm?.map dhPk).toList, .preKeyRecv, none⟩,
       ⟨.rng, [randTerm tr4.length 32], .single, none⟩,
       ⟨.accept, [m], .single, some (match opkTerm?.map dhPk with
           | some opkPk => ((tr4.append (RndE 32)).append (NetE salt)).append (EvE (.OPKUsed ks.bob opkPk))
           | none => (tr4.append (RndE 32)).append (NetE salt)).length⟩] := by
    have hsv : vBob = (DY.Libsignal.Composed.Refinement.Move.bobStart ks.bob ks.alice kh 1 mh pqIdx
        (preKeySpqrIndex q) 3).vis tr4 := by
      unfold vBob stepView DY.Libsignal.Composed.Refinement.Move.vis
      simp only [sBob, hok_s, ↓reduceIte, hnext_s, hnext_m, bobHandshakeKeysKg]
      have hlen : (DY.Libsignal.Composed.Refinement.bobVis tr4 (bobStartTr tr4 ks.bob ks.alice
          (Symbolic.Swarm.CREF.bobOut (randTerm 5 32) (randTerm 10 32) pqskTerm opkTerm?
            (dhPk (randTerm 0 32)) x.ek x.ct (bobHandshakeKeysKg pqskTerm opkTerm? x))
          msg c_out spqr_out salt seed pqSalt m) mh
          (DY.Libsignal.Composed.Refinement.bobOpkPk ks.bob kh tr4)).length = 3 := by
        unfold DY.Libsignal.Composed.Refinement.bobVis DY.Libsignal.Composed.Refinement.rngEntry
        rw [Symbolic.Swarm.CREF.CliPure.newRandoms_bobStartTr,
          Symbolic.Swarm.CREF.CliPure.receivedPlaintext_bobStartTr]; rfl
      dsimp only [bobHandshakeKeysKg] at hlen; rw [List.take_of_length_le (Nat.le_of_eq hlen)]
    rw [hsv]
    exact Symbolic.Swarm.CREF.CliPure.vis_bobStart hnext_m hbobOpk4 (rpk_getMessageSentAt_of_at? hek4)
      (rpk_getMessageSentAt_of_at? hct4) (rpk_getMessageSentAt_of_at? hmsg4)
  have hsetup_out : GhostAndSemMatchKeygenSetup interp kyber1024KeyPair ks S g_out :=
    ⟨fun p hp => by
        rw [hfr.1 p.1 (Nat.lt_of_lt_of_le (lt_length_of_mem_setupRandomsAtN hp) (Trace.length_le _ _ hle_s4)) p.2]
        exact hex'.2.1.1 p hp,
      hex'.2.1.2⟩
  have hvis'_lt := visStampsLt_of_matchesEventsAtKeygen hlen04 htr0_lt hex'.2.2.2.1.2.1
    hex'.2.2.2.1.2.2.1 (Trace.le_refl _) hex'.2.2.2.2
  have hgwf_out : GhostWFKeygen ks g_out (vis' ++ vBob) := by
    refine ⟨fun v hv hk k n hn hmem => ?_, fun t => by rw [hfr.2]; exact hex'.2.2.1.2.1 t, fun v hv hk => ?_⟩
    · rcases List.mem_append.mp hv with hv' | hvB
      · rw [hfr.1 k (lt_of_stampsLt_randTerm hn ((hvis'_lt v hv').1 _ hmem)) n]
        exact hex'.2.2.1.1 v hv' hk k n hn hmem
      · rw [hvBob_eq] at hvB; simp only [List.mem_cons, List.not_mem_nil, or_false] at hvB
        rcases hvB with rfl | rfl | rfl <;> try cases hk
        simp only [List.mem_singleton] at hmem; rcases randTerm_inj hmem with ⟨rfl, rfl⟩
        simp [g_out, Symbolic.Swarm.CREF.TR.FreshSigma.updateFreshAt_self, hcoins]
    · rcases List.mem_append.mp hv with hv' | hvB
      · exact ⟨fun hlay ek ct msg pm ht hp => by rw [hfr.2]; exact (hex'.2.2.1.2.2 v hv' hk).1 hlay ek ct msg pm ht hp,
          fun hlay msg pm ht hp => by rw [hfr.2]; exact (hex'.2.2.1.2.2 v hv' hk).2 hlay msg pm ht hp⟩
      · rw [hvBob_eq] at hvB; simp only [List.mem_cons, List.not_mem_nil, or_false] at hvB
        rcases hvB with rfl | rfl | rfl <;> cases hk
  have hpre_inv : ∀ u ∈ pre, u.cls = .invisible := fun u hu => by
    simp only [pre, List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> rfl
  have hmwf_out : ModelRunWFN ks (ss' ++ pre ++ [sBob]) := by
    rw [List.append_assoc]
    exact modelRunWFN_append_noLoad hex'.2.2.2.1 hwf_pre fun u hu =>
      (List.mem_append.mp hu).elim
        (fun h => by have hi := hpre_inv _ h; cases u <;> first | rfl | cases hi)
        (fun h => by rw [List.mem_singleton.mp h]; rfl)
  have hga_f := gammaAgreeLt_of_addr_sigma interp S hfr.2 (fun i hi => funext (hfr.1 i hi))
  have hga_r := gammaAgreeLt_rev_of_addr_sigma interp S hfr.2 (fun i hi => funext (hfr.1 i hi))
  have hme_pre_out := matchesEventsAtKeygen_congr_of_stampsLt hga_f htr0_lt hvis'_lt hex'.2.2.2.2
  obtain ⟨peer, hcmd_eq⟩ := hcmd
  have hev_input : ev.input = c.stdin := by
    simp [ev, runEventOfKg, DY.Libsignal.Composed.Refinement.Keygen.runInputKg, hcmd_eq]
  have hx4_out : x ∈ preKeyRepresentationsOnKeygen interp ks S g_out tr4 c.stdin :=
    (preKeyRepresentationsOnKeygen_congr_of_traceEntriesLt hga htr4_lt).mpr
      ⟨Bytes.AttackerKnows_le _ _ _ hle04 hek_ak0, Bytes.AttackerKnows_le _ _ _ hle04 hct_ak0,
       Bytes.AttackerKnows_le _ _ _ hle04 hmsg_ak0, hmatch0, q, hc.parse_eq, hfaith0⟩
  have hinp_out : BytesMatchEntryKeygen interp kyber1024KeyPair ks S g_out (inputKindKg ev) ev.input
      ⟨.recv, [x.ek, x.ct, x.msg] ++ (opkTerm?.map dhPk).toList, .preKeyRecv, none⟩ := by
    rw [show inputKindKg ev = .recv by simp [inputKindKg, ev, runEventOfKg, hcmd_eq], hev_input]
    refine ⟨rfl, ?_⟩
    rcases hc.opk_cases with ⟨hp0, ho0, _⟩ | ⟨oidx, hoidx, hp1, ho1, _, _⟩
    · simp only [ho0, Option.map_none, Option.toList_none, List.append_nil]
      exact ⟨hx4_out.2.2.2.1, q, hc.parse_eq, hp0⟩
    · have hnat := bv32_toNat_ofNat_small (k := oidx + 1) (by have := hwf.2.2.2.1; omega)
      simp only [ho1, Option.map_some, Option.toList_some, List.cons_append, List.nil_append]
      refine ⟨hx4_out.2.2.2.1, q, BitVec.ofNat 32 (oidx + 1), hc.parse_eq, hp1,
        by rw [hnat]; omega, by rw [hnat]; omega, ?_⟩
      rw [hnat, Nat.add_sub_cancel, gamma_dhPk,
        gamma_randTerm_of_setup hsetup_out (by decide) ((setupTraceN_full_layout ks hwf).bob_pairs oidx hoidx).1,
        ks_fresh_opkB ks hoidx]; rfl
  have hdrs_out : DY.Libsignal.Composed.Refinement.Keygen.DrawsMatchKeygen interp kyber1024KeyPair ks S g_out
      [⟨.rng, [randTerm tr4.length 32], .single, none⟩] ev.coins := by
    refine ⟨[c.coins],
      (fun p hp => by simp only [List.mem_singleton] at hp; intro hnil; rw [← hp, hnil] at hcoins; cases hcoins),
      (by simp [ev, runEventOfKg]), .cons ⟨rfl, ?_⟩ .nil⟩
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
    unfold gamma randTerm; rw [gamma'_pack_random]
    simp [concretizeRandom, node, g_out, Symbolic.Swarm.CREF.TR.FreshSigma.updateFreshAt_self]
  have hm_lt : StampsLt interp S g' tr4.length m :=
    Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_symDec hdec
      (Symbolic.Swarm.CREF.TR.FreshSigma.stampsLt_parseTrSignalMsg
        (Symbolic.Swarm.CREF.TR.FreshSigma.traceEntriesLt_knows htr0_lt hmsg_ak0) hparse).2.2.2.1
  have houts_out : DY.Libsignal.Composed.Refinement.Keygen.OutputsMatchKeygen interp kyber1024KeyPair ks S g_out ev
      [⟨.accept, [m], .single, some (match opkTerm?.map dhPk with
         | some opkPk => ((tr4.append (RndE 32)).append (NetE salt)).append (EvE (.OPKUsed ks.bob opkPk))
         | none => (tr4.append (RndE 32)).append (NetE salt)).length⟩]
      (finalInitIdsKg none evs₁) := by
    simp only [DY.Libsignal.Composed.Refinement.Keygen.OutputsMatchKeygen,
      show ev.cmd = .recv peer from hcmd_eq]
    exact ⟨_, rfl, rfl, by
      simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true]
      exact (cbadG2_gamma_eq hga hm_lt).trans hm_g⟩
  have hfresh4_out : FreshKyberPreKeyOnKg interp ks S g_out tr4 q := by
    unfold FreshKyberPreKeyOnKg at hfresh ⊢
    rcases hkid : q.kyberPreKeyId with _ | kid <;> rw [hkid] at hfresh
    · exact hfresh
    · dsimp only at hfresh ⊢; split_ifs at hfresh ⊢
      · exact fun ek hek => (cbadG2_gamma_eq hga (stampsLt_bobDoneLrBaseKeysKg htr4_lt hek)) ▸ hfresh ek (hpq_tr4.1 ▸ hek)
      · rcases hb : bobPqskTerm? ks kid with _ | pq <;> rw [hb] at hfresh <;> [exact hfresh; exact hpq_tr4.2.1 ▸ hfresh]
  have hpf_out : DY.Libsignal.Composed.Refinement.Keygen.PathFaithfulAtKg
      interp ks S g_out tr4 (activeBobBaseKeyKg ks evs₁) sBob ev.input := by
    intro p hp; rw [hev_input] at hp; cases hc.parse_eq.symm.trans hp
    refine ⟨hnotActive q hc.parse_eq, hfresh4_out,
      fun kid pqTerm hkid hpq => by
        rw [hc.kpk_q] at hkid; cases Option.some.inj hkid
        rw [hc.pqsk_eq] at hpq; cases Option.some.inj hpq; exact getKey_eq_some_of_at?_kg hpq4,
      fun id opkT hid hopk => ?_⟩
    rcases hc.opk_cases with ⟨hp0, _, _⟩ | ⟨oidx, hoidx, hp1, ho1, _, _⟩
    · rw [hp0] at hid; cases hid
    · rw [hp1] at hid; cases Option.some.inj hid
      rw [bobOpkTerm?_of_lt hwf hoidx] at hopk; cases Option.some.inj hopk
      have hnat := bv32_toNat_ofNat_small (k := oidx + 1) (by have := hwf.2.2.2.1; omega)
      exact ⟨24 + 10 * oidx, by simp [kh, bobKeyHandlesOf, hp1, hnat],
        getKey_eq_some_of_at?_kg (by simpa [kh, bobKeyHandlesOf, hp1, ho1, hnat, StOpt] using hopk4)⟩
  have hrm_out : RunMatchesKeygen interp kyber1024KeyPair ks S g_out tr4 sBob ev vBob
      (finalInitIdsKg none evs₁) (activeBobBaseKeyKg ks evs₁) :=
    ⟨rfl, by simp [sBob, Step.party?, ev, runEventOfKg, hbob],
      by simp [DY.Libsignal.Composed.Refinement.Keygen.FitsCmdKg, sBob, ev, runEventOfKg, hcmd_eq],
      rfl, hok_s, ⟨out, rfl⟩, rfl, _, [_], [_], hvBob_eq, hinp_out, hdrs_out, houts_out,
      by show x ∈ preKeyRepresentationsOnKeygen interp ks S g_out tr4 ev.input; rw [hev_input]; exact hx4_out,
      hpf_out⟩
  have hme_out : MatchesEventsAtKeygen interp kyber1024KeyPair ks S g_out none none (setupTraceN ks)
      (ss' ++ pre ++ [sBob]) (evs₁ ++ [.run ev]) (vis' ++ vBob) := by
    simpa [List.append_assoc] using
      Symbolic.Proofs.DyWP.GhostFrame.matchesEventsAtKeygen_snoc_run1 hpre_inv hme_pre_out hrm_out
  have hnrc_out : ¬ ReadCollisionKeygen interp kyber1024KeyPair ks S g_out (ss' ++ pre ++ [sBob]) (evs₁ ++ [.run ev]) := by
    have hnrc_pre := readCollisionKeygen_congr_of_gammaAgree hga_f hga_r hex'.2.2.2.1 hlen04 htr0_lt hnrc'
    refine Symbolic.Proofs.DyWP.GhostFrame.not_readCollisionKeygen_snoc_run1
      hme_pre_out hnrc_pre hpre_inv (by simp [sBob, Step.cls]) fun hcol => ?_
    have htr_app : runTraceN ks (ss' ++ pre) = tr4 := by unfold runTraceN; rw [runSteps_append]; rfl
    rw [htr_app, hev_input] at hcol
    obtain ⟨p₀, ek₀, ct₀, msg₀, hp₀, _, hct₀, _, hkm₀⟩ := hcol
    cases hc.parse_eq.symm.trans hp₀
    cases (rpk_getMessageSentAt_of_at? hct4).symm.trans hct₀
    have hct_lt := cbadG2_stampsLt_getMessageSentAt_of_entries
      (traceEntriesLt_of_reachable interp S g_out tr4.length hReach4 (Nat.le_refl _))
      (rpk_getMessageSentAt_of_at? hct4)
    have hga_sym := cbadG2_gammaAgree_of_sigmaFrame interp S
      ⟨fun ts hts len => (hfr.1 ts hts len).symm, hfr.2.symm⟩
    exact hnkm ((kyberMismatchOnKeygen_congr_ct (x := ⟨ek₀, x.ct, msg₀⟩) (y := x) rfl).mp
      ((kyberMismatchOnKeygen_congr_of_gammaAgree hga_sym hct_lt).mpr hkm₀))
  exact ⟨g_out, ss' ++ pre ++ [sBob], vis' ++ vBob, ⟨hex'.1, hsetup_out, hgwf_out, hmwf_out, hme_out⟩, hnrc_out⟩

end PrivateRecvPrekeyN

/-! ## 7. Top-Level Non-Promote Multi-Key Bob Pre-Key Receive Explanation (`recv_prekey_n_explained`) -/

/-- Single-step explanation for a non-promote Bob pre-key `recv` call dispatching across all
`1 + ks.nB` Kyber pre-keys (`kpkId = 1` last-resort and `kpkId ∈ 2..=ks.nB+1` one-time) and
`ks.nB` OPKs (`1..=ks.nB`). -/
theorem recv_prekey_n_explained {Rel : Inputs → Option Outcome → Prop} (interp : ExternInterpretation)
    (hcontracts : ExternContractsHoldKeygen interp) (hmatch : RealPrimsMatchKg interp)
    (ks : KeygenSetup) (hwf : KeygenSetupWF ks) (kb : KeygenBoot Rel ks) (accepted : List HwBytes)
    (stB : PqParty) (hB : BobKeyStoreInvN interp ks accepted stB)
    (evs₁ : List CliEventKg) (g : Ghost) (ss : List Step) (vis : List VisEntry)
    (hexp : ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs₁)
    (hnrc : ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g ss evs₁)
    (hstepInv : BobRecvStepInvN interp ks kb (realOpaqueSem interp) stB accepted evs₁)
    (c : CliCallKg) (code : Nat) (out : HwBytes) (hbob : c.party = ks.bob)
    (hcmd : ∃ peer, c.cmd = .recv peer) (hcoins : code = 0 → c.coins.length = 32)
    (hnotActive : ∀ p, parsePreKeyWire c.stdin = some p →
      ¬ ActiveBobBaseKeyMatchesKg (activeBobBaseKeyKg ks evs₁) p)
    (hrecvContract : BobPrekeyRecvContract stB c code out) :
    let ev : RunEvent := runEventOfKg c (some (code, out))
    (∃ g' ss' vis', ExplainsKeygen interp kyber1024KeyPair ks kb
        (realOpaqueSem interp) g' ss' vis' (evs₁ ++ [.run ev]) ∧
      ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g' ss' (evs₁ ++ [.run ev])) ∨
    NextEventCollidesKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss vis evs₁ ev := by
  intro ev
  by_cases hcode : code = 0
  · subst hcode
    obtain ⟨body, q, kpkId, pqskTerm, kseed, ct_wire, opkTerm?, opkSec?, hstdin, hc, hfresh_all⟩ :=
      rpkKg_accept_contract hcontracts hmatch hwf hB hstepInv hrecvContract
    have hreps_ne : ∃ x, x ∈ preKeyRepresentationsOnKeygen interp ks (realOpaqueSem interp) g
        (runTraceN ks ss) c.stdin := by
      let S := realOpaqueSem interp
      let rk_term := x25519KeyTerm q.inner.senderRatchetKey.bytes.toList
      let mac_term := litOf (q.message.drop (q.message.length - 8))
      have hrk_gam := gamma_x25519KeyTerm interp S g _ q.inner.senderRatchetKey.bytes.2
      obtain ⟨_, _, _, hwire_take, hdrop_len, _, hforged⟩ :=
        exists_trWire_rep_with_pqTerm_kg hc.tryFrom_ok rk_term (litOf q.inner.ciphertext)
          (litOf q.inner.pqRatchet) (knows_x25519KeyTerm _ _) (knows_litOf _ _) (knows_litOf _ _)
          hrk_gam (gamma_litOf interp S g _)
      obtain ⟨ht_ak, ht_gam, hparse, hver, _, hctr, _, _, _⟩ :=
        hforged mac_term (knows_litOf _ _) (by dsimp [mac_term]; rw [length_litOf]; exact hdrop_len)
          (gamma_litOf interp S g _) (spqrHeadedKg_litOf _)
      have hopk_named : ∃ used, DY.Libsignal.Composed.Refinement.Keygen.OpkNamedKeygen ks c.stdin used := by
        rcases hc.opk_cases with ⟨hp0, _, _⟩ | ⟨oidx, hoidx, hp1, _, _, _⟩
        · exact ⟨false, q, hc.parse_eq, hp0⟩
        · have hnat := bv32_toNat_ofNat_small (k := oidx + 1) (by have := hwf.2.2.2.1; omega)
          exact ⟨true, q, hc.parse_eq, BitVec.ofNat 32 (oidx + 1), hp1, by omega, by omega⟩
      exact ⟨⟨litOf ((q.baseKey.take 33).drop 1), litOf ct_wire, _⟩,
        knows_litOf _ _, knows_litOf _ _, ht_ak,
        ⟨q, hc.parse_eq, by rw [gamma_litOf]; exact hc.baseKey_ec, by rw [gamma_litOf]; exact hc.ct_q,
          ht_gam.symm, hc.ver_eq, hc.spk_eq, ⟨kpkId, hc.kpk_q, hc.kpk_range.1, hc.kpk_range.2⟩,
          hc.id_eq, hopk_named⟩,
        ⟨q, hc.parse_eq, _, hparse, hwire_take, gamma_litOf interp S g _, spqrHeadedKg_litOf _,
          gamma_litOf interp S g _, hrk_gam, gamma_litOf interp S g _, hctr, hver⟩⟩
    by_cases hcol : DY.Libsignal.Composed.Refinement.Keygen.PreKeyStartCollidesOrRejectsKg
        interp kyber1024KeyPair ks kb (realOpaqueSem interp) g ss evs₁ c.stdin q
    · right
      obtain ⟨peer, hcmd_eq⟩ := hcmd
      have hev_cmd : ev.cmd = .recv peer := hcmd_eq
      have hev_in : ev.input = wirePrekey :: body := by
        simp [ev, runEventOfKg, DY.Libsignal.Composed.Refinement.Keygen.runInputKg, hcmd_eq, hstdin]
      unfold NextEventCollidesKeygen; rw [hev_cmd, hev_in]
      exact ⟨⟨out, rfl⟩, Or.inr ⟨q, hstdin ▸ hc.parse_eq, Or.inr ⟨hnotActive q hc.parse_eq,
        hfresh_all g ss vis hexp hnrc, hstdin ▸ hcol⟩⟩⟩
    · left
      obtain ⟨g', ss', vis', hex', hnrc', x', hx', hnbsc'⟩ : ∃ g' ss' vis',
          ExplainsKeygen interp kyber1024KeyPair ks kb (realOpaqueSem interp) g' ss' vis' evs₁ ∧
          ¬ ReadCollisionKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g' ss' evs₁ ∧
          ∃ x' ∈ preKeyRepresentationsOnKeygen interp ks (realOpaqueSem interp) g' (runTraceN ks ss') c.stdin,
            ¬ BobSessionStartCollidesOrImplicitRejectsOnKeygen interp kyber1024KeyPair ks
              (realOpaqueSem interp) g' (runTraceN ks ss') vis' (honestSaltsOfKeygen ks ss') q x' := by
        by_contra hall; push Not at hall; exact hcol ⟨hreps_ne, hall⟩
      obtain ⟨x, msg, c_out, spqr_out, salt, seed, pqSalt, m,
        hct_eq, hx_mem, hcan, hparse, hlow, hcmk, hspqr, hpq_ak, hmac, hdec, hm_g⟩ :=
        rpkKg_exactRep_of_not_bobStartCollision hcontracts hwf hstepInv hc hex' hnrc' hx' hnbsc'
      have hnkm : ¬ KyberMismatchOnKeygen interp kyber1024KeyPair ks (realOpaqueSem interp) g' q x :=
        fun hkm => hnbsc' (Or.inl ((kyberMismatchOnKeygen_congr_ct hct_eq).mp hkm))
      exact rpkKg_bobStart_step_explains hwf hbob hcmd (hcoins rfl) hnotActive hstepInv hc
        hex' hnrc' (hfresh_all g' ss' vis' hex' hnrc') hnkm hx_mem hcan hparse hlow
        hcmk hspqr hpq_ak hmac hdec hm_g
  · left
    have hrej : RunRejectedKg ev := fun out' hex => by simp [ev, runEventOfKg] at hex; exact hcode hex.1
    exact ⟨g, ss, vis, explainsKeygen_snoc_rejected_run hexp hrej, not_readCollisionKeygen_snoc_rejected hrej hnrc⟩

end Symbolic.Proofs.Keygen.RecvPrekeyN
