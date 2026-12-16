/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import BugInjection.Proofs.Spec.Common.RealSafeMemoKit -- proof-setup: allow-public-import
public import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.Step2BobCleanB
public import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealFits
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealNoFullExplains
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealStep1
public import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealCertData
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealCertA
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealCertA2
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealCertB1
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealCertB2
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealCertC1
import BugInjection.Proofs.Spec.SyntheticSkippedKeyReplay.RealCertC2
import BugInjection.Proofs.Spec.RealPrims.CryptoEval
public import BugInjection.Proofs.Spec.RealPrims.SpqrEval
public import BugInjection.Proofs.Spec.RealPrims.NoCollision

/-!
# Real-Primitive Clean-State Replay & Collision Refutation (`ev3`, `ev4`, `ev5`)

Proves `¬ NextEventCollides` on `ev3`, `ev4`, and `ev5` (and hence
`¬ CollisionAfterExplainedPrefix interp r S trace`) under `CliSetupMatchesRealPinned setup iw r` and
`RealSpqrMatch S` (`RealSpqrSemantics S`), fixing `cl1 = 64` and `cl2 = 64` and evaluating all
cryptographic and SPQR V1 operations via `Symbolic.BugInjection.Proofs.RealPrims.NoCollision`.
-/

set_option autoImplicit false
set_option maxRecDepth 200000
set_option linter.unusedSimpArgs false

namespace Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay

open CryptoProofLib.Refinement (ExternInterpretation)
open DY.Libsignal (HwBytes)
open DY.Libsignal.HwEvents (CliEvent RunEvent)
open DY DY.Libsignal.Composed DY.Libsignal.Composed.Refinement DY.Libsignal.Composed.Refinement.Cli
open DY.Libsignal.PQXDH.Refinement (PreKeyFields)
open DY.Libsignal.TripleRatchet
  (TRState RecvChain TRSignalMsg trHonestWireMsg messageVersion spqrA2B spqrB2A lit litByte
   hmac hkdfBlock1 hkdfBlock2 hkdfBlock3 trMsgKeys kdfCk computeMac createChain)
open Symbolic.BugInjection
open Symbolic.BugInjection.Proofs.Common443.CompI0Laws (compI0_kyberCorrectOn)
open Symbolic.BugInjection.Proofs.CliExec.CompHooks0RealKeccak (forceListBV8 forceListBV8_eq)
open Symbolic.BugInjection.Proofs.RealPrims.CryptoEval
  (aesCbcEncryptFast gamma'_concat gamma'_dhPk_real gamma'_dh_pack_real gamma'_kdfExtract_real
   gamma'_kemEncap_fst_real gamma'_kemEncap_snd_real gamma'_kemPk gamma'_literalToBytes
   gamma'_randTerm_nz gamma'_symEnc_real gamma'_trWireMsg gamma'_trunc8 gamma_agree_dhPk_real
   gamma_concat gamma_dhPk_real gamma_hmac_real gamma_randTerm_nz gamma_symEnc_real gamma_trunc8
   hkdfBlock1Fast hkdfBlock2Fast hkdfBlock3Fast hmacSha256Fast interp_x25519Pub_real
   x25519DhBytesFast x25519PubBytesFast x25519PubBytesFast_length)
open Symbolic.BugInjection.Proofs.RealPrims.KyberEval
  (defaultKyberFuel kyber1024DecapsBounded kyber1024EncapsBounded)
open Symbolic.BugInjection.Proofs.RealPrims.SpqrEval
  (RealSpqrSemantics gamma'_spqrChainKey_real gamma'_spqrInit_real gamma'_spqrRecvKey_real
   gamma'_spqrRecvState_real gamma'_spqrSendKey_real gamma'_spqrSendMsg_real
   gamma'_spqrSendState_real spqrChainKeyFast spqrInitFast spqrRecvFuelOk
   spqrRecvKeyFast spqrRecvStateFast spqrSendFast spqrSendFuelOk spqrSendKeyFast
   spqrSendMsgFast spqrSendStateFast)
open Symbolic.BugInjection.Proofs.RealPrims.NoCollision
  (CandEntry EntryCovered assumedInjective_concat assumedInjective_lit assumedInjective_trWireMsg
   candPairSafe candPairSafe_sound computeTrMacFast gamma_computeMac_trMsgKeys_real
   gamma_hkdfBlock1_real gamma_hkdfBlock2_real gamma_hkdfBlock3_real gamma_litByte_eq
   gamma_literalToBytes_eq noCandCollisionHsBool not_kyberMismatchOn_of_kemEncap_bounded
   not_stepReadsCollisionOn_bobStart_real whisperMessageKeysBytes)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionEval
  (emptyTrie foldl_memoTrie_mem forceTrieOnce_eq
   trieBucket trieInsert withForcedList withForcedList_eq)
open Symbolic.Proofs.Tests.CliNonvacuity.SessionDag
  (firstTwoBytesKey recvTailTerm serialize_localTR_memo stateAnchorPair trStateProxyRoots)
open Symbolic.Swarm.COMPOSED
open Symbolic.Proofs.Tests.Shared.Composed.Runs (Runs)
open Symbolic.Swarm.CREF

/-! ## 1. `FitsPins` and Interpretation-Generic `gClean` Setup / Draw Lemmas -/

public section

theorem fitsPins_of_realPinned {iw : cliCompShape.Interp} {r : ProtocolSetup}
    (hf : CliSetupMatchesRealPinned setup iw r) : FitsPins r := by
  rcases hf with ⟨⟨hsm, _, _⟩, ⟨hs3, hs4, hs5⟩, ⟨ha, hb⟩⟩
  rcases hsm with
    ⟨hwf, hopk, hrA, hrB, hsId, hkId, hs0, hs1, hs2, hsig1, hpub, hsig2, hksec, _, _, _⟩
  exact ⟨hwf, ha, hb, hopk, hrA, hrB, hsId, hkId, hs0, hs1, hs2, hs3, hs4, hs5,
    hsig1, hpub, hsig2, hksec, compI0_kyberCorrectOn r setup.kyberCts⟩

end

private theorem gamma'_rand_lt22_real (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) {t n : Nat} (ht : t < 22) :
    gamma' interp S (gClean g) (randTerm t n) = gamma' interp S g (randTerm t n) := by
  unfold gamma' randTerm
  rw [DY.Bytes.rec_eq (concretizeRandom (gClean g)) (concretizeAll interp S (gClean g)),
      DY.Bytes.rec_eq (concretizeRandom g) (concretizeAll interp S g)]
  dsimp only [concretizeRandom]
  split
  · rfl
  · rw [gClean_σ_lt22 g ht]

private theorem gamma'_lit_eq_gClean_real (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g : Ghost) (ba : ByteArray) :
    gamma' interp S (gClean g) (DY.Literal.literalToBytes ba) =
      gamma' interp S g (DY.Literal.literalToBytes ba) :=
  (DY.Bytes.rec_eq concretizeLit (concretizeAll interp S (gClean g)) { lit := ba }).trans
    (DY.Bytes.rec_eq concretizeLit (concretizeAll interp S g) { lit := ba }).symm

private theorem gamma'_dhPk_eq_of_eq_real (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g₁ g₂ : Ghost) {s : DY.Bytes}
    (hs : gamma' interp S g₁ s = gamma' interp S g₂ s) :
    gamma' interp S g₁ (DY.DiffieHellman.dhPk s) =
      gamma' interp S g₂ (DY.DiffieHellman.dhPk s) := by
  unfold gamma' at hs ⊢
  rw [show DY.DiffieHellman.dhPk s = ({ sk := s } : DY.DiffieHellman.DhPk.SubF DY.Bytes).pack from rfl,
      DY.Bytes.rec_eq (concretizeDhPk interp) (concretizeAll interp S g₁),
      DY.Bytes.rec_eq (concretizeDhPk interp) (concretizeAll interp S g₂)]
  dsimp only [concretizeDhPk]; rw [hs]

private theorem gamma'_sign_eq_of_eq_real (interp : ExternInterpretation)
    (S : OpaqueSymbolSemantics) (g₁ g₂ : Ghost) {sk n m : DY.Bytes}
    (hsk : gamma' interp S g₁ sk = gamma' interp S g₂ sk)
    (hn : gamma' interp S g₁ n = gamma' interp S g₂ n)
    (hm : gamma' interp S g₁ m = gamma' interp S g₂ m) :
    gamma' interp S g₁ (DY.Signature.sign sk n m) =
      gamma' interp S g₂ (DY.Signature.sign sk n m) := by
  unfold gamma' at hsk hn hm ⊢
  rw [show DY.Signature.sign sk n m =
        ({ sk := sk, nonce := n, msg := m } : DY.Signature.Sign.SubF DY.Bytes).pack from rfl,
      DY.Bytes.rec_eq (concretizeSign S) (concretizeAll interp S g₁),
      DY.Bytes.rec_eq (concretizeSign S) (concretizeAll interp S g₂)]
  dsimp only [concretizeSign]; rw [hsk, hn, hm]

private theorem ghostAndSemMatchSetup_gClean_real {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    (hp : FitsPins r) (hc : GhostAndSemMatchSetup interp r S g) :
    GhostAndSemMatchSetup interp r S (gClean g) := by
  refine ⟨?_, ?_, hc.2.2⟩
  · intro p hp_mem
    have hp_r0 : p ∈ [(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64)] := by
      rwa [setupRandomsAt_eq_of_fits hp, setupRandomsAt_r0_eq] at hp_mem
    have hlt : p.1 < 22 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hp_r0
      rcases hp_r0 with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [gClean_σ_lt22 g hlt]; exact hc.1 p hp_mem
  · intro t ht
    have h1 := hc.2.1 t ht
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
    suffices hEq : gamma' interp S (gClean g) t = gamma' interp S g t by
      unfold gamma at h1 ⊢; rw [hEq]; exact h1
    rcases ht with rfl | rfl | rfl
    · unfold ProtocolSetup.spkSigTerm; rw [setupPublic_eq_of_fits hp 5, setupPublic_r0_5]
      refine gamma'_sign_eq_of_eq_real interp S (gClean g) g
        (gamma'_rand_lt22_real interp S g (by decide)) (gamma'_rand_lt22_real interp S g (by decide)) ?_
      unfold DY.Libsignal.PQXDH.encodeEC litByte
      rw [gamma'_concat, gamma'_concat, gamma'_lit_eq_gClean_real,
        gamma'_dhPk_eq_of_eq_real interp S (gClean g) g (gamma'_rand_lt22_real interp S g (by decide))]
    · unfold ProtocolSetup.pqpkPubTerm; rw [setupPublic_eq_of_fits hp 6, setupPublic_r0_6]
      rw [gamma'_kemPk, gamma'_kemPk, gamma'_rand_lt22_real interp S g (by decide)]
    · unfold ProtocolSetup.pqpkSigTerm; rw [setupPublic_eq_of_fits hp 7, setupPublic_r0_7]
      refine gamma'_sign_eq_of_eq_real interp S (gClean g) g
        (gamma'_rand_lt22_real interp S g (by decide)) (gamma'_rand_lt22_real interp S g (by decide)) ?_
      unfold DY.Libsignal.PQXDH.encodeKEM litByte
      rw [gamma'_concat, gamma'_concat, gamma'_lit_eq_gClean_real,
        gamma'_kemPk, gamma'_kemPk, gamma'_rand_lt22_real interp S g (by decide)]

private theorem spkSig_pqpk_gamma_of_fits_real {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    (hp : FitsPins r) (hc : GhostAndSemMatchSetup interp r S g) :
    gamma interp S (gClean g) (setupPublic r0 5) = setup.spkSig ∧
    gamma interp S (gClean g) pqpkBClean = setup.kyberPk ∧
    gamma interp S (gClean g) (setupPublic r0 7) = setup.kyberPkSig := by
  have hc' := ghostAndSemMatchSetup_gClean_real hp hc
  have h5 := hc'.2.1 r.spkSigTerm (by simp)
  unfold ProtocolSetup.spkSigTerm at h5; rw [hp.hspkSig, setupPublic_eq_of_fits hp 5] at h5
  have h6 := hc'.2.1 r.pqpkPubTerm (by simp)
  unfold ProtocolSetup.pqpkPubTerm at h6; rw [hp.hpqpkPub, setupPublic_eq_of_fits hp 6, setupPublic_r0_6] at h6
  have h7 := hc'.2.1 r.pqpkSigTerm (by simp)
  unfold ProtocolSetup.pqpkSigTerm at h7; rw [hp.hpqpkSig, setupPublic_eq_of_fits hp 7] at h7
  exact ⟨h5, h6, h7⟩

private theorem drawsMatch_s0Clean_real (interp : ExternInterpretation)
    (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost) :
    DrawsMatch interp r S (gClean g)
      (rngEntry (randTerm 22 32) ::
        (kyberCoinEntries (randTerm 23 32) ++
          [{ rngEntry (randTerm 24 32) with anchor := some 27 }]))
      ev0.coins := by
  let kcPieces : List HwBytes := (List.range 32).map fun j => (ev0CoinsLit.drop (32 + 4 * j)).take 4
  refine ⟨[dagBytes 67] ++ kcPieces ++ [dagBytes 72], ?_, ?_, ?_⟩
  · exact fun p hp => (show ∀ q ∈ ([dagBytes 67] ++ kcPieces ++ [dagBytes 72] : List HwBytes), q ≠ [] by decide +kernel) p hp
  · rw [ev0_coins_eq_lit]; exact ⟨[], by rw [List.append_nil]; decide +kernel⟩
  · simp only [List.singleton_append]
    refine List.Forall₂.cons ⟨rfl, ?_⟩ (forall2_append_loc ?_ ?_)
    · simp only [rngEntry, List.map_cons, List.map_nil]
      rw [gamma_randTerm_nz interp S (gClean g) (by decide)]; rfl
    · unfold kcPieces kyberCoinEntries
      rw [List.forall₂_map_left_iff, List.forall₂_map_right_iff]
      refine List.forall₂_same.mpr fun j hj => ⟨rfl, ?_, randTerm 23 32, rfl, ?_, ?_⟩
      · exact (show ∀ k ∈ List.range 32, ((ev0CoinsLit.drop (32 + 4 * k)).take 4).length = 4 by decide +kernel) j hj
      · rw [gamma_randTerm_nz interp S (gClean g) (by decide)]; change (dagBytes 69).length = 32; decide +kernel
      · rw [gamma_randTerm_nz interp S (gClean g) (by decide)]
        exact (show ∀ k ∈ List.range 32, ((ev0CoinsLit.drop (32 + 4 * k)).take 4).head? = (dagBytes 69)[k]? by decide +kernel) j hj
    · refine List.Forall₂.cons ⟨rfl, ?_⟩ .nil
      simp only [rngEntry, List.map_cons, List.map_nil]
      rw [gamma_randTerm_nz interp S (gClean g) (by decide)]; rfl

private theorem drawsMatch_send_64_real (interp : ExternInterpretation)
    (r : ProtocolSetup) (S : OpaqueSymbolSemantics) (g : Ghost)
    {ts : Nat} {coins : HwBytes} (hne : coins.take 64 ≠ [])
    (hσ : (gClean g).σ ts 64 = coins.take 64) :
    DrawsMatch interp r S (gClean g)
      (([(randTerm ts 64, 64)].filter fun r => r.2 != 0).map fun r => rngEntry r.1) coins := by
  simp only [List.filter_cons, List.filter_nil, show ((64 : Nat) != 0) = true by decide,
    ↓reduceIte, List.map_cons, List.map_nil]
  refine ⟨[coins.take 64], fun p hp => by rcases List.mem_singleton.mp hp with rfl; exact hne,
    ⟨coins.drop 64, by simp [List.take_append_drop]⟩, List.Forall₂.cons ⟨rfl, ?_⟩ .nil⟩
  simp only [rngEntry, List.map_cons, List.map_nil]
  rw [gamma_randTerm_nz interp S (gClean g) (by decide), hσ]

/-! ## 2. Real-Primitive `SafeEntryReal` / `SafeMemoReal` & `TRState` Comparse Coverage -/

public abbrev SafeEntryReal := Symbolic.BugInjection.Proofs.Common.RealSafeMemoKit.SafeEntryReal
public abbrev SafeMemoReal := Symbolic.BugInjection.Proofs.Common.RealSafeMemoKit.SafeMemoReal
public abbrev masterCandOk := Symbolic.BugInjection.Proofs.Common.RealSafeMemoKit.masterCandOkTrie

private theorem not_memoCollisionOn_of_safeMemoReal
    {interp : ExternInterpretation} {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {known : DY.Bytes → Prop} {tr : ExecTrace} {vis : List VisEntry}
    {newTerms newPts : List DY.Bytes}
    {shapeFn : Nat → DY.Bytes} {master : List CandEntry}
    (hok : masterCandOk master = true)
    (hPref : ∀ t ∈ prefixTerms r tr vis,
      SafeMemoReal interp S g (plaintextTerms vis ++ newPts) shapeFn master t)
    (hNew : ∀ t ∈ newTerms,
      SafeMemoReal interp S g (plaintextTerms vis ++ newPts) shapeFn master t) :
    ¬ MemoCollisionOn interp r S g known tr vis newTerms newPts :=
  Symbolic.BugInjection.Proofs.Common.RealSafeMemoKit.not_memoCollisionOn_of_safeMemoReal_trie
    hok hPref hNew

private theorem safeMemoReal_trState_of_dr {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {shapeFn : Nat → DY.Bytes} {master : List CandEntry}
    {ls ls₀ : DY.PersistentLocalState.LocalState TRState} {cLast : RecvChain}
    (hpart : ls.participant = ls₀.participant) (hdr : ls.state.toDRState = ls₀.state.toDRState)
    (hp_party : ls₀.participant = "alice" ∨ ls₀.participant = "bob")
    (hp_peer : ls₀.state.peer = "alice" ∨ ls₀.state.peer = "bob")
    (hspqr : SafeMemoReal interp S g pts shapeFn master ls.state.spqr)
    (hcore : ∀ u ∈ [ls₀.state.myIk, ls₀.state.peerIk, ls₀.state.rk,
                     ls₀.state.dhs, ls₀.state.cks, ls₀.state.sid],
      SafeMemoReal interp S g pts shapeFn master u)
    (hrecv : ∀ c ∈ ls₀.state.recv,
      SafeMemoReal interp S g pts shapeFn master c.ratchetKey ∧
      SafeMemoReal interp S g pts shapeFn master c.chainKey)
    (hlast : ls₀.state.recv.getLast? = some cLast) (hrIdx : 1 ≤ cLast.rIdx) :
    SafeMemoReal interp S g pts shapeFn master (DY.Comparse.serialize ls) :=
  Symbolic.BugInjection.Proofs.Common.RealSafeMemoKit.memoP_trState_of_dr
    Symbolic.BugInjection.Proofs.Common.RealSafeMemoKit.safeEntryReal_short
    Symbolic.BugInjection.Proofs.Common.RealSafeMemoKit.safeEntryReal_sfx
    hpart hdr hp_party hp_peer hspqr hcore hrecv hlast hrIdx

public theorem safeMemoReal_trialTerms {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    {shapeFn : Nat → DY.Bytes} {master : List CandEntry}
    {salts : List DY.Bytes} {msg : TRSignalMsg} {ctx : TrialCtx}
    (hextra : ∀ t ∈ ctx.extra, SafeMemoReal interp S g pts shapeFn master t)
    (hct : SafeMemoReal interp S g pts shapeFn master msg.ciphertext)
    (hbody : ∀ seed, ctx.seed? = some seed → ∀ salt ∈ salts,
      SafeMemoReal interp S g pts shapeFn master (trMsgKeys salt seed).cipherKey ∧
      SafeMemoReal interp S g pts shapeFn master (trMsgKeys salt seed).macKey ∧
      SafeMemoReal interp S g pts shapeFn master (trMsgKeys salt seed).iv ∧
      SafeMemoReal interp S g pts shapeFn master
        (computeMac (trMsgKeys salt seed).macKey ctx.peerIk ctx.myIk msg.wire)) :
    ∀ t ∈ trialTerms salts msg ctx, SafeMemoReal interp S g pts shapeFn master t :=
  Symbolic.BugInjection.Proofs.Common.RealSafeMemoKit.memoP_trialTerms hextra hct hbody

/-! ## 3. Clean `TermTmpl` Definitions, `cleanShapeFn`, and Master Candidate Table (`cl1 = cl2 = 64`) -/

public abbrev cleanPts : List DY.Bytes := [randTerm 31 32, randTerm 38 32]

def pqxdhLabelBytes : HwBytes :=
  DY.Libsignal.Composed.Refinement.ofByteArray "WhisperText_X25519_SHA-256_CRYSTALS-KYBER-1024".toUTF8
def whisperRatchetBytes : HwBytes :=
  DY.Libsignal.Composed.Refinement.ofByteArray "WhisperRatchet".toUTF8
def aliceUtf8Bytes : HwBytes := DY.Libsignal.Composed.Refinement.ofByteArray "alice".toUTF8
def bobUtf8Bytes : HwBytes := DY.Libsignal.Composed.Refinement.ofByteArray "bob".toUTF8

private theorem pqxdhLabelBytes_eq_fast : pqxdhLabelBytes = pqxdhLblFast := by
  unfold pqxdhLabelBytes; rw [toUTF8_eq_utf8Encode]; decide +kernel
private theorem whisperRatchetBytes_eq_fast : whisperRatchetBytes = wrLblFast := by
  unfold whisperRatchetBytes; rw [toUTF8_eq_utf8Encode]; decide +kernel
private theorem whisperMessageKeysBytes_eq_fast : whisperMessageKeysBytes = wmkLblFast := by
  unfold whisperMessageKeysBytes; rw [toUTF8_eq_utf8Encode]; decide +kernel
private theorem aliceUtf8Bytes_eq_fast : aliceUtf8Bytes = aliceUtf8Fast := by
  unfold aliceUtf8Bytes; rw [toUTF8_eq_utf8Encode]; decide +kernel
private theorem bobUtf8Bytes_eq_fast : bobUtf8Bytes = bobUtf8Fast := by
  unfold bobUtf8Bytes; rw [toUTF8_eq_utf8Encode]; decide +kernel
private theorem computeTrMacFast_eq_fast : computeTrMacFast = computeTrMacFast' := by
  funext s sd a b w; unfold computeTrMacFast computeTrMacFast'; rw [whisperMessageKeysBytes_eq_fast]

public abbrev mkAi (tag : Nat) (bs : HwBytes) : CandEntry :=
  { shapeTag := tag, ai := true, isPt := false, bytes := bs }
public abbrev mkPt (tag : Nat) (bs : HwBytes) : CandEntry :=
  { shapeTag := tag, ai := true, isPt := true, bytes := bs }
public abbrev mkNai (bs : HwBytes) : CandEntry :=
  { shapeTag := 0, ai := false, isPt := false, bytes := bs }

@[expose] public def bs_b0 : HwBytes := [0x00#8]
@[expose] public def bs_b1 : HwBytes := [0x01#8]
private def bs_b2 : HwBytes := [0x02#8]
private def bs_b3 : HwBytes := [0x03#8]
private def bs_b5 : HwBytes := [0x05#8]
@[expose] public def bs_disc : HwBytes := List.replicate 32 0xff#8
@[expose] public def bs_zero32 : HwBytes := List.replicate 32 0x00#8

@[expose] public def bs_ikASk : HwBytes := setup.aliceId
@[expose] public def bs_ikBSk : HwBytes := setup.bobId
@[expose] public def bs_spkBSk : HwBytes := setup.spk
@[expose] public def bs_pqskB : HwBytes := fillFresh 16 64
@[expose] public def bs_ekSk : HwBytes := dagBytes 67
@[expose] public def bs_kyberEnt : HwBytes := dagBytes 69
@[expose] public def bs_dhsASk : HwBytes := dagBytes 72
@[expose] public def bs_coins1 : HwBytes := ev1.coins.take 64
@[expose] public def bs_coins2 : HwBytes := ev2.coins.take 64
@[expose] public def bs_dhsBSk : HwBytes := dagBytes 127
@[expose] public def bs_pt1 : HwBytes := ev1.input
@[expose] public def bs_pt2 : HwBytes := ev2.input

private def bs_ikAPk : HwBytes := x25519PubBytesFast bs_ikASk
private def bs_ikBPk : HwBytes := x25519PubBytesFast bs_ikBSk
private def bs_spkBPk : HwBytes := x25519PubBytesFast bs_spkBSk
private def bs_ekPk : HwBytes := x25519PubBytesFast bs_ekSk
private def bs_dhsAPk : HwBytes := x25519PubBytesFast bs_dhsASk
private def bs_dhsBPk : HwBytes := x25519PubBytesFast bs_dhsBSk
private def bs_pqpkB : HwBytes := setup.kyberPk
public def bs_serIkA : HwBytes := bs_b5 ++ bs_ikAPk
public def bs_serIkB : HwBytes := bs_b5 ++ bs_ikBPk
@[expose] public def bs_kemCt : HwBytes := dagBytes 70
@[expose] public def bs_kemSs : HwBytes := dagBytes 71

private def bs_dh1 : HwBytes := x25519DhBytesFast bs_ikASk bs_spkBPk
private def bs_dh2 : HwBytes := x25519DhBytesFast bs_ekSk bs_ikBPk
private def bs_dh3 : HwBytes := x25519DhBytesFast bs_ekSk bs_spkBPk
private def bs_dhInit : HwBytes := x25519DhBytesFast bs_dhsASk bs_spkBPk
private def bs_dhBob : HwBytes := x25519DhBytesFast bs_dhsBSk bs_dhsAPk
private def bs_dhSelfA : HwBytes := x25519DhBytesFast bs_dhsASk bs_dhsAPk

private def bs_pqIkm3 : HwBytes := bs_dh3 ++ bs_kemSs
private def bs_pqIkm2 : HwBytes := bs_dh2 ++ bs_pqIkm3
private def bs_pqIkm1 : HwBytes := bs_dh1 ++ bs_pqIkm2
private def bs_pqIkm : HwBytes := bs_disc ++ bs_pqIkm1
private def bs_pqPrk : HwBytes := hmacSha256Fast bs_zero32 bs_pqIkm
private def bs_pq1 : HwBytes := pqxdhLabelBytes ++ bs_b1
public def bs_keysRk : HwBytes := hmacSha256Fast bs_pqPrk bs_pq1
private def bs_pq2 : HwBytes := pqxdhLabelBytes ++ bs_b2
private def bs_keysC2 : HwBytes := bs_keysRk ++ bs_pq2
public def bs_keysCk : HwBytes := hmacSha256Fast bs_pqPrk bs_keysC2
private def bs_pq3 : HwBytes := pqxdhLabelBytes ++ bs_b3
private def bs_keysC3 : HwBytes := bs_keysCk ++ bs_pq3
public def bs_keysPqr : HwBytes := hmacSha256Fast bs_pqPrk bs_keysC3

private def bs_wr1 : HwBytes := whisperRatchetBytes ++ bs_b1
private def bs_wr2 : HwBytes := whisperRatchetBytes ++ bs_b2
private def bs_stA0Prk : HwBytes := hmacSha256Fast bs_keysRk bs_dhInit
public def bs_stA0Rk : HwBytes := hmacSha256Fast bs_stA0Prk bs_wr1
private def bs_stA0C2 : HwBytes := bs_stA0Rk ++ bs_wr2
public def bs_stA0Cks : HwBytes := hmacSha256Fast bs_stA0Prk bs_stA0C2
public def bs_stA0Sid : HwBytes := bs_dhsAPk ++ bs_keysRk

public def bs_salt1 : HwBytes := dagBytes 21
private def bs_pqm1 : HwBytes := dagBytes 22
public def bs_salt2 : HwBytes := dagBytes 23
private def bs_pqm2 : HwBytes := dagBytes 24

public def bs_seed1 : HwBytes := hmacSha256Fast bs_stA0Cks bs_b1
public def bs_stA1Cks : HwBytes := hmacSha256Fast bs_stA0Cks bs_b2
public def bs_seed2 : HwBytes := hmacSha256Fast bs_stA1Cks bs_b1
public def bs_stA2Cks : HwBytes := hmacSha256Fast bs_stA1Cks bs_b2

private def bs_wmk1 : HwBytes := whisperMessageKeysBytes ++ bs_b1
private def bs_wmk2 : HwBytes := whisperMessageKeysBytes ++ bs_b2
private def bs_wmk3 : HwBytes := whisperMessageKeysBytes ++ bs_b3

private def trMsgKeysPrkBs (bsSalt bsSeed : HwBytes) : HwBytes := hmacSha256Fast bsSalt bsSeed
public def trMsgKeysCkBs (bsSalt bsSeed : HwBytes) : HwBytes :=
  hmacSha256Fast (trMsgKeysPrkBs bsSalt bsSeed) bs_wmk1
public def trMsgKeysMkBs (bsSalt bsSeed : HwBytes) : HwBytes :=
  hmacSha256Fast (trMsgKeysPrkBs bsSalt bsSeed) (trMsgKeysCkBs bsSalt bsSeed ++ bs_wmk2)
public def trMsgKeysIvBs (bsSalt bsSeed : HwBytes) : HwBytes :=
  hmacSha256Fast (trMsgKeysPrkBs bsSalt bsSeed) (trMsgKeysMkBs bsSalt bsSeed ++ bs_wmk3)
public def computeMacBs (bsMk bsA bsB bsW : HwBytes) : HwBytes :=
  (hmacSha256Fast bsMk (bsA ++ (bsB ++ bsW))).take 8

public def trialGroupCands (base macBase : Nat) (bsSalt bsSeed bsA bsB bsW : HwBytes) :
    List CandEntry :=
  forceListBV8 (hmacSha256Fast bsSalt bsSeed) fun prk =>
  forceListBV8 (hmacSha256Fast prk bs_wmk1) fun ck =>
  let cc2 := ck ++ bs_wmk2
  forceListBV8 (hmacSha256Fast prk cc2) fun mk =>
  let cc3 := mk ++ bs_wmk3
  forceListBV8 (hmacSha256Fast prk cc3) fun iv =>
  let bw := bsB ++ bsW
  let abw := bsA ++ bw
  forceListBV8 (hmacSha256Fast mk abw) fun fmac =>
  let mac := fmac.take 8
  [mkAi base prk, mkAi (base + 1) ck, mkAi (base + 2) mk, mkAi (base + 3) iv,
   mkAi macBase fmac, mkAi (macBase + 1) mac, mkNai cc2, mkNai cc3, mkNai bw, mkNai abw]

private def bs_m1Ck : HwBytes := trMsgKeysCkBs bs_salt1 bs_seed1
private def bs_m1Mk : HwBytes := trMsgKeysMkBs bs_salt1 bs_seed1
private def bs_m1Iv : HwBytes := trMsgKeysIvBs bs_salt1 bs_seed1
private def bs_ct1 : HwBytes := aesCbcEncryptFast bs_m1Ck bs_m1Iv bs_pt1
@[expose] public def bs_wire1 : HwBytes := dagBytes 106
private def bs_mac1 : HwBytes := computeMacBs bs_m1Mk bs_serIkA bs_serIkB bs_wire1
private def bs_m1 : HwBytes := bs_wire1 ++ bs_mac1

private def bs_m2Ck : HwBytes := trMsgKeysCkBs bs_salt2 bs_seed2
private def bs_m2Mk : HwBytes := trMsgKeysMkBs bs_salt2 bs_seed2
private def bs_m2Iv : HwBytes := trMsgKeysIvBs bs_salt2 bs_seed2
private def bs_ct2 : HwBytes := aesCbcEncryptFast bs_m2Ck bs_m2Iv bs_pt2
@[expose] public def bs_wire2 : HwBytes := dagBytes 121
private def bs_mac2 : HwBytes := computeMacBs bs_m2Mk bs_serIkA bs_serIkB bs_wire2
private def bs_m2 : HwBytes := bs_wire2 ++ bs_mac2

private def bs_stBPrk : HwBytes := hmacSha256Fast bs_stA0Rk bs_dhBob
public def bs_rkB3 : HwBytes := hmacSha256Fast bs_stBPrk bs_wr1
private def bs_stBC2 : HwBytes := bs_rkB3 ++ bs_wr2
public def bs_cksB3 : HwBytes := hmacSha256Fast bs_stBPrk bs_stBC2

private def bs_selfAPrk : HwBytes := hmacSha256Fast bs_stA0Rk bs_dhSelfA
public def bs_selfARk : HwBytes := hmacSha256Fast bs_selfAPrk bs_wr1
private def bs_selfAC2 : HwBytes := bs_selfARk ++ bs_wr2
public def bs_selfACkr : HwBytes := hmacSha256Fast bs_selfAPrk bs_selfAC2
public def bs_selfASeed : HwBytes := hmacSha256Fast bs_selfACkr bs_b1
public def bs_selfACk1 : HwBytes := hmacSha256Fast bs_selfACkr bs_b2

public def bs_spqrA0 : HwBytes := spqrInitFast bs_keysPqr spqrA2BBytes
public def bs_spqrA1 : HwBytes := lit_spqrA1
public def bs_spqrA2 : HwBytes := spqrSendStateFast defaultKyberFuel bs_spqrA1 bs_coins2
public def bs_spqrB0 : HwBytes := spqrInitFast bs_keysPqr spqrB2ABytes
public def bs_spqrB3 : HwBytes := spqrRecvStateFast defaultKyberFuel bs_spqrB0 bs_pqm2
public def bs_spqrB4 : HwBytes := spqrRecvStateFast defaultKyberFuel bs_spqrB3 bs_pqm1

@[expose] public def concatPrefixesBs : List HwBytes → HwBytes → HwBytes
  | [], s => s
  | p :: ps, s => p ++ concatPrefixesBs ps s

@[expose] public def concatPrefixesCands : List HwBytes → HwBytes → List CandEntry
  | [], _ => []
  | p :: ps, s => mkNai (p ++ concatPrefixesBs ps s) :: concatPrefixesCands ps s

private def secIkAPrefixesBs : List HwBytes :=
  [bs_b1, bs_b1, bs_b1, bs_b1, bs_b1, bs_b0, aliceUtf8Bytes, bs_b0, bs_b0]
private def secIkBPrefixesBs : List HwBytes :=
  [bs_b1, bs_b1, bs_b1, bs_b0, bobUtf8Bytes, bs_b0, bs_b0]
private def secSpkBPrefixesBs : List HwBytes :=
  [bs_b1, bs_b1, bs_b1, bs_b0, bobUtf8Bytes, bs_b0, bs_b1]
private def secPqskBPrefixesBs : List HwBytes :=
  [bs_b1, bs_b1, bs_b1, bs_b0, bobUtf8Bytes, bs_b1, bs_b0]

private def csLits : List CandEntry :=
  [mkNai bs_zero32, mkNai bs_disc, mkNai pqxdhLabelBytes, mkNai whisperRatchetBytes,
   mkNai whisperMessageKeysBytes, mkNai spqrA2BBytes, mkNai spqrB2ABytes,
   mkNai spqrIdx1Bytes, mkNai spqrIdx2Bytes,
   mkNai bs_pq1, mkNai bs_pq2, mkNai bs_pq3, mkNai bs_wr1, mkNai bs_wr2,
   mkNai bs_wmk1, mkNai bs_wmk2, mkNai bs_wmk3]

@[expose] public def csRands : List CandEntry :=
  [mkAi 1 bs_ikASk, mkAi 2 bs_ikBSk, mkAi 3 bs_spkBSk, mkAi 4 bs_pqskB,
   mkAi 5 bs_ekSk, mkAi 6 bs_kyberEnt, mkAi 7 bs_dhsASk,
   mkAi 8 bs_coins1, mkAi 9 bs_coins2, mkAi 10 bs_dhsBSk,
   mkPt 11 bs_pt1, mkPt 12 bs_pt2]

private def csPksAndKem : List CandEntry :=
  [mkAi 13 bs_ikAPk, mkAi 14 bs_ikBPk, mkAi 15 bs_spkBPk,
   mkAi 16 bs_ekPk, mkAi 17 bs_dhsAPk, mkAi 18 bs_dhsBPk,
   mkNai bs_serIkA, mkNai bs_serIkB, mkAi 19 bs_kemCt, mkAi 20 bs_kemSs,
   mkAi 21 bs_dh1, mkAi 22 bs_dh2, mkAi 23 bs_dh3,
   mkAi 24 bs_dhInit, mkAi 25 bs_dhBob, mkAi 26 bs_dhSelfA]

private def csPqxdhAndChains : List CandEntry :=
  [mkNai bs_pqIkm3, mkNai bs_pqIkm2, mkNai bs_pqIkm1, mkNai bs_pqIkm,
   mkAi 27 bs_pqPrk, mkAi 28 bs_keysRk, mkNai bs_keysC2, mkAi 29 bs_keysCk,
   mkNai bs_keysC3, mkAi 30 bs_keysPqr,
   mkAi 31 bs_stA0Prk, mkAi 32 bs_stA0Rk, mkNai bs_stA0C2, mkAi 33 bs_stA0Cks, mkNai bs_stA0Sid,
   mkAi 34 bs_seed1, mkAi 35 bs_stA1Cks, mkAi 40 bs_ct1, mkNai bs_wire1, mkNai bs_m1,
   mkAi 43 bs_seed2, mkAi 44 bs_stA2Cks, mkAi 49 bs_ct2, mkNai bs_wire2, mkNai bs_m2,
   mkAi 52 bs_stBPrk, mkAi 53 bs_rkB3, mkNai bs_stBC2, mkAi 54 bs_cksB3,
   mkAi 55 bs_selfAPrk, mkAi 56 bs_selfARk, mkNai bs_selfAC2, mkAi 57 bs_selfACkr,
   mkAi 58 bs_selfASeed, mkAi 59 bs_selfACk1]

private def csSecrets : List CandEntry :=
  concatPrefixesCands secIkAPrefixesBs bs_ikASk ++
  concatPrefixesCands secIkBPrefixesBs bs_ikBSk ++
  concatPrefixesCands secSpkBPrefixesBs bs_spkBSk ++
  concatPrefixesCands secPqskBPrefixesBs bs_pqskB

private def csTrials : List CandEntry :=
  trialGroupCands 36 41 bs_salt1 bs_seed1 bs_serIkA bs_serIkB bs_wire1 ++
  trialGroupCands 45 50 bs_salt2 bs_seed2 bs_serIkA bs_serIkB bs_wire2 ++
  trialGroupCands 60 64 bs_zero32 bs_seed2 bs_serIkA bs_serIkB bs_wire2 ++
  trialGroupCands 66 70 bs_salt1 bs_seed2 bs_serIkA bs_serIkB bs_wire2 ++
  trialGroupCands 72 76 bs_zero32 bs_selfASeed bs_serIkB bs_serIkA bs_wire1 ++
  trialGroupCands 78 82 bs_salt1 bs_selfASeed bs_serIkB bs_serIkA bs_wire1 ++
  trialGroupCands 84 88 bs_salt2 bs_selfASeed bs_serIkB bs_serIkA bs_wire1 ++
  trialGroupCands 90 94 bs_zero32 bs_seed1 bs_serIkA bs_serIkB bs_wire1 ++
  trialGroupCands 96 100 bs_salt2 bs_seed1 bs_serIkA bs_serIkB bs_wire1

public def cleanMasterCs : List CandEntry :=
  csLits ++ csRands ++ csPksAndKem ++ csPqxdhAndChains ++ csSecrets ++ csTrials

private theorem h_pq1 : bs_pq1 = pqxdhLblFast ++ [0x01#8] := by unfold bs_pq1 bs_b1; rw [pqxdhLabelBytes_eq_fast]
private theorem h_pq2 : bs_pq2 = pqxdhLblFast ++ [0x02#8] := by unfold bs_pq2 bs_b2; rw [pqxdhLabelBytes_eq_fast]
private theorem h_pq3 : bs_pq3 = pqxdhLblFast ++ [0x03#8] := by unfold bs_pq3 bs_b3; rw [pqxdhLabelBytes_eq_fast]
private theorem h_wr1 : bs_wr1 = wrLblFast ++ [0x01#8] := by unfold bs_wr1 bs_b1; rw [whisperRatchetBytes_eq_fast]
private theorem h_wr2 : bs_wr2 = wrLblFast ++ [0x02#8] := by unfold bs_wr2 bs_b2; rw [whisperRatchetBytes_eq_fast]
private theorem h_wmk1 : bs_wmk1 = wmkLblFast ++ [0x01#8] := by unfold bs_wmk1 bs_b1; rw [whisperMessageKeysBytes_eq_fast]
private theorem h_wmk2 : bs_wmk2 = wmkLblFast ++ [0x02#8] := by unfold bs_wmk2 bs_b2; rw [whisperMessageKeysBytes_eq_fast]
private theorem h_wmk3 : bs_wmk3 = wmkLblFast ++ [0x03#8] := by unfold bs_wmk3 bs_b3; rw [whisperMessageKeysBytes_eq_fast]

private theorem h_ikAPk : bs_ikAPk = lit_ikAPk := cert_ikAPk
private theorem h_ikBPk : bs_ikBPk = lit_ikBPk := cert_ikBPk
private theorem h_spkBPk : bs_spkBPk = lit_spkBPk := cert_spkBPk
private theorem h_ekPk : bs_ekPk = lit_ekPk := cert_ekPk
private theorem h_dhsAPk : bs_dhsAPk = lit_dhsAPk := cert_dhsAPk
private theorem h_dhsBPk : bs_dhsBPk = lit_dhsBPk := cert_dhsBPk
private theorem h_serIkA : bs_serIkA = [0x05#8] ++ lit_ikAPk := by unfold bs_serIkA bs_b5; rw [h_ikAPk]
private theorem h_serIkB : bs_serIkB = [0x05#8] ++ lit_ikBPk := by unfold bs_serIkB bs_b5; rw [h_ikBPk]
private theorem h_dh1 : bs_dh1 = lit_dh1 := by unfold bs_dh1 bs_ikASk; rw [h_spkBPk]; exact cert_dh1
private theorem h_dh2 : bs_dh2 = lit_dh2 := by unfold bs_dh2 bs_ekSk; rw [h_ikBPk]; exact cert_dh2
private theorem h_dh3 : bs_dh3 = lit_dh3 := by unfold bs_dh3 bs_ekSk; rw [h_spkBPk]; exact cert_dh3
private theorem h_dhInit : bs_dhInit = lit_dhInit := by unfold bs_dhInit bs_dhsASk; rw [h_spkBPk]; exact cert_dhInit
private theorem h_dhBob : bs_dhBob = lit_dhBob := by unfold bs_dhBob bs_dhsBSk; rw [h_dhsAPk]; exact cert_dhBob
private theorem h_dhSelfA : bs_dhSelfA = lit_dhSelfA := by unfold bs_dhSelfA bs_dhsASk; rw [h_dhsAPk]; exact cert_dhSelfA
private theorem h_pqIkm : bs_pqIkm =
    List.replicate 32 0xff#8 ++ (lit_dh1 ++ (lit_dh2 ++ (lit_dh3 ++ dagBytes 71))) := by
  unfold bs_pqIkm bs_pqIkm1 bs_pqIkm2 bs_pqIkm3 bs_disc bs_kemSs; rw [h_dh1, h_dh2, h_dh3]
private theorem h_pqPrk : bs_pqPrk = lit_pqPrk := by unfold bs_pqPrk bs_zero32; rw [h_pqIkm]; exact cert_pqPrk
private theorem h_keysRk : bs_keysRk = lit_keysRk := by unfold bs_keysRk; rw [h_pqPrk, h_pq1]; exact cert_keysRk
private theorem h_keysCk : bs_keysCk = lit_keysCk := by unfold bs_keysCk bs_keysC2; rw [h_pqPrk, h_keysRk, h_pq2]; exact cert_keysCk
private theorem h_keysPqr : bs_keysPqr = lit_keysPqr := by unfold bs_keysPqr bs_keysC3; rw [h_pqPrk, h_keysCk, h_pq3]; exact cert_keysPqr
private theorem h_stA0Prk : bs_stA0Prk = lit_stA0Prk := by unfold bs_stA0Prk; rw [h_keysRk, h_dhInit]; exact cert_stA0Prk
private theorem h_stA0Rk : bs_stA0Rk = lit_stA0Rk := by unfold bs_stA0Rk; rw [h_stA0Prk, h_wr1]; exact cert_stA0Rk
private theorem h_stA0Cks : bs_stA0Cks = lit_stA0Cks := by unfold bs_stA0Cks bs_stA0C2; rw [h_stA0Prk, h_stA0Rk, h_wr2]; exact cert_stA0Cks
private theorem h_seed1 : bs_seed1 = lit_seed1 := by unfold bs_seed1 bs_b1; rw [h_stA0Cks]; exact cert_seed1
private theorem h_stA1Cks : bs_stA1Cks = lit_stA1Cks := by unfold bs_stA1Cks bs_b2; rw [h_stA0Cks]; exact cert_stA1Cks
private theorem h_seed2 : bs_seed2 = lit_seed2 := by unfold bs_seed2 bs_b1; rw [h_stA1Cks]; exact cert_seed2
private theorem h_stA2Cks : bs_stA2Cks = lit_stA2Cks := by unfold bs_stA2Cks bs_b2; rw [h_stA1Cks]; exact cert_stA2Cks
private theorem h_stBPrk : bs_stBPrk = lit_stBPrk := by unfold bs_stBPrk; rw [h_stA0Rk, h_dhBob]; exact cert_stBPrk
private theorem h_rkB3 : bs_rkB3 = lit_rkB3 := by unfold bs_rkB3; rw [h_stBPrk, h_wr1]; exact cert_rkB3
private theorem h_cksB3 : bs_cksB3 = lit_cksB3 := by unfold bs_cksB3 bs_stBC2; rw [h_stBPrk, h_rkB3, h_wr2]; exact cert_cksB3
private theorem h_selfAPrk : bs_selfAPrk = lit_selfAPrk := by unfold bs_selfAPrk; rw [h_stA0Rk, h_dhSelfA]; exact cert_selfAPrk
private theorem h_selfARk : bs_selfARk = lit_selfARk := by unfold bs_selfARk; rw [h_selfAPrk, h_wr1]; exact cert_selfARk
private theorem h_selfACkr : bs_selfACkr = lit_selfACkr := by unfold bs_selfACkr bs_selfAC2; rw [h_selfAPrk, h_selfARk, h_wr2]; exact cert_selfACkr
private theorem h_selfASeed : bs_selfASeed = lit_selfASeed := by unfold bs_selfASeed bs_b1; rw [h_selfACkr]; exact cert_selfASeed
private theorem h_selfACk1 : bs_selfACk1 = lit_selfACk1 := by unfold bs_selfACk1 bs_b2; rw [h_selfACkr]; exact cert_selfACk1

private theorem trMsgKeys_eq_lit {bsSalt bsSeed prk ck mk iv : HwBytes}
    (hprk : hmacSha256Fast bsSalt bsSeed = prk)
    (hck : hmacSha256Fast prk (wmkLblFast ++ [0x01#8]) = ck)
    (hmk : hmacSha256Fast prk (ck ++ (wmkLblFast ++ [0x02#8])) = mk)
    (hiv : hmacSha256Fast prk (mk ++ (wmkLblFast ++ [0x03#8])) = iv) :
    trMsgKeysCkBs bsSalt bsSeed = ck ∧ trMsgKeysMkBs bsSalt bsSeed = mk ∧ trMsgKeysIvBs bsSalt bsSeed = iv := by
  refine ⟨?_, ?_, ?_⟩
  · unfold trMsgKeysCkBs trMsgKeysPrkBs; rw [hprk, h_wmk1, hck]
  · unfold trMsgKeysMkBs trMsgKeysCkBs trMsgKeysPrkBs; rw [hprk, h_wmk1, h_wmk2, hck, hmk]
  · unfold trMsgKeysIvBs trMsgKeysMkBs trMsgKeysCkBs trMsgKeysPrkBs; rw [hprk, h_wmk1, h_wmk2, h_wmk3, hck, hmk, hiv]

private theorem h_m1_keys : bs_m1Ck = lit_tg36_ck ∧ bs_m1Mk = lit_tg36_mk ∧ bs_m1Iv = lit_tg36_iv := by
  unfold bs_m1Ck bs_m1Mk bs_m1Iv bs_salt1; rw [h_seed1]
  exact trMsgKeys_eq_lit cert_tg36_prk cert_tg36_ck cert_tg36_mk cert_tg36_iv
private theorem h_ct1 : bs_ct1 = lit_ct1 := by unfold bs_ct1 bs_pt1; rw [h_m1_keys.1, h_m1_keys.2.2]; exact cert_ct1
private theorem h_mac1 : bs_mac1 = lit_tg36_fmac.take 8 := by
  unfold bs_mac1 computeMacBs bs_wire1; rw [h_m1_keys.2.1, h_serIkA, h_serIkB, cert_tg36_fmac]
private theorem h_m1 : bs_m1 = dagBytes 106 ++ lit_tg36_fmac.take 8 := by unfold bs_m1 bs_wire1; rw [h_mac1]

private theorem h_m2_keys : bs_m2Ck = lit_tg45_ck ∧ bs_m2Mk = lit_tg45_mk ∧ bs_m2Iv = lit_tg45_iv := by
  unfold bs_m2Ck bs_m2Mk bs_m2Iv bs_salt2; rw [h_seed2]
  exact trMsgKeys_eq_lit cert_tg45_prk cert_tg45_ck cert_tg45_mk cert_tg45_iv
private theorem h_ct2 : bs_ct2 = lit_ct2 := by unfold bs_ct2 bs_pt2; rw [h_m2_keys.1, h_m2_keys.2.2]; exact cert_ct2
private theorem h_mac2 : bs_mac2 = lit_tg45_fmac.take 8 := by
  unfold bs_mac2 computeMacBs bs_wire2; rw [h_m2_keys.2.1, h_serIkA, h_serIkB, cert_tg45_fmac]
private theorem h_m2 : bs_m2 = dagBytes 121 ++ lit_tg45_fmac.take 8 := by unfold bs_m2 bs_wire2; rw [h_mac2]

@[expose] public def tgLit (base macBase : Nat) (prk ck mk iv fmac bsA bsB bsW : HwBytes) :
    List CandEntry :=
  [mkAi base prk, mkAi (base + 1) ck, mkAi (base + 2) mk, mkAi (base + 3) iv,
   mkAi macBase fmac, mkAi (macBase + 1) (fmac.take 8),
   mkNai (ck ++ (wmkLblFast ++ [0x02#8])),
   mkNai (mk ++ (wmkLblFast ++ [0x03#8])),
   mkNai (bsB ++ bsW), mkNai (bsA ++ (bsB ++ bsW))]

private theorem trialGroupCands_eq_tgLit (base macBase : Nat)
    {bsSalt bsSeed bsA bsB bsW prk ck mk iv fmac : HwBytes}
    (hprk : hmacSha256Fast bsSalt bsSeed = prk)
    (hck : hmacSha256Fast prk (wmkLblFast ++ [0x01#8]) = ck)
    (hmk : hmacSha256Fast prk (ck ++ (wmkLblFast ++ [0x02#8])) = mk)
    (hiv : hmacSha256Fast prk (mk ++ (wmkLblFast ++ [0x03#8])) = iv)
    (hfmac : hmacSha256Fast mk (bsA ++ (bsB ++ bsW)) = fmac) :
    trialGroupCands base macBase bsSalt bsSeed bsA bsB bsW =
      tgLit base macBase prk ck mk iv fmac bsA bsB bsW := by
  unfold trialGroupCands tgLit
  simp only [forceListBV8_eq, h_wmk1, h_wmk2, h_wmk3, hprk, hck, hmk, hiv, hfmac]

@[expose] public def cleanMasterCsLit : List CandEntry :=
  let serA := [0x05#8] ++ lit_ikAPk
  let serB := [0x05#8] ++ lit_ikBPk
  [mkNai bs_zero32, mkNai bs_disc, mkNai pqxdhLblFast, mkNai wrLblFast,
   mkNai wmkLblFast, mkNai spqrA2BBytes, mkNai spqrB2ABytes,
   mkNai spqrIdx1Bytes, mkNai spqrIdx2Bytes,
   mkNai (pqxdhLblFast ++ [0x01#8]), mkNai (pqxdhLblFast ++ [0x02#8]),
   mkNai (pqxdhLblFast ++ [0x03#8]), mkNai (wrLblFast ++ [0x01#8]),
   mkNai (wrLblFast ++ [0x02#8]), mkNai (wmkLblFast ++ [0x01#8]),
   mkNai (wmkLblFast ++ [0x02#8]), mkNai (wmkLblFast ++ [0x03#8])] ++
  csRands ++
  [mkAi 13 lit_ikAPk, mkAi 14 lit_ikBPk, mkAi 15 lit_spkBPk,
   mkAi 16 lit_ekPk, mkAi 17 lit_dhsAPk, mkAi 18 lit_dhsBPk,
   mkNai serA, mkNai serB,
   mkAi 19 bs_kemCt, mkAi 20 bs_kemSs,
   mkAi 21 lit_dh1, mkAi 22 lit_dh2, mkAi 23 lit_dh3,
   mkAi 24 lit_dhInit, mkAi 25 lit_dhBob, mkAi 26 lit_dhSelfA] ++
  [mkNai (lit_dh3 ++ dagBytes 71),
   mkNai (lit_dh2 ++ (lit_dh3 ++ dagBytes 71)),
   mkNai (lit_dh1 ++ (lit_dh2 ++ (lit_dh3 ++ dagBytes 71))),
   mkNai (List.replicate 32 0xff#8 ++ (lit_dh1 ++ (lit_dh2 ++ (lit_dh3 ++ dagBytes 71)))),
   mkAi 27 lit_pqPrk, mkAi 28 lit_keysRk, mkNai (lit_keysRk ++ (pqxdhLblFast ++ [0x02#8])),
   mkAi 29 lit_keysCk, mkNai (lit_keysCk ++ (pqxdhLblFast ++ [0x03#8])), mkAi 30 lit_keysPqr,
   mkAi 31 lit_stA0Prk, mkAi 32 lit_stA0Rk, mkNai (lit_stA0Rk ++ (wrLblFast ++ [0x02#8])),
   mkAi 33 lit_stA0Cks, mkNai (lit_dhsAPk ++ lit_keysRk),
   mkAi 34 lit_seed1, mkAi 35 lit_stA1Cks,
   mkAi 40 lit_ct1, mkNai bs_wire1, mkNai (dagBytes 106 ++ lit_tg36_fmac.take 8),
   mkAi 43 lit_seed2, mkAi 44 lit_stA2Cks,
   mkAi 49 lit_ct2, mkNai bs_wire2, mkNai (dagBytes 121 ++ lit_tg45_fmac.take 8),
   mkAi 52 lit_stBPrk, mkAi 53 lit_rkB3, mkNai (lit_rkB3 ++ (wrLblFast ++ [0x02#8])),
   mkAi 54 lit_cksB3,
   mkAi 55 lit_selfAPrk, mkAi 56 lit_selfARk, mkNai (lit_selfARk ++ (wrLblFast ++ [0x02#8])),
   mkAi 57 lit_selfACkr, mkAi 58 lit_selfASeed, mkAi 59 lit_selfACk1] ++
  (concatPrefixesCands [bs_b1, bs_b1, bs_b1, bs_b1, bs_b1, bs_b0, aliceUtf8Fast, bs_b0, bs_b0] bs_ikASk ++
   concatPrefixesCands [bs_b1, bs_b1, bs_b1, bs_b0, bobUtf8Fast, bs_b0, bs_b0] bs_ikBSk ++
   concatPrefixesCands [bs_b1, bs_b1, bs_b1, bs_b0, bobUtf8Fast, bs_b0, bs_b1] bs_spkBSk ++
   concatPrefixesCands [bs_b1, bs_b1, bs_b1, bs_b0, bobUtf8Fast, bs_b1, bs_b0] bs_pqskB) ++
  (tgLit 36 41 lit_tg36_prk lit_tg36_ck lit_tg36_mk lit_tg36_iv lit_tg36_fmac serA serB (dagBytes 106) ++
   tgLit 45 50 lit_tg45_prk lit_tg45_ck lit_tg45_mk lit_tg45_iv lit_tg45_fmac serA serB (dagBytes 121) ++
   tgLit 60 64 lit_tg60_prk lit_tg60_ck lit_tg60_mk lit_tg60_iv lit_tg60_fmac serA serB (dagBytes 121) ++
   tgLit 66 70 lit_tg66_prk lit_tg66_ck lit_tg66_mk lit_tg66_iv lit_tg66_fmac serA serB (dagBytes 121) ++
   tgLit 72 76 lit_tg72_prk lit_tg72_ck lit_tg72_mk lit_tg72_iv lit_tg72_fmac serB serA (dagBytes 106) ++
   tgLit 78 82 lit_tg78_prk lit_tg78_ck lit_tg78_mk lit_tg78_iv lit_tg78_fmac serB serA (dagBytes 106) ++
   tgLit 84 88 lit_tg84_prk lit_tg84_ck lit_tg84_mk lit_tg84_iv lit_tg84_fmac serB serA (dagBytes 106) ++
   tgLit 90 94 lit_tg90_prk lit_tg90_ck lit_tg90_mk lit_tg90_iv lit_tg90_fmac serA serB (dagBytes 106) ++
   tgLit 96 100 lit_tg96_prk lit_tg96_ck lit_tg96_mk lit_tg96_iv lit_tg96_fmac serA serB (dagBytes 106))

public theorem cleanMasterCs_eq_lit : cleanMasterCs = cleanMasterCsLit := by
  have mkTg : ∀ base macBase (bsSalt bsW : HwBytes) {bsSeed bsA bsB s0 sd0 a0 b0 w0 prk ck mk iv fmac : HwBytes},
      bsSalt = s0 → bsSeed = sd0 → bsA = a0 → bsB = b0 → bsW = w0 →
      hmacSha256Fast s0 sd0 = prk → hmacSha256Fast prk (wmkLblFast ++ [0x01#8]) = ck →
      hmacSha256Fast prk (ck ++ (wmkLblFast ++ [0x02#8])) = mk →
      hmacSha256Fast prk (mk ++ (wmkLblFast ++ [0x03#8])) = iv →
      hmacSha256Fast mk (a0 ++ (b0 ++ w0)) = fmac →
      trialGroupCands base macBase bsSalt bsSeed bsA bsB bsW = tgLit base macBase prk ck mk iv fmac a0 b0 w0 := by
    intro base macBase _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2 h3 h4 h5
    subst h1 h2 h3 h4 h5; exact trialGroupCands_eq_tgLit base macBase
  unfold cleanMasterCs cleanMasterCsLit csLits csSecrets
    secIkAPrefixesBs secIkBPrefixesBs secSpkBPrefixesBs secPqskBPrefixesBs
    csPksAndKem csPqxdhAndChains csTrials
  dsimp only
  simp only [bs_pqIkm1, bs_pqIkm2, bs_pqIkm3, bs_keysC2, bs_keysC3, bs_stA0C2, bs_stA0Sid, bs_stBC2, bs_selfAC2]
  rw [mkTg 36 41 bs_salt1 bs_wire1 rfl h_seed1 h_serIkA h_serIkB rfl cert_tg36_prk cert_tg36_ck cert_tg36_mk cert_tg36_iv cert_tg36_fmac,
      mkTg 45 50 bs_salt2 bs_wire2 rfl h_seed2 h_serIkA h_serIkB rfl cert_tg45_prk cert_tg45_ck cert_tg45_mk cert_tg45_iv cert_tg45_fmac,
      mkTg 60 64 bs_zero32 bs_wire2 rfl h_seed2 h_serIkA h_serIkB rfl cert_tg60_prk cert_tg60_ck cert_tg60_mk cert_tg60_iv cert_tg60_fmac,
      mkTg 66 70 bs_salt1 bs_wire2 rfl h_seed2 h_serIkA h_serIkB rfl cert_tg66_prk cert_tg66_ck cert_tg66_mk cert_tg66_iv cert_tg66_fmac,
      mkTg 72 76 bs_zero32 bs_wire1 rfl h_selfASeed h_serIkB h_serIkA rfl cert_tg72_prk cert_tg72_ck cert_tg72_mk cert_tg72_iv cert_tg72_fmac,
      mkTg 78 82 bs_salt1 bs_wire1 rfl h_selfASeed h_serIkB h_serIkA rfl cert_tg78_prk cert_tg78_ck cert_tg78_mk cert_tg78_iv cert_tg78_fmac,
      mkTg 84 88 bs_salt2 bs_wire1 rfl h_selfASeed h_serIkB h_serIkA rfl cert_tg84_prk cert_tg84_ck cert_tg84_mk cert_tg84_iv cert_tg84_fmac,
      mkTg 90 94 bs_zero32 bs_wire1 rfl h_seed1 h_serIkA h_serIkB rfl cert_tg90_prk cert_tg90_ck cert_tg90_mk cert_tg90_iv cert_tg90_fmac,
      mkTg 96 100 bs_salt2 bs_wire1 rfl h_seed1 h_serIkA h_serIkB rfl cert_tg96_prk cert_tg96_ck cert_tg96_mk cert_tg96_iv cert_tg96_fmac,
      pqxdhLabelBytes_eq_fast, whisperRatchetBytes_eq_fast, whisperMessageKeysBytes_eq_fast,
      aliceUtf8Bytes_eq_fast, bobUtf8Bytes_eq_fast,
      h_pq1, h_pq2, h_pq3, h_wr1, h_wr2, h_wmk1, h_wmk2, h_wmk3,
      h_ikAPk, h_ikBPk, h_spkBPk, h_ekPk, h_dhsAPk, h_dhsBPk, h_serIkA, h_serIkB,
      h_dh1, h_dh2, h_dh3, h_dhInit, h_dhBob, h_dhSelfA, h_pqIkm,
      h_pqPrk, h_keysRk, h_keysCk, h_keysPqr, h_stA0Prk, h_stA0Rk, h_stA0Cks,
      h_seed1, h_stA1Cks, h_ct1, h_m1, h_seed2, h_stA2Cks, h_ct2, h_m2,
      h_stBPrk, h_rkB3, h_cksB3, h_selfAPrk, h_selfARk, h_selfACkr, h_selfASeed, h_selfACk1]
  rfl

public theorem masterCandOk_cleanMasterCs : masterCandOk cleanMasterCs = true := by
  rw [cleanMasterCs_eq_lit]; decide +kernel

private theorem computeTrMacFast_eq_lit {bsSalt bsSeed bsA bsB bsW prk ck mk fmac : HwBytes}
    (hprk : hmacSha256Fast bsSalt bsSeed = prk)
    (hck : hmacSha256Fast prk (wmkLblFast ++ [0x01#8]) = ck)
    (hmk : hmacSha256Fast prk (ck ++ (wmkLblFast ++ [0x02#8])) = mk)
    (hfmac : hmacSha256Fast mk (bsA ++ (bsB ++ bsW)) = fmac) :
    computeTrMacFast bsSalt bsSeed bsA bsB bsW = fmac.take 8 := by
  rw [computeTrMacFast_eq_fast]; unfold computeTrMacFast' hkdfBlock2Fast hkdfBlock1Fast
  simp only [forceListBV8_eq, hprk, hck, hmk, hfmac]

private theorem allCleanBytePins_props :
    bs_spkBPk = dagBytes 33 ∧ bs_ekPk = dagBytes 68 ∧ bs_dhsAPk = dagBytes 73 ∧
    bs_serIkA = dagBytes 28 ∧ bs_serIkB = dagBytes 31 ∧
    bs_m1Ck.length = 32 ∧ 16 ≤ bs_m1Iv.length ∧ bs_ct1 = dagBytes 105 ∧
    trWireBytes cleanAddrBs DY.TrWire.canonicalVariation
      { version := messageVersion.toNat, ratchetKey := dagBytes 73,
        counter := 0, previousCounter := 0, ciphertext := dagBytes 105 }
      (dagBytes 22) = dagBytes 106 ∧
    bs_mac1 = dagBytes 110 ∧ bs_m1 = dagBytes 111 ∧
    bs_m2Ck.length = 32 ∧ 16 ≤ bs_m2Iv.length ∧ bs_ct2 = dagBytes 120 ∧
    trWireBytes cleanAddrBs DY.TrWire.canonicalVariation
      { version := messageVersion.toNat, ratchetKey := dagBytes 73,
        counter := 1, previousCounter := 0, ciphertext := dagBytes 120 }
      (dagBytes 24) = dagBytes 121 ∧
    bs_mac2 = dagBytes 125 ∧ bs_m2 = dagBytes 126 ∧
    computeTrMacFast bs_zero32 bs_selfASeed (dagBytes 31) (dagBytes 28) (dagBytes 106) ≠ dagBytes 110 ∧
    computeTrMacFast (dagBytes 21) bs_selfASeed (dagBytes 31) (dagBytes 28) (dagBytes 106) ≠ dagBytes 110 ∧
    computeTrMacFast (dagBytes 23) bs_selfASeed (dagBytes 31) (dagBytes 28) (dagBytes 106) ≠ dagBytes 110 ∧
    computeTrMacFast lit_saltB2A1 bs_selfASeed (dagBytes 31) (dagBytes 28) (dagBytes 106) ≠ dagBytes 110 ∧
    computeTrMacFast bs_zero32 bs_seed1 (dagBytes 28) (dagBytes 31) (dagBytes 106) ≠ dagBytes 110 := by
  refine ⟨cert_spkBPk.trans lit_spkBPk_eq_dag, cert_ekPk.trans lit_ekPk_eq_dag,
    cert_dhsAPk.trans lit_dhsAPk_eq_dag, h_serIkA.trans lit_serIkA_eq_dag, h_serIkB.trans lit_serIkB_eq_dag,
    by rw [h_m1_keys.1]; exact lit_m1Ck_len, by rw [h_m1_keys.2.2]; exact lit_m1Iv_len,
    h_ct1.trans lit_ct1_eq_dag, cert_trWire_ev1, h_mac1.trans lit_mac1_eq_dag, h_m1.trans lit_m1_eq_dag,
    by rw [h_m2_keys.1]; exact lit_m2Ck_len, by rw [h_m2_keys.2.2]; exact lit_m2Iv_len,
    h_ct2.trans lit_ct2_eq_dag, cert_trWire_ev2, h_mac2.trans lit_mac2_eq_dag, h_m2.trans lit_m2_eq_dag,
    ?_, ?_, ?_, ?_, ?_⟩
  · unfold bs_zero32; rw [h_selfASeed, ← lit_serIkB_eq_dag, ← lit_serIkA_eq_dag,
      computeTrMacFast_eq_lit cert_tg72_prk cert_tg72_ck cert_tg72_mk cert_tg72_fmac]; exact lit_tg72_mac_ne
  · rw [h_selfASeed, ← lit_serIkB_eq_dag, ← lit_serIkA_eq_dag,
      computeTrMacFast_eq_lit cert_tg78_prk cert_tg78_ck cert_tg78_mk cert_tg78_fmac]; exact lit_tg78_mac_ne
  · rw [h_selfASeed, ← lit_serIkB_eq_dag, ← lit_serIkA_eq_dag,
      computeTrMacFast_eq_lit cert_tg84_prk cert_tg84_ck cert_tg84_mk cert_tg84_fmac]; exact lit_tg84_mac_ne
  · rw [computeTrMacFast_eq_fast, h_selfASeed]; exact cert_mac_ne_saltB2A1
  · unfold bs_zero32; rw [h_seed1, ← lit_serIkA_eq_dag, ← lit_serIkB_eq_dag,
      computeTrMacFast_eq_lit cert_tg90_prk cert_tg90_ck cert_tg90_mk cert_tg90_fmac]; exact lit_tg90_mac_ne

private theorem h_spqrA0 : bs_spqrA0 = lit_spqrA0 := by unfold bs_spqrA0; rw [h_keysPqr]; exact cert_spqr_init_a0
private theorem h_spqrB0 : bs_spqrB0 = lit_spqrB0 := by unfold bs_spqrB0; rw [h_keysPqr]; exact cert_spqr_init_b0
private theorem h_spqrA1 : bs_spqrA1 = lit_spqrA1 := rfl
private theorem h_spqrA2 : bs_spqrA2 = lit_spqrA2 := by unfold bs_spqrA2 spqrSendStateFast bs_coins2; rw [h_spqrA1, cert_spqr_send2_eval]
private theorem h_spqrB3 : bs_spqrB3 = lit_spqrB3 := by unfold bs_spqrB3 bs_pqm2; rw [h_spqrB0]; exact cert_spqr_recv_b0_state
private theorem h_spqrB4 : bs_spqrB4 = lit_spqrB4 := by unfold bs_spqrB4 spqrRecvStateFast bs_pqm1; rw [h_spqrB3, cert_spqr_recv_b3_eval]

private theorem allSpqrChecks_props :
    Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.realSpqrSendState bs_spqrA0 bs_coins1 = bs_spqrA1 ∧
    DY.Libsignal.Composed.Refinement.spqrKeyBytes (spqrChainKeyFast bs_keysPqr spqrA2BBytes spqrIdx1Bytes) = bs_salt1 ∧
    Symbolic.BugInjection.Proofs.RealPrims.SpqrEval.realSpqrSendMsg bs_spqrA0 bs_coins1 = bs_pqm1 ∧
    spqrSendFuelOk defaultKyberFuel bs_spqrA1 bs_coins2 = true ∧
    DY.Libsignal.Composed.Refinement.spqrKeyBytes (spqrSendKeyFast defaultKyberFuel bs_spqrA1 bs_coins2) = bs_salt2 ∧
    spqrSendMsgFast defaultKyberFuel bs_spqrA1 bs_coins2 = bs_pqm2 ∧
    DY.Libsignal.Composed.Refinement.spqrKeyBytes (spqrChainKeyFast bs_keysPqr spqrA2BBytes spqrIdx2Bytes) = bs_salt2 ∧
    spqrRecvFuelOk defaultKyberFuel bs_spqrB0 bs_pqm2 = true ∧
    spqrRecvFuelOk defaultKyberFuel bs_spqrB3 bs_pqm1 = true ∧
    spqrRecvFuelOk defaultKyberFuel bs_spqrA0 bs_pqm1 = true ∧
    DY.Libsignal.Composed.Refinement.spqrKeyBytes (spqrRecvKeyFast defaultKyberFuel bs_spqrA0 bs_pqm1) = lit_saltB2A1 ∧
    spqrRecvFuelOk defaultKyberFuel bs_spqrA1 bs_pqm1 = true ∧
    DY.Libsignal.Composed.Refinement.spqrKeyBytes (spqrRecvKeyFast defaultKyberFuel bs_spqrA1 bs_pqm1) = lit_saltB2A1 ∧
    spqrRecvFuelOk defaultKyberFuel bs_spqrA2 bs_pqm1 = true ∧
    DY.Libsignal.Composed.Refinement.spqrKeyBytes (spqrRecvKeyFast defaultKyberFuel bs_spqrA2 bs_pqm1) = lit_saltB2A1 ∧
    DY.Libsignal.Composed.Refinement.spqrKeyBytes (spqrRecvKeyFast defaultKyberFuel bs_spqrB3 bs_pqm1) = bs_salt1 ∧
    spqrRecvFuelOk defaultKyberFuel bs_spqrB4 bs_pqm1 = true ∧
    (DY.Libsignal.Composed.Refinement.spqrKeyBytes (spqrRecvKeyFast defaultKyberFuel bs_spqrB4 bs_pqm1) = bs_salt1 ∨
     DY.Libsignal.Composed.Refinement.spqrKeyBytes (spqrRecvKeyFast defaultKyberFuel bs_spqrB4 bs_pqm1) = bs_zero32) := by
  refine ⟨by unfold bs_coins1 bs_spqrA1; rw [h_spqrA0]; exact realSpqrSendState_a0_eq,
          by unfold bs_salt1; rw [h_keysPqr]; exact cert_spqr_ck1,
          by unfold bs_coins1 bs_pqm1; rw [h_spqrA0]; exact realSpqrSendMsg_a0_eq,
          by unfold bs_coins2; rw [h_spqrA1]; exact cert_spqr_send2_fuel,
          by unfold spqrSendKeyFast bs_coins2 bs_salt2; rw [h_spqrA1, cert_spqr_send2_eval]; exact cert_spqr_k2_eq,
          by unfold spqrSendMsgFast bs_coins2 bs_pqm2; rw [h_spqrA1, cert_spqr_send2_eval],
          by unfold bs_salt2; rw [h_keysPqr]; exact cert_spqr_ck2,
          by unfold bs_pqm2; rw [h_spqrB0]; exact cert_spqr_recv_b0_fuel,
          by unfold bs_pqm1; rw [h_spqrB3]; exact cert_spqr_recv_b3_fuel,
          by unfold bs_pqm1; rw [h_spqrA0]; exact cert_spqr_recv_a0_fuel,
          by unfold bs_pqm1; rw [h_spqrA0]; exact cert_spqr_recv_a0_key,
          by unfold bs_pqm1; rw [h_spqrA1]; exact cert_spqr_recv_a1_fuel,
          by unfold bs_pqm1; rw [h_spqrA1]; exact cert_spqr_recv_a1_key,
          by unfold bs_pqm1; rw [h_spqrA2]; exact cert_spqr_recv_a2_fuel,
          by unfold bs_pqm1; rw [h_spqrA2]; exact cert_spqr_recv_a2_key,
          by unfold spqrRecvKeyFast bs_pqm1 bs_salt1; rw [h_spqrB3, cert_spqr_recv_b3_eval]; exact cert_spqr_kb4_eq,
          by unfold bs_pqm1; rw [h_spqrB4]; exact cert_spqr_recv_b4_fuel,
          Or.inr (by unfold bs_pqm1 bs_zero32; rw [h_spqrB4]; exact cert_spqr_recv_b4_key)⟩

-- Symbolic tag lookup table (`1..101`) matching every `ai = true` tag above
public noncomputable def trialGroupTagTerm (salt seed a b w : DY.Bytes) (off : Nat) : DY.Bytes :=
  let prk := DY.KdfExtract.kdfExtract salt seed
  let ck := DY.KdfExtract.kdfExtract prk (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 1))
  let mk := DY.KdfExtract.kdfExtract prk (DY.Concat.concat ck (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 2)))
  let iv := DY.KdfExtract.kdfExtract prk (DY.Concat.concat mk (DY.Concat.concat (lit "WhisperMessageKeys") (litByte 3)))
  let fmac := DY.KdfExtract.kdfExtract mk (DY.Concat.concat a (DY.Concat.concat b w))
  match off with
  | 0 => prk | 1 => ck | 2 => mk | 3 => iv | 4 => fmac | _ => DY.Trunc.trunc8 fmac

public noncomputable def cleanTagTerm (tag : Nat) : DY.Bytes :=
  let dh1 := DY.X25519.agree spkBPkClean ikASkClean
  let dh2 := DY.X25519.agree ikBPkClean (randTerm 22 32)
  let dh3 := DY.X25519.agree spkBPkClean (randTerm 22 32)
  let kemSs := (DY.PQKem.kemEncap pqpkBClean (randTerm 23 32)).2
  let pqIkm := DY.Concat.concat dagT_6 (DY.Concat.concat dh1 (DY.Concat.concat dh2 (DY.Concat.concat dh3 kemSs)))
  let pqPrk := DY.KdfExtract.kdfExtract dagT_7 pqIkm
  let keysRk := DY.KdfExtract.kdfExtract pqPrk (DY.Concat.concat dagT_8 (litByte 1))
  let keysCk := DY.KdfExtract.kdfExtract pqPrk (DY.Concat.concat keysRk (DY.Concat.concat dagT_8 (litByte 2)))
  let keysPqr := DY.KdfExtract.kdfExtract pqPrk (DY.Concat.concat keysCk (DY.Concat.concat dagT_8 (litByte 3)))
  let dhInit := DY.X25519.agree spkBPkClean (randTerm 24 32)
  let stA0Prk := DY.KdfExtract.kdfExtract keysRk dhInit
  let stA0Rk := DY.KdfExtract.kdfExtract stA0Prk (DY.Concat.concat (lit "WhisperRatchet") (litByte 1))
  let stA0Cks := DY.KdfExtract.kdfExtract stA0Prk (DY.Concat.concat stA0Rk (DY.Concat.concat (lit "WhisperRatchet") (litByte 2)))
  let seed1 := (kdfCk stA0Clean.cks).2
  let seed2 := (kdfCk (stA1Clean 64).cks).2
  let dhBob := DY.X25519.agree (DY.DiffieHellman.dhPk (randTerm 24 32)) dhsBClean
  let stBPrk := DY.KdfExtract.kdfExtract stA0Clean.rk dhBob
  let rkB3 := DY.KdfExtract.kdfExtract stBPrk (DY.Concat.concat (lit "WhisperRatchet") (litByte 1))
  let cksB3 := DY.KdfExtract.kdfExtract stBPrk (DY.Concat.concat rkB3 (DY.Concat.concat (lit "WhisperRatchet") (litByte 2)))
  let dhSelfA := DY.X25519.agree (DY.DiffieHellman.dhPk (randTerm 24 32)) (randTerm 24 32)
  let selfAPrk := DY.KdfExtract.kdfExtract stA0Clean.rk dhSelfA
  let selfARk := DY.KdfExtract.kdfExtract selfAPrk (DY.Concat.concat (lit "WhisperRatchet") (litByte 1))
  let selfACkr := DY.KdfExtract.kdfExtract selfAPrk (DY.Concat.concat selfARk (DY.Concat.concat (lit "WhisperRatchet") (litByte 2)))
  let selfASeed := (kdfCk selfACkr).2
  match tag with
  | 1 => randTerm 0 32 | 2 => randTerm 5 32 | 3 => randTerm 10 32 | 4 => randTerm 16 64
  | 5 => randTerm 22 32 | 6 => randTerm 23 32 | 7 => randTerm 24 32 | 8 => randTerm 32 64
  | 9 => randTerm 39 64 | 10 => randTerm 45 32 | 11 => randTerm 31 32 | 12 => randTerm 38 32
  | 13 => DY.DiffieHellman.dhPk (randTerm 0 32) | 14 => DY.DiffieHellman.dhPk (randTerm 5 32)
  | 15 => DY.DiffieHellman.dhPk (randTerm 10 32) | 16 => DY.DiffieHellman.dhPk (randTerm 22 32)
  | 17 => DY.DiffieHellman.dhPk (randTerm 24 32) | 18 => DY.DiffieHellman.dhPk (randTerm 45 32)
  | 19 => (DY.PQKem.kemEncap pqpkBClean (randTerm 23 32)).1 | 20 => kemSs
  | 21 => dh1 | 22 => dh2 | 23 => dh3 | 24 => dhInit | 25 => dhBob | 26 => dhSelfA
  | 27 => pqPrk | 28 => keysRk | 29 => keysCk | 30 => keysPqr
  | 31 => stA0Prk | 32 => stA0Rk | 33 => stA0Cks | 34 => seed1 | 35 => (stA1Clean 64).cks
  | 40 => (msg1Clean 64).ciphertext | 43 => seed2 | 44 => (stA2Clean 64 64).cks
  | 49 => (msg2Clean 64 64).ciphertext | 52 => stBPrk | 53 => rkB3 | 54 => cksB3
  | 55 => selfAPrk | 56 => selfARk | 57 => selfACkr | 58 => selfASeed | 59 => (kdfCk selfACkr).1
  | _ =>
    if 36 ≤ tag ∧ tag < 40 then trialGroupTagTerm (salt1Clean 64) seed1 stA0Clean.myIk stA0Clean.peerIk (msg1Clean 64).wire (tag - 36)
    else if tag = 41 ∨ tag = 42 then trialGroupTagTerm (salt1Clean 64) seed1 stA0Clean.myIk stA0Clean.peerIk (msg1Clean 64).wire (tag - 37)
    else if 45 ≤ tag ∧ tag < 49 then trialGroupTagTerm (salt2Clean 64 64) seed2 stA0Clean.myIk stA0Clean.peerIk (msg2Clean 64 64).wire (tag - 45)
    else if tag = 50 ∨ tag = 51 then trialGroupTagTerm (salt2Clean 64 64) seed2 stA0Clean.myIk stA0Clean.peerIk (msg2Clean 64 64).wire (tag - 46)
    else if 60 ≤ tag ∧ tag < 66 then trialGroupTagTerm DY.Spqr.zeroKey seed2 stA0Clean.myIk stA0Clean.peerIk (msg2Clean 64 64).wire (tag - 60)
    else if 66 ≤ tag ∧ tag < 72 then trialGroupTagTerm (salt1Clean 64) seed2 stA0Clean.myIk stA0Clean.peerIk (msg2Clean 64 64).wire (tag - 66)
    else if 72 ≤ tag ∧ tag < 78 then trialGroupTagTerm DY.Spqr.zeroKey selfASeed stA0Clean.peerIk stA0Clean.myIk (msg1Clean 64).wire (tag - 72)
    else if 78 ≤ tag ∧ tag < 84 then trialGroupTagTerm (salt1Clean 64) selfASeed stA0Clean.peerIk stA0Clean.myIk (msg1Clean 64).wire (tag - 78)
    else if 84 ≤ tag ∧ tag < 90 then trialGroupTagTerm (salt2Clean 64 64) selfASeed stA0Clean.peerIk stA0Clean.myIk (msg1Clean 64).wire (tag - 84)
    else if 90 ≤ tag ∧ tag < 96 then trialGroupTagTerm DY.Spqr.zeroKey seed1 stA0Clean.myIk stA0Clean.peerIk (msg1Clean 64).wire (tag - 90)
    else if 96 ≤ tag ∧ tag < 102 then trialGroupTagTerm (salt2Clean 64 64) seed1 stA0Clean.myIk stA0Clean.peerIk (msg1Clean 64).wire (tag - 96)
    else DY.Spqr.zeroKey

public noncomputable def cleanShapeFn (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (tag : Nat) : DY.Bytes :=
  (gamma' interp S (gClean g) (cleanTagTerm tag)).shape

public theorem cleanShapeFn_dhPk_eq (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) :
    cleanShapeFn interp S g 13 =
      (gamma' interp S (gClean g) (DY.DiffieHellman.dhPk (randTerm 0 32))).shape ∧
    cleanShapeFn interp S g 14 =
      (gamma' interp S (gClean g) (DY.DiffieHellman.dhPk (randTerm 5 32))).shape ∧
    cleanShapeFn interp S g 15 =
      (gamma' interp S (gClean g) (DY.DiffieHellman.dhPk (randTerm 10 32))).shape ∧
    cleanShapeFn interp S g 16 =
      (gamma' interp S (gClean g) (DY.DiffieHellman.dhPk (randTerm 22 32))).shape ∧
    cleanShapeFn interp S g 17 =
      (gamma' interp S (gClean g) (DY.DiffieHellman.dhPk (randTerm 24 32))).shape ∧
    cleanShapeFn interp S g 18 =
      (gamma' interp S (gClean g) (DY.DiffieHellman.dhPk (randTerm 45 32))).shape :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

public abbrev SafeAndBytes (interp : ExternInterpretation) (S : OpaqueSymbolSemantics) (g : Ghost)
    (pts : List DY.Bytes) (master : List CandEntry) (bs : HwBytes) (t : DY.Bytes) : Prop :=
  Symbolic.BugInjection.Proofs.Common.RealSafeMemoKit.SafeAndBytes interp S (gClean g) pts
    (cleanShapeFn interp S g) master bs t

public theorem sab_congr_bs {interp : ExternInterpretation} {S : OpaqueSymbolSemantics}
    {g : Ghost} {pts : List DY.Bytes} {master : List CandEntry} {bs₁ bs₂ : HwBytes} {t : DY.Bytes}
    (h : SafeAndBytes interp S g pts master bs₁ t) (heq : bs₁ = bs₂) :
    SafeAndBytes interp S g pts master bs₂ t :=
  Symbolic.BugInjection.Proofs.Common.RealSafeMemoKit.sab_congr_bs h heq

open Symbolic.BugInjection.Proofs.Common.RealSafeMemoKit
  (gamma_spqrRecvKey_of_sab sab_agree sab_concat sab_concatPrefixes sab_congr_term sab_dhPk sab_kdf
   sab_kemPk sab_lit sab_lit_short sab_rand sab_spqrChainKey sab_spqrInit sab_spqrRecvState
   sab_spqrSendKey sab_spqrSendMsg sab_spqrSendMsg_direct sab_spqrSendState
   sab_spqrSendState_direct sab_symEnc sab_trWire sab_trunc8)

private abbrev sab_kemEncap :=
  @Symbolic.BugInjection.Proofs.Common.RealSafeMemoKit.sab_kemEncap_bounded

local macro "in_master" : tactic =>
  `(tactic| simp only [cleanMasterCs, csLits, csRands, csPksAndKem, csPqxdhAndChains, csSecrets, csTrials,
    List.mem_append, List.mem_cons, true_or, or_true])

private theorem mem_csSecrets_0 {c : CandEntry} (hc : c ∈ concatPrefixesCands secIkAPrefixesBs bs_ikASk) : c ∈ cleanMasterCs := by
  unfold cleanMasterCs csSecrets; simp only [List.mem_append, hc, true_or, or_true]
private theorem mem_csSecrets_1 {c : CandEntry} (hc : c ∈ concatPrefixesCands secIkBPrefixesBs bs_ikBSk) : c ∈ cleanMasterCs := by
  unfold cleanMasterCs csSecrets; simp only [List.mem_append, hc, true_or, or_true]
private theorem mem_csSecrets_2 {c : CandEntry} (hc : c ∈ concatPrefixesCands secSpkBPrefixesBs bs_spkBSk) : c ∈ cleanMasterCs := by
  unfold cleanMasterCs csSecrets; simp only [List.mem_append, hc, true_or, or_true]
private theorem mem_csSecrets_3 {c : CandEntry} (hc : c ∈ concatPrefixesCands secPqskBPrefixesBs bs_pqskB) : c ∈ cleanMasterCs := by
  unfold cleanMasterCs csSecrets; simp only [List.mem_append, hc, true_or, or_true]

public theorem mem_tg36 {c : CandEntry} (hc : c ∈ trialGroupCands 36 41 bs_salt1 bs_seed1 bs_serIkA bs_serIkB bs_wire1) : c ∈ cleanMasterCs := by
  unfold cleanMasterCs csTrials; simp only [List.mem_append, hc, true_or, or_true]
public theorem mem_tg45 {c : CandEntry} (hc : c ∈ trialGroupCands 45 50 bs_salt2 bs_seed2 bs_serIkA bs_serIkB bs_wire2) : c ∈ cleanMasterCs := by
  unfold cleanMasterCs csTrials; simp only [List.mem_append, hc, true_or, or_true]
public theorem mem_tg60 {c : CandEntry} (hc : c ∈ trialGroupCands 60 64 bs_zero32 bs_seed2 bs_serIkA bs_serIkB bs_wire2) : c ∈ cleanMasterCs := by
  unfold cleanMasterCs csTrials; simp only [List.mem_append, hc, true_or, or_true]
public theorem mem_tg66 {c : CandEntry} (hc : c ∈ trialGroupCands 66 70 bs_salt1 bs_seed2 bs_serIkA bs_serIkB bs_wire2) : c ∈ cleanMasterCs := by
  unfold cleanMasterCs csTrials; simp only [List.mem_append, hc, true_or, or_true]
public theorem mem_tg72 {c : CandEntry} (hc : c ∈ trialGroupCands 72 76 bs_zero32 bs_selfASeed bs_serIkB bs_serIkA bs_wire1) : c ∈ cleanMasterCs := by
  unfold cleanMasterCs csTrials; simp only [List.mem_append, hc, true_or, or_true]
public theorem mem_tg78 {c : CandEntry} (hc : c ∈ trialGroupCands 78 82 bs_salt1 bs_selfASeed bs_serIkB bs_serIkA bs_wire1) : c ∈ cleanMasterCs := by
  unfold cleanMasterCs csTrials; simp only [List.mem_append, hc, true_or, or_true]
public theorem mem_tg84 {c : CandEntry} (hc : c ∈ trialGroupCands 84 88 bs_salt2 bs_selfASeed bs_serIkB bs_serIkA bs_wire1) : c ∈ cleanMasterCs := by
  unfold cleanMasterCs csTrials; simp only [List.mem_append, hc, true_or, or_true]
public theorem mem_tg90 {c : CandEntry} (hc : c ∈ trialGroupCands 90 94 bs_zero32 bs_seed1 bs_serIkA bs_serIkB bs_wire1) : c ∈ cleanMasterCs := by
  unfold cleanMasterCs csTrials; simp only [List.mem_append, hc, true_or, or_true]
public theorem mem_tg96 {c : CandEntry} (hc : c ∈ trialGroupCands 96 100 bs_salt2 bs_seed1 bs_serIkA bs_serIkB bs_wire1) : c ∈ cleanMasterCs := by
  unfold cleanMasterCs csTrials; simp only [List.mem_append, hc, true_or, or_true]

private theorem trialGroupCands_mem_expanded {base macBase : Nat} {bsSalt bsSeed bsA bsB bsW : HwBytes}
    (hsub : ∀ c ∈ trialGroupCands base macBase bsSalt bsSeed bsA bsB bsW, c ∈ cleanMasterCs) :
    ∀ c ∈ [mkAi base (trMsgKeysPrkBs bsSalt bsSeed),
           mkAi (base + 1) (trMsgKeysCkBs bsSalt bsSeed),
           mkAi (base + 2) (trMsgKeysMkBs bsSalt bsSeed),
           mkAi (base + 3) (trMsgKeysIvBs bsSalt bsSeed),
           mkAi macBase (hmacSha256Fast (trMsgKeysMkBs bsSalt bsSeed) (bsA ++ (bsB ++ bsW))),
           mkAi (macBase + 1) (computeMacBs (trMsgKeysMkBs bsSalt bsSeed) bsA bsB bsW),
           mkNai (trMsgKeysCkBs bsSalt bsSeed ++ bs_wmk2),
           mkNai (trMsgKeysMkBs bsSalt bsSeed ++ bs_wmk3),
           mkNai (bsB ++ bsW), mkNai (bsA ++ (bsB ++ bsW))], c ∈ cleanMasterCs := by
  intro c hc; apply hsub
  simp only [trMsgKeysIvBs, trMsgKeysMkBs, trMsgKeysCkBs, trMsgKeysPrkBs, computeMacBs] at hc
  unfold trialGroupCands; simpa only [forceListBV8_eq] using hc

private theorem sab_trMsgKeys {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes} (hReal : RealPrimsMatch interp)
    {base macBase : Nat} {bsSalt bsSeed bsA bsB bsW : HwBytes} {salt seed a b w : DY.Bytes}
    (hsalt : SafeAndBytes interp S g pts cleanMasterCs bsSalt salt)
    (hseed : SafeAndBytes interp S g pts cleanMasterCs bsSeed seed)
    (ht0 : cleanTagTerm base = trialGroupTagTerm salt seed a b w 0)
    (ht1 : cleanTagTerm (base + 1) = trialGroupTagTerm salt seed a b w 1)
    (ht2 : cleanTagTerm (base + 2) = trialGroupTagTerm salt seed a b w 2)
    (ht3 : cleanTagTerm (base + 3) = trialGroupTagTerm salt seed a b w 3)
    (hsub : ∀ c ∈ trialGroupCands base macBase bsSalt bsSeed bsA bsB bsW, c ∈ cleanMasterCs) :
    SafeAndBytes interp S g pts cleanMasterCs (trMsgKeysCkBs bsSalt bsSeed) (trMsgKeys salt seed).cipherKey ∧
    SafeAndBytes interp S g pts cleanMasterCs (trMsgKeysMkBs bsSalt bsSeed) (trMsgKeys salt seed).macKey ∧
    SafeAndBytes interp S g pts cleanMasterCs (trMsgKeysIvBs bsSalt bsSeed) (trMsgKeys salt seed).iv := by
  have hsub' := trialGroupCands_mem_expanded hsub
  have hLbl : SafeAndBytes interp S g pts cleanMasterCs whisperMessageKeysBytes (lit "WhisperMessageKeys") :=
    sab_lit rfl (by in_master)
  have hb1 : SafeAndBytes interp S g pts cleanMasterCs bs_b1 (litByte 1) := sab_lit_short (by decide) rfl
  have hb2 : SafeAndBytes interp S g pts cleanMasterCs bs_b2 (litByte 2) := sab_lit_short (by decide) rfl
  have hb3 : SafeAndBytes interp S g pts cleanMasterCs bs_b3 (litByte 3) := sab_lit_short (by decide) rfl
  have hw1 := sab_concat bs_wmk1 hLbl hb1 (by in_master)
  have hw2 := sab_concat bs_wmk2 hLbl hb2 (by in_master)
  have hw3 := sab_concat bs_wmk3 hLbl hb3 (by in_master)
  unfold trMsgKeys hkdfBlock1 hkdfBlock2 hkdfBlock3 hmac; dsimp only
  have hprk := sab_kdf (trMsgKeysPrkBs bsSalt bsSeed) hReal (tag := base) hsalt hseed
    (fun _ => by unfold cleanShapeFn; rw [ht0]; rfl) (hsub' _ (by simp))
  have hck := sab_kdf (trMsgKeysCkBs bsSalt bsSeed) hReal (tag := base + 1) hprk hw1
    (fun _ => by unfold cleanShapeFn; rw [ht1]; rfl) (hsub' _ (by simp))
  have hmk := sab_kdf (trMsgKeysMkBs bsSalt bsSeed) hReal (tag := base + 2) hprk
    (sab_concat (trMsgKeysCkBs bsSalt bsSeed ++ bs_wmk2) hck hw2 (hsub' _ (by simp))) (fun _ => by unfold cleanShapeFn; rw [ht2]; rfl) (hsub' _ (by simp))
  have hiv := sab_kdf (trMsgKeysIvBs bsSalt bsSeed) hReal (tag := base + 3) hprk
    (sab_concat (trMsgKeysMkBs bsSalt bsSeed ++ bs_wmk3) hmk hw3 (hsub' _ (by simp))) (fun _ => by unfold cleanShapeFn; rw [ht3]; rfl) (hsub' _ (by simp))
  exact ⟨hck, hmk, hiv⟩

private theorem sab_computeMac {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes} (hReal : RealPrimsMatch interp)
    {base macBase : Nat} {bsSalt bsSeed bsA bsB bsW : HwBytes} {salt seed a b w : DY.Bytes}
    (hmk : SafeAndBytes interp S g pts cleanMasterCs (trMsgKeysMkBs bsSalt bsSeed) (trMsgKeys salt seed).macKey)
    (ha : SafeAndBytes interp S g pts cleanMasterCs bsA a)
    (hb : SafeAndBytes interp S g pts cleanMasterCs bsB b)
    (hw : SafeAndBytes interp S g pts cleanMasterCs bsW w)
    (ht4 : cleanTagTerm macBase = trialGroupTagTerm salt seed a b w 4)
    (ht5 : cleanTagTerm (macBase + 1) = trialGroupTagTerm salt seed a b w 5)
    (hsub : ∀ c ∈ trialGroupCands base macBase bsSalt bsSeed bsA bsB bsW, c ∈ cleanMasterCs) :
    SafeAndBytes interp S g pts cleanMasterCs
      (computeMacBs (trMsgKeysMkBs bsSalt bsSeed) bsA bsB bsW)
      (computeMac (trMsgKeys salt seed).macKey a b w) := by
  have hsub' := trialGroupCands_mem_expanded hsub
  unfold computeMac hmac
  have hbw := sab_concat (bsB ++ bsW) hb hw (hsub' _ (by simp))
  have habw := sab_concat (bsA ++ (bsB ++ bsW)) ha hbw (hsub' _ (by simp))
  have hfmac := sab_kdf (hmacSha256Fast (trMsgKeysMkBs bsSalt bsSeed) (bsA ++ (bsB ++ bsW)))
    hReal (tag := macBase) hmk habw (fun _ => by unfold cleanShapeFn; rw [ht4]; rfl) (hsub' _ (by simp))
  exact sab_trunc8 (computeMacBs (trMsgKeysMkBs bsSalt bsSeed) bsA bsB bsW)
    (tag := macBase + 1) hfmac (fun _ => by unfold cleanShapeFn; rw [ht5]; rfl) (hsub' _ (by simp))

public theorem sab_trialGroup {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    (hReal : RealPrimsMatch interp)
    {base macBase : Nat} {bsSalt bsSeed bsA bsB bsW : HwBytes} {salt seed a b w : DY.Bytes}
    (hsalt : SafeAndBytes interp S g pts cleanMasterCs bsSalt salt)
    (hseed : SafeAndBytes interp S g pts cleanMasterCs bsSeed seed)
    (ha : SafeAndBytes interp S g pts cleanMasterCs bsA a)
    (hb : SafeAndBytes interp S g pts cleanMasterCs bsB b)
    (hw : SafeAndBytes interp S g pts cleanMasterCs bsW w)
    (ht0 : cleanTagTerm base = trialGroupTagTerm salt seed a b w 0)
    (ht1 : cleanTagTerm (base + 1) = trialGroupTagTerm salt seed a b w 1)
    (ht2 : cleanTagTerm (base + 2) = trialGroupTagTerm salt seed a b w 2)
    (ht3 : cleanTagTerm (base + 3) = trialGroupTagTerm salt seed a b w 3)
    (ht4 : cleanTagTerm macBase = trialGroupTagTerm salt seed a b w 4)
    (ht5 : cleanTagTerm (macBase + 1) = trialGroupTagTerm salt seed a b w 5)
    (hsub : ∀ c ∈ trialGroupCands base macBase bsSalt bsSeed bsA bsB bsW, c ∈ cleanMasterCs) :
    SafeAndBytes interp S g pts cleanMasterCs (trMsgKeysCkBs bsSalt bsSeed) (trMsgKeys salt seed).cipherKey ∧
    SafeAndBytes interp S g pts cleanMasterCs (trMsgKeysMkBs bsSalt bsSeed) (trMsgKeys salt seed).macKey ∧
    SafeAndBytes interp S g pts cleanMasterCs (trMsgKeysIvBs bsSalt bsSeed) (trMsgKeys salt seed).iv ∧
    SafeAndBytes interp S g pts cleanMasterCs
      (computeMacBs (trMsgKeysMkBs bsSalt bsSeed) bsA bsB bsW)
      (computeMac (trMsgKeys salt seed).macKey a b w) := by
  obtain ⟨hck, hmk, hiv⟩ := sab_trMsgKeys hReal hsalt hseed ht0 ht1 ht2 ht3 hsub
  exact ⟨hck, hmk, hiv, sab_computeMac hReal hmk ha hb hw ht4 ht5 hsub⟩

public noncomputable def spqrKeyC2TrialClean : DY.Bytes :=
  DY.Spqr.spqrChainKey oClean.keys.pqr
    (DY.Spqr.encodeSpqrDirectionParams .a2b) (DY.Spqr.encodeSpqrIndexTerm 2)

public structure CleanTmplBundle (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) (pts : List DY.Bytes) : Prop where
  zero32 : SafeAndBytes interp S g pts cleanMasterCs bs_zero32 DY.Spqr.zeroKey
  ikASk : SafeAndBytes interp S g pts cleanMasterCs bs_ikASk ikASkClean
  ikBSk : SafeAndBytes interp S g pts cleanMasterCs bs_ikBSk ikBSkClean
  spkBSk : SafeAndBytes interp S g pts cleanMasterCs bs_spkBSk spkBSkClean
  pqskB : SafeAndBytes interp S g pts cleanMasterCs bs_pqskB pqskBClean
  spkBPk : SafeAndBytes interp S g pts cleanMasterCs (dagBytes 33) spkBPkClean
  serIkA : SafeAndBytes interp S g pts cleanMasterCs (dagBytes 28) stA0Clean.myIk
  serIkB : SafeAndBytes interp S g pts cleanMasterCs (dagBytes 31) stA0Clean.peerIk
  ek : SafeAndBytes interp S g pts cleanMasterCs (dagBytes 68) oClean.ek
  ct : SafeAndBytes interp S g pts cleanMasterCs (dagBytes 70) oClean.ct
  keysRk : SafeAndBytes interp S g pts cleanMasterCs bs_keysRk oClean.keys.rk
  keysCk : SafeAndBytes interp S g pts cleanMasterCs bs_keysCk oClean.keys.ck
  keysPqr : SafeAndBytes interp S g pts cleanMasterCs bs_keysPqr oClean.keys.pqr
  dhsASk : SafeAndBytes interp S g pts cleanMasterCs bs_dhsASk stA0Clean.dhs
  dhsAPk : SafeAndBytes interp S g pts cleanMasterCs (dagBytes 73) (DY.DiffieHellman.dhPk stA0Clean.dhs)
  stA0Rk : SafeAndBytes interp S g pts cleanMasterCs bs_stA0Rk stA0Clean.rk
  stA0Cks : SafeAndBytes interp S g pts cleanMasterCs bs_stA0Cks stA0Clean.cks
  stA0Sid : SafeAndBytes interp S g pts cleanMasterCs bs_stA0Sid stA0Clean.sid
  spqrA0 : SafeAndBytes interp S g pts cleanMasterCs bs_spqrA0 stA0Clean.spqr
  spqrA1 : SafeAndBytes interp S g pts cleanMasterCs bs_spqrA1 (spqrA1Clean 64)
  salt1 : SafeAndBytes interp S g pts cleanMasterCs (dagBytes 21) (salt1Clean 64)
  pqm1 : SafeAndBytes interp S g pts cleanMasterCs (dagBytes 22) (pqm1Clean 64)
  spqrA2 : SafeAndBytes interp S g pts cleanMasterCs bs_spqrA2 (spqrA2Clean 64 64)
  salt2 : SafeAndBytes interp S g pts cleanMasterCs (dagBytes 23) (salt2Clean 64 64)
  pqm2 : SafeAndBytes interp S g pts cleanMasterCs (dagBytes 24) (pqm2Clean 64 64)
  seed1 : SafeAndBytes interp S g pts cleanMasterCs bs_seed1 (kdfCk stA0Clean.cks).2
  stA1Cks : SafeAndBytes interp S g pts cleanMasterCs bs_stA1Cks (stA1Clean 64).cks
  ct1 : SafeAndBytes interp S g pts cleanMasterCs (dagBytes 105) (msg1Clean 64).ciphertext
  wire1 : SafeAndBytes interp S g pts cleanMasterCs (dagBytes 106) (msg1Clean 64).wire
  mac1 : SafeAndBytes interp S g pts cleanMasterCs (dagBytes 110) (msg1Clean 64).mac
  m1 : SafeAndBytes interp S g pts cleanMasterCs (dagBytes 111) (m1Clean 64)
  seed2 : SafeAndBytes interp S g pts cleanMasterCs bs_seed2 (kdfCk (stA1Clean 64).cks).2
  stA2Cks : SafeAndBytes interp S g pts cleanMasterCs bs_stA2Cks (stA2Clean 64 64).cks
  ct2 : SafeAndBytes interp S g pts cleanMasterCs (dagBytes 120) (msg2Clean 64 64).ciphertext
  wire2 : SafeAndBytes interp S g pts cleanMasterCs (dagBytes 121) (msg2Clean 64 64).wire
  mac2 : SafeAndBytes interp S g pts cleanMasterCs (dagBytes 125) (msg2Clean 64 64).mac
  m2 : SafeAndBytes interp S g pts cleanMasterCs (dagBytes 126) (m2Clean 64 64)
  dhsBSk : SafeAndBytes interp S g pts cleanMasterCs bs_dhsBSk dhsBClean
  rkB3 : SafeAndBytes interp S g pts cleanMasterCs bs_rkB3 rkB3Clean
  cksB3 : SafeAndBytes interp S g pts cleanMasterCs bs_cksB3 cksB3Clean
  spqrB0 : SafeAndBytes interp S g pts cleanMasterCs bs_spqrB0 spqrB0Clean
  spqrB3 : SafeAndBytes interp S g pts cleanMasterCs bs_spqrB3 (spqrB3Clean 64 64)
  spqrKeyB3 : SafeAndBytes interp S g pts cleanMasterCs (dagBytes 23) spqrKeyC2TrialClean
  spqrB4 : SafeAndBytes interp S g pts cleanMasterCs bs_spqrB4 (spqrB4Clean 64 64)
  selfARk : SafeAndBytes interp S g pts cleanMasterCs bs_selfARk
    (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).1
  selfACkr : SafeAndBytes interp S g pts cleanMasterCs bs_selfACkr
    (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2
  selfASeed : SafeAndBytes interp S g pts cleanMasterCs bs_selfASeed
    (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).2
  selfACk1 : SafeAndBytes interp S g pts cleanMasterCs bs_selfACk1
    (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).1
  pt1 : SafeAndBytes interp S g pts cleanMasterCs bs_pt1 (randTerm 31 32)
  pt2 : SafeAndBytes interp S g pts cleanMasterCs bs_pt2 (randTerm 38 32)
  spqrRecvKey_A0 :
    gamma interp S (gClean g) (({ st := stA0Clean.spqr, msg := pqm1Clean 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack) = lit_saltB2A1
  spqrRecvKey_A1 :
    gamma interp S (gClean g) (({ st := (stA1Clean 64).spqr, msg := pqm1Clean 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack) = lit_saltB2A1
  spqrRecvKey_A2 :
    gamma interp S (gClean g) (({ st := (stA2Clean 64 64).spqr, msg := pqm1Clean 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack) = lit_saltB2A1
  spqrRecvKey_B3 :
    gamma interp S (gClean g) (({ st := (stB3Clean 64 64).spqr, msg := pqm1Clean 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack) = dagBytes 21
  spqrRecvKey_B4 :
    gamma interp S (gClean g) (({ st := (stB4Clean 64 64).spqr, msg := pqm1Clean 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack) = dagBytes 21 ∨
    gamma interp S (gClean g) (({ st := (stB4Clean 64 64).spqr, msg := pqm1Clean 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack) = bs_zero32

private theorem rand_shape_eq (interp : ExternInterpretation) (S : OpaqueSymbolSemantics)
    (g : Ghost) {tag ts sz : Nat} (hsz : sz ≠ 0) (ht : cleanTagTerm tag = randTerm ts sz) :
    tag ≠ 0 → randTerm ts sz = cleanShapeFn interp S g tag := fun _ => by
  unfold cleanShapeFn; rw [ht, gamma'_randTerm_nz interp S (gClean g) hsz]; rfl

public theorem cleanTmplBundle_of_fits {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S)
    (hp : FitsPins r) (hsetup : GhostAndSemMatchSetup interp r S g)
    (hpt1_mem : randTerm 31 32 ∈ pts) (hpt2_mem : randTerm 38 32 ∈ pts) :
    CleanTmplBundle interp S g pts := by
  obtain ⟨hp_spkB, hp_ek, hp_dhsA, hp_serA, hp_serB, hp_m1ck32, hp_m1iv16, hp_ct1, hp_w1,
          hp_mac1, hp_m1, hp_m2ck32, hp_m2iv16, hp_ct2, hp_w2, hp_mac2, hp_m2, _⟩ := allCleanBytePins_props
  obtain ⟨hs_fA0, hs_k1, hs_m1, hs_fA1, hs_k2, hs_m2, hs_ckB3, hs_fB0, hs_fB3,
          hs_fRkA0, hs_rkA0, hs_fRkA1, hs_rkA1, hs_fRkA2, hs_rkA2, hs_rkB3, hs_fRkB4, hs_rkB4⟩ := allSpqrChecks_props
  have hc' := ghostAndSemMatchSetup_gClean_real hp hsetup
  obtain ⟨hf0, hf5, hf10, _, hf16, _⟩ := secretBytes_at_of_fits hp
  have hmemR : ∀ p ∈ [(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64)], p ∈ setupRandomsAt r := by
    intro p hp0; rwa [setupRandomsAt_eq_of_fits hp, setupRandomsAt_r0_eq]
  have mkSetupRand : ∀ {tag ts sz : Nat} {bs : HwBytes}, sz ≠ 0 → (ts, sz) ∈ [(0, 32), (5, 32), (10, 32), (11, 64), (16, 64), (17, 64)] →
      r.fresh ts sz = bs → cleanTagTerm tag = randTerm ts sz → mkAi tag bs ∈ cleanMasterCs →
      SafeAndBytes interp S g pts cleanMasterCs bs (randTerm ts sz) := fun hsz hm hf ht hmc =>
    sab_rand hsz (by rw [gamma_randTerm_nz interp S (gClean g) hsz, hc'.1 _ (hmemR _ hm), hf])
      (rand_shape_eq interp S g hsz ht) (fun h => Bool.noConfusion h) hmc
  have mkCleanRand : ∀ {tag ts sz : Nat} {isPt : Bool} {bs : HwBytes}, sz ≠ 0 →
      (gClean g).σ ts sz = bs → cleanTagTerm tag = randTerm ts sz → (isPt = true → randTerm ts sz ∈ pts) →
      ({ shapeTag := tag, ai := true, isPt := isPt, bytes := bs } : CandEntry) ∈ cleanMasterCs →
      SafeAndBytes interp S g pts cleanMasterCs bs (randTerm ts sz) := fun hsz hσ ht hpt hmc =>
    sab_rand hsz ((gamma_randTerm_nz interp S (gClean g) hsz).trans hσ)
      (rand_shape_eq interp S g hsz ht) hpt hmc
  have hikASk := mkSetupRand (tag := 1) (bs := bs_ikASk) (by decide) (by simp) hf0 rfl (by in_master)
  have hikBSk := mkSetupRand (tag := 2) (bs := bs_ikBSk) (by decide) (by simp) hf5 rfl (by in_master)
  have hspkBSk := mkSetupRand (tag := 3) (bs := bs_spkBSk) (by decide) (by simp) hf10 rfl (by in_master)
  have hpqskB := mkSetupRand (tag := 4) (bs := bs_pqskB) (by decide) (by simp) hf16 rfl (by in_master)
  have hekSk := mkCleanRand (tag := 5) (isPt := false) (bs := bs_ekSk) (by decide) rfl rfl (fun h => Bool.noConfusion h) (by in_master)
  have hkybEnt := mkCleanRand (tag := 6) (isPt := false) (bs := bs_kyberEnt) (by decide) rfl rfl (fun h => Bool.noConfusion h) (by in_master)
  have hdhsASk0 := mkCleanRand (tag := 7) (isPt := false) (bs := bs_dhsASk) (by decide) rfl rfl (fun h => Bool.noConfusion h) (by in_master)
  have hcoins1 := mkCleanRand (tag := 8) (isPt := false) (bs := bs_coins1) (by decide) rfl rfl (fun h => Bool.noConfusion h) (by in_master)
  have hcoins2 := mkCleanRand (tag := 9) (isPt := false) (bs := bs_coins2) (by decide) rfl rfl (fun h => Bool.noConfusion h) (by in_master)
  have hdhsBSk := mkCleanRand (tag := 10) (isPt := false) (bs := bs_dhsBSk) (by decide) rfl rfl (fun h => Bool.noConfusion h) (by in_master)
  have hpt1 := mkCleanRand (tag := 11) (isPt := true) (bs := bs_pt1) (by decide) rfl rfl (fun _ => hpt1_mem) (by in_master)
  have hpt2 := mkCleanRand (tag := 12) (isPt := true) (bs := bs_pt2) (by decide) rfl rfl (fun _ => hpt2_mem) (by in_master)
  have hb1 : SafeAndBytes interp S g pts cleanMasterCs bs_b1 (litByte 1) := sab_lit_short (by decide) rfl
  have hb2 : SafeAndBytes interp S g pts cleanMasterCs bs_b2 (litByte 2) := sab_lit_short (by decide) rfl
  have hb3 : SafeAndBytes interp S g pts cleanMasterCs bs_b3 (litByte 3) := sab_lit_short (by decide) rfl
  have hb5 : SafeAndBytes interp S g pts cleanMasterCs bs_b5 (litByte 5) := sab_lit_short (by decide) rfl
  have hzero32 : SafeAndBytes interp S g pts cleanMasterCs bs_zero32 DY.Spqr.zeroKey := sab_lit (by decide +kernel) (by in_master)
  have hdisc : SafeAndBytes interp S g pts cleanMasterCs bs_disc dagT_6 := sab_lit (by decide +kernel) (by in_master)
  have hpqLbl : SafeAndBytes interp S g pts cleanMasterCs pqxdhLabelBytes dagT_8 := sab_lit rfl (by in_master)
  have hwrLbl : SafeAndBytes interp S g pts cleanMasterCs whisperRatchetBytes (lit "WhisperRatchet") := sab_lit rfl (by in_master)
  have hikAPk := sab_dhPk bs_ikAPk hReal (tag := 13) hikASk (by decide +kernel) (fun _ => rfl) (by in_master)
  have hikBPk := sab_dhPk bs_ikBPk hReal (tag := 14) hikBSk (by decide +kernel) (fun _ => rfl) (by in_master)
  have hspkBPk_raw := sab_dhPk bs_spkBPk hReal (tag := 15) hspkBSk (by decide +kernel) (fun _ => rfl) (by in_master)
  have hspkBPk := sab_congr_bs hspkBPk_raw hp_spkB
  have hekPk0 := sab_dhPk bs_ekPk hReal (tag := 16) hekSk (by decide +kernel) (fun _ => rfl) (by in_master)
  have hdhsAPk0 := sab_dhPk bs_dhsAPk hReal (tag := 17) hdhsASk0 (by decide +kernel) (fun _ => rfl) (by in_master)
  have hdhsBPk := sab_dhPk bs_dhsBPk hReal (tag := 18) hdhsBSk (by decide +kernel) (fun _ => rfl) (by in_master)
  have hpqpkB := sab_kemPk (spkSig_pqpk_gamma_of_fits_real hp hsetup).2.1 hpqskB
  have hlen := setupTrace_r0_len
  have hek := sab_congr_term (sab_congr_bs hekPk0 hp_ek) (show oClean.ek = DY.DiffieHellman.dhPk (randTerm 22 32) by
    unfold oClean CompTrace.aliceOut DY.Libsignal.PQXDH.aliceAgreement; dsimp only; rw [hlen]; rfl)
  obtain ⟨hkemCt0, hkemSs⟩ := sab_kemEncap hReal (tag1 := 19) (tag2 := 20) (ctBs := bs_kemCt) (ssBs := bs_kemSs)
    hpqpkB hkybEnt (by decide +kernel) (by decide +kernel) cert_kyber_enc (fun _ => rfl) (fun _ => rfl) (by in_master) (by in_master)
  have hct := sab_congr_term hkemCt0 (show oClean.ct = (DY.PQKem.kemEncap pqpkBClean (randTerm 23 32)).1 by
    unfold oClean CompTrace.aliceOut DY.Libsignal.PQXDH.aliceAgreement; dsimp only; rw [hlen]; rfl)
  have hdh1 := sab_agree bs_dh1 hc hReal (tag := 21) hikASk hspkBSk hikAPk hspkBPk_raw (by decide +kernel) (by decide +kernel) (fun _ => rfl) (by in_master)
  have hdh2 := sab_agree bs_dh2 hc hReal (tag := 22) hekSk hikBSk hekPk0 hikBPk (by decide +kernel) (by decide +kernel) (fun _ => rfl) (by in_master)
  have hdh3 := sab_agree bs_dh3 hc hReal (tag := 23) hekSk hspkBSk hekPk0 hspkBPk_raw (by decide +kernel) (by decide +kernel) (fun _ => rfl) (by in_master)
  have hpqPrk := sab_kdf bs_pqPrk hReal (tag := 27) hzero32
    (sab_concat bs_pqIkm hdisc (sab_concat bs_pqIkm1 hdh1 (sab_concat bs_pqIkm2 hdh2 (sab_concat bs_pqIkm3 hdh3 hkemSs (by in_master)) (by in_master)) (by in_master)) (by in_master))
    (fun _ => rfl) (by in_master)
  have hkeysRk0 := sab_kdf bs_keysRk hReal (tag := 28) hpqPrk (sab_concat bs_pq1 hpqLbl hb1 (by in_master)) (fun _ => rfl) (by in_master)
  have hkeysCk0 := sab_kdf bs_keysCk hReal (tag := 29) hpqPrk (sab_concat bs_keysC2 hkeysRk0 (sab_concat bs_pq2 hpqLbl hb2 (by in_master)) (by in_master)) (fun _ => rfl) (by in_master)
  have hkeysPqr0 := sab_kdf bs_keysPqr hReal (tag := 30) hpqPrk (sab_concat bs_keysC3 hkeysCk0 (sab_concat bs_pq3 hpqLbl hb3 (by in_master)) (by in_master)) (fun _ => rfl) (by in_master)
  have hkeysRk := sab_congr_term hkeysRk0 (show oClean.keys.rk = cleanTagTerm 28 by unfold oClean CompTrace.aliceOut DY.Libsignal.PQXDH.aliceAgreement cleanTagTerm; dsimp only; rw [hlen]; rfl)
  have hkeysCk := sab_congr_term hkeysCk0 (show oClean.keys.ck = cleanTagTerm 29 by unfold oClean CompTrace.aliceOut DY.Libsignal.PQXDH.aliceAgreement cleanTagTerm; dsimp only; rw [hlen]; rfl)
  have hkeysPqr := sab_congr_term hkeysPqr0 (show oClean.keys.pqr = cleanTagTerm 30 by unfold oClean CompTrace.aliceOut DY.Libsignal.PQXDH.aliceAgreement cleanTagTerm; dsimp only; rw [hlen]; rfl)
  have hdhsA_eq : stA0Clean.dhs = randTerm 24 32 := by unfold stA0Clean localAliceStartState; dsimp only; rw [hlen]
  have hdhsASk := sab_congr_term hdhsASk0 hdhsA_eq
  have hdhsAPk_raw := sab_congr_term hdhsAPk0 (congrArg DY.DiffieHellman.dhPk hdhsA_eq)
  have hdhsAPk := sab_congr_bs hdhsAPk_raw hp_dhsA
  have hserIkA_raw : SafeAndBytes interp S g pts cleanMasterCs bs_serIkA stA0Clean.myIk := sab_concat bs_serIkA hb5 hikAPk (by in_master)
  have hserIkB_raw : SafeAndBytes interp S g pts cleanMasterCs bs_serIkB stA0Clean.peerIk := sab_concat bs_serIkB hb5 hikBPk (by in_master)
  have hserIkA := sab_congr_bs hserIkA_raw hp_serA
  have hserIkB := sab_congr_bs hserIkB_raw hp_serB
  have hdhInit := sab_agree bs_dhInit hc hReal (tag := 24) hdhsASk0 hspkBSk hdhsAPk0 hspkBPk_raw (by decide +kernel) (by decide +kernel) (fun _ => rfl) (by in_master)
  have hwr1 := sab_concat bs_wr1 hwrLbl hb1 (by in_master)
  have hwr2 := sab_concat bs_wr2 hwrLbl hb2 (by in_master)
  have hstA0Prk := sab_kdf bs_stA0Prk hReal (tag := 31) hkeysRk0 hdhInit (fun _ => rfl) (by in_master)
  have hstA0Rk0 := sab_kdf bs_stA0Rk hReal (tag := 32) hstA0Prk hwr1 (fun _ => rfl) (by in_master)
  have hstA0Cks0 := sab_kdf bs_stA0Cks hReal (tag := 33) hstA0Prk (sab_concat bs_stA0C2 hstA0Rk0 hwr2 (by in_master)) (fun _ => rfl) (by in_master)
  have hstA0Rk := sab_congr_term hstA0Rk0 (show stA0Clean.rk = cleanTagTerm 32 by
    unfold stA0Clean localAliceStartState oClean CompTrace.aliceOut DY.Libsignal.PQXDH.aliceAgreement cleanTagTerm; dsimp only; rw [hlen]; rfl)
  have hstA0Cks := sab_congr_term hstA0Cks0 (show stA0Clean.cks = cleanTagTerm 33 by
    unfold stA0Clean localAliceStartState oClean CompTrace.aliceOut DY.Libsignal.PQXDH.aliceAgreement cleanTagTerm; dsimp only; rw [hlen]; rfl)
  have hstA0Sid : SafeAndBytes interp S g pts cleanMasterCs bs_stA0Sid stA0Clean.sid := sab_concat bs_stA0Sid hdhsAPk_raw hkeysRk (by in_master)
  have hspA2B : SafeAndBytes interp S g pts cleanMasterCs spqrA2BBytes spqrA2B := sab_lit (by decide +kernel) (by in_master)
  have hspB2A : SafeAndBytes interp S g pts cleanMasterCs spqrB2ABytes spqrB2A := sab_lit (by decide +kernel) (by in_master)
  have hspIdx1 : SafeAndBytes interp S g pts cleanMasterCs spqrIdx1Bytes (DY.Spqr.encodeSpqrIndexTerm 1) := sab_lit (by decide +kernel) (by in_master)
  have hspIdx2 : SafeAndBytes interp S g pts cleanMasterCs spqrIdx2Bytes (DY.Spqr.encodeSpqrIndexTerm 2) := sab_lit (by decide +kernel) (by in_master)
  have hspqrA0 : SafeAndBytes interp S g pts cleanMasterCs bs_spqrA0 stA0Clean.spqr := sab_spqrInit hSpqr hkeysPqr hspA2B
  have hspqrA1 : SafeAndBytes interp S g pts cleanMasterCs bs_spqrA1 (spqrA1Clean 64) := sab_spqrSendState_direct hSpqr hspqrA0 hcoins1 hs_fA0
  have hsalt1 := sab_congr_term (sab_congr_bs (sab_spqrChainKey hSpqr hkeysPqr hspA2B hspIdx1) hs_k1)
    (show salt1Clean 64 = DY.Spqr.spqrChainKey oClean.keys.pqr spqrA2B (DY.Spqr.encodeSpqrIndexTerm 1) by
      unfold salt1Clean DY.Spqr.spqrSend stA0Clean localAliceStartState; dsimp only [DY.Spqr.spqrInit]; rw [DY.BytesView.view_pack])
  have hpqm1 : SafeAndBytes interp S g pts cleanMasterCs (dagBytes 22) (pqm1Clean 64) := sab_spqrSendMsg_direct hSpqr hspqrA0 hcoins1 hs_m1
  have hspqrA2 : SafeAndBytes interp S g pts cleanMasterCs bs_spqrA2 (spqrA2Clean 64 64) := sab_spqrSendState hSpqr hspqrA1 hcoins2 hs_fA1
  have hsalt2 := sab_congr_term (sab_congr_bs (sab_spqrSendKey hSpqr hspqrA1 hcoins2 hs_fA1) hs_k2)
    (show salt2Clean 64 64 = (({ st := spqrA1Clean 64, coins := coins2Clean 64 } : DY.Spqr.SendKey.SubF DY.Bytes).pack) by
      unfold salt2Clean DY.Spqr.spqrSend spqrA1Clean; dsimp only [DY.Spqr.spqrSend]; rw [DY.BytesView.view?_pack_eq_none DY.Spqr.InitState.SubF])
  have hpqm2 : SafeAndBytes interp S g pts cleanMasterCs (dagBytes 24) (pqm2Clean 64 64) := sab_congr_bs (sab_spqrSendMsg hSpqr hspqrA1 hcoins2 hs_fA1) hs_m2
  have hseed1 : SafeAndBytes interp S g pts cleanMasterCs bs_seed1 (kdfCk stA0Clean.cks).2 := sab_kdf bs_seed1 hReal (tag := 34) hstA0Cks hb1 (fun _ => rfl) (by in_master)
  have hstA1Cks : SafeAndBytes interp S g pts cleanMasterCs bs_stA1Cks (stA1Clean 64).cks := sab_kdf bs_stA1Cks hReal (tag := 35) hstA0Cks hb2 (fun _ => rfl) (by in_master)
  have mkWireγ : ∀ {cnt : UInt32} {ctBs pqBs wireBs : HwBytes} {ctT pqT : DY.Bytes},
      gamma interp S (gClean g) ctT = ctBs → gamma interp S (gClean g) pqT = pqBs →
      trWireBytes cleanAddrBs DY.TrWire.canonicalVariation
        { version := messageVersion.toNat, ratchetKey := dagBytes 73, counter := cnt.toNat, previousCounter := 0, ciphertext := ctBs } pqBs = wireBs →
      gamma interp S (gClean g) (DY.TrWire.trWireMsg messageVersion (DY.DiffieHellman.dhPk stA0Clean.dhs) cnt 0 ctT pqT DY.TrWire.canonicalVariation) = wireBs := by
    intro cnt ctBs pqBs wireBs ctT pqT hctγ hpqγ hw
    unfold gamma; rw [gamma'_trWireMsg]; dsimp only [DY.Libsignal.Composed.Refinement.node]
    change trWireBytes cleanAddrBs DY.TrWire.canonicalVariation
      { version := messageVersion.toNat, ratchetKey := gamma interp S (gClean g) (DY.DiffieHellman.dhPk stA0Clean.dhs),
        counter := cnt.toNat, previousCounter := 0, ciphertext := gamma interp S (gClean g) ctT }
      (gamma interp S (gClean g) pqT) = wireBs
    rw [hdhsAPk.1, hctγ, hpqγ]; exact hw
  -- Message 1 (`base = 36`, `macBase = 41`)
  obtain ⟨hm1Ck, hm1Mk, hm1Iv⟩ := sab_trMsgKeys hReal (base := 36) (macBase := 41)
    (a := stA0Clean.myIk) (b := stA0Clean.peerIk) (w := (msg1Clean 64).wire)
    hsalt1 hseed1 rfl rfl rfl rfl (fun _ => mem_tg36)
  have hct1 := sab_congr_bs (sab_symEnc bs_ct1 hReal (tag := 40) hm1Ck hm1Iv hpt1 hp_m1ck32 hp_m1iv16 (fun _ => rfl) (by in_master)) hp_ct1
  have hwire1 : SafeAndBytes interp S g pts cleanMasterCs bs_wire1 (msg1Clean 64).wire :=
    sab_trWire (mkWireγ hct1.1 hpqm1.1 hp_w1) hdhsAPk.2 hct1.2 hpqm1.2 (by in_master)
  have hmac1_raw : SafeAndBytes interp S g pts cleanMasterCs bs_mac1 (msg1Clean 64).mac :=
    sab_computeMac hReal (base := 36) (macBase := 41) hm1Mk hserIkA_raw hserIkB_raw hwire1 rfl rfl (fun _ => mem_tg36)
  have hmac1 := sab_congr_bs hmac1_raw hp_mac1
  have hm1 := sab_congr_bs (sab_concat bs_m1 hwire1 hmac1_raw (by in_master)) hp_m1
  -- Message 2 (`base = 45`, `macBase = 50`)
  have hseed2 : SafeAndBytes interp S g pts cleanMasterCs bs_seed2 (kdfCk (stA1Clean 64).cks).2 :=
    sab_kdf bs_seed2 hReal (tag := 43) hstA1Cks hb1 (fun _ => rfl) (by in_master)
  have hstA2Cks : SafeAndBytes interp S g pts cleanMasterCs bs_stA2Cks (stA2Clean 64 64).cks :=
    sab_kdf bs_stA2Cks hReal (tag := 44) hstA1Cks hb2 (fun _ => rfl) (by in_master)
  obtain ⟨hm2Ck, hm2Mk, hm2Iv⟩ := sab_trMsgKeys hReal (base := 45) (macBase := 50)
    (a := stA0Clean.myIk) (b := stA0Clean.peerIk) (w := (msg2Clean 64 64).wire)
    hsalt2 hseed2 rfl rfl rfl rfl (fun _ => mem_tg45)
  have hct2 := sab_congr_bs (sab_symEnc bs_ct2 hReal (tag := 49) hm2Ck hm2Iv hpt2 hp_m2ck32 hp_m2iv16 (fun _ => rfl) (by in_master)) hp_ct2
  have hwire2 : SafeAndBytes interp S g pts cleanMasterCs bs_wire2 (msg2Clean 64 64).wire :=
    sab_trWire (mkWireγ hct2.1 hpqm2.1 hp_w2) hdhsAPk.2 hct2.2 hpqm2.2 (by in_master)
  have hmac2_raw : SafeAndBytes interp S g pts cleanMasterCs bs_mac2 (msg2Clean 64 64).mac :=
    sab_computeMac hReal (base := 45) (macBase := 50) hm2Mk hserIkA_raw hserIkB_raw hwire2 rfl rfl (fun _ => mem_tg45)
  have hmac2 := sab_congr_bs hmac2_raw hp_mac2
  have hm2 := sab_congr_bs (sab_concat bs_m2 hwire2 hmac2_raw (by in_master)) hp_m2
  -- Bob ratchet & SPQR
  have hdhBob : SafeAndBytes interp S g pts cleanMasterCs bs_dhBob (DY.X25519.agree (DY.DiffieHellman.dhPk stA0Clean.dhs) dhsBClean) := by
    rw [hdhsA_eq]; exact sab_agree bs_dhBob hc hReal (tag := 25) hdhsBSk hdhsASk0 hdhsBPk hdhsAPk0 (by decide +kernel) (by decide +kernel) (fun _ => rfl) (by in_master)
  have hstBPrk := sab_kdf bs_stBPrk hReal (tag := 52) hstA0Rk hdhBob
    (fun _ => by unfold cleanShapeFn cleanTagTerm; dsimp only; rw [hdhsA_eq]; rfl) (by in_master)
  have hrkB3 : SafeAndBytes interp S g pts cleanMasterCs bs_rkB3 rkB3Clean :=
    sab_kdf bs_rkB3 hReal (tag := 53) hstBPrk hwr1
      (fun _ => by unfold cleanShapeFn cleanTagTerm; dsimp only; rw [hdhsA_eq]; rfl) (by in_master)
  have hcksB3 : SafeAndBytes interp S g pts cleanMasterCs bs_cksB3 cksB3Clean :=
    sab_kdf bs_cksB3 hReal (tag := 54) hstBPrk (sab_concat bs_stBC2 hrkB3 hwr2 (by in_master))
      (fun _ => by unfold cleanShapeFn cleanTagTerm; dsimp only; rw [hdhsA_eq]; rfl) (by in_master)
  have hspqrB0 : SafeAndBytes interp S g pts cleanMasterCs bs_spqrB0 spqrB0Clean := sab_spqrInit hSpqr hkeysPqr hspB2A
  have hspqrB3 : SafeAndBytes interp S g pts cleanMasterCs bs_spqrB3 (spqrB3Clean 64 64) := sab_spqrRecvState hSpqr hspqrB0 hpqm2 hs_fB0
  have hspqrKeyB3 := sab_congr_bs (sab_spqrChainKey hSpqr hkeysPqr hspA2B hspIdx2) hs_ckB3
  have hspqrB4 : SafeAndBytes interp S g pts cleanMasterCs bs_spqrB4 (spqrB4Clean 64 64) := sab_spqrRecvState hSpqr hspqrB3 hpqm1 hs_fB3
  -- Alice self-ratchet
  have hrat_eq : (msg1Clean 64).ratchetKey = DY.DiffieHellman.dhPk (randTerm 24 32) := by
    change DY.DiffieHellman.dhPk stA0Clean.dhs = _; rw [hdhsA_eq]
  have hdhSelfA : SafeAndBytes interp S g pts cleanMasterCs bs_dhSelfA (DY.X25519.agree (msg1Clean 64).ratchetKey stA0Clean.dhs) := by
    rw [hrat_eq, hdhsA_eq]; exact sab_agree bs_dhSelfA hc hReal (tag := 26) hdhsASk0 hdhsASk0 hdhsAPk0 hdhsAPk0 (by decide +kernel) (by decide +kernel) (fun _ => rfl) (by in_master)
  have hselfAPrk := sab_kdf bs_selfAPrk hReal (tag := 55) hstA0Rk hdhSelfA
    (fun _ => by unfold cleanShapeFn cleanTagTerm; dsimp only; rw [hrat_eq, hdhsA_eq]; rfl) (by in_master)
  have hselfARk : SafeAndBytes interp S g pts cleanMasterCs bs_selfARk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).1 :=
    sab_kdf bs_selfARk hReal (tag := 56) hselfAPrk hwr1
      (fun _ => by unfold cleanShapeFn cleanTagTerm; dsimp only; rw [hrat_eq, hdhsA_eq]; rfl) (by in_master)
  have hselfACkr : SafeAndBytes interp S g pts cleanMasterCs bs_selfACkr (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2 :=
    sab_kdf bs_selfACkr hReal (tag := 57) hselfAPrk (sab_concat bs_selfAC2 hselfARk hwr2 (by in_master))
      (fun _ => by unfold cleanShapeFn cleanTagTerm; dsimp only; rw [hrat_eq, hdhsA_eq]; rfl) (by in_master)
  have hselfASeed : SafeAndBytes interp S g pts cleanMasterCs bs_selfASeed (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).2 :=
    sab_kdf bs_selfASeed hReal (tag := 58) hselfACkr hb1
      (fun _ => by unfold cleanShapeFn cleanTagTerm; dsimp only; rw [hrat_eq, hdhsA_eq]; rfl) (by in_master)
  have hselfACk1 : SafeAndBytes interp S g pts cleanMasterCs bs_selfACk1 (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).1 :=
    sab_kdf bs_selfACk1 hReal (tag := 59) hselfACkr hb2
      (fun _ => by unfold cleanShapeFn cleanTagTerm; dsimp only; rw [hrat_eq, hdhsA_eq]; rfl) (by in_master)
  -- SPQR `RecvKey` evaluations on `pqm1Clean 64`
  have hrk_B4_raw := gamma_spqrRecvKey_of_sab hSpqr hspqrB4 hpqm1 hs_fRkB4
  exact
    { zero32 := hzero32, ikASk := hikASk, ikBSk := hikBSk, spkBSk := hspkBSk, pqskB := hpqskB,
      spkBPk := hspkBPk, serIkA := hserIkA, serIkB := hserIkB, ek := hek, ct := hct,
      keysRk := hkeysRk, keysCk := hkeysCk, keysPqr := hkeysPqr, dhsASk := hdhsASk,
      dhsAPk := hdhsAPk, stA0Rk := hstA0Rk, stA0Cks := hstA0Cks, stA0Sid := hstA0Sid,
      spqrA0 := hspqrA0, spqrA1 := hspqrA1, salt1 := hsalt1, pqm1 := hpqm1,
      spqrA2 := hspqrA2, salt2 := hsalt2, pqm2 := hpqm2, seed1 := hseed1, stA1Cks := hstA1Cks,
      ct1 := hct1, wire1 := hwire1, mac1 := hmac1, m1 := hm1, seed2 := hseed2,
      stA2Cks := hstA2Cks, ct2 := hct2, wire2 := hwire2, mac2 := hmac2, m2 := hm2,
      dhsBSk := hdhsBSk, rkB3 := hrkB3, cksB3 := hcksB3, spqrB0 := hspqrB0,
      spqrB3 := hspqrB3, spqrKeyB3 := hspqrKeyB3, spqrB4 := hspqrB4,
      selfARk := hselfARk, selfACkr := hselfACkr, selfASeed := hselfASeed,
      selfACk1 := hselfACk1, pt1 := hpt1, pt2 := hpt2,
      spqrRecvKey_A0 := (gamma_spqrRecvKey_of_sab hSpqr hspqrA0 hpqm1 hs_fRkA0).trans hs_rkA0,
      spqrRecvKey_A1 := (gamma_spqrRecvKey_of_sab hSpqr hspqrA1 hpqm1 hs_fRkA1).trans hs_rkA1,
      spqrRecvKey_A2 := (gamma_spqrRecvKey_of_sab hSpqr hspqrA2 hpqm1 hs_fRkA2).trans hs_rkA2,
      spqrRecvKey_B3 := (gamma_spqrRecvKey_of_sab hSpqr hspqrB3 hpqm1 hs_fB3).trans hs_rkB3,
      spqrRecvKey_B4 := hs_rkB4.imp hrk_B4_raw.trans hrk_B4_raw.trans }

public theorem safeMemoReal_storedSecrets_tr3Clean {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    (hb : CleanTmplBundle interp S g pts) :
    ∀ u ∈ storedSecrets (tr3Clean 64 64),
      SafeMemoReal interp S (gClean g) pts (cleanShapeFn interp S g) cleanMasterCs u := by
  rw [storedSecrets_tr3Clean_eq]
  obtain ⟨baF, _, hbaF, hserF⟩ := bool_serialize_singleton_head false
  obtain ⟨baT, _, hbaT, hserT⟩ := bool_serialize_singleton_head true
  subst hbaF; subst hbaT
  let l0 : DY.Bytes := DY.Literal.literalToBytes ⟨#[0]⟩
  let l1 : DY.Bytes := DY.Literal.literalToBytes ⟨#[1]⟩
  have hb0 : SafeAndBytes interp S g pts cleanMasterCs bs_b0 l0 := sab_lit_short (by decide) rfl
  have hb1 : SafeAndBytes interp S g pts cleanMasterCs bs_b1 l1 := sab_lit_short (by decide) rfl
  have halice : SafeAndBytes interp S g pts cleanMasterCs aliceUtf8Bytes (DY.Literal.literalToBytes "alice".toUTF8) :=
    sab_lit_short (by rw [alice_utf8_size]; decide) rfl
  have hbob : SafeAndBytes interp S g pts cleanMasterCs bobUtf8Bytes (DY.Literal.literalToBytes "bob".toUTF8) :=
    sab_lit_short (by rw [bob_utf8_size]; decide) rfl
  have hserEq : ∀ (p : String) (k : DY.Libsignal.PQXDH.KeyKind) (sk : DY.Bytes),
      DY.Comparse.serialize (⟨p, { kind := k, sk := sk }⟩ : DY.PersistentLocalState.LocalState DY.Libsignal.PQXDH.PQXDHState) =
      _root_.Comparse.concatPrefixes
        (((_root_.Comparse.NonExtensibleMessageFormat.slowNat (Bytes := DY.Bytes)).serialize p.utf8ByteSize ++
          [DY.Literal.literalToBytes p.toUTF8]) ++
          ((_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize k.toBits.1 ++
           (_root_.Comparse.NonExtensibleMessageFormat.bool (Bytes := DY.Bytes)).serialize k.toBits.2)) sk := by
    intro p k sk
    rw [Symbolic.Proofs.Tests.CliNonvacuity.HandshakeCollisionsFalse.serialize_local_pqxdh_eq_bridge,
      slowString_serialize_eq]
  intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
  rcases hu with rfl | rfl | rfl | rfl
  · rw [hserEq, show "alice".utf8ByteSize = 5 by decide]
    simp only [DY.Libsignal.PQXDH.KeyKind.toBits, slowNat_serialize_succ, slowNat_serialize_zero,
      hserF, hserT, List.cons_append, List.nil_append]
    exact (sab_concatPrefixes (psBs := secIkAPrefixesBs)
      (.cons hb1 (.cons hb1 (.cons hb1 (.cons hb1 (.cons hb1 (.cons hb0 (.cons halice (.cons hb0 (.cons hb0 .nil)))))))))
      hb.ikASk (fun _ => mem_csSecrets_0)).2
  · rw [hserEq, show "bob".utf8ByteSize = 3 by decide]
    simp only [DY.Libsignal.PQXDH.KeyKind.toBits, slowNat_serialize_succ, slowNat_serialize_zero,
      hserF, hserT, List.cons_append, List.nil_append]
    exact (sab_concatPrefixes (psBs := secIkBPrefixesBs)
      (.cons hb1 (.cons hb1 (.cons hb1 (.cons hb0 (.cons hbob (.cons hb0 (.cons hb0 .nil)))))))
      hb.ikBSk (fun _ => mem_csSecrets_1)).2
  · rw [hserEq, show "bob".utf8ByteSize = 3 by decide]
    simp only [DY.Libsignal.PQXDH.KeyKind.toBits, slowNat_serialize_succ, slowNat_serialize_zero,
      hserF, hserT, List.cons_append, List.nil_append]
    exact (sab_concatPrefixes (psBs := secSpkBPrefixesBs)
      (.cons hb1 (.cons hb1 (.cons hb1 (.cons hb0 (.cons hbob (.cons hb0 (.cons hb1 .nil)))))))
      hb.spkBSk (fun _ => mem_csSecrets_2)).2
  · rw [hserEq, show "bob".utf8ByteSize = 3 by decide]
    simp only [DY.Libsignal.PQXDH.KeyKind.toBits, slowNat_serialize_succ, slowNat_serialize_zero,
      hserF, hserT, List.cons_append, List.nil_append]
    exact (sab_concatPrefixes (psBs := secPqskBPrefixesBs)
      (.cons hb1 (.cons hb1 (.cons hb1 (.cons hb0 (.cons hbob (.cons hb1 (.cons hb0 .nil)))))))
      hb.pqskB (fun _ => mem_csSecrets_3)).2

public theorem safeMemoReal_allStates {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes}
    (hb : CleanTmplBundle interp S g pts) :
    SafeMemoReal interp S (gClean g) pts (cleanShapeFn interp S g) cleanMasterCs
      (DY.Comparse.serialize (⟨"alice", stA0Clean⟩ : DY.PersistentLocalState.LocalState TRState)) ∧
    SafeMemoReal interp S (gClean g) pts (cleanShapeFn interp S g) cleanMasterCs
      (DY.Comparse.serialize (⟨"alice", stA1Clean 64⟩ : DY.PersistentLocalState.LocalState TRState)) ∧
    SafeMemoReal interp S (gClean g) pts (cleanShapeFn interp S g) cleanMasterCs
      (DY.Comparse.serialize (⟨"alice", stA2Clean 64 64⟩ : DY.PersistentLocalState.LocalState TRState)) ∧
    SafeMemoReal interp S (gClean g) pts (cleanShapeFn interp S g) cleanMasterCs
      (DY.Comparse.serialize (⟨"bob", stB3Clean 64 64⟩ : DY.PersistentLocalState.LocalState TRState)) ∧
    SafeMemoReal interp S (gClean g) pts (cleanShapeFn interp S g) cleanMasterCs
      (DY.Comparse.serialize (⟨"bob", stB4Clean 64 64⟩ : DY.PersistentLocalState.LocalState TRState)) := by
  have mkA : ∀ {st : TRState},
      st.myIk = stA0Clean.myIk → st.peerIk = stA0Clean.peerIk → st.rk = stA0Clean.rk →
      st.dhs = stA0Clean.dhs → st.sid = stA0Clean.sid → st.peer = "bob" →
      st.recv = [{ ratchetKey := oClean.spk, chainKey := oClean.keys.ck, index := 0, rIdx := 1 }] →
      SafeMemoReal interp S (gClean g) pts (cleanShapeFn interp S g) cleanMasterCs st.cks →
      SafeMemoReal interp S (gClean g) pts (cleanShapeFn interp S g) cleanMasterCs st.spqr →
      SafeMemoReal interp S (gClean g) pts (cleanShapeFn interp S g) cleanMasterCs
        (DY.Comparse.serialize (⟨"alice", st⟩ : DY.PersistentLocalState.LocalState TRState)) := by
    intro st h1 h2 h3 h4 h5 h6 h7 hcks hsp
    refine safeMemoReal_trState_of_dr (ls₀ := ⟨"alice", st⟩)
      (cLast := { ratchetKey := oClean.spk, chainKey := oClean.keys.ck, index := 0, rIdx := 1 })
      rfl rfl (Or.inl rfl) (Or.inr h6) hsp ?_ ?_ (by simp [h7]) (by decide)
    · intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
      · rw [h1]; exact hb.serIkA.2
      · rw [h2]; exact hb.serIkB.2
      · rw [h3]; exact hb.stA0Rk.2
      · rw [h4]; exact hb.dhsASk.2
      · exact hcks
      · rw [h5]; exact hb.stA0Sid.2
    · intro c hcm; rw [h7] at hcm; rcases List.mem_singleton.mp hcm with rfl; exact ⟨hb.spkBPk.2, hb.keysCk.2⟩
  have mkB : ∀ {st : TRState}, st.toDRState = (stB3Clean 64 64).toDRState →
      SafeMemoReal interp S (gClean g) pts (cleanShapeFn interp S g) cleanMasterCs st.spqr →
      SafeMemoReal interp S (gClean g) pts (cleanShapeFn interp S g) cleanMasterCs
        (DY.Comparse.serialize (⟨"bob", st⟩ : DY.PersistentLocalState.LocalState TRState)) := by
    intro st hdr hsp
    refine safeMemoReal_trState_of_dr (ls₀ := ⟨"bob", stB3Clean 64 64⟩)
      (cLast := recvChainB3Clean 64 64) rfl hdr (Or.inr rfl) (Or.inl rfl) hsp ?_ ?_ rfl (by decide)
    · intro u hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hb.serIkB.2
      · exact hb.serIkA.2
      · exact hb.rkB3.2
      · exact hb.dhsBSk.2
      · exact hb.cksB3.2
      · exact hb.stA0Sid.2
    · intro c hcm; simp only [stB3Clean, recvChainB3Clean, List.mem_singleton] at hcm
      subst hcm; exact ⟨hb.dhsAPk.2, hb.stA2Cks.2⟩
  exact ⟨mkA rfl rfl rfl rfl rfl rfl rfl hb.stA0Cks.2 hb.spqrA0.2,
         mkA rfl rfl rfl rfl rfl rfl rfl hb.stA1Cks.2 hb.spqrA1.2,
         mkA rfl rfl rfl rfl rfl rfl rfl hb.stA2Cks.2 hb.spqrA2.2,
         mkB rfl hb.spqrB3.2, mkB rfl hb.spqrB4.2⟩

/-! ## 4. Clean Prefix Explanations & Representations (`ev012`, `ev0123`, `ev01234`) -/

public theorem explains_clean_ev012_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S) (hp : FitsPins r)
    (hex : Explains interp r S g ss vis [.run ev0, .run ev1, .run ev2]) :
    Explains interp r S (gClean g) (ss3Clean 64 64) (vis3Clean 64 64) [.run ev0, .run ev1, .run ev2] ∧
    (⟨oClean.ek, oClean.ct, m2Clean 64 64⟩ : PreKeyRep) ∈
      preKeyRepresentationsOn interp r S (gClean g) (runTrace r (ss3Clean 64 64)) ev3.input := by
  have hb := cleanTmplBundle_of_fits (pts := cleanPts) hc hReal hSpqr hp hex.1 (by simp) (by simp)
  obtain ⟨hspkSig_g, hpqpk_g, hpqpkSig_g⟩ := spkSig_pqpk_gamma_of_fits_real hp hex.1
  have hikA_sec : r.ikASecBytes = setup.aliceId := ikASecBytes_eq_of_fits hp
  have hpub_alice : DY.Libsignal.Composed.Refinement.pubBytes interp setup.aliceId = x25519PubBytesFast setup.aliceId :=
    interp_x25519Pub_real hReal (by decide +kernel)
  refine ⟨?_, ?_⟩
  · refine ⟨ghostAndSemMatchSetup_gClean_real hp hex.1,
            ghostWF_gClean_vis3Clean g (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl)),
            ⟨hex.2.2.1.1, hex.2.2.1.2.1,
              stepsWF_ss3Clean hp (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl)),
              stepsStateFaithful_ss3Clean r 64 64⟩, ?_⟩
    unfold MatchesEvents; rw [setupTrace_eq_of_fits hp]
    set v0 := stepView s0Clean (setupTrace r0) (runWrapped ev0)
    set v1 := stepView (s1Clean 64) tr1Clean (runWrapped ev1)
    set v2 := stepView (s2Clean 64) (tr2Clean 64) (runWrapped ev2)
    rw [show vis3Clean 64 64 = v0 ++ (v1 ++ (v2 ++ [])) by simp [vis3Clean, v0, v1, v2, List.append_assoc]]
    change MatchesEventsAt _ _ _ _ _ _ (([] : List Step) ++ s0Clean :: (([] : List Step) ++ s1Clean 64 :: (([] : List Step) ++ s2Clean 64 :: []))) _ _
    have hRun0 : RunMatches interp r S (gClean g) (setupTrace r0) s0Clean ev0 v0 none := by
      refine ⟨rfl, rfl, (fitsCmd_s012Clean 64 64).1, (matchesSetupPeer_s012Clean hp 64 64).1,
              s0Clean_runs.1, ⟨Symbolic.BugInjection.hexBytes "", rfl⟩, rfl,
              { kind := .recv, terms := [spkBPkClean, setupPublic r0 5, pqpkBClean, setupPublic r0 7],
                layout := .bundle, anchor := none },
              rngEntry (randTerm 22 32) :: (kyberCoinEntries (randTerm 23 32) ++ [{ rngEntry (randTerm 24 32) with anchor := some 27 }]),
              [], by rw [List.append_nil]; exact stepView_s0Clean_eq, ?_,
              drawsMatch_s0Clean_real interp r S g, rfl, trivial, fun _ _ => trivial⟩
      refine ⟨rfl, ?_⟩
      dsimp only [PreKeyBundleLayoutMatches, BundleSignedKeysMatch]
      rw [ev0_input_eq_fast, hb.spkBPk.1, hspkSig_g, hpqpk_g, hpqpkSig_g]; decide +kernel
    refine MatchesEventsAt.run1 (fun _ h => nomatch h) hRun0 ?_
    dsimp only [runSteps, nextBundleIds]; rw [s0Clean_runs.2]
    have hRun1 : RunMatches interp r S (gClean g) tr1Clean (s1Clean 64) ev1 v1 (some (bundlePreKeyIds ev0.input)) := by
      refine ⟨rfl, rfl, (fitsCmd_s012Clean 64 64).2.1, (matchesSetupPeer_s012Clean hp 64 64).2.1,
        (s1Clean_runs 64).1, ⟨c1Fast, ev1_exit_eq_fast⟩, rfl,
        ⟨.pt, [randTerm 31 32], .single, none⟩,
        ([(randTerm 32 64, 64)].filter fun r => r.2 != 0).map fun r => rngEntry r.1,
        [⟨.send, [oClean.ek, oClean.ct, m1Clean 64], .preKeySend, none⟩], stepView_s1Clean_eq 64,
        ⟨rfl, by dsimp only [List.map]; rw [gamma_randTerm_nz interp S (gClean g) (by decide)]; rfl⟩,
        drawsMatch_send_64_real interp r S g (by decide +kernel) rfl, ?_, trivial, fun _ _ => trivial⟩
      unfold OutputsMatch
      rw [ev1_exit_eq_fast, show ev1.cmd = .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ from rfl]
      refine ⟨⟨.send, [oClean.ek, oClean.ct, m1Clean 64], .preKeySend, none⟩, rfl, rfl,
        (bundlePreKeyIds ev0InFast).1, (bundlePreKeyIds ev0InFast).2.1, (bundlePreKeyIds ev0InFast).2.2,
        by rw [bundlePreKeyIds_ev0], ?_⟩
      rw [hp.hregA, hikA_sec, hpub_alice, hb.ek.1, hb.ct.1, hb.m1.1]; decide +kernel
    refine MatchesEventsAt.run1 (fun _ h => nomatch h) hRun1 ?_
    dsimp only [runSteps, nextBundleIds]; rw [(s1Clean_runs 64).2]
    have hRun2 : RunMatches interp r S (gClean g) (tr2Clean 64) (s2Clean 64) ev2 v2 (some (bundlePreKeyIds ev0.input)) := by
      refine ⟨rfl, rfl, (fitsCmd_s012Clean 64 64).2.2, (matchesSetupPeer_s012Clean hp 64 64).2.2,
        (s2Clean_runs 64 64).1, ⟨c2Fast, ev2_exit_eq_fast⟩, rfl,
        ⟨.pt, [randTerm 38 32], .single, none⟩,
        ([(randTerm 39 64, 64)].filter fun r => r.2 != 0).map fun r => rngEntry r.1,
        [⟨.send, [oClean.ek, oClean.ct, m2Clean 64 64], .preKeySend, none⟩], stepView_s2Clean_eq 64 64,
        ⟨rfl, by dsimp only [List.map]; rw [gamma_randTerm_nz interp S (gClean g) (by decide)]; rfl⟩,
        drawsMatch_send_64_real interp r S g (by decide +kernel) rfl, ?_, trivial, fun _ _ => trivial⟩
      unfold OutputsMatch
      rw [ev2_exit_eq_fast, show ev2.cmd = .send ⟨"5d3e2f10-7a8b-4c9d-8e0f-a1b2c3d4e5f6", 1⟩ from rfl]
      refine ⟨⟨.send, [oClean.ek, oClean.ct, m2Clean 64 64], .preKeySend, none⟩, rfl, rfl,
        (bundlePreKeyIds ev0InFast).1, (bundlePreKeyIds ev0InFast).2.1, (bundlePreKeyIds ev0InFast).2.2,
        by rw [bundlePreKeyIds_ev0], ?_⟩
      rw [hp.hregA, hikA_sec, hpub_alice, hb.ek.1, hb.ct.1, hb.m2.1]; decide +kernel
    exact MatchesEventsAt.run1 (fun _ h => nomatch h) hRun2 (MatchesEventsAt.nil (fun _ h => nomatch h))
  · rw [runTrace_ss3Clean hp]
    obtain ⟨hak_ek, hak_ct, hak_m2⟩ := attackerKnows_c2_tr3Clean 64 64
    refine ⟨hak_ek, hak_ct, hak_m2,
      ⟨p_c2, parsePreKeyWire_ev3, by dsimp only; rw [hb.ek.1]; decide +kernel,
        by dsimp only; rw [hb.ct.1]; decide +kernel, by dsimp only; rw [hb.m2.1]; decide +kernel,
        by decide +kernel, by rw [hp.hspkId]; decide +kernel, by rw [hp.hkpkId]; decide +kernel,
        by rw [hikA_sec, hpub_alice]; decide +kernel, false, opkNamed_ev3_false⟩,
      p_c2, parsePreKeyWire_ev3, msg2Clean 64 64, parse_m2Clean 64 64,
      by rw [hb.wire2.1]; decide +kernel, by rw [hb.mac2.1]; decide +kernel,
      spqrHeaded_computeMac_false _ _ _ _, by rw [hb.ct2.1]; decide +kernel,
      by change gamma interp S (gClean g) (DY.DiffieHellman.dhPk stA0Clean.dhs) = _; rw [hb.dhsAPk.1]; decide +kernel,
      by change gamma interp S (gClean g) (pqm2Clean 64 64) = _; rw [hb.pqm2.1]; decide +kernel,
      by change (1 : UInt32).toNat = p_c2.inner.counter.toNat; decide +kernel,
      by change messageVersion.toNat = p_c2.inner.messageVersion.toNat; decide +kernel⟩

private theorem tryFrom_message_of_parsePreKeyWire_real {b : HwBytes} {p : PreKeyFields}
    (hp : parsePreKeyWire b = some p) :
    CryptoGames.LibsignalSession.SignalMessage.tryFrom
      CryptoVerification.LibsignalProtoCodec.protoSignalCodec p.message = .ok p.inner := by
  unfold parsePreKeyWire at hp
  split at hp
  · split at hp
    · unfold parsePreKey at hp
      split at hp
      · cases hp
      · dsimp only at hp
        split at hp
        · cases hp
        · split at hp
          · cases hp
          · split at hp
            · split at hp
              · split at hp
                · next inner htry' => injection hp with hp'; subst hp'; exact htry'
                · cases hp
              · cases hp
            · cases hp
    · cases hp
  · cases hp

public theorem m1Clean_mem_recvReps_of_ak_real {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S) (hp : FitsPins r) (hsetup : GhostAndSemMatchSetup interp r S g)
    (hak : (m1Clean 64).AttackerKnows tr) :
    m1Clean 64 ∈ recvRepresentationsOn interp S (gClean g) tr p_c1.message := by
  have hb := cleanTmplBundle_of_fits (pts := cleanPts) hc hReal hSpqr hp hsetup (by simp) (by simp)
  refine ⟨hak, by rw [hb.m1.1]; decide +kernel, by rw [parse_m1Clean]; rfl, fun msg hparse => ?_⟩
  rw [parse_m1Clean] at hparse; injection hparse with hmsg; subst hmsg
  refine ⟨by rw [hb.wire1.1]; decide +kernel, by rw [hb.mac1.1]; decide +kernel,
    spqrHeaded_computeMac_false _ _ _ _, fun m hm => ?_⟩
  rw [tryFrom_message_of_parsePreKeyWire_real parsePreKeyWire_ev4] at hm
  injection hm with hm_eq; subst hm_eq
  exact ⟨by rw [hb.ct1.1]; decide +kernel,
    by change gamma interp S (gClean g) (DY.DiffieHellman.dhPk stA0Clean.dhs) = _; rw [hb.dhsAPk.1]; decide +kernel,
    by change gamma interp S (gClean g) (pqm1Clean 64) = _; rw [hb.pqm1.1]; decide +kernel,
    by change (0 : UInt32).toNat = p_c1.inner.counter.toNat; decide +kernel,
    by change messageVersion.toNat = p_c1.inner.messageVersion.toNat; decide +kernel⟩

public theorem explains_clean_ev0123_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S) (hp : FitsPins r)
    (hex : Explains interp r S g ss vis [.run ev0, .run ev1, .run ev2]) :
    Explains interp r S (gClean g) (ss4Clean 64 64) (vis4Clean 64 64)
      [.run ev0, .run ev1, .run ev2, .run ev3] := by
  obtain ⟨hex3, hrep3⟩ := explains_clean_ev012_real hc hReal hSpqr hp hex
  refine ⟨ghostAndSemMatchSetup_gClean_real hp hex.1,
          ghostWF_gClean_vis4Clean g (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl)),
          ⟨hex.2.2.1.1, hex.2.2.1.2.1,
            stepsWF_ss4Clean hp (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl)),
            stepsStateFaithful_ss4Clean r 64 64⟩, ?_⟩
  unfold MatchesEvents
  change MatchesEventsAt _ _ _ _ _ _ (ss3Clean 64 64 ++ [s3Clean]) ([.run ev0, .run ev1, .run ev2] ++ [.run ev3])
    (vis3Clean 64 64 ++ stepView s3Clean (tr3Clean 64 64) (runWrapped ev3))
  refine matchesEventsAt_snoc_run1 hex3.2.2.2 fun ids => ?_
  have hrs3 : runSteps (ss3Clean 64 64) (setupTrace r) = tr3Clean 64 64 := runTrace_ss3Clean hp 64 64
  rw [hrs3]; rw [runTrace_ss3Clean hp] at hrep3
  refine ⟨rfl, rfl, trivial, hp.ha.symm, (s3Clean_runs 64 64).1, ⟨ev2.input, rfl⟩, rfl,
    ⟨.recv, [oClean.ek, oClean.ct, m2Clean 64 64], .preKeyRecv, none⟩,
    [rngEntry dhsBClean], [⟨.accept, [randTerm 38 32], .single, some 47⟩],
    stepView_s3Clean_eq 64 64, ⟨rfl, hrep3.2.2.2.1, opkNamed_ev3_false⟩, ?_, ?_, hrep3, ?_⟩
  · refine ⟨[ev3.coins.take 32], fun p hp_mem => by rcases List.mem_singleton.mp hp_mem with rfl; decide +kernel,
      ⟨ev3.coins.drop 32, by simp [List.take_append_drop]⟩, List.Forall₂.cons ⟨rfl, ?_⟩ .nil⟩
    simp only [rngEntry, dhsBClean, List.map_cons, List.map_nil]
    rw [gamma_randTerm_nz interp S (gClean g) (by decide), show (gClean g).σ 45 32 = dagBytes 127 from rfl]; decide +kernel
  · unfold OutputsMatch
    rw [ev3_exit_eq_ev2_input, show ev3.cmd = .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩ from rfl]
    refine ⟨⟨.accept, [randTerm 38 32], .single, some 47⟩, rfl, rfl, ?_⟩
    dsimp only [List.map]; rw [gamma_randTerm_nz interp S (gClean g) (by decide)]; rfl
  · unfold PathFaithfulAt s3Clean; dsimp only; rintro p _ ⟨ek, hek_mem, _⟩
    rw [bobDoneBaseKeys_tr3Clean_nil] at hek_mem; cases hek_mem

public theorem explains_clean_ev01234_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S) (hp : FitsPins r)
    (hex : Explains interp r S g ss vis [.run ev0, .run ev1, .run ev2]) :
    Explains interp r S (gClean g) (ss5Clean 64 64) (vis5Clean 64 64)
      [.run ev0, .run ev1, .run ev2, .run ev3, .run ev4] := by
  have hex4 := explains_clean_ev0123_real hc hReal hSpqr hp hex
  have hb := cleanTmplBundle_of_fits (pts := cleanPts) hc hReal hSpqr hp hex.1 (by simp) (by simp)
  refine ⟨ghostAndSemMatchSetup_gClean_real hp hex.1,
          ghostWF_gClean_vis5Clean g (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl)),
          ⟨hex.2.2.1.1, hex.2.2.1.2.1,
            stepsWF_ss5Clean hp (Or.inr (Or.inr rfl)) (Or.inr (Or.inr rfl)),
            stepsStateFaithful_ss5Clean r 64 64⟩, ?_⟩
  unfold MatchesEvents
  change MatchesEventsAt _ _ _ _ _ _ (ss4Clean 64 64 ++ [s4Clean])
    ([.run ev0, .run ev1, .run ev2, .run ev3] ++ [.run ev4])
    (vis4Clean 64 64 ++ stepView s4Clean (tr4Clean 64 64) (runWrapped ev4))
  refine matchesEventsAt_snoc_run1 hex4.2.2.2 fun ids => ?_
  have hrs4 : runSteps (ss4Clean 64 64) (setupTrace r) = tr4Clean 64 64 := runTrace_ss4Clean hp 64 64
  rw [hrs4]
  refine ⟨rfl, rfl, trivial, trivial, (s4Clean_runs 64 64).1, ⟨ev1.input, ev4_exit_eq_ev1_input⟩, rfl,
    ⟨.recv, [m1Clean 64], .preKeyInner (sessionBaseKeys (tr4Clean 64 64) 54), none⟩,
    [], [⟨.accept, [randTerm 31 32], .single, none⟩], stepView_s4Clean_eq 64 64,
    ⟨rfl, m1Clean 64, p_c1, rfl, parsePreKeyWire_ev4, by decide +kernel,
      by have hpub_alice : DY.Libsignal.Composed.Refinement.pubBytes interp setup.aliceId = x25519PubBytesFast setup.aliceId :=
           interp_x25519Pub_real hReal (by decide +kernel)
         rw [hp.hsec0, hpub_alice]; decide +kernel,
      ⟨oClean.ek, oClean_ek_mem_sessionBaseKeys_tr4Clean 64 64, by rw [hb.ek.1]; decide +kernel⟩,
      by rw [hb.m1.1]; decide +kernel⟩,
    ⟨[], (fun _ h => nomatch h), ⟨ev4.coins, rfl⟩, .nil⟩, ?_, ?_, ?_⟩
  · unfold OutputsMatch
    rw [ev4_exit_eq_ev1_input, show ev4.cmd = .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩ from rfl]
    refine ⟨⟨.accept, [randTerm 31 32], .single, none⟩, rfl, rfl, ?_⟩
    dsimp only [List.map]; rw [gamma_randTerm_nz interp S (gClean g) (by decide)]; rfl
  · intro p hp_eq
    have hp_c1 := Option.some.inj (hp_eq.symm.trans parsePreKeyWire_ev4); subst hp_c1
    exact m1Clean_mem_recvReps_of_ak_real hc hReal hSpqr hp hex.1 (attackerKnows_c1_tr4Clean 64 64)
  · intro p hp_eq
    have hp_c1 := Option.some.inj (hp_eq.symm.trans parsePreKeyWire_ev4); subst hp_c1
    exact ⟨oClean.ek, oClean_ek_mem_bobDoneBaseKeys_tr4Clean 64 64, by rw [hb.ek.1]; decide +kernel⟩

/-! ## 5. Kyber Mismatch, Reselect, `bobTrials`, `whisperTrials`, & `ReadCollisionCli` Refutations -/

private theorem not_kyberMismatchOn_oClean_ct_real {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {p : PreKeyFields} {x : PreKeyRep}
    (hReal : RealPrimsMatch interp) (hp : FitsPins r) (hxct : x.ct = oClean.ct) :
    ¬ KyberMismatchOn interp r S (gClean g) p x := by
  have hct_eq : x.ct = (DY.PQKem.kemEncap r.pqpkPubTerm (randTerm 23 32)).1 := by
    rw [hxct, show r.pqpkPubTerm = pqpkBClean by unfold ProtocolSetup.pqpkPubTerm; rw [setupPublic_eq_of_fits hp 6, setupPublic_r0_6]]
    unfold oClean CompTrace.aliceOut DY.Libsignal.PQXDH.aliceAgreement; dsimp only; rw [setupTrace_r0_len]; rfl
  have hpk : r.opaqueBytes r.pqpkPubTerm = setup.kyberPk := hp.hpqpkPub
  have hsk : r.kyberSecB = setup.kyberSec := hp.hkyberSec
  have he : gamma interp S (gClean g) (randTerm 23 32) = dagBytes 69 := gamma_randTerm_nz interp S (gClean g) (by decide)
  exact not_kyberMismatchOn_of_kemEncap_bounded (maxExtra := defaultKyberFuel) (ct := dagBytes 70) (ss := dagBytes 71)
    hReal hct_eq (by rw [hpk]; decide +kernel) (by rw [hsk]; decide +kernel)
    (by rw [he]; decide +kernel) (by rw [hpk, he]; exact cert_kyber_enc) (by rw [hsk]; exact cert_kyber_dec)

private theorem hat26_tr3Clean :
    ((tr3Clean 64 64).at? 26 : Option DY.Network.ExecEntryT) = some (CompTrace.NetE oClean.ct) := by
  have liftEnc : ∀ {tr : ExecTrace} {me : DY.Participant} {stIdx cl : Nat}
      {st : TRState} {pqSalt : DY.Bytes} {i : Nat} {e : DY.Network.ExecEntryT},
      (tr.at? i : Option DY.Network.ExecEntryT) = some e →
      ((localEncTr tr me stIdx cl st pqSalt).at? i : Option DY.Network.ExecEntryT) = some e := by
    intro _ _ _ _ _ _ _ _ h; unfold localEncTr
    exact at?_append_of_some_loc (at?_append_of_some_loc (at?_append_of_some_loc
      (at?_append_of_some_loc (at?_append_of_some_loc (at?_append_of_some_loc (at?_append_of_some_loc h))))))
  refine liftEnc (liftEnc ?_)
  unfold tr1Clean localAliceStartTr
  exact at?_append_of_some_loc (at?_append_of_some_loc (at?_append_of_some_loc (at?_append_of_some_loc
    (at?_append_eq_of_eq _ _ (by have h := setupTrace_r0_len; simp only [length_append_entry]; omega)))))

private theorem not_stepReadsBobStart_s3Clean_real {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {input : HwBytes}
    (hReal : RealPrimsMatch interp) (hp : FitsPins r) :
    ¬ Symbolic.BugInjection.Proofs.RealPrims.NoCollision.StepReadsBobStartMismatch
        interp r S (gClean g) (runTrace r (ss3Clean 64 64)) input ⟨25, 26, 44⟩ := by
  have hpk : r.opaqueBytes r.pqpkPubTerm = setup.kyberPk := hp.hpqpkPub
  have hsk : r.kyberSecB = setup.kyberSec := hp.hkyberSec
  have he : gamma interp S (gClean g) (randTerm 23 32) = dagBytes 69 := gamma_randTerm_nz interp S (gClean g) (by decide)
  refine not_stepReadsCollisionOn_bobStart_real (e₀ := randTerm 23 32) (maxExtra := defaultKyberFuel)
    (ctBytes := dagBytes 70) (ssBytes := dagBytes 71) hReal ?_
    (by rw [hpk]; decide +kernel) (by rw [hsk]; decide +kernel)
    (by rw [he]; decide +kernel) (by rw [hpk, he]; exact cert_kyber_enc) (by rw [hsk]; exact cert_kyber_dec)
  intro ct hsent _
  rw [runTrace_ss3Clean hp, DY.Trace.getMessageSentAt_eq_1, hat26_tr3Clean] at hsent
  injection hsent with hct
  rw [← hct, show r.pqpkPubTerm = pqpkBClean by unfold ProtocolSetup.pqpkPubTerm; rw [setupPublic_eq_of_fits hp 6, setupPublic_r0_6]]
  unfold oClean CompTrace.aliceOut DY.Libsignal.PQXDH.aliceAgreement; dsimp only; rw [setupTrace_r0_len]; rfl

public theorem not_readCollisionCli_ss4Clean_real {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {evs : List CliEvent}
    (hReal : RealPrimsMatch interp) (hp : FitsPins r) :
    ¬ ReadCollisionCli interp r S (gClean g) (ss4Clean 64 64) evs := by
  rintro ⟨_, _, _, ss₁, ss₂, m, _, _, _, hss, _, _, _, hm_col⟩
  unfold ss4Clean at hss
  rcases ss₁ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩ <;> simp only [List.nil_append, List.cons_append, List.cons.injEq] at hss
  · rw [← hss.1] at hm_col; cases hm_col
  · rw [← hss.2.1] at hm_col; cases hm_col
  · rw [← hss.2.2.1] at hm_col; cases hm_col
  · rcases hss with ⟨rfl, rfl, rfl, rfl, _⟩; exact not_stepReadsBobStart_s3Clean_real hReal hp hm_col
  · simp at hss

public theorem not_reselectCollisionOn_c1_real {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr : ExecTrace} {vis : List VisEntry} {salts : List DY.Bytes}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S) (hp : FitsPins r) (hsetup : GhostAndSemMatchSetup interp r S g)
    (havail : ∀ st ∈ availableStates r0 tr,
      st = stA0Clean ∨ st = stA1Clean 64 ∨ st = stA2Clean 64 64 ∨
      st = stB3Clean 64 64 ∨ st = stB4Clean 64 64)
    (hsk : ∀ i, i < tr.length → ∀ s pk n seed rIdx srcIdx,
      tr.getEventAt DY.Libsignal.TripleRatchet.TREvent i = some (.SkippedKeyStored s pk n seed rIdx srcIdx) →
      pk = DY.DiffieHellman.dhPk stA0Clean.dhs ∧ n = 0 ∧ seed = (kdfCk stA0Clean.cks).2) :
    ¬ ReselectCollisionOn interp r S (gClean g) tr vis salts (m1Clean 64) := by
  have hb := cleanTmplBundle_of_fits (pts := cleanPts) hc hReal hSpqr hp hsetup (by simp) (by simp)
  have hγ_spk : gamma interp S (gClean g) oClean.spk = dagBytes 33 := hb.spkBPk.1
  have hγ_dhs : gamma interp S (gClean g) (DY.DiffieHellman.dhPk stA0Clean.dhs) = dagBytes 73 := hb.dhsAPk.1
  rintro ⟨msg, hparse, rk, hrk_mem, hγ_eq, hrk_ne, _⟩
  rw [parse_m1Clean] at hparse; injection hparse with hmsg; subst hmsg
  rw [storedRatchetKeys_eq_of_parties hp.ha hp.hb hp.hopk] at hrk_mem
  unfold storedRatchetKeys at hrk_mem
  have hmsg_rk : (msg1Clean 64).ratchetKey = DY.DiffieHellman.dhPk stA0Clean.dhs := rfl
  rcases List.mem_append.mp hrk_mem with hrk_av | hrk_sk
  · obtain ⟨st, hst_mem, hrk_recv⟩ := List.mem_flatMap.mp hrk_av
    rcases havail st hst_mem with rfl | rfl | rfl | rfl | rfl
    · simp only [stA0Clean, localAliceStartState, List.map_cons, List.map_nil, List.mem_singleton] at hrk_recv
      subst hrk_recv; rw [hmsg_rk, hγ_spk, hγ_dhs] at hγ_eq; exact absurd hγ_eq (by decide +kernel)
    · simp only [stA1Clean, localEncState, stA0Clean, localAliceStartState, List.map_cons, List.map_nil, List.mem_singleton] at hrk_recv
      subst hrk_recv; rw [hmsg_rk, hγ_spk, hγ_dhs] at hγ_eq; exact absurd hγ_eq (by decide +kernel)
    · simp only [stA2Clean, stA1Clean, localEncState, stA0Clean, localAliceStartState, List.map_cons, List.map_nil, List.mem_singleton] at hrk_recv
      subst hrk_recv; rw [hmsg_rk, hγ_spk, hγ_dhs] at hγ_eq; exact absurd hγ_eq (by decide +kernel)
    · simp only [stB3Clean, recvChainB3Clean, List.map_cons, List.map_nil, List.mem_singleton] at hrk_recv
      exact hrk_ne (hrk_recv.trans hmsg_rk.symm)
    · simp only [stB4Clean, stB3Clean, recvChainB3Clean, List.map_cons, List.map_nil, List.mem_singleton] at hrk_recv
      exact hrk_ne (hrk_recv.trans hmsg_rk.symm)
  · obtain ⟨i, hi_mem, hi_eq⟩ := List.mem_filterMap.mp hrk_sk
    cases hev : tr.getEventAt DY.Libsignal.TripleRatchet.TREvent i with
    | none => rw [hev] at hi_eq; cases hi_eq
    | some ev =>
      rw [hev] at hi_eq
      cases ev with
      | SkippedKeyStored s pk n seed rIdx srcIdx =>
        dsimp only at hi_eq
        split at hi_eq
        · injection hi_eq with hrk_pk
          exact hrk_ne (hrk_pk.symm.trans ((hsk i (List.mem_range.mp hi_mem) s pk n seed rIdx srcIdx hev).1.trans hmsg_rk.symm))
        · cases hi_eq
      | _ => cases hi_eq

private theorem gamma_trMsgKeys_congr_real {interp : ExternInterpretation}
    (S : OpaqueSymbolSemantics) (g : Ghost) (hReal : RealPrimsMatch interp)
    {salt₁ salt₂ : DY.Bytes} (seed : DY.Bytes)
    (hsalt : gamma interp S g salt₁ = gamma interp S g salt₂) :
    let mk₁ := trMsgKeys salt₁ seed
    let mk₂ := trMsgKeys salt₂ seed
    (gamma interp S g mk₁.cipherKey, gamma interp S g mk₁.macKey, gamma interp S g mk₁.iv) =
      (gamma interp S g mk₂.cipherKey, gamma interp S g mk₂.macKey, gamma interp S g mk₂.iv) := by
  dsimp only [trMsgKeys]
  have hprk : gamma interp S g (hmac salt₁ seed) = gamma interp S g (hmac salt₂ seed) := by
    rw [gamma_hmac_real S g hReal, gamma_hmac_real S g hReal, hsalt]
  rw [gamma_hkdfBlock1_real S g hReal, gamma_hkdfBlock1_real S g hReal,
      gamma_hkdfBlock2_real S g hReal, gamma_hkdfBlock2_real S g hReal,
      gamma_hkdfBlock3_real S g hReal, gamma_hkdfBlock3_real S g hReal, hprk]

private theorem computeMac_trMsgKeys_seed_inj {salt₁ seed₁ a₁ b₁ w₁ salt₂ seed₂ a₂ b₂ w₂ : DY.Bytes}
    (h : computeMac (trMsgKeys salt₁ seed₁).macKey a₁ b₁ w₁ =
      computeMac (trMsgKeys salt₂ seed₂).macKey a₂ b₂ w₂) : seed₁ = seed₂ := by
  have hkdf_inj : ∀ {s₁ i₁ s₂ i₂ : DY.Bytes}, DY.KdfExtract.kdfExtract s₁ i₁ = DY.KdfExtract.kdfExtract s₂ i₂ → s₁ = s₂ ∧ i₁ = i₂ := by
    intro s₁ i₁ s₂ i₂ heq
    have hv := congrArg (fun x : DY.Bytes => x.view? DY.KdfExtract.KdfExtract.SubF) heq
    dsimp only [DY.KdfExtract.kdfExtract] at hv; rw [DY.BytesView.view_pack, DY.BytesView.view_pack] at hv
    injection hv with hs; exact ⟨congrArg (·.salt) hs, congrArg (·.ikm) hs⟩
  have h1 := congrArg (fun x : DY.Bytes => x.view? DY.Trunc.Trunc8.SubF) h
  dsimp only [computeMac, DY.Trunc.trunc8] at h1; rw [DY.BytesView.view_pack, DY.BytesView.view_pack] at h1
  injection h1 with hs1
  exact (hkdf_inj (hkdf_inj (hkdf_inj (congrArg (·.input) hs1)).1).1).2

public theorem bobTrials_c2_eq {r : ProtocolSetup} {tr : ExecTrace} (hp : FitsPins r) :
    bobTrials r tr p_c2 ⟨oClean.ek, oClean.ct, m2Clean 64 64⟩ (msg2Clean 64 64) =
      [{ peerIk := stA0Clean.myIk, myIk := stA0Clean.peerIk,
         extra := [oClean.keys.rk, oClean.keys.ck, oClean.keys.pqr,
                   stA0Clean.cks, (stA2Clean 64 64).cks, (kdfCk stA0Clean.cks).2],
         ownSalts := [spqrKeyC2TrialClean],
         seed? := some (kdfCk (stA1Clean 64).cks).2 }] := by
  rw [bobTrials_eq_of_parties hp.ha hp.hb hp.hopk tr _ _ _ (by decide)]
  have hkeys :
      (let ss := (DY.Libsignal.PQXDH.errToOption (DY.PQKem.kemDecap pqskBClean oClean.ct)).getD
        (DY.PQKem.kemRejKey pqskBClean oClean.ct)
       DY.Libsignal.PQXDH.pqxdhKdf (DY.Libsignal.PQXDH.pqxdhIkm
         (DY.Libsignal.PQXDH.agree ikAPkClean spkBSkClean) (DY.Libsignal.PQXDH.agree oClean.ek ikBSkClean)
         (DY.Libsignal.PQXDH.agree oClean.ek spkBSkClean) none ss)) = oClean.keys := by
    have hba := Symbolic.Proofs.Tests.Shared.Composed.Runs.bobAgreement_honest ikASkClean
      (randTerm 22 32) ikBSkClean spkBSkClean pqskBClean (randTerm 23 32)
    unfold oClean CompTrace.aliceOut; dsimp only; rw [setupTrace_r0_len]
    unfold DY.Libsignal.PQXDH.bobAgreement at hba; exact Option.some.inj hba
  have hcc : (createChain oClean.keys.rk (msg2Clean 64 64).ratchetKey spkBSkClean).2 = stA0Clean.cks := by
    change (createChain oClean.keys.rk (DY.DiffieHellman.dhPk stA0Clean.dhs) spkBSkClean).2 = stA0Clean.cks
    rw [Symbolic.Proofs.Tests.Shared.Composed.Runs.createChain_comm]; rfl
  have hlow_ek : DY.Libsignal.PQXDH.x25519LowOrder oClean.ek = false := by
    unfold oClean CompTrace.aliceOut DY.Libsignal.PQXDH.aliceAgreement; dsimp only; rw [setupTrace_r0_len]
    exact x25519LowOrder_dhPk_false (randTerm 22 32)
  have hguard :
      (!(decide (DY.X25519.leValue (((p_c2.baseKey.take 33).drop 1).map BitVec.toNat) < DY.X25519.p25519) &&
          !DY.X25519.isLowOrderKey (((p_c2.baseKey.take 33).drop 1).map BitVec.toNat) &&
          !DY.Libsignal.PQXDH.x25519LowOrder oClean.ek &&
          decide ((msg2Clean 64 64).version = messageVersion) &&
          !DY.X25519.isLowOrderKey (p_c2.inner.senderRatchetKey.bytes.toList.map BitVec.toNat) &&
          !DY.X25519.x25519LowOrder (msg2Clean 64 64).ratchetKey &&
          (none : Option DY.Bytes).all fun s => !DY.Libsignal.PQXDH.opkUsedB tr r0.bob (DY.DiffieHellman.dhPk s))) = false := by
    have hlow_rk : DY.X25519.x25519LowOrder (msg2Clean 64 64).ratchetKey = false :=
      x25519LowOrder_dhPk_false stA0Clean.dhs
    rw [hlow_ek, hlow_rk, show (msg2Clean 64 64).version = messageVersion from rfl]
    dsimp only [Option.all]; decide +kernel
  obtain ⟨st_own, hown⟩ : ∃ st_own,
      DY.Spqr.spqrRecv (DY.Spqr.spqrInit oClean.keys.pqr spqrB2A) (msg2Clean 64 64).pqRatchet 2 =
        some (st_own, spqrKeyC2TrialClean) := by
    change ∃ st_own, DY.Spqr.spqrRecv (DY.Spqr.spqrInit oClean.keys.pqr spqrB2A) (pqm2Clean 64 64) 2 = some (st_own, spqrKeyC2TrialClean)
    unfold DY.Spqr.spqrRecv pqm2Clean spqrB2A spqrKeyC2TrialClean DY.Spqr.spqrInit
    rw [spqrEmptyMsg_sendMsg_false]
    simp only [Bool.false_eq_true, ↓reduceIte, DY.BytesView.view_pack,
      show DY.Spqr.spqrParamsDir? (DY.Spqr.encodeSpqrDirectionParams .b2a) = some .b2a by
        simp [DY.Spqr.spqrParamsDir?, DY.Spqr.encodeSpqrDirectionParams, DY.Literal.bytesToLiteral,
          DY.Literal.CanMkLiteral.bytesToLiteral, DY.Literal.literalToBytes, DY.Literal.CanMkLiteral.literalToBytes,
          _root_.DY.BytesView.view_pack, DY.Spqr.Direction.toByte]]
    exact ⟨_, rfl⟩
  unfold bobTrials
  rw [show p_c2.preKeyId = none by decide,
      show r0.ikAPubTerm = ikAPkClean by unfold ProtocolSetup.ikAPubTerm; simp [setupPublic, setupSent_r0_eq],
      show r0.ikBPubTerm = ikBPkClean by unfold ProtocolSetup.ikBPubTerm; simp [setupPublic, setupSent_r0_eq],
      show r0.ikBSecTerm = ikBSkClean by unfold ProtocolSetup.ikBSecTerm setupSecret; rw [setupRandoms_r0_eq]; rfl,
      show r0.spkSecTerm = spkBSkClean by unfold ProtocolSetup.spkSecTerm setupSecret; rw [setupRandoms_r0_eq]; rfl,
      show r0.pqskSecTerm = pqskBClean by unfold ProtocolSetup.pqskSecTerm setupSecret; rw [setupRandoms_r0_eq]; rfl]
  dsimp only [Option.map]; rw [hguard]; simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hkeys, hcc, show preKeySpqrIndex p_c2 = 2 by decide +kernel,
      show DY.Libsignal.TripleRatchet.consumeMessageKey
        { ratchetKey := (msg2Clean 64 64).ratchetKey, chainKey := stA0Clean.cks, index := 0, rIdx := 2 }
        (msg2Clean 64 64).counter = some ((kdfCk (stA1Clean 64).cks).2, recvChainB3Clean 64 64) from rfl, hown]; rfl

private theorem safeMemoReal_prefixTerms_clean {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace} {vis : List VisEntry}
    {pts : List DY.Bytes} (hp : FitsPins r) (hb : CleanTmplBundle interp S g pts)
    (hpt : plaintextTerms vis = [randTerm 31 32, randTerm 38 32])
    (hsend : (vis.filter (·.kind == .send)).flatMap (·.terms) =
      [oClean.ek, oClean.ct, m1Clean 64, oClean.ek, oClean.ct, m2Clean 64 64])
    (hst : ∀ ls ∈ storedStates r0 tr,
      ls = ⟨"alice", stA0Clean⟩ ∨ ls = ⟨"alice", stA1Clean 64⟩ ∨ ls = ⟨"alice", stA2Clean 64 64⟩ ∨
      ls = ⟨"bob", stB3Clean 64 64⟩ ∨ ls = ⟨"bob", stB4Clean 64 64⟩)
    (hsec_eq : storedSecrets tr = storedSecrets (tr3Clean 64 64)) :
    ∀ t ∈ prefixTerms r tr vis,
      SafeMemoReal interp S (gClean g) pts (cleanShapeFn interp S g) cleanMasterCs t := by
  obtain ⟨hsa0, hsa1, hsa2, hsb3, hsb4⟩ := safeMemoReal_allStates hb
  have hsec := safeMemoReal_storedSecrets_tr3Clean hb
  intro t ht; unfold prefixTerms principalTerms at ht
  rcases List.mem_append.mp ht with hprin | hpt_mem
  · rcases List.mem_append.mp hprin with h12 | hs_mem
    · rcases List.mem_append.mp h12 with hsend_mem | hst_mem
      · rw [hsend] at hsend_mem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hsend_mem
        rcases hsend_mem with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hb.ek.2
        · exact hb.ct.2
        · exact hb.m1.2
        · exact hb.ek.2
        · exact hb.ct.2
        · exact hb.m2.2
      · rw [storedStates_eq_of_parties hp.ha hp.hb hp.hopk] at hst_mem
        obtain ⟨ls, hls_mem, rfl⟩ := List.mem_map.mp hst_mem
        rcases hst ls hls_mem with rfl | rfl | rfl | rfl | rfl <;> assumption
    · rw [hsec_eq] at hs_mem; exact hsec t hs_mem
  · rw [hpt] at hpt_mem; simp only [List.mem_cons, List.not_mem_nil, or_false] at hpt_mem
    rcases hpt_mem with rfl | rfl; exact hb.pt1.2; exact hb.pt2.2

private theorem sab_trialGroup_mem {interp : ExternInterpretation}
    {S : OpaqueSymbolSemantics} {g : Ghost} {pts : List DY.Bytes} (hReal : RealPrimsMatch interp)
    {base macBase : Nat} {bsSalt bsSeed bsA bsB bsW : HwBytes} {salt seed a b w : DY.Bytes}
    (hsalt : SafeAndBytes interp S g pts cleanMasterCs bsSalt salt)
    (hseed : SafeAndBytes interp S g pts cleanMasterCs bsSeed seed)
    (ha : SafeAndBytes interp S g pts cleanMasterCs bsA a)
    (hb : SafeAndBytes interp S g pts cleanMasterCs bsB b)
    (hw : SafeAndBytes interp S g pts cleanMasterCs bsW w)
    (ht0 : cleanTagTerm base = trialGroupTagTerm salt seed a b w 0)
    (ht1 : cleanTagTerm (base + 1) = trialGroupTagTerm salt seed a b w 1)
    (ht2 : cleanTagTerm (base + 2) = trialGroupTagTerm salt seed a b w 2)
    (ht3 : cleanTagTerm (base + 3) = trialGroupTagTerm salt seed a b w 3)
    (ht4 : cleanTagTerm macBase = trialGroupTagTerm salt seed a b w 4)
    (ht5 : cleanTagTerm (macBase + 1) = trialGroupTagTerm salt seed a b w 5)
    (hsub : ∀ c ∈ trialGroupCands base macBase bsSalt bsSeed bsA bsB bsW, c ∈ cleanMasterCs) :
    SafeMemoReal interp S (gClean g) pts (cleanShapeFn interp S g) cleanMasterCs (trMsgKeys salt seed).cipherKey ∧
    SafeMemoReal interp S (gClean g) pts (cleanShapeFn interp S g) cleanMasterCs (trMsgKeys salt seed).macKey ∧
    SafeMemoReal interp S (gClean g) pts (cleanShapeFn interp S g) cleanMasterCs (trMsgKeys salt seed).iv ∧
    SafeMemoReal interp S (gClean g) pts (cleanShapeFn interp S g) cleanMasterCs (computeMac (trMsgKeys salt seed).macKey a b w) := by
  obtain ⟨dck, dmk, div, dmac⟩ := sab_trialGroup hReal hsalt hseed ha hb hw ht0 ht1 ht2 ht3 ht4 ht5 hsub
  exact ⟨dck.2, dmk.2, div.2, dmac.2⟩

public theorem safeMemoReal_c2_clean_bundle {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S) (hp : FitsPins r)
    (hsetup : GhostAndSemMatchSetup interp r S g) :
    (∀ t ∈ prefixTerms r (runTrace r (ss3Clean 64 64)) (vis3Clean 64 64),
      SafeMemoReal interp S (gClean g) cleanPts (cleanShapeFn interp S g) cleanMasterCs t) ∧
    (∀ t ∈ [oClean.ek, oClean.ct, m2Clean 64 64] ++
        (bobTrials r (runTrace r (ss3Clean 64 64)) p_c2 ⟨oClean.ek, oClean.ct, m2Clean 64 64⟩
          (msg2Clean 64 64)).flatMap
          (trialTerms (honestSaltsOf r (ss3Clean 64 64)) (msg2Clean 64 64)),
      SafeMemoReal interp S (gClean g) cleanPts (cleanShapeFn interp S g) cleanMasterCs t) := by
  have hb := cleanTmplBundle_of_fits (pts := cleanPts) hc hReal hSpqr hp hsetup
    (by simp) (by simp)
  obtain ⟨_, _, _, hp_serA, hp_serB, _⟩ := allCleanBytePins_props
  have hserA_raw := sab_congr_bs hb.serIkA hp_serA.symm
  have hserB_raw := sab_congr_bs hb.serIkB hp_serB.symm
  refine ⟨?_, ?_⟩
  · rw [runTrace_ss3Clean hp]
    exact safeMemoReal_prefixTerms_clean hp hb (plaintextTerms_vis3Clean 64 64)
      (sendTerms_vis3Clean 64 64)
      (fun ls hls => by
        rw [storedStates_tr3Clean_eq] at hls
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
        rcases hls with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))) rfl
  · intro t ht
    rw [runTrace_ss3Clean hp, honestSaltsOf_ss3Clean hp, bobTrials_c2_eq hp] at ht
    simp only [List.cons_append, List.nil_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.mem_cons] at ht
    rcases ht with rfl | rfl | rfl | ht_trial
    · exact hb.ek.2
    · exact hb.ct.2
    · exact hb.m2.2
    · refine safeMemoReal_trialTerms (fun u hu => ?_) hb.ct2.2
        (fun seed hseed salt hsalt => ?_) t ht_trial
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
        rcases hu with rfl | rfl | rfl | rfl | rfl | rfl
        · exact hb.keysRk.2
        · exact hb.keysCk.2
        · exact hb.keysPqr.2
        · exact hb.stA0Cks.2
        · exact hb.stA2Cks.2
        · exact hb.seed1.2
      · injection hseed with hseed_eq; subst hseed_eq
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsalt
        rcases hsalt with rfl | rfl | rfl
        · exact sab_trialGroup_mem hReal (base := 60) (macBase := 64)
            hb.zero32 hb.seed2 hserA_raw hserB_raw hb.wire2
            rfl rfl rfl rfl rfl rfl (fun _ => mem_tg60)
        · exact sab_trialGroup_mem hReal (base := 66) (macBase := 70)
            hb.salt1 hb.seed2 hserA_raw hserB_raw hb.wire2
            rfl rfl rfl rfl rfl rfl (fun _ => mem_tg66)
        · exact sab_trialGroup_mem hReal (base := 45) (macBase := 50)
            hb.salt2 hb.seed2 hserA_raw hserB_raw hb.wire2
            rfl rfl rfl rfl rfl rfl (fun _ => mem_tg45)

public theorem not_bobSessionStartCollides_c2_real {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S) (hp : FitsPins r) (hsetup : GhostAndSemMatchSetup interp r S g) :
    ¬ BobSessionStartCollidesOrImplicitRejectsOn interp r S (gClean g)
        (runTrace r (ss3Clean 64 64)) (vis3Clean 64 64)
        (honestSaltsOf r (ss3Clean 64 64)) p_c2 ⟨oClean.ek, oClean.ct, m2Clean 64 64⟩ := by
  unfold BobSessionStartCollidesOrImplicitRejectsOn; dsimp only; rw [parse_m2Clean]
  rintro (hkyb | hmemo | hmac)
  · exact not_kyberMismatchOn_oClean_ct_real hReal hp rfl hkyb
  · obtain ⟨hPref, hNew⟩ := safeMemoReal_c2_clean_bundle hc hReal hSpqr hp hsetup
    have hpts_eq : plaintextTerms (vis3Clean 64 64) ++ ([] : List DY.Bytes) = cleanPts := by
      simp [plaintextTerms_vis3Clean]
    exact not_memoCollisionOn_of_safeMemoReal (shapeFn := cleanShapeFn interp S g)
      masterCandOk_cleanMasterCs
      (fun t ht => hpts_eq ▸ hPref t ht)
      (fun t ht => hpts_eq ▸ hNew t ht) hmemo
  · rw [runTrace_ss3Clean hp, honestSaltsOf_ss3Clean hp, bobTrials_c2_eq hp] at hmac
    have hb := cleanTmplBundle_of_fits (pts := cleanPts) hc hReal hSpqr hp hsetup (by simp) (by simp)
    rcases hmac with ⟨ctx, hctx, seed, hseed, k, hk, _, _, hne⟩ |
        ⟨ctx, hctx, seed, hseed, _, _, _, ctx₀, hctx₀, seed₀, hseed₀, hne_seed, _⟩
    · rcases List.mem_singleton.mp hctx with rfl; injection hseed with rfl; rcases List.mem_singleton.mp hk with rfl
      exact hne (salt2Clean 64 64) (by simp)
        (gamma_trMsgKeys_congr_real S (gClean g) hReal _ (hb.salt2.1.trans hb.spqrKeyB3.1.symm))
    · rcases List.mem_singleton.mp hctx with rfl; rcases List.mem_singleton.mp hctx₀ with rfl
      cases hseed; cases hseed₀; exact hne_seed rfl

public theorem whisperTrials_c1_cases {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {tr : ExecTrace}
    (hp : FitsPins r)
    (hspk_ne_dhs_γ :
      gamma interp S (gClean g) oClean.spk ≠ gamma interp S (gClean g) (msg1Clean 64).ratchetKey)
    (havail : ∀ st ∈ availableStates r0 tr,
      st = stA0Clean ∨ st = stA1Clean 64 ∨ st = stA2Clean 64 64 ∨
      st = stB3Clean 64 64 ∨ st = stB4Clean 64 64)
    (hsk : ∀ i, i < tr.length → ∀ s pk n seed rIdx srcIdx,
      tr.getEventAt DY.Libsignal.TripleRatchet.TREvent i =
        some (.SkippedKeyStored s pk n seed rIdx srcIdx) →
      pk = DY.DiffieHellman.dhPk stA0Clean.dhs ∧ n = 0 ∧ seed = (kdfCk stA0Clean.cks).2) :
    ∀ ctx ∈ whisperTrials interp r S (gClean g) tr (msg1Clean 64),
      (ctx.peerIk = stA0Clean.peerIk ∧ ctx.myIk = stA0Clean.myIk ∧
       (ctx.extra = [(createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).1,
                     (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2,
                     (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).1] ∨
        ctx.extra = [(createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2,
                     (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).1]) ∧
       ctx.seed? = some (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).2 ∧
       (∀ k ∈ ctx.ownSalts,
         k = ({ st := stA0Clean.spqr, msg := pqm1Clean 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack ∨
         k = ({ st := (stA1Clean 64).spqr, msg := pqm1Clean 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack ∨
         k = ({ st := (stA2Clean 64 64).spqr, msg := pqm1Clean 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack)) ∨
      (ctx.extra = [(stA2Clean 64 64).cks] ∧ ctx.ownSalts = [] ∧ ctx.seed? = none) ∨
      (ctx.peerIk = stA0Clean.myIk ∧ ctx.myIk = stA0Clean.peerIk ∧
       ctx.extra = [] ∧ ctx.seed? = some (kdfCk stA0Clean.cks).2 ∧
       (∀ k ∈ ctx.ownSalts,
         k = ({ st := (stB3Clean 64 64).spqr, msg := pqm1Clean 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack ∨
         k = ({ st := (stB4Clean 64 64).spqr, msg := pqm1Clean 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack)) := by
  have hfindA0 : DY.Libsignal.TripleRatchet.findRecvChain stA0Clean.recv (msg1Clean 64).ratchetKey = none := by
    simp [stA0Clean, localAliceStartState, DY.Libsignal.TripleRatchet.findRecvChain,
      show oClean.spk ≠ (msg1Clean 64).ratchetKey from fun h => hspk_ne_dhs_γ (congrArg _ h)]
  have hfiltA0 : (stA0Clean.toDRState.recv.filter fun c =>
      decide (gamma interp S (gClean g) c.ratchetKey = gamma interp S (gClean g) (msg1Clean 64).ratchetKey)) = [] := by
    simp [stA0Clean, localAliceStartState, hspk_ne_dhs_γ]
  have hlow : DY.X25519.x25519LowOrder (msg1Clean 64).ratchetKey = false :=
    x25519LowOrder_dhPk_false stA0Clean.dhs
  have hhalfA0 : DY.Libsignal.TripleRatchet.recvHalfStep stA0Clean.toDRState (msg1Clean 64).ratchetKey =
      some ((createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).1,
            { ratchetKey := (msg1Clean 64).ratchetKey,
              chainKey := (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2,
              index := 0, rIdx := stA0Clean.rIdx + 2 }) := by
    unfold DY.Libsignal.TripleRatchet.recvHalfStep; rw [hlow]; rfl
  intro ctx hctx
  have hcnt0 : (msg1Clean 64).counter = 0 := rfl
  unfold whisperTrials at hctx; rw [availableStates_eq_of_parties hp.ha hp.hb hp.hopk] at hctx
  simp only [show (msg1Clean 64).version = messageVersion from rfl, ↓reduceIte, List.mem_flatMap] at hctx
  obtain ⟨st, hst_mem, hctx_st⟩ := hctx
  rw [ownKeys_eq_of_parties hp.ha hp.hb hp.hopk] at hctx_st
  have hownA : ∀ {stA : TRState}, stA.initiator = true → ∀ k ∈ ownKeys r0 tr stA (msg1Clean 64),
      k = ({ st := stA0Clean.spqr, msg := pqm1Clean 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack ∨
      k = ({ st := (stA1Clean 64).spqr, msg := pqm1Clean 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack ∨
      k = ({ st := (stA2Clean 64 64).spqr, msg := pqm1Clean 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack := by
    intro stA hinit k hk; obtain ⟨st', hst'_f, rfl⟩ := List.mem_map.mp hk
    obtain ⟨hst'_av, hst'_i⟩ := List.mem_filter.mp hst'_f; rw [hinit, beq_iff_eq] at hst'_i
    rcases havail st' hst'_av with rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr (Or.inl rfl) | exact Or.inr (Or.inr rfl) | cases hst'_i
  have hownB : ∀ {stB : TRState}, stB.initiator = false → ∀ k ∈ ownKeys r0 tr stB (msg1Clean 64),
      k = ({ st := (stB3Clean 64 64).spqr, msg := pqm1Clean 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack ∨
      k = ({ st := (stB4Clean 64 64).spqr, msg := pqm1Clean 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack := by
    intro stB hinit k hk; obtain ⟨st', hst'_f, rfl⟩ := List.mem_map.mp hk
    obtain ⟨hst'_av, hst'_i⟩ := List.mem_filter.mp hst'_f; rw [hinit, beq_iff_eq] at hst'_i
    rcases havail st' hst'_av with rfl | rfl | rfl | rfl | rfl <;> first | exact Or.inl rfl | exact Or.inr rfl | cases hst'_i
  rcases List.mem_append.mp hctx_st with hchain | hsk_mem
  · rcases havail st hst_mem with rfl | rfl | rfl | rfl | rfl
    · rw [hfiltA0, hfindA0, hhalfA0] at hchain
      simp only [List.nil_append, List.map_cons, List.map_nil, List.mem_singleton, hcnt0,
        DY.Libsignal.TripleRatchet.consumeMessageKey, show ¬ ((0 : UInt32) < 0) by decide,
        show ¬ ((0 : UInt32) = DY.Libsignal.TripleRatchet.u32Max) by decide, ↓reduceIte,
        DY.Libsignal.TripleRatchet.skippedSeeds] at hchain
      subst hchain; exact Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, hownA rfl⟩
    · change ctx ∈ _ at hchain
      rw [show ((stA1Clean 64).toDRState.recv.filter _) = [] from hfiltA0,
          show DY.Libsignal.TripleRatchet.findRecvChain (stA1Clean 64).recv _ = none from hfindA0,
          show DY.Libsignal.TripleRatchet.recvHalfStep (stA1Clean 64).toDRState _ = _ from hhalfA0] at hchain
      simp only [List.nil_append, List.map_cons, List.map_nil, List.mem_singleton, hcnt0,
        DY.Libsignal.TripleRatchet.consumeMessageKey, show ¬ ((0 : UInt32) < 0) by decide,
        show ¬ ((0 : UInt32) = DY.Libsignal.TripleRatchet.u32Max) by decide, ↓reduceIte,
        DY.Libsignal.TripleRatchet.skippedSeeds] at hchain
      subst hchain; exact Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, hownA rfl⟩
    · rw [show ((stA2Clean 64 64).toDRState.recv.filter _) = [] from hfiltA0,
          show DY.Libsignal.TripleRatchet.findRecvChain (stA2Clean 64 64).recv _ = none from hfindA0,
          show DY.Libsignal.TripleRatchet.recvHalfStep (stA2Clean 64 64).toDRState _ = _ from hhalfA0] at hchain
      simp only [List.nil_append, List.map_cons, List.map_nil, List.mem_singleton, hcnt0,
        DY.Libsignal.TripleRatchet.consumeMessageKey, show ¬ ((0 : UInt32) < 0) by decide,
        show ¬ ((0 : UInt32) = DY.Libsignal.TripleRatchet.u32Max) by decide, ↓reduceIte,
        DY.Libsignal.TripleRatchet.skippedSeeds] at hchain
      subst hchain; exact Or.inl ⟨rfl, rfl, Or.inr rfl, rfl, hownA rfl⟩
    · have hfindB : DY.Libsignal.TripleRatchet.findRecvChain (stB3Clean 64 64).recv (msg1Clean 64).ratchetKey = some (recvChainB3Clean 64 64) := by
        simp [stB3Clean, recvChainB3Clean, DY.Libsignal.TripleRatchet.findRecvChain]; rfl
      rw [hfindB] at hchain
      simp only [stB3Clean, recvChainB3Clean, List.filter_cons, List.filter_nil, List.append_nil] at hchain
      split at hchain
      · simp only [List.map_cons, List.map_nil, List.mem_singleton, hcnt0,
          DY.Libsignal.TripleRatchet.consumeMessageKey, show (0 : UInt32) < 2 by decide, ↓reduceIte] at hchain
        subst hchain; exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      · simp at hchain
    · have hfindB : DY.Libsignal.TripleRatchet.findRecvChain (stB4Clean 64 64).recv (msg1Clean 64).ratchetKey = some (recvChainB3Clean 64 64) := by
        simp [stB4Clean, stB3Clean, recvChainB3Clean, DY.Libsignal.TripleRatchet.findRecvChain]; rfl
      rw [hfindB] at hchain
      simp only [stB4Clean, stB3Clean, recvChainB3Clean, List.filter_cons, List.filter_nil, List.append_nil] at hchain
      split at hchain
      · simp only [List.map_cons, List.map_nil, List.mem_singleton, hcnt0,
          DY.Libsignal.TripleRatchet.consumeMessageKey, show (0 : UInt32) < 2 by decide, ↓reduceIte] at hchain
        subst hchain; exact Or.inr (Or.inl ⟨rfl, rfl, rfl⟩)
      · simp at hchain
  · obtain ⟨i, hi_mem, hi_eq⟩ := List.mem_filterMap.mp hsk_mem
    cases hev : tr.getEventAt DY.Libsignal.TripleRatchet.TREvent i with
    | none => rw [hev] at hi_eq; cases hi_eq
    | some ev =>
      rw [hev] at hi_eq
      cases ev with
      | SkippedKeyStored s pk n seed rIdx srcIdx =>
        obtain ⟨rfl, rfl, rfl⟩ := hsk i (List.mem_range.mp hi_mem) s pk n seed rIdx srcIdx hev
        dsimp only at hi_eq
        split at hi_eq
        · rename_i hcond; injection hi_eq with hctx_eq; subst hctx_eq
          rcases havail st hst_mem with rfl | rfl | rfl | rfl | rfl
          · have hc1 : (DY.Libsignal.TripleRatchet.findRecvChain stA0Clean.recv (msg1Clean 64).ratchetKey).isSome = true := hcond.1
            rw [hfindA0] at hc1; cases hc1
          · have hc1 : (DY.Libsignal.TripleRatchet.findRecvChain stA0Clean.recv (msg1Clean 64).ratchetKey).isSome = true := hcond.1
            rw [hfindA0] at hc1; cases hc1
          · have hc1 : (DY.Libsignal.TripleRatchet.findRecvChain stA0Clean.recv (msg1Clean 64).ratchetKey).isSome = true := hcond.1
            rw [hfindA0] at hc1; cases hc1
          · refine Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, fun k hk => ?_⟩)
            split at hk; exact hownB rfl k hk; cases hk
          · refine Or.inr (Or.inr ⟨rfl, rfl, rfl, rfl, fun k hk => ?_⟩)
            split at hk; exact hownB rfl k hk; cases hk
        · cases hi_eq
      | _ => cases hi_eq

public theorem safeMemoReal_c1_clean_bundle {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr : ExecTrace} {vis : List VisEntry}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S) (hp : FitsPins r)
    (hsetup : GhostAndSemMatchSetup interp r S g)
    (hpt : plaintextTerms vis = [randTerm 31 32, randTerm 38 32])
    (hsend : (vis.filter (·.kind == .send)).flatMap (·.terms) =
      [oClean.ek, oClean.ct, m1Clean 64, oClean.ek, oClean.ct, m2Clean 64 64])
    (hst : ∀ ls ∈ storedStates r0 tr,
      ls = ⟨"alice", stA0Clean⟩ ∨ ls = ⟨"alice", stA1Clean 64⟩ ∨ ls = ⟨"alice", stA2Clean 64 64⟩ ∨
      ls = ⟨"bob", stB3Clean 64 64⟩ ∨ ls = ⟨"bob", stB4Clean 64 64⟩)
    (hsec_eq : storedSecrets tr = storedSecrets (tr3Clean 64 64))
    (havail : ∀ st ∈ availableStates r0 tr,
      st = stA0Clean ∨ st = stA1Clean 64 ∨ st = stA2Clean 64 64 ∨
      st = stB3Clean 64 64 ∨ st = stB4Clean 64 64)
    (hsk : ∀ i, i < tr.length → ∀ s pk n seed rIdx srcIdx,
      tr.getEventAt DY.Libsignal.TripleRatchet.TREvent i =
        some (.SkippedKeyStored s pk n seed rIdx srcIdx) →
      pk = DY.DiffieHellman.dhPk stA0Clean.dhs ∧ n = 0 ∧ seed = (kdfCk stA0Clean.cks).2) :
    (∀ t ∈ prefixTerms r tr vis,
      SafeMemoReal interp S (gClean g) cleanPts (cleanShapeFn interp S g) cleanMasterCs t) ∧
    (∀ t ∈ m1Clean 64 ::
        (whisperTrials interp r S (gClean g) tr (msg1Clean 64)).flatMap
          (trialTerms [DY.Spqr.zeroKey, salt1Clean 64, salt2Clean 64 64] (msg1Clean 64)),
      SafeMemoReal interp S (gClean g) cleanPts (cleanShapeFn interp S g) cleanMasterCs t) := by
  have hb := cleanTmplBundle_of_fits (pts := cleanPts) hc hReal hSpqr hp hsetup
    (by simp) (by simp)
  have hspk_ne_dhs_γ :
      gamma interp S (gClean g) oClean.spk ≠ gamma interp S (gClean g) (msg1Clean 64).ratchetKey := by
    rw [show gamma interp S (gClean g) oClean.spk = dagBytes 33 from hb.spkBPk.1,
        show gamma interp S (gClean g) (msg1Clean 64).ratchetKey = dagBytes 73 from hb.dhsAPk.1]
    decide +kernel
  have hctx_cases := whisperTrials_c1_cases hp hspk_ne_dhs_γ havail hsk
  obtain ⟨_, _, _, hp_serA, hp_serB, _⟩ := allCleanBytePins_props
  have hserA_raw := sab_congr_bs hb.serIkA hp_serA.symm
  have hserB_raw := sab_congr_bs hb.serIkB hp_serB.symm
  refine ⟨safeMemoReal_prefixTerms_clean hp hb hpt hsend hst hsec_eq, fun t ht => ?_⟩
  rcases List.mem_cons.mp ht with rfl | htr_mem
  · exact hb.m1.2
  · obtain ⟨ctx, hctx, ht_ctx⟩ := List.mem_flatMap.mp htr_mem
    rcases hctx_cases ctx hctx with
      ⟨hpIk, hmIk, hextra_eq, hseed_eq, _⟩ | ⟨hextra_eq, _, hseed_eq⟩ |
      ⟨hpIk, hmIk, hextra_eq, hseed_eq, _⟩
    · refine safeMemoReal_trialTerms (fun u hu => ?_) hb.ct1.2
        (fun seed hs salt hsalt => ?_) t ht_ctx
      · rcases hextra_eq with hex1 | hex2
        · rw [hex1] at hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl | rfl
          · exact hb.selfARk.2
          · exact hb.selfACkr.2
          · exact hb.selfACk1.2
        · rw [hex2] at hu; simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
          rcases hu with rfl | rfl
          · exact hb.selfACkr.2
          · exact hb.selfACk1.2
      · rw [hseed_eq] at hs; have hs_eq := (Option.some.inj hs).symm; subst hs_eq
        rw [hpIk, hmIk]
        have hself_tag :
            (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).2 =
              cleanTagTerm 58 := by
          change (kdfCk (createChain stA0Clean.rk (DY.DiffieHellman.dhPk stA0Clean.dhs)
            stA0Clean.dhs).2).2 = cleanTagTerm 58
          rw [show stA0Clean.dhs = randTerm 24 32 by
            unfold stA0Clean localAliceStartState; dsimp only; rw [setupTrace_r0_len]]
          rfl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hsalt
        rcases hsalt with rfl | rfl | rfl
        · exact sab_trialGroup_mem hReal (base := 72) (macBase := 76)
            hb.zero32 hb.selfASeed hserB_raw hserA_raw hb.wire1
            (by rw [hself_tag]; rfl) (by rw [hself_tag]; rfl) (by rw [hself_tag]; rfl)
            (by rw [hself_tag]; rfl) (by rw [hself_tag]; rfl) (by rw [hself_tag]; rfl)
            (fun _ => mem_tg72)
        · exact sab_trialGroup_mem hReal (base := 78) (macBase := 82)
            hb.salt1 hb.selfASeed hserB_raw hserA_raw hb.wire1
            (by rw [hself_tag]; rfl) (by rw [hself_tag]; rfl) (by rw [hself_tag]; rfl)
            (by rw [hself_tag]; rfl) (by rw [hself_tag]; rfl) (by rw [hself_tag]; rfl)
            (fun _ => mem_tg78)
        · exact sab_trialGroup_mem hReal (base := 84) (macBase := 88)
            hb.salt2 hb.selfASeed hserB_raw hserA_raw hb.wire1
            (by rw [hself_tag]; rfl) (by rw [hself_tag]; rfl) (by rw [hself_tag]; rfl)
            (by rw [hself_tag]; rfl) (by rw [hself_tag]; rfl) (by rw [hself_tag]; rfl)
            (fun _ => mem_tg84)
    · refine safeMemoReal_trialTerms
        (fun u hu => by
          rw [hextra_eq] at hu; rcases List.mem_singleton.mp hu with rfl; exact hb.stA2Cks.2)
        hb.ct1.2 (fun _ hs => by rw [hseed_eq] at hs; cases hs) t ht_ctx
    · refine safeMemoReal_trialTerms (fun u hu => by rw [hextra_eq] at hu; cases hu) hb.ct1.2
        (fun seed hs salt hsalt => ?_) t ht_ctx
      rw [hseed_eq] at hs; have hs_eq := (Option.some.inj hs).symm; subst hs_eq
      rw [hpIk, hmIk]
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hsalt
      rcases hsalt with rfl | rfl | rfl
      · exact sab_trialGroup_mem hReal (base := 90) (macBase := 94)
          hb.zero32 hb.seed1 hserA_raw hserB_raw hb.wire1
          rfl rfl rfl rfl rfl rfl (fun _ => mem_tg90)
      · exact sab_trialGroup_mem hReal (base := 36) (macBase := 41)
          hb.salt1 hb.seed1 hserA_raw hserB_raw hb.wire1
          rfl rfl rfl rfl rfl rfl (fun _ => mem_tg36)
      · exact sab_trialGroup_mem hReal (base := 96) (macBase := 100)
          hb.salt2 hb.seed1 hserA_raw hserB_raw hb.wire1
          rfl rfl rfl rfl rfl rfl (fun _ => mem_tg96)

public theorem not_recvCollisionOn_c1_of_clean_real {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    {tr : ExecTrace} {vis : List VisEntry}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S) (hp : FitsPins r) (hsetup : GhostAndSemMatchSetup interp r S g)
    (hpt : plaintextTerms vis = [randTerm 31 32, randTerm 38 32])
    (hsend : (vis.filter (·.kind == .send)).flatMap (·.terms) =
      [oClean.ek, oClean.ct, m1Clean 64, oClean.ek, oClean.ct, m2Clean 64 64])
    (hst : ∀ ls ∈ storedStates r0 tr,
      ls = ⟨"alice", stA0Clean⟩ ∨ ls = ⟨"alice", stA1Clean 64⟩ ∨ ls = ⟨"alice", stA2Clean 64 64⟩ ∨
      ls = ⟨"bob", stB3Clean 64 64⟩ ∨ ls = ⟨"bob", stB4Clean 64 64⟩)
    (hsec_eq : storedSecrets tr = storedSecrets (tr3Clean 64 64))
    (havail : ∀ st ∈ availableStates r0 tr,
      st = stA0Clean ∨ st = stA1Clean 64 ∨ st = stA2Clean 64 64 ∨
      st = stB3Clean 64 64 ∨ st = stB4Clean 64 64)
    (hsk : ∀ i, i < tr.length → ∀ s pk n seed rIdx srcIdx,
      tr.getEventAt DY.Libsignal.TripleRatchet.TREvent i = some (.SkippedKeyStored s pk n seed rIdx srcIdx) →
      pk = DY.DiffieHellman.dhPk stA0Clean.dhs ∧ n = 0 ∧ seed = (kdfCk stA0Clean.cks).2) :
    ¬ RecvCollisionOn interp r S (gClean g) tr vis
        [DY.Spqr.zeroKey, salt1Clean 64, salt2Clean 64 64] (m1Clean 64) := by
  unfold RecvCollisionOn; dsimp only; rw [parse_m1Clean]
  have hb := cleanTmplBundle_of_fits (pts := cleanPts) hc hReal hSpqr hp hsetup
    (by simp) (by simp)
  have hspk_ne_dhs_γ :
      gamma interp S (gClean g) oClean.spk ≠ gamma interp S (gClean g) (msg1Clean 64).ratchetKey := by
    rw [show gamma interp S (gClean g) oClean.spk = dagBytes 33 from hb.spkBPk.1,
        show gamma interp S (gClean g) (msg1Clean 64).ratchetKey = dagBytes 73 from hb.dhsAPk.1]
    decide +kernel
  have hctx_cases := whisperTrials_c1_cases hp hspk_ne_dhs_γ havail hsk
  rintro (hmemo | hmac)
  · obtain ⟨hPref, hNew⟩ :=
      safeMemoReal_c1_clean_bundle hc hReal hSpqr hp hsetup hpt hsend hst hsec_eq havail hsk
    have hpts_eq : plaintextTerms vis ++ ([] : List DY.Bytes) = cleanPts := by
      simp [hpt]
    exact not_memoCollisionOn_of_safeMemoReal (shapeFn := cleanShapeFn interp S g)
      masterCandOk_cleanMasterCs
      (fun t ht => hpts_eq ▸ hPref t ht)
      (fun t ht => hpts_eq ▸ hNew t ht) hmemo
  · have hγ_mac1 := hb.mac1.1; have hγ_wire1 := hb.wire1.1
    have hγ_serIkA := hb.serIkA.1; have hγ_serIkB := hb.serIkB.1
    have hγ_salt1 := hb.salt1.1; have hγ_salt2 := hb.salt2.1
    have hγ_zero : gamma interp S (gClean g) DY.Spqr.zeroKey = bs_zero32 := hb.zero32.1
    have hγ_selfSeed_eq := hb.selfASeed.1; have hγ_seed1_eq := hb.seed1.1
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hne_self_0, hne_self_1, hne_self_2, hne_self_b2a1, hne_bob_0⟩ := allCleanBytePins_props
    have hγ_recvKey_A : ∀ {k : DY.Bytes},
        (k = ({ st := stA0Clean.spqr, msg := pqm1Clean 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack ∨
         k = ({ st := (stA1Clean 64).spqr, msg := pqm1Clean 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack ∨
         k = ({ st := (stA2Clean 64 64).spqr, msg := pqm1Clean 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack) →
        gamma interp S (gClean g) k = lit_saltB2A1 := by
      rintro k (rfl | rfl | rfl); exact hb.spqrRecvKey_A0; exact hb.spqrRecvKey_A1; exact hb.spqrRecvKey_A2
    have hγ_recvKey_B : ∀ {k : DY.Bytes},
        (k = ({ st := (stB3Clean 64 64).spqr, msg := pqm1Clean 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack ∨
         k = ({ st := (stB4Clean 64 64).spqr, msg := pqm1Clean 64 } : DY.Spqr.RecvKey.SubF DY.Bytes).pack) →
        gamma interp S (gClean g) k = dagBytes 21 ∨ gamma interp S (gClean g) k = bs_zero32 := by
      rintro k (rfl | rfl); exact Or.inl hb.spqrRecvKey_B3; exact hb.spqrRecvKey_B4
    have halice_mac_ne : ∀ {salt : DY.Bytes},
        (gamma interp S (gClean g) salt = bs_zero32 ∨ gamma interp S (gClean g) salt = dagBytes 21 ∨
         gamma interp S (gClean g) salt = dagBytes 23 ∨ gamma interp S (gClean g) salt = lit_saltB2A1) →
        gamma interp S (gClean g)
          (computeMac (trMsgKeys salt (kdfCk (createChain stA0Clean.rk (msg1Clean 64).ratchetKey stA0Clean.dhs).2).2).macKey
            stA0Clean.peerIk stA0Clean.myIk (msg1Clean 64).wire) ≠ gamma interp S (gClean g) (msg1Clean 64).mac := by
      intro salt hsalt_γ heq
      rw [gamma_computeMac_trMsgKeys_real S (gClean g) hReal, hγ_selfSeed_eq, hγ_serIkB, hγ_serIkA, hγ_wire1, hγ_mac1] at heq
      rcases hsalt_γ with hs0 | hs1 | hs2 | hsb2a
      · rw [hs0] at heq; exact hne_self_0 heq
      · rw [hs1] at heq; exact hne_self_1 heq
      · rw [hs2] at heq; exact hne_self_2 heq
      · rw [hsb2a] at heq; exact hne_self_b2a1 heq
    have hbob_zero_mac_ne : ∀ {salt : DY.Bytes}, gamma interp S (gClean g) salt = bs_zero32 →
        gamma interp S (gClean g) (computeMac (trMsgKeys salt (kdfCk stA0Clean.cks).2).macKey
          stA0Clean.myIk stA0Clean.peerIk (msg1Clean 64).wire) ≠ gamma interp S (gClean g) (msg1Clean 64).mac := by
      intro salt hs0 heq
      rw [gamma_computeMac_trMsgKeys_real S (gClean g) hReal, hs0, hγ_seed1_eq, hγ_serIkA, hγ_serIkB, hγ_wire1, hγ_mac1] at heq
      exact hne_bob_0 heq
    rcases hmac with ⟨ctx, hctx, seed, hseed, k, hk, hmac_eq, _, hne_keys⟩ |
        ⟨ctx, hctx, seed, hseed, k, hk, hmac_eq, ctx₀, hctx₀, seed₀, hseed₀, hne_seed, hdisj⟩
    · rcases hctx_cases ctx hctx with ⟨hpIk, hmIk, _, hs_eq, hown⟩ | ⟨_, _, hs_eq⟩ | ⟨hpIk, hmIk, _, hs_eq, hown⟩
      · have hsd : seed = _ := Option.some.inj (hseed.symm.trans hs_eq); subst hsd; rw [hpIk, hmIk] at hmac_eq
        exact halice_mac_ne (Or.inr (Or.inr (Or.inr (hγ_recvKey_A (hown k hk))))) hmac_eq
      · rw [hs_eq] at hseed; cases hseed
      · have hsd : seed = _ := Option.some.inj (hseed.symm.trans hs_eq); subst hsd; rw [hpIk, hmIk] at hmac_eq
        rcases hγ_recvKey_B (hown k hk) with hk21 | hk0
        · exact hne_keys (salt1Clean 64) (by simp) (gamma_trMsgKeys_congr_real S (gClean g) hReal _ (hγ_salt1.trans hk21.symm))
        · exact hbob_zero_mac_ne hk0 hmac_eq
    · have hseed_bob : seed = (kdfCk stA0Clean.cks).2 := by
        rcases hctx_cases ctx hctx with ⟨hpIk, hmIk, _, hs_eq, hown⟩ | ⟨_, _, hs_eq⟩ | ⟨_, _, _, hs_eq, _⟩
        · have hsd : seed = _ := Option.some.inj (hseed.symm.trans hs_eq); subst hsd; rw [hpIk, hmIk] at hmac_eq
          exact False.elim (halice_mac_ne (Or.inr (Or.inr (Or.inr (hγ_recvKey_A (hown k hk))))) hmac_eq)
        · rw [hs_eq] at hseed; cases hseed
        · exact Option.some.inj (hseed.symm.trans hs_eq)
      subst hseed_bob
      rcases hctx_cases ctx₀ hctx₀ with ⟨hpIk₀, hmIk₀, _, hs₀_eq, hown₀⟩ | ⟨_, _, hs₀_eq⟩ | ⟨_, _, _, hs₀_eq, _⟩
      · have hsd₀ : seed₀ = _ := Option.some.inj (hseed₀.symm.trans hs₀_eq); subst hsd₀
        rcases hdisj with ⟨salt₀, hsalt₀, hmac₀⟩ | ⟨_, _, _, _, hmsg_eq, _⟩
        · rw [hpIk₀, hmIk₀] at hmac₀
          rcases List.mem_append.mp hsalt₀ with hown_m | hhon_m
          · exact halice_mac_ne (Or.inr (Or.inr (Or.inr (hγ_recvKey_A (hown₀ salt₀ hown_m))))) hmac₀
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hhon_m
            rcases hhon_m with rfl | rfl | rfl
            · exact halice_mac_ne (Or.inl hγ_zero) hmac₀
            · exact halice_mac_ne (Or.inr (Or.inl hγ_salt1)) hmac₀
            · exact halice_mac_ne (Or.inr (Or.inr (Or.inl hγ_salt2))) hmac₀
        · exact hne_seed (congrArg (gamma interp S (gClean g)) (computeMac_trMsgKeys_seed_inj hmsg_eq))
      · rw [hs₀_eq] at hseed₀; cases hseed₀
      · have hsd₀ : seed₀ = _ := Option.some.inj (hseed₀.symm.trans hs₀_eq); subst hsd₀; exact hne_seed rfl

private theorem matchesEvents_ss4Clean_vis_eq_real {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g' : Ghost}
    {evs₁ : List CliEvent} {ev : RunEvent} {evs₂ : List CliEvent} {vis₁ : List VisEntry}
    (hp : FitsPins r)
    (hevs : ([.run ev0, .run ev1, .run ev2, .run ev3, .run ev4] : List CliEvent) = evs₁ ++ .run ev :: evs₂)
    (hM : MatchesEvents interp r S g' (setupTrace r) (ss4Clean 64 64) evs₁ vis₁) :
    vis₁ = vis4Clean 64 64 := by
  have hnil_false : ∀ {ids tr s' ss' v'}, s'.cls = .party → ¬ MatchesEventsAt interp r S g' ids tr (s' :: ss') [] v' := by
    intro ids tr s' ss' v' hs' hm
    generalize hss_eq : (s' :: ss' : List Step) = ss_all at hm
    generalize hevs_eq : ([] : List CliEvent) = evs_all at hm
    cases hm with
    | nil hinv => subst hss_eq; have := hinv s' List.mem_cons_self; rw [hs'] at this; cases this
    | run1 _ _ _ | run0 _ _ _ | env _ _ _ => cases hevs_eq
  unfold MatchesEvents ss4Clean at hM; rw [setupTrace_eq_of_fits hp] at hM
  rcases evs₁ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, rest4⟩⟩⟩⟩⟩
  · exact False.elim (hnil_false rfl hM)
  · simp only [List.cons_append, List.cons.injEq] at hevs; rcases hevs with ⟨rfl, _⟩
    obtain ⟨_, rfl, hM1⟩ := partyStep_matchesEventsAt_run1 rfl (fun h => h _ rfl) hM
    exact False.elim (hnil_false rfl hM1)
  · simp only [List.cons_append, List.cons.injEq] at hevs; rcases hevs with ⟨rfl, rfl, _⟩
    obtain ⟨_, rfl, hM1⟩ := partyStep_matchesEventsAt_run1 rfl (fun h => h _ rfl) hM; rw [s0Clean_runs.2] at hM1
    obtain ⟨_, rfl, hM2⟩ := partyStep_matchesEventsAt_run1 rfl (fun h => h _ ev1_exit_eq_fast) hM1
    exact False.elim (hnil_false rfl hM2)
  · simp only [List.cons_append, List.cons.injEq] at hevs; rcases hevs with ⟨rfl, rfl, rfl, _⟩
    obtain ⟨_, rfl, hM1⟩ := partyStep_matchesEventsAt_run1 rfl (fun h => h _ rfl) hM; rw [s0Clean_runs.2] at hM1
    obtain ⟨_, rfl, hM2⟩ := partyStep_matchesEventsAt_run1 rfl (fun h => h _ ev1_exit_eq_fast) hM1; rw [(s1Clean_runs 64).2] at hM2
    obtain ⟨_, rfl, hM3⟩ := partyStep_matchesEventsAt_run1 rfl (fun h => h _ ev2_exit_eq_fast) hM2
    exact False.elim (hnil_false rfl hM3)
  · simp only [List.cons_append, List.cons.injEq] at hevs; rcases hevs with ⟨rfl, rfl, rfl, rfl, _⟩
    obtain ⟨_, rfl, hM1⟩ := partyStep_matchesEventsAt_run1 rfl (fun h => h _ rfl) hM; rw [s0Clean_runs.2] at hM1
    obtain ⟨_, rfl, hM2⟩ := partyStep_matchesEventsAt_run1 rfl (fun h => h _ ev1_exit_eq_fast) hM1; rw [(s1Clean_runs 64).2] at hM2
    obtain ⟨_, rfl, hM3⟩ := partyStep_matchesEventsAt_run1 rfl (fun h => h _ ev2_exit_eq_fast) hM2; rw [(s2Clean_runs 64 64).2] at hM3
    obtain ⟨_, rfl, hM4⟩ := partyStep_matchesEventsAt_run1 rfl (fun h => h _ ev3_exit_eq_ev2_input) hM3
    generalize hss4 : ([] : List Step) = ss_all at hM4; generalize hevs4 : ([] : List CliEvent) = evs_all at hM4
    cases hM4 with
    | nil _ => simp [vis4Clean, vis3Clean, List.append_assoc]
    | run1 _ _ _ | run0 _ _ _ | env _ _ _ => cases hevs4
  · simp only [List.cons_append, List.cons.injEq] at hevs; rcases hevs with ⟨rfl, rfl, rfl, rfl, rfl, hevs⟩; cases rest4 <;> simp at hevs

private theorem not_recvCollisionOn_tr4Clean_real {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S) (hp : FitsPins r) (hsetup : GhostAndSemMatchSetup interp r S g) :
    ¬ RecvCollisionOn interp r S (gClean g) (runTrace r (ss4Clean 64 64)) (vis4Clean 64 64)
        (honestSaltsOf r (ss4Clean 64 64)) (m1Clean 64) := by
  rw [runTrace_ss4Clean hp, honestSaltsOf_ss4Clean hp]
  exact not_recvCollisionOn_c1_of_clean_real hc hReal hSpqr hp hsetup
    (plaintextTerms_vis4Clean 64 64) (sendTerms_vis4Clean 64 64)
    (fun ls hls => by
      rw [storedStates_tr4Clean_eq] at hls; simp only [List.mem_cons, List.not_mem_nil, or_false] at hls
      rcases hls with rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    (storedSecrets_tr4Clean_eq 64 64) (availableStates_tr4Clean_mem 64 64) (skippedKeyStored_tr4Clean_only 64 64)

public theorem not_readCollisionCli_ss5Clean_real {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost}
    (hc : ExternContractsHoldCli interp) (hReal : RealPrimsMatch interp)
    (hSpqr : RealSpqrSemantics S) (hp : FitsPins r) (hsetup : GhostAndSemMatchSetup interp r S g) :
    ¬ ReadCollisionCli interp r S (gClean g) (ss5Clean 64 64)
        [.run ev0, .run ev1, .run ev2, .run ev3, .run ev4] := by
  rintro ⟨evs₁, ev, evs₂, ss₁, ss₂, m, vis₁, out, hevs, hss, _, _, hM, hm_col⟩
  unfold ss5Clean at hss
  rcases ss₁ with _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _ | ⟨_, _⟩⟩⟩⟩⟩ <;> simp only [List.nil_append, List.cons_append, List.cons.injEq] at hss
  · rw [← hss.1] at hm_col; cases hm_col
  · rw [← hss.2.1] at hm_col; cases hm_col
  · rw [← hss.2.2.1] at hm_col; cases hm_col
  · rcases hss with ⟨rfl, rfl, rfl, rfl, _⟩; exact not_stepReadsBobStart_s3Clean_real hReal hp hm_col
  · rcases hss with ⟨rfl, rfl, rfl, rfl, rfl, _⟩
    dsimp only [s4Clean, StepReadsCollisionOn] at hm_col
    obtain ⟨b, t, _, hsent, hcol⟩ := hm_col
    have hss4 : [s0Clean, s1Clean 64, s2Clean 64, s3Clean] = ss4Clean 64 64 := rfl
    rw [hss4] at hM hsent hcol
    have hvis_eq := matchesEvents_ss4Clean_vis_eq_real hp hevs hM
    subst hvis_eq
    rw [runTrace_ss4Clean hp, DY.Trace.getMessageSentAt_eq_1, hat37_tr4Clean] at hsent
    injection hsent with ht; subst ht
    exact not_recvCollisionOn_tr4Clean_real hc hReal hSpqr hp hsetup hcol
  · simp at hss

/-! ## 6. Top-Level `ev3`, `ev4`, `ev5` Collision Refutations -/

private theorem matchesEventsAt_prefix_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {evs₁ evs₂ : List CliEvent} :
    ∀ {initIds : Option BundlePreKeyIds} {tr : ExecTrace} {ss : List Step} {vis : List VisEntry},
      MatchesEventsAt interp r S g initIds tr ss (evs₁ ++ evs₂) vis →
      ∃ ss₁ ss₂ vis₁ vis₂, ss = ss₁ ++ ss₂ ∧ vis = vis₁ ++ vis₂ ∧
        MatchesEventsAt interp r S g initIds tr ss₁ evs₁ vis₁ := by
  induction evs₁ with
  | nil => intro _ _ ss vis _; exact ⟨[], ss, [], vis, rfl, rfl, MatchesEventsAt.nil (fun _ h => nomatch h)⟩
  | cons e evs₁ ih =>
    intro initIds tr ss vis hM; simp only [List.cons_append] at hM
    cases hM with
    | run1 hinv hrun htail =>
      obtain ⟨ss₁, ss₂, vis₁, vis₂, rfl, rfl, hM₁⟩ := ih htail
      exact ⟨_ ++ _ :: ss₁, ss₂, _ ++ vis₁, vis₂, by simp [List.append_assoc], by simp [List.append_assoc], MatchesEventsAt.run1 hinv hrun hM₁⟩
    | run0 hinv hrej htail =>
      obtain ⟨ss₁, ss₂, vis₁, vis₂, rfl, rfl, hM₁⟩ := ih htail
      exact ⟨_ ++ ss₁, ss₂, vis₁, vis₂, by simp [List.append_assoc], rfl, MatchesEventsAt.run0 hinv hrej hM₁⟩
    | env hinv henv htail =>
      obtain ⟨ss₁, ss₂, vis₁, vis₂, rfl, rfl, hM₁⟩ := ih htail
      exact ⟨_ ++ _ :: ss₁, ss₂, _ ++ vis₁, vis₂, by simp [List.append_assoc], by simp [List.append_assoc], MatchesEventsAt.env hinv henv hM₁⟩

private theorem stepsWF_prefix_real :
    ∀ (ss₁ ss₂ : List Step) (tr : ExecTrace), StepsWF (ss₁ ++ ss₂) tr → StepsWF ss₁ tr
  | [], _, _, _ => trivial
  | s :: ss₁, ss₂, tr, ⟨hp, hl, hw⟩ => ⟨hp, hl, stepsWF_prefix_real ss₁ ss₂ (s.next tr) hw⟩

public theorem explains_prefix_real {interp : ExternInterpretation} {r : ProtocolSetup}
    {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    {evs₁ evs₂ : List CliEvent}
    (hex : Explains interp r S g ss vis (evs₁ ++ evs₂)) :
    ∃ ss₁ vis₁, Explains interp r S g ss₁ vis₁ evs₁ := by
  obtain ⟨hc, hg, ⟨hrlen, hreach, hswf, hfaith⟩, hM⟩ := hex
  obtain ⟨ss₁, ss₂, vis₁, vis₂, rfl, rfl, hM₁⟩ := matchesEventsAt_prefix_real hM
  refine ⟨ss₁, vis₁, hc,
    ⟨fun v hv => hg.1 v (List.mem_append_left _ hv), hg.2.1, fun v hv => hg.2.2 v (List.mem_append_left _ hv)⟩,
    ⟨hrlen, hreach, stepsWF_prefix_real ss₁ ss₂ _ hswf, fun i j si sj p k b hij hi hj hli hoki hlj => ?_⟩, hM₁⟩
  obtain ⟨hi_lt, _⟩ := List.getElem?_eq_some_iff.mp hi
  obtain ⟨hj_lt, _⟩ := List.getElem?_eq_some_iff.mp hj
  exact hfaith i j si sj p k b hij (by rwa [List.getElem?_append_left hi_lt])
    (by rwa [List.getElem?_append_left hj_lt]) hli (by rwa [List.take_append_of_le_length (Nat.le_of_lt hi_lt)]) hlj

public theorem not_readCollisionCli_ev012_real {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g' : Ghost} {ss' : List Step} :
    ¬ ReadCollisionCli interp r S g' ss' [.run ev0, .run ev1, .run ev2] := by
  rintro ⟨evs₁, ev, evs₂, _, _, _, _, _, hev_eq, _, ⟨peer, hcmd⟩, _⟩
  have hmem : CliEvent.run ev ∈ ([.run ev0, .run ev1, .run ev2] : List CliEvent) := by
    rw [hev_eq]; exact List.mem_append_right _ List.mem_cons_self
  simp only [List.mem_cons, List.not_mem_nil, or_false, CliEvent.run.injEq] at hmem
  rcases hmem with rfl | rfl | rfl <;> cases hcmd

private theorem unpack_nextEventCollides_preKey_real {interp : ExternInterpretation}
    {r : ProtocolSetup} {S : OpaqueSymbolSemantics} {g : Ghost} {ss : List Step} {vis : List VisEntry}
    {evs : List CliEvent} {ev : RunEvent} {p : PreKeyFields}
    (hcmd : ev.cmd = .recv ⟨"8a6f1c2e-3b4d-4e5f-9a0b-1c2d3e4f5a6b", 1⟩)
    (hparse : parsePreKeyWire ev.input = some p) (hwrap : runWrapped ev = true)
    (hcol : NextEventCollides interp r S g ss vis evs ev) :
    (KnownBaseKeyOn interp S g (runTrace r ss) p ∧
      p.version = 4 ∧
      p.identityKey.take 33 = DY.Libsignal.Composed.Refinement.ecKey (DY.Libsignal.Composed.Refinement.pubBytes interp (secretBytes r 0)) ∧
      SignalMsgAcceptedOnlyViaCollision interp r S g ss evs ev p.message) ∨
    (¬ KnownBaseKeyOn interp S g (runTrace r ss) p ∧
      PreKeyStartCollidesOrRejects interp r S g ss evs ev.input p) := by
  unfold NextEventCollides at hcol; rw [hcmd] at hcol; dsimp only at hcol
  obtain ⟨_, hbody⟩ := hcol
  cases hin : ev.input with
  | nil => rw [hin] at hparse; cases hparse
  | cons tag body =>
    rw [hin] at hbody hparse; dsimp only at hbody
    rcases hbody with ⟨htag, _⟩ | ⟨p', hp_eq, hbranch⟩
    · unfold runWrapped at hwrap; rw [hcmd, hin] at hwrap
      exact absurd htag (by simpa [bne_iff_ne] using hwrap)
    · have hp_c := Option.some.inj (hp_eq.symm.trans hparse); subst hp_c
      exact hbranch

set_option linter.constructorNameAsVariable false

public section

theorem bs_serIkA_eq_dag28 : bs_serIkA = dagBytes 28 := allCleanBytePins_props.2.2.2.1
theorem bs_serIkB_eq_dag31 : bs_serIkB = dagBytes 31 := allCleanBytePins_props.2.2.2.2.1

theorem not_nextEventCollides_ev3_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    (hf : CliSetupMatchesRealPinned setup iw r)
    {S : OpaqueSymbolSemantics} (hSpqr : RealSpqrMatch S)
    {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hex : Explains iw.1 r S g ss vis [.run ev0, .run ev1, .run ev2]) :
    ¬ NextEventCollides iw.1 r S g ss vis [.run ev0, .run ev1, .run ev2] ev3 := by
  have hp := fitsPins_of_realPinned hf
  intro hcol
  rcases unpack_nextEventCollides_preKey_real rfl parsePreKeyWire_ev3 runWrapped_ev3 hcol with
    ⟨hkb, _⟩ | ⟨_, hpre⟩
  · exact (noBobBefore3_of_explains_ev012_real hp.hb hex).2 hkb
  · obtain ⟨hexClean, hrepClean⟩ := explains_clean_ev012_real hf.1.2.1 hf.1.2.2 hSpqr hp hex
    exact not_bobSessionStartCollides_c2_real hf.1.2.1 hf.1.2.2 hSpqr hp hex.1
      (hpre.2 (gClean g) (ss3Clean 64 64) (vis3Clean 64 64) hexClean not_readCollisionCli_ev012_real _ hrepClean)

theorem not_nextEventCollides_ev4_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    (hf : CliSetupMatchesRealPinned setup iw r)
    {S : OpaqueSymbolSemantics} (hSpqr : RealSpqrMatch S)
    {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hex : Explains iw.1 r S g ss vis [.run ev0, .run ev1, .run ev2, .run ev3]) :
    ¬ NextEventCollides iw.1 r S g ss vis [.run ev0, .run ev1, .run ev2, .run ev3] ev4 := by
  have hp := fitsPins_of_realPinned hf; have hc := hf.1.2.1; have hReal := hf.1.2.2
  intro hcol
  rcases unpack_nextEventCollides_preKey_real rfl parsePreKeyWire_ev4 runWrapped_ev4 hcol with
    ⟨_, hsig⟩ | ⟨hnkb, _⟩
  · obtain ⟨_, _, hex₀⟩ := explains_prefix_real (evs₁ := [.run ev0, .run ev1, .run ev2]) (evs₂ := [.run ev3]) hex
    have hex4 := explains_clean_ev0123_real hc hReal hSpqr hp hex₀
    have hex5 := explains_clean_ev01234_real hc hReal hSpqr hp hex₀
    have hrep4 : m1Clean 64 ∈ recvRepresentationsOn iw.1 S (gClean g) (runTrace r (ss4Clean 64 64)) p_c1.message := by
      rw [runTrace_ss4Clean hp]
      exact m1Clean_mem_recvReps_of_ak_real hc hReal hSpqr hp hex₀.1 (attackerKnows_c1_tr4Clean 64 64)
    have hno_recv := not_recvCollisionOn_tr4Clean_real (g := g) hc hReal hSpqr hp hex₀.1
    rcases hsig.2.2.2 (gClean g) (ss4Clean 64 64) (vis4Clean 64 64)
        hex4 (not_readCollisionCli_ss4Clean_real hReal hp) with hall | ⟨_, himp⟩
    · rcases hall (m1Clean 64) hrep4 with hrc | hrsc
      · exact hno_recv hrc
      · rw [runTrace_ss4Clean hp] at hrsc
        exact not_reselectCollisionOn_c1_real hc hReal hSpqr hp hex₀.1
          (availableStates_tr4Clean_mem 64 64) (skippedKeyStored_tr4Clean_only 64 64) hrsc
    · refine hno_recv (himp (m1Clean 64) hrep4 ⟨[], s4Clean, 37, gClean g, vis5Clean 64 64,
        (fun _ h => nomatch h), rfl, rfl, (fun _ _ => rfl), ?_, hex5⟩)
      rw [List.map_nil, List.append_nil, runTrace_ss4Clean hp, DY.Trace.getMessageSentAt_eq_1, hat37_tr4Clean]
  · exact hnkb (knownBaseKeyOn_of_explains_ev0123_real hp.ha hp.hb hex)

theorem not_nextEventCollides_ev5_real {iw : cliCompShape.Interp} {r : ProtocolSetup}
    (hf : CliSetupMatchesRealPinned setup iw r)
    {S : OpaqueSymbolSemantics} (hSpqr : RealSpqrMatch S)
    {g : Ghost} {ss : List Step} {vis : List VisEntry}
    (hex : Explains iw.1 r S g ss vis [.run ev0, .run ev1, .run ev2, .run ev3, .run ev4]) :
    ¬ NextEventCollides iw.1 r S g ss vis [.run ev0, .run ev1, .run ev2, .run ev3, .run ev4] ev5 := by
  have hp := fitsPins_of_realPinned hf; have hc := hf.1.2.1; have hReal := hf.1.2.2
  intro hcol
  rcases unpack_nextEventCollides_preKey_real rfl parsePreKeyWire_ev5 runWrapped_ev5 hcol with
    ⟨_, hsig⟩ | ⟨hnkb, _⟩
  · obtain ⟨_, _, hex₀⟩ := explains_prefix_real (evs₁ := [.run ev0, .run ev1, .run ev2]) (evs₂ := [.run ev3, .run ev4]) hex
    have hex5 := explains_clean_ev01234_real hc hReal hSpqr hp hex₀
    have hrep5 : m1Clean 64 ∈ recvRepresentationsOn iw.1 S (gClean g) (runTrace r (ss5Clean 64 64)) p_c1.message := by
      rw [runTrace_ss5Clean hp]
      exact m1Clean_mem_recvReps_of_ak_real hc hReal hSpqr hp hex₀.1 (attackerKnows_c1_tr5Clean 64 64)
    have hno_recv : ¬ RecvCollisionOn iw.1 r S (gClean g) (runTrace r (ss5Clean 64 64)) (vis5Clean 64 64)
        (honestSaltsOf r (ss5Clean 64 64)) (m1Clean 64) := by
      rw [runTrace_ss5Clean hp, honestSaltsOf_ss5Clean hp]
      exact not_recvCollisionOn_c1_of_clean_real hc hReal hSpqr hp hex₀.1
        (plaintextTerms_vis5Clean 64 64) (sendTerms_vis5Clean 64 64)
        (fun ls hls => by rw [storedStates_tr5Clean_eq] at hls; simpa only [List.mem_cons, List.not_mem_nil, or_false] using hls)
        (storedSecrets_tr5Clean_eq 64 64) (availableStates_tr5Clean_mem 64 64) (skippedKeyStored_tr5Clean_only 64 64)
    rcases hsig.2.2.2 (gClean g) (ss5Clean 64 64) (vis5Clean 64 64) hex5
        (not_readCollisionCli_ss5Clean_real hc hReal hSpqr hp hex₀.1) with hall | ⟨⟨_, _, hAcc⟩, _⟩
    · rcases hall (m1Clean 64) hrep5 with hrc | hrsc
      · exact hno_recv hrc
      · rw [runTrace_ss5Clean hp] at hrsc
        exact not_reselectCollisionOn_c1_real hc hReal hSpqr hp hex₀.1
          (availableStates_tr5Clean_mem 64 64) (skippedKeyStored_tr5Clean_only 64 64) hrsc
    · obtain ⟨_, _, _, g₁, vis₁, _, _, _, _, _, hex_full⟩ := hAcc
      exact not_explains_trace_real hp.ha hp.hb S g₁ _ vis₁ hex_full
  · exact hnkb (knownBaseKeyOn_of_explains_ev01234_real hp.ha hp.hb hex)

end
end Symbolic.BugInjection.Proofs.SyntheticSkippedKeyReplay
