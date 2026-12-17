/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.PanicHookSpec
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.InitApiDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.MsgCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Cli.LinkSpqrPanicsAux -- proof-setup: allow-public-import
import VerifiedLibraries.MuslRust
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Spqr.ChainDefs
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.PolyBase
import LibsignalBinary.Proofs.Spqr.PolySortedSet
import LibsignalBinary.Proofs.Spqr.PolyDecodedMsgBase
import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkBase
import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Pure
import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2PostErr
import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2PostOk
import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Upper
import LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Compare
import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom
import LibsignalBinary.Proofs.Spqr.StatesRecvArmBase
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkSubAtoms
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkSubAtoms2
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkCommon
import LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkAux
import LibsignalBinary.Proofs.Spqr.StatesRecvArmEkSentCt1Aux
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.Erasure
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.ErasureDecAdd
import LibsignalBinary.Proofs.SpqrV1Sync.SendTotal.ErasureDecMsg

/-! # Location-Aware `EkSentCt1Received::recv_ct2_chunk` & `States::recv` Panics (`Cli.LinkSpqrPanicsEkCt2`)
Pure `BOk` panic classification and `AbiCallOk` contracts under `CliPanicLocContracts` for
[LibsignalBinary](../../../README.md). -/
set_option autoImplicit false
public section
namespace LibsignalBinary.Proofs.Cli.LinkSpqrPanicsEkCt2

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (AbiSpec AbiCallOk Dfrac Entails MachineRegs Reaches SepPersistent SepProp StackBelow ptsTo ptsToU64 ptsToUninit regsOwn sepConj_assoc sepConj_elim_left pers_dup sepConj_mono sepConj_mono_left sepConj_mono_right sepExists_sepConj_left bupd_intro ptsTo_append ptsTo_uninit_of_full ptsToUninit_add)
open AtomSep.Pure (leBytes128_append)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost reallocPhysCost reallocSlotsCost freePhysRefund)
open VerifiedLibraries.MuslRust (memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30)
open VerifiedLibraries.RustStd (rawVecGrowCapGen rawVecMinNonZeroCap rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16 rdlAllocSpec_frameX30 rdlAllocZeroedSpec_frameX16 rdlAllocZeroedSpec_frameX30 doReserveGrowSpec_frameX16 doReserveGrowSpec_frameX30)
open CryptoGames.HMAC (hmacWith toBEBytes)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (Epoch Chunk PolyDecoder Authenticator States Message StatesResult V1Recv MlKem CIPHERTEXT1_SIZE CIPHERTEXT2_SIZE HEADER_SIZE ENCAPSULATION_KEY_SIZE ENCAPSULATION_STATE_SIZE DECAPSULATION_KEY_SIZE AUTHENTICATOR_MACSIZE sckaKeyInfoPrefix u64ToBeBytes hkdfMaxOkmLen hkdfToSliceUnchecked hkdfToVec_of_le compare_prefix bytesToVector? encaps2 decaps expectDecoderNew expectEncodeBytes swapAdjacentPairs liftSpqrPanic spqrPolyApi spqrAuthApi flipEndiannessOfEncapsulationStateBytes flip_endianness_of_encapsulation_state potentially_fix_state_incorrectly_encoded_by_libcrux_issue_1275)
open CryptoVerification.SpqrV1Sync.SendTotal (AuthOk DecWF BOk st_decFresh st_encNew st_decAdd st_decMsg)
open LibsignalBinary.Proofs.Runtime.PanicHookSpec (PANIC_HOOK_STACK CliPanicLocContracts)
open LibsignalBinary.Proofs.Spqr.Defs (extMaxLogLevelFilterSym SpqrByteVecOwn ChunkOwn AuthenticatorOwn)
open LibsignalBinary.Proofs.Spqr.ChainDefs (roDataAtomLoaded_ptsTo_bounds)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound relocatable_authenticatorOwn relocatable_polyDecoderOwn ptsToUninit_split2)
open LibsignalBinary.Proofs.Spqr.PolyBase (PolyDecoderWf reclaim_byteVec_buf)
open LibsignalBinary.Proofs.Spqr.PolySortedSet (addChunk_eq_ok)
open LibsignalBinary.Proofs.Spqr.PolyDecodedMsgBase (decodedMessage_exists_ok)
open LibsignalBinary.Proofs.Spqr.StatesDefs (UnchunkedEkSentCt1ReceivedOwn ChunkedEkSentCt1ReceivedOwn StatesOwn)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (statesRecvAtom)
open LibsignalBinary.Proofs.Spqr.InitApiDefs (SpqrMaxLogOffCtx)
open LibsignalBinary.Proofs.Spqr.MsgCodecDefs (MessageOwnCt1AckByte)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (SpqrRecvPlacement SpqrRecvCodeCtx DecoderRecvWf StatesWf StatesRootKeyMaxOk optAllocPhysCost optAllocSlotsCost cap_ne_niche_words ekSentCt1RecvRecvCt2ChunkAtom statesRecvJtAtom ctLabelAtom sckaLabelAtom zeroSalt32Atom ctLabelAtom_bytes sckaLabelAtom_bytes zeroSalt32Atom_bytes)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 polyDecoderAddChunkCallSpec_frameX16 polyDecoderAddChunkCallSpec_frameX30 polyDecoderDecodedMsgCallSpec_frameX16 polyDecoderDecodedMsgCallSpec_frameX30 sliceConcat2CallSpec_frameX16 sliceConcat2CallSpec_frameX30 sliceConcat3CallSpec_frameX16 sliceConcat3CallSpec_frameX30 hkdfToSliceCallSpec_frameX16 hkdfToSliceCallSpec_frameX30 authUpdateCallSpec_frameX16 authUpdateCallSpec_frameX30 libcruxHmacSha256CallSpec_frameX16 libcruxHmacSha256CallSpec_frameX30 mlKemDecapsCallSpec_frameX16 mlKemDecapsCallSpec_frameX30)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkBase (maxUpTo le_maxUpTo movw_1 movw_2 movw_3 movw_35 movw_128 movw_400 readSlice_leBytes128_pair reaches_pure_4th sp_sub_add_bnd_al8 memcpy_pure ptsTo_48_split_add)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Pure (movw_8 movw_32 movw_33 movw_960 reaches_reloc_pull reaches_exists_pull reaches_pure_pull u64_pair_eq_ptsTo16 polyDecoder_prepare_drop leBytes64_rev64_eq_u64ToBeBytes u64ToBeBytes_eq_toBEBytes8 hkdfToSliceUnchecked_length authUpdate_lengths)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2PostErr (bv64_ofNat_ne_zero reaches_intro_regs)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2PostOk (word128_readSlice16 reaches_pull_regs)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Upper (u64_triple_uninit spqrByteVecOwn_eq ptsTo_128_split ptsTo_128_quad_eq word128_readSlice32_0 word128_readSlice32_16 sp_frame_sub)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2Compare (ek_ct2_compare_reaches)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvEkCt2 (ekSentCt1PhysNeed ekSentCt1SlotsNeed ekSentCt1MidSN)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (reaches_open_exists reaches_mat_uninit_focus reaches_split_uninit_focus leBytes128_append64_simp)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSubAtom (shiftAtomPl shiftAtomPl_veneer_none shiftAtomPl_atomAddr_self)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmBase (spF_mod16 FrameSavedOwn EpilogueStageOwn ValidRecvTagEntry prologue_dispatch_ok)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkSubAtoms (ekSentEntrySubAtom ekSentEntrySubAtom_ok)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkSubAtoms2 (ekSentAd0SubAtom ekSentAd0SubAtom_ok)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkCommon (Words63 bs_words53 Words8.toBytes_length Words53.toBytes_length Words63.toBytes_length reaches_pure_in reaches_msg_epoch reaches_msg_ct2)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmSendEkAux (reaches_subAtom_in w8BytesB w8BytesB_length w63_s0 w63_s1 w63_s2 w63_s3 w63_s0_length w63_s1_length w63_s2_length w63_s3_length ptsTo_words63_off reaches_refold_words63 extract_append64_lo extract_append64_hi)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmEkSentCt1Aux (reaches_reloc_ekSentCt1_words)
open LibsignalBinary.Proofs.Cli.LinkSpqrPanicsAux (CliSpqrPanicPlacement CliSpqrPanicRoCtx cliSpqrPanic_loc_contexts panicConstAddAt_of_loc' reaches_false_of_call)

attribute [local irreducible] hkdfToSliceUnchecked hmacWith word64OfBytesLE word128OfBytesLE
attribute [local simp] memcpyUninitSpec_frameX16 memcpyUninitSpec_frameX30 rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30 rdlAllocSpec_frameX16 rdlAllocSpec_frameX30 rdlAllocZeroedSpec_frameX16 rdlAllocZeroedSpec_frameX30 doReserveGrowSpec_frameX16 doReserveGrowSpec_frameX30 freeBlockNoRefundSpec_frameX16 freeBlockNoRefundSpec_frameX30 polyDecoderAddChunkCallSpec_frameX16 polyDecoderAddChunkCallSpec_frameX30 polyDecoderDecodedMsgCallSpec_frameX16 polyDecoderDecodedMsgCallSpec_frameX30 sliceConcat2CallSpec_frameX16 sliceConcat2CallSpec_frameX30 sliceConcat3CallSpec_frameX16 sliceConcat3CallSpec_frameX30 hkdfToSliceCallSpec_frameX16 hkdfToSliceCallSpec_frameX30 authUpdateCallSpec_frameX16 authUpdateCallSpec_frameX30 libcruxHmacSha256CallSpec_frameX16 libcruxHmacSha256CallSpec_frameX30 mlKemDecapsCallSpec_frameX16 mlKemDecapsCallSpec_frameX30 readSlice_leBytes128_pair word128_readSlice16 word128_readSlice32_0 word128_readSlice32_16 sp_frame_sub Words8.toBytes_length Words53.toBytes_length Words63.toBytes_length w8BytesB_length w63_s0_length w63_s1_length w63_s2_length w63_s3_length

private theorem decoderRecvWf_of_decWF {n : Nat} {d : PolyDecoder} (hd : DecWF n d) (hmax : 2 * n ≤ MAX_MALLOC_REQ) : DecoderRecvWf d := ⟨fun _ hs => by obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs; exact List.pairwise_map.mp (hd.2.2 j hj), hd.1 ▸ hmax⟩

theorem statesWf_of_bok {F : ShaCompress} {st : States spqrPolyApi (spqrAuthApi F)} (hbok : BOk st) : StatesWf st := by
  cases st with
  | keysUnsampled _ | keysSampled _ | ct1Received _ | ekReceivedCt1Sampled _ | ct2Sampled _ => trivial
  | headerSent _ | ct1Sampled _ => exact decoderRecvWf_of_decWF hbok.2.2.2 (by decide)
  | ekSentCt1Received _ | headerReceived _ | ct1Acknowledged _ => exact decoderRecvWf_of_decWF hbok.2.2 (by decide)
  | noHeaderReceived _ => exact decoderRecvWf_of_decWF hbok.2 (by decide)

theorem statesRootKeyMaxOk_of_bok {F : ShaCompress} {st : States spqrPolyApi (spqrAuthApi F)} (hbok : BOk st) : StatesRootKeyMaxOk st := by
  cases st with
  | ekSentCt1Received _ => dsimp only [StatesRootKeyMaxOk]; rw [hbok.1.1]; decide
  | _ => trivial

private theorem swapAdjacentPairs_length : ∀ xs : List (BitVec 8), (swapAdjacentPairs xs).length = xs.length
  | [] | [_] => rfl
  | _ :: _ :: rest => by simp [swapAdjacentPairs, swapAdjacentPairs_length rest]

private theorem encaps2_ok_of_lengths (K : MlKem) {ek es : List (BitVec 8)} (hek : ek.length = ENCAPSULATION_KEY_SIZE) (hes : es.length = ENCAPSULATION_STATE_SIZE) : ∃ ct2, encaps2 K ek es = .ok ct2 ∧ ct2.length = 128 := by
  have hfix : ∃ optEs, potentially_fix_state_incorrectly_encoded_by_libcrux_issue_1275 es = .ok optEs ∧ (optEs.getD es).length = ENCAPSULATION_STATE_SIZE := by
    unfold potentially_fix_state_incorrectly_encoded_by_libcrux_issue_1275; have hne : (es.length != ENCAPSULATION_STATE_SIZE) = false := bne_eq_false_iff_eq.mpr hes; simp only [hne, Bool.false_eq_true, ↓reduceIte]
    by_cases hfl : CryptoVerification.LibsignalSpqrV1.issue1275NeedsFlip (List.take (2080 - 32 - 1536) (List.drop 1536 es)) = true
    · simp only [hfl, ↓reduceIte]; unfold flip_endianness_of_encapsulation_state
      have hbad : (es.length % 2 != 0 || !(es.length > 32)) = false := by rw [hes]; decide
      simp only [hbad, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind]
      refine ⟨_, rfl, ?_⟩; dsimp only [Option.getD, flipEndiannessOfEncapsulationStateBytes]
      rw [List.length_append, swapAdjacentPairs_length, List.length_take, List.length_drop, hes]; decide
    · simp only [hfl, Bool.false_eq_true, ↓reduceIte]; exact ⟨none, rfl, hes⟩
  obtain ⟨optEs, hfix_eq, hes'_len⟩ := hfix; unfold encaps2; rw [hfix_eq]; dsimp only [Bind.bind, Except.bind, bytesToVector?, ENCAPSULATION_STATE_SIZE, ENCAPSULATION_KEY_SIZE] at hes'_len hek ⊢; simp only [hes'_len, hek, ↓reduceDIte]; exact ⟨_, rfl, List.Vector.toList_length _⟩

private theorem send_ct2_ok_of_ucOk (F : ShaCompress) (K : MlKem) (u : CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1SentEkReceived (spqrAuthApi F)) (hauth : AuthOk u.auth) (huc : CryptoVerification.SpqrV1Sync.Codec.UcOk.ctCt1SentEkReceived u) :
    ∃ u' ct2 mac enc, u.send_ct2 K = .ok (u', ct2, mac) ∧ CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.send_ct2_encoder spqrPolyApi ct2 mac = .ok enc := by
  obtain ⟨hes, hct1, hek⟩ := huc; obtain ⟨ct2, hct2, hct2_len⟩ := encaps2_ok_of_lengths K hek hes
  have hmac_ok := Authenticator.macCt_of_lt F u.auth u.epoch (u.ct1 ++ ct2) (by rw [hauth.2]; decide) (by
    have h1 : Authenticator.ctLabel.length = 35 := by decide
    have h2 : (toBEBytes 8 u.epoch).length = 8 := by simp [toBEBytes]
    rw [List.length_append, List.length_append, List.length_append, h1, h2, hct1, hct2_len]; decide)
  let mac := u.auth.macCtUnchecked F u.epoch (u.ct1 ++ ct2)
  have hmac_len : mac.length = 32 := Authenticator.length_macCtUnchecked F u.auth u.epoch (u.ct1 ++ ct2); obtain ⟨enc, henc, _⟩ := st_encNew (ct2 ++ mac) (by rw [List.length_append, hct2_len, hmac_len]) (by rw [List.length_append, hct2_len, hmac_len]; decide)
  refine ⟨{ epoch := u.epoch, auth := u.auth }, ct2, mac, enc, ?_, ?_⟩
  · unfold CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1SentEkReceived.send_ct2
    dsimp only [spqrAuthApi, liftSpqrPanic, Bind.bind, Except.bind, liftM, monadLift, MonadLift.monadLift, Except.mapError]; rw [hct2]; dsimp only; rw [hmac_ok]
  · dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.send_ct2_encoder, expectEncodeBytes, spqrPolyApi, liftSpqrPanic, Bind.bind, Except.bind, liftM, monadLift, MonadLift.monadLift, Except.mapError]; rw [henc]

private theorem epoch_eq_of_not_gt_lt {a b : Epoch} (h1 : ¬ a > b) (h2 : ¬ a < b) : a = b := by apply BitVec.eq_of_toNat_eq; rw [gt_iff_lt, BitVec.lt_def] at h1; rw [BitVec.lt_def] at h2; omega

private theorem guard_epoch_eq {α : Type} {P : Prop} {me se : Epoch} {okVal sameBr : StatesResult α} (hp : StatesResult.isPanic (if me > se then .error (.err (.epochOutOfRange me)) else if me < se then okVal else sameBr) = true) (hok : StatesResult.isPanic okVal = false) (hk : me = se → StatesResult.isPanic sameBr = true → P) : P := by
  split_ifs at hp with hgt hlt
  · cases hp
  · rw [hok] at hp; cases hp
  · exact hk (epoch_eq_of_not_gt_lt hgt hlt) hp

private theorem dec_step_ok {n : Nat} {d : PolyDecoder} (hd : DecWF n d) (hmax : 2 * n ≤ MAX_MALLOC_REQ) (chunk : Chunk) : ∃ dec1 optMsg, d.addChunk chunk = .ok dec1 ∧ DecWF n dec1 ∧ dec1.decodedMessage = .ok optMsg := by
  have hadd := addChunk_eq_ok d chunk hd.2.1; have hwf1 := st_decAdd n d _ chunk hd hadd; obtain ⟨optMsg, hdm⟩ := decodedMessage_exists_ok hwf1.2.1 (decoderRecvWf_of_decWF hwf1 hmax).1 (by rw [hwf1.1]; exact hmax)
  exact ⟨_, optMsg, hadd, hwf1, hdm⟩

private theorem uc_recv_ek_ct2_cases (F : ShaCompress) (K : MlKem) (uc : CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1Sent (spqrAuthApi F)) (hauth : AuthOk uc.auth) (huc : CryptoVerification.SpqrV1Sync.Codec.UcOk.ctCt1Sent uc) (decoded : List (BitVec 8)) (hek_len : decoded.length = ENCAPSULATION_KEY_SIZE) :
    (∃ err, uc.recv_ek K uc.epoch decoded = .error (.err err)) ∨
    (∃ uc1 u2 ct2 mac enc, uc.recv_ek K uc.epoch decoded = .ok uc1 ∧ uc1.send_ct2 K = .ok (u2, ct2, mac) ∧ CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.send_ct2_encoder spqrPolyApi ct2 mac = .ok enc) := by
  unfold CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct1Sent.recv_ek
  by_cases hpk : CryptoVerification.LibsignalSpqrV1.ek_matches_header K decoded uc.hdr = true
  · obtain ⟨u2, ct2, mac, enc, hsct2, henc2⟩ := send_ct2_ok_of_ucOk F K { epoch := uc.epoch, auth := uc.auth, es := uc.es, ct1 := uc.ct1, ek := decoded } hauth ⟨huc.2.1, huc.2.2, hek_len⟩
    exact Or.inr ⟨_, u2, ct2, mac, enc, by simp [hpk], hsct2, henc2⟩
  · exact Or.inl ⟨.erroneousDataReceived, by simp [hpk]⟩

/-- Under `BOk st`, `States.recv K st msg` panics only on `.ekSentCt1Received` at `u64::MAX`. -/
theorem states_recv_panic_cases_of_bok {F : ShaCompress} {K : MlKem} {st : States spqrPolyApi (spqrAuthApi F)} {msg : Message spqrPolyApi} (hbok : BOk st) (hp : (st.recv K msg).isPanic = true) :
    ∃ (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received spqrPolyApi (spqrAuthApi F)) (chunk : Chunk) (dec1 : PolyDecoder) (decoded : List (BitVec 8)) (dkVec : List.Vector (BitVec 8) 2400) (ct1Vec : List.Vector (BitVec 8) 960) (ct2Vec : List.Vector (BitVec 8) 128),
      st = .ekSentCt1Received s ∧ s.uc.epoch = BitVec.allOnes 64 ∧ msg = { epoch := s.uc.epoch, payload := .ct2 chunk } ∧
      s.uc.auth.rootKey.length = 32 ∧ s.uc.auth.macKey.length = 32 ∧ s.uc.dk.length = 2400 ∧ s.uc.ct1.length = 960 ∧
      dkVec.toList = s.uc.dk ∧ ct1Vec.toList = s.uc.ct1 ∧ ct2Vec.toList = decoded.take 128 ∧
      DecoderRecvWf s.receiving_ct2 ∧ s.receiving_ct2.ptsNeeded = 80 ∧ s.receiving_ct2.addChunk chunk = .ok dec1 ∧
      dec1.decodedMessage = .ok (some decoded) ∧ decoded.length = 160 ∧
      let ss0 := (K.decaps dkVec ct1Vec ct2Vec).toList
      let info := sckaKeyInfoPrefix ++ u64ToBeBytes s.uc.epoch
      let ss := hkdfToSliceUnchecked F (List.replicate 32 0#8) ss0 info 32
      let auth' := s.uc.auth.update F s.uc.epoch ss
      let computedMac := (hmacWith F auth'.macKey (Authenticator.ctLabel ++ toBEBytes 8 s.uc.epoch ++ (s.uc.ct1 ++ decoded.take 128))).take 32
      (compare_prefix (decoded.drop 128) computedMac != 0#8) = false := by
  rcases msg with ⟨ep, pay⟩
  cases st <;> dsimp only [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.epoch, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.epoch, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.epoch, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.epoch, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.epoch, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.epoch, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.epoch, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.epoch, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.epoch] at hp
  case keysUnsampled | headerReceived => split_ifs at hp <;> cases hp
  case keysSampled state =>
    refine guard_epoch_eq hp rfl fun hep hp' => ?_; clear hp; subst hep
    cases pay with
    | ct1 chunk =>
      obtain ⟨_, ⟨_, hek_len⟩, _⟩ := hbok; obtain ⟨d0, hd0, hwf0⟩ := st_decFresh CIPHERTEXT1_SIZE (by decide); have hadd := addChunk_eq_ok d0 chunk hwf0.2.1; obtain ⟨enc, henc, _⟩ := st_encNew state.uc.ek (by rw [hek_len]; rfl) (by rw [hek_len]; decide)
      unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.recv_ct1_chunk CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.HeaderSent.send_ek expectDecoderNew expectEncodeBytes at hp'
      dsimp only [spqrPolyApi, liftSpqrPanic, Bind.bind, Except.bind, liftM, monadLift, MonadLift.monadLift, Except.mapError, StatesResult.ofPanic] at hp'
      rw [bne_self_eq_false, hd0] at hp'; dsimp only [Bool.false_eq_true, ↓reduceIte] at hp'; rw [hadd] at hp'; dsimp only at hp'; rw [henc] at hp'; cases hp'
    | _ => cases hp'
  case headerSent state =>
    refine guard_epoch_eq hp rfl fun hep hp' => ?_; clear hp; subst hep
    cases pay with
    | ct1 chunk =>
      obtain ⟨_, optMsg, hadd, _, hdm⟩ := dec_step_ok hbok.2.2.2 (by decide) chunk
      unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.recv_ct1_chunk CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSent.recv_ct1 at hp'
      dsimp only [spqrPolyApi, liftSpqrPanic, Bind.bind, Except.bind, liftM, monadLift, MonadLift.monadLift, Except.mapError, StatesResult.ofPanic] at hp'
      rw [bne_self_eq_false, hadd] at hp'; dsimp only [Bool.false_eq_true, ↓reduceIte] at hp'; rw [hdm] at hp'; dsimp only at hp'
      cases optMsg with | none => cases hp' | some _ => dsimp only [Bool.false_eq_true, ↓reduceIte] at hp'; cases hp'
    | _ => cases hp'
  case ct1Received state =>
    refine guard_epoch_eq hp rfl fun hep hp' => ?_; clear hp; subst hep
    cases pay with
    | ct2 chunk =>
      obtain ⟨d0, hd0, hwf0⟩ := st_decFresh (CIPHERTEXT2_SIZE + AUTHENTICATOR_MACSIZE) (by decide); have hadd := addChunk_eq_ok d0 chunk hwf0.2.1
      unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.recv_ct2_chunk expectDecoderNew at hp'
      dsimp only [spqrPolyApi, liftSpqrPanic, Bind.bind, Except.bind, liftM, monadLift, MonadLift.monadLift, Except.mapError, StatesResult.ofPanic] at hp'
      rw [bne_self_eq_false, hd0] at hp'; dsimp only [Bool.false_eq_true, ↓reduceIte] at hp'; rw [hadd] at hp'; cases hp'
    | _ => cases hp'
  case noHeaderReceived state =>
    refine guard_epoch_eq hp rfl fun hep hp' => ?_; clear hp; subst hep
    cases pay with
    | hdr chunk =>
      obtain ⟨hauth, hdec⟩ := hbok; obtain ⟨_, optMsg, hadd, hwf1, hdm⟩ := dec_step_ok hdec (by decide) chunk
      unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.recv_hdr_chunk at hp'
      dsimp only [spqrPolyApi, Bind.bind, Except.bind, StatesResult.ofPanic] at hp'
      rw [bne_self_eq_false, hadd] at hp'; dsimp only [Bool.false_eq_true, ↓reduceIte, Except.mapError] at hp'; rw [hdm] at hp'; dsimp only [Except.mapError] at hp'
      cases optMsg with
      | none => cases hp'
      | some hdrFull =>
        have hlen96 : hdrFull.length = 96 := st_decMsg 48 _ hdrFull hwf1 hdm; have hnlt : ¬ hdrFull.length < HEADER_SIZE := by rw [hlen96]; decide
        have hvhdr := Authenticator.verifyHdr_eq_ok_prefix F state.uc.auth state.uc.epoch (hdrFull.take HEADER_SIZE) (hdrFull.drop HEADER_SIZE) (by rw [hauth.2]; decide) (by
            rw [List.length_append, List.length_append, (by decide : Authenticator.hdrLabel.length = 33), (by simp [toBEBytes] : (toBEBytes 8 state.uc.epoch).length = 8), (by rw [List.length_take, hlen96]; decide : (hdrFull.take HEADER_SIZE).length = 64)]; decide) (by rw [List.length_drop, hlen96]; decide)
        obtain ⟨dEk, hdEk, _⟩ := st_decFresh ENCAPSULATION_KEY_SIZE (by decide)
        unfold CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.NoHeaderReceived.recv_header at hp'
        dsimp only [spqrPolyApi, spqrAuthApi] at hp'; unfold Authenticator.verifyHdrError at hp'
        dsimp only [liftSpqrPanic, Bind.bind, Except.bind, Except.map, liftM, monadLift, MonadLift.monadLift, Except.mapError, StatesResult.ofPanic] at hp'
        simp only [hnlt, ↓reduceIte, bne_self_eq_false, Bool.false_eq_true, hdEk, hvhdr] at hp'
        rcases hvh : state.uc.auth.verifyHdr_prefix F state.uc.epoch (hdrFull.take HEADER_SIZE) (hdrFull.drop HEADER_SIZE) with _ | ⟨⟩ <;> rw [hvh] at hp' <;> cases hp'
    | _ => cases hp'
  case ct1Sampled state =>
    refine guard_epoch_eq hp rfl fun hep hp' => ?_; clear hp; subst hep
    have hno : ∀ (chunk : spqrPolyApi.Chunk) (ack : Bool), (state.recv_ek_chunk K state.uc.epoch chunk ack).isPanic = true → False := by
      intro chunk ack hpan; obtain ⟨hauth, huc, _, hdec⟩ := hbok; obtain ⟨dec1, optMsg, hadd, hwf1, hdm⟩ := dec_step_ok hdec (by decide) chunk
      have hadd' : spqrPolyApi.add_chunk state.receiving_ek chunk = .ok dec1 := by dsimp [spqrPolyApi]; rw [hadd]; rfl
      have hdm' : spqrPolyApi.decoded_message dec1 = .ok optMsg := by dsimp [spqrPolyApi]; rw [hdm]; rfl
      unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.recv_ek_chunk at hpan
      dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.epoch, Bind.bind, Except.bind, StatesResult.ofPanic] at hpan
      rw [hadd'] at hpan; dsimp only at hpan; rw [hdm'] at hpan; dsimp only at hpan
      cases optMsg with
      | none => cases ack <;> cases hpan
      | some decoded =>
        dsimp only at hpan; rcases uc_recv_ek_ct2_cases F K state.uc hauth huc decoded (st_decMsg 576 _ decoded hwf1 hdm) with ⟨_, he⟩ | ⟨_, _, _, _, _, he, hs2, henc2⟩
        · rw [he] at hpan; cases hpan
        · rw [he] at hpan; dsimp only at hpan; cases ack
          · cases hpan
          · rw [hs2] at hpan; dsimp only at hpan; rw [henc2] at hpan; cases hpan
    cases pay with
    | ek chunk =>
      dsimp only [Bind.bind, Except.bind] at hp'
      rcases hr : state.recv_ek_chunk K state.uc.epoch chunk false with e | res
      · rw [hr] at hp'; dsimp only at hp'; exact (hno chunk false (by rw [hr]; exact hp')).elim
      · rw [hr] at hp'; dsimp only at hp'; cases res <;> cases hp'
    | ekCt1Ack chunk =>
      dsimp only [Bind.bind, Except.bind] at hp'
      rcases hr : state.recv_ek_chunk K state.uc.epoch chunk true with e | res
      · rw [hr] at hp'; dsimp only at hp'; exact (hno chunk true (by rw [hr]; exact hp')).elim
      · rw [hr] at hp'; dsimp only at hp'; cases res <;> cases hp'
    | _ => cases hp'
  case ekReceivedCt1Sampled state =>
    refine guard_epoch_eq hp rfl fun hep hp' => ?_; clear hp; subst hep; obtain ⟨_, _, _, _, hsct2, henc2⟩ := send_ct2_ok_of_ucOk F K state.uc hbok.1 hbok.2.1
    split_ifs at hp'
    · unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.recv_ct1_ack at hp'
      dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.epoch, Bind.bind, Except.bind, StatesResult.ofPanic] at hp'; rw [bne_self_eq_false, hsct2] at hp'; dsimp only [Bool.false_eq_true, ↓reduceIte] at hp'; rw [henc2] at hp'; cases hp'
    · cases hp'
  case ct1Acknowledged state =>
    refine guard_epoch_eq hp rfl fun hep hp' => ?_; clear hp; subst hep
    have hno : ∀ chunk : spqrPolyApi.Chunk, (state.recv_ek_chunk K state.uc.epoch chunk).isPanic = true → False := by
      intro chunk hpan; obtain ⟨hauth, huc, hdec⟩ := hbok; obtain ⟨dec1, optMsg, hadd, hwf1, hdm⟩ := dec_step_ok hdec (by decide) chunk
      have hadd' : spqrPolyApi.add_chunk state.receiving_ek chunk = .ok dec1 := by dsimp [spqrPolyApi]; rw [hadd]; rfl
      have hdm' : spqrPolyApi.decoded_message dec1 = .ok optMsg := by dsimp [spqrPolyApi]; rw [hdm]; rfl
      unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.recv_ek_chunk at hpan
      dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.epoch, Bind.bind, Except.bind, StatesResult.ofPanic] at hpan
      rw [hadd'] at hpan; dsimp only at hpan; rw [hdm'] at hpan; dsimp only at hpan
      cases optMsg with
      | none => cases hpan
      | some decoded =>
        dsimp only at hpan; rcases uc_recv_ek_ct2_cases F K state.uc hauth huc decoded (st_decMsg 576 _ decoded hwf1 hdm) with ⟨_, he⟩ | ⟨_, _, _, _, _, he, hs2, henc2⟩
        · rw [he] at hpan; cases hpan
        · rw [he] at hpan; dsimp only at hpan; rw [hs2] at hpan; dsimp only at hpan; rw [henc2] at hpan; cases hpan
    cases pay with
    | ek chunk | ekCt1Ack chunk =>
      dsimp only [Bind.bind, Except.bind] at hp'
      rcases hr : state.recv_ek_chunk K state.uc.epoch chunk with e | res
      · rw [hr] at hp'; dsimp only at hp'; exact (hno chunk (by rw [hr]; exact hp')).elim
      · rw [hr] at hp'; dsimp only at hp'; cases res <;> cases hp'
    | _ => cases hp'
  case ct2Sampled state =>
    by_cases hgt : ep > state.uc.epoch
    · simp only [hgt, ↓reduceIte] at hp; by_cases heq1 : (ep == state.uc.epoch + 1#64) = true
      · have hmax_ne : state.uc.epoch ≠ BitVec.allOnes 64 := by
          intro heq; change state.uc.epoch < ep at hgt; rw [heq, BitVec.lt_def] at hgt
          have := ep.isLt; have hall : (BitVec.allOnes 64).toNat = 2 ^ 64 - 1 := by decide
          omega
        have hmax_beq : (state.uc.epoch == BitVec.allOnes 64) = false := beq_false_of_ne hmax_ne; have hnext_eq : (state.uc.epoch + 1#64 != ep) = false := bne_eq_false_iff_eq.mpr (beq_iff_eq.mp heq1).symm
        unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.recv_next_epoch CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct2Sent.recv_next_epoch at hp
        simp only [heq1, hmax_beq, hnext_eq, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind] at hp; cases hp
      · simp only [heq1, Bool.false_eq_true, ↓reduceIte] at hp; cases hp
    · simp only [hgt, ↓reduceIte] at hp; cases hp
  case ekSentCt1Received s =>
    refine guard_epoch_eq hp rfl fun hep hp' => ?_; clear hp; subst hep
    cases pay with
    | ct2 chunk =>
      obtain ⟨⟨hrk_len, hmk_len⟩, ⟨hdk_len, hct1_len⟩, hdec⟩ := hbok; have hwf_s : DecoderRecvWf s.receiving_ct2 := decoderRecvWf_of_decWF hdec (by decide); obtain ⟨dec1, optMsg, hadd, hwf1, hdm⟩ := dec_step_ok hdec (by decide) chunk
      unfold CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.recv_ct2_chunk at hp'
      dsimp only [spqrPolyApi, Bind.bind, Except.bind, StatesResult.ofPanic] at hp'
      rw [bne_self_eq_false, hadd] at hp'; dsimp only [Bool.false_eq_true, ↓reduceIte, Except.mapError] at hp'; rw [hdm] at hp'; dsimp only [Except.mapError] at hp'
      cases optMsg with
      | none => cases hp'
      | some decoded =>
        have hdec160 : decoded.length = 160 := st_decMsg 80 dec1 decoded hwf1 hdm; have hnlt128 : ¬ decoded.length < CIPHERTEXT2_SIZE := by rw [hdec160]; decide
        have hct2_len : (decoded.take 128).length = 128 := by rw [List.length_take, hdec160]; decide
        let dkVec : List.Vector (BitVec 8) 2400 := ⟨s.uc.dk, hdk_len⟩; let ct1Vec : List.Vector (BitVec 8) 960 := ⟨s.uc.ct1, hct1_len⟩; let ct2Vec : List.Vector (BitVec 8) 128 := ⟨decoded.take 128, hct2_len⟩
        have hdecaps : decaps K s.uc.dk s.uc.ct1 (decoded.take 128) = .ok (K.decaps dkVec ct1Vec ct2Vec).toList := by unfold decaps bytesToVector?; dsimp only [CIPHERTEXT1_SIZE, CIPHERTEXT2_SIZE, DECAPSULATION_KEY_SIZE] at hct1_len hct2_len hdk_len ⊢; simp only [hct1_len, hct2_len, hdk_len, ↓reduceDIte]; rfl
        let ss0 := (K.decaps dkVec ct1Vec ct2Vec).toList; let info := sckaKeyInfoPrefix ++ u64ToBeBytes s.uc.epoch
        have hhkdf := hkdfToVec_of_le F (List.replicate 32 0#8) ss0 info (okmLen := 32) (by decide)
        let ss := hkdfToSliceUnchecked F (List.replicate 32 0#8) ss0 info 32; let auth' := s.uc.auth.update F s.uc.epoch ss
        have ⟨_, hmk'_len⟩ := authUpdate_lengths F s.uc.auth s.uc.epoch ss
        have hvct := Authenticator.verifyCt_eq_ok_prefix F auth' s.uc.epoch (s.uc.ct1 ++ decoded.take 128) (decoded.drop 128) (by rw [hmk'_len]; decide) (by
            rw [List.length_append, List.length_append, List.length_append, (by decide : Authenticator.ctLabel.length = 35), (by simp [toBEBytes] : (toBEBytes 8 s.uc.epoch).length = 8), hct1_len, hct2_len]; decide) (by rw [List.length_drop, hdec160])
        unfold CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSentCt1Received.recv_ct2 at hp'
        dsimp only [CIPHERTEXT2_SIZE] at hnlt128 hp'; dsimp only [spqrAuthApi] at hp'; unfold Authenticator.verifyCtError at hp'
        dsimp only [liftSpqrPanic, Bind.bind, Except.bind, Except.map, liftM, monadLift, MonadLift.monadLift, Except.mapError, StatesResult.ofPanic] at hp'
        simp only [Bool.false_eq_true, ↓reduceIte, hnlt128] at hp'
        rw [hdecaps] at hp'; dsimp only at hp'; rw [hhkdf] at hp'; dsimp only [CryptoVerification.LibsignalSpqrV1.hkdfToVecUnchecked] at hp'; rw [hvct] at hp'; dsimp only at hp'
        let computedMac := (hmacWith F auth'.macKey (Authenticator.ctLabel ++ toBEBytes 8 s.uc.epoch ++ (s.uc.ct1 ++ decoded.take 128))).take 32
        have hvpref : auth'.verifyCt_prefix F s.uc.epoch (s.uc.ct1 ++ decoded.take 128) (decoded.drop 128) = (if compare_prefix (decoded.drop 128) computedMac != 0#8 then .error .invalidCtMac else .ok ()) := rfl
        rw [hvpref] at hp'; by_cases hcmp : (compare_prefix (decoded.drop 128) computedMac != 0#8) = true
        · rw [hcmp] at hp'; cases hp'
        · simp only [Bool.not_eq_true] at hcmp
          by_cases hov : s.uc.epoch = BitVec.allOnes 64
          · exact ⟨s, chunk, dec1, decoded, dkVec, ct1Vec, ct2Vec, rfl, hov, rfl, hrk_len, hmk_len, hdk_len, hct1_len, rfl, rfl, rfl, hwf_s, hdec.1, hadd, hdm, hdec160, hcmp⟩
          · have hov_beq : (s.uc.epoch == BitVec.allOnes 64) = false := beq_false_of_ne hov
            obtain ⟨dHdr, hdHdr, _⟩ := st_decFresh (HEADER_SIZE + AUTHENTICATOR_MACSIZE) (by decide)
            unfold expectDecoderNew at hp'
            simp only [hcmp, hov_beq, hdHdr, liftSpqrPanic, Bind.bind, Except.bind, liftM, monadLift, MonadLift.monadLift, Bool.false_eq_true, ↓reduceIte] at hp'
            cases hp'
    | _ => cases hp'

/-! ## 2. `ekSentCt1RecvCt2PanicSpec` & `ek_sent_ct1_recv_ct2_panic_loc_ok` -/

/-- Stack requirement of `EkSentCt1Received::recv_ct2_chunk` on its epoch-overflow panic path. -/
@[expose] def ekSentCt1PanicStackNeed {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl} (deps : SpqrRecvDeps F K onExit pl ctx m) : Nat := 0x9c0 + Nat.max PANIC_HOOK_STACK (Nat.max 16 (Nat.max deps.addChunkSN (Nat.max deps.decodedMsgSN (ekSentCt1MidSN deps))))

/-- AAPCS64 panic contract for `ekSentCt1RecvRecvCt2ChunkAtom`. -/
@[expose] def ekSentCt1RecvCt2PanicSpec (F : ShaCompress) (K : MlKem) (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac) (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received spqrPolyApi (spqrAuthApi F))
    (epoch : Epoch) (chunk : Chunk) (abortPre : SepProp)
    (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧ rb.x2 = epoch ∧ rb.x3 = chunkPtr ∧ BOk (.ekSentCt1Received self) ∧ (States.recv K (.ekSentCt1Received self) { epoch := epoch, payload := .ct2 chunk }).isPanic = true ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 0x1f8 ≤ 2 ^ 64 ∧ selfPtr.toNat % 8 = 0 ∧
      selfPtr.toNat + 0x1f8 ≤ 2 ^ 64 ∧ chunkPtr.toNat + 34 ≤ 2 ^ 64 ∧ physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 0x1f8 ∗ ChunkedEkSentCt1ReceivedOwn block selfPtr .full self ∗
    ChunkOwn chunkPtr dqChunk chunk ∗ heap physAvail slotsAvail ∗ abortPre
  post := fun _ _ => ⌜False⌝

#derive_abi_frames ekSentCt1RecvCt2PanicSpec

attribute [local simp] ekSentCt1RecvCt2PanicSpec_frameX16 ekSentCt1RecvCt2PanicSpec_frameX30

private theorem tst_w26_zero_beq (c : BitVec 8) : (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) ||| BitVec.zeroExtend 64 c)) &&& 1095216660735#64) == 0#32) = !(c != 0#8) := by revert c; decide

private theorem rawVecGrowCapGen_ct1_le {ct1Cap : Nat} (hge : 960 ≤ ct1Cap) (hle : ct1Cap ≤ 1087) : rawVecGrowCapGen 1 ct1Cap 1088 ≤ 2174 ∧ 1088 ≤ rawVecGrowCapGen 1 ct1Cap 1088 := by have hm : rawVecMinNonZeroCap 1 = 8 := rfl; unfold rawVecGrowCapGen; rw [hm]; simp only [Nat.max_def]; split_ifs <;> omega

private theorem rodata_3_extract {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (hctx : ctx ⊢ SpqrRecvCodeCtx pl) : ctx ⊢ ⌜(pl.atomAddr sckaLabelAtom.id).toNat + 33 ≤ 2 ^ 64 ∧ (pl.atomAddr zeroSalt32Atom.id).toNat + 32 ≤ 2 ^ 64 ∧ (pl.atomAddr ctLabelAtom.id).toNat + 35 ≤ 2 ^ 64⌝ ∗
      ctx ∗ ptsTo (pl.atomAddr sckaLabelAtom.id) .discarded sckaKeyInfoPrefix ∗
      ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8) ∗
      ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel := by
  have hs1 : ctx ⊢ RODataAtomLoaded sckaLabelAtom pl := Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel); have hs2 : ctx ⊢ RODataAtomLoaded zeroSalt32Atom pl := Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hs3 : ctx ⊢ RODataAtomLoaded ctLabelAtom pl := Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel); have hb1 := Entails.trans hs1 roDataAtomLoaded_ptsTo_bounds; have hb2 := Entails.trans hs2 roDataAtomLoaded_ptsTo_bounds; have hb3 := Entails.trans hs3 roDataAtomLoaded_ptsTo_bounds
  rw [sckaLabelAtom_bytes, (by decide : sckaLabelAtom.size = 33)] at hb1; rw [zeroSalt32Atom_bytes, (by decide : zeroSalt32Atom.size = 32)] at hb2; rw [ctLabelAtom_bytes, (by decide : ctLabelAtom.size = 35)] at hb3
  have h1 : ctx ⊢ ⌜(pl.atomAddr sckaLabelAtom.id).toNat + 33 ≤ 2 ^ 64⌝ ∗ ptsTo (pl.atomAddr sckaLabelAtom.id) .discarded sckaKeyInfoPrefix := by refine Entails.trans hb1 ?_; sep_cancel; omega
  have h2 : ctx ⊢ ⌜(pl.atomAddr zeroSalt32Atom.id).toNat + 32 ≤ 2 ^ 64⌝ ∗ ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8) := by refine Entails.trans hb2 ?_; sep_cancel; omega
  have h3 : ctx ⊢ ⌜(pl.atomAddr ctLabelAtom.id).toNat + 35 ≤ 2 ^ 64⌝ ∗ ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel := by refine Entails.trans hb3 ?_; sep_cancel; omega
  have hdup : ctx ⊢ ctx ∗ ctx ∗ ctx ∗ ctx := by
    conv_lhs => rw [pers_dup ctx]
    exact sepConj_mono Entails.rfl (Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono Entails.rfl (Entails.of_eq (pers_dup ctx))))
  refine Entails.trans hdup (Entails.trans (sepConj_mono Entails.rfl (sepConj_mono h1 (sepConj_mono h2 h3))) ?_); sep_cancel

private theorem split_off (b o1 o2 : BitVec 64) (m n tot : Nat) (hm : m + n = tot := by decide) (hb : tot < 2 ^ 64 := by decide) (ho : o1 + BitVec.ofNat 64 m = o2 := by decide) : ptsToUninit (b + o1) tot = (ptsToUninit (b + o1) m ∗ ptsToUninit (b + o2) n) := by
  subst hm ho; rw [ptsToUninit_add (by omega), BitVec.add_assoc]

private theorem reaches_unpack_vec_pos {onExit : ProcessOutcome → Prop} {pc : BitVec 64} {block : BitVec 64 → Nat → SepProp} {pre rest : SepProp} {post : BitVec 64 → SepProp} (ptr : BitVec 64) (bs : List (BitVec 8)) (hne : bs.length ≠ 0)
    (hk : ∀ (cap : Nat) (bufPtr : BitVec 64), bs.length ≤ cap → cap < 2 ^ 63 → bufPtr ≠ 0#64 → bufPtr.toNat + cap ≤ 2 ^ 64 → Reaches onExit pc (ptsToU64 ptr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (ptr + 8#64) .full bufPtr ∗ ptsToU64 (ptr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗
        (ptsTo bufPtr .full bs ∗ ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap) ∗ rest) post)
    (hpull : pre ⊢ SpqrByteVecOwn block ptr .full bs ∗ rest := by sep_cancel; exact Entails.rfl) :
    Reaches onExit pc pre post := by
  refine Reaches.mono_pre hpull ?_; rw [spqrByteVecOwn_eq block ptr .full bs]
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro cap; rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro bufPtr
  rw [sepConj_assoc]; apply Reaches.pure_left; rintro ⟨_, hle, hlt, hnz, hbnd⟩; have hc0 : cap ≠ 0 := by omega
  simp only [hc0, ↓reduceIte]
  exact Reaches.mono_pre (by simp only [sepConj_assoc]; exact Entails.rfl) (hk cap bufPtr hle hlt hnz hbnd)

set_option maxHeartbeats 2000000 in
private theorem ek_ct2_panic_from_2ac {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx abortPre pre2 frame2 : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {post : BitVec 64 → SepProp} (hpl : SpqrRecvPlacement pl) (hpl_spqr : CliSpqrPanicPlacement pl) (hctx : ctx ⊢ SpqrRecvCodeCtx pl) (hro : ctx ⊢ CliSpqrPanicRoCtx pl) (deps : SpqrRecvDeps F K onExit pl ctx m) (hp : CliPanicLocContracts onExit pl ctx m.Heap abortPre) (spBase ct2Ptr macPtr ct1Ptr' : BitVec 64) (ct1Cap' pa_r sa_r stRem : Nat) (auth' : Authenticator) (ct1Vec : List.Vector (BitVec 8) 960) (ct2Vec : List.Vector (BitVec 8) 128) (mac : List (BitVec 8)) (rb2 : MachineRegs) (hsp16 : spBase.toNat % 16 = 0) (_hsp_base_bnd : spBase.toNat + 0x960 ≤ 2 ^ 64) (hsb_pan : PANIC_HOOK_STACK ≤ stRem) (hst_16 : 16 ≤ stRem) (_hst_c3 : deps.concat3SN ≤ stRem) (_hst_hm : deps.hmacSN ≤ stRem) (_hst_da : deps.deallocSN ≤ stRem) (_hct2_bnd1 : ct2Ptr.toNat + 128 ≤ 2 ^ 64) (hmacPtr_bnd : macPtr.toNat + 32 ≤ 2 ^ 64) (_hctl_bnd : (pl.atomAddr ctLabelAtom.id).toNat + 35 ≤ 2 ^ 64) (hrk'_len : auth'.rootKey.length = 32) (hmk'_len : auth'.macKey.length = 32) (hmac_len : mac.length = 32) (_hsp2 : rb2.sp = spBase) (_hx8_2 : rb2.x8 = 960#64) (_hx20_2 : rb2.x20 = rev64 (BitVec.allOnes 64)) (_hx22_2 : rb2.x22 = BitVec.allOnes 64) (_hx23_2 : rb2.x23 = 32#64) (_hx25_2 : rb2.x25 = ct2Ptr) (_hx29_2 : rb2.x29 = spBase + 0x960#64) (hct1'_cap : 1088 ≤ ct1Cap' ∧ ct1Cap' < 2 ^ 63 ∧ ct1Ptr' ≠ 0#64 ∧ ct1Ptr'.toNat + ct1Cap' ≤ 2 ^ 64) (_hpa_r : optAllocPhysCost 1131 + deps.hmacPhysNeed ≤ pa_r) (_hsa_r : optAllocSlotsCost 1131 + deps.hmacSlotsNeed ≤ sa_r)
    (hcmp_false : (compare_prefix mac ((hmacWith F auth'.macKey (Authenticator.ctLabel ++ toBEBytes 8 (BitVec.allOnes 64) ++ (ct1Vec.toList ++ ct2Vec.toList))).take 32) != 0#8) = false)
    (hpull2 : pre2 ⊢ ctx ∗ ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel ∗ regsOwn rb2 ∗ StackBelow spBase stRem ∗ ptsToUninit spBase 8 ∗ ptsToU64 (spBase + 8#64) .full 160#64 ∗ ptsToU64 (spBase + 0x30#64) .full macPtr ∗ ptsToU64 (spBase + 0x38#64) .full ct1Ptr' ∗ AuthenticatorOwn m.Block (spBase + 0x490#64) .full auth' ∗ ptsToU64 (spBase + 0x4c0#64) .full (BitVec.ofNat 64 ct1Cap') ∗ ptsToU64 (spBase + 0x4c8#64) .full ct1Ptr' ∗ ptsToUninit (spBase + 0x240#64) 64 ∗ ptsToUninit (spBase + 0x4e0#64) 48 ∗ ptsToUninit (spBase + 0x8a0#64) 24 ∗ ptsTo ct1Ptr' .full ct1Vec.toList ∗ ptsToUninit (ct1Ptr' + 960#64) (ct1Cap' - 960) ∗ m.Block ct1Ptr' ct1Cap' ∗ ptsTo ct2Ptr .full ct2Vec.toList ∗ ptsTo macPtr .full mac ∗ m.Heap pa_r sa_r ∗ abortPre ∗ frame2) :
    Reaches onExit (pl.atomAddr ekSentCt1RecvRecvCt2ChunkAtom.id + 0x2ac#64) pre2 post := by
  have hcode : ctx ⊢ CodeAtomLoaded ekSentCt1RecvRecvCt2ChunkAtom pl := Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel); have hv18 := hpl.ven_ek_sent_ct1 0x31c (by decide); have hv19 := hpl.ven_ek_sent_ct1 0x344 (by decide); have hv20 := hpl.ven_ek_sent_ct1 0x358 (by decide); have hv21 := hpl.ven_ek_sent_ct1 0x4c4 (by decide); have hv22 := hpl.ven_ek_sent_ct1 0x4dc (by decide); have hv24 := hpl_spqr.no_ven_ek_ct2_panic; have hloc145 := (cliSpqrPanic_loc_contexts hpl_spqr hro).2.2.2.2; have hcode_ct : (ctx ∗ ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel) ⊢ CodeAtomLoaded ekSentCt1RecvRecvCt2ChunkAtom pl := Entails.trans (sepConj_elim_left _ _) hcode
  have hcode_ct2 : (ctx ∗ ctx ∗ ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel) ⊢ CodeAtomLoaded ekSentCt1RecvRecvCt2ChunkAtom pl := Entails.trans (sepConj_elim_left _ _) hcode; have hcode_ct2_la : ((ctx ∗ ctx) ∗ ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel) ⊢ CodeAtomLoaded ekSentCt1RecvRecvCt2ChunkAtom pl := by simp only [sepConj_assoc]; exact hcode_ct2
  obtain ⟨hct1'_ge, hct1'_lt, hct1'_nz, hct1'_bnd⟩ := hct1'_cap; have hct1_len : ct1Vec.toList.length = 960 := ct1Vec.2; have hct2_len : ct2Vec.toList.length = 128 := ct2Vec.2
  refine Reaches.mono_pre hpull2 ?_; unfold AuthenticatorOwn
  refine reaches_pure_pull (φ := (spBase + 0x490#64).toNat + 48 ≤ 2 ^ 64) (by sep_cancel; exact Entails.rfl) fun _ => ?_
  refine reaches_unpack_vec_pos (spBase + 0x490#64) auth'.rootKey (by rw [hrk'_len]; decide) fun rkCap' rkPtr' hrk_le _ _ _ => ?_
  simp only [hrk'_len, BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_unpack_vec_pos (spBase + 0x4a8#64) auth'.macKey (by rw [hmk'_len]; decide) fun mkCap' mkPtr' hmk_le _ _ hmk_bnd => ?_
  simp only [hmk'_len, BitVec.add_assoc, BitVec.reduceAdd]
  have hct1_tail : ptsToUninit (ct1Ptr' + 960#64) (ct1Cap' - 960) = (ptsToUninit (ct1Ptr' + 960#64) 128 ∗ ptsToUninit (ct1Ptr' + 1088#64) (ct1Cap' - 1088)) := by
    have h := ptsToUninit_add (addr := ct1Ptr' + 960#64) (m := 128) (n := ct1Cap' - 1088) (by omega); have hsum : 128 + (ct1Cap' - 1088) = ct1Cap' - 960 := by omega
    have ha : (ct1Ptr' + 960#64) + 128#64 = ct1Ptr' + 1088#64 := by rw [BitVec.add_assoc]; rfl
    rw [← hsum, h, ha]
  rw [hct1_tail, ptsToUninit_split2 (ct1Ptr' + 960#64) 64 64 (by decide), ptsToUninit_split2 (ct1Ptr' + 960#64) 32 32 (by decide), ptsToUninit_split2 ((ct1Ptr' + 960#64) + 64#64) 32 32 (by decide), ptsTo_128_split ct2Ptr hct2_len, split_off spBase 0x240#64 0x248#64 8 56 64, split_off spBase 0x4e0#64 0x4e8#64 8 40 48, split_off spBase 0x4e8#64 0x4f0#64 8 32 40, split_off spBase 0x4f0#64 0x4f8#64 8 24 32, split_off spBase 0x4f8#64 0x500#64 8 16 24, split_off spBase 0x500#64 0x508#64 8 8 16]
  have hrb2_eq : regsOwn rb2 = regsOwn { rb2 with sp := spBase, x8 := 960#64, x20 := rev64 (BitVec.allOnes 64), x22 := BitVec.allOnes 64, x23 := 32#64, x25 := ct2Ptr, x29 := spBase + 0x960#64 } := congrArg regsOwn (by cases rb2; dsimp only at *; simp_all); simp only [BitVec.add_assoc, BitVec.reduceAdd]; sep_rw [Entails.of_eq hrb2_eq]; sym_steps 28
  (repeat rw [sp_frame_sub]); simp only [movw_35, movw_3]; simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 from rfl]; have hct1_app_128 := ptsTo_128_quad_eq (ct1Ptr' + 960#64) hct2_len; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hct1_app_128; sep_rw [Entails.of_eq (ptsTo_128_split ct2Ptr hct2_len).symm, Entails.of_eq hct1_app_128]
  have hct1_full : (ptsTo ct1Ptr' .full ct1Vec.toList ∗ ptsTo (ct1Ptr' + 960#64) .full ct2Vec.toList) = ptsTo ct1Ptr' .full (ct1Vec.toList ++ ct2Vec.toList) := by simpa only [hct1_len] using (ptsTo_append (addr := ct1Ptr') (dq := .full) (bs1 := ct1Vec.toList) (bs2 := ct2Vec.toList) (by simp [hct1_len, hct2_len])).symm
  have hbe_ep : ptsTo (spBase + 0x240#64) .full (leBytes64 (rev64 (BitVec.allOnes 64))) = ptsTo (spBase + 0x240#64) .full (toBEBytes 8 (BitVec.allOnes 64)) := by rw [leBytes64_rev64_eq_u64ToBeBytes, u64ToBeBytes_eq_toBEBytes8]
  have hl_ctl : Authenticator.ctLabel.length = 35 := by decide
  have hl_be : (toBEBytes 8 (BitVec.allOnes 64)).length = 8 := by simp [toBEBytes]
  have hsp_240_bnd : (spBase + 0x240#64).toNat + (toBEBytes 8 (BitVec.allOnes 64)).length ≤ 2 ^ 64 := by rw [hl_be]; exact add_ofNat_bound (ptr := spBase) (n1 := 0x240) (n2 := 8) (by omega)
  have h4f8_len : ptsTo (spBase + 0x4f8#64) .full (leBytes64 8#64) = ptsToU64 (spBase + 0x4f8#64) .full (BitVec.ofNat 64 (toBEBytes 8 (BitVec.allOnes 64)).length) := by rw [hl_be]; rfl
  have h508_len : ptsTo (spBase + 0x508#64) .full (leBytes64 1088#64) = ptsToU64 (spBase + 0x508#64) .full (BitVec.ofNat 64 (ct1Vec.toList.length + ct2Vec.toList.length)) := by rw [hct1_len, hct2_len]; rfl
  have htot1131 : Authenticator.ctLabel.length + (toBEBytes 8 (BitVec.allOnes 64)).length + (ct1Vec.toList.length + ct2Vec.toList.length) = 1131 := by rw [hl_ctl, hl_be, hct1_len, hct2_len]
  have htot_max : Authenticator.ctLabel.length + (toBEBytes 8 (BitVec.allOnes 64)).length + (ct1Vec.toList.length + ct2Vec.toList.length) ≤ MAX_MALLOC_REQ := by rw [htot1131]; decide
  have hpa_c3 : optAllocPhysCost (Authenticator.ctLabel.length + (toBEBytes 8 (BitVec.allOnes 64)).length + (ct1Vec.toList.length + ct2Vec.toList.length)) ≤ pa_r := by rw [htot1131]; omega
  have hsa_c3 : optAllocSlotsCost (Authenticator.ctLabel.length + (toBEBytes 8 (BitVec.allOnes 64)).length + (ct1Vec.toList.length + ct2Vec.toList.length)) ≤ sa_r := by rw [htot1131]; omega
  sep_rw [Entails.of_eq hct1_full, Entails.of_eq hbe_ep, Entails.of_eq h4f8_len, Entails.of_eq h508_len]
  sym_call (deps.slice_concat3_ok (spBase + 0x8a0#64) (spBase + 0x4e0#64) (pl.atomAddr ctLabelAtom.id) (spBase + 0x240#64) ct1Ptr' .full .discarded .full .full Authenticator.ctLabel (toBEBytes 8 (BitVec.allOnes 64)) (ct1Vec.toList ++ ct2Vec.toList) pa_r sa_r); rw [hl_ctl, hct1_len, hct2_len]
  let ctMacData := Authenticator.ctLabel ++ toBEBytes 8 (BitVec.allOnes 64) ++ (ct1Vec.toList ++ ct2Vec.toList); have hl_data : ctMacData.length = 1131 := by dsimp only [ctMacData]; simp only [List.length_append, hl_ctl, hl_be, hct1_len, hct2_len]
  refine reaches_unpack_vec_pos (spBase + 0x8a0#64) ctMacData (by rw [hl_data]; decide) fun dataCap dataPtr hdata_le hdata_lt _ hdata_bnd => ?_
  simp only [hl_data, BitVec.add_assoc, BitVec.reduceAdd]; have h8a8_pair := u64_pair_eq_ptsTo16 (spBase + 0x8a8#64) dataPtr 1131#64; have hu_4e0_24' := u64_triple_uninit (spBase + 0x4e0#64) (pl.atomAddr ctLabelAtom.id) 35#64 (spBase + 0x240#64); have hu_4f8_24' := u64_triple_uninit (spBase + 0x4f8#64) 8#64 ct1Ptr' 1088#64
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at h8a8_pair hu_4e0_24' hu_4f8_24'; sep_rw [Entails.of_eq h8a8_pair, hu_4e0_24', hu_4f8_24']; sym_steps 9; simp only [movw_1]; simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) = 32#64 from rfl]
  have hmk_bv : (32#64 : BitVec 64) = BitVec.ofNat 64 auth'.macKey.length := by rw [hmk'_len]
  have hdata_bv : (1131#64 : BitVec 64) = BitVec.ofNat 64 ctMacData.length := by rw [hl_data]
  sym_call (deps.hmac_ok (spBase + 0x4e0#64) mkPtr' dataPtr .full .full auth'.macKey ctMacData (pa_r - optAllocPhysCost 1131) (sa_r - optAllocSlotsCost 1131))
  refine reaches_exists_pull (by sep_cancel; exact Entails.rfl) fun pa_hm => ?_
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro sa_hm; rw [sepConj_assoc]; apply Reaches.pure_left; rintro ⟨_, _⟩
  have hu_data : (ptsTo dataPtr .full ctMacData ∗ ptsToUninit (dataPtr + 1131#64) (dataCap - 1131) ∗ m.Block dataPtr dataCap) ⊢ |==> (ptsToUninit dataPtr dataCap ∗ m.Block dataPtr dataCap) := by simpa only [hl_data] using reclaim_byteVec_buf m (bs := ctMacData) (bufPtr := dataPtr) (cap := dataCap) (by omega) hdata_lt
  sep_rw [hu_data]; sym_steps 1; sym_branch hbr_data; (on_goal 1 => exact absurd (beq_iff_eq.mp hbr_data) (bv64_ofNat_ne_zero (by omega) hdata_lt)); sym_steps 2; simp only [movw_1]; sym_call (deps.dealloc_no_refund_ok dataPtr dataCap pa_hm sa_hm)
  let computedMac := (hmacWith F auth'.macKey ctMacData).take 32; have hcomp_len : computedMac.length = 32 := Authenticator.length_macCtUnchecked F auth' (BitVec.allOnes 64) (ct1Vec.toList ++ ct2Vec.toList)
  refine reaches_unpack_vec_pos (spBase + 0x4e0#64) computedMac (by rw [hcomp_len]; decide) fun hmacCap hmacPtr hhmac_le hhmac_lt _ hhmac_bnd => ?_
  simp only [hcomp_len, BitVec.add_assoc, BitVec.reduceAdd]; sym_steps 1; refine reaches_intro_regs fun rb_pre hrb_pre => ?_
  have hpre_sp : rb_pre.sp = spBase := by rw [hrb_pre]
  have hmac_160 : (BitVec.ofNat 64 (128 + mac.length)) = 160#64 := by rw [hmac_len]
  refine ek_ct2_compare_reaches hcode hv21 deps.is_non_zero_ok rb_pre stRem macPtr hmacPtr mac computedMac (by rw [hpre_sp]; exact hsp16) hst_16 (by omega) hcomp_len (by rw [hrb_pre, hmac_len]) (by rw [hrb_pre]) (fun _ => by rw [hmac_len]; exact hmacPtr_bnd) (by omega) (by rw [hpre_sp, hmac_160]; unfold ptsToU64; sep_cancel; exact Entails.rfl)
    fun rb_cmp hx0_cmp _ _ _ hx22_c _ _ _ _ _ hx28_c hx29_c hsp_c => ?_
  rw [hpre_sp]; have hu_hmac : (ptsTo hmacPtr .full computedMac ∗ ptsToUninit (hmacPtr + 32#64) (hmacCap - 32) ∗ m.Block hmacPtr hmacCap) ⊢ |==> (ptsToUninit hmacPtr hmacCap ∗ m.Block hmacPtr hmacCap) := by simpa only [hcomp_len] using reclaim_byteVec_buf m (bs := computedMac) (bufPtr := hmacPtr) (cap := hmacCap) (by omega) hhmac_lt
  have hcmp_eq : regsOwn rb_cmp = regsOwn { rb_cmp with sp := spBase, x22 := BitVec.allOnes 64, x28 := hmacPtr, x29 := spBase + 0x960#64 } := congrArg regsOwn (by
    have h1 := hsp_c.sp_eq.trans hpre_sp
    have h2 : rb_cmp.x22 = BitVec.allOnes 64 := by rw [hx22_c, hrb_pre]
    have h3 : rb_cmp.x28 = hmacPtr := by rw [hx28_c, hrb_pre]
    have h4 : rb_cmp.x29 = spBase + 0x960#64 := by rw [hx29_c, hrb_pre]
    cases rb_cmp; dsimp only at *; simp_all)
  sep_rw [hu_hmac, Entails.of_eq hcmp_eq]; sym_steps 2; sym_branch hbr_hmac
  (on_goal 1 => exact absurd (beq_iff_eq.mp hbr_hmac) (bv64_ofNat_ne_zero (by omega) hhmac_lt)); sym_steps 2; rw [hx0_cmp]; simp only [movw_1]; sym_call (deps.dealloc_no_refund_ok hmacPtr hmacCap pa_hm sa_hm); sym_steps 2
  sym_branch hbr_cmp
  · sym_steps 1; sym_branch hbr_ovf
    sym_steps to 0x8e4; sym_call (panicConstAddAt_of_loc' hloc145 hsb_pan hp); exact reaches_false_of_call
  · exfalso; rw [tst_w26_zero_beq] at hbr_cmp; rw [hcmp_false] at hbr_cmp; simp at hbr_cmp

set_option linter.unusedTactic false in
set_option maxHeartbeats 2000000 in
private theorem ek_ct2_panic_from_128 {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx abortPre frame1 : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} {post : BitVec 64 → SepProp} (hpl : SpqrRecvPlacement pl) (hpl_spqr : CliSpqrPanicPlacement pl) (hctx : ctx ⊢ SpqrRecvCodeCtx pl) (hro : ctx ⊢ CliSpqrPanicRoCtx pl) (deps : SpqrRecvDeps F K onExit pl ctx m) (hp : CliPanicLocContracts onExit pl ctx m.Heap abortPre) (rb1 : MachineRegs) (macPtr : BitVec 64) (decCap pa_m sa_m stRem : Nat) (authSelf : Authenticator) (dkVec : List.Vector (BitVec 8) 2400) (ct1Vec : List.Vector (BitVec 8) 960) (ct2Vec : List.Vector (BitVec 8) 128) (mac : List (BitVec 8)) (hsp16 : rb1.sp.toNat % 16 = 0) (hsp_base_bnd : rb1.sp.toNat + 0x960 ≤ 2 ^ 64) (hsb_pan : PANIC_HOOK_STACK ≤ stRem) (hst_16 : 16 ≤ stRem) (hst_mid : ekSentCt1MidSN deps ≤ stRem) (hx22_1 : rb1.x22 = BitVec.allOnes 64) (hx23_1 : rb1.x23 = 32#64) (hx27_1 : rb1.x27 = BitVec.ofNat 64 decCap) (hx29_1 : rb1.x29 = rb1.sp + 0x960#64) (_h24_bnd : rb1.x24.toNat + 0x1f8 ≤ 2 ^ 64) (hct2_bnd1 : rb1.x0.toNat + 128 ≤ 2 ^ 64) (_hdec_bnd1 : rb1.x21.toNat + decCap ≤ 2 ^ 64) (hmacPtr_bnd : macPtr.toNat + 32 ≤ 2 ^ 64) (_hscka_bnd : (pl.atomAddr sckaLabelAtom.id).toNat + 33 ≤ 2 ^ 64) (_hsalt_bnd : (pl.atomAddr zeroSalt32Atom.id).toNat + 32 ≤ 2 ^ 64) (hctl_bnd : (pl.atomAddr ctLabelAtom.id).toNat + 35 ≤ 2 ^ 64) (hrk_len : authSelf.rootKey.length = 32) (hmac_len : mac.length = 32) (_hdec_le_cap : 160 ≤ decCap)
    (_hpa_need : mallocPhysCost 32 + optAllocPhysCost 41 + mallocPhysCost 32 + deps.authUpdatePhysNeed authSelf + maxUpTo reallocPhysCost 2174 + optAllocPhysCost 1131 + deps.hmacPhysNeed ≤ pa_m) (_hsa_need : mallocSlotsCost 32 + optAllocSlotsCost 41 + mallocSlotsCost 32 + deps.authUpdateSlotsNeed authSelf + maxUpTo reallocSlotsCost 2174 + optAllocSlotsCost 1131 + deps.hmacSlotsNeed ≤ sa_m)
    (hcmp_false : (compare_prefix mac ((hmacWith F (authSelf.update F (BitVec.allOnes 64) (hkdfToSliceUnchecked F (List.replicate 32 0#8) (K.decaps dkVec ct1Vec ct2Vec).toList (sckaKeyInfoPrefix ++ u64ToBeBytes (BitVec.allOnes 64)) 32)).macKey (Authenticator.ctLabel ++ toBEBytes 8 (BitVec.allOnes 64) ++ (ct1Vec.toList ++ ct2Vec.toList))).take 32) != 0#8) = false) :
    Reaches onExit (pl.atomAddr ekSentCt1RecvRecvCt2ChunkAtom.id + 0x128#64) (ctx ∗ ptsTo (pl.atomAddr sckaLabelAtom.id) .discarded sckaKeyInfoPrefix ∗ ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8) ∗ ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel ∗ regsOwn rb1 ∗ StackBelow rb1.sp stRem ∗ AuthenticatorOwn m.Block rb1.x24 .full authSelf ∗ SpqrByteVecOwn m.Block (rb1.x24 + 0x30#64) .full dkVec.toList ∗ SpqrByteVecOwn m.Block (rb1.x24 + 0x48#64) .full ct1Vec.toList ∗ ptsToUninit rb1.sp 8 ∗ ptsToU64 (rb1.sp + 8#64) .full 160#64 ∗ ptsToUninit (rb1.sp + 0x10#64) 8 ∗ ptsToUninit (rb1.sp + 0x18#64) 16 ∗ ptsToUninit (rb1.sp + 0x28#64) 8 ∗ ptsToU64 (rb1.sp + 0x30#64) .full macPtr ∗ ptsToUninit (rb1.sp + 0x38#64) 8 ∗ ptsToUninit (rb1.sp + 0x1f0#64) 32 ∗ ptsToUninit (rb1.sp + 0x210#64) 48 ∗ ptsToUninit (rb1.sp + 0x240#64) 64 ∗ ptsToUninit (rb1.sp + 0x480#64) 16 ∗ ptsToUninit (rb1.sp + 0x490#64) 48 ∗ ptsToUninit (rb1.sp + 0x4c0#64) 24 ∗ ptsToUninit (rb1.sp + 0x4e0#64) 960 ∗ ptsToUninit (rb1.sp + 0x8a0#64) 128 ∗ ptsToUninit (rb1.sp + 0x928#64) 32 ∗ ptsToUninit rb1.x0 128 ∗ m.Block rb1.x0 128 ∗ ptsTo macPtr .full mac ∗ m.Block macPtr 32 ∗ ptsTo rb1.x21 .full ct2Vec.toList ∗ ptsToUninit (rb1.x21 + 128#64) (decCap - 128) ∗ m.Block rb1.x21 decCap ∗ m.Heap pa_m sa_m ∗ abortPre ∗ frame1) post := by
  have hcode : ctx ⊢ CodeAtomLoaded ekSentCt1RecvRecvCt2ChunkAtom pl := Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel); have hv09 := hpl.ven_ek_sent_ct1 0x194 (by decide); have hv10 := hpl.ven_ek_sent_ct1 0x1dc (by decide); have hv11 := hpl.ven_ek_sent_ct1 0x1e0 (by decide); have hv12 := hpl.ven_ek_sent_ct1 0x1ec (by decide); have hv13 := hpl.ven_ek_sent_ct1 0x238 (by decide); have hv14 := hpl.ven_ek_sent_ct1 0x240 (by decide); have hv15 := hpl.ven_ek_sent_ct1 0x24c (by decide); have hv16 := hpl.ven_ek_sent_ct1 0x280 (by decide); have hv17 := hpl.ven_ek_sent_ct1 0x294 (by decide); have hv23 := hpl.ven_ek_sent_ct1 0x838 (by decide); have hv25 := hpl.ven_ek_sent_ct1 0x888 (by decide)
  have hcode_ra : (ctx ∗ ptsTo (pl.atomAddr sckaLabelAtom.id) .discarded sckaKeyInfoPrefix ∗ ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8) ∗ ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel) ⊢ CodeAtomLoaded ekSentCt1RecvRecvCt2ChunkAtom pl := Entails.trans (sepConj_elim_left _ _) hcode; have hcode_la : (((ctx ∗ ptsTo (pl.atomAddr sckaLabelAtom.id) .discarded sckaKeyInfoPrefix) ∗ ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8)) ∗ ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel) ⊢ CodeAtomLoaded ekSentCt1RecvRecvCt2ChunkAtom pl := by simp only [sepConj_assoc]; exact hcode_ra
  dsimp only [ekSentCt1MidSN] at hst_mid; simp only [Nat.max_le] at hst_mid; obtain ⟨hst_al, hst_alz, hst_da, hst_re, hst_dc, hst_c2, hst_hk, hst_au, hst_c3, hst_hm, _⟩ := hst_mid; have hct2_len : ct2Vec.toList.length = 128 := ct2Vec.2
  refine reaches_reloc_pull rb1.x24 (relocatable_authenticatorOwn m.Block authSelf) (by omega) (by sep_cancel; exact Entails.rfl) fun authBs Hauth hauth_len hauth_rec => ?_
  have hdk_len : dkVec.toList.length = 2400 := dkVec.2
  refine reaches_unpack_vec_pos (rb1.x24 + 0x30#64) dkVec.toList (by rw [hdk_len]; decide) fun dkCap dkPtr hdk_le _ hdk_nz hdk_bnd => ?_
  simp only [hdk_len, BitVec.add_assoc, BitVec.reduceAdd]; have hct1_len : ct1Vec.toList.length = 960 := ct1Vec.2
  refine reaches_unpack_vec_pos (rb1.x24 + 0x48#64) ct1Vec.toList (by rw [hct1_len]; decide) fun ct1Cap ct1Ptr hct1_le hct1_lt hct1_nz hct1_bnd => ?_
  rw [hct1_len] at hct1_le; simp only [hct1_len, BitVec.add_assoc, BitVec.reduceAdd]; have hdk_pair := u64_pair_eq_ptsTo16 (rb1.x24 + 0x30#64) (BitVec.ofNat 64 dkCap) dkPtr; have hct1_pair := u64_pair_eq_ptsTo16 (rb1.x24 + 0x48#64) (BitVec.ofNat 64 ct1Cap) ct1Ptr; have ha_split := ptsTo_48_split_add rb1.x24 0#64 hauth_len
  simp only [BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] at hdk_pair hct1_pair ha_split
  rw [ptsTo_128_split rb1.x21 hct2_len, ptsToUninit_split2 rb1.x0 64 64 (by decide), ptsToUninit_split2 rb1.x0 32 32 (by decide), ptsToUninit_split2 (rb1.x0 + 64#64) 32 32 (by decide), ha_split, split_off rb1.sp 0x490#64 0x4a0#64 16 32 48, split_off rb1.sp 0x4a0#64 0x4b0#64 16 16 32, split_off rb1.sp 0x4c0#64 0x4d0#64 16 8 24]
  sep_rw [Entails.of_eq hdk_pair, Entails.of_eq hct1_pair]; simp only [BitVec.add_assoc, BitVec.reduceAdd]; sym_steps 1; rw [hx23_1, hx27_1, hx29_1]; sym_steps 21
  (try simp only [AtomSep.word128OfBytesLE_append_leBytes128_zero]); (try simp only [AtomSep.word128OfBytesLE_append_leBytes128_sixteen]); (try simp only [AtomSep.word128OfBytesLE_leBytes128])
  sym_branch hbr_960
  have h4c0_back : ptsTo (rb1.sp + 0x4c0#64) .full (leBytes128 (ct1Ptr ++ BitVec.ofNat 64 ct1Cap)) = (ptsToU64 (rb1.sp + 0x4c0#64) .full (BitVec.ofNat 64 ct1Cap) ∗ ptsToU64 (rb1.sp + 0x4c8#64) .full ct1Ptr) := by
    rw [leBytes128_append]; simpa only [BitVec.add_assoc, BitVec.reduceAdd] using (u64_pair_eq_ptsTo16 (rb1.sp + 0x4c0#64) (BitVec.ofNat 64 ct1Cap) ct1Ptr).symm
  have h490_auth : (ptsTo (rb1.sp + 0x490#64) .full (leBytes128 (word128OfBytesLE authBs 0)) ∗ ptsTo (rb1.sp + 0x4a0#64) .full (leBytes128 (word128OfBytesLE authBs 16)) ∗ ptsTo (rb1.sp + 0x4b0#64) .full (leBytes128 (word128OfBytesLE authBs 32))) = ptsTo (rb1.sp + 0x490#64) .full authBs := by
    simpa only [BitVec.add_zero, BitVec.add_assoc, BitVec.reduceAdd] using (ptsTo_48_split_add (rb1.sp + 0x490#64) 0#64 hauth_len).symm
  have hsp_490_bnd := add_ofNat_bound (ptr := rb1.sp) (n1 := 0x490) (n2 := 48) (by omega); sep_rw [Entails.of_eq (ptsTo_128_quad_eq rb1.x0 hct2_len), Entails.of_eq (ptsTo_128_split rb1.x21 hct2_len).symm, Entails.of_eq h4c0_back, Entails.of_eq h490_auth, hauth_rec (rb1.sp + 0x490#64) hsp_490_bnd]
  sym_steps 4; (try simp only [movw_960]); (try simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 960#64) = 960#64 from rfl]); have hsp_4e0_bnd := add_ofNat_bound (ptr := rb1.sp) (n1 := 0x4e0) (n2 := 960) (by omega); have hpure_mc_ct1 := memcpy_pure ct1Vec.toList (rb1.sp + 0x4e0#64) ct1Ptr 960#64 960 rfl hct1_len hsp_4e0_bnd (by omega); sym_call (deps.memcpy_ok .full ct1Vec.toList)
  rw [ptsTo_128_split rb1.x0 hct2_len, split_off rb1.sp 0x8a0#64 0x8c0#64 32 96 128, split_off rb1.sp 0x8c0#64 0x8e0#64 32 64 96, split_off rb1.sp 0x8e0#64 0x900#64 32 32 64]; sym_steps 9
  (try simp only [AtomSep.word128OfBytesLE_append_leBytes128_zero]); (try simp only [AtomSep.word128OfBytesLE_append_leBytes128_sixteen]); (try simp only [AtomSep.word128OfBytesLE_leBytes128])
  sym_branch hbr_2400
  sym_branch hbr_dk0; (on_goal 1 => exact absurd (beq_iff_eq.mp hbr_dk0) hdk_nz)
  sym_steps 6; (repeat rw [sp_frame_sub]); have hct2_8a0 := ptsTo_128_quad_eq (rb1.sp + 0x8a0#64) hct2_len; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hct2_8a0
  sep_rw [Entails.of_eq (ptsTo_128_split rb1.x0 hct2_len).symm, Entails.of_eq hct2_8a0]; have hsp_8a0_bnd := add_ofNat_bound (ptr := rb1.sp) (n1 := 0x8a0) (n2 := 128) (by omega)
  have hsp_928_bnd := add_ofNat_bound (ptr := rb1.sp) (n1 := 0x928) (n2 := 32) (by omega); have hdk_2400_bnd : dkPtr.toNat + 2400 ≤ 2 ^ 64 := by omega
  sym_call (deps.decaps_ok dkPtr (rb1.sp + 0x4e0#64) (rb1.sp + 0x8a0#64) (rb1.sp + 0x928#64) .full .full .full dkVec ct1Vec ct2Vec)
  let ss0 := (K.decaps dkVec ct1Vec ct2Vec).toList; have hss0_len : ss0.length = 32 := (K.decaps dkVec ct1Vec ct2Vec).2
  have hu_4e0_960 : ptsTo (rb1.sp + 0x4e0#64) .full ct1Vec.toList ⊢ |==> (ptsToUninit (rb1.sp + 0x4e0#64) 48 ∗ ptsToUninit (rb1.sp + 0x510#64) 912) := by have hu := ptsTo_uninit_of_full (rb1.sp + 0x4e0#64) ct1Vec.toList; rw [hct1_len, split_off rb1.sp 0x4e0#64 0x510#64 48 912 960] at hu; exact hu
  have hu_8a0_128 : ptsTo (rb1.sp + 0x8a0#64) .full ct2Vec.toList ⊢ |==> (ptsToUninit (rb1.sp + 0x8a0#64) 24 ∗ ptsToUninit (rb1.sp + 0x8b8#64) 104) := by have hu := ptsTo_uninit_of_full (rb1.sp + 0x8a0#64) ct2Vec.toList; rw [hct2_len, split_off rb1.sp 0x8a0#64 0x8b8#64 24 104 128] at hu; exact hu
  sep_rw [hu_4e0_960, hu_8a0_128]; sym_call deps.shim_ok; sym_steps 2; (try simp only [movw_32]); (try simp only [movw_1]); (try simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) = 32#64 from rfl]); sym_call (deps.alloc_ok pa_m sa_m); rw [← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc]
  refine reaches_intro_regs fun rb_ss0 hrb_ss0 => reaches_pure_pull (φ := rb_ss0.x0 ≠ 0#64 ∧ rb_ss0.x0.toNat % 16 = 0 ∧ rb_ss0.x0.toNat + 32 ≤ Arm64.USER_VA_LIMIT ∧ rb_ss0.x0.toNat + 32 ≤ 2 ^ 64) (by sep_cancel <;> first | exact Entails.rfl | simp_all) fun ⟨hss0_nz, _, _, hss0_bnd⟩ => ?_
  rw [hrb_ss0]; sym_branch hbr_ss0_oom; (on_goal 1 => have hnz' := hss0_nz; rw [hrb_ss0] at hnz'; exact absurd (beq_iff_eq.mp hbr_ss0_oom) hnz'); rw [split_off rb1.sp 0x8a0#64 0x8a8#64 8 16 24, split_off rb1.sp 0x4e0#64 0x4e8#64 8 40 48, split_off rb1.sp 0x4e8#64 0x4f0#64 8 32 40, split_off rb1.sp 0x4f0#64 0x4f8#64 8 24 32, split_off rb1.sp 0x4f8#64 0x500#64 8 16 24]
  sym_steps 17; (try simp only [word128_readSlice32_0, word128_readSlice32_16]); (try simp only [AtomSep.word128OfBytesLE_append_leBytes128_zero]); (try simp only [AtomSep.word128OfBytesLE_append_leBytes128_sixteen]); (try simp only [AtomSep.word128OfBytesLE_leBytes128]); (repeat rw [sp_frame_sub]); (try simp only [movw_33]); (try simp only [movw_8]); (try simp only [movw_2]); (try simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 33#64) = 33#64 from rfl]); (try simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 8#64) = 8#64 from rfl]); (try simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 2#64) = 2#64 from rfl])
  have hss0_pair : leBytes128 (word128OfBytesLE ss0 0) ++ leBytes128 (word128OfBytesLE ss0 16) = ss0 := by
    rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by omega), AtomSep.Pure.leBytes128_word128OfBytesLE (by omega)]; simp only [List.drop_zero, show (ss0.drop 16).take 16 = ss0.drop 16 from List.take_of_length_le (by simp [hss0_len])]
    exact List.take_append_drop 16 ss0
  rw [hss0_pair]; have hu_928 : ptsTo (rb1.sp + 0x928#64) .full ss0 ⊢ |==> (ptsToUninit (rb1.sp + 0x928#64) 24 ∗ ptsToUninit (rb1.sp + 0x940#64) 8) := by
    have hu := ptsTo_uninit_of_full (rb1.sp + 0x928#64) ss0; rw [hss0_len, split_off rb1.sp 0x928#64 0x940#64 24 8 32] at hu; exact hu
  have hrev_be : ptsTo (rb1.sp + 0x8a0#64) .full (leBytes64 (rev64 rb1.x22)) = ptsTo (rb1.sp + 0x8a0#64) .full (u64ToBeBytes rb1.x22) := by rw [leBytes64_rev64_eq_u64ToBeBytes]
  have hl_scka : sckaKeyInfoPrefix.length = 33 := by decide
  have hl_u64be : (u64ToBeBytes rb1.x22).length = 8 := by simp [u64ToBeBytes]
  have htot41 : sckaKeyInfoPrefix.length + (u64ToBeBytes rb1.x22).length = 41 := by rw [hl_scka, hl_u64be]
  have htot41_max : sckaKeyInfoPrefix.length + (u64ToBeBytes rb1.x22).length ≤ MAX_MALLOC_REQ := by rw [htot41]; decide
  have hpa_c2 : optAllocPhysCost (sckaKeyInfoPrefix.length + (u64ToBeBytes rb1.x22).length) ≤ pa_m - mallocPhysCost 32 := by rw [htot41]; omega
  have hsa_c2 : optAllocSlotsCost (sckaKeyInfoPrefix.length + (u64ToBeBytes rb1.x22).length) ≤ sa_m - mallocSlotsCost 32 := by rw [htot41]; omega
  sep_rw [hu_928, Entails.of_eq hrev_be]; sym_call (deps.slice_concat2_ok (rb1.sp + 0x928#64) (rb1.sp + 0x4e0#64) (pl.atomAddr sckaLabelAtom.id) (rb1.sp + 0x8a0#64) .full .discarded .full sckaKeyInfoPrefix (u64ToBeBytes rb1.x22) (pa_m - mallocPhysCost 32) (sa_m - mallocSlotsCost 32)); (try rw [htot41]); (try rw [hl_scka]); (try rw [hl_u64be])
  let info := sckaKeyInfoPrefix ++ u64ToBeBytes rb1.x22; have hl_info : info.length = 41 := by dsimp [info]; simp [hl_scka, hl_u64be]
  refine reaches_unpack_vec_pos (rb1.sp + 0x928#64) info (by rw [hl_info]; decide) fun infoCap infoPtr hinfo_le _ _ hinfo_bnd => ?_
  simp only [hl_info, BitVec.add_assoc, BitVec.reduceAdd]; have h930_pair := u64_pair_eq_ptsTo16 (rb1.sp + 0x930#64) infoPtr 41#64; have h18_u64 := (u64_pair_eq_ptsTo16 (rb1.sp + 0x18#64) dkPtr (BitVec.ofNat 64 decCap)).symm
  have hu_4e0_24 := u64_triple_uninit (rb1.sp + 0x4e0#64) (pl.atomAddr sckaLabelAtom.id) 33#64 (rb1.sp + 0x8a0#64); simp only [BitVec.add_assoc, BitVec.reduceAdd] at h930_pair h18_u64 hu_4e0_24
  have hu_4e0_back : (ptsToU64 (rb1.sp + 0x4e0#64) .full (pl.atomAddr sckaLabelAtom.id) ∗ ptsToU64 (rb1.sp + 0x4e8#64) .full 33#64 ∗ ptsToU64 (rb1.sp + 0x4f0#64) .full (rb1.sp + 0x8a0#64) ∗ ptsToU64 (rb1.sp + 0x4f8#64) .full 8#64 ∗ ptsToUninit (rb1.sp + 0x500#64) 16) ⊢ |==> ptsToUninit (rb1.sp + 0x4e0#64) 48 := by
    have hu8 : ptsToU64 (rb1.sp + 0x4f8#64) .full 8#64 ⊢ |==> ptsToUninit (rb1.sp + 0x4f8#64) 8 := by simpa [ptsToU64, AtomSep.Pure.leBytes64_length] using ptsTo_uninit_of_full (rb1.sp + 0x4f8#64) (leBytes64 8#64)
    sep_rw [hu_4e0_24, hu8, Entails.of_eq (split_off rb1.sp 0x4f8#64 0x500#64 8 16 24).symm, Entails.of_eq (split_off rb1.sp 0x4e0#64 0x4f8#64 24 24 48).symm]; exact bupd_intro _
  have hu_8a0_24 : (ptsTo (rb1.sp + 0x8a0#64) .full (u64ToBeBytes rb1.x22) ∗ ptsToUninit (rb1.sp + 0x8a8#64) 16) ⊢ |==> ptsToUninit (rb1.sp + 0x8a0#64) 24 := by have hu := ptsTo_uninit_of_full (rb1.sp + 0x8a0#64) (u64ToBeBytes rb1.x22); rw [hl_u64be] at hu; sep_rw [hu, Entails.of_eq (split_off rb1.sp 0x8a0#64 0x8a8#64 8 16 24).symm]; exact bupd_intro _
  sep_rw [Entails.of_eq h930_pair, Entails.of_eq h18_u64, hu_4e0_back, hu_8a0_24]; sym_steps 1
  have hu_930 : ptsTo (rb1.sp + 0x930#64) .full (leBytes64 infoPtr ++ leBytes64 41#64) ⊢ |==> (ptsToUninit (rb1.sp + 0x930#64) 8 ∗ ptsToUninit (rb1.sp + 0x938#64) 8) := by
    have hu := ptsTo_uninit_of_full (rb1.sp + 0x930#64) (leBytes64 infoPtr ++ leBytes64 41#64); simp only [List.length_append, AtomSep.Pure.leBytes64_length] at hu; rw [split_off rb1.sp 0x930#64 0x938#64 8 8 16] at hu; exact hu
  sep_rw [hu_930]; sym_call deps.shim_ok; sym_steps 2; (try simp only [movw_32]); (try simp only [movw_1]); (try simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) = 32#64 from rfl])
  let pa_c2 := pa_m - mallocPhysCost 32 - optAllocPhysCost 41; let sa_c2 := sa_m - mallocSlotsCost 32 - optAllocSlotsCost 41
  sym_call (deps.alloc_zeroed_ok pa_c2 sa_c2); rw [← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc]
  refine reaches_intro_regs fun rb_ss hrb_ss => reaches_pure_pull (φ := rb_ss.x0 ≠ 0#64 ∧ rb_ss.x0.toNat % 16 = 0 ∧ rb_ss.x0.toNat + 32 ≤ Arm64.USER_VA_LIMIT ∧ rb_ss.x0.toNat + 32 ≤ 2 ^ 64) (by sep_cancel <;> first | exact Entails.rfl | simp_all) fun ⟨hss_nz, _, _, hss_bnd⟩ => ?_
  rw [hrb_ss]; sym_branch hbr_ss_oom; (on_goal 1 => have hnz' := hss_nz; rw [hrb_ss] at hnz'; exact absurd (beq_iff_eq.mp hbr_ss_oom) hnz'); sym_steps 11; (try simp only [movw_32]); (try simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) = 32#64 from rfl]); have hu_ss_init := ptsTo_uninit_of_full rb_ss.x0 (List.replicate 32 0#8)
  simp only [List.length_replicate] at hu_ss_init; rw [hrb_ss] at hu_ss_init; dsimp only [List.replicate] at hu_ss_init; sep_rw [hu_ss_init]
  have hsalt_lt : (List.replicate 32 (0#8 : BitVec 8)).length < 2 ^ 61 := by decide
  have hss0_lt : ss0.length < 2 ^ 61 := by rw [hss0_len]; decide
  have hinfo_lt61 : info.length < 2 ^ 61 := by rw [hl_info]; decide
  have hokm_max : 32 ≤ hkdfMaxOkmLen := by decide
  have hinfo_bnd41 : infoPtr.toNat + info.length ≤ 2 ^ 64 := by omega
  have hss0_bnd32 : rb_ss0.x0.toNat + ss0.length ≤ 2 ^ 64 := by rw [hss0_len]; exact hss0_bnd
  have hss0_bv : (32#64 : BitVec 64) = BitVec.ofNat 64 ss0.length := by rw [hss0_len]
  have hinfo_bv : (41#64 : BitVec 64) = BitVec.ofNat 64 info.length := by rw [hl_info]
  have hhkdf := deps.hkdf_to_slice_ok (pa_c2 - mallocPhysCost 32) (sa_c2 - mallocSlotsCost 32) (pl.atomAddr zeroSalt32Atom.id) rb_ss0.x0 infoPtr rb_ss.x0 .discarded .full .full (List.replicate 32 0#8) ss0 info 32; have hss_bnd_ret := hss_bnd; rw [hrb_ss0, hrb_ss] at hhkdf; rw [hrb_ss] at hss_bnd_ret; rw [hrb_ss0] at hss0_bnd32
  dsimp only at hhkdf hss_bnd_ret hss0_bnd32; sym_call hhkdf
  let ss := hkdfToSliceUnchecked F (List.replicate 32 0#8) ss0 info 32
  have hss_len : ss.length = 32 := hkdfToSliceUnchecked_length F _ _ _ 32; sym_steps 4; (try simp only [movw_32]); (try simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 32#64) = 32#64 from rfl]); have hsp_490_al : (rb1.sp + 0x490#64).toNat % 8 = 0 := by
    have : (rb1.sp + 0x490#64).toNat = rb1.sp.toNat + 0x490 := by rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega
  have hroot_max' : authSelf.rootKey.length + ss.length ≤ MAX_MALLOC_REQ := by rw [hrk_len, hss_len]; decide
  have hss_bv : (32#64 : BitVec 64) = BitVec.ofNat 64 ss.length := by rw [hss_len]
  have hau := deps.auth_update_ok (rb1.sp + 0x490#64) rb_ss.x0 .full authSelf rb1.x22 ss (pa_c2 - mallocPhysCost 32) (sa_c2 - mallocSlotsCost 32) (by omega); rw [hrb_ss] at hau; dsimp only at hau; sym_call hau
  refine reaches_exists_pull (by sep_cancel; exact Entails.rfl) fun pa_au => ?_
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro sa_au; rw [sepConj_assoc]; apply Reaches.pure_left; rintro ⟨hpa_au, hsa_au⟩
  let auth' := authSelf.update F rb1.x22 ss; obtain ⟨hrk'_len, hmk'_len⟩ := authUpdate_lengths F authSelf rb1.x22 ss; change auth'.rootKey.length = 32 at hrk'_len; change auth'.macKey.length = 32 at hmk'_len
  have hu_4d0 : ptsToU64 (rb1.sp + 0x4d0#64) .full 960#64 ⊢ |==> ptsToUninit (rb1.sp + 0x4d0#64) 8 := by simpa [ptsToU64, AtomSep.Pure.leBytes64_length] using ptsTo_uninit_of_full (rb1.sp + 0x4d0#64) (leBytes64 960#64)
  have hct1_bv_ge : (0x3c0#64 : BitVec 64) ≤ BitVec.ofNat 64 ct1Cap := by rw [BitVec.le_def]; simp only [BitVec.toNat_ofNat]; omega
  have hcf' : (compare_prefix mac ((hmacWith F auth'.macKey (Authenticator.ctLabel ++ toBEBytes 8 (BitVec.allOnes 64) ++ (ct1Vec.toList ++ ct2Vec.toList))).take 32) != 0#8) = false := by dsimp only [auth', ss, info, ss0]; rw [hx22_1]; exact hcmp_false
  sym_steps 3; by_cases hgrow : ct1Cap ≤ 1087
  · have hls : BitVec.ofNat 64 ct1Cap - 0x3c0#64 ≤ 0x7f#64 := by rw [BitVec.le_def, BitVec.toNat_sub_of_le hct1_bv_ge, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; change ct1Cap - 960 ≤ 127; omega
    sym_branch hbr_grow; (on_goal 2 => exact absurd hls (decide_eq_false_iff_not.mp hbr_grow))
    sym_steps 5; (try simp only [movw_960]); (try simp only [movw_128]); (try simp only [movw_1]); (try simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 960#64) = 960#64 from rfl]); (try simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 128#64) = 128#64 from rfl]); obtain ⟨hnew_le, hnew_ge⟩ := rawVecGrowCapGen_ct1_le hct1_le hgrow; have hnew_max : 1 * rawVecGrowCapGen 1 ct1Cap 1088 ≤ MAX_MALLOC_REQ := Nat.le_trans (by rw [Nat.one_mul]; exact hnew_le) (by decide : 2174 ≤ MAX_MALLOC_REQ)
    have hp_re := le_maxUpTo reallocPhysCost hnew_le; have hs_re := le_maxUpTo reallocSlotsCost hnew_le; have hct1_rem : ptsToUninit (ct1Ptr + 960#64) (ct1Cap - 960) = ptsToUninit (ct1Ptr + BitVec.ofNat 64 ct1Vec.toList.length) (1 * ct1Cap - ct1Vec.toList.length) := by rw [hct1_len, Nat.one_mul]
    sep_rw [Entails.of_eq hct1_rem, Entails.of_eq (show m.Block ct1Ptr ct1Cap = m.Block ct1Ptr (1 * ct1Cap) by rw [Nat.one_mul])]; sym_call (deps.do_reserve_grow_ok hpl hctx (rb1.sp + 0x4c0#64) ct1Ptr 1 1 ct1Cap ct1Vec.toList pa_au sa_au)
    refine reaches_exists_pull (by sep_cancel; exact Entails.rfl) fun ct1Ptr' => ?_
    rw [sepConj_assoc]; apply Reaches.pure_left; rintro ⟨hct1Ptr'_nz, _, _, hct1Ptr'_bnd⟩
    let ct1Cap' := rawVecGrowCapGen 1 ct1Cap 1088
    sym_steps 4; sep_rw [hu_4d0]; refine reaches_pull_regs (by sep_cancel; exact Entails.rfl) fun rb2 hrb2 => ?_
    exact ek_ct2_panic_from_2ac hpl hpl_spqr hctx hro deps hp rb1.sp rb1.x0 macPtr ct1Ptr' ct1Cap' (pa_au - reallocPhysCost (1 * ct1Cap') + freePhysRefund (1 * ct1Cap)) (sa_au - reallocSlotsCost (1 * ct1Cap')) stRem auth' ct1Vec ct2Vec mac rb2 hsp16 hsp_base_bnd hsb_pan hst_16 hst_c3 hst_hm hst_da hct2_bnd1 hmacPtr_bnd hctl_bnd hrk'_len hmk'_len hmac_len (by rw [hrb2]) (by rw [hrb2]) (by rw [hrb2, hx22_1]) (by rw [hrb2]; exact hx22_1) (by rw [hrb2]) (by rw [hrb2]) (by rw [hrb2]) ⟨hnew_ge, by dsimp [ct1Cap']; omega, hct1Ptr'_nz, by simpa [Nat.one_mul] using hct1Ptr'_bnd⟩ (by dsimp [ct1Cap', pa_c2] at *; rw [Nat.one_mul]; omega) (by dsimp [ct1Cap', sa_c2] at *; rw [Nat.one_mul]; omega) hcf' (by dsimp only [auth']; (try rw [hct1_len]); simp only [Nat.one_mul]; unfold ptsToU64; sep_cancel; exact Entails.rfl)
  · have hnls : ¬ (BitVec.ofNat 64 ct1Cap - 0x3c0#64 ≤ 0x7f#64) := by rw [BitVec.le_def, BitVec.toNat_sub_of_le hct1_bv_ge, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; change ¬ (ct1Cap - 960 ≤ 127); omega
    sym_branch hbr_grow; (on_goal 1 => exact absurd (of_decide_eq_true hbr_grow) hnls)
    sym_steps 1; (try simp only [movw_960]); (try simp only [show BitVec.zeroExtend 64 (BitVec.truncate 32 960#64) = 960#64 from rfl]); sep_rw [hu_4d0]; refine reaches_pull_regs (by sep_cancel; exact Entails.rfl) fun rb2 hrb2 => ?_
    exact ek_ct2_panic_from_2ac hpl hpl_spqr hctx hro deps hp rb1.sp rb1.x0 macPtr ct1Ptr ct1Cap pa_au sa_au stRem auth' ct1Vec ct2Vec mac rb2 hsp16 hsp_base_bnd hsb_pan hst_16 hst_c3 hst_hm hst_da hct2_bnd1 hmacPtr_bnd hctl_bnd hrk'_len hmk'_len hmac_len (by rw [hrb2]) (by rw [hrb2]) (by rw [hrb2, hx22_1]) (by rw [hrb2]; exact hx22_1) (by rw [hrb2]) (by rw [hrb2]) (by rw [hrb2]) ⟨by omega, hct1_lt, hct1_nz, hct1_bnd⟩ (by dsimp [pa_c2] at *; omega) (by dsimp [sa_c2] at *; omega) hcf' (by dsimp only [auth']; unfold ptsToU64; sep_cancel; exact Entails.rfl)

set_option linter.unusedTactic false in
set_option maxHeartbeats 2000000 in
/-- Location-aware `AbiCallOk` panic contract for `ekSentCt1RecvRecvCt2ChunkAtom`. -/
theorem ek_sent_ct1_recv_ct2_panic_loc_ok {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx abortPre : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} (hpl : SpqrRecvPlacement pl) (hpl_spqr : CliSpqrPanicPlacement pl) (hctx : ctx ⊢ SpqrRecvCodeCtx pl) (hro : ctx ⊢ CliSpqrPanicRoCtx pl)
    (deps : SpqrRecvDeps F K onExit pl ctx m) (hp : CliPanicLocContracts onExit pl ctx m.Heap abortPre)
    (outPtr selfPtr chunkPtr : BitVec 64) (dqChunk : Dfrac)
    (self : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received spqrPolyApi (spqrAuthApi F))
    (epoch : Epoch) (chunk : Chunk) (physAvail slotsAvail stackNeed : Nat)
    (hstack : ekSentCt1PanicStackNeed deps ≤ stackNeed) :
    AbiCallOk onExit (pl.atomAddr ekSentCt1RecvRecvCt2ChunkAtom.id) ctx (ekSentCt1RecvCt2PanicSpec F K m.Heap m.Block outPtr selfPtr chunkPtr dqChunk self epoch chunk abortPre physAvail slotsAvail (ekSentCt1PhysNeed deps self) (ekSentCt1SlotsNeed deps self) stackNeed) := by
  refine AbiCallOk.conseq (spec := ekSentCt1RecvCt2PanicSpec F K m.Heap m.Block outPtr selfPtr chunkPtr dqChunk self epoch chunk abortPre physAvail slotsAvail (ekSentCt1PhysNeed deps self) (ekSentCt1SlotsNeed deps self) (ekSentCt1PanicStackNeed deps)) hstack (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  have hcode : ctx ⊢ CodeAtomLoaded ekSentCt1RecvRecvCt2ChunkAtom pl := Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel); have hv01 := hpl.ven_ek_sent_ct1 0x50 (by decide); have hv02 := hpl.ven_ek_sent_ct1 0x5c (by decide); have hv03 := hpl.ven_ek_sent_ct1 0x68 (by decide); have hv04 := hpl.ven_ek_sent_ct1 0xec (by decide); have hv05 := hpl.ven_ek_sent_ct1 0xfc (by decide); have hv06 := hpl.ven_ek_sent_ct1 0x110 (by decide); have hv07 := hpl.ven_ek_sent_ct1 0x114 (by decide); have hv08 := hpl.ven_ek_sent_ct1 0x120 (by decide); apply AbiCallOk.of_exact_stack; intro rb hsp
  dsimp only [ekSentCt1RecvCt2PanicSpec, ekSentCt1PhysNeed, ekSentCt1SlotsNeed, ekSentCt1PanicStackNeed]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hx3, hbok, hpan, _, _, _, hself_bnd, hchk_bnd, hpa, hsa⟩ => ?_
  subst hx0 hx1 hx3; obtain ⟨s', chunk', dec1, decoded, dkVec, ct1Vec, ct2Vec, hst_eq, hep_all, hmsg_eq, hrk_len, _, _, _, hdk_eq, hct1_eq, hct2_eq, hd_wf0, _, hadd, hmsg, hdec160, hcmp_false⟩ := states_recv_panic_cases_of_bok hbok hpan
  injection hst_eq with hs_eq; subst hs_eq; have hep_eq : epoch = self.uc.epoch := congrArg Message.epoch hmsg_eq
  have hchk_eq : chunk = chunk' := by have := congrArg Message.payload hmsg_eq; injection this
  subst hchk_eq; have hx2_all : rb.x2 = BitVec.allOnes 64 := hx2.trans (hep_eq.trans hep_all)
  rcases self with ⟨⟨epSelf, authSelf, dkSelf, ct1Self⟩, receivingCt2⟩
  dsimp only [spqrPolyApi, spqrAuthApi] at *; subst hep_eq; subst hep_all; subst hdk_eq hct1_eq
  conv in regsOwn _ => rw [show rb = { rb with x2 := BitVec.allOnes 64 } by cases rb; dsimp only at hx2; subst hx2; rfl]
  refine Reaches.mono_pre (sepConj_mono (rodata_3_extract hctx) Entails.rfl) ?_
  rw [sepConj_assoc]; apply Reaches.pure_left; rintro ⟨hscka_bnd, hsalt_bnd, hctl_bnd⟩
  have hcode_ra : (ctx ∗ ptsTo (pl.atomAddr sckaLabelAtom.id) .discarded sckaKeyInfoPrefix ∗ ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8) ∗ ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel) ⊢ CodeAtomLoaded ekSentCt1RecvRecvCt2ChunkAtom pl := Entails.trans (sepConj_elim_left _ _) hcode; have hcode_la : (((ctx ∗ ptsTo (pl.atomAddr sckaLabelAtom.id) .discarded sckaKeyInfoPrefix) ∗ ptsTo (pl.atomAddr zeroSalt32Atom.id) .discarded (List.replicate 32 0#8)) ∗ ptsTo (pl.atomAddr ctLabelAtom.id) .discarded Authenticator.ctLabel) ⊢ CodeAtomLoaded ekSentCt1RecvRecvCt2ChunkAtom pl := by simp only [sepConj_assoc]; exact hcode_ra
  unfold ChunkedEkSentCt1ReceivedOwn UnchunkedEkSentCt1ReceivedOwn; dsimp only [spqrPolyApi, spqrAuthApi]
  refine reaches_pure_pull (φ := rb.x1.toNat + 0x1f8 ≤ 2 ^ 64) (by sep_cancel; exact Entails.rfl) fun _ => ?_
  refine reaches_pure_pull (φ := rb.x1.toNat + 0x68 ≤ 2 ^ 64) (by sep_cancel <;> first | exact Entails.rfl | omega) fun _ => ?_
  have hdec0_bnd := add_ofNat_bound (ptr := rb.x1) (n1 := 0x68) (n2 := 0x190) (by omega)
  refine reaches_reloc_pull (rb.x1 + 0x68#64) (relocatable_polyDecoderOwn m.Block receivingCt2) hdec0_bnd (by sep_cancel; exact Entails.rfl) fun dec0Bs Hdec0 hdec0_len hdec0_rec => ?_
  let r3 := Nat.max deps.decodedMsgSN (ekSentCt1MidSN deps); let r2 := Nat.max deps.addChunkSN r3; let r1 := Nat.max 16 r2; let stRem := Nat.max PANIC_HOOK_STACK r1
  have hsb_pan : PANIC_HOOK_STACK ≤ stRem := Nat.le_max_left _ _; have hst_r1 : r1 ≤ stRem := Nat.le_max_right _ _; have hst_16 : 16 ≤ stRem := Nat.le_trans (Nat.le_max_left _ _) hst_r1; have hst_r2 : r2 ≤ stRem := Nat.le_trans (Nat.le_max_right _ _) hst_r1
  have hst_add : deps.addChunkSN ≤ stRem := Nat.le_trans (Nat.le_max_left _ _) hst_r2; have hst_r3 : r3 ≤ stRem := Nat.le_trans (Nat.le_max_right _ _) hst_r2; have hst_msg : deps.decodedMsgSN ≤ stRem := Nat.le_trans (Nat.le_max_left _ _) hst_r3; have hst_mid : ekSentCt1MidSN deps ≤ stRem := Nat.le_trans (Nat.le_max_right _ _) hst_r3
  have hst_al : deps.allocSN ≤ stRem := by dsimp only [ekSentCt1MidSN] at hst_mid; simp only [Nat.max_le] at hst_mid; exact hst_mid.1
  sym_stack_alloc 0x9c0; rw [show 2496 + PANIC_HOOK_STACK.max (Nat.max 16 (deps.addChunkSN.max (deps.decodedMsgSN.max (ekSentCt1MidSN deps)))) - 2496 = stRem by dsimp [stRem, r1, r2, r3]; omega]; sym_steps 8; have hsp_eq : rb.sp - 96#64 - 2400#64 = rb.sp - 0x9c0#64 := by simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  simp only [hsp_eq]; let sp0 := rb.sp - 0x9c0#64
  rw [ptsToUninit_split2 sp0 8 2392 (by decide), split_off sp0 8#64 16#64 8 2384 2392, split_off sp0 16#64 24#64 8 2376 2384, split_off sp0 24#64 40#64 16 2360 2376, split_off sp0 40#64 48#64 8 2352 2360, split_off sp0 48#64 56#64 8 2344 2352, split_off sp0 56#64 64#64 8 2336 2344, split_off sp0 64#64 72#64 8 2328 2336, split_off sp0 72#64 472#64 400 1928 2328, split_off sp0 472#64 496#64 24 1904 1928, split_off sp0 496#64 528#64 32 1872 1904,
      split_off sp0 528#64 576#64 48 1824 1872, split_off sp0 576#64 640#64 64 1760 1824, split_off sp0 640#64 1144#64 504 1256 1760, split_off sp0 1144#64 1152#64 8 1248 1256, split_off sp0 1152#64 1168#64 16 1232 1248, split_off sp0 1168#64 1216#64 48 1184 1232, split_off sp0 1216#64 1240#64 24 1160 1184, split_off sp0 1240#64 1248#64 8 1152 1160, split_off sp0 1248#64 2208#64 960 192 1152, split_off sp0 2208#64 2336#64 128 64 192, split_off sp0 2336#64 2344#64 8 56 64, split_off sp0 2344#64 2376#64 32 24 56]
  dsimp only [sp0]; simp only [BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]; obtain ⟨hsp_dec_bnd, hsp_dec_al⟩ := sp_sub_add_bnd_al8 (frame := 0x9c0) (off := 0x48) (sz := 0x190) hsp hsp_bound (by decide) (by decide) (by decide) (by decide)
  obtain ⟨hsp_1d8_bnd, hsp_1d8_al⟩ := sp_sub_add_bnd_al8 (frame := 0x9c0) (off := 0x1d8) (sz := 24) hsp hsp_bound (by decide) (by decide) (by decide) (by decide); obtain ⟨hsp_base_bnd, _⟩ := sp_sub_add_bnd_al8 (frame := 0x9c0) (off := 0) (sz := 0x960) hsp hsp_bound (by decide) (by decide) (by decide) (by decide); simp only [BitVec.add_zero] at hsp_base_bnd
  have hsp16 : (rb.sp - 0x9c0#64).toNat % 16 = 0 := by have := BitVec.toNat_sub_of_le (x := rb.sp) (y := 0x9c0#64) (by rw [BitVec.le_def]; exact hsp_bound); simp only [BitVec.toNat_ofNat, Nat.reducePow, Nat.reduceMod] at this; omega
  sym_steps 12; try simp only [movw_400]
  have hpure_mc0 := memcpy_pure dec0Bs ((rb.sp - 0x9c0#64) + 0x48#64) (rb.x1 + 0x68#64) 400#64 400 rfl hdec0_len hsp_dec_bnd hdec0_bnd; sym_call (deps.memcpy_ok .full dec0Bs); sep_rw [hdec0_rec ((rb.sp - 0x9c0#64) + 0x48#64) hsp_dec_bnd]; have hwf0 : PolyDecoderWf receivingCt2 := hd_wf0.1; sym_steps 2
  sym_call (deps.poly_add_chunk_ok ((rb.sp - 0x9c0#64) + 0x48#64) rb.x3 dqChunk receivingCt2 dec1 chunk physAvail slotsAvail)
  refine reaches_exists_pull (by sep_cancel; exact Entails.rfl) fun pa1 => ?_
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro sa1; rw [sepConj_assoc]; apply Reaches.pure_left; rintro ⟨hp_after1, hs_after1, hwf_dec1, hpts_eq⟩; have hd_wf1 : DecoderRecvWf dec1 := ⟨hwf_dec1, hpts_eq ▸ hd_wf0.2⟩; sym_steps 2
  have hcall_msg := deps.poly_decoded_msg_ok ((rb.sp - 0x9c0#64) + 0x48#64) ((rb.sp - 0x9c0#64) + 0x1d8#64) .full dec1 (some decoded) pa1 sa1; rw [hpts_eq] at hcall_msg; sym_call hcall_msg
  refine reaches_exists_pull (by sep_cancel; exact Entails.rfl) fun pa2 => ?_
  rw [sepExists_sepConj_left]; apply Reaches.exists_left; intro sa2; rw [sepConj_assoc]; apply Reaches.pure_left; rintro ⟨hp_after2, hs_after2⟩
  let mac := decoded.drop 128
  have hmac_len : mac.length = 32 := by dsimp [mac]; rw [List.length_drop, hdec160]
  have hct2_len : ct2Vec.toList.length = 128 := ct2Vec.2; have hdec_split : decoded = ct2Vec.toList ++ mac := by rw [hct2_eq]; exact (List.take_append_drop 128 decoded).symm
  dsimp only [LibsignalBinary.Proofs.Spqr.Defs.SpqrOptByteVecOwn]
  refine reaches_unpack_vec_pos ((rb.sp - 0x9c0#64) + 0x1d8#64) decoded (by rw [hdec160]; decide) fun decCap decPtr hdec_le_cap hdec_cap_lt hdecPtr_nz hdecPtr_bnd => ?_
  simp only [hdec160, BitVec.add_assoc, BitVec.reduceAdd, sepConj_assoc]; have hcap_ne := (cap_ne_niche_words hdec_cap_lt).1; sep_rw [polyDecoder_prepare_drop m.Block ((rb.sp - 0x9c0#64) + 0x48#64) dec1]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  refine reaches_pure_pull (φ := dec1.pts.length = 16) (by sep_cancel; exact Entails.rfl) fun _ => ?_
  have hdec_pts_split : ptsTo decPtr .full decoded = (ptsTo decPtr .full ct2Vec.toList ∗ ptsTo (decPtr + 128#64) .full mac) := by
    conv_lhs => rw [hdec_split]
    rw [ptsTo_append (addr := decPtr) (dq := .full) (bs1 := ct2Vec.toList) (by simp [hct2_len]; omega), hct2_len]
  rw [hdec_pts_split]; sym_steps 2; sym_branch hbr_none
  (on_goal 1 =>
    have h0 : BitVec.ofNat 64 decCap + 1#64 = 0#64 := by simpa using hbr_none
    exact absurd (by dsimp only [LibsignalBinary.Proofs.Spqr.Defs.vecNoneNicheWord]; have := congrArg (· - 1#64) h0; simpa [BitVec.add_sub_cancel] using this) hcap_ne)
  sym_steps; have hu_1d8 := u64_triple_uninit ((rb.sp - 0x9c0#64) + 0x1d8#64) (BitVec.ofNat 64 decCap) decPtr 160#64; simp only [BitVec.add_assoc, BitVec.reduceAdd] at hu_1d8; sep_rw [hu_1d8]
  sym_call deps.shim_ok; sym_steps 3; simp only [movw_1]; have hp_mac32 := le_maxUpTo mallocPhysCost (Nat.le_refl 32); have hs_mac32 := le_maxUpTo mallocSlotsCost (Nat.le_refl 32); sym_call (deps.alloc_ok pa2 sa2); rw [← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc]
  refine reaches_intro_regs fun rb_mac hrb_mac => reaches_pure_pull (φ := rb_mac.x0 ≠ 0#64 ∧ rb_mac.x0.toNat % 16 = 0 ∧ rb_mac.x0.toNat + 32 ≤ Arm64.USER_VA_LIMIT ∧ rb_mac.x0.toNat + 32 ≤ 2 ^ 64) (by sep_cancel <;> first | exact Entails.rfl | simp_all) fun ⟨hmacPtr_nz, _, _, hmacPtr_bnd⟩ => ?_
  rw [hrb_mac]; sym_branch hbr_mac_oom; (on_goal 1 => have hnz' := hmacPtr_nz; rw [hrb_mac] at hnz'; exact absurd (beq_iff_eq.mp hbr_mac_oom) hnz'); sym_steps 3; have hdec128_bnd : (decPtr + 128#64).toNat + mac.length ≤ 2 ^ 64 := add_ofNat_bound (ptr := decPtr) (n1 := 128) (n2 := mac.length) (by omega)
  have hpure_mc_mac := memcpy_pure mac rb_mac.x0 (decPtr + 128#64) 32#64 32 rfl hmac_len hmacPtr_bnd (by rw [← hmac_len]; exact hdec128_bnd); rw [hrb_mac] at hpure_mc_mac; dsimp only at hpure_mc_mac; sym_call (deps.memcpy_ok .full mac)
  have hu_dec_mac : (ptsTo (decPtr + 128#64) .full mac ∗ ptsToUninit (decPtr + 160#64) (decCap - 160)) ⊢ |==> ptsToUninit (decPtr + 128#64) (decCap - 128) := by
    have ha : decPtr + 160#64 = (decPtr + 128#64) + 32#64 := by rw [BitVec.add_assoc]; rfl
    rw [ha]; sep_rw [ptsTo_uninit_of_full (decPtr + 128#64) mac]; rw [hmac_len]; have hm := (ptsToUninit_add (addr := decPtr + 128#64) (m := 32) (n := decCap - 160) (by omega)).symm; sep_rw [Entails.of_eq hm]; rw [show 32 + (decCap - 160) = decCap - 128 by omega]; exact bupd_intro _
  sep_rw [hu_dec_mac]; sym_call deps.shim_ok; sym_steps 2; simp only [movw_128, movw_1]; sym_call (deps.alloc_ok (pa2 - mallocPhysCost 32) (sa2 - mallocSlotsCost 32)); rw [← sepConj_assoc, ← sepConj_assoc, ← sepConj_assoc]
  refine reaches_intro_regs fun rb_ct2 hrb_ct2 => reaches_pure_pull (φ := rb_ct2.x0 ≠ 0#64 ∧ rb_ct2.x0.toNat % 16 = 0 ∧ rb_ct2.x0.toNat + 128 ≤ Arm64.USER_VA_LIMIT ∧ rb_ct2.x0.toNat + 128 ≤ 2 ^ 64) (by sep_cancel <;> first | exact Entails.rfl | simp_all) fun ⟨hct2_nz, _, _, hct2_bnd⟩ => ?_
  rw [hrb_ct2]; sym_branch hbr_ct2_oom; (on_goal 1 => have hnz' := hct2_nz; rw [hrb_ct2] at hnz'; exact absurd (beq_iff_eq.mp hbr_ct2_oom) hnz')
  have hu_sp0 : ptsTo (rb.sp - 0x9c0#64) .full (leBytes64 0#64) ⊢ |==> ptsToUninit (rb.sp - 0x9c0#64) 8 := by simpa [AtomSep.Pure.leBytes64_length] using ptsTo_uninit_of_full (rb.sp - 0x9c0#64) (leBytes64 0#64)
  sep_rw [hu_sp0]; refine reaches_pull_regs (by sep_cancel; exact Entails.rfl) fun rb1 hrb1 => ?_
  have hsp1 : rb.sp - 0x9c0#64 = rb1.sp := by rw [hrb1]
  have hx0_1 : rb1.x0 = rb_ct2.x0 := by rw [hrb1, hrb_ct2]
  have hx21_1 : rb1.x21 = decPtr := by rw [hrb1]
  have hx24_1 : rb1.x24 = rb.x1 := by rw [hrb1]
  rw [hsp1] at hsp16 hsp_base_bnd; let pa_m := pa2 - mallocPhysCost 32 - mallocPhysCost 128; let sa_m := sa2 - mallocSlotsCost 32 - mallocSlotsCost 128
  refine Reaches.mono_pre ?_ (ek_ct2_panic_from_128 (frame1 := ?_) hpl hpl_spqr hctx hro deps hp rb1 rb_mac.x0 decCap pa_m sa_m stRem authSelf dkVec ct1Vec ct2Vec mac hsp16 hsp_base_bnd hsb_pan hst_16 hst_mid
    (by rw [hrb1]; rfl) (by rw [hrb1]) (by rw [hrb1]) (by rw [← hsp1, hrb1]; dsimp only; simp [BitVec.sub_eq_add_neg, BitVec.add_assoc])
    (by rw [hx24_1]; exact hself_bnd) (by rw [hx0_1]; exact hct2_bnd) (by rw [hx21_1]; exact hdecPtr_bnd) hmacPtr_bnd
    hscka_bnd hsalt_bnd hctl_bnd hrk_len hmac_len (by omega) (by dsimp [pa_m]; omega) (by dsimp [sa_m]; omega) (by rw [hct2_eq]; exact hcmp_false))
  rw [← hsp1, hx0_1, hx21_1, hx24_1, hrb_mac, hrb_ct2]; unfold ptsToU64; sep_cancel; exact Entails.rfl

/-! ## 3. `statesRecvCt1AckBytePanicSpec` & `states_recv_panic_ct1AckByte_loc_ok` -/

/-- Stack requirement of `States::recv` on its reachable panic path (`0x10a0` frame + `EkSentCt1`). -/
@[expose] def statesRecvPanicStackNeed {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl} (deps : SpqrRecvDeps F K onExit pl ctx m) : Nat := 0x10a0 + ekSentCt1PanicStackNeed deps

/-- AAPCS64 panic contract for `statesRecvAtom` (`States::recv` on `MessageOwnCt1AckByte`). -/
@[expose] def statesRecvCt1AckBytePanicSpec (F : ShaCompress) (K : MlKem) (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp) (outPtr selfPtr msgPtr : BitVec 64) (dqMsg : Dfrac) (st : States spqrPolyApi (spqrAuthApi F)) (msg : Message spqrPolyApi)
    (abortPre : SepProp) (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧ rb.x2 = msgPtr ∧ outPtr ≠ 0#64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 0x3c0 ≤ 2 ^ 64 ∧ selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x3a0 ≤ 2 ^ 64 ∧ msgPtr ≠ 0#64 ∧ msgPtr.toNat % 8 = 0 ∧ msgPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
      BOk st ∧ (st.recv K msg).isPanic = true ∧ physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail⌝ ∗
    ptsToUninit outPtr 0x3c0 ∗ StatesOwn block selfPtr .full st ∗
    MessageOwnCt1AckByte msgPtr dqMsg msg ∗ heap physAvail slotsAvail ∗ abortPre
  post := fun _ _ => ⌜False⌝

#derive_abi_frames statesRecvCt1AckBytePanicSpec

set_option maxHeartbeats 600000 in
/-- Location-aware `AbiCallOk` panic contract for `statesRecvAtom` under `BOk st`. -/
theorem states_recv_panic_ct1AckByte_loc_ok {F : ShaCompress} {K : MlKem} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl} (deps : SpqrRecvDeps F K onExit pl ctx m) (outPtr selfPtr msgPtr : BitVec 64) (dqMsg : Dfrac)
    (st : States spqrPolyApi (spqrAuthApi F)) (msg : Message spqrPolyApi)
    (abortPre : SepProp) (physAvail slotsAvail physNeed slotsNeed stackNeed : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl) (hpl : SpqrRecvPlacement pl)
    (hpl_spqr : CliSpqrPanicPlacement pl) (hro : ctx ⊢ CliSpqrPanicRoCtx pl)
    (hlog : ctx ⊢ SpqrMaxLogOffCtx pl) (hp : CliPanicLocContracts onExit pl ctx m.Heap abortPre)
    (hpn_ek : ∀ s, st = .ekSentCt1Received s → ekSentCt1PhysNeed deps s ≤ physNeed)
    (hsln_ek : ∀ s, st = .ekSentCt1Received s → ekSentCt1SlotsNeed deps s ≤ slotsNeed)
    (hstack : statesRecvPanicStackNeed deps ≤ stackNeed) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx (statesRecvCt1AckBytePanicSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg st msg abortPre physAvail slotsAvail physNeed slotsNeed stackNeed) := by
  refine AbiCallOk.conseq (spec := statesRecvCt1AckBytePanicSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg st msg abortPre physAvail slotsAvail physNeed slotsNeed (statesRecvPanicStackNeed deps)) hstack (fun _ => Entails.rfl) (fun _ _ => Entails.rfl) ?_
  have hcode : ctx ⊢ CodeAtomLoaded statesRecvAtom pl := Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel); have hjt : ctx ⊢ RODataAtomLoaded statesRecvJtAtom pl := Entails.trans hctx (by unfold SpqrRecvCodeCtx; sep_cancel)
  have hven_afc := hpl.ven_states_recv 0xafc (by decide); have hven_b10 := hpl.ven_states_recv 0xb10 (by decide); apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [statesRecvCt1AckBytePanicSpec]
  refine reaches_pure_in
    (rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧ rb.x2 = msgPtr ∧ outPtr ≠ 0#64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 0x3c0 ≤ 2 ^ 64 ∧ selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x3a0 ≤ 2 ^ 64 ∧ msgPtr ≠ 0#64 ∧ msgPtr.toNat % 8 = 0 ∧ msgPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
      BOk st ∧ (st.recv K msg).isPanic = true ∧ physNeed ≤ physAvail ∧ slotsNeed ≤ slotsAvail)
    fun ⟨hx0, hx1, hx2, _, _, _, _, hself_al, hself_bnd, _, _, _, hbok, hpan, hpn, hsln⟩ => ?_
  subst hx0 hx1 hx2; obtain ⟨s, chunk, _, _, _, _, _, hst_eq, _, hmsg_eq, _⟩ := states_recv_panic_cases_of_bok hbok hpan; have hp_ek : ekSentCt1PhysNeed deps s ≤ physAvail := Nat.le_trans (hpn_ek s hst_eq) hpn; have hs_ek : ekSentCt1SlotsNeed deps s ≤ slotsAvail := Nat.le_trans (hsln_ek s hst_eq) hsln
  subst hst_eq hmsg_eq; dsimp only [MessageOwnCt1AckByte, StatesOwn]; have hctx_log : ctx ⊢ ctx ∗ ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) .discarded 0#64 := by
    conv_lhs => rw [pers_dup ctx]
    exact sepConj_mono_right _ (Entails.trans hlog (by unfold SpqrMaxLogOffCtx; exact Entails.rfl))
  refine Reaches.mono_pre (sepConj_mono_left _ hctx_log) ?_
  refine reaches_open_exists (fun selfTail => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_pure_in (rb.x1.toNat + 0x3a0 ≤ 2 ^ 64 ∧ selfTail.length = 416) fun ⟨_, _⟩ => ?_
  refine reaches_reloc_ekSentCt1_words m.Block (rb.x1 + 8#64) s (add_ofNat_bound (by omega)) fun c Hself hc_ep _ _ hself_rec => ?_
  have hc_eta : ({ c with b1 := { c.b1 with w4 := s.uc.epoch } } : Words63) = c := by
    cases c with | mk b0 b1 b2 b3 b4 b5 b6 w0 w1 w2 w3 w4 w5 w6 => cases b1; dsimp only at hc_ep ⊢; subst hc_ep; rfl
  refine Reaches.mono_pre (by sep_frame; try exact Entails.rfl) (prologue_dispatch_ok rb (statesRecvPanicStackNeed deps) 6#64 0x0118#64 hsp (Nat.le_add_right _ _) hself_bnd hself_al hcode hjt (by unfold ValidRecvTagEntry; simp) fun _ _ _ _ _ spill424 _ _ _ _ _ _ _ _ _ hsp424 _ _ _ _ hsp_bound => ?_)
  rcases bs_words53 hsp424 with ⟨sp53, rfl⟩; let spF := rb.sp - 0x10a0#64
  refine reaches_msg_epoch rb.x2 dqMsg { epoch := s.uc.epoch, payload := .ct2 chunk } fun Hmsg hmsg_restore => ?_
  refine reaches_subAtom_in statesRecvAtom ekSentEntrySubAtom 0x118 0 hcode rfl ekSentEntrySubAtom_ok fun _ _ _ => ?_
  unfold EpilogueStageOwn
  refine Reaches.mono_pre (by sep_rw [Entails.of_eq (ptsTo_words63_off rb.x1 8 136 264 392 c rfl rfl rfl)]; exact Entails.rfl) ?_
  dsimp only [spF, w63_s0, w63_s1, w63_s2, w63_s3, w8BytesB]; simp only [List.append_assoc]; sym_block 31
  refine Reaches.mono_pre (by sep_rw [hmsg_restore]; exact Entails.rfl) ?_; rw [hc_ep]
  have hle_refl : decide (s.uc.epoch ≤ s.uc.epoch) = true := decide_eq_true (BitVec.le_refl _); simp only [hle_refl, ↓reduceIte]; sym_block 1
  have hpc_ae4 : (shiftAtomPl pl statesRecvAtom.id ekSentEntrySubAtom.id 0x118).atomAddr ekSentEntrySubAtom.id + 0x9cc#64 = pl.atomAddr statesRecvAtom.id + 0xae4#64 := by rw [shiftAtomPl_atomAddr_self, BitVec.add_assoc]; rfl
  rw [hpc_ae4]
  refine reaches_msg_ct2 rb.x2 dqMsg { epoch := s.uc.epoch, payload := .ct2 chunk } (fun chunk' Hmsg_rest hp_ct2 _ => ?_) (fun _ _ _ hnot_ct2 _ => absurd rfl (hnot_ct2 chunk))
  have hchk_eq : chunk = chunk' := by dsimp only at hp_ct2; injection hp_ct2
  subst hchk_eq
  refine reaches_refold_words63 rb.x1 8 136 264 392 { c with b1 := { c.b1 with w4 := s.uc.epoch } } rfl rfl rfl (hk := ?_)
  rw [hc_eta]; have hspF16 : spF.toNat % 16 = 0 := spF_mod16 hsp hsp_bound
  refine reaches_split_uninit_focus (spF + 0x3a0#64) 504 376 ?_ (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_split_uninit_focus (spF + 0x710#64) 504 392 ?_ (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_split_uninit_focus ((spF + 0x710#64) + 504#64) 376 16 ?_ (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_split_uninit_focus (spF + 0xa90#64) 16 0x560 ?_ (hperm := by sep_frame; try exact Entails.rfl)
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  refine reaches_mat_uninit_focus (spF + 2688#64) 16 (fun _ _ => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_mat_uninit_focus (spF + 2704#64) 16 (fun _ _ => ?_) (hperm := by sep_frame; try exact Entails.rfl)
  refine reaches_subAtom_in statesRecvAtom ekSentAd0SubAtom 0xad0 0x14 hcode rfl ekSentAd0SubAtom_ok fun _ liftSym liftAtom => ?_
  have hv_afc : (shiftAtomPl pl statesRecvAtom.id ekSentAd0SubAtom.id 0xad0).veneerAt ekSentAd0SubAtom.id 0x2c = none := shiftAtomPl_veneer_none rfl hven_afc; have hv_b10 : (shiftAtomPl pl statesRecvAtom.id ekSentAd0SubAtom.id 0xad0).veneerAt ekSentAd0SubAtom.id 0x40 = none := shiftAtomPl_veneer_none rfl hven_b10
  have h3a0_al := sp_sub_add_bnd_al8 hsp hsp_bound (off := 0x3a0) (sz := 504) (by decide) (by decide) (by decide) (by decide); have h710_al := sp_sub_add_bnd_al8 hsp hsp_bound (off := 0x710) (sz := 504) (by decide) (by decide) (by decide) (by decide); have hchunk_bnd : (rb.x2 + 10#64).toNat + 34 ≤ 2 ^ 64 := add_ofNat_bound (by omega)
  obtain ⟨hmp1, hmp2, hmp3⟩ := memcpy_pure c.toBytes ((rb.sp - 0x10a0#64) + 1808#64) (rb.x1 + 8#64) 504#64 504 (by decide) (by simp) h710_al.1 (add_ofNat_bound (by omega)); dsimp only [spF, statesRecvPanicStackNeed]; unfold FrameSavedOwn; sym_block 6; sym_call (liftSym (deps.memcpy_ok .full c.toBytes))
  refine Reaches.mono_pre (by sep_rw [hself_rec ((rb.sp - 0x10a0#64) + 1808#64) h710_al.1]; exact Entails.rfl) ?_
  sym_block 4; sym_call (liftAtom (ek_sent_ct1_recv_ct2_panic_loc_ok hpl hpl_spqr hctx hro deps hp ((rb.sp - 0x10a0#64) + 928#64) ((rb.sp - 0x10a0#64) + 1808#64) (rb.x2 + 10#64) dqMsg s s.uc.epoch chunk physAvail slotsAvail (ekSentCt1PanicStackNeed deps) (Nat.le_refl _)) (by decide))
  exact reaches_false_of_call

end LibsignalBinary.Proofs.Cli.LinkSpqrPanicsEkCt2
