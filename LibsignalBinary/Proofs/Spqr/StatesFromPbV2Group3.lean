/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.StatesFromPbV2Defs

/-!
# SPQR v1.6.0 `States::from_pb` V2 Group 3 Arms (`Arm 4`, `Arm 6`)

Proves Arm 4 (`EkSentCt1Received`, `B8`, 45 blocks) and Arm 6 (`HeaderReceived`, `B63`, 58 blocks)
on `spqrStatesFromPbIR` using `VDec.V2`, `AtomSep.IPM`, and shared `StatesFromPbV2Defs` combinators.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group3

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Entails MachineRegs SimdRegs
  emp ptsTo ptsToU64 ptsToUninit
  sepConj_assoc sepConj_emp sepConj_mono_right
  ptsTo_append
)
open AtomSep.Pure (readSlice readSlice_length writeSlice)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (CallSpec AbiVal)
open VDec.IR (Val AllocaBaseBoundsOk)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Error PolyDecoder PolynomialDecoder ProtoAuthenticator Authenticator
  V1State States StatesResult spqrPolyApi spqrAuthApi
  decoderFromPbStateDecode pbToProtoPolyDecoder HEADER_SIZE ENCAPSULATION_KEY_SIZE
  CIPHERTEXT2_SIZE AUTHENTICATOR_MACSIZE
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk (EkSentCt1Received)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn ProtoAuthenticatorOwn AuthenticatorOwn SpqrErrorOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  OptProtoAuthenticatorOwn
  UnchunkedEkSentCt1ReceivedPBOwn OptUnchunkedEkSentCt1ReceivedPBOwn ChunkedEkSentCt1ReceivedPBOwn
  UnchunkedHeaderReceivedPBOwn OptUnchunkedHeaderReceivedPBOwn ChunkedHeaderReceivedPBOwn
  polyDecoderFromPb_isOk
)
open GeneratedLean.VDec.SpqrStatesFromPbDecomp (
  spqrStatesFromPbIR spqrStatesFromPb_ir_10 spqrStatesFromPb_ir_104 spqrStatesFromPb_ir_105
  spqrStatesFromPb_ir_106 spqrStatesFromPb_ir_107 spqrStatesFromPb_ir_108 spqrStatesFromPb_ir_109
  spqrStatesFromPb_ir_11 spqrStatesFromPb_ir_12 spqrStatesFromPb_ir_13 spqrStatesFromPb_ir_130
  spqrStatesFromPb_ir_131 spqrStatesFromPb_ir_132 spqrStatesFromPb_ir_133 spqrStatesFromPb_ir_134
  spqrStatesFromPb_ir_135 spqrStatesFromPb_ir_14 spqrStatesFromPb_ir_15 spqrStatesFromPb_ir_16
  spqrStatesFromPb_ir_164 spqrStatesFromPb_ir_17 spqrStatesFromPb_ir_172 spqrStatesFromPb_ir_173
  spqrStatesFromPb_ir_174 spqrStatesFromPb_ir_175 spqrStatesFromPb_ir_179 spqrStatesFromPb_ir_18
  spqrStatesFromPb_ir_180 spqrStatesFromPb_ir_181 spqrStatesFromPb_ir_19 spqrStatesFromPb_ir_199
  spqrStatesFromPb_ir_20 spqrStatesFromPb_ir_207 spqrStatesFromPb_ir_208 spqrStatesFromPb_ir_209
  spqrStatesFromPb_ir_210 spqrStatesFromPb_ir_211 spqrStatesFromPb_ir_212 spqrStatesFromPb_ir_213
  spqrStatesFromPb_ir_303 spqrStatesFromPb_ir_304 spqrStatesFromPb_ir_305 spqrStatesFromPb_ir_306
  spqrStatesFromPb_ir_307 spqrStatesFromPb_ir_308 spqrStatesFromPb_ir_309 spqrStatesFromPb_ir_310
  spqrStatesFromPb_ir_311 spqrStatesFromPb_ir_354 spqrStatesFromPb_ir_355 spqrStatesFromPb_ir_356
  spqrStatesFromPb_ir_357 spqrStatesFromPb_ir_358 spqrStatesFromPb_ir_359 spqrStatesFromPb_ir_360
  spqrStatesFromPb_ir_361 spqrStatesFromPb_ir_375 spqrStatesFromPb_ir_384 spqrStatesFromPb_ir_385
  spqrStatesFromPb_ir_386 spqrStatesFromPb_ir_387 spqrStatesFromPb_ir_419 spqrStatesFromPb_ir_420
  spqrStatesFromPb_ir_421 spqrStatesFromPb_ir_422 spqrStatesFromPb_ir_423 spqrStatesFromPb_ir_424
  spqrStatesFromPb_ir_425 spqrStatesFromPb_ir_426 spqrStatesFromPb_ir_427 spqrStatesFromPb_ir_428
  spqrStatesFromPb_ir_433 spqrStatesFromPb_ir_434 spqrStatesFromPb_ir_435 spqrStatesFromPb_ir_436
  spqrStatesFromPb_ir_440 spqrStatesFromPb_ir_441 spqrStatesFromPb_ir_442 spqrStatesFromPb_ir_445
  spqrStatesFromPb_ir_446 spqrStatesFromPb_ir_447 spqrStatesFromPb_ir_448 spqrStatesFromPb_ir_449
  spqrStatesFromPb_ir_450 spqrStatesFromPb_ir_455 spqrStatesFromPb_ir_456 spqrStatesFromPb_ir_457
  spqrStatesFromPb_ir_63 spqrStatesFromPb_ir_64 spqrStatesFromPb_ir_65 spqrStatesFromPb_ir_66
  spqrStatesFromPb_ir_67 spqrStatesFromPb_ir_68 spqrStatesFromPb_ir_69 spqrStatesFromPb_ir_70
  spqrStatesFromPb_ir_71 spqrStatesFromPb_ir_72 spqrStatesFromPb_ir_8 spqrStatesFromPb_ir_9
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  ChunkedEkSentCt1ReceivedOwn EkSentCt1ReceivedResultOwn PolyDecoderFromPbOutOwn StatesOwn
  StatesResultOwn UnchunkedEkSentCt1ReceivedOwn UnchunkedHeaderReceivedOwn
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (PolyDecCoreHeap)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (
  SpqrStatesFromPbDeps SpqrStatesFromPbPlacement ekSentCt1RecvFromPbAtom
  OptAuthMaxOk V1StateAuthMaxOk req_le_max_of_phys_avail
  optAllocPhysCost optAllocSlotsCost inlineAuthPhysCost inlineAuthSlotsCost
  add_ofNat_bound leBytes64_length ptsTo_leBytes64_pair pack_byteVec_hdr
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (
  SpqrErrWitness optCallAuthPhys optCallAuthSlots optDecPhys optDecSlots optInlineAuthPhys
  optInlineAuthSlots pack_spqrErr_3u64 statesFromPbPhysNeed statesFromPbSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (
  ClonedVecBuf clonedVecBuf_empty clonedVecBuf_nonempty pack_cloned_byteVec reclaim_clonedVecBuf
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (
  leBytes64_word64_readSlice8 leBytes128_word128_readSlice16 readSlice_adj_append
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbPack (
  pack_tail_200 pack_tail_1e8 sretBytes090_190 sretBytes090_190_len merge_sret_090_190
  sretBytes060_190 sretBytes060_190_len merge_sret_060_190 pack_polyDecoder_u64Done
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUnchunked (
  ekSentCt1RecvFromPbPhysNeed ekSentCt1RecvFromPbSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.AutoStatesFromEngine (IteBuf VecProps merge_pts_off)
open LibsignalBinary.Proofs.Spqr.AutoStatesFromDecEngine (
  OptDecHeap unpack_optPolyDecPB repack_optPolyDec_some
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbV2Defs (
  EkSentUcParts IteNestedBuf OptAuthFlatSpec P0 Q0 SWP StatesV2Ctx U0 V2OkStageGaps V2OkStageOwn
  V2SretWritten W0 addPState_eq_false_of_lt63 bfi_lsr8_reassemble_v2 bfi_zero_trunc8_v2
  ekSentCt1RecvFromPbV2Spec ekSentCt1RecvFromPbV2_fnSpecAt fmov_roundtrip_trunc64 iteBuf_close_ne
  iteBuf_open_ne iteBuf_to_uninit ite_emp_eq_zero ite_emp_ne_zero leBytes128_simdIns64_hi
  leBytes32_length leBytes64_word64_exact mkOk429Regs ofNat64_beq_zero_false ofNat64_beq_zero_true
  ofNat64_bne_zero_true pack_err_3u64_md_p pack_err_3u64_sd_p polyDecFromPbV2Spec
  polyDecFromPbV2_fnSpecAt ptsToUninit_eq_list readSlice_append_left readSlice_append_right
  reassemble_u64_1_4_2_1_v2 subPState32_eq_false subPState64_ne_true_of_ne unpack_ekSentUcOwn_v2
  unpack_optDecHeap_some unpack_polyDecFromPb_ok unpack_spqrErr_3u64_v2 v2_copy23_take23
  v2_dec400_readSlice_done v2_dec400_readSlice_mid v2_dec400_readSlice_pts v2_flatten_byteVec24
  v2_flatten_optAuth48 v2_leBytes32_getD0_readSlice1 v2_pack_optDecHeap_some v2_polyDec_merge_400
  v2_split_400_to_s770 v2_stage_merge_s250_L v2_stage_merge_s360 v2_x28_take7_of_readSlice
  word64_readSlice_0_leBytes64 word64_readSlice_append_left word64_readSlice_append_right
  word64_readSlice_leBytes64_exact wp_err_443 wp_ok_429 ws_s360_hi_take15 zext64_zext32_8
)

/-! ## 0. Shared Group 3 Helpers -/

private theorem arm46_split_248 (a0 : BitVec 64) :
    ptsToUninit (a0 + 248#64) 1648 =
      (ptsToUninit (a0 + 248#64) 328 ∗ ptsToUninit (a0 + 576#64) 8 ∗ ptsToUninit (a0 + 584#64) 32 ∗
       ptsToUninit (a0 + 616#64) 16 ∗ ptsToUninit (a0 + 632#64) 16 ∗ ptsToUninit (a0 + 648#64) 16 ∗
       ptsToUninit (a0 + 664#64) 16 ∗ ptsToUninit (a0 + 680#64) 16 ∗ ptsToUninit (a0 + 696#64) 16 ∗
       ptsToUninit (a0 + 712#64) 16 ∗ ptsToUninit (a0 + 728#64) 16 ∗ ptsToUninit (a0 + 744#64) 16 ∗
       ptsToUninit (a0 + 760#64) 16 ∗ ptsToUninit (a0 + 776#64) 16 ∗ ptsToUninit (a0 + 792#64) 16 ∗
       ptsToUninit (a0 + 808#64) 16 ∗ ptsToUninit (a0 + 824#64) 16 ∗ ptsToUninit (a0 + 840#64) 8 ∗
       ptsToUninit (a0 + 848#64) 8 ∗ ptsToUninit (a0 + 856#64) 24 ∗ ptsToUninit (a0 + 880#64) 8 ∗
       ptsToUninit (a0 + 888#64) 16 ∗ ptsToUninit (a0 + 904#64) 992) := by
  have h := ptsToUninit_eq_list a0 248
    [328, 8, 32, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 8, 8, 24, 8, 16, 992]
    (by decide)
  v2_unfold_list h; exact h

private theorem arm46_merge_4u64 (base : BitVec 64) (dPtr dLen d8 d16 : BitVec 64)
    (src32 : List (BitVec 8))
    (hsrc32 : leBytes64 dPtr ++ leBytes64 dLen ++ leBytes64 d8 ++ leBytes64 d16 = src32) :
    (((ptsTo base .full (leBytes64 dPtr) ∗ ptsTo (base + 8#64) .full (leBytes64 dLen)) ∗
      ptsTo (base + 16#64) .full (leBytes64 d8)) ∗ ptsTo (base + 24#64) .full (leBytes64 d16)) ⊢
      ptsTo base .full src32 := by
  have hm : (ptsTo base .full (leBytes64 dPtr) ∗
      (ptsTo (base + 8#64) .full (leBytes64 dLen) ∗
       (ptsTo (base + 16#64) .full (leBytes64 d8) ∗
        ptsTo (base + 24#64) .full (leBytes64 d16)))) = ptsTo base .full src32 := by
    rw [merge_pts_off (base := base) (o1 := 16) (o2 := 24) (n1 := 8) (n2 := 8) _ _
          (leBytes64_length _) (leBytes64_length _),
        merge_pts_off (base := base) (o1 := 8) (o2 := 16) (n1 := 8) (n2 := 16) _ _
          (leBytes64_length _) (by simp)]
    have h0 := ptsTo_append (dq := .full) (addr := base) (bs1 := leBytes64 dPtr)
      (bs2 := leBytes64 dLen ++ (leBytes64 d8 ++ leBytes64 d16)) (by simp)
    rw [leBytes64_length] at h0; rw [← h0]; simp only [← List.append_assoc, hsrc32]
  iStart as [[[a b] c] d]; rw [← hm]; iFrame!

private theorem arm46_src32_eq (dSrc32 : List (BitVec 8)) (hd32 : dSrc32.length = 32) :
    leBytes64 (word64OfBytesLE (readSlice dSrc32 0 8) 0) ++
    leBytes64 (word64OfBytesLE (readSlice dSrc32 8 8) 0) ++
    leBytes64 (word64OfBytesLE (readSlice dSrc32 16 8) 0) ++
    leBytes64 (word64OfBytesLE (readSlice dSrc32 24 8) 0) = dSrc32 := by
  rw [leBytes64_word64_readSlice8 dSrc32 0 (by omega),
    leBytes64_word64_readSlice8 dSrc32 8 (by omega),
    leBytes64_word64_readSlice8 dSrc32 16 (by omega),
    leBytes64_word64_readSlice8 dSrc32 24 (by omega),
    readSlice_adj_append dSrc32 0 8 8 (by omega),
    readSlice_adj_append dSrc32 0 16 8 (by omega),
    readSlice_adj_append dSrc32 0 24 8 (by omega)]
  unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq hd32)]

private theorem arm46_repack_vec24 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dst : BitVec 64) (bs u24 : List (BitVec 8))
    (c : Nat) (b : BitVec 64) (h24 : dst.toNat + 24 ≤ 2 ^ 64) (vp : VecProps b bs c)
    (hu : u24 = leBytes64 (BitVec.ofNat 64 c) ++ leBytes64 b ++
      leBytes64 (BitVec.ofNat 64 bs.length)) :
    (ptsTo dst .full u24 ∗ IteBuf m b bs c) ⊢ SpqrByteVecOwn m.Block dst .full bs := by
  rw [hu]
  have hsp : ptsTo dst .full (leBytes64 (BitVec.ofNat 64 c) ++ leBytes64 b ++
      leBytes64 (BitVec.ofNat 64 bs.length)) =
      (ptsToU64 dst .full (BitVec.ofNat 64 c) ∗ ptsToU64 (dst + 8#64) .full b ∗
       ptsToU64 (dst + 16#64) .full (BitVec.ofNat 64 bs.length)) := by
    rw [ptsTo_append (by simp), ptsTo_append (by simp), List.length_append,
      leBytes64_length, leBytes64_length, sepConj_assoc]; rfl
  rw [hsp]; iStart as [[h1 [h2 h3]] hb]
  iApply (pack_byteVec_hdr m dst bs c b h24 vp.hle vp.hc63 vp.hne vp.hbnd); iFrame!

private theorem arm46_repack_optAuth48 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (dst : BitVec 64) (oa : Option ProtoAuthenticator)
    (a48 : List (BitVec 8)) (H : SepProp) (h48 : a48.length = 48) (hbnd : dst.toNat + 48 ≤ 2 ^ 64)
    (hspec : OptAuthFlatSpec m oa a48 H) :
    (ptsTo dst .full a48 ∗ H) ⊢ OptProtoAuthenticatorOwn m.Block dst .full oa := by
  cases oa with
  | none =>
    rcases hspec with ⟨hw0, rfl⟩
    have hsp : a48 = leBytes64 vecNoneNicheWord ++ a48.drop 8 := by
      rw [← hw0, leBytes64_word64_readSlice8 a48 0 (by omega)]
      exact (List.take_append_drop 8 a48).symm
    dsimp only [OptProtoAuthenticatorOwn, ptsToU64]
    conv_lhs => rw [hsp, ptsTo_append (by simp [h48]), leBytes64_length]
    iStart as [[h0 ht] _]; iExists (a48.drop 8)
    iSplitL []; · iPureIntro; exact ⟨hbnd, by simp [h48]⟩
    iFrame!
  | some a =>
    rcases hspec with ⟨cRk, cMk, bRk, bMk, vrk, vmk, hrc, hrb, hrl, hmc, hmb, hml, rfl⟩
    have hsplit_w (o : Nat) (ho : o + 8 ≤ 48) :
        readSlice a48 o 8 = leBytes64 (word64OfBytesLE (readSlice a48 o 8) 0) :=
      (leBytes64_word64_readSlice8 a48 o (by omega)).symm
    have hsp48 : a48 =
        (leBytes64 (BitVec.ofNat 64 cRk) ++ leBytes64 bRk ++
          leBytes64 (BitVec.ofNat 64 a.rootKey.length)) ++
        (leBytes64 (BitVec.ofNat 64 cMk) ++ leBytes64 bMk ++
          leBytes64 (BitVec.ofNat 64 a.macKey.length)) := by
      rw [← hrc, ← hrb, ← hrl, ← hmc, ← hmb, ← hml,
        ← hsplit_w 0 (by decide), ← hsplit_w 8 (by decide), ← hsplit_w 16 (by decide),
        ← hsplit_w 24 (by decide), ← hsplit_w 32 (by decide), ← hsplit_w 40 (by decide)]
      simp only [← List.append_assoc]
      rw [readSlice_adj_append a48 0 8 8 (by omega), readSlice_adj_append a48 0 16 8 (by omega),
        readSlice_adj_append a48 0 24 8 (by omega), readSlice_adj_append a48 0 32 8 (by omega),
        readSlice_adj_append a48 0 40 8 (by omega)]
      unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq h48)]
    dsimp only [OptProtoAuthenticatorOwn, ProtoAuthenticatorOwn]
    conv_lhs =>
      rw [hsp48, ptsTo_append (by simp),
        show (leBytes64 (BitVec.ofNat 64 cRk) ++ leBytes64 bRk ++
          leBytes64 (BitVec.ofNat 64 a.rootKey.length)).length = 24 by simp]
    iStart as [[hrkP hmkP] [hrkB hmkB]]
    iDestruct (arm46_repack_vec24 m dst a.rootKey _ cRk bRk (by omega) vrk rfl)
      with [hrkP hrkB] as hRkO
    iDestruct (arm46_repack_vec24 m (dst + 24#64) a.macKey _ cMk bMk
      (add_ofNat_bound hbnd (by decide)) vmk rfl) with [hmkP hmkB] as hMkO
    iSplitL []; · iPureIntro; exact hbnd
    iFrame!

private theorem arm4_merge_uc104 (base : BitVec 64) (uc104 : List (BitVec 8))
    (h104 : uc104.length = 104) :
    ((((((((ptsTo base .full (leBytes64 (word64OfBytesLE (readSlice uc104 0 8) 0)) ∗
      ptsTo (base + 8#64) .full (leBytes64 (word64OfBytesLE (readSlice uc104 8 8) 0))) ∗
      ptsTo (base + 16#64) .full (leBytes128 (word128OfBytesLE (readSlice uc104 16 16) 0))) ∗
      ptsTo (base + 32#64) .full (leBytes64 (word64OfBytesLE (readSlice uc104 32 8) 0))) ∗
      ptsTo (base + 40#64) .full (leBytes128 (word128OfBytesLE (readSlice uc104 40 16) 0))) ∗
      ptsTo (base + 56#64) .full (leBytes64 (word64OfBytesLE (readSlice uc104 56 8) 0))) ∗
      ptsTo (base + 64#64) .full (leBytes128 (word128OfBytesLE (readSlice uc104 64 16) 0))) ∗
      ptsTo (base + 80#64) .full (leBytes64 (word64OfBytesLE (readSlice uc104 80 8) 0))) ∗
      ptsTo (base + 88#64) .full (leBytes128 (word128OfBytesLE (readSlice uc104 88 16) 0))) ⊢
      ptsTo base .full uc104 := by
  rw [leBytes64_word64_readSlice8 uc104 0 (by omega), leBytes64_word64_readSlice8 uc104 8 (by omega),
    leBytes128_word128_readSlice16 uc104 16 (by omega), leBytes64_word64_readSlice8 uc104 32 (by omega),
    leBytes128_word128_readSlice16 uc104 40 (by omega), leBytes64_word64_readSlice8 uc104 56 (by omega),
    leBytes128_word128_readSlice16 uc104 64 (by omega), leBytes64_word64_readSlice8 uc104 80 (by omega),
    leBytes128_word128_readSlice16 uc104 88 (by omega)]
  have ms (o n1 n2 : Nat) (hb : o + n1 + n2 ≤ 104 := by decide) :
      (ptsTo (base + BitVec.ofNat 64 o) .full (readSlice uc104 o n1) ∗
       ptsTo (base + BitVec.ofNat 64 (o + n1)) .full (readSlice uc104 (o + n1) n2)) =
      ptsTo (base + BitVec.ofNat 64 o) .full (readSlice uc104 o (n1 + n2)) := by
    rw [merge_pts_off _ _ (readSlice_length (by omega)) (readSlice_length (by omega)) rfl (by omega),
      readSlice_adj_append uc104 o n1 n2 (by omega)]
  simp only [sepConj_assoc]
  rw [show ptsTo base .full (readSlice uc104 0 8) = ptsTo (base + 0#64) .full (readSlice uc104 0 8) by simp,
    ms 80 8 16, ms 64 16 24, ms 56 8 40, ms 40 16 48, ms 32 8 64, ms 16 16 72, ms 8 8 88, ms 0 8 96,
    BitVec.add_zero, show readSlice uc104 0 104 = uc104 by unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq h104)]]
  exact Entails.rfl

private theorem arm46_stage_dec400 (a0 : BitVec 64) (bs400 u250 u360lo u360m u360hi : List (BitVec 8))
    (off250 : Nat) (hbs : bs400.length = 400) (hu250 : u250.length = 32)
    (hlo : u360lo.length = 24) (hm : u360m.length = 8) (hhi : u360hi.length = 16)
    (hlo_eq : off250 = 56 ∨ off250 = 80) :
    (ptsTo (a0 + 584#64) .full u250 ∗
      ptsTo (a0 + 616#64) .full (leBytes128 (word128OfBytesLE (readSlice bs400 off250 16) 0)) ∗
      ptsTo (a0 + 632#64) .full (leBytes128 (word128OfBytesLE (readSlice bs400 (off250 + 16) 16) 0)) ∗
      ptsTo (a0 + 648#64) .full (leBytes128 (word128OfBytesLE (readSlice bs400 (off250 + 32) 16) 0)) ∗
      ptsTo (a0 + 664#64) .full (leBytes128 (word128OfBytesLE (readSlice bs400 (off250 + 48) 16) 0)) ∗
      ptsTo (a0 + 680#64) .full (leBytes128 (word128OfBytesLE (readSlice bs400 (off250 + 64) 16) 0)) ∗
      ptsTo (a0 + 696#64) .full (leBytes128 (word128OfBytesLE (readSlice bs400 (off250 + 80) 16) 0)) ∗
      ptsTo (a0 + 712#64) .full (leBytes128 (word128OfBytesLE (readSlice bs400 (off250 + 96) 16) 0)) ∗
      ptsTo (a0 + 728#64) .full (leBytes128 (word128OfBytesLE (readSlice bs400 (off250 + 112) 16) 0)) ∗
      ptsTo (a0 + 744#64) .full (leBytes128 (word128OfBytesLE (readSlice bs400 (off250 + 128) 16) 0)) ∗
      ptsTo (a0 + 760#64) .full (leBytes128 (word128OfBytesLE (readSlice bs400 (off250 + 144) 16) 0)) ∗
      ptsTo (a0 + 776#64) .full (leBytes128 (word128OfBytesLE (readSlice bs400 (off250 + 160) 16) 0)) ∗
      ptsTo (a0 + 792#64) .full (leBytes128 (word128OfBytesLE (readSlice bs400 (off250 + 176) 16) 0)) ∗
      ptsTo (a0 + 808#64) .full (leBytes128 (word128OfBytesLE (readSlice bs400 (off250 + 192) 16) 0)) ∗
      ptsTo (a0 + 824#64) .full (leBytes128 (word128OfBytesLE (readSlice bs400 (off250 + 208) 16) 0)) ∗
      ptsTo (a0 + 840#64) .full (leBytes64 (word64OfBytesLE (readSlice bs400 (off250 + 224) 8) 0)) ∗
      ptsTo (a0 + 856#64) .full (writeSlice (writeSlice u360lo 0
        (leBytes128 (word128OfBytesLE (readSlice bs400 (off250 - 23) 16) 0))) 15
        (leBytes64 (word64OfBytesLE (readSlice bs400 (off250 - 8) 8) 0))) ∗
      ptsTo (a0 + 880#64) .full u360m ∗
      ptsTo (a0 + 888#64) .full (writeSlice (writeSlice u360hi 0
        (leBytes64 (word64OfBytesLE (readSlice bs400 (off250 - 47) 8) 0))) 7
        (leBytes64 (word64OfBytesLE (readSlice bs400 (off250 - 40) 8) 0)))) ⊢
      ∃ₛ s250 s360 : List (BitVec 8),
        ⌜s250.length = 264 ∧ s250.drop 32 = readSlice bs400 off250 232 ∧
          s360.length = 48 ∧ s360.take 23 = readSlice bs400 (off250 - 23) 23 ∧
          readSlice s360 32 15 = readSlice bs400 (off250 - 47) 15⌝ ∗
        ptsTo (a0 + 584#64) .full s250 ∗ ptsTo (a0 + 856#64) .full s360 := by
  have hbnd : off250 + 232 ≤ bs400.length ∧ 47 ≤ off250 := by rcases hlo_eq with rfl | rfl <;> omega
  have hloP := v2_copy23_take23 u360lo bs400 (off250 - 23) hlo (by omega)
  have h15_eq : off250 - 23 + 15 = off250 - 8 := by omega
  have h7_eq : off250 - 47 + 7 = off250 - 40 := by omega
  rw [h15_eq] at hloP
  have hhiP : (writeSlice (writeSlice u360hi 0 (leBytes64 (word64OfBytesLE (readSlice bs400 (off250 - 47) 8) 0)))
      7 (leBytes64 (word64OfBytesLE (readSlice bs400 (off250 - 40) 8) 0))).length = 16 ∧
      (writeSlice (writeSlice u360hi 0 (leBytes64 (word64OfBytesLE (readSlice bs400 (off250 - 47) 8) 0)))
      7 (leBytes64 (word64OfBytesLE (readSlice bs400 (off250 - 40) 8) 0))).take 15 =
        readSlice bs400 (off250 - 47) 15 := by
    rw [leBytes64_word64_readSlice8 bs400 (off250 - 47) (by omega),
      leBytes64_word64_readSlice8 bs400 (off250 - 40) (by omega), ← h7_eq]
    exact ws_s360_hi_take15 u360hi bs400 (off250 - 47) hhi (by omega)
  set b856 := writeSlice (writeSlice u360lo 0 (leBytes128 (word128OfBytesLE (readSlice bs400 (off250 - 23) 16) 0)))
    15 (leBytes64 (word64OfBytesLE (readSlice bs400 (off250 - 8) 8) 0))
  set b888 := writeSlice (writeSlice u360hi 0 (leBytes64 (word64OfBytesLE (readSlice bs400 (off250 - 47) 8) 0)))
    7 (leBytes64 (word64OfBytesLE (readSlice bs400 (off250 - 40) 8) 0))
  iStart as [h584 [h616 [h632 [h648 [h664 [h680 [h696 [h712 [h728 [h744 [h760 [h776 [h792 [h808
    [h824 [h840 [h856 [h880 h888]]]]]]]]]]]]]]]]]]
  iCombine h584 h616 h632 h648 h664 h680 h696 h712 h728 h744 h760 h776 h792 h808 h824 h840 as hs250_raw
  iDestruct (v2_stage_merge_s250_L a0 u250 bs400 off250 hu250 hbnd.1) with [hs250_raw] as hs250P
  iDestruct (v2_stage_merge_s360 a0 b856 u360m b888 hloP.1 hm hhiP.1) with [h856 h880 h888] as hs360P
  iExists (u250 ++ readSlice bs400 off250 232); iExists (b856 ++ u360m ++ b888)
  iSplitL []
  · iPureIntro
    refine ⟨by simp [hu250, readSlice_length hbnd.1],
      by rw [List.drop_append_of_le_length (by omega), List.drop_of_length_le (by omega), List.nil_append],
      by simp [hloP.1, hm, hhiP.1],
      by rw [List.append_assoc, List.take_append_of_le_length (by omega)]; exact hloP.2, ?_⟩
    unfold readSlice
    rw [List.drop_append_of_le_length (by simp [hloP.1, hm]),
      List.drop_of_length_le (by simp [hloP.1, hm]), List.nil_append]
    exact hhiP.2
  · iFrame!

/-! ## 1. Arm 4: `EkSentCt1Received` (`B8`, 45 blocks) -/

section Arm4

variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  (c : @StatesV2Ctx F onExit pl ctx m)

private abbrev Arm4ErrPack (sretPtr x22 x24 x26 : BitVec 64) (err : Error) (R_wit : SepProp) :
    Prop :=
  (ptsTo (sretPtr + 8#64) .full (leBytes64 x26) ∗
    ptsTo (sretPtr + 16#64) .full (leBytes64 x22) ∗
    ptsTo (sretPtr + 24#64) .full (leBytes64 x24) ∗ R_wit) ⊢
    SpqrErrorOwn (sretPtr + 8#64) .full err

omit [SepPersistent ctx] in
private theorem arm4_err_181 (x22 x24 x26 : BitVec 64) (err : Error) (R_wit : SepProp)
    (pa sa : Nat) (he : c.errOk err pa sa) (hpackErr : Arm4ErrPack c.sretPtr x22 x24 x26 err R_wit) :
    (ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 0xe0 ∗ m.Heap pa sa ∗
      ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗ R_wit) ⊢
      c.wp 181 [.i64 c.sretPtr, .i64 x22, .i64 x24, .i64 x26] := by
  v2_unfold; iStart as [hsretU hpb hheap ha0 ha1 hwit]
  v2_split_u hsretU, c.sretPtr, [8, 8, 16, 0x380] => [hs0 [hs8 [hs10 hsTail]]]
  v2_step_jmp spqrStatesFromPb_ir_181
  v2_step_jmp spqrStatesFromPb_ir_375
  iApply (wp_err_443 c.deps c.allocaBase c.pbPtr c.sretPtr c.pb err
    c.physAvail c.slotsAvail pa sa c.hsret he.1 he.2.1 he.2.2)
  iFrame!; iApply (hpackErr); iFrame!

omit [SepPersistent ctx] in
private theorem arm4_err_181_sd (x22 x24 x26 : BitVec 64) (pa sa : Nat)
    (he : c.errOk .stateDecode pa sa) (hx26 : x26.truncate 8 = 0#8) :
    (ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 0xe0 ∗ m.Heap pa sa ∗
      ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 181 [.i64 c.sretPtr, .i64 x22, .i64 x24, .i64 x26] := by
  iStart as [hsretU hpb hheap ha0 ha1]
  iApply (arm4_err_181 c x22 x24 x26 .stateDecode emp pa sa he
    (by iStart as [a [b [d _]]]; iApply (pack_err_3u64_sd_p c.sretPtr x26 x22 x24 c.hsret hx26); iFrame!))
  iFrame!

private theorem arm4_drop_pts_174 (d : PolynomialDecoder) (cap : Nat) (bufPtr x22 x24 x26 : BitVec 64)
    (err : Error) (R_wit : SepProp) (pa sa : Nat) (he : c.errOk err pa sa)
    (hle : d.pts.length ≤ cap) (hcap : cap < 2 ^ 59) (hne : bufPtr ≠ 0#64)
    (hpackErr : Arm4ErrPack c.sretPtr x22 x24 x26 err R_wit) :
    (c.base pa sa ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗
      IteNestedBuf m bufPtr d.pts cap ∗ R_wit) ⊢
      c.wp 174 [.i64 (BitVec.ofNat 64 d.pts.length), .i64 (BitVec.ofNat 64 cap), .i64 bufPtr,
        .i64 c.sretPtr, .i64 x22, .i64 x24, .i64 x26] := by
  v2_unfold; iStart as [[#hctx [hsretU [hpb hheap]]] ha0 ha1 hbuf hwit]
  iCombine hsretU hpb ha0 ha1 hwit as hK
  set K : SepProp := (((ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 0xe0) ∗
    ptsToUninit c.a0 2312) ∗ ptsToUninit c.a1 8) ∗ R_wit
  have h179 : (ctx ∗ K ∗ m.Heap pa sa ∗
      (if cap = 0 then emp else ptsToUninit bufPtr (24 * cap) ∗ m.Block bufPtr (24 * cap))) ⊢
      c.wp 179 [.i64 (BitVec.ofNat 64 cap), .i64 c.sretPtr, .i64 x22, .i64 x24,
        .i64 bufPtr, .i64 x26] := by
    iStart as [#hctx hK' hheap hbuf]
    dsimp only [K]; iDestruct hK' as [[[[hsretU hpb] ha0] ha1] hwit]
    v2_step_br spqrStatesFromPb_ir_179
    by_cases hc0 : cap = 0
    · iDestruct (ite_emp_eq_zero hc0) with [hbuf] as _; wp_br_true (ofNat64_beq_zero_true hc0)
      iApply (arm4_err_181 c x22 x24 x26 err R_wit pa sa he hpackErr); v2_frame!
    · iDestruct (ite_emp_ne_zero hc0) with [hbuf] as [hu hblk]
      wp_br_false (ofNat64_beq_zero_false (by omega) hc0)
      v2_auto_ops spqrStatesFromPb_ir_180
      v2_dealloc hctx, c.deps, bufPtr, 24 * cap, pa, sa, hu, hblk, hheap, hne
      v2_auto_steps; v2_term spqrStatesFromPb_ir_180; v2_jump_fast
      iApply (arm4_err_181 c x22 x24 x26 err R_wit pa sa he hpackErr); v2_frame!
  v2_step_br spqrStatesFromPb_ir_174
  v2_drop_nested_loop c.deps, m, d, cap, bufPtr, hle, hbuf, pa, sa,
    spqrStatesFromPb_ir_175, 176, 177, 178, 179,
    [.i64 (BitVec.ofNat 64 cap), .i64 c.sretPtr, .i64 x22, .i64 x24, .i64 bufPtr, .i64 x26], K, h179

private theorem arm4_err_310 (capCt1 : Nat) (bufCt1 x22 x24 : BitVec 64) (pa sa : Nat)
    (he : c.errOk .stateDecode pa sa) (hct63 : capCt1 < 2 ^ 63) (hctNe : bufCt1 ≠ 0#64) :
    (c.base pa sa ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗
      (if capCt1 = 0 then emp else ptsToUninit bufCt1 capCt1 ∗ m.Block bufCt1 capCt1)) ⊢
      c.wp 310 [.i64 (BitVec.ofNat 64 capCt1), .i64 bufCt1, .i64 c.sretPtr, .i64 x22, .i64 x24] := by
  v2_unfold; iStart as [[#hctx [hsretU [hpb hheap]]] ha0 ha1 hct]
  v2_step_br spqrStatesFromPb_ir_310
  by_cases hc : capCt1 = 0
  · iDestruct (ite_emp_eq_zero hc) with [hct] as _; wp_br_true (ofNat64_beq_zero_true hc)
    v2_step_jmp spqrStatesFromPb_ir_361
    iApply (arm4_err_181_sd c x22 x24 0#64 pa sa he rfl); v2_frame!
  · iDestruct (ite_emp_ne_zero hc) with [hct] as [hu hblk]
    wp_br_false (ofNat64_beq_zero_false hct63 hc)
    v2_auto_ops spqrStatesFromPb_ir_311
    v2_dealloc hctx, c.deps, bufCt1, capCt1, pa, sa, hu, hblk, hheap, hctNe
    v2_auto_steps; v2_term spqrStatesFromPb_ir_311; v2_jump_fast
    iApply (arm4_err_181_sd c x22 x24 0#64 pa sa he rfl); v2_frame!

private theorem arm4_err_304 (uc : EkSentCt1Received (spqrAuthApi F)) (up : EkSentUcParts m uc)
    (x22 : BitVec 64) (pa sa : Nat) (he : c.errOk .stateDecode pa sa) :
    (c.base pa sa ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗ up.dropHeaps) ⊢
      c.wp 304 [.i64 (BitVec.ofNat 64 up.capRk), .i64 (BitVec.ofNat 64 up.capMk), .i64 up.bufDk,
        .i64 up.bufRk, .i64 (BitVec.ofNat 64 up.capDk), .i64 (BitVec.ofNat 64 up.capCt1),
        .i64 up.bufMk, .i64 up.bufCt1, .i64 c.sretPtr, .i64 x22] := by
  dsimp only [EkSentUcParts.dropHeaps]; v2_unfold
  iStart as [[#hctx [hsretU [hpb hheap]]] ha0 ha1 [hrk [hmk [hdk hct]]]]
  have h308 : ∀ (x22' x24' : BitVec 64), (c.base pa sa ∗ ptsToUninit c.a0 2312 ∗
      ptsToUninit c.a1 8 ∗
      (if up.capDk = 0 then emp else ptsToUninit up.bufDk up.capDk ∗ m.Block up.bufDk up.capDk) ∗
      (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1)) ⊢
      c.wp 308 [.i64 (BitVec.ofNat 64 up.capDk), .i64 (BitVec.ofNat 64 up.capCt1), .i64 up.bufCt1,
        .i64 up.bufDk, .i64 c.sretPtr, .i64 x22', .i64 x24'] := by
    intro x22' x24'; v2_unfold; iStart as [[#hctx [hsretU [hpb hheap]]] ha0 ha1 [hdk hct]]
    v2_step_br spqrStatesFromPb_ir_308
    v2_opt_dealloc hctx, c.deps, up.bufDk, up.capDk, pa, sa, hdk, hheap, up.dk63, up.dk_ne,
      spqrStatesFromPb_ir_309 => (
        iApply (arm4_err_310 c up.capCt1 up.bufCt1 _ _ pa sa he up.ct63 up.ct_ne); v2_frame!)
  have h306 : ∀ (x22' : BitVec 64), (c.base pa sa ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗
      (if up.capMk = 0 then emp else ptsToUninit up.bufMk up.capMk ∗ m.Block up.bufMk up.capMk) ∗
      (if up.capDk = 0 then emp else ptsToUninit up.bufDk up.capDk ∗ m.Block up.bufDk up.capDk) ∗
      (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1)) ⊢
      c.wp 306 [.i64 (BitVec.ofNat 64 up.capMk), .i64 (BitVec.ofNat 64 up.capDk), .i64 up.bufDk,
        .i64 up.bufMk, .i64 (BitVec.ofNat 64 up.capCt1), .i64 up.bufCt1, .i64 c.sretPtr, .i64 x22'] := by
    intro x22'; v2_unfold; iStart as [[#hctx [hsretU [hpb hheap]]] ha0 ha1 [hmk [hdk hct]]]
    v2_step_br spqrStatesFromPb_ir_306
    v2_opt_dealloc hctx, c.deps, up.bufMk, up.capMk, pa, sa, hmk, hheap, up.mk63, up.mk_ne,
      spqrStatesFromPb_ir_307 => (iApply (h308 _ _); v2_frame!)
  v2_step_br spqrStatesFromPb_ir_304
  v2_opt_dealloc hctx, c.deps, up.bufRk, up.capRk, pa, sa, hrk, hheap, up.rk63, up.rk_ne,
    spqrStatesFromPb_ir_305 => (iApply (h306 _); v2_frame!)

private theorem arm4_err_354 (uc : EkSentCt1Received (spqrAuthApi F)) (up : EkSentUcParts m uc)
    (x22 w72 w128 : BitVec 64) (pa sa : Nat) (he : c.errOk .stateDecode pa sa) :
    (c.base pa sa ∗ ptsToUninit c.a0 72 ∗ W0 c.a0 72 w72 ∗ W0 c.a0 80 up.bufCt1 ∗ U0 c.a0 88 8 ∗
      W0 c.a0 96 (BitVec.ofNat 64 up.capRk) ∗ U0 c.a0 104 16 ∗
      W0 c.a0 120 (BitVec.ofNat 64 up.capCt1) ∗ W0 c.a0 128 w128 ∗ U0 c.a0 136 8 ∗
      W0 c.a0 144 up.bufDk ∗ U0 c.a0 152 16 ∗ W0 c.a0 168 up.bufMk ∗ U0 c.a0 176 40 ∗
      W0 c.a0 216 (BitVec.ofNat 64 up.capDk) ∗ U0 c.a0 224 2088 ∗ ptsToUninit c.a1 8 ∗
      up.dropHeaps) ⊢
      c.wp 354 [.i64 (BitVec.ofNat 64 up.capMk), .i64 up.bufRk, .i64 c.sretPtr, .i64 x22] := by
  dsimp only [EkSentUcParts.dropHeaps]; v2_unfold
  iStart as [[#hctx [hsretU [hpb hheap]]] hg0a h72 h80 hg88 h96 hg104 h120 h128 hg136 h144
    hg152 h168 hg176 h216 hg224 ha1 [hrk [hmk [hdk hct]]]]
  v2_reclaim [hg0a h72] => hg0
  v2_reclaim [h128 hg136] => hg128
  have h360 : ∀ (x24 : BitVec 64), (c.base pa sa ∗ ptsToUninit c.a0 80 ∗ W0 c.a0 80 up.bufCt1 ∗
      U0 c.a0 88 32 ∗ W0 c.a0 120 (BitVec.ofNat 64 up.capCt1) ∗ U0 c.a0 128 2184 ∗
      ptsToUninit c.a1 8 ∗
      (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1)) ⊢
      c.wp 360 [.i64 c.sretPtr, .i64 x22, .i64 x24] := by
    intro x24; v2_unfold; iStart as [[#hctx [hsretU [hpb hheap]]] hg0 h80 hg88 h120 hg128 ha1 hct]
    v2_step_br spqrStatesFromPb_ir_360
    v2_reclaim [hg0 h80 hg88 h120 hg128] => ha0
    by_cases hc : up.capCt1 = 0
    · iDestruct (ite_emp_eq_zero hc) with [hct] as _; rw [hc]; wp_br_f
      v2_step_jmp spqrStatesFromPb_ir_361
      iApply (arm4_err_181_sd c x22 _ 0#64 pa sa he rfl); v2_frame!
    · iDestruct (ite_emp_ne_zero hc) with [hct] as [hu hblk]
      wp_br_true (ofNat64_bne_zero_true up.ct63 hc)
      v2_auto_ops spqrStatesFromPb_ir_311
      v2_dealloc hctx, c.deps, up.bufCt1, up.capCt1, pa, sa, hu, hblk, hheap, up.ct_ne
      v2_auto_steps; v2_term spqrStatesFromPb_ir_311; v2_jump_fast
      iApply (arm4_err_181_sd c x22 _ 0#64 pa sa he rfl); v2_frame!
  have h358 : ∀ (x24 : BitVec 64), (c.base pa sa ∗ ptsToUninit c.a0 80 ∗ W0 c.a0 80 up.bufCt1 ∗
      U0 c.a0 88 32 ∗ W0 c.a0 120 (BitVec.ofNat 64 up.capCt1) ∗ U0 c.a0 128 16 ∗
      W0 c.a0 144 up.bufDk ∗ U0 c.a0 152 64 ∗ W0 c.a0 216 (BitVec.ofNat 64 up.capDk) ∗
      U0 c.a0 224 2088 ∗ ptsToUninit c.a1 8 ∗
      (if up.capDk = 0 then emp else ptsToUninit up.bufDk up.capDk ∗ m.Block up.bufDk up.capDk) ∗
      (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1)) ⊢
      c.wp 358 [.i64 c.sretPtr, .i64 x22, .i64 x24] := by
    intro x24; v2_unfold
    iStart as [[#hctx [hsretU [hpb hheap]]] hg0 h80 hg88 h120 hg128 h144 hg152 h216 hg224 ha1 [hdk hct]]
    v2_step_br spqrStatesFromPb_ir_358
    v2_opt_dealloc hctx, c.deps, up.bufDk, up.capDk, pa, sa, hdk, hheap, up.dk63, up.dk_ne,
      spqrStatesFromPb_ir_359 => (
        v2_reclaim [hg128 h144 hg152 h216 hg224] => hg128_all
        iApply (h360 _); v2_frame!)
  have h356 : (c.base pa sa ∗ ptsToUninit c.a0 80 ∗ W0 c.a0 80 up.bufCt1 ∗ U0 c.a0 88 32 ∗
      W0 c.a0 120 (BitVec.ofNat 64 up.capCt1) ∗ U0 c.a0 128 16 ∗ W0 c.a0 144 up.bufDk ∗
      U0 c.a0 152 16 ∗ W0 c.a0 168 up.bufMk ∗ U0 c.a0 176 40 ∗
      W0 c.a0 216 (BitVec.ofNat 64 up.capDk) ∗ U0 c.a0 224 2088 ∗ ptsToUninit c.a1 8 ∗
      (if up.capMk = 0 then emp else ptsToUninit up.bufMk up.capMk ∗ m.Block up.bufMk up.capMk) ∗
      (if up.capDk = 0 then emp else ptsToUninit up.bufDk up.capDk ∗ m.Block up.bufDk up.capDk) ∗
      (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1)) ⊢
      c.wp 356 [.i64 (BitVec.ofNat 64 up.capMk), .i64 c.sretPtr, .i64 x22] := by
    v2_unfold
    iStart as [[#hctx [hsretU [hpb hheap]]] hg0 h80 hg88 h120 hg128 h144 hg152 h168 hg176 h216 hg224 ha1 [hmk [hdk hct]]]
    v2_step_br spqrStatesFromPb_ir_356
    v2_opt_dealloc hctx, c.deps, up.bufMk, up.capMk, pa, sa, hmk, hheap, up.mk63, up.mk_ne,
      spqrStatesFromPb_ir_357 => (
        v2_reclaim [hg152 h168 hg176] => hg152_all
        iApply (h358 _); v2_frame!)
  v2_step_br spqrStatesFromPb_ir_354
  v2_reclaim [hg88 h96 hg104] => hg88_all
  v2_opt_dealloc hctx, c.deps, up.bufRk, up.capRk, pa, sa, hrk, hheap, up.rk63, up.rk_ne,
    spqrStatesFromPb_ir_355 => (iApply (h356); v2_frame!)

private theorem arm4_ok_108 (uc : EkSentCt1Received (spqrAuthApi F)) (up : EkSentUcParts m uc)
    (dec : PolyDecoder) (cap0 : Nat) (mid376 : List (BitVec 8)) (wDone : BitVec 64)
    (wCt4 : BitVec 32) (wCt2 : BitVec 16) (wCt1 : BitVec 8) (pa sa : Nat)
    (hres : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb =
      .ok (.ekSentCt1Received { uc := uc, receiving_ct2 := dec }))
    (hmid : mid376.length = 376) (hwDone : wDone.truncate 8 = if dec.isComplete then 1#8 else 0#8)
    (hct_reasm : [((leBytes64 (BitVec.ofNat 64 uc.ct1.length)).headD 0#8)] ++
      (leBytes64 (BitVec.zeroExtend 64 wCt4 |||
        (BitVec.zeroExtend 64 (wCt2.zeroExtend 32 ||| (wCt1.zeroExtend 32 <<< 16)) <<< 32))).take 7 =
      leBytes64 (BitVec.ofNat 64 uc.ct1.length))
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa) :
    (c.base pa sa ∗ up.liveHeaps ∗ PolyDecCoreHeap m.Block dec cap0 mid376 ∗
      ptsToUninit c.a0 40 ∗ Q0 c.a0 40 (BitVec.zeroExtend 128 uc.epoch) ∗ U0 c.a0 56 8 ∗
      W0 c.a0 64 (BitVec.ofNat 64 uc.auth.macKey.length) ∗
      W0 c.a0 72 (BitVec.zeroExtend 64
        (BitVec.zeroExtend 32 ((leBytes64 (BitVec.ofNat 64 uc.ct1.length)).headD 0#8))) ∗
      W0 c.a0 80 up.bufCt1 ∗ U0 c.a0 88 8 ∗ W0 c.a0 96 (BitVec.ofNat 64 up.capRk) ∗ U0 c.a0 104 16 ∗
      W0 c.a0 120 (BitVec.ofNat 64 up.capCt1) ∗ W0 c.a0 128 (BitVec.ofNat 64 uc.dk.length) ∗
      U0 c.a0 136 8 ∗ W0 c.a0 144 up.bufDk ∗ U0 c.a0 152 16 ∗ W0 c.a0 168 up.bufMk ∗ U0 c.a0 176 40 ∗
      W0 c.a0 216 (BitVec.ofNat 64 up.capDk) ∗ U0 c.a0 224 16 ∗
      W0 c.a0 240 (BitVec.ofNat 64 uc.auth.rootKey.length) ∗ U0 c.a0 248 1648 ∗
      P0 c.a0 1896 (leBytes64 (BitVec.ofNat 64 cap0) ++ mid376 ++
        leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++ leBytes64 wDone) ∗
      U0 c.a0 2296 16 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 108 [.i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 wCt2)),
        .i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 wCt1)), .i64 (BitVec.ofNat 64 up.capMk),
        .i64 (BitVec.zeroExtend 64 wCt4), .i64 (BitVec.ofNat 64 cap0), .i64 up.bufRk,
        .i64 c.sretPtr] := by
  rcases c with ⟨deps, allocaBase, pbPtr, sretPtr, pb, physAvail, slotsAvail, hab, hsret⟩
  v2_unfold
  iStart as [[hctx [hsretU [hpb hheap]]] hucH hcore hg0 h40 hg56 h64 h72 h80 hg88 h96 hg104 h120
    h128 hg136 h144 hg152 h168 hg176 h216 hg224 h240 hg248 hdec400 hg2296 ha1]
  v2_split_uo hg176, allocaBase 0, 176, [4, 4, 8, 16, 8] => [hg176a [h180u [h184u [hg192 h208u]]]]
  v2_split_uo hg224, allocaBase 0, 224, [8, 8] => [hg224a h232u]
  rw [arm46_split_248 (allocaBase 0)]
  iDestruct hg248 as [hs100u [hg576 [hu250u [h616u [h632u [h648u [h664u [h680u [h696u [h712u [h728u
    [h744u [h760u [h776u [h792u [h808u [h824u [h840u [hg848 [h856u [hu360mu [h888u hg904]]]]]]]]]]]]]]]]]]]]]]
  iMaterialize h856u as ⟨%u360lo, %hu360lo, h856⟩
  iMaterialize h888u as ⟨%u360hi, %hu360hi, h888⟩
  iMaterialize hu360mu as ⟨%u360m, %hu360m, hu360mP⟩
  iMaterialize hu250u as ⟨%u250, %hu250, hu250P⟩
  iMaterialize hs100u as ⟨%s100, %hs100, hs100P⟩
  generalize hbs400_def : (leBytes64 (BitVec.ofNat 64 cap0) ++ mid376 ++
    leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++ leBytes64 wDone) = bs400
  have hbs400 : bs400.length = 400 := by rw [← hbs400_def]; simp [hmid]
  v2_step_jmp spqrStatesFromPb_ir_108
  have ht32 (x : BitVec 32) : (BitVec.zeroExtend 64 x).truncate 32 = x := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, BitVec.zeroExtend, hi]
  try dsimp only [Option.getD]
  try simp only [show BitVec.zeroExtend 64 6#32 = 6#64 from rfl, ht32]
  v2_step_jmp spqrStatesFromPb_ir_109
  v2_reclaim [hg0 h40 hg56 h64 h72 h80 hg88 h96 hg104 h120 h128 hg136 h144 hg152 h168 hg176a] => h0_180
  v2_split_u h0_180, allocaBase 0, [140, 4, 16, 8, 12] => [hg0_140 [hb94u [hg144 [hwa8u hg168]]]]
  iMaterialize hb94u as ⟨%b94, %hb94, hb94P⟩
  iMaterialize hwa8u as ⟨%wa8_bs, %hwa8_len, hwa8P⟩
  v2_reclaim [h216 hg224a] => hg216
  v2_reclaim [h240] => hg240
  iMod (v2_split_400_to_s770 (allocaBase 0) bs400 hbs400) with [hdec400 hg2296] as [hs770P hg1936_all]
  have hrm : ∀ o n, o + n ≤ 376 → readSlice bs400 (8 + o) n = readSlice mid376 o n := fun o n h => by
    rw [← hbs400_def]; exact v2_dec400_readSlice_mid cap0 dec.ptsNeeded mid376 wDone hmid o n h
  have hrm_pts : readSlice bs400 384 8 = leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) := by
    rw [← hbs400_def]; exact v2_dec400_readSlice_pts cap0 dec.ptsNeeded mid376 wDone hmid
  have hrm_done : readSlice bs400 392 8 = leBytes64 wDone := by
    rw [← hbs400_def]; exact v2_dec400_readSlice_done cap0 dec.ptsNeeded mid376 wDone hmid
  have hstg := arm46_stage_dec400 (allocaBase 0) bs400 u250 u360lo u360m u360hi 56
    hbs400 hu250 hu360lo hu360m hu360hi (Or.inl rfl)
  simp only [Nat.reduceAdd, Nat.reduceSub] at hstg
  iDestruct (hstg) with [hu250P h616u h632u h648u h664u h680u h696u h712u h728u h744u h760u h776u
    h792u h808u h824u h840u h856 hu360mP h888] as ⟨%s250, %s360, %hsP, hs250P, hs360P⟩
  rcases hsP with ⟨hs250_len, hd250, hs360_len, hr23, hr15⟩
  have hwa8_eq : leBytes64 (word64OfBytesLE wa8_bs 0) = wa8_bs :=
    (leBytes64_word64_exact wa8_bs hwa8_len).symm
  rw [← hwa8_eq]
  iApply (wp_ok_429 deps allocaBase pbPtr sretPtr
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    b94 (word64OfBytesLE wa8_bs 0)
    (leBytes32 (BitVec.zeroExtend 32 ((readSlice bs400 32 1).headD 0#8)))
    (word64OfBytesLE (readSlice bs400 336 8) 0) (word64OfBytesLE (readSlice bs400 384 8) 0)
    (word64OfBytesLE (readSlice bs400 304 8) 0) s100 s250 s360 (bs400.take 40)
    (word64OfBytesLE (readSlice bs400 320 8) 0)
    (up.liveHeaps ∗ PolyDecCoreHeap m.Block dec cap0 mid376) pb physAvail slotsAvail pa sa
    hab hsret hb94 (leBytes32_length _) hs100 hs250_len hs360_len (by simp [hbs400]) hpa hsa ?_)
  · dsimp only [V2OkStageOwn, V2OkStageGaps]; iFrame!
  · rw [hres]
    set bbc := leBytes32 (BitVec.zeroExtend 32 ((readSlice bs400 32 1).headD 0#8))
    have hr15_len : (readSlice s360 0x20 15).length = 15 := readSlice_length (by omega)
    have h90_len := sretBytes090_190_len bbc s250 s360 hs250_len hs360_len
    have hmid_eq : (([(BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice bs400 8 1).headD 0#8))).truncate 8] ++
        readSlice s360 0x20 15) ++ leBytes64 (word64OfBytesLE (readSlice bs400 24 8) 0) ++
        sretBytes090_190 bbc s250 s360) ++
        (leBytes64 (word64OfBytesLE (readSlice bs400 288 8) 0) ++
          leBytes64 (word64OfBytesLE (readSlice bs400 296 8) 0) ++
          leBytes64 (word64OfBytesLE (readSlice bs400 304 8) 0) ++
          leBytes64 (word64OfBytesLE (readSlice bs400 312 8) 0) ++
          leBytes64 (word64OfBytesLE (readSlice bs400 320 8) 0) ++
          leBytes64 (word64OfBytesLE (readSlice bs400 328 8) 0) ++
          leBytes64 (word64OfBytesLE (readSlice bs400 336 8) 0) ++
          leBytes64 (word64OfBytesLE (readSlice bs400 344 8) 0) ++
          leBytes64 (word64OfBytesLE (readSlice bs400 352 8) 0) ++
          leBytes64 (word64OfBytesLE (readSlice bs400 360 8) 0) ++
          leBytes64 (word64OfBytesLE (readSlice bs400 368 8) 0) ++
          leBytes64 (word64OfBytesLE (readSlice bs400 376 8) 0)) = mid376 := by
      dsimp only [sretBytes090_190, bbc]
      rw [zext64_zext32_8, VDec.V2.bv_trunc8_zext64, hr23, hr15, hd250,
        hrm 25 23 (by decide), hrm 1 15 (by decide), hrm 48 232 (by decide),
        v2_leBytes32_getD0_readSlice1 bs400 32 (by omega), hrm 24 1 (by decide)]
      have h0_1 : [(readSlice bs400 8 1).headD 0#8] = readSlice mid376 0 1 := by
        rw [hrm 0 1 (by decide)]; cases mid376 with | nil => simp at hmid | cons b _ => rfl
      have hw8 : ∀ o, o + 8 ≤ 376 →
          leBytes64 (word64OfBytesLE (readSlice bs400 (8 + o) 8) 0) = readSlice mid376 o 8 :=
        fun o ho => by rw [hrm o 8 ho, leBytes64_word64_readSlice8 mid376 o (by omega)]
      rw [h0_1, hw8 16 (by decide), hw8 280 (by decide), hw8 288 (by decide), hw8 296 (by decide),
        hw8 304 (by decide), hw8 312 (by decide), hw8 320 (by decide), hw8 328 (by decide),
        hw8 336 (by decide), hw8 344 (by decide), hw8 352 (by decide), hw8 360 (by decide),
        hw8 368 (by decide)]
      simp only [List.append_assoc]
      have cat (o k n : Nat) (ho : o + k + n ≤ 376 := by decide) :
          readSlice mid376 o k ++ readSlice mid376 (o + k) n = readSlice mid376 o (k + n) :=
        readSlice_adj_append mid376 o k n (by omega)
      rw [cat 360 8 8, cat 352 8 16, cat 344 8 24, cat 336 8 32, cat 328 8 40, cat 320 8 48,
        cat 312 8 56, cat 304 8 64, cat 296 8 72, cat 288 8 80, cat 280 8 88, cat 48 232 96,
        cat 25 23 328, cat 24 1 351, cat 16 8 352, cat 1 15 360, cat 0 1 375]
      unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq hmid)]
    have hm_mid : (ptsTo (sretPtr + 0x78#64) .full
          ([(BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice bs400 8 1).headD 0#8))).truncate 8] ++
            readSlice s360 0x20 15) ∗
        ptsToU64 (sretPtr + 0x88#64) .full (word64OfBytesLE (readSlice bs400 24 8) 0) ∗
        ptsTo (sretPtr + 0x90#64) .full ([bbc.getD 0 0#8] ++ s360.take 23) ∗
        ptsTo (sretPtr + 0xa8#64) .full (s250.drop 0x20) ∗
        ptsToU64 (sretPtr + 0x190#64) .full (word64OfBytesLE (readSlice bs400 288 8) 0) ∗
        ptsToU64 (sretPtr + 0x198#64) .full (word64OfBytesLE (readSlice bs400 296 8) 0) ∗
        ptsToU64 (sretPtr + 0x1a0#64) .full (word64OfBytesLE (readSlice bs400 304 8) 0) ∗
        ptsToU64 (sretPtr + 0x1a8#64) .full (word64OfBytesLE (readSlice bs400 312 8) 0) ∗
        ptsToU64 (sretPtr + 0x1b0#64) .full (word64OfBytesLE (readSlice bs400 320 8) 0) ∗
        ptsToU64 (sretPtr + 0x1b8#64) .full (word64OfBytesLE (readSlice bs400 328 8) 0) ∗
        ptsToU64 (sretPtr + 0x1c0#64) .full (word64OfBytesLE (readSlice bs400 336 8) 0) ∗
        ptsToU64 (sretPtr + 0x1c8#64) .full (word64OfBytesLE (readSlice bs400 344 8) 0) ∗
        ptsToU64 (sretPtr + 0x1d0#64) .full (word64OfBytesLE (readSlice bs400 352 8) 0) ∗
        ptsToU64 (sretPtr + 0x1d8#64) .full (word64OfBytesLE (readSlice bs400 360 8) 0) ∗
        ptsToU64 (sretPtr + 0x1e0#64) .full (word64OfBytesLE (readSlice bs400 368 8) 0) ∗
        ptsToU64 (sretPtr + 0x1e8#64) .full (word64OfBytesLE (readSlice bs400 376 8) 0)) =
        ptsTo ((sretPtr + 0x70#64) + 8#64) .full mid376 := by
      let tail96 := leBytes64 (word64OfBytesLE (readSlice bs400 288 8) 0) ++
        leBytes64 (word64OfBytesLE (readSlice bs400 296 8) 0) ++
        leBytes64 (word64OfBytesLE (readSlice bs400 304 8) 0) ++
        leBytes64 (word64OfBytesLE (readSlice bs400 312 8) 0) ++
        leBytes64 (word64OfBytesLE (readSlice bs400 320 8) 0) ++
        leBytes64 (word64OfBytesLE (readSlice bs400 328 8) 0) ++
        leBytes64 (word64OfBytesLE (readSlice bs400 336 8) 0) ++
        leBytes64 (word64OfBytesLE (readSlice bs400 344 8) 0) ++
        leBytes64 (word64OfBytesLE (readSlice bs400 352 8) 0) ++
        leBytes64 (word64OfBytesLE (readSlice bs400 360 8) 0) ++
        leBytes64 (word64OfBytesLE (readSlice bs400 368 8) 0) ++
        leBytes64 (word64OfBytesLE (readSlice bs400 376 8) 0)
      have hm190 : ptsTo (sretPtr + 0x190#64) .full tail96 =
          (ptsToU64 (sretPtr + 0x190#64) .full (word64OfBytesLE (readSlice bs400 288 8) 0) ∗
            ptsToU64 (sretPtr + 0x198#64) .full (word64OfBytesLE (readSlice bs400 296 8) 0) ∗
            ptsToU64 (sretPtr + 0x1a0#64) .full (word64OfBytesLE (readSlice bs400 304 8) 0) ∗
            ptsToU64 (sretPtr + 0x1a8#64) .full (word64OfBytesLE (readSlice bs400 312 8) 0) ∗
            ptsToU64 (sretPtr + 0x1b0#64) .full (word64OfBytesLE (readSlice bs400 320 8) 0) ∗
            ptsToU64 (sretPtr + 0x1b8#64) .full (word64OfBytesLE (readSlice bs400 328 8) 0) ∗
            ptsToU64 (sretPtr + 0x1c0#64) .full (word64OfBytesLE (readSlice bs400 336 8) 0) ∗
            ptsToU64 (sretPtr + 0x1c8#64) .full (word64OfBytesLE (readSlice bs400 344 8) 0) ∗
            ptsToU64 (sretPtr + 0x1d0#64) .full (word64OfBytesLE (readSlice bs400 352 8) 0) ∗
            ptsToU64 (sretPtr + 0x1d8#64) .full (word64OfBytesLE (readSlice bs400 360 8) 0) ∗
            ptsToU64 (sretPtr + 0x1e0#64) .full (word64OfBytesLE (readSlice bs400 368 8) 0) ∗
            ptsToU64 (sretPtr + 0x1e8#64) .full (word64OfBytesLE (readSlice bs400 376 8) 0)) := by
        dsimp only [tail96]; simp only [List.append_assoc]; iterate 11 rw [ptsTo_append (by simp), leBytes64_length]
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; rfl
      rw [← hmid_eq, BitVec.add_assoc, zext64_zext32_8, VDec.V2.bv_trunc8_zext64, ← hm190]
      dsimp only [ptsToU64]
      have h90 := merge_sret_090_190 sretPtr bbc s250 s360 hs250_len hs360_len
      have m1 := merge_pts_off (base := sretPtr) (o1 := 0x78) (o2 := 0x88) (n1 := 16) (n2 := 8)
        ([((readSlice bs400 8 1).headD 0#8)] ++ readSlice s360 0x20 15)
        (leBytes64 (word64OfBytesLE (readSlice bs400 24 8) 0)) (by simp [hr15_len]) (leBytes64_length _)
      have m2 := merge_pts_off (base := sretPtr) (o1 := 0x78) (o2 := 0x90) (n1 := 24) (n2 := 256)
        (([((readSlice bs400 8 1).headD 0#8)] ++ readSlice s360 0x20 15) ++
          leBytes64 (word64OfBytesLE (readSlice bs400 24 8) 0))
        (sretBytes090_190 bbc s250 s360) (by simp [hr15_len]) h90_len
      have m3 := merge_pts_off (base := sretPtr) (o1 := 0x78) (o2 := 0x190) (n1 := 280) (n2 := 96)
        ((([((readSlice bs400 8 1).headD 0#8)] ++ readSlice s360 0x20 15) ++
          leBytes64 (word64OfBytesLE (readSlice bs400 24 8) 0)) ++ sretBytes090_190 bbc s250 s360)
        tail96 (by simp [hr15_len, h90_len]) (by simp [tail96])
      simp only [← BitVec.ofNat_add, Nat.reduceAdd] at h90 m1 m2 m3 ⊢
      rw [← sepConj_assoc (ptsTo (sretPtr + 144#64) _ _), h90,
        ← sepConj_assoc (ptsTo (sretPtr + 120#64) _ _), m1,
        ← sepConj_assoc (ptsTo (sretPtr + 120#64) _ _), m2, m3]
    have h_rk := pack_byteVec_hdr m (sretPtr + 8#64) uc.auth.rootKey up.capRk up.bufRk
      (add_ofNat_bound hsret (by decide)) up.rk_le up.rk63 up.rk_ne up.rk_bnd
    have h_mk := pack_byteVec_hdr m (sretPtr + 0x20#64) uc.auth.macKey up.capMk up.bufMk
      (add_ofNat_bound hsret (by decide)) up.mk_le up.mk63 up.mk_ne up.mk_bnd
    have h_dk := pack_byteVec_hdr m (sretPtr + 0x38#64) uc.dk up.capDk up.bufDk
      (add_ofNat_bound hsret (by decide)) up.dk_le up.dk63 up.dk_ne up.dk_bnd
    have h_ct := pack_byteVec_hdr m (sretPtr + 0x50#64) uc.ct1 up.capCt1 up.bufCt1
      (add_ofNat_bound hsret (by decide)) up.ct_le up.ct63 up.ct_ne up.ct_bnd
    have h_dec := pack_polyDecoder_u64Done m.Block (sretPtr + 0x70#64) dec cap0 mid376
      (BitVec.ofNat 64 cap0) (word64OfBytesLE (readSlice bs400 384 8) 0)
      (word64OfBytesLE (readSlice bs400 392 8) 0) (add_ofNat_bound hsret (by decide)) hmid rfl
      (by rw [hrm_pts, AtomSep.Pure.word64OfBytesLE_leBytes64])
      (by rw [hrm_done, AtomSep.Pure.word64OfBytesLE_leBytes64]; exact hwDone)
    let h_tail {v4} := pack_tail_200 sretPtr v4 (word64OfBytesLE wa8_bs 0) b94 s100 s250 (bs400.take 40)
      hs100 (by omega) (by simp [hbs400])
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hm_mid h_rk h_mk h_dk h_ct h_dec
    dsimp only [V2SretWritten, StatesResultOwn, StatesOwn, ChunkedEkSentCt1ReceivedOwn,
      UnchunkedEkSentCt1ReceivedOwn, AuthenticatorOwn, EkSentUcParts.liveHeaps, mkOk429Regs]
    rw [zext64_zext32_8, VDec.V2.bv_trunc8_zext64, hct_reasm, leBytes128_simdIns64_hi, ptsTo_leBytes64_pair]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    iStart as [[hw0 [hw8 [hw10 [hw18 [hw20 [hw28 [hw30 [hw38 [hw40 [hw48 [hw50 [hw58 [hw60 [[hepoch hcap0]
      [hw78 [hw88 [hw90 [hwa8 [hw190 [hw198 [hw1a0 [hw1a8 [hw1b0 [hw1b8 [hw1c0 [hw1c8 [hw1d0 [hw1d8
      [hw1e0 [hw1e8 [hw1f0 [hw1f8 [hw200 [hw210 [hw218 [hw230 hw378]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]
      [[hrk [hmk [hdk hct]]] hcore]]
    iDestruct (h_tail) with [hw200 hw210 hw218 hw230 hw378] as ⟨%tail, %htl, htlP⟩
    iCombine hw78 hw88 hw90 hwa8 hw190 hw198 hw1a0 hw1a8 hw1b0 hw1b8 hw1c0 hw1c8 hw1d0 hw1d8 hw1e0 hw1e8 as hmid_raw
    simp only [sepConj_assoc]; rw [hm_mid]
    iDestruct (h_rk) with [hw8 hw10 hw18 hrk] as hRkO
    iDestruct (h_mk) with [hw20 hw28 hw30 hmk] as hMkO
    iDestruct (h_dk) with [hw38 hw40 hw48 hdk] as hDkO
    iDestruct (h_ct) with [hw50 hw58 hw60 hct] as hCtO
    iDestruct (h_dec) with [hcap0 hmid_raw hw1f0 hw1f8 hcore] as hDecO
    iExists tail; iSplitL []; · iPureIntro; exact ⟨hsret, htl⟩
    iSplitL [hw0]; · iExact hw0
    iSplitL []; · iPureIntro; exact add_ofNat_bound hsret (by decide)
    iSplitL []; · iPureIntro; exact add_ofNat_bound hsret (by decide)
    iSplitL []; · iPureIntro; exact add_ofNat_bound hsret (by decide)
    iFrame!

private abbrev Arm4UcSpec (a0 : BitVec 64) (m : MallocngIface onExit pl)
    (v : V1State.Chunked.EkSentCt1Received) (uc104 : List (BitVec 8)) (ucHeap : SepProp) : Prop :=
  match v.uc with
  | none => word64OfBytesLE (readSlice uc104 0 8) 0 = vecNoneNicheWord ∧ ucHeap = emp
  | some u => ∃ (cDk cCt1 : Nat) (bDk bCt1 : BitVec 64),
      VecProps bDk u.dk cDk ∧ VecProps bCt1 u.ct1 cCt1 ∧
      word64OfBytesLE (readSlice uc104 0 8) 0 = BitVec.ofNat 64 cDk ∧
      word64OfBytesLE (readSlice uc104 8 8) 0 = bDk ∧
      word64OfBytesLE (readSlice uc104 24 8) 0 = BitVec.ofNat 64 cCt1 ∧
      word64OfBytesLE (readSlice uc104 32 8) 0 = bCt1 ∧
      ((ptsTo (a0 + 1400#64) .full uc104 ∗ ucHeap) ⊢
        UnchunkedEkSentCt1ReceivedPBOwn m.Block (a0 + 1400#64) .full u) ∧
      (match u.auth with
       | none => word64OfBytesLE (readSlice uc104 48 8) 0 = vecNoneNicheWord ∧
           ucHeap = (IteBuf m bDk u.dk cDk ∗ IteBuf m bCt1 u.ct1 cCt1)
       | some a => ∃ (cRk cMk : Nat) (bRk bMk : BitVec 64),
           VecProps bRk a.rootKey cRk ∧ VecProps bMk a.macKey cMk ∧
           word64OfBytesLE (readSlice uc104 48 8) 0 = BitVec.ofNat 64 cRk ∧
           word64OfBytesLE (readSlice uc104 56 8) 0 = bRk ∧
           word64OfBytesLE (readSlice uc104 72 8) 0 = BitVec.ofNat 64 cMk ∧
           word64OfBytesLE (readSlice uc104 80 8) 0 = bMk ∧
           ucHeap = ((IteBuf m bRk a.rootKey cRk ∗ IteBuf m bMk a.macKey cMk) ∗
             IteBuf m bDk u.dk cDk ∗ IteBuf m bCt1 u.ct1 cCt1))

omit [SepPersistent ctx] in
private theorem arm4_flatten_uc (v : V1State.Chunked.EkSentCt1Received) :
    OptUnchunkedEkSentCt1ReceivedPBOwn m.Block (c.pbPtr + 8#64) .full v.uc ⊢
      ∃ₛ uc104 : List (BitVec 8), ∃ₛ ucHeap : SepProp,
        ⌜uc104.length = 104 ∧ Arm4UcSpec c.a0 m v uc104 ucHeap⌝ ∗
        ptsTo (c.pbPtr + 8#64) .full uc104 ∗ ucHeap := by
  cases huc : v.uc with
  | none =>
    dsimp only [OptUnchunkedEkSentCt1ReceivedPBOwn]; iStart as ⟨%t96, %ht, hn, htP⟩
    iExists (leBytes64 vecNoneNicheWord ++ t96); iExists emp; iSplitL []
    · iPureIntro; dsimp only [Arm4UcSpec]; simp only [huc]
      exact ⟨by simp [ht.2], word64_readSlice_0_leBytes64 _ _, trivial⟩
    · have hm := merge_pts_off (base := c.pbPtr) (o1 := 8) (o2 := 16) (n1 := 8) (n2 := 96)
        (leBytes64 vecNoneNicheWord) t96 (leBytes64_length _) ht.2
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at hm ⊢
      iCombine hn htP as hall; rw [hm]; iFrame!
  | some u =>
    dsimp only [OptUnchunkedEkSentCt1ReceivedPBOwn, UnchunkedEkSentCt1ReceivedPBOwn]
    iStart as [%_huB [hdk [hct [hauth hepoch]]]]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at *
    iDestruct (v2_flatten_byteVec24 m (c.pbPtr + 8#64) u.dk) with [hdk] as
      ⟨%dk24, %cDk, %bDk, %hdkP, hdkP, hdkB⟩
    iDestruct (v2_flatten_byteVec24 m (c.pbPtr + 32#64) u.ct1) with [hct] as
      ⟨%ct24, %cCt, %bCt, %hctP, hctP, hctB⟩
    iDestruct (v2_flatten_optAuth48 m (c.pbPtr + 56#64) u.auth) with [hauth] as
      ⟨%a48, %aH, %haP, haP, haB⟩
    rcases hdkP with ⟨hdk24, vdk, hdkEq, hdk0, hdk8, _⟩
    rcases hctP with ⟨hct24, vct, hctEq, hct0, hct8, _⟩
    rcases haP with ⟨ha48, haSpec⟩
    set uc104 := dk24 ++ ct24 ++ a48 ++ leBytes64 u.epoch
    have h104 : uc104.length = 104 := by simp [uc104, hdk24, hct24, ha48]
    have hmerg : (ptsTo (c.pbPtr + 8#64) .full dk24 ∗ ptsTo (c.pbPtr + 32#64) .full ct24 ∗
        ptsTo (c.pbPtr + 56#64) .full a48 ∗ ptsTo (c.pbPtr + 104#64) .full (leBytes64 u.epoch)) =
        ptsTo (c.pbPtr + 8#64) .full uc104 := by
      rw [merge_pts_off (base := c.pbPtr) (o1 := 56) (o2 := 104) (n1 := 48) (n2 := 8)
            a48 _ ha48 (leBytes64_length _),
          merge_pts_off (base := c.pbPtr) (o1 := 32) (o2 := 56) (n1 := 24) (n2 := 56)
            ct24 _ hct24 (by simp [ha48]),
          merge_pts_off (base := c.pbPtr) (o1 := 8) (o2 := 32) (n1 := 24) (n2 := 80)
            dk24 _ hdk24 (by simp [hct24, ha48])]
      simp only [uc104, List.append_assoc]
    have hrepack : (ptsTo (c.a0 + 1400#64) .full uc104 ∗
        (aH ∗ IteBuf m bDk u.dk cDk ∗ IteBuf m bCt u.ct1 cCt)) ⊢
        UnchunkedEkSentCt1ReceivedPBOwn m.Block (c.a0 + 1400#64) .full u := by
      have hsp : ptsTo (c.a0 + 1400#64) .full uc104 =
          (ptsTo (c.a0 + 1400#64) .full dk24 ∗ ptsTo (c.a0 + 1424#64) .full ct24 ∗
           ptsTo (c.a0 + 1448#64) .full a48 ∗ ptsToU64 (c.a0 + 1496#64) .full u.epoch) := by
        dsimp only [uc104]
        rw [ptsTo_append (by simp [hdk24, hct24, ha48]),
          ptsTo_append (by simp [hdk24, hct24, ha48]), ptsTo_append (by simp [hdk24, hct24])]
        simp only [List.length_append, hdk24, hct24, ha48, BitVec.add_assoc, ← BitVec.ofNat_add,
          Nat.reduceAdd, ptsToU64, sepConj_assoc]
      rw [hsp]; dsimp only [UnchunkedEkSentCt1ReceivedPBOwn]
      iStart as [[hd [hc [ha he]]] [haB [hdkB hctB]]]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      iDestruct (arm46_repack_vec24 m (c.a0 + 1400#64) u.dk dk24 cDk bDk
        (add_ofNat_bound c.hab0 (by decide)) vdk hdkEq) with [hd hdkB] as hDkO
      iDestruct (arm46_repack_vec24 m (c.a0 + 1424#64) u.ct1 ct24 cCt bCt
        (add_ofNat_bound c.hab0 (by decide)) vct hctEq) with [hc hctB] as hCtO
      iDestruct (arm46_repack_optAuth48 m (c.a0 + 1448#64) u.auth a48 aH ha48
        (add_ofNat_bound c.hab0 (by decide)) haSpec) with [ha haB] as hAO
      iSplitL []; · iPureIntro; exact add_ofNat_bound c.hab0 (by decide)
      iFrame!
    have hdk_r (o : Nat) (ho : o + 8 ≤ 24) : readSlice uc104 o 8 = readSlice dk24 o 8 := by
      dsimp only [uc104]; simp only [List.append_assoc]; rw [readSlice_append_left (by omega)]
    have hct_r (o : Nat) (ho : o + 8 ≤ 24) : readSlice uc104 (24 + o) 8 = readSlice ct24 o 8 := by
      dsimp only [uc104]
      rw [List.append_assoc, List.append_assoc, readSlice_append_right (by omega), hdk24,
        show 24 + o - 24 = o by omega, readSlice_append_left (by omega)]
    have ha_r (o : Nat) (ho : o + 8 ≤ 48) : readSlice uc104 (48 + o) 8 = readSlice a48 o 8 := by
      dsimp only [uc104]
      rw [readSlice_append_left (by simp [hdk24, hct24, ha48]; omega),
        readSlice_append_right (by simp [hdk24, hct24]),
        show (dk24 ++ ct24).length = 48 by simp [hdk24, hct24], show 48 + o - 48 = o by omega]
    iCombine hdkP hctP haP hepoch as hall; simp only [sepConj_assoc]; rw [hmerg]
    cases hau : u.auth with
    | none =>
      simp only [OptAuthFlatSpec, hau] at haSpec; rcases haSpec with ⟨hw48, rfl⟩
      iExists uc104; iExists (IteBuf m bDk u.dk cDk ∗ IteBuf m bCt u.ct1 cCt); iSplitL []
      · iPureIntro; dsimp only [Arm4UcSpec]; simp only [huc, hau]
        refine ⟨h104, cDk, cCt, bDk, bCt, vdk, vct,
          by rw [hdk_r 0 (by decide)]; exact hdk0, by rw [hdk_r 8 (by decide)]; exact hdk8,
          by rw [hct_r 0 (by decide)]; exact hct0, by rw [hct_r 8 (by decide)]; exact hct8,
          ?_, by rw [ha_r 0 (by decide)]; exact hw48, rfl⟩
        iStart as [hp hb]; iApply (hrepack); iFrame!
      · iFrame!
    | some a =>
      simp only [OptAuthFlatSpec, hau] at haSpec
      rcases haSpec with ⟨cRk, cMk, bRk, bMk, vrk, vmk, hrc, hrb, _, hmc, hmb, _, rfl⟩
      iExists uc104
      iExists ((IteBuf m bRk a.rootKey cRk ∗ IteBuf m bMk a.macKey cMk) ∗
        IteBuf m bDk u.dk cDk ∗ IteBuf m bCt u.ct1 cCt)
      iSplitL []
      · iPureIntro; dsimp only [Arm4UcSpec]; simp only [huc, hau]
        exact ⟨h104, cDk, cCt, bDk, bCt, vdk, vct,
          by rw [hdk_r 0 (by decide)]; exact hdk0, by rw [hdk_r 8 (by decide)]; exact hdk8,
          by rw [hct_r 0 (by decide)]; exact hct0, by rw [hct_r 8 (by decide)]; exact hct8,
          hrepack, cRk, cMk, bRk, bMk, vrk, vmk,
          by rw [ha_r 0 (by decide)]; exact hrc, by rw [ha_r 8 (by decide)]; exact hrb,
          by rw [ha_r 24 (by decide)]; exact hmc, by rw [ha_r 32 (by decide)]; exact hmb, rfl⟩
      · iFrame!

private theorem arm4_b104_check (v : V1State.Chunked.EkSentCt1Received)
    (uc104 dSrc32 : List (BitVec 8)) (dCap : BitVec 64) (ucHeap : SepProp)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ CodeAtomLoaded ekSentCt1RecvFromPbAtom pl)
    (hpb : c.pb.innerState = some (.ekSentCt1Received v))
    (hmax : V1StateAuthMaxOk c.pb ∨ c.physAvail ≤ MAX_MALLOC_REQ)
    (hpa_ge : statesFromPbPhysNeed c.deps c.pb ≤ c.physAvail)
    (hsa_ge : statesFromPbSlotsNeed c.deps c.pb ≤ c.slotsAvail)
    (h104 : uc104.length = 104) (hd32 : dSrc32.length = 32)
    (hucSpec : Arm4UcSpec c.a0 m v uc104 ucHeap)
    (hdecOk : match v.receivingCt2 with | none => True | some d => d.ptsNeeded = 0x50#32) :
    (ctx ∗ ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 8 ∗
      ptsTo (c.pbPtr + 8#64) .full uc104 ∗ ptsToUninit (c.pbPtr + 0x70#64) 0x70 ∗
      m.Heap c.physAvail c.slotsAvail ∗ ucHeap ∗
      OptDecHeap m.Block v.receivingCt2 dCap dSrc32 ∗ ptsToUninit c.a0 2312 ∗
      ptsTo c.a1 .full (leBytes64 (word64OfBytesLE (readSlice dSrc32 0 8) 0))) ⊢
      c.wp 104 [.i64 (word64OfBytesLE (readSlice uc104 0 8) 0),
        .v128 (word128OfBytesLE (readSlice uc104 64 16) 0), .i64 c.pbPtr,
        .i64 (word64OfBytesLE (readSlice uc104 56 8) 0),
        .v128 (word128OfBytesLE (readSlice uc104 40 16) 0),
        .i64 (word64OfBytesLE (readSlice uc104 32 8) 0),
        .i64 (word64OfBytesLE (readSlice uc104 80 8) 0),
        .i64 (word64OfBytesLE (readSlice uc104 8 8) 0),
        .v128 (word128OfBytesLE (readSlice uc104 16 16) 0), .i64 dCap, .i64 c.sretPtr,
        .i64 (word64OfBytesLE (readSlice dSrc32 8 8) 0),
        .v128 (BitVec.zeroExtend 128 (word64OfBytesLE (readSlice dSrc32 16 8) 0)),
        .i64 (word64OfBytesLE (readSlice dSrc32 24 8) 0)] := by
  v2_unfold; iStart as [#hctx hsretU hpb0 huc104P hpb70 hheap hucH hdecH ha0 ha1]
  v2_step_br spqrStatesFromPb_ir_104
  dsimp only [Arm4UcSpec] at hucSpec
  cases huc_c : v.uc with
  | none =>
    simp only [huc_c] at hucSpec; rcases hucSpec with ⟨hw0, hucEq⟩; rw [hucEq, hw0]; wp_br_t
    v2_step_jmp spqrStatesFromPb_ir_172
    v2_step_br spqrStatesFromPb_ir_173
    v2_reclaim [hpb0 huc104P hpb70] => hpbAll
    v2_reclaim [ha1] => ha1u
    have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
      cases hdec_c : v.receivingCt2 with
      | none =>
        simp [States.from_pb, hpb,
          CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.from_pb,
          hdec_c, huc_c, Bind.bind, Except.bind, Functor.map, Except.map]
      | some d =>
        simp only [hdec_c] at hdecOk
        simp [States.from_pb, hpb,
          CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.from_pb,
          hdec_c, hdecOk, CIPHERTEXT2_SIZE, AUTHENTICATOR_MACSIZE, huc_c,
          Bind.bind, Except.bind, Functor.map, Except.map]
    cases hdec_c : v.receivingCt2 with
    | none =>
      dsimp only [OptDecHeap, hdec_c]; iDestruct hdecH as %hdNone; rw [hdNone]; wp_br_t
      iApply (arm4_err_181_sd c _ _ 0#64 c.physAvail c.slotsAvail
        ⟨herr_pb, Nat.sub_le _ _, Nat.sub_le _ _⟩ rfl); v2_frame!
    | some d =>
      iDestruct (unpack_optDecHeap_some m d dCap dSrc32) with [hdecH] as ⟨%capD, %bufD, %hdP, hnest⟩
      rcases hdP with ⟨hc59, hleD, hneD, rfl, hd0, hd8, _, _⟩
      wp_br_false (addPState_eq_false_of_lt63 (by omega)); rw [hd0, hd8]
      iApply (arm4_drop_pts_174 c d capD bufD _ _ 0#64 .stateDecode emp c.physAvail c.slotsAvail
        ⟨herr_pb, Nat.sub_le _ _, Nat.sub_le _ _⟩ hleD hc59 hneD
        (Entails.trans (sepConj_mono_right _ (sepConj_mono_right _ (Entails.of_eq (sepConj_emp _))))
          (pack_err_3u64_sd_p c.sretPtr 0#64 _ _ c.hsret rfl)))
      v2_frame!
  | some u =>
    simp only [huc_c] at hucSpec
    rcases hucSpec with ⟨cDk, cCt, bDk, bCt, vdk, vct, hw0, hw8, hw24, hw32, hrepUc, _⟩
    rw [hw0]; wp_br_false (addPState_eq_false_of_lt63 vdk.hc63); rw [← hw0]
    have hsp104 : ptsTo (c.pbPtr + 8#64) .full uc104 =
        (ptsTo (c.pbPtr + 8#64) .full (uc104.take 88) ∗
         ptsTo (c.pbPtr + 0x60#64) .full (readSlice uc104 88 16)) := by
      have h := List.take_append_drop 88 uc104
      rw [show uc104.drop 88 = readSlice uc104 88 16 by
        unfold readSlice; rw [List.take_of_length_le (by simp [List.length_drop, h104])]] at h
      conv_lhs => rw [← h]
      rw [ptsTo_append (by simp [List.length_take, readSlice_length (by omega : 88 + 16 ≤ uc104.length), h104]),
        show (uc104.take 88).length = 88 by simp [h104], BitVec.add_assoc]; rfl
    rw [hsp104]; iDestruct huc104P as [huc88 huc16]
    have h88_len : (uc104.take 88).length = 88 := by simp [h104]
    v2_reclaim [hpb0 huc88] => hpb0_96
    have hauthMax : OptAuthMaxOk u.auth ∨ c.physAvail ≤ MAX_MALLOC_REQ :=
      hmax.imp (fun h => by simpa [V1StateAuthMaxOk, hpb, huc_c] using h) id
    v2_split_u ha0, c.a0, [1400, 8, 8, 16, 8, 16, 8, 16, 8, 16, 392, 104, 312] =>
      [hg0 [h1400 [h1408 [h1416 [h1432 [h1440 [h1456 [h1464 [h1480 [h1488
        [hg1504 [h1896 hg2000]]]]]]]]]]]]
    v2_auto_ops spqrStatesFromPb_ir_105
    v2_reclaim [hpb0_96 huc16 hpb70] => hpbAll
    iCombine h1400 h1408 h1416 h1432 h1440 h1456 h1464 h1480 h1488 as h1400_raw
    have h1400_m := arm4_merge_uc104 (c.a0 + 1400#64) uc104 h104
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at h1400_m
    iDestruct (h1400_m) with [h1400_raw] as h1400P
    iDestruct (hrepUc) with [h1400P hucH] as hucPB
    have hneedP : statesFromPbPhysNeed c.deps c.pb =
        optCallAuthPhys c.deps u.auth + optDecPhys c.deps v.receivingCt2 := by
      simp [statesFromPbPhysNeed, hpb, huc_c]
    have hneedS : statesFromPbSlotsNeed c.deps c.pb =
        optCallAuthSlots c.deps u.auth + optDecSlots c.deps v.receivingCt2 := by
      simp [statesFromPbSlotsNeed, hpb, huc_c]
    have hpn_uc : ekSentCt1RecvFromPbPhysNeed c.deps u ≤ c.physAvail := by
      cases hau : u.auth <;> simp [ekSentCt1RecvFromPbPhysNeed, optCallAuthPhys, hau] at hneedP ⊢; omega
    have hsn_uc : ekSentCt1RecvFromPbSlotsNeed c.deps u ≤ c.slotsAvail := by
      cases hau : u.auth <;> simp [ekSentCt1RecvFromPbSlotsNeed, optCallAuthSlots, hau] at hneedS ⊢; omega
    iDestruct (ekSentCt1RecvFromPbV2_fnSpecAt c.deps hpl hcode (c.a0 + 1896#64) (c.a0 + 1400#64) u
      c.physAvail c.slotsAvail hauthMax) with [#hctx] as #hcallUc
    wp_call; dsimp only [ekSentCt1RecvFromPbV2Spec, CallSpec.fn2_void, CallSpec.a64, AbiVal.as64]
    v2_splitL [h1896 hucPB hheap]
    · iSplitL []; · iPureIntro; exact ⟨rfl, rfl, add_ofNat_bound c.hab0 (by decide),
        add_ofNat_bound c.hab0 (by decide), hpn_uc, hsn_uc⟩
      iFrame!
    iIntros ⟨%pa1, %sa1, %hpa1, hucRes, h1400u, hheap⟩
    v2_reclaim [hg0 h1400u hg1504] => hg0_1896
    cases huc_res : EkSentCt1Received.from_pb (spqrAuthApi F) u with
    | error e =>
      cases e with
      | panic p =>
        dsimp only [StatesDefs.EkSentCt1ReceivedResultOwn, huc_res]
        iDestruct hucRes as %hfalse; exact False.elim hfalse
      | err err =>
        dsimp only [StatesDefs.EkSentCt1ReceivedResultOwn, huc_res]
        iDestruct hucRes as ⟨%tail72, %ht72, hneg1, herrOwn, htailP⟩
        have ht72_len : tail72.length = 72 := ht72.2
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
        iDestruct (unpack_spqrErr_3u64_v2 (c.a0 + 1904#64) err) with [herrOwn] as
          ⟨%w0e, %w1e, %w2e, he0, he1, he2, hwit⟩
        dsimp only [ptsToU64]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
        v2_auto_steps; v2_term spqrStatesFromPb_ir_105; wp_br_t
        v2_reclaim [hg0_1896 hneg1 he0 he1 he2 htailP hg2000] => ha0
        v2_step_br spqrStatesFromPb_ir_173
        v2_reclaim [ha1] => ha1u
        have hpa_ok : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa1 := by
          cases hau : u.auth <;>
            simp [ekSentCt1RecvFromPbPhysNeed, optCallAuthPhys, hau] at hneedP hpa1 ⊢ <;> omega
        have hsa_ok : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa1 := by
          cases hau : u.auth <;>
            simp [ekSentCt1RecvFromPbSlotsNeed, optCallAuthSlots, hau] at hneedS hpa1 ⊢ <;> omega
        have hpackE : Arm4ErrPack c.sretPtr w1e w2e w0e err (SpqrErrWitness w0e w1e w2e err) := by
          iStart as [a [b [d hw]]]
          have hp := pack_spqrErr_3u64 (c.sretPtr + 8#64) w0e w1e w2e err
            (add_ofNat_bound c.hsret (by decide))
          simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at hp
          iApply (hp); iFrame!
        cases hdec : v.receivingCt2 with
        | none =>
          dsimp only [OptDecHeap, hdec]; iDestruct hdecH as %hdNone; rw [hdNone]; wp_br_t
          have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err err) := by
            simp [States.from_pb, hpb,
              CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.from_pb,
              hdec, huc_c, huc_res, Bind.bind, Except.bind, Functor.map, Except.map]
          iApply (arm4_err_181 c w1e w2e w0e err _ pa1 sa1 ⟨herr_pb, hpa_ok, hsa_ok⟩ hpackE); v2_frame!
        | some d =>
          simp only [hdec] at hdecOk
          iDestruct (unpack_optDecHeap_some m d dCap dSrc32) with [hdecH] as ⟨%capD, %bufD, %hdP, hnest⟩
          rcases hdP with ⟨hc59, hleD, hneD, rfl, hd0, hd8, _, _⟩
          have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err err) := by
            simp [States.from_pb, hpb,
              CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.from_pb,
              hdec, hdecOk, CIPHERTEXT2_SIZE, AUTHENTICATOR_MACSIZE, huc_c, huc_res,
              Bind.bind, Except.bind, Functor.map, Except.map]
          wp_br_false (addPState_eq_false_of_lt63 (by omega)); rw [hd0, hd8]
          iApply (arm4_drop_pts_174 c d capD bufD w1e w2e w0e err _ pa1 sa1
            ⟨herr_pb, hpa_ok, hsa_ok⟩ hleD hc59 hneD hpackE); v2_frame!
    | ok uc =>
      dsimp only [StatesDefs.EkSentCt1ReceivedResultOwn, huc_res]
      iDestruct (unpack_ekSentUcOwn_v2 m (c.a0 + 1896#64) uc) with [hucRes] as ⟨%up,
        h1896, h1904, h1912, h1920, h1928, h1936, h1944, h1952, h1960, h1968, h1976, h1984, h1992, hucLive⟩
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      v2_auto_steps; v2_term spqrStatesFromPb_ir_105
      wp_br_false (addPState_eq_false_of_lt63 up.rk63)
      v2_step_br spqrStatesFromPb_ir_106
      cases hdec : v.receivingCt2 with
      | none =>
        dsimp only [OptDecHeap, hdec]; iDestruct hdecH as %hdNone; rw [hdNone]; wp_br_t
        simp only [hdec] at hneedP hneedS
        have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
          simp [States.from_pb, hpb,
            CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.from_pb,
            hdec, huc_c, huc_res, decoderFromPbStateDecode, Bind.bind, Except.bind, Functor.map, Except.map]
        iMod (up.reclaimHeaps) with [hucLive] as hucDrop
        v2_reclaim [ha1] => ha1u
        v2_reclaim [hg0_1896 h1896 h1904 h1912 h1920 h1928 h1936 h1944 h1952 h1960 h1968 h1976 h1984 h1992 hg2000] => ha0
        have hpa_ok : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa1 := by
          cases hau : u.auth <;>
            simp [ekSentCt1RecvFromPbPhysNeed, optDecPhys, optCallAuthPhys, hau] at hneedP hpa1 ⊢ <;> omega
        have hsa_ok : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa1 := by
          cases hau : u.auth <;>
            simp [ekSentCt1RecvFromPbSlotsNeed, optDecSlots, optCallAuthSlots, hau] at hneedS hpa1 ⊢ <;> omega
        iApply (arm4_err_304 c uc up _ pa1 sa1 ⟨herr_pb, hpa_ok, hsa_ok⟩); v2_frame!
      | some d =>
        simp only [hdec] at hdecOk hneedP hneedS
        iDestruct (unpack_optDecHeap_some m d dCap dSrc32) with [hdecH] as ⟨%capD, %bufD, %hdP, hnest⟩
        rcases hdP with ⟨hc59, hleD, hneD, rfl, hd0, hd8, _, ht25⟩
        wp_br_false (addPState_eq_false_of_lt63 (by omega))
        iDestruct (v2_pack_optDecHeap_some m d capD bufD dSrc32 hc59 ht25) with [hnest] as hdecOptP
        have hpn_dec : c.deps.decPhysNeed (pbToProtoPolyDecoder d) ≤ pa1 := by
          cases hau : u.auth <;>
            simp [ekSentCt1RecvFromPbPhysNeed, optDecPhys, optCallAuthPhys, hau] at hneedP hpa1 ⊢ <;> omega
        have hsn_dec : c.deps.decSlotsNeed (pbToProtoPolyDecoder d) ≤ sa1 := by
          cases hau : u.auth <;>
            simp [ekSentCt1RecvFromPbSlotsNeed, optDecSlots, optCallAuthSlots, hau] at hneedS hpa1 ⊢ <;> omega
        have hpa_sub : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤
            pa1 - c.deps.decPhysNeed (pbToProtoPolyDecoder d) := by
          cases hau : u.auth <;>
            simp [ekSentCt1RecvFromPbPhysNeed, optDecPhys, optCallAuthPhys, hau] at hneedP hpa1 ⊢ <;> omega
        have hsa_sub : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤
            sa1 - c.deps.decSlotsNeed (pbToProtoPolyDecoder d) := by
          cases hau : u.auth <;>
            simp [ekSentCt1RecvFromPbSlotsNeed, optDecSlots, optCallAuthSlots, hau] at hneedS hpa1 ⊢ <;> omega
        v2_split_u hg0_1896, c.a0,
          [40, 16, 8, 8, 16, 8, 8, 16, 16, 8, 8, 16, 8, 40, 8, 16, 8, 656, 8, 8, 8, 8, 8, 952] =>
          [hg0 [h40u [hg56 [h64u [h72_16 [hg88 [h96u [hg104 [h120_16 [hg136 [h144u [hg152 [h168u [hg176
            [h216u [hg224 [h240u [hg248 [h904u [h912u [h920u [h928u [h936u hg944]]]]]]]]]]]]]]]]]]]]]]]
        v2_auto_ops spqrStatesFromPb_ir_107
        try simp only [Nat.reduceAdd]
        v2_reclaim [h1896 h1904 h1912 h1920 h1928 h1936 h1944 h1952 h1960 h1968 h1976 h1984 h1992 hg2000] => h1896_416
        v2_reclaim [ha1] => ha1u
        v2_split_uo h1896_416, c.a0, 1896, [400, 16] => [h1896_400 hg2296]
        rw [show ∀ (x y : BitVec 64), (BitVec.zeroExtend 128 x &&& 18446744073709551615#128 |||
            BitVec.zeroExtend 128 y <<< 64).truncate 64 = x from fun x y => by
          have hm : (18446744073709551615#128) = BitVec.zeroExtend 128 (BitVec.allOnes 64) := by decide
          rw [hm]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]]
        rw [show ∀ x : BitVec 64, (BitVec.zeroExtend 128 x).truncate 64 = x from fun x => by
          apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]]
        iCombine h912u h920u h928u h936u as h912_raw
        have h912_m := arm46_merge_4u64 (c.a0 + 912#64) _ _ _ _ dSrc32 (arm46_src32_eq dSrc32 hd32)
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at h912_m
        iDestruct (h912_m) with [h912_raw] as h912P
        have hrepDec := repack_optPolyDec_some m.Block (c.a0 + 904#64) d (BitVec.ofNat 64 capD) dSrc32
          (add_ofNat_bound c.hab0 (by decide)) hd32
        dsimp only [ptsToU64] at hrepDec
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hrepDec
        iDestruct (hrepDec) with [h904u h912P hdecOptP] as hdec904
        obtain ⟨decRes, hdecRes⟩ := polyDecoderFromPb_isOk (pbToProtoPolyDecoder d)
        iDestruct (polyDecFromPbV2_fnSpecAt c.deps (c.a0 + 1896#64) (c.a0 + 904#64)
          (pbToProtoPolyDecoder d) decRes pa1 sa1) with [#hctx] as #hcallDec
        wp_call; dsimp only [polyDecFromPbV2Spec, CallSpec.fn2_void, CallSpec.a64, AbiVal.as64]
        v2_splitL [h1896_400 hdec904 hheap]
        · iSplitL []; · iPureIntro; exact ⟨rfl, rfl, hdecRes, add_ofNat_bound c.hab0 (by decide),
            add_ofNat_bound c.hab0 (by decide), hpn_dec, hsn_dec⟩
          iFrame!
        iIntros ⟨%pa2, %sa2, %hpa2, hdecOut, h904_40, hheap⟩
        have hpa2_ok : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa2 := by omega
        have hsa2_ok : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa2 := by omega
        cases decRes with
        | error errP =>
          dsimp only [PolyDecoderFromPbOutOwn]
          iDestruct hdecOut as [%_hb400 [hneg1 [herrB herrRest]]]; dsimp only [ptsToU64, AtomSep.ptsToU8]
          v2_auto_steps; v2_term spqrStatesFromPb_ir_107; wp_br_t
          iMod (up.reclaimHeaps) with [hucLive] as hucDrop
          simp only [Nat.reduceAdd, Nat.reduceSub]
          v2_reclaim [hg0 h40u hg56 h64u] => hg0_72
          v2_reclaim [hg224 h240u hg248 h904_40 hg944 hneg1 herrB herrRest hg2296] => hg224_all
          have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
            simp [States.from_pb, hpb,
              CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.from_pb,
              hdec, hdecOk, CIPHERTEXT2_SIZE, AUTHENTICATOR_MACSIZE, huc_c, huc_res,
              decoderFromPbStateDecode, spqrPolyApi, hdecRes, StatesResult.ofPanic, Except.mapError,
              Bind.bind, Except.bind, Functor.map, Except.map]
          iApply (arm4_err_354 c uc up _
            (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice (leBytes64 (BitVec.ofNat 64 uc.ct1.length)) 0 1).headD 0#8)))
            (BitVec.ofNat 64 uc.dk.length) pa2 sa2 ⟨herr_pb, hpa2_ok, hsa2_ok⟩)
          v2_frame!
        | ok dec =>
          iDestruct (unpack_polyDecFromPb_ok m (c.a0 + 1896#64) dec) with [hdecOut] as
            ⟨%cap0, %mid376, %wDone, %hdecP, hcap0P, hmidP, hptsP, hdoneP, hcore⟩
          rcases hdecP with ⟨hcap0_63, hmid_len, hwDone⟩; dsimp only [ptsToU64]
          v2_auto_steps; v2_term spqrStatesFromPb_ir_107
          wp_br_false (addPState_eq_false_of_lt63 hcap0_63)
          simp only [Nat.reduceAdd]
          have hm := v2_polyDec_merge_400 (c.a0 + 1896#64) cap0 mid376 dec.ptsNeeded wDone hmid_len
          dsimp only [ptsToU64] at hm
          simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hm
          iCombine hptsP hdoneP as hdec_t1; iCombine hmidP hdec_t1 as hdec_t2
          iCombine hcap0P hdec_t2 as hdec400_raw
          iDestruct (hm) with [hdec400_raw] as hdec400
          v2_reclaim [hg248 h904_40 hg944] => hg248_all
          have hres_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb =
              .ok (.ekSentCt1Received { uc := uc, receiving_ct2 := dec }) := by
            simp [States.from_pb, hpb,
              CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.from_pb,
              hdec, hdecOk, CIPHERTEXT2_SIZE, AUTHENTICATOR_MACSIZE, huc_c, huc_res,
              decoderFromPbStateDecode, spqrPolyApi, hdecRes, StatesResult.ofPanic, Except.mapError,
              Bind.bind, Except.bind, Functor.map, Except.map]
          rw [show (readSlice (leBytes64 (BitVec.ofNat 64 uc.ct1.length)) 0 1).headD 0#8 =
            (leBytes64 (BitVec.ofNat 64 uc.ct1.length)).headD 0#8 by unfold readSlice leBytes64; rfl]
          iApply (arm4_ok_108 c uc up dec cap0 mid376 wDone _ _ _ pa2 sa2 hres_pb hmid_len hwDone
            (reassemble_u64_1_4_2_1_v2 _) hpa2_ok hsa2_ok)
          v2_frame!

end Arm4

/-- Top-level V2 theorem for Arm 4 (`EkSentCt1Received`, entry block `B8`). -/
theorem wp_arm4_ekSentCt1Received {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (allocaBase : Nat → BitVec 64) (pbPtr sretPtr : BitVec 64)
    (pb : V1State) (physAvail slotsAvail : Nat) (v : V1State.Chunked.EkSentCt1Received)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ CodeAtomLoaded ekSentCt1RecvFromPbAtom pl)
    (hab : AllocaBaseBoundsOk spqrStatesFromPbIR.allocas allocaBase)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hpb : pb.innerState = some (.ekSentCt1Received v))
    (hmax : V1StateAuthMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hpa_ge : statesFromPbPhysNeed deps pb ≤ physAvail)
    (hsa_ge : statesFromPbSlotsNeed deps pb ≤ slotsAvail) :
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗
      ptsToUninit pbPtr 8 ∗ ChunkedEkSentCt1ReceivedPBOwn m.Block (pbPtr + 8#64) .full v ∗
      ptsToUninit (pbPtr + 0x98#64) 0x48 ∗
      m.Heap physAvail slotsAvail ∗
      ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 8 [.i64 pbPtr, .i64 sretPtr] := by
  let c : @StatesV2Ctx F onExit pl ctx m :=
    ⟨deps, allocaBase, pbPtr, sretPtr, pb, physAvail, slotsAvail, hab, hsret⟩
  iStart as [#hctx hsretU hpb0 hchunk hpbHi hheap ha0 ha1]
  dsimp only [ChunkedEkSentCt1ReceivedPBOwn]; iDestruct hchunk as [%_hchunkB [hucOwn hdecOwn]]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  iDestruct (unpack_optPolyDecPB m.Block (pbPtr + 0x70#64) v.receivingCt2) with [hdecOwn] as
    ⟨%dCap, %dSrc32, %hd32P, hdCapP, hdSrcP, hdecH⟩
  have hd32 : dSrc32.length = 32 := hd32P.2
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  iDestruct (arm4_flatten_uc c v) with [hucOwn] as ⟨%uc104, %ucHeap, %hucP, huc104P, hucH⟩
  rcases hucP with ⟨h104, hucSpec⟩
  set d40 := leBytes64 dCap ++ dSrc32
  have hd40_len : d40.length = 40 := by simp [d40, hd32]
  have hd40_m : (ptsTo (pbPtr + 0x70#64) .full (leBytes64 dCap) ∗
      ptsTo (pbPtr + 0x78#64) .full dSrc32) = ptsTo (pbPtr + 0x70#64) .full d40 :=
    merge_pts_off (base := pbPtr) (o1 := 0x70) (o2 := 0x78) (n1 := 8) (n2 := 32)
      (leBytes64 dCap) dSrc32 (leBytes64_length _) hd32
  dsimp only [ptsToU64]; iCombine hdCapP hdSrcP as hd40P; rw [hd40_m]; dsimp only [c]
  v2_step_br spqrStatesFromPb_ir_8
  have hrd0 : word64OfBytesLE (readSlice d40 0 8) 0 = dCap := word64_readSlice_0_leBytes64 dCap dSrc32
  have hrd (o n : Nat) (ho : o + n ≤ 32) : readSlice d40 (8 + o) n = readSlice dSrc32 o n := by
    dsimp only [d40]; rw [readSlice_append_right (by simp), leBytes64_length, show 8 + o - 8 = o by omega]
  rw [hrd0, hrd 0 8 (by decide), hrd 8 8 (by decide), hrd 16 8 (by decide), hrd 24 8 (by decide)]
  cases hdec_c : v.receivingCt2 with
  | none =>
    dsimp only [OptDecHeap, hdec_c]; iDestruct hdecH as %hdNone; rw [hdNone]; wp_br_t
    v2_reclaim [hd40P hpbHi] => hpb70
    iApply (arm4_b104_check c v uc104 dSrc32 vecNoneNicheWord ucHeap hpl hcode hpb hmax
      hpa_ge hsa_ge h104 hd32 hucSpec (by simp [hdec_c]))
    v2_frame!; rw [hdec_c]; dsimp only [OptDecHeap]; iPureIntro; rfl
  | some d =>
    iDestruct (unpack_optDecHeap_some m d dCap dSrc32) with [hdecH] as ⟨%capD, %bufD, %hdP, hnest⟩
    rcases hdP with ⟨hc59, hleD, hneD, rfl, hd0, hd8_base, hd16, ht25⟩
    wp_br_false (addPState_eq_false_of_lt63 (by omega))
    v2_step_br spqrStatesFromPb_ir_9
    have hpts_ld : word32OfBytesLE (readSlice d40 24 4) 0 = d.ptsNeeded := by
      rw [hrd 16 4 (by decide), hd16]; exact AtomSep.Pure.word32OfBytesLE_leBytes32 d.ptsNeeded
    v2_reclaim [hd40P hpbHi] => hpb70
    by_cases h50 : d.ptsNeeded = 0x50#32
    · rw [hpts_ld, h50]; wp_br_t
      iDestruct (v2_pack_optDecHeap_some m d capD bufD dSrc32 hc59 ht25) with [hnest] as hdecO
      iApply (arm4_b104_check c v uc104 dSrc32 (BitVec.ofNat 64 capD) ucHeap hpl hcode hpb hmax
        hpa_ge hsa_ge h104 hd32 hucSpec (by simp [hdec_c, h50]))
      rw [hdec_c]; v2_frame!
    · rw [hpts_ld]; wp_br_false (subPState32_eq_false h50)
      have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .msgDecode) := by
        have h50_nat : d.ptsNeeded.toNat ≠ 80 := fun h => h50 (BitVec.eq_of_toNat_eq h)
        simp [States.from_pb, hpb,
          CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.EkSentCt1Received.from_pb,
          hdec_c, h50_nat, CIPHERTEXT2_SIZE, AUTHENTICATOR_MACSIZE,
          Bind.bind, Except.bind, Functor.map, Except.map]
      dsimp only [Arm4UcSpec] at hucSpec
      have hB20 : ∀ (x22' x24' : BitVec 64), (c.base physAvail slotsAvail ∗ ptsToUninit (allocaBase 0) 2312 ∗
          ptsTo (allocaBase 1) .full (leBytes64 (word64OfBytesLE (readSlice dSrc32 0 8) 0)) ∗
          IteNestedBuf m bufD d.pts capD) ⊢
          c.wp 20 [.i64 (word64OfBytesLE (readSlice dSrc32 8 8) 0), .i64 (BitVec.ofNat 64 capD),
            .i64 sretPtr, .i64 x22', .i64 x24'] := by
        intro x22' x24'; dsimp only [c]; v2_unfold; iStart as [[#hctx [hsretU [hpbAll hheap]]] ha0 ha1 hnest]
        v2_step_jmp spqrStatesFromPb_ir_20; v2_reclaim [ha1] => ha1u
        rw [hd0, hd8_base, show BitVec.zeroExtend 64 2#32 = 2#64 from rfl]
        iApply (arm4_drop_pts_174 c d capD bufD x22' x24' 2#64 .msgDecode emp physAvail slotsAvail
          ⟨herr_pb, Nat.sub_le _ _, Nat.sub_le _ _⟩ hleD hc59 hneD
          (by iStart as [a [b [e _]]]; iApply (pack_err_3u64_md_p sretPtr 2#64 x22' x24' hsret rfl); iFrame!))
        v2_frame!
      v2_step_br spqrStatesFromPb_ir_10
      cases huc_c : v.uc with
      | none =>
        simp only [huc_c] at hucSpec; rcases hucSpec with ⟨hw0, rfl⟩; rw [hw0]; wp_br_t
        v2_reclaim [hpb0 huc104P hpb70] => hpbAll
        iApply (hB20 _ _); dsimp only [c]; v2_frame!
      | some u =>
        simp only [huc_c] at hucSpec
        rcases hucSpec with ⟨cDk, cCt, bDk, bCt, vdk, vct, hw0, hw8, hw24, hw32, _, hauSpec⟩
        rw [hw0]; wp_br_false (addPState_eq_false_of_lt63 vdk.hc63); rw [← hw0]
        v2_step_br spqrStatesFromPb_ir_11
        have hB16 : ∀ (x24' : BitVec 64), (c.base physAvail slotsAvail ∗ ptsToUninit (allocaBase 0) 2312 ∗
            ptsTo (allocaBase 1) .full (leBytes64 (word64OfBytesLE (readSlice dSrc32 0 8) 0)) ∗
            IteNestedBuf m bufD d.pts capD ∗ IteBuf m bDk u.dk cDk ∗ IteBuf m bCt u.ct1 cCt) ⊢
            c.wp 16 [.i64 (BitVec.ofNat 64 cDk), .i64 (BitVec.ofNat 64 cCt), .i64 bDk, .i64 bCt,
              .i64 (word64OfBytesLE (readSlice dSrc32 8 8) 0), .i64 (BitVec.ofNat 64 capD),
              .i64 sretPtr, .i64 x24'] := by
          intro x24'; v2_unfold; iStart as [[#hctx [hsretU [hpbAll hheap]]] ha0 ha1 hnest hdk hct]
          have hB18 : (c.base physAvail slotsAvail ∗ ptsToUninit (allocaBase 0) 2312 ∗
              ptsTo (allocaBase 1) .full (leBytes64 (word64OfBytesLE (readSlice dSrc32 0 8) 0)) ∗
              IteNestedBuf m bufD d.pts capD ∗ IteBuf m bCt u.ct1 cCt) ⊢
              c.wp 18 [.i64 (BitVec.ofNat 64 cCt), .i64 bCt,
                .i64 (word64OfBytesLE (readSlice dSrc32 8 8) 0), .i64 (BitVec.ofNat 64 capD),
                .i64 sretPtr, .i64 x24'] := by
            v2_unfold; iStart as [[#hctx [hsretU [hpbAll hheap]]] ha0 ha1 hnest hct]
            v2_step_br spqrStatesFromPb_ir_18
            v2_opt_dealloc_ite hctx, deps, m, bCt, u.ct1, cCt, vct, physAvail, slotsAvail,
              hct, hheap, spqrStatesFromPb_ir_19 => (iApply (hB20 _ _); dsimp only [c]; v2_frame!)
          v2_step_br spqrStatesFromPb_ir_16
          v2_opt_dealloc_ite hctx, deps, m, bDk, u.dk, cDk, vdk, physAvail, slotsAvail,
            hdk, hheap, spqrStatesFromPb_ir_17 => (iApply (hB18); dsimp only [c]; v2_frame!)
        cases hau : u.auth with
        | none =>
          simp only [hau] at hauSpec; rcases hauSpec with ⟨hw48, rfl⟩; rw [hw48]; wp_br_t
          v2_reclaim [hpb0 huc104P hpb70] => hpbAll
          rw [hw0, hw8, hw24, hw32]; iApply (hB16 _); dsimp only [c]; v2_frame!
        | some a =>
          simp only [hau] at hauSpec
          rcases hauSpec with ⟨cRk, cMk, bRk, bMk, vrk, vmk, hw48, hw56, hw72, hw80, rfl⟩
          rw [hw48]; wp_br_false (addPState_eq_false_of_lt63 vrk.hc63); rw [← hw48]
          v2_step_br spqrStatesFromPb_ir_12
          v2_reclaim [hpb0 huc104P hpb70] => hpbAll
          rw [hw0, hw8, hw24, hw32, hw48, hw56, hw72, hw80]
          iDestruct hucH as [[hrk hmk] [hdk hct]]
          have hB14 : (c.base physAvail slotsAvail ∗ ptsToUninit (allocaBase 0) 2312 ∗
              ptsTo (allocaBase 1) .full (leBytes64 (word64OfBytesLE (readSlice dSrc32 0 8) 0)) ∗
              IteNestedBuf m bufD d.pts capD ∗ IteBuf m bMk a.macKey cMk ∗
              IteBuf m bDk u.dk cDk ∗ IteBuf m bCt u.ct1 cCt) ⊢
              c.wp 14 [.i64 (BitVec.ofNat 64 cMk), .i64 (BitVec.ofNat 64 cDk), .i64 bMk,
                .i64 (BitVec.ofNat 64 cCt), .i64 bDk, .i64 bCt,
                .i64 (word64OfBytesLE (readSlice dSrc32 8 8) 0), .i64 (BitVec.ofNat 64 capD),
                .i64 sretPtr] := by
            v2_unfold; iStart as [[#hctx [hsretU [hpbAll hheap]]] ha0 ha1 hnest hmk hdk hct]
            v2_step_br spqrStatesFromPb_ir_14
            v2_opt_dealloc_ite hctx, deps, m, bMk, a.macKey, cMk, vmk, physAvail, slotsAvail,
              hmk, hheap, spqrStatesFromPb_ir_15 => (iApply (hB16 _); dsimp only [c]; v2_frame!)
          v2_opt_dealloc_ite hctx, deps, m, bRk, a.rootKey, cRk, vrk, physAvail, slotsAvail,
            hrk, hheap, spqrStatesFromPb_ir_13 => (iApply (hB14); dsimp only [c]; v2_frame!)

/-! ## 2. Arm 6: `HeaderReceived` (`B63`, 58 blocks) -/

section Arm6

variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  (c : @StatesV2Ctx F onExit pl ctx m)

private abbrev Arm6ErrPack (sretPtr x25 x28 : BitVec 64) (err : Error) : Prop :=
  ∀ wf8, (ptsTo (sretPtr + 8#64) .full (leBytes64 x25) ∗
    ptsTo (sretPtr + 16#64) .full (leBytes64 wf8) ∗
    ptsTo (sretPtr + 24#64) .full (leBytes64 x28)) ⊢ SpqrErrorOwn (sretPtr + 8#64) .full err

omit [SepPersistent ctx] in
private theorem arm6_err_442_uninit (x25 x28 : BitVec 64) (err : Error) (pa sa : Nat)
    (he : c.errOk err pa sa) (hpack : Arm6ErrPack c.sretPtr x25 x28 err) :
    (ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 0xe0 ∗ m.Heap pa sa ∗
      ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 442 [.i64 c.sretPtr, .i64 x25, .i64 x28] := by
  v2_unfold; iStart as [hsretU hpb hheap ha0 ha1]
  v2_err_u64_443 c.deps, c.allocaBase 0, c.pbPtr, c.sretPtr, c.pb, err, c.physAvail, c.slotsAvail,
    pa, sa, c.hsret, he.1, he.2.1, he.2.2, hpack, 240, 2064, hsretU, ha0, spqrStatesFromPb_ir_442

private theorem arm6_drop_pts_435 (d : PolynomialDecoder) (cap : Nat) (bufPtr x25 x28 : BitVec 64)
    (err : Error) (pa sa : Nat) (he : c.errOk err pa sa)
    (hle : d.pts.length ≤ cap) (hcap : cap < 2 ^ 59) (hne : bufPtr ≠ 0#64)
    (hpack : Arm6ErrPack c.sretPtr x25 x28 err) :
    (c.base pa sa ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗ IteNestedBuf m bufPtr d.pts cap) ⊢
      c.wp 435 [.i64 (BitVec.ofNat 64 d.pts.length), .i64 (BitVec.ofNat 64 cap), .i64 bufPtr,
        .i64 c.sretPtr, .i64 x25, .i64 x28] := by
  v2_unfold; iStart as [[#hctx [hsretU [hpb hheap]]] ha0 ha1 hbuf]
  iCombine hsretU hpb ha0 ha1 as hK
  set K : SepProp := ((ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 0xe0) ∗
    ptsToUninit c.a0 2312) ∗ ptsToUninit c.a1 8
  have h440 : (ctx ∗ K ∗ m.Heap pa sa ∗
      (if cap = 0 then emp else ptsToUninit bufPtr (24 * cap) ∗ m.Block bufPtr (24 * cap))) ⊢
      c.wp 440 [.i64 (BitVec.ofNat 64 cap), .i64 c.sretPtr, .i64 x25, .i64 x28, .i64 bufPtr] := by
    iStart as [#hctx hK' hheap hbuf]
    dsimp only [K]; iDestruct hK' as [[[hsretU hpb] ha0] ha1]
    v2_step_br_hi spqrStatesFromPb_ir_440
    by_cases hc0 : cap = 0
    · iDestruct (ite_emp_eq_zero hc0) with [hbuf] as _; wp_br_true (ofNat64_beq_zero_true hc0)
      iApply (arm6_err_442_uninit c x25 x28 err pa sa he hpack); v2_frame!
    · iDestruct (ite_emp_ne_zero hc0) with [hbuf] as [hu hblk]
      wp_br_false (ofNat64_beq_zero_false (by omega) hc0)
      v2_auto_ops_hi spqrStatesFromPb_ir_441
      v2_dealloc hctx, c.deps, bufPtr, 24 * cap, pa, sa, hu, hblk, hheap, hne
      v2_auto_steps; v2_term spqrStatesFromPb_ir_441; v2_jump_fast
      iApply (arm6_err_442_uninit c x25 x28 err pa sa he hpack); v2_frame!
  v2_step_br_hi spqrStatesFromPb_ir_435
  v2_drop_nested_loop c.deps, m, d, cap, bufPtr, hle, hbuf, pa, sa,
    spqrStatesFromPb_ir_436, 437, 438, 439, 440,
    [.i64 (BitVec.ofNat 64 cap), .i64 c.sretPtr, .i64 x25, .i64 x28, .i64 bufPtr], K, h440

private theorem arm6_err_434 (dCap dPtr dLen x25 x28 : BitVec 64)
    (optDec : Option PolynomialDecoder) (dSrc32 : List (BitVec 8)) (err : Error) (pa sa : Nat)
    (he : c.errOk err pa sa)
    (hdecSrc : match optDec with
      | none => True
      | some _ => dPtr = word64OfBytesLE (readSlice dSrc32 0 8) 0 ∧
          dLen = word64OfBytesLE (readSlice dSrc32 8 8) 0 ∧ dSrc32.length = 32)
    (hpack : Arm6ErrPack c.sretPtr x25 x28 err) :
    (c.base pa sa ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗
      OptDecHeap m.Block optDec dCap dSrc32) ⊢
      c.wp 434 [.i64 dCap, .i64 c.sretPtr, .i64 x25, .i64 x28, .i64 dLen, .i64 dPtr] := by
  v2_unfold; iStart as [[#hctx [hsretU [hpb hheap]]] ha0 ha1 hdecH]
  v2_step_br_hi spqrStatesFromPb_ir_434
  cases optDec with
  | none =>
    dsimp only [OptDecHeap]; iDestruct hdecH as %hdNone; rw [hdNone]; wp_br_t
    iApply (arm6_err_442_uninit c x25 x28 err pa sa he hpack); v2_frame!
  | some d =>
    rcases hdecSrc with ⟨rfl, rfl, hd32⟩
    iDestruct (unpack_optDecHeap_some m d dCap dSrc32) with [hdecH] as ⟨%capD, %bufD, %hdP, hnest⟩
    rcases hdP with ⟨hc59, hleD, hneD, rfl, hd0, hd8, _, _⟩
    wp_br_false (addPState_eq_false_of_lt63 (by omega)); rw [hd0, hd8]
    iApply (arm6_drop_pts_435 c d capD bufD x25 x28 err pa sa he hleD hc59 hneD hpack); v2_frame!

private theorem arm6_err_447 (dstMk ptrHdr : BitVec 64) (mkBs hdrBs : List (BitVec 8))
    (capHdr : Nat) (pa sa : Nat) (he : c.errOk .stateDecode pa sa)
    (vhdr : VecProps ptrHdr hdrBs capHdr) :
    (c.base pa sa ∗ ptsToUninit c.a0 144 ∗ W0 c.a0 144 ptrHdr ∗ U0 c.a0 152 16 ∗
      W0 c.a0 168 dstMk ∗ U0 c.a0 176 40 ∗ W0 c.a0 216 (BitVec.ofNat 64 capHdr) ∗
      U0 c.a0 224 2088 ∗ ptsToUninit c.a1 8 ∗
      ClonedVecBuf m dstMk mkBs ∗ IteBuf m ptrHdr hdrBs capHdr) ⊢
      c.wp 447 [.i64 (BitVec.ofNat 64 mkBs.length), .i64 c.sretPtr] := by
  v2_unfold; iStart as [[#hctx [hsretU [hpb hheap]]] hg0 h144 hg152 h168 hg176 h216 hg224 ha1 hmkC hhdrB]
  have h449 : (c.base pa sa ∗ ptsToUninit c.a0 144 ∗ W0 c.a0 144 ptrHdr ∗ U0 c.a0 152 64 ∗
      W0 c.a0 216 (BitVec.ofNat 64 capHdr) ∗ U0 c.a0 224 2088 ∗ ptsToUninit c.a1 8 ∗
      IteBuf m ptrHdr hdrBs capHdr) ⊢
      c.wp 449 [.i64 c.sretPtr, .i64 (BitVec.ofNat 64 mkBs.length)] := by
    v2_unfold; iStart as [[#hctx [hsretU [hpb hheap]]] hg0 h144 hg152 h216 hg224 ha1 hhdrB]
    v2_step_br_hi spqrStatesFromPb_ir_449
    have hpackS : Arm6ErrPack c.sretPtr 0#64 (BitVec.ofNat 64 mkBs.length) .stateDecode :=
      fun wf8 => pack_err_3u64_sd_p c.sretPtr 0#64 wf8 _ c.hsret rfl
    iMod (iteBuf_to_uninit m ptrHdr hdrBs capHdr vhdr) with [hhdrB] as hhdrD
    by_cases hc : capHdr = 0
    · iDestruct (ite_emp_eq_zero hc) with [hhdrD] as _; wp_br_true (ofNat64_beq_zero_true hc)
      v2_step_jmp_hi spqrStatesFromPb_ir_457
      v2_reclaim [hg0 h144 hg152 h216 hg224] => ha0
      iApply (arm6_err_442_uninit c 0#64 _ .stateDecode pa sa he hpackS); v2_frame!
    · iDestruct (ite_emp_ne_zero hc) with [hhdrD] as [hu hblk]
      wp_br_false (ofNat64_beq_zero_false vhdr.hc63 hc)
      v2_auto_ops_hi spqrStatesFromPb_ir_450
      v2_dealloc hctx, c.deps, ptrHdr, capHdr, pa, sa, hu, hblk, hheap, vhdr.hne
      v2_auto_steps; v2_term spqrStatesFromPb_ir_450; v2_jump_fast
      v2_reclaim [hg0 h144 hg152 h216 hg224] => ha0
      iApply (arm6_err_442_uninit c 0#64 _ .stateDecode pa sa he hpackS); v2_frame!
  v2_step_br_hi spqrStatesFromPb_ir_447
  v2_opt_dealloc_cloned_hi hctx, c.deps, m, dstMk, mkBs, pa, sa, hmkC, hheap,
    spqrStatesFromPb_ir_448 => (
      v2_reclaim [hg152 h168 hg176] => hg152_all
      iApply (h449); v2_frame!)

private theorem arm6_ok_427 (ptrHdr dstRk dstMk : BitVec 64)
    (a : ProtoAuthenticator) (u : V1State.Unchunked.HeaderReceived) (capHdr : Nat)
    (dec : PolyDecoder) (cap0 : Nat) (mid376 : List (BitVec 8)) (wDone : BitVec 64) (pa sa : Nat)
    (hres : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb =
      .ok (.headerReceived (CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.mk
        { epoch := u.epoch, auth := Authenticator.fromPb a, hdr := u.hdr } dec)))
    (vhdr : VecProps ptrHdr u.hdr capHdr) (hmid : mid376.length = 376)
    (hwDone : wDone.truncate 8 = if dec.isComplete then 1#8 else 0#8)
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa) :
    (c.base pa sa ∗ ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
      IteBuf m ptrHdr u.hdr capHdr ∗ PolyDecCoreHeap m.Block dec cap0 mid376 ∗
      ptsToUninit c.a0 120 ∗ W0 c.a0 120 u.epoch ∗ W0 c.a0 128 (BitVec.ofNat 64 u.hdr.length) ∗
      U0 c.a0 136 8 ∗ W0 c.a0 144 ptrHdr ∗ U0 c.a0 152 16 ∗ W0 c.a0 168 dstMk ∗ U0 c.a0 176 40 ∗
      W0 c.a0 216 (BitVec.ofNat 64 capHdr) ∗ U0 c.a0 224 16 ∗
      W0 c.a0 240 (BitVec.ofNat 64 a.rootKey.length) ∗ U0 c.a0 248 1648 ∗
      P0 c.a0 1896 (leBytes64 (BitVec.ofNat 64 cap0) ++ mid376 ++
        leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++ leBytes64 wDone) ∗
      U0 c.a0 2296 16 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 427 [.i64 (BitVec.ofNat 64 a.macKey.length), .i64 dstRk, .i64 c.sretPtr,
        .i64 (BitVec.ofNat 64 cap0)] := by
  rcases c with ⟨deps, allocaBase, pbPtr, sretPtr, pb, physAvail, slotsAvail, hab, hsret⟩
  v2_unfold
  iStart as [[#hctx [hsretU [hpb hheap]]] hrkC hmkC hhdrB hcore hg0 h120 h128 hg136 h144 hg152 h168
    hg176 h216 hg224 h240 hg248 hdec400 hg2296 ha1]
  v2_split_uo hg176, allocaBase 0, 176, [4, 4, 8, 24] => [hg176a [h180u [h184u hg192]]]
  v2_split_uo hg224, allocaBase 0, 224, [8, 8] => [hg224a h232u]
  rw [arm46_split_248 (allocaBase 0)]
  iDestruct hg248 as [hs100u [hg576 [hu250u [h616u [h632u [h648u [h664u [h680u [h696u [h712u [h728u
    [h744u [h760u [h776u [h792u [h808u [h824u [h840u [hg848 [h856u [hu360mu [h888u hg904]]]]]]]]]]]]]]]]]]]]]]
  iMaterialize h856u as ⟨%u360lo, %hu360lo, h856⟩
  iMaterialize h888u as ⟨%u360hi, %hu360hi, h888⟩
  iMaterialize hu360mu as ⟨%u360m, %hu360m, hu360mP⟩
  iMaterialize hu250u as ⟨%u250, %hu250, hu250P⟩
  iMaterialize hs100u as ⟨%s100, %hs100, hs100P⟩
  generalize hbs400_def : (leBytes64 (BitVec.ofNat 64 cap0) ++ mid376 ++
    leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++ leBytes64 wDone) = bs400
  have hbs400 : bs400.length = 400 := by rw [← hbs400_def]; simp [hmid]
  v2_step_jmp spqrStatesFromPb_ir_427
  try simp only [show BitVec.zeroExtend 64 8#32 = 8#64 from rfl]
  v2_step_jmp spqrStatesFromPb_ir_428
  v2_reclaim [hg0 h120 h128 hg136 h144 hg152 h168 hg176a] => h0_180
  v2_split_u h0_180, allocaBase 0, [140, 4, 16, 8, 12] => [hg0_140 [hb94u [hg144 [hwa8u hg168]]]]
  v2_split_uo hg192, allocaBase 0, 192, [16, 8] => [hg192a hwd8u]
  v2_reclaim [h216 hg224a] => hg216
  v2_reclaim [h240] => u240
  iMaterialize hb94u as ⟨%b94, %hb94, hb94P⟩
  iMaterialize hwa8u as ⟨%wa8_bs, %hwa8_len, hwa8P⟩
  iMaterialize hwd8u as ⟨%wd8_bs, %hwd8_len, hwd8P⟩
  iMod (v2_split_400_to_s770 (allocaBase 0) bs400 hbs400) with [hdec400 hg2296] as [hs770P hg1936_all]
  have hrm : ∀ o n, o + n ≤ 376 → readSlice bs400 (8 + o) n = readSlice mid376 o n := fun o n h => by
    rw [← hbs400_def]; exact v2_dec400_readSlice_mid cap0 dec.ptsNeeded mid376 wDone hmid o n h
  have hrm_pts : readSlice bs400 384 8 = leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) := by
    rw [← hbs400_def]; exact v2_dec400_readSlice_pts cap0 dec.ptsNeeded mid376 wDone hmid
  have hrm_done : readSlice bs400 392 8 = leBytes64 wDone := by
    rw [← hbs400_def]; exact v2_dec400_readSlice_done cap0 dec.ptsNeeded mid376 wDone hmid
  have hstg := arm46_stage_dec400 (allocaBase 0) bs400 u250 u360lo u360m u360hi 80
    hbs400 hu250 hu360lo hu360m hu360hi (Or.inr rfl)
  simp only [Nat.reduceAdd, Nat.reduceSub] at hstg
  iDestruct (hstg) with [hu250P h616u h632u h648u h664u h680u h696u h712u h728u h744u h760u h776u
    h792u h808u h824u h840u h856 hu360mP h888] as ⟨%s250, %s360, %hsP, hs250P, hs360P⟩
  rcases hsP with ⟨hs250_len, hd250, hs360_len, hr23, hr15⟩
  have hwa8_eq : leBytes64 (word64OfBytesLE wa8_bs 0) = wa8_bs :=
    (leBytes64_word64_exact wa8_bs hwa8_len).symm
  have hwd8_eq : leBytes64 (word64OfBytesLE wd8_bs 0) = wd8_bs :=
    (leBytes64_word64_exact wd8_bs hwd8_len).symm
  rw [← hwa8_eq, ← hwd8_eq]
  iApply (wp_ok_429 deps allocaBase pbPtr sretPtr
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    b94 (word64OfBytesLE wa8_bs 0)
    (leBytes32 (BitVec.zeroExtend 32 ((readSlice bs400 56 1).headD 0#8)))
    (word64OfBytesLE (readSlice bs400 360 8) 0) (word64OfBytesLE wd8_bs 0)
    (word64OfBytesLE (readSlice bs400 328 8) 0) s100 s250 s360 (bs400.take 40)
    (word64OfBytesLE (readSlice bs400 344 8) 0)
    (ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
      IteBuf m ptrHdr u.hdr capHdr ∗ PolyDecCoreHeap m.Block dec cap0 mid376)
    pb physAvail slotsAvail pa sa hab hsret hb94 (leBytes32_length _) hs100 hs250_len hs360_len
    (by simp [hbs400]) hpa hsa ?_)
  · dsimp only [V2OkStageOwn, V2OkStageGaps]; iFrame!
  · rw [hres]
    set bbc := leBytes32 (BitVec.zeroExtend 32 ((readSlice bs400 56 1).headD 0#8))
    let rb0 : MachineRegs := { (default : MachineRegs) with
      x6 := BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice bs400 8 1).headD 0#8))
      x28 := BitVec.zeroExtend 64 (word32OfBytesLE (readSlice bs400 9 4) 0) |||
        (BitVec.zeroExtend 64 ((BitVec.zeroExtend 32 (word16OfBytesLE (readSlice bs400 13 2) 0)) |||
          ((BitVec.zeroExtend 32 ((readSlice bs400 15 1).headD 0#8)) <<< 16)) <<< 32)
      x21 := BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice bs400 32 1).headD 0#8))
      x4 := word64OfBytesLE (readSlice bs400 48 8) 0
      simd := { (default : SimdRegs) with v3 := word128OfBytesLE (readSlice bs400 16 16) 0 } }
    have hmid_eq : sretBytes060_190 rb0 bbc s250 s360 ++
        (leBytes64 (word64OfBytesLE (readSlice bs400 312 8) 0) ++
          (leBytes64 (word64OfBytesLE (readSlice bs400 320 8) 0) ++
          (leBytes64 (word64OfBytesLE (readSlice bs400 328 8) 0) ++
          (leBytes64 (word64OfBytesLE (readSlice bs400 336 8) 0) ++
          (leBytes64 (word64OfBytesLE (readSlice bs400 344 8) 0) ++
          (leBytes64 (word64OfBytesLE (readSlice bs400 352 8) 0) ++
          (leBytes64 (word64OfBytesLE (readSlice bs400 360 8) 0) ++
          (leBytes64 (word64OfBytesLE (readSlice bs400 368 8) 0) ++
            leBytes64 (word64OfBytesLE (readSlice bs400 376 8) 0))))))))) = mid376 := by
      dsimp only [rb0, sretBytes060_190, sretBytes090_190, bbc]
      have hb1 (o : Nat) (ho : o < 376) :
          [(BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice bs400 (8 + o) 1).headD 0#8))).truncate 8] =
            readSlice mid376 o 1 := by
        rw [zext64_zext32_8, VDec.V2.bv_trunc8_zext64, hrm o 1 (by omega)]
        unfold readSlice
        cases hd : mid376.drop o with
        | nil => have := congrArg List.length hd; simp [hmid] at this; omega
        | cons _ _ => rfl
      have h0_8 : [(BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice bs400 8 1).headD 0#8))).truncate 8] ++
          (leBytes64 (BitVec.zeroExtend 64 (word32OfBytesLE (readSlice bs400 9 4) 0) |||
            (BitVec.zeroExtend 64 ((BitVec.zeroExtend 32 (word16OfBytesLE (readSlice bs400 13 2) 0)) |||
              ((BitVec.zeroExtend 32 ((readSlice bs400 15 1).headD 0#8)) <<< 16)) <<< 32))).take 7 =
          readSlice mid376 0 8 := by
        rw [hb1 0 (by decide), v2_x28_take7_of_readSlice bs400 8 (by omega), hrm 1 7 (by decide),
          readSlice_adj_append mid376 0 1 7 (by omega)]
      have hv3_eq : leBytes128 (word128OfBytesLE (readSlice bs400 16 16) 0) = readSlice mid376 8 16 := by
        rw [hrm 8 16 (by decide), leBytes128_word128_readSlice16 mid376 8 (by omega)]
      have hbbc0 : [(leBytes32 (BitVec.zeroExtend 32 ((readSlice bs400 56 1).headD 0#8))).getD 0 0#8] =
          readSlice mid376 48 1 := by
        rw [v2_leBytes32_getD0_readSlice1 bs400 56 (by omega), hrm 48 1 (by decide)]
      have hw8 : ∀ o, o + 8 ≤ 376 →
          leBytes64 (word64OfBytesLE (readSlice bs400 (8 + o) 8) 0) = readSlice mid376 o 8 :=
        fun o ho => by rw [hrm o 8 ho, leBytes64_word64_readSlice8 mid376 o (by omega)]
      rw [hr23, hr15, hd250, hrm 49 23 (by decide), hrm 25 15 (by decide), hrm 72 232 (by decide),
        h0_8, hv3_eq, hb1 24 (by decide), hbbc0, hw8 40 (by decide),
        hw8 304 (by decide), hw8 312 (by decide), hw8 320 (by decide), hw8 328 (by decide),
        hw8 336 (by decide), hw8 344 (by decide), hw8 352 (by decide), hw8 360 (by decide),
        hw8 368 (by decide)]
      simp only [List.append_assoc]
      have cat (o k n : Nat) (ho : o + k + n ≤ 376 := by decide) :
          readSlice mid376 o k ++ readSlice mid376 (o + k) n = readSlice mid376 o (k + n) :=
        readSlice_adj_append mid376 o k n (by omega)
      rw [cat 360 8 8, cat 352 8 16, cat 344 8 24, cat 336 8 32, cat 328 8 40, cat 320 8 48,
        cat 312 8 56, cat 304 8 64, cat 72 232 72, cat 49 23 304, cat 48 1 327, cat 40 8 328,
        cat 25 15 336, cat 24 1 351, cat 8 16 352, cat 0 8 368]
      unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq hmid)]
    have hrk := pack_cloned_byteVec m (sretPtr + 8#64) dstRk a.rootKey (add_ofNat_bound hsret (by decide))
    have hmk := pack_cloned_byteVec m (sretPtr + 0x20#64) dstMk a.macKey (add_ofNat_bound hsret (by decide))
    have hhdr := pack_byteVec_hdr m (sretPtr + 0x38#64) u.hdr capHdr ptrHdr
      (add_ofNat_bound hsret (by decide)) vhdr.hle vhdr.hc63 vhdr.hne vhdr.hbnd
    let htail {x14 x17 v4} := pack_tail_1e8 sretPtr x14 (word64OfBytesLE wd8_bs 0) x17 v4 (word64OfBytesLE wa8_bs 0)
      b94 s100 s250 (bs400.take 40) hs100 (by omega) (by simp [hbs400])
    have hm60 := merge_sret_060_190 sretPtr rb0 bbc s250 s360 hs250_len hs360_len
    dsimp only [rb0] at hm60
    have hlen60 := sretBytes060_190_len rb0 bbc s250 s360 hs250_len hs360_len
    have hm_mid : (ptsTo (sretPtr + 0x60#64) .full (sretBytes060_190 rb0 bbc s250 s360) ∗
        ptsToU64 (sretPtr + 0x190#64) .full (word64OfBytesLE (readSlice bs400 312 8) 0) ∗
        ptsToU64 (sretPtr + 0x198#64) .full (word64OfBytesLE (readSlice bs400 320 8) 0) ∗
        ptsToU64 (sretPtr + 0x1a0#64) .full (word64OfBytesLE (readSlice bs400 328 8) 0) ∗
        ptsToU64 (sretPtr + 0x1a8#64) .full (word64OfBytesLE (readSlice bs400 336 8) 0) ∗
        ptsToU64 (sretPtr + 0x1b0#64) .full (word64OfBytesLE (readSlice bs400 344 8) 0) ∗
        ptsToU64 (sretPtr + 0x1b8#64) .full (word64OfBytesLE (readSlice bs400 352 8) 0) ∗
        ptsToU64 (sretPtr + 0x1c0#64) .full (word64OfBytesLE (readSlice bs400 360 8) 0) ∗
        ptsToU64 (sretPtr + 0x1c8#64) .full (word64OfBytesLE (readSlice bs400 368 8) 0) ∗
        ptsToU64 (sretPtr + 0x1d0#64) .full (word64OfBytesLE (readSlice bs400 376 8) 0)) =
        ptsTo ((sretPtr + 0x58#64) + 8#64) .full mid376 := by
      rw [← hmid_eq]; dsimp only [ptsToU64]
      rw [ptsTo_append (by simp [hlen60]), hlen60]
      iterate 8 rw [ptsTo_append (by simp), leBytes64_length]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    have hdec_pack := pack_polyDecoder_u64Done m.Block (sretPtr + 0x58#64) dec cap0 mid376
      (BitVec.ofNat 64 cap0) (word64OfBytesLE (readSlice bs400 384 8) 0)
      (word64OfBytesLE (readSlice bs400 392 8) 0) (add_ofNat_bound hsret (by decide)) hmid rfl
      (by rw [hrm_pts, AtomSep.Pure.word64OfBytesLE_leBytes64])
      (by rw [hrm_done, AtomSep.Pure.word64OfBytesLE_leBytes64]; exact hwDone)
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hrk hmk hhdr hm60 hm_mid hdec_pack
    dsimp only [V2SretWritten, StatesResultOwn, StatesOwn, UnchunkedHeaderReceivedOwn,
      AuthenticatorOwn, Authenticator.fromPb, IteBuf, mkOk429Regs]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    iStart as [[hw0 [hw8 [hw10 [hw18 [hw20 [hw28 [hw30 [hw38 [hw40 [hw48 [hw50 [hw58 [hw60 [hw68
      [hw78 [hw88 [hw90 [hwa8 [hw190 [hw198 [hw1a0 [hw1a8 [hw1b0 [hw1b8 [hw1c0 [hw1c8 [hw1d0 [hw1d8
      [hw1e0 [hw1e8 [hw1f0 [hw1f8 [hw200 [hw210 [hw218 [hw230 hw378]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]
      [hrkC [hmkC [hhdrB hcore]]]]
    iDestruct (htail) with [hw1e8 hw1f0 hw1f8 hw200 hw210 hw218 hw230 hw378] as ⟨%tail, %htl, htlP⟩
    iCombine hw60 hw68 hw78 hw88 hw90 hwa8 as h60_raw; simp only [sepConj_assoc]; rw [hm60]
    iCombine h60_raw hw190 hw198 hw1a0 hw1a8 hw1b0 hw1b8 hw1c0 hw1c8 hw1d0 as hmid_raw
    simp only [sepConj_assoc]; rw [hm_mid]
    iDestruct (hrk) with [hw8 hw10 hw18 hrkC] as hRkO
    iDestruct (hmk) with [hw20 hw28 hw30 hmkC] as hMkO
    iDestruct (hhdr) with [hw38 hw40 hw48 hhdrB] as hHdrO
    iDestruct (hdec_pack) with [hw58 hmid_raw hw1d8 hw1e0 hcore] as hDecO
    iExists tail; iSplitL []; · iPureIntro; exact ⟨hsret, htl⟩
    iSplitL [hw0]; · iExact hw0
    iSplitL []; · iPureIntro; exact add_ofNat_bound hsret (by decide)
    iSplitL []; · iPureIntro; exact add_ofNat_bound hsret (by decide)
    iFrame!

private theorem arm6_b425_dec (v : V1State.Chunked.HeaderReceived)
    (u : V1State.Unchunked.HeaderReceived) (a : ProtoAuthenticator)
    (ptrHdr dstRk dstMk dCap dPtr dLen d8 d16 : BitVec 64)
    (v8 : BitVec 128) (capHdr : Nat) (dSrc32 : List (BitVec 8)) (pa sa : Nat)
    (hpb : c.pb.innerState = some (.headerReceived v)) (huc : v.uc = some u)
    (hhdr64 : u.hdr.length = 64) (hauth : u.auth = some a)
    (vhdr : VecProps ptrHdr u.hdr capHdr) (hv8 : v8.truncate 64 = d8)
    (hpa_ge : optDecPhys c.deps v.receivingEk ≤ pa) (hsa_ge : optDecSlots c.deps v.receivingEk ≤ sa)
    (hpa_sub : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa - optDecPhys c.deps v.receivingEk)
    (hsa_sub : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa - optDecSlots c.deps v.receivingEk)
    (hdecOk : match v.receivingEk with
      | none => True
      | some d => d.ptsNeeded = 0x240#32 ∧ dSrc32.length = 32 ∧
          leBytes64 dPtr ++ leBytes64 dLen ++ leBytes64 d8 ++ leBytes64 d16 = dSrc32) :
    (c.base pa sa ∗ ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
      IteBuf m ptrHdr u.hdr capHdr ∗ OptDecHeap m.Block v.receivingEk dCap dSrc32 ∗
      ptsToUninit c.a0 120 ∗ W0 c.a0 120 u.epoch ∗ W0 c.a0 128 (BitVec.ofNat 64 u.hdr.length) ∗
      U0 c.a0 136 8 ∗ W0 c.a0 144 ptrHdr ∗ U0 c.a0 152 16 ∗ W0 c.a0 168 dstMk ∗ U0 c.a0 176 40 ∗
      W0 c.a0 216 (BitVec.ofNat 64 capHdr) ∗ U0 c.a0 224 16 ∗
      W0 c.a0 240 (BitVec.ofNat 64 a.rootKey.length) ∗ U0 c.a0 248 2064 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 425 [.i64 dstRk, .i64 dCap, .i64 (dstRk >>> 8), .i64 (BitVec.ofNat 64 a.rootKey.length),
        .i64 dPtr, .i64 dLen, .v128 v8, .i64 d16, .i64 (BitVec.ofNat 64 a.macKey.length),
        .i64 c.sretPtr] := by
  v2_unfold
  iStart as [[#hctx [hsretU [hpbAll hheap]]] hrkC hmkC hhdrB hdecH hg0 h120 h128 hg136 h144 hg152
    h168 hg176 h216 hg224 h240 hg248 ha1]
  v2_step_br spqrStatesFromPb_ir_425
  have hbfi : Arm64.evalBitfield .W64 .BFM (BitVec.zeroExtend 64 (dstRk.truncate 32))
      (dstRk >>> 8) 56 55 = dstRk := bfi_lsr8_reassemble_v2 dstRk
  cases hdec : v.receivingEk with
  | none =>
    dsimp only [OptDecHeap, hdec]; iDestruct hdecH as %hdNone; rw [hdNone]; wp_br_t
    have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.from_pb,
        hdec, huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.from_pb,
        hhdr64, HEADER_SIZE, hauth, decoderFromPbStateDecode,
        Bind.bind, Except.bind, Functor.map, Except.map]
    v2_reclaim [hg0 h120 h128 hg136] => hg0_144
    v2_reclaim [hg224 h240 hg248] => hg224_all
    have hpa_ok : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa := by
      simp [hdec, optDecPhys] at hpa_sub; omega
    have hsa_ok : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa := by
      simp [hdec, optDecSlots] at hsa_sub; omega
    v2_step_br_hi spqrStatesFromPb_ir_445; rw [hbfi]
    v2_opt_dealloc_cloned_hi hctx, c.deps, m, dstRk, a.rootKey, pa, sa, hrkC, hheap,
      spqrStatesFromPb_ir_446 => (
        iApply (arm6_err_447 c dstMk ptrHdr a.macKey u.hdr capHdr pa sa
          ⟨herr_pb, hpa_ok, hsa_ok⟩ vhdr); v2_frame!)
  | some d =>
    simp only [hdec] at hdecOk; rcases hdecOk with ⟨hpts240, hd32, hsrc32⟩
    iDestruct (unpack_optDecHeap_some m d dCap dSrc32) with [hdecH] as ⟨%capD, %bufD, %hdP, hnest⟩
    rcases hdP with ⟨hc59, hleD, hneD, rfl, _, _, _, ht25⟩
    wp_br_false (addPState_eq_false_of_lt63 (by omega))
    v2_split_uo hg248, c.a0, 248, [1152, 8, 8, 8, 8, 8, 456, 400, 16] =>
      [hg248a [h1400 [h1408 [h1416 [h1424 [h1432 [hg1440 [h1896_400 hg2296]]]]]]]]
    v2_auto_ops spqrStatesFromPb_ir_426; rw [hv8]
    iCombine h1408 h1416 h1424 h1432 as h1408_raw
    have h1408_m := arm46_merge_4u64 (c.a0 + 1408#64) dPtr dLen d8 d16 dSrc32 hsrc32
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at h1408_m
    iDestruct (h1408_m) with [h1408_raw] as h1408P
    iDestruct (v2_pack_optDecHeap_some m d capD bufD dSrc32 hc59 ht25) with [hnest] as hoptD
    have hr := repack_optPolyDec_some m.Block (c.a0 + 1400#64) d (BitVec.ofNat 64 capD) dSrc32
      (add_ofNat_bound c.hab0 (by decide)) hd32
    dsimp only [ptsToU64] at hr; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hr
    iDestruct (hr) with [h1400 h1408P hoptD] as hdec1400
    obtain ⟨decRes, hdecRes⟩ := polyDecoderFromPb_isOk (pbToProtoPolyDecoder d)
    simp only [hdec, optDecPhys, optDecSlots] at hpa_ge hsa_ge hpa_sub hsa_sub
    iDestruct (polyDecFromPbV2_fnSpecAt c.deps (c.a0 + 1896#64) (c.a0 + 1400#64)
      (pbToProtoPolyDecoder d) decRes pa sa) with [#hctx] as #hcallDec
    wp_call; dsimp only [polyDecFromPbV2Spec, CallSpec.fn2_void, CallSpec.a64, AbiVal.as64]
    v2_splitL [h1896_400 hdec1400 hheap]
    · iSplitL []; · iPureIntro; exact ⟨rfl, rfl, hdecRes, add_ofNat_bound c.hab0 (by decide),
        add_ofNat_bound c.hab0 (by decide), hpa_ge, hsa_ge⟩
      iFrame!
    iIntros ⟨%pa1, %sa1, %hpa1, hdecOut, h1400_40, hheap⟩
    v2_reclaim [hg248a h1400_40 hg1440] => hg248_all
    cases decRes with
    | error errP =>
      dsimp only [PolyDecoderFromPbOutOwn]
      iDestruct hdecOut as [%_hb400 [hneg1 [herrB herrRest]]]; dsimp only [ptsToU64, AtomSep.ptsToU8]
      v2_auto_steps; v2_term spqrStatesFromPb_ir_426; wp_br_t
      v2_step_br_hi spqrStatesFromPb_ir_455
      simp only [Nat.reduceAdd, Nat.reduceSub]
      v2_reclaim [hg0 h120 h128 hg136] => hg0_144
      v2_reclaim [hg224 h240 hg248_all hneg1 herrB herrRest hg2296] => hg224_all
      have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
        simp [States.from_pb, hpb,
          CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.from_pb,
          hdec, hpts240, ENCAPSULATION_KEY_SIZE, huc,
          CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.from_pb,
          hhdr64, HEADER_SIZE, hauth, decoderFromPbStateDecode, spqrPolyApi, hdecRes,
          StatesResult.ofPanic, Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map]
      iMod (reclaim_clonedVecBuf m dstRk a.rootKey) with [hrkC] as [%hrkP hrkD]
      by_cases hc : a.rootKey.length = 0
      · iDestruct (ite_emp_eq_zero hc) with [hrkD] as _; rw [hc]; wp_br_f
        v2_step_jmp_hi spqrStatesFromPb_ir_456
        iApply (arm6_err_447 c dstMk ptrHdr a.macKey u.hdr capHdr pa1 sa1
          ⟨herr_pb, by omega, by omega⟩ vhdr); v2_frame!
      · iDestruct (ite_emp_ne_zero hc) with [hrkD] as [hu hblk]
        wp_br_true (ofNat64_bne_zero_true hrkP.2.2 hc); rw [hbfi]
        v2_auto_ops_hi spqrStatesFromPb_ir_446
        v2_dealloc hctx, c.deps, dstRk, a.rootKey.length, pa1, sa1, hu, hblk, hheap, hrkP.1
        v2_auto_steps; v2_term spqrStatesFromPb_ir_446; v2_jump_fast
        iApply (arm6_err_447 c dstMk ptrHdr a.macKey u.hdr capHdr pa1 sa1
          ⟨herr_pb, by omega, by omega⟩ vhdr); v2_frame!
    | ok dec =>
      iDestruct (unpack_polyDecFromPb_ok m (c.a0 + 1896#64) dec) with [hdecOut] as
        ⟨%cap0, %mid376, %wDone, %hdecP, hcap0P, hmidP, hptsP, hdoneP, hcore⟩
      rcases hdecP with ⟨hcap0_63, hmid_len, hwDone⟩; dsimp only [ptsToU64]
      v2_auto_steps; v2_term spqrStatesFromPb_ir_426
      wp_br_false (addPState_eq_false_of_lt63 hcap0_63)
      simp only [Nat.reduceAdd]
      have hm := v2_polyDec_merge_400 (c.a0 + 1896#64) cap0 mid376 dec.ptsNeeded wDone hmid_len
      dsimp only [ptsToU64] at hm
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hm
      iCombine hptsP hdoneP as hdec_t1; iCombine hmidP hdec_t1 as hdec_t2
      iCombine hcap0P hdec_t2 as hdec400_raw
      iDestruct (hm) with [hdec400_raw] as hdec400
      have hres_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb =
          .ok (.headerReceived (CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.mk
            { epoch := u.epoch, auth := Authenticator.fromPb a, hdr := u.hdr } dec)) := by
        simp [States.from_pb, hpb,
          CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.from_pb,
          hdec, hpts240, ENCAPSULATION_KEY_SIZE, huc,
          CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.from_pb,
          hhdr64, HEADER_SIZE, hauth, decoderFromPbStateDecode, spqrPolyApi, spqrAuthApi, hdecRes,
          StatesResult.ofPanic, Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map]
      rw [hbfi]
      iApply (arm6_ok_427 c ptrHdr dstRk dstMk a u capHdr dec cap0 mid376 wDone pa1 sa1
        hres_pb vhdr hmid_len hwDone (by omega) (by omega))
      v2_frame!

private theorem arm6_b420_free (v : V1State.Chunked.HeaderReceived)
    (u : V1State.Unchunked.HeaderReceived) (a : ProtoAuthenticator)
    (bHdr bRk bMk dstRk dstMk dCap : BitVec 64) (v8_2 : BitVec 128)
    (cHdr cRk cMk : Nat) (dSrc32 : List (BitVec 8)) (pa2 sa2 : Nat)
    (hpb : c.pb.innerState = some (.headerReceived v))
    (huc_c : v.uc = some u) (hhdr64 : u.hdr.length = 64) (hau : u.auth = some a)
    (vhdr : VecProps bHdr u.hdr cHdr) (vrk : VecProps bRk a.rootKey cRk)
    (vmk : VecProps bMk a.macKey cMk) (hd32 : dSrc32.length = 32)
    (hv8_2 : v8_2.truncate 64 = word64OfBytesLE (readSlice dSrc32 16 8) 0)
    (hpa2_ge : optDecPhys c.deps v.receivingEk ≤ pa2)
    (hsa2_ge : optDecSlots c.deps v.receivingEk ≤ sa2)
    (hpa2_sub : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa2 - optDecPhys c.deps v.receivingEk)
    (hsa2_sub : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa2 - optDecSlots c.deps v.receivingEk)
    (hdecOk : match v.receivingEk with | none => True | some d => d.ptsNeeded = 0x240#32) :
    (c.base pa2 sa2 ∗ ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
      IteBuf m bRk a.rootKey cRk ∗ IteBuf m bMk a.macKey cMk ∗ IteBuf m bHdr u.hdr cHdr ∗
      OptDecHeap m.Block v.receivingEk dCap dSrc32 ∗
      ptsToUninit c.a0 120 ∗ W0 c.a0 120 u.epoch ∗ W0 c.a0 128 (BitVec.ofNat 64 u.hdr.length) ∗
      U0 c.a0 136 8 ∗ W0 c.a0 144 bHdr ∗ U0 c.a0 152 16 ∗ W0 c.a0 168 dstMk ∗ U0 c.a0 176 40 ∗
      W0 c.a0 216 (BitVec.ofNat 64 cHdr) ∗ U0 c.a0 224 16 ∗
      W0 c.a0 240 (BitVec.ofNat 64 a.rootKey.length) ∗ U0 c.a0 248 2064 ∗
      ptsTo c.a1 .full (leBytes64 dstRk)) ⊢
      c.wp 420 [.i64 (BitVec.ofNat 64 cRk), .i64 (BitVec.ofNat 64 cMk), .i64 bRk,
        .i64 (word64OfBytesLE (readSlice dSrc32 24 8) 0), .i64 bMk, .i64 dCap,
        .i64 (word64OfBytesLE (readSlice dSrc32 0 8) 0),
        .i64 (word64OfBytesLE (readSlice dSrc32 8 8) 0), .v128 v8_2, .i64 c.sretPtr,
        .i64 (BitVec.ofNat 64 a.macKey.length)] := by
  v2_unfold
  iStart as [[#hctx [hsretU [hpbAll hheap]]] hrkC hmkC hrkB hmkB hhdrB hdecH hg0 h120 h128 hg136
    h144 hg152 h168 hg176 h216 hg224 h240 hg248 ha1]
  v2_step_br spqrStatesFromPb_ir_420
  v2_reclaim [ha1] => ha1u
  have hdecOk' : match v.receivingEk with
      | none => True
      | some d => d.ptsNeeded = 0x240#32 ∧ dSrc32.length = 32 ∧
          leBytes64 (word64OfBytesLE (readSlice dSrc32 0 8) 0) ++
          leBytes64 (word64OfBytesLE (readSlice dSrc32 8 8) 0) ++
          leBytes64 (word64OfBytesLE (readSlice dSrc32 16 8) 0) ++
          leBytes64 (word64OfBytesLE (readSlice dSrc32 24 8) 0) = dSrc32 := by
    cases hdc : v.receivingEk with
    | none => trivial
    | some d => simp only [hdc] at hdecOk; exact ⟨hdecOk, hd32, arm46_src32_eq dSrc32 hd32⟩
  v2_opt_dealloc_ite hctx, c.deps, m, bRk, a.rootKey, cRk, vrk, pa2, sa2, hrkB, hheap,
    spqrStatesFromPb_ir_421 => (
      v2_step_br spqrStatesFromPb_ir_422
      v2_opt_dealloc_ite hctx, c.deps, m, bMk, a.macKey, cMk, vmk, pa2, sa2, hmkB, hheap,
        spqrStatesFromPb_ir_423 => (
          v2_step_br spqrStatesFromPb_ir_424
          wp_br_false (addPState_eq_false_of_lt63 (by have := vrk.hle; have := vrk.hc63; omega))
          iApply (arm6_b425_dec c v u a bHdr dstRk dstMk dCap _ _ _ _ _ cHdr dSrc32 pa2 sa2
            hpb huc_c hhdr64 hau vhdr
            (by (try repeat rw [fmov_roundtrip_trunc64]); exact hv8_2)
            hpa2_ge hsa2_ge hpa2_sub hsa2_sub hdecOk')
          v2_frame!))

private theorem arm6_b133_clone (v : V1State.Chunked.HeaderReceived)
    (u : V1State.Unchunked.HeaderReceived) (a : ProtoAuthenticator)
    (bHdr bRk bMk dCap : BitVec 64) (cHdr cRk cMk : Nat) (dSrc32 : List (BitVec 8))
    (hpb : c.pb.innerState = some (.headerReceived v))
    (hmax : V1StateAuthMaxOk c.pb ∨ c.physAvail ≤ MAX_MALLOC_REQ)
    (hpa_ge : statesFromPbPhysNeed c.deps c.pb ≤ c.physAvail)
    (hsa_ge : statesFromPbSlotsNeed c.deps c.pb ≤ c.slotsAvail)
    (huc_c : v.uc = some u) (hhdr64 : u.hdr.length = 64) (hau : u.auth = some a)
    (vhdr : VecProps bHdr u.hdr cHdr) (vrk : VecProps bRk a.rootKey cRk)
    (vmk : VecProps bMk a.macKey cMk) (hd32 : dSrc32.length = 32)
    (hdecOk : match v.receivingEk with | none => True | some d => d.ptsNeeded = 0x240#32) :
    (c.base c.physAvail c.slotsAvail ∗ IteBuf m bRk a.rootKey cRk ∗ IteBuf m bMk a.macKey cMk ∗
      IteBuf m bHdr u.hdr cHdr ∗ OptDecHeap m.Block v.receivingEk dCap dSrc32 ∗
      ptsToUninit c.a0 120 ∗ U0 c.a0 120 8 ∗ W0 c.a0 128 (BitVec.ofNat 64 u.hdr.length) ∗
      U0 c.a0 136 8 ∗ U0 c.a0 144 8 ∗ U0 c.a0 152 16 ∗ U0 c.a0 168 8 ∗ U0 c.a0 176 40 ∗
      U0 c.a0 216 8 ∗ U0 c.a0 224 8 ∗ U0 c.a0 232 8 ∗ U0 c.a0 240 8 ∗ U0 c.a0 248 2064 ∗
      ptsToUninit c.a1 8) ⊢
      c.wp 133 [.i64 u.epoch, .i64 bHdr, .i64 (BitVec.ofNat 64 cHdr),
        .i64 (BitVec.ofNat 64 a.rootKey.length), .i64 (BitVec.ofNat 64 a.macKey.length),
        .i64 (word64OfBytesLE (readSlice dSrc32 24 8) 0), .i64 bRk, .i64 (BitVec.ofNat 64 cRk),
        .i64 bMk, .i64 (BitVec.ofNat 64 cMk), .i64 dCap,
        .i64 (word64OfBytesLE (readSlice dSrc32 0 8) 0),
        .i64 (word64OfBytesLE (readSlice dSrc32 8 8) 0),
        .v128 (BitVec.zeroExtend 128 (word64OfBytesLE (readSlice dSrc32 16 8) 0)),
        .i64 c.sretPtr] := by
  v2_unfold
  iStart as [[#hctx [hsretU [hpbAll hheap]]] hrkB hmkB hhdrB hdecH hg0 h120u h128 hg136 h144u hg152
    h168u hg176 h216u hg224a h232u h240u hg248 ha1]
  have hpn_eq : statesFromPbPhysNeed c.deps c.pb =
      optAllocPhysCost a.rootKey.length + optAllocPhysCost a.macKey.length +
      optDecPhys c.deps v.receivingEk := by
    simp [statesFromPbPhysNeed, hpb, huc_c, hau, optInlineAuthPhys, inlineAuthPhysCost]
  have hsn_eq : statesFromPbSlotsNeed c.deps c.pb =
      optAllocSlotsCost a.rootKey.length + optAllocSlotsCost a.macKey.length +
      optDecSlots c.deps v.receivingEk := by
    simp [statesFromPbSlotsNeed, hpb, huc_c, hau, optInlineAuthSlots, inlineAuthSlotsCost]
  have hv8_0 : (BitVec.zeroExtend 128 (word64OfBytesLE (readSlice dSrc32 16 8) 0)).truncate 64 =
      word64OfBytesLE (readSlice dSrc32 16 8) 0 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, BitVec.zeroExtend, hi]
  have hrk_leMax : a.rootKey.length ≠ 0 → a.rootKey.length ≤ MAX_MALLOC_REQ := fun hnz =>
    req_le_max_of_phys_avail (by simp only [hnz, optAllocPhysCost, ↓reduceIte] at hpn_eq; omega)
      (hmax.imp (fun h => (by simpa [V1StateAuthMaxOk, hpb, huc_c, hau, OptAuthMaxOk] using h : _ ∧ _).1) id)
  have hmk_leMax : a.macKey.length ≠ 0 → a.macKey.length ≤ MAX_MALLOC_REQ := fun hnz =>
    req_le_max_of_phys_avail (by simp only [hnz, optAllocPhysCost, ↓reduceIte] at hpn_eq; omega)
      (hmax.imp (fun h => (by simpa [V1StateAuthMaxOk, hpb, huc_c, hau, OptAuthMaxOk] using h : _ ∧ _).2) id)
  v2_step_br spqrStatesFromPb_ir_133
  v2_clone_vec_fast hctx, c.deps, m, bRk, a.rootKey, cRk, vrk, c.physAvail, c.slotsAvail, hheap, hrkB,
    (hrk_leMax (by omega)), (by omega), (by omega),
    spqrStatesFromPb_ir_384, spqrStatesFromPb_ir_134, spqrStatesFromPb_ir_135, dstRk, hrkC => (
      v2_reclaim [hg224a h232u] => hg224
      v2_step_br spqrStatesFromPb_ir_385
      v2_clone_vec_fast hctx, c.deps, m, bMk, a.macKey, cMk, vmk,
        (c.physAvail - optAllocPhysCost a.rootKey.length),
        (c.slotsAvail - optAllocSlotsCost a.rootKey.length), hheap, hmkB,
        (hmk_leMax (by omega)), (by omega), (by omega),
        spqrStatesFromPb_ir_419, spqrStatesFromPb_ir_386, spqrStatesFromPb_ir_387, dstMk, hmkC => (
          iApply (arm6_b420_free c v u a bHdr bRk bMk dstRk dstMk dCap _ cHdr cRk cMk dSrc32
            (c.physAvail - optAllocPhysCost a.rootKey.length - optAllocPhysCost a.macKey.length)
            (c.slotsAvail - optAllocSlotsCost a.rootKey.length - optAllocSlotsCost a.macKey.length)
            hpb huc_c hhdr64 hau vhdr vrk vmk hd32
            (by (try repeat rw [fmov_roundtrip_trunc64]); exact hv8_0)
            (by omega) (by omega) (by omega) (by omega) hdecOk)
          v2_frame!))

private abbrev Arm6UcSpec (m : MallocngIface onExit pl) (v : V1State.Chunked.HeaderReceived)
    (u80 : List (BitVec 8)) (ucHeap : SepProp) : Prop :=
  match v.uc with
  | none => word64OfBytesLE (readSlice u80 0 8) 0 = vecNoneNicheWord ∧ ucHeap = emp
  | some u => ∃ (cHdr : Nat) (bHdr : BitVec 64),
      VecProps bHdr u.hdr cHdr ∧
      word64OfBytesLE (readSlice u80 0 8) 0 = BitVec.ofNat 64 cHdr ∧
      word64OfBytesLE (readSlice u80 8 8) 0 = bHdr ∧
      word64OfBytesLE (readSlice u80 16 8) 0 = BitVec.ofNat 64 u.hdr.length ∧
      word64OfBytesLE (readSlice u80 72 8) 0 = u.epoch ∧
      (match u.auth with
       | none => word64OfBytesLE (readSlice u80 24 8) 0 = vecNoneNicheWord ∧
           ucHeap = IteBuf m bHdr u.hdr cHdr
       | some a => ∃ (cRk cMk : Nat) (bRk bMk : BitVec 64),
           VecProps bRk a.rootKey cRk ∧ VecProps bMk a.macKey cMk ∧
           word64OfBytesLE (readSlice u80 24 8) 0 = BitVec.ofNat 64 cRk ∧
           word64OfBytesLE (readSlice u80 32 8) 0 = bRk ∧
           word64OfBytesLE (readSlice u80 40 8) 0 = BitVec.ofNat 64 a.rootKey.length ∧
           word64OfBytesLE (readSlice u80 48 8) 0 = BitVec.ofNat 64 cMk ∧
           word64OfBytesLE (readSlice u80 56 8) 0 = bMk ∧
           word64OfBytesLE (readSlice u80 64 8) 0 = BitVec.ofNat 64 a.macKey.length ∧
           ucHeap = (IteBuf m bRk a.rootKey cRk ∗ IteBuf m bMk a.macKey cMk ∗
             IteBuf m bHdr u.hdr cHdr))

omit [SepPersistent ctx] in
private theorem arm6_flatten_uc (v : V1State.Chunked.HeaderReceived) :
    OptUnchunkedHeaderReceivedPBOwn m.Block (c.pbPtr + 8#64) .full v.uc ⊢
      ∃ₛ u80 : List (BitVec 8), ∃ₛ ucHeap : SepProp,
        ⌜u80.length = 80 ∧ Arm6UcSpec m v u80 ucHeap⌝ ∗ ptsTo (c.pbPtr + 8#64) .full u80 ∗ ucHeap := by
  cases huc : v.uc with
  | none =>
    dsimp only [OptUnchunkedHeaderReceivedPBOwn]; iStart as ⟨%t72, %ht, hn, htP⟩
    iExists (leBytes64 vecNoneNicheWord ++ t72); iExists emp; iSplitL []
    · iPureIntro; dsimp only [Arm6UcSpec]; simp only [huc]
      exact ⟨by simp [ht.2], word64_readSlice_0_leBytes64 _ _, trivial⟩
    · have hm := merge_pts_off (base := c.pbPtr) (o1 := 8) (o2 := 16) (n1 := 8) (n2 := 72)
        (leBytes64 vecNoneNicheWord) t72 (leBytes64_length _) ht.2
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at hm ⊢
      iCombine hn htP as hall; rw [hm]; iFrame!
  | some u =>
    dsimp only [OptUnchunkedHeaderReceivedPBOwn, UnchunkedHeaderReceivedPBOwn]
    iStart as [%_huB [hhdr [hauth hepoch]]]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at *
    iDestruct (v2_flatten_byteVec24 m (c.pbPtr + 8#64) u.hdr) with [hhdr] as
      ⟨%hdr24, %cHdr, %bHdr, %hhP, hhdrP, hhdrB⟩
    iDestruct (v2_flatten_optAuth48 m (c.pbPtr + 32#64) u.auth) with [hauth] as
      ⟨%a48, %aH, %haP, haP, haB⟩
    rcases hhP with ⟨hhdr24, vhdr, _, hh0, hh8, hh16⟩; rcases haP with ⟨ha48, haSpec⟩
    set u80 := hdr24 ++ a48 ++ leBytes64 u.epoch
    have hu80 : u80.length = 80 := by simp [u80, hhdr24, ha48]
    have hmerg : (ptsTo (c.pbPtr + 8#64) .full hdr24 ∗ ptsTo (c.pbPtr + 32#64) .full a48 ∗
        ptsTo (c.pbPtr + 80#64) .full (leBytes64 u.epoch)) = ptsTo (c.pbPtr + 8#64) .full u80 := by
      rw [merge_pts_off (base := c.pbPtr) (o1 := 32) (o2 := 80) (n1 := 48) (n2 := 8)
            a48 _ ha48 (leBytes64_length _),
          merge_pts_off (base := c.pbPtr) (o1 := 8) (o2 := 32) (n1 := 24) (n2 := 56)
            hdr24 _ hhdr24 (by simp [ha48])]
      simp only [u80, List.append_assoc]
    have hh_r (o : Nat) (ho : o + 8 ≤ 24) : readSlice u80 o 8 = readSlice hdr24 o 8 := by
      dsimp only [u80]; rw [List.append_assoc, readSlice_append_left (by omega)]
    have ha_r (o : Nat) (ho : o + 8 ≤ 48) : readSlice u80 (24 + o) 8 = readSlice a48 o 8 := by
      dsimp only [u80]
      rw [readSlice_append_left (by simp [hhdr24, ha48]; omega), readSlice_append_right (by omega),
        hhdr24, show 24 + o - 24 = o by omega]
    have hep : word64OfBytesLE (readSlice u80 72 8) 0 = u.epoch := by
      dsimp only [u80]
      rw [word64_readSlice_append_right (by simp [hhdr24, ha48]),
        show (hdr24 ++ a48).length = 72 by simp [hhdr24, ha48], Nat.sub_self]
      exact word64_readSlice_leBytes64_exact _
    iCombine hhdrP haP hepoch as hall; simp only [sepConj_assoc]; rw [hmerg]
    cases hau : u.auth with
    | none =>
      simp only [OptAuthFlatSpec, hau] at haSpec; rcases haSpec with ⟨hw24, rfl⟩
      iExists u80; iExists (IteBuf m bHdr u.hdr cHdr); iSplitL []
      · iPureIntro; dsimp only [Arm6UcSpec]; simp only [huc, hau]
        exact ⟨hu80, cHdr, bHdr, vhdr, by rw [hh_r 0 (by decide)]; exact hh0,
          by rw [hh_r 8 (by decide)]; exact hh8, by rw [hh_r 16 (by decide)]; exact hh16,
          hep, by rw [ha_r 0 (by decide)]; exact hw24, rfl⟩
      · iFrame!
    | some a =>
      simp only [OptAuthFlatSpec, hau] at haSpec
      rcases haSpec with ⟨cRk, cMk, bRk, bMk, vrk, vmk, hrc, hrb, hrl, hmc, hmb, hml, rfl⟩
      iExists u80
      iExists (IteBuf m bRk a.rootKey cRk ∗ IteBuf m bMk a.macKey cMk ∗ IteBuf m bHdr u.hdr cHdr)
      iSplitL []
      · iPureIntro; dsimp only [Arm6UcSpec]; simp only [huc, hau]
        exact ⟨hu80, cHdr, bHdr, vhdr, by rw [hh_r 0 (by decide)]; exact hh0,
          by rw [hh_r 8 (by decide)]; exact hh8, by rw [hh_r 16 (by decide)]; exact hh16,
          hep, cRk, cMk, bRk, bMk, vrk, vmk,
          by rw [ha_r 0 (by decide)]; exact hrc, by rw [ha_r 8 (by decide)]; exact hrb,
          by rw [ha_r 16 (by decide)]; exact hrl, by rw [ha_r 24 (by decide)]; exact hmc,
          by rw [ha_r 32 (by decide)]; exact hmb, by rw [ha_r 40 (by decide)]; exact hml, rfl⟩
      · iFrame!

private theorem arm6_b212_err (v : V1State.Chunked.HeaderReceived)
    (u : V1State.Unchunked.HeaderReceived) (bHdr dCap x24' x28' : BitVec 64) (v8' : BitVec 128)
    (cHdr : Nat) (dSrc32 : List (BitVec 8))
    (herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode))
    (vhdr : VecProps bHdr u.hdr cHdr) (hd32 : dSrc32.length = 32) :
    (c.base c.physAvail c.slotsAvail ∗ IteBuf m bHdr u.hdr cHdr ∗
      OptDecHeap m.Block v.receivingEk dCap dSrc32 ∗
      ptsToUninit c.a0 120 ∗ U0 c.a0 120 8 ∗ W0 c.a0 128 (BitVec.ofNat 64 u.hdr.length) ∗
      U0 c.a0 136 8 ∗ U0 c.a0 144 8 ∗ U0 c.a0 152 16 ∗ U0 c.a0 168 8 ∗ U0 c.a0 176 40 ∗
      U0 c.a0 216 8 ∗ U0 c.a0 224 8 ∗ U0 c.a0 232 8 ∗ U0 c.a0 240 8 ∗ U0 c.a0 248 2064 ∗
      ptsToUninit c.a1 8) ⊢
      c.wp 212 [.i64 (BitVec.ofNat 64 cHdr), .i64 bHdr, .i64 x24',
        .i64 (word64OfBytesLE (readSlice dSrc32 24 8) 0), .i64 dCap, .i64 c.sretPtr, .i64 x28',
        .i64 (word64OfBytesLE (readSlice dSrc32 8 8) 0),
        .i64 (word64OfBytesLE (readSlice dSrc32 0 8) 0), .v128 v8'] := by
  v2_unfold
  iStart as [[#hctx [hsretU [hpbAll hheap]]] hhdrB hdecH hg0 h120u h128 hg136 h144u hg152 h168u
    hg176 h216u hg224a h232u h240u hg248 ha1]
  have hpack_sd : ∀ (x28'' : BitVec 64),
      Arm6ErrPack c.sretPtr (Arm64.evalBitfield .W64 .BFM (BitVec.zeroExtend 64 0#32) x24' 56 55)
        x28'' .stateDecode :=
    fun x28'' wf8 => pack_err_3u64_sd_p c.sretPtr _ wf8 x28'' c.hsret (by simpa using bfi_zero_trunc8_v2 x24')
  iMod (iteBuf_to_uninit m bHdr u.hdr cHdr vhdr) with [hhdrB] as hhdrD
  v2_step_br spqrStatesFromPb_ir_212
  by_cases hc : cHdr = 0
  · iDestruct (ite_emp_eq_zero hc) with [hhdrD] as _; wp_br_true (ofNat64_beq_zero_true hc)
    v2_step_jmp spqrStatesFromPb_ir_303
    v2_step_jmp_hi spqrStatesFromPb_ir_433
    v2_reclaim [hg0 h120u h128 hg136 h144u hg152 h168u hg176 h216u hg224a h232u h240u hg248] => ha0
    iApply (arm6_err_434 c dCap _ _ _ _ v.receivingEk dSrc32 .stateDecode c.physAvail c.slotsAvail
      ⟨herr_pb, Nat.sub_le _ _, Nat.sub_le _ _⟩ (by cases v.receivingEk <;> simp [hd32]) (hpack_sd _))
    v2_frame!
  · iDestruct (ite_emp_ne_zero hc) with [hhdrD] as [hu hblk]
    wp_br_false (ofNat64_beq_zero_false vhdr.hc63 hc)
    v2_step_jmp spqrStatesFromPb_ir_213
    v2_auto_ops spqrStatesFromPb_ir_423
    v2_dealloc hctx, c.deps, bHdr, cHdr, c.physAvail, c.slotsAvail, hu, hblk, hheap, vhdr.hne
    v2_auto_steps; v2_term spqrStatesFromPb_ir_423; v2_jump_fast
    v2_step_br spqrStatesFromPb_ir_424; wp_br_t
    v2_step_jmp_hi spqrStatesFromPb_ir_433
    v2_reclaim [hg0 h120u h128 hg136 h144u hg152 h168u hg176 h216u hg224a h232u h240u hg248] => ha0
    iApply (arm6_err_434 c dCap _ _ _ _ v.receivingEk dSrc32 .stateDecode c.physAvail c.slotsAvail
      ⟨herr_pb, Nat.sub_le _ _, Nat.sub_le _ _⟩ (by cases v.receivingEk <;> simp [hd32]) (hpack_sd _))
    v2_frame!

private theorem arm6_b130_check (v : V1State.Chunked.HeaderReceived)
    (u80 dSrc32 : List (BitVec 8)) (dCap : BitVec 64) (ucHeap : SepProp)
    (hpb : c.pb.innerState = some (.headerReceived v))
    (hmax : V1StateAuthMaxOk c.pb ∨ c.physAvail ≤ MAX_MALLOC_REQ)
    (hpa_ge : statesFromPbPhysNeed c.deps c.pb ≤ c.physAvail)
    (hsa_ge : statesFromPbSlotsNeed c.deps c.pb ≤ c.slotsAvail)
    (hd32 : dSrc32.length = 32) (hucSpec : Arm6UcSpec m v u80 ucHeap)
    (hdecOk : match v.receivingEk with | none => True | some d => d.ptsNeeded = 0x240#32) :
    (c.base c.physAvail c.slotsAvail ∗ ucHeap ∗ OptDecHeap m.Block v.receivingEk dCap dSrc32 ∗
      ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 130 [.i64 (word64OfBytesLE (readSlice u80 0 8) 0),
        .i64 (word64OfBytesLE (readSlice u80 16 8) 0), .i64 dCap,
        .i64 (word64OfBytesLE (readSlice u80 24 8) 0), .i64 c.sretPtr, .i64 c.pbPtr,
        .i64 (word64OfBytesLE (readSlice dSrc32 8 8) 0),
        .i64 (word64OfBytesLE (readSlice u80 72 8) 0),
        .i64 (word64OfBytesLE (readSlice u80 8 8) 0),
        .i64 (word64OfBytesLE (readSlice u80 40 8) 0),
        .i64 (word64OfBytesLE (readSlice dSrc32 0 8) 0),
        .i64 (word64OfBytesLE (readSlice u80 48 8) 0),
        .i64 (word64OfBytesLE (readSlice u80 32 8) 0),
        .i64 (word64OfBytesLE (readSlice dSrc32 24 8) 0),
        .i64 (word64OfBytesLE (readSlice u80 64 8) 0),
        .i64 (word64OfBytesLE (readSlice u80 56 8) 0),
        .v128 (BitVec.zeroExtend 128 (word64OfBytesLE (readSlice dSrc32 16 8) 0))] := by
  v2_unfold; iStart as [[#hctx [hsretU [hpbAll hheap]]] hucH hdecH ha0 ha1]
  v2_step_br spqrStatesFromPb_ir_130; dsimp only [Arm6UcSpec] at hucSpec
  cases huc_c : v.uc with
  | none =>
    simp only [huc_c] at hucSpec; rcases hucSpec with ⟨hw0, rfl⟩; rw [hw0]; wp_br_t
    v2_step_jmp spqrStatesFromPb_ir_199
    have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
      cases hdec_c : v.receivingEk with
      | none =>
        simp [States.from_pb, hpb,
          CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.from_pb,
          hdec_c, huc_c, Bind.bind, Except.bind, Functor.map, Except.map]
      | some d =>
        simp only [hdec_c] at hdecOk
        simp [States.from_pb, hpb,
          CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.from_pb,
          hdec_c, hdecOk, ENCAPSULATION_KEY_SIZE, huc_c,
          Bind.bind, Except.bind, Functor.map, Except.map]
    iApply (arm6_err_434 c dCap _ _ 0#64 _ v.receivingEk dSrc32 .stateDecode c.physAvail c.slotsAvail
      ⟨herr_pb, Nat.sub_le _ _, Nat.sub_le _ _⟩ (by cases v.receivingEk <;> simp [hd32])
      (fun wf8 => pack_err_3u64_sd_p c.sretPtr 0#64 wf8 _ c.hsret rfl))
    v2_frame!
  | some u =>
    simp only [huc_c] at hucSpec; rcases hucSpec with ⟨cHdr, bHdr, vhdr, hw0, hw8, hw16, hw72, hauSpec⟩
    rw [hw0, hw8, hw16, hw72]; wp_br_false (addPState_eq_false_of_lt63 vhdr.hc63)
    v2_split_u ha0, c.a0, [120, 8, 8, 8, 8, 16, 8, 40, 8, 8, 8, 8, 2064] =>
      [hg0 [h120u [h128u [hg136 [h144u [hg152 [h168u [hg176 [h216u [hg224a [h232u [h240u hg248]]]]]]]]]]]]
    v2_step_br spqrStatesFromPb_ir_131
    by_cases hhdr64 : u.hdr.length = 64
    · rw [hhdr64]; wp_br_f
      v2_step_br spqrStatesFromPb_ir_132
      cases hau : u.auth with
      | none =>
        simp only [hau] at hauSpec; rcases hauSpec with ⟨hw24, rfl⟩; rw [hw24]; wp_br_t
        have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
          cases hdec_c : v.receivingEk with
          | none =>
            simp [States.from_pb, hpb,
              CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.from_pb,
              hdec_c, huc_c, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.from_pb,
              hhdr64, HEADER_SIZE, hau, Bind.bind, Except.bind, Functor.map, Except.map]
          | some d =>
            simp only [hdec_c] at hdecOk
            simp [States.from_pb, hpb,
              CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.from_pb,
              hdec_c, hdecOk, ENCAPSULATION_KEY_SIZE, huc_c,
              CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.from_pb,
              hhdr64, HEADER_SIZE, hau, Bind.bind, Except.bind, Functor.map, Except.map]
        iApply (arm6_b212_err c v u bHdr dCap _ _ _ cHdr dSrc32 herr_pb vhdr hd32)
        rw [hhdr64]; v2_frame!
      | some a =>
        simp only [hau] at hauSpec
        rcases hauSpec with ⟨cRk, cMk, bRk, bMk, vrk, vmk, hw24, hw32, hw40, hw48, hw56, hw64, rfl⟩
        rw [hw24, hw32, hw40, hw48, hw56, hw64]; wp_br_false (addPState_eq_false_of_lt63 vrk.hc63)
        iDestruct hucH as [hrkB [hmkB hhdrB]]
        iApply (arm6_b133_clone c v u a bHdr bRk bMk dCap cHdr cRk cMk dSrc32
          hpb hmax hpa_ge hsa_ge huc_c hhdr64 hau vhdr vrk vmk hd32 hdecOk)
        rw [hhdr64]; v2_frame!
    · have hne_bv : BitVec.ofNat 64 u.hdr.length ≠ 64#64 := fun h => by
        have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this
        have := vhdr.hle; have := vhdr.hc63; omega
      wp_br_true (subPState64_ne_true_of_ne hne_bv)
      have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
        cases hdec_c : v.receivingEk with
        | none =>
          simp [States.from_pb, hpb,
            CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.from_pb,
            hdec_c, huc_c, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.from_pb,
            hhdr64, HEADER_SIZE, Bind.bind, Except.bind, Functor.map, Except.map]
        | some d =>
          simp only [hdec_c] at hdecOk
          simp [States.from_pb, hpb,
            CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.from_pb,
            hdec_c, hdecOk, ENCAPSULATION_KEY_SIZE, huc_c,
            CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.HeaderReceived.from_pb,
            hhdr64, HEADER_SIZE, Bind.bind, Except.bind, Functor.map, Except.map]
      v2_step_br spqrStatesFromPb_ir_207
      cases hau : u.auth with
      | none =>
        simp only [hau] at hauSpec; rcases hauSpec with ⟨hw24, rfl⟩; rw [hw24]; wp_br_t
        iApply (arm6_b212_err c v u bHdr dCap _ _ _ cHdr dSrc32 herr_pb vhdr hd32); v2_frame!
      | some a =>
        simp only [hau] at hauSpec
        rcases hauSpec with ⟨cRk, cMk, bRk, bMk, vrk, vmk, hw24, hw32, _, hw48, hw56, _, rfl⟩
        rw [hw24, hw32, hw48, hw56]; wp_br_false (addPState_eq_false_of_lt63 vrk.hc63)
        iDestruct hucH as [hrkB [hmkB hhdrB]]
        v2_step_br spqrStatesFromPb_ir_208
        v2_opt_dealloc_ite hctx, c.deps, m, bRk, a.rootKey, cRk, vrk, c.physAvail, c.slotsAvail,
          hrkB, hheap, spqrStatesFromPb_ir_209 => (
            v2_step_br spqrStatesFromPb_ir_210
            v2_opt_dealloc_ite hctx, c.deps, m, bMk, a.macKey, cMk, vmk, c.physAvail, c.slotsAvail,
              hmkB, hheap, spqrStatesFromPb_ir_211 => (
                iApply (arm6_b212_err c v u bHdr dCap _ _ _ cHdr dSrc32 herr_pb vhdr hd32); v2_frame!))

end Arm6

/-- Top-level V2 theorem for Arm 6 (`HeaderReceived`, entry block `B63`). -/
theorem wp_arm6_headerReceived {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (allocaBase : Nat → BitVec 64) (pbPtr sretPtr : BitVec 64)
    (pb : V1State) (physAvail slotsAvail : Nat) (v : V1State.Chunked.HeaderReceived)
    (hab : AllocaBaseBoundsOk spqrStatesFromPbIR.allocas allocaBase)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hpb : pb.innerState = some (.headerReceived v))
    (hmax : V1StateAuthMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hpa_ge : statesFromPbPhysNeed deps pb ≤ physAvail)
    (hsa_ge : statesFromPbSlotsNeed deps pb ≤ slotsAvail) :
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗
      ptsToUninit pbPtr 8 ∗ ChunkedHeaderReceivedPBOwn m.Block (pbPtr + 8#64) .full v ∗
      ptsToUninit (pbPtr + 0x80#64) 0x60 ∗
      m.Heap physAvail slotsAvail ∗
      ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 63 [.i64 pbPtr, .i64 sretPtr] := by
  let c : @StatesV2Ctx F onExit pl ctx m :=
    ⟨deps, allocaBase, pbPtr, sretPtr, pb, physAvail, slotsAvail, hab, hsret⟩
  iStart as [#hctx hsretU hpb0 hchunk hpbHi hheap ha0 ha1]
  dsimp only [ChunkedHeaderReceivedPBOwn]; iDestruct hchunk as [%_hchunkB [hucOwn hdecOwn]]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  iDestruct (unpack_optPolyDecPB m.Block (pbPtr + 0x58#64) v.receivingEk) with [hdecOwn] as
    ⟨%dCap, %dSrc32, %hd32P, hdCapP, hdSrcP, hdecH⟩
  have hd32 : dSrc32.length = 32 := hd32P.2
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  iDestruct (arm6_flatten_uc c v) with [hucOwn] as ⟨%u80, %ucHeap, %hu80P, hu80P_pts, hucH⟩
  rcases hu80P with ⟨hu80_len, hucSpec⟩
  set pb120 := u80 ++ leBytes64 dCap ++ dSrc32
  have hpb120_len : pb120.length = 120 := by simp [pb120, hu80_len, hd32]
  have hpb120_m : (ptsTo (pbPtr + 8#64) .full u80 ∗ ptsTo (pbPtr + 0x58#64) .full (leBytes64 dCap) ∗
      ptsTo (pbPtr + 0x60#64) .full dSrc32) = ptsTo (pbPtr + 8#64) .full pb120 := by
    rw [merge_pts_off (base := pbPtr) (o1 := 0x58) (o2 := 0x60) (n1 := 8) (n2 := 32)
          (leBytes64 dCap) dSrc32 (leBytes64_length _) hd32,
        merge_pts_off (base := pbPtr) (o1 := 8) (o2 := 0x58) (n1 := 80) (n2 := 40)
          u80 _ hu80_len (by simp [hd32])]
    simp only [pb120, List.append_assoc]
  dsimp only [ptsToU64]; iCombine hu80P_pts hdCapP hdSrcP as hpb120P
  simp only [sepConj_assoc]; rw [hpb120_m]
  v2_step_br spqrStatesFromPb_ir_63
  have hru (o : Nat) (ho : o + 8 ≤ 80) :
      word64OfBytesLE (readSlice pb120 o 8) 0 = word64OfBytesLE (readSlice u80 o 8) 0 := by
    dsimp only [pb120]; rw [List.append_assoc, word64_readSlice_append_left (by omega)]
  have hrdCap : word64OfBytesLE (readSlice pb120 80 8) 0 = dCap := by
    dsimp only [pb120]
    rw [word64_readSlice_append_left (by simp [hu80_len]),
      word64_readSlice_append_right (by omega), hu80_len, Nat.sub_self,
      show readSlice (leBytes64 dCap) 0 8 = leBytes64 dCap by unfold readSlice; simp,
      AtomSep.Pure.word64OfBytesLE_leBytes64]
  have hrd (o : Nat) (ho : o + 8 ≤ 32) :
      word64OfBytesLE (readSlice pb120 (88 + o) 8) 0 = word64OfBytesLE (readSlice dSrc32 o 8) 0 := by
    dsimp only [pb120]
    rw [word64_readSlice_append_right (by simp [hu80_len]),
      show (u80 ++ leBytes64 dCap).length = 88 by simp [hu80_len], show 88 + o - 88 = o by omega]
  rw [hrdCap, hru 0 (by decide), hru 8 (by decide), hru 16 (by decide), hru 24 (by decide),
    hru 32 (by decide), hru 40 (by decide), hru 48 (by decide), hru 56 (by decide),
    hru 64 (by decide), hru 72 (by decide), hrd 0 (by decide), hrd 8 (by decide),
    hrd 16 (by decide), hrd 24 (by decide)]
  cases hdec_c : v.receivingEk with
  | none =>
    dsimp only [OptDecHeap, hdec_c]; iDestruct hdecH as %hdNone; rw [hdNone]; wp_br_t
    v2_reclaim [hpb0 hpb120P hpbHi] => hpbAll
    iApply (arm6_b130_check c v u80 dSrc32 vecNoneNicheWord ucHeap hpb hmax hpa_ge hsa_ge
      hd32 hucSpec (by simp [hdec_c]))
    v2_frame!; simp only [OptDecHeap, hdec_c]; iPureIntro; trivial
  | some d =>
    iDestruct (unpack_optDecHeap_some m d dCap dSrc32) with [hdecH] as ⟨%capD, %bufD, %hdP, hnest⟩
    rcases hdP with ⟨hc59, hleD, hneD, rfl, hd0, hd8, hd16, ht25⟩
    wp_br_false (addPState_eq_false_of_lt63 (by omega))
    v2_step_br spqrStatesFromPb_ir_64
    v2_reclaim [hpb0 hpb120P hpbHi] => hpbAll
    have hpts_ld : word32OfBytesLE (readSlice pb120 104 4) 0 = d.ptsNeeded := by
      have h4 : readSlice pb120 104 4 = leBytes32 d.ptsNeeded := by
        dsimp only [pb120]; unfold readSlice
        rw [List.drop_append, List.drop_of_length_le (by simp [hu80_len]),
          show (u80 ++ leBytes64 (BitVec.ofNat 64 capD)).length = 88 by simp [hu80_len],
          show 104 - 88 = 16 from rfl, List.nil_append]
        exact hd16
      rw [h4]; exact AtomSep.Pure.word32OfBytesLE_leBytes32 d.ptsNeeded
    by_cases h240 : d.ptsNeeded = 0x240#32
    · rw [hpts_ld, h240]; wp_br_t
      iDestruct (v2_pack_optDecHeap_some m d capD bufD dSrc32 hc59 ht25) with [hnest] as hdecO
      iApply (arm6_b130_check c v u80 dSrc32 (BitVec.ofNat 64 capD) ucHeap hpb hmax hpa_ge hsa_ge
        hd32 hucSpec (by simp [hdec_c, h240]))
      rw [hdec_c]; v2_frame!
    · rw [hpts_ld]; wp_br_false (subPState32_eq_false h240)
      dsimp only [Arm6UcSpec] at hucSpec
      have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .msgDecode) := by
        have h240_nat : d.ptsNeeded.toNat ≠ 576 := fun h => h240 (BitVec.eq_of_toNat_eq h)
        simp [States.from_pb, hpb,
          CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.from_pb,
          hdec_c, h240_nat, ENCAPSULATION_KEY_SIZE, Bind.bind, Except.bind, Functor.map, Except.map]
      have hpack_md : ∀ (x28' : BitVec 64), Arm6ErrPack sretPtr 2#64 x28' .msgDecode :=
        fun x28' wf8 => pack_err_3u64_md_p sretPtr 2#64 wf8 x28' hsret rfl
      have hB164 : ∀ (x28' : BitVec 64), (c.base physAvail slotsAvail ∗ ptsToUninit c.a0 2312 ∗
          ptsToUninit c.a1 8 ∗ IteNestedBuf m bufD d.pts capD) ⊢
          c.wp 164 [.i64 (word64OfBytesLE (readSlice dSrc32 8 8) 0), .i64 (BitVec.ofNat 64 capD),
            .i64 (word64OfBytesLE (readSlice dSrc32 0 8) 0), .i64 sretPtr, .i64 x28'] := by
        intro x28'; v2_unfold; iStart as [[#hctx [hsretU [hpbAll hheap]]] ha0 ha1 hnest]
        v2_step_jmp spqrStatesFromPb_ir_164
        rw [hd0, hd8, show BitVec.zeroExtend 64 2#32 = 2#64 from rfl]
        iApply (arm6_drop_pts_435 c d capD bufD 2#64 x28' .msgDecode physAvail slotsAvail
          ⟨herr_pb, Nat.sub_le _ _, Nat.sub_le _ _⟩ hleD hc59 hneD (hpack_md x28'))
        v2_frame!
      v2_step_br spqrStatesFromPb_ir_65
      cases huc_c : v.uc with
      | none =>
        simp only [huc_c] at hucSpec; rcases hucSpec with ⟨hw0, rfl⟩; rw [hw0]; wp_br_t
        iApply (hB164 _); v2_frame!
      | some u =>
        simp only [huc_c] at hucSpec; rcases hucSpec with ⟨cHdr, bHdr, vhdr, hw0, hw8, _, _, hauSpec⟩
        rw [hw0, hw8]; wp_br_false (addPState_eq_false_of_lt63 vhdr.hc63)
        have hB71 : ∀ (x28' : BitVec 64), (c.base physAvail slotsAvail ∗ ptsToUninit c.a0 2312 ∗
            ptsToUninit c.a1 8 ∗ IteNestedBuf m bufD d.pts capD ∗ IteBuf m bHdr u.hdr cHdr) ⊢
            c.wp 71 [.i64 (BitVec.ofNat 64 cHdr), .i64 bHdr,
              .i64 (word64OfBytesLE (readSlice dSrc32 8 8) 0), .i64 (BitVec.ofNat 64 capD),
              .i64 (word64OfBytesLE (readSlice dSrc32 0 8) 0), .i64 sretPtr, .i64 x28'] := by
          intro x28'; v2_unfold; iStart as [[#hctx [hsretU [hpbAll hheap]]] ha0 ha1 hnest hhdrB]
          iMod (iteBuf_to_uninit m bHdr u.hdr cHdr vhdr) with [hhdrB] as hhdrD
          v2_step_br spqrStatesFromPb_ir_71
          by_cases hc : cHdr = 0
          · iDestruct (ite_emp_eq_zero hc) with [hhdrD] as _; wp_br_true (ofNat64_beq_zero_true hc)
            iApply (hB164 _); v2_frame!
          · iDestruct (ite_emp_ne_zero hc) with [hhdrD] as [hu hblk]
            wp_br_false (ofNat64_beq_zero_false vhdr.hc63 hc)
            v2_auto_ops spqrStatesFromPb_ir_72
            v2_dealloc hctx, deps, bHdr, cHdr, physAvail, slotsAvail, hu, hblk, hheap, vhdr.hne
            v2_auto_steps; v2_term spqrStatesFromPb_ir_72; v2_jump_fast
            rw [hd0, hd8, show BitVec.zeroExtend 64 2#32 = 2#64 from rfl]
            iApply (arm6_drop_pts_435 c d capD bufD 2#64 x28' .msgDecode physAvail slotsAvail
              ⟨herr_pb, Nat.sub_le _ _, Nat.sub_le _ _⟩ hleD hc59 hneD (hpack_md x28'))
            v2_frame!
        v2_step_br spqrStatesFromPb_ir_66
        cases hau : u.auth with
        | none =>
          simp only [hau] at hauSpec; rcases hauSpec with ⟨hw24, rfl⟩; rw [hw24]; wp_br_t
          iApply (hB71 _); v2_frame!
        | some a =>
          simp only [hau] at hauSpec
          rcases hauSpec with ⟨cRk, cMk, bRk, bMk, vrk, vmk, hw24, hw32, _, hw48, hw56, _, rfl⟩
          rw [hw24, hw32, hw48, hw56]; wp_br_false (addPState_eq_false_of_lt63 vrk.hc63)
          iDestruct hucH as [hrkB [hmkB hhdrB]]
          v2_step_br spqrStatesFromPb_ir_67
          v2_opt_dealloc_ite hctx, deps, m, bRk, a.rootKey, cRk, vrk, physAvail, slotsAvail,
            hrkB, hheap, spqrStatesFromPb_ir_68 => (
              v2_step_br spqrStatesFromPb_ir_69
              v2_opt_dealloc_ite hctx, deps, m, bMk, a.macKey, cMk, vmk, physAvail, slotsAvail,
                hmkB, hheap, spqrStatesFromPb_ir_70 => (iApply (hB71 _); v2_frame!))

end LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group3
