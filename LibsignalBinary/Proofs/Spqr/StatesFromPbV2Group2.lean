/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.StatesFromPbV2Defs
import LibsignalBinary.Proofs.Spqr.StatesFromPbUtil

/-!
# SPQR v1.6.0 `States::from_pb` V2 Group 2 Arms (`Arm 5`, `Arm 9`)

Proves Arm 5 (`NoHeaderReceived`, `B56`, 44 blocks) and Arm 9 (`Ct1Acknowledged`, `B21`, 42 blocks)
on `spqrStatesFromPbIR` using `VDec.V2`, `AtomSep.IPM`, and shared `StatesFromPbV2Defs` combinators.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group2

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs SimdRegs
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_emp emp_sepConj sepConj_mono_left sepConj_mono_right
  sepExists_mono sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_elim_left pure_sepConj_intro_left
  ptsTo_append ptsTo_uninit_of_full ptsToUninit_add
)
open AtomSep.Pure (readSlice readSlice_length writeSlice)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (CallSpec AbiVal)
open VDec.IR (Val AllocaBaseBoundsOk)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Error PolyDecoder PolynomialDecoder ProtoPolynomialDecoder ProtoAuthenticator Authenticator
  V1State States StatesResult spqrPolyApi spqrAuthApi
  decoderFromPbStateDecode pbToProtoPolyDecoder HEADER_SIZE AUTHENTICATOR_MACSIZE
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (Ct1Sent)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn SpqrByteVecSliceOwn SpqrNestedByteVecOwn
  PolyDecoderOwn ProtoPolyDecoderOwn ProtoAuthenticatorOwn AuthenticatorOwn SpqrErrorOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  ChunkedCt1AcknowledgedPBOwn ChunkedNoHeaderReceivedPBOwn OptPolyDecoderPBOwn
  OptProtoAuthenticatorOwn OptUnchunkedCt1SentPBOwn OptUnchunkedNoHeaderReceivedPBOwn
  PolynomialDecoderPBOwn UnchunkedCt1SentEkReceivedPBOwn UnchunkedCt1SentPBOwn
  UnchunkedNoHeaderReceivedPBOwn nicheMinus2Word polyDecoderFromPb_isOk
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  Ct1SentResultOwn PolyDecoderFromPbOutOwn StatesOwn StatesResultOwn UnchunkedCt1SentOwn
  UnchunkedNoHeaderReceivedOwn polyErrTagByte
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (
  PolyDecCoreHeap ProtoPolyDecHeap NestedVecHeap
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (
  ct1SentFromPbAtom SpqrStatesFromPbPlacement SpqrStatesFromPbDeps
  V1StateAuthMaxOk OptAuthMaxOk optAllocPhysCost optAllocSlotsCost
  inlineAuthPhysCost inlineAuthSlotsCost add_ofNat_bound
  leBytes64_length ptsTo_leBytes64_pair pack_byteVec_hdr unchunkedCt1SentPB_eq_ct1SentEkRecvPB
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (
  statesFromPbPhysNeed statesFromPbSlotsNeed SpqrErrWitness pack_spqrErr_3u64
  optInlineAuthPhys optInlineAuthSlots optCallAuthPhys optCallAuthSlots optDecPhys optDecSlots
  spqrErrWitness_stateDecode spqrErrWitness_msgDecode
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (
  leBytes128_word128_readSlice16 leBytes64_word64_readSlice8 readSlice_adj_append
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbPack (
  pack_tail_1d0 pack_tail_218 pack_polyDecoder_u64Done sretBytes048_190 sretBytes060_190
  sretBytes090_190 merge_sret_048_190 merge_sret_090_190 sretBytes048_190_len
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (
  ClonedVecBuf clonedVecBuf_empty clonedVecBuf_nonempty pack_cloned_byteVec reclaim_clonedVecBuf
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUnchunkedCt (
  ct1SentFromPbPhysNeed ct1SentFromPbSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.AutoStatesFromEngine (
  VecProps IteBuf leBytes32_zext8_slice1 byte_getD_readSlice1 zext_trunc8_slice1
  pack_x28_bytes7_slices merge_pts_off
)
open LibsignalBinary.Proofs.Spqr.AutoStatesFromDecEngine (
  OptDecHeap unpack_optPolyDecPB repack_optPolyDec_some optDec_some_pure
  Ct1SentPBHeap unpack_unchunkedCt1SentPB repack_unchunkedCt1SentPB lsr8_reconstruct_u64
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbV2Defs (
  Ct1SentUcParts IteNestedBuf OptAuthFlatSpec P0 SWP StatesV2Ctx U0 V2OkStageGaps V2OkStageOwn
  V2SretWritten W0 addPState_eq_false_of_lt63 addPState_ls_false_niche1 addPState_ls_false_niche2
  addPState_ls_true_of_lt63 allocV2Spec allocV2_fnSpecAt byte0_append_drop1_u64 copy24_b1_q16_u8
  ct1SentFromPbV2Spec ct1SentFromPbV2_fnSpecAt deallocV2Spec deallocV2_fnSpecAt dropGlueV2Spec
  dropPbCt1EkV2_fnSpecAt fmov_roundtrip_trunc64 iteBuf_close_ne iteBuf_open_ne iteBuf_to_uninit
  ite_emp_eq_zero ite_emp_ne_zero leBytes128_length leBytes128_simdIns64_hi leBytes32_length
  leBytes64_word64_exact list_headD_eq_getD0 memcpyV2Spec memcpyV2_fnSpecAt mkOk429Regs
  mul24_shl_eq ofNat64_beq_zero_false ofNat64_beq_zero_true ofNat64_bne_zero_true
  polyDecFromPbV2Spec polyDecFromPbV2_fnSpecAt ptsTo_merge_eq readSlice_append_left
  readSlice_append_right shimV2Spec shimV2_fnSpecAt subPState32_eq_false
  subPState_cc_false_of_lt63 subPState_cc_true_niche1 subPState_cc_true_niche2
  trunc8_word64_1byte unpack_ct1SentUcOwn_v2 unpack_optDecHeap_some unpack_polyDecFromPb_ok
  unpack_spqrErr_3u64_v2 v2_flatten_optAuth48 v2_polyDec_merge_400 v2_split_400_to_s770
  v2_stage_merge_s250_L v2_stage_merge_s360 v2_x28_eq_v1_x28
  word64_readSlice_0_leBytes64 word64_readSlice_append_left word64_readSlice_append_right
  wp_drop_byteVecSlice_body wp_err_443 wp_ok_429 writeSlice_length_eq writeSlice_take_exact
  ws_s360_hi_take15 ws_s360_lo_rev_take23 ws_s360_lo_take23 zext64_zext32_8
)
open GeneratedLean.VDec.SpqrStatesFromPbDecomp (
  spqrStatesFromPbIR
  spqrStatesFromPb_ir_56 spqrStatesFromPb_ir_57 spqrStatesFromPb_ir_58 spqrStatesFromPb_ir_59
  spqrStatesFromPb_ir_60 spqrStatesFromPb_ir_61 spqrStatesFromPb_ir_62
  spqrStatesFromPb_ir_128 spqrStatesFromPb_ir_129 spqrStatesFromPb_ir_163
  spqrStatesFromPb_ir_165 spqrStatesFromPb_ir_166 spqrStatesFromPb_ir_167
  spqrStatesFromPb_ir_277 spqrStatesFromPb_ir_278 spqrStatesFromPb_ir_279 spqrStatesFromPb_ir_280
  spqrStatesFromPb_ir_281 spqrStatesFromPb_ir_282 spqrStatesFromPb_ir_283 spqrStatesFromPb_ir_284
  spqrStatesFromPb_ir_285 spqrStatesFromPb_ir_286 spqrStatesFromPb_ir_287 spqrStatesFromPb_ir_288
  spqrStatesFromPb_ir_289 spqrStatesFromPb_ir_290 spqrStatesFromPb_ir_291 spqrStatesFromPb_ir_292
  spqrStatesFromPb_ir_293 spqrStatesFromPb_ir_297 spqrStatesFromPb_ir_298 spqrStatesFromPb_ir_299
  spqrStatesFromPb_ir_350 spqrStatesFromPb_ir_351 spqrStatesFromPb_ir_352 spqrStatesFromPb_ir_353
  spqrStatesFromPb_ir_451 spqrStatesFromPb_ir_452 spqrStatesFromPb_ir_453 spqrStatesFromPb_ir_454
  spqrStatesFromPb_ir_21 spqrStatesFromPb_ir_22 spqrStatesFromPb_ir_23 spqrStatesFromPb_ir_24
  spqrStatesFromPb_ir_110 spqrStatesFromPb_ir_111 spqrStatesFromPb_ir_112 spqrStatesFromPb_ir_113
  spqrStatesFromPb_ir_114 spqrStatesFromPb_ir_115 spqrStatesFromPb_ir_182 spqrStatesFromPb_ir_195
  spqrStatesFromPb_ir_225 spqrStatesFromPb_ir_226 spqrStatesFromPb_ir_227 spqrStatesFromPb_ir_228
  spqrStatesFromPb_ir_232 spqrStatesFromPb_ir_233 spqrStatesFromPb_ir_312 spqrStatesFromPb_ir_313
  spqrStatesFromPb_ir_314 spqrStatesFromPb_ir_315 spqrStatesFromPb_ir_316 spqrStatesFromPb_ir_317
  spqrStatesFromPb_ir_318 spqrStatesFromPb_ir_319 spqrStatesFromPb_ir_362 spqrStatesFromPb_ir_363
  spqrStatesFromPb_ir_364 spqrStatesFromPb_ir_365 spqrStatesFromPb_ir_366 spqrStatesFromPb_ir_367
  spqrStatesFromPb_ir_368 spqrStatesFromPb_ir_369 spqrStatesFromPb_ir_370 spqrStatesFromPb_ir_371
  spqrStatesFromPb_ir_372 spqrStatesFromPb_ir_373 spqrStatesFromPb_ir_374 spqrStatesFromPb_ir_375
)

/-! ### 0. Local Pure Byte / Slice Helpers -/

private theorem ws_b248_15 (u16 : List (BitVec 8)) (w0 w1 : BitVec 64) (hu : u16.length = 16) :
    let b16 := writeSlice
      (writeSlice u16 0 (leBytes64 (word64OfBytesLE (readSlice (leBytes64 w0 ++ leBytes64 w1) 1 8) 0)))
      7 (leBytes64 w1)
    b16.length = 16 ∧ readSlice b16 7 8 = leBytes64 w1 ∧
    b16.take 8 = (leBytes64 w0).drop 1 ++ (leBytes64 w1).take 1 := by
  intro b16
  set s8 := readSlice (leBytes64 w0 ++ leBytes64 w1) 1 8
  have hs8 : s8.length = 8 := readSlice_length (by simp)
  have h1 : (writeSlice u16 0 s8).length = 16 := (writeSlice_length_eq (by rw [hu, hs8]; decide)).trans hu
  have hb16 : b16 = writeSlice (writeSlice u16 0 s8) 7 (leBytes64 w1) := by
    dsimp only [b16]; rw [leBytes64_word64_readSlice8 (leBytes64 w0 ++ leBytes64 w1) 1 (by simp)]
  have hw1_t7 : (writeSlice u16 0 s8).take 7 = (leBytes64 w0).drop 1 := by
    rw [show (writeSlice u16 0 s8).take 7 = ((writeSlice u16 0 s8).take 8).take 7 by simp [List.take_take],
      show (writeSlice u16 0 s8).take 8 = s8 by simpa [hs8] using writeSlice_take_exact u16 s8 0 (by rw [hu, hs8]; decide)]
    dsimp only [s8]; unfold readSlice
    rw [List.take_take, show min 7 8 = 7 by decide, List.drop_append_of_le_length (by simp),
      List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
  have hb_t15 : b16.take 15 = (leBytes64 w0).drop 1 ++ leBytes64 w1 := by
    rw [hb16]; have h := writeSlice_take_exact (writeSlice u16 0 s8) (leBytes64 w1) 7 (by rw [h1, leBytes64_length]; decide)
    rw [leBytes64_length, hw1_t7] at h; exact h
  refine ⟨by rw [hb16]; exact (writeSlice_length_eq (by rw [h1, leBytes64_length]; decide)).trans h1, ?_, ?_⟩
  · unfold readSlice; rw [show (b16.drop 7).take 8 = (b16.take 15).drop 7 by rw [List.drop_take],
      hb_t15, List.drop_append_of_le_length (by simp), List.drop_of_length_le (by simp), List.nil_append]
  · rw [show b16.take 8 = (b16.take 15).take 8 by simp [List.take_take], hb_t15, List.take_append,
      List.take_of_length_le (by simp), show 8 - ((leBytes64 w0).drop 1).length = 1 by simp]

private theorem ws_s360_hi_arm9 (u16 : List (BitVec 8)) (w0 w1 : BitVec 64) (hu : u16.length = 16) :
    let x8 := word64OfBytesLE ((leBytes64 w0).drop 1 ++ (leBytes64 w1).take 1) 0
    (writeSlice (writeSlice u16 7 (leBytes64 w1)) 0 (leBytes64 x8)).take 15 =
      (leBytes64 w0).drop 1 ++ leBytes64 w1 := by
  intro x8; set lo8 := (leBytes64 w0).drop 1 ++ (leBytes64 w1).take 1
  have hx8_len : lo8.length = 8 := by simp [lo8]
  rw [show leBytes64 x8 = lo8 from (leBytes64_word64_exact lo8 hx8_len).symm]
  have hw1_t15 : (writeSlice u16 7 (leBytes64 w1)).take 15 = u16.take 7 ++ leBytes64 w1 := by
    simpa [leBytes64_length] using writeSlice_take_exact u16 (leBytes64 w1) 7 (by rw [hu, leBytes64_length]; decide)
  have hw1_d8_t7 : ((writeSlice u16 7 (leBytes64 w1)).drop 8).take 7 = (leBytes64 w1).drop 1 := by
    rw [show ((writeSlice u16 7 (leBytes64 w1)).drop 8).take 7 = ((writeSlice u16 7 (leBytes64 w1)).take 15).drop 8 by rw [List.drop_take],
      hw1_t15, List.drop_append, List.drop_of_length_le (by simp [hu]), List.nil_append]; simp [hu]
  rw [show writeSlice (writeSlice u16 7 (leBytes64 w1)) 0 lo8 =
      (writeSlice u16 7 (leBytes64 w1)).take 0 ++ lo8 ++ (writeSlice u16 7 (leBytes64 w1)).drop (0 + lo8.length) from rfl,
    List.take_zero, List.nil_append, Nat.zero_add, hx8_len, List.take_append, hx8_len,
    List.take_of_length_le (by omega), show 15 - 8 = 7 by decide, hw1_d8_t7]
  dsimp only [lo8]; rw [List.append_assoc, List.take_append_drop]

private theorem merge_dec32_4words (base : BitVec 64) (dec32 : List (BitVec 8)) (h32 : dec32.length = 32) :
    (ptsTo base .full (leBytes64 (word64OfBytesLE (readSlice dec32 0 8) 0)) ∗
      ptsTo (base + 8#64) .full (leBytes64 (word64OfBytesLE (readSlice dec32 8 8) 0)) ∗
      ptsTo (base + 16#64) .full (leBytes64 (word64OfBytesLE (readSlice dec32 16 8) 0)) ∗
      ptsTo (base + 24#64) .full (leBytes64 (word64OfBytesLE (readSlice dec32 24 8) 0))) ⊢
      ptsTo base .full dec32 := by
  rw [leBytes64_word64_readSlice8 dec32 0 (by omega), leBytes64_word64_readSlice8 dec32 8 (by omega),
    leBytes64_word64_readSlice8 dec32 16 (by omega), leBytes64_word64_readSlice8 dec32 24 (by omega)]
  apply Entails.of_eq
  rw [merge_pts_off (base := base) (o1 := 16) (o2 := 24) (n1 := 8) (n2 := 8) _ _
      (readSlice_length (by omega)) (readSlice_length (by omega)),
    readSlice_adj_append dec32 16 8 8 (by omega),
    merge_pts_off (base := base) (o1 := 8) (o2 := 16) (n1 := 8) (n2 := 16) _ _
      (readSlice_length (by omega)) (readSlice_length (by omega)),
    readSlice_adj_append dec32 8 8 16 (by omega),
    show ptsTo base .full (readSlice dec32 0 8) = ptsTo (base + BitVec.ofNat 64 0) .full (readSlice dec32 0 8) by simp,
    merge_pts_off (base := base) (o1 := 0) (o2 := 8) (n1 := 8) (n2 := 24) _ _
      (readSlice_length (by omega)) (readSlice_length (by omega)),
    readSlice_adj_append dec32 0 8 24 (by omega)]
  simp only [BitVec.add_zero]
  rw [show readSlice dec32 0 32 = dec32 by unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq h32)]]

/-! ## 1. Arm 5 (`NoHeaderReceived`, `B56` — 44 Blocks) -/

section Arm5Helpers

variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  (c : StatesV2Ctx (F := F) (onExit := onExit) (pl := pl) (ctx := ctx) (m := m))

private abbrev OptUcNoHdrFlat (m : MallocngIface onExit pl)
    (ouc : Option V1State.Unchunked.NoHeaderReceived) (uc56 : List (BitVec 8)) (H : SepProp) : Prop :=
  match ouc with
  | none => word64OfBytesLE (readSlice uc56 0 8) 0 = nicheMinus2Word ∧ H = emp
  | some u =>
      word64OfBytesLE (readSlice uc56 48 8) 0 = u.epoch ∧
      match u.auth with
      | none => word64OfBytesLE (readSlice uc56 0 8) 0 = vecNoneNicheWord ∧ H = emp
      | some a =>
          ∃ cRk cMk bRk bMk, VecProps bRk a.rootKey cRk ∧ VecProps bMk a.macKey cMk ∧
            word64OfBytesLE (readSlice uc56 0 8) 0 = BitVec.ofNat 64 cRk ∧
            word64OfBytesLE (readSlice uc56 8 8) 0 = bRk ∧
            word64OfBytesLE (readSlice uc56 16 8) 0 = BitVec.ofNat 64 a.rootKey.length ∧
            word64OfBytesLE (readSlice uc56 24 8) 0 = BitVec.ofNat 64 cMk ∧
            word64OfBytesLE (readSlice uc56 32 8) 0 = bMk ∧
            word64OfBytesLE (readSlice uc56 40 8) 0 = BitVec.ofNat 64 a.macKey.length ∧
            H = (IteBuf m bRk a.rootKey cRk ∗ IteBuf m bMk a.macKey cMk)

omit [SepPersistent ctx] in
private theorem arm5_err_299 (x26 x25 : BitVec 64) (err : Error) (pa sa : Nat)
    (hok : c.errOk err pa sa) :
    (SpqrErrWitness x26 vecNoneNicheWord x25 err ∗ ptsToUninit c.sretPtr 0x3a0 ∗
      ptsToUninit c.pbPtr 0xe0 ∗ m.Heap pa sa ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 299 [.i64 c.sretPtr, .i64 x26, .i64 x25] := by
  iStart as [hwit hsretU hpb hheap ha0 ha1]
  v2_split_u hsretU, c.sretPtr, [8, 8, 16, 0x380] => [hs0 [hs8 [hs10 hsTail]]]
  v2_step_jmp spqrStatesFromPb_ir_299
  have hpack := pack_spqrErr_3u64 (c.sretPtr + 8#64) x26 vecNoneNicheWord x25 err
    (add_ofNat_bound c.hsret (by decide))
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at hpack
  iApply (wp_err_443 c.deps c.allocaBase c.pbPtr c.sretPtr c.pb err
    c.physAvail c.slotsAvail pa sa c.hsret hok.1 hok.2.1 hok.2.2)
  iFrame!; iApply (hpack); iFrame!

private theorem arm5_drop_pts_292 (x26 x25 : BitVec 64) (err : Error) (d : PolynomialDecoder)
    (capPts : Nat) (bufPts : BitVec 64) (pa sa : Nat) (hok : c.errOk err pa sa)
    (hc59 : capPts < 2 ^ 59) (hle : d.pts.length ≤ capPts) (hne : bufPts ≠ 0#64) :
    (c.base pa sa ∗ IteNestedBuf m bufPts d.pts capPts ∗
      SpqrErrWitness x26 vecNoneNicheWord x25 err ∗
      ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 292 [.i64 (BitVec.ofNat 64 d.pts.length), .i64 (BitVec.ofNat 64 capPts), .i64 bufPts,
        .i64 c.sretPtr, .i64 x26, .i64 x25] := by
  v2_unfold
  iStart as [[#hctx [hsretU [hpb hheap]]] hnv hwit ha0 ha1]
  have h297 : (c.base pa sa ∗ SpqrErrWitness x26 vecNoneNicheWord x25 err ∗
      ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗
      (if capPts = 0 then emp else ptsToUninit bufPts (24 * capPts) ∗ m.Block bufPts (24 * capPts))) ⊢
      c.wp 297 [.i64 (BitVec.ofNat 64 capPts), .i64 c.sretPtr, .i64 x26, .i64 x25, .i64 bufPts] := by
    v2_unfold
    iStart as [[#hctx [hsretU [hpb hheap]]] hwit ha0 ha1 hrem]
    v2_step_br spqrStatesFromPb_ir_297
    by_cases hc0 : capPts = 0
    · simp only [hc0, ↓reduceIte]; iDestruct hrem as _; wp_br_t
      iApply (arm5_err_299 c x26 x25 err pa sa hok); v2_frame!
    · simp only [hc0, ↓reduceIte]; iDestruct hrem as [hu hblk]
      wp_br_false (ofNat64_beq_zero_false (by omega) hc0)
      v2_auto_ops spqrStatesFromPb_ir_298
      rw [mul24_shl_eq capPts]
      v2_dealloc hctx, c.deps, bufPts, 24 * capPts, pa, sa, hu, hblk, hheap, hne
      v2_auto_steps; v2_term spqrStatesFromPb_ir_298; v2_jump_fast
      iApply (arm5_err_299 c x26 x25 err pa sa hok); v2_frame!
  v2_step_br spqrStatesFromPb_ir_292
  v2_drop_nested_loop c.deps, m, d, capPts, bufPts, hle, hnv, pa, sa, spqrStatesFromPb_ir_293,
    294, 295, 296, 297,
    [.i64 (BitVec.ofNat 64 capPts), .i64 c.sretPtr, .i64 x26, .i64 x25, .i64 bufPts],
    (SpqrErrWitness x26 vecNoneNicheWord x25 err ∗ ptsToUninit c.sretPtr 0x3a0 ∗
      ptsToUninit c.pbPtr 0xe0 ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8), h297

private theorem arm5_err_mk (b : Nat) (dstMk : BitVec 64) (mk : List (BitVec 8)) (pa sa : Nat)
    (hok : c.errOk .stateDecode pa sa) (hb : b = 352 ∨ b = 453) :
    (c.base pa sa ∗ ClonedVecBuf m dstMk mk ∗ W0 c.a0 168 dstMk ∗
      ptsToUninit c.a0 168 ∗ U0 c.a0 176 2136 ∗ ptsToUninit c.a1 8) ⊢
      c.wp b [.i64 (BitVec.ofNat 64 mk.length), .i64 c.sretPtr] := by
  v2_unfold
  iStart as [[#hctx [hsretU [hpb hheap]]] hmk h168 ha0a ha0b ha1]
  iMod (reclaim_clonedVecBuf m dstMk mk) with [hmk] as [%hmkP hmkH]
  have h353 : (c.base pa sa ∗ ptsToUninit dstMk mk.length ∗ m.Block dstMk mk.length ∗
      ptsToUninit c.a0 168 ∗ W0 c.a0 168 dstMk ∗ U0 c.a0 176 2136 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 353 [.i64 (BitVec.ofNat 64 mk.length), .i64 c.sretPtr] := by
    v2_unfold; iStart as [[#hctx [hsretU [hpb hheap]]] hu hblk ha0a h168 ha0b ha1]
    v2_auto_ops spqrStatesFromPb_ir_353
    v2_dealloc hctx, c.deps, dstMk, mk.length, pa, sa, hu, hblk, hheap, hmkP.1
    v2_auto_steps; v2_term spqrStatesFromPb_ir_353; v2_jump_fast
    v2_reclaim [ha0a h168 ha0b] => ha0
    iApply (arm5_err_299 c 0#64 _ .stateDecode pa sa hok)
    v2_frame!; iApply (spqrErrWitness_stateDecode _ _); iFrame!
  have h454 : (c.base pa sa ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 454 [.i64 c.sretPtr, .i64 (BitVec.ofNat 64 mk.length)] := by
    v2_unfold; iStart as [[#hctx [hsretU [hpb hheap]]] ha0 ha1]
    v2_step_jmp spqrStatesFromPb_ir_454
    iApply (arm5_err_299 c 0#64 _ .stateDecode pa sa hok)
    v2_frame!; iApply (spqrErrWitness_stateDecode _ _); iFrame!
  rcases hb with rfl | rfl
  · v2_step_br spqrStatesFromPb_ir_352
    by_cases h0 : mk.length = 0
    · iDestruct (ite_emp_eq_zero h0) with [hmkH] as _; wp_br_true (ofNat64_beq_zero_true h0)
      v2_reclaim [ha0a h168 ha0b] => ha0; iApply (h454); v2_frame!
    · iDestruct (ite_emp_ne_zero h0) with [hmkH] as [hu hblk]; wp_br_false (ofNat64_beq_zero_false hmkP.2.2 h0)
      iApply (h353); v2_frame!
  · v2_step_br spqrStatesFromPb_ir_453
    by_cases h0 : mk.length = 0
    · iDestruct (ite_emp_eq_zero h0) with [hmkH] as _
      wp_br_false (show (BitVec.ofNat 64 mk.length != 0#64) = false by simp [h0])
      v2_reclaim [ha0a h168 ha0b] => ha0; iApply (h454); v2_frame!
    · iDestruct (ite_emp_ne_zero h0) with [hmkH] as [hu hblk]; wp_br_true (ofNat64_bne_zero_true hmkP.2.2 h0)
      iApply (h353); v2_frame!

private theorem arm5_err_291 (v : V1State.Chunked.NoHeaderReceived) (x25 w08 : BitVec 64)
    (dec32 : List (BitVec 8)) (pa sa : Nat) (hok : c.errOk .stateDecode pa sa) :
    (c.base pa sa ∗ OptDecHeap m.Block v.receivingHdr w08 dec32 ∗
      ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 291 [.i64 w08, .i64 c.sretPtr, .i64 0#64, .i64 x25,
        .i64 (word64OfBytesLE (readSlice dec32 8 8) 0),
        .i64 (word64OfBytesLE (readSlice dec32 0 8) 0)] := by
  v2_unfold
  iStart as [[#hctx [hsretU [hpb hheap]]] hdec ha0 ha1]
  cases hrh : v.receivingHdr with
  | none =>
    dsimp only [OptDecHeap]; iDestruct hdec as %hw0; subst hw0
    v2_step_br spqrStatesFromPb_ir_291; wp_br_t
    iApply (arm5_err_299 c 0#64 x25 .stateDecode pa sa hok)
    v2_frame!; iApply (spqrErrWitness_stateDecode _ _); iFrame!
  | some rhdr =>
    iDestruct (unpack_optDecHeap_some m rhdr w08 dec32) with [hdec] as ⟨%capPts, %bufPts, %hdP, hnest⟩
    rcases hdP with ⟨hc59, hle, hne, rfl, hd0, hd8, _, _⟩
    rw [hd0, hd8]
    v2_step_br spqrStatesFromPb_ir_291
    wp_br_false (addPState_eq_false_of_lt63 (by omega))
    iApply (arm5_drop_pts_292 c 0#64 x25 .stateDecode rhdr capPts bufPts pa sa hok hc59 hle hne)
    v2_frame!; iApply (spqrErrWitness_stateDecode _ _); iFrame!

private theorem arm5_ok_289 (v : V1State.Chunked.NoHeaderReceived)
    (u : V1State.Unchunked.NoHeaderReceived) (a : ProtoAuthenticator)
    (rhdr : PolynomialDecoder) (dec : PolyDecoder) (cap0 : Nat)
    (dstRk dstMk x27 x22 : BitVec 64) (mid376 : List (BitVec 8)) (wDone : BitVec 64)
    (pa sa : Nat)
    (hpb : c.pb.innerState = some (.noHeaderReceived v))
    (huc : v.uc = some u) (hauth : u.auth = some a)
    (hrhdr : v.receivingHdr = some rhdr) (hptsN : rhdr.ptsNeeded = 0x30#32)
    (hdec : PolyDecoder.fromPb (pbToProtoPolyDecoder rhdr) = .ok (.ok dec))
    (hmid : mid376.length = 376) (hwDone : wDone.truncate 8 = if dec.isComplete then 1#8 else 0#8)
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa) :
    (c.base pa sa ∗ ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
      PolyDecCoreHeap m.Block dec cap0 mid376 ∗
      ptsToUninit c.a0 168 ∗ W0 c.a0 168 dstMk ∗ U0 c.a0 176 40 ∗
      W0 c.a0 216 u.epoch ∗ U0 c.a0 224 16 ∗ W0 c.a0 240 (BitVec.ofNat 64 a.rootKey.length) ∗
      U0 c.a0 248 1648 ∗ W0 c.a0 1896 (BitVec.ofNat 64 cap0) ∗ P0 c.a0 1904 mid376 ∗
      W0 c.a0 2280 (BitVec.ofNat 64 dec.ptsNeeded) ∗ W0 c.a0 2288 wDone ∗
      U0 c.a0 2296 16 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 289 [.i64 (BitVec.ofNat 64 a.macKey.length), .i64 dstRk, .i64 c.sretPtr,
        .i64 x27, .i64 (BitVec.ofNat 64 cap0), .i64 x22] := by
  v2_unfold
  iStart as [[#hctx [hsretU [hpbU hheap]]] hcrk hcmk hcore ha0_0 h168 ha0_176 h216 ha0_224
    h240 ha0_248 h1896 hmidP h2280 h2288 hg2296 ha1]
  v2_split_u ha0_0, c.a0, [140, 4, 16, 8] => [hg0 [hb94u [hg144 hwa8u]]]
  v2_split_uo ha0_176, c.a0, 176, [4, 4, 8, 16, 8] => [hg176 [h180u [h184u [hg192 hwd8u]]]]
  v2_split_uo ha0_224, c.a0, 224, [8, 8] => [hg224 h232u]
  v2_split_uo ha0_248, c.a0, 248, [328, 8, 32, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
      16, 16, 16, 8, 8, 24, 8, 16, 992] =>
    [hs100u [hg576 [hu250u [h616u [h632u [h648u [h664u [h680u [h696u [h712u [h728u [h744u
      [h760u [h776u [h792u [h808u [h824u [h840u [hg848 [h856u [hu360mu [h888u hg904]]]]]]]]]]]]]]]]]]]]]]
  iMaterialize hb94u as ⟨%b94, %hb94, hb94⟩
  iMaterialize hwa8u as ⟨%wa8bs, %hwa8bs, hwa8p⟩
  iMaterialize hwd8u as ⟨%wd8bs, %hwd8bs, hwd8p⟩
  iMaterialize hs100u as ⟨%s100, %hs100, hs100⟩
  iMaterialize hu250u as ⟨%u250, %hu250, hu250⟩
  iMaterialize h856u as ⟨%u360lo, %hu360lo, h856⟩
  iMaterialize hu360mu as ⟨%u360m, %hu360m, hu360m⟩
  iMaterialize h888u as ⟨%u360hi, %hu360hi, h888⟩
  v2_step_jmp spqrStatesFromPb_ir_289
  v2_step_jmp spqrStatesFromPb_ir_290
  iCombine hu250 h616u h632u h648u h664u h680u h696u h712u h728u h744u h760u h776u h792u h808u h824u h840u as hs250_all
  iDestruct (v2_stage_merge_s250_L c.a0 u250 mid376 96 hu250 (by omega)) with [hs250_all] as hs250
  set b856 := writeSlice (writeSlice u360lo 15 (leBytes64 (word64OfBytesLE (readSlice mid376 88 8) 0)))
      0 (leBytes128 (word128OfBytesLE (readSlice mid376 73 16) 0))
  set b888 := writeSlice (writeSlice u360hi 0 (leBytes64 (word64OfBytesLE (readSlice mid376 49 8) 0)))
      7 (leBytes64 (word64OfBytesLE (readSlice mid376 56 8) 0))
  have hb856_len : b856.length = 24 := by
    have h1 := writeSlice_length_eq (xs := u360lo) (ys := leBytes64 (word64OfBytesLE (readSlice mid376 88 8) 0)) (off := 15) (by rw [hu360lo, leBytes64_length]; decide)
    exact (writeSlice_length_eq (by rw [h1, hu360lo, leBytes128_length]; decide)).trans (h1.trans hu360lo)
  have hb888_len : b888.length = 16 := by
    have h1 := writeSlice_length_eq (xs := u360hi) (ys := leBytes64 (word64OfBytesLE (readSlice mid376 49 8) 0)) (off := 0) (by rw [hu360hi, leBytes64_length]; decide)
    exact (writeSlice_length_eq (by rw [h1, hu360hi, leBytes64_length]; decide)).trans (h1.trans hu360hi)
  iDestruct (v2_stage_merge_s360 c.a0 b856 u360m b888 hb856_len hu360m hb888_len) with [h856 hu360m h888] as hs360
  have hdec4 := v2_polyDec_merge_400 (c.a0 + 1896#64) cap0 mid376 dec.ptsNeeded wDone hmid
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hdec4
  iDestruct (hdec4) with [h1896 hmidP h2280 h2288] as hdec400
  iCombine hdec400 hg2296 as hdec416
  iMod (v2_split_400_to_s770 c.a0
      (leBytes64 (BitVec.ofNat 64 cap0) ++ mid376 ++ leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++ leBytes64 wDone)
      (by simp [hmid])) with [hdec416] as [hs770 hg1936]
  v2_reclaim [h168 hg176] => hg168
  v2_reclaim [h216 hg224] => hg216
  v2_reclaim [h240] => h240u
  rw [leBytes64_word64_exact _ hwa8bs, leBytes64_word64_exact _ hwd8bs]
  set bbc := leBytes32 (BitVec.zeroExtend 32 ((readSlice mid376 72 1).headD 0#8))
  set s250 := u250 ++ readSlice mid376 96 232
  set s360 := b856 ++ u360m ++ b888
  set s770 := (leBytes64 (BitVec.ofNat 64 cap0) ++ mid376 ++ leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++ leBytes64 wDone).take 40
  have hs250_len : s250.length = 264 := by simp [s250, hu250, readSlice_length (show 96 + 232 ≤ mid376.length by omega)]
  have hs360_len : s360.length = 48 := by simp [s360, hb856_len, hu360m, hb888_len]
  have hs770_len : s770.length = 40 := by simp [s770, List.length_take, hmid]
  iApply (wp_ok_429 c.deps c.allocaBase c.pbPtr c.sretPtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    b94 (word64OfBytesLE wa8bs 0) bbc (BitVec.ofNat 64 dec.ptsNeeded) (word64OfBytesLE wd8bs 0)
    (word64OfBytesLE (readSlice mid376 344 8) 0) s100 s250 s360 s770 (word64OfBytesLE (readSlice mid376 360 8) 0)
    (ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗ PolyDecCoreHeap m.Block dec cap0 mid376)
    c.pb c.physAvail c.slotsAvail pa sa c.hab c.hsret hb94 (leBytes32_length _) hs100 hs250_len hs360_len hs770_len hpa hsa ?_)
  · dsimp only [V2OkStageGaps, V2OkStageOwn]; v2_frame!
  · have hres : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb =
        .ok (.noHeaderReceived (CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.mk
          { epoch := u.epoch, auth := Authenticator.fromPb a } dec)) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.from_pb,
        hrhdr, hptsN, HEADER_SIZE, AUTHENTICATOR_MACSIZE, huc,
        CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.NoHeaderReceived.from_pb,
        hauth, decoderFromPbStateDecode, spqrPolyApi, spqrAuthApi, hdec,
        StatesResult.ofPanic, Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map]
    rw [hres]
    let rb0 : MachineRegs := { (default : MachineRegs) with
      x1 := word64OfBytesLE (readSlice mid376 0 8) 0
      x0 := word64OfBytesLE (readSlice mid376 8 8) 0
      x3 := word64OfBytesLE (readSlice mid376 16 8) 0
      x6 := BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice mid376 24 1).headD 0#8))
      x28 := BitVec.zeroExtend 64 (word32OfBytesLE (readSlice mid376 25 4) 0) |||
        BitVec.zeroExtend 64 (BitVec.zeroExtend 32 (word16OfBytesLE (readSlice mid376 29 2) 0) |||
          BitVec.zeroExtend 32 ((readSlice mid376 31 1).headD 0#8) <<< 16) <<< 32
      simd := { (default : SimdRegs) with v3 := word128OfBytesLE (readSlice mid376 32 16) 0 }
      x21 := BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice mid376 48 1).headD 0#8))
      x4 := word64OfBytesLE (readSlice mid376 64 8) 0 }
    have ht23 : s360.take 23 = readSlice mid376 73 23 := by
      dsimp only [s360]; rw [List.append_assoc, List.take_append_of_le_length (by omega)]
      exact ws_s360_lo_rev_take23 u360lo mid376 73 hu360lo (by omega)
    have hr15 : readSlice s360 0x20 15 = readSlice mid376 49 15 := by
      rw [show readSlice s360 0x20 15 = (s360.drop 32).take 15 from rfl]; dsimp only [s360, b888]
      rw [List.drop_append, show (b856 ++ u360m).length = 32 by simp [hb856_len, hu360m],
        List.drop_of_length_le (by simp [hb856_len, hu360m]), List.nil_append, Nat.sub_self, List.drop_zero,
        leBytes64_word64_readSlice8 mid376 49 (by omega), leBytes64_word64_readSlice8 mid376 56 (by omega)]
      exact (ws_s360_hi_take15 u360hi mid376 49 hu360hi (by omega)).2
    have hd20 : s250.drop 0x20 = readSlice mid376 96 232 := by
      dsimp only [s250]; rw [List.drop_append, hu250, List.drop_of_length_le (by omega), List.nil_append, Nat.sub_self, List.drop_zero]
    have hmid_eq : sretBytes048_190 rb0 bbc s250 s360 ++
        (leBytes64 (word64OfBytesLE (readSlice mid376 328 8) 0) ++
        (leBytes64 (word64OfBytesLE (readSlice mid376 336 8) 0) ++
        (leBytes64 (word64OfBytesLE (readSlice mid376 344 8) 0) ++
        (leBytes64 (word64OfBytesLE (readSlice mid376 352 8) 0) ++
        (leBytes64 (word64OfBytesLE (readSlice mid376 360 8) 0) ++
          leBytes64 (word64OfBytesLE (readSlice mid376 368 8) 0)))))) = mid376 := by
      have hx28_eq : rb0.x28 = (word32OfBytesLE (readSlice mid376 25 4) 0).zeroExtend 64 |||
          ((BitVec.truncate 32 ((word16OfBytesLE (readSlice mid376 29 2) 0).zeroExtend 64 |||
            (((readSlice mid376 31 1).getD 0 0#8).zeroExtend 32 <<< 16).zeroExtend 64)).zeroExtend 64 <<< 32) := by
        dsimp only [rb0]; rw [list_headD_eq_getD0]; exact v2_x28_eq_v1_x28 _ _ _
      dsimp only [sretBytes048_190, sretBytes060_190, sretBytes090_190]; rw [hx28_eq]; dsimp only [rb0, bbc]
      rw [list_headD_eq_getD0 (readSlice mid376 24 1), list_headD_eq_getD0 (readSlice mid376 48 1),
        list_headD_eq_getD0 (readSlice mid376 72 1), zext64_zext32_8, zext64_zext32_8,
        leBytes64_word64_readSlice8 mid376 0 (by omega), leBytes64_word64_readSlice8 mid376 8 (by omega),
        leBytes64_word64_readSlice8 mid376 16 (by omega), zext_trunc8_slice1 mid376 24 (by omega),
        pack_x28_bytes7_slices (readSlice mid376 25 4) (readSlice mid376 29 2) ((readSlice mid376 31 1).getD 0 0#8)
          (readSlice_length (by omega)) (readSlice_length (by omega)),
        byte_getD_readSlice1 mid376 31 (by omega), leBytes128_word128_readSlice16 mid376 32 (by omega),
        zext_trunc8_slice1 mid376 48 (by omega), hr15, leBytes64_word64_readSlice8 mid376 64 (by omega),
        leBytes32_zext8_slice1 mid376 72 (by omega), ht23, hd20,
        leBytes64_word64_readSlice8 mid376 328 (by omega), leBytes64_word64_readSlice8 mid376 336 (by omega),
        leBytes64_word64_readSlice8 mid376 344 (by omega), leBytes64_word64_readSlice8 mid376 352 (by omega),
        leBytes64_word64_readSlice8 mid376 360 (by omega), leBytes64_word64_readSlice8 mid376 368 (by omega)]
      simp only [List.append_assoc]
      rw [readSlice_adj_append mid376 360 8 8 (by omega), readSlice_adj_append mid376 352 8 16 (by omega),
        readSlice_adj_append mid376 344 8 24 (by omega), readSlice_adj_append mid376 336 8 32 (by omega),
        readSlice_adj_append mid376 328 8 40 (by omega), readSlice_adj_append mid376 96 232 48 (by omega),
        readSlice_adj_append mid376 73 23 280 (by omega), readSlice_adj_append mid376 72 1 303 (by omega),
        readSlice_adj_append mid376 64 8 304 (by omega), readSlice_adj_append mid376 49 15 312 (by omega),
        readSlice_adj_append mid376 48 1 327 (by omega), readSlice_adj_append mid376 32 16 328 (by omega),
        readSlice_adj_append mid376 31 1 344 (by omega), readSlice_adj_append mid376 29 2 345 (by omega),
        readSlice_adj_append mid376 25 4 347 (by omega), readSlice_adj_append mid376 24 1 351 (by omega),
        readSlice_adj_append mid376 16 8 352 (by omega), readSlice_adj_append mid376 8 8 360 (by omega),
        readSlice_adj_append mid376 0 8 368 (by omega)]
      unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq hmid)]
    have hrk := pack_cloned_byteVec m (c.sretPtr + 8#64) dstRk a.rootKey (add_ofNat_bound c.hsret (by decide))
    have hmk := pack_cloned_byteVec m (c.sretPtr + 0x20#64) dstMk a.macKey (add_ofNat_bound c.hsret (by decide))
    let htail {x22 x2 x27 x14 x17 v4} := pack_tail_1d0 c.sretPtr x22 x2 x27 x14 (word64OfBytesLE wd8bs 0) x17 v4
      (word64OfBytesLE wa8bs 0) b94 s100 s250 s770 hs100 (by omega) hs770_len
    have hm48 := merge_sret_048_190 c.sretPtr rb0 bbc s250 s360 hs250_len hs360_len
    have hlen48 := sretBytes048_190_len rb0 bbc s250 s360 hs250_len hs360_len
    have hm_mid : (ptsTo (c.sretPtr + 0x48#64) .full (sretBytes048_190 rb0 bbc s250 s360) ∗
        ptsToU64 (c.sretPtr + 0x190#64) .full (word64OfBytesLE (readSlice mid376 328 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x198#64) .full (word64OfBytesLE (readSlice mid376 336 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x1a0#64) .full (word64OfBytesLE (readSlice mid376 344 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x1a8#64) .full (word64OfBytesLE (readSlice mid376 352 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x1b0#64) .full (word64OfBytesLE (readSlice mid376 360 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x1b8#64) .full (word64OfBytesLE (readSlice mid376 368 8) 0)) =
        ptsTo (c.sretPtr + 0x48#64) .full mid376 := by
      dsimp only [ptsToU64]
      rw [merge_pts_off (base := c.sretPtr) (o1 := 0x1b0) (o2 := 0x1b8) (n1 := 8) (n2 := 8) _ _ (leBytes64_length _) (leBytes64_length _),
        merge_pts_off (base := c.sretPtr) (o1 := 0x1a8) (o2 := 0x1b0) (n1 := 8) (n2 := 16) _ _ (leBytes64_length _) (by simp),
        merge_pts_off (base := c.sretPtr) (o1 := 0x1a0) (o2 := 0x1a8) (n1 := 8) (n2 := 24) _ _ (leBytes64_length _) (by simp),
        merge_pts_off (base := c.sretPtr) (o1 := 0x198) (o2 := 0x1a0) (n1 := 8) (n2 := 32) _ _ (leBytes64_length _) (by simp),
        merge_pts_off (base := c.sretPtr) (o1 := 0x190) (o2 := 0x198) (n1 := 8) (n2 := 40) _ _ (leBytes64_length _) (by simp),
        merge_pts_off (base := c.sretPtr) (o1 := 0x48) (o2 := 0x190) (n1 := 328) (n2 := 48) _ _ hlen48 (by simp), hmid_eq]
    have hdec_pack := pack_polyDecoder_u64Done m.Block (c.sretPtr + 0x40#64) dec cap0 mid376
      (BitVec.ofNat 64 cap0) (BitVec.ofNat 64 dec.ptsNeeded) wDone
      (add_ofNat_bound c.hsret (by decide)) hmid rfl rfl hwDone
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hrk hmk hdec_pack
    dsimp only [rb0] at hm48 hm_mid
    dsimp only [V2SretWritten, StatesResultOwn, StatesOwn, UnchunkedNoHeaderReceivedOwn,
      AuthenticatorOwn, Authenticator.fromPb, mkOk429Regs]
    simp only [show BitVec.zeroExtend 64 7#32 = 7#64 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    iStart as [[hw0 [hw8 [hw10 [hw18 [hw20 [hw28 [hw30 [hw38 [hw40 [hw48 [hw50 [hw58 [hw60 [hw68
      [hw78 [hw88 [hw90 [hwa8 [hw190 [hw198 [hw1a0 [hw1a8 [hw1b0 [hw1b8 [hw1c0 [hw1c8
      [hw1d0 [hw1d8 [hw1e0 [hw1e8 [hw1f0 [hw1f8 [hw200 [hw210 [hw218 [hw230 hw378]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]
      [hcrk [hcmk hcore]]]
    iDestruct (htail) with [hw1d0 hw1d8 hw1e0 hw1e8 hw1f0 hw1f8 hw200 hw210 hw218 hw230 hw378] as ⟨%tail, %htl, htlP⟩
    iDestruct (hrk) with [hw8 hw10 hw18 hcrk] as hrkO
    iDestruct (hmk) with [hw20 hw28 hw30 hcmk] as hmkO
    iDestruct (Entails.of_eq hm48) with [hw48 hw50 hw58 hw60 hw68 hw78 hw88 hw90 hwa8] as h48O
    iDestruct (Entails.of_eq hm_mid) with [h48O hw190 hw198 hw1a0 hw1a8 hw1b0 hw1b8] as hmidO
    iDestruct (hdec_pack) with [hw40 hmidO hw1c0 hw1c8 hcore] as hdecO
    iExists tail; iSplitL []; · iPureIntro; exact ⟨c.hsret, htl⟩
    iFrame [hw0 hdecO htlP]
    iSplitL []; · iPureIntro; exact add_ofNat_bound c.hsret (by decide)
    iFrame [hw38]
    iSplitL []; · iPureIntro; exact add_ofNat_bound c.hsret (by decide)
    iFrame!

private theorem arm5_after_auth_286 (v : V1State.Chunked.NoHeaderReceived)
    (u : V1State.Unchunked.NoHeaderReceived) (a : ProtoAuthenticator)
    (dstRk dstMk w08 x22 : BitVec 64) (dec32 : List (BitVec 8)) (v8 : BitVec 128) (pa sa : Nat)
    (hpb : c.pb.innerState = some (.noHeaderReceived v))
    (huc : v.uc = some u) (hauth : u.auth = some a)
    (h32 : dec32.length = 32) (hrk63 : a.rootKey.length < 2 ^ 63)
    (hptsN_ok : match v.receivingHdr with | none => True | some rhdr => rhdr.ptsNeeded = 0x30#32)
    (hv8 : v8.truncate 64 = word64OfBytesLE (readSlice dec32 16 8) 0)
    (hpa_dec : optDecPhys c.deps v.receivingHdr ≤ pa)
    (hsa_dec : optDecSlots c.deps v.receivingHdr ≤ sa)
    (hpa_rem : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa - optDecPhys c.deps v.receivingHdr)
    (hsa_rem : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa - optDecSlots c.deps v.receivingHdr) :
    (c.base pa sa ∗ ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
      OptDecHeap m.Block v.receivingHdr w08 dec32 ∗
      ptsToUninit c.a0 168 ∗ W0 c.a0 168 dstMk ∗ U0 c.a0 176 40 ∗
      W0 c.a0 216 u.epoch ∗ W0 c.a0 224 dstRk ∗ U0 c.a0 232 8 ∗
      W0 c.a0 240 (BitVec.ofNat 64 a.rootKey.length) ∗ U0 c.a0 248 2064 ∗
      ptsTo c.a1 .full (leBytes64 (word64OfBytesLE (readSlice dec32 24 8) 0))) ⊢
      c.wp 286 [.i64 (BitVec.ofNat 64 a.rootKey.length), .i64 w08, .i64 c.sretPtr,
        .i64 (BitVec.ofNat 64 a.macKey.length),
        .i64 (word64OfBytesLE (readSlice dec32 8 8) 0),
        .i64 (word64OfBytesLE (readSlice dec32 0 8) 0), .v128 v8, .i64 x22] := by
  v2_unfold
  iStart as [[#hctx [hsretU [hpbU hheap]]] hcrk hcmk hdec ha0_0 h168 ha0_176 h216 h224
    ha0_232 h240 ha0_248 ha1]
  v2_step_br spqrStatesFromPb_ir_286
  wp_br_false (addPState_eq_false_of_lt63 hrk63)
  cases hrh : v.receivingHdr with
  | none =>
    simp only [hrh, optDecPhys, optDecSlots, Nat.sub_zero] at hpa_rem hsa_rem
    dsimp only [OptDecHeap]; iDestruct hdec as %hw0; subst hw0
    v2_step_br spqrStatesFromPb_ir_287; wp_br_t
    v2_reclaim [ha0_176 h216 h224 ha0_232 h240 ha0_248] => ha0b
    v2_reclaim [ha1] => ha1u
    have herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.from_pb, hrh,
        huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.NoHeaderReceived.from_pb, hauth,
        decoderFromPbStateDecode, Bind.bind, Except.bind, Functor.map, Except.map]
    v2_step_br spqrStatesFromPb_ir_350
    v2_opt_dealloc_cloned hctx, c.deps, m, dstRk, a.rootKey, pa, sa, hcrk, hheap, spqrStatesFromPb_ir_351 => (
      iApply (arm5_err_mk c 352 dstMk a.macKey pa sa ⟨herr, hpa_rem, hsa_rem⟩ (Or.inl rfl)); v2_frame!)
  | some rhdr =>
    simp only [hrh, optDecPhys, optDecSlots] at hptsN_ok hpa_dec hsa_dec hpa_rem hsa_rem
    iDestruct (optDec_some_pure m.Block rhdr w08 dec32) with [hdec] as [%hpure hdec]
    rcases hpure with ⟨capPts, hcap63, rfl, _⟩
    v2_step_br spqrStatesFromPb_ir_287
    wp_br_false (addPState_eq_false_of_lt63 hcap63)
    v2_split_uo ha0_248, c.a0, 248, [1152, 8, 8, 8, 8, 8, 456, 400, 16] =>
      [hg248 [h1400u [h1408u [h1416u [h1424u [h1432u [hg1440 [h1896u hg2296]]]]]]]]
    v2_auto_ops spqrStatesFromPb_ir_288
    rw [hv8]
    have hm32 := merge_dec32_4words (c.a0 + 1408#64) dec32 h32
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hm32
    iDestruct (hm32) with [h1408u h1416u h1424u h1432u] as h1408_32
    have hre := repack_optPolyDec_some m.Block (c.a0 + 1400#64) rhdr (BitVec.ofNat 64 capPts) dec32
      (add_ofNat_bound c.hab0 (by decide)) h32
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at hre
    iDestruct (hre) with [h1400u h1408_32 hdec] as hdpbOwn
    obtain ⟨decRes, hdecRes⟩ := polyDecoderFromPb_isOk (pbToProtoPolyDecoder rhdr)
    iDestruct (polyDecFromPbV2_fnSpecAt c.deps (c.a0 + 1896#64) (c.a0 + 1400#64)
      (pbToProtoPolyDecoder rhdr) decRes pa sa) with [#hctx] as #hpdec
    wp_call; iClear hpdec
    dsimp only [polyDecFromPbV2Spec, CallSpec.fn2_void, CallSpec.a64, AbiVal.as64]
    v2_splitL [h1896u hdpbOwn hheap]
    · iSplitL []
      · iPureIntro
        exact ⟨rfl, rfl, hdecRes, add_ofNat_bound c.hab0 (by decide),
          add_ofNat_bound c.hab0 (by decide), hpa_dec, hsa_dec⟩
      · v2_frame!
    iIntros ⟨%pa1, %sa1, %hbud1, hdecOut, h1400u, hheap⟩
    v2_reclaim [ha1] => ha1u
    cases decRes with
    | error derr =>
      dsimp only [PolyDecoderFromPbOutOwn, ptsToU64, ptsToU8]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, Nat.reduceSub]
      iDestruct hdecOut as [%_hb [htag [htb hrem391]]]
      v2_auto_steps; v2_term spqrStatesFromPb_ir_288; wp_br_t
      v2_step_br spqrStatesFromPb_ir_451
      v2_reclaim [ha0_176 h216 h224 ha0_232 h240 hg248 h1400u hg1440 htag htb hrem391 hg2296] => ha0b
      have herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.from_pb,
          hrh, hptsN_ok, HEADER_SIZE, AUTHENTICATOR_MACSIZE, huc,
          CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.NoHeaderReceived.from_pb, hauth,
          decoderFromPbStateDecode, spqrPolyApi, spqrAuthApi, hdecRes, StatesResult.ofPanic,
          Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map]
      v2_opt_dealloc_cloned hctx, c.deps, m, dstRk, a.rootKey, pa1, sa1, hcrk, hheap, spqrStatesFromPb_ir_452 => (
        iApply (arm5_err_mk c 453 dstMk a.macKey pa1 sa1
          ⟨herr, Nat.le_trans hpa_rem hbud1.1, Nat.le_trans hsa_rem hbud1.2⟩ (Or.inr rfl)); v2_frame!)
    | ok dec =>
      iDestruct (unpack_polyDecFromPb_ok m (c.a0 + 1896#64) dec) with [hdecOut] as
        ⟨%cap0, %mid376, %wDone, %hpDec, h1896, hmidP, h2280, h2288, hcore⟩
      rcases hpDec with ⟨hcap0_63, hmid_len, hwDone⟩
      dsimp only [ptsToU64]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at *
      v2_auto_steps; v2_term spqrStatesFromPb_ir_288
      wp_br_false (addPState_eq_false_of_lt63 hcap0_63)
      v2_reclaim [h224 ha0_232] => ha0_224
      v2_reclaim [hg248 h1400u hg1440] => ha0_248'
      iApply (arm5_ok_289 c v u a rhdr dec cap0 dstRk dstMk _ x22 mid376 wDone pa1 sa1
        hpb huc hauth hrh hptsN_ok hdecRes hmid_len hwDone
        (Nat.le_trans hpa_rem hbud1.1) (Nat.le_trans hsa_rem hbud1.2))
      v2_frame!

private theorem arm5_free_auth_282 (v : V1State.Chunked.NoHeaderReceived)
    (u : V1State.Unchunked.NoHeaderReceived) (a : ProtoAuthenticator)
    (capRk capMk : Nat) (w08 w38 w50 dstRk dstMk : BitVec 64) (dec32 : List (BitVec 8))
    (v8b : BitVec 128) (pa2 sa2 : Nat)
    (hpb : c.pb.innerState = some (.noHeaderReceived v)) (huc_c : v.uc = some u) (ha_c : u.auth = some a)
    (h32 : dec32.length = 32) (vrk : VecProps w38 a.rootKey capRk) (vmk : VecProps w50 a.macKey capMk)
    (hptsN_ok : match v.receivingHdr with | none => True | some rhdr => rhdr.ptsNeeded = 0x30#32)
    (hv8b : v8b.truncate 64 = word64OfBytesLE (readSlice dec32 16 8) 0)
    (hpa_ge : optDecPhys c.deps v.receivingHdr ≤ pa2) (hsa_ge : optDecSlots c.deps v.receivingHdr ≤ sa2)
    (hpa_sub : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa2 - optDecPhys c.deps v.receivingHdr)
    (hsa_sub : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa2 - optDecSlots c.deps v.receivingHdr) :
    (c.base pa2 sa2 ∗ ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
      IteBuf m w38 a.rootKey capRk ∗ IteBuf m w50 a.macKey capMk ∗
      OptDecHeap m.Block v.receivingHdr w08 dec32 ∗
      ptsToUninit c.a0 168 ∗ W0 c.a0 168 dstMk ∗ U0 c.a0 176 40 ∗
      W0 c.a0 216 u.epoch ∗ W0 c.a0 224 dstRk ∗ U0 c.a0 232 8 ∗
      W0 c.a0 240 (BitVec.ofNat 64 a.rootKey.length) ∗ U0 c.a0 248 2064 ∗
      ptsTo c.a1 .full (leBytes64 (word64OfBytesLE (readSlice dec32 24 8) 0))) ⊢
      c.wp 282 [.i64 (BitVec.ofNat 64 capRk), .i64 (BitVec.ofNat 64 capMk), .i64 w38,
        .i64 (BitVec.ofNat 64 a.rootKey.length), .i64 w50, .i64 w08, .i64 c.sretPtr,
        .i64 (BitVec.ofNat 64 a.macKey.length),
        .i64 (word64OfBytesLE (readSlice dec32 8 8) 0),
        .i64 (word64OfBytesLE (readSlice dec32 0 8) 0), .v128 v8b] := by
  have hrk63 : a.rootKey.length < 2 ^ 63 := by have := vrk.hle; have := vrk.hc63; omega
  have h284 : ∀ (v8c : BitVec 128), v8c.truncate 64 = word64OfBytesLE (readSlice dec32 16 8) 0 →
      (c.base pa2 sa2 ∗ ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
        IteBuf m w50 a.macKey capMk ∗ OptDecHeap m.Block v.receivingHdr w08 dec32 ∗
        ptsToUninit c.a0 168 ∗ W0 c.a0 168 dstMk ∗ U0 c.a0 176 40 ∗
        W0 c.a0 216 u.epoch ∗ W0 c.a0 224 dstRk ∗ U0 c.a0 232 8 ∗
        W0 c.a0 240 (BitVec.ofNat 64 a.rootKey.length) ∗ U0 c.a0 248 2064 ∗
        ptsTo c.a1 .full (leBytes64 (word64OfBytesLE (readSlice dec32 24 8) 0))) ⊢
      c.wp 284 [.i64 (BitVec.ofNat 64 capMk), .i64 (BitVec.ofNat 64 a.rootKey.length), .i64 w50,
        .i64 w08, .i64 c.sretPtr, .i64 (BitVec.ofNat 64 a.macKey.length),
        .i64 (word64OfBytesLE (readSlice dec32 8 8) 0),
        .i64 (word64OfBytesLE (readSlice dec32 0 8) 0), .v128 v8c] := by
    intro v8c hv8c; v2_unfold
    iStart as [[#hctx [hsretU [hpbU hheap]]] hcrk hcmk hbm hdec ha0_0 h168 ha0_176 h216 h224 ha0_232 h240 ha0_248 ha1]
    v2_step_br spqrStatesFromPb_ir_284
    v2_opt_dealloc_ite hctx, c.deps, m, w50, a.macKey, capMk, vmk, pa2, sa2, hbm, hheap, spqrStatesFromPb_ir_285 => (
      iApply (arm5_after_auth_286 c v u a dstRk dstMk w08 w50 dec32 _ pa2 sa2
        hpb huc_c ha_c h32 hrk63 hptsN_ok (by (repeat rw [fmov_roundtrip_trunc64]); exact hv8c)
        hpa_ge hsa_ge hpa_sub hsa_sub)
      v2_frame!)
  v2_unfold
  iStart as [[#hctx [hsretU [hpbU hheap]]] hcrk hcmk hbr hbm hdec ha0_0 h168 ha0_176 h216 h224 ha0_232 h240 ha0_248 ha1]
  v2_step_br spqrStatesFromPb_ir_282
  v2_opt_dealloc_ite hctx, c.deps, m, w38, a.rootKey, capRk, vrk, pa2, sa2, hbr, hheap, spqrStatesFromPb_ir_283 => (
    iApply (h284 _ (by (repeat rw [fmov_roundtrip_trunc64]); exact hv8b)); v2_frame!)

private theorem arm5_clone_auth_165 (v : V1State.Chunked.NoHeaderReceived)
    (u : V1State.Unchunked.NoHeaderReceived) (a : ProtoAuthenticator)
    (capRk capMk : Nat) (w08 w38 w50 : BitVec 64) (dec32 : List (BitVec 8))
    (hpb : c.pb.innerState = some (.noHeaderReceived v))
    (huc_c : v.uc = some u) (ha_c : u.auth = some a)
    (hmax : V1StateAuthMaxOk c.pb)
    (hphys : statesFromPbPhysNeed c.deps c.pb ≤ c.physAvail)
    (hslots : statesFromPbSlotsNeed c.deps c.pb ≤ c.slotsAvail)
    (vrk : VecProps w38 a.rootKey capRk) (vmk : VecProps w50 a.macKey capMk)
    (h32 : dec32.length = 32)
    (hptsN_ok : match v.receivingHdr with | none => True | some rhdr => rhdr.ptsNeeded = 0x30#32) :
    (c.base c.physAvail c.slotsAvail ∗ OptDecHeap m.Block v.receivingHdr w08 dec32 ∗
      IteBuf m w38 a.rootKey capRk ∗ IteBuf m w50 a.macKey capMk ∗
      ptsToUninit c.a0 216 ∗ W0 c.a0 216 u.epoch ∗ U0 c.a0 224 2088 ∗
      ptsTo c.a1 .full (leBytes64 (word64OfBytesLE (readSlice dec32 24 8) 0))) ⊢
      c.wp 165 [.i64 (BitVec.ofNat 64 a.rootKey.length), .i64 (BitVec.ofNat 64 a.macKey.length),
        .i64 w38, .i64 (BitVec.ofNat 64 capRk), .i64 w50, .i64 (BitVec.ofNat 64 capMk),
        .i64 w08, .i64 c.sretPtr,
        .i64 (word64OfBytesLE (readSlice dec32 8 8) 0),
        .i64 (word64OfBytesLE (readSlice dec32 0 8) 0),
        .v128 ((word64OfBytesLE (readSlice dec32 16 8) 0).zeroExtend 128)] := by
  have hmax_a : a.rootKey.length ≤ MAX_MALLOC_REQ ∧ a.macKey.length ≤ MAX_MALLOC_REQ := by
    simpa [V1StateAuthMaxOk, hpb, huc_c, OptAuthMaxOk, ha_c] using hmax
  have hph_eq : statesFromPbPhysNeed c.deps c.pb =
      optAllocPhysCost a.rootKey.length + optAllocPhysCost a.macKey.length + optDecPhys c.deps v.receivingHdr := by
    simp [statesFromPbPhysNeed, hpb, huc_c, optInlineAuthPhys, ha_c, inlineAuthPhysCost]
  have hsl_eq : statesFromPbSlotsNeed c.deps c.pb =
      optAllocSlotsCost a.rootKey.length + optAllocSlotsCost a.macKey.length + optDecSlots c.deps v.receivingHdr := by
    simp [statesFromPbSlotsNeed, hpb, huc_c, optInlineAuthSlots, ha_c, inlineAuthSlotsCost]
  set pa1 := c.physAvail - optAllocPhysCost a.rootKey.length
  set sa1 := c.slotsAvail - optAllocSlotsCost a.rootKey.length
  set pa2 := pa1 - optAllocPhysCost a.macKey.length
  set sa2 := sa1 - optAllocSlotsCost a.macKey.length
  have h278 : ∀ (dstRk : BitVec 64) (v8a : BitVec 128),
      v8a.truncate 64 = word64OfBytesLE (readSlice dec32 16 8) 0 →
      (c.base pa1 sa1 ∗ ClonedVecBuf m dstRk a.rootKey ∗ OptDecHeap m.Block v.receivingHdr w08 dec32 ∗
        IteBuf m w38 a.rootKey capRk ∗ IteBuf m w50 a.macKey capMk ∗
        ptsToUninit c.a0 168 ∗ U0 c.a0 168 8 ∗ U0 c.a0 176 40 ∗
        W0 c.a0 216 u.epoch ∗ W0 c.a0 224 dstRk ∗ U0 c.a0 232 8 ∗
        U0 c.a0 240 8 ∗ U0 c.a0 248 2064 ∗
        ptsTo c.a1 .full (leBytes64 (word64OfBytesLE (readSlice dec32 24 8) 0))) ⊢
      c.wp 278 [.i64 (BitVec.ofNat 64 a.rootKey.length), .i64 (BitVec.ofNat 64 a.macKey.length),
        .i64 (BitVec.ofNat 64 capRk), .i64 w50, .i64 (BitVec.ofNat 64 capMk), .i64 w38,
        .i64 w08, .i64 c.sretPtr, .i64 (word64OfBytesLE (readSlice dec32 8 8) 0),
        .i64 (word64OfBytesLE (readSlice dec32 0 8) 0), .v128 v8a] := by
    intro dstRk v8a hv8a; v2_unfold
    iStart as [[#hctx [hsretU [hpbU hheap]]] hcrk hdecH hbufR hbufM ha0_0 h168u ha0_176 h216 h224 ha0_232 h240u ha0_248 ha1]
    v2_step_br spqrStatesFromPb_ir_278
    v2_clone_vec_fast hctx, c.deps, m, w50, a.macKey, capMk, vmk, pa1, sa1,
      hheap, hbufM, hmax_a.2, (by omega), (by omega),
      spqrStatesFromPb_ir_281, spqrStatesFromPb_ir_279, spqrStatesFromPb_ir_280, dstMk, hcmk => (
      iApply (arm5_free_auth_282 c v u a capRk capMk w08 w38 w50 dstRk dstMk dec32 _ pa2 sa2
        hpb huc_c ha_c h32 vrk vmk hptsN_ok (by (repeat rw [fmov_roundtrip_trunc64]); exact hv8a)
        (by omega) (by omega) (by omega) (by omega))
      v2_frame!)
  v2_unfold
  iStart as [[#hctx [hsretU [hpbU hheap]]] hdecH hbufR hbufM ha0a h216 ha0b ha1]
  v2_split_u ha0a, c.a0, [168, 8, 40] => [ha0_0 [h168u ha0_176]]
  v2_split_uo ha0b, c.a0, 224, [8, 8, 8, 2064] => [h224u [ha0_232 [h240u ha0_248]]]
  v2_step_br spqrStatesFromPb_ir_165
  v2_clone_vec_fast hctx, c.deps, m, w38, a.rootKey, capRk, vrk, c.physAvail, c.slotsAvail,
    hheap, hbufR, hmax_a.1, (by omega), (by omega),
    spqrStatesFromPb_ir_277, spqrStatesFromPb_ir_166, spqrStatesFromPb_ir_167, dstRk, hcrk => (
    iApply (h278 dstRk _ (by (repeat rw [fmov_roundtrip_trunc64]); apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]))
    v2_frame!)

private theorem arm5_auth_128 (v : V1State.Chunked.NoHeaderReceived) (w08 : BitVec 64)
    (dec32 uc56 : List (BitVec 8)) (Huc : SepProp)
    (hpb : c.pb.innerState = some (.noHeaderReceived v))
    (hmax : V1StateAuthMaxOk c.pb)
    (hphys : statesFromPbPhysNeed c.deps c.pb ≤ c.physAvail)
    (hslots : statesFromPbSlotsNeed c.deps c.pb ≤ c.slotsAvail)
    (h32 : dec32.length = 32) (hucP : OptUcNoHdrFlat m v.uc uc56 Huc)
    (hptsN_ok : match v.receivingHdr with | none => True | some rhdr => rhdr.ptsNeeded = 0x30#32) :
    (c.base c.physAvail c.slotsAvail ∗ OptDecHeap m.Block v.receivingHdr w08 dec32 ∗ Huc ∗
      ptsToUninit c.a0 216 ∗ W0 c.a0 216 (word64OfBytesLE (readSlice uc56 48 8) 0) ∗
      U0 c.a0 224 2088 ∗ ptsTo c.a1 .full (leBytes64 (word64OfBytesLE (readSlice dec32 24 8) 0))) ⊢
      c.wp 128 [.i64 (word64OfBytesLE (readSlice uc56 0 8) 0),
        .i64 (word64OfBytesLE (readSlice uc56 16 8) 0), .i64 w08,
        .i64 (word64OfBytesLE (readSlice uc56 40 8) 0),
        .i64 (word64OfBytesLE (readSlice uc56 8 8) 0), .i64 c.sretPtr,
        .i64 (word64OfBytesLE (readSlice dec32 8 8) 0),
        .i64 (word64OfBytesLE (readSlice dec32 0 8) 0),
        .i64 (word64OfBytesLE (readSlice uc56 32 8) 0),
        .i64 (word64OfBytesLE (readSlice uc56 24 8) 0),
        .v128 ((word64OfBytesLE (readSlice dec32 16 8) 0).zeroExtend 128)] := by
  v2_unfold
  iStart as [[#hctx [hsretU [hpbU hheap]]] hdecH hucH ha0a h216 ha0b ha1]
  cases huc_c : v.uc with
  | none =>
    simp only [OptUcNoHdrFlat, huc_c] at hucP; rcases hucP with ⟨hw30, rfl⟩
    rw [hw30]; v2_step_br spqrStatesFromPb_ir_128; wp_br_false addPState_ls_false_niche2
    v2_step_jmp spqrStatesFromPb_ir_129
    v2_reclaim [ha0a h216 ha0b] => ha0; v2_reclaim [ha1] => ha1u
    have herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
      cases hrh : v.receivingHdr with
      | none =>
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.from_pb,
          hrh, huc_c, Bind.bind, Except.bind, Functor.map, Except.map]
      | some rhdr =>
        simp only [hrh] at hptsN_ok
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.from_pb,
          hrh, hptsN_ok, HEADER_SIZE, AUTHENTICATOR_MACSIZE, huc_c, Bind.bind, Except.bind, Functor.map, Except.map]
    iApply (arm5_err_291 c v _ w08 dec32 c.physAvail c.slotsAvail ⟨herr, Nat.sub_le _ _, Nat.sub_le _ _⟩)
    v2_frame!
  | some u =>
    simp only [OptUcNoHdrFlat, huc_c] at hucP; rcases hucP with ⟨hep, hauthP⟩
    cases ha_c : u.auth with
    | none =>
      simp only [ha_c] at hauthP; rcases hauthP with ⟨hw30, rfl⟩
      rw [hw30]; v2_step_br spqrStatesFromPb_ir_128; wp_br_false addPState_ls_false_niche1
      v2_step_jmp spqrStatesFromPb_ir_129
      v2_reclaim [ha0a h216 ha0b] => ha0; v2_reclaim [ha1] => ha1u
      have herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
        cases hrh : v.receivingHdr with
        | none =>
          simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.from_pb,
            hrh, huc_c, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.NoHeaderReceived.from_pb, ha_c,
            Bind.bind, Except.bind, Functor.map, Except.map]
        | some rhdr =>
          simp only [hrh] at hptsN_ok
          simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.from_pb,
            hrh, hptsN_ok, HEADER_SIZE, AUTHENTICATOR_MACSIZE, huc_c,
            CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.NoHeaderReceived.from_pb, ha_c,
            Bind.bind, Except.bind, Functor.map, Except.map]
      iApply (arm5_err_291 c v _ w08 dec32 c.physAvail c.slotsAvail ⟨herr, Nat.sub_le _ _, Nat.sub_le _ _⟩)
      v2_frame!
    | some a =>
      simp only [ha_c] at hauthP
      rcases hauthP with ⟨cRk, cMk, bRk, bMk, vrk, vmk, hw30, hw38, hw40, hw48, hw50, hw58, rfl⟩
      rw [hw30, hw38, hw40, hw48, hw50, hw58, hep]
      v2_step_br spqrStatesFromPb_ir_128
      wp_br_true (addPState_ls_true_of_lt63 vrk.hc63)
      iApply (arm5_clone_auth_165 c v u a cRk cMk w08 bRk bMk dec32 hpb huc_c ha_c hmax hphys hslots
        vrk vmk h32 hptsN_ok)
      v2_frame!

end Arm5Helpers

/-- Exported V2 Arm 5 (`NoHeaderReceived`, `B56`): 44 blocks on `spqrStatesFromPbIR`. -/
theorem wp_arm5_noHeaderReceived
    {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (allocaBase : Nat → BitVec 64) (pbPtr sretPtr : BitVec 64)
    (pb : V1State) (physAvail slotsAvail : Nat)
    (v : V1State.Chunked.NoHeaderReceived)
    (hab : AllocaBaseBoundsOk spqrStatesFromPbIR.allocas allocaBase)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hpb : pb.innerState = some (.noHeaderReceived v))
    (hmax : V1StateAuthMaxOk pb)
    (hphys : statesFromPbPhysNeed deps pb ≤ physAvail)
    (hslots : statesFromPbSlotsNeed deps pb ≤ slotsAvail) :
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 8 ∗
      ChunkedNoHeaderReceivedPBOwn m.Block (pbPtr + 8#64) .full v ∗
      ptsToUninit (pbPtr + 0x68#64) 120 ∗ m.Heap physAvail slotsAvail ∗
      ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 56 [.i64 pbPtr, .i64 sretPtr] := by
  let c : StatesV2Ctx := ⟨deps, allocaBase, pbPtr, sretPtr, pb, physAvail, slotsAvail, hab, hsret⟩
  iStart as [#hctx hsretU hpb0 hchunk hpbTail hheap ha0 ha1]
  dsimp only [ChunkedNoHeaderReceivedPBOwn]
  iDestruct hchunk as [%_hbnd [hoptDec hoptUc]]
  iDestruct (unpack_optPolyDecPB m.Block (pbPtr + 8#64) v.receivingHdr) with [hoptDec] as
    ⟨%w08, %dec32, %hdecP, hdec0, hdec32, hdecH⟩
  have h32 : dec32.length = 32 := hdecP.2
  dsimp only [ptsToU64]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at *
  have hucFlat : OptUnchunkedNoHeaderReceivedPBOwn m.Block (pbPtr + 48#64) .full v.uc ⊢
      ∃ₛ uc56 : List (BitVec 8), ∃ₛ Huc : SepProp,
        ⌜uc56.length = 56 ∧ OptUcNoHdrFlat m v.uc uc56 Huc⌝ ∗ ptsTo (pbPtr + 48#64) .full uc56 ∗ Huc := by
    cases huc_c : v.uc with
    | none =>
      dsimp only [OptUnchunkedNoHeaderReceivedPBOwn, ptsToU64]
      iStart as ⟨%t48, %ht48, hw30, htP⟩
      iCombine hw30 htP as h56; rw [ptsTo_merge_eq (n1 := 8) (n2 := 48) _ _ (leBytes64_length _) ht48.2]
      iExists (leBytes64 nicheMinus2Word ++ t48); iExists emp; iSplitL []
      · iPureIntro; exact ⟨by simp [ht48.2], word64_readSlice_0_leBytes64 _ _, rfl⟩
      · iFrame!
    | some u =>
      dsimp only [OptUnchunkedNoHeaderReceivedPBOwn, UnchunkedNoHeaderReceivedPBOwn, ptsToU64]
      iStart as [%_hb [hauthO hepP]]
      iDestruct (v2_flatten_optAuth48 m (pbPtr + 48#64) u.auth) with [hauthO] as ⟨%u48, %H, %h48P, hu48P, hH⟩
      rcases h48P with ⟨hu48L, hauthF⟩
      iCombine hu48P hepP as h56
      rw [ptsTo_merge_eq (n1 := 48) (n2 := 8) _ _ hu48L (leBytes64_length _)]
      iExists (u48 ++ leBytes64 u.epoch); iExists H; iSplitL []
      · iPureIntro; refine ⟨by simp [hu48L], ?_, ?_⟩
        · rw [word64_readSlice_append_right (by omega), hu48L, Nat.sub_self]
          have h := word64_readSlice_0_leBytes64 u.epoch []
          simp only [List.append_nil] at h; exact h
        · cases ha_c : u.auth with
          | none =>
            simp only [OptAuthFlatSpec, ha_c] at hauthF
            exact ⟨by rw [word64_readSlice_append_left (by omega)]; exact hauthF.1, hauthF.2⟩
          | some a =>
            simp only [OptAuthFlatSpec, ha_c] at hauthF
            rcases hauthF with ⟨cRk, cMk, bRk, bMk, vrk, vmk, h0, h8, h16, h24, h32', h40, hHeq⟩
            exact ⟨cRk, cMk, bRk, bMk, vrk, vmk,
              by rw [word64_readSlice_append_left (by omega)]; exact h0,
              by rw [word64_readSlice_append_left (by omega)]; exact h8,
              by rw [word64_readSlice_append_left (by omega)]; exact h16,
              by rw [word64_readSlice_append_left (by omega)]; exact h24,
              by rw [word64_readSlice_append_left (by omega)]; exact h32',
              by rw [word64_readSlice_append_left (by omega)]; exact h40, hHeq⟩
      · iFrame!
  iDestruct (hucFlat) with [hoptUc] as ⟨%uc56, %Huc, %hucFP, huc56P, hucH⟩
  rcases hucFP with ⟨huc56L, hucP⟩
  set dec40 := leBytes64 w08 ++ dec32
  set pb96 := dec40 ++ uc56
  have hdec40L : dec40.length = 40 := by simp [dec40, h32]
  have hpb96L : pb96.length = 96 := by simp [pb96, hdec40L, huc56L]
  iCombine hdec0 hdec32 as hdec40P
  rw [show (ptsTo (pbPtr + 8#64) .full (leBytes64 w08) ∗ ptsTo (pbPtr + 16#64) .full dec32) =
      ptsTo (pbPtr + 8#64) .full dec40 by
    symm; rw [ptsTo_append (by simp [h32]), leBytes64_length, BitVec.add_assoc, ← BitVec.ofNat_add]]
  iCombine hdec40P huc56P as hpb96P
  rw [show (ptsTo (pbPtr + 8#64) .full dec40 ∗ ptsTo (pbPtr + 48#64) .full uc56) =
      ptsTo (pbPtr + 8#64) .full pb96 by
    symm; rw [ptsTo_append (by simp [hdec40L, huc56L]), hdec40L, BitVec.add_assoc, ← BitVec.ofNat_add]]
  v2_split_u ha0, allocaBase 0, [216, 8, 2088] => [ha0a [ha0_216 ha0b]]
  v2_step_br spqrStatesFromPb_ir_56
  have hr0 : word64OfBytesLE (readSlice pb96 0 8) 0 = w08 := by
    rw [word64_readSlice_append_left (by omega)]; exact word64_readSlice_0_leBytes64 w08 dec32
  have hrD (k n : Nat) (hk : k + n ≤ 32) : readSlice pb96 (8 + k) n = readSlice dec32 k n := by
    rw [readSlice_append_left (by omega)]
    dsimp only [dec40]; rw [readSlice_append_right (by simp), leBytes64_length, Nat.add_sub_cancel_left]
  have hrU (k : Nat) (hk : k + 8 ≤ 56) :
      word64OfBytesLE (readSlice pb96 (40 + k) 8) 0 = word64OfBytesLE (readSlice uc56 k 8) 0 := by
    rw [word64_readSlice_append_right (by omega), hdec40L, Nat.add_sub_cancel_left]
  rw [hr0, hrD 0 8 (by decide), hrD 8 8 (by decide), hrD 16 8 (by decide), hrD 24 8 (by decide),
    hrU 0 (by decide), hrU 8 (by decide), hrU 16 (by decide), hrU 24 (by decide),
    hrU 32 (by decide), hrU 40 (by decide), hrU 48 (by decide)]
  cases hrh : v.receivingHdr with
  | none =>
    dsimp only [OptDecHeap]; iDestruct hdecH as %hw0; subst hw0
    wp_br_t
    v2_reclaim [hpb0 hpb96P hpbTail] => hpbAll
    iApply (arm5_auth_128 c v vecNoneNicheWord dec32 uc56 Huc hpb hmax hphys hslots h32 hucP (by simp [hrh]))
    simp only [hrh, OptDecHeap]; v2_frame!
  | some rhdr =>
    iDestruct (optDec_some_pure m.Block rhdr w08 dec32) with [hdecH] as [%hpure hdecH]
    rcases hpure with ⟨capPts, hcap63, rfl, hpn_eq⟩
    wp_br_false (addPState_eq_false_of_lt63 hcap63)
    v2_step_br spqrStatesFromPb_ir_57
    v2_reclaim [hpb0 hpb96P hpbTail] => hpbAll
    rw [hrD 16 4 (by decide), hpn_eq]
    by_cases hpn : rhdr.ptsNeeded = 0x30#32
    · have hbr_eq : Arm64.ConditionHolds .EQ (AtomSep.subPState rhdr.ptsNeeded 0x30#32) = true := by
        rw [hpn]; decide
      wp_br_true hbr_eq
      iApply (arm5_auth_128 c v (BitVec.ofNat 64 capPts) dec32 uc56 Huc hpb hmax hphys hslots h32 hucP
        (by simp [hrh, hpn]))
      simp only [hrh]; v2_frame!
    · wp_br_false (subPState32_eq_false hpn)
      have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .msgDecode) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.from_pb,
          hrh, hpn, HEADER_SIZE, AUTHENTICATOR_MACSIZE, Bind.bind, Except.bind, Functor.map, Except.map]
      v2_reclaim [ha0a ha0_216 ha0b] => ha0_all; v2_reclaim [ha1] => ha1u
      iDestruct (unpack_optDecHeap_some m rhdr (BitVec.ofNat 64 capPts) dec32) with [hdecH] as
        ⟨%capD, %bufD, %hdP, hnest⟩
      rcases hdP with ⟨hc59, hleD, hneD, hcapEq, hd0, hd8, _, _⟩
      have hceq : capPts = capD := by
        have h1 := congrArg BitVec.toNat hcapEq; simp only [BitVec.toNat_ofNat] at h1; omega
      subst hceq; rw [hd0, hd8]
      have hok : c.errOk .msgDecode physAvail slotsAvail := ⟨herr, Nat.sub_le _ _, Nat.sub_le _ _⟩
      cases huc_c : v.uc with
      | none =>
        simp only [OptUcNoHdrFlat, huc_c] at hucP; rcases hucP with ⟨hw30, rfl⟩
        rw [hw30]; v2_step_br spqrStatesFromPb_ir_58; wp_br_true subPState_cc_true_niche2
        v2_step_jmp spqrStatesFromPb_ir_163
        iApply (arm5_drop_pts_292 c _ _ .msgDecode rhdr capPts bufD physAvail slotsAvail hok hc59 hleD hneD)
        v2_frame!; iApply (spqrErrWitness_msgDecode _ _); iFrame!
      | some u =>
        simp only [OptUcNoHdrFlat, huc_c] at hucP; rcases hucP with ⟨_, hauthP⟩
        cases ha_c : u.auth with
        | none =>
          simp only [ha_c] at hauthP; rcases hauthP with ⟨hw30, rfl⟩
          rw [hw30]; v2_step_br spqrStatesFromPb_ir_58; wp_br_true subPState_cc_true_niche1
          v2_step_jmp spqrStatesFromPb_ir_163
          iApply (arm5_drop_pts_292 c _ _ .msgDecode rhdr capPts bufD physAvail slotsAvail hok hc59 hleD hneD)
          v2_frame!; iApply (spqrErrWitness_msgDecode _ _); iFrame!
        | some a =>
          simp only [ha_c] at hauthP
          rcases hauthP with ⟨cRk, cMk, bRk, bMk, vrk, vmk, hw30, hw38, hw40, hw48, hw50, hw58, rfl⟩
          rw [hw30, hw38, hw48, hw50, hw58]
          iDestruct hucH as [hbufR hbufM]
          v2_step_br spqrStatesFromPb_ir_58; wp_br_false (subPState_cc_false_of_lt63 vrk.hc63)
          v2_step_br spqrStatesFromPb_ir_59
          v2_opt_dealloc_ite hctx, deps, m, bRk, a.rootKey, cRk, vrk, physAvail, slotsAvail, hbufR, hheap,
            spqrStatesFromPb_ir_60 => (
              v2_step_br spqrStatesFromPb_ir_61
              v2_opt_dealloc_ite hctx, deps, m, bMk, a.macKey, cMk, vmk, physAvail, slotsAvail, hbufM, hheap,
                spqrStatesFromPb_ir_62 => (
                  (try v2_step_jmp spqrStatesFromPb_ir_163)
                  iApply (arm5_drop_pts_292 c _ _ .msgDecode rhdr capPts bufD physAvail slotsAvail hok hc59 hleD hneD)
                  v2_frame!; iApply (spqrErrWitness_msgDecode _ _); iFrame!))

/-! ## 2. Arm 9 (`Ct1Acknowledged`, `B21` — 42 Blocks) -/

section Arm9Helpers

variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  (c : StatesV2Ctx (F := F) (onExit := onExit) (pl := pl) (ctx := ctx) (m := m))

omit [SepPersistent ctx] in
private theorem arm9_err_374 (x24 x27 x26 : BitVec 64) (err : Error) (pa sa : Nat)
    (hok : c.errOk err pa sa) :
    (ptsToUninit c.sretPtr 0x3a0 ∗ SpqrErrWitness x26 x24 x27 err ∗
      ptsToUninit c.pbPtr 0xe0 ∗ m.Heap pa sa ∗
      ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 374 [.i64 c.sretPtr, .i64 x24, .i64 x27, .i64 x26] := by
  iStart as [hsretU hwit hpb hheap ha0 ha1]
  v2_split_u hsretU, c.sretPtr, [8, 8, 16, 0x380] => [hs0 [hs8 [hs16 hs32]]]
  v2_step_jmp spqrStatesFromPb_ir_374
  v2_step_jmp spqrStatesFromPb_ir_375
  have hpack := pack_spqrErr_3u64 (c.sretPtr + 8#64) x26 x24 x27 err
    (add_ofNat_bound c.hsret (by decide))
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at hpack
  iApply (wp_err_443 c.deps c.allocaBase c.pbPtr c.sretPtr c.pb err
    c.physAvail c.slotsAvail pa sa c.hsret hok.1 hok.2.1 hok.2.2)
  iFrame!; iApply (hpack); iFrame!

private theorem arm9_drop_pts_227 (x26 x24 x27 : BitVec 64) (err : Error) (d : PolynomialDecoder)
    (capPts : Nat) (bufPts : BitVec 64) (pa sa : Nat) (hok : c.errOk err pa sa)
    (hc59 : capPts < 2 ^ 59) (hle : d.pts.length ≤ capPts) (hne : bufPts ≠ 0#64) :
    (c.base pa sa ∗ IteNestedBuf m bufPts d.pts capPts ∗ SpqrErrWitness x26 x24 x27 err ∗
      ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 227 [.i64 (BitVec.ofNat 64 d.pts.length), .i64 (BitVec.ofNat 64 capPts),
        .i64 bufPts, .i64 c.sretPtr, .i64 x24, .i64 x27, .i64 x26] := by
  v2_unfold
  iStart as [[#hctx [hsretU [hpb hheap]]] hnv hwit ha0 ha1]
  have hb232 : (c.base pa sa ∗ SpqrErrWitness x26 x24 x27 err ∗
      ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗
      (if capPts = 0 then emp else ptsToUninit bufPts (24 * capPts) ∗ m.Block bufPts (24 * capPts))) ⊢
      c.wp 232 [.i64 (BitVec.ofNat 64 capPts), .i64 c.sretPtr, .i64 x24, .i64 x27, .i64 bufPts, .i64 x26] := by
    v2_unfold
    iStart as [[#hctx [hsretU [hpb hheap]]] hwit ha0 ha1 hbf]
    v2_step_br spqrStatesFromPb_ir_232
    by_cases hc0 : capPts = 0
    · simp only [hc0, ↓reduceIte]; iDestruct hbf as _; wp_br_t
      iApply (arm9_err_374 c x24 x27 x26 err pa sa hok); v2_frame!
    · simp only [hc0, ↓reduceIte]; iDestruct hbf as [hu hblk]
      wp_br_false (ofNat64_beq_zero_false (by omega) hc0)
      v2_auto_ops spqrStatesFromPb_ir_233
      rw [mul24_shl_eq capPts]
      v2_dealloc hctx, c.deps, bufPts, 24 * capPts, pa, sa, hu, hblk, hheap, hne
      v2_auto_steps; v2_term spqrStatesFromPb_ir_233; v2_jump_fast
      iApply (arm9_err_374 c x24 x27 x26 err pa sa hok); v2_frame!
  v2_step_br spqrStatesFromPb_ir_227
  v2_drop_nested_loop c.deps, m, d, capPts, bufPts, hle, hnv, pa, sa, spqrStatesFromPb_ir_228,
    229, 230, 231, 232,
    [.i64 (BitVec.ofNat 64 capPts), .i64 c.sretPtr, .i64 x24, .i64 x27, .i64 bufPts, .i64 x26],
    (SpqrErrWitness x26 x24 x27 err ∗ ptsToUninit c.sretPtr 0x3a0 ∗
      ptsToUninit c.pbPtr 0xe0 ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8), hb232

private theorem arm9_err_226 (v : V1State.Chunked.Ct1Acknowledged)
    (w22 x24 x27 x26 : BitVec 64) (src32 : List (BitVec 8)) (err : Error) (pa sa : Nat)
    (hok : c.errOk err pa sa) :
    (c.base pa sa ∗ OptDecHeap m.Block v.receivingEk w22 src32 ∗ SpqrErrWitness x26 x24 x27 err ∗
      ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 226 [.i64 w22, .i64 c.sretPtr, .i64 x24, .i64 x27,
        .i64 (word64OfBytesLE (readSlice src32 8 8) 0), .i64 x26,
        .i64 (word64OfBytesLE (readSlice src32 0 8) 0)] := by
  v2_unfold
  iStart as [[#hctx [hsretU [hpb hheap]]] hdecH hwit ha0 ha1]
  cases hrek : v.receivingEk with
  | none =>
    dsimp only [OptDecHeap]; iDestruct hdecH as %hw0; subst hw0
    v2_step_br spqrStatesFromPb_ir_226; wp_br_t
    iApply (arm9_err_374 c x24 x27 x26 err pa sa hok); v2_frame!
  | some rek =>
    iDestruct (unpack_optDecHeap_some m rek w22 src32) with [hdecH] as ⟨%capPts, %buf0, %hdP, hnest⟩
    rcases hdP with ⟨hc59, hle, hne, rfl, hd0, hd8, _, _⟩
    rw [hd0, hd8]
    v2_step_br spqrStatesFromPb_ir_226
    wp_br_false (addPState_eq_false_of_lt63 (by omega))
    iApply (arm9_drop_pts_227 c x26 x24 x27 err rek capPts buf0 pa sa hok hc59 hle hne)
    v2_frame!

private theorem arm9_err_371 (uc : Ct1Sent (spqrAuthApi F)) (up : Ct1SentUcParts m uc)
    (x24 : BitVec 64) (pa sa : Nat) (hok : c.errOk .stateDecode pa sa) :
    (c.base pa sa ∗ (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1) ∗
      ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 371 [.i64 (BitVec.ofNat 64 up.capCt1), .i64 up.bufCt1, .i64 c.sretPtr, .i64 x24] := by
  v2_unfold
  iStart as [[#hctx [hsretU [hpb hheap]]] hct ha0 ha1]
  v2_step_br spqrStatesFromPb_ir_371
  v2_opt_dealloc hctx, c.deps, up.bufCt1, up.capCt1, pa, sa, hct, hheap, up.ct63, up.ct_ne,
    spqrStatesFromPb_ir_372 => (
      v2_step_jmp spqrStatesFromPb_ir_373
      iApply (arm9_err_374 c x24 up.bufCt1 0#64 .stateDecode pa sa hok)
      v2_frame!; iApply (spqrErrWitness_stateDecode _ _); iFrame!)

private theorem arm9_err_370 (uc : Ct1Sent (spqrAuthApi F)) (up : Ct1SentUcParts m uc)
    (x24 : BitVec 64) (pa sa : Nat) (hok : c.errOk .stateDecode pa sa) :
    (c.base pa sa ∗ ptsToUninit up.bufEs up.capEs ∗ m.Block up.bufEs up.capEs ∗
      (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1) ∗
      ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 370 [.i64 up.bufEs, .i64 (BitVec.ofNat 64 up.capEs),
        .i64 (BitVec.ofNat 64 up.capCt1), .i64 up.bufCt1, .i64 c.sretPtr, .i64 x24] := by
  v2_unfold
  iStart as [[#hctx [hsretU [hpb hheap]]] hu hblk hct ha0 ha1]
  v2_auto_ops spqrStatesFromPb_ir_370
  v2_dealloc hctx, c.deps, up.bufEs, up.capEs, pa, sa, hu, hblk, hheap, up.es_ne
  v2_auto_steps; v2_term spqrStatesFromPb_ir_370; v2_jump_fast
  iApply (arm9_err_371 c uc up x24 pa sa hok); v2_frame!

private theorem arm9_err_312 (uc : Ct1Sent (spqrAuthApi F)) (up : Ct1SentUcParts m uc)
    (x24 : BitVec 64) (pa sa : Nat) (hok : c.errOk .stateDecode pa sa) :
    (c.base pa sa ∗ up.dropHeaps ∗ ptsToUninit c.a0 104 ∗ W0 c.a0 104 (BitVec.ofNat 64 up.capMk) ∗
      U0 c.a0 112 2200 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 312 [.i64 (BitVec.ofNat 64 up.capHdr), .i64 (BitVec.ofNat 64 up.capRk),
        .i64 up.bufHdr, .i64 up.bufRk, .i64 (BitVec.ofNat 64 up.capEs),
        .i64 (BitVec.ofNat 64 up.capCt1), .i64 up.bufMk, .i64 up.bufEs,
        .i64 up.bufCt1, .i64 c.sretPtr, .i64 x24] := by
  have hb316 : ∀ (x24' : BitVec 64),
      (c.base pa sa ∗
        (if up.capHdr = 0 then emp else ptsToUninit up.bufHdr up.capHdr ∗ m.Block up.bufHdr up.capHdr) ∗
        (if up.capEs = 0 then emp else ptsToUninit up.bufEs up.capEs ∗ m.Block up.bufEs up.capEs) ∗
        (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1) ∗
        ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 316 [.i64 (BitVec.ofNat 64 up.capHdr), .i64 (BitVec.ofNat 64 up.capEs),
        .i64 up.bufEs, .i64 up.bufHdr, .i64 (BitVec.ofNat 64 up.capCt1),
        .i64 up.bufCt1, .i64 c.sretPtr, .i64 x24'] := by
    intro x24'; v2_unfold
    iStart as [[#hctx [hsretU [hpb hheap]]] hhdr hes hct ha0 ha1]
    v2_step_br spqrStatesFromPb_ir_316
    v2_opt_dealloc hctx, c.deps, up.bufHdr, up.capHdr, pa, sa, hhdr, hheap, up.hdr63, up.hdr_ne,
      spqrStatesFromPb_ir_317 => (
        v2_step_br spqrStatesFromPb_ir_318
        by_cases hc : up.capEs = 0
        · iDestruct (ite_emp_eq_zero hc) with [hes] as _
          wp_br_true (ofNat64_beq_zero_true hc)
          iApply (arm9_err_371 c uc up x24' pa sa hok); v2_frame!
        · iDestruct (ite_emp_ne_zero hc) with [hes] as [hu hblk]
          wp_br_false (ofNat64_beq_zero_false up.es63 hc)
          v2_step_jmp spqrStatesFromPb_ir_319
          iApply (arm9_err_370 c uc up x24' pa sa hok); v2_frame!)
  dsimp only [Ct1SentUcParts.dropHeaps]; v2_unfold
  iStart as [[#hctx [hsretU [hpb hheap]]] [hrk [hmk [hhdr [hes hct]]]] ha0a h104 ha0b ha1]
  v2_step_br spqrStatesFromPb_ir_312
  v2_opt_dealloc hctx, c.deps, up.bufRk, up.capRk, pa, sa, hrk, hheap, up.rk63, up.rk_ne,
    spqrStatesFromPb_ir_313 => (
      v2_step_br spqrStatesFromPb_ir_314
      v2_reclaim [ha0a h104 ha0b] => ha0
      v2_opt_dealloc hctx, c.deps, up.bufMk, up.capMk, pa, sa, hmk, hheap, up.mk63, up.mk_ne,
        spqrStatesFromPb_ir_315 => (iApply (hb316 _); v2_frame!))

private theorem arm9_err_362 (uc : Ct1Sent (spqrAuthApi F)) (up : Ct1SentUcParts m uc)
    (x24 : BitVec 64) (pa sa : Nat) (hok : c.errOk .stateDecode pa sa) :
    (c.base pa sa ∗ up.dropHeaps ∗ ptsToUninit c.a0 80 ∗ W0 c.a0 80 up.bufEs ∗ U0 c.a0 88 8 ∗
      W0 c.a0 96 (BitVec.ofNat 64 up.capRk) ∗ W0 c.a0 104 (BitVec.ofNat 64 up.capMk) ∗
      U0 c.a0 112 8 ∗ W0 c.a0 120 (BitVec.ofNat 64 up.capEs) ∗ U0 c.a0 128 16 ∗
      W0 c.a0 144 up.bufHdr ∗ U0 c.a0 152 16 ∗ W0 c.a0 168 up.bufMk ∗ U0 c.a0 176 40 ∗
      W0 c.a0 216 (BitVec.ofNat 64 up.capHdr) ∗ U0 c.a0 224 2088 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 362 [.i64 up.bufRk, .i64 (BitVec.ofNat 64 up.capCt1), .i64 up.bufCt1, .i64 c.sretPtr, .i64 x24] := by
  have hb366 : (c.base pa sa ∗
      (if up.capHdr = 0 then emp else ptsToUninit up.bufHdr up.capHdr ∗ m.Block up.bufHdr up.capHdr) ∗
      (if up.capEs = 0 then emp else ptsToUninit up.bufEs up.capEs ∗ m.Block up.bufEs up.capEs) ∗
      (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1) ∗
      ptsToUninit c.a0 80 ∗ W0 c.a0 80 up.bufEs ∗ U0 c.a0 88 32 ∗
      W0 c.a0 120 (BitVec.ofNat 64 up.capEs) ∗ U0 c.a0 128 16 ∗ W0 c.a0 144 up.bufHdr ∗
      U0 c.a0 152 64 ∗ W0 c.a0 216 (BitVec.ofNat 64 up.capHdr) ∗ U0 c.a0 224 2088 ∗
      ptsToUninit c.a1 8) ⊢
      c.wp 366 [.i64 (BitVec.ofNat 64 up.capCt1), .i64 up.bufCt1, .i64 c.sretPtr, .i64 x24] := by
    v2_unfold
    iStart as [[#hctx [hsretU [hpb hheap]]] hhdr hes hct hg0 h80 hg88 h120 hg128 h144 hg152 h216 hg224 ha1]
    v2_step_br spqrStatesFromPb_ir_366
    v2_opt_dealloc hctx, c.deps, up.bufHdr, up.capHdr, pa, sa, hhdr, hheap, up.hdr63, up.hdr_ne,
      spqrStatesFromPb_ir_367 => (
        v2_step_br spqrStatesFromPb_ir_368
        by_cases hc : up.capEs = 0
        · iDestruct (ite_emp_eq_zero hc) with [hes] as _
          wp_br_true (ofNat64_beq_zero_true hc)
          v2_reclaim [hg0 h80 hg88 h120 hg128 h144 hg152 h216 hg224] => ha0
          iApply (arm9_err_371 c uc up x24 pa sa hok); v2_frame!
        · iDestruct (ite_emp_ne_zero hc) with [hes] as [hu hblk]
          wp_br_false (ofNat64_beq_zero_false up.es63 hc)
          v2_step_jmp spqrStatesFromPb_ir_369
          v2_reclaim [hg0 h80 hg88 h120 hg128 h144 hg152 h216 hg224] => ha0
          iApply (arm9_err_370 c uc up x24 pa sa hok); v2_frame!)
  dsimp only [Ct1SentUcParts.dropHeaps]; v2_unfold
  iStart as [[#hctx [hsretU [hpb hheap]]] [hrk [hmk [hhdr [hes hct]]]] hg0 h80 hg88 h96 h104
    hg112 h120 hg128 h144 hg152 h168 hg176 h216 hg224 ha1]
  v2_step_br spqrStatesFromPb_ir_362
  v2_opt_dealloc hctx, c.deps, up.bufRk, up.capRk, pa, sa, hrk, hheap, up.rk63, up.rk_ne,
    spqrStatesFromPb_ir_363 => (
      v2_step_br spqrStatesFromPb_ir_364
      v2_reclaim [hg88 h96 h104 hg112] => hg88_32
      v2_opt_dealloc hctx, c.deps, up.bufMk, up.capMk, pa, sa, hmk, hheap, up.mk63, up.mk_ne,
        spqrStatesFromPb_ir_365 => (
          v2_reclaim [hg152 h168 hg176] => hg152_64
          iApply (hb366); v2_frame!))

private theorem arm9_ok_114 (uc : Ct1Sent (spqrAuthApi F)) (up : Ct1SentUcParts m uc)
    (dec : PolyDecoder) (cap0 : Nat) (mid376 : List (BitVec 8)) (wDone : BitVec 64)
    (b248 : List (BitVec 8)) (pa sa : Nat)
    (hres : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .ok (.ct1Acknowledged { uc := uc, receiving_ek := dec }))
    (hmid : mid376.length = 376) (hwDone : wDone.truncate 8 = if dec.isComplete then 1#8 else 0#8)
    (hb248_len : b248.length = 16) (hb248_r7 : readSlice b248 7 8 = leBytes64 uc.epoch)
    (hb248_t8 : b248.take 8 = (leBytes64 (BitVec.ofNat 64 uc.ct1.length)).drop 1 ++ (leBytes64 uc.epoch).take 1)
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa) :
    (c.base pa sa ∗ up.liveHeaps ∗ PolyDecCoreHeap m.Block dec cap0 mid376 ∗
      ptsToUninit c.a0 64 ∗ W0 c.a0 64 (BitVec.ofNat 64 uc.auth.macKey.length) ∗
      W0 c.a0 72 (BitVec.ofNat 64 uc.es.length) ∗ W0 c.a0 80 up.bufEs ∗ U0 c.a0 88 8 ∗
      W0 c.a0 96 (BitVec.ofNat 64 up.capRk) ∗ W0 c.a0 104 (BitVec.ofNat 64 up.capMk) ∗
      U0 c.a0 112 8 ∗ W0 c.a0 120 (BitVec.ofNat 64 up.capEs) ∗
      W0 c.a0 128 (BitVec.ofNat 64 uc.hdr.length) ∗ U0 c.a0 136 8 ∗ W0 c.a0 144 up.bufHdr ∗
      U0 c.a0 152 16 ∗ W0 c.a0 168 up.bufMk ∗ U0 c.a0 176 40 ∗
      W0 c.a0 216 (BitVec.ofNat 64 up.capHdr) ∗
      ptsTo (c.a0 + 224#64) .full (leBytes32 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((leBytes64 (BitVec.ofNat 64 uc.ct1.length)).headD 0#8))))) ∗
      U0 c.a0 228 12 ∗ W0 c.a0 240 (BitVec.ofNat 64 uc.auth.rootKey.length) ∗
      P0 c.a0 248 b248 ∗ U0 c.a0 264 1632 ∗ W0 c.a0 1896 (BitVec.ofNat 64 cap0) ∗
      P0 c.a0 1904 mid376 ∗ W0 c.a0 2280 (BitVec.ofNat 64 dec.ptsNeeded) ∗
      W0 c.a0 2288 wDone ∗ U0 c.a0 2296 16 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 114 [.i64 (BitVec.ofNat 64 up.capCt1), .i64 up.bufRk, .i64 up.bufCt1, .i64 c.sretPtr,
        .i64 (BitVec.ofNat 64 cap0)] := by
  v2_unfold
  iStart as [[#hctx [hsretU [hpbU hheap]]] hucH hcore hg0 h64 h72 h80 hg88 h96 h104 hg112 h120 h128
    hg136 h144 hg152 h168 hg176 h216 h224 hg228 h240 h248 hg264 h1896 hmidP h2280 h2288 hg2296 ha1]
  v2_split_uo hg136, c.a0, 136, [4, 4] => [hg136a hb94u]
  v2_split_uo hg152, c.a0, 152, [8, 8] => [hg152a h160u]
  v2_split_uo hg176, c.a0, 176, [4, 4, 8, 16, 8] => [hg176a [h180u [h184u [hg192 h208u]]]]
  v2_split_uo hg228, c.a0, 228, [4, 8] => [hg228a h232u]
  v2_split_uo hg264, c.a0, 264, [312, 8, 32, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16,
      16, 16, 8, 8, 24, 8, 16, 992] =>
    [hs100u [hg576 [hu250u [h616u [h632u [h648u [h664u [h680u [h696u [h712u [h728u [h744u
      [h760u [h776u [h792u [h808u [h824u [h840u [hg848 [hu360lo [hu360m [hu360hi hg904]]]]]]]]]]]]]]]]]]]]]]
  iMaterialize hb94u as ⟨%b94, %hb94, hb94⟩
  iMaterialize hs100u as ⟨%s100tail, %hs100t, hs100t⟩
  iMaterialize hu250u as ⟨%u250, %hu250, hu250⟩
  iMaterialize hu360lo as ⟨%u360lo, %hu360lo, h856⟩
  iMaterialize hu360m as ⟨%u360m, %hu360m, hu360m⟩
  iMaterialize hu360hi as ⟨%u360hi, %hu360hi, h888⟩
  set mid384 := mid376 ++ leBytes64 (BitVec.ofNat 64 dec.ptsNeeded)
  have hmid384 : mid384.length = 384 := by simp [mid384, hmid]
  have hm_mid384 : (ptsTo (c.a0 + 1904#64) .full mid376 ∗
      ptsTo (c.a0 + 2280#64) .full (leBytes64 (BitVec.ofNat 64 dec.ptsNeeded))) =
      ptsTo (c.a0 + 1904#64) .full mid384 := by
    symm; rw [ptsTo_append (by simp [hmid]), hmid, BitVec.add_assoc, ← BitVec.ofNat_add]
  iCombine hmidP h2280 as hmid384P; rw [hm_mid384]
  set b240 := leBytes64 (BitVec.ofNat 64 uc.auth.rootKey.length) ++ b248
  have hb240_len : b240.length = 24 := by simp [b240, hb248_len]
  have hm_b240 : (ptsTo (c.a0 + 240#64) .full (leBytes64 (BitVec.ofNat 64 uc.auth.rootKey.length)) ∗
      ptsTo (c.a0 + 248#64) .full b248) = ptsTo (c.a0 + 240#64) .full b240 := by
    symm; rw [ptsTo_append (by simp [hb248_len]), leBytes64_length, BitVec.add_assoc, ← BitVec.ofNat_add]
  iCombine h240 h248 as hb240P; rw [hm_b240]
  v2_step_jmp spqrStatesFromPb_ir_114
  have hr15 : word64OfBytesLE (readSlice b240 15 8) 0 = uc.epoch := by
    have h : readSlice b240 15 8 = leBytes64 uc.epoch := by
      unfold readSlice; dsimp only [b240]
      rw [List.drop_append, List.drop_of_length_le (by rw [leBytes64_length]; decide), leBytes64_length, List.nil_append]
      exact hb248_r7
    rw [h, AtomSep.Pure.word64OfBytesLE_leBytes64]
  have hr0 : word64OfBytesLE (readSlice b240 0 8) 0 = BitVec.ofNat 64 uc.auth.rootKey.length := by
    rw [readSlice_append_left (by simp), show readSlice (leBytes64 (BitVec.ofNat 64 uc.auth.rootKey.length)) 0 8 =
      leBytes64 (BitVec.ofNat 64 uc.auth.rootKey.length) by unfold readSlice; simp, AtomSep.Pure.word64OfBytesLE_leBytes64]
  have hr8 : readSlice b240 8 8 = (leBytes64 (BitVec.ofNat 64 uc.ct1.length)).drop 1 ++ (leBytes64 uc.epoch).take 1 := by
    unfold readSlice; dsimp only [b240]
    rw [List.drop_append, List.drop_of_length_le (by rw [leBytes64_length]), leBytes64_length, List.nil_append, Nat.sub_self, List.drop_zero]
    exact hb248_t8
  rw [hr15, hr0, hr8]
  v2_step_jmp spqrStatesFromPb_ir_115
  rw [← hm_b240]; iDestruct hb240P as [h240 h248]
  v2_reclaim [hg0 h64 h72 h80 hg88 h96 h104 hg112 h120 h128 hg136a] => hg0_140
  v2_reclaim [h144 hg152a] => hg144_16
  v2_reclaim [h168 hg176a] => hg168_12
  v2_reclaim [h216 h224 hg228a] => hg216_16
  v2_reclaim [h240] => hg240
  have hm_s100 : (ptsTo (c.a0 + 248#64) .full b248 ∗ ptsTo (c.a0 + 264#64) .full s100tail) =
      ptsTo (c.a0 + 248#64) .full (b248 ++ s100tail) := by
    symm; rw [ptsTo_append (by simp [hb248_len, hs100t]), hb248_len, BitVec.add_assoc, ← BitVec.ofNat_add]
  iCombine h248 hs100t as hs100; rw [hm_s100]
  have hm400 : (ptsTo (c.a0 + 1896#64) .full (leBytes64 (BitVec.ofNat 64 cap0)) ∗
      ptsTo (c.a0 + 1904#64) .full mid384 ∗ ptsTo (c.a0 + 2288#64) .full (leBytes64 wDone)) =
      ptsTo (c.a0 + 1896#64) .full (leBytes64 (BitVec.ofNat 64 cap0) ++ mid384 ++ leBytes64 wDone) := by
    rw [merge_pts_off (base := c.a0) (o1 := 1904) (o2 := 2288) (n1 := 384) (n2 := 8) _ _ hmid384 (leBytes64_length _),
      merge_pts_off (base := c.a0) (o1 := 1896) (o2 := 1904) (n1 := 8) (n2 := 392) _ _ (leBytes64_length _) (by simp [hmid384])]
    dsimp only [mid384]; simp only [List.append_assoc]
  iCombine h1896 hmid384P h2288 as hdec400
  rw [sepConj_assoc, hm400]
  iCombine hdec400 hg2296 as hdec416
  iMod (v2_split_400_to_s770 c.a0
      (leBytes64 (BitVec.ofNat 64 cap0) ++ mid384 ++ leBytes64 wDone)
      (by simp [hmid384])) with [hdec416] as [hs770 hg1936]
  iCombine hu250 h616u h632u h648u h664u h680u h696u h712u h728u h744u h760u h776u h792u h808u h824u h840u as hs250_all
  iDestruct (v2_stage_merge_s250_L c.a0 u250 mid384 24 hu250 (by omega)) with [hs250_all] as hs250
  set x8hi := word64OfBytesLE ((leBytes64 (BitVec.ofNat 64 uc.ct1.length)).drop 1 ++ (leBytes64 uc.epoch).take 1) 0
  set b856 := writeSlice (writeSlice u360lo 0 (leBytes128 (word128OfBytesLE (readSlice mid384 1 16) 0)))
      15 (leBytes64 (word64OfBytesLE (readSlice mid384 16 8) 0))
  set b888 := writeSlice (writeSlice u360hi 7 (leBytes64 uc.epoch)) 0 (leBytes64 x8hi)
  have hb856_len : b856.length = 24 := by
    have h1 := writeSlice_length_eq (xs := u360lo) (ys := leBytes128 (word128OfBytesLE (readSlice mid384 1 16) 0)) (off := 0) (by rw [hu360lo, leBytes128_length]; decide)
    exact (writeSlice_length_eq (by rw [h1, hu360lo, leBytes64_length]; decide)).trans (h1.trans hu360lo)
  have hb888_len : b888.length = 16 := by
    have h1 := writeSlice_length_eq (xs := u360hi) (ys := leBytes64 uc.epoch) (off := 7) (by rw [hu360hi, leBytes64_length]; decide)
    exact (writeSlice_length_eq (by rw [h1, hu360hi, leBytes64_length]; decide)).trans (h1.trans hu360hi)
  iDestruct (v2_stage_merge_s360 c.a0 b856 u360m b888 hb856_len hu360m hb888_len) with [h856 hu360m h888] as hs360
  set bbc := leBytes32 (BitVec.zeroExtend 32 ((readSlice mid384 0 1).headD 0#8))
  set s250 := u250 ++ readSlice mid384 24 232
  set s360 := b856 ++ u360m ++ b888
  set s770 := (leBytes64 (BitVec.ofNat 64 cap0) ++ mid384 ++ leBytes64 wDone).take 40
  have hrmid : ∀ o n, o + n ≤ 376 → readSlice mid384 o n = readSlice mid376 o n := fun o n h => by
    dsimp only [mid384]; exact readSlice_append_left (by omega)
  have hs100_len : (b248 ++ s100tail).length = 328 := by simp [hb248_len, hs100t]
  have hs250_len : s250.length = 264 := by simp [s250, hu250, readSlice_length (show 24 + 232 ≤ mid384.length by omega)]
  have hs360_len : s360.length = 48 := by simp [s360, hb856_len, hu360m, hb888_len]
  have hs770_len : s770.length = 40 := by simp [s770, List.length_take, hmid384]
  have hs360_lo : s360.take 23 = readSlice mid376 1 23 := by
    dsimp only [s360]; rw [List.append_assoc, List.take_append_of_le_length (by omega)]; dsimp only [b856]
    rw [hrmid 1 16 (by decide), hrmid 16 8 (by decide),
      leBytes128_word128_readSlice16 mid376 1 (by omega), leBytes64_word64_readSlice8 mid376 16 (by omega)]
    exact (ws_s360_lo_take23 u360lo mid376 1 hu360lo (by omega)).2
  have hs360_hi : readSlice s360 0x20 15 = (leBytes64 (BitVec.ofNat 64 uc.ct1.length)).drop 1 ++ leBytes64 uc.epoch := by
    rw [show readSlice s360 0x20 15 = (s360.drop 32).take 15 from rfl]; dsimp only [s360]
    rw [List.drop_append, show (b856 ++ u360m).length = 32 by simp [hb856_len, hu360m],
      List.drop_of_length_le (by simp [hb856_len, hu360m]), List.nil_append, Nat.sub_self, List.drop_zero]
    exact ws_s360_hi_arm9 u360hi (BitVec.ofNat 64 uc.ct1.length) uc.epoch hu360hi
  have hs250_hi : s250.drop 0x20 = readSlice mid376 24 232 := by
    dsimp only [s250]; rw [List.drop_append, hu250, List.drop_of_length_le (by omega), List.nil_append, Nat.sub_self, List.drop_zero,
      hrmid 24 232 (by decide)]
  have hv4_eq : leBytes128 (word128OfBytesLE (readSlice mid384 368 16) 0) =
      readSlice mid376 368 8 ++ leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) := by
    rw [leBytes128_word128_readSlice16 mid384 368 (by omega)]; unfold readSlice; dsimp only [mid384]
    rw [List.drop_append_of_le_length (by omega), List.take_append, show (mid376.drop 368).length = 8 by simp [hmid],
      List.take_of_length_le (show (mid376.drop 368).length ≤ 16 by simp [hmid]),
      List.take_of_length_le (show (mid376.drop 368).length ≤ 8 by simp [hmid]),
      show 16 - 8 = 8 by decide, List.take_of_length_le (by simp)]
  have hbbc0 : bbc.getD 0 0#8 = mid376.getD 0 0#8 := by
    dsimp only [bbc]; rw [hrmid 0 1 (by decide), list_headD_eq_getD0]
    have h : (leBytes32 (BitVec.zeroExtend 32 ((readSlice mid376 0 1).getD 0 0#8))).getD 0 0#8 = (readSlice mid376 0 1).getD 0 0#8 := by
      unfold leBytes32; simp only [List.getD_cons_zero]
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi, show i < 32 by omega]
    rw [h]; cases mid376 with | nil => simp at hmid | cons _ _ => rfl
  have hx21_t8 : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
      (BitVec.zeroExtend 32 ((leBytes64 (BitVec.ofNat 64 uc.ct1.length)).headD 0#8))))).truncate 8 =
      (BitVec.ofNat 64 uc.ct1.length).truncate 8 := by
    have hb : (leBytes64 (BitVec.ofNat 64 uc.ct1.length)).headD 0#8 = (BitVec.ofNat 64 uc.ct1.length).truncate 8 := by
      unfold leBytes64; simp only [List.headD_cons]
      apply BitVec.eq_of_getLsbD_eq; intro i hi
      simp only [BitVec.truncate, BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and, Nat.zero_add]
    rw [hb]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, hi]
  have hl8 (o : Nat) (ho : o + 8 ≤ 376) : leBytes64 (word64OfBytesLE (readSlice mid384 o 8) 0) = readSlice mid376 o 8 := by
    rw [hrmid o 8 ho]; exact leBytes64_word64_readSlice8 mid376 o (by omega)
  iApply (wp_ok_429 c.deps c.allocaBase c.pbPtr c.sretPtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    b94 wDone bbc
    (word64OfBytesLE (readSlice mid384 304 8) 0) (word64OfBytesLE (readSlice mid384 352 8) 0)
    (word64OfBytesLE (readSlice mid384 272 8) 0) (b248 ++ s100tail) s250 s360 s770
    (word64OfBytesLE (readSlice mid384 288 8) 0)
    (up.liveHeaps ∗ PolyDecCoreHeap m.Block dec cap0 mid376)
    c.pb c.physAvail c.slotsAvail pa sa c.hab c.hsret hb94 (leBytes32_length _) hs100_len hs250_len hs360_len hs770_len hpa hsa ?_)
  · dsimp only [V2OkStageGaps, V2OkStageOwn]; v2_frame!
  · rw [hres]
    have htail := pack_tail_218 c.sretPtr b94 (b248 ++ s100tail) s250 s770 hs100_len (by omega) hs770_len
    have hmid0 : [bbc.getD 0 0#8] = readSlice mid376 0 1 := by
      rw [hbbc0]; cases mid376 with | nil => simp at hmid | cons _ _ => rfl
    have hm090 := merge_sret_090_190 c.sretPtr bbc s250 s360 hs250_len hs360_len
    rw [show sretBytes090_190 bbc s250 s360 = readSlice mid376 0 256 by
      unfold sretBytes090_190
      rw [hmid0, hs360_lo, hs250_hi, readSlice_adj_append mid376 0 1 23 (by omega),
        readSlice_adj_append mid376 0 24 232 (by omega)]] at hm090
    have hm60 : ptsTo (c.sretPtr + 0x60#64) .full
        ([(BitVec.ofNat 64 uc.es.length).truncate 8] ++ (leBytes64 (BitVec.ofNat 64 uc.es.length >>> 8)).take 7) =
        ptsToU64 (c.sretPtr + 0x60#64) .full (BitVec.ofNat 64 uc.es.length) := by rw [lsr8_reconstruct_u64]; rfl
    have hm78 : ptsTo (c.sretPtr + 0x78#64) .full
        ([(BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64
          (BitVec.zeroExtend 32 ((leBytes64 (BitVec.ofNat 64 uc.ct1.length)).headD 0#8))))).truncate 8] ++
          readSlice s360 0x20 15) =
        (ptsToU64 (c.sretPtr + 0x78#64) .full (BitVec.ofNat 64 uc.ct1.length) ∗
          ptsToU64 (c.sretPtr + 0x80#64) .full uc.epoch) := by
      rw [hx21_t8, hs360_hi, ← List.append_assoc, byte0_append_drop1_u64, ptsTo_leBytes64_pair, BitVec.add_assoc]; rfl
    have hm200 : ptsTo (c.sretPtr + 0x200#64) .full (leBytes128 (word128OfBytesLE (readSlice mid384 368 16) 0)) =
        (ptsTo (c.sretPtr + 0x200#64) .full (readSlice mid376 368 8) ∗
          ptsToU64 (c.sretPtr + 0x208#64) .full (BitVec.ofNat 64 dec.ptsNeeded)) := by
      dsimp only [ptsToU64]
      rw [hv4_eq, ptsTo_append (by rw [readSlice_length (show 368 + 8 ≤ mid376.length by omega), leBytes64_length]; decide),
        readSlice_length (show 368 + 8 ≤ mid376.length by omega), BitVec.add_assoc]; rfl
    have hm_mid : (ptsTo (c.sretPtr + 0x90#64) .full (readSlice mid376 0 256) ∗
        ptsToU64 (c.sretPtr + 0x190#64) .full (word64OfBytesLE (readSlice mid384 256 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x198#64) .full (word64OfBytesLE (readSlice mid384 264 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x1a0#64) .full (word64OfBytesLE (readSlice mid384 272 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x1a8#64) .full (word64OfBytesLE (readSlice mid384 280 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x1b0#64) .full (word64OfBytesLE (readSlice mid384 288 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x1b8#64) .full (word64OfBytesLE (readSlice mid384 296 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x1c0#64) .full (word64OfBytesLE (readSlice mid384 304 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x1c8#64) .full (word64OfBytesLE (readSlice mid384 312 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x1d0#64) .full (word64OfBytesLE (readSlice mid384 320 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x1d8#64) .full (word64OfBytesLE (readSlice mid384 328 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x1e0#64) .full (word64OfBytesLE (readSlice mid384 336 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x1e8#64) .full (word64OfBytesLE (readSlice mid384 344 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x1f0#64) .full (word64OfBytesLE (readSlice mid384 352 8) 0) ∗
        ptsToU64 (c.sretPtr + 0x1f8#64) .full (word64OfBytesLE (readSlice mid384 360 8) 0) ∗
        ptsTo (c.sretPtr + 0x200#64) .full (readSlice mid376 368 8)) = ptsTo ((c.sretPtr + 0x88#64) + 8#64) .full mid376 := by
      dsimp only [ptsToU64]
      rw [hl8 256 (by decide), hl8 264 (by decide), hl8 272 (by decide), hl8 280 (by decide),
        hl8 288 (by decide), hl8 296 (by decide), hl8 304 (by decide), hl8 312 (by decide),
        hl8 320 (by decide), hl8 328 (by decide), hl8 336 (by decide), hl8 344 (by decide),
        hl8 352 (by decide), hl8 360 (by decide)]
      have mstep (o1 o2 a1 n1 n2 : Nat) (ho : o1 + n1 = o2 := by decide) (hb : a1 + n1 + n2 ≤ 376 := by decide) :
          (ptsTo (c.sretPtr + BitVec.ofNat 64 o1) .full (readSlice mid376 a1 n1) ∗
            ptsTo (c.sretPtr + BitVec.ofNat 64 o2) .full (readSlice mid376 (a1 + n1) n2)) =
            ptsTo (c.sretPtr + BitVec.ofNat 64 o1) .full (readSlice mid376 a1 (n1 + n2)) := by
        rw [merge_pts_off _ _ (readSlice_length (by omega)) (readSlice_length (by omega)) ho (by omega),
          readSlice_adj_append mid376 a1 n1 n2 (by omega)]
      rw [mstep 0x1f8 0x200 360 8 8, mstep 0x1f0 0x1f8 352 8 16, mstep 0x1e8 0x1f0 344 8 24,
        mstep 0x1e0 0x1e8 336 8 32, mstep 0x1d8 0x1e0 328 8 40, mstep 0x1d0 0x1d8 320 8 48,
        mstep 0x1c8 0x1d0 312 8 56, mstep 0x1c0 0x1c8 304 8 64, mstep 0x1b8 0x1c0 296 8 72,
        mstep 0x1b0 0x1b8 288 8 80, mstep 0x1a8 0x1b0 280 8 88, mstep 0x1a0 0x1a8 272 8 96,
        mstep 0x198 0x1a0 264 8 104, mstep 0x190 0x198 256 8 112, mstep 0x90 0x190 0 256 120,
        show readSlice mid376 0 376 = mid376 by unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq hmid)],
        BitVec.add_assoc]; rfl
    have hp_rk := pack_byteVec_hdr m (c.sretPtr + 8#64) uc.auth.rootKey up.capRk up.bufRk (add_ofNat_bound c.hsret (by decide)) up.rk_le up.rk63 up.rk_ne up.rk_bnd
    have hp_mk := pack_byteVec_hdr m (c.sretPtr + 0x20#64) uc.auth.macKey up.capMk up.bufMk (add_ofNat_bound c.hsret (by decide)) up.mk_le up.mk63 up.mk_ne up.mk_bnd
    have hp_hdr := pack_byteVec_hdr m (c.sretPtr + 0x38#64) uc.hdr up.capHdr up.bufHdr (add_ofNat_bound c.hsret (by decide)) up.hdr_le up.hdr63 up.hdr_ne up.hdr_bnd
    have hp_es := pack_byteVec_hdr m (c.sretPtr + 0x50#64) uc.es up.capEs up.bufEs (add_ofNat_bound c.hsret (by decide)) up.es_le up.es63 up.es_ne up.es_bnd
    have hp_ct1 := pack_byteVec_hdr m (c.sretPtr + 0x68#64) uc.ct1 up.capCt1 up.bufCt1 (add_ofNat_bound c.hsret (by decide)) up.ct_le up.ct63 up.ct_ne up.ct_bnd
    have hp_dec := pack_polyDecoder_u64Done m.Block (c.sretPtr + 0x88#64) dec cap0 mid376 (BitVec.ofNat 64 cap0) (BitVec.ofNat 64 dec.ptsNeeded) wDone
      (add_ofNat_bound c.hsret (by decide)) hmid rfl rfl hwDone
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hm090 hm60 hm78 hm200 hm_mid hp_rk hp_mk hp_hdr hp_es hp_ct1 hp_dec
    dsimp only [V2SretWritten, StatesResultOwn, StatesOwn, UnchunkedCt1SentOwn, AuthenticatorOwn,
      Ct1SentUcParts.liveHeaps, spqrAuthApi, mkOk429Regs, Option.getD]
    rw [leBytes128_simdIns64_hi, ptsTo_leBytes64_pair]
    simp only [show BitVec.zeroExtend 64 11#32 = 11#64 from rfl, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    sep_rw [htail, hm60, hm78, hm200, hm090, hm_mid, hp_rk, hp_mk, hp_hdr, hp_es, hp_ct1, hp_dec]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    apply sepExists_mono; intro tail
    refine Entails.trans (show _ ⊢ ⌜tail.length = 392⌝ ∗
      (ptsToU64 c.sretPtr .full 11#64 ∗
        ((SpqrByteVecOwn m.Block (c.sretPtr + 8#64) .full uc.auth.rootKey ∗
          SpqrByteVecOwn m.Block (c.sretPtr + 0x20#64) .full uc.auth.macKey) ∗
          SpqrByteVecOwn m.Block (c.sretPtr + 0x38#64) .full uc.hdr ∗
          SpqrByteVecOwn m.Block (c.sretPtr + 0x50#64) .full uc.es ∗
          SpqrByteVecOwn m.Block (c.sretPtr + 0x68#64) .full uc.ct1 ∗
          ptsToU64 (c.sretPtr + 0x80#64) .full uc.epoch) ∗
        PolyDecoderOwn m.Block (c.sretPtr + 0x88#64) .full dec ∗
        ptsTo (c.sretPtr + 0x218#64) .full tail) by sep_perm) ?_
    apply pure_sepConj_elim_left; intro htl
    refine pure_sepConj_intro_left ⟨c.hsret, htl⟩ (sepConj_mono_right _ (sepConj_mono_left _ ?_))
    exact pure_sepConj_intro_left (add_ofNat_bound c.hsret (by decide))
      (sepConj_mono_left _ (pure_sepConj_intro_left (add_ofNat_bound c.hsret (by decide)) Entails.rfl))

private theorem arm9_b113_call (v : V1State.Chunked.Ct1Acknowledged)
    (u : V1State.Unchunked.Ct1Sent) (uc : Ct1Sent (spqrAuthApi F))
    (up : Ct1SentUcParts m uc) (rek : PolynomialDecoder) (capDec : Nat)
    (src32 b248 : List (BitVec 8)) (pa1 sa1 : Nat)
    (hpb : c.pb.innerState = some (.ct1Acknowledged v))
    (huc_pb : v.uc = some u) (hrek_pb : v.receivingEk = some rek)
    (hpts576 : rek.ptsNeeded = 0x240#32)
    (hct1_ok : Ct1Sent.from_pb (spqrAuthApi F) u = .ok uc) (h32 : src32.length = 32)
    (hb248_len : b248.length = 16) (hb248_r7 : readSlice b248 7 8 = leBytes64 uc.epoch)
    (hb248_t8 : b248.take 8 = (leBytes64 (BitVec.ofNat 64 uc.ct1.length)).drop 1 ++ (leBytes64 uc.epoch).take 1)
    (hpa_dec : c.deps.decPhysNeed (pbToProtoPolyDecoder rek) ≤ pa1)
    (hsa_dec : c.deps.decSlotsNeed (pbToProtoPolyDecoder rek) ≤ sa1)
    (hpa_rem : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa1 - c.deps.decPhysNeed (pbToProtoPolyDecoder rek))
    (hsa_rem : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa1 - c.deps.decSlotsNeed (pbToProtoPolyDecoder rek)) :
    (ctx ∗ ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 0x88 ∗
      ptsTo (c.pbPtr + 0x88#64) .full (leBytes64 (BitVec.ofNat 64 capDec) ++ src32) ∗
      ptsToUninit (c.pbPtr + 0xb0#64) 48 ∗ OptDecHeap m.Block (some rek) (BitVec.ofNat 64 capDec) src32 ∗
      up.liveHeaps ∗ m.Heap pa1 sa1 ∗ ptsToUninit c.a0 104 ∗
      W0 c.a0 104 (BitVec.ofNat 64 up.capMk) ∗ U0 c.a0 112 136 ∗
      P0 c.a0 248 b248 ∗ U0 c.a0 264 2048 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 113 [.i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((leBytes64 (BitVec.ofNat 64 uc.ct1.length)).headD 0#8))),
        .i64 c.pbPtr, .i64 (BitVec.ofNat 64 up.capRk), .i64 up.bufHdr,
        .i64 (word64OfBytesLE (readSlice src32 0 8) 0),
        .i64 (BitVec.ofNat 64 uc.auth.macKey.length), .i64 (BitVec.ofNat 64 uc.es.length),
        .i64 up.bufEs, .i64 (BitVec.ofNat 64 up.capEs), .i64 (BitVec.ofNat 64 uc.hdr.length),
        .i64 up.bufMk, .i64 (BitVec.ofNat 64 up.capHdr), .i64 (BitVec.ofNat 64 uc.auth.rootKey.length),
        .i64 (BitVec.ofNat 64 capDec), .i64 (word64OfBytesLE (readSlice src32 24 8) 0),
        .i64 (BitVec.ofNat 64 up.capCt1), .i64 up.bufRk, .i64 up.bufCt1, .i64 c.sretPtr] := by
  v2_unfold
  iStart as [#hctx hsretU hpbLo hpbDec hpbHi hdecH hucH hheap ha0_0 h104 ha0_112 h248 ha0_264 ha1]
  v2_split_u ha0_0, c.a0, [64, 8, 8, 8, 8, 8] => [hg0 [h64 [h72 [h80 [hg88 h96]]]]]
  v2_split_uo ha0_112, c.a0, 112, [8, 8, 8, 8, 8, 16, 8, 40, 8, 4, 12, 8] =>
    [hg112 [h120 [h128 [hg136 [h144 [hg152 [h168 [hg176 [h216 [h224 [hg228 h240]]]]]]]]]]]
  v2_split_uo ha0_264, c.a0, 264, [640, 8, 24, 8, 952, 400, 16] =>
    [hg264 [h904 [h912u [h936 [hg944 [h1896u hg2296]]]]]]
  iMaterialize h912u as ⟨%d24, %hd24, h912⟩
  set pb40 := leBytes64 (BitVec.ofNat 64 capDec) ++ src32
  have hpb40 : pb40.length = 40 := by simp [pb40, h32]
  v2_auto_ops spqrStatesFromPb_ir_113
  v2_reclaim [hpbLo hpbDec hpbHi] => hpbAll
  have hr_pb40_9 : readSlice pb40 9 16 = readSlice (src32.take 24) 1 16 := by
    unfold readSlice; dsimp only [pb40]
    rw [List.drop_append, List.drop_of_length_le (by rw [leBytes64_length]; decide), leBytes64_length, List.nil_append, List.drop_take, List.take_take]; rfl
  have hr_pb40_24 : readSlice pb40 24 8 = readSlice (src32.take 24) 16 8 := by
    unfold readSlice; dsimp only [pb40]
    rw [List.drop_append, List.drop_of_length_le (by rw [leBytes64_length]; decide), leBytes64_length, List.nil_append, List.drop_take, List.take_take]; rfl
  have hw20_eq : BitVec.truncate 8 (word64OfBytesLE (readSlice src32 0 8) 0) =
      BitVec.truncate 8 (word64OfBytesLE (readSlice (src32.take 24) 0 1) 0) := by
    have hhd := congrArg (fun l => l.headD 0#8) (leBytes64_word64_readSlice8 src32 0 (by omega))
    have hlb : (leBytes64 (word64OfBytesLE (readSlice src32 0 8) 0)).headD 0#8 =
        (word64OfBytesLE (readSlice src32 0 8) 0).truncate 8 := by
      unfold leBytes64; simp only [List.headD_cons]
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, hi]
    rw [← hlb, hhd]
    cases src32 with
    | nil => simp at h32
    | cons b bs => rw [show readSlice ((b :: bs).take 24) 0 1 = [b] from rfl, trunc8_word64_1byte b]; rfl
  have h912_eq : writeSlice (writeSlice (writeSlice d24 0 [BitVec.truncate 8 (word64OfBytesLE (readSlice src32 0 8) 0)]) 1
      (leBytes128 (word128OfBytesLE (readSlice pb40 9 16) 0))) 16
      (leBytes64 (word64OfBytesLE (readSlice pb40 24 8) 0)) = src32.take 24 := by
    rw [hw20_eq, hr_pb40_9, hr_pb40_24, copy24_b1_q16_u8 d24 (src32.take 24) hd24 (by simp [List.length_take, h32]),
      List.take_take]; rfl
  have h936_eq : leBytes64 (word64OfBytesLE (readSlice src32 24 8) 0) = src32.drop 24 := by
    rw [leBytes64_word64_readSlice8 src32 24 (by omega)]
    unfold readSlice; rw [List.take_of_length_le (by simp [List.length_drop, h32])]
  rw [h912_eq, h936_eq]
  iCombine h912 h936 as h912_32
  rw [show (ptsTo (c.a0 + 912#64) .full (src32.take 24) ∗ ptsTo (c.a0 + 936#64) .full (src32.drop 24)) =
      ptsTo (c.a0 + 912#64) .full src32 by
    symm; conv_lhs => rw [← List.take_append_drop 24 src32]
    rw [ptsTo_append (by simp [List.length_take, List.length_drop, h32]),
      show (src32.take 24).length = 24 by simp [h32], BitVec.add_assoc, ← BitVec.ofNat_add]]
  have hre := repack_optPolyDec_some m.Block (c.a0 + 904#64) rek (BitVec.ofNat 64 capDec) src32
    (add_ofNat_bound c.hab0 (by decide)) h32
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at hre
  iDestruct (hre) with [h904 h912_32 hdecH] as hdec904
  obtain ⟨decRes, hdecRes⟩ := polyDecoderFromPb_isOk (pbToProtoPolyDecoder rek)
  iDestruct (polyDecFromPbV2_fnSpecAt c.deps (c.a0 + 1896#64) (c.a0 + 904#64)
    (pbToProtoPolyDecoder rek) decRes pa1 sa1) with [#hctx] as #hcallDec
  wp_call; iClear hcallDec
  dsimp only [polyDecFromPbV2Spec, CallSpec.fn2_void, CallSpec.a64, AbiVal.as64]
  v2_splitL [h1896u hdec904 hheap]
  · iSplitL []
    · iPureIntro
      exact ⟨rfl, rfl, hdecRes, add_ofNat_bound c.hab0 (by decide),
        add_ofNat_bound c.hab0 (by decide), hpa_dec, hsa_dec⟩
    · v2_frame!
  iIntros ⟨%pa2, %sa2, %hbud2, hdecOut, h904u, hheap⟩
  v2_reclaim [hg264 h904u hg944] => hg264_1632
  cases decRes with
  | error derr =>
    dsimp only [PolyDecoderFromPbOutOwn, ptsToU64, ptsToU8]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, Nat.reduceSub]
    iDestruct hdecOut as [%_hb [htag [htb hrem391]]]
    v2_auto_steps; v2_term spqrStatesFromPb_ir_113; wp_br_t
    v2_reclaim [hg0 h64 h72] => hg0_80
    v2_reclaim [h128 hg136] => hg128_16
    v2_reclaim [h224 hg228 h240 h248 hg264_1632 htag htb hrem391 hg2296] => hg224_2088
    iMod (up.reclaimHeaps) with [hucH] as hdropH
    have herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.from_pb,
        CryptoVerification.LibsignalSpqrV1.ENCAPSULATION_KEY_SIZE, huc_pb, hrek_pb, hpts576, hct1_ok,
        decoderFromPbStateDecode, spqrPolyApi, hdecRes, StatesResult.ofPanic,
        Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map]
    iApply (arm9_err_362 c uc up _ pa2 sa2 ⟨herr, Nat.le_trans hpa_rem hbud2.1, Nat.le_trans hsa_rem hbud2.2⟩)
    v2_frame!
  | ok dec =>
    iDestruct (unpack_polyDecFromPb_ok m (c.a0 + 1896#64) dec) with [hdecOut] as
      ⟨%cap0, %mid376, %wDone, %hpDec, h1896, hmidP, h2280, h2288, hcore⟩
    rcases hpDec with ⟨hcap0_63, hmid_len, hwDone⟩
    dsimp only [ptsToU64]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at *
    v2_auto_steps; v2_term spqrStatesFromPb_ir_113
    wp_br_false (addPState_eq_false_of_lt63 hcap0_63)
    have hres : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .ok (.ct1Acknowledged { uc := uc, receiving_ek := dec }) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.from_pb,
        CryptoVerification.LibsignalSpqrV1.ENCAPSULATION_KEY_SIZE, huc_pb, hrek_pb, hpts576, hct1_ok,
        decoderFromPbStateDecode, spqrPolyApi, hdecRes, StatesResult.ofPanic,
        Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map]
    iApply (arm9_ok_114 c uc up dec cap0 mid376 wDone b248 pa2 sa2 hres hmid_len hwDone hb248_len
      hb248_r7 hb248_t8 (Nat.le_trans hpa_rem hbud2.1) (Nat.le_trans hsa_rem hbud2.2))
    v2_frame!

private theorem arm9_b111_ct1 (v : V1State.Chunked.Ct1Acknowledged)
    (hpl : SpqrStatesFromPbPlacement pl) (hct1 : ctx ⊢ CodeAtomLoaded ct1SentFromPbAtom pl)
    (u : V1State.Unchunked.Ct1Sent) (capHdr : Nat) (mid120 : List (BitVec 8))
    (w22 : BitVec 64) (src32 : List (BitVec 8))
    (hpb : c.pb.innerState = some (.ct1Acknowledged v))
    (huc_pb : v.uc = some u) (hmax : V1StateAuthMaxOk c.pb)
    (hphys : statesFromPbPhysNeed c.deps c.pb ≤ c.physAvail)
    (hslots : statesFromPbSlotsNeed c.deps c.pb ≤ c.slotsAvail)
    (hmid120 : mid120.length = 120) (h32 : src32.length = 32)
    (hpts576 : match v.receivingEk with | none => True | some rek => rek.ptsNeeded = 0x240#32) :
    (ctx ∗ ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 8 ∗
      ptsTo (c.pbPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 capHdr)) ∗
      ptsTo (c.pbPtr + 16#64) .full mid120 ∗ Ct1SentPBHeap m.Block u capHdr mid120 ∗
      ptsTo (c.pbPtr + 0x88#64) .full (leBytes64 w22 ++ src32) ∗
      ptsToUninit (c.pbPtr + 0xb0#64) 48 ∗ OptDecHeap m.Block v.receivingEk w22 src32 ∗
      m.Heap c.physAvail c.slotsAvail ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 111 [.i64 c.pbPtr, .i64 (BitVec.ofNat 64 capHdr),
        .i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice mid120 0 1).headD 0#8))),
        .i64 w22, .i64 (word64OfBytesLE (readSlice src32 0 8) 0),
        .i64 (word64OfBytesLE (readSlice src32 24 8) 0), .i64 c.sretPtr,
        .i64 (word64OfBytesLE (readSlice src32 8 8) 0)] := by
  have hmax_u : OptAuthMaxOk u.auth := by simpa [V1StateAuthMaxOk, hpb, huc_pb] using hmax
  have hph_eq : statesFromPbPhysNeed c.deps c.pb = ct1SentFromPbPhysNeed c.deps u + optDecPhys c.deps v.receivingEk := by
    simp only [statesFromPbPhysNeed, hpb, huc_pb, optCallAuthPhys, ct1SentFromPbPhysNeed]; cases u.auth <;> rfl
  have hsl_eq : statesFromPbSlotsNeed c.deps c.pb = ct1SentFromPbSlotsNeed c.deps u + optDecSlots c.deps v.receivingEk := by
    simp only [statesFromPbSlotsNeed, hpb, huc_pb, optCallAuthSlots, ct1SentFromPbSlotsNeed]; cases u.auth <;> rfl
  v2_unfold
  iStart as [#hctx hsretU hpb0 huc0 hmid120P hucPBH hpbDec hpbHi hdecH hheap ha0 ha1]
  v2_split_u ha0, c.a0, [104, 8, 1288, 8, 24, 16, 16, 16, 16, 16, 16, 368, 128, 288] =>
    [ha0_0 [h104u [ha0_112 [h1400 [h1408u [h1432 [h1448 [h1464 [h1480 [h1496 [h1512 [ha0_1528 [h1896u ha0_2024]]]]]]]]]]]]]
  iMaterialize h1408u as ⟨%d24, %hd24, h1408⟩
  v2_auto_ops spqrStatesFromPb_ir_111
  v2_reclaim [hpb0 huc0 hmid120P] => hpbLo
  have hb0_eq : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice mid120 0 1).headD 0#8))) =
      BitVec.truncate 8 (word64OfBytesLE (readSlice (mid120.take 24) 0 1) 0) := by
    cases mid120 with
    | nil => simp at hmid120
    | cons b bs =>
      rw [show (readSlice (b :: bs) 0 1).headD 0#8 = b from rfl,
        show readSlice ((b :: bs).take 24) 0 1 = [b] from rfl, trunc8_word64_1byte b]
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, hi]
  have h1408_eq : writeSlice (writeSlice (writeSlice d24 0
      [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice mid120 0 1).headD 0#8)))]) 1
      (leBytes128 (word128OfBytesLE (readSlice mid120 1 16) 0))) 16
      (leBytes64 (word64OfBytesLE (readSlice mid120 16 8) 0)) = readSlice mid120 0 24 := by
    have hr1 : readSlice mid120 1 16 = readSlice (mid120.take 24) 1 16 := by unfold readSlice; rw [List.drop_take, List.take_take]; rfl
    have hr16 : readSlice mid120 16 8 = readSlice (mid120.take 24) 16 8 := by unfold readSlice; rw [List.drop_take, List.take_take]; rfl
    rw [hb0_eq, hr1, hr16, copy24_b1_q16_u8 d24 (mid120.take 24) hd24 (by simp [List.length_take, hmid120]), List.take_take]; rfl
  rw [h1408_eq, leBytes128_word128_readSlice16 mid120 24 (by omega), leBytes128_word128_readSlice16 mid120 40 (by omega),
    leBytes128_word128_readSlice16 mid120 56 (by omega), leBytes128_word128_readSlice16 mid120 72 (by omega),
    leBytes128_word128_readSlice16 mid120 88 (by omega), leBytes128_word128_readSlice16 mid120 104 (by omega)]
  have hm_mid120 : (ptsTo (c.a0 + 1408#64) .full (readSlice mid120 0 24) ∗
      ptsTo (c.a0 + 1432#64) .full (readSlice mid120 24 16) ∗
      ptsTo (c.a0 + 1448#64) .full (readSlice mid120 40 16) ∗
      ptsTo (c.a0 + 1464#64) .full (readSlice mid120 56 16) ∗
      ptsTo (c.a0 + 1480#64) .full (readSlice mid120 72 16) ∗
      ptsTo (c.a0 + 1496#64) .full (readSlice mid120 88 16) ∗
      ptsTo (c.a0 + 1512#64) .full (readSlice mid120 104 16)) ⊢ ptsTo (c.a0 + 1408#64) .full mid120 := by
    apply Entails.of_eq
    have mstep (o1 o2 a1 n1 n2 : Nat) (ho : o1 + n1 = o2 := by decide) (hb : a1 + n1 + n2 ≤ 120 := by decide) :
        (ptsTo (c.a0 + BitVec.ofNat 64 o1) .full (readSlice mid120 a1 n1) ∗
          ptsTo (c.a0 + BitVec.ofNat 64 o2) .full (readSlice mid120 (a1 + n1) n2)) =
          ptsTo (c.a0 + BitVec.ofNat 64 o1) .full (readSlice mid120 a1 (n1 + n2)) := by
      rw [merge_pts_off _ _ (readSlice_length (by omega)) (readSlice_length (by omega)) ho (by omega),
        readSlice_adj_append mid120 a1 n1 n2 (by omega)]
    rw [mstep 1496 1512 88 16 16, mstep 1480 1496 72 16 32, mstep 1464 1480 56 16 48,
      mstep 1448 1464 40 16 64, mstep 1432 1448 24 16 80, mstep 1408 1432 0 24 96,
      show readSlice mid120 0 120 = mid120 by unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq hmid120)]]
  iDestruct (hm_mid120) with [h1408 h1432 h1448 h1464 h1480 h1496 h1512] as h1408_all
  have hr := repack_unchunkedCt1SentPB m.Block (c.a0 + 1400#64) u capHdr mid120 (add_ofNat_bound c.hab0 (by decide))
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at hr
  iDestruct (hr) with [h1400 h1408_all hucPBH] as huc1400
  iDestruct (ct1SentFromPbV2_fnSpecAt c.deps hpl hct1 (c.a0 + 1896#64) (c.a0 + 1400#64) u c.physAvail c.slotsAvail (Or.inl hmax_u)) with [#hctx] as #hcallCt1
  wp_call; iClear hcallCt1
  dsimp only [ct1SentFromPbV2Spec, CallSpec.fn2_void, CallSpec.a64, AbiVal.as64]
  v2_splitL [h1896u huc1400 hheap]
  · iSplitL []
    · iPureIntro
      exact ⟨rfl, rfl, add_ofNat_bound c.hab0 (by decide), add_ofNat_bound c.hab0 (by decide), by omega, by omega⟩
    · v2_frame!
  iIntros ⟨%pa1, %sa1, %hbud1, hct1Out, h1400u, hheap⟩
  v2_reclaim [ha0_112 h1400u ha0_1528] => ha0_112_1784
  cases hct1_res : Ct1Sent.from_pb (spqrAuthApi F) u with
  | error e =>
    cases e with
    | panic _ => dsimp only [Ct1SentResultOwn]; iDestruct hct1Out as %hfalse; exact False.elim hfalse
    | err cerr =>
      dsimp only [Ct1SentResultOwn]
      iDestruct hct1Out as ⟨%tail96, %ht96, htag, herrOwn, htailP⟩
      have ht96L : tail96.length = 96 := ht96.2
      iDestruct (unpack_spqrErr_3u64_v2 (c.a0 + 1896#64 + 8#64) cerr) with [herrOwn] as
        ⟨%w0e, %w1e, %w2e, he0, he1, he2, hwit⟩
      dsimp only [ptsToU64]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at *
      v2_auto_steps; v2_term spqrStatesFromPb_ir_111; wp_br_t
      v2_step_jmp spqrStatesFromPb_ir_225
      have hpb40L : (leBytes64 w22 ++ src32).length = 40 := by simp [h32]
      v2_reclaim [hpbLo hpbDec hpbHi] => hpbAll
      v2_reclaim [ha0_0 h104u ha0_112_1784 htag he0 he1 he2 htailP ha0_2024] => ha0_all
      have herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err cerr) := by
        cases hrek : v.receivingEk with
        | none =>
          simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.from_pb,
            huc_pb, hrek, hct1_res, Bind.bind, Except.bind, Functor.map, Except.map]
        | some rek =>
          simp only [hrek] at hpts576
          simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.from_pb,
            CryptoVerification.LibsignalSpqrV1.ENCAPSULATION_KEY_SIZE, huc_pb, hrek, hpts576, hct1_res,
            Bind.bind, Except.bind, Functor.map, Except.map]
      iApply (arm9_err_226 c v w22 w1e w2e w0e src32 cerr pa1 sa1 ⟨herr, by omega, by omega⟩)
      v2_frame!
  | ok uc =>
    dsimp only [Ct1SentResultOwn]
    iDestruct (unpack_ct1SentUcOwn_v2 m (c.a0 + 1896#64) uc) with [hct1Out] as
      ⟨%up, h1896, h1904, h1912, h1920, h1928, h1936, h1944, h1952, h1960, h1968, h1976, h1984, h1992, h2000, h2008, h2016, hucH⟩
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at *
    v2_auto_steps; v2_term spqrStatesFromPb_ir_111
    wp_br_false (addPState_eq_false_of_lt63 up.rk63)
    v2_split_uo ha0_112_1784, c.a0, 112, [136, 16, 1632] => [ha0_112a [h248u ha0_264]]
    iMaterialize h248u as ⟨%u248, %hu248, h248⟩
    set ctEp16 := leBytes64 (BitVec.ofNat 64 uc.ct1.length) ++ leBytes64 uc.epoch
    have hctEp_len : ctEp16.length = 16 := by simp [ctEp16]
    iCombine h2008 h2016 as hctEp
    rw [show (ptsTo (c.a0 + 2008#64) .full (leBytes64 (BitVec.ofNat 64 uc.ct1.length)) ∗
        ptsTo (c.a0 + 2016#64) .full (leBytes64 uc.epoch)) = ptsTo (c.a0 + 2008#64) .full ctEp16 by
      symm; rw [ptsTo_append (by simp), leBytes64_length, BitVec.add_assoc, ← BitVec.ofNat_add]]
    v2_step_br spqrStatesFromPb_ir_112
    v2_reclaim [ha0_264 h1896 h1904 h1912 h1920 h1928 h1936 h1944 h1952 h1960 h1968 h1976 h1984
      h1992 h2000 hctEp ha0_2024] => ha0_264_all
    have hct_ep8 : leBytes64 (word64OfBytesLE (readSlice ctEp16 8 8) 0) = leBytes64 uc.epoch := by
      rw [word64_readSlice_append_right (by simp), leBytes64_length, Nat.sub_self,
        show readSlice (leBytes64 uc.epoch) 0 8 = leBytes64 uc.epoch by unfold readSlice; simp,
        AtomSep.Pure.word64OfBytesLE_leBytes64]
    have hct_b0 : (readSlice ctEp16 0 1).headD 0#8 = (leBytes64 (BitVec.ofNat 64 uc.ct1.length)).headD 0#8 := by
      rw [readSlice_append_left (by simp)]; unfold readSlice; rw [List.drop_zero]; unfold leBytes64; rfl
    have hb248_p := ws_b248_15 u248 (BitVec.ofNat 64 uc.ct1.length) uc.epoch hu248
    rw [hct_ep8]
    have hb248L : (writeSlice (writeSlice u248 0 (leBytes64 (word64OfBytesLE (readSlice ctEp16 1 8) 0))) 7 (leBytes64 uc.epoch)).length = 16 := hb248_p.1
    cases hrek : v.receivingEk with
    | none =>
      simp only [hrek, optDecPhys, optDecSlots, Nat.add_zero] at hph_eq hsl_eq
      dsimp only [OptDecHeap]; iDestruct hdecH as %hw0; subst hw0; wp_br_t
      have hpb40L : (leBytes64 vecNoneNicheWord ++ src32).length = 40 := by simp [h32]
      v2_reclaim [hpbLo hpbDec hpbHi] => hpbAll
      v2_reclaim [ha0_112a h248 ha0_264_all] => ha0_112_all
      iMod (up.reclaimHeaps) with [hucH] as hdropH
      have herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.from_pb,
          huc_pb, hrek, hct1_res, decoderFromPbStateDecode, Bind.bind, Except.bind, Functor.map, Except.map]
      iApply (arm9_err_312 c uc up _ pa1 sa1 ⟨herr, by omega, by omega⟩); v2_frame!
    | some rek =>
      simp only [hrek, optDecPhys, optDecSlots] at hpts576 hph_eq hsl_eq
      iDestruct (optDec_some_pure m.Block rek w22 src32) with [hdecH] as [%hpure hdecH]
      rcases hpure with ⟨capDec, hcap63, rfl, _⟩
      wp_br_false (addPState_eq_false_of_lt63 hcap63)
      rw [hct_b0]
      iApply (arm9_b113_call c v u uc up rek capDec src32 _ pa1 sa1 hpb huc_pb hrek hpts576 hct1_res h32
        hb248_p.1 hb248_p.2.1 hb248_p.2.2 (by omega) (by omega) (by omega) (by omega))
      v2_frame!

end Arm9Helpers

/-- Exported V2 Arm 9 (`Ct1Acknowledged`, `B21`): 42 blocks on `spqrStatesFromPbIR`. -/
theorem wp_arm9_ct1Acknowledged
    {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (allocaBase : Nat → BitVec 64) (pbPtr sretPtr : BitVec 64) (pb : V1State)
    (physAvail slotsAvail : Nat) (v : V1State.Chunked.Ct1Acknowledged)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hct1 : ctx ⊢ CodeAtomLoaded ct1SentFromPbAtom pl)
    (hab : AllocaBaseBoundsOk spqrStatesFromPbIR.allocas allocaBase)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hpb : pb.innerState = some (.ct1Acknowledged v))
    (hmax : V1StateAuthMaxOk pb)
    (hphys : statesFromPbPhysNeed deps pb ≤ physAvail)
    (hslots : statesFromPbSlotsNeed deps pb ≤ slotsAvail) :
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 8 ∗
      ChunkedCt1AcknowledgedPBOwn m.Block (pbPtr + 8#64) .full v ∗
      ptsToUninit (pbPtr + 0xb0#64) 48 ∗ m.Heap physAvail slotsAvail ∗
      ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 21 [.i64 pbPtr, .i64 sretPtr] := by
  let c : StatesV2Ctx := ⟨deps, allocaBase, pbPtr, sretPtr, pb, physAvail, slotsAvail, hab, hsret⟩
  iStart as [#hctx hsretU hpb0 hchunk hpbHi hheap ha0 ha1]
  dsimp only [ChunkedCt1AcknowledgedPBOwn]
  iDestruct hchunk as [%hch_bnd [hucPB hdecPB]]
  have hdecU := unpack_optPolyDecPB m.Block (pbPtr + 8#64 + 0x80#64) v.receivingEk
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at hdecU ⊢
  iDestruct (hdecU) with [hdecPB] as ⟨%w22, %src32, %hdec_p, hdec0, hdec32, hdecH⟩
  have h32 : src32.length = 32 := hdec_p.2
  set pb40 := leBytes64 w22 ++ src32
  have hpb40_len : pb40.length = 40 := by simp [pb40, h32]
  iCombine hdec0 hdec32 as hpbDec
  rw [show (ptsTo (pbPtr + 136#64) .full (leBytes64 w22) ∗ ptsTo (pbPtr + 144#64) .full src32) =
      ptsTo (pbPtr + 136#64) .full pb40 by
    symm; rw [ptsTo_append (by simp [h32]), leBytes64_length, BitVec.add_assoc, ← BitVec.ofNat_add]]
  have huc_u : OptUnchunkedCt1SentPBOwn m.Block (pbPtr + 8#64) .full v.uc ⊢
      ∃ₛ ucW0 : BitVec 64, ∃ₛ mid120 : List (BitVec 8),
        ⌜mid120.length = 120 ∧ match v.uc with
          | none => ucW0 = vecNoneNicheWord
          | some u => ∃ capHdr : Nat, capHdr < 2 ^ 63 ∧ ucW0 = BitVec.ofNat 64 capHdr⌝ ∗
        ptsTo (pbPtr + 8#64) .full (leBytes64 ucW0) ∗ ptsTo (pbPtr + 16#64) .full mid120 ∗
        (match v.uc with
          | none => emp
          | some u => ∃ₛ capHdr : Nat, ⌜capHdr < 2 ^ 63 ∧ ucW0 = BitVec.ofNat 64 capHdr⌝ ∗ Ct1SentPBHeap m.Block u capHdr mid120) := by
    cases huc_c : v.uc with
    | none =>
      dsimp only [OptUnchunkedCt1SentPBOwn, ptsToU64]
      iStart as ⟨%tail, %ht, h0, htP⟩
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at *
      iExists vecNoneNicheWord; iExists tail; iSplitL []; · iPureIntro; exact ⟨ht.2, rfl⟩
      iFrame!
    | some u =>
      dsimp only [OptUnchunkedCt1SentPBOwn]
      have hu := unpack_unchunkedCt1SentPB m.Block (pbPtr + 8#64) u
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at hu
      iStart as h; iDestruct (hu) with [h] as ⟨%capHdr, %mid120, %hp, h0, hm, hh⟩
      iExists (BitVec.ofNat 64 capHdr); iExists mid120
      iSplitL []; · iPureIntro; exact ⟨hp.2.2, capHdr, hp.2.1, rfl⟩
      iFrame!; iExists capHdr; iSplitL []
      · iPureIntro; exact ⟨hp.2.1, rfl⟩
      · iExact hh
  iDestruct (huc_u) with [hucPB] as ⟨%ucW0, %mid120, %huc_p, huc0, hmid120P, hucH⟩
  obtain ⟨hmid120_len, huc_r⟩ := huc_p
  v2_step_br spqrStatesFromPb_ir_21
  have hr_w22 : word64OfBytesLE (readSlice pb40 0 8) 0 = w22 := word64_readSlice_0_leBytes64 w22 src32
  have hr_off (k n : Nat) (hk : k + n ≤ 32) : readSlice pb40 (8 + k) n = readSlice src32 k n := by
    dsimp only [pb40]; rw [readSlice_append_right (by simp), leBytes64_length, Nat.add_sub_cancel_left]
  rw [hr_w22, hr_off 0 8 (by decide), hr_off 8 8 (by decide), hr_off 24 8 (by decide)]
  have hb110 : (match v.receivingEk with | none => True | some rek => rek.ptsNeeded = 0x240#32) →
      (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 8 ∗
        ptsTo (pbPtr + 8#64) .full (leBytes64 ucW0) ∗ ptsTo (pbPtr + 16#64) .full mid120 ∗
        (match v.uc with
          | none => emp
          | some u => ∃ₛ capHdr : Nat, ⌜capHdr < 2 ^ 63 ∧ ucW0 = BitVec.ofNat 64 capHdr⌝ ∗ Ct1SentPBHeap m.Block u capHdr mid120) ∗
        ptsTo (pbPtr + 136#64) .full pb40 ∗ ptsToUninit (pbPtr + 0xb0#64) 48 ∗
        OptDecHeap m.Block v.receivingEk w22 src32 ∗ m.Heap physAvail slotsAvail ∗
        ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      c.wp 110 [.i64 ucW0, .i64 pbPtr,
        .i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice mid120 0 1).headD 0#8))),
        .i64 w22, .i64 sretPtr,
        .i64 (word64OfBytesLE (readSlice src32 8 8) 0),
        .i64 (word64OfBytesLE (readSlice src32 0 8) 0),
        .i64 (word64OfBytesLE (readSlice src32 24 8) 0)] := by
    intro hpts576
    iStart as [#hctx hsretU hpb0 huc0 hmid120P hucH hpbDec hpbHi hdecH hheap ha0 ha1]
    cases huc_c : v.uc with
    | none =>
      simp only [huc_c] at huc_r ⊢; subst huc_r
      v2_step_br spqrStatesFromPb_ir_110; wp_br_t
      v2_step_jmp spqrStatesFromPb_ir_182
      v2_reclaim [hpb0 huc0 hmid120P hpbDec hpbHi] => hpbAll
      have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
        cases hrek : v.receivingEk with
        | none =>
          simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.from_pb,
            huc_c, hrek, Bind.bind, Except.bind, Functor.map, Except.map]
        | some rek =>
          simp only [hrek] at hpts576
          simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.from_pb,
            CryptoVerification.LibsignalSpqrV1.ENCAPSULATION_KEY_SIZE, huc_c, hrek, hpts576,
            Bind.bind, Except.bind, Functor.map, Except.map]
      iApply (arm9_err_226 c v w22 _ _ 0#64 src32 .stateDecode physAvail slotsAvail
        ⟨herr, Nat.sub_le _ _, Nat.sub_le _ _⟩)
      v2_frame!; iApply (spqrErrWitness_stateDecode _ _); iFrame!
    | some u =>
      simp only [huc_c] at huc_r ⊢
      rcases huc_r with ⟨capHdr, hcapHdr63, rfl⟩
      iDestruct hucH as ⟨%capHdr', %heqC, hucPBH⟩
      have hceq : capHdr = capHdr' := by
        have h1 := congrArg BitVec.toNat heqC.2; simp only [BitVec.toNat_ofNat] at h1; omega
      subst hceq
      v2_step_br spqrStatesFromPb_ir_110
      wp_br_false (addPState_eq_false_of_lt63 hcapHdr63)
      iApply (arm9_b111_ct1 c v hpl hct1 u capHdr mid120 w22 src32 hpb huc_c hmax hphys hslots
        hmid120_len h32 hpts576)
      v2_frame!
  cases hrek : v.receivingEk with
  | none =>
    dsimp only [OptDecHeap]; iDestruct hdecH as %hw22_none; subst hw22_none
    wp_br_t; iApply (hb110 (by simp [hrek])); simp only [hrek, OptDecHeap]; v2_frame!
  | some rek =>
    iDestruct (optDec_some_pure m.Block rek w22 src32) with [hdecH] as [%hpure hdecH]
    rcases hpure with ⟨capDec, hcap63, rfl, hpn_eq⟩
    wp_br_false (addPState_eq_false_of_lt63 hcap63)
    v2_step_br spqrStatesFromPb_ir_22
    rw [hr_off 16 4 (by decide), hpn_eq]
    by_cases h576 : rek.ptsNeeded = 0x240#32
    · have hbr_eq : Arm64.ConditionHolds .EQ (AtomSep.subPState rek.ptsNeeded 0x240#32) = true := by
        rw [h576]; decide
      wp_br_true hbr_eq
      iApply (hb110 (by simp [hrek, h576])); simp only [hrek]; v2_frame!
    · wp_br_false (subPState32_eq_false h576)
      have h576_nat : rek.ptsNeeded.toNat ≠ 576 := fun h => h576 (BitVec.eq_of_toNat_eq h)
      have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .msgDecode) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.from_pb,
          CryptoVerification.LibsignalSpqrV1.ENCAPSULATION_KEY_SIZE, hrek, h576_nat,
          Bind.bind, Except.bind, Functor.map, Except.map]
      iDestruct (unpack_optDecHeap_some m rek (BitVec.ofNat 64 capDec) src32) with [hdecH] as
        ⟨%cap0, %buf0, %hdP, hnest⟩
      rcases hdP with ⟨hc59, hleD, hneD, hcapEq, hd0, hd8, _, _⟩
      have hceq : capDec = cap0 := by
        have h1 := congrArg BitVec.toNat hcapEq; simp only [BitVec.toNat_ofNat] at h1; omega
      subst hceq; rw [hd0, hd8]
      v2_reclaim [hpbDec hpbHi] => hpbHi88
      cases huc_c : v.uc with
      | none =>
        simp only [huc_c] at huc_r ⊢; subst huc_r
        v2_step_br spqrStatesFromPb_ir_23; wp_br_t
        v2_step_jmp spqrStatesFromPb_ir_195
        v2_reclaim [hpb0 huc0 hmid120P hpbHi88] => hpbAll
        rw [show BitVec.zeroExtend 64 2#32 = 2#64 from rfl]
        iApply (arm9_drop_pts_227 c 2#64 _ _ .msgDecode rek capDec buf0 physAvail slotsAvail
          ⟨herr, Nat.sub_le _ _, Nat.sub_le _ _⟩ hc59 hleD hneD)
        v2_frame!; iApply (spqrErrWitness_msgDecode _ _); iFrame!
      | some u =>
        simp only [huc_c] at huc_r ⊢
        rcases huc_r with ⟨capHdr, hcapHdr63, rfl⟩
        iDestruct hucH as ⟨%capHdr', %heqC, hucPBH⟩
        have hceq : capHdr = capHdr' := by
          have h1 := congrArg BitVec.toNat heqC.2; simp only [BitVec.toNat_ofNat] at h1; omega
        subst hceq
        v2_step_br spqrStatesFromPb_ir_23
        wp_br_false (addPState_eq_false_of_lt63 hcapHdr63)
        have hrepack_pb : (ptsTo (pbPtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 capHdr)) ∗
            ptsTo (pbPtr + 16#64) .full mid120 ∗ Ct1SentPBHeap m.Block u capHdr mid120) ⊢
            ProtoPBDefs.UnchunkedCt1SentEkReceivedPBOwn m.Block (pbPtr + 8#64) .full
              { epoch := u.epoch, auth := u.auth, es := u.hdr, ek := u.es, ct1 := u.ct1 } := by
          rw [← unchunkedCt1SentPB_eq_ct1SentEkRecvPB]
          have hr := repack_unchunkedCt1SentPB m.Block (pbPtr + 8#64) u capHdr mid120 (by omega)
          simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at hr
          exact hr
        iDestruct (hrepack_pb) with [huc0 hmid120P hucPBH] as hdropPB
        v2_auto_ops spqrStatesFromPb_ir_24
        v2_drop_glue hctx, (dropPbCt1EkV2_fnSpecAt deps (pbPtr + 8#64)
          { epoch := u.epoch, auth := u.auth, es := u.hdr, ek := u.es, ct1 := u.ct1 } physAvail slotsAvail),
          hdropPB, hheap, (by omega)
        iIntros ⟨%pa1, %hpa1, hucU, hheap⟩
        v2_auto_steps; v2_term spqrStatesFromPb_ir_24; v2_jump_fast
        v2_reclaim [hpb0 hucU hpbHi88] => hpbAll
        rw [show BitVec.zeroExtend 64 2#32 = 2#64 from rfl]
        iApply (arm9_drop_pts_227 c 2#64 _ _ .msgDecode rek capDec buf0 pa1 slotsAvail
          ⟨herr, by dsimp only [c]; omega, Nat.sub_le _ _⟩ hc59 hleD hneD)
        v2_frame!; iApply (spqrErrWitness_msgDecode _ _); iFrame!

end LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group2
