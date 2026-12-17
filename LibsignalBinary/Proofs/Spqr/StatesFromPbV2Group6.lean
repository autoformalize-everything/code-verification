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
# SPQR v1.6.0 `States::from_pb` V2 Group 6: Arm 7 (`Ct1Sampled`)

Proves Arm 7 (`Ct1Sampled`, entry block `B44`, untagged) of `States::from_pb` on `VDec.V2` + `IPM` + `ABI.V2`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group6

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Entails MachineRegs emp ptsTo ptsToU64 ptsToUninit
  sepConj_assoc ptsTo_append
)
open AtomSep.Pure (readSlice readSlice_length writeSlice)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open AtomSep.ABI.V2 (AbiVal CallSpec)
open VDec.IR (AllocaBaseBoundsOk)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Error PolyEncoder PolyDecoder PolynomialEncoder PolynomialDecoder
  V1State States StatesResult pbToProtoPolyEncoder pbToProtoPolyDecoder spqrPolyApi spqrAuthApi
  ENCAPSULATION_KEY_SIZE encoderFromPbStateDecode decoderFromPbStateDecode
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt (Ct1Sent)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn SpqrErrorOwn AuthenticatorOwn ProtoPolyEncoderOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  nicheMinus2Word OptPolyEncoderPBOwn OptPolyDecoderPBOwn
  OptUnchunkedCt1SentPBOwn polyEncoderFromPb_isOk polyDecoderFromPb_isOk
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  StatesResultOwn StatesOwn UnchunkedCt1SentOwn Ct1SentResultOwn
  PolyEncoderFromPbOutOwn PolyDecoderFromPbOutOwn
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (
  OptAuthMaxOk SpqrStatesFromPbDeps SpqrStatesFromPbPlacement V1StateAuthMaxOk add_ofNat_bound
  ct1SentFromPbAtom leBytes64_length pack_byteVec_hdr ptsTo_leBytes64_pair
  unchunkedCt1SentPB_eq_ct1SentEkRecvPB
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (
  SpqrErrWitness optCallAuthPhys optCallAuthSlots optDecPhys optDecSlots optEncPhys optEncSlots
  pack_spqrErr_3u64 statesFromPbPhysNeed statesFromPbSlotsNeed unpack_spqrErr_3u64
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (
  leBytes128_word128_readSlice16 leBytes64_word64_readSlice8 readSlice_adj_append
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbPack (
  pack_polyDecoder_u64Done sretBytes010_190
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (
  PolyDecCoreHeap PolyEncCoreHeap ProtoPolyEncHeap extract_polySlice_from_core388 polyEncPolys
  polyEncTag64 unpack_polyEncoderTag64
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUnchunkedCt (
  ct1SentFromPbPhysNeed ct1SentFromPbSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.AutoStatesFromEngine (
  OptEncHeap merge_pts_off polyEncTag64_ne_two unpack_optPolyEncPB
)
open LibsignalBinary.Proofs.Spqr.AutoStatesFromDecEngine (
  Ct1SentPBHeap OptDecHeap repack_unchunkedCt1SentPB unpack_optPolyDecPB
  unpack_unchunkedCt1SentPB
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbV2Defs (
  BaseErr Ct1SentUcParts P0 SWP StatesV2Ctx U0 V2OkStageGaps V2OkStageOwn V2SretWritten W0
  addPState_eq_false_of_lt63 bfi_lsr8_reassemble_v2 bfi_two_trunc8_v2 bfi_zero_trunc8_v2
  copy23_q16_u8_ov15 copy24_b1_q16_u8 ct1SentFromPbV2Spec ct1SentFromPbV2_fnSpecAt
  dropCt1SentV2_fnSpecAt dropPbCt1EkV2_fnSpecAt dropPoly16V2_fnSpecAt dropPolyEncV2_fnSpecAt
  dropProtoPolyEncV2_fnSpecAt headD_readSlice1_eq_trunc8 leBytes128_length leBytes128_word128_exact
  leBytes32_length mkOk429Regs mul24_shl_eq ofNat64_beq_zero_false ofNat64_bne_zero_true
  pack_err_3u64_md_p pack_err_3u64_sd_p polyDecFromPbV2Spec polyDecFromPbV2_fnSpecAt
  polyEncFromPbV2Spec polyEncFromPbV2_fnSpecAt polyEncoderTag64_to_own ptsToQChunks
  ptsToQChunks_entails readSlice_append_right subPState32_eq_false subPState64_ne_true_of_ne
  unpack_ct1SentUcOwn_v2 unpack_optDecHeap_some unpack_polyDecFromPb_ok v2_copy23_take23
  v2_dec400_readSlice_mid v2_leBytes32_getD0_readSlice1 v2_merge_enc392_b24_368
  v2_merge_s250_24_8_L v2_pack_optDecHeap_some v2_pack_protoPolyDec_copy v2_pack_protoPolyEnc_copy
  v2_polyDec_merge_400 v2_polyEnc_merge_392 v2_repack_optPolyEnc_some v2_split_dec400_32_368
  v2_split_enc392_24_368 v2_sretBytes008_190_of_enc392 v2_sret_pack_enc000 v2_stage_merge_s360
  v2_x28_take7_of_readSlice wp_err_443 wp_ok_429 ws_s360_hi_take15
)
open GeneratedLean.VDec.SpqrStatesFromPbDecomp (
  spqrStatesFromPbIR spqrStatesFromPb_ir_122 spqrStatesFromPb_ir_123 spqrStatesFromPb_ir_124
  spqrStatesFromPb_ir_125 spqrStatesFromPb_ir_126 spqrStatesFromPb_ir_127 spqrStatesFromPb_ir_196
  spqrStatesFromPb_ir_197 spqrStatesFromPb_ir_198 spqrStatesFromPb_ir_234 spqrStatesFromPb_ir_235
  spqrStatesFromPb_ir_320 spqrStatesFromPb_ir_321 spqrStatesFromPb_ir_322 spqrStatesFromPb_ir_323
  spqrStatesFromPb_ir_324 spqrStatesFromPb_ir_325 spqrStatesFromPb_ir_326 spqrStatesFromPb_ir_327
  spqrStatesFromPb_ir_328 spqrStatesFromPb_ir_329 spqrStatesFromPb_ir_330 spqrStatesFromPb_ir_331
  spqrStatesFromPb_ir_332 spqrStatesFromPb_ir_333 spqrStatesFromPb_ir_337 spqrStatesFromPb_ir_338
  spqrStatesFromPb_ir_339 spqrStatesFromPb_ir_344 spqrStatesFromPb_ir_345 spqrStatesFromPb_ir_346
  spqrStatesFromPb_ir_347 spqrStatesFromPb_ir_44 spqrStatesFromPb_ir_45 spqrStatesFromPb_ir_459
  spqrStatesFromPb_ir_46 spqrStatesFromPb_ir_460 spqrStatesFromPb_ir_461 spqrStatesFromPb_ir_462
  spqrStatesFromPb_ir_463 spqrStatesFromPb_ir_464 spqrStatesFromPb_ir_465 spqrStatesFromPb_ir_466
  spqrStatesFromPb_ir_467 spqrStatesFromPb_ir_468 spqrStatesFromPb_ir_47 spqrStatesFromPb_ir_48
  spqrStatesFromPb_ir_496 spqrStatesFromPb_ir_497
)

/-! ## Arm 7 (`Ct1Sampled`, entry `B44`, untagged) -/

section Arm7

variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  (c : StatesV2Ctx (F := F) (onExit := onExit) (pl := pl) (ctx := ctx) (m := m))

/-- 16-word `UnchunkedCt1Sent` staging block at `a0 + 1272..1400`. -/
private abbrev Arm7Uc1272 (a0 : BitVec 64) (uc : Ct1Sent (spqrAuthApi F)) (up : Ct1SentUcParts m uc) : SepProp :=
  W0 a0 1272 (BitVec.ofNat 64 up.capRk) ∗ W0 a0 1280 up.bufRk ∗
  W0 a0 1288 (BitVec.ofNat 64 uc.auth.rootKey.length) ∗
  W0 a0 1296 (BitVec.ofNat 64 up.capMk) ∗ W0 a0 1304 up.bufMk ∗
  W0 a0 1312 (BitVec.ofNat 64 uc.auth.macKey.length) ∗
  W0 a0 1320 (BitVec.ofNat 64 up.capHdr) ∗ W0 a0 1328 up.bufHdr ∗
  W0 a0 1336 (BitVec.ofNat 64 uc.hdr.length) ∗
  W0 a0 1344 (BitVec.ofNat 64 up.capEs) ∗ W0 a0 1352 up.bufEs ∗
  W0 a0 1360 (BitVec.ofNat 64 uc.es.length) ∗
  W0 a0 1368 (BitVec.ofNat 64 up.capCt1) ∗ W0 a0 1376 up.bufCt1 ∗
  W0 a0 1384 (BitVec.ofNat 64 uc.ct1.length) ∗ W0 a0 1392 uc.epoch

/-- Remaining 4-field `Ct1Sent` drop-staging words at `a0 + 1304..1384`. -/
private abbrev Arm7DropStack (a0 : BitVec 64) (uc : Ct1Sent (spqrAuthApi F)) (up : Ct1SentUcParts m uc) : SepProp :=
  W0 a0 1304 up.bufMk ∗ U0 a0 1312 8 ∗
  W0 a0 1320 (BitVec.ofNat 64 up.capHdr) ∗ W0 a0 1328 up.bufHdr ∗ U0 a0 1336 8 ∗
  W0 a0 1344 (BitVec.ofNat 64 up.capEs) ∗ W0 a0 1352 up.bufEs ∗ U0 a0 1360 8 ∗
  W0 a0 1368 (BitVec.ofNat 64 up.capCt1) ∗ W0 a0 1376 up.bufCt1

private theorem arm7_err_339 (x21 x23 x26 x24 : BitVec 64) (err : Error) (R_wit : SepProp) (pa sa : Nat)
    (hok : c.errOk err pa sa)
    (hpack : (R_wit ∗ ptsTo (c.sretPtr + 8#64) .full (leBytes64 (Arm64.evalBitfield .W64 .BFM x21 x23 56 55)) ∗
      ptsTo (c.sretPtr + 16#64) .full (leBytes64 x26) ∗ ptsTo (c.sretPtr + 24#64) .full (leBytes64 x24)) ⊢
      SpqrErrorOwn (c.sretPtr + 8#64) .full err) :
    (c.base pa sa ∗ R_wit ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 339 [.i64 x21, .i64 x23, .i64 c.sretPtr, .i64 x26, .i64 x24] := by
  v2_unfold; iStart as [[#hctx [hsretU [hpb hheap]]] hR ha0 ha1]
  v2_split_u hsretU, c.sretPtr, [8, 8, 16, 0x380] => [hs0 [hs8 [hs16 hs32]]]
  v2_step_jmp spqrStatesFromPb_ir_339
  iApply (wp_err_443 c.deps _ c.pbPtr c.sretPtr c.pb err c.physAvail c.slotsAvail pa sa c.hsret hok.1 hok.2.1 hok.2.2)
  iFrame!; iApply (hpack); iFrame!

private theorem arm7_drop_dec_331 (v : V1State.Chunked.Ct1Sampled)
    (dCap x21 x23 x26 x24 : BitVec 64) (dec32 : List (BitVec 8)) (err : Error) (R_wit : SepProp) (pa sa : Nat)
    (hok : c.errOk err pa sa) (h32 : dec32.length = 32)
    (hpack : (R_wit ∗ ptsTo (c.sretPtr + 8#64) .full (leBytes64 (Arm64.evalBitfield .W64 .BFM x21 x23 56 55)) ∗
      ptsTo (c.sretPtr + 16#64) .full (leBytes64 x26) ∗ ptsTo (c.sretPtr + 24#64) .full (leBytes64 x24)) ⊢
      SpqrErrorOwn (c.sretPtr + 8#64) .full err) :
    (ctx ∗ ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 0xc0 ∗ ptsTo (c.pbPtr + 0xc0#64) .full dec32 ∗
      m.Heap pa sa ∗ R_wit ∗ OptDecHeap m.Block v.receivingEk dCap dec32 ∗
      ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 331 [.i64 dCap, .i64 x21, .i64 x23, .i64 c.sretPtr, .i64 x26, .i64 x24, .i64 c.pbPtr] := by
  v2_unfold; iStart as [#hctx hsretU hpbLo hd32 hheap hR hdecH ha0 ha1]
  v2_step_br spqrStatesFromPb_ir_331
  cases hdec : v.receivingEk with
  | none =>
    dsimp only [OptDecHeap]; iDestruct hdecH as %hdNone; rw [hdNone]; wp_br_t
    v2_reclaim [hpbLo hd32] => hpbAll
    iApply (arm7_err_339 c x21 x23 x26 x24 err R_wit pa sa hok hpack); v2_frame!
  | some d =>
    iDestruct (unpack_optDecHeap_some m d dCap dec32) with [hdecH] as ⟨%capD, %bufD, %hdP, hnest⟩
    rcases hdP with ⟨hc59, hleD, hneD, rfl, hd0, hd8, _, _⟩
    wp_br_false (addPState_eq_false_of_lt63 (by omega))
    v2_step_br spqrStatesFromPb_ir_332; rw [hd0, hd8]
    v2_reclaim [hpbLo hd32] => hpbAll
    have h337 : (c.base pa sa ∗ R_wit ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗
        (if capD = 0 then emp else ptsToUninit bufD (24 * capD) ∗ m.Block bufD (24 * capD))) ⊢
        c.wp 337 [.i64 (BitVec.ofNat 64 capD), .i64 x21, .i64 x23, .i64 c.sretPtr, .i64 x26, .i64 x24, .i64 bufD] := by
      v2_unfold; iStart as [[#hctx [hsretU [hpbAll hheap]]] hR ha0 ha1 hbufD]
      v2_step_br spqrStatesFromPb_ir_337
      by_cases hc : capD = 0
      · simp only [hc, ↓reduceIte]; iDestruct hbufD as _; wp_br_t
        iApply (arm7_err_339 c x21 x23 x26 x24 err R_wit pa sa hok hpack); v2_frame!
      · simp only [hc, ↓reduceIte]; iDestruct hbufD as [hu hblk]
        wp_br_false (ofNat64_beq_zero_false (by omega) hc)
        v2_auto_ops spqrStatesFromPb_ir_338; rw [mul24_shl_eq capD]
        v2_dealloc hctx, c.deps, bufD, (24 * capD), pa, sa, hu, hblk, hheap, hneD
        v2_auto_steps; v2_term spqrStatesFromPb_ir_338; v2_jump_fast
        iApply (arm7_err_339 c x21 x23 x26 x24 err R_wit pa sa hok hpack); v2_frame!
    v2_drop_nested_loop c.deps, m, d, capD, bufD, hleD, hnest, pa, sa, spqrStatesFromPb_ir_333,
      334, 335, 336, 337, [.i64 (BitVec.ofNat 64 capD), .i64 x21, .i64 x23, .i64 c.sretPtr, .i64 x26, .i64 x24, .i64 bufD],
      (ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 0xe0 ∗ R_wit ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8), h337

private theorem arm7_err_198 (v : V1State.Chunked.Ct1Sampled)
    (epb : PolynomialEncoder) (dCap x21 x23 x26 x24 : BitVec 64)
    (dec32 : List (BitVec 8)) (err : Error) (R_wit : SepProp) (pa sa : Nat)
    (hpbBnd : c.pbPtr.toNat + 0xe0 ≤ 2 ^ 64) (hok : c.errOk err pa sa) (h32 : dec32.length = 32)
    (hpack : (R_wit ∗ ptsTo (c.sretPtr + 8#64) .full (leBytes64 (Arm64.evalBitfield .W64 .BFM x21 x23 56 55)) ∗
      ptsTo (c.sretPtr + 16#64) .full (leBytes64 x26) ∗ ptsTo (c.sretPtr + 24#64) .full (leBytes64 x24)) ⊢
      SpqrErrorOwn (c.sretPtr + 8#64) .full err) :
    (ctx ∗ ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 0x80 ∗
      ProtoPolyEncoderOwn m.Block (c.pbPtr + 0x80#64) .full (pbToProtoPolyEncoder epb) ∗
      ptsToUninit (c.pbPtr + 0xb8#64) 8 ∗ ptsTo (c.pbPtr + 0xc0#64) .full dec32 ∗
      m.Heap pa sa ∗ R_wit ∗ OptDecHeap m.Block v.receivingEk dCap dec32 ∗
      ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 198 [.i64 (c.pbPtr + 0x80#64), .i64 dCap, .i64 x21, .i64 x23, .i64 c.sretPtr, .i64 x26, .i64 x24, .i64 c.pbPtr] := by
  v2_unfold; iStart as [#hctx hsretU hpb0 heOwn hpbB8 hd32 hheap hR hdecH ha0 ha1]
  v2_auto_ops spqrStatesFromPb_ir_198
  v2_drop_glue hctx, (dropProtoPolyEncV2_fnSpecAt c.deps (c.pbPtr + 0x80#64) (pbToProtoPolyEncoder epb) pa sa),
    heOwn, hheap, (add_ofNat_bound hpbBnd (by decide))
  iIntros ⟨%pa1, %hpa1, heOwn, hheap⟩
  v2_auto_steps; v2_term spqrStatesFromPb_ir_198; v2_jump_fast
  v2_reclaim [hpb0 heOwn hpbB8] => hpbLo
  iApply (arm7_drop_dec_331 c v dCap x21 x23 x26 x24 dec32 err R_wit pa1 sa ⟨hok.1, by omega, hok.2.2⟩ h32 hpack)
  v2_frame!

private theorem arm7_err_197 (v : V1State.Chunked.Ct1Sampled)
    (encCap dCap x21 : BitVec 64) (enc48 dec32 : List (BitVec 8)) (err : Error) (pa sa : Nat)
    (hpbBnd : c.pbPtr.toNat + 0xe0 ≤ 2 ^ 64) (hok : c.errOk err pa sa)
    (h48 : enc48.length = 48) (h32 : dec32.length = 32)
    (hpack : ∀ x26 x24 : BitVec 64,
      (ptsTo (c.sretPtr + 8#64) .full (leBytes64 (Arm64.evalBitfield .W64 .BFM x21 (c.a0 + 856#64) 56 55)) ∗
       ptsTo (c.sretPtr + 16#64) .full (leBytes64 x26) ∗ ptsTo (c.sretPtr + 24#64) .full (leBytes64 x24)) ⊢
      SpqrErrorOwn (c.sretPtr + 8#64) .full err) :
    (ctx ∗ ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 0x80 ∗
      ptsTo (c.pbPtr + 0x80#64) .full (leBytes64 encCap) ∗ ptsTo (c.pbPtr + 0x88#64) .full enc48 ∗
      ptsToUninit (c.pbPtr + 0xb8#64) 8 ∗ ptsTo (c.pbPtr + 0xc0#64) .full dec32 ∗
      m.Heap pa sa ∗ OptEncHeap m.Block v.sendingCt1 encCap enc48 ∗ OptDecHeap m.Block v.receivingEk dCap dec32 ∗
      ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 197 [.i64 c.pbPtr, .i64 dCap, .i64 x21, .i64 c.sretPtr] := by
  v2_unfold; iStart as [#hctx hsretU hpb0 heCap he48 hpbB8 hd32 hheap hencH hdecH ha0 ha1]
  have hpk (x26 x24 : BitVec 64) : (emp ∗
      ptsTo (c.sretPtr + 8#64) .full (leBytes64 (Arm64.evalBitfield .W64 .BFM x21 (c.a0 + 856#64) 56 55)) ∗
      ptsTo (c.sretPtr + 16#64) .full (leBytes64 x26) ∗ ptsTo (c.sretPtr + 24#64) .full (leBytes64 x24)) ⊢
      SpqrErrorOwn (c.sretPtr + 8#64) .full err := by
    iStart as [_ [a [b d]]]; iApply (hpack x26 x24); iFrame!
  v2_step_br spqrStatesFromPb_ir_197
  cases henc : v.sendingCt1 with
  | none =>
    dsimp only [OptEncHeap]; iDestruct hencH as %heNone; rw [heNone]; wp_br_t
    v2_reclaim [hpb0 heCap he48 hpbB8] => hpbLo
    iApply (arm7_drop_dec_331 c v dCap x21 (c.a0 + 856#64) _ _ dec32 err emp pa sa hok h32 (hpk _ _))
    v2_frame!
  | some epb =>
    dsimp only [OptEncHeap]; iDestruct hencH as ⟨%capE, %hcapE, hcoreE⟩; rcases hcapE with ⟨hc63, rfl⟩
    wp_br_false (addPState_eq_false_of_lt63 hc63)
    have hre := v2_repack_optPolyEnc_some m (c.pbPtr + 0x80#64) epb capE enc48 (add_ofNat_bound hpbBnd (by decide)) hc63 h48
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hre
    iDestruct (hre) with [heCap he48 hcoreE] as heOwn
    iApply (arm7_err_198 c v epb dCap x21 (c.a0 + 856#64) _ _ dec32 err emp pa sa hpbBnd hok h32 (hpk _ _))
    v2_frame!

private theorem arm7_err_322 (v : V1State.Chunked.Ct1Sampled) (uc : Ct1Sent (spqrAuthApi F))
    (up : Ct1SentUcParts m uc) (dCap : BitVec 64) (dec32 : List (BitVec 8)) (pa sa : Nat)
    (hok : c.errOk .stateDecode pa sa) (h32 : dec32.length = 32) :
    (ctx ∗ ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 0xc0 ∗ ptsTo (c.pbPtr + 0xc0#64) .full dec32 ∗
      m.Heap pa sa ∗
      (if up.capMk = 0 then emp else ptsToUninit up.bufMk up.capMk ∗ m.Block up.bufMk up.capMk) ∗
      (if up.capHdr = 0 then emp else ptsToUninit up.bufHdr up.capHdr ∗ m.Block up.bufHdr up.capHdr) ∗
      (if up.capEs = 0 then emp else ptsToUninit up.bufEs up.capEs ∗ m.Block up.bufEs up.capEs) ∗
      (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1) ∗
      OptDecHeap m.Block v.receivingEk dCap dec32 ∗
      ptsToUninit c.a0 1304 ∗ Arm7DropStack c.a0 uc up ∗ U0 c.a0 1384 928 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 322 [.i64 (BitVec.ofNat 64 up.capMk), .i64 dCap, .i64 c.sretPtr,
        .i64 (BitVec.ofNat 64 uc.auth.rootKey.length), .i64 c.pbPtr] := by
  dsimp only [Arm7DropStack]; v2_unfold
  iStart as [#hctx hsretU hpbLo hd32 hheap hmkD hhdrD hesD hctD hdecH
    hg0 [h1304 [hg1312 [h1320 [h1328 [hg1336 [h1344 [h1352 [hg1360 [h1368 h1376]]]]]]]]] hg1384 ha1]
  have h326 : (ctx ∗ ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 0xc0 ∗ ptsTo (c.pbPtr + 0xc0#64) .full dec32 ∗
      m.Heap pa sa ∗
      (if up.capEs = 0 then emp else ptsToUninit up.bufEs up.capEs ∗ m.Block up.bufEs up.capEs) ∗
      (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1) ∗
      OptDecHeap m.Block v.receivingEk dCap dec32 ∗ ptsToUninit c.a0 1344 ∗
      W0 c.a0 1344 (BitVec.ofNat 64 up.capEs) ∗ W0 c.a0 1352 up.bufEs ∗ U0 c.a0 1360 8 ∗
      W0 c.a0 1368 (BitVec.ofNat 64 up.capCt1) ∗ W0 c.a0 1376 up.bufCt1 ∗
      U0 c.a0 1384 928 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 326 [.i64 dCap, .i64 c.sretPtr, .i64 (BitVec.ofNat 64 uc.auth.rootKey.length),
        .i64 (BitVec.ofNat 64 up.capMk), .i64 c.pbPtr] := by
    v2_unfold; iStart as [#hctx hsretU hpbLo hd32 hheap hesD hctD hdecH hg0 h1344 h1352 hg1360 h1368 h1376 hg1384 ha1]
    v2_step_br spqrStatesFromPb_ir_326
    v2_opt_dealloc hctx, c.deps, up.bufEs, up.capEs, pa, sa, hesD, hheap, up.es63, up.es_ne, spqrStatesFromPb_ir_327 => (
      v2_step_br spqrStatesFromPb_ir_328
      v2_opt_dealloc hctx, c.deps, up.bufCt1, up.capCt1, pa, sa, hctD, hheap, up.ct63, up.ct_ne, spqrStatesFromPb_ir_329 => (
        v2_reclaim [hg0 h1344 h1352 hg1360 h1368 h1376 hg1384] => ha0
        v2_step_jmp spqrStatesFromPb_ir_330
        iApply (arm7_drop_dec_331 c v dCap 0#64 (c.a0 + 856#64) (BitVec.ofNat 64 uc.auth.rootKey.length)
          (BitVec.ofNat 64 up.capMk) dec32 .stateDecode emp pa sa hok h32
          (by
            iStart as [_ [a [b d]]]
            iApply (pack_err_3u64_sd_p c.sretPtr _ (BitVec.ofNat 64 uc.auth.rootKey.length)
              (BitVec.ofNat 64 up.capMk) c.hsret (by simpa using bfi_zero_trunc8_v2 (c.a0 + 856#64)))
            iFrame!))
        v2_frame!))
  v2_step_br spqrStatesFromPb_ir_322
  v2_opt_dealloc hctx, c.deps, up.bufMk, up.capMk, pa, sa, hmkD, hheap, up.mk63, up.mk_ne, spqrStatesFromPb_ir_323 => (
    v2_step_br spqrStatesFromPb_ir_324
    v2_opt_dealloc hctx, c.deps, up.bufHdr, up.capHdr, pa, sa, hhdrD, hheap, up.hdr63, up.hdr_ne, spqrStatesFromPb_ir_325 => (
      v2_reclaim [hg0 h1304 hg1312 h1320 h1328 hg1336] => hg0_1344
      iApply (h326); v2_frame!))

private theorem arm7_err_463 (uc : Ct1Sent (spqrAuthApi F)) (up : Ct1SentUcParts m uc) (pa1 sa : Nat)
    (hok : c.errOk .stateDecode pa1 sa) :
    (c.base pa1 sa ∗
      (if up.capHdr = 0 then emp else ptsToUninit up.bufHdr up.capHdr ∗ m.Block up.bufHdr up.capHdr) ∗
      (if up.capEs = 0 then emp else ptsToUninit up.bufEs up.capEs ∗ m.Block up.bufEs up.capEs) ∗
      (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1) ∗
      ptsToUninit c.a0 1320 ∗
      W0 c.a0 1320 (BitVec.ofNat 64 up.capHdr) ∗ W0 c.a0 1328 up.bufHdr ∗ U0 c.a0 1336 8 ∗
      W0 c.a0 1344 (BitVec.ofNat 64 up.capEs) ∗ W0 c.a0 1352 up.bufEs ∗ U0 c.a0 1360 8 ∗
      W0 c.a0 1368 (BitVec.ofNat 64 up.capCt1) ∗ W0 c.a0 1376 up.bufCt1 ∗
      U0 c.a0 1384 928 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 463 [.i64 c.sretPtr, .i64 (BitVec.ofNat 64 uc.auth.rootKey.length), .i64 (BitVec.ofNat 64 up.capMk)] := by
  v2_unfold
  iStart as [[#hctx [hsretU [hpb hheap]]] hhdrD hesD hctD hg0 h1320 h1328 hg1336 h1344 h1352 hg1360 h1368 h1376 hg1384 ha1]
  v2_step_br_hi spqrStatesFromPb_ir_463
  v2_opt_dealloc_hi hctx, c.deps, up.bufHdr, up.capHdr, pa1, sa, hhdrD, hheap, up.hdr63, up.hdr_ne, spqrStatesFromPb_ir_464 => (
    v2_step_br_hi spqrStatesFromPb_ir_465
    v2_opt_dealloc_hi hctx, c.deps, up.bufEs, up.capEs, pa1, sa, hesD, hheap, up.es63, up.es_ne, spqrStatesFromPb_ir_466 => (
      v2_step_br_hi spqrStatesFromPb_ir_467
      v2_opt_dealloc_hi hctx, c.deps, up.bufCt1, up.capCt1, pa1, sa, hctD, hheap, up.ct63, up.ct_ne, spqrStatesFromPb_ir_468 => (
        v2_reclaim [hg0 h1320 h1328 hg1336 h1344 h1352 hg1360 h1368 h1376 hg1384] => ha0
        v2_step_jmp_hi spqrStatesFromPb_ir_497
        iApply (arm7_err_339 c 0#64 (c.a0 + 856#64) (BitVec.ofNat 64 uc.auth.rootKey.length)
          (BitVec.ofNat 64 up.capMk) .stateDecode emp pa1 sa hok
          (by
            iStart as [_ [a [b d]]]
            iApply (pack_err_3u64_sd_p c.sretPtr _ (BitVec.ofNat 64 uc.auth.rootKey.length)
              (BitVec.ofNat 64 up.capMk) c.hsret (by simpa using bfi_zero_trunc8_v2 (c.a0 + 856#64)))
            iFrame!))
        v2_frame!)))

private theorem arm7_ok_346 (uc : Ct1Sent (spqrAuthApi F)) (up : Ct1SentUcParts m uc)
    (cap0 : Nat) (enc : PolyEncoder) (dec : PolyDecoder)
    (core388 pad4 mid376 enc392 dec400 : List (BitVec 8)) (wDone : BitVec 64) (pa sa : Nat)
    (hres : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb =
      .ok (.ct1Sampled { uc := uc, sending_ct1 := enc, receiving_ek := dec }))
    (hcore : core388.length = 388) (hpad4 : pad4.length = 4) (hmid : mid376.length = 376)
    (hwDone : wDone.truncate 8 = if dec.isComplete then 1#8 else 0#8)
    (henc392_def : core388 ++ pad4 = enc392)
    (hdec400_def : leBytes64 (BitVec.ofNat 64 cap0) ++ mid376 ++ leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++ leBytes64 wDone = dec400)
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa) :
    (c.base pa sa ∗ PolyEncCoreHeap m.Block enc core388 ∗ up.liveHeaps ∗ PolyDecCoreHeap m.Block dec cap0 mid376 ∗
      ptsToUninit c.a0 32 ∗ W0 c.a0 32 (BitVec.ofNat 64 up.capRk) ∗ U0 c.a0 40 152 ∗ W0 c.a0 192 up.bufRk ∗
      U0 c.a0 200 1104 ∗ W0 c.a0 1304 up.bufMk ∗ W0 c.a0 1312 (BitVec.ofNat 64 uc.auth.macKey.length) ∗
      W0 c.a0 1320 (BitVec.ofNat 64 up.capHdr) ∗ W0 c.a0 1328 up.bufHdr ∗ W0 c.a0 1336 (BitVec.ofNat 64 uc.hdr.length) ∗
      W0 c.a0 1344 (BitVec.ofNat 64 up.capEs) ∗ W0 c.a0 1352 up.bufEs ∗ W0 c.a0 1360 (BitVec.ofNat 64 uc.es.length) ∗
      W0 c.a0 1368 (BitVec.ofNat 64 up.capCt1) ∗ W0 c.a0 1376 up.bufCt1 ∗
      P0 c.a0 1384 (leBytes64 (BitVec.ofNat 64 uc.ct1.length) ++ leBytes64 uc.epoch) ∗ U0 c.a0 1400 8 ∗
      P0 c.a0 1408 enc392 ∗ U0 c.a0 1800 96 ∗ P0 c.a0 1896 dec400 ∗ U0 c.a0 2296 16 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 346 [.i64 (BitVec.ofNat 64 cap0), .i64 (BitVec.ofNat 64 uc.auth.rootKey.length),
        .i64 c.sretPtr, .i64 (polyEncTag64 enc), .i64 (BitVec.ofNat 64 up.capMk)] := by
  have hab0 := c.hab0; v2_unfold
  iStart as [[#hctx [hsretU [hpb hheap]]] hcoreE hlive hcoreD hg0 h32 hg40 h192 hg200
    h1304 h1312 h1320 h1328 h1336 h1344 h1352 h1360 h1368 h1376 h1384 hg1400 henc392 hg1800 hdec400 hg2296 ha1]
  v2_split_u hg0, c.a0, [8, 16, 8] => [h0u [h8u hg24]]
  v2_split_uo hg40, c.a0, 40, [16, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 4, 4, 8, 8, 8, 8, 4, 4, 8] =>
    [h40u [hg56 [h64u [h72u [h80u [h88u [h96u [h104u [h112u [h120u [h128u [hg136 [h140u [h144u [h152u [h160u [h168u [hg176a [h180u h184u]]]]]]]]]]]]]]]]]]]
  v2_split_uo hg200, c.a0, 200,
    [8, 8, 8, 8, 8, 8, 328, 8, 24, 8, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 8, 8, 24, 8, 16, 368, 32] =>
    [h200u [h208u [h216u [h224u [h232u [h240u [hs100u [hg576 [h584u [h608u [h616u [h632u [h648u [h664u
      [h680u [h696u [h712u [h728u [h744u [h760u [h776u [h792u [h808u [h824u [h840u [hg848
      [h856u [h880u [h888u [h904u hg1272a]]]]]]]]]]]]]]]]]]]]]]]]]]]]]]
  have henc392_len : enc392.length = 392 := by rw [← henc392_def]; simp [hcore, hpad4]
  have hdec400_len : dec400.length = 400 := by rw [← hdec400_def]; simp [hmid]
  iMaterialize h584u as ⟨%u250lo, %hu250lo, h584⟩; iMaterialize h608u as ⟨%u250m, %hu250m, h608⟩
  iMaterialize h856u as ⟨%u360lo, %hu360lo, h856⟩; iMaterialize h880u as ⟨%u360m, %hu360m, h880⟩
  iMaterialize h888u as ⟨%u360hi, %hu360hi, h888⟩
  have hdec_sp := v2_split_dec400_32_368 (c.a0 + 1896#64) dec400 hdec400_len
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hdec_sp
  rw [hdec_sp]; iDestruct hdec400 as [hdec32 hdec368]
  have h1384_q : leBytes64 (BitVec.ofNat 64 uc.ct1.length) ++ leBytes64 uc.epoch =
      leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 uc.ct1.length) ++ leBytes64 uc.epoch) 0) :=
    (leBytes128_word128_exact _ (by simp)).symm
  rw [h1384_q]
  v2_auto_ops spqrStatesFromPb_ir_346
  v2_memcpy hctx, c.deps, (readSlice dec400 32 368), h904u, hdec368,
    (by simp [readSlice_length (by omega : 32 + 368 ≤ dec400.length)]),
    (add_ofNat_bound hab0 (by decide) (by decide)), (add_ofNat_bound hab0 (by decide) (by decide))
  iIntros %_mc [h904P [hdec368 %_hmc]]
  v2_auto_steps; v2_term spqrStatesFromPb_ir_346; v2_jump_fast
  have hdec32_sl (o n : Nat) (ho : o + n ≤ 32) : readSlice (dec400.take 32) o n = readSlice dec400 o n := by
    unfold readSlice; rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have hrm (o n : Nat) (ho : o + n ≤ 376) : readSlice dec400 (8 + o) n = readSlice mid376 o n := by
    rw [← hdec400_def]; exact v2_dec400_readSlice_mid cap0 dec.ptsNeeded mid376 wDone hmid o n ho
  set s770 := readSlice mid376 352 24 ++ (leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++ leBytes64 wDone)
  have hs770_len : s770.length = 40 := by simp [s770, readSlice_length (by omega : 352 + 24 ≤ mid376.length)]
  have hdec368_eq : readSlice dec400 32 368 = readSlice mid376 24 328 ++ s770 := by
    rw [← hdec400_def, List.append_assoc, List.append_assoc,
      readSlice_append_right (by rw [leBytes64_length]; omega), leBytes64_length, show 32 - 8 = 24 from rfl]
    dsimp only [s770, readSlice]
    rw [List.drop_append_of_le_length (by omega), List.take_of_length_le (by simp [hmid]),
      show (mid376.drop 352).take 24 = mid376.drop 352 from List.take_of_length_le (by simp [hmid]),
      show mid376.drop 352 = (mid376.drop 24).drop 328 by rw [List.drop_drop]]
    simp only [← List.append_assoc, List.take_append_drop]
  have hspDec368 : ptsTo (c.a0 + 904#64) .full (readSlice dec400 32 368) =
      (ptsTo (c.a0 + 904#64) .full (readSlice mid376 24 328) ∗ ptsTo (c.a0 + 1232#64) .full s770) := by
    rw [hdec368_eq, ptsTo_append (by simp [readSlice_length (by omega : 24 + 328 ≤ mid376.length), hs770_len]),
      readSlice_length (by omega : 24 + 328 ≤ mid376.length)]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [hspDec368]; iDestruct h904P as [hd328 hs770_src]
  v2_reclaim [hg1800 hdec32 hdec368 hg2296] => hg1800_512
  v2_split_uo hg1800_512, c.a0, 1800, [96, 16, 16, 8, 376] => [hg1800a [h1896u [h1912u [h1928u hg1936]]]]
  v2_auto_ops spqrStatesFromPb_ir_347
  v2_memcpy hctx, c.deps, (readSlice mid376 24 328), hs100u, hd328,
    (by simp [readSlice_length (by omega : 24 + 328 ≤ mid376.length)]),
    (add_ofNat_bound hab0 (by decide) (by decide)), (add_ofNat_bound hab0 (by decide) (by decide))
  iIntros %_mc [hs100P [hd328 %_hmc]]
  v2_auto_steps; v2_term spqrStatesFromPb_ir_347; v2_jump_fast
  try simp only [Nat.reduceAdd]
  set b584 := writeSlice (writeSlice u250lo 0 (leBytes128 (word128OfBytesLE (readSlice (dec400.take 32) 9 16) 0)))
    15 (leBytes64 (word64OfBytesLE (readSlice (dec400.take 32) 24 8) 0))
  set b856 := writeSlice (writeSlice u360lo 0 (leBytes128 (word128OfBytesLE (readSlice enc392 137 16) 0)))
    15 (leBytes64 (word64OfBytesLE (readSlice enc392 152 8) 0))
  set b888 := writeSlice (writeSlice u360hi 0 (leBytes64 (word64OfBytesLE (readSlice enc392 113 8) 0)))
    7 (leBytes64 (word64OfBytesLE (readSlice enc392 120 8) 0))
  have h584p : b584.length = 24 ∧ b584.take 23 = readSlice mid376 1 23 := by
    dsimp only [b584]
    rw [hdec32_sl 9 16 (by decide), hdec32_sl 24 8 (by decide), hrm 1 16 (by decide), hrm 16 8 (by decide)]
    exact v2_copy23_take23 u250lo mid376 1 hu250lo (by omega)
  have h856p : b856.length = 24 ∧ b856.take 23 = readSlice enc392 137 23 :=
    v2_copy23_take23 u360lo enc392 137 hu360lo (by omega)
  have h888p : b888.length = 16 ∧ b888.take 15 = readSlice enc392 113 15 := by
    dsimp only [b888]
    rw [leBytes64_word64_readSlice8 enc392 113 (by omega), leBytes64_word64_readSlice8 enc392 120 (by omega)]
    exact ws_s360_hi_take15 u360hi enc392 113 hu360hi (by omega)
  iDestruct (v2_stage_merge_s360 c.a0 b856 u360m b888 h856p.1 hu360m h888p.1) with [h856 h880 h888] as hs360P
  iCombine h584 h608 h616u h632u as hs250_1; iCombine h648u h664u h680u h696u as hs250_2
  iCombine h712u h728u h744u h760u as hs250_3; iCombine h776u h792u h808u h824u h840u as hs250_4
  simp only [sepConj_assoc]
  iCombine hs250_3 hs250_4 as hs250_34; iCombine hs250_2 hs250_34 as hs250_234
  iCombine hs250_1 hs250_234 as hs250_all
  iDestruct (v2_merge_s250_24_8_L c.a0 b584 u250m enc392 160 h584p.1 hu250m (by omega)) with [hs250_all] as hs250P
  have hs770_m : (ptsTo (c.allocaBase 0 + 1896#64) .full (leBytes128 (word128OfBytesLE (readSlice s770 0 16) 0)) ∗
      ptsTo (c.allocaBase 0 + 1912#64) .full (leBytes128 (word128OfBytesLE (readSlice s770 16 16) 0)) ∗
      ptsTo (c.allocaBase 0 + 1928#64) .full (leBytes64 (word64OfBytesLE (readSlice s770 32 8) 0))) ⊢
      ptsTo (c.allocaBase 0 + 1896#64) .full s770 := by
    have hq := ptsToQChunks_entails (c.allocaBase 0 + 1896#64) s770 0 2 (by decide) (by omega)
    simp only [ptsToQChunks, BitVec.add_zero, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hq
    iStart as [ha [hb hc]]; iDestruct (hq) with [ha hb] as h32
    rw [leBytes64_word64_readSlice8 s770 32 (by omega)]
    iCombine h32 hc as hall
    rw [merge_pts_off (base := c.allocaBase 0) (o1 := 1896) (o2 := 1928) (n1 := 32) (n2 := 8) _ _
      (readSlice_length (by omega)) (readSlice_length (by omega)),
      readSlice_adj_append s770 0 32 8 (by omega),
      show readSlice s770 0 40 = s770 by unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq hs770_len)]]
    iExact hall
  iDestruct (hs770_m) with [h1896u h1912u h1928u] as hs770P
  v2_reclaim [h0u h8u hg24 h32 h40u hg56 h64u h72u h80u h88u h96u h104u h112u h120u h128u hg136] => hgap0
  v2_reclaim [h144u h152u] => hgap144; v2_reclaim [h168u hg176a] => hgap168
  v2_reclaim [h192 h200u] => hgap192; v2_reclaim [h216u h224u] => hgap216
  v2_reclaim [h240u] => hgap240
  v2_reclaim [hd328 hs770_src hg1272a h1304 h1312 h1320 h1328 h1336 h1344 h1352 h1360 h1368 h1376 h1384 hg1400 henc392 hg1800a] => hgap904
  set s250 := b584 ++ u250m ++ readSlice enc392 160 232
  set s360 := b856 ++ u360m ++ b888
  have hs250_len : s250.length = 0x108 := by simp [s250, h584p.1, hu250m, readSlice_length (by omega : 160 + 232 ≤ enc392.length)]
  have hs360_len : s360.length = 48 := by simp [s360, h856p.1, hu360m, h888p.1]
  set b94 := leBytes32 (BitVec.zeroExtend 32 ((readSlice (dec400.take 32) 8 1).headD 0#8))
  iApply (wp_ok_429 c.deps c.allocaBase c.pbPtr c.sretPtr _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    b94 (BitVec.ofNat 64 cap0) (leBytes32 (BitVec.zeroExtend 32 ((readSlice enc392 136 1).headD 0#8)))
    (BitVec.ofNat 64 up.capHdr) (BitVec.ofNat 64 up.capCt1) (BitVec.ofNat 64 uc.auth.rootKey.length)
    (readSlice mid376 24 328) s250 s360 s770 up.bufMk
    (PolyEncCoreHeap m.Block enc core388 ∗ up.liveHeaps ∗ PolyDecCoreHeap m.Block dec cap0 mid376)
    c.pb c.physAvail c.slotsAvail pa sa c.hab c.hsret (leBytes32_length _) (leBytes32_length _)
    (readSlice_length (by omega)) hs250_len hs360_len hs770_len hpa hsa ?_)
  · dsimp only [V2OkStageOwn, V2OkStageGaps]; iFrame!
  · rw [hres, ← sepConj_assoc]
    refine Entails.trans (AtomSep.sepConj_mono_left _
      (v2_sret_pack_enc000 m.Block c.sretPtr _ _ _ _ _ _ _ _ _ _ _ _ enc core388 pad4
        c.hsret hs250_len hs360_len hcore hpad4 rfl ?_)) ?_
    · rw [henc392_def]
      have hs250_d : s250.drop 32 = readSlice enc392 160 232 := by
        dsimp only [s250]; rw [List.drop_append, List.drop_of_length_le (by simp [h584p.1, hu250m]),
          show (b584 ++ u250m).length = 32 by simp [h584p.1, hu250m], Nat.sub_self, List.drop_zero, List.nil_append]
      have hs360_lo : s360.take 23 = readSlice enc392 137 23 := by
        dsimp only [s360]; rw [List.append_assoc, List.take_append_of_le_length (by omega)]; exact h856p.2
      have hs360_hi : (s360.drop 32).take 15 = readSlice enc392 113 15 := by
        dsimp only [s360]; rw [List.drop_append, List.drop_of_length_le (by simp [h856p.1, hu360m]),
          show (b856 ++ u360m).length = 32 by simp [h856p.1, hu360m], Nat.sub_self, List.drop_zero, List.nil_append]
        exact h888p.2
      exact v2_sretBytes008_190_of_enc392 _ enc392 s250 s360 henc392_len hs250_d hs360_lo hs360_hi
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl (v2_x28_take7_of_readSlice enc392 88 (by omega)) rfl rfl rfl
    · have hb94_0 : [b94.getD 0 0#8] = readSlice mid376 0 1 := by
        dsimp only [b94]; rw [hdec32_sl 8 1 (by decide), hrm 0 1 (by decide)]
        exact v2_leBytes32_getD0_readSlice1 mid376 0 (by omega)
      have hs250_lo' : s250.take 23 = readSlice mid376 1 23 := by
        dsimp only [s250]; rw [List.append_assoc, List.take_append_of_le_length (by omega), h584p.2]
      have hm200 : ptsTo (c.sretPtr + 0x200#64) .full
          (leBytes128 (word128OfBytesLE (leBytes64 (BitVec.ofNat 64 uc.ct1.length) ++ leBytes64 uc.epoch) 0)) =
          (ptsToU64 (c.sretPtr + 0x200#64) .full (BitVec.ofNat 64 uc.ct1.length) ∗
            ptsToU64 (c.sretPtr + 0x208#64) .full uc.epoch) := by
        rw [← h1384_q, ptsTo_leBytes64_pair, BitVec.add_assoc]; rfl
      have hm218 : ptsTo (c.sretPtr + 0x218#64) .full ([b94.getD 0 0#8] ++ s250.take 23) =
          ptsTo (c.sretPtr + 0x218#64) .full (readSlice mid376 0 24) := by
        rw [hb94_0, hs250_lo', readSlice_adj_append mid376 0 1 23 (by omega)]
      have hm378 : ptsTo (c.sretPtr + 0x378#64) .full s770 =
          (ptsTo (c.sretPtr + 0x378#64) .full (readSlice mid376 352 24) ∗
            ptsToU64 (c.sretPtr + 0x390#64) .full (BitVec.ofNat 64 dec.ptsNeeded) ∗
            ptsToU64 (c.sretPtr + 0x398#64) .full wDone) := by
        have hl24 : (readSlice mid376 352 24).length = 24 := readSlice_length (by omega)
        dsimp only [s770]; rw [ptsTo_append (by rw [hl24]; simp), hl24, ptsTo_leBytes64_pair]
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      have hm_dec_mid : (ptsTo (c.sretPtr + 0x218#64) .full (readSlice mid376 0 24) ∗
          ptsTo (c.sretPtr + 0x230#64) .full (readSlice mid376 24 328) ∗
          ptsTo (c.sretPtr + 0x378#64) .full (readSlice mid376 352 24)) =
          ptsTo (c.sretPtr + 0x218#64) .full mid376 := by
        rw [merge_pts_off (base := c.sretPtr) (o1 := 0x230) (o2 := 0x378) (n1 := 328) (n2 := 24) _ _
            (readSlice_length (by omega)) (readSlice_length (by omega)),
          readSlice_adj_append mid376 24 328 24 (by omega),
          merge_pts_off (base := c.sretPtr) (o1 := 0x218) (o2 := 0x230) (n1 := 24) (n2 := 352) _ _
            (readSlice_length (by omega)) (readSlice_length (by omega)),
          readSlice_adj_append mid376 0 24 352 (by omega),
          show readSlice mid376 0 376 = mid376 by unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq hmid)]]
      have hp_rk := pack_byteVec_hdr m (c.sretPtr + 0x190#64) uc.auth.rootKey up.capRk up.bufRk (add_ofNat_bound c.hsret (by decide)) up.rk_le up.rk63 up.rk_ne up.rk_bnd
      have hp_mk := pack_byteVec_hdr m (c.sretPtr + 0x1a8#64) uc.auth.macKey up.capMk up.bufMk (add_ofNat_bound c.hsret (by decide)) up.mk_le up.mk63 up.mk_ne up.mk_bnd
      have hp_hdr := pack_byteVec_hdr m (c.sretPtr + 0x1c0#64) uc.hdr up.capHdr up.bufHdr (add_ofNat_bound c.hsret (by decide)) up.hdr_le up.hdr63 up.hdr_ne up.hdr_bnd
      have hp_es := pack_byteVec_hdr m (c.sretPtr + 0x1d8#64) uc.es up.capEs up.bufEs (add_ofNat_bound c.hsret (by decide)) up.es_le up.es63 up.es_ne up.es_bnd
      have hp_ct1 := pack_byteVec_hdr m (c.sretPtr + 0x1f0#64) uc.ct1 up.capCt1 up.bufCt1 (add_ofNat_bound c.hsret (by decide)) up.ct_le up.ct63 up.ct_ne up.ct_bnd
      have hp_dec := pack_polyDecoder_u64Done m.Block (c.sretPtr + 0x210#64) dec cap0 mid376 (BitVec.ofNat 64 cap0) (BitVec.ofNat 64 dec.ptsNeeded) wDone (add_ofNat_bound c.hsret (by decide)) hmid rfl rfl hwDone
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hp_rk hp_mk hp_hdr hp_es hp_ct1 hp_dec
      dsimp only [StatesResultOwn, StatesOwn, UnchunkedCt1SentOwn, AuthenticatorOwn,
        Ct1SentUcParts.liveHeaps, spqrAuthApi, mkOk429Regs]
      iStart as [[hEncO [s190 [s198 [s1a0 [s1a8 [s1b0 [s1b8 [s1c0 [s1c8 [s1d0 [s1d8 [s1e0 [s1e8 [s1f0 [s1f8 [s200 [s210 [s218 [s230 s378]]]]]]]]]]]]]]]]]]]
        [[hrkB [hmkB [hhdrB [hesB hctB]]]] hcoreD]]
      rw [hm200, hm218, hm378]
      iDestruct s200 as [s200a s208a]; iDestruct s378 as [s378a [s390a s398a]]
      iCombine s218 s230 s378a as sdecMid; simp only [sepConj_assoc]; rw [hm_dec_mid]
      iDestruct (hp_rk) with [s190 s198 s1a0 hrkB] as hrkOwn
      iDestruct (hp_mk) with [s1a8 s1b0 s1b8 hmkB] as hmkOwn
      iDestruct (hp_hdr) with [s1c0 s1c8 s1d0 hhdrB] as hhdrOwn
      iDestruct (hp_es) with [s1d8 s1e0 s1e8 hesB] as hesOwn
      iDestruct (hp_ct1) with [s1f0 s1f8 s200a hctB] as hctOwn
      iDestruct (hp_dec) with [s210 sdecMid s390a s398a hcoreD] as hdecOwn
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      iSplitL []; · iPureIntro; exact c.hsret
      iFrame [hEncO hdecOwn]
      iSplitL []; · iPureIntro; exact add_ofNat_bound c.hsret (by decide)
      iFrame [hhdrOwn hesOwn hctOwn s208a]
      iSplitL []; · iPureIntro; exact add_ofNat_bound c.hsret (by decide)
      iFrame!

private theorem arm7_b344_ok (v : V1State.Chunked.Ct1Sampled) (u : V1State.Unchunked.Ct1Sent)
    (uc : Ct1Sent (spqrAuthApi F)) (up : Ct1SentUcParts m uc) (epb : PolynomialEncoder) (enc : PolyEncoder)
    (core388 pad4 enc392 dec32 : List (BitVec 8)) (dCap : BitVec 64) (pa1 sa1 : Nat)
    (hpb : c.pb.innerState = some (.ct1Sampled v))
    (huc : v.uc = some u) (hct1Res : Ct1Sent.from_pb (spqrAuthApi F) u = .ok uc)
    (henc_c : v.sendingCt1 = some epb)
    (hencRes : PolyEncoder.fromPb (pbToProtoPolyEncoder epb) = .ok (.ok enc))
    (hdecOk : match v.receivingEk with | none => True | some d => d.ptsNeeded = 0x240#32)
    (hcoreL : core388.length = 388) (hpadL : pad4.length = 4)
    (henc392_def : core388 ++ pad4 = enc392) (h32 : dec32.length = 32)
    (hpa_ge : optDecPhys c.deps v.receivingEk ≤ pa1) (hsa_ge : optDecSlots c.deps v.receivingEk ≤ sa1)
    (hpa_sub : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa1 - optDecPhys c.deps v.receivingEk)
    (hsa_sub : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa1 - optDecSlots c.deps v.receivingEk) :
    (ctx ∗ ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 0xc0 ∗ ptsTo (c.pbPtr + 0xc0#64) .full dec32 ∗
      m.Heap pa1 sa1 ∗ PolyEncCoreHeap m.Block enc core388 ∗ up.liveHeaps ∗ OptDecHeap m.Block v.receivingEk dCap dec32 ∗
      ptsToUninit c.a0 32 ∗ W0 c.a0 32 (BitVec.ofNat 64 up.capRk) ∗ U0 c.a0 40 1232 ∗ Arm7Uc1272 c.a0 uc up ∗
      U0 c.a0 1400 504 ∗ P0 c.a0 1904 enc392 ∗ U0 c.a0 2296 16 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 344 [.i64 up.bufRk, .i64 dCap, .i64 (polyEncTag64 enc), .i64 c.pbPtr,
        .i64 (BitVec.ofNat 64 up.capMk), .i64 (BitVec.ofNat 64 uc.auth.rootKey.length), .i64 c.sretPtr] := by
  v2_unfold
  iStart as [#hctx hsretU hpbLo hd32 hheap hcoreE' hlive hdecH hg0b h32u hg40 huc1272 hg1400_504 hencSrc hg2296 ha1]
  have henc392_len : enc392.length = 392 := by rw [← henc392_def]; simp [hcoreL, hpadL]
  v2_split_uo hg40, c.a0, 40, [152, 8, 704, 24, 344] => [hg40a [h192u [hg200 [h904u hg928]]]]
  v2_split_uo hg1400_504, c.a0, 1400, [8, 24, 368, 104] => [h1400u [h1408u [h1432u hg1800a]]]
  iMaterialize h904u as ⟨%u24s, %hu24s, h904⟩; iMaterialize h1408u as ⟨%u24d, %hu24d, h1408⟩
  have hspE := v2_split_enc392_24_368 (c.a0 + 1904#64) enc392 henc392_len
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hspE
  rw [hspE]; iDestruct hencSrc as [henc24 henc368]
  have hov := copy23_q16_u8_ov15 u24s (enc392.take 24) hu24s (by simp [henc392_len])
  v2_auto_ops spqrStatesFromPb_ir_344
  have h368l : (readSlice enc392 24 368).length = 368 := readSlice_length (by omega)
  v2_memcpy hctx, c.deps, (readSlice enc392 24 368), h1432u, henc368, (by rw [h368l]; rfl),
    (add_ofNat_bound c.hab0 (by decide) (by decide)), (add_ofNat_bound c.hab0 (by decide) (by decide))
  iIntros %_mc [h1432P [henc368 %_hmc]]
  v2_auto_steps; v2_term spqrStatesFromPb_ir_344
  rw [hov.2.1, hov.2.2]
  have hm1408 := v2_merge_enc392_b24_368 (c.a0 + 1408#64) u24d enc392 hu24d henc392_len
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hm1408
  iDestruct (hm1408) with [h1408 h1432P] as henc1408
  v2_reclaim [hg200 h904 hg928] => hg200_1072
  v2_reclaim [hg1800a henc24 henc368 hg2296] => hg1800_512
  cases hdec_c : v.receivingEk with
  | none =>
    dsimp only [OptDecHeap]; iDestruct hdecH as %hdNone; rw [hdNone]; wp_br_t
    v2_reclaim [hpbLo hd32] => hpbAll
    dsimp only [Arm7Uc1272]; v2_unfold
    iDestruct huc1272 as [h1272 [h1280 [h1288 [h1296 [h1304 [h1312 [h1320 [h1328 [h1336 [h1344 [h1352 [h1360 [h1368 [h1376 [h1384 h1392]]]]]]]]]]]]]]]
    v2_reclaim [h1312] => u1312; v2_reclaim [h1336] => u1336; v2_reclaim [h1360] => u1360
    v2_reclaim [h1384 h1392 h1400u] => hg1384_24
    have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.from_pb,
        hdec_c, huc, hct1Res, encoderFromPbStateDecode, henc_c, spqrPolyApi, hencRes,
        decoderFromPbStateDecode, StatesResult.ofPanic, Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map]
    simp only [hdec_c, optDecPhys, optDecSlots] at hpa_sub hsa_sub
    rw [← henc392_def]
    iMod (up.reclaimHeaps) with [hlive] as hdrop
    dsimp only [Ct1SentUcParts.dropHeaps]; iDestruct hdrop as [hrkD [hmkD [hhdrD [hesD hctD]]]]
    have hspE' := v2_polyEnc_merge_392 (c.a0 + 1408#64) core388 pad4 hcoreL hpadL
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hspE'
    rw [← hspE']; iDestruct henc1408 as [hcP hp4]
    iDestruct (extract_polySlice_from_core388 m.Block (c.a0 + 1408#64) enc core388
      (add_ofNat_bound c.hab0 (by decide)) hcoreL) with [hcP hcoreE'] as [%h16 [hpoly hidx]]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    v2_auto_ops_hi spqrStatesFromPb_ir_459
    v2_drop_glue hctx, (dropPoly16V2_fnSpecAt c.deps (c.a0 + 1408#64) (polyEncPolys enc) pa1 sa1 h16),
      hpoly, hheap, (add_ofNat_bound c.hab0 (by decide))
    iIntros ⟨%pa2, %hpa2, hpoly, hheap⟩
    v2_auto_steps; v2_term spqrStatesFromPb_ir_459
    v2_reclaim [hg0b h32u hg40a h192u hg200_1072 h1272 h1280 h1288 h1296] => hg0_1304
    v2_reclaim [hg1384_24 hpoly hidx hp4 hg1800_512] => hg1384_928
    v2_opt_dealloc_hi hctx, c.deps, up.bufRk, up.capRk, pa2, sa1, hrkD, hheap, up.rk63, up.rk_ne, spqrStatesFromPb_ir_460 => (
      v2_step_br_hi spqrStatesFromPb_ir_461
      v2_opt_dealloc_hi hctx, c.deps, up.bufMk, up.capMk, pa2, sa1, hmkD, hheap, up.mk63, up.mk_ne, spqrStatesFromPb_ir_462 => (
        v2_reclaim [hg0_1304 h1304 u1312] => hg0_1320
        iApply (arm7_err_463 c uc up pa2 sa1 ⟨herr_pb, by omega, by omega⟩); v2_frame!))
  | some d =>
    iDestruct (unpack_optDecHeap_some m d dCap dec32) with [hdecH] as ⟨%capD, %bufD, %hdP, hnest⟩
    rcases hdP with ⟨hc59, _, _, rfl, _, _, _, ht25⟩
    wp_br_false (addPState_eq_false_of_lt63 (by omega))
    have hpts240 : d.ptsNeeded = 0x240#32 := by simpa [hdec_c] using hdecOk
    v2_split_uo hg1800_512, c.a0, 1800, [56, 8, 24, 8, 400, 16] => [hg1800b [h1856u [h1864u [h1888u [h1896u hg2296b]]]]]
    iMaterialize h1864u as ⟨%u24, %hu24, h1864⟩
    v2_auto_ops spqrStatesFromPb_ir_345
    have hpkD := v2_pack_protoPolyDec_copy m (c.a0 + 1856#64) d capD bufD u24 dec32
      (add_ofNat_bound c.hab0 (by decide)) hc59 hu24 h32 ht25
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hpkD
    iDestruct (hpkD) with [h1856u h1864 h1888u hnest] as hdec1856
    v2_reclaim [hpbLo hd32] => hpbAll
    obtain ⟨decRes, hdecRes⟩ := polyDecoderFromPb_isOk (pbToProtoPolyDecoder d)
    simp only [hdec_c, optDecPhys, optDecSlots] at hpa_ge hsa_ge hpa_sub hsa_sub
    iDestruct (polyDecFromPbV2_fnSpecAt c.deps (c.a0 + 1896#64) (c.a0 + 1856#64) (pbToProtoPolyDecoder d) decRes pa1 sa1) with [#hctx] as #hcallDec
    wp_call; dsimp only [polyDecFromPbV2Spec, CallSpec.fn2_void, CallSpec.a64, AbiVal.as64]
    v2_splitL [h1896u hdec1856 hheap]
    · iSplitL []
      · iPureIntro
        exact ⟨rfl, rfl, hdecRes, add_ofNat_bound c.hab0 (by decide), add_ofNat_bound c.hab0 (by decide), hpa_ge, hsa_ge⟩
      · iFrame!
    iIntros ⟨%pa2, %sa2, %hpa2, hdecOut, h1856_40, hheap⟩
    cases decRes with
    | error errP =>
      dsimp only [PolyDecoderFromPbOutOwn]; iDestruct hdecOut as [%_hb400 [hneg1 [herrB herrRest]]]; dsimp only [ptsToU64, AtomSep.ptsToU8]
      v2_auto_steps; v2_term spqrStatesFromPb_ir_345; wp_br_t
      simp only [Nat.reduceAdd, Nat.reduceSub]
      v2_reclaim [hg0b h32u hg40a h192u hg200_1072] => hg0_1272
      v2_reclaim [hg1800b h1856_40 hneg1 herrB herrRest hg2296b] => hg1800_512b
      have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.from_pb,
          hdec_c, hpts240, ENCAPSULATION_KEY_SIZE, huc, hct1Res, encoderFromPbStateDecode, henc_c, spqrPolyApi, hencRes,
          decoderFromPbStateDecode, hdecRes, StatesResult.ofPanic, Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map]
      rw [← henc392_def]
      dsimp only [Arm7Uc1272, Ct1SentUcParts.liveHeaps]; v2_unfold
      iDestruct huc1272 as [h1272 [h1280 [h1288 [h1296 [h1304 [h1312 [h1320 [h1328 [h1336 [h1344 [h1352 [h1360 [h1368 [h1376 [h1384 h1392]]]]]]]]]]]]]]]
      iDestruct hlive as [hrkB [hmkB [hhdrB [hesB hctB]]]]
      have hencP := polyEncoderTag64_to_own m (c.a0 + 1400#64) enc core388 pad4 (add_ofNat_bound c.hab0 (by decide)) hcoreL hpadL
      have hp_rk := pack_byteVec_hdr m (c.a0 + 1272#64) uc.auth.rootKey up.capRk up.bufRk (add_ofNat_bound c.hab0 (by decide)) up.rk_le up.rk63 up.rk_ne up.rk_bnd
      have hp_mk := pack_byteVec_hdr m (c.a0 + 1296#64) uc.auth.macKey up.capMk up.bufMk (add_ofNat_bound c.hab0 (by decide)) up.mk_le up.mk63 up.mk_ne up.mk_bnd
      have hp_hdr := pack_byteVec_hdr m (c.a0 + 1320#64) uc.hdr up.capHdr up.bufHdr (add_ofNat_bound c.hab0 (by decide)) up.hdr_le up.hdr63 up.hdr_ne up.hdr_bnd
      have hp_es := pack_byteVec_hdr m (c.a0 + 1344#64) uc.es up.capEs up.bufEs (add_ofNat_bound c.hab0 (by decide)) up.es_le up.es63 up.es_ne up.es_bnd
      have hp_ct1 := pack_byteVec_hdr m (c.a0 + 1368#64) uc.ct1 up.capCt1 up.bufCt1 (add_ofNat_bound c.hab0 (by decide)) up.ct_le up.ct63 up.ct_ne up.ct_bnd
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at hencP hp_rk hp_mk hp_hdr hp_es hp_ct1
      iDestruct (hencP) with [h1400u henc1408 hcoreE'] as hencOwn
      iDestruct (hp_rk) with [h1272 h1280 h1288 hrkB] as hrkOwn
      iDestruct (hp_mk) with [h1296 h1304 h1312 hmkB] as hmkOwn
      iDestruct (hp_hdr) with [h1320 h1328 h1336 hhdrB] as hhdrOwn
      iDestruct (hp_es) with [h1344 h1352 h1360 hesB] as hesOwn
      iDestruct (hp_ct1) with [h1368 h1376 h1384 hctB] as hctOwn
      have hucOwn : (SpqrByteVecOwn m.Block (c.a0 + 1272#64) .full uc.auth.rootKey ∗
          SpqrByteVecOwn m.Block (c.a0 + 1296#64) .full uc.auth.macKey ∗ SpqrByteVecOwn m.Block (c.a0 + 1320#64) .full uc.hdr ∗
          SpqrByteVecOwn m.Block (c.a0 + 1344#64) .full uc.es ∗ SpqrByteVecOwn m.Block (c.a0 + 1368#64) .full uc.ct1 ∗
          ptsTo (c.a0 + 1392#64) .full (leBytes64 uc.epoch)) ⊢ UnchunkedCt1SentOwn m.Block (c.a0 + 1272#64) .full uc := by
        dsimp only [UnchunkedCt1SentOwn, AuthenticatorOwn, ptsToU64]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
        iStart as [a1 [a2 [a3 [a4 [a5 a6]]]]]
        iSplitL []; · iPureIntro; exact add_ofNat_bound c.hab0 (by decide)
        iFrame [a3 a4 a5 a6]; iSplitL []; · iPureIntro; exact add_ofNat_bound c.hab0 (by decide)
        iFrame!
      iDestruct (hucOwn) with [hrkOwn hmkOwn hhdrOwn hesOwn hctOwn h1392] as hucP
      v2_auto_ops_hi spqrStatesFromPb_ir_496
      v2_drop_glue hctx, (dropPolyEncV2_fnSpecAt c.deps (c.a0 + 1400#64) enc pa2 sa2), hencOwn, hheap, (add_ofNat_bound c.hab0 (by decide))
      iIntros ⟨%pa3, %hpa3, hencOwn, hheap⟩
      v2_auto_steps
      v2_drop_glue hctx, (dropCt1SentV2_fnSpecAt c.deps (c.a0 + 1272#64) uc pa3 sa2), hucP, hheap, (add_ofNat_bound c.hab0 (by decide))
      iIntros ⟨%pa4, %hpa4, hucP, hheap⟩
      v2_auto_steps; v2_term spqrStatesFromPb_ir_496; v2_jump_fast
      v2_reclaim [hg0_1272 hucP hencOwn hg1800_512b] => ha0
      v2_step_jmp_hi spqrStatesFromPb_ir_497
      iApply (arm7_err_339 c 0#64 (c.a0 + 856#64) (BitVec.ofNat 64 uc.auth.rootKey.length)
        (BitVec.ofNat 64 up.capMk) .stateDecode emp pa4 sa2 ⟨herr_pb, by omega, by omega⟩
        (by
          iStart as [_ [a [b d]]]
          iApply (pack_err_3u64_sd_p c.sretPtr _ (BitVec.ofNat 64 uc.auth.rootKey.length)
            (BitVec.ofNat 64 up.capMk) c.hsret (by simpa using bfi_zero_trunc8_v2 (c.a0 + 856#64)))
          iFrame!))
      v2_frame!
    | ok dec =>
      iDestruct (unpack_polyDecFromPb_ok m (c.a0 + 1896#64) dec) with [hdecOut] as ⟨%cap0, %mid376, %wDone, %hdecP, hcap0P, hmidP, hptsP, hdoneP, hcoreD⟩
      rcases hdecP with ⟨hcap0_63, hmid_len, hwDone⟩; dsimp only [ptsToU64]
      v2_auto_steps; v2_term spqrStatesFromPb_ir_345; wp_br_false (addPState_eq_false_of_lt63 hcap0_63)
      simp only [Nat.reduceAdd]
      have hdec400_m := v2_polyDec_merge_400 (c.a0 + 1896#64) cap0 mid376 dec.ptsNeeded wDone hmid_len
      dsimp only [ptsToU64] at hdec400_m; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hdec400_m
      iDestruct (hdec400_m) with [hcap0P hmidP hptsP hdoneP] as hdec400
      dsimp only [Arm7Uc1272]; v2_unfold
      iDestruct huc1272 as [h1272 [h1280 [h1288 [h1296 [h1304 [h1312 [h1320 [h1328 [h1336 [h1344 [h1352 [h1360 [h1368 [h1376 [h1384 h1392]]]]]]]]]]]]]]]
      v2_reclaim [hg200_1072 h1272 h1280 h1288 h1296] => hg200_1104
      v2_reclaim [h1400u] => hg1400
      v2_reclaim [hg1800b h1856_40] => hg1800_96
      have hm1384 : (ptsTo (c.a0 + 1384#64) .full (leBytes64 (BitVec.ofNat 64 uc.ct1.length)) ∗ ptsTo (c.a0 + 1392#64) .full (leBytes64 uc.epoch)) =
          ptsTo (c.a0 + 1384#64) .full (leBytes64 (BitVec.ofNat 64 uc.ct1.length) ++ leBytes64 uc.epoch) := by
        rw [ptsTo_append (by simp), leBytes64_length]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      iCombine h1384 h1392 as h1384P; rw [hm1384]
      have hres_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb =
          .ok (.ct1Sampled { uc := uc, sending_ct1 := enc, receiving_ek := dec }) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.from_pb,
          hdec_c, hpts240, ENCAPSULATION_KEY_SIZE, huc, hct1Res, encoderFromPbStateDecode, henc_c, spqrPolyApi, hencRes,
          decoderFromPbStateDecode, hdecRes, StatesResult.ofPanic, Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map]
      iApply (arm7_ok_346 c uc up cap0 enc dec core388 pad4 mid376 enc392 _ wDone pa2 sa2 hres_pb hcoreL hpadL hmid_len hwDone henc392_def rfl (by omega) (by omega))
      v2_frame!

private theorem arm7_b123_uc (hpl : SpqrStatesFromPbPlacement pl)
    (hct1 : ctx ⊢ CodeAtomLoaded ct1SentFromPbAtom pl)
    (v : V1State.Chunked.Ct1Sampled) (u : V1State.Unchunked.Ct1Sent)
    (capHdr : Nat) (encCap dCap : BitVec 64) (mid120 enc48 dec32 : List (BitVec 8))
    (hpbBnd : c.pbPtr.toNat + 0xe0 ≤ 2 ^ 64)
    (hpb : c.pb.innerState = some (.ct1Sampled v))
    (hmax : V1StateAuthMaxOk c.pb ∨ c.physAvail ≤ MAX_MALLOC_REQ)
    (hpa_ge : statesFromPbPhysNeed c.deps c.pb ≤ c.physAvail)
    (hsa_ge : statesFromPbSlotsNeed c.deps c.pb ≤ c.slotsAvail)
    (huc : v.uc = some u) (_hc63 : capHdr < 2 ^ 63)
    (hdecOk : match v.receivingEk with | none => True | some d => d.ptsNeeded = 0x240#32)
    (h120 : mid120.length = 120) (h48 : enc48.length = 48) (h32 : dec32.length = 32) :
    (ctx ∗ ptsToUninit c.sretPtr 0x3a0 ∗
      ptsToU64 c.pbPtr .full (BitVec.ofNat 64 capHdr) ∗ ptsTo (c.pbPtr + 8#64) .full mid120 ∗
      ptsTo (c.pbPtr + 0x80#64) .full (leBytes64 encCap) ∗ ptsTo (c.pbPtr + 0x88#64) .full enc48 ∗
      ptsToUninit (c.pbPtr + 0xb8#64) 8 ∗ ptsTo (c.pbPtr + 0xc0#64) .full dec32 ∗
      m.Heap c.physAvail c.slotsAvail ∗ Ct1SentPBHeap m.Block u capHdr mid120 ∗
      OptEncHeap m.Block v.sendingCt1 encCap enc48 ∗ OptDecHeap m.Block v.receivingEk dCap dec32 ∗
      ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 123 [.i64 c.pbPtr, .i64 (BitVec.ofNat 64 capHdr), .i64 dCap, .i64 c.sretPtr] := by
  v2_unfold; iStart as [#hctx hsretU hpb0 hmid120P heCap he48 hpbB8 hd32 hheap hucPBH hencH hdecH ha0 ha1]
  have hmax_u : OptAuthMaxOk u.auth ∨ c.physAvail ≤ MAX_MALLOC_REQ :=
    hmax.imp (fun h => by simpa [V1StateAuthMaxOk, hpb, huc] using h) id
  v2_split_u ha0, c.a0, [248, 8, 24, 16, 16, 16, 16, 16, 16, 1520, 128, 288] =>
    [hg0 [h248u [h256u [h280u [h296u [h312u [h328u [h344u [h360u [hg376 [h1896u hg2024]]]]]]]]]]]
  iMaterialize h256u as ⟨%d24, %hd24, h256⟩
  v2_auto_ops spqrStatesFromPb_ir_123
  v2_reclaim [hpb0 hmid120P] => hpb0_80
  have h256_eq : writeSlice (writeSlice (writeSlice d24 0 [(readSlice mid120 0 1).headD 0#8]) 1
      (leBytes128 (word128OfBytesLE (readSlice mid120 1 16) 0))) 16
      (leBytes64 (word64OfBytesLE (readSlice mid120 16 8) 0)) = readSlice mid120 0 24 := by
    rw [headD_readSlice1_eq_trunc8 mid120 (by omega), copy24_b1_q16_u8 d24 mid120 hd24 (by omega)]; rfl
  rw [h256_eq]
  have hq6 := ptsToQChunks_entails (c.allocaBase 0 + 256#64) mid120 24 6 (by decide) (by omega)
  simp only [ptsToQChunks, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hq6
  iDestruct (hq6) with [h280u h296u h312u h328u h344u h360u] as h280_96
  iCombine h256 h280_96 as h256_all
  rw [merge_pts_off (base := c.allocaBase 0) (o1 := 256) (o2 := 280) (n1 := 24) (n2 := 96) _ _
    (readSlice_length (by omega)) (readSlice_length (by omega)),
    readSlice_adj_append mid120 0 24 96 (by omega),
    show readSlice mid120 0 120 = mid120 by unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq h120)]]
  have hrUc := repack_unchunkedCt1SentPB m.Block (c.a0 + 248#64) u capHdr mid120 (add_ofNat_bound c.hab0 (by decide))
  dsimp only [ptsToU64] at hrUc; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hrUc
  iDestruct (hrUc) with [h248u h256_all hucPBH] as huc248
  have hpn_eq : statesFromPbPhysNeed c.deps c.pb = ct1SentFromPbPhysNeed c.deps u + optEncPhys c.deps v.sendingCt1 + optDecPhys c.deps v.receivingEk := by
    simp only [statesFromPbPhysNeed, hpb, huc, ct1SentFromPbPhysNeed, optCallAuthPhys]; cases u.auth <;> rfl
  have hsn_eq : statesFromPbSlotsNeed c.deps c.pb = ct1SentFromPbSlotsNeed c.deps u + optEncSlots c.deps v.sendingCt1 + optDecSlots c.deps v.receivingEk := by
    simp only [statesFromPbSlotsNeed, hpb, huc, ct1SentFromPbSlotsNeed, optCallAuthSlots]; cases u.auth <;> rfl
  iDestruct (ct1SentFromPbV2_fnSpecAt c.deps hpl hct1 (c.a0 + 1896#64) (c.a0 + 248#64) u c.physAvail c.slotsAvail hmax_u) with [#hctx] as #hcallCt1
  wp_call; dsimp only [ct1SentFromPbV2Spec, CallSpec.fn2_void, CallSpec.a64, AbiVal.as64]
  v2_splitL [h1896u huc248 hheap]
  · iSplitL []
    · iPureIntro
      exact ⟨rfl, rfl, add_ofNat_bound c.hab0 (by decide), add_ofNat_bound c.hab0 (by decide), by omega, by omega⟩
    · iFrame!
  iIntros ⟨%pa1, %sa1, %hbud1, hct1Out, h248_128, hheap⟩
  v2_reclaim [hg0 h248_128 hg376] => hg0_1896
  cases hct1_res : Ct1Sent.from_pb (spqrAuthApi F) u with
  | error e =>
    cases e with
    | panic msg => dsimp only [Ct1SentResultOwn]; iDestruct hct1Out as %hfalse; exact False.elim hfalse
    | err err =>
      dsimp only [Ct1SentResultOwn]; iDestruct hct1Out as ⟨%tail96, %_hb128, hneg1, herrOwn, hrest96⟩
      iDestruct (StatesFromPbCommon.unpack_spqrErr_3u64 ((c.a0 + 1896#64) + 8#64) err) with [herrOwn] as ⟨%w0, %w1, %w2, hw0, hw1, hw2, hwit⟩
      dsimp only [ptsToU64]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
      v2_auto_steps; v2_term spqrStatesFromPb_ir_123; wp_br_t
      have ht96 : tail96.length = 96 := _hb128.2
      v2_reclaim [hg0_1896 hneg1 hw0 hw1 hw2 hrest96 hg2024] => ha0_all
      have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err err) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.from_pb,
          huc, hct1_res, Bind.bind, Except.bind, Functor.map, Except.map]
        cases hdc : v.receivingEk with
        | none => rfl
        | some d => simp [hdc] at hdecOk; simp [hdecOk, ENCAPSULATION_KEY_SIZE]
      have hpackE : (StatesFromPbCommon.SpqrErrWitness w0 w1 w2 err ∗
          ptsTo (c.sretPtr + 8#64) .full (leBytes64 (Arm64.evalBitfield .W64 .BFM (BitVec.zeroExtend 64 (w0.truncate 32)) (w0 >>> 8#64) 56 55)) ∗
          ptsTo (c.sretPtr + 16#64) .full (leBytes64 w1) ∗ ptsTo (c.sretPtr + 24#64) .full (leBytes64 w2)) ⊢
          SpqrErrorOwn (c.sretPtr + 8#64) .full err := by
        have hp := pack_spqrErr_3u64 (c.sretPtr + 8#64) w0 w1 w2 err (add_ofNat_bound c.hsret (by decide))
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at hp
        rw [show w0 >>> 8#64 = w0 >>> 8 from rfl, bfi_lsr8_reassemble_v2 w0]; iStart as [hw [a [b d]]]; iApply (hp); iFrame!
      v2_step_br spqrStatesFromPb_ir_234
      cases henc_c : v.sendingCt1 with
      | none =>
        dsimp only [OptEncHeap]; iDestruct hencH as %heNone; rw [heNone]; wp_br_f
        v2_step_jmp spqrStatesFromPb_ir_235
        v2_reclaim [hpb0_80 heCap he48 hpbB8] => hpbLo
        iApply (arm7_drop_dec_331 c v dCap _ _ w1 w2 dec32 err (StatesFromPbCommon.SpqrErrWitness w0 w1 w2 err)
          pa1 sa1 ⟨herr_pb, by omega, by omega⟩ h32 hpackE); v2_frame!
      | some epb =>
        dsimp only [OptEncHeap]; iDestruct hencH as ⟨%capE, %hcapE, hcoreE⟩; rcases hcapE with ⟨hc63E, rfl⟩
        have hbr : Arm64.ConditionHolds .NE (AtomSep.addPState (BitVec.ofNat 64 capE) 1#64) = true := by
          have h := addPState_eq_false_of_lt63 hc63E
          simp only [Arm64.ConditionHolds] at h ⊢; revert h
          cases (AtomSep.addPState (BitVec.ofNat 64 capE) 1#64).z <;> decide
        wp_br_true hbr
        have hre := v2_repack_optPolyEnc_some m (c.pbPtr + 0x80#64) epb capE enc48 (add_ofNat_bound hpbBnd (by decide)) hc63E h48
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hre
        iDestruct (hre) with [heCap he48 hcoreE] as heOwn
        iApply (arm7_err_198 c v epb dCap _ _ w1 w2 dec32 err (StatesFromPbCommon.SpqrErrWitness w0 w1 w2 err)
          pa1 sa1 hpbBnd ⟨herr_pb, by omega, by omega⟩ h32 hpackE); v2_frame!
  | ok uc =>
    dsimp only [Ct1SentResultOwn]
    iDestruct (unpack_ct1SentUcOwn_v2 m (c.a0 + 1896#64) uc) with [hct1Out] as
      ⟨%up, h0, h8, h16, h24, h1928, h1936, h1944, h1952, h1960, h1968, h1976, h1984, h1992, h2000, h2008, h2016, hlive⟩
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    v2_auto_steps; v2_term spqrStatesFromPb_ir_123
    wp_br_false (addPState_eq_false_of_lt63 up.rk63)
    v2_reclaim [hg0_1896 h0 h8 h16 h24] => hg0_1928
    v2_split_u hg0_1928, c.a0, [1272, 8, 8, 8, 8, 16, 16, 16, 16, 16, 16, 528] =>
      [hg0a [h1272u [h1280u [h1288u [h1296u [h1304u [h1320u [h1336u [h1352u [h1368u [h1384u hg1400]]]]]]]]]]]
    have pair16 (o : Nat) (a b : BitVec 64) :
        (ptsTo (c.a0 + BitVec.ofNat 64 o) .full (leBytes64 a) ∗ ptsTo (c.a0 + BitVec.ofNat 64 (o + 8)) .full (leBytes64 b)) =
        ptsTo (c.a0 + BitVec.ofNat 64 o) .full (leBytes128 (word128OfBytesLE (leBytes64 a ++ leBytes64 b) 0)) := by
      rw [leBytes128_word128_exact _ (by simp), ptsTo_append (by simp), leBytes64_length]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add]
    iCombine h1928 h1936 as hp0; rw [pair16 1928]; iCombine h1944 h1952 as hp1; rw [pair16 1944]
    iCombine h1960 h1968 as hp2; rw [pair16 1960]; iCombine h1976 h1984 as hp3; rw [pair16 1976]
    iCombine h1992 h2000 as hp4; rw [pair16 1992]; iCombine h2008 h2016 as hp5; rw [pair16 2008]
    v2_step_br spqrStatesFromPb_ir_124
    rw [← pair16 1304, ← pair16 1320, ← pair16 1336, ← pair16 1352, ← pair16 1368, ← pair16 1384]
    iDestruct h1304u as [h1304 h1312]; iDestruct h1320u as [h1320 h1328]; iDestruct h1336u as [h1336 h1344]
    iDestruct h1352u as [h1352 h1360]; iDestruct h1368u as [h1368 h1376]; iDestruct h1384u as [h1384 h1392]
    v2_reclaim [hg1400 hp0 hp1 hp2 hp3 hp4 hp5 hg2024] => hg1400_912
    cases henc_c : v.sendingCt1 with
    | none =>
      dsimp only [OptEncHeap]; iDestruct hencH as %heNone; rw [heNone]; wp_br_t
      v2_reclaim [hpb0_80 heCap he48 hpbB8] => hpbLo
      v2_reclaim [hg0a h1272u h1280u h1288u h1296u] => hg0_1304
      v2_reclaim [h1312] => u1312; v2_reclaim [h1336] => u1336; v2_reclaim [h1360] => u1360
      v2_reclaim [h1384 h1392 hg1400_912] => hg1384_928
      have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.from_pb,
          henc_c, huc, hct1_res, encoderFromPbStateDecode, Bind.bind, Except.bind, Functor.map, Except.map]
        cases hdc : v.receivingEk with
        | none => rfl
        | some d => simp [hdc] at hdecOk; simp [hdecOk, ENCAPSULATION_KEY_SIZE]
      iMod (up.reclaimHeaps) with [hlive] as hdrop
      dsimp only [Ct1SentUcParts.dropHeaps]; iDestruct hdrop as [hrkD [hmkD [hhdrD [hesD hctD]]]]
      v2_step_br spqrStatesFromPb_ir_320
      v2_opt_dealloc hctx, c.deps, up.bufRk, up.capRk, pa1, sa1, hrkD, hheap, up.rk63, up.rk_ne, spqrStatesFromPb_ir_321 => (
        iApply (arm7_err_322 c v uc up dCap dec32 pa1 sa1 ⟨herr_pb, by omega, by omega⟩ h32)
        dsimp only [Arm7DropStack]; v2_frame!)
    | some epb =>
      dsimp only [OptEncHeap]; iDestruct hencH as ⟨%capE, %hcapE, hcoreE⟩; rcases hcapE with ⟨hc63, rfl⟩
      wp_br_false (addPState_eq_false_of_lt63 hc63)
      v2_split_u hg0a, c.a0, [32, 8, 1232] => [hg0b [h32u hg40]]
      v2_split_uo hg1400_912, c.a0, 1400, [400, 8, 24, 16, 8, 40, 400, 16] =>
        [hg1400a [h1800u [h1808u [h1832u [h1848u [hg1856 [h1896u hg2296]]]]]]]
      iMaterialize h1808u as ⟨%u24e, %hu24e, h1808⟩
      v2_auto_ops spqrStatesFromPb_ir_125
      have hpkE := v2_pack_protoPolyEnc_copy m (c.a0 + 1800#64) epb capE u24e enc48
        (add_ofNat_bound c.hab0 (by decide)) hc63 hu24e h48
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hpkE
      iDestruct (hpkE) with [h1800u h1808 h1832u h1848u hcoreE] as henc1800
      v2_reclaim [hpb0_80 heCap he48 hpbB8] => hpbLo
      obtain ⟨encRes, hencRes⟩ := polyEncoderFromPb_isOk (pbToProtoPolyEncoder epb)
      simp only [henc_c, optEncPhys, optEncSlots] at hpn_eq hsn_eq
      iDestruct (polyEncFromPbV2_fnSpecAt c.deps (c.a0 + 1896#64) (c.a0 + 1800#64) (pbToProtoPolyEncoder epb) encRes pa1 sa1) with [#hctx] as #hcallEnc
      wp_call; dsimp only [polyEncFromPbV2Spec, CallSpec.fn2_void, CallSpec.a64, AbiVal.as64]
      v2_splitL [h1896u henc1800 hheap]
      · iSplitL []
        · iPureIntro
          exact ⟨rfl, rfl, hencRes, add_ofNat_bound c.hab0 (by decide), add_ofNat_bound c.hab0 (by decide), by omega, by omega⟩
        · iFrame!
      iIntros ⟨%pa2, %sa2, %hpa2, hencOut, h1800_56, hheap⟩
      cases encRes with
      | error errP =>
        dsimp only [PolyEncoderFromPbOutOwn]; iDestruct hencOut as [%_hb400 [htag2 [herrB herrRest]]]; dsimp only [ptsToU64, AtomSep.ptsToU8]
        v2_auto_steps; v2_term spqrStatesFromPb_ir_125; wp_br_f
        simp only [Nat.reduceAdd, Nat.reduceSub]
        v2_reclaim [h1312] => u1312; v2_reclaim [h1336] => u1336; v2_reclaim [h1360] => u1360
        v2_reclaim [h1384 h1392 hg1400a h1800_56 hg1856 htag2 herrB herrRest hg2296] => hg1384_928
        have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
          simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.from_pb,
            henc_c, huc, hct1_res, encoderFromPbStateDecode, spqrPolyApi, hencRes,
            StatesResult.ofPanic, Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map]
          cases hdc : v.receivingEk with
          | none => rfl
          | some d => simp [hdc] at hdecOk; simp [hdecOk, ENCAPSULATION_KEY_SIZE]
        iMod (up.reclaimHeaps) with [hlive] as hdrop
        dsimp only [Ct1SentUcParts.dropHeaps]; iDestruct hdrop as [hrkD [hmkD [hhdrD [hesD hctD]]]]
        v2_step_br spqrStatesFromPb_ir_126
        v2_reclaim [hg0b h32u hg40 h1272u h1280u h1288u h1296u] => hg0_1304
        by_cases hc : up.capRk = 0
        · simp only [hc, ↓reduceIte]; iDestruct hrkD as _; wp_br_f
          v2_step_jmp spqrStatesFromPb_ir_127
          iApply (arm7_err_322 c v uc up dCap dec32 pa2 sa2 ⟨herr_pb, by omega, by omega⟩ h32)
          dsimp only [Arm7DropStack]; v2_frame!
        · simp only [hc, ↓reduceIte]; iDestruct hrkD as [hu hblk]
          wp_br_true (ofNat64_bne_zero_true up.rk63 hc)
          v2_auto_ops spqrStatesFromPb_ir_321
          v2_dealloc hctx, c.deps, up.bufRk, up.capRk, pa2, sa2, hu, hblk, hheap, up.rk_ne
          v2_auto_steps; v2_term spqrStatesFromPb_ir_321; v2_jump_fast
          iApply (arm7_err_322 c v uc up dCap dec32 pa2 sa2 ⟨herr_pb, by omega, by omega⟩ h32)
          dsimp only [Arm7DropStack]; v2_frame!
      | ok enc =>
        dsimp only [PolyEncoderFromPbOutOwn]
        iDestruct (unpack_polyEncoderTag64 m.Block (c.a0 + 1896#64) enc) with [hencOut] as ⟨%core388, %pad4, %heP, htagP, hcoreP, hpadP, hcoreE'⟩
        rcases heP with ⟨_, hcoreL, hpadL⟩; dsimp only [ptsToU64]
        v2_auto_steps; v2_term spqrStatesFromPb_ir_125
        wp_br_true (subPState64_ne_true_of_ne (by intro h; have hne := polyEncTag64_ne_two enc; simp [h] at hne))
        v2_reclaim [hg1400a h1800_56 hg1856 htagP] => hg1400_504
        have hmE := v2_polyEnc_merge_392 (c.a0 + 1904#64) core388 pad4 hcoreL hpadL
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hmE
        iCombine hcoreP hpadP as hencSrc; simp only [Nat.reduceAdd]; rw [hmE]
        iApply (arm7_b344_ok c v u uc up epb enc core388 pad4 (core388 ++ pad4) dec32 dCap pa2 sa2
          hpb huc hct1_res henc_c hencRes hdecOk hcoreL hpadL rfl h32
          (by omega) (by omega) (by omega) (by omega))
        dsimp only [Arm7Uc1272]; v2_frame!

end Arm7

abbrev Arm7UcPBHeap {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (opt : Option V1State.Unchunked.Ct1Sent)
    (w0 : BitVec 64) (mid120 : List (BitVec 8)) : SepProp :=
  match opt with
  | none => ⌜w0 = vecNoneNicheWord⌝
  | some u => ∃ₛ capHdr : Nat, ⌜w0 = BitVec.ofNat 64 capHdr ∧ capHdr < 2 ^ 63⌝ ∗ Ct1SentPBHeap m.Block u capHdr mid120

theorem unpack_arm7_uc_pb {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (pbPtr : BitVec 64) (opt : Option V1State.Unchunked.Ct1Sent) :
    OptUnchunkedCt1SentPBOwn m.Block pbPtr .full opt ⊢
      ∃ₛ w0 : BitVec 64, ∃ₛ mid120 : List (BitVec 8),
        ⌜w0 ≠ nicheMinus2Word ∧ 11 ≤ (w0 ^^^ 0x8000000000000000#64).toNat ∧ mid120.length = 120⌝ ∗
        ptsToU64 pbPtr .full w0 ∗ ptsTo (pbPtr + 8#64) .full mid120 ∗ Arm7UcPBHeap m opt w0 mid120 := by
  cases opt with
  | none =>
    dsimp only [OptUnchunkedCt1SentPBOwn, Arm7UcPBHeap]
    iStart as ⟨%tail, %hp, hnic, htlP⟩; rcases hp with ⟨_hb, htl⟩
    iExists vecNoneNicheWord; iExists tail
    iSplitL []; · iPureIntro; exact ⟨by decide, by decide, htl⟩
    · iFrame!
  | some u =>
    dsimp only [OptUnchunkedCt1SentPBOwn, Arm7UcPBHeap]
    iStart as huc
    iDestruct (unpack_unchunkedCt1SentPB m.Block pbPtr u) with [huc] as ⟨%capHdr, %mid120, %hp, h0, hmid, hH⟩
    rcases hp with ⟨_, hc63, h120⟩
    iExists (BitVec.ofNat 64 capHdr); iExists mid120
    have hne2 : BitVec.ofNat 64 capHdr ≠ nicheMinus2Word := by
      intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat, nicheMinus2Word] at this; omega
    have hge11 : 11 ≤ (BitVec.ofNat 64 capHdr ^^^ 0x8000000000000000#64).toNat := by
      have hbit : (BitVec.ofNat 64 capHdr ^^^ 0x8000000000000000#64).getLsbD 63 = true := by
        rw [BitVec.getLsbD_xor, show (BitVec.ofNat 64 capHdr).getLsbD 63 = false by
          simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : capHdr < 2 ^ 64)]
          exact Nat.testBit_lt_two_pow hc63]; rfl
      by_contra hlt
      have hbf := Nat.testBit_lt_two_pow (show (BitVec.ofNat 64 capHdr ^^^ 0x8000000000000000#64).toNat < 2 ^ 63 by omega)
      have hgt : (BitVec.ofNat 64 capHdr ^^^ 0x8000000000000000#64).toNat.testBit 63 = true := by simpa [BitVec.getLsbD] using hbit
      rw [hbf] at hgt; exact Bool.false_ne_true hgt
    iSplitL []; · iPureIntro; exact ⟨hne2, hge11, h120⟩
    · iFrame!; iExists capHdr; iSplitL []; · iPureIntro; exact ⟨rfl, hc63⟩
      iExact hH

/-- Top-level V2 theorem for Arm 7 (`Ct1Sampled`, entry block `B44`, untagged). -/
theorem wp_arm7_ct1Sampled {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (allocaBase : Nat → BitVec 64) (pbPtr sretPtr : BitVec 64)
    (pb : V1State) (physAvail slotsAvail : Nat)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hct1 : ctx ⊢ CodeAtomLoaded ct1SentFromPbAtom pl)
    (v : V1State.Chunked.Ct1Sampled) (w0 : BitVec 64) (mid120 : List (BitVec 8))
    (hab : AllocaBaseBoundsOk spqrStatesFromPbIR.allocas allocaBase)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hpbBnd : pbPtr.toNat + 0xe0 ≤ 2 ^ 64)
    (hpb : pb.innerState = some (.ct1Sampled v))
    (hmax : V1StateAuthMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hpa_ge : statesFromPbPhysNeed deps pb ≤ physAvail)
    (hsa_ge : statesFromPbSlotsNeed deps pb ≤ slotsAvail)
    (h120 : mid120.length = 120) :
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗
      ptsToU64 pbPtr .full w0 ∗ ptsTo (pbPtr + 8#64) .full mid120 ∗ Arm7UcPBHeap m v.uc w0 mid120 ∗
      OptPolyEncoderPBOwn m.Block (pbPtr + 0x80#64) .full v.sendingCt1 ∗
      OptPolyDecoderPBOwn m.Block (pbPtr + 0xb8#64) .full v.receivingEk ∗
      m.Heap physAvail slotsAvail ∗ ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 44 [.i64 pbPtr, .i64 w0, .i64 sretPtr] := by
  let c : StatesV2Ctx (F := F) (onExit := onExit) (pl := pl) (ctx := ctx) (m := m) :=
    ⟨deps, allocaBase, pbPtr, sretPtr, pb, physAvail, slotsAvail, hab, hsret⟩
  iStart as [#hctx hsretU hpb0 hmid120P hucH hencPB hdecPB hheap ha0 ha1]
  iDestruct (unpack_optPolyEncPB m.Block (pbPtr + 0x80#64) v.sendingCt1) with [hencPB] as ⟨%encCap, %enc48, %h48, heCap, he48, hencH⟩
  iDestruct (unpack_optPolyDecPB m.Block (pbPtr + 0xb8#64) v.receivingEk) with [hdecPB] as ⟨%dCap, %dec32, %h32, hdCap, hd32, hdecH⟩
  dsimp only [ptsToU64]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have h122 : (hdecOk : match v.receivingEk with | none => True | some d => d.ptsNeeded = 0x240#32) →
      (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗
        ptsToU64 pbPtr .full w0 ∗ ptsTo (pbPtr + 8#64) .full mid120 ∗ Arm7UcPBHeap m v.uc w0 mid120 ∗
        ptsTo (pbPtr + 0x80#64) .full (leBytes64 encCap) ∗ ptsTo (pbPtr + 0x88#64) .full enc48 ∗
        ptsToUninit (pbPtr + 0xb8#64) 8 ∗ ptsTo (pbPtr + 0xc0#64) .full dec32 ∗
        m.Heap physAvail slotsAvail ∗ OptEncHeap m.Block v.sendingCt1 encCap enc48 ∗
        OptDecHeap m.Block v.receivingEk dCap dec32 ∗ ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      c.wp 122 [.i64 w0, .i64 pbPtr, .i64 dCap, .i64 sretPtr] := by
    intro hdecOk
    iStart as [#hctx hsretU hpb0 hmid120P hucH heCap he48 hpbB8 hd32 hheap hencH hdecH ha0 ha1]
    v2_step_br spqrStatesFromPb_ir_122
    cases huc : v.uc with
    | none =>
      dsimp only [Arm7UcPBHeap, huc]; iDestruct hucH as %hw0; subst hw0; wp_br_t
      v2_step_jmp spqrStatesFromPb_ir_196
      v2_reclaim [hpb0 hmid120P] => hpb0_80
      have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.from_pb,
          huc, Bind.bind, Except.bind, Functor.map, Except.map]
        cases hdc : v.receivingEk with
        | none => rfl
        | some d => simp [hdc] at hdecOk; simp [hdecOk, ENCAPSULATION_KEY_SIZE]
      iApply (arm7_err_197 c v encCap dCap 0#64 enc48 dec32 .stateDecode physAvail slotsAvail hpbBnd
        ⟨herr_pb, Nat.sub_le _ _, Nat.sub_le _ _⟩ h48.2 h32.2
        (fun x26 x24 => pack_err_3u64_sd_p sretPtr _ x26 x24 hsret (by simpa using bfi_zero_trunc8_v2 (allocaBase 0 + 856#64))))
      v2_frame!
    | some u =>
      dsimp only [Arm7UcPBHeap]; iDestruct hucH as ⟨%capHdr, %hp, hucPBH⟩; rcases hp with ⟨hw0, hc63⟩; subst hw0
      wp_br_false (addPState_eq_false_of_lt63 hc63)
      iApply (arm7_b123_uc c hpl hct1 v u capHdr encCap dCap mid120 enc48 dec32 hpbBnd hpb hmax hpa_ge hsa_ge huc hc63 hdecOk h120 h48.2 h32.2)
      v2_frame!
  v2_step_br spqrStatesFromPb_ir_44
  v2_reclaim [hdCap] => hpbB8
  cases hdec_c : v.receivingEk with
  | none =>
    dsimp only [OptDecHeap]; iDestruct hdecH as %hdNone; rw [hdNone]; wp_br_t
    rw [hdNone] at h122
    iApply (h122 (by simp [hdec_c])); dsimp only [ptsToU64]; iFrame!; rw [hdec_c]; dsimp only [OptDecHeap]; iPureIntro; exact rfl
  | some d =>
    iDestruct (unpack_optDecHeap_some m d dCap dec32) with [hdecH] as ⟨%capD, %bufD, %hdP, hnest⟩
    rcases hdP with ⟨hc59, hleD, hneD, rfl, _, _, hpts_sl, ht25⟩
    wp_br_false (addPState_eq_false_of_lt63 (by omega))
    have h32_len : dec32.length = 32 := h32.2
    v2_step_br spqrStatesFromPb_ir_45
    have hpts_eq : word32OfBytesLE (readSlice dec32 16 4) 0 = d.ptsNeeded := by
      rw [hpts_sl]; exact AtomSep.Pure.word32OfBytesLE_leBytes32 _
    rw [hpts_eq]
    by_cases hpts240 : d.ptsNeeded = 0x240#32
    · rw [hpts240]; wp_br_t
      iDestruct (v2_pack_optDecHeap_some m d capD bufD dec32 hc59 ht25) with [hnest] as hdecH
      iApply (h122 (by simp [hdec_c, hpts240])); dsimp only [ptsToU64]; rw [hdec_c]; iFrame!
    · wp_br_false (subPState32_eq_false hpts240)
      have hptsNe : d.ptsNeeded.toNat ≠ 576 := fun h => hpts240 (BitVec.eq_of_toNat_eq (by simpa using h))
      have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .msgDecode) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Sampled.from_pb,
          hdec_c, ENCAPSULATION_KEY_SIZE, hptsNe, Bind.bind, Except.bind, Functor.map, Except.map]
      v2_step_br spqrStatesFromPb_ir_46
      cases huc : v.uc with
      | none =>
        dsimp only [Arm7UcPBHeap]; iDestruct hucH as %hw0; subst hw0; wp_br_t
        v2_step_jmp spqrStatesFromPb_ir_48
        v2_reclaim [hpb0 hmid120P] => hpb0_80
        iDestruct (v2_pack_optDecHeap_some m d capD bufD dec32 hc59 ht25) with [hnest] as hdecH
        iApply (arm7_err_197 c v encCap (BitVec.ofNat 64 capD) 2#64 enc48 dec32 .msgDecode physAvail slotsAvail hpbBnd
          ⟨herr_pb, Nat.sub_le _ _, Nat.sub_le _ _⟩ h48.2 h32.2
          (fun x26 x24 => pack_err_3u64_md_p sretPtr _ x26 x24 hsret (by simpa using bfi_two_trunc8_v2 (allocaBase 0 + 856#64))))
        rw [hdec_c]; v2_frame!
      | some u =>
        dsimp only [Arm7UcPBHeap]; iDestruct hucH as ⟨%capHdr, %hp, hucPBH⟩; rcases hp with ⟨hw0, hc63⟩; subst hw0
        wp_br_false (addPState_eq_false_of_lt63 hc63)
        have hreUc := repack_unchunkedCt1SentPB m.Block pbPtr u capHdr mid120 (by omega)
        rw [unchunkedCt1SentPB_eq_ct1SentEkRecvPB] at hreUc
        iDestruct (hreUc) with [hpb0 hmid120P hucPBH] as hucDrop
        v2_auto_ops spqrStatesFromPb_ir_47
        v2_drop_glue hctx, (dropPbCt1EkV2_fnSpecAt deps pbPtr { epoch := u.epoch, auth := u.auth, es := u.hdr, ek := u.es, ct1 := u.ct1 } physAvail slotsAvail),
          hucDrop, hheap, (by omega)
        iIntros ⟨%pa1, %hpa1, hucDrop, hheap⟩
        v2_auto_steps; v2_term spqrStatesFromPb_ir_47; v2_jump_fast
        v2_step_jmp spqrStatesFromPb_ir_48
        iDestruct (v2_pack_optDecHeap_some m d capD bufD dec32 hc59 ht25) with [hnest] as hdecH
        iApply (arm7_err_197 c v encCap (BitVec.ofNat 64 capD) 2#64 enc48 dec32 .msgDecode pa1 slotsAvail hpbBnd
          ⟨herr_pb, by dsimp only [c]; omega, Nat.sub_le _ _⟩ h48.2 h32.2
          (fun x26 x24 => pack_err_3u64_md_p sretPtr _ x26 x24 hsret (by simpa using bfi_two_trunc8_v2 (allocaBase 0 + 856#64))))
        rw [hdec_c]; v2_frame!

end LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group6
