/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.StatesFromPbV2Defs

/-!
# SPQR v1.6.0 `States::from_pb` V2 Group 5: Arm 2 (`HeaderSent`)

Proves Arm 2 (`HeaderSent`, entry block `B25`) of `States::from_pb` on `VDec.V2` + `IPM` + `ABI.V2`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group5

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Entails MachineRegs
  emp ptsTo ptsToU64 ptsToUninit
  sepConj_assoc ptsTo_append ptsTo_uninit_of_full
)
open AtomSep.Pure (readSlice readSlice_length writeSlice)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (AbiVal CallSpec)
open VDec.IR (Val AllocaBaseBoundsOk)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Error Authenticator ProtoAuthenticator PolyEncoder PolyDecoder PolynomialEncoder PolynomialDecoder
  V1State States StatesResult pbToProtoPolyEncoder pbToProtoPolyDecoder spqrPolyApi spqrAuthApi
  DECAPSULATION_KEY_SIZE CIPHERTEXT1_SIZE encoderFromPbStateDecode decoderFromPbStateDecode
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk (EkSent)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn PolyEncoderOwn PolyDecoderOwn ProtoPolyEncoderOwn
  ProtoPolyDecoderOwn SpqrErrorOwn AuthenticatorOwn ProtoAuthenticatorOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  ChunkedHeaderSentPBOwn OptUnchunkedEkSentPBOwn UnchunkedEkSentPBOwn OptProtoAuthenticatorOwn
  polyEncoderFromPb_isOk polyDecoderFromPb_isOk
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  StatesResultOwn StatesOwn ChunkedHeaderSentOwn UnchunkedEkSentOwn
  PolyEncoderFromPbOutOwn PolyDecoderFromPbOutOwn
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (
  SpqrStatesFromPbDeps OptAuthMaxOk V1StateAuthMaxOk optAllocPhysCost optAllocSlotsCost
  inlineAuthPhysCost inlineAuthSlotsCost req_le_max_of_phys_avail
  add_ofNat_bound leBytes64_length pack_byteVec_hdr
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (
  statesFromPbPhysNeed statesFromPbSlotsNeed optInlineAuthPhys optInlineAuthSlots
  optEncPhys optEncSlots optDecPhys optDecSlots
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (
  ClonedVecBuf pack_cloned_byteVec reclaim_clonedVecBuf
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (
  leBytes64_word64_readSlice8 leBytes128_word128_readSlice16
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbPack (sretBytes010_190)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (
  polyEncTag64 polyEncTag32 polyEncPolys PolyEncCoreHeap PolyDecCoreHeap ProtoPolyEncHeap
  unpack_polyEncoderTag64 extract_polySlice_from_core388
)
open LibsignalBinary.Proofs.Spqr.AutoStatesFromEngine (
  VecProps IteBuf OptEncHeap unpack_optPolyEncPB polyEncTag64_ne_two
)
open LibsignalBinary.Proofs.Spqr.AutoStatesFromDecEngine (
  OptDecHeap unpack_optPolyDecPB
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbV2Defs (
  ErrBfmPack OptAuthFlatSpec P0 Q0 SWP StatesV2Ctx U0 V2OkStageGaps V2OkStageOwn V2SretWritten W0
  addPState_eq_false_of_lt63 copy23_q16_u8_ov15 dropEkSentV2_fnSpecAt
  dropPoly16V2_fnSpecAt dropPolyEncV2_fnSpecAt dropProtoPolyEncV2_fnSpecAt iteBuf_to_uninit
  ite_emp_eq_zero ite_emp_ne_zero leBytes128_length leBytes32_length leBytes64_word64_exact
  merge_11x16_v2 mkOk429Regs mul24_shift_v2 ofNat64_beq_zero_false ofNat64_beq_zero_true
  pack_polyDecoder_from_sret_v2 polyDecFromPbV2Spec polyDecFromPbV2_fnSpecAt polyEncFromPbV2Spec
  polyEncFromPbV2_fnSpecAt polyEncoderTag64_to_own ptsTo_merge_eq readSlice_append_left
  readSlice_append_right subPState32_eq_false subPState64_ne_true_of_ne
  unpack_optDecHeap_some unpack_polyDecFromPb_ok v2_copy15_rev v2_copy23_take23
  v2_dec400_readSlice_mid v2_dec400_s100_eq v2_err_md_pack v2_err_sd_pack
  v2_flatten_byteVec24 v2_flatten_optAuth48 v2_leBytes32_getD0_readSlice1
  v2_merge_enc392_b24_368 v2_merge_s250_24_8_L v2_pack_optDecHeap_some
  v2_pack_protoPolyDec_copy v2_pack_protoPolyEnc_copy v2_polyDec_merge_400
  v2_polyEnc_merge_392 v2_repack_optPolyEnc_some v2_split_enc392_24_368
  v2_sretBytes010_190_of_enc392 v2_sret_pack_enc008 v2_stage_merge_s360
  v2_x28_take7_of_readSlice v2_x9_shl8_of_readSlice word64_readSlice_0_leBytes64
  wp_ok_429 write_u64_b1_w4_h2_b1
)
open GeneratedLean.VDec.SpqrStatesFromPbDecomp (
  spqrStatesFromPbIR spqrStatesFromPb_ir_116 spqrStatesFromPb_ir_117 spqrStatesFromPb_ir_118
  spqrStatesFromPb_ir_119 spqrStatesFromPb_ir_120 spqrStatesFromPb_ir_121 spqrStatesFromPb_ir_183
  spqrStatesFromPb_ir_184 spqrStatesFromPb_ir_185 spqrStatesFromPb_ir_186 spqrStatesFromPb_ir_187
  spqrStatesFromPb_ir_188 spqrStatesFromPb_ir_192 spqrStatesFromPb_ir_193 spqrStatesFromPb_ir_194
  spqrStatesFromPb_ir_200 spqrStatesFromPb_ir_201 spqrStatesFromPb_ir_202 spqrStatesFromPb_ir_203
  spqrStatesFromPb_ir_204 spqrStatesFromPb_ir_205 spqrStatesFromPb_ir_206 spqrStatesFromPb_ir_25
  spqrStatesFromPb_ir_26 spqrStatesFromPb_ir_27 spqrStatesFromPb_ir_28 spqrStatesFromPb_ir_29
  spqrStatesFromPb_ir_30 spqrStatesFromPb_ir_302 spqrStatesFromPb_ir_31 spqrStatesFromPb_ir_32
  spqrStatesFromPb_ir_33 spqrStatesFromPb_ir_34 spqrStatesFromPb_ir_35 spqrStatesFromPb_ir_376
  spqrStatesFromPb_ir_377 spqrStatesFromPb_ir_378 spqrStatesFromPb_ir_379 spqrStatesFromPb_ir_388
  spqrStatesFromPb_ir_389 spqrStatesFromPb_ir_390 spqrStatesFromPb_ir_391 spqrStatesFromPb_ir_392
  spqrStatesFromPb_ir_393 spqrStatesFromPb_ir_394 spqrStatesFromPb_ir_395 spqrStatesFromPb_ir_396
  spqrStatesFromPb_ir_397 spqrStatesFromPb_ir_398 spqrStatesFromPb_ir_399 spqrStatesFromPb_ir_400
  spqrStatesFromPb_ir_401 spqrStatesFromPb_ir_402 spqrStatesFromPb_ir_403 spqrStatesFromPb_ir_404
  spqrStatesFromPb_ir_405 spqrStatesFromPb_ir_406 spqrStatesFromPb_ir_407 spqrStatesFromPb_ir_408
  spqrStatesFromPb_ir_409 spqrStatesFromPb_ir_410 spqrStatesFromPb_ir_411 spqrStatesFromPb_ir_412
  spqrStatesFromPb_ir_413 spqrStatesFromPb_ir_490 spqrStatesFromPb_ir_491 spqrStatesFromPb_ir_492
  spqrStatesFromPb_ir_493 spqrStatesFromPb_ir_494 spqrStatesFromPb_ir_495 spqrStatesFromPb_ir_509
  spqrStatesFromPb_ir_510
)

/-! ## Arm 2 (`HeaderSent`, entry `B25`) -/

section Arm2

variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  (c : StatesV2Ctx (F := F) (onExit := onExit) (pl := pl) (ctx := ctx) (m := m))

private abbrev Arm2Cloned (m : MallocngIface onExit pl) (u : V1State.Unchunked.EkSent)
    (a : ProtoAuthenticator) (dstRk dstMk ptrDk : BitVec 64) (capDk : Nat) : SepProp :=
  ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗ IteBuf m ptrDk u.dk capDk

private abbrev Arm2Saved (a0 : BitVec 64) (u : V1State.Unchunked.EkSent)
    (a : ProtoAuthenticator) (dstMk ptrDk : BitVec 64) : SepProp :=
  W0 a0 152 (BitVec.ofNat 64 u.dk.length) ∗ U0 a0 160 32 ∗
  W0 a0 192 (BitVec.ofNat 64 a.rootKey.length) ∗ W0 a0 200 dstMk ∗ U0 a0 208 8 ∗ W0 a0 216 ptrDk

private abbrev Arm2UcSpec (m : MallocngIface onExit pl) (v : V1State.Chunked.HeaderSent)
    (u80 : List (BitVec 8)) (ucHeap : SepProp) : Prop :=
  match v.uc with
  | none => word64OfBytesLE (readSlice u80 0 8) 0 = vecNoneNicheWord ∧ ucHeap = emp
  | some u => ∃ (cDk : Nat) (bDk : BitVec 64) (aH : SepProp),
      VecProps bDk u.dk cDk ∧
      word64OfBytesLE (readSlice u80 0 8) 0 = BitVec.ofNat 64 cDk ∧
      word64OfBytesLE (readSlice u80 8 8) 0 = bDk ∧
      word64OfBytesLE (readSlice u80 16 8) 0 = BitVec.ofNat 64 u.dk.length ∧
      word64OfBytesLE (readSlice u80 72 8) 0 = u.epoch ∧
      OptAuthFlatSpec m u.auth (readSlice u80 24 48) aH ∧
      ucHeap = (aH ∗ IteBuf m bDk u.dk cDk)

private theorem readSlice_u80_auth (u80 : List (BitVec 8)) (o : Nat) (ho : o + 8 ≤ 48) :
    readSlice u80 (24 + o) 8 = readSlice (readSlice u80 24 48) o 8 := by
  unfold readSlice; rw [List.drop_take, List.drop_drop, List.take_take, Nat.min_eq_left (by omega)]

omit [SepPersistent ctx] in
private theorem arm2_err_194 (x23 x26 x25 : BitVec 64) (err : Error) (pa sa : Nat)
    (hok : c.errOk err pa sa) (hpack : ErrBfmPack c.sretPtr x23 x26 x25 err) :
    (ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 0xe0 ∗ m.Heap pa sa ∗
      ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 194 [.i64 x23, .i64 x26, .i64 c.sretPtr, .i64 x25] := by
  iStart as [hsretU hpb hheap ha0 ha1]
  v2_unfold
  v2_err_u64_443 c.deps, c.a0, c.pbPtr, c.sretPtr, c.pb, err, c.physAvail, c.slotsAvail, pa, sa,
    c.hsret, hok.1, hok.2.1, hok.2.2, hpack, 192, 2112, hsretU, ha0, spqrStatesFromPb_ir_194

private theorem arm2_drop_dec_187 (d : PolynomialDecoder) (dCap : BitVec 64)
    (dec32 : List (BitVec 8)) (x23 x26 x25 : BitVec 64) (err : Error) (pa sa : Nat)
    (hok : c.errOk err pa sa) (h32 : dec32.length = 32)
    (hpack : ErrBfmPack c.sretPtr x23 x26 x25 err) :
    (c.base pa sa ∗ OptDecHeap m.Block (some d) dCap dec32 ∗
      ptsToUninit c.a0 1048 ∗ P0 c.a0 1048 dec32 ∗ U0 c.a0 1080 1232 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 187 [.i64 dCap, .i64 x23, .i64 x26, .i64 c.sretPtr, .i64 x25] := by
  v2_unfold
  iStart as [[#hctx [hsretU [hpb hheap]]] hdecH hg0 hd32P hg1080 ha1]
  iDestruct (unpack_optDecHeap_some m d dCap dec32) with [hdecH] as ⟨%capD, %bufD, %hdP, hnest⟩
  rcases hdP with ⟨hc59, hleD, hneD, rfl, hd0, hd8, _, _⟩
  v2_step_br spqrStatesFromPb_ir_187
  v2_reclaim [hg0 hd32P hg1080] => ha0
  have h192 : (c.base pa sa ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗
      (if capD = 0 then emp else ptsToUninit bufD (24 * capD) ∗ m.Block bufD (24 * capD))) ⊢
      c.wp 192 [.i64 (BitVec.ofNat 64 capD), .i64 x23, .i64 x26, .i64 c.sretPtr, .i64 x25, .i64 bufD] := by
    v2_unfold
    iStart as [[#hctx [hsretU [hpb hheap]]] ha0 ha1 hbuf]
    v2_step_br spqrStatesFromPb_ir_192
    by_cases hc0 : capD = 0
    · simp only [hc0, ↓reduceIte]; iDestruct hbuf as _; wp_br_t
      iApply (arm2_err_194 c x23 x26 x25 err pa sa hok hpack); v2_frame!
    · simp only [hc0, ↓reduceIte]; iDestruct hbuf as [hu hblk]
      wp_br_false (ofNat64_beq_zero_false (by omega) hc0)
      v2_auto_ops spqrStatesFromPb_ir_193
      rw [mul24_shift_v2 capD]
      v2_dealloc hctx, c.deps, bufD, 24 * capD, pa, sa, hu, hblk, hheap, hneD
      v2_auto_steps; v2_term spqrStatesFromPb_ir_193; v2_jump_fast
      iApply (arm2_err_194 c x23 x26 x25 err pa sa hok hpack); v2_frame!
  rw [hd0, hd8]
  v2_drop_nested_loop c.deps, m, d, capD, bufD, hleD, hnest, pa, sa, spqrStatesFromPb_ir_188,
    189, 190, 191, 192,
    [.i64 (BitVec.ofNat 64 capD), .i64 x23, .i64 x26, .i64 c.sretPtr, .i64 x25, .i64 bufD],
    (ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 0xe0 ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8), h192

private theorem arm2_err_184 (v : V1State.Chunked.HeaderSent) (encCap dCap x23 x26 x25 : BitVec 64)
    (enc48 dec32 : List (BitVec 8)) (err : Error) (pa sa : Nat)
    (hok : c.errOk err pa sa) (h48 : enc48.length = 48) (h32 : dec32.length = 32)
    (hpack : ErrBfmPack c.sretPtr x23 x26 x25 err) :
    (c.base pa sa ∗ OptEncHeap m.Block v.sendingEk encCap enc48 ∗
      OptDecHeap m.Block v.receivingCt1 dCap dec32 ∗
      ptsToUninit c.a0 984 ∗ W0 c.a0 984 encCap ∗ P0 c.a0 992 enc48 ∗
      U0 c.a0 1040 8 ∗ P0 c.a0 1048 dec32 ∗ U0 c.a0 1080 1232 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 184 [.i64 dCap, .i64 x23, .i64 x26, .i64 c.sretPtr, .i64 x25] := by
  v2_unfold
  iStart as [[#hctx [hsretU [hpb hheap]]] hencH hdecH hg0 heCap he48 hg1040 hd32 hg1080 ha1]
  have h186 : ∀ pa' : Nat, pa ≤ pa' →
      (c.base pa' sa ∗ OptDecHeap m.Block v.receivingCt1 dCap dec32 ∗
        ptsToUninit c.a0 1048 ∗ P0 c.a0 1048 dec32 ∗ U0 c.a0 1080 1232 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 186 [.i64 dCap, .i64 x23, .i64 x26, .i64 c.sretPtr, .i64 x25] := by
    intro pa' hpa'
    v2_unfold
    iStart as [[#hctx [hsretU [hpb hheap]]] hdecH hg0 hd32 hg1080 ha1]
    v2_step_br spqrStatesFromPb_ir_186
    cases hdec : v.receivingCt1 with
    | none =>
      dsimp only [OptDecHeap]; iDestruct hdecH as %hdNone; rw [hdNone]; wp_br_t
      v2_reclaim [hg0 hd32 hg1080] => ha0
      iApply (arm2_err_194 c x23 x26 x25 err pa' sa ⟨hok.1, by omega, hok.2.2⟩ hpack); v2_frame!
    | some d =>
      iDestruct (unpack_optDecHeap_some m d dCap dec32) with [hdecH] as ⟨%capD, %bufD, %hdP, hnest⟩
      rcases hdP with ⟨hc59, _, _, rfl, _, _, _, ht25⟩
      wp_br_false (addPState_eq_false_of_lt63 (by omega))
      iDestruct (v2_pack_optDecHeap_some m d capD bufD dec32 hc59 ht25) with [hnest] as hdecH
      iApply (arm2_drop_dec_187 c d (BitVec.ofNat 64 capD) dec32 x23 x26 x25 err pa' sa
        ⟨hok.1, by omega, hok.2.2⟩ h32 hpack)
      v2_frame!
  v2_step_br spqrStatesFromPb_ir_184
  cases henc : v.sendingEk with
  | none =>
    dsimp only [OptEncHeap]; iDestruct hencH as %heNone; rw [heNone]; wp_br_t
    v2_reclaim [hg0 heCap he48 hg1040] => hg0_1048
    iApply (h186 pa (Nat.le_refl _)); v2_frame!
  | some epb =>
    dsimp only [OptEncHeap]
    iDestruct hencH as ⟨%capE, %hcapE, hcoreE⟩; rcases hcapE with ⟨hc63, rfl⟩
    wp_br_false (addPState_eq_false_of_lt63 hc63)
    have hre := v2_repack_optPolyEnc_some m (c.a0 + 984#64) epb capE enc48
      (add_ofNat_bound c.hab0 (by decide)) hc63 h48
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hre
    iDestruct (hre) with [heCap he48 hcoreE] as heOwn
    v2_auto_ops spqrStatesFromPb_ir_185
    v2_drop_glue hctx, (dropProtoPolyEncV2_fnSpecAt c.deps (c.a0 + 984#64) (pbToProtoPolyEncoder epb) pa sa),
      heOwn, hheap, (add_ofNat_bound c.hab0 (by decide))
    iIntros ⟨%pa', %hpa', heOwn, hheap⟩
    v2_auto_steps; v2_term spqrStatesFromPb_ir_185; v2_jump_fast
    v2_reclaim [hg0 heOwn hg1040] => hg0_1048
    iApply (h186 pa' hpa'); v2_frame!

private theorem arm2_err_406 (v : V1State.Chunked.HeaderSent) (u : V1State.Unchunked.EkSent)
    (ptrDk dCap x25 : BitVec 64) (capDk : Nat) (dec32 : List (BitVec 8)) (pa sa : Nat)
    (hok : c.errOk .stateDecode pa sa) (vdk : VecProps ptrDk u.dk capDk) (h32 : dec32.length = 32) :
    (c.base pa sa ∗ IteBuf m ptrDk u.dk capDk ∗ OptDecHeap m.Block v.receivingCt1 dCap dec32 ∗
      ptsToUninit c.a0 216 ∗ W0 c.a0 216 ptrDk ∗ U0 c.a0 224 824 ∗
      P0 c.a0 1048 dec32 ∗ U0 c.a0 1080 1232 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 406 [.i64 (BitVec.ofNat 64 capDk), .i64 dCap, .i64 c.sretPtr, .i64 x25] := by
  v2_unfold
  iStart as [[#hctx [hsretU [hpb hheap]]] hdkB hdecH hg0 h216 hg224 hd32 hg1080 ha1]
  have h408 : (c.base pa sa ∗ OptDecHeap m.Block v.receivingCt1 dCap dec32 ∗
      ptsToUninit c.a0 1048 ∗ P0 c.a0 1048 dec32 ∗ U0 c.a0 1080 1232 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 408 [.i64 dCap, .i64 (BitVec.ofNat 64 capDk), .i64 c.sretPtr, .i64 x25] := by
    v2_unfold
    iStart as [[#hctx [hsretU [hpb hheap]]] hdecH hg0 hd32 hg1080 ha1]
    v2_step_br spqrStatesFromPb_ir_408
    have hpk := v2_err_sd_pack c.sretPtr (BitVec.ofNat 64 capDk) x25 c.hsret
    cases hdec : v.receivingCt1 with
    | none =>
      dsimp only [OptDecHeap]; iDestruct hdecH as %hdNone; rw [hdNone]; wp_br_f
      v2_step_jmp spqrStatesFromPb_ir_409
      v2_reclaim [hg0 hd32 hg1080] => ha0
      iApply (arm2_err_194 c _ _ x25 .stateDecode pa sa hok hpk); v2_frame!
    | some d =>
      iDestruct (unpack_optDecHeap_some m d dCap dec32) with [hdecH] as ⟨%capD, %bufD, %hdP, hnest⟩
      rcases hdP with ⟨hc59, _, _, rfl, _, _, _, ht25⟩
      have hbr : Arm64.ConditionHolds .NE (AtomSep.addPState (BitVec.ofNat 64 capD) 1#64) = true := by
        have h := addPState_eq_false_of_lt63 (n := capD) (by omega)
        simp only [Arm64.ConditionHolds] at h ⊢; revert h
        cases (AtomSep.addPState (BitVec.ofNat 64 capD) 1#64).z <;> decide
      wp_br_true hbr
      iDestruct (v2_pack_optDecHeap_some m d capD bufD dec32 hc59 ht25) with [hnest] as hdecH
      iApply (arm2_drop_dec_187 c d (BitVec.ofNat 64 capD) dec32 _ _ x25 .stateDecode pa sa hok h32 hpk)
      v2_frame!
  v2_step_br spqrStatesFromPb_ir_406
  v2_opt_dealloc_ite hctx, c.deps, m, ptrDk, u.dk, capDk, vdk, pa, sa, hdkB, hheap, spqrStatesFromPb_ir_407 => (
    v2_reclaim [hg0 h216 hg224] => hg0_1048
    iApply (h408); v2_frame!)

private theorem arm2_b205_err (v : V1State.Chunked.HeaderSent) (u : V1State.Unchunked.EkSent)
    (ptrDk encCap dCap x26 x25 : BitVec 64) (capDk : Nat) (enc48 dec32 : List (BitVec 8))
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode))
    (vdk : VecProps ptrDk u.dk capDk) (h48 : enc48.length = 48) (h32 : dec32.length = 32) :
    (c.base c.physAvail c.slotsAvail ∗ IteBuf m ptrDk u.dk capDk ∗
      OptEncHeap m.Block v.sendingEk encCap enc48 ∗ OptDecHeap m.Block v.receivingCt1 dCap dec32 ∗
      ptsToUninit c.a0 216 ∗ W0 c.a0 216 ptrDk ∗ U0 c.a0 224 16 ∗ W0 c.a0 240 (BitVec.ofNat 64 capDk) ∗
      U0 c.a0 248 736 ∗ W0 c.a0 984 encCap ∗ P0 c.a0 992 enc48 ∗ U0 c.a0 1040 8 ∗
      P0 c.a0 1048 dec32 ∗ U0 c.a0 1080 1232 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 205 [.i64 dCap, .i64 x26, .i64 c.sretPtr, .i64 x25, .i64 c.pbPtr] := by
  v2_unfold
  iStart as [[#hctx [hsretU [hpbAll hheap]]] hdkB hencH hdecH
    hg0 h216 hg224 h240 hg248 heCap he48 hg1040 hd32 hg1080 ha1]
  iMod (iteBuf_to_uninit m ptrDk u.dk capDk vdk) with [hdkB] as hdkD
  v2_step_br spqrStatesFromPb_ir_205
  by_cases hc : capDk = 0
  · simp only [hc, ↓reduceIte]; iDestruct hdkD as _; wp_br_t
    v2_step_jmp spqrStatesFromPb_ir_302
    v2_reclaim [hg0 h216 hg224 h240 hg248] => hg0_984
    iApply (arm2_err_184 c v encCap dCap _ x26 x25 enc48 dec32 .stateDecode c.physAvail c.slotsAvail
      ⟨herr, Nat.sub_le _ _, Nat.sub_le _ _⟩ h48 h32 (v2_err_sd_pack c.sretPtr x26 x25 c.hsret))
    v2_frame!
  · simp only [hc, ↓reduceIte]; iDestruct hdkD as [hu hblk]
    wp_br_false (ofNat64_beq_zero_false vdk.hc63 hc)
    v2_split_u hg0, c.a0, [192, 8, 16] => [hg0a [h192u hg200]]
    v2_step_jmp spqrStatesFromPb_ir_206
    v2_auto_ops spqrStatesFromPb_ir_392
    v2_dealloc hctx, c.deps, ptrDk, capDk, c.physAvail, c.slotsAvail, hu, hblk, hheap, vdk.hne
    v2_auto_steps; v2_term spqrStatesFromPb_ir_392; v2_jump_fast
    v2_step_br spqrStatesFromPb_ir_393; wp_br_t
    iMaterialize ha1 as ⟨%a1bs, %ha1len, ha1⟩
    iDestruct (Entails.of_eq (show ptsTo c.a1 .full a1bs =
      ptsTo c.a1 .full (leBytes64 (word64OfBytesLE a1bs 0)) from
      congrArg _ (leBytes64_word64_exact a1bs ha1len))) with [ha1] as ha1
    v2_step_jmp spqrStatesFromPb_ir_400
    v2_reclaim [ha1] => ha1u
    v2_reclaim [hg0a h192u hg200 h216 hg224 h240 hg248] => hg0_984
    iApply (arm2_err_184 c v encCap dCap _ x26 _ enc48 dec32 .stateDecode c.physAvail c.slotsAvail
      ⟨herr, Nat.sub_le _ _, Nat.sub_le _ _⟩ h48 h32 (v2_err_sd_pack c.sretPtr x26 _ c.hsret))
    v2_frame!

private theorem arm2_ok_412 (dstRk dstMk ptrDk : BitVec 64) (capDk cap0 : Nat)
    (a : ProtoAuthenticator) (u : V1State.Unchunked.EkSent)
    (enc : PolyEncoder) (core388 pad4 : List (BitVec 8))
    (dec : PolyDecoder) (mid376 : List (BitVec 8))
    (wDone : BitVec 64) (enc392 dec400 : List (BitVec 8)) (pa sa : Nat)
    (hres : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb =
      .ok (.headerSent ⟨{ epoch := u.epoch, auth := Authenticator.fromPb a, dk := u.dk }, enc, dec⟩))
    (vdk : VecProps ptrDk u.dk capDk)
    (hcore : core388.length = 388) (hpad4 : pad4.length = 4) (hmid : mid376.length = 376)
    (hwDone : wDone.truncate 8 = if dec.isComplete then 1#8 else 0#8)
    (henc392_def : core388 ++ pad4 = enc392)
    (hdec400_def : leBytes64 (BitVec.ofNat 64 cap0) ++ mid376 ++
      leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++ leBytes64 wDone = dec400)
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa) :
    (c.base pa sa ∗ PolyEncCoreHeap m.Block enc core388 ∗ Arm2Cloned m u a dstRk dstMk ptrDk capDk ∗
      PolyDecCoreHeap m.Block dec cap0 mid376 ∗
      ptsToUninit c.a0 96 ∗ W0 c.a0 96 (polyEncTag64 enc) ∗ U0 c.a0 104 48 ∗
      Arm2Saved c.a0 u a dstMk ptrDk ∗ U0 c.a0 224 1056 ∗ W0 c.a0 1280 dstRk ∗
      U0 c.a0 1288 120 ∗ P0 c.a0 1408 enc392 ∗ U0 c.a0 1800 96 ∗
      P0 c.a0 1896 dec400 ∗ U0 c.a0 2296 16 ∗
      ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length))) ⊢
      c.wp 412 [.i64 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice enc392 0 1).headD 0#8))),
        .i64 (BitVec.ofNat 64 cap0), .i64 c.sretPtr, .i64 u.epoch, .i64 (BitVec.ofNat 64 capDk)] := by
  v2_unfold; dsimp only [Arm2Saved, W0, U0]
  iStart as [[#hctx [hsretU [hpb hheap]]] hcoreE hcloned hcoreD
    hg0 h96 hg104 [h152 [hg160 [h192 [h200 [hg208 h216]]]]]
    hg224 h1280 hg1288 henc392 hg1800 hdec400 hg2296 ha1]
  have henc392_len : enc392.length = 392 := by rw [← henc392_def]; simp [hcore, hpad4]
  have hdec400_len : dec400.length = 400 := by rw [← hdec400_def]; simp [hmid]
  v2_split_u hg0, c.a0, [8, 16, 72] => [hg0a [h8u hg24]]
  v2_split_uo hg104, c.a0, 104, [36, 4, 8] => [hg104a [h140u hg144]]
  v2_split_uo hg160, c.a0, 160, [8, 12, 4, 8] => [h160u [hg168 [h180u h184u]]]
  v2_split_uo hg224, c.a0, 224,
    [8, 8, 8, 328, 8, 24, 8, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 8, 8, 24, 8, 16, 376] =>
    [hg224a [h232u [hg240 [hs100u [hg576 [h584u [h608u [h616u [h632u [h648u [h664u [h680u [h696u
      [h712u [h728u [h744u [h760u [h776u [h792u [h808u [h824u [h840u [hg848 [h856u [h880u [h888u hg904a]]]]]]]]]]]]]]]]]]]]]]]]]]
  iMaterialize h584u as ⟨%u250lo, %hu250lo, h584⟩
  iMaterialize h608u as ⟨%u250m, %hu250m, h608⟩
  iMaterialize h856u as ⟨%u360lo, %hu360lo, h856⟩
  iMaterialize h880u as ⟨%u360m, %hu360m, h880⟩
  iMaterialize h888u as ⟨%u360hi, %hu360hi, h888⟩
  have hsp72 : ptsTo (c.a0 + 1896#64) .full dec400 =
      (ptsTo (c.a0 + 1896#64) .full (dec400.take 72) ∗
       ptsTo (c.a0 + 1968#64) .full (readSlice dec400 72 328)) := by
    have hcat : dec400.take 72 ++ readSlice dec400 72 328 = dec400 := by
      unfold readSlice
      rw [show (dec400.drop 72).take 328 = dec400.drop 72 from List.take_of_length_le (by simp [hdec400_len]),
        List.take_append_drop]
    conv_lhs => rw [← hcat, ptsTo_append (by simp [hdec400_len, readSlice_length (by omega : 72 + 328 ≤ dec400.length)])]
    rw [List.length_take, hdec400_len, Nat.min_eq_left (by decide)]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [hsp72]; iDestruct hdec400 as [hdec72 hdec_hi]
  v2_auto_ops spqrStatesFromPb_ir_412
  v2_memcpy hctx, c.deps, (readSlice dec400 72 328), hs100u, hdec_hi,
    (by simp [readSlice_length (by omega : 72 + 328 ≤ dec400.length)]),
    (add_ofNat_bound c.hab0 (by decide) (by decide)),
    (add_ofNat_bound c.hab0 (by decide) (by decide))
  iIntros %_mc [hs100P [hdec_hi %_hmc]]
  v2_auto_steps; v2_term spqrStatesFromPb_ir_412; v2_jump_fast
  v2_step_jmp spqrStatesFromPb_ir_413
  have htk : ∀ o n, o + n ≤ 72 → readSlice (dec400.take 72) o n = readSlice dec400 o n := fun o n ho => by
    unfold readSlice; rw [List.drop_take, List.take_take, Nat.min_eq_left (by omega)]
  have hsp40 : ptsTo (c.a0 + 1896#64) .full (dec400.take 72) =
      (ptsTo (c.a0 + 1896#64) .full (dec400.take 40) ∗
       ptsTo (c.a0 + 1936#64) .full ((dec400.take 72).drop 40)) := by
    have hcat : dec400.take 40 ++ (dec400.take 72).drop 40 = dec400.take 72 := by
      have h1 : (dec400.take 72).take 40 = dec400.take 40 := by rw [List.take_take]; rfl
      rw [← h1, List.take_append_drop]
    conv_lhs => rw [← hcat, ptsTo_append (by simp [hdec400_len])]
    rw [List.length_take, hdec400_len, Nat.min_eq_left (by decide)]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  rw [hsp40]; iDestruct hdec72 as [hs770 hdec_mid]
  v2_reclaim [hg0a h8u hg24 h96 hg104a] => hg0_140
  v2_reclaim [hg144 h152] => hg144_16
  v2_reclaim [h192 h200] => hg192_16
  v2_reclaim [h216 hg224a] => hg216_16
  v2_reclaim [hg904a h1280 hg1288 henc392 hg1800] => hg904_992
  v2_reclaim [hdec_mid hdec_hi hg2296] => hg1936_376
  rw [htk 8 8 (by decide), htk 40 8 (by decide), htk 49 16 (by decide), htk 24 16 (by decide),
    htk 64 8 (by decide), htk 48 1 (by decide), htk 16 8 (by decide)]
  have h584p := v2_copy23_take23 u250lo dec400 49 hu250lo (by omega)
  have h856p := v2_copy23_take23 u360lo enc392 129 hu360lo (by omega)
  have h888p := v2_copy15_rev u360hi enc392 105 hu360hi (by omega)
  set b584 := writeSlice (writeSlice u250lo 0 (leBytes128 (word128OfBytesLE (readSlice dec400 49 16) 0)))
    15 (leBytes64 (word64OfBytesLE (readSlice dec400 64 8) 0))
  set b856 := writeSlice (writeSlice u360lo 0 (leBytes128 (word128OfBytesLE (readSlice enc392 129 16) 0)))
    15 (leBytes64 (word64OfBytesLE (readSlice enc392 144 8) 0))
  set b888 := writeSlice (writeSlice u360hi 7 (leBytes64 (word64OfBytesLE (readSlice enc392 112 8) 0)))
    0 (leBytes64 (word64OfBytesLE (readSlice enc392 105 8) 0))
  set s250 := b584 ++ u250m ++ readSlice enc392 152 232
  set s360 := b856 ++ u360m ++ b888
  have hs250_l : s250.length = 264 := by
    simp [s250, h584p.1, hu250m, readSlice_length (by omega : 152 + 232 ≤ enc392.length)]
  have hs360_l : s360.length = 48 := by simp [s360, h856p.1, hu360m, h888p.1]
  iCombine h584 h608 h616u h632u as hs250_1
  iCombine h648u h664u h680u h696u as hs250_2
  iCombine h712u h728u h744u h760u as hs250_3
  iCombine h776u h792u h808u h824u h840u as hs250_4
  simp only [sepConj_assoc]
  iCombine hs250_3 hs250_4 as hs250_34
  iCombine hs250_2 hs250_34 as hs250_234
  iCombine hs250_1 hs250_234 as hs250_raw
  iDestruct (v2_merge_s250_24_8_L c.a0 b584 u250m enc392 152 h584p.1 hu250m (by omega))
    with [hs250_raw] as hs250P
  iCombine h880 h888 as hs360_b; iCombine h856 hs360_b as hs360_raw
  iDestruct (v2_stage_merge_s360 c.a0 b856 u360m b888 h856p.1 hu360m h888p.1)
    with [hs360_raw] as hs360P
  have hrm : ∀ o n, o + n ≤ 376 → readSlice dec400 (8 + o) n = readSlice mid376 o n := fun o n ho => by
    rw [← hdec400_def]; exact v2_dec400_readSlice_mid cap0 dec.ptsNeeded mid376 wDone hmid o n ho
  have hs100_eq : readSlice dec400 72 328 =
      mid376.drop 64 ++ leBytes64 (BitVec.ofNat 64 dec.ptsNeeded) ++ leBytes64 wDone := by
    rw [← hdec400_def]; exact v2_dec400_s100_eq cap0 dec.ptsNeeded mid376 wDone hmid
  have ht32_bbc : (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 ((readSlice enc392 128 1).headD 0#8))).truncate 32 =
      BitVec.zeroExtend 32 ((readSlice enc392 128 1).headD 0#8) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.truncate, BitVec.zeroExtend, hi]
  rw [ht32_bbc]; simp only [show BitVec.zeroExtend 64 4#32 = 4#64 from rfl]
  iApply (wp_ok_429 c.deps c.allocaBase c.pbPtr c.sretPtr
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (leBytes32 (BitVec.zeroExtend 32 ((readSlice dec400 48 1).headD 0#8)))
    (word64OfBytesLE (readSlice dec400 40 8) 0)
    (leBytes32 (BitVec.zeroExtend 32 ((readSlice enc392 128 1).headD 0#8)))
    (BitVec.ofNat 64 a.macKey.length) (word64OfBytesLE (readSlice dec400 8 8) 0) dstRk
    (readSlice dec400 72 328) s250 s360 (dec400.take 40) (BitVec.ofNat 64 a.macKey.length)
    (PolyEncCoreHeap m.Block enc core388 ∗ Arm2Cloned m u a dstRk dstMk ptrDk capDk ∗
      PolyDecCoreHeap m.Block dec cap0 mid376)
    c.pb c.physAvail c.slotsAvail pa sa
    c.hab c.hsret (leBytes32_length _) (leBytes32_length _) (readSlice_length (by omega))
    hs250_l hs360_l (by simp [hdec400_len]) hpa hsa ?_)
  · iSplitL []; · iExact #hctx
    iFrame [hsretU hpb hheap]
    dsimp only [V2OkStageGaps, V2OkStageOwn]
    iFrame [hg0_140 hg144_16 hg168 hg192_16 hg216_16 hg240 hg576 hg848 hg904_992 hg1936_376]
    iFrame [h140u h160u h180u h184u hg208 h232u hs100P hs250P hs360P hs770 ha1]
    iFrame [hcoreE hcloned hcoreD]
  · rw [hres, ← sepConj_assoc]
    refine Entails.trans (AtomSep.sepConj_mono_left _
      (v2_sret_pack_enc008 m.Block c.sretPtr _ _ _ _ _ _ _ _ _ _ _ _ enc core388 pad4
        c.hsret hs250_l hs360_l hcore hpad4
        (by dsimp only [mkOk429Regs]; cases h : enc.s <;> simp [polyEncTag64, polyEncTag32, h]) ?_)) ?_
    · rw [henc392_def]
      have hs250_d : s250.drop 32 = readSlice enc392 152 232 := by
        dsimp only [s250]
        rw [List.drop_append, List.drop_of_length_le (by simp [h584p.1, hu250m]),
          show (b584 ++ u250m).length = 32 by simp [h584p.1, hu250m], Nat.sub_self,
          List.drop_zero, List.nil_append]
      have hr23 : s360.take 23 = readSlice enc392 129 23 := by
        dsimp only [s360]; rw [List.append_assoc, List.take_append_of_le_length (by omega), h856p.2]
      have hr15 : readSlice s360 32 15 = readSlice enc392 105 15 := by
        dsimp only [s360]; unfold readSlice
        rw [List.drop_append, List.drop_of_length_le (by simp [h856p.1, hu360m]),
          show (b856 ++ u360m).length = 32 by simp [h856p.1, hu360m], Nat.sub_self,
          List.drop_zero, List.nil_append, h888p.2]; rfl
      exact v2_sretBytes010_190_of_enc392 _ enc392 s250 s360 henc392_len hs250_d hr23 hr15
        (v2_x9_shl8_of_readSlice enc392 (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
        (v2_x28_take7_of_readSlice enc392 80 (by omega)) rfl rfl rfl rfl
    · have hs250_t23 : s250.take 23 = readSlice mid376 41 23 := by
        dsimp only [s250]
        rw [List.append_assoc, List.take_append_of_le_length (by omega), h584p.2, hrm 41 23 (by decide)]
      have hrk := pack_cloned_byteVec m (c.sretPtr + 0x198#64) dstRk a.rootKey (add_ofNat_bound c.hsret (by decide))
      have hmk := pack_cloned_byteVec m (c.sretPtr + 0x1b0#64) dstMk a.macKey (add_ofNat_bound c.hsret (by decide))
      have hdk := pack_byteVec_hdr m (c.sretPtr + 0x1c8#64) u.dk capDk ptrDk
        (add_ofNat_bound c.hsret (by decide)) vdk.hle vdk.hc63 vdk.hne vdk.hbnd
      have hdec := pack_polyDecoder_from_sret_v2 m c.sretPtr 0x1e8 dec cap0 mid376
        (readSlice dec400 72 328) s250 (leBytes32 (BitVec.zeroExtend 32 ((readSlice dec400 48 1).headD 0#8)))
        (word64OfBytesLE (readSlice dec400 8 8) 0) (word64OfBytesLE (readSlice dec400 16 8) 0)
        (word64OfBytesLE (readSlice dec400 40 8) 0) wDone (word128OfBytesLE (readSlice dec400 24 16) 0)
        (add_ofNat_bound c.hsret (by decide)) hmid hwDone hs100_eq hs250_t23
        (by rw [hrm 0 8 (by decide), leBytes64_word64_readSlice8 mid376 0 (by omega)])
        (by rw [hrm 8 8 (by decide), leBytes64_word64_readSlice8 mid376 8 (by omega)])
        (by rw [hrm 16 16 (by decide), leBytes128_word128_readSlice16 mid376 16 (by omega)])
        (by rw [hrm 32 8 (by decide), leBytes64_word64_readSlice8 mid376 32 (by omega)])
        (by rw [hrm 40 1 (by decide)]; exact v2_leBytes32_getD0_readSlice1 mid376 40 (by omega))
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hrk hmk hdk hdec
      dsimp only [Arm2Cloned, IteBuf, StatesResultOwn, StatesOwn,
        ChunkedHeaderSentOwn, UnchunkedEkSentOwn, AuthenticatorOwn, Authenticator.fromPb, mkOk429Regs]
      iStart as [[h00 [hencOwn [h198 [h1a0 [h1a8 [h1b0 [h1b8 [h1c0 [h1c8 [h1d0 [h1d8 [h1e0
        [h1e8 [h1f0 [h1f8 [h200 [h210 [h218 [h230 h378]]]]]]]]]]]]]]]]]]] [[hrkC [hmkC hdkB]] hcoreD]]
      iDestruct (hdec) with [h1e8 h1f0 h1f8 h200 h210 h218 h230 hcoreD] as hdecOwn
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at *
      iDestruct (hrk) with [h198 h1a0 h1a8 hrkC] as hrkOwn
      iDestruct (hmk) with [h1b0 h1b8 h1c0 hmkC] as hmkOwn
      iDestruct (hdk) with [h1c8 h1d0 h1d8 hdkB] as hdkOwn
      iExists (dec400.take 40)
      iSplitL []; · iPureIntro; exact ⟨c.hsret, by simp [hdec400_len]⟩
      iFrame [h00 h378]
      iSplitL []; · iPureIntro; exact add_ofNat_bound c.hsret (by decide)
      iFrame [hencOwn hdecOwn]
      iSplitL []; · iPureIntro; exact add_ofNat_bound c.hsret (by decide)
      iFrame [hdkOwn h1e0]
      iSplitL []; · iPureIntro; exact add_ofNat_bound c.hsret (by decide)
      iFrame!

private theorem arm2_b410_enc (v : V1State.Chunked.HeaderSent) (u : V1State.Unchunked.EkSent)
    (a : ProtoAuthenticator) (dstRk dstMk ptrDk dCap : BitVec 64) (capDk : Nat)
    (epb : PolynomialEncoder) (enc : PolyEncoder) (core388 pad4 enc392 dec32 : List (BitVec 8))
    (pa1 sa1 : Nat)
    (hpb : c.pb.innerState = some (.headerSent v)) (huc : v.uc = some u)
    (hdk2400 : u.dk.length = 2400) (hau : u.auth = some a)
    (henc_c : v.sendingEk = some epb) (hencRes : PolyEncoder.fromPb (pbToProtoPolyEncoder epb) = .ok (.ok enc))
    (hdecOk : match v.receivingCt1 with | none => True | some d => d.ptsNeeded = 0x1e0#32)
    (vdk : VecProps ptrDk u.dk capDk)
    (hcoreL : core388.length = 388) (hpadL : pad4.length = 4) (henc392_def : core388 ++ pad4 = enc392)
    (h32 : dec32.length = 32)
    (hpa_ge : optDecPhys c.deps v.receivingCt1 ≤ pa1) (hsa_ge : optDecSlots c.deps v.receivingCt1 ≤ sa1)
    (hpa_sub : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa1 - optDecPhys c.deps v.receivingCt1)
    (hsa_sub : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa1 - optDecSlots c.deps v.receivingCt1) :
    (c.base pa1 sa1 ∗ PolyEncCoreHeap m.Block enc core388 ∗ Arm2Cloned m u a dstRk dstMk ptrDk capDk ∗
      OptDecHeap m.Block v.receivingCt1 dCap dec32 ∗
      ptsToUninit c.a0 152 ∗ Arm2Saved c.a0 u a dstMk ptrDk ∗ U0 c.a0 224 824 ∗
      P0 c.a0 1048 dec32 ∗ U0 c.a0 1080 192 ∗ W0 c.a0 1272 (BitVec.ofNat 64 a.rootKey.length) ∗
      W0 c.a0 1280 dstRk ∗ W0 c.a0 1288 (BitVec.ofNat 64 a.rootKey.length) ∗
      W0 c.a0 1296 (BitVec.ofNat 64 a.macKey.length) ∗ W0 c.a0 1304 dstMk ∗
      W0 c.a0 1312 (BitVec.ofNat 64 a.macKey.length) ∗ W0 c.a0 1320 (BitVec.ofNat 64 capDk) ∗
      W0 c.a0 1328 ptrDk ∗ W0 c.a0 1336 (BitVec.ofNat 64 u.dk.length) ∗ W0 c.a0 1344 u.epoch ∗
      U0 c.a0 1352 552 ∗ P0 c.a0 1904 enc392 ∗ U0 c.a0 2296 16 ∗
      ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length))) ⊢
      c.wp 410 [.i64 (polyEncTag64 enc), .i64 dCap, .i64 (BitVec.ofNat 64 capDk),
        .i64 c.sretPtr, .i64 u.epoch] := by
  dsimp only [Arm2Cloned, Arm2Saved]; v2_unfold
  iStart as [[#hctx [hsretU [hpbAll hheap]]] hcoreE' [hrkC [hmkC hdkB]] hdecH
    hg0 [h152 [hg160 [h192 [h200 [hg208 h216]]]]] hg224_824 hd32 hg1080a
    h1272u h1280 h1288u h1296u h1304u h1312u h1320u h1328u h1336u h1344u
    hg1352_552 hencSrc hg2296 ha1]
  have henc392_len : enc392.length = 392 := by rw [← henc392_def]; simp [hcoreL, hpadL]
  v2_split_u hg0, c.a0, [96, 8, 48] => [hg0a [h96u hg104]]
  v2_split_uo hg224_824, c.a0, 224, [24, 24, 776] => [hg224a [h248u hg272]]
  v2_split_uo hg1352_552, c.a0, 1352, [48, 8, 24, 368, 104] =>
    [hg1352b [h1400u [h1408u [h1432u hg1800a]]]]
  iMaterialize h248u as ⟨%u24s, %hu24s, h248⟩
  iMaterialize h1408u as ⟨%u24d, %hu24d, h1408⟩
  have hspE := v2_split_enc392_24_368 (c.a0 + 1904#64) enc392 henc392_len
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hspE
  rw [hspE]; iDestruct hencSrc as [henc24 henc368]
  have hov := copy23_q16_u8_ov15 u24s (enc392.take 24) hu24s (by simp [henc392_len])
  v2_auto_ops spqrStatesFromPb_ir_410
  have h368l : (readSlice enc392 24 368).length = 368 := readSlice_length (by omega)
  v2_memcpy hctx, c.deps, (readSlice enc392 24 368), h1432u, henc368, (by rw [h368l]; rfl),
    (add_ofNat_bound c.hab0 (by decide) (by decide)),
    (add_ofNat_bound c.hab0 (by decide) (by decide))
  iIntros %_mc [h1432P [henc368 %_hmc]]
  v2_auto_steps; v2_term spqrStatesFromPb_ir_410
  rw [hov.2.1, hov.2.2]
  have hm1408 := v2_merge_enc392_b24_368 (c.a0 + 1408#64) u24d enc392 hu24d henc392_len
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hm1408
  iDestruct (hm1408) with [h1408 h1432P] as henc1408
  v2_reclaim [hg224a h248 hg272] => hg224_824b
  v2_reclaim [hg1800a henc24 henc368 hg2296] => hg1800_512
  cases hdec_c : v.receivingCt1 with
  | none =>
    dsimp only [OptDecHeap]; iDestruct hdecH as %hdNone; rw [hdNone]; wp_br_t
    v2_reclaim [hg0a h96u hg104 h152 hg160] => hg0_192
    v2_reclaim [hg224_824b hd32 hg1080a h1272u] => hg224_1056
    v2_reclaim [h1288u h1296u h1304u h1312u h1320u h1328u h1336u h1344u hg1352b h1400u] => hg1288_120
    have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.from_pb,
        hdec_c, huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSent.from_pb,
        hdk2400, DECAPSULATION_KEY_SIZE, hau, encoderFromPbStateDecode, henc_c, spqrPolyApi,
        hencRes, decoderFromPbStateDecode, StatesResult.ofPanic, Except.mapError,
        Bind.bind, Except.bind, Functor.map, Except.map]
    simp only [hdec_c, optDecPhys, optDecSlots, Nat.sub_zero] at hpa_sub hsa_sub
    rw [← henc392_def]
    have hspE' := v2_polyEnc_merge_392 (c.a0 + 1408#64) core388 pad4 hcoreL hpadL
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hspE'
    rw [← hspE']; iDestruct henc1408 as [hcP hp4]
    iDestruct (extract_polySlice_from_core388 m.Block (c.a0 + 1408#64) enc core388
      (add_ofNat_bound c.hab0 (by decide)) hcoreL) with [hcP hcoreE'] as [%h16 [hpoly hidx]]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    v2_auto_ops_hi spqrStatesFromPb_ir_490
    v2_drop_glue hctx, (dropPoly16V2_fnSpecAt c.deps (c.a0 + 1408#64) (polyEncPolys enc) pa1 sa1 h16),
      hpoly, hheap, (add_ofNat_bound c.hab0 (by decide))
    iIntros ⟨%pa2, %hpa2, hpoly, hheap⟩
    v2_auto_steps; v2_term spqrStatesFromPb_ir_490
    v2_reclaim [hg0_192 h192] => hg0_200
    have h494 : (c.base pa2 sa1 ∗ IteBuf m ptrDk u.dk capDk ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
        c.wp 494 [.i64 (BitVec.ofNat 64 capDk), .i64 ptrDk, .i64 c.sretPtr] := by
      v2_unfold; iStart as [[#hctx [hsretU [hpb hheap]]] hdkB ha0 ha1]
      v2_step_br_hi spqrStatesFromPb_ir_494
      v2_opt_dealloc_ite_hi hctx, c.deps, m, ptrDk, u.dk, capDk, vdk, pa2, sa1, hdkB, hheap, spqrStatesFromPb_ir_495 => (
        v2_step_jmp_hi spqrStatesFromPb_ir_510
        iApply (arm2_err_194 c _ _ _ .stateDecode pa2 sa1 ⟨herr_pb, by omega, by omega⟩
          (v2_err_sd_pack c.sretPtr (BitVec.ofNat 64 capDk) _ c.hsret)); v2_frame!)
    have h492 : (c.base pa2 sa1 ∗ ClonedVecBuf m dstMk a.macKey ∗ IteBuf m ptrDk u.dk capDk ∗
        ptsToUninit c.a0 200 ∗ W0 c.a0 200 dstMk ∗ U0 c.a0 208 8 ∗ W0 c.a0 216 ptrDk ∗
        U0 c.a0 224 2088 ∗ ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length))) ⊢
        c.wp 492 [.i64 (BitVec.ofNat 64 capDk), .i64 c.sretPtr] := by
      v2_unfold; iStart as [[#hctx [hsretU [hpb hheap]]] hmkC hdkB hg0 h200 hg208 h216 hg224 ha1]
      v2_step_br_hi spqrStatesFromPb_ir_492; v2_reclaim [ha1] => ha1u
      v2_opt_dealloc_cloned_hi hctx, c.deps, m, dstMk, a.macKey, pa2, sa1, hmkC, hheap, spqrStatesFromPb_ir_493 => (
        v2_reclaim [hg0 h200 hg208 h216 hg224] => ha0; iApply (h494); v2_frame!)
    v2_opt_dealloc_cloned_hi hctx, c.deps, m, dstRk, a.rootKey, pa2, sa1, hrkC, hheap, spqrStatesFromPb_ir_491 => (
      v2_reclaim [hg224_1056 h1280 hg1288_120 hpoly hidx hp4 hg1800_512] => hg224_all
      iApply (h492); v2_frame!)
  | some d =>
    iDestruct (unpack_optDecHeap_some m d dCap dec32) with [hdecH] as ⟨%capD, %bufD, %hdP, hnest⟩
    rcases hdP with ⟨hc59, _, _, rfl, _, _, _, ht25⟩
    wp_br_false (addPState_eq_false_of_lt63 (by omega))
    rw [show readSlice (enc392.take 24) 0 1 = readSlice enc392 0 1 by
      unfold readSlice; rw [List.drop_zero, List.take_take]; rfl]
    have hpts1e0 : d.ptsNeeded = 0x1e0#32 := by simpa [hdec_c] using hdecOk
    v2_split_uo hg1800_512, c.a0, 1800, [56, 8, 24, 8, 400, 16] =>
      [hg1800b [h1856u [h1864u [h1888u [h1896u hg2296b]]]]]
    iMaterialize h1864u as ⟨%u24, %hu24, h1864⟩
    v2_auto_ops spqrStatesFromPb_ir_411
    have hpkD := v2_pack_protoPolyDec_copy m (c.a0 + 1856#64) d capD bufD u24 dec32
      (add_ofNat_bound c.hab0 (by decide)) hc59 hu24 h32 ht25
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hpkD
    iDestruct (hpkD) with [h1856u h1864 h1888u hnest] as hdec1856
    obtain ⟨decRes, hdecRes⟩ := polyDecoderFromPb_isOk (pbToProtoPolyDecoder d)
    simp only [hdec_c, optDecPhys, optDecSlots] at hpa_ge hsa_ge hpa_sub hsa_sub
    iDestruct (polyDecFromPbV2_fnSpecAt c.deps (c.a0 + 1896#64) (c.a0 + 1856#64)
      (pbToProtoPolyDecoder d) decRes pa1 sa1) with [#hctx] as #hcallDec
    wp_call; iClear hcallDec; dsimp only [polyDecFromPbV2Spec, CallSpec.fn2_void, CallSpec.a64, AbiVal.as64]
    v2_splitL [h1896u hdec1856 hheap]
    · iSplitL []
      · iPureIntro
        exact ⟨rfl, rfl, hdecRes, add_ofNat_bound c.hab0 (by decide),
          add_ofNat_bound c.hab0 (by decide), by omega, by omega⟩
      · iFrame!
    iIntros ⟨%pa2, %sa2, %hpa2, hdecOut, h1856_40, hheap⟩
    cases decRes with
    | error errP =>
      dsimp only [PolyDecoderFromPbOutOwn]
      iDestruct hdecOut as [%_hb400 [hneg1 [herrB herrRest]]]; dsimp only [ptsToU64, AtomSep.ptsToU8]
      v2_auto_steps; v2_term spqrStatesFromPb_ir_411; wp_br_t
      simp only [Nat.reduceAdd, Nat.reduceSub]
      v2_reclaim [ha1] => ha1u
      v2_reclaim [hg0a h96u hg104 h152 hg160 h192 h200 hg208 h216 hg224_824b hd32 hg1080a] => hg0_1272
      v2_reclaim [hg1800b h1856_40 hneg1 herrB herrRest hg2296b] => hg1800_512b
      have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.from_pb,
          hdec_c, hpts1e0, CIPHERTEXT1_SIZE, huc,
          CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSent.from_pb,
          hdk2400, DECAPSULATION_KEY_SIZE, hau, encoderFromPbStateDecode, henc_c, spqrPolyApi, hencRes,
          decoderFromPbStateDecode, hdecRes, StatesResult.ofPanic, Except.mapError,
          Bind.bind, Except.bind, Functor.map, Except.map]
      rw [← henc392_def]
      have hencP := polyEncoderTag64_to_own m (c.a0 + 1400#64) enc core388 pad4
        (add_ofNat_bound c.hab0 (by decide)) hcoreL hpadL
      have hrk := pack_cloned_byteVec m (c.a0 + 1272#64) dstRk a.rootKey (add_ofNat_bound c.hab0 (by decide))
      have hmk := pack_cloned_byteVec m (c.a0 + 1296#64) dstMk a.macKey (add_ofNat_bound c.hab0 (by decide))
      have hdk := pack_byteVec_hdr m (c.a0 + 1320#64) u.dk capDk ptrDk
        (add_ofNat_bound c.hab0 (by decide)) vdk.hle vdk.hc63 vdk.hne vdk.hbnd
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, ptsToU64] at hencP hrk hmk hdk
      iDestruct (hencP) with [h1400u henc1408 hcoreE'] as hencOwn
      iDestruct (hrk) with [h1272u h1280 h1288u hrkC] as hrkOwn
      iDestruct (hmk) with [h1296u h1304u h1312u hmkC] as hmkOwn
      iDestruct (hdk) with [h1320u h1328u h1336u hdkB] as hdkOwn
      set uc : EkSent (spqrAuthApi F) := { epoch := u.epoch, auth := Authenticator.fromPb a, dk := u.dk }
      have hucOwn : (SpqrByteVecOwn m.Block (c.a0 + 1272#64) .full a.rootKey ∗
          SpqrByteVecOwn m.Block (c.a0 + 1296#64) .full a.macKey ∗
          SpqrByteVecOwn m.Block (c.a0 + 1320#64) .full u.dk ∗ W0 c.a0 1344 u.epoch) ⊢
          UnchunkedEkSentOwn m.Block (c.a0 + 1272#64) .full uc := by
        dsimp only [uc, UnchunkedEkSentOwn, AuthenticatorOwn, Authenticator.fromPb, ptsToU64, W0]
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
        iStart as [a1 [a2 [a3 a4]]]
        iSplitL []; · iPureIntro; exact add_ofNat_bound c.hab0 (by decide)
        iFrame [a3 a4]
        iSplitL []; · iPureIntro; exact add_ofNat_bound c.hab0 (by decide)
        iFrame!
      iDestruct (hucOwn) with [hrkOwn hmkOwn hdkOwn h1344u] as hucP
      v2_auto_ops_hi spqrStatesFromPb_ir_509
      v2_drop_glue hctx, (dropPolyEncV2_fnSpecAt c.deps (c.a0 + 1400#64) enc pa2 sa2),
        hencOwn, hheap, (add_ofNat_bound c.hab0 (by decide))
      iIntros ⟨%pa3, %hpa3, hencOwn, hheap⟩
      v2_auto_steps
      v2_drop_glue hctx, (dropEkSentV2_fnSpecAt c.deps (c.a0 + 1272#64) uc pa3 sa2),
        hucP, hheap, (add_ofNat_bound c.hab0 (by decide))
      iIntros ⟨%pa4, %hpa4, hucP, hheap⟩
      v2_auto_steps; v2_term spqrStatesFromPb_ir_509; v2_jump_fast
      v2_reclaim [hg0_1272 hucP hg1352b hencOwn hg1800_512b] => ha0
      v2_step_jmp_hi spqrStatesFromPb_ir_510
      iApply (arm2_err_194 c _ _ _ .stateDecode pa4 sa2 ⟨herr_pb, by omega, by omega⟩
        (v2_err_sd_pack c.sretPtr (BitVec.ofNat 64 capDk) _ c.hsret)); v2_frame!
    | ok dec =>
      iDestruct (unpack_polyDecFromPb_ok m (c.a0 + 1896#64) dec) with [hdecOut] as
        ⟨%cap0, %mid376, %wDone, %hdecP, hcap0P, hmidP, hptsP, hdoneP, hcoreD⟩
      rcases hdecP with ⟨hcap0_63, hmid_len, hwDone⟩; dsimp only [ptsToU64]
      v2_auto_steps; v2_term spqrStatesFromPb_ir_411
      wp_br_false (addPState_eq_false_of_lt63 hcap0_63)
      simp only [Nat.reduceAdd]
      have hdec400_m := v2_polyDec_merge_400 (c.a0 + 1896#64) cap0 mid376 dec.ptsNeeded wDone hmid_len
      dsimp only [ptsToU64] at hdec400_m
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hdec400_m
      iDestruct (hdec400_m) with [hcap0P hmidP hptsP hdoneP] as hdec400
      v2_reclaim [hg224_824b hd32 hg1080a h1272u] => hg224_1056
      v2_reclaim [h1288u h1296u h1304u h1312u h1320u h1328u h1336u h1344u hg1352b h1400u] => hg1288_120
      v2_reclaim [hg1800b h1856_40] => hg1800_96
      have hres_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb =
          .ok (.headerSent ⟨{ epoch := u.epoch, auth := Authenticator.fromPb a, dk := u.dk }, enc, dec⟩) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.from_pb,
          hdec_c, hpts1e0, CIPHERTEXT1_SIZE, huc,
          CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSent.from_pb,
          hdk2400, DECAPSULATION_KEY_SIZE, hau, encoderFromPbStateDecode, henc_c, spqrPolyApi,
          spqrAuthApi, hencRes, decoderFromPbStateDecode, hdecRes, StatesResult.ofPanic,
          Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map]
      iApply (arm2_ok_412 c dstRk dstMk ptrDk capDk cap0 a u enc core388 pad4 dec mid376 wDone
        enc392 _ pa2 sa2 hres_pb vdk hcoreL hpadL hmid_len hwDone henc392_def rfl (by omega) (by omega))
      dsimp only [Arm2Cloned, Arm2Saved]; v2_frame!

private theorem arm2_err_401 (v : V1State.Chunked.HeaderSent) (u : V1State.Unchunked.EkSent)
    (a : ProtoAuthenticator) (dstRk dstMk ptrDk dCap x25 : BitVec 64) (capDk : Nat)
    (dec32 : List (BitVec 8)) (pa sa : Nat) (hok : c.errOk .stateDecode pa sa)
    (vdk : VecProps ptrDk u.dk capDk) (h32 : dec32.length = 32) :
    (c.base pa sa ∗ Arm2Cloned m u a dstRk dstMk ptrDk capDk ∗ OptDecHeap m.Block v.receivingCt1 dCap dec32 ∗
      ptsToUninit c.a0 200 ∗ W0 c.a0 200 dstMk ∗ U0 c.a0 208 8 ∗ W0 c.a0 216 ptrDk ∗
      U0 c.a0 224 824 ∗ P0 c.a0 1048 dec32 ∗ U0 c.a0 1080 200 ∗ W0 c.a0 1280 dstRk ∗
      U0 c.a0 1288 1024 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 401 [.i64 (BitVec.ofNat 64 a.rootKey.length), .i64 (BitVec.ofNat 64 a.macKey.length),
        .i64 (BitVec.ofNat 64 capDk), .i64 dCap, .i64 dstMk, .i64 c.sretPtr, .i64 x25] := by
  have h403 : (c.base pa sa ∗ ClonedVecBuf m dstMk a.macKey ∗ IteBuf m ptrDk u.dk capDk ∗
      OptDecHeap m.Block v.receivingCt1 dCap dec32 ∗
      ptsToUninit c.a0 216 ∗ W0 c.a0 216 ptrDk ∗ U0 c.a0 224 824 ∗ P0 c.a0 1048 dec32 ∗
      U0 c.a0 1080 1232 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 403 [.i64 (BitVec.ofNat 64 a.macKey.length), .i64 (BitVec.ofNat 64 capDk),
        .i64 dCap, .i64 dstMk, .i64 c.sretPtr, .i64 x25] := by
    v2_unfold; iStart as [[#hctx [hsretU [hpb hheap]]] hmkC hdkB hdecH hg0 h216 hg224 hd32 hg1080 ha1]
    v2_step_br spqrStatesFromPb_ir_403
    iMod (reclaim_clonedVecBuf m dstMk a.macKey) with [hmkC] as [%hmkP hmkD]
    by_cases hm0 : a.macKey.length = 0
    · iDestruct (ite_emp_eq_zero hm0) with [hmkD] as _; wp_br_true (ofNat64_beq_zero_true hm0)
      iApply (arm2_err_406 c v u ptrDk dCap x25 capDk dec32 pa sa hok vdk h32); v2_frame!
    · iDestruct (ite_emp_ne_zero hm0) with [hmkD] as [hu hblk]
      wp_br_false (ofNat64_beq_zero_false hmkP.2.2 hm0)
      v2_step_jmp spqrStatesFromPb_ir_404; v2_auto_ops spqrStatesFromPb_ir_405
      v2_dealloc hctx, c.deps, dstMk, a.macKey.length, pa, sa, hu, hblk, hheap, hmkP.1
      v2_auto_steps; v2_term spqrStatesFromPb_ir_405; v2_jump_fast
      iApply (arm2_err_406 c v u ptrDk dCap x25 capDk dec32 pa sa hok vdk h32); v2_frame!
  dsimp only [Arm2Cloned]; v2_unfold
  iStart as [[#hctx [hsretU [hpb hheap]]] [hrkC [hmkC hdkB]] hdecH hg0 h200 hg208 h216 hg224 hd32 hg1080 h1280 hg1288 ha1]
  v2_step_br spqrStatesFromPb_ir_401
  v2_opt_dealloc_cloned hctx, c.deps, m, dstRk, a.rootKey, pa, sa, hrkC, hheap, spqrStatesFromPb_ir_402 => (
    v2_reclaim [hg0 h200 hg208] => hg0_216; v2_reclaim [hg1080 h1280 hg1288] => hg1080_all
    iApply (h403); v2_frame!)

private theorem arm2_err_396 (v : V1State.Chunked.HeaderSent) (u : V1State.Unchunked.EkSent)
    (a : ProtoAuthenticator) (dstRk dstMk ptrDk dCap : BitVec 64) (capDk : Nat)
    (dec32 : List (BitVec 8)) (pa sa : Nat) (hok : c.errOk .stateDecode pa sa)
    (vdk : VecProps ptrDk u.dk capDk) (h32 : dec32.length = 32) :
    (c.base pa sa ∗ Arm2Cloned m u a dstRk dstMk ptrDk capDk ∗ OptDecHeap m.Block v.receivingCt1 dCap dec32 ∗
      ptsToUninit c.a0 192 ∗ W0 c.a0 192 (BitVec.ofNat 64 a.rootKey.length) ∗ W0 c.a0 200 dstMk ∗
      U0 c.a0 208 8 ∗ W0 c.a0 216 ptrDk ∗ U0 c.a0 224 824 ∗ P0 c.a0 1048 dec32 ∗
      U0 c.a0 1080 200 ∗ W0 c.a0 1280 dstRk ∗ U0 c.a0 1288 1024 ∗
      ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length))) ⊢
      c.wp 396 [.i64 (BitVec.ofNat 64 capDk), .i64 dCap, .i64 c.sretPtr] := by
  have h398 : (c.base pa sa ∗ ClonedVecBuf m dstMk a.macKey ∗ IteBuf m ptrDk u.dk capDk ∗
      OptDecHeap m.Block v.receivingCt1 dCap dec32 ∗
      ptsToUninit c.a0 200 ∗ W0 c.a0 200 dstMk ∗ U0 c.a0 208 8 ∗ W0 c.a0 216 ptrDk ∗
      U0 c.a0 224 824 ∗ P0 c.a0 1048 dec32 ∗ U0 c.a0 1080 1232 ∗
      ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length))) ⊢
      c.wp 398 [.i64 (BitVec.ofNat 64 capDk), .i64 dCap, .i64 c.sretPtr] := by
    v2_unfold; iStart as [[#hctx [hsretU [hpb hheap]]] hmkC hdkB hdecH hg0 h200 hg208 h216 hg224 hd32 hg1080 ha1]
    v2_step_br spqrStatesFromPb_ir_398; v2_reclaim [ha1] => ha1u
    iMod (reclaim_clonedVecBuf m dstMk a.macKey) with [hmkC] as [%hmkP hmkD]
    by_cases hm0 : a.macKey.length = 0
    · iDestruct (ite_emp_eq_zero hm0) with [hmkD] as _; wp_br_true (ofNat64_beq_zero_true hm0)
      v2_reclaim [hg0 h200 hg208] => hg0_216
      iApply (arm2_err_406 c v u ptrDk dCap _ capDk dec32 pa sa hok vdk h32); v2_frame!
    · iDestruct (ite_emp_ne_zero hm0) with [hmkD] as [hu hblk]
      wp_br_false (ofNat64_beq_zero_false hmkP.2.2 hm0)
      v2_step_jmp spqrStatesFromPb_ir_399; v2_auto_ops spqrStatesFromPb_ir_405
      v2_dealloc hctx, c.deps, dstMk, a.macKey.length, pa, sa, hu, hblk, hheap, hmkP.1
      v2_auto_steps; v2_term spqrStatesFromPb_ir_405; v2_jump_fast
      v2_reclaim [hg0 h200 hg208] => hg0_216
      iApply (arm2_err_406 c v u ptrDk dCap _ capDk dec32 pa sa hok vdk h32); v2_frame!
  dsimp only [Arm2Cloned]; v2_unfold
  iStart as [[#hctx [hsretU [hpb hheap]]] [hrkC [hmkC hdkB]] hdecH hg0 h192 h200 hg208 h216 hg224 hd32 hg1080 h1280 hg1288 ha1]
  v2_step_br spqrStatesFromPb_ir_396; v2_reclaim [hg0 h192] => hg0_200
  v2_opt_dealloc_cloned hctx, c.deps, m, dstRk, a.rootKey, pa, sa, hrkC, hheap, spqrStatesFromPb_ir_397 => (
    v2_reclaim [hg1080 h1280 hg1288] => hg1080_all
    iApply (h398); v2_frame!)

private theorem arm2_b394_main (v : V1State.Chunked.HeaderSent) (u : V1State.Unchunked.EkSent)
    (a : ProtoAuthenticator) (dstRk dstMk ptrDk encCap dCap x25 : BitVec 64) (capDk : Nat)
    (pb176 u80 enc48 dec32 : List (BitVec 8)) (pa sa : Nat)
    (hpb : c.pb.innerState = some (.headerSent v))
    (huc : v.uc = some u) (hdk2400 : u.dk.length = 2400) (hau : u.auth = some a)
    (hdecOk : match v.receivingCt1 with | none => True | some d => d.ptsNeeded = 0x1e0#32)
    (vdk : VecProps ptrDk u.dk capDk) (h80 : u80.length = 80) (h48 : enc48.length = 48) (h32 : dec32.length = 32)
    (hpb176_def : u80 ++ leBytes64 encCap ++ enc48 ++ leBytes64 dCap ++ dec32 = pb176)
    (hpa_ge : optEncPhys c.deps v.sendingEk + optDecPhys c.deps v.receivingCt1 ≤ pa)
    (hsa_ge : optEncSlots c.deps v.sendingEk + optDecSlots c.deps v.receivingCt1 ≤ sa)
    (hpa_sub : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤
      pa - (optEncPhys c.deps v.sendingEk + optDecPhys c.deps v.receivingCt1))
    (hsa_sub : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤
      sa - (optEncSlots c.deps v.sendingEk + optDecSlots c.deps v.receivingCt1)) :
    (ctx ∗ ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 8 ∗
      ptsTo (c.pbPtr + 8#64) .full pb176 ∗ ptsToUninit (c.pbPtr + 0xb8#64) 0x28 ∗ m.Heap pa sa ∗
      Arm2Cloned m u a dstRk dstMk ptrDk capDk ∗
      OptEncHeap m.Block v.sendingEk encCap enc48 ∗ OptDecHeap m.Block v.receivingCt1 dCap dec32 ∗
      ptsToUninit c.a0 152 ∗ Arm2Saved c.a0 u a dstMk ptrDk ∗
      U0 c.a0 224 16 ∗ W0 c.a0 240 (BitVec.ofNat 64 capDk) ∗ U0 c.a0 248 736 ∗
      W0 c.a0 984 encCap ∗ P0 c.a0 992 enc48 ∗ U0 c.a0 1040 8 ∗ P0 c.a0 1048 dec32 ∗
      U0 c.a0 1080 1232 ∗ ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length))) ⊢
      c.wp 394 [.i64 (dstRk >>> 8), .i64 dstRk, .i64 (BitVec.ofNat 64 a.rootKey.length), .i64 u.epoch,
        .i64 c.pbPtr, .i64 dCap, .i64 c.sretPtr, .i64 x25] := by
  v2_unfold; dsimp only [Arm2Saved, Arm2Cloned, W0, U0]
  iStart as [#hctx hsretU hpb0 hpb176P hpbHi hheap [hrkC [hmkC hdkB]] hencH hdecH hg0
    [h152 [hg160 [h192 [h200 [hg208 h216]]]]] hg224 h240 hg248 heCap he48 hg1040 hd32 hg1080 ha1]
  have h176 : pb176.length = 176 := by rw [← hpb176_def]; simp [h80, h48, h32]
  v2_split_uo hg1080, c.a0, 1080, [192, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 960] =>
    [hg1080a [h1272u [h1280u [h1288u [h1296u [h1304u [h1312u [h1320u [h1328u [h1336u [h1344u hg1352]]]]]]]]]]]
  iMaterialize h1280u as ⟨%u8rk, %hu8rk, h1280⟩
  v2_step_br spqrStatesFromPb_ir_394
  rw [write_u64_b1_w4_h2_b1 u8rk dstRk hu8rk]
  v2_reclaim [h240] => u240; v2_reclaim [heCap] => u984
  cases henc_c : v.sendingEk with
  | none =>
    dsimp only [OptEncHeap]; iDestruct hencH as %heNone; rw [heNone]; wp_br_t
    v2_reclaim [hpb0 hpb176P hpbHi] => hpbAll
    v2_reclaim [ha1] => ha1u
    v2_reclaim [hg0 h152 hg160 h192] => hg0_200
    v2_reclaim [hg224 u240 hg248 u984 he48 hg1040] => hg224_824
    v2_reclaim [hg1080a h1272u] => hg1080_200
    v2_reclaim [h1288u h1296u h1304u h1312u h1320u h1328u h1336u h1344u hg1352] => hg1288_1024
    have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.from_pb,
        henc_c, huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSent.from_pb,
        hdk2400, DECAPSULATION_KEY_SIZE, hau, encoderFromPbStateDecode,
        Bind.bind, Except.bind, Functor.map, Except.map]
      cases hdc : v.receivingCt1 with
      | none => rfl
      | some d => simp [hdc] at hdecOk; simp [hdecOk, CIPHERTEXT1_SIZE]
    iApply (arm2_err_401 c v u a dstRk dstMk ptrDk dCap x25 capDk dec32 pa sa
      ⟨herr_pb, by omega, by omega⟩ vdk h32)
    dsimp only [Arm2Cloned]; v2_frame!
  | some epb =>
    dsimp only [OptEncHeap]
    iDestruct hencH as ⟨%capE, %hcapE, hcoreE⟩; rcases hcapE with ⟨hc63, rfl⟩
    wp_br_false (addPState_eq_false_of_lt63 hc63)
    v2_split_uo hg1352, c.a0, 1352, [448, 8, 24, 16, 8, 40, 400, 16] =>
      [hg1352a [h1800u [h1808u [h1832u [h1848u [hg1856 [h1896u hg2296]]]]]]]
    iMaterialize h1808u as ⟨%u24e, %hu24e, h1808⟩
    have hr_enc (o n : Nat) (ho : o + n ≤ 48) : readSlice pb176 (88 + o) n = readSlice enc48 o n := by
      rw [← hpb176_def, List.append_assoc, List.append_assoc, List.append_assoc]
      have h88 : (u80 ++ leBytes64 (BitVec.ofNat 64 capE)).length = 88 := by simp [h80]
      rw [← List.append_assoc u80 (leBytes64 (BitVec.ofNat 64 capE)), readSlice_append_right (by omega),
        h88, show 88 + o - 88 = o by omega, readSlice_append_left (by omega)]
    v2_auto_ops spqrStatesFromPb_ir_395
    rw [hr_enc 24 16 (by decide), hr_enc 40 8 (by decide), hr_enc 1 16 (by decide), hr_enc 16 8 (by decide)]
    have hpk := v2_pack_protoPolyEnc_copy m (c.a0 + 1800#64) epb capE u24e enc48
      (add_ofNat_bound c.hab0 (by decide)) hc63 hu24e h48
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hpk
    iDestruct (hpk) with [h1800u h1808 h1832u h1848u hcoreE] as henc1800
    v2_reclaim [hpb0 hpb176P hpbHi] => hpbAll
    v2_reclaim [hg224 u240 hg248 u984 he48 hg1040] => hg224_824
    obtain ⟨encRes, hencRes⟩ := polyEncoderFromPb_isOk (pbToProtoPolyEncoder epb)
    simp only [henc_c, optEncPhys, optEncSlots] at hpa_ge hsa_ge hpa_sub hsa_sub
    iDestruct (polyEncFromPbV2_fnSpecAt c.deps (c.a0 + 1896#64) (c.a0 + 1800#64)
      (pbToProtoPolyEncoder epb) encRes pa sa) with [#hctx] as #hcallEnc
    wp_call; iClear hcallEnc; dsimp only [polyEncFromPbV2Spec, CallSpec.fn2_void, CallSpec.a64, AbiVal.as64]
    v2_splitL [h1896u henc1800 hheap]
    · iSplitL []
      · iPureIntro
        exact ⟨rfl, rfl, hencRes, add_ofNat_bound c.hab0 (by decide),
          add_ofNat_bound c.hab0 (by decide), by omega, by omega⟩
      · iFrame!
    iIntros ⟨%pa1, %sa1, %hpa1, hencOut, h1800_56, hheap⟩
    cases encRes with
    | error errP =>
      dsimp only [PolyEncoderFromPbOutOwn]
      iDestruct hencOut as [%_hb400 [htag2 [herrB herrRest]]]; dsimp only [ptsToU64, AtomSep.ptsToU8]
      v2_auto_steps; v2_term spqrStatesFromPb_ir_395; wp_br_f
      simp only [Nat.reduceAdd, Nat.reduceSub]
      v2_reclaim [hg0 h152 hg160] => hg0_192
      v2_reclaim [hg1080a h1272u] => hg1080_200
      v2_reclaim [h1288u h1296u h1304u h1312u h1320u h1328u h1336u h1344u hg1352a h1800_56 hg1856 htag2 herrB herrRest hg2296] => hg1288_1024
      have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.from_pb,
          henc_c, huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSent.from_pb,
          hdk2400, DECAPSULATION_KEY_SIZE, hau, encoderFromPbStateDecode, spqrPolyApi, hencRes,
          StatesResult.ofPanic, Except.mapError, Bind.bind, Except.bind, Functor.map, Except.map]
        cases hdc : v.receivingCt1 with
        | none => rfl
        | some d => simp [hdc] at hdecOk; simp [hdecOk, CIPHERTEXT1_SIZE]
      iApply (arm2_err_396 c v u a dstRk dstMk ptrDk dCap capDk dec32 pa1 sa1
        ⟨herr_pb, by omega, by omega⟩ vdk h32)
      dsimp only [Arm2Cloned]; v2_frame!
    | ok enc =>
      dsimp only [PolyEncoderFromPbOutOwn]
      iDestruct (unpack_polyEncoderTag64 m.Block (c.a0 + 1896#64) enc) with [hencOut] as
        ⟨%core388, %pad4, %heP, htagP, hcoreP, hpadP, hcoreE'⟩
      rcases heP with ⟨_, hcoreL, hpadL⟩; dsimp only [ptsToU64]
      v2_auto_steps; v2_term spqrStatesFromPb_ir_395
      wp_br_true (subPState64_ne_true_of_ne (by intro h; have hne := polyEncTag64_ne_two enc; simp [h] at hne))
      v2_reclaim [hg1352a h1800_56 hg1856 htagP] => hg1352_552
      have hmE := v2_polyEnc_merge_392 (c.a0 + 1904#64) core388 pad4 hcoreL hpadL
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hmE
      iCombine hcoreP hpadP as hencSrc; simp only [Nat.reduceAdd]; rw [hmE]
      iApply (arm2_b410_enc c v u a dstRk dstMk ptrDk dCap capDk epb enc core388 pad4 (core388 ++ pad4) dec32
        pa1 sa1 hpb huc hdk2400 hau henc_c hencRes hdecOk vdk hcoreL hpadL rfl h32
        (by omega) (by omega) (by omega) (by omega))
      dsimp only [Arm2Cloned, Arm2Saved]; v2_frame!

private theorem arm2_b389_free (v : V1State.Chunked.HeaderSent) (u : V1State.Unchunked.EkSent)
    (a : ProtoAuthenticator) (bRk bMk dstRk dstMk bDk encCap dCap : BitVec 64)
    (cRk cMk cDk : Nat) (pb176 u80 enc48 dec32 : List (BitVec 8)) (pa2 sa2 : Nat)
    (hpb : c.pb.innerState = some (.headerSent v)) (huc : v.uc = some u)
    (hdk2400 : u.dk.length = 2400) (hau : u.auth = some a)
    (hdecOk : match v.receivingCt1 with | none => True | some d => d.ptsNeeded = 0x1e0#32)
    (vrk : VecProps bRk a.rootKey cRk) (vmk : VecProps bMk a.macKey cMk) (vdk : VecProps bDk u.dk cDk)
    (h80 : u80.length = 80) (h48 : enc48.length = 48) (h32 : dec32.length = 32)
    (hpb176_def : u80 ++ leBytes64 encCap ++ enc48 ++ leBytes64 dCap ++ dec32 = pb176)
    (hpa_ge : optEncPhys c.deps v.sendingEk + optDecPhys c.deps v.receivingCt1 ≤ pa2)
    (hsa_ge : optEncSlots c.deps v.sendingEk + optDecSlots c.deps v.receivingCt1 ≤ sa2)
    (hpa_sub : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa2 - (optEncPhys c.deps v.sendingEk + optDecPhys c.deps v.receivingCt1))
    (hsa_sub : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa2 - (optEncSlots c.deps v.sendingEk + optDecSlots c.deps v.receivingCt1)) :
    (ctx ∗ ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 8 ∗ ptsTo (c.pbPtr + 8#64) .full pb176 ∗
      ptsToUninit (c.pbPtr + 0xb8#64) 0x28 ∗ m.Heap pa2 sa2 ∗
      Arm2Cloned m u a dstRk dstMk bDk cDk ∗ IteBuf m bRk a.rootKey cRk ∗ IteBuf m bMk a.macKey cMk ∗
      OptEncHeap m.Block v.sendingEk encCap enc48 ∗ OptDecHeap m.Block v.receivingCt1 dCap dec32 ∗
      ptsToUninit c.a0 152 ∗ Arm2Saved c.a0 u a dstMk bDk ∗ U0 c.a0 224 8 ∗ W0 c.a0 232 bRk ∗
      W0 c.a0 240 (BitVec.ofNat 64 cDk) ∗ U0 c.a0 248 736 ∗ W0 c.a0 984 encCap ∗ P0 c.a0 992 enc48 ∗
      U0 c.a0 1040 8 ∗ P0 c.a0 1048 dec32 ∗ U0 c.a0 1080 1232 ∗
      ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length))) ⊢
      c.wp 389 [.i64 (BitVec.ofNat 64 cRk), .i64 dstRk, .i64 (BitVec.ofNat 64 cMk), .i64 bMk,
        .i64 u.epoch, .i64 c.pbPtr, .i64 dCap, .i64 c.sretPtr] := by
  have h391 : (ctx ∗ ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 8 ∗ ptsTo (c.pbPtr + 8#64) .full pb176 ∗
      ptsToUninit (c.pbPtr + 0xb8#64) 0x28 ∗ m.Heap pa2 sa2 ∗
      Arm2Cloned m u a dstRk dstMk bDk cDk ∗ IteBuf m bMk a.macKey cMk ∗
      OptEncHeap m.Block v.sendingEk encCap enc48 ∗ OptDecHeap m.Block v.receivingCt1 dCap dec32 ∗
      ptsToUninit c.a0 152 ∗ Arm2Saved c.a0 u a dstMk bDk ∗ U0 c.a0 224 16 ∗
      W0 c.a0 240 (BitVec.ofNat 64 cDk) ∗ U0 c.a0 248 736 ∗ W0 c.a0 984 encCap ∗ P0 c.a0 992 enc48 ∗
      U0 c.a0 1040 8 ∗ P0 c.a0 1048 dec32 ∗ U0 c.a0 1080 1232 ∗
      ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length))) ⊢
      c.wp 391 [.i64 dstRk, .i64 (BitVec.ofNat 64 cMk), .i64 bMk,
        .i64 u.epoch, .i64 c.pbPtr, .i64 dCap, .i64 c.sretPtr] := by
    dsimp only [Arm2Cloned, Arm2Saved]; v2_unfold
    iStart as [#hctx hsretU hpb0 hpb176P hpbHi hheap [hrkC [hmkC hdkB]] hmkB hencH hdecH
      hg0 [h152 [hg160 [h192 [h200 [hg208 h216]]]]] hg224 h240 hg248 heCap he48 hg1040 hd32 hg1080 ha1]
    v2_step_br spqrStatesFromPb_ir_391
    v2_opt_dealloc_ite hctx, c.deps, m, bMk, a.macKey, cMk, vmk, pa2, sa2, hmkB, hheap, spqrStatesFromPb_ir_392 => (
      v2_step_br spqrStatesFromPb_ir_393
      wp_br_false (addPState_eq_false_of_lt63 (by have := vrk.hle; have := vrk.hc63; omega))
      iApply (arm2_b394_main c v u a dstRk dstMk bDk encCap dCap bMk cDk pb176 u80 enc48 dec32
        pa2 sa2 hpb huc hdk2400 hau hdecOk vdk h80 h48 h32 hpb176_def hpa_ge hsa_ge hpa_sub hsa_sub)
      dsimp only [Arm2Cloned, Arm2Saved]; v2_frame!)
  dsimp only [Arm2Cloned, Arm2Saved]; v2_unfold
  iStart as [#hctx hsretU hpb0 hpb176P hpbHi hheap [hrkC [hmkC hdkB]] hrkB hmkB hencH hdecH
    hg0 [h152 [hg160 [h192 [h200 [hg208 h216]]]]] hg224a h232 h240 hg248 heCap he48 hg1040 hd32 hg1080 ha1]
  v2_step_br spqrStatesFromPb_ir_389
  v2_reclaim [hg224a h232] => hg224_16
  v2_opt_dealloc_ite hctx, c.deps, m, bRk, a.rootKey, cRk, vrk, pa2, sa2, hrkB, hheap, spqrStatesFromPb_ir_390 => (
    iApply (h391); dsimp only [Arm2Cloned, Arm2Saved]; v2_frame!)

private theorem arm2_b119_clone (v : V1State.Chunked.HeaderSent) (u : V1State.Unchunked.EkSent)
    (a : ProtoAuthenticator) (bRk bMk bDk encCap dCap : BitVec 64)
    (cRk cMk cDk : Nat) (pb176 u80 enc48 dec32 : List (BitVec 8))
    (hpb : c.pb.innerState = some (.headerSent v))
    (hmax : V1StateAuthMaxOk c.pb ∨ c.physAvail ≤ MAX_MALLOC_REQ)
    (hpa_ge : statesFromPbPhysNeed c.deps c.pb ≤ c.physAvail)
    (hsa_ge : statesFromPbSlotsNeed c.deps c.pb ≤ c.slotsAvail)
    (huc : v.uc = some u) (hdk2400 : u.dk.length = 2400) (hau : u.auth = some a)
    (hdecOk : match v.receivingCt1 with | none => True | some d => d.ptsNeeded = 0x1e0#32)
    (vrk : VecProps bRk a.rootKey cRk) (vmk : VecProps bMk a.macKey cMk) (vdk : VecProps bDk u.dk cDk)
    (h80 : u80.length = 80) (h48 : enc48.length = 48) (h32 : dec32.length = 32)
    (hpb176_def : u80 ++ leBytes64 encCap ++ enc48 ++ leBytes64 dCap ++ dec32 = pb176)
    (hlRk : word64OfBytesLE (readSlice (readSlice u80 24 48) 16 8) 0 = BitVec.ofNat 64 a.rootKey.length)
    (hlMk : word64OfBytesLE (readSlice (readSlice u80 24 48) 40 8) 0 = BitVec.ofNat 64 a.macKey.length)
    (hep : word64OfBytesLE (readSlice u80 72 8) 0 = u.epoch) :
    (ctx ∗ ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 8 ∗ ptsTo (c.pbPtr + 8#64) .full pb176 ∗
      ptsToUninit (c.pbPtr + 0xb8#64) 0x28 ∗ m.Heap c.physAvail c.slotsAvail ∗
      IteBuf m bRk a.rootKey cRk ∗ IteBuf m bMk a.macKey cMk ∗ IteBuf m bDk u.dk cDk ∗
      OptEncHeap m.Block v.sendingEk encCap enc48 ∗ OptDecHeap m.Block v.receivingCt1 dCap dec32 ∗
      ptsToUninit c.a0 152 ∗ W0 c.a0 152 (BitVec.ofNat 64 u.dk.length) ∗ U0 c.a0 160 56 ∗
      W0 c.a0 216 bDk ∗ U0 c.a0 224 16 ∗ W0 c.a0 240 (BitVec.ofNat 64 cDk) ∗ U0 c.a0 248 656 ∗
      P0 c.a0 904 u80 ∗ W0 c.a0 984 encCap ∗ P0 c.a0 992 enc48 ∗ U0 c.a0 1040 8 ∗
      P0 c.a0 1048 dec32 ∗ U0 c.a0 1080 1232 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 119 [.i64 bRk, .i64 (BitVec.ofNat 64 cRk), .i64 bMk, .i64 (BitVec.ofNat 64 cMk),
        .i64 c.pbPtr, .i64 dCap, .i64 c.sretPtr] := by
  v2_unfold
  iStart as [#hctx hsretU hpb0 hpb176P hpbHi hheap hrkB hmkB hdkB hencH hdecH
    hg0a h152u hg160 h216u hg224 h240u hg248 hu80 heCap he48 hg1040 hd32 hg1080 ha1]
  have hpn_eq : statesFromPbPhysNeed c.deps c.pb = optAllocPhysCost a.rootKey.length +
      optAllocPhysCost a.macKey.length + optEncPhys c.deps v.sendingEk + optDecPhys c.deps v.receivingCt1 := by
    simp [statesFromPbPhysNeed, hpb, huc, hau, optInlineAuthPhys, inlineAuthPhysCost, Nat.add_assoc]
  have hsn_eq : statesFromPbSlotsNeed c.deps c.pb = optAllocSlotsCost a.rootKey.length +
      optAllocSlotsCost a.macKey.length + optEncSlots c.deps v.sendingEk + optDecSlots c.deps v.receivingCt1 := by
    simp [statesFromPbSlotsNeed, hpb, huc, hau, optInlineAuthSlots, inlineAuthSlotsCost, Nat.add_assoc]
  have hauthMax : (a.rootKey.length ≤ MAX_MALLOC_REQ ∧ a.macKey.length ≤ MAX_MALLOC_REQ) ∨
      c.physAvail ≤ MAX_MALLOC_REQ := by
    rcases hmax with h | h
    · left; simpa [V1StateAuthMaxOk, hpb, huc, hau, OptAuthMaxOk] using h
    · exact Or.inr h
  have hrkMax : a.rootKey.length ≠ 0 → a.rootKey.length ≤ MAX_MALLOC_REQ := fun hne =>
    req_le_max_of_phys_avail (physAvail := c.physAvail)
      (by simp only [hne, optAllocPhysCost, ↓reduceIte] at hpn_eq; omega)
      (by rcases hauthMax with h | h; exact Or.inl h.1; exact Or.inr h)
  have hmkMax : a.macKey.length ≠ 0 → a.macKey.length ≤ MAX_MALLOC_REQ := fun hne =>
    req_le_max_of_phys_avail (physAvail := c.physAvail)
      (by simp only [hne, optAllocPhysCost, ↓reduceIte] at hpn_eq; omega)
      (by rcases hauthMax with h | h; exact Or.inl h.2; exact Or.inr h)
  set pa1 := c.physAvail - optAllocPhysCost a.rootKey.length
  set sa1 := c.slotsAvail - optAllocSlotsCost a.rootKey.length
  set pa2 := pa1 - optAllocPhysCost a.macKey.length
  set sa2 := sa1 - optAllocSlotsCost a.macKey.length
  have h377 : ∀ dstRk : BitVec 64,
      (ctx ∗ ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 8 ∗ ptsTo (c.pbPtr + 8#64) .full pb176 ∗
        ptsToUninit (c.pbPtr + 0xb8#64) 0x28 ∗ m.Heap pa1 sa1 ∗
        ClonedVecBuf m dstRk a.rootKey ∗ IteBuf m bRk a.rootKey cRk ∗ IteBuf m bMk a.macKey cMk ∗
        IteBuf m bDk u.dk cDk ∗ OptEncHeap m.Block v.sendingEk encCap enc48 ∗
        OptDecHeap m.Block v.receivingCt1 dCap dec32 ∗
        ptsToUninit c.a0 88 ∗ W0 c.a0 88 u.epoch ∗ U0 c.a0 96 56 ∗ W0 c.a0 152 (BitVec.ofNat 64 u.dk.length) ∗
        U0 c.a0 160 32 ∗ W0 c.a0 192 (BitVec.ofNat 64 a.rootKey.length) ∗ U0 c.a0 200 16 ∗
        W0 c.a0 216 bDk ∗ U0 c.a0 224 8 ∗ W0 c.a0 232 bRk ∗
        W0 c.a0 240 (BitVec.ofNat 64 cDk) ∗ U0 c.a0 248 736 ∗ W0 c.a0 984 encCap ∗ P0 c.a0 992 enc48 ∗
        U0 c.a0 1040 8 ∗ P0 c.a0 1048 dec32 ∗ U0 c.a0 1080 1232 ∗
        ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length))) ⊢
      c.wp 377 [.i64 (BitVec.ofNat 64 cRk), .i64 bMk, .i64 dstRk, .i64 (BitVec.ofNat 64 cMk),
        .i64 c.pbPtr, .i64 dCap, .i64 c.sretPtr] := by
    intro dstRk; v2_unfold
    iStart as [#hctx hsretU hpb0 hpb176P hpbHi hheap hrkC hrkB hmkB hdkB hencH hdecH
      hg0b h88u hg96 h152u hg160a h192u hg200 h216u hg224a h232u h240u hg248_736 heCap he48 hg1040 hd32 hg1080 ha1]
    v2_split_uo hg200, c.a0, 200, [8, 8] => [h200u hg208]
    v2_step_br spqrStatesFromPb_ir_377
    v2_reclaim [hg0b h88u hg96] => hg0_152
    v2_clone_vec_fast hctx, c.deps, m, bMk, a.macKey, cMk, vmk, pa1, sa1,
      hheap, hmkB, (hmkMax (by assumption)), (by omega), (by omega),
      spqrStatesFromPb_ir_388, spqrStatesFromPb_ir_378, spqrStatesFromPb_ir_379, dstMk, hmkC => (
      iApply (arm2_b389_free c v u a bRk bMk dstRk dstMk bDk encCap dCap cRk cMk cDk
        pb176 u80 enc48 dec32 pa2 sa2 hpb huc hdk2400 hau hdecOk vrk vmk vdk h80 h48 h32 hpb176_def
        (by omega) (by omega) (by omega) (by omega))
      dsimp only [Arm2Cloned, Arm2Saved]; rw [hdk2400]; v2_frame!)
  v2_split_u hg0a, c.a0, [88, 8, 56] => [hg0b [h88u hg96]]
  v2_split_uo hg160, c.a0, 160, [32, 8, 16] => [hg160a [h192u hg200]]
  v2_split_uo hg224, c.a0, 224, [8, 8] => [hg224a h232u]
  v2_step_br spqrStatesFromPb_ir_119
  rw [readSlice_u80_auth u80 16 (by decide), readSlice_u80_auth u80 40 (by decide), hlRk, hlMk, hep]
  v2_reclaim [hg248 hu80] => hg248_736
  v2_clone_vec_fast hctx, c.deps, m, bRk, a.rootKey, cRk, vrk, c.physAvail, c.slotsAvail,
    hheap, hrkB, (hrkMax (by assumption)), (by omega), (by omega),
    spqrStatesFromPb_ir_376, spqrStatesFromPb_ir_120, spqrStatesFromPb_ir_121, dstRk, hrkC => (
    iApply (h377 dstRk); v2_frame!)

private theorem arm2_b116_check (v : V1State.Chunked.HeaderSent) (encCap dCap : BitVec 64)
    (pb176 u80 enc48 dec32 : List (BitVec 8)) (ucHeap : SepProp)
    (hpb : c.pb.innerState = some (.headerSent v))
    (hmax : V1StateAuthMaxOk c.pb ∨ c.physAvail ≤ MAX_MALLOC_REQ)
    (hpa_ge : statesFromPbPhysNeed c.deps c.pb ≤ c.physAvail)
    (hsa_ge : statesFromPbSlotsNeed c.deps c.pb ≤ c.slotsAvail)
    (hdecOk : match v.receivingCt1 with | none => True | some d => d.ptsNeeded = 0x1e0#32)
    (h80 : u80.length = 80) (h48 : enc48.length = 48) (h32 : dec32.length = 32)
    (hpb176_def : u80 ++ leBytes64 encCap ++ enc48 ++ leBytes64 dCap ++ dec32 = pb176)
    (hucS : Arm2UcSpec m v u80 ucHeap) :
    (ctx ∗ ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 8 ∗
      ptsTo (c.pbPtr + 8#64) .full pb176 ∗ ptsToUninit (c.pbPtr + 0xb8#64) 0x28 ∗
      m.Heap c.physAvail c.slotsAvail ∗ ucHeap ∗
      OptEncHeap m.Block v.sendingEk encCap enc48 ∗ OptDecHeap m.Block v.receivingCt1 dCap dec32 ∗
      ptsToUninit c.a0 904 ∗ P0 c.a0 904 u80 ∗ W0 c.a0 984 encCap ∗ P0 c.a0 992 enc48 ∗
      U0 c.a0 1040 8 ∗ P0 c.a0 1048 dec32 ∗ U0 c.a0 1080 1232 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 116 [.i64 dCap, .i64 c.sretPtr, .i64 c.pbPtr] := by
  v2_unfold
  iStart as [#hctx hsretU hpb0 hpb176P hpbHi hheap hucH hencH hdecH
    hg0 hu80 heCap he48 hg1040 hd32 hg1080 ha1]
  have h176 : pb176.length = 176 := by rw [← hpb176_def]; simp [h80, h48, h32]
  v2_step_br spqrStatesFromPb_ir_116
  cases huc : v.uc with
  | none =>
    simp only [Arm2UcSpec, huc] at hucS; rcases hucS with ⟨hnic, rfl⟩
    rw [hnic]; wp_br_t; v2_step_jmp spqrStatesFromPb_ir_183
    v2_reclaim [hpb0 hpb176P hpbHi] => hpbAll
    v2_reclaim [hg0 hu80] => hg0_984
    have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.from_pb,
        huc, Bind.bind, Except.bind, Functor.map, Except.map]
      cases hdc : v.receivingCt1 with
      | none => rfl
      | some d => simp [hdc] at hdecOk; simp [hdecOk, CIPHERTEXT1_SIZE]
    iApply (arm2_err_184 c v encCap dCap _ _ _ enc48 dec32 .stateDecode c.physAvail c.slotsAvail
      ⟨herr_pb, Nat.sub_le _ _, Nat.sub_le _ _⟩ h48 h32 (v2_err_sd_pack c.sretPtr _ _ c.hsret))
    v2_frame!
  | some u =>
    simp only [Arm2UcSpec, huc] at hucS
    rcases hucS with ⟨cDk, bDk, aH, vdk, hcDk, hbDk, hlDk, hep, hauS, rfl⟩
    iDestruct hucH as [haH hdkB]
    rw [hcDk]; wp_br_false (addPState_eq_false_of_lt63 vdk.hc63)
    v2_split_u hg0, c.a0, [152, 8, 56, 8, 16, 8, 656] =>
      [hg0a [h152u [hg160 [h216u [hg224 [h240u hg248]]]]]]
    v2_step_br spqrStatesFromPb_ir_117
    rw [hlDk, hbDk]
    by_cases hdk2400 : u.dk.length = 2400
    · rw [hdk2400]; wp_br_f
      v2_step_br spqrStatesFromPb_ir_118
      rw [readSlice_u80_auth u80 0 (by decide)]
      cases hau : u.auth with
      | none =>
        simp only [OptAuthFlatSpec, hau] at hauS; rcases hauS with ⟨haNic, rfl⟩
        rw [haNic]; wp_br_t
        v2_reclaim [hpb0 hpb176P hpbHi] => hpbAll
        v2_reclaim [hg0a h152u hg160] => hg0_216
        v2_reclaim [hg248 hu80] => hg248_736
        have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
          simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.from_pb,
            huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSent.from_pb,
            hdk2400, DECAPSULATION_KEY_SIZE, hau, Bind.bind, Except.bind, Functor.map, Except.map]
          cases hdc : v.receivingCt1 with
          | none => rfl
          | some d => simp [hdc] at hdecOk; simp [hdecOk, CIPHERTEXT1_SIZE]
        iApply (arm2_b205_err c v u bDk encCap dCap _ _ cDk enc48 dec32 herr_pb vdk h48 h32)
        v2_frame!
      | some a =>
        simp only [OptAuthFlatSpec, hau] at hauS
        rcases hauS with ⟨cRk, cMk, bRk, bMk, vrk, vmk, hcRk, hbRk, hlRk, hcMk, hbMk, hlMk, rfl⟩
        iDestruct haH as [hrkB hmkB]
        rw [readSlice_u80_auth u80 8 (by decide), readSlice_u80_auth u80 24 (by decide),
          readSlice_u80_auth u80 32 (by decide), hcRk, hbRk, hcMk, hbMk]
        wp_br_false (addPState_eq_false_of_lt63 vrk.hc63)
        iApply (arm2_b119_clone c v u a bRk bMk bDk encCap dCap cRk cMk cDk
          pb176 u80 enc48 dec32 hpb hmax hpa_ge hsa_ge huc hdk2400 hau hdecOk vrk vmk vdk
          h80 h48 h32 hpb176_def hlRk hlMk hep)
        rw [hdk2400]; v2_frame!
    · have hne : BitVec.ofNat 64 u.dk.length ≠ 0x960#64 := by
        intro h; have := congrArg BitVec.toNat h; simp only [BitVec.toNat_ofNat] at this
        have := vdk.hle; have := vdk.hc63; omega
      wp_br_true (subPState64_ne_true_of_ne hne)
      v2_reclaim [hpb0 hpb176P hpbHi] => hpbAll
      v2_reclaim [hg0a h152u hg160] => hg0_216
      v2_reclaim [hg248 hu80] => hg248_736
      have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.from_pb,
          huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.EkSent.from_pb,
          hdk2400, DECAPSULATION_KEY_SIZE, Bind.bind, Except.bind, Functor.map, Except.map]
        cases hdc : v.receivingCt1 with
        | none => rfl
        | some d => simp [hdc] at hdecOk; simp [hdecOk, CIPHERTEXT1_SIZE]
      v2_step_br spqrStatesFromPb_ir_200
      rw [readSlice_u80_auth u80 0 (by decide)]
      cases hau : u.auth with
      | none =>
        simp only [OptAuthFlatSpec, hau] at hauS; rcases hauS with ⟨haNic, rfl⟩
        rw [haNic]; wp_br_t
        iApply (arm2_b205_err c v u bDk encCap dCap _ _ cDk enc48 dec32 herr_pb vdk h48 h32)
        v2_frame!
      | some a =>
        simp only [OptAuthFlatSpec, hau] at hauS
        rcases hauS with ⟨cRk, cMk, bRk, bMk, vrk, vmk, hcRk, hbRk, _, hcMk, hbMk, _, rfl⟩
        iDestruct haH as [hrkB hmkB]
        rw [readSlice_u80_auth u80 8 (by decide), readSlice_u80_auth u80 24 (by decide),
          readSlice_u80_auth u80 32 (by decide), hcRk, hbRk, hcMk, hbMk]
        wp_br_false (addPState_eq_false_of_lt63 vrk.hc63)
        v2_step_br spqrStatesFromPb_ir_201
        v2_opt_dealloc_ite hctx, c.deps, m, bRk, a.rootKey, cRk, vrk, c.physAvail, c.slotsAvail,
          hrkB, hheap, spqrStatesFromPb_ir_202 => (
          v2_step_br spqrStatesFromPb_ir_203
          v2_opt_dealloc_ite hctx, c.deps, m, bMk, a.macKey, cMk, vmk, c.physAvail, c.slotsAvail,
            hmkB, hheap, spqrStatesFromPb_ir_204 => (
            iApply (arm2_b205_err c v u bDk encCap dCap _ _ cDk enc48 dec32 herr_pb vdk h48 h32)
            v2_frame!))

private theorem arm2_flatten_uc (m : MallocngIface onExit pl) (pbPtr : BitVec 64)
    (v : V1State.Chunked.HeaderSent) :
    OptUnchunkedEkSentPBOwn m.Block (pbPtr + 8#64) .full v.uc ⊢
      ∃ₛ u80 : List (BitVec 8), ∃ₛ ucHeap : SepProp,
        ⌜u80.length = 80 ∧ Arm2UcSpec m v u80 ucHeap⌝ ∗ ptsTo (pbPtr + 8#64) .full u80 ∗ ucHeap := by
  cases huc : v.uc with
  | none =>
    simp only [OptUnchunkedEkSentPBOwn, Arm2UcSpec, huc]
    iStart as ⟨%tail, %hp, hnic, htlP⟩; dsimp only [ptsToU64]
    iCombine hnic htlP as h80
    rw [ptsTo_merge_eq (n1 := 8) (n2 := 72) _ _ (leBytes64_length _) hp.2]
    iExists (leBytes64 vecNoneNicheWord ++ tail); iExists emp
    iSplitL []; · iPureIntro; exact ⟨by simp [hp.2], word64_readSlice_0_leBytes64 _ _, rfl⟩
    iFrame!
  | some u =>
    dsimp only [OptUnchunkedEkSentPBOwn, UnchunkedEkSentPBOwn, huc]
    iStart as [%_hb [hdk [hauth hep]]]
    iDestruct (v2_flatten_byteVec24 m (pbPtr + 8#64) u.dk) with [hdk] as
      ⟨%d24, %cDk, %bDk, %hdP, hdP, hdkB⟩
    iDestruct (v2_flatten_optAuth48 m ((pbPtr + 8#64) + 24#64) u.auth) with [hauth] as
      ⟨%a48, %aH, %haP, haP, haB⟩
    rcases hdP with ⟨hd24, vdk, _, hdc, hdb, hdl⟩; rcases haP with ⟨ha48, haspec⟩
    dsimp only [ptsToU64]
    iCombine hdP haP as h72
    rw [ptsTo_merge_eq (n1 := 24) (n2 := 48) _ _ hd24 ha48]
    iCombine h72 hep as h80
    have h72l : (d24 ++ a48).length = 72 := by simp [hd24, ha48]
    rw [ptsTo_merge_eq (n1 := 72) (n2 := 8) _ _ h72l (leBytes64_length _)]
    iExists (d24 ++ a48 ++ leBytes64 u.epoch); iExists (aH ∗ IteBuf m bDk u.dk cDk)
    iSplitL []
    · iPureIntro
      refine ⟨by simp [hd24, ha48], ?_⟩
      simp only [Arm2UcSpec, huc]
      refine ⟨cDk, bDk, aH, vdk, ?_, ?_, ?_, ?_, ?_, rfl⟩
      · rw [List.append_assoc, readSlice_append_left (by omega)]; exact hdc
      · rw [List.append_assoc, readSlice_append_left (by omega)]; exact hdb
      · rw [List.append_assoc, readSlice_append_left (by omega)]; exact hdl
      · rw [readSlice_append_right (by omega), h72l, Nat.sub_self]
        exact word64_readSlice_0_leBytes64 _ []
      · rw [List.append_assoc, readSlice_append_right (by omega), hd24, Nat.sub_self,
          readSlice_append_left (by omega),
          show readSlice a48 0 48 = a48 by unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq ha48)]]
        exact haspec
    · iFrame!

end Arm2

/-- Top-level V2 theorem for Arm 2 (`HeaderSent`, entry block `B25`). -/
theorem wp_arm2_headerSent {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (allocaBase : Nat → BitVec 64) (pbPtr sretPtr : BitVec 64)
    (pb : V1State) (physAvail slotsAvail : Nat)
    (v : V1State.Chunked.HeaderSent)
    (hab : AllocaBaseBoundsOk spqrStatesFromPbIR.allocas allocaBase)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hpb : pb.innerState = some (.headerSent v))
    (hmax : V1StateAuthMaxOk pb ∨ physAvail ≤ MAX_MALLOC_REQ)
    (hpa_ge : statesFromPbPhysNeed deps pb ≤ physAvail)
    (hsa_ge : statesFromPbSlotsNeed deps pb ≤ slotsAvail) :
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 8 ∗
      ChunkedHeaderSentPBOwn m.Block (pbPtr + 8#64) .full v ∗
      ptsToUninit (pbPtr + 0xb8#64) 0x28 ∗ m.Heap physAvail slotsAvail ∗
      ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 25 [.i64 pbPtr, .i64 sretPtr] := by
  let c : StatesV2Ctx := ⟨deps, allocaBase, pbPtr, sretPtr, pb, physAvail, slotsAvail, hab, hsret⟩
  iStart as [#hctx hsretU hpb0 hcs hpbHi hheap ha0 ha1]
  dsimp only [ChunkedHeaderSentPBOwn]; iDestruct hcs as [%_hb176 [hucPB [hencPB hdecPB]]]
  iDestruct (arm2_flatten_uc m pbPtr v) with [hucPB] as ⟨%u80, %ucHeap, %hucP, hu80P, hucH⟩
  rcases hucP with ⟨h80, hucS⟩
  iDestruct (unpack_optPolyEncPB m.Block ((pbPtr + 8#64) + 0x50#64) v.sendingEk) with [hencPB] as
    ⟨%encCap, %enc48, %h48, heCapP, he48P, hencH⟩
  iDestruct (unpack_optPolyDecPB m.Block ((pbPtr + 8#64) + 0x88#64) v.receivingCt1) with [hdecPB] as
    ⟨%dCap, %dec32, %h32, hdCapP, hd32P, hdecH⟩
  dsimp only [ptsToU64]; simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  have hmPb : ((((ptsTo (pbPtr + 8#64) .full u80 ∗ ptsTo (pbPtr + 88#64) .full (leBytes64 encCap)) ∗
      ptsTo (pbPtr + 96#64) .full enc48) ∗ ptsTo (pbPtr + 144#64) .full (leBytes64 dCap)) ∗
      ptsTo (pbPtr + 152#64) .full dec32) =
      ptsTo (pbPtr + 8#64) .full (u80 ++ leBytes64 encCap ++ enc48 ++ leBytes64 dCap ++ dec32) := by
    simp only [List.append_assoc]
    rw [ptsTo_append (by simp [h80, h48.2, h32]), ptsTo_append (by simp [h48.2, h32]),
      ptsTo_append (by simp [h48.2, h32]), ptsTo_append (by simp [h32]),
      h80, leBytes64_length, h48.2, leBytes64_length]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, sepConj_assoc]
  iCombine hu80P heCapP he48P hdCapP hd32P as hpb176P; rw [hmPb]
  generalize hpb176_def : u80 ++ leBytes64 encCap ++ enc48 ++ leBytes64 dCap ++ dec32 = pb176
  have h176 : pb176.length = 176 := by rw [← hpb176_def]; simp [h80, h48.2, h32]
  v2_split_u ha0, (allocaBase 0), [904, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1232] =>
    [hg0 [h904u [h920u [h936u [h952u [h968u [h984u [h1000u [h1016u [h1032u [h1048u [h1064u hg1080]]]]]]]]]]]]
  v2_step_br spqrStatesFromPb_ir_25
  have hm11 := merge_11x16_v2 (allocaBase 0 + 904#64) pb176 h176
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hm11
  iDestruct (hm11) with [h904u h920u h936u h952u h968u h984u h1000u h1016u h1032u h1048u h1064u] as h904_176
  have hsp904 : ptsTo (allocaBase 0 + 904#64) .full pb176 =
      (P0 c.a0 904 u80 ∗ W0 c.a0 984 encCap ∗ P0 c.a0 992 enc48 ∗ W0 c.a0 1040 dCap ∗ P0 c.a0 1048 dec32) := by
    rw [← hpb176_def]; simp only [List.append_assoc]
    rw [ptsTo_append (by simp [h80, h48.2, h32]), ptsTo_append (by simp [h48.2, h32]),
      ptsTo_append (by simp [h48.2, h32]), ptsTo_append (by simp [h32]),
      h80, leBytes64_length, h48.2, leBytes64_length]
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd, P0, W0, c]
  rw [hsp904]; iDestruct h904_176 as [hu80 [heCap [he48 [hdCap hd32]]]]
  v2_reclaim [hdCap] => hg1040
  have hdCap_eq : word64OfBytesLE (readSlice (leBytes128 (word128OfBytesLE (readSlice pb176 128 16) 0)) 8 8) 0 = dCap := by
    rw [leBytes128_word128_readSlice16 pb176 128 (by omega)]
    have hr : readSlice (readSlice pb176 128 16) 8 8 = readSlice pb176 136 8 := by
      unfold readSlice; rw [List.drop_take, List.drop_drop, List.take_take]; rfl
    rw [hr, ← hpb176_def, show u80 ++ leBytes64 encCap ++ enc48 ++ leBytes64 dCap ++ dec32 =
      (u80 ++ leBytes64 encCap ++ enc48) ++ (leBytes64 dCap ++ dec32) by simp [List.append_assoc],
      readSlice_append_right (by simp [h80, h48.2]),
      show (u80 ++ leBytes64 encCap ++ enc48).length = 136 by simp [h80, h48.2], Nat.sub_self]
    exact word64_readSlice_0_leBytes64 _ _
  rw [hdCap_eq]
  cases hdec_c : v.receivingCt1 with
  | none =>
    dsimp only [OptDecHeap]; iDestruct hdecH as %hdNone; rw [hdNone]; wp_br_t
    iApply (arm2_b116_check c v encCap vecNoneNicheWord pb176 u80 enc48 dec32 ucHeap hpb hmax
      hpa_ge hsa_ge (by simp [hdec_c]) h80 h48.2 h32.2 (by rw [← hdNone]; exact hpb176_def) hucS)
    v2_frame!; rw [hdec_c]; dsimp only [OptDecHeap]; iPureIntro; exact rfl
  | some d =>
    iDestruct (unpack_optDecHeap_some m d dCap dec32) with [hdecH] as ⟨%capD, %bufD, %hdP, hnest⟩
    rcases hdP with ⟨hc59, _, _, rfl, _, _, hpts_sl, ht25⟩
    wp_br_false (addPState_eq_false_of_lt63 (by omega))
    have h32_len : dec32.length = 32 := h32.2
    dsimp only [c]; v2_unfold; v2_step_br spqrStatesFromPb_ir_26
    rw [show word32OfBytesLE (readSlice dec32 16 4) 0 = d.ptsNeeded by
      rw [hpts_sl]; exact AtomSep.Pure.word32OfBytesLE_leBytes32 _]
    iDestruct (v2_pack_optDecHeap_some m d capD bufD dec32 hc59 ht25) with [hnest] as hdecH
    by_cases hpts1e0 : d.ptsNeeded = 0x1e0#32
    · rw [hpts1e0]; wp_br_t
      iApply (arm2_b116_check c v encCap (BitVec.ofNat 64 capD) pb176 u80 enc48 dec32 ucHeap
        hpb hmax hpa_ge hsa_ge (by simp [hdec_c, hpts1e0]) h80 h48.2 h32.2 hpb176_def hucS)
      v2_frame!; rw [hdec_c]; iExact hdecH
    · wp_br_false (subPState32_eq_false hpts1e0)
      v2_reclaim [hpb0 hpb176P hpbHi] => hpbAll
      have hptsNe : d.ptsNeeded.toNat ≠ 480 := fun h => hpts1e0 (BitVec.eq_of_toNat_eq (by simpa using h))
      have herr_pb : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .msgDecode) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent.from_pb,
          hdec_c, CIPHERTEXT1_SIZE, hptsNe, Bind.bind, Except.bind, Functor.map, Except.map]
      have h35 : (c.base physAvail slotsAvail ∗ OptEncHeap m.Block v.sendingEk encCap enc48 ∗
          OptDecHeap m.Block v.receivingCt1 (BitVec.ofNat 64 capD) dec32 ∗
          ptsToUninit c.a0 984 ∗ W0 c.a0 984 encCap ∗ P0 c.a0 992 enc48 ∗
          U0 c.a0 1040 8 ∗ P0 c.a0 1048 dec32 ∗ U0 c.a0 1080 1232 ∗ ptsToUninit c.a1 8) ⊢
          c.wp 35 [.i64 (BitVec.ofNat 64 capD), .i64 sretPtr] := by
        v2_unfold
        iStart as [[#hctx [hsretU [hpbAll hheap]]] hencH hdecH hg0 heCap he48 hg1040 hd32 hg1080 ha1]
        v2_step_jmp spqrStatesFromPb_ir_35
        iApply (arm2_err_184 c v encCap (BitVec.ofNat 64 capD) _ _ _ enc48 dec32 .msgDecode
          physAvail slotsAvail ⟨herr_pb, Nat.sub_le _ _, Nat.sub_le _ _⟩ h48.2 h32.2
          (v2_err_md_pack sretPtr _ _ hsret)); v2_frame!
      v2_step_br spqrStatesFromPb_ir_27
      cases huc : v.uc with
      | none =>
        simp only [Arm2UcSpec, huc] at hucS; rcases hucS with ⟨hnic, rfl⟩
        rw [hnic]; wp_br_t
        v2_reclaim [hg0 hu80] => hg0_984
        iApply (h35); v2_frame!; rw [hdec_c]; iExact hdecH
      | some u =>
        simp only [Arm2UcSpec, huc] at hucS
        rcases hucS with ⟨cDk, bDk, aH, vdk, hcDk, hbDk, _, _, hauS, rfl⟩
        iDestruct hucH as [haH hdkB]
        rw [hcDk]; wp_br_false (addPState_eq_false_of_lt63 vdk.hc63)
        have h33 : (c.base physAvail slotsAvail ∗ IteBuf m bDk u.dk cDk ∗
            OptEncHeap m.Block v.sendingEk encCap enc48 ∗
            OptDecHeap m.Block v.receivingCt1 (BitVec.ofNat 64 capD) dec32 ∗
            ptsToUninit c.a0 904 ∗ P0 c.a0 904 u80 ∗ W0 c.a0 984 encCap ∗ P0 c.a0 992 enc48 ∗
            U0 c.a0 1040 8 ∗ P0 c.a0 1048 dec32 ∗ U0 c.a0 1080 1232 ∗ ptsToUninit c.a1 8) ⊢
            c.wp 33 [.i64 (BitVec.ofNat 64 cDk), .i64 (BitVec.ofNat 64 capD), .i64 sretPtr] := by
          v2_unfold
          iStart as [[#hctx [hsretU [hpbAll hheap]]] hdkB hencH hdecH
            hg0 hu80 heCap he48 hg1040 hd32 hg1080 ha1]
          iMod (iteBuf_to_uninit m bDk u.dk cDk vdk) with [hdkB] as hdkD
          v2_step_br spqrStatesFromPb_ir_33
          by_cases hc : cDk = 0
          · simp only [hc, ↓reduceIte]; iDestruct hdkD as _; wp_br_t
            v2_reclaim [hg0 hu80] => hg0_984; iApply (h35); v2_frame!
          · simp only [hc, ↓reduceIte]; iDestruct hdkD as [hu hblk]
            wp_br_false (ofNat64_beq_zero_false vdk.hc63 hc)
            v2_auto_ops spqrStatesFromPb_ir_34; rw [hbDk]
            v2_dealloc hctx, deps, bDk, cDk, physAvail, slotsAvail, hu, hblk, hheap, vdk.hne
            v2_auto_steps; v2_term spqrStatesFromPb_ir_34; v2_jump_fast
            v2_reclaim [hg0 hu80] => hg0_984; iApply (h35); v2_frame!
        v2_step_br spqrStatesFromPb_ir_28
        rw [readSlice_u80_auth u80 0 (by decide)]
        cases hau : u.auth with
        | none =>
          simp only [OptAuthFlatSpec, hau] at hauS; rcases hauS with ⟨haNic, rfl⟩
          rw [haNic]; wp_br_t; iApply (h33); v2_frame!; rw [hdec_c]; iExact hdecH
        | some a =>
          simp only [OptAuthFlatSpec, hau] at hauS
          rcases hauS with ⟨cRk, cMk, bRk, bMk, vrk, vmk, hcRk, hbRk, _, hcMk, hbMk, _, rfl⟩
          iDestruct haH as [hrkB hmkB]
          iMod (iteBuf_to_uninit m bRk a.rootKey cRk vrk) with [hrkB] as hrkD
          iMod (iteBuf_to_uninit m bMk a.macKey cMk vmk) with [hmkB] as hmkD
          rw [hcRk]; wp_br_false (addPState_eq_false_of_lt63 vrk.hc63)
          have h31 : (c.base physAvail slotsAvail ∗
              (if cMk = 0 then emp else ptsToUninit bMk cMk ∗ m.Block bMk cMk) ∗ IteBuf m bDk u.dk cDk ∗
              OptEncHeap m.Block v.sendingEk encCap enc48 ∗
              OptDecHeap m.Block v.receivingCt1 (BitVec.ofNat 64 capD) dec32 ∗
              ptsToUninit c.a0 904 ∗ P0 c.a0 904 u80 ∗ W0 c.a0 984 encCap ∗ P0 c.a0 992 enc48 ∗
              U0 c.a0 1040 8 ∗ P0 c.a0 1048 dec32 ∗ U0 c.a0 1080 1232 ∗ ptsToUninit c.a1 8) ⊢
              c.wp 31 [.i64 (BitVec.ofNat 64 cDk), .i64 (BitVec.ofNat 64 capD), .i64 sretPtr] := by
            v2_unfold
            iStart as [[#hctx [hsretU [hpbAll hheap]]] hmkD hdkB hencH hdecH
              hg0 hu80 heCap he48 hg1040 hd32 hg1080 ha1]
            v2_step_br spqrStatesFromPb_ir_31
            rw [readSlice_u80_auth u80 24 (by decide), hcMk]
            by_cases hc : cMk = 0
            · simp only [hc, ↓reduceIte]; iDestruct hmkD as _; wp_br_t; iApply (h33); v2_frame!
            · simp only [hc, ↓reduceIte]; iDestruct hmkD as [hu hblk]
              wp_br_false (ofNat64_beq_zero_false vmk.hc63 hc)
              v2_auto_ops spqrStatesFromPb_ir_32
              rw [readSlice_u80_auth u80 32 (by decide), hbMk]
              v2_dealloc hctx, deps, bMk, cMk, physAvail, slotsAvail, hu, hblk, hheap, vmk.hne
              v2_auto_steps; v2_term spqrStatesFromPb_ir_32; v2_jump_fast; iApply (h33); v2_frame!
          v2_step_br spqrStatesFromPb_ir_29
          by_cases hc : cRk = 0
          · simp only [hc, ↓reduceIte]; iDestruct hrkD as _; wp_br_t
            iApply (h31); v2_frame!; rw [hdec_c]; iExact hdecH
          · simp only [hc, ↓reduceIte]; iDestruct hrkD as [hu hblk]
            wp_br_false (ofNat64_beq_zero_false vrk.hc63 hc)
            v2_auto_ops spqrStatesFromPb_ir_30
            rw [readSlice_u80_auth u80 8 (by decide), hbRk]
            v2_dealloc hctx, deps, bRk, cRk, physAvail, slotsAvail, hu, hblk, hheap, vrk.hne
            v2_auto_steps; v2_term spqrStatesFromPb_ir_30; v2_jump_fast
            iApply (h31); v2_frame!; rw [hdec_c]; iExact hdecH

end LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group5
