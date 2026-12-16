/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import LibsignalBinary.Proofs.Spqr.StatesFromPbV2Defs

/-!
# SPQR v1.6.0 `States::from_pb` V2 Entry Dispatch & Group 1 Arms (`Arm 0`, `Arm 3`, `Arm 10`)

Proves the V2 entry dispatch (`B0`, `B1`, `B2` jump-table `.switch`), Arm 0 (`KeysUnsampled`, `B3`),
Arm 3 (`Ct1Received`, `B36`), and Arm 10 (`Ct2Sampled`, `B73`) on `spqrStatesFromPbIR`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group1

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Dfrac Entails MachineRegs
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit
  sepConj_assoc sepConj_mono_left sepConj_mono_right
  sepExists_mono sepExists_sepConj_left sepExists_sepConj_right
  pure_sepConj_elim_left pure_sepConj_intro_left
  ptsTo_append ptsTo_uninit_of_full
)
open AtomSep.Pure (readSlice readSlice_length writeSlice)
open AtomSep.ObjLink (LinkPlacement RODataAtomLoaded)
open AtomSep.ABI.V2 (CallSpec AbiVal)
open VDec.IR (Val AllocaBaseBoundsOk)
open VDec.V2 (wpBlock)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (MAX_MALLOC_REQ mallocPhysCost mallocSlotsCost)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Error PolyEncoder PolynomialEncoder ProtoAuthenticator Authenticator
  V1State States spqrPolyApi spqrAuthApi encoderFromPbStateDecode pbToProtoPolyEncoder
)
open CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk (EkSentCt1Received)
open LibsignalBinary.Generated.Spqr (
  spqr_rNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7from_pbAtomId
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn PolyEncoderOwn ProtoAuthenticatorOwn AuthenticatorOwn
)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (
  nicheMinus2Word V1StatePBOwn OptProtoAuthenticatorOwn
  ChunkedKeysUnsampledPBOwn UnchunkedKeysUnsampledPBOwn OptUnchunkedKeysUnsampledPBOwn
  ChunkedCt1ReceivedPBOwn OptUnchunkedEkSentCt1ReceivedPBOwn UnchunkedEkSentCt1ReceivedPBOwn
  ChunkedCt2SampledPBOwn OptUnchunkedCt2SentPBOwn UnchunkedCt2SentPBOwn
  polyEncoderFromPb_isOk
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  ChunkedCt1ReceivedOwn ChunkedCt2SampledOwn EkSentCt1ReceivedResultOwn PolyEncoderFromPbOutOwn
  StatesOwn StatesResultOwn UnchunkedCt2SentOwn UnchunkedEkSentCt1ReceivedOwn
  UnchunkedKeysUnsampledOwn
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbReloc (
  PolyEncCoreHeap ProtoPolyEncHeap polyEncTag32 polyEncTag64 unpack_polyEncoderTag64
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbBase (
  statesFromPbJtAtom SpqrStatesFromPbPlacement SpqrStatesFromPbCodeCtx
  SpqrStatesFromPbDeps V1StateAuthMaxOk OptAuthMaxOk
  optAllocPhysCost optAllocSlotsCost inlineAuthPhysCost inlineAuthSlotsCost
  add_ofNat_bound ofNat64_ne_nicheMinus1 leBytes64_length pack_byteVec_hdr
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbCommon (
  SpqrErrWitness optCallAuthPhys optCallAuthSlots optEncPhys optEncSlots
  pack_spqrErr_3u64 spqrErrWitness_stateDecode statesFromPbPhysNeed statesFromPbSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbOk (
  leBytes128_word128_readSlice16 leBytes64_word64_readSlice8 readSlice_adj_append
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbPack (
  pack_tail_040 pack_tail_1d0 pack_tail_200 sretBytes010_190
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbEntry (
  ClonedVecBuf clonedVecBuf_empty clonedVecBuf_nonempty pack_cloned_byteVec reclaim_clonedVecBuf
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbUnchunked (
  ekSentCt1RecvFromPbPhysNeed ekSentCt1RecvFromPbSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.AutoStatesFromEngine (
  VecProps IteBuf merge_pts_off polyEncTag64_ne_two polyEncTag64_trunc32 ofNat64_ne_nicheMinus2
  enc392_sretBytes_eq leBytes32_zext8_slice1 u64_reassemble_0680
  OptEncHeap ByteVecHeap OptProtoAuthHeap
  unpack_optPolyEncPB unpack_byteVecOwn unpack_byteVecOwn24 repack_byteVecOwn
  unpack_optProtoAuth repack_optProtoAuth
)
open LibsignalBinary.Proofs.Spqr.StatesFromPbV2Defs (
  EkSentUcParts P0 SWP StatesV2Ctx U0 V2OkStageGaps V2OkStageOwn V2SretWritten W0
  addPState_eq_false_of_lt63 addPState_eq_iff addPState_ne_iff
  allocV2Spec allocV2_fnSpecAt deallocV2Spec deallocV2_fnSpecAt
  dropGlueV2Spec dropProtoPolyEncV2_fnSpecAt ekSentCt1RecvFromPbV2Spec
  ekSentCt1RecvFromPbV2_fnSpecAt iteBuf_close_ne iteBuf_open_ne iteBuf_to_uninit
  ite_emp_eq_zero ite_emp_ne_zero leBytes32_length leBytes64_word64_exact
  list_headD_eq_getD0 memcpyV2Spec memcpyV2_fnSpecAt mkOk429Regs
  ofNat64_beq_zero_false ofNat64_beq_zero_true ofNat64_bne_zero_true
  pack_stateDecode_1byte pack_stateDecode_3u64 polyEncFromPbV2Spec polyEncFromPbV2_fnSpecAt
  ptsTo_bytes8_eq_u64 shimV2Spec shimV2_fnSpecAt split_1400_copy_v2 split_a0_240_stage
  split_alloca0_okStage statesFromPbJt_entry statesFromPbV2Cfg statesFromPbV2Post
  statesFromPbV2TailPost subPState_ne_iff unpack_ekSentUcOwn_v2 unpack_spqrErr_3u64_v2
  v2_enc392_stage_finish_L v2_pack_protoPolyEnc_copy v2_repack_optPolyEnc_some
  v2_sret_pack_enc008 v2_unpack_byteVec v2_x28_eq_v1_x28 wp_err_443 wp_ok_429 ws_copy24_overlap zext64_zext32_8
)
open GeneratedLean.VDec.SpqrStatesFromPbDecomp (
  spqrStatesFromPbIR spqrStatesFromPbMachCFG
  spqrStatesFromPb_ir_0 spqrStatesFromPb_ir_1 spqrStatesFromPb_ir_2
  spqrStatesFromPb_ir_3 spqrStatesFromPb_ir_4 spqrStatesFromPb_ir_5
  spqrStatesFromPb_ir_6 spqrStatesFromPb_ir_7 spqrStatesFromPb_ir_86
  spqrStatesFromPb_ir_87 spqrStatesFromPb_ir_236 spqrStatesFromPb_ir_237
  spqrStatesFromPb_ir_238 spqrStatesFromPb_ir_239 spqrStatesFromPb_ir_244
  spqrStatesFromPb_ir_245 spqrStatesFromPb_ir_246 spqrStatesFromPb_ir_247
  spqrStatesFromPb_ir_248 spqrStatesFromPb_ir_249 spqrStatesFromPb_ir_250
  spqrStatesFromPb_ir_36 spqrStatesFromPb_ir_37 spqrStatesFromPb_ir_38
  spqrStatesFromPb_ir_39 spqrStatesFromPb_ir_40 spqrStatesFromPb_ir_41
  spqrStatesFromPb_ir_42 spqrStatesFromPb_ir_43
  spqrStatesFromPb_ir_155 spqrStatesFromPb_ir_156 spqrStatesFromPb_ir_157
  spqrStatesFromPb_ir_214 spqrStatesFromPb_ir_215 spqrStatesFromPb_ir_216
  spqrStatesFromPb_ir_217 spqrStatesFromPb_ir_218 spqrStatesFromPb_ir_219
  spqrStatesFromPb_ir_220 spqrStatesFromPb_ir_221 spqrStatesFromPb_ir_222
  spqrStatesFromPb_ir_223 spqrStatesFromPb_ir_224
  spqrStatesFromPb_ir_73 spqrStatesFromPb_ir_74 spqrStatesFromPb_ir_75
  spqrStatesFromPb_ir_76 spqrStatesFromPb_ir_77 spqrStatesFromPb_ir_88
  spqrStatesFromPb_ir_89 spqrStatesFromPb_ir_90 spqrStatesFromPb_ir_240
  spqrStatesFromPb_ir_241 spqrStatesFromPb_ir_242 spqrStatesFromPb_ir_243
  spqrStatesFromPb_ir_251 spqrStatesFromPb_ir_252 spqrStatesFromPb_ir_253
  spqrStatesFromPb_ir_254 spqrStatesFromPb_ir_255 spqrStatesFromPb_ir_256
  spqrStatesFromPb_ir_257 spqrStatesFromPb_ir_258 spqrStatesFromPb_ir_259
  spqrStatesFromPb_ir_260 spqrStatesFromPb_ir_261 spqrStatesFromPb_ir_262
  spqrStatesFromPb_ir_340 spqrStatesFromPb_ir_341 spqrStatesFromPb_ir_342
  spqrStatesFromPb_ir_343 spqrStatesFromPb_ir_348 spqrStatesFromPb_ir_349
)

/-! ## 1. Entry Dispatch (`B0`, `B1`, `B2`) -/

private theorem csel_cc_ge11 (w : BitVec 64) (hge : 11 ≤ w.toNat) :
    Arm64.ConditionHolds .CC (AtomSep.subPState w 11#64) = false := by
  rw [AtomSep.conditionHolds_CC_subPState, decide_eq_false_iff_not]
  exact Nat.not_lt.mpr hge

private theorem statesFromPbV2Cfg_symAddr_14 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m) :
    (statesFromPbV2Cfg deps).symAddr 14 =
      pl.atomAddr spqr_rNvMNtNtNtNtCs9vWyNfiRYgx_4spqr2v17chunked6states9serializeNtB4_6States7from_pbAtomId := by
  dsimp only [statesFromPbV2Cfg, VDec.V2.CallCfg.ofFn, VDec.V2.symAddrOfSigs, spqrStatesFromPbMachCFG]
  simp

/-- Entry `pb.innerState = none` branch: `B0 -> B1 -> B443 -> B444`. -/
theorem wp_entry_none {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (allocaBase : Nat → BitVec 64) (pbPtr sretPtr : BitVec 64)
    (x1 x2 x3 x4 x5 x6 : BitVec 64) (v0 v1 v2 v3 v4 : BitVec 128)
    (pb : V1State) (physAvail slotsAvail : Nat)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hpb : pb.innerState = none)
    (hphys : statesFromPbPhysNeed deps pb ≤ physAvail)
    (hslots : statesFromPbSlotsNeed deps pb ≤ slotsAvail) :
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗ V1StatePBOwn m.Block pbPtr .full pb ∗
      m.Heap physAvail slotsAvail ∗
      ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 0
        [.i64 sretPtr, .i64 pbPtr, .i64 x1, .i64 x2, .i64 x3, .i64 x4, .i64 x5, .i64 x6,
         .v128 v0, .v128 v1, .v128 v2, .v128 v3, .v128 v4] := by
  have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
    simp [States.from_pb, hpb]
  dsimp only [V1StatePBOwn]; rw [hpb]; dsimp only [ptsToU64]
  iStart as [#hctx hsretU hpbOwn hheap ha0 ha1]
  iDestruct hpbOwn as ⟨%tail216, %hpbP, hpb0, hpb8⟩
  have htl216 : tail216.length = 216 := hpbP.2
  v2_step_br spqrStatesFromPb_ir_0; wp_br_f
  v2_split_u hsretU, sretPtr, [8, 1, 23, 0x380] => [hs0 [hs8 [hs9 hsTail]]]
  iMaterialize hs9 as ⟨%tail23, %ht23, hs9⟩
  v2_step_jmp spqrStatesFromPb_ir_1
  have hpack := pack_stateDecode_1byte (sretPtr + 8#64) tail23
    (add_ofNat_bound hsret (by decide)) ht23
  rw [show (sretPtr + 8#64) + 1#64 = sretPtr + 9#64 by bv_omega] at hpack
  iDestruct (hpack) with [hs8 hs9] as herrOwn
  v2_reclaim [hpb0 hpb8] => hpbU
  iApply (wp_err_443 deps allocaBase pbPtr sretPtr pb .stateDecode physAvail slotsAvail
    physAvail slotsAvail hsret herr (by omega) (by omega))
  iFrame!

/-- Step `B0 -> B2` whenever `tagW ≠ nicheMinus2Word`, preserving `ptsToU64 pbPtr .full tagW`. -/
private theorem wp_entry_b0_to_b2 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (allocaBase : Nat → BitVec 64) (pbPtr sretPtr tagW : BitVec 64)
    (x1 x2 x3 x4 x5 x6 : BitVec 64) (v0 v1 v2 v3 v4 : BitVec 128)
    (R : SepProp) (pb : V1State) (physAvail slotsAvail : Nat)
    (hne2 : tagW ≠ nicheMinus2Word)
    (hnext : (ctx ∗ ptsToU64 pbPtr .full tagW ∗ R) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 2
        [.i64 tagW, .i64 pbPtr, .i64 sretPtr, .i64 x1, .i64 x2, .v128 v3,
         .i64 x4, .i64 x5, .i64 x3, .i64 x6, .v128 v4]) :
    (ctx ∗ ptsToU64 pbPtr .full tagW ∗ R) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 0
        [.i64 sretPtr, .i64 pbPtr, .i64 x1, .i64 x2, .i64 x3, .i64 x4, .i64 x5, .i64 x6,
         .v128 v0, .v128 v1, .v128 v2, .v128 v3, .v128 v4] := by
  dsimp only [ptsToU64]
  iStart as [#hctx hpb0 hR]
  v2_step_br spqrStatesFromPb_ir_0
  wp_branch hbr
  · clear hbr; iApply (hnext); dsimp only [ptsToU64]; iFrame!
  · exfalso
    have hne : ¬ (Arm64.ConditionHolds .NE (AtomSep.addPState tagW 2#64) = true) := by
      simpa using hbr
    rw [addPState_ne_iff] at hne
    have hadd : tagW + 2#64 = 0#64 := Classical.not_not.mp hne
    exact hne2 (show tagW = -2#64 by bv_omega)

/-- Target block ID for each of the 9 two-argument tagged arms (`k ∈ {1,2,3,4,5,6,8,9,10}`). -/
@[expose] def tagged2ArgBlock : Nat → Nat
  | 1 => 49
  | 2 => 25
  | 3 => 36
  | 4 => 8
  | 5 => 56
  | 6 => 63
  | 8 => 78
  | 9 => 21
  | 10 => 73
  | _ => 3

/-- Dispatch `B0 -> B2 -> B3` for Arm 0 (`KeysUnsampled`, `tagW = 0x8000000000000000#64`). -/
theorem wp_entry_arm0 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (allocaBase : Nat → BitVec 64) (pbPtr sretPtr : BitVec 64)
    (x1 x2 x3 x4 x5 x6 : BitVec 64) (v0 v1 v2 v3 v4 : BitVec 128)
    (R : SepProp) (pb : V1State) (physAvail slotsAvail : Nat)
    (hro : ctx ⊢ RODataAtomLoaded statesFromPbJtAtom pl)
    (hnext : ∀ u1 u2 : BitVec 64,
      (ctx ∗ ptsToU64 pbPtr .full 0x8000000000000000#64 ∗ R) ⊢
        SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 3
          [.i64 pbPtr, .i64 sretPtr, .i64 x1, .i64 pbPtr, .i64 x2, .v128 v3,
           .i64 x4, .i64 x5, .i64 u1, .i64 u2, .i64 x3, .i64 x6, .v128 v4]) :
    (ctx ∗ ptsToU64 pbPtr .full 0x8000000000000000#64 ∗ R) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 0
        [.i64 sretPtr, .i64 pbPtr, .i64 x1, .i64 x2, .i64 x3, .i64 x4, .i64 x5, .i64 x6,
         .v128 v0, .v128 v1, .v128 v2, .v128 v3, .v128 v4] := by
  refine wp_entry_b0_to_b2 deps allocaBase pbPtr sretPtr 0x8000000000000000#64
    x1 x2 x3 x4 x5 x6 v0 v1 v2 v3 v4 R pb physAvail slotsAvail (by decide) ?_
  iStart as [#hctx hpb0 hR]
  have hjt0 := statesFromPbJt_entry hro 0 (by decide)
  rw [show BitVec.ofNat 64 (2 * 0) = 0#64 by rfl, BitVec.add_zero] at hjt0
  iDestruct (hjt0) with [#hctx] as #hjt
  wp_steps
  have hidx0 : (if Arm64.ConditionHolds .CC (AtomSep.subPState
      (0x8000000000000000#64 ^^^ 0x8000000000000000#64) 11#64) = true then
      0x8000000000000000#64 ^^^ 0x8000000000000000#64 else BitVec.zeroExtend 64 7#32) <<< 1 =
      0#64 := by decide
  simp only [hidx0, BitVec.add_zero, statesFromPbV2Cfg_symAddr_14 deps]
  wp_steps
  have hjv0 : BitVec.zeroExtend 64 (BitVec.zeroExtend 32
      (word16OfBytesLE (readSlice statesFromPbJtAtom.bytes (2 * 0) 2) 0)) = 0#64 := by decide
  rw [hjv0]; dsimp only [spqrStatesFromPb_ir_2]; wp_switch
  · intros; dsimp only [VDec.IR.envGetList, VDec.IR.envGet]; iApply (hnext _ _); iFrame!
  all_goals (intros; exfalso; simp_all)

/-- Dispatch `B0 -> B2 -> tagged2ArgBlock k` for any 2-argument tagged arm `k ∈ {1,2,3,4,5,6,8,9,10}`. -/
theorem wp_entry_tagged_2arg {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (allocaBase : Nat → BitVec 64) (pbPtr sretPtr : BitVec 64)
    (x1 x2 x3 x4 x5 x6 : BitVec 64) (v0 v1 v2 v3 v4 : BitVec 128)
    (k : Nat) (hk : k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 8 ∨ k = 9 ∨ k = 10)
    (R : SepProp) (pb : V1State) (physAvail slotsAvail : Nat)
    (hro : ctx ⊢ RODataAtomLoaded statesFromPbJtAtom pl)
    (hnext : (ctx ∗ ptsToU64 pbPtr .full (0x8000000000000000#64 + BitVec.ofNat 64 k) ∗ R) ⊢
      wpBlock onExit (statesFromPbV2Cfg deps) spqrStatesFromPbIR allocaBase
        (statesFromPbV2Post m deps allocaBase pbPtr sretPtr pb physAvail slotsAvail)
        (tagged2ArgBlock k) [.i64 pbPtr, .i64 sretPtr]
        (statesFromPbV2TailPost m deps pbPtr sretPtr pb physAvail slotsAvail)) :
    (ctx ∗ ptsToU64 pbPtr .full (0x8000000000000000#64 + BitVec.ofNat 64 k) ∗ R) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 0
        [.i64 sretPtr, .i64 pbPtr, .i64 x1, .i64 x2, .i64 x3, .i64 x4, .i64 x5, .i64 x6,
         .v128 v0, .v128 v1, .v128 v2, .v128 v3, .v128 v4] := by
  have go (k' : Nat) (v : BitVec 64)
      (hbl : 2 * k' + 2 ≤ statesFromPbJtAtom.bytes.length)
      (hne : 0x8000000000000000#64 + BitVec.ofNat 64 k' ≠ nicheMinus2Word)
      (hidx : (if Arm64.ConditionHolds .CC (AtomSep.subPState
          ((0x8000000000000000#64 + BitVec.ofNat 64 k') ^^^ 0x8000000000000000#64) 11#64) = true
        then (0x8000000000000000#64 + BitVec.ofNat 64 k') ^^^ 0x8000000000000000#64
        else BitVec.zeroExtend 64 7#32) <<< 1 = BitVec.ofNat 64 (2 * k'))
      (hjv : BitVec.zeroExtend 64 (BitVec.zeroExtend 32
        (word16OfBytesLE (readSlice statesFromPbJtAtom.bytes (2 * k') 2) 0)) = v)
      (hcase : (k' = 1 ∧ v = 0xed#64) ∨ (k' = 2 ∧ v = 0x57#64) ∨ (k' = 3 ∧ v = 0x85#64) ∨
        (k' = 4 ∧ v = 0x1a#64) ∨ (k' = 5 ∧ v = 0x128#64) ∨ (k' = 6 ∧ v = 0x145#64) ∨
        (k' = 8 ∧ v = 0x18f#64) ∨ (k' = 9 ∧ v = 0x47#64) ∨ (k' = 10 ∧ v = 0x16e#64))
      (hnext' : (ctx ∗ ptsToU64 pbPtr .full (0x8000000000000000#64 + BitVec.ofNat 64 k') ∗ R) ⊢
        wpBlock onExit (statesFromPbV2Cfg deps) spqrStatesFromPbIR allocaBase
          (statesFromPbV2Post m deps allocaBase pbPtr sretPtr pb physAvail slotsAvail)
          (tagged2ArgBlock k') [.i64 pbPtr, .i64 sretPtr]
          (statesFromPbV2TailPost m deps pbPtr sretPtr pb physAvail slotsAvail)) :
      (ctx ∗ ptsToU64 pbPtr .full (0x8000000000000000#64 + BitVec.ofNat 64 k') ∗ R) ⊢
        SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 0
          [.i64 sretPtr, .i64 pbPtr, .i64 x1, .i64 x2, .i64 x3, .i64 x4, .i64 x5, .i64 x6,
           .v128 v0, .v128 v1, .v128 v2, .v128 v3, .v128 v4] := by
    refine wp_entry_b0_to_b2 deps allocaBase pbPtr sretPtr _
      x1 x2 x3 x4 x5 x6 v0 v1 v2 v3 v4 R pb physAvail slotsAvail hne ?_
    iStart as [#hctx hpb0 hR]
    iDestruct (statesFromPbJt_entry hro k' hbl) with [#hctx] as #hjt
    have hjtLen : (readSlice statesFromPbJtAtom.bytes (2 * k') 2).length = 2 := readSlice_length hbl
    wp_steps
    simp only [hidx, statesFromPbV2Cfg_symAddr_14 deps]
    iApply (VDec.V2.wpOpsG_load (A := VDec.V2.arm64V2Arch) (dq := .discarded)
      (bs := readSlice statesFromPbJtAtom.bytes (2 * k') 2) hjtLen)
    iSplitL []; · iExact #hjt
    iIntros _hjt; wp_steps; rw [hjv]; dsimp only [spqrStatesFromPb_ir_2]; wp_switch
    all_goals (
      intros
      rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      all_goals (first
        | (dsimp only [VDec.IR.envGetList, VDec.IR.envGet]; iApply (hnext'); iFrame!)
        | (exfalso; simp_all)))
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact go 1 0xed#64 (by decide) (by decide) (by decide) (by decide) (by simp) hnext
  · exact go 2 0x57#64 (by decide) (by decide) (by decide) (by decide) (by simp) hnext
  · exact go 3 0x85#64 (by decide) (by decide) (by decide) (by decide) (by simp) hnext
  · exact go 4 0x1a#64 (by decide) (by decide) (by decide) (by decide) (by simp) hnext
  · exact go 5 0x128#64 (by decide) (by decide) (by decide) (by decide) (by simp) hnext
  · exact go 6 0x145#64 (by decide) (by decide) (by decide) (by decide) (by simp) hnext
  · exact go 8 0x18f#64 (by decide) (by decide) (by decide) (by decide) (by simp) hnext
  · exact go 9 0x47#64 (by decide) (by decide) (by decide) (by decide) (by simp) hnext
  · exact go 10 0x16e#64 (by decide) (by decide) (by decide) (by decide) (by simp) hnext

/-- Dispatch `B0 -> B2 -> B44` for untagged Arm 7 (`Ct1Sampled`). -/
theorem wp_entry_arm7 {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (allocaBase : Nat → BitVec 64) (pbPtr sretPtr w0 : BitVec 64)
    (x1 x2 x3 x4 x5 x6 : BitVec 64) (v0 v1 v2 v3 v4 : BitVec 128)
    (R : SepProp) (pb : V1State) (physAvail slotsAvail : Nat)
    (hro : ctx ⊢ RODataAtomLoaded statesFromPbJtAtom pl)
    (hne2 : w0 ≠ nicheMinus2Word)
    (hge11 : 11 ≤ (w0 ^^^ 0x8000000000000000#64).toNat)
    (hnext : (ctx ∗ ptsToU64 pbPtr .full w0 ∗ R) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 44
        [.i64 pbPtr, .i64 w0, .i64 sretPtr]) :
    (ctx ∗ ptsToU64 pbPtr .full w0 ∗ R) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 0
        [.i64 sretPtr, .i64 pbPtr, .i64 x1, .i64 x2, .i64 x3, .i64 x4, .i64 x5, .i64 x6,
         .v128 v0, .v128 v1, .v128 v2, .v128 v3, .v128 v4] := by
  refine wp_entry_b0_to_b2 deps allocaBase pbPtr sretPtr w0
    x1 x2 x3 x4 x5 x6 v0 v1 v2 v3 v4 R pb physAvail slotsAvail hne2 ?_
  iStart as [#hctx hpb0 hR]
  iDestruct (statesFromPbJt_entry hro 7 (by decide)) with [#hctx] as #hjt
  have hcc : Arm64.ConditionHolds .CC
      (AtomSep.subPState (w0 ^^^ 0x8000000000000000#64) 11#64) = false :=
    csel_cc_ge11 _ hge11
  wp_steps
  simp only [hcc, Bool.false_eq_true, ↓reduceIte,
    show BitVec.zeroExtend 64 7#32 <<< 1 = BitVec.ofNat 64 (2 * 7) by decide,
    statesFromPbV2Cfg_symAddr_14 deps]
  wp_steps
  have hjv7 : BitVec.zeroExtend 64 (BitVec.zeroExtend 32
      (word16OfBytesLE (readSlice statesFromPbJtAtom.bytes (2 * 7) 2) 0)) = 225#64 := by decide
  dsimp only [spqrStatesFromPb_ir_2]; wp_switch
  all_goals (
    intros
    try simp [hjv7] at *
    try (dsimp only [VDec.IR.envGetList, VDec.IR.envGet]; iApply (hnext); iFrame!))

/-! ## 2. Arm 0: `KeysUnsampled` (`B3`, 19 blocks) -/

section Arm0Helpers

variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  (c : StatesV2Ctx (F := F) (onExit := onExit) (pl := pl) (ctx := ctx) (m := m))

omit [SepPersistent ctx] in
private theorem wp_arm0_err_86 (x28 : BitVec 64) (pa sa : Nat)
    (hok : c.errOk .stateDecode pa sa) :
    (ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 0xe0 ∗ m.Heap pa sa ∗
      ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 86 [.i64 c.sretPtr, .i64 x28] := by
  iStart as [hsretU hpb hheap ha0 ha1]
  v2_split_u hsretU, c.sretPtr, [8, 8, 16, 0x380] => [hs0 [hs8 [hs10 hsTail]]]
  v2_step_jmp spqrStatesFromPb_ir_86
  v2_step_jmp spqrStatesFromPb_ir_87
  iApply (wp_err_443 c.deps c.allocaBase c.pbPtr c.sretPtr c.pb .stateDecode
    c.physAvail c.slotsAvail pa sa c.hsret hok.1 hok.2.1 hok.2.2)
  iFrame!
  iApply (pack_stateDecode_3u64 c.sretPtr vecNoneNicheWord x28 c.hsret)
  iFrame!

private theorem arm0_b249 (bufMk dstRk dstMk : BitVec 64)
    (v : V1State.Chunked.KeysUnsampled) (u : V1State.Unchunked.KeysUnsampled)
    (a : ProtoAuthenticator) (pa sa : Nat)
    (g1 g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 g12 g13 g14 : BitVec 64) (gv3 gv4 : BitVec 128)
    (hpb : c.pb.innerState = some (.keysUnsampled v))
    (huc : v.uc = some u) (hauth : u.auth = some a)
    (hrk_len63 : a.rootKey.length < 2 ^ 63)
    (hpa : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa)
    (hsa : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa) :
    (c.base pa sa ∗ ptsToUninit c.a0 224 ∗ W0 c.a0 224 dstRk ∗ U0 c.a0 232 2080 ∗
      ptsTo c.a1 .full (leBytes64 bufMk) ∗
      ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey) ⊢
      c.wp 249 [.i64 (BitVec.ofNat 64 a.rootKey.length), .i64 (BitVec.ofNat 64 a.macKey.length),
        .i64 c.sretPtr, .i64 g1, .i64 g2, .i64 g3, .i64 g4, .v128 gv3, .i64 dstMk,
        .i64 u.epoch, .i64 g5, .i64 g6, .i64 g7, .i64 g8, .i64 g9, .i64 g10,
        .i64 g11, .i64 g12, .i64 g13, .i64 g14, .v128 gv4] := by
  v2_unfold
  iStart as [[#hctx [hsretU [hpbU hheap]]] ha0a ha0_224 ha0b ha1m hcrk hcmk]
  v2_step_br spqrStatesFromPb_ir_249
  wp_br_false (addPState_eq_false_of_lt63 hrk_len63)
  v2_step_jmp spqrStatesFromPb_ir_250
  v2_reclaim [ha0a ha0_224 ha0b] => ha0all
  iDestruct (Entails.of_eq (split_alloca0_okStage c.a0)) with [ha0all] as
    [hgaps [hu94 [hua8 [hubc [huc0 [hud8 [huf0 [hu100 [hu250 [hu360 hu770]]]]]]]]]]
  iMaterialize hu94 as ⟨%b94, %hb94, hb94p⟩
  iMaterialize hua8 as ⟨%ba8, %hba8, hba8p⟩
  iMaterialize hubc as ⟨%bbc, %hbbc, hbbcp⟩
  iMaterialize huc0 as ⟨%bc0, %hbc0, hbc0p⟩
  iMaterialize hud8 as ⟨%bd8, %hbd8, hbd8p⟩
  iMaterialize huf0 as ⟨%bf0, %hbf0, hbf0p⟩
  iMaterialize hu100 as ⟨%s100, %hs100, hs100p⟩
  iMaterialize hu250 as ⟨%s250, %hs250, hs250p⟩
  iMaterialize hu360 as ⟨%s360, %hs360, hs360p⟩
  iMaterialize hu770 as ⟨%s770, %hs770, hs770p⟩
  rw [leBytes64_word64_exact ba8 hba8, leBytes64_word64_exact bc0 hbc0,
    leBytes64_word64_exact bd8 hbd8, leBytes64_word64_exact bf0 hbf0]
  iApply (wp_ok_429 c.deps c.allocaBase c.pbPtr c.sretPtr
    dstRk _ _ _ _ _ 2#64 (BitVec.ofNat 64 a.rootKey.length) _
    (BitVec.ofNat 64 a.rootKey.length) (BitVec.ofNat 64 a.macKey.length) dstMk
    (BitVec.ofNat 64 a.macKey.length) u.epoch _ _ _ _ _ _ _ _ _ _ _ _ _ _
    b94 (word64OfBytesLE ba8 0) bbc (word64OfBytesLE bc0 0)
    (word64OfBytesLE bd8 0) (word64OfBytesLE bf0 0)
    s100 s250 s360 s770 bufMk
    (ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey)
    c.pb c.physAvail c.slotsAvail pa sa c.hab c.hsret hb94 hbbc hs100 hs250 hs360 hs770 hpa hsa ?_)
  · dsimp only [V2OkStageOwn]; v2_frame!
  · have hres : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb =
        .ok (.keysUnsampled { uc := { epoch := u.epoch, auth := Authenticator.fromPb a } }) := by
      simp [States.from_pb, hpb,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.from_pb, huc,
        CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.from_pb, hauth,
        spqrAuthApi, Bind.bind, Except.bind, Functor.map, Except.map]
    rw [hres]
    refine (show ∀ rb : MachineRegs, rb.x20 = 2#64 →
        rb.x18 = BitVec.ofNat 64 a.rootKey.length → rb.x9 = dstRk →
        rb.x12 = BitVec.ofNat 64 a.rootKey.length → rb.x30 = BitVec.ofNat 64 a.macKey.length →
        rb.x16 = dstMk → rb.x7 = BitVec.ofNat 64 a.macKey.length → rb.x13 = u.epoch →
        (V2SretWritten c.sretPtr rb b94 (word64OfBytesLE ba8 0) bbc (word64OfBytesLE bc0 0)
          (word64OfBytesLE bd8 0) (word64OfBytesLE bf0 0) s100 s250 s360 s770 bufMk ∗
          (ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey)) ⊢
          StatesResultOwn (F := F) m.Block c.sretPtr .full
            (.ok (.keysUnsampled { uc := { epoch := u.epoch, auth := Authenticator.fromPb a } }))
        from fun rb hx20 hx18 hx9 hx12 hx30 hx16 hx7 hx13 => ?_)
      _ rfl rfl rfl rfl rfl rfl rfl rfl
    have hs8_48 : (c.sretPtr + 8#64).toNat + 48 ≤ 2 ^ 64 := add_ofNat_bound c.hsret (by decide)
    have hrk := pack_cloned_byteVec m (c.sretPtr + 8#64) dstRk a.rootKey (by omega)
    have hmk := pack_cloned_byteVec m (c.sretPtr + 0x20#64) dstMk a.macKey (add_ofNat_bound c.hsret (by decide))
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hrk hmk
    have htail := pack_tail_040 c.sretPtr rb b94 (word64OfBytesLE ba8 0) bbc
      (word64OfBytesLE bc0 0) (word64OfBytesLE bd8 0) (word64OfBytesLE bf0 0)
      s100 s250 s360 s770 bufMk hs100 hs250 hs360 hs770
    dsimp only [V2SretWritten, StatesResultOwn, StatesOwn,
      UnchunkedKeysUnsampledOwn, AuthenticatorOwn, Authenticator.fromPb]
    simp only [hx20, hx18, hx9, hx12, hx30, hx16, hx7, hx13,
      BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    sep_rw [htail]; sep_rw [hrk]; sep_rw [hmk]
    simp only [sepExists_sepConj_left, sepExists_sepConj_right]
    apply sepExists_mono; intro tail
    refine Entails.trans
      (show _ ⊢ ⌜tail.length = 864⌝ ∗
        (ptsToU64 c.sretPtr .full 2#64 ∗
          ((SpqrByteVecOwn m.Block (c.sretPtr + 8#64) .full a.rootKey ∗
            SpqrByteVecOwn m.Block (c.sretPtr + 0x20#64) .full a.macKey) ∗
            ptsToU64 (c.sretPtr + 0x38#64) .full u.epoch) ∗
          ptsTo (c.sretPtr + 0x40#64) .full tail) by sep_perm) ?_
    apply pure_sepConj_elim_left; intro htl
    refine pure_sepConj_intro_left ⟨c.hsret, htl⟩ (sepConj_mono_right _ (sepConj_mono_left _ ?_))
    exact pure_sepConj_intro_left (add_ofNat_bound c.hsret (by decide))
      (sepConj_mono_left _ (pure_sepConj_intro_left hs8_48 Entails.rfl))

private theorem arm0_b237 (bufRk bufMk dstRk : BitVec 64) (capRk capMk : Nat)
    (v : V1State.Chunked.KeysUnsampled) (u : V1State.Unchunked.KeysUnsampled)
    (a : ProtoAuthenticator) (pa1 sa1 : Nat)
    (g2 g3 g4 g5 g6 g7 g8 g9 g10 g11 : BitVec 64) (gv3 gv4 : BitVec 128)
    (hpb : c.pb.innerState = some (.keysUnsampled v))
    (huc : v.uc = some u) (hauth : u.auth = some a)
    (hmk_max : a.macKey.length ≤ MAX_MALLOC_REQ)
    (vrk : VecProps bufRk a.rootKey capRk) (vmk : VecProps bufMk a.macKey capMk)
    (hpa1 : optAllocPhysCost a.macKey.length ≤ pa1)
    (hsa1 : optAllocSlotsCost a.macKey.length ≤ sa1)
    (hpaF : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa1 - optAllocPhysCost a.macKey.length)
    (hsaF : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa1 - optAllocSlotsCost a.macKey.length) :
    (c.base pa1 sa1 ∗ ptsToUninit c.a0 224 ∗ W0 c.a0 224 dstRk ∗ U0 c.a0 232 2080 ∗
      ptsTo c.a1 .full (leBytes64 bufMk) ∗
      ClonedVecBuf m dstRk a.rootKey ∗
      IteBuf m bufRk a.rootKey capRk ∗ IteBuf m bufMk a.macKey capMk) ⊢
      c.wp 237 [.i64 (BitVec.ofNat 64 a.rootKey.length), .i64 (BitVec.ofNat 64 a.macKey.length),
        .i64 (BitVec.ofNat 64 capRk), .i64 u.epoch, .i64 (BitVec.ofNat 64 capMk),
        .i64 bufRk, .i64 c.sretPtr, .i64 g2, .i64 g3, .i64 g4, .i64 g5, .v128 gv3,
        .i64 u.epoch, .i64 g6, .i64 g7, .i64 g8, .i64 g9, .i64 g10, .i64 g11, .v128 gv4] := by
  have hrk_len63 : a.rootKey.length < 2 ^ 63 := lt_of_le_of_lt vrk.hle vrk.hc63
  set pa2 := pa1 - optAllocPhysCost a.macKey.length
  set sa2 := sa1 - optAllocSlotsCost a.macKey.length
  have h245 : ∀ (dstMk f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 : BitVec 64) (fv3 fv4 : BitVec 128),
      (c.base pa2 sa2 ∗ ptsToUninit c.a0 224 ∗ W0 c.a0 224 dstRk ∗ U0 c.a0 232 2080 ∗
        ptsTo c.a1 .full (leBytes64 bufMk) ∗
        ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
        IteBuf m bufRk a.rootKey capRk ∗ IteBuf m bufMk a.macKey capMk) ⊢
      c.wp 245 [.i64 (BitVec.ofNat 64 capRk), .i64 (BitVec.ofNat 64 capMk), .i64 bufRk,
        .i64 dstMk, .i64 u.epoch, .i64 (BitVec.ofNat 64 a.rootKey.length),
        .i64 (BitVec.ofNat 64 a.rootKey.length), .i64 (BitVec.ofNat 64 a.macKey.length),
        .i64 c.sretPtr, .i64 f3, .i64 f4, .i64 f5, .i64 f6, .v128 fv3, .i64 u.epoch,
        .i64 f7, .i64 f8, .i64 f9, .i64 f10, .i64 f11, .i64 f12, .v128 fv4] := by
    intro dstMk f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 fv3 fv4
    have h247 : ∀ (q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 : BitVec 64) (qv3 qv4 : BitVec 128),
        (c.base pa2 sa2 ∗ ptsToUninit c.a0 224 ∗ W0 c.a0 224 dstRk ∗ U0 c.a0 232 2080 ∗
          ptsTo c.a1 .full (leBytes64 bufMk) ∗
          ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗
          IteBuf m bufMk a.macKey capMk) ⊢
        c.wp 247 [.i64 (BitVec.ofNat 64 capMk), .i64 (BitVec.ofNat 64 a.rootKey.length),
          .i64 dstMk, .i64 u.epoch, .i64 (BitVec.ofNat 64 a.rootKey.length),
          .i64 (BitVec.ofNat 64 a.macKey.length), .i64 c.sretPtr,
          .i64 q3, .i64 q4, .i64 q5, .i64 q6, .v128 qv3, .i64 u.epoch,
          .i64 q7, .i64 q8, .i64 q9, .i64 q10, .i64 q11, .i64 q12, .i64 q13, .i64 q14, .v128 qv4] := by
      intro q3 q4 q5 q6 q7 q8 q9 q10 q11 q12 q13 q14 qv3 qv4
      v2_unfold
      iStart as [[#hctx [hsretU [hpbU hheap]]] ha0a ha0_224 ha0b ha1m hcrk hcmk hmkB]
      v2_step_br spqrStatesFromPb_ir_247
      v2_opt_dealloc_ite hctx, c.deps, m, bufMk, a.macKey, capMk, vmk, pa2, sa2, hmkB, hheap,
        spqrStatesFromPb_ir_248 => (
          iApply (arm0_b249 c bufMk dstRk dstMk v u a pa2 sa2
            _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hpb huc hauth hrk_len63 hpaF hsaF)
          v2_frame!)
    v2_unfold
    iStart as [[#hctx [hsretU [hpbU hheap]]] ha0a ha0_224 ha0b ha1m hcrk hcmk hrkB hmkB]
    v2_step_br spqrStatesFromPb_ir_245
    v2_opt_dealloc_ite hctx, c.deps, m, bufRk, a.rootKey, capRk, vrk, pa2, sa2, hrkB, hheap,
      spqrStatesFromPb_ir_246 => (
        iApply (h247 _ _ _ _ _ _ _ _ _ _ _ _ _ _); v2_frame!)
  v2_unfold
  iStart as [[#hctx [hsretU [hpbU hheap]]] ha0a ha0_224 ha0b ha1m hcrk hrkB hmkB]
  v2_step_br spqrStatesFromPb_ir_237
  v2_clone_vec_fast hctx, c.deps, m, bufMk, a.macKey, capMk, vmk, pa1, sa1, hheap, hmkB,
    hmk_max, hpa1, hsa1, spqrStatesFromPb_ir_244, spqrStatesFromPb_ir_238,
    spqrStatesFromPb_ir_239, dstMk, hcmk => (
      iApply (h245 dstMk _ _ _ _ _ _ _ _ _ _ _ _); v2_frame!)

end Arm0Helpers

/-- Arm 0 (`KeysUnsampled`, `B3`): full V2 proof from `B3` to `B444`. -/
theorem wp_arm0_keysUnsampled {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (allocaBase : Nat → BitVec 64) (pbPtr sretPtr : BitVec 64)
    (x1 x2 x3 x4 x5 x6 u1 u2 : BitVec 64) (v3 v4 : BitVec 128)
    (pb : V1State) (v : V1State.Chunked.KeysUnsampled) (physAvail slotsAvail : Nat)
    (hab : AllocaBaseBoundsOk spqrStatesFromPbIR.allocas allocaBase)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hpb : pb.innerState = some (.keysUnsampled v))
    (hphys : statesFromPbPhysNeed deps pb ≤ physAvail)
    (hslots : statesFromPbSlotsNeed deps pb ≤ slotsAvail)
    (hmax : V1StateAuthMaxOk pb) :
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗
      ptsToU64 pbPtr .full 0x8000000000000000#64 ∗
      ChunkedKeysUnsampledPBOwn m.Block (pbPtr + 8#64) .full v ∗
      (∃ₛ tail : List (BitVec 8), ⌜tail.length = 160⌝ ∗ ptsTo (pbPtr + 0x40#64) .full tail) ∗
      m.Heap physAvail slotsAvail ∗
      ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 3
        [.i64 pbPtr, .i64 sretPtr, .i64 x1, .i64 pbPtr, .i64 x2, .v128 v3,
         .i64 x4, .i64 x5, .i64 u1, .i64 u2, .i64 x3, .i64 x6, .v128 v4] := by
  let c : StatesV2Ctx (F := F) (onExit := onExit) (pl := pl) (ctx := ctx) (m := m) :=
    ⟨deps, allocaBase, pbPtr, sretPtr, pb, physAvail, slotsAvail, hab, hsret⟩
  dsimp only [ChunkedKeysUnsampledPBOwn, OptUnchunkedKeysUnsampledPBOwn, ptsToU64]
  iStart as [#hctx hsretU hpb0 hchunk htail hheap ha0 ha1]
  iDestruct htail as ⟨%tail160, %htl160, htail⟩
  rcases huc : v.uc with _ | u
  · dsimp only
    iDestruct hchunk as ⟨%ucTail, %hucP, huc0, huc8⟩
    have hucTl : ucTail.length = 48 := hucP.2
    v2_step_br spqrStatesFromPb_ir_3; wp_br_t
    v2_reclaim [hpb0 huc0 huc8 htail] => hpbU
    have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.from_pb, huc]
    iApply (wp_arm0_err_86 c pbPtr physAvail slotsAvail
      ⟨herr, by dsimp only [c]; omega, by dsimp only [c]; omega⟩)
    v2_frame!
  · dsimp only [UnchunkedKeysUnsampledPBOwn, OptProtoAuthenticatorOwn]
    iDestruct hchunk as [%hucBnd [hauthOwn hepoch]]
    rcases hauth : u.auth with _ | a
    · dsimp only
      iDestruct hauthOwn as ⟨%aTail, %haP, ha0w, ha8w⟩
      have haTl : aTail.length = 40 := haP.2
      dsimp only [ptsToU64]
      v2_step_br spqrStatesFromPb_ir_3; wp_br_f
      v2_step_br spqrStatesFromPb_ir_4; wp_br_t
      v2_reclaim [hpb0 ha0w ha8w hepoch htail] => hpbU
      have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
        simp [States.from_pb, hpb,
          CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.from_pb, huc,
          CryptoVerification.LibsignalSpqrV1.Unchunked.SendEk.KeysUnsampled.from_pb, hauth,
          Bind.bind, Except.bind, Functor.map, Except.map]
      iApply (wp_arm0_err_86 c pbPtr physAvail slotsAvail
        ⟨herr, by dsimp only [c]; omega, by dsimp only [c]; omega⟩)
      v2_frame!
    · dsimp only [ProtoAuthenticatorOwn]
      iDestruct hauthOwn as [%haBnd [hrkOwn hmkOwn]]
      iDestruct (v2_unpack_byteVec m (pbPtr + 8#64) a.rootKey) with [hrkOwn] as
        ⟨%capRk, %bufRk, %vrk, hcapRk, hbufRk, hlenRk, hrkBuf⟩
      iDestruct (v2_unpack_byteVec m ((pbPtr + 8#64) + 0x18#64) a.macKey) with [hmkOwn] as
        ⟨%capMk, %bufMk, %vmk, hcapMk, hbufMk, hlenMk, hmkBuf⟩
      have ⟨hrk_max, hmk_max⟩ : a.rootKey.length ≤ MAX_MALLOC_REQ ∧ a.macKey.length ≤ MAX_MALLOC_REQ := by
        simpa [V1StateAuthMaxOk, OptAuthMaxOk, hpb, huc, hauth] using hmax
      have hneedP : statesFromPbPhysNeed deps pb =
          optAllocPhysCost a.rootKey.length + optAllocPhysCost a.macKey.length := by
        simp [statesFromPbPhysNeed, hpb, huc, hauth,
          StatesFromPbCommon.optInlineAuthPhys, inlineAuthPhysCost]
      have hneedS : statesFromPbSlotsNeed deps pb =
          optAllocSlotsCost a.rootKey.length + optAllocSlotsCost a.macKey.length := by
        simp [statesFromPbSlotsNeed, hpb, huc, hauth,
          StatesFromPbCommon.optInlineAuthSlots, inlineAuthSlotsCost]
      dsimp only [ptsToU64]
      v2_step_br spqrStatesFromPb_ir_3
      wp_branch hbr1
      · exfalso; exact ofNat64_ne_nicheMinus2 vrk.hc63
          (beq_iff_eq.mpr ((addPState_eq_iff _ _).mp hbr1))
      · clear hbr1
        v2_step_br spqrStatesFromPb_ir_4
        wp_br_false (addPState_eq_false_of_lt63 vrk.hc63)
        v2_step_br spqrStatesFromPb_ir_5
        v2_reclaim [hpb0 hcapRk hbufRk hlenRk hcapMk hbufMk hlenMk hepoch htail] => hpbU
        v2_split_u ha0, allocaBase 0, [224, 8, 2080] => [ha0a [ha0_224 ha0b]]
        v2_clone_vec_fast hctx, deps, m, bufRk, a.rootKey, capRk, vrk, physAvail, slotsAvail,
          hheap, hrkBuf, hrk_max, (by omega), (by omega),
          spqrStatesFromPb_ir_236, spqrStatesFromPb_ir_6, spqrStatesFromPb_ir_7, dstRk, hcrk => (
            iApply (arm0_b237 c bufRk bufMk dstRk capRk capMk v u a
              (physAvail - optAllocPhysCost a.rootKey.length)
              (slotsAvail - optAllocSlotsCost a.rootKey.length)
              _ _ _ _ _ _ _ _ _ _ _ _ hpb huc hauth hmk_max vrk vmk
              (by omega) (by omega)
              (by dsimp only [c]; omega) (by dsimp only [c]; omega))
            v2_frame!)

/-! ## 3. Arm 3: `Ct1Received` (`B36`, 22 blocks) -/

section Arm3Helpers

variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  (c : StatesV2Ctx (F := F) (onExit := onExit) (pl := pl) (ctx := ctx) (m := m))

omit [SepPersistent ctx] in
private theorem arm3_b222 (w0 w1 w2 : BitVec 64) (err : Error) (pa sa : Nat)
    (hok : c.errOk err pa sa) :
    (ptsToUninit c.sretPtr 0x3a0 ∗ SpqrErrWitness w0 w1 w2 err ∗ ptsToUninit c.pbPtr 0xe0 ∗
      ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗ m.Heap pa sa) ⊢
      c.wp 222 [.i64 c.sretPtr, .i64 w1, .i64 w2, .i64 w0] := by
  iStart as [hsretU hwit hpbU ha0 ha1 hheap]
  v2_split_u hsretU, c.sretPtr, [8, 8, 16, 0x380] => [hs0 [hs8 [hs16 hsTail]]]
  v2_step_jmp spqrStatesFromPb_ir_222
  iApply (wp_err_443 c.deps c.allocaBase c.pbPtr c.sretPtr c.pb err
    c.physAvail c.slotsAvail pa sa c.hsret hok.1 hok.2.1 hok.2.2)
  iFrame!
  have hpk := pack_spqrErr_3u64 (c.sretPtr + 8#64) w0 w1 w2 err
    (add_ofNat_bound c.hsret (by decide))
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hpk
  iApply (hpk); dsimp only [ptsToU64]; iFrame!

private theorem arm3_b156 (v : V1State.Chunked.Ct1Received) (ekW0 w0 w1 w2 : BitVec 64)
    (ekTail48 : List (BitVec 8)) (err : Error) (pa sa : Nat)
    (hek48 : ekTail48.length = 48) (hok : c.errOk err pa sa) :
    (c.base pa sa ∗ SpqrErrWitness w0 w1 w2 err ∗
      ptsToUninit c.a0 1504 ∗ W0 c.a0 1504 ekW0 ∗ P0 c.a0 1512 ekTail48 ∗
      OptEncHeap m.Block v.sendingEk ekW0 ekTail48 ∗
      U0 c.a0 1560 752 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 156 [.i64 c.sretPtr, .i64 w1, .i64 w2, .i64 w0] := by
  v2_unfold
  iStart as [[#hctx [hsretU [hpbU hheap]]] hwit ha0a h1504 h1512 hekH ha0b ha1]
  v2_step_br spqrStatesFromPb_ir_156
  rcases hsek : v.sendingEk with _ | epb
  · dsimp only [OptEncHeap]; iDestruct hekH as %hw0; subst hw0; wp_br_t
    v2_reclaim [ha0a h1504 h1512 ha0b] => ha0
    iApply (arm3_b222 c w0 w1 w2 err pa sa hok); v2_frame!
  · dsimp only [OptEncHeap]
    iDestruct hekH as ⟨%cap0, %hcapP, hcore⟩; rcases hcapP with ⟨hc0, rfl⟩
    wp_br_false (addPState_eq_false_of_lt63 hc0)
    have hre := v2_repack_optPolyEnc_some m (c.a0 + 1504#64) epb cap0 ekTail48
      (add_ofNat_bound c.hab0 (by decide)) hc0 hek48
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hre
    iDestruct (hre) with [h1504 h1512 hcore] as hproto
    v2_auto_ops spqrStatesFromPb_ir_157
    v2_drop_glue hctx, (dropProtoPolyEncV2_fnSpecAt c.deps (c.a0 + 1504#64)
      (pbToProtoPolyEncoder epb) pa sa), hproto, hheap, (add_ofNat_bound c.hab0 (by decide))
    iIntros ⟨%pa', %hpa', h1504u, hheap⟩
    v2_auto_steps; v2_term spqrStatesFromPb_ir_157; v2_jump_fast
    v2_reclaim [ha0a h1504u ha0b] => ha0
    iApply (arm3_b222 c w0 w1 w2 err pa' sa ⟨hok.1, by omega, hok.2.2⟩); v2_frame!

private theorem arm3_b218 (uc : EkSentCt1Received (spqrAuthApi F)) (up : EkSentUcParts m uc)
    (w1 w2 : BitVec 64) (pa sa : Nat) (hok : c.errOk .stateDecode pa sa) :
    (c.base pa sa ∗ ptsToUninit c.a0 224 ∗ W0 c.a0 224 up.bufCt1 ∗
      U0 c.a0 232 2080 ∗ ptsToUninit c.a1 8 ∗
      (if up.capDk = 0 then emp else ptsToUninit up.bufDk up.capDk ∗ m.Block up.bufDk up.capDk) ∗
      (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1)) ⊢
      c.wp 218 [.i64 (BitVec.ofNat 64 up.capDk), .i64 (BitVec.ofNat 64 up.capCt1),
        .i64 up.bufDk, .i64 c.sretPtr, .i64 w1, .i64 w2] := by
  have h220 : (c.base pa sa ∗ ptsToUninit c.a0 224 ∗ W0 c.a0 224 up.bufCt1 ∗
      U0 c.a0 232 2080 ∗ ptsToUninit c.a1 8 ∗
      (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1)) ⊢
      c.wp 220 [.i64 (BitVec.ofNat 64 up.capCt1), .i64 c.sretPtr, .i64 w1, .i64 w2] := by
    v2_unfold
    iStart as [[#hctx [hsretU [hpbU hheap]]] ha0a h224 ha0b ha1 hctH]
    v2_step_br spqrStatesFromPb_ir_220
    v2_opt_dealloc hctx, c.deps, up.bufCt1, up.capCt1, pa, sa, hctH, hheap, up.ct63, up.ct_ne,
      spqrStatesFromPb_ir_221 => (
        v2_reclaim [ha0a h224 ha0b] => ha0
        iApply (arm3_b222 c _ w1 w2 .stateDecode pa sa hok)
        v2_frame!
        try rw [show BitVec.ofNat 64 up.capCt1 = 0#64 by simp [*]]
        iApply (spqrErrWitness_stateDecode w1 w2); iFrame!)
  v2_unfold
  iStart as [[#hctx [hsretU [hpbU hheap]]] ha0a h224 ha0b ha1 hdkH hctH]
  v2_step_br spqrStatesFromPb_ir_218
  v2_opt_dealloc hctx, c.deps, up.bufDk, up.capDk, pa, sa, hdkH, hheap, up.dk63, up.dk_ne,
    spqrStatesFromPb_ir_219 => (iApply (h220); v2_frame!)

private theorem arm3_b217 (uc : EkSentCt1Received (spqrAuthApi F)) (up : EkSentUcParts m uc)
    (w1 : BitVec 64) (pa sa : Nat) (hok : c.errOk .stateDecode pa sa) :
    (c.base pa sa ∗ ptsToUninit c.a0 224 ∗ W0 c.a0 224 up.bufCt1 ∗
      U0 c.a0 232 2080 ∗ ptsToUninit c.a1 8 ∗
      ptsToUninit up.bufMk up.capMk ∗ m.Block up.bufMk up.capMk ∗
      (if up.capDk = 0 then emp else ptsToUninit up.bufDk up.capDk ∗ m.Block up.bufDk up.capDk) ∗
      (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1)) ⊢
      c.wp 217 [.i64 (BitVec.ofNat 64 up.capMk), .i64 up.bufMk, .i64 (BitVec.ofNat 64 up.capDk),
        .i64 (BitVec.ofNat 64 up.capCt1), .i64 up.bufDk, .i64 c.sretPtr, .i64 w1] := by
  v2_unfold
  iStart as [[#hctx [hsretU [hpbU hheap]]] ha0a h224 ha0b ha1 hmkU hmkB hdkH hctH]
  v2_auto_ops spqrStatesFromPb_ir_217
  v2_dealloc hctx, c.deps, up.bufMk, up.capMk, pa, sa, hmkU, hmkB, hheap, up.mk_ne
  v2_auto_steps; v2_term spqrStatesFromPb_ir_217; v2_jump_fast
  iApply (arm3_b218 c uc up w1 _ pa sa hok); v2_frame!

private theorem arm3_b214 (uc : EkSentCt1Received (spqrAuthApi F)) (up : EkSentUcParts m uc)
    (w1 : BitVec 64) (pa sa : Nat) (hok : c.errOk .stateDecode pa sa) :
    (c.base pa sa ∗ ptsToUninit c.a0 224 ∗ W0 c.a0 224 up.bufCt1 ∗ W0 c.a0 232 up.bufRk ∗
      U0 c.a0 240 2072 ∗ ptsToUninit c.a1 8 ∗ up.dropHeaps) ⊢
      c.wp 214 [.i64 (BitVec.ofNat 64 up.capRk), .i64 (BitVec.ofNat 64 up.capMk), .i64 up.bufMk,
        .i64 (BitVec.ofNat 64 up.capDk), .i64 (BitVec.ofNat 64 up.capCt1),
        .i64 up.bufDk, .i64 c.sretPtr, .i64 w1] := by
  have h216 : (c.base pa sa ∗ ptsToUninit c.a0 224 ∗ W0 c.a0 224 up.bufCt1 ∗
      U0 c.a0 232 2080 ∗ ptsToUninit c.a1 8 ∗
      (if up.capMk = 0 then emp else ptsToUninit up.bufMk up.capMk ∗ m.Block up.bufMk up.capMk) ∗
      (if up.capDk = 0 then emp else ptsToUninit up.bufDk up.capDk ∗ m.Block up.bufDk up.capDk) ∗
      (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1)) ⊢
      c.wp 216 [.i64 (BitVec.ofNat 64 up.capMk), .i64 (BitVec.ofNat 64 up.capDk), .i64 up.bufMk,
        .i64 (BitVec.ofNat 64 up.capCt1), .i64 up.bufDk, .i64 c.sretPtr, .i64 w1] := by
    v2_unfold
    iStart as [[#hctx [hsretU [hpbU hheap]]] ha0a h224 ha0b ha1 hmkH hdkH hctH]
    v2_step_br spqrStatesFromPb_ir_216
    by_cases h0 : up.capMk = 0
    · iDestruct (ite_emp_eq_zero h0) with [hmkH] as _
      wp_br_true (ofNat64_beq_zero_true h0)
      rw [show BitVec.ofNat 64 up.capMk = 0#64 by simp [h0]]
      iApply (arm3_b218 c uc up w1 0#64 pa sa hok); v2_frame!
    · iDestruct (ite_emp_ne_zero h0) with [hmkH] as [h1 h2]
      wp_br_false (ofNat64_beq_zero_false up.mk63 h0)
      iApply (arm3_b217 c uc up w1 pa sa hok); v2_frame!
  dsimp only [EkSentUcParts.dropHeaps]; v2_unfold
  iStart as [[#hctx [hsretU [hpbU hheap]]] ha0a h224 h232 ha0b ha1 [hrkH [hmkH [hdkH hctH]]]]
  v2_step_br spqrStatesFromPb_ir_214
  v2_opt_dealloc hctx, c.deps, up.bufRk, up.capRk, pa, sa, hrkH, hheap, up.rk63, up.rk_ne,
    spqrStatesFromPb_ir_215 => (v2_reclaim [h232 ha0b] => ha0b; iApply (h216); v2_frame!)

private theorem arm3_b40 (uc : EkSentCt1Received (spqrAuthApi F)) (up : EkSentUcParts m uc)
    (w1 : BitVec 64) (pa sa : Nat) (hok : c.errOk .stateDecode pa sa) :
    (c.base pa sa ∗ ptsToUninit c.a0 200 ∗ W0 c.a0 200 up.bufMk ∗ U0 c.a0 208 16 ∗
      W0 c.a0 224 up.bufCt1 ∗ W0 c.a0 232 up.bufRk ∗ U0 c.a0 240 2072 ∗
      ptsToUninit c.a1 8 ∗ up.dropHeaps) ⊢
      c.wp 40 [.i64 (BitVec.ofNat 64 up.capRk), .i64 (BitVec.ofNat 64 up.capMk),
        .i64 (BitVec.ofNat 64 up.capDk), .i64 (BitVec.ofNat 64 up.capCt1),
        .i64 up.bufDk, .i64 c.sretPtr, .i64 w1] := by
  have h42 : (c.base pa sa ∗ ptsToUninit c.a0 200 ∗ W0 c.a0 200 up.bufMk ∗ U0 c.a0 208 16 ∗
      W0 c.a0 224 up.bufCt1 ∗ U0 c.a0 232 2080 ∗ ptsToUninit c.a1 8 ∗
      (if up.capMk = 0 then emp else ptsToUninit up.bufMk up.capMk ∗ m.Block up.bufMk up.capMk) ∗
      (if up.capDk = 0 then emp else ptsToUninit up.bufDk up.capDk ∗ m.Block up.bufDk up.capDk) ∗
      (if up.capCt1 = 0 then emp else ptsToUninit up.bufCt1 up.capCt1 ∗ m.Block up.bufCt1 up.capCt1)) ⊢
      c.wp 42 [.i64 (BitVec.ofNat 64 up.capMk), .i64 (BitVec.ofNat 64 up.capDk),
        .i64 (BitVec.ofNat 64 up.capCt1), .i64 up.bufDk, .i64 c.sretPtr, .i64 w1] := by
    v2_unfold
    iStart as [[#hctx [hsretU [hpbU hheap]]] ha0a h200 ha0m h224 ha0b ha1 hmkH hdkH hctH]
    v2_step_br spqrStatesFromPb_ir_42
    by_cases h0 : up.capMk = 0
    · iDestruct (ite_emp_eq_zero h0) with [hmkH] as _
      wp_br_true (ofNat64_beq_zero_true h0)
      v2_reclaim [ha0a h200 ha0m] => ha0a'
      rw [show BitVec.ofNat 64 up.capMk = 0#64 by simp [h0]]
      iApply (arm3_b218 c uc up w1 0#64 pa sa hok); v2_frame!
    · iDestruct (ite_emp_ne_zero h0) with [hmkH] as [h1 h2]
      wp_br_false (ofNat64_beq_zero_false up.mk63 h0)
      v2_step_jmp spqrStatesFromPb_ir_43
      v2_reclaim [ha0a h200 ha0m] => ha0a'
      iApply (arm3_b217 c uc up w1 pa sa hok); v2_frame!
  dsimp only [EkSentUcParts.dropHeaps]; v2_unfold
  iStart as [[#hctx [hsretU [hpbU hheap]]] ha0a h200 ha0m h224 h232 ha0b ha1 [hrkH [hmkH [hdkH hctH]]]]
  v2_step_br spqrStatesFromPb_ir_40
  v2_opt_dealloc hctx, c.deps, up.bufRk, up.capRk, pa, sa, hrkH, hheap, up.rk63, up.rk_ne,
    spqrStatesFromPb_ir_41 => (v2_reclaim [h232 ha0b] => ha0b; iApply (h42); v2_frame!)

private theorem arm3_b39 (v : V1State.Chunked.Ct1Received)
    (u : V1State.Unchunked.EkSentCt1Received)
    (uc : EkSentCt1Received (spqrAuthApi F)) (up : EkSentUcParts m uc)
    (epb : PolynomialEncoder) (cap0 pa1 sa1 : Nat) (pbBs ekTail48 : List (BitVec 8))
    (hpbBs : pbBs.length = 160) (hek48 : ekTail48.length = 48) (hc0 : cap0 < 2 ^ 63)
    (hpb : c.pb.innerState = some (.ct1Received v)) (huc_eq : v.uc = some u)
    (hucRes : EkSentCt1Received.from_pb (spqrAuthApi F) u = .ok uc)
    (hsek : v.sendingEk = some epb)
    (hrsEk : ∀ o n, o + n ≤ 48 → readSlice pbBs (0x70 + o) n = readSlice ekTail48 o n)
    (hpa1_enc : c.deps.encPhysNeed (pbToProtoPolyEncoder epb) ≤ pa1)
    (hsa1_enc : c.deps.encSlotsNeed (pbToProtoPolyEncoder epb) ≤ sa1)
    (hpa1_fin : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤
      pa1 - c.deps.encPhysNeed (pbToProtoPolyEncoder epb))
    (hsa1_fin : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤
      sa1 - c.deps.encSlotsNeed (pbToProtoPolyEncoder epb)) :
    (ctx ∗ ptsToUninit c.sretPtr 0x3a0 ∗
      ptsToUninit c.pbPtr 8 ∗ P0 c.pbPtr 8 pbBs ∗ U0 c.pbPtr 0xa8 56 ∗
      ptsToUninit c.a0 224 ∗ W0 c.a0 224 up.bufCt1 ∗ W0 c.a0 232 up.bufRk ∗
      U0 c.a0 240 1264 ∗ W0 c.a0 1504 (BitVec.ofNat 64 cap0) ∗ P0 c.a0 1512 ekTail48 ∗
      U0 c.a0 1560 376 ∗ W0 c.a0 1936 (BitVec.ofNat 64 uc.auth.macKey.length) ∗
      U0 c.a0 1944 16 ∗ W0 c.a0 1960 (BitVec.ofNat 64 uc.dk.length) ∗
      U0 c.a0 1968 16 ∗ W0 c.a0 1984 (BitVec.ofNat 64 uc.ct1.length) ∗
      W0 c.a0 1992 uc.epoch ∗ U0 c.a0 2000 312 ∗ ptsToUninit c.a1 8 ∗
      up.liveHeaps ∗ ProtoPolyEncHeap m.Block (pbToProtoPolyEncoder epb) cap0 (ekTail48.take 44) ∗
      m.Heap pa1 sa1) ⊢
      c.wp 39 [.i64 c.pbPtr, .i64 (BitVec.ofNat 64 cap0), .i64 up.bufMk,
        .i64 (BitVec.ofNat 64 up.capRk), .i64 (BitVec.ofNat 64 up.capMk), .i64 c.sretPtr,
        .i64 (BitVec.ofNat 64 up.capCt1), .i64 (BitVec.ofNat 64 up.capDk),
        .i64 (BitVec.ofNat 64 uc.auth.rootKey.length), .i64 up.bufDk] := by
  v2_unfold
  iStart as [#hctx hsretU hpb0 hpbBsP hpbTail ha0_224 hu224 hu232 ha0_240 h1504 h1512
    ha0_1560 hlM hu1944 hlD hu1968 hlC hep ha0_2000 ha1 hucH hcoreH hheap]
  v2_split_u ha0_224, c.a0, [112, 8, 32, 8, 24, 8, 8, 8, 16] =>
    [ha0_0 [hu112 [ha0_120 [hu152 [ha0_160 [hu184 [ha0_192 [hu200 ha0_208]]]]]]]]
  v2_split_uo ha0_240, c.a0, 240, [8, 8, 24, 16, 8, 1200] =>
    [hg240 [hu248 [hu256 [hu280 [hu296 ha0_304]]]]]
  iMaterialize hu256 as ⟨%u24e, %hu24e, h256⟩
  v2_auto_ops spqrStatesFromPb_ir_39
  rw [hrsEk 1 16 (by decide), hrsEk 16 8 (by decide),
    hrsEk 24 16 (by decide), hrsEk 40 8 (by decide)]
  have hpk := v2_pack_protoPolyEnc_copy m (c.a0 + 248#64) epb cap0 u24e ekTail48
    (add_ofNat_bound c.hab0 (by decide)) hc0 hu24e hek48
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hpk
  iDestruct (hpk) with [hu248 h256 hu280 hu296 hcoreH] as hproto248
  v2_reclaim [hpb0 hpbBsP hpbTail] => hpbU
  v2_split_uo ha0_1560, c.a0, 1560, [336, 40] => [ha0_1560 hu1896_40]
  v2_reclaim [hu1896_40 hlM hu1944 hlD hu1968 hlC hep ha0_2000] => ha0_1896all
  v2_split_uo ha0_1896all, c.a0, 1896, [400, 16] => [hu1896_400 hg2296]
  obtain ⟨encRes, hencPb⟩ := polyEncoderFromPb_isOk (pbToProtoPolyEncoder epb)
  iDestruct (polyEncFromPbV2_fnSpecAt c.deps (c.a0 + 1896#64) (c.a0 + 248#64)
    (pbToProtoPolyEncoder epb) encRes pa1 sa1) with [#hctx] as #hcallEnc
  wp_call; iClear hcallEnc
  dsimp only [polyEncFromPbV2Spec, CallSpec.fn2_void, CallSpec.a64, AbiVal.as64]
  v2_splitL [hu1896_400 hproto248 hheap]
  · iSplitL []
    · iPureIntro
      exact ⟨rfl, rfl, hencPb, add_ofNat_bound c.hab0 (by decide),
        add_ofNat_bound c.hab0 (by decide), hpa1_enc, hsa1_enc⟩
    · v2_frame!
  iIntros ⟨%pa2, %sa2, %hpa2P, hencOut, hu248u, hheap⟩
  rcases hpa2P with ⟨hpa2, hsa2⟩
  v2_reclaim [hg240 hu248u ha0_304 h1504 h1512 ha0_1560] => ha0_240'
  rcases encRes with polyErr | enc
  · dsimp only [PolyEncoderFromPbOutOwn, ptsToU64, ptsToU8]
    iDestruct hencOut as [%_he1 [htag2 [hpe hrest]]]
    v2_auto_steps; v2_term spqrStatesFromPb_ir_39; wp_br_f
    simp only [Nat.reduceAdd, Nat.reduceSub]
    v2_reclaim [ha0_240' htag2 hpe hrest hg2296] => ha0_240all
    v2_reclaim [ha0_0 hu112 ha0_120 hu152 ha0_160 hu184 ha0_192] => ha0_200
    iMod (up.reclaimHeaps) with [hucH] as hdropH
    have herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.from_pb,
        huc_eq, hucRes, encoderFromPbStateDecode, hsek, spqrPolyApi, hencPb,
        CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic, Except.mapError,
        Bind.bind, Except.bind, Functor.map, Except.map]
    iApply (arm3_b40 c uc up _ pa2 sa2 ⟨herr, by omega, by omega⟩); v2_frame!
  · dsimp only [PolyEncoderFromPbOutOwn]
    iDestruct (unpack_polyEncoderTag64 m.Block (c.a0 + 1896#64) enc) with [hencOut] as
      ⟨%core388, %pad4, %hcpP, htagP, hcoreP, hpad4p, hencH⟩
    rcases hcpP with ⟨_, hcore, hpad4⟩
    have hm392 : (ptsTo (c.a0 + 1896#64 + 8#64) .full core388 ∗
        ptsTo (c.a0 + 1896#64 + 0x18c#64) .full pad4) ⊢
        ptsTo (c.a0 + 1904#64) .full (core388 ++ pad4) := by
      rw [ptsTo_append (by simp [hcore, hpad4]), hcore]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; exact Entails.rfl
    iDestruct (hm392) with [hcoreP hpad4p] as hsrc392
    dsimp only [ptsToU64]
    v2_auto_steps; v2_term spqrStatesFromPb_ir_39
    wp_branch hbr
    · clear hbr
      generalize hsrc_def : (core388 ++ pad4) = src392
      have h392 : src392.length = 392 := by rw [← hsrc_def]; simp [hcore, hpad4]
      v2_split_uo ha0_160, c.a0, 160, [8, 12, 4] => [hu160 [hg168 hu180]]
      v2_split_uo ha0_208, c.a0, 208, [8, 8] => [hu208 hg216]
      rw [split_a0_240_stage c.a0]
      iDestruct ha0_240' as [hg240 [hu248 [hg576 [hu584 [hu616 [hu632 [hu648 [hu664 [hu680 [hu696
        [hu712 [hu728 [hu744 [hu760 [hu776 [hu792 [hu808 [hu824 [hu840 [hg848 [hu856 [hu880
        [hu888 hg904]]]]]]]]]]]]]]]]]]]]]]]
      iMaterialize hu856 as ⟨%u360lo, %hlo, h856⟩
      iMaterialize hu888 as ⟨%u360hi, %hhi, h888⟩
      v2_step_jmp spqrStatesFromPb_ir_223
      v2_step_jmp spqrStatesFromPb_ir_224
      iMaterialize hu584 as ⟨%u250, %hu250, h584⟩
      iMaterialize hu880 as ⟨%u360m, %hu360m, h880⟩
      simp only [list_headD_eq_getD0]
      iCombine hu664 hu680 hu744 hu760 hu776 hu792 hu808 hu824 h856 as hP1
      iCombine h584 hu616 hu632 hu648 hu696 hu712 hu728 hu840 h880 h888 htagP hsrc392 hg2296 as hP2
      iCombine hP1 hP2 as hStg
      iMod (v2_enc392_stage_finish_L c.a0 (polyEncTag64 enc) u250 u360lo u360m u360hi src392
        hu250 hlo hu360m hhi h392) with
        [hStg] as ⟨%s250, %s360, %s770, %hsP, hs250p, hs360p, hs770p, hg1936⟩
      rcases hsP with ⟨hs250l, hs250d, hs360l, hs360t, hs360r, hs770l⟩
      v2_reclaim [ha0_0 hu112 ha0_120 hu152] => ha0_160m
      v2_split_u ha0_160m, c.a0, [140, 4, 16] => [hg0p [hu140 hg144]]
      v2_reclaim [ha0_192 hu200] => hg192
      v2_reclaim [hg216 hu224] => hg216'
      iMaterialize hu140 as ⟨%b94, %hb94, hb94p⟩
      iMaterialize hu160 as ⟨%ba8, %hba8, hba8p⟩
      iDestruct (ptsTo_bytes8_eq_u64 (c.a0 + 160#64) ba8 hba8) with [hba8p] as hwa8p
      iMaterialize hu248 as ⟨%s100, %hs100, hs100p⟩
      iApply (wp_ok_429 c.deps c.allocaBase c.pbPtr c.sretPtr
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        b94 (word64OfBytesLE ba8 0)
        (leBytes32 (BitVec.zeroExtend 32 ((readSlice src392 0x80 1).getD 0 0#8)))
        (BitVec.ofNat 64 uc.auth.macKey.length) (BitVec.ofNat 64 uc.ct1.length) up.bufRk
        s100 s250 s360 s770 (BitVec.ofNat 64 up.capMk)
        (PolyEncCoreHeap m.Block enc core388 ∗ up.liveHeaps) c.pb c.physAvail c.slotsAvail pa2 sa2
        c.hab c.hsret hb94 (leBytes32_length _) hs100 hs250l hs360l hs770l (by omega) (by omega) ?_)
      · dsimp only [V2OkStageOwn, V2OkStageGaps]; v2_frame!
      · have hres : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb =
            .ok (.ct1Received { uc := uc, sending_ek := enc }) := by
          simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.from_pb,
            huc_eq, hucRes, encoderFromPbStateDecode, hsek, spqrPolyApi, hencPb, Except.mapError,
            CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic, Bind.bind, Except.bind,
            Functor.map, Except.map]
        rw [hres, ← sepConj_assoc]
        refine Entails.trans (AtomSep.sepConj_mono_left _
          (v2_sret_pack_enc008 m.Block c.sretPtr _ _ _ _ _ _ _ _ _ _ _ _ enc core388 pad4
            c.hsret hs250l hs360l hcore hpad4 (polyEncTag64_trunc32 enc) ?_)) ?_
        · rw [hsrc_def]
          refine enc392_sretBytes_eq _ _ s250 s360 src392 h392 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
            (by dsimp only [mkOk429Regs]; rw [zext64_zext32_8])
            (by dsimp only [mkOk429Regs]; exact v2_x28_eq_v1_x28 _ _ _)
            rfl (by dsimp only [mkOk429Regs]; rw [zext64_zext32_8]) hs360r rfl
            (leBytes32_zext8_slice1 src392 0x80 (by omega)) hs360t hs250d rfl
        · have hrk := pack_byteVec_hdr m (c.sretPtr + 0x198#64) uc.auth.rootKey up.capRk up.bufRk
            (add_ofNat_bound c.hsret (by decide)) up.rk_le up.rk63 up.rk_ne up.rk_bnd
          have hmk := pack_byteVec_hdr m (c.sretPtr + 0x1b0#64) uc.auth.macKey up.capMk up.bufMk
            (add_ofNat_bound c.hsret (by decide)) up.mk_le up.mk63 up.mk_ne up.mk_bnd
          have hdk := pack_byteVec_hdr m (c.sretPtr + 0x1c8#64) uc.dk up.capDk up.bufDk
            (add_ofNat_bound c.hsret (by decide)) up.dk_le up.dk63 up.dk_ne up.dk_bnd
          have hct1 := pack_byteVec_hdr m (c.sretPtr + 0x1e0#64) uc.ct1 up.capCt1 up.bufCt1
            (add_ofNat_bound c.hsret (by decide)) up.ct_le up.ct63 up.ct_ne up.ct_bnd
          let htail {v4} := pack_tail_200 c.sretPtr v4 (word64OfBytesLE ba8 0) b94 s100 s250 s770 hs100 (by omega) hs770l
          simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hrk hmk hdk hct1
          dsimp only [EkSentUcParts.liveHeaps, StatesResultOwn, StatesOwn,
            ChunkedCt1ReceivedOwn, UnchunkedEkSentCt1ReceivedOwn, AuthenticatorOwn, mkOk429Regs]
          simp only [show BitVec.zeroExtend 64 5#32 = 5#64 from rfl,
            BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
          iStart as [[hw0 [hEncO [hw198 [hw1a0 [hw1a8 [hw1b0 [hw1b8 [hw1c0 [hw1c8 [hw1d0 [hw1d8 [hw1e0 [hw1e8
            [hw1f0 [hw1f8 [hw200 [hw210 [hw218 [hw230 hw378]]]]]]]]]]]]]]]]]]] [hrkB [hmkB [hdkB hctB]]]]
          iDestruct (htail) with [hw200 hw210 hw218 hw230 hw378] as ⟨%tail, %htl, htlP⟩
          iDestruct (hrk) with [hw198 hw1a0 hw1a8 hrkB] as hrkO
          iDestruct (hmk) with [hw1b0 hw1b8 hw1c0 hmkB] as hmkO
          iDestruct (hdk) with [hw1c8 hw1d0 hw1d8 hdkB] as hdkO
          iDestruct (hct1) with [hw1e0 hw1e8 hw1f0 hctB] as hctO
          iExists tail; iSplitL []; · iPureIntro; exact ⟨c.hsret, htl⟩
          iSplitL [hw0]; · iExact hw0
          iSplitR [htlP]; swap; · iExact htlP
          iSplitL []; · iPureIntro; exact add_ofNat_bound c.hsret (by decide)
          iSplitL [hEncO]; · iExact hEncO
          iSplitL []; · iPureIntro; exact add_ofNat_bound c.hsret (by decide)
          iSplitL [hrkO hmkO]
          · iSplitL []; · iPureIntro; exact add_ofNat_bound c.hsret (by decide)
            iFrame!
          iFrame!
    · exfalso
      have hne : polyEncTag64 enc ≠ 2#64 := fun h => by
        have := polyEncTag64_ne_two enc; simp [h] at this
      have h1 : ¬ (Arm64.ConditionHolds .NE (AtomSep.subPState (polyEncTag64 enc) 2#64) = true) := by
        simpa using hbr
      rw [subPState_ne_iff] at h1; exact hne (Classical.not_not.mp h1)

private theorem pack_u104_copy_v2 (a0 : BitVec 64) (uW0 : BitVec 64)
    (u24 uTail96 pbTail : List (BitVec 8))
    (hu24 : u24.length = 24) (hu96 : uTail96.length = 96) (hpbT : pbTail.length = 56) :
    let pbBs := (leBytes64 uW0 ++ uTail96) ++ pbTail
    (ptsTo (a0 + 904#64) .full (leBytes64 uW0) ∗
      ptsTo (a0 + 912#64) .full (writeSlice (writeSlice (writeSlice u24 0
          [(readSlice (readSlice pbBs 0 16) 8 1).headD 0#8])
        1 (leBytes128 (word128OfBytesLE (readSlice pbBs 9 16) 0)))
        16 (leBytes64 (word64OfBytesLE (readSlice pbBs 24 8) 0))) ∗
      ptsTo (a0 + 936#64) .full (leBytes128 (word128OfBytesLE (readSlice pbBs 0x20 16) 0)) ∗
      ptsTo (a0 + 952#64) .full (leBytes128 (word128OfBytesLE (readSlice pbBs 0x30 16) 0)) ∗
      ptsTo (a0 + 968#64) .full (leBytes128 (word128OfBytesLE (readSlice pbBs 0x40 16) 0)) ∗
      ptsTo (a0 + 984#64) .full (leBytes128 (word128OfBytesLE (readSlice pbBs 0x50 16) 0)) ∗
      ptsTo (a0 + 1000#64) .full (leBytes64 (word64OfBytesLE (readSlice pbBs 0x60 8) 0))) ⊢
      ptsTo (a0 + 904#64) .full (leBytes64 uW0 ++ uTail96) := by
  intro pbBs
  have hpbBs : pbBs.length = 160 := by simp [pbBs, hu96, hpbT]
  have hb8 : (readSlice (readSlice pbBs 0 16) 8 1).headD 0#8 = uTail96.getD 0 0#8 := by
    rw [list_headD_eq_getD0]
    have h1 : readSlice (readSlice pbBs 0 16) 8 1 = readSlice uTail96 0 1 := by
      unfold readSlice; dsimp only [pbBs]
      rw [List.drop_zero, List.drop_take, List.take_take, Nat.min_eq_left (by decide),
        List.append_assoc, List.drop_append, leBytes64_length,
        List.drop_eq_nil_of_le (by rw [leBytes64_length]), List.nil_append,
        Nat.sub_self, List.drop_zero, List.take_append_of_le_length (by omega), List.drop_zero]
    rw [h1]; rcases uTail96 with _ | ⟨x, xs⟩ <;> simp [readSlice] at hu96 ⊢
  have hrs (o n : Nat) (ho : 8 + o + n ≤ 104) : readSlice pbBs (8 + o) n = readSlice uTail96 o n := by
    unfold readSlice; dsimp only [pbBs]
    rw [List.append_assoc, List.drop_append, leBytes64_length,
      List.drop_eq_nil_of_le (by rw [leBytes64_length]; omega), List.nil_append,
      show 8 + o - 8 = o by omega, List.drop_append_of_le_length (by omega),
      List.take_append_of_le_length (by simp; omega)]
  rw [hb8, leBytes128_word128_readSlice16 pbBs 9 (by omega), leBytes64_word64_readSlice8 pbBs 24 (by omega),
    leBytes128_word128_readSlice16 pbBs 0x20 (by omega), leBytes128_word128_readSlice16 pbBs 0x30 (by omega),
    leBytes128_word128_readSlice16 pbBs 0x40 (by omega), leBytes128_word128_readSlice16 pbBs 0x50 (by omega),
    leBytes64_word64_readSlice8 pbBs 0x60 (by omega), hrs 1 16 (by decide), hrs 16 8 (by decide),
    hrs 24 16 (by decide), hrs 40 16 (by decide), hrs 56 16 (by decide), hrs 72 16 (by decide),
    hrs 88 8 (by decide), ws_copy24_overlap u24 uTail96 hu24 (by omega)]
  have mstep (o1 o2 a1 n1 n2 : Nat) (ho : o1 + n1 = o2 := by decide) (hb : a1 + n1 + n2 ≤ 96 := by decide) :
      (ptsTo (a0 + BitVec.ofNat 64 o1) .full (readSlice uTail96 a1 n1) ∗
        ptsTo (a0 + BitVec.ofNat 64 o2) .full (readSlice uTail96 (a1 + n1) n2)) =
        ptsTo (a0 + BitVec.ofNat 64 o1) .full (readSlice uTail96 a1 (n1 + n2)) := by
    rw [merge_pts_off _ _ (readSlice_length (by omega)) (readSlice_length (by omega)) ho (by omega),
      readSlice_adj_append uTail96 a1 n1 n2 (by omega)]
  rw [mstep 984 1000 72 16 8, mstep 968 984 56 16 24, mstep 952 968 40 16 40,
    mstep 936 952 24 16 56, mstep 912 936 0 24 72,
    show readSlice uTail96 0 96 = uTail96 by unfold readSlice; simp [List.take_of_length_le (Nat.le_of_eq hu96)],
    merge_pts_off (base := a0) (o1 := 904) (o2 := 912) (n1 := 8) (n2 := 96) _ _ (leBytes64_length _) hu96]
  exact Entails.rfl

private theorem arm3_b37 (v : V1State.Chunked.Ct1Received)
    (u : V1State.Unchunked.EkSentCt1Received) (capDk : Nat)
    (uTail96 ekTail48 : List (BitVec 8)) (ekW0 : BitVec 64) (Huc : SepProp)
    (hpl : SpqrStatesFromPbPlacement pl) (hcode : ctx ⊢ SpqrStatesFromPbCodeCtx pl)
    (hu96 : uTail96.length = 96) (hek48 : ekTail48.length = 48)
    (hpb : c.pb.innerState = some (.ct1Received v)) (huc_eq : v.uc = some u)
    (hmax : V1StateAuthMaxOk c.pb)
    (hphys : statesFromPbPhysNeed c.deps c.pb ≤ c.physAvail)
    (hslots : statesFromPbSlotsNeed c.deps c.pb ≤ c.slotsAvail)
    (hrepack : ∀ dst : BitVec 64, dst.toNat + 0x68 ≤ 2 ^ 64 →
      (ptsTo dst .full (leBytes64 (BitVec.ofNat 64 capDk) ++ uTail96) ∗ Huc) ⊢
        UnchunkedEkSentCt1ReceivedPBOwn m.Block dst .full u) :
    let uBs := leBytes64 (BitVec.ofNat 64 capDk) ++ uTail96
    let pbBs := uBs ++ (leBytes64 ekW0 ++ ekTail48)
    (ctx ∗ ptsToUninit c.sretPtr 0x3a0 ∗
      ptsToUninit c.pbPtr 8 ∗ P0 c.pbPtr 8 pbBs ∗ U0 c.pbPtr 0xa8 56 ∗
      ptsToUninit c.a0 1400 ∗ P0 c.a0 1400 (readSlice pbBs 0 16) ∗
      P0 c.a0 1416 (leBytes128 (word128OfBytesLE (readSlice pbBs 0x10 16) 0)) ∗
      P0 c.a0 1432 (leBytes128 (word128OfBytesLE (readSlice pbBs 0x20 16) 0)) ∗
      P0 c.a0 1448 (leBytes128 (word128OfBytesLE (readSlice pbBs 0x30 16) 0)) ∗
      P0 c.a0 1464 (leBytes128 (word128OfBytesLE (readSlice pbBs 0x40 16) 0)) ∗
      P0 c.a0 1480 (leBytes128 (word128OfBytesLE (readSlice pbBs 0x50 16) 0)) ∗
      P0 c.a0 1496 (leBytes128 (word128OfBytesLE (readSlice pbBs 0x60 16) 0)) ∗
      P0 c.a0 1512 (leBytes128 (word128OfBytesLE (readSlice pbBs 0x70 16) 0)) ∗
      P0 c.a0 1528 (leBytes128 (word128OfBytesLE (readSlice pbBs 0x80 16) 0)) ∗
      P0 c.a0 1544 (leBytes128 (word128OfBytesLE (readSlice pbBs 0x90 16) 0)) ∗
      U0 c.a0 1560 752 ∗ ptsToUninit c.a1 8 ∗
      Huc ∗ OptEncHeap m.Block v.sendingEk ekW0 ekTail48 ∗ m.Heap c.physAvail c.slotsAvail) ⊢
      c.wp 37 [.i64 c.pbPtr, .i64 (BitVec.ofNat 64 capDk), .i64 c.sretPtr] := by
  intro uBs pbBs
  have huBs : uBs.length = 104 := by simp [uBs, hu96]
  have hpbBs : pbBs.length = 160 := by simp [pbBs, huBs, hek48]
  v2_unfold
  iStart as [#hctx hsretU hpb0 hpbBsP hpbTail ha0_0 hu1400 hu1416 hu1432 hu1448 hu1464 hu1480
    hu1496 hu1512 hu1528 hu1544 ha0_1560 ha1 hHuc hekH hheap]
  v2_split_u ha0_0, c.a0, [904, 8, 24, 16, 16, 16, 16, 8, 392] =>
    [ha0_904 [hu904 [hu912 [hu936 [hu952 [hu968 [hu984 [hu1000 ha0_1008]]]]]]]]
  iMaterialize hu912 as ⟨%u24, %hu24, h912⟩
  v2_split_uo ha0_1560, c.a0, 1560, [336, 104, 312] => [ha0_1560 [hu1896 ha0_2000]]
  v2_auto_ops spqrStatesFromPb_ir_37
  iDestruct (pack_u104_copy_v2 c.a0 (BitVec.ofNat 64 capDk) u24 uTail96
    (leBytes64 ekW0 ++ ekTail48) hu24 hu96 (by simp [hek48])) with
    [hu904 h912 hu936 hu952 hu968 hu984 hu1000] as hu904All
  iDestruct (hrepack (c.a0 + 904#64) (add_ofNat_bound c.hab0 (by decide))) with
    [hu904All hHuc] as huc904
  have heqP : ekSentCt1RecvFromPbPhysNeed c.deps u = optCallAuthPhys c.deps u.auth := by
    unfold ekSentCt1RecvFromPbPhysNeed optCallAuthPhys; cases u.auth <;> rfl
  have heqS : ekSentCt1RecvFromPbSlotsNeed c.deps u = optCallAuthSlots c.deps u.auth := by
    unfold ekSentCt1RecvFromPbSlotsNeed optCallAuthSlots; cases u.auth <;> rfl
  have hneedP : ekSentCt1RecvFromPbPhysNeed c.deps u + optEncPhys c.deps v.sendingEk ≤ c.physAvail := by
    rw [heqP]; simpa [statesFromPbPhysNeed, hpb, huc_eq] using hphys
  have hneedS : ekSentCt1RecvFromPbSlotsNeed c.deps u + optEncSlots c.deps v.sendingEk ≤ c.slotsAvail := by
    rw [heqS]; simpa [statesFromPbSlotsNeed, hpb, huc_eq] using hslots
  iDestruct (ekSentCt1RecvFromPbV2_fnSpecAt c.deps hpl
    (hcode.trans (by dsimp only [SpqrStatesFromPbCodeCtx]
                     exact Entails.trans (AtomSep.sepConj_elim_right _ _)
                       (AtomSep.sepConj_elim_left _ _)))
    (c.a0 + 1896#64) (c.a0 + 904#64) u c.physAvail c.slotsAvail
    (Or.inl (by simpa [V1StateAuthMaxOk, hpb, huc_eq] using hmax))) with [#hctx] as #hcallUc
  wp_call; iClear hcallUc
  dsimp only [ekSentCt1RecvFromPbV2Spec, CallSpec.fn2_void, CallSpec.a64, AbiVal.as64]
  v2_splitL [hu1896 huc904 hheap]
  · iSplitL []
    · iPureIntro
      exact ⟨rfl, rfl, add_ofNat_bound c.hab0 (by decide),
        add_ofNat_bound c.hab0 (by decide), by omega, by omega⟩
    · v2_frame!
  iIntros ⟨%pa1, %sa1, %hpa1P, hucOut, hu904u, hheap⟩
  rcases hpa1P with ⟨hpa1, hsa1⟩
  iMod (split_1400_copy_v2 c.a0 uBs ekW0 ekTail48 huBs hek48) with
    [hu1400 hu1416 hu1432 hu1448 hu1464 hu1480 hu1496 hu1512 hu1528 hu1544] as
    [hu1400u [h1504 h1512]]
  v2_reclaim [ha0_904 hu904u ha0_1008 hu1400u] => ha0_1504
  rcases hucRes : EkSentCt1Received.from_pb (spqrAuthApi F) u with (err | p) | uc
  · dsimp only [EkSentCt1ReceivedResultOwn]
    iDestruct hucOut as ⟨%t72, %ht72P, htagErr, herrOwn, ht72p⟩
    have ht72 : t72.length = 72 := ht72P.2
    iDestruct (unpack_spqrErr_3u64_v2 ((c.a0 + 1896#64) + 8#64) err) with [herrOwn] as
      ⟨%w0, %w1, %w2, hw0p, hw1p, hw2p, hwit⟩
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; dsimp only [ptsToU64]
    v2_auto_steps; v2_term spqrStatesFromPb_ir_37; wp_br_t
    v2_reclaim [ha0_1560 htagErr hw0p hw1p hw2p ht72p ha0_2000] => ha0_1560'
    v2_reclaim [hpb0 hpbBsP hpbTail] => hpbU
    have herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err err) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.from_pb,
        huc_eq, hucRes, Bind.bind, Except.bind, Functor.map, Except.map]
    have hpa_fin : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa1 := by
      rw [heqP] at hpa1; simp only [statesFromPbPhysNeed, hpb, huc_eq]; omega
    have hsa_fin : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa1 := by
      rw [heqS] at hsa1; simp only [statesFromPbSlotsNeed, hpb, huc_eq]; omega
    iApply (arm3_b156 c v ekW0 w0 w1 w2 ekTail48 err pa1 sa1 hek48 ⟨herr, hpa_fin, hsa_fin⟩)
    v2_frame!
  · dsimp only [EkSentCt1ReceivedResultOwn]; iDestruct hucOut as %hF; exact hF.elim
  · dsimp only [EkSentCt1ReceivedResultOwn]
    iDestruct (unpack_ekSentUcOwn_v2 m (c.a0 + 1896#64) uc) with [hucOut] as
      ⟨%up, hcR, hbR, hlR, hcM, hbM, hlM, hcD, hbD, hlD, hcC, hbC, hlC, hep, hucH⟩
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
    v2_auto_steps; v2_term spqrStatesFromPb_ir_37
    wp_br_false (addPState_eq_false_of_lt63 up.rk63)
    have hrsEk (o n : Nat) (ho : o + n ≤ 48) : readSlice pbBs (0x70 + o) n = readSlice ekTail48 o n := by
      unfold readSlice; dsimp only [pbBs]
      rw [List.drop_append, huBs, List.drop_eq_nil_of_le (by omega), List.nil_append,
        show 0x70 + o - 104 = 8 + o by omega, List.drop_append, List.drop_eq_nil_of_le (by simp),
        List.nil_append, leBytes64_length, show 8 + o - 8 = o by omega]
    v2_split_u ha0_1504, c.a0, [224, 8, 8, 1264] => [ha0_224 [hu224 [hu232 ha0_240]]]
    v2_step_br spqrStatesFromPb_ir_38
    rcases hsek : v.sendingEk with _ | epb
    · dsimp only [OptEncHeap]; iDestruct hekH as %hw0; subst hw0; wp_br_t
      v2_reclaim [hpb0 hpbBsP hpbTail] => hpbU
      v2_reclaim [ha0_240 h1504 h1512 ha0_1560 hcR hbR hlR hcM hbM hlM hcD hbD hlD
        hcC hbC hlC hep ha0_2000] => ha0_240'
      iMod (up.reclaimHeaps) with [hucH] as hdropH
      have herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.from_pb,
          huc_eq, hucRes, encoderFromPbStateDecode, hsek, spqrPolyApi,
          Bind.bind, Except.bind, Functor.map, Except.map]
      have hpa_fin : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤ pa1 := by
        rw [heqP] at hpa1; simp only [statesFromPbPhysNeed, hpb, huc_eq]; omega
      have hsa_fin : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤ sa1 := by
        rw [heqS] at hsa1; simp only [statesFromPbSlotsNeed, hpb, huc_eq]; omega
      iApply (arm3_b214 c uc up _ pa1 sa1 ⟨herr, hpa_fin, hsa_fin⟩); v2_frame!
    · dsimp only [OptEncHeap]
      iDestruct hekH as ⟨%cap0, %hcap0P, hcoreH⟩; rcases hcap0P with ⟨hc0, rfl⟩
      wp_br_false (addPState_eq_false_of_lt63 hc0)
      v2_reclaim [ha0_1560 hcR hbR hlR hcM hbM] => ha0_1560'
      v2_reclaim [hcD hbD] => hu1944
      v2_reclaim [hcC hbC] => hu1968
      have hpa1_enc : c.deps.encPhysNeed (pbToProtoPolyEncoder epb) ≤ pa1 := by
        simp only [optEncPhys, hsek] at hneedP; omega
      have hsa1_enc : c.deps.encSlotsNeed (pbToProtoPolyEncoder epb) ≤ sa1 := by
        simp only [optEncSlots, hsek] at hneedS; omega
      have hpa1_fin : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤
          pa1 - c.deps.encPhysNeed (pbToProtoPolyEncoder epb) := by
        rw [heqP] at hpa1; simp only [statesFromPbPhysNeed, hpb, huc_eq, optEncPhys, hsek]; omega
      have hsa1_fin : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤
          sa1 - c.deps.encSlotsNeed (pbToProtoPolyEncoder epb) := by
        rw [heqS] at hsa1; simp only [statesFromPbSlotsNeed, hpb, huc_eq, optEncSlots, hsek]; omega
      iApply (arm3_b39 c v u uc up epb cap0 pa1 sa1 pbBs ekTail48 hpbBs hek48 hc0
        hpb huc_eq hucRes hsek hrsEk hpa1_enc hsa1_enc hpa1_fin hsa1_fin)
      v2_frame!

end Arm3Helpers

/-- Arm 3 (`Ct1Received`, `B36`, 22 blocks) entry proof on `spqrStatesFromPbIR`. -/
theorem wp_arm3_ct1Received {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (allocaBase : Nat → BitVec 64) (pbPtr sretPtr : BitVec 64)
    (pb : V1State) (v : V1State.Chunked.Ct1Received) (physAvail slotsAvail : Nat)
    (hpl : SpqrStatesFromPbPlacement pl)
    (hcode : ctx ⊢ SpqrStatesFromPbCodeCtx pl)
    (hab : AllocaBaseBoundsOk spqrStatesFromPbIR.allocas allocaBase)
    (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hpb : pb.innerState = some (.ct1Received v))
    (hmax : V1StateAuthMaxOk pb)
    (hphys : statesFromPbPhysNeed deps pb ≤ physAvail)
    (hslots : statesFromPbSlotsNeed deps pb ≤ slotsAvail) :
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 8 ∗
      ChunkedCt1ReceivedPBOwn m.Block (pbPtr + 8#64) .full v ∗
      ptsToUninit (pbPtr + 0xa8#64) 56 ∗ m.Heap physAvail slotsAvail ∗
      ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 36 [.i64 pbPtr, .i64 sretPtr] := by
  let c : StatesV2Ctx (F := F) (onExit := onExit) (pl := pl) (ctx := ctx) (m := m) :=
    ⟨deps, allocaBase, pbPtr, sretPtr, pb, physAvail, slotsAvail, hab, hsret⟩
  dsimp only [ChunkedCt1ReceivedPBOwn]
  iStart as [#hctx hsretU hpb0 [%_h1 [hucPB hekPB]] hpbTail hheap ha0 ha1]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at *
  iDestruct (unpack_optPolyEncPB m.Block (pbPtr + 0x70#64) v.sendingEk) with [hekPB] as
    ⟨%ekW0, %ekTail48, %hekP, hek0, hek48p, hekH⟩
  have hek48 : ekTail48.length = 48 := hekP.2
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at *
  have hucUnpack : OptUnchunkedEkSentCt1ReceivedPBOwn m.Block (pbPtr + 8#64) .full v.uc ⊢
      ∃ₛ (uW0 : BitVec 64) (uTail96 : List (BitVec 8)) (H : SepProp),
        ⌜uTail96.length = 96 ∧
          (v.uc = none → uW0 = vecNoneNicheWord) ∧
          (∀ u, v.uc = some u → (∃ capDk < 2 ^ 63, uW0 = BitVec.ofNat 64 capDk) ∧
            ∀ dst : BitVec 64, dst.toNat + 0x68 ≤ 2 ^ 64 →
              (ptsTo dst .full (leBytes64 uW0 ++ uTail96) ∗ H) ⊢
                UnchunkedEkSentCt1ReceivedPBOwn m.Block dst .full u)⌝ ∗
        ptsTo (pbPtr + 8#64) .full (leBytes64 uW0 ++ uTail96) ∗ H := by
    dsimp only [OptUnchunkedEkSentCt1ReceivedPBOwn]
    rcases hv : v.uc with _ | u
    · dsimp only
      iStart as ⟨%t96, %htP, hw0, ht96⟩
      have ht96l : t96.length = 96 := htP.2
      iExists vecNoneNicheWord; iExists t96; iExists emp
      iSplitL []; · iPureIntro; exact ⟨ht96l, fun _ => rfl, fun _ h => by cases h⟩
      dsimp only [ptsToU64]
      rw [ptsTo_append (by simp [ht96l]), leBytes64_length,
        show (pbPtr + 8#64) + 8#64 = pbPtr + 16#64 by bv_omega]
      iFrame!
    · dsimp only [UnchunkedEkSentCt1ReceivedPBOwn]
      iStart as [%_h0 [hdk [hct [hauth hep]]]]
      iDestruct (unpack_byteVecOwn m.Block (pbPtr + 8#64) u.dk) with [hdk] as
        ⟨%capDk, %dk16, %hdkP, hcDk, hdk16p, hdkH⟩
      iDestruct (unpack_byteVecOwn24 m.Block ((pbPtr + 8#64) + 0x18#64) u.ct1) with [hct] as
        ⟨%ct24, %hct24, hct24p, hctH⟩
      iDestruct (unpack_optProtoAuth m.Block ((pbPtr + 8#64) + 0x30#64) u.auth) with [hauth] as
        ⟨%au48, %hau48, hau48p, hauH⟩
      rcases hdkP with ⟨hdk63, hdk16⟩
      set uTail96 := dk16 ++ ct24 ++ au48 ++ leBytes64 u.epoch
      have hu96 : uTail96.length = 96 := by simp [uTail96, hdk16, hct24, hau48]
      have hm : ∀ p : BitVec 64, ptsTo p .full (leBytes64 (BitVec.ofNat 64 capDk) ++ uTail96) =
          (ptsToU64 p .full (BitVec.ofNat 64 capDk) ∗ ptsTo (p + 8#64) .full dk16 ∗
            ptsTo (p + 0x18#64) .full ct24 ∗ ptsTo (p + 0x30#64) .full au48 ∗
            ptsToU64 (p + 0x60#64) .full u.epoch) := fun p => by
        dsimp only [uTail96]; simp only [List.append_assoc]
        rw [ptsTo_append (by simp [hdk16, hct24, hau48]), leBytes64_length,
          ptsTo_append (by simp [hdk16, hct24, hau48]), hdk16,
          ptsTo_append (by simp [hct24, hau48]), hct24,
          ptsTo_append (by simp [hau48]), hau48]
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; rfl
      iExists (BitVec.ofNat 64 capDk); iExists uTail96
      iExists (ByteVecHeap m.Block u.dk (leBytes64 (BitVec.ofNat 64 capDk) ++ dk16) ∗
        ByteVecHeap m.Block u.ct1 ct24 ∗ OptProtoAuthHeap m.Block u.auth au48)
      iSplitL []
      · iPureIntro
        refine ⟨hu96, (fun h => by cases h), fun u' hu' => ?_⟩
        cases hu'
        refine ⟨⟨capDk, hdk63, rfl⟩, fun dst hdst => ?_⟩
        rw [hm dst]
        have hdk24 : (ptsToU64 dst .full (BitVec.ofNat 64 capDk) ∗ ptsTo (dst + 8#64) .full dk16) =
            ptsTo dst .full (leBytes64 (BitVec.ofNat 64 capDk) ++ dk16) := by
          rw [ptsTo_append (by simp [hdk16]), leBytes64_length]; rfl
        iStart as [[hc [hd [hct [hau he]]]] [hdkH [hctH hauH]]]
        iSplitL []; · iPureIntro; exact hdst
        iSplitL [hc hd hdkH]
        · iApply (repack_byteVecOwn m.Block dst u.dk _ (by omega)); rw [← hdk24]; iFrame!
        iSplitL [hct hctH]
        · iApply (repack_byteVecOwn m.Block (dst + 0x18#64) u.ct1 ct24
            (add_ofNat_bound hdst (by decide))); iFrame!
        iSplitL [hau hauH]
        · iApply (repack_optProtoAuth m.Block (dst + 0x30#64) u.auth au48
            (add_ofNat_bound hdst (by decide))); iFrame!
        iExact he
      · rw [hm (pbPtr + 8#64)]
        simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at *; iFrame!
  iDestruct (hucUnpack) with [hucPB] as ⟨%uW0, %uTail96, %Huc, %hucP, huBsP, hHuc⟩
  rcases hucP with ⟨hu96, hucNone, hucSome⟩
  set uBs := leBytes64 uW0 ++ uTail96
  have huBs : uBs.length = 104 := by simp [uBs, hu96]
  set pbBs := uBs ++ (leBytes64 ekW0 ++ ekTail48)
  have hpbBs : pbBs.length = 160 := by simp [pbBs, huBs, hek48]
  have hmergePb : (ptsTo (pbPtr + 8#64) .full uBs ∗ ptsTo (pbPtr + 0x70#64) .full (leBytes64 ekW0) ∗
      ptsTo (pbPtr + 0x78#64) .full ekTail48) ⊢ ptsTo (pbPtr + 8#64) .full pbBs := by
    conv_rhs =>
      dsimp only [pbBs]
      rw [ptsTo_append (by simp [huBs, hek48]), huBs,
        show (pbPtr + 8#64) + 104#64 = pbPtr + 0x70#64 by bv_omega]
      arg 2
      rw [ptsTo_append (by simp [hek48]), leBytes64_length,
        show (pbPtr + 0x70#64) + 8#64 = pbPtr + 0x78#64 by bv_omega]
    exact Entails.rfl
  iDestruct (hmergePb) with [huBsP hek0 hek48p] as hpbBsP
  v2_split_u ha0, allocaBase 0, [1400, 16, 16, 16, 16, 16, 16, 16, 16, 16, 16, 752] =>
    [ha0_0 [hu1400 [hu1416 [hu1432 [hu1448 [hu1464 [hu1480 [hu1496 [hu1512 [hu1528
      [hu1544 ha0_1560]]]]]]]]]]]
  v2_step_br spqrStatesFromPb_ir_36
  rw [leBytes128_word128_readSlice16 pbBs 0 (by omega)]
  have huW0_eq : word64OfBytesLE (readSlice (readSlice pbBs 0 16) 0 8) 0 = uW0 := by
    have hr8 : readSlice (readSlice pbBs 0 16) 0 8 = leBytes64 uW0 := by
      unfold readSlice; dsimp only [pbBs, uBs]
      rw [List.drop_zero, List.drop_zero, List.take_take, Nat.min_eq_left (by decide),
        List.append_assoc, List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)]
    rw [hr8, AtomSep.Pure.word64OfBytesLE_leBytes64]
  rw [huW0_eq]
  rcases huc_eq : v.uc with _ | u
  · have huW0_val : uW0 = vecNoneNicheWord := hucNone huc_eq; subst huW0_val
    wp_br_t
    v2_step_jmp spqrStatesFromPb_ir_155
    iMod (split_1400_copy_v2 (allocaBase 0) uBs ekW0 ekTail48 huBs hek48) with
      [hu1400 hu1416 hu1432 hu1448 hu1464 hu1480 hu1496 hu1512 hu1528 hu1544] as
      [hu1400u [h1504 h1512]]
    v2_reclaim [ha0_0 hu1400u] => ha0_1504
    v2_reclaim [hpb0 hpbBsP hpbTail] => hpbU
    have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.from_pb,
        huc_eq, Bind.bind, Except.bind, Functor.map, Except.map]
    iApply (arm3_b156 c v ekW0 0#64 _ _ ekTail48 .stateDecode physAvail slotsAvail hek48
      ⟨herr, by dsimp only [c]; omega, by dsimp only [c]; omega⟩)
    v2_frame!; iApply (spqrErrWitness_stateDecode _ _); iFrame!
  · obtain ⟨⟨capDk, hdk63, huW0_val⟩, hrepack⟩ := hucSome u huc_eq; subst huW0_val
    wp_br_false (addPState_eq_false_of_lt63 hdk63)
    iApply (arm3_b37 c v u capDk uTail96 ekTail48 ekW0 Huc hpl hcode hu96 hek48
      hpb huc_eq hmax hphys hslots hrepack)
    v2_frame!

/-! ## 4. Arm 10: `Ct2Sampled` (`B73`, 32 blocks) -/

section Arm10Helpers

variable {F : ShaCompress} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  (c : StatesV2Ctx (F := F) (onExit := onExit) (pl := pl) (ctx := ctx) (m := m))

omit [SepPersistent ctx] in
private theorem arm10_b90 (w20 : BitVec 64) (pa sa : Nat)
    (hok : c.errOk .stateDecode pa sa) :
    (ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 0xe0 ∗
      ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗ m.Heap pa sa) ⊢
      c.wp 90 [.i64 c.sretPtr, .i64 0#64, .i64 w20] := by
  iStart as [hsretU hpbU ha0 ha1 hheap]
  v2_split_u hsretU, c.sretPtr, [8, 8, 16, 0x380] => [hs0 [hs8 [hs16 hsTail]]]
  v2_step_jmp spqrStatesFromPb_ir_90
  iApply (wp_err_443 c.deps c.allocaBase c.pbPtr c.sretPtr c.pb .stateDecode
    c.physAvail c.slotsAvail pa sa c.hsret hok.1 hok.2.1 hok.2.2)
  iFrame!
  iApply (pack_stateDecode_3u64 c.sretPtr vecNoneNicheWord w20 c.hsret); iFrame!

private theorem arm10_b88 (v : V1State.Chunked.Ct2Sampled) (w22 : BitVec 64)
    (src48 : List (BitVec 8)) (hpb_bnd : c.pbPtr.toNat + 0xe0 ≤ 2 ^ 64) (h48 : src48.length = 48)
    (herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode)) :
    (ctx ∗ ptsToUninit c.sretPtr 0x3a0 ∗ ptsToUninit c.pbPtr 8 ∗
      W0 c.pbPtr 8 w22 ∗ P0 c.pbPtr 0x10 src48 ∗
      OptEncHeap m.Block v.sendingCt2 w22 src48 ∗ U0 c.pbPtr 0x40 0xa0 ∗
      ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8 ∗ m.Heap c.physAvail c.slotsAvail) ⊢
      c.wp 88 [.i64 w22, .i64 c.sretPtr, .i64 (c.pbPtr + 8#64)] := by
  v2_unfold
  iStart as [#hctx hsretU hpb0 hw22 h48p hekH hpbTail ha0 ha1 hheap]
  have hp8_bnd : (c.pbPtr + 8#64).toNat + 0x38 ≤ 2 ^ 64 := add_ofNat_bound hpb_bnd (by decide)
  v2_step_br spqrStatesFromPb_ir_88
  rcases hsnd : v.sendingCt2 with _ | epb
  · dsimp only [OptEncHeap]; iDestruct hekH as %hw; subst hw; wp_br_t
    v2_reclaim [hpb0 hw22 h48p hpbTail] => hpbU
    iApply (arm10_b90 c _ c.physAvail c.slotsAvail ⟨herr, by omega, by omega⟩); v2_frame!
  · dsimp only [OptEncHeap]
    iDestruct hekH as ⟨%cap0, %hcP, hcore⟩; rcases hcP with ⟨hc0, rfl⟩
    wp_br_false (addPState_eq_false_of_lt63 hc0)
    have hre := v2_repack_optPolyEnc_some m (c.pbPtr + 8#64) epb cap0 src48 hp8_bnd hc0 h48
    simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hre
    iDestruct (hre) with [hw22 h48p hcore] as hproto
    v2_auto_ops spqrStatesFromPb_ir_89
    v2_drop_glue hctx, (dropProtoPolyEncV2_fnSpecAt c.deps (c.pbPtr + 8#64)
      (pbToProtoPolyEncoder epb) c.physAvail c.slotsAvail), hproto, hheap, hp8_bnd
    iIntros ⟨%pa', %hpa', hp8u, hheap⟩
    v2_auto_steps; v2_term spqrStatesFromPb_ir_89; v2_jump_fast
    v2_reclaim [hpb0 hp8u hpbTail] => hpbU
    iApply (arm10_b90 c _ pa' c.slotsAvail ⟨herr, by omega, by omega⟩); v2_frame!

private theorem arm10_err_b340 (dstRk dstMk : BitVec 64) (a : ProtoAuthenticator) (pa sa : Nat)
    (hok : c.errOk .stateDecode pa sa) :
    (c.base pa sa ∗ ptsToUninit c.a0 200 ∗ W0 c.a0 200 dstMk ∗ U0 c.a0 208 24 ∗
      W0 c.a0 232 dstRk ∗ U0 c.a0 240 2072 ∗
      ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length)) ∗
      ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey) ⊢
      c.wp 340 [.i64 (BitVec.ofNat 64 a.rootKey.length), .i64 c.sretPtr] := by
  have h342 : (c.base pa sa ∗ ptsToUninit c.a0 200 ∗ W0 c.a0 200 dstMk ∗ U0 c.a0 208 24 ∗
      W0 c.a0 232 dstRk ∗ U0 c.a0 240 2072 ∗
      ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length)) ∗
      ClonedVecBuf m dstMk a.macKey) ⊢ c.wp 342 [.i64 c.sretPtr] := by
    v2_unfold
    iStart as [[#hctx [hsretU [hpbU hheap]]] ha0a h200 ha0m h232 ha0b ha1 hcmk]
    iMod (reclaim_clonedVecBuf m dstMk a.macKey) with [hcmk] as [%hmkP hmkH]
    v2_step_br spqrStatesFromPb_ir_342
    by_cases h0 : a.macKey.length = 0
    · iDestruct (ite_emp_eq_zero h0) with [hmkH] as _
      wp_br_true (ofNat64_beq_zero_true h0)
      v2_step_jmp spqrStatesFromPb_ir_262
      v2_reclaim [ha0a h200 ha0m h232 ha0b] => ha0; v2_reclaim [ha1] => ha1u
      iApply (arm10_b90 c _ pa sa hok); v2_frame!
    · iDestruct (ite_emp_ne_zero h0) with [hmkH] as [hu hblk]
      wp_br_false (ofNat64_beq_zero_false hmkP.2.2 h0)
      v2_auto_ops spqrStatesFromPb_ir_343
      v2_dealloc hctx, c.deps, dstMk, a.macKey.length, pa, sa, hu, hblk, hheap, hmkP.1
      v2_auto_steps; v2_term spqrStatesFromPb_ir_343; v2_jump_fast
      v2_reclaim [ha0a h200 ha0m h232 ha0b] => ha0; v2_reclaim [ha1] => ha1u
      iApply (arm10_b90 c _ pa sa hok); v2_frame!
  v2_unfold
  iStart as [[#hctx [hsretU [hpbU hheap]]] ha0a h200 ha0m h232 ha0b ha1 hcrk hcmk]
  v2_step_br spqrStatesFromPb_ir_340
  v2_opt_dealloc_cloned hctx, c.deps, m, dstRk, a.rootKey, pa, sa, hcrk, hheap,
    spqrStatesFromPb_ir_341 => (iApply (h342); v2_frame!)

private theorem arm10_err_b259 (dstRk dstMk : BitVec 64) (a : ProtoAuthenticator) (pa sa : Nat)
    (hok : c.errOk .stateDecode pa sa) :
    (c.base pa sa ∗ ptsToUninit c.a0 200 ∗ W0 c.a0 200 dstMk ∗ U0 c.a0 208 24 ∗
      W0 c.a0 232 dstRk ∗ U0 c.a0 240 2072 ∗
      ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length)) ∗
      ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey) ⊢
      c.wp 259 [.i64 (BitVec.ofNat 64 a.rootKey.length), .i64 c.sretPtr] := by
  have h261 : (c.base pa sa ∗ ptsToUninit c.a0 200 ∗ W0 c.a0 200 dstMk ∗ U0 c.a0 208 24 ∗
      W0 c.a0 232 dstRk ∗ U0 c.a0 240 2072 ∗
      ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length)) ∗
      ClonedVecBuf m dstMk a.macKey) ⊢
      c.wp 261 [.i64 (BitVec.ofNat 64 a.macKey.length), .i64 c.sretPtr] := by
    v2_unfold
    iStart as [[#hctx [hsretU [hpbU hheap]]] ha0a h200 ha0m h232 ha0b ha1 hcmk]
    iMod (reclaim_clonedVecBuf m dstMk a.macKey) with [hcmk] as [%hmkP hmkH]
    v2_step_br spqrStatesFromPb_ir_261
    by_cases h0 : a.macKey.length = 0
    · iDestruct (ite_emp_eq_zero h0) with [hmkH] as _
      have hbr : (BitVec.ofNat 64 a.macKey.length != 0#64) = false := by simp [h0]
      wp_br_false hbr
      v2_step_jmp spqrStatesFromPb_ir_262
      v2_reclaim [ha0a h200 ha0m h232 ha0b] => ha0; v2_reclaim [ha1] => ha1u
      iApply (arm10_b90 c _ pa sa hok); v2_frame!
    · iDestruct (ite_emp_ne_zero h0) with [hmkH] as [hu hblk]
      wp_br_true (ofNat64_bne_zero_true hmkP.2.2 h0)
      v2_auto_ops spqrStatesFromPb_ir_343
      v2_dealloc hctx, c.deps, dstMk, a.macKey.length, pa, sa, hu, hblk, hheap, hmkP.1
      v2_auto_steps; v2_term spqrStatesFromPb_ir_343; v2_jump_fast
      v2_reclaim [ha0a h200 ha0m h232 ha0b] => ha0; v2_reclaim [ha1] => ha1u
      iApply (arm10_b90 c _ pa sa hok); v2_frame!
  v2_unfold
  iStart as [[#hctx [hsretU [hpbU hheap]]] ha0a h200 ha0m h232 ha0b ha1 hcrk hcmk]
  v2_step_br spqrStatesFromPb_ir_259
  v2_opt_dealloc_cloned hctx, c.deps, m, dstRk, a.rootKey, pa, sa, hcrk, hheap,
    spqrStatesFromPb_ir_260 => (iApply (h261); v2_frame!)

private theorem arm10_b258 (v : V1State.Chunked.Ct2Sampled) (u : V1State.Unchunked.Ct2Sent)
    (a : ProtoAuthenticator) (epb : PolynomialEncoder) (dstRk dstMk : BitVec 64)
    (src48 : List (BitVec 8)) (cap0 pa2 sa2 : Nat)
    (h48 : src48.length = 48) (hc0 : cap0 < 2 ^ 63)
    (hpb : c.pb.innerState = some (.ct2Sampled v)) (huc : v.uc = some u) (hauth : u.auth = some a)
    (hsnd : v.sendingCt2 = some epb)
    (hpa2 : c.deps.encPhysNeed (pbToProtoPolyEncoder epb) ≤ pa2)
    (hsa2 : c.deps.encSlotsNeed (pbToProtoPolyEncoder epb) ≤ sa2)
    (hpa_fin : c.physAvail - statesFromPbPhysNeed c.deps c.pb ≤
      pa2 - c.deps.encPhysNeed (pbToProtoPolyEncoder epb))
    (hsa_fin : c.slotsAvail - statesFromPbSlotsNeed c.deps c.pb ≤
      sa2 - c.deps.encSlotsNeed (pbToProtoPolyEncoder epb)) :
    (ctx ∗ ptsToUninit c.sretPtr 0x3a0 ∗
      ptsToUninit c.pbPtr 0x10 ∗ P0 c.pbPtr 0x10 src48 ∗
      ProtoPolyEncHeap m.Block (pbToProtoPolyEncoder epb) cap0 (src48.take 44) ∗
      U0 c.pbPtr 0x40 0xa0 ∗
      ptsToUninit c.a0 200 ∗ W0 c.a0 200 dstMk ∗ U0 c.a0 208 16 ∗
      P0 c.a0 224 (leBytes32 (BitVec.zeroExtend 32 ((readSlice src48 0 1).headD 0#8))) ∗
      U0 c.a0 228 4 ∗ W0 c.a0 232 dstRk ∗ U0 c.a0 240 2072 ∗
      ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length)) ∗
      ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗ m.Heap pa2 sa2) ⊢
      c.wp 258 [.i64 c.pbPtr, .i64 (BitVec.ofNat 64 cap0), .i64 (BitVec.ofNat 64 a.rootKey.length),
        .i64 c.sretPtr, .i64 u.epoch] := by
  v2_unfold
  iStart as [#hctx hsretU hpb0 h48p hcoreH hpbTail ha0_0 h200 ha0_208 h224 ha0_228 h232
    ha0_240 ha1 hcrk hcmk hheap]
  v2_split_uo ha0_240, c.a0, 240, [1160, 8, 24, 16, 8, 440, 400, 16] =>
    [ha0_240 [hu1400 [hu1408 [hu1432 [hu1448 [ha0_1456 [hu1896 hg2296]]]]]]]
  iMaterialize hu1408 as ⟨%u24e, %hu24e, h1408⟩
  v2_auto_ops spqrStatesFromPb_ir_258
  have hpk := v2_pack_protoPolyEnc_copy m (c.a0 + 1400#64) epb cap0 u24e src48
    (add_ofNat_bound c.hab0 (by decide)) hc0 hu24e h48
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hpk
  iDestruct (hpk) with [hu1400 h1408 hu1432 hu1448 hcoreH] as hproto1400
  v2_reclaim [hpb0 h48p hpbTail] => hpbU
  v2_reclaim [ha0_208 h224 ha0_228] => ha0_208'
  obtain ⟨encRes, hencPb⟩ := polyEncoderFromPb_isOk (pbToProtoPolyEncoder epb)
  iDestruct (polyEncFromPbV2_fnSpecAt c.deps (c.a0 + 1896#64) (c.a0 + 1400#64)
    (pbToProtoPolyEncoder epb) encRes pa2 sa2) with [#hctx] as #hcallEnc
  wp_call; iClear hcallEnc
  dsimp only [polyEncFromPbV2Spec, CallSpec.fn2_void, CallSpec.a64, AbiVal.as64]
  v2_splitL [hu1896 hproto1400 hheap]
  · iSplitL []
    · iPureIntro
      exact ⟨rfl, rfl, hencPb, add_ofNat_bound c.hab0 (by decide),
        add_ofNat_bound c.hab0 (by decide), hpa2, hsa2⟩
    · v2_frame!
  iIntros ⟨%pa3, %sa3, %hpa3P, hencOut, hu1400u, hheap⟩
  rcases hpa3P with ⟨hpa3, hsa3⟩
  v2_reclaim [ha0_240 hu1400u ha0_1456] => ha0_240'
  rcases encRes with polyErr | enc
  · dsimp only [PolyEncoderFromPbOutOwn, ptsToU64, ptsToU8]
    iDestruct hencOut as [%_he1 [htag2 [hpe hrest]]]
    v2_auto_steps; v2_term spqrStatesFromPb_ir_258; wp_br_f
    simp only [Nat.reduceAdd, Nat.reduceSub]
    v2_reclaim [ha0_240' htag2 hpe hrest hg2296] => ha0_240all
    have herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.from_pb,
        huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct2Sent.from_pb, hauth,
        encoderFromPbStateDecode, hsnd, spqrPolyApi, hencPb, Except.mapError,
        CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic, Bind.bind, Except.bind,
        Functor.map, Except.map]
    iApply (arm10_err_b259 c dstRk dstMk a pa3 sa3 ⟨herr, by omega, by omega⟩); v2_frame!
  · dsimp only [PolyEncoderFromPbOutOwn]
    iDestruct (unpack_polyEncoderTag64 m.Block (c.a0 + 1896#64) enc) with [hencOut] as
      ⟨%core388, %pad4, %hcpP, htagP, hcoreP, hpad4p, hencH⟩
    rcases hcpP with ⟨_, hcore, hpad4⟩
    have hm392 : (ptsTo (c.a0 + 1896#64 + 8#64) .full core388 ∗
        ptsTo (c.a0 + 1896#64 + 0x18c#64) .full pad4) ⊢
        ptsTo (c.a0 + 1904#64) .full (core388 ++ pad4) := by
      rw [ptsTo_append (by simp [hcore, hpad4]), hcore]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]; exact Entails.rfl
    iDestruct (hm392) with [hcoreP hpad4p] as hsrc392
    dsimp only [ptsToU64]
    v2_auto_steps; v2_term spqrStatesFromPb_ir_258
    wp_branch hbr
    · clear hbr
      generalize hsrc_def : (core388 ++ pad4) = src392
      have h392 : src392.length = 392 := by rw [← hsrc_def]; simp [hcore, hpad4]
      v2_split_u ha0_0, c.a0, [140, 4, 16, 8, 12, 4, 8, 8] =>
        [hg0 [hu140 [hg144 [hu160 [hg168 [hu180 [hu184 hg192]]]]]]]
      v2_split_uo ha0_208', c.a0, 208, [8, 16] => [hu208 hg216]
      rw [split_a0_240_stage c.a0]
      iDestruct ha0_240' as [hg240 [hu248 [hg576 [hu584 [hu616 [hu632 [hu648 [hu664 [hu680 [hu696
        [hu712 [hu728 [hu744 [hu760 [hu776 [hu792 [hu808 [hu824 [hu840 [hg848 [hu856 [hu880
        [hu888 hg904]]]]]]]]]]]]]]]]]]]]]]]
      iMaterialize hu856 as ⟨%u360lo, %hlo, h856⟩
      iMaterialize hu888 as ⟨%u360hi, %hhi, h888⟩
      v2_step_jmp spqrStatesFromPb_ir_348
      v2_step_jmp spqrStatesFromPb_ir_349
      iMaterialize hu584 as ⟨%u250, %hu250, h584⟩
      iMaterialize hu880 as ⟨%u360m, %hu360m, h880⟩
      simp only [list_headD_eq_getD0]
      iCombine hu664 hu680 hu744 hu760 hu776 hu792 hu808 hu824 h856 as hP1
      iCombine h584 hu616 hu632 hu648 hu696 hu712 hu728 hu840 h880 h888 htagP hsrc392 hg2296 as hP2
      iCombine hP1 hP2 as hStg
      iMod (v2_enc392_stage_finish_L c.a0 (polyEncTag64 enc) u250 u360lo u360m u360hi src392
        hu250 hlo hu360m hhi h392) with
        [hStg] as ⟨%s250, %s360, %s770, %hsP, hs250p, hs360p, hs770p, hg1936⟩
      rcases hsP with ⟨hs250l, hs250d, hs360l, hs360t, hs360r, hs770l⟩
      v2_reclaim [hg192 h200] => hg192'
      iMaterialize hu160 as ⟨%ba8, %hba8, hba8p⟩
      iMaterialize hu208 as ⟨%bd8, %hbd8, hbd8p⟩
      iDestruct (ptsTo_bytes8_eq_u64 (c.a0 + 160#64) ba8 hba8) with [hba8p] as hwa8p
      iDestruct (ptsTo_bytes8_eq_u64 (c.a0 + 208#64) bd8 hbd8) with [hbd8p] as hwd8p
      iMaterialize hu140 as ⟨%b94, %hb94, hb94p⟩
      iMaterialize hu248 as ⟨%s100, %hs100, hs100p⟩
      iApply (wp_ok_429 c.deps c.allocaBase c.pbPtr c.sretPtr
        _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
        b94 (word64OfBytesLE ba8 0)
        (leBytes32 (BitVec.zeroExtend 32 ((readSlice src392 0x80 1).getD 0 0#8)))
        (BitVec.ofNat 64 a.macKey.length) (word64OfBytesLE bd8 0) dstRk
        s100 s250 s360 s770 (BitVec.ofNat 64 a.macKey.length)
        (PolyEncCoreHeap m.Block enc core388 ∗ ClonedVecBuf m dstRk a.rootKey ∗
          ClonedVecBuf m dstMk a.macKey)
        c.pb c.physAvail c.slotsAvail pa3 sa3
        c.hab c.hsret hb94 (leBytes32_length _) hs100 hs250l hs360l hs770l (by omega) (by omega) ?_)
      · dsimp only [V2OkStageOwn, V2OkStageGaps]; v2_frame!
      · have hres : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb =
            .ok (.ct2Sampled { uc := { epoch := u.epoch, auth := Authenticator.fromPb a },
                               sending_ct2 := enc }) := by
          simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.from_pb,
            huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct2Sent.from_pb, hauth,
            encoderFromPbStateDecode, hsnd, spqrPolyApi, spqrAuthApi, hencPb, Except.mapError,
            CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic, Bind.bind, Except.bind,
            Functor.map, Except.map]
        rw [hres, ← sepConj_assoc]
        refine Entails.trans (AtomSep.sepConj_mono_left _
          (v2_sret_pack_enc008 m.Block c.sretPtr _ _ _ _ _ _ _ _ _ _ _ _ enc core388 pad4
            c.hsret hs250l hs360l hcore hpad4 (polyEncTag64_trunc32 enc) ?_)) ?_
        · rw [hsrc_def]
          refine enc392_sretBytes_eq _ _ s250 s360 src392 h392 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
            (by dsimp only [mkOk429Regs]; rw [zext64_zext32_8])
            (by dsimp only [mkOk429Regs]; exact v2_x28_eq_v1_x28 _ _ _)
            rfl (by dsimp only [mkOk429Regs]; rw [zext64_zext32_8]) hs360r rfl
            (leBytes32_zext8_slice1 src392 0x80 (by omega)) hs360t hs250d rfl
        · have hrk := pack_cloned_byteVec m (c.sretPtr + 0x198#64) dstRk a.rootKey
            (add_ofNat_bound c.hsret (by decide))
          have hmk := pack_cloned_byteVec m (c.sretPtr + 0x1b0#64) dstMk a.macKey
            (add_ofNat_bound c.hsret (by decide))
          let htail {x22 x2 x27 x14 x17 v4} := pack_tail_1d0 c.sretPtr x22 x2 x27 x14 (word64OfBytesLE bd8 0) x17 v4
            (word64OfBytesLE ba8 0) b94 s100 s250 s770 hs100 (by omega) hs770l
          simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at hrk hmk
          dsimp only [StatesResultOwn, StatesOwn, ChunkedCt2SampledOwn,
            UnchunkedCt2SentOwn, AuthenticatorOwn, Authenticator.fromPb, mkOk429Regs]
          simp only [show BitVec.zeroExtend 64 12#32 = 12#64 from rfl,
            BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
          iStart as [[hw0 [hEncO [hw198 [hw1a0 [hw1a8 [hw1b0 [hw1b8 [hw1c0 [hw1c8 [hw1d0 [hw1d8 [hw1e0 [hw1e8
            [hw1f0 [hw1f8 [hw200 [hw210 [hw218 [hw230 hw378]]]]]]]]]]]]]]]]]]] [hcrk hcmk]]
          iDestruct (htail) with [hw1d0 hw1d8 hw1e0 hw1e8 hw1f0 hw1f8 hw200 hw210 hw218 hw230 hw378] as ⟨%tail, %htl, htlP⟩
          iDestruct (hrk) with [hw198 hw1a0 hw1a8 hcrk] as hrkO
          iDestruct (hmk) with [hw1b0 hw1b8 hw1c0 hcmk] as hmkO
          iExists tail; iSplitL []; · iPureIntro; exact ⟨c.hsret, htl⟩
          iSplitL [hw0]; · iExact hw0
          iSplitR [htlP]; swap; · iExact htlP
          iSplitL []; · iPureIntro; exact add_ofNat_bound c.hsret (by decide)
          iSplitL [hEncO]; · iExact hEncO
          iSplitL []; · iPureIntro; exact add_ofNat_bound c.hsret (by decide)
          iSplitL [hrkO hmkO]
          · iSplitL []; · iPureIntro; exact add_ofNat_bound c.hsret (by decide)
            iFrame!
          iFrame!
    · exfalso
      have hne : polyEncTag64 enc ≠ 2#64 := fun h => by
        have := polyEncTag64_ne_two enc; simp [h] at this
      have h1 : ¬ (Arm64.ConditionHolds .NE (AtomSep.subPState (polyEncTag64 enc) 2#64) = true) := by
        simpa using hbr
      rw [subPState_ne_iff] at h1; exact hne (Classical.not_not.mp h1)

private theorem arm10_b75 (v : V1State.Chunked.Ct2Sampled) (u : V1State.Unchunked.Ct2Sent)
    (a : ProtoAuthenticator) (ptrRk ptrMk w22 : BitVec 64)
    (src48 : List (BitVec 8)) (capRk capMk : Nat)
    (h48 : src48.length = 48)
    (hpb : c.pb.innerState = some (.ct2Sampled v)) (huc : v.uc = some u) (hauth : u.auth = some a)
    (hrk_max : a.rootKey.length ≤ MAX_MALLOC_REQ) (hmk_max : a.macKey.length ≤ MAX_MALLOC_REQ)
    (vrk : VecProps ptrRk a.rootKey capRk) (vmk : VecProps ptrMk a.macKey capMk)
    (hneedP : optAllocPhysCost a.rootKey.length + optAllocPhysCost a.macKey.length +
      optEncPhys c.deps v.sendingCt2 ≤ c.physAvail)
    (hneedS : optAllocSlotsCost a.rootKey.length + optAllocSlotsCost a.macKey.length +
      optEncSlots c.deps v.sendingCt2 ≤ c.slotsAvail) :
    (ctx ∗ ptsToUninit c.sretPtr 0x3a0 ∗
      ptsToUninit c.pbPtr 8 ∗ W0 c.pbPtr 8 w22 ∗ P0 c.pbPtr 0x10 src48 ∗
      OptEncHeap m.Block v.sendingCt2 w22 src48 ∗
      W0 c.pbPtr 0x40 (BitVec.ofNat 64 capRk) ∗ W0 c.pbPtr 0x48 ptrRk ∗
      W0 c.pbPtr 0x50 (BitVec.ofNat 64 a.rootKey.length) ∗ IteBuf m ptrRk a.rootKey capRk ∗
      W0 c.pbPtr 0x58 (BitVec.ofNat 64 capMk) ∗ W0 c.pbPtr 0x60 ptrMk ∗
      W0 c.pbPtr 0x68 (BitVec.ofNat 64 a.macKey.length) ∗ IteBuf m ptrMk a.macKey capMk ∗
      W0 c.pbPtr 0x70 u.epoch ∗ U0 c.pbPtr 0x78 104 ∗
      m.Heap c.physAvail c.slotsAvail ∗ ptsToUninit c.a0 2312 ∗ ptsToUninit c.a1 8) ⊢
      c.wp 75 [.i64 (c.pbPtr + 8#64), .i64 (BitVec.ofNat 64 capRk), .i64 w22,
        .i64 c.pbPtr, .i64 c.sretPtr] := by
  have hrk63 : a.rootKey.length < 2 ^ 63 := lt_of_le_of_lt vrk.hle vrk.hc63
  have hcostP : statesFromPbPhysNeed c.deps c.pb =
      optAllocPhysCost a.rootKey.length + optAllocPhysCost a.macKey.length +
      optEncPhys c.deps v.sendingCt2 := by
    simp [statesFromPbPhysNeed, hpb, StatesFromPbCommon.optInlineAuthPhys, huc, hauth,
      inlineAuthPhysCost, Nat.add_assoc]
  have hcostS : statesFromPbSlotsNeed c.deps c.pb =
      optAllocSlotsCost a.rootKey.length + optAllocSlotsCost a.macKey.length +
      optEncSlots c.deps v.sendingCt2 := by
    simp [statesFromPbSlotsNeed, hpb, StatesFromPbCommon.optInlineAuthSlots, huc, hauth,
      inlineAuthSlotsCost, Nat.add_assoc]
  set pa1 := c.physAvail - optAllocPhysCost a.rootKey.length
  set sa1 := c.slotsAvail - optAllocSlotsCost a.rootKey.length
  set pa2 := pa1 - optAllocPhysCost a.macKey.length
  set sa2 := sa1 - optAllocSlotsCost a.macKey.length
  have h256 : ∀ dstRk dstMk : BitVec 64,
      (ctx ∗ ptsToUninit c.sretPtr 0x3a0 ∗
        ptsToUninit c.pbPtr 0x10 ∗ P0 c.pbPtr 0x10 src48 ∗
        OptEncHeap m.Block v.sendingCt2 w22 src48 ∗ U0 c.pbPtr 0x40 0xa0 ∗
        ptsToUninit c.a0 200 ∗ W0 c.a0 200 dstMk ∗ U0 c.a0 208 16 ∗
        P0 c.a0 224 (leBytes32 (BitVec.zeroExtend 32 ((readSlice src48 0 1).headD 0#8))) ∗
        U0 c.a0 228 4 ∗ W0 c.a0 232 dstRk ∗ U0 c.a0 240 2072 ∗
        ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length)) ∗
        ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗ m.Heap pa2 sa2) ⊢
      c.wp 256 [.i64 (BitVec.ofNat 64 a.rootKey.length), .i64 w22, .i64 (c.pbPtr + 8#64),
        .i64 c.pbPtr, .i64 c.sretPtr, .i64 u.epoch] := by
    intro dstRk dstMk; v2_unfold
    iStart as [#hctx hsretU hpb0 h48p hekH hpbTail ha0_0 h200 ha0_208 h224 ha0_228 h232
      ha0_240 ha1 hcrk hcmk hheap]
    v2_step_br spqrStatesFromPb_ir_256
    wp_br_false (addPState_eq_false_of_lt63 hrk63)
    v2_step_br spqrStatesFromPb_ir_257
    rcases hsnd : v.sendingCt2 with _ | epb
    · dsimp only [OptEncHeap]; iDestruct hekH as %hw; subst hw; wp_br_t
      v2_reclaim [hpb0 h48p hpbTail] => hpbU
      v2_reclaim [ha0_208 h224 ha0_228] => ha0_208'
      have herr : States.from_pb spqrPolyApi (spqrAuthApi F) c.pb = .error (.err .stateDecode) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.from_pb,
          huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct2Sent.from_pb, hauth,
          encoderFromPbStateDecode, hsnd, spqrPolyApi, Bind.bind, Except.bind, Functor.map, Except.map]
      simp only [optEncPhys, optEncSlots, hsnd] at hcostP hcostS
      iApply (arm10_err_b340 c dstRk dstMk a pa2 sa2 ⟨herr, by omega, by omega⟩); v2_frame!
    · dsimp only [OptEncHeap]
      iDestruct hekH as ⟨%cap0, %hcP, hcoreH⟩; rcases hcP with ⟨hc0, rfl⟩
      wp_br_false (addPState_eq_false_of_lt63 hc0)
      simp only [optEncPhys, optEncSlots, hsnd] at hneedP hneedS hcostP hcostS
      iApply (arm10_b258 c v u a epb dstRk dstMk src48 cap0 pa2 sa2 h48 hc0
        hpb huc hauth hsnd (by omega) (by omega) (by omega) (by omega))
      v2_frame!
  have h252 : ∀ dstRk dstMk : BitVec 64,
      (ctx ∗ ptsToUninit c.sretPtr 0x3a0 ∗
        ptsToUninit c.pbPtr 0x10 ∗ P0 c.pbPtr 0x10 src48 ∗
        OptEncHeap m.Block v.sendingCt2 w22 src48 ∗ U0 c.pbPtr 0x40 0xa0 ∗
        ptsToUninit c.a0 200 ∗ W0 c.a0 200 dstMk ∗ U0 c.a0 208 16 ∗
        P0 c.a0 224 (leBytes32 (BitVec.zeroExtend 32 ((readSlice src48 0 1).headD 0#8))) ∗
        U0 c.a0 228 4 ∗ W0 c.a0 232 dstRk ∗ W0 c.a0 240 ptrMk ∗ U0 c.a0 248 2064 ∗
        ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length)) ∗
        IteBuf m ptrRk a.rootKey capRk ∗ IteBuf m ptrMk a.macKey capMk ∗
        ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗ m.Heap pa2 sa2) ⊢
      c.wp 252 [.i64 (BitVec.ofNat 64 a.rootKey.length), .i64 (BitVec.ofNat 64 capRk),
        .i64 u.epoch, .i64 (BitVec.ofNat 64 capMk), .i64 ptrRk, .i64 w22,
        .i64 (c.pbPtr + 8#64), .i64 c.pbPtr, .i64 c.sretPtr] := by
    intro dstRk dstMk
    have h254 : (ctx ∗ ptsToUninit c.sretPtr 0x3a0 ∗
        ptsToUninit c.pbPtr 0x10 ∗ P0 c.pbPtr 0x10 src48 ∗
        OptEncHeap m.Block v.sendingCt2 w22 src48 ∗ U0 c.pbPtr 0x40 0xa0 ∗
        ptsToUninit c.a0 200 ∗ W0 c.a0 200 dstMk ∗ U0 c.a0 208 16 ∗
        P0 c.a0 224 (leBytes32 (BitVec.zeroExtend 32 ((readSlice src48 0 1).headD 0#8))) ∗
        U0 c.a0 228 4 ∗ W0 c.a0 232 dstRk ∗ W0 c.a0 240 ptrMk ∗ U0 c.a0 248 2064 ∗
        ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length)) ∗
        IteBuf m ptrMk a.macKey capMk ∗
        ClonedVecBuf m dstRk a.rootKey ∗ ClonedVecBuf m dstMk a.macKey ∗ m.Heap pa2 sa2) ⊢
        c.wp 254 [.i64 u.epoch, .i64 (BitVec.ofNat 64 capMk),
          .i64 (BitVec.ofNat 64 a.rootKey.length), .i64 w22,
          .i64 (c.pbPtr + 8#64), .i64 c.pbPtr, .i64 c.sretPtr] := by
      v2_unfold
      iStart as [#hctx hsretU hpb0 h48p hekH hpbTail ha0_0 h200 ha0_208 h224 ha0_228 h232
        h240 ha0_248 ha1 hmkB hcrk hcmk hheap]
      v2_step_br spqrStatesFromPb_ir_254
      v2_opt_dealloc_ite hctx, c.deps, m, ptrMk, a.macKey, capMk, vmk, pa2, sa2, hmkB, hheap,
        spqrStatesFromPb_ir_255 => (
          v2_reclaim [h240 ha0_248] => ha0_240
          iApply (h256 dstRk dstMk); v2_frame!)
    v2_unfold
    iStart as [#hctx hsretU hpb0 h48p hekH hpbTail ha0_0 h200 ha0_208 h224 ha0_228 h232
      h240 ha0_248 ha1 hrkB hmkB hcrk hcmk hheap]
    v2_step_br spqrStatesFromPb_ir_252
    v2_opt_dealloc_ite hctx, c.deps, m, ptrRk, a.rootKey, capRk, vrk, pa2, sa2, hrkB, hheap,
      spqrStatesFromPb_ir_253 => (iApply (h254); v2_frame!)
  have h241 : ∀ dstRk : BitVec 64,
      (ctx ∗ ptsToUninit c.sretPtr 0x3a0 ∗
        ptsToUninit c.pbPtr 0x10 ∗ P0 c.pbPtr 0x10 src48 ∗
        OptEncHeap m.Block v.sendingCt2 w22 src48 ∗ U0 c.pbPtr 0x40 0xa0 ∗
        ptsToUninit c.a0 200 ∗ U0 c.a0 200 8 ∗ U0 c.a0 208 16 ∗
        P0 c.a0 224 (leBytes32 (BitVec.zeroExtend 32 ((readSlice src48 0 1).headD 0#8))) ∗
        U0 c.a0 228 4 ∗ W0 c.a0 232 dstRk ∗ W0 c.a0 240 ptrMk ∗ U0 c.a0 248 2064 ∗
        ptsTo c.a1 .full (leBytes64 (BitVec.ofNat 64 a.macKey.length)) ∗
        IteBuf m ptrRk a.rootKey capRk ∗ IteBuf m ptrMk a.macKey capMk ∗
        ClonedVecBuf m dstRk a.rootKey ∗ m.Heap pa1 sa1) ⊢
      c.wp 241 [.i64 (BitVec.ofNat 64 a.rootKey.length), .i64 (BitVec.ofNat 64 capRk),
        .i64 u.epoch, .i64 (BitVec.ofNat 64 capMk), .i64 ptrRk, .i64 w22,
        .i64 (c.pbPtr + 8#64), .i64 c.pbPtr, .i64 c.sretPtr] := by
    intro dstRk; v2_unfold
    iStart as [#hctx hsretU hpb0 h48p hekH hpbTail ha0_0 hu200 ha0_208 h224 ha0_228 h232
      h240 ha0_248 ha1 hrkB hmkB hcrk hheap]
    v2_step_br spqrStatesFromPb_ir_241
    v2_clone_vec_fast hctx, c.deps, m, ptrMk, a.macKey, capMk, vmk, pa1, sa1, hheap, hmkB,
      hmk_max, (by omega), (by omega),
      spqrStatesFromPb_ir_251, spqrStatesFromPb_ir_242, spqrStatesFromPb_ir_243, dstMk, hcmk => (
        iApply (h252 dstRk dstMk); v2_frame!)
  v2_unfold
  iStart as [#hctx hsretU hpb0 hw22 h48p hekH hcapRk hptrRk hlenRk hrkB
    hcapMk hptrMk hlenMk hmkB hepPB hpbTail hheap ha0 ha1]
  v2_split_u ha0, c.a0, [200, 8, 16, 4, 4, 8, 8, 2064] =>
    [ha0_0 [hu200 [ha0_208 [hu224 [ha0_228 [hu232 [hu240 ha0_248]]]]]]]
  v2_step_br spqrStatesFromPb_ir_75
  have hptr_eq : BitVec.zeroExtend 64 ((readSlice (leBytes64 ptrRk) 0 1).headD 0#8) |||
      ((BitVec.zeroExtend 64 (word32OfBytesLE (readSlice (leBytes64 ptrRk) 1 4) 0) |||
        (BitVec.zeroExtend 64 ((word16OfBytesLE (readSlice (leBytes64 ptrRk) 5 2) 0).zeroExtend 32 |||
          (((readSlice (leBytes64 ptrRk) 7 1).headD 0#8).zeroExtend 32 <<< 16)) <<< 32)) <<< 8) =
      ptrRk := by
    simp only [list_headD_eq_getD0]; exact u64_reassemble_0680 ptrRk
  rw [zext64_zext32_8, hptr_eq]
  v2_reclaim [hpb0 hw22] => hpb0_16
  v2_reclaim [hcapRk hptrRk hlenRk hcapMk hptrMk hlenMk hepPB hpbTail] => hpbTail'
  v2_clone_vec_fast hctx, c.deps, m, ptrRk, a.rootKey, capRk, vrk, c.physAvail, c.slotsAvail,
    hheap, hrkB, hrk_max, (by omega), (by omega),
    spqrStatesFromPb_ir_240, spqrStatesFromPb_ir_76, spqrStatesFromPb_ir_77, dstRk, hcrk => (
      iApply (h241 dstRk); v2_frame!)

end Arm10Helpers

/-- Arm 10 (`Ct2Sampled`, `B73`, 32 blocks) entry proof on `spqrStatesFromPbIR`. -/
theorem wp_arm10_ct2Sampled {F : ShaCompress} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrStatesFromPbDeps F onExit pl ctx m)
    (allocaBase : Nat → BitVec 64) (pbPtr sretPtr : BitVec 64)
    (pb : V1State) (v : V1State.Chunked.Ct2Sampled) (physAvail slotsAvail : Nat)
    (hab : AllocaBaseBoundsOk spqrStatesFromPbIR.allocas allocaBase)
    (hpb_bnd : pbPtr.toNat + 0xe0 ≤ 2 ^ 64) (hsret : sretPtr.toNat + 0x3a0 ≤ 2 ^ 64)
    (hpb : pb.innerState = some (.ct2Sampled v))
    (hmax : V1StateAuthMaxOk pb)
    (hphys : statesFromPbPhysNeed deps pb ≤ physAvail)
    (hslots : statesFromPbSlotsNeed deps pb ≤ slotsAvail) :
    (ctx ∗ ptsToUninit sretPtr 0x3a0 ∗ ptsToUninit pbPtr 8 ∗
      ChunkedCt2SampledPBOwn m.Block (pbPtr + 8#64) .full v ∗
      ptsToUninit (pbPtr + 0x78#64) 104 ∗ m.Heap physAvail slotsAvail ∗
      ptsToUninit (allocaBase 0) 2312 ∗ ptsToUninit (allocaBase 1) 8) ⊢
      SWP deps allocaBase pbPtr sretPtr pb physAvail slotsAvail 73 [.i64 pbPtr, .i64 sretPtr] := by
  let c : StatesV2Ctx (F := F) (onExit := onExit) (pl := pl) (ctx := ctx) (m := m) :=
    ⟨deps, allocaBase, pbPtr, sretPtr, pb, physAvail, slotsAvail, hab, hsret⟩
  dsimp only [ChunkedCt2SampledPBOwn]
  iStart as [#hctx hsretU hpb0 [%_h1 [hsndPB hucPB]] hpbTail hheap ha0 ha1]
  iDestruct (unpack_optPolyEncPB m.Block (pbPtr + 8#64) v.sendingCt2) with [hsndPB] as
    ⟨%w22, %src48, %h48P, hw22, h48p, hekH⟩
  have h48 : src48.length = 48 := h48P.2
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at *
  dsimp only [OptUnchunkedCt2SentPBOwn]
  rcases huc : v.uc with _ | u
  · dsimp only
    iDestruct hucPB as ⟨%t48, %htP, hw40, ht48p⟩
    have ht48 : t48.length = 48 := htP.2; dsimp only [ptsToU64]
    v2_step_br spqrStatesFromPb_ir_73; wp_br_t
    v2_reclaim [hw40 ht48p hpbTail] => hpbTail'
    have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
      simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.from_pb,
        huc, Bind.bind, Except.bind, Functor.map, Except.map]
    iApply (arm10_b88 c v w22 src48 hpb_bnd h48 herr); v2_frame!
  · dsimp only [UnchunkedCt2SentPBOwn, OptProtoAuthenticatorOwn]
    iDestruct hucPB as [%_h2 [hauthPB hepPB]]
    rcases hauth : u.auth with _ | a
    · dsimp only
      iDestruct hauthPB as ⟨%t40, %htP, hw40, ht40p⟩
      have ht40 : t40.length = 40 := htP.2; dsimp only [ptsToU64]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at *
      v2_step_br spqrStatesFromPb_ir_73; wp_br_f
      v2_step_br spqrStatesFromPb_ir_74; wp_br_t
      v2_reclaim [hw40 ht40p hepPB hpbTail] => hpbTail'
      have herr : States.from_pb spqrPolyApi (spqrAuthApi F) pb = .error (.err .stateDecode) := by
        simp [States.from_pb, hpb, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.from_pb,
          huc, CryptoVerification.LibsignalSpqrV1.Unchunked.SendCt.Ct2Sent.from_pb, hauth,
          Bind.bind, Except.bind, Functor.map, Except.map]
      iApply (arm10_b88 c v w22 src48 hpb_bnd h48 herr); v2_frame!
    · simp only [V1StateAuthMaxOk, hpb, huc, OptAuthMaxOk, hauth] at hmax
      rcases hmax with ⟨hrk_max, hmk_max⟩
      have hneedP : optAllocPhysCost a.rootKey.length + optAllocPhysCost a.macKey.length +
          optEncPhys deps v.sendingCt2 ≤ physAvail := by
        simpa [statesFromPbPhysNeed, hpb, StatesFromPbCommon.optInlineAuthPhys, huc, hauth,
          inlineAuthPhysCost, Nat.add_assoc] using hphys
      have hneedS : optAllocSlotsCost a.rootKey.length + optAllocSlotsCost a.macKey.length +
          optEncSlots deps v.sendingCt2 ≤ slotsAvail := by
        simpa [statesFromPbSlotsNeed, hpb, StatesFromPbCommon.optInlineAuthSlots, huc, hauth,
          inlineAuthSlotsCost, Nat.add_assoc] using hslots
      dsimp only [ProtoAuthenticatorOwn]
      iDestruct hauthPB as [%_h3 [hrkOwn hmkOwn]]
      iDestruct (v2_unpack_byteVec m (pbPtr + 0x40#64) a.rootKey) with [hrkOwn] as
        ⟨%capRk, %ptrRk, %vrk, hcapRk, hptrRk, hlenRk, hrkB⟩
      iDestruct (v2_unpack_byteVec m (pbPtr + 0x40#64 + 0x18#64) a.macKey) with [hmkOwn] as
        ⟨%capMk, %ptrMk, %vmk, hcapMk, hptrMk, hlenMk, hmkB⟩
      dsimp only [ptsToU64]
      simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd] at *
      v2_step_br spqrStatesFromPb_ir_73
      wp_branch hbr
      · exfalso; exact ofNat64_ne_nicheMinus2 vrk.hc63
          (beq_iff_eq.mpr ((addPState_eq_iff _ _).mp hbr))
      · clear hbr
        v2_step_br spqrStatesFromPb_ir_74
        wp_br_false (addPState_eq_false_of_lt63 vrk.hc63)
        iApply (arm10_b75 c v u a ptrRk ptrMk w22 src48 capRk capMk h48 hpb huc hauth
          hrk_max hmk_max vrk vmk hneedP hneedS)
        v2_frame!

end LibsignalBinary.Proofs.Spqr.StatesFromPbV2Group1
