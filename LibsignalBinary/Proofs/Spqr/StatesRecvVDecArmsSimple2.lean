/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.States
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Assemble
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Ergonomics
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.VDec.SpqrStatesRecvDecomp
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Spqr.RelocOwn
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase
import LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3

/-!
# SPQR v1.6.0 `States::recv` Simple Arms Part 2 (VDec) (`StatesRecvVDecArmsSimple2`)

Proves `AbiCallOk` for:
- `Ct2Sampled` (`arm_ct2Sampled_ok`, Arm 10),
- `EkReceivedCt1Sampled` (`arm_ekReceivedCt1Sampled_ok` and `arm_ekReceivedCt1Sampled_ct1Ack_reaches`,
  Arm 8)
via `ProofLib.VDec` (`GeneratedLean.VDec.SpqrStatesRecvDecomp`)
in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmsSimple2

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk SepProp SepPersistent Dfrac Entails MachineRegs Reaches
  emp ptsTo ptsToU8 ptsToU64 ptsToUninit regsOwn StackBelow CalleeSavedPreserved
  pers_dup
  sepConj_assoc sepConj_emp emp_sepConj sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim sepExists_mono pure_sepConj_elim_left pure_sepConj_intro_left
  bupd_intro ptsTo_append
)
open AtomSep.ObjLink (LinkPlacement)
open VDec.IR (IRReaches AllocaId AllocaBaseOk Val wpOps)
open VDec.Lift (abiCallSpec)
open VerifiedLibraries.Mallocng (MallocngIface)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Epoch States Message StatesResult V1Recv MlKem spqrPolyApi spqrAuthApi
)
open GeneratedLean.VDec.SpqrStatesRecvDecomp (spqrStatesRecvMachCFG spqrStatesRecvIR)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord AuthenticatorOwn MessageOwn PolyEncoderOwn extMaxLogLevelFilterSym
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  statesRecvStackNeed statesRecvPhysNeed statesRecvSlotsNeed
  relocatable_unchunkedKeysUnsampledOwn
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx StatesWf LogFilterOff statesRecvJtAtom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (
  SpqrChunkedRecvContracts ct2SampledRecvNextEpochSpec ekRecvCt1SampledRecvCt1AckSpec
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  StatesOwn ChunkedCt2SampledOwn UnchunkedCt2SentOwn
  ChunkedEkReceivedCt1SampledOwn UnchunkedCt1SentEkReceivedOwn dropGlueSpec
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (statesRecvAtom StatesRecvResultOwn statesRecvSpec)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase (
  statesRecvCalleeEnv statesRecvResultOwn_err_epochOutOfRange
  statesRecvJtAtom_bytes_len statesRecvJtAtom_entry_eq
  hab_4064_bnd hab_ab_bnd hab_ab_al8
  epilogueStateBytes epilogueStateBytes_length
  MessagePayloadOwn messageOwn_eq_split messageOwn_of_split
  ptsTo_discarded_elim ptsTo_bytes8_eq_u64 ir_reloc_open slice_append_contig
)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3 (
  rustOrd64_eval subPState_u8_eq_false subPState_u8_ne_true
  join_b496_528 ptsToUninit_reclaim_self928 slice_cons_right
  statesRecv_lift_spec statesRecvTailPost statesRecvIrPost StatesRecvReaches
  epilogue_163_finish_ok pack_epilogue_result_none logFilterOff_ls2 logFilterOff_repack
  relocatable_chunkedCt2Sampled_prefix relocatable_chunkedEkRecvCt1Sampled_prefix
  epilogueSliceBytes epilogueStateBytes_take64_direct epilogueStateBytes_take464_split
  epilogueStateBytes_take536_split
  leBytes64_word64OfBytesLE_eq_take_drop leBytes128_word128OfBytesLE_eq_readSlice
  ptsTo_join_take_drop ptsTo_join_cells448_lo ptsTo_join_cells448_hi ptsTo_join_cells72_tail
)

/-! ## 1. Arm 10: `Ct2Sampled` (`blk 59..64, 71, 72, 115`) -/

private theorem ct2Sampled_pack_result {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (outPtr p1 p34 p35 w400 w480 : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F))
    (bs448 b432 b448 b496 b880 : List (BitVec 8)) (H448 : SepProp)
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hbs448_len : bs448.length = 448) (hb432 : b432.length = 16)
    (hb448 : b448.length = 32) (hb496 : b496.length = 376) (hb880 : b880.length = 16)
    (hrec_ct2 : ∀ q : BitVec 64, q.toNat + 456 ≤ 2 ^ 64 →
      (ptsTo q .full bs448 ∗ ptsToU64 (q + 448#64) .full s.uc.epoch ∗ H448) ⊢
        ChunkedCt2SampledOwn block q .full s) :
    (ptsTo outPtr .full
      (epilogueSliceBytes p1 (BitVec.zeroExtend 64 12#32) p34 p35 w400 s.uc.epoch w480
        bs448 b448 b496 b880 0) ∗
      ptsTo (outPtr + 0x3a0#64) .full
        (leBytes64 18446744073709551615#64 ++ (leBytes64 p35 ++ b432)) ∗ H448) ⊢
      StatesRecvResultOwn (F := F) block outPtr .full (.ok { key := none, state := .ct2Sampled s }) := by
  let stBytes := epilogueSliceBytes p1 (BitVec.zeroExtend 64 12#32) p34 p35 w400 s.uc.epoch w480
    bs448 b448 b496 b880 0
  have hst_len : stBytes.length = 928 := epilogueStateBytes_length hb448 hb496 hb880
  have hpref : stBytes.take 464 = leBytes64 12#64 ++ (bs448 ++ leBytes64 s.uc.epoch) := by
    have h0 := epilogueStateBytes_take464_split 12#64 p1 p34 p35 w400 s.uc.epoch w480
      bs448 b448 b496 b880 0 (by omega)
    rw [List.drop_zero, List.take_of_length_le (by omega : bs448.length ≤ 448)] at h0
    simpa only [stBytes, BitVec.reduceZeroExtend] using h0
  refine pack_epilogue_result_none block outPtr 12#64 456 (.ct2Sampled s) stBytes
    (bs448 ++ leBytes64 s.uc.epoch) b432 H448 p35 hout_bnd hst_len (by omega)
    (by simp [hbs448_len]) hb432 hpref fun tail htail => ?_
  dsimp only [StatesOwn]
  refine Entails.trans ?_ (sepExists_intro _ tail)
  refine pure_sepConj_intro_left ⟨by omega, htail⟩ ?_
  have h464 : BitVec.ofNat 64 (8 + 456) = 0x1d0#64 := by decide
  rw [h464, ptsTo_append (by simp [hbs448_len])]
  have h448_bv : BitVec.ofNat 64 bs448.length = 448#64 := by rw [hbs448_len]
  rw [h448_bv]
  have hrec := hrec_ct2 (outPtr + 8#64) (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 456) (by omega))
  sep_rw [hrec]; sep_cancel

section
variable {F : ShaCompress} {K : MlKem}
  {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} {m : MallocngIface onExit pl}
  (deps : SpqrRecvDeps F K onExit pl ctx m)
  (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)

private abbrev epilogueArgs448 (outPtr : BitVec 64) (bs : List (BitVec 8)) : List Val :=
  [.i64 (word64OfBytesLE bs 16), .i64 (word64OfBytesLE bs 0),
   .i64 (word64OfBytesLE bs 24), .v128 (word128OfBytesLE bs 32),
   .i64 (word64OfBytesLE bs 48), .v128 (word128OfBytesLE bs 56),
   .v128 (word128OfBytesLE bs 80), .i64 (word64OfBytesLE bs 96),
   .v128 (word128OfBytesLE bs 104), .i64 (word64OfBytesLE bs 120),
   .v128 (word128OfBytesLE bs 128), .v128 (word128OfBytesLE bs 144),
   .v128 (word128OfBytesLE bs 160), .v128 (word128OfBytesLE bs 176),
   .v128 (word128OfBytesLE bs 192), .v128 (word128OfBytesLE bs 208),
   .v128 (word128OfBytesLE bs 224), .v128 (word128OfBytesLE bs 240),
   .i64 (outPtr + 264#64),
   .v128 (word128OfBytesLE bs 256), .v128 (word128OfBytesLE bs 272),
   .v128 (word128OfBytesLE bs 288), .v128 (word128OfBytesLE bs 304),
   .v128 (word128OfBytesLE bs 320), .v128 (word128OfBytesLE bs 336),
   .v128 (word128OfBytesLE bs 352), .v128 (word128OfBytesLE bs 368),
   .v128 (word128OfBytesLE bs 384), .v128 (word128OfBytesLE bs 400),
   .v128 (word128OfBytesLE bs 416), .v128 (word128OfBytesLE bs 432)]

private def ct2Words448 (bs448 : List (BitVec 8)) : List Val :=
  [.i64 (word64OfBytesLE bs448 0), .i64 (word64OfBytesLE bs448 16),
   .i64 (word64OfBytesLE bs448 24), .v128 (word128OfBytesLE bs448 32),
   .v128 (word128OfBytesLE bs448 56), .i64 (word64OfBytesLE bs448 48),
   .v128 (word128OfBytesLE bs448 80), .v128 (word128OfBytesLE bs448 104),
   .i64 (word64OfBytesLE bs448 96), .i64 (word64OfBytesLE bs448 120),
   .v128 (word128OfBytesLE bs448 128), .v128 (word128OfBytesLE bs448 144),
   .v128 (word128OfBytesLE bs448 160), .v128 (word128OfBytesLE bs448 176),
   .v128 (word128OfBytesLE bs448 192), .v128 (word128OfBytesLE bs448 208),
   .v128 (word128OfBytesLE bs448 224), .v128 (word128OfBytesLE bs448 240),
   .v128 (word128OfBytesLE bs448 272), .v128 (word128OfBytesLE bs448 256),
   .v128 (word128OfBytesLE bs448 304), .v128 (word128OfBytesLE bs448 288),
   .v128 (word128OfBytesLE bs448 336), .v128 (word128OfBytesLE bs448 320),
   .v128 (word128OfBytesLE bs448 368), .v128 (word128OfBytesLE bs448 352),
   .v128 (word128OfBytesLE bs448 400), .v128 (word128OfBytesLE bs448 384),
   .v128 (word128OfBytesLE bs448 432), .v128 (word128OfBytesLE bs448 416)]

private abbrev ct2SpillPre (ab : AllocaId → BitVec 64) (outPtr selfPtr msgPtr : BitVec 64)
    (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (bs448 tail464 : List (BitVec 8)) (H448 : SepProp) : SepProp :=
  ptsToU64 (ab 0 + 408#64) .full (word64OfBytesLE bs448 72) ∗
  ptsToU64 (ab 0 + 416#64) .full s.uc.epoch ∗
  ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE bs448 8) ∗
  ptsToUninit (ab 0) 408 ∗ ptsToUninit (ab 0 + 432#64) 3632 ∗
  ptsToUninit outPtr 960 ∗
  ptsToU64 selfPtr .full 12#64 ∗ ptsTo (selfPtr + 8#64) .full bs448 ∗
  ptsToU64 (selfPtr + 456#64) .full s.uc.epoch ∗ ptsTo (selfPtr + 464#64) .full tail464 ∗
  H448 ∗ ptsToU64 msgPtr dqMsg msg.epoch ∗ MessagePayloadOwn msgPtr dqMsg msg.payload ∗
  ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
  m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗ emp

private theorem ct2Sampled_blk62_next
    (ab : AllocaId → BitVec 64) (hab : AllocaBaseOk [4064] ab)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (bs448 tail464 : List (BitVec 8)) (H448 : SepProp)
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64) (hmsg_bnd : msgPtr.toNat + 48 ≤ 2 ^ 64)
    (hnp : !(States.recv K (.ct2Sampled s) msg).isPanic)
    (hbs448_len : bs448.length = 448) (htail464 : tail464.length = 464)
    (hgt : s.uc.epoch.toNat < msg.epoch.toNat) (heq_next : msg.epoch = s.uc.epoch + 1#64)
    (hrec_ct2 : ∀ q : BitVec 64, q.toNat + 456 ≤ 2 ^ 64 →
      (ptsTo q .full bs448 ∗ ptsToU64 (q + 448#64) .full s.uc.epoch ∗ H448) ⊢
        ChunkedCt2SampledOwn m.Block q .full s) :
    StatesRecvReaches deps contracts ab outPtr selfPtr (.ct2Sampled s)
      (States.recv K (.ct2Sampled s) msg) (MessageOwn msgPtr dqMsg msg)
      (LogFilterOff pl dqLog logVal) physAvail slotsAvail 62
      (.i64 msg.epoch :: ct2Words448 bs448 ++ [.i64 msgPtr, .i64 outPtr, .i64 (selfPtr + 264#64)])
      (ct2SpillPre (pl := pl) (m := m) ab outPtr selfPtr msgPtr dqMsg dqLog logVal s msg
        physAvail slotsAvail bs448 tail464 H448) := by
  dsimp only [ct2Words448, List.cons_append, List.nil_append]
  have hab_bnd := hab_4064_bnd hab
  have hgt_bv : msg.epoch > s.uc.epoch := BitVec.lt_def.mpr hgt
  have hbeq_next : (msg.epoch == s.uc.epoch + 1#64) = true := beq_iff_eq.mpr heq_next
  cases hne_res : s.recv_next_epoch msg.epoch with
  | error e =>
    exfalso
    unfold States.recv at hnp
    dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.epoch] at hnp
    simp only [hgt_bv, hbeq_next, ↓reduceIte, hne_res,
      CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic,
      CryptoVerification.LibsignalSpqrV1.StatesResult.isPanic] at hnp
    exact Bool.noConfusion hnp
  | ok res =>
    have hrecv : States.recv K (.ct2Sampled s) msg =
        .ok { key := none, state := .keysUnsampled res } := by
      unfold States.recv; dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.epoch]
      simp only [hgt_bv, hbeq_next, ↓reduceIte, hne_res,
        CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic]; rfl
    rw [hrecv]
    dsimp only [ct2SpillPre]
    ir_open_log_filter deps, contracts, pl, dqLog, logVal, hlog_le
    ir_enter; ir_steps
    refine ⟨fun _ => ?_, fun h => absurd (logFilterOff_ls2 hlog_le) (by rw [h]; decide)⟩
    ir_enter
    ir_alloca_split (ab 0 + 432#64) [464, 56, 824, 456, 1832]
    ir_steps
    have hlo := ptsTo_join_cells448_lo (ab 0 + 1776#64) bs448 (by omega)
    have hhi := ptsTo_join_cells448_hi (ab 0 + 1776#64) bs448 (by omega)
    have hjn := ptsTo_join_take_drop (ab 0 + 1776#64) bs448 (n := 192) (m := 256) (by omega)
    rw [List.take_of_length_le (by omega : bs448.length ≤ 192 + 256)] at hjn
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hlo hhi hjn
    simp only [BitVec.ofInt_ofNat, BitVec.add_assoc, BitVec.reduceAdd]
    ir_sep_rw [hlo, hhi, hjn]
    have hpack_1776 := hrec_ct2 (ab 0 + 1776#64) (hab_ab_bnd hab 1776 456 (by omega))
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_1776
    ir_sep_apply hpack_1776
    ir_call (abiCallSpec 3 0
      (ct2SampledRecvNextEpochSpec F m.Heap m.Block (ab 0 + 896#64) (ab 0 + 1776#64)
        s msg.epoch res physAvail slotsAvail contracts.ct2NextSN))
    rotate_left 1
    · exact ⟨ab 0 + 896#64, ab 0 + 1776#64, s, msg.epoch, res, physAvail, slotsAvail, rfl⟩
    · exact ⟨rfl, rfl, rfl, hne_res,
        hab_ab_al8 hab 896 (by decide) (by omega), hab_ab_bnd hab 896 0x38 (by omega),
        hab_ab_al8 hab 1776 (by decide) (by omega), hab_ab_bnd hab 1776 0x1c8 (by omega)⟩
    ir_exists physAfter; ir_pure_left hpa
    ir_sep_apply (relocatable_unchunkedKeysUnsampledOwn m.Block res.uc (ab 0 + 896#64)
      (hab_ab_bnd hab 896 56 (by omega)))
    ir_exists bs56; ir_exists H56; ir_pure_left ⟨hbs56_len, h56_rec⟩
    ir_undefs; ir_steps_all; ir_undefs
    ir_enter; ir_steps_all
    dsimp only [VDec.IR.envGetList, VDec.IR.envGet]
    ir_alloca_reclaim selfPtr 928 [8, 448, 8, 464]
    ir_alloca_reclaim (ab 0 + 896#64) 3168 [56, 824, 456, 1832]
    ir_alloca_split (ab 0) [400, 8]
    ir_materialize_uninit (ab 0 + 400#64) b400 hb400
    ir_sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 400#64) b400 hb400]
    ir_prep_epilogue464 ab, b432, hb432, b448, hb448, b480, hb480, b496, hb496, b880, hb880
    ir_sep_apply (messageOwn_of_split msgPtr dqMsg msg hmsg_bnd)
    ir_sep_apply (ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes)
    ir_sep_apply (logFilterOff_repack pl dqLog logVal hlog_le)
    refine VDec.IR.IRReaches.conseq ?_
      (epilogue_163_finish_ok deps contracts ab hab
        (word64OfBytesLE b400 0) (word64OfBytesLE bs448 72) s.uc.epoch
        (word64OfBytesLE bs56 8) (word64OfBytesLE b480 0)
        (.ct2Sampled s) (.ok { key := none, state := .keysUnsampled res })
        H56 (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail physAfter slotsAvail hout_bnd hb432 hb448 hb496 hb880
        (Nat.le_trans (Nat.sub_le _ _) hpa) (Nat.sub_le _ _) ?_)
    · simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]; sep_cancel
    · refine pack_epilogue_result_none m.Block outPtr 2#64 56 (.keysUnsampled res) _ bs56
        b432 H56 _ hout_bnd (epilogueStateBytes_length hb448 hb496 hb880)
        (by omega) hbs56_len hb432 ?_ fun tail htail => ?_
      · rw [epilogueStateBytes_take64_direct]
        simp (discharger := omega) only [BitVec.reduceZeroExtend, List.append_assoc,
          leBytes64_word64OfBytesLE_eq_take_drop bs56,
          leBytes128_word128OfBytesLE_eq_readSlice bs56]
        repeat rw [slice_cons_right bs56 (by omega) (by omega)]
        rw [slice_append_contig bs56 (by omega) (by omega),
          List.drop_zero, List.take_of_length_le (by omega : bs56.length ≤ 56)]
      · dsimp only [StatesOwn]
        refine Entails.trans ?_ (sepExists_intro _ tail)
        refine pure_sepConj_intro_left ⟨by omega, htail⟩ ?_
        have h64 : BitVec.ofNat 64 (8 + 56) = 64#64 := by decide
        rw [h64]
        sep_rw [h56_rec (outPtr + 8#64)
          (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 56) (by omega))]
        sep_cancel

private theorem ct2Sampled_blk115_err
    (ab : AllocaId → BitVec 64)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat) (tail464 : List (BitVec 8))
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64) (hself_bnd : selfPtr.toNat + 928 ≤ 2 ^ 64)
    (hmsg_bnd : msgPtr.toNat + 48 ≤ 2 ^ 64) (htail464 : tail464.length = 464)
    (hrecv : States.recv K (.ct2Sampled s) msg = .error (.err (.epochOutOfRange msg.epoch)))
    (w408 w416 w424 : BitVec 64) :
    StatesRecvReaches deps contracts ab outPtr selfPtr (.ct2Sampled s)
      (States.recv K (.ct2Sampled s) msg) (MessageOwn msgPtr dqMsg msg)
      (LogFilterOff pl dqLog logVal) physAvail slotsAvail 115
      [.i64 outPtr, .i64 msg.epoch, .i64 (selfPtr + 8#64)]
      (ptsToU64 (ab 0 + 408#64) .full w408 ∗ ptsToU64 (ab 0 + 416#64) .full w416 ∗
       ptsToU64 (ab 0 + 424#64) .full w424 ∗
       ptsToUninit (ab 0) 408 ∗ ptsToUninit (ab 0 + 432#64) 3632 ∗
       ptsToUninit outPtr 960 ∗
       ptsToU64 selfPtr .full 12#64 ∗
       ChunkedCt2SampledOwn m.Block (selfPtr + 8#64) .full s ∗
       ptsTo (selfPtr + 464#64) .full tail464 ∗
       ptsToU64 msgPtr dqMsg msg.epoch ∗ MessagePayloadOwn msgPtr dqMsg msg.payload ∗
       ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
       m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗ emp) := by
  rw [hrecv]
  ir_enter
  ir_alloca_split outPtr [8, 1, 7, 8, 8, 928]
  ir_materialize_uninit (outPtr + 9#64) pad7 hpad7
  ir_materialize_uninit (outPtr + 24#64) pad8 hpad8
  ir_materialize_uninit (outPtr + 32#64) tail928 htail928
  ir_alloca_reclaim (ab 0) 4064 [408, 8, 8, 8, 3632]
  ir_alloca_reclaim selfPtr 8 [8]
  ir_alloca_reclaim (selfPtr + 464#64) 464 [464]
  ir_steps
  have herr_pack := statesRecvResultOwn_err_epochOutOfRange (F := F) m.Block outPtr msg.epoch
    pad7 pad8 tail928 hout_bnd hpad7 hpad8 htail928
  have h4 : BitVec.truncate 8 4#32 = 4#8 := by decide
  ir_call (abiCallSpec 1 0 (dropGlueSpec m.Heap (selfPtr + 8#64) 0x1c8
    (ChunkedCt2SampledOwn m.Block (selfPtr + 8#64) .full s)
    physAvail slotsAvail deps.dropCt2SampledSN))
  rotate_left 1
  · exact ⟨selfPtr + 8#64, s, physAvail, slotsAvail, rfl⟩
  · exact ⟨rfl, add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 456) (by omega)⟩
  intro rv; dsimp only [VDec.Lift.abiCallPost, dropGlueSpec]
  cases rv with
  | nil =>
    change ((∃ₛ physAfter, ⌜physAvail ≤ physAfter⌝ ∗
      ptsToUninit (selfPtr + 8#64) 0x1c8 ∗ m.Heap physAfter slotsAvail) ∗ _) ⊢ _
    rw [AtomSep.sepExists_sepConj_left]; refine sepExists_elim fun physAfter => ?_
    refine Entails.trans (by sep_perm : _ ⊢ ⌜physAvail ≤ physAfter⌝ ∗ _)
      (pure_sepConj_elim_left fun hpa => ?_)
    refine Entails.trans ?_ (sepExists_intro _ physAfter)
    refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
    refine Entails.trans ?_
      (pure_sepConj_intro_left ⟨Nat.le_trans (Nat.sub_le _ _) hpa, Nat.sub_le _ _⟩ Entails.rfl)
    simp only [h4]
    sep_rw [ptsToUninit_reclaim_self928 selfPtr (sz := 456) (tail := 464) rfl, herr_pack,
      messageOwn_of_split msgPtr dqMsg msg hmsg_bnd, ptsTo_discarded_elim]; sep_cancel
  | cons _ _ => change (⌜False⌝ ∗ _) ⊢ _; exact pure_sepConj_elim_left False.elim

private theorem ct2Sampled_blk71_same
    (ab : AllocaId → BitVec 64) (hab : AllocaBaseOk [4064] ab)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (bs448 tail464 : List (BitVec 8)) (H448 : SepProp)
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64) (hmsg_bnd : msgPtr.toNat + 48 ≤ 2 ^ 64)
    (hbs448_len : bs448.length = 448) (htail464 : tail464.length = 464)
    (hrec_ct2 : ∀ q : BitVec 64, q.toNat + 456 ≤ 2 ^ 64 →
      (ptsTo q .full bs448 ∗ ptsToU64 (q + 448#64) .full s.uc.epoch ∗ H448) ⊢
        ChunkedCt2SampledOwn m.Block q .full s)
    (hrecv : States.recv K (.ct2Sampled s) msg = .ok { key := none, state := .ct2Sampled s }) :
    StatesRecvReaches deps contracts ab outPtr selfPtr (.ct2Sampled s)
      (States.recv K (.ct2Sampled s) msg) (MessageOwn msgPtr dqMsg msg)
      (LogFilterOff pl dqLog logVal) physAvail slotsAvail 71
      ([.i64 outPtr, .i64 msgPtr] ++ epilogueArgs448 outPtr bs448 ++ [.i64 (selfPtr + 264#64)])
      (ct2SpillPre (pl := pl) (m := m) ab outPtr selfPtr msgPtr dqMsg dqLog logVal s msg
        physAvail slotsAvail bs448 tail464 H448) := by
  rw [hrecv]
  dsimp only [epilogueArgs448, ct2SpillPre, List.cons_append, List.nil_append]
  ir_enter; ir_steps_all; ir_enter; ir_steps_all
  ir_alloca_reclaim selfPtr 928 [8, 448, 8, 464]
  ir_alloca_split (ab 0) [400, 8]
  ir_alloca_split (ab 0 + 432#64) [464, 3168]
  ir_materialize_uninit (ab 0 + 400#64) b400 hb400
  ir_sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 400#64) b400 hb400]
  ir_prep_epilogue464 ab, b432, hb432, b448, hb448, b480, hb480, b496, hb496, b880, hb880
  ir_sep_apply (messageOwn_of_split msgPtr dqMsg msg hmsg_bnd)
  ir_sep_apply (ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes)
  refine VDec.IR.IRReaches.conseq ?_
    (epilogue_163_finish_ok deps contracts ab hab
      (word64OfBytesLE b400 0) (word64OfBytesLE bs448 72) s.uc.epoch
      (word64OfBytesLE bs448 8) (word64OfBytesLE b480 0)
      (.ct2Sampled s) (.ok { key := none, state := .ct2Sampled s })
      H448 (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal)
      physAvail slotsAvail physAvail slotsAvail hout_bnd hb432 hb448 hb496 hb880
      (Nat.sub_le _ _) (Nat.sub_le _ _) ?_)
  · simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]; sep_cancel
  · simpa only [epilogueSliceBytes, Nat.zero_add] using
      ct2Sampled_pack_result m.Block outPtr msgPtr (selfPtr + 264#64)
        (ab 0 + 1160#64) (word64OfBytesLE b400 0) (word64OfBytesLE b480 0) s
        bs448 b432 b448 b496 b880 H448 hout_bnd hbs448_len hb432 hb448 hb496 hb880 hrec_ct2

private theorem ct2Sampled_blk60_gt
    (ab : AllocaId → BitVec 64) (hab : AllocaBaseOk [4064] ab)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (bs448 tail464 : List (BitVec 8)) (H448 : SepProp)
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64) (hself_bnd : selfPtr.toNat + 928 ≤ 2 ^ 64)
    (hmsg_bnd : msgPtr.toNat + 48 ≤ 2 ^ 64) (hnp : !(States.recv K (.ct2Sampled s) msg).isPanic)
    (hbs448_len : bs448.length = 448) (htail464 : tail464.length = 464)
    (hgt : s.uc.epoch.toNat < msg.epoch.toNat)
    (hrec_ct2 : ∀ q : BitVec 64, q.toNat + 456 ≤ 2 ^ 64 →
      (ptsTo q .full bs448 ∗ ptsToU64 (q + 448#64) .full s.uc.epoch ∗ H448) ⊢
        ChunkedCt2SampledOwn m.Block q .full s) :
    StatesRecvReaches deps contracts ab outPtr selfPtr (.ct2Sampled s)
      (States.recv K (.ct2Sampled s) msg) (MessageOwn msgPtr dqMsg msg)
      (LogFilterOff pl dqLog logVal) physAvail slotsAvail 60
      ([.i64 msg.epoch, .i64 outPtr, .i64 (selfPtr + 8#64)] ++ ct2Words448 bs448 ++
       [.i64 msgPtr, .i64 (selfPtr + 264#64)])
      (ct2SpillPre (pl := pl) (m := m) ab outPtr selfPtr msgPtr dqMsg dqLog logVal s msg
        physAvail slotsAvail bs448 tail464 H448) := by
  dsimp only [ct2Words448, ct2SpillPre, List.cons_append, List.nil_append]
  ir_enter; ir_steps
  ir_branch_bv hovf
  · exfalso
    have hsum : (s.uc.epoch + 1#64).toNat = s.uc.epoch.toNat + 1 := by
      rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega
    have h0 : (s.uc.epoch + 1#64).toNat = 0 := by rw [beq_iff_eq.mp hovf]; rfl
    omega
  ir_enter; ir_steps
  ir_branch_bv hne_next
  · have hneq : msg.epoch ≠ s.uc.epoch + 1#64 := bne_iff_ne.mp hne_next
    have hrecv : States.recv K (.ct2Sampled s) msg = .error (.err (.epochOutOfRange msg.epoch)) := by
      unfold States.recv; dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.epoch]
      have hgt_bv : s.uc.epoch < msg.epoch := BitVec.lt_def.mpr hgt
      simp [hgt_bv, hneq]
    have hpack_self := hrec_ct2 (selfPtr + 8#64)
      (add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 456) (by omega))
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_self
    ir_sep_apply hpack_self
    exact VDec.IR.IRReaches.conseq (by simp only [BitVec.ofNat_eq_ofNat]; sep_cancel)
      (ct2Sampled_blk115_err deps contracts ab outPtr selfPtr msgPtr dqMsg dqLog logVal
        s msg physAvail slotsAvail tail464 hout_bnd hself_bnd hmsg_bnd htail464 hrecv _ _ _)
  · have heq_next : msg.epoch = s.uc.epoch + 1#64 := by simpa [bne_iff_ne] using hne_next
    exact VDec.IR.IRReaches.conseq (by dsimp only [ct2SpillPre]; sep_cancel)
      (ct2Sampled_blk62_next deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
        s msg physAvail slotsAvail bs448 tail464 H448 hout_bnd hmsg_bnd hnp
        hbs448_len htail464 hgt heq_next hrec_ct2)

private theorem ct2Sampled_blk59_dispatch
    (ab : AllocaId → BitVec 64) (hab : AllocaBaseOk [4064] ab)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (bs448 tail464 : List (BitVec 8)) (H448 : SepProp)
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64) (hself_bnd : selfPtr.toNat + 928 ≤ 2 ^ 64)
    (hmsg_bnd : msgPtr.toNat + 48 ≤ 2 ^ 64) (hnp : !(States.recv K (.ct2Sampled s) msg).isPanic)
    (hbs448_len : bs448.length = 448) (htail464 : tail464.length = 464)
    (hrec_ct2 : ∀ q : BitVec 64, q.toNat + 456 ≤ 2 ^ 64 →
      (ptsTo q .full bs448 ∗ ptsToU64 (q + 448#64) .full s.uc.epoch ∗ H448) ⊢
        ChunkedCt2SampledOwn m.Block q .full s) :
    StatesRecvReaches deps contracts ab outPtr selfPtr (.ct2Sampled s)
      (States.recv K (.ct2Sampled s) msg) (MessageOwn msgPtr dqMsg msg)
      (LogFilterOff pl dqLog logVal) physAvail slotsAvail 59
      [.i64 selfPtr, .i64 msgPtr, .i64 (selfPtr + 0x108#64), .i64 outPtr,
       .i64 msgPtr, .i64 (outPtr + 0x108#64)]
      (ptsToUninit (ab 0) 4064 ∗ ptsToUninit outPtr 960 ∗
       ptsToU64 selfPtr .full 12#64 ∗ ptsTo (selfPtr + 8#64) .full bs448 ∗
       ptsToU64 (selfPtr + 456#64) .full s.uc.epoch ∗ ptsTo (selfPtr + 464#64) .full tail464 ∗
       H448 ∗ ptsToU64 msgPtr dqMsg msg.epoch ∗ MessagePayloadOwn msgPtr dqMsg msg.payload ∗
       ptsTo (pl.atomAddr statesRecvJtAtom.id) .discarded statesRecvJtAtom.bytes ∗
       m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗ emp) := by
  ir_enter; ir_steps_all
  rw [rustOrd64_eval msg.epoch s.uc.epoch]
  ir_branch_bv hord_ne
  · have hle : msg.epoch.toNat ≤ s.uc.epoch.toNat := by
      by_cases hlt : msg.epoch.toNat < s.uc.epoch.toNat
      · omega
      · by_cases heq : msg.epoch = s.uc.epoch
        · rw [heq]
        · simp [hlt, heq] at hord_ne
    have hrecv : States.recv K (.ct2Sampled s) msg = .ok { key := none, state := .ct2Sampled s } := by
      unfold States.recv; dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled.epoch]
      exact ite_eq_right_iff.mpr fun hgt => by simp only [BitVec.lt_def] at hgt; omega
    exact VDec.IR.IRReaches.conseq
      (by dsimp only [ct2SpillPre]; simp only [BitVec.add_assoc, BitVec.ofInt_ofNat, BitVec.reduceAdd]; sep_cancel)
      (ct2Sampled_blk71_same deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
        s msg physAvail slotsAvail bs448 tail464 H448 hout_bnd hmsg_bnd hbs448_len htail464
        hrec_ct2 hrecv)
  · have hgt : s.uc.epoch.toNat < msg.epoch.toNat := by
      by_cases hlt : msg.epoch.toNat < s.uc.epoch.toNat
      · simp [hlt] at hord_ne
      · by_cases heq : msg.epoch = s.uc.epoch
        · rw [heq] at hord_ne; simp at hord_ne
        · have : msg.epoch.toNat ≠ s.uc.epoch.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
          omega
    exact VDec.IR.IRReaches.conseq
      (by dsimp only [ct2SpillPre]; simp only [BitVec.add_assoc, BitVec.ofInt_ofNat, BitVec.reduceAdd]; sep_cancel)
      (ct2Sampled_blk60_gt deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
        s msg physAvail slotsAvail bs448 tail464 H448 hout_bnd hself_bnd hmsg_bnd hnp
        hbs448_len htail464 hgt hrec_ct2)

end

theorem arm_ct2Sampled_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct2Sampled spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (_hwf : StatesWf (.ct2Sampled s)) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.ct2Sampled s) msg
        (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail
        (statesRecvPhysNeed deps contracts (.ct2Sampled s))
        (statesRecvSlotsNeed deps contracts (.ct2Sampled s))
        (statesRecvStackNeed deps contracts)) := by
  refine statesRecv_lift_spec deps contracts hctx hpl _ rfl (fun _ => rfl) (fun _ _ => rfl) ?_
  intro ab x0 x1 x2 v2 v3 hab
  dsimp only [statesRecvSpec]
  ir_pure_left ⟨hx0, hx1, hx2, hout_nn, hout_al, hout_bnd, hself_nn, hself_al, hself_bnd,
    hmsg_nn, hmsg_al, hmsg_bnd, hnp, hphys, hslots⟩
  subst x0 x1 x2
  dsimp only [StatesOwn, ChunkedCt2SampledOwn, UnchunkedCt2SentOwn]
  ir_sep_rw [messageOwn_eq_split msgPtr dqMsg msg]
  ir_exists tail464; ir_pure_left ⟨_, htail464⟩
  ir_pure_left _; ir_pure_left _; ir_pure_left _
  refine VDec.IR.IRReaches.conseq (by
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
    sep_perm : _ ⊢
    (PolyEncoderOwn m.Block (selfPtr + 8#64) .full s.sending_ct2 ∗
      AuthenticatorOwn m.Block (selfPtr + 8#64 + 0x190#64) .full s.uc.auth) ∗ _) ?_
  refine ir_reloc_open (relocatable_chunkedCt2Sampled_prefix m.Block s)
    (add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 448) (by omega))
    fun bs448 H448 hbs448_len h448_rec => ?_
  have hrec_ct2 : ∀ q : BitVec 64, q.toNat + 456 ≤ 2 ^ 64 →
      (ptsTo q .full bs448 ∗ ptsToU64 (q + 448#64) .full s.uc.epoch ∗ H448) ⊢
        ChunkedCt2SampledOwn m.Block q .full s := fun q hq => by
    dsimp only [ChunkedCt2SampledOwn, UnchunkedCt2SentOwn]
    refine pure_sepConj_intro_left hq ?_
    have h448 := h448_rec q (by omega)
    have h1c0 : q + 0x190#64 + 0x30#64 = q + 448#64 := by rw [BitVec.add_assoc]; congr 1
    rw [h1c0]
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left
      (add_ofNat_bound (ptr := q) (n1 := 0x190) (n2 := 0x38) (by omega)) Entails.rfl))
    sep_rw [h448]; sep_cancel
  have hjt : (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs).symAddr 23 =
      pl.atomAddr statesRecvJtAtom.id := BitVec.add_zero _
  ir_enter; ir_steps
  ir_load16_u32_slice_dq .discarded, (pl.atomAddr statesRecvJtAtom.id), 10, statesRecvJtAtom.bytes,
    (by dsimp only [VDec.IR.envGet, VDec.IR.Val.as64]; rw [hjt]; congr 1),
    (by rw [statesRecvJtAtom_bytes_len])
  rw [statesRecvJtAtom_entry_eq 10 (by omega)]
  ir_switch (412#64)
  exact VDec.IR.IRReaches.conseq (by sep_cancel)
    (ct2Sampled_blk59_dispatch deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
      s msg physAvail slotsAvail bs448 tail464 H448 hout_bnd hself_bnd hmsg_bnd hnp
      hbs448_len htail464 hrec_ct2)

/-! ## 2. Arm 8 (`EkReceivedCt1Sampled`): `arm_ekReceivedCt1Sampled_ok` & `ct1Ack_reaches` -/

/-- `MessageOwn` specialized to `.ct1Ack b` with its single-byte payload exposed at `+0x09`
(`1#8` for `true`, `0#8` for `false`, `38` B trailing padding at `+0x0a..+0x30`). -/
@[expose] def SplitCt1AckMsgOwn (msgPtr : BitVec 64) (dqMsg : Dfrac)
    (ep : Epoch) (b : Bool) (tail38 : List (BitVec 8)) : SepProp :=
  ⌜msgPtr.toNat + 0x30 ≤ 2 ^ 64⌝ ∗
  ptsToU64 msgPtr dqMsg ep ∗
  (⌜tail38.length = 38⌝ ∗
    ptsToU8 (msgPtr + 8#64) dqMsg 4#8 ∗
    ptsToU8 (msgPtr + 9#64) dqMsg (if b then 1#8 else 0#8) ∗
    ptsTo (msgPtr + 0x0a#64) dqMsg tail38)

/-- Shared postcondition body for `States::recv` with an arbitrary `msgFull` predicate. -/
@[expose] def RecvPostOut {F : ShaCompress}
    (heap : Nat → Nat → SepProp) (block : BitVec 64 → Nat → SepProp)
    (outPtr selfPtr : BitVec 64)
    (res : StatesResult (V1Recv spqrPolyApi (spqrAuthApi F)))
    (msgFull extraPost : SepProp)
    (physAvail slotsAvail physNeed slotsNeed : Nat) : SepProp :=
  ∃ₛ physAfter slotsAfter : Nat,
    ⌜physAvail - physNeed ≤ physAfter ∧ slotsAvail - slotsNeed ≤ slotsAfter⌝ ∗
    StatesRecvResultOwn (F := F) block outPtr .full res ∗
    ptsToUninit selfPtr 0x3a0 ∗
    msgFull ∗
    heap physAfter slotsAfter ∗
    extraPost

section
variable {F : ShaCompress} {K : MlKem}
  {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} {m : MallocngIface onExit pl}
  (deps : SpqrRecvDeps F K onExit pl ctx m)
  (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)

private abbrev ekRecvSpillPre (ab : AllocaId → BitVec 64) (outPtr selfPtr msgPtr : BitVec 64)
    (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled
      spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (msgPay H520 : SepProp) (physAvail slotsAvail : Nat)
    (bs520 tail392 : List (BitVec 8)) : SepProp :=
  ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE bs520 456) ∗
  ptsToU64 (ab 0 + 408#64) .full (word64OfBytesLE bs520 72) ∗
  ptsToU64 (ab 0 + 416#64) .full (word64OfBytesLE bs520 448) ∗
  ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE bs520 8) ∗
  ptsTo (ab 0 + 2672#64) .full (leBytes128 (word128OfBytesLE bs520 480)) ∗
  ptsTo (ab 0 + 3776#64) .full (leBytes128 (word128OfBytesLE bs520 504)) ∗
  ptsToUninit (ab 0) 400 ∗ ptsToUninit (ab 0 + 432#64) 2240 ∗
  ptsToUninit (ab 0 + 2688#64) 1088 ∗ ptsToUninit (ab 0 + 3792#64) 272 ∗
  ptsToUninit outPtr 960 ∗ ptsToU64 selfPtr .full 10#64 ∗
  ptsTo (selfPtr + 8#64) .full bs520 ∗
  ptsToU64 (selfPtr + 8#64 + 520#64) .full s.uc.epoch ∗
  ptsTo (selfPtr + 536#64) .full tail392 ∗
  H520 ∗ ptsToU64 msgPtr dqMsg msg.epoch ∗ msgPay ∗
  m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗ emp

private theorem ekRecv_blk112_ignore
    (ab : AllocaId → BitVec 64) (hab : AllocaBaseOk [4064] ab)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled
      spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (msgPay H520 : SepProp)
    (physAvail slotsAvail : Nat) (bs520 tail392 : List (BitVec 8))
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64) (hmsg_bnd : msgPtr.toNat + 48 ≤ 2 ^ 64)
    (hbs520_len : bs520.length = 520) (htail392 : tail392.length = 392)
    (hrec_ek : ∀ q : BitVec 64, q.toNat + 528 ≤ 2 ^ 64 →
      (ptsTo q .full bs520 ∗ ptsToU64 (q + 520#64) .full s.uc.epoch ∗ H520) ⊢
        ChunkedEkReceivedCt1SampledOwn m.Block q .full s)
    (hrecv_eq : States.recv K (.ekReceivedCt1Sampled s) msg =
      .ok { key := none, state := .ekReceivedCt1Sampled s }) :
    StatesRecvReaches deps contracts ab outPtr selfPtr (.ekReceivedCt1Sampled s)
      (States.recv K (.ekReceivedCt1Sampled s) msg)
      (⌜msgPtr.toNat + 0x30 ≤ 2 ^ 64⌝ ∗ ptsToU64 msgPtr dqMsg msg.epoch ∗ msgPay)
      (LogFilterOff pl dqLog logVal) physAvail slotsAvail 112
      ([.i64 selfPtr, .i64 (word64OfBytesLE bs520 472), .i64 outPtr,
        .i64 (word64OfBytesLE bs520 496)] ++ epilogueArgs448 outPtr bs520 ++
       [.i64 (word64OfBytesLE bs520 464)])
      (ekRecvSpillPre (pl := pl) (m := m) ab outPtr selfPtr msgPtr dqMsg dqLog logVal s msg
        msgPay H520 physAvail slotsAvail bs520 tail392) := by
  dsimp only [epilogueArgs448, ekRecvSpillPre, List.cons_append, List.nil_append]
  ir_enter; ir_steps_all
  ir_alloca_reclaim selfPtr 928 [8, 520, 8, 392]
  ir_alloca_reclaim (ab 0 + 896#64) 3168 [1776, 16, 1088, 16, 272]
  ir_alloca_split (ab 0 + 432#64) [16, 32, 8, 8]
  ir_alloca_split (ab 0 + 520#64) [352, 8]
  ir_materialize_uninit (ab 0 + 432#64) b432 hb432
  ir_materialize_uninit (ab 0 + 448#64) b448 hb448
  ir_materialize_uninit (ab 0 + 480#64) b480 hb480
  ir_materialize_uninit (ab 0 + 520#64) b520 hb520
  ir_sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 480#64) b480 hb480]
  have hb496_len : (leBytes128 (word128OfBytesLE bs520 504) ++
      (leBytes64 s.uc.epoch ++ b520)).length = 376 := by simp [hb520]
  ir_sep_apply (show (ptsToU64 msgPtr dqMsg msg.epoch ∗ msgPay) ⊢
    (⌜msgPtr.toNat + 0x30 ≤ 2 ^ 64⌝ ∗ ptsToU64 msgPtr dqMsg msg.epoch ∗ msgPay)
    from pure_sepConj_intro_left hmsg_bnd Entails.rfl)
  rw [hrecv_eq]
  refine VDec.IR.IRReaches.conseq ?_
    (epilogue_163_finish_ok deps contracts ab hab
      (word64OfBytesLE bs520 456) (word64OfBytesLE bs520 72)
      (word64OfBytesLE bs520 448) (word64OfBytesLE bs520 8)
      (word64OfBytesLE b480 0)
      (b880 := leBytes128 (word128OfBytesLE bs520 480))
      (.ekReceivedCt1Sampled s) (.ok { key := none, state := .ekReceivedCt1Sampled s })
      H520 (⌜msgPtr.toNat + 0x30 ≤ 2 ^ 64⌝ ∗ ptsToU64 msgPtr dqMsg msg.epoch ∗ msgPay)
      (LogFilterOff pl dqLog logVal) physAvail slotsAvail physAvail slotsAvail
      hout_bnd hb432 hb448 hb496_len (by simp) (Nat.sub_le _ _) (Nat.sub_le _ _) ?_)
  · simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
    sep_rw [join_b496_528 (ab 0) (word128OfBytesLE bs520 504) s.uc.epoch b520 hb520]; sep_cancel
  · have hpref := epilogueStateBytes_take536_split 10#64 s.uc.epoch (word64OfBytesLE b480 0)
      bs520 b448 b520 0 (by omega)
    rw [List.drop_zero, List.take_of_length_le (by omega : bs520.length ≤ 520)] at hpref
    refine pack_epilogue_result_none m.Block outPtr 10#64 528 (.ekReceivedCt1Sampled s) _
      (bs520 ++ leBytes64 s.uc.epoch) b432 H520 (word64OfBytesLE bs520 472) hout_bnd
      (epilogueStateBytes_length hb448 hb496_len (by simp))
      (by omega) (by simp [hbs520_len]) hb432
      (by simpa only [epilogueSliceBytes, BitVec.reduceZeroExtend, Nat.zero_add] using hpref)
      fun tail htail => ?_
    dsimp only [StatesOwn]
    refine Entails.trans ?_ (sepExists_intro _ tail)
    refine pure_sepConj_intro_left ⟨by omega, htail⟩ ?_
    have h536 : BitVec.ofNat 64 (8 + 528) = 0x218#64 := by decide
    rw [h536, ptsTo_append (by simp [hbs520_len])]
    have h520_bv : BitVec.ofNat 64 bs520.length = 520#64 := by rw [hbs520_len]
    rw [h520_bv]
    sep_rw [hrec_ek (outPtr + 8#64)
      (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 528) (by omega))]
    sep_cancel

private theorem ekRecv_blk109_ack
    (ab : AllocaId → BitVec 64) (hab : AllocaBaseOk [4064] ab)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled
      spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (msgPay H520 : SepProp)
    (physAvail slotsAvail : Nat) (bs520 tail392 : List (BitVec 8))
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64) (hmsg_bnd : msgPtr.toNat + 48 ≤ 2 ^ 64)
    (hnp : !(States.recv K (.ekReceivedCt1Sampled s) msg).isPanic = true)
    (hphys : statesRecvPhysNeed deps contracts (.ekReceivedCt1Sampled s) ≤ physAvail)
    (hslots : statesRecvSlotsNeed deps contracts (.ekReceivedCt1Sampled s) ≤ slotsAvail)
    (hbs520_len : bs520.length = 520) (htail392 : tail392.length = 392)
    (hrec_ek : ∀ q : BitVec 64, q.toNat + 528 ≤ 2 ^ 64 →
      (ptsTo q .full bs520 ∗ ptsToU64 (q + 520#64) .full s.uc.epoch ∗ H520) ⊢
        ChunkedEkReceivedCt1SampledOwn m.Block q .full s)
    (e1 e2 : BitVec 64) (he1 : e1 = s.uc.epoch) (he2 : e2 = s.uc.epoch)
    (heq : msg.epoch = s.uc.epoch)
    (hisAck : (match msg.payload with | .ct1Ack true => true | .ekCt1Ack _ => true | _ => false) = true) :
    StatesRecvReaches deps contracts ab outPtr selfPtr (.ekReceivedCt1Sampled s)
      (States.recv K (.ekReceivedCt1Sampled s) msg)
      (⌜msgPtr.toNat + 0x30 ≤ 2 ^ 64⌝ ∗ ptsToU64 msgPtr dqMsg msg.epoch ∗ msgPay)
      (LogFilterOff pl dqLog logVal) physAvail slotsAvail 109
      ([.i64 (word64OfBytesLE bs520 496), .i64 e1] ++ ct2Words448 bs520 ++
       [.i64 (word64OfBytesLE bs520 464), .i64 (word64OfBytesLE bs520 472),
        .i64 e2, .i64 outPtr, .i64 msgPtr])
      (ekRecvSpillPre (pl := pl) (m := m) ab outPtr selfPtr msgPtr dqMsg dqLog logVal s msg
        msgPay H520 physAvail slotsAvail bs520 tail392) := by
  dsimp only [ct2Words448, ekRecvSpillPre, List.cons_append, List.nil_append]
  subst he1 he2
  have hab_bnd := hab_4064_bnd hab
  have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
  have hlt_f : ¬ (msg.epoch < s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
  have hrecv_unfold : States.recv K (.ekReceivedCt1Sampled s) msg =
      (do let s' ← StatesResult.ofPanic (s.recv_ct1_ack K msg.epoch)
          .ok { key := none, state := .ct2Sampled s' }) := by
    cases hpay : msg.payload with
    | ct1Ack b =>
      cases b <;>
        simp_all [States.recv,
          CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.epoch]
    | _ =>
      simp_all [States.recv,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.epoch]
  rw [hrecv_unfold] at hnp ⊢
  cases hres : s.recv_ct1_ack K msg.epoch with
  | error err =>
    simp [hres, StatesResult.ofPanic, StatesResult.isPanic,
      CryptoVerification.LibsignalSpqrV1.StatesError.isPanic, Bind.bind, Except.bind] at hnp
  | ok res =>
    simp only [StatesResult.ofPanic]
    ir_open_log_filter deps, contracts, pl, dqLog, logVal, hlog_le
    ir_enter; ir_steps
    refine ⟨fun _ => ?_, fun h => absurd (logFilterOff_ls2 hlog_le) (by rw [h]; decide)⟩
    ir_enter; ir_steps
    simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
    have hlo := ptsTo_join_cells448_lo (ab 0 + 1776#64) bs520 (by omega)
    have hhi := ptsTo_join_cells448_hi (ab 0 + 1776#64) bs520 (by omega)
    have h72 := ptsTo_join_cells72_tail (ab 0 + 1776#64) bs520 (by omega)
    have hjn1 := ptsTo_join_take_drop (ab 0 + 1776#64) bs520 (n := 192) (m := 256) (by omega)
    have hjn2 := ptsTo_join_take_drop (ab 0 + 1776#64) bs520 (n := 448) (m := 72) (by omega)
    rw [List.take_of_length_le (by omega : bs520.length ≤ 448 + 72)] at hjn2
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hlo hhi h72 hjn1 hjn2
    simp only [BitVec.ofInt_ofNat, BitVec.add_assoc, BitVec.reduceAdd]
    ir_sep_rw [hlo, hhi, hjn1, h72, hjn2]
    have hpack_1776 := hrec_ek (ab 0 + 1776#64) (hab_ab_bnd hab 1776 528 (by omega))
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_1776
    ir_sep_apply hpack_1776
    ir_alloca_split (ab 0 + 432#64) [464, 456, 424]
    ir_sep_apply (logFilterOff_repack pl dqLog logVal hlog_le)
    ir_call (abiCallSpec 3 0 (ekRecvCt1SampledRecvCt1AckSpec F K m.Heap m.Block
      (ab 0 + 896#64) (ab 0 + 1776#64) s msg.epoch res (LogFilterOff pl dqLog logVal)
      physAvail slotsAvail (contracts.ekRecvAckPN s.uc.ct1.length)
      contracts.ekRecvAckSlN contracts.ekRecvAckSN))
    rotate_left 1
    · exact ⟨ab 0 + 896#64, ab 0 + 1776#64, s, msg.epoch, res, dqLog, logVal,
        physAvail, slotsAvail, rfl⟩
    · simp only [statesRecvPhysNeed, statesRecvSlotsNeed] at hphys hslots
      exact ⟨rfl, rfl, heq.symm, hres,
        hab_ab_al8 hab 896 (by decide) (by omega), hab_ab_bnd hab 896 456 (by omega),
        hab_ab_al8 hab 1776 (by decide) (by omega), hab_ab_bnd hab 1776 528 (by omega),
        by omega, by omega⟩
    ir_exists physAfter; ir_exists slotsAfter; ir_pure_left ⟨hpa, hsa⟩
    dsimp only [ChunkedCt2SampledOwn, UnchunkedCt2SentOwn]
    ir_pure_left _; ir_pure_left _
    have hopen448 := relocatable_chunkedCt2Sampled_prefix m.Block res (ab 0 + 896#64)
      (hab_ab_bnd hab 896 448 (by omega))
    dsimp only at hopen448
    ir_sep_apply hopen448
    ir_exists bs448; ir_exists H448; ir_pure_left ⟨hbs448_len', h448_rec⟩
    have hrec_ct2 : ∀ q : BitVec 64, q.toNat + 456 ≤ 2 ^ 64 →
        (ptsTo q .full bs448 ∗ ptsToU64 (q + 448#64) .full res.uc.epoch ∗ H448) ⊢
          ChunkedCt2SampledOwn m.Block q .full res := fun q hq => by
      dsimp only [ChunkedCt2SampledOwn, UnchunkedCt2SentOwn]
      refine pure_sepConj_intro_left hq ?_
      refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left
        (add_ofNat_bound (ptr := q) (n1 := 0x190) (n2 := 0x38) (by omega)) Entails.rfl))
      have h448p := h448_rec q (by omega)
      have hq_ep : q + 0x190#64 + 0x30#64 = q + 448#64 := by
        simp only [BitVec.add_assoc, BitVec.reduceAdd]
      rw [hq_ep]; sep_rw [h448p]; sep_perm
    ir_steps_all; ir_undefs
    ir_alloca_reclaim selfPtr 928 [8, 520, 8, 392]
    ir_alloca_reclaim (ab 0 + 896#64) 3168 [448, 8, 424, 528, 368, 16, 1088, 16, 272]
    ir_prep_epilogue464 ab, b432, hb432, b448, hb448, b480, hb480, b496, hb496, b880, hb880
    ir_sep_apply (show (ptsToU64 msgPtr dqMsg msg.epoch ∗ msgPay) ⊢
      (⌜msgPtr.toNat + 0x30 ≤ 2 ^ 64⌝ ∗ ptsToU64 msgPtr dqMsg msg.epoch ∗ msgPay)
      from pure_sepConj_intro_left hmsg_bnd Entails.rfl)
    simp only [Bind.bind, Except.bind]
    refine VDec.IR.IRReaches.conseq ?_
      (epilogue_163_finish_ok deps contracts ab hab
        (word64OfBytesLE bs520 456) (word64OfBytesLE bs448 72) res.uc.epoch
        (word64OfBytesLE bs448 8) (word64OfBytesLE b480 0)
        (.ekReceivedCt1Sampled s) (.ok { key := none, state := .ct2Sampled res })
        H448 (⌜msgPtr.toNat + 0x30 ≤ 2 ^ 64⌝ ∗ ptsToU64 msgPtr dqMsg msg.epoch ∗ msgPay)
        (LogFilterOff pl dqLog logVal) physAvail slotsAvail physAfter slotsAfter
        hout_bnd hb432 hb448 hb496 hb880
        (by simp only [statesRecvPhysNeed]; omega) (by simp only [statesRecvSlotsNeed]; omega) ?_)
    · simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]; sep_cancel
    · simpa only [epilogueSliceBytes, Nat.zero_add] using
        ct2Sampled_pack_result m.Block outPtr _ _ s.uc.epoch
          (word64OfBytesLE bs520 456) (word64OfBytesLE b480 0) res
          bs448 b432 b448 b496 b880 H448 hout_bnd hbs448_len' hb432 hb448 hb496 hb880 hrec_ct2

private theorem ekRecv_blk67_err
    (ab : AllocaId → BitVec 64)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (msgPay : SepProp) (physAvail slotsAvail : Nat)
    (tail392 : List (BitVec 8))
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64) (hself_bnd : selfPtr.toNat + 928 ≤ 2 ^ 64)
    (hmsg_bnd : msgPtr.toNat + 48 ≤ 2 ^ 64) (htail392 : tail392.length = 392)
    (hrecv_err : States.recv K (.ekReceivedCt1Sampled s) msg =
      .error (.err (.epochOutOfRange msg.epoch)))
    (w400 w408 w416 w424 : BitVec 64) (b2672 b3776 : List (BitVec 8))
    (hb2672 : b2672.length = 16) (hb3776 : b3776.length = 16) :
    StatesRecvReaches deps contracts ab outPtr selfPtr (.ekReceivedCt1Sampled s)
      (States.recv K (.ekReceivedCt1Sampled s) msg)
      (⌜msgPtr.toNat + 0x30 ≤ 2 ^ 64⌝ ∗ ptsToU64 msgPtr dqMsg msg.epoch ∗ msgPay)
      (LogFilterOff pl dqLog logVal) physAvail slotsAvail 67
      [.i64 outPtr, .i64 msg.epoch, .i64 (selfPtr + 8#64)]
      (ptsToU64 (ab 0 + 400#64) .full w400 ∗ ptsToU64 (ab 0 + 408#64) .full w408 ∗
       ptsToU64 (ab 0 + 416#64) .full w416 ∗ ptsToU64 (ab 0 + 424#64) .full w424 ∗
       ptsTo (ab 0 + 2672#64) .full b2672 ∗ ptsTo (ab 0 + 3776#64) .full b3776 ∗
       ptsToUninit (ab 0) 400 ∗ ptsToUninit (ab 0 + 432#64) 2240 ∗
       ptsToUninit (ab 0 + 2688#64) 1088 ∗ ptsToUninit (ab 0 + 3792#64) 272 ∗
       ptsToUninit outPtr 960 ∗
       ptsToU64 selfPtr .full 10#64 ∗
       ChunkedEkReceivedCt1SampledOwn m.Block (selfPtr + 8#64) .full s ∗
       ptsTo (selfPtr + 536#64) .full tail392 ∗
       ptsToU64 msgPtr dqMsg msg.epoch ∗ msgPay ∗
       m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗ emp) := by
  ir_enter
  ir_alloca_split outPtr [8, 1, 7, 8, 8, 928]
  ir_steps
  ir_call (abiCallSpec 1 0 (dropGlueSpec m.Heap (selfPtr + 8#64) 528
    (ChunkedEkReceivedCt1SampledOwn m.Block (selfPtr + 8#64) .full s)
    physAvail slotsAvail deps.dropEkRecvCt1SampledSN))
  rotate_left 1
  · exact ⟨selfPtr + 8#64, s, physAvail, slotsAvail, rfl⟩
  · exact ⟨rfl, add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 528) (by omega)⟩
  ir_exists physAfter; ir_pure_left hpa
  ir_steps
  ir_alloca_reclaim selfPtr 928 [8, 528, 392]
  ir_alloca_reclaim (ab 0) 4064 [400, 8, 8, 8, 8, 2240, 16, 1088, 16, 272]
  ir_materialize_uninit (outPtr + 9#64) pad7 hpad7
  ir_materialize_uninit (outPtr + 24#64) pad8 hpad8
  ir_materialize_uninit (outPtr + 32#64) tail928 htail928
  rw [hrecv_err]
  ir_enter; ir_ret_auto
  dsimp only [statesRecvIrPost, statesRecvTailPost]
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ physAfter))
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ slotsAvail))
  refine Entails.trans ?_ (sepConj_mono_left _
    (pure_sepConj_intro_left ⟨Nat.le_trans (Nat.sub_le _ _) hpa, Nat.sub_le _ _⟩ Entails.rfl))
  have herr := statesRecvResultOwn_err_epochOutOfRange (F := F) m.Block outPtr msg.epoch
    pad7 pad8 tail928 hout_bnd hpad7 hpad8 htail928
  sep_rw [herr]
  refine Entails.trans ?_ (sepConj_mono_left _ (sepConj_mono_right _ (sepConj_mono_right _
    (sepConj_mono_left _ (pure_sepConj_intro_left hmsg_bnd Entails.rfl)))))
  sep_cancel

end

private theorem arm_ekReceivedCt1Sampled_core {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled
      spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (msgPay : SepProp)
    (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (hpay_split :
      msg.epoch = s.uc.epoch →
        ((∃ c, msg.payload = .ekCt1Ack c) ∧
          msgPay ⊢ ∃ₛ R : SepProp,
            ⌜ptsToU8 (msgPtr + 8#64) dqMsg 3#8 ∗ R ⊢ msgPay⌝ ∗
            ptsToU8 (msgPtr + 8#64) dqMsg 3#8 ∗ R) ∨
        ((match msg.payload with | .ct1Ack true => true | .ekCt1Ack _ => true | _ => false) = false ∧
          ∃ tag : BitVec 8, tag ≠ 3#8 ∧ tag ≠ 4#8 ∧
            msgPay ⊢ ∃ₛ R : SepProp,
              ⌜ptsToU8 (msgPtr + 8#64) dqMsg tag ∗ R ⊢ msgPay⌝ ∗
              ptsToU8 (msgPtr + 8#64) dqMsg tag ∗ R) ∨
        (∃ b : Bool, msg.payload = .ct1Ack b ∧
          msgPay ⊢ ∃ₛ R : SepProp,
            ⌜ptsToU8 (msgPtr + 8#64) dqMsg 4#8 ∗
              ptsToU8 (msgPtr + 9#64) dqMsg (if b then 1#8 else 0#8) ∗ R ⊢ msgPay⌝ ∗
            ptsToU8 (msgPtr + 8#64) dqMsg 4#8 ∗
              ptsToU8 (msgPtr + 9#64) dqMsg (if b then 1#8 else 0#8) ∗ R)) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      { stackNeed := statesRecvStackNeed deps contracts
        pre := fun rb =>
          ⌜rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧ rb.x2 = msgPtr ∧
            outPtr ≠ 0#64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 0x3c0 ≤ 2 ^ 64 ∧
            selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 0x3a0 ≤ 2 ^ 64 ∧
            msgPtr ≠ 0#64 ∧ msgPtr.toNat % 8 = 0 ∧ msgPtr.toNat + 0x30 ≤ 2 ^ 64 ∧
            !(States.recv K (.ekReceivedCt1Sampled s) msg).isPanic ∧
            statesRecvPhysNeed deps contracts (.ekReceivedCt1Sampled s) ≤ physAvail ∧
            statesRecvSlotsNeed deps contracts (.ekReceivedCt1Sampled s) ≤ slotsAvail⌝ ∗
          ptsToUninit outPtr 0x3c0 ∗
          StatesOwn m.Block selfPtr .full (.ekReceivedCt1Sampled s) ∗
          (⌜msgPtr.toNat + 0x30 ≤ 2 ^ 64⌝ ∗ ptsToU64 msgPtr dqMsg msg.epoch ∗ msgPay) ∗
          m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal
        post := fun _ _ =>
          RecvPostOut m.Heap m.Block outPtr selfPtr
            (States.recv K (.ekReceivedCt1Sampled s) msg)
            (⌜msgPtr.toNat + 0x30 ≤ 2 ^ 64⌝ ∗ ptsToU64 msgPtr dqMsg msg.epoch ∗ msgPay)
            (LogFilterOff pl dqLog logVal) physAvail slotsAvail
            (statesRecvPhysNeed deps contracts (.ekReceivedCt1Sampled s))
            (statesRecvSlotsNeed deps contracts (.ekReceivedCt1Sampled s)) } := by
  refine statesRecv_lift_spec deps contracts hctx hpl _ rfl (fun _ => rfl) (fun _ _ => rfl) ?_
  intro ab x0 x1 x2 v2 v3 hab
  dsimp only
  ir_pure_left ⟨hx0, hx1, hx2, hout_nn, hout_al, hout_bnd, hself_nn, hself_al, hself_bnd,
    hmsg_nn, hmsg_al, hmsg_bnd, hnp, hphys, hslots⟩
  subst x0 x1 x2
  dsimp only [StatesOwn, ChunkedEkReceivedCt1SampledOwn, UnchunkedCt1SentEkReceivedOwn]
  ir_exists tail392; ir_pure_left ⟨_, htail392⟩
  ir_pure_left _; ir_pure_left _; ir_pure_left _
  have hopen520 := relocatable_chunkedEkRecvCt1Sampled_prefix m.Block s (selfPtr + 8#64)
    (add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 520) (by omega))
  dsimp only at hopen520
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hopen520
  refine VDec.IR.IRReaches.conseq (by
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl) ?_
  ir_sep_apply hopen520
  ir_exists bs520; ir_exists H520; ir_pure_left ⟨hbs520_len, h520_rec⟩
  have hrec_ek : ∀ q : BitVec 64, q.toNat + 528 ≤ 2 ^ 64 →
      (ptsTo q .full bs520 ∗ ptsToU64 (q + 520#64) .full s.uc.epoch ∗ H520) ⊢
        ChunkedEkReceivedCt1SampledOwn m.Block q .full s := fun q hq => by
    dsimp only [ChunkedEkReceivedCt1SampledOwn, UnchunkedCt1SentEkReceivedOwn]
    refine pure_sepConj_intro_left hq ?_
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left
      (add_ofNat_bound (ptr := q) (n1 := 0x190) (n2 := 0x80) (by omega)) Entails.rfl))
    have h520p := h520_rec q (by omega)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h520p ⊢
    sep_rw [h520p]; sep_perm
  ir_statesRecv_dispatch deps, contracts, pl, 8, 567#64
  ir_sep_apply (ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes)
  -- `blk 65`: step directly against flat `bs520`
  ir_enter; ir_steps_all
  rw [rustOrd64_eval msg.epoch s.uc.epoch]
  by_cases heq : msg.epoch = s.uc.epoch
  · have hcmp_eq :
        (if msg.epoch.toNat < s.uc.epoch.toNat then 255#32
         else if msg.epoch = s.uc.epoch then 0#32 else 1#32) = 0#32 := by rw [heq]; simp
    rw [hcmp_eq]
    refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    rcases hpay_split heq with ⟨⟨c, hpay_c⟩, hopen⟩ | ⟨hnot_ack, tag, htag3, htag4, hopen⟩ |
      ⟨b, hpay_b, hopen⟩
    · ir_sep_apply hopen; ir_exists R; ir_pure_left hclose
      ir_enter; ir_steps
      refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      exact VDec.IR.IRReaches.conseq
        (by dsimp only [ekRecvSpillPre]
            simp only [BitVec.add_assoc, BitVec.ofInt_ofNat, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
            sep_rw [hclose]; sep_cancel)
        (ekRecv_blk109_ack deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal s msg
          msgPay H520 physAvail slotsAvail bs520 tail392 hout_bnd hmsg_bnd hnp hphys hslots
          hbs520_len htail392 hrec_ek _ _ (by simp [heq]) rfl heq (by simp [hpay_c]))
    · ir_sep_apply hopen; ir_exists R; ir_pure_left hclose
      ir_enter; ir_steps
      have hne3 := subPState_u8_eq_false tag 3#8 htag3
      simp only [BitVec.reduceZeroExtend] at hne3
      refine ⟨fun h => absurd hne3 (by rw [h]; decide), fun _ => ?_⟩
      ir_enter; ir_steps
      have htr_tag : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.zeroExtend 32 tag)) =
          BitVec.zeroExtend 32 tag := by
        apply BitVec.eq_of_toNat_eq; have := tag.isLt; simp [BitVec.truncate, BitVec.zeroExtend]
      have hne4 := subPState_u8_ne_true tag 4#8 htag4
      simp only [BitVec.reduceZeroExtend] at hne4
      refine ⟨fun _ => ?_, fun h => absurd hne4 (by rw [htr_tag] at h; rw [h]; decide)⟩
      dsimp only [VDec.IR.envGetList, VDec.IR.envGet]
      refine VDec.IR.IRReaches.conseq
        (by dsimp only [ekRecvSpillPre]
            simp only [BitVec.add_assoc, BitVec.ofInt_ofNat, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
            sep_rw [hclose]; sep_cancel)
        (ekRecv_blk112_ignore deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal s msg
          msgPay H520 physAvail slotsAvail bs520 tail392 hout_bnd hmsg_bnd hbs520_len htail392
          hrec_ek ?_)
      have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
      have hlt_f : ¬ (msg.epoch < s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
      cases hpay : msg.payload with
      | ct1Ack b =>
        cases b <;>
          simp_all [States.recv,
            CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.epoch]
      | _ =>
        simp_all [States.recv,
          CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.epoch]
    · ir_sep_apply hopen; ir_exists R; ir_pure_left hclose
      ir_enter; ir_steps
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      ir_enter; ir_steps
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      ir_enter; ir_steps
      cases b with
      | false =>
        refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
        refine VDec.IR.IRReaches.conseq
          (by dsimp only [ekRecvSpillPre]
              simp only [BitVec.add_assoc, BitVec.ofInt_ofNat, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
              sep_rw [hclose]; sep_cancel)
          (ekRecv_blk112_ignore deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal s msg
            msgPay H520 physAvail slotsAvail bs520 tail392 hout_bnd hmsg_bnd hbs520_len htail392
            hrec_ek ?_)
        have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
        have hlt_f : ¬ (msg.epoch < s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
        simp [States.recv,
          CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.epoch,
          hgt_f, hlt_f, hpay_b]
      | true =>
        refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        exact VDec.IR.IRReaches.conseq
          (by dsimp only [ekRecvSpillPre]
              simp only [BitVec.add_assoc, BitVec.ofInt_ofNat, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
              sep_rw [hclose]; sep_cancel)
          (ekRecv_blk109_ack deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal s msg
            msgPay H520 physAvail slotsAvail bs520 tail392 hout_bnd hmsg_bnd hnp hphys hslots
            hbs520_len htail392 hrec_ek _ _ (by simp [heq]) rfl heq (by simp [hpay_b]))
  · by_cases hlt : msg.epoch < s.uc.epoch
    · have hlt_n : msg.epoch.toNat < s.uc.epoch.toNat := by simpa [BitVec.lt_def] using hlt
      simp only [hlt_n, ↓reduceIte]
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      ir_enter; ir_steps
      refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      dsimp only [VDec.IR.envGetList, VDec.IR.envGet]
      refine VDec.IR.IRReaches.conseq
        (by dsimp only [ekRecvSpillPre]
            simp only [BitVec.add_assoc, BitVec.ofInt_ofNat, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
            sep_cancel)
        (ekRecv_blk112_ignore deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal s msg
          msgPay H520 physAvail slotsAvail bs520 tail392 hout_bnd hmsg_bnd hbs520_len htail392
          hrec_ek ?_)
      have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by simp only [GT.gt, BitVec.lt_def] at hlt ⊢; omega
      simp [States.recv,
        CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.epoch, hgt_f, hlt]
    · have hgt : msg.epoch > s.uc.epoch := by
        simp only [GT.gt, BitVec.lt_def] at hlt ⊢
        have hne : msg.epoch.toNat ≠ s.uc.epoch.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
        omega
      have hlt_n : ¬ (msg.epoch.toNat < s.uc.epoch.toNat) := by simpa [BitVec.lt_def] using hlt
      simp only [hlt_n, heq, ↓reduceIte]
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      ir_enter; ir_steps
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      have hpack_self := hrec_ek (selfPtr + 8#64)
        (add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 528) (by omega))
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_self
      ir_sep_apply hpack_self
      have hrecv_err : States.recv K (.ekReceivedCt1Sampled s) msg =
          .error (.err (.epochOutOfRange msg.epoch)) := by
        simp [States.recv,
          CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled.epoch, hgt]
      ir_sep_apply (ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes)
      exact VDec.IR.IRReaches.conseq
        (by simp only [BitVec.add_assoc, BitVec.ofInt_ofNat, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
            sep_cancel)
        (ekRecv_blk67_err deps contracts ab outPtr selfPtr msgPtr dqMsg dqLog logVal s msg msgPay
          physAvail slotsAvail tail392 hout_bnd hself_bnd hmsg_bnd htail392 hrecv_err
          _ _ _ _ _ _ (by simp) (by simp))

/-- Arm 8 (`EkReceivedCt1Sampled`): `States::recv` on `MessageOwn` when `msg.payload ≠ .ct1Ack b`. -/
theorem arm_ekReceivedCt1Sampled_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled
      spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (_hwf : StatesWf (.ekReceivedCt1Sampled s))
    (hno_ack : ∀ b, msg.payload ≠ .ct1Ack b) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg
        (.ekReceivedCt1Sampled s) msg (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail
        (statesRecvPhysNeed deps contracts (.ekReceivedCt1Sampled s))
        (statesRecvSlotsNeed deps contracts (.ekReceivedCt1Sampled s))
        (statesRecvStackNeed deps contracts)) := by
  have hcore := arm_ekReceivedCt1Sampled_core deps contracts outPtr selfPtr msgPtr dqMsg dqLog logVal
    s msg (MessagePayloadOwn msgPtr dqMsg msg.payload) physAvail slotsAvail hctx hpl ?_
  · refine AbiCallOk.conseq (Nat.le_refl _) ?_ ?_ hcore
    · intro rb; dsimp only [statesRecvSpec]; rw [messageOwn_eq_split]; exact Entails.rfl
    · intro _ _; dsimp only [statesRecvSpec, RecvPostOut]; rw [messageOwn_eq_split]; exact Entails.rfl
  · intro _
    have hchunk : ∀ (t : BitVec 8) (c : CryptoVerification.LibsignalSpqrV1.Chunk),
        (∃ₛ p0 p1 : List (BitVec 8), ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗
          ptsToU8 (msgPtr + 8#64) dqMsg t ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗
          LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
          ptsTo (msgPtr + 0x2c#64) dqMsg p1) ⊢
        ∃ₛ R : SepProp,
          ⌜ptsToU8 (msgPtr + 8#64) dqMsg t ∗ R ⊢
            (∃ₛ p0 p1 : List (BitVec 8), ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗
              ptsToU8 (msgPtr + 8#64) dqMsg t ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗
              LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
              ptsTo (msgPtr + 0x2c#64) dqMsg p1)⌝ ∗
          ptsToU8 (msgPtr + 8#64) dqMsg t ∗ R := fun t c => by
      refine sepExists_elim fun p0 => sepExists_elim fun p1 => ?_
      refine Entails.trans ?_ (sepExists_intro _
        (⌜p0.length = 1 ∧ p1.length = 4⌝ ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗
          LibsignalBinary.Proofs.Spqr.Defs.ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
          ptsTo (msgPtr + 0x2c#64) dqMsg p1))
      refine pure_sepConj_intro_left ?_ (by sep_perm)
      refine Entails.trans ?_ (sepExists_intro _ p0)
      refine Entails.trans ?_ (sepExists_intro _ p1)
      sep_perm
    cases hp : msg.payload with
    | ekCt1Ack c => left; exact ⟨⟨c, rfl⟩, hchunk 3#8 c⟩
    | ct1Ack b => exact False.elim (hno_ack b hp)
    | none =>
      right; left; refine ⟨rfl, 0#8, by decide, by decide, ?_⟩
      dsimp only [MessagePayloadOwn]
      refine sepExists_elim fun pad => ?_
      refine Entails.trans ?_
        (sepExists_intro _ (⌜pad.length = 39⌝ ∗ ptsTo (msgPtr + 9#64) dqMsg pad))
      refine pure_sepConj_intro_left ?_ (by sep_perm)
      exact Entails.trans (by sep_perm) (sepExists_intro _ pad)
    | hdr c => right; left; exact ⟨rfl, 1#8, by decide, by decide, hchunk 1#8 c⟩
    | ek c => right; left; exact ⟨rfl, 2#8, by decide, by decide, hchunk 2#8 c⟩
    | ct1 c => right; left; exact ⟨rfl, 5#8, by decide, by decide, hchunk 5#8 c⟩
    | ct2 c => right; left; exact ⟨rfl, 6#8, by decide, by decide, hchunk 6#8 c⟩

/-- Arm 8 (`EkReceivedCt1Sampled`) on `SplitCt1AckMsgOwn` (`.ct1Ack b` with single-byte flag). -/
theorem arm_ekReceivedCt1Sampled_ct1Ack_reaches {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.EkReceivedCt1Sampled
      spqrPolyApi (spqrAuthApi F))
    (ep : Epoch) (b : Bool) (tail38 : List (BitVec 8))
    (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (_hwf : StatesWf (.ekReceivedCt1Sampled s)) :
    ∀ (rb : MachineRegs) (cap : Nat),
      rb.sp.toNat % 16 = 0 →
      statesRecvStackNeed deps contracts ≤ cap →
      Reaches onExit (pl.atomAddr statesRecvAtom.id)
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          (⌜rb.x0 = outPtr ∧ rb.x1 = selfPtr ∧ rb.x2 = msgPtr ∧
            outPtr ≠ 0#64 ∧ outPtr.toNat % 8 = 0 ∧ outPtr.toNat + 960 ≤ 2 ^ 64 ∧
            selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 928 ≤ 2 ^ 64 ∧
            msgPtr ≠ 0#64 ∧ msgPtr.toNat % 8 = 0 ∧ msgPtr.toNat + 48 ≤ 2 ^ 64 ∧
            !(States.recv K (.ekReceivedCt1Sampled s) { epoch := ep, payload := .ct1Ack b }).isPanic ∧
            statesRecvPhysNeed deps contracts (.ekReceivedCt1Sampled s) ≤ physAvail ∧
            statesRecvSlotsNeed deps contracts (.ekReceivedCt1Sampled s) ≤ slotsAvail⌝ ∗
          ptsToUninit outPtr 960 ∗ StatesOwn m.Block selfPtr .full (.ekReceivedCt1Sampled s) ∗
          SplitCt1AckMsgOwn msgPtr dqMsg ep b tail38 ∗
          m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal))
        (fun pc' =>
          ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb rb'⌝ ∗
          ctx ∗ regsOwn rb' ∗ StackBelow rb.sp cap ∗
          RecvPostOut m.Heap m.Block outPtr selfPtr
            (States.recv K (.ekReceivedCt1Sampled s) { epoch := ep, payload := .ct1Ack b })
            (SplitCt1AckMsgOwn msgPtr dqMsg ep b tail38)
            (LogFilterOff pl dqLog logVal) physAvail slotsAvail
            (statesRecvPhysNeed deps contracts (.ekReceivedCt1Sampled s))
            (statesRecvSlotsNeed deps contracts (.ekReceivedCt1Sampled s))) := by
  have hcore := arm_ekReceivedCt1Sampled_core deps contracts outPtr selfPtr msgPtr dqMsg dqLog logVal
    s { epoch := ep, payload := .ct1Ack b }
    (⌜tail38.length = 38⌝ ∗ ptsToU8 (msgPtr + 8#64) dqMsg 4#8 ∗
      ptsToU8 (msgPtr + 9#64) dqMsg (if b then 1#8 else 0#8) ∗
      ptsTo (msgPtr + 0x0a#64) dqMsg tail38)
    physAvail slotsAvail hctx hpl ?_
  · intro rb cap hsp hneed
    have hfr := Reaches.frame (R := ctx) (hcore rb cap hsp hneed)
    refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hfr)
    · refine Entails.trans (sepConj_mono_left _ (Entails.of_eq (pers_dup ctx))) ?_
      dsimp only [SplitCt1AckMsgOwn]; sep_perm
    · intro _
      dsimp only [SplitCt1AckMsgOwn]
      rw [sepConj_assoc]
      refine sepConj_mono_right _ ?_
      rw [AtomSep.sepExists_sepConj_left]
      exact sepExists_mono fun _ => by sep_perm
  · intro _
    right; right
    refine ⟨b, rfl, ?_⟩
    refine Entails.trans ?_
      (sepExists_intro _ (⌜tail38.length = 38⌝ ∗ ptsTo (msgPtr + 0x0a#64) dqMsg tail38))
    exact pure_sepConj_intro_left (by sep_perm) (by sep_perm)

end LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmsSimple2
