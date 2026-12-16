/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers -- proof-setup: allow-public-import
import GeneratedLean.VDec.SpqrStatesRecvDecomp
import LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase
import LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3
import ProofLib.VDec.IR.Tactics
import ProofLib.VDec.IR.Ergonomics

/-!
# SPQR v1.6.0 `States::recv` VDec SendCt Arms (`StatesRecvVDecArmsSendCt`)

VDec proofs of:
- Arm 5 (`NoHeaderReceived`, tag `7`, `blk 44`),
- Arm 9 (`Ct1Acknowledged`, tag `11`, `blk 9`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmsSendCt

open Arm64 (leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU8 ptsToU64 ptsToUninit
  bupd_intro ptsTo_append
  sepConj_mono_left sepConj_mono_right sepConj_assoc
  sepExists_elim sepExists_intro pure_sepConj_intro_left pure_sepConj_elim_left
)
open AtomSep.ObjLink (LinkPlacement)
open VDec.IR (AllocaId AllocaBaseOk Val IRReaches)
open VDec.Lift (abiCallSpec)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Error MlKem States Message spqrPolyApi spqrAuthApi
)
open GeneratedLean.VDec.SpqrStatesRecvDecomp (spqrStatesRecvMachCFG spqrStatesRecvIR)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord MessageOwn ChunkOwn PolyDecoderOwn SortedSetSliceOwn
  AuthenticatorOwn SpqrByteVecOwn SpqrErrorOwn extMaxLogLevelFilterSym
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  StatesOwn UnchunkedNoHeaderReceivedOwn UnchunkedHeaderReceivedOwn
  UnchunkedCt1SentOwn ChunkedCt2SampledOwn dropGlueSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx StatesWf LogFilterOff statesRecvJtAtom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (
  SpqrChunkedRecvContracts NoHdrRecvHdrResOwn noHdrRecvHdrChunkSpec
  Ct1AckRecvEkResOwn ct1AckRecvEkChunkSpec
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  statesRecvAtom StatesRecvResultOwn statesRecvSpec
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  statesRecvStackNeed statesRecvPhysNeed statesRecvSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase (
  statesRecvCalleeEnv epilogueStateBytes_length hab_ab_bnd hab_ab_al8
  MessagePayloadOwn messageOwn_eq_split messageOwn_of_split messageOwn_close_chunk
  statesRecvResultOwn_err_epochOutOfRange
  spqrByteVecOwn_unpack ptsTo_bytes8_eq_u64 ptsTo_discarded_elim
  relocatable_chunkedCt2SampledOwn
)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3 (
  rustOrd64_eval subPState_u8_ne_true join_b496_528
  statesRecv_lift_spec statesRecvTailPost statesRecvIrPost StatesRecvReaches
  epilogue_163_finish_ok pack_epilogue_result_none blk104_err_ok
  logFilterOff_ls2 logFilterOff_cc3 logFilterOff_repack
  addPState_eq_false_of_lt63 addPState_ne_true_of_lt63 open_spqrErrorOwn
  open_noHeaderReceivedOwn open_headerReceivedOwn open_ct1AcknowledgedOwn
  messageOwn_open_tag_ne
  epilogueSliceBytes epilogueStateBytes_take464_off epilogueStateBytes_take488_off
  epilogueStateBytes_take536_off
)

/-! ## 1. Shared Epilogue Result Packers -/

private theorem pack_nhr_result {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (outPtr p1 p34 p35 w400 w480 : BitVec 64)
    (s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived
      spqrPolyApi (spqrAuthApi F))
    (bs bs456' b432 b448 b496 b880 : List (BitVec 8)) (H : SepProp) (off0 : Nat)
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hbs_len : off0 + 456 ≤ bs.length) (hbs456' : bs456'.length = 456)
    (hb432 : b432.length = 16) (hb448 : b448.length = 32)
    (hb496 : b496.length = 376) (hb880 : b880.length = 16)
    (hslice : List.take 456 (List.drop off0 bs) = bs456')
    (hrec : ∀ dst : BitVec 64, dst.toNat + 456 ≤ 2 ^ 64 →
      (ptsTo dst .full bs456' ∗ H ⊢
        UnchunkedNoHeaderReceivedOwn block dst .full s'.uc ∗
        PolyDecoderOwn block (dst + 0x38#64) .full s'.receiving_hdr)) :
    (ptsTo outPtr .full
      (epilogueSliceBytes p1 (BitVec.zeroExtend 64 7#32) p34 p35 w400
        (word64OfBytesLE bs (off0 + 448)) w480 bs b448 b496 b880 off0) ∗
      ptsTo (outPtr + 0x3a0#64) .full
        (leBytes64 18446744073709551615#64 ++ (leBytes64 p35 ++ b432)) ∗ H) ⊢
      StatesRecvResultOwn (F := F) block outPtr .full
        (.ok { key := none, state := .noHeaderReceived s' }) := by
  have hpref := epilogueStateBytes_take464_off 7#64 p1 p34 p35 w400 w480 bs b448 b496 b880 off0
    hbs_len
  rw [hslice] at hpref
  refine pack_epilogue_result_none block outPtr 7#64 456 (.noHeaderReceived s') _ bs456'
    b432 H p35 hout_bnd (epilogueStateBytes_length hb448 hb496 hb880)
    (by omega) hbs456' hb432 (by simpa only [BitVec.reduceZeroExtend] using hpref)
    fun tail htail => ?_
  dsimp only [StatesOwn]
  refine Entails.trans ?_ (sepExists_intro _ tail)
  refine pure_sepConj_intro_left ⟨by omega, htail⟩ ?_
  have h464 : BitVec.ofNat 64 (8 + 456) = 0x1d0#64 := by decide
  rw [h464]
  have hr := hrec (outPtr + 8#64) (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 456) (by omega))
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hr
  sep_rw [hr]; sep_cancel

private theorem pack_ct1Ack_result {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (outPtr w480 : BitVec 64)
    (s' : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged
      spqrPolyApi (spqrAuthApi F))
    (bs bs528' b432 b448 rem352 : List (BitVec 8)) (H : SepProp)
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hbs_len : 528 ≤ bs.length) (hbs528' : bs528'.length = 528)
    (hb432 : b432.length = 16) (hb448 : b448.length = 32) (hrem352 : rem352.length = 352)
    (hslice : List.take 528 bs = bs528')
    (hrec : ∀ dst : BitVec 64, dst.toNat + 528 ≤ 2 ^ 64 →
      (ptsTo dst .full bs528' ∗ H ⊢
        UnchunkedCt1SentOwn block dst .full s'.uc ∗
        PolyDecoderOwn block (dst + 0x80#64) .full s'.receiving_ek)) :
    (ptsTo outPtr .full
      (epilogueSliceBytes (word64OfBytesLE bs 496) (BitVec.zeroExtend 64 11#32)
        (word64OfBytesLE bs 464) (word64OfBytesLE bs 472)
        (word64OfBytesLE bs 456) (word64OfBytesLE bs 448) w480 bs b448
        (leBytes128 (word128OfBytesLE bs 504) ++ (leBytes64 (word64OfBytesLE bs 520) ++ rem352))
        (leBytes128 (word128OfBytesLE bs 480)) 0) ∗
      ptsTo (outPtr + 0x3a0#64) .full
        (leBytes64 18446744073709551615#64 ++
          (leBytes64 (word64OfBytesLE bs 472) ++ b432)) ∗ H) ⊢
      StatesRecvResultOwn (F := F) block outPtr .full
        (.ok { key := none, state := .ct1Acknowledged s' }) := by
  have hb496 : (leBytes128 (word128OfBytesLE bs 504) ++
      (leBytes64 (word64OfBytesLE bs 520) ++ rem352)).length = 376 := by simp [hrem352]
  have hpref := epilogueStateBytes_take536_off 11#64 w480 bs b448 rem352 0 (by omega)
  simp only [Nat.zero_add, List.drop_zero, hslice] at hpref
  refine pack_epilogue_result_none block outPtr 11#64 528 (.ct1Acknowledged s') _ bs528'
    b432 H (word64OfBytesLE bs 472) hout_bnd (epilogueStateBytes_length hb448 hb496 (by simp))
    (by omega) hbs528' hb432 (by simpa only [BitVec.reduceZeroExtend, Nat.zero_add] using hpref)
    fun tail htail => ?_
  dsimp only [StatesOwn]
  refine Entails.trans ?_ (sepExists_intro _ tail)
  refine pure_sepConj_intro_left ⟨by omega, htail⟩ ?_
  have h536 : BitVec.ofNat 64 (8 + 528) = 0x218#64 := by decide
  rw [h536]
  have hr := hrec (outPtr + 8#64) (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 528) (by omega))
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hr
  sep_rw [hr]; sep_cancel

private theorem join_niche_456_tail (base : BitVec 64) (bs456 tail : List (BitVec 8))
    (hbs : bs456.length = 456) (hbnd : 8 + (456 + tail.length) ≤ 2 ^ 64) :
    (ptsToU64 base .full vecNoneNicheWord ∗ ptsTo (base + 8#64) .full bs456 ∗
      ptsTo (base + 0x1d0#64) .full tail) ⊢
    ptsTo base .full (leBytes64 vecNoneNicheWord ++ (bs456 ++ tail)) := by
  rw [ptsTo_append (by simp [hbs]; omega), ptsTo_append (by simp [hbs]; omega)]
  have h8 : BitVec.ofNat 64 (leBytes64 vecNoneNicheWord).length = 8#64 := by decide
  have h456 : BitVec.ofNat 64 bs456.length = 456#64 := by rw [hbs]
  rw [h8, h456]; simp only [BitVec.add_assoc, BitVec.reduceAdd]
  change _ ⊢ ptsToU64 base .full vecNoneNicheWord ∗ _; sep_perm

private theorem word64_niche_prefix (rest : List (BitVec 8)) :
    word64OfBytesLE (leBytes64 vecNoneNicheWord ++ rest) 0 = vecNoneNicheWord := by
  rw [← VDec.IR.word64OfBytesLE_readSlice _ 0]
  have htk : AtomSep.Pure.readSlice (leBytes64 vecNoneNicheWord ++ rest) 0 8 =
      leBytes64 vecNoneNicheWord := by
    dsimp only [AtomSep.Pure.readSlice]; exact List.take_left' (by simp)
  rw [htk]; exact AtomSep.Pure.word64OfBytesLE_leBytes64 _

private theorem take456_drop8_niche (bs456 tail : List (BitVec 8)) (hbs : bs456.length = 456) :
    List.take 456 (List.drop 8 (leBytes64 vecNoneNicheWord ++ (bs456 ++ tail))) = bs456 := by
  rw [List.drop_append, List.drop_eq_nil_of_le (by simp), List.nil_append,
      show 8 - (leBytes64 vecNoneNicheWord).length = 0 by simp, List.drop_zero]
  exact List.take_left' (by omega)

/-! ## 2. Arm 5 (`NoHeaderReceived`, tag `7`, `blk 44`) -/

section
variable {F : ShaCompress} {K : MlKem}
  {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} {m : MallocngIface onExit pl}

private theorem sendCt_blk104_err_ok
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ab : AllocaId → BitVec 64)
    (outPtr selfPtr msgPtr w0 w1 w2 : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (st : States spqrPolyApi (spqrAuthApi F)) (msg : Message spqrPolyApi) (err : Error)
    (physAvail slotsAvail physAfter slotsAfter : Nat) (Rerr : SepProp)
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hpa' : physAvail - statesRecvPhysNeed deps contracts st ≤ physAfter)
    (hsa' : slotsAvail - statesRecvSlotsNeed deps contracts st ≤ slotsAfter)
    (hpackErr : ∀ dst : BitVec 64, dst.toNat + 24 ≤ 2 ^ 64 →
      (ptsToU64 dst .full w0 ∗ ptsToU64 (dst + 8#64) .full w1 ∗
        ptsToU64 (dst + 16#64) .full w2 ∗ Rerr ⊢ SpqrErrorOwn dst .full err)) :
    StatesRecvReaches deps contracts ab outPtr selfPtr st (.error (.err err))
      (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal) physAvail slotsAvail 104
      [.i64 outPtr, .i64 w2, .i64 w0]
      (ptsToUninit outPtr 960 ∗ ptsToUninit (ab 0) 424 ∗ ptsToU64 (ab 0 + 424#64) .full w1 ∗
       ptsToUninit (ab 0 + 432#64) 3632 ∗ Rerr ∗ ptsToUninit selfPtr 928 ∗
       MessageOwn msgPtr dqMsg msg ∗ m.Heap physAfter slotsAfter ∗
       LogFilterOff pl dqLog logVal) := by
  refine VDec.IR.IRReaches.conseq (by sep_cancel)
    (blk104_err_ok deps contracts ab _ _
      (ptsToUninit selfPtr 928 ∗ MessageOwn msgPtr dqMsg msg ∗
        m.Heap physAfter slotsAfter ∗ LogFilterOff pl dqLog logVal)
      outPtr w0 w1 w2 err hout_bnd Rerr
      (by simpa only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] using
          (hpackErr (outPtr + 8#64)
            (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 24) (by omega)))) ?_)
  refine Entails.trans ?_ (bupd_intro _)
  dsimp only [statesRecvIrPost, statesRecvTailPost]
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ physAfter))
  refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ slotsAfter))
  refine Entails.trans ?_ (sepConj_mono_left _ (pure_sepConj_intro_left ⟨hpa', hsa'⟩ Entails.rfl))
  sep_cancel

private theorem noHdr_blk105_unchanged
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ab : AllocaId → BitVec 64) (hab : AllocaBaseOk [4064] ab)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived
      spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (bs456 tail464 : List (BitVec 8)) (H456 : SepProp)
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64) (hbs456_len : bs456.length = 456)
    (htail464 : tail464.length = 464) (hepoch_self : word64OfBytesLE bs456 48 = s.uc.epoch)
    (h456_rec : ∀ dst : BitVec 64, dst.toNat + 456 ≤ 2 ^ 64 →
      (ptsTo dst .full bs456 ∗ H456 ⊢
        UnchunkedNoHeaderReceivedOwn m.Block dst .full s.uc ∗
        PolyDecoderOwn m.Block (dst + 0x38#64) .full s.receiving_hdr))
    (w2 w3 : BitVec 64)
    (hr : States.recv K (.noHeaderReceived s) msg =
      .ok { key := none, state := .noHeaderReceived s }) :
    StatesRecvReaches deps contracts ab outPtr selfPtr (.noHeaderReceived s)
      (States.recv K (.noHeaderReceived s) msg) (MessageOwn msgPtr dqMsg msg)
      (LogFilterOff pl dqLog logVal) physAvail slotsAvail 105
      [.i64 outPtr, .i64 s.uc.epoch, .i64 w2, .i64 w3]
      (ptsToUninit outPtr 960 ∗ ptsToU64 selfPtr .full 7#64 ∗ ptsTo (selfPtr + 8#64) .full bs456 ∗
       ptsTo (selfPtr + 0x1d0#64) .full tail464 ∗ H456 ∗ MessageOwn msgPtr dqMsg msg ∗
       m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗
       ptsToUninit (ab 0) 2672 ∗ ptsTo (ab 0 + 2672#64) .full bs456 ∗
       ptsToUninit (ab 0 + 3128#64) 936) := by
  rw [hr]
  ir_enter
  ir_alloca_split (ab 0) [400, 8, 8, 8, 8, 464, 1776]
  ir_steps_all; ir_undef _u64
  ir_alloca_reclaim selfPtr 928 [8, 456, 464]
  ir_alloca_reclaim (ab 0 + 896#64) 3168 [1776, 456, 936]
  ir_materialize_uninit (ab 0 + 400#64) b400 hb400
  ir_sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 400#64) b400 hb400]
  ir_prep_epilogue464 ab, b432, hb432, b448, hb448, b480, hb480, b496, hb496, b880, hb880
  refine VDec.IR.IRReaches.conseq ?_
    (epilogue_163_finish_ok deps contracts ab hab
      (word64OfBytesLE b400 0) (word64OfBytesLE bs456 72)
      (word64OfBytesLE bs456 448) (word64OfBytesLE bs456 8) (word64OfBytesLE b480 0)
      (.noHeaderReceived s) (.ok { key := none, state := .noHeaderReceived s })
      H456 (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal)
      physAvail slotsAvail physAvail slotsAvail hout_bnd hb432 hb448 hb496 hb880
      (Nat.sub_le _ _) (Nat.sub_le _ _) ?_)
  · simp only [BitVec.ofNat_eq_ofNat]; sep_cancel
  · simpa only [epilogueSliceBytes, Nat.zero_add, hepoch_self] using
      pack_nhr_result m.Block outPtr _u64 w2 w3 (word64OfBytesLE b400 0)
        (word64OfBytesLE b480 0) s bs456 bs456 b432 b448 b496 b880 H456 0 hout_bnd
        (by omega) hbs456_len hb432 hb448 hb496 hb880 (by simp [hbs456_len]) h456_rec

private theorem noHdr_blk103_hdr
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ab : AllocaId → BitVec 64) (hab : AllocaBaseOk [4064] ab)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived
      spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (c : CryptoVerification.LibsignalSpqrV1.Chunk)
    (physAvail slotsAvail : Nat)
    (bs456 tail464 p0 p1 : List (BitVec 8)) (H456 : SepProp) (w4 : BitVec 64)
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64) (hself_bnd : selfPtr.toNat + 928 ≤ 2 ^ 64)
    (hmsg_bnd : msgPtr.toNat + 48 ≤ 2 ^ 64) (hwf : StatesWf (.noHeaderReceived s))
    (hphys : statesRecvPhysNeed deps contracts (.noHeaderReceived s) ≤ physAvail)
    (hslots : statesRecvSlotsNeed deps contracts (.noHeaderReceived s) ≤ slotsAvail)
    (heq : msg.epoch = s.uc.epoch) (hpay : msg.payload = .hdr c)
    (hnp : !(States.recv K (.noHeaderReceived s) msg).isPanic = true)
    (hbs456_len : bs456.length = 456) (htail464 : tail464.length = 464)
    (hp0 : p0.length = 1) (hp1 : p1.length = 4)
    (h456_rec : ∀ dst : BitVec 64, dst.toNat + 456 ≤ 2 ^ 64 →
      (ptsTo dst .full bs456 ∗ H456 ⊢
        UnchunkedNoHeaderReceivedOwn m.Block dst .full s.uc ∗
        PolyDecoderOwn m.Block (dst + 0x38#64) .full s.receiving_hdr)) :
    StatesRecvReaches deps contracts ab outPtr selfPtr (.noHeaderReceived s)
      (States.recv K (.noHeaderReceived s) msg) (MessageOwn msgPtr dqMsg msg)
      (LogFilterOff pl dqLog logVal) physAvail slotsAvail 103
      [.i64 selfPtr, .i64 msgPtr, .i64 msg.epoch, .i64 outPtr, .i64 w4]
      (ptsToUninit outPtr 960 ∗ ptsToU64 selfPtr .full 7#64 ∗ ptsTo (selfPtr + 8#64) .full bs456 ∗
       ptsTo (selfPtr + 0x1d0#64) .full tail464 ∗ H456 ∗
       ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg 1#8 ∗
       ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
       ptsTo (msgPtr + 0x2c#64) dqMsg p1 ∗
       m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗
       ptsToUninit (ab 0) 2672 ∗ ptsTo (ab 0 + 2672#64) .full bs456 ∗
       ptsToUninit (ab 0 + 3128#64) 936) := by
  have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
  have hlt_f : ¬ (msg.epoch < s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
  have hrecv_unfold : States.recv K (.noHeaderReceived s) msg =
      match s.recv_hdr_chunk msg.epoch c with
      | .error e => .error e
      | .ok (.stillReceiving s') => .ok { key := none, state := .noHeaderReceived s' }
      | .ok (.done hr) => .ok { key := none, state := .headerReceived hr } := by
    unfold States.recv
    dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.epoch]
    simp only [hgt_f, hlt_f, hpay, ↓reduceIte, Bind.bind, Except.bind]
    cases s.recv_hdr_chunk msg.epoch c with
    | error _ => rfl
    | ok r => cases r with | stillReceiving _ => rfl | done _ => rfl
  have hnp_inner : !(s.recv_hdr_chunk msg.epoch c).isPanic = true := by
    rw [hrecv_unfold] at hnp
    cases h0 : s.recv_hdr_chunk msg.epoch c with
    | error _ => rw [h0] at hnp; exact hnp
    | ok _ => rfl
  ir_enter
  ir_alloca_reclaim (ab 0) 4064 [2672, 456, 936]
  ir_alloca_split (ab 0) [400, 8, 8, 8, 8, 464, 456, 424, 480, 1808]
  ir_memcpy_uninit bs456, (by simp [hbs456_len]), (hab_ab_bnd hab 896 456 (by omega)),
    (add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 456) (by omega))
  ir_steps
  ir_sep_apply (h456_rec (ab 0 + 896#64) (hab_ab_bnd hab 896 456 (by omega)))
  ir_call (abiCallSpec 4 0 (noHdrRecvHdrChunkSpec F m.Heap m.Block
    (ab 0 + 1776#64) (ab 0 + 896#64) (msgPtr + 10#64) dqMsg s msg.epoch c
    physAvail slotsAvail (contracts.noHdrPN s) (contracts.noHdrSlN s) contracts.noHdrSN))
  rotate_left 1
  · exact ⟨ab 0 + 1776#64, ab 0 + 896#64, msgPtr + 10#64, dqMsg, s, msg.epoch, c,
      physAvail, slotsAvail, rfl⟩
  · simp only [statesRecvPhysNeed, statesRecvSlotsNeed, StatesWf] at hphys hslots hwf
    exact ⟨rfl, rfl, rfl, rfl, hnp_inner, hwf,
      hab_ab_al8 hab 1776 (by decide) (by omega), hab_ab_bnd hab 1776 0x1e0 (by omega),
      hab_ab_al8 hab 896 (by decide) (by omega), hab_ab_bnd hab 896 0x1c8 (by omega),
      add_ofNat_bound (ptr := msgPtr) (n1 := 10) (n2 := 34) (by omega), hphys, hslots⟩
  ir_exists physAfter; ir_exists slotsAfter; ir_pure_left ⟨hpa, hsa⟩
  have hpa' : physAvail - statesRecvPhysNeed deps contracts (.noHeaderReceived s) ≤ physAfter := by
    simp only [statesRecvPhysNeed]; omega
  have hsa' : slotsAvail - statesRecvSlotsNeed deps contracts (.noHeaderReceived s) ≤ slotsAfter := by
    simp only [statesRecvSlotsNeed]; omega
  ir_sep_apply (messageOwn_close_chunk msgPtr dqMsg msg 1#8 c p0 p1 hmsg_bnd hp0 hp1
    (.inl ⟨hpay, rfl⟩))
  rw [hrecv_unfold]
  cases hres : s.recv_hdr_chunk msg.epoch c with
  | error e =>
    cases e with
    | panic p =>
      rw [hres] at hnp_inner
      simp [CryptoVerification.LibsignalSpqrV1.StatesResult.isPanic,
        CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at hnp_inner
    | err err =>
      dsimp only [NoHdrRecvHdrResOwn]
      ir_exists tail448; ir_pure_left ⟨_, htail448⟩
      ir_sep_apply (open_spqrErrorOwn (ab 0 + 1776#64 + 8#64) err)
      simp only [BitVec.add_assoc]
      ir_exists w0; ir_exists w1; ir_exists w2; ir_exists Rerr; ir_pure_left hpackErr
      ir_steps
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      ir_alloca_reclaim selfPtr 928 [8, 456, 464]
      ir_alloca_reclaim (ab 0) 424 [400, 8, 8, 8]
      ir_alloca_reclaim (ab 0 + 432#64) 3632 [464, 456, 424, 8, 8, 8, 8, 448, 1808]
      exact VDec.IR.IRReaches.conseq (by sep_cancel)
        (sendCt_blk104_err_ok deps contracts ab outPtr selfPtr msgPtr w0 w1 w2 dqMsg dqLog logVal
          (.noHeaderReceived s) msg err physAvail slotsAvail physAfter slotsAfter Rerr
          hout_bnd hpa' hsa' hpackErr)
  | ok res =>
    cases res with
    | stillReceiving s' =>
      dsimp only [NoHdrRecvHdrResOwn]
      ir_exists tail16; ir_pure_left ⟨_, htail16, _⟩
      ir_sep_apply (show (UnchunkedNoHeaderReceivedOwn m.Block (ab 0 + 1776#64 + 8#64) .full s'.uc ∗
          PolyDecoderOwn m.Block (ab 0 + 1776#64 + 0x40#64) .full s'.receiving_hdr) ⊢
          UnchunkedNoHeaderReceivedOwn m.Block (ab 0 + 1784#64) .full s'.uc ∗
          PolyDecoderOwn m.Block (ab 0 + 1784#64 + 0x38#64) .full s'.receiving_hdr by
        simp only [BitVec.add_assoc]; exact Entails.rfl)
      ir_sep_apply (open_noHeaderReceivedOwn m.Block s' (ab 0 + 1784#64))
      ir_exists bs456'; ir_exists H456'; ir_pure_left ⟨hbs456'_len, _hcap', _hep', h456'_rec⟩
      let bs480 := leBytes64 vecNoneNicheWord ++ (bs456' ++ tail16)
      have hbs480_len : bs480.length = 480 := by simp [bs480, hbs456'_len, htail16]
      have hjoin480 := join_niche_456_tail (ab 0 + 1776#64) bs456' tail16 hbs456'_len (by omega)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hjoin480
      ir_sep_apply hjoin480
      ir_steps_all
      rw [show word64OfBytesLE bs480 0 = vecNoneNicheWord from word64_niche_prefix _]
      refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      ir_enter; ir_steps_all
      refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      ir_enter; ir_steps_all; ir_undef _u64
      ir_alloca_reclaim selfPtr 928 [8, 456, 464]
      ir_alloca_reclaim (ab 0 + 896#64) 3168 [456, 424, 480, 1808]
      ir_prep_epilogue464 ab, b432, hb432, b448, hb448, b480, hb480, b496, hb496, b880, hb880
      refine VDec.IR.IRReaches.conseq ?_
        (epilogue_163_finish_ok deps contracts ab hab
          (word64OfBytesLE bs480 456) (word64OfBytesLE bs480 80)
          (word64OfBytesLE bs480 456) (word64OfBytesLE bs480 16) (word64OfBytesLE b480 0)
          (.noHeaderReceived s) (.ok { key := none, state := .noHeaderReceived s' })
          H456' (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal)
          physAvail slotsAvail physAfter slotsAfter hout_bnd hb432 hb448 hb496 hb880
          hpa' hsa' ?_)
      · simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]; sep_cancel
      · have hpack : ∀ p34, _ := fun p34 =>
          pack_nhr_result m.Block outPtr _u64 p34 vecNoneNicheWord (word64OfBytesLE bs480 456)
            (word64OfBytesLE b480 0) s' bs480 bs456' b432 b448 b496 b880 H456' 8 hout_bnd
            (by omega) hbs456'_len hb432 hb448 hb496 hb880
            (take456_drop8_niche bs456' tail16 hbs456'_len) h456'_rec
        simp only [epilogueSliceBytes, Nat.reduceAdd] at hpack
        exact hpack _
    | done hr =>
      dsimp only [NoHdrRecvHdrResOwn]
      ir_pure_left ⟨_, _⟩
      ir_sep_apply (open_headerReceivedOwn m.Block hr (ab 0 + 1776#64))
      ir_exists bs480; ir_exists H480; ir_pure_left ⟨hbs480_len, hcap_hr, _hep_hr, h480_rec⟩
      ir_steps_all
      have hne_m2 := addPState_ne_true_of_lt63 (word64OfBytesLE bs480 0) hcap_hr 2#64
        (by decide) (by decide)
      refine ⟨fun _ => ?_, fun h => absurd h (by rw [hne_m2]; decide)⟩
      ir_enter; ir_steps_all
      have hne_m1 := addPState_eq_false_of_lt63 (word64OfBytesLE bs480 0) hcap_hr 1#64
        (by decide) (by decide)
      refine ⟨fun h => absurd h (by rw [hne_m1]; decide), fun _ => ?_⟩
      ir_open_log_filter deps, contracts, pl, dqLog, logVal, hlog_le
      ir_enter; ir_steps_all; ir_steps
      refine ⟨fun _ => ?_, fun h => absurd (logFilterOff_cc3 hlog_le) (by rw [h]; decide)⟩
      ir_enter; ir_steps_all; ir_enter; ir_steps_all; ir_undef _u64; ir_enter; ir_steps_all
      ir_alloca_reclaim selfPtr 928 [8, 456, 464]
      ir_alloca_reclaim (ab 0 + 896#64) 3168 [456, 424, 480, 1808]
      ir_prep_epilogue464 ab, b432, hb432, b448, hb448, b480, hb480, b496, hb496, b880, hb880
      ir_sep_apply (logFilterOff_repack pl dqLog logVal hlog_le)
      refine VDec.IR.IRReaches.conseq ?_
        (epilogue_163_finish_ok deps contracts ab hab
          (word64OfBytesLE bs480 456) (word64OfBytesLE bs480 72)
          (word64OfBytesLE bs480 448) (word64OfBytesLE bs480 8) (word64OfBytesLE b480 0)
          (.noHeaderReceived s) (.ok { key := none, state := .headerReceived hr })
          H480 (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal)
          physAvail slotsAvail physAfter slotsAfter hout_bnd hb432 hb448 hb496 hb880
          hpa' hsa' ?_)
      · simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]; sep_cancel
      · have hpref := epilogueStateBytes_take488_off 8#64 _u64 (word64OfBytesLE b480 0)
          bs480 b448 b496 b880 0 (by omega)
        simp only [Nat.zero_add, List.drop_zero,
          List.take_of_length_le (by omega : bs480.length ≤ 480)] at hpref
        refine pack_epilogue_result_none m.Block outPtr 8#64 480 (.headerReceived hr) _ bs480
          b432 H480 (word64OfBytesLE bs480 472) hout_bnd
          (epilogueStateBytes_length hb448 hb496 hb880) (by omega) hbs480_len hb432
          (by simpa only [epilogueSliceBytes, BitVec.reduceZeroExtend, Nat.zero_add] using hpref)
          fun tail htail => ?_
        dsimp only [StatesOwn]
        refine Entails.trans ?_ (sepExists_intro _ tail)
        refine pure_sepConj_intro_left ⟨by omega, htail⟩ ?_
        have h488 : BitVec.ofNat 64 (8 + 480) = 0x1e8#64 := by decide
        rw [h488]
        have hrec := h480_rec (outPtr + 8#64)
          (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 480) (by omega))
        simp only [BitVec.add_assoc] at hrec
        sep_rw [hrec]; sep_cancel

private theorem noHdr_blk46_err
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ab : AllocaId → BitVec 64) (hab : AllocaBaseOk [4064] ab)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived
      spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (bs456 : List (BitVec 8)) (H456 : SepProp)
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (h456_rec : ∀ dst : BitVec 64, dst.toNat + 456 ≤ 2 ^ 64 →
      (ptsTo dst .full bs456 ∗ H456 ⊢
        UnchunkedNoHeaderReceivedOwn m.Block dst .full s.uc ∗
        PolyDecoderOwn m.Block (dst + 0x38#64) .full s.receiving_hdr))
    (hr : States.recv K (.noHeaderReceived s) msg = .error (.err (.epochOutOfRange msg.epoch))) :
    StatesRecvReaches deps contracts ab outPtr selfPtr (.noHeaderReceived s)
      (States.recv K (.noHeaderReceived s) msg) (MessageOwn msgPtr dqMsg msg)
      (LogFilterOff pl dqLog logVal) physAvail slotsAvail 46
      [.i64 outPtr, .i64 msg.epoch]
      (ptsToUninit outPtr 960 ∗ ptsToUninit selfPtr 928 ∗ H456 ∗ MessageOwn msgPtr dqMsg msg ∗
       m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗
       ptsToUninit (ab 0) 2672 ∗ ptsTo (ab 0 + 2672#64) .full bs456 ∗
       ptsToUninit (ab 0 + 3128#64) 936) := by
  rw [hr]
  ir_sep_apply (h456_rec (ab 0 + 2672#64) (hab_ab_bnd hab 2672 456 (by omega)))
  dsimp only [UnchunkedNoHeaderReceivedOwn, AuthenticatorOwn, PolyDecoderOwn]
  ir_pure_left _; ir_pure_left _; ir_exists decPad; ir_pure_left ⟨_, hdec_pts16, _, hdec_pad7⟩
  ir_sep_apply (spqrByteVecOwn_unpack m.Block (ab 0 + 2672#64) s.uc.auth.rootKey)
  ir_exists rkCap; ir_exists rkPtr; ir_pure_left ⟨_, hrk_le, hrk_cap, hrk_nn, _⟩
  simp only [BitVec.add_assoc]
  ir_enter
  ir_alloca_split outPtr [8, 1, 7, 8, 8, 928]
  ir_materialize_uninit (outPtr + 9#64) pad7 hpad7
  ir_materialize_uninit (outPtr + 24#64) pad8 hpad8
  ir_materialize_uninit (outPtr + 32#64) tail928 htail928
  ir_steps
  have herr_pack := statesRecvResultOwn_err_epochOutOfRange (F := F) m.Block outPtr msg.epoch
    pad7 pad8 tail928 hout_bnd hpad7 hpad8 htail928
  have h4 : BitVec.truncate 8 4#32 = 4#8 := by decide
  rw [h4]
  let resErr : CryptoVerification.LibsignalSpqrV1.StatesResult
      (CryptoVerification.LibsignalSpqrV1.V1Recv spqrPolyApi (spqrAuthApi F)) :=
    .error (.err (.epochOutOfRange msg.epoch))
  let coreFrame : SepProp :=
    ptsToU64 outPtr .full 18446744073709551615#64 ∗ ptsToU8 (outPtr + 8#64) .full 4#8 ∗
    ptsTo (outPtr + 9#64) .full pad7 ∗ ptsToU64 (outPtr + 16#64) .full msg.epoch ∗
    ptsTo (outPtr + 24#64) .full pad8 ∗ ptsTo (outPtr + 32#64) .full tail928 ∗
    ptsToUninit selfPtr 928 ∗ MessageOwn msgPtr dqMsg msg ∗
    SortedSetSliceOwn m.Block (ab 0 + 2728#64) .full s.receiving_hdr.pts ∗
    ptsToU64 (ab 0 + 3112#64) .full (BitVec.ofNat 64 s.receiving_hdr.ptsNeeded) ∗
    ptsToU8 (ab 0 + 3120#64) .full (if s.receiving_hdr.isComplete then 1#8 else 0#8) ∗
    ptsTo (ab 0 + 3121#64) .full decPad ∗ ptsToUninit (ab 0 + 3128#64) 936 ∗
    LogFilterOff pl dqLog logVal
  have hblk50 : StatesRecvReaches deps contracts ab outPtr selfPtr (.noHeaderReceived s) resErr
      (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal) physAvail slotsAvail 50 []
      (coreFrame ∗ ptsToUninit (ab 0) 2728 ∗ m.Heap physAvail slotsAvail) := by
    dsimp only [coreFrame]
    ir_sep_apply herr_pack
    ir_alloca_reclaim (ab 0 + 3112#64) 952 [8, 1, 7, 936]
    ir_enter
    ir_drop_sorted16 m, deps, (ab 0 + 2728#64), s.receiving_hdr.pts, physAvail, slotsAvail,
      hdec_pts16, (hab_ab_bnd hab 2728 0x180 (by omega)), physAfter, hpa
    ir_steps
    ir_alloca_reclaim (ab 0) 4064 [2728, 384, 952]
    ir_enter; dsimp only [statesRecvIrPost, statesRecvTailPost, resErr]
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ physAfter))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ slotsAvail))
    refine Entails.trans ?_ (sepConj_mono_left _
      (pure_sepConj_intro_left ⟨Nat.le_trans (Nat.sub_le _ _) hpa, Nat.sub_le _ _⟩ Entails.rfl))
    sep_cancel
  have hblk48 : StatesRecvReaches deps contracts ab outPtr selfPtr (.noHeaderReceived s) resErr
      (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal) physAvail slotsAvail 48 []
      (coreFrame ∗ ptsToUninit (ab 0) 2696 ∗
        SpqrByteVecOwn m.Block (ab 0 + 2696#64) .full s.uc.auth.macKey ∗
        ptsToU64 (ab 0 + 2720#64) .full s.uc.epoch ∗ m.Heap physAvail slotsAvail) := by
    ir_opt_free_vec_blk m, deps, physAvail, slotsAvail, (ab 0 + 2696#64), s.uc.auth.macKey,
      hblk50, (ab 0), 2728, [2696, 8, 8, 8, 8]
  dsimp only [coreFrame] at hblk48
  ir_opt_free_vec m, deps, physAvail, slotsAvail, rkCap, rkPtr, hrk_cap, hrk_le,
    hblk48, (ab 0), 2696, [2672, 8, 8, 8]

end

/-- Arm 5 (`NoHeaderReceived`): `States::recv` via VDec (`blk 44`). -/
theorem arm_noHeaderReceived_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived
      spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (hwf : StatesWf (.noHeaderReceived s)) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.noHeaderReceived s) msg
        (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail
        (statesRecvPhysNeed deps contracts (.noHeaderReceived s))
        (statesRecvSlotsNeed deps contracts (.noHeaderReceived s))
        (statesRecvStackNeed deps contracts)) := by
  refine statesRecv_lift_spec deps contracts hctx hpl _ rfl (fun _ => rfl) (fun _ _ => rfl) ?_
  intro ab x0 x1 x2 v2 v3 hab
  dsimp only [statesRecvSpec]
  ir_pure_left ⟨hx0, hx1, hx2, hout_nn, hout_al, hout_bnd, hself_nn, hself_al, hself_bnd,
    hmsg_nn, hmsg_al, hmsg_bnd, hnp, hphys, hslots⟩
  subst x0 x1 x2
  dsimp only [StatesOwn]
  ir_exists tail464; ir_pure_left ⟨_, htail464⟩
  ir_sep_apply (show (UnchunkedNoHeaderReceivedOwn m.Block (selfPtr + 8#64) .full s.uc ∗
      PolyDecoderOwn m.Block (selfPtr + 0x40#64) .full s.receiving_hdr) ⊢
      UnchunkedNoHeaderReceivedOwn m.Block (selfPtr + 8#64) .full s.uc ∗
      PolyDecoderOwn m.Block (selfPtr + 8#64 + 0x38#64) .full s.receiving_hdr by
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl)
  ir_sep_apply (open_noHeaderReceivedOwn m.Block s (selfPtr + 8#64))
  ir_exists bs456; ir_exists H456; ir_pure_left ⟨hbs456_len, _hcap_self, hepoch_self, h456_rec⟩
  ir_statesRecv_dispatch deps, contracts, pl, 5, 346#64
  ir_sep_apply (ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes)
  ir_sep_rw [messageOwn_eq_split msgPtr dqMsg msg]; ir_pure_left _
  ir_enter
  ir_alloca_split (ab 0) [2672, 456, 936]
  ir_call (abiCallSpec 3 1 (memcpyUninitSpec .full bs456)) with rvMc44
  rotate_left 1
  · exact ⟨.full, bs456, rfl⟩
  · exact ⟨by simp [hbs456_len], hab_ab_bnd hab 2672 456 (by omega),
      add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 456) (by omega)⟩
  ir_pure_left _; ir_steps_all
  rw [hepoch_self]
  have hord := rustOrd64_eval msg.epoch s.uc.epoch
  simp only [AtomSep.logicalPState, hord]
  by_cases heq : msg.epoch = s.uc.epoch
  · have hcmp_eq :
        (if msg.epoch.toNat < s.uc.epoch.toNat then 255#32
         else if msg.epoch = s.uc.epoch then 0#32 else 1#32) = 0#32 := by rw [heq]; simp
    rw [hcmp_eq]
    refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    by_cases hhdr : ∃ c, msg.payload = .hdr c
    · rcases hhdr with ⟨c, hpay⟩
      rw [hpay]; dsimp only [MessagePayloadOwn]
      ir_exists p0; ir_exists p1; ir_pure_left ⟨hp0, hp1⟩
      ir_enter; ir_steps
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      exact VDec.IR.IRReaches.conseq (by sep_perm)
        (noHdr_blk103_hdr deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal s msg c
          physAvail slotsAvail bs456 tail464 p0 p1 H456 _ hout_bnd hself_bnd hmsg_bnd hwf hphys
          hslots heq hpay hnp hbs456_len htail464 hp0 hp1 h456_rec)
    · have hne_hdr : ∀ c, msg.payload ≠ .hdr c := fun c h => hhdr ⟨c, h⟩
      ir_sep_apply (messageOwn_of_split msgPtr dqMsg msg hmsg_bnd)
      ir_sep_apply (messageOwn_open_tag_ne msgPtr dqMsg msg (· ≠ 1#8)
        (by cases h : msg.payload <;> simp_all))
      ir_exists mtag; ir_exists Rmsg; ir_pure_left ⟨hmtag_ne, hmtag_close⟩
      ir_enter; ir_steps
      have hne := subPState_u8_ne_true mtag 1#8 hmtag_ne
      simp only [BitVec.reduceZeroExtend] at hne
      refine ⟨fun _ => ?_, fun h => absurd h (by rw [hne]; decide)⟩
      ir_sep_apply hmtag_close
      have hr : States.recv K (.noHeaderReceived s) msg =
          .ok { key := none, state := .noHeaderReceived s } := by
        have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
        have hlt_f : ¬ (msg.epoch < s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
        cases h : msg.payload <;>
          simp_all [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.epoch]
      exact VDec.IR.IRReaches.conseq (by sep_perm)
        (noHdr_blk105_unchanged deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
          s msg physAvail slotsAvail bs456 tail464 H456 hout_bnd hbs456_len htail464 hepoch_self
          h456_rec _ _ hr)
  · by_cases hlt : msg.epoch.toNat < s.uc.epoch.toNat
    · have hcmp_lt :
          (if msg.epoch.toNat < s.uc.epoch.toNat then 255#32
           else if msg.epoch = s.uc.epoch then 0#32 else 1#32) = 255#32 := by simp [hlt]
      rw [hcmp_lt]
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      ir_sep_apply (messageOwn_of_split msgPtr dqMsg msg hmsg_bnd)
      ir_enter
      refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      have hr : States.recv K (.noHeaderReceived s) msg =
          .ok { key := none, state := .noHeaderReceived s } := by
        have hlt_bv : msg.epoch < s.uc.epoch := by simp [BitVec.lt_def, hlt]
        have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by simp [BitVec.lt_def]; omega
        simp [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.epoch,
          hgt_f, hlt_bv]
      exact VDec.IR.IRReaches.conseq (by sep_perm)
        (noHdr_blk105_unchanged deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
          s msg physAvail slotsAvail bs456 tail464 H456 hout_bnd hbs456_len htail464 hepoch_self
          h456_rec _ _ hr)
    · have hcmp_gt :
          (if msg.epoch.toNat < s.uc.epoch.toNat then 255#32
           else if msg.epoch = s.uc.epoch then 0#32 else 1#32) = 1#32 := by simp [hlt, heq]
      rw [hcmp_gt]
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      ir_sep_apply (messageOwn_of_split msgPtr dqMsg msg hmsg_bnd)
      ir_enter
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      have hgt_bv : msg.epoch > s.uc.epoch := by
        have hne_nat : msg.epoch.toNat ≠ s.uc.epoch.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
        simp [BitVec.lt_def]; omega
      have hr : States.recv K (.noHeaderReceived s) msg =
          .error (.err (.epochOutOfRange msg.epoch)) := by
        simp [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.NoHeaderReceived.epoch,
          hgt_bv]
      ir_alloca_reclaim selfPtr 928 [8, 456, 464]
      exact VDec.IR.IRReaches.conseq (by sep_perm)
        (noHdr_blk46_err deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
          s msg physAvail slotsAvail bs456 H456 hout_bnd h456_rec hr)

/-! ## 3. Arm 9 (`Ct1Acknowledged`, tag `11`, `blk 9`) -/

section
variable {F : ShaCompress} {K : MlKem}
  {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} {m : MallocngIface onExit pl}

private theorem ct1Ack_blk82_unchanged
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ab : AllocaId → BitVec 64) (hab : AllocaBaseOk [4064] ab)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged
      spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (bs528 tail392 : List (BitVec 8)) (H528 : SepProp)
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64) (hbs528_len : bs528.length = 528)
    (htail392 : tail392.length = 392) (hepoch_self : word64OfBytesLE bs528 120 = s.uc.epoch)
    (h528_rec : ∀ dst : BitVec 64, dst.toNat + 528 ≤ 2 ^ 64 →
      (ptsTo dst .full bs528 ∗ H528 ⊢
        UnchunkedCt1SentOwn m.Block dst .full s.uc ∗
        PolyDecoderOwn m.Block (dst + 0x80#64) .full s.receiving_ek))
    (hr : States.recv K (.ct1Acknowledged s) msg =
      .ok { key := none, state := .ct1Acknowledged s }) :
    StatesRecvReaches deps contracts ab outPtr selfPtr (.ct1Acknowledged s)
      (States.recv K (.ct1Acknowledged s) msg) (MessageOwn msgPtr dqMsg msg)
      (LogFilterOff pl dqLog logVal) physAvail slotsAvail 82
      [.i64 outPtr, .i64 s.uc.epoch, .i64 selfPtr]
      (ptsToUninit outPtr 960 ∗ ptsToU64 selfPtr .full 11#64 ∗ ptsTo (selfPtr + 8#64) .full bs528 ∗
       ptsTo (selfPtr + 0x218#64) .full tail392 ∗ H528 ∗ MessageOwn msgPtr dqMsg msg ∗
       m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗
       ptsToUninit (ab 0) 896 ∗ ptsTo (ab 0 + 896#64) .full bs528 ∗
       ptsToUninit (ab 0 + 1424#64) 2640) := by
  rw [hr]
  ir_enter
  ir_alloca_split (ab 0) [400, 16, 16, 16, 32, 8, 8, 16, 8, 352, 8, 16]
  ir_steps_all
  ir_alloca_reclaim selfPtr 928 [8, 528, 392]
  ir_alloca_reclaim (ab 0 + 896#64) 3168 [528, 2640]
  ir_materialize_uninit (ab 0 + 432#64) b432 hb432
  ir_materialize_uninit (ab 0 + 448#64) b448 hb448
  ir_materialize_uninit (ab 0 + 480#64) b480 hb480
  ir_materialize_uninit (ab 0 + 520#64) rem352 hrem352
  ir_sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 480#64) b480 hb480]
  ir_sep_apply (join_b496_528 (ab 0) (word128OfBytesLE bs528 504)
    (word64OfBytesLE bs528 520) rem352 hrem352)
  refine VDec.IR.IRReaches.conseq ?_
    (epilogue_163_finish_ok deps contracts ab hab
      (word64OfBytesLE bs528 456) (word64OfBytesLE bs528 72)
      (word64OfBytesLE bs528 448) (word64OfBytesLE bs528 8) (word64OfBytesLE b480 0)
      (b496 := leBytes128 (word128OfBytesLE bs528 504) ++
        (leBytes64 (word64OfBytesLE bs528 520) ++ rem352))
      (b880 := leBytes128 (word128OfBytesLE bs528 480))
      (.ct1Acknowledged s) (.ok { key := none, state := .ct1Acknowledged s })
      H528 (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal)
      physAvail slotsAvail physAvail slotsAvail hout_bnd hb432 hb448 (by simp [hrem352]) (by simp)
      (Nat.sub_le _ _) (Nat.sub_le _ _) ?_)
  · simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]; sep_cancel
  · simpa only [epilogueSliceBytes, Nat.zero_add, hepoch_self] using
      pack_ct1Ack_result m.Block outPtr (word64OfBytesLE b480 0) s bs528 bs528
        b432 b448 rem352 H528 hout_bnd (by omega) hbs528_len hb432 hb448 hrem352
        (by simp [hbs528_len]) h528_rec

private theorem ct1Ack_blk79_ek
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ab : AllocaId → BitVec 64) (hab : AllocaBaseOk [4064] ab)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged
      spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (c : CryptoVerification.LibsignalSpqrV1.Chunk)
    (mtag : BitVec 8) (physAvail slotsAvail : Nat)
    (bs528 tail392 p0 p1 : List (BitVec 8)) (H528 : SepProp)
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64) (hself_bnd : selfPtr.toNat + 928 ≤ 2 ^ 64)
    (hmsg_bnd : msgPtr.toNat + 48 ≤ 2 ^ 64) (hself_al : selfPtr.toNat % 8 = 0)
    (hwf : StatesWf (.ct1Acknowledged s))
    (hphys : statesRecvPhysNeed deps contracts (.ct1Acknowledged s) ≤ physAvail)
    (hslots : statesRecvSlotsNeed deps contracts (.ct1Acknowledged s) ≤ slotsAvail)
    (hnp : !(States.recv K (.ct1Acknowledged s) msg).isPanic = true)
    (hbs528_len : bs528.length = 528) (htail392 : tail392.length = 392)
    (h528_rec : ∀ dst : BitVec 64, dst.toNat + 528 ≤ 2 ^ 64 →
      (ptsTo dst .full bs528 ∗ H528 ⊢
        UnchunkedCt1SentOwn m.Block dst .full s.uc ∗
        PolyDecoderOwn m.Block (dst + 0x80#64) .full s.receiving_ek))
    (hmsg_close :
      (ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg mtag ∗
       ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
       ptsTo (msgPtr + 0x2c#64) dqMsg p1) ⊢ MessageOwn msgPtr dqMsg msg)
    (hrecv_unfold : States.recv K (.ct1Acknowledged s) msg =
      match s.recv_ek_chunk K msg.epoch c with
      | .error e => .error e
      | .ok (.stillReceiving s') => .ok { key := none, state := .ct1Acknowledged s' }
      | .ok (.done ct2s) => .ok { key := none, state := .ct2Sampled ct2s }) :
    StatesRecvReaches deps contracts ab outPtr selfPtr (.ct1Acknowledged s)
      (States.recv K (.ct1Acknowledged s) msg) (MessageOwn msgPtr dqMsg msg)
      (LogFilterOff pl dqLog logVal) physAvail slotsAvail 79
      [.i64 selfPtr, .i64 msgPtr, .i64 msg.epoch, .i64 outPtr]
      (ptsToUninit outPtr 960 ∗ ptsToU64 selfPtr .full 11#64 ∗ ptsTo (selfPtr + 8#64) .full bs528 ∗
       ptsTo (selfPtr + 0x218#64) .full tail392 ∗ H528 ∗
       ptsToU64 msgPtr dqMsg msg.epoch ∗ ptsToU8 (msgPtr + 8#64) dqMsg mtag ∗
       ptsTo (msgPtr + 9#64) dqMsg p0 ∗ ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗
       ptsTo (msgPtr + 0x2c#64) dqMsg p1 ∗
       m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗
       ptsToUninit (ab 0) 896 ∗ ptsTo (ab 0 + 896#64) .full bs528 ∗
       ptsToUninit (ab 0 + 1424#64) 2640) := by
  have hnp_inner : !(s.recv_ek_chunk K msg.epoch c).isPanic = true := by
    rw [hrecv_unfold] at hnp
    cases h0 : s.recv_ek_chunk K msg.epoch c with
    | error _ => rw [h0] at hnp; exact hnp
    | ok _ => rfl
  ir_enter
  ir_alloca_split (ab 0 + 1424#64) [352, 536, 1752]
  ir_sep_apply (h528_rec (selfPtr + 8#64)
    (add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 528) (by omega)))
  ir_call (abiCallSpec 4 0 (ct1AckRecvEkChunkSpec F K m.Heap m.Block
    (ab 0 + 1776#64) (selfPtr + 8#64) (msgPtr + 10#64) dqMsg s msg.epoch c
    (LogFilterOff pl dqLog logVal) physAvail slotsAvail
    (contracts.ct1AckPN s) (contracts.ct1AckSlN s) contracts.ct1AckSN))
  rotate_left 1
  · exact ⟨ab 0 + 1776#64, selfPtr + 8#64, msgPtr + 10#64, dqMsg, s, msg.epoch, c,
      dqLog, logVal, physAvail, slotsAvail, rfl⟩
  · simp only [statesRecvPhysNeed, statesRecvSlotsNeed, StatesWf] at hphys hslots hwf
    exact ⟨rfl, rfl, rfl, rfl, hnp_inner, hwf,
      hab_ab_al8 hab 1776 (by decide) (by omega), hab_ab_bnd hab 1776 0x218 (by omega),
      by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega,
      add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 0x210) (by omega),
      add_ofNat_bound (ptr := msgPtr) (n1 := 10) (n2 := 34) (by omega), hphys, hslots⟩
  ir_exists physAfter; ir_exists slotsAfter; ir_pure_left ⟨hpa, hsa⟩
  have hpa' : physAvail - statesRecvPhysNeed deps contracts (.ct1Acknowledged s) ≤ physAfter := by
    simp only [statesRecvPhysNeed]; omega
  have hsa' : slotsAvail - statesRecvSlotsNeed deps contracts (.ct1Acknowledged s) ≤ slotsAfter := by
    simp only [statesRecvSlotsNeed]; omega
  ir_alloca_reclaim selfPtr 928 [8, 528, 392]
  ir_sep_apply hmsg_close
  rw [hrecv_unfold]
  cases hres : s.recv_ek_chunk K msg.epoch c with
  | error e =>
    cases e with
    | panic p =>
      rw [hres] at hnp_inner
      simp [CryptoVerification.LibsignalSpqrV1.StatesResult.isPanic,
        CryptoVerification.LibsignalSpqrV1.StatesError.isPanic] at hnp_inner
    | err err =>
      dsimp only [Ct1AckRecvEkResOwn]
      ir_exists tail504; ir_pure_left ⟨_, htail504⟩
      ir_sep_apply (open_spqrErrorOwn (ab 0 + 1776#64 + 8#64) err)
      simp only [BitVec.add_assoc]
      ir_exists w0; ir_exists w1; ir_exists w2; ir_exists Rerr; ir_pure_left hpackErr
      ir_alloca_split (ab 0) [424, 8, 464]
      ir_steps
      refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      ir_alloca_reclaim (ab 0 + 432#64) 3632 [464, 528, 352, 8, 8, 8, 8, 504, 1752]
      exact VDec.IR.IRReaches.conseq (by sep_cancel)
        (sendCt_blk104_err_ok deps contracts ab outPtr selfPtr msgPtr w0 w1 w2 dqMsg dqLog logVal
          (.ct1Acknowledged s) msg err physAvail slotsAvail physAfter slotsAfter Rerr
          hout_bnd hpa' hsa' hpackErr)
  | ok res =>
    cases res with
    | stillReceiving s' =>
      dsimp only [Ct1AckRecvEkResOwn]
      ir_exists tail8; ir_pure_left ⟨_, htail8, _⟩
      ir_sep_apply (open_ct1AcknowledgedOwn m.Block s' (ab 0 + 1776#64))
      ir_exists bs528'; ir_exists H528'; ir_pure_left ⟨hbs528'_len, hcap', _hep', h528'_rec⟩
      let bs536 := bs528' ++ tail8
      have hbs536_len : bs536.length = 536 := by simp [bs536, hbs528'_len, htail8]
      have hjoin536 :
          (ptsTo (ab 0 + 1776#64) .full bs528' ∗ ptsTo (ab 0 + 1776#64 + 0x210#64) .full tail8) ⊢
          ptsTo (ab 0 + 1776#64) .full bs536 := by
        dsimp only [bs536]; rw [ptsTo_append (by simp [hbs528'_len, htail8])]
        have h528 : BitVec.ofNat 64 bs528'.length = 0x210#64 := by rw [hbs528'_len]
        rw [h528]; exact Entails.rfl
      ir_sep_apply hjoin536
      ir_alloca_split (ab 0) [424, 8, 464]
      ir_steps_all
      have hcap536 : (word64OfBytesLE bs536 0).toNat < 2 ^ 63 := by
        have hw0 : word64OfBytesLE bs536 0 = word64OfBytesLE bs528' 0 := by
          rw [← VDec.IR.word64OfBytesLE_readSlice bs536 0,
              ← VDec.IR.word64OfBytesLE_readSlice bs528' 0]
          have htk : AtomSep.Pure.readSlice bs536 0 8 = AtomSep.Pure.readSlice bs528' 0 8 := by
            simp [bs536, AtomSep.Pure.readSlice,
              List.take_append_of_le_length (by omega : 8 ≤ bs528'.length)]
          rw [htk]
        rw [hw0]; exact hcap'
      have hne_m2 := addPState_eq_false_of_lt63 (word64OfBytesLE bs536 0) hcap536 2#64
        (by decide) (by decide)
      refine ⟨fun h => absurd h (by rw [hne_m2]; decide), fun _ => ?_⟩
      ir_enter; ir_steps_all
      have hne_m1 := addPState_eq_false_of_lt63 (word64OfBytesLE bs536 0) hcap536 1#64
        (by decide) (by decide)
      refine ⟨fun h => absurd h (by rw [hne_m1]; decide), fun _ => ?_⟩
      ir_enter; ir_steps_all
      conv => arg 6; simp +zetaDelta only [AtomSep.Pure.word128OfBytesLE_leBytes128,
        VDec.IR.evalSimdThreeSameVal_orr_self, BitVec.zero_or]
      conv => arg 7; simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
      ir_alloca_reclaim (ab 0) 400
        [144, 16, 16, 16, 16, 16, 16, 16, 32, 32, 16, 16, 16, 16, 16]
      ir_alloca_reclaim (ab 0 + 896#64) 3168 [528, 352, 536, 1256, 16, 8, 8, 16, 448]
      ir_alloca_split (ab 0 + 432#64) [16, 32, 8, 8]
      ir_alloca_split (ab 0 + 520#64) [352, 8]
      ir_materialize_uninit (ab 0 + 432#64) b432 hb432
      ir_materialize_uninit (ab 0 + 448#64) b448 hb448
      ir_materialize_uninit (ab 0 + 480#64) b480 hb480
      ir_materialize_uninit (ab 0 + 520#64) rem352 hrem352
      ir_sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 480#64) b480 hb480]
      ir_sep_apply (join_b496_528 (ab 0) (word128OfBytesLE bs536 504)
        (word64OfBytesLE bs536 520) rem352 hrem352)
      refine VDec.IR.IRReaches.conseq ?_
        (epilogue_163_finish_ok deps contracts ab hab
          (word64OfBytesLE bs536 456) (word64OfBytesLE bs536 72)
          (word64OfBytesLE bs536 448) (word64OfBytesLE bs536 8) (word64OfBytesLE b480 0)
          (b496 := leBytes128 (word128OfBytesLE bs536 504) ++
            (leBytes64 (word64OfBytesLE bs536 520) ++ rem352))
          (b880 := leBytes128 (word128OfBytesLE bs536 480))
          (.ct1Acknowledged s) (.ok { key := none, state := .ct1Acknowledged s' })
          H528' (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal)
          physAvail slotsAvail physAfter slotsAfter hout_bnd hb432 hb448 (by simp [hrem352])
          (by simp) hpa' hsa' ?_)
      · simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]; sep_cancel
      · have htk528 : List.take 528 bs536 = bs528' := by
          dsimp only [bs536]; exact List.take_left' (by omega)
        simpa only [epilogueSliceBytes, Nat.zero_add] using
          pack_ct1Ack_result m.Block outPtr (word64OfBytesLE b480 0) s' bs536 bs528'
            b432 b448 rem352 H528' hout_bnd (by omega) hbs528'_len hb432 hb448 hrem352
            htk528 h528'_rec
    | done ct2s =>
      dsimp only [Ct1AckRecvEkResOwn]
      ir_exists tail72; ir_pure_left ⟨_, htail72⟩
      simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
      ir_sep_apply (relocatable_chunkedCt2SampledOwn m.Block ct2s (ab 0 + 1784#64)
        (hab_ab_bnd hab 1784 0x1c8 (by omega)))
      ir_exists bs456; ir_exists Hct2s; ir_pure_left ⟨hbs456_len, hct2s_rec⟩
      let bsDone := leBytes64 vecNoneNicheWord ++ (bs456 ++ tail72)
      have hbsDone_len : bsDone.length = 536 := by simp [bsDone, hbs456_len, htail72]
      have hjoinDone := join_niche_456_tail (ab 0 + 1776#64) bs456 tail72 hbs456_len (by omega)
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hjoinDone
      ir_sep_apply hjoinDone
      ir_alloca_split (ab 0) [424, 8, 464]
      ir_steps_all
      rw [show word64OfBytesLE bsDone 0 = vecNoneNicheWord from word64_niche_prefix _]
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      ir_enter; ir_steps_all
      refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      ir_open_log_filter deps, contracts, pl, dqLog, logVal, hlog_le
      ir_enter; ir_steps_all; ir_steps
      refine ⟨fun _ => ?_, fun h => absurd (logFilterOff_ls2 hlog_le) (by rw [h]; decide)⟩
      ir_enter; ir_steps_all
      conv => arg 6; simp +zetaDelta only [AtomSep.Pure.word128OfBytesLE_leBytes128,
        VDec.IR.evalSimdThreeSameVal_orr_self, BitVec.zero_or]
      ir_alloca_reclaim (ab 0) 400
        [128, 16, 16, 16, 16, 16, 16, 16, 16, 32, 32, 16, 16, 16, 16, 16]
      ir_alloca_reclaim (ab 0 + 896#64) 3168 [528, 352, 536, 1256, 16, 8, 8, 16, 448]
      ir_prep_epilogue464 ab, b432, hb432, b448, hb448, b480, hb480, b496, hb496, b880, hb880
      ir_sep_apply (logFilterOff_repack pl dqLog logVal hlog_le)
      refine VDec.IR.IRReaches.conseq ?_
        (epilogue_163_finish_ok deps contracts ab hab
          (word64OfBytesLE bsDone 456) (word64OfBytesLE bsDone 80)
          (word64OfBytesLE bsDone 456) (word64OfBytesLE bsDone 16) (word64OfBytesLE b480 0)
          (.ct1Acknowledged s) (.ok { key := none, state := .ct2Sampled ct2s })
          Hct2s (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal)
          physAvail slotsAvail physAfter slotsAfter hout_bnd hb432 hb448 hb496 hb880
          hpa' hsa' ?_)
      · simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]; sep_cancel
      · have hpack : ∀ w0 w34,
            (ptsTo outPtr .full
              (epilogueSliceBytes w0 (BitVec.zeroExtend 64 12#32) w34 (word64OfBytesLE bsDone 472)
                (word64OfBytesLE bsDone 456) (word64OfBytesLE bsDone 456)
                (word64OfBytesLE b480 0) bsDone b448 b496 b880 8) ∗
              ptsTo (outPtr + 0x3a0#64) .full
                (leBytes64 18446744073709551615#64 ++
                  (leBytes64 (word64OfBytesLE bsDone 472) ++ b432)) ∗ Hct2s) ⊢
              StatesRecvResultOwn (F := F) m.Block outPtr .full
                (.ok { key := none, state := .ct2Sampled ct2s }) := fun w0 w34 => by
          have hpref := epilogueStateBytes_take464_off 12#64 w0 w34 (word64OfBytesLE bsDone 472)
            (word64OfBytesLE bsDone 456) (word64OfBytesLE b480 0) bsDone b448 b496 b880 8 (by omega)
          rw [take456_drop8_niche bs456 tail72 hbs456_len] at hpref
          refine pack_epilogue_result_none m.Block outPtr 12#64 456 (.ct2Sampled ct2s) _ bs456
            b432 Hct2s (word64OfBytesLE bsDone 472) hout_bnd
            (epilogueStateBytes_length hb448 hb496 hb880) (by omega) hbs456_len hb432
            (by simpa only [BitVec.reduceZeroExtend, Nat.reduceAdd] using hpref) fun tail htail => ?_
          dsimp only [StatesOwn]
          refine Entails.trans ?_ (sepExists_intro _ tail)
          refine pure_sepConj_intro_left ⟨by omega, htail⟩ ?_
          have h464 : BitVec.ofNat 64 (8 + 456) = 0x1d0#64 := by decide
          rw [h464]
          sep_rw [hct2s_rec (outPtr + 8#64)
            (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 456) (by omega))]
          sep_cancel
        simp only [epilogueSliceBytes, Nat.reduceAdd] at hpack
        exact hpack _ _

private theorem ct1Ack_blk11_err
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ab : AllocaId → BitVec 64) (hab : AllocaBaseOk [4064] ab)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged
      spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (bs528 : List (BitVec 8)) (H528 : SepProp)
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (h528_rec : ∀ dst : BitVec 64, dst.toNat + 528 ≤ 2 ^ 64 →
      (ptsTo dst .full bs528 ∗ H528 ⊢
        UnchunkedCt1SentOwn m.Block dst .full s.uc ∗
        PolyDecoderOwn m.Block (dst + 0x80#64) .full s.receiving_ek))
    (hr : States.recv K (.ct1Acknowledged s) msg = .error (.err (.epochOutOfRange msg.epoch))) :
    StatesRecvReaches deps contracts ab outPtr selfPtr (.ct1Acknowledged s)
      (States.recv K (.ct1Acknowledged s) msg) (MessageOwn msgPtr dqMsg msg)
      (LogFilterOff pl dqLog logVal) physAvail slotsAvail 11
      [.i64 outPtr, .i64 msg.epoch]
      (ptsToUninit outPtr 960 ∗ ptsToUninit selfPtr 928 ∗ H528 ∗ MessageOwn msgPtr dqMsg msg ∗
       m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗
       ptsToUninit (ab 0) 896 ∗ ptsTo (ab 0 + 896#64) .full bs528 ∗
       ptsToUninit (ab 0 + 1424#64) 2640) := by
  rw [hr]
  ir_sep_apply (h528_rec (ab 0 + 896#64) (hab_ab_bnd hab 896 528 (by omega)))
  dsimp only [UnchunkedCt1SentOwn, AuthenticatorOwn, PolyDecoderOwn]
  ir_pure_left _; ir_pure_left _; ir_exists decPad; ir_pure_left ⟨_, hdec_pts16, _, hdec_pad7⟩
  ir_sep_apply (spqrByteVecOwn_unpack m.Block (ab 0 + 896#64) s.uc.auth.rootKey)
  ir_exists rkCap; ir_exists rkPtr; ir_pure_left ⟨_, hrk_le, hrk_cap, hrk_nn, _⟩
  simp only [BitVec.add_assoc]
  ir_enter
  ir_alloca_split outPtr [8, 1, 7, 8, 8, 928]
  ir_materialize_uninit (outPtr + 9#64) pad7 hpad7
  ir_materialize_uninit (outPtr + 24#64) pad8 hpad8
  ir_materialize_uninit (outPtr + 32#64) tail928 htail928
  ir_steps
  have herr_pack := statesRecvResultOwn_err_epochOutOfRange (F := F) m.Block outPtr msg.epoch
    pad7 pad8 tail928 hout_bnd hpad7 hpad8 htail928
  have h4 : BitVec.truncate 8 4#32 = 4#8 := by decide
  rw [h4]
  let resErr : CryptoVerification.LibsignalSpqrV1.StatesResult
      (CryptoVerification.LibsignalSpqrV1.V1Recv spqrPolyApi (spqrAuthApi F)) :=
    .error (.err (.epochOutOfRange msg.epoch))
  let coreFrame : SepProp :=
    ptsToU64 outPtr .full 18446744073709551615#64 ∗ ptsToU8 (outPtr + 8#64) .full 4#8 ∗
    ptsTo (outPtr + 9#64) .full pad7 ∗ ptsToU64 (outPtr + 16#64) .full msg.epoch ∗
    ptsTo (outPtr + 24#64) .full pad8 ∗ ptsTo (outPtr + 32#64) .full tail928 ∗
    ptsToUninit selfPtr 928 ∗ MessageOwn msgPtr dqMsg msg ∗
    SortedSetSliceOwn m.Block (ab 0 + 1024#64) .full s.receiving_ek.pts ∗
    ptsToU64 (ab 0 + 1408#64) .full (BitVec.ofNat 64 s.receiving_ek.ptsNeeded) ∗
    ptsToU8 (ab 0 + 1416#64) .full (if s.receiving_ek.isComplete then 1#8 else 0#8) ∗
    ptsTo (ab 0 + 1417#64) .full decPad ∗ ptsToUninit (ab 0 + 1424#64) 2640 ∗
    LogFilterOff pl dqLog logVal
  have hblk21 : StatesRecvReaches deps contracts ab outPtr selfPtr (.ct1Acknowledged s) resErr
      (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal) physAvail slotsAvail 21 []
      (coreFrame ∗ ptsToUninit (ab 0) 1024 ∗ m.Heap physAvail slotsAvail) := by
    dsimp only [coreFrame]
    ir_sep_apply herr_pack
    ir_alloca_reclaim (ab 0 + 1408#64) 2656 [8, 1, 7, 2640]
    ir_enter
    ir_drop_sorted16 m, deps, (ab 0 + 1024#64), s.receiving_ek.pts, physAvail, slotsAvail,
      hdec_pts16, (hab_ab_bnd hab 1024 0x180 (by omega)), physAfter, hpa
    ir_steps
    ir_alloca_reclaim (ab 0) 4064 [1024, 384, 2656]
    ir_enter; dsimp only [statesRecvIrPost, statesRecvTailPost, resErr]
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ physAfter))
    refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ slotsAvail))
    refine Entails.trans ?_ (sepConj_mono_left _
      (pure_sepConj_intro_left ⟨Nat.le_trans (Nat.sub_le _ _) hpa, Nat.sub_le _ _⟩ Entails.rfl))
    sep_cancel
  have hblk19 : StatesRecvReaches deps contracts ab outPtr selfPtr (.ct1Acknowledged s) resErr
      (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal) physAvail slotsAvail 19 []
      (coreFrame ∗ ptsToUninit (ab 0) 992 ∗
        SpqrByteVecOwn m.Block (ab 0 + 992#64) .full s.uc.ct1 ∗
        ptsToU64 (ab 0 + 1016#64) .full s.uc.epoch ∗ m.Heap physAvail slotsAvail) := by
    ir_opt_free_vec_blk m, deps, physAvail, slotsAvail, (ab 0 + 992#64), s.uc.ct1,
      hblk21, (ab 0), 1024, [992, 8, 8, 8, 8]
  have hblk17 : StatesRecvReaches deps contracts ab outPtr selfPtr (.ct1Acknowledged s) resErr
      (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal) physAvail slotsAvail 17 []
      (coreFrame ∗ ptsToUninit (ab 0) 968 ∗
        SpqrByteVecOwn m.Block (ab 0 + 968#64) .full s.uc.es ∗
        SpqrByteVecOwn m.Block (ab 0 + 992#64) .full s.uc.ct1 ∗
        ptsToU64 (ab 0 + 1016#64) .full s.uc.epoch ∗ m.Heap physAvail slotsAvail) := by
    ir_opt_free_vec_blk m, deps, physAvail, slotsAvail, (ab 0 + 968#64), s.uc.es,
      hblk19, (ab 0), 992, [968, 8, 8, 8]
  have hblk15 : StatesRecvReaches deps contracts ab outPtr selfPtr (.ct1Acknowledged s) resErr
      (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal) physAvail slotsAvail 15 []
      (coreFrame ∗ ptsToUninit (ab 0) 944 ∗
        SpqrByteVecOwn m.Block (ab 0 + 944#64) .full s.uc.hdr ∗
        SpqrByteVecOwn m.Block (ab 0 + 968#64) .full s.uc.es ∗
        SpqrByteVecOwn m.Block (ab 0 + 992#64) .full s.uc.ct1 ∗
        ptsToU64 (ab 0 + 1016#64) .full s.uc.epoch ∗ m.Heap physAvail slotsAvail) := by
    ir_opt_free_vec_blk m, deps, physAvail, slotsAvail, (ab 0 + 944#64), s.uc.hdr,
      hblk17, (ab 0), 968, [944, 8, 8, 8]
  have hblk13 : StatesRecvReaches deps contracts ab outPtr selfPtr (.ct1Acknowledged s) resErr
      (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal) physAvail slotsAvail 13 []
      (coreFrame ∗ ptsToUninit (ab 0) 920 ∗
        SpqrByteVecOwn m.Block (ab 0 + 920#64) .full s.uc.auth.macKey ∗
        SpqrByteVecOwn m.Block (ab 0 + 944#64) .full s.uc.hdr ∗
        SpqrByteVecOwn m.Block (ab 0 + 968#64) .full s.uc.es ∗
        SpqrByteVecOwn m.Block (ab 0 + 992#64) .full s.uc.ct1 ∗
        ptsToU64 (ab 0 + 1016#64) .full s.uc.epoch ∗ m.Heap physAvail slotsAvail) := by
    ir_opt_free_vec_blk m, deps, physAvail, slotsAvail, (ab 0 + 920#64), s.uc.auth.macKey,
      hblk15, (ab 0), 944, [920, 8, 8, 8]
  dsimp only [coreFrame] at hblk13
  ir_opt_free_vec m, deps, physAvail, slotsAvail, rkCap, rkPtr, hrk_cap, hrk_le,
    hblk13, (ab 0), 920, [896, 8, 8, 8]

end

/-- Arm 9 (`Ct1Acknowledged`): `States::recv` via VDec (`blk 9`). -/
theorem arm_ct1Acknowledged_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged
      spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (hwf : StatesWf (.ct1Acknowledged s)) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.ct1Acknowledged s) msg
        (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail
        (statesRecvPhysNeed deps contracts (.ct1Acknowledged s))
        (statesRecvSlotsNeed deps contracts (.ct1Acknowledged s))
        (statesRecvStackNeed deps contracts)) := by
  refine statesRecv_lift_spec deps contracts hctx hpl _ rfl (fun _ => rfl) (fun _ _ => rfl) ?_
  intro ab x0 x1 x2 v2 v3 hab
  dsimp only [statesRecvSpec]
  ir_pure_left ⟨hx0, hx1, hx2, hout_nn, hout_al, hout_bnd, hself_nn, hself_al, hself_bnd,
    hmsg_nn, hmsg_al, hmsg_bnd, hnp, hphys, hslots⟩
  subst x0 x1 x2
  dsimp only [StatesOwn]
  ir_exists tail392; ir_pure_left ⟨_, htail392⟩
  ir_sep_apply (show (UnchunkedCt1SentOwn m.Block (selfPtr + 8#64) .full s.uc ∗
      PolyDecoderOwn m.Block (selfPtr + 0x88#64) .full s.receiving_ek) ⊢
      UnchunkedCt1SentOwn m.Block (selfPtr + 8#64) .full s.uc ∗
      PolyDecoderOwn m.Block (selfPtr + 8#64 + 0x80#64) .full s.receiving_ek by
    simp only [BitVec.add_assoc, BitVec.reduceAdd]; exact Entails.rfl)
  ir_sep_apply (open_ct1AcknowledgedOwn m.Block s (selfPtr + 8#64))
  ir_exists bs528; ir_exists H528; ir_pure_left ⟨hbs528_len, _hcap_self, hepoch_self, h528_rec⟩
  ir_statesRecv_dispatch deps, contracts, pl, 9, 88#64
  ir_sep_apply (ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes)
  ir_sep_rw [messageOwn_eq_split msgPtr dqMsg msg]; ir_pure_left _
  ir_enter
  ir_alloca_split (ab 0) [896, 528, 2640]
  ir_call (abiCallSpec 3 1 (memcpyUninitSpec .full bs528)) with rvMc9
  rotate_left 1
  · exact ⟨.full, bs528, rfl⟩
  · exact ⟨by simp [hbs528_len], hab_ab_bnd hab 896 528 (by omega),
      add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 528) (by omega)⟩
  ir_pure_left _; ir_steps_all
  rw [hepoch_self]
  have hord := rustOrd64_eval msg.epoch s.uc.epoch
  simp only [AtomSep.logicalPState, hord]
  by_cases heq : msg.epoch = s.uc.epoch
  · have hcmp_eq :
        (if msg.epoch.toNat < s.uc.epoch.toNat then 255#32
         else if msg.epoch = s.uc.epoch then 0#32 else 1#32) = 0#32 := by rw [heq]; simp
    rw [hcmp_eq]
    refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
    have hlt_f : ¬ (msg.epoch < s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
    by_cases hek : (∃ c, msg.payload = .ek c) ∨ (∃ c, msg.payload = .ekCt1Ack c)
    · have hdoEk : ∀ (c : CryptoVerification.LibsignalSpqrV1.Chunk) (mtag : BitVec 8)
          (hpay_ok : (msg.payload = .ek c ∧ mtag = 2#8) ∨ (msg.payload = .ekCt1Ack c ∧ mtag = 3#8)),
          IRReaches spqrStatesRecvIR
            (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs) ab
            (statesRecvIrPost deps contracts ab outPtr selfPtr (.ct1Acknowledged s)
              (States.recv K (.ct1Acknowledged s) msg) (MessageOwn msgPtr dqMsg msg)
              (LogFilterOff pl dqLog logVal) physAvail slotsAvail) 78
            [.i64 msgPtr, .i64 outPtr, .i64 s.uc.epoch, .i64 selfPtr, .i64 msg.epoch]
            (ptsToUninit outPtr 960 ∗ ptsToU64 selfPtr .full 11#64 ∗
             ptsTo (selfPtr + 8#64) .full bs528 ∗ ptsTo (selfPtr + 0x218#64) .full tail392 ∗
             H528 ∗ ptsToU64 msgPtr dqMsg msg.epoch ∗
             MessagePayloadOwn msgPtr dqMsg msg.payload ∗
             m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗
             ptsToUninit (ab 0) 896 ∗ ptsTo (ab 0 + 896#64) .full bs528 ∗
             ptsToUninit (ab 0 + 1424#64) 2640)
            (tailPost := statesRecvTailPost deps contracts outPtr selfPtr (.ct1Acknowledged s)
              (States.recv K (.ct1Acknowledged s) msg) (MessageOwn msgPtr dqMsg msg)
              (LogFilterOff pl dqLog logVal) physAvail slotsAvail) := by
        intro c mtag hpay_ok
        have hmsg_pay : MessagePayloadOwn msgPtr dqMsg msg.payload =
            (∃ₛ p0 p1 : List (BitVec 8), ⌜p0.length = 1 ∧ p1.length = 4⌝ ∗
              ptsToU8 (msgPtr + 8#64) dqMsg mtag ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗
              ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1) := by
          rcases hpay_ok with ⟨h, rfl⟩ | ⟨h, rfl⟩ <;> rw [h] <;> rfl
        rw [hmsg_pay]
        ir_exists p0; ir_exists p1; ir_pure_left ⟨hp0, hp1⟩
        ir_enter; ir_steps
        have hmtag_eq : Arm64.ConditionHolds .NE
            (AtomSep.subPState ((BitVec.zeroExtend 32 mtag) &&& 6#32) 2#32) = false := by
          rcases hpay_ok with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> decide
        refine ⟨fun h => absurd h (by rw [hmtag_eq]; decide), fun _ => ?_⟩
        have hrecv_unfold : States.recv K (.ct1Acknowledged s) msg =
            match s.recv_ek_chunk K msg.epoch c with
            | .error e => .error e
            | .ok (.stillReceiving s') => .ok { key := none, state := .ct1Acknowledged s' }
            | .ok (.done ct2s) => .ok { key := none, state := .ct2Sampled ct2s } := by
          rcases hpay_ok with ⟨hpay, _⟩ | ⟨hpay, _⟩ <;> (
            unfold States.recv
            dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.epoch]
            simp only [hgt_f, hlt_f, hpay, ↓reduceIte, Bind.bind, Except.bind]
            cases s.recv_ek_chunk K msg.epoch c with
            | error _ => rfl
            | ok r => cases r with | stillReceiving _ => rfl | done _ => rfl)
        have hmsg_close := messageOwn_close_chunk msgPtr dqMsg msg mtag c p0 p1 hmsg_bnd hp0 hp1
          (by rcases hpay_ok with h | h; exact .inr (.inl h); exact .inr (.inr (.inl h)))
        exact VDec.IR.IRReaches.conseq (by sep_perm)
          (ct1Ack_blk79_ek deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal s msg c
            mtag physAvail slotsAvail bs528 tail392 p0 p1 H528 hout_bnd hself_bnd hmsg_bnd
            hself_al hwf hphys hslots hnp hbs528_len htail392 h528_rec hmsg_close hrecv_unfold)
      rcases hek with ⟨c, h⟩ | ⟨c, h⟩
      · exact VDec.IR.IRReaches.conseq (by sep_perm) (hdoEk c 2#8 (Or.inl ⟨h, rfl⟩))
      · exact VDec.IR.IRReaches.conseq (by sep_perm) (hdoEk c 3#8 (Or.inr ⟨h, rfl⟩))
    · have hne_ek : ∀ c, msg.payload ≠ .ek c := fun c h => hek (Or.inl ⟨c, h⟩)
      have hne_eka : ∀ c, msg.payload ≠ .ekCt1Ack c := fun c h => hek (Or.inr ⟨c, h⟩)
      ir_sep_apply (messageOwn_of_split msgPtr dqMsg msg hmsg_bnd)
      ir_sep_apply (messageOwn_open_tag_ne msgPtr dqMsg msg
        (fun t => Arm64.ConditionHolds .NE
          (AtomSep.subPState ((BitVec.zeroExtend 32 t) &&& 6#32) 2#32) = true)
        (by cases h : msg.payload <;> simp_all))
      ir_exists mtag; ir_exists Rmsg; ir_pure_left ⟨hmtag_ne, hmtag_close⟩
      ir_enter; ir_steps
      refine ⟨fun _ => ?_, fun h => absurd hmtag_ne (by rw [h]; decide)⟩
      ir_sep_apply hmtag_close
      have hr : States.recv K (.ct1Acknowledged s) msg =
          .ok { key := none, state := .ct1Acknowledged s } := by
        cases h : msg.payload <;>
          simp_all [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.epoch]
      exact VDec.IR.IRReaches.conseq (by sep_perm)
        (ct1Ack_blk82_unchanged deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
          s msg physAvail slotsAvail bs528 tail392 H528 hout_bnd hbs528_len htail392 hepoch_self
          h528_rec hr)
  · by_cases hlt : msg.epoch.toNat < s.uc.epoch.toNat
    · have hcmp_lt :
          (if msg.epoch.toNat < s.uc.epoch.toNat then 255#32
           else if msg.epoch = s.uc.epoch then 0#32 else 1#32) = 255#32 := by simp [hlt]
      rw [hcmp_lt]
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      ir_sep_apply (messageOwn_of_split msgPtr dqMsg msg hmsg_bnd)
      ir_enter
      refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      have hr : States.recv K (.ct1Acknowledged s) msg =
          .ok { key := none, state := .ct1Acknowledged s } := by
        have hlt_bv : msg.epoch < s.uc.epoch := by simp [BitVec.lt_def, hlt]
        have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by simp [BitVec.lt_def]; omega
        simp [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.epoch,
          hgt_f, hlt_bv]
      exact VDec.IR.IRReaches.conseq (by sep_perm)
        (ct1Ack_blk82_unchanged deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
          s msg physAvail slotsAvail bs528 tail392 H528 hout_bnd hbs528_len htail392 hepoch_self
          h528_rec hr)
    · have hcmp_gt :
          (if msg.epoch.toNat < s.uc.epoch.toNat then 255#32
           else if msg.epoch = s.uc.epoch then 0#32 else 1#32) = 1#32 := by simp [hlt, heq]
      rw [hcmp_gt]
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      ir_sep_apply (messageOwn_of_split msgPtr dqMsg msg hmsg_bnd)
      ir_enter
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      have hgt_bv : msg.epoch > s.uc.epoch := by
        have hne_nat : msg.epoch.toNat ≠ s.uc.epoch.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
        simp [BitVec.lt_def]; omega
      have hr : States.recv K (.ct1Acknowledged s) msg =
          .error (.err (.epochOutOfRange msg.epoch)) := by
        simp [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.Ct1Acknowledged.epoch,
          hgt_bv]
      ir_alloca_reclaim selfPtr 928 [8, 528, 392]
      exact VDec.IR.IRReaches.conseq (by sep_perm)
        (ct1Ack_blk11_err deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
          s msg physAvail slotsAvail bs528 H528 hout_bnd h528_rec hr)

end LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmsSendCt
