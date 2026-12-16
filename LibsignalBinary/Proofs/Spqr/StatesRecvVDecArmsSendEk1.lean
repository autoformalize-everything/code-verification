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
# SPQR v1.6.0 `States::recv` VDec `send_ek` Arms 1 & 3 (`StatesRecvVDecArmsSendEk1`)

VDec proofs of:
- Arm 1 (`KeysSampled`, tag `3`, `blk 41 → {96, 42} → {97 → 99 → 100 → 163, 101 → 163, 43 → 166}`),
- Arm 3 (`Ct1Received`, tag `5`, `blk 25 → {88, 26} → {89 → 91 → 163, 27 → 92 → 163, 43 → 166}`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmsSendEk1

open Arm64 (leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Dfrac Entails
  ptsTo ptsToU8 ptsToU64 ptsToUninit ptsTo_append
  sepConj_mono_right sepExists_intro pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement)
open VDec.IR (AllocaId AllocaBaseOk Val IRReaches)
open VDec.Lift (abiCallSpec)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  MlKem States Message spqrPolyApi spqrAuthApi
)
open GeneratedLean.VDec.SpqrStatesRecvDecomp (spqrStatesRecvMachCFG spqrStatesRecvIR)
open LibsignalBinary.Proofs.Spqr.Defs (
  MessageOwn ChunkOwn PolyEncoderOwn extMaxLogLevelFilterSym
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  StatesOwn UnchunkedHeaderSentOwn UnchunkedEkSentCt1ReceivedOwn
  ChunkedHeaderSentOwn ChunkedCt1ReceivedOwn dropGlueSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx StatesWf LogFilterOff statesRecvJtAtom
  relocatable_chunkedHeaderSentOwn relocatable_chunkedEkSentCt1Own
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (SpqrRecvDeps)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (
  SpqrChunkedRecvContracts keysSampledRecvCt1ChunkSpec ct1RecvRecvCt2ChunkSpec
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  statesRecvAtom StatesRecvResultOwn statesRecvSpec
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  statesRecvStackNeed statesRecvPhysNeed statesRecvSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (add_ofNat_bound)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase (
  statesRecvCalleeEnv epilogueStateBytes_length hab_4064_bnd hab_ab_bnd hab_ab_al8
  MessagePayloadOwn messageOwn_eq_split messageOwn_of_split messageOwn_close_chunk
  statesRecvResultOwn_err_epochOutOfRange
  ptsTo_bytes8_eq_u64 ptsTo_discarded_elim ptsTo_take_drop_eq
)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3 (
  rustOrd64_eval subPState_u8_ne_true
  statesRecv_lift_spec statesRecvTailPost statesRecvIrPost StatesRecvReaches
  epilogue_163_finish_ok pack_epilogue_result_none logFilterOff_ls2 logFilterOff_repack
  messageOwn_open_tag_ne
  relocatable_chunkedKeysSampled_prefix relocatable_chunkedCt1Received_prefix
  epilogueSliceBytes epilogueStateBytes_take512_split epilogueStateBytes_take512_off
  epilogueStateBytes_take888_off
  ptsTo_join_take_drop ptsTo_join_cells448_lo ptsTo_join_cells448_hi ptsTo_join_cells48_tail
)

/-! ## 1. Shared Unchanged-Return (`blk 101` / `blk 92`) & Error-Drop (`blk 43`) Helpers -/

section
variable {F : ShaCompress} {K : MlKem}
  {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} {m : MallocngIface onExit pl}

private theorem sendEk1_unchanged_ok
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ab : AllocaId → BitVec 64) (hab : AllocaBaseOk [4064] ab)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (st : States spqrPolyApi (spqrAuthApi F)) (ep tag : BitVec 64)
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (bs496 tail416 : List (BitVec 8)) (H496 : SepProp) (blk : Nat)
    (hblk : (blk = 101 ∧ tag = 3#64) ∨ (blk = 92 ∧ tag = 5#64))
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64) (hbs496_len : bs496.length = 496)
    (htail416 : tail416.length = 416)
    (hbuild : ∀ tail : List (BitVec 8), tail.length = 928 - (8 + 504) →
      (ptsToU64 outPtr .full tag ∗
        (ptsTo (outPtr + 8#64) .full (bs496 ++ leBytes64 ep) ∗ H496) ∗
        ptsTo (outPtr + BitVec.ofNat 64 (8 + 504)) .full tail) ⊢
      StatesOwn m.Block outPtr .full st)
    (hrecv_same : States.recv K st msg = .ok { key := none, state := st }) :
    StatesRecvReaches deps contracts ab outPtr selfPtr st (States.recv K st msg)
      (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal) physAvail slotsAvail blk
      [.i64 selfPtr, .i64 outPtr, .i64 ep,
       .i64 (word64OfBytesLE bs496 16), .i64 (word64OfBytesLE bs496 0),
       .i64 (word64OfBytesLE bs496 24), .v128 (word128OfBytesLE bs496 32),
       .i64 (word64OfBytesLE bs496 48), .v128 (word128OfBytesLE bs496 56),
       .v128 (word128OfBytesLE bs496 80), .i64 (word64OfBytesLE bs496 96),
       .v128 (word128OfBytesLE bs496 104), .i64 (word64OfBytesLE bs496 120),
       .v128 (word128OfBytesLE bs496 128), .v128 (word128OfBytesLE bs496 144),
       .v128 (word128OfBytesLE bs496 160), .v128 (word128OfBytesLE bs496 176),
       .v128 (word128OfBytesLE bs496 192), .v128 (word128OfBytesLE bs496 208),
       .v128 (word128OfBytesLE bs496 224), .v128 (word128OfBytesLE bs496 240),
       .i64 (outPtr + 264#64),
       .v128 (word128OfBytesLE bs496 256), .v128 (word128OfBytesLE bs496 272),
       .v128 (word128OfBytesLE bs496 288), .v128 (word128OfBytesLE bs496 304),
       .v128 (word128OfBytesLE bs496 320), .v128 (word128OfBytesLE bs496 336),
       .v128 (word128OfBytesLE bs496 352), .v128 (word128OfBytesLE bs496 368),
       .v128 (word128OfBytesLE bs496 384), .v128 (word128OfBytesLE bs496 400),
       .v128 (word128OfBytesLE bs496 416), .v128 (word128OfBytesLE bs496 432),
       .i64 (word64OfBytesLE bs496 464), .i64 (word64OfBytesLE bs496 472)]
      (ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE bs496 456) ∗
       ptsToU64 (ab 0 + 408#64) .full (word64OfBytesLE bs496 72) ∗
       ptsToU64 (ab 0 + 416#64) .full (word64OfBytesLE bs496 448) ∗
       ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE bs496 8) ∗
       ptsTo (ab 0 + 2672#64) .full (leBytes128 (word128OfBytesLE bs496 480)) ∗
       ptsToUninit (ab 0) 400 ∗ ptsToUninit (ab 0 + 432#64) 2240 ∗
       ptsToUninit (ab 0 + 2688#64) 1376 ∗ ptsToUninit outPtr 960 ∗
       ptsToU64 selfPtr .full tag ∗ ptsTo (selfPtr + 8#64) .full bs496 ∗
       ptsToU64 (selfPtr + 504#64) .full ep ∗ ptsTo (selfPtr + 512#64) .full tail416 ∗
       H496 ∗ MessageOwn msgPtr dqMsg msg ∗
       m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗ AtomSep.emp) := by
  rw [hrecv_same]
  rcases hblk with ⟨rfl, htag⟩ | ⟨rfl, htag⟩ <;> (
    ir_enter; ir_steps_all
    ir_alloca_reclaim selfPtr 928 [8, 496, 8, 416]
    ir_alloca_reclaim (ab 0 + 896#64) 3168 [1776, 16, 1376]
    ir_prep_epilogue448 ab, b432, hb432, b448, hb448, b480, hb480, b496, hb496
    refine VDec.IR.IRReaches.conseq ?_
      (epilogue_163_finish_ok deps contracts ab hab
        (word64OfBytesLE bs496 456) (word64OfBytesLE bs496 72)
        (word64OfBytesLE bs496 448) (word64OfBytesLE bs496 8) (word64OfBytesLE b480 0)
        (b880 := leBytes128 (word128OfBytesLE bs496 480))
        st (.ok { key := none, state := st }) H496 (MessageOwn msgPtr dqMsg msg)
        (LogFilterOff pl dqLog logVal) physAvail slotsAvail physAvail slotsAvail
        hout_bnd hb432 hb448 hb496 (by simp) (Nat.sub_le _ _) (Nat.sub_le _ _) ?_)
    · simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]; sep_cancel
    · have hpref := epilogueStateBytes_take512_split tag ep (word64OfBytesLE b480 0)
        bs496 b448 b496 0 (by omega)
      rw [List.drop_zero, List.take_of_length_le (by omega : bs496.length ≤ 496)] at hpref
      refine pack_epilogue_result_none m.Block outPtr tag 504 st _ (bs496 ++ leBytes64 ep) b432
        H496 (word64OfBytesLE bs496 472) hout_bnd
        (epilogueStateBytes_length hb448 hb496 (by simp))
        (by omega) (by simp [hbs496_len]) hb432
        (by simpa only [epilogueSliceBytes, BitVec.reduceZeroExtend, Nat.zero_add, htag] using hpref)
        hbuild)

private theorem sendEk1_blk43_err
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ab : AllocaId → BitVec 64)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (st : States spqrPolyApi (spqrAuthApi F))
    (sDrop : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (tag : BitVec 64) (tail416 : List (BitVec 8))
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64) (hself_bnd : selfPtr.toNat + 928 ≤ 2 ^ 64)
    (htail416 : tail416.length = 416)
    (hrecv_err : States.recv K st msg = .error (.err (.epochOutOfRange msg.epoch)))
    (w400 w408 w416 w424 : BitVec 64) (b2672 : List (BitVec 8)) (hb2672 : b2672.length = 16) :
    StatesRecvReaches deps contracts ab outPtr selfPtr st (States.recv K st msg)
      (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal) physAvail slotsAvail 43
      [.i64 outPtr, .i64 msg.epoch, .i64 (selfPtr + 8#64)]
      (ptsToUninit outPtr 960 ∗
       ptsToU64 selfPtr .full tag ∗
       ChunkedCt1ReceivedOwn m.Block (selfPtr + 8#64) .full sDrop ∗
       ptsTo (selfPtr + 512#64) .full tail416 ∗
       ptsToUninit (ab 0) 400 ∗
       ptsToU64 (ab 0 + 400#64) .full w400 ∗ ptsToU64 (ab 0 + 408#64) .full w408 ∗
       ptsToU64 (ab 0 + 416#64) .full w416 ∗ ptsToU64 (ab 0 + 424#64) .full w424 ∗
       ptsToUninit (ab 0 + 432#64) 2240 ∗ ptsTo (ab 0 + 2672#64) .full b2672 ∗
       ptsToUninit (ab 0 + 2688#64) 1376 ∗
       MessageOwn msgPtr dqMsg msg ∗
       m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗ AtomSep.emp) := by
  ir_enter
  ir_alloca_split outPtr [8, 1, 7, 8, 8, 928]
  ir_steps
  ir_call (abiCallSpec 1 0 (dropGlueSpec m.Heap (selfPtr + 8#64) 0x1f8
    (ChunkedCt1ReceivedOwn m.Block (selfPtr + 8#64) .full sDrop)
    physAvail slotsAvail deps.dropCt1RecvSN))
  rotate_left 1
  · exact ⟨selfPtr + 8#64, sDrop, physAvail, slotsAvail, rfl⟩
  · exact ⟨rfl, add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 0x1f8) (by omega)⟩
  ir_exists physAfter; ir_pure_left hpa
  ir_steps
  ir_alloca_reclaim selfPtr 928 [8, 504, 416]
  ir_alloca_reclaim (ab 0) 4064 [400, 8, 8, 8, 8, 2240, 16, 1376]
  ir_materialize_uninit (outPtr + 9#64) pad7 hpad7
  ir_materialize_uninit (outPtr + 24#64) pad8 hpad8
  ir_materialize_uninit (outPtr + 32#64) tail928 htail928
  rw [hrecv_err]
  ir_enter; ir_ret_auto
  dsimp only [statesRecvIrPost, statesRecvTailPost]
  refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (sepExists_intro _ physAfter))
  refine Entails.trans ?_ (AtomSep.sepConj_mono_left _ (sepExists_intro _ slotsAvail))
  refine Entails.trans ?_ (AtomSep.sepConj_mono_left _
    (pure_sepConj_intro_left ⟨Nat.le_trans (Nat.sub_le _ _) hpa, Nat.sub_le _ _⟩ Entails.rfl))
  sep_rw [statesRecvResultOwn_err_epochOutOfRange (F := F) m.Block outPtr msg.epoch
    pad7 pad8 tail928 hout_bnd hpad7 hpad8 htail928]
  sep_cancel

/-! ## 2. Arm 1 (`KeysSampled`, tag `3`, `blk 41`) -/

private theorem keysSampled_pack_headerSent {F : ShaCompress}
    (block : BitVec 64 → Nat → SepProp) (outPtr w480 : BitVec 64)
    (res : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F))
    (bs880 b432 b448 : List (BitVec 8)) (H880 : SepProp)
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hbs880_len : bs880.length = 880) (hb432 : b432.length = 16) (hb448 : b448.length = 32)
    (h880_rec : ∀ dst : BitVec 64, dst.toNat + 880 ≤ 2 ^ 64 →
      (ptsTo dst .full bs880 ∗ H880) ⊢ ChunkedHeaderSentOwn block dst .full res) :
    (ptsTo outPtr .full
      (epilogueSliceBytes (word64OfBytesLE bs880 496) (BitVec.zeroExtend 64 4#32)
        (word64OfBytesLE bs880 464) (word64OfBytesLE bs880 472)
        (word64OfBytesLE bs880 456) (word64OfBytesLE bs880 448)
        w480 bs880 b448 (bs880.drop 504)
        (leBytes128 (word128OfBytesLE bs880 480)) 0) ∗
      ptsTo (outPtr + 0x3a0#64) .full
        (leBytes64 18446744073709551615#64 ++
          (leBytes64 (word64OfBytesLE bs880 472) ++ b432)) ∗ H880) ⊢
      StatesRecvResultOwn (F := F) block outPtr .full
        (.ok { key := none, state := .headerSent res }) := by
  have hpref := epilogueStateBytes_take888_off 4#64 w480 bs880 b448 0 (by omega)
  rw [List.drop_zero, List.take_of_length_le (by omega : bs880.length ≤ 880),
      Nat.zero_add, List.take_of_length_le (l := bs880.drop 504) (by simp [hbs880_len])] at hpref
  refine pack_epilogue_result_none block outPtr 4#64 880 (.headerSent res) _ bs880
    b432 H880 (word64OfBytesLE bs880 472) hout_bnd
    (epilogueStateBytes_length hb448 (by simp [hbs880_len]) (by simp))
    (by omega) hbs880_len hb432
    (by simpa only [BitVec.reduceZeroExtend, Nat.zero_add] using hpref)
    fun tail htail => ?_
  dsimp only [StatesOwn]
  refine Entails.trans ?_ (sepExists_intro _ tail)
  refine pure_sepConj_intro_left ⟨by omega, htail⟩ ?_
  have h888 : BitVec.ofNat 64 (8 + 880) = 0x378#64 := by decide
  rw [h888]
  sep_rw [h880_rec (outPtr + 8#64)
    (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 880) (by omega))]
  sep_cancel

private theorem keysSampled_blk100_ok
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ab : AllocaId → BitVec 64) (hab : AllocaBaseOk [4064] ab)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi)
    (res : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail physAfter slotsAfter : Nat)
    (bs880 : List (BitVec 8)) (H880 : SepProp)
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64)
    (hbs880_len : bs880.length = 880)
    (hpa' : physAvail - statesRecvPhysNeed deps contracts (.keysSampled s) ≤ physAfter)
    (hsa' : slotsAvail - statesRecvSlotsNeed deps contracts (.keysSampled s) ≤ slotsAfter)
    (hlog_le : logVal.toNat ≤ 1)
    (h880_rec : ∀ dst : BitVec 64, dst.toNat + 880 ≤ 2 ^ 64 →
      (ptsTo dst .full bs880 ∗ H880) ⊢ ChunkedHeaderSentOwn m.Block dst .full res) :
    StatesRecvReaches deps contracts ab outPtr selfPtr (.keysSampled s)
      (.ok { key := none, state := .headerSent res }) (MessageOwn msgPtr dqMsg msg)
      (LogFilterOff pl dqLog logVal) physAvail slotsAvail 100
      [.i64 outPtr, .i64 (word64OfBytesLE bs880 496), .i64 (word64OfBytesLE bs880 16),
       .i64 (BitVec.zeroExtend 64 4#32), .i64 (word64OfBytesLE bs880 0),
       .i64 (word64OfBytesLE bs880 24), .i64 (word64OfBytesLE bs880 48),
       .i64 (word64OfBytesLE bs880 96), .v128 (word128OfBytesLE bs880 104),
       .i64 (word64OfBytesLE bs880 120),
       .v128 (word128OfBytesLE bs880 128), .v128 (word128OfBytesLE bs880 144),
       .v128 (word128OfBytesLE bs880 160), .v128 (word128OfBytesLE bs880 176),
       .v128 (word128OfBytesLE bs880 192), .v128 (word128OfBytesLE bs880 208),
       .v128 (word128OfBytesLE bs880 224), .v128 (word128OfBytesLE bs880 240),
       .i64 (outPtr + 0x108#64),
       .v128 (word128OfBytesLE bs880 256), .v128 (word128OfBytesLE bs880 272),
       .v128 (word128OfBytesLE bs880 288), .v128 (word128OfBytesLE bs880 304),
       .v128 (word128OfBytesLE bs880 320), .v128 (word128OfBytesLE bs880 336),
       .v128 (word128OfBytesLE bs880 352), .v128 (word128OfBytesLE bs880 368),
       .v128 (word128OfBytesLE bs880 384), .v128 (word128OfBytesLE bs880 400),
       .v128 (word128OfBytesLE bs880 416), .v128 (word128OfBytesLE bs880 432),
       .i64 (word64OfBytesLE bs880 464), .i64 (word64OfBytesLE bs880 472),
       .i64 18446744073709551615#64]
      (ptsToUninit (ab 0) 80 ∗
       ptsTo (ab 0 + 80#64) .full (leBytes128 (word128OfBytesLE bs880 80)) ∗
       ptsTo (ab 0 + 96#64) .full (leBytes128 (word128OfBytesLE bs880 56)) ∗
       ptsTo (ab 0 + 112#64) .full (leBytes128 (word128OfBytesLE bs880 32)) ∗
       ptsToUninit (ab 0 + 128#64) 272 ∗
       ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE bs880 456) ∗
       ptsToU64 (ab 0 + 408#64) .full (word64OfBytesLE bs880 72) ∗
       ptsToU64 (ab 0 + 416#64) .full (word64OfBytesLE bs880 448) ∗
       ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE bs880 8) ∗
       ptsToUninit (ab 0 + 432#64) 16 ∗ ptsToUninit (ab 0 + 448#64) 32 ∗
       ptsToUninit (ab 0 + 480#64) 8 ∗ ptsToUninit (ab 0 + 488#64) 8 ∗
       ptsTo (ab 0 + 496#64) .full (bs880.drop 504) ∗
       ptsToUninit (ab 0 + 872#64) 8 ∗
       ptsTo (ab 0 + 880#64) .full (leBytes128 (word128OfBytesLE bs880 480)) ∗
       ptsToUninit (ab 0 + 896#64) 3168 ∗
       ptsToUninit outPtr 960 ∗ ptsToUninit selfPtr 928 ∗ H880 ∗
       MessageOwn msgPtr dqMsg msg ∗ m.Heap physAfter slotsAfter ∗
       ptsToU64 (pl.symAddr extMaxLogLevelFilterSym) dqLog logVal) := by
  ir_enter; ir_steps_all
  conv => arg 6; simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
  ir_alloca_reclaim (ab 0) 400 [80, 16, 16, 16, 272]
  ir_materialize_uninit (ab 0 + 432#64) b432 hb432
  ir_materialize_uninit (ab 0 + 448#64) b448 hb448
  ir_materialize_uninit (ab 0 + 480#64) b480 hb480
  ir_sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 480#64) b480 hb480]
  ir_sep_apply (logFilterOff_repack pl dqLog logVal hlog_le)
  refine VDec.IR.IRReaches.conseq ?_
    (epilogue_163_finish_ok deps contracts ab hab
      (word64OfBytesLE bs880 456) (word64OfBytesLE bs880 72)
      (word64OfBytesLE bs880 448) (word64OfBytesLE bs880 8) (word64OfBytesLE b480 0)
      (b496 := bs880.drop 504) (b880 := leBytes128 (word128OfBytesLE bs880 480))
      (.keysSampled s) (.ok { key := none, state := .headerSent res })
      H880 (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal)
      physAvail slotsAvail physAfter slotsAfter hout_bnd hb432 hb448 (by simp [hbs880_len])
      (by simp) hpa' hsa' ?_)
  · simp only [BitVec.ofNat_eq_ofNat]; sep_cancel
  · simpa only [epilogueSliceBytes, Nat.zero_add] using
      keysSampled_pack_headerSent m.Block outPtr (word64OfBytesLE b480 0) res
        bs880 b432 b448 H880 hout_bnd hbs880_len hb432 hb448 h880_rec

private theorem keysSampled_blk97_ct1
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (ab : AllocaId → BitVec 64) (hab : AllocaBaseOk [4064] ab)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (c : CryptoVerification.LibsignalSpqrV1.Chunk)
    (res : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.HeaderSent spqrPolyApi (spqrAuthApi F))
    (physAvail slotsAvail : Nat)
    (bs496 tail416 p0 p1 : List (BitVec 8)) (H496 : SepProp)
    (hout_bnd : outPtr.toNat + 960 ≤ 2 ^ 64) (hmsg_bnd : msgPtr.toNat + 48 ≤ 2 ^ 64)
    (hphys : statesRecvPhysNeed deps contracts (.keysSampled s) ≤ physAvail)
    (hslots : statesRecvSlotsNeed deps contracts (.keysSampled s) ≤ slotsAvail)
    (hbs496_len : bs496.length = 496) (htail416 : tail416.length = 416)
    (hp0 : p0.length = 1) (hp1 : p1.length = 4)
    (hpay : msg.payload = .ct1 c)
    (hres : s.recv_ct1_chunk msg.epoch c = .ok res)
    (hrec_ks : ∀ q : BitVec 64, q.toNat + 504 ≤ 2 ^ 64 →
      (ptsTo q .full bs496 ∗ ptsToU64 (q + 496#64) .full s.uc.epoch ∗ H496) ⊢
        (PolyEncoderOwn m.Block q .full s.sending_hdr ∗
         UnchunkedHeaderSentOwn m.Block (q + 0x190#64) .full s.uc)) :
    StatesRecvReaches deps contracts ab outPtr selfPtr (.keysSampled s)
      (.ok { key := none, state := .headerSent res }) (MessageOwn msgPtr dqMsg msg)
      (LogFilterOff pl dqLog logVal) physAvail slotsAvail 97
      [.i64 s.uc.epoch, .i64 msgPtr, .i64 msg.epoch,
       .i64 (word64OfBytesLE bs496 0), .i64 (word64OfBytesLE bs496 16),
       .i64 (word64OfBytesLE bs496 24), .v128 (word128OfBytesLE bs496 32),
       .v128 (word128OfBytesLE bs496 56), .i64 (word64OfBytesLE bs496 48),
       .v128 (word128OfBytesLE bs496 80), .v128 (word128OfBytesLE bs496 104),
       .i64 (word64OfBytesLE bs496 96), .i64 (word64OfBytesLE bs496 120),
       .v128 (word128OfBytesLE bs496 128), .v128 (word128OfBytesLE bs496 144),
       .v128 (word128OfBytesLE bs496 160), .v128 (word128OfBytesLE bs496 176),
       .v128 (word128OfBytesLE bs496 192), .v128 (word128OfBytesLE bs496 208),
       .v128 (word128OfBytesLE bs496 224), .v128 (word128OfBytesLE bs496 240),
       .v128 (word128OfBytesLE bs496 272), .v128 (word128OfBytesLE bs496 256),
       .v128 (word128OfBytesLE bs496 304), .v128 (word128OfBytesLE bs496 288),
       .v128 (word128OfBytesLE bs496 336), .v128 (word128OfBytesLE bs496 320),
       .v128 (word128OfBytesLE bs496 368), .v128 (word128OfBytesLE bs496 352),
       .v128 (word128OfBytesLE bs496 400), .v128 (word128OfBytesLE bs496 384),
       .v128 (word128OfBytesLE bs496 432), .v128 (word128OfBytesLE bs496 416),
       .i64 (word64OfBytesLE bs496 464), .i64 (word64OfBytesLE bs496 472),
       .i64 outPtr]
      (ptsToUninit (ab 0) 400 ∗
       ptsToU64 (ab 0 + 400#64) .full (word64OfBytesLE bs496 456) ∗
       ptsToU64 (ab 0 + 408#64) .full (word64OfBytesLE bs496 72) ∗
       ptsToU64 (ab 0 + 416#64) .full (word64OfBytesLE bs496 448) ∗
       ptsToU64 (ab 0 + 424#64) .full (word64OfBytesLE bs496 8) ∗
       ptsToUninit (ab 0 + 432#64) 2240 ∗
       ptsTo (ab 0 + 2672#64) .full (leBytes128 (word128OfBytesLE bs496 480)) ∗
       ptsToUninit (ab 0 + 2688#64) 1376 ∗
       ptsToUninit outPtr 960 ∗
       ptsToU64 selfPtr .full 3#64 ∗ ptsTo (selfPtr + 8#64) .full bs496 ∗
       ptsToU64 (selfPtr + 504#64) .full s.uc.epoch ∗ ptsTo (selfPtr + 512#64) .full tail416 ∗
       H496 ∗ ptsToU64 msgPtr dqMsg msg.epoch ∗
       ptsToU8 (msgPtr + 8#64) dqMsg 5#8 ∗ ptsTo (msgPtr + 9#64) dqMsg p0 ∗
       ChunkOwn (msgPtr + 0x0a#64) dqMsg c ∗ ptsTo (msgPtr + 0x2c#64) dqMsg p1 ∗
       m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗ AtomSep.emp) := by
  ir_open_log_filter deps, contracts, pl, dqLog, logVal, hlog_le
  ir_enter; ir_steps
  refine ⟨fun _ => ?_, fun h => absurd (logFilterOff_ls2 hlog_le) (by rw [h]; decide)⟩
  ir_enter
  ir_alloca_split (ab 0 + 432#64) [464, 504, 376, 880, 16]
  ir_steps
  simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
  have hlo := ptsTo_join_cells448_lo (ab 0 + 896#64) bs496 (by omega)
  have hhi := ptsTo_join_cells448_hi (ab 0 + 896#64) bs496 (by omega)
  have h48 := ptsTo_join_cells48_tail (ab 0 + 896#64) bs496 (by omega)
  have hjn1 := ptsTo_join_take_drop (ab 0 + 896#64) bs496 (n := 192) (m := 256) (by omega)
  have hjn2 := ptsTo_join_take_drop (ab 0 + 896#64) bs496 (n := 448) (m := 48) (by omega)
  rw [List.take_of_length_le (by omega : bs496.length ≤ 448 + 48)] at hjn2
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hlo hhi h48 hjn1 hjn2
  simp only [BitVec.ofInt_ofNat, BitVec.add_assoc, BitVec.reduceAdd]
  ir_sep_rw [hlo, hhi, hjn1, h48, hjn2]
  have hpack_896 := hrec_ks (ab 0 + 896#64) (hab_ab_bnd hab 896 504 (by omega))
  have h896_496 : ab 0 + 896#64 + 496#64 = ab 0 + 1392#64 := by
    simp only [BitVec.add_assoc, BitVec.reduceAdd]
  rw [h896_496] at hpack_896
  ir_sep_apply hpack_896
  ir_call (abiCallSpec 4 0 (keysSampledRecvCt1ChunkSpec F m.Heap m.Block
    (ab 0 + 1776#64) (ab 0 + 896#64) (msgPtr + 10#64) dqMsg s msg.epoch c res
    physAvail slotsAvail (contracts.keysSampledPN s) (contracts.keysSampledSlN s)
    contracts.keysSampledSN))
  rotate_left 1
  · exact ⟨ab 0 + 1776#64, ab 0 + 896#64, msgPtr + 10#64, dqMsg, s, msg.epoch, c, res,
      physAvail, slotsAvail, rfl⟩
  · simp only [statesRecvPhysNeed, statesRecvSlotsNeed] at hphys hslots
    exact ⟨rfl, rfl, rfl, rfl, hres,
      hab_ab_al8 hab 1776 (by decide) (by omega), hab_ab_bnd hab 1776 0x370 (by omega),
      hab_ab_al8 hab 896 (by decide) (by omega), hab_ab_bnd hab 896 0x1f8 (by omega),
      add_ofNat_bound (ptr := msgPtr) (n1 := 10) (n2 := 34) (by omega), hphys, hslots⟩
  ir_exists physAfter; ir_exists slotsAfter; ir_pure_left ⟨hpa, hsa, _⟩
  have hopen880 := relocatable_chunkedHeaderSentOwn m.Block res (ab 0 + 1776#64)
    (hab_ab_bnd hab 1776 880 (by omega))
  dsimp only at hopen880
  ir_sep_apply hopen880
  ir_exists bs880; ir_exists H880; ir_pure_left ⟨hbs880_len, h880_rec⟩
  have hsplit880 := ptsTo_take_drop_eq (ab 0 + 1776#64) .full bs880 504 (by omega)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsplit880
  ir_steps_all
  ir_sep_rw [hsplit880]
  ir_alloca_split (ab 0 + 432#64) [16, 32, 8, 8, 376, 8]
  simp only [BitVec.add_assoc, BitVec.reduceAdd, BitVec.ofInt_ofNat]
  ir_call (abiCallSpec 3 1 (memcpyUninitSpec .full (bs880.drop 504))) with rvMc
  rotate_left 1
  · exact ⟨.full, bs880.drop 504, rfl⟩
  · exact ⟨by simp [hbs880_len], hab_ab_bnd hab 496 376 (by omega),
      hab_ab_bnd hab 2280 376 (by omega)⟩
  ir_steps_all
  conv => arg 6; simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
  ir_alloca_reclaim (ab 0) 80 [16, 16, 16, 16, 16]
  ir_alloca_reclaim (ab 0 + 128#64) 144 [16, 16, 16, 16, 16, 16, 16, 16, 16]
  ir_alloca_reclaim (ab 0 + 272#64) 128 [16, 16, 16, 16, 16, 16, 16, 16]
  ir_alloca_reclaim (ab 0 + 128#64) 272 [144, 128]
  ir_alloca_reclaim selfPtr 928 [8, 496, 8, 416]
  ir_alloca_reclaim (ab 0 + 896#64) 3168 [504, 376, 504, 376, 16, 16, 1376]
  ir_sep_apply (messageOwn_close_chunk msgPtr dqMsg msg 5#8 c p0 p1 hmsg_bnd hp0 hp1
    (.inr (.inr (.inr (.inl ⟨hpay, rfl⟩)))))
  have hpa' : physAvail - statesRecvPhysNeed deps contracts (.keysSampled s) ≤ physAfter := by
    simp only [statesRecvPhysNeed]; omega
  have hsa' : slotsAvail - statesRecvSlotsNeed deps contracts (.keysSampled s) ≤ slotsAfter := by
    simp only [statesRecvSlotsNeed]; omega
  exact VDec.IR.IRReaches.conseq (by simp only [BitVec.ofNat_eq_ofNat]; sep_cancel)
    (keysSampled_blk100_ok deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal s msg
      res physAvail slotsAvail physAfter slotsAfter bs880 H880 hout_bnd hbs880_len hpa' hsa'
      hlog_le h880_rec)

end

/-- Arm 1 (`KeysSampled`): `States::recv` via VDec (`blk 41`). -/
theorem arm_keysSampled_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (_hwf : StatesWf (.keysSampled s)) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.keysSampled s) msg
        (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail
        (statesRecvPhysNeed deps contracts (.keysSampled s))
        (statesRecvSlotsNeed deps contracts (.keysSampled s))
        (statesRecvStackNeed deps contracts)) := by
  refine statesRecv_lift_spec deps contracts hctx hpl _ rfl (fun _ => rfl) (fun _ _ => rfl) ?_
  intro ab x0 x1 x2 v2 v3 hab
  dsimp only [statesRecvSpec]
  ir_pure_left ⟨hx0, hx1, hx2, hout_nn, hout_al, hout_bnd, hself_nn, hself_al, hself_bnd,
    hmsg_nn, hmsg_al, hmsg_bnd, hnp, hphys, hslots⟩
  subst x0 x1 x2
  dsimp only [StatesOwn, UnchunkedHeaderSentOwn]
  ir_exists tail416; ir_pure_left ⟨_, htail416⟩; ir_pure_left _
  have hopen496 := relocatable_chunkedKeysSampled_prefix m.Block s (selfPtr + 8#64)
    (add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 496) (by omega))
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hopen496 ⊢
  ir_sep_apply hopen496
  ir_exists bs496; ir_exists H496; ir_pure_left ⟨hbs496_len, h496_rec⟩
  have hrec_ks : ∀ q : BitVec 64, q.toNat + 504 ≤ 2 ^ 64 →
      (ptsTo q .full bs496 ∗ ptsToU64 (q + 496#64) .full s.uc.epoch ∗ H496) ⊢
        (PolyEncoderOwn m.Block q .full s.sending_hdr ∗
         UnchunkedHeaderSentOwn m.Block (q + 0x190#64) .full s.uc) := fun q hq => by
    dsimp only [UnchunkedHeaderSentOwn]
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left
      (add_ofNat_bound (ptr := q) (n1 := 0x190) (n2 := 0x68) (by omega)) Entails.rfl))
    have h496p := h496_rec q (by omega)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h496p ⊢
    sep_rw [h496p]; sep_perm
  have hbuild_ks : ∀ tail : List (BitVec 8), tail.length = 928 - (8 + 504) →
      (ptsToU64 outPtr .full 3#64 ∗
        (ptsTo (outPtr + 8#64) .full (bs496 ++ leBytes64 s.uc.epoch) ∗ H496) ∗
        ptsTo (outPtr + BitVec.ofNat 64 (8 + 504)) .full tail) ⊢
      StatesOwn m.Block outPtr .full (.keysSampled s) := fun tail htail => by
    dsimp only [StatesOwn]
    refine Entails.trans ?_ (sepExists_intro _ tail)
    refine pure_sepConj_intro_left ⟨by omega, htail⟩ ?_
    have h512 : BitVec.ofNat 64 (8 + 504) = 0x200#64 := by decide
    rw [h512, ptsTo_append (by simp [hbs496_len])]
    have h496_bv : BitVec.ofNat 64 bs496.length = 496#64 := by rw [hbs496_len]
    rw [h496_bv]
    have hrec := hrec_ks (outPtr + 8#64)
      (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 504) (by omega))
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrec ⊢
    sep_rw [hrec]; sep_cancel
  ir_statesRecv_dispatch deps, contracts, pl, 1, 301#64
  ir_sep_apply (ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes)
  ir_sep_rw [messageOwn_eq_split msgPtr dqMsg msg]; ir_pure_left _
  -- `blk 41`: step directly against flat `bs496`
  ir_enter; ir_steps_all
  have hord := rustOrd64_eval msg.epoch s.uc.epoch
  simp only [AtomSep.logicalPState, hord]
  by_cases heq : msg.epoch = s.uc.epoch
  · have hcmp_eq :
        (if msg.epoch.toNat < s.uc.epoch.toNat then 255#32
         else if msg.epoch = s.uc.epoch then 0#32 else 1#32) = 0#32 := by rw [heq]; simp
    rw [hcmp_eq]
    refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    by_cases hct1 : ∃ c : CryptoVerification.LibsignalSpqrV1.Chunk, msg.payload = .ct1 c
    · rcases hct1 with ⟨c, hpay⟩
      rw [hpay]; dsimp only [MessagePayloadOwn]
      ir_exists p0; ir_exists p1; ir_pure_left ⟨hp0, hp1⟩
      ir_enter; ir_steps
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
      have hlt_f : ¬ (msg.epoch < s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
      have hrecv_unfold : States.recv K (.keysSampled s) msg =
          (do let s' ← CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic
                (s.recv_ct1_chunk msg.epoch c)
              .ok { key := none, state := .headerSent s' }) := by
        unfold States.recv
        dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.epoch]
        simp only [hgt_f, hlt_f, hpay, ↓reduceIte]
      rw [hrecv_unfold] at hnp ⊢
      cases hres : s.recv_ct1_chunk msg.epoch c with
      | error err =>
        simp [hres, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic,
          CryptoVerification.LibsignalSpqrV1.StatesResult.isPanic,
          CryptoVerification.LibsignalSpqrV1.StatesError.isPanic, Bind.bind, Except.bind] at hnp
      | ok res =>
        simp only [CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic, Bind.bind, Except.bind]
        exact VDec.IR.IRReaches.conseq
          (by simp only [BitVec.ofInt_ofNat, BitVec.ofNat_eq_ofNat]; sep_cancel)
          (keysSampled_blk97_ct1 deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
            s msg c res physAvail slotsAvail bs496 tail416 p0 p1 H496 hout_bnd hmsg_bnd hphys
            hslots hbs496_len htail416 hp0 hp1 hpay hres hrec_ks)
    · have hne_ct1 : ∀ c, msg.payload ≠ .ct1 c := fun c h => hct1 ⟨c, h⟩
      ir_sep_apply (messageOwn_of_split msgPtr dqMsg msg hmsg_bnd)
      ir_sep_apply (messageOwn_open_tag_ne msgPtr dqMsg msg (· ≠ 5#8)
        (by cases h : msg.payload <;> simp_all))
      ir_exists tag; ir_exists Rmsg; ir_pure_left ⟨htag5, hclose_msg⟩
      ir_enter; ir_steps
      have hne5 := subPState_u8_ne_true tag 5#8 htag5
      simp only [BitVec.reduceZeroExtend] at hne5
      refine ⟨fun _ => ?_, fun h => absurd hne5 (by rw [h]; decide)⟩
      ir_sep_apply hclose_msg
      have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
      have hlt_f : ¬ (msg.epoch < s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
      have hrecv_same : States.recv K (.keysSampled s) msg =
          .ok { key := none, state := .keysSampled s } := by
        cases h : msg.payload <;>
          simp_all [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.epoch]
      exact VDec.IR.IRReaches.conseq
        (by simp only [BitVec.ofInt_ofNat, BitVec.ofNat_eq_ofNat]; sep_cancel)
        (sendEk1_unchanged_ok deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
          (.keysSampled s) s.uc.epoch 3#64 msg physAvail slotsAvail bs496 tail416 H496 101
          (.inl ⟨rfl, rfl⟩) hout_bnd hbs496_len htail416 hbuild_ks hrecv_same)
  · by_cases hlt : msg.epoch < s.uc.epoch
    · have hlt_n : msg.epoch.toNat < s.uc.epoch.toNat := by simpa [BitVec.lt_def] using hlt
      simp only [hlt_n, ↓reduceIte]
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      ir_sep_apply (messageOwn_of_split msgPtr dqMsg msg hmsg_bnd)
      ir_enter; ir_steps
      refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by simp only [GT.gt, BitVec.lt_def] at hlt ⊢; omega
      have hrecv_same : States.recv K (.keysSampled s) msg =
          .ok { key := none, state := .keysSampled s } := by
        simp [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.epoch,
          hgt_f, hlt]
      exact VDec.IR.IRReaches.conseq
        (by simp only [BitVec.ofInt_ofNat, BitVec.ofNat_eq_ofNat]; sep_cancel)
        (sendEk1_unchanged_ok deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
          (.keysSampled s) s.uc.epoch 3#64 msg physAvail slotsAvail bs496 tail416 H496 101
          (.inl ⟨rfl, rfl⟩) hout_bnd hbs496_len htail416 hbuild_ks hrecv_same)
    · have hgt : msg.epoch > s.uc.epoch := by
        simp only [GT.gt, BitVec.lt_def] at hlt ⊢
        have hne : msg.epoch.toNat ≠ s.uc.epoch.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
        omega
      have hlt_n : ¬ (msg.epoch.toNat < s.uc.epoch.toNat) := by simpa [BitVec.lt_def] using hlt
      simp only [hlt_n, heq, ↓reduceIte]
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      ir_sep_apply (messageOwn_of_split msgPtr dqMsg msg hmsg_bnd)
      ir_enter; ir_steps
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      let sDrop : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received
          spqrPolyApi (spqrAuthApi F) :=
        { sending_ek := s.sending_hdr
          uc := { auth := s.uc.auth, dk := s.uc.ek, ct1 := s.uc.dk, epoch := s.uc.epoch } }
      have hpack_drop :
          (ptsTo (selfPtr + 8#64) .full bs496 ∗ ptsToU64 (selfPtr + 504#64) .full s.uc.epoch ∗ H496) ⊢
            ChunkedCt1ReceivedOwn m.Block (selfPtr + 8#64) .full sDrop := by
        dsimp only [ChunkedCt1ReceivedOwn, UnchunkedEkSentCt1ReceivedOwn, sDrop]
        refine pure_sepConj_intro_left
          (add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 504) (by omega)) ?_
        refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left
          (add_ofNat_bound (ptr := selfPtr + 8#64) (n1 := 0x190) (n2 := 0x68)
            (by rw [BitVec.toNat_add]; simp only [BitVec.toNat_ofNat]; omega)) Entails.rfl))
        have h496p := h496_rec (selfPtr + 8#64)
          (add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 496) (by omega))
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at h496p ⊢
        sep_rw [h496p]; sep_perm
      ir_sep_apply hpack_drop
      have hrecv_err : States.recv K (.keysSampled s) msg =
          .error (.err (.epochOutOfRange msg.epoch)) := by
        simp [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysSampled.epoch, hgt]
      exact VDec.IR.IRReaches.conseq
        (by simp only [BitVec.ofInt_ofNat, BitVec.ofNat_eq_ofNat]; sep_cancel)
        (sendEk1_blk43_err deps contracts ab outPtr selfPtr msgPtr dqMsg dqLog logVal
          (.keysSampled s) sDrop msg physAvail slotsAvail 3#64 tail416 hout_bnd hself_bnd htail416
          hrecv_err _ _ _ _ _ (by simp))

/-! ## 3. Arm 3 (`Ct1Received`, tag `5`, `blk 25`) -/

/-- Arm 3 (`Ct1Received`): `States::recv` via VDec (`blk 25`). -/
theorem arm_ct1Received_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (_hwf : StatesWf (.ct1Received s)) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.ct1Received s) msg
        (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail
        (statesRecvPhysNeed deps contracts (.ct1Received s))
        (statesRecvSlotsNeed deps contracts (.ct1Received s))
        (statesRecvStackNeed deps contracts)) := by
  refine statesRecv_lift_spec deps contracts hctx hpl _ rfl (fun _ => rfl) (fun _ _ => rfl) ?_
  intro ab x0 x1 x2 v2 v3 hab
  dsimp only [statesRecvSpec]
  ir_pure_left ⟨hx0, hx1, hx2, hout_nn, hout_al, hout_bnd, hself_nn, hself_al, hself_bnd,
    hmsg_nn, hmsg_al, hmsg_bnd, hnp, hphys, hslots⟩
  subst x0 x1 x2
  dsimp only [StatesOwn, ChunkedCt1ReceivedOwn, UnchunkedEkSentCt1ReceivedOwn]
  ir_exists tail416; ir_pure_left ⟨_, htail416⟩; ir_pure_left _; ir_pure_left _
  have hopen496 := relocatable_chunkedCt1Received_prefix m.Block s (selfPtr + 8#64)
    (add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 496) (by omega))
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hopen496 ⊢
  ir_sep_apply hopen496
  ir_exists bs496; ir_exists H496; ir_pure_left ⟨hbs496_len, h496_rec⟩
  have hrec_ct1 : ∀ q : BitVec 64, q.toNat + 504 ≤ 2 ^ 64 →
      (ptsTo q .full bs496 ∗ ptsToU64 (q + 496#64) .full s.uc.epoch ∗ H496) ⊢
        ChunkedCt1ReceivedOwn m.Block q .full s := fun q hq => by
    dsimp only [ChunkedCt1ReceivedOwn, UnchunkedEkSentCt1ReceivedOwn]
    refine pure_sepConj_intro_left hq ?_
    refine Entails.trans ?_ (sepConj_mono_right _ (pure_sepConj_intro_left
      (add_ofNat_bound (ptr := q) (n1 := 0x190) (n2 := 0x68) (by omega)) Entails.rfl))
    have h496p := h496_rec q (by omega)
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at h496p ⊢
    sep_rw [h496p]; sep_perm
  have hbuild_ct1 : ∀ tail : List (BitVec 8), tail.length = 928 - (8 + 504) →
      (ptsToU64 outPtr .full 5#64 ∗
        (ptsTo (outPtr + 8#64) .full (bs496 ++ leBytes64 s.uc.epoch) ∗ H496) ∗
        ptsTo (outPtr + BitVec.ofNat 64 (8 + 504)) .full tail) ⊢
      StatesOwn m.Block outPtr .full (.ct1Received s) := fun tail htail => by
    dsimp only [StatesOwn]
    refine Entails.trans ?_ (sepExists_intro _ tail)
    refine pure_sepConj_intro_left ⟨by omega, htail⟩ ?_
    have h512 : BitVec.ofNat 64 (8 + 504) = 0x200#64 := by decide
    rw [h512, ptsTo_append (by simp [hbs496_len])]
    have h496_bv : BitVec.ofNat 64 bs496.length = 496#64 := by rw [hbs496_len]
    rw [h496_bv]
    sep_rw [hrec_ct1 (outPtr + 8#64)
      (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 504) (by omega))]
    sep_cancel
  ir_statesRecv_dispatch deps, contracts, pl, 3, 192#64
  ir_sep_apply (ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes)
  ir_sep_rw [messageOwn_eq_split msgPtr dqMsg msg]; ir_pure_left _
  -- `blk 25`: step directly against flat `bs496`
  ir_enter; ir_steps_all
  have hord := rustOrd64_eval msg.epoch s.uc.epoch
  simp only [AtomSep.logicalPState, hord]
  by_cases heq : msg.epoch = s.uc.epoch
  · have hcmp_eq :
        (if msg.epoch.toNat < s.uc.epoch.toNat then 255#32
         else if msg.epoch = s.uc.epoch then 0#32 else 1#32) = 0#32 := by rw [heq]; simp
    rw [hcmp_eq]
    refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
    by_cases hct2 : ∃ c : CryptoVerification.LibsignalSpqrV1.Chunk, msg.payload = .ct2 c
    · rcases hct2 with ⟨c, hpay⟩
      rw [hpay]; dsimp only [MessagePayloadOwn]
      ir_exists p0; ir_exists p1; ir_pure_left ⟨hp0, hp1⟩
      ir_enter; ir_steps
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
      have hlt_f : ¬ (msg.epoch < s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
      have hrecv_unfold : States.recv K (.ct1Received s) msg =
          (do let s' ← CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic
                (s.recv_ct2_chunk msg.epoch c)
              .ok { key := none, state := .ekSentCt1Received s' }) := by
        unfold States.recv
        dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.epoch]
        simp only [hgt_f, hlt_f, hpay, ↓reduceIte]
      rw [hrecv_unfold] at hnp ⊢
      cases hres : s.recv_ct2_chunk msg.epoch c with
      | error err =>
        simp [hres, CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic,
          CryptoVerification.LibsignalSpqrV1.StatesResult.isPanic,
          CryptoVerification.LibsignalSpqrV1.StatesError.isPanic, Bind.bind, Except.bind] at hnp
      | ok res =>
        simp only [CryptoVerification.LibsignalSpqrV1.StatesResult.ofPanic, Bind.bind, Except.bind]
        ir_open_log_filter deps, contracts, pl, dqLog, logVal, hlog_le
        ir_enter; ir_steps
        refine ⟨fun _ => ?_, fun h => absurd (logFilterOff_ls2 hlog_le) (by rw [h]; decide)⟩
        ir_enter
        ir_alloca_split (ab 0 + 432#64) [464, 504, 376, 504, 392]
        ir_steps
        simp only [AtomSep.Pure.word128OfBytesLE_leBytes128]
        have hlo := ptsTo_join_cells448_lo (ab 0 + 1776#64) bs496 (by omega)
        have hhi := ptsTo_join_cells448_hi (ab 0 + 1776#64) bs496 (by omega)
        have h48 := ptsTo_join_cells48_tail (ab 0 + 1776#64) bs496 (by omega)
        have hjn1 := ptsTo_join_take_drop (ab 0 + 1776#64) bs496 (n := 192) (m := 256) (by omega)
        have hjn2 := ptsTo_join_take_drop (ab 0 + 1776#64) bs496 (n := 448) (m := 48) (by omega)
        rw [List.take_of_length_le (by omega : bs496.length ≤ 448 + 48)] at hjn2
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hlo hhi h48 hjn1 hjn2
        simp only [BitVec.ofInt_ofNat, BitVec.add_assoc, BitVec.reduceAdd]
        ir_sep_rw [hlo, hhi, hjn1, h48, hjn2]
        have hpack_1776 := hrec_ct1 (ab 0 + 1776#64) (hab_ab_bnd hab 1776 504 (by omega))
        simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_1776
        ir_sep_apply hpack_1776
        ir_call (abiCallSpec 4 0 (ct1RecvRecvCt2ChunkSpec F m.Heap m.Block
          (ab 0 + 896#64) (ab 0 + 1776#64) (msgPtr + 10#64) dqMsg s msg.epoch c res
          physAvail slotsAvail contracts.ct1RecvPN contracts.ct1RecvSlN contracts.ct1RecvSN))
        rotate_left 1
        · exact ⟨ab 0 + 896#64, ab 0 + 1776#64, msgPtr + 10#64, dqMsg, s, msg.epoch, c, res,
            physAvail, slotsAvail, rfl⟩
        · simp only [statesRecvPhysNeed, statesRecvSlotsNeed] at hphys hslots
          exact ⟨rfl, rfl, rfl, rfl, hres,
            hab_ab_al8 hab 896 (by decide) (by omega), hab_ab_bnd hab 896 0x1f8 (by omega),
            hab_ab_al8 hab 1776 (by decide) (by omega), hab_ab_bnd hab 1776 0x1f8 (by omega),
            add_ofNat_bound (ptr := msgPtr) (n1 := 10) (n2 := 34) (by omega), hphys, hslots⟩
        ir_exists physAfter; ir_exists slotsAfter; ir_pure_left ⟨hpa, hsa, _⟩
        have hopen504 := relocatable_chunkedEkSentCt1Own m.Block res (ab 0 + 896#64)
          (hab_ab_bnd hab 896 504 (by omega))
        dsimp only at hopen504
        ir_sep_apply hopen504
        ir_exists bs504; ir_exists H504; ir_pure_left ⟨hbs504_len, h504_rec⟩
        ir_steps_all
        ir_alloca_reclaim selfPtr 928 [8, 496, 8, 416]
        ir_alloca_reclaim (ab 0 + 896#64) 3168 [504, 376, 504, 392, 16, 1376]
        ir_alloca_split (ab 0 + 432#64) [16, 32, 8, 8, 376, 8]
        ir_materialize_uninit (ab 0 + 432#64) b432 hb432
        ir_materialize_uninit (ab 0 + 448#64) b448 hb448
        ir_materialize_uninit (ab 0 + 480#64) b480 hb480
        ir_materialize_uninit (ab 0 + 496#64) b496 hb496
        ir_sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 480#64) b480 hb480]
        ir_sep_apply (messageOwn_close_chunk msgPtr dqMsg msg 6#8 c p0 p1 hmsg_bnd hp0 hp1
          (.inr (.inr (.inr (.inr ⟨hpay, rfl⟩)))))
        ir_sep_apply (logFilterOff_repack pl dqLog logVal hlog_le)
        refine VDec.IR.IRReaches.conseq ?_
          (epilogue_163_finish_ok deps contracts ab hab
            (word64OfBytesLE bs504 456) (word64OfBytesLE bs504 72)
            (word64OfBytesLE bs504 448) (word64OfBytesLE bs504 8) (word64OfBytesLE b480 0)
            (b880 := leBytes128 (word128OfBytesLE bs504 480))
            (.ct1Received s) (.ok { key := none, state := .ekSentCt1Received res })
            H504 (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal)
            physAvail slotsAvail physAfter slotsAfter hout_bnd hb432 hb448 hb496 (by simp)
            (by simp only [statesRecvPhysNeed]; omega)
            (by simp only [statesRecvSlotsNeed]; omega) ?_)
        · simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]; sep_cancel
        · have hpref := epilogueStateBytes_take512_off 6#64 (word64OfBytesLE b480 0)
            bs504 b448 b496 0 (by omega)
          rw [List.drop_zero, List.take_of_length_le (by omega : bs504.length ≤ 504)] at hpref
          refine pack_epilogue_result_none m.Block outPtr 6#64 504 (.ekSentCt1Received res) _ bs504
            b432 H504 (word64OfBytesLE bs504 472) hout_bnd
            (epilogueStateBytes_length hb448 hb496 (by simp)) (by omega) hbs504_len hb432
            (by simpa only [epilogueSliceBytes, BitVec.reduceZeroExtend, Nat.zero_add] using hpref)
            fun tail htail => ?_
          dsimp only [StatesOwn]
          refine Entails.trans ?_ (sepExists_intro _ tail)
          refine pure_sepConj_intro_left ⟨by omega, htail⟩ ?_
          have h512 : BitVec.ofNat 64 (8 + 504) = 0x200#64 := by decide
          rw [h512]
          sep_rw [h504_rec (outPtr + 8#64)
            (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 504) (by omega))]
          sep_cancel
    · have hne_ct2 : ∀ c, msg.payload ≠ .ct2 c := fun c h => hct2 ⟨c, h⟩
      ir_sep_apply (messageOwn_of_split msgPtr dqMsg msg hmsg_bnd)
      ir_sep_apply (messageOwn_open_tag_ne msgPtr dqMsg msg (· ≠ 6#8)
        (by cases h : msg.payload <;> simp_all))
      ir_exists tag; ir_exists Rmsg; ir_pure_left ⟨htag6, hclose_msg⟩
      ir_enter; ir_steps
      have hne6 := subPState_u8_ne_true tag 6#8 htag6
      simp only [BitVec.reduceZeroExtend] at hne6
      refine ⟨fun _ => ?_, fun h => absurd hne6 (by rw [h]; decide)⟩
      ir_sep_apply hclose_msg
      have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
      have hlt_f : ¬ (msg.epoch < s.uc.epoch) := by rw [heq]; exact BitVec.lt_irrefl _
      have hrecv_same : States.recv K (.ct1Received s) msg =
          .ok { key := none, state := .ct1Received s } := by
        cases h : msg.payload <;>
          simp_all [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.epoch]
      exact VDec.IR.IRReaches.conseq
        (by simp only [BitVec.ofInt_ofNat, BitVec.ofNat_eq_ofNat]; sep_cancel)
        (sendEk1_unchanged_ok deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
          (.ct1Received s) s.uc.epoch 5#64 msg physAvail slotsAvail bs496 tail416 H496 92
          (.inr ⟨rfl, rfl⟩) hout_bnd hbs496_len htail416 hbuild_ct1 hrecv_same)
  · by_cases hlt : msg.epoch < s.uc.epoch
    · have hlt_n : msg.epoch.toNat < s.uc.epoch.toNat := by simpa [BitVec.lt_def] using hlt
      simp only [hlt_n, ↓reduceIte]
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      ir_sep_apply (messageOwn_of_split msgPtr dqMsg msg hmsg_bnd)
      ir_enter; ir_steps
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      ir_enter; ir_steps
      have hgt_f : ¬ (msg.epoch > s.uc.epoch) := by simp only [GT.gt, BitVec.lt_def] at hlt ⊢; omega
      have hrecv_same : States.recv K (.ct1Received s) msg =
          .ok { key := none, state := .ct1Received s } := by
        simp [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.epoch,
          hgt_f, hlt]
      exact VDec.IR.IRReaches.conseq
        (by simp only [BitVec.ofInt_ofNat, BitVec.ofNat_eq_ofNat]; sep_cancel)
        (sendEk1_unchanged_ok deps contracts ab hab outPtr selfPtr msgPtr dqMsg dqLog logVal
          (.ct1Received s) s.uc.epoch 5#64 msg physAvail slotsAvail bs496 tail416 H496 92
          (.inr ⟨rfl, rfl⟩) hout_bnd hbs496_len htail416 hbuild_ct1 hrecv_same)
    · have hgt : msg.epoch > s.uc.epoch := by
        simp only [GT.gt, BitVec.lt_def] at hlt ⊢
        have hne : msg.epoch.toNat ≠ s.uc.epoch.toNat := fun h => heq (BitVec.eq_of_toNat_eq h)
        omega
      have hlt_n : ¬ (msg.epoch.toNat < s.uc.epoch.toNat) := by simpa [BitVec.lt_def] using hlt
      simp only [hlt_n, heq, ↓reduceIte]
      refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
      ir_sep_apply (messageOwn_of_split msgPtr dqMsg msg hmsg_bnd)
      ir_enter; ir_steps
      refine ⟨fun _ => ?_, fun h => absurd h (by decide)⟩
      have hpack_self := hrec_ct1 (selfPtr + 8#64)
        (add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 504) (by omega))
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hpack_self
      ir_sep_apply hpack_self
      have hrecv_err : States.recv K (.ct1Received s) msg =
          .error (.err (.epochOutOfRange msg.epoch)) := by
        simp [States.recv, CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.Ct1Received.epoch, hgt]
      exact VDec.IR.IRReaches.conseq
        (by simp only [BitVec.ofInt_ofNat, BitVec.ofNat_eq_ofNat]; sep_cancel)
        (sendEk1_blk43_err deps contracts ab outPtr selfPtr msgPtr dqMsg dqLog logVal
          (.ct1Received s) s msg physAvail slotsAvail 5#64 tail416 hout_bnd hself_bnd htail416
          hrecv_err _ _ _ _ _ (by simp))

end LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmsSendEk1
