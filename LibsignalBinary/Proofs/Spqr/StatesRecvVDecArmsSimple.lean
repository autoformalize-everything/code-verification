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
# SPQR v1.6.0 `States::recv` Simple Arms (VDec) (`StatesRecvVDecArmsSimple`)

Proves `AbiCallOk` for `KeysUnsampled` (`arm_keysUnsampled_ok`) and
`HeaderReceived` (`arm_headerReceived_ok`) via `ProofLib.VDec`
(`GeneratedLean.VDec.SpqrStatesRecvDecomp`) in [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmsSimple

open Arm64 (leBytes64 leBytes128 word64OfBytesLE word128OfBytesLE)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Dfrac Entails
  emp ptsTo ptsToU64 ptsToUninit
  sepConj_mono sepConj_mono_left sepConj_mono_right
  sepExists_intro sepExists_elim pure_sepConj_intro_left pure_sepConj_elim_left
  bupd_intro
)
open AtomSep.ObjLink (LinkPlacement)
open VDec.IR (IRReaches)
open VDec.Lift (abiCallSpec)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoGames.LibsignalSession (ShaCompress)
open CryptoVerification.LibsignalSpqrV1 (
  Epoch States Message MlKem spqrPolyApi spqrAuthApi
)
open GeneratedLean.VDec.SpqrStatesRecvDecomp (
  spqrStatesRecvMachCFG spqrStatesRecvIR
)
open LibsignalBinary.Proofs.Spqr.Defs (
  vecNoneNicheWord SpqrByteVecOwn AuthenticatorOwn MessageOwn PolyDecoderOwn
  SortedSetSliceOwn
)
open LibsignalBinary.Proofs.Spqr.StatesRecvArmHelpers (
  statesRecvStackNeed statesRecvPhysNeed statesRecvSlotsNeed
)
open LibsignalBinary.Proofs.Spqr.RelocOwn (
  add_ofNat_bound relocatable_polyDecoderOwn
)
open LibsignalBinary.Proofs.Spqr.StatesDefs (
  UnchunkedKeysUnsampledOwn UnchunkedHeaderReceivedOwn StatesOwn dropGlueSpec
)
open LibsignalBinary.Proofs.Spqr.StatesRecvDefs (
  statesRecvAtom OptEpochSecretOwn StatesRecvResultOwn statesRecvSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvPlacement (
  SpqrRecvPlacement SpqrRecvCodeCtx StatesWf LogFilterOff statesRecvJtAtom
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDeps (
  SpqrRecvDeps freeBlockNoRefundSpec
)
open LibsignalBinary.Proofs.Spqr.ChunkedRecvDefs (SpqrChunkedRecvContracts)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecBase (
  statesRecvCalleeEnv ByteVecTail hab_4064_bnd
  spqrByteVecOwn_unpack spqrByteVecOwn_pack byteVecTail_zero byteVecTail_reclaim
  cap_eq_zero_of_bv statesRecvResultOwn_err_epochOutOfRange
  epilogueStateBytes epilogueStateBytes_length
  ptsTo_discarded_elim ptsTo_bytes8_eq_u64
  MessagePayloadOwn messageOwn_eq_split messageOwn_of_split
  ir_reloc_open
)
open LibsignalBinary.Proofs.Spqr.StatesRecvVDecHelpers3 (
  statesRecv_lift_spec statesRecvTailPost statesRecvIrPost
  epilogue_163_finish_ok pack_epilogue_result_none
  epilogueSliceBytes epilogueStateBytes_take64_direct epilogueStateBytes_take488_off
)

/-! ## 1. Arm 0: `KeysUnsampled` (`blk 1..5, 68`) -/

theorem arm_keysUnsampled_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (_hwf : StatesWf (.keysUnsampled s)) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.keysUnsampled s) msg
        (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail
        (statesRecvPhysNeed deps contracts (.keysUnsampled s))
        (statesRecvSlotsNeed deps contracts (.keysUnsampled s))
        (statesRecvStackNeed deps contracts)) := by
  refine statesRecv_lift_spec deps contracts hctx hpl _ rfl (fun _ => rfl) (fun _ _ => rfl) ?_
  intro ab x0 x1 x2 v2 v3 hab
  dsimp only [statesRecvSpec]
  ir_pure_left ⟨hx0, hx1, hx2, hout_nn, hout_al, hout_bnd, hself_nn, hself_al, hself_bnd,
    hmsg_nn, hmsg_al, hmsg_bnd, _, hphys, hslots⟩
  subst x0 x1 x2
  have hab_bnd := hab_4064_bnd hab
  dsimp only [StatesOwn, UnchunkedKeysUnsampledOwn, AuthenticatorOwn]
  ir_sep_rw [messageOwn_eq_split msgPtr dqMsg msg]
  ir_exists tail864; ir_pure_left ⟨_, htail864⟩
  ir_pure_left _; ir_pure_left _; ir_pure_left _
  ir_open_inv (spqrByteVecOwn_unpack m.Block (selfPtr + 8#64) s.uc.auth.rootKey)
    as [rkCap, rkPtr, hrk_bnd, hrk_le, hrk_cap, hrk_nn, hrk_buf]
  ir_open_inv (spqrByteVecOwn_unpack m.Block (selfPtr + 8#64 + 24#64) s.uc.auth.macKey)
    as [mkCap, mkPtr, hmk_bnd, hmk_le, hmk_cap, hmk_nn, hmk_buf]
  ir_statesRecv_dispatch deps, contracts, pl, 0, 0#64
  ir_enter; ir_steps
  ir_branch_bv hle
  · -- `msg.epoch ≤ s.uc.epoch`: `blk 68 → 163`
    have hrecv : States.recv K (.keysUnsampled s) msg =
        .ok { key := none, state := .keysUnsampled s } := by
      unfold States.recv
      dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.epoch]
      exact ite_eq_right_iff.mpr fun hgt => by
        simp only [BitVec.lt_def] at hgt; simp only [decide_eq_true_eq] at hle; omega
    rw [hrecv]
    have hmk16 :
        (ptsToU64 (selfPtr + 8#64 + 24#64 + 8#64) .full mkPtr ∗
          ptsToU64 (selfPtr + 8#64 + 24#64 + 16#64) .full
            (BitVec.ofNat 64 s.uc.auth.macKey.length)) =
          ptsTo (selfPtr + 0x28#64) .full
            (leBytes64 mkPtr ++ leBytes64 (BitVec.ofNat 64 s.uc.auth.macKey.length)) := by
      simp only [BitVec.add_assoc, BitVec.reduceAdd]
      exact StatesRecvVDecBase.ptsTo_join_u64 selfPtr mkPtr (by decide) (by simp)
    ir_sep_rw [hmk16]
    ir_enter; ir_steps; ir_undefs
    ir_alloca_split (ab 0) [400, 8, 8, 8]
    ir_alloca_split (ab 0 + 432#64) [464, 3168]
    ir_prep_epilogue464 ab, b432, hb432, b448, hb448, b480, hb480, b496, hb496, b880, hb880
    ir_materialize_uninit (ab 0 + 400#64) b400 hb400
    ir_materialize_uninit (ab 0 + 408#64) b408 hb408
    ir_materialize_uninit (ab 0 + 416#64) b416 hb416
    ir_sep_rw [ptsTo_bytes8_eq_u64 (ab 0 + 400#64) b400 hb400,
      ptsTo_bytes8_eq_u64 (ab 0 + 408#64) b408 hb408,
      ptsTo_bytes8_eq_u64 (ab 0 + 416#64) b416 hb416]
    ir_alloca_reclaim selfPtr 928 [8, 8, 8, 8, 8, 16, 8, 864]
    ir_sep_apply (messageOwn_of_split msgPtr dqMsg msg hmsg_bnd)
    ir_sep_apply (ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes)
    let Hku : SepProp :=
      ptsTo rkPtr .full s.uc.auth.rootKey ∗
      ByteVecTail m.Block rkCap rkPtr s.uc.auth.rootKey.length ∗
      ptsTo mkPtr .full s.uc.auth.macKey ∗
      ByteVecTail m.Block mkCap mkPtr s.uc.auth.macKey.length
    refine VDec.IR.IRReaches.conseq ?_
      (epilogue_163_finish_ok deps contracts ab hab
        (word64OfBytesLE b400 0) (word64OfBytesLE b408 0) (word64OfBytesLE b416 0)
        rkPtr (word64OfBytesLE b480 0)
        (.keysUnsampled s) (.ok { key := none, state := .keysUnsampled s })
        Hku (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail physAvail slotsAvail hout_bnd hb432 hb448 hb496 hb880
        (Nat.sub_le _ _) (Nat.sub_le _ _) ?_)
    · simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, BitVec.ofInt_ofNat]
      dsimp only [Hku]; sep_cancel
    · refine pack_epilogue_result_none m.Block outPtr 2#64 56 (.keysUnsampled s) _
        (leBytes64 (BitVec.ofNat 64 rkCap) ++ leBytes64 rkPtr ++
          leBytes64 (BitVec.ofNat 64 s.uc.auth.rootKey.length) ++
          leBytes64 (BitVec.ofNat 64 mkCap) ++
          leBytes128 (word128OfBytesLE
            (leBytes64 mkPtr ++ leBytes64 (BitVec.ofNat 64 s.uc.auth.macKey.length)) 0) ++
          leBytes64 s.uc.epoch)
        b432 Hku _ hout_bnd (epilogueStateBytes_length hb448 hb496 hb880) (by omega)
        (by simp) hb432
        (by simpa only [BitVec.reduceZeroExtend] using epilogueStateBytes_take64_direct)
        fun tail htail => ?_
      dsimp only [StatesOwn, UnchunkedKeysUnsampledOwn, AuthenticatorOwn, Hku]
      refine Entails.trans ?_ (sepExists_intro _ tail)
      refine pure_sepConj_intro_left ⟨by omega, htail⟩ ?_
      have h64 : BitVec.ofNat 64 (8 + 56) = 64#64 := by decide
      rw [h64]
      have hmk_le128 : leBytes128 (word128OfBytesLE
          (leBytes64 mkPtr ++ leBytes64 (BitVec.ofNat 64 s.uc.auth.macKey.length)) 0) =
          leBytes64 mkPtr ++ leBytes64 (BitVec.ofNat 64 s.uc.auth.macKey.length) := by
        rw [AtomSep.Pure.leBytes128_word128OfBytesLE (by simp), List.drop_zero,
          List.take_of_length_le (by simp)]
      rw [hmk_le128]
      simp only [List.append_assoc]
      repeat rw [AtomSep.ptsTo_append (by simp)]
      simp only [AtomSep.Pure.leBytes64_length, BitVec.add_assoc, BitVec.reduceAdd]
      have hrk_pack := spqrByteVecOwn_pack m.Block (outPtr + 8#64) rkPtr rkCap s.uc.auth.rootKey
        (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 24) (by omega))
        hrk_le hrk_cap hrk_nn hrk_buf
      have hmk_pack := spqrByteVecOwn_pack m.Block (outPtr + 8#64 + 24#64) mkPtr mkCap
        s.uc.auth.macKey
        (by
          rw [BitVec.add_assoc, (by decide : (8#64 : BitVec 64) + 24#64 = 32#64)]
          exact add_ofNat_bound (ptr := outPtr) (n1 := 32) (n2 := 24) (by omega))
        hmk_le hmk_cap hmk_nn hmk_buf
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrk_pack hmk_pack
      refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
        (pure_sepConj_intro_left (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 56) (by omega))
          (sepConj_mono_left _ (pure_sepConj_intro_left
            (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 48) (by omega)) Entails.rfl)))))
      change _ ⊢ ptsToU64 outPtr .full 2#64 ∗ _
      sep_rw [hrk_pack, hmk_pack]; sep_cancel
  · -- `s.uc.epoch < msg.epoch`: `blk 2 → 3/4 → 5/166`
    have hrecv : States.recv K (.keysUnsampled s) msg =
        .error (.err (.epochOutOfRange msg.epoch)) := by
      unfold States.recv
      dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendEk.KeysUnsampled.epoch]
      exact ite_eq_left_iff.mpr fun hngt => by
        simp only [BitVec.lt_def] at hngt; simp only [decide_eq_false_iff_not] at hle; omega
    rw [hrecv]
    ir_enter
    ir_alloca_split outPtr [8, 1, 7, 8, 8, 928]
    ir_materialize_uninit (outPtr + 9#64) pad7 hpad7
    ir_materialize_uninit (outPtr + 24#64) pad8 hpad8
    ir_materialize_uninit (outPtr + 32#64) tail928 htail928
    ir_sep_apply (messageOwn_of_split msgPtr dqMsg msg hmsg_bnd)
    ir_sep_apply (ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes)
    ir_steps
    have herr_pack := statesRecvResultOwn_err_epochOutOfRange (F := F) m.Block outPtr msg.epoch
      pad7 pad8 tail928 hout_bnd hpad7 hpad8 htail928
    have h4 : BitVec.truncate 8 4#32 = 4#8 := by decide
    let resErr : CryptoVerification.LibsignalSpqrV1.StatesResult
        (CryptoVerification.LibsignalSpqrV1.V1Recv spqrPolyApi (spqrAuthApi F)) :=
      .error (.err (.epochOutOfRange msg.epoch))
    have hblk4 :
        IRReaches spqrStatesRecvIR (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs)
          ab (statesRecvIrPost deps contracts ab outPtr selfPtr (.keysUnsampled s) resErr
            (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal) physAvail slotsAvail)
          4 [.i64 (BitVec.ofNat 64 mkCap), .i64 mkPtr]
          (StatesRecvResultOwn (F := F) m.Block outPtr .full resErr ∗
            ptsToUninit selfPtr 928 ∗ MessageOwn msgPtr dqMsg msg ∗
            ptsTo mkPtr .full s.uc.auth.macKey ∗
            ByteVecTail m.Block mkCap mkPtr s.uc.auth.macKey.length ∗
            m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal ∗ ptsToUninit (ab 0) 4064)
          (tailPost := statesRecvTailPost deps contracts outPtr selfPtr (.keysUnsampled s) resErr
            (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal) physAvail slotsAvail) := by
      ir_enter
      ir_branch_bv hmk0
      · have hz : mkCap = 0 := cap_eq_zero_of_bv hmk_cap (beq_iff_eq.mp hmk0)
        subst hz
        ir_sep_apply (byteVecTail_zero (block := m.Block) (bufPtr := mkPtr) hmk_le)
        ir_enter
        refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ physAvail))
        refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ slotsAvail))
        refine Entails.trans ?_ (sepConj_mono_left _
          (pure_sepConj_intro_left ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩ Entails.rfl))
        sep_cancel
      · have hnz : mkCap ≠ 0 := fun h => by subst h; simp at hmk0
        ir_sep_apply (byteVecTail_reclaim m hnz hmk_le hmk_cap)
        ir_enter
        ir_call (abiCallSpec 3 0
          (freeBlockNoRefundSpec m.Heap m.Block mkPtr mkCap physAvail slotsAvail))
        rotate_left 1
        · exact ⟨mkPtr, mkCap, physAvail, slotsAvail, rfl⟩
        intro rv; dsimp only [VDec.Lift.abiCallPost, freeBlockNoRefundSpec]
        cases rv with
        | nil =>
          change (m.Heap physAvail slotsAvail ∗ _) ⊢ _
          refine Entails.trans ?_ (sepExists_intro _ physAvail)
          refine Entails.trans ?_ (sepExists_intro _ slotsAvail)
          refine Entails.trans ?_
            (pure_sepConj_intro_left ⟨Nat.sub_le _ _, Nat.sub_le _ _⟩ Entails.rfl)
          sep_cancel
        | cons _ _ => exact pure_sepConj_elim_left False.elim
    rw [h4]; dsimp only [vecNoneNicheWord] at herr_pack
    ir_branch_bv hrk0
    · have hz : rkCap = 0 := cap_eq_zero_of_bv hrk_cap (beq_iff_eq.mp hrk0)
      subst hz
      ir_alloca_reclaim (ab 0) 4064 [424, 8, 3632]
      ir_alloca_reclaim selfPtr 928 [8, 8, 8, 8, 8, 8, 8, 8, 864]
      ir_sep_apply herr_pack
      ir_sep_apply (byteVecTail_zero (block := m.Block) (bufPtr := rkPtr) hrk_le)
      exact VDec.IR.IRReaches.conseq (by sep_cancel) hblk4
    · have hnz : rkCap ≠ 0 := fun h => by subst h; simp at hrk0
      ir_sep_apply (byteVecTail_reclaim m hnz hrk_le hrk_cap)
      ir_enter; ir_steps
      ir_call (abiCallSpec 3 0
        (freeBlockNoRefundSpec m.Heap m.Block rkPtr rkCap physAvail slotsAvail))
      rotate_left 1
      · exact ⟨rkPtr, rkCap, physAvail, slotsAvail, rfl⟩
      ir_steps
      ir_alloca_reclaim (ab 0) 4064 [424, 8, 3632]
      ir_alloca_reclaim selfPtr 928 [8, 8, 8, 8, 8, 8, 8, 8, 864]
      ir_sep_apply herr_pack
      exact VDec.IR.IRReaches.conseq (by sep_cancel) hblk4

/-! ## 2. Arm 6: `HeaderReceived` (`blk 51..58, 69, 70`) -/

private theorem join_hdr80_dec (p : BitVec 64)
    (w0 w1 w2 w3 w4 w5 w6 w7 w8 w9 : BitVec 64) (decBs : List (BitVec 8))
    (hdec : decBs.length = 400) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsToU64 (p + 16#64) .full w2 ∗
      ptsToU64 (p + 24#64) .full w3 ∗ ptsToU64 (p + 32#64) .full w4 ∗
      ptsToU64 (p + 40#64) .full w5 ∗ ptsToU64 (p + 48#64) .full w6 ∗
      ptsToU64 (p + 56#64) .full w7 ∗ ptsToU64 (p + 64#64) .full w8 ∗
      ptsToU64 (p + 72#64) .full w9 ∗ ptsTo (p + 80#64) .full decBs) =
      ptsTo p .full
        (leBytes64 w0 ++ (leBytes64 w1 ++ (leBytes64 w2 ++ (leBytes64 w3 ++
          (leBytes64 w4 ++ (leBytes64 w5 ++ (leBytes64 w6 ++ (leBytes64 w7 ++
          (leBytes64 w8 ++ (leBytes64 w9 ++ decBs)))))))))) := by
  repeat rw [StatesRecvVDecBase.ptsTo_join_u64 p _ (by decide) (by simp [hdec])]
  rw [show ptsToU64 p .full w0 = ptsToU64 (p + 0#64) .full w0 by rw [BitVec.add_zero],
      StatesRecvVDecBase.ptsTo_join_u64 p w0 (by decide) (by simp [hdec]), BitVec.add_zero]

theorem arm_headerReceived_ok {F : ShaCompress} {K : MlKem}
    {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (deps : SpqrRecvDeps F K onExit pl ctx m)
    (contracts : SpqrChunkedRecvContracts F K onExit pl ctx m)
    (outPtr selfPtr msgPtr : BitVec 64) (dqMsg dqLog : Dfrac) (logVal : BitVec 64)
    (s : CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived
      spqrPolyApi (spqrAuthApi F))
    (msg : Message spqrPolyApi) (physAvail slotsAvail : Nat)
    (hctx : ctx ⊢ SpqrRecvCodeCtx pl)
    (hpl : SpqrRecvPlacement pl)
    (_hwf : StatesWf (.headerReceived s)) :
    AbiCallOk onExit (pl.atomAddr statesRecvAtom.id) ctx
      (statesRecvSpec F K m.Heap m.Block outPtr selfPtr msgPtr dqMsg (.headerReceived s) msg
        (LogFilterOff pl dqLog logVal) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail
        (statesRecvPhysNeed deps contracts (.headerReceived s))
        (statesRecvSlotsNeed deps contracts (.headerReceived s))
        (statesRecvStackNeed deps contracts)) := by
  refine statesRecv_lift_spec deps contracts hctx hpl _ rfl (fun _ => rfl) (fun _ _ => rfl) ?_
  intro ab x0 x1 x2 v2 v3 hab
  dsimp only [statesRecvSpec]
  ir_pure_left ⟨hx0, hx1, hx2, hout_nn, hout_al, hout_bnd, hself_nn, hself_al, hself_bnd,
    hmsg_nn, hmsg_al, hmsg_bnd, _, hphys, hslots⟩
  subst x0 x1 x2
  have hab_bnd := hab_4064_bnd hab
  dsimp only [StatesOwn, UnchunkedHeaderReceivedOwn, AuthenticatorOwn]
  ir_sep_rw [messageOwn_eq_split msgPtr dqMsg msg]
  ir_exists tail440; ir_pure_left ⟨_, htail440⟩
  ir_pure_left _; ir_pure_left _; ir_pure_left _
  ir_open_inv (spqrByteVecOwn_unpack m.Block (selfPtr + 8#64) s.uc.auth.rootKey)
    as [rkCap, rkPtr, hrk_bnd, hrk_le, hrk_cap, hrk_nn, hrk_buf]
  ir_open_inv (spqrByteVecOwn_unpack m.Block (selfPtr + 8#64 + 24#64) s.uc.auth.macKey)
    as [mkCap, mkPtr, hmk_bnd, hmk_le, hmk_cap, hmk_nn, hmk_buf]
  ir_open_inv (spqrByteVecOwn_unpack m.Block (selfPtr + 8#64 + 0x30#64) s.uc.hdr)
    as [hdrCap, hdrPtr, hhdr_bnd, hhdr_le, hhdr_cap, hhdr_nn, hhdr_buf]
  refine VDec.IR.IRReaches.conseq (by sep_perm : _ ⊢
    PolyDecoderOwn m.Block (selfPtr + 0x58#64) .full s.receiving_ek ∗ _) ?_
  refine ir_reloc_open (relocatable_polyDecoderOwn m.Block s.receiving_ek)
    (add_ofNat_bound (ptr := selfPtr) (n1 := 0x58) (n2 := 0x190) (by omega))
    fun decBs Hdec hdec_len hdec_rec => ?_
  let bs480Raw :=
    leBytes64 (BitVec.ofNat 64 rkCap) ++ (leBytes64 rkPtr ++
    (leBytes64 (BitVec.ofNat 64 s.uc.auth.rootKey.length) ++
    (leBytes64 (BitVec.ofNat 64 mkCap) ++ (leBytes64 mkPtr ++
    (leBytes64 (BitVec.ofNat 64 s.uc.auth.macKey.length) ++
    (leBytes64 (BitVec.ofNat 64 hdrCap) ++ (leBytes64 hdrPtr ++
    (leBytes64 (BitVec.ofNat 64 s.uc.hdr.length) ++ (leBytes64 s.uc.epoch ++ decBs)))))))))
  obtain ⟨bs480, hbs480_def⟩ : ∃ b : List (BitVec 8), b = bs480Raw := ⟨_, rfl⟩
  have hbs480_len : bs480.length = 480 := by simp [hbs480_def, bs480Raw, hdec_len]
  have hjoin_any : ∀ p : BitVec 64,
      (ptsToU64 p .full (BitVec.ofNat 64 rkCap) ∗ ptsToU64 (p + 8#64) .full rkPtr ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 s.uc.auth.rootKey.length) ∗
        ptsToU64 (p + 24#64) .full (BitVec.ofNat 64 mkCap) ∗
        ptsToU64 (p + 32#64) .full mkPtr ∗
        ptsToU64 (p + 40#64) .full (BitVec.ofNat 64 s.uc.auth.macKey.length) ∗
        ptsToU64 (p + 48#64) .full (BitVec.ofNat 64 hdrCap) ∗
        ptsToU64 (p + 56#64) .full hdrPtr ∗
        ptsToU64 (p + 64#64) .full (BitVec.ofNat 64 s.uc.hdr.length) ∗
        ptsToU64 (p + 72#64) .full s.uc.epoch ∗
        ptsTo (p + 80#64) .full decBs) = ptsTo p .full bs480 := fun p => by
    rw [hbs480_def]; exact join_hdr80_dec p _ _ _ _ _ _ _ _ _ _ decBs hdec_len
  have hjoin_self := hjoin_any (selfPtr + 8#64)
  simp only [BitVec.add_assoc, BitVec.reduceAdd] at hjoin_self
  simp only [BitVec.add_assoc]
  ir_sep_rw [hjoin_self]
  ir_statesRecv_dispatch deps, contracts, pl, 6, 379#64
  -- `blk 51`: `memcpy(ab 0 + 1776, selfPtr + 8, 480)`, then compare `msg.epoch ≤ s.uc.epoch`
  ir_enter
  ir_alloca_split (ab 0) [1776, 480, 1808]
  ir_call (abiCallSpec 3 1 (memcpyUninitSpec .full bs480)) with rvMc
  rotate_left 1
  · exact ⟨.full, bs480, rfl⟩
  · exact ⟨by simp [hbs480_len],
      add_ofNat_bound (ptr := ab 0) (n1 := 1776) (n2 := 480) (by omega),
      add_ofNat_bound (ptr := selfPtr) (n1 := 8) (n2 := 480) (by omega)⟩
  ir_pure_left _
  have hep_eq : word64OfBytesLE bs480 72 = s.uc.epoch := by
    rw [← VDec.IR.word64OfBytesLE_readSlice bs480 72]
    have htk : AtomSep.Pure.readSlice bs480 72 8 = leBytes64 s.uc.epoch := by
      rw [hbs480_def]; dsimp only [bs480Raw, AtomSep.Pure.readSlice]
      repeat rw [List.drop_append, AtomSep.Pure.leBytes64_length,
        List.drop_eq_nil_of_le (by omega), List.nil_append]
      exact List.take_left' (AtomSep.Pure.leBytes64_length _)
    rw [htk]; exact AtomSep.Pure.word64OfBytesLE_leBytes64 _
  ir_alloca_reclaim selfPtr 928 [8, 480, 440]
  ir_steps_all
  rw [hep_eq]
  ir_branch_bv hle
  · -- `msg.epoch ≤ s.uc.epoch`: `blk 69 → 70 → 163`
    have hrecv : States.recv K (.headerReceived s) msg =
        .ok { key := none, state := .headerReceived s } := by
      unfold States.recv
      dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.epoch]
      exact ite_eq_right_iff.mpr fun hgt => by
        simp only [BitVec.lt_def] at hgt; simp only [decide_eq_true_eq] at hle; omega
    rw [hrecv]
    ir_enter; ir_steps_all; ir_undefs; rename_i u69
    ir_enter; ir_steps_all
    ir_alloca_split (ab 0 + 432#64) [464, 880]
    ir_prep_epilogue464 ab, b432, hb432, b448, hb448, b480, hb480, b496, hb496, b880, hb880
    ir_alloca_reclaim (ab 0 + 896#64) 3168 [880, 480, 1808]
    ir_sep_apply (messageOwn_of_split msgPtr dqMsg msg hmsg_bnd)
    ir_sep_apply (ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes)
    let Hhr : SepProp :=
      Hdec ∗ ptsTo hdrPtr .full s.uc.hdr ∗ ByteVecTail m.Block hdrCap hdrPtr s.uc.hdr.length ∗
      ptsTo mkPtr .full s.uc.auth.macKey ∗
      ByteVecTail m.Block mkCap mkPtr s.uc.auth.macKey.length ∗
      ptsTo rkPtr .full s.uc.auth.rootKey ∗
      ByteVecTail m.Block rkCap rkPtr s.uc.auth.rootKey.length
    refine VDec.IR.IRReaches.conseq ?_
      (epilogue_163_finish_ok deps contracts ab hab
        (word64OfBytesLE bs480 456) s.uc.epoch
        (word64OfBytesLE bs480 448) (word64OfBytesLE bs480 8)
        (word64OfBytesLE b480 0)
        (.headerReceived s) (.ok { key := none, state := .headerReceived s })
        Hhr (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal)
        physAvail slotsAvail physAvail slotsAvail hout_bnd hb432 hb448 hb496 hb880
        (Nat.sub_le _ _) (Nat.sub_le _ _) ?_)
    · simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd, BitVec.ofInt_ofNat]
      dsimp only [Hhr]; sep_cancel
    · have hres :
          (ptsTo outPtr .full
              (epilogueSliceBytes u69 (BitVec.zeroExtend 64 8#32)
                (word64OfBytesLE bs480 464) (word64OfBytesLE bs480 472)
                (word64OfBytesLE bs480 456) (word64OfBytesLE bs480 448) (word64OfBytesLE b480 0)
                bs480 b448 b496 b880 0) ∗
            ptsTo (outPtr + 0x3a0#64) .full
              (leBytes64 18446744073709551615#64 ++
                (leBytes64 (word64OfBytesLE bs480 472) ++ b432)) ∗ Hhr) ⊢
          StatesRecvResultOwn (F := F) m.Block outPtr .full
            (.ok { key := none, state := .headerReceived s }) := by
        refine pack_epilogue_result_none m.Block outPtr 8#64 480 (.headerReceived s) _ bs480 b432
          Hhr (word64OfBytesLE bs480 472) hout_bnd
          (epilogueStateBytes_length hb448 hb496 hb880) (by omega) hbs480_len hb432 ?_ ?_
        · have htk := epilogueStateBytes_take488_off 8#64 u69 (word64OfBytesLE b480 0)
            bs480 b448 b496 b880 0 (by omega)
          simpa only [epilogueSliceBytes, Nat.zero_add, List.drop_zero,
            List.take_of_length_le (by omega : bs480.length ≤ 480),
            BitVec.reduceZeroExtend] using htk
        · intro tail htail
          dsimp only [StatesOwn, UnchunkedHeaderReceivedOwn, AuthenticatorOwn, Hhr]
          refine Entails.trans ?_ (sepExists_intro _ tail)
          refine pure_sepConj_intro_left ⟨by omega, htail⟩ ?_
          rw [← hjoin_any (outPtr + 8#64)]
          have hrk_p := spqrByteVecOwn_pack m.Block (outPtr + 8#64) rkPtr rkCap s.uc.auth.rootKey
            (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 24) (by omega))
            hrk_le hrk_cap hrk_nn hrk_buf
          have hmk_p := spqrByteVecOwn_pack m.Block (outPtr + 8#64 + 24#64) mkPtr mkCap
            s.uc.auth.macKey
            (by
              rw [BitVec.add_assoc, (by decide : (8#64 : BitVec 64) + 24#64 = 32#64)]
              exact add_ofNat_bound (ptr := outPtr) (n1 := 32) (n2 := 24) (by omega))
            hmk_le hmk_cap hmk_nn hmk_buf
          have hhdr_p := spqrByteVecOwn_pack m.Block (outPtr + 8#64 + 0x30#64) hdrPtr hdrCap
            s.uc.hdr
            (by
              rw [BitVec.add_assoc, (by decide : (8#64 : BitVec 64) + 0x30#64 = 56#64)]
              exact add_ofNat_bound (ptr := outPtr) (n1 := 56) (n2 := 24) (by omega))
            hhdr_le hhdr_cap hhdr_nn hhdr_buf
          have hdec_p := hdec_rec (outPtr + 0x58#64)
            (add_ofNat_bound (ptr := outPtr) (n1 := 0x58) (n2 := 0x190) (by omega))
          have h488 : BitVec.ofNat 64 (8 + 480) = 488#64 := by decide
          rw [h488]
          refine Entails.trans ?_ (sepConj_mono_right _ (sepConj_mono_left _
            (pure_sepConj_intro_left (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 80) (by omega))
              (sepConj_mono_left _ (pure_sepConj_intro_left
                (add_ofNat_bound (ptr := outPtr) (n1 := 8) (n2 := 48) (by omega)) Entails.rfl)))))
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at hrk_p hmk_p hhdr_p ⊢
          sep_rw [hrk_p, hmk_p, hhdr_p, hdec_p]
          sep_cancel
      simpa only [epilogueSliceBytes, Nat.zero_add, hep_eq] using hres
  · -- `s.uc.epoch < msg.epoch`: `blk 52..58 → 166`
    have hrecv : States.recv K (.headerReceived s) msg =
        .error (.err (.epochOutOfRange msg.epoch)) := by
      unfold States.recv
      dsimp only [CryptoVerification.LibsignalSpqrV1.Chunked.SendCt.HeaderReceived.epoch]
      exact ite_eq_left_iff.mpr fun hngt => by
        simp only [BitVec.lt_def] at hngt; simp only [decide_eq_false_iff_not] at hle; omega
    rw [hrecv]
    have hsplit_ab := (hjoin_any (ab 0 + 1776#64)).symm
    simp only [BitVec.add_assoc, BitVec.reduceAdd] at hsplit_ab
    ir_sep_rw [hsplit_ab]
    ir_sep_apply (hdec_rec (ab 0 + 1856#64)
      (add_ofNat_bound (ptr := ab 0) (n1 := 1856) (n2 := 400) (by omega)))
    dsimp only [PolyDecoderOwn]
    ir_exists decPad
    ir_pure_left ⟨_, hdec_pts16, _, hdec_pad7⟩
    ir_enter
    ir_alloca_split outPtr [8, 1, 7, 8, 8, 928]
    ir_materialize_uninit (outPtr + 9#64) pad7 hpad7
    ir_materialize_uninit (outPtr + 24#64) pad8 hpad8
    ir_materialize_uninit (outPtr + 32#64) tail928 htail928
    ir_alloca_reclaim (ab 0 + 1816#64) 8 [8]
    ir_alloca_reclaim (ab 0 + 1840#64) 16 [8, 8]
    ir_alloca_reclaim (ab 0 + 2240#64) 1824 [8, 1, 7, 1808]
    ir_sep_apply (messageOwn_of_split msgPtr dqMsg msg hmsg_bnd)
    ir_sep_apply (ptsTo_discarded_elim (pl.atomAddr statesRecvJtAtom.id) statesRecvJtAtom.bytes)
    ir_steps
    let resErr : CryptoVerification.LibsignalSpqrV1.StatesResult
        (CryptoVerification.LibsignalSpqrV1.V1Recv spqrPolyApi (spqrAuthApi F)) :=
      .error (.err (.epochOutOfRange msg.epoch))
    let outErr : SepProp :=
      ptsToU64 outPtr .full 18446744073709551615#64 ∗ AtomSep.ptsToU8 (outPtr + 8#64) .full 4#8 ∗
      ptsTo (outPtr + 9#64) .full pad7 ∗ ptsToU64 (outPtr + 16#64) .full msg.epoch ∗
      ptsTo (outPtr + 24#64) .full pad8 ∗ ptsTo (outPtr + 32#64) .full tail928
    let tailPost52 := statesRecvTailPost deps contracts outPtr selfPtr (.headerReceived s) resErr
      (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal) physAvail slotsAvail
    let post52 := statesRecvIrPost deps contracts ab outPtr selfPtr (.headerReceived s) resErr
      (MessageOwn msgPtr dqMsg msg) (LogFilterOff pl dqLog logVal) physAvail slotsAvail
    have herr_pack := statesRecvResultOwn_err_epochOutOfRange (F := F) m.Block outPtr msg.epoch
      pad7 pad8 tail928 hout_bnd hpad7 hpad8 htail928
    have h4 : BitVec.truncate 8 4#32 = 4#8 := by decide
    rw [h4]; dsimp only [vecNoneNicheWord] at herr_pack
    have hblk58 :
        IRReaches spqrStatesRecvIR (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs)
          ab post52 58 []
          (outErr ∗
            ptsToUninit selfPtr 928 ∗ MessageOwn msgPtr dqMsg msg ∗
            SortedSetSliceOwn m.Block (ab 0 + 1856#64) .full s.receiving_ek.pts ∗
            ptsToUninit (ab 0) 1856 ∗ ptsToUninit (ab 0 + 2240#64) 1824 ∗
            m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal)
          (tailPost := tailPost52) := by
      dsimp only [outErr]
      ir_sep_apply herr_pack
      ir_enter
      ir_call (abiCallSpec 1 0
        (dropGlueSpec m.Heap (ab 0 + 1856#64) 0x180
          (SortedSetSliceOwn m.Block (ab 0 + 1856#64) .full s.receiving_ek.pts)
          physAvail slotsAvail deps.dropSortedSet16SN))
      rotate_left 1
      · exact ⟨ab 0 + 1856#64, s.receiving_ek.pts, physAvail, slotsAvail, hdec_pts16, rfl⟩
      · exact ⟨rfl, add_ofNat_bound (ptr := ab 0) (n1 := 1856) (n2 := 0x180) (by omega)⟩
      ir_exists physAfter; ir_pure_left hpa; ir_steps
      ir_alloca_reclaim (ab 0) 4064 [1856, 384, 1824]
      ir_enter; dsimp only [post52, tailPost52, statesRecvIrPost, statesRecvTailPost]
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ physAfter))
      refine Entails.trans ?_ (sepConj_mono_left _ (sepExists_intro _ slotsAvail))
      refine Entails.trans ?_ (sepConj_mono_left _
        (pure_sepConj_intro_left ⟨Nat.le_trans (Nat.sub_le _ _) hpa, Nat.sub_le _ _⟩ Entails.rfl))
      sep_cancel
    have hblk56 :
        IRReaches spqrStatesRecvIR (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs)
          ab post52 56 []
          (outErr ∗
            ptsToUninit selfPtr 928 ∗ MessageOwn msgPtr dqMsg msg ∗
            ptsToU64 (ab 0 + 1824#64) .full (BitVec.ofNat 64 hdrCap) ∗
            ptsToU64 (ab 0 + 1832#64) .full hdrPtr ∗
            ptsTo hdrPtr .full s.uc.hdr ∗ ByteVecTail m.Block hdrCap hdrPtr s.uc.hdr.length ∗
            SortedSetSliceOwn m.Block (ab 0 + 1856#64) .full s.receiving_ek.pts ∗
            ptsToUninit (ab 0) 1824 ∗ ptsToUninit (ab 0 + 1840#64) 16 ∗
            ptsToUninit (ab 0 + 2240#64) 1824 ∗
            m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal)
          (tailPost := tailPost52) := by
      ir_enter; ir_steps
      ir_opt_free_vec m, deps, physAvail, slotsAvail, hdrCap, hdrPtr, hhdr_cap, hhdr_le,
        hblk58, (ab 0), 1856, [1824, 8, 8, 16]
    have hblk54 :
        IRReaches spqrStatesRecvIR (statesRecvCalleeEnv deps contracts spqrStatesRecvMachCFG.symSigs)
          ab post52 54 []
          (outErr ∗
            ptsToUninit selfPtr 928 ∗ MessageOwn msgPtr dqMsg msg ∗
            ptsToU64 (ab 0 + 1800#64) .full (BitVec.ofNat 64 mkCap) ∗
            ptsToU64 (ab 0 + 1808#64) .full mkPtr ∗
            ptsTo mkPtr .full s.uc.auth.macKey ∗
            ByteVecTail m.Block mkCap mkPtr s.uc.auth.macKey.length ∗
            ptsToU64 (ab 0 + 1824#64) .full (BitVec.ofNat 64 hdrCap) ∗
            ptsToU64 (ab 0 + 1832#64) .full hdrPtr ∗
            ptsTo hdrPtr .full s.uc.hdr ∗ ByteVecTail m.Block hdrCap hdrPtr s.uc.hdr.length ∗
            SortedSetSliceOwn m.Block (ab 0 + 1856#64) .full s.receiving_ek.pts ∗
            ptsToUninit (ab 0) 1800 ∗ ptsToUninit (ab 0 + 1816#64) 8 ∗
            ptsToUninit (ab 0 + 1840#64) 16 ∗ ptsToUninit (ab 0 + 2240#64) 1824 ∗
            m.Heap physAvail slotsAvail ∗ LogFilterOff pl dqLog logVal)
          (tailPost := tailPost52) := by
      ir_enter; ir_steps
      ir_opt_free_vec m, deps, physAvail, slotsAvail, mkCap, mkPtr, hmk_cap, hmk_le,
        hblk56, (ab 0), 1824, [1800, 8, 8, 8]
    dsimp only [outErr] at hblk54
    ir_opt_free_vec m, deps, physAvail, slotsAvail, rkCap, rkPtr, hrk_cap, hrk_le,
      hblk54, (ab 0), 1800, [408, 8, 1360, 8, 8, 8]

end LibsignalBinary.Proofs.Spqr.StatesRecvVDecArmsSimple
