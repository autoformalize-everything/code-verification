/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import ProofLib.IPM -- proof-setup: allow-public-import
public import ProofLib.VDec.V2 -- proof-setup: allow-public-import
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge4VDecBase -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMerge1
import LibsignalBinary.Proofs.Protocol.SessionMerge2a
import LibsignalBinary.Proofs.Protocol.SessionMerge3a
import LibsignalBinary.Proofs.Protocol.SessionMerge3b
import LibsignalBinary.Proofs.Protocol.SessionMerge3e
import LibsignalBinary.Proofs.Protocol.SessionMerge4a
import GeneratedLean.VDec.SessionStructMergeFieldDecomp

/-!
# VDec V2 Tag 9 (`pending_pre_key`) Submessage Arm (`SessionMerge4VDecPpk`)

Proves Tag 9 (`pending_pre_key : Option<PendingPreKey>`) of
`SessionStructure::merge_field` (`P029`, blocks `B37..B42, B51, B55, B60..B63, B95..B99,
B106..B138, B141, B144, B146, B148..B149, B154..B158, B163..B165`) over
`GeneratedLean.VDec.SessionStructMergeFieldDecomp`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionMerge4VDecPpk

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep.ABI.V2 (CallSig CallSpec FnSpecAt RegLoc AbiVal fnSpecAt_of_abiCallOk_ofAbiSpec)
open AtomSep (SepProp SepPersistent Dfrac Entails emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add length_leBytes32
  pure_sepConj_intro_left pure_sepConj_elim_left sepExists_intro sepConj_assoc)
open AtomSep.ObjLink (LinkPlacement)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint decodeKey mergeBytes)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolMergedRoCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own
  VecProtoChainOwn OptProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn
  ProtoPendingPreKeyData ProtoSessionData SessionStructureOwn
  ProstStackEntry ProstKindNonOwning ProstDecodeErrorInnerOwn)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn ProstDecodeErr0Own)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (ofNat64_toNat)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (PROTO_LEN_CAP emptyPendingPreKey
  mergeInt32 mergeUint64 skipUnknownAt decodeSubmessageLoop mergeLengthDelimited
  mergePendingPreKeyField mergeSessionStructureField)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (ProstDecodeErrLeOwn
  prostDecodeErrLe_of_err0 prostKindNonOwning_of_word mergePendingPreKeyField_some_drop)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (ofNat64_eq_zero_iff
  decodeKey_none_of_hi32 decodeKey_none_of_wt_ge6 decodeKey_none_of_tag0 decodeKey_some_of_valid)
open LibsignalBinary.Proofs.Protocol.SessionMerge3b (proto_cap_lt64)
open LibsignalBinary.Proofs.Protocol.SessionMerge3e (ptsTo_sub_cons_u8 ptsTo_sub_last_u8
  fast1_cursor_advance_u64 slice_varint_cursor_advance_u64 pack_cursor_u64 pack_empty_vec_u8
  decodeKey_none_of_varint_none)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs (genLoopCost genDelimitedCost
  uSubDecodeVarintSliceSpec uSubDecodeVarintSlowSpec uSubInt32MergeSpec uSubUint64MergeSpec
  uSubBytesMergeSpec uSubSkipFieldSpec ProtoMergeEnv)
open LibsignalBinary.Proofs.Protocol.SessionMerge4a (add_off_bound)
open LibsignalBinary.Proofs.Protocol.VDecV2Base (v2Target)
open LibsignalBinary.Proofs.Protocol.SessionMerge4VDecBase (g0 g1 g2 g3 g4 g5
  ssCfg ssTarget checkCall_ss ssCfg_symAddr_28 SSCtx
  ptsTo_forget_u64 ptsTo_forget_bytes ptsTo_forget_cursor ptsTo_forget_sliceRef
  uninit16_split_8_8 uninit152_split_8_144 uninit152_split_48_104 uninit152_split_24_128
  uninit152_split_8_8_8_128 uninit48_split_8_8_32 uninit48_split_8_1_1_38
  forget_slice16_pair forget_res24_ok_152 forget_res24_err_152
  ptsTo_join_pair_pad32 ptsTo_join_wt_pad38 ptsToU64_zero_split ptsToU64_one_split
  ro_cst8_off0_extract err0_peek_nz sub_w32_one cap_add1_ne_zero rustVecU8Own_unfold
  lsb7_false_of_sext32_zext64_lsb31_false lsb7_of_sext64_getElem decodeVarint_fast1
  signExtend64_eq_zeroExtend64 wt_eq_lengthDelimited_of_ne
  genLoopCost_err_ge genLoopCost_of_decodeKey_none genLoopCost_of_decodeKey_some
  genDelimitedCost_err_ge key_tag_eq_of_sub_eq key_tag_ne_of_sub_ne bv64_sub_of_le
  uErrPushSpec u_err_push_ok
  ss_b142_ok ss_b100_err ss_b101_err ss_b102_err_le2 ss_b102_err_cap4)
open GeneratedLean.VDec.SessionStructMergeFieldDecomp (sessionStructMergeFieldMachCFG)

attribute [local irreducible] ProtoMergeEnv.ssSubStack

/-! ## 1. `SsWithoutPpkOwn`, `OptPpkIdOwn` & Layout Helpers -/

private def SsWithoutPpkOwn (block : BitVec 64 → Nat → SepProp)
    (ptr : BitVec 64) (sd : ProtoSessionData) : SepProp :=
  RustVecU8Own block ptr .full sd.localIdentityPublic ∗
  RustVecU8Own block (ptr + 0x18#64) .full sd.remoteIdentityPublic ∗
  RustVecU8Own block (ptr + 0x30#64) .full sd.rootKey ∗
  VecProtoChainOwn block (ptr + 0x48#64) .full sd.receiverChains ∗
  RustVecU8Own block (ptr + 0x60#64) .full sd.aliceBaseKey ∗
  RustVecU8Own block (ptr + 0x78#64) .full sd.pqRatchetState ∗
  OptProtoChainOwn block (ptr + 0x90#64) .full sd.senderChain ∗
  OptPendingKyberOwn block (ptr + 0x128#64) .full sd.pendingKyberPreKey ∗
  ptsToU32 (ptr + 0x148#64) .full sd.sessionVersion ∗
  ptsToU32 (ptr + 0x14c#64) .full sd.previousCounter ∗
  ptsToU32 (ptr + 0x150#64) .full sd.remoteRegistrationId ∗
  ptsToU32 (ptr + 0x154#64) .full sd.localRegistrationId

private def OptPpkIdOwn (selfPtr : BitVec 64) (optId : Option (BitVec 32)) : SepProp :=
  match optId with
  | none =>
    ∃ₛ padId : List (BitVec 8), ⌜padId.length = 4⌝ ∗
      ptsToU32 (selfPtr + 0x110#64) .full 0#32 ∗ ptsTo (selfPtr + 0x114#64) .full padId
  | some id => ptsToU32 (selfPtr + 0x110#64) .full 1#32 ∗ ptsToU32 (selfPtr + 0x114#64) .full id

private theorem unpack_session_ppk (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (sd : ProtoSessionData) :
    SessionStructureOwn block ptr .full sd ⊢
      ⌜ptr.toNat + 344 ≤ 2 ^ 64⌝ ∗ SsWithoutPpkOwn block ptr sd ∗
        OptPendingPreKeyOwn block (ptr + 0xf8#64) .full sd.pendingPreKey := by
  unfold SessionStructureOwn SsWithoutPpkOwn
  exact pure_sepConj_elim_left fun h344 => pure_sepConj_intro_left h344 (by sep_frame)

private theorem unpack_opt_ppk_some (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
    (ppk : ProtoPendingPreKeyData) :
    OptPendingPreKeyOwn block (selfPtr + 0xf8#64) .full (some ppk) ⊢
      ∃ₛ padEnd : List (BitVec 8),
        ⌜(selfPtr + 0xf8#64).toNat + 48 ≤ 2 ^ 64 ∧ padEnd.length = 4⌝ ∗
        RustVecU8Own block (selfPtr + 0xf8#64) .full ppk.baseKey ∗ OptPpkIdOwn selfPtr ppk.preKeyId ∗
        ptsToU64 (selfPtr + 0x118#64) .full ppk.timestamp ∗
        ptsToU32 (selfPtr + 0x120#64) .full ppk.signedPreKeyId ∗ ptsTo (selfPtr + 0x124#64) .full padEnd := by
  unfold OptPendingPreKeyOwn OptPpkIdOwn
  simp only [show (selfPtr + 0xf8#64) + 24#64 = selfPtr + 0x110#64 by bv_omega,
             show (selfPtr + 0xf8#64) + 28#64 = selfPtr + 0x114#64 by bv_omega,
             show (selfPtr + 0xf8#64) + 32#64 = selfPtr + 0x118#64 by bv_omega,
             show (selfPtr + 0xf8#64) + 40#64 = selfPtr + 0x120#64 by bv_omega,
             show (selfPtr + 0xf8#64) + 44#64 = selfPtr + 0x124#64 by bv_omega]
  exact Entails.rfl

private theorem pack_optPpkId_none (selfPtr : BitVec 64) (padId : List (BitVec 8))
    (hpadId : padId.length = 4) :
    (ptsToU32 (selfPtr + 0x110#64) .full 0#32 ∗ ptsTo (selfPtr + 0x114#64) .full padId) ⊢
    OptPpkIdOwn selfPtr none := by
  unfold OptPpkIdOwn; refine Entails.trans ?_ (sepExists_intro _ padId)
  exact pure_sepConj_intro_left hpadId Entails.rfl

private theorem pack_session_with_ppk (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
    (sd : ProtoSessionData) (ppk : ProtoPendingPreKeyData) (padEnd : List (BitVec 8))
    (h344 : selfPtr.toNat + 344 ≤ 2 ^ 64) (hpadEnd : padEnd.length = 4) :
    (SsWithoutPpkOwn block selfPtr sd ∗ RustVecU8Own block (selfPtr + 0xf8#64) .full ppk.baseKey ∗
     OptPpkIdOwn selfPtr ppk.preKeyId ∗ ptsToU64 (selfPtr + 0x118#64) .full ppk.timestamp ∗
     ptsToU32 (selfPtr + 0x120#64) .full ppk.signedPreKeyId ∗ ptsTo (selfPtr + 0x124#64) .full padEnd) ⊢
    SessionStructureOwn block selfPtr .full { sd with pendingPreKey := some ppk } := by
  have hppk48 := add_off_bound h344 (off := 0xf8) (sz := 48) (by decide)
  have hopt : (RustVecU8Own block (selfPtr + 0xf8#64) .full ppk.baseKey ∗ OptPpkIdOwn selfPtr ppk.preKeyId ∗
      ptsToU64 (selfPtr + 0x118#64) .full ppk.timestamp ∗ ptsToU32 (selfPtr + 0x120#64) .full ppk.signedPreKeyId ∗
      ptsTo (selfPtr + 0x124#64) .full padEnd) ⊢
      OptPendingPreKeyOwn block (selfPtr + 0xf8#64) .full (some ppk) := by
    unfold OptPendingPreKeyOwn OptPpkIdOwn; refine Entails.trans ?_ (sepExists_intro _ padEnd)
    simp only [show (selfPtr + 0xf8#64) + 24#64 = selfPtr + 0x110#64 by bv_omega,
               show (selfPtr + 0xf8#64) + 28#64 = selfPtr + 0x114#64 by bv_omega,
               show (selfPtr + 0xf8#64) + 32#64 = selfPtr + 0x118#64 by bv_omega,
               show (selfPtr + 0xf8#64) + 40#64 = selfPtr + 0x120#64 by bv_omega,
               show (selfPtr + 0xf8#64) + 44#64 = selfPtr + 0x124#64 by bv_omega]
    exact pure_sepConj_intro_left ⟨hppk48, hpadEnd⟩ Entails.rfl
  sep_rw [hopt]; unfold SessionStructureOwn SsWithoutPpkOwn; dsimp only
  exact pure_sepConj_intro_left h344 (by sep_frame)

attribute [local irreducible] SsWithoutPpkOwn

private theorem ptsTo_join_u32_pad4 (p : BitVec 64) (v : BitVec 32) (pad : List (BitVec 8))
    (hp : pad.length = 4) :
    (ptsToU32 p .full v ∗ ptsTo (p + 4#64) .full pad) = ptsTo p .full (leBytes32 v ++ pad) := by
  dsimp only [ptsToU32]; rw [ptsTo_append (by simp [hp]), length_leBytes32]

private theorem uninit40_split_ppk (p : BitVec 64) :
    ptsToUninit (p + 8#64) 40 =
      (ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗
       ptsToUninit (p + 24#64) 4 ∗ ptsToUninit (p + 28#64) 4 ∗
       ptsToUninit (p + 32#64) 8 ∗ ptsToUninit (p + 40#64) 4 ∗
       ptsToUninit (p + 44#64) 4) := by
  rw [ptsToUninit_add (addr := p + 8#64) (m := 8) (n := 32) (by decide),
      show (p + 8#64) + 8#64 = p + 16#64 by bv_omega,
      ptsToUninit_add (addr := p + 16#64) (m := 8) (n := 24) (by decide),
      show (p + 16#64) + 8#64 = p + 24#64 by bv_omega,
      ptsToUninit_add (addr := p + 24#64) (m := 4) (n := 20) (by decide),
      show (p + 24#64) + 4#64 = p + 28#64 by bv_omega,
      ptsToUninit_add (addr := p + 28#64) (m := 4) (n := 16) (by decide),
      show (p + 28#64) + 4#64 = p + 32#64 by bv_omega,
      ptsToUninit_add (addr := p + 32#64) (m := 8) (n := 8) (by decide),
      show (p + 32#64) + 8#64 = p + 40#64 by bv_omega,
      ptsToUninit_add (addr := p + 40#64) (m := 4) (n := 4) (by decide),
      show (p + 40#64) + 4#64 = p + 44#64 by bv_omega]

private theorem v128_preserve_trunc64 {v : BitVec 128} (hv : v.truncate 64 = 1#64) (u : BitVec 64) :
    ((((v.truncate 64).zeroExtend 128) &&& 0xffffffffffffffff#128) |||
      (u.zeroExtend 128 <<< 64)).truncate 64 = 1#64 := by
  rw [hv]; bv_solve

/-! ## 2. Inner Error Push, Field Loop & Delimited Entry (`B37..B42, B62, B98, B107..B138, B158`) -/

section PpkArm
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  (c : SSCtx onExit pl ctx) (sd : ProtoSessionData)

private abbrev PpkOwn (ppk : ProtoPendingPreKeyData) (padEnd : List (BitVec 8)) : SepProp :=
  SsWithoutPpkOwn c.E.Block c.selfPtr sd ∗
  RustVecU8Own c.E.Block (c.selfPtr + 0xf8#64) .full ppk.baseKey ∗
  OptPpkIdOwn c.selfPtr ppk.preKeyId ∗
  ptsToU64 (c.selfPtr + 0x118#64) .full ppk.timestamp ∗
  ptsToU32 (c.selfPtr + 0x120#64) .full ppk.signedPreKeyId ∗
  ptsTo (c.selfPtr + 0x124#64) .full padEnd

private abbrev PpkState (ppk : ProtoPendingPreKeyData) (padEnd : List (BitVec 8))
    (cur : List (BitVec 8)) (pa sa : Nat) : SepProp :=
  □ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ PpkOwn c sd ppk padEnd ∗ c.cur cur ∗
    ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap pa sa

private theorem pack_ppkOwn (ppk : ProtoPendingPreKeyData) (padEnd : List (BitVec 8))
    (h344 : c.selfPtr.toNat + 344 ≤ 2 ^ 64) (hpadEnd : padEnd.length = 4) :
    PpkOwn c sd ppk padEnd ⊢ SessionStructureOwn c.E.Block c.selfPtr .full { sd with pendingPreKey := some ppk } :=
  pack_session_with_ppk c.E.Block c.selfPtr sd ppk padEnd h344 hpadEnd

section PpkInner
variable (padEnd : List (BitVec 8))
  (h344 : c.selfPtr.toNat + 344 ≤ 2 ^ 64) (hpadEnd : padEnd.length = 4)
  (hd32 : c.depth < 2 ^ 32)
  (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)

include h344 hpadEnd in
private theorem ppk_b158_err (errPtr msgPtr fieldPtr : BitVec 64) (msgLen fieldLen : BitVec 32)
    (ppk : ProtoPendingPreKeyData) (errP0 errS0 : Nat) (hnone : c.res = none)
    (hpo : c.physOut + c.E.errPushP ≤ errP0) (hso : c.slotsOut + c.E.errPushS ≤ errS0) :
    (□ ctx ∗ ptsToU64 (c.ab 0) .full errPtr ∗ ptsToUninit (c.ab 0 + 8#64) 144 ∗
      PpkOwn c sd ppk padEnd ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
      ProstDecodeErr0Own c.E.Block errPtr ∗ c.E.ErrHeap 0 errP0 errS0) ⊢
      c.wp 158 [.i64 msgPtr, .i64 (BitVec.zeroExtend 64 msgLen),
        .i64 fieldPtr, .i64 (BitVec.zeroExtend 64 fieldLen)] := by
  let ent : ProstStackEntry := ⟨msgPtr, BitVec.zeroExtend 64 msgLen, fieldPtr, BitVec.zeroExtend 64 fieldLen⟩
  ss_sub_err_push ent hnone (iDestruct (pack_ppkOwn c sd ppk padEnd h344 hpadEnd) with [hsub] as hsd)
    ss_b102_err_cap4 { sd with pendingPreKey := some ppk }

section PpkLoop
variable (targetRem : Nat) (d1 : BitVec 64) (hd1_eq : d1.truncate 32 = BitVec.ofNat 32 (c.depth - 1))

include h344 hpadEnd hd32 hbs_cap hbnd hd1_eq in
private theorem ppk_b128_skip (wt : WireType) (tag : Nat) (key : BitVec 64)
    (v' : BitVec 128) (ppk : ProtoPendingPreKeyData) (cur1 : List (BitVec 8))
    (paCur saCur : Nat) (hv' : v'.truncate 64 = 1#64) (htag29 : tag < 2 ^ 29)
    (hwt_bv : (BitVec.zeroExtend 64 ((key &&& 7#64).truncate 32)).truncate 8 = BitVec.ofNat 8 wt.toNat)
    (htag_bv : (BitVec.zeroExtend 64 (key.truncate 32 >>> 3)).truncate 32 = BitVec.ofNat 32 tag)
    (hne1 : tag ≠ 1) (hne2 : tag ≠ 2) (hne3 : tag ≠ 3) (hne4 : tag ≠ 4)
    (hcur1_le : cur1.length ≤ c.bs.length) (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length))
    (hpa_ve : c.E.errP ≤ paCur) (hsa_ve : c.E.errS ≤ saCur)
    (herr_field : mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = none →
      c.res = none ∧ c.physOut + c.E.ppkFieldP ppk tag wt cur1 ≤ paCur ∧
        c.slotsOut + c.E.ppkFieldS ppk tag wt cur1 ≤ saCur)
    (hcont : ∀ (cur2 : List (BitVec 8)) (v'' : BitVec 128), v''.truncate 64 = 1#64 →
      mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = some (ppk, cur2) →
      cur2.length ≤ c.bs.length → cur2 = c.bs.drop (c.bs.length - cur2.length) → cur2.length ≤ cur1.length →
      PpkState c sd ppk padEnd cur2 paCur saCur ⊢
        c.wp 107 [.i64 c.bufPtrPtr, .i64 (BitVec.ofNat 64 targetRem), .i64 c.selfPtr,
          .i64 d1, .v128 v'', .i64 (c.selfPtr + 0xf8#64)]) :
    PpkState c sd ppk padEnd cur1 paCur saCur ⊢
      c.wp 128 [.i64 c.selfPtr, .i64 (key &&& 7#64), .i64 c.bufPtrPtr, .i64 d1,
        .i64 (BitVec.zeroExtend 64 (key.truncate 32 >>> 3)),
        .i64 (BitVec.ofNat 64 targetRem), .v128 v', .i64 (c.selfPtr + 0xf8#64)] := by
  have ⟨hep, hes⟩ := c.E.err_sum_eq
  have hmf_skip : mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 =
      (skipUnknownAt (c.depth - 1) tag wt cur1).map fun r' => (ppk, r') := by
    unfold mergePendingPreKeyField
    match tag, hne1, hne2, hne3, hne4 with
    | 1, h, _, _, _ => exact absurd rfl h | 2, _, h, _, _ => exact absurd rfl h
    | 3, _, _, h, _ => exact absurd rfl h | 4, _, _, _, h => exact absurd rfl h
    | 0, _, _, _, _ | _ + 5, _, _, _, _ => rfl
  have hfp_sk : c.E.ppkFieldP ppk tag wt cur1 = c.E.errP := by
    unfold ProtoMergeEnv.ppkFieldP; match tag, hne2 with | 2, h => exact absurd rfl h | 0, _ | 1, _ | _ + 3, _ => rfl
  have hfs_sk : c.E.ppkFieldS ppk tag wt cur1 = c.E.errS := by
    unfold ProtoMergeEnv.ppkFieldS; match tag, hne2 with | 2, h => exact absurd rfl h | 0, _ | 1, _ | _ + 3, _ => rfl
  dsimp only [PpkState]
  iStart as [#hctx [hab [hppk [hcur [hdata hheap]]]]]
  ss_sub_skip_call (wp_steps; wp_jump; wp_steps) (
    wp_steps; wp_jump
    have hmf_n : mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = none := by rw [hmf_skip, hsk]; rfl
    obtain ⟨hres, hpo, hso⟩ := herr_field hmf_n
    rw [hfp_sk] at hpo; rw [hfs_sk] at hso
    iDestruct (prostDecodeErrLe_of_err0 c.E.Block 2 r0) with [herr0] as herr
    iDestruct (pack_ppkOwn c sd ppk padEnd h344 hpadEnd) with [hppk] as hsd
    iApply (ss_b102_err_le2 c 0 r0 { sd with pendingPreKey := some ppk }
      (paCur - c.E.err72P) (saCur - c.E.err72S) hres (by decide) (by omega) (by omega)); dsimp only [SSCtx.errRest]; iFrame!
  ) (
    have hmf_s : mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = some (ppk, cur2) := by rw [hmf_skip, hsk]; rfl
    obtain ⟨k, _, hk⟩ := mergePendingPreKeyField_some_drop hmf_s
    have hcur2_le1 : cur2.length ≤ cur1.length := by rw [hk, List.length_drop]; omega
    iApply (hcont cur2 _ (v128_preserve_trunc64 hv' _) hmf_s hcur2_le hcur2_drop hcur2_le1)
    dsimp only [PpkState]; iFrame!)

set_option hygiene false in
local macro "ppk_scalar_finish" sym:num specFn:ident uSpec:ident okM:ident fldHyp:ident fldAddr:term:max fldVal:term:max
    mergeFn:ident htagEq:term:max errPpk:term:max okPpk:term:max errStep:tactic extraDsimp:tactic : tactic => `(tactic| (
  ss_sub_scalar_call $sym $specFn $uSpec $okM $fldHyp $fldAddr $fldVal $mergeFn (
    have hmf_n : mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = none := by rw [$htagEq:term]; simp [mergePendingPreKeyField, hm]
    obtain ⟨hres, hpo, hso⟩ := herr_field hmf_n
    rw [$htagEq:term] at hpo hso; simp only [ProtoMergeEnv.ppkFieldP, ProtoMergeEnv.ppkFieldS] at hpo hso
    $errStep:tactic
    iApply (ppk_b158_err c sd padEnd h344 hpadEnd r0 _ _ _ _ $errPpk (paCur - c.E.err72P) (saCur - c.E.err72S) hres (by omega) (by omega))
    $extraDsimp:tactic; iFrame!
  ) (
    have hmf_s : mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = some ($okPpk, cur2) := by
      rw [$htagEq:term]; simp [mergePendingPreKeyField, hm]
    obtain ⟨k, _, hk⟩ := mergePendingPreKeyField_some_drop hmf_s
    have hcur2_le1 : cur2.length ≤ cur1.length := by rw [hk, List.length_drop]; omega
    iApply (hB134 $okPpk cur2 _ paCur saCur (v128_preserve_trunc64 hv' _) hmf_s hcur2_le hcur2_drop hcur2_le1 (by omega) (by omega))
    $extraDsimp:tactic; iFrame!)))

include h344 hpadEnd hbs_cap hbnd in
private theorem ppk_b131_tag1 (wt : WireType) (tag : Nat) (key : BitVec 64)
    (v' : BitVec 128) (oldId : BitVec 32) (ppk : ProtoPendingPreKeyData) (cur1 : List (BitVec 8))
    (paCur saCur : Nat) (hv' : v'.truncate 64 = 1#64) (htag1 : tag = 1)
    (hwt_bv : (BitVec.zeroExtend 64 ((key &&& 7#64).truncate 32)).truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hcur1_le : cur1.length ≤ c.bs.length) (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length))
    (hpa_ve : c.E.errP ≤ paCur) (hsa_ve : c.E.errS ≤ saCur)
    (herr_field : mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = none →
      c.res = none ∧ c.physOut + c.E.ppkFieldP ppk tag wt cur1 ≤ paCur ∧
        c.slotsOut + c.E.ppkFieldS ppk tag wt cur1 ≤ saCur)
    (hB134 : ∀ (ppk1 : ProtoPendingPreKeyData) (cur2 : List (BitVec 8)) (v'' : BitVec 128) (pa1 sa1 : Nat),
      v''.truncate 64 = 1#64 →
      mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = some (ppk1, cur2) →
      cur2.length ≤ c.bs.length → cur2 = c.bs.drop (c.bs.length - cur2.length) → cur2.length ≤ cur1.length →
      paCur - c.E.ppkFieldP ppk tag wt cur1 ≤ pa1 → saCur - c.E.ppkFieldS ppk tag wt cur1 ≤ sa1 →
      PpkState c sd ppk1 padEnd cur2 pa1 sa1 ⊢
        c.wp 134 [.i64 c.selfPtr, .i64 c.bufPtrPtr, .i64 (BitVec.ofNat 64 targetRem),
          .i64 d1, .v128 v'', .i64 (c.selfPtr + 0xf8#64)]) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ SsWithoutPpkOwn c.E.Block c.selfPtr sd ∗
      RustVecU8Own c.E.Block (c.selfPtr + 0xf8#64) .full ppk.baseKey ∗
      ptsToU32 (c.selfPtr + 0x110#64) .full 1#32 ∗ ptsToU32 (c.selfPtr + 0x114#64) .full oldId ∗
      ptsToU64 (c.selfPtr + 0x118#64) .full ppk.timestamp ∗
      ptsToU32 (c.selfPtr + 0x120#64) .full ppk.signedPreKeyId ∗ ptsTo (c.selfPtr + 0x124#64) .full padEnd ∗
      c.cur cur1 ∗ ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
      c.wp 131 [.i64 c.selfPtr, .i64 (key &&& 7#64), .i64 c.bufPtrPtr,
        .i64 (BitVec.ofNat 64 targetRem), .i64 d1, .v128 v', .i64 (c.selfPtr + 0xf8#64)] := by
  have ⟨hep, hes⟩ := c.E.err_sum_eq
  iStart as [#hctx [hab [hss [hbk [htag1p [holdId [hts [hspkid [hpad [hcur [hdata hheap]]]]]]]]]]]
  ppk_scalar_finish 8 SSCtx.int32MergeSpec uSubInt32MergeSpec sub_int32_merge_ok holdId (c.selfPtr + 0x114#64) oldId
    mergeInt32 htag1 { ppk with preKeyId := some oldId } { ppk with preKeyId := some vNew }
    (wp_steps; wp_jump; iDestruct (Entails.of_eq (uninit152_split_8_144 (c.ab 0))) with [hab] as [hab0 hab8]; wp_steps; wp_jump)
    (dsimp only [PpkState, PpkOwn, OptPpkIdOwn])

include h344 hpadEnd hd32 hbs_cap hbnd hd1_eq in
private theorem ppk_b124_gt2 (wt : WireType) (tag : Nat) (key : BitVec 64) (v' : BitVec 128)
    (ppk : ProtoPendingPreKeyData) (cur1 : List (BitVec 8)) (paCur saCur : Nat)
    (hv' : v'.truncate 64 = 1#64) (htag29 : tag < 2 ^ 29)
    (htag_eq32 : (key.truncate 32 >>> 3).toNat = tag) (htag_gt2 : 2 < tag)
    (hwt_bv : (BitVec.zeroExtend 64 ((key &&& 7#64).truncate 32)).truncate 8 = BitVec.ofNat 8 wt.toNat)
    (htag_bv : (BitVec.zeroExtend 64 (key.truncate 32 >>> 3)).truncate 32 = BitVec.ofNat 32 tag)
    (hcur1_le : cur1.length ≤ c.bs.length) (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length))
    (hpa_ve : c.E.errP ≤ paCur) (hsa_ve : c.E.errS ≤ saCur)
    (herr_field : mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = none →
      c.res = none ∧ c.physOut + c.E.ppkFieldP ppk tag wt cur1 ≤ paCur ∧
        c.slotsOut + c.E.ppkFieldS ppk tag wt cur1 ≤ saCur)
    (hB134 : ∀ (ppk1 : ProtoPendingPreKeyData) (cur2 : List (BitVec 8)) (v'' : BitVec 128) (pa1 sa1 : Nat),
      v''.truncate 64 = 1#64 → mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = some (ppk1, cur2) →
      cur2.length ≤ c.bs.length → cur2 = c.bs.drop (c.bs.length - cur2.length) → cur2.length ≤ cur1.length →
      paCur - c.E.ppkFieldP ppk tag wt cur1 ≤ pa1 → saCur - c.E.ppkFieldS ppk tag wt cur1 ≤ sa1 →
      PpkState c sd ppk1 padEnd cur2 pa1 sa1 ⊢
        c.wp 134 [.i64 c.selfPtr, .i64 c.bufPtrPtr, .i64 (BitVec.ofNat 64 targetRem),
          .i64 d1, .v128 v'', .i64 (c.selfPtr + 0xf8#64)])
    (hcont_skip : ∀ (cur2 : List (BitVec 8)) (v'' : BitVec 128), v''.truncate 64 = 1#64 →
      mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = some (ppk, cur2) →
      cur2.length ≤ c.bs.length → cur2 = c.bs.drop (c.bs.length - cur2.length) → cur2.length ≤ cur1.length →
      PpkState c sd ppk padEnd cur2 paCur saCur ⊢
        c.wp 107 [.i64 c.bufPtrPtr, .i64 (BitVec.ofNat 64 targetRem), .i64 c.selfPtr,
          .i64 d1, .v128 v'', .i64 (c.selfPtr + 0xf8#64)]) :
    PpkState c sd ppk padEnd cur1 paCur saCur ⊢
      c.wp 124 [.i64 (BitVec.zeroExtend 64 (key.truncate 32 >>> 3)), .i64 c.selfPtr, .i64 (key &&& 7#64),
        .i64 c.bufPtrPtr, .i64 d1, .i64 (BitVec.ofNat 64 targetRem), .v128 v', .i64 (c.selfPtr + 0xf8#64)] := by
  have ⟨hep, hes⟩ := c.E.err_sum_eq
  dsimp only [PpkState, PpkOwn]
  iStart as [#hctx [hab [[hss [hbk [hpid [hts [hspkid hpad]]]]] [hcur [hdata hheap]]]]]
  wp_steps; wp_branch ht3
  · have htag3 : tag = 3 :=
      key_tag_eq_of_sub_eq htag_eq32 (by decide)
        (by have h0 := ht3; simp only [AtomSep.conditionHolds_EQ_subPState, beq_iff_eq] at h0; clear *- h0; bv_solve)
    ppk_scalar_finish 8 SSCtx.int32MergeSpec uSubInt32MergeSpec sub_int32_merge_ok hspkid (c.selfPtr + 0x120#64) ppk.signedPreKeyId
      mergeInt32 htag3 ppk { ppk with signedPreKeyId := vNew }
      (iDestruct (Entails.of_eq (uninit152_split_8_144 (c.ab 0))) with [hab] as [hab0 hab8]; wp_steps; wp_jump)
      (dsimp only [PpkState, PpkOwn])
  · have htag_ne3 : tag ≠ 3 := key_tag_ne_of_sub_ne htag_eq32 (fun h => by simp [h] at ht3)
    wp_steps; wp_branch ht4
    · have htag_ne4 : tag ≠ 4 := key_tag_ne_of_sub_ne htag_eq32 (fun h => by simp [h] at ht4)
      iApply (ppk_b128_skip c sd padEnd h344 hpadEnd hd32 hbs_cap hbnd targetRem d1 hd1_eq
        wt tag key v' ppk cur1 paCur saCur hv' htag29 hwt_bv htag_bv (by omega) (by omega) htag_ne3 htag_ne4
        hcur1_le hcur1_drop hpa_ve hsa_ve herr_field hcont_skip)
      dsimp only [PpkState, PpkOwn]; iFrame!
    · have htag4 : tag = 4 :=
        key_tag_eq_of_sub_eq htag_eq32 (by decide)
          (by have h0 := ht4; simp only [AtomSep.conditionHolds_NE_subPState, bne_eq_false_iff_eq] at h0; clear *- h0; bv_solve)
      ppk_scalar_finish 9 SSCtx.uint64MergeSpec uSubUint64MergeSpec sub_uint64_merge_ok hts (c.selfPtr + 0x118#64) ppk.timestamp
        mergeUint64 htag4 ppk { ppk with timestamp := vNew }
        (wp_steps; wp_jump; iDestruct (Entails.of_eq (uninit152_split_8_144 (c.ab 0))) with [hab] as [hab0 hab8]; wp_steps; wp_jump)
        (dsimp only [PpkState, PpkOwn])

include h344 hpadEnd hbs_cap hbnd in
private theorem ppk_b122_tag2 (wt : WireType) (tag : Nat) (key : BitVec 64) (v' : BitVec 128)
    (ppk : ProtoPendingPreKeyData) (cur1 : List (BitVec 8)) (paCur saCur : Nat)
    (hv' : v'.truncate 64 = 1#64) (htag2 : tag = 2)
    (hwt_bv : (BitVec.zeroExtend 64 ((key &&& 7#64).truncate 32)).truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hcur1_le : cur1.length ≤ c.bs.length) (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length))
    (hbp_ge : c.E.bytesP wt cur1 ≤ paCur) (hbs_ge : c.E.bytesS wt cur1 ≤ saCur)
    (herr_field : mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = none →
      c.res = none ∧ c.physOut + c.E.ppkFieldP ppk tag wt cur1 ≤ paCur ∧
        c.slotsOut + c.E.ppkFieldS ppk tag wt cur1 ≤ saCur)
    (hB134 : ∀ (ppk1 : ProtoPendingPreKeyData) (cur2 : List (BitVec 8)) (v'' : BitVec 128) (pa1 sa1 : Nat),
      v''.truncate 64 = 1#64 → mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = some (ppk1, cur2) →
      cur2.length ≤ c.bs.length → cur2 = c.bs.drop (c.bs.length - cur2.length) → cur2.length ≤ cur1.length →
      paCur - c.E.ppkFieldP ppk tag wt cur1 ≤ pa1 → saCur - c.E.ppkFieldS ppk tag wt cur1 ≤ sa1 →
      PpkState c sd ppk1 padEnd cur2 pa1 sa1 ⊢
        c.wp 134 [.i64 c.selfPtr, .i64 c.bufPtrPtr, .i64 (BitVec.ofNat 64 targetRem),
          .i64 d1, .v128 v'', .i64 (c.selfPtr + 0xf8#64)]) :
    PpkState c sd ppk padEnd cur1 paCur saCur ⊢
      c.wp 122 [.i64 c.selfPtr, .i64 (key &&& 7#64), .i64 (c.selfPtr + 0xf8#64), .i64 c.bufPtrPtr,
        .i64 (BitVec.ofNat 64 targetRem), .i64 d1, .v128 v'] := by
  dsimp only [PpkState, PpkOwn]
  iStart as [#hctx [hab [[hss [hbk [hpid [hts [hspkid hpad]]]]] [hcur [hdata hheap]]]]]
  ss_sub_bytes_call hbk (c.selfPtr + 0xf8#64) ppk.baseKey (
    have hmf_n : mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = none := by rw [htag2]; simp [mergePendingPreKeyField, hm]
    obtain ⟨hres, hpo, hso⟩ := herr_field hmf_n
    rw [htag2] at hpo hso; simp only [ProtoMergeEnv.ppkFieldP, ProtoMergeEnv.ppkFieldS] at hpo hso
    wp_steps; wp_jump
    iDestruct (Entails.of_eq (uninit152_split_8_144 (c.ab 0))) with [hab] as [hab0 hab8]
    wp_steps; wp_jump
    iApply (ppk_b158_err c sd padEnd h344 hpadEnd r0 _ _ _ _ ppk
      (paCur - c.E.bytesP wt cur1 + c.E.errPushP) (saCur - c.E.bytesS wt cur1 + c.E.errPushS)
      hres (by omega) (by omega))
    dsimp only [PpkOwn]; iFrame!
  ) (
    have hmf_s : mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = some ({ ppk with baseKey := vNew }, cur2) := by
      rw [htag2]; simp [mergePendingPreKeyField, hm]
    obtain ⟨k, _, hk⟩ := mergePendingPreKeyField_some_drop hmf_s
    have hcur2_le1 : cur2.length ≤ cur1.length := by rw [hk, List.length_drop]; omega
    iApply (hB134 { ppk with baseKey := vNew } cur2 _
      (paCur - c.E.bytesP wt cur1) (saCur - c.E.bytesS wt cur1) (v128_preserve_trunc64 hv' _)
      hmf_s hcur2_le hcur2_drop hcur2_le1
      (by rw [htag2]; simp only [ProtoMergeEnv.ppkFieldP]; omega)
      (by rw [htag2]; simp only [ProtoMergeEnv.ppkFieldS]; omega))
    dsimp only [PpkState, PpkOwn]; iFrame!)

include h344 hpadEnd hd32 hbs_cap hbnd hd1_eq in
private theorem ppk_b116_dispatch (fuel : Nat) (key : BitVec 64) (v' : BitVec 128)
    (ppk : ProtoPendingPreKeyData) (b0 : BitVec 8) (rest cur1 : List (BitVec 8))
    (paCur saCur : Nat) (hv' : v'.truncate 64 = 1#64)
    (hnot_le : ¬ (b0 :: rest).length ≤ targetRem) (hdv : decodeVarint (b0 :: rest) = some (key, cur1))
    (hcur1_le : cur1.length ≤ c.bs.length) (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length))
    (hpa_in : genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldP c.E.errP targetRem (fuel + 1) ppk (b0 :: rest) ≤ paCur)
    (hsa_in : genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldS c.E.errS targetRem (fuel + 1) ppk (b0 :: rest) ≤ saCur)
    (hpa_ve : c.E.errP ≤ paCur) (hsa_ve : c.E.errS ≤ saCur)
    (herr_out : decodeSubmessageLoop (mergePendingPreKeyField (c.depth - 1)) targetRem (fuel + 1) ppk (b0 :: rest) = none →
      c.res = none ∧
      c.physOut ≤ paCur - genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldP c.E.errP targetRem (fuel + 1) ppk (b0 :: rest) ∧
      c.slotsOut ≤ saCur - genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldS c.E.errS targetRem (fuel + 1) ppk (b0 :: rest))
    (hcontinue : ∀ (tag : Nat) (wt : WireType) (ppk1 : ProtoPendingPreKeyData) (cur2 : List (BitVec 8))
      (v'' : BitVec 128) (pa1 sa1 : Nat), v''.truncate 64 = 1#64 →
      decodeKey (b0 :: rest) = some ((tag, wt), cur1) →
      mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = some (ppk1, cur2) →
      cur2.length ≤ c.bs.length → cur2 = c.bs.drop (c.bs.length - cur2.length) → cur2.length ≤ cur1.length →
      paCur - c.E.ppkFieldP ppk tag wt cur1 ≤ pa1 → saCur - c.E.ppkFieldS ppk tag wt cur1 ≤ sa1 →
      PpkState c sd ppk1 padEnd cur2 pa1 sa1 ⊢
        c.wp 107 [.i64 c.bufPtrPtr, .i64 (BitVec.ofNat 64 targetRem), .i64 c.selfPtr,
          .i64 d1, .v128 v'', .i64 (c.selfPtr + 0xf8#64)]) :
    PpkState c sd ppk padEnd cur1 paCur saCur ⊢
      c.wp 116 [.i64 key, .i64 c.selfPtr, .i64 c.bufPtrPtr, .i64 d1, .v128 v',
        .i64 (c.selfPtr + 0xf8#64), .i64 (BitVec.ofNat 64 targetRem)] := by
  have ⟨hep, hes⟩ := c.E.err_sum_eq
  dsimp only [PpkState, PpkOwn]
  iStart as [#hctx [hab [[hss [hbk [hpid [hts [hspkid hpad]]]]] [hcur [hdata hheap]]]]]
  ss_sub_key_dispatch (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldP c.E.ppkFieldS ppk
    ss_b101_err ss_b100_err { sd with pendingPreKey := some ppk }
    (iDestruct (pack_session_with_ppk c.E.Block c.selfPtr sd ppk padEnd h344 hpadEnd)
      with [hss hbk hpid hts hspkid hpad] as hsd) (
    have hB134 : ∀ (ppk1 : ProtoPendingPreKeyData) (cur2 : List (BitVec 8)) (v'' : BitVec 128) (pa1 sa1 : Nat),
        v''.truncate 64 = 1#64 → mergePendingPreKeyField (c.depth - 1) ppk tag wt cur1 = some (ppk1, cur2) →
        cur2.length ≤ c.bs.length → cur2 = c.bs.drop (c.bs.length - cur2.length) → cur2.length ≤ cur1.length →
        paCur - c.E.ppkFieldP ppk tag wt cur1 ≤ pa1 → saCur - c.E.ppkFieldS ppk tag wt cur1 ≤ sa1 →
        PpkState c sd ppk1 padEnd cur2 pa1 sa1 ⊢
          c.wp 134 [.i64 c.selfPtr, .i64 c.bufPtrPtr, .i64 (BitVec.ofNat 64 targetRem),
            .i64 d1, .v128 v'', .i64 (c.selfPtr + 0xf8#64)] := by
      intro ppk1 cur2 v'' pa1 sa1 hv'' hmf hcur2_le hcur2_drop hcur2_le1 hpa1 hsa1
      dsimp only [PpkState]; iStart as [#hctx [hab [hppk [hcur [hdata hheap]]]]]
      wp_steps; wp_jump; wp_steps; wp_branch hz <;> solve | (exfalso; simp at hz) | (
        iApply (hcontinue tag wt ppk1 cur2 v'' pa1 sa1 hv'' hdk_s hmf hcur2_le hcur2_drop hcur2_le1 hpa1 hsa1)
        dsimp only [PpkState]; iFrame!)
    have hcont_skip := fun cur2 v'' hv'' hmf hle2 hdrop2 hle1 =>
      hcontinue tag wt ppk cur2 v'' paCur saCur hv'' hdk_s hmf hle2 hdrop2 hle1 (by omega) (by omega)
    wp_steps; wp_branch hgt2
    · have htag_gt2 : 2 < tag := by
        have h : BitVec.slt 2#32 (key.truncate 32 >>> 3) = true := by
          have h0 := hgt2; simp only [AtomSep.conditionHolds_GT_subPState] at h0; clear *- h0; bv_solve
        rw [htag_bv32, BitVec.slt, decide_eq_true_eq, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond] at h
        simp only [BitVec.toNat_ofNat, show 2 * 2 < 2 ^ 32 by decide, ↓reduceIte] at h
        rw [Nat.mod_eq_of_lt (by omega : tag < 2 ^ 32), ite_eq_left_iff.mpr (fun hn => absurd (by omega) hn)] at h
        omega
      iApply (ppk_b124_gt2 c sd padEnd h344 hpadEnd hd32 hbs_cap hbnd targetRem d1 hd1_eq
        wt tag key v' ppk cur1 paCur saCur hv' htag29 htag_eq32 htag_gt2 hwt_bv htag_bv
        hcur1_le hcur1_drop hpa_ve hsa_ve herr_field hB134 hcont_skip)
      dsimp only [PpkState, PpkOwn]; iFrame!
    · have htag_le2 : tag ≤ 2 := by
        have h : BitVec.slt 2#32 (key.truncate 32 >>> 3) = false := by
          have h0 := hgt2; simp only [AtomSep.conditionHolds_GT_subPState] at h0; clear *- h0; bv_solve
        rw [htag_bv32, BitVec.slt, decide_eq_false_iff_not, BitVec.toInt_eq_toNat_cond, BitVec.toInt_eq_toNat_cond] at h
        simp only [BitVec.toNat_ofNat, show 2 * 2 < 2 ^ 32 by decide, ↓reduceIte] at h
        rw [Nat.mod_eq_of_lt (by omega : tag < 2 ^ 32), ite_eq_left_iff.mpr (fun hn => absurd (by omega) hn)] at h
        omega
      wp_steps; wp_branch ht1
      · have htag1 : tag = 1 :=
          key_tag_eq_of_sub_eq htag_eq32 (by decide)
            (by have h0 := ht1; simp only [AtomSep.conditionHolds_EQ_subPState, beq_iff_eq] at h0; clear *- h0; bv_solve)
        cases hpid_eq : ppk.preKeyId with
        | some oldId =>
          dsimp only [OptPpkIdOwn]
          iDestruct hpid as [ht1p holdId]; dsimp only [ptsToU32]
          wp_steps; wp_branch hbit <;> solve | (exfalso; exact absurd hbit (by decide)) | (
            iApply (ppk_b131_tag1 c sd padEnd h344 hpadEnd hbs_cap hbnd targetRem d1
              wt tag key v' oldId ppk cur1 paCur saCur hv' htag1 hwt_bv hcur1_le hcur1_drop hpa_ve hsa_ve herr_field hB134)
            dsimp only [ptsToU32]; iFrame!)
        | none =>
          dsimp only [OptPpkIdOwn]
          iDestruct hpid as ⟨%padId, %hpadId, ht0p, hpadIdM⟩
          dsimp only [ptsToU32]
          wp_steps; wp_branch hbit <;> solve | (exfalso; exact absurd hbit (by decide)) | (
            rw [show c.selfPtr + 0x114#64 = (c.selfPtr + 0x110#64) + 4#64 by bv_omega]
            iDestruct (Entails.of_eq (ptsTo_join_u32_pad4 (c.selfPtr + 0x110#64) 0#32 padId hpadId)) with [ht0p hpadIdM] as h110
            iMod (ptsTo_forget_bytes (c.selfPtr + 0x110#64) (leBytes32 0#32 ++ padId) 8 (by simp [hpadId])) with [h110] as h110
            wp_steps; wp_jump
            have hsp1 : ptsTo (c.selfPtr + 0x110#64) .full (leBytes64 (v'.truncate 64)) =
                (ptsToU32 (c.selfPtr + 0x110#64) .full 1#32 ∗ ptsToU32 (c.selfPtr + 0x114#64) .full 0#32) := by
              rw [hv']; change ptsToU64 (c.selfPtr + 0x110#64) .full 1#64 = _
              rw [ptsToU64_one_split, show (c.selfPtr + 0x110#64) + 4#64 = c.selfPtr + 0x114#64 by bv_omega]
            iDestruct (Entails.of_eq hsp1) with [h110] as [ht1p h0id]
            iApply (ppk_b131_tag1 c sd padEnd h344 hpadEnd hbs_cap hbnd targetRem d1
              wt tag key v' 0#32 ppk cur1 paCur saCur hv' htag1 hwt_bv hcur1_le hcur1_drop hpa_ve hsa_ve herr_field hB134)
            iFrame!)
      · have htag_ne1 : tag ≠ 1 := key_tag_ne_of_sub_ne htag_eq32 (fun h => by simp [h] at ht1)
        wp_steps; wp_branch ht2
        · have htag_ne2 : tag ≠ 2 := key_tag_ne_of_sub_ne htag_eq32 (fun h => by simp [h] at ht2)
          iApply (ppk_b128_skip c sd padEnd h344 hpadEnd hd32 hbs_cap hbnd targetRem d1 hd1_eq
            wt tag key v' ppk cur1 paCur saCur hv' htag29 hwt_bv htag_bv htag_ne1 htag_ne2 (by omega) (by omega)
            hcur1_le hcur1_drop hpa_ve hsa_ve herr_field hcont_skip)
          dsimp only [PpkState, PpkOwn]; iFrame!
        · have htag2 : tag = 2 :=
            key_tag_eq_of_sub_eq htag_eq32 (by decide)
              (by have h0 := ht2; simp only [AtomSep.conditionHolds_NE_subPState, bne_eq_false_iff_eq] at h0; clear *- h0; bv_solve)
          have hbp_ge : c.E.bytesP wt cur1 ≤ paCur := by
            rw [hcostP_eq, htag2] at hpa_in; simp only [ProtoMergeEnv.ppkFieldP] at hpa_in; omega
          have hbs_ge : c.E.bytesS wt cur1 ≤ saCur := by
            rw [hcostS_eq, htag2] at hsa_in; simp only [ProtoMergeEnv.ppkFieldS] at hsa_in; omega
          iApply (ppk_b122_tag2 c sd padEnd h344 hpadEnd hbs_cap hbnd targetRem d1
            wt tag key v' ppk cur1 paCur saCur hv' htag2 hwt_bv hcur1_le hcur1_drop hbp_ge hbs_ge herr_field hB134)
          dsimp only [PpkState, PpkOwn]; iFrame!)

include h344 hpadEnd hbs_cap hbnd in
private theorem ppk_b112_slice (fuel : Nat) (v128 : BitVec 128)
    (ppk : ProtoPendingPreKeyData) (b0 : BitVec 8) (rest : List (BitVec 8))
    (paCur saCur : Nat) (hv128 : v128.truncate 64 = 1#64)
    (hbp8 : c.bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (hsl16 : c.slicePtr.toNat + 16 ≤ 2 ^ 64)
    (hcur_le : (b0 :: rest).length ≤ c.bs.length) (hdrop : b0 :: rest = c.bs.drop (c.bs.length - (b0 :: rest).length))
    (hnot_le : ¬ (b0 :: rest).length ≤ targetRem)
    (hsafe : 11 ≤ (b0 :: rest).length ∨ ((b0 :: rest).getLast (List.cons_ne_nil _ _)).getLsbD 7 = false)
    (hpa_in : genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldP c.E.errP targetRem (fuel + 1) ppk (b0 :: rest) ≤ paCur)
    (hsa_in : genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldS c.E.errS targetRem (fuel + 1) ppk (b0 :: rest) ≤ saCur)
    (hpa_ve : c.E.errP ≤ paCur) (hsa_ve : c.E.errS ≤ saCur)
    (herr_out : decodeSubmessageLoop (mergePendingPreKeyField (c.depth - 1)) targetRem (fuel + 1) ppk (b0 :: rest) = none →
      c.res = none ∧
      c.physOut ≤ paCur - genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldP c.E.errP targetRem (fuel + 1) ppk (b0 :: rest) ∧
      c.slotsOut ≤ saCur - genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldS c.E.errS targetRem (fuel + 1) ppk (b0 :: rest))
    (hB116 : ∀ (key : BitVec 64) (cur1 : List (BitVec 8)) (v' : BitVec 128), v'.truncate 64 = 1#64 →
      decodeVarint (b0 :: rest) = some (key, cur1) →
      cur1.length ≤ c.bs.length → cur1 = c.bs.drop (c.bs.length - cur1.length) →
      PpkState c sd ppk padEnd cur1 paCur saCur ⊢
        c.wp 116 [.i64 key, .i64 c.selfPtr, .i64 c.bufPtrPtr, .i64 d1, .v128 v',
          .i64 (c.selfPtr + 0xf8#64), .i64 (BitVec.ofNat 64 targetRem)]) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ PpkOwn c sd ppk padEnd ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗
      ptsToU64 c.slicePtr .full (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1))) ∗
      ptsToU64 (c.slicePtr + 8#64) .full (BitVec.ofNat 64 (rest.length + 1)) ∗
      ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
      c.wp 112 [.i64 (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1))),
        .i64 (BitVec.ofNat 64 (rest.length + 1)), .i64 c.slicePtr, .i64 c.selfPtr,
        .i64 c.bufPtrPtr, .i64 d1, .v128 v128, .i64 (c.selfPtr + 0xf8#64), .i64 (BitVec.ofNat 64 targetRem)] := by
  ss_sub_loop_slice (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldP c.E.ppkFieldS ppk
    (iApply (hB116 vOut cur1 _ (v128_preserve_trunc64 hv128 _) hdv hcur1_le hcur1_drop); dsimp only [PpkState]; iFrame!)
    ss_b102_err_le2 { sd with pendingPreKey := some ppk }
    (iDestruct (pack_ppkOwn c sd ppk padEnd h344 hpadEnd) with [hsub] as hsd)

include h344 hpadEnd hd32 hbs_cap hbnd hd1_eq in
private theorem ppk_loop_b107 (hrem_le : targetRem ≤ c.bs.length) :
    ∀ (fuel : Nat) (ppk : ProtoPendingPreKeyData) (cur : List (BitVec 8))
      (v128 : BitVec 128) (paCur saCur : Nat), v128.truncate 64 = 1#64 →
      cur.length - targetRem < fuel →
      cur.length ≤ c.bs.length → cur = c.bs.drop (c.bs.length - cur.length) →
      genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldP c.E.errP targetRem fuel ppk cur ≤ paCur →
      genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldS c.E.errS targetRem fuel ppk cur ≤ saCur →
      (decodeSubmessageLoop (mergePendingPreKeyField (c.depth - 1)) targetRem fuel ppk cur = none →
        c.res = none ∧
        c.physOut ≤ paCur - genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldP c.E.errP targetRem fuel ppk cur ∧
        c.slotsOut ≤ saCur - genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldS c.E.errS targetRem fuel ppk cur) →
      (∀ ppk' cur', decodeSubmessageLoop (mergePendingPreKeyField (c.depth - 1)) targetRem fuel ppk cur = some (ppk', cur') →
        c.res = some ({ sd with pendingPreKey := some ppk' }, cur') ∧
        c.physOut ≤ paCur - genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldP c.E.errP targetRem fuel ppk cur ∧
        c.slotsOut ≤ saCur - genLoopCost (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldS c.E.errS targetRem fuel ppk cur) →
      PpkState c sd ppk padEnd cur paCur saCur ⊢
        c.wp 107 [.i64 c.bufPtrPtr, .i64 (BitVec.ofNat 64 targetRem), .i64 c.selfPtr,
          .i64 d1, .v128 v128, .i64 (c.selfPtr + 0xf8#64)] := by
  have hbs_lt64 : c.bs.length < 2 ^ 64 := proto_cap_lt64 hbs_cap
  have hrem_lt64 : targetRem < 2 ^ 64 := by omega
  have ⟨hep, hes⟩ := c.E.err_sum_eq
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ _ h; omega
  | succ fuel ih =>
    intro ppk cur v128 paCur saCur hv128 hfuel hcur_le hdrop hpa_in hsa_in herr_out hok_out
    have hB116 : ∀ (b0 : BitVec 8) (rest : List (BitVec 8)), cur = b0 :: rest →
        ¬ (b0 :: rest).length ≤ targetRem → c.E.errP ≤ paCur → c.E.errS ≤ saCur →
        ∀ (key : BitVec 64) (cur1 : List (BitVec 8)) (v' : BitVec 128), v'.truncate 64 = 1#64 →
          decodeVarint (b0 :: rest) = some (key, cur1) →
          cur1.length ≤ c.bs.length → cur1 = c.bs.drop (c.bs.length - cur1.length) →
          PpkState c sd ppk padEnd cur1 paCur saCur ⊢
            c.wp 116 [.i64 key, .i64 c.selfPtr, .i64 c.bufPtrPtr, .i64 d1, .v128 v',
              .i64 (c.selfPtr + 0xf8#64), .i64 (BitVec.ofNat 64 targetRem)] := by
      intro b0 rest hcur_eq hnot_le hpa_ve hsa_ve key cur1 v' hv' hdv hcur1_le hcur1_drop; subst hcur_eq
      have hcur1_lt := (LibsignalBinary.Proofs.Protocol.SessionMerge3a.decodeVarint_len_drop hdv).2.1
      exact ppk_b116_dispatch c sd padEnd h344 hpadEnd hd32 hbs_cap hbnd targetRem d1 hd1_eq
        fuel key v' ppk b0 rest cur1 paCur saCur hv' hnot_le hdv hcur1_le hcur1_drop hpa_in hsa_in hpa_ve hsa_ve herr_out
        (fun tag wt ppk1 cur2 v'' pa1 sa1 hv'' hdk_s hmf hcur2_le hcur2_drop hcur2_le1 hpa1 hsa1 => by
          have hcp := genLoopCost_of_decodeKey_some (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldP
            c.E.errP targetRem fuel ppk (b0 :: rest) cur1 tag wt hnot_le hdk_s
          have hcs' := genLoopCost_of_decodeKey_some (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldS
            c.E.errS targetRem fuel ppk (b0 :: rest) cur1 tag wt hnot_le hdk_s
          rw [hmf] at hcp hcs'; dsimp only at hcp hcs'
          have hloop_step : decodeSubmessageLoop (mergePendingPreKeyField (c.depth - 1)) targetRem (fuel + 1) ppk (b0 :: rest) =
              decodeSubmessageLoop (mergePendingPreKeyField (c.depth - 1)) targetRem fuel ppk1 cur2 := by
            rw [decodeSubmessageLoop]; simp only [hnot_le, ↓reduceIte, hdk_s]; rw [hmf]
          exact ih ppk1 cur2 v'' pa1 sa1 hv'' (by omega) hcur2_le hcur2_drop
            (by rw [hcp] at hpa_in; omega) (by rw [hcs'] at hsa_in; omega)
            (fun hn => by rw [← hloop_step] at hn; obtain ⟨hres, hpo, hso⟩ := herr_out hn; rw [hcp] at hpo; rw [hcs'] at hso; exact ⟨hres, by omega, by omega⟩)
            (fun p' c' hs => by rw [← hloop_step] at hs; obtain ⟨hres, hpo, hso⟩ := hok_out p' c' hs; rw [hcp] at hpo; rw [hcs'] at hso; exact ⟨hres, by omega, by omega⟩))
    dsimp only [PpkState]
    ss_sub_loop_step (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldP c.E.ppkFieldS ppk
      ss_b100_err ss_b102_err_le2 { sd with pendingPreKey := some ppk }
      (iDestruct (pack_ppkOwn c sd ppk padEnd h344 hpadEnd) with [hsub] as hsd)
      (iApply (ppk_b112_slice c sd padEnd h344 hpadEnd hbs_cap hbnd targetRem d1 fuel v128 ppk b0 rest paCur saCur hv128
        hbp8 hsl16 hcur_le hdrop hnot_le (Or.inl h11) hpa_in hsa_in hpa_ve hsa_ve herr_out (hB116 b0 rest rfl hnot_le hpa_ve hsa_ve));
        dsimp only [ptsToU64]; iFrame!)
      (iApply (ppk_b112_slice c sd padEnd h344 hpadEnd hbs_cap hbnd targetRem d1 fuel v128 ppk b0 rest paCur saCur hv128
        hbp8 hsl16 hcur_le hdrop hnot_le (Or.inr hlast_lo) hpa_in hsa_in hpa_ve hsa_ve herr_out (hB116 b0 rest rfl hnot_le hpa_ve hsa_ve));
        dsimp only [ptsToU64]; iFrame!)
      (iApply (hB116 b0 rest rfl hnot_le hpa_ve hsa_ve vOut cur1 _ (v128_preserve_trunc64 hv128 _) hdv hcur1_le hcur1_drop); dsimp only [PpkState]; iFrame!)
      (iApply (hB116 b0 rest rfl hnot_le hpa_ve hsa_ve (b0.zeroExtend 64) rest v128 hv128 hdv hrest_le hrest_drop); dsimp only [PpkState]; iFrame!)

end PpkLoop

section PpkDelim
variable (hmro : ctx ⊢ ProtocolMergedRoCtx pl)
  (ppk0 : ProtoPendingPreKeyData) (hppk0 : ppk0 = sd.pendingPreKey.getD emptyPendingPreKey)
  (paCur saCur : Nat)

include h344 hpadEnd hd32 hbs_cap hbnd hmro hppk0

private theorem ppk_b98_check (b0 : BitVec 8) (rest cur1 : List (BitVec 8)) (x4' subLen : BitVec 64)
    (hbs_eq : c.bs = b0 :: rest) (hx4' : x4'.truncate 32 = BitVec.ofNat 32 c.depth)
    (hdv : decodeVarint (b0 :: rest) = some (subLen, cur1))
    (hcur1_le : cur1.length ≤ c.bs.length) (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length))
    (hres : c.res = mergeSessionStructureField c.depth sd 9 .lengthDelimited c.bs)
    (hpa : c.E.ssFieldP c.depth sd 9 .lengthDelimited c.bs ≤ paCur)
    (hsa : c.E.ssFieldS c.depth sd 9 .lengthDelimited c.bs ≤ saCur)
    (hpout : c.physOut ≤ paCur - c.E.ssFieldP c.depth sd 9 .lengthDelimited c.bs)
    (hsout : c.slotsOut ≤ saCur - c.E.ssFieldS c.depth sd 9 .lengthDelimited c.bs) :
    PpkState c sd ppk0 padEnd cur1 paCur saCur ⊢
      c.wp 98 [.i64 c.bufPtrPtr, .i64 subLen, .i64 x4', .i64 c.selfPtr, .i64 (c.selfPtr + 0xf8#64)] := by
  dsimp only [PpkState]
  ss_sub_delim_check 9 (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldP c.E.ppkFieldS ppk0 hppk0
    (fun (p, r) => ({ sd with pendingPreKey := some p }, r))
    { sd with pendingPreKey := some ppk0 }
    (iDestruct (pack_ppkOwn c sd ppk0 padEnd h344 hpadEnd) with [hsub] as hsd)
    ss_b100_err
    (iDestruct (ro_cst8_off0_extract hmro) with [#hctx] as [_ hro8]; wp_steps; rw [ssCfg_symAddr_28]; wp_steps; wp_jump; rw [hsub_eq]; iClear hro8)
    (iApply (ppk_loop_b107 c sd padEnd h344 hpadEnd hd32 hbs_cap hbnd
      (cur1.length - subLen.toNat) (BitVec.zeroExtend 64 (x4'.truncate 32 - 1#32))
      (sub_w32_one x4' c.hd2 hd32 hx4') (by omega)
      (cur1.length + 1) ppk0 cur1 _ paCur saCur (by decide) (by omega) hcur1_le hcur1_drop
      (by rw [hfp] at hpa; omega) (by rw [hfs] at hsa; omega)
      (fun hn => ⟨by rw [hres, hmf0, hbs_eq]; unfold mergeLengthDelimited; simp [hdv, Nat.not_lt.mpr hge, hn],
        by rw [hfp] at hpout; omega, by rw [hfs] at hsout; omega⟩)
      (fun p' c' hs => ⟨by rw [hres, hmf0, hbs_eq]; unfold mergeLengthDelimited; simp [hdv, Nat.not_lt.mpr hge, hs],
        by rw [hfp] at hpout; omega, by rw [hfs] at hsout; omega⟩))
     dsimp only [PpkState])

private theorem ppk_b62_slice (b0 : BitVec 8) (rest : List (BitVec 8)) (x4' : BitVec 64)
    (hbs_eq : c.bs = b0 :: rest)
    (hbp8 : c.bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (hsl16 : c.slicePtr.toNat + 16 ≤ 2 ^ 64)
    (hx4' : x4'.truncate 32 = BitVec.ofNat 32 c.depth)
    (hsafe : 11 ≤ (b0 :: rest).length ∨ ((b0 :: rest).getLast (List.cons_ne_nil _ _)).getLsbD 7 = false)
    (hres : c.res = mergeSessionStructureField c.depth sd 9 .lengthDelimited c.bs)
    (hpa : c.E.ssFieldP c.depth sd 9 .lengthDelimited c.bs ≤ paCur)
    (hsa : c.E.ssFieldS c.depth sd 9 .lengthDelimited c.bs ≤ saCur)
    (hpout : c.physOut ≤ paCur - c.E.ssFieldP c.depth sd 9 .lengthDelimited c.bs)
    (hsout : c.slotsOut ≤ saCur - c.E.ssFieldS c.depth sd 9 .lengthDelimited c.bs)
    (hpa_ve : c.E.errP ≤ paCur) (hsa_ve : c.E.errS ≤ saCur) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ PpkOwn c sd ppk0 padEnd ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToU64 c.slicePtr .full c.dataPtr ∗
      ptsToU64 (c.slicePtr + 8#64) .full (BitVec.ofNat 64 (rest.length + 1)) ∗
      ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
      c.wp 62 [.i64 c.dataPtr, .i64 (BitVec.ofNat 64 (rest.length + 1)),
        .i64 c.slicePtr, .i64 c.selfPtr, .i64 c.bufPtrPtr, .i64 x4', .i64 (c.selfPtr + 0xf8#64)] := by
  ss_sub_delim_slice 9 hppk0
    (iApply (ppk_b98_check c sd padEnd h344 hpadEnd hd32 hbs_cap hbnd hmro ppk0 hppk0 paCur saCur
      b0 rest cur1 (BitVec.zeroExtend 64 (x4'.truncate 32)) vOut hbs_eq
      (by rw [show (BitVec.zeroExtend 64 (x4'.truncate 32)).truncate 32 = x4'.truncate 32 by bv_solve]; exact hx4')
      hdv hcur1_le hcur1_drop hres hpa hsa hpout hsout); dsimp only [PpkState])
    ss_b102_err_le2 { sd with pendingPreKey := some ppk0 }
    (iDestruct (pack_ppkOwn c sd ppk0 padEnd h344 hpadEnd) with [hsub] as hsd)

private theorem ppk_b39_delim (wt : WireType) (x2 x4 : BitVec 64)
    (hx2 : x2.truncate 8 = BitVec.ofNat 8 wt.toNat) (hx4 : x4.truncate 32 = BitVec.ofNat 32 c.depth)
    (hres : c.res = mergeSessionStructureField c.depth sd 9 wt c.bs)
    (hpa : c.E.ssFieldP c.depth sd 9 wt c.bs ≤ paCur) (hsa : c.E.ssFieldS c.depth sd 9 wt c.bs ≤ saCur)
    (hpout : c.physOut ≤ paCur - c.E.ssFieldP c.depth sd 9 wt c.bs)
    (hsout : c.slotsOut ≤ saCur - c.E.ssFieldS c.depth sd 9 wt c.bs) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ PpkOwn c sd ppk0 padEnd ∗
      ProstBufCursorOwn c.bufPtrPtr c.slicePtr c.dataPtr c.bs ∗
      ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
      c.wp 39 [.i64 x2, .i64 c.bufPtrPtr, .i64 x4, .i64 c.selfPtr, .i64 (c.selfPtr + 0xf8#64)] := by
  ss_sub_delim_entry 9 (mergePendingPreKeyField (c.depth - 1)) c.E.ppkFieldP c.E.ppkFieldS ppk0 hppk0
    (fun (p, r) => ({ sd with pendingPreKey := some p }, r))
    { sd with pendingPreKey := some ppk0 }
    (iDestruct (pack_ppkOwn c sd ppk0 padEnd h344 hpadEnd) with [hsub] as hsd)
    ss_b101_err ss_b100_err ss_b102_err_le2
    (iApply (ppk_b62_slice c sd padEnd h344 hpadEnd hd32 hbs_cap hbnd hmro ppk0 hppk0 paCur saCur
      b0 rest (BitVec.zeroExtend 64 (x4.truncate 32)) hbs_eq hbp8 hsl16
      (by rw [show (BitVec.zeroExtend 64 (x4.truncate 32)).truncate 32 = x4.truncate 32 by bv_solve]; exact hx4)
      (Or.inl h11) hres hpa hsa hpout hsout hpa_ve hsa_ve); dsimp only [ptsToU64]; iFrame!)
    (iApply (ppk_b62_slice c sd padEnd h344 hpadEnd hd32 hbs_cap hbnd hmro ppk0 hppk0 paCur saCur
      b0 rest (BitVec.zeroExtend 64 (x4.truncate 32)) hbs_eq hbp8 hsl16
      (by rw [show (BitVec.zeroExtend 64 (x4.truncate 32)).truncate 32 = x4.truncate 32 by bv_solve]; exact hx4)
      (Or.inr hlast_lo) hres hpa hsa hpout hsout hpa_ve hsa_ve); dsimp only [ptsToU64]; iFrame!)
    (iApply (ppk_b98_check c sd padEnd h344 hpadEnd hd32 hbs_cap hbnd hmro ppk0 hppk0 paCur saCur b0 rest cur1 _ vOut hbs_eq
      (by rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (x4.truncate 32)))).truncate 32 = x4.truncate 32 by bv_solve]; exact hx4)
      hdv hcur1_le hcur1_drop hres hpa hsa hpout hsout); dsimp only [PpkState]; iFrame!)
    (iApply (ppk_b98_check c sd padEnd h344 hpadEnd hd32 hbs_cap hbnd hmro ppk0 hppk0 paCur saCur b0 rest rest x4 (b0.zeroExtend 64) hbs_eq
      hx4 hdv hrest_le hrest_drop hres hpa hsa hpout hsout); dsimp only [PpkState]; iFrame!)

end PpkDelim
end PpkInner

theorem ss_arm_tag9_b37 (wt : WireType) (x2 x4 : BitVec 64) (paCur saCur : Nat)
    (hmro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hx2 : x2.truncate 8 = BitVec.ofNat 8 wt.toNat) (hx4 : x4.truncate 32 = BitVec.ofNat 32 c.depth)
    (hd32 : c.depth < 2 ^ 32)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hres : c.res = mergeSessionStructureField c.depth sd 9 wt c.bs)
    (hpa : c.E.ssFieldP c.depth sd 9 wt c.bs ≤ paCur) (hsa : c.E.ssFieldS c.depth sd 9 wt c.bs ≤ saCur)
    (hpout : c.physOut ≤ paCur - c.E.ssFieldP c.depth sd 9 wt c.bs)
    (hsout : c.slotsOut ≤ saCur - c.E.ssFieldS c.depth sd 9 wt c.bs) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ SessionStructureOwn c.E.Block c.selfPtr .full sd ∗
      ProstBufCursorOwn c.bufPtrPtr c.slicePtr c.dataPtr c.bs ∗
      ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
      c.wp 37 [.i64 c.selfPtr, .i64 x2, .i64 c.bufPtrPtr, .i64 x4] := by
  iStart as [#hctx [hab [hsd [hcur [hdata hheap]]]]]
  iDestruct (unpack_session_ppk c.E.Block c.selfPtr sd) with [hsd] as [%h344 [hss hopt]]
  cases hppk : sd.pendingPreKey with
  | some ppk =>
    iDestruct (unpack_opt_ppk_some c.E.Block c.selfPtr ppk) with [hopt] as ⟨%padEnd, %hp, hbk, hpid, hts, hspkid, hpadEnd⟩
    obtain ⟨_, hpadEnd_len⟩ := hp
    rw [rustVecU8Own_unfold]
    iDestruct hbk as ⟨%cap, %bp, %hpv, hcap, hbp, hlen, hbufM⟩
    obtain ⟨h24, hle, hc63, hbp_ne, hbp_bd⟩ := hpv
    dsimp only [ptsToU64]
    wp_steps; wp_branch hne
    · iApply (ppk_b39_delim c sd padEnd h344 hpadEnd_len hd32 hbs_cap hbnd hmro
        ppk (by rw [hppk]; rfl) paCur saCur wt x2 x4 hx2 hx4 hres hpa hsa hpout hsout)
      dsimp only [PpkOwn]
      iSplitL []; · iExact #hctx
      iSplitL [hab]; · iExact hab
      iSplitR [hcur hdata hheap]; swap; · iFrame!
      iSplitL [hss]; · iExact hss
      iSplitL [hcap hbp hlen hbufM]
      · rw [rustVecU8Own_unfold]; iExists cap; iExists bp
        iSplitL []; · iPureIntro; exact ⟨h24, hle, hc63, hbp_ne, hbp_bd⟩
        rw [show c.selfPtr + BitVec.ofNat 64 (248 + 8) = (c.selfPtr + 0xf8#64) + 8#64 by bv_omega,
            show c.selfPtr + BitVec.ofNat 64 (248 + 16) = (c.selfPtr + 0xf8#64) + 16#64 by bv_omega]
        dsimp only [ptsToU64]; iFrame!
      iFrame!
    · exfalso; dsimp only [Arm64.ConditionHolds] at hne; rw [cap_add1_ne_zero cap hc63] at hne; cases hne
  | none =>
    dsimp only [OptPendingPreKeyOwn]
    iDestruct hopt as ⟨%tail, %hp, hnic, htail⟩
    obtain ⟨_, htail_len⟩ := hp
    dsimp only [ptsToU64]
    wp_steps; wp_branch hne
    · exfalso; exact absurd hne (by decide)
    · rw [show c.selfPtr + BitVec.ofNat 64 (248 + 8) = (c.selfPtr + 0xf8#64) + 8#64 by bv_omega]
      iMod (ptsTo_forget_bytes (c.selfPtr + 0xf8#64 + 8#64) tail 40 htail_len) with [htail] as htailU
      iDestruct (Entails.of_eq (uninit40_split_ppk (c.selfPtr + 0xf8#64))) with [htailU] as
        [hu100 [hu108 [hu110 [hu114 [hu118 [hu120 hu124]]]]]]
      rw [show (c.selfPtr + 0xf8#64) + 16#64 = c.selfPtr + 0x108#64 by bv_omega,
          show (c.selfPtr + 0xf8#64) + 24#64 = c.selfPtr + 0x110#64 by bv_omega,
          show (c.selfPtr + 0xf8#64) + 28#64 = c.selfPtr + 0x114#64 by bv_omega,
          show (c.selfPtr + 0xf8#64) + 32#64 = c.selfPtr + 0x118#64 by bv_omega,
          show (c.selfPtr + 0xf8#64) + 40#64 = c.selfPtr + 0x120#64 by bv_omega,
          show (c.selfPtr + 0xf8#64) + 44#64 = c.selfPtr + 0x124#64 by bv_omega]
      iMod (ptsTo_forget_u64 (c.selfPtr + 0xf8#64) vecNoneNicheWord) with [hnic] as huf8
      iDestruct (Entails.of_eq (ptsToUninit_add (addr := c.selfPtr + 0xf8#64) (m := 8) (n := 8) (by decide)).symm)
        with [huf8 hu100] as huf8_16
      iMaterialize hu114 as ⟨%padId, %hpadId, hpadIdM⟩
      iMaterialize hu124 as ⟨%padEnd, %hpadEnd, hpadEndM⟩
      wp_steps; wp_jump
      have hvec0 := pack_empty_vec_u8 c.E.Block (c.selfPtr + 0xf8#64) (add_off_bound h344 (by decide))
      simp only [ptsToU64, show (c.selfPtr + 0xf8#64) + 8#64 = c.selfPtr + BitVec.ofNat 64 (248 + 8) by bv_omega,
                 show (c.selfPtr + 0xf8#64) + 16#64 = c.selfPtr + 0x108#64 by bv_omega] at hvec0
      iApply (AtomSep.sepImp_mp_symm (RustVecU8Own c.E.Block (c.selfPtr + 0xf8#64) .full []) _)
      iSplitR [hab hss hu110 hpadIdM hu118 hu120 hpadEndM hcur hdata hheap]
      · iApply (hvec0); iFrame!
      iIntros hbk
      iDestruct (pack_optPpkId_none c.selfPtr padId hpadId) with [hu110 hpadIdM] as hpid
      iApply (ppk_b39_delim c sd padEnd h344 hpadEnd hd32 hbs_cap hbnd hmro
        emptyPendingPreKey (by rw [hppk]; rfl) paCur saCur wt x2 x4 hx2 hx4 hres hpa hsa hpout hsout)
      dsimp only [PpkOwn, emptyPendingPreKey, ptsToU64, ptsToU32]; iFrame!

end PpkArm

end LibsignalBinary.Proofs.Protocol.SessionMerge4VDecPpk
