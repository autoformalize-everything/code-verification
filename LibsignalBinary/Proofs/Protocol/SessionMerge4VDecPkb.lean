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
# VDec V2 Tag 14 (`pending_kyber_pre_key`) Arm (`SessionMerge4VDecPkb`)

Proves tag `14` (`B15..B20, B48, B52, B56..B59, B64..B68, B73..B94, B139..B140, B143, B145, B147,
B151..B153, B159..B162`) of `SessionStructure::merge_field` over
`GeneratedLean.VDec.SessionStructMergeFieldDecomp` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionMerge4VDecPkb

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep.ABI.V2 (CallSig CallSpec FnSpecAt RegLoc AbiVal fnSpecAt_of_abiCallOk_ofAbiSpec)
open AtomSep (SepProp SepPersistent Dfrac Entails emp ptsTo ptsToU32 ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add ptsTo_uninit_of_full length_leBytes64 length_leBytes32
  bupd_mono bupd_frame_r pure_sepConj_intro_left pure_sepConj_elim_left
  sepExists_intro sepConj_mono_left sepConj_assoc)
open AtomSep.ObjLink (LinkPlacement)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint decodeKey mergeBytes)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own
  VecProtoChainOwn OptProtoChainOwn OptPendingPreKeyOwn OptPendingKyberOwn
  ProtoPendingKyberData ProtoSessionData SessionStructureOwn
  ProstStackEntry ProstKindNonOwning ProstDecodeErrorInnerOwn)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn ProstDecodeErr0Own)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (ofNat64_toNat)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (PROTO_LEN_CAP emptyPendingKyber
  mergeInt32 skipUnknownAt decodeSubmessageLoop mergeLengthDelimited
  mergePendingKyberField mergeSessionStructureField)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (ProstDecodeErrLeOwn
  prostDecodeErrLe_of_err0 prostKindNonOwning_of_word mergePendingKyberField_some_drop)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (ofNat64_eq_zero_iff
  decodeKey_none_of_hi32 decodeKey_none_of_wt_ge6 decodeKey_none_of_tag0 decodeKey_some_of_valid)
open LibsignalBinary.Proofs.Protocol.SessionMerge3b (proto_cap_lt64)
open LibsignalBinary.Proofs.Protocol.SessionMerge3e (ptsTo_sub_cons_u8 ptsTo_sub_last_u8
  fast1_cursor_advance_u64 slice_varint_cursor_advance_u64 pack_cursor_u64 pack_empty_vec_u8
  decodeKey_none_of_varint_none)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs (genLoopCost genDelimitedCost
  uSubDecodeVarintSliceSpec uSubDecodeVarintSlowSpec uSubInt32MergeSpec uSubBytesMergeSpec
  uSubSkipFieldSpec ProtoMergeEnv)
open LibsignalBinary.Proofs.Protocol.SessionMerge4a (add_off_bound)
open LibsignalBinary.Proofs.Protocol.VDecV2Base (v2Target)
open LibsignalBinary.Proofs.Protocol.SessionMerge4VDecBase (g0 g1 g2 g3 g4 g5
  ssCfg ssTarget checkCall_ss SSCtx
  ptsTo_forget_u64 ptsTo_forget_bytes ptsTo_forget_cursor ptsTo_forget_sliceRef
  uninit16_split_8_8 uninit152_split_8_144 uninit152_split_48_104 uninit152_split_24_128
  uninit152_split_8_8_8_128 uninit48_split_8_8_32 uninit48_split_8_1_1_38
  forget_slice16_pair forget_res24_ok_152 forget_res24_err_152
  ptsTo_join_pair_pad32 ptsTo_join_wt_pad38 ptsToU64_zero_split ptsToU64_one_split
  err0_peek_nz sub_w32_one cap_add1_ne_zero rustVecU8Own_unfold
  lsb7_false_of_sext32_zext64_lsb31_false lsb7_of_sext64_getElem decodeVarint_fast1
  signExtend64_eq_zeroExtend64 wt_eq_lengthDelimited_of_ne
  genLoopCost_err_ge genLoopCost_of_decodeKey_none genLoopCost_of_decodeKey_some
  genDelimitedCost_err_ge key_tag_eq_of_sub_eq key_tag_ne_of_sub_ne bv64_sub_of_le
  uErrPushSpec u_err_push_ok
  ss_b142_ok ss_b71_err_le2 ss_b71_err_cap4 ss_b70_err ss_b69_err)
open GeneratedLean.VDec.SessionStructMergeFieldDecomp (sessionStructMergeFieldMachCFG)

attribute [local irreducible] ProtoMergeEnv.ssSubStack

/-! ## 1. Layout Helpers -/

private def SsWithoutPkbOwn (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (sd : ProtoSessionData) : SepProp :=
  RustVecU8Own block ptr .full sd.localIdentityPublic ∗
  RustVecU8Own block (ptr + 0x18#64) .full sd.remoteIdentityPublic ∗
  RustVecU8Own block (ptr + 0x30#64) .full sd.rootKey ∗
  VecProtoChainOwn block (ptr + 0x48#64) .full sd.receiverChains ∗
  RustVecU8Own block (ptr + 0x60#64) .full sd.aliceBaseKey ∗
  RustVecU8Own block (ptr + 0x78#64) .full sd.pqRatchetState ∗
  OptProtoChainOwn block (ptr + 0x90#64) .full sd.senderChain ∗
  OptPendingPreKeyOwn block (ptr + 0xf8#64) .full sd.pendingPreKey ∗
  ptsToU32 (ptr + 0x148#64) .full sd.sessionVersion ∗
  ptsToU32 (ptr + 0x14c#64) .full sd.previousCounter ∗
  ptsToU32 (ptr + 0x150#64) .full sd.remoteRegistrationId ∗
  ptsToU32 (ptr + 0x154#64) .full sd.localRegistrationId

private theorem unpack_session_pkb (block : BitVec 64 → Nat → SepProp) (ptr : BitVec 64)
    (sd : ProtoSessionData) :
    SessionStructureOwn block ptr .full sd ⊢
      ⌜ptr.toNat + 344 ≤ 2 ^ 64⌝ ∗ SsWithoutPkbOwn block ptr sd ∗
        OptPendingKyberOwn block (ptr + 0x128#64) .full sd.pendingKyberPreKey := by
  unfold SessionStructureOwn SsWithoutPkbOwn
  exact pure_sepConj_elim_left fun h344 => pure_sepConj_intro_left h344 (by sep_frame)

private theorem pack_session_with_pkb (block : BitVec 64 → Nat → SepProp) (selfPtr : BitVec 64)
    (sd : ProtoSessionData) (pkb : ProtoPendingKyberData) (pad : List (BitVec 8))
    (h344 : selfPtr.toNat + 344 ≤ 2 ^ 64) (hpad4 : pad.length = 4) :
    (SsWithoutPkbOwn block selfPtr sd ∗
     RustVecU8Own block (selfPtr + 0x128#64) .full pkb.ciphertext ∗
     ptsToU32 (selfPtr + 0x140#64) .full pkb.preKeyId ∗
     ptsTo (selfPtr + 0x144#64) .full pad) ⊢
    SessionStructureOwn block selfPtr .full { sd with pendingKyberPreKey := some pkb } := by
  have hpkb32 := add_off_bound h344 (off := 0x128) (sz := 32) (by decide)
  have hopt : (RustVecU8Own block (selfPtr + 0x128#64) .full pkb.ciphertext ∗
      ptsToU32 (selfPtr + 0x140#64) .full pkb.preKeyId ∗
      ptsTo (selfPtr + 0x144#64) .full pad) ⊢
      OptPendingKyberOwn block (selfPtr + 0x128#64) .full (some pkb) := by
    unfold OptPendingKyberOwn
    refine Entails.trans ?_ (sepExists_intro _ pad)
    simp only [show (selfPtr + 0x128#64) + 24#64 = selfPtr + 0x140#64 by bv_omega,
               show (selfPtr + 0x128#64) + 28#64 = selfPtr + 0x144#64 by bv_omega]
    exact pure_sepConj_intro_left ⟨hpkb32, hpad4⟩ Entails.rfl
  sep_rw [hopt]; unfold SessionStructureOwn SsWithoutPkbOwn; dsimp only
  exact pure_sepConj_intro_left h344 (by sep_frame)

attribute [local irreducible] SsWithoutPkbOwn

private theorem opt_pkb_none_to_init (p : BitVec 64) (tail : List (BitVec 8)) (ht24 : tail.length = 24) :
    (ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full tail) ⊢
      |==> (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗
        ptsToUninit (p + 24#64) 4 ∗ ptsTo (p + 28#64) .full (tail.drop 20)) := by
  have ht20 : (tail.take 20).length = 20 := by simp [ht24]
  have h1 : ptsTo (p + 8#64) .full tail =
      (ptsTo (p + 8#64) .full (tail.take 20) ∗ ptsTo (p + 28#64) .full (tail.drop 20)) := by
    conv_lhs => rw [(List.take_append_drop 20 tail).symm]
    rw [ptsTo_append (by simp [ht24]), ht20, show (p + 8#64) + 20#64 = p + 28#64 by bv_omega]
  have h2 : (ptsToU64 p .full vecNoneNicheWord ∗ ptsTo (p + 8#64) .full (tail.take 20)) =
      ptsTo p .full (leBytes64 vecNoneNicheWord ++ tail.take 20) := by
    rw [ptsTo_append (by rw [length_leBytes64, ht20]; decide), length_leBytes64]; rfl
  rw [h1, ← sepConj_assoc, h2]
  refine Entails.trans (sepConj_mono_left _ (ptsTo_uninit_of_full p _))
    (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
  rw [show (leBytes64 vecNoneNicheWord ++ tail.take 20).length = 28 by simp [ht20]]
  rw [ptsToUninit_add (addr := p) (m := 24) (n := 4) (by decide),
      ptsToUninit_add (addr := p) (m := 16) (n := 8) (by decide),
      ptsToUninit_add (addr := p) (m := 8) (n := 8) (by decide)]
  sep_perm

/-! ## 2. Inner Error Push, Field Loop & Delimited Entry (`B15..B20, B58, B67, B75..B89, B153`) -/

section PkbArm
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  (c : SSCtx onExit pl ctx) (sd : ProtoSessionData)

private abbrev PkbOwn (pkb : ProtoPendingKyberData) (pad : List (BitVec 8)) : SepProp :=
  SsWithoutPkbOwn c.E.Block c.selfPtr sd ∗
  RustVecU8Own c.E.Block (c.selfPtr + 0x128#64) .full pkb.ciphertext ∗
  ptsToU32 (c.selfPtr + 0x140#64) .full pkb.preKeyId ∗
  ptsTo (c.selfPtr + 0x144#64) .full pad

private abbrev PkbState (pkb : ProtoPendingKyberData) (pad : List (BitVec 8))
    (cur : List (BitVec 8)) (pa sa : Nat) : SepProp :=
  □ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ PkbOwn c sd pkb pad ∗ c.cur cur ∗
    ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap pa sa

private theorem pack_pkbOwn (pkb : ProtoPendingKyberData) (pad : List (BitVec 8))
    (h344 : c.selfPtr.toNat + 344 ≤ 2 ^ 64) (hpad4 : pad.length = 4) :
    PkbOwn c sd pkb pad ⊢ SessionStructureOwn c.E.Block c.selfPtr .full { sd with pendingKyberPreKey := some pkb } :=
  pack_session_with_pkb c.E.Block c.selfPtr sd pkb pad h344 hpad4

section PkbInner
variable (pad : List (BitVec 8))
  (h344 : c.selfPtr.toNat + 344 ≤ 2 ^ 64) (hpad4 : pad.length = 4)
  (hd32 : c.depth < 2 ^ 32)
  (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)

include h344 hpad4 in
private theorem pkb_b153_err (errPtr mPtr fPtr : BitVec 64) (pkb : ProtoPendingKyberData)
    (errP0 errS0 : Nat) (hres : c.res = none)
    (hpa : c.physOut + c.E.errPushP ≤ errP0) (hsa : c.slotsOut + c.E.errPushS ≤ errS0) :
    (□ ctx ∗ ptsToU64 (c.ab 0) .full errPtr ∗ ptsToUninit (c.ab 0 + 8#64) 144 ∗
      PkbOwn c sd pkb pad ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
      ProstDecodeErr0Own c.E.Block errPtr ∗ c.E.ErrHeap 0 errP0 errS0) ⊢
      c.wp 153 [.i64 mPtr, .i64 fPtr] := by
  let ent : ProstStackEntry := ⟨mPtr, 18#64, fPtr, 10#64⟩
  ss_sub_err_push ent hres (iDestruct (pack_pkbOwn c sd pkb pad h344 hpad4) with [hsub] as hsd)
    ss_b71_err_cap4 { sd with pendingKyberPreKey := some pkb }

section PkbLoop
variable (targetRem : Nat) (d1 : BitVec 64) (hd1_eq : d1.truncate 32 = BitVec.ofNat 32 (c.depth - 1))

include h344 hpad4 hbs_cap hbnd in
private theorem pkb_b89_tag2 (wt : WireType) (tag : Nat) (key : BitVec 64)
    (pkb : ProtoPendingKyberData) (cur1 : List (BitVec 8)) (paCur saCur : Nat) (htag2 : tag = 2)
    (hwt_bv : (BitVec.zeroExtend 64 ((key &&& 7#64).truncate 32)).truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hcur1_le : cur1.length ≤ c.bs.length) (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length))
    (hbp_ge : c.E.bytesP wt cur1 ≤ paCur) (hbs_ge : c.E.bytesS wt cur1 ≤ saCur)
    (herr_field : mergePendingKyberField (c.depth - 1) pkb tag wt cur1 = none →
      c.res = none ∧ c.physOut + c.E.pkbFieldP pkb tag wt cur1 ≤ paCur ∧
        c.slotsOut + c.E.pkbFieldS pkb tag wt cur1 ≤ saCur)
    (hcont : ∀ (pkb1 : ProtoPendingKyberData) (cur2 : List (BitVec 8)) (pa1 sa1 : Nat),
      mergePendingKyberField (c.depth - 1) pkb tag wt cur1 = some (pkb1, cur2) →
      cur2.length ≤ c.bs.length → cur2 = c.bs.drop (c.bs.length - cur2.length) → cur2.length ≤ cur1.length →
      paCur - c.E.pkbFieldP pkb tag wt cur1 ≤ pa1 → saCur - c.E.pkbFieldS pkb tag wt cur1 ≤ sa1 →
      PkbState c sd pkb1 pad cur2 pa1 sa1 ⊢
        c.wp 75 [.i64 c.bufPtrPtr, .i64 (BitVec.ofNat 64 targetRem), .i64 c.selfPtr, .i64 d1]) :
    PkbState c sd pkb pad cur1 paCur saCur ⊢
      c.wp 89 [.i64 c.selfPtr, .i64 (key &&& 7#64), .i64 c.bufPtrPtr,
        .i64 (BitVec.ofNat 64 targetRem), .i64 d1] := by
  dsimp only [PkbState, PkbOwn]
  iStart as [#hctx [hab [[hss [hct [hpkid hpad]]] [hcur [hdata hheap]]]]]
  ss_sub_bytes_call hct (c.selfPtr + 0x128#64) pkb.ciphertext (
    have hmf_n : mergePendingKyberField (c.depth - 1) pkb tag wt cur1 = none := by rw [htag2]; simp [mergePendingKyberField, hm]
    obtain ⟨hres, hpo, hso⟩ := herr_field hmf_n
    rw [htag2] at hpo hso; simp only [ProtoMergeEnv.pkbFieldP, ProtoMergeEnv.pkbFieldS] at hpo hso
    wp_steps; wp_jump
    iDestruct (Entails.of_eq (uninit152_split_8_144 (c.ab 0))) with [hab] as [hab0 hab8]
    wp_steps; wp_jump
    iApply (pkb_b153_err c sd pad h344 hpad4 r0 _ _ pkb
      (paCur - c.E.bytesP wt cur1 + c.E.errPushP) (saCur - c.E.bytesS wt cur1 + c.E.errPushS)
      hres (by omega) (by omega))
    dsimp only [PkbOwn]; iFrame!
  ) (
    wp_steps; wp_jump
    have hmf_s : mergePendingKyberField (c.depth - 1) pkb tag wt cur1 = some ({ pkb with ciphertext := vNew }, cur2) := by
      rw [htag2]; simp [mergePendingKyberField, hm]
    obtain ⟨k, _, hk⟩ := mergePendingKyberField_some_drop hmf_s
    have hcur2_le1 : cur2.length ≤ cur1.length := by rw [hk, List.length_drop]; omega
    iApply (hcont { pkb with ciphertext := vNew } cur2
      (paCur - c.E.bytesP wt cur1) (saCur - c.E.bytesS wt cur1) hmf_s hcur2_le hcur2_drop hcur2_le1
      (by rw [htag2]; simp only [ProtoMergeEnv.pkbFieldP]; omega)
      (by rw [htag2]; simp only [ProtoMergeEnv.pkbFieldS]; omega))
    dsimp only [PkbState, PkbOwn]; iFrame!)

include h344 hpad4 hd32 hbs_cap hbnd hd1_eq in
private theorem pkb_b84_dispatch (fuel : Nat) (key : BitVec 64)
    (pkb : ProtoPendingKyberData) (b0 : BitVec 8) (rest cur1 : List (BitVec 8)) (paCur saCur : Nat)
    (hnot_le : ¬ (b0 :: rest).length ≤ targetRem) (hdv : decodeVarint (b0 :: rest) = some (key, cur1))
    (hcur1_le : cur1.length ≤ c.bs.length) (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length))
    (hpa_in : genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldP c.E.errP targetRem (fuel + 1) pkb (b0 :: rest) ≤ paCur)
    (hsa_in : genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldS c.E.errS targetRem (fuel + 1) pkb (b0 :: rest) ≤ saCur)
    (hpa_ve : c.E.errP ≤ paCur) (hsa_ve : c.E.errS ≤ saCur)
    (herr_out : decodeSubmessageLoop (mergePendingKyberField (c.depth - 1)) targetRem (fuel + 1) pkb (b0 :: rest) = none →
      c.res = none ∧
      c.physOut ≤ paCur - genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldP c.E.errP targetRem (fuel + 1) pkb (b0 :: rest) ∧
      c.slotsOut ≤ saCur - genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldS c.E.errS targetRem (fuel + 1) pkb (b0 :: rest))
    (hcontinue : ∀ (tag : Nat) (wt : WireType) (pkb1 : ProtoPendingKyberData) (cur2 : List (BitVec 8)) (pa1 sa1 : Nat),
      decodeKey (b0 :: rest) = some ((tag, wt), cur1) →
      mergePendingKyberField (c.depth - 1) pkb tag wt cur1 = some (pkb1, cur2) →
      cur2.length ≤ c.bs.length → cur2 = c.bs.drop (c.bs.length - cur2.length) → cur2.length ≤ cur1.length →
      paCur - c.E.pkbFieldP pkb tag wt cur1 ≤ pa1 → saCur - c.E.pkbFieldS pkb tag wt cur1 ≤ sa1 →
      PkbState c sd pkb1 pad cur2 pa1 sa1 ⊢
        c.wp 75 [.i64 c.bufPtrPtr, .i64 (BitVec.ofNat 64 targetRem), .i64 c.selfPtr, .i64 d1]) :
    PkbState c sd pkb pad cur1 paCur saCur ⊢
      c.wp 84 [.i64 key, .i64 c.selfPtr, .i64 c.bufPtrPtr, .i64 d1, .i64 (BitVec.ofNat 64 targetRem)] := by
  have ⟨hep, hes⟩ := c.E.err_sum_eq
  dsimp only [PkbState, PkbOwn]
  iStart as [#hctx [hab [[hss [hct [hpkid hpad]]] [hcur [hdata hheap]]]]]
  ss_sub_key_dispatch (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldP c.E.pkbFieldS pkb
    ss_b70_err ss_b69_err { sd with pendingKyberPreKey := some pkb }
    (iDestruct (pack_session_with_pkb c.E.Block c.selfPtr sd pkb pad h344 hpad4) with [hss hct hpkid hpad] as hsd) (
    wp_steps; wp_branch ht1
    · have htag1 : tag = 1 :=
        key_tag_eq_of_sub_eq htag_eq32 (by decide)
          (by have h0 := ht1; simp only [AtomSep.conditionHolds_EQ_subPState, beq_iff_eq] at h0; clear *- h0; bv_solve)
      ss_sub_scalar_call 8 SSCtx.int32MergeSpec uSubInt32MergeSpec sub_int32_merge_ok hpkid (c.selfPtr + 0x140#64) pkb.preKeyId mergeInt32 (
        have hmf_n : mergePendingKyberField (c.depth - 1) pkb tag wt cur1 = none := by rw [htag1]; simp [mergePendingKyberField, hm]
        obtain ⟨hres, hpo, hso⟩ := herr_field hmf_n
        rw [htag1] at hpo hso; simp only [ProtoMergeEnv.pkbFieldP, ProtoMergeEnv.pkbFieldS] at hpo hso
        iDestruct (Entails.of_eq (uninit152_split_8_144 (c.ab 0))) with [hab] as [hab0 hab8]
        wp_steps; wp_jump
        iApply (pkb_b153_err c sd pad h344 hpad4 r0 _ _ pkb (paCur - c.E.err72P) (saCur - c.E.err72S) hres (by omega) (by omega))
        dsimp only [PkbOwn]; iFrame!
      ) (
        wp_steps; wp_jump
        have hmf_s : mergePendingKyberField (c.depth - 1) pkb tag wt cur1 = some ({ pkb with preKeyId := vNew }, cur2) := by
          rw [htag1]; simp [mergePendingKyberField, hm]
        obtain ⟨k, _, hk⟩ := mergePendingKyberField_some_drop hmf_s
        have hcur2_le1 : cur2.length ≤ cur1.length := by rw [hk, List.length_drop]; omega
        iApply (hcontinue tag wt { pkb with preKeyId := vNew } cur2 paCur saCur hdk_s hmf_s hcur2_le hcur2_drop hcur2_le1 (by omega) (by omega))
        dsimp only [PkbState, PkbOwn]; iFrame!)
    · have htag_ne1 : tag ≠ 1 := key_tag_ne_of_sub_ne htag_eq32 (fun h => by simp [h] at ht1)
      wp_steps; wp_branch ht2
      · have htag_ne2 : tag ≠ 2 := key_tag_ne_of_sub_ne htag_eq32 (fun h => by simp [h] at ht2)
        have hmf_skip : mergePendingKyberField (c.depth - 1) pkb tag wt cur1 =
            (skipUnknownAt (c.depth - 1) tag wt cur1).map fun r' => (pkb, r') := by
          unfold mergePendingKyberField; match tag, htag_ne1, htag_ne2 with
          | 1, h, _ => exact absurd rfl h | 2, _, h => exact absurd rfl h | 0, _, _ | _ + 3, _, _ => rfl
        have hfp_sk : c.E.pkbFieldP pkb tag wt cur1 = c.E.errP := by
          unfold ProtoMergeEnv.pkbFieldP; match tag, htag_ne2 with | 2, h => exact absurd rfl h | 0, _ | 1, _ | _ + 3, _ => rfl
        have hfs_sk : c.E.pkbFieldS pkb tag wt cur1 = c.E.errS := by
          unfold ProtoMergeEnv.pkbFieldS; match tag, htag_ne2 with | 2, h => exact absurd rfl h | 0, _ | 1, _ | _ + 3, _ => rfl
        ss_sub_skip_call wp_steps (
          have hmf_n : mergePendingKyberField (c.depth - 1) pkb tag wt cur1 = none := by rw [hmf_skip, hsk]; rfl
          obtain ⟨hres, hpo, hso⟩ := herr_field hmf_n
          rw [hfp_sk] at hpo; rw [hfs_sk] at hso
          iDestruct (prostDecodeErrLe_of_err0 c.E.Block 2 r0) with [herr0] as herr
          iDestruct (pack_session_with_pkb c.E.Block c.selfPtr sd pkb pad h344 hpad4) with [hss hct hpkid hpad] as hsd
          iApply (ss_b71_err_le2 c 0 r0 { sd with pendingKyberPreKey := some pkb }
            (paCur - c.E.err72P) (saCur - c.E.err72S) hres (by decide) (by omega) (by omega))
          dsimp only [SSCtx.errRest]; iFrame!
        ) (
          have hmf_s : mergePendingKyberField (c.depth - 1) pkb tag wt cur1 = some (pkb, cur2) := by rw [hmf_skip, hsk]; rfl
          obtain ⟨k, _, hk⟩ := mergePendingKyberField_some_drop hmf_s
          have hcur2_le1 : cur2.length ≤ cur1.length := by rw [hk, List.length_drop]; omega
          iApply (hcontinue tag wt pkb cur2 paCur saCur hdk_s hmf_s hcur2_le hcur2_drop hcur2_le1 (by omega) (by omega))
          dsimp only [PkbState, PkbOwn]; iFrame!)
      · have htag2 : tag = 2 :=
          key_tag_eq_of_sub_eq htag_eq32 (by decide)
            (by have h0 := ht2; simp only [AtomSep.conditionHolds_NE_subPState, bne_eq_false_iff_eq] at h0; clear *- h0; bv_solve)
        have hbp_ge : c.E.bytesP wt cur1 ≤ paCur := by
          rw [hcostP_eq, htag2] at hpa_in; simp only [ProtoMergeEnv.pkbFieldP] at hpa_in; omega
        have hbs_ge : c.E.bytesS wt cur1 ≤ saCur := by
          rw [hcostS_eq, htag2] at hsa_in; simp only [ProtoMergeEnv.pkbFieldS] at hsa_in; omega
        iApply (pkb_b89_tag2 c sd pad h344 hpad4 hbs_cap hbnd targetRem d1 wt tag key pkb cur1 paCur saCur
          htag2 hwt_bv hcur1_le hcur1_drop hbp_ge hbs_ge herr_field
          (fun pkb1 cur2 pa1 sa1 hmf hle2 hdrop2 hle1 hpa1 hsa1 =>
            hcontinue tag wt pkb1 cur2 pa1 sa1 hdk_s hmf hle2 hdrop2 hle1 hpa1 hsa1))
        dsimp only [PkbState, PkbOwn]; iFrame!)

include h344 hpad4 hbs_cap hbnd in
private theorem pkb_b80_slice (fuel : Nat) (pkb : ProtoPendingKyberData) (b0 : BitVec 8)
    (rest : List (BitVec 8)) (paCur saCur : Nat)
    (hbp8 : c.bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (hsl16 : c.slicePtr.toNat + 16 ≤ 2 ^ 64)
    (hcur_le : (b0 :: rest).length ≤ c.bs.length) (hdrop : b0 :: rest = c.bs.drop (c.bs.length - (b0 :: rest).length))
    (hnot_le : ¬ (b0 :: rest).length ≤ targetRem)
    (hsafe : 11 ≤ (b0 :: rest).length ∨ ((b0 :: rest).getLast (List.cons_ne_nil _ _)).getLsbD 7 = false)
    (hpa_in : genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldP c.E.errP targetRem (fuel + 1) pkb (b0 :: rest) ≤ paCur)
    (hsa_in : genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldS c.E.errS targetRem (fuel + 1) pkb (b0 :: rest) ≤ saCur)
    (hpa_ve : c.E.errP ≤ paCur) (hsa_ve : c.E.errS ≤ saCur)
    (herr_out : decodeSubmessageLoop (mergePendingKyberField (c.depth - 1)) targetRem (fuel + 1) pkb (b0 :: rest) = none →
      c.res = none ∧
      c.physOut ≤ paCur - genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldP c.E.errP targetRem (fuel + 1) pkb (b0 :: rest) ∧
      c.slotsOut ≤ saCur - genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldS c.E.errS targetRem (fuel + 1) pkb (b0 :: rest))
    (hB84 : ∀ (key : BitVec 64) (cur1 : List (BitVec 8)),
      decodeVarint (b0 :: rest) = some (key, cur1) →
      cur1.length ≤ c.bs.length → cur1 = c.bs.drop (c.bs.length - cur1.length) →
      PkbState c sd pkb pad cur1 paCur saCur ⊢
        c.wp 84 [.i64 key, .i64 c.selfPtr, .i64 c.bufPtrPtr, .i64 d1, .i64 (BitVec.ofNat 64 targetRem)]) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ PkbOwn c sd pkb pad ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗
      ptsToU64 c.slicePtr .full (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1))) ∗
      ptsToU64 (c.slicePtr + 8#64) .full (BitVec.ofNat 64 (rest.length + 1)) ∗
      ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
      c.wp 80 [.i64 (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1))),
        .i64 (BitVec.ofNat 64 (rest.length + 1)), .i64 c.slicePtr, .i64 c.selfPtr,
        .i64 c.bufPtrPtr, .i64 d1, .i64 (BitVec.ofNat 64 targetRem)] := by
  ss_sub_loop_slice (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldP c.E.pkbFieldS pkb
    (iApply (hB84 vOut cur1 hdv hcur1_le hcur1_drop); dsimp only [PkbState]; iFrame!)
    ss_b71_err_le2 { sd with pendingKyberPreKey := some pkb }
    (iDestruct (pack_pkbOwn c sd pkb pad h344 hpad4) with [hsub] as hsd)

include h344 hpad4 hd32 hbs_cap hbnd hd1_eq in
private theorem pkb_loop_b75 (hrem_le : targetRem ≤ c.bs.length) :
    ∀ (fuel : Nat) (pkb : ProtoPendingKyberData) (cur : List (BitVec 8)) (paCur saCur : Nat),
      cur.length - targetRem < fuel →
      cur.length ≤ c.bs.length → cur = c.bs.drop (c.bs.length - cur.length) →
      genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldP c.E.errP targetRem fuel pkb cur ≤ paCur →
      genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldS c.E.errS targetRem fuel pkb cur ≤ saCur →
      (decodeSubmessageLoop (mergePendingKyberField (c.depth - 1)) targetRem fuel pkb cur = none →
        c.res = none ∧
        c.physOut ≤ paCur - genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldP c.E.errP targetRem fuel pkb cur ∧
        c.slotsOut ≤ saCur - genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldS c.E.errS targetRem fuel pkb cur) →
      (∀ pkb' cur', decodeSubmessageLoop (mergePendingKyberField (c.depth - 1)) targetRem fuel pkb cur = some (pkb', cur') →
        c.res = some ({ sd with pendingKyberPreKey := some pkb' }, cur') ∧
        c.physOut ≤ paCur - genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldP c.E.errP targetRem fuel pkb cur ∧
        c.slotsOut ≤ saCur - genLoopCost (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldS c.E.errS targetRem fuel pkb cur) →
      PkbState c sd pkb pad cur paCur saCur ⊢
        c.wp 75 [.i64 c.bufPtrPtr, .i64 (BitVec.ofNat 64 targetRem), .i64 c.selfPtr, .i64 d1] := by
  have hbs_lt64 : c.bs.length < 2 ^ 64 := proto_cap_lt64 hbs_cap
  have hrem_lt64 : targetRem < 2 ^ 64 := by omega
  have ⟨hep, hes⟩ := c.E.err_sum_eq
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ hlt; omega
  | succ fuel ih =>
    intro pkb cur paCur saCur hfuel hcur_le hdrop hpa_in hsa_in herr_out hok_out
    have hB84 : ∀ (b0 : BitVec 8) (rest : List (BitVec 8)), cur = b0 :: rest →
        ¬ (b0 :: rest).length ≤ targetRem → c.E.errP ≤ paCur → c.E.errS ≤ saCur →
        ∀ (key : BitVec 64) (cur1 : List (BitVec 8)),
          decodeVarint (b0 :: rest) = some (key, cur1) →
          cur1.length ≤ c.bs.length → cur1 = c.bs.drop (c.bs.length - cur1.length) →
          PkbState c sd pkb pad cur1 paCur saCur ⊢
            c.wp 84 [.i64 key, .i64 c.selfPtr, .i64 c.bufPtrPtr, .i64 d1, .i64 (BitVec.ofNat 64 targetRem)] := by
      intro b0 rest hcur_eq hnot_le hpa_ve hsa_ve key cur1 hdv hcur1_le hcur1_drop; subst hcur_eq
      have hcur1_lt := (LibsignalBinary.Proofs.Protocol.SessionMerge3a.decodeVarint_len_drop hdv).2.1
      exact pkb_b84_dispatch c sd pad h344 hpad4 hd32 hbs_cap hbnd targetRem d1 hd1_eq
        fuel key pkb b0 rest cur1 paCur saCur hnot_le hdv hcur1_le hcur1_drop hpa_in hsa_in hpa_ve hsa_ve herr_out
        (fun tag wt pkb1 cur2 pa1 sa1 hdk_s hmf hcur2_le hcur2_drop hcur2_le1 hpa1 hsa1 => by
          have hcp := genLoopCost_of_decodeKey_some (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldP
            c.E.errP targetRem fuel pkb (b0 :: rest) cur1 tag wt hnot_le hdk_s
          have hcs' := genLoopCost_of_decodeKey_some (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldS
            c.E.errS targetRem fuel pkb (b0 :: rest) cur1 tag wt hnot_le hdk_s
          rw [hmf] at hcp hcs'; dsimp only at hcp hcs'
          have hloop_step : decodeSubmessageLoop (mergePendingKyberField (c.depth - 1)) targetRem (fuel + 1) pkb (b0 :: rest) =
              decodeSubmessageLoop (mergePendingKyberField (c.depth - 1)) targetRem fuel pkb1 cur2 := by
            rw [decodeSubmessageLoop]; simp only [hnot_le, ↓reduceIte, hdk_s]; rw [hmf]
          exact ih pkb1 cur2 pa1 sa1 (by omega) hcur2_le hcur2_drop
            (by rw [hcp] at hpa_in; omega) (by rw [hcs'] at hsa_in; omega)
            (fun hn => by rw [← hloop_step] at hn; obtain ⟨hres, hpo, hso⟩ := herr_out hn; rw [hcp] at hpo; rw [hcs'] at hso; exact ⟨hres, by omega, by omega⟩)
            (fun p' c' hs => by rw [← hloop_step] at hs; obtain ⟨hres, hpo, hso⟩ := hok_out p' c' hs; rw [hcp] at hpo; rw [hcs'] at hso; exact ⟨hres, by omega, by omega⟩))
    dsimp only [PkbState]
    ss_sub_loop_step (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldP c.E.pkbFieldS pkb
      ss_b69_err ss_b71_err_le2 { sd with pendingKyberPreKey := some pkb }
      (iDestruct (pack_pkbOwn c sd pkb pad h344 hpad4) with [hsub] as hsd)
      (iApply (pkb_b80_slice c sd pad h344 hpad4 hbs_cap hbnd targetRem d1 fuel pkb b0 rest paCur saCur
        hbp8 hsl16 hcur_le hdrop hnot_le (Or.inl h11) hpa_in hsa_in hpa_ve hsa_ve herr_out (hB84 b0 rest rfl hnot_le hpa_ve hsa_ve));
        dsimp only [ptsToU64]; iFrame!)
      (iApply (pkb_b80_slice c sd pad h344 hpad4 hbs_cap hbnd targetRem d1 fuel pkb b0 rest paCur saCur
        hbp8 hsl16 hcur_le hdrop hnot_le (Or.inr hlast_lo) hpa_in hsa_in hpa_ve hsa_ve herr_out (hB84 b0 rest rfl hnot_le hpa_ve hsa_ve));
        dsimp only [ptsToU64]; iFrame!)
      (iApply (hB84 b0 rest rfl hnot_le hpa_ve hsa_ve vOut cur1 hdv hcur1_le hcur1_drop); dsimp only [PkbState]; iFrame!)
      (iApply (hB84 b0 rest rfl hnot_le hpa_ve hsa_ve (b0.zeroExtend 64) rest hdv hrest_le hrest_drop); dsimp only [PkbState]; iFrame!)

end PkbLoop

section PkbDelim
variable (pkb0 : ProtoPendingKyberData) (hpkb0 : pkb0 = sd.pendingKyberPreKey.getD emptyPendingKyber)
  (paCur saCur : Nat)

include h344 hpad4 hd32 hbs_cap hbnd hpkb0

private theorem pkb_b67_check (b0 : BitVec 8) (rest cur1 : List (BitVec 8)) (x4' subLen : BitVec 64)
    (hbs_eq : c.bs = b0 :: rest) (hx4' : x4'.truncate 32 = BitVec.ofNat 32 c.depth)
    (hdv : decodeVarint (b0 :: rest) = some (subLen, cur1))
    (hcur1_le : cur1.length ≤ c.bs.length) (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length))
    (hres : c.res = mergeSessionStructureField c.depth sd 14 .lengthDelimited c.bs)
    (hpa : c.E.ssFieldP c.depth sd 14 .lengthDelimited c.bs ≤ paCur)
    (hsa : c.E.ssFieldS c.depth sd 14 .lengthDelimited c.bs ≤ saCur)
    (hpout : c.physOut ≤ paCur - c.E.ssFieldP c.depth sd 14 .lengthDelimited c.bs)
    (hsout : c.slotsOut ≤ saCur - c.E.ssFieldS c.depth sd 14 .lengthDelimited c.bs) :
    PkbState c sd pkb0 pad cur1 paCur saCur ⊢
      c.wp 67 [.i64 c.bufPtrPtr, .i64 subLen, .i64 x4', .i64 c.selfPtr] := by
  dsimp only [PkbState]
  ss_sub_delim_check 14 (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldP c.E.pkbFieldS pkb0 hpkb0
    (fun (p', r) => ({ sd with pendingKyberPreKey := some p' }, r))
    { sd with pendingKyberPreKey := some pkb0 }
    (iDestruct (pack_pkbOwn c sd pkb0 pad h344 hpad4) with [hsub] as hsd)
    ss_b69_err (wp_steps; wp_jump; rw [hsub_eq])
    (iApply (pkb_loop_b75 c sd pad h344 hpad4 hd32 hbs_cap hbnd
      (cur1.length - subLen.toNat) (BitVec.zeroExtend 64 (x4'.truncate 32 - 1#32))
      (sub_w32_one x4' c.hd2 hd32 hx4') (by omega)
      (cur1.length + 1) pkb0 cur1 paCur saCur (by omega) hcur1_le hcur1_drop
      (by rw [hfp] at hpa; omega) (by rw [hfs] at hsa; omega)
      (fun hn => ⟨by rw [hres, hmf0, hbs_eq]; unfold mergeLengthDelimited; simp [hdv, Nat.not_lt.mpr hge, hn],
        by rw [hfp] at hpout; omega, by rw [hfs] at hsout; omega⟩)
      (fun p' c' hs => ⟨by rw [hres, hmf0, hbs_eq]; unfold mergeLengthDelimited; simp [hdv, Nat.not_lt.mpr hge, hs],
        by rw [hfp] at hpout; omega, by rw [hfs] at hsout; omega⟩))
     dsimp only [PkbState])

private theorem pkb_b58_slice (b0 : BitVec 8) (rest : List (BitVec 8)) (x4' : BitVec 64)
    (hbs_eq : c.bs = b0 :: rest)
    (hbp8 : c.bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (hsl16 : c.slicePtr.toNat + 16 ≤ 2 ^ 64)
    (hx4' : x4'.truncate 32 = BitVec.ofNat 32 c.depth)
    (hsafe : 11 ≤ (b0 :: rest).length ∨ ((b0 :: rest).getLast (List.cons_ne_nil _ _)).getLsbD 7 = false)
    (hres : c.res = mergeSessionStructureField c.depth sd 14 .lengthDelimited c.bs)
    (hpa : c.E.ssFieldP c.depth sd 14 .lengthDelimited c.bs ≤ paCur)
    (hsa : c.E.ssFieldS c.depth sd 14 .lengthDelimited c.bs ≤ saCur)
    (hpout : c.physOut ≤ paCur - c.E.ssFieldP c.depth sd 14 .lengthDelimited c.bs)
    (hsout : c.slotsOut ≤ saCur - c.E.ssFieldS c.depth sd 14 .lengthDelimited c.bs)
    (hpa_ve : c.E.errP ≤ paCur) (hsa_ve : c.E.errS ≤ saCur) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ PkbOwn c sd pkb0 pad ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToU64 c.slicePtr .full c.dataPtr ∗
      ptsToU64 (c.slicePtr + 8#64) .full (BitVec.ofNat 64 (rest.length + 1)) ∗
      ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
      c.wp 58 [.i64 c.dataPtr, .i64 (BitVec.ofNat 64 (rest.length + 1)),
        .i64 c.slicePtr, .i64 c.selfPtr, .i64 c.bufPtrPtr, .i64 x4'] := by
  ss_sub_delim_slice 14 hpkb0
    (iApply (pkb_b67_check c sd pad h344 hpad4 hd32 hbs_cap hbnd pkb0 hpkb0 paCur saCur
      b0 rest cur1 (BitVec.zeroExtend 64 (x4'.truncate 32)) vOut hbs_eq
      (by rw [show (BitVec.zeroExtend 64 (x4'.truncate 32)).truncate 32 = x4'.truncate 32 by bv_solve]; exact hx4')
      hdv hcur1_le hcur1_drop hres hpa hsa hpout hsout); dsimp only [PkbState])
    ss_b71_err_le2 { sd with pendingKyberPreKey := some pkb0 }
    (iDestruct (pack_pkbOwn c sd pkb0 pad h344 hpad4) with [hsub] as hsd)

private theorem pkb_b17_delim (wt : WireType) (x2 x4 : BitVec 64)
    (hx2 : x2.truncate 8 = BitVec.ofNat 8 wt.toNat) (hx4 : x4.truncate 32 = BitVec.ofNat 32 c.depth)
    (hres : c.res = mergeSessionStructureField c.depth sd 14 wt c.bs)
    (hpa : c.E.ssFieldP c.depth sd 14 wt c.bs ≤ paCur) (hsa : c.E.ssFieldS c.depth sd 14 wt c.bs ≤ saCur)
    (hpout : c.physOut ≤ paCur - c.E.ssFieldP c.depth sd 14 wt c.bs)
    (hsout : c.slotsOut ≤ saCur - c.E.ssFieldS c.depth sd 14 wt c.bs) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ PkbOwn c sd pkb0 pad ∗
      ProstBufCursorOwn c.bufPtrPtr c.slicePtr c.dataPtr c.bs ∗
      ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
      c.wp 17 [.i64 x2, .i64 c.bufPtrPtr, .i64 x4, .i64 c.selfPtr] := by
  ss_sub_delim_entry 14 (mergePendingKyberField (c.depth - 1)) c.E.pkbFieldP c.E.pkbFieldS pkb0 hpkb0
    (fun (p', r) => ({ sd with pendingKyberPreKey := some p' }, r))
    { sd with pendingKyberPreKey := some pkb0 }
    (iDestruct (pack_pkbOwn c sd pkb0 pad h344 hpad4) with [hsub] as hsd)
    ss_b70_err ss_b69_err ss_b71_err_le2
    (iApply (pkb_b58_slice c sd pad h344 hpad4 hd32 hbs_cap hbnd pkb0 hpkb0 paCur saCur
      b0 rest (BitVec.zeroExtend 64 (x4.truncate 32)) hbs_eq hbp8 hsl16
      (by rw [show (BitVec.zeroExtend 64 (x4.truncate 32)).truncate 32 = x4.truncate 32 by bv_solve]; exact hx4)
      (Or.inl h11) hres hpa hsa hpout hsout hpa_ve hsa_ve); dsimp only [ptsToU64]; iFrame!)
    (iApply (pkb_b58_slice c sd pad h344 hpad4 hd32 hbs_cap hbnd pkb0 hpkb0 paCur saCur
      b0 rest (BitVec.zeroExtend 64 (x4.truncate 32)) hbs_eq hbp8 hsl16
      (by rw [show (BitVec.zeroExtend 64 (x4.truncate 32)).truncate 32 = x4.truncate 32 by bv_solve]; exact hx4)
      (Or.inr hlast_lo) hres hpa hsa hpout hsout hpa_ve hsa_ve); dsimp only [ptsToU64]; iFrame!)
    (iApply (pkb_b67_check c sd pad h344 hpad4 hd32 hbs_cap hbnd pkb0 hpkb0 paCur saCur b0 rest cur1 _ vOut hbs_eq
      (by rw [show (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (x4.truncate 32)))).truncate 32 = x4.truncate 32 by bv_solve]; exact hx4)
      hdv hcur1_le hcur1_drop hres hpa hsa hpout hsout); dsimp only [PkbState]; iFrame!)
    (iApply (pkb_b67_check c sd pad h344 hpad4 hd32 hbs_cap hbnd pkb0 hpkb0 paCur saCur b0 rest rest x4 (b0.zeroExtend 64) hbs_eq
      hx4 hdv hrest_le hrest_drop hres hpa hsa hpout hsout); dsimp only [PkbState]; iFrame!)

end PkbDelim
end PkbInner

theorem ss_arm_tag14_b15 (wt : WireType) (x2 x4 : BitVec 64) (paCur saCur : Nat)
    (hx2 : x2.truncate 8 = BitVec.ofNat 8 wt.toNat) (hx4 : x4.truncate 32 = BitVec.ofNat 32 c.depth)
    (hd32 : c.depth < 2 ^ 32)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hres : c.res = mergeSessionStructureField c.depth sd 14 wt c.bs)
    (hpa : c.E.ssFieldP c.depth sd 14 wt c.bs ≤ paCur) (hsa : c.E.ssFieldS c.depth sd 14 wt c.bs ≤ saCur)
    (hpout : c.physOut ≤ paCur - c.E.ssFieldP c.depth sd 14 wt c.bs)
    (hsout : c.slotsOut ≤ saCur - c.E.ssFieldS c.depth sd 14 wt c.bs) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ SessionStructureOwn c.E.Block c.selfPtr .full sd ∗
      ProstBufCursorOwn c.bufPtrPtr c.slicePtr c.dataPtr c.bs ∗
      ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
      c.wp 15 [.i64 c.selfPtr, .i64 x2, .i64 c.bufPtrPtr, .i64 x4] := by
  iStart as [#hctx [hab [hsd [hcur [hdata hheap]]]]]
  iDestruct (unpack_session_pkb c.E.Block c.selfPtr sd) with [hsd] as [%h344 [hss hopt]]
  rcases hpk : sd.pendingKyberPreKey with _ | pkb
  · dsimp only [OptPendingKyberOwn]
    iDestruct hopt as ⟨%tail, %hp, hnic, htail⟩
    obtain ⟨_, ht24⟩ := hp
    dsimp only [ptsToU64]
    wp_steps; wp_branch hne
    · exfalso; exact absurd hne (by decide)
    · have hopt_i := opt_pkb_none_to_init (c.selfPtr + 0x128#64) tail ht24
      simp only [ptsToU64, show (c.selfPtr + 0x128#64) + 8#64 = c.selfPtr + BitVec.ofNat 64 (296 + 8) by bv_omega] at hopt_i
      iMod (hopt_i) with [hnic htail] as [hu128 [hu130 [hu138 [hu140 hpad]]]]
      have hjoin16 : (ptsToUninit (c.selfPtr + 0x128#64) 8 ∗ ptsToUninit (c.selfPtr + BitVec.ofNat 64 (296 + 8)) 8) =
          ptsToUninit (c.selfPtr + 0x128#64) 16 := by
        rw [show c.selfPtr + BitVec.ofNat 64 (296 + 8) = (c.selfPtr + 0x128#64) + 8#64 by bv_omega]
        exact uninit16_split_8_8 (c.selfPtr + 0x128#64)
      iDestruct (Entails.of_eq hjoin16) with [hu128 hu130] as hu128_16
      rw [show (c.selfPtr + 0x128#64) + 16#64 = c.selfPtr + 0x138#64 by bv_omega,
          show (c.selfPtr + 0x128#64) + 24#64 = c.selfPtr + 0x140#64 by bv_omega,
          show (c.selfPtr + 0x128#64) + 28#64 = c.selfPtr + 0x144#64 by bv_omega]
      wp_steps; wp_jump
      have hvec0 := pack_empty_vec_u8 c.E.Block (c.selfPtr + 0x128#64) (add_off_bound h344 (by decide))
      simp only [ptsToU64, show (c.selfPtr + 0x128#64) + 8#64 = c.selfPtr + BitVec.ofNat 64 (296 + 8) by bv_omega,
                 show (c.selfPtr + 0x128#64) + 16#64 = c.selfPtr + 0x138#64 by bv_omega] at hvec0
      iApply (AtomSep.sepImp_mp_symm (RustVecU8Own c.E.Block (c.selfPtr + 0x128#64) .full []) _)
      iSplitR [hab hss hu140 hpad hcur hdata hheap]
      · iApply (hvec0); iFrame!
      iIntros hct
      iApply (pkb_b17_delim c sd (tail.drop 20) h344 (by simp [ht24]) hd32 hbs_cap hbnd
        emptyPendingKyber (by rw [hpk]; rfl) paCur saCur wt x2 x4 hx2 hx4 hres hpa hsa hpout hsout)
      dsimp only [PkbOwn, emptyPendingKyber, ptsToU32]; iFrame!
  · dsimp only [OptPendingKyberOwn]
    iDestruct hopt as ⟨%pad, %hp, hct, hpkid, hpad⟩
    obtain ⟨_, hpad4⟩ := hp
    rw [rustVecU8Own_unfold]
    iDestruct hct as ⟨%cap, %bp, %hpv, hcap, hbp, hlen, hbufM⟩
    obtain ⟨h24, hle, hc63, hne_bp, hbp_bd⟩ := hpv
    dsimp only [ptsToU64]
    wp_steps; wp_branch hne
    · rw [show c.selfPtr + BitVec.ofNat 64 (296 + 8) = (c.selfPtr + 0x128#64) + 8#64 by bv_omega,
          show c.selfPtr + BitVec.ofNat 64 (296 + 16) = (c.selfPtr + 0x128#64) + 16#64 by bv_omega,
          show c.selfPtr + BitVec.ofNat 64 (296 + 24) = (c.selfPtr + 0x140#64) by bv_omega,
          show c.selfPtr + BitVec.ofNat 64 (296 + 28) = (c.selfPtr + 0x144#64) by bv_omega]
      iApply (pkb_b17_delim c sd pad h344 hpad4 hd32 hbs_cap hbnd
        pkb (by rw [hpk]; rfl) paCur saCur wt x2 x4 hx2 hx4 hres hpa hsa hpout hsout)
      dsimp only [PkbOwn]
      iSplitL []; · iExact #hctx
      iSplitL [hab]; · iExact hab
      iSplitR [hcur hdata hheap]; swap; · iFrame!
      iSplitL [hss]; · iExact hss
      iSplitL [hcap hbp hlen hbufM]
      · rw [rustVecU8Own_unfold]; iExists cap; iExists bp
        iSplitL []; · iPureIntro; exact ⟨h24, hle, hc63, hne_bp, hbp_bd⟩
        dsimp only [ptsToU64]; iFrame!
      iFrame!
    · exfalso; dsimp only [Arm64.ConditionHolds] at hne; rw [cap_add1_ne_zero cap hc63] at hne; cases hne

end PkbArm

end LibsignalBinary.Proofs.Protocol.SessionMerge4VDecPkb
