/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
import ProofLib.IPM
import ProofLib.VDec.V2
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs
import LibsignalBinary.Proofs.Protocol.AllocGrow
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMerge1a
import LibsignalBinary.Proofs.Protocol.SessionMerge1
import LibsignalBinary.Proofs.Protocol.SessionMerge3a
import LibsignalBinary.Proofs.Protocol.SessionMerge3b
import LibsignalBinary.Proofs.Protocol.SessionMerge3e
import LibsignalBinary.Proofs.Protocol.VDecV2Base
import LibsignalBinary.Proofs.Protocol.ProtoVDecCommon
import GeneratedLean.VDec.ChainMergeDecomp

/-!
# Unified `P031` (`Chain::merge`) VDec V2 Proof & `AbiCallOk` (`Protocol.SessionMerge3`)

Completes `prost::encoding::message::merge::<Chain, &mut &[u8]>` (`P031`, `634` insns) via
`ProofLib.VDec.V2` (`GeneratedLean.VDec.ChainMergeDecomp`), proving unified `chain_merge_unified_ok`
over `ProtoMergeEnv` and `ChainCapMode`, and instantiating `chain_merge_plus128_ok` and
`chain_merge_atom_ok` via `ProtoMergeEnv.ofMallocng`, for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Protocol.SessionMerge3

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk StackBelow MachineRegs SepProp SepPersistent Dfrac Entails Reaches
  emp ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToU128 ptsToUninit regsOwn
  ptsToUninit_add pure_sepConj_intro_left pure_sepConj_elim_left sepExists_intro sepExists_mono
  sepExists_sepConj_left sepConj_mono_right
)
open AtomSep.ABI.V2 (
  AbiVal CallSig CallSpec FnSpecAt RegLoc AtomVeneersLoaded atomVeneersLoaded_of_noVeneers
  abiCallOk_of_fnSpecAt_conseq
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint decodeKey mergeBytes)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx
  decodeVarintSlowSym decodeErrorFromKindSym decodeErrorPushSym
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord speTagBaseWord ProstKindNonOwning ProstStackEntry ProstDecodeErrorInnerOwn
  RustVecU8Own ProtoMessageKeyData ProtoMessageKeyOwn ProtoMessageKeySliceOwn
  VecProtoMessageKeyOwn ProtoChainKeyData OptProtoChainKeyOwn ProtoChainData ProtoChainOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  SliceRefOwn prostDecodeErrorFromCallSpec prostDecodeErrorPushCallSpec
  prostPushCapAfter prostPushPhysAfter prostPushSlotsAfter
  ProstPushBudgetOk ProstGrowBudgetOk prostRawVecGrowOneCap
  prostGrowPhysAfter prostGrowSlotsAfter
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  ProstBufCursorOwn ProstDecodeErr0Own prostDecodeErr0Own_peek_nz
)
open LibsignalBinary.Proofs.Protocol.AllocGrow (rawVecGrowOneCap)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp ofNat64_toNat)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (
  PROTO_LEN_CAP emptyChainKey emptyMessageKey decodeSubmessageLoop mergeLengthDelimited
  mergeInt32 mergeMessageKeyField mergeChainKeyField mergeChainField mergeChain skipUnknownAt
  chainMergePhys chainMergeSlots mergeBytes_some_drop
  mergeLengthDelimited_some_drop skipField_some_drop
)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (
  ProstDecodeErrLeOwn mergeChainField_some_drop decodeVarint_fast1
  prostDecodeErrLe_of_err0 prostKindNonOwning_of_word
  reloc_protoMessageKey protoMessageKeySliceOwn_append drop_chain
)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (
  ProtocolMergeExtDeps chainMergeAtom chainMergeSubStack chainMergeSpec
  ofNat64_eq_zero_iff freeBlockNoRefundSpec dealloc_no_refund_ok
  prostDecodeErrLe_of_inner0 prostDecodeErrLe_after_push
  decodeKey_none_of_hi32 decodeKey_none_of_wt_ge6 decodeKey_none_of_tag0 decodeKey_some_of_valid
)
open LibsignalBinary.Proofs.Protocol.SessionMerge3a (
  decodeVarint_len_drop relocAny_mkSlice
  leBytes128_of_len16 leBytes64_of_len8 split_bytes_104 ptsTo_chunks_104 uninit_chunks_104
  madd_104_eq
)
open LibsignalBinary.Proofs.Protocol.SessionMerge3b (proto_cap_lt64)
open LibsignalBinary.Proofs.Protocol.SessionMerge3e (
  ptsTo_sub_cons_u8 fast1_cursor_advance_u64 slice_varint_cursor_advance_u64
  pack_cursor_u64 pack_empty_vec_u8 decodeKey_none_of_varint_none
)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs (
  genLoopCost genDelimitedCost ChainCapMode exactVecCap exactVecCap_ge_four_of_pos uAllocStack
  VecProtoMessageKeyExactCapOwn ProtoChainModeOwn protoChainModeOwn_to_own
  protoChainModeOwn_eq pack_chain_mode_fields pack_chain_mode_with_ck
  pack_chain_mode_after_push unpack_chain_mode_for_push
  uSubDecodeVarintSliceSpec uSubDecodeVarintSlowSpec uSubInt32MergeSpec
  uSubBytesMergeSpec uSubSkipFieldSpec uGrow104FreshSpec uGrow104GrowSpec
  ProtoMergeEnv ofMallocng_chainMergeP_eq ofMallocng_chainMergeS_eq uChainMergeSpec
)
open LibsignalBinary.Proofs.Protocol.VDecV2Base (g0 g1 g2 g3 g4 g5 v2Cfg)
open LibsignalBinary.Proofs.Protocol.ProtoVDecCommon (
  ab0_bound ab0_off_bound u_split u_join vec_uninit_join
  forget_ptsTo forget_u64 forget_u32 forget_u64_pair forget_sliceRef forget_cursor
  forget_vec_hdr forget_res24 ptsTo_join_u64 pack_kind_word pack_kind_pair pack_kind_wt
  ptsToU64_lo_split ipm_grab unpack_vec_u8 ptsTo_focus_cur_last
  lsb7_false_of_sext32_zext64_lsb31_false cur_last_eq_sub ofNat64_add_one ofNat64_add_one_ne_zero
  wt_ne_ld_of_ne wt_eq_ld_of_not_ne
  bv64_le_of_ls bv64_gt_of_not_ls bv64_eq_of_not_ne bv64_lt_of_cc bv64_ge_of_not_cc
  bv64_ge_of_cs bv64_lt_of_not_cs bv64_sub_ofNat
  tag_eq_of_eq32 tag_eq_of_not_ne32 tag_le2_of_sle tag_gt2_of_not_sle
  tag_gt2_of_slt tag_le2_of_not_slt sub_depth_tr32
  decodeSubmessageLoop_len_eq decodeSubmessageLoop_none_of_dk decodeSubmessageLoop_step_eq
  genLoopCost_none_of_dk genLoopCost_step_eq genLoopCost_err_le genLoopCost_field_le
)
open VDec.IR (AllocaId Val)
open VDec.Lift (FrameLayout)
open VDec.V2 (wpBlock)
open GeneratedLean.VDec.ChainMergeDecomp (
  chainMergeMachCFG chainMergeHints chainMergeIR chainMerge_decompiled
)

attribute [local irreducible] chainMergeSubStack

public theorem stackBelow_peek (sp : BitVec 64) (n : Nat) :
    StackBelow sp n ⊢ ⌜n ≤ sp.toNat⌝ ∗ StackBelow sp n := by
  have h := AtomSep.stackBelow_split_bottom (sp := sp) (cap := n) (need := n) (Nat.le_refl n)
  rw [Nat.sub_self, AtomSep.ptsToUninit_zero] at h
  conv_lhs => rw [h]
  sep_frame

/-! ## 1. `P031` Call Setup, Offset Helpers, & Chain-Specific Lemmas -/

private abbrev cmCfg (pl : LinkPlacement) (mcs : Nat) : VDec.V2.CallCfg :=
  v2Cfg pl chainMergeMachCFG chainMergeHints mcs .sysv

set_option hygiene false in
local macro "v2_call_c" mcs:term:max sym:num aLocs:ident rLocs:ident abi:term:max hok:term:max
    " stack " hst:tactic : tactic => `(tactic|
  v2_call_abi chainMergeMachCFG chainMergeHints $mcs $sym $aLocs $rLocs $abi $hok stack $hst)

private theorem p031_noGot : chainMergeMachCFG.gotTargets = [] := by decide +kernel
private theorem p031_entry0 : chainMergeMachCFG.entryOff = 0 := by decide +kernel
private theorem p031_chkShape :
    VDec.V2.checkFnCallSpecShape chainMergeMachCFG chainMergeHints chainMergeIR g4 g1 = true := by
  decide +kernel

private theorem cm_off_104 : BitVec.ofNat 64 (152 + 18446744073709551568) = 104#64 := rfl
private theorem cm_off_112 : BitVec.ofNat 64 (152 + 18446744073709551576) = 112#64 := rfl
private theorem cm_off_113 : BitVec.ofNat 64 (152 + 18446744073709551577) = 113#64 := rfl
private theorem cm_off_120 : BitVec.ofNat 64 (152 + 18446744073709551584) = 120#64 := rfl

local macro "wp_steps_off_once" : tactic => `(tactic| (
  (try rw [cm_off_104]); (try rw [cm_off_112]); (try rw [cm_off_113]); (try rw [cm_off_120]); wp_steps))

local macro "wp_steps_off" : tactic => `(tactic| (wp_steps; wp_steps_off_once; wp_steps_off_once; wp_steps_off_once))

private theorem grow_mk_cap_bounds {len capMax : Nat} (hlen : len < capMax)
    (hcapMax : capMax ≤ PROTO_LEN_CAP) (h1 : 1 ≤ len) :
    let newCap := rawVecGrowOneCap len
    len < newCap ∧ newCap < 2 ^ 63 ∧ 104 * newCap < 2 ^ 63 := by
  have hcap_val : PROTO_LEN_CAP = 67108864 := rfl
  dsimp only [rawVecGrowOneCap]
  have hnc_gt : len < (2 * len).max 4 := by rw [Nat.max_eq_max]; omega
  have hnc_le : (2 * len).max 4 ≤ 2 * 67108864 := by rw [Nat.max_eq_max, Nat.max_le]; omega
  have h63 : (2 : Nat) ^ 63 = 9223372036854775808 := rfl
  exact ⟨hnc_gt, by omega, by omega⟩

private theorem pack_mk_own (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (mk : ProtoMessageKeyData) (pad4 : List (BitVec 8))
    (h104 : p.toNat + 104 ≤ 2 ^ 64) (hpad4 : pad4.length = 4) :
    (RustVecU8Own block p .full mk.cipherKey ∗ RustVecU8Own block (p + 24#64) .full mk.macKey ∗
     RustVecU8Own block (p + 48#64) .full mk.iv ∗ RustVecU8Own block (p + 72#64) .full mk.seed ∗
     ptsTo (p + 96#64) .full (leBytes32 mk.index) ∗ ptsTo (p + 100#64) .full pad4) ⊢
      ProtoMessageKeyOwn block p .full mk := by
  unfold ProtoMessageKeyOwn ptsToU32
  iStart as [h0 [h1 [h2 [h3 [h4 h5]]]]]
  iExists pad4; iSplit; · exact ⟨h104, hpad4⟩
  iFrame

private theorem pack_empty_mk (block : BitVec 64 → Nat → SepProp) {ab : AllocaId → BitVec 64}
    (hab : (ab 0).toNat + 152 ≤ Arm64.USER_VA_LIMIT) (pad4 : List (BitVec 8)) (hpad4 : pad4.length = 4) :
    (ptsTo (ab 0) .full (leBytes64 0#64) ∗ ptsTo (ab 0 + 8#64) .full (leBytes64 1#64) ∗
     ptsTo (ab 0 + 16#64) .full (leBytes64 0#64) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (16 + 8)) .full (leBytes64 0#64) ∗
     ptsTo (ab 0 + 32#64) .full (leBytes64 1#64) ∗ ptsTo (ab 0 + 40#64) .full (leBytes64 0#64) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (40 + 8)) .full (leBytes64 0#64) ∗
     ptsTo (ab 0 + 56#64) .full (leBytes64 1#64) ∗ ptsTo (ab 0 + 64#64) .full (leBytes64 0#64) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (64 + 8)) .full (leBytes64 0#64) ∗
     ptsTo (ab 0 + 80#64) .full (leBytes64 1#64) ∗
     ptsTo (ab 0 + BitVec.ofNat 64 (80 + 8)) .full (leBytes64 0#64) ∗
     ptsTo (ab 0 + 96#64) .full (leBytes32 0#32) ∗ ptsTo (ab 0 + 100#64) .full pad4) ⊢
      ProtoMessageKeyOwn block (ab 0) .full emptyMessageKey := by
  have hb := ab0_bound hab
  have mkV : ∀ off (h : off + 24 ≤ 152), (ptsTo (ab 0 + BitVec.ofNat 64 off) .full (leBytes64 0#64) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (off + 8)) .full (leBytes64 1#64) ∗
      ptsTo (ab 0 + BitVec.ofNat 64 (off + 16)) .full (leBytes64 0#64)) ⊢
      RustVecU8Own block (ab 0 + BitVec.ofNat 64 off) .full [] := fun off h => by
    simpa only [ptsToU64, BitVec.add_assoc, ← BitVec.ofNat_add] using
      pack_empty_vec_u8 block (ab 0 + BitVec.ofNat 64 off) (ab0_off_bound hab h)
  iStart as [a0 [a1 [a2 [a3 [a4 [a5 [a6 [a7 [a8 [a9 [a10 [a11 [a12 a13]]]]]]]]]]]]]
  simp only [Nat.reduceAdd]
  iDestruct (by simpa using mkV 0 (by omega)) with [a0 a1 a2] as v0
  iDestruct (mkV 24 (by omega)) with [a3 a4 a5] as v1
  iDestruct (mkV 48 (by omega)) with [a6 a7 a8] as v2
  iDestruct (mkV 72 (by omega)) with [a9 a10 a11] as v3
  iApply (pack_mk_own block (ab 0) emptyMessageKey pad4 (by omega) hpad4); iFrame

private theorem cursor_peek_bnd (bp sl d : BitVec 64) (bs : List (BitVec 8)) :
    ProstBufCursorOwn bp sl d bs ⊢ ⌜d.toNat + bs.length ≤ 2 ^ 64⌝ ∗ ProstBufCursorOwn bp sl d bs := by
  dsimp only [ProstBufCursorOwn]
  iStart as [%hP rest]
  iSplit; · exact hP.2.2
  iSplit; · exact hP
  iExact rest

private theorem mergeInt32_some_drop {wt : WireType} {cur cur' : List (BitVec 8)} {v : BitVec 32}
    (h : mergeInt32 wt cur = some (v, cur')) : ∃ k ≤ cur.length, cur' = cur.drop k := by
  unfold mergeInt32 at h
  cases wt <;> simp [CodecsProstSpecs.mergeVarintField] at h
  rcases h with ⟨_, hdv, _⟩
  cases hd : decodeVarint cur with
  | none => simp [hd] at hdv
  | some q =>
    rcases q with ⟨_, r2⟩; simp [hd] at hdv; rcases hdv with ⟨_, rfl⟩
    have ⟨_, _, h3⟩ := decodeVarint_len_drop hd
    exact ⟨cur.length - r2.length, by omega, h3⟩

private theorem mergeBytes_drop {wt : WireType} {cur cur' : List (BitVec 8)} {v : List (BitVec 8)}
    (h : mergeBytes wt cur = some (v, cur')) : ∃ k ≤ cur.length, cur' = cur.drop k := by
  have ⟨k, _, hk, hd⟩ := mergeBytes_some_drop h
  exact ⟨k, hk, hd⟩

set_option hygiene false in
local macro "close_field_drop" : tactic => `(tactic| (
  split at h
  all_goals first
    | (cases hm : mergeInt32 wt cur with
       | none => simp [hm] at h
       | some _ => simp [hm] at h; rcases h with ⟨_, rfl⟩; exact mergeInt32_some_drop hm)
    | (cases hm : mergeBytes wt cur with
       | none => simp [hm] at h
       | some _ => simp [hm] at h; rcases h with ⟨_, rfl⟩; exact mergeBytes_drop hm)
    | (cases hm : skipUnknownAt d tag wt cur with
       | none => simp [hm] at h
       | some r => simp [hm] at h; rcases h with ⟨_, rfl⟩
                   exact skipField_some_drop (2 * cur.length + 2) d tag wt cur r hm)))

private theorem mergeMessageKeyField_some_drop (d : Nat) (mk : ProtoMessageKeyData) (tag : Nat)
    (wt : WireType) (cur : List (BitVec 8)) (mk' : ProtoMessageKeyData) (cur' : List (BitVec 8))
    (h : mergeMessageKeyField d mk tag wt cur = some (mk', cur')) :
    ∃ k ≤ cur.length, cur' = cur.drop k := by
  unfold mergeMessageKeyField at h; close_field_drop

private theorem mergeChainKeyField_some_drop (d : Nat) (ck : ProtoChainKeyData) (tag : Nat)
    (wt : WireType) (cur : List (BitVec 8)) (ck' : ProtoChainKeyData) (cur' : List (BitVec 8))
    (h : mergeChainKeyField d ck tag wt cur = some (ck', cur')) :
    ∃ k ≤ cur.length, cur' = cur.drop k := by
  unfold mergeChainKeyField at h; close_field_drop

private theorem cm_delim_drop_chain {α : Type}
    {f : α → Nat → WireType → List (BitVec 8) → Option (α × List (BitVec 8))}
    (hdrop_f : ∀ s t w r s' r', f s t w r = some (s', r') → ∃ k ≤ r.length, r' = r.drop k)
    {bs cur cur' : List (BitVec 8)} {s s' : α}
    (hcur_le : cur.length ≤ bs.length) (hdrop : cur = bs.drop (bs.length - cur.length))
    (hml : mergeLengthDelimited f .lengthDelimited s cur = some (s', cur')) :
    cur'.length ≤ bs.length ∧ cur' = bs.drop (bs.length - cur'.length) := by
  have ⟨k, _, hk, hdrop'⟩ := mergeLengthDelimited_some_drop hdrop_f hml
  have hdrop'' : cur' = cur.drop (cur.length - cur'.length) := by
    rw [hdrop', List.length_drop, show cur.length - (cur.length - k) = k by omega]
  exact drop_chain hcur_le hdrop (by rw [hdrop', List.length_drop]; omega) hdrop''

/-! ## 2. Parametric Error-Path `AbiSpec`s & Shared Context -/

private theorem u_dealloc_err_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ProtoMergeEnv onExit pl ctx) (t : Nat) (ht2 : t ≤ 2)
    (ptr : BitVec 64) (req errP errS : Nat) (hpl : ProtocolPlacementCore pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc") ctx
      (freeBlockNoRefundSpec (E.ErrHeap t) E.Block ptr req errP errS E.freeStackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  refine E.enter_err_no_alloc (srcTier := t) (targetTier := t) (errPIn := errP) (errSIn := errS)
    (errPOut := errP) (errSOut := errS) (Nat.le_refl _) ht2 (Nat.le_refl _) (Nat.le_refl _)
    (by dsimp only [freeBlockNoRefundSpec]; sep_perm)
    fun mErr paE saE _ _ hBlk _ _ hf _ hmErr hpaE hsaE hHeap => ?_
  have hcall := dealloc_no_refund_ok mErr ptr req paE saE hpl hrt hmErr
  refine Reaches.mono_pre (by dsimp only [freeBlockNoRefundSpec]; rw [hBlk, hf]; sep_perm)
    (Reaches.mono_post (fun _ => by
      dsimp only [freeBlockNoRefundSpec]; rw [hf]
      exact sepConj_mono_right _ (sepExists_mono fun _ => sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ (hHeap paE saE hpaE hsaE)))))
      (hcall rb mErr.freeStackNeed hsp (Nat.le_refl _)))

private def uErrFromSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ProtoMergeEnv onExit pl ctx) (t : Nat)
    (kindPtr : BitVec 64) (kindBytes : List (BitVec 8)) (pa sa : Nat) : AbiSpec where
  stackNeed := 32 + E.mallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = kindPtr ∧ t ≤ 2 ∧ kindPtr.toNat + 48 ≤ 2 ^ 64 ∧ kindBytes.length = 48 ∧
      E.err72P ≤ pa ∧ E.err72S ≤ sa⌝ ∗ ptsTo kindPtr .full kindBytes ∗ E.Heap pa sa
  post := fun _ rb' =>
    ptsTo kindPtr .full kindBytes ∗ ProstDecodeErrorInnerOwn E.Block rb'.x0 kindBytes 0 [] ∗
    E.ErrHeap t (pa - E.err72P) (sa - E.err72S)

private theorem u_err_from_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ProtoMergeEnv onExit pl ctx) (t : Nat)
    (kindPtr : BitVec 64) (kindBytes : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr decodeErrorFromKindSym) ctx
      (uErrFromSpec E t kindPtr kindBytes pa sa) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  refine Reaches.mono_pre (by dsimp only [uErrFromSpec]; sep_perm :
      _ ⊢ ⌜rb.x0 = kindPtr ∧ t ≤ 2 ∧ kindPtr.toNat + 48 ≤ 2 ^ 64 ∧ kindBytes.length = 48 ∧
        E.err72P ≤ pa ∧ E.err72S ≤ sa⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (32 + E.mallocStackNeed) ∗
          ptsTo kindPtr .full kindBytes ∗ E.Heap pa sa))
    (Reaches.pure_left fun ⟨hx0, ht2, h48, hkb, hpa, hsa⟩ => ?_)
  refine E.enter_err72_from_heap (paCur := pa) (saCur := sa)
    (errPOut := pa - E.err72P) (errSOut := sa - E.err72S)
    (targetTier := t) ht2 (by omega) (by omega) (by sep_perm)
    fun mErr paE saE _ _ hBlk hm _ _ hext _ hpaE hsaE hHeap => ?_
  have hcall := hext.prost_err_from_ok kindPtr .full kindBytes paE saE
  refine Reaches.mono_pre (by
      dsimp only [prostDecodeErrorFromCallSpec]; rw [hm]
      rw [pure_eq_emp ⟨hx0, h48, hkb, by omega, by omega⟩, AtomSep.emp_sepConj]; sep_perm)
    (Reaches.mono_post (fun _ => by
      dsimp only [uErrFromSpec, prostDecodeErrorFromCallSpec]; rw [hBlk, hm]
      exact sepConj_mono_right _ (sepExists_mono fun _ => sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hHeap _ _ (by omega) (by omega))))))))
      (hcall rb (32 + mErr.mallocStackNeed) hsp (Nat.le_refl _)))

private def uErrPushSpec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ProtoMergeEnv onExit pl ctx) (t : Nat)
    (selfPtr boxPtr : BitVec 64) (kindBytes : List (BitVec 8))
    (cap : Nat) (es : List ProstStackEntry) (entry : ProstStackEntry) (errPIn errSIn : Nat) : AbiSpec where
  stackNeed := 176 + Nat.max E.mallocStackNeed E.reallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1 = entry.msgPtr ∧ rb.x2 = entry.msgLen ∧
      rb.x3 = entry.fieldPtr ∧ rb.x4 = entry.fieldLen ∧
      ((cap = 0 ∧ es = [] ∧ t = 0 ∧ E.errPushP ≤ errPIn ∧ E.errPushS ≤ errSIn) ∨
       (cap = 4 ∧ es.length < 4 ∧ t ≤ 1))⌝ ∗
    ptsToU64 selfPtr .full boxPtr ∗ ProstDecodeErrorInnerOwn E.Block boxPtr kindBytes cap es ∗
    E.ErrHeap t errPIn errSIn
  post := fun _ _ =>
    ptsToU64 selfPtr .full boxPtr ∗
    ProstDecodeErrorInnerOwn E.Block boxPtr kindBytes 4 (es ++ [entry]) ∗
    E.ErrHeap 1 (if cap = 0 then errPIn - E.errPushP else errPIn)
      (if cap = 0 then errSIn - E.errPushS else errSIn)

private theorem u_err_push_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ProtoMergeEnv onExit pl ctx) (t : Nat)
    (selfPtr boxPtr : BitVec 64) (kindBytes : List (BitVec 8))
    (cap : Nat) (es : List ProstStackEntry) (entry : ProstStackEntry) (errPIn errSIn : Nat) :
    AbiCallOk onExit (pl.symAddr decodeErrorPushSym) ctx
      (uErrPushSpec E t selfPtr boxPtr kindBytes cap es entry errPIn errSIn) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  refine Reaches.mono_pre (by dsimp only [uErrPushSpec]; sep_perm :
      _ ⊢ ⌜rb.x0 = selfPtr ∧ rb.x1 = entry.msgPtr ∧ rb.x2 = entry.msgLen ∧
        rb.x3 = entry.fieldPtr ∧ rb.x4 = entry.fieldLen ∧
        ((cap = 0 ∧ es = [] ∧ t = 0 ∧ E.errPushP ≤ errPIn ∧ E.errPushS ≤ errSIn) ∨
         (cap = 4 ∧ es.length < 4 ∧ t ≤ 1))⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (176 + Nat.max E.mallocStackNeed E.reallocStackNeed) ∗
          ptsToU64 selfPtr .full boxPtr ∗ ProstDecodeErrorInnerOwn E.Block boxPtr kindBytes cap es ∗
          E.ErrHeap t errPIn errSIn))
    (Reaches.pure_left fun ⟨hx0, hx1, hx2, hx3, hx4, hcase⟩ => ?_)
  have hcall_wrap : ∀ (mErr : MallocngIface onExit pl) (paE saE cap' : Nat) (es' : List ProstStackEntry)
      (hBlk : mErr.Block = E.Block) (hm : mErr.mallocStackNeed = E.mallocStackNeed)
      (hr : mErr.reallocStackNeed = E.reallocStackNeed) (hext : ProtocolMergeExtDeps onExit pl ctx mErr)
      (hbud : ProstPushBudgetOk cap' es'.length paE saE) (hcap4 : prostPushCapAfter cap' es'.length = 4)
      (hpost : mErr.Heap (prostPushPhysAfter cap' es'.length paE) (prostPushSlotsAfter cap' es'.length saE) ⊢
        E.ErrHeap 1 (if cap' = 0 then errPIn - E.errPushP else errPIn)
          (if cap' = 0 then errSIn - E.errPushS else errSIn)),
      Reaches onExit (pl.symAddr decodeErrorPushSym)
        ((ctx ∗ regsOwn rb ∗ StackBelow rb.sp (176 + Nat.max E.mallocStackNeed E.reallocStackNeed) ∗
          ptsToU64 selfPtr .full boxPtr ∗ ProstDecodeErrorInnerOwn E.Block boxPtr kindBytes cap' es') ∗
          mErr.Heap paE saE)
        (fun pc' => ⌜pc' = rb.x30⌝ ∗ ∃ₛ rb', ⌜AtomSep.CalleeSavedPreservedFor .sysv rb rb'⌝ ∗ regsOwn rb' ∗
          StackBelow rb.sp (uErrPushSpec E t selfPtr boxPtr kindBytes cap' es' entry errPIn errSIn).stackNeed ∗
          (uErrPushSpec E t selfPtr boxPtr kindBytes cap' es' entry errPIn errSIn).post rb rb') := by
    intro mErr paE saE cap' es' hBlk hm hr hext hbud hcap4 hpost
    refine Reaches.mono_pre (by
        dsimp only [prostDecodeErrorPushCallSpec]; rw [hBlk, hm, hr]
        rw [pure_eq_emp ⟨hx0, hx1, hx2, hx3, hx4, hbud⟩, AtomSep.emp_sepConj]; sep_perm)
      (Reaches.mono_post (fun _ => by
        dsimp only [uErrPushSpec, prostDecodeErrorPushCallSpec]; rw [hBlk, hm, hr, hcap4]
        exact sepConj_mono_right _ (sepExists_mono fun _ => sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ hpost))))))
        (hext.prost_err_push_ok selfPtr .full boxPtr kindBytes cap' es' entry paE saE rb _ hsp (Nat.le_refl _)))
  rcases hcase with ⟨rfl, rfl, rfl, hpa, hsa⟩ | ⟨rfl, hlt, ht1⟩
  · refine E.enter_err_from_tier (srcTier := 0) (targetTier := 1) (errPIn := errPIn) (errSIn := errSIn)
      (errPOut := errPIn - E.errPushP) (errSOut := errSIn - E.errPushS)
      (by decide) (by decide) (by omega) (by omega) (by sep_perm)
      fun mErr paE saE _ _ hBlk hm hr _ hext _ hpaE hsaE hHeap => ?_
    have h128 : 32 * Nat.max 4 (2 * 0) = 128 := by decide
    refine hcall_wrap mErr paE saE 0 [] hBlk hm hr hext ?_ (by decide) ?_
    · dsimp only [ProstPushBudgetOk, ProstGrowBudgetOk, prostRawVecGrowOneCap]; rw [h128]; exact ⟨by decide, by omega, by omega⟩
    · dsimp only [prostPushPhysAfter, prostPushSlotsAfter, prostGrowPhysAfter, prostGrowSlotsAfter, prostRawVecGrowOneCap]
      simp only [↓reduceIte, List.length_nil, h128, Nat.lt_irrefl]; exact hHeap _ _ (by omega) (by omega)
  · refine E.enter_err_no_alloc (srcTier := t) (targetTier := 1) (errPIn := errPIn) (errSIn := errSIn)
      (errPOut := errPIn) (errSOut := errSIn) ht1 (by decide) (Nat.le_refl _) (Nat.le_refl _)
      (by sep_perm) fun mErr paE saE _ _ hBlk hm hr _ hext _ hpaE hsaE hHeap => ?_
    refine hcall_wrap mErr paE saE 4 es hBlk hm hr hext (by dsimp only [ProstPushBudgetOk]; simp [hlt])
      (by simp [prostPushCapAfter, hlt]) ?_
    dsimp only [prostPushPhysAfter, prostPushSlotsAfter]
    simp only [hlt, ↓reduceIte, show ¬((4 : Nat) = 0) by decide]; exact hHeap paE saE hpaE hsaE

private structure CMCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (E : ProtoMergeEnv onExit pl ctx) where
  mode : ChainCapMode
  depth : Nat
  ab : AllocaId → BitVec 64
  hab : (ab 0).toNat + 152 ≤ Arm64.USER_VA_LIMIT
  chainPtr : BitVec 64
  bufPtrPtr : BitVec 64
  slicePtr : BitVec 64
  dataPtr : BitVec 64
  dq : Dfrac
  bs : List (BitVec 8)
  hbs_cap : bs.length ≤ PROTO_LEN_CAP
  hbnd : dataPtr.toNat + bs.length ≤ 2 ^ 64
  res : Option (ProtoChainData × List (BitVec 8))
  physOut : Nat
  slotsOut : Nat
  hd2 : 2 ≤ depth
  hd32 : depth < 2 ^ 32
  hpl : ProtocolPlacementCore pl
  hrt : ctx ⊢ RuntimeLoadedCtx pl

section CMProofs
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {E : ProtoMergeEnv onExit pl ctx} (c : CMCtx E)

private abbrev CMCtx.mcs : Nat := E.chainSubStack c.depth

private abbrev CMCtx.postBody (rv : List Val) : SepProp :=
  match c.res with
  | some (ch', bs') =>
    ⌜CallSpec.a64 (VDec.V2.abiValsOfVals rv) 0 = 0#64⌝ ∗ ProtoChainModeOwn c.mode E.Block c.chainPtr .full ch' ∗
    ProstBufCursorOwn c.bufPtrPtr c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - bs'.length)) bs' ∗
    ptsTo c.dataPtr c.dq c.bs ∗ E.Heap c.physOut c.slotsOut
  | none =>
    ∃ₛ chErr : ProtoChainData, ProtoChainOwn E.Block c.chainPtr .full chErr ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs ∗
      ProstDecodeErrLeOwn E.Block 2 (CallSpec.a64 (VDec.V2.abiValsOfVals rv) 0) ∗
      E.ErrHeap 1 c.physOut c.slotsOut

private abbrev CMCtx.retPost (rv : List Val) : SepProp := c.postBody rv ∗ (ptsToUninit (c.ab 0) 152 ∗ emp)

private abbrev CMCtx.wp (bid : VDec.IR.BlockId) (args : List Val) : SepProp :=
  wpBlock onExit (cmCfg pl c.mcs) chainMergeIR c.ab c.retPost bid args c.postBody

private abbrev CMCtx.wp19 (targetRem : Nat) (d1 d2 : BitVec 64) : SepProp :=
  c.wp 19 [.i64 c.bufPtrPtr, .i64 (BitVec.ofNat 64 targetRem), .i64 c.chainPtr, .i64 1#64, .i64 d1, .i64 d2]
private abbrev CMCtx.wp45 (targetRem : Nat) (d1 d2 : BitVec 64) : SepProp :=
  c.wp 45 [.i64 0#64, .i64 c.bufPtrPtr, .i64 (BitVec.ofNat 64 targetRem), .i64 c.chainPtr, .i64 1#64, .i64 d1, .i64 d2]
private abbrev CMCtx.wp60 (targetRem mkRem : Nat) (d1 d2 : BitVec 64) : SepProp :=
  c.wp 60 [.i64 c.bufPtrPtr, .i64 (BitVec.ofNat 64 mkRem), .i64 c.chainPtr,
    .i64 (BitVec.ofNat 64 targetRem), .i64 d2, .i64 1#64, .i64 d1]
private abbrev CMCtx.wp102 (outerRem ckRem : Nat) (d1 d2 : BitVec 64) : SepProp :=
  c.wp 102 [.i64 c.bufPtrPtr, .i64 (BitVec.ofNat 64 ckRem), .i64 (BitVec.ofNat 64 outerRem),
    .i64 c.chainPtr, .i64 d2, .i64 1#64, .i64 d1]

private abbrev CMCtx.cur (cur : List (BitVec 8)) : SepProp :=
  ProstBufCursorOwn c.bufPtrPtr c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur.length)) cur

private abbrev CMCtx.chain (ch : ProtoChainData) : SepProp :=
  ProtoChainModeOwn c.mode E.Block c.chainPtr .full ch

private abbrev CMCtx.ab0 : SepProp := ptsToUninit (c.ab 0) 152

private abbrev CMCtx.mkSlot (mk : ProtoMessageKeyData) : SepProp :=
  ProtoMessageKeyOwn E.Block (c.ab 0) .full mk ∗ ptsToUninit (c.ab 0 + 104#64) 48

private abbrev CMCtx.errBuf : SepProp :=
  ptsTo c.bufPtrPtr .full (leBytes64 c.slicePtr) ∗ ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs

private abbrev CMCtx.state (slot : SepProp) (ch : ProtoChainData) (cur : List (BitVec 8)) (pa sa : Nat) : SepProp :=
  □ ctx ∗ (slot ∗ c.chain ch ∗ c.cur cur ∗ ptsTo c.dataPtr c.dq c.bs ∗ E.Heap pa sa)

private abbrev CMCtx.errState (slot : SepProp) (ch : ProtoChainData) (extra : SepProp) : SepProp :=
  □ ctx ∗ (slot ∗ c.chain ch ∗ c.errBuf ∗ extra)

private abbrev CMCtx.sliceBuf (cur : List (BitVec 8)) : SepProp :=
  ptsTo c.bufPtrPtr .full (leBytes64 c.slicePtr) ∗
  ptsTo c.slicePtr .full (leBytes64 (c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur.length))) ∗
  ptsTo (c.slicePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 cur.length))

private abbrev CMCtx.errBud (pa sa cP cS : Nat) : Prop :=
  c.res = none ∧ c.physOut ≤ pa - cP ∧ c.slotsOut ≤ sa - cS

private abbrev CMCtx.mkLoop := decodeSubmessageLoop (mergeMessageKeyField (c.depth - 2))
private abbrev CMCtx.mkCostP := genLoopCost (mergeMessageKeyField (c.depth - 2)) E.mkFieldP E.errP
private abbrev CMCtx.mkCostS := genLoopCost (mergeMessageKeyField (c.depth - 2)) E.mkFieldS E.errS
private abbrev CMCtx.ckLoop := decodeSubmessageLoop (mergeChainKeyField (c.depth - 2))
private abbrev CMCtx.ckCostP := genLoopCost (mergeChainKeyField (c.depth - 2)) E.ckFieldP E.errP
private abbrev CMCtx.ckCostS := genLoopCost (mergeChainKeyField (c.depth - 2)) E.ckFieldS E.errS
private abbrev CMCtx.chLoop := decodeSubmessageLoop (mergeChainField c.depth)
private abbrev CMCtx.chCostP := genLoopCost (mergeChainField c.depth) (E.chainFieldP c.mode c.depth) E.errP
private abbrev CMCtx.chCostS := genLoopCost (mergeChainField c.depth) (E.chainFieldS c.mode c.depth) E.errS
private abbrev CMCtx.cfP := E.chainFieldP c.mode c.depth
private abbrev CMCtx.cfS := E.chainFieldS c.mode c.depth
private abbrev CMCtx.cmP := E.chainMergeP c.mode c.depth
private abbrev CMCtx.cmS := E.chainMergeS c.mode c.depth
private abbrev CMCtx.growP (ch : ProtoChainData) := E.grow104P c.mode ch.messageKeys.length
private abbrev CMCtx.growS (ch : ProtoChainData) := E.grow104S c.mode ch.messageKeys.length

private theorem CMCtx.hbs_lt64 : c.bs.length < 2 ^ 64 := proto_cap_lt64 c.hbs_cap
private theorem CMCtx.ab0_off {off sz : Nat} (h : off + sz ≤ 152) :
    (c.ab 0 + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := ab0_off_bound c.hab h

private theorem CMCtx.stk_slice : 80 + 32 + E.mallocStackNeed ≤ c.mcs :=
  (E.chainSubStack_bounds c.depth c.hd2).1
private theorem CMCtx.stk_slow : 96 + E.mallocStackNeed ≤ c.mcs :=
  (E.chainSubStack_bounds c.depth c.hd2).2.1
private theorem CMCtx.stk_int32 : 192 + E.mallocStackNeed ≤ c.mcs :=
  (E.chainSubStack_bounds c.depth c.hd2).2.2.1
private theorem CMCtx.stk_bytes :
    224 + (176 + uAllocStack E.mallocStackNeed E.reallocStackNeed E.freeStackNeed) ≤ c.mcs :=
  (E.chainSubStack_bounds c.depth c.hd2).2.2.2.1
private theorem CMCtx.stk_skip {sd : Nat} (hsd : sd ≤ c.depth - 1) :
    96 * (sd + 1) + 192 + E.mallocStackNeed ≤ c.mcs := by
  dsimp only [CMCtx.mcs]
  have h1 := (E.chainSubStack_bounds c.depth c.hd2).2.2.2.2.1
  have h2 : 96 * (sd + 1) ≤ 96 * ((c.depth - 1) + 1) := Nat.mul_le_mul_left 96 (by omega)
  omega
private theorem CMCtx.stk_growF : 112 + E.mallocStackNeed ≤ c.mcs :=
  (E.chainSubStack_bounds c.depth c.hd2).2.2.2.2.2.2.1
private theorem CMCtx.stk_growG : 112 + Nat.max 64 E.reallocStackNeed ≤ c.mcs :=
  (E.chainSubStack_bounds c.depth c.hd2).2.2.2.2.2.2.2.1
private theorem CMCtx.stk_from : 32 + E.mallocStackNeed ≤ c.mcs :=
  (E.chainSubStack_bounds c.depth c.hd2).2.2.2.2.2.2.2.2.1
private theorem CMCtx.stk_push : 176 + Nat.max E.mallocStackNeed E.reallocStackNeed ≤ c.mcs :=
  (E.chainSubStack_bounds c.depth c.hd2).2.2.2.2.2.2.2.2.2.1
private theorem CMCtx.stk_free : E.freeStackNeed ≤ c.mcs :=
  (E.chainSubStack_bounds c.depth c.hd2).2.2.2.2.2.2.2.2.2.2

local macro "cm_unfold" : tactic => `(tactic|
  try dsimp only [CMCtx.state, CMCtx.errState, CMCtx.mkSlot, CMCtx.errBuf, CMCtx.ab0, CMCtx.sliceBuf])

local macro "cm_apply" e:term : tactic => `(tactic| (iApply ($e); all_goals (cm_unfold; iFrame)))

/-! ## 3. Shared Exit & Error Cascade (`b17, b15..b16, b146..b180`) -/

private theorem cm_exit_ok (ch' : ProtoChainData) (bs' : List (BitVec 8)) (paCur saCur : Nat)
    (hres : c.res = some (ch', bs')) (hpa : c.physOut ≤ paCur) (hsa : c.slotsOut ≤ saCur) :
    c.state c.ab0 ch' bs' paCur saCur ⊢ c.wp 17 [.i64 0#64] := by
  cm_unfold; iStart as [#hctx [hab0 [hch [hcur [hdata hheap]]]]]
  wp_ret; dsimp only [CMCtx.retPost, CMCtx.postBody]; rw [hres]
  dsimp only [VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, List.map,
    CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
  iDestruct (E.Heap_mono hpa hsa) with [hheap] as hheap
  iSplitR [hab0]
  · iSplit; · rfl
    iFrame
  · iSplitL [hab0]; · iExact hab0
    iPureIntro

private theorem cm_exit_err_17 (t : Nat) (errPtr : BitVec 64) (ch : ProtoChainData) (errP errS : Nat)
    (hres : c.res = none) (ht1 : t ≤ 1) (hpa : c.physOut ≤ errP) (hsa : c.slotsOut ≤ errS) :
    c.errState c.ab0 ch (ProstDecodeErrLeOwn E.Block 2 errPtr ∗ E.ErrHeap t errP errS) ⊢
      c.wp 17 [.i64 errPtr] := by
  cm_unfold; iStart as [#hctx [hab0 [hch [[hbp [hsl hdata]] [herr hheap]]]]]
  wp_ret; dsimp only [CMCtx.retPost, CMCtx.postBody, ptsToU64]; rw [hres]
  dsimp only [VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, List.map,
    CallSpec.a64, CallSpec.listGetD, AbiVal.as64]
  iDestruct (protoChainModeOwn_to_own c.mode E.Block c.chainPtr .full ch) with [hch] as hch
  iDestruct (E.ErrHeap_mono ht1 hpa hsa) with [hheap] as hheap
  iSplitR [hab0]
  · iExists ch; iFrame
  · iSplitL [hab0]; · iExact hab0
    iPureIntro

private abbrev cmPushCase (c : CMCtx E) (t cap : Nat) (es : List ProstStackEntry) (errP errS : Nat) : Prop :=
  (cap = 0 ∧ es = [] ∧ t = 0 ∧ c.physOut + E.errPushP ≤ errP ∧ c.slotsOut + E.errPushS ≤ errS) ∨
  (cap = 4 ∧ es.length ≤ 1 ∧ t ≤ 1 ∧ c.physOut ≤ errP ∧ c.slotsOut ≤ errS)

set_option hygiene false in
local macro "cm_call_err_push" tier:term:max addr:term:max cap:term:max es:term:max
    hpre:term:max : tactic => `(tactic| (
  v2_call_c c.mcs 2 g5 g0 (uErrPushSpec E $tier $addr errPtr kb $cap $es ent errP errS)
    (u_err_push_ok E $tier $addr errPtr kb $cap $es ent errP errS)
    stack (dsimp only [uErrPushSpec]; exact c.stk_push)
  dsimp only [uErrPushSpec, ent, ptsToU64]
  iSplitL [hErrSlot herr hheap]
  · iSplit; · exact ⟨rfl, rfl, rfl, rfl, rfl, $hpre⟩
    iFrame
  iIntros [hErrSlot [herr hheap]]))

set_option hygiene false in
local macro "cm_call_err_from" tier:num addr:term:max kb:term:max h48:term:max hkb:term:max : tactic => `(tactic| (
  v2_call_c c.mcs 4 g1 g1 (uErrFromSpec E $tier $addr $kb paCur saCur)
    (u_err_from_ok E $tier $addr $kb paCur saCur)
    stack (dsimp only [uErrFromSpec]; exact c.stk_from)
  dsimp only [uErrFromSpec]
  iSplitL [hkbMem hheap]
  · iSplit; · exact ⟨rfl, by decide, $h48, $hkb, by omega, by omega⟩
    iFrame
  iIntros %errPtr [hkbMem [herr hheap]]))

private theorem cm_err_160 (t cap : Nat) (errPtr mPtr mLen fPtr fLen : BitVec 64)
    (ch : ProtoChainData) (kb : List (BitVec 8)) (es : List ProstStackEntry) (errP errS : Nat)
    (hres : c.res = none) (hk : ProstKindNonOwning kb) (hcase : cmPushCase c t cap es errP errS) :
    c.errState (ptsTo (c.ab 0) .full (leBytes64 errPtr) ∗ ptsToUninit (c.ab 0 + 8#64) 144) ch
      (ProstDecodeErrorInnerOwn E.Block errPtr kb cap es ∗ E.ErrHeap t errP errS) ⊢
      c.wp 160 [.i64 mPtr, .i64 mLen, .i64 fPtr, .i64 fLen] := by
  let ent : ProstStackEntry := ⟨mPtr, mLen, fPtr, fLen⟩
  have ⟨hpre, hle, hcap4, hpa', hsa'⟩ :
      ((cap = 0 ∧ es = [] ∧ t = 0 ∧ E.errPushP ≤ errP ∧ E.errPushS ≤ errS) ∨ (cap = 4 ∧ es.length < 4 ∧ t ≤ 1)) ∧
      es.length + 1 ≤ 2 ∧ prostPushCapAfter cap es.length = 4 ∧
      c.physOut ≤ (if cap = 0 then errP - E.errPushP else errP) ∧
      c.slotsOut ≤ (if cap = 0 then errS - E.errPushS else errS) := by
    rcases hcase with ⟨rfl, rfl, rfl, h4, h5⟩ | ⟨rfl, h2, ht1, h4, h5⟩
    · exact ⟨Or.inl ⟨rfl, rfl, rfl, by omega, by omega⟩, by decide, by decide, by simp; omega, by simp; omega⟩
    · exact ⟨Or.inr ⟨rfl, by omega, ht1⟩, by omega, by simp [prostPushCapAfter]; omega, by simp; omega, by simp; omega⟩
  cm_unfold; iStart as [#hctx [[hErrSlot ha8] [hch [hebuf [herr hheap]]]]]
  wp_steps
  cm_call_err_push t (c.ab 0) cap es hpre
  wp_steps; wp_jump
  iMod (forget_u64 _ _) with [hErrSlot] as ua0
  iDestruct (u_join (c.ab 0) 8 144) with [ua0 ha8] as hab0
  iDestruct (show ProstDecodeErrorInnerOwn E.Block errPtr kb 4 (es ++ [ent]) ⊢
      ProstDecodeErrLeOwn E.Block 2 errPtr by
    rw [← hcap4]; exact prostDecodeErrLe_after_push E.Block 2 errPtr kb cap es ent hk hle hcap4)
    with [herr] as herr
  cm_apply (cm_exit_err_17 c 1 errPtr ch _ _ hres (Nat.le_refl _) hpa' hsa')

private theorem cm_err_160_of_err0 (errPtr mPtr mLen fPtr fLen : BitVec 64)
    (ch : ProtoChainData) (errP errS : Nat) (hres : c.res = none)
    (hpa : c.physOut + E.errPushP ≤ errP) (hsa : c.slotsOut + E.errPushS ≤ errS) :
    c.errState (ptsTo (c.ab 0) .full (leBytes64 errPtr) ∗ ptsToUninit (c.ab 0 + 8#64) 144) ch
      (ProstDecodeErr0Own E.Block errPtr ∗ E.ErrHeap 0 errP errS) ⊢
      c.wp 160 [.i64 mPtr, .i64 mLen, .i64 fPtr, .i64 fLen] := by
  cm_unfold; iStart as [#hctx [hs [hch [hebuf [herr hheap]]]]]
  dsimp only [ProstDecodeErr0Own]; iDestruct herr as ⟨%kb, %hk, herr⟩
  cm_apply (cm_err_160 c 0 0 errPtr mPtr mLen fPtr fLen ch kb [] errP errS hres hk (Or.inl ⟨rfl, rfl, rfl, hpa, hsa⟩))

set_option hygiene false in
local macro "cm_err_ab0_from_body" tier:num cont:tactic : tactic => `(tactic| (
  have hab0 := ab0_bound c.hab; have hsum := E.err_sum_eq
  cm_unfold; iStart as [#hctx [[hkbMem ha48] [hch [hebuf hheap]]]]
  wp_steps; cm_call_err_from $tier (c.ab 0) kb (by omega) hkb; wp_jump
  iMod (forget_ptsTo hkb) with [hkbMem] as u48; iDestruct (u_join (c.ab 0) 48 104) with [u48 ha48] as hab0
  $cont))

set_option hygiene false in
local macro "cm_err_ab0_word_body" nextErr:ident : tactic => `(tactic| (
  cm_unfold; iStart as [#hctx [hab0 [hch [hebuf hheap]]]]
  iDestruct (u_split (c.ab 0) 48 104) with [hab0] as [u48 ha48]
  iDestruct (u_split (c.ab 0) 8 40) with [u48] as [u0 u8]; iMaterialize u8 as ⟨%pad, %hpad, hpadM⟩
  wp_steps; wp_jump; iDestruct (pack_kind_word (c.ab 0) hpad hk hw) with [u0 hpadM] as ⟨%kb, %hkbP, hkbM⟩
  cm_apply ($nextErr c ch kb paCur saCur hres hkbP.1 hkbP.2 hpa hsa)))

private theorem cm_err_16 (ch : ProtoChainData) (kb : List (BitVec 8)) (paCur saCur : Nat)
    (hres : c.res = none) (hkb : kb.length = 48) (hk : ProstKindNonOwning kb)
    (hpa : c.physOut + E.err72P ≤ paCur) (hsa : c.slotsOut + E.err72S ≤ saCur) :
    c.errState (ptsTo (c.ab 0) .full kb ∗ ptsToUninit (c.ab 0 + 48#64) 104) ch (E.Heap paCur saCur) ⊢ c.wp 16 [] := by
  cm_err_ab0_from_body 1 (
    iDestruct (prostDecodeErrLe_of_inner0 E.Block 2 errPtr kb hk) with [herr] as herr
    cm_apply (cm_exit_err_17 c 1 errPtr ch (paCur - E.err72P) (saCur - E.err72S) hres (Nat.le_refl _) (by omega) (by omega)))

private theorem cm_err_15 (k : Nat) (w : BitVec 64) (ch : ProtoChainData) (paCur saCur : Nat)
    (hres : c.res = none) (hk : k < 11) (hw : w = speTagBaseWord + BitVec.ofNat 64 k)
    (hpa : c.physOut + E.err72P ≤ paCur) (hsa : c.slotsOut + E.err72S ≤ saCur) :
    c.errState c.ab0 ch (E.Heap paCur saCur) ⊢ c.wp 15 [.i64 w] := by
  cm_err_ab0_word_body cm_err_16

private theorem cm_err_to_160 (bid : Nat) (hbid : bid = 148 ∨ bid = 159)
    (t cap : Nat) (errPtr : BitVec 64) (ch : ProtoChainData)
    (kb : List (BitVec 8)) (es : List ProstStackEntry) (errP errS : Nat)
    (hres : c.res = none) (hk : ProstKindNonOwning kb) (hcase : cmPushCase c t cap es errP errS) :
    c.errState c.ab0 ch (ProstDecodeErrorInnerOwn E.Block errPtr kb cap es ∗ E.ErrHeap t errP errS) ⊢
      c.wp bid [.i64 errPtr] := by
  rcases hbid with rfl | rfl <;> (
    cm_unfold; iStart as [#hctx [hab0 [hch [hebuf [herr hheap]]]]]
    iDestruct (u_split (c.ab 0) 8 144) with [hab0] as [u0 ha8]; wp_steps; wp_jump
    cm_apply (cm_err_160 c t cap errPtr _ _ _ _ ch kb es errP errS hres hk hcase))

private theorem cm_err_148_of_err0 (errPtr : BitVec 64) (ch : ProtoChainData) (errP errS : Nat)
    (hres : c.res = none) (hpa : c.physOut + E.errPushP ≤ errP) (hsa : c.slotsOut + E.errPushS ≤ errS) :
    c.errState c.ab0 ch (ProstDecodeErr0Own E.Block errPtr ∗ E.ErrHeap 0 errP errS) ⊢ c.wp 148 [.i64 errPtr] := by
  cm_unfold; iStart as [#hctx [hab0 [hch [hebuf [herr hheap]]]]]
  dsimp only [ProstDecodeErr0Own]; iDestruct herr as ⟨%kb, %hk, herr⟩
  cm_apply (cm_err_to_160 c 148 (Or.inl rfl) 0 0 errPtr ch kb [] errP errS hres hk (Or.inl ⟨rfl, rfl, rfl, hpa, hsa⟩))

private theorem cm_err_147 (ch : ProtoChainData) (kb : List (BitVec 8)) (paCur saCur : Nat)
    (hres : c.res = none) (hkb : kb.length = 48) (hk : ProstKindNonOwning kb)
    (hpa : c.physOut + E.errP ≤ paCur) (hsa : c.slotsOut + E.errS ≤ saCur) :
    c.errState (ptsTo (c.ab 0) .full kb ∗ ptsToUninit (c.ab 0 + 48#64) 104) ch (E.Heap paCur saCur) ⊢ c.wp 147 [] := by
  cm_err_ab0_from_body 0 (
    cm_apply (cm_err_to_160 c 148 (Or.inl rfl) 0 0 errPtr ch kb [] (paCur - E.err72P) (saCur - E.err72S) hres hk
      (Or.inl ⟨rfl, rfl, rfl, by omega, by omega⟩)))

private theorem cm_err_146 (k : Nat) (w : BitVec 64) (ch : ProtoChainData) (paCur saCur : Nat)
    (hres : c.res = none) (hk : k < 11) (hw : w = speTagBaseWord + BitVec.ofNat 64 k)
    (hpa : c.physOut + E.errP ≤ paCur) (hsa : c.slotsOut + E.errS ≤ saCur) :
    c.errState c.ab0 ch (E.Heap paCur saCur) ⊢ c.wp 146 [.i64 w] := by
  cm_err_ab0_word_body cm_err_147

set_option hygiene false in
local macro "cm_err_push0_body" addr:term:max stepTac:tactic rejoinTac:tactic contTac:tactic : tactic => `(tactic| (
  let ent : ProstStackEntry := ⟨mPtr, mLen, fPtr, fLen⟩
  dsimp only [ProstDecodeErr0Own]; iDestruct herr as ⟨%kb, %hk, herr⟩; wp_steps
  cm_call_err_push 0 ($addr) 0 [] (Or.inl ⟨rfl, rfl, rfl, by omega, by omega⟩)
  simp only [↓reduceIte, List.nil_append]; $stepTac; wp_jump
  iMod (forget_u64 _ _) with [hErrSlot] as hSlotF; $rejoinTac; $contTac))

private theorem cm_err_166 (errPtr mPtr mLen fPtr fLen : BitVec 64)
    (ch : ProtoChainData) (errP errS : Nat) (hres : c.res = none)
    (hpa : c.physOut + E.errPushP ≤ errP) (hsa : c.slotsOut + E.errPushS ≤ errS) :
    c.errState (ptsTo (c.ab 0) .full (leBytes64 errPtr) ∗ ptsToUninit (c.ab 0 + 8#64) 144) ch
      (ProstDecodeErr0Own E.Block errPtr ∗ E.ErrHeap 0 errP errS) ⊢
      c.wp 166 [.i64 mPtr, .i64 mLen, .i64 fPtr, .i64 fLen] := by
  cm_unfold; iStart as [#hctx [[hErrSlot ha8] [hch [hebuf [herr hheap]]]]]
  cm_err_push0_body (c.ab 0) wp_steps
    (iDestruct (u_join (c.ab 0) 8 144) with [hSlotF ha8] as hab0)
    (cm_apply (cm_err_to_160 c 148 (Or.inl rfl) 1 4 errPtr ch kb [ent] (errP - E.errPushP) (errS - E.errPushS) hres hk
      (Or.inr ⟨rfl, by simp, Nat.le_refl _, by omega, by omega⟩)))

set_option hygiene false in
local macro "cm_drop_mk_vec" addr:term:max off:num ht2:ident k:ident : tactic => `(tactic| (
  iDestruct (unpack_vec_u8 E.Block $addr _) with [hv] as
    ⟨%vCap, %vPtr, %hvP, hdrop0, hdrop1, hdrop2, hdropR⟩
  obtain ⟨_, hvLe, hv63, hvNz, hvBd⟩ := hvP
  have hvOff1 : ($addr) + 8#64 = c.ab 0 + BitVec.ofNat 64 ($off + 8) := by bv_omega
  have hvOff2 : ($addr) + 16#64 = c.ab 0 + BitVec.ofNat 64 ($off + 16) := by bv_omega
  rw [hvOff1, hvOff2]
  wp_steps
  wp_branch hvZero
  · have h0 : vCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hvZero
    subst h0; simp only [↓reduceIte]; iClear hdropR
    rw [← hvOff1, ← hvOff2]
    iMod (forget_vec_hdr _ _ _ _) with [hdrop0 hdrop1 hdrop2] as hdropOut
    iApply ($k); dsimp only [tail]; cm_unfold; iFrame
  · have hnz : vCap ≠ 0 := fun h0 => by subst h0; simp at hvZero
    simp only [hnz, ↓reduceIte]; iDestruct hdropR as [hvBs [hvU hvBlk]]
    wp_steps
    iMod (forget_ptsTo rfl) with [hvBs] as hvU0
    iDestruct (vec_uninit_join hvLe hvBd) with [hvU0 hvU] as hvFull
    v2_call_c c.mcs 1 g3 g0 (freeBlockNoRefundSpec (E.ErrHeap t) E.Block vPtr vCap errP errS E.freeStackNeed)
      (u_dealloc_err_ok E t $ht2 vPtr vCap errP errS c.hpl c.hrt)
      stack (dsimp only [freeBlockNoRefundSpec]; exact c.stk_free)
    dsimp only [freeBlockNoRefundSpec]
    iSplitL [hvFull hvBlk hheap]
    · iSplit; · exact ⟨rfl, hvNz⟩
      iFrame
    iIntros hheap
    wp_jump; rw [← hvOff1, ← hvOff2]
    iMod (forget_vec_hdr _ _ _ _) with [hdrop0 hdrop1 hdrop2] as hdropOut
    iApply ($k); dsimp only [tail]; cm_unfold; iFrame))

private theorem cm_err_151 (t cap : Nat) (errPtr : BitVec 64) (ch : ProtoChainData)
    (mk : ProtoMessageKeyData) (kb : List (BitVec 8)) (es : List ProstStackEntry) (errP errS : Nat)
    (hres : c.res = none) (hk : ProstKindNonOwning kb) (hcase : cmPushCase c t cap es errP errS) :
    c.errState (c.mkSlot mk) ch (ProstDecodeErrorInnerOwn E.Block errPtr kb cap es ∗ E.ErrHeap t errP errS) ⊢
      c.wp 151 [.i64 errPtr] := by
  have ht2 : t ≤ 2 := by rcases hcase with ⟨_, _, rfl, _, _⟩ | ⟨_, _, ht1, _, _⟩ <;> omega
  have h64 : (2 : Nat) ^ 63 < 2 ^ 64 := by decide
  cm_unfold; iStart as [#hctx [[hmk ha104] [hch [hebuf [herr hheap]]]]]
  dsimp only [ProtoMessageKeyOwn, ptsToU32]
  iDestruct hmk as ⟨%pad4, %hmkP, hv, hv1, hv2, hv3, hidx, hpad⟩
  obtain ⟨_, hpad4⟩ := hmkP
  let tail (vecs : SepProp) : SepProp :=
    c.errState (vecs ∗ ptsTo (c.ab 0 + 96#64) .full (leBytes32 mk.index) ∗
      ptsTo (c.ab 0 + 100#64) .full pad4 ∗ ptsToUninit (c.ab 0 + 104#64) 48)
      ch (ProstDecodeErrorInnerOwn E.Block errPtr kb cap es ∗ E.ErrHeap t errP errS)
  let u (p : BitVec 64) := ptsToUninit p 24
  let v (p : BitVec 64) (bs : List (BitVec 8)) := RustVecU8Own E.Block p .full bs
  have hstep159 : tail (u (c.ab 0) ∗ u (c.ab 0 + 24#64) ∗ u (c.ab 0 + 48#64) ∗ u (c.ab 0 + 72#64)) ⊢
      c.wp 159 [.i64 errPtr] := by
    dsimp only [tail, u]; cm_unfold
    iStart as [#hctx [[[u0 [u24 [u48 u72]]] [hidx [hpad ha104]]] [hch [hebuf [herr hheap]]]]]
    iMod (forget_u32 _ _) with [hidx] as u96; iMod (forget_ptsTo hpad4) with [hpad] as u100
    iDestruct (Entails.of_eq (by close_uninit_split :
      (ptsToUninit (c.ab 0) 24 ∗ ptsToUninit (c.ab 0 + 24#64) 24 ∗
        ptsToUninit (c.ab 0 + 48#64) 24 ∗ ptsToUninit (c.ab 0 + 72#64) 24 ∗
        ptsToUninit (c.ab 0 + 96#64) 4 ∗ ptsToUninit (c.ab 0 + 100#64) 4 ∗
        ptsToUninit (c.ab 0 + 104#64) 48) = c.ab0)) with [u0 u24 u48 u72 u96 u100 ha104] as hab0
    cm_apply (cm_err_to_160 c 159 (Or.inr rfl) t cap errPtr ch kb es errP errS hres hk hcase)
  have hstep157 : tail (u (c.ab 0) ∗ u (c.ab 0 + 24#64) ∗ u (c.ab 0 + 48#64) ∗ v (c.ab 0 + 72#64) mk.seed) ⊢
      c.wp 157 [.i64 errPtr] := by
    dsimp only [tail, u, v]; cm_unfold
    iStart as [#hctx [[[u0 [u24 [u48 hv]]] rest] [hch [hebuf [herr hheap]]]]]
    cm_drop_mk_vec (c.ab 0 + 72#64) 72 ht2 hstep159
  have hstep155 : tail (u (c.ab 0) ∗ u (c.ab 0 + 24#64) ∗ v (c.ab 0 + 48#64) mk.iv ∗ v (c.ab 0 + 72#64) mk.seed) ⊢
      c.wp 155 [.i64 errPtr] := by
    dsimp only [tail, u, v]; cm_unfold
    iStart as [#hctx [[[u0 [u24 [hv hv3]]] rest] [hch [hebuf [herr hheap]]]]]
    cm_drop_mk_vec (c.ab 0 + 48#64) 48 ht2 hstep157
  have hstep153 : tail (u (c.ab 0) ∗ v (c.ab 0 + 24#64) mk.macKey ∗ v (c.ab 0 + 48#64) mk.iv ∗ v (c.ab 0 + 72#64) mk.seed) ⊢
      c.wp 153 [.i64 errPtr] := by
    dsimp only [tail, u, v]; cm_unfold
    iStart as [#hctx [[[u0 [hv [hv2 hv3]]] rest] [hch [hebuf [herr hheap]]]]]
    cm_drop_mk_vec (c.ab 0 + 24#64) 24 ht2 hstep155
  cm_drop_mk_vec (c.ab 0) 0 ht2 hstep153

private theorem cm_err_151_of_err0 (errPtr : BitVec 64) (ch : ProtoChainData)
    (mk : ProtoMessageKeyData) (errP errS : Nat) (hres : c.res = none)
    (hpa : c.physOut + E.errPushP ≤ errP) (hsa : c.slotsOut + E.errPushS ≤ errS) :
    c.errState (c.mkSlot mk) ch (ProstDecodeErr0Own E.Block errPtr ∗ E.ErrHeap 0 errP errS) ⊢
      c.wp 151 [.i64 errPtr] := by
  cm_unfold; iStart as [#hctx [hmk [hch [hebuf [herr hheap]]]]]
  dsimp only [ProstDecodeErr0Own]; iDestruct herr as ⟨%kb, %hk, herr⟩
  cm_apply (cm_err_151 c 0 0 errPtr ch mk kb [] errP errS hres hk (Or.inl ⟨rfl, rfl, rfl, hpa, hsa⟩))

private theorem cm_err_150_kb (k : Nat) (w : BitVec 64) (ch : ProtoChainData)
    (mk : ProtoMessageKeyData) (pad : List (BitVec 8)) (paCur saCur : Nat)
    (hres : c.res = none) (hpad : pad.length = 40) (hk : k < 11)
    (hw : w = speTagBaseWord + BitVec.ofNat 64 k)
    (hpa : c.physOut + E.errP ≤ paCur) (hsa : c.slotsOut + E.errS ≤ saCur) :
    c.errState (ProtoMessageKeyOwn E.Block (c.ab 0) .full mk ∗
      ptsToUninit (c.ab 0 + 104#64) 8 ∗ ptsTo (c.ab 0 + 112#64) .full pad) ch (E.Heap paCur saCur) ⊢
      c.wp 150 [.i64 w] := by
  have hb104 := c.ab0_off (off := 104) (sz := 48) (by omega)
  have hsum := E.err_sum_eq
  cm_unfold; iStart as [#hctx [[hmk [u104 hpadM]] [hch [hebuf hheap]]]]
  wp_steps_off
  have hj := ptsTo_join_u64 (c.ab 0 + 104#64) w pad (by omega)
  rw [show (c.ab 0 + 104#64) + 8#64 = c.ab 0 + 112#64 by bv_omega] at hj
  iDestruct (Entails.of_eq hj) with [u104 hpadM] as hkbMem
  have hlen48 : (leBytes64 w ++ pad).length = 48 := by simp [leBytes64, hpad]
  cm_call_err_from 0 (c.ab 0 + 104#64) (leBytes64 w ++ pad) hb104 hlen48
  wp_steps; wp_jump
  iMod (forget_ptsTo hlen48) with [hkbMem] as ha104
  cm_apply (cm_err_151 c 0 0 errPtr ch mk (leBytes64 w ++ pad) [] (paCur - E.err72P) (saCur - E.err72S) hres
    (prostKindNonOwning_of_word pad hpad hk hw) (Or.inl ⟨rfl, rfl, rfl, by omega, by omega⟩))

private theorem cm_err_150 (k : Nat) (w : BitVec 64) (ch : ProtoChainData)
    (mk : ProtoMessageKeyData) (paCur saCur : Nat) (hres : c.res = none) (hk : k < 11)
    (hw : w = speTagBaseWord + BitVec.ofNat 64 k)
    (hpa : c.physOut + E.errP ≤ paCur) (hsa : c.slotsOut + E.errS ≤ saCur) :
    c.errState (c.mkSlot mk) ch (E.Heap paCur saCur) ⊢ c.wp 150 [.i64 w] := by
  cm_unfold; iStart as [#hctx [[hmk ha104] [hch [hebuf hheap]]]]
  iDestruct (u_split (c.ab 0 + 104#64) 8 40) with [ha104] as [u104 u112]
  rw [show (c.ab 0 + 104#64) + 8#64 = c.ab 0 + 112#64 by bv_omega]
  iMaterialize u112 as ⟨%pad, %hpad, hpadM⟩
  cm_apply (cm_err_150_kb c k w ch mk pad paCur saCur hres hpad hk hw hpa hsa)

private theorem cm_err_180 (errPtr mPtr mLen fPtr fLen : BitVec 64) (ch : ProtoChainData)
    (mk : ProtoMessageKeyData) (errP errS : Nat) (hres : c.res = none)
    (hpa : c.physOut + E.errPushP ≤ errP) (hsa : c.slotsOut + E.errPushS ≤ errS) :
    c.errState (ProtoMessageKeyOwn E.Block (c.ab 0) .full mk ∗
      ptsTo (c.ab 0 + 104#64) .full (leBytes64 errPtr) ∗ ptsToUninit (c.ab 0 + 112#64) 40) ch
      (ProstDecodeErr0Own E.Block errPtr ∗ E.ErrHeap 0 errP errS) ⊢
      c.wp 180 [.i64 mPtr, .i64 mLen, .i64 fPtr, .i64 fLen] := by
  cm_unfold; iStart as [#hctx [[hmk [hErrSlot u112]] [hch [hebuf [herr hheap]]]]]
  cm_err_push0_body (c.ab 0 + 104#64) wp_steps_off
    (rw [show c.ab 0 + 112#64 = (c.ab 0 + 104#64) + 8#64 by bv_omega]
     iDestruct (u_join (c.ab 0 + 104#64) 8 40) with [hSlotF u112] as ha104)
    (cm_apply (cm_err_151 c 1 4 errPtr ch mk kb [ent] (errP - E.errPushP) (errS - E.errPushS) hres hk
      (Or.inr ⟨rfl, by simp, Nat.le_refl _, by omega, by omega⟩)))

private theorem cm_err_170 (wtVal : BitVec 64) (ch : ProtoChainData) (paCur saCur : Nat)
    (hres : c.res = none) (hpa : c.physOut + E.errP ≤ paCur) (hsa : c.slotsOut + E.errS ≤ saCur) :
    c.errState c.ab0 ch (E.Heap paCur saCur) ⊢ c.wp 170 [.i64 wtVal] := by
  have hb104 := c.ab0_off (off := 104) (sz := 48) (by omega)
  have hsum := E.err_sum_eq
  cm_unfold; iStart as [#hctx [hab0 [hch [hebuf hheap]]]]
  iDestruct (Entails.of_eq (by symm; close_uninit_split :
    ptsToUninit (c.ab 0) 152 = (ptsToUninit (c.ab 0) 104 ∗ ptsToUninit (c.ab 0 + 104#64) 8 ∗
      ptsToUninit (c.ab 0 + 112#64) 1 ∗ ptsToUninit (c.ab 0 + 113#64) 1 ∗
      ptsToUninit (c.ab 0 + 114#64) 38))) with [hab0] as [u0 [u104 [u112 [u113 u114]]]]
  iMaterialize u114 as ⟨%pad38, %hpad38, hpad38M⟩
  wp_steps_off
  rw [show c.ab 0 + 112#64 = (c.ab 0 + 104#64) + 8#64 by bv_omega,
    show c.ab 0 + 113#64 = (c.ab 0 + 104#64) + 9#64 by bv_omega,
    show c.ab 0 + 114#64 = (c.ab 0 + 104#64) + 10#64 by bv_omega]
  iDestruct (pack_kind_wt (c.ab 0 + 104#64) (BitVec.truncate 8 wtVal) (BitVec.truncate 8 2#32) hpad38)
    with [u104 u112 u113 hpad38M] as ⟨%kb, %hkbP, hkbMem⟩
  cm_call_err_from 0 (c.ab 0 + 104#64) kb hb104 hkbP.1
  wp_steps; wp_jump
  iMod (forget_ptsTo hkbP.1) with [hkbMem] as u104_48
  iDestruct (u_join (c.ab 0) 104 48) with [u0 u104_48] as hab0
  cm_apply (cm_err_to_160 c 159 (Or.inr rfl) 0 0 errPtr ch kb [] (paCur - E.err72P) (saCur - E.err72S) hres hkbP.2
    (Or.inl ⟨rfl, rfl, rfl, by omega, by omega⟩))

/-! ## 4. Shared Varint, Sub-Call, & Key-Decode Tactics -/

set_option hygiene false in
local macro "cm_z_branch" : tactic => `(tactic| (
  wp_steps
  wp_branch hb_z <;> first | (exfalso; simp at hb_z; done) | (exfalso; revert hb_z; decide) | skip))

set_option hygiene false in
local macro "cm_nz_err_branch" : tactic => `(tactic| (
  wp_steps
  wp_branch hb_nz <;> first
    | (have hr0_0 : r0 = 0#64 := by simpa using hb_nz
       iDestruct (prostDecodeErr0Own_peek_nz E.Block r0) with [herr] as [%hr0_nz _]
       exact False.elim (hr0_nz hr0_0))
    | skip))

set_option hygiene false in
local macro "cm_vs_lo" addr:term:max off:num v32:term:max hv:term:max : tactic => `(tactic| (
  dsimp only [ptsToU64]
  iDestruct (Entails.of_eq (ptsToU64_lo_split $addr $v32 $hv)) with [h0] as [h0lo h0hi]
  try rw [show ($addr) + 8#64 = c.ab 0 + BitVec.ofNat 64 ($off + 8) by bv_omega,
          show ($addr) + 16#64 = c.ab 0 + BitVec.ofNat 64 ($off + 16) by bv_omega]
  wp_steps_off; wp_branch hbit <;> first | (exfalso; simp at hbit; done) | skip; wp_steps_off))

set_option hygiene false in
local macro "cm_vs_forget" addr:term:max off:num rem:num v32:term:max b16:term:max h16:term:max : tactic => `(tactic| (
  try rw [show c.ab 0 + BitVec.ofNat 64 ($off + 8) = ($addr) + 8#64 by bv_omega,
          show c.ab 0 + BitVec.ofNat 64 ($off + 16) = ($addr) + 16#64 by bv_omega]
  try rw [show c.ab 0 + BitVec.ofNat 64 ($off + 4) = ($addr) + 4#64 by bv_omega]
  try rw [show c.ab 0 + BitVec.ofNat 64 ($off + 24) = ($addr) + 24#64 by bv_omega]
  iMod (forget_res24 $addr $v32 _ $b16 $rem $h16 (by omega)) with [h0lo h0hi h8 h16 uRest] as hSlotU))

-- Expects the target uninit slot (`ab0` or `ab0+104`) to be named `hSlotU` in context.
set_option hygiene false in
local macro "cm_varint_slice" addr:term:max off:num rem:num hafter:ident herr_tac:tactic : tactic => `(tactic| (
  iDestruct (u_split $addr 24 $rem) with [hSlotU] as [uSret uRest]
  wp_steps
  v2_call_c c.mcs 8 g3 g0
    (uSubDecodeVarintSliceSpec E.Heap E.Block E.ErrHeap E.mallocStackNeed E.errP E.errS E.err72P E.err72S
      $addr c.dataPtr c.dq c.bs (b0 :: rest) paCur saCur)
    (E.sub_decode_varint_slice_ok $addr c.dataPtr c.dq c.bs (b0 :: rest) paCur saCur)
    stack (dsimp only [uSubDecodeVarintSliceSpec]; exact c.stk_slice)
  dsimp only [uSubDecodeVarintSliceSpec]
  iSplitL [uSret hdata hheap]
  · iSplit; · exact ⟨rfl, rfl, by simp, ⟨List.cons_ne_nil _ _, hsafe⟩, hcur_le, hdrop, c.hbs_cap,
      (by simpa using c.ab0_off (off := $off) (sz := 24) (by omega)), c.hbnd, hpa_ve, hsa_ve⟩
    iFrame
  iIntros hdvPost
  cases hdv : decodeVarint (b0 :: rest) with
  | some p =>
    rcases p with ⟨vOut, cur1⟩; dsimp only; iDestruct hdvPost as [h0 [h8 [h16 [hdata hheap]]]]
    obtain ⟨hnlt, hcur1_le, hcur1_drop, hcur_adv⟩ :=
      slice_varint_cursor_advance_u64 c.hbs_cap hbp8 hsl16 c.hbnd hcur_le hdrop hdv
    cm_vs_lo $addr $off 0#32 (Or.inl rfl)
    wp_branch hcc
    · exfalso; exact hnlt (by simpa [AtomSep.conditionHolds_CC_subPState, BitVec.lt_def] using hcc)
    · wp_steps_off; wp_jump; wp_steps; wp_jump
      cm_vs_forget $addr $off $rem 0#32 (leBytes64 _) (AtomSep.Pure.leBytes64_length _)
      iDestruct (hcur_adv) with [hbp hs0 hs1] as hcur
      cm_apply ($hafter vOut cur1 hdv hcur1_le hcur1_drop)
  | none =>
    dsimp only; iDestruct hdvPost as ⟨%boxPtr, %pad8, %hbP, h0, h8, h16, herr, hdata, hheap⟩
    obtain ⟨hpad8, _⟩ := hbP
    cm_vs_lo $addr $off 1#32 (Or.inr rfl); wp_jump
    cm_vs_forget $addr $off $rem 1#32 pad8 hpad8
    iMod (forget_u64_pair c.slicePtr _ _) with [hs0 hs1] as hsl; $herr_tac))

set_option hygiene false in
local macro "cm_varint_3path" hafter_slow:ident hafter_fast:ident herr_slow:tactic : tactic => `(tactic| (
  have hcons_bs := ptsTo_sub_cons_u8 (dq := c.dq) c.hbs_cap c.hbnd hcur_le hdrop
  dsimp only [ptsToU8] at hcons_bs
  simp only [List.length_cons] at hcons_bs
  iDestruct (Entails.of_eq hcons_bs) with [hdata] as [hpre [hb0 hpost]]
  wp_steps
  try (rw [show c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1) + 1) =
      c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1)) + 1#64 by
    simp only [BitVec.ofNat_add, BitVec.add_assoc]])
  iDestruct (Entails.of_eq hcons_bs.symm) with [hpre hb0 hpost] as hdata
  wp_branch hmsb
  · wp_steps
    wp_branch hhi10
    · have h11 : 11 ≤ (b0 :: rest).length := by
        have h' : 10 < (BitVec.ofNat 64 (rest.length + 1)).toNat := by
          simpa [AtomSep.conditionHolds_HI_subPState, BitVec.lt_def] using hhi10
        rw [ofNat64_toNat hcur_lt64] at h'; simp; omega
      cm_apply (hslice_sub (Or.inl h11))
    · have hlast_bs := ptsTo_focus_cur_last c.dataPtr c.dq c.bs (b0 :: rest) hne hcur_le hdrop c.hbs_lt64
      simp only [List.length_cons] at hlast_bs
      iDestruct (Entails.of_eq hlast_bs) with [hdata] as [hpreL hlastB]
      wp_steps
      rw [cur_last_eq_sub c.dataPtr c.bs.length (rest.length + 1)]
      iDestruct (Entails.of_eq hlast_bs.symm) with [hpreL hlastB] as hdata
      wp_branch hlast31
      · have hcur_pack := pack_cursor_u64 hbp8 hsl16 (cur := b0 :: rest) hcur_bnd
        simp only [List.length_cons] at hcur_pack
        iDestruct (hcur_pack) with [hbp hs0 hs1] as hcur
        wp_steps
        v2_call_c c.mcs 0 g1 g2
          (uSubDecodeVarintSlowSpec E.Heap E.Block E.ErrHeap E.mallocStackNeed E.errP E.errS E.err72P E.err72S
            c.bufPtrPtr c.slicePtr c.dataPtr c.dq c.bs (b0 :: rest) paCur saCur)
          (E.sub_decode_varint_slow_ok c.bufPtrPtr c.slicePtr c.dataPtr c.dq c.bs (b0 :: rest) paCur saCur)
          stack (dsimp only [uSubDecodeVarintSlowSpec]; exact c.stk_slow)
        dsimp only [uSubDecodeVarintSlowSpec]
        iSplitL [hcur hdata hheap]
        · iSplit; · exact ⟨rfl, hcur_le, hdrop, c.hbs_cap, c.hbnd, hpa_ve, hsa_ve⟩
          iFrame
        iIntros %r0 %r1 hslowPost
        cases hdv : decodeVarint (b0 :: rest) with
        | some p =>
          rcases p with ⟨vOut, cur1⟩; dsimp only
          iDestruct hslowPost as [%hsP [hcur1 [hdata hheap]]]
          obtain ⟨hr0, hr1, hcur1_le, hcur1_drop⟩ := hsP; subst hr0; rw [hr1]
          wp_steps
          wp_branch hbit <;> first | (exfalso; simp at hbit; done) | skip
          cm_apply ($hafter_slow vOut cur1 hdv hcur1_le hcur1_drop)
        | none =>
          dsimp only; iDestruct hslowPost as [%hsP [hbp [hslRef [hdata [herr hheap]]]]]
          obtain ⟨hr0, hr1_nz⟩ := hsP; subst hr0
          wp_steps
          wp_branch hbit <;> first | (exfalso; simp at hbit; done) | skip
          $herr_slow
      · have hb7 := lsb7_false_of_sext32_zext64_lsb31_false ((b0 :: rest).getLast hne) (by simpa using hlast31)
        cm_apply (hslice_sub (Or.inr hb7))
  · have hdv := decodeVarint_fast1 (rest := rest) (by simpa using hmsb)
    obtain ⟨hr_le, hr_drop, hcur_adv⟩ := fast1_cursor_advance_u64 c.hbs_cap hbp8 hsl16 c.hbnd hcur_le hdrop
    wp_steps; wp_jump; wp_steps; wp_jump
    have hcur_adv' : (ptsTo c.bufPtrPtr .full (leBytes64 c.slicePtr) ∗
        ptsTo c.slicePtr .full (leBytes64 (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1) + 1))) ∗
        ptsTo (c.slicePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 (rest.length + 1) - 1#64))) ⊢
        c.cur rest := hcur_adv
    iDestruct (hcur_adv') with [hbp hs0 hs1] as hcur1
    cm_apply ($hafter_fast (b0.signExtend 64) rest hdv hr_le hr_drop)))

set_option hygiene false in
local macro "cm_ab0_key_pair_err" err16:ident kNum:num extraSteps:tactic hwProof:term:max : tactic => `(tactic| (
  obtain ⟨hres, hpo, hso⟩ := herr_out (hloop_dk hdk)
  rw [hcostP_dk hdk] at hpa_in hpo; rw [hcostS_dk hdk] at hsa_in hso
  iDestruct (Entails.of_eq (by symm; close_uninit_split :
    ptsToUninit (c.ab 0) 152 = (ptsToUninit (c.ab 0) 8 ∗ ptsToUninit (c.ab 0 + 8#64) 8 ∗
      ptsToUninit (c.ab 0 + 16#64) 32 ∗ ptsToUninit (c.ab 0 + 48#64) 104))) with [hab0] as [u0 [u8 [u16 ha48]]]
  iMaterialize u16 as ⟨%pad32, %hpad32, hpadM⟩
  iMod (forget_cursor _ _ _ _) with [hcur] as [hbp hsl]
  wp_steps; wp_jump; $extraSteps
  iDestruct (pack_kind_pair (c.ab 0) hpad32 (k := $kNum) (by decide) $hwProof) with [u0 u8 hpadM] as ⟨%kb, %hkbP, hkbM⟩
  cm_apply ($err16 c ch kb paCur saCur hres hkbP.1 hkbP.2 (by omega) (by omega))))

set_option hygiene false in
local macro "cm_decode_key_ab0" err16:ident err15:ident : tactic => `(tactic| (
  wp_steps; wp_branch hhi32
  on_goal 1 => (
    have hdk := decodeKey_none_of_hi32 hdv (by simpa [bne_iff_ne] using hhi32)
    cm_ab0_key_pair_err $err16 4 (wp_steps; wp_jump) (by dsimp only [speTagBaseWord]; decide))
  have hhi_f : (key >>> 32 != 0#64) = false := by simpa using hhi32
  wp_steps; wp_branch hwt_cs
  on_goal 1 => (
    have hdk := decodeKey_none_of_wt_ge6 hdv hhi_f (by simpa [AtomSep.conditionHolds_CS_subPState, BitVec.le_def] using hwt_cs)
    cm_ab0_key_pair_err $err16 3 skip rfl)
  have hlt6 : key &&& 7#64 < 6#64 := by simpa [AtomSep.conditionHolds_CS_subPState, BitVec.lt_def] using hwt_cs
  wp_steps; wp_branch htag0
  on_goal 1 => (
    have hdk := decodeKey_none_of_tag0 hdv hhi_f hlt6 (by simpa [AtomSep.conditionHolds_EQ_subPState] using htag0)
    obtain ⟨hres, hpo, hso⟩ := herr_out (hloop_dk hdk)
    rw [hcostP_dk hdk] at hpa_in hpo; rw [hcostS_dk hdk] at hsa_in hso
    iMod (forget_cursor _ _ _ _) with [hcur] as [hbp hsl]
    wp_steps; wp_jump
    cm_apply ($err15 c 5 _ ch paCur saCur hres (by decide)
      (by dsimp only [speTagBaseWord]; decide) (by omega) (by omega)))))

set_option hygiene false in
local macro "cm_valid_key" : tactic => `(tactic| (
  obtain ⟨wt, hwt_bv64, htag_bv32, htag_pos, htag29, hdk⟩ := decodeKey_some_of_valid hdv hhi_f hlt6
    (by simpa [AtomSep.conditionHolds_EQ_subPState] using htag0)
  generalize htag_def : key.toNat / 8 = tag at htag_bv32 htag_pos htag29 hdk
  have hwt_tr8_raw : (key &&& 7#64).truncate 8 = BitVec.ofNat 8 wt.toNat := by rw [hwt_bv64]; cases wt <;> decide
  have hwt_tr8 : BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 (key &&& 7#64))) =
      BitVec.ofNat 8 wt.toNat := by rw [hwt_bv64]; cases wt <;> decide
  have htag_tr32 : BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 key >>> 3)) =
      BitVec.ofNat 32 tag := by rw [htag_bv32]; clear *- ; bv_solve))

set_option hygiene false in
local macro "cm_ab0_wt_err" errFn:ident chArg:term:max wtByte:term:max hres:ident : tactic => `(tactic| (
  iDestruct (Entails.of_eq (by symm; close_uninit_split :
    ptsToUninit (c.ab 0) 152 = (ptsToUninit (c.ab 0) 8 ∗ ptsToUninit (c.ab 0 + 8#64) 1 ∗
      ptsToUninit (c.ab 0 + 9#64) 1 ∗ ptsToUninit (c.ab 0 + 10#64) 38 ∗
      ptsToUninit (c.ab 0 + 48#64) 104))) with [hab0] as [u0 [u8 [u9 [u10 ha48]]]]
  iMaterialize u10 as ⟨%pad38, %hpad38, hpad38M⟩
  wp_steps; wp_jump; wp_steps; wp_jump
  iDestruct (pack_kind_wt (c.ab 0) $wtByte (BitVec.truncate 8 2#32) hpad38)
    with [u0 u8 u9 hpad38M] as ⟨%kb, %hkbP, hkbM⟩
  cm_apply ($errFn c $chArg kb paCur saCur $hres hkbP.1 hkbP.2 (by omega) (by omega))))

set_option hygiene false in
local macro "cm_mk_key_err" k:num val:term:max hdk:ident : tactic => `(tactic| (
  obtain ⟨hres, hpa_out, hsa_out⟩ := herr_out (decodeSubmessageLoop_none_of_dk _ mkRem fuel hnle $hdk)
  dsimp only [CMCtx.mkCostP, CMCtx.mkCostS] at hpa_in hpa_out hsa_in hsa_out
  rw [genLoopCost_none_of_dk _ _ _ mkRem fuel hnle $hdk] at hpa_in hpa_out
  rw [genLoopCost_none_of_dk _ _ _ mkRem fuel hnle $hdk] at hsa_in hsa_out
  iMod (forget_cursor _ _ _ _) with [hcur] as [hbp hsl]
  iDestruct (Entails.of_eq (by symm; close_uninit_split :
    ptsToUninit (c.ab 0 + 104#64) 48 = (ptsToUninit (c.ab 0 + 104#64) 8 ∗
      ptsToUninit (c.ab 0 + 112#64) 8 ∗ ptsToUninit (c.ab 0 + 120#64) 32))) with [ha104] as [u104 [u112 u120]]
  iMaterialize u120 as ⟨%pad32, %hpad32, hpad32M⟩
  wp_steps_off; wp_jump
  have hj := ptsTo_join_u64 (c.ab 0 + 112#64) $val pad32 (by omega)
  rw [show (c.ab 0 + 112#64) + 8#64 = c.ab 0 + 120#64 by bv_omega] at hj
  iDestruct (Entails.of_eq hj) with [u112 hpad32M] as hpad40
  cm_apply (cm_err_150_kb c $k _ ch mk (leBytes64 $val ++ pad32) paCur saCur hres (by simp [leBytes64, hpad32])
    (by decide) (by dsimp only [speTagBaseWord]; decide) (by omega) (by omega))))

set_option hygiene false in
local macro "cm_bytes_call" addr:term:max hvec:ident curBs:term:max hwt_tr:ident
    ok_tac:tactic err_tac:tactic : tactic => `(tactic| (
  wp_steps
  v2_call_c c.mcs 6 g3 g1
    (uSubBytesMergeSpec E.Heap E.Block E.ErrHeap E.mallocStackNeed E.reallocStackNeed E.freeStackNeed
      E.errPushP E.errPushS E.bytesP E.bytesS wt $addr
      c.bufPtrPtr c.slicePtr c.dataPtr c.dq $curBs c.bs cur1 paCur saCur)
    (E.sub_bytes_merge_ok wt $addr c.bufPtrPtr c.slicePtr c.dataPtr c.dq $curBs c.bs cur1 paCur saCur)
    stack (dsimp only [uSubBytesMergeSpec]; exact c.stk_bytes)
  dsimp only [uSubBytesMergeSpec]
  iSplitL [$hvec hcur hdata hheap]
  · iSplit; · exact ⟨$hwt_tr, rfl, rfl, hcur1_le, hcur1_drop, c.hbs_cap, c.hbnd, hpa_b, hsa_b⟩
    iFrame
  iIntros %r0 hbmPost
  cases hmb : mergeBytes wt cur1 with
  | some p =>
    rcases p with ⟨val, cur2⟩; dsimp only
    iDestruct hbmPost as [%hbmP [hvec' [hcur2 [hdata hheap]]]]
    obtain ⟨hr0, hcur2_le, hcur2_drop⟩ := hbmP; subst hr0
    have ⟨_, _, _, hdrop2⟩ := mergeBytes_some_drop hmb
    $ok_tac
  | none =>
    dsimp only
    iDestruct hbmPost as [hvec' [hbp [hsl [hdata [herr hheap]]]]]
    $err_tac))

set_option hygiene false in
local macro "cm_int32_call" addr:term:max hidx:ident curVal:term:max hwt_tr:ident hbd4:term:max
    ok_tac:tactic err_tac:tactic : tactic => `(tactic| (
  wp_steps
  v2_call_c c.mcs 7 g3 g1
    (uSubInt32MergeSpec E.Heap E.Block E.ErrHeap E.mallocStackNeed E.errP E.errS E.err72P E.err72S
      wt $addr c.bufPtrPtr c.slicePtr c.dataPtr c.dq $curVal c.bs cur1 paCur saCur)
    (E.sub_int32_merge_ok wt $addr c.bufPtrPtr c.slicePtr c.dataPtr c.dq $curVal c.bs cur1 paCur saCur)
    stack (dsimp only [uSubInt32MergeSpec]; exact c.stk_int32)
  dsimp only [uSubInt32MergeSpec, ptsToU32]
  iSplitL [$hidx hcur hdata hheap]
  · iSplit; · exact ⟨$hwt_tr, rfl, rfl, $hbd4, hcur1_le, hcur1_drop, c.hbs_cap, c.hbnd, hpa_i, hsa_i⟩
    iFrame
  iIntros %r0 hmiPost
  cases hmi : mergeInt32 wt cur1 with
  | some p =>
    rcases p with ⟨val, cur2⟩; dsimp only
    iDestruct hmiPost as [%hmiP [hidx' [hcur2 [hdata hheap]]]]
    obtain ⟨hr0, hcur2_le, hcur2_drop⟩ := hmiP; subst hr0
    have ⟨_, _, hdrop2⟩ := mergeInt32_some_drop hmi
    $ok_tac
  | none =>
    dsimp only
    iDestruct hmiPost as [hidx' [hbp [hsl [hdata [herr hheap]]]]]
    $err_tac))

set_option hygiene false in
local macro "cm_skip_call" subD:term:max hwt_tr:ident hd_tr:term:max
    ok_tac:tactic err_tac:tactic : tactic => `(tactic| (
  wp_steps
  v2_call_c c.mcs 5 g4 g1
    (uSubSkipFieldSpec E.Heap E.Block E.ErrHeap E.mallocStackNeed E.errP E.errS E.err72P E.err72S
      wt tag $subD c.bufPtrPtr c.slicePtr c.dataPtr c.dq c.bs cur1 paCur saCur)
    (E.sub_skip_field_ok wt tag $subD c.bufPtrPtr c.slicePtr c.dataPtr c.dq c.bs cur1 paCur saCur)
    stack (dsimp only [uSubSkipFieldSpec]; exact c.stk_skip (by omega))
  dsimp only [uSubSkipFieldSpec]
  iSplitL [hcur hdata hheap]
  · iSplit; · exact ⟨$hwt_tr, htag_tr32, rfl, $hd_tr, htag29, by have := c.hd32; omega,
      hcur1_le, hcur1_drop, c.hbs_cap, c.hbnd, by omega, by omega⟩
    iFrame
  iIntros %r0 hskPost
  cases hsk : skipUnknownAt $subD tag wt cur1 with
  | some cur2 =>
    dsimp only
    iDestruct hskPost as [%hskP [hcur2 [hdata hheap]]]
    obtain ⟨hr0, hcur2_le, hcur2_drop⟩ := hskP; subst hr0
    have ⟨_, _, hdrop2⟩ := skipField_some_drop (2 * cur1.length + 2) $subD tag wt cur1 cur2 hsk
    $ok_tac
  | none =>
    dsimp only
    iDestruct hskPost as [%hr0_nz [hbp [hsl [hdata [herr hheap]]]]]
    $err_tac))

set_option hygiene false in
local macro "cm_loop_step_body" rem:ident step:term:max fP:term:max fS:term:max
    introExtra:tactic slotPat:tactic err8_tac:tactic done_tac:tactic
    err_dv_def:tactic after_key_def:tactic slice_sub_def:tactic slow_err_tac:tactic : tactic => `(tactic| (
  have hbs_lt64 := c.hbs_lt64; have hsum := E.err_sum_eq; have hrem_lt64 : $rem < 2 ^ 64 := by omega
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ hfuel; omega
  | succ f ih =>
    intro st cur paCur saCur hfuel hcur_le hdrop
    $introExtra
    have hcur_lt64 : cur.length < 2 ^ 64 := by omega
    cm_unfold; $slotPat
    dsimp only [CMCtx.cur, ProstBufCursorOwn, ptsToU64]
    iDestruct hcur as [%hcurP [hbp [hs0 hs1]]]; obtain ⟨hbp8, hsl16, hcur_bnd⟩ := hcurP
    wp_steps
    wp_branch hls
    · have hle := bv64_le_of_ls hcur_lt64 hrem_lt64 hls
      try wp_steps
      wp_branch hne
      · have hneq : cur.length ≠ $rem := fun heq => by subst heq; simp at hne
        $err8_tac
      · have heq := bv64_eq_of_not_ne hcur_lt64 hrem_lt64 hne
        $done_tac
    · have hnle := bv64_gt_of_not_ls hcur_lt64 hrem_lt64 hls
      rcases cur with _ | ⟨b0, rest⟩; · simp at hnle
      have hne : b0 :: rest ≠ [] := List.cons_ne_nil _ _
      have hpa_ve : E.errP ≤ paCur := (by
        have := genLoopCost_err_le $step $fP E.errP $rem f st (b0 :: rest) hnle
        dsimp only [CMCtx.mkCostP, CMCtx.ckCostP, CMCtx.chCostP] at hpa_in; omega)
      have hsa_ve : E.errS ≤ saCur := (by
        have := genLoopCost_err_le $step $fS E.errS $rem f st (b0 :: rest) hnle
        dsimp only [CMCtx.mkCostS, CMCtx.ckCostS, CMCtx.chCostS] at hsa_in; omega)
      $err_dv_def
      $after_key_def
      simp only [List.length_cons] at hcur_lt64 hcur_bnd ⊢
      $slice_sub_def
      cm_varint_3path hafter_key hafter_key $slow_err_tac))

set_option hygiene false in
local macro "cm_sublen_cc" ok_tac:tactic err_tac:tactic : tactic => `(tactic| (
  cm_unfold; iStart as [#hctx [hslot [hch [hcur [hdata hheap]]]]]
  dsimp only [CMCtx.cur, ProstBufCursorOwn, ptsToU64]
  iDestruct hcur as [%hcurP' [hbp [hs0 hs1]]]; obtain ⟨hbp8', hsl16', hcur1_bnd⟩ := hcurP'
  wp_steps
  wp_branch hcc
  · have hlt := bv64_lt_of_cc hcur1_lt64 hcc; $err_tac
  · have hge := bv64_ge_of_not_cc hcur1_lt64 hcc; $ok_tac))

set_option hygiene false in
local macro "cm_sublen_cs" ok_tac:tactic err_tac:tactic : tactic => `(tactic| (
  cm_unfold; iStart as [#hctx [hslot [hch [hcur [hdata hheap]]]]]
  dsimp only [CMCtx.cur, ProstBufCursorOwn, ptsToU64]
  iDestruct hcur as [%hcurP' [hbp [hs0 hs1]]]; obtain ⟨hbp8', hsl16', hcur1_bnd⟩ := hcurP'
  wp_steps
  wp_branch hcs
  · have hge := bv64_ge_of_cs hcur1_lt64 hcs; $ok_tac
  · have hlt := bv64_lt_of_not_cs hcur1_lt64 hcs; $err_tac))

set_option hygiene false in
local macro "cm_loop_dv_err_prep" rem:ident : tactic => `(tactic| (
  have hdk := decodeKey_none_of_varint_none hdv
  dsimp only [CMCtx.mkCostP, CMCtx.mkCostS, CMCtx.ckCostP, CMCtx.ckCostS, CMCtx.chCostP, CMCtx.chCostS] at hpa_in hsa_in
  rw [genLoopCost_none_of_dk _ _ _ $rem f hnle hdk] at hpa_in
  rw [genLoopCost_none_of_dk _ _ _ $rem f hnle hdk] at hsa_in))

set_option hygiene false in
local macro "cm_loop_ih_eqs" step:term:max fP:term:max fS:term:max rem:ident hm:term:max : tactic => `(tactic| (
  have hcp := genLoopCost_step_eq $step $fP E.errP $rem f (s := st) hnle hdk
  have hcs := genLoopCost_step_eq $step $fS E.errS $rem f (s := st) hnle hdk
  have hlp := decodeSubmessageLoop_step_eq $step $rem f (s := st) hnle hdk
  rw [$hm:term] at hcp hcs hlp; dsimp only at hcp hcs hlp))

set_option hygiene false in
local macro "cm_mk_err180_tail" hres:ident errP:term:max errS:term:max : tactic => `(tactic| (
  cm_nz_err_branch
  iDestruct (Entails.of_eq (by symm; close_uninit_split :
    ptsToUninit (c.ab 0 + 104#64) 48 = (ptsToUninit (c.ab 0 + 104#64) 8 ∗ ptsToUninit (c.ab 0 + 112#64) 40)))
    with [ha104] as [u104 u112]
  wp_steps_off; wp_jump; dsimp only [ptsToU64]
  cm_apply (cm_err_180 c r0 _ _ _ _ ch mk ($errP) ($errS) $hres (by omega) (by omega))))

set_option hygiene false in
local macro "cm_ck_err166_tail" hres:ident errP:term:max errS:term:max : tactic => `(tactic| (
  cm_nz_err_branch; wp_jump
  iDestruct (u_split (c.ab 0) 8 144) with [hab0] as [u0 ha8]
  wp_steps; wp_jump; rw [hch_same]; dsimp only [ptsToU64]
  cm_apply (cm_err_166 c r0 _ _ _ _ ch ($errP) ($errS) $hres (by omega) (by omega))))

/-! ## 5. `MessageKey` Push (`b125..b127`), Field Dispatch (`b69`), Loop (`b60`), & Tag 4 (`b38`) -/

private theorem cm_copy_mk_126 (cap' targetRem : Nat) (bufPtr' d1 d2 : BitVec 64)
    (mk : ProtoMessageKeyData) (ch : ProtoChainData) (pa' sa' : Nat) (Frame : SepProp)
    (hch104 : c.chainPtr.toNat + 104 ≤ 2 ^ 64) (hlt_cap : ch.messageKeys.length < cap')
    (hc63 : cap' < 2 ^ 63) (h104c63 : 104 * cap' < 2 ^ 63)
    (hbp_ne : bufPtr' ≠ 0#64) (hbp_al : bufPtr'.toNat % 8 = 0)
    (hbp_bd : bufPtr'.toNat + 104 * cap' ≤ 2 ^ 64)
    (hcap_after : c.mode = .fresh → cap' = exactVecCap (ch.messageKeys.length + 1))
    (hk : (□ ctx ∗ (c.ab0 ∗ c.chain { ch with messageKeys := ch.messageKeys ++ [mk] } ∗
        E.Heap pa' sa' ∗ Frame)) ⊢ c.wp45 targetRem d1 d2) :
    (□ ctx ∗ (c.mkSlot mk ∗
      RustVecU8Own E.Block c.chainPtr .full ch.senderRatchetKey ∗
      RustVecU8Own E.Block (c.chainPtr + 24#64) .full ch.senderRatchetKeyPrivate ∗
      ptsTo (c.chainPtr + 48#64) .full (leBytes64 (BitVec.ofNat 64 cap')) ∗
      ptsTo (c.chainPtr + 56#64) .full (leBytes64 bufPtr') ∗
      ptsTo (c.chainPtr + 64#64) .full (leBytes64 (BitVec.ofNat 64 ch.messageKeys.length)) ∗
      ProtoMessageKeySliceOwn E.Block bufPtr' .full ch.messageKeys ∗
      ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * ch.messageKeys.length))
        (104 * (cap' - ch.messageKeys.length)) ∗
      E.Block bufPtr' (104 * cap') ∗
      OptProtoChainKeyOwn E.Block (c.chainPtr + 72#64) .full ch.chainKey ∗
      E.Heap pa' sa' ∗ Frame)) ⊢
    c.wp 126 [.i64 c.chainPtr, .i64 (BitVec.ofNat 64 ch.messageKeys.length), .i64 c.bufPtrPtr,
      .i64 (BitVec.ofNat 64 targetRem), .i64 1#64, .i64 d1, .i64 d2] := by
  let len := ch.messageKeys.length
  let dst := bufPtr' + BitVec.ofNat 64 (104 * len)
  have h64 : (2 : Nat) ^ 63 < 2 ^ 64 := by decide
  have h104_lt64 : 104 * len < 2 ^ 64 := by dsimp only [len]; omega
  have hdst104 : dst.toNat + 104 ≤ 2 ^ 64 := by dsimp only [dst, len]; bv_omega
  have hu_tail : ptsToUninit dst (104 * (cap' - len)) =
      (ptsToUninit dst 104 ∗ ptsToUninit (bufPtr' + BitVec.ofNat 64 (104 * (len + 1)))
        (104 * (cap' - (len + 1)))) := by
    rw [show 104 * (cap' - len) = 104 + 104 * (cap' - (len + 1)) by dsimp only [len]; omega,
      ptsToUninit_add (by dsimp only [len]; omega),
      show dst + 104#64 = bufPtr' + BitVec.ofNat 64 (104 * (len + 1)) by dsimp only [dst, len]; bv_omega]
  cm_unfold
  iStart as [#hctx [[hmk ha104] [hsrk [hsrkp [hcap [hptr [hlen [hslice [huTail [hblk [hck [hheap hfr]]]]]]]]]]]]
  iDestruct (reloc_protoMessageKey E.Block .full mk (c.ab 0) dst hdst104) with [hmk] as
    ⟨%mkRaw, %hraw104, hsrcRaw, hwand⟩
  obtain ⟨c0, c1, c2, c3, c4, c5, c6, hc0, hc1, hc2, hc3, hc4, hc5, hc6, hcat⟩ := split_bytes_104 hraw104
  have hsrc_sp := hcat ▸ ptsTo_chunks_104 (c.ab 0) .full c0 c1 c2 c3 c4 c5 c6 hc0 hc1 hc2 hc3 hc4 hc5 hc6
  have hdst_comb := (hcat ▸ ptsTo_chunks_104 dst .full c0 c1 c2 c3 c4 c5 c6 hc0 hc1 hc2 hc3 hc4 hc5 hc6).symm
  rw [← leBytes128_of_len16 hc0, ← leBytes128_of_len16 hc1, ← leBytes128_of_len16 hc2,
    ← leBytes128_of_len16 hc3, ← leBytes128_of_len16 hc4, ← leBytes128_of_len16 hc5, ← leBytes64_of_len8 hc6] at hdst_comb
  iDestruct (Entails.of_eq hsrc_sp) with [hsrcRaw] as [s0 [s1 [s2 [s3 [s4 [s5 s6]]]]]]
  iDestruct (Entails.of_eq hu_tail) with [huTail] as [hdstU huRest]
  iDestruct (Entails.of_eq (uninit_chunks_104 dst hdst104)) with [hdstU] as [d0 [d1u [d2u [d3u [d4u [d5u d6u]]]]]]
  iDestruct (Entails.rfl) with [ha104 hsrk hsrkp hcap hslice huRest hblk hck hheap hfr hwand] as hkeep
  have hmadd : bufPtr' + BitVec.ofNat 64 ch.messageKeys.length * BitVec.zeroExtend 64 (104#32) = dst :=
    madd_104_eq bufPtr' len h104_lt64
  wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
  rw [hmadd]; wp_steps; wp_jump; rw [ofNat64_add_one (by omega : len + 1 < 2 ^ 64)]
  iDestruct hkeep as [ha104 [hsrk [hsrkp [hcap [hslice [huRest [hblk [hck [hheap [hfr hwand]]]]]]]]]]
  iDestruct (Entails.of_eq hdst_comb) with [d0 d1u d2u d3u d4u d5u d6u] as hdstRaw
  iDestruct (Entails.of_eq hsrc_sp.symm) with [s0 s1 s2 s3 s4 s5 s6] as hsrcRaw
  iDestruct (ipm_grab (P := ptsTo dst .full mkRaw)) with [hdstRaw hwand] as hdstMk
  iDestruct (Entails.of_eq (protoMessageKeySliceOwn_append E.Block .full ch.messageKeys mk bufPtr' h104_lt64).symm)
    with [hslice hdstMk] as hslice'
  iMod (forget_ptsTo hraw104) with [hsrcRaw] as ha0_104
  iDestruct (u_join (c.ab 0) 104 48) with [ha0_104 ha104] as hab0
  have hc_ne0 : cap' ≠ 0 := by omega
  iApply (ipm_grab (P := VecProtoMessageKeyExactCapOwn E.Block (c.chainPtr + 48#64) .full cap' (ch.messageKeys ++ [mk])))
  iSplitR [hab0 hsrk hsrkp hck hheap hfr]
  · unfold VecProtoMessageKeyExactCapOwn ptsToU64; iExists bufPtr'
    simp only [hc_ne0, ↓reduceIte, List.length_append, List.length_singleton]
    iSplit; · exact ⟨by have := hch104; bv_omega, by omega, hc63, h104c63, hbp_ne, hbp_al, hbp_bd⟩
    rw [show (c.chainPtr + 48#64) + 8#64 = c.chainPtr + 56#64 by bv_omega,
      show (c.chainPtr + 48#64) + 16#64 = c.chainPtr + 64#64 by bv_omega]; iFrame
  iIntros hvec
  iDestruct (pack_chain_mode_after_push c.mode E.Block c.chainPtr ch mk cap' hch104 hcap_after)
    with [hsrk hsrkp hvec hck] as hch'
  cm_apply (hk)

private theorem cm_mk_push_125 (targetRem : Nat) (d1 d2 : BitVec 64) (mk : ProtoMessageKeyData)
    (ch : ProtoChainData) (paCur saCur : Nat) (Frame : SepProp)
    (hlen_cap : ch.messageKeys.length < E.lenCap)
    (hpa_in : E.grow104P c.mode ch.messageKeys.length ≤ paCur)
    (hsa_in : E.grow104S c.mode ch.messageKeys.length ≤ saCur)
    (hk : ∀ paNext saNext : Nat,
      paCur - E.grow104P c.mode ch.messageKeys.length ≤ paNext →
      saCur - E.grow104S c.mode ch.messageKeys.length ≤ saNext →
      (□ ctx ∗ (c.ab0 ∗ c.chain { ch with messageKeys := ch.messageKeys ++ [mk] } ∗ E.Heap paNext saNext ∗ Frame)) ⊢
      c.wp45 targetRem d1 d2) :
    (□ ctx ∗ (c.mkSlot mk ∗ c.chain ch ∗ E.Heap paCur saCur ∗ Frame)) ⊢
    c.wp 125 [.i64 c.chainPtr, .i64 c.bufPtrPtr, .i64 (BitVec.ofNat 64 targetRem), .i64 1#64, .i64 d1, .i64 d2] := by
  have h64 : (2 : Nat) ^ 63 < 2 ^ 64 := by decide
  iStart as [#hctx [hmk [hch [hheap hfr]]]]
  iDestruct (unpack_chain_mode_for_push c.mode E.Block c.chainPtr ch) with [hch] as
    ⟨%cap, %hchP, hsrk, hsrkp, hvec, hck⟩
  obtain ⟨hch104, hcap_mode⟩ := hchP
  dsimp only [VecProtoMessageKeyExactCapOwn, ptsToU64]
  iDestruct hvec as ⟨%bufPtr, %hvecP, hcap, hptr, hlen, hvecRest⟩
  obtain ⟨hhdr24, hle_cap, hc63, h104c63, hbp_ne, hbp_al, hbp_bd⟩ := hvecP
  rw [show (c.chainPtr + 48#64) + 8#64 = c.chainPtr + 56#64 by bv_omega,
    show (c.chainPtr + 48#64) + 16#64 = c.chainPtr + 64#64 by bv_omega]
  wp_steps
  wp_branch heq
  · have hcap_eq : ch.messageKeys.length = cap := by
      have ht := congrArg BitVec.toNat (by simpa [AtomSep.conditionHolds_EQ_subPState] using heq)
      rwa [ofNat64_toNat (by omega), ofNat64_toNat (by omega)] at ht
    by_cases hc0 : cap = 0
    · have hnil : ch.messageKeys = [] := List.eq_nil_of_length_eq_zero (hcap_eq.trans hc0)
      subst hc0
      rcases ch with ⟨srk, srkp, mks, ck⟩; dsimp only at hnil; subst hnil
      simp only [↓reduceIte, List.length_nil]; iClear hvecRest
      wp_steps
      v2_call_c c.mcs 3 g1 g0
        (uGrow104FreshSpec E.Heap E.Block E.mallocStackNeed (E.grow104P c.mode 0) (E.grow104S c.mode 0)
          (c.chainPtr + 48#64) bufPtr paCur saCur)
        (E.grow_104_fresh_ok c.mode (c.chainPtr + 48#64) bufPtr paCur saCur)
        stack (dsimp only [uGrow104FreshSpec]; exact c.stk_growF)
      dsimp only [uGrow104FreshSpec, ptsToU64]
      rw [show (c.chainPtr + 48#64) + 8#64 = c.chainPtr + 56#64 by bv_omega]
      iSplitL [hcap hptr hheap]
      · iSplit; · exact ⟨rfl, by omega, hpa_in, hsa_in⟩
        iFrame
      iIntros ⟨%newPtr, %hnpP, hcap, hptr, huNew, hblkNew, hheap⟩
      obtain ⟨hnp_ne, hnp_al16, _, hnp_bd⟩ := hnpP; wp_jump
      iApply (cm_copy_mk_126 c 4 targetRem newPtr d1 d2 mk ⟨srk, srkp, [], ck⟩
        (paCur - E.grow104P c.mode 0) (saCur - E.grow104S c.mode 0) Frame
        hch104 (by simp) (by decide) (by decide) hnp_ne (by omega) hnp_bd (fun _ => rfl)
        (hk _ _ (Nat.le_refl _) (Nat.le_refl _)))
      dsimp only [ProtoMessageKeySliceOwn]
      simp only [List.length_nil, Nat.mul_zero, Nat.sub_zero, BitVec.add_zero]; iFrame
    · have h1 : 1 ≤ ch.messageKeys.length := by omega
      obtain ⟨hnc_gt, hnc63, h104nc63⟩ := grow_mk_cap_bounds hlen_cap E.lenCap_le h1
      simp only [hc0, ↓reduceIte]; iDestruct hvecRest as [hslice [huTail hblk]]
      iDestruct (relocAny_mkSlice E.Block .full ch.messageKeys (by omega) bufPtr) with [hslice] as
        ⟨%sliceRaw, %Hslice, %hslP, hrawMem, hHslice⟩
      obtain ⟨hsl_len, hsl_restore⟩ := hslP; subst hcap_eq
      let newCap := rawVecGrowOneCap ch.messageKeys.length
      rw [show ptsToUninit (bufPtr + BitVec.ofNat 64 (104 * ch.messageKeys.length))
          (104 * (ch.messageKeys.length - ch.messageKeys.length)) =
          ptsToUninit (bufPtr + BitVec.ofNat 64 sliceRaw.length)
            (104 * ch.messageKeys.length - sliceRaw.length) by
        rw [hsl_len, Nat.sub_self, Nat.sub_self]]
      wp_steps
      v2_call_c c.mcs 3 g1 g0
        (uGrow104GrowSpec E.Heap E.Block E.reallocStackNeed E.lenCap c.mode
          (E.grow104P c.mode ch.messageKeys.length) (E.grow104S c.mode ch.messageKeys.length)
          (c.chainPtr + 48#64) bufPtr sliceRaw ch.messageKeys.length paCur saCur)
        (E.grow_104_grow_ok c.mode (c.chainPtr + 48#64) bufPtr sliceRaw ch.messageKeys.length paCur saCur)
        stack (dsimp only [uGrow104GrowSpec]; exact c.stk_growG)
      dsimp only [uGrow104GrowSpec, ptsToU64]
      rw [show (c.chainPtr + 48#64) + 8#64 = c.chainPtr + 56#64 by bv_omega]
      iSplitL [hcap hptr hrawMem huTail hblk hheap]
      · iSplit; · exact ⟨rfl, by omega, h1, hlen_cap, hcap_mode, hbp_ne, by omega, hpa_in, hsa_in⟩
        iFrame
      iIntros ⟨%newPtr, %hnpP, hcap, hptr, hrawNew, huNew, hblkNew, hheap⟩
      obtain ⟨hnp_ne, hnp_al16, _, hnp_bd⟩ := hnpP; wp_jump
      rw [hsl_len, show 104 * newCap - 104 * ch.messageKeys.length =
          104 * (newCap - ch.messageKeys.length) by dsimp [newCap]; omega]
      iDestruct (hsl_restore newPtr (by dsimp [newCap] at *; omega)) with [hrawNew hHslice] as hsliceNew
      iApply (cm_copy_mk_126 c newCap targetRem newPtr d1 d2 mk ch
        (paCur - E.grow104P c.mode ch.messageKeys.length) (saCur - E.grow104S c.mode ch.messageKeys.length) Frame
        hch104 hnc_gt hnc63 h104nc63 hnp_ne (by omega) (by dsimp [newCap] at *; omega)
        (fun hm_f => by
          have hf := hcap_mode hm_f
          have h4 : 4 ≤ exactVecCap ch.messageKeys.length := exactVecCap_ge_four_of_pos h1
          rw [exactVecCap]; simp only [← hf, ↓reduceIte, hc0]
          dsimp only [newCap, rawVecGrowOneCap]; rw [Nat.max_eq_max, Nat.max_eq_left (by omega)])
        (hk _ _ (Nat.le_refl _) (Nat.le_refl _))); iFrame
  · have hlt_cap : ch.messageKeys.length < cap := by
      have hne : ch.messageKeys.length ≠ cap := fun h => by subst h; simp at heq
      omega
    have hc_ne0 : cap ≠ 0 := by omega
    simp only [hc_ne0, ↓reduceIte]; iDestruct hvecRest as [hslice [huTail hblk]]
    iApply (cm_copy_mk_126 c cap targetRem bufPtr d1 d2 mk ch paCur saCur Frame
      hch104 hlt_cap hc63 h104c63 hbp_ne hbp_al hbp_bd
      (fun hm_f => by
        have hf := hcap_mode hm_f
        rw [exactVecCap]; simp only [← hf, show ¬(ch.messageKeys.length = cap) by omega, ↓reduceIte])
      (hk paCur saCur (Nat.sub_le _ _) (Nat.sub_le _ _))); iFrame

set_option hygiene false in
local macro "cm_mk_bytes_arm" tagN:num addr:term:max hvec:ident curBs:term:max upd:term:max : tactic => `(tactic| (
  have hpa_b : E.bytesP wt cur1 ≤ paCur := by
    rw [show E.mkFieldP mk $tagN wt cur1 = E.bytesP wt cur1 from rfl] at hpa_f; omega
  have hsa_b : E.bytesS wt cur1 ≤ saCur := by
    rw [show E.mkFieldS mk $tagN wt cur1 = E.bytesS wt cur1 from rfl] at hsa_f; omega
  dsimp only [ProtoMessageKeyOwn, ptsToU32]
  iDestruct hmk as ⟨%pad4, %hmkP, hv0, hv1, hv2, hv3, hidx, hpad⟩
  obtain ⟨hmk104, hpad4⟩ := hmkP
  cm_bytes_call $addr $hvec $curBs hwt_tr8
    (cm_z_branch; wp_steps; wp_jump
     iApply (ipm_grab (P := ProtoMessageKeyOwn E.Block (c.ab 0) .full ($upd val)))
     iSplitR [ha104 hch hcur2 hdata hheap]
     · iApply (pack_mk_own E.Block (c.ab 0) ($upd val) pad4 hmk104 hpad4); iFrame
     iIntros hmk'
     cm_apply (hrec ($upd val) cur2 (paCur - E.bytesP wt cur1) (saCur - E.bytesS wt cur1)
       (E.bytesP wt cur1) (E.bytesS wt cur1) (by simp only [mergeMessageKeyField, hmb, Option.map_some]) rfl rfl
       (by rw [hdrop2, List.length_drop]; omega) hcur2_le hcur2_drop (Nat.le_refl _) (Nat.le_refl _)))
    (obtain ⟨hres, hpo, hso⟩ := hmk_none_cost (E.bytesP wt cur1) (E.bytesS wt cur1)
       (by simp only [mergeMessageKeyField, hmb, Option.map_none]) rfl rfl
     iApply (ipm_grab (P := ProtoMessageKeyOwn E.Block (c.ab 0) .full mk))
     iSplitR [ha104 hch hbp hsl hdata herr hheap]
     · iApply (pack_mk_own E.Block (c.ab 0) mk pad4 hmk104 hpad4); iFrame
     iIntros hmk'
     cm_mk_err180_tail hres (paCur - E.bytesP wt cur1 + E.errPushP) (saCur - E.bytesS wt cur1 + E.errPushS))))

private theorem cm_mk_field_73 (targetRem mkRem : Nat) (d1 d2 key : BitVec 64)
    (tag : Nat) (wt : WireType) (ch : ProtoChainData) (mk : ProtoMessageKeyData)
    (cur1 : List (BitVec 8)) (paCur saCur : Nat)
    (hd2_eq : d2.truncate 32 = BitVec.ofNat 32 (c.depth - 2))
    (hcur1_le : cur1.length ≤ c.bs.length) (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length))
    (htag_gt2 : 2 < tag) (htag29 : tag < 2 ^ 29)
    (hwt_tr8 : (key &&& 7#64).truncate 8 = BitVec.ofNat 8 wt.toNat)
    (htag_tr32 : BitVec.truncate 32 (BitVec.zeroExtend 64 ((key.truncate 32) >>> 3)) = BitVec.ofNat 32 tag)
    (hpa_f : E.errP + E.mkFieldP mk tag wt cur1 ≤ paCur)
    (hsa_f : E.errS + E.mkFieldS mk tag wt cur1 ≤ saCur)
    (hrec : ∀ (mk2 : ProtoMessageKeyData) (cur2 : List (BitVec 8)) (pa2 sa2 fp fs : Nat),
      mergeMessageKeyField (c.depth - 2) mk tag wt cur1 = some (mk2, cur2) →
      E.mkFieldP mk tag wt cur1 = fp → E.mkFieldS mk tag wt cur1 = fs →
      cur2.length ≤ cur1.length → cur2.length ≤ c.bs.length → cur2 = c.bs.drop (c.bs.length - cur2.length) →
      paCur - fp ≤ pa2 → saCur - fs ≤ sa2 →
      c.state (c.mkSlot mk2) ch cur2 pa2 sa2 ⊢ c.wp60 targetRem mkRem d1 d2)
    (hmk_none_cost : ∀ (fp fs : Nat), mergeMessageKeyField (c.depth - 2) mk tag wt cur1 = none →
      E.mkFieldP mk tag wt cur1 = fp → E.mkFieldS mk tag wt cur1 = fs →
      c.errBud paCur saCur (E.errP + fp + c.growP ch) (E.errS + fs + c.growS ch)) :
    c.state (c.mkSlot mk) ch cur1 paCur saCur ⊢
      c.wp 73 [.i64 (BitVec.zeroExtend 64 ((key.truncate 32) >>> 3)), .i64 c.bufPtrPtr, .i64 (key &&& 7#64),
        .i64 (BitVec.ofNat 64 mkRem), .i64 d2, .i64 c.chainPtr,
        .i64 (BitVec.ofNat 64 targetRem), .i64 1#64, .i64 d1] := by
  have hsum := E.err_sum_eq
  cm_unfold; iStart as [#hctx [[hmk ha104] [hch [hcur [hdata hheap]]]]]
  wp_steps; rw [htag_tr32]
  wp_branch heq3
  · have ht3 := tag_eq_of_eq32 htag29 (by decide) heq3; subst ht3
    cm_mk_bytes_arm 3 (c.ab 0 + 24#64) hv1 (mk.macKey) (fun v => { mk with macKey := v })
  · have hne3 : tag ≠ 3 := fun h => by subst h; simp at heq3
    wp_steps; rw [htag_tr32]
    wp_branch heq4
    · have ht4 := tag_eq_of_eq32 htag29 (by decide) heq4; subst ht4
      cm_mk_bytes_arm 4 (c.ab 0 + 48#64) hv2 (mk.iv) (fun v => { mk with iv := v })
    · have hne4 : tag ≠ 4 := fun h => by subst h; simp at heq4
      wp_steps; rw [htag_tr32]
      wp_branch hne5
      · have hne5' : tag ≠ 5 := fun h => by subst h; simp at hne5
        have ⟨hmf_eq, hfp, hfs⟩ :
            mergeMessageKeyField (c.depth - 2) mk tag wt cur1 =
              (skipUnknownAt (c.depth - 2) tag wt cur1).map (fun r => (mk, r)) ∧
            E.mkFieldP mk tag wt cur1 = E.errP ∧ E.mkFieldS mk tag wt cur1 = E.errS := by
          match tag, (by omega : tag ≠ 1), (by omega : tag ≠ 2), hne3, hne4, hne5' with
          | 0, _, _, _, _, _ | _ + 6, _, _, _, _, _ => exact ⟨rfl, rfl, rfl⟩
        have hpa_s : E.errP ≤ paCur := by rw [hfp] at hpa_f; omega
        have hsa_s : E.errS ≤ saCur := by rw [hfs] at hsa_f; omega
        cm_skip_call (c.depth - 2) hwt_tr8 (by rw [← hd2_eq]; clear *- ; bv_solve)
          (cm_z_branch
           cm_apply (hrec mk cur2 paCur saCur E.errP E.errS (by rw [hmf_eq, hsk]; rfl) hfp hfs
             (by rw [hdrop2, List.length_drop]; omega) hcur2_le hcur2_drop (by omega) (by omega)))
          (wp_steps; wp_branch hz <;> first | (exfalso; exact hr0_nz (by simpa using hz)) | skip
           wp_steps; wp_jump
           obtain ⟨hres, hpo, hso⟩ := hmk_none_cost E.errP E.errS (by rw [hmf_eq, hsk]; rfl) hfp hfs
           dsimp only [ptsToU64]
           cm_apply (cm_err_151_of_err0 c r0 ch mk (paCur - E.err72P) (saCur - E.err72S) hres (by omega) (by omega)))
      · have ht5 := tag_eq_of_not_ne32 htag29 (by decide) hne5; subst ht5
        cm_mk_bytes_arm 5 (c.ab 0 + 72#64) hv3 (mk.seed) (fun v => { mk with seed := v })

private theorem cm_mk_field_69 (targetRem mkRem fuel : Nat) (d1 d2 key : BitVec 64)
    (ch : ProtoChainData) (mk : ProtoMessageKeyData) (b0 : BitVec 8) (rest cur1 : List (BitVec 8))
    (paCur saCur : Nat) (hd2_eq : d2.truncate 32 = BitVec.ofNat 32 (c.depth - 2))
    (hnle : ¬((b0 :: rest).length ≤ mkRem)) (hdv : decodeVarint (b0 :: rest) = some (key, cur1))
    (hcur1_le : cur1.length ≤ c.bs.length) (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length))
    (hpa_in : c.mkCostP mkRem (fuel + 1) mk (b0 :: rest) + c.growP ch ≤ paCur)
    (hsa_in : c.mkCostS mkRem (fuel + 1) mk (b0 :: rest) + c.growS ch ≤ saCur)
    (herr_out : c.mkLoop mkRem (fuel + 1) mk (b0 :: rest) = none →
      c.errBud paCur saCur (c.mkCostP mkRem (fuel + 1) mk (b0 :: rest) + c.growP ch)
        (c.mkCostS mkRem (fuel + 1) mk (b0 :: rest) + c.growS ch))
    (hnext : ∀ (tag : Nat) (wt : WireType) (mk2 : ProtoMessageKeyData) (cur2 : List (BitVec 8)) (pa2 sa2 : Nat),
      decodeKey (b0 :: rest) = some ((tag, wt), cur1) →
      mergeMessageKeyField (c.depth - 2) mk tag wt cur1 = some (mk2, cur2) →
      cur2.length ≤ cur1.length → cur2.length ≤ c.bs.length → cur2 = c.bs.drop (c.bs.length - cur2.length) →
      paCur - E.mkFieldP mk tag wt cur1 ≤ pa2 → saCur - E.mkFieldS mk tag wt cur1 ≤ sa2 →
      c.state (c.mkSlot mk2) ch cur2 pa2 sa2 ⊢ c.wp60 targetRem mkRem d1 d2) :
    c.state (c.mkSlot mk) ch cur1 paCur saCur ⊢
      c.wp 69 [.i64 key, .i64 c.bufPtrPtr, .i64 d2, .i64 (BitVec.ofNat 64 mkRem), .i64 c.chainPtr,
        .i64 (BitVec.ofNat 64 targetRem), .i64 1#64, .i64 d1] := by
  have hsum := E.err_sum_eq
  cm_unfold; iStart as [#hctx [[hmk ha104] [hch [hcur [hdata hheap]]]]]
  wp_steps
  wp_branch hhi32
  · have hdk := decodeKey_none_of_hi32 hdv (by simpa using hhi32)
    cm_mk_key_err 4 key hdk
  · have hhi_f : (key >>> 32 != 0#64) = false := by simpa using hhi32
    wp_steps
    wp_branch hwt6
    · have hdk := decodeKey_none_of_wt_ge6 hdv hhi_f
        (by simpa [AtomSep.conditionHolds_CS_subPState, BitVec.le_def] using hwt6)
      cm_mk_key_err 3 (key &&& 7#64) hdk
    · have hlt6 : key &&& 7#64 < 6#64 := by simpa [AtomSep.conditionHolds_CS_subPState, BitVec.lt_def] using hwt6
      wp_steps
      wp_branch htag0
      · have hdk := decodeKey_none_of_tag0 hdv hhi_f hlt6 (by simpa [AtomSep.conditionHolds_EQ_subPState] using htag0)
        obtain ⟨hres, hpa_out, hsa_out⟩ := herr_out (decodeSubmessageLoop_none_of_dk _ mkRem fuel hnle hdk)
        dsimp only [CMCtx.mkCostP, CMCtx.mkCostS] at hpa_in hpa_out hsa_in hsa_out
        rw [genLoopCost_none_of_dk _ _ _ mkRem fuel hnle hdk] at hpa_in hpa_out
        rw [genLoopCost_none_of_dk _ _ _ mkRem fuel hnle hdk] at hsa_in hsa_out
        iMod (forget_cursor _ _ _ _) with [hcur] as [hbp hsl]
        wp_steps; wp_jump
        cm_apply (cm_err_150 c 5 _ ch mk paCur saCur hres (by decide)
          (by dsimp only [speTagBaseWord]; decide) (by omega) (by omega))
      · cm_valid_key; have hwt_tr8 := hwt_tr8_raw
        have hcostP_eq := genLoopCost_step_eq (mergeMessageKeyField (c.depth - 2)) E.mkFieldP E.errP mkRem fuel (s := mk) hnle hdk
        have hcostS_eq := genLoopCost_step_eq (mergeMessageKeyField (c.depth - 2)) E.mkFieldS E.errS mkRem fuel (s := mk) hnle hdk
        have hloop_eq := decodeSubmessageLoop_step_eq (mergeMessageKeyField (c.depth - 2)) mkRem fuel (s := mk) hnle hdk
        have hrec : ∀ (mk2 : ProtoMessageKeyData) (cur2 : List (BitVec 8)) (pa2 sa2 fp fs : Nat),
            mergeMessageKeyField (c.depth - 2) mk tag wt cur1 = some (mk2, cur2) →
            E.mkFieldP mk tag wt cur1 = fp → E.mkFieldS mk tag wt cur1 = fs →
            cur2.length ≤ cur1.length → cur2.length ≤ c.bs.length → cur2 = c.bs.drop (c.bs.length - cur2.length) →
            paCur - fp ≤ pa2 → saCur - fs ≤ sa2 →
            c.state (c.mkSlot mk2) ch cur2 pa2 sa2 ⊢ c.wp60 targetRem mkRem d1 d2 :=
          fun mk2 cur2 pa2 sa2 fp fs hm hfp hfs h1 h2 h3 h4 h5 =>
            hnext tag wt mk2 cur2 pa2 sa2 hdk hm h1 h2 h3 (by rw [hfp]; exact h4) (by rw [hfs]; exact h5)
        have hmk_none_cost : ∀ (fp fs : Nat), mergeMessageKeyField (c.depth - 2) mk tag wt cur1 = none →
            E.mkFieldP mk tag wt cur1 = fp → E.mkFieldS mk tag wt cur1 = fs →
            c.errBud paCur saCur (E.errP + fp + c.growP ch) (E.errS + fs + c.growS ch) := fun fp fs hm hfp hfs => by
          obtain ⟨hres, hpo, hso⟩ := herr_out (by rw [CMCtx.mkLoop, hloop_eq, hm])
          dsimp only [CMCtx.mkCostP, CMCtx.mkCostS] at hpo hso
          rw [hcostP_eq, hfp, hm] at hpo; rw [hcostS_eq, hfs, hm] at hso; exact ⟨hres, by omega, by omega⟩
        have hpa_f : E.errP + E.mkFieldP mk tag wt cur1 ≤ paCur := by dsimp only [CMCtx.mkCostP] at hpa_in; rw [hcostP_eq] at hpa_in; omega
        have hsa_f : E.errS + E.mkFieldS mk tag wt cur1 ≤ saCur := by dsimp only [CMCtx.mkCostS] at hsa_in; rw [hcostS_eq] at hsa_in; omega
        wp_steps; rw [htag_tr32]
        wp_branch hle2
        · have htag_le2 := tag_le2_of_sle htag29 hle2
          wp_steps; rw [htag_tr32]
          wp_branch heq1
          · have ht1 := tag_eq_of_eq32 htag29 (by decide) heq1; subst ht1
            have hpa_i : E.errP ≤ paCur := by omega
            have hsa_i : E.errS ≤ saCur := by omega
            dsimp only [ProtoMessageKeyOwn, ptsToU32]
            iDestruct hmk as ⟨%pad4, %hmkP, hv0, hv1, hv2, hv3, hidx, hpad⟩
            obtain ⟨hmk104, hpad4⟩ := hmkP
            cm_int32_call (c.ab 0 + 96#64) hidx (mk.index) hwt_tr8 (c.ab0_off (off := 96) (sz := 4) (by omega))
              (cm_z_branch; wp_steps; wp_jump
               iDestruct (pack_mk_own E.Block (c.ab 0) { mk with index := val } pad4 hmk104 hpad4)
                 with [hv0 hv1 hv2 hv3 hidx' hpad] as hmk'
               cm_apply (hrec { mk with index := val } cur2 paCur saCur E.errP E.errS
                 (by unfold mergeMessageKeyField; simp [hmi]) rfl rfl
                 (by rw [hdrop2, List.length_drop]; omega) hcur2_le hcur2_drop (by omega) (by omega)))
              (obtain ⟨hres, hpo, hso⟩ := hmk_none_cost E.errP E.errS (by unfold mergeMessageKeyField; simp [hmi]) rfl rfl
               iDestruct (pack_mk_own E.Block (c.ab 0) mk pad4 hmk104 hpad4) with [hv0 hv1 hv2 hv3 hidx' hpad] as hmk'
               cm_mk_err180_tail hres (paCur - E.err72P) (saCur - E.err72S))
          · have hne1 : tag ≠ 1 := fun h => by subst h; simp at heq1
            have ht2 : tag = 2 := by omega
            subst ht2; wp_steps; rw [htag_tr32]
            wp_branch hne2; · exfalso; simp at hne2
            cm_mk_bytes_arm 2 (c.ab 0) hv0 (mk.cipherKey) (fun v => { mk with cipherKey := v })
        · have htag_gt2 := tag_gt2_of_not_sle htag29 hle2
          cm_apply (cm_mk_field_73 c targetRem mkRem d1 d2 key tag wt ch mk cur1 paCur saCur
            hd2_eq hcur1_le hcur1_drop htag_gt2 htag29 hwt_tr8 htag_tr32 hpa_f hsa_f hrec hmk_none_cost)

private theorem cm_mk_loop_60 (targetRem mkRem : Nat) (d1 d2 : BitVec 64) (ch : ProtoChainData)
    (hd2_eq : d2.truncate 32 = BitVec.ofNat 32 (c.depth - 2))
    (hmkRem_le : mkRem ≤ c.bs.length) (hlen_cap : ch.messageKeys.length < E.lenCap) :
    ∀ (fuel : Nat) (mk : ProtoMessageKeyData) (cur : List (BitVec 8)) (paCur saCur : Nat),
      cur.length - mkRem < fuel → cur.length ≤ c.bs.length → cur = c.bs.drop (c.bs.length - cur.length) →
      c.mkCostP mkRem fuel mk cur + c.growP ch ≤ paCur →
      c.mkCostS mkRem fuel mk cur + c.growS ch ≤ saCur →
      (c.mkLoop mkRem fuel mk cur = none →
        c.errBud paCur saCur (c.mkCostP mkRem fuel mk cur + c.growP ch) (c.mkCostS mkRem fuel mk cur + c.growS ch)) →
      (∀ mk' cur', c.mkLoop mkRem fuel mk cur = some (mk', cur') →
        cur'.length = mkRem ∧
        ∀ pa' sa', paCur - (c.mkCostP mkRem fuel mk cur + c.growP ch) ≤ pa' →
          saCur - (c.mkCostS mkRem fuel mk cur + c.growS ch) ≤ sa' →
          c.state c.ab0 { ch with messageKeys := ch.messageKeys ++ [mk'] } cur' pa' sa' ⊢
            c.wp45 targetRem d1 d2) →
      c.state (c.mkSlot mk) ch cur paCur saCur ⊢ c.wp60 targetRem mkRem d1 d2 := by
  cm_loop_step_body mkRem (mergeMessageKeyField (c.depth - 2)) E.mkFieldP E.mkFieldS
    (intro hpa_in hsa_in herr_out hok_out)
    (iStart as [#hctx [[hmk ha104] [hch [hcur [hdata hheap]]]]])
    (obtain ⟨hres, hpa_out, hsa_out⟩ := herr_out (by simp [CMCtx.mkLoop, decodeSubmessageLoop, hle, hneq])
     simp only [CMCtx.mkCostP, CMCtx.mkCostS, genLoopCost, hle, hneq, ↓reduceIte] at hpa_in hpa_out hsa_in hsa_out
     wp_steps; wp_jump; iMod (forget_u64_pair c.slicePtr _ _) with [hs0 hs1] as hsl
     cm_apply (cm_err_150 c 8 _ ch st paCur saCur hres (by decide) (by dsimp only [speTagBaseWord]; decide) (by omega) (by omega)))
    (have ⟨_, hcont⟩ := hok_out st cur (by simp [CMCtx.mkLoop, decodeSubmessageLoop, heq])
     simp only [CMCtx.mkCostP, CMCtx.mkCostS, genLoopCost, heq, Nat.le_refl, ↓reduceIte, Nat.zero_add] at hpa_in hsa_in hcont
     iDestruct (pack_cursor_u64 hbp8 hsl16 hcur_bnd) with [hbp hs0 hs1] as hcur
     cm_apply (cm_mk_push_125 c targetRem d1 d2 st ch paCur saCur
       (c.cur cur ∗ ptsTo c.dataPtr c.dq c.bs) hlen_cap hpa_in hsa_in fun paNext saNext hpaN hsaN => by
         iStart as [#hctx [hab0 [hch' [hheap [hcur hdata]]]]]
         cm_apply (hcont paNext saNext hpaN hsaN)))
    (have herr_dv : ∀ errPtr, decodeVarint (b0 :: rest) = none →
         c.errState (c.mkSlot st) ch (ProstDecodeErr0Own E.Block errPtr ∗ E.ErrHeap 0 (paCur - E.err72P) (saCur - E.err72S)) ⊢
         c.wp 151 [.i64 errPtr] := fun errPtr hdv => by
       cm_loop_dv_err_prep mkRem
       obtain ⟨hres, hpo, hso⟩ := herr_out (decodeSubmessageLoop_none_of_dk _ mkRem f hnle hdk)
       dsimp only [CMCtx.mkCostP, CMCtx.mkCostS] at hpo hso
       rw [genLoopCost_none_of_dk _ _ _ mkRem f hnle hdk] at hpo; rw [genLoopCost_none_of_dk _ _ _ mkRem f hnle hdk] at hso
       exact cm_err_151_of_err0 c errPtr ch st (paCur - E.err72P) (saCur - E.err72S) hres (by omega) (by omega))
    (have hafter_key := fun key cur1 hdv hcur1_le hcur1_drop => by
       obtain ⟨_, hcur1_lt, _⟩ := decodeVarint_len_drop hdv
       exact cm_mk_field_69 c targetRem mkRem f d1 d2 key ch st b0 rest cur1 paCur saCur
         hd2_eq hnle hdv hcur1_le hcur1_drop hpa_in hsa_in herr_out
         fun tag wt mk2 cur2 pa2 sa2 hdk hm hlen2 hle2 hdrop2 hpa2 hsa2 => by
           cm_loop_ih_eqs (mergeMessageKeyField (c.depth - 2)) E.mkFieldP E.mkFieldS mkRem hm
           exact ih mk2 cur2 pa2 sa2 (by omega) hle2 hdrop2
             (by dsimp only [CMCtx.mkCostP] at hpa_in ⊢; rw [hcp] at hpa_in; omega)
             (by dsimp only [CMCtx.mkCostS] at hsa_in ⊢; rw [hcs] at hsa_in; omega)
             (fun hn => by
               obtain ⟨hres, hpo, hso⟩ := herr_out (by dsimp only [CMCtx.mkLoop] at hn ⊢; rw [hlp]; exact hn)
               dsimp only [CMCtx.mkCostP, CMCtx.mkCostS] at hpo hso ⊢; rw [hcp] at hpo; rw [hcs] at hso
               exact ⟨hres, by omega, by omega⟩)
             (fun mk' cur' hs => by
               obtain ⟨hl, hc⟩ := hok_out mk' cur' (by dsimp only [CMCtx.mkLoop] at hs ⊢; rw [hlp]; exact hs)
               dsimp only [CMCtx.mkCostP, CMCtx.mkCostS] at hc ⊢; rw [hcp, hcs] at hc
               exact ⟨hl, fun pa' sa' hp hs' => hc pa' sa' (by omega) (by omega)⟩))
    (have hslice_sub : (11 ≤ (b0 :: rest).length ∨ ((b0 :: rest).getLast hne).getLsbD 7 = false) →
         (□ ctx ∗ (c.mkSlot st ∗ c.chain ch ∗ c.sliceBuf (b0 :: rest) ∗ ptsTo c.dataPtr c.dq c.bs ∗ E.Heap paCur saCur)) ⊢
         c.wp 65 [.i64 (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1))),
           .i64 (BitVec.ofNat 64 (rest.length + 1)), .i64 c.slicePtr, .i64 c.bufPtrPtr,
           .i64 d2, .i64 (BitVec.ofNat 64 mkRem), .i64 c.chainPtr,
           .i64 (BitVec.ofNat 64 targetRem), .i64 1#64, .i64 d1] := fun hsafe => by
       cm_unfold; iStart as [#hctx [[hmk hSlotU] [hch [[hbp [hs0 hs1]] [hdata hheap]]]]]
       cm_varint_slice (c.ab 0 + 104#64) 104 24 hafter_key (cm_apply (herr_dv boxPtr hdv)))
    (wp_jump; iMod (forget_sliceRef _ _ _) with [hslRef] as hsl; dsimp only [ptsToU64]; cm_apply (herr_dv r1 hdv))

private abbrev CMCtx.tagOk (tag : Nat) (wt : WireType) (ch : ProtoChainData) (cur : List (BitVec 8))
    (paCur saCur : Nat) (doneWp : SepProp) : Prop :=
  ∀ ch' cur', mergeChainField c.depth ch tag wt cur = some (ch', cur') →
    cur'.length ≤ c.bs.length → cur' = c.bs.drop (c.bs.length - cur'.length) →
    ∀ pa' sa', paCur - c.cfP ch tag wt cur ≤ pa' → saCur - c.cfS ch tag wt cur ≤ sa' →
      c.state c.ab0 ch' cur' pa' sa' ⊢ doneWp

private theorem cm_tag4_after_59 (targetRem : Nat) (d1 d2 subLen : BitVec 64)
    (ch : ProtoChainData) (cur cur1 : List (BitVec 8)) (paCur saCur : Nat)
    (hd2_eq : d2.truncate 32 = BitVec.ofNat 32 (c.depth - 2))
    (hcur_le : cur.length ≤ c.bs.length) (hdrop : cur = c.bs.drop (c.bs.length - cur.length))
    (hlen_cap : ch.messageKeys.length < E.lenCap)
    (hdv : decodeVarint cur = some (subLen, cur1))
    (hcur1_le : cur1.length ≤ c.bs.length) (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length))
    (hpa_in : c.cfP ch 4 .lengthDelimited cur ≤ paCur) (hsa_in : c.cfS ch 4 .lengthDelimited cur ≤ saCur)
    (herr_out : mergeChainField c.depth ch 4 .lengthDelimited cur = none →
      c.errBud paCur saCur (c.cfP ch 4 .lengthDelimited cur) (c.cfS ch 4 .lengthDelimited cur))
    (hok_out : c.tagOk 4 .lengthDelimited ch cur paCur saCur (c.wp45 targetRem d1 d2)) :
    c.state (c.mkSlot emptyMessageKey) ch cur1 paCur saCur ⊢
      c.wp 59 [.i64 c.bufPtrPtr, .i64 subLen, .i64 c.chainPtr, .i64 (BitVec.ofNat 64 targetRem),
        .i64 d2, .i64 1#64, .i64 d1] := by
  have hbs_lt64 := c.hbs_lt64; have hsum := E.err_sum_eq; have hcur1_lt64 : cur1.length < 2 ^ 64 := by omega
  cm_sublen_cc (
    rw [bv64_sub_ofNat hcur1_lt64 hge]
    have hfp : c.cfP ch 4 .lengthDelimited cur =
        E.errP + c.mkCostP (cur1.length - subLen.toNat) (cur1.length + 1) emptyMessageKey cur1 + c.growP ch := by
      unfold CMCtx.cfP ProtoMergeEnv.chainFieldP genDelimitedCost; simp [hdv, Nat.not_lt.mpr hge]
    have hfs : c.cfS ch 4 .lengthDelimited cur =
        E.errS + c.mkCostS (cur1.length - subLen.toNat) (cur1.length + 1) emptyMessageKey cur1 + c.growS ch := by
      unfold CMCtx.cfS ProtoMergeEnv.chainFieldS genDelimitedCost; simp [hdv, Nat.not_lt.mpr hge]
    iDestruct (pack_cursor_u64 hbp8' hsl16' hcur1_bnd) with [hbp hs0 hs1] as hcur1
    cm_apply (cm_mk_loop_60 c targetRem (cur1.length - subLen.toNat) d1 d2 ch hd2_eq (by omega) hlen_cap
      (cur1.length + 1) emptyMessageKey cur1 paCur saCur (by omega) hcur1_le hcur1_drop
      (by rw [hfp] at hpa_in; omega) (by rw [hfs] at hsa_in; omega)
      (fun hn => by
        obtain ⟨hres, hpo, hso⟩ := herr_out (by unfold mergeChainField mergeLengthDelimited; simp [hdv, Nat.not_lt.mpr hge, hn])
        rw [hfp] at hpo; rw [hfs] at hso; exact ⟨hres, by omega, by omega⟩)
      (fun mk' cur' hs => by
        have hmf_s : mergeChainField c.depth ch 4 .lengthDelimited cur =
            some ({ ch with messageKeys := ch.messageKeys ++ [mk'] }, cur') := by
          unfold mergeChainField mergeLengthDelimited; simp [hdv, Nat.not_lt.mpr hge, hs]
        have hmd_s : mergeLengthDelimited (mergeMessageKeyField (c.depth - 2)) .lengthDelimited emptyMessageKey cur =
            some (mk', cur') := by unfold mergeLengthDelimited; simp [hdv, Nat.not_lt.mpr hge, hs]
        obtain ⟨hcur'_le, hcur'_drop⟩ := cm_delim_drop_chain (mergeMessageKeyField_some_drop (c.depth - 2)) hcur_le hdrop hmd_s
        refine ⟨decodeSubmessageLoop_len_eq _ _ _ _ _ _ _ hs, fun pa' sa' hpa' hsa' => ?_⟩
        dsimp only [CMCtx.tagOk] at hok_out; rw [hfp, hfs] at hok_out
        exact hok_out { ch with messageKeys := ch.messageKeys ++ [mk'] } cur' hmf_s hcur'_le hcur'_drop pa' sa' (by omega) (by omega)))
  ) (
    obtain ⟨hres, hpo, hso⟩ := herr_out (by unfold mergeChainField mergeLengthDelimited; simp [hdv, hlt])
    simp only [CMCtx.cfP, CMCtx.cfS, ProtoMergeEnv.chainFieldP, ProtoMergeEnv.chainFieldS, genDelimitedCost,
      beq_self_eq_true, ↓reduceIte, hdv, hlt] at hpa_in hpo hsa_in hso
    wp_steps; wp_jump; iMod (forget_u64_pair c.slicePtr _ _) with [hs0 hs1] as hsl
    cm_apply (cm_err_150 c 7 _ ch emptyMessageKey paCur saCur hres (by decide)
      (by dsimp only [speTagBaseWord]; decide) (by omega) (by omega)))

private theorem cm_tag4_slice_55 (targetRem : Nat) (d1 d2 : BitVec 64)
    (ch : ProtoChainData) (b0 : BitVec 8) (rest : List (BitVec 8)) (paCur saCur : Nat)
    (hd2_eq : d2.truncate 32 = BitVec.ofNat 32 (c.depth - 2))
    (hcur_le : (b0 :: rest).length ≤ c.bs.length)
    (hdrop : b0 :: rest = c.bs.drop (c.bs.length - (b0 :: rest).length))
    (hlen_cap : ch.messageKeys.length < E.lenCap)
    (hpa_in : c.cfP ch 4 .lengthDelimited (b0 :: rest) ≤ paCur)
    (hsa_in : c.cfS ch 4 .lengthDelimited (b0 :: rest) ≤ saCur)
    (herr_out : mergeChainField c.depth ch 4 .lengthDelimited (b0 :: rest) = none →
      c.errBud paCur saCur (c.cfP ch 4 .lengthDelimited (b0 :: rest)) (c.cfS ch 4 .lengthDelimited (b0 :: rest)))
    (hok_out : c.tagOk 4 .lengthDelimited ch (b0 :: rest) paCur saCur (c.wp45 targetRem d1 d2))
    (hbp8 : c.bufPtrPtr.toNat + 8 ≤ 2 ^ 64) (hsl16 : c.slicePtr.toNat + 16 ≤ 2 ^ 64)
    (hsafe : 11 ≤ (b0 :: rest).length ∨ ((b0 :: rest).getLast (List.cons_ne_nil _ _)).getLsbD 7 = false) :
    (□ ctx ∗ (c.mkSlot emptyMessageKey ∗ c.chain ch ∗ c.sliceBuf (b0 :: rest) ∗ ptsTo c.dataPtr c.dq c.bs ∗ E.Heap paCur saCur)) ⊢
    c.wp 55 [.i64 (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1))),
      .i64 (BitVec.ofNat 64 (rest.length + 1)), .i64 c.slicePtr, .i64 c.bufPtrPtr, .i64 c.chainPtr,
      .i64 (BitVec.ofNat 64 targetRem), .i64 d2, .i64 1#64, .i64 d1] := by
  have hsum := E.err_sum_eq
  have hpa_ve : E.errP ≤ paCur := by simp only [CMCtx.cfP, ProtoMergeEnv.chainFieldP, genDelimitedCost] at hpa_in; omega
  have hsa_ve : E.errS ≤ saCur := by simp only [CMCtx.cfS, ProtoMergeEnv.chainFieldS, genDelimitedCost] at hsa_in; omega
  have hafter_sublen := fun subLen cur1 hdv hcur1_le hcur1_drop =>
    cm_tag4_after_59 c targetRem d1 d2 subLen ch (b0 :: rest) cur1 paCur saCur
      hd2_eq hcur_le hdrop hlen_cap hdv hcur1_le hcur1_drop hpa_in hsa_in herr_out hok_out
  cm_unfold; iStart as [#hctx [[hmk hSlotU] [hch [[hbp [hs0 hs1]] [hdata hheap]]]]]
  cm_varint_slice (c.ab 0 + 104#64) 104 24 hafter_sublen (
    obtain ⟨hres, hpo, hso⟩ := herr_out (by unfold mergeChainField mergeLengthDelimited; simp [hdv])
    simp only [CMCtx.cfP, CMCtx.cfS, ProtoMergeEnv.chainFieldP, ProtoMergeEnv.chainFieldS, genDelimitedCost,
      beq_self_eq_true, ↓reduceIte, hdv, Nat.add_zero] at hpa_in hsa_in hpo hso
    cm_apply (cm_err_151_of_err0 c boxPtr ch emptyMessageKey (paCur - E.err72P) (saCur - E.err72S) hres (by omega) (by omega)))

private theorem cm_tag4_38 (targetRem : Nat) (wt : WireType) (d1 d2 : BitVec 64)
    (ch : ProtoChainData) (cur : List (BitVec 8)) (paCur saCur : Nat)
    (hd2_eq : d2.truncate 32 = BitVec.ofNat 32 (c.depth - 2))
    (hcur_le : cur.length ≤ c.bs.length) (hdrop : cur = c.bs.drop (c.bs.length - cur.length))
    (hlen_cap : ch.messageKeys.length < E.lenCap)
    (hpa_in : c.cfP ch 4 wt cur ≤ paCur) (hsa_in : c.cfS ch 4 wt cur ≤ saCur)
    (herr_out : mergeChainField c.depth ch 4 wt cur = none → c.errBud paCur saCur (c.cfP ch 4 wt cur) (c.cfS ch 4 wt cur))
    (hok_out : c.tagOk 4 wt ch cur paCur saCur (c.wp45 targetRem d1 d2)) :
    c.state c.ab0 ch cur paCur saCur ⊢
      c.wp 38 [.i64 (BitVec.ofNat 64 wt.toNat), .i64 c.bufPtrPtr, .i64 1#64, .i64 c.chainPtr,
        .i64 (BitVec.ofNat 64 targetRem), .i64 d2, .i64 d1] := by
  have hbs_lt64 := c.hbs_lt64; have hsum := E.err_sum_eq; have hcur_lt64 : cur.length < 2 ^ 64 := by omega
  have hpa_ve : E.errP ≤ paCur := by simp only [CMCtx.cfP, ProtoMergeEnv.chainFieldP, genDelimitedCost] at hpa_in; omega
  have hsa_ve : E.errS ≤ saCur := by simp only [CMCtx.cfS, ProtoMergeEnv.chainFieldS, genDelimitedCost] at hsa_in; omega
  cm_unfold; iStart as [#hctx [hab0 [hch [hcur [hdata hheap]]]]]
  wp_steps
  wp_branch hne2
  · have hwt_ne : wt ≠ .lengthDelimited := fun h => by
      subst h; simp [AtomSep.conditionHolds_NE_subPState, WireType.toNat] at hne2
    obtain ⟨hres, hpo, hso⟩ := herr_out (by unfold mergeChainField mergeLengthDelimited; cases wt <;> simp at hwt_ne ⊢)
    simp only [CMCtx.cfP, CMCtx.cfS, ProtoMergeEnv.chainFieldP, ProtoMergeEnv.chainFieldS, genDelimitedCost,
      beq_iff_eq, hwt_ne, ↓reduceIte, Nat.add_zero] at hpa_in hpo hsa_in hso
    iMod (forget_cursor _ _ _ _) with [hcur] as [hbp hsl]
    cm_apply (cm_err_170 c (BitVec.ofNat 64 wt.toNat) ch paCur saCur hres (by omega) (by omega))
  · have hwt : wt = .lengthDelimited := by
      cases wt <;> first | rfl | (exfalso; simp [AtomSep.conditionHolds_NE_subPState, WireType.toNat] at hne2)
    subst hwt
    iDestruct (Entails.of_eq (by symm; close_uninit_split :
      ptsToUninit (c.ab 0) 152 = (ptsToUninit (c.ab 0) 16 ∗ ptsToUninit (c.ab 0 + 16#64) 16 ∗
        ptsToUninit (c.ab 0 + 32#64) 8 ∗ ptsToUninit (c.ab 0 + 40#64) 16 ∗
        ptsToUninit (c.ab 0 + 56#64) 8 ∗ ptsToUninit (c.ab 0 + 64#64) 16 ∗
        ptsToUninit (c.ab 0 + 80#64) 16 ∗ ptsToUninit (c.ab 0 + 96#64) 4 ∗
        ptsToUninit (c.ab 0 + 100#64) 4 ∗ ptsToUninit (c.ab 0 + 104#64) 48))) with [hab0] as
      [u0 [u16 [u32 [u40 [u56 [u64 [u80 [u96 [u100 ha104]]]]]]]]]
    iMaterialize u100 as ⟨%pad4, %hpad4, hpad4Mem⟩
    dsimp only [CMCtx.cur, ProstBufCursorOwn, ptsToU64]
    iDestruct hcur as [%hcurP [hbp [hs0 hs1]]]; obtain ⟨hbp8, hsl16, hcur_bnd⟩ := hcurP
    iDestruct (Entails.rfl) with [hch hdata hheap ha104 hs0] as hfr0
    wp_steps; iDestruct hfr0 as [hch [hdata [hheap [ha104 hs0]]]]
    iApply (ipm_grab (P := ProtoMessageKeyOwn E.Block (c.ab 0) .full emptyMessageKey))
    iSplitR [hch hdata hheap ha104 hbp hs0 hs1]
    · iApply (pack_empty_mk E.Block c.hab pad4 hpad4); iFrame
    iIntros hmk0
    wp_branch hlen0
    · have hcur0 : cur = [] := List.eq_nil_of_length_eq_zero ((ofNat64_eq_zero_iff hcur_lt64).mp hlen0)
      subst hcur0; obtain ⟨hres, hpo, hso⟩ := herr_out rfl
      simp only [CMCtx.cfP, CMCtx.cfS, ProtoMergeEnv.chainFieldP, ProtoMergeEnv.chainFieldS, genDelimitedCost,
        beq_self_eq_true, ↓reduceIte, decodeVarint] at hpa_in hsa_in hpo hso
      wp_steps; wp_jump; iMod (forget_u64_pair c.slicePtr _ _) with [hs0 hs1] as hsl
      cm_apply (cm_err_150 c 1 _ ch emptyMessageKey paCur saCur hres (by decide)
        (by dsimp only [speTagBaseWord]; decide) (by omega) (by omega))
    · rcases cur with _ | ⟨b0, rest⟩; · simp at hlen0
      simp only [List.length_cons] at hcur_lt64 hcur_bnd ⊢
      have hne : b0 :: rest ≠ [] := List.cons_ne_nil _ _
      have herr_dv : ∀ errPtr, decodeVarint (b0 :: rest) = none →
          c.errState (c.mkSlot emptyMessageKey) ch
            (ProstDecodeErr0Own E.Block errPtr ∗ E.ErrHeap 0 (paCur - E.err72P) (saCur - E.err72S)) ⊢
          c.wp 151 [.i64 errPtr] := fun errPtr hdv => by
        obtain ⟨hres, hpo, hso⟩ := herr_out (by unfold mergeChainField mergeLengthDelimited; simp [hdv])
        simp only [CMCtx.cfP, CMCtx.cfS, ProtoMergeEnv.chainFieldP, ProtoMergeEnv.chainFieldS, genDelimitedCost,
          beq_self_eq_true, ↓reduceIte, hdv, Nat.add_zero] at hpa_in hsa_in hpo hso
        exact cm_err_151_of_err0 c errPtr ch emptyMessageKey (paCur - E.err72P) (saCur - E.err72S)
          hres (by omega) (by omega)
      have hafter_sublen := fun subLen cur1 hdv hcur1_le hcur1_drop =>
        cm_tag4_after_59 c targetRem d1 d2 subLen ch (b0 :: rest) cur1 paCur saCur
          hd2_eq hcur_le hdrop hlen_cap hdv hcur1_le hcur1_drop hpa_in hsa_in herr_out hok_out
      have hslice_sub := fun hsafe =>
        cm_tag4_slice_55 c targetRem d1 d2 ch b0 rest paCur saCur hd2_eq hcur_le hdrop hlen_cap
          hpa_in hsa_in herr_out hok_out hbp8 hsl16 hsafe
      cm_varint_3path hafter_sublen hafter_sublen (
        wp_steps; wp_branch hz; · exfalso; exact hr1_nz (beq_iff_eq.mp hz)
        wp_steps; wp_jump; iMod (forget_sliceRef _ _ _) with [hslRef] as hsl; dsimp only [ptsToU64]
        cm_apply (herr_dv r1 hdv))

/-! ## 6. `ChainKey` Field Dispatch (`b111`), Loop (`b102`), & Tag 3 (`b47`) -/

private theorem cm_ck_field_111 (outerRem ckRem fuel : Nat) (key d1 d2 : BitVec 64)
    (ch : ProtoChainData) (ck : ProtoChainKeyData) (cur cur1 : List (BitVec 8)) (paCur saCur : Nat)
    (hch_ck : ch.chainKey = some ck) (hd2_eq : d2.truncate 32 = BitVec.ofNat 32 (c.depth - 2))
    (hcur1_le : cur1.length ≤ c.bs.length) (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length))
    (hdv : decodeVarint cur = some (key, cur1))
    (hpa_in : c.ckCostP ckRem (fuel + 1) ck cur ≤ paCur) (hsa_in : c.ckCostS ckRem (fuel + 1) ck cur ≤ saCur)
    (hnle : ¬ cur.length ≤ ckRem)
    (herr_out : c.ckLoop ckRem (fuel + 1) ck cur = none →
      c.errBud paCur saCur (c.ckCostP ckRem (fuel + 1) ck cur) (c.ckCostS ckRem (fuel + 1) ck cur))
    (hrec : ∀ (ck' : ProtoChainKeyData) (cur2 : List (BitVec 8)) (pa' sa' fP fS tag : Nat) (wt : WireType),
      decodeKey cur = some ((tag, wt), cur1) → mergeChainKeyField (c.depth - 2) ck tag wt cur1 = some (ck', cur2) →
      fP = E.ckFieldP ck tag wt cur1 → fS = E.ckFieldS ck tag wt cur1 →
      cur2.length ≤ c.bs.length → cur2 = c.bs.drop (c.bs.length - cur2.length) →
      paCur - fP ≤ pa' → saCur - fS ≤ sa' →
      c.state c.ab0 { ch with chainKey := some ck' } cur2 pa' sa' ⊢ c.wp102 outerRem ckRem d1 d2) :
    c.state c.ab0 ch cur1 paCur saCur ⊢
      c.wp 111 [.i64 key, .i64 c.chainPtr, .i64 c.bufPtrPtr, .i64 d2,
        .i64 (BitVec.ofNat 64 ckRem), .i64 (BitVec.ofNat 64 outerRem), .i64 1#64, .i64 d1] := by
  have hsum := E.err_sum_eq
  have hloop_dk := fun h => decodeSubmessageLoop_none_of_dk (mergeChainKeyField (c.depth - 2)) ckRem fuel (s := ck) hnle h
  have hcostP_dk := fun h => genLoopCost_none_of_dk (mergeChainKeyField (c.depth - 2)) E.ckFieldP E.errP ckRem fuel (s := ck) hnle h
  have hcostS_dk := fun h => genLoopCost_none_of_dk (mergeChainKeyField (c.depth - 2)) E.ckFieldS E.errS ckRem fuel (s := ck) hnle h
  dsimp only [CMCtx.ckLoop, CMCtx.ckCostP, CMCtx.ckCostS] at hpa_in hsa_in herr_out
  cm_unfold; iStart as [#hctx [hab0 [hch [hcur [hdata hheap]]]]]
  cm_decode_key_ab0 cm_err_147 cm_err_146
  cm_valid_key
  have hck_none : ∀ (fP fS : Nat), mergeChainKeyField (c.depth - 2) ck tag wt cur1 = none →
      fP = E.ckFieldP ck tag wt cur1 → fS = E.ckFieldS ck tag wt cur1 →
      c.errBud paCur saCur (E.errP + fP) (E.errS + fS) := fun fP fS hmn hfP hfS => by
    obtain ⟨hr, hp, hs⟩ := herr_out (by rw [decodeSubmessageLoop_step_eq _ ckRem fuel hnle hdk, hmn])
    rw [genLoopCost_step_eq _ _ _ ckRem fuel hnle hdk, hmn, ← hfP, Nat.add_zero] at hp
    rw [genLoopCost_step_eq _ _ _ ckRem fuel hnle hdk, hmn, ← hfS, Nat.add_zero] at hs
    exact ⟨hr, hp, hs⟩
  have hcostP_ge : E.errP + E.ckFieldP ck tag wt cur1 ≤ paCur :=
    Nat.le_trans (genLoopCost_field_le (mergeChainKeyField (c.depth - 2)) E.ckFieldP E.errP ckRem fuel (s := ck) hnle hdk) hpa_in
  have hcostS_ge : E.errS + E.ckFieldS ck tag wt cur1 ≤ saCur :=
    Nat.le_trans (genLoopCost_field_le (mergeChainKeyField (c.depth - 2)) E.ckFieldS E.errS ckRem fuel (s := ck) hnle hdk) hsa_in
  dsimp only [CMCtx.chain]; rw [protoChainModeOwn_eq]
  iDestruct hch as [%hch104 [hsrk [hsrkp [hmks hckOpt]]]]
  rw [hch_ck]; dsimp only [OptProtoChainKeyOwn]
  iDestruct hckOpt as ⟨%pad4, %hckP, hckKey, hckIdx, hckPad⟩; obtain ⟨h72_32, hpad4⟩ := hckP
  have hch_pack_ck := fun ck' => pack_chain_mode_with_ck c.mode E.Block c.chainPtr ch ck' pad4 hch104 h72_32 hpad4
  have hch_same : { ch with chainKey := some ck } = ch := by cases ch; simp at hch_ck; subst hch_ck; rfl
  rw [show (c.chainPtr + 72#64) + 24#64 = c.chainPtr + 96#64 by bv_omega,
    show (c.chainPtr + 72#64) + 28#64 = c.chainPtr + 100#64 by bv_omega]
  wp_steps; rw [htag_tr32]
  wp_branch heq1
  · have ht1 := tag_eq_of_eq32 htag29 (by decide) heq1; subst ht1
    have hpa_i : E.errP ≤ paCur := by omega
    have hsa_i : E.errS ≤ saCur := by omega
    cm_int32_call (c.chainPtr + 96#64) hckIdx (ck.index) hwt_tr8 (by have := hch104; bv_omega)
      (cm_z_branch; cm_z_branch
       iDestruct (hch_pack_ck { ck with index := val }) with [hsrk hsrkp hmks hckKey hidx' hckPad] as hch'
       cm_apply (hrec { ck with index := val } cur2 paCur saCur E.errP E.errS 1 wt hdk
         (by unfold mergeChainKeyField; simp [hmi]) rfl rfl hcur2_le hcur2_drop (by omega) (by omega)))
      (obtain ⟨hres, hpo, hso⟩ := hck_none E.errP E.errS (by unfold mergeChainKeyField; simp [hmi]) rfl rfl
       iDestruct (hch_pack_ck ck) with [hsrk hsrkp hmks hckKey hidx' hckPad] as hch'
       cm_ck_err166_tail hres (paCur - E.err72P) (saCur - E.err72S))
  · have hne1 : tag ≠ 1 := fun h => by subst h; simp at heq1
    wp_steps; rw [htag_tr32]
    wp_branch hne2
    · have hne2' : tag ≠ 2 := fun h => by subst h; simp at hne2
      have ⟨hfp, hfs⟩ : E.ckFieldP ck tag wt cur1 = E.errP ∧ E.ckFieldS ck tag wt cur1 = E.errS := by
        unfold ProtoMergeEnv.ckFieldP ProtoMergeEnv.ckFieldS
        match tag, hne2' with | 0, _ | 1, _ | _ + 3, _ => exact ⟨rfl, rfl⟩
      cm_skip_call (c.depth - 2) hwt_tr8 (by rw [← hd2_eq]; clear *- ; bv_solve)
        (iDestruct (hch_pack_ck ck) with [hsrk hsrkp hmks hckKey hckIdx hckPad] as hch'
         wp_jump; cm_z_branch
         cm_apply (hrec ck cur2 paCur saCur E.errP E.errS tag wt hdk
           (by unfold mergeChainKeyField; simp [hsk]) hfp.symm hfs.symm hcur2_le hcur2_drop (by omega) (by omega)))
        (iDestruct (hch_pack_ck ck) with [hsrk hsrkp hmks hckKey hckIdx hckPad] as hch'
         obtain ⟨hres, hpo, hso⟩ := hck_none E.errP E.errS (by unfold mergeChainKeyField; simp [hsk]) hfp.symm hfs.symm
         rw [hch_same]; wp_jump; wp_steps
         wp_branch hnz <;> first | (exfalso; exact hr0_nz (by simpa using hnz)) | skip
         dsimp only [ptsToU64]
         cm_apply (cm_err_148_of_err0 c r0 ch (paCur - E.err72P) (saCur - E.err72S) hres (by omega) (by omega)))
    · have ht2 := tag_eq_of_not_ne32 htag29 (by decide) hne2; subst ht2
      have hpa_b : E.bytesP wt cur1 ≤ paCur := by have h1 := hcostP_ge; simp only [ProtoMergeEnv.ckFieldP] at h1; omega
      have hsa_b : E.bytesS wt cur1 ≤ saCur := by have h1 := hcostS_ge; simp only [ProtoMergeEnv.ckFieldS] at h1; omega
      cm_bytes_call (c.chainPtr + 72#64) hckKey (ck.key) hwt_tr8
        (cm_z_branch; cm_z_branch
         iDestruct (hch_pack_ck { ck with key := val }) with [hsrk hsrkp hmks hvec' hckIdx hckPad] as hch'
         cm_apply (hrec { ck with key := val } cur2 _ _ (E.bytesP wt cur1) (E.bytesS wt cur1) 2 wt hdk
           (by unfold mergeChainKeyField; simp [hmb]) rfl rfl hcur2_le hcur2_drop (Nat.le_refl _) (Nat.le_refl _)))
        (obtain ⟨hres, hpo, hso⟩ := hck_none (E.bytesP wt cur1) (E.bytesS wt cur1)
           (by unfold mergeChainKeyField; simp [hmb]) rfl rfl
         iDestruct (hch_pack_ck ck) with [hsrk hsrkp hmks hvec' hckIdx hckPad] as hch'
         cm_ck_err166_tail hres (paCur - E.bytesP wt cur1 + E.errPushP) (saCur - E.bytesS wt cur1 + E.errPushS))

private theorem cm_ck_loop_102 (outerRem ckRem : Nat) (d1 d2 : BitVec 64) (ch : ProtoChainData)
    (hd2_eq : d2.truncate 32 = BitVec.ofNat 32 (c.depth - 2)) (hckRem_le : ckRem ≤ c.bs.length) :
    ∀ (fuel : Nat) (ck : ProtoChainKeyData) (cur : List (BitVec 8)) (paCur saCur : Nat),
      cur.length < fuel → cur.length ≤ c.bs.length → cur = c.bs.drop (c.bs.length - cur.length) →
      c.ckCostP ckRem fuel ck cur ≤ paCur → c.ckCostS ckRem fuel ck cur ≤ saCur →
      (c.ckLoop ckRem fuel ck cur = none → c.errBud paCur saCur (c.ckCostP ckRem fuel ck cur) (c.ckCostS ckRem fuel ck cur)) →
      (∀ ck' cur', c.ckLoop ckRem fuel ck cur = some (ck', cur') →
        cur'.length = ckRem ∧
        ∀ pa' sa', paCur - c.ckCostP ckRem fuel ck cur ≤ pa' → saCur - c.ckCostS ckRem fuel ck cur ≤ sa' →
          c.state c.ab0 { ch with chainKey := some ck' } cur' pa' sa' ⊢ c.wp19 outerRem d1 d2) →
      c.state c.ab0 { ch with chainKey := some ck } cur paCur saCur ⊢ c.wp102 outerRem ckRem d1 d2 := by
  cm_loop_step_body ckRem (mergeChainKeyField (c.depth - 2)) E.ckFieldP E.ckFieldS
    (intro hpa_in hsa_in herr_out hok_out)
    (iStart as [#hctx [hab0 [hch [hcur [hdata hheap]]]]])
    (obtain ⟨hres, hpo, hso⟩ := herr_out (by simp [CMCtx.ckLoop, decodeSubmessageLoop, hle, hneq])
     simp only [CMCtx.ckCostP, CMCtx.ckCostS, genLoopCost, hle, hneq, ↓reduceIte] at hpa_in hpo hsa_in hso
     wp_steps; wp_jump; iMod (forget_u64_pair c.slicePtr _ _) with [hs0 hs1] as hsl
     cm_apply (cm_err_146 c 8 _ { ch with chainKey := some st } paCur saCur hres (by decide)
       (by dsimp only [speTagBaseWord]; decide) (by omega) (by omega)))
    (obtain ⟨_, hcont⟩ := hok_out st cur (by simp [CMCtx.ckLoop, decodeSubmessageLoop, heq])
     simp only [CMCtx.ckCostP, CMCtx.ckCostS, genLoopCost, heq, Nat.le_refl, ↓reduceIte] at hcont
     wp_steps; wp_jump; iDestruct (pack_cursor_u64 hbp8 hsl16 hcur_bnd) with [hbp hs0 hs1] as hcur
     cm_apply (hcont paCur saCur (by omega) (by omega)))
    (have herr_dv : ∀ errPtr, decodeVarint (b0 :: rest) = none →
         c.errState c.ab0 { ch with chainKey := some st }
           (ProstDecodeErr0Own E.Block errPtr ∗ E.ErrHeap 0 (paCur - E.err72P) (saCur - E.err72S)) ⊢
         c.wp 148 [.i64 errPtr] := fun errPtr hdv => by
       cm_loop_dv_err_prep ckRem
       obtain ⟨hres, hpo, hso⟩ := herr_out (decodeSubmessageLoop_none_of_dk _ ckRem f hnle hdk)
       dsimp only [CMCtx.ckCostP, CMCtx.ckCostS] at hpo hso
       rw [genLoopCost_none_of_dk _ _ _ ckRem f hnle hdk] at hpo; rw [genLoopCost_none_of_dk _ _ _ ckRem f hnle hdk] at hso
       exact cm_err_148_of_err0 c errPtr { ch with chainKey := some st } (paCur - E.err72P) (saCur - E.err72S)
         hres (by omega) (by omega))
    (have hafter_key := fun key cur1 hdv hcur1_le hcur1_drop => by
       obtain ⟨_, hcur1_lt, _⟩ := decodeVarint_len_drop hdv
       exact cm_ck_field_111 c outerRem ckRem f key d1 d2 { ch with chainKey := some st } st (b0 :: rest) cur1 paCur saCur
         rfl hd2_eq hcur1_le hcur1_drop hdv hpa_in hsa_in hnle herr_out
         fun ck' cur2 pa' sa' fP fS tag wt hdk hmf hfP hfS hcur2_le hcur2_drop hpa' hsa' => by
           have ⟨_, _, hdrop2⟩ := mergeChainKeyField_some_drop (c.depth - 2) _ _ _ _ _ _ hmf
           cm_loop_ih_eqs (mergeChainKeyField (c.depth - 2)) E.ckFieldP E.ckFieldS ckRem hmf
           rw [← hfP] at hcp; rw [← hfS] at hcs
           exact ih ck' cur2 pa' sa' (by rw [hdrop2, List.length_drop]; omega) hcur2_le hcur2_drop
             (by dsimp only [CMCtx.ckCostP] at hpa_in ⊢; rw [hcp] at hpa_in; omega)
             (by dsimp only [CMCtx.ckCostS] at hsa_in ⊢; rw [hcs] at hsa_in; omega)
             (fun hn2 => by
               obtain ⟨hr, hp, hs⟩ := herr_out (by dsimp only [CMCtx.ckLoop] at hn2 ⊢; rw [hlp]; exact hn2)
               dsimp only [CMCtx.ckCostP, CMCtx.ckCostS] at hp hs ⊢; rw [hcp] at hp; rw [hcs] at hs
               exact ⟨hr, by omega, by omega⟩)
             (fun ck2 cur3 hs2 => by
               obtain ⟨hl3, hcont⟩ := hok_out ck2 cur3 (by dsimp only [CMCtx.ckLoop] at hs2 ⊢; rw [hlp]; exact hs2)
               dsimp only [CMCtx.ckCostP, CMCtx.ckCostS] at hcont ⊢; rw [hcp, hcs] at hcont
               exact ⟨hl3, fun pa3 sa3 hpa3 hsa3 => hcont pa3 sa3 (by omega) (by omega)⟩))
    (have hslice_sub : (11 ≤ (b0 :: rest).length ∨ ((b0 :: rest).getLast hne).getLsbD 7 = false) →
         (□ ctx ∗ (c.ab0 ∗ c.chain { ch with chainKey := some st } ∗ c.sliceBuf (b0 :: rest) ∗ ptsTo c.dataPtr c.dq c.bs ∗ E.Heap paCur saCur)) ⊢
         c.wp 107 [.i64 (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1))),
           .i64 (BitVec.ofNat 64 (rest.length + 1)), .i64 c.slicePtr, .i64 c.chainPtr, .i64 c.bufPtrPtr, .i64 d2,
           .i64 (BitVec.ofNat 64 ckRem), .i64 (BitVec.ofNat 64 outerRem), .i64 1#64, .i64 d1] := fun hsafe => by
       cm_unfold; iStart as [#hctx [hSlotU [hch [[hbp [hs0 hs1]] [hdata hheap]]]]]
       cm_varint_slice (c.ab 0) 0 128 hafter_key (cm_apply (herr_dv boxPtr hdv)))
    (wp_jump; iMod (forget_sliceRef _ _ _) with [hslRef] as hsl; dsimp only [ptsToU64]; cm_apply (herr_dv r1 hdv))

private theorem cm_tag3_49 (targetRem : Nat) (wt : WireType) (d1 d2 : BitVec 64)
    (ch : ProtoChainData) (cur : List (BitVec 8)) (paCur saCur : Nat)
    (hd2_eq : d2.truncate 32 = BitVec.ofNat 32 (c.depth - 2))
    (hcur_le : cur.length ≤ c.bs.length) (hdrop : cur = c.bs.drop (c.bs.length - cur.length))
    (hpa_in : c.cfP ch 3 wt cur ≤ paCur) (hsa_in : c.cfS ch 3 wt cur ≤ saCur)
    (herr_out : mergeChainField c.depth ch 3 wt cur = none → c.errBud paCur saCur (c.cfP ch 3 wt cur) (c.cfS ch 3 wt cur))
    (hok_out : c.tagOk 3 wt ch cur paCur saCur (c.wp19 targetRem d1 d2)) :
    c.state c.ab0 { ch with chainKey := some (ch.chainKey.getD emptyChainKey) } cur paCur saCur ⊢
      c.wp 49 [.i64 (BitVec.ofNat 64 wt.toNat), .i64 c.bufPtrPtr, .i64 (BitVec.ofNat 64 targetRem),
        .i64 c.chainPtr, .i64 d2, .i64 1#64, .i64 d1] := by
  have hbs_lt64 := c.hbs_lt64; have hsum := E.err_sum_eq; have hcur_lt64 : cur.length < 2 ^ 64 := by omega
  let ck0 : ProtoChainKeyData := ch.chainKey.getD emptyChainKey
  have hpa_ve : E.errP ≤ paCur := by simp only [CMCtx.cfP, ProtoMergeEnv.chainFieldP, genDelimitedCost] at hpa_in; omega
  have hsa_ve : E.errS ≤ saCur := by simp only [CMCtx.cfS, ProtoMergeEnv.chainFieldS, genDelimitedCost] at hsa_in; omega
  change c.state c.ab0 { ch with chainKey := some ck0 } cur paCur saCur ⊢ _
  cm_unfold; iStart as [#hctx [hab0 [hch [hcur [hdata hheap]]]]]
  wp_steps
  wp_branch hne2
  · have hwt_ne : wt ≠ .lengthDelimited := fun h => by
      subst h; simp [AtomSep.conditionHolds_NE_subPState, WireType.toNat] at hne2
    obtain ⟨hres, hpo, hso⟩ := herr_out (by unfold mergeChainField mergeLengthDelimited; cases wt <;> simp at hwt_ne ⊢)
    simp only [CMCtx.cfP, CMCtx.cfS, ProtoMergeEnv.chainFieldP, ProtoMergeEnv.chainFieldS, genDelimitedCost,
      beq_iff_eq, hwt_ne, ↓reduceIte, Nat.add_zero] at hpa_in hpo hsa_in hso
    iMod (forget_cursor _ _ _ _) with [hcur] as [hbp hsl]
    cm_ab0_wt_err cm_err_147 { ch with chainKey := some ck0 } (BitVec.truncate 8 (BitVec.ofNat 64 wt.toNat)) hres
  · have hwt2 : wt = .lengthDelimited := by
      cases wt <;> first | rfl | (exfalso; simp [AtomSep.conditionHolds_NE_subPState, WireType.toNat] at hne2)
    subst hwt2
    dsimp only [CMCtx.cur, ProstBufCursorOwn, ptsToU64]
    iDestruct hcur as [%hcurP [hbp [hs0 hs1]]]; obtain ⟨hbp8, hsl16, hcur_bnd⟩ := hcurP
    wp_steps
    wp_branch hlen0
    · have hcur0 : cur = [] := List.eq_nil_of_length_eq_zero ((ofNat64_eq_zero_iff hcur_lt64).mp hlen0)
      subst hcur0; obtain ⟨hres, hpo, hso⟩ := herr_out rfl
      simp only [CMCtx.cfP, CMCtx.cfS, ProtoMergeEnv.chainFieldP, ProtoMergeEnv.chainFieldS, genDelimitedCost,
        beq_self_eq_true, ↓reduceIte, decodeVarint] at hpa_in hsa_in hpo hso
      wp_steps; wp_jump; iMod (forget_u64_pair c.slicePtr _ _) with [hs0 hs1] as hsl
      cm_apply (cm_err_146 c 1 _ { ch with chainKey := some ck0 } paCur saCur hres (by decide)
        (by dsimp only [speTagBaseWord]; decide) (by omega) (by omega))
    · rcases cur with _ | ⟨b0, rest⟩; · simp at hlen0
      simp only [List.length_cons] at hcur_lt64 hcur_bnd ⊢
      have hne : b0 :: rest ≠ [] := List.cons_ne_nil _ _
      have herr_dv : ∀ errPtr, decodeVarint (b0 :: rest) = none →
          c.errState c.ab0 { ch with chainKey := some ck0 }
            (ProstDecodeErr0Own E.Block errPtr ∗ E.ErrHeap 0 (paCur - E.err72P) (saCur - E.err72S)) ⊢
          c.wp 148 [.i64 errPtr] := fun errPtr hdv => by
        obtain ⟨hres, hpo, hso⟩ := herr_out (by unfold mergeChainField mergeLengthDelimited; simp [hdv])
        simp only [CMCtx.cfP, CMCtx.cfS, ProtoMergeEnv.chainFieldP, ProtoMergeEnv.chainFieldS, genDelimitedCost,
          beq_self_eq_true, ↓reduceIte, hdv, Nat.add_zero] at hpa_in hsa_in hpo hso
        exact cm_err_148_of_err0 c errPtr { ch with chainKey := some ck0 } (paCur - E.err72P) (saCur - E.err72S)
          hres (by omega) (by omega)
      have hafter_sublen : ∀ (subLen : BitVec 64) (cur1 : List (BitVec 8)),
          decodeVarint (b0 :: rest) = some (subLen, cur1) → cur1.length ≤ c.bs.length →
          cur1 = c.bs.drop (c.bs.length - cur1.length) →
          c.state c.ab0 { ch with chainKey := some ck0 } cur1 paCur saCur ⊢
            c.wp 98 [.i64 c.bufPtrPtr, .i64 subLen, .i64 (BitVec.ofNat 64 targetRem), .i64 c.chainPtr,
              .i64 d2, .i64 1#64, .i64 d1] := fun subLen cur1 hdv hcur1_le hcur1_drop => by
        have hcur1_lt64 : cur1.length < 2 ^ 64 := by omega
        cm_sublen_cs (
          rw [bv64_sub_ofNat hcur1_lt64 hge]
          have hfp : c.cfP ch 3 .lengthDelimited (b0 :: rest) =
              E.errP + c.ckCostP (cur1.length - subLen.toNat) (cur1.length + 1) ck0 cur1 := by
            unfold CMCtx.cfP ProtoMergeEnv.chainFieldP genDelimitedCost; simp [hdv, Nat.not_lt.mpr hge, ck0]
          have hfs : c.cfS ch 3 .lengthDelimited (b0 :: rest) =
              E.errS + c.ckCostS (cur1.length - subLen.toNat) (cur1.length + 1) ck0 cur1 := by
            unfold CMCtx.cfS ProtoMergeEnv.chainFieldS genDelimitedCost; simp [hdv, Nat.not_lt.mpr hge, ck0]
          iDestruct (pack_cursor_u64 hbp8' hsl16' hcur1_bnd) with [hbp hs0 hs1] as hcur1
          cm_apply (cm_ck_loop_102 c targetRem (cur1.length - subLen.toNat) d1 d2 ch hd2_eq (by omega)
            (cur1.length + 1) ck0 cur1 paCur saCur (by omega) hcur1_le hcur1_drop
            (by rw [hfp] at hpa_in; omega) (by rw [hfs] at hsa_in; omega)
            (fun hn => by
              obtain ⟨hres, hpo, hso⟩ := herr_out (by unfold mergeChainField mergeLengthDelimited; simp [hdv, Nat.not_lt.mpr hge, hn, ck0])
              rw [hfp] at hpo; rw [hfs] at hso; exact ⟨hres, by omega, by omega⟩)
            (fun ck' cur' hs => by
              have hmf_s : mergeChainField c.depth ch 3 .lengthDelimited (b0 :: rest) =
                  some ({ ch with chainKey := some ck' }, cur') := by
                unfold mergeChainField mergeLengthDelimited; simp [hdv, Nat.not_lt.mpr hge, hs, ck0]
              have hmd_s : mergeLengthDelimited (mergeChainKeyField (c.depth - 2)) .lengthDelimited ck0 (b0 :: rest) =
                  some (ck', cur') := by unfold mergeLengthDelimited; simp [hdv, Nat.not_lt.mpr hge, hs]
              obtain ⟨hcur'_le, hcur'_drop⟩ := cm_delim_drop_chain (mergeChainKeyField_some_drop (c.depth - 2)) hcur_le hdrop hmd_s
              refine ⟨decodeSubmessageLoop_len_eq _ _ _ _ _ _ _ hs, fun pa' sa' hpa' hsa' => ?_⟩
              dsimp only [CMCtx.tagOk] at hok_out; rw [hfp, hfs] at hok_out
              exact hok_out { ch with chainKey := some ck' } cur' hmf_s hcur'_le hcur'_drop pa' sa' (by omega) (by omega)))
        ) (
          obtain ⟨hres, hpo, hso⟩ := herr_out (by unfold mergeChainField mergeLengthDelimited; simp [hdv, hlt])
          simp only [CMCtx.cfP, CMCtx.cfS, ProtoMergeEnv.chainFieldP, ProtoMergeEnv.chainFieldS, genDelimitedCost,
            beq_self_eq_true, ↓reduceIte, hdv, hlt, Nat.add_zero] at hpa_in hpo hsa_in hso
          wp_jump; wp_steps; wp_jump; iMod (forget_u64_pair c.slicePtr _ _) with [hs0 hs1] as hsl
          cm_apply (cm_err_146 c 7 _ { ch with chainKey := some ck0 } paCur saCur hres (by decide)
            (by dsimp only [speTagBaseWord]; decide) (by omega) (by omega)))
      have hslice_sub : (11 ≤ (b0 :: rest).length ∨ ((b0 :: rest).getLast hne).getLsbD 7 = false) →
          (□ ctx ∗ (c.ab0 ∗ c.chain { ch with chainKey := some ck0 } ∗ c.sliceBuf (b0 :: rest) ∗ ptsTo c.dataPtr c.dq c.bs ∗ E.Heap paCur saCur)) ⊢
          c.wp 94 [.i64 (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1))),
            .i64 (BitVec.ofNat 64 (rest.length + 1)), .i64 c.slicePtr, .i64 c.bufPtrPtr,
            .i64 (BitVec.ofNat 64 targetRem), .i64 c.chainPtr, .i64 d2, .i64 1#64, .i64 d1] := fun hsafe => by
        cm_unfold; iStart as [#hctx [hSlotU [hch [[hbp [hs0 hs1]] [hdata hheap]]]]]
        cm_varint_slice (c.ab 0) 0 128 hafter_sublen (cm_apply (herr_dv boxPtr hdv))
      cm_varint_3path hafter_sublen hafter_sublen (
        wp_steps; wp_branch hz; · exfalso; exact hr1_nz (beq_iff_eq.mp hz)
        wp_jump; iMod (forget_sliceRef _ _ _) with [hslRef] as hsl; dsimp only [ptsToU64]
        cm_apply (herr_dv r1 hdv))

private theorem cm_tag3_47 (targetRem : Nat) (wt : WireType) (d1 d2 : BitVec 64)
    (ch : ProtoChainData) (cur : List (BitVec 8)) (paCur saCur : Nat)
    (hd2_eq : d2.truncate 32 = BitVec.ofNat 32 (c.depth - 2))
    (hcur_le : cur.length ≤ c.bs.length) (hdrop : cur = c.bs.drop (c.bs.length - cur.length))
    (hpa_in : c.cfP ch 3 wt cur ≤ paCur) (hsa_in : c.cfS ch 3 wt cur ≤ saCur)
    (herr_out : mergeChainField c.depth ch 3 wt cur = none → c.errBud paCur saCur (c.cfP ch 3 wt cur) (c.cfS ch 3 wt cur))
    (hok_out : c.tagOk 3 wt ch cur paCur saCur (c.wp19 targetRem d1 d2)) :
    c.state c.ab0 ch cur paCur saCur ⊢
      c.wp 47 [.i64 c.chainPtr, .i64 (BitVec.ofNat 64 wt.toNat), .i64 1#64, .i64 c.bufPtrPtr,
        .i64 (BitVec.ofNat 64 targetRem), .i64 d2, .i64 d1] := by
  have hb49 := cm_tag3_49 c targetRem wt d1 d2 ch cur paCur saCur hd2_eq hcur_le hdrop hpa_in hsa_in herr_out hok_out
  cm_unfold; iStart as [#hctx [hab0 [hch [hcur [hdata hheap]]]]]
  dsimp only [CMCtx.chain]; rw [protoChainModeOwn_eq]
  iDestruct hch as [%hch104 [hsrk [hsrkp [hmks hckOpt]]]]
  cases hck_case : ch.chainKey with
  | some ck =>
    dsimp only [OptProtoChainKeyOwn]
    iDestruct hckOpt as ⟨%pad4, %hckP, hckKey, hidx, hpad⟩; obtain ⟨h72_32, hpad4⟩ := hckP
    iDestruct (unpack_vec_u8 E.Block (c.chainPtr + 72#64) ck.key) with [hckKey] as
      ⟨%vCap, %vPtr, %hvP, hv0, hv1, hv2, hvRest⟩
    obtain ⟨hv24, hvLe, hv63, hvNz, hvBd⟩ := hvP
    wp_steps
    wp_branch hne_m1
    · rw [show c.chainPtr + BitVec.ofNat 64 (72 + 8) = (c.chainPtr + 72#64) + 8#64 by bv_omega,
        show c.chainPtr + BitVec.ofNat 64 (72 + 16) = (c.chainPtr + 72#64) + 16#64 by bv_omega,
        show c.chainPtr + BitVec.ofNat 64 (72 + 24) = c.chainPtr + 96#64 by bv_omega,
        show c.chainPtr + BitVec.ofNat 64 (72 + 28) = c.chainPtr + 100#64 by bv_omega]
      have hpack := SessionClone0.pack_rustVecU8Src (block := E.Block)
        (ptr := c.chainPtr + 72#64) (bufPtr := vPtr) (dq := .full) (cap := vCap) (bs := ck.key) ⟨hv24, hvLe, hv63, hvNz, hvBd⟩
      simp only [ptsToU64] at hpack
      iDestruct (hpack) with [hv0 hv1 hv2 hvRest] as hckKey
      iDestruct (pack_chain_mode_with_ck c.mode E.Block c.chainPtr ch ck pad4 hch104 h72_32 hpad4)
        with [hsrk hsrkp hmks hckKey hidx hpad] as hch'
      simp only [hck_case, Option.getD_some] at hb49; cm_apply (hb49)
    · exfalso; simp [AtomSep.conditionHolds_NE_addPState, bne, ofNat64_add_one_ne_zero hv63] at hne_m1
  | none =>
    dsimp only [OptProtoChainKeyOwn, ptsToU64]
    iDestruct hckOpt as ⟨%tail24, %htP, htag, htail⟩; obtain ⟨h72_32, htail24⟩ := htP
    wp_steps
    wp_branch hne_m1; · exfalso; simp [vecNoneNicheWord] at hne_m1
    iMod (forget_u64 _ _) with [htag] as u72; iMod (forget_ptsTo htail24) with [htail] as u80
    iDestruct (Entails.of_eq (by
      rw [show (72 + 8 : Nat) = 80 from rfl,
        show (ptsToUninit (c.chainPtr + 72#64) 8 ∗ ptsToUninit (c.chainPtr + 80#64) 24) =
          ptsToUninit (c.chainPtr + 72#64) 32 by close_uninit_split]
      symm; close_uninit_split :
      (ptsToUninit (c.chainPtr + 72#64) 8 ∗ ptsToUninit (c.chainPtr + BitVec.ofNat 64 (72 + 8)) 24) =
      (ptsToUninit (c.chainPtr + 72#64) 16 ∗ ptsToUninit (c.chainPtr + 88#64) 8 ∗
        ptsToUninit (c.chainPtr + 96#64) 4 ∗ ptsToUninit (c.chainPtr + 100#64) 4)))
      with [u72 u80] as [u72_16 [u88 [u96 u100]]]
    iMaterialize u100 as ⟨%pad4, %hpad4, hpadMem⟩
    iDestruct (Entails.rfl) with [hab0 hsrk hsrkp hmks hcur hdata hheap hpadMem] as hfr
    wp_steps; wp_jump; rw [show BitVec.ofNat 64 (72 + 8) = 80#64 from rfl]
    iDestruct hfr as [hab0 [hsrk [hsrkp [hmks [hcur [hdata [hheap hpadMem]]]]]]]
    have hhv0 := pack_empty_vec_u8 E.Block (c.chainPtr + 72#64) (by omega)
    simp only [ptsToU64, BitVec.add_assoc, BitVec.reduceAdd] at hhv0
    iApply (ipm_grab (P := RustVecU8Own E.Block (c.chainPtr + 72#64) .full []))
    iSplitR [hab0 hsrk hsrkp hmks hcur hdata hheap u96 hpadMem]; · iApply (hhv0); iFrame
    iIntros hckKey
    iDestruct (pack_chain_mode_with_ck c.mode E.Block c.chainPtr ch emptyChainKey pad4 hch104 h72_32 hpad4)
      with [hsrk hsrkp hmks hckKey u96 hpadMem] as hch'
    simp only [hck_case, Option.getD_none] at hb49; cm_apply (hb49)

/-! ## 7. Outer `Chain` Field Dispatch (`b28`), Loop (`b19`), Entry (`b0`), & Public Exports -/

set_option hygiene false in
local macro "cm_outer_bytes_arm" tagN:num addr:term:max hvec:ident curBs:term:max upd:term:max
    err_jump:tactic : tactic => `(tactic| (
  have hpa_b : E.bytesP wt cur1 ≤ paCur := by have h1 := hcostP_ge; simp only [ProtoMergeEnv.chainFieldP] at h1; omega
  have hsa_b : E.bytesS wt cur1 ≤ saCur := by have h1 := hcostS_ge; simp only [ProtoMergeEnv.chainFieldS] at h1; omega
  dsimp only [CMCtx.chain]; rw [protoChainModeOwn_eq]; iDestruct hch as [%hch104 [hsrk [hsrkp [hmks hckOpt]]]]
  cm_bytes_call $addr $hvec $curBs hwt_tr8
    (cm_z_branch; cm_z_branch
     iApply (ipm_grab (P := c.chain ($upd val)))
     iSplitR [hab0 hcur2 hdata hheap]
     · iApply (pack_chain_mode_fields c.mode E.Block c.chainPtr ($upd val) hch104); iFrame
     iIntros hch'
     cm_apply (hrec ($upd val) cur2 _ _ (E.bytesP wt cur1) (E.bytesS wt cur1) $tagN wt hdk
       (by unfold mergeChainField; simp [hmb]) rfl rfl hcur2_le hcur2_drop
       (by simp [hdrop2, List.length_drop]; omega) (Nat.le_refl _) (Nat.le_refl _)))
    (obtain ⟨hres, hpo, hso⟩ := hcf_none (E.bytesP wt cur1) (E.bytesS wt cur1)
       (by unfold mergeChainField; simp [hmb]) rfl rfl
     cm_nz_err_branch; $err_jump
     iDestruct (u_split (c.ab 0) 8 144) with [hab0] as [u0 ha8]
     wp_steps; wp_jump
     iApply (ipm_grab (P := c.chain ch))
     iSplitR [u0 ha8 hbp hsl hdata herr hheap]
     · iApply (pack_chain_mode_fields c.mode E.Block c.chainPtr ch hch104); iFrame
     iIntros hch'
     dsimp only [ptsToU64]
     cm_apply (cm_err_160_of_err0 c r0 _ _ _ _ ch (paCur - E.bytesP wt cur1 + E.errPushP)
       (saCur - E.bytesS wt cur1 + E.errPushS) hres (by omega) (by omega)))))

private theorem cm_outer_field_28 (targetRem fuel : Nat) (key d1 d2 : BitVec 64)
    (ch : ProtoChainData) (cur cur1 : List (BitVec 8)) (paCur saCur : Nat)
    (hd1_eq : d1.truncate 32 = BitVec.ofNat 32 (c.depth - 1))
    (hd2_eq : d2.truncate 32 = BitVec.ofNat 32 (c.depth - 2))
    (hcur1_le : cur1.length ≤ c.bs.length) (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length))
    (hmks_cap : ch.messageKeys.length + cur.length ≤ E.lenCap)
    (hdv : decodeVarint cur = some (key, cur1))
    (hpa_in : c.chCostP targetRem (fuel + 1) ch cur ≤ paCur) (hsa_in : c.chCostS targetRem (fuel + 1) ch cur ≤ saCur)
    (hnle : ¬ cur.length ≤ targetRem)
    (herr_out : c.chLoop targetRem (fuel + 1) ch cur = none →
      c.errBud paCur saCur (c.chCostP targetRem (fuel + 1) ch cur) (c.chCostS targetRem (fuel + 1) ch cur))
    (hrec : ∀ (ch' : ProtoChainData) (cur2 : List (BitVec 8)) (pa' sa' fP fS tag : Nat) (wt : WireType),
      decodeKey cur = some ((tag, wt), cur1) → mergeChainField c.depth ch tag wt cur1 = some (ch', cur2) →
      fP = c.cfP ch tag wt cur1 → fS = c.cfS ch tag wt cur1 →
      cur2.length ≤ c.bs.length → cur2 = c.bs.drop (c.bs.length - cur2.length) →
      ch'.messageKeys.length + cur2.length ≤ E.lenCap → paCur - fP ≤ pa' → saCur - fS ≤ sa' →
      c.state c.ab0 ch' cur2 pa' sa' ⊢ c.wp19 targetRem d1 d2) :
    c.state c.ab0 ch cur1 paCur saCur ⊢
      c.wp 28 [.i64 key, .i64 c.chainPtr, .i64 c.bufPtrPtr, .i64 1#64, .i64 d1,
        .i64 (BitVec.ofNat 64 targetRem), .i64 d2] := by
  have hsum := E.err_sum_eq
  have hloop_dk := fun h => decodeSubmessageLoop_none_of_dk (mergeChainField c.depth) targetRem fuel (s := ch) hnle h
  have hcostP_dk := fun h => genLoopCost_none_of_dk (mergeChainField c.depth) (E.chainFieldP c.mode c.depth) E.errP targetRem fuel (s := ch) hnle h
  have hcostS_dk := fun h => genLoopCost_none_of_dk (mergeChainField c.depth) (E.chainFieldS c.mode c.depth) E.errS targetRem fuel (s := ch) hnle h
  dsimp only [CMCtx.chLoop, CMCtx.chCostP, CMCtx.chCostS] at hpa_in hsa_in herr_out
  cm_unfold; iStart as [#hctx [hab0 [hch [hcur [hdata hheap]]]]]
  cm_decode_key_ab0 cm_err_16 cm_err_15
  cm_valid_key
  have ⟨_, hcur1_lt, _⟩ := decodeVarint_len_drop hdv
  have hcf_none : ∀ (fP fS : Nat), mergeChainField c.depth ch tag wt cur1 = none →
      fP = c.cfP ch tag wt cur1 → fS = c.cfS ch tag wt cur1 →
      c.errBud paCur saCur (E.errP + fP) (E.errS + fS) := fun fP fS hmn hfP hfS => by
    obtain ⟨hr, hp, hs⟩ := herr_out (by rw [decodeSubmessageLoop_step_eq _ targetRem fuel hnle hdk, hmn])
    dsimp only [CMCtx.cfP, CMCtx.cfS] at hfP hfS
    rw [genLoopCost_step_eq _ _ _ targetRem fuel hnle hdk, hmn, ← hfP, Nat.add_zero] at hp
    rw [genLoopCost_step_eq _ _ _ targetRem fuel hnle hdk, hmn, ← hfS, Nat.add_zero] at hs
    exact ⟨hr, hp, hs⟩
  have hcostP_ge : E.errP + c.cfP ch tag wt cur1 ≤ paCur :=
    Nat.le_trans (genLoopCost_field_le (mergeChainField c.depth) (E.chainFieldP c.mode c.depth) E.errP targetRem fuel (s := ch) hnle hdk) hpa_in
  have hcostS_ge : E.errS + c.cfS ch tag wt cur1 ≤ saCur :=
    Nat.le_trans (genLoopCost_field_le (mergeChainField c.depth) (E.chainFieldS c.mode c.depth) E.errS targetRem fuel (s := ch) hnle hdk) hsa_in
  wp_steps; rw [htag_tr32]
  wp_branch hgt2
  · have hgt2' := tag_gt2_of_slt htag29 hgt2
    wp_steps; rw [htag_tr32]
    wp_branch heq3
    · have ht3 := tag_eq_of_eq32 htag29 (by decide) heq3; subst ht3; rw [hwt_bv64]
      cm_apply (cm_tag3_47 c targetRem wt d1 d2 ch cur1 paCur saCur hd2_eq hcur1_le hcur1_drop (by omega) (by omega)
        (fun hn => by obtain ⟨hr, hp, hs⟩ := hcf_none _ _ hn rfl rfl; exact ⟨hr, by omega, by omega⟩)
        (fun ch' cur2 hmf hcur2_le hcur2_drop pa' sa' hpa' hsa' => by
          have ⟨⟨_, _, hdrop2⟩, _⟩ := mergeChainField_some_drop hmf
          have hmk_eq : ch'.messageKeys = ch.messageKeys := by
            unfold mergeChainField at hmf
            cases hml : mergeLengthDelimited (mergeChainKeyField (c.depth - 2)) wt (ch.chainKey.getD emptyChainKey) cur1 <;>
              rw [hml] at hmf
            · simp at hmf
            · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmf; rw [← hmf.1]
          exact hrec ch' cur2 pa' sa' _ _ 3 wt hdk hmf rfl rfl hcur2_le hcur2_drop
            (by rw [hmk_eq, hdrop2, List.length_drop]; omega) hpa' hsa'))
    · have hne3 : tag ≠ 3 := fun h => by subst h; simp at heq3
      wp_steps; rw [htag_tr32]
      wp_branch hne4
      · have hne4' : tag ≠ 4 := fun h => by subst h; simp at hne4
        have ⟨hfp, hfs, hmf_sk⟩ : c.cfP ch tag wt cur1 = E.errP ∧ c.cfS ch tag wt cur1 = E.errS ∧
            mergeChainField c.depth ch tag wt cur1 = (skipUnknownAt (c.depth - 1) tag wt cur1).map (fun r => (ch, r)) := by
          unfold CMCtx.cfP CMCtx.cfS ProtoMergeEnv.chainFieldP ProtoMergeEnv.chainFieldS mergeChainField
          match tag, (by omega : tag ≠ 1), (by omega : tag ≠ 2), hne3, hne4' with
          | 0, _, _, _, _ | _ + 5, _, _, _, _ => exact ⟨rfl, rfl, rfl⟩
        cm_skip_call (c.depth - 1) hwt_tr8 (by rw [← hd1_eq]; clear *- ; bv_solve)
          (cm_z_branch
           cm_apply (hrec ch cur2 paCur saCur E.errP E.errS tag wt hdk
             (by rw [hmf_sk, hsk]; rfl) hfp.symm hfs.symm hcur2_le hcur2_drop
             (by rw [hdrop2, List.length_drop]; omega) (by omega) (by omega)))
          (obtain ⟨hres, hpo, hso⟩ := hcf_none E.errP E.errS (by rw [hmf_sk, hsk]; rfl) hfp.symm hfs.symm
           wp_steps; wp_branch hz <;> first | (exfalso; exact hr0_nz (by simpa using hz)) | skip
           wp_jump; iDestruct (prostDecodeErrLe_of_err0 E.Block 2 r0) with [herr] as herr; dsimp only [ptsToU64]
           cm_apply (cm_exit_err_17 c 0 r0 ch (paCur - E.err72P) (saCur - E.err72S) hres (by omega) (by omega) (by omega)))
      · have ht4 := tag_eq_of_not_ne32 htag29 (by decide) hne4; subst ht4; rw [hwt_bv64]
        cm_apply (cm_tag4_38 c targetRem wt d1 d2 ch cur1 paCur saCur hd2_eq hcur1_le hcur1_drop
          (by omega) (by omega) (by omega)
          (fun hn => by obtain ⟨hr, hp, hs⟩ := hcf_none _ _ hn rfl rfl; exact ⟨hr, by omega, by omega⟩)
          (fun ch' cur2 hmf hcur2_le hcur2_drop pa' sa' hpa' hsa' => by
            have ⟨⟨_, _, hdrop2⟩, _⟩ := mergeChainField_some_drop hmf
            have hmk_len : ch'.messageKeys.length = ch.messageKeys.length + 1 := by
              unfold mergeChainField at hmf
              cases hml : mergeLengthDelimited (mergeMessageKeyField (c.depth - 2)) wt emptyMessageKey cur1 <;>
                rw [hml] at hmf
              · simp at hmf
              · simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hmf; rw [← hmf.1]; simp
            cm_unfold; iStart as [#hctx [hab0 [hch' [hcur2 [hdata hheap]]]]]
            cm_z_branch
            cm_apply (hrec ch' cur2 pa' sa' _ _ 4 wt hdk hmf rfl rfl hcur2_le hcur2_drop
              (by rw [hmk_len, hdrop2, List.length_drop]; omega) hpa' hsa')))
  · have hle2 := tag_le2_of_not_slt htag29 hgt2
    wp_steps; rw [htag_tr32]
    wp_branch heq1
    · have ht1 := tag_eq_of_eq32 htag29 (by decide) heq1; subst ht1
      cm_outer_bytes_arm 1 c.chainPtr hsrk (ch.senderRatchetKey) (fun v => { ch with senderRatchetKey := v }) skip
    · have hne1 : tag ≠ 1 := fun h => by subst h; simp at heq1
      wp_steps; rw [htag_tr32]
      wp_branch hne2
      · exfalso; have hne2' : tag ≠ 2 := fun h => by subst h; simp at hne2
        omega
      · have ht2 := tag_eq_of_not_ne32 htag29 (by decide) hne2; subst ht2
        cm_outer_bytes_arm 2 (c.chainPtr + 24#64) hsrkp (ch.senderRatchetKeyPrivate)
          (fun v => { ch with senderRatchetKeyPrivate := v }) wp_jump

private theorem cm_outer_loop_19 (targetRem : Nat) (d1 d2 : BitVec 64)
    (hd1_eq : d1.truncate 32 = BitVec.ofNat 32 (c.depth - 1))
    (hd2_eq : d2.truncate 32 = BitVec.ofNat 32 (c.depth - 2))
    (htRem_le : targetRem ≤ c.bs.length) :
    ∀ (fuel : Nat) (ch : ProtoChainData) (cur : List (BitVec 8)) (paCur saCur : Nat),
      cur.length < fuel → cur.length ≤ c.bs.length → cur = c.bs.drop (c.bs.length - cur.length) →
      ch.messageKeys.length + cur.length ≤ E.lenCap →
      c.chCostP targetRem fuel ch cur ≤ paCur → c.chCostS targetRem fuel ch cur ≤ saCur →
      c.res = c.chLoop targetRem fuel ch cur →
      c.physOut ≤ paCur - c.chCostP targetRem fuel ch cur → c.slotsOut ≤ saCur - c.chCostS targetRem fuel ch cur →
      c.state c.ab0 ch cur paCur saCur ⊢ c.wp19 targetRem d1 d2 := by
  cm_loop_step_body targetRem (mergeChainField c.depth) (E.chainFieldP c.mode c.depth) (E.chainFieldS c.mode c.depth)
    (intro hmks_cap hpa_in hsa_in hres_eq hpo hso)
    (iStart as [#hctx [hab0 [hch [hcur [hdata hheap]]]]])
    (have hres_n : c.res = none := by rw [hres_eq]; simp [CMCtx.chLoop, decodeSubmessageLoop, hle, hneq]
     simp only [CMCtx.chCostP, CMCtx.chCostS, genLoopCost, hle, hneq, ↓reduceIte] at hpa_in hpo hsa_in hso
     wp_steps; wp_jump; iMod (forget_u64_pair c.slicePtr _ _) with [hs0 hs1] as hsl
     cm_apply (cm_err_15 c 8 _ st paCur saCur hres_n (by decide) (by dsimp only [speTagBaseWord]; decide) (by omega) (by omega)))
    (have hres_s : c.res = some (st, cur) := by rw [hres_eq]; simp [CMCtx.chLoop, decodeSubmessageLoop, heq]
     simp only [CMCtx.chCostP, CMCtx.chCostS, genLoopCost, heq, Nat.le_refl, ↓reduceIte] at hpo hso
     wp_steps; wp_jump; iDestruct (pack_cursor_u64 hbp8 hsl16 hcur_bnd) with [hbp hs0 hs1] as hcur
     cm_apply (cm_exit_ok c st cur paCur saCur hres_s (by omega) (by omega)))
    (have herr_dv : ∀ errPtr, decodeVarint (b0 :: rest) = none →
         c.errState c.ab0 st (ProstDecodeErr0Own E.Block errPtr ∗ E.ErrHeap 0 (paCur - E.err72P) (saCur - E.err72S)) ⊢
         c.wp 17 [.i64 errPtr] := fun errPtr hdv => by
       cm_loop_dv_err_prep targetRem
       have hrn : c.res = none := hres_eq.trans (decodeSubmessageLoop_none_of_dk _ targetRem f hnle hdk)
       dsimp only [CMCtx.chCostP, CMCtx.chCostS] at hpo hso
       rw [genLoopCost_none_of_dk _ _ _ targetRem f hnle hdk] at hpo; rw [genLoopCost_none_of_dk _ _ _ targetRem f hnle hdk] at hso
       cm_unfold; iStart as [#hc [ha [hch' [heb [herr hh]]]]]
       iDestruct (prostDecodeErrLe_of_err0 E.Block 2 errPtr) with [herr] as herr
       cm_apply (cm_exit_err_17 c 0 errPtr st (paCur - E.err72P) (saCur - E.err72S) hrn (by omega) (by omega) (by omega)))
    (have hafter_key := fun key cur1 hdv hcur1_le hcur1_drop => by
       obtain ⟨_, hcur1_lt, _⟩ := decodeVarint_len_drop hdv
       exact cm_outer_field_28 c targetRem f key d1 d2 st (b0 :: rest) cur1 paCur saCur
         hd1_eq hd2_eq hcur1_le hcur1_drop hmks_cap hdv hpa_in hsa_in hnle (fun hn => ⟨hres_eq.trans hn, hpo, hso⟩)
         fun ch' cur2 pa' sa' fP fS tag wt hdk hmf hfP hfS hcur2_le hcur2_drop hmks2 hpa' hsa' => by
           have ⟨⟨_, _, hdrop2⟩, _⟩ := mergeChainField_some_drop hmf
           cm_loop_ih_eqs (mergeChainField c.depth) (E.chainFieldP c.mode c.depth) (E.chainFieldS c.mode c.depth) targetRem hmf
           dsimp only [CMCtx.cfP, CMCtx.cfS] at hfP hfS; rw [← hfP] at hcp; rw [← hfS] at hcs
           exact ih ch' cur2 pa' sa' (by rw [hdrop2, List.length_drop]; omega) hcur2_le hcur2_drop hmks2
             (by dsimp only [CMCtx.chCostP] at hpa_in ⊢; rw [hcp] at hpa_in; omega)
             (by dsimp only [CMCtx.chCostS] at hsa_in ⊢; rw [hcs] at hsa_in; omega)
             (by dsimp only [CMCtx.chLoop] at hres_eq ⊢; rwa [hlp] at hres_eq)
             (by dsimp only [CMCtx.chCostP] at hpo ⊢; rw [hcp] at hpo; omega)
             (by dsimp only [CMCtx.chCostS] at hso ⊢; rw [hcs] at hso; omega))
    (have hslice_sub : (11 ≤ (b0 :: rest).length ∨ ((b0 :: rest).getLast hne).getLsbD 7 = false) →
         (□ ctx ∗ (c.ab0 ∗ c.chain st ∗ c.sliceBuf (b0 :: rest) ∗ ptsTo c.dataPtr c.dq c.bs ∗ E.Heap paCur saCur)) ⊢
         c.wp 24 [.i64 (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1))),
           .i64 (BitVec.ofNat 64 (rest.length + 1)), .i64 c.slicePtr, .i64 c.chainPtr, .i64 c.bufPtrPtr,
           .i64 1#64, .i64 d1, .i64 (BitVec.ofNat 64 targetRem), .i64 d2] := fun hsafe => by
       cm_unfold; iStart as [#hctx [hSlotU [hch [[hbp [hs0 hs1]] [hdata hheap]]]]]
       cm_varint_slice (c.ab 0) 0 128 hafter_key (cm_apply (herr_dv boxPtr hdv)))
    (wp_jump; iMod (forget_sliceRef _ _ _) with [hslRef] as hsl; dsimp only [ptsToU64]; cm_apply (herr_dv r1 hdv))

private theorem cm_entry_after_13 (ch : ProtoChainData) (pa0 sa0 : Nat) (subLen v3' : BitVec 64)
    (cur1 : List (BitVec 8))
    (hmks_cap : ch.messageKeys.length + c.bs.length ≤ E.lenCap)
    (hpa_in : c.cmP .lengthDelimited ch c.bs ≤ pa0) (hsa_in : c.cmS .lengthDelimited ch c.bs ≤ sa0)
    (hres_eq : c.res = mergeChain c.depth .lengthDelimited ch c.bs)
    (hpo : c.physOut ≤ pa0 - c.cmP .lengthDelimited ch c.bs + E.errPushP)
    (hso : c.slotsOut ≤ sa0 - c.cmS .lengthDelimited ch c.bs + E.errPushS)
    (hv3' : v3'.truncate 32 = BitVec.ofNat 32 c.depth)
    (hdv : decodeVarint c.bs = some (subLen, cur1)) (hcur1_le : cur1.length ≤ c.bs.length)
    (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length)) :
    c.state c.ab0 ch cur1 pa0 sa0 ⊢
      c.wp 13 [.i64 c.bufPtrPtr, .i64 subLen, .i64 v3', .i64 c.chainPtr] := by
  have hbs_lt64 := c.hbs_lt64; have hsum := E.err_sum_eq; have hcur1_lt64 : cur1.length < 2 ^ 64 := by omega
  cm_sublen_cs (
    simp only [CMCtx.cmP, CMCtx.cmS, ProtoMergeEnv.chainMergeP, ProtoMergeEnv.chainMergeS, genDelimitedCost,
      beq_self_eq_true, ↓reduceIte, hdv, Nat.not_lt.mpr hge] at hpa_in hsa_in hpo hso
    have hres' : c.res = c.chLoop (cur1.length - subLen.toNat) (cur1.length + 1) ch cur1 := by
      rw [hres_eq]; unfold mergeChain mergeLengthDelimited CMCtx.chLoop; simp [hdv, Nat.not_lt.mpr hge]
    have hd2 := c.hd2
    wp_steps; wp_jump
    rw [bv64_sub_ofNat hcur1_lt64 hge, show BitVec.zeroExtend 64 (1#32 : BitVec 32) = 1#64 from rfl]
    iDestruct (pack_cursor_u64 hbp8' hsl16' hcur1_bnd) with [hbp hs0 hs1] as hcur1
    cm_apply (cm_outer_loop_19 c (cur1.length - subLen.toNat)
      (BitVec.zeroExtend 64 (BitVec.truncate 32 v3' - 1#32))
      (BitVec.zeroExtend 64 (BitVec.truncate 32 v3' - 2#32))
      (sub_depth_tr32 hv3' c.hd32 (by omega)) (sub_depth_tr32 hv3' c.hd32 hd2)
      (by omega) (cur1.length + 1) ch cur1 pa0 sa0 (by omega) hcur1_le hcur1_drop (by omega)
      (by dsimp only [CMCtx.chCostP]; omega) (by dsimp only [CMCtx.chCostS]; omega) hres'
      (by dsimp only [CMCtx.chCostP]; omega) (by dsimp only [CMCtx.chCostS]; omega))
  ) (
    have hres_n : c.res = none := by rw [hres_eq]; unfold mergeChain mergeLengthDelimited; simp [hdv, hlt]
    simp only [CMCtx.cmP, CMCtx.cmS, ProtoMergeEnv.chainMergeP, ProtoMergeEnv.chainMergeS, genDelimitedCost,
      beq_self_eq_true, ↓reduceIte, hdv, hlt, Nat.add_zero] at hpa_in hsa_in hpo hso
    wp_steps; wp_jump; iMod (forget_u64_pair c.slicePtr _ _) with [hs0 hs1] as hsl
    cm_apply (cm_err_15 c 7 _ ch pa0 sa0 hres_n (by decide)
      (by dsimp only [speTagBaseWord]; decide) (by omega) (by omega)))

private theorem cm_entry_0 (wt : WireType) (v0 v3 : BitVec 64) (ch : ProtoChainData) (paCur saCur : Nat)
    (hwt : v0.truncate 8 = BitVec.ofNat 8 wt.toNat) (hv3 : v3.truncate 32 = BitVec.ofNat 32 c.depth)
    (hmks_cap : ch.messageKeys.length + c.bs.length ≤ E.lenCap)
    (hpa_in : c.cmP wt ch c.bs ≤ paCur) (hsa_in : c.cmS wt ch c.bs ≤ saCur)
    (hres_eq : c.res = mergeChain c.depth wt ch c.bs)
    (hpo : c.physOut ≤ paCur - c.cmP wt ch c.bs + E.errPushP)
    (hso : c.slotsOut ≤ saCur - c.cmS wt ch c.bs + E.errPushS) :
    (□ ctx ∗ (c.ab0 ∗ c.chain ch ∗ ProstBufCursorOwn c.bufPtrPtr c.slicePtr c.dataPtr c.bs ∗
      ptsTo c.dataPtr c.dq c.bs ∗ E.Heap paCur saCur)) ⊢
      c.wp 0 [.i64 v0, .i64 c.chainPtr, .i64 c.bufPtrPtr, .i64 v3] := by
  have hbs_lt64 := c.hbs_lt64; have hsum := E.err_sum_eq
  have hwt_and : BitVec.truncate 32 v0 &&& 0xff#32 = BitVec.ofNat 32 wt.toNat := by
    have : wt.toNat < 256 := by cases wt <;> decide
    have h8 : (BitVec.truncate 32 v0 &&& 0xff#32).toNat = (v0.truncate 8).toNat := by
      simp [BitVec.toNat_and, BitVec.toNat_setWidth]
      rw [Nat.and_two_pow_sub_one_eq_mod _ 8, Nat.mod_mod_of_dvd _ (by decide)]
    apply BitVec.eq_of_toNat_eq; rw [h8, hwt, BitVec.toNat_ofNat, BitVec.toNat_ofNat]; omega
  cm_unfold; iStart as [#hctx [hab0 [hch [hcur [hdata hheap]]]]]
  dsimp only [ProstBufCursorOwn, ptsToU64]
  iDestruct hcur as [%hcurP [hbp [hs0 hs1]]]; obtain ⟨hbp8, hsl16, hbnd⟩ := hcurP
  wp_steps; rw [hwt_and]
  wp_branch hne2
  · have hwt_ne := wt_ne_ld_of_ne hne2
    have hres_n : c.res = none := by rw [hres_eq]; unfold mergeChain mergeLengthDelimited; cases wt <;> simp at hwt_ne ⊢
    simp only [CMCtx.cmP, CMCtx.cmS, ProtoMergeEnv.chainMergeP, ProtoMergeEnv.chainMergeS, genDelimitedCost,
      beq_iff_eq, hwt_ne, ↓reduceIte, Nat.add_zero] at hpa_in hsa_in hpo hso
    iMod (forget_u64_pair c.slicePtr _ _) with [hs0 hs1] as hsl
    cm_ab0_wt_err cm_err_16 ch (BitVec.truncate 8 v0) hres_n
  · have hwt2 := wt_eq_ld_of_not_ne hne2; subst hwt2
    have hpa_ve : E.errP ≤ paCur := by simp only [CMCtx.cmP, ProtoMergeEnv.chainMergeP, genDelimitedCost] at hpa_in; omega
    have hsa_ve : E.errS ≤ saCur := by simp only [CMCtx.cmS, ProtoMergeEnv.chainMergeS, genDelimitedCost] at hsa_in; omega
    wp_steps
    wp_branch hlen0
    · have hbs0 : c.bs = [] := List.eq_nil_of_length_eq_zero ((ofNat64_eq_zero_iff hbs_lt64).mp hlen0)
      have hres_n : c.res = none := by rw [hres_eq, hbs0]; rfl
      simp only [CMCtx.cmP, CMCtx.cmS, ProtoMergeEnv.chainMergeP, ProtoMergeEnv.chainMergeS, genDelimitedCost,
        hbs0, beq_self_eq_true, ↓reduceIte, decodeVarint] at hpa_in hsa_in hpo hso
      wp_steps; wp_jump; iMod (forget_u64_pair c.slicePtr _ _) with [hs0 hs1] as hsl
      cm_apply (cm_err_15 c 1 _ ch paCur saCur hres_n (by decide)
        (by dsimp only [speTagBaseWord]; decide) (by omega) (by omega))
    · obtain ⟨b0, rest, hbs_eq⟩ : ∃ b0 rest, c.bs = b0 :: rest := by
        cases h : c.bs with | nil => simp [h] at hlen0 | cons b r => exact ⟨b, r, rfl⟩
      have hne : b0 :: rest ≠ [] := List.cons_ne_nil _ _
      have hcur_le : (b0 :: rest).length ≤ c.bs.length := by rw [hbs_eq]
      have hdrop : b0 :: rest = c.bs.drop (c.bs.length - (b0 :: rest).length) := by simp [hbs_eq]
      have hcur_lt64 : (b0 :: rest).length < 2 ^ 64 := by rw [← hbs_eq]; exact hbs_lt64
      have hptr0 : c.dataPtr = c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1)) := by
        rw [show c.bs.length - (rest.length + 1) = 0 by rw [hbs_eq]; simp]; simp
      have hcur_bnd : (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest).length)).toNat + (b0 :: rest).length ≤ 2 ^ 64 := by
        simp only [List.length_cons, ← hptr0]; rw [← List.length_cons, ← hbs_eq]; exact hbnd
      have hv3_slice : (BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.zeroExtend 64 (BitVec.truncate 32 v3)))).truncate 32 =
          BitVec.ofNat 32 c.depth := by rw [← hv3]; apply BitVec.eq_of_toNat_eq; simp
      have hafter_slice := fun subLen cur1 hdv h1 h2 =>
        cm_entry_after_13 c ch paCur saCur subLen _ cur1 hmks_cap hpa_in hsa_in hres_eq hpo hso
          hv3_slice (by rw [hbs_eq]; exact hdv) h1 h2
      have hafter_fast := fun subLen cur1 hdv h1 h2 =>
        cm_entry_after_13 c ch paCur saCur subLen v3 cur1 hmks_cap hpa_in hsa_in hres_eq hpo hso
          hv3 (by rw [hbs_eq]; exact hdv) h1 h2
      have herr_dv : ∀ errPtr, decodeVarint (b0 :: rest) = none →
          c.errState c.ab0 ch (ProstDecodeErr0Own E.Block errPtr ∗ E.ErrHeap 0 (paCur - E.err72P) (saCur - E.err72S)) ⊢
          c.wp 17 [.i64 errPtr] := fun errPtr hdv => by
        have hdv' : decodeVarint c.bs = none := by rw [hbs_eq]; exact hdv
        have hres_n : c.res = none := by rw [hres_eq]; unfold mergeChain mergeLengthDelimited; simp [hdv']
        simp only [CMCtx.cmP, CMCtx.cmS, ProtoMergeEnv.chainMergeP, ProtoMergeEnv.chainMergeS, genDelimitedCost,
          beq_self_eq_true, ↓reduceIte, hdv', Nat.add_zero] at hpa_in hsa_in hpo hso
        cm_unfold; iStart as [#hc [ha [hch' [heb [herr hh]]]]]
        iDestruct (prostDecodeErrLe_of_err0 E.Block 2 errPtr) with [herr] as herr
        cm_apply (cm_exit_err_17 c 0 errPtr ch (paCur - E.err72P) (saCur - E.err72S) hres_n (by omega) (by omega) (by omega))
      have hslice_sub : (11 ≤ (b0 :: rest).length ∨ ((b0 :: rest).getLast hne).getLsbD 7 = false) →
          (□ ctx ∗ (c.ab0 ∗ c.chain ch ∗ c.sliceBuf (b0 :: rest) ∗ ptsTo c.dataPtr c.dq c.bs ∗ E.Heap paCur saCur)) ⊢
          c.wp 8 [.i64 (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1))),
            .i64 (BitVec.ofNat 64 (rest.length + 1)), .i64 c.slicePtr,
            .i64 (BitVec.zeroExtend 64 (BitVec.truncate 32 v3)), .i64 c.bufPtrPtr, .i64 c.chainPtr] := fun hsafe => by
        cm_unfold; iStart as [#hctx [hSlotU [hch [[hbp [hs0 hs1]] [hdata hheap]]]]]
        cm_varint_slice (c.ab 0) 0 128 hafter_slice (cm_apply (herr_dv boxPtr hdv))
      iDestruct (Entails.of_eq (congrArg (fun p => ptsTo c.slicePtr .full (leBytes64 p)) hptr0)) with [hs0] as hs0
      rw [show BitVec.ofNat 64 c.bs.length = BitVec.ofNat 64 (rest.length + 1) by rw [hbs_eq]; simp]
      simp only [List.length_cons] at hcur_lt64 hcur_bnd
      cm_varint_3path hafter_slice hafter_fast (
        wp_jump; iMod (forget_sliceRef _ _ _) with [hslRef] as hsl; dsimp only [ptsToU64]
        cm_apply (herr_dv r1 hdv))

end CMProofs

public section

/-- Strengthened `Chain::merge` `AbiSpec` retaining the unused outer `mallocPhysCost 128` /
`mallocSlotsCost 128` slack so `P029` `tag = 6` (`sender_chain`) can push `"SessionStructure"`
within `ssMergeFieldPhys = chainMergePhys`. -/
@[expose] def chainMergePlus128Spec {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (wt : WireType) (depth : Nat)
    (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (ch : ProtoChainData) (bs : List (BitVec 8))
    (physAvail slotsAvail : Nat) : AbiSpec where
  stackNeed := 256 + chainMergeSubStack depth m
  pre := (chainMergeSpec m wt depth chainPtr bufPtrPtr slicePtr dataPtr dq ch bs physAvail slotsAvail).pre
  post := fun _ rb' =>
    match mergeChain depth wt ch bs with
    | some (ch', bs') =>
      ∃ₛ pa sa : Nat,
        ⌜rb'.x0 = 0#64 ∧
          (physAvail - chainMergePhys depth wt ch bs) + mallocPhysCost 128 ≤ pa ∧
          (slotsAvail - chainMergeSlots depth wt ch bs) + mallocSlotsCost 128 ≤ sa⌝ ∗
        ProtoChainOwn m.Block chainPtr .full ch' ∗
        ProstBufCursorOwn bufPtrPtr slicePtr
          (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
        ptsTo dataPtr dq bs ∗
        m.Heap pa sa
    | none =>
      ∃ₛ chErr : ProtoChainData, ∃ₛ pa sa : Nat,
        ⌜(physAvail - chainMergePhys depth wt ch bs) + mallocPhysCost 128 ≤ pa ∧
          (slotsAvail - chainMergeSlots depth wt ch bs) + mallocSlotsCost 128 ≤ sa⌝ ∗
        ProtoChainOwn m.Block chainPtr .full chErr ∗
        ptsToU64 bufPtrPtr .full slicePtr ∗
        ptsToUninit slicePtr 16 ∗
        ptsTo dataPtr dq bs ∗
        ProstDecodeErrLeOwn m.Block 2 rb'.x0 ∗
        m.Heap pa sa

#derive_abi_frames chainMergePlus128Spec

/-- Unified `AbiCallOk` for `prost::encoding::message::merge::<Chain, &mut &[u8]>` (`P031`, `634i`)
parameterized by `ProtoMergeEnv` and `ChainCapMode`. -/
theorem chain_merge_unified_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (E : ProtoMergeEnv onExit pl ctx) (mode : ChainCapMode)
    (wt : WireType) (depth : Nat) (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (ch : ProtoChainData) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
    (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr chainMergeAtom.id) ctx
      (uChainMergeSpec E mode wt depth chainPtr bufPtrPtr slicePtr dataPtr dq ch bs physAvail slotsAvail) := by
  by_cases hd2 : 2 ≤ depth
  · have hven : ctx ⊢ AtomVeneersLoaded chainMergeAtom pl :=
      Entails.trans (AtomSep.affine_elim ctx)
        (atomVeneersLoaded_of_noVeneers (fun off => hpl.no_veneers chainMergeAtom.id off))
    let physOut := (physAvail - E.chainMergeP mode depth wt ch bs) + E.errPushP
    let slotsOut := (slotsAvail - E.chainMergeS mode depth wt ch bs) + E.errPushS
    let callSpec : CallSpec :=
      { sig := { argLocs := g4, retLocs := g1, stackNeed := 256 + E.chainSubStack depth }
        pre := fun args =>
          ⌜(CallSpec.a64 args 0).truncate 8 = BitVec.ofNat 8 wt.toNat ∧
            CallSpec.a64 args 1 = chainPtr ∧ CallSpec.a64 args 2 = bufPtrPtr ∧
            (CallSpec.a64 args 3).truncate 32 = BitVec.ofNat 32 depth ∧
            2 ≤ depth ∧ depth < 2 ^ 32 ∧
            bs.length ≤ E.lenCap ∧ ch.messageKeys.length + bs.length ≤ E.lenCap ∧
            E.chainMergeP mode depth wt ch bs ≤ physAvail ∧ E.chainMergeS mode depth wt ch bs ≤ slotsAvail⌝ ∗
          ProtoChainModeOwn mode E.Block chainPtr .full ch ∗
          ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗
          ptsTo dataPtr dq bs ∗
          E.Heap physAvail slotsAvail
        post := fun _ rets =>
          match mergeChain depth wt ch bs with
          | some (ch', bs') =>
            ⌜CallSpec.a64 rets 0 = 0#64⌝ ∗ ProtoChainModeOwn mode E.Block chainPtr .full ch' ∗
            ProstBufCursorOwn bufPtrPtr slicePtr
              (dataPtr + BitVec.ofNat 64 (bs.length - bs'.length)) bs' ∗
            ptsTo dataPtr dq bs ∗ E.Heap physOut slotsOut
          | none =>
            ∃ₛ chErr : ProtoChainData, ProtoChainOwn E.Block chainPtr .full chErr ∗
              ptsToU64 bufPtrPtr .full slicePtr ∗ ptsToUninit slicePtr 16 ∗ ptsTo dataPtr dq bs ∗
              ProstDecodeErrLeOwn E.Block 2 (CallSpec.a64 rets 0) ∗ E.ErrHeap 1 physOut slotsOut }
    have hfn : ctx ⊢ FnSpecAt onExit (pl.atomAddr chainMergeAtom.id) callSpec := by
      refine VDec.V2.liftFn_sound_decompiled_withMaxCalleeStack
        chainMergeAtom chainMergeMachCFG chainMergeHints chainMergeIR
        callSpec (E.chainSubStack depth) hcode hven chainMerge_decompiled ?_
        (hstack := rfl) (hnoGot := p031_noGot) (hentry0 := p031_entry0)
        (hnonnull := FrameLayout.allAllocasNonNull_withMaxCalleeStack_of_zero _ _ (by decide))
        (hchkShape := p031_chkShape) (hstrong := by decide +kernel)
      v2_start as [#hctx [hpre habM]]
      dsimp only [callSpec, CallSpec.a64, CallSpec.listGetD, AbiVal.as64, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, List.map]
      have hab0 : (allocaBase 0).toNat + 152 ≤ Arm64.USER_VA_LIMIT := (hab 0 152 rfl).2
      iDestruct hpre as [%hpre [hch [hcur [hdata hheap]]]]
      iDestruct (cursor_peek_bnd bufPtrPtr slicePtr dataPtr bs) with [hcur] as [%hbnd hcur]
      obtain ⟨hwt, ha1, ha2, ha3, _, hd32, hbs_ecap, hmks_cap, hpa_in, hsa_in⟩ := hpre
      have hbs_cap : bs.length ≤ PROTO_LEN_CAP := Nat.le_trans hbs_ecap E.lenCap_le
      subst a1 a2
      let c : CMCtx E :=
        { ab := allocaBase, hab := hab0, mode, depth, hd2, hd32, chainPtr, bufPtrPtr, slicePtr, dataPtr,
          dq, bs, hbs_cap, hbnd, res := mergeChain depth wt ch bs, physOut, slotsOut, hpl, hrt }
      iApply (cm_entry_0 c wt a0 a3 ch physAvail slotsAvail hwt ha3 hmks_cap
        hpa_in hsa_in rfl (Nat.le_refl _) (Nat.le_refl _))
      dsimp only [CMCtx.state, CMCtx.ab0]; iFrame
    refine abiCallOk_of_fnSpecAt_conseq (Nat.le_refl _) ?_ ?_ hfn
    · intro rb; dsimp only [callSpec, uChainMergeSpec, CallSig.readArgs,
        CallSpec.a64, CallSpec.listGetD, AbiVal.as64, g4, List.map, RegLoc.read, AtomSep.ABI.V2.readGpr8]
      exact Entails.rfl
    · intro _ rb' _hcs; dsimp only [callSpec, uChainMergeSpec, CallSig.readRets,
        CallSpec.a64, CallSpec.listGetD, AbiVal.as64, g1, List.map, RegLoc.read, AtomSep.ABI.V2.readGpr8, physOut, slotsOut]
      exact Entails.rfl
  · apply AbiCallOk.of_exact_stack; intro rb _; dsimp only [uChainMergeSpec]
    refine Reaches.mono_pre (by sep_perm :
      _ ⊢ ⌜rb.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧ rb.x1 = chainPtr ∧ rb.x2 = bufPtrPtr ∧
        rb.x3.truncate 32 = BitVec.ofNat 32 depth ∧ 2 ≤ depth ∧ depth < 2 ^ 32 ∧
        bs.length ≤ E.lenCap ∧ ch.messageKeys.length + bs.length ≤ E.lenCap ∧
        E.chainMergeP mode depth wt ch bs ≤ physAvail ∧ E.chainMergeS mode depth wt ch bs ≤ slotsAvail⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (256 + E.chainSubStack depth) ∗
        ProtoChainModeOwn mode E.Block chainPtr .full ch ∗
        ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗ ptsTo dataPtr dq bs ∗ E.Heap physAvail slotsAvail)) ?_
    exact Reaches.pure_left fun h => absurd h.2.2.2.2.1 hd2

section ChainMergeExports
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
  (wt : WireType) (depth : Nat) (chainPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
  (dq : Dfrac) (ch : ProtoChainData) (bs : List (BitVec 8)) (physAvail slotsAvail : Nat)
  (hpl : ProtocolPlacementCore pl) (hcode : ctx ⊢ CodeAtomLoaded chainMergeAtom pl)
  (halloc : ctx ⊢ ProtocolAllocDropCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
  (hext : ProtocolMergeExtDeps onExit pl ctx m)
include hpl hcode halloc hrt hm hext

theorem chain_merge_plus128_ok :
    AbiCallOk onExit (pl.atomAddr chainMergeAtom.id) ctx
      (chainMergePlus128Spec m wt depth chainPtr bufPtrPtr slicePtr dataPtr dq ch bs physAvail slotsAvail) := by
  let E := ProtoMergeEnv.ofMallocng m hext hpl halloc hrt hm
  have hP := ofMallocng_chainMergeP_eq m hext hpl halloc hrt hm .any depth wt ch bs
  have hS := ofMallocng_chainMergeS_eq m hext hpl halloc hrt hm .any depth wt ch bs
  have hStk := E.chainSubStack_eq_of_stacks m depth rfl rfl rfl
  refine AbiCallOk.conseq
    (spec := uChainMergeSpec E .any wt depth chainPtr bufPtrPtr slicePtr dataPtr dq ch bs physAvail slotsAvail)
    (by dsimp only [uChainMergeSpec, chainMergePlus128Spec]; omega) (fun rb => ?_) (fun _ rb' => ?_)
    (chain_merge_unified_ok E .any wt depth chainPtr bufPtrPtr slicePtr dataPtr dq ch bs physAvail slotsAvail hpl hcode hrt)
  · dsimp only [chainMergePlus128Spec, chainMergeSpec, uChainMergeSpec, E]; rw [hP, hS]; exact Entails.rfl
  · dsimp only [uChainMergeSpec, chainMergePlus128Spec, E]; rw [hP, hS]
    cases mergeChain depth wt ch bs with
    | some p =>
      rcases p with ⟨ch', bs'⟩; dsimp only [ProtoMergeEnv.ofMallocng, ProtoChainModeOwn]
      iStart as [%hr0 rest]
      iExists ((physAvail - chainMergePhys depth wt ch bs) + mallocPhysCost 128),
        ((slotsAvail - chainMergeSlots depth wt ch bs) + mallocSlotsCost 128)
      iSplit; · exact ⟨hr0, Nat.le_refl _, Nat.le_refl _⟩
      iExact rest
    | none =>
      dsimp only [ProtoMergeEnv.ofMallocng]
      iStart as ⟨%chErr, hch, hbp, hsl, hdata, herr, ⟨%pa, %sa, %hp, hheap⟩⟩
      iExists chErr, pa, sa; iSplit; · exact hp
      iFrame

/-- Top-level `AbiCallOk` for `prost::encoding::message::merge::<Chain, &mut &[u8]>` (`P031`, `634i`). -/
theorem chain_merge_atom_ok :
    AbiCallOk onExit (pl.atomAddr chainMergeAtom.id) ctx
      (chainMergeSpec m wt depth chainPtr bufPtrPtr slicePtr dataPtr dq ch bs physAvail slotsAvail) := by
  refine AbiCallOk.conseq
    (spec := chainMergePlus128Spec m wt depth chainPtr bufPtrPtr slicePtr dataPtr dq ch bs physAvail slotsAvail)
    (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
    (chain_merge_plus128_ok m wt depth chainPtr bufPtrPtr slicePtr dataPtr dq ch bs physAvail slotsAvail hpl hcode halloc hrt hm hext)
  dsimp only [chainMergePlus128Spec, chainMergeSpec]
  cases mergeChain depth wt ch bs with
  | some _ =>
    exact sepExists_mono fun _ => sepExists_mono fun _ =>
      pure_sepConj_elim_left fun ⟨hr0, hp, hs⟩ => pure_sepConj_intro_left ⟨hr0, by omega, by omega⟩ Entails.rfl
  | none =>
    exact sepExists_mono fun _ => sepExists_mono fun _ => sepExists_mono fun _ =>
      pure_sepConj_elim_left fun ⟨hp, hs⟩ => pure_sepConj_intro_left ⟨by omega, by omega⟩ Entails.rfl

end ChainMergeExports

end

end LibsignalBinary.Proofs.Protocol.SessionMerge3
