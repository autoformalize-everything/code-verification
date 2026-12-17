/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord6a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord6d -- proof-setup: allow-public-import
import ProofLib.IPM
import ProofLib.VDec.V2
import ProofLib.VDec.Lift.AbiBridge
import GeneratedLean.VDec.SessionRecordDeserDecomp
import VerifiedLibraries.MuslRust
import LibsignalBinary.Proofs.Runtime.Defs
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMutators1
import LibsignalBinary.Proofs.Protocol.SessionMerge1
import LibsignalBinary.Proofs.Protocol.SessionMerge2a
import LibsignalBinary.Proofs.Protocol.SessionMerge3a
import LibsignalBinary.Proofs.Protocol.SessionMerge3b
import LibsignalBinary.Proofs.Protocol.SessionMerge3e
import LibsignalBinary.Proofs.Protocol.SessionRecord2
import LibsignalBinary.Proofs.Protocol.SessionRecord2b
import LibsignalBinary.Proofs.Protocol.SessionRecord2c
import LibsignalBinary.Proofs.Protocol.SessionRecord4a
import LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs
import LibsignalBinary.Proofs.Protocol.VDecV2Base
import LibsignalBinary.Proofs.Protocol.ProtoVDecCommon
import GeneratedLean.ProtocolAtoms

/-!
# `SessionRecord::deserialize` Top-Level Proofs (`P055`, `Protocol.SessionRecord6`)

Completes the `0-sorry` proof of `SessionRecord::deserialize` (`P055`, `378` insns) via
`ProofLib.VDec.V2` (`GeneratedLean.VDec.SessionRecordDeserDecomp`):
- `session_record_deserialize_unified_atom_ok`: parameterized over any `RecordDeserEnv`;
- `session_record_deserialize_gen_atom_ok` & `session_record_deserialize_gen_sym_ok`:
  parameterized over `RecordDeserCodecs`;
- `session_record_deserialize_atom_ok` & `session_record_deserialize_sym_ok`:
  stateless specialization for `ProtocolSessionRecordCodecs` with `AbiSpec` `100%` `rfl`-identical
  to `Cli.StoresSpecs.sessionRecordDeserializeSpec`
for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Protocol.SessionRecord6

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiSpec AbiCallOk Dfrac StackBelow SepProp SepPersistent Entails Reaches
  regsOwn emp ptsTo ptsToU64 ptsToUninit
  ptsTo_append ptsToUninit_add
  pure_sepConj_intro_left sepExists_intro sepConj_assoc emp_sepConj sepConj_emp
  sepConj_mono_left pers_eq_self
)
open AtomSep.ABI.V2 (
  AbiVal CallSig CallSpec RegLoc AtomVeneersLoaded atomVeneersLoaded_of_noVeneers
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint decodeKey mergeBytes)
open LibsignalBinary.Proofs.Runtime.Defs (rawVecGrowOne24Cap)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolSessionCoreCtx ProtocolMergedRoCtx
)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord ProstKindNonOwning ProstStackEntry
  RustVecU8Own RustVecU8SliceOwn RustVecVecU8Own
  ProtoSessionData SessionStructureOwn OptSessionStructureOwn SessionRecordRawOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  prostDecodeErrorFromCallSpec prostDecodeErrorPushCallSpec
  prostPushPhysAfter prostPushSlotsAfter
)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  freeBlockNoRefundSpec dropGlueSessionStructureSpec dropGlueDecodeErrorBoxSpec
  drop_glue_session_structure_atom_ok drop_glue_decode_error_box_atom_ok
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (
  pure_eq_emp pack_rustVecU8Src ptsToU64_pair_eq memcpy_in_rt ofNat64_toNat
)
open LibsignalBinary.Proofs.Protocol.SessionMutators1 (dealloc_no_refund_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (
  PROTO_LEN_CAP emptySessionData decodeSubmessageLoop mergeLengthDelimited
  mergeSessionStructureField skipUnknownAt
  varintErrPhys varintErrSlots bytesFieldPhys bytesFieldSlots
  ssMergeFieldPhys ssMergeFieldSlots
  mergeBytes_some_drop skipField_some_drop mergeLengthDelimited_some_drop
)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (
  ProstDecodeErrLeOwn ssMaxVecLen mergeSessionStructureField_some_drop
  decodeVarint_fast1 prostDecodeErrLe_of_err0 prostDecodeErrLe_peek_nz
  prostDecodeErrLe_to_box4 prostPushBudget_of_errLe prostKindNonOwning_of_word
  ptsTo_split_at_drop drop_chain
)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (
  chainMergeSubStack ofNat64_eq_zero_iff
  prostDecodeErrLe_of_inner0 prostDecodeErrLe_after_push
  decodeKey_none_of_hi32 decodeKey_none_of_wt_ge6 decodeKey_none_of_tag0 decodeKey_some_of_valid
)
open LibsignalBinary.Proofs.Protocol.SessionMerge3a (decodeVarint_len_drop)
open LibsignalBinary.Proofs.Protocol.SessionMerge3b (proto_cap_lt64)
open LibsignalBinary.Proofs.Protocol.SessionMerge3e (pack_empty_vec_u8)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (
  FILE_CAP sessionRecordDeserializeSym sessionRecordDeserializeAtom
  SessionRecordDeserResultOwn sessDec mergeRecordField
  grow24Phys grow24Slots recordFieldPhys recordFieldSlots
  recordDecodePhys recordDecodeSlots ProtocolSessionRecordCodecs
  reloc_sessionRecordRaw rustVecU8SliceOwn_append
)
open LibsignalBinary.Proofs.Protocol.SessionRecord2 (mul24_shl_eq)
open LibsignalBinary.Proofs.Protocol.SessionRecord2b (vecU8Slice_to_raw vecU8Slice_of_raw)
open LibsignalBinary.Proofs.Protocol.SessionRecord2c (
  SessionTail320Own reloc_sessionTail320 sessionStructure_eq_head_tail320
)
open LibsignalBinary.Proofs.Protocol.SessionRecord4a (pack_empty_session_structure)
open LibsignalBinary.Proofs.Protocol.SessionRecord6a (
  sessionRecordDeserializeSpec sessDeserSubStack sessDeserStackNeed sessDeserSubStack_bounds
  RecordDeserCodecs recordFieldGenPhys recordFieldGenSlots recordDecodeGenPhys recordDecodeGenSlots
  cst16_off250_extract cst16_off250_le128 cst16_off260_extract cst16_off260_le128
  pack_deser_err_result
)
open LibsignalBinary.Proofs.Protocol.SessionRecord6d (
  grow24_file_cap_bounds uSsMergeField99Spec uGrow24FreshSpec uGrow24ReallocSpec
  RecordDeserEnv ofCodecs_Heap ofCodecs_floorP ofCodecs_floorS
  ofCodecs_recordDecodeP_eq ofCodecs_recordDecodeS_eq
)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs (
  uSubDecodeVarintSliceSpec uSubDecodeVarintSlowSpec uSubBytesMergeSpec uSubSkipFieldSpec
  genLoopCost genDelimitedCost
)
open LibsignalBinary.Generated.Protocol (
  cst16_off250Atom cst16_off250AtomId cst16_off260Atom cst16_off260AtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_181AtomId
)
open LibsignalBinary.Proofs.Protocol.VDecV2Base (g0 g1 g2 g3 g4 g5 gs2 v2Cfg)
open LibsignalBinary.Proofs.Protocol.ProtoVDecCommon (
  ab0_bound ab0_off_bound u_split u_join vec_uninit_join forget_vec_buf
  forget_ptsTo forget_u64 forget_u64_pair forget_sliceRef forget_cursor forget_vec_hdr
  ptsTo_join_u64 pack_kind_wt ptsToU64_lo_split ptsTo_u128_eq_pair64 ipm_grab unpack_vec_u8
  ptsTo_focus_cur_head ptsTo_focus_cur_last sext8_zext32_bit31_eq
  cur_tail_bound cursor_sub_len_eq ofNat64_add_one_ne_zero
  bv64_le_of_ls bv64_gt_of_not_ls bv64_eq_of_eq bv64_eq_of_not_ne bv64_lt_of_cc bv64_ge_of_not_cc bv64_sub_ofNat
  tag_eq_of_eq32 tag_eq_of_not_ne32
  decodeSubmessageLoop_none_of_dk genLoopCost_none_of_dk
  decodeSubmessageLoop_step_eq genLoopCost_step_eq genLoopCost_err_le
)
open VDec.IR (AllocaId AllocaBaseBoundsMod16Ok Val allocasUninit)
open VDec.Lift (FrameLayout)
open VDec.V2 (wpBlock)
open GeneratedLean.VDec.SessionRecordDeserDecomp (
  sessionRecordDeserMachCFG sessionRecordDeserHints sessionRecordDeserIR
  sessionRecordDeser_decompiled
)

attribute [local irreducible] sessDeserSubStack chainMergeSubStack

/-! ## 1. `P055` Call Setup, `Mod16` Lift Bridge, Helpers, & Shared Context -/

private abbrev p055Cfg (pl : LinkPlacement) (mcs : Nat) : VDec.V2.CallCfg :=
  v2Cfg pl sessionRecordDeserMachCFG sessionRecordDeserHints mcs .sysv

set_option hygiene false in
local macro "v2_call_c" mcs:term:max sym:num aLocs:ident rLocs:ident abi:term:max hok:term:max
    " stack " hst:tactic : tactic => `(tactic|
  v2_call_abi sessionRecordDeserMachCFG sessionRecordDeserHints $mcs $sym $aLocs $rLocs $abi $hok stack $hst)

private theorem p055_off_1776 : BitVec.ofNat 64 (1808 + 18446744073709551584) = 1776#64 := rfl
private theorem p055_off_1784 : BitVec.ofNat 64 (1808 + 18446744073709551592) = 1784#64 := rfl
private theorem p055_off_1792 : BitVec.ofNat 64 (1808 + 18446744073709551600) = 1792#64 := rfl
private theorem p055_off_1800 : BitVec.ofNat 64 (1808 + 18446744073709551608) = 1800#64 := rfl
private theorem p055_off_1032 : BitVec.ofNat 64 (1024 + 8) = 1032#64 := rfl

local macro "wp_steps_off_once" : tactic => `(tactic| (
  (try rw [p055_off_1776]); (try rw [p055_off_1784]); (try rw [p055_off_1792])
  (try rw [p055_off_1800]); (try rw [p055_off_1032]); wp_steps))

local macro "wp_steps_off" : tactic => `(tactic| (wp_steps; wp_steps_off_once; wp_steps_off_once))

set_option hygiene false in
local macro "p055_memcpy" hpl:term:max hrt:term:max bs:ident hlen:term:max dst:term:max src:term:max
    hdst:term:max hsrc:term:max hd:ident hs:ident : tactic => `(tactic| (
  v2_call_c (sessDeserSubStack m) 5 g3 g1 (memcpyUninitSpec .full $bs) (memcpy_in_rt .full $bs $hpl $hrt)
    stack (exact Nat.zero_le _)
  dsimp only [memcpyUninitSpec]
  iSplitL [$hd $hs]
  · iSplit; · exact ⟨by change ($bs).length = _; exact $hlen, $hdst, $hsrc⟩
    change AtomSep.IPM.EnvsEntails _ _ (ptsToUninit $dst _ ∗ ptsTo $src .full $bs)
    iFrame
  iIntros %_rmc [$hd:ident [$hs:ident %_hmc]]))

set_option hygiene false in
local macro "p055_free_block" ptr:term:max sz:term:max pa:term:max sa:term:max hne:term:max
    hu:ident hblk:ident : tactic => `(tactic| (
  v2_call_c (sessDeserSubStack m) 1 g3 g0 (freeBlockNoRefundSpec m.Heap m.Block $ptr $sz $pa $sa m.freeStackNeed)
    (dealloc_no_refund_in_runtime_ctx m $ptr $sz $pa $sa c.hpl c.hrt c.hm)
    stack (dsimp only [freeBlockNoRefundSpec]; exact stk_free m)
  dsimp only [freeBlockNoRefundSpec]
  iSplitL [$hu $hblk hheap]
  · iSplit; · exact ⟨rfl, $hne⟩
    iFrame
  iIntros hheap))

set_option hygiene false in
local macro "p055_call_err_from" kb:term:max pa:term:max sa:term:max hb48:term:max hlen48:term:max : tactic => `(tactic| (
  v2_call_c (sessDeserSubStack m) 4 g1 g1
    (prostDecodeErrorFromCallSpec m.Heap m.Block (c.ab 0 + 1408#64) .full $kb $pa $sa (32 + m.mallocStackNeed))
    (R.hext_m.prost_err_from_ok (c.ab 0 + 1408#64) .full $kb $pa $sa)
    stack (dsimp only [prostDecodeErrorFromCallSpec]; exact stk_from m)
  dsimp only [prostDecodeErrorFromCallSpec]
  iSplitL [h48 hheap]
  · iSplit; · exact ⟨rfl, $hb48, $hlen48, by omega, by omega⟩
    iFrame
  iIntros %errBox [h48 [herr hheap]]))

/-- Specialized VDec V2 lift for `P055` preserving `(ab 0).toNat % 16 = 0` (`AllocaBaseBoundsMod16Ok`)
    required by `RawVec::grow_one` (`uGrow24FreshSpec` / `uGrow24ReallocSpec`). -/
private theorem p055_lift_v2_mod16 {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sretPtr slicePtr : BitVec 64) (len : Nat) (purePre : Prop) (preBody postBody : SepProp)
    (hpl : ProtocolPlacementCore pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hok : ∀ (ab : AllocaId → BitVec 64), AllocaBaseBoundsMod16Ok [1808] [0] ab → purePre →
      (□ ctx ∗ (preBody ∗ ptsToUninit (ab 0) 1808)) ⊢
        wpBlock onExit (p055Cfg pl (sessDeserSubStack m)) sessionRecordDeserIR ab
          (fun _ => postBody ∗ ptsToUninit (ab 0) 1808)
          0 [.i64 sretPtr, .i64 slicePtr, .i64 (BitVec.ofNat 64 len)] (fun _ => postBody)) :
    AbiCallOk onExit (pl.atomAddr sessionRecordDeserializeAtom.id) ctx
      { stackNeed := sessDeserStackNeed m
        pre := fun rb => ⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 len ∧ purePre⌝ ∗ preBody
        post := fun _ _ => postBody } := by
  have hcode : ctx ⊢ CodeAtomLoaded sessionRecordDeserializeAtom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded sessionRecordDeserializeAtom pl :=
    Entails.trans (AtomSep.affine_elim ctx)
      (atomVeneersLoaded_of_noVeneers (fun off => hpl.no_veneers sessionRecordDeserializeAtom.id off))
  have hnoGot : sessionRecordDeserMachCFG.gotTargets = [] := by decide +kernel
  have hentry0 : sessionRecordDeserMachCFG.entryOff = 0 := by decide +kernel
  have hchkShape : VDec.V2.checkFnCallSpecShape sessionRecordDeserMachCFG sessionRecordDeserHints
      sessionRecordDeserIR gs2 g0 = true := by decide +kernel
  have hnonnull := FrameLayout.allAllocasNonNull_withMaxCalleeStack sessionRecordDeserHints.layout
    (mcs := sessDeserSubStack m) (by have := (sessDeserSubStack_bounds m).2.1; omega)
  unfold VDec.V2.checkFnCallSpecShape at hchkShape
  simp only [Bool.and_eq_true, beq_iff_eq] at hchkShape
  rcases hchkShape with ⟨⟨⟨⟨hall64, _⟩, _⟩, _⟩, hentry⟩
  cases hentryBin : sessionRecordDeserHints.blockIns[sessionRecordDeserMachCFG.entry]? with
  | none => simp [hentryBin] at hentry
  | some entryBin =>
    simp only [hentryBin, beq_iff_eq] at hentry
    let mcs := sessDeserSubStack m
    let hints' : VDec.Lift.FnHints :=
      { sessionRecordDeserHints with layout := { sessionRecordDeserHints.layout with maxCalleeStack := mcs } }
    let cfg := p055Cfg pl mcs
    let callees := VDec.V2.v2CalleeEnv onExit cfg
    let irSpec : BitVec 64 → VDec.IR.IRCallSpec := fun _ =>
      { pre := fun args => ⌜args = [.i64 sretPtr, .i64 slicePtr, .i64 (BitVec.ofNat 64 len)] ∧ purePre⌝ ∗ ctx ∗ preBody
        post := fun _ rv => if cfg.validRets rv then postBody else ∃ₛ R : SepProp, R }
    let bridgeAbi : AbiSpec :=
      { stackNeed := sessDeserStackNeed m
        pre := fun rb => ctx ∗ (⌜rb.x8 = sretPtr ∧ rb.x0 = slicePtr ∧ rb.x1 = BitVec.ofNat 64 len ∧ purePre⌝ ∗ preBody)
        post := fun _ _ => postBody }
    have hbridge : VDec.Lift.FnAbiBridgeSp hints' entryBin irSpec bridgeAbi .sysv := by
      refine { stackEq := by simp [bridgeAbi, hints', sessionRecordDeserHints, mcs]; exact (sessDeserSubStack_bounds m).1.symm,
               pre_ok := ?_, post_ok := ?_ }
      · intro rb0; dsimp only [bridgeAbi, irSpec]; iStart as [hctx [%hpure hpre]]
        obtain ⟨hx8, hx0, hx1, hp⟩ := hpure
        iExists [.i64 sretPtr, .i64 slicePtr, .i64 (BitVec.ofNat 64 len)]
        iSplit; · rw [← hentry, ← hx8, ← hx0, ← hx1]; exact ⟨rfl, rfl, rfl, trivial⟩
        iSplit; · exact ⟨rfl, hp⟩
        iFrame
      · intro _ _ _ retVals _ _ hret
        rcases retVals with _ | _; swap; · exact False.elim hret
        dsimp only [irSpec, bridgeAbi]; rw [show cfg.validRets [] = true from rfl]
        simp only [↓reduceIte]; exact Entails.rfl
    have hirOk : ∀ sp0 : BitVec 64,
        VDec.IR.IRFnOkWith (AllocaBaseBoundsMod16Ok [1808] [0]) sessionRecordDeserIR callees (irSpec sp0) := by
      intro _ ab args hab; simp only [irSpec, VDec.IR.IRReaches, sepConj_assoc]
      refine VDec.IR.IRReaches.pure_left fun ⟨hargs, hp⟩ => ?_; subst hargs
      have hir := VDec.V2.wpBlock_sound (hok ab hab hp)
      rw [show sessionRecordDeserIR.allocas.isEmpty = false from rfl] at hir
      have hall_eq : allocasUninit ab sessionRecordDeserIR.allocas 0 = ptsToUninit (ab 0) 1808 := by
        simp [allocasUninit, sessionRecordDeserIR, sepConj_emp]
      refine VDec.IR.IRReaches.conseq (Entails.of_eq (by rw [hall_eq, pers_eq_self ctx]))
        (VDec.IR.IRReaches.mono_posts (fun rv => ?_) (fun _ => Entails.rfl) hir)
      rw [hall_eq]; cases cfg.validRets rv
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact sepConj_mono_left _ (sepExists_intro (fun R : SepProp => R) postBody)
      · simp only [↓reduceIte]; exact Entails.rfl
    have habi := VDec.Lift.liftFnAtom_sound_tail_gotAt_sp_on (fun _ => AllocaBaseBoundsMod16Ok [1808] [0])
      sessionRecordDeserializeAtom sessionRecordDeserMachCFG hints' sessionRecordDeserIR
      (fun _ => callees) irSpec bridgeAbi entryBin hcode
      (fun _ ht => by rw [hnoGot] at ht; cases ht)
      (VDec.Lift.checkFnDecompiledGotAt_withMaxCalleeStack mcs
        (VDec.V2.checkFnDecompiledGotAt_of_checkFnDecompiled sessionRecordDeser_decompiled hentry0))
      hall64 hentryBin
      (VDec.V2.v2CalleeEnv_calleeAbiEnvTailSpOn hven
        (VDec.V2.allSigsStrong_ok (by decide +kernel : VDec.V2.allSigsStrong sessionRecordDeserMachCFG.symSigs = true)))
      hbridge
      (fun sp0 hv hc hs hva =>
        ⟨fun i sz hi => ⟨(VDec.Lift.allocaBaseOf_nonNull hv hnonnull hc hi).2, hva i sz hi⟩,
          VDec.Lift.allocaBaseOf_mod16 hv (by omega) hs⟩)
      hirOk (fun _ => VDec.V2.v2CalleeEnv_calleeAddrOk)
    rw [hentry0, BitVec.add_zero] at habi; rw [AbiCallOk.def_iff] at habi ⊢
    intro rb cap hsp hcap
    refine Reaches.mono_pre ?_ (habi rb cap hsp hcap)
    refine Entails.trans (sepConj_mono_left _ (by iStart as #hc; iSplitL [] <;> iExact #hc : ctx ⊢ ctx ∗ ctx)) ?_
    simp only [bridgeAbi]; sep_perm

private theorem bv64_add_off_le {p : BitVec 64} {off len tot : Nat}
    (hp : p.toNat + tot ≤ 2 ^ 64) (h : off + len ≤ tot) :
    (p + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := by
  by_cases h0 : len = 0
  · subst h0; have := (p + BitVec.ofNat 64 off).isLt; omega
  · have := p.isLt
    rw [BitVec.toNat_add, ofNat64_toNat (by omega), Nat.mod_eq_of_lt (by omega)]; omega

private theorem p055_ab0_off_bound {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsMod16Ok [1808] [0] ab) {off len : Nat} (hle : off + len ≤ 1808) :
    (ab 0 + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 :=
  ab0_off_bound (hab.toBoundsOk 0 1808 rfl).2 hle

private theorem p055_ab0_1040_props {ab : AllocaId → BitVec 64}
    (hab : AllocaBaseBoundsMod16Ok [1808] [0] ab) :
    ab 0 + 1040#64 ≠ 0#64 ∧ (ab 0 + 1040#64).toNat % 8 = 0 ∧
    (ab 0 + 1040#64).toNat + 16 ≤ 2 ^ 64 ∧ (ab 0 + 1040#64).toNat + 24 ≤ 2 ^ 64 ∧
    (ab 0 + 1040#64).toNat + 368 ≤ 2 ^ 64 := by
  have h1808 := ab0_bound (hab.toBoundsOk 0 1808 rfl).2
  have hmod : (ab 0).toNat % 16 = 0 := hab.toMod16Ok.mod16 (i := 0) (off := 0) rfl
  have hva : Arm64.USER_VA_LIMIT < 2 ^ 64 := by decide
  have hbd := (hab.toBoundsOk 0 1808 rfl).2
  have hadd : (ab 0 + 1040#64).toNat = (ab 0).toNat + 1040 := by
    rw [BitVec.toNat_add, show (1040#64 : BitVec 64).toNat = 1040 from rfl, Nat.mod_eq_of_lt (by omega)]
  exact ⟨fun hz => by have := congrArg BitVec.toNat hz; rw [hadd] at this; simp at this,
    by omega, by omega, by omega, by omega⟩

private theorem cst250_bytes_eq :
    cst16_off250Atom.bytes = leBytes128 (word128OfBytesLE cst16_off250Atom.bytes 0) := by decide
private theorem cst260_bytes_eq :
    cst16_off260Atom.bytes = leBytes128 (word128OfBytesLE cst16_off260Atom.bytes 0) := by decide

private theorem ptsTo_u128_cst250_eq_pair64 (p : BitVec 64) :
    ptsTo p .full (leBytes128 (word128OfBytesLE cst16_off250Atom.bytes 0)) =
      (ptsTo p .full (leBytes64 0#64) ∗ ptsTo (p + 8#64) .full (leBytes64 vecNoneNicheWord)) := by
  rw [cst16_off250_le128, ← ptsToU64_pair_eq]; rfl

private theorem p055_pack_cursor {ab0 dataPtr : BitVec 64} {cur : List (BitVec 8)}
    (h1776 : (ab0 + 1776#64).toNat + 8 ≤ 2 ^ 64) (h1024 : (ab0 + 1024#64).toNat + 16 ≤ 2 ^ 64)
    (hbnd : dataPtr.toNat + cur.length ≤ 2 ^ 64) :
    (ptsTo (ab0 + 1776#64) .full (leBytes64 (ab0 + 1024#64)) ∗
     ptsTo (ab0 + 1024#64) .full (leBytes64 dataPtr) ∗
     ptsTo (ab0 + 1032#64) .full (leBytes64 (BitVec.ofNat 64 cur.length))) ⊢
    ProstBufCursorOwn (ab0 + 1776#64) (ab0 + 1024#64) dataPtr cur := by
  dsimp only [ProstBufCursorOwn, ptsToU64]
  rw [show (ab0 + 1024#64) + 8#64 = ab0 + 1032#64 by bv_omega]
  iStart as [a [b d]]; iSplit; · exact ⟨h1776, h1024, hbnd⟩
  iFrame

private theorem p055_forget_slice16 (ab0 w0 w1 : BitVec 64) :
    (ptsTo (ab0 + 1024#64) .full (leBytes64 w0) ∗ ptsTo (ab0 + 1032#64) .full (leBytes64 w1)) ⊢
      |==> ptsToUninit (ab0 + 1024#64) 16 := by
  rw [show ab0 + 1032#64 = (ab0 + 1024#64) + 8#64 by bv_omega]
  exact forget_u64_pair (ab0 + 1024#64) w0 w1

private theorem p055_forget_u368_24 (ab0 w0 w1 : BitVec 64) {bs8 : List (BitVec 8)} (h8 : bs8.length = 8) :
    (ptsTo (ab0 + 1408#64) .full (leBytes64 w0) ∗ ptsTo (ab0 + 1416#64) .full (leBytes64 w1) ∗
     ptsTo (ab0 + 1424#64) .full bs8 ∗ ptsToUninit (ab0 + 1432#64) 344) ⊢
      |==> ptsToUninit (ab0 + 1408#64) 368 := by
  iStart as [h0 [h1 [h2 h3]]]
  iMod (forget_u64 _ _) with [h0] as u0
  iMod (forget_u64 _ _) with [h1] as u1
  iMod (forget_ptsTo h8) with [h2] as u2
  iModIntro
  iApply (Entails.of_eq (by close_uninit_split :
    (ptsToUninit (ab0 + 1408#64) 8 ∗ ptsToUninit (ab0 + 1416#64) 8 ∗
      ptsToUninit (ab0 + 1424#64) 8 ∗ ptsToUninit (ab0 + 1432#64) 344) = ptsToUninit (ab0 + 1408#64) 368))
  iFrame

private theorem p055_pack_opt_none (blk : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (t336 : List (BitVec 8)) (hp344 : p.toNat + 344 ≤ 2 ^ 64) (ht : t336.length = 336) :
    (ptsTo p .full (leBytes64 vecNoneNicheWord) ∗ ptsTo (p + 8#64) .full t336) ⊢
      OptSessionStructureOwn blk p .full none := by
  dsimp only [OptSessionStructureOwn, ptsToU64]
  iStart as [a b]; iExists t336; iSplit; · exact ⟨hp344, ht⟩
  iFrame

private theorem p055_pack_rec_some (blk : BitVec 64 → Nat → SepProp) (ab0 : BitVec 64)
    (prev : List (List (BitVec 8))) (sd : ProtoSessionData) (h1040 : (ab0 + 1040#64).toNat + 368 ≤ 2 ^ 64) :
    (RustVecVecU8Own blk (ab0 + 1040#64) .full prev ∗ SessionStructureOwn blk (ab0 + 1064#64) .full sd) ⊢
    SessionRecordRawOwn blk (ab0 + 1040#64) .full prev (some sd) := by
  dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]
  rw [show (ab0 + 1040#64) + 0x18#64 = ab0 + 1064#64 by bv_omega]
  iStart as [x0 x1]; iSplit; · exact h1040
  iFrame

private theorem p055_pack_ss_from_li (blk : BitVec 64 → Nat → SepProp) (p cBuf : BitVec 64)
    (cCap : Nat) (sd : ProtoSessionData)
    (hp344 : p.toNat + 344 ≤ 2 ^ 64) (hcLe : sd.localIdentityPublic.length ≤ cCap)
    (hc63 : cCap < 2 ^ 63) (hcNe : cBuf ≠ 0#64) (hcBnd : cBuf.toNat + cCap ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes64 (BitVec.ofNat 64 cCap)) ∗
     ptsTo (p + 8#64) .full (leBytes64 cBuf) ∗
     ptsTo (p + 16#64) .full (leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length)) ∗
     (if cCap = 0 then emp else ptsTo cBuf .full sd.localIdentityPublic ∗
       ptsToUninit (cBuf + BitVec.ofNat 64 sd.localIdentityPublic.length) (cCap - sd.localIdentityPublic.length) ∗
       blk cBuf cCap) ∗
     SessionTail320Own blk (p + 0x18#64) .full sd) ⊢
      SessionStructureOwn blk p .full sd := by
  iStart as [x0 [x1 [x2 [x3 x4]]]]
  rw [sessionStructure_eq_head_tail320]
  iSplit; · exact hp344
  iSplitR [x4]; swap; · iExact x4
  have hli := pack_rustVecU8Src (block := blk) (ptr := p) (bufPtr := cBuf)
    (dq := .full) (cap := cCap) (bs := sd.localIdentityPublic) ⟨by omega, hcLe, hc63, hcNe, hcBnd⟩
  simp only [↓reduceIte, ptsToU64] at hli; iApply (hli); iFrame

private structure P055Ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    {physOut slotsOut : Nat} (R : RecordDeserEnv onExit pl ctx m physOut slotsOut) where
  hpl : ProtocolPlacementCore pl
  halloc : ctx ⊢ ProtocolAllocDropCtx pl
  hro : ctx ⊢ ProtocolMergedRoCtx pl
  hrt : ctx ⊢ RuntimeLoadedCtx pl
  hm : ctx ⊢ m.Ctx
  ab : AllocaId → BitVec 64
  hab : AllocaBaseBoundsMod16Ok [1808] [0] ab
  sretPtr : BitVec 64
  slicePtr : BitVec 64
  dqSlice : Dfrac
  bs : List (BitVec 8)
  hsret368 : sretPtr.toNat + 368 ≤ 2 ^ 64
  hbs_fc : bs.length ≤ FILE_CAP
  hbnd : slicePtr.toNat + bs.length ≤ 2 ^ 64

private abbrev p055TailPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physOut slotsOut : Nat) : List Val → SepProp := fun _ =>
  ∃ₛ pa sa : Nat,
    ⌜physOut ≤ pa ∧ slotsOut ≤ sa⌝ ∗
    SessionRecordDeserResultOwn m.Block sretPtr (sessDec bs) ∗
    ptsTo slicePtr dqSlice bs ∗ m.Heap pa sa

private abbrev p055RetPost {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) (ab : AllocaId → BitVec 64)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac)
    (bs : List (BitVec 8)) (physOut slotsOut : Nat) : List Val → SepProp := fun rv =>
  p055TailPost m sretPtr slicePtr dqSlice bs physOut slotsOut rv ∗ ptsToUninit (ab 0) 1808

section P055CtxHelpers
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  {physOut slotsOut : Nat} {R : RecordDeserEnv onExit pl ctx m physOut slotsOut}
  (c : P055Ctx (ctx := ctx) m R)

private abbrev P055Ctx.tailPost : List Val → SepProp :=
  p055TailPost m c.sretPtr c.slicePtr c.dqSlice c.bs physOut slotsOut
private abbrev P055Ctx.retPost : List Val → SepProp :=
  p055RetPost m c.ab c.sretPtr c.slicePtr c.dqSlice c.bs physOut slotsOut
private abbrev P055Ctx.wp (blk : Nat) (args : List Val) : SepProp :=
  wpBlock onExit (p055Cfg pl (sessDeserSubStack m)) sessionRecordDeserIR c.ab c.retPost blk args c.tailPost

private abbrev P055Ctx.wp27 : SepProp :=
  c.wp 27 [.i64 c.sretPtr, .i64 1#64, .i64 8#64, .i64 vecNoneNicheWord, .i64 24#64]

private abbrev P055Ctx.cur (cur : List (BitVec 8)) : SepProp :=
  ProstBufCursorOwn (c.ab 0 + 1776#64) (c.ab 0 + 1024#64)
    (c.slicePtr + BitVec.ofNat 64 (c.bs.length - cur.length)) cur

private abbrev P055Ctx.loopState (prev : List (List (BitVec 8)))
    (curr : Option ProtoSessionData) (cur : List (BitVec 8)) (pa sa : Nat) : SepProp :=
  □ ctx ∗ (ptsTo (c.ab 0) .full (leBytes128 (word128OfBytesLE cst16_off250Atom.bytes 0)) ∗
    ptsToUninit (c.ab 0 + 16#64) 1008 ∗
    SessionRecordRawOwn m.Block (c.ab 0 + 1040#64) .full prev curr ∗
    ptsToUninit (c.ab 0 + 1408#64) 368 ∗ c.cur cur ∗
    ptsToUninit (c.ab 0 + 1784#64) 24 ∗
    ptsToUninit c.sretPtr 368 ∗ ptsTo c.slicePtr c.dqSlice c.bs ∗ R.Heap pa sa)

private abbrev P055Ctx.sliceState (prev : List (List (BitVec 8)))
    (curr : Option ProtoSessionData) (cur : List (BitVec 8)) (pa sa : Nat) : SepProp :=
  □ ctx ∗ (ptsTo (c.ab 0) .full (leBytes128 (word128OfBytesLE cst16_off250Atom.bytes 0)) ∗
    ptsToUninit (c.ab 0 + 16#64) 1008 ∗
    SessionRecordRawOwn m.Block (c.ab 0 + 1040#64) .full prev curr ∗
    ptsToUninit (c.ab 0 + 1408#64) 368 ∗
    ptsTo (c.ab 0 + 1776#64) .full (leBytes64 (c.ab 0 + 1024#64)) ∗
    ptsTo (c.ab 0 + 1024#64) .full (leBytes64 (c.slicePtr + BitVec.ofNat 64 (c.bs.length - cur.length))) ∗
    ptsTo (c.ab 0 + 1032#64) .full (leBytes64 (BitVec.ofNat 64 cur.length)) ∗
    ptsToUninit (c.ab 0 + 1784#64) 24 ∗
    ptsToUninit c.sretPtr 368 ∗ ptsTo c.slicePtr c.dqSlice c.bs ∗ R.Heap pa sa)

private abbrev P055Ctx.errBase (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) : SepProp :=
  ptsTo (c.ab 0) .full (leBytes128 (word128OfBytesLE cst16_off250Atom.bytes 0)) ∗
  ptsToUninit (c.ab 0 + 16#64) 1008 ∗ ptsToUninit (c.ab 0 + 1024#64) 16 ∗
  SessionRecordRawOwn m.Block (c.ab 0 + 1040#64) .full prev curr ∗
  ptsTo (c.ab 0 + 1776#64) .full (leBytes64 (c.ab 0 + 1024#64)) ∗
  ptsToUninit (c.ab 0 + 1784#64) 24 ∗
  ptsToUninit c.sretPtr 368 ∗ ptsTo c.slicePtr c.dqSlice c.bs

private abbrev P055Ctx.errRawBase (raw368 : List (BitVec 8)) (mid : SepProp) : SepProp :=
  ptsTo (c.ab 0) .full (leBytes128 (word128OfBytesLE cst16_off250Atom.bytes 0)) ∗
  ptsToUninit (c.ab 0 + 16#64) 1008 ∗ ptsToUninit (c.ab 0 + 1024#64) 16 ∗
  ptsTo (c.ab 0 + 1040#64) .full raw368 ∗ mid ∗
  ptsTo (c.ab 0 + 1776#64) .full (leBytes64 (c.ab 0 + 1024#64)) ∗
  ptsToUninit (c.ab 0 + 1784#64) 24 ∗
  ptsToUninit c.sretPtr 368 ∗ ptsTo c.slicePtr c.dqSlice c.bs

private abbrev P055Ctx.tag2State (pCap : Nat) (pBuf : BitVec 64)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (valBs bs2 : List (BitVec 8)) (pa sa : Nat) : SepProp :=
  □ ctx ∗ (ptsTo (c.ab 0) .full (leBytes128 (word128OfBytesLE cst16_off250Atom.bytes 0)) ∗
    ptsToUninit (c.ab 0 + 16#64) 1008 ∗
    ptsTo (c.ab 0 + 1040#64) .full (leBytes64 (BitVec.ofNat 64 pCap)) ∗
    ptsTo (c.ab 0 + 0x418#64) .full (leBytes64 pBuf) ∗
    ptsTo (c.ab 0 + 0x420#64) .full (leBytes64 (BitVec.ofNat 64 prev.length)) ∗
    RustVecU8SliceOwn m.Block pBuf .full prev ∗
    ptsToUninit (pBuf + BitVec.ofNat 64 (24 * prev.length)) (24 * (pCap - prev.length)) ∗
    m.Block pBuf (24 * pCap) ∗
    OptSessionStructureOwn m.Block ((c.ab 0 + 1040#64) + 0x18#64) .full curr ∗
    ptsToUninit (c.ab 0 + 1408#64) 368 ∗ c.cur bs2 ∗
    RustVecU8Own m.Block (c.ab 0 + 1784#64) .full valBs ∗
    ptsToUninit c.sretPtr 368 ∗ ptsTo c.slicePtr c.dqSlice c.bs ∗ R.Heap pa sa)

private theorem P055Ctx.hbs_cap : c.bs.length ≤ PROTO_LEN_CAP := by
  have := c.hbs_fc; unfold FILE_CAP at this; unfold PROTO_LEN_CAP; omega
private theorem P055Ctx.hbs64 : c.bs.length < 2 ^ 64 := proto_cap_lt64 c.hbs_cap
private theorem P055Ctx.ab0_off {off len : Nat} (hle : off + len ≤ 1808) :
    (c.ab 0 + BitVec.ofNat 64 off).toNat + len ≤ 2 ^ 64 := p055_ab0_off_bound c.hab hle
end P055CtxHelpers

section P055StkBounds
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} (m : MallocngIface onExit pl)
private theorem stk_mf : 512 + chainMergeSubStack 99 m ≤ sessDeserSubStack m := (sessDeserSubStack_bounds m).2.2.1
private theorem stk_skip : 96 * (100 + 1) + 192 + m.mallocStackNeed ≤ sessDeserSubStack m := (sessDeserSubStack_bounds m).2.2.2.1
private theorem stk_bytes :
    224 + (176 + AutoArm64W1S7Defs.uAllocStack m.mallocStackNeed m.reallocStackNeed m.freeStackNeed) ≤ sessDeserSubStack m := by
  have h := (sessDeserSubStack_bounds m).2.2.2.2.1
  dsimp [CodecsProstSpecs.prostBytesMergeSubStack, AutoArm64W1S7Defs.uAllocStack] at h ⊢; exact h
private theorem stk_slice : 80 + 32 + m.mallocStackNeed ≤ sessDeserSubStack m := (sessDeserSubStack_bounds m).2.2.2.2.2.1
private theorem stk_slow : 96 + m.mallocStackNeed ≤ sessDeserSubStack m := (sessDeserSubStack_bounds m).2.2.2.2.2.2.1
private theorem stk_from : 32 + m.mallocStackNeed ≤ sessDeserSubStack m := (sessDeserSubStack_bounds m).2.2.2.2.2.2.2.2.1
private theorem stk_push : 176 + Nat.max m.mallocStackNeed m.reallocStackNeed ≤ sessDeserSubStack m :=
  (sessDeserSubStack_bounds m).2.2.2.2.2.2.2.2.2.1
private theorem stk_growF : 112 + m.mallocStackNeed ≤ sessDeserSubStack m :=
  (sessDeserSubStack_bounds m).2.2.2.2.2.2.2.2.2.2.1
private theorem stk_growR : 112 + Nat.max 64 m.reallocStackNeed ≤ sessDeserSubStack m :=
  (sessDeserSubStack_bounds m).2.2.2.2.2.2.2.2.2.2.2.1
private theorem stk_dropSS : 128 + m.freeStackNeed ≤ sessDeserSubStack m :=
  (sessDeserSubStack_bounds m).2.2.2.2.2.2.2.2.2.2.2.2.1
private theorem stk_dropErr : 32 + m.freeStackNeed ≤ sessDeserSubStack m := by
  have := (sessDeserSubStack_bounds m).2.2.2.2.2.2.2.2.2.2.2.2.2.1; omega
private theorem stk_free : m.freeStackNeed ≤ sessDeserSubStack m :=
  (sessDeserSubStack_bounds m).2.2.2.2.2.2.2.2.2.2.2.2.2.2
end P055StkBounds

local macro "p055_unfold" : tactic => `(tactic|
  try dsimp only [P055Ctx.wp, P055Ctx.wp27, P055Ctx.loopState, P055Ctx.sliceState,
    P055Ctx.errBase, P055Ctx.errRawBase, P055Ctx.tag2State])

local macro "p055_apply" e:term : tactic => `(tactic| (iApply ($e); p055_unfold; iFrame))

set_option hygiene false in
local macro "p055_pack_cur" hbndV:ident : tactic => `(tactic| (
  iDestruct (p055_pack_cursor (c.ab0_off (off := 1776) (len := 8) (by omega))
    (c.ab0_off (off := 1024) (len := 16) (by omega)) $hbndV) with [hbp hs0 hs1] as hcur))

set_option hygiene false in
local macro "p055_tier0_err" tier:num boxV:ident : tactic => `(tactic| (
  iDestruct (R.exit_err_from_tier (t := 0) (errPIn := paCur - R.err72P) (errSIn := saCur - R.err72S)
    (by decide) (by omega) (by omega)) with [hheap] as ⟨%paE, %saE, %hpaE, hheap⟩
  obtain ⟨hpaE, hsaE⟩ := hpaE
  iDestruct (prostDecodeErrLe_of_err0 m.Block $tier $boxV) with [herr] as herr))

-- Shared proof for prost's `decode_varint_slice` into `ab0+1408` (`b41`, `b31`, `b6`).
set_option hygiene false in
local macro "p055_lo_step" v32:term:max hv:term:max : tactic => `(tactic| (
  rw [show (c.ab 0 + 1408#64) + 8#64 = c.ab 0 + 1416#64 by bv_omega,
      show (c.ab 0 + 1408#64) + 16#64 = c.ab 0 + 1424#64 by bv_omega]
  dsimp only [ptsToU64]
  iDestruct (Entails.of_eq (ptsToU64_lo_split (c.ab 0 + 1408#64) $v32 $hv)) with [h1408] as [h1408lo h1408hi]
  wp_steps
  try rw [show c.ab 0 + BitVec.ofNat 64 (1408 + 4) = (c.ab 0 + 1408#64) + 4#64 by bv_omega]
  iDestruct (Entails.of_eq (ptsToU64_lo_split (c.ab 0 + 1408#64) $v32 $hv).symm) with [h1408lo h1408hi] as h1408))

set_option hygiene false in
local macro "p055_adv_1024_step" : tactic => `(tactic| (
  wp_steps; wp_jump; rw [show c.ab 0 + 1032#64 = (c.ab 0 + 1024#64) + 8#64 by bv_omega]
  generalize h1024 : c.ab 0 + 1024#64 = p1024; wp_steps; wp_jump; subst h1024))

set_option hygiene false in
local macro "p055_varint_slice" curV:ident hne:ident hle:ident hdrop:ident
    is85:ident tier:num currV:term:max hstep_some:tactic hcont_some:tactic : tactic => `(tactic| (
  iDestruct (u_split (c.ab 0 + 1408#64) 24 344) with [ha1408] as [h1408_24 h1432]
  rw [show (c.ab 0 + 1408#64) + 24#64 = c.ab 0 + 1432#64 by bv_omega]
  iDestruct (Entails.rfl) with [ha0 ha16 hrec h1432 hbp hs0 hs1 ha1784 hsret] as hfr
  wp_steps
  v2_call_c (sessDeserSubStack m) 11 g3 g0
    (uSubDecodeVarintSliceSpec R.Heap m.Block R.ErrHeap m.mallocStackNeed R.errP R.errS R.err72P R.err72S
      (c.ab 0 + 1408#64) c.slicePtr c.dqSlice c.bs $curV paCur saCur)
    (R.sub_decode_varint_slice_ok (c.ab 0 + 1408#64) c.slicePtr c.dqSlice c.bs $curV paCur saCur)
    stack (dsimp only [uSubDecodeVarintSliceSpec]; exact stk_slice m)
  dsimp only [uSubDecodeVarintSliceSpec]
  iSplitL [h1408_24 hslice hheap]
  · iSplit; · exact ⟨rfl, rfl, rfl, ⟨$hne, hcond⟩, $hle, $hdrop, c.hbs_cap,
      c.ab0_off (off := 1408) (len := 24) (by omega), c.hbnd, herrP_le, herrS_le⟩
    iFrame
  iIntros hdvPost
  iDestruct hfr as [ha0 ha16 hrec h1432 hbp hs0 hs1 ha1784 hsret]
  cases hdv : decodeVarint $curV with
  | none =>
    dsimp only
    iDestruct hdvPost as ⟨%errBox, %pad8, %hePure, h1408, h1416, h1424, herr, hslice, hheap⟩
    obtain ⟨hpad8, _⟩ := hePure
    p055_lo_step 1#32 (Or.inr rfl)
    obtain ⟨hres_n, hpa_n, hsa_n⟩ := herr_dv hdv
    wp_branch hb0; swap; · exfalso; simp at hb0
    p055_tier0_err $tier errBox; iMod (p055_forget_slice16 (c.ab 0) _ _) with [hs0 hs1] as ha1024
    p055_apply (p055_b85_88_ok c $is85 errBox pad8 prev $currV paE saE hpad8 hres_n
      (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
      (by simp only [Bool.false_eq_true, ↓reduceIte]; omega))
  | some p =>
    rcases p with ⟨vOut, curNext⟩; dsimp only
    iDestruct hdvPost as [h1408 [h1416 [h1424 [hslice hheap]]]]
    obtain ⟨_, hcurN_lt, hcurN_drop1⟩ := decodeVarint_len_drop hdv
    have hcurN_le : curNext.length ≤ c.bs.length := by omega
    have hcurN_drop : curNext = c.bs.drop (c.bs.length - curNext.length) :=
      (drop_chain $hle $hdrop (by omega) hcurN_drop1).2
    p055_lo_step 0#32 (Or.inl rfl)
    wp_branch hb0; · exfalso; simp at hb0
    wp_steps_off
    wp_branch hcc
    · exfalso
      have hlt := bv64_lt_of_cc (by have := c.hbs64; omega) hcc
      rw [ofNat64_toNat (by have := c.hbs64; omega)] at hlt; omega
    · $hstep_some
      rw [show c.bs.length - ($curV).length + (($curV).length - curNext.length) = c.bs.length - curNext.length by omega,
          cursor_sub_len_eq $curV curNext (by omega) (by have := c.hbs64; omega)]
      iMod (p055_forget_u368_24 (c.ab 0) _ _ (AtomSep.Pure.leBytes64_length _)) with [h1408 h1416 h1424 h1432] as ha1408
      have hcurN_bnd := cur_tail_bound c.hbnd (cur := curNext) (by omega)
      $hcont_some))

-- Shared proof for prost's 3-path varint decoder (`b36`, `b17`, `b2`).
set_option hygiene false in
local macro "p055_varint_3path" hjoin:ident hne:ident hle:ident hdrop:ident hbndC:ident
    herr_slow:tactic hcont_slow:tactic hfast_step:tactic hcont_fast:tactic : tactic => `(tactic| (
  have hhead := ptsTo_focus_cur_head c.slicePtr c.dqSlice c.bs rest b0 c.hbnd $hle $hdrop
  iDestruct (Entails.of_eq hhead) with [hslice] as [hpreB [hb0 hpostB]]
  wp_steps
  rw [show c.slicePtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest).length + 1) =
      c.slicePtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest).length) + 1#64 by
    simp only [BitVec.ofNat_add, BitVec.add_assoc]]
  iDestruct (Entails.of_eq hhead.symm) with [hpreB hb0 hpostB] as hslice
  wp_branch hmsb
  · wp_steps
    wp_branch hhi10
    · have hge11 : 11 ≤ (b0 :: rest).length := by
        have h' : (10#64 : BitVec 64).toNat < (BitVec.ofNat 64 (b0 :: rest).length).toNat := by
          simpa [AtomSep.conditionHolds_HI_subPState] using hhi10
        rw [show (10#64 : BitVec 64).toNat = 10 from rfl, ofNat64_toNat (by have := c.hbs64; omega)] at h'; omega
      p055_apply ($hjoin (Or.inl hge11))
    · have hlast := ptsTo_focus_cur_last c.slicePtr c.dqSlice c.bs (b0 :: rest) $hne $hle $hdrop c.hbs64
      iDestruct (Entails.of_eq hlast) with [hslice] as [hpreL hlastB]
      wp_steps
      rw [show c.slicePtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest).length + (b0 :: rest).length + 18446744073709551615) =
          c.slicePtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest).length) + BitVec.ofNat 64 (b0 :: rest).length + 0xffffffffffffffff#64 by
        simp only [BitVec.ofNat_add, BitVec.add_assoc]]
      iDestruct (Entails.of_eq hlast.symm) with [hpreL hlastB] as hslice
      wp_branch hlast31
      · iDestruct (p055_pack_cursor (c.ab0_off (off := 1776) (len := 8) (by omega))
            (c.ab0_off (off := 1024) (len := 16) (by omega)) $hbndC) with [hbp hs0 hs1] as hcur
        iDestruct (Entails.rfl) with [ha0 ha16 hrec ha1408 ha1784 hsret] as hfr
        wp_steps
        v2_call_c (sessDeserSubStack m) 0 g1 g2
          (uSubDecodeVarintSlowSpec R.Heap m.Block R.ErrHeap m.mallocStackNeed R.errP R.errS R.err72P R.err72S
            (c.ab 0 + 1776#64) (c.ab 0 + 1024#64) c.slicePtr c.dqSlice c.bs (b0 :: rest) paCur saCur)
          (R.sub_decode_varint_slow_ok (c.ab 0 + 1776#64) (c.ab 0 + 1024#64) c.slicePtr c.dqSlice c.bs (b0 :: rest) paCur saCur)
          stack (dsimp only [uSubDecodeVarintSlowSpec]; exact stk_slow m)
        dsimp only [uSubDecodeVarintSlowSpec]
        iSplitL [hcur hslice hheap]
        · iSplit; · exact ⟨rfl, $hle, $hdrop, c.hbs_cap, c.hbnd, herrP_le, herrS_le⟩
          iFrame
        iIntros %v0 %v1 hslowPost
        iDestruct hfr as [ha0 ha16 hrec ha1408 ha1784 hsret]
        cases hdv : decodeVarint (b0 :: rest) with
        | none =>
          dsimp only
          iDestruct hslowPost as [%hsP [hbp [hsl [hslice [herr hheap]]]]]
          obtain ⟨hv0, hv1_nz⟩ := hsP; subst hv0
          wp_steps
          $herr_slow
        | some p =>
          rcases p with ⟨vOut, curNext⟩; dsimp only
          iDestruct hslowPost as [%hsP [hcurN [hslice hheap]]]
          obtain ⟨hv0, hv1, hcurN_le, hcurN_drop⟩ := hsP; subst hv0; rw [hv1]
          obtain ⟨_, hcurN_lt, _⟩ := decodeVarint_len_drop hdv
          wp_steps; wp_branch hb0; swap; · exfalso; simp at hb0
          $hcont_slow
      · have hb7 : ((b0 :: rest).getLast $hne).getLsbD 7 = false := by
          rw [← sext8_zext32_bit31_eq]; simpa using hlast31
        p055_apply ($hjoin (Or.inr hb7))
  · have hdv := decodeVarint_fast1 (rest := rest) (by simpa using hmsb)
    have hr_le : rest.length ≤ c.bs.length := by have hle' := $hle; simp only [List.length_cons] at hle'; omega
    have hr_drop : rest = c.bs.drop (c.bs.length - rest.length) := (drop_chain $hle $hdrop (by simp) (by simp)).2
    have hr_bnd := cur_tail_bound c.hbnd (cur := rest) (by omega)
    $hfast_step
    rw [show c.bs.length - (b0 :: rest).length + 1 = c.bs.length - rest.length by
          have hle' := $hle; simp only [List.length_cons] at hle' ⊢; omega,
        show BitVec.ofNat 64 (b0 :: rest).length - 1#64 = BitVec.ofNat 64 rest.length by
          simp only [List.length_cons, BitVec.ofNat_add]; bv_omega];
    $hcont_fast))

-- Shared error-exit helpers for `b66`/`b72` word errors and `decodeKey` validation.
set_option hygiene false in
local macro "p055_err_word_u64" is66:ident wVal:term:max kindNum:num currVal:term:max : tactic => `(tactic| (
  iDestruct (R.exit_err_from_heap (paCur := paCur) (saCur := saCur) (by omega) (by omega))
    with [hheap] as ⟨%paE, %saE, %hpaE, hheap⟩
  obtain ⟨hpaE, hsaE⟩ := hpaE
  iMod (forget_cursor _ _ _ _) with [hcur] as [ha1776 ha1024]
  iDestruct (Entails.of_eq (by symm; close_uninit_split :
    ptsToUninit (c.ab 0 + 1408#64) 368 = (ptsToUninit (c.ab 0 + 1408#64) 8 ∗
      ptsToUninit (c.ab 0 + 1416#64) 8 ∗ ptsToUninit (c.ab 0 + 1424#64) 32 ∗
      ptsToUninit (c.ab 0 + 1456#64) 320))) with [ha1408] as [h1408 [h1416 [h1424 h1456]]]
  iMaterialize h1424 as ⟨%t32, %ht32, h1424⟩
  wp_steps; wp_jump
  have hj := ptsTo_join_u64 (c.ab 0 + 1416#64) $wVal t32 (by omega)
  rw [show (c.ab 0 + 1416#64) + 8#64 = c.ab 0 + 1424#64 by bv_omega] at hj
  iDestruct (Entails.of_eq hj) with [h1416 h1424] as h40
  p055_apply (p055_b66_72_ok c $is66 _ (leBytes64 $wVal ++ t32) prev $currVal paE saE (by simp [ht32])
    (prostKindNonOwning_of_word (leBytes64 $wVal ++ t32) (by simp [ht32]) (k := $kindNum) (by decide) rfl)
    hres_n (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
    (by simp only [Bool.false_eq_true, ↓reduceIte]; omega))))

set_option hygiene false in
local macro "p055_err_word_t40" is66:ident kindNum:num currVal:term:max : tactic => `(tactic| (
  iDestruct (R.exit_err_from_heap (paCur := paCur) (saCur := saCur) (by omega) (by omega))
    with [hheap] as ⟨%paE, %saE, %hpaE, hheap⟩
  obtain ⟨hpaE, hsaE⟩ := hpaE
  iDestruct (Entails.of_eq (by symm; close_uninit_split :
    ptsToUninit (c.ab 0 + 1408#64) 368 = (ptsToUninit (c.ab 0 + 1408#64) 8 ∗
      ptsToUninit (c.ab 0 + 1416#64) 40 ∗ ptsToUninit (c.ab 0 + 1456#64) 320)))
    with [ha1408] as [h1408 [h1416 h1456]]
  iMaterialize h1416 as ⟨%t40, %ht40, h1416⟩
  p055_apply (p055_b66_72_ok c $is66 _ t40 prev $currVal paE saE ht40
    (prostKindNonOwning_of_word t40 ht40 (k := $kindNum) (by decide) rfl) hres_n
    (by simp only [Bool.false_eq_true, ↓reduceIte]; omega)
    (by simp only [Bool.false_eq_true, ↓reduceIte]; omega))))

set_option hygiene false in
local macro "p055_split_wt_1408" : tactic => `(tactic| (
  iMod (forget_cursor _ _ _ _) with [hcur] as [ha1776 ha1024]
  iDestruct (Entails.of_eq (by symm; close_uninit_split :
    ptsToUninit (c.ab 0 + 1408#64) 368 = (ptsToUninit (c.ab 0 + 1408#64) 8 ∗
      ptsToUninit (c.ab 0 + 1416#64) 1 ∗ ptsToUninit (c.ab 0 + 1417#64) 1 ∗
      ptsToUninit (c.ab 0 + 1418#64) 38 ∗ ptsToUninit (c.ab 0 + 1456#64) 320)))
    with [ha1408] as [h1408 [h1416 [h1417 [h1418 h1456]]]]
  iMaterialize h1418 as ⟨%t38, %ht38, h1418⟩))

-- Shared 3-branch `decodeKey` validation for `b45` (inner) and `b10` (outer).
set_option hygiene false in
local macro "p055_decode_key" is66:ident currVal:term:max err_ctx:tactic : tactic => `(tactic| (
  wp_steps
  wp_branch hhi
  on_goal 1 => (
    have hdk_n : decodeKey cur = none := decodeKey_none_of_hi32 hdv (by simpa using hhi)
    $err_ctx
    p055_err_word_u64 $is66 key 4 $currVal)
  wp_steps
  wp_branch hcs
  on_goal 1 => (
    have hge6 : 6#64 ≤ key &&& 0x7#64 := by simpa [AtomSep.conditionHolds_CS_subPState] using hcs
    have hdk_n : decodeKey cur = none := decodeKey_none_of_wt_ge6 hdv (by simpa using hhi) hge6
    $err_ctx
    p055_err_word_u64 $is66 (key &&& 0x7#64) 3 $currVal)
  have hlt6 : key &&& 0x7#64 < 6#64 := by simpa [AtomSep.conditionHolds_CS_subPState] using hcs
  wp_steps
  wp_branch ht0
  on_goal 1 => (
    have hdk_n : decodeKey cur = none := decodeKey_none_of_tag0 hdv (by simpa using hhi) hlt6 (by simpa using ht0)
    $err_ctx
    iMod (forget_cursor _ _ _ _) with [hcur] as [ha1776 ha1024]
    wp_steps; wp_jump
    p055_err_word_t40 $is66 5 $currVal)))

/-! ## 2. Success Exit (`b60..b62 -> b84`), Error Cleanup (`b74..b83 -> b84`), & Error Pushes -/

section P055Proofs1
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  {physOut slotsOut : Nat} {R : RecordDeserEnv onExit pl ctx m physOut slotsOut}
  (c : P055Ctx (ctx := ctx) m R)

private theorem p055_b60_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (hpl : ProtocolPlacementCore pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (ab : AllocaId → BitVec 64) (hab : AllocaBaseBoundsMod16Ok [1808] [0] ab)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (pCap : Nat) (pBuf : BitVec 64) (cWord : BitVec 64) (tail336 : List (BitVec 8))
    (F_extra : SepProp) (paCur saCur physOut slotsOut : Nat)
    (hsret368 : sretPtr.toNat + 368 ≤ 2 ^ 64) (hres : sessDec bs = some (prev, curr))
    (htail336 : tail336.length = 336) (hpa_out : physOut ≤ paCur) (hsa_out : slotsOut ≤ saCur)
    (hcurr_word : curr.elim (cWord = vecNoneNicheWord)
      (fun _ => ∃ cCap : Nat, cCap < 2 ^ 63 ∧ cWord = BitVec.ofNat 64 cCap))
    (hpack_res : ∀ (mid336 : List (BitVec 8)), mid336.length = 336 → (curr = none ∨ mid336 = tail336) →
      (ptsTo sretPtr .full (leBytes64 (BitVec.ofNat 64 pCap)) ∗
        ptsTo (sretPtr + 8#64) .full (leBytes64 pBuf) ∗
        ptsTo (sretPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 prev.length)) ∗
        ptsTo (sretPtr + BitVec.ofNat 64 (16 + 8)) .full (leBytes64 cWord) ∗
        ptsTo (sretPtr + 32#64) .full mid336 ∗ F_extra) ⊢
      SessionRecordDeserResultOwn m.Block sretPtr (some (prev, curr))) :
    (□ ctx ∗ (ptsToUninit (ab 0) 16 ∗ ptsTo (ab 0 + 16#64) .full tail336 ∗
      ptsToUninit (ab 0 + 352#64) 336 ∗ ptsToUninit (ab 0 + 688#64) 336 ∗
      ptsToUninit (ab 0 + 1024#64) 784 ∗
      ptsToUninit sretPtr 368 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur ∗ F_extra)) ⊢
    wpBlock onExit (p055Cfg pl (sessDeserSubStack m)) sessionRecordDeserIR ab
      (p055RetPost m ab sretPtr slicePtr dqSlice bs physOut slotsOut)
      60 [.i64 cWord, .i64 sretPtr, .i64 (BitVec.ofNat 64 pCap), .i64 pBuf, .i64 (BitVec.ofNat 64 prev.length)]
      (p055TailPost m sretPtr slicePtr dqSlice bs physOut slotsOut) := by
  have h16 := p055_ab0_off_bound hab (off := 16) (len := 336) (by omega)
  have h352 := p055_ab0_off_bound hab (off := 352) (len := 336) (by omega)
  have h688 := p055_ab0_off_bound hab (off := 688) (len := 336) (by omega)
  have hsret32 := bv64_add_off_le hsret368 (off := 32) (len := 336) (by omega)
  have hfinish : ∀ (mid336 : List (BitVec 8)), mid336.length = 336 → (curr = none ∨ mid336 = tail336) →
      (□ ctx ∗ (ptsToUninit (ab 0) 16 ∗ ptsTo (ab 0 + 16#64) .full tail336 ∗
        ptsTo (ab 0 + 352#64) .full mid336 ∗ ptsTo (ab 0 + 688#64) .full tail336 ∗
        ptsToUninit (ab 0 + 1024#64) 784 ∗
        ptsToUninit sretPtr 368 ∗ ptsTo slicePtr dqSlice bs ∗ m.Heap paCur saCur ∗ F_extra)) ⊢
      wpBlock onExit (p055Cfg pl (sessDeserSubStack m)) sessionRecordDeserIR ab
        (p055RetPost m ab sretPtr slicePtr dqSlice bs physOut slotsOut)
        62 [.i64 sretPtr, .i64 (BitVec.ofNat 64 pCap), .i64 pBuf, .i64 (BitVec.ofNat 64 prev.length), .i64 cWord]
        (p055TailPost m sretPtr slicePtr dqSlice bs physOut slotsOut) := fun mid336 hmid hcond_mid => by
    iStart as [#hctx [ha0 [ha16 [ha352 [ha688 [ha1024 [hsret [hslice [hheap hF]]]]]]]]]
    iDestruct (Entails.of_eq (by symm; close_uninit_split :
      ptsToUninit sretPtr 368 = (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 16 ∗
        ptsToUninit (sretPtr + 32#64) 336))) with [hsret] as [hs0 [hs16 hs32]]
    iDestruct (Entails.rfl) with [ha0 ha16 ha688 ha1024 hslice hheap hF] as hfr
    wp_steps
    iApply (ipm_grab (P := ptsTo sretPtr .full (leBytes64 (BitVec.ofNat 64 pCap)) ∗
        ptsTo (sretPtr + 8#64) .full (leBytes64 pBuf) ∗
        ptsTo (sretPtr + 16#64) .full (leBytes64 (BitVec.ofNat 64 prev.length)) ∗
        ptsTo (sretPtr + BitVec.ofNat 64 (16 + 8)) .full (leBytes64 cWord)))
    iFrame; iIntros [hs0a [hs8a [hs16a hs24a]]]
    p055_memcpy hpl hrt mid336 hmid (sretPtr + 32#64) (ab 0 + 352#64) hsret32 h352 hs32 ha352
    wp_jump; iDestruct hfr as [ha0 ha16 ha688 ha1024 hslice hheap hF]
    iMod (forget_ptsTo htail336) with [ha16] as ua16; iMod (forget_ptsTo hmid) with [ha352] as ua352
    iMod (forget_ptsTo htail336) with [ha688] as ua688
    wp_ret_raw
    iDestruct (Entails.of_eq (by close_uninit_split :
      (ptsToUninit (ab 0) 16 ∗ ptsToUninit (ab 0 + 16#64) 336 ∗ ptsToUninit (ab 0 + 352#64) 336 ∗
        ptsToUninit (ab 0 + 688#64) 336 ∗ ptsToUninit (ab 0 + 1024#64) 784) = ptsToUninit (ab 0) 1808))
      with [ha0 ua16 ua352 ua688 ha1024] as hab0
    iDestruct (hpack_res mid336 hmid hcond_mid) with [hs0a hs8a hs16a hs24a hs32 hF] as hresOwn
    dsimp only [p055RetPost, p055TailPost]; rw [hres]
    iSplitR [hab0]; swap; · iExact hab0
    iExists paCur, saCur; iSplit; · exact ⟨hpa_out, hsa_out⟩
    iFrame
  iStart as [#hctx [ha0 [ha16 [ha352 [ha688 [ha1024 [hsret [hslice [hheap hF]]]]]]]]]
  iDestruct (Entails.rfl) with [ha0 ha352 ha1024 hsret hslice hheap hF] as hfr1
  wp_steps; p055_memcpy hpl hrt tail336 htail336 (ab 0 + 688#64) (ab 0 + 16#64) h688 h16 ha688 ha16
  wp_steps; iDestruct hfr1 as [ha0 ha352 ha1024 hsret hslice hheap hF]
  wp_branch hcond
  · cases curr with
    | none => iMaterialize ha352 as ⟨%u336, %hu336, ha352⟩; iApply (hfinish u336 hu336 (Or.inl rfl)); iFrame
    | some _ =>
      exfalso; rcases hcurr_word with ⟨cCap, hc63, rfl⟩
      rw [AtomSep.conditionHolds_EQ_addPState, ofNat64_add_one_ne_zero hc63] at hcond; cases hcond
  · iDestruct (Entails.rfl) with [ha0 ha16 ha1024 hsret hslice hheap hF] as hfr2
    wp_steps; p055_memcpy hpl hrt tail336 htail336 (ab 0 + 352#64) (ab 0 + 688#64) h352 h688 ha352 ha688
    wp_jump; iDestruct hfr2 as [ha0 ha16 ha1024 hsret hslice hheap hF]
    iApply (hfinish tail336 htail336 (Or.inr rfl)); iFrame

private theorem p055_tail336_eq (p cBuf : BitVec 64) (len : Nat) (t320 : List (BitVec 8))
    (ht320 : t320.length = 320) :
    ptsTo p .full (leBytes64 cBuf ++ leBytes64 (BitVec.ofNat 64 len) ++ t320) =
      (ptsTo p .full (leBytes64 cBuf) ∗
       ptsTo (p + 8#64) .full (leBytes64 (BitVec.ofNat 64 len)) ∗
       ptsTo (p + 16#64) .full t320) := by
  rw [ptsTo_append (by simp [ht320]), ptsTo_append (by simp)]
  simp only [List.length_append, AtomSep.Pure.leBytes64_length, Nat.reduceAdd, sepConj_assoc]

private theorem p055_pack_rec_ok (blk : BitVec 64 → Nat → SepProp) (p pBuf : BitVec 64)
    (pCap : Nat) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (hp368 : p.toNat + 368 ≤ 2 ^ 64) (hpLe : prev.length ≤ pCap) (hp63 : pCap < 2 ^ 63)
    (hp24c : 24 * pCap < 2 ^ 63) (hpNe : pBuf ≠ 0#64) (hpAl : pBuf.toNat % 8 = 0)
    (hpBnd : pBuf.toNat + 24 * pCap ≤ 2 ^ 64) :
    (ptsTo p .full (leBytes64 (BitVec.ofNat 64 pCap)) ∗
     ptsTo (p + 8#64) .full (leBytes64 pBuf) ∗
     ptsTo (p + 16#64) .full (leBytes64 (BitVec.ofNat 64 prev.length)) ∗
     (if pCap = 0 then emp else RustVecU8SliceOwn blk pBuf .full prev ∗
       ptsToUninit (pBuf + BitVec.ofNat 64 (24 * prev.length)) (24 * (pCap - prev.length)) ∗
       blk pBuf (24 * pCap)) ∗
     OptSessionStructureOwn blk (p + 0x18#64) .full curr) ⊢
    SessionRecordRawOwn blk p .full prev curr := by
  dsimp only [SessionRecordRawOwn, RustVecVecU8Own, ptsToU64]
  iStart as [s0 [s8 [s16 [hpR hc]]]]
  iSplit; · exact hp368
  iSplitR [hc]; swap; · iExact hc
  iExists pCap, pBuf; simp only [↓reduceIte]
  iSplit; · exact ⟨by omega, hpLe, hp63, hp24c, hpNe, hpAl, hpBnd⟩
  iFrame

private theorem p055_b86_ok
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (paCur saCur : Nat)
    (hres : sessDec c.bs = some (prev, curr)) (hflP : R.floorP ≤ paCur) (hflS : R.floorS ≤ saCur) :
    (□ ctx ∗ (c.errBase prev curr ∗ ptsToUninit (c.ab 0 + 1408#64) 368 ∗ R.Heap paCur saCur)) ⊢
    c.wp 86 [.i64 c.sretPtr] := by
  have h16 := c.ab0_off (off := 16) (len := 336) (by omega)
  have h1072 := c.ab0_off (off := 1072) (len := 336) (by omega)
  have hsret24_344 := bv64_add_off_le c.hsret368 (off := 24) (len := 344) (by omega)
  p055_unfold
  iStart as [#hctx [[ha0 [ha16 [ha1024 [hrec [ha1776 [ha1784 [hsret hslice]]]]]]] [ha1408 hheap]]]
  iDestruct (R.exit_ok hflP hflS) with [hheap] as ⟨%paE, %saE, %hpaE, hheap⟩; obtain ⟨hpaE, hsaE⟩ := hpaE
  dsimp only [SessionRecordRawOwn, RustVecVecU8Own, ptsToU64]
  iDestruct hrec as [%_h368 [⟨%pCap, %pBuf, %hpPure, hpCap, hpBuf, hpLen, hpRest⟩ hcurr]]
  obtain ⟨_, hpLe, hp63, hp24c, hpNe, hpAl, hpBnd⟩ := hpPure
  iDestruct (Entails.of_eq (by symm; close_uninit_split :
    ptsToUninit (c.ab 0 + 16#64) 1008 = (ptsToUninit (c.ab 0 + 16#64) 336 ∗
      ptsToUninit (c.ab 0 + 352#64) 336 ∗ ptsToUninit (c.ab 0 + 688#64) 336))) with [ha16] as [ha16 [ha352 ha688]]
  rw [show (c.ab 0 + 1040#64) + 8#64 = c.ab 0 + 0x418#64 by bv_omega,
      show (c.ab 0 + 1040#64) + 16#64 = c.ab 0 + 0x420#64 by bv_omega,
      show (c.ab 0 + 1040#64) + 0x18#64 = c.ab 0 + 0x428#64 by bv_omega]
  let hpR_prop : SepProp :=
    if pCap = 0 then emp else RustVecU8SliceOwn m.Block pBuf .full prev ∗
      ptsToUninit (pBuf + BitVec.ofNat 64 (24 * prev.length)) (24 * (pCap - prev.length)) ∗ m.Block pBuf (24 * pCap)
  let b86Fixed : SepProp :=
    ptsTo (c.ab 0) .full (leBytes128 (word128OfBytesLE cst16_off250Atom.bytes 0)) ∗
    ptsToUninit (c.ab 0 + 352#64) 336 ∗ ptsToUninit (c.ab 0 + 688#64) 336 ∗
    ptsToUninit (c.ab 0 + 1024#64) 16 ∗ ptsToUninit (c.ab 0 + 1408#64) 368 ∗
    ptsTo (c.ab 0 + 1776#64) .full (leBytes64 (c.ab 0 + 1024#64)) ∗ ptsToUninit (c.ab 0 + 1784#64) 24 ∗
    ptsToUninit c.sretPtr 368 ∗ ptsTo c.slicePtr c.dqSlice c.bs ∗ m.Heap paE saE ∗ hpR_prop
  have hfinish : ∀ (cWord : BitVec 64) (tail336 : List (BitVec 8)) (F_curr : SepProp),
      tail336.length = 336 →
      curr.elim (cWord = vecNoneNicheWord) (fun _ => ∃ cCap : Nat, cCap < 2 ^ 63 ∧ cWord = BitVec.ofNat 64 cCap) →
      (∀ mid336, mid336.length = 336 → (curr = none ∨ mid336 = tail336) →
        (ptsTo (c.sretPtr + 0x18#64) .full (leBytes64 cWord) ∗ ptsTo (c.sretPtr + 32#64) .full mid336 ∗ F_curr) ⊢
        OptSessionStructureOwn m.Block (c.sretPtr + 0x18#64) .full curr) →
      (□ ctx ∗ (b86Fixed ∗ ptsToUninit (c.ab 0 + 16#64) 336 ∗
        ptsTo (c.ab 0 + 1040#64) .full (leBytes64 (BitVec.ofNat 64 pCap)) ∗
        ptsTo (c.ab 0 + 0x418#64) .full (leBytes64 pBuf) ∗
        ptsTo (c.ab 0 + 0x420#64) .full (leBytes64 (BitVec.ofNat 64 prev.length)) ∗
        ptsTo (c.ab 0 + 0x428#64) .full (leBytes64 cWord) ∗
        ptsTo (c.ab 0 + 1072#64) .full tail336 ∗ F_curr)) ⊢ c.wp 86 [.i64 c.sretPtr] := fun cWord tail336 F_curr htail336 hcw hpackC => by
    dsimp only [P055Ctx.wp]
    iStart as [#hctx [hfix [ha16 [hpCap [hpBuf [hpLen [hcW [htMem hFc]]]]]]]]
    iDestruct (Entails.rfl) with [hfix hFc] as hfr
    wp_steps; p055_memcpy c.hpl c.hrt tail336 htail336 (c.ab 0 + 16#64) (c.ab 0 + 1072#64) h16 h1072 ha16 htMem
    wp_steps; iDestruct hfr as [hfix hFc]
    wp_branch hne; swap; · exfalso; simp [bne, ofNat64_add_one_ne_zero hp63] at hne
    dsimp only [b86Fixed]
    iDestruct hfix as [ha0 [ha352 [ha688 [ha1024 [ha1408 [ha1776 [ha1784 [hsret [hslice [hheap hpR]]]]]]]]]]
    iMod (forget_ptsTo (AtomSep.Pure.leBytes128_length _)) with [ha0] as ua0
    rw [show c.ab 0 + 0x418#64 = (c.ab 0 + 1040#64) + 8#64 by bv_omega,
        show c.ab 0 + 0x420#64 = (c.ab 0 + 1040#64) + 16#64 by bv_omega]
    iMod (forget_vec_hdr (c.ab 0 + 1040#64) _ _ _) with [hpCap hpBuf hpLen] as u1040
    iMod (forget_u64 _ _) with [hcW] as u1064; iMod (forget_ptsTo htail336) with [htMem] as u1072
    iMod (forget_u64 _ _) with [ha1776] as u1776
    iDestruct (Entails.of_eq (by close_uninit_split :
      (ptsToUninit (c.ab 0 + 1024#64) 16 ∗ ptsToUninit (c.ab 0 + 1040#64) 24 ∗
        ptsToUninit (c.ab 0 + 0x428#64) 8 ∗ ptsToUninit (c.ab 0 + 1072#64) 336 ∗
        ptsToUninit (c.ab 0 + 1408#64) 368 ∗ ptsToUninit (c.ab 0 + 1776#64) 8 ∗
        ptsToUninit (c.ab 0 + 1784#64) 24) = ptsToUninit (c.ab 0 + 1024#64) 784))
      with [ha1024 u1040 u1064 u1072 ha1408 u1776 ha1784] as ua1024
    iApply (p055_b60_ok m c.hpl c.hrt c.ab c.hab c.sretPtr c.slicePtr c.dqSlice c.bs prev curr
      pCap pBuf cWord tail336 (hpR_prop ∗ F_curr) paE saE physOut slotsOut c.hsret368 hres htail336 hpaE hsaE hcw
      (fun mid336 hmid hcm => by
        iStart as [s0 [s8 [s16 [s24 [s32 [hpR hFc]]]]]]
        rw [show c.sretPtr + BitVec.ofNat 64 (16 + 8) = c.sretPtr + 0x18#64 by bv_omega]
        iDestruct (hpackC mid336 hmid hcm) with [s24 s32 hFc] as hcOwn
        dsimp only [SessionRecordDeserResultOwn]
        iApply (p055_pack_rec_ok m.Block c.sretPtr pBuf pCap prev curr c.hsret368 hpLe hp63 hp24c hpNe hpAl hpBnd)
        dsimp only [hpR_prop]; iFrame)); iFrame
  cases curr with
  | none =>
    dsimp only [OptSessionStructureOwn, ptsToU64]
    iDestruct hcurr as ⟨%tail336, %htPure, hcTag, hcTail⟩; obtain ⟨_, htail336⟩ := htPure
    rw [show (c.ab 0 + 0x428#64) + 8#64 = c.ab 0 + 1072#64 by bv_omega]
    iApply (hfinish vecNoneNicheWord tail336 emp htail336 rfl fun mid336 hmid _ => by
      iStart as [s24 [s32 hemp]]; iClear hemp
      rw [show c.sretPtr + 32#64 = (c.sretPtr + 0x18#64) + 8#64 by bv_omega]
      iApply (p055_pack_opt_none m.Block (c.sretPtr + 0x18#64) mid336 hsret24_344 hmid); iFrame)
    dsimp only [b86Fixed, hpR_prop]; simp only [↓reduceIte]; iFrame
  | some sd =>
    dsimp only [OptSessionStructureOwn]
    iDestruct (Entails.of_eq (sessionStructure_eq_head_tail320 m.Block (c.ab 0 + 0x428#64) .full sd))
      with [hcurr] as [%_hc344 [hcli hctail]]
    iDestruct (unpack_vec_u8 m.Block (c.ab 0 + 0x428#64) sd.localIdentityPublic)
      with [hcli] as ⟨%cCap, %cBuf, %hcPure, hcCap, hcBuf, hcLen, hcRest⟩
    obtain ⟨_, hcLe, hc63, hcNe, hcBnd⟩ := hcPure
    rw [show (c.ab 0 + 0x428#64) + 8#64 = c.ab 0 + 1072#64 by bv_omega,
        show (c.ab 0 + 0x428#64) + 16#64 = c.ab 0 + 1080#64 by bv_omega,
        show (c.ab 0 + 0x428#64) + 0x18#64 = c.ab 0 + 1088#64 by bv_omega]
    iDestruct (reloc_sessionTail320 m.Block .full sd (c.ab 0 + 1088#64) (c.sretPtr + 48#64)
      (bv64_add_off_le c.hsret368 (off := 48) (len := 320) (by omega)))
      with [hctail] as ⟨%t320, %ht320, ht320Mem, htailBack⟩
    let tail336 := leBytes64 cBuf ++ leBytes64 (BitVec.ofNat 64 sd.localIdentityPublic.length) ++ t320
    have htail336 : tail336.length = 336 := by dsimp only [tail336]; simp [ht320]
    iDestruct (Entails.of_eq (by
      have h := (p055_tail336_eq (c.ab 0 + 1072#64) cBuf sd.localIdentityPublic.length t320 ht320).symm
      simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h))
      with [hcBuf hcLen ht320Mem] as h1072Mem
    iApply (hfinish (BitVec.ofNat 64 cCap) tail336
      ((if cCap = 0 then emp else ptsTo cBuf .full sd.localIdentityPublic ∗
          ptsToUninit (cBuf + BitVec.ofNat 64 sd.localIdentityPublic.length) (cCap - sd.localIdentityPublic.length) ∗ m.Block cBuf cCap) ∗
       (ptsTo (c.sretPtr + 48#64) .full t320 -∗ SessionTail320Own m.Block (c.sretPtr + 48#64) .full sd))
      htail336 ⟨cCap, hc63, rfl⟩ fun mid336 _ hmid_eq => by
        rcases hmid_eq with hno | rfl; · cases hno
        iStart as [s24 [s32 [hcR htb]]]
        iDestruct (Entails.of_eq (by
          have h := p055_tail336_eq (c.sretPtr + 32#64) cBuf sd.localIdentityPublic.length t320 ht320
          simp only [BitVec.add_assoc, BitVec.reduceAdd] at h; exact h)) with [s32] as [s32a [s40a s48a]]
        iApplyWand htb s48a as hstail; dsimp only [OptSessionStructureOwn]
        rw [show c.sretPtr + 32#64 = (c.sretPtr + 0x18#64) + 8#64 by bv_omega,
            show c.sretPtr + 40#64 = (c.sretPtr + 0x18#64) + 16#64 by bv_omega,
            show c.sretPtr + 48#64 = (c.sretPtr + 0x18#64) + 0x18#64 by bv_omega]
        iApply (p055_pack_ss_from_li m.Block (c.sretPtr + 0x18#64) cBuf cCap sd hsret24_344 hcLe hc63 hcNe hcBnd); iFrame)
    dsimp only [b86Fixed, hpR_prop]; simp only [↓reduceIte]; iFrame

private theorem p055_b83_ok
    (errBox : BitVec 64) (raw368 : List (BitVec 8)) (paCur saCur : Nat)
    (hraw368 : raw368.length = 368) (hres : sessDec c.bs = none)
    (hpa_out : physOut ≤ paCur) (hsa_out : slotsOut ≤ saCur) :
    (□ ctx ∗ (c.errRawBase raw368 (ptsToUninit (c.ab 0 + 1408#64) 368) ∗
      ProstDecodeErrLeOwn m.Block 4 errBox ∗ m.Heap paCur saCur)) ⊢
    c.wp 83 [.i64 errBox, .i64 c.sretPtr] := by
  p055_unfold
  iStart as [#hctx [[ha0 [ha16 [ha1024 [ha1040 [ha1408 [ha1776 [ha1784 [hsret hslice]]]]]]]] [herr hheap]]]
  iDestruct (prostDecodeErrLe_to_box4 m.Block 4 errBox) with [herr] as herr
  iDestruct (Entails.rfl) with [ha0 ha16 ha1024 ha1040 ha1408 ha1776 ha1784 hsret hslice] as hfr
  wp_steps
  v2_call_c (sessDeserSubStack m) 6 g1 g0 (dropGlueDecodeErrorBoxSpec m.Heap m.Block errBox 4 paCur saCur m.freeStackNeed)
    (drop_glue_decode_error_box_atom_ok m errBox 4 paCur saCur c.hpl c.halloc c.hrt c.hm)
    stack (dsimp only [dropGlueDecodeErrorBoxSpec]; exact stk_dropErr m)
  dsimp only [dropGlueDecodeErrorBoxSpec]
  iSplitL [herr hheap]
  · iSplit; · exact rfl
    iFrame
  iIntros hheap
  iDestruct hfr as [ha0 ha16 ha1024 ha1040 ha1408 ha1776 ha1784 hsret hslice]
  iDestruct (Entails.trans c.hro (cst16_off260_extract c.hpl)) with [#hctx] as h260
  rw [cst260_bytes_eq]
  iDestruct (Entails.of_eq (by symm; close_uninit_split :
    ptsToUninit c.sretPtr 368 = (ptsToUninit c.sretPtr 16 ∗ ptsToUninit (c.sretPtr + 16#64) 16 ∗
      ptsToUninit (c.sretPtr + 32#64) 24 ∗ ptsToUninit (c.sretPtr + 56#64) 312))) with [hsret] as [hs0 [hs16 [hs32 hs56]]]
  iDestruct (Entails.rfl) with [ha0 ha16 ha1024 ha1040 ha1408 ha1776 ha1784 hslice hheap hs32 hs56] as hfr2
  wp_steps
  rw [show (p055Cfg pl (sessDeserSubStack m)).symAddr 16 = pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_181AtomId from by
        dsimp only [p055Cfg, v2Cfg, VDec.V2.CallCfg.ofFn, VDec.V2.symAddrOfSigs, sessionRecordDeserMachCFG]; exact BitVec.add_zero _,
      show (p055Cfg pl (sessDeserSubStack m)).symAddr 15 = pl.atomAddr cst16_off260AtomId from by
        dsimp only [p055Cfg, v2Cfg, VDec.V2.CallCfg.ofFn, VDec.V2.symAddrOfSigs, sessionRecordDeserMachCFG]; exact BitVec.add_zero _]
  wp_steps; wp_jump; iClear h260
  iApply (ipm_grab (P := ptsTo c.sretPtr .full (leBytes128 (word128OfBytesLE cst16_off260Atom.bytes 0)) ∗
      ptsTo (c.sretPtr + 16#64) .full (leBytes64 (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_181AtomId)) ∗
      ptsTo (c.sretPtr + BitVec.ofNat 64 (16 + 8)) .full (leBytes64 (BitVec.zeroExtend 64 40#32))))
  iSplitR [hfr2]; · iFrame
  iIntros [hs0 [hs16a hs24a]]
  iDestruct hfr2 as [ha0 ha16 ha1024 ha1040 ha1408 ha1776 ha1784 hslice hheap hs32 hs56]
  iMaterialize hs32 as ⟨%u24, %hu24, hs32⟩
  iMaterialize hs56 as ⟨%t312, %ht312, hs56⟩
  rw [cst16_off260_le128, show c.sretPtr + BitVec.ofNat 64 (16 + 8) = (c.sretPtr + 16#64) + 8#64 by bv_omega,
      show (BitVec.zeroExtend 64 40#32 : BitVec 64) = 40#64 from rfl]
  iDestruct (Entails.of_eq (ptsToU64_pair_eq (c.sretPtr + 16#64) _ 40#64)) with [hs16a hs24a] as hs16p
  iDestruct (pack_deser_err_result m.Block c.sretPtr (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_181AtomId)
    u24 t312 c.hsret368 hu24 ht312) with [hs0 hs16p hs32 hs56] as hresOwn
  iMod (forget_ptsTo (AtomSep.Pure.leBytes128_length _)) with [ha0] as ua0
  iMod (forget_ptsTo hraw368) with [ha1040] as ua1040
  iMod (forget_u64 _ _) with [ha1776] as ua1776
  wp_ret_raw
  iDestruct (Entails.of_eq (by close_uninit_split :
    (ptsToUninit (c.ab 0) 16 ∗ ptsToUninit (c.ab 0 + 16#64) 1008 ∗ ptsToUninit (c.ab 0 + 1024#64) 16 ∗
      ptsToUninit (c.ab 0 + 1040#64) 368 ∗ ptsToUninit (c.ab 0 + 1408#64) 368 ∗
      ptsToUninit (c.ab 0 + 1776#64) 8 ∗ ptsToUninit (c.ab 0 + 1784#64) 24) = ptsToUninit (c.ab 0) 1808))
    with [ua0 ha16 ha1024 ua1040 ha1408 ua1776 ha1784] as hab0
  dsimp only [P055Ctx.retPost, P055Ctx.tailPost, p055RetPost, p055TailPost]; rw [hres]
  iSplitR [hab0]; swap; · iExact hab0
  iExists paCur, saCur; iSplit; · exact ⟨hpa_out, hsa_out⟩
  iFrame

private theorem p055_b79_loop_ok (errBox pBuf : BitVec 64) (paCur saCur : Nat) :
    ∀ (vs : List (List (BitVec 8))) (curPtr : BitVec 64) (F_done : SepProp),
      vs ≠ [] → 24 * vs.length < 2 ^ 63 → curPtr.toNat + 24 * vs.length ≤ 2 ^ 64 →
      ((□ ctx ∗ (ptsToUninit curPtr (24 * vs.length) ∗ m.Heap paCur saCur ∗ F_done)) ⊢
        c.wp 81 [.i64 errBox, .i64 c.sretPtr, .i64 pBuf]) →
      (□ ctx ∗ (RustVecU8SliceOwn m.Block curPtr .full vs ∗ m.Heap paCur saCur ∗ F_done)) ⊢
        c.wp 79 [.i64 (curPtr + 8#64), .i64 (BitVec.ofNat 64 vs.length), .i64 errBox, .i64 c.sretPtr, .i64 pBuf] := by
  intro vs; induction vs with
  | nil => intro _ _ hne; exact False.elim (hne rfl)
  | cons v rest ih =>
    intro curPtr F_done _ hlen24 hcur_bnd hdone81
    dsimp only [P055Ctx.wp]; iStart as [#hctx [hsl [hheap hF]]]
    dsimp only [RustVecU8SliceOwn, RustVecU8Own, ptsToU64]
    iDestruct hsl as [⟨%vCap, %vBuf, %hvPure, hvCap, hvBuf, hvLen, hvRest⟩ hslRest]
    obtain ⟨_hv24, hvLe, hv63, hvNe, hvBnd⟩ := hvPure
    have hb78 : (□ ctx ∗ (ptsToUninit curPtr 24 ∗ RustVecU8SliceOwn m.Block (curPtr + 24#64) .full rest ∗
        m.Heap paCur saCur ∗ F_done)) ⊢
        c.wp 78 [.i64 (BitVec.ofNat 64 (v :: rest).length), .i64 (curPtr + 8#64),
          .i64 errBox, .i64 c.sretPtr, .i64 pBuf] := by
      dsimp only [P055Ctx.wp]; iStart as [#hctx [hu24 [hslR [hheap hF]]]]
      wp_steps
      wp_branch hrem1
      · have hrest_nil : rest = [] := by simpa using bv64_eq_of_eq (by omega) (by decide) hrem1
        subst hrest_nil; dsimp only [RustVecU8SliceOwn]; iClear hslR
        iApply (hdone81); iFrame
      · simp only [AtomSep.conditionHolds_EQ_subPState, beq_eq_false_iff_ne] at hrem1
        have hlen_cons : (v :: rest).length = rest.length + 1 := rfl
        have hrest_ne : rest ≠ [] := fun hnil => by subst hnil; exact hrem1 rfl
        have hsub1 : BitVec.ofNat 64 (v :: rest).length - 1#64 = BitVec.ofNat 64 rest.length := by
          rw [hlen_cons, BitVec.ofNat_add]; bv_omega
        rw [hsub1, show curPtr + BitVec.ofNat 64 (8 + 24) = (curPtr + 24#64) + 8#64 by bv_omega]
        iApply (ih (curPtr + 24#64) (ptsToUninit curPtr 24 ∗ F_done) hrest_ne (by rw [hlen_cons] at hlen24; omega)
          (bv64_add_off_le (tot := 24 * (v :: rest).length) hcur_bnd (off := 24) (by rw [hlen_cons]; omega)) ?_)
        · iFrame
        · iStart as [#hctx [huRest [hheap [hu24 hF]]]]
          iDestruct (u_join curPtr 24 (24 * rest.length)) with [hu24 huRest] as huAll
          rw [show 24 + 24 * rest.length = 24 * (v :: rest).length by rw [hlen_cons]; omega]
          iApply (hdone81); iFrame
    wp_steps
    rw [show BitVec.ofNat 64 (8 + 18446744073709551608) = 0#64 from rfl, BitVec.add_zero]
    wp_steps
    wp_branch hv0
    on_goal 1 =>
      have hvc0 : vCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hv0
      subst hvc0; simp only [↓reduceIte]; iClear hvRest
    on_goal 2 =>
      have hvc_ne : vCap ≠ 0 := fun h0 => by subst h0; simp at hv0
      simp only [hvc_ne, ↓reduceIte]; iDestruct hvRest as [hvBs [hvU hvBlk]]
      iMod (forget_vec_buf vBuf v vCap hvLe hvBnd) with [hvBs hvU] as hvCapU
      iDestruct (Entails.rfl) with [hvCap hvLen hslRest hF] as hfr
      wp_steps; p055_free_block vBuf vCap paCur saCur hvNe hvCapU hvBlk
      wp_jump; iDestruct hfr as [hvCap hvLen hslRest hF]
    all_goals
      iMod (forget_vec_hdr curPtr _ _ _) with [hvCap hvBuf hvLen] as hu24
      iApply (hb78); iFrame

private theorem p055_b76_ok
    (errBox : BitVec 64) (raw368 : List (BitVec 8)) (prev : List (List (BitVec 8))) (paCur saCur : Nat)
    (hraw368 : raw368.length = 368) (hres : sessDec c.bs = none)
    (hpa_out : physOut ≤ paCur) (hsa_out : slotsOut ≤ saCur) :
    (□ ctx ∗ (c.errRawBase raw368 (RustVecVecU8Own m.Block (c.ab 0 + 1408#64) .full prev ∗
        ptsToUninit (c.ab 0 + 0x598#64) 344) ∗
      ProstDecodeErrLeOwn m.Block 4 errBox ∗ m.Heap paCur saCur)) ⊢
    c.wp 76 [.i64 errBox, .i64 c.sretPtr] := by
  p055_unfold
  iStart as [#hctx [[ha0 [ha16 [ha1024 [ha1040 [[hprev ha598] [ha1776 [ha1784 [hsret hslice]]]]]]]] [herr hheap]]]
  dsimp only [RustVecVecU8Own, ptsToU64]
  iDestruct hprev as ⟨%pCap, %pBuf, %hpPure, hpCap, hpBuf, hpLen, hpRest⟩
  obtain ⟨_, hpLe, hp63, hp24c, hpNe, _hpAl, hpBnd⟩ := hpPure
  rw [show (c.ab 0 + 1408#64) + 8#64 = c.ab 0 + 0x588#64 by bv_omega,
      show (c.ab 0 + 1408#64) + 16#64 = c.ab 0 + 0x590#64 by bv_omega]
  let Ftail : SepProp :=
    c.errRawBase raw368 (ptsTo (c.ab 0 + 1408#64) .full (leBytes64 (BitVec.ofNat 64 pCap)) ∗
      ptsTo (c.ab 0 + 0x588#64) .full (leBytes64 pBuf) ∗
      ptsTo (c.ab 0 + 0x590#64) .full (leBytes64 (BitVec.ofNat 64 prev.length)) ∗
      ptsToUninit (c.ab 0 + 0x598#64) 344) ∗ ProstDecodeErrLeOwn m.Block 4 errBox
  have hb81 : (□ ctx ∗ (Ftail ∗ (if pCap = 0 then emp else ptsToUninit pBuf (24 * pCap) ∗ m.Block pBuf (24 * pCap)) ∗
      m.Heap paCur saCur)) ⊢ c.wp 81 [.i64 errBox, .i64 c.sretPtr, .i64 pBuf] := by
    dsimp only [Ftail]; p055_unfold
    iStart as [#hctx [[[ha0 [ha16 [ha1024 [ha1040 [[hpCap [hpBuf [hpLen ha598]]] [ha1776 [ha1784 [hsret hslice]]]]]]]] herr] [hpU hheap]]]
    wp_steps
    wp_branch hcap0
    on_goal 1 =>
      have hp0 : pCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hcap0
      subst hp0; simp only [↓reduceIte]; iClear hpU
    on_goal 2 =>
      have hp_ne0 : pCap ≠ 0 := fun h0 => by subst h0; simp at hcap0
      simp only [hp_ne0, ↓reduceIte]; iDestruct hpU as [hpU hpBlk]
      iDestruct (Entails.rfl) with [ha0 ha16 ha1024 ha1040 hpCap hpBuf hpLen ha598 ha1776 ha1784 hsret hslice herr] as hfr
      wp_steps
      rw [show (BitVec.ofNat 64 pCap + (BitVec.ofNat 64 pCap <<< 1)) <<< 3 = BitVec.ofNat 64 (24 * pCap) from
        BitVec.eq_of_toNat_eq (by rw [mul24_shl_eq (by omega), ofNat64_toNat (by omega)])]
      p055_free_block pBuf (24 * pCap) paCur saCur hpNe hpU hpBlk
      wp_jump; iDestruct hfr as [ha0 ha16 ha1024 ha1040 hpCap hpBuf hpLen ha598 ha1776 ha1784 hsret hslice herr]
    all_goals
      rw [show c.ab 0 + 0x588#64 = (c.ab 0 + 1408#64) + 8#64 by bv_omega,
          show c.ab 0 + 0x590#64 = (c.ab 0 + 1408#64) + 16#64 by bv_omega]
      iMod (forget_vec_hdr (c.ab 0 + 1408#64) _ _ _) with [hpCap hpBuf hpLen] as u1408
      iDestruct (Entails.of_eq (by close_uninit_split :
        (ptsToUninit (c.ab 0 + 1408#64) 24 ∗ ptsToUninit (c.ab 0 + 0x598#64) 344) =
          ptsToUninit (c.ab 0 + 1408#64) 368)) with [u1408 ha598] as ha1408
      p055_apply (p055_b83_ok c errBox raw368 paCur saCur hraw368 hres hpa_out hsa_out)
  wp_steps
  wp_branch hlen0
  · have hp_nil : prev = [] := List.eq_nil_of_length_eq_zero ((ofNat64_eq_zero_iff (by omega)).mp hlen0)
    subst hp_nil
    by_cases hc0 : pCap = 0
    on_goal 1 => subst hc0; simp only [↓reduceIte, List.length_nil]; iClear hpRest
    on_goal 2 =>
      simp only [hc0, ↓reduceIte, List.length_nil, Nat.mul_zero, Nat.sub_zero, BitVec.add_zero]
      iDestruct hpRest as [hslEmpty [hpU hpBlk]]; dsimp only [RustVecU8SliceOwn]; iClear hslEmpty
    all_goals (iApply (hb81); dsimp only [Ftail]; p055_unfold; simp only [↓reduceIte, List.length_nil, emp_sepConj]; (try simp only [hc0, ↓reduceIte]); iFrame)
  · have hp_pos : 0 < prev.length := by by_contra h0; simp [show prev.length = 0 by omega] at hlen0
    have hpc_ne0 : pCap ≠ 0 := by omega
    simp only [hpc_ne0, ↓reduceIte]; iDestruct hpRest as [hsliceP [hpU hpBlk]]
    wp_steps; wp_jump
    iApply (p055_b79_loop_ok c errBox pBuf paCur saCur prev pBuf
      (Ftail ∗ ptsToUninit (pBuf + BitVec.ofNat 64 (24 * prev.length)) (24 * (pCap - prev.length)) ∗
        m.Block pBuf (24 * pCap)) (List.ne_nil_of_length_pos hp_pos) (by omega) (by omega) ?_)
    · dsimp only [Ftail]; p055_unfold; iFrame
    · iStart as [#hctx [huPrev [hheap [hFt [hpU hpBlk]]]]]
      iDestruct (Entails.of_eq (by
        rw [← ptsToUninit_add (by omega), show 24 * prev.length + 24 * (pCap - prev.length) = 24 * pCap by omega] :
        (ptsToUninit pBuf (24 * prev.length) ∗
          ptsToUninit (pBuf + BitVec.ofNat 64 (24 * prev.length)) (24 * (pCap - prev.length))) =
          ptsToUninit pBuf (24 * pCap))) with [huPrev hpU] as hpUAll
      iApply (hb81); simp only [hpc_ne0, ↓reduceIte]; iFrame

private theorem p055_b74_ok
    (errBox : BitVec 64) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (paCur saCur : Nat) (hres : sessDec c.bs = none)
    (hpa_out : physOut ≤ paCur) (hsa_out : slotsOut ≤ saCur) :
    (□ ctx ∗ (c.errBase prev curr ∗ ptsToUninit (c.ab 0 + 1408#64) 368 ∗
      ProstDecodeErrLeOwn m.Block 4 errBox ∗ m.Heap paCur saCur)) ⊢
    c.wp 74 [.i64 errBox, .i64 c.sretPtr] := by
  have h1040 := c.ab0_off (off := 1040) (len := 368) (by omega)
  have h1408 := c.ab0_off (off := 1408) (len := 368) (by omega)
  p055_unfold
  iStart as [#hctx [[ha0 [ha16 [ha1024 [hrec [ha1776 [ha1784 [hsret hslice]]]]]]] [ha1408 [herr hheap]]]]
  iDestruct (reloc_sessionRecordRaw m.Block .full prev curr (c.ab 0 + 1040#64) (c.ab 0 + 1408#64) h1408)
    with [hrec] as ⟨%raw368, %hraw368, ha1040, hrecBack⟩
  iDestruct (Entails.rfl) with [ha0 ha16 ha1024 ha1776 ha1784 hsret hslice herr hheap hrecBack] as hfr1
  wp_steps
  p055_memcpy c.hpl c.hrt raw368 hraw368 (c.ab 0 + 1408#64) (c.ab 0 + 1040#64) h1408 h1040 ha1408 ha1040
  iDestruct hfr1 as [ha0 ha16 ha1024 ha1776 ha1784 hsret hslice herr hheap hrecBack]
  iApplyWand hrecBack ha1408 as hrec1408
  dsimp only [SessionRecordRawOwn]; iDestruct hrec1408 as [%_h1408 [hprev hcurr]]
  rw [show (c.ab 0 + 1408#64) + 0x18#64 = c.ab 0 + 0x598#64 by bv_omega]
  cases curr with
  | none =>
    dsimp only [OptSessionStructureOwn, ptsToU64]
    iDestruct hcurr as ⟨%cTail, %hcPure, hcTag, hcTail⟩; obtain ⟨_, hcTailLen⟩ := hcPure
    wp_steps; wp_branch hcond; swap; · exfalso; simp [vecNoneNicheWord] at hcond
    iMod (forget_u64 _ _) with [hcTag] as u598; iMod (forget_ptsTo hcTailLen) with [hcTail] as u5a0
    rw [show c.ab 0 + BitVec.ofNat 64 (1432 + 8) = (c.ab 0 + 0x598#64) + 8#64 by bv_omega]
    iDestruct (u_join (c.ab 0 + 0x598#64) 8 336) with [u598 u5a0] as ha598
    p055_apply (p055_b76_ok c errBox raw368 prev paCur saCur hraw368 hres hpa_out hsa_out)
  | some sd =>
    dsimp only [OptSessionStructureOwn]
    iDestruct (Entails.of_eq (sessionStructure_eq_head_tail320 m.Block (c.ab 0 + 0x598#64) .full sd))
      with [hcurr] as [%_hc344 [hcli hctail]]
    dsimp only [RustVecU8Own, ptsToU64]
    iDestruct hcli as ⟨%cCap, %cBuf, %hcPure, hcCap, hcBuf, hcLen, hcRest⟩
    obtain ⟨hc24, hcLe, hc63, hcNe, hcBnd⟩ := hcPure
    wp_steps
    wp_branch hcond; · exfalso; rw [AtomSep.conditionHolds_EQ_addPState, ofNat64_add_one_ne_zero hc63] at hcond; cases hcond
    rw [show c.ab 0 + BitVec.ofNat 64 (1432 + 8) = (c.ab 0 + 0x598#64) + 8#64 by bv_omega,
        show c.ab 0 + BitVec.ofNat 64 (1432 + 16) = (c.ab 0 + 0x598#64) + 16#64 by bv_omega,
        show c.ab 0 + BitVec.ofNat 64 (1432 + 24) = (c.ab 0 + 0x598#64) + 0x18#64 by bv_omega]
    simp only [↓reduceIte]
    iDestruct (p055_pack_ss_from_li m.Block (c.ab 0 + 0x598#64) cBuf cCap sd
      (c.ab0_off (off := 1432) (len := 344) (by omega)) hcLe hc63 hcNe hcBnd)
      with [hcCap hcBuf hcLen hcRest hctail] as hss
    iDestruct (Entails.rfl) with [ha0 ha16 ha1024 ha1040 hprev ha1776 ha1784 hsret hslice herr] as hfr2
    wp_steps
    v2_call_c (sessDeserSubStack m) 7 g1 g0 (dropGlueSessionStructureSpec m.Heap m.Block (c.ab 0 + 1432#64) sd paCur saCur m.freeStackNeed)
      (drop_glue_session_structure_atom_ok m (c.ab 0 + 1432#64) sd paCur saCur c.hpl c.halloc c.hrt c.hm)
      stack (dsimp only [dropGlueSessionStructureSpec]; exact stk_dropSS m)
    dsimp only [dropGlueSessionStructureSpec]
    iSplitL [hss hheap]
    · iSplit; · exact rfl
      iFrame
    iIntros [ha598 hheap]; wp_jump
    iDestruct hfr2 as [ha0 ha16 ha1024 ha1040 hprev ha1776 ha1784 hsret hslice herr]
    p055_apply (p055_b76_ok c errBox raw368 prev paCur saCur hraw368 hres hpa_out hsa_out)

private theorem p055_b68_ok
    (errBox msgPtr msgLen fldPtr fldLen : BitVec 64)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (paCur saCur : Nat)
    (hres : sessDec c.bs = none)
    (hpa_push : physOut + mallocPhysCost 128 ≤ paCur) (hsa_push : slotsOut + mallocSlotsCost 128 ≤ saCur) :
    (□ ctx ∗ (c.errBase prev curr ∗
      ptsTo (c.ab 0 + 1408#64) .full (leBytes64 errBox) ∗ ptsToUninit (c.ab 0 + 1416#64) 360 ∗
      ProstDecodeErrLeOwn m.Block 3 errBox ∗ m.Heap paCur saCur)) ⊢
    c.wp 68 [.i64 msgPtr, .i64 msgLen, .i64 fldPtr, .i64 fldLen, .i64 c.sretPtr] := by
  dsimp only [P055Ctx.wp]; iStart as [#hctx [hbase [h1408 [h1416 [herr hheap]]]]]
  dsimp only [ProstDecodeErrLeOwn]; iDestruct herr as ⟨%kindBytes, %cap, %es, %hePure, herr⟩
  obtain ⟨hno, hcap_le, hlen_le⟩ := hePure
  have hbud := prostPushBudget_of_errLe (cap := cap) (len := es.length) (physAvail := paCur) (slotsAvail := saCur)
    hcap_le (fun h0 => hlen_le.1 (List.eq_nil_of_length_eq_zero h0))
    (fun hne => hlen_le.2 (fun h => hne (by simp [h]))) (by split <;> omega) (by split <;> omega)
  let entry : ProstStackEntry := ⟨msgPtr, msgLen, fldPtr, fldLen⟩
  wp_steps
  v2_call_c (sessDeserSubStack m) 2 g5 g0
    (prostDecodeErrorPushCallSpec m.Heap m.Block (c.ab 0 + 1408#64) .full errBox kindBytes cap es entry paCur saCur
      (176 + Nat.max m.mallocStackNeed m.reallocStackNeed))
    (R.hext_m.prost_err_push_ok (c.ab 0 + 1408#64) .full errBox kindBytes cap es entry paCur saCur)
    stack (dsimp only [prostDecodeErrorPushCallSpec]; exact stk_push m)
  dsimp only [prostDecodeErrorPushCallSpec, entry, ptsToU64]
  iSplitL [h1408 herr hheap]
  · iSplit; · exact ⟨rfl, rfl, rfl, rfl, rfl, hbud.1⟩
    iFrame
  iIntros [h1408 [herr hheap]]; wp_steps; wp_jump
  iDestruct (prostDecodeErrLe_after_push m.Block 4 errBox kindBytes cap es entry hno (by omega) hbud.2.1) with [herr] as herr
  iMod (forget_u64 _ _) with [h1408] as u1408
  iDestruct (Entails.of_eq (by close_uninit_split :
    (ptsToUninit (c.ab 0 + 1408#64) 8 ∗ ptsToUninit (c.ab 0 + 1416#64) 360) =
      ptsToUninit (c.ab 0 + 1408#64) 368)) with [u1408 h1416] as ha1408
  iApply (p055_b74_ok c errBox prev curr (prostPushPhysAfter cap es.length paCur) (prostPushSlotsAfter cap es.length saCur)
    hres (by have := hbud.2.2.1; split at this <;> omega) (by have := hbud.2.2.2; split at this <;> omega)); iFrame

private theorem p055_b67_94_ok (is94 : Bool) (errBox : BitVec 64)
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (paCur saCur : Nat)
    (hres : sessDec c.bs = none)
    (hpa_push : physOut + mallocPhysCost 128 ≤ paCur) (hsa_push : slotsOut + mallocSlotsCost 128 ≤ saCur) :
    (□ ctx ∗ (c.errBase prev curr ∗ ptsToUninit (c.ab 0 + 1408#64) 368 ∗
      ProstDecodeErrLeOwn m.Block 3 errBox ∗ m.Heap paCur saCur)) ⊢
    c.wp (if is94 then 94 else 67) [.i64 errBox, .i64 c.sretPtr] := by
  dsimp only [P055Ctx.wp]; iStart as [#hctx [hbase [ha1408 [herr hheap]]]]
  iDestruct (Entails.of_eq (by symm; close_uninit_split :
    ptsToUninit (c.ab 0 + 1408#64) 368 =
      (ptsToUninit (c.ab 0 + 1408#64) 8 ∗ ptsToUninit (c.ab 0 + 1416#64) 360)))
    with [ha1408] as [h1408 h1416]
  cases is94 <;>
    (wp_steps; wp_jump; iApply (p055_b68_ok c errBox _ _ _ _ prev curr paCur saCur hres hpa_push hsa_push); iFrame)

private theorem p055_b66_72_ok (is66 : Bool) (kindWord : BitVec 64) (tail40 : List (BitVec 8))
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (paCur saCur : Nat)
    (ht40 : tail40.length = 40) (hno : ProstKindNonOwning (leBytes64 kindWord ++ tail40))
    (hres : sessDec c.bs = none)
    (hpa_from : (if is66 then physOut + mallocPhysCost 72 + mallocPhysCost 128 else physOut + mallocPhysCost 72) ≤ paCur)
    (hsa_from : (if is66 then slotsOut + mallocSlotsCost 72 + mallocSlotsCost 128 else slotsOut + mallocSlotsCost 72) ≤ saCur) :
    (□ ctx ∗ (c.errBase prev curr ∗ ptsToUninit (c.ab 0 + 1408#64) 8 ∗ ptsTo (c.ab 0 + 1416#64) .full tail40 ∗
      ptsToUninit (c.ab 0 + 1456#64) 320 ∗ m.Heap paCur saCur)) ⊢
    c.wp (if is66 then 66 else 72) [.i64 kindWord, .i64 c.sretPtr] := by
  have hlen48 : (leBytes64 kindWord ++ tail40).length = 48 := by simp [ht40]
  dsimp only [P055Ctx.wp]; iStart as [#hctx [hbase [h1408 [h1416 [h1456 hheap]]]]]
  have hj := ptsTo_join_u64 (c.ab 0 + 1408#64) kindWord tail40 (by omega)
  rw [show (c.ab 0 + 1408#64) + 8#64 = c.ab 0 + 1416#64 by bv_omega] at hj
  have hpa72 : mallocPhysCost 72 ≤ paCur := by split at hpa_from <;> omega
  have hsa72 : mallocSlotsCost 72 ≤ saCur := by split at hsa_from <;> omega
  cases is66 <;> (
    wp_steps; iDestruct (Entails.of_eq hj) with [h1408 h1416] as h48
    p055_call_err_from (leBytes64 kindWord ++ tail40) paCur saCur (c.ab0_off (off := 1408) (len := 48) (by omega)) hlen48
    wp_jump; iMod (forget_ptsTo hlen48) with [h48] as u48
    rw [show c.ab 0 + 1456#64 = (c.ab 0 + 1408#64) + 48#64 by bv_omega]
    iDestruct (u_join (c.ab 0 + 1408#64) 48 320) with [u48 h1456] as ha1408)
  · wp_steps; wp_jump; iDestruct (prostDecodeErrLe_of_inner0 m.Block 4 errBox _ hno) with [herr] as herr
    iApply (p055_b74_ok c errBox prev curr (paCur - mallocPhysCost 72) (saCur - mallocSlotsCost 72)
      hres (by simp at hpa_from; omega) (by simp at hsa_from; omega)); iFrame
  · iDestruct (prostDecodeErrLe_of_inner0 m.Block 3 errBox _ hno) with [herr] as herr
    iApply (p055_b67_94_ok c false errBox prev curr (paCur - mallocPhysCost 72) (saCur - mallocSlotsCost 72)
      hres (by simp at hpa_from; omega) (by simp at hsa_from; omega)); iFrame

private theorem p055_b85_88_ok (is85 : Bool) (errBox : BitVec 64) (pad8 : List (BitVec 8))
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (paCur saCur : Nat)
    (hpad8 : pad8.length = 8) (hres : sessDec c.bs = none)
    (hpa : (if is85 then physOut + mallocPhysCost 128 else physOut) ≤ paCur)
    (hsa : (if is85 then slotsOut + mallocSlotsCost 128 else slotsOut) ≤ saCur) :
    (□ ctx ∗ (c.errBase prev curr ∗ ptsTo (c.ab 0 + 1408#64) .full (leBytes64 1#64) ∗
      ptsTo (c.ab 0 + 1416#64) .full (leBytes64 errBox) ∗ ptsTo (c.ab 0 + 1424#64) .full pad8 ∗
      ptsToUninit (c.ab 0 + 1432#64) 344 ∗
      ProstDecodeErrLeOwn m.Block (if is85 then 3 else 4) errBox ∗ m.Heap paCur saCur)) ⊢
    c.wp (if is85 then 85 else 88) [.i64 c.sretPtr] := by
  dsimp only [P055Ctx.wp]; iStart as [#hctx [hbase [h1408 [h1416 [h1424 [h1432 [herr hheap]]]]]]]
  cases is85 <;> (
    wp_steps; wp_jump
    iMod (p055_forget_u368_24 (c.ab 0) 1#64 errBox hpad8) with [h1408 h1416 h1424 h1432] as ha1408)
  · iApply (p055_b74_ok c errBox prev curr paCur saCur hres hpa hsa); iFrame
  · iApply (p055_b67_94_ok c false errBox prev curr paCur saCur hres hpa hsa); iFrame

end P055Proofs1

set_option hygiene false in
local macro "p055_b0_prologue" abVal:term:max hroV:term:max hplV:term:max : tactic => `(tactic| (
  iDestruct (Entails.trans $hroV (cst16_off250_extract $hplV)) with [#hctx] as h250
  iDestruct (Entails.of_eq (by symm; close_uninit_split :
    ptsToUninit ($abVal) 1808 = (ptsToUninit ($abVal) 8 ∗ ptsToUninit ($abVal + 8#64) 8 ∗
      ptsToUninit ($abVal + 16#64) 1008 ∗ ptsToUninit ($abVal + 1024#64) 8 ∗ ptsToUninit ($abVal + 1032#64) 8 ∗
      ptsToUninit ($abVal + 1040#64) 8 ∗ ptsToUninit ($abVal + 1048#64) 8 ∗ ptsToUninit ($abVal + 1056#64) 16 ∗
      ptsToUninit ($abVal + 1072#64) 704 ∗ ptsToUninit ($abVal + 1776#64) 8 ∗ ptsToUninit ($abVal + 1784#64) 24)))
    with [hab0] as [u0 [u8 [u16 [u1024 [u1032 [u1040 [u1048 [u1056 [u1072 [u1776 u1784]]]]]]]]]]
  iDestruct (Entails.rfl) with [u16 u1072 u1784 hsret hslice hheap] as hfr
  generalize hraw250 : cst16_off250Atom.bytes = raw250
  have hraw250_len : raw250.length = 16 := by rw [← hraw250]; decide
  wp_steps
  rw [show (p055Cfg pl (sessDeserSubStack m)).symAddr 12 = pl.atomAddr cst16_off250AtomId from by
    dsimp only [p055Cfg, v2Cfg, VDec.V2.CallCfg.ofFn, VDec.V2.symAddrOfSigs, sessionRecordDeserMachCFG]; exact BitVec.add_zero _]
  wp_step; generalize hw250 : word128OfBytesLE raw250 0 = w250; iClear h250
  wp_step; wp_step; wp_step
  iMod (forget_u64 _ _) with [u0] as u0f
  iDestruct (u_join ($abVal) 8 8) with [u0f u8] as u0_16
  wp_steps_off; subst hw250; subst hraw250
  iDestruct hfr as [u16 [u1072 [u1784 [hsret [hslice hheap]]]]]))

private theorem p055_empty_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (physAvail slotsAvail codecPhys codecSlots : Nat)
    (hpl : ProtocolPlacementCore pl) (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr sessionRecordDeserializeAtom.id) ctx
      (sessionRecordDeserializeSpec m sessDec sretPtr slicePtr dqSlice [] physAvail slotsAvail codecPhys codecSlots) := by
  refine p055_lift_v2_mod16 m sretPtr slicePtr 0
    (sretPtr.toNat + 368 ≤ 2 ^ 64 ∧ slicePtr.toNat + 0 ≤ 2 ^ 64 ∧ 0 ≤ FILE_CAP ∧
      codecPhys ≤ physAvail ∧ codecSlots ≤ slotsAvail)
    (ptsToUninit sretPtr 368 ∗ ptsTo slicePtr dqSlice [] ∗ m.Heap physAvail slotsAvail)
    (p055TailPost m sretPtr slicePtr dqSlice [] (physAvail - codecPhys) (slotsAvail - codecSlots) [])
    hpl hsess fun ab hab ⟨hsret368, _, _, _, _⟩ => ?_
  iStart as [#hctx [[hsret [hslice hheap]] hab0]]
  p055_b0_prologue (ab 0) hro hpl
  wp_branch hlen0; swap; · exfalso; simp at hlen0
  iDestruct (Entails.of_eq (by symm; close_uninit_split :
    ptsToUninit (ab 0 + 16#64) 1008 = (ptsToUninit (ab 0 + 16#64) 336 ∗
      ptsToUninit (ab 0 + 352#64) 336 ∗ ptsToUninit (ab 0 + 688#64) 336))) with [u16] as [u16 [u352 u688]]
  iMod (forget_ptsTo (AtomSep.Pure.leBytes128_length _)) with [u0_16] as ua0
  iMod (p055_forget_slice16 (ab 0) _ _) with [u1024 u1032] as ua1024
  rw [show ab 0 + 1048#64 = (ab 0 + 1040#64) + 8#64 by bv_omega]
  iMod (forget_u64_pair (ab 0 + 1040#64) _ _) with [u1040 u1048] as ua1040
  iMod (forget_ptsTo (AtomSep.Pure.leBytes128_length _)) with [u1056] as ua1056
  iMod (forget_u64 _ _) with [u1776] as ua1776
  iDestruct (Entails.of_eq (by close_uninit_split :
    (ptsToUninit (ab 0 + 1024#64) 16 ∗ ptsToUninit (ab 0 + 1040#64) 16 ∗ ptsToUninit (ab 0 + 1056#64) 16 ∗
      ptsToUninit (ab 0 + 1072#64) 704 ∗ ptsToUninit (ab 0 + 1776#64) 8 ∗ ptsToUninit (ab 0 + 1784#64) 24) =
    ptsToUninit (ab 0 + 1024#64) 784)) with [ua1024 ua1040 ua1056 u1072 ua1776 u1784] as ua1024All
  iMaterialize u16 as ⟨%uA, %huA, ha16⟩; wp_steps; wp_jump
  iApply (p055_b60_ok m hpl hrt ab hab sretPtr slicePtr dqSlice [] [] none 0 8#64 vecNoneNicheWord uA emp
    physAvail slotsAvail (physAvail - codecPhys) (slotsAvail - codecSlots)
    hsret368 rfl huA (Nat.sub_le _ _) (Nat.sub_le _ _) rfl ?_)
  · iSplitL []; · iExact #hctx
    iFrame
  · intro mid336 hmid _
    iStart as [s0 [s8 [s16 [s24 [s32 hemp]]]]]; iClear hemp; dsimp only [SessionRecordDeserResultOwn]
    rw [show sretPtr + BitVec.ofNat 64 (16 + 8) = sretPtr + 0x18#64 by bv_omega,
        show sretPtr + 32#64 = (sretPtr + 0x18#64) + 8#64 by bv_omega]
    iDestruct (p055_pack_opt_none m.Block (sretPtr + 0x18#64) mid336
      (bv64_add_off_le hsret368 (off := 24) (len := 344) (by omega)) hmid) with [s24 s32] as hcurr
    iApply (p055_pack_rec_ok m.Block sretPtr 8#64 0 [] none hsret368 (Nat.le_refl _) (by decide)
      (by decide) (by decide) (by decide) (by decide))
    simp only [↓reduceIte, List.length_nil]; iFrame

/-! ## 3. Tag `2` (`previous_sessions: Vec<Vec<u8>>`) Handler (`b21..b25`, `b90`, `b92..b93`) -/

section P055Proofs2
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  {physOut slotsOut : Nat} {R : RecordDeserEnv onExit pl ctx m physOut slotsOut}
  (c : P055Ctx (ctx := ctx) m R)

private theorem p055_tag2_b25_ok
    (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (valBs bs2 : List (BitVec 8)) (newCap : Nat) (newBuf : BitVec 64) (pa2 sa2 : Nat)
    (hlt_n : prev.length < newCap) (hn63 : newCap < 2 ^ 63) (hn24 : 24 * newCap < 2 ^ 63)
    (hnNe : newBuf ≠ 0#64) (hnAl : newBuf.toNat % 8 = 0) (hnBnd : newBuf.toNat + 24 * newCap ≤ 2 ^ 64)
    (hk27 : c.loopState (prev ++ [valBs]) curr bs2 pa2 sa2 ⊢ c.wp27) :
    c.tag2State newCap newBuf prev curr valBs bs2 pa2 sa2 ⊢
    c.wp 25 [.i64 (BitVec.ofNat 64 prev.length), .i64 24#64, .i64 c.sretPtr,
      .i64 1#64, .i64 8#64, .i64 vecNoneNicheWord] := by
  have ⟨_, _, _, h1040_24, h1040_368⟩ := p055_ab0_1040_props c.hab
  let elemEnd := newBuf + BitVec.ofNat 64 (24 * prev.length)
  have helem24 : elemEnd.toNat + 24 ≤ 2 ^ 64 := bv64_add_off_le hnBnd (by omega)
  p055_unfold
  iStart as [#hctx [ha0 [ha16 [hpCap [hpBuf [hpLen [hslP [hpU [hpBlk [hcurr [ha1408 [hcur [hval [hsret [hslice hheap]]]]]]]]]]]]]]]
  iDestruct (unpack_vec_u8 m.Block (c.ab 0 + 1784#64) valBs) with [hval] as ⟨%vCap, %vBuf, %hvPure, hvCap, hvBuf, hvLen, hvRest⟩
  obtain ⟨_, hvLe, hv63, hvNe, hvBnd⟩ := hvPure
  iDestruct (Entails.of_eq (by
    rw [show 24 * (newCap - prev.length) = 24 + 24 * (newCap - (prev.length + 1)) by omega,
        ptsToUninit_add (addr := elemEnd) (m := 24) (by omega),
        ptsToUninit_add (addr := elemEnd) (m := 16) (n := 8) (by omega),
        show elemEnd + 24#64 = newBuf + BitVec.ofNat 64 (24 * (prev.length + 1)) by dsimp only [elemEnd]; bv_omega,
        sepConj_assoc] :
    ptsToUninit elemEnd (24 * (newCap - prev.length)) =
      (ptsToUninit elemEnd 16 ∗ ptsToUninit (elemEnd + 16#64) 8 ∗
        ptsToUninit (newBuf + BitVec.ofNat 64 (24 * (prev.length + 1))) (24 * (newCap - (prev.length + 1))))))
    with [hpU] as [he0 [he16 hpU']]
  iDestruct (Entails.of_eq (ptsTo_u128_eq_pair64 (c.ab 0 + 1784#64) (BitVec.ofNat 64 vCap) vBuf)) with [hvCap hvBuf] as hvPair
  rw [show (c.ab 0 + 1784#64) + 16#64 = c.ab 0 + 1800#64 by bv_omega]
  generalize hraw16_eq : leBytes128 (vBuf ++ BitVec.ofNat 64 vCap) = raw16
  have hraw16_len : raw16.length = 16 := by rw [← hraw16_eq]; exact AtomSep.Pure.leBytes128_length _
  iDestruct (Entails.rfl) with [ha0 ha16 hpCap hslP hpU' hpBlk hcurr ha1408 hcur hvRest hsret hslice hheap] as hfr
  wp_steps_off
  rw [show newBuf + BitVec.ofNat 64 prev.length * 24#64 = elemEnd by dsimp only [elemEnd]; bv_omega]
  wp_steps_off; wp_jump; subst hraw16_eq
  rw [AtomSep.Pure.word128OfBytesLE_leBytes128]
  iDestruct hfr as [ha0 ha16 hpCap hslP hpU' hpBlk hcurr ha1408 hcur hvRest hsret hslice hheap]
  iMod (forget_ptsTo (AtomSep.Pure.leBytes128_length _)) with [hvPair] as uv0
  iMod (forget_u64 _ _) with [hvLen] as uv16
  rw [show c.ab 0 + 1800#64 = (c.ab 0 + 1784#64) + 16#64 by bv_omega]
  iDestruct (u_join (c.ab 0 + 1784#64) 16 8) with [uv0 uv16] as ha1784
  iDestruct (Entails.of_eq (ptsTo_u128_eq_pair64 elemEnd (BitVec.ofNat 64 vCap) vBuf).symm) with [he0] as [ec eb]
  have hpv := pack_rustVecU8Src (block := m.Block) (ptr := elemEnd) (bufPtr := vBuf)
    (dq := .full) (cap := vCap) (bs := valBs) ⟨helem24, hvLe, hv63, hvNe, hvBnd⟩
  simp only [↓reduceIte, ptsToU64] at hpv
  iDestruct (hpv) with [ec eb he16 hvRest] as heVec
  iDestruct (show RustVecU8Own m.Block elemEnd .full valBs ⊢ RustVecU8SliceOwn m.Block elemEnd .full [valBs] by
    dsimp only [RustVecU8SliceOwn]; rw [sepConj_emp]; exact Entails.rfl) with [heVec] as heSlice
  iDestruct (Entails.of_eq (rustVecU8SliceOwn_append m.Block .full prev [valBs] newBuf (by omega)).symm)
    with [hslP heSlice] as hslAll
  have hnc_ne : newCap ≠ 0 := by omega
  have hpr := p055_pack_rec_ok m.Block (c.ab 0 + 1040#64) newBuf newCap (prev ++ [valBs]) curr
    h1040_368 (by simp; omega) hn63 hn24 hnNe hnAl hnBnd
  simp only [hnc_ne, ↓reduceIte, List.length_append, List.length_singleton, sepConj_assoc,
    show (c.ab 0 + 1040#64) + 8#64 = c.ab 0 + 0x418#64 by bv_omega,
    show (c.ab 0 + 1040#64) + 16#64 = c.ab 0 + 0x420#64 by bv_omega] at hpr
  rw [show c.ab 0 + BitVec.ofNat 64 (1040 + 24) = (c.ab 0 + 1040#64) + 0x18#64 by bv_omega,
      show BitVec.ofNat 64 prev.length + 1#64 = BitVec.ofNat 64 (prev.length + 1) by simp [BitVec.ofNat_add]]
  iDestruct (hpr) with [hpCap hpBuf hpLen hslAll hpU' hpBlk hcurr] as hrecOut
  p055_apply (hk27)

private theorem p055_tag2_realloc_b24
    (bs2 valBs : List (BitVec 8)) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (pCap : Nat) (pBuf : BitVec 64) (pa1 sa1 : Nat)
    (heq_len : prev.length = pCap) (hc_pos : 0 < pCap) (hprev_cap : prev.length ≤ FILE_CAP)
    (hpNe : pBuf ≠ 0#64) (hpBnd : pBuf.toNat + 24 * pCap ≤ 2 ^ 64)
    (hpa1 : R.grow24P pCap ≤ pa1) (hsa1 : R.grow24S pCap ≤ sa1)
    (hk_loop : c.loopState (prev ++ [valBs]) curr bs2 (pa1 - R.grow24P pCap) (sa1 - R.grow24S pCap) ⊢ c.wp27) :
    c.tag2State pCap pBuf prev curr valBs bs2 pa1 sa1 ⊢
    c.wp 24 [.i64 (BitVec.ofNat 64 prev.length), .i64 24#64, .i64 c.sretPtr,
      .i64 1#64, .i64 8#64, .i64 vecNoneNicheWord] := by
  have ⟨h1040_nz, h1040_al, h1040_16, _, _⟩ := p055_ab0_1040_props c.hab
  have hpc_fc : pCap ≤ FILE_CAP := heq_len ▸ hprev_cap
  obtain ⟨hgt_n, hn63, hn24, _⟩ := grow24_file_cap_bounds hpc_fc
  p055_unfold
  iStart as [#hctx [ha0 [ha16 [hpCap [hpBuf [hpLen [hslP [hpU [hpBlk [hcurr [ha1408 [hcur [hval [hsret [hslice hheap]]]]]]]]]]]]]]]
  iDestruct (vecU8Slice_to_raw m.Block .full prev pBuf (by rw [heq_len]; exact hpBnd))
    with [hslP] as ⟨%rawPrev, %hraw_len, hrawPrev, hrawBack⟩
  iDestruct (Entails.rfl) with [ha0 ha16 hpLen hcurr ha1408 hcur hval hsret hslice hrawBack] as hfr2
  wp_steps
  v2_call_c (sessDeserSubStack m) 3 g1 g0
    (uGrow24ReallocSpec R.Heap m.Block m.reallocStackNeed (R.grow24P pCap) (R.grow24S pCap)
      (c.ab 0 + 1040#64) pBuf pCap rawPrev pa1 sa1)
    (R.grow_24_realloc_ok (c.ab 0 + 1040#64) pBuf pCap rawPrev pa1 sa1)
    stack (dsimp only [uGrow24ReallocSpec]; exact stk_growR m)
  dsimp only [uGrow24ReallocSpec, ptsToU64]
  iSplitL [hpCap hpBuf hrawPrev hpU hpBlk hheap]
  · iSplit; · exact ⟨rfl, h1040_nz, h1040_al, h1040_16, hc_pos, hpc_fc, hpNe, by omega, hpa1, hsa1⟩
    rw [show (c.ab 0 + 1040#64) + 8#64 = c.ab 0 + 0x418#64 by bv_omega,
        show 24 * pCap - rawPrev.length = 24 * (pCap - prev.length) by omega,
        show rawPrev.length = 24 * prev.length from hraw_len]; iFrame
  iIntros ⟨%newBuf, %hnbPure, hpCap, hpBuf, hrawNew, hpU, hpBlk, hheap⟩
  obtain ⟨hnewNe, hnewAl16, _, hnewBnd⟩ := hnbPure; wp_jump
  iDestruct hfr2 as [ha0 ha16 hpLen hcurr ha1408 hcur hval hsret hslice hrawBack]
  rw [show c.ab 0 + 1040#64 + 8#64 = c.ab 0 + 0x418#64 by bv_omega,
      show c.ab 0 + BitVec.ofNat 64 (1040 + 24) = (c.ab 0 + 1040#64) + 0x18#64 by bv_omega]
  iDestruct (vecU8Slice_of_raw m.Block .full prev newBuf rawPrev (by rw [heq_len]; omega))
    with [hrawNew hrawBack] as hslNew
  rw [hraw_len, show 24 * rawVecGrowOne24Cap pCap - 24 * prev.length = 24 * (rawVecGrowOne24Cap pCap - prev.length) by omega]
  p055_apply (p055_tag2_b25_ok c prev curr valBs bs2 (rawVecGrowOne24Cap pCap) newBuf
    (pa1 - R.grow24P pCap) (sa1 - R.grow24S pCap) (by omega) hn63 hn24 hnewNe (by omega) hnewBnd hk_loop)

private theorem p055_tag2_b21_ok (wt : WireType)
    (bs1 : List (BitVec 8)) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData) (paCur saCur : Nat)
    (hprev_cap : prev.length ≤ FILE_CAP)
    (hbs1_le : bs1.length ≤ c.bs.length) (hbs1_drop : bs1 = c.bs.drop (c.bs.length - bs1.length))
    (hpa_in : R.recordFieldP (prev, curr) 2 wt bs1 ≤ paCur)
    (hsa_in : R.recordFieldS (prev, curr) 2 wt bs1 ≤ saCur)
    (herr : mergeRecordField (prev, curr) 2 wt bs1 = none →
      sessDec c.bs = none ∧
      R.floorP ≤ paCur - R.recordFieldP (prev, curr) 2 wt bs1 ∧
      R.floorS ≤ saCur - R.recordFieldS (prev, curr) 2 wt bs1)
    (hk_b27 : ∀ (valBs bs2 : List (BitVec 8)) (paNext saNext : Nat),
      mergeRecordField (prev, curr) 2 wt bs1 = some ((prev ++ [valBs], curr), bs2) →
      bs2.length ≤ c.bs.length → bs2 = c.bs.drop (c.bs.length - bs2.length) →
      paCur - R.recordFieldP (prev, curr) 2 wt bs1 ≤ paNext →
      saCur - R.recordFieldS (prev, curr) 2 wt bs1 ≤ saNext →
      c.loopState (prev ++ [valBs]) curr bs2 paNext saNext ⊢ c.wp27) :
    c.loopState prev curr bs1 paCur saCur ⊢
    c.wp 21 [.i64 (BitVec.ofNat 64 wt.toNat), .i64 1#64, .i64 24#64, .i64 c.sretPtr, .i64 8#64, .i64 vecNoneNicheWord] := by
  have ⟨h1040_nz, h1040_al, h1040_16, _, _⟩ := p055_ab0_1040_props c.hab
  have ⟨hsumP, hsumS⟩ := R.err_sum_eq
  p055_unfold; iStart as [#hctx [ha0 [ha16 [hrec [ha1408 [hcur [ha1784 [hsret [hslice hheap]]]]]]]]]
  wp_steps
  wp_branch hne_ld
  · have hwt_ne : wt ≠ .lengthDelimited := fun h => by
      subst h; simp [WireType.toNat, AtomSep.conditionHolds_NE_subPState] at hne_ld
    obtain ⟨hres_n, hpa_n, hsa_n⟩ := herr (by simp [mergeRecordField, mergeBytes, hwt_ne])
    simp only [RecordDeserEnv.recordFieldP, RecordDeserEnv.recordFieldS] at hpa_in hsa_in hpa_n hsa_n
    obtain ⟨hb72p, hb72s⟩ := R.bytes_ge_err72 wt bs1
    iDestruct (R.exit_err_from_heap (paCur := paCur) (saCur := saCur)
      (by clear *- hsumP hb72p hpa_in hpa_n; omega) (by clear *- hsumS hb72s hsa_in hsa_n; omega))
      with [hheap] as ⟨%paE, %saE, %hpaE, hheap⟩; obtain ⟨hpaE, hsaE⟩ := hpaE
    p055_split_wt_1408
    iDestruct (Entails.rfl) with [ha0 ha16 ha1024 hrec h1456 ha1776 ha1784 hsret hslice] as hfr
    wp_steps
    rw [show c.ab 0 + 1416#64 = (c.ab 0 + 1408#64) + 8#64 by bv_omega,
        show c.ab 0 + 1417#64 = (c.ab 0 + 1408#64) + 9#64 by bv_omega,
        show c.ab 0 + 1418#64 = (c.ab 0 + 1408#64) + 10#64 by bv_omega]
    iDestruct (pack_kind_wt (c.ab 0 + 1408#64) (BitVec.truncate 8 (BitVec.ofNat 64 wt.toNat)) (BitVec.truncate 8 2#32) ht38)
      with [h1408 h1416 h1417 h1418] as ⟨%kb, %hkbP, h48⟩
    p055_call_err_from kb paE saE (c.ab0_off (off := 1408) (len := 48) (by omega)) hkbP.1
    wp_jump; iDestruct hfr as [ha0 ha16 ha1024 hrec h1456 ha1776 ha1784 hsret hslice]
    iDestruct (prostDecodeErrLe_of_inner0 m.Block 3 errBox kb hkbP.2) with [herr] as herr
    iMod (forget_ptsTo hkbP.1) with [h48] as u48
    rw [show c.ab 0 + 1456#64 = (c.ab 0 + 1408#64) + 48#64 by bv_omega]
    iDestruct (u_join (c.ab 0 + 1408#64) 48 320) with [u48 h1456] as ha1408
    p055_apply (p055_b67_94_ok c true errBox prev curr (paE - mallocPhysCost 72) (saE - mallocSlotsCost 72) hres_n (by omega) (by omega))
  · have hwt_eq : wt = .lengthDelimited := by
      cases wt <;> first | rfl | (exfalso; simp [WireType.toNat, AtomSep.conditionHolds_NE_subPState] at hne_ld; done)
    subst hwt_eq
    simp only [RecordDeserEnv.recordFieldP, RecordDeserEnv.recordFieldS] at hpa_in hsa_in
    iDestruct (Entails.of_eq (by symm; close_uninit_split :
      ptsToUninit (c.ab 0 + 1784#64) 24 =
        (ptsToUninit (c.ab 0 + 1784#64) 16 ∗ ptsToUninit (c.ab 0 + 1800#64) 8)))
      with [ha1784] as [h1784_16 h1800]
    iDestruct (Entails.rfl) with [ha0 ha16 hrec ha1408 hsret] as hfr1
    wp_steps_off
    have hv0_pack := pack_empty_vec_u8 m.Block (c.ab 0 + 1784#64) (c.ab0_off (off := 1784) (len := 24) (by omega))
    simp only [ptsToU64, show (c.ab 0 + 1784#64) + 8#64 = c.ab 0 + BitVec.ofNat 64 (1784 + 8) by bv_omega,
      show (c.ab 0 + 1784#64) + 16#64 = c.ab 0 + 1800#64 by bv_omega] at hv0_pack
    iApply (ipm_grab (P := RustVecU8Own m.Block (c.ab 0 + 1784#64) .full []))
    iSplitR [hfr1 hcur hslice hheap]; · iApply (hv0_pack); iFrame
    iIntros hvec0
    v2_call_c (sessDeserSubStack m) 9 g3 g1
      (uSubBytesMergeSpec R.Heap m.Block R.ErrHeap m.mallocStackNeed m.reallocStackNeed m.freeStackNeed
        R.errPushP R.errPushS R.bytesP R.bytesS .lengthDelimited
        (c.ab 0 + 1784#64) (c.ab 0 + 1776#64) (c.ab 0 + 1024#64) c.slicePtr c.dqSlice [] c.bs bs1 paCur saCur)
      (R.sub_bytes_merge_ok .lengthDelimited (c.ab 0 + 1784#64) (c.ab 0 + 1776#64) (c.ab 0 + 1024#64)
        c.slicePtr c.dqSlice [] c.bs bs1 paCur saCur)
      stack (dsimp only [uSubBytesMergeSpec]; exact stk_bytes m)
    dsimp only [uSubBytesMergeSpec]
    iSplitL [hvec0 hcur hslice hheap]
    · iSplit; · exact ⟨rfl, rfl, rfl, hbs1_le, hbs1_drop, c.hbs_cap, c.hbnd, by omega, by omega⟩
      iFrame
    iIntros %r_bm hbmPost; iDestruct hfr1 as [ha0 ha16 hrec ha1408 hsret]
    cases hm_b : mergeBytes .lengthDelimited bs1 with
    | none =>
      dsimp only
      obtain ⟨hres_n, hpa_n, hsa_n⟩ := herr (by simp [mergeRecordField, hm_b])
      simp only [RecordDeserEnv.recordFieldP, RecordDeserEnv.recordFieldS] at hpa_n hsa_n
      iDestruct hbmPost as [hvecE [hbp [hslU [hslice [herr hheap]]]]]
      iDestruct (prostDecodeErrLe_of_err0 m.Block 3 r_bm) with [herr] as herr
      iDestruct (prostDecodeErrLe_peek_nz m.Block 3 r_bm) with [herr] as [%herr_nz herr]
      wp_branch hnz; swap; · exfalso; exact herr_nz (bne_eq_false_iff_eq.mp hnz)
      iDestruct (R.exit_err_from_tier (t := 0)
        (errPIn := paCur - R.bytesP .lengthDelimited bs1 + R.errPushP)
        (errSIn := saCur - R.bytesS .lengthDelimited bs1 + R.errPushS)
        (by decide) (by clear *- hpa_in hpa_n; omega) (by clear *- hsa_in hsa_n; omega))
        with [hheap] as ⟨%paE, %saE, %hpaE, hheap⟩; obtain ⟨hpaE, hsaE⟩ := hpaE
      dsimp only [RustVecU8Own, ptsToU64]
      iDestruct hvecE as ⟨%vCap, %vBuf, %hvPure, hvCap, hvBuf, hvLen, hvRest⟩
      obtain ⟨_, hvLe, hv63, hvNe, hvBnd⟩ := hvPure
      wp_steps_off
      wp_branch hv0
      on_goal 1 =>
        have hvc0 : vCap = 0 := (ofNat64_eq_zero_iff (by omega)).mp hv0
        subst hvc0; simp only [↓reduceIte]; iClear hvRest
      on_goal 2 =>
        have hvc_ne : vCap ≠ 0 := fun h0 => by subst h0; simp at hv0
        simp only [hvc_ne, ↓reduceIte]; iDestruct hvRest as [hvBs [hvU hvBlk]]
        iMod (forget_vec_buf vBuf [] vCap hvLe hvBnd) with [hvBs hvU] as hvCapU
        iDestruct (Entails.rfl) with [ha0 ha16 hslU hrec ha1408 hbp hvCap hvLen hsret hslice herr] as hfr2
        wp_steps_off; rw [show c.ab 0 + BitVec.ofNat 64 (1784 + 8) = c.ab 0 + 1792#64 by bv_omega]; wp_steps
        p055_free_block vBuf vCap paE saE hvNe hvCapU hvBlk
        wp_steps; wp_jump; iDestruct hfr2 as [ha0 ha16 hslU hrec ha1408 hbp hvCap hvLen hsret hslice herr]
        rw [show c.ab 0 + 1792#64 = c.ab 0 + BitVec.ofNat 64 (1784 + 8) by bv_omega]
      all_goals
        rw [show c.ab 0 + BitVec.ofNat 64 (1784 + 8) = (c.ab 0 + 1784#64) + 8#64 by bv_omega,
            show c.ab 0 + BitVec.ofNat 64 (1784 + 16) = (c.ab 0 + 1784#64) + 16#64 by bv_omega]
        iMod (forget_vec_hdr (c.ab 0 + 1784#64) _ _ _) with [hvCap hvBuf hvLen] as ha1784
        p055_apply (p055_b67_94_ok c true r_bm prev curr paE saE hres_n hpaE hsaE)
    | some p =>
      rcases p with ⟨valBs, bs2⟩; dsimp only
      have hmrf_s : mergeRecordField (prev, curr) 2 .lengthDelimited bs1 = some ((prev ++ [valBs], curr), bs2) := by
        simp [mergeRecordField, hm_b]
      iDestruct hbmPost as [%hbmPure [hval [hcur [hslice hheap]]]]
      obtain ⟨hr0, hbs2_le, hbs2_drop⟩ := hbmPure; subst r_bm
      let pa1 := paCur - R.bytesP .lengthDelimited bs1; let sa1 := saCur - R.bytesS .lengthDelimited bs1
      wp_branch hne0; · exfalso; simp at hne0
      dsimp only [SessionRecordRawOwn, RustVecVecU8Own, ptsToU64]
      iDestruct hrec as [%_h368 [⟨%pCap, %pBuf, %hpPure, hpCap, hpBuf, hpLen, hpRest⟩ hcurr]]
      obtain ⟨_, hpLe, hp63, hp24c, hpNe, hpAl, hpBnd⟩ := hpPure
      rw [show (c.ab 0 + 1040#64) + 8#64 = c.ab 0 + 0x418#64 by bv_omega,
          show (c.ab 0 + 1040#64) + 16#64 = c.ab 0 + 0x420#64 by bv_omega]
      wp_steps
      wp_branch hcap_ne
      · have hne_len : prev.length ≠ pCap := fun h => by subst h; simp [AtomSep.conditionHolds_NE_subPState] at hcap_ne
        have hpc_ne : pCap ≠ 0 := by omega
        simp only [hpc_ne, ↓reduceIte]; iDestruct hpRest as [hslP [hpU hpBlk]]
        rw [show c.ab 0 + BitVec.ofNat 64 (1040 + 24) = (c.ab 0 + 1040#64) + 0x18#64 by bv_omega]
        p055_apply (p055_tag2_b25_ok c prev curr valBs bs2 pCap pBuf pa1 sa1 (by omega) hp63 hp24c hpNe hpAl hpBnd
          (hk_b27 valBs bs2 pa1 sa1 hmrf_s hbs2_le hbs2_drop
            (by simp only [pa1, RecordDeserEnv.recordFieldP]; omega)
            (by simp only [sa1, RecordDeserEnv.recordFieldS]; omega)))
      · have heq_len := bv64_eq_of_not_ne (by omega) (by omega) hcap_ne
        by_cases hc0 : pCap = 0
        · subst hc0; simp only [↓reduceIte]; iClear hpRest
          have hprev_nil : prev = [] := List.eq_nil_of_length_eq_zero heq_len; subst hprev_nil
          simp only [List.length_nil] at hpa_in hsa_in
          iDestruct (Entails.rfl) with [ha0 ha16 hpLen hcurr ha1408 hcur hval hsret hslice] as hfr2
          wp_steps
          v2_call_c (sessDeserSubStack m) 3 g1 g0
            (uGrow24FreshSpec R.Heap m.Block m.mallocStackNeed (R.grow24P 0) (R.grow24S 0) (c.ab 0 + 1040#64) pBuf pa1 sa1)
            (R.grow_24_fresh_ok (c.ab 0 + 1040#64) pBuf pa1 sa1)
            stack (dsimp only [uGrow24FreshSpec]; exact stk_growF m)
          dsimp only [uGrow24FreshSpec, ptsToU64]
          iSplitL [hpCap hpBuf hheap]
          · iSplit; · exact ⟨rfl, h1040_nz, h1040_al, h1040_16, by dsimp [pa1]; omega, by dsimp [sa1]; omega⟩
            rw [show (c.ab 0 + 1040#64) + 8#64 = c.ab 0 + 0x418#64 by bv_omega]; iFrame
          iIntros ⟨%newBuf, %hnbPure, hpCap, hpBuf, hpU, hpBlk, hheap⟩
          obtain ⟨hnewNe, hnewAl16, _, hnewBnd⟩ := hnbPure; wp_jump
          iDestruct hfr2 as [ha0 ha16 hpLen hcurr ha1408 hcur hval hsret hslice]
          rw [show c.ab 0 + 1040#64 + 8#64 = c.ab 0 + 0x418#64 by bv_omega,
              show c.ab 0 + BitVec.ofNat 64 (1040 + 24) = (c.ab 0 + 1040#64) + 0x18#64 by bv_omega]
          iApply (p055_tag2_b25_ok c [] curr valBs bs2 4 newBuf (pa1 - R.grow24P 0) (sa1 - R.grow24S 0)
            (by decide) (by decide) (by decide) hnewNe (by omega) hnewBnd
            (hk_b27 valBs bs2 (pa1 - R.grow24P 0) (sa1 - R.grow24S 0) hmrf_s hbs2_le hbs2_drop
              (by simp only [pa1, RecordDeserEnv.recordFieldP, List.length_nil]; omega)
              (by simp only [sa1, RecordDeserEnv.recordFieldS, List.length_nil]; omega)))
          p055_unfold; dsimp only [RustVecU8SliceOwn]; simp only [List.length_nil, Nat.mul_zero, BitVec.add_zero, Nat.sub_zero]
          iSplitL []; · iExact #hctx
          iFrame
        · simp only [hc0, ↓reduceIte]; iDestruct hpRest as [hslP [hpU hpBlk]]
          rw [show c.ab 0 + BitVec.ofNat 64 (1040 + 24) = (c.ab 0 + 1040#64) + 0x18#64 by bv_omega]
          p055_apply (p055_tag2_realloc_b24 c bs2 valBs prev curr pCap pBuf pa1 sa1
            heq_len (by omega) hprev_cap hpNe hpBnd
            (by rw [← heq_len]; dsimp [pa1]; omega) (by rw [← heq_len]; dsimp [sa1]; omega)
            (hk_b27 valBs bs2 (pa1 - R.grow24P pCap) (sa1 - R.grow24S pCap) hmrf_s hbs2_le hbs2_drop
              (by simp only [pa1, RecordDeserEnv.recordFieldP]; rw [heq_len]; omega)
              (by simp only [sa1, RecordDeserEnv.recordFieldS]; rw [heq_len]; omega)))

/-! ## 4. Inner `SessionStructure` Submessage Loop (`b36..b53`, `b63..b65`, `b96`) -/

private abbrev P055InnerOk (prev : List (List (BitVec 8))) (targetRem fuel : Nat)
    (sd : ProtoSessionData) (cur : List (BitVec 8)) (paCur saCur : Nat) : Prop :=
  cur.length < fuel → cur.length ≤ c.bs.length → cur = c.bs.drop (c.bs.length - cur.length) →
  ssMaxVecLen sd + cur.length ≤ FILE_CAP →
  genLoopCost (mergeSessionStructureField 99) R.ssP R.errP targetRem fuel sd cur + R.errPushP ≤ paCur →
  genLoopCost (mergeSessionStructureField 99) R.ssS R.errS targetRem fuel sd cur + R.errPushS ≤ saCur →
  (decodeSubmessageLoop (mergeSessionStructureField 99) targetRem fuel sd cur = none →
    sessDec c.bs = none ∧
    R.floorP ≤ paCur - (genLoopCost (mergeSessionStructureField 99) R.ssP R.errP targetRem fuel sd cur + R.errPushP) ∧
    R.floorS ≤ saCur - (genLoopCost (mergeSessionStructureField 99) R.ssS R.errS targetRem fuel sd cur + R.errPushS)) →
  (∀ (sd' : ProtoSessionData) (cur' : List (BitVec 8)) (paNext saNext : Nat),
    decodeSubmessageLoop (mergeSessionStructureField 99) targetRem fuel sd cur = some (sd', cur') →
    cur'.length ≤ c.bs.length → cur' = c.bs.drop (c.bs.length - cur'.length) →
    ssMaxVecLen sd' + cur'.length ≤ ssMaxVecLen sd + cur.length →
    paCur - genLoopCost (mergeSessionStructureField 99) R.ssP R.errP targetRem fuel sd cur ≤ paNext →
    saCur - genLoopCost (mergeSessionStructureField 99) R.ssS R.errS targetRem fuel sd cur ≤ saNext →
    c.loopState prev (some sd') cur' paNext saNext ⊢ c.wp27) →
  c.loopState prev (some sd) cur paCur saCur ⊢
  c.wp 36 [.i64 (BitVec.ofNat 64 targetRem), .i64 c.sretPtr, .i64 1#64, .i64 8#64,
    .i64 vecNoneNicheWord, .i64 24#64]

private theorem p055_inner_key_b45_ok
    (prev : List (List (BitVec 8))) (targetRem fuel : Nat)
    (sd : ProtoSessionData) (cur cur1 : List (BitVec 8)) (key : BitVec 64) (paCur saCur : Nat)
    (hnle_tr : ¬ cur.length ≤ targetRem) (hlt_f : cur.length < fuel + 1)
    (hcur_le : cur.length ≤ c.bs.length) (_hcur_drop : cur = c.bs.drop (c.bs.length - cur.length))
    (hss_fc : ssMaxVecLen sd + cur.length ≤ FILE_CAP)
    (hdv : decodeVarint cur = some (key, cur1))
    (hcur1_lt : cur1.length < cur.length) (hcur1_le : cur1.length ≤ c.bs.length)
    (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length))
    (hpa_in : genLoopCost (mergeSessionStructureField 99) R.ssP R.errP targetRem (fuel + 1) sd cur + R.errPushP ≤ paCur)
    (hsa_in : genLoopCost (mergeSessionStructureField 99) R.ssS R.errS targetRem (fuel + 1) sd cur + R.errPushS ≤ saCur)
    (herr_out : decodeSubmessageLoop (mergeSessionStructureField 99) targetRem (fuel + 1) sd cur = none →
      sessDec c.bs = none ∧
      R.floorP ≤ paCur - (genLoopCost (mergeSessionStructureField 99) R.ssP R.errP targetRem (fuel + 1) sd cur + R.errPushP) ∧
      R.floorS ≤ saCur - (genLoopCost (mergeSessionStructureField 99) R.ssS R.errS targetRem (fuel + 1) sd cur + R.errPushS))
    (hk_b27 : ∀ (sd' : ProtoSessionData) (cur' : List (BitVec 8)) (paNext saNext : Nat),
      decodeSubmessageLoop (mergeSessionStructureField 99) targetRem (fuel + 1) sd cur = some (sd', cur') →
      cur'.length ≤ c.bs.length → cur' = c.bs.drop (c.bs.length - cur'.length) →
      ssMaxVecLen sd' + cur'.length ≤ ssMaxVecLen sd + cur.length →
      paCur - genLoopCost (mergeSessionStructureField 99) R.ssP R.errP targetRem (fuel + 1) sd cur ≤ paNext →
      saCur - genLoopCost (mergeSessionStructureField 99) R.ssS R.errS targetRem (fuel + 1) sd cur ≤ saNext →
      c.loopState prev (some sd') cur' paNext saNext ⊢ c.wp27)
    (ih : ∀ sd' cur2 paN saN, P055InnerOk c prev targetRem fuel sd' cur2 paN saN) :
    c.loopState prev (some sd) cur1 paCur saCur ⊢
    c.wp 45 [.i64 key, .i64 (BitVec.ofNat 64 targetRem), .i64 c.sretPtr,
      .i64 1#64, .i64 8#64, .i64 vecNoneNicheWord, .i64 24#64] := by
  have ⟨hsumP, hsumS⟩ := R.err_sum_eq
  p055_unfold; iStart as [#hctx [ha0 [ha16 [hrec [ha1408 [hcur [ha1784 [hsret [hslice hheap]]]]]]]]]
  p055_decode_key true (some sd) (
    have hloop_n := decodeSubmessageLoop_none_of_dk (mergeSessionStructureField 99) targetRem fuel (s := sd) hnle_tr hdk_n
    have hcostP := genLoopCost_none_of_dk (mergeSessionStructureField 99) R.ssP R.errP targetRem fuel (s := sd) hnle_tr hdk_n
    have hcostS := genLoopCost_none_of_dk (mergeSessionStructureField 99) R.ssS R.errS targetRem fuel (s := sd) hnle_tr hdk_n
    obtain ⟨hres_n, hpa_n, hsa_n⟩ := herr_out hloop_n
    rw [hcostP] at hpa_in hpa_n; rw [hcostS] at hsa_in hsa_n)
  obtain ⟨wt, hwt_eq, htag_eq, htag_pos, htag_29, hdk⟩ :=
    decodeKey_some_of_valid hdv (by simpa using hhi) hlt6 (by simpa using ht0)
  set tag := key.toNat / 8
  have hloop_eq := decodeSubmessageLoop_step_eq (mergeSessionStructureField 99) targetRem fuel (s := sd) hnle_tr hdk
  have hcostP_eq := genLoopCost_step_eq (mergeSessionStructureField 99) R.ssP R.errP targetRem fuel (s := sd) hnle_tr hdk
  have hcostS_eq := genLoopCost_step_eq (mergeSessionStructureField 99) R.ssS R.errS targetRem fuel (s := sd) hnle_tr hdk
  rw [hcostP_eq] at hpa_in; rw [hcostS_eq] at hsa_in
  dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]; iDestruct hrec as [%h1040_368 [hprevVec hss]]
  rw [show (c.ab 0 + 1040#64) + 0x18#64 = c.ab 0 + 1064#64 by bv_omega]
  have hsplit_bs := ptsTo_split_at_drop (dataPtr := c.slicePtr) (dq := c.dqSlice) c.hbnd hcur1_le hcur1_drop
  iDestruct (Entails.of_eq hsplit_bs) with [hslice] as [hpreBs hcur1Bs]
  iDestruct (Entails.rfl) with [ha0 ha16 hprevVec ha1408 ha1784 hsret hpreBs] as hfr
  wp_steps
  v2_call_c (sessDeserSubStack m) 10 g5 g1
    (uSsMergeField99Spec R.Heap m.Block R.ErrHeap (512 + chainMergeSubStack 99 m) R.ssP R.ssS
      tag wt (c.ab 0 + 1064#64) (c.ab 0 + 1776#64) (c.ab 0 + 1024#64)
      (c.slicePtr + BitVec.ofNat 64 (c.bs.length - cur1.length)) c.dqSlice sd cur1 paCur saCur)
    (R.merge_field_ok tag wt (c.ab 0 + 1064#64) (c.ab 0 + 1776#64) (c.ab 0 + 1024#64)
      (c.slicePtr + BitVec.ofNat 64 (c.bs.length - cur1.length)) c.dqSlice sd cur1 paCur saCur)
    stack (dsimp only [uSsMergeField99Spec]; exact stk_mf m)
  dsimp only [uSsMergeField99Spec]
  iSplitL [hss hcur hcur1Bs hheap]
  · have hwt_tr : (key &&& 0x7#64).truncate 8 = BitVec.ofNat 8 wt.toNat := by
      rw [hwt_eq]; apply BitVec.eq_of_toNat_eq; cases wt <;> decide
    have htag_tr : (BitVec.zeroExtend 64 (key.truncate 32 >>> 3)).truncate 32 = BitVec.ofNat 32 tag := by
      rw [htag_eq]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
    iSplit; · exact ⟨rfl, htag_tr, hwt_tr, rfl, by decide, htag_pos, htag_29, by omega, by omega, by omega, by omega⟩
    iFrame
  iIntros %r_mf hmfPost; iDestruct hfr as [ha0 ha16 hprevVec ha1408 ha1784 hsret hpreBs]
  cases hmf : mergeSessionStructureField 99 sd tag wt cur1 with
  | none =>
    dsimp only; iDestruct hmfPost as ⟨%sdErr, hssErr, hbp, hslU, hcur1Bs, herr, hheap⟩
    iDestruct (Entails.of_eq hsplit_bs.symm) with [hpreBs hcur1Bs] as hslice
    iDestruct (prostDecodeErrLe_peek_nz m.Block 3 r_mf) with [herr] as [%herr_nz herr]
    obtain ⟨hres_n, hpa_n, hsa_n⟩ := herr_out (by rw [hloop_eq, hmf])
    rw [hmf, Nat.add_zero] at hpa_in hsa_in; rw [hcostP_eq, hmf, Nat.add_zero] at hpa_n; rw [hcostS_eq, hmf, Nat.add_zero] at hsa_n
    wp_branch hz; · exfalso; exact herr_nz (beq_iff_eq.mp hz)
    wp_jump
    iDestruct (R.exit_err_from_tier (t := 2) (errPIn := paCur - R.ssP sd tag wt cur1)
      (errSIn := saCur - R.ssS sd tag wt cur1) (by decide) (by omega) (by omega))
      with [hheap] as ⟨%paE, %saE, %hpaE, hheap⟩; obtain ⟨hpaE, hsaE⟩ := hpaE
    iDestruct (p055_pack_rec_some m.Block (c.ab 0) prev sdErr h1040_368) with [hprevVec hssErr] as hrec
    dsimp only [ptsToU64]
    p055_apply (p055_b67_94_ok c false r_mf prev (some sdErr) paE saE hres_n hpaE hsaE)
  | some q =>
    rcases q with ⟨sd', cur2⟩; dsimp only
    iDestruct hmfPost as [%hr0 [hss' [hcur2 [hcur1Bs hheap]]]]; subst hr0
    obtain ⟨⟨k2, hk2_le, hcur2_drop1⟩, hss2⟩ := mergeSessionStructureField_some_drop hmf
    have hcur2_le1 : cur2.length ≤ cur1.length := by rw [hcur2_drop1, List.length_drop]; omega
    have hcur2_le : cur2.length ≤ c.bs.length := by omega
    have hcur2_drop : cur2 = c.bs.drop (c.bs.length - cur2.length) := by
      have hcur2_d : cur2 = cur1.drop (cur1.length - cur2.length) := by
        have := congrArg List.length hcur2_drop1; simp only [List.length_drop] at this
        rwa [show cur1.length - cur2.length = k2 by omega]
      exact (drop_chain hcur1_le hcur1_drop hcur2_le1 hcur2_d).2
    iDestruct (Entails.of_eq hsplit_bs.symm) with [hpreBs hcur1Bs] as hslice
    rw [BitVec.add_assoc, ← BitVec.ofNat_add,
        show c.bs.length - cur1.length + (cur1.length - cur2.length) = c.bs.length - cur2.length by omega]
    wp_branch hz; swap; · exfalso; simp at hz
    iDestruct (p055_pack_rec_some m.Block (c.ab 0) prev sd' h1040_368) with [hprevVec hss'] as hrec
    p055_apply (ih sd' cur2 (paCur - R.ssP sd tag wt cur1) (saCur - R.ssS sd tag wt cur1)
      (by omega) hcur2_le hcur2_drop (by omega)
      (by rw [hmf] at hpa_in; dsimp only at hpa_in; omega) (by rw [hmf] at hsa_in; dsimp only at hsa_in; omega)
      (fun hn => by
        obtain ⟨hr, hp, hs⟩ := herr_out (by rw [hloop_eq, hmf]; exact hn)
        rw [hcostP_eq, hmf] at hp; rw [hcostS_eq, hmf] at hs; dsimp only at hp hs; exact ⟨hr, by omega, by omega⟩)
      (fun sd'' cur'' paM saM hs'' hle'' hdr'' hss'' hpaM hsaM =>
        hk_b27 sd'' cur'' paM saM (by rw [hloop_eq, hmf]; exact hs'') hle'' hdr'' (by omega)
          (by rw [hcostP_eq, hmf]; dsimp only; omega) (by rw [hcostS_eq, hmf]; dsimp only; omega)))

private theorem p055_ss_slice_b41_ok (prev : List (List (BitVec 8))) (targetRem : Nat)
    (sd : ProtoSessionData) (cur : List (BitVec 8)) (paCur saCur : Nat)
    (hcur_ne : cur ≠ []) (hcur_le : cur.length ≤ c.bs.length)
    (hcur_drop : cur = c.bs.drop (c.bs.length - cur.length))
    (hcond : 11 ≤ cur.length ∨ (cur.getLast hcur_ne).getLsbD 7 = false)
    (herrP_le : R.errP ≤ paCur) (herrS_le : R.errS ≤ saCur)
    (herr_dv : decodeVarint cur = none →
      sessDec c.bs = none ∧ R.floorP ≤ paCur - (R.errP + R.errPushP) ∧ R.floorS ≤ saCur - (R.errS + R.errPushS))
    (hk45 : ∀ key cur1, decodeVarint cur = some (key, cur1) → cur1.length < cur.length →
      cur1.length ≤ c.bs.length → cur1 = c.bs.drop (c.bs.length - cur1.length) →
      c.loopState prev (some sd) cur1 paCur saCur ⊢
      c.wp 45 [.i64 key, .i64 (BitVec.ofNat 64 targetRem), .i64 c.sretPtr,
        .i64 1#64, .i64 8#64, .i64 vecNoneNicheWord, .i64 24#64]) :
    c.sliceState prev (some sd) cur paCur saCur ⊢
    c.wp 41 [.i64 (c.slicePtr + BitVec.ofNat 64 (c.bs.length - cur.length)), .i64 (BitVec.ofNat 64 cur.length),
      .i64 (c.ab 0 + 1024#64), .i64 c.sretPtr, .i64 (BitVec.ofNat 64 targetRem),
      .i64 1#64, .i64 8#64, .i64 vecNoneNicheWord, .i64 24#64] := by
  have ⟨hsumP, hsumS⟩ := R.err_sum_eq
  p055_unfold; iStart as [#hctx [ha0 [ha16 [hrec [ha1408 [hbp [hs0 [hs1 [ha1784 [hsret [hslice hheap]]]]]]]]]]]
  p055_varint_slice cur hcur_ne hcur_le hcur_drop true 3 (some sd) (p055_adv_1024_step) (
    rw [show (c.ab 0 + 1024#64) + 8#64 = c.ab 0 + 1032#64 by bv_omega]
    p055_pack_cur hcurN_bnd; p055_apply (hk45 vOut curNext hdv hcurN_lt hcurN_le hcurN_drop))

private theorem p055_inner_loop_b36_ok (prev : List (List (BitVec 8))) (targetRem : Nat) (htarget : targetRem ≤ c.bs.length) :
    ∀ fuel sd cur paCur saCur, P055InnerOk c prev targetRem fuel sd cur paCur saCur := by
  have hbs64 := c.hbs64; have ⟨hsumP, hsumS⟩ := R.err_sum_eq
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ hlt; omega
  | succ fuel ih =>
    intro sd cur paCur saCur hlt_f hcur_le hcur_drop hss_fc hpa_in hsa_in herr_out hk_b27
    p055_unfold; iStart as [#hctx [ha0 [ha16 [hrec [ha1408 [hcur [ha1784 [hsret [hslice hheap]]]]]]]]]
    dsimp only [P055Ctx.cur, ProstBufCursorOwn, ptsToU64]
    iDestruct hcur as [%hcurP [hbp [hs0 hs1]]]; obtain ⟨_, _, hcur_bnd⟩ := hcurP
    rw [show (c.ab 0 + 1024#64) + 8#64 = c.ab 0 + 1032#64 by bv_omega]
    wp_steps_off
    wp_branch hls
    · have hle_tr := bv64_le_of_ls (by omega) (by omega) hls
      wp_branch heq
      · have heq_tr := bv64_eq_of_eq (by omega) (by omega) heq
        simp only [genLoopCost, heq_tr, Nat.le_refl, ↓reduceIte] at hpa_in hsa_in
        p055_pack_cur hcur_bnd
        p055_apply (hk_b27 sd cur paCur saCur (by simp [decodeSubmessageLoop, heq_tr]) hcur_le hcur_drop
          (Nat.le_refl _) (by simp [genLoopCost, heq_tr]) (by simp [genLoopCost, heq_tr]))
      · have hne_tr : cur.length ≠ targetRem := fun h => by subst h; simp [AtomSep.conditionHolds_EQ_subPState] at heq
        obtain ⟨hres_n, hpa_n, hsa_n⟩ := herr_out (by simp [decodeSubmessageLoop, hle_tr, hne_tr])
        simp only [genLoopCost, hle_tr, hne_tr, ↓reduceIte] at hpa_in hpa_n hsa_in hsa_n
        wp_jump; wp_steps; wp_jump
        iMod (p055_forget_slice16 (c.ab 0) _ _) with [hs0 hs1] as ha1024
        p055_err_word_t40 true 8 (some sd)
    · have hnle_tr := bv64_gt_of_not_ls (by omega) (by omega) hls
      have hcur_ne : cur ≠ [] := List.ne_nil_of_length_pos (by omega)
      have herrP_le : R.errP ≤ paCur :=
        Nat.le_trans (genLoopCost_err_le (mergeSessionStructureField 99) R.ssP R.errP targetRem fuel sd cur hnle_tr) (by omega)
      have herrS_le : R.errS ≤ saCur :=
        Nat.le_trans (genLoopCost_err_le (mergeSessionStructureField 99) R.ssS R.errS targetRem fuel sd cur hnle_tr) (by omega)
      have herr_dv : decodeVarint cur = none →
          sessDec c.bs = none ∧ R.floorP ≤ paCur - (R.errP + R.errPushP) ∧ R.floorS ≤ saCur - (R.errS + R.errPushS) := fun hdv => by
        have hdk_n : decodeKey cur = none := by simp [decodeKey, hdv]
        have hloop_n := decodeSubmessageLoop_none_of_dk (mergeSessionStructureField 99) targetRem fuel (s := sd) hnle_tr hdk_n
        have hcostP := genLoopCost_none_of_dk (mergeSessionStructureField 99) R.ssP R.errP targetRem fuel (s := sd) hnle_tr hdk_n
        have hcostS := genLoopCost_none_of_dk (mergeSessionStructureField 99) R.ssS R.errS targetRem fuel (s := sd) hnle_tr hdk_n
        obtain ⟨hr, hp, hs⟩ := herr_out hloop_n; rw [hcostP] at hp; rw [hcostS] at hs; exact ⟨hr, hp, hs⟩
      have hkey45 := fun key cur1 hdv h1 h2 h3 =>
        p055_inner_key_b45_ok c prev targetRem fuel sd cur cur1 key paCur saCur
          hnle_tr hlt_f hcur_le hcur_drop hss_fc hdv h1 h2 h3 hpa_in hsa_in herr_out hk_b27 ih
      have hjoin_b41 := fun hcond =>
        p055_ss_slice_b41_ok c prev targetRem sd cur paCur saCur hcur_ne hcur_le hcur_drop hcond herrP_le herrS_le herr_dv hkey45
      rcases cur with _ | ⟨b0, rest⟩; · exact absurd rfl hcur_ne
      p055_varint_3path hjoin_b41 hcur_ne hcur_le hcur_drop hcur_bnd (
        obtain ⟨hres_n, hpa_n, hsa_n⟩ := herr_dv hdv
        wp_branch hb0; · exfalso; simp at hb0
        wp_jump; p055_tier0_err 3 v1; iMod (forget_sliceRef _ _ _) with [hsl] as ha1024; dsimp only [ptsToU64]
        p055_apply (p055_b67_94_ok c false v1 prev (some sd) paE saE hres_n hpaE hsaE)
      ) (p055_apply (hkey45 vOut curNext hdv hcurN_lt hcurN_le hcurN_drop)) (p055_adv_1024_step) (
        rw [show (c.ab 0 + 1024#64) + 8#64 = c.ab 0 + 1032#64 by bv_omega]
        p055_pack_cur hr_bnd; p055_apply (hkey45 (b0.signExtend 64) rest hdv (by simp) hr_le hr_drop))

/-! ## 5. Tag `1` (`current_session: Option<SessionStructure>`) Handler (`b15..b20`, `b29..b35`, `b56..b58`) -/

private structure P055Tag1 (wt : WireType) where
  bs1 : List (BitVec 8)
  prev : List (List (BitVec 8))
  curr : Option ProtoSessionData
  paCur : Nat
  saCur : Nat
  hbs1_le : bs1.length ≤ c.bs.length
  hbs1_drop : bs1 = c.bs.drop (c.bs.length - bs1.length)
  hss_fc : ssMaxVecLen (curr.getD emptySessionData) + bs1.length ≤ FILE_CAP
  hpa_in : R.recordFieldP (prev, curr) 1 wt bs1 ≤ paCur
  hsa_in : R.recordFieldS (prev, curr) 1 wt bs1 ≤ saCur
  herr : mergeRecordField (prev, curr) 1 wt bs1 = none →
    sessDec c.bs = none ∧
    R.floorP ≤ paCur - R.recordFieldP (prev, curr) 1 wt bs1 ∧
    R.floorS ≤ saCur - R.recordFieldS (prev, curr) 1 wt bs1
  hk_b27 : ∀ (sd' : ProtoSessionData) (bs2 : List (BitVec 8)) (paNext saNext : Nat),
    mergeRecordField (prev, curr) 1 wt bs1 = some ((prev, some sd'), bs2) →
    bs2.length ≤ c.bs.length → bs2 = c.bs.drop (c.bs.length - bs2.length) →
    ssMaxVecLen sd' + bs2.length ≤ ssMaxVecLen (curr.getD emptySessionData) + bs1.length →
    paCur - R.recordFieldP (prev, curr) 1 wt bs1 ≤ paNext →
    saCur - R.recordFieldS (prev, curr) 1 wt bs1 ≤ saNext →
    c.loopState prev (some sd') bs2 paNext saNext ⊢ c.wp27

private theorem p055_tag1_len_b35_ok (t1 : P055Tag1 c .lengthDelimited)
    (cur2 : List (BitVec 8)) (subLen : BitVec 64)
    (hdv : decodeVarint t1.bs1 = some (subLen, cur2))
    (hcur2_lt : cur2.length < t1.bs1.length) (hcur2_le : cur2.length ≤ c.bs.length)
    (hcur2_drop : cur2 = c.bs.drop (c.bs.length - cur2.length)) :
    c.loopState t1.prev (some (t1.curr.getD emptySessionData)) cur2 t1.paCur t1.saCur ⊢
    c.wp 35 [.i64 subLen, .i64 c.sretPtr, .i64 1#64, .i64 8#64, .i64 vecNoneNicheWord, .i64 24#64] := by
  have hbs64 := c.hbs64; have ⟨hsumP, hsumS⟩ := R.err_sum_eq
  rcases t1 with ⟨bs1, prev, curr, paCur, saCur, hbs1_le, _, hss_fc, hpa_in, hsa_in, herr, hk_b27⟩
  dsimp only at hdv hcur2_lt hcur2_le hcur2_drop ⊢
  set sd0 := curr.getD emptySessionData
  simp only [RecordDeserEnv.recordFieldP, RecordDeserEnv.recordFieldS] at hpa_in hsa_in herr
  p055_unfold; iStart as [#hctx [ha0 [ha16 [hrec [ha1408 [hcur [ha1784 [hsret [hslice hheap]]]]]]]]]
  dsimp only [P055Ctx.cur, ProstBufCursorOwn, ptsToU64]
  iDestruct hcur as [%hcurP [hbp [hs0 hs1]]]; obtain ⟨_, _, hcur2_bnd⟩ := hcurP
  rw [show (c.ab 0 + 1024#64) + 8#64 = c.ab 0 + 1032#64 by bv_omega]
  wp_steps_off
  wp_branch hcc
  · have hlt_sl := bv64_lt_of_cc (by omega) hcc
    have hmrf_n : mergeRecordField (prev, curr) 1 .lengthDelimited bs1 = none := by
      simp [mergeRecordField, mergeLengthDelimited, hdv, hlt_sl]
    obtain ⟨hres_n, hpa_n, hsa_n⟩ := herr hmrf_n
    have hdcP : genDelimitedCost (mergeSessionStructureField 99) R.ssP R.errP .lengthDelimited sd0 bs1 = R.errP := by
      simp [genDelimitedCost, hdv, hlt_sl]
    have hdcS : genDelimitedCost (mergeSessionStructureField 99) R.ssS R.errS .lengthDelimited sd0 bs1 = R.errS := by
      simp [genDelimitedCost, hdv, hlt_sl]
    rw [hdcP] at hpa_in hpa_n; rw [hdcS] at hsa_in hsa_n
    wp_steps; wp_jump
    iMod (p055_forget_slice16 (c.ab 0) _ _) with [hs0 hs1] as ha1024
    p055_err_word_t40 true 7 (some sd0)
  · have hle_sl := bv64_ge_of_not_cc (by omega) hcc
    have hnlt_sl : ¬ cur2.length < subLen.toNat := by omega
    have hmrf_eq : mergeRecordField (prev, curr) 1 .lengthDelimited bs1 =
        (decodeSubmessageLoop (mergeSessionStructureField 99) (cur2.length - subLen.toNat)
          (cur2.length + 1) sd0 cur2).map fun (sd', r) => ((prev, some sd'), r) := by
      simp [mergeRecordField, mergeLengthDelimited, hdv, hnlt_sl, sd0]
    have hdcP : genDelimitedCost (mergeSessionStructureField 99) R.ssP R.errP .lengthDelimited sd0 bs1 =
        R.errP + genLoopCost (mergeSessionStructureField 99) R.ssP R.errP (cur2.length - subLen.toNat) (cur2.length + 1) sd0 cur2 := by
      simp [genDelimitedCost, hdv, hnlt_sl]
    have hdcS : genDelimitedCost (mergeSessionStructureField 99) R.ssS R.errS .lengthDelimited sd0 bs1 =
        R.errS + genLoopCost (mergeSessionStructureField 99) R.ssS R.errS (cur2.length - subLen.toNat) (cur2.length + 1) sd0 cur2 := by
      simp [genDelimitedCost, hdv, hnlt_sl]
    rw [bv64_sub_ofNat (by omega) hle_sl]; p055_pack_cur hcur2_bnd
    p055_apply (p055_inner_loop_b36_ok c prev (cur2.length - subLen.toNat) (by omega)
      (cur2.length + 1) sd0 cur2 paCur saCur (by omega) hcur2_le hcur2_drop (by omega)
      (by rw [hdcP] at hpa_in; omega) (by rw [hdcS] at hsa_in; omega)
      (fun hn => by
        obtain ⟨hr, hp, hs⟩ := herr (by rw [hmrf_eq, hn]; rfl)
        rw [hdcP] at hp; rw [hdcS] at hs; exact ⟨hr, by omega, by omega⟩)
      (fun sd' bs2 paN saN hs' hle' hdr' hss' hpaN hsaN =>
        hk_b27 sd' bs2 paN saN (by rw [hmrf_eq, hs']; rfl) hle' hdr' (by omega)
          (by simp only [RecordDeserEnv.recordFieldP]; rw [hdcP]; omega)
          (by simp only [RecordDeserEnv.recordFieldS]; rw [hdcS]; omega)))

private theorem p055_tag1_slice_b31_ok (t1Ld : P055Tag1 c .lengthDelimited)
    (hbs1_ne : t1Ld.bs1 ≠ []) (hcond : 11 ≤ t1Ld.bs1.length ∨ (t1Ld.bs1.getLast hbs1_ne).getLsbD 7 = false)
    (herrP_le : R.errP ≤ t1Ld.paCur) (herrS_le : R.errS ≤ t1Ld.saCur)
    (herr_dv : decodeVarint t1Ld.bs1 = none →
      sessDec c.bs = none ∧ R.floorP ≤ t1Ld.paCur - (R.errP + R.errPushP) ∧ R.floorS ≤ t1Ld.saCur - (R.errS + R.errPushS)) :
    c.sliceState t1Ld.prev (some (t1Ld.curr.getD emptySessionData)) t1Ld.bs1 t1Ld.paCur t1Ld.saCur ⊢
    c.wp 31 [.i64 (c.slicePtr + BitVec.ofNat 64 (c.bs.length - t1Ld.bs1.length)), .i64 (BitVec.ofNat 64 t1Ld.bs1.length),
      .i64 (c.ab 0 + 1024#64), .i64 c.sretPtr, .i64 1#64, .i64 8#64, .i64 vecNoneNicheWord, .i64 24#64] := by
  have ⟨hsumP, hsumS⟩ := R.err_sum_eq
  rcases t1Ld with ⟨bs1, prev, curr, paCur, saCur, hbs1_le, hbs1_drop, hss_fc, hpa_in, hsa_in, herr, hk_b27⟩
  dsimp only at hbs1_ne hcond herrP_le herrS_le herr_dv ⊢
  p055_unfold; iStart as [#hctx [ha0 [ha16 [hrec [ha1408 [hbp [hs0 [hs1 [ha1784 [hsret [hslice hheap]]]]]]]]]]]
  p055_varint_slice bs1 hbs1_ne hbs1_le hbs1_drop true 3 (some (curr.getD emptySessionData)) (p055_adv_1024_step) (
    rw [show (c.ab 0 + 1024#64) + 8#64 = c.ab 0 + 1032#64 by bv_omega]; p055_pack_cur hcurN_bnd
    p055_apply (p055_tag1_len_b35_ok c
      ⟨bs1, prev, curr, paCur, saCur, hbs1_le, hbs1_drop, hss_fc, hpa_in, hsa_in, herr, hk_b27⟩
      curNext vOut hdv hcurN_lt hcurN_le hcurN_drop))

private theorem p055_tag1_b17_ok {wt : WireType} (t1 : P055Tag1 c wt) :
    c.loopState t1.prev (some (t1.curr.getD emptySessionData)) t1.bs1 t1.paCur t1.saCur ⊢
    c.wp 17 [.i64 (BitVec.ofNat 64 wt.toNat), .i64 c.sretPtr, .i64 1#64, .i64 8#64, .i64 vecNoneNicheWord, .i64 24#64] := by
  have hbs64 := c.hbs64; have ⟨hsumP, hsumS⟩ := R.err_sum_eq
  rcases t1 with ⟨bs1, prev, curr, paCur, saCur, hbs1_le, hbs1_drop, hss_fc, hpa_in, hsa_in, herr, hk_b27⟩
  set sd0 := curr.getD emptySessionData
  have hpa_in' := hpa_in; have hsa_in' := hsa_in; have herr' := herr
  simp only [RecordDeserEnv.recordFieldP, RecordDeserEnv.recordFieldS] at hpa_in hsa_in herr
  p055_unfold; iStart as [#hctx [ha0 [ha16 [hrec [ha1408 [hcur [ha1784 [hsret [hslice hheap]]]]]]]]]
  wp_steps
  wp_branch hne_ld
  · have hwt_ne : wt ≠ .lengthDelimited := fun h => by
      subst h; simp [WireType.toNat, AtomSep.conditionHolds_NE_subPState] at hne_ld
    have hmrf_n : mergeRecordField (prev, curr) 1 wt bs1 = none := by simp [mergeRecordField, mergeLengthDelimited, hwt_ne]
    obtain ⟨hres_n, hpa_n, hsa_n⟩ := herr hmrf_n
    have hdcP : genDelimitedCost (mergeSessionStructureField 99) R.ssP R.errP wt sd0 bs1 = R.errP := by simp [genDelimitedCost, hwt_ne]
    have hdcS : genDelimitedCost (mergeSessionStructureField 99) R.ssS R.errS wt sd0 bs1 = R.errS := by simp [genDelimitedCost, hwt_ne]
    rw [hdcP] at hpa_in hpa_n; rw [hdcS] at hsa_in hsa_n
    iDestruct (R.exit_err_from_heap (paCur := paCur) (saCur := saCur) (by omega) (by omega))
      with [hheap] as ⟨%paE, %saE, %hpaE, hheap⟩; obtain ⟨hpaE, hsaE⟩ := hpaE
    p055_split_wt_1408
    wp_steps; wp_jump
    let bWt := BitVec.truncate 8 (BitVec.ofNat 64 wt.toNat); let b2 := BitVec.truncate 8 (2#32 : BitVec 32)
    iDestruct (Entails.of_eq (by
      change _ = ptsTo (c.ab 0 + 1416#64) .full ([bWt] ++ ([b2] ++ t38))
      symm; rw [ptsTo_append (by simp [ht38]), ptsTo_append (by simp [ht38])]
      simp only [List.length_singleton, BitVec.add_assoc, BitVec.reduceAdd] :
      (ptsTo (c.ab 0 + 1416#64) .full [bWt] ∗ ptsTo (c.ab 0 + 1417#64) .full [b2] ∗
        ptsTo (c.ab 0 + 1418#64) .full t38) = ptsTo (c.ab 0 + 1416#64) .full ([bWt, b2] ++ t38)))
      with [h1416 h1417 h1418] as h40
    p055_apply (p055_b66_72_ok c true _ ([bWt, b2] ++ t38) prev (some sd0) paE saE (by simp [ht38])
      (prostKindNonOwning_of_word ([bWt, b2] ++ t38) (by simp [ht38]) (k := 6) (by decide) rfl) hres_n
      (by simp only [↓reduceIte]; omega) (by simp only [↓reduceIte]; omega))
  · have hwt_eq : wt = .lengthDelimited := by
      cases wt <;> first | rfl | (exfalso; revert hne_ld; simp [WireType.toNat, AtomSep.conditionHolds_NE_subPState]; done)
    subst hwt_eq
    dsimp only [P055Ctx.cur, ProstBufCursorOwn, ptsToU64]
    iDestruct hcur as [%hcurP [hbp [hs0 hs1]]]; obtain ⟨_, _, hbs1_bnd⟩ := hcurP
    rw [show (c.ab 0 + 1024#64) + 8#64 = c.ab 0 + 1032#64 by bv_omega]
    wp_steps_off
    wp_branch hlen0
    · have hbs1_nil : bs1 = [] := List.eq_nil_of_length_eq_zero ((ofNat64_eq_zero_iff (by omega)).mp hlen0)
      subst hbs1_nil
      obtain ⟨hres_n, hpa_n, hsa_n⟩ := herr rfl
      have hdcP : genDelimitedCost (mergeSessionStructureField 99) R.ssP R.errP .lengthDelimited sd0 [] = R.errP := rfl
      have hdcS : genDelimitedCost (mergeSessionStructureField 99) R.ssS R.errS .lengthDelimited sd0 [] = R.errS := rfl
      rw [hdcP] at hpa_in hpa_n; rw [hdcS] at hsa_in hsa_n
      wp_steps; wp_jump
      iMod (p055_forget_slice16 (c.ab 0) _ _) with [hs0 hs1] as ha1024
      p055_err_word_t40 true 1 (some sd0)
    · have hbs1_ne : bs1 ≠ [] := fun h => by subst h; simp at hlen0
      have herrP_le : R.errP ≤ paCur := by unfold genDelimitedCost at hpa_in; omega
      have herrS_le : R.errS ≤ saCur := by unfold genDelimitedCost at hsa_in; omega
      let t1Ld : P055Tag1 c .lengthDelimited :=
        ⟨bs1, prev, curr, paCur, saCur, hbs1_le, hbs1_drop, hss_fc, hpa_in', hsa_in', herr', hk_b27⟩
      have herr_dv : decodeVarint bs1 = none →
          sessDec c.bs = none ∧ R.floorP ≤ paCur - (R.errP + R.errPushP) ∧ R.floorS ≤ saCur - (R.errS + R.errPushS) := fun hdv => by
        obtain ⟨hr, hp, hs⟩ := herr (by simp [mergeRecordField, mergeLengthDelimited, hdv])
        rw [show genDelimitedCost (mergeSessionStructureField 99) R.ssP R.errP .lengthDelimited sd0 bs1 = R.errP by simp [genDelimitedCost, hdv]] at hp
        rw [show genDelimitedCost (mergeSessionStructureField 99) R.ssS R.errS .lengthDelimited sd0 bs1 = R.errS by simp [genDelimitedCost, hdv]] at hs
        exact ⟨hr, hp, hs⟩
      have hjoin_b31 := fun hcond => p055_tag1_slice_b31_ok c t1Ld hbs1_ne hcond herrP_le herrS_le herr_dv
      rcases bs1 with _ | ⟨b0, rest⟩; · exact absurd rfl hbs1_ne
      p055_varint_3path hjoin_b31 hbs1_ne hbs1_le hbs1_drop hbs1_bnd (
        obtain ⟨hres_n, hpa_n, hsa_n⟩ := herr_dv hdv
        wp_branch hb0; · exfalso; simp at hb0
        wp_branch hz1; · exfalso; exact hv1_nz (beq_iff_eq.mp hz1)
        wp_jump; p055_tier0_err 3 v1; iMod (forget_sliceRef _ _ _) with [hsl] as ha1024; dsimp only [ptsToU64]
        p055_apply (p055_b67_94_ok c false v1 prev (some sd0) paE saE hres_n hpaE hsaE)
      ) (
        p055_apply (p055_tag1_len_b35_ok c t1Ld curNext vOut hdv hcurN_lt hcurN_le hcurN_drop)
      ) (p055_adv_1024_step) (
        rw [show (c.ab 0 + 1024#64) + 8#64 = c.ab 0 + 1032#64 by bv_omega]; p055_pack_cur hr_bnd
        p055_apply (p055_tag1_len_b35_ok c t1Ld rest (b0.signExtend 64) hdv (Nat.lt_succ_self _) hr_le hr_drop))

private theorem p055_split336 (a : BitVec 64) :
    ptsToUninit (a + 1072#64) 336 ⊢
      ptsToUninit (a + 1072#64) 8 ∗ ptsToUninit (a + BitVec.ofNat 64 (1040 + 40)) 16 ∗
      ptsToUninit (a + 1096#64) 8 ∗ ptsToUninit (a + BitVec.ofNat 64 (1040 + 64)) 16 ∗
      ptsToUninit (a + 1120#64) 8 ∗ ptsToUninit (a + BitVec.ofNat 64 (1040 + 88)) 16 ∗
      ptsToUninit (a + 1144#64) 8 ∗ ptsToUninit (a + BitVec.ofNat 64 (1040 + 112)) 16 ∗
      ptsToUninit (a + 1168#64) 8 ∗ ptsToUninit (a + BitVec.ofNat 64 (1040 + 136)) 16 ∗
      ptsToUninit (a + 1192#64) 8 ∗ ptsToUninit (a + 1200#64) 16 ∗
      ptsToUninit (a + 1216#64) 96 ∗ ptsToUninit (a + 1312#64) 8 ∗
      ptsToUninit (a + 1320#64) 40 ∗ ptsToUninit (a + 1360#64) 8 ∗
      ptsToUninit (a + 1368#64) 24 ∗ ptsToUninit (a + BitVec.ofNat 64 (1040 + 352)) 16 := by
  apply Entails.of_eq; symm; simp only [Nat.reduceAdd]; close_uninit_split

private theorem p055_b16_init_ok (wt : WireType) (prev : List (List (BitVec 8))) (Frame : SepProp)
    (hk17 : (□ ctx ∗ (ptsTo (c.ab 0) .full (leBytes128 (word128OfBytesLE cst16_off250Atom.bytes 0)) ∗
        SessionRecordRawOwn m.Block (c.ab 0 + 1040#64) .full prev (some emptySessionData) ∗ Frame)) ⊢
      c.wp 17 [.i64 (BitVec.ofNat 64 wt.toNat), .i64 c.sretPtr, .i64 1#64, .i64 8#64, .i64 vecNoneNicheWord, .i64 24#64]) :
    (□ ctx ∗ (ptsTo (c.ab 0) .full (leBytes128 (word128OfBytesLE cst16_off250Atom.bytes 0)) ∗
      RustVecVecU8Own m.Block (c.ab 0 + 1040#64) .full prev ∗
      ptsTo (c.ab 0 + 1064#64) .full (leBytes64 vecNoneNicheWord) ∗
      ptsToUninit (c.ab 0 + 1072#64) 336 ∗ Frame)) ⊢
    c.wp 16 [.i64 1#64, .i64 8#64, .i64 vecNoneNicheWord, .i64 (BitVec.ofNat 64 wt.toNat), .i64 c.sretPtr, .i64 24#64] := by
  have ⟨_, _, _, _, h1040_368⟩ := p055_ab0_1040_props c.hab
  dsimp only [P055Ctx.wp]; iStart as [#hctx [ha0 [hprevVec [hcTag [u1072 hfr]]]]]
  iDestruct (p055_split336 (c.ab 0)) with [u1072] as
    [u1072 [u1080 [u1096 [u1104 [u1120 [u1128 [u1144 [u1152 [u1168 [u1176 [u1192 [u1200 [u1216 [u1312 [u1320 [u1360 [u1368 u1392]]]]]]]]]]]]]]]]]
  iMaterialize u1216 as ⟨%t96, %ht96, h1216⟩
  iMaterialize u1320 as ⟨%t40, %ht40, h1320⟩
  iMaterialize u1368 as ⟨%t24, %ht24, h1368⟩
  iDestruct (Entails.rfl) with [hprevVec hfr h1216 h1320 h1368] as hfr0
  iDestruct (Entails.rfl) with [u1152 u1144 u1168 u1176 u1192 u1200 u1312 u1360 u1392] as hfr2
  rw [← cst250_bytes_eq]; generalize hraw250 : cst16_off250Atom.bytes = raw250
  have hraw250_len : raw250.length = 16 := by rw [← hraw250]; decide
  wp_step; wp_step; generalize hw250 : word128OfBytesLE raw250 0 = w250
  iDestruct (Entails.rfl) with [ha0] as hfrHa0; iDestruct (Entails.rfl) with [u1120 u1128] as hfr1b
  wp_steps; iDestruct (Entails.rfl) with [hcTag u1072 u1096] as hfrDone1
  iDestruct hfr1b as [u1120 u1128]; wp_steps; iDestruct (Entails.rfl) with [u1120] as hfrDone2
  iDestruct hfr2 as [u1152 [u1144 [u1168 [u1176 [u1192 [u1200 [u1312 [u1360 u1392]]]]]]]]
  iDestruct (Entails.rfl) with [u1192 u1200 u1312 u1360 u1392] as hfr3
  wp_steps; iDestruct (Entails.rfl) with [u1144 u1168] as hfrDone3
  iDestruct hfr3 as [u1192 [u1200 [u1312 [u1360 u1392]]]]
  wp_steps; wp_jump; subst hw250; subst hraw250; rw [cst250_bytes_eq]
  iDestruct hfrDone3 as [u1144 u1168]; iDestruct hfrDone2 as u1120
  iDestruct hfrDone1 as [hcTag [u1072 u1096]]; iDestruct hfrHa0 as ha0
  iDestruct hfr0 as [hprevVec [hfr [h1216 [h1320 h1368]]]]
  iDestruct (Entails.of_eq (ptsTo_u128_cst250_eq_pair64 (c.ab 0 + 1200#64))) with [u1200] as [p1200 p1208]
  have hpack_ss := pack_empty_session_structure m.Block (c.ab 0 + 1064#64) t96 t40 t24
    (c.ab0_off (off := 1064) (len := 344) (by omega)) ht96 ht40 ht24
  simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU64] at hpack_ss
  iApply (hk17)
  iSplitL []; · iExact #hctx
  iSplitL [ha0]; · iExact ha0
  iSplitR [hfr]; swap; · iExact hfr
  iApply (p055_pack_rec_some m.Block (c.ab 0) prev emptySessionData h1040_368)
  iSplitL [hprevVec]; · iExact hprevVec
  iApply (hpack_ss); iFrame

private theorem p055_tag1_b15_ok {wt : WireType} (t1 : P055Tag1 c wt) :
    c.loopState t1.prev t1.curr t1.bs1 t1.paCur t1.saCur ⊢
    c.wp 15 [.i64 (BitVec.ofNat 64 wt.toNat), .i64 1#64, .i64 8#64, .i64 vecNoneNicheWord, .i64 c.sretPtr, .i64 24#64] := by
  have ⟨_, _, _, _, h1040_368⟩ := p055_ab0_1040_props c.hab
  rcases t1 with ⟨bs1, prev, curr, paCur, saCur, hbs1_le, hbs1_drop, hss_fc, hpa_in, hsa_in, herr, hk_b27⟩
  p055_unfold; iStart as [#hctx [ha0 [ha16 [hrec [ha1408 [hcur [ha1784 [hsret [hslice hheap]]]]]]]]]
  dsimp only [SessionRecordRawOwn, OptSessionStructureOwn]; iDestruct hrec as [%_h368 [hprevVec hcurr]]
  rw [show (c.ab 0 + 1040#64) + 0x18#64 = c.ab 0 + 1064#64 by bv_omega]
  cases curr with
  | some sd =>
    iDestruct (Entails.of_eq (sessionStructure_eq_head_tail320 m.Block (c.ab 0 + 1064#64) .full sd))
      with [hcurr] as [%hs344 [hli htail]]
    dsimp only [RustVecU8Own, ptsToU64]; iDestruct hli as ⟨%c0, %b0, %hc0P, hc0Cap, hc0Buf, hc0Len, hc0Rest⟩
    obtain ⟨_, hc0_le, hc0_63, hc0_ne, hc0_bnd⟩ := hc0P
    wp_steps
    wp_branch hne_m1
    · rw [show c.ab 0 + BitVec.ofNat 64 (1064 + 8) = (c.ab 0 + 1064#64) + 8#64 by bv_omega,
          show c.ab 0 + BitVec.ofNat 64 (1064 + 16) = (c.ab 0 + 1064#64) + 16#64 by bv_omega,
          show c.ab 0 + BitVec.ofNat 64 (1064 + 24) = (c.ab 0 + 1064#64) + 0x18#64 by bv_omega]
      simp only [↓reduceIte]
      iDestruct (p055_pack_ss_from_li m.Block (c.ab 0 + 1064#64) b0 c0 sd hs344 hc0_le hc0_63 hc0_ne hc0_bnd)
        with [hc0Cap hc0Buf hc0Len hc0Rest htail] as hss
      iDestruct (p055_pack_rec_some m.Block (c.ab 0) prev sd h1040_368) with [hprevVec hss] as hrec
      p055_apply (p055_tag1_b17_ok c ⟨bs1, prev, some sd, paCur, saCur, hbs1_le, hbs1_drop, hss_fc, hpa_in, hsa_in, herr, hk_b27⟩)
    · exfalso; simp [bne, ofNat64_add_one_ne_zero hc0_63] at hne_m1
  | none =>
    dsimp only [ptsToU64]; iDestruct hcurr as ⟨%tail336, %htP, hcTag, hcTail⟩; obtain ⟨_, htail336⟩ := htP
    wp_steps; wp_branch hne_m1; · exfalso; simp [vecNoneNicheWord] at hne_m1
    rw [show c.ab 0 + BitVec.ofNat 64 (1064 + 8) = c.ab 0 + 1072#64 by bv_omega]
    iMod (forget_ptsTo htail336) with [hcTail] as u1072
    iApply (p055_b16_init_ok c wt prev
      (ptsToUninit (c.ab 0 + 16#64) 1008 ∗ ptsToUninit (c.ab 0 + 1408#64) 368 ∗ c.cur bs1 ∗
       ptsToUninit (c.ab 0 + 1784#64) 24 ∗ ptsToUninit c.sretPtr 368 ∗
       ptsTo c.slicePtr c.dqSlice c.bs ∗ R.Heap paCur saCur) ?_)
    · iFrame
    · dsimp only [P055Ctx.wp]; iStart as [#hctx [ha0 [hrec [ha16 [ha1408 [hcur [ha1784 [hsret [hslice hheap]]]]]]]]]
      p055_apply (p055_tag1_b17_ok c ⟨bs1, prev, none, paCur, saCur, hbs1_le, hbs1_drop, hss_fc, hpa_in, hsa_in, herr, hk_b27⟩)

/-! ## 6. Outer `RecordStructure` Loop (`b2..b14`, `b26..b28`, `b54..b55`, `b69..b71`) -/

private abbrev P055OuterInv (fuel : Nat) (prev : List (List (BitVec 8)))
    (curr : Option ProtoSessionData) (cur : List (BitVec 8)) (pa sa : Nat) : Prop :=
  cur.length ≤ c.bs.length ∧ cur = c.bs.drop (c.bs.length - cur.length) ∧
  prev.length + cur.length ≤ FILE_CAP ∧ ssMaxVecLen (curr.getD emptySessionData) + cur.length ≤ FILE_CAP ∧
  genLoopCost mergeRecordField R.recordFieldP R.errP 0 fuel (prev, curr) cur ≤ pa ∧
  genLoopCost mergeRecordField R.recordFieldS R.errS 0 fuel (prev, curr) cur ≤ sa ∧
  R.floorP ≤ pa - genLoopCost mergeRecordField R.recordFieldP R.errP 0 fuel (prev, curr) cur ∧
  R.floorS ≤ sa - genLoopCost mergeRecordField R.recordFieldS R.errS 0 fuel (prev, curr) cur ∧
  (decodeSubmessageLoop mergeRecordField 0 fuel (prev, curr) cur).map Prod.fst = sessDec c.bs

private abbrev P055OuterJoin (fuel curLen : Nat) : Prop :=
  ∀ prev' curr' cur' pa' sa', cur'.length < curLen →
    P055OuterInv c fuel prev' curr' cur' pa' sa' →
    c.loopState prev' curr' cur' pa' sa' ⊢ c.wp27

private theorem mergeRecordField_len_le {prev prev' : List (List (BitVec 8))}
    {curr curr' : Option ProtoSessionData} {tag : Nat} {wt : WireType} {cur1 bs2 : List (BitVec 8)}
    (ht : tag = 1 ∨ tag = 2) (h : mergeRecordField (prev, curr) tag wt cur1 = some ((prev', curr'), bs2)) :
    bs2.length ≤ cur1.length := by
  rcases ht with rfl | rfl <;> simp only [mergeRecordField] at h
  · cases hm : mergeLengthDelimited (mergeSessionStructureField 99) wt (curr.getD emptySessionData) cur1 with
    | none => simp [hm] at h
    | some _ =>
      simp only [hm, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, _, hd⟩ := mergeLengthDelimited_some_drop (fun _ _ _ _ _ _ hs => (mergeSessionStructureField_some_drop hs).1) hm
      rw [← h.2, hd, List.length_drop]; omega
  · cases hm : mergeBytes wt cur1 with
    | none => simp [hm] at h
    | some _ =>
      simp only [hm, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨_, _, _, hd⟩ := mergeBytes_some_drop hm
      rw [← h.2, hd, List.length_drop]; omega

private theorem p055_outer_key_b10_ok
    (fuel : Nat) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
    (cur cur1 : List (BitVec 8)) (key : BitVec 64) (paCur saCur : Nat)
    (hnle0 : ¬ cur.length ≤ 0) (hinv : P055OuterInv c (fuel + 1) prev curr cur paCur saCur)
    (hdv : decodeVarint cur = some (key, cur1))
    (hcur1_lt : cur1.length < cur.length) (hcur1_le : cur1.length ≤ c.bs.length)
    (hcur1_drop : cur1 = c.bs.drop (c.bs.length - cur1.length))
    (hjoin_b27 : P055OuterJoin c fuel cur.length) :
    c.loopState prev curr cur1 paCur saCur ⊢
    c.wp 10 [.i64 key, .i64 1#64, .i64 8#64, .i64 vecNoneNicheWord, .i64 c.sretPtr, .i64 24#64] := by
  obtain ⟨_, _, hprev_fc, hss_fc, hpa_in, hsa_in, hfl_p, hfl_s, hdec_eq⟩ := hinv
  have ⟨hsumP, hsumS⟩ := R.err_sum_eq
  p055_unfold; iStart as [#hctx [ha0 [ha16 [hrec [ha1408 [hcur [ha1784 [hsret [hslice hheap]]]]]]]]]
  p055_decode_key false curr (
    have hres_n : sessDec c.bs = none := by
      rw [← hdec_eq, decodeSubmessageLoop_none_of_dk mergeRecordField 0 fuel (s := (prev, curr)) hnle0 hdk_n]; rfl
    rw [genLoopCost_none_of_dk mergeRecordField R.recordFieldP R.errP 0 fuel (s := (prev, curr)) hnle0 hdk_n] at hpa_in hfl_p
    rw [genLoopCost_none_of_dk mergeRecordField R.recordFieldS R.errS 0 fuel (s := (prev, curr)) hnle0 hdk_n] at hsa_in hfl_s)
  obtain ⟨wt, hwt_eq, htag_eq, htag_pos, htag_29, hdk⟩ :=
    decodeKey_some_of_valid hdv (by simpa using hhi) hlt6 (by simpa using ht0)
  set tag := key.toNat / 8
  have hloop_eq := decodeSubmessageLoop_step_eq mergeRecordField 0 fuel (s := (prev, curr)) hnle0 hdk
  have hcostP_eq := genLoopCost_step_eq mergeRecordField R.recordFieldP R.errP 0 fuel (s := (prev, curr)) hnle0 hdk
  have hcostS_eq := genLoopCost_step_eq mergeRecordField R.recordFieldS R.errS 0 fuel (s := (prev, curr)) hnle0 hdk
  have htag_tr : (BitVec.zeroExtend 64 (key.truncate 32 >>> 3)).truncate 32 = BitVec.ofNat 32 tag := by
    rw [htag_eq]; apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
  have hstep_ok : ∀ (prev' : List (List (BitVec 8))) (curr' : Option ProtoSessionData) (cur2 : List (BitVec 8))
      (paN saN : Nat), mergeRecordField (prev, curr) tag wt cur1 = some ((prev', curr'), cur2) →
      cur2.length < cur.length → cur2.length ≤ c.bs.length → cur2 = c.bs.drop (c.bs.length - cur2.length) →
      prev'.length + cur2.length ≤ FILE_CAP → ssMaxVecLen (curr'.getD emptySessionData) + cur2.length ≤ FILE_CAP →
      paCur - R.recordFieldP (prev, curr) tag wt cur1 ≤ paN →
      saCur - R.recordFieldS (prev, curr) tag wt cur1 ≤ saN →
      c.loopState prev' curr' cur2 paN saN ⊢ c.wp27 := fun prev' curr' cur2 paN saN hs' hlt2 hle2 hdr2 hp2 hss2 hpaN hsaN =>
    hjoin_b27 prev' curr' cur2 paN saN hlt2
      ⟨hle2, hdr2, hp2, hss2,
        by rw [hcostP_eq, hs'] at hpa_in; dsimp only at hpa_in; omega,
        by rw [hcostS_eq, hs'] at hsa_in; dsimp only at hsa_in; omega,
        by rw [hcostP_eq, hs'] at hfl_p; dsimp only at hfl_p; omega,
        by rw [hcostS_eq, hs'] at hfl_s; dsimp only at hfl_s; omega,
        by rw [← hdec_eq, hloop_eq, hs']⟩
  have hstep_err : mergeRecordField (prev, curr) tag wt cur1 = none →
      sessDec c.bs = none ∧
      R.floorP ≤ paCur - R.recordFieldP (prev, curr) tag wt cur1 ∧
      R.floorS ≤ saCur - R.recordFieldS (prev, curr) tag wt cur1 := fun hn =>
    ⟨by rw [← hdec_eq, hloop_eq, hn]; rfl,
     by rw [hcostP_eq, hn, Nat.add_zero] at hfl_p; omega,
     by rw [hcostS_eq, hn, Nat.add_zero] at hfl_s; omega⟩
  wp_steps
  wp_branch htag2
  · rw [htag_tr] at htag2; have ht2 := tag_eq_of_eq32 htag_29 (by decide) htag2
    rw [ht2] at hstep_ok hstep_err hcostP_eq hcostS_eq; rw [hwt_eq]
    p055_apply (p055_tag2_b21_ok c wt cur1 prev curr paCur saCur (by omega) hcur1_le hcur1_drop
      (by rw [hcostP_eq] at hpa_in; omega) (by rw [hcostS_eq] at hsa_in; omega) hstep_err
      (fun valBs bs2 paN saN hs' hle2 hdr2 hpaN hsaN =>
        have := mergeRecordField_len_le (Or.inr rfl) hs'
        hstep_ok (prev ++ [valBs]) curr bs2 paN saN hs' (by omega) hle2 hdr2 (by simp; omega) (by omega) hpaN hsaN))
  · have hne2 : tag ≠ 2 := fun h => by
      have h2 : (BitVec.zeroExtend 64 (key.truncate 32 >>> 3)).truncate 32 = 2#32 := by rw [htag_tr]; exact congrArg (BitVec.ofNat 32) h
      rw [AtomSep.conditionHolds_EQ_subPState, h2] at htag2; simp at htag2
    wp_steps
    wp_branch htag1
    · have hne1 : tag ≠ 1 := fun h => by
        have h1 : (BitVec.zeroExtend 64 (key.truncate 32 >>> 3)).truncate 32 = 1#32 := by rw [htag_tr]; exact congrArg (BitVec.ofNat 32) h
        rw [AtomSep.conditionHolds_NE_subPState, h1] at htag1; simp at htag1
      have hmrf_skip : mergeRecordField (prev, curr) tag wt cur1 = (skipUnknownAt 100 tag wt cur1).map fun r => ((prev, curr), r) := by
        unfold mergeRecordField; match tag, hne1, hne2 with | 0, _, _ | _ + 3, _, _ => rfl
      have hrfP_skip : R.recordFieldP (prev, curr) tag wt cur1 = R.errP := by
        unfold RecordDeserEnv.recordFieldP; match tag, hne1, hne2 with | 0, _, _ | _ + 3, _, _ => rfl
      have hrfS_skip : R.recordFieldS (prev, curr) tag wt cur1 = R.errS := by
        unfold RecordDeserEnv.recordFieldS; match tag, hne1, hne2 with | 0, _, _ | _ + 3, _, _ => rfl
      have herrP_le : R.errP ≤ paCur := by rw [hcostP_eq] at hpa_in; omega
      have herrS_le : R.errS ≤ saCur := by rw [hcostS_eq] at hsa_in; omega
      iDestruct (Entails.rfl) with [ha0 ha16 hrec ha1408 ha1784 hsret] as hfr
      wp_steps
      v2_call_c (sessDeserSubStack m) 8 g4 g1
        (uSubSkipFieldSpec R.Heap m.Block R.ErrHeap m.mallocStackNeed R.errP R.errS R.err72P R.err72S
          wt tag 100 (c.ab 0 + 1776#64) (c.ab 0 + 1024#64) c.slicePtr c.dqSlice c.bs cur1 paCur saCur)
        (R.sub_skip_field_ok wt tag 100 (c.ab 0 + 1776#64) (c.ab 0 + 1024#64) c.slicePtr c.dqSlice c.bs cur1 paCur saCur)
        stack (dsimp only [uSubSkipFieldSpec]; exact stk_skip m)
      dsimp only [uSubSkipFieldSpec]
      iSplitL [hcur hslice hheap]
      · have hwt_tr : (key &&& 0x7#64).truncate 8 = BitVec.ofNat 8 wt.toNat := by
          rw [hwt_eq]; apply BitVec.eq_of_toNat_eq; cases wt <;> decide
        iSplit; · exact ⟨hwt_tr, htag_tr, rfl, by decide, htag_29, by decide, hcur1_le, hcur1_drop, c.hbs_cap, c.hbnd, herrP_le, herrS_le⟩
        iFrame
      iIntros %r_sk hskPost; iDestruct hfr as [ha0 ha16 hrec ha1408 ha1784 hsret]
      cases hsk : skipUnknownAt 100 tag wt cur1 with
      | none =>
        dsimp only; iDestruct hskPost as [%hr_nz [hbp [ha1024 [hslice [herr hheap]]]]]
        obtain ⟨hres_n, hfl_p', hfl_s'⟩ := hstep_err (by rw [hmrf_skip, hsk]; rfl)
        rw [hrfP_skip] at hfl_p'; rw [hrfS_skip] at hfl_s'
        wp_branch hnz_sk; swap; · exfalso; exact hr_nz (bne_eq_false_iff_eq.mp hnz_sk)
        wp_steps; wp_jump; p055_tier0_err 4 r_sk; dsimp only [ptsToU64]
        p055_apply (p055_b74_ok c r_sk prev curr paE saE hres_n (by omega) (by omega))
      | some cur2 =>
        dsimp only; iDestruct hskPost as [%hskP [hcur2 [hslice hheap]]]
        obtain ⟨hr0, hcur2_le, hcur2_drop⟩ := hskP; subst hr0
        have hcur2_lt : cur2.length < cur.length := by
          obtain ⟨k2, _, h2⟩ := skipField_some_drop (2 * cur1.length + 2) 100 tag wt cur1 cur2 hsk
          rw [h2, List.length_drop]; omega
        wp_branch hnz_sk; · exfalso; simp at hnz_sk
        p055_apply (hstep_ok prev curr cur2 paCur saCur (by rw [hmrf_skip, hsk]; rfl) hcur2_lt
          hcur2_le hcur2_drop (by omega) (by omega) (Nat.sub_le _ _) (Nat.sub_le _ _))
    · rw [htag_tr] at htag1; have ht1 := tag_eq_of_not_ne32 htag_29 (by decide) htag1
      rw [ht1] at hstep_ok hstep_err hcostP_eq hcostS_eq; rw [hwt_eq]
      p055_apply (p055_tag1_b15_ok c ⟨cur1, prev, curr, paCur, saCur, hcur1_le, hcur1_drop, (by omega),
        (by rw [hcostP_eq] at hpa_in; omega), (by rw [hcostS_eq] at hsa_in; omega), hstep_err,
        (fun sd' bs2 paN saN hs' hle2 hdr2 hss2 hpaN hsaN =>
          have := mergeRecordField_len_le (Or.inl rfl) hs'
          hstep_ok prev (some sd') bs2 paN saN hs' (by omega) hle2 hdr2 (by omega)
            (by dsimp only [Option.getD]; omega) hpaN hsaN)⟩)

private theorem p055_outer_loop_b2_ok :
    ∀ (fuel : Nat) (prev : List (List (BitVec 8))) (curr : Option ProtoSessionData)
      (cur : List (BitVec 8)) (paCur saCur : Nat),
      cur ≠ [] → cur.length < fuel → P055OuterInv c fuel prev curr cur paCur saCur →
      c.loopState prev curr cur paCur saCur ⊢
      c.wp 2 [.i64 (c.ab 0 + 1024#64), .i64 (BitVec.ofNat 64 cur.length), .i64 (c.ab 0 + 1032#64),
        .i64 c.sretPtr, .i64 1#64, .i64 8#64, .i64 vecNoneNicheWord, .i64 24#64] := by
  have hbs64 := c.hbs64; have ⟨hsumP, hsumS⟩ := R.err_sum_eq
  intro fuel; induction fuel with
  | zero => intro _ _ _ _ _ _ hlt; omega
  | succ fuel ih =>
    intro prev curr cur paCur saCur hcur_ne hlt_f hinv
    have ⟨hcur_le, hcur_drop, hprev_fc, hss_fc, hpa_in, hsa_in, hfl_p, hfl_s, hdec_eq⟩ := hinv
    have hnle0 : ¬ cur.length ≤ 0 := by have := List.length_pos_of_ne_nil hcur_ne; omega
    have herrP_le : R.errP ≤ paCur := Nat.le_trans (genLoopCost_err_le _ _ _ 0 fuel _ cur hnle0) hpa_in
    have herrS_le : R.errS ≤ saCur := Nat.le_trans (genLoopCost_err_le _ _ _ 0 fuel _ cur hnle0) hsa_in
    have herr_dv : decodeVarint cur = none →
        sessDec c.bs = none ∧ R.floorP ≤ paCur - R.errP ∧ R.floorS ≤ saCur - R.errS := fun hdv => by
      have hdk_n : decodeKey cur = none := by simp [decodeKey, hdv]
      refine ⟨by rw [← hdec_eq, decodeSubmessageLoop_none_of_dk mergeRecordField 0 fuel (s := (prev, curr)) hnle0 hdk_n]; rfl, ?_, ?_⟩
      · rwa [genLoopCost_none_of_dk mergeRecordField R.recordFieldP R.errP 0 fuel (s := (prev, curr)) hnle0 hdk_n] at hfl_p
      · rwa [genLoopCost_none_of_dk mergeRecordField R.recordFieldS R.errS 0 fuel (s := (prev, curr)) hnle0 hdk_n] at hfl_s
    have hjoin_b27 : P055OuterJoin c fuel cur.length := by
      intro prev' curr' cur' pa' sa' hlt' hinv'
      p055_unfold; iStart as [#hctx [ha0 [ha16 [hrec [ha1408 [hcur [ha1784 [hsret [hslice hheap]]]]]]]]]
      dsimp only [P055Ctx.cur, ProstBufCursorOwn, ptsToU64]
      iDestruct hcur as [%hcurP' [hbp [hs0 hs1]]]; obtain ⟨_, _, hcur'_bnd⟩ := hcurP'
      rw [show (c.ab 0 + 1024#64) + 8#64 = c.ab 0 + 1032#64 by bv_omega]
      wp_steps_off
      wp_branch hnz
      · have hne' : cur' ≠ [] := fun h => by subst h; simp at hnz
        p055_pack_cur hcur'_bnd; p055_apply (ih prev' curr' cur' pa' sa' hne' (by omega) hinv')
      · obtain ⟨hle', _, _, _, _, _, hflp', hfls', hdec'⟩ := hinv'
        have hnil' : cur' = [] := List.eq_nil_of_length_eq_zero ((ofNat64_eq_zero_iff (by omega)).mp (bne_eq_false_iff_eq.mp hnz))
        subst hnil'
        have hres_ok : sessDec c.bs = some (prev', curr') := by rw [← hdec']; cases fuel with | zero => omega | succ _ => rfl
        have hcp0 : genLoopCost mergeRecordField R.recordFieldP R.errP 0 fuel (prev', curr') [] = 0 := by cases fuel with | zero => omega | succ _ => rfl
        have hcs0 : genLoopCost mergeRecordField R.recordFieldS R.errS 0 fuel (prev', curr') [] = 0 := by cases fuel with | zero => omega | succ _ => rfl
        rw [hcp0, Nat.sub_zero] at hflp'; rw [hcs0, Nat.sub_zero] at hfls'
        wp_jump; iMod (p055_forget_slice16 (c.ab 0) _ _) with [hs0 hs1] as ha1024
        p055_apply (p055_b86_ok c prev' curr' pa' sa' hres_ok hflp' hfls')
    have hjoin_b10 := fun key cur1 hdv hlt1 hle1 hdrop1 =>
      p055_outer_key_b10_ok c fuel prev curr cur cur1 key paCur saCur hnle0 hinv hdv hlt1 hle1 hdrop1 hjoin_b27
    have hjoin_b6 : (11 ≤ cur.length ∨ (cur.getLast hcur_ne).getLsbD 7 = false) →
        c.sliceState prev curr cur paCur saCur ⊢
        c.wp 6 [.i64 (c.slicePtr + BitVec.ofNat 64 (c.bs.length - cur.length)), .i64 (BitVec.ofNat 64 cur.length),
          .i64 (c.ab 0 + 1032#64), .i64 (c.ab 0 + 1024#64), .i64 c.sretPtr,
          .i64 1#64, .i64 8#64, .i64 vecNoneNicheWord, .i64 24#64] := fun hcond => by
      p055_unfold; iStart as [#hctx [ha0 [ha16 [hrec [ha1408 [hbp [hs0 [hs1 [ha1784 [hsret [hslice hheap]]]]]]]]]]]
      p055_varint_slice cur hcur_ne hcur_le hcur_drop false 4 curr (wp_steps; wp_jump; wp_steps; wp_jump) (
        p055_pack_cur hcurN_bnd; p055_apply (hjoin_b10 vOut curNext hdv hcurN_lt hcurN_le hcurN_drop))
    p055_unfold; iStart as [#hctx [ha0 [ha16 [hrec [ha1408 [hcur [ha1784 [hsret [hslice hheap]]]]]]]]]
    dsimp only [P055Ctx.cur, ProstBufCursorOwn, ptsToU64]
    iDestruct hcur as [%hcurP [hbp [hs0 hs1]]]; obtain ⟨_, _, hcur_bnd⟩ := hcurP
    rw [show (c.ab 0 + 1024#64) + 8#64 = c.ab 0 + 1032#64 by bv_omega]
    rcases cur with _ | ⟨b0, rest⟩; · exact absurd rfl hcur_ne
    p055_varint_3path hjoin_b6 hcur_ne hcur_le hcur_drop hcur_bnd (
      obtain ⟨hres_n, hflp_n, hfls_n⟩ := herr_dv hdv
      wp_branch hb0; · exfalso; simp at hb0
      wp_jump; p055_tier0_err 4 v1; iMod (forget_sliceRef _ _ _) with [hsl] as ha1024; dsimp only [ptsToU64]
      p055_apply (p055_b74_ok c v1 prev curr paE saE hres_n (by omega) (by omega))
    ) (p055_apply (hjoin_b10 vOut curNext hdv hcurN_lt hcurN_le hcurN_drop)) (wp_steps; wp_jump; wp_steps; wp_jump) (
      p055_pack_cur hr_bnd; p055_apply (hjoin_b10 (b0.signExtend 64) rest hdv (by simp) hr_le hr_drop))

/-! ## 7. Non-Empty Entry & Public Exports (`P055`) -/

private theorem p055_nonempty_b0_ok (pa0 sa0 : Nat) (hbs_ne : c.bs ≠ [])
    (hpa0 : R.recordDecodeP c.bs ≤ pa0) (hsa0 : R.recordDecodeS c.bs ≤ sa0)
    (hflp : R.floorP ≤ pa0 - R.recordDecodeP c.bs) (hfls : R.floorS ≤ sa0 - R.recordDecodeS c.bs) :
    (□ ctx ∗ ((ptsToUninit c.sretPtr 368 ∗ ptsTo c.slicePtr c.dqSlice c.bs ∗ R.Heap pa0 sa0) ∗
      ptsToUninit (c.ab 0) 1808)) ⊢
    c.wp 0 [.i64 c.sretPtr, .i64 c.slicePtr, .i64 (BitVec.ofNat 64 c.bs.length)] := by
  have hbs64 := c.hbs64; have ⟨_, _, _, h1040_24, h1040_368⟩ := p055_ab0_1040_props c.hab
  dsimp only [P055Ctx.wp]; iStart as [#hctx [[hsret [hslice hheap]] hab0]]
  p055_b0_prologue (c.ab 0) c.hro c.hpl
  wp_branch hlen0
  · exfalso; exact hbs_ne (List.eq_nil_of_length_eq_zero ((ofNat64_eq_zero_iff hbs64).mp hlen0))
  · wp_steps; wp_jump
    iDestruct (Entails.of_eq (by symm; close_uninit_split :
      ptsToUninit (c.ab 0 + 1072#64) 704 = (ptsToUninit (c.ab 0 + 1072#64) 336 ∗
        ptsToUninit (c.ab 0 + 1408#64) 368))) with [u1072] as [u1072 u1408]
    iDestruct (Entails.of_eq (ptsTo_u128_cst250_eq_pair64 (c.ab 0 + 1056#64))) with [u1056] as [u1056a u1064a]
    rw [show (c.ab 0 + 1056#64) + 8#64 = c.ab 0 + 1064#64 by bv_omega]
    iMaterialize u1072 as ⟨%t336, %ht336, h1072⟩
    rw [show c.ab 0 + 1064#64 = (c.ab 0 + 1040#64) + 0x18#64 by bv_omega,
        show c.ab 0 + 1072#64 = ((c.ab 0 + 1040#64) + 0x18#64) + 8#64 by bv_omega]
    iDestruct (p055_pack_opt_none m.Block ((c.ab 0 + 1040#64) + 0x18#64) t336
      (by rw [show (c.ab 0 + 1040#64) + 0x18#64 = c.ab 0 + 1064#64 by bv_omega]; exact c.ab0_off (off := 1064) (len := 344) (by omega)) ht336)
      with [u1064a h1072] as hcurr0
    have hpr0 := p055_pack_rec_ok m.Block (c.ab 0 + 1040#64) 8#64 0 [] none h1040_368
      (Nat.le_refl _) (by decide) (by decide) (by decide) (by decide) (by decide)
    simp only [↓reduceIte, List.length_nil, emp_sepConj, show (c.ab 0 + 1040#64) + 8#64 = c.ab 0 + 1048#64 by bv_omega,
      show (c.ab 0 + 1040#64) + 16#64 = c.ab 0 + 1056#64 by bv_omega,
      show BitVec.zeroExtend 64 (8#32 : BitVec 32) = 8#64 from rfl] at hpr0 ⊢
    iDestruct (hpr0) with [u1040 u1048 u1056a hcurr0] as hrec0
    iDestruct (p055_pack_cursor (c.ab0_off (off := 1776) (len := 8) (by omega))
      (c.ab0_off (off := 1024) (len := 16) (by omega)) c.hbnd) with [u1776 u1024 u1032] as hcur0
    simp only [show BitVec.zeroExtend 64 (1#32 : BitVec 32) = 1#64 from rfl,
      show BitVec.zeroExtend 64 (24#32 : BitVec 32) = 24#64 from rfl]
    iApply (p055_outer_loop_b2_ok c (c.bs.length + 1) [] none c.bs pa0 sa0
      hbs_ne (by omega) ⟨Nat.le_refl _, by simp, by simp; exact c.hbs_fc,
        by change 0 + c.bs.length ≤ FILE_CAP; have := c.hbs_fc; omega,
        hpa0, hsa0, hflp, hfls, rfl⟩)
    p055_unfold; dsimp only [P055Ctx.cur]; simp only [Nat.sub_self, BitVec.add_zero]; iFrame

end P055Proofs2

public section

theorem session_record_deserialize_unified_atom_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
    (physAvail slotsAvail codecPhys codecSlots : Nat)
    (hEnter : ∀ (b0 : BitVec 8) (rest : List (BitVec 8)) (pc : BitVec 64) (P F : SepProp)
        (post : BitVec 64 → SepProp),
      bs = b0 :: rest → bs.length ≤ FILE_CAP →
      codecPhys ≤ physAvail → codecSlots ≤ slotsAvail →
      (P ⊢ m.Heap physAvail slotsAvail ∗ F) →
      (∀ (R : RecordDeserEnv onExit pl ctx m (physAvail - codecPhys) (slotsAvail - codecSlots))
         (pa0 sa0 : Nat),
        R.recordDecodeP bs ≤ pa0 → R.recordDecodeS bs ≤ sa0 →
        R.floorP ≤ pa0 - R.recordDecodeP bs → R.floorS ≤ sa0 - R.recordDecodeS bs →
        Reaches onExit pc (R.Heap pa0 sa0 ∗ F) post) →
      Reaches onExit pc P post)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr sessionRecordDeserializeAtom.id) ctx
      (sessionRecordDeserializeSpec m sessDec sretPtr slicePtr dqSlice bs
        physAvail slotsAvail codecPhys codecSlots) := by
  rcases bs with _ | ⟨b0, rest⟩
  · exact p055_empty_atom_ok m sretPtr slicePtr dqSlice physAvail slotsAvail codecPhys codecSlots
      hpl hsess hro hrt
  · apply AbiCallOk.of_exact_stack; intro rb0 hsp0
    refine Reaches.mono_pre (P' :=
      ⌜rb0.x8 = sretPtr ∧ rb0.x0 = slicePtr ∧ rb0.x1 = BitVec.ofNat 64 (b0 :: rest).length ∧
        sretPtr.toNat + 368 ≤ 2 ^ 64 ∧ slicePtr.toNat + (b0 :: rest).length ≤ 2 ^ 64 ∧
        (b0 :: rest).length ≤ FILE_CAP ∧ codecPhys ≤ physAvail ∧ codecSlots ≤ slotsAvail⌝ ∗
      (ctx ∗ regsOwn rb0 ∗ StackBelow rb0.sp (sessDeserStackNeed m) ∗
        ptsToUninit sretPtr 368 ∗ ptsTo slicePtr dqSlice (b0 :: rest) ∗ m.Heap physAvail slotsAvail))
      (by dsimp only [sessionRecordDeserializeSpec, sessDeserStackNeed]; sep_perm) ?_
    refine Reaches.pure_left fun ⟨hsret_eq, hslice_eq, hlen_eq, hsret368, hbnd, hbs_fc, hpa_in, hsa_in⟩ => ?_
    refine hEnter b0 rest (pl.atomAddr sessionRecordDeserializeAtom.id) _ _ _ rfl hbs_fc hpa_in hsa_in
      (by sep_perm) fun R pa0 sa0 hpa0 hsa0 hflp hfls => ?_
    have hok := p055_lift_v2_mod16 m sretPtr slicePtr (b0 :: rest).length True
      (ptsToUninit sretPtr 368 ∗ ptsTo slicePtr dqSlice (b0 :: rest) ∗ R.Heap pa0 sa0)
      (p055TailPost m sretPtr slicePtr dqSlice (b0 :: rest) (physAvail - codecPhys) (slotsAvail - codecSlots) [])
      hpl hsess fun ab hab _ =>
        let c : P055Ctx (ctx := ctx) m R :=
          { ab, hab, sretPtr, slicePtr, dqSlice, bs := b0 :: rest, hsret368, hbs_fc, hbnd, hpl, halloc, hro, hrt, hm }
        p055_nonempty_b0_ok c pa0 sa0 (List.cons_ne_nil _ _) hpa0 hsa0 hflp hfls
    exact Reaches.mono_pre (by
      dsimp only; rw [pure_eq_emp ⟨hsret_eq, hslice_eq, hlen_eq, trivial⟩, emp_sepConj]; sep_perm)
      (hok rb0 (sessDeserStackNeed m) hsp0 (Nat.le_refl _))

section DeserGenExports
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
  {ssPhys ssSlots : ProtoSessionData → Nat → WireType → List (BitVec 8) → Nat}
  {bPhys : Nat → Nat} {bSlots : Nat} {gPhys gSlots : Nat → Nat}
  (rc : RecordDeserCodecs onExit pl ctx m ssPhys ssSlots bPhys bSlots gPhys gSlots)
  (hb72_p : ∀ n, mallocPhysCost 72 ≤ bPhys n)
  (hb72_s : mallocSlotsCost 72 ≤ bSlots)
  (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
  (physAvail slotsAvail codecPhys codecSlots : Nat)
  (hcp : recordDecodeGenPhys ssPhys bPhys gPhys bs ≤ codecPhys)
  (hcs : recordDecodeGenSlots ssSlots bSlots gSlots bs ≤ codecSlots)
  (hpl : ProtocolPlacementCore pl)
  (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
  (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
  (hro : ctx ⊢ ProtocolMergedRoCtx pl)
  (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
include rc hb72_p hb72_s hcp hcs hpl halloc hsess hro hrt hm

theorem session_record_deserialize_gen_atom_ok :
    AbiCallOk onExit (pl.atomAddr sessionRecordDeserializeAtom.id) ctx
      (sessionRecordDeserializeSpec m sessDec sretPtr slicePtr dqSlice bs
        physAvail slotsAvail codecPhys codecSlots) :=
  session_record_deserialize_unified_atom_ok m sretPtr slicePtr dqSlice bs
    physAvail slotsAvail codecPhys codecSlots
    (fun _ _ _ _ _ _ _ _ hpa_in hsa_in hex hk =>
      let R := RecordDeserEnv.ofCodecs m rc hb72_p hb72_s (physAvail - codecPhys) (slotsAvail - codecSlots)
      Reaches.mono_pre (by rw [ofCodecs_Heap]; exact hex)
        (hk R physAvail slotsAvail
          (by rw [ofCodecs_recordDecodeP_eq]; exact Nat.le_trans hcp hpa_in)
          (by rw [ofCodecs_recordDecodeS_eq]; exact Nat.le_trans hcs hsa_in)
          (by rw [ofCodecs_floorP, ofCodecs_recordDecodeP_eq]; exact Nat.sub_le_sub_left hcp physAvail)
          (by rw [ofCodecs_floorS, ofCodecs_recordDecodeS_eq]; exact Nat.sub_le_sub_left hcs slotsAvail)))
    hpl halloc hsess hro hrt hm

theorem session_record_deserialize_gen_sym_ok :
    AbiCallOk onExit (pl.symAddr sessionRecordDeserializeSym) ctx
      (sessionRecordDeserializeSpec m sessDec sretPtr slicePtr dqSlice bs
        physAvail slotsAvail codecPhys codecSlots) := by
  unfold sessionRecordDeserializeSym; rw [hpl.sym_29]
  exact session_record_deserialize_gen_atom_ok m rc hb72_p hb72_s sretPtr slicePtr dqSlice bs
    physAvail slotsAvail codecPhys codecSlots hcp hcs hpl halloc hsess hro hrt hm

end DeserGenExports

theorem recordDecodeGenPhys_stateless_eq (bs : List (BitVec 8)) :
    recordDecodeGenPhys (ssMergeFieldPhys 99) bytesFieldPhys grow24Phys bs =
      recordDecodePhys bs := by
  have hf : recordFieldGenPhys (ssMergeFieldPhys 99) bytesFieldPhys grow24Phys =
      recordFieldPhys := by funext st tag wt b; rfl
  unfold recordDecodeGenPhys recordDecodePhys; rw [hf]

theorem recordDecodeGenSlots_stateless_eq (bs : List (BitVec 8)) :
    recordDecodeGenSlots (ssMergeFieldSlots 99) bytesFieldSlots grow24Slots bs =
      recordDecodeSlots bs := by
  have hf : recordFieldGenSlots (ssMergeFieldSlots 99) bytesFieldSlots grow24Slots =
      recordFieldSlots := by funext st tag wt b; rfl
  unfold recordDecodeGenSlots recordDecodeSlots; rw [hf]

section DeserExports
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
  (codecs : ProtocolSessionRecordCodecs onExit pl ctx m)
  (sretPtr slicePtr : BitVec 64) (dqSlice : Dfrac) (bs : List (BitVec 8))
  (physAvail slotsAvail codecPhys codecSlots : Nat)
  (hcp : recordDecodePhys bs ≤ codecPhys)
  (hcs : recordDecodeSlots bs ≤ codecSlots)
  (hpl : ProtocolPlacementCore pl)
  (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
  (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
  (hro : ctx ⊢ ProtocolMergedRoCtx pl)
  (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx)
include codecs hcp hcs hpl halloc hsess hro hrt hm

theorem session_record_deserialize_atom_ok :
    AbiCallOk onExit (pl.atomAddr sessionRecordDeserializeAtom.id) ctx
      (sessionRecordDeserializeSpec m sessDec sretPtr slicePtr dqSlice bs
        physAvail slotsAvail codecPhys codecSlots) :=
  session_record_deserialize_gen_atom_ok m
    (RecordDeserCodecs.ofStateless codecs hpl.runtime hrt hm)
    (fun n => by unfold bytesFieldPhys varintErrPhys; omega)
    (by unfold bytesFieldSlots varintErrSlots; omega)
    sretPtr slicePtr dqSlice bs physAvail slotsAvail codecPhys codecSlots
    (by rwa [recordDecodeGenPhys_stateless_eq])
    (by rwa [recordDecodeGenSlots_stateless_eq])
    hpl halloc hsess hro hrt hm

theorem session_record_deserialize_sym_ok :
    AbiCallOk onExit (pl.symAddr sessionRecordDeserializeSym) ctx
      (sessionRecordDeserializeSpec m sessDec sretPtr slicePtr dqSlice bs
        physAvail slotsAvail codecPhys codecSlots) := by
  unfold sessionRecordDeserializeSym; rw [hpl.sym_29]
  exact session_record_deserialize_atom_ok m codecs sretPtr slicePtr dqSlice bs
    physAvail slotsAvail codecPhys codecSlots hcp hcs hpl halloc hsess hro hrt hm

end DeserExports

end

end LibsignalBinary.Proofs.Protocol.SessionRecord6
