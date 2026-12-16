/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement2 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionRecord4a -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
import ProofLib.ABI.V2
import ProofLib.IPM
import ProofLib.VDec.V2
import VerifiedLibraries.MuslRust
import GeneratedLean.VDec.ProtoRecPrevIterNextDecomp
import LibsignalBinary.Specifications.LibsignalSignalMessage
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs
import LibsignalBinary.Proofs.Protocol.DropGlue
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMerge1a
import LibsignalBinary.Proofs.Protocol.SessionMerge1
import LibsignalBinary.Proofs.Protocol.SessionMerge2a
import LibsignalBinary.Proofs.Protocol.SessionMerge3a
import LibsignalBinary.Proofs.Protocol.SessionMerge3b
import LibsignalBinary.Proofs.Protocol.SessionMerge3e
import LibsignalBinary.Proofs.Protocol.SessionRecord2c
import LibsignalBinary.Proofs.Protocol.VDecV2Base
import LibsignalBinary.Proofs.Protocol.ProtoVDecCommon

/-!
# `PreviousSessionStates::next` VDec V2 Contract (`P063`, `Protocol.SessionRecord4`)

Proves `previous_session_states_next_atom_ok` (`P063`) via `ProofLib.VDec.V2`
(`GeneratedLean.VDec.ProtoRecPrevIterNextDecomp`) over
`SessionMerge1a.decodeSessionStructureAt 100` for [LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

namespace LibsignalBinary.Proofs.Protocol.SessionRecord4

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk Dfrac SepProp SepPersistent Entails emp
  ptsTo ptsToU32 ptsToU64 ptsToUninit CodeAtomLoaded RODataAtomLoaded
  ptsTo_nil ptsToUninit_add sepConj_assoc
)
open AtomSep.ObjLink (LinkPlacement)
open AtomSep.ABI.V2 (
  CallSpec CallSig RegLoc AbiVal AtomVeneersLoaded
  atomVeneersLoaded_of_noVeneers abiCallOk_of_fnSpecAt_conseq
)
open VerifiedLibraries.Mallocng (MallocngIface)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.MuslRust (memcpyUninitSpec)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint decodeKey)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx ProtocolSessionCoreCtx
  ProtocolMergedRoCtx ro_alias_cst16_off4e0
)
open LibsignalBinary.Proofs.Protocol.Placement2 (ProtocolFmtAndErrRoCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (
  vecNoneNicheWord speTagBaseWord
  RustVecU8Own RustVecU8SliceOwn ProtoSessionData SessionStructureOwn
)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  SliceRefOwn prostDecodeErrorFromCallSpec decodeVarintSlowCallSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  ProstBufCursorOwn ProstDecodeErr0Own decodeVarintSliceSpec
)
open LibsignalBinary.Proofs.Protocol.DropGlue (
  dropGlueSessionStructureSpec dropGlueDecodeErrorBoxSpec
  drop_glue_session_structure_atom_ok drop_glue_decode_error_box_atom_ok
)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (ofNat64_add_one_ne_zero memcpy_in_rt)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (
  PROTO_LEN_CAP emptySessionData
  decodeSubmessageLoop mergeSessionStructureField decodeSessionStructureAt
  varintErrPhys varintErrSlots ssMergeFieldPhys ssMergeFieldSlots
  submessageLoopPhys submessageLoopSlots
)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (
  ProstDecodeErrLeOwn ssMaxVecLen mergeSessionStructureField_some_drop
  drop_chain decodeVarint_fast1 prostDecodeErrLe_of_err0
  prostDecodeErrLe_to_box4 prostDecodeErrLe_peek_nz prostKindNonOwning_of_word
)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (
  ofNat64_eq_zero_iff prostDecodeErrLe_of_inner0
  decodeKey_none_of_hi32 decodeKey_none_of_wt_ge6 decodeKey_none_of_tag0 decodeKey_some_of_valid
)
open LibsignalBinary.Proofs.Protocol.SessionMerge3a (decodeVarint_len_drop)
open LibsignalBinary.Proofs.Protocol.SessionMerge3b (
  proto_cap_lt64 subDecodeVarintSliceSpec subDecodeVarintSlowSpec
  sub_decode_varint_slice_ok sub_decode_varint_slow_ok
)
open LibsignalBinary.Proofs.Protocol.SessionMerge3e (
  ptsTo_sub_cons_u8 ptsTo_sub_last_u8 ptsTo_split_at_drop
  fast1_cursor_advance_u64 slice_varint_cursor_advance_u64
  ptsTo_pair64_split decodeKey_none_of_varint_none
)
open LibsignalBinary.Proofs.Protocol.SessionRecord1 (
  prevSessionStatesNextAtom prevSessionDecodePhys prevSessionDecodeSlots
  ProtocolSessionRecordCodecs sessionStructureMergeFieldSpec
)
open LibsignalBinary.Proofs.Protocol.SessionRecord2c (
  SessionTail320Own reloc_sessionTail320 sessionStructure_eq_head_tail320
)
open LibsignalBinary.Proofs.Protocol.SessionRecord4a (
  prevIterNoneWord PrevIterNextOutOwn prevNextPhys prevNextSlots PrevNextBounded
  prevNextSubStack prevNextStackNeed prevNextSubStack_bounds
  previousSessionStatesNextSpec
  cst16_off4e0_extract cst16_off4e0_le128 lanon_169_extract lanon_169_len lanon_169_bound
  pack_empty_session_structure
)
open LibsignalBinary.Generated.Protocol (
  cst16_off4e0Atom cst16_off4e0AtomId
  lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom
  lanon_c518ed943afc4d1f65a73b0e5cb56628_169AtomId
)
open LibsignalBinary.Proofs.Protocol.VDecV2Base (
  g0 g1 g2 g3 g5 v2Cfg ptsToU64_zero_split ptsToU64_one_split
)
open LibsignalBinary.Proofs.Protocol.ProtoVDecCommon (
  u_split u_join forget_ptsTo forget_u64 forget_u64_pair forget_vec_hdr forget_sliceRef forget_cursor
  forget_cursor_all forget_res24 ptsTo_join_u64 unpack_vec_u8
  lsb7_false_of_sext32_zext64_lsb31_false
)
open VDec.IR (AllocaId Val)
open VDec.Lift (FrameLayout)
open VDec.V2 (CallCfg wpBlock)
open GeneratedLean.VDec.ProtoRecPrevIterNextDecomp (
  protoRecPrevIterNextMachCFG protoRecPrevIterNextHints protoRecPrevIterNextIR
  protoRecPrevIterNext_decompiled
)

/-! ## 1. ProofLib V2 Infrastructure & Memory Helpers -/

private abbrev p063Cfg {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (m : MallocngIface onExit pl) : CallCfg :=
  v2Cfg pl protoRecPrevIterNextMachCFG protoRecPrevIterNextHints (prevNextSubStack m)

set_option hygiene false in
local macro "v2_call_c" sym:num aLocs:ident rLocs:ident abi:term:max hok:term:max
    " stack " hst:tactic : tactic => `(tactic|
  v2_call_abi protoRecPrevIterNextMachCFG protoRecPrevIterNextHints
    (prevNextSubStack m) $sym $aLocs $rLocs $abi $hok stack $hst)

set_option hygiene false in
local macro "p063_memcpy" bs:ident hlen:term:max dst:term:max src:term:max
    hdst:tactic hsrc:tactic hd:ident hs:ident hdo:ident : tactic => `(tactic| (
  v2_call_c 2 g3 g1 (memcpyUninitSpec .full $bs) (memcpy_in_rt .full $bs c.hpl c.hrt)
    stack (exact Nat.zero_le _)
  dsimp only [memcpyUninitSpec]
  iSplitL [$hd $hs]
  · iSplit
    · exact ⟨by change ($bs).length = _; exact $hlen, by $hdst:tactic, by $hsrc:tactic⟩
    change AtomSep.IPM.EnvsEntails _ _ (ptsToUninit $dst _ ∗ ptsTo $src .full $bs)
    iFrame
  iIntros %mcRet [$hdo:ident [$hs:ident %_hmc]]))

set_option hygiene false in
local macro "p063_reloc_tail" src:term:max dst:term:max hdst:tactic hsrc:tactic
    htailIn:ipmWithHyp hd:ident htailOut:ident huSrc:ipat : tactic => `(tactic| (
  iDestruct (reloc_sessionTail320 m.Block .full sd $src $dst (by $hdst:tactic))
    with [$htailIn] as ⟨%rawT, %hrawT, hrawSrc, hrawBack⟩
  p063_memcpy rawT hrawT $dst $src $hdst $hsrc $hd hrawSrc hdstMem
  iApplyWand hrawBack hdstMem as $htailOut
  iMod (forget_ptsTo hrawT) with [hrawSrc] as $huSrc))

set_option hygiene false in
local macro "p063_key_err" tag:num wexpr:term:max hpre_step:tactic hpost_step:tactic : tactic => `(tactic| (
  simp only [decodeSubmessageLoop, submessageLoopPhys, submessageLoopSlots, hnle, ↓reduceIte,
    hdk_n, Option.map_none] at hpa_in hsa_in hpa_out hsa_out hres_eq
  $hpre_step
  iMod (forget_cursor_all (c.allocaBase 0 + 680#64) (c.allocaBase 0 + 320#64)
    (l.rawBuf + BitVec.ofNat 64 (l.raw.length - bs1.length)) bs1) with [hcur] as [hab680 hab320]
  $hpost_step
  rw [show $wexpr = speTagBaseWord + BitVec.ofNat 64 $tag by decide]
  iApply (p063_err_kind_b24 c (speTagBaseWord + BitVec.ofNat 64 $tag) $tag sd paCur saCur
    (ptsTo l.rawBuf l.dqSlice l.raw ∗ l.R) (by decide) rfl
    (by unfold varintErrPhys at hpa_in; omega) (by unfold varintErrSlots at hsa_in; omega) fun rv => by
      rw [hres_eq]; iStart as [ho [hh [ha [hr hR]]]]
      iApply (l.hret rv (paCur - mallocPhysCost 72) (saCur - mallocSlotsCost 72)
        (by unfold varintErrPhys at hpa_out; omega) (by unfold varintErrSlots at hsa_out; omega))
      iFrame)))

private theorem p063_u336_eq (a : BitVec 64) :
    ptsToUninit (a + 336#64) 344 = (ptsToUninit (a + 336#64) 320 ∗ ptsToUninit (a + 656#64) 24) :=
  (by close_uninit_split :
    (ptsToUninit (a + 336#64) 320 ∗ ptsToUninit (a + 656#64) 24) =
      ptsToUninit (a + 336#64) 344).symm

private theorem extract_vec_slice_ptsTo {block : BitVec 64 → Nat → SepProp}
    (rawBuf : BitVec 64) (dq : Dfrac) (eCap : Nat) (raw : List (BitVec 8))
    (hle : raw.length ≤ eCap) :
    (if eCap = 0 then emp
     else ptsTo rawBuf dq raw ∗
       (if dq = .full then ptsToUninit (rawBuf + BitVec.ofNat 64 raw.length) (eCap - raw.length) ∗
          block rawBuf eCap else emp)) =
    (ptsTo rawBuf dq raw ∗
      if eCap = 0 then emp
      else if dq = .full then ptsToUninit (rawBuf + BitVec.ofNat 64 raw.length) (eCap - raw.length) ∗
        block rawBuf eCap else emp) := by
  by_cases h0 : eCap = 0
  · subst h0
    have hr : raw = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hr
    simp only [↓reduceIte, ptsTo_nil, AtomSep.emp_sepConj]
  · simp only [h0, ↓reduceIte]

private structure P063Ctx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl) where
  codecs : ProtocolSessionRecordCodecs onExit pl ctx m
  hpl : ProtocolPlacementCore pl
  halloc : ctx ⊢ ProtocolAllocDropCtx pl
  hro169 : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom pl
  hrt : ctx ⊢ RuntimeLoadedCtx pl
  hm : ctx ⊢ m.Ctx
  allocaBase : AllocaId → BitVec 64
  post : List Val → SepProp
  tailPost : List Val → SepProp
  outPtr : BitVec 64
  hout344 : outPtr.toNat + 344 ≤ 2 ^ 64
  hab0 : (allocaBase 0).toNat + 688 ≤ 2 ^ 64
  h169_nz : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_169AtomId ≠ 0#64

private structure P063LoopCtx {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (c : P063Ctx (ctx := ctx) m) where
  rawBuf : BitVec 64
  dqSlice : Dfrac
  raw : List (BitVec 8)
  physOut : Nat
  slotsOut : Nat
  R : SepProp
  hraw_bd : rawBuf.toNat + raw.length ≤ 2 ^ 64
  hraw_cap : raw.length ≤ PROTO_LEN_CAP
  hret : ∀ (retV : BitVec 64) (pa sa : Nat), physOut ≤ pa → slotsOut ≤ sa →
    PrevIterNextOutOwn m.Block c.outPtr (some (decodeSessionStructureAt 100 raw)) ∗
      ptsTo rawBuf dqSlice raw ∗ m.Heap pa sa ∗ ptsToUninit (c.allocaBase 0) 688 ∗ R ⊢
      c.post [.i64 retV]

section P063Proofs
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
  (c : P063Ctx (ctx := ctx) m)

private abbrev P063Ctx.wp (blk : Nat) (args : List Val) : SepProp :=
  wpBlock onExit (p063Cfg m) protoRecPrevIterNextIR c.allocaBase c.post blk args c.tailPost

private abbrev P063Ctx.cur (rawBuf : BitVec 64) (raw cur : List (BitVec 8)) : SepProp :=
  ProstBufCursorOwn (c.allocaBase 0 + 680#64) (c.allocaBase 0 + 320#64)
    (rawBuf + BitVec.ofNat 64 (raw.length - cur.length)) cur

private abbrev P063Ctx.loopState (l : P063LoopCtx c) (sd : ProtoSessionData)
    (cur : List (BitVec 8)) (pa sa : Nat) : SepProp :=
  □ ctx ∗ (ptsToUninit c.outPtr 344 ∗ ptsToUninit (c.allocaBase 0) 320 ∗
    SessionStructureOwn m.Block (c.allocaBase 0 + 336#64) .full sd ∗
    c.cur l.rawBuf l.raw cur ∗ ptsTo l.rawBuf l.dqSlice l.raw ∗ m.Heap pa sa ∗ l.R)

private abbrev P063LoopInv (l : P063LoopCtx c) (fuel : Nat) (sd : ProtoSessionData)
    (cur : List (BitVec 8)) (pa sa : Nat) : Prop :=
  cur.length < fuel ∧ cur.length ≤ l.raw.length ∧ cur = l.raw.drop (l.raw.length - cur.length) ∧
  ssMaxVecLen sd + cur.length ≤ PROTO_LEN_CAP ∧
  submessageLoopPhys (mergeSessionStructureField 100) (ssMergeFieldPhys 100) 0 fuel sd cur ≤ pa ∧
  submessageLoopSlots (mergeSessionStructureField 100) (ssMergeFieldSlots 100) 0 fuel sd cur ≤ sa ∧
  l.physOut ≤ pa - submessageLoopPhys (mergeSessionStructureField 100) (ssMergeFieldPhys 100) 0 fuel sd cur ∧
  l.slotsOut ≤ sa - submessageLoopSlots (mergeSessionStructureField 100) (ssMergeFieldSlots 100) 0 fuel sd cur ∧
  (decodeSubmessageLoop (mergeSessionStructureField 100) 0 fuel sd cur).map Prod.fst =
    decodeSessionStructureAt 100 l.raw

private theorem p063_pack_cur {rawBuf : BitVec 64} {raw cur : List (BitVec 8)}
    (hcur_le : cur.length ≤ raw.length) (hraw_bd : rawBuf.toNat + raw.length ≤ 2 ^ 64) :
    (ptsTo (c.allocaBase 0 + 680#64) .full (leBytes64 (c.allocaBase 0 + 320#64)) ∗
     ptsTo (c.allocaBase 0 + 320#64) .full (leBytes64 (rawBuf + BitVec.ofNat 64 (raw.length - cur.length))) ∗
     ptsTo (c.allocaBase 0 + BitVec.ofNat 64 (320 + 8)) .full (leBytes64 (BitVec.ofNat 64 cur.length))) ⊢
    c.cur rawBuf raw cur := by
  dsimp only [P063Ctx.cur, ProstBufCursorOwn, ptsToU64]
  rw [show (c.allocaBase 0 + 320#64) + 8#64 = c.allocaBase 0 + BitVec.ofNat 64 (320 + 8) by bv_omega]
  iStart as [a [b d]]
  iSplit; · exact ⟨by have := c.hab0; bv_omega, by have := c.hab0; bv_omega, by bv_omega⟩
  iFrame

/-! ## 2. Error Cleanup (`B25..B27`, `B24`) & EOF Return (`B19..B20, B27`) -/

private theorem p063_err_drop_b25 (errPtr : BitVec 64) (sd : ProtoSessionData)
    (pa sa : Nat) (R : SepProp)
    (hret : ∀ retV,
      PrevIterNextOutOwn m.Block c.outPtr (some none) ∗ m.Heap pa sa ∗
        ptsToUninit (c.allocaBase 0) 688 ∗ R ⊢ c.post [.i64 retV]) :
    (□ ctx ∗ (ptsToUninit c.outPtr 344 ∗
      ptsToUninit (c.allocaBase 0) 320 ∗ ptsToUninit (c.allocaBase 0 + 320#64) 16 ∗
      SessionStructureOwn m.Block (c.allocaBase 0 + 336#64) .full sd ∗
      ptsToUninit (c.allocaBase 0 + 680#64) 8 ∗
      ProstDecodeErrLeOwn m.Block 3 errPtr ∗ m.Heap pa sa ∗ R)) ⊢
    c.wp 25 [.i64 errPtr, .i64 c.outPtr] := by
  dsimp only [P063Ctx.wp]
  have hbds := prevNextSubStack_bounds m
  iStart as [#hctx [hout [hab0 [hab320 [hsd [hab680 [herr [hheap hR]]]]]]]]
  wp_steps
  v2_call_c 4 g1 g0
    (dropGlueSessionStructureSpec m.Heap m.Block (c.allocaBase 0 + 336#64) sd pa sa m.freeStackNeed)
    (drop_glue_session_structure_atom_ok m (c.allocaBase 0 + 336#64) sd pa sa c.hpl c.halloc c.hrt c.hm)
    stack (dsimp only [dropGlueSessionStructureSpec]; exact hbds.2.2.2.1)
  dsimp only [dropGlueSessionStructureSpec]
  iSplitL [hsd hheap]
  · iSplit; · rfl
    iFrame
  iIntros [hab336 hheap]
  wp_steps; wp_jump; wp_steps
  iDestruct (prostDecodeErrLe_to_box4 m.Block 3 errPtr) with [herr] as herr4
  v2_call_c 3 g1 g0
    (dropGlueDecodeErrorBoxSpec m.Heap m.Block errPtr 4 pa sa m.freeStackNeed)
    (drop_glue_decode_error_box_atom_ok m errPtr 4 pa sa c.hpl c.halloc c.hrt c.hm)
    stack (dsimp only [dropGlueDecodeErrorBoxSpec]; exact hbds.2.2.2.2)
  dsimp only [dropGlueDecodeErrorBoxSpec]
  iSplitL [herr4 hheap]
  · iSplit; · rfl
    iFrame
  iIntros hheap
  wp_steps
  rw [show (p063Cfg m).symAddr 8 =
      pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_169AtomId from BitVec.add_zero _]
  wp_jump
  iDestruct (Entails.of_eq (by symm; close_uninit_split :
    ptsToUninit c.outPtr 344 = (ptsToUninit c.outPtr 16 ∗ ptsToUninit (c.outPtr + 16#64) 8 ∗
      ptsToUninit (c.outPtr + 24#64) 320))) with [hout] as [hout16 [hout16_8 hout24]]
  iDestruct (Entails.of_eq (p063_u336_eq (c.allocaBase 0))) with [hab336] as [hab336_320 hab656_24]
  iMaterialize hab336_320 as ⟨%tail320, %ht320, hsrc320⟩
  wp_steps
  p063_memcpy tail320 ht320 (c.outPtr + 24#64) (c.allocaBase 0 + 336#64)
    (have := c.hout344; bv_omega) (have := c.hab0; bv_omega) hout24 hsrc320 hout24
  iMod (forget_ptsTo ht320) with [hsrc320] as hab336_320
  iDestruct (c.hro169) with [#hctx] as #hro169
  iDestruct (lanon_169_extract pl) with [#hro169] as #hstr169
  iDestruct (lanon_169_bound pl) with [#hro169] as %h169_bnd
  wp_ret
  iApply (hret mcRet)
  iDestruct (Entails.of_eq (by close_uninit_split :
    (ptsToUninit (c.allocaBase 0) 320 ∗ ptsToUninit (c.allocaBase 0 + 320#64) 16 ∗
      ptsToUninit (c.allocaBase 0 + 336#64) 320 ∗ ptsToUninit (c.allocaBase 0 + 656#64) 24 ∗
      ptsToUninit (c.allocaBase 0 + 680#64) 8) = ptsToUninit (c.allocaBase 0) 688))
    with [hab0 hab320 hab336_320 hab656_24 hab680] as habAll
  dsimp only [PrevIterNextOutOwn, ptsToU64]
  iSplitR [habAll hheap hR]; swap; · iFrame
  iExists (pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_169AtomId),
    lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom.bytes, tail320
  iSplit; · exact ⟨c.h169_nz, by rw [lanon_169_len]; decide, by rw [lanon_169_len]; exact h169_bnd, ht320⟩
  rw [lanon_169_len]
  iFrame

private theorem p063_err_kind_b24 (w : BitVec 64) (tag : Nat) (sd : ProtoSessionData)
    (pa sa : Nat) (R : SepProp)
    (htag_lt : tag < 11) (hw : w = speTagBaseWord + BitVec.ofNat 64 tag)
    (hpa72 : mallocPhysCost 72 ≤ pa) (hsa72 : mallocSlotsCost 72 ≤ sa)
    (hret : ∀ retV,
      PrevIterNextOutOwn m.Block c.outPtr (some none) ∗
        m.Heap (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72) ∗
        ptsToUninit (c.allocaBase 0) 688 ∗ R ⊢ c.post [.i64 retV]) :
    (□ ctx ∗ (ptsToUninit c.outPtr 344 ∗
      ptsToUninit (c.allocaBase 0) 320 ∗ ptsToUninit (c.allocaBase 0 + 320#64) 16 ∗
      SessionStructureOwn m.Block (c.allocaBase 0 + 336#64) .full sd ∗
      ptsToUninit (c.allocaBase 0 + 680#64) 8 ∗ m.Heap pa sa ∗ R)) ⊢
    c.wp 24 [.i64 w, .i64 c.outPtr] := by
  dsimp only [P063Ctx.wp]
  have hbds := prevNextSubStack_bounds m
  iStart as [#hctx [hout [hab0 [hab320 [hsd [hab680 [hheap hR]]]]]]]
  iDestruct (Entails.of_eq (by close_uninit_split :
    (ptsToUninit (c.allocaBase 0) 8 ∗ ptsToUninit (c.allocaBase 0 + 8#64) 40 ∗
      ptsToUninit (c.allocaBase 0 + 48#64) 272) = ptsToUninit (c.allocaBase 0) 320).symm)
    with [hab0] as [hab0_8 [hab8_40 hab48_272]]
  iMaterialize hab8_40 as ⟨%ktail, %hktail, hktailMem⟩
  wp_steps
  iDestruct (Entails.of_eq (ptsTo_join_u64 (c.allocaBase 0) w ktail (by omega)))
    with [hab0_8 hktailMem] as hkind
  v2_call_c 1 g1 g1
    (prostDecodeErrorFromCallSpec m.Heap m.Block (c.allocaBase 0) .full (leBytes64 w ++ ktail)
      pa sa (32 + m.mallocStackNeed))
    (c.codecs.mergeExt.prost_err_from_ok (c.allocaBase 0) .full (leBytes64 w ++ ktail) pa sa)
    stack (dsimp only [prostDecodeErrorFromCallSpec]; exact hbds.2.2.1)
  dsimp only [prostDecodeErrorFromCallSpec]
  iSplitL [hkind hheap]
  · iSplit; · exact ⟨rfl, by have := c.hab0; omega, by simp [hktail], hpa72, hsa72⟩
    iFrame
  iIntros %boxPtr [hkind [hinner hheap]]
  iMod (forget_ptsTo (show (leBytes64 w ++ ktail).length = 48 by simp [hktail])) with [hkind] as hab0_48
  iDestruct (prostDecodeErrLe_of_inner0 m.Block 3 boxPtr (leBytes64 w ++ ktail)
      (prostKindNonOwning_of_word ktail hktail htag_lt hw)) with [hinner] as herr
  wp_steps; wp_jump
  iApply (p063_err_drop_b25 c boxPtr sd (pa - mallocPhysCost 72) (sa - mallocSlotsCost 72) R hret)
  rw [ptsToUninit_add (addr := c.allocaBase 0) (m := 48) (n := 272) (by decide)]
  iFrame

private theorem p063_eof_b19 (sd : ProtoSessionData) (R : SepProp)
    (hret : ∀ retV,
      PrevIterNextOutOwn m.Block c.outPtr (some (some sd)) ∗
        ptsToUninit (c.allocaBase 0) 688 ∗ R ⊢ c.post [.i64 retV]) :
    (□ ctx ∗ (ptsToUninit c.outPtr 344 ∗
      ptsToUninit (c.allocaBase 0) 320 ∗ ptsToUninit (c.allocaBase 0 + 320#64) 16 ∗
      SessionStructureOwn m.Block (c.allocaBase 0 + 336#64) .full sd ∗
      ptsToUninit (c.allocaBase 0 + 680#64) 8 ∗ R)) ⊢
    c.wp 19 [.i64 c.outPtr] := by
  dsimp only [P063Ctx.wp]
  iStart as [#hctx [hout [hab0 [hab320 [hsd [hab680 hR]]]]]]
  iDestruct (Entails.of_eq (sessionStructure_eq_head_tail320 m.Block (c.allocaBase 0 + 336#64) .full sd))
    with [hsd] as [%_hsd [hli htail]]
  iDestruct (unpack_vec_u8 m.Block (c.allocaBase 0 + 336#64) sd.localIdentityPublic)
    with [hli] as ⟨%liCap, %liBuf, %hliPure, hliCap, hliBuf, hliLen, hliRest⟩
  obtain ⟨_, hliLe, hli63, hliNe, hliBnd⟩ := hliPure
  rw [show (c.allocaBase 0 + 336#64) + 16#64 = c.allocaBase 0 + 352#64 by bv_omega,
      show (c.allocaBase 0 + 336#64) + 0x18#64 = c.allocaBase 0 + 360#64 by bv_omega]
  iDestruct (reloc_sessionTail320 m.Block .full sd (c.allocaBase 0 + 360#64) (c.allocaBase 0)
      (by have := c.hab0; omega))
    with [htail] as ⟨%raw1, %hraw1, hraw1Src, hraw1Back⟩
  wp_steps
  rw [show c.allocaBase 0 + BitVec.ofNat 64 (336 + 8) = (c.allocaBase 0 + 336#64) + 8#64 by bv_omega]
  wp_steps
  p063_memcpy raw1 hraw1 (c.allocaBase 0) (c.allocaBase 0 + 360#64)
    (have := c.hab0; bv_omega) (have := c.hab0; bv_omega) hab0 hraw1Src hab0Mem
  wp_steps
  wp_branch hcmn
  · exfalso; rw [AtomSep.conditionHolds_EQ_addPState, ofNat64_add_one_ne_zero hli63] at hcmn; cases hcmn
  iApplyWand hraw1Back hab0Mem as htail0
  rw [show c.allocaBase 0 + BitVec.ofNat 64 (336 + 8) = (c.allocaBase 0 + 336#64) + 8#64 by bv_omega,
      show c.allocaBase 0 + 352#64 = (c.allocaBase 0 + 336#64) + 16#64 by bv_omega]
  iMod (forget_vec_hdr (c.allocaBase 0 + 336#64) _ _ _) with [hliCap hliBuf hliLen] as hu336
  iMod (forget_ptsTo hraw1) with [hraw1Src] as hu360
  iDestruct (Entails.of_eq ((by close_uninit_split :
    (ptsToUninit (c.allocaBase 0 + 336#64) 24 ∗ ptsToUninit (c.allocaBase 0 + 360#64) 320) =
      ptsToUninit (c.allocaBase 0 + 336#64) 344).trans (p063_u336_eq (c.allocaBase 0))))
    with [hu336 hu360] as [hab336_320 hab656_24]
  wp_steps
  p063_reloc_tail (c.allocaBase 0) (c.allocaBase 0 + 336#64)
    (have := c.hab0; bv_omega) (have := c.hab0; bv_omega) htail0 hab336_320 htail336 hab0
  wp_steps; wp_jump
  iDestruct (Entails.of_eq (by symm; close_uninit_split :
    ptsToUninit c.outPtr 344 = (ptsToUninit c.outPtr 16 ∗ ptsToUninit (c.outPtr + 16#64) 8 ∗
      ptsToUninit (c.outPtr + 24#64) 320))) with [hout] as [hout16 [hout16_8 hout24]]
  wp_steps
  p063_reloc_tail (c.allocaBase 0 + 336#64) (c.outPtr + 24#64)
    (have := c.hout344; bv_omega) (have := c.hab0; bv_omega) htail336 hout24 htailOut hab336_320
  wp_ret
  iApply (hret mcRet)
  iDestruct (Entails.of_eq (by close_uninit_split :
    (ptsToUninit (c.allocaBase 0) 320 ∗ ptsToUninit (c.allocaBase 0 + 320#64) 16 ∗
      ptsToUninit (c.allocaBase 0 + 336#64) 320 ∗ ptsToUninit (c.allocaBase 0 + 656#64) 24 ∗
      ptsToUninit (c.allocaBase 0 + 680#64) 8) = ptsToUninit (c.allocaBase 0) 688))
    with [hab0 hab320 hab336_320 hab656_24 hab680] as habAll
  iSplitR [habAll hR]; swap; · iFrame
  dsimp only [PrevIterNextOutOwn]
  rw [sessionStructure_eq_head_tail320]
  iSplit; · exact c.hout344
  iSplitR [htailOut]; swap; · iExact htailOut
  dsimp only [RustVecU8Own, ptsToU64]; simp only [↓reduceIte]
  iExists liCap, liBuf
  iSplit; · exact ⟨by have := c.hout344; omega, hliLe, hli63, hliNe, hliBnd⟩
  iFrame

/-! ## 3. Key Validation (`B11..B14`) & Decode Loop (`B2..B10, B15..B17, B28`) -/

private theorem p063_key_b11 (l : P063LoopCtx c)
    (fuel : Nat) (sd : ProtoSessionData) (b0 : BitVec 8) (tail : List (BitVec 8))
    (paCur saCur : Nat) (key : BitVec 64) (bs1 : List (BitVec 8))
    (hinv : P063LoopInv c l (fuel + 1) sd (b0 :: tail) paCur saCur)
    (hbs1_le : bs1.length ≤ l.raw.length) (hbs1_drop : bs1 = l.raw.drop (l.raw.length - bs1.length))
    (hdv : decodeVarint (b0 :: tail) = some (key, bs1))
    (ih : ∀ sd' cur' pa' sa', P063LoopInv c l fuel sd' cur' pa' sa' →
      c.loopState l sd' cur' pa' sa' ⊢ c.wp 2 [.i64 c.outPtr]) :
    c.loopState l sd bs1 paCur saCur ⊢ c.wp 11 [.i64 key, .i64 c.outPtr] := by
  obtain ⟨hlt, _, _, hmax_sd, hpa_in, hsa_in, hpa_out, hsa_out, hres_eq⟩ := hinv
  dsimp only [P063Ctx.wp, P063Ctx.loopState]
  have hnle : ¬ (b0 :: tail).length ≤ 0 := by simp
  have hdrop_len := decodeVarint_len_drop hdv
  have hbs1_lt_cur : bs1.length < (b0 :: tail).length := by omega
  iStart as [#hctx [hout [hab0 [hsd [hcur [hraw [hheap hR]]]]]]]
  have hsp320 : ptsToUninit (c.allocaBase 0) 320 =
      (ptsToUninit (c.allocaBase 0) 8 ∗ ptsToUninit (c.allocaBase 0 + 8#64) 8 ∗
        ptsToUninit (c.allocaBase 0 + 16#64) 304) := by symm; close_uninit_split
  wp_steps
  wp_branch hhi32
  · have hdk_n := decodeKey_none_of_hi32 hdv hhi32
    p063_key_err 4 ((0x4#64 &&& 0xffffffffffff#64) ||| 0x8000000000000000#64)
      (iDestruct (Entails.of_eq hsp320) with [hab0] as [hab0_8 [hab8_8 hab16_304]]; wp_steps; wp_jump)
      (iMod (forget_u64 _ key) with [hab8_8] as hab8_8)
    rw [hsp320]; iFrame
  wp_steps
  wp_branch hge6
  · have hge6' : 6#64 ≤ key &&& 0x7#64 := by simpa [AtomSep.conditionHolds_CS_subPState] using hge6
    have hdk_n := decodeKey_none_of_wt_ge6 hdv hhi32 hge6'
    p063_key_err 3 (9223372036854775811#64 : BitVec 64)
      (iDestruct (Entails.of_eq hsp320) with [hab0] as [hab0_8 [hab8_8 hab16_304]]; wp_steps; wp_jump)
      (iMod (forget_u64 _ (key &&& 0x7#64)) with [hab8_8] as hab8_8)
    rw [hsp320]; iFrame
  have hlt6 : key &&& 0x7#64 < 6#64 := by simpa [AtomSep.conditionHolds_CS_subPState] using hge6
  wp_steps
  wp_branch htag0
  · have hdk_n := decodeKey_none_of_tag0 hdv hhi32 hlt6 htag0
    p063_key_err 5 (((0x4#64 &&& 0xffffffffffff#64) ||| 0x8000000000000000#64) ||| 1#64)
      (wp_steps; wp_jump) skip
    iFrame
  obtain ⟨wt, hwt_eq, htag_eq, htag1, htag29, hdk_s⟩ := decodeKey_some_of_valid hdv hhi32 hlt6 htag0
  simp only [decodeSubmessageLoop, submessageLoopPhys, submessageLoopSlots, hnle, ↓reduceIte,
    hdk_s] at hpa_in hsa_in hpa_out hsa_out hres_eq
  have hsplit := ptsTo_split_at_drop (dq := l.dqSlice) l.hraw_bd hbs1_le hbs1_drop
  iDestruct (Entails.of_eq hsplit) with [hraw] as [hrawPre hrawSuf]
  have hpa_mf : ssMergeFieldPhys 100 sd (key.toNat / 8) wt bs1 ≤ paCur := by
    cases hmf0 : mergeSessionStructureField 100 sd (key.toNat / 8) wt bs1 <;> simp only [hmf0] at hpa_in <;> omega
  have hsa_mf : ssMergeFieldSlots 100 sd (key.toNat / 8) wt bs1 ≤ saCur := by
    cases hmf0 : mergeSessionStructureField 100 sd (key.toNat / 8) wt bs1 <;> simp only [hmf0] at hsa_in <;> omega
  wp_steps
  v2_call_c 5 g5 g1
    (sessionStructureMergeFieldSpec m 100 (key.toNat / 8) wt (c.allocaBase 0 + 336#64)
      (c.allocaBase 0 + 680#64) (c.allocaBase 0 + 320#64)
      (l.rawBuf + BitVec.ofNat 64 (l.raw.length - bs1.length)) l.dqSlice sd bs1 paCur saCur)
    (c.codecs.merge_field_ok 100 (key.toNat / 8) wt (c.allocaBase 0 + 336#64)
      (c.allocaBase 0 + 680#64) (c.allocaBase 0 + 320#64)
      (l.rawBuf + BitVec.ofNat 64 (l.raw.length - bs1.length)) l.dqSlice sd bs1 paCur saCur)
    stack (dsimp only [sessionStructureMergeFieldSpec]; exact Nat.le_refl _)
  dsimp only [sessionStructureMergeFieldSpec]
  iSplitL [hsd hcur hrawSuf hheap]
  · iSplit
    · exact ⟨rfl, by rw [← htag_eq]; apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate, BitVec.zeroExtend]; omega,
        by rw [hwt_eq]; simp, rfl, rfl,
        htag1, htag29, by omega, by omega, by omega, by omega, hpa_mf, hsa_mf⟩
    iFrame
  iIntros %mfRet hmfPost
  cases hmf : mergeSessionStructureField 100 sd (key.toNat / 8) wt bs1 with
  | some p =>
    rcases p with ⟨sd', bs2⟩; dsimp only
    iDestruct hmfPost as ⟨%paNext, %saNext, %hmfPure, hsd', hcur', hrawSuf', hheap'⟩
    obtain ⟨hmf_ret, hpaN, hsaN⟩ := hmfPure; subst hmf_ret
    wp_steps
    wp_branch hz0; swap; · exfalso; revert hz0; decide
    obtain ⟨⟨kDrop, hkDrop_le, hbs2_drop1⟩, hmax_sd'⟩ := mergeSessionStructureField_some_drop hmf
    have hbs2_le1 : bs2.length ≤ bs1.length := by rw [hbs2_drop1]; simp
    have hbs2_drop1' : bs2 = bs1.drop (bs1.length - bs2.length) := by
      rw [hbs2_drop1]; simp [Nat.sub_sub_self hkDrop_le]
    obtain ⟨hbs2_le, hbs2_drop⟩ := drop_chain hbs1_le hbs1_drop hbs2_le1 hbs2_drop1'
    simp only [hmf] at hpa_in hsa_in hpa_out hsa_out hres_eq
    rw [show l.raw.length - bs1.length + (bs1.length - bs2.length) = l.raw.length - bs2.length by omega]
    iDestruct (Entails.of_eq hsplit.symm) with [hrawPre hrawSuf'] as hraw
    iApply (ih sd' bs2 paNext saNext
      ⟨by omega, hbs2_le, hbs2_drop, by omega, by omega, by omega, by omega, by omega, hres_eq⟩)
    dsimp only [P063Ctx.loopState]; iFrame
  | none =>
    dsimp only; simp only [hmf, Option.map_none] at hres_eq hpa_out hsa_out
    iDestruct hmfPost as ⟨%sdErr, %paErr, %saErr, %hmfPure, hsdErr, hbp, hab320, hrawSuf', herr, hheap'⟩
    obtain ⟨hpaE, hsaE⟩ := hmfPure
    wp_steps
    wp_branch hz0
    · iDestruct (prostDecodeErrLe_peek_nz m.Block 3 mfRet) with [herr] as [%herr_nz herr]
      exfalso; exact herr_nz (beq_iff_eq.mp hz0)
    wp_steps; wp_jump
    iMod (forget_u64 _ _) with [hbp] as hab680
    iDestruct (Entails.of_eq hsplit.symm) with [hrawPre hrawSuf'] as hraw
    iApply (p063_err_drop_b25 c mfRet sdErr paErr saErr (ptsTo l.rawBuf l.dqSlice l.raw ∗ l.R) fun rv => by
      rw [hres_eq]; iStart as [ho [hh [ha [hr hR]]]]
      iApply (l.hret rv paErr saErr (by omega) (by omega)); iFrame)
    iFrame

private theorem p063_loop_b2 (l : P063LoopCtx c) :
    ∀ fuel sd cur paCur saCur, P063LoopInv c l fuel sd cur paCur saCur →
      c.loopState l sd cur paCur saCur ⊢ c.wp 2 [.i64 c.outPtr] := by
  dsimp only [P063Ctx.wp]
  have hbds := prevNextSubStack_bounds m
  have hbp8 : (c.allocaBase 0 + 680#64).toNat + 8 ≤ 2 ^ 64 := by have := c.hab0; bv_omega
  have hsl16 : (c.allocaBase 0 + 320#64).toNat + 16 ≤ 2 ^ 64 := by have := c.hab0; bv_omega
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ hinv; exact absurd hinv.1 (Nat.not_lt_zero _)
  | succ fuel ih =>
    intro sd cur paCur saCur hinv
    have ⟨hlt, hcur_le, hdrop, hmax_sd, hpa_in, hsa_in, hpa_out, hsa_out, hres_eq⟩ := hinv
    have hcur_lt64 : cur.length < 2 ^ 64 := by have := proto_cap_lt64 l.hraw_cap; omega
    dsimp only [P063Ctx.loopState]
    cases cur with
    | nil =>
      simp only [List.length_nil, decodeSubmessageLoop, Nat.le_refl, ↓reduceIte, Option.map_some,
        submessageLoopPhys, submessageLoopSlots, Nat.sub_zero] at hres_eq hpa_out hsa_out ⊢
      iStart as [#hctx [hout [hab0 [hsd [hcur [hraw [hheap hR]]]]]]]
      dsimp only [P063Ctx.cur, ProstBufCursorOwn, ptsToU64]
      iDestruct hcur as [%_hc [hbp [hs0 hs1]]]
      wp_steps
      rw [show BitVec.ofNat 64 (688 + 18446744073709551608) = 680#64 from rfl]
      wp_steps
      wp_branch hze; swap; · exfalso; revert hze; decide
      iMod (forget_u64 _ _) with [hbp] as hab680
      rw [show c.allocaBase 0 + BitVec.ofNat 64 (320 + 8) = (c.allocaBase 0 + 320#64) + 8#64 by bv_omega]
      iMod (forget_u64_pair (c.allocaBase 0 + 320#64) _ _) with [hs0 hs1] as hab320
      iApply (p063_eof_b19 c sd (ptsTo l.rawBuf l.dqSlice l.raw ∗ m.Heap paCur saCur ∗ l.R) fun rv => by
        rw [hres_eq]; iStart as [ho [ha [hr [hh hR]]]]
        iApply (l.hret rv paCur saCur hpa_out hsa_out); iFrame)
      iFrame
    | cons b0 tail =>
      have hnle : ¬ (b0 :: tail).length ≤ 0 := by simp
      have hpa_ve : varintErrPhys ≤ paCur := by
        simp only [submessageLoopPhys, hnle, ↓reduceIte] at hpa_in
        cases hd : decodeKey (b0 :: tail) <;> simp only [hd] at hpa_in <;> omega
      have hsa_ve : varintErrSlots ≤ saCur := by
        simp only [submessageLoopSlots, hnle, ↓reduceIte] at hsa_in
        cases hd : decodeKey (b0 :: tail) <;> simp only [hd] at hsa_in <;> omega
      have hkey_b11 := fun key bs1 hbs1_le hbs1_drop hdv =>
        p063_key_b11 c l fuel sd b0 tail paCur saCur key bs1 hinv hbs1_le hbs1_drop hdv ih
      have herr_b25 : ∀ (errPtr : BitVec 64), decodeVarint (b0 :: tail) = none →
          (□ ctx ∗ (ptsToUninit c.outPtr 344 ∗ ptsToUninit (c.allocaBase 0) 320 ∗
            ptsToUninit (c.allocaBase 0 + 320#64) 16 ∗
            SessionStructureOwn m.Block (c.allocaBase 0 + 336#64) .full sd ∗
            ptsToUninit (c.allocaBase 0 + 680#64) 8 ∗
            ProstDecodeErr0Own m.Block errPtr ∗ ptsTo l.rawBuf l.dqSlice l.raw ∗
            m.Heap (paCur - mallocPhysCost 72) (saCur - mallocSlotsCost 72) ∗ l.R)) ⊢
          c.wp 25 [.i64 errPtr, .i64 c.outPtr] := fun errPtr hdv => by
        have hdk_n := decodeKey_none_of_varint_none hdv
        simp only [decodeSubmessageLoop, submessageLoopPhys, submessageLoopSlots, hnle, ↓reduceIte,
          hdk_n, Option.map_none] at hpa_in hsa_in hpa_out hsa_out hres_eq
        unfold varintErrPhys at hpa_in hpa_out; unfold varintErrSlots at hsa_in hsa_out
        iStart as [#hctx [hout [hab0 [hab320 [hsd [hab680 [herr [hraw [hheap hR]]]]]]]]]
        iDestruct (prostDecodeErrLe_of_err0 m.Block 3 errPtr) with [herr] as herr3
        iApply (p063_err_drop_b25 c errPtr sd (paCur - mallocPhysCost 72) (saCur - mallocSlotsCost 72)
          (ptsTo l.rawBuf l.dqSlice l.raw ∗ l.R) fun rv => by
            rw [hres_eq]; iStart as [ho [hh [ha [hr hR]]]]
            iApply (l.hret rv (paCur - mallocPhysCost 72) (saCur - mallocSlotsCost 72) (by omega) (by omega))
            iFrame)
        iFrame
      iStart as [#hctx [hout [hab0 [hsd [hcur [hraw [hheap hR]]]]]]]
      dsimp only [P063Ctx.cur, ProstBufCursorOwn, ptsToU64]
      iDestruct hcur as [%_hc [hbp [hs0 hs1]]]
      have hcons_bs := ptsTo_sub_cons_u8 (dq := l.dqSlice) l.hraw_cap l.hraw_bd hcur_le hdrop
      dsimp only [AtomSep.ptsToU8] at hcons_bs
      rw [show l.rawBuf + BitVec.ofNat 64 (l.raw.length - (b0 :: tail).length) + 1#64 =
          l.rawBuf + BitVec.ofNat 64 (l.raw.length - (b0 :: tail).length + 1) by bv_omega] at hcons_bs
      iDestruct (Entails.of_eq hcons_bs) with [hraw] as [hpre [hb0 hsuf]]
      wp_steps
      rw [show BitVec.ofNat 64 (688 + 18446744073709551608) = 680#64 from rfl]
      wp_steps
      wp_branch hze; · exfalso; exact absurd ((ofNat64_eq_zero_iff hcur_lt64).mp hze) (by simp)
      wp_steps
      wp_branch hmsb
      · iDestruct (Entails.of_eq hcons_bs.symm) with [hpre hb0 hsuf] as hraw
        have hne_cur : b0 :: tail ≠ [] := List.cons_ne_nil _ _
        have hslice_b7 : (11 ≤ (b0 :: tail).length ∨ ((b0 :: tail).getLast hne_cur).getLsbD 7 = false) →
            (□ ctx ∗ (ptsToUninit c.outPtr 344 ∗ ptsToUninit (c.allocaBase 0) 320 ∗
              SessionStructureOwn m.Block (c.allocaBase 0 + 336#64) .full sd ∗
              ptsTo (c.allocaBase 0 + 680#64) .full (leBytes64 (c.allocaBase 0 + 320#64)) ∗
              ptsTo (c.allocaBase 0 + 320#64) .full (leBytes64 (l.rawBuf + BitVec.ofNat 64 (l.raw.length - (b0 :: tail).length))) ∗
              ptsTo (c.allocaBase 0 + BitVec.ofNat 64 (320 + 8)) .full (leBytes64 (BitVec.ofNat 64 (b0 :: tail).length)) ∗
              ptsTo l.rawBuf l.dqSlice l.raw ∗ m.Heap paCur saCur ∗ l.R)) ⊢
            c.wp 7 [.i64 (l.rawBuf + BitVec.ofNat 64 (l.raw.length - (b0 :: tail).length)),
                 .i64 (BitVec.ofNat 64 (b0 :: tail).length), .i64 (c.allocaBase 0 + 320#64), .i64 c.outPtr] := by
          dsimp only [P063Ctx.wp]; intro hcond
          iStart as [#hctx [hout [hab0 [hsd [hbp [hs0 [hs1 [hraw [hheap hR]]]]]]]]]
          iDestruct (u_split (c.allocaBase 0) 24 296) with [hab0] as [hab24 hab296]
          wp_steps
          v2_call_c 6 g3 g0
            (subDecodeVarintSliceSpec m (c.allocaBase 0) l.rawBuf l.dqSlice l.raw (b0 :: tail) paCur saCur)
            (sub_decode_varint_slice_ok c.codecs.mergeExt.prost (c.allocaBase 0) l.rawBuf l.dqSlice l.raw (b0 :: tail) paCur saCur)
            stack (dsimp only [subDecodeVarintSliceSpec, decodeVarintSliceSpec]; exact hbds.1)
          dsimp only [subDecodeVarintSliceSpec]
          iSplitL [hab24 hraw hheap]
          · iSplit; · exact ⟨rfl, rfl, rfl, ⟨hne_cur, hcond⟩, hcur_le, hdrop, l.hraw_cap, by have := c.hab0; omega, l.hraw_bd, hpa_ve, hsa_ve⟩
            iFrame
          iIntros hdvPost
          cases hdv : decodeVarint (b0 :: tail) with
          | some p =>
            rcases p with ⟨key, bs1⟩; dsimp only
            iDestruct hdvPost as [htag [hkey [hadv [hraw hheap]]]]
            iDestruct (Entails.of_eq (ptsToU64_zero_split (c.allocaBase 0))) with [htag] as [htag0 htag4]
            dsimp only [ptsToU32, ptsToU64]
            wp_steps; wp_branch hbit; · exfalso; revert hbit; decide
            obtain ⟨hnlt, hbs1_le, hbs1_drop, hcur_adv⟩ :=
              slice_varint_cursor_advance_u64 l.hraw_cap hbp8 hsl16 l.hraw_bd hcur_le hdrop hdv
            wp_steps; wp_branch hcc; · exfalso; exact absurd (by simpa using hcc) hnlt
            wp_steps; wp_jump
            rw [show c.allocaBase 0 + BitVec.ofNat 64 (320 + 8) = (c.allocaBase 0 + 320#64) + 8#64 by bv_omega]
            generalize h320Eq : c.allocaBase 0 + 320#64 = s320
            wp_steps; wp_jump; subst h320Eq
            iMod (forget_res24 (c.allocaBase 0) 0#32 key _ 296 (AtomSep.Pure.leBytes64_length _) (by decide))
              with [htag0 htag4 hkey hadv hab296] as hab0
            simp only [List.length_cons, ptsToU64] at hcur_adv ⊢
            iDestruct (hcur_adv) with [hbp hs0 hs1] as hcur
            iApply (hkey_b11 key bs1 hbs1_le hbs1_drop hdv); dsimp only [P063Ctx.loopState]; iFrame
          | none =>
            dsimp only
            iDestruct hdvPost as ⟨%boxPtr, %pad8, %hp, htag, hbox, hpad, herr, hraw, hheap⟩
            iDestruct (Entails.of_eq (ptsToU64_one_split (c.allocaBase 0))) with [htag] as [htag0 htag4]
            dsimp only [ptsToU32, ptsToU64]
            wp_steps; wp_branch hbit; swap; · exfalso; revert hbit; decide
            wp_steps; wp_jump
            iMod (forget_res24 (c.allocaBase 0) 1#32 boxPtr pad8 296 hp.1 (by decide))
              with [htag0 htag4 hbox hpad hab296] as hab0
            iMod (forget_u64 _ _) with [hbp] as hab680
            rw [show c.allocaBase 0 + BitVec.ofNat 64 (320 + 8) = (c.allocaBase 0 + 320#64) + 8#64 by bv_omega]
            iMod (forget_u64_pair (c.allocaBase 0 + 320#64) _ _) with [hs0 hs1] as hab320
            iApply (herr_b25 boxPtr hdv); iFrame
        wp_steps
        wp_branch hhi10
        · have h11 : 11 ≤ (b0 :: tail).length := by
            have := BitVec.lt_def.mp (show 10#64 < BitVec.ofNat 64 (b0 :: tail).length by simpa using hhi10)
            bv_omega
          iApply (hslice_b7 (Or.inl h11)); iFrame
        · have hlast := ptsTo_sub_last_u8 (dq := l.dqSlice) hne_cur l.hraw_cap l.hraw_bd hcur_le hdrop
          dsimp only [AtomSep.ptsToU8] at hlast
          iDestruct (Entails.of_eq hlast) with [hraw] as [hpreL hmidL hlastB]
          wp_steps
          wp_branch hlast_msb
          · iDestruct (Entails.of_eq hlast.symm) with [hpreL hmidL hlastB] as hraw
            iDestruct (p063_pack_cur c hcur_le l.hraw_bd) with [hbp hs0 hs1] as hcur
            wp_steps
            v2_call_c 0 g1 g2
              (subDecodeVarintSlowSpec m (c.allocaBase 0 + 680#64) (c.allocaBase 0 + 320#64)
                l.rawBuf l.dqSlice l.raw (b0 :: tail) paCur saCur)
              (sub_decode_varint_slow_ok c.codecs.mergeExt (c.allocaBase 0 + 680#64) (c.allocaBase 0 + 320#64)
                l.rawBuf l.dqSlice l.raw (b0 :: tail) paCur saCur)
              stack (dsimp only [subDecodeVarintSlowSpec, decodeVarintSlowCallSpec]; exact hbds.2.1)
            dsimp only [subDecodeVarintSlowSpec]
            iSplitL [hcur hraw hheap]
            · iSplit; · exact ⟨rfl, hcur_le, hdrop, l.hraw_cap, l.hraw_bd, hpa_ve, hsa_ve⟩
              iFrame
            iIntros %r0 %r1 hdvPost
            cases hdv : decodeVarint (b0 :: tail) with
            | some p =>
              rcases p with ⟨key, bs1⟩; dsimp only
              iDestruct hdvPost as [%hp [hcur [hraw hheap]]]
              obtain ⟨hr0, hr1, hbs1_le, hbs1_drop⟩ := hp; subst r0 r1
              wp_steps; wp_branch hb0; swap; · exfalso; revert hb0; decide
              iApply (hkey_b11 key bs1 hbs1_le hbs1_drop hdv); dsimp only [P063Ctx.loopState]; iFrame
            | none =>
              dsimp only
              iDestruct hdvPost as [%hp [hbp [hsl [hraw [herr hheap]]]]]
              obtain ⟨hr0, _⟩ := hp; subst r0
              wp_steps; wp_branch hb0; · exfalso; revert hb0; decide
              wp_steps; wp_jump; dsimp only [ptsToU64]
              iMod (forget_u64 _ _) with [hbp] as hab680
              iMod (forget_sliceRef (c.allocaBase 0 + 320#64)
                (l.rawBuf + BitVec.ofNat 64 (l.raw.length - (b0 :: tail).length + min 10 (b0 :: tail).length))
                ((b0 :: tail).length - min 10 (b0 :: tail).length)) with [hsl] as hab320
              iApply (herr_b25 r1 hdv); iFrame
          · iDestruct (Entails.of_eq hlast.symm) with [hpreL hmidL hlastB] as hraw
            iApply (hslice_b7 (Or.inr (lsb7_false_of_sext32_zext64_lsb31_false _ hlast_msb))); iFrame
      · have hdv := decodeVarint_fast1 (rest := tail) hmsb
        iDestruct (Entails.of_eq hcons_bs.symm) with [hpre hb0 hsuf] as hraw
        wp_steps; wp_jump
        rw [show c.allocaBase 0 + BitVec.ofNat 64 (320 + 8) = (c.allocaBase 0 + 320#64) + 8#64 by bv_omega]
        generalize h320Eq : c.allocaBase 0 + 320#64 = s320
        wp_steps; wp_jump; subst h320Eq
        obtain ⟨htail_le, htail_drop, hcur_adv⟩ := fast1_cursor_advance_u64 l.hraw_cap hbp8 hsl16 l.hraw_bd hcur_le hdrop
        simp only [List.length_cons, ptsToU64] at hcur_adv ⊢
        iDestruct (hcur_adv) with [hbp hs0 hs1] as hcur
        iApply (hkey_b11 (b0.signExtend 64) tail htail_le htail_drop hdv)
        dsimp only [P063Ctx.loopState]; iFrame

/-! ## 4. Entry Init (`B1`) & Top-Level `AbiCallOk` Contract (`P063`) -/

end P063Proofs

private theorem p063_noGot : protoRecPrevIterNextMachCFG.gotTargets = [] := by decide +kernel
private theorem p063_entry0 : protoRecPrevIterNextMachCFG.entryOff = 0 := by decide +kernel
private theorem p063_chkShape :
    VDec.V2.checkFnCallSpecShape protoRecPrevIterNextMachCFG protoRecPrevIterNextHints protoRecPrevIterNextIR
      g2 g1 = true := by decide +kernel

private theorem p063_split688 (a : BitVec 64) :
    ptsToUninit a 688 ⊢
      (ptsToUninit a 320 ∗ ptsToUninit (a + 320#64) 16 ∗
        ptsToUninit (a + 336#64) 16 ∗ ptsToUninit (a + 352#64) 16 ∗
        ptsToUninit (a + 368#64) 8 ∗ ptsToUninit (a + 376#64) 16 ∗
        ptsToUninit (a + 392#64) 8 ∗ ptsToUninit (a + 400#64) 16 ∗
        ptsToUninit (a + 416#64) 8 ∗ ptsToUninit (a + 424#64) 16 ∗
        ptsToUninit (a + 440#64) 8 ∗ ptsToUninit (a + 448#64) 16 ∗
        ptsToUninit (a + 464#64) 8 ∗ ptsToUninit (a + 472#64) 16 ∗
        ptsToUninit (a + 488#64) 96 ∗ ptsToUninit (a + 584#64) 8 ∗
        ptsToUninit (a + 592#64) 40 ∗ ptsToUninit (a + 632#64) 8 ∗
        ptsToUninit (a + 640#64) 24 ∗ ptsToUninit (a + 664#64) 8 ∗
        ptsToUninit (a + 672#64) 8 ∗ ptsToUninit (a + 680#64) 8) := by
  apply Entails.of_eq; symm; close_uninit_split

private theorem p063_b1_tail {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (c : P063Ctx (ctx := ctx) m) (w4e0 : BitVec 128)
    (e01 e02 e03 e04 e05 e06 e07 e08 e09 e10 e11 e12 e13 e14 e15 e16
     f01 f02 f03 f04 f05 f06 f07 f08 f09 f10 f11 f12 f13 f14 f15 f16 f17 f18 f19
     g01 g02 : Val) (Frame : SepProp)
    (hk : (□ ctx ∗ (ptsTo (c.allocaBase 0 + 336#64) .full (leBytes64 0#64) ∗
        ptsTo (c.allocaBase 0 + 344#64) .full (leBytes64 (BitVec.zeroExtend 64 (1#32 : BitVec 32))) ∗
        ptsTo (c.allocaBase 0 + 368#64) .full (leBytes64 (BitVec.zeroExtend 64 (1#32 : BitVec 32))) ∗
        ptsTo (c.allocaBase 0 + 392#64) .full (leBytes64 (BitVec.zeroExtend 64 (1#32 : BitVec 32))) ∗
        ptsTo (c.allocaBase 0 + 440#64) .full (leBytes64 (BitVec.zeroExtend 64 (1#32 : BitVec 32))) ∗
        ptsTo (c.allocaBase 0 + 464#64) .full (leBytes64 (BitVec.zeroExtend 64 (1#32 : BitVec 32))) ∗
        ptsTo (c.allocaBase 0 + 472#64) .full (leBytes128 w4e0) ∗
        ptsTo (c.allocaBase 0 + 584#64) .full (leBytes64 0xffffffffffffffff#64) ∗
        ptsTo (c.allocaBase 0 + 632#64) .full (leBytes64 0xffffffffffffffff#64) ∗
        ptsTo (c.allocaBase 0 + 664#64) .full (leBytes64 0#64) ∗
        ptsTo (c.allocaBase 0 + 680#64) .full (leBytes64 (c.allocaBase 0 + 320#64)) ∗ Frame)) ⊢
      c.wp 2 [.i64 c.outPtr]) :
    (□ ctx ∗ (ptsToUninit (c.allocaBase 0 + 336#64) 16 ∗ ptsToUninit (c.allocaBase 0 + 368#64) 8 ∗
      ptsToUninit (c.allocaBase 0 + 392#64) 8 ∗ ptsToUninit (c.allocaBase 0 + 440#64) 8 ∗
      ptsToUninit (c.allocaBase 0 + 464#64) 8 ∗ ptsToUninit (c.allocaBase 0 + 472#64) 16 ∗
      ptsToUninit (c.allocaBase 0 + 584#64) 8 ∗ ptsToUninit (c.allocaBase 0 + 632#64) 8 ∗
      ptsToUninit (c.allocaBase 0 + 664#64) 8 ∗ ptsToUninit (c.allocaBase 0 + 680#64) 8 ∗ Frame)) ⊢
    VDec.V2.wpOpsG VDec.V2.arm64V2Arch onExit (p063Cfg m) c.allocaBase
      (GeneratedLean.VDec.ProtoRecPrevIterNextDecomp.protoRecPrevIterNext_ir_1.ops.drop 46)
      [.v128 w4e0, e01, e02, e03, e04, e05, e06, e07, e08, e09, e10, e11, e12, e13, e14, e15, e16,
       .i64 18446744073709551615#64, .i32 1#32,
       f01, f02, f03, f04, f05, f06, f07, f08, f09, f10, f11, f12, f13, f14, f15, f16, f17, f18, f19,
       .i64 c.outPtr, g01, g02]
      (fun env' => VDec.V2.wpTermG VDec.V2.arm64V2Arch onExit (p063Cfg m)
        (fun nextBid nextArgs => wpBlock onExit (p063Cfg m) protoRecPrevIterNextIR c.allocaBase c.post nextBid nextArgs c.tailPost)
        c.post GeneratedLean.VDec.ProtoRecPrevIterNextDecomp.protoRecPrevIterNext_ir_1.term env'
        protoRecPrevIterNextIR.allocas c.allocaBase c.tailPost) := by
  dsimp only [GeneratedLean.VDec.ProtoRecPrevIterNextDecomp.protoRecPrevIterNext_ir_1, List.drop]
  iStart as [#hctx [hab336 [hab368 [hab392 [hab440 [hab464 [hab472 [hab584 [hab632 [hab664 [hab680 hfr]]]]]]]]]]]
  rw [show (472#64 : BitVec 64) = BitVec.ofNat 64 (336 + 136) from rfl,
      show (680#64 : BitVec 64) = BitVec.ofNat 64 (688 + 18446744073709551608) from rfl]
  wp_steps; wp_jump
  rw [show BitVec.ofNat 64 (336 + 8) = 344#64 from rfl,
      show BitVec.ofNat 64 (336 + 136) = 472#64 from rfl,
      show BitVec.ofNat 64 (688 + 18446744073709551608) = 680#64 from rfl]
  iApply (hk); iFrame

private theorem p063_pack_b1_ss (block : BitVec 64 → Nat → SepProp) (a : BitVec 64)
    (ha : a.toNat + 688 ≤ 2 ^ 64) (tail96 tail40 tail24 : List (BitVec 8))
    (ht96 : tail96.length = 96) (ht40 : tail40.length = 40) (ht24 : tail24.length = 24) :
    (ptsTo (a + 336#64) .full (leBytes64 0#64) ∗ ptsTo (a + 344#64) .full (leBytes64 (BitVec.zeroExtend 64 (1#32 : BitVec 32))) ∗
      ptsTo (a + 352#64) .full (leBytes128 0#128) ∗ ptsTo (a + 368#64) .full (leBytes64 (BitVec.zeroExtend 64 (1#32 : BitVec 32))) ∗
      ptsTo (a + 376#64) .full (leBytes128 0#128) ∗ ptsTo (a + 392#64) .full (leBytes64 (BitVec.zeroExtend 64 (1#32 : BitVec 32))) ∗
      ptsTo (a + 400#64) .full (leBytes128 0#128) ∗ ptsTo (a + 416#64) .full (leBytes64 (BitVec.zeroExtend 64 (8#32 : BitVec 32))) ∗
      ptsTo (a + 424#64) .full (leBytes128 0#128) ∗ ptsTo (a + 440#64) .full (leBytes64 (BitVec.zeroExtend 64 (1#32 : BitVec 32))) ∗
      ptsTo (a + 448#64) .full (leBytes128 0#128) ∗ ptsTo (a + 464#64) .full (leBytes64 (BitVec.zeroExtend 64 (1#32 : BitVec 32))) ∗
      ptsTo (a + 472#64) .full (leBytes128 (word128OfBytesLE cst16_off4e0Atom.bytes 0)) ∗
      ptsTo (a + 488#64) .full tail96 ∗ ptsTo (a + 584#64) .full (leBytes64 0xffffffffffffffff#64) ∗
      ptsTo (a + 592#64) .full tail40 ∗ ptsTo (a + 632#64) .full (leBytes64 0xffffffffffffffff#64) ∗
      ptsTo (a + 640#64) .full tail24 ∗ ptsTo (a + 664#64) .full (leBytes64 0#64) ∗
      ptsTo (a + 672#64) .full (leBytes64 0#64)) ⊢
      SessionStructureOwn block (a + 336#64) .full emptySessionData := by
  have hzero128 : leBytes128 0#128 = leBytes64 0#64 ++ leBytes64 0#64 := by decide
  have hsp := fun (k : Nat) (hk : k ≤ 672) (w1 w2 : BitVec 64) => by
    have h := ptsTo_pair64_split (a + BitVec.ofNat 64 k) w1 w2 (by bv_omega)
    rw [show (a + BitVec.ofNat 64 k) + 8#64 = a + BitVec.ofNat 64 (k + 8) by bv_omega] at h
    exact Entails.of_eq h
  iStart as [h336 [h344 [h352 [h368 [h376 [h392 [h400 [h416 [h424 [h440 [h448 [h464 [h472 [h488 [h584 [h592 [h632 [h640 [h664 h672]]]]]]]]]]]]]]]]]]]
  rw [hzero128, cst16_off4e0_le128]
  iDestruct (hsp 352 (by decide) 0#64 0#64) with [h352] as [p352 p360]
  iDestruct (hsp 376 (by decide) 0#64 0#64) with [h376] as [p376 p384]
  iDestruct (hsp 400 (by decide) 0#64 0#64) with [h400] as [p400 p408]
  iDestruct (hsp 424 (by decide) 0#64 0#64) with [h424] as [p424 p432]
  iDestruct (hsp 448 (by decide) 0#64 0#64) with [h448] as [p448 p456]
  iDestruct (hsp 472 (by decide) 0#64 vecNoneNicheWord) with [h472] as [p472 p480]
  have hpack_ss := pack_empty_session_structure block (a + 336#64) tail96 tail40 tail24 (by bv_omega) ht96 ht40 ht24
  simp only [BitVec.add_assoc, BitVec.reduceAdd, ptsToU64] at hpack_ss
  iApply (hpack_ss)
  simp only [show BitVec.zeroExtend 64 (1#32 : BitVec 32) = 1#64 from rfl,
    show BitVec.zeroExtend 64 (8#32 : BitVec 32) = 8#64 from rfl]; iFrame

private theorem p063_b1_init_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {m : MallocngIface onExit pl}
    (c : P063Ctx (ctx := ctx) m) (hro4e0 : ctx ⊢ RODataAtomLoaded cst16_off4e0Atom pl)
    (iterPtr curPtr rawBuf : BitVec 64) (dqSlice : Dfrac) (raw : List (BitVec 8))
    (hraw_bd : rawBuf.toNat + raw.length ≤ 2 ^ 64) (Frame : SepProp)
    (hk2 : (□ ctx ∗ (ptsTo iterPtr .full (leBytes64 (curPtr + 24#64)) ∗
        ptsTo (curPtr + 8#64) dqSlice (leBytes64 rawBuf) ∗
        ptsTo ((curPtr + 8#64) + 8#64) dqSlice (leBytes64 (BitVec.ofNat 64 raw.length)) ∗
        ptsToUninit (c.allocaBase 0) 320 ∗
        SessionStructureOwn m.Block (c.allocaBase 0 + 336#64) .full emptySessionData ∗
        c.cur rawBuf raw raw ∗ Frame)) ⊢
      c.wp 2 [.i64 c.outPtr]) :
    (□ ctx ∗ (ptsTo iterPtr .full (leBytes64 curPtr) ∗
      ptsTo (curPtr + 8#64) dqSlice (leBytes64 rawBuf) ∗
      ptsTo ((curPtr + 8#64) + 8#64) dqSlice (leBytes64 (BitVec.ofNat 64 raw.length)) ∗
      ptsToUninit (c.allocaBase 0) 688 ∗ Frame)) ⊢
    c.wp 1 [.i64 curPtr, .i64 iterPtr, .i64 c.outPtr] := by
  dsimp only [P063Ctx.wp]
  iStart as [#hctx [hit0 [heBuf [heLen [hab0Mem hfr]]]]]
  iDestruct (hro4e0) with [#hctx] as #h4e0
  iDestruct (cst16_off4e0_extract pl) with [#h4e0] as h4e0Bytes
  generalize hraw4e0 : cst16_off4e0Atom.bytes = raw4e0
  have hraw4e0_len : raw4e0.length = 16 := by rw [← hraw4e0]; decide
  have hsym7 : (p063Cfg m).symAddr 7 = pl.atomAddr cst16_off4e0AtomId := BitVec.add_zero _
  iDestruct (p063_split688 (c.allocaBase 0)) with [hab0Mem] as
    [hab0_320 [hab320 [hab336 [hab352 [hab368 [hab376 [hab392 [hab400 [hab416 [hab424 [hab440 [hab448 [hab464 [hab472 [hab488 [hab584 [hab592 [hab632 [hab640 [hab664 [hab672 hab680]]]]]]]]]]]]]]]]]]]]]
  iMaterialize hab488 as ⟨%tail96, %ht96, htail96⟩
  iMaterialize hab592 as ⟨%tail40, %ht40, htail40⟩
  iMaterialize hab640 as ⟨%tail24, %ht24, htail24⟩
  iDestruct (Entails.rfl) with [hfr hab0_320 htail96 htail40 htail24] as hfr0
  iDestruct (Entails.rfl) with [h4e0Bytes hab336 hab368 hab392 hab440 hab464 hab472 hab584 hab632 hab664 hab680] as hfrB
  wp_step; wp_step; wp_step; wp_step; wp_step; wp_step; wp_step
  rw [show curPtr + BitVec.ofNat 64 (8 + 8) = (curPtr + 8#64) + 8#64 by bv_omega]
  generalize hcur8Eq : curPtr + 8#64 = cur8
  rw [show (376#64 : BitVec 64) = BitVec.ofNat 64 (336 + 40) from rfl,
      show (424#64 : BitVec 64) = BitVec.ofNat 64 (336 + 88) from rfl]
  wp_steps
  iDestruct hfrB as [h4e0Bytes [hab336 [hab368 [hab392 [hab440 [hab464 [hab472 [hab584 [hab632 [hab664 hab680]]]]]]]]]]
  rw [hsym7]; wp_step; generalize hw4e0 : word128OfBytesLE raw4e0 0 = w4e0; iClear h4e0Bytes
  iApply (p063_b1_tail c w4e0 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (Frame := (Frame ∗ ptsToUninit (c.allocaBase 0) 320 ∗
        ptsTo (c.allocaBase 0 + 488#64) .full tail96 ∗
        ptsTo (c.allocaBase 0 + 592#64) .full tail40 ∗
        ptsTo (c.allocaBase 0 + 640#64) .full tail24) ∗
      ptsTo cur8 dqSlice (leBytes64 rawBuf) ∗
      ptsTo (cur8 + 8#64) dqSlice (leBytes64 (BitVec.ofNat 64 raw.length)) ∗
      ptsTo iterPtr .full (leBytes64 (curPtr + 24#64)) ∗
      ptsTo (c.allocaBase 0 + 416#64) .full (leBytes64 (BitVec.zeroExtend 64 8#32)) ∗
      ptsTo (c.allocaBase 0 + 672#64) .full (leBytes64 0#64) ∗
      ptsTo (c.allocaBase 0 + 320#64) .full (leBytes64 rawBuf) ∗
      ptsTo (c.allocaBase 0 + BitVec.ofNat 64 (320 + 8)) .full (leBytes64 (BitVec.ofNat 64 raw.length)) ∗
      ptsTo (c.allocaBase 0 + 352#64) .full (leBytes128 0#128) ∗
      ptsTo (c.allocaBase 0 + BitVec.ofNat 64 (336 + 40)) .full (leBytes128 0#128) ∗
      ptsTo (c.allocaBase 0 + 400#64) .full (leBytes128 0#128) ∗
      ptsTo (c.allocaBase 0 + BitVec.ofNat 64 (336 + 88)) .full (leBytes128 0#128) ∗
      ptsTo (c.allocaBase 0 + 448#64) .full (leBytes128 0#128)) (by
    subst hw4e0; subst hcur8Eq; subst hraw4e0
    iStart as [#hctx [h336 [h344 [h368 [h392 [h440 [h464 [h472 [h584 [h632 [h664 [h680 hrest]]]]]]]]]]]]
    iDestruct hrest as [[hfr [hab0_320 [htail96 [htail40 htail24]]]] [heBuf [heLen [hit0 [h416 [h672 [h320 [h328 [h352 [h376 [h400 [h424 h448]]]]]]]]]]]]
    rw [show BitVec.ofNat 64 (336 + 40) = 376#64 from rfl,
        show BitVec.ofNat 64 (336 + 88) = 424#64 from rfl]
    iApply (hk2)
    iSplitL []; · iExact #hctx
    iSplitL [hit0]; · iExact hit0
    iSplitL [heBuf]; · iExact heBuf
    iSplitL [heLen]; · iExact heLen
    iSplitL [hab0_320]; · iExact hab0_320
    iSplitR [h680 h320 h328 hfr]
    · iApply (p063_pack_b1_ss m.Block (c.allocaBase 0) c.hab0 tail96 tail40 tail24 ht96 ht40 ht24); iFrame
    · iSplitR [hfr]; swap; · iExact hfr
      iApply (p063_pack_cur c (Nat.le_refl raw.length) hraw_bd)
      simp only [Nat.sub_self, BitVec.add_zero]; iFrame))
  iFrame

public section

theorem previous_session_states_next_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (m : MallocngIface onExit pl)
    (codecs : ProtocolSessionRecordCodecs onExit pl ctx m)
    (outPtr iterPtr curPtr : BitVec 64) (dqSlice : Dfrac)
    (slice : List (List (BitVec 8))) (physAvail slotsAvail : Nat)
    (h169_nz : pl.atomAddr lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom.id ≠ 0#64 := by decide)
    (hpl : ProtocolPlacementCore pl)
    (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hsess : ctx ⊢ ProtocolSessionCoreCtx pl)
    (hro : ctx ⊢ ProtocolMergedRoCtx pl)
    (_hfmt : ctx ⊢ ProtocolFmtAndErrRoCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) (hm : ctx ⊢ m.Ctx) :
    AbiCallOk onExit (pl.atomAddr prevSessionStatesNextAtom.id) ctx
      (previousSessionStatesNextSpec m outPtr iterPtr curPtr dqSlice slice physAvail slotsAvail) := by
  have hcode : ctx ⊢ CodeAtomLoaded prevSessionStatesNextAtom pl :=
    Entails.trans hsess (by unfold ProtocolSessionCoreCtx; sep_cancel)
  have hro4e0 : ctx ⊢ RODataAtomLoaded cst16_off4e0Atom pl :=
    Entails.trans hro (Entails.trans (by unfold ProtocolMergedRoCtx; sep_cancel) (ro_alias_cst16_off4e0 hpl))
  have hro169 : ctx ⊢ RODataAtomLoaded lanon_c518ed943afc4d1f65a73b0e5cb56628_169Atom pl :=
    Entails.trans _hfmt (by unfold ProtocolFmtAndErrRoCtx; sep_cancel)
  have hven : ctx ⊢ AtomVeneersLoaded prevSessionStatesNextAtom pl :=
    Entails.trans (AtomSep.affine_elim ctx)
      (atomVeneersLoaded_of_noVeneers (fun off => hpl.no_veneers prevSessionStatesNextAtom.id off))
  let callSpec : CallSpec := CallSpec.ofAbiSpec { argLocs := g2, retLocs := g1 }
    (previousSessionStatesNextSpec m outPtr iterPtr curPtr dqSlice slice physAvail slotsAvail)
  have hfn : ctx ⊢ AtomSep.ABI.V2.FnSpecAt onExit (pl.atomAddr prevSessionStatesNextAtom.id) callSpec := by
    refine VDec.V2.liftFn_sound_decompiled_withMaxCalleeStack
      prevSessionStatesNextAtom protoRecPrevIterNextMachCFG protoRecPrevIterNextHints protoRecPrevIterNextIR
      callSpec (prevNextSubStack m) hcode hven protoRecPrevIterNext_decompiled ?_
      (hstack := rfl) (hnoGot := p063_noGot) (hentry0 := p063_entry0)
      (hnonnull := FrameLayout.allAllocasNonNull_withMaxCalleeStack _ (by dsimp only [prevNextSubStack, protoRecPrevIterNextHints]; omega))
      (hchkShape := p063_chkShape) (hstrong := by decide +kernel)
    v2_start as [#hctx [hpre hab0Mem]]
    have hab0 : (allocaBase 0).toNat + 688 ≤ 2 ^ 64 := Nat.le_trans (hab 0 688 rfl).2 (by decide)
    dsimp only [callSpec, CallSpec.ofAbiSpec, previousSessionStatesNextSpec, CallSig.regsOfVals,
      g2, RegLoc.write, AtomSep.ABI.V2.writeGpr8, AbiVal.as64, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, List.map]
    iDestruct hpre as [%hpre [hout [hit0 [hit1 [hslice hheap]]]]]
    obtain ⟨hx0, hx1, hout344, hiter16, hsl63, hslBnd, hbnd_sl, hpa_in, hsa_in⟩ := hpre
    subst a0 a1
    cases slice with
    | nil =>
      dsimp only [List.length_nil, Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero,
        prevNextPhys, prevNextSlots, Nat.sub_zero, PrevIterNextOutOwn, ptsToU64]
      iDestruct (u_split outPtr 8 336) with [hout] as [hout8 hout336]
      wp_steps
      wp_branch heq; swap; · exfalso; simp at heq
      wp_steps; wp_ret
      iExists physAvail, slotsAvail
      iSplit; · exact ⟨Nat.le_refl _, Nat.le_refl _⟩
      dsimp only [ptsToU64, prevIterNoneWord]; iFrame
    | cons raw rest =>
      dsimp only [PrevNextBounded, prevNextPhys, prevNextSlots] at hbnd_sl hpa_in hsa_in ⊢
      dsimp only [RustVecU8SliceOwn, RustVecU8Own, ptsToU64]
      iDestruct hslice as [hhead hrest]
      iDestruct hhead as ⟨%eCap, %rawBuf, %hePure, heCap, heBuf, heLen, hrest0⟩
      obtain ⟨hhdr, hle, hc63, hne, hbnd⟩ := hePure
      iDestruct (Entails.of_eq (extract_vec_slice_ptsTo rawBuf dqSlice eCap raw hle)) with [hrest0] as [hraw hbufRest]
      have hneq_end : (curPtr == curPtr + BitVec.ofNat 64 (24 * (rest.length + 1))) = false := by
        have hsl63' : 24 * (rest.length + 1) < 2 ^ 63 := by simpa [List.length_cons] using hsl63
        apply beq_false_of_ne; intro heq
        have h0 : BitVec.ofNat 64 (24 * (rest.length + 1)) = 0#64 := by
          generalize BitVec.ofNat 64 (24 * (rest.length + 1)) = d at heq ⊢; clear * - heq; bv_omega
        have hto := congrArg BitVec.toNat h0
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at hto; simp at hto
      wp_steps
      wp_branch heq; · exfalso; simp only [List.length_cons] at heq; rw [AtomSep.conditionHolds_EQ_subPState, hneq_end] at heq; cases heq
      let c : P063Ctx (ctx := ctx) m :=
        { codecs, hpl, halloc, hro169, hrt, hm, allocaBase,
          post := fun rv => callSpec.post [AbiVal.gpr outPtr, AbiVal.gpr iterPtr] (VDec.V2.abiValsOfVals rv) ∗ (ptsToUninit (allocaBase 0) 688 ∗ emp),
          tailPost := fun rv => callSpec.post [AbiVal.gpr outPtr, AbiVal.gpr iterPtr] (VDec.V2.abiValsOfVals rv),
          outPtr, hout344, hab0, h169_nz }
      let tailF : SepProp :=
        ptsTo (iterPtr + 8#64) .full (leBytes64 (curPtr + BitVec.ofNat 64 (24 * (raw :: rest).length))) ∗
        ptsTo curPtr dqSlice (leBytes64 (BitVec.ofNat 64 eCap)) ∗
        (if eCap = 0 then emp
         else if dqSlice = .full then ptsToUninit (rawBuf + BitVec.ofNat 64 raw.length) (eCap - raw.length) ∗ m.Block rawBuf eCap else emp) ∗
        RustVecU8SliceOwn m.Block (curPtr + 24#64) dqSlice rest
      let l : P063LoopCtx c :=
        { rawBuf, dqSlice, raw,
          physOut := physAvail - prevSessionDecodePhys raw,
          slotsOut := slotsAvail - prevSessionDecodeSlots raw,
          R := ptsTo iterPtr .full (leBytes64 (curPtr + 24#64)) ∗
               ptsTo (curPtr + 8#64) dqSlice (leBytes64 rawBuf) ∗
               ptsTo ((curPtr + 8#64) + 8#64) dqSlice (leBytes64 (BitVec.ofNat 64 raw.length)) ∗ tailF,
          hraw_bd := by omega, hraw_cap := hbnd_sl,
          hret := fun _ pa sa hpa hsa => by
            dsimp only [c, callSpec, CallSpec.ofAbiSpec, previousSessionStatesNextSpec, prevNextPhys, prevNextSlots, tailF]
            iStart as [ho [hr [hh [hab [hi0 [hc1 [hc2 [hi1 [hc0 [hbr hrest']]]]]]]]]]
            iSplitR [hab]; swap; · iSplitL [hab]; · iExact hab
                                   iPureIntro
            iExists pa, sa; iSplit; · exact ⟨hpa, hsa⟩
            dsimp only [ptsToU64, RustVecU8SliceOwn]
            iSplitL [ho]; · iExact ho
            iSplitL [hi0]; · iExact hi0
            iSplitL [hi1]; · iExact hi1
            iSplitR [hh]; swap; · iExact hh
            iSplitR [hrest']; swap; · iExact hrest'
            dsimp only [RustVecU8Own, ptsToU64]; iExists eCap, rawBuf
            iSplit; · exact ⟨hhdr, hle, hc63, hne, hbnd⟩
            rw [extract_vec_slice_ptsTo rawBuf dqSlice eCap raw hle,
                show (curPtr + 8#64) + 8#64 = curPtr + 16#64 by bv_omega]; iFrame }
      iApply (p063_b1_init_ok c hro4e0 iterPtr curPtr rawBuf dqSlice raw (by omega)
        (ptsToUninit c.outPtr 344 ∗ ptsTo rawBuf dqSlice raw ∗ m.Heap physAvail slotsAvail ∗ tailF) (by
          iStart as [#hctx [hit0 [heBuf [heLen [hab0_320 [hss [hcur [hout [hraw [hheap htailF]]]]]]]]]]
          iApply (p063_loop_b2 c l (raw.length + 1) emptySessionData raw physAvail slotsAvail
            ⟨Nat.lt_succ_self _, Nat.le_refl _, by simp [l], by change 0 + raw.length ≤ PROTO_LEN_CAP; omega,
              hpa_in, hsa_in, Nat.le_refl _, Nat.le_refl _, rfl⟩)
          dsimp only [P063Ctx.loopState, l]; iFrame))
      dsimp only [tailF]
      rw [show curPtr + BitVec.ofNat 64 (8 + 8) = curPtr + 16#64 by bv_omega,
          show (curPtr + 8#64) + 8#64 = curPtr + 16#64 by bv_omega]
      iFrame
  exact abiCallOk_of_fnSpecAt_conseq (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ _ => Entails.rfl) hfn

end

end LibsignalBinary.Proofs.Protocol.SessionRecord4
