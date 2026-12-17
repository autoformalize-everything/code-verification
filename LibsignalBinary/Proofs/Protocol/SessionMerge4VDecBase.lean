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
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSignalMessage
public import LibsignalBinary.Proofs.Runtime.Spec
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsLayout -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DropGlue -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge4a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.VDecV2Base -- proof-setup: allow-public-import
public import GeneratedLean.ProtocolAtoms -- proof-setup: allow-public-import
public import GeneratedLean.VDec.SessionStructMergeFieldDecomp -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Protocol.DefsSpecsWire
import LibsignalBinary.Proofs.Protocol.AllocGrow
import LibsignalBinary.Proofs.Protocol.SessionClone0
import LibsignalBinary.Proofs.Protocol.SessionMerge3
import LibsignalBinary.Proofs.Protocol.SessionMerge3e

/-!
# VDec V2 Shared Context, Callees, Helpers & Exits for `SessionStructure::merge_field` (`SessionMerge4VDecBase`)

Defines the O(1) V2 `CallCfg`, `SSCtx`, shared separation-logic/pure helpers, shared submessage
proof macros, and all shared IR exit / error / tail-call blocks (`B105`, `B142`, `B104`, `B103`,
`B72`, `B69..B71`, `B100..B102`, `B23`) over `GeneratedLean.VDec.SessionStructMergeFieldDecomp` for
[LibsignalBinary](../../../README.md).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.SessionMerge4VDecBase

open Arm64
open Arm64.Process (ProcessOutcome)
open AtomSep.ABI.V2 (CallSig CallSpec FnSpecAt RegLoc AbiVal fnSpecAt_of_abiCallOk_ofAbiSpec)
open AtomSep (AbiSpec AbiCallOk StackBelow SepProp SepPersistent Dfrac Entails Reaches emp regsOwn
  ptsTo ptsToU8 ptsToU32 ptsToU64 ptsToUninit ptsTo_append ptsToUninit_add ptsTo_uninit_of_full
  length_leBytes64 length_leBytes32 bupd_mono bupd_frame_r
  pure_sepConj_intro_left pure_sepConj_elim_left emp_sepConj
  sepExists_intro sepExists_mono sepConj_mono_left sepConj_mono_right
  sepConj_assoc pers_dup roDataAtomLoaded_extract_slice)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded RODataAtomLoaded)
open VerifiedLibraries.Mallocng (MallocngIface freeBlockBudgetSpec)
open VerifiedLibraries.Mallocng.Pure (mallocPhysCost mallocSlotsCost)
open VerifiedLibraries.RustStd (rustDeallocSym)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint decodeKey)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.AllocShims (rust_dealloc_block_in_runtime_ctx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolAllocDropCtx
  ProtocolMergedRoCtx decodeVarintSlowSym decodeErrorFromKindSym decodeErrorPushSym)
open LibsignalBinary.Proofs.Protocol.DefsLayout (vecNoneNicheWord RustVecU8Own ProtoMessageKeyData
  VecProtoMessageKeyOwn ProtoSessionData SessionStructureOwn ProstStackEntry ProstKindNonOwning
  ProstDecodeErrorInnerOwn)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (SliceRefOwn prostDecodeErrorFromCallSpec
  prostDecodeErrorPushCallSpec ProstPushBudgetOk prostPushCapAfter prostPushPhysAfter
  prostPushSlotsAfter prostGrowPhysAfter prostGrowSlotsAfter prostRawVecGrowOneCap)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (ProstBufCursorOwn ProstDecodeErr0Own)
open LibsignalBinary.Proofs.Protocol.DropGlue (dropGlueVecMkAtom dropGlueVecMkSpec
  freeBlockNoRefundSpec drop_glue_vec_message_key_atom_ok)
open LibsignalBinary.Proofs.Protocol.SessionClone0 (pure_eq_emp ofNat64_toNat)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (PROTO_LEN_CAP skipUnknownAt
  decodeSubmessageLoop)
open LibsignalBinary.Proofs.Protocol.SessionMerge1 (ProstDecodeErrLeOwn prostDecodeErrLe_of_err0)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (chainMergeAtom prostDecodeErrLe_after_push)
open LibsignalBinary.Proofs.Protocol.SessionMerge3e (signExtend64_lsb63_eq)
open LibsignalBinary.Proofs.Protocol.AutoArm64W1S7Defs (genLoopCost genDelimitedCost
  uSubSkipFieldSpec uSubDecodeVarintSliceSpec uSubDecodeVarintSlowSpec uSubBytesMergeSpec
  uSubInt32MergeSpec uSubUint64MergeSpec ProtoMergeEnv)
open LibsignalBinary.Proofs.Protocol.VDecV2Base (g0 g1 g2 g3 g4 g5
  v2Cfg v2StaticCfg v2Target v2CheckCall v2CheckTailCall
  ptsTo_forget_u64 ptsTo_forget_bytes ptsTo_forget_cursor ptsTo_forget_sliceRef
  uninit16_split_8_8 forget_slice16_pair ptsToU64_zero_split ptsToU64_one_split)
open LibsignalBinary.Generated.Protocol (cst16_off0Atom cst8_off0Atom)
open GeneratedLean.VDec.SessionStructMergeFieldDecomp (sessionStructMergeFieldMachCFG
  sessionStructMergeFieldHints sessionStructMergeFieldIR)
open VDec.IR (AllocaId Val)
open VDec.V2 (wpBlock)

export LibsignalBinary.Proofs.Protocol.VDecV2Base (g0 g1 g2 g3 g4)
export LibsignalBinary.Proofs.Protocol.VDecV2Base (
  g5 ptsTo_forget_u64 ptsTo_forget_bytes ptsTo_forget_cursor ptsTo_forget_sliceRef
)
export LibsignalBinary.Proofs.Protocol.VDecV2Base (
  uninit16_split_8_8 forget_slice16_pair ptsToU64_zero_split ptsToU64_one_split
)

attribute [local irreducible] ProtoMergeEnv.chainSubStack ProtoMergeEnv.ssSubStack

/-! ## 1. O(1) V2 `CallCfg`, Stack-Bound Helpers & `SSCtx` -/

abbrev ssCfg (pl : LinkPlacement) (mcs : Nat) : VDec.V2.CallCfg :=
  v2Cfg pl sessionStructMergeFieldMachCFG sessionStructMergeFieldHints mcs .sysv

abbrev ssStaticCfg : VDec.V2.CallCfg :=
  v2StaticCfg sessionStructMergeFieldMachCFG sessionStructMergeFieldHints

abbrev ssTarget (pl : LinkPlacement) (sym : Nat) : BitVec 64 :=
  v2Target pl sessionStructMergeFieldMachCFG sym

theorem checkCall_ss (pl : LinkPlacement) {mcs sym st : Nat} {aLocs rLocs : List RegLoc}
    (h0 : ssStaticCfg.checkCall (some sym) aLocs.length rLocs.length
      { argLocs := aLocs, retLocs := rLocs, stackNeed := 0 } false 0 0 = true)
    (hle : st ≤ mcs) :
    VDec.V2.arm64V2Arch.checkCall (ssCfg pl mcs) (some sym) aLocs.length rLocs.length
      { argLocs := aLocs, retLocs := rLocs, stackNeed := st } false 0 0 = true :=
  v2CheckCall sessionStructMergeFieldMachCFG sessionStructMergeFieldHints pl h0 hle

theorem checkTailCall_ss (pl : LinkPlacement) {mcs sym st : Nat} {aLocs rLocs : List RegLoc}
    (h0 : ssStaticCfg.checkCall (some sym) aLocs.length rLocs.length
      { argLocs := aLocs, retLocs := rLocs, stackNeed := 0 } false 0 0 = true)
    (hle : st ≤ mcs) :
    VDec.V2.arm64V2Arch.checkTailCall (ssCfg pl mcs) sym aLocs.length rLocs.length
      { argLocs := aLocs, retLocs := rLocs, stackNeed := st } 0 0 = true :=
  v2CheckTailCall sessionStructMergeFieldMachCFG sessionStructMergeFieldHints pl h0 hle

theorem ssCfg_symAddr_12 (pl : LinkPlacement) (mcs : Nat) :
    (ssCfg pl mcs).symAddr 12 =
      pl.atomAddr LibsignalBinary.Proofs.Protocol.SessionMerge4a.sessionStructureMergeFieldJtAtom.id := by
  dsimp only [ssCfg, v2Cfg, VDec.V2.CallCfg.ofFn, VDec.V2.symAddrOfSigs, sessionStructMergeFieldMachCFG]
  exact BitVec.add_zero _

theorem ssCfg_symAddr_18 (pl : LinkPlacement) (mcs : Nat) :
    (ssCfg pl mcs).symAddr 18 = pl.atomAddr cst16_off0Atom.id := by
  dsimp only [ssCfg, v2Cfg, VDec.V2.CallCfg.ofFn, VDec.V2.symAddrOfSigs, sessionStructMergeFieldMachCFG]
  exact BitVec.add_zero _

theorem ssCfg_symAddr_28 (pl : LinkPlacement) (mcs : Nat) :
    (ssCfg pl mcs).symAddr 28 = pl.atomAddr cst8_off0Atom.id := by
  dsimp only [ssCfg, v2Cfg, VDec.V2.CallCfg.ofFn, VDec.V2.symAddrOfSigs, sessionStructMergeFieldMachCFG]
  exact BitVec.add_zero _

/-- Shared context for `SessionStructure::merge_field` VDec V2 proofs. -/
structure SSCtx (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] where
  E : ProtoMergeEnv onExit pl ctx
  depth : Nat
  ab : AllocaId → BitVec 64
  selfPtr : BitVec 64
  bufPtrPtr : BitVec 64
  slicePtr : BitVec 64
  dataPtr : BitVec 64
  dq : Dfrac
  bs : List (BitVec 8)
  res : Option (ProtoSessionData × List (BitVec 8))
  physOut : Nat
  slotsOut : Nat
  hab0 : (ab 0).toNat + 152 ≤ Arm64.USER_VA_LIMIT
  hd2 : 2 ≤ depth
  hpl : ProtocolPlacementCore pl
  halloc : ctx ⊢ ProtocolAllocDropCtx pl
  hcm : ctx ⊢ CodeAtomLoaded chainMergeAtom pl
  hrt : ctx ⊢ RuntimeLoadedCtx pl

section CtxAbbrev
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] (c : SSCtx onExit pl ctx)

@[expose] def ssTailPost : List Val → SepProp := fun rv =>
  let ret0 : BitVec 64 := CallSpec.a64 (VDec.V2.abiValsOfVals rv) 0
  match c.res with
  | some (sd', bs') =>
    ⌜ret0 = 0#64⌝ ∗ SessionStructureOwn c.E.Block c.selfPtr .full sd' ∗
    ProstBufCursorOwn c.bufPtrPtr c.slicePtr
      (c.dataPtr + BitVec.ofNat 64 (c.bs.length - bs'.length)) bs' ∗
    ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap c.physOut c.slotsOut
  | none =>
    ∃ₛ sdErr : ProtoSessionData, SessionStructureOwn c.E.Block c.selfPtr .full sdErr ∗
      ptsToU64 c.bufPtrPtr .full c.slicePtr ∗ ptsToUninit c.slicePtr 16 ∗
      ptsTo c.dataPtr c.dq c.bs ∗
      ProstDecodeErrLeOwn c.E.Block 3 ret0 ∗ c.E.ErrHeap 2 c.physOut c.slotsOut

@[expose] def ssPost : List Val → SepProp := fun rv =>
  ssTailPost c rv ∗ ptsToUninit (c.ab 0) 152

abbrev SSCtx.cfg : VDec.V2.CallCfg := ssCfg pl (c.E.ssSubStack c.depth)
abbrev SSCtx.wp (blk : Nat) (args : List Val) : SepProp :=
  wpBlock onExit c.cfg sessionStructMergeFieldIR c.ab (ssPost c) blk args (ssTailPost c)
abbrev SSCtx.cur (cur : List (BitVec 8)) : SepProp :=
  ProstBufCursorOwn c.bufPtrPtr c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur.length)) cur
abbrev SSCtx.errRest (sd : ProtoSessionData) : SepProp :=
  SessionStructureOwn c.E.Block c.selfPtr .full sd ∗ ptsToU64 c.bufPtrPtr .full c.slicePtr ∗
    ptsToUninit c.slicePtr 16 ∗ ptsTo c.dataPtr c.dq c.bs
abbrev SSCtx.varintSliceSpec (cur : List (BitVec 8)) (pa sa : Nat) : AbiSpec :=
  uSubDecodeVarintSliceSpec c.E.Heap c.E.Block c.E.ErrHeap c.E.mallocStackNeed c.E.errP c.E.errS
    c.E.err72P c.E.err72S (c.ab 0) c.dataPtr c.dq c.bs cur pa sa
abbrev SSCtx.bytesMergeSpec (wt : WireType) (dstPtr : BitVec 64) (oldBs cur : List (BitVec 8)) (pa sa : Nat) : AbiSpec :=
  uSubBytesMergeSpec c.E.Heap c.E.Block c.E.ErrHeap c.E.mallocStackNeed c.E.reallocStackNeed
    c.E.freeStackNeed c.E.errPushP c.E.errPushS c.E.bytesP c.E.bytesS
    wt dstPtr c.bufPtrPtr c.slicePtr c.dataPtr c.dq oldBs c.bs cur pa sa
abbrev SSCtx.skipFieldSpec (d : Nat) (wt : WireType) (tag : Nat) (cur : List (BitVec 8)) (pa sa : Nat) : AbiSpec :=
  uSubSkipFieldSpec c.E.Heap c.E.Block c.E.ErrHeap c.E.mallocStackNeed c.E.errP c.E.errS
    c.E.err72P c.E.err72S wt tag d c.bufPtrPtr c.slicePtr c.dataPtr c.dq c.bs cur pa sa
abbrev SSCtx.int32MergeSpec (wt : WireType) (dstPtr : BitVec 64) (oldVal : BitVec 32) (cur : List (BitVec 8)) (pa sa : Nat) : AbiSpec :=
  uSubInt32MergeSpec c.E.Heap c.E.Block c.E.ErrHeap c.E.mallocStackNeed c.E.errP c.E.errS
    c.E.err72P c.E.err72S wt dstPtr c.bufPtrPtr c.slicePtr c.dataPtr c.dq oldVal c.bs cur pa sa
abbrev SSCtx.uint64MergeSpec (wt : WireType) (dstPtr : BitVec 64) (oldVal : BitVec 64) (cur : List (BitVec 8)) (pa sa : Nat) : AbiSpec :=
  uSubUint64MergeSpec c.E.Heap c.E.Block c.E.ErrHeap c.E.mallocStackNeed c.E.errP c.E.errS
    c.E.err72P c.E.err72S wt dstPtr c.bufPtrPtr c.slicePtr c.dataPtr c.dq oldVal c.bs cur pa sa

theorem SSCtx.stack_bounds :
    c.E.chainSubStack c.depth ≤ c.E.ssSubStack c.depth ∧
    256 + c.E.chainSubStack c.depth ≤ c.E.ssSubStack c.depth ∧
    96 * (c.depth + 1) + 192 + c.E.mallocStackNeed ≤ c.E.ssSubStack c.depth ∧
    48 + c.E.freeStackNeed ≤ c.E.ssSubStack c.depth := by
  have hm : c.E.mallocStackNeed ≤ c.E.allocStack := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
  have hf : c.E.freeStackNeed ≤ c.E.allocStack :=
    Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _))
  unfold ProtoMergeEnv.ssSubStack ProtoMergeEnv.chainSubStack; omega

theorem SSCtx.ab0_off_bound (off sz : Nat) (h : off + sz ≤ 152) :
    (c.ab 0 + BitVec.ofNat 64 off).toNat + sz ≤ 2 ^ 64 := by
  have hb := c.hab0
  have hva : Arm64.USER_VA_LIMIT = 0x0001000000000000 := rfl
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
  have hoff : (BitVec.ofNat 64 off).toNat = off := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_add, hoff, Nat.mod_eq_of_lt (by omega)]; omega

end CtxAbbrev

set_option hygiene false in
macro "v2_call_ss" c:ident sym:num aLocs:ident rLocs:ident abi:term:max hok:term:max " stack " hst:tactic : tactic => `(tactic| (
  have hle_tmp : ($abi).stackNeed ≤ ($c).E.ssSubStack ($c).depth := ?_
  swap
  $hst
  have hchk_tmp := checkCall_ss pl (mcs := ($c).E.ssSubStack ($c).depth)
    (sym := $sym) (aLocs := $aLocs) (rLocs := $rLocs) (st := ($abi).stackNeed) (by decide) hle_tmp
  have hcal_spec_tmp : _ ⊢ FnSpecAt onExit (ssTarget pl $sym)
      (CallSpec.ofAbiSpec { argLocs := $aLocs, retLocs := $rLocs, stackNeed := ($abi).stackNeed } $abi) :=
    fnSpecAt_of_abiCallOk_ofAbiSpec (onExit := onExit)
      { argLocs := $aLocs, retLocs := $rLocs, stackNeed := ($abi).stackNeed } $hok
  dsimp only [ssTarget, v2Target, sessionStructMergeFieldMachCFG] at hcal_spec_tmp
  iDestruct (hcal_spec_tmp) with [#hctx] as #hcal_tmp
  wp_call (CallSpec.ofAbiSpec { argLocs := $aLocs, retLocs := $rLocs, stackNeed := ($abi).stackNeed } $abi)
  clear hle_tmp hchk_tmp hcal_spec_tmp
  dsimp only [CallSpec.ofAbiSpec, g0, g1, g2, g3, g4, g5,
    CallSig.regsOfVals, RegLoc.write, AbiVal.as64, AtomSep.ABI.V2.writeGpr8]))

/-! ## 2. Deduplicated Pure & Separation-Logic Helpers -/

theorem uninit152_split_8_144 (p : BitVec 64) :
    ptsToUninit p 152 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 144) :=
  ptsToUninit_add (addr := p) (m := 8) (n := 144) (by decide)

theorem uninit152_split_48_104 (p : BitVec 64) :
    ptsToUninit p 152 = (ptsToUninit p 48 ∗ ptsToUninit (p + 48#64) 104) :=
  ptsToUninit_add (addr := p) (m := 48) (n := 104) (by decide)

theorem uninit152_split_104_48 (p : BitVec 64) :
    ptsToUninit p 152 = (ptsToUninit p 104 ∗ ptsToUninit (p + 104#64) 48) :=
  ptsToUninit_add (addr := p) (m := 104) (n := 48) (by decide)

theorem uninit152_split_24_128 (p : BitVec 64) :
    ptsToUninit p 152 = (ptsToUninit p 24 ∗ ptsToUninit (p + 24#64) 128) :=
  ptsToUninit_add (addr := p) (m := 24) (n := 128) (by decide)

theorem uninit152_split_8_8_8_128 (p : BitVec 64) :
    (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 8 ∗ ptsToUninit (p + 24#64) 128) =
      ptsToUninit p 152 := by
  rw [ptsToUninit_add (addr := p) (m := 24) (n := 128) (by decide),
      ptsToUninit_add (addr := p) (m := 16) (n := 8) (by decide),
      ptsToUninit_add (addr := p) (m := 8) (n := 8) (by decide)]; simp only [sepConj_assoc]

theorem uninit48_split_8_8_32 (p : BitVec 64) :
    ptsToUninit p 48 = (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 8 ∗ ptsToUninit (p + 16#64) 32) := by
  rw [ptsToUninit_add (addr := p) (m := 16) (n := 32) (by decide),
      ptsToUninit_add (addr := p) (m := 8) (n := 8) (by decide)]; simp only [sepConj_assoc]

theorem uninit48_split_8_1_1_38 (p : BitVec 64) :
    ptsToUninit p 48 =
      (ptsToUninit p 8 ∗ ptsToUninit (p + 8#64) 1 ∗ ptsToUninit (p + 9#64) 1 ∗ ptsToUninit (p + 10#64) 38) := by
  rw [ptsToUninit_add (addr := p) (m := 10) (n := 38) (by decide),
      ptsToUninit_add (addr := p) (m := 9) (n := 1) (by decide),
      ptsToUninit_add (addr := p) (m := 8) (n := 1) (by decide)]; simp only [sepConj_assoc]

theorem prostDecodeErrLe_of_inner0 (block : BitVec 64 → Nat → SepProp) (k : Nat) (p : BitVec 64)
    (kb : List (BitVec 8)) (hno : ProstKindNonOwning kb) :
    ProstDecodeErrorInnerOwn block p kb 0 [] ⊢ ProstDecodeErrLeOwn block k p := by
  refine Entails.trans ?_ (sepExists_intro _ kb)
  refine Entails.trans ?_ (sepExists_intro _ 0)
  refine Entails.trans ?_ (sepExists_intro _ [])
  exact pure_sepConj_intro_left ⟨hno, Nat.zero_le k, fun _ => rfl, fun h => False.elim (h rfl)⟩ Entails.rfl

theorem ptsTo_join_word_pad40 (p w : BitVec 64) (pad : List (BitVec 8)) (hp : pad.length = 40) :
    (ptsToU64 p .full w ∗ ptsTo (p + 8#64) .full pad) = ptsTo p .full (leBytes64 w ++ pad) := by
  rw [ptsTo_append (by rw [length_leBytes64, hp]; decide), length_leBytes64]; rfl

theorem ptsTo_join_pair_pad32 (p w0 w1 : BitVec 64) (pad : List (BitVec 8)) (hp : pad.length = 32) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1 ∗ ptsTo (p + 16#64) .full pad) =
      ptsTo p .full (leBytes64 w0 ++ leBytes64 w1 ++ pad) := by
  have h1 : (ptsToU64 (p + 8#64) .full w1 ∗ ptsTo (p + 16#64) .full pad) =
      ptsTo (p + 8#64) .full (leBytes64 w1 ++ pad) := by
    rw [ptsTo_append (by rw [length_leBytes64, hp]; decide), length_leBytes64,
        show (p + 8#64) + 8#64 = p + 16#64 by bv_omega]; rfl
  have h2 := (ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 w0)
    (bs2 := leBytes64 w1 ++ pad) (by simp [hp])).symm
  rw [length_leBytes64] at h2
  rw [h1]; change (ptsTo p .full (leBytes64 w0) ∗ ptsTo (p + 8#64) .full (leBytes64 w1 ++ pad)) = _
  rw [h2, List.append_assoc]

theorem ptsTo_join_wt_pad38 (p w : BitVec 64) (b0 b1 : BitVec 8) (pad : List (BitVec 8))
    (hp : pad.length = 38) :
    (ptsToU64 p .full w ∗ ptsToU8 (p + 8#64) .full b0 ∗ ptsToU8 (p + 9#64) .full b1 ∗
      ptsTo (p + 10#64) .full pad) =
      ptsTo p .full (leBytes64 w ++ [b0, b1] ++ pad) := by
  have h1 := (ptsTo_append (addr := p + 9#64) (dq := .full) (bs1 := [b1]) (bs2 := pad) (by simp [hp])).symm
  have h2 := (ptsTo_append (addr := p + 8#64) (dq := .full) (bs1 := [b0]) (bs2 := [b1] ++ pad) (by simp [hp])).symm
  have h3 := (ptsTo_append (addr := p) (dq := .full) (bs1 := leBytes64 w) (bs2 := [b0] ++ ([b1] ++ pad)) (by simp [hp])).symm
  rw [List.length_singleton, show (p + 9#64) + 1#64 = p + 10#64 by bv_omega] at h1
  rw [List.length_singleton, show (p + 8#64) + 1#64 = p + 9#64 by bv_omega] at h2
  rw [length_leBytes64] at h3
  change (ptsTo p .full (leBytes64 w) ∗ ptsTo (p + 8#64) .full [b0] ∗ ptsTo (p + 9#64) .full [b1] ∗
    ptsTo (p + 10#64) .full pad) = _
  rw [h1, h2, h3]; simp only [List.append_assoc, List.cons_append, List.nil_append]

theorem forget_res24_ok_152 (p val adv : BitVec 64) :
    (ptsTo p .full (leBytes32 0#32) ∗ ptsTo (p + 4#64) .full (leBytes32 0#32) ∗
      ptsTo (p + 8#64) .full (leBytes64 val) ∗ ptsTo (p + 16#64) .full (leBytes64 adv) ∗
      ptsToUninit (p + 24#64) 128) ⊢ |==> ptsToUninit p 152 := by
  iStart as [t0 [t1 [hv [ha h128]]]]
  iDestruct (Entails.of_eq (ptsToU64_zero_split p).symm) with [t0 t1] as ht
  iMod (ptsTo_forget_u64 p 0#64) with [ht] as u0
  iMod (ptsTo_forget_u64 (p + 8#64) val) with [hv] as u8
  iMod (ptsTo_forget_u64 (p + 16#64) adv) with [ha] as u16
  iModIntro; iDestruct (Entails.of_eq (uninit152_split_8_8_8_128 p)) with [u0 u8 u16 h128] as hu; iExact hu

theorem forget_res24_err_152 (p boxPtr : BitVec 64) {pad8 : List (BitVec 8)} (hp8 : pad8.length = 8) :
    (ptsTo p .full (leBytes32 1#32) ∗ ptsTo (p + 4#64) .full (leBytes32 0#32) ∗
      ptsTo (p + 8#64) .full (leBytes64 boxPtr) ∗ ptsTo (p + 16#64) .full pad8 ∗
      ptsToUninit (p + 24#64) 128) ⊢ |==> ptsToUninit p 152 := by
  iStart as [t0 [t1 [hb [hp h128]]]]
  iDestruct (Entails.of_eq (ptsToU64_one_split p).symm) with [t0 t1] as ht
  iMod (ptsTo_forget_u64 p 1#64) with [ht] as u0
  iMod (ptsTo_forget_u64 (p + 8#64) boxPtr) with [hb] as u8
  iMod (ptsTo_forget_bytes (p + 16#64) pad8 8 hp8) with [hp] as u16
  iModIntro; iDestruct (Entails.of_eq (uninit152_split_8_8_8_128 p)) with [u0 u8 u16 h128] as hu; iExact hu

set_option hygiene false in
local macro "ro_cst_extract_tac" atom:ident len:num bs:term:max : tactic => `(tactic| (
  have hro : ctx ⊢ RODataAtomLoaded $atom pl := Entails.trans hmro (by unfold ProtocolMergedRoCtx; sep_cancel)
  have hslice := roDataAtomLoaded_extract_slice (atom := $atom) (pl := pl) (off := 0) (len := $len) (by decide)
  rw [BitVec.add_zero, show (($atom).bytes.drop 0).take $len = $bs by decide] at hslice
  exact Entails.trans (Entails.of_eq (pers_dup ctx)) (sepConj_mono_right ctx (Entails.trans hro hslice))))

theorem ro_cst16_off0_extract {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hmro : ctx ⊢ ProtocolMergedRoCtx pl) :
    ctx ⊢ ctx ∗ ptsTo (pl.atomAddr cst16_off0Atom.id) .discarded
      (leBytes64 0#64 ++ leBytes64 vecNoneNicheWord) := by
  ro_cst_extract_tac cst16_off0Atom 16 (leBytes64 0#64 ++ leBytes64 vecNoneNicheWord)

theorem ro_cst8_off0_extract {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (hmro : ctx ⊢ ProtocolMergedRoCtx pl) :
    ctx ⊢ ctx ∗ ptsTo (pl.atomAddr cst8_off0Atom.id) .discarded (leBytes64 1#64) := by
  ro_cst_extract_tac cst8_off0Atom 8 (leBytes64 1#64)

private theorem inner_peek_nz (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (kb : List (BitVec 8)) :
    ProstDecodeErrorInnerOwn block p kb 0 [] ⊢
      ⌜p ≠ 0#64⌝ ∗ ProstDecodeErrorInnerOwn block p kb 0 [] := by
  dsimp only [ProstDecodeErrorInnerOwn,
    LibsignalBinary.Proofs.Protocol.DefsLayout.ProstDecodeErrorBoxOwn]
  exact AtomSep.sepExists_elim fun sp => pure_sepConj_elim_left fun h =>
    pure_sepConj_intro_left h.1 (Entails.trans (pure_sepConj_intro_left h Entails.rfl)
      (sepExists_intro (fun sp => ⌜p ≠ 0#64 ∧ p.toNat % 16 = 0 ∧ p.toNat + 72 ≤ Arm64.USER_VA_LIMIT ∧
        p.toNat + 72 ≤ 2 ^ 64 ∧ kb.length = 48⌝ ∗ ptsToU64 p .full 0#64 ∗ ptsToU64 (p + 8#64) .full sp ∗
        ptsToU64 (p + 16#64) .full (BitVec.ofNat 64 ([] : List ProstStackEntry).length) ∗
        ptsTo (p + 24#64) .full kb ∗ block p 72 ∗
        LibsignalBinary.Proofs.Protocol.DefsLayout.ProstStackBufOwn block 0 sp []) sp))

theorem err0_peek_nz (block : BitVec 64 → Nat → SepProp) (p : BitVec 64) :
    ProstDecodeErr0Own block p ⊢ ⌜p ≠ 0#64⌝ ∗ ProstDecodeErr0Own block p := by
  dsimp only [ProstDecodeErr0Own]
  exact AtomSep.sepExists_elim fun kb => pure_sepConj_elim_left fun hno =>
    Entails.trans (inner_peek_nz block p kb)
      (pure_sepConj_elim_left fun hnz =>
        pure_sepConj_intro_left hnz
          (Entails.trans (pure_sepConj_intro_left hno Entails.rfl)
            (sepExists_intro (fun kb => ⌜ProstKindNonOwning kb⌝ ∗ ProstDecodeErrorInnerOwn block p kb 0 []) kb)))

theorem bv_zext32_trunc8 (v : BitVec 64) {wt : WireType}
    (h : v.truncate 8 = BitVec.ofNat 8 wt.toNat) :
    (BitVec.zeroExtend 64 (v.truncate 32)).truncate 8 = BitVec.ofNat 8 wt.toNat := by
  rw [← h]; bv_solve

theorem bv_zext32_trunc32 (v : BitVec 64) {d : Nat}
    (h : v.truncate 32 = BitVec.ofNat 32 d) :
    (BitVec.zeroExtend 64 (v.truncate 32)).truncate 32 = BitVec.ofNat 32 d := by
  rw [← h]; bv_solve

theorem sub_w32_one (x4 : BitVec 64) {d : Nat} (hd2 : 2 ≤ d) (hd32 : d < 2 ^ 32)
    (hx4 : x4.truncate 32 = BitVec.ofNat 32 d) :
    (BitVec.zeroExtend 64 (x4.truncate 32 - 1#32)).truncate 32 = BitVec.ofNat 32 (d - 1) := by
  have htr : (BitVec.zeroExtend 64 (x4.truncate 32 - 1#32)).truncate 32 = x4.truncate 32 - 1#32 := by bv_solve
  rw [htr, hx4]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
  have h32 : (2 : Nat) ^ 32 = 4294967296 := rfl
  omega

theorem cap_add1_ne_zero (cap : Nat) (hc63 : cap < 2 ^ 63) :
    ((AtomSep.addPState (BitVec.ofNat 64 cap) 1#64).z) = false := by
  simp only [AtomSep.addPState, AtomSep.AddWithCarry]
  have hne : BitVec.setWidth 64 (1#65 + BitVec.setWidth 65 (BitVec.ofNat 64 cap)) ≠ 0#64 := by
    intro h; have h1 := congrArg BitVec.toNat h
    simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat] at h1
    have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := rfl
    have h65 : (2 : Nat) ^ 65 = 36893488147419103232 := rfl
    have h63 : (2 : Nat) ^ 63 = 9223372036854775808 := rfl
    omega
  simp [hne]

theorem niche_add1_zero : ((AtomSep.addPState vecNoneNicheWord 1#64).z) = true := by decide

theorem slt_one_eq_true_iff {cap : Nat} (h63 : cap < 2 ^ 63) :
    BitVec.slt (BitVec.ofNat 64 cap) 1#64 = true ↔ cap = 0 := by
  have htn : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  simp only [BitVec.slt, BitVec.toInt, htn, show (1#64 : BitVec 64).toNat = 1 from rfl,
    decide_eq_true_eq]; omega

theorem rustVecU8Own_unfold (block : BitVec 64 → Nat → SepProp) (p : BitVec 64)
    (dq : Dfrac) (bs : List (BitVec 8)) :
    RustVecU8Own block p dq bs =
      (∃ₛ cap : Nat, ∃ₛ bufPtr : BitVec 64,
        ⌜p.toNat + 24 ≤ 2 ^ 64 ∧ bs.length ≤ cap ∧ cap < 2 ^ 63 ∧
          bufPtr ≠ 0#64 ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
        ptsToU64 p dq (BitVec.ofNat 64 cap) ∗
        ptsToU64 (p + 8#64) dq bufPtr ∗
        ptsToU64 (p + 16#64) dq (BitVec.ofNat 64 bs.length) ∗
        (if cap = 0 then emp
         else ptsTo bufPtr dq bs ∗
           (if dq = .full then ptsToUninit (bufPtr + BitVec.ofNat 64 bs.length) (cap - bs.length) ∗ block bufPtr cap
            else emp))) := rfl

theorem lsb7_false_of_sext32_zext64_lsb31_false (b : BitVec 8)
    (h : ((b.signExtend 32).zeroExtend 64).getLsbD 31 = false) : b.getLsbD 7 = false := by
  revert b h; decide

theorem lsb7_of_sext64_getElem {b : BitVec 8} {v : Bool}
    (h : (BitVec.signExtend 64 b)[63] = v) : b.getLsbD 7 = v := by
  have h1 : b[7] = v := (signExtend64_lsb63_eq b).symm.trans h
  simpa [BitVec.getLsbD_eq_getElem] using h1

theorem decodeVarint_fast1 (b0 : BitVec 8) (rest : List (BitVec 8))
    (h : b0.getLsbD 7 = false) :
    decodeVarint (b0 :: rest) = some (b0.zeroExtend 64, rest) := by
  have hle : b0.toNat ≤ 127 := by
    have hb := b0.isLt
    have hbit : b0.toNat / 128 % 2 = 0 := by
      simpa [BitVec.getLsbD, Nat.testBit, Nat.shiftRight_eq_div_pow] using h
    omega
  have hand : b0.zeroExtend 64 &&& 127#64 = b0.zeroExtend 64 := by
    apply BitVec.eq_of_toNat_eq
    have hlt : b0.toNat < 128 := by omega
    have h64 : (b0.zeroExtend 64).toNat = b0.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega)]
    have hmod : (b0.zeroExtend 64 &&& 127#64).toNat = b0.toNat % 128 := by
      rw [BitVec.toNat_and, h64, show (127#64 : BitVec 64).toNat = 2 ^ 7 - 1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod]
    rw [hmod, h64, Nat.mod_eq_of_lt hlt]
  unfold CryptoVerification.LibsignalProtoCodec.decodeVarint
    CryptoVerification.LibsignalProtoCodec.decodeVarintAux
  simp [hle, hand]

theorem signExtend64_eq_zeroExtend64 (b0 : BitVec 8) (h : b0.getLsbD 7 = false) :
    b0.signExtend 64 = b0.zeroExtend 64 := by
  revert b0 h; decide

theorem wt_eq_lengthDelimited_of_ne {wt : WireType} {x2 : BitVec 64}
    (hx2 : x2.truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hne : (x2.truncate 32 &&& 0xff#32 == 2#32) = true) :
    wt = .lengthDelimited := by
  have h32 : (x2.truncate 32 &&& 0xff#32) = (x2.truncate 8).zeroExtend 32 := by bv_solve
  rw [h32, hx2] at hne
  cases wt <;> simp only [WireType.toNat] at hne ⊢ <;> first | rfl | exact absurd hne (by decide)

/-! ### Pure Submessage Cost, Loop & BitVec Helpers -/

section GenLoopCostHelpers
variable {α : Type}
  (mf : α → Nat → WireType → List (BitVec 8) → Option (α × List (BitVec 8)))
  (fc : α → Nat → WireType → List (BitVec 8) → Nat) (errC : Nat)

theorem genLoopCost_err_ge (targetRem fuel : Nat) (st : α) (cur : List (BitVec 8))
    (hnot_le : ¬ cur.length ≤ targetRem) :
    errC ≤ genLoopCost mf fc errC targetRem (fuel + 1) st cur := by
  unfold genLoopCost; simp only [hnot_le, ↓reduceIte]
  cases decodeKey cur <;> dsimp only <;> omega

theorem genLoopCost_of_decodeKey_none (targetRem fuel : Nat) (st : α) (cur : List (BitVec 8))
    (hnot_le : ¬ cur.length ≤ targetRem) (hdk : decodeKey cur = none) :
    decodeSubmessageLoop mf targetRem (fuel + 1) st cur = none ∧
    genLoopCost mf fc errC targetRem (fuel + 1) st cur = errC := by
  constructor
  · rw [decodeSubmessageLoop]; simp only [hnot_le, ↓reduceIte, hdk]
  · rw [genLoopCost]; simp only [hnot_le, ↓reduceIte, hdk]

theorem genLoopCost_of_decodeKey_some (targetRem fuel : Nat) (st : α) (cur cur1 : List (BitVec 8))
    (tag : Nat) (wt : WireType) (hnot_le : ¬ cur.length ≤ targetRem)
    (hdk : decodeKey cur = some ((tag, wt), cur1)) :
    genLoopCost mf fc errC targetRem (fuel + 1) st cur =
      errC + fc st tag wt cur1 +
        match mf st tag wt cur1 with
        | none => 0
        | some (st', bs2) => genLoopCost mf fc errC targetRem fuel st' bs2 := by
  rw [genLoopCost]; simp only [hnot_le, ↓reduceIte, hdk]
  cases mf st tag wt cur1 <;> rfl

theorem genDelimitedCost_err_ge (wt : WireType) (st : α) (bs : List (BitVec 8)) :
    errC ≤ genDelimitedCost mf fc errC wt st bs := by
  unfold genDelimitedCost; split
  · cases decodeVarint bs with
    | none => exact Nat.le_refl _
    | some p => dsimp only; split <;> omega
  · exact Nat.le_refl _

end GenLoopCostHelpers

theorem key_tag_eq_of_sub_eq {key : BitVec 64} {tag k : Nat}
    (htag_eq32 : (key.truncate 32 >>> 3).toNat = tag) (hk : k < 2 ^ 32)
    (heq : key.truncate 32 >>> 3 = BitVec.ofNat 32 k) : tag = k := by
  have h := congrArg BitVec.toNat heq
  rw [htag_eq32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hk] at h; exact h

theorem key_tag_ne_of_sub_ne {key : BitVec 64} {tag k : Nat}
    (htag_eq32 : (key.truncate 32 >>> 3).toNat = tag)
    (hne : key.truncate 32 >>> 3 ≠ BitVec.ofNat 32 k) : tag ≠ k := fun h =>
  hne (BitVec.eq_of_toNat_eq (by rw [htag_eq32, h, BitVec.toNat_ofNat]; omega))

theorem bv64_sub_of_le {n : Nat} {subLen : BitVec 64} (hn : n < 2 ^ 64) (hge : subLen.toNat ≤ n) :
    BitVec.ofNat 64 n - subLen = BitVec.ofNat 64 (n - subLen.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, ofNat64_toNat hn]; exact hge),
      ofNat64_toNat hn, ofNat64_toNat (by omega)]

/-! ## 3. `ProtoMergeEnv` Callee Wrappers -/

section MergeEnvWrappers
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] (E : ProtoMergeEnv onExit pl ctx)

theorem u_dealloc_err_ok (t : Nat) (ht : t ≤ 2) (ptr : BitVec 64) (req errP errS : Nat)
    (hpl : ProtocolPlacementCore pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.symAddr rustDeallocSym) ctx
      (freeBlockNoRefundSpec (E.ErrHeap t) E.Block ptr req errP errS E.freeStackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  refine Reaches.mono_pre (by dsimp only [freeBlockNoRefundSpec]; sep_perm :
      _ ⊢ ⌜rb.x0 = ptr ∧ ptr ≠ 0#64⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp E.freeStackNeed ∗
          ptsToUninit ptr req ∗ E.Block ptr req ∗ E.ErrHeap t errP errS))
    (Reaches.pure_left fun ⟨hx0, hne⟩ => ?_)
  refine E.enter_err_no_alloc (srcTier := t) (targetTier := t) (errPIn := errP) (errSIn := errS)
    (errPOut := errP) (errSOut := errS) (Nat.le_refl _) ht (Nat.le_refl _) (Nat.le_refl _)
    (by sep_perm) fun mErr paE saE paFloorE saFloorE hBlk _ _ hf _ hmErr hpaE hsaE hHeap => ?_
  have hcall := rust_dealloc_block_in_runtime_ctx mErr ptr req paE saE hpl.runtime hrt hmErr
  refine Reaches.mono_pre (by dsimp only [freeBlockBudgetSpec]; rw [hBlk, hf, pure_eq_emp ⟨hx0, hne⟩, emp_sepConj]; sep_perm)
    (Reaches.mono_post (fun _ => by
      dsimp only [freeBlockBudgetSpec, freeBlockNoRefundSpec]; rw [hf]
      exact sepConj_mono_right _ (sepExists_mono fun _ => sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (Entails.trans (mErr.Heap_mono (Nat.le_add_right _ _) (Nat.le_refl _))
          (hHeap paE saE hpaE hsaE))))))
      (hcall rb mErr.freeStackNeed hsp (Nat.le_refl _)))

theorem u_drop_vec_mk_err_ok (t : Nat) (ht : t ≤ 2) (hdrPtr : BitVec 64)
    (mks : List ProtoMessageKeyData) (errP errS : Nat)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl) :
    AbiCallOk onExit (pl.atomAddr dropGlueVecMkAtom.id) ctx
      (dropGlueVecMkSpec (E.ErrHeap t) E.Block hdrPtr mks errP errS E.freeStackNeed) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  refine Reaches.mono_pre (by dsimp only [dropGlueVecMkSpec]; sep_perm :
      _ ⊢ ⌜rb.x0 = hdrPtr⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (48 + E.freeStackNeed) ∗
          VecProtoMessageKeyOwn E.Block hdrPtr .full mks ∗ E.ErrHeap t errP errS))
    (Reaches.pure_left fun hx0 => ?_)
  refine E.enter_err_no_alloc (srcTier := t) (targetTier := t) (errPIn := errP) (errSIn := errS)
    (errPOut := errP) (errSOut := errS) (Nat.le_refl _) ht (Nat.le_refl _) (Nat.le_refl _)
    (by sep_perm) fun mErr paE saE paFloorE saFloorE hBlk _ _ hf _ hmErr hpaE hsaE hHeap => ?_
  have hcall := drop_glue_vec_message_key_atom_ok mErr hdrPtr mks paE saE hpl halloc hrt hmErr
  refine Reaches.mono_pre (by dsimp only [dropGlueVecMkSpec]; rw [hBlk, hf, pure_eq_emp hx0, emp_sepConj]; sep_perm)
    (Reaches.mono_post (fun _ => by
      dsimp only [dropGlueVecMkSpec]; rw [hf]
      exact sepConj_mono_right _ (sepExists_mono fun _ => sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ (sepConj_mono_right _ (hHeap paE saE hpaE hsaE))))))
      (hcall rb (48 + mErr.freeStackNeed) hsp (Nat.le_refl _)))

@[expose] def uErrFromSpec (t : Nat) (kindPtr : BitVec 64) (kindBytes : List (BitVec 8)) (pa sa : Nat) : AbiSpec where
  stackNeed := 32 + E.mallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = kindPtr ∧ kindPtr.toNat + 48 ≤ 2 ^ 64 ∧ kindBytes.length = 48 ∧ ProstKindNonOwning kindBytes ∧
      t ≤ 2 ∧ E.err72P ≤ pa ∧ E.err72S ≤ sa⌝ ∗
    ptsTo kindPtr .full kindBytes ∗ E.Heap pa sa
  post := fun _ rb' =>
    ⌜rb'.x0 ≠ 0#64⌝ ∗ ptsTo kindPtr .full kindBytes ∗
    ProstDecodeErrorInnerOwn E.Block rb'.x0 kindBytes 0 [] ∗
    E.ErrHeap t (pa - E.err72P) (sa - E.err72S)

theorem u_err_from_ok (t : Nat) (kindPtr : BitVec 64) (kindBytes : List (BitVec 8)) (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr decodeErrorFromKindSym) ctx (uErrFromSpec E t kindPtr kindBytes pa sa) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  refine Reaches.mono_pre (by dsimp only [uErrFromSpec]; sep_perm :
      _ ⊢ ⌜rb.x0 = kindPtr ∧ kindPtr.toNat + 48 ≤ 2 ^ 64 ∧ kindBytes.length = 48 ∧ ProstKindNonOwning kindBytes ∧
        t ≤ 2 ∧ E.err72P ≤ pa ∧ E.err72S ≤ sa⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (32 + E.mallocStackNeed) ∗
          ptsTo kindPtr .full kindBytes ∗ E.Heap pa sa))
    (Reaches.pure_left fun ⟨hx0, h48b, h48, _hkb, ht2, hpa, hsa⟩ => ?_)
  refine E.enter_err72_from_heap (paCur := pa) (saCur := sa) (targetTier := t)
    (errPOut := pa - E.err72P) (errSOut := sa - E.err72S)
    ht2 (by omega) (by omega) (by sep_perm)
    fun mErr paE saE paFloorE saFloorE hBlk hm _ _ hext _ hpaE hsaE hHeap => ?_
  have hcall := hext.prost_err_from_ok kindPtr .full kindBytes paE saE
  refine Reaches.mono_pre (by dsimp only [prostDecodeErrorFromCallSpec]; rw [hm, pure_eq_emp ⟨hx0, h48b, h48, by omega, by omega⟩, emp_sepConj]; sep_perm)
    (Reaches.mono_post (fun _ => by
      dsimp only [uErrFromSpec, prostDecodeErrorFromCallSpec]; rw [hBlk, hm]
      refine sepConj_mono_right _ (sepExists_mono fun rb' => sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_right _ ?_)))
      sep_rw [inner_peek_nz E.Block rb'.x0 kindBytes,
        hHeap (paE - mallocPhysCost 72) (saE - mallocSlotsCost 72) (by omega) (by omega)]
      sep_perm)
      (hcall rb (32 + mErr.mallocStackNeed) hsp (Nat.le_refl _)))

@[expose] def uErrPushSpec (tSrc tDst : Nat) (selfPtr boxPtr : BitVec 64) (kindBytes : List (BitVec 8))
    (cap : Nat) (es : List ProstStackEntry) (entry : ProstStackEntry) (errPIn errSIn : Nat) : AbiSpec where
  stackNeed := 176 + Nat.max E.mallocStackNeed E.reallocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1 = entry.msgPtr ∧ rb.x2 = entry.msgLen ∧
      rb.x3 = entry.fieldPtr ∧ rb.x4 = entry.fieldLen ∧ tDst ≤ 2 ∧
      ((cap = 0 ∧ es = [] ∧ tSrc < tDst ∧ E.errPushP ≤ errPIn ∧ E.errPushS ≤ errSIn) ∨
       (cap = 4 ∧ es.length < 4 ∧ tSrc ≤ tDst))⌝ ∗
    ptsToU64 selfPtr .full boxPtr ∗ ProstDecodeErrorInnerOwn E.Block boxPtr kindBytes cap es ∗
    E.ErrHeap tSrc errPIn errSIn
  post := fun _ _ =>
    ptsToU64 selfPtr .full boxPtr ∗
    ProstDecodeErrorInnerOwn E.Block boxPtr kindBytes 4 (es ++ [entry]) ∗
    E.ErrHeap tDst (if cap = 0 then errPIn - E.errPushP else errPIn)
      (if cap = 0 then errSIn - E.errPushS else errSIn)

theorem u_err_push_ok (tSrc tDst : Nat) (selfPtr boxPtr : BitVec 64) (kindBytes : List (BitVec 8))
    (cap : Nat) (es : List ProstStackEntry) (entry : ProstStackEntry) (errPIn errSIn : Nat) :
    AbiCallOk onExit (pl.symAddr decodeErrorPushSym) ctx
      (uErrPushSpec E tSrc tDst selfPtr boxPtr kindBytes cap es entry errPIn errSIn) := by
  apply AbiCallOk.of_exact_stack; intro rb hsp
  refine Reaches.mono_pre (by dsimp only [uErrPushSpec]; sep_perm :
      _ ⊢ ⌜rb.x0 = selfPtr ∧ rb.x1 = entry.msgPtr ∧ rb.x2 = entry.msgLen ∧
        rb.x3 = entry.fieldPtr ∧ rb.x4 = entry.fieldLen ∧ tDst ≤ 2 ∧
        ((cap = 0 ∧ es = [] ∧ tSrc < tDst ∧ E.errPushP ≤ errPIn ∧ E.errPushS ≤ errSIn) ∨
         (cap = 4 ∧ es.length < 4 ∧ tSrc ≤ tDst))⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp (176 + Nat.max E.mallocStackNeed E.reallocStackNeed) ∗
          ptsToU64 selfPtr .full boxPtr ∗ ProstDecodeErrorInnerOwn E.Block boxPtr kindBytes cap es ∗
          E.ErrHeap tSrc errPIn errSIn))
    (Reaches.pure_left fun ⟨hx0, hx1, hx2, hx3, hx4, htDst, hcase⟩ => ?_)
  rcases hcase with ⟨rfl, rfl, hltT, hpa, hsa⟩ | ⟨rfl, hlt, hleT⟩
  · refine E.enter_err_from_tier (srcTier := tSrc) (targetTier := tDst) (errPIn := errPIn) (errSIn := errSIn)
      (errPOut := errPIn - E.errPushP) (errSOut := errSIn - E.errPushS) hltT htDst (by omega) (by omega)
      (by sep_perm) fun mErr paE saE paFloorE saFloorE hBlk hm hr _ hext _ hpaE hsaE hHeap => ?_
    have h128 : 32 * Nat.max 4 (2 * 0) = 128 := by decide
    have hbud : ProstPushBudgetOk 0 0 paE saE := by
      dsimp only [ProstPushBudgetOk, DefsSpecsWire.ProstGrowBudgetOk, prostRawVecGrowOneCap]
      rw [h128]; exact ⟨by decide, by omega, by omega⟩
    refine Reaches.mono_pre (by dsimp only [prostDecodeErrorPushCallSpec]; rw [hBlk, hm, hr, pure_eq_emp ⟨hx0, hx1, hx2, hx3, hx4, hbud⟩, emp_sepConj]; sep_perm)
      (Reaches.mono_post (fun _ => by
        dsimp only [uErrPushSpec, prostDecodeErrorPushCallSpec, prostPushCapAfter, prostPushPhysAfter,
          prostPushSlotsAfter, prostGrowPhysAfter, prostGrowSlotsAfter, prostRawVecGrowOneCap]
        rw [hBlk, hm, hr]; simp only [↓reduceIte, List.length_nil, h128, Nat.lt_irrefl]
        exact sepConj_mono_right _ (sepExists_mono fun _ => sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hHeap _ _ (by omega) (by omega))))))))
        (hext.prost_err_push_ok selfPtr .full boxPtr kindBytes 0 [] entry paE saE rb (176 + Nat.max mErr.mallocStackNeed mErr.reallocStackNeed) hsp (Nat.le_refl _)))
  · refine E.enter_err_no_alloc (srcTier := tSrc) (targetTier := tDst) (errPIn := errPIn) (errSIn := errSIn)
      (errPOut := errPIn) (errSOut := errSIn) hleT htDst (Nat.le_refl _) (Nat.le_refl _)
      (by sep_perm) fun mErr paE saE paFloorE saFloorE hBlk hm hr _ hext _ hpaE hsaE hHeap => ?_
    have hbud : ProstPushBudgetOk 4 es.length paE saE := by dsimp only [ProstPushBudgetOk]; simp [hlt]
    refine Reaches.mono_pre (by dsimp only [prostDecodeErrorPushCallSpec]; rw [hBlk, hm, hr, pure_eq_emp ⟨hx0, hx1, hx2, hx3, hx4, hbud⟩, emp_sepConj]; sep_perm)
      (Reaches.mono_post (fun _ => by
        dsimp only [uErrPushSpec, prostDecodeErrorPushCallSpec, prostPushCapAfter, prostPushPhysAfter, prostPushSlotsAfter]
        rw [hBlk, hm, hr]; simp only [hlt, ↓reduceIte, show ¬((4 : Nat) = 0) by decide]
        exact sepConj_mono_right _ (sepExists_mono fun _ => sepConj_mono_right _ (sepConj_mono_right _
          (sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ (hHeap paE saE hpaE hsaE)))))))
        (hext.prost_err_push_ok selfPtr .full boxPtr kindBytes 4 es entry paE saE rb (176 + Nat.max mErr.mallocStackNeed mErr.reallocStackNeed) hsp (Nat.le_refl _)))

end MergeEnvWrappers

/-! ## 4. Shared V2 Exit, Error Cascade & Tail-Call Blocks -/

section Exits
variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
  (c : SSCtx onExit pl ctx)

theorem ss_b105_ok (sd' : ProtoSessionData) (bs' : List (BitVec 8)) (paCur saCur : Nat)
    (hres : c.res = some (sd', bs')) (hpa : c.physOut ≤ paCur) (hsa : c.slotsOut ≤ saCur) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ SessionStructureOwn c.E.Block c.selfPtr .full sd' ∗
      c.cur bs' ∗
      ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
      c.wp 105 [.i64 0#64] := by
  iStart as [#hctx [hab [hsd [hcur [hdata hheap]]]]]
  wp_ret_raw
  dsimp only [ssPost, ssTailPost, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, List.map,
    CallSpec.a64, CallSpec.listGetD, AbiVal.as64]; rw [hres]; dsimp only
  iSplitR [hab]
  · iSplitL []; · iPureIntro; exact rfl
    iSplitL [hsd]; · iExact hsd
    iSplitL [hcur]; · iExact hcur
    iSplitL [hdata]; · iExact hdata
    iApply (c.E.Heap_mono hpa hsa); iExact hheap
  · iExact hab

theorem ss_b142_ok (sd' : ProtoSessionData) (bs' : List (BitVec 8)) (paCur saCur : Nat)
    (hres : c.res = some (sd', bs')) (hpa : c.physOut ≤ paCur) (hsa : c.slotsOut ≤ saCur) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ SessionStructureOwn c.E.Block c.selfPtr .full sd' ∗
      c.cur bs' ∗
      ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
      c.wp 142 [] := by
  iStart as [#hctx [hab [hsd [hcur [hdata hheap]]]]]
  wp_steps; wp_jump
  iApply (ss_b105_ok c sd' bs' paCur saCur hres hpa hsa)
  iFrame!

theorem ss_b105_err (t : Nat) (errPtr : BitVec 64) (sdErr : ProtoSessionData) (errP errS : Nat)
    (hres : c.res = none) (ht : t ≤ 2) (hpa : c.physOut ≤ errP) (hsa : c.slotsOut ≤ errS) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ c.errRest sdErr ∗
      ProstDecodeErrLeOwn c.E.Block 3 errPtr ∗ c.E.ErrHeap t errP errS) ⊢
      c.wp 105 [.i64 errPtr] := by
  dsimp only [SSCtx.errRest]
  iStart as [#hctx [hab [[hsd [hbuf [hsl hdata]]] [herr hheap]]]]
  wp_ret_raw
  dsimp only [ssPost, ssTailPost, VDec.V2.abiValsOfVals, VDec.V2.abiValOfVal, List.map,
    CallSpec.a64, CallSpec.listGetD, AbiVal.as64]; rw [hres]; dsimp only
  iSplitR [hab]
  · iExists sdErr; iSplitL [hsd]; · iExact hsd
    iSplitL [hbuf]; · iExact hbuf
    iSplitL [hsl]; · iExact hsl
    iSplitL [hdata]; · iExact hdata
    iSplitL [herr]; · iExact herr
    iApply (c.E.ErrHeap_mono ht hpa hsa); iExact hheap
  · iExact hab

theorem ss_b104_err_inner (t cap : Nat) (errPtr mPtr mLen fPtr fLen : BitVec 64)
    (sd : ProtoSessionData) (kindBytes : List (BitVec 8)) (es : List ProstStackEntry) (errP errS : Nat)
    (hres : c.res = none) (hno : ProstKindNonOwning kindBytes)
    (hcase : (cap = 0 ∧ es = [] ∧ t < 2 ∧ c.physOut + c.E.errPushP ≤ errP ∧ c.slotsOut + c.E.errPushS ≤ errS) ∨
             (cap = 4 ∧ es.length ≤ 2 ∧ t ≤ 2 ∧ c.physOut ≤ errP ∧ c.slotsOut ≤ errS)) :
    (□ ctx ∗ ptsToU64 (c.ab 0) .full errPtr ∗ ptsToUninit (c.ab 0 + 8#64) 144 ∗ c.errRest sd ∗
      ProstDecodeErrorInnerOwn c.E.Block errPtr kindBytes cap es ∗ c.E.ErrHeap t errP errS) ⊢
      c.wp 104 [.i64 mPtr, .i64 mLen, .i64 fPtr, .i64 fLen] := by
  let ent : ProstStackEntry := ⟨mPtr, mLen, fPtr, fLen⟩
  have hpre : (cap = 0 ∧ es = [] ∧ t < 2 ∧ c.E.errPushP ≤ errP ∧ c.E.errPushS ≤ errS) ∨
      (cap = 4 ∧ es.length < 4 ∧ t ≤ 2) := by
    rcases hcase with ⟨h1, h2, h3, h4, h5⟩ | ⟨h1, h2, h3, _, _⟩
    · exact Or.inl ⟨h1, h2, h3, by omega, by omega⟩
    · exact Or.inr ⟨h1, by omega, h3⟩
  have hstk : 176 + Nat.max c.E.mallocStackNeed c.E.reallocStackNeed ≤ c.E.ssSubStack c.depth :=
    Nat.le_trans (c.E.chainSubStack_bounds c.depth c.hd2).2.2.2.2.2.2.2.2.2.1 c.stack_bounds.1
  iStart as [#hctx [hab0 [hab8 [hrest [hinn hheap]]]]]
  wp_steps
  v2_call_ss c 2 g5 g0 (uErrPushSpec c.E t 2 (c.ab 0) errPtr kindBytes cap es ent errP errS)
    (u_err_push_ok c.E t 2 (c.ab 0) errPtr kindBytes cap es ent errP errS) stack (dsimp [uErrPushSpec]; exact hstk)
  iSplitR [hab8 hrest]
  · dsimp only [uErrPushSpec]; iSplitL []; · iPureIntro; exact ⟨rfl, rfl, rfl, rfl, rfl, by decide, hpre⟩
    iFrame!
  iIntros hpost
  dsimp only [uErrPushSpec, ptsToU64]
  iDestruct hpost as [hab0 [hinn hheap]]
  wp_steps; wp_jump
  iMod (ptsTo_forget_u64 (c.ab 0) errPtr) with [hab0] as hab0
  iDestruct (Entails.of_eq (uninit152_split_8_144 (c.ab 0)).symm) with [hab0 hab8] as hab
  have hcap4 : prostPushCapAfter cap es.length = 4 := by
    rcases hcase with ⟨rfl, rfl, _⟩ | ⟨rfl, hle, _⟩
    · decide
    · dsimp only [prostPushCapAfter]; simp [show es.length < 4 by omega]
  have hle2 : es.length ≤ 2 := by rcases hcase with ⟨_, rfl, _⟩ | ⟨_, hle, _⟩ <;> simp_all
  have hle_after := prostDecodeErrLe_after_push c.E.Block 3 errPtr kindBytes cap es ent hno (by omega) hcap4
  rw [hcap4] at hle_after
  iDestruct (hle_after) with [hinn] as herr
  have hpa' : c.physOut ≤ (if cap = 0 then errP - c.E.errPushP else errP) := by
    rcases hcase with ⟨rfl, _, _, h4, _⟩ | ⟨rfl, _, _, h4, _⟩ <;> (simp; try omega)
  have hsa' : c.slotsOut ≤ (if cap = 0 then errS - c.E.errPushS else errS) := by
    rcases hcase with ⟨rfl, _, _, _, h5⟩ | ⟨rfl, _, _, _, h5⟩ <;> (simp; try omega)
  iApply (ss_b105_err c 2 errPtr sd _ _ hres (Nat.le_refl _) hpa' hsa')
  iFrame!

theorem ss_b104_err_le2 (t : Nat) (errPtr mPtr mLen fPtr fLen : BitVec 64)
    (sd : ProtoSessionData) (errP errS : Nat) (hres : c.res = none) (ht : t < 2)
    (hpa : c.physOut + c.E.errPushP ≤ errP) (hsa : c.slotsOut + c.E.errPushS ≤ errS) :
    (□ ctx ∗ ptsToU64 (c.ab 0) .full errPtr ∗ ptsToUninit (c.ab 0 + 8#64) 144 ∗ c.errRest sd ∗
      ProstDecodeErrLeOwn c.E.Block 2 errPtr ∗ c.E.ErrHeap t errP errS) ⊢
      c.wp 104 [.i64 mPtr, .i64 mLen, .i64 fPtr, .i64 fLen] := by
  iStart as [#hctx [hab0 [hab8 [hrest [herr hheap]]]]]
  dsimp only [ProstDecodeErrLeOwn]
  iDestruct herr as ⟨%kindBytes, %cap, %es, %hpure, hinn⟩
  obtain ⟨hno, hle2, hc0, hc4⟩ := hpure
  cases es with
  | nil =>
    have hc := hc0 rfl; subst hc
    iApply (ss_b104_err_inner c t 0 errPtr mPtr mLen fPtr fLen sd kindBytes [] errP errS hres hno
      (Or.inl ⟨rfl, rfl, ht, hpa, hsa⟩)); iFrame!
  | cons e es' =>
    have hc := hc4 (by simp); subst hc
    iApply (ss_b104_err_inner c t 4 errPtr mPtr mLen fPtr fLen sd kindBytes (e :: es') errP errS hres hno
      (Or.inr ⟨rfl, hle2, by omega, by omega, by omega⟩)); iFrame!

theorem ss_b104_err_err0 (t : Nat) (errPtr mPtr mLen fPtr fLen : BitVec 64)
    (sd : ProtoSessionData) (errP errS : Nat) (hres : c.res = none) (ht : t < 2)
    (hpa : c.physOut + c.E.errPushP ≤ errP) (hsa : c.slotsOut + c.E.errPushS ≤ errS) :
    (□ ctx ∗ ptsToU64 (c.ab 0) .full errPtr ∗ ptsToUninit (c.ab 0 + 8#64) 144 ∗ c.errRest sd ∗
      ProstDecodeErr0Own c.E.Block errPtr ∗ c.E.ErrHeap t errP errS) ⊢
      c.wp 104 [.i64 mPtr, .i64 mLen, .i64 fPtr, .i64 fLen] := by
  iStart as [#hctx [hab0 [hab8 [hrest [herr0 hheap]]]]]
  iDestruct (prostDecodeErrLe_of_err0 c.E.Block 2 errPtr) with [herr0] as herr
  iApply (ss_b104_err_le2 c t errPtr mPtr mLen fPtr fLen sd errP errS hres ht hpa hsa); iFrame!

set_option hygiene false in
local macro "ss_err_from_body" nextLe2:ident : tactic => `(tactic| (
  have ⟨hep, hes⟩ := c.E.err_sum_eq
  have h48b := c.ab0_off_bound 0 48 (by decide)
  rw [BitVec.add_zero] at h48b
  have hstk : 32 + c.E.mallocStackNeed ≤ c.E.ssSubStack c.depth :=
    Nat.le_trans (c.E.chainSubStack_bounds c.depth c.hd2).2.2.2.2.2.2.2.2.1 c.stack_bounds.1
  iStart as [#hctx [hkb [hab48 [hrest hheap]]]]
  wp_steps
  v2_call_ss c 4 g1 g1 (uErrFromSpec c.E 0 (c.ab 0) kindBytes paCur saCur)
    (u_err_from_ok c.E 0 (c.ab 0) kindBytes paCur saCur) stack (dsimp [uErrFromSpec]; exact hstk)
  iSplitR [hab48 hrest]
  · dsimp only [uErrFromSpec]
    iSplitL []; · iPureIntro; exact ⟨rfl, h48b, h48, hno, by decide, by omega, by omega⟩
    iFrame!
  iIntros %errPtr hpost
  dsimp only [uErrFromSpec]
  iDestruct hpost as [%_hnz [hkb [hinn hheap]]]
  wp_steps; wp_jump
  iMod (ptsTo_forget_bytes (c.ab 0) kindBytes 48 h48) with [hkb] as hab48'
  iDestruct (Entails.of_eq (uninit152_split_48_104 (c.ab 0)).symm) with [hab48' hab48] as hab
  iDestruct (prostDecodeErrLe_of_inner0 c.E.Block 2 errPtr kindBytes hno) with [hinn] as herr
  iApply ($nextLe2 c 0 errPtr sd (paCur - c.E.err72P) (saCur - c.E.err72S)
    hres (by decide) (by omega) (by omega))
  iFrame!))

set_option hygiene false in
local macro "ss_err_word_body" nextFrom:ident : tactic => `(tactic| (
  iStart as [#hctx [hab [hrest hheap]]]
  iDestruct (Entails.of_eq (uninit152_split_48_104 (c.ab 0))) with [hab] as [hab48 hab104]
  iDestruct (Entails.of_eq (ptsToUninit_add (addr := c.ab 0) (m := 8) (n := 40) (by decide)))
    with [hab48] as [hab8 hab40]
  iMaterialize hab40 as ⟨%pad, %hpad, hpadM⟩
  wp_steps; wp_jump
  iDestruct (Entails.of_eq (ptsTo_join_word_pad40 (c.ab 0) kw pad hpad)) with [hab8 hpadM] as hkb
  iApply ($nextFrom c sd (leBytes64 kw ++ pad) paCur saCur hres (by simp [hpad]) (hno pad hpad) hpa hsa)
  iFrame!))

set_option hygiene false in
local macro "ss_err_pair_b2" le2:ident cap4:ident blk:num : command => `(
  theorem $le2 (t : Nat) (errPtr mPtr fPtr : BitVec 64)
      (sd : ProtoSessionData) (errP errS : Nat) (hres : c.res = none) (ht : t < 2)
      (hpa : c.physOut + c.E.errPushP ≤ errP) (hsa : c.slotsOut + c.E.errPushS ≤ errS) :
      (□ ctx ∗ ptsToU64 (c.ab 0) .full errPtr ∗ ptsToUninit (c.ab 0 + 8#64) 144 ∗ c.errRest sd ∗
        ProstDecodeErrLeOwn c.E.Block 2 errPtr ∗ c.E.ErrHeap t errP errS) ⊢
        c.wp $blk [.i64 mPtr, .i64 fPtr] := by
    iStart as [#hctx [hab0 [hab8 [hrest [herr hheap]]]]]
    wp_steps; wp_jump
    iApply (ss_b104_err_le2 c t errPtr mPtr _ fPtr _ sd errP errS hres ht hpa hsa); iFrame!
  theorem $cap4 (t : Nat) (errPtr mPtr fPtr : BitVec 64)
      (sd : ProtoSessionData) (kindBytes : List (BitVec 8)) (es : List ProstStackEntry) (errP errS : Nat)
      (hres : c.res = none) (hno : ProstKindNonOwning kindBytes) (hle2 : es.length ≤ 2) (ht : t ≤ 2)
      (hpa : c.physOut ≤ errP) (hsa : c.slotsOut ≤ errS) :
      (□ ctx ∗ ptsToU64 (c.ab 0) .full errPtr ∗ ptsToUninit (c.ab 0 + 8#64) 144 ∗ c.errRest sd ∗
        ProstDecodeErrorInnerOwn c.E.Block errPtr kindBytes 4 es ∗ c.E.ErrHeap t errP errS) ⊢
        c.wp $blk [.i64 mPtr, .i64 fPtr] := by
    iStart as [#hctx [hab0 [hab8 [hrest [hinn hheap]]]]]
    wp_steps; wp_jump
    iApply (ss_b104_err_inner c t 4 errPtr mPtr _ fPtr _ sd kindBytes es errP errS hres hno
      (Or.inr ⟨rfl, hle2, ht, hpa, hsa⟩)); iFrame!)

set_option hygiene false in
local macro "ss_err_pair_b1" le2:ident cap4:ident blk:num nextLe2:ident nextCap4:ident : command => `(
  theorem $le2 (t : Nat) (errPtr : BitVec 64) (sd : ProtoSessionData) (errP errS : Nat)
      (hres : c.res = none) (ht : t < 2) (hpa : c.physOut + c.E.errPushP ≤ errP) (hsa : c.slotsOut + c.E.errPushS ≤ errS) :
      (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ c.errRest sd ∗
        ProstDecodeErrLeOwn c.E.Block 2 errPtr ∗ c.E.ErrHeap t errP errS) ⊢ c.wp $blk [.i64 errPtr] := by
    iStart as [#hctx [hab [hrest [herr hheap]]]]
    iDestruct (Entails.of_eq (uninit152_split_8_144 (c.ab 0))) with [hab] as [hab0 hab8]
    wp_steps; wp_jump
    iApply ($nextLe2 c t errPtr _ _ sd errP errS hres ht hpa hsa); iFrame!
  theorem $cap4 (t : Nat) (errPtr : BitVec 64) (sd : ProtoSessionData)
      (kindBytes : List (BitVec 8)) (es : List ProstStackEntry) (errP errS : Nat)
      (hres : c.res = none) (hno : ProstKindNonOwning kindBytes) (hle2 : es.length ≤ 2) (ht : t ≤ 2)
      (hpa : c.physOut ≤ errP) (hsa : c.slotsOut ≤ errS) :
      (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ c.errRest sd ∗
        ProstDecodeErrorInnerOwn c.E.Block errPtr kindBytes 4 es ∗ c.E.ErrHeap t errP errS) ⊢ c.wp $blk [.i64 errPtr] := by
    iStart as [#hctx [hab [hrest [hinn hheap]]]]
    iDestruct (Entails.of_eq (uninit152_split_8_144 (c.ab 0))) with [hab] as [hab0 hab8]
    wp_steps; wp_jump
    iApply ($nextCap4 c t errPtr _ _ sd kindBytes es errP errS hres hno hle2 ht hpa hsa); iFrame!)

set_option hygiene false in
local macro "ss_err_fw_pair" fromN:ident wordN:ident bFrom:num bWord:num nextLe2:ident : command => `(
  theorem $fromN (sd : ProtoSessionData) (kindBytes : List (BitVec 8)) (paCur saCur : Nat)
      (hres : c.res = none) (h48 : kindBytes.length = 48) (hno : ProstKindNonOwning kindBytes)
      (hpa : c.physOut + c.E.errP ≤ paCur) (hsa : c.slotsOut + c.E.errS ≤ saCur) :
      (□ ctx ∗ ptsTo (c.ab 0) .full kindBytes ∗ ptsToUninit (c.ab 0 + 48#64) 104 ∗
        c.errRest sd ∗ c.E.Heap paCur saCur) ⊢ c.wp $bFrom [] := by
    ss_err_from_body $nextLe2
  theorem $wordN (kw : BitVec 64) (sd : ProtoSessionData) (paCur saCur : Nat)
      (hres : c.res = none)
      (hno : ∀ pad : List (BitVec 8), pad.length = 40 → ProstKindNonOwning (leBytes64 kw ++ pad))
      (hpa : c.physOut + c.E.errP ≤ paCur) (hsa : c.slotsOut + c.E.errS ≤ saCur) :
      (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ c.errRest sd ∗ c.E.Heap paCur saCur) ⊢ c.wp $bWord [.i64 kw] := by
    ss_err_word_body $fromN)

ss_err_pair_b2 ss_b103_err_le2 ss_b103_err_cap4 103
ss_err_pair_b2 ss_b72_err_le2 ss_b72_err_cap4 72
ss_err_pair_b1 ss_b71_err_le2 ss_b71_err_cap4 71 ss_b72_err_le2 ss_b72_err_cap4
ss_err_fw_pair ss_b70_err ss_b69_err 70 69 ss_b71_err_le2
ss_err_pair_b1 ss_b102_err_le2 ss_b102_err_cap4 102 ss_b103_err_le2 ss_b103_err_cap4
ss_err_fw_pair ss_b101_err ss_b100_err 101 100 ss_b102_err_le2

theorem ss_b23_tail_skip (tag : Nat) (wt : WireType) (x1 x2 x4 : BitVec 64)
    (sd : ProtoSessionData) (paCur saCur : Nat)
    (hx1 : x1.truncate 32 = BitVec.ofNat 32 tag) (hx2 : x2.truncate 8 = BitVec.ofNat 8 wt.toNat)
    (hx4 : x4.truncate 32 = BitVec.ofNat 32 c.depth)
    (htag29 : tag < 2 ^ 29) (hd32 : c.depth < 2 ^ 32)
    (hbs_cap : c.bs.length ≤ PROTO_LEN_CAP) (hbnd : c.dataPtr.toNat + c.bs.length ≤ 2 ^ 64)
    (hpa_e : c.E.errP ≤ paCur) (hsa_e : c.E.errS ≤ saCur)
    (hres : c.res = (skipUnknownAt c.depth tag wt c.bs).map fun r' => (sd, r'))
    (hpa_out : c.physOut ≤ paCur - c.E.errP) (hsa_out : c.slotsOut ≤ saCur - c.E.errS) :
    (□ ctx ∗ ptsToUninit (c.ab 0) 152 ∗ SessionStructureOwn c.E.Block c.selfPtr .full sd ∗
      ProstBufCursorOwn c.bufPtrPtr c.slicePtr c.dataPtr c.bs ∗
      ptsTo c.dataPtr c.dq c.bs ∗ c.E.Heap paCur saCur) ⊢
      c.wp 23 [.i64 x2, .i64 c.bufPtrPtr, .i64 x4, .i64 x1] := by
  have ⟨hep, hes⟩ := c.E.err_sum_eq
  let skAbi := uSubSkipFieldSpec c.E.Heap c.E.Block c.E.ErrHeap c.E.mallocStackNeed c.E.errP c.E.errS
    c.E.err72P c.E.err72S wt tag c.depth c.bufPtrPtr c.slicePtr c.dataPtr c.dq c.bs c.bs paCur saCur
  let skSpec := CallSpec.ofAbiSpec { argLocs := g4, retLocs := g1, stackNeed := skAbi.stackNeed } skAbi
  have hfn : ctx ⊢ FnSpecAt onExit (ssTarget pl 6) skSpec :=
    fnSpecAt_of_abiCallOk_ofAbiSpec (onExit := onExit)
      { argLocs := g4, retLocs := g1, stackNeed := skAbi.stackNeed }
      (c.E.sub_skip_field_ok wt tag c.depth c.bufPtrPtr c.slicePtr c.dataPtr c.dq c.bs c.bs paCur saCur)
  dsimp only [ssTarget, v2Target, sessionStructMergeFieldMachCFG] at hfn
  have hchk := checkTailCall_ss pl (mcs := c.E.ssSubStack c.depth) (sym := 6) (st := skAbi.stackNeed)
    (aLocs := g4) (rLocs := g1) (by decide) (by dsimp [skAbi, uSubSkipFieldSpec]; exact c.stack_bounds.2.2.1)
  iStart as [#hctx [hab [hsd [hcur [hdata hheap]]]]]
  iDestruct (hfn) with [#hctx] as #hsk
  wp_steps
  refine AtomSep.IPM.EnvsEntails.conseq_goal (L := VDec.V2.arm64V2Arch.logic)
    (VDec.V2.wpTermG_tailCall (A := VDec.V2.arm64V2Arch) skSpec hchk) ?_
  dsimp only [VDec.V2.arm64V2Arch, sessionStructMergeFieldIR, VDec.IR.IRFn.allocas,
    VDec.IR.allocasUninit, skSpec, CallSpec.ofAbiSpec, g4, g1, CallSig.regsOfVals, RegLoc.write,
    AbiVal.as64, AtomSep.ABI.V2.writeGpr8, VDec.V2.abiValsOfVals, VDec.IR.envGetList,
    VDec.IR.envGet, List.getD]
  rw [show c.cfg.symAddr 6 = pl.atomAddr
      LibsignalBinary.Generated.Protocol.rINvNtCslxaXlBbp2xk_5prost8encoding10skip_fieldQRShECsaH01afIOROt_18libsignal_protocolAtomId from by
    dsimp only [SSCtx.cfg, ssCfg, v2Cfg, VDec.V2.CallCfg.ofFn, VDec.V2.symAddrOfSigs, sessionStructMergeFieldMachCFG]
    exact BitVec.add_zero _]
  iSplitL []; · iExact #hsk
  iSplitR [hab hsd]
  · dsimp only [skAbi, uSubSkipFieldSpec]
    have hcur0 : c.dataPtr + BitVec.ofNat 64 (c.bs.length - c.bs.length) = c.dataPtr := by simp
    rw [hcur0]
    iSplitL []
    · iPureIntro
      exact ⟨bv_zext32_trunc8 x2 hx2, hx1, rfl, bv_zext32_trunc32 x4 hx4, htag29, hd32,
        Nat.le_refl _, by simp, hbs_cap, hbnd, hpa_e, hsa_e⟩
    iSplitL [hcur]; · iExact hcur
    iSplitL [hdata]; · iExact hdata
    iExact hheap
  iSplitL [hab]
  · iSplitL [hab]; · iExact hab
    iPureIntro
  iIntros %rv hpost
  dsimp only [ssTailPost, skAbi, uSubSkipFieldSpec]
  have hx0 : (CallSig.regsOfVals g1 (VDec.V2.abiValsOfVals rv)).x0 =
      CallSpec.a64 (VDec.V2.abiValsOfVals rv) 0 := by
    cases VDec.V2.abiValsOfVals rv <;> rfl
  rw [hx0, hres]
  cases hsk : skipUnknownAt c.depth tag wt c.bs with
  | some bs' =>
    simp only [Option.map]
    iDestruct hpost as [%hp [hcur [hdata hheap]]]
    obtain ⟨hr0, _, _⟩ := hp
    iModIntro
    iSplitL []; · iPureIntro; exact hr0
    iSplitL [hsd]; · iExact hsd
    iSplitL [hcur]; · iExact hcur
    iSplitL [hdata]; · iExact hdata
    iApply (c.E.Heap_mono (pa := paCur) (sa := saCur) (by omega) (by omega)); iExact hheap
  | none =>
    simp only [Option.map]
    iDestruct hpost as [%_hnz [hbuf [hsl [hdata [herr0 hheap]]]]]
    iModIntro
    iExists sd
    iSplitL [hsd]; · iExact hsd
    iSplitL [hbuf]; · iExact hbuf
    iSplitL [hsl]; · iExact hsl
    iSplitL [hdata]; · iExact hdata
    iSplitL [herr0]; · iApply (prostDecodeErrLe_of_err0 c.E.Block 3 _); iExact herr0
    iApply (c.E.ErrHeap_mono (t1 := 0) (p1 := paCur - c.E.err72P) (s1 := saCur - c.E.err72S)
      (by decide) (by omega) (by omega)); iExact hheap

end Exits

/-! ## 5. Shared Submessage Proof Macros (Used by `SessionMerge4VDecPkb` & `SessionMerge4VDecPpk`) -/

set_option hygiene false in
macro "ss_sub_err_push" ent:term:max hres:ident packTac:tactic nextCap4:ident sdUpd:term:max : tactic => `(tactic| (
  have hstk : 176 + Nat.max c.E.mallocStackNeed c.E.reallocStackNeed ≤ c.E.ssSubStack c.depth :=
    Nat.le_trans (c.E.chainSubStack_bounds c.depth c.hd2).2.2.2.2.2.2.2.2.2.1 c.stack_bounds.1
  iStart as [#hctx [hab0 [hab8 [hsub [hbuf [hsl [hdata [herr0 hheap]]]]]]]]
  dsimp only [ProstDecodeErr0Own]
  iDestruct herr0 as ⟨%kindBytes, %hno, hinn⟩
  wp_steps
  v2_call_ss c 2 g5 g0 (uErrPushSpec c.E 0 1 (c.ab 0) errPtr kindBytes 0 [] $ent errP0 errS0)
    (u_err_push_ok c.E 0 1 (c.ab 0) errPtr kindBytes 0 [] $ent errP0 errS0) stack (dsimp [uErrPushSpec]; exact hstk)
  iSplitL [hab0 hinn hheap]
  · dsimp only [uErrPushSpec]
    iSplitL []; · iPureIntro; exact ⟨rfl, rfl, rfl, rfl, rfl, by decide, Or.inl ⟨rfl, rfl, by decide, by omega, by omega⟩⟩
    iFrame!
  dsimp only [uErrPushSpec]
  iIntros [hab0 [hinn hheap]]
  dsimp only [ptsToU64]
  wp_steps; wp_jump
  iMod (ptsTo_forget_u64 (c.ab 0) errPtr) with [hab0] as hab0
  iDestruct (Entails.of_eq (uninit152_split_8_144 (c.ab 0)).symm) with [hab0 hab8] as hab
  $packTac:tactic
  iApply ($nextCap4 c 1 errPtr $sdUpd kindBytes [$ent]
    (errP0 - c.E.errPushP) (errS0 - c.E.errPushS) $hres hno (by simp) (by decide) (by omega) (by omega))
  dsimp only [SSCtx.errRest]; iFrame!))

set_option hygiene false in
macro "ss_sub_field_call" sym:num specHead:ident specFn:term:max uSpec:ident okCall:term:max fldHyp:ident
    hstk:term:max hpure:term:max mergeFn:term:max errBody:tactic okBody:tactic : tactic => `(tactic| (
  wp_steps
  v2_call_ss c $sym g3 g1 $specFn $okCall stack (dsimp [$specHead:term, $uSpec:term]; exact $hstk)
  iSplitL [$fldHyp hcur hdata hheap]
  · dsimp only [$specHead:term, $uSpec:term]; iSplitL []; · iPureIntro; exact $hpure
    iFrame!
  iIntros %r0 hpost
  dsimp only [$specHead:term, $uSpec:term]
  rcases hm : $mergeFn wt cur1 with _ | ⟨vNew, cur2⟩
  · dsimp only
    iDestruct hpost as [hfv [hbuf [hsl [hdata [herr0 hheap]]]]]
    iDestruct (err0_peek_nz c.E.Block r0) with [herr0] as [%hnz herr0]
    wp_steps; wp_branch hz <;> solve | (exfalso; exact hnz (by simpa using hz)) | $errBody:tactic
  · dsimp only
    iDestruct hpost as [%hp [hfv [hcur [hdata hheap]]]]
    obtain ⟨hr0, hcur2_le, hcur2_drop⟩ := hp; subst hr0
    wp_steps; wp_branch hz <;> solve | (exfalso; simp at hz) | $okBody:tactic))

set_option hygiene false in
macro "ss_sub_scalar_call" sym:num specFn:ident uSpec:ident okM:ident fldHyp:ident fldAddr:term:max fldVal:term:max
    mergeFn:ident errBody:tactic okBody:tactic : tactic => `(tactic| (
  have hstk : 192 + c.E.mallocStackNeed ≤ c.E.ssSubStack c.depth :=
    Nat.le_trans (c.E.chainSubStack_bounds c.depth c.hd2).2.2.1 c.stack_bounds.1
  ss_sub_field_call $sym $specFn ($specFn c wt $fldAddr $fldVal cur1 paCur saCur) $uSpec
    (c.E.$okM wt $fldAddr c.bufPtrPtr c.slicePtr c.dataPtr c.dq $fldVal c.bs cur1 paCur saCur) $fldHyp
    hstk ⟨hwt_bv, rfl, rfl, add_off_bound h344 (by decide), hcur1_le, hcur1_drop, hbs_cap, hbnd, hpa_ve, hsa_ve⟩
    $mergeFn $errBody:tactic $okBody:tactic))

set_option hygiene false in
macro "ss_sub_bytes_call" fldHyp:ident fldAddr:term:max fldVal:term:max
    errBody:tactic okBody:tactic : tactic => `(tactic| (
  have hstk_b : 224 + (176 + c.E.allocStack) ≤ c.E.ssSubStack c.depth :=
    Nat.le_trans (c.E.chainSubStack_bounds c.depth c.hd2).2.2.2.1 c.stack_bounds.1
  ss_sub_field_call 7 SSCtx.bytesMergeSpec (c.bytesMergeSpec wt $fldAddr $fldVal cur1 paCur saCur) uSubBytesMergeSpec
    (c.E.sub_bytes_merge_ok wt $fldAddr c.bufPtrPtr c.slicePtr c.dataPtr c.dq $fldVal c.bs cur1 paCur saCur) $fldHyp
    hstk_b ⟨hwt_bv, rfl, rfl, hcur1_le, hcur1_drop, hbs_cap, hbnd, hbp_ge, hbs_ge⟩
    CryptoVerification.LibsignalProtoCodec.mergeBytes $errBody:tactic $okBody:tactic))

set_option hygiene false in
macro "ss_sub_skip_call" preBr:tactic errBody:tactic okBody:tactic : tactic => `(tactic| (
  have hstk_sk : 96 * (c.depth - 1 + 1) + 192 + c.E.mallocStackNeed ≤ c.E.ssSubStack c.depth := by
    have h1 := c.stack_bounds.2.2.1; have hd2 := c.hd2; omega
  wp_steps
  v2_call_ss c 6 g4 g1
    (c.skipFieldSpec (c.depth - 1) wt tag cur1 paCur saCur)
    (c.E.sub_skip_field_ok wt tag (c.depth - 1) c.bufPtrPtr c.slicePtr c.dataPtr c.dq c.bs cur1 paCur saCur)
    stack (dsimp [SSCtx.skipFieldSpec, uSubSkipFieldSpec]; exact hstk_sk)
  iSplitL [hcur hdata hheap]
  · dsimp only [SSCtx.skipFieldSpec, uSubSkipFieldSpec]
    iSplitL []; · iPureIntro; exact ⟨hwt_bv, htag_bv, rfl,
      by rw [show (BitVec.zeroExtend 64 (d1.truncate 32)).truncate 32 = d1.truncate 32 by bv_solve]; exact hd1_eq,
      htag29, by omega, hcur1_le, hcur1_drop, hbs_cap, hbnd, hpa_ve, hsa_ve⟩
    iFrame!
  iIntros %r0 hpost
  dsimp only [SSCtx.skipFieldSpec, uSubSkipFieldSpec]
  rcases hsk : skipUnknownAt (c.depth - 1) tag wt cur1 with _ | cur2
  · dsimp only
    iDestruct hpost as [%hnz [hbuf [hsl [hdata [herr0 hheap]]]]]
    $preBr:tactic; wp_branch hz <;> solve | (exfalso; exact hnz (by simpa using hz)) | $errBody:tactic
  · dsimp only
    iDestruct hpost as [%hp [hcur [hdata hheap]]]
    obtain ⟨hr0, hcur2_le, hcur2_drop⟩ := hp; subst hr0
    $preBr:tactic; wp_branch hz <;> solve | (exfalso; simp at hz) | $okBody:tactic))

set_option hygiene false in
macro "ss_sub_varint_slice" hpure:term:max hsome:tactic hnone:tactic : tactic => `(tactic| (
  have hstk : 112 + c.E.mallocStackNeed ≤ c.E.ssSubStack c.depth := by
    have h1 := (c.E.chainSubStack_bounds c.depth c.hd2).2.2.1; have h2 := c.stack_bounds.1; omega
  iStart as [#hctx [hab [hsub [hbuf [hsl0 [hsl8 [hdata hheap]]]]]]]
  iDestruct (Entails.of_eq (uninit152_split_24_128 (c.ab 0))) with [hab] as [hab24 hab128]
  wp_steps
  v2_call_ss c 11 g3 g0 (c.varintSliceSpec (b0 :: rest) paCur saCur)
    (c.E.sub_decode_varint_slice_ok (c.ab 0) c.dataPtr c.dq c.bs (b0 :: rest) paCur saCur)
    stack (dsimp [SSCtx.varintSliceSpec, uSubDecodeVarintSliceSpec]; exact hstk)
  iSplitL [hab24 hdata hheap]
  · dsimp only [SSCtx.varintSliceSpec, uSubDecodeVarintSliceSpec]
    iSplitL []; · iPureIntro; exact $hpure
    iFrame!
  iIntros hpost
  dsimp only [SSCtx.varintSliceSpec, uSubDecodeVarintSliceSpec]
  cases hdv : decodeVarint (b0 :: rest) with
  | some p =>
    rcases p with ⟨vOut, cur1⟩; dsimp only
    iDestruct hpost as [htag0 [hvOut [hadv [hdata hheap]]]]
    rw [ptsToU64_zero_split (c.ab 0)]
    iDestruct htag0 as [ht0a ht0b]; dsimp only [ptsToU32]
    wp_steps; wp_branch hbit <;> solve | (exfalso; exact absurd hbit (by decide)) | $hsome:tactic
  | none =>
    dsimp only
    iDestruct hpost as ⟨%boxPtr, %pad8, %hp8, htag1, hbox, hpad8, herr0, hdata, hheap⟩
    obtain ⟨hpad8_len, _⟩ := hp8
    rw [ptsToU64_one_split (c.ab 0)]
    iDestruct htag1 as [ht1a ht1b]; dsimp only [ptsToU32]
    wp_steps; wp_branch hbit <;> solve | (exfalso; exact absurd hbit (by decide)) | $hnone:tactic))

set_option hygiene false in
macro "ss_sub_varint_slow" hle_p:term:max hdrop_p:term:max hsome:tactic hnone:tactic : tactic => `(tactic| (
  have hstk_sl : 96 + c.E.mallocStackNeed ≤ c.E.ssSubStack c.depth := by
    have h1 := (c.E.chainSubStack_bounds c.depth c.hd2).2.2.2.2.2.1; have h2 := c.stack_bounds.1; omega
  wp_steps
  v2_call_ss c 0 g1 g2
    (uSubDecodeVarintSlowSpec c.E.Heap c.E.Block c.E.ErrHeap c.E.mallocStackNeed c.E.errP c.E.errS
      c.E.err72P c.E.err72S c.bufPtrPtr c.slicePtr c.dataPtr c.dq c.bs (b0 :: rest) paCur saCur)
    (c.E.sub_decode_varint_slow_ok c.bufPtrPtr c.slicePtr c.dataPtr c.dq c.bs (b0 :: rest) paCur saCur)
    stack (dsimp [uSubDecodeVarintSlowSpec]; exact hstk_sl)
  iSplitL [hcur hdata hheap]
  · dsimp only [uSubDecodeVarintSlowSpec]
    iSplitL []; · iPureIntro; exact ⟨rfl, $hle_p, $hdrop_p, hbs_cap, hbnd, hpa_ve, hsa_ve⟩
    iFrame!
  iIntros %r0 %r1 hpost
  dsimp only [uSubDecodeVarintSlowSpec]
  cases hdv : decodeVarint (b0 :: rest) with
  | some p =>
    rcases p with ⟨vOut, cur1⟩; dsimp only
    iDestruct hpost as [%hp [hcur [hdata hheap]]]
    obtain ⟨hr0, hr1, hcur1_le, hcur1_drop⟩ := hp; subst hr0; rw [hr1]
    wp_steps; wp_branch hbit <;> solve | (exfalso; exact absurd hbit (by decide)) | $hsome:tactic
  | none =>
    dsimp only
    iDestruct hpost as [%hp [hbuf [hsl [hdata [herr0 hheap]]]]]
    obtain ⟨hr0, hne_r1⟩ := hp; subst hr0
    wp_steps; wp_branch hbit <;> solve | (exfalso; exact absurd hbit (by decide)) | $hnone:tactic))

set_option hygiene false in
macro "ss_sub_key_err_pair" mf:term:max fp:term:max fs:term:max st:ident
    w0:term:max w1:term:max kN:num errFrom:ident sdUpd:term:max packTac:tactic hstep:tactic : tactic => `(tactic| (
  obtain ⟨hln, hcp⟩ := genLoopCost_of_decodeKey_none $mf $fp c.E.errP targetRem fuel $st (b0 :: rest) hnot_le hdk_n
  have hcs' := (genLoopCost_of_decodeKey_none $mf $fs c.E.errS targetRem fuel $st (b0 :: rest) hnot_le hdk_n).2
  obtain ⟨hres, hpo, hso⟩ := herr_out hln
  rw [hcp] at hpa_in hpo; rw [hcs'] at hsa_in hso
  iMod (ptsTo_forget_cursor c.bufPtrPtr c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur1.length)) cur1)
    with [hcur] as [hbuf hsl]
  iDestruct (Entails.of_eq (uninit152_split_48_104 (c.ab 0))) with [hab] as [hab48 hab104]
  iDestruct (Entails.of_eq (uninit48_split_8_8_32 (c.ab 0))) with [hab48] as [hab0 [hab8 hab16]]
  iMaterialize hab16 as ⟨%pad32, %hp32, hpad32⟩
  $hstep:tactic
  have hjoin := ptsTo_join_pair_pad32 (c.ab 0) $w0 $w1 pad32 hp32
  dsimp only [ptsToU64] at hjoin
  iDestruct (Entails.of_eq hjoin) with [hab0 hab8 hpad32] as hkb
  have hno_k : ProstKindNonOwning (leBytes64 $w0 ++ leBytes64 $w1 ++ pad32) := by
    rw [List.append_assoc]
    exact prostKindNonOwning_of_word (leBytes64 $w1 ++ pad32) (by simp [hp32]) (k := $kN) (by decide) (by decide)
  $packTac:tactic
  iApply ($errFrom c $sdUpd (leBytes64 $w0 ++ leBytes64 $w1 ++ pad32) paCur saCur hres (by simp [hp32]) hno_k
    (by omega) (by omega))
  dsimp only [SSCtx.errRest]; iFrame!))

set_option hygiene false in
macro "ss_sub_key_dispatch" mf:term:max fp:term:max fs:term:max st:ident
    errFrom:ident errWord:ident sdUpd:term:max packTac:tactic validBody:tactic : tactic => `(tactic| (
  wp_steps; wp_branch hhi
  · have hdk_n : decodeKey (b0 :: rest) = none := decodeKey_none_of_hi32 hdv (by simpa using hhi)
    ss_sub_key_err_pair $mf $fp $fs $st
      ((6#64 &&& 281474976710655#64 ||| 9223372036854775808#64) - 2#64) key 4
      $errFrom $sdUpd $packTac:tactic (wp_steps; wp_jump; wp_steps; wp_jump)
  · wp_steps; wp_branch hcs
    · have hwt_ge6' : key.toNat &&& 7 ≥ 6 := by
        have h : 6#64 ≤ (key &&& 7#64) := by simpa [AtomSep.conditionHolds_CS_subPState] using hcs
        rw [BitVec.le_def, BitVec.toNat_and] at h; simpa using h
      have hdk_n : decodeKey (b0 :: rest) = none := decodeKey_none_of_wt_ge6 hdv (by simpa using hhi) hwt_ge6'
      ss_sub_key_err_pair $mf $fp $fs $st
        9223372036854775811#64 (key &&& 7#64) 3
        $errFrom $sdUpd $packTac:tactic (wp_steps; wp_jump)
    · have hwt_lt6_bv : (key &&& 7#64) < 6#64 := by simpa [AtomSep.conditionHolds_CS_subPState] using hcs
      have hwt_lt6' : key.toNat &&& 7 < 6 := by
        have h := hwt_lt6_bv; rw [BitVec.lt_def, BitVec.toNat_and] at h; simpa using h
      wp_steps; wp_branch htag0
      · have hdk_n : decodeKey (b0 :: rest) = none :=
          decodeKey_none_of_tag0 hdv (by simpa using hhi) hwt_lt6' (by simpa using htag0)
        obtain ⟨hln, hcp⟩ := genLoopCost_of_decodeKey_none $mf $fp c.E.errP targetRem fuel $st (b0 :: rest) hnot_le hdk_n
        have hcs' := (genLoopCost_of_decodeKey_none $mf $fs c.E.errS targetRem fuel $st (b0 :: rest) hnot_le hdk_n).2
        obtain ⟨hres, hpo, hso⟩ := herr_out hln
        rw [hcp] at hpa_in hpo; rw [hcs'] at hsa_in hso
        wp_steps; wp_jump
        iMod (ptsTo_forget_cursor c.bufPtrPtr c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur1.length)) cur1)
          with [hcur] as [hbuf hsl]
        $packTac:tactic
        iApply ($errWord c _ $sdUpd paCur saCur hres
          (fun pad40 hp40 => prostKindNonOwning_of_word pad40 hp40 (k := 5) (by decide) (by decide))
          (by omega) (by omega))
        dsimp only [SSCtx.errRest]; iFrame!
      · obtain ⟨wt, hwt_bv64, htag_bv32, _htag_ge1, htag29, hdk_s⟩ :=
          decodeKey_some_of_valid hdv (by simpa using hhi) hwt_lt6_bv (by simpa using htag0)
        let tag := key.toNat / 8
        have htag_eq32 : (key.truncate 32 >>> 3).toNat = tag := by
          rw [htag_bv32, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have htag_bv : (BitVec.zeroExtend 64 (key.truncate 32 >>> 3)).truncate 32 = BitVec.ofNat 32 tag := by
          rw [show (BitVec.zeroExtend 64 (key.truncate 32 >>> 3)).truncate 32 = key.truncate 32 >>> 3 by bv_solve]
          exact htag_bv32
        have hwt_bv : (BitVec.zeroExtend 64 ((key &&& 7#64).truncate 32)).truncate 8 = BitVec.ofNat 8 wt.toNat := by
          rw [show (BitVec.zeroExtend 64 ((key &&& 7#64).truncate 32)).truncate 8 = (key &&& 7#64).truncate 8 by bv_solve, hwt_bv64]
          apply BitVec.eq_of_toNat_eq; simp [BitVec.truncate]
        have hcostP_eq := genLoopCost_of_decodeKey_some $mf $fp c.E.errP targetRem fuel $st (b0 :: rest) cur1 tag wt hnot_le hdk_s
        have hcostS_eq := genLoopCost_of_decodeKey_some $mf $fs c.E.errS targetRem fuel $st (b0 :: rest) cur1 tag wt hnot_le hdk_s
        have herr_field : $mf $st tag wt cur1 = none →
            c.res = none ∧ c.physOut + $fp $st tag wt cur1 ≤ paCur ∧ c.slotsOut + $fs $st tag wt cur1 ≤ saCur := by
          intro hmf_n
          have hln : decodeSubmessageLoop $mf targetRem (fuel + 1) $st (b0 :: rest) = none := by
            rw [decodeSubmessageLoop]; simp only [hnot_le, ↓reduceIte, hdk_s]; rw [hmf_n]
          have hcp : genLoopCost $mf $fp c.E.errP targetRem (fuel + 1) $st (b0 :: rest) = c.E.errP + $fp $st tag wt cur1 := by
            rw [hcostP_eq, hmf_n]; simp
          have hcs' : genLoopCost $mf $fs c.E.errS targetRem (fuel + 1) $st (b0 :: rest) = c.E.errS + $fs $st tag wt cur1 := by
            rw [hcostS_eq, hmf_n]; simp
          obtain ⟨hres, hpo, hso⟩ := herr_out hln
          rw [hcp] at hpa_in hpo; rw [hcs'] at hsa_in hso
          exact ⟨hres, by omega, by omega⟩
        $validBody:tactic))

set_option hygiene false in
macro "ss_sub_loop_slice" mf:term:max fp:term:max fs:term:max st:ident
    okCont:tactic errLe2:ident sdUpd:term:max packTac:tactic : tactic => `(tactic| (
  have ⟨hep, hes⟩ := c.E.err_sum_eq
  ss_sub_varint_slice ⟨rfl, rfl, rfl, ⟨List.cons_ne_nil _ _, hsafe⟩, hcur_le, hdrop, hbs_cap,
      by simpa using c.ab0_off_bound 0 24 (by decide), hbnd, hpa_ve, hsa_ve⟩ (
    obtain ⟨hnlt, hcur1_le, hcur1_drop, hcur_adv⟩ :=
      slice_varint_cursor_advance_u64 hbs_cap hbp8 hsl16 hbnd hcur_le hdrop hdv
    dsimp only [ptsToU64]; wp_steps; wp_branch hcc
    · exfalso; exact absurd (by clear *- hcc; simp at hcc; bv_omega) hnlt
    · wp_steps; wp_jump; wp_steps; wp_jump
      iMod (forget_res24_ok_152 (c.ab 0) vOut (BitVec.ofNat 64 (rest.length + 1 - cur1.length)))
        with [ht0a ht0b hvOut hadv hab128] as hab
      simp only [List.length_cons]; dsimp only [ptsToU64] at hcur_adv
      iDestruct (hcur_adv) with [hbuf hsl0 hsl8] as hcur
      $okCont:tactic
  ) (
    have hdk_n := decodeKey_none_of_varint_none hdv
    obtain ⟨hln, hcp⟩ := genLoopCost_of_decodeKey_none $mf $fp c.E.errP targetRem fuel $st (b0 :: rest) hnot_le hdk_n
    have hcs' := (genLoopCost_of_decodeKey_none $mf $fs c.E.errS targetRem fuel $st (b0 :: rest) hnot_le hdk_n).2
    obtain ⟨hres, hpo, hso⟩ := herr_out hln
    rw [hcp] at hpa_in hpo; rw [hcs'] at hsa_in hso
    dsimp only [ptsToU64]; wp_steps; wp_jump
    iMod (forget_res24_err_152 (c.ab 0) boxPtr hpad8_len) with [ht1a ht1b hbox hpad8 hab128] as hab
    iMod (forget_slice16_pair c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1)))
      (BitVec.ofNat 64 (rest.length + 1))) with [hsl0 hsl8] as hsl
    iDestruct (prostDecodeErrLe_of_err0 c.E.Block 2 boxPtr) with [herr0] as herr
    $packTac:tactic
    iApply ($errLe2 c 0 boxPtr $sdUpd (paCur - c.E.err72P) (saCur - c.E.err72S) hres (by decide) (by omega) (by omega))
    dsimp only [SSCtx.errRest]; iFrame!
  )))

set_option hygiene false in
macro "ss_sub_loop_step" mf:term:max fp:term:max fs:term:max st:ident
    errWord:ident errLe2:ident sdUpd:term:max packTac:tactic
    sliceInl:tactic sliceInr:tactic slowOk:tactic fast1Ok:tactic : tactic => `(tactic| (
  have hcur_lt64 : cur.length < 2 ^ 64 := by omega
  iStart as [#hctx [hab [hsub [hcur [hdata hheap]]]]]
  dsimp only [SSCtx.cur, ProstBufCursorOwn]
  iDestruct hcur as [%hp_c [hbuf [hsl0 hsl8]]]
  obtain ⟨hbp8, hsl16, hcur_bnd⟩ := hp_c
  dsimp only [ptsToU64]
  wp_steps; wp_branch hls
  · have hle_rem : cur.length ≤ targetRem := by
      have h : BitVec.ofNat 64 cur.length ≤ BitVec.ofNat 64 targetRem := by clear *- hls; simp at hls; bv_omega
      rwa [BitVec.le_def, ofNat64_toNat hcur_lt64, ofNat64_toNat hrem_lt64] at h
    wp_steps; wp_branch hcmp <;> solve
    | ( have hcur_eq : cur.length = targetRem := by
          have h : BitVec.ofNat 64 cur.length = BitVec.ofNat 64 targetRem := by clear *- hcmp; simp at hcmp; bv_omega
          have ht := congrArg BitVec.toNat h
          rwa [ofNat64_toNat hcur_lt64, ofNat64_toNat hrem_lt64] at ht
        have hloop_ok : decodeSubmessageLoop $mf targetRem (fuel + 1) $st cur = some ($st, cur) := by
          simp [decodeSubmessageLoop, hcur_eq]
        have hcp : genLoopCost $mf $fp c.E.errP targetRem (fuel + 1) $st cur = 0 := by simp [genLoopCost, hcur_eq]
        have hcs : genLoopCost $mf $fs c.E.errS targetRem (fuel + 1) $st cur = 0 := by simp [genLoopCost, hcur_eq]
        obtain ⟨hres, hpo, hso⟩ := hok_out $st cur hloop_ok
        rw [hcp] at hpo; rw [hcs] at hso
        iDestruct (pack_cursor_u64 hbp8 hsl16 hcur_bnd) with [hbuf hsl0 hsl8] as hcur
        $packTac:tactic
        iApply (ss_b142_ok c $sdUpd cur paCur saCur hres (by omega) (by omega)); iFrame! )
    | ( have hcur_ne : cur.length ≠ targetRem := fun h => by subst h; simp at hcmp
        have hloop_n : decodeSubmessageLoop $mf targetRem (fuel + 1) $st cur = none := by
          simp [decodeSubmessageLoop, hle_rem, hcur_ne]
        have hcp : genLoopCost $mf $fp c.E.errP targetRem (fuel + 1) $st cur = c.E.errP := by
          simp [genLoopCost, hle_rem, hcur_ne]
        have hcs : genLoopCost $mf $fs c.E.errS targetRem (fuel + 1) $st cur = c.E.errS := by
          simp [genLoopCost, hle_rem, hcur_ne]
        obtain ⟨hres, hpo, hso⟩ := herr_out hloop_n
        rw [hcp] at hpa_in hpo; rw [hcs] at hsa_in hso
        wp_steps; wp_jump
        iMod (forget_slice16_pair c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur.length))
          (BitVec.ofNat 64 cur.length)) with [hsl0 hsl8] as hsl
        $packTac:tactic
        iApply ($errWord c _ $sdUpd paCur saCur hres
          (fun pad40 hp40 => prostKindNonOwning_of_word pad40 hp40 (k := 8) (by decide) (by decide))
          (by omega) (by omega))
        dsimp only [SSCtx.errRest]; iFrame! )
  · have hgt_rem : targetRem < cur.length := by
      have h : BitVec.ofNat 64 targetRem < BitVec.ofNat 64 cur.length := by clear *- hls; simp at hls; bv_omega
      rwa [BitVec.lt_def, ofNat64_toNat hrem_lt64, ofNat64_toNat hcur_lt64] at h
    have hnot_le : ¬ cur.length ≤ targetRem := by omega
    cases cur with
    | nil => simp at hgt_rem
    | cons b0 rest =>
      simp only [List.length_cons] at hcur_lt64 hcur_bnd hgt_rem hfuel ⊢
      have hne : b0 :: rest ≠ [] := List.cons_ne_nil _ _
      have hpa_ve : c.E.errP ≤ paCur :=
        Nat.le_trans (genLoopCost_err_ge $mf $fp c.E.errP targetRem fuel $st (b0 :: rest) hnot_le) hpa_in
      have hsa_ve : c.E.errS ≤ saCur :=
        Nat.le_trans (genLoopCost_err_ge $mf $fs c.E.errS targetRem fuel $st (b0 :: rest) hnot_le) hsa_in
      have hsub_b0 := ptsTo_sub_cons_u8 (dataPtr := c.dataPtr) (dq := c.dq) (bs := c.bs) (b0 := b0) (rest := rest)
        hbs_cap hbnd hcur_le hdrop
      dsimp only [AtomSep.ptsToU8] at hsub_b0; simp only [List.length_cons] at hsub_b0
      iDestruct (Entails.of_eq hsub_b0) with [hdata] as [hdataP [hb0 hdataR]]
      wp_steps
      rw [show c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1) + 1) =
          c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1)) + 1#64 by
        simp only [BitVec.ofNat_add, BitVec.add_assoc]]
      iDestruct (Entails.of_eq hsub_b0.symm) with [hdataP hb0 hdataR] as hdata
      wp_branch hmsb
      · wp_steps; wp_branch hhi10
        · have h11 : 11 ≤ (b0 :: rest).length := by
            have h : 10#64 < BitVec.ofNat 64 (rest.length + 1) := by clear *- hhi10; simp at hhi10; bv_omega
            rw [BitVec.lt_def, show (10#64 : BitVec 64).toNat = 10 from rfl, ofNat64_toNat hcur_lt64] at h
            simp; omega
          $sliceInl:tactic
        · have hsub_last := ptsTo_sub_last_u8 (dataPtr := c.dataPtr) (dq := c.dq) (bs := c.bs) (cur := b0 :: rest)
            hne hbs_cap hbnd hcur_le hdrop
          dsimp only [AtomSep.ptsToU8] at hsub_last; simp only [List.length_cons] at hsub_last
          have hlast_eq : ptsTo (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1) + (rest.length + 1) + 18446744073709551615))
                c.dq [(b0 :: rest).getLast hne] =
              ptsTo ((c.dataPtr + BitVec.ofNat 64 (c.bs.length - (rest.length + 1))) + BitVec.ofNat 64 (rest.length + 1) + 0xffffffffffffffff#64)
                c.dq [(b0 :: rest).getLast hne] :=
            congrArg (fun a => ptsTo a c.dq [(b0 :: rest).getLast hne]) (by simp only [BitVec.ofNat_add, BitVec.add_assoc])
          iDestruct (Entails.of_eq hsub_last) with [hdata] as [hdataP [hlast hdataR]]
          rw [hlast_eq]
          wp_steps; wp_branch hlast_hi
          · iDestruct (Entails.of_eq hsub_last.symm) with [hdataP hlast hdataR] as hdata
            iDestruct (pack_cursor_u64 (cur := b0 :: rest) hbp8 hsl16 (by rw [List.length_cons]; exact hcur_bnd))
              with [hbuf hsl0 hsl8] as hcur
            ss_sub_varint_slow hcur_le hdrop $slowOk:tactic (
              wp_steps; wp_jump; have hdk_n := decodeKey_none_of_varint_none hdv
              obtain ⟨hln, hcp⟩ := genLoopCost_of_decodeKey_none $mf $fp c.E.errP targetRem fuel $st (b0 :: rest) hnot_le hdk_n
              have hcs' := (genLoopCost_of_decodeKey_none $mf $fs c.E.errS targetRem fuel $st (b0 :: rest) hnot_le hdk_n).2
              obtain ⟨hres, hpo, hso⟩ := herr_out hln
              rw [hcp] at hpa_in hpo; rw [hcs'] at hsa_in hso
              iMod (ptsTo_forget_sliceRef c.slicePtr
                (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest).length + min 10 (b0 :: rest).length))
                ((b0 :: rest).length - min 10 (b0 :: rest).length)) with [hsl] as hsl
              iDestruct (prostDecodeErrLe_of_err0 c.E.Block 2 r1) with [herr0] as herr
              $packTac:tactic
              iApply ($errLe2 c 0 r1 $sdUpd (paCur - c.E.err72P) (saCur - c.E.err72S) hres (by decide) (by omega) (by omega))
              dsimp only [SSCtx.errRest]; iFrame!
            )
          · iDestruct (Entails.of_eq hsub_last.symm) with [hdataP hlast hdataR] as hdata
            have hlast_lo := lsb7_false_of_sext32_zext64_lsb31_false _ (by simpa using hlast_hi)
            $sliceInr:tactic
      · have hb0_lo : b0.getLsbD 7 = false := lsb7_of_sext64_getElem hmsb
        wp_steps; wp_jump; wp_steps; wp_jump
        have hdv : decodeVarint (b0 :: rest) = some (b0.zeroExtend 64, rest) := decodeVarint_fast1 b0 rest hb0_lo
        obtain ⟨hrest_le, hrest_drop, hcur_adv⟩ := fast1_cursor_advance_u64 hbs_cap hbp8 hsl16 hbnd hcur_le hdrop
        dsimp only [ptsToU64] at hcur_adv
        iDestruct (hcur_adv) with [hbuf hsl0 hsl8] as hcur
        rw [signExtend64_eq_zeroExtend64 b0 hb0_lo]
        $fast1Ok:tactic))

set_option hygiene false in
macro "ss_sub_delim_check" tagN:num mf:term:max fp:term:max fs:term:max st0:ident hst0:term:max
    sdMap:term:max sdUpd:term:max packTac:tactic errWord:ident preLoop:tactic loopApply:tactic : tactic => `(tactic| (
  have hbs_lt64 : c.bs.length < 2 ^ 64 := proto_cap_lt64 hbs_cap
  have hcur1_lt64 : cur1.length < 2 ^ 64 := by omega
  have hfp0 : c.E.ssFieldP c.depth sd $tagN .lengthDelimited c.bs =
      genDelimitedCost $mf $fp c.E.errP .lengthDelimited $st0 c.bs := by rw [$hst0:term]; rfl
  have hfs0 : c.E.ssFieldS c.depth sd $tagN .lengthDelimited c.bs =
      genDelimitedCost $mf $fs c.E.errS .lengthDelimited $st0 c.bs := by rw [$hst0:term]; rfl
  have hmf0 : mergeSessionStructureField c.depth sd $tagN .lengthDelimited c.bs =
      (mergeLengthDelimited $mf .lengthDelimited $st0 c.bs).map $sdMap := by rw [$hst0:term]; rfl
  iStart as [#hctx [hab [hsub [hcur [hdata hheap]]]]]
  dsimp only [SSCtx.cur, ProstBufCursorOwn]
  iDestruct hcur as [%hp_c [hbuf [hsl0 hsl8]]]
  obtain ⟨hbp8', hsl16', hcur1_bnd⟩ := hp_c
  dsimp only [ptsToU64]
  wp_steps; wp_branch hcs
  · have hge : subLen.toNat ≤ cur1.length := by
      have h : subLen ≤ BitVec.ofNat 64 cur1.length := by clear *- hcs; simp at hcs; bv_omega
      rwa [BitVec.le_def, ofNat64_toNat hcur1_lt64] at h
    have hsub_eq := bv64_sub_of_le hcur1_lt64 hge
    have hfp : c.E.ssFieldP c.depth sd $tagN .lengthDelimited c.bs =
        c.E.errP + genLoopCost $mf $fp c.E.errP (cur1.length - subLen.toNat) (cur1.length + 1) $st0 cur1 := by
      rw [hfp0, hbs_eq]; unfold genDelimitedCost; simp [hdv, Nat.not_lt.mpr hge]
    have hfs : c.E.ssFieldS c.depth sd $tagN .lengthDelimited c.bs =
        c.E.errS + genLoopCost $mf $fs c.E.errS (cur1.length - subLen.toNat) (cur1.length + 1) $st0 cur1 := by
      rw [hfs0, hbs_eq]; unfold genDelimitedCost; simp [hdv, Nat.not_lt.mpr hge]
    $preLoop:tactic
    iDestruct (pack_cursor_u64 hbp8' hsl16' hcur1_bnd) with [hbuf hsl0 hsl8] as hcur
    $loopApply:tactic
    iFrame!
  · have hlt : cur1.length < subLen.toNat := by
      have h : BitVec.ofNat 64 cur1.length < subLen := by clear *- hcs; simp at hcs; bv_omega
      rwa [BitVec.lt_def, ofNat64_toNat hcur1_lt64] at h
    have hnone : c.res = none := by rw [hres, hmf0, hbs_eq]; unfold mergeLengthDelimited; simp [hdv, hlt]
    have hfp : c.E.ssFieldP c.depth sd $tagN .lengthDelimited c.bs = c.E.errP := by
      rw [hfp0, hbs_eq]; unfold genDelimitedCost; simp [hdv, hlt]
    have hfs : c.E.ssFieldS c.depth sd $tagN .lengthDelimited c.bs = c.E.errS := by
      rw [hfs0, hbs_eq]; unfold genDelimitedCost; simp [hdv, hlt]
    wp_steps; wp_jump
    iMod (forget_slice16_pair c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - cur1.length))
      (BitVec.ofNat 64 cur1.length)) with [hsl0 hsl8] as hsl
    $packTac:tactic
    iApply ($errWord c _ $sdUpd paCur saCur hnone
      (fun pad40 hp40 => prostKindNonOwning_of_word pad40 hp40 (k := 7) (by decide) (by decide))
      (by rw [hfp] at hpa hpout; omega) (by rw [hfs] at hsa hsout; omega))
    dsimp only [SSCtx.errRest]; iFrame!))

set_option hygiene false in
macro "ss_sub_delim_slice" tagN:num hst0:term:max checkApply:tactic errLe2:ident sdUpd:term:max packTac:tactic : tactic => `(tactic| (
  have ⟨hep, hes⟩ := c.E.err_sum_eq
  have hdrop0 : b0 :: rest = c.bs.drop (c.bs.length - (b0 :: rest).length) := by rw [hbs_eq]; simp
  ss_sub_varint_slice ⟨rfl, by rw [hbs_eq]; simp, rfl, ⟨List.cons_ne_nil _ _, hsafe⟩,
      by rw [hbs_eq], hdrop0, hbs_cap, by simpa using c.ab0_off_bound 0 24 (by decide), hbnd, hpa_ve, hsa_ve⟩ (
    obtain ⟨hnlt, hcur1_le, hcur1_drop, hcur_adv⟩ :=
      slice_varint_cursor_advance_u64 hbs_cap hbp8 hsl16 hbnd (by rw [hbs_eq]) hdrop0 hdv
    simp only [hbs_eq, List.length_cons, Nat.sub_self, Nat.zero_add] at hcur_adv
    dsimp only [ptsToU64]; wp_steps; wp_branch hcc
    · exfalso; exact absurd (by clear *- hcc; simp at hcc; bv_omega) hnlt
    · wp_steps; wp_jump; wp_steps; wp_jump
      iMod (forget_res24_ok_152 (c.ab 0) vOut (BitVec.ofNat 64 (rest.length + 1 - cur1.length)))
        with [ht0a ht0b hvOut hadv hab128] as hab
      have hcur_adv' : (ptsToU64 c.bufPtrPtr .full c.slicePtr ∗
          ptsTo c.slicePtr .full (leBytes64 (c.dataPtr + BitVec.ofNat 64 (rest.length + 1 - cur1.length))) ∗
          ptsTo (c.slicePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 (rest.length + 1) - BitVec.ofNat 64 (rest.length + 1 - cur1.length)))) ⊢
          c.cur cur1 := by
        dsimp only [SSCtx.cur]; rw [hbs_eq]; simpa [List.length_cons, ptsToU64] using hcur_adv
      iDestruct (hcur_adv') with [hbuf hsl0 hsl8] as hcur
      $checkApply:tactic; iFrame!
  ) (
    have hnone : c.res = none := by
      rw [hres, hbs_eq]; dsimp only [mergeSessionStructureField, mergeLengthDelimited]; rw [← $hst0:term]; simp [hdv]
    have hfp : c.E.ssFieldP c.depth sd $tagN .lengthDelimited c.bs = c.E.errP := by
      rw [hbs_eq]; dsimp only [ProtoMergeEnv.ssFieldP, genDelimitedCost]; rw [← $hst0:term]; simp [hdv]
    have hfs : c.E.ssFieldS c.depth sd $tagN .lengthDelimited c.bs = c.E.errS := by
      rw [hbs_eq]; dsimp only [ProtoMergeEnv.ssFieldS, genDelimitedCost]; rw [← $hst0:term]; simp [hdv]
    dsimp only [ptsToU64]; wp_steps; wp_jump
    iMod (forget_res24_err_152 (c.ab 0) boxPtr hpad8_len) with [ht1a ht1b hbox hpad8 hab128] as hab
    iMod (forget_slice16_pair c.slicePtr c.dataPtr (BitVec.ofNat 64 (rest.length + 1))) with [hsl0 hsl8] as hsl
    iDestruct (prostDecodeErrLe_of_err0 c.E.Block 2 boxPtr) with [herr0] as herr
    $packTac:tactic
    iApply ($errLe2 c 0 boxPtr $sdUpd (paCur - c.E.err72P) (saCur - c.E.err72S) hnone (by decide)
      (by rw [hfp] at hpa hpout; omega) (by rw [hfs] at hsa hsout; omega)); dsimp only [SSCtx.errRest]; iFrame!
  )))

set_option hygiene false in
macro "ss_sub_delim_entry" tagN:num mf:term:max fp:term:max fs:term:max st0:ident hst0:term:max
    sdMap:term:max sdUpd:term:max packTac:tactic
    errFrom:ident errWord:ident errLe2:ident
    sliceInl:tactic sliceInr:tactic slowOk:tactic fast1Ok:tactic : tactic => `(tactic| (
  have hbs_lt64 : c.bs.length < 2 ^ 64 := proto_cap_lt64 hbs_cap
  have ⟨hep, hes⟩ := c.E.err_sum_eq
  have hfp0 : c.E.ssFieldP c.depth sd $tagN wt c.bs = genDelimitedCost $mf $fp c.E.errP wt $st0 c.bs := by rw [$hst0:term]; rfl
  have hfs0 : c.E.ssFieldS c.depth sd $tagN wt c.bs = genDelimitedCost $mf $fs c.E.errS wt $st0 c.bs := by rw [$hst0:term]; rfl
  have hmf0 : mergeSessionStructureField c.depth sd $tagN wt c.bs =
      (mergeLengthDelimited $mf wt $st0 c.bs).map $sdMap := by rw [$hst0:term]; rfl
  have hpa_ve : c.E.errP ≤ paCur :=
    Nat.le_trans (by rw [hfp0]; exact genDelimitedCost_err_ge $mf $fp c.E.errP wt $st0 c.bs) hpa
  have hsa_ve : c.E.errS ≤ saCur :=
    Nat.le_trans (by rw [hfs0]; exact genDelimitedCost_err_ge $mf $fs c.E.errS wt $st0 c.bs) hsa
  iStart as [#hctx [hab [hsub [hcur [hdata hheap]]]]]
  wp_steps; wp_branch hne
  · have hwt_ne : wt ≠ .lengthDelimited := by
      intro h; subst h
      have h32 : (x2.truncate 32 &&& 0xff#32) = 2#32 := by have h8 : x2.truncate 8 = 2#8 := hx2; bv_solve
      simp [h32] at hne
    have hnone : c.res = none := by rw [hres, hmf0]; unfold mergeLengthDelimited; simp [hwt_ne]
    have hfp : c.E.ssFieldP c.depth sd $tagN wt c.bs = c.E.errP := by rw [hfp0]; unfold genDelimitedCost; simp [hwt_ne]
    have hfs : c.E.ssFieldS c.depth sd $tagN wt c.bs = c.E.errS := by rw [hfs0]; unfold genDelimitedCost; simp [hwt_ne]
    iMod (ptsTo_forget_cursor c.bufPtrPtr c.slicePtr c.dataPtr c.bs) with [hcur] as [hbuf hsl]
    iDestruct (Entails.of_eq (uninit152_split_48_104 (c.ab 0))) with [hab] as [hab48 hab104]
    iDestruct (Entails.of_eq (uninit48_split_8_1_1_38 (c.ab 0))) with [hab48] as [h0 [h8 [h9 h10]]]
    iMaterialize h10 as ⟨%pad38, %hp38, hpad38⟩
    wp_steps; wp_jump
    have hjoin := ptsTo_join_wt_pad38 (c.ab 0) (6#64 &&& 281474976710655#64 ||| 9223372036854775808#64)
      (x2.truncate 8) ((2#32).truncate 8) pad38 hp38
    dsimp only [ptsToU64, AtomSep.ptsToU8] at hjoin
    iDestruct (Entails.of_eq hjoin) with [h0 h8 h9 hpad38] as hkb
    have hno_wt : ProstKindNonOwning (leBytes64 (6#64 &&& 281474976710655#64 ||| 9223372036854775808#64) ++
        [x2.truncate 8, (2#32).truncate 8] ++ pad38) := by
      rw [List.append_assoc]
      exact prostKindNonOwning_of_word ([x2.truncate 8, (2#32).truncate 8] ++ pad38) (by simp [hp38]) (k := 6) (by decide) (by decide)
    $packTac:tactic
    iApply ($errFrom c $sdUpd
      (leBytes64 (6#64 &&& 281474976710655#64 ||| 9223372036854775808#64) ++ [x2.truncate 8, (2#32).truncate 8] ++ pad38)
      paCur saCur hnone (by simp [hp38]) hno_wt
      (by rw [hfp] at hpa hpout; omega) (by rw [hfs] at hsa hsout; omega))
    dsimp only [SSCtx.errRest]; iFrame!
  · have hwt2 : wt = .lengthDelimited := wt_eq_lengthDelimited_of_ne hx2 (by simpa using hne)
    subst hwt2
    dsimp only [SSCtx.cur, ProstBufCursorOwn]
    iDestruct hcur as [%hp_c [hbuf [hsl0 hsl8]]]
    obtain ⟨hbp8, hsl16, hcur_bnd⟩ := hp_c
    dsimp only [ptsToU64]
    wp_steps; wp_branch hlen0
    · have hbs0 : c.bs = [] := List.eq_nil_of_length_eq_zero ((ofNat64_eq_zero_iff hbs_lt64).mp (by simpa using hlen0))
      have hnone : c.res = none := by rw [hres, hbs0]; rfl
      have hfp : c.E.ssFieldP c.depth sd $tagN .lengthDelimited c.bs = c.E.errP := by rw [hbs0]; rfl
      have hfs : c.E.ssFieldS c.depth sd $tagN .lengthDelimited c.bs = c.E.errS := by rw [hbs0]; rfl
      wp_steps; wp_jump
      iMod (forget_slice16_pair c.slicePtr c.dataPtr (BitVec.ofNat 64 c.bs.length)) with [hsl0 hsl8] as hsl
      $packTac:tactic
      iApply ($errWord c _ $sdUpd paCur saCur hnone
        (fun pad40 hp40 => prostKindNonOwning_of_word pad40 hp40 (k := 1) (by decide) (by decide))
        (by rw [hfp] at hpa hpout; omega) (by rw [hfs] at hsa hsout; omega))
      dsimp only [SSCtx.errRest]; iFrame!
    · cases hbs_eq : c.bs with
      | nil => rw [hbs_eq] at hlen0; simp at hlen0
      | cons b0 rest =>
        have hne_bs : b0 :: rest ≠ [] := List.cons_ne_nil _ _
        have hdrop0 : b0 :: rest = c.bs.drop (c.bs.length - (b0 :: rest).length) := by rw [hbs_eq]; simp
        have hlen_c : c.bs.length = rest.length + 1 := by rw [hbs_eq]; simp
        simp only [List.length_cons]
        have hdata_sp : ptsTo c.dataPtr c.dq (b0 :: rest) =
            (ptsTo c.dataPtr c.dq [b0] ∗ ptsTo (c.dataPtr + 1#64) c.dq rest) :=
          ptsTo_append (addr := c.dataPtr) (dq := c.dq) (bs1 := [b0]) (bs2 := rest)
            (by have hlt := proto_cap_lt64 hbs_cap; rw [hbs_eq] at hlt; simp at hlt ⊢; omega)
        iDestruct (Entails.of_eq hdata_sp) with [hdata] as [hb0 hdataR]
        wp_steps
        iDestruct (Entails.of_eq hdata_sp.symm) with [hb0 hdataR] as hdata
        rw [← hbs_eq]
        wp_branch hmsb
        · wp_steps; wp_branch hhi10
          · have h11 : 11 ≤ (b0 :: rest).length := by
              have h : 10#64 < BitVec.ofNat 64 (rest.length + 1) := by clear *- hhi10; simp at hhi10; bv_omega
              rw [BitVec.lt_def, show (10#64 : BitVec 64).toNat = 10 from rfl,
                  ofNat64_toNat (by rw [← hlen_c]; exact hbs_lt64)] at h
              simp; omega
            $sliceInl:tactic
          · have hsub_last := ptsTo_sub_last_u8 (dataPtr := c.dataPtr) (dq := c.dq) (bs := c.bs) (cur := b0 :: rest)
              hne_bs hbs_cap hbnd (by rw [hbs_eq]) hdrop0
            dsimp only [AtomSep.ptsToU8] at hsub_last
            simp only [hbs_eq, List.length_cons, Nat.sub_self, Nat.zero_add, BitVec.add_zero] at hsub_last
            have hlast_eq : ptsTo (c.dataPtr + BitVec.ofNat 64 (rest.length + 1 + 18446744073709551615))
                  c.dq [(b0 :: rest).getLast hne_bs] =
                ptsTo (c.dataPtr + BitVec.ofNat 64 (rest.length + 1) + 0xffffffffffffffff#64)
                  c.dq [(b0 :: rest).getLast hne_bs] :=
              congrArg (fun a => ptsTo a c.dq [(b0 :: rest).getLast hne_bs]) (by simp only [BitVec.ofNat_add, BitVec.add_assoc])
            rw [hbs_eq]
            iDestruct (Entails.of_eq hsub_last) with [hdata] as [hdataP [hlast hdataR]]
            rw [hlast_eq]
            wp_steps; wp_branch hlast_hi
            · iDestruct (Entails.of_eq hsub_last.symm) with [hdataP hlast hdataR] as hdata
              rw [← hbs_eq]
              have hcur_pack : (ptsTo c.bufPtrPtr .full (leBytes64 c.slicePtr) ∗ ptsTo c.slicePtr .full (leBytes64 c.dataPtr) ∗
                  ptsTo (c.slicePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 (rest.length + 1)))) ⊢
                  ProstBufCursorOwn c.bufPtrPtr c.slicePtr (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest).length)) (b0 :: rest) := by
                rw [← hlen_c, hbs_eq, Nat.sub_self, BitVec.add_zero]
                exact pack_cursor_u64 hbp8 hsl16 (by rw [← hbs_eq]; exact hbnd)
              iDestruct (hcur_pack) with [hbuf hsl0 hsl8] as hcur
              ss_sub_varint_slow (by rw [hbs_eq]) hdrop0 $slowOk:tactic (
                wp_steps; wp_branch hz1 <;> solve | (exfalso; exact hne_r1 (by simpa using hz1)) | (
                  have hnone : c.res = none := by rw [hres, hmf0, hbs_eq]; unfold mergeLengthDelimited; simp [hdv]
                  have hfp : c.E.ssFieldP c.depth sd $tagN .lengthDelimited c.bs = c.E.errP := by
                    rw [hfp0, hbs_eq]; unfold genDelimitedCost; simp [hdv]
                  have hfs : c.E.ssFieldS c.depth sd $tagN .lengthDelimited c.bs = c.E.errS := by
                    rw [hfs0, hbs_eq]; unfold genDelimitedCost; simp [hdv]
                  iMod (ptsTo_forget_sliceRef c.slicePtr
                    (c.dataPtr + BitVec.ofNat 64 (c.bs.length - (b0 :: rest).length + min 10 (b0 :: rest).length))
                    ((b0 :: rest).length - min 10 (b0 :: rest).length)) with [hsl] as hsl
                  iDestruct (prostDecodeErrLe_of_err0 c.E.Block 2 r1) with [herr0] as herr
                  $packTac:tactic
                  iApply ($errLe2 c 0 r1 $sdUpd (paCur - c.E.err72P) (saCur - c.E.err72S) hnone (by decide)
                    (by rw [hfp] at hpa hpout; omega) (by rw [hfs] at hsa hsout; omega)); dsimp only [SSCtx.errRest]; iFrame!
                )
              )
            · iDestruct (Entails.of_eq hsub_last.symm) with [hdataP hlast hdataR] as hdata
              rw [← hbs_eq]
              have hlast_lo := lsb7_false_of_sext32_zext64_lsb31_false _ (by simpa using hlast_hi)
              $sliceInr:tactic
        · have hb0_lo : b0.getLsbD 7 = false := lsb7_of_sext64_getElem hmsb
          wp_steps; wp_jump; wp_steps; wp_jump
          have hdv : decodeVarint (b0 :: rest) = some (b0.zeroExtend 64, rest) := decodeVarint_fast1 b0 rest hb0_lo
          obtain ⟨hrest_le, hrest_drop, hcur_adv⟩ :=
            fast1_cursor_advance_u64 hbs_cap hbp8 hsl16 hbnd (by rw [hbs_eq]) hdrop0
          simp only [hbs_eq, List.length_cons, Nat.sub_self, Nat.zero_add] at hcur_adv
          have hcur_adv' : (ptsTo c.bufPtrPtr .full (leBytes64 c.slicePtr) ∗
              ptsTo c.slicePtr .full (leBytes64 (c.dataPtr + 1#64)) ∗
              ptsTo (c.slicePtr + 8#64) .full (leBytes64 (BitVec.ofNat 64 (rest.length + 1) - 1#64))) ⊢
              c.cur rest := by
            dsimp only [SSCtx.cur]; rw [hbs_eq]; simpa [List.length_cons, ptsToU64] using hcur_adv
          iDestruct (hcur_adv') with [hbuf hsl0 hsl8] as hcur
          rw [signExtend64_eq_zeroExtend64 b0 hb0_lo]
          $fast1Ok:tactic))

end LibsignalBinary.Proofs.Protocol.SessionMerge4VDecBase
