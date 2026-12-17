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
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Wire.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.Varint -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsCoreCtx -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.DefsSpecsWire -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProstSpecs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.CodecsProst4 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.SessionMerge2a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5c3 -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Protocol.DefsLayout
import LibsignalBinary.Proofs.Protocol.SessionMerge1a
import LibsignalBinary.Proofs.Protocol.CodecsProst9
import LibsignalBinary.Proofs.Protocol.CodecsProst10
import LibsignalBinary.Proofs.Protocol.CodecsProst11
import LibsignalBinary.Proofs.Protocol.CodecsProst12
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.PoolAlloc5b
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c2

/-!
# Top-Level Pooled `prostBytesMergeVecAtom` Contract (`Protocol.PoolAlloc5c3b`)

Part of [LibsignalBinary](../../../README.md).

Packages `DeserExtDeps` and instantiates `prost_bytes_merge_pool_atom_ok` (`P038`, `248i`)
over `DeserHeap0` / `DeserErr` directly from the unified `CodecsProst12.prost_bytes_merge_vec_gen_atom_ok`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.PoolAlloc5c3b

open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk SepProp SepPersistent Dfrac Entails GName Reaches
  StackBelow regsOwn ptsTo ptsTo_nil ptsToU64 ptsToUninit
  sepExists_mono sepConj_mono_left sepConj_mono_right
  emp_sepConj pure_sepConj_intro_left pure_sepConj_elim_left
)
open AtomSep.ObjLink (LinkPlacement CodeAtomLoaded)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt)
open VerifiedLibraries.Mallocng (
  MallocngPlacement MallocngIface MallocngBlock mkMallocngIfaceGib2
)
open VerifiedLibraries.RustStd (rustAllocSym rawVecMinNonZeroCap rawVecGrowCapGen rawVecGrowCapGen_ge_req)
open CryptoVerification.LibsignalProtoCodec (WireType decodeVarint mergeBytes)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Wire.Spec (WireSatisfiesModule WireLoadedCtx)
open LibsignalBinary.Proofs.Spqr.Varint (spqrDecodeVarintSlowSym decodeVarintSlowAtom)
open LibsignalBinary.Proofs.Protocol.Placement (
  ProtocolPlacementCore ProtocolAllocDropCtx
)
open LibsignalBinary.Proofs.Protocol.CodecsCoreCtx (ProtocolCodecsCoreNoTryFromCtx)
open LibsignalBinary.Proofs.Protocol.DefsLayout (RustVecU8Own)
open LibsignalBinary.Proofs.Protocol.DefsSpecsWire (
  ProtocolExtWire promotableEvenDropInlineCallSpec
)
open LibsignalBinary.Proofs.Protocol.CodecsProstSpecs (
  prostBytesMergeVecAtom prostBytesMergeSubStack ProstBufCursorOwn ProstDecodeErr0Own ProtocolProstPrimitives
)
open LibsignalBinary.Proofs.Protocol.CodecsProst4 (DecodeVarintSlowOk)
open LibsignalBinary.Proofs.Protocol.SessionMerge1a (PROTO_LEN_CAP)
open LibsignalBinary.Proofs.Protocol.SessionMerge2a (ProtocolMergeExtDeps)
open LibsignalBinary.Proofs.Protocol.CodecsProst9 (mergeBytes_of_ok)
open LibsignalBinary.Proofs.Protocol.CodecsProst10 (
  BmVecCapOwn bmVecCapOwn_to_own bmEvenDropStepSpec bmReserveStepSpec BytesMergeAppendOps
)
open LibsignalBinary.Proofs.Protocol.CodecsProst11 (
  bmAllocStepSpec BytesMergePosPlan BytesMergeBackend prostBytesMergeVecGenSpec
  drop_offset_of_decodeVarint_some
)
open LibsignalBinary.Proofs.Protocol.CodecsProst12 (prost_bytes_merge_vec_gen_atom_ok)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (
  poolAllocPhys bytesValPoolPhys bytesValPoolSlots64 bytesMergePoolPhys bytesMergePoolSlots64
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (
  DeserHeap0 deserHeap0_mono deserHeap0_lend deserPoolHeap_absorb mkDeserPoolIface
  protocolExtWire_deser decodeVarintSlowOk_deser
  protocolProstPrimitives_deser protocolMergeExtDeps_deser
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a (
  rdlAllocDeserReqSpec rust_alloc_deserHeap0_sym_ok
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c2 (
  doReservePoolFreshU8Spec doReservePoolGrowU8Spec
  proto_do_reserve_pool_fresh_u8_atom_ok proto_do_reserve_pool_grow_u8_atom_ok
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c3 (
  DeserErr deserPoolHeap_to_err mallocPhysCost_72_le
  bytesValPool_alloc_only bytesValPool_alloc_and_reserve
  prostBytesMergeSubStack_deser_eq prostBytesMergePoolSpec
)

attribute [local irreducible] RustVecU8Own ProstDecodeErr0Own

/-! ## 1. `DeserExtDeps` Lifting Bundle -/

/-- Bundle of external `Wire` + `Spqr.Varint` + `ProtocolCodecsCoreNoTryFromCtx` dependencies
liftable to any `mkDeserPoolIface`. -/
structure DeserExtDeps (onExit : ProcessOutcome → Prop) (pl : LinkPlacement)
    (ctx : SepProp) [SepPersistent ctx] : Prop where
  codecs_ctx : ctx ⊢ ProtocolCodecsCoreNoTryFromCtx pl
  wire_mod : WireSatisfiesModule pl
  wire_ctx : ctx ⊢ WireLoadedCtx pl
  wire_base : ∃ mBase : MallocngIface onExit pl, ProtocolExtWire onExit pl ctx mBase
  code_vs : ctx ⊢ CodeAtomLoaded decodeVarintSlowAtom pl
  sym_vs : pl.symAddr spqrDecodeVarintSlowSym = pl.atomAddr decodeVarintSlowAtom.id
  ven_vs : pl.veneerAt decodeVarintSlowAtom.id 0x58 = none

theorem DeserExtDeps.extWire {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hd : DeserExtDeps onExit pl ctx)
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400 : Nat)
    (hpl : ProtocolPlacementCore pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    ProtocolExtWire onExit pl ctx
      (mkDeserPoolIface hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
        gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400) := by
  obtain ⟨_, hw⟩ := hd.wire_base
  exact protocolExtWire_deser hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400
    hw hd.wire_mod hd.wire_ctx hpl.runtime hrt hm

theorem DeserExtDeps.varintSlowOk {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hd : DeserExtDeps onExit pl ctx)
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400 : Nat)
    (hpl : ProtocolPlacementCore pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    DecodeVarintSlowOk onExit pl ctx
      (mkDeserPoolIface hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
        gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400) := by
  obtain ⟨_, hw⟩ := hd.wire_base
  exact decodeVarintSlowOk_deser hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400
    hw hd.wire_mod hd.wire_ctx hpl.runtime hrt hm hd.code_vs hd.sym_vs hd.ven_vs

theorem DeserExtDeps.prostPrimitives {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hd : DeserExtDeps onExit pl ctx)
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400 : Nat)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    ProtocolProstPrimitives onExit pl ctx
      (mkDeserPoolIface hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
        gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400) := by
  obtain ⟨_, hw⟩ := hd.wire_base
  exact protocolProstPrimitives_deser hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400
    hpl hd.codecs_ctx halloc hrt hm hw hd.wire_mod hd.wire_ctx hd.code_vs hd.sym_vs hd.ven_vs

theorem DeserExtDeps.mergeExtDeps {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (hd : DeserExtDeps onExit pl ctx)
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400 : Nat)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    ProtocolMergeExtDeps onExit pl ctx
      (mkDeserPoolIface hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
        gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400) := by
  obtain ⟨_, hw⟩ := hd.wire_base
  exact protocolMergeExtDeps_deser hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    gid0 ma0 m0 paFloor saFloor bPhys bSlots remPhys remSlots6400
    hpl hd.codecs_ctx halloc hrt hm hw hd.wire_mod hd.wire_ctx hd.code_vs hd.sym_vs hd.ven_vs

/-! ## 2. Top-Level `prost_bytes_merge_pool_atom_ok` via Unified `CodecsProst12` -/

private theorem pool_drop_step {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (gid0 ma0 m0 paFloor saFloor remPIn remSIn remPOut remSOut : Nat)
    (fnDropEven dataVal slicePtr : BitVec 64) (len : Nat)
    (hmonoP : remPOut ≤ remPIn) (hmonoS : remSOut ≤ remSIn)
    (hdrop : AbiCallOk onExit fnDropEven ctx
      (promotableEvenDropInlineCallSpec
        (mkDeserPoolIface hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
          gid0 ma0 m0 paFloor saFloor 0 0 remPOut remSOut).Heap
        (MallocngBlock γ) (48 + 1680) dataVal slicePtr len 0 0 0)) :
    AbiCallOk onExit fnDropEven ctx
      (bmEvenDropStepSpec
        (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPIn remSIn)
        (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPOut remSOut)
        (MallocngBlock γ) 5136 dataVal slicePtr len 0) :=
  AbiCallOk.conseq (by decide : 48 + 1680 ≤ 5136)
    (fun _ => by
      dsimp only [bmEvenDropStepSpec, promotableEvenDropInlineCallSpec]
      rw [PoolAlloc5c1.mkDeserPoolIface_heap]
      refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ => ?_
      refine pure_sepConj_intro_left ⟨h1, h2, h3, h4, h6, h5, h7, h8, h9⟩ ?_
      have hm := deserHeap0_mono γ pl (gid0 := gid0) (ma0 := ma0) (m0 := m0)
        (paFloor := paFloor) (saFloor := saFloor) hmonoP hmonoS
      sep_rw [hm]; unfold DeserHeap0; sep_perm)
    (fun _ _ => by
      dsimp only [bmEvenDropStepSpec, promotableEvenDropInlineCallSpec]
      rw [PoolAlloc5c1.mkDeserPoolIface_heap]
      exact deserPoolHeap_absorb γ pl (Nat.zero_le _) (Nat.zero_le _))
    hdrop

/-- Top-level `.gib2` pooled `AbiCallOk` contract for `prostBytesMergeVecAtom` (`P038`, `248i`). -/
theorem prost_bytes_merge_pool_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hd : DeserExtDeps onExit pl ctx)
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (wt : WireType) (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldBs bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hpl : ProtocolPlacementCore pl) (halloc : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    AbiCallOk onExit (pl.atomAddr prostBytesMergeVecAtom.id) ctx
      (prostBytesMergePoolSpec γ pl wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs
        gid0 ma0 m0 paFloor saFloor remPhys remSlots6400) := by
  let mErr := mkDeserPoolIface hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    gid0 ma0 m0 paFloor saFloor 1200000 36 remPhys remSlots6400
  have hwErr := hd.extWire hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    gid0 ma0 m0 paFloor saFloor 1200000 36 remPhys remSlots6400 hpl hrt hm
  have hslowErr := hd.varintSlowOk hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    gid0 ma0 m0 paFloor saFloor 1200000 36 remPhys remSlots6400 hpl hrt hm
  have hsub_eq : prostBytesMergeSubStack mErr = 5136 :=
    prostBytesMergeSubStack_deser_eq hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      gid0 ma0 m0 paFloor saFloor 1200000 36 remPhys remSlots6400
  have hblk_eq : mErr.Block = MallocngBlock γ := PoolAlloc5c1.mkDeserPoolIface_block ..
  obtain ⟨hm72_p, hm72_s⟩ := mallocPhysCost_72_le
  let remPOut := remPhys - bytesMergePoolPhys wt bs
  let remSOut := remSlots6400 - 100 * bytesMergePoolSlots64 wt bs
  let heapIn := DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  let heapOut := DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPOut remSOut
  let heapErr := DeserErr γ pl gid0 ma0 m0 paFloor saFloor 1200000 36
  let mOut := mkDeserPoolIface hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    gid0 ma0 m0 paFloor saFloor 0 0 remPOut remSOut
  have hwOut := hd.extWire hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    gid0 ma0 m0 paFloor saFloor 0 0 remPOut remSOut hpl hrt hm
  obtain ⟨_, _, vtEven, fnDropEven, _, hvt_even, _, hfrom_even, _, hdrop_even⟩ :=
    hwOut.bytes_empty_and_even
  intro rb cap hsp hstack
  dsimp only [prostBytesMergePoolSpec]
  refine Reaches.mono_pre (show _ ⊢
      ⌜rb.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧ rb.x1 = vecPtr ∧ rb.x2 = bufPtrPtr ∧
        bs.length ≤ PROTO_LEN_CAP ∧ bytesMergePoolPhys wt bs ≤ remPhys ∧
        100 * bytesMergePoolSlots64 wt bs ≤ remSlots6400⌝ ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        RustVecU8Own (MallocngBlock γ) vecPtr .full oldBs ∗
        ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗ ptsTo dataPtr dq bs ∗ heapIn)
      by sep_perm) ?_
  refine Reaches.pure_left fun ⟨hx0_wt, hx1, hx2, hbs_cap, hpa_in, hsa_in⟩ => ?_
  have hvec_eq : RustVecU8Own (MallocngBlock γ) vecPtr .full oldBs =
      ∃ₛ oldCap, BmVecCapOwn (MallocngBlock γ) vecPtr .full oldCap oldBs := by
    unfold RustVecU8Own BmVecCapOwn; rfl
  refine Reaches.mono_pre (show _ ⊢
      (∃ₛ oldCap, BmVecCapOwn (MallocngBlock γ) vecPtr .full oldCap oldBs) ∗
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
        ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗ ptsTo dataPtr dq bs ∗ heapIn)
      by rw [← hvec_eq]; sep_perm) ?_
  rw [AtomSep.sepExists_sepConj_left]
  refine Reaches.exists_left fun oldCap => ?_
  have hcap_val : PROTO_LEN_CAP = 67108864 := rfl
  let B : BytesMergeBackend ctx mErr wt vecPtr oldCap bs heapIn (fun _ => heapOut) heapErr := {
    paErr := 1200000
    saErr := 36
    hpaErr := hm72_p
    hsaErr := hm72_s
    hwireErr := hwErr
    h_to_err := by
      dsimp only [mErr, heapIn]; rw [PoolAlloc5c1.mkDeserPoolIface_heap]
      exact deserHeap0_lend γ pl (by decide) (by decide)
    h_from_err := by
      dsimp only [mErr, heapIn]; rw [PoolAlloc5c1.mkDeserPoolIface_heap]
      exact deserPoolHeap_absorb γ pl (Nat.le_refl _) (Nat.le_refl _)
    h_err_out := fun _ _ _ _ => by
      dsimp only [mErr, heapErr]; rw [PoolAlloc5c1.mkDeserPoolIface_heap]
      exact deserPoolHeap_to_err γ pl (Nat.le_refl _) (Nat.le_refl _)
    h_zero_heap := deserHeap0_mono γ pl (Nat.sub_le _ _) (Nat.sub_le _ _)
    pos_plan := fun hwt len rest hdec hlen_ne hlen_le => by
      subst hwt
      obtain ⟨_, hrest_drop⟩ := drop_offset_of_decodeVarint_some hdec
      have hr_le : rest.length ≤ bs.length := by rw [hrest_drop, List.length_drop]; omega
      have hlen_pos : 1 ≤ len.toNat := by
        by_contra h0; apply hlen_ne; apply BitVec.eq_of_toNat_eq; change len.toNat = 0; omega
      have hnotlt : ¬rest.length < len.toNat := by omega
      have hp_eq : bytesMergePoolPhys .lengthDelimited bs = bytesValPoolPhys len.toNat := by
        unfold bytesMergePoolPhys; simp [hdec, hnotlt]
      have hs_eq : bytesMergePoolSlots64 .lengthDelimited bs = bytesValPoolSlots64 len.toNat := by
        unfold bytesMergePoolSlots64; simp [hdec, hnotlt]
      obtain ⟨hp_only, hs_only⟩ := bytesValPool_alloc_only hlen_pos
      let remPAfter := remPhys - poolAllocPhys len.toNat
      let remSAfter := remSlots6400 - poolAllocSlots6400 len.toNat
      rw [hblk_eq, hsub_eq]
      exact {
        vtEven := vtEven, fnDropEven := fnDropEven, hvt_even := hvt_even, hfrom_even := hfrom_even
        heapMid1 := fun _ => DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPAfter remSAfter
        halloc_step := AbiCallOk.conseq (by decide : 4880 ≤ 5136)
          (fun _ => by
            dsimp only [bmAllocStepSpec, rdlAllocDeserReqSpec, heapIn]
            refine pure_sepConj_elim_left fun ⟨hx0', hx1'⟩ => pure_sepConj_intro_left ?_ Entails.rfl
            rw [hx0', hx1', BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : len.toNat < 2 ^ 64)]
            exact ⟨rfl, hlen_pos, by omega, by decide, hlen_pos, by omega, by omega⟩)
          (fun _ _ => by
            dsimp only [bmAllocStepSpec, rdlAllocDeserReqSpec]
            exact pure_sepConj_elim_left fun ⟨h1, h2, _, h4⟩ =>
              pure_sepConj_intro_left ⟨h1, h2, h4⟩ Entails.rfl)
          (rust_alloc_deserHeap0_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
            hpl.runtime hrt hm gid0 ma0 m0 paFloor saFloor len.toNat remPhys remSlots6400)
        append_ops := fun allocPtr _ _ _ => by
          have hdrop_out : ∀ rP rS, remPOut ≤ rP → remSOut ≤ rS →
              AbiCallOk onExit fnDropEven ctx
                (bmEvenDropStepSpec (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor rP rS) heapOut
                  (MallocngBlock γ) 5136 (allocPtr ||| 1#64) (allocPtr + len) len.toNat 0) :=
            fun rP rS hp' hs' => pool_drop_step hplM muslDeps auxvPtr pairs randPtr rand16
              secureByte γ gid0 ma0 m0 paFloor saFloor rP rS remPOut remSOut
              fnDropEven (allocPtr ||| 1#64) (allocPtr + len) len.toNat hp' hs'
              (by simpa [mOut, PoolAlloc5c1.mkDeserPoolIface_block] using
                hdrop_even (allocPtr ||| 1#64) (allocPtr + len) len.toNat 0 0 0)
          by_cases hlt : oldCap < len.toNat
          · obtain ⟨hbp_res, hbs_res⟩ := bytesValPool_alloc_and_reserve hlen_pos hlt
            set newCap := rawVecGrowCapGen 1 oldCap len.toNat
            have hm8 : rawVecMinNonZeroCap 1 = 8 := rfl
            have hnew_le : newCap ≤ 2 ^ 30 := by
              dsimp only [newCap, rawVecGrowCapGen]
              rw [hm8, Nat.max_le, Nat.max_le]; exact ⟨⟨by omega, by omega⟩, by decide⟩
            have hnew63 : newCap < 2 ^ 63 := by omega
            have hpa_nc : poolAllocPhys newCap ≤ remPAfter := by
              dsimp only [remPAfter, newCap] at *; omega
            have hsa_nc : poolAllocSlots6400 newCap ≤ remSAfter := by
              dsimp only [remSAfter, newCap] at *; omega
            have hremP_nc : remPOut ≤ remPAfter - poolAllocPhys newCap := by
              dsimp only [remPOut, remPAfter, newCap] at *; rw [hp_eq]; omega
            have hremS_nc : remSOut ≤ remSAfter - poolAllocSlots6400 newCap := by
              dsimp only [remSOut, remSAfter, newCap] at *; rw [hs_eq]; omega
            refine .grow hlt hnew63 heapOut (fun oldPtr hvec16 _ holdNe _ => ?_)
              (hdrop_out remPOut remSOut (Nat.le_refl _) (Nat.le_refl _))
            by_cases hc0 : oldCap = 0
            · subst hc0
              refine AbiCallOk.conseq (by decide : 112 + 4880 ≤ 5136)
                (fun rb' => by
                  dsimp only [bmReserveStepSpec, doReservePoolFreshU8Spec]
                  simp only [↓reduceIte, emp_sepConj]
                  refine pure_sepConj_elim_left fun ⟨hx0', hx1', hx2', hx3', hx4'⟩ => ?_
                  have hsum : rb'.x1.toNat + rb'.x2.toNat = len.toNat := by
                    rw [hx1', hx2']; simp [BitVec.toNat_ofNat]
                  exact pure_sepConj_intro_left ⟨hx0', hvec16, hx3', hx4', by omega, by rw [hsum],
                    hnew_le, hpa_nc, hsa_nc⟩ Entails.rfl)
                (fun _ _ => by
                  dsimp only [bmReserveStepSpec, doReservePoolFreshU8Spec, heapOut]
                  refine sepExists_mono fun _ => pure_sepConj_elim_left fun ⟨h1, h2, _, h4⟩ =>
                    pure_sepConj_intro_left ⟨h1, h2, h4⟩ ?_
                  have hmono := deserHeap0_mono γ pl (gid0 := gid0) (ma0 := ma0) (m0 := m0)
                    (paFloor := paFloor) (saFloor := saFloor) hremP_nc hremS_nc
                  sep_rw [hmono]; sep_perm)
                (proto_do_reserve_pool_fresh_u8_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16
                  secureByte γ vecPtr oldPtr gid0 ma0 m0 paFloor saFloor newCap
                  remPAfter remSAfter hpl halloc hrt hm)
            · refine AbiCallOk.conseq (by decide : 112 + 4960 ≤ 5136)
                (fun rb' => by
                  dsimp only [bmReserveStepSpec, doReservePoolGrowU8Spec]
                  simp only [hc0, ↓reduceIte, ptsTo_nil, emp_sepConj, List.length_nil, Nat.sub_zero,
                    BitVec.add_zero]
                  refine pure_sepConj_elim_left fun ⟨hx0', hx1', hx2', hx3', hx4'⟩ => ?_
                  have hsum : rb'.x1.toNat + rb'.x2.toNat = len.toNat := by
                    rw [hx1', hx2']; simp [BitVec.toNat_ofNat]
                  exact pure_sepConj_intro_left ⟨hx0', hvec16, hx3', hx4', by omega, by omega,
                    holdNe, Nat.zero_le _, by omega, by rw [hsum], hnew_le, hpa_nc, hsa_nc⟩
                    (by sep_perm))
                (fun _ _ => by
                  dsimp only [bmReserveStepSpec, doReservePoolGrowU8Spec, heapOut]
                  simp only [ptsTo_nil, emp_sepConj, List.length_nil, Nat.sub_zero, BitVec.add_zero]
                  refine sepExists_mono fun _ => pure_sepConj_elim_left fun ⟨h1, h2, _, h4⟩ =>
                    pure_sepConj_intro_left ⟨h1, h2, h4⟩ ?_
                  have hmono := deserHeap0_mono γ pl (gid0 := gid0) (ma0 := ma0) (m0 := m0)
                    (paFloor := paFloor) (saFloor := saFloor) hremP_nc hremS_nc
                  sep_rw [hmono]; sep_perm)
                (proto_do_reserve_pool_grow_u8_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16
                  secureByte γ vecPtr oldPtr [] gid0 ma0 m0 paFloor saFloor oldCap newCap
                  remPAfter remSAfter hpl halloc hrt hm)
          · exact .fits (by omega) (hdrop_out remPAfter remSAfter (by omega) (by omega))
      }
  }
  have hgen := prost_bytes_merge_vec_gen_atom_ok mErr wt vecPtr bufPtrPtr slicePtr dataPtr dq
    oldBs bs oldCap heapIn (fun _ => heapOut) heapErr B hpl hd.codecs_ctx hrt hslowErr
    rb cap hsp (by dsimp only [prostBytesMergeVecGenSpec]; rw [hsub_eq]; exact hstack)
  dsimp only [prostBytesMergeVecGenSpec] at hgen
  rw [hblk_eq] at hgen
  refine Reaches.mono_pre ?_ (Reaches.mono_post ?_ hgen)
  · refine Entails.trans (show _ ⊢ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap) ∗
        (BmVecCapOwn (MallocngBlock γ) vecPtr .full oldCap oldBs ∗
          ProstBufCursorOwn bufPtrPtr slicePtr dataPtr bs ∗ ptsTo dataPtr dq bs ∗ heapIn)
        by sep_perm) ?_
    refine Entails.trans (sepConj_mono_right _ (pure_sepConj_intro_left
      (φ := rb.x0.truncate 8 = BitVec.ofNat 8 wt.toNat ∧ rb.x1 = vecPtr ∧ rb.x2 = bufPtrPtr ∧ bs.length < 2 ^ 62)
      ⟨hx0_wt, hx1, hx2, by omega⟩ Entails.rfl)) ?_
    sep_perm
  · intro pc'
    refine sepConj_mono_right _ (sepExists_mono fun rb' =>
      sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_)))
    cases mergeBytes wt bs with
    | none => exact Entails.rfl
    | some p =>
      obtain ⟨valBs, _⟩ := p; dsimp only [heapOut, remPOut, remSOut]
      refine pure_sepConj_elim_left fun hx0' => pure_sepConj_intro_left hx0' ?_
      sep_rw [bmVecCapOwn_to_own (block := MallocngBlock γ) (hdrPtr := vecPtr) (bs := valBs)]
      exact Entails.rfl

end LibsignalBinary.Proofs.Protocol.PoolAlloc5c3b
