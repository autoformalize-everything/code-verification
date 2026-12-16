/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Specifications.LibsignalSpqrV1.Proto
public import LibsignalBinary.Proofs.Spqr.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoCodecDefs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.ProtoMergeBase -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc4a1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Spqr.PoolAlloc4b -- proof-setup: allow-public-import
import VerifiedLibraries.RustStd
import LibsignalBinary.Proofs.Common.AllocIfaceDefs
import LibsignalBinary.Proofs.Runtime.AllocShims
import LibsignalBinary.Proofs.Wire.BytesDefs
import LibsignalBinary.Proofs.Protocol.PoolAlloc5a
import LibsignalBinary.Proofs.Protocol.PoolAlloc5b
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1
import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a
import LibsignalBinary.Proofs.Spqr.RawVec
import LibsignalBinary.Proofs.Spqr.RawVecBase
import LibsignalBinary.Proofs.Spqr.BundleLoadedCtx
import LibsignalBinary.Proofs.Spqr.StatesDefs
import LibsignalBinary.Proofs.Spqr.ProtoPBDefs
import LibsignalBinary.Proofs.Spqr.ProtoDropInner
import LibsignalBinary.Proofs.Spqr.ProtoVarintBase
import LibsignalBinary.Proofs.Spqr.ProtoVarintBytesMerge
import LibsignalBinary.Proofs.Spqr.ProtoMergeV1State
import LibsignalBinary.Proofs.Spqr.ProtoDecodeState
import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase
import LibsignalBinary.Proofs.Spqr.ProtoDecodeStateLoop
import LibsignalBinary.Proofs.Spqr.PoolAlloc1
import LibsignalBinary.Proofs.Spqr.PoolAlloc1a
import LibsignalBinary.Proofs.Spqr.PoolAlloc4b1
import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base
import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs
import LibsignalBinary.Proofs.Spqr.AutoArm64W1S3CanonTrace
import GeneratedLean.WireAtoms

/-!
# Pooled Canonical `DeserHeap0` Instantiation of Unified `spqr::decode_state` (`AutoArm64W1S3Canon`)

Instantiates the unified `.canon`-mode `SpqrProtoCodecDepsU` and `SpqrDecodeStateDepsU` bundles
directly on `DeserHeap0` (with zero duplicated symbolic execution) and derives
`spqr_decode_state_canonical_shared_atom_ok` and `spqr_decode_state_canonical_shared_sym_ok`
matching `PoolAlloc4`'s public API.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Canon

open Arm64.Process (ProcessOutcome)
open AtomSep (
  AbiCallOk AbiSpec Dfrac Entails GName Reaches ReachesAt SepPersistent SepProp StackBelow emp
  emp_sepConj ptsTo ptsToU64 ptsToUninit ptsToUninit_zero pure_sepConj_elim_left
  pure_sepConj_intro_left regsOwn sepConj_mono_left sepConj_mono_right sepExists_elim
  sepExists_intro sepExists_sepConj_left sepExists_sepConj_right
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.Mallocng (MallocngBlock)
open VerifiedLibraries.RustStd (
  rawVecGrowCapGen rustAllocSym rustNoAllocShimSym
)
open CryptoVerification.LibsignalSpqrV1 (ChainEpochPB PqRatchetState V1State)
open CryptoVerification.LibsignalSpqrV1.Proto (
  WireType checkWireType decodeVarint mergeBytes spqrDecodeState takeExact
)
open LibsignalBinary.Generated.Wire (
  lanon_e60681f8ad92655ef3bad5a7b9d4cd97_3Atom
  rNvNtCs4UbzI4zCyis_5bytes5bytes11static_dropAtom
)
open LibsignalBinary.Proofs.Common.AllocIfaceDefs (unifiedRdlAllocSpec)
open LibsignalBinary.Proofs.Runtime.AllocShims (
  rust_dealloc_block_in_runtime_ctx rust_no_alloc_shim_in_runtime_ctx
)
open LibsignalBinary.Proofs.Wire.BytesDefs (promotableEvenDropSym promotableEvenVtableSym)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5b (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (
  DeserHeap0 deserHeap0_mono deserPoolHeap_absorb
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a (
  rdlAllocDeserReqSpec rust_alloc_deserHeap0_sym_ok
)
open LibsignalBinary.Proofs.Spqr.Defs (
  ChainEpochPBSliceOwn SpqrByteVecSliceOwn extGrowOneVecU8Sym spqrDecodeStateSym
)
open LibsignalBinary.Proofs.Spqr.RawVec (growOneChainEpochSym rawVecGrowOneCap)
open LibsignalBinary.Proofs.Spqr.RawVecBase (spqrDoReserveAtom)
open LibsignalBinary.Proofs.Spqr.BundleLoadedCtx (spqrLoaded_to_protoDropCodeCtx)
open LibsignalBinary.Proofs.Spqr.StatesDefs (dropGlueSpec)
open LibsignalBinary.Proofs.Spqr.ProtoPBDefs (V1StatePBOwn)
open LibsignalBinary.Proofs.Spqr.ProtoDropInner (drop_glue_v1_state_pb_ok)
open LibsignalBinary.Proofs.Spqr.ProtoCodecDefs (
  prostDecodeVarintSpec spqrDecodeStateSpec
)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBase (
  bytesMergeAtom decodeVarintAtom spqrBytesDropEvenSpec
)
open LibsignalBinary.Proofs.Spqr.ProtoVarintBytesMerge (prost_bytes_merge_unified_atom_ok)
open LibsignalBinary.Proofs.Spqr.ProtoMergeBase (
  decodeVarint_suffix dropOptInnerStateAtom relocatable_spqrByteVecSliceOwn spqrDecodeStateAtom
)
open LibsignalBinary.Proofs.Spqr.ProtoMergeV1State (
  ProtoMergeV1DropDepsU merge_v1_state_unified_atom_ok merge_v1_vec_le
)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeState (ProtoDecodeCodeCtx)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateBase (
  SpqrDecodeStateDepsU chainEpochGrowOneSpecU
)
open LibsignalBinary.Proofs.Spqr.ProtoDecodeStateLoop (spqr_decode_state_deps_u_ok)
open LibsignalBinary.Proofs.Spqr.PoolAlloc1 (
  deserHeap0_to_sharedPool dropGlue_deserHeap0_of_iface
  grow_one_chain_epoch_pool_fresh_sym_ok
  grow_one_vec_u8_spqr_pool_fresh_sym_ok grow_one_vec_u8_spqr_pool_grow_sym_ok
  prostDecodeVarintOkPoolSpec sharedPool_to_deserHeap0
  spqrDoReservePoolFreshSpec spqrGrowOnePoolFreshSpec spqrGrowOnePoolGrowSpec
  spqr_do_reserve_pool_fresh_atom_ok
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc4b1 (
  bytesFreshPoolPhys bytesFreshPoolPhys_ge_allocs bytesFreshPoolSlots6400
  bytesFreshPoolSlots6400_ge_allocs polyGrowStepPhys polyGrowStepSlots6400
  rawVecGrowCapGen_u8_zero
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc4b (
  PqStateCanonicalOk pqStatePoolPhys pqStatePoolSlots6400
)
open LibsignalBinary.Proofs.Spqr.PoolAlloc4a1 (SpqrDecodePoolDeps conseq_of)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Base (
  BudgetMode SpqrBytesFromVecDepsU SpqrProtoCodecDepsU
  bytesMergeCanonPhys bytesMergeCanonSlots mergeLoopCanon
  nestedByteVecGrowOneSpecU prostBytesMergeUnifiedSpec
  spqrBytesDropEvenUnifiedSpec spqrVecU8ReserveUnifiedSpec
)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3StepDefs (pqRatchetStepCanon)
open LibsignalBinary.Proofs.Spqr.AutoArm64W1S3CanonTrace (pqRatchet_mergeLoopCanon_encodeRaw)

/-! ## 1. `DeserHeap0` Leaf Codec & Allocator Hooks -/

private theorem takeExact_ok_props :
    ∀ (n : Nat) (bs hd tl : List (BitVec 8)),
      takeExact n bs = .ok (hd, tl) → n ≤ bs.length ∧ hd.length = n
  | 0, _, _, _, h => by
    simp only [takeExact, Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩; exact ⟨Nat.zero_le _, rfl⟩
  | _ + 1, [], _, _, h => by simp [takeExact] at h
  | n + 1, b :: rest, hd, tl, h => by
    simp only [takeExact, Bind.bind, Except.bind] at h
    rcases ht : takeExact n rest with _ | ⟨hd', tl'⟩
    · rw [ht] at h; nomatch h
    · rw [ht] at h; simp only [Except.ok.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      obtain ⟨h1, h2⟩ := takeExact_ok_props n rest hd' tl' ht
      exact ⟨by simp; omega, by simp [h2]⟩

section DeserHooks

variable {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
  {ctx : SepProp} [SepPersistent ctx] {γ : GName}
  (D : SpqrDecodePoolDeps onExit pl ctx γ) (gid0 ma0 m0 paFloor saFloor : Nat)

include D

private theorem deserBytesFromVecDeps :
    SpqrBytesFromVecDepsU onExit pl ctx
      (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor) (MallocngBlock γ) (fun _ => 0)
      (pl.atomAddr lanon_e60681f8ad92655ef3bad5a7b9d4cd97_3Atom.id)
      (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes11static_dropAtom.id)
      (pl.symAddr promotableEvenVtableSym) (pl.symAddr promotableEvenDropSym)
      48 (48 + 1680) := by
  let d0 := D.bytesFromVecDeps (D.env.mLend gid0 ma0 m0 paFloor saFloor 0 0 0 0)
    (D.env.hmLend gid0 ma0 m0 paFloor saFloor 0 0 0 0)
  refine
    { vt_empty_slot := d0.vt_empty_slot, vt_even_slot := d0.vt_even_slot,
      from_empty_ok := d0.from_empty_ok, from_even_ok := d0.from_even_ok,
      drop_empty_ok := d0.drop_empty_ok, drop_even_ok := fun bufPtr cap pa sa => ?_ }
  let mL := D.env.mLend gid0 ma0 m0 paFloor saFloor 0 0 pa sa
  let d := D.bytesFromVecDeps mL (D.env.hmLend gid0 ma0 m0 paFloor saFloor 0 0 pa sa)
  refine conseq_of (d.drop_even_ok bufPtr cap 0 0) (Nat.le_refl _) (fun _ => Entails.rfl) (fun _ _ => ?_)
  dsimp only [spqrBytesDropEvenSpec, spqrBytesDropEvenUnifiedSpec, mL, PoolAlloc1a.SpqrPoolEnv.mLend_heap]
  rw [Nat.add_zero]
  exact deserPoolHeap_absorb γ pl (Nat.zero_le _) (Nat.le_refl 0)

private theorem rust_alloc_deserHeap0_unified_ok (pa sa : Nat) :
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (unifiedRdlAllocSpec (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor) (MallocngBlock γ)
        (2 ^ 30) poolAllocPhys poolAllocSlots6400 pa sa 4880) := by
  intro rb cap hsp hcap
  have hcall := rust_alloc_deserHeap0_sym_ok D.env.hplM D.env.muslDeps D.env.auxvPtr D.env.pairs
    D.env.randPtr D.env.rand16 D.env.secureByte γ D.env.hplR D.env.hrt D.env.hm
    gid0 ma0 m0 paFloor saFloor rb.x0.toNat pa sa rb cap hsp hcap
  refine Reaches.mono_pre ?_ hcall
  dsimp only [unifiedRdlAllocSpec, rdlAllocDeserReqSpec]
  refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
  exact pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6⟩ =>
    pure_sepConj_intro_left ⟨rfl, h1, h2, h3, h4, h5, h6⟩ Entails.rfl

private theorem prost_decode_varint_deserHeap0_u_ok
    (bufPtrPtr slicePtr dataPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (pa sa : Nat)
    (hbs_max : bs.length ≤ 2 ^ 30) (hok : ∃ v r, decodeVarint bs = .ok (v, r)) :
    AbiCallOk onExit (pl.atomAddr decodeVarintAtom.id) ctx
      (prostDecodeVarintSpec (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor) (MallocngBlock γ)
        bufPtrPtr slicePtr dataPtr dq bs pa sa 0 0 5040) := by
  obtain ⟨v, r, hdv⟩ := hok
  refine conseq_of
    (D.decode_varint_ok bufPtrPtr slicePtr dataPtr dq bs r v gid0 ma0 m0 paFloor saFloor pa sa
      (by omega) hdv)
    (Nat.le_refl _) (fun _ => ?_) (fun _ _ => ?_)
  · dsimp only [prostDecodeVarintSpec, prostDecodeVarintOkPoolSpec]
    exact pure_sepConj_elim_left fun ⟨hx0, _, _⟩ => pure_sepConj_intro_left hx0 Entails.rfl
  · dsimp only [prostDecodeVarintSpec, prostDecodeVarintOkPoolSpec]
    rw [hdv]; exact Entails.rfl

private theorem prost_bytes_merge_deserHeap0_u_ok
    (fresh : Bool) (wt : WireType) (vecPtr bufPtrPtr slicePtr dataPtr : BitVec 64)
    (dq : Dfrac) (oldBs bs : List (BitVec 8)) (pa sa : Nat)
    (hbs_max : bs.length ≤ 2 ^ 30)
    (hcan : fresh = true ∧ ∃ newBs bs', mergeBytes wt bs = .ok (newBs, bs')) :
    AbiCallOk onExit (pl.atomAddr bytesMergeAtom.id) ctx
      (prostBytesMergeUnifiedSpec fresh (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor)
        (MallocngBlock γ) wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs pa sa
        (bytesMergeCanonPhys wt bs) (bytesMergeCanonSlots wt bs) 5264) := by
  rcases hcan with ⟨rfl, newBs, bs', hmb⟩
  have hwt : wt = .lengthDelimited := by
    unfold mergeBytes checkWireType at hmb; cases wt <;> simp [Bind.bind, Except.bind] at hmb; rfl
  subst hwt
  have ⟨len, rest, hdv, hte⟩ :
      ∃ len rest, decodeVarint bs = .ok (len, rest) ∧ takeExact len.toNat rest = .ok (newBs, bs') := by
    unfold mergeBytes checkWireType at hmb
    simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Bind.bind, Except.bind] at hmb
    rcases hd : decodeVarint bs with _ | ⟨len, rest⟩
    · rw [hd] at hmb; nomatch hmb
    · rw [hd] at hmb; exact ⟨len, rest, rfl, hmb⟩
  obtain ⟨hle_rest, hnew_len⟩ := takeExact_ok_props len.toNat rest newBs bs' hte
  have ⟨hr_lt_bs, _⟩ := decodeVarint_suffix hdv
  rw [show bytesMergeCanonPhys .lengthDelimited bs = bytesFreshPoolPhys len.toNat by
      simp only [bytesMergeCanonPhys, hmb, hnew_len],
    show bytesMergeCanonSlots .lengthDelimited bs = bytesFreshPoolSlots6400 len.toNat by
      simp only [bytesMergeCanonSlots, hmb, hnew_len]]
  refine prost_bytes_merge_unified_atom_ok
    (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor) (MallocngBlock γ) (2 ^ 30)
    poolAllocPhys poolAllocSlots6400 (fun _ => 0) true False
    (pl.atomAddr lanon_e60681f8ad92655ef3bad5a7b9d4cd97_3Atom.id)
    (pl.atomAddr rNvNtCs4UbzI4zCyis_5bytes5bytes11static_dropAtom.id)
    (pl.symAddr promotableEvenVtableSym) (pl.symAddr promotableEvenDropSym)
    48 (48 + 1680) 5040 4880 (112 + 4880) 5040
    (deserBytesFromVecDeps D gid0 ma0 m0 paFloor saFloor)
    .lengthDelimited vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs pa sa
    0 0 (poolAllocPhys (rawVecGrowCapGen 1 0 len.toNat))
    (poolAllocSlots6400 (rawVecGrowCapGen 1 0 len.toNat))
    (bytesFreshPoolPhys len.toNat) (bytesFreshPoolSlots6400 len.toNat)
    (by decide) (by decide) (by decide) (by decide) (by decide) False.elim
    (fun _ => ⟨rfl, len, rest, hdv, hle_rest⟩) ⟨Nat.zero_le _, Nat.zero_le _⟩ False.elim
    (fun len' rest' hdv' hne' _ => by
      rw [hdv] at hdv'; rcases (by simpa using hdv' : len = len' ∧ rest = rest') with ⟨rfl, rfl⟩
      have hpos : 1 ≤ len.toNat := Nat.pos_of_ne_zero fun h => hne' (BitVec.eq_of_toNat_eq h)
      exact ⟨by omega, bytesFreshPoolPhys_ge_allocs hpos, bytesFreshPoolSlots6400_ge_allocs hpos⟩)
    D.hpl.protoEncode D.varintCtx
    (prost_decode_varint_deserHeap0_u_ok D gid0 ma0 m0 paFloor saFloor
      bufPtrPtr slicePtr dataPtr dq bs pa sa hbs_max ⟨len, rest, hdv⟩)
    (rust_no_alloc_shim_in_runtime_ctx D.env.hplR D.env.hrt)
    (rust_alloc_deserHeap0_unified_ok D gid0 ma0 m0 paFloor saFloor pa sa)
    (fun len' rest' hdv' hne' _ oldPtr oldCap hold0 _ => by
      rw [hdv] at hdv'; rcases (by simpa using hdv' : len = len' ∧ rest = rest') with ⟨rfl, rfl⟩
      have hc0 := hold0 rfl; subst hc0
      have hpos : 1 ≤ len.toNat := Nat.pos_of_ne_zero fun h => hne' (BitVec.eq_of_toNat_eq h)
      have hcap_eq : rawVecGrowCapGen 1 0 len.toNat = max 8 len.toNat := rawVecGrowCapGen_u8_zero hpos
      intro rb cap hsp hcap
      dsimp only [spqrVecU8ReserveUnifiedSpec] at hcap ⊢; simp only [↓reduceIte, emp_sepConj]
      refine Reaches.mono_pre (by sep_perm : _ ⊢
        ⌜rb.x0 = vecPtr ∧ vecPtr.toNat + 16 ≤ 2 ^ 64 ∧ rb.x1 = 0#64 ∧
          rb.x2 = BitVec.ofNat 64 len.toNat ∧ rb.x3 = 1#64 ∧ rb.x4 = 1#64 ∧
          0 < 2 ^ 63 ∧ oldPtr ≠ 0#64 ∧ 0 < len.toNat ∧
          poolAllocPhys (rawVecGrowCapGen 1 0 len.toNat) ≤ pa - poolAllocPhys len.toNat ∧
          poolAllocSlots6400 (rawVecGrowCapGen 1 0 len.toNat) ≤ sa - poolAllocSlots6400 len.toNat⌝ ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp cap ∗
          ptsToU64 vecPtr .full 0#64 ∗ ptsToU64 (vecPtr + 8#64) .full oldPtr ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
            (pa - poolAllocPhys len.toNat) (sa - poolAllocSlots6400 len.toNat)))
        (Reaches.pure_left fun ⟨hx0, hv16, hx1, hx2, hx3, hx4, _, _, _, hp, hs⟩ => ?_)
      have hsum : rb.x1.toNat + rb.x2.toNat = len.toNat := by
        rw [hx1, hx2, BitVec.toNat_zero, Nat.zero_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      have hcall := spqr_do_reserve_pool_fresh_atom_ok D.env vecPtr oldPtr 1 1
        gid0 ma0 m0 paFloor saFloor (pa - poolAllocPhys len.toNat) (sa - poolAllocSlots6400 len.toNat)
        D.hpl.protoDecode.rawVec D.rawVecCtx rb cap hsp hcap
      refine Reaches.mono_post (fun _ => ?_) (Reaches.mono_pre ?_ hcall)
      · dsimp only [spqrDoReservePoolFreshSpec]; rw [hsum, Nat.one_mul]
        refine sepConj_mono_right _ (sepExists_elim fun rb' => Entails.trans ?_ (sepExists_intro _ rb'))
        refine sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _ ?_))
        refine sepExists_elim fun newPtr => pure_sepConj_elim_left fun ⟨hnz, _, _, hbd⟩ => ?_
        refine Entails.trans ?_ (sepExists_intro _ (rawVecGrowCapGen 1 0 len.toNat))
        refine Entails.trans ?_ (sepExists_intro _ newPtr)
        refine Entails.trans ?_ (sepExists_intro _
          (pa - poolAllocPhys len.toNat - poolAllocPhys (rawVecGrowCapGen 1 0 len.toNat)))
        refine Entails.trans ?_ (sepExists_intro _
          (sa - poolAllocSlots6400 len.toNat - poolAllocSlots6400 (rawVecGrowCapGen 1 0 len.toNat)))
        exact pure_sepConj_intro_left
          ⟨by rw [hcap_eq]; omega, by rw [hcap_eq]; omega, hnz, hbd, Nat.le_refl _, Nat.le_refl _⟩ Entails.rfl
      · dsimp only [spqrDoReservePoolFreshSpec]; rw [hsum, Nat.one_mul]
        exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
          (pure_sepConj_intro_left
            ⟨hx0, hv16, hx3, hx4, by decide, by decide, by decide, by rw [hcap_eq]; omega, hp, hs⟩ Entails.rfl))))
    D.memcpy_ok False.elim

private theorem nested_byte_vec_grow_one_deserHeap0_u_ok
    (hdrPtr bufPtr : BitVec 64) (vecs : List (List (BitVec 8))) (pa sa : Nat)
    (hlen_case : vecs.length = 0 ∨ vecs.length = 4 ∨ vecs.length = 8) :
    AbiCallOk onExit (pl.symAddr extGrowOneVecU8Sym) ctx
      (nestedByteVecGrowOneSpecU (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor) (MallocngBlock γ)
        hdrPtr bufPtr vecs pa sa (polyGrowStepPhys vecs.length)
        (polyGrowStepSlots6400 vecs.length) 5072) := by
  rcases hlen_case with h0 | h48
  · have hnil : vecs = [] := List.eq_nil_of_length_eq_zero h0; subst hnil
    refine conseq_of
      (grow_one_vec_u8_spqr_pool_fresh_sym_ok D.env hdrPtr bufPtr gid0 ma0 m0 paFloor saFloor pa sa)
      (by dsimp only [spqrGrowOnePoolFreshSpec, nestedByteVecGrowOneSpecU]; decide) (fun _ => ?_) (fun _ _ => ?_)
    · dsimp only [nestedByteVecGrowOneSpecU, spqrGrowOnePoolFreshSpec, List.length_nil,
        polyGrowStepPhys, polyGrowStepSlots6400]
      simp only [↓reduceIte, emp_sepConj]
      exact pure_sepConj_elim_left fun ⟨hx0, hhdr, _, _, hp, hs⟩ =>
        pure_sepConj_intro_left ⟨hx0, by omega, by decide, by decide, hp, hs⟩ Entails.rfl
    · dsimp only [nestedByteVecGrowOneSpecU, spqrGrowOnePoolFreshSpec, List.length_nil,
        rawVecGrowOneCap, polyGrowStepPhys, polyGrowStepSlots6400]
      simp only [↓reduceIte, SpqrByteVecSliceOwn, emp_sepConj, Nat.zero_mul, Nat.sub_zero, BitVec.add_zero]
      refine sepExists_elim fun newPtr => pure_sepConj_elim_left fun ⟨hnz, hal16, _, hbd⟩ => ?_
      refine Entails.trans ?_ (sepExists_intro _ newPtr)
      refine Entails.trans ?_ (sepExists_intro _ (pa - poolAllocPhys 96))
      refine Entails.trans ?_ (sepExists_intro _ (sa - poolAllocSlots6400 96))
      exact pure_sepConj_intro_left
        ⟨by decide, by decide, hnz, by omega, hbd, Nat.le_refl _, Nat.le_refl _⟩ Entails.rfl
  · let oldCap := vecs.length; let newCap := rawVecGrowOneCap oldCap
    have hcost_p : polyGrowStepPhys oldCap = poolAllocPhys (24 * newCap) := by
      rcases h48 with h | h <;> (dsimp only [oldCap, newCap]; rw [h]; rfl)
    have hcost_s : polyGrowStepSlots6400 oldCap = poolAllocSlots6400 (24 * newCap) := by
      rcases h48 with h | h <;> (dsimp only [oldCap, newCap]; rw [h]; rfl)
    have hold_pos : 1 ≤ oldCap := by rcases h48 with h | h <;> omega
    have hne0 : oldCap ≠ 0 := by omega
    have hcap_lt : oldCap < newCap := by
      rcases h48 with h | h <;> (dsimp only [oldCap, newCap, rawVecGrowOneCap]; rw [h]; decide)
    have hreq_1g : 24 * newCap ≤ 2 ^ 30 := by
      rcases h48 with h | h <;> (dsimp only [oldCap, newCap, rawVecGrowOneCap]; rw [h]; decide)
    have hnew63 : newCap * 24 < 2 ^ 63 := by omega
    apply AbiCallOk.of_exact_stack; intro rb hsp
    dsimp only [nestedByteVecGrowOneSpecU]
    change Reaches onExit (pl.symAddr extGrowOneVecU8Sym)
      (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 5072 ∗
        ⌜rb.x0 = hdrPtr ∧ hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bufPtr ≠ 0#64 ∧
          bufPtr.toNat + oldCap * 24 ≤ 2 ^ 64 ∧
          polyGrowStepPhys oldCap ≤ pa ∧ polyGrowStepSlots6400 oldCap ≤ sa⌝ ∗
        ptsToU64 hdrPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
        (if oldCap = 0 then emp
         else SpqrByteVecSliceOwn (MallocngBlock γ) bufPtr .full vecs ∗ MallocngBlock γ bufPtr (oldCap * 24)) ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor pa sa) _
    simp only [hne0, ↓reduceIte]
    refine Reaches.mono_pre (by sep_perm : _ ⊢
      ⌜rb.x0 = hdrPtr ∧ hdrPtr.toNat + 24 ≤ 2 ^ 64 ∧ bufPtr ≠ 0#64 ∧
        bufPtr.toNat + oldCap * 24 ≤ 2 ^ 64 ∧
        polyGrowStepPhys oldCap ≤ pa ∧ polyGrowStepSlots6400 oldCap ≤ sa⌝ ∗
      (SpqrByteVecSliceOwn (MallocngBlock γ) bufPtr .full vecs ∗
        (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 5072 ∗
          ptsToU64 hdrPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
          MallocngBlock γ bufPtr (oldCap * 24) ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor pa sa)))
      (Reaches.pure_left fun ⟨hx0, hhdr, hbnz, hbbnd, hpa, hsa⟩ => ?_)
    refine Reaches.mono_pre
      (sepConj_mono_left _ (relocatable_spqrByteVecSliceOwn (MallocngBlock γ) vecs bufPtr hbbnd)) ?_
    rw [sepExists_sepConj_left]; refine Reaches.exists_left fun elemBytes => ?_
    rw [sepExists_sepConj_left]; refine Reaches.exists_left fun H => ?_
    refine Reaches.mono_pre (by sep_perm : _ ⊢
      ⌜elemBytes.length = oldCap * 24 ∧ ∀ dst : BitVec 64, dst.toNat + oldCap * 24 ≤ 2 ^ 64 →
          (ptsTo dst .full elemBytes ∗ H) ⊢ SpqrByteVecSliceOwn (MallocngBlock γ) dst .full vecs⌝ ∗
      (H ∗ (ctx ∗ regsOwn rb ∗ StackBelow rb.sp 5072 ∗
        ptsToU64 hdrPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
        ptsTo bufPtr .full elemBytes ∗ MallocngBlock γ bufPtr (oldCap * 24) ∗
        DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor pa sa)))
      (Reaches.pure_left fun ⟨helem_len, hmk⟩ => ?_)
    have hmul_comm : 24 * oldCap = oldCap * 24 := Nat.mul_comm 24 oldCap
    have hcall := (AbiCallOk.frame H
      (grow_one_vec_u8_spqr_pool_grow_sym_ok D.env hdrPtr bufPtr elemBytes oldCap
        gid0 ma0 m0 paFloor saFloor pa sa)) rb 5072 hsp (Nat.le_refl _)
    dsimp only [AbiSpec.frame, spqrGrowOnePoolGrowSpec] at hcall
    refine Reaches.mono_pre ?_ (ReachesAt.to_reaches hcall (Reaches.exists_left fun rb' => ?_))
    · have huninit0 : ptsToUninit (bufPtr + BitVec.ofNat 64 elemBytes.length) (24 * oldCap - elemBytes.length) = emp := by
        rw [helem_len, hmul_comm, Nat.sub_self, ptsToUninit_zero]
      rw [huninit0, hmul_comm]
      have hpure_in : rb.x0 = hdrPtr ∧ hdrPtr.toNat + 16 ≤ 2 ^ 64 ∧ 1 ≤ oldCap ∧ bufPtr ≠ 0#64 ∧
          elemBytes.length ≤ oldCap * 24 ∧ 2 ≤ 24 ∧ 24 * newCap ≤ 2 ^ 30 ∧
          poolAllocPhys (24 * newCap) ≤ pa ∧ poolAllocSlots6400 (24 * newCap) ≤ sa :=
        ⟨hx0, by omega, hold_pos, hbnz, by omega, by decide, hreq_1g,
          by rw [← hcost_p]; exact hpa, by rw [← hcost_s]; exact hsa⟩
      refine Entails.trans (by sep_perm : _ ⊢
        ctx ∗ regsOwn rb ∗ StackBelow rb.sp 5072 ∗
        (ptsToU64 hdrPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (hdrPtr + 8#64) .full bufPtr ∗
          ptsTo bufPtr .full elemBytes ∗ emp ∗ MallocngBlock γ bufPtr (oldCap * 24) ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor pa sa) ∗ H) ?_
      exact sepConj_mono_right _ (sepConj_mono_right _ (sepConj_mono_right _
        (sepConj_mono_left _ (pure_sepConj_intro_left hpure_in Entails.rfl))))
    · refine Reaches.mono_pre ?_ (Reaches.refl_post onExit rb.x30 _)
      apply pure_sepConj_elim_left; intro hcs
      refine pure_sepConj_intro_left rfl (Entails.trans ?_ (sepExists_intro _ rb'))
      refine pure_sepConj_intro_left hcs ?_
      rw [sepExists_sepConj_left, sepExists_sepConj_right, sepExists_sepConj_right]
      apply sepExists_elim; intro newPtr
      refine Entails.trans (by sep_perm : _ ⊢
        ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
          newPtr.toNat + 24 * newCap ≤ Arm64.USER_VA_LIMIT ∧ newPtr.toNat + 24 * newCap ≤ 2 ^ 64⌝ ∗
        (regsOwn rb' ∗ StackBelow rb.sp 5072 ∗ ptsToU64 hdrPtr .full (BitVec.ofNat 64 newCap) ∗
          ptsToU64 (hdrPtr + 8#64) .full newPtr ∗ (ptsTo newPtr .full elemBytes ∗ H) ∗
          ptsToUninit (newPtr + BitVec.ofNat 64 elemBytes.length) (24 * newCap - elemBytes.length) ∗
          MallocngBlock γ newPtr (24 * newCap) ∗
          DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
            (pa - poolAllocPhys (24 * newCap)) (sa - poolAllocSlots6400 (24 * newCap)))) ?_
      apply pure_sepConj_elim_left; rintro ⟨hnz, hal16, _, hbd⟩
      have hnew_mul : 24 * newCap = newCap * 24 := Nat.mul_comm 24 newCap
      have hsub_eq : newCap * 24 - oldCap * 24 = (newCap - oldCap) * 24 := by omega
      rw [hnew_mul] at hbd ⊢
      refine sepConj_mono_right _ (sepConj_mono_right _ ?_)
      refine Entails.trans ?_ (sepExists_intro _ newPtr)
      refine Entails.trans ?_ (sepExists_intro _ (pa - polyGrowStepPhys oldCap))
      refine Entails.trans ?_ (sepExists_intro _ (sa - polyGrowStepSlots6400 oldCap))
      refine pure_sepConj_intro_left
        ⟨hcap_lt, hnew63, hnz, by omega, hbd, Nat.le_refl _, Nat.le_refl _⟩ ?_
      rw [hcost_p, hcost_s, helem_len, hsub_eq, hnew_mul]
      refine Entails.trans (by sep_perm : _ ⊢ (ptsTo newPtr .full elemBytes ∗ H) ∗ _) ?_
      exact Entails.trans (sepConj_mono_left _ (hmk newPtr (by omega))) (by sep_perm)

private theorem chain_epoch_grow_one_deserHeap0_u_ok
    (hdrPtr bufPtr : BitVec 64) (links : List ChainEpochPB) (pa sa : Nat) (hlinks : links = []) :
    AbiCallOk onExit (pl.symAddr growOneChainEpochSym) ctx
      (chainEpochGrowOneSpecU (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor) (MallocngBlock γ)
        hdrPtr bufPtr links pa sa (poolAllocPhys 448) (poolAllocSlots6400 448) 4992) := by
  subst hlinks
  refine conseq_of
    (grow_one_chain_epoch_pool_fresh_sym_ok D.env hdrPtr bufPtr gid0 ma0 m0 paFloor saFloor pa sa
      D.hpl.protoDecode.rawVec D.rawVecCtx)
    (by dsimp only [spqrGrowOnePoolFreshSpec, chainEpochGrowOneSpecU]; decide) (fun _ => ?_) (fun _ _ => ?_)
  · dsimp only [chainEpochGrowOneSpecU, spqrGrowOnePoolFreshSpec, List.length_nil]
    simp only [↓reduceIte, emp_sepConj]
    exact pure_sepConj_elim_left fun ⟨hx0, hhdr, _, _, hp, hs⟩ =>
      pure_sepConj_intro_left ⟨hx0, by omega, by decide, by decide, hp, hs⟩ Entails.rfl
  · dsimp only [chainEpochGrowOneSpecU, spqrGrowOnePoolFreshSpec, List.length_nil]
    simp only [ChainEpochPBSliceOwn, emp_sepConj, Nat.zero_mul, Nat.sub_zero, BitVec.add_zero]
    refine sepExists_elim fun newPtr => pure_sepConj_elim_left fun ⟨hnz, hal16, _, hbd⟩ => ?_
    refine Entails.trans ?_ (sepExists_intro _ 4)
    refine Entails.trans ?_ (sepExists_intro _ newPtr)
    refine Entails.trans ?_ (sepExists_intro _ (pa - poolAllocPhys 448))
    refine Entails.trans ?_ (sepExists_intro _ (sa - poolAllocSlots6400 448))
    exact pure_sepConj_intro_left
      ⟨by decide, fun _ => rfl, by decide, hnz, by omega, hbd, Nat.le_refl _, Nat.le_refl _⟩ Entails.rfl

private theorem deserV1DropDeps :
    ProtoMergeV1DropDepsU onExit pl ctx .canon
      (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor) (MallocngBlock γ) 1776 0 0 where
  h_canon_dropInner := fun _ => by decide
  drop_opt_inner_ok := fun ptr v pa sa => by
    let m0Iface := D.env.mLend gid0 ma0 m0 paFloor saFloor 0 0 pa sa
    have hdealloc := fun p req pa0 sa0 =>
      rust_dealloc_block_in_runtime_ctx m0Iface p req pa0 sa0 D.env.hplR D.env.hrt
        (D.env.hmLend gid0 ma0 m0 paFloor saFloor 0 0 pa sa)
    have hdrop := dropGlue_deserHeap0_of_iface D.env gid0 ma0 m0 paFloor saFloor pa sa
      (drop_glue_v1_state_pb_ok m0Iface ptr v 0 0 1680 D.hpl.protoDrop
        (spqrLoaded_to_protoDropCodeCtx D.hctx) hdealloc)
    refine conseq_of hdrop (Nat.le_refl 1776) (fun _ => Entails.rfl) (fun _ _ => ?_)
    dsimp only [dropGlueSpec]
    refine sepExists_elim fun _ => pure_sepConj_elim_left fun _ => ?_
    refine Entails.trans ?_ (sepExists_intro _ pa)
    exact pure_sepConj_intro_left (Nat.le_refl pa) Entails.rfl
  drop_poly_enc_ok := fun h => nomatch h
  drop_chunked_hs_ok := fun h => nomatch h
  drop_chunked_cr_ok := fun h => nomatch h
  drop_chunked_hr_ok := fun h => nomatch h
  drop_chunked_nhr_ok := fun h => nomatch h
  drop_chunked_escr_ok := fun h => nomatch h
  drop_unchunked_cser_ok := fun h => nomatch h

/-! ## 2. Canonical `.canon` `SpqrProtoCodecDepsU` & `SpqrDecodeStateDepsU` on `DeserHeap0` -/

private noncomputable def deserCodecDeps :
    SpqrProtoCodecDepsU onExit pl ctx .canon
      (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor) (MallocngBlock γ) where
  heap_mono := fun hp hs => deserHeap0_mono γ pl hp hs
  maxWireLen := 2 ^ 30
  maxVecCap := 2 ^ 30
  h_maxWireLen_lt := by decide
  h_maxVecCap_req := fun h => nomatch h
  varintPhys := 0
  varintSlots := 0
  varintStack := 5040
  skipPhys := 0
  skipSlots := 0
  skipStack := 0
  bytesPhys := 0
  bytesSlots := 0
  bytesStack := 5264
  growVecPhys := 0
  growVecSlots := 0
  growVecStack := 5072
  allocStack := 0
  reallocStack := 0
  freeStack := 0
  h_canon_varint := fun _ => ⟨rfl, rfl⟩
  h_canon_stacks := fun _ => ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩
  h_lin_growVecStack := fun h => nomatch h
  decode_varint_ok := fun bufPtrPtr slicePtr dataPtr dq bs pa sa hlen hok =>
    prost_decode_varint_deserHeap0_u_ok D gid0 ma0 m0 paFloor saFloor
      bufPtrPtr slicePtr dataPtr dq bs pa sa hlen (hok.resolve_left (fun h => nomatch h))
  skip_field_ok := fun h => nomatch h
  bytes_merge_ok := fun fresh wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs pa sa hlen hcan =>
    prost_bytes_merge_deserHeap0_u_ok D gid0 ma0 m0 paFloor saFloor
      fresh wt vecPtr bufPtrPtr slicePtr dataPtr dq oldBs bs pa sa hlen (hcan rfl)
  err_from_ok := fun h => nomatch h
  err_push_ok := fun h => nomatch h
  grow_vec_ok := fun hdrPtr bufPtr vecs pa sa _ _ hlen_case =>
    nested_byte_vec_grow_one_deserHeap0_u_ok D gid0 ma0 m0 paFloor saFloor
      hdrPtr bufPtr vecs pa sa (hlen_case rfl)
  dealloc_ok := fun h => nomatch h

private noncomputable def deserDecodeStateDeps :
    SpqrDecodeStateDepsU onExit pl ctx .canon
      (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor) (MallocngBlock γ) where
  codec := deserCodecDeps D gid0 ma0 m0 paFloor saFloor
  maxEpochCap := 2 ^ 30
  h_maxWire_le_vec := Nat.le_refl _
  h_maxWire_le_epoch := Nat.le_refl _
  h_maxEpochCap_req := fun h => nomatch h
  growEpochPhys := 0
  growEpochSlots := 0
  growEpochStack := 4992
  dropPqStack := 0
  dropInnerStack := 0
  v1MergeStack := 6416
  h_canon_stacks := fun _ => ⟨Nat.le_refl _, Nat.le_refl _⟩
  h_lin_growEpochStack := fun h => nomatch h
  h_ro_cst8_0 := D.decodeRoCtx.h_ro_cst8_0
  h_code_ds := Entails.trans D.decodeCodeCtx (by unfold ProtoDecodeCodeCtx; sep_cancel)
  h_ven_ds := D.hpl.protoDecode.ven_ds
  h_code_cp := Entails.trans D.decodeCodeCtx (by unfold ProtoDecodeCodeCtx; sep_cancel)
  h_ven_cp := D.hpl.protoDecode.ven_cp
  h_code_ed := Entails.trans D.decodeCodeCtx (by unfold ProtoDecodeCodeCtx; sep_cancel)
  h_ven_ed := D.hpl.protoDecode.ven_ed
  memcpy_ok := D.memcpy_ok
  grow_epoch_ok := fun hdrPtr bufPtr links pa sa _ hlinks =>
    chain_epoch_grow_one_deserHeap0_u_ok D gid0 ma0 m0 paFloor saFloor
      hdrPtr bufPtr links pa sa (hlinks rfl)
  drop_pq_ok := fun h => nomatch h
  drop_opt_inner_ok := fun h => nomatch h
  merge_v1_ok := fun wt msgPtr bufPtrPtr slicePtr dataPtr dq v bs pa sa hb hv hcan =>
    merge_v1_state_unified_atom_ok (deserCodecDeps D gid0 ma0 m0 paFloor saFloor)
      1776 0 0 wt msgPtr bufPtrPtr slicePtr dataPtr dq v bs pa sa
      D.hpl.protoDecode.v1 D.mergeV1Ctx D.decodeRoCtx.v1
      (deserV1DropDeps D gid0 ma0 m0 paFloor saFloor) hb hv (fun h => nomatch h) hcan
  merge_v1_vec_le := fun hm => merge_v1_vec_le hm

/-! ## 3. Top-Level Pooled Canonical `spqr::decode_state` Contracts -/

/-- Pooled canonical `AbiCallOk` (`stackNeed := 7824`) for `spqrDecodeStateAtom` on `mShared`. -/
theorem spqr_decode_state_canonical_shared_atom_ok
    (vecHdrPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (s : PqRatchetState)
    (pa sa physNeed slotsNeed stackNeed : Nat)
    (hbs_eq : bs = PqRatchetState.encodeRaw s) (hbs_max : bs.length ≤ 2 ^ 30)
    (_hdec : spqrDecodeState bs = .ok s) (hcan : PqStateCanonicalOk s)
    (hphys : pqStatePoolPhys s ≤ physNeed)
    (hslots : (pqStatePoolSlots6400 s + 6399) / 6400 ≤ slotsNeed)
    (hstack : 7824 ≤ stackNeed) :
    AbiCallOk onExit (pl.atomAddr spqrDecodeStateAtom.id) ctx
      (spqrDecodeStateSpec (D.env.mShared gid0 ma0 m0 paFloor saFloor).Heap
        (MallocngBlock γ) vecHdrPtr sretPtr dq bs pa sa physNeed slotsNeed stackNeed) := by
  by_cases hbud : physNeed ≤ pa ∧ slotsNeed ≤ sa
  · rcases hbud with ⟨hpa_in, hsa_in⟩
    let dP := pqStatePoolPhys s; let dS := (pqStatePoolSlots6400 s + 6399) / 6400
    have htrace : mergeLoopCanon PqRatchetState.mergeField pqRatchetStepCanon
        bs.length () default bs 0 100 = some ((), dP, pqStatePoolSlots6400 s) := by
      rw [hbs_eq]; exact pqRatchet_mergeLoopCanon_encodeRaw s hcan (by rw [← hbs_eq]; omega)
    let deps := deserDecodeStateDeps D gid0 ma0 m0 (paFloor + (pa - dP)) (saFloor + (sa - dS))
    have hphys_u : deps.physNeedU bs = dP := by
      dsimp only [deps, SpqrDecodeStateDepsU.physNeedU]; rw [htrace]
    have hslots_u : deps.slotsNeedU bs = pqStatePoolSlots6400 s := by
      dsimp only [deps, SpqrDecodeStateDepsU.slotsNeedU]; rw [htrace]
    have hcall := spqr_decode_state_deps_u_ok deps vecHdrPtr sretPtr dq bs dP (6400 * dS)
      hbs_max (fun _ => by rw [htrace]; rfl)
    refine conseq_of hcall hstack (fun _ => ?_) (fun _ _ => ?_)
    · dsimp only [spqrDecodeStateSpec]; rw [hphys_u, hslots_u]
      refine pure_sepConj_elim_left fun ⟨h0, h1, h2, h3, h4, h5, h6, hp_in, hs_in⟩ => ?_
      refine pure_sepConj_intro_left ⟨h0, h1, h2, h3, h4, h5, h6, Nat.le_refl dP, by dsimp only [dS]; omega⟩ ?_
      exact sepConj_mono_right _ (sepConj_mono_right _
        (sharedPool_to_deserHeap0 D.env (Nat.le_trans hphys hp_in) (Nat.le_trans hslots hs_in)))
    · dsimp only [spqrDecodeStateSpec]
      refine sepExists_elim fun remP => sepExists_elim fun remS => pure_sepConj_elim_left fun _ => ?_
      refine Entails.trans ?_ (sepExists_intro _ (pa - dP))
      refine Entails.trans ?_ (sepExists_intro _ (sa - dS))
      refine pure_sepConj_intro_left ⟨by omega, by omega⟩ ?_
      exact sepConj_mono_right _ (sepConj_mono_right _
        (deserHeap0_to_sharedPool D.env gid0 ma0 m0 paFloor saFloor (pa - dP) (sa - dS) remP remS))
  · intro rb cap _ _
    dsimp only [spqrDecodeStateSpec]
    refine Reaches.mono_pre (by sep_perm : _ ⊢
      ⌜rb.x0 = vecHdrPtr ∧ rb.x8 = sretPtr ∧ vecHdrPtr.toNat + 24 ≤ 2 ^ 64 ∧
        vecHdrPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 352 ≤ 2 ^ 64 ∧ sretPtr.toNat % 8 = 0 ∧
        bs.length < 2 ^ 62 ∧ physNeed ≤ pa ∧ slotsNeed ≤ sa⌝ ∗ _)
      (Reaches.pure_left fun ⟨_, _, _, _, _, _, _, hp, hs⟩ => absurd ⟨hp, hs⟩ hbud)

/-- Symbol-addressed pooled canonical `AbiCallOk` (`stackNeed := 7824`) for `spqrDecodeStateSym`. -/
theorem spqr_decode_state_canonical_shared_sym_ok
    (vecHdrPtr sretPtr : BitVec 64) (dq : Dfrac) (bs : List (BitVec 8)) (s : PqRatchetState)
    (pa sa physNeed slotsNeed stackNeed : Nat)
    (hbs_eq : bs = PqRatchetState.encodeRaw s) (hbs_max : bs.length ≤ 2 ^ 30)
    (hdec : spqrDecodeState bs = .ok s) (hcan : PqStateCanonicalOk s)
    (hphys : pqStatePoolPhys s ≤ physNeed)
    (hslots : (pqStatePoolSlots6400 s + 6399) / 6400 ≤ slotsNeed)
    (hstack : 7824 ≤ stackNeed) :
    AbiCallOk onExit (pl.symAddr spqrDecodeStateSym) ctx
      (spqrDecodeStateSpec (D.env.mShared gid0 ma0 m0 paFloor saFloor).Heap
        (MallocngBlock γ) vecHdrPtr sretPtr dq bs pa sa physNeed slotsNeed stackNeed) := by
  rw [D.hpl.protoDecode.sym_ds]
  exact spqr_decode_state_canonical_shared_atom_ok D gid0 ma0 m0 paFloor saFloor
    vecHdrPtr sretPtr dq bs s pa sa physNeed slotsNeed stackNeed
    hbs_eq hbs_max hdec hcan hphys hslots hstack

end DeserHooks

end LibsignalBinary.Proofs.Spqr.AutoArm64W1S3Canon
