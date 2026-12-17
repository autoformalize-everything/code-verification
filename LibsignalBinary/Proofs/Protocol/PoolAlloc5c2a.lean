/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Runtime.Defs -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AllocGrow -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5c2 -- proof-setup: allow-public-import
import LibsignalBinary.Proofs.Protocol.RawVecGenBase
import ProofLib.ABI.FrameAuto

/-!
# Pooled `RawVec<{Chain, MessageKey, Vec<u8>}>::grow_one` Contracts (`Protocol.PoolAlloc5c2a`)

Part of [LibsignalBinary](../../../README.md).

Instantiates `RawVecGenBase` on `DeserHeap0` for `growOneChainSym`,
`growOneMessageKeySym`, and `growOneVecU8Sym`.
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.PoolAlloc5c2a

open Arm64 (USER_VA_LIMIT)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Entails GName AbiSpec AbiCallOk
  ptsTo ptsToU64 ptsToUninit pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt)
open VerifiedLibraries.Mallocng (MallocngPlacement MallocngBlock mkMallocngIfaceGib2)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Runtime.Defs (growOneVecU8Sym)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolAllocDropCtx)
open LibsignalBinary.Proofs.Protocol.AllocGrow (
  growOneChainAtom growOneChainSym growOneMessageKeySym rawVecGrowOneCap
)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c2 (
  proto_fg_fresh_deserHeap0_ok std_fg_fresh_deserHeap0_ok
  proto_fg_realloc_deserHeap0_ok std_fg_realloc_deserHeap0_ok
)
open LibsignalBinary.Proofs.Protocol.RawVecGenBase (
  abiCallOk_pure_guard rvGrowOneFreshSpec rvGrowOneGrowSpec
  grow_one_104_fresh_gen_ok grow_one_104_grow_gen_ok
  grow_one_24_fresh_gen_ok grow_one_24_grow_gen_ok
)

@[expose] def growOneElemPoolFreshSpec (γ : GName) (pl : LinkPlacement)
    (selfPtr oldPtr : BitVec 64)
    (elemSize gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 112 + 4880
  pre := fun rb =>
    let newReq := elemSize * 4
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ 8 ≤ newReq ∧ newReq ≤ 2 ^ 30 ∧
      poolAllocPhys newReq ≤ remPhys ∧ poolAllocSlots6400 newReq ≤ remSlots6400⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    let newReq := elemSize * 4
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full 4#64 ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr newReq ∗ MallocngBlock γ newPtr newReq ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - poolAllocPhys newReq) (remSlots6400 - poolAllocSlots6400 newReq)

#derive_abi_frames growOneElemPoolFreshSpec

@[expose] def growOneElemPoolGrowSpec (γ : GName) (pl : LinkPlacement)
    (selfPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (elemSize oldCap gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 112 + 4960
  pre := fun rb =>
    let oldReq := elemSize * oldCap
    let newCap := rawVecGrowOneCap oldCap
    let newReq := elemSize * newCap
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ 1 ≤ oldCap ∧ oldPtr ≠ 0#64 ∧
      bs.length ≤ oldReq ∧ 8 ≤ elemSize ∧ newReq ≤ 2 ^ 30 ∧
      poolAllocPhys newReq ≤ remPhys ∧ poolAllocSlots6400 newReq ≤ remSlots6400⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldReq - bs.length) ∗
    MallocngBlock γ oldPtr oldReq ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    let newCap := rawVecGrowOneCap oldCap
    let newReq := elemSize * newCap
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newReq ≤ USER_VA_LIMIT ∧ newPtr.toNat + newReq ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗ ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newReq - bs.length) ∗
      MallocngBlock γ newPtr newReq ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - poolAllocPhys newReq) (remSlots6400 - poolAllocSlots6400 newReq)

#derive_abi_frames growOneElemPoolGrowSpec

theorem grow_one_104_pool_fresh_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (selfPtr oldPtr : BitVec 64) (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hpl : ProtocolPlacementCore pl) (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    AbiCallOk onExit (pl.atomAddr growOneChainAtom.id) ctx
      (growOneElemPoolFreshSpec γ pl selfPtr oldPtr 104 gid0 ma0 m0 paFloor saFloor
        remPhys remSlots6400) :=
  abiCallOk_pure_guard
    (s2 := rvGrowOneFreshSpec (MallocngBlock γ) selfPtr oldPtr 104 4880
      (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
      (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - poolAllocPhys 416) (remSlots6400 - poolAllocSlots6400 416)))
    (φ := poolAllocPhys 416 ≤ remPhys ∧ poolAllocSlots6400 416 ≤ remSlots6400)
    (Nat.le_refl _)
    (fun _ => by
      dsimp only [growOneElemPoolFreshSpec, rvGrowOneFreshSpec]
      refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, hpa, hsa⟩ =>
        pure_sepConj_intro_left ⟨hpa, hsa⟩ (pure_sepConj_intro_left ⟨h1, h2, h3, h4⟩ Entails.rfl))
    (fun _ _ _ => Entails.rfl)
    (fun ⟨hpa, hsa⟩ => grow_one_104_fresh_gen_ok (MallocngBlock γ) selfPtr oldPtr 4880 _ _
      hpl halloc_ctx fun outPtr =>
        proto_fg_fresh_deserHeap0_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
          outPtr gid0 ma0 m0 paFloor saFloor 416 remPhys remSlots6400 hpl halloc_ctx hrt hm hpa hsa)

theorem grow_one_chain_pool_fresh_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (selfPtr oldPtr : BitVec 64) (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hpl : ProtocolPlacementCore pl) (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    AbiCallOk onExit (pl.symAddr growOneChainSym) ctx
      (growOneElemPoolFreshSpec γ pl selfPtr oldPtr 104 gid0 ma0 m0 paFloor saFloor
        remPhys remSlots6400) := by
  rw [growOneChainSym, hpl.sym_27]
  exact grow_one_104_pool_fresh_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    selfPtr oldPtr gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 hpl halloc_ctx hrt hm

theorem grow_one_message_key_pool_fresh_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (selfPtr oldPtr : BitVec 64) (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hpl : ProtocolPlacementCore pl) (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    AbiCallOk onExit (pl.symAddr growOneMessageKeySym) ctx
      (growOneElemPoolFreshSpec γ pl selfPtr oldPtr 104 gid0 ma0 m0 paFloor saFloor
        remPhys remSlots6400) := by
  rw [growOneMessageKeySym, hpl.sym_28]
  exact grow_one_104_pool_fresh_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    selfPtr oldPtr gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 hpl halloc_ctx hrt hm

theorem grow_one_104_pool_grow_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (selfPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (oldCap gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hpl : ProtocolPlacementCore pl) (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    AbiCallOk onExit (pl.atomAddr growOneChainAtom.id) ctx
      (growOneElemPoolGrowSpec γ pl selfPtr oldPtr bs 104 oldCap gid0 ma0 m0 paFloor saFloor
        remPhys remSlots6400) :=
  abiCallOk_pure_guard
    (s2 := rvGrowOneGrowSpec (MallocngBlock γ) selfPtr oldPtr bs 104 oldCap 4960
      (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
      (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - poolAllocPhys (104 * rawVecGrowOneCap oldCap))
        (remSlots6400 - poolAllocSlots6400 (104 * rawVecGrowOneCap oldCap))))
    (φ := poolAllocPhys (104 * rawVecGrowOneCap oldCap) ≤ remPhys ∧
      poolAllocSlots6400 (104 * rawVecGrowOneCap oldCap) ≤ remSlots6400)
    (Nat.le_refl _)
    (fun _ => by
      dsimp only [growOneElemPoolGrowSpec, rvGrowOneGrowSpec]
      refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7, hpa, hsa⟩ =>
        pure_sepConj_intro_left ⟨hpa, hsa⟩
          (pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, h7⟩ Entails.rfl))
    (fun _ _ _ => Entails.rfl)
    (fun ⟨hpa, hsa⟩ => grow_one_104_grow_gen_ok (MallocngBlock γ) selfPtr oldPtr bs oldCap 4960 _ _
      hpl halloc_ctx fun outPtr =>
        proto_fg_realloc_deserHeap0_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
          outPtr oldPtr bs gid0 ma0 m0 paFloor saFloor (104 * oldCap)
          (104 * rawVecGrowOneCap oldCap) remPhys remSlots6400 hpl halloc_ctx hrt hm hpa hsa)

theorem grow_one_chain_pool_grow_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (selfPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (oldCap gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hpl : ProtocolPlacementCore pl) (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    AbiCallOk onExit (pl.symAddr growOneChainSym) ctx
      (growOneElemPoolGrowSpec γ pl selfPtr oldPtr bs 104 oldCap gid0 ma0 m0 paFloor saFloor
        remPhys remSlots6400) := by
  rw [growOneChainSym, hpl.sym_27]
  exact grow_one_104_pool_grow_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    selfPtr oldPtr bs oldCap gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 hpl halloc_ctx hrt hm

theorem grow_one_message_key_pool_grow_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (selfPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (oldCap gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hpl : ProtocolPlacementCore pl) (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    AbiCallOk onExit (pl.symAddr growOneMessageKeySym) ctx
      (growOneElemPoolGrowSpec γ pl selfPtr oldPtr bs 104 oldCap gid0 ma0 m0 paFloor saFloor
        remPhys remSlots6400) := by
  rw [growOneMessageKeySym, hpl.sym_28]
  exact grow_one_104_pool_grow_atom_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
    selfPtr oldPtr bs oldCap gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 hpl halloc_ctx hrt hm

theorem grow_one_vec_u8_pool_fresh_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (selfPtr oldPtr : BitVec 64) (gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    AbiCallOk onExit (pl.symAddr growOneVecU8Sym) ctx
      (growOneElemPoolFreshSpec γ pl selfPtr oldPtr 24 gid0 ma0 m0 paFloor saFloor
        remPhys remSlots6400) := by
  rw [hplR.sym_grow_one_vec_u8]
  exact abiCallOk_pure_guard
    (s2 := rvGrowOneFreshSpec (MallocngBlock γ) selfPtr oldPtr 24 4880
      (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
      (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - poolAllocPhys 96) (remSlots6400 - poolAllocSlots6400 96)))
    (φ := poolAllocPhys 96 ≤ remPhys ∧ poolAllocSlots6400 96 ≤ remSlots6400)
    (Nat.le_refl _)
    (fun _ => by
      dsimp only [growOneElemPoolFreshSpec, rvGrowOneFreshSpec]
      refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, hpa, hsa⟩ =>
        pure_sepConj_intro_left ⟨hpa, hsa⟩ (pure_sepConj_intro_left ⟨h1, h2, h3, h4⟩ Entails.rfl))
    (fun _ _ _ => Entails.rfl)
    (fun ⟨hpa, hsa⟩ => grow_one_24_fresh_gen_ok (MallocngBlock γ) selfPtr oldPtr 4880 _ _ hplR hrt
      fun outPtr => std_fg_fresh_deserHeap0_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte
        γ outPtr gid0 ma0 m0 paFloor saFloor 96 remPhys remSlots6400 hplR hrt hm hpa hsa)

theorem grow_one_vec_u8_pool_realloc_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (selfPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (oldCap gid0 ma0 m0 paFloor saFloor remPhys remSlots6400 : Nat)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    AbiCallOk onExit (pl.symAddr growOneVecU8Sym) ctx
      (growOneElemPoolGrowSpec γ pl selfPtr oldPtr bs 24 oldCap gid0 ma0 m0 paFloor saFloor
        remPhys remSlots6400) := by
  rw [hplR.sym_grow_one_vec_u8]
  exact abiCallOk_pure_guard
    (s2 := rvGrowOneGrowSpec (MallocngBlock γ) selfPtr oldPtr bs 24 oldCap 4960
      (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
      (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - poolAllocPhys (24 * rawVecGrowOneCap oldCap))
        (remSlots6400 - poolAllocSlots6400 (24 * rawVecGrowOneCap oldCap))))
    (φ := poolAllocPhys (24 * rawVecGrowOneCap oldCap) ≤ remPhys ∧
      poolAllocSlots6400 (24 * rawVecGrowOneCap oldCap) ≤ remSlots6400)
    (Nat.le_refl _)
    (fun _ => by
      dsimp only [growOneElemPoolGrowSpec, rvGrowOneGrowSpec]
      refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7, hpa, hsa⟩ =>
        pure_sepConj_intro_left ⟨hpa, hsa⟩
          (pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, h7⟩ Entails.rfl))
    (fun _ _ _ => Entails.rfl)
    (fun ⟨hpa, hsa⟩ => grow_one_24_grow_gen_ok (MallocngBlock γ) selfPtr oldPtr bs oldCap 4960 _ _
      hplR hrt fun outPtr =>
        std_fg_realloc_deserHeap0_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
          outPtr oldPtr bs gid0 ma0 m0 paFloor saFloor (24 * oldCap)
          (24 * rawVecGrowOneCap oldCap) remPhys remSlots6400 hplR hrt hm hpa hsa)

end LibsignalBinary.Proofs.Protocol.PoolAlloc5c2a
