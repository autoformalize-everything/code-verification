/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import VerifiedLibraries.RustStd
public import VerifiedLibraries.Mallocng
public import LibsignalBinary.Proofs.Runtime.Spec -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.Placement -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.AllocGrow -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a -- proof-setup: allow-public-import
public import LibsignalBinary.Proofs.Protocol.RawVecGenBase
import LibsignalBinary.Proofs.Common.AtomSepHoareBase
import ProofLib.ABI.FrameAuto

/-!
# Pooled `RawVecInner::finish_grow` & `do_reserve_and_handle` (`Protocol.PoolAlloc5c2`)

Part of [LibsignalBinary](../../../README.md).

Instantiates `RawVecGenBase` on `DeserHeap0` for `protoDoReserveAtom` (`u8`) and
`RawVecInner::finish_grow` (`protoFinishGrowAtom` / `stdFinishGrowAtom`).
-/

set_option autoImplicit false

public section

namespace LibsignalBinary.Proofs.Protocol.PoolAlloc5c2

open Arm64 (USER_VA_LIMIT leBytes64)
open Arm64.Process (ProcessOutcome)
open AtomSep (
  SepProp SepPersistent Entails GName AbiSpec AbiCallOk
  ptsTo ptsToU64 ptsToUninit pure_sepConj_elim_left pure_sepConj_intro_left
)
open AtomSep.ObjLink (LinkPlacement)
open VerifiedLibraries.MuslRust (MuslAllocVmaDepsIfaceAt)
open VerifiedLibraries.Mallocng (MallocngPlacement MallocngBlock mkMallocngIfaceGib2)
open VerifiedLibraries.RustStd (rustAllocSym rustReallocSym rawVecGrowCapGen)
open LibsignalBinary.Proofs.Runtime.Spec (RuntimePlacement RuntimeLoadedCtx)
open LibsignalBinary.Proofs.Protocol.Placement (ProtocolPlacementCore ProtocolAllocDropCtx)
open LibsignalBinary.Proofs.Protocol.AllocGrow (protoFinishGrowAtom protoDoReserveAtom)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5a (poolAllocPhys)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5d (poolAllocSlots6400)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1 (DeserHeap0)
open LibsignalBinary.Proofs.Protocol.PoolAlloc5c1a (
  rdlAllocDeserReqSpec rdlReallocDeserReqSpec
  rust_alloc_deserHeap0_sym_ok rust_realloc_deserHeap0_sym_ok
)
open LibsignalBinary.Proofs.Protocol.RawVecGenBase (
  stdFinishGrowAtom abiCallOk_pure_guard
  rvAllocStepSpec rvReallocStepSpec rvFinishGrowFreshSpec rvFinishGrowReallocSpec
  rvDoReserveFreshU8Spec rvDoReserveGrowU8Spec
  proto_fg_fresh_gen_ok std_fg_fresh_gen_ok proto_fg_realloc_gen_ok std_fg_realloc_gen_ok
  proto_do_reserve_fresh_u8_gen_ok proto_do_reserve_grow_u8_gen_ok
)

theorem ptsToU64_pair_eq (p w0 w1 : BitVec 64) :
    (ptsToU64 p .full w0 ∗ ptsToU64 (p + 8#64) .full w1) =
      ptsTo p .full (leBytes64 w0 ++ leBytes64 w1) :=
  LibsignalBinary.Proofs.Common.AtomSepHoareBase.ptsToU64_pair_eq p w0 w1

private theorem rv_alloc_deserHeap0_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400 : Nat)
    (hpa : poolAllocPhys req ≤ remPhys) (hsa : poolAllocSlots6400 req ≤ remSlots6400) :
    AbiCallOk onExit (pl.symAddr rustAllocSym) ctx
      (rvAllocStepSpec (MallocngBlock γ) 4880 req
        (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
        (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - poolAllocPhys req) (remSlots6400 - poolAllocSlots6400 req))) :=
  AbiCallOk.conseq (spec := rdlAllocDeserReqSpec γ pl gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400)
    (Nat.le_refl _)
    (fun _ => by
      dsimp only [rvAllocStepSpec, rdlAllocDeserReqSpec]
      refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5⟩ =>
        pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, hpa, hsa⟩ Entails.rfl)
    (fun _ _ => Entails.rfl)
    (rust_alloc_deserHeap0_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      hplR hrt hm gid0 ma0 m0 paFloor saFloor req remPhys remSlots6400)

private theorem rv_realloc_deserHeap0_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (oldPtr : BitVec 64) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor oldReq newReq remPhys remSlots6400 : Nat)
    (hpa : poolAllocPhys newReq ≤ remPhys) (hsa : poolAllocSlots6400 newReq ≤ remSlots6400) :
    AbiCallOk onExit (pl.symAddr rustReallocSym) ctx
      (rvReallocStepSpec (MallocngBlock γ) 4960 oldPtr bs oldReq newReq
        (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
        (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - poolAllocPhys newReq) (remSlots6400 - poolAllocSlots6400 newReq))) :=
  AbiCallOk.conseq (spec := rdlReallocDeserReqSpec γ pl oldPtr bs gid0 ma0 m0 paFloor saFloor oldReq newReq remPhys remSlots6400)
    (Nat.le_refl _)
    (fun _ => by
      dsimp only [rvReallocStepSpec, rdlReallocDeserReqSpec]
      refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ =>
        pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hpa, hsa⟩ Entails.rfl)
    (fun _ _ => Entails.rfl)
    (rust_realloc_deserHeap0_sym_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      hplR hrt hm oldPtr bs gid0 ma0 m0 paFloor saFloor oldReq newReq remPhys remSlots6400)

theorem proto_fg_fresh_deserHeap0_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (outPtr : BitVec 64) (gid0 ma0 m0 paFloor saFloor newReq remPhys remSlots6400 : Nat)
    (hpl : ProtocolPlacementCore pl) (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hpa : poolAllocPhys newReq ≤ remPhys) (hsa : poolAllocSlots6400 newReq ≤ remSlots6400) :
    AbiCallOk onExit (pl.atomAddr protoFinishGrowAtom.id) ctx
      (rvFinishGrowFreshSpec (MallocngBlock γ) outPtr newReq 4880
        (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
        (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - poolAllocPhys newReq) (remSlots6400 - poolAllocSlots6400 newReq))) :=
  proto_fg_fresh_gen_ok (MallocngBlock γ) outPtr newReq 4880 _ _ hpl halloc_ctx hrt (by decide)
    (rv_alloc_deserHeap0_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      hpl.runtime hrt hm gid0 ma0 m0 paFloor saFloor newReq remPhys remSlots6400 hpa hsa)

theorem std_fg_fresh_deserHeap0_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (outPtr : BitVec 64) (gid0 ma0 m0 paFloor saFloor newReq remPhys remSlots6400 : Nat)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hpa : poolAllocPhys newReq ≤ remPhys) (hsa : poolAllocSlots6400 newReq ≤ remSlots6400) :
    AbiCallOk onExit (pl.atomAddr stdFinishGrowAtom.id) ctx
      (rvFinishGrowFreshSpec (MallocngBlock γ) outPtr newReq 4880
        (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
        (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - poolAllocPhys newReq) (remSlots6400 - poolAllocSlots6400 newReq))) :=
  std_fg_fresh_gen_ok (MallocngBlock γ) outPtr newReq 4880 _ _ hplR hrt (by decide)
    (rv_alloc_deserHeap0_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      hplR hrt hm gid0 ma0 m0 paFloor saFloor newReq remPhys remSlots6400 hpa hsa)

theorem proto_fg_realloc_deserHeap0_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor oldReq newReq remPhys remSlots6400 : Nat)
    (hpl : ProtocolPlacementCore pl) (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hpa : poolAllocPhys newReq ≤ remPhys) (hsa : poolAllocSlots6400 newReq ≤ remSlots6400) :
    AbiCallOk onExit (pl.atomAddr protoFinishGrowAtom.id) ctx
      (rvFinishGrowReallocSpec (MallocngBlock γ) outPtr oldPtr bs oldReq newReq 4960
        (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
        (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - poolAllocPhys newReq) (remSlots6400 - poolAllocSlots6400 newReq))) :=
  proto_fg_realloc_gen_ok (MallocngBlock γ) outPtr oldPtr bs oldReq newReq 4960 _ _ hpl halloc_ctx
    (rv_realloc_deserHeap0_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      hpl.runtime hrt hm oldPtr bs gid0 ma0 m0 paFloor saFloor oldReq newReq remPhys remSlots6400 hpa hsa)

theorem std_fg_realloc_deserHeap0_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (outPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor oldReq newReq remPhys remSlots6400 : Nat)
    (hplR : RuntimePlacement pl) (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx)
    (hpa : poolAllocPhys newReq ≤ remPhys) (hsa : poolAllocSlots6400 newReq ≤ remSlots6400) :
    AbiCallOk onExit (pl.atomAddr stdFinishGrowAtom.id) ctx
      (rvFinishGrowReallocSpec (MallocngBlock γ) outPtr oldPtr bs oldReq newReq 4960
        (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
        (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
          (remPhys - poolAllocPhys newReq) (remSlots6400 - poolAllocSlots6400 newReq))) :=
  std_fg_realloc_gen_ok (MallocngBlock γ) outPtr oldPtr bs oldReq newReq 4960 _ _ hplR hrt
    (rv_realloc_deserHeap0_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
      hplR hrt hm oldPtr bs gid0 ma0 m0 paFloor saFloor oldReq newReq remPhys remSlots6400 hpa hsa)

@[expose] def doReservePoolFreshU8Spec (γ : GName) (pl : LinkPlacement)
    (selfPtr oldPtr : BitVec 64)
    (gid0 ma0 m0 paFloor saFloor newCap remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 112 + 4880
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ rb.x3 = 1#64 ∧ rb.x4 = 1#64 ∧
      rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 30 ∧
      rawVecGrowCapGen 1 0 (rb.x1.toNat + rb.x2.toNat) = newCap ∧ newCap ≤ 2 ^ 30 ∧
      poolAllocPhys newCap ≤ remPhys ∧ poolAllocSlots6400 newCap ≤ remSlots6400⌝ ∗
    ptsToU64 selfPtr .full 0#64 ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsToUninit newPtr newCap ∗ MallocngBlock γ newPtr newCap ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - poolAllocPhys newCap) (remSlots6400 - poolAllocSlots6400 newCap)

#derive_abi_frames doReservePoolFreshU8Spec

theorem proto_do_reserve_pool_fresh_u8_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (selfPtr oldPtr : BitVec 64) (gid0 ma0 m0 paFloor saFloor newCap remPhys remSlots6400 : Nat)
    (hpl : ProtocolPlacementCore pl) (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    AbiCallOk onExit (pl.atomAddr protoDoReserveAtom.id) ctx
      (doReservePoolFreshU8Spec γ pl selfPtr oldPtr gid0 ma0 m0 paFloor saFloor newCap
        remPhys remSlots6400) :=
  abiCallOk_pure_guard
    (s2 := rvDoReserveFreshU8Spec (MallocngBlock γ) selfPtr oldPtr newCap 4880
      (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
      (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - poolAllocPhys newCap) (remSlots6400 - poolAllocSlots6400 newCap)))
    (φ := poolAllocPhys newCap ≤ remPhys ∧ poolAllocSlots6400 newCap ≤ remSlots6400)
    (Nat.le_refl _)
    (fun _ => by
      dsimp only [doReservePoolFreshU8Spec, rvDoReserveFreshU8Spec]
      refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7, hpa, hsa⟩ =>
        pure_sepConj_intro_left ⟨hpa, hsa⟩
          (pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, h7⟩ Entails.rfl))
    (fun _ _ _ => Entails.rfl)
    (fun ⟨hpa, hsa⟩ => proto_do_reserve_fresh_u8_gen_ok (MallocngBlock γ) selfPtr oldPtr newCap 4880
      _ _ hpl halloc_ctx fun outPtr =>
        proto_fg_fresh_deserHeap0_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
          outPtr gid0 ma0 m0 paFloor saFloor newCap remPhys remSlots6400 hpl halloc_ctx hrt hm hpa hsa)

@[expose] def doReservePoolGrowU8Spec (γ : GName) (pl : LinkPlacement)
    (selfPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor oldCap newCap remPhys remSlots6400 : Nat) : AbiSpec where
  stackNeed := 112 + 4960
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧ rb.x3 = 1#64 ∧ rb.x4 = 1#64 ∧
      1 ≤ oldCap ∧ 2 * oldCap ≤ 2 ^ 30 ∧ oldPtr ≠ 0#64 ∧ bs.length ≤ oldCap ∧
      rb.x1.toNat + rb.x2.toNat ≤ 2 ^ 30 ∧
      rawVecGrowCapGen 1 oldCap (rb.x1.toNat + rb.x2.toNat) = newCap ∧ newCap ≤ 2 ^ 30 ∧
      poolAllocPhys newCap ≤ remPhys ∧ poolAllocSlots6400 newCap ≤ remSlots6400⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗ ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
    ptsTo oldPtr .full bs ∗ ptsToUninit (oldPtr + BitVec.ofNat 64 bs.length) (oldCap - bs.length) ∗
    MallocngBlock γ oldPtr oldCap ∗
    DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400
  post := fun _ _ =>
    ∃ₛ newPtr : BitVec 64,
      ⌜newPtr ≠ 0#64 ∧ newPtr.toNat % 16 = 0 ∧
        newPtr.toNat + newCap ≤ USER_VA_LIMIT ∧ newPtr.toNat + newCap ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗
      ptsTo newPtr .full bs ∗ ptsToUninit (newPtr + BitVec.ofNat 64 bs.length) (newCap - bs.length) ∗
      MallocngBlock γ newPtr newCap ∗
      DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - poolAllocPhys newCap) (remSlots6400 - poolAllocSlots6400 newCap)

#derive_abi_frames doReservePoolGrowU8Spec

theorem proto_do_reserve_pool_grow_u8_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (hplM : MallocngPlacement pl) (muslDeps : MuslAllocVmaDepsIfaceAt .gib2 onExit pl)
    (auxvPtr : BitVec 64) (pairs : List (BitVec 64 × BitVec 64)) (randPtr : BitVec 64)
    (rand16 : List (BitVec 8)) (secureByte : BitVec 8) (γ : GName)
    (selfPtr oldPtr : BitVec 64) (bs : List (BitVec 8))
    (gid0 ma0 m0 paFloor saFloor oldCap newCap remPhys remSlots6400 : Nat)
    (hpl : ProtocolPlacementCore pl) (halloc_ctx : ctx ⊢ ProtocolAllocDropCtx pl)
    (hrt : ctx ⊢ RuntimeLoadedCtx pl)
    (hm : ctx ⊢ (mkMallocngIfaceGib2 hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ).Ctx) :
    AbiCallOk onExit (pl.atomAddr protoDoReserveAtom.id) ctx
      (doReservePoolGrowU8Spec γ pl selfPtr oldPtr bs gid0 ma0 m0 paFloor saFloor oldCap newCap
        remPhys remSlots6400) :=
  abiCallOk_pure_guard
    (s2 := rvDoReserveGrowU8Spec (MallocngBlock γ) selfPtr oldPtr bs oldCap newCap 4960
      (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor remPhys remSlots6400)
      (DeserHeap0 γ pl gid0 ma0 m0 paFloor saFloor
        (remPhys - poolAllocPhys newCap) (remSlots6400 - poolAllocSlots6400 newCap)))
    (φ := poolAllocPhys newCap ≤ remPhys ∧ poolAllocSlots6400 newCap ≤ remSlots6400)
    (Nat.le_refl _)
    (fun _ => by
      dsimp only [doReservePoolGrowU8Spec, rvDoReserveGrowU8Spec]
      refine pure_sepConj_elim_left fun ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hpa, hsa⟩ =>
        pure_sepConj_intro_left ⟨hpa, hsa⟩
          (pure_sepConj_intro_left ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ Entails.rfl))
    (fun _ _ _ => Entails.rfl)
    (fun ⟨hpa, hsa⟩ => proto_do_reserve_grow_u8_gen_ok (MallocngBlock γ) selfPtr oldPtr bs oldCap newCap
      4960 _ _ hpl halloc_ctx fun outPtr =>
        proto_fg_realloc_deserHeap0_ok hplM muslDeps auxvPtr pairs randPtr rand16 secureByte γ
          outPtr oldPtr bs gid0 ma0 m0 paFloor saFloor oldCap newCap remPhys remSlots6400
          hpl halloc_ctx hrt hm hpa hsa)

end LibsignalBinary.Proofs.Protocol.PoolAlloc5c2
