/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Proofs.Alloc.RawVecOwn
public import VerifiedLibraries.RustStd.Proofs.Alloc.PoolExtra
import VerifiedLibraries.RustStd.Proofs.Alloc.RawVecTemplates

/-!
# Canonical Pool-Polymorphic `RawVecInner::try_allocate_in` Proofs (`VerifiedLibraries.RustStd.Proofs.Alloc.TryAllocateIn`)

Byte-matched, placement-generic, pool-polymorphic `AbiCallOk` proofs for the four canonical
compiled AArch64 forms of `alloc::raw_vec::RawVecInner::try_allocate_in` (all using AAPCS64
`x8` indirect 24-byte `Result<RawVecInner, TryReserveError>` return):
1. `152` B layout-polymorphic non-zeroed variant (`(x0 = cap, x1 = align, x2 = elemSize, x8 = outPtr)`)
   over `AllocOnlyPoolOps`;
2. `180` B layout-polymorphic uninit/zeroed variant (`(x0 = cap, x1 = init, x2 = align, x3 = elemSize, x8 = outPtr)`)
   over `AllocOnlyPoolOps` (uninit) and `AllocZeroedPoolOps` (zeroed and unified `zeroed : Bool`);
3. `136` B `u8`-specialized uninit/zeroed variant (`(x0 = cap, x1 = init, x8 = outPtr)`)
   over `AllocOnlyPoolOps` (uninit) and `AllocZeroedPoolOps` (zeroed and unified `zeroed : Bool`);
4. `112` B `u8`-specialized non-zeroed variant (`(x0 = cap, x8 = outPtr)`)
   over `AllocOnlyPoolOps`.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink

/-! ## 1. Canonical Bytes, Relocations, & Shape-Matching Predicates -/

/-- Canonical `152`-byte layout-polymorphic non-zeroed `RawVecInner::try_allocate_in` code bytes. -/
@[expose] def tryAllocIn152Bytes : List (BitVec 8) := [
  0xfd#8, 0x7b#8, 0xbd#8, 0xa9#8, 0xf6#8, 0x57#8, 0x01#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x02#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8,
  0x49#8, 0x7c#8, 0xc0#8, 0x9b#8, 0xff#8, 0x03#8, 0x09#8, 0xeb#8, 0x61#8, 0x02#8, 0x00#8, 0x54#8, 0x54#8, 0x7c#8, 0x00#8, 0x9b#8,
  0x09#8, 0x00#8, 0xf0#8, 0xd2#8, 0xf3#8, 0x03#8, 0x01#8, 0xaa#8, 0x29#8, 0x01#8, 0x01#8, 0xcb#8, 0x9f#8, 0x02#8, 0x09#8, 0xeb#8,
  0xa8#8, 0x01#8, 0x00#8, 0x54#8, 0xf4#8, 0x01#8, 0x00#8, 0xb4#8, 0xf5#8, 0x03#8, 0x00#8, 0xaa#8, 0xf6#8, 0x03#8, 0x08#8, 0xaa#8,
  0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0xe1#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
  0xe0#8, 0x01#8, 0x00#8, 0xb4#8, 0xe9#8, 0x03#8, 0x1f#8, 0xaa#8, 0xe8#8, 0x03#8, 0x16#8, 0xaa#8, 0xd5#8, 0x82#8, 0x00#8, 0xa9#8,
  0x06#8, 0x00#8, 0x00#8, 0x14#8, 0x1f#8, 0x05#8, 0x00#8, 0xf9#8, 0x29#8, 0x00#8, 0x80#8, 0x52#8, 0x03#8, 0x00#8, 0x00#8, 0x14#8,
  0xe9#8, 0x03#8, 0x1f#8, 0xaa#8, 0x1f#8, 0xcd#8, 0x00#8, 0xa9#8, 0x09#8, 0x01#8, 0x00#8, 0xf9#8, 0xf4#8, 0x4f#8, 0x42#8, 0xa9#8,
  0xf6#8, 0x57#8, 0x41#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc3#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0xe8#8, 0x03#8, 0x16#8, 0xaa#8,
  0xd3#8, 0xd2#8, 0x00#8, 0xa9#8, 0xf5#8, 0xff#8, 0xff#8, 0x17#8
]

/-- Canonical `.call26` relocations for the `152`-byte `RawVecInner::try_allocate_in` variant. -/
@[expose] def tryAllocIn152Relocs : List RelocSite := [
  { offset := 0x40, kind := .call26,
    target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
  { offset := 0x4c, kind := .call26,
    target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 }
]

/-- Shape-matching predicate for a `152`-byte layout-polymorphic non-zeroed `try_allocate_in` atom. -/
structure TryAllocIn152AtomOk (atom : CodeAtom) : Prop where
  align_eq  : atom.align = 4 := by rfl
  bytes_eq  : atom.bytes = tryAllocIn152Bytes := by decide
  relocs_eq : atom.relocs = tryAllocIn152Relocs := by rfl

/-- Canonical `180`-byte layout-polymorphic uninit/zeroed `RawVecInner::try_allocate_in` code bytes. -/
@[expose] def tryAllocIn180Bytes : List (BitVec 8) := [
  0xfd#8, 0x7b#8, 0xbc#8, 0xa9#8, 0xf7#8, 0x0b#8, 0x00#8, 0xf9#8, 0xf6#8, 0x57#8, 0x02#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x03#8, 0xa9#8,
  0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0x69#8, 0x7c#8, 0xc0#8, 0x9b#8, 0xff#8, 0x03#8, 0x09#8, 0xeb#8, 0xa1#8, 0x02#8, 0x00#8, 0x54#8,
  0x74#8, 0x7c#8, 0x00#8, 0x9b#8, 0x09#8, 0x00#8, 0xf0#8, 0xd2#8, 0xf3#8, 0x03#8, 0x02#8, 0xaa#8, 0x29#8, 0x01#8, 0x02#8, 0xcb#8,
  0x9f#8, 0x02#8, 0x09#8, 0xeb#8, 0xe8#8, 0x01#8, 0x00#8, 0x54#8, 0x34#8, 0x02#8, 0x00#8, 0xb4#8, 0xf5#8, 0x03#8, 0x00#8, 0xaa#8,
  0xf6#8, 0x03#8, 0x08#8, 0xaa#8, 0xf7#8, 0x03#8, 0x01#8, 0x2a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8,
  0xe1#8, 0x03#8, 0x13#8, 0xaa#8, 0xb7#8, 0x01#8, 0x00#8, 0x36#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x03#8, 0x16#8, 0xaa#8,
  0xa0#8, 0x01#8, 0x00#8, 0xb4#8, 0xe9#8, 0x03#8, 0x1f#8, 0xaa#8, 0x15#8, 0x81#8, 0x00#8, 0xa9#8, 0x0c#8, 0x00#8, 0x00#8, 0x14#8,
  0x29#8, 0x00#8, 0x80#8, 0x52#8, 0x1f#8, 0x05#8, 0x00#8, 0xf9#8, 0x09#8, 0x00#8, 0x00#8, 0x14#8, 0xe9#8, 0x03#8, 0x1f#8, 0xaa#8,
  0x1f#8, 0xcd#8, 0x00#8, 0xa9#8, 0x06#8, 0x00#8, 0x00#8, 0x14#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe8#8, 0x03#8, 0x16#8, 0xaa#8,
  0xa0#8, 0xfe#8, 0xff#8, 0xb5#8, 0x13#8, 0xd1#8, 0x00#8, 0xa9#8, 0x29#8, 0x00#8, 0x80#8, 0x52#8, 0x09#8, 0x01#8, 0x00#8, 0xf9#8,
  0xf4#8, 0x4f#8, 0x43#8, 0xa9#8, 0xf7#8, 0x0b#8, 0x40#8, 0xf9#8, 0xf6#8, 0x57#8, 0x42#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc4#8, 0xa8#8,
  0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
]

/-- Canonical `.call26` relocations for the `180`-byte `RawVecInner::try_allocate_in` variant. -/
@[expose] def tryAllocIn180Relocs : List RelocSite := [
  { offset := 0x48, kind := .call26,
    target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
  { offset := 0x58, kind := .call26,
    target := .sym "_RNvCs1njKG4L9aB3_7___rustc19___rust_alloc_zeroed" false, addend := 0 },
  { offset := 0x88, kind := .call26,
    target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 }
]

/-- Shape-matching predicate for a `180`-byte layout-polymorphic uninit/zeroed `try_allocate_in` atom. -/
structure TryAllocIn180AtomOk (atom : CodeAtom) : Prop where
  align_eq  : atom.align = 4 := by rfl
  bytes_eq  : atom.bytes = tryAllocIn180Bytes := by decide
  relocs_eq : atom.relocs = tryAllocIn180Relocs := by rfl

/-- Canonical `136`-byte `u8`-specialized uninit/zeroed `RawVecInner::try_allocate_in` code bytes. -/
@[expose] def tryAllocIn136Bytes : List (BitVec 8) := [
  0xfd#8, 0x7b#8, 0xbd#8, 0xa9#8, 0xf5#8, 0x0b#8, 0x00#8, 0xf9#8, 0xf4#8, 0x4f#8, 0x02#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8,
  0xf3#8, 0x03#8, 0x08#8, 0xaa#8, 0xa0#8, 0x01#8, 0xf8#8, 0xb7#8, 0xf4#8, 0x03#8, 0x00#8, 0xaa#8, 0xc0#8, 0x01#8, 0x00#8, 0xb4#8,
  0xf5#8, 0x03#8, 0x01#8, 0x2a#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8,
  0xb5#8, 0x01#8, 0x00#8, 0x36#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xa0#8, 0x01#8, 0x00#8, 0xb4#8, 0xe8#8, 0x03#8, 0x1f#8, 0xaa#8,
  0x74#8, 0x82#8, 0x00#8, 0xa9#8, 0x0c#8, 0x00#8, 0x00#8, 0x14#8, 0x28#8, 0x00#8, 0x80#8, 0x52#8, 0x7f#8, 0x06#8, 0x00#8, 0xf9#8,
  0x09#8, 0x00#8, 0x00#8, 0x14#8, 0x29#8, 0x00#8, 0x80#8, 0x52#8, 0xe8#8, 0x03#8, 0x1f#8, 0xaa#8, 0x7f#8, 0xa6#8, 0x00#8, 0xa9#8,
  0x05#8, 0x00#8, 0x00#8, 0x14#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xa0#8, 0xfe#8, 0xff#8, 0xb5#8, 0x28#8, 0x00#8, 0x80#8, 0x52#8,
  0x68#8, 0xd2#8, 0x00#8, 0xa9#8, 0x68#8, 0x02#8, 0x00#8, 0xf9#8, 0xf4#8, 0x4f#8, 0x42#8, 0xa9#8, 0xf5#8, 0x0b#8, 0x40#8, 0xf9#8,
  0xfd#8, 0x7b#8, 0xc3#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
]

/-- Canonical `.call26` relocations for the `136`-byte `RawVecInner::try_allocate_in` variant. -/
@[expose] def tryAllocIn136Relocs : List RelocSite := [
  { offset := 0x24, kind := .call26,
    target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
  { offset := 0x34, kind := .call26,
    target := .sym "_RNvCs1njKG4L9aB3_7___rustc19___rust_alloc_zeroed" false, addend := 0 },
  { offset := 0x64, kind := .call26,
    target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 }
]

/-- Shape-matching predicate for a `136`-byte `u8`-specialized uninit/zeroed `try_allocate_in` atom. -/
structure TryAllocIn136AtomOk (atom : CodeAtom) : Prop where
  align_eq  : atom.align = 4 := by rfl
  bytes_eq  : atom.bytes = tryAllocIn136Bytes := by decide
  relocs_eq : atom.relocs = tryAllocIn136Relocs := by rfl

/-- Canonical `112`-byte `u8`-specialized non-zeroed `RawVecInner::try_allocate_in` code bytes. -/
@[expose] def tryAllocIn112Bytes : List (BitVec 8) := [
  0xfd#8, 0x7b#8, 0xbe#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x01#8, 0xa9#8, 0xfd#8, 0x03#8, 0x00#8, 0x91#8, 0xf3#8, 0x03#8, 0x08#8, 0xaa#8,
  0x60#8, 0x01#8, 0xf8#8, 0xb7#8, 0xf4#8, 0x03#8, 0x00#8, 0xaa#8, 0x80#8, 0x01#8, 0x00#8, 0xb4#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
  0xe0#8, 0x03#8, 0x14#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x60#8, 0x01#8, 0x00#8, 0xb4#8,
  0xe8#8, 0x03#8, 0x1f#8, 0xaa#8, 0x74#8, 0x82#8, 0x00#8, 0xa9#8, 0x0a#8, 0x00#8, 0x00#8, 0x14#8, 0x7f#8, 0x06#8, 0x00#8, 0xf9#8,
  0x28#8, 0x00#8, 0x80#8, 0x52#8, 0x07#8, 0x00#8, 0x00#8, 0x14#8, 0xe8#8, 0x03#8, 0x1f#8, 0xaa#8, 0x29#8, 0x00#8, 0x80#8, 0x52#8,
  0x7f#8, 0xa6#8, 0x00#8, 0xa9#8, 0x03#8, 0x00#8, 0x00#8, 0x14#8, 0x28#8, 0x00#8, 0x80#8, 0x52#8, 0x68#8, 0xd2#8, 0x00#8, 0xa9#8,
  0x68#8, 0x02#8, 0x00#8, 0xf9#8, 0xf4#8, 0x4f#8, 0x41#8, 0xa9#8, 0xfd#8, 0x7b#8, 0xc2#8, 0xa8#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
]

/-- Canonical `.call26` relocations for the `112`-byte `RawVecInner::try_allocate_in` variant. -/
@[expose] def tryAllocIn112Relocs : List RelocSite := [
  { offset := 0x1c, kind := .call26,
    target := .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false, addend := 0 },
  { offset := 0x28, kind := .call26,
    target := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false, addend := 0 }
]

/-- Shape-matching predicate for a `112`-byte `u8`-specialized non-zeroed `try_allocate_in` atom. -/
structure TryAllocIn112AtomOk (atom : CodeAtom) : Prop where
  align_eq  : atom.align = 4 := by rfl
  bytes_eq  : atom.bytes = tryAllocIn112Bytes := by decide
  relocs_eq : atom.relocs = tryAllocIn112Relocs := by rfl

/-! ## 2. Pool-Polymorphic `AbiSpec` Contracts -/

/-- Pool-polymorphic contract for the `152`-byte layout-polymorphic non-zeroed
    `RawVecInner::try_allocate_in(cap, align, elemSize)` (`x8 = outPtr`). -/
@[expose] def tryAllocIn152PoolSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : AllocOnlyPoolOps B onExit pl)
    (L : RawVecLayout) (cap : Nat) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := 48 + ops.allocStackNeed
  pre := fun rb =>
    let req := L.elemSize * cap
    ⌜rb.x0 = BitVec.ofNat 64 cap ∧ rb.x1 = BitVec.ofNat 64 L.elemAlign ∧
      rb.x2 = BitVec.ofNat 64 L.elemSize ∧
      rb.x8 ≠ 0#64 ∧ rb.x8.toNat % 8 = 0 ∧ rb.x8.toNat + 24 ≤ 2 ^ 64 ∧
      L.Valid ∧ req ≤ maxReq ∧ req ≤ 2 ^ 62 ∧
      (0 < cap → ops.CanAlloc b req L.elemAlign)⌝ ∗
    ptsToUninit rb.x8 24 ∗ ops.Heap b
  post := fun rb _ =>
    let req := L.elemSize * cap
    ∃ₛ ptr : BitVec 64,
      ⌜ptr ≠ 0#64 ∧ (0 < cap → ptr.toNat % 16 = 0) ∧ ptr.toNat % L.elemAlign = 0⌝ ∗
      ptsToU64 rb.x8 .full 0#64 ∗ ptsToU64 (rb.x8 + 8#64) .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (rb.x8 + 16#64) .full ptr ∗
      RustVecBufOwn ops.Block L.elemSize cap ptr [] maxReq ∗
      ops.Heap (if 0 < cap then ops.afterAlloc b req else b)

#derive_abi_frames tryAllocIn152PoolSpec

/-- Pool-polymorphic contract for the `180`-byte `RawVecInner::try_allocate_in` called with
    `AllocInit::Uninitialized` (`rb.x1.getLsbD 0 = false`), requiring only `AllocOnlyPoolOps`. -/
@[expose] def tryAllocIn180UninitPoolSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : AllocOnlyPoolOps B onExit pl)
    (L : RawVecLayout) (cap : Nat) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := 64 + ops.allocStackNeed
  pre := fun rb =>
    let req := L.elemSize * cap
    ⌜rb.x0 = BitVec.ofNat 64 cap ∧ rb.x1.getLsbD 0 = false ∧
      rb.x2 = BitVec.ofNat 64 L.elemAlign ∧ rb.x3 = BitVec.ofNat 64 L.elemSize ∧
      rb.x8 ≠ 0#64 ∧ rb.x8.toNat % 8 = 0 ∧ rb.x8.toNat + 24 ≤ 2 ^ 64 ∧
      L.Valid ∧ req ≤ maxReq ∧ req ≤ 2 ^ 62 ∧
      (0 < cap → ops.CanAlloc b req L.elemAlign)⌝ ∗
    ptsToUninit rb.x8 24 ∗ ops.Heap b
  post := fun rb _ =>
    let req := L.elemSize * cap
    ∃ₛ ptr : BitVec 64,
      ⌜ptr ≠ 0#64 ∧ (0 < cap → ptr.toNat % 16 = 0) ∧ ptr.toNat % L.elemAlign = 0⌝ ∗
      ptsToU64 rb.x8 .full 0#64 ∗ ptsToU64 (rb.x8 + 8#64) .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (rb.x8 + 16#64) .full ptr ∗
      RustVecBufOwn ops.Block L.elemSize cap ptr [] maxReq ∗
      ops.Heap (if 0 < cap then ops.afterAlloc b req else b)

#derive_abi_frames tryAllocIn180UninitPoolSpec

/-- Pool-polymorphic contract for the `180`-byte `RawVecInner::try_allocate_in` called with
    `AllocInit::Zeroed` (`rb.x1.getLsbD 0 = true`), returning zero-initialized bytes. -/
@[expose] def tryAllocIn180ZeroedPoolSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : AllocZeroedPoolOps B onExit pl)
    (L : RawVecLayout) (cap : Nat) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := 64 + ops.allocZeroedStackNeed
  pre := fun rb =>
    let req := L.elemSize * cap
    ⌜rb.x0 = BitVec.ofNat 64 cap ∧ rb.x1.getLsbD 0 = true ∧
      rb.x2 = BitVec.ofNat 64 L.elemAlign ∧ rb.x3 = BitVec.ofNat 64 L.elemSize ∧
      rb.x8 ≠ 0#64 ∧ rb.x8.toNat % 8 = 0 ∧ rb.x8.toNat + 24 ≤ 2 ^ 64 ∧
      L.Valid ∧ req ≤ maxReq ∧ req ≤ 2 ^ 62 ∧
      (0 < cap → ops.CanAllocZeroed b req L.elemAlign)⌝ ∗
    ptsToUninit rb.x8 24 ∗ ops.Heap b
  post := fun rb _ =>
    let req := L.elemSize * cap
    ∃ₛ ptr : BitVec 64,
      ⌜ptr ≠ 0#64 ∧ (0 < cap → ptr.toNat % 16 = 0) ∧ ptr.toNat % L.elemAlign = 0⌝ ∗
      ptsToU64 rb.x8 .full 0#64 ∗ ptsToU64 (rb.x8 + 8#64) .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (rb.x8 + 16#64) .full ptr ∗
      RustVecBufOwn ops.Block L.elemSize cap ptr (List.replicate req 0#8) maxReq ∗
      ops.Heap (if 0 < cap then ops.afterAllocZeroed b req else b)

#derive_abi_frames tryAllocIn180ZeroedPoolSpec

/-- Unified `zeroed : Bool` pool-polymorphic contract for the `180`-byte
    `RawVecInner::try_allocate_in(cap, init, align, elemSize)`. -/
@[expose] def tryAllocIn180PoolSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : AllocZeroedPoolOps B onExit pl)
    (L : RawVecLayout) (cap : Nat) (zeroed : Bool) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec :=
  if zeroed then tryAllocIn180ZeroedPoolSpec ops L cap b maxReq
  else tryAllocIn180UninitPoolSpec ops.toAllocOnlyPoolOps L cap b maxReq

theorem tryAllocIn180PoolSpec_frameX16 {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : AllocZeroedPoolOps B onExit pl)
    (L : RawVecLayout) (cap : Nat) (zeroed : Bool) (b : B) (maxReq : Nat) :
    AbiSpec.FrameX16 (tryAllocIn180PoolSpec ops L cap zeroed b maxReq) := by
  cases zeroed <;> simp [tryAllocIn180PoolSpec, tryAllocIn180UninitPoolSpec_frameX16,
    tryAllocIn180ZeroedPoolSpec_frameX16]

theorem tryAllocIn180PoolSpec_frameX30 {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : AllocZeroedPoolOps B onExit pl)
    (L : RawVecLayout) (cap : Nat) (zeroed : Bool) (b : B) (maxReq : Nat) :
    AbiSpec.FrameX30 (tryAllocIn180PoolSpec ops L cap zeroed b maxReq) := by
  cases zeroed <;> simp [tryAllocIn180PoolSpec, tryAllocIn180UninitPoolSpec_frameX30,
    tryAllocIn180ZeroedPoolSpec_frameX30]

/-- Pool-polymorphic contract for the `136`-byte `u8`-specialized `RawVecInner::try_allocate_in`
    called with `AllocInit::Uninitialized` (`rb.x1.getLsbD 0 = false`). -/
@[expose] def tryAllocIn136UninitPoolSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : AllocOnlyPoolOps B onExit pl)
    (cap : Nat) (b : B) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := 48 + ops.allocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = BitVec.ofNat 64 cap ∧ rb.x1.getLsbD 0 = false ∧
      rb.x8 ≠ 0#64 ∧ rb.x8.toNat % 8 = 0 ∧ rb.x8.toNat + 24 ≤ 2 ^ 64 ∧
      cap ≤ maxReq ∧ cap ≤ 2 ^ 62 ∧ (0 < cap → ops.CanAlloc b cap 1)⌝ ∗
    ptsToUninit rb.x8 24 ∗ ops.Heap b
  post := fun rb _ =>
    ∃ₛ ptr : BitVec 64,
      ⌜ptr ≠ 0#64 ∧ (0 < cap → ptr.toNat % 16 = 0)⌝ ∗
      ptsToU64 rb.x8 .full 0#64 ∗ ptsToU64 (rb.x8 + 8#64) .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (rb.x8 + 16#64) .full ptr ∗
      RustVecU8BufOwn ops.Block cap ptr [] maxReq ∗
      ops.Heap (if 0 < cap then ops.afterAlloc b cap else b)

#derive_abi_frames tryAllocIn136UninitPoolSpec

/-- Pool-polymorphic contract for the `136`-byte `u8`-specialized `RawVecInner::try_allocate_in`
    called with `AllocInit::Zeroed` (`rb.x1.getLsbD 0 = true`). -/
@[expose] def tryAllocIn136ZeroedPoolSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : AllocZeroedPoolOps B onExit pl)
    (cap : Nat) (b : B) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := 48 + ops.allocZeroedStackNeed
  pre := fun rb =>
    ⌜rb.x0 = BitVec.ofNat 64 cap ∧ rb.x1.getLsbD 0 = true ∧
      rb.x8 ≠ 0#64 ∧ rb.x8.toNat % 8 = 0 ∧ rb.x8.toNat + 24 ≤ 2 ^ 64 ∧
      cap ≤ maxReq ∧ cap ≤ 2 ^ 62 ∧ (0 < cap → ops.CanAllocZeroed b cap 1)⌝ ∗
    ptsToUninit rb.x8 24 ∗ ops.Heap b
  post := fun rb _ =>
    ∃ₛ ptr : BitVec 64,
      ⌜ptr ≠ 0#64 ∧ (0 < cap → ptr.toNat % 16 = 0)⌝ ∗
      ptsToU64 rb.x8 .full 0#64 ∗ ptsToU64 (rb.x8 + 8#64) .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (rb.x8 + 16#64) .full ptr ∗
      RustVecU8BufOwn ops.Block cap ptr (List.replicate cap 0#8) maxReq ∗
      ops.Heap (if 0 < cap then ops.afterAllocZeroed b cap else b)

#derive_abi_frames tryAllocIn136ZeroedPoolSpec

/-- Unified `zeroed : Bool` pool-polymorphic contract for the `136`-byte `u8`-specialized
    `RawVecInner::try_allocate_in(cap, init)`. -/
@[expose] def tryAllocIn136PoolSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : AllocZeroedPoolOps B onExit pl)
    (cap : Nat) (zeroed : Bool) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec :=
  if zeroed then tryAllocIn136ZeroedPoolSpec ops cap b maxReq
  else tryAllocIn136UninitPoolSpec ops.toAllocOnlyPoolOps cap b maxReq

theorem tryAllocIn136PoolSpec_frameX16 {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : AllocZeroedPoolOps B onExit pl)
    (cap : Nat) (zeroed : Bool) (b : B) (maxReq : Nat) :
    AbiSpec.FrameX16 (tryAllocIn136PoolSpec ops cap zeroed b maxReq) := by
  cases zeroed <;> simp [tryAllocIn136PoolSpec, tryAllocIn136UninitPoolSpec_frameX16,
    tryAllocIn136ZeroedPoolSpec_frameX16]

theorem tryAllocIn136PoolSpec_frameX30 {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : AllocZeroedPoolOps B onExit pl)
    (cap : Nat) (zeroed : Bool) (b : B) (maxReq : Nat) :
    AbiSpec.FrameX30 (tryAllocIn136PoolSpec ops cap zeroed b maxReq) := by
  cases zeroed <;> simp [tryAllocIn136PoolSpec, tryAllocIn136UninitPoolSpec_frameX30,
    tryAllocIn136ZeroedPoolSpec_frameX30]

/-- Pool-polymorphic contract for the `112`-byte `u8`-specialized non-zeroed
    `RawVecInner::try_allocate_in(cap)` (`x8 = outPtr`). -/
@[expose] def tryAllocIn112PoolSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : AllocOnlyPoolOps B onExit pl)
    (cap : Nat) (b : B) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := 32 + ops.allocStackNeed
  pre := fun rb =>
    ⌜rb.x0 = BitVec.ofNat 64 cap ∧
      rb.x8 ≠ 0#64 ∧ rb.x8.toNat % 8 = 0 ∧ rb.x8.toNat + 24 ≤ 2 ^ 64 ∧
      cap ≤ maxReq ∧ cap ≤ 2 ^ 62 ∧ (0 < cap → ops.CanAlloc b cap 1)⌝ ∗
    ptsToUninit rb.x8 24 ∗ ops.Heap b
  post := fun rb _ =>
    ∃ₛ ptr : BitVec 64,
      ⌜ptr ≠ 0#64 ∧ (0 < cap → ptr.toNat % 16 = 0)⌝ ∗
      ptsToU64 rb.x8 .full 0#64 ∗ ptsToU64 (rb.x8 + 8#64) .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (rb.x8 + 16#64) .full ptr ∗
      RustVecU8BufOwn ops.Block cap ptr [] maxReq ∗
      ops.Heap (if 0 < cap then ops.afterAlloc b cap else b)

#derive_abi_frames tryAllocIn112PoolSpec

/-! ## 3. Shared Private Proof Helpers & Canonical Atoms -/

attribute [local simp]
  rustNoAllocShimSpec_frameX16 rustNoAllocShimSpec_frameX30
  rustAllocPoolSpec_frameX16 rustAllocPoolSpec_frameX30
  rustAllocZeroedPoolSpec_frameX16 rustAllocZeroedPoolSpec_frameX30

private def tryAllocIn152CanonAtom : CodeAtom :=
  { id := ⟨"__ruststd_try_alloc_in", 0⟩, debugName := ".text.try_allocate_in_152",
    align := 4, bytes := tryAllocIn152Bytes, relocs := tryAllocIn152Relocs }

private def tryAllocIn180CanonAtom : CodeAtom :=
  { id := ⟨"__ruststd_try_alloc_in", 1⟩, debugName := ".text.try_allocate_in_180",
    align := 4, bytes := tryAllocIn180Bytes, relocs := tryAllocIn180Relocs }

private def tryAllocIn136CanonAtom : CodeAtom :=
  { id := ⟨"__ruststd_try_alloc_in", 2⟩, debugName := ".text.try_allocate_in_136",
    align := 4, bytes := tryAllocIn136Bytes, relocs := tryAllocIn136Relocs }

private def tryAllocIn112CanonAtom : CodeAtom :=
  { id := ⟨"__ruststd_try_alloc_in", 3⟩, debugName := ".text.try_allocate_in_112",
    align := 4, bytes := tryAllocIn112Bytes, relocs := tryAllocIn112Relocs }

private def remapSingleAtomPl (pl : LinkPlacement) (srcId dstId : AtomId) : LinkPlacement where
  atomAddr id := if id == dstId then pl.atomAddr srcId else pl.atomAddr id
  symAddr := pl.symAddr
  undefWeak := pl.undefWeak
  gotSlot := pl.gotSlot
  veneerAt _ _ := none

private def AllocOnlyPoolOps.retag {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : AllocOnlyPoolOps B onExit pl) (srcId dstId : AtomId) :
    AllocOnlyPoolOps B onExit (remapSingleAtomPl pl srcId dstId) where
  Ctx := ops.Ctx; ctx_persistent := ops.ctx_persistent
  Heap := ops.Heap; Block := ops.Block; allocStackNeed := ops.allocStackNeed
  CanAlloc := ops.CanAlloc; afterAlloc := ops.afterAlloc
  no_alloc_shim_ok := ops.no_alloc_shim_ok; rust_alloc_ok := ops.rust_alloc_ok

private def AllocZeroedPoolOps.retag {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : AllocZeroedPoolOps B onExit pl) (srcId dstId : AtomId) :
    AllocZeroedPoolOps B onExit (remapSingleAtomPl pl srcId dstId) where
  toAllocOnlyPoolOps := ops.toAllocOnlyPoolOps.retag srcId dstId
  allocZeroedStackNeed := ops.allocZeroedStackNeed
  CanAllocZeroed := ops.CanAllocZeroed; afterAllocZeroed := ops.afterAllocZeroed
  rust_alloc_zeroed_ok := ops.rust_alloc_zeroed_ok

private theorem codeAtomLoaded_retag_sym_call26 (a b : CodeAtom) (pl : LinkPlacement)
    (halign : a.align = b.align) (hbytes : a.bytes = b.bytes) (hrelocs : a.relocs = b.relocs)
    (hsym : ∀ r ∈ b.relocs, r.kind = .call26 ∧ ∃ s w, r.target = .sym s w)
    (hven : ∀ off, pl.veneerAt a.id off = none) :
    CodeAtomLoaded a pl = CodeAtomLoaded b (remapSingleAtomPl pl a.id b.id) := by
  refine codeAtomLoaded_branch26_map_eq a b pl (remapSingleAtomPl pl a.id b.id) id
    halign hbytes (by simp [remapSingleAtomPl]) (by rw [hrelocs, List.map_id])
    (by rw [hrelocs]; intro r hr; exact Or.inl (hsym r hr).1)
    (by rw [hrelocs]; intro r hr; obtain ⟨_, s, w, htg⟩ := hsym r hr
        refine ⟨rfl, rfl, ?_, ?_⟩
        · simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase, htg, remapSingleAtomPl]
        · simp [LinkPlacement.isUndefWeakTarget, htg, remapSingleAtomPl])
    hven (fun _ => rfl)

private theorem reaches_contradict_false {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {R : SepProp} {post : BitVec 64 → SepProp} (hf : R ⊢ ⌜False⌝) :
    Reaches onExit pc R post :=
  Reaches.mono_pre (Entails.trans hf (false_elim (⌜False⌝ ∗ emp))) (Reaches.pure_left False.elim)

private theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (P' := ⌜P⌝ ∗ (A ∗ B ∗ C ∗ rest)) (by sep_perm) (Reaches.pure_left hk)

private theorem split_sret_stp_pair (sret a b : BitVec 64) :
    ptsTo (sret + 8#64) .full (leBytes64 a ++ leBytes64 b) =
      (ptsToU64 (sret + 8#64) .full a ∗ ptsToU64 (sret + 16#64) .full b) := by
  unfold ptsToU64
  rw [ptsTo_append (by change 8 + 8 ≤ 2 ^ 64; decide)]
  have h16 : (sret + 8#64) + BitVec.ofNat 64 (leBytes64 a).length = sret + 16#64 := by
    change (sret + 8#64) + 8#64 = sret + 16#64; rw [BitVec.add_assoc]; rfl
  rw [h16]

private theorem vecBufOwn_of_alloc_zeroed (block : BitVec 64 → Nat → SepProp)
    {elemSize cap : Nat} {ptr : BitVec 64} {maxReq : Nat}
    (hcap : 0 < cap) (hne : ptr ≠ 0#64) (hal : ptr.toNat % 16 = 0)
    (hreq : elemSize * cap ≤ maxReq) (hva : ptr.toNat + elemSize * cap ≤ USER_VA_LIMIT) :
    (ptsTo ptr .full (List.replicate (elemSize * cap) 0#8) ∗ block ptr (elemSize * cap)) ⊢
      RustVecBufOwn block elemSize cap ptr (List.replicate (elemSize * cap) 0#8) maxReq := by
  rw [RustVecBufOwn.pos_eq hcap]
  have hlt63 : ptr.toNat < 2 ^ 63 := AtomSep.ABI.Rust.user_va_lt_two_pow_63 hva
  have hbnd64 : ptr.toNat + elemSize * cap ≤ 2 ^ 64 := Nat.le_trans hva (by decide)
  refine pure_sepConj_intro_left ⟨by simp, hreq, hne, hlt63, fun _ => ⟨hal, hva, hbnd64⟩⟩ ?_
  simp only [List.length_replicate, Nat.sub_self, ptsToUninit_zero, emp_sepConj]; exact Entails.rfl

private theorem getLsbD_0_mov_w (x : BitVec 64) :
    (BitVec.truncate 32
      (BitVec.zeroExtend 64 (BitVec.truncate 32 0#64) |||
        BitVec.zeroExtend 64 (BitVec.truncate 32 x))).getLsbD 0 = x.getLsbD 0 := by
  bv_solve

@[local simp] private theorem readSlice_leBytes64_pair (a b : BitVec 64) :
    AtomSep.Pure.readSlice (leBytes64 a ++ leBytes64 b) 0 16 = leBytes64 a ++ leBytes64 b := by
  simp [AtomSep.Pure.readSlice, leBytes64]

private theorem dangling_align_props {L : RawVecLayout} (hL : L.Valid) :
    BitVec.ofNat 64 L.elemAlign ≠ 0#64 ∧
    (BitVec.ofNat 64 L.elemAlign).toNat < 2 ^ 63 ∧
    (BitVec.ofNat 64 L.elemAlign).toNat = L.elemAlign ∧
    (BitVec.ofNat 64 L.elemAlign).toNat % L.elemAlign = 0 := by
  have hal_pos := Pure.isPow2Align16_pos hL.2.1
  have hal_le16 := Pure.isPow2Align16_le_16 hL.2.1
  have hto : (BitVec.ofNat 64 L.elemAlign).toNat = L.elemAlign := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  refine ⟨fun h => by have := congrArg BitVec.toNat h; rw [hto] at this; change L.elemAlign = 0 at this; omega,
    by rw [hto]; omega, hto, by rw [hto, Nat.mod_self]⟩

private theorem layout_mul_props {L : RawVecLayout} {cap : Nat} {x0 x2 : BitVec 64}
    (hL : L.Valid) (hreq62 : L.elemSize * cap ≤ 2 ^ 62)
    (hx0 : x0 = BitVec.ofNat 64 cap) (hx2 : x2 = BitVec.ofNat 64 L.elemSize) :
    (BitVec.ofNat 64 cap).toNat = cap ∧ x2.toNat * x0.toNat < 2 ^ 64 ∧
    x2 * x0 = BitVec.ofNat 64 (L.elemSize * cap) ∧
    (BitVec.ofNat 64 (L.elemSize * cap)).toNat = L.elemSize * cap := by
  have hcap_lt64 : cap < 2 ^ 64 := by have := Nat.le_mul_of_pos_left cap hL.1; omega
  have hcap_toNat : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hcap_lt64
  have hreq_toNat : (BitVec.ofNat 64 (L.elemSize * cap)).toNat = L.elemSize * cap := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  by_cases hc0 : cap = 0
  · subst hc0; have hx0z : x0 = 0#64 := hx0
    exact ⟨hcap_toNat, by rw [hx0z]; simp, by rw [hx0z]; simp, hreq_toNat⟩
  · have hpos : 0 < cap := Nat.pos_of_ne_zero hc0
    have hsz_lt64 : L.elemSize < 2 ^ 64 := by have := Nat.le_mul_of_pos_right L.elemSize hpos; omega
    have hx2_toNat : x2.toNat = L.elemSize := by
      rw [hx2, BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt hsz_lt64
    have hprod : x2.toNat * x0.toNat < 2 ^ 64 := by rw [hx2_toNat, hx0, hcap_toNat]; omega
    exact ⟨hcap_toNat, hprod, by rw [Pure.mul_eq_ofNat_of_lt64 hprod, hx2_toNat, hx0, hcap_toNat], hreq_toNat⟩

/-! ## 4. Variant 1: `152`-Byte Layout-Polymorphic Non-Zeroed `try_allocate_in` -/

private theorem try_allocate_in_152_canon_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : AllocOnlyPoolOps B onExit pl) (L : RawVecLayout) (cap : Nat) (b : B) (maxReq : Nat)
    (hven : ∀ off, pl.veneerAt tryAllocIn152CanonAtom.id off = none)
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hcode : ctx ⊢ CodeAtomLoaded tryAllocIn152CanonAtom pl) :
    AbiCallOk onExit (pl.atomAddr tryAllocIn152CanonAtom.id) ctx
      (tryAllocIn152PoolSpec ops L cap b maxReq) := by
  have hven1 := hven 0x40; have hven2 := hven 0x4c
  have hshim := AbiCallOk.mono_ctx hops_ctx ops.no_alloc_shim_ok
  have halloc := AbiCallOk.mono_ctx hops_ctx (ops.rust_alloc_ok b)
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [tryAllocIn152PoolSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hx2, hx8_nz, hx8_al, hx8_bnd, hL, hreq_max, hreq62, hcan⟩ => ?_
  obtain ⟨_, hprod_lt64, hmul_req, hreq_toNat⟩ := layout_mul_props hL hreq62 hx0 hx2
  obtain ⟨hdang_nz, hdang_lt63, hal_toNat, hdang_mod⟩ := dangling_align_props hL
  have hal_le16 := Pure.isPow2Align16_le_16 hL.2.1
  have humulh := Pure.umulh_eq_zero_of_lt64 hprod_lt64
  sym_stack_alloc 48; sym_steps
  sym_branch hbr_umulh
  · exfalso; rw [humulh] at hbr_umulh; simp at hbr_umulh
  · sym_steps
    sym_branch hbr_isize
    · exfalso; simp only [decide_eq_true_eq] at hbr_isize
      exact Pure.not_isize_max_sub_align_lt (by rw [hmul_req, hreq_toNat]; exact hreq62)
        (by rw [hx1, hal_toNat]; exact hal_le16) hbr_isize
    · by_cases hcap_pos : 0 < cap
      · simp only [hcap_pos, ↓reduceIte]
        have hreq_pos : 1 ≤ L.elemSize * cap := Nat.mul_pos hL.1 hcap_pos
        have hal_le_req : L.elemAlign ≤ L.elemSize * cap :=
          Nat.le_trans hL.2.2.1 (Nat.le_mul_of_pos_right L.elemSize hcap_pos)
        sym_branch hbr_cap0
        · exfalso; rw [hmul_req] at hbr_cap0; simp only [beq_iff_eq] at hbr_cap0
          have hz := congrArg BitVec.toNat hbr_cap0; rw [hreq_toNat] at hz; simp at hz; omega
        · sym_steps; sym_call hshim; sym_steps; rw [hmul_req, hx1]
          have hpre_alloc :
              1 ≤ (BitVec.ofNat 64 (L.elemSize * cap)).toNat ∧
              (BitVec.ofNat 64 (L.elemSize * cap)).toNat ≤ 2 ^ 62 ∧
              (BitVec.ofNat 64 L.elemAlign).toNat ≤ 16 ∧
              (BitVec.ofNat 64 L.elemAlign).toNat ≤ (BitVec.ofNat 64 (L.elemSize * cap)).toNat ∧
              ops.CanAlloc b (BitVec.ofNat 64 (L.elemSize * cap)).toNat (BitVec.ofNat 64 L.elemAlign).toNat := by
            rw [hreq_toNat, hal_toNat]; exact ⟨hreq_pos, hreq62, hal_le16, hal_le_req, hcan hcap_pos⟩
          sym_call halloc
          sym_branch hbr_null
          · simp only [beq_iff_eq] at hbr_null; simp only [hbr_null, ne_eq, not_true_eq_false, false_and]
            exact reaches_contradict_false (by sep_cancel)
          · rw [hreq_toNat]
            refine Reaches.mono_pre
              (by sep_perm : _ ⊢
                ⌜rb_ret.x0 ≠ 0#64 ∧ rb_ret.x0.toNat % 16 = 0 ∧
                  rb_ret.x0.toNat + L.elemSize * cap ≤ USER_VA_LIMIT ∧
                  rb_ret.x0.toNat + L.elemSize * cap ≤ 2 ^ 64⌝ ∗ _) ?_
            refine Reaches.pure_left fun ⟨hp_nz, hp_al, hp_va, _⟩ => ?_
            sym_steps; sym_stack_free; rw [hx0]
            sep_rw [Entails.of_eq (split_sret_stp_pair rb.x8 (BitVec.ofNat 64 cap) rb_ret.x0)]
            sym_ret
            sep_apply (RustVecBufOwn.of_alloc ops.Block hcap_pos hp_nz hp_al hreq_max hp_va)
            sym_pack_post [rb_ret.x0]
            exact Pure.mod_align_eq_zero_of_mod_16 hL.2.1 hp_al
      · obtain rfl : cap = 0 := by omega
        simp only [Nat.lt_irrefl, ↓reduceIte]
        sym_branch hbr_cap0
        · sym_steps; sym_stack_free; rw [hx1]
          sep_rw [Entails.of_eq (split_sret_stp_pair rb.x8 0#64 (BitVec.ofNat 64 L.elemAlign))]
          sym_ret
          have hdang := RustVecBufOwn.new_dangling ops.Block L.elemSize
            (BitVec.ofNat 64 L.elemAlign) hdang_nz hdang_lt63 maxReq
          refine Entails.trans ?_ (bupd_intro _)
          refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 L.elemAlign))
          refine pure_sepConj_intro_left ⟨hdang_nz, False.elim, hdang_mod⟩ ?_
          refine Entails.trans (Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono_left _ hdang)) (by sep_perm)
        · exfalso; rw [hmul_req] at hbr_cap0; simp at hbr_cap0

/-- Byte-matched, pool-polymorphic `AbiCallOk` for any `152`-byte layout-polymorphic non-zeroed
    `RawVecInner::try_allocate_in` atom. -/
theorem try_allocate_in_152_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : AllocOnlyPoolOps B onExit pl) (atom : CodeAtom) (hok : TryAllocIn152AtomOk atom)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (L : RawVecLayout) (cap : Nat) (b : B) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx) (hcode : ctx ⊢ CodeAtomLoaded atom pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (tryAllocIn152PoolSpec ops L cap b maxReq) := by
  have heq := codeAtomLoaded_retag_sym_call26 atom tryAllocIn152CanonAtom pl hok.align_eq hok.bytes_eq
    hok.relocs_eq (by intro r hr; simp [tryAllocIn152CanonAtom, tryAllocIn152Relocs] at hr
                      rcases hr with rfl | rfl <;> exact ⟨rfl, _, _, rfl⟩) hven
  have hcode' : ctx ⊢ CodeAtomLoaded tryAllocIn152CanonAtom (remapSingleAtomPl pl atom.id tryAllocIn152CanonAtom.id) := by
    rw [← heq]; exact hcode
  exact try_allocate_in_152_canon_ok (ops.retag atom.id tryAllocIn152CanonAtom.id) L cap b maxReq
    (fun _ => rfl) hops_ctx hcode'

/-- Symbol-address wrapper for `try_allocate_in_152_atom_ok`. -/
theorem try_allocate_in_152_sym_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : AllocOnlyPoolOps B onExit pl) (atom : CodeAtom) {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr atom.id) (hok : TryAllocIn152AtomOk atom)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (L : RawVecLayout) (cap : Nat) (b : B) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx) (hcode : ctx ⊢ CodeAtomLoaded atom pl) :
    AbiCallOk onExit (pl.symAddr sym) ctx (tryAllocIn152PoolSpec ops L cap b maxReq) := by
  rw [hsym]; exact try_allocate_in_152_atom_ok ops atom hok hven L cap b maxReq hops_ctx hcode

/-! ## 5. Variant 2: `180`-Byte Layout-Polymorphic Uninit/Zeroed `try_allocate_in` -/

private theorem try_allocate_in_180_core_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (Heap : B → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (CanAlloc : B → Nat → Nat → Prop) (afterAlloc : B → Nat → B) (allocStack : Nat)
    (zeroed : Bool) (L : RawVecLayout) (cap : Nat) (b : B) (maxReq : Nat)
    (hven : ∀ off, pl.veneerAt tryAllocIn180CanonAtom.id off = none)
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc :
      if zeroed then
        AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc19___rust_alloc_zeroed") ctx
          (rustAllocZeroedPoolSpec (Heap b) (fun req => Heap (afterAlloc b req)) Block (CanAlloc b) allocStack)
      else
        AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc") ctx
          (rustAllocPoolSpec (Heap b) (fun req => Heap (afterAlloc b req)) Block (CanAlloc b) allocStack))
    (hcode : ctx ⊢ CodeAtomLoaded tryAllocIn180CanonAtom pl) :
    AbiCallOk onExit (pl.atomAddr tryAllocIn180CanonAtom.id) ctx
      { stackNeed := 64 + allocStack
        pre := fun rb =>
          let req := L.elemSize * cap
          ⌜rb.x0 = BitVec.ofNat 64 cap ∧ rb.x1.getLsbD 0 = zeroed ∧
            rb.x2 = BitVec.ofNat 64 L.elemAlign ∧ rb.x3 = BitVec.ofNat 64 L.elemSize ∧
            rb.x8 ≠ 0#64 ∧ rb.x8.toNat % 8 = 0 ∧ rb.x8.toNat + 24 ≤ 2 ^ 64 ∧
            L.Valid ∧ req ≤ maxReq ∧ req ≤ 2 ^ 62 ∧
            (0 < cap → CanAlloc b req L.elemAlign)⌝ ∗
          ptsToUninit rb.x8 24 ∗ Heap b
        post := fun rb _ =>
          let req := L.elemSize * cap
          ∃ₛ ptr : BitVec 64,
            ⌜ptr ≠ 0#64 ∧ (0 < cap → ptr.toNat % 16 = 0) ∧ ptr.toNat % L.elemAlign = 0⌝ ∗
            ptsToU64 rb.x8 .full 0#64 ∗ ptsToU64 (rb.x8 + 8#64) .full (BitVec.ofNat 64 cap) ∗
            ptsToU64 (rb.x8 + 16#64) .full ptr ∗
            RustVecBufOwn Block L.elemSize cap ptr (if zeroed then List.replicate req 0#8 else []) maxReq ∗
            Heap (if 0 < cap then afterAlloc b req else b) } := by
  have hven1 := hven 0x48; have hven2 := hven 0x58; have hven3 := hven 0x88
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only []
  refine reaches_pure_4th fun ⟨hx0, hx1_lsb, hx2, hx3, hx8_nz, hx8_al, hx8_bnd, hL, hreq_max, hreq62, hcan⟩ => ?_
  obtain ⟨_, hprod_lt64, hmul_req, hreq_toNat⟩ := layout_mul_props hL hreq62 hx0 hx3
  obtain ⟨hdang_nz, hdang_lt63, hal_toNat, hdang_mod⟩ := dangling_align_props hL
  have hal_le16 := Pure.isPow2Align16_le_16 hL.2.1
  have humulh := Pure.umulh_eq_zero_of_lt64 hprod_lt64
  sym_stack_alloc 64; sym_steps
  sym_branch hbr_umulh
  · exfalso; rw [humulh] at hbr_umulh; simp at hbr_umulh
  · sym_steps
    sym_branch hbr_isize
    · exfalso; simp only [decide_eq_true_eq] at hbr_isize
      exact Pure.not_isize_max_sub_align_lt (by rw [hmul_req, hreq_toNat]; exact hreq62)
        (by rw [hx2, hal_toNat]; exact hal_le16) hbr_isize
    · by_cases hcap_pos : 0 < cap
      · simp only [hcap_pos, ↓reduceIte]
        have hreq_pos : 1 ≤ L.elemSize * cap := Nat.mul_pos hL.1 hcap_pos
        have hal_le_req : L.elemAlign ≤ L.elemSize * cap :=
          Nat.le_trans hL.2.2.1 (Nat.le_mul_of_pos_right L.elemSize hcap_pos)
        sym_branch hbr_cap0
        · exfalso; rw [hmul_req] at hbr_cap0; simp only [beq_iff_eq] at hbr_cap0
          have hz := congrArg BitVec.toNat hbr_cap0; rw [hreq_toNat] at hz; simp at hz; omega
        · sym_steps; sym_call hshim; sym_steps
          have hpre_alloc :
              1 ≤ (BitVec.ofNat 64 (L.elemSize * cap)).toNat ∧
              (BitVec.ofNat 64 (L.elemSize * cap)).toNat ≤ 2 ^ 62 ∧
              (BitVec.ofNat 64 L.elemAlign).toNat ≤ 16 ∧
              (BitVec.ofNat 64 L.elemAlign).toNat ≤ (BitVec.ofNat 64 (L.elemSize * cap)).toNat ∧
              CanAlloc b (BitVec.ofNat 64 (L.elemSize * cap)).toNat (BitVec.ofNat 64 L.elemAlign).toNat := by
            rw [hreq_toNat, hal_toNat]; exact ⟨hreq_pos, hreq62, hal_le16, hal_le_req, hcan hcap_pos⟩
          cases zeroed
          · simp only [Bool.false_eq_true, ↓reduceIte] at halloc ⊢
            sym_branch hbr_tbz
            · rw [hmul_req, hx2]; sym_call halloc; sym_steps
              sym_branch hbr_nz
              · rw [hreq_toNat]
                refine Reaches.mono_pre
                  (by sep_perm : _ ⊢
                    ⌜rb_ret.x0 ≠ 0#64 ∧ rb_ret.x0.toNat % 16 = 0 ∧
                      rb_ret.x0.toNat + L.elemSize * cap ≤ USER_VA_LIMIT ∧
                      rb_ret.x0.toNat + L.elemSize * cap ≤ 2 ^ 64⌝ ∗ _) ?_
                refine Reaches.pure_left fun ⟨hp_nz, hp_al, hp_va, _⟩ => ?_
                sym_steps; sym_stack_free; rw [hx0]
                sep_rw [Entails.of_eq (split_sret_stp_pair rb.x8 (BitVec.ofNat 64 cap) rb_ret.x0)]
                sym_ret
                sep_apply (RustVecBufOwn.of_alloc Block hcap_pos hp_nz hp_al hreq_max hp_va)
                sym_pack_post [rb_ret.x0]
                exact Pure.mod_align_eq_zero_of_mod_16 hL.2.1 hp_al
              · simp only [bne_eq_false_iff_eq] at hbr_nz
                simp only [hbr_nz, ne_eq, not_true_eq_false, false_and]
                exact reaches_contradict_false (by sep_cancel)
            · exfalso; rw [getLsbD_0_mov_w, hx1_lsb] at hbr_tbz; simp at hbr_tbz
          · simp only [↓reduceIte] at halloc ⊢
            sym_branch hbr_tbz
            · exfalso; rw [getLsbD_0_mov_w, hx1_lsb] at hbr_tbz; simp at hbr_tbz
            · rw [hmul_req, hx2]; sym_call halloc; sym_steps
              sym_branch hbr_null
              · simp only [beq_iff_eq] at hbr_null
                simp only [hbr_null, ne_eq, not_true_eq_false, false_and]
                exact reaches_contradict_false (by sep_cancel)
              · rw [hreq_toNat]
                refine Reaches.mono_pre
                  (by sep_perm : _ ⊢
                    ⌜rb_ret.x0 ≠ 0#64 ∧ rb_ret.x0.toNat % 16 = 0 ∧
                      rb_ret.x0.toNat + L.elemSize * cap ≤ USER_VA_LIMIT ∧
                      rb_ret.x0.toNat + L.elemSize * cap ≤ 2 ^ 64⌝ ∗ _) ?_
                refine Reaches.pure_left fun ⟨hp_nz, hp_al, hp_va, _⟩ => ?_
                sym_steps; sym_stack_free; rw [hx0]
                sep_rw [Entails.of_eq (split_sret_stp_pair rb.x8 (BitVec.ofNat 64 cap) rb_ret.x0)]
                sym_ret
                sep_apply (vecBufOwn_of_alloc_zeroed Block hcap_pos hp_nz hp_al hreq_max hp_va)
                sym_pack_post [rb_ret.x0]
                exact Pure.mod_align_eq_zero_of_mod_16 hL.2.1 hp_al
      · obtain rfl : cap = 0 := by omega
        simp only [Nat.lt_irrefl, ↓reduceIte, Nat.mul_zero, List.replicate_zero, ite_self]
        sym_branch hbr_cap0
        · sym_steps; sym_stack_free; rw [hx2]
          sep_rw [Entails.of_eq (split_sret_stp_pair rb.x8 0#64 (BitVec.ofNat 64 L.elemAlign))]
          sym_ret
          have hdang := RustVecBufOwn.new_dangling Block L.elemSize
            (BitVec.ofNat 64 L.elemAlign) hdang_nz hdang_lt63 maxReq
          refine Entails.trans ?_ (bupd_intro _)
          refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 L.elemAlign))
          refine pure_sepConj_intro_left ⟨hdang_nz, False.elim, hdang_mod⟩ ?_
          refine Entails.trans (Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono_left _ hdang)) (by sep_perm)
        · exfalso; rw [hmul_req] at hbr_cap0; simp at hbr_cap0

private theorem try_allocate_in_180_code_eq (atom : CodeAtom) (pl : LinkPlacement)
    (hok : TryAllocIn180AtomOk atom) (hven : ∀ off, pl.veneerAt atom.id off = none) :
    CodeAtomLoaded atom pl =
      CodeAtomLoaded tryAllocIn180CanonAtom (remapSingleAtomPl pl atom.id tryAllocIn180CanonAtom.id) :=
  codeAtomLoaded_retag_sym_call26 atom tryAllocIn180CanonAtom pl hok.align_eq hok.bytes_eq hok.relocs_eq
    (by intro r hr; simp [tryAllocIn180CanonAtom, tryAllocIn180Relocs] at hr
        rcases hr with rfl | rfl | rfl <;> exact ⟨rfl, _, _, rfl⟩) hven

/-- Byte-matched, pool-polymorphic `AbiCallOk` for the `180`-byte `RawVecInner::try_allocate_in`
    atom on the `AllocInit::Uninitialized` path (requires only `AllocOnlyPoolOps`). -/
theorem try_allocate_in_180_uninit_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : AllocOnlyPoolOps B onExit pl) (atom : CodeAtom) (hok : TryAllocIn180AtomOk atom)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (L : RawVecLayout) (cap : Nat) (b : B) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx) (hcode : ctx ⊢ CodeAtomLoaded atom pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (tryAllocIn180UninitPoolSpec ops L cap b maxReq) := by
  have hcode' : ctx ⊢ CodeAtomLoaded tryAllocIn180CanonAtom (remapSingleAtomPl pl atom.id tryAllocIn180CanonAtom.id) := by
    rw [← try_allocate_in_180_code_eq atom pl hok hven]; exact hcode
  let ops' := ops.retag atom.id tryAllocIn180CanonAtom.id
  exact try_allocate_in_180_core_ok ops'.Heap ops'.Block ops'.CanAlloc ops'.afterAlloc
    ops'.allocStackNeed false L cap b maxReq (fun _ => rfl)
    (AbiCallOk.mono_ctx hops_ctx ops'.no_alloc_shim_ok)
    (AbiCallOk.mono_ctx hops_ctx (ops'.rust_alloc_ok b)) hcode'

/-- Symbol-address wrapper for `try_allocate_in_180_uninit_atom_ok`. -/
theorem try_allocate_in_180_uninit_sym_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : AllocOnlyPoolOps B onExit pl) (atom : CodeAtom) {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr atom.id) (hok : TryAllocIn180AtomOk atom)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (L : RawVecLayout) (cap : Nat) (b : B) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx) (hcode : ctx ⊢ CodeAtomLoaded atom pl) :
    AbiCallOk onExit (pl.symAddr sym) ctx (tryAllocIn180UninitPoolSpec ops L cap b maxReq) := by
  rw [hsym]; exact try_allocate_in_180_uninit_atom_ok ops atom hok hven L cap b maxReq hops_ctx hcode

/-- Byte-matched, pool-polymorphic `AbiCallOk` for the `180`-byte `RawVecInner::try_allocate_in`
    atom on the `AllocInit::Zeroed` path (over `AllocZeroedPoolOps`). -/
theorem try_allocate_in_180_zeroed_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : AllocZeroedPoolOps B onExit pl) (atom : CodeAtom) (hok : TryAllocIn180AtomOk atom)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (L : RawVecLayout) (cap : Nat) (b : B) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx) (hcode : ctx ⊢ CodeAtomLoaded atom pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (tryAllocIn180ZeroedPoolSpec ops L cap b maxReq) := by
  have hcode' : ctx ⊢ CodeAtomLoaded tryAllocIn180CanonAtom (remapSingleAtomPl pl atom.id tryAllocIn180CanonAtom.id) := by
    rw [← try_allocate_in_180_code_eq atom pl hok hven]; exact hcode
  let ops' := ops.retag atom.id tryAllocIn180CanonAtom.id
  exact try_allocate_in_180_core_ok ops'.Heap ops'.Block ops'.CanAllocZeroed ops'.afterAllocZeroed
    ops'.allocZeroedStackNeed true L cap b maxReq (fun _ => rfl)
    (AbiCallOk.mono_ctx hops_ctx ops'.no_alloc_shim_ok)
    (AbiCallOk.mono_ctx hops_ctx (ops'.rust_alloc_zeroed_ok b)) hcode'

/-- Symbol-address wrapper for `try_allocate_in_180_zeroed_atom_ok`. -/
theorem try_allocate_in_180_zeroed_sym_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : AllocZeroedPoolOps B onExit pl) (atom : CodeAtom) {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr atom.id) (hok : TryAllocIn180AtomOk atom)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (L : RawVecLayout) (cap : Nat) (b : B) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx) (hcode : ctx ⊢ CodeAtomLoaded atom pl) :
    AbiCallOk onExit (pl.symAddr sym) ctx (tryAllocIn180ZeroedPoolSpec ops L cap b maxReq) := by
  rw [hsym]; exact try_allocate_in_180_zeroed_atom_ok ops atom hok hven L cap b maxReq hops_ctx hcode

/-- Unified `zeroed : Bool` `AbiCallOk` for the `180`-byte `RawVecInner::try_allocate_in` atom. -/
theorem try_allocate_in_180_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : AllocZeroedPoolOps B onExit pl) (atom : CodeAtom) (hok : TryAllocIn180AtomOk atom)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (L : RawVecLayout) (cap : Nat) (zeroed : Bool) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx) (hcode : ctx ⊢ CodeAtomLoaded atom pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (tryAllocIn180PoolSpec ops L cap zeroed b maxReq) := by
  cases zeroed with
  | false => exact try_allocate_in_180_uninit_atom_ok ops.toAllocOnlyPoolOps atom hok hven L cap b maxReq hops_ctx hcode
  | true => exact try_allocate_in_180_zeroed_atom_ok ops atom hok hven L cap b maxReq hops_ctx hcode

/-- Symbol-address wrapper for `try_allocate_in_180_atom_ok`. -/
theorem try_allocate_in_180_sym_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : AllocZeroedPoolOps B onExit pl) (atom : CodeAtom) {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr atom.id) (hok : TryAllocIn180AtomOk atom)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (L : RawVecLayout) (cap : Nat) (zeroed : Bool) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx) (hcode : ctx ⊢ CodeAtomLoaded atom pl) :
    AbiCallOk onExit (pl.symAddr sym) ctx (tryAllocIn180PoolSpec ops L cap zeroed b maxReq) := by
  rw [hsym]; exact try_allocate_in_180_atom_ok ops atom hok hven L cap zeroed b maxReq hops_ctx hcode

/-! ## 6. Variant 3: `136`-Byte `u8`-Specialized Uninit/Zeroed `try_allocate_in` -/

private theorem try_allocate_in_136_core_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (Heap : B → SepProp) (Block : BitVec 64 → Nat → SepProp)
    (CanAlloc : B → Nat → Nat → Prop) (afterAlloc : B → Nat → B) (allocStack : Nat)
    (zeroed : Bool) (cap : Nat) (b : B) (maxReq : Nat)
    (hven : ∀ off, pl.veneerAt tryAllocIn136CanonAtom.id off = none)
    (hshim : AbiCallOk onExit
      (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2")
      ctx rustNoAllocShimSpec)
    (halloc :
      if zeroed then
        AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc19___rust_alloc_zeroed") ctx
          (rustAllocZeroedPoolSpec (Heap b) (fun req => Heap (afterAlloc b req)) Block (CanAlloc b) allocStack)
      else
        AbiCallOk onExit (pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc") ctx
          (rustAllocPoolSpec (Heap b) (fun req => Heap (afterAlloc b req)) Block (CanAlloc b) allocStack))
    (hcode : ctx ⊢ CodeAtomLoaded tryAllocIn136CanonAtom pl) :
    AbiCallOk onExit (pl.atomAddr tryAllocIn136CanonAtom.id) ctx
      { stackNeed := 48 + allocStack
        pre := fun rb =>
          ⌜rb.x0 = BitVec.ofNat 64 cap ∧ rb.x1.getLsbD 0 = zeroed ∧
            rb.x8 ≠ 0#64 ∧ rb.x8.toNat % 8 = 0 ∧ rb.x8.toNat + 24 ≤ 2 ^ 64 ∧
            cap ≤ maxReq ∧ cap ≤ 2 ^ 62 ∧ (0 < cap → CanAlloc b cap 1)⌝ ∗
          ptsToUninit rb.x8 24 ∗ Heap b
        post := fun rb _ =>
          ∃ₛ ptr : BitVec 64,
            ⌜ptr ≠ 0#64 ∧ (0 < cap → ptr.toNat % 16 = 0)⌝ ∗
            ptsToU64 rb.x8 .full 0#64 ∗ ptsToU64 (rb.x8 + 8#64) .full (BitVec.ofNat 64 cap) ∗
            ptsToU64 (rb.x8 + 16#64) .full ptr ∗
            RustVecU8BufOwn Block cap ptr (if zeroed then List.replicate cap 0#8 else []) maxReq ∗
            Heap (if 0 < cap then afterAlloc b cap else b) } := by
  have hven1 := hven 0x24; have hven2 := hven 0x34; have hven3 := hven 0x64
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only []
  refine reaches_pure_4th fun ⟨hx0, hx1_lsb, hx8_nz, hx8_al, hx8_bnd, hcap_max, hcap62, hcan⟩ => ?_
  have hcap_lt63 : cap < 2 ^ 63 := by omega
  have hcap_toNat : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have halign1 : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat = 1 := rfl
  sym_stack_alloc 48; sym_steps
  sym_branch hbr_b63
  · exfalso; rw [hx0, Pure.getLsbD_63_false_of_lt hcap_lt63] at hbr_b63; exact Bool.false_ne_true hbr_b63
  · by_cases hcap_pos : 0 < cap
    · simp only [hcap_pos, ↓reduceIte]
      sym_steps
      sym_branch hbr_cap0
      · exfalso; rw [hx0] at hbr_cap0; simp only [beq_iff_eq] at hbr_cap0
        have hz := congrArg BitVec.toNat hbr_cap0; rw [hcap_toNat] at hz; simp at hz; omega
      · sym_steps; sym_call hshim; sym_steps
        have hpre_alloc :
            1 ≤ (BitVec.ofNat 64 cap).toNat ∧ (BitVec.ofNat 64 cap).toNat ≤ 2 ^ 62 ∧
            (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
            (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ (BitVec.ofNat 64 cap).toNat ∧
            CanAlloc b (BitVec.ofNat 64 cap).toNat (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat := by
          rw [hcap_toNat, halign1]; exact ⟨hcap_pos, hcap62, by decide, hcap_pos, hcan hcap_pos⟩
        cases zeroed
        · simp only [Bool.false_eq_true, ↓reduceIte] at halloc ⊢
          sym_branch hbr_tbz
          · rw [hx0]; sym_call halloc
            sym_branch hbr_nz
            · rw [hcap_toNat]
              refine Reaches.mono_pre
                (by sep_perm : _ ⊢
                  ⌜rb_ret.x0 ≠ 0#64 ∧ rb_ret.x0.toNat % 16 = 0 ∧
                    rb_ret.x0.toNat + cap ≤ USER_VA_LIMIT ∧ rb_ret.x0.toNat + cap ≤ 2 ^ 64⌝ ∗ _) ?_
              refine Reaches.pure_left fun ⟨hp_nz, hp_al, hp_va, _⟩ => ?_
              sym_steps; sym_stack_free
              sep_rw [Entails.of_eq (split_sret_stp_pair rb.x8 (BitVec.ofNat 64 cap) rb_ret.x0)]
              sym_ret
              have hbuf := RustVecBufOwn.of_alloc Block (elemSize := 1) hcap_pos hp_nz hp_al
                (by simpa using hcap_max) (by simpa using hp_va)
              simp only [Nat.one_mul] at hbuf; sep_apply hbuf
              sym_pack_post [rb_ret.x0]
            · simp only [bne_eq_false_iff_eq] at hbr_nz
              simp only [hbr_nz, ne_eq, not_true_eq_false, false_and]
              exact reaches_contradict_false (by sep_cancel)
          · exfalso; rw [getLsbD_0_mov_w, hx1_lsb] at hbr_tbz; simp at hbr_tbz
        · simp only [↓reduceIte] at halloc ⊢
          sym_branch hbr_tbz
          · exfalso; rw [getLsbD_0_mov_w, hx1_lsb] at hbr_tbz; simp at hbr_tbz
          · rw [hx0]; sym_call halloc
            sym_branch hbr_null
            · simp only [beq_iff_eq] at hbr_null
              simp only [hbr_null, ne_eq, not_true_eq_false, false_and]
              exact reaches_contradict_false (by sep_cancel)
            · rw [hcap_toNat]
              refine Reaches.mono_pre
                (by sep_perm : _ ⊢
                  ⌜rb_ret.x0 ≠ 0#64 ∧ rb_ret.x0.toNat % 16 = 0 ∧
                    rb_ret.x0.toNat + cap ≤ USER_VA_LIMIT ∧ rb_ret.x0.toNat + cap ≤ 2 ^ 64⌝ ∗ _) ?_
              refine Reaches.pure_left fun ⟨hp_nz, hp_al, hp_va, _⟩ => ?_
              sym_steps; sym_stack_free
              sep_rw [Entails.of_eq (split_sret_stp_pair rb.x8 (BitVec.ofNat 64 cap) rb_ret.x0)]
              sym_ret
              have hbuf := vecBufOwn_of_alloc_zeroed Block (elemSize := 1) hcap_pos hp_nz hp_al
                (by simpa using hcap_max) (by simpa using hp_va)
              simp only [Nat.one_mul] at hbuf; sep_apply hbuf
              sym_pack_post [rb_ret.x0]
    · obtain rfl : cap = 0 := by omega
      simp only [Nat.lt_irrefl, ↓reduceIte, List.replicate_zero, ite_self]
      sym_steps
      sym_branch hbr_cap0
      · sym_steps; sym_stack_free
        sep_rw [Entails.of_eq (split_sret_stp_pair rb.x8 0#64 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)))]
        have h1eq : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := rfl
        rw [h1eq]; sym_ret
        have hdang := RustVecBufOwn.new_dangling Block 1 1#64 (by decide) (by decide) maxReq
        refine Entails.trans ?_ (bupd_intro _)
        refine Entails.trans ?_ (sepExists_intro _ 1#64)
        refine pure_sepConj_intro_left ⟨by decide, False.elim⟩ ?_
        refine Entails.trans (Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono_left _ hdang)) (by sep_perm)
      · exfalso; rw [hx0] at hbr_cap0; simp at hbr_cap0

private theorem try_allocate_in_136_code_eq (atom : CodeAtom) (pl : LinkPlacement)
    (hok : TryAllocIn136AtomOk atom) (hven : ∀ off, pl.veneerAt atom.id off = none) :
    CodeAtomLoaded atom pl =
      CodeAtomLoaded tryAllocIn136CanonAtom (remapSingleAtomPl pl atom.id tryAllocIn136CanonAtom.id) :=
  codeAtomLoaded_retag_sym_call26 atom tryAllocIn136CanonAtom pl hok.align_eq hok.bytes_eq hok.relocs_eq
    (by intro r hr; simp [tryAllocIn136CanonAtom, tryAllocIn136Relocs] at hr
        rcases hr with rfl | rfl | rfl <;> exact ⟨rfl, _, _, rfl⟩) hven

/-- Byte-matched, pool-polymorphic `AbiCallOk` for the `136`-byte `u8`-specialized
    `RawVecInner::try_allocate_in` atom on the `AllocInit::Uninitialized` path. -/
theorem try_allocate_in_136_uninit_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : AllocOnlyPoolOps B onExit pl) (atom : CodeAtom) (hok : TryAllocIn136AtomOk atom)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (cap : Nat) (b : B) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx) (hcode : ctx ⊢ CodeAtomLoaded atom pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (tryAllocIn136UninitPoolSpec ops cap b maxReq) := by
  have hcode' : ctx ⊢ CodeAtomLoaded tryAllocIn136CanonAtom (remapSingleAtomPl pl atom.id tryAllocIn136CanonAtom.id) := by
    rw [← try_allocate_in_136_code_eq atom pl hok hven]; exact hcode
  let ops' := ops.retag atom.id tryAllocIn136CanonAtom.id
  exact try_allocate_in_136_core_ok ops'.Heap ops'.Block ops'.CanAlloc ops'.afterAlloc
    ops'.allocStackNeed false cap b maxReq (fun _ => rfl)
    (AbiCallOk.mono_ctx hops_ctx ops'.no_alloc_shim_ok)
    (AbiCallOk.mono_ctx hops_ctx (ops'.rust_alloc_ok b)) hcode'

/-- Symbol-address wrapper for `try_allocate_in_136_uninit_atom_ok`. -/
theorem try_allocate_in_136_uninit_sym_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : AllocOnlyPoolOps B onExit pl) (atom : CodeAtom) {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr atom.id) (hok : TryAllocIn136AtomOk atom)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (cap : Nat) (b : B) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx) (hcode : ctx ⊢ CodeAtomLoaded atom pl) :
    AbiCallOk onExit (pl.symAddr sym) ctx (tryAllocIn136UninitPoolSpec ops cap b maxReq) := by
  rw [hsym]; exact try_allocate_in_136_uninit_atom_ok ops atom hok hven cap b maxReq hops_ctx hcode

/-- Byte-matched, pool-polymorphic `AbiCallOk` for the `136`-byte `u8`-specialized
    `RawVecInner::try_allocate_in` atom on the `AllocInit::Zeroed` path. -/
theorem try_allocate_in_136_zeroed_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : AllocZeroedPoolOps B onExit pl) (atom : CodeAtom) (hok : TryAllocIn136AtomOk atom)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (cap : Nat) (b : B) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx) (hcode : ctx ⊢ CodeAtomLoaded atom pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (tryAllocIn136ZeroedPoolSpec ops cap b maxReq) := by
  have hcode' : ctx ⊢ CodeAtomLoaded tryAllocIn136CanonAtom (remapSingleAtomPl pl atom.id tryAllocIn136CanonAtom.id) := by
    rw [← try_allocate_in_136_code_eq atom pl hok hven]; exact hcode
  let ops' := ops.retag atom.id tryAllocIn136CanonAtom.id
  exact try_allocate_in_136_core_ok ops'.Heap ops'.Block ops'.CanAllocZeroed ops'.afterAllocZeroed
    ops'.allocZeroedStackNeed true cap b maxReq (fun _ => rfl)
    (AbiCallOk.mono_ctx hops_ctx ops'.no_alloc_shim_ok)
    (AbiCallOk.mono_ctx hops_ctx (ops'.rust_alloc_zeroed_ok b)) hcode'

/-- Symbol-address wrapper for `try_allocate_in_136_zeroed_atom_ok`. -/
theorem try_allocate_in_136_zeroed_sym_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : AllocZeroedPoolOps B onExit pl) (atom : CodeAtom) {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr atom.id) (hok : TryAllocIn136AtomOk atom)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (cap : Nat) (b : B) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx) (hcode : ctx ⊢ CodeAtomLoaded atom pl) :
    AbiCallOk onExit (pl.symAddr sym) ctx (tryAllocIn136ZeroedPoolSpec ops cap b maxReq) := by
  rw [hsym]; exact try_allocate_in_136_zeroed_atom_ok ops atom hok hven cap b maxReq hops_ctx hcode

/-- Unified `zeroed : Bool` `AbiCallOk` for the `136`-byte `u8`-specialized
    `RawVecInner::try_allocate_in` atom. -/
theorem try_allocate_in_136_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : AllocZeroedPoolOps B onExit pl) (atom : CodeAtom) (hok : TryAllocIn136AtomOk atom)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (cap : Nat) (zeroed : Bool) (b : B) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx) (hcode : ctx ⊢ CodeAtomLoaded atom pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (tryAllocIn136PoolSpec ops cap zeroed b maxReq) := by
  cases zeroed with
  | false => exact try_allocate_in_136_uninit_atom_ok ops.toAllocOnlyPoolOps atom hok hven cap b maxReq hops_ctx hcode
  | true => exact try_allocate_in_136_zeroed_atom_ok ops atom hok hven cap b maxReq hops_ctx hcode

/-- Symbol-address wrapper for `try_allocate_in_136_atom_ok`. -/
theorem try_allocate_in_136_sym_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : AllocZeroedPoolOps B onExit pl) (atom : CodeAtom) {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr atom.id) (hok : TryAllocIn136AtomOk atom)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (cap : Nat) (zeroed : Bool) (b : B) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx) (hcode : ctx ⊢ CodeAtomLoaded atom pl) :
    AbiCallOk onExit (pl.symAddr sym) ctx (tryAllocIn136PoolSpec ops cap zeroed b maxReq) := by
  rw [hsym]; exact try_allocate_in_136_atom_ok ops atom hok hven cap zeroed b maxReq hops_ctx hcode

/-! ## 7. Variant 4: `112`-Byte `u8`-Specialized Non-Zeroed `try_allocate_in` -/

private theorem try_allocate_in_112_canon_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : AllocOnlyPoolOps B onExit pl) (cap : Nat) (b : B) (maxReq : Nat)
    (hven : ∀ off, pl.veneerAt tryAllocIn112CanonAtom.id off = none)
    (hops_ctx : ctx ⊢ ops.Ctx)
    (hcode : ctx ⊢ CodeAtomLoaded tryAllocIn112CanonAtom pl) :
    AbiCallOk onExit (pl.atomAddr tryAllocIn112CanonAtom.id) ctx
      (tryAllocIn112PoolSpec ops cap b maxReq) := by
  have hven1 := hven 0x1c; have hven2 := hven 0x28
  have hshim := AbiCallOk.mono_ctx hops_ctx ops.no_alloc_shim_ok
  have halloc := AbiCallOk.mono_ctx hops_ctx (ops.rust_alloc_ok b)
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [tryAllocIn112PoolSpec]
  refine reaches_pure_4th fun ⟨hx0, hx8_nz, hx8_al, hx8_bnd, hcap_max, hcap62, hcan⟩ => ?_
  have hcap_lt63 : cap < 2 ^ 63 := by omega
  have hcap_toNat : (BitVec.ofNat 64 cap).toNat = cap := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  have halign1 : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat = 1 := rfl
  sym_stack_alloc 32; sym_steps
  sym_branch hbr_b63
  · exfalso; rw [hx0, Pure.getLsbD_63_false_of_lt hcap_lt63] at hbr_b63; exact Bool.false_ne_true hbr_b63
  · by_cases hcap_pos : 0 < cap
    · simp only [hcap_pos, ↓reduceIte]
      sym_steps
      sym_branch hbr_cap0
      · exfalso; rw [hx0] at hbr_cap0; simp only [beq_iff_eq] at hbr_cap0
        have hz := congrArg BitVec.toNat hbr_cap0; rw [hcap_toNat] at hz; simp at hz; omega
      · sym_call hshim; sym_steps; rw [hx0]
        have hpre_alloc :
            1 ≤ (BitVec.ofNat 64 cap).toNat ∧ (BitVec.ofNat 64 cap).toNat ≤ 2 ^ 62 ∧
            (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
            (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ (BitVec.ofNat 64 cap).toNat ∧
            ops.CanAlloc b (BitVec.ofNat 64 cap).toNat (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat := by
          rw [hcap_toNat, halign1]; exact ⟨hcap_pos, hcap62, by decide, hcap_pos, hcan hcap_pos⟩
        sym_call halloc
        sym_branch hbr_null
        · simp only [beq_iff_eq] at hbr_null; simp only [hbr_null, ne_eq, not_true_eq_false, false_and]
          exact reaches_contradict_false (by sep_cancel)
        · rw [hcap_toNat]
          refine Reaches.mono_pre
            (by sep_perm : _ ⊢
              ⌜rb_ret.x0 ≠ 0#64 ∧ rb_ret.x0.toNat % 16 = 0 ∧
                rb_ret.x0.toNat + cap ≤ USER_VA_LIMIT ∧ rb_ret.x0.toNat + cap ≤ 2 ^ 64⌝ ∗ _) ?_
          refine Reaches.pure_left fun ⟨hp_nz, hp_al, hp_va, _⟩ => ?_
          sym_steps; sym_stack_free
          sep_rw [Entails.of_eq (split_sret_stp_pair rb.x8 (BitVec.ofNat 64 cap) rb_ret.x0)]
          sym_ret
          have hbuf := RustVecBufOwn.of_alloc ops.Block (elemSize := 1) hcap_pos hp_nz hp_al
            (by simpa using hcap_max) (by simpa using hp_va)
          simp only [Nat.one_mul] at hbuf; sep_apply hbuf
          sym_pack_post [rb_ret.x0]
    · obtain rfl : cap = 0 := by omega
      simp only [Nat.lt_irrefl, ↓reduceIte]
      sym_steps
      sym_branch hbr_cap0
      · sym_steps; sym_stack_free
        sep_rw [Entails.of_eq (split_sret_stp_pair rb.x8 0#64 (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)))]
        have h1eq : BitVec.zeroExtend 64 (BitVec.truncate 32 1#64) = 1#64 := rfl
        rw [h1eq]; sym_ret
        have hdang := RustVecBufOwn.new_dangling ops.Block 1 1#64 (by decide) (by decide) maxReq
        refine Entails.trans ?_ (bupd_intro _)
        refine Entails.trans ?_ (sepExists_intro _ 1#64)
        refine pure_sepConj_intro_left ⟨by decide, False.elim⟩ ?_
        refine Entails.trans (Entails.trans (by sep_perm : _ ⊢ emp ∗ _) (sepConj_mono_left _ hdang)) (by sep_perm)
      · exfalso; rw [hx0] at hbr_cap0; simp at hbr_cap0

/-- Byte-matched, pool-polymorphic `AbiCallOk` for any `112`-byte `u8`-specialized non-zeroed
    `RawVecInner::try_allocate_in` atom. -/
theorem try_allocate_in_112_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : AllocOnlyPoolOps B onExit pl) (atom : CodeAtom) (hok : TryAllocIn112AtomOk atom)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (cap : Nat) (b : B) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx) (hcode : ctx ⊢ CodeAtomLoaded atom pl) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx (tryAllocIn112PoolSpec ops cap b maxReq) := by
  have heq := codeAtomLoaded_retag_sym_call26 atom tryAllocIn112CanonAtom pl hok.align_eq hok.bytes_eq
    hok.relocs_eq (by intro r hr; simp [tryAllocIn112CanonAtom, tryAllocIn112Relocs] at hr
                      rcases hr with rfl | rfl <;> exact ⟨rfl, _, _, rfl⟩) hven
  have hcode' : ctx ⊢ CodeAtomLoaded tryAllocIn112CanonAtom (remapSingleAtomPl pl atom.id tryAllocIn112CanonAtom.id) := by
    rw [← heq]; exact hcode
  exact try_allocate_in_112_canon_ok (ops.retag atom.id tryAllocIn112CanonAtom.id) cap b maxReq
    (fun _ => rfl) hops_ctx hcode'

/-- Symbol-address wrapper for `try_allocate_in_112_atom_ok`. -/
theorem try_allocate_in_112_sym_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : AllocOnlyPoolOps B onExit pl) (atom : CodeAtom) {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr atom.id) (hok : TryAllocIn112AtomOk atom)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (cap : Nat) (b : B) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx) (hcode : ctx ⊢ CodeAtomLoaded atom pl) :
    AbiCallOk onExit (pl.symAddr sym) ctx (tryAllocIn112PoolSpec ops cap b maxReq) := by
  rw [hsym]; exact try_allocate_in_112_atom_ok ops atom hok hven cap b maxReq hops_ctx hcode

end VerifiedLibraries.RustStd

end
