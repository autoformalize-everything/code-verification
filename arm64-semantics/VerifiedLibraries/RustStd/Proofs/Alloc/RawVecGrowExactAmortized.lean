/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.RustStd.Proofs.Alloc.RawVecOwn
public import VerifiedLibraries.RustStd.Proofs.Alloc.DoReservePool
public import VerifiedLibraries.RustStd.Proofs.Alloc.RawVecGrowOne
import VerifiedLibraries.RustStd.Proofs.Alloc.RawVecTemplates

/-!
# Canonical Pool-Polymorphic `RawVecInner::{grow_exact, grow_amortized}` Proofs

Byte-matched, placement-generic `AbiCallOk` proofs parameterized over an arbitrary
`finish_grow` target (`fgTarget : TargetRef`) and `x8` indirect-return (`sret`) contract,
together with turnkey `RawVecPoolOps` + `RustRawVecAt` specializations and an adapter from
`CrateFinishGrowAtomOk`:
1. `RawVecInner::grow_exact` (`76` B): exact capacity reservation (`(x0 = selfPtr, x1 = newCap)`);
2. `RawVecInner::grow_amortized` (`108` B, `minCap = 4` standard register schedule);
3. `RawVecInner::grow_amortized` (`108` B, `minCap = 4` alternate register schedule);
4. `RawVecInner::grow_amortized` (`108` B, `minCap = 8` for 1-byte elements).

Because all four atoms preserve `x2..x7` untouched across prologue and capacity arithmetic,
every theorem supports monomorphized `(self, newCap)`, half-monomorphized `(self, newCap, elemSize)`,
and layout-polymorphic `(self, newCap, elemAlign, elemSize)` `finish_grow` callees uniformly.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.ObjLink

/-! ## 1. Pure Amortized Capacity Model -/

/-- Amortized target capacity computed by `RawVecInner::grow_amortized(self, len)`:
    `max minCap (max (len + 1) (2 * oldCap))`. -/
@[expose] def rawVecGrowAmortizedCap (minCap oldCap len : Nat) : Nat :=
  Nat.max minCap (Nat.max (len + 1) (2 * oldCap))

theorem rawVecGrowAmortizedCap_ge_min (minCap oldCap len : Nat) :
    minCap ≤ rawVecGrowAmortizedCap minCap oldCap len :=
  Nat.le_max_left _ _

theorem rawVecGrowAmortizedCap_ge_len_succ (minCap oldCap len : Nat) :
    len + 1 ≤ rawVecGrowAmortizedCap minCap oldCap len :=
  Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)

theorem rawVecGrowAmortizedCap_ge_double (minCap oldCap len : Nat) :
    2 * oldCap ≤ rawVecGrowAmortizedCap minCap oldCap len :=
  Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)

theorem rawVecGrowAmortizedCap_ge_old (minCap oldCap len : Nat) :
    oldCap ≤ rawVecGrowAmortizedCap minCap oldCap len := by
  have := rawVecGrowAmortizedCap_ge_double minCap oldCap len; omega

theorem rawVecGrowAmortizedCap_pos {minCap : Nat} (hmin : 1 ≤ minCap) (oldCap len : Nat) :
    1 ≤ rawVecGrowAmortizedCap minCap oldCap len :=
  Nat.le_trans hmin (rawVecGrowAmortizedCap_ge_min minCap oldCap len)

theorem rawVecGrowAmortizedCap_eq_growOne_of_le {minCap oldCap len : Nat}
    (hmin : 1 ≤ minCap) (hle : len ≤ oldCap) :
    rawVecGrowAmortizedCap minCap oldCap len = Pure.rawVecGrowOneCap minCap oldCap := by
  unfold rawVecGrowAmortizedCap Pure.rawVecGrowOneCap
  apply Nat.le_antisymm
  · refine Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.max_le.mpr ⟨?_, Nat.le_max_right _ _⟩⟩
    have h1 : minCap ≤ max minCap (2 * oldCap) := Nat.le_max_left _ _
    have h2 : 2 * oldCap ≤ max minCap (2 * oldCap) := Nat.le_max_right _ _
    change len + 1 ≤ max minCap (2 * oldCap)
    omega
  · exact Nat.max_le.mpr ⟨Nat.le_max_left _ _,
      Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)⟩

/-! ## 2. Canonical Bytes, Relocations, & Shape-Matching Predicates -/

/-- Canonical `76`-byte `RawVecInner::grow_exact` code bytes. -/
@[expose] def rawVecGrowExactBytes : List (BitVec 8) := [
  0xff#8, 0x03#8, 0x01#8, 0xd1#8, 0xfd#8, 0x7b#8, 0x02#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x03#8, 0xa9#8, 0xfd#8, 0x83#8, 0x00#8, 0x91#8,
  0xe8#8, 0x23#8, 0x00#8, 0x91#8, 0xf3#8, 0x03#8, 0x01#8, 0xaa#8, 0xf4#8, 0x03#8, 0x00#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
  0xe8#8, 0x0b#8, 0x40#8, 0xb9#8, 0x68#8, 0x00#8, 0x00#8, 0x36#8, 0xe0#8, 0x0b#8, 0x40#8, 0xf9#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8,
  0xe8#8, 0x0b#8, 0x40#8, 0xf9#8, 0x00#8, 0x00#8, 0x80#8, 0x92#8, 0x93#8, 0x22#8, 0x00#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x43#8, 0xa9#8,
  0xfd#8, 0x7b#8, 0x42#8, 0xa9#8, 0xff#8, 0x03#8, 0x01#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
]

/-- Single `.call26` relocation at `+0x1c` targeting `fgTarget` for `RawVecInner::grow_exact`. -/
@[expose] def rawVecGrowExactRelocsOf (fgTarget : TargetRef) : List RelocSite := [
  { offset := 0x1c, kind := .call26, target := fgTarget, addend := 0 }
]

/-- Shape-matching predicate for a `76`-byte `RawVecInner::grow_exact` atom calling `fgTarget`. -/
structure RawVecGrowExactAtomOk (fgTarget : TargetRef) (atom : CodeAtom) : Prop where
  align_eq  : atom.align = 4 := by rfl
  bytes_eq  : atom.bytes = rawVecGrowExactBytes := by decide
  relocs_eq : atom.relocs = rawVecGrowExactRelocsOf fgTarget := by rfl

/-- Single `.call26` relocation at `+0x3c` targeting `fgTarget` for `RawVecInner::grow_amortized`. -/
@[expose] def rawVecGrowAmortizedRelocsOf (fgTarget : TargetRef) : List RelocSite := [
  { offset := 0x3c, kind := .call26, target := fgTarget, addend := 0 }
]

/-- Canonical `108`-byte `RawVecInner::grow_amortized` code bytes (`minCap = 4`, standard schedule). -/
@[expose] def rawVecGrowAmortizedMin4Bytes : List (BitVec 8) := [
  0xff#8, 0x03#8, 0x01#8, 0xd1#8, 0xfd#8, 0x7b#8, 0x02#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x03#8, 0xa9#8, 0xfd#8, 0x83#8, 0x00#8, 0x91#8,
  0x09#8, 0x00#8, 0x40#8, 0xf9#8, 0x2a#8, 0x04#8, 0x00#8, 0x91#8, 0x88#8, 0x00#8, 0x80#8, 0x52#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8,
  0x29#8, 0xf9#8, 0x7f#8, 0xd3#8, 0x5f#8, 0x01#8, 0x09#8, 0xeb#8, 0x29#8, 0x95#8, 0x81#8, 0x9a#8, 0x3f#8, 0x11#8, 0x00#8, 0xf1#8,
  0x34#8, 0x81#8, 0x88#8, 0x9a#8, 0xe8#8, 0x23#8, 0x00#8, 0x91#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
  0xe8#8, 0x0b#8, 0x40#8, 0xb9#8, 0x68#8, 0x00#8, 0x00#8, 0x36#8, 0xe0#8, 0x07#8, 0x41#8, 0xa9#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8,
  0xe8#8, 0x0b#8, 0x40#8, 0xf9#8, 0x00#8, 0x00#8, 0x80#8, 0x92#8, 0x74#8, 0x22#8, 0x00#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x43#8, 0xa9#8,
  0xfd#8, 0x7b#8, 0x42#8, 0xa9#8, 0xff#8, 0x03#8, 0x01#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
]

/-- Shape-matching predicate for the `108`-byte `minCap = 4` (standard schedule) `grow_amortized` atom. -/
structure RawVecGrowAmortizedMin4AtomOk (fgTarget : TargetRef) (atom : CodeAtom) : Prop where
  align_eq  : atom.align = 4 := by rfl
  bytes_eq  : atom.bytes = rawVecGrowAmortizedMin4Bytes := by decide
  relocs_eq : atom.relocs = rawVecGrowAmortizedRelocsOf fgTarget := by rfl

/-- Canonical `108`-byte `RawVecInner::grow_amortized` code bytes (`minCap = 4`, alternate `x8`/`x9` schedule). -/
@[expose] def rawVecGrowAmortizedMin4AltBytes : List (BitVec 8) := [
  0xff#8, 0x03#8, 0x01#8, 0xd1#8, 0xfd#8, 0x7b#8, 0x02#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x03#8, 0xa9#8, 0xfd#8, 0x83#8, 0x00#8, 0x91#8,
  0x08#8, 0x00#8, 0x40#8, 0xf9#8, 0x29#8, 0x04#8, 0x00#8, 0x91#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0x08#8, 0xf9#8, 0x7f#8, 0xd3#8,
  0x3f#8, 0x01#8, 0x08#8, 0xeb#8, 0x89#8, 0x00#8, 0x80#8, 0x52#8, 0x08#8, 0x95#8, 0x81#8, 0x9a#8, 0x1f#8, 0x11#8, 0x00#8, 0xf1#8,
  0x14#8, 0x81#8, 0x89#8, 0x9a#8, 0xe8#8, 0x23#8, 0x00#8, 0x91#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
  0xe8#8, 0x0b#8, 0x40#8, 0xb9#8, 0x68#8, 0x00#8, 0x00#8, 0x36#8, 0xe0#8, 0x07#8, 0x41#8, 0xa9#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8,
  0xe8#8, 0x0b#8, 0x40#8, 0xf9#8, 0x00#8, 0x00#8, 0x80#8, 0x92#8, 0x74#8, 0x22#8, 0x00#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x43#8, 0xa9#8,
  0xfd#8, 0x7b#8, 0x42#8, 0xa9#8, 0xff#8, 0x03#8, 0x01#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
]

/-- Shape-matching predicate for the `108`-byte `minCap = 4` (alternate schedule) `grow_amortized` atom. -/
structure RawVecGrowAmortizedMin4AltAtomOk (fgTarget : TargetRef) (atom : CodeAtom) : Prop where
  align_eq  : atom.align = 4 := by rfl
  bytes_eq  : atom.bytes = rawVecGrowAmortizedMin4AltBytes := by decide
  relocs_eq : atom.relocs = rawVecGrowAmortizedRelocsOf fgTarget := by rfl

/-- Canonical `108`-byte `RawVecInner::grow_amortized` code bytes (`minCap = 8`). -/
@[expose] def rawVecGrowAmortizedMin8Bytes : List (BitVec 8) := [
  0xff#8, 0x03#8, 0x01#8, 0xd1#8, 0xfd#8, 0x7b#8, 0x02#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x03#8, 0xa9#8, 0xfd#8, 0x83#8, 0x00#8, 0x91#8,
  0x09#8, 0x00#8, 0x40#8, 0xf9#8, 0x2a#8, 0x04#8, 0x00#8, 0x91#8, 0x08#8, 0x01#8, 0x80#8, 0x52#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8,
  0x29#8, 0xf9#8, 0x7f#8, 0xd3#8, 0x5f#8, 0x01#8, 0x09#8, 0xeb#8, 0x29#8, 0x95#8, 0x81#8, 0x9a#8, 0x3f#8, 0x21#8, 0x00#8, 0xf1#8,
  0x34#8, 0x81#8, 0x88#8, 0x9a#8, 0xe8#8, 0x23#8, 0x00#8, 0x91#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
  0xe8#8, 0x0b#8, 0x40#8, 0xb9#8, 0x68#8, 0x00#8, 0x00#8, 0x36#8, 0xe0#8, 0x0b#8, 0x40#8, 0xf9#8, 0x04#8, 0x00#8, 0x00#8, 0x14#8,
  0xe8#8, 0x0b#8, 0x40#8, 0xf9#8, 0x00#8, 0x00#8, 0x80#8, 0x92#8, 0x74#8, 0x22#8, 0x00#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x43#8, 0xa9#8,
  0xfd#8, 0x7b#8, 0x42#8, 0xa9#8, 0xff#8, 0x03#8, 0x01#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8
]

/-- Shape-matching predicate for the `108`-byte `minCap = 8` `grow_amortized` atom. -/
structure RawVecGrowAmortizedMin8AtomOk (fgTarget : TargetRef) (atom : CodeAtom) : Prop where
  align_eq  : atom.align = 4 := by rfl
  bytes_eq  : atom.bytes = rawVecGrowAmortizedMin8Bytes := by decide
  relocs_eq : atom.relocs = rawVecGrowAmortizedRelocsOf fgTarget := by rfl

/-! ## 3. Higher-Order `sret` `finish_grow`, `grow_exact`, & `grow_amortized` Contracts -/

/-- Generic `x8` indirect-return (`sret`) contract for any `RawVecInner::finish_grow` callee
    invoked by `grow_exact` or `grow_amortized` (`x0 = selfPtr, x1 = newCap, x8 = outPtr`),
    passing `x2..x5` through unchanged via `extraPre`. -/
@[expose] def rawVecSretFinishGrowSpec
    (extraPre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop)
    (selfPtr oldPtr : BitVec 64) (oldCap newCap : Nat)
    (payloadIn : SepProp) (payloadOut : BitVec 64 → SepProp)
    (fgStackNeed : Nat) : AbiSpec where
  stackNeed := fgStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1 = BitVec.ofNat 64 newCap ∧
      rb.x8 ≠ 0#64 ∧ rb.x8.toNat % 8 = 0 ∧ rb.x8.toNat + 24 ≤ 2 ^ 64 ∧
      selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      extraPre rb.x2 rb.x3 rb.x4 rb.x5⌝ ∗
    ptsToUninit rb.x8 24 ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
    ptsToU64 (selfPtr + 8#64) .full oldPtr ∗ payloadIn
  post := fun rb _ =>
    ∃ₛ (newPtr w2 : BitVec 64),
      ptsToU64 rb.x8 .full 0#64 ∗ ptsToU64 (rb.x8 + 8#64) .full newPtr ∗
      ptsToU64 (rb.x8 + 16#64) .full w2 ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
      ptsToU64 (selfPtr + 8#64) .full oldPtr ∗ payloadOut newPtr

#derive_abi_frames rawVecSretFinishGrowSpec

/-- General `finish_grow`-polymorphic contract for `RawVecInner::grow_exact(selfPtr, newCap)`. -/
@[expose] def rawVecGrowExactSpec
    (extraPre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop)
    (selfPtr oldPtr : BitVec 64) (oldCap newCap : Nat)
    (payloadIn : SepProp) (payloadOut : BitVec 64 → SepProp)
    (fgStackNeed : Nat) : AbiSpec where
  stackNeed := 64 + fgStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1 = BitVec.ofNat 64 newCap ∧
      selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      extraPre rb.x2 rb.x3 rb.x4 rb.x5⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
    ptsToU64 (selfPtr + 8#64) .full oldPtr ∗ payloadIn
  post := fun _ rb' =>
    ∃ₛ newPtr : BitVec 64,
      ⌜rb'.x0 = 0xffff_ffff_ffff_ffff#64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗ payloadOut newPtr

#derive_abi_frames rawVecGrowExactSpec

/-- General `finish_grow`-polymorphic contract for `RawVecInner::grow_amortized(selfPtr, len)`. -/
@[expose] def rawVecGrowAmortizedSpec (minCap : Nat)
    (extraPre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop)
    (selfPtr oldPtr : BitVec 64) (oldCap len : Nat)
    (payloadIn : SepProp) (payloadOut : BitVec 64 → SepProp)
    (fgStackNeed : Nat) : AbiSpec where
  stackNeed := 64 + fgStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1 = BitVec.ofNat 64 len ∧
      selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      rawVecGrowAmortizedCap minCap oldCap len < 2 ^ 64 ∧
      extraPre rb.x2 rb.x3 rb.x4 rb.x5⌝ ∗
    ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
    ptsToU64 (selfPtr + 8#64) .full oldPtr ∗ payloadIn
  post := fun _ rb' =>
    let newCap := rawVecGrowAmortizedCap minCap oldCap len
    ∃ₛ newPtr : BitVec 64,
      ⌜rb'.x0 = 0xffff_ffff_ffff_ffff#64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 newCap) ∗
      ptsToU64 (selfPtr + 8#64) .full newPtr ∗ payloadOut newPtr

#derive_abi_frames rawVecGrowAmortizedSpec

/-! ## 4. Pool-Polymorphic `RawVecPoolOps` + `RustRawVecAt` Contracts & Adapter -/

/-- Pool-polymorphic `sret` `finish_grow` specialization over `RawVecPoolOps` and `RawVecLayout`. -/
@[expose] def rawVecFinishGrowPoolSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl)
    (extraPre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop)
    (L : RawVecLayout) (selfPtr oldPtr : BitVec 64) (oldCap newCap : Nat)
    (bs : List (BitVec 8)) (b : B) (fgStackNeed : Nat)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec :=
  rawVecSretFinishGrowSpec extraPre selfPtr oldPtr oldCap newCap
    (⌜L.Valid ∧ 1 ≤ newCap ∧ oldCap ≤ newCap ∧
        L.elemSize * newCap ≤ maxReq ∧ L.elemSize * newCap ≤ 2 ^ 62 ∧
        ops.CanGrow b L.elemAlign L.elemSize oldCap newCap⌝ ∗
      RustVecBufOwn ops.Block L.elemSize oldCap oldPtr bs maxReq ∗ ops.Heap b)
    (fun newPtr =>
      RustVecBufOwn ops.Block L.elemSize newCap newPtr bs maxReq ∗
      ops.Heap (ops.afterGrow b L.elemSize oldCap newCap))
    fgStackNeed

#derive_abi_frames rawVecFinishGrowPoolSpec

/-- Pool-polymorphic `RawVecInner::grow_exact` contract over `RawVecPoolOps` and `RustRawVecAt`. -/
@[expose] def rawVecGrowExactPoolSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl)
    (extraPre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop)
    (L : RawVecLayout) (selfPtr oldPtr : BitVec 64) (oldCap newCap : Nat)
    (bs : List (BitVec 8)) (b : B) (fgStackNeed : Nat)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := 64 + fgStackNeed
  pre := fun rb =>
    ⌜rb.x0 = selfPtr ∧ rb.x1 = BitVec.ofNat 64 newCap ∧
      extraPre rb.x2 rb.x3 rb.x4 rb.x5 ∧
      L.Valid ∧ 1 ≤ newCap ∧ oldCap ≤ newCap ∧
      L.elemSize * newCap ≤ maxReq ∧ L.elemSize * newCap ≤ 2 ^ 62 ∧
      ops.CanGrow b L.elemAlign L.elemSize oldCap newCap⌝ ∗
    RustRawVecAt ops.Block L.elemSize selfPtr oldCap oldPtr bs maxReq ∗ ops.Heap b
  post := fun _ rb' =>
    ∃ₛ newPtr : BitVec 64,
      ⌜rb'.x0 = 0xffff_ffff_ffff_ffff#64⌝ ∗
      RustRawVecAt ops.Block L.elemSize selfPtr newCap newPtr bs maxReq ∗
      ops.Heap (ops.afterGrow b L.elemSize oldCap newCap)

#derive_abi_frames rawVecGrowExactPoolSpec

/-- Pool-polymorphic `RawVecInner::grow_amortized` contract over `RawVecPoolOps` and `RustRawVecAt`. -/
@[expose] def rawVecGrowAmortizedPoolSpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl) (minCap : Nat)
    (extraPre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop)
    (L : RawVecLayout) (selfPtr oldPtr : BitVec 64) (oldCap len : Nat)
    (bs : List (BitVec 8)) (b : B) (fgStackNeed : Nat)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := 64 + fgStackNeed
  pre := fun rb =>
    let newCap := rawVecGrowAmortizedCap minCap oldCap len
    ⌜rb.x0 = selfPtr ∧ rb.x1 = BitVec.ofNat 64 len ∧
      extraPre rb.x2 rb.x3 rb.x4 rb.x5 ∧ L.Valid ∧ 1 ≤ minCap ∧
      L.elemSize * newCap ≤ maxReq ∧ L.elemSize * newCap ≤ 2 ^ 62 ∧
      ops.CanGrow b L.elemAlign L.elemSize oldCap newCap⌝ ∗
    RustRawVecAt ops.Block L.elemSize selfPtr oldCap oldPtr bs maxReq ∗ ops.Heap b
  post := fun _ rb' =>
    let newCap := rawVecGrowAmortizedCap minCap oldCap len
    ∃ₛ newPtr : BitVec 64,
      ⌜rb'.x0 = 0xffff_ffff_ffff_ffff#64⌝ ∗
      RustRawVecAt ops.Block L.elemSize selfPtr newCap newPtr bs maxReq ∗
      ops.Heap (ops.afterGrow b L.elemSize oldCap newCap)

#derive_abi_frames rawVecGrowAmortizedPoolSpec

/-- Lift any `CrateFinishGrowAtomOk` proof (`crate_finish_grow_atom_ok`) directly into
    `rawVecFinishGrowPoolSpec` (for layout-polymorphic `(x2 = align, x3 = elemSize)` callees). -/
theorem crate_finish_grow_to_pool_sret_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (fgAtom : CodeAtom) (hok : CrateFinishGrowAtomOk fgAtom)
    (hven : ∀ off, pl.veneerAt fgAtom.id off = none)
    (L : RawVecLayout) (selfPtr oldPtr : BitVec 64) (oldCap newCap : Nat)
    (bs : List (BitVec 8)) (b : B) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hops_ctx : ctx ⊢ ops.Ctx) (hcode_fg : ctx ⊢ CodeAtomLoaded fgAtom pl) :
    AbiCallOk onExit (pl.resolveTarget (.atom fgAtom.id 0) 0) ctx
      (rawVecFinishGrowPoolSpec ops
        (fun x2 x3 _ _ => x2.toNat = L.elemAlign ∧ x3.toNat = L.elemSize)
        L selfPtr oldPtr oldCap newCap bs b
        (48 + Nat.max ops.allocStackNeed ops.reallocStackNeed) maxReq) := by
  have hbase : pl.resolveTarget (.atom fgAtom.id 0) 0 = pl.atomAddr fgAtom.id := by
    simp [LinkPlacement.resolveTarget, LinkPlacement.targetBase]
  rw [hbase]
  have hfg := crate_finish_grow_atom_ok ops fgAtom hok hven selfPtr oldPtr
    L.elemAlign L.elemSize oldCap newCap bs b maxReq hops_ctx hcode_fg
  refine AbiCallOk.conseq
    (by dsimp only [crateFinishGrowPoolSpec, rawVecFinishGrowPoolSpec, rawVecSretFinishGrowSpec]
        exact Nat.le_refl _)
    (fun rb => ?_) (fun rb _ => ?_) hfg
  · dsimp only [rawVecFinishGrowPoolSpec, rawVecSretFinishGrowSpec, crateFinishGrowPoolSpec]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx8_nz, hx8_al, hx8_bnd, hs_nz, hs_al, hs_bnd, hx2, hx3⟩ => ?_
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜L.Valid ∧ 1 ≤ newCap ∧ oldCap ≤ newCap ∧
        L.elemSize * newCap ≤ maxReq ∧ L.elemSize * newCap ≤ 2 ^ 62 ∧
        ops.CanGrow b L.elemAlign L.elemSize oldCap newCap⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun ⟨hL, hnew1, hold_le, hmax, hreq62, hcan⟩ => ?_
    have hal16 := Pure.isPow2Align16_le_16 hL.2.1
    refine pure_sepConj_intro_left
      ⟨hx0, hx1, hx2, hx3, hx8_nz, hx8_al, hx8_bnd, hL.1, hal16, hL.2.2.1, hnew1, hold_le, hmax, hreq62, hcan⟩ ?_
    unfold RustRawVecAt
    refine Entails.trans (by sep_perm : _ ⊢
      ptsToUninit rb.x8 24 ∗
      (ptsToU64 selfPtr .full (BitVec.ofNat 64 oldCap) ∗
        ptsToU64 (selfPtr + 8#64) .full oldPtr ∗
        RustVecBufOwn ops.Block L.elemSize oldCap oldPtr bs maxReq) ∗
      ops.Heap b) ?_
    refine sepConj_mono_right _ (sepConj_mono_left _ ?_)
    exact pure_sepConj_intro_left ⟨hs_nz, hs_al, hs_bnd⟩ Entails.rfl
  · dsimp only [rawVecFinishGrowPoolSpec, rawVecSretFinishGrowSpec, crateFinishGrowPoolSpec]
    refine sepExists_elim fun newPtr => ?_
    refine Entails.trans ?_ (sepExists_intro _ newPtr)
    refine Entails.trans ?_ (sepExists_intro _ (BitVec.ofNat 64 (L.elemSize * newCap)))
    sep_perm

/-! ## 5. Shared Private Helpers & Canonical Atoms -/

attribute [local simp]
  rawVecSretFinishGrowSpec_frameX16 rawVecSretFinishGrowSpec_frameX30

private def canonFgSym : String := "__ruststd_canon_finish_grow"

private def growExactCanonAtom : CodeAtom :=
  { id := ⟨"__ruststd_grow_exact_amort", 0⟩, debugName := ".text.unlikely.grow_exact",
    align := 4, bytes := rawVecGrowExactBytes, relocs := rawVecGrowExactRelocsOf (.sym canonFgSym false) }

private def growAmortMin4CanonAtom : CodeAtom :=
  { id := ⟨"__ruststd_grow_exact_amort", 1⟩, debugName := ".text.unlikely.grow_amortized_min4",
    align := 4, bytes := rawVecGrowAmortizedMin4Bytes, relocs := rawVecGrowAmortizedRelocsOf (.sym canonFgSym false) }

private def growAmortMin4AltCanonAtom : CodeAtom :=
  { id := ⟨"__ruststd_grow_exact_amort", 2⟩, debugName := ".text.unlikely.grow_amortized_min4_alt",
    align := 4, bytes := rawVecGrowAmortizedMin4AltBytes, relocs := rawVecGrowAmortizedRelocsOf (.sym canonFgSym false) }

private def growAmortMin8CanonAtom : CodeAtom :=
  { id := ⟨"__ruststd_grow_exact_amort", 3⟩, debugName := ".text.unlikely.grow_amortized_min8",
    align := 4, bytes := rawVecGrowAmortizedMin8Bytes, relocs := rawVecGrowAmortizedRelocsOf (.sym canonFgSym false) }

private def remapFgTargetPl (pl : LinkPlacement) (srcId dstId : AtomId)
    (fgTarget : TargetRef) : LinkPlacement where
  atomAddr id := if id == dstId then pl.atomAddr srcId else pl.atomAddr id
  symAddr s := if s == canonFgSym then pl.resolveTarget fgTarget 0 else pl.symAddr s
  undefWeak s := if s == canonFgSym then pl.isUndefWeakTarget fgTarget else pl.undefWeak s
  gotSlot := pl.gotSlot
  veneerAt _ _ := none

private theorem codeAtomLoaded_retag_single_fg (a b : CodeAtom) (pl : LinkPlacement)
    (fgTarget : TargetRef) (off : Nat)
    (halign : a.align = b.align) (hbytes : a.bytes = b.bytes)
    (hrel_a : a.relocs = [{ offset := off, kind := .call26, target := fgTarget, addend := 0 }])
    (hrel_b : b.relocs = [{ offset := off, kind := .call26, target := .sym canonFgSym false, addend := 0 }])
    (hfg_nonweak : pl.isUndefWeakTarget fgTarget = false)
    (hven : ∀ o, pl.veneerAt a.id o = none) :
    CodeAtomLoaded a pl = CodeAtomLoaded b (remapFgTargetPl pl a.id b.id fgTarget) := by
  let pl' := remapFgTargetPl pl a.id b.id fgTarget
  let f : RelocSite → RelocSite := fun _ =>
    { offset := off, kind := .call26, target := .sym canonFgSym false, addend := 0 }
  refine codeAtomLoaded_branch26_map_eq a b pl pl' f halign hbytes
    (by simp [pl', remapFgTargetPl]) (by rw [hrel_a, hrel_b]; rfl)
    (by rw [hrel_a]; intro r hr; simp at hr; rw [hr]; exact Or.inl rfl)
    (by rw [hrel_a]; intro r hr; simp at hr; subst hr
        refine ⟨rfl, rfl, ?_, ?_⟩
        · simp [f, pl', remapFgTargetPl, LinkPlacement.resolveTarget, LinkPlacement.targetBase]
        · rw [hfg_nonweak]; rfl)
    hven (fun _ => rfl)

private theorem retag_single_fg_call_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (a b : CodeAtom) (fgTarget : TargetRef) (off : Nat) (specFg specOut : AbiSpec)
    (halign : a.align = b.align) (hbytes : a.bytes = b.bytes)
    (hrel_a : a.relocs = [{ offset := off, kind := .call26, target := fgTarget, addend := 0 }])
    (hrel_b : b.relocs = [{ offset := off, kind := .call26, target := .sym canonFgSym false, addend := 0 }])
    (hfg_nonweak : pl.isUndefWeakTarget fgTarget = false)
    (hven : ∀ o, pl.veneerAt a.id o = none)
    (hcode : ctx ⊢ CodeAtomLoaded a pl)
    (hfg : AbiCallOk onExit (pl.resolveTarget fgTarget 0) ctx specFg)
    (hcanon : ∀ (pl' : LinkPlacement),
      (∀ o, pl'.veneerAt b.id o = none) →
      (ctx ⊢ CodeAtomLoaded b pl') →
      AbiCallOk onExit (pl'.symAddr canonFgSym) ctx specFg →
      AbiCallOk onExit (pl'.atomAddr b.id) ctx specOut) :
    AbiCallOk onExit (pl.atomAddr a.id) ctx specOut := by
  let pl' := remapFgTargetPl pl a.id b.id fgTarget
  have heq := codeAtomLoaded_retag_single_fg a b pl fgTarget off halign hbytes hrel_a hrel_b hfg_nonweak hven
  have hcode' : ctx ⊢ CodeAtomLoaded b pl' := by rw [← heq]; exact hcode
  have hfg' : AbiCallOk onExit (pl'.symAddr canonFgSym) ctx specFg := by
    simpa [pl', remapFgTargetPl] using hfg
  have hres := hcanon pl' (fun _ => rfl) hcode' hfg'
  simpa [pl', remapFgTargetPl] using hres

private theorem reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C rest : SepProp} {P : Prop} {post : BitVec 64 → SepProp}
    (hk : P → Reaches onExit pc (A ∗ B ∗ C ∗ rest) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ ⌜P⌝ ∗ rest) post :=
  Reaches.mono_pre (P' := ⌜P⌝ ∗ (A ∗ B ∗ C ∗ rest)) (by sep_perm) (Reaches.pure_left hk)

private theorem split_zero_u64_to_u32 (p : BitVec 64) :
    ptsToU64 p .full 0#64 =
      (ptsTo p .full (leBytes32 0#32) ∗ ptsTo (p + 4#64) .full (leBytes32 0#32)) := by
  unfold ptsToU64
  change ptsTo p .full (leBytes32 0#32 ++ leBytes32 0#32) = _
  rw [ptsTo_append (by change 4 + 4 ≤ 2 ^ 64; decide)]; rfl

private theorem ptsToU64_pair_eq (p a b : BitVec 64) :
    ptsTo p .full (leBytes64 a ++ leBytes64 b) =
      (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) := by
  unfold ptsToU64; rw [ptsTo_append (by change 8 + 8 ≤ 2 ^ 64; decide)]; rfl

private theorem bv_lt_ofNat_iff {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x < BitVec.ofNat 64 y) ↔ x < y := by
  rw [BitVec.lt_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

private theorem bv_le_ofNat_iff {x y : Nat} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    (BitVec.ofNat 64 x ≤ BitVec.ofNat 64 y) ↔ x ≤ y := by
  rw [BitVec.le_def, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

private theorem grow_amortized_cap_bv_eq {minCap oldCap len : Nat}
    (hmin : minCap < 2 ^ 32) (hlt : rawVecGrowAmortizedCap minCap oldCap len < 2 ^ 64) :
    let dbl := BitVec.ofNat 64 oldCap <<< 1
    let inc := BitVec.ofNat 64 len + 1#64
    let step1 := if decide (inc ≤ dbl) = true then dbl else inc
    (if decide (BitVec.ofNat 64 minCap < step1) = true then step1
     else BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 minCap))) =
      BitVec.ofNat 64 (rawVecGrowAmortizedCap minCap oldCap len) := by
  have hmin64 : minCap < 2 ^ 64 := by omega
  have hinc64 : len + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt (rawVecGrowAmortizedCap_ge_len_succ minCap oldCap len) hlt
  have hdbl64 : 2 * oldCap < 2 ^ 64 := Nat.lt_of_le_of_lt (rawVecGrowAmortizedCap_ge_double minCap oldCap len) hlt
  have hlen64 : len < 2 ^ 64 := by omega
  have hdbl_eq : BitVec.ofNat 64 oldCap <<< 1 = BitVec.ofNat 64 (2 * oldCap) := Pure.bv_shl1_ofNat_eq oldCap
  have hinc_eq : BitVec.ofNat 64 len + 1#64 = BitVec.ofNat 64 (len + 1) := by
    rw [Pure.bv_add_eq_ofNat_of_lt64 (by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64]; change len + 1 < 2 ^ 64; exact hinc64)]
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlen64]; rfl
  have hzext : BitVec.zeroExtend 64 (BitVec.truncate 32 (BitVec.ofNat 64 minCap)) = BitVec.ofNat 64 minCap := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    rw [Nat.mod_eq_of_lt hmin64, Nat.mod_eq_of_lt hmin, Nat.mod_eq_of_lt hmin64]
  dsimp only []; rw [hdbl_eq, hinc_eq, hzext]
  have hstep1 :
      (if decide (BitVec.ofNat 64 (len + 1) ≤ BitVec.ofNat 64 (2 * oldCap)) = true
       then BitVec.ofNat 64 (2 * oldCap) else BitVec.ofNat 64 (len + 1)) =
      BitVec.ofNat 64 (Nat.max (len + 1) (2 * oldCap)) := by
    by_cases h : len + 1 ≤ 2 * oldCap
    · have hbv := (bv_le_ofNat_iff hinc64 hdbl64).mpr h
      simp only [hbv, decide_true, ↓reduceIte, Nat.max_eq_right h]
    · have hbv : ¬ (BitVec.ofNat 64 (len + 1) ≤ BitVec.ofNat 64 (2 * oldCap)) := by
        rw [bv_le_ofNat_iff hinc64 hdbl64]; exact h
      simp only [hbv, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.max_eq_left (by omega : 2 * oldCap ≤ len + 1)]
  rw [hstep1]
  have hmax64 : Nat.max (len + 1) (2 * oldCap) < 2 ^ 64 :=
    Nat.lt_of_le_of_lt (Nat.le_max_right minCap _) hlt
  unfold rawVecGrowAmortizedCap
  by_cases h2 : minCap < Nat.max (len + 1) (2 * oldCap)
  · have hbv := (bv_lt_ofNat_iff hmin64 hmax64).mpr h2
    simp only [hbv, decide_true, ↓reduceIte, Nat.max_eq_right (by omega : minCap ≤ Nat.max (len + 1) (2 * oldCap))]
  · have hbv : ¬ (BitVec.ofNat 64 minCap < BitVec.ofNat 64 (Nat.max (len + 1) (2 * oldCap))) := by
      rw [bv_lt_ofNat_iff hmin64 hmax64]; exact h2
    simp only [hbv, decide_false, Bool.false_eq_true, ↓reduceIte, Nat.max_eq_left (by omega : Nat.max (len + 1) (2 * oldCap) ≤ minCap)]

private theorem fg_attach_self_valid {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {entry : BitVec 64}
    (ops : RawVecPoolOps B onExit pl)
    (extraPre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop)
    (L : RawVecLayout) (selfPtr oldPtr : BitVec 64) (oldCap newCap : Nat)
    (bs : List (BitVec 8)) (b : B) (fgStackNeed maxReq : Nat)
    (hfg : AbiCallOk onExit entry ctx
      (rawVecFinishGrowPoolSpec ops extraPre L selfPtr oldPtr oldCap newCap bs b fgStackNeed maxReq)) :
    AbiCallOk onExit entry ctx
      (rawVecSretFinishGrowSpec extraPre selfPtr oldPtr oldCap newCap
        (⌜L.Valid ∧ 1 ≤ newCap ∧ oldCap ≤ newCap ∧
            L.elemSize * newCap ≤ maxReq ∧ L.elemSize * newCap ≤ 2 ^ 62 ∧
            ops.CanGrow b L.elemAlign L.elemSize oldCap newCap⌝ ∗
          RustVecBufOwn ops.Block L.elemSize oldCap oldPtr bs maxReq ∗ ops.Heap b)
        (fun newPtr =>
          ⌜selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
          RustVecBufOwn ops.Block L.elemSize newCap newPtr bs maxReq ∗
          ops.Heap (ops.afterGrow b L.elemSize oldCap newCap))
        fgStackNeed) := by
  have hfr := AbiCallOk.frame (⌜selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 16 ≤ 2 ^ 64⌝) hfg
  refine AbiCallOk.conseq
    (by dsimp only [rawVecFinishGrowPoolSpec, rawVecSretFinishGrowSpec]; exact Nat.le_refl _)
    (fun rb => ?_) (fun rb _ => ?_) hfr
  · dsimp only [AbiSpec.frame, rawVecFinishGrowPoolSpec, rawVecSretFinishGrowSpec]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hx8_nz, hx8_al, hx8_bnd, hs_nz, hs_al, hs_bnd, hextra⟩ => ?_
    refine Entails.trans (pure_sepConj_intro_left (And.intro hs_nz (And.intro hs_al hs_bnd)) Entails.rfl) ?_
    refine Entails.trans (Entails.of_eq (sepConj_comm _ _)) ?_
    exact sepConj_mono_left _ (pure_sepConj_intro_left ⟨hx0, hx1, hx8_nz, hx8_al, hx8_bnd, hs_nz, hs_al, hs_bnd, hextra⟩ Entails.rfl)
  · dsimp only [AbiSpec.frame, rawVecFinishGrowPoolSpec, rawVecSretFinishGrowSpec]
    simp only [sepExists_sepConj_left]
    refine sepExists_elim fun newPtr => sepExists_elim fun w2 => ?_
    refine Entails.trans ?_ (sepExists_intro _ newPtr)
    refine Entails.trans ?_ (sepExists_intro _ w2)
    sep_perm

/-! ## 6. `RawVecInner::grow_exact` (`76` B) Proofs -/

private theorem raw_vec_grow_exact_canon_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (extraPre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop)
    (selfPtr oldPtr : BitVec 64) (oldCap newCap : Nat)
    (payloadIn : SepProp) (payloadOut : BitVec 64 → SepProp) (fgStackNeed : Nat)
    (hven : ∀ off, pl.veneerAt growExactCanonAtom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded growExactCanonAtom pl)
    (hfg : AbiCallOk onExit (pl.symAddr canonFgSym) ctx
      (rawVecSretFinishGrowSpec extraPre selfPtr oldPtr oldCap newCap payloadIn payloadOut fgStackNeed)) :
    AbiCallOk onExit (pl.atomAddr growExactCanonAtom.id) ctx
      (rawVecGrowExactSpec extraPre selfPtr oldPtr oldCap newCap payloadIn payloadOut fgStackNeed) := by
  have hven1 := hven 0x1c
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [rawVecGrowExactSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hs_nz, hs_al, hs_bnd, hextra⟩ => ?_
  sym_stack_alloc 64; stack_frame split (rb.sp - 64#64) [8, 24, 16, 16]
  obtain ⟨hsret_nz, hsret_al, hsret_bnd⟩ := Pure.sp64_sret_props hsp hsp_bound
  sym_steps to 0x1c
  have hpre_fg :
      rb.x0 = selfPtr ∧ rb.x1 = BitVec.ofNat 64 newCap ∧
      (rb.sp - 64#64) + 8#64 ≠ 0#64 ∧ ((rb.sp - 64#64) + 8#64).toNat % 8 = 0 ∧
      ((rb.sp - 64#64) + 8#64).toNat + 24 ≤ 2 ^ 64 ∧
      selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      extraPre rb.x2 rb.x3 rb.x4 rb.x5 :=
    ⟨hx0, hx1, hsret_nz, hsret_al, hsret_bnd, hs_nz, hs_al, hs_bnd, hextra⟩
  sym_call hfg
  conv => arg 3; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun newPtr => Reaches.exists_left fun w2 => ?_
  sep_rw [Entails.of_eq (split_zero_u64_to_u32 ((rb.sp - 64#64) + 8#64))]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq selfPtr (BitVec.ofNat 64 oldCap) oldPtr).symm]
  sym_steps to 0x24; sym_branch; sym_steps
  stack_frame join (rb.sp - 64#64); sym_stack_free
  rw [hx1]; sep_rw [Entails.of_eq (ptsToU64_pair_eq selfPtr (BitVec.ofNat 64 newCap) newPtr)]
  sym_ret; sym_pack_post [newPtr]

/-- General `finish_grow`-polymorphic `AbiCallOk` for any `76`-byte `RawVecInner::grow_exact` atom. -/
theorem raw_vec_grow_exact_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (fgTarget : TargetRef) (atom : CodeAtom) (hok : RawVecGrowExactAtomOk fgTarget atom)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hfg_nonweak : pl.isUndefWeakTarget fgTarget = false := by rfl)
    (extraPre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop)
    (selfPtr oldPtr : BitVec 64) (oldCap newCap : Nat) (payloadIn : SepProp)
    (payloadOut : BitVec 64 → SepProp) (fgStackNeed : Nat)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hfg : AbiCallOk onExit (pl.resolveTarget fgTarget 0) ctx
      (rawVecSretFinishGrowSpec extraPre selfPtr oldPtr oldCap newCap payloadIn payloadOut fgStackNeed)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (rawVecGrowExactSpec extraPre selfPtr oldPtr oldCap newCap payloadIn payloadOut fgStackNeed) :=
  retag_single_fg_call_ok atom growExactCanonAtom fgTarget 0x1c _ _ hok.align_eq hok.bytes_eq
    hok.relocs_eq rfl hfg_nonweak hven hcode hfg fun _ hven' hc' hf' =>
      raw_vec_grow_exact_canon_ok extraPre selfPtr oldPtr oldCap newCap payloadIn payloadOut
        fgStackNeed hven' hc' hf'

/-- Symbol-address wrapper for `raw_vec_grow_exact_atom_ok`. -/
theorem raw_vec_grow_exact_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (fgTarget : TargetRef) (atom : CodeAtom) {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr atom.id) (hok : RawVecGrowExactAtomOk fgTarget atom)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hfg_nonweak : pl.isUndefWeakTarget fgTarget = false := by rfl)
    (extraPre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop)
    (selfPtr oldPtr : BitVec 64) (oldCap newCap : Nat) (payloadIn : SepProp)
    (payloadOut : BitVec 64 → SepProp) (fgStackNeed : Nat) (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hfg : AbiCallOk onExit (pl.resolveTarget fgTarget 0) ctx
      (rawVecSretFinishGrowSpec extraPre selfPtr oldPtr oldCap newCap payloadIn payloadOut fgStackNeed)) :
    AbiCallOk onExit (pl.symAddr sym) ctx
      (rawVecGrowExactSpec extraPre selfPtr oldPtr oldCap newCap payloadIn payloadOut fgStackNeed) := by
  rw [hsym]; exact raw_vec_grow_exact_atom_ok fgTarget atom hok hven hfg_nonweak extraPre selfPtr
    oldPtr oldCap newCap payloadIn payloadOut fgStackNeed hcode hfg

/-- Pool-polymorphic `RawVecPoolOps` + `RustRawVecAt` specialization of `raw_vec_grow_exact_atom_ok`. -/
theorem raw_vec_grow_exact_pool_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (fgTarget : TargetRef) (atom : CodeAtom)
    (hok : RawVecGrowExactAtomOk fgTarget atom) (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hfg_nonweak : pl.isUndefWeakTarget fgTarget = false := by rfl)
    (extraPre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop)
    (L : RawVecLayout) (selfPtr oldPtr : BitVec 64) (oldCap newCap : Nat)
    (bs : List (BitVec 8)) (b : B) (fgStackNeed : Nat)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hfg : AbiCallOk onExit (pl.resolveTarget fgTarget 0) ctx
      (rawVecFinishGrowPoolSpec ops extraPre L selfPtr oldPtr oldCap newCap bs b fgStackNeed maxReq)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (rawVecGrowExactPoolSpec ops extraPre L selfPtr oldPtr oldCap newCap bs b fgStackNeed maxReq) := by
  have hbase := raw_vec_grow_exact_atom_ok fgTarget atom hok hven hfg_nonweak extraPre selfPtr oldPtr
    oldCap newCap _ _ fgStackNeed hcode
    (fg_attach_self_valid ops extraPre L selfPtr oldPtr oldCap newCap bs b fgStackNeed maxReq hfg)
  refine AbiCallOk.conseq
    (by dsimp only [rawVecGrowExactPoolSpec, rawVecGrowExactSpec]; exact Nat.le_refl _)
    (fun rb => ?_) (fun _ _ => ?_) hbase
  · dsimp only [rawVecGrowExactPoolSpec, rawVecGrowExactSpec]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hextra, hL, hnew1, hold_le, hmax, hreq62, hcan⟩ => ?_
    unfold RustRawVecAt
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun ⟨hs_nz, hs_al, hs_bnd⟩ => ?_
    refine pure_sepConj_intro_left ⟨hx0, hx1, hs_nz, hs_al, hs_bnd, hextra⟩ ?_
    refine Entails.trans (pure_sepConj_intro_left
      (And.intro hL (And.intro hnew1 (And.intro hold_le (And.intro hmax (And.intro hreq62 hcan))))) Entails.rfl) ?_
    sep_perm
  · dsimp only [rawVecGrowExactPoolSpec, rawVecGrowExactSpec]
    refine sepExists_elim fun newPtr => pure_sepConj_elim_left fun hret => ?_
    refine Entails.trans ?_ (sepExists_intro _ newPtr)
    refine pure_sepConj_intro_left hret ?_
    unfold RustRawVecAt; sep_perm

/-- Symbol-address wrapper for `raw_vec_grow_exact_pool_atom_ok`. -/
theorem raw_vec_grow_exact_pool_sym_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (fgTarget : TargetRef) (atom : CodeAtom) {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr atom.id) (hok : RawVecGrowExactAtomOk fgTarget atom)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hfg_nonweak : pl.isUndefWeakTarget fgTarget = false := by rfl)
    (extraPre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop)
    (L : RawVecLayout) (selfPtr oldPtr : BitVec 64) (oldCap newCap : Nat)
    (bs : List (BitVec 8)) (b : B) (fgStackNeed : Nat)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hfg : AbiCallOk onExit (pl.resolveTarget fgTarget 0) ctx
      (rawVecFinishGrowPoolSpec ops extraPre L selfPtr oldPtr oldCap newCap bs b fgStackNeed maxReq)) :
    AbiCallOk onExit (pl.symAddr sym) ctx
      (rawVecGrowExactPoolSpec ops extraPre L selfPtr oldPtr oldCap newCap bs b fgStackNeed maxReq) := by
  rw [hsym]; exact raw_vec_grow_exact_pool_atom_ok ops fgTarget atom hok hven hfg_nonweak
    extraPre L selfPtr oldPtr oldCap newCap bs b fgStackNeed maxReq hcode hfg

/-! ## 7. `RawVecInner::grow_amortized` (`108` B, All Three Variants) Proofs -/

private theorem raw_vec_grow_amortized_min4_canon_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (extraPre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop)
    (selfPtr oldPtr : BitVec 64) (oldCap len : Nat)
    (payloadIn : SepProp) (payloadOut : BitVec 64 → SepProp) (fgStackNeed : Nat)
    (hven : ∀ off, pl.veneerAt growAmortMin4CanonAtom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded growAmortMin4CanonAtom pl)
    (hfg : AbiCallOk onExit (pl.symAddr canonFgSym) ctx
      (rawVecSretFinishGrowSpec extraPre selfPtr oldPtr oldCap
        (rawVecGrowAmortizedCap 4 oldCap len) payloadIn payloadOut fgStackNeed)) :
    AbiCallOk onExit (pl.atomAddr growAmortMin4CanonAtom.id) ctx
      (rawVecGrowAmortizedSpec 4 extraPre selfPtr oldPtr oldCap len payloadIn payloadOut fgStackNeed) := by
  have hven1 := hven 0x3c
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [rawVecGrowAmortizedSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hs_nz, hs_al, hs_bnd, hnew_lt, hextra⟩ => ?_
  have hcap_eq := grow_amortized_cap_bv_eq (minCap := 4) (oldCap := oldCap) (len := len) (by decide) hnew_lt
  dsimp only [] at hcap_eq
  sym_stack_alloc 64; stack_frame split (rb.sp - 64#64) [8, 24, 16, 16]
  obtain ⟨hsret_nz, hsret_al, hsret_bnd⟩ := Pure.sp64_sret_props hsp hsp_bound
  sym_steps to 0x3c; rw [hx0, hx1, hcap_eq]
  have hpre_fg :
      selfPtr = selfPtr ∧
      BitVec.ofNat 64 (rawVecGrowAmortizedCap 4 oldCap len) = BitVec.ofNat 64 (rawVecGrowAmortizedCap 4 oldCap len) ∧
      (rb.sp - 64#64) + 8#64 ≠ 0#64 ∧ ((rb.sp - 64#64) + 8#64).toNat % 8 = 0 ∧
      ((rb.sp - 64#64) + 8#64).toNat + 24 ≤ 2 ^ 64 ∧
      selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      extraPre rb.x2 rb.x3 rb.x4 rb.x5 :=
    ⟨rfl, rfl, hsret_nz, hsret_al, hsret_bnd, hs_nz, hs_al, hs_bnd, hextra⟩
  sym_call hfg
  conv => arg 3; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun newPtr => Reaches.exists_left fun w2 => ?_
  sep_rw [Entails.of_eq (split_zero_u64_to_u32 ((rb.sp - 64#64) + 8#64))]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq selfPtr (BitVec.ofNat 64 oldCap) oldPtr).symm]
  sym_steps to 0x44; sym_branch; sym_steps
  stack_frame join (rb.sp - 64#64); sym_stack_free
  sep_rw [Entails.of_eq (ptsToU64_pair_eq selfPtr (BitVec.ofNat 64 (rawVecGrowAmortizedCap 4 oldCap len)) newPtr)]
  sym_ret; sym_pack_post [newPtr]

private theorem raw_vec_grow_amortized_min4_alt_canon_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (extraPre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop)
    (selfPtr oldPtr : BitVec 64) (oldCap len : Nat)
    (payloadIn : SepProp) (payloadOut : BitVec 64 → SepProp) (fgStackNeed : Nat)
    (hven : ∀ off, pl.veneerAt growAmortMin4AltCanonAtom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded growAmortMin4AltCanonAtom pl)
    (hfg : AbiCallOk onExit (pl.symAddr canonFgSym) ctx
      (rawVecSretFinishGrowSpec extraPre selfPtr oldPtr oldCap
        (rawVecGrowAmortizedCap 4 oldCap len) payloadIn payloadOut fgStackNeed)) :
    AbiCallOk onExit (pl.atomAddr growAmortMin4AltCanonAtom.id) ctx
      (rawVecGrowAmortizedSpec 4 extraPre selfPtr oldPtr oldCap len payloadIn payloadOut fgStackNeed) := by
  have hven1 := hven 0x3c
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [rawVecGrowAmortizedSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hs_nz, hs_al, hs_bnd, hnew_lt, hextra⟩ => ?_
  have hcap_eq := grow_amortized_cap_bv_eq (minCap := 4) (oldCap := oldCap) (len := len) (by decide) hnew_lt
  dsimp only [] at hcap_eq
  sym_stack_alloc 64; stack_frame split (rb.sp - 64#64) [8, 24, 16, 16]
  obtain ⟨hsret_nz, hsret_al, hsret_bnd⟩ := Pure.sp64_sret_props hsp hsp_bound
  sym_steps to 0x3c; rw [hx0, hx1, hcap_eq]
  have hpre_fg :
      selfPtr = selfPtr ∧
      BitVec.ofNat 64 (rawVecGrowAmortizedCap 4 oldCap len) = BitVec.ofNat 64 (rawVecGrowAmortizedCap 4 oldCap len) ∧
      (rb.sp - 64#64) + 8#64 ≠ 0#64 ∧ ((rb.sp - 64#64) + 8#64).toNat % 8 = 0 ∧
      ((rb.sp - 64#64) + 8#64).toNat + 24 ≤ 2 ^ 64 ∧
      selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      extraPre rb.x2 rb.x3 rb.x4 rb.x5 :=
    ⟨rfl, rfl, hsret_nz, hsret_al, hsret_bnd, hs_nz, hs_al, hs_bnd, hextra⟩
  sym_call hfg
  conv => arg 3; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun newPtr => Reaches.exists_left fun w2 => ?_
  sep_rw [Entails.of_eq (split_zero_u64_to_u32 ((rb.sp - 64#64) + 8#64))]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq selfPtr (BitVec.ofNat 64 oldCap) oldPtr).symm]
  sym_steps to 0x44; sym_branch; sym_steps
  stack_frame join (rb.sp - 64#64); sym_stack_free
  sep_rw [Entails.of_eq (ptsToU64_pair_eq selfPtr (BitVec.ofNat 64 (rawVecGrowAmortizedCap 4 oldCap len)) newPtr)]
  sym_ret; sym_pack_post [newPtr]

private theorem raw_vec_grow_amortized_min8_canon_ok {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (extraPre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop)
    (selfPtr oldPtr : BitVec 64) (oldCap len : Nat)
    (payloadIn : SepProp) (payloadOut : BitVec 64 → SepProp) (fgStackNeed : Nat)
    (hven : ∀ off, pl.veneerAt growAmortMin8CanonAtom.id off = none)
    (hcode : ctx ⊢ CodeAtomLoaded growAmortMin8CanonAtom pl)
    (hfg : AbiCallOk onExit (pl.symAddr canonFgSym) ctx
      (rawVecSretFinishGrowSpec extraPre selfPtr oldPtr oldCap
        (rawVecGrowAmortizedCap 8 oldCap len) payloadIn payloadOut fgStackNeed)) :
    AbiCallOk onExit (pl.atomAddr growAmortMin8CanonAtom.id) ctx
      (rawVecGrowAmortizedSpec 8 extraPre selfPtr oldPtr oldCap len payloadIn payloadOut fgStackNeed) := by
  have hven1 := hven 0x3c
  apply AbiCallOk.of_exact_stack; intro rb hsp; dsimp only [rawVecGrowAmortizedSpec]
  refine reaches_pure_4th fun ⟨hx0, hx1, hs_nz, hs_al, hs_bnd, hnew_lt, hextra⟩ => ?_
  have hcap_eq := grow_amortized_cap_bv_eq (minCap := 8) (oldCap := oldCap) (len := len) (by decide) hnew_lt
  dsimp only [] at hcap_eq
  sym_stack_alloc 64; stack_frame split (rb.sp - 64#64) [8, 24, 16, 16]
  obtain ⟨hsret_nz, hsret_al, hsret_bnd⟩ := Pure.sp64_sret_props hsp hsp_bound
  sym_steps to 0x3c; rw [hx0, hx1, hcap_eq]
  have hpre_fg :
      selfPtr = selfPtr ∧
      BitVec.ofNat 64 (rawVecGrowAmortizedCap 8 oldCap len) = BitVec.ofNat 64 (rawVecGrowAmortizedCap 8 oldCap len) ∧
      (rb.sp - 64#64) + 8#64 ≠ 0#64 ∧ ((rb.sp - 64#64) + 8#64).toNat % 8 = 0 ∧
      ((rb.sp - 64#64) + 8#64).toNat + 24 ≤ 2 ^ 64 ∧
      selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 16 ≤ 2 ^ 64 ∧
      extraPre rb.x2 rb.x3 rb.x4 rb.x5 :=
    ⟨rfl, rfl, hsret_nz, hsret_al, hsret_bnd, hs_nz, hs_al, hs_bnd, hextra⟩
  sym_call hfg
  conv => arg 3; simp only [sepExists_sepConj_left, sepExists_sepConj_right]
  refine Reaches.exists_left fun newPtr => Reaches.exists_left fun w2 => ?_
  sep_rw [Entails.of_eq (split_zero_u64_to_u32 ((rb.sp - 64#64) + 8#64))]
  sep_rw [Entails.of_eq (ptsToU64_pair_eq selfPtr (BitVec.ofNat 64 oldCap) oldPtr).symm]
  sym_steps to 0x44; sym_branch; sym_steps
  stack_frame join (rb.sp - 64#64); sym_stack_free
  sep_rw [Entails.of_eq (ptsToU64_pair_eq selfPtr (BitVec.ofNat 64 (rawVecGrowAmortizedCap 8 oldCap len)) newPtr)]
  sym_ret; sym_pack_post [newPtr]

/-- General `finish_grow`-polymorphic `AbiCallOk` for the `108`-byte `minCap = 4` (standard schedule)
    `RawVecInner::grow_amortized` atom. -/
theorem raw_vec_grow_amortized_min4_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (fgTarget : TargetRef) (atom : CodeAtom) (hok : RawVecGrowAmortizedMin4AtomOk fgTarget atom)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hfg_nonweak : pl.isUndefWeakTarget fgTarget = false := by rfl)
    (extraPre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop)
    (selfPtr oldPtr : BitVec 64) (oldCap len : Nat) (payloadIn : SepProp)
    (payloadOut : BitVec 64 → SepProp) (fgStackNeed : Nat) (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hfg : AbiCallOk onExit (pl.resolveTarget fgTarget 0) ctx
      (rawVecSretFinishGrowSpec extraPre selfPtr oldPtr oldCap
        (rawVecGrowAmortizedCap 4 oldCap len) payloadIn payloadOut fgStackNeed)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (rawVecGrowAmortizedSpec 4 extraPre selfPtr oldPtr oldCap len payloadIn payloadOut fgStackNeed) :=
  retag_single_fg_call_ok atom growAmortMin4CanonAtom fgTarget 0x3c _ _ hok.align_eq hok.bytes_eq
    hok.relocs_eq rfl hfg_nonweak hven hcode hfg fun _ hven' hc' hf' =>
      raw_vec_grow_amortized_min4_canon_ok extraPre selfPtr oldPtr oldCap len payloadIn payloadOut
        fgStackNeed hven' hc' hf'

/-- Symbol-address wrapper for `raw_vec_grow_amortized_min4_atom_ok`. -/
theorem raw_vec_grow_amortized_min4_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (fgTarget : TargetRef) (atom : CodeAtom) {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr atom.id) (hok : RawVecGrowAmortizedMin4AtomOk fgTarget atom)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hfg_nonweak : pl.isUndefWeakTarget fgTarget = false := by rfl)
    (extraPre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop)
    (selfPtr oldPtr : BitVec 64) (oldCap len : Nat) (payloadIn : SepProp)
    (payloadOut : BitVec 64 → SepProp) (fgStackNeed : Nat) (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hfg : AbiCallOk onExit (pl.resolveTarget fgTarget 0) ctx
      (rawVecSretFinishGrowSpec extraPre selfPtr oldPtr oldCap
        (rawVecGrowAmortizedCap 4 oldCap len) payloadIn payloadOut fgStackNeed)) :
    AbiCallOk onExit (pl.symAddr sym) ctx
      (rawVecGrowAmortizedSpec 4 extraPre selfPtr oldPtr oldCap len payloadIn payloadOut fgStackNeed) := by
  rw [hsym]; exact raw_vec_grow_amortized_min4_atom_ok fgTarget atom hok hven hfg_nonweak extraPre
    selfPtr oldPtr oldCap len payloadIn payloadOut fgStackNeed hcode hfg

/-- General `finish_grow`-polymorphic `AbiCallOk` for the `108`-byte `minCap = 4` (alternate schedule)
    `RawVecInner::grow_amortized` atom. -/
theorem raw_vec_grow_amortized_min4_alt_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (fgTarget : TargetRef) (atom : CodeAtom) (hok : RawVecGrowAmortizedMin4AltAtomOk fgTarget atom)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hfg_nonweak : pl.isUndefWeakTarget fgTarget = false := by rfl)
    (extraPre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop)
    (selfPtr oldPtr : BitVec 64) (oldCap len : Nat) (payloadIn : SepProp)
    (payloadOut : BitVec 64 → SepProp) (fgStackNeed : Nat) (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hfg : AbiCallOk onExit (pl.resolveTarget fgTarget 0) ctx
      (rawVecSretFinishGrowSpec extraPre selfPtr oldPtr oldCap
        (rawVecGrowAmortizedCap 4 oldCap len) payloadIn payloadOut fgStackNeed)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (rawVecGrowAmortizedSpec 4 extraPre selfPtr oldPtr oldCap len payloadIn payloadOut fgStackNeed) :=
  retag_single_fg_call_ok atom growAmortMin4AltCanonAtom fgTarget 0x3c _ _ hok.align_eq hok.bytes_eq
    hok.relocs_eq rfl hfg_nonweak hven hcode hfg fun _ hven' hc' hf' =>
      raw_vec_grow_amortized_min4_alt_canon_ok extraPre selfPtr oldPtr oldCap len payloadIn
        payloadOut fgStackNeed hven' hc' hf'

/-- Symbol-address wrapper for `raw_vec_grow_amortized_min4_alt_atom_ok`. -/
theorem raw_vec_grow_amortized_min4_alt_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (fgTarget : TargetRef) (atom : CodeAtom) {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr atom.id) (hok : RawVecGrowAmortizedMin4AltAtomOk fgTarget atom)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hfg_nonweak : pl.isUndefWeakTarget fgTarget = false := by rfl)
    (extraPre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop)
    (selfPtr oldPtr : BitVec 64) (oldCap len : Nat) (payloadIn : SepProp)
    (payloadOut : BitVec 64 → SepProp) (fgStackNeed : Nat) (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hfg : AbiCallOk onExit (pl.resolveTarget fgTarget 0) ctx
      (rawVecSretFinishGrowSpec extraPre selfPtr oldPtr oldCap
        (rawVecGrowAmortizedCap 4 oldCap len) payloadIn payloadOut fgStackNeed)) :
    AbiCallOk onExit (pl.symAddr sym) ctx
      (rawVecGrowAmortizedSpec 4 extraPre selfPtr oldPtr oldCap len payloadIn payloadOut fgStackNeed) := by
  rw [hsym]; exact raw_vec_grow_amortized_min4_alt_atom_ok fgTarget atom hok hven hfg_nonweak
    extraPre selfPtr oldPtr oldCap len payloadIn payloadOut fgStackNeed hcode hfg

/-- General `finish_grow`-polymorphic `AbiCallOk` for the `108`-byte `minCap = 8`
    `RawVecInner::grow_amortized` atom. -/
theorem raw_vec_grow_amortized_min8_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    (fgTarget : TargetRef) (atom : CodeAtom) (hok : RawVecGrowAmortizedMin8AtomOk fgTarget atom)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hfg_nonweak : pl.isUndefWeakTarget fgTarget = false := by rfl)
    (extraPre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop)
    (selfPtr oldPtr : BitVec 64) (oldCap len : Nat) (payloadIn : SepProp)
    (payloadOut : BitVec 64 → SepProp) (fgStackNeed : Nat) (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hfg : AbiCallOk onExit (pl.resolveTarget fgTarget 0) ctx
      (rawVecSretFinishGrowSpec extraPre selfPtr oldPtr oldCap
        (rawVecGrowAmortizedCap 8 oldCap len) payloadIn payloadOut fgStackNeed)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (rawVecGrowAmortizedSpec 8 extraPre selfPtr oldPtr oldCap len payloadIn payloadOut fgStackNeed) :=
  retag_single_fg_call_ok atom growAmortMin8CanonAtom fgTarget 0x3c _ _ hok.align_eq hok.bytes_eq
    hok.relocs_eq rfl hfg_nonweak hven hcode hfg fun _ hven' hc' hf' =>
      raw_vec_grow_amortized_min8_canon_ok extraPre selfPtr oldPtr oldCap len payloadIn payloadOut
        fgStackNeed hven' hc' hf'

/-- Symbol-address wrapper for `raw_vec_grow_amortized_min8_atom_ok`. -/
theorem raw_vec_grow_amortized_min8_sym_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] (fgTarget : TargetRef) (atom : CodeAtom) {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr atom.id) (hok : RawVecGrowAmortizedMin8AtomOk fgTarget atom)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hfg_nonweak : pl.isUndefWeakTarget fgTarget = false := by rfl)
    (extraPre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop)
    (selfPtr oldPtr : BitVec 64) (oldCap len : Nat) (payloadIn : SepProp)
    (payloadOut : BitVec 64 → SepProp) (fgStackNeed : Nat) (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hfg : AbiCallOk onExit (pl.resolveTarget fgTarget 0) ctx
      (rawVecSretFinishGrowSpec extraPre selfPtr oldPtr oldCap
        (rawVecGrowAmortizedCap 8 oldCap len) payloadIn payloadOut fgStackNeed)) :
    AbiCallOk onExit (pl.symAddr sym) ctx
      (rawVecGrowAmortizedSpec 8 extraPre selfPtr oldPtr oldCap len payloadIn payloadOut fgStackNeed) := by
  rw [hsym]; exact raw_vec_grow_amortized_min8_atom_ok fgTarget atom hok hven hfg_nonweak extraPre
    selfPtr oldPtr oldCap len payloadIn payloadOut fgStackNeed hcode hfg

/-! ## 8. Pool-Polymorphic `grow_amortized` Corollaries -/

private theorem lift_grow_amortized_pool {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} {entry : BitVec 64}
    (ops : RawVecPoolOps B onExit pl) (minCap : Nat)
    (extraPre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop)
    (L : RawVecLayout) (selfPtr oldPtr : BitVec 64) (oldCap len : Nat)
    (bs : List (BitVec 8)) (b : B) (fgStackNeed maxReq : Nat)
    (h : AbiCallOk onExit entry ctx
      (rawVecGrowAmortizedSpec minCap extraPre selfPtr oldPtr oldCap len
        (⌜L.Valid ∧ 1 ≤ rawVecGrowAmortizedCap minCap oldCap len ∧
            oldCap ≤ rawVecGrowAmortizedCap minCap oldCap len ∧
            L.elemSize * rawVecGrowAmortizedCap minCap oldCap len ≤ maxReq ∧
            L.elemSize * rawVecGrowAmortizedCap minCap oldCap len ≤ 2 ^ 62 ∧
            ops.CanGrow b L.elemAlign L.elemSize oldCap (rawVecGrowAmortizedCap minCap oldCap len)⌝ ∗
          RustVecBufOwn ops.Block L.elemSize oldCap oldPtr bs maxReq ∗ ops.Heap b)
        (fun newPtr =>
          ⌜selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗
          RustVecBufOwn ops.Block L.elemSize (rawVecGrowAmortizedCap minCap oldCap len) newPtr bs maxReq ∗
          ops.Heap (ops.afterGrow b L.elemSize oldCap (rawVecGrowAmortizedCap minCap oldCap len)))
        fgStackNeed)) :
    AbiCallOk onExit entry ctx
      (rawVecGrowAmortizedPoolSpec ops minCap extraPre L selfPtr oldPtr oldCap len bs b fgStackNeed maxReq) := by
  refine AbiCallOk.conseq
    (by dsimp only [rawVecGrowAmortizedPoolSpec, rawVecGrowAmortizedSpec]; exact Nat.le_refl _)
    (fun rb => ?_) (fun _ _ => ?_) h
  · dsimp only [rawVecGrowAmortizedPoolSpec, rawVecGrowAmortizedSpec]
    refine pure_sepConj_elim_left fun ⟨hx0, hx1, hextra, hL, hmin1, hmax, hreq62, hcan⟩ => ?_
    unfold RustRawVecAt
    refine Entails.trans (by sep_perm : _ ⊢
      ⌜selfPtr ≠ 0#64 ∧ selfPtr.toNat % 8 = 0 ∧ selfPtr.toNat + 16 ≤ 2 ^ 64⌝ ∗ _) ?_
    refine pure_sepConj_elim_left fun ⟨hs_nz, hs_al, hs_bnd⟩ => ?_
    have hnew_lt64 : rawVecGrowAmortizedCap minCap oldCap len < 2 ^ 64 := by
      have := Nat.le_mul_of_pos_left (rawVecGrowAmortizedCap minCap oldCap len) hL.1; omega
    refine pure_sepConj_intro_left ⟨hx0, hx1, hs_nz, hs_al, hs_bnd, hnew_lt64, hextra⟩ ?_
    refine Entails.trans (pure_sepConj_intro_left
      (And.intro hL (And.intro (rawVecGrowAmortizedCap_pos hmin1 oldCap len)
        (And.intro (rawVecGrowAmortizedCap_ge_old minCap oldCap len)
          (And.intro hmax (And.intro hreq62 hcan))))) Entails.rfl) ?_
    sep_perm
  · dsimp only [rawVecGrowAmortizedPoolSpec, rawVecGrowAmortizedSpec]
    refine sepExists_elim fun newPtr => pure_sepConj_elim_left fun hret => ?_
    refine Entails.trans ?_ (sepExists_intro _ newPtr)
    refine pure_sepConj_intro_left hret ?_
    unfold RustRawVecAt; sep_perm

/-- Pool-polymorphic `RawVecPoolOps` + `RustRawVecAt` specialization for the `minCap = 4`
    (standard schedule) `RawVecInner::grow_amortized` atom. -/
theorem raw_vec_grow_amortized_min4_pool_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (fgTarget : TargetRef) (atom : CodeAtom)
    (hok : RawVecGrowAmortizedMin4AtomOk fgTarget atom) (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hfg_nonweak : pl.isUndefWeakTarget fgTarget = false := by rfl)
    (extraPre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop)
    (L : RawVecLayout) (selfPtr oldPtr : BitVec 64) (oldCap len : Nat)
    (bs : List (BitVec 8)) (b : B) (fgStackNeed : Nat)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hfg : AbiCallOk onExit (pl.resolveTarget fgTarget 0) ctx
      (rawVecFinishGrowPoolSpec ops extraPre L selfPtr oldPtr oldCap
        (rawVecGrowAmortizedCap 4 oldCap len) bs b fgStackNeed maxReq)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (rawVecGrowAmortizedPoolSpec ops 4 extraPre L selfPtr oldPtr oldCap len bs b fgStackNeed maxReq) :=
  lift_grow_amortized_pool ops 4 extraPre L selfPtr oldPtr oldCap len bs b fgStackNeed maxReq
    (raw_vec_grow_amortized_min4_atom_ok fgTarget atom hok hven hfg_nonweak extraPre selfPtr oldPtr
      oldCap len _ _ fgStackNeed hcode
      (fg_attach_self_valid ops extraPre L selfPtr oldPtr oldCap _ bs b fgStackNeed maxReq hfg))

/-- Symbol-address wrapper for `raw_vec_grow_amortized_min4_pool_atom_ok`. -/
theorem raw_vec_grow_amortized_min4_pool_sym_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (fgTarget : TargetRef) (atom : CodeAtom) {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr atom.id) (hok : RawVecGrowAmortizedMin4AtomOk fgTarget atom)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hfg_nonweak : pl.isUndefWeakTarget fgTarget = false := by rfl)
    (extraPre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop)
    (L : RawVecLayout) (selfPtr oldPtr : BitVec 64) (oldCap len : Nat) (bs : List (BitVec 8))
    (b : B) (fgStackNeed : Nat) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hfg : AbiCallOk onExit (pl.resolveTarget fgTarget 0) ctx
      (rawVecFinishGrowPoolSpec ops extraPre L selfPtr oldPtr oldCap
        (rawVecGrowAmortizedCap 4 oldCap len) bs b fgStackNeed maxReq)) :
    AbiCallOk onExit (pl.symAddr sym) ctx
      (rawVecGrowAmortizedPoolSpec ops 4 extraPre L selfPtr oldPtr oldCap len bs b fgStackNeed maxReq) := by
  rw [hsym]; exact raw_vec_grow_amortized_min4_pool_atom_ok ops fgTarget atom hok hven hfg_nonweak
    extraPre L selfPtr oldPtr oldCap len bs b fgStackNeed maxReq hcode hfg

/-- Pool-polymorphic `RawVecPoolOps` + `RustRawVecAt` specialization for the `minCap = 4`
    (alternate schedule) `RawVecInner::grow_amortized` atom. -/
theorem raw_vec_grow_amortized_min4_alt_pool_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (fgTarget : TargetRef) (atom : CodeAtom)
    (hok : RawVecGrowAmortizedMin4AltAtomOk fgTarget atom) (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hfg_nonweak : pl.isUndefWeakTarget fgTarget = false := by rfl)
    (extraPre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop)
    (L : RawVecLayout) (selfPtr oldPtr : BitVec 64) (oldCap len : Nat) (bs : List (BitVec 8))
    (b : B) (fgStackNeed : Nat) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hfg : AbiCallOk onExit (pl.resolveTarget fgTarget 0) ctx
      (rawVecFinishGrowPoolSpec ops extraPre L selfPtr oldPtr oldCap
        (rawVecGrowAmortizedCap 4 oldCap len) bs b fgStackNeed maxReq)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (rawVecGrowAmortizedPoolSpec ops 4 extraPre L selfPtr oldPtr oldCap len bs b fgStackNeed maxReq) :=
  lift_grow_amortized_pool ops 4 extraPre L selfPtr oldPtr oldCap len bs b fgStackNeed maxReq
    (raw_vec_grow_amortized_min4_alt_atom_ok fgTarget atom hok hven hfg_nonweak extraPre selfPtr oldPtr
      oldCap len _ _ fgStackNeed hcode
      (fg_attach_self_valid ops extraPre L selfPtr oldPtr oldCap _ bs b fgStackNeed maxReq hfg))

/-- Symbol-address wrapper for `raw_vec_grow_amortized_min4_alt_pool_atom_ok`. -/
theorem raw_vec_grow_amortized_min4_alt_pool_sym_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (fgTarget : TargetRef) (atom : CodeAtom) {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr atom.id) (hok : RawVecGrowAmortizedMin4AltAtomOk fgTarget atom)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hfg_nonweak : pl.isUndefWeakTarget fgTarget = false := by rfl)
    (extraPre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop)
    (L : RawVecLayout) (selfPtr oldPtr : BitVec 64) (oldCap len : Nat) (bs : List (BitVec 8))
    (b : B) (fgStackNeed : Nat) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hfg : AbiCallOk onExit (pl.resolveTarget fgTarget 0) ctx
      (rawVecFinishGrowPoolSpec ops extraPre L selfPtr oldPtr oldCap
        (rawVecGrowAmortizedCap 4 oldCap len) bs b fgStackNeed maxReq)) :
    AbiCallOk onExit (pl.symAddr sym) ctx
      (rawVecGrowAmortizedPoolSpec ops 4 extraPre L selfPtr oldPtr oldCap len bs b fgStackNeed maxReq) := by
  rw [hsym]; exact raw_vec_grow_amortized_min4_alt_pool_atom_ok ops fgTarget atom hok hven hfg_nonweak
    extraPre L selfPtr oldPtr oldCap len bs b fgStackNeed maxReq hcode hfg

/-- Pool-polymorphic `RawVecPoolOps` + `RustRawVecAt` specialization for the `minCap = 8`
    `RawVecInner::grow_amortized` atom. -/
theorem raw_vec_grow_amortized_min8_pool_atom_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (fgTarget : TargetRef) (atom : CodeAtom)
    (hok : RawVecGrowAmortizedMin8AtomOk fgTarget atom) (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hfg_nonweak : pl.isUndefWeakTarget fgTarget = false := by rfl)
    (extraPre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop)
    (L : RawVecLayout) (selfPtr oldPtr : BitVec 64) (oldCap len : Nat) (bs : List (BitVec 8))
    (b : B) (fgStackNeed : Nat) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hfg : AbiCallOk onExit (pl.resolveTarget fgTarget 0) ctx
      (rawVecFinishGrowPoolSpec ops extraPre L selfPtr oldPtr oldCap
        (rawVecGrowAmortizedCap 8 oldCap len) bs b fgStackNeed maxReq)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (rawVecGrowAmortizedPoolSpec ops 8 extraPre L selfPtr oldPtr oldCap len bs b fgStackNeed maxReq) :=
  lift_grow_amortized_pool ops 8 extraPre L selfPtr oldPtr oldCap len bs b fgStackNeed maxReq
    (raw_vec_grow_amortized_min8_atom_ok fgTarget atom hok hven hfg_nonweak extraPre selfPtr oldPtr
      oldCap len _ _ fgStackNeed hcode
      (fg_attach_self_valid ops extraPre L selfPtr oldPtr oldCap _ bs b fgStackNeed maxReq hfg))

/-- Symbol-address wrapper for `raw_vec_grow_amortized_min8_pool_atom_ok`. -/
theorem raw_vec_grow_amortized_min8_pool_sym_ok {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {ctx : SepProp} [SepPersistent ctx]
    (ops : RawVecPoolOps B onExit pl) (fgTarget : TargetRef) (atom : CodeAtom) {sym : String}
    (hsym : pl.symAddr sym = pl.atomAddr atom.id) (hok : RawVecGrowAmortizedMin8AtomOk fgTarget atom)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (hfg_nonweak : pl.isUndefWeakTarget fgTarget = false := by rfl)
    (extraPre : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Prop)
    (L : RawVecLayout) (selfPtr oldPtr : BitVec 64) (oldCap len : Nat) (bs : List (BitVec 8))
    (b : B) (fgStackNeed : Nat) (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hfg : AbiCallOk onExit (pl.resolveTarget fgTarget 0) ctx
      (rawVecFinishGrowPoolSpec ops extraPre L selfPtr oldPtr oldCap
        (rawVecGrowAmortizedCap 8 oldCap len) bs b fgStackNeed maxReq)) :
    AbiCallOk onExit (pl.symAddr sym) ctx
      (rawVecGrowAmortizedPoolSpec ops 8 extraPre L selfPtr oldPtr oldCap len bs b fgStackNeed maxReq) := by
  rw [hsym]; exact raw_vec_grow_amortized_min8_pool_atom_ok ops fgTarget atom hok hven hfg_nonweak
    extraPre L selfPtr oldPtr oldCap len bs b fgStackNeed maxReq hcode hfg

end VerifiedLibraries.RustStd

end
