/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.RustStd.Proofs.Pure.Utf8LossyPure
public import VerifiedLibraries.RustStd.Proofs.Str.StringRep
public import VerifiedLibraries.RustStd.Proofs.Str.Utf8Chunks
public import VerifiedLibraries.RustStd.Proofs.Alloc.RawVecOwn
public import VerifiedLibraries.RustStd.Proofs.Alloc.DoReservePool
public import VerifiedLibraries.RustStd.Proofs.Alloc.RawVecGrowOne

/-!
# Canonical `alloc::string::String::from_utf8_lossy` Template (`VerifiedLibraries.RustStd.Proofs.Str.FromUtf8Lossy`)

Reusable placement-generic, byte-matched verification of the 560-byte (`140`-instruction,
`13` `.call26` relocations, zero `.rodata` relocations) AArch64 body emitted by `rustc` for
`_RNvMNtCshlmZ2E5RoO1_5alloc6stringNtB2_6String15from_utf8_lossy`.

Provides:
- Zero-allocation `Cow::Borrowed` contracts `fromUtf8LossyValidSpec` (valid UTF-8) and
  `fromUtf8LossyAsciiSpec` (zero-table pure ASCII), requiring only `Utf8Chunks::next` (`stackNeed := 176`).
- Full pool-polymorphic contract `fromUtf8LossySpec` covering BOTH `Cow::Borrowed` (valid UTF-8,
  zero allocations) and `Cow::Owned` (invalid UTF-8: allocates `String`, pushes valid slices and
  UTF-8 replacement bytes `[0xef, 0xbf, 0xbd]` via `Utf8Chunks::next`, `do_reserve_and_handle`,
  and `memcpy`, returning `RustCowStrAt` with `Pure.fromUtf8LossyBytes bs` and `Pure.ValidUtf8`).
- Deterministic capacity/budget evolution (`lossyLoopFinalState`, `lossyLoopCanRun`,
  `fromUtf8LossyFinalState`, `fromUtf8LossyCanRun`) plus capacity bound (`≤ Nat.max (6 * bs.length) 8`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Obj Arm64.Process AtomSep AtomSep.Pure AtomSep.ObjLink
open VerifiedLibraries.MuslRust

/-! ## 1. Canonical Instruction Words, Relocations & Atom Predicate -/

/-- Canonical symbol name of `alloc::string::String::from_utf8_lossy`. -/
abbrev fromUtf8LossySym : String :=
  "_RNvMNtCshlmZ2E5RoO1_5alloc6stringNtB2_6String15from_utf8_lossy"

/-- Canonical 140-word `String::from_utf8_lossy` template with all 13 `BL` slots zeroed to `0x94000000`. -/
@[expose] def fromUtf8LossyTemplateWords : List (BitVec 32) :=
  [ 0xd102c3ff#32, 0xa9067bfd#32, 0xf9003bf9#32, 0xa9085ff8#32, 0xa90957f6#32, 0xa90a4ff4#32,
    0x910183fd#32, 0xaa0803f3#32, 0xa90087e0#32, 0xd10083a8#32, 0x910023e0#32, 0xaa0103f6#32,
    0x94000000#32, 0xf85e03b5#32, 0xb4000ab5#32, 0xf85f83a8#32, 0xf85e83b4#32, 0xb4000a88#32,
    0xb4000bb6#32, 0x94000000#32, 0xaa1603e0#32, 0x52800021#32, 0x94000000#32, 0xb4000d20#32,
    0xaa0003f7#32, 0xeb16029f#32, 0xa90183f6#32, 0xf90017ff#32, 0x54000b08#32, 0xaa1f03f8#32,
    0xaa1f03e8#32, 0xb40000d4#32, 0x8b1802e0#32, 0xaa1503e1#32, 0xaa1403e2#32, 0x94000000#32,
    0xaa1803e8#32, 0x8b140101#32, 0xcb0102c8#32, 0xf90017e1#32, 0xf100091f#32, 0x54000a49#32,
    0x8b0102e8#32, 0x528017b7#32, 0x5297fdf8#32, 0x39000917#32, 0x91000c34#32, 0x79000118#32,
    0xa940a7e8#32, 0xa902a3f4#32, 0xf9001fe9#32, 0xd10083a8#32, 0x9100c3e0#32, 0x94000000#32,
    0xf85e03b5#32, 0xb40004f5#32, 0xf9400fe8#32, 0xf85e83b6#32, 0xf85f83b9#32, 0xcb140108#32,
    0xeb0802df#32, 0x540002a8#32, 0xb40000d6#32, 0xf94013e8#32, 0xaa1503e1#32, 0xaa1603e2#32,
    0x8b140100#32, 0x94000000#32, 0x8b160294#32, 0xf90017f4#32, 0xb4fffdb9#32, 0xf9400fe8#32,
    0xcb140108#32, 0xf100091f#32, 0x540001c9#32, 0xf94013e8#32, 0x8b140108#32, 0x91000e94#32,
    0x79000118#32, 0x39000917#32, 0xf90017f4#32, 0x17ffffe2#32, 0x910063e0#32, 0xaa1403e1#32,
    0xaa1603e2#32, 0x94000000#32, 0xf94017f4#32, 0x17ffffe8#32, 0x910063e0#32, 0xaa1403e1#32,
    0x52800062#32, 0x94000000#32, 0xf94017f4#32, 0x17ffffee#32, 0x3cc183e0#32, 0xf94017e8#32,
    0x3d800260#32, 0xf9000a68#32, 0x14000006#32, 0xaa1f03f4#32, 0x52800035#32, 0x92800008#32,
    0xa900d275#32, 0xf9000268#32, 0xa94a4ff4#32, 0xf9403bf9#32, 0xa94957f6#32, 0xa9485ff8#32,
    0xa9467bfd#32, 0x9102c3ff#32, 0xd65f03c0#32, 0x52800037#32, 0xeb16029f#32, 0xa901dff6#32,
    0xf90017ff#32, 0x54fff549#32, 0x910063e0#32, 0xaa1f03e1#32, 0xaa1403e2#32, 0x94000000#32,
    0xa94263f7#32, 0xf9400ff6#32, 0x17ffffa6#32, 0x910063e0#32, 0x52800062#32, 0x94000000#32,
    0xa94207f7#32, 0x17ffffab#32, 0x52800020#32, 0xaa1603e1#32, 0x94000000#32, 0x14000001#32,
    0xf9400fe1#32, 0xaa0003f3#32, 0xb4000081#32, 0xf94013e0#32, 0x52800022#32, 0x94000000#32,
    0xaa1303e0#32, 0x94000000#32 ]

/-- Byte encoding of `fromUtf8LossyTemplateWords` (`560` bytes). -/
@[expose] def fromUtf8LossyTemplateBytes : List (BitVec 8) :=
  [ 0xff#8, 0xc3#8, 0x02#8, 0xd1#8, 0xfd#8, 0x7b#8, 0x06#8, 0xa9#8, 0xf9#8, 0x3b#8, 0x00#8, 0xf9#8, 0xf8#8, 0x5f#8, 0x08#8, 0xa9#8,
    0xf6#8, 0x57#8, 0x09#8, 0xa9#8, 0xf4#8, 0x4f#8, 0x0a#8, 0xa9#8, 0xfd#8, 0x83#8, 0x01#8, 0x91#8, 0xf3#8, 0x03#8, 0x08#8, 0xaa#8,
    0xe0#8, 0x87#8, 0x00#8, 0xa9#8, 0xa8#8, 0x83#8, 0x00#8, 0xd1#8, 0xe0#8, 0x23#8, 0x00#8, 0x91#8, 0xf6#8, 0x03#8, 0x01#8, 0xaa#8,
    0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xb5#8, 0x03#8, 0x5e#8, 0xf8#8, 0xb5#8, 0x0a#8, 0x00#8, 0xb4#8, 0xa8#8, 0x83#8, 0x5f#8, 0xf8#8,
    0xb4#8, 0x83#8, 0x5e#8, 0xf8#8, 0x88#8, 0x0a#8, 0x00#8, 0xb4#8, 0xb6#8, 0x0b#8, 0x00#8, 0xb4#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe0#8, 0x03#8, 0x16#8, 0xaa#8, 0x21#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x20#8, 0x0d#8, 0x00#8, 0xb4#8,
    0xf7#8, 0x03#8, 0x00#8, 0xaa#8, 0x9f#8, 0x02#8, 0x16#8, 0xeb#8, 0xf6#8, 0x83#8, 0x01#8, 0xa9#8, 0xff#8, 0x17#8, 0x00#8, 0xf9#8,
    0x08#8, 0x0b#8, 0x00#8, 0x54#8, 0xf8#8, 0x03#8, 0x1f#8, 0xaa#8, 0xe8#8, 0x03#8, 0x1f#8, 0xaa#8, 0xd4#8, 0x00#8, 0x00#8, 0xb4#8,
    0xe0#8, 0x02#8, 0x18#8, 0x8b#8, 0xe1#8, 0x03#8, 0x15#8, 0xaa#8, 0xe2#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xe8#8, 0x03#8, 0x18#8, 0xaa#8, 0x01#8, 0x01#8, 0x14#8, 0x8b#8, 0xc8#8, 0x02#8, 0x01#8, 0xcb#8, 0xe1#8, 0x17#8, 0x00#8, 0xf9#8,
    0x1f#8, 0x09#8, 0x00#8, 0xf1#8, 0x49#8, 0x0a#8, 0x00#8, 0x54#8, 0xe8#8, 0x02#8, 0x01#8, 0x8b#8, 0xb7#8, 0x17#8, 0x80#8, 0x52#8,
    0xf8#8, 0xfd#8, 0x97#8, 0x52#8, 0x17#8, 0x09#8, 0x00#8, 0x39#8, 0x34#8, 0x0c#8, 0x00#8, 0x91#8, 0x18#8, 0x01#8, 0x00#8, 0x79#8,
    0xe8#8, 0xa7#8, 0x40#8, 0xa9#8, 0xf4#8, 0xa3#8, 0x02#8, 0xa9#8, 0xe9#8, 0x1f#8, 0x00#8, 0xf9#8, 0xa8#8, 0x83#8, 0x00#8, 0xd1#8,
    0xe0#8, 0xc3#8, 0x00#8, 0x91#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xb5#8, 0x03#8, 0x5e#8, 0xf8#8, 0xf5#8, 0x04#8, 0x00#8, 0xb4#8,
    0xe8#8, 0x0f#8, 0x40#8, 0xf9#8, 0xb6#8, 0x83#8, 0x5e#8, 0xf8#8, 0xb9#8, 0x83#8, 0x5f#8, 0xf8#8, 0x08#8, 0x01#8, 0x14#8, 0xcb#8,
    0xdf#8, 0x02#8, 0x08#8, 0xeb#8, 0xa8#8, 0x02#8, 0x00#8, 0x54#8, 0xd6#8, 0x00#8, 0x00#8, 0xb4#8, 0xe8#8, 0x13#8, 0x40#8, 0xf9#8,
    0xe1#8, 0x03#8, 0x15#8, 0xaa#8, 0xe2#8, 0x03#8, 0x16#8, 0xaa#8, 0x00#8, 0x01#8, 0x14#8, 0x8b#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0x94#8, 0x02#8, 0x16#8, 0x8b#8, 0xf4#8, 0x17#8, 0x00#8, 0xf9#8, 0xb9#8, 0xfd#8, 0xff#8, 0xb4#8, 0xe8#8, 0x0f#8, 0x40#8, 0xf9#8,
    0x08#8, 0x01#8, 0x14#8, 0xcb#8, 0x1f#8, 0x09#8, 0x00#8, 0xf1#8, 0xc9#8, 0x01#8, 0x00#8, 0x54#8, 0xe8#8, 0x13#8, 0x40#8, 0xf9#8,
    0x08#8, 0x01#8, 0x14#8, 0x8b#8, 0x94#8, 0x0e#8, 0x00#8, 0x91#8, 0x18#8, 0x01#8, 0x00#8, 0x79#8, 0x17#8, 0x09#8, 0x00#8, 0x39#8,
    0xf4#8, 0x17#8, 0x00#8, 0xf9#8, 0xe2#8, 0xff#8, 0xff#8, 0x17#8, 0xe0#8, 0x63#8, 0x00#8, 0x91#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8,
    0xe2#8, 0x03#8, 0x16#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf4#8, 0x17#8, 0x40#8, 0xf9#8, 0xe8#8, 0xff#8, 0xff#8, 0x17#8,
    0xe0#8, 0x63#8, 0x00#8, 0x91#8, 0xe1#8, 0x03#8, 0x14#8, 0xaa#8, 0x62#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xf4#8, 0x17#8, 0x40#8, 0xf9#8, 0xee#8, 0xff#8, 0xff#8, 0x17#8, 0xe0#8, 0x83#8, 0xc1#8, 0x3c#8, 0xe8#8, 0x17#8, 0x40#8, 0xf9#8,
    0x60#8, 0x02#8, 0x80#8, 0x3d#8, 0x68#8, 0x0a#8, 0x00#8, 0xf9#8, 0x06#8, 0x00#8, 0x00#8, 0x14#8, 0xf4#8, 0x03#8, 0x1f#8, 0xaa#8,
    0x35#8, 0x00#8, 0x80#8, 0x52#8, 0x08#8, 0x00#8, 0x80#8, 0x92#8, 0x75#8, 0xd2#8, 0x00#8, 0xa9#8, 0x68#8, 0x02#8, 0x00#8, 0xf9#8,
    0xf4#8, 0x4f#8, 0x4a#8, 0xa9#8, 0xf9#8, 0x3b#8, 0x40#8, 0xf9#8, 0xf6#8, 0x57#8, 0x49#8, 0xa9#8, 0xf8#8, 0x5f#8, 0x48#8, 0xa9#8,
    0xfd#8, 0x7b#8, 0x46#8, 0xa9#8, 0xff#8, 0xc3#8, 0x02#8, 0x91#8, 0xc0#8, 0x03#8, 0x5f#8, 0xd6#8, 0x37#8, 0x00#8, 0x80#8, 0x52#8,
    0x9f#8, 0x02#8, 0x16#8, 0xeb#8, 0xf6#8, 0xdf#8, 0x01#8, 0xa9#8, 0xff#8, 0x17#8, 0x00#8, 0xf9#8, 0x49#8, 0xf5#8, 0xff#8, 0x54#8,
    0xe0#8, 0x63#8, 0x00#8, 0x91#8, 0xe1#8, 0x03#8, 0x1f#8, 0xaa#8, 0xe2#8, 0x03#8, 0x14#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8,
    0xf7#8, 0x63#8, 0x42#8, 0xa9#8, 0xf6#8, 0x0f#8, 0x40#8, 0xf9#8, 0xa6#8, 0xff#8, 0xff#8, 0x17#8, 0xe0#8, 0x63#8, 0x00#8, 0x91#8,
    0x62#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xf7#8, 0x07#8, 0x42#8, 0xa9#8, 0xab#8, 0xff#8, 0xff#8, 0x17#8,
    0x20#8, 0x00#8, 0x80#8, 0x52#8, 0xe1#8, 0x03#8, 0x16#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0x01#8, 0x00#8, 0x00#8, 0x14#8,
    0xe1#8, 0x0f#8, 0x40#8, 0xf9#8, 0xf3#8, 0x03#8, 0x00#8, 0xaa#8, 0x81#8, 0x00#8, 0x00#8, 0xb4#8, 0xe0#8, 0x13#8, 0x40#8, 0xf9#8,
    0x22#8, 0x00#8, 0x80#8, 0x52#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8, 0xe0#8, 0x03#8, 0x13#8, 0xaa#8, 0x00#8, 0x00#8, 0x00#8, 0x94#8 ]

/-- `fromUtf8LossyTemplateBytes` equals the little-endian byte encoding of `fromUtf8LossyTemplateWords`. -/
theorem fromUtf8LossyTemplateBytes_eq :
    fromUtf8LossyTemplateWords.flatMap Arm64.leBytes32 = fromUtf8LossyTemplateBytes := by
  decide +kernel

/-- Callee relocation targets for `String::from_utf8_lossy`. -/
structure FromUtf8LossyTargets where
  utf8ChunksNext : TargetRef := .sym utf8ChunksNextSym false
  noAllocShim : TargetRef :=
    .sym "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" false
  rustAlloc : TargetRef := .sym "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" false
  memcpy : TargetRef := .sym "memcpy" false
  doReserve : TargetRef
  handleError : TargetRef := .sym rawVecHandleErrorSym false
  rustDealloc : TargetRef := .sym "_RNvCs1njKG4L9aB3_7___rustc14___rust_dealloc" false
  unwindResume : TargetRef := .sym "_Unwind_Resume" false

/-- Expected 13 `.call26` relocation sites for `String::from_utf8_lossy`. -/
@[expose] def fromUtf8LossyRelocsOf (t : FromUtf8LossyTargets) : List RelocSite :=
  [ { offset := 0x030, kind := .call26, target := t.utf8ChunksNext, addend := 0 },
    { offset := 0x04c, kind := .call26, target := t.noAllocShim, addend := 0 },
    { offset := 0x058, kind := .call26, target := t.rustAlloc, addend := 0 },
    { offset := 0x08c, kind := .call26, target := t.memcpy, addend := 0 },
    { offset := 0x0d4, kind := .call26, target := t.utf8ChunksNext, addend := 0 },
    { offset := 0x10c, kind := .call26, target := t.memcpy, addend := 0 },
    { offset := 0x154, kind := .call26, target := t.doReserve, addend := 0 },
    { offset := 0x16c, kind := .call26, target := t.doReserve, addend := 0 },
    { offset := 0x1dc, kind := .call26, target := t.doReserve, addend := 0 },
    { offset := 0x1f4, kind := .call26, target := t.doReserve, addend := 0 },
    { offset := 0x208, kind := .call26, target := t.handleError, addend := 0 },
    { offset := 0x224, kind := .call26, target := t.rustDealloc, addend := 0 },
    { offset := 0x22c, kind := .call26, target := t.unwindResume, addend := 0 } ]

/-- True when a `TargetRef` is non-weak (guaranteed non-`isUndefWeakTarget` under any placement). -/
@[expose] def targetRefNonWeak (t : TargetRef) : Bool :=
  match t with | .sym _ true => false | _ => true

/-- Shape-matching predicate for a `String::from_utf8_lossy` `CodeAtom`. -/
structure FromUtf8LossyAtomOk (t : FromUtf8LossyTargets) (atom : CodeAtom) : Prop where
  align_ok : atom.align = 4 := by decide
  bytes_ok : atom.bytes = fromUtf8LossyTemplateBytes := by decide
  relocs_ok : atom.relocs = fromUtf8LossyRelocsOf t := by rfl
  nonweak_ok : (fromUtf8LossyRelocsOf t).all (fun r => targetRefNonWeak r.target) = true := by rfl

/-! ## 2. Deterministic Capacity & Budget Model for Owned Growth -/

/-- State tracked across the owned `Utf8Chunks` loop in `String::from_utf8_lossy`. -/
structure LossyLoopState (B : Type) where
  cap : Nat
  len : Nat
  budget : B

/-- Capacity after one conditional `u8` `do_reserve_and_handle` (`oldCap > 0`). -/
@[expose] def lossyReserveCap (cap len add : Nat) : Nat :=
  if cap < len + add then Pure.rawVecGrowCap cap (len + add) else cap

/-- Budget after one conditional `u8` `do_reserve_and_handle` (`oldCap > 0`). -/
@[expose] def lossyReserveBudget {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : RawVecPoolOps B onExit pl) (b : B) (cap len add : Nat) : B :=
  if cap < len + add then ops.afterGrow b 1 cap (Pure.rawVecGrowCap cap (len + add)) else b

/-- Budget/cap side-condition for one conditional `u8` `do_reserve_and_handle` (`oldCap > 0`). -/
@[expose] def lossyReserveOk {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : RawVecPoolOps B onExit pl) (b : B) (cap len add maxReq : Nat) : Prop :=
  cap < len + add →
    let newCap := Pure.rawVecGrowCap cap (len + add)
    newCap ≤ maxReq ∧ newCap ≤ 2 ^ 62 ∧ ops.CanGrow b 1 1 cap newCap

/-- Exact deterministic state evolution of the owned loop at `+0x0cc`. -/
def lossyLoopFinalState {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : RawVecPoolOps B onExit pl) (st : LossyLoopState B) (rem : List (BitVec 8)) :
    LossyLoopState B :=
  match h : Pure.utf8ChunkNext rem with
  | none => st
  | some (v, inv, rest) =>
    have _hlt : rest.length < rem.length := Pure.utf8ChunkNext_rest_length_lt h
    let cap1 := lossyReserveCap st.cap st.len v.length
    let b1 := lossyReserveBudget ops st.budget st.cap st.len v.length
    let len1 := st.len + v.length
    let st2 : LossyLoopState B :=
      if inv.isEmpty then ⟨cap1, len1, b1⟩
      else ⟨lossyReserveCap cap1 len1 3, len1 + 3, lossyReserveBudget ops b1 cap1 len1 3⟩
    lossyLoopFinalState ops st2 rest
termination_by rem.length

/-- Exact budget-sufficiency predicate for the owned loop at `+0x0cc`. -/
def lossyLoopCanRun {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : RawVecPoolOps B onExit pl) (st : LossyLoopState B) (rem : List (BitVec 8))
    (maxReq : Nat) : Prop :=
  match h : Pure.utf8ChunkNext rem with
  | none => True
  | some (v, inv, rest) =>
    have _hlt : rest.length < rem.length := Pure.utf8ChunkNext_rest_length_lt h
    let cap1 := lossyReserveCap st.cap st.len v.length
    let b1 := lossyReserveBudget ops st.budget st.cap st.len v.length
    let len1 := st.len + v.length
    lossyReserveOk ops st.budget st.cap st.len v.length maxReq ∧
    (if inv.isEmpty then
      lossyLoopCanRun ops ⟨cap1, len1, b1⟩ rest maxReq
     else
      lossyReserveOk ops b1 cap1 len1 3 maxReq ∧
      lossyLoopCanRun ops
        ⟨lossyReserveCap cap1 len1 3, len1 + 3, lossyReserveBudget ops b1 cap1 len1 3⟩
        rest maxReq)
termination_by rem.length

/-- Final `(cap, len, budget)` after `String::from_utf8_lossy` on `bs`. -/
def fromUtf8LossyFinalState {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : RawVecPoolOps B onExit pl) (b : B) (bs : List (BitVec 8)) : LossyLoopState B :=
  if Pure.isUtf8 bs then ⟨0, bs.length, b⟩
  else
    match Pure.utf8ChunkNext bs with
    | none => ⟨0, 0, b⟩
    | some (v0, _, rest0) =>
      let b0 := ops.afterAlloc b bs.length
      let cap1 := lossyReserveCap bs.length v0.length 3
      let b1 := lossyReserveBudget ops b0 bs.length v0.length 3
      lossyLoopFinalState ops ⟨cap1, v0.length + 3, b1⟩ rest0

/-- Exact budget-sufficiency precondition for `String::from_utf8_lossy` on `bs`. -/
def fromUtf8LossyCanRun {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : RawVecPoolOps B onExit pl) (b : B) (bs : List (BitVec 8))
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : Prop :=
  if Pure.isUtf8 bs then True
  else
    match Pure.utf8ChunkNext bs with
    | none => True
    | some (v0, _, rest0) =>
      bs.length ≤ maxReq ∧ bs.length ≤ 2 ^ 62 ∧ ops.CanAlloc b bs.length 1 ∧
      let b0 := ops.afterAlloc b bs.length
      let cap1 := lossyReserveCap bs.length v0.length 3
      let b1 := lossyReserveBudget ops b0 bs.length v0.length 3
      lossyReserveOk ops b0 bs.length v0.length 3 maxReq ∧
      lossyLoopCanRun ops ⟨cap1, v0.length + 3, b1⟩ rest0 maxReq

theorem lossyLoopFinalState_none {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : RawVecPoolOps B onExit pl) (st : LossyLoopState B) {rem : List (BitVec 8)}
    (h : Pure.utf8ChunkNext rem = none) : lossyLoopFinalState ops st rem = st := by
  rw [lossyLoopFinalState]; split <;> simp_all

theorem lossyLoopFinalState_some {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : RawVecPoolOps B onExit pl) (st : LossyLoopState B) {rem v inv rest : List (BitVec 8)}
    (h : Pure.utf8ChunkNext rem = some (v, inv, rest)) :
    lossyLoopFinalState ops st rem =
      let cap1 := lossyReserveCap st.cap st.len v.length
      let b1 := lossyReserveBudget ops st.budget st.cap st.len v.length
      let len1 := st.len + v.length
      let st2 : LossyLoopState B :=
        if inv.isEmpty then ⟨cap1, len1, b1⟩
        else ⟨lossyReserveCap cap1 len1 3, len1 + 3, lossyReserveBudget ops b1 cap1 len1 3⟩
      lossyLoopFinalState ops st2 rest := by
  rw [lossyLoopFinalState]; split <;> simp_all

theorem lossyLoopCanRun_none {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : RawVecPoolOps B onExit pl) (st : LossyLoopState B) {rem : List (BitVec 8)}
    (maxReq : Nat) (h : Pure.utf8ChunkNext rem = none) :
    lossyLoopCanRun ops st rem maxReq = True := by
  rw [lossyLoopCanRun]; split <;> simp_all

theorem lossyLoopCanRun_some {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    (ops : RawVecPoolOps B onExit pl) (st : LossyLoopState B) {rem v inv rest : List (BitVec 8)}
    (maxReq : Nat) (h : Pure.utf8ChunkNext rem = some (v, inv, rest)) :
    lossyLoopCanRun ops st rem maxReq ↔
      let cap1 := lossyReserveCap st.cap st.len v.length
      let b1 := lossyReserveBudget ops st.budget st.cap st.len v.length
      let len1 := st.len + v.length
      lossyReserveOk ops st.budget st.cap st.len v.length maxReq ∧
      (if inv.isEmpty then
        lossyLoopCanRun ops ⟨cap1, len1, b1⟩ rest maxReq
       else
        lossyReserveOk ops b1 cap1 len1 3 maxReq ∧
        lossyLoopCanRun ops
          ⟨lossyReserveCap cap1 len1 3, len1 + 3, lossyReserveBudget ops b1 cap1 len1 3⟩
          rest maxReq) := by
  rw [lossyLoopCanRun]; split <;> simp_all

theorem fromUtf8LossyCanRun_of_isUtf8 {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl) (b : B) {bs : List (BitVec 8)}
    {maxReq : Nat} (h : Pure.isUtf8 bs = true) : fromUtf8LossyCanRun ops b bs maxReq := by
  simp [fromUtf8LossyCanRun, h]

private theorem rawVecGrowCap_bounds (oldCap req : Nat) :
    req ≤ Pure.rawVecGrowCap oldCap req ∧ 2 * oldCap ≤ Pure.rawVecGrowCap oldCap req := by
  unfold Pure.rawVecGrowCap Pure.MIN_NON_ZERO_CAP_U8
  exact ⟨Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_left _ _),
         Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_left _ _)⟩

private theorem lossyReserveCap_le_bound {cap len add M : Nat}
    (hcap : cap ≤ Nat.max (2 * M) 8) (hneed : len + add ≤ M) :
    lossyReserveCap cap len add ≤ Nat.max (2 * M) 8 := by
  unfold lossyReserveCap
  split
  · rename_i hlt
    unfold Pure.rawVecGrowCap Pure.MIN_NON_ZERO_CAP_U8
    exact Nat.max_le.mpr ⟨Nat.max_le.mpr
      ⟨Nat.le_trans (by omega : len + add ≤ 2 * M) (Nat.le_max_left _ 8),
       Nat.le_trans (by omega : 2 * cap ≤ 2 * M) (Nat.le_max_left _ 8)⟩,
      Nat.le_max_right _ 8⟩
  · exact hcap

/-- Final owned capacity never exceeds `Nat.max (6 * bs.length) 8`. -/
theorem fromUtf8LossyFinalState_cap_le {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} (ops : RawVecPoolOps B onExit pl) (b : B) (bs : List (BitVec 8)) :
    (fromUtf8LossyFinalState ops b bs).cap ≤ Nat.max (6 * bs.length) 8 := by
  have hloop : ∀ (n : Nat) (rem : List (BitVec 8)) (st : LossyLoopState B) (M : Nat),
      n = rem.length → st.cap ≤ Nat.max (2 * M) 8 →
      st.len + (Pure.fromUtf8LossyBytes rem).length ≤ M →
      (lossyLoopFinalState ops st rem).cap ≤ Nat.max (2 * M) 8 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro rem st M hn hcap hM
      cases hnext : Pure.utf8ChunkNext rem with
      | none => rw [lossyLoopFinalState_none ops st hnext]; exact hcap
      | some triple =>
        rcases triple with ⟨v, inv, rest⟩
        have hlt := Pure.utf8ChunkNext_rest_length_lt hnext
        rw [lossyLoopFinalState_some ops st hnext]; dsimp only []
        have hstep := Pure.fromUtf8LossyBytes_step hnext
        rw [hstep] at hM
        by_cases hinv : inv.isEmpty
        · simp only [hinv, ↓reduceIte, List.length_append] at hM ⊢
          exact ih rest.length (by omega) rest
            ⟨lossyReserveCap st.cap st.len v.length, st.len + v.length,
              lossyReserveBudget ops st.budget st.cap st.len v.length⟩ M rfl
            (lossyReserveCap_le_bound hcap (by omega)) (by dsimp only []; omega)
        · simp only [hinv, Bool.false_eq_true, ↓reduceIte, List.length_append,
            Pure.utf8ReplacementBytes_length] at hM ⊢
          have hc1 := lossyReserveCap_le_bound (len := st.len) (add := v.length) hcap (by omega)
          exact ih rest.length (by omega) rest
            ⟨lossyReserveCap (lossyReserveCap st.cap st.len v.length) (st.len + v.length) 3,
              st.len + v.length + 3,
              lossyReserveBudget ops (lossyReserveBudget ops st.budget st.cap st.len v.length)
                (lossyReserveCap st.cap st.len v.length) (st.len + v.length) 3⟩ M rfl
            (lossyReserveCap_le_bound hc1 (by omega)) (by dsimp only []; omega)
  unfold fromUtf8LossyFinalState
  by_cases hu : Pure.isUtf8 bs
  · simp [hu]
  · simp only [hu, Bool.false_eq_true, ↓reduceIte]
    cases hnext : Pure.utf8ChunkNext bs with
    | none => simp
    | some triple =>
      rcases triple with ⟨v0, inv0, rest0⟩
      dsimp only []
      have hinv_ne : inv0 ≠ [] := fun h0 => hu ((Pure.utf8ChunkNext_invalid_nil_iff hnext).mp h0)
      have hstep := Pure.fromUtf8LossyBytes_step hnext
      have hne_emp : inv0.isEmpty = false := List.isEmpty_eq_false_iff.mpr hinv_ne
      simp only [hne_emp, Bool.false_eq_true, ↓reduceIte] at hstep
      have htot := Pure.fromUtf8LossyBytes_length_le bs
      rw [hstep, List.length_append, List.length_append, Pure.utf8ReplacementBytes_length] at htot
      have hc0 : bs.length ≤ Nat.max (2 * (3 * bs.length)) 8 :=
        Nat.le_trans (by omega : bs.length ≤ 2 * (3 * bs.length)) (Nat.le_max_left _ 8)
      have hc1 := lossyReserveCap_le_bound (len := v0.length) (add := 3) hc0 (by omega)
      have hres := hloop rest0.length rest0
        ⟨lossyReserveCap bs.length v0.length 3, v0.length + 3,
         lossyReserveBudget ops (ops.afterAlloc b bs.length) bs.length v0.length 3⟩
        (3 * bs.length) rfl hc1 (by dsimp only []; omega)
      have hmul : 2 * (3 * bs.length) = 6 * bs.length := by omega
      simpa [hmul] using hres

/-! ## 3. Public `AbiSpec` Contracts & Capability Bundle -/

/-- Zero-allocation `Cow::Borrowed` contract for `String::from_utf8_lossy` on valid UTF-8
    (`Pure.isUtf8 bs = true`, `stackNeed := 176`). Requires only `Utf8Chunks::next`. -/
@[expose] def fromUtf8LossyValidSpec (block : BitVec 64 → Nat → SepProp)
    (sretPtr srcPtr tabAddr zeroAddr : BitVec 64)
    (dqSrc dqTab dqZero : Dfrac) (bs : List (BitVec 8))
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := 176
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = srcPtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      Pure.isUtf8 bs = true ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      srcPtr ≠ 0#64 ∧ srcPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 63 ∧
      tabAddr.toNat + 256 ≤ 2 ^ 64 ∧ zeroAddr.toNat + 1 ≤ 2 ^ 64⌝ ∗
    ptsToUninit sretPtr 24 ∗ ptsTo srcPtr dqSrc bs ∗
    ptsTo tabAddr dqTab Pure.utf8WidthTabBytes ∗ ptsTo zeroAddr dqZero [0#8]
  post := fun _ _ =>
    ptsTo tabAddr dqTab Pure.utf8WidthTabBytes ∗ ptsTo zeroAddr dqZero [0#8] ∗
    RustCowStrAt block sretPtr false 0 (if bs.isEmpty then 1#64 else srcPtr) bs dqSrc maxReq

#derive_abi_frames fromUtf8LossyValidSpec

/-- Zero-allocation, zero-table `Cow::Borrowed` contract for `String::from_utf8_lossy` on pure
    ASCII (`∀ b ∈ bs, b.toNat < 0x80`, `stackNeed := 176`). Requires only `utf8ChunksNextAsciiSpec`. -/
@[expose] def fromUtf8LossyAsciiSpec (block : BitVec 64 → Nat → SepProp)
    (sretPtr srcPtr : BitVec 64) (dqSrc : Dfrac) (bs : List (BitVec 8))
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := 176
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = srcPtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      (∀ b ∈ bs, b.toNat < 0x80) ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      srcPtr ≠ 0#64 ∧ srcPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 63⌝ ∗
    ptsToUninit sretPtr 24 ∗ ptsTo srcPtr dqSrc bs
  post := fun _ _ =>
    RustCowStrAt block sretPtr false 0 (if bs.isEmpty then 1#64 else srcPtr) bs dqSrc maxReq

#derive_abi_frames fromUtf8LossyAsciiSpec

/-- Pool-polymorphic callee capability bundle for full `String::from_utf8_lossy` verification. -/
structure FromUtf8LossyOps (B : Type) (onExit : ProcessOutcome → Prop)
    (pl : LinkPlacement) (t : FromUtf8LossyTargets) where
  rawVec : RawVecPoolOps B onExit pl
  tabAddr : BitVec 64
  zeroAddr : BitVec 64
  dqTab : Dfrac
  dqZero : Dfrac
  reserveStackNeed : Nat
  no_alloc_shim_target_eq :
    pl.resolveTarget t.noAllocShim 0 =
      pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" := by rfl
  rust_alloc_target_eq :
    pl.resolveTarget t.rustAlloc 0 =
      pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" := by rfl
  utf8_chunks_next_ok : ∀ (outPtr iterPtr srcPtr : BitVec 64) (dqSrc : Dfrac) (bs : List (BitVec 8)),
    AbiCallOk onExit (pl.resolveTarget t.utf8ChunksNext 0) rawVec.Ctx
      (utf8ChunksNextSpec outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs)
  memcpy_ok : ∀ (dq : Dfrac) (srcBs : List (BitVec 8)),
    AbiCallOk onExit (pl.resolveTarget t.memcpy 0) rawVec.Ctx (memcpyUninitSpec dq srcBs)
  do_reserve_ok : ∀ (selfPtr oldPtr : BitVec 64) (oldCap : Nat) (bs : List (BitVec 8))
      (b : B) (maxReq : Nat),
    AbiCallOk onExit (pl.resolveTarget t.doReserve 0) rawVec.Ctx
      { crateDoReserveU8PoolSpec rawVec selfPtr oldPtr oldCap bs b maxReq with
        stackNeed := reserveStackNeed }

/-- Full pool-polymorphic AAPCS64 `sret` contract for `String::from_utf8_lossy` covering BOTH
    `Cow::Borrowed` (valid UTF-8, zero allocations) and `Cow::Owned` (invalid UTF-8, returning
    `RustCowStrAt` with `Pure.fromUtf8LossyBytes bs` and `Pure.ValidUtf8`). -/
@[expose] def fromUtf8LossySpec {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {t : FromUtf8LossyTargets}
    (ops : FromUtf8LossyOps B onExit pl t)
    (sretPtr srcPtr : BitVec 64) (dqSrc : Dfrac) (bs : List (BitVec 8)) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) : AbiSpec where
  stackNeed := 176 + Nat.max ops.rawVec.allocStackNeed ops.reserveStackNeed
  pre := fun rb =>
    ⌜rb.x8 = sretPtr ∧ rb.x0 = srcPtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      srcPtr ≠ 0#64 ∧ srcPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 63 ∧
      ops.tabAddr.toNat + 256 ≤ 2 ^ 64 ∧ ops.zeroAddr.toNat + 1 ≤ 2 ^ 64 ∧
      fromUtf8LossyCanRun ops.rawVec b bs maxReq⌝ ∗
    ptsToUninit sretPtr 24 ∗ ptsTo srcPtr dqSrc bs ∗
    ptsTo ops.tabAddr ops.dqTab Pure.utf8WidthTabBytes ∗
    ptsTo ops.zeroAddr ops.dqZero [0#8] ∗ ops.rawVec.Heap b
  post := fun _ _ =>
    ptsTo ops.tabAddr ops.dqTab Pure.utf8WidthTabBytes ∗
    ptsTo ops.zeroAddr ops.dqZero [0#8] ∗
    (if Pure.isUtf8 bs then
      RustCowStrAt ops.rawVec.Block sretPtr false 0
        (if bs.isEmpty then 1#64 else srcPtr) bs dqSrc maxReq ∗ ops.rawVec.Heap b
     else
      let st := fromUtf8LossyFinalState ops.rawVec b bs
      ptsTo srcPtr dqSrc bs ∗
      (∃ₛ bufPtr : BitVec 64,
        RustCowStrAt ops.rawVec.Block sretPtr true st.cap bufPtr
          (Pure.fromUtf8LossyBytes bs) dqSrc maxReq) ∗
      ops.rawVec.Heap st.budget)

#derive_abi_frames fromUtf8LossySpec

/-! ## 4. Canonical Atom Transport & Stack/Memory Helpers -/

private abbrev flCanonAtomId : AtomId := ⟨"__ruststd_from_utf8_lossy_canon", 0⟩
private abbrev flSymUtf8Chunks : String := "__ruststd_fl_utf8_chunks_next"
private abbrev flSymNoAllocShim : String := "__ruststd_fl_no_alloc_shim"
private abbrev flSymRustAlloc : String := "__ruststd_fl_rust_alloc"
private abbrev flSymMemcpy : String := "__ruststd_fl_memcpy"
private abbrev flSymDoReserve : String := "__ruststd_fl_do_reserve"
private abbrev flSymHandleError : String := "__ruststd_fl_handle_error"
private abbrev flSymRustDealloc : String := "__ruststd_fl_rust_dealloc"
private abbrev flSymUnwindResume : String := "__ruststd_fl_unwind_resume"

private abbrev flCanonTargets : FromUtf8LossyTargets where
  utf8ChunksNext := .sym flSymUtf8Chunks false
  noAllocShim := .sym flSymNoAllocShim false
  rustAlloc := .sym flSymRustAlloc false
  memcpy := .sym flSymMemcpy false
  doReserve := .sym flSymDoReserve false
  handleError := .sym flSymHandleError false
  rustDealloc := .sym flSymRustDealloc false
  unwindResume := .sym flSymUnwindResume false

private def flCanonAtom : CodeAtom where
  id := flCanonAtomId
  debugName := ".text.from_utf8_lossy"
  align := 4
  bytes := fromUtf8LossyTemplateBytes
  relocs := fromUtf8LossyRelocsOf flCanonTargets

private def flCanonPlacement (pl : LinkPlacement) (atomId : AtomId)
    (t : FromUtf8LossyTargets) : LinkPlacement where
  atomAddr id := if id == flCanonAtomId then pl.atomAddr atomId else pl.atomAddr id
  symAddr s :=
    if s == flSymUtf8Chunks then pl.targetBase t.utf8ChunksNext
    else if s == flSymNoAllocShim then pl.targetBase t.noAllocShim
    else if s == flSymRustAlloc then pl.targetBase t.rustAlloc
    else if s == flSymMemcpy then pl.targetBase t.memcpy
    else if s == flSymDoReserve then pl.targetBase t.doReserve
    else if s == flSymHandleError then pl.targetBase t.handleError
    else if s == flSymRustDealloc then pl.targetBase t.rustDealloc
    else if s == flSymUnwindResume then pl.targetBase t.unwindResume
    else pl.symAddr s
  undefWeak := fun _ => false
  gotSlot := pl.gotSlot
  veneerAt id off := if id == flCanonAtomId then none else pl.veneerAt id off

private theorem fl_isUndefWeak_false (pl : LinkPlacement) {t : TargetRef}
    (h : targetRefNonWeak t = true) : pl.isUndefWeakTarget t = false := by
  cases t with
  | atom _ _ => rfl
  | sym _ wk => cases wk <;> simp [targetRefNonWeak, LinkPlacement.isUndefWeakTarget] at h ⊢

private theorem fl_canon_loaded_eq (pl : LinkPlacement) (t : FromUtf8LossyTargets)
    (atom : CodeAtom) (hok : FromUtf8LossyAtomOk t atom)
    (hven : ∀ off, pl.veneerAt atom.id off = none) :
    CodeAtomLoaded atom pl = CodeAtomLoaded flCanonAtom (flCanonPlacement pl atom.id t) := by
  let f : RelocSite → RelocSite := fun r =>
    let tgt : TargetRef :=
      if r.offset == 0x030 || r.offset == 0x0d4 then t.utf8ChunksNext
      else if r.offset == 0x04c then t.noAllocShim
      else if r.offset == 0x058 then t.rustAlloc
      else if r.offset == 0x08c || r.offset == 0x10c then t.memcpy
      else if r.offset == 0x154 || r.offset == 0x16c || r.offset == 0x1dc || r.offset == 0x1f4
        then t.doReserve
      else if r.offset == 0x208 then t.handleError
      else if r.offset == 0x224 then t.rustDealloc
      else t.unwindResume
    { r with target := tgt }
  have hnw := hok.nonweak_ok
  rw [List.all_eq_true] at hnw
  have hnw' : ∀ r ∈ fromUtf8LossyRelocsOf t, pl.isUndefWeakTarget r.target = false :=
    fun r hr => fl_isUndefWeak_false pl (hnw r hr)
  have hrel_map : atom.relocs = flCanonAtom.relocs.map f := by
    rw [hok.relocs_ok]; simp [flCanonAtom, fromUtf8LossyRelocsOf, f]
  symm
  refine codeAtomLoaded_call26_map_eq flCanonAtom atom (flCanonPlacement pl atom.id t) pl f
    hok.align_ok.symm hok.bytes_ok.symm (by simp [flCanonPlacement, flCanonAtom])
    hrel_map ?_ ?_ (fun _ => by simp [flCanonPlacement, flCanonAtom]) hven
  · intro r hr
    simp only [flCanonAtom, fromUtf8LossyRelocsOf, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  · intro r hr
    have hmem : f r ∈ fromUtf8LossyRelocsOf t := by
      have : f r ∈ flCanonAtom.relocs.map f := List.mem_map_of_mem hr
      rwa [← hrel_map, hok.relocs_ok] at this
    have hwf : pl.isUndefWeakTarget (f r).target = false := hnw' (f r) hmem
    simp only [flCanonAtom, fromUtf8LossyRelocsOf, List.mem_cons,
      List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals exact ⟨rfl, rfl, rfl, hwf.symm⟩

private theorem fl_isUtf8_of_ascii (bs : List (BitVec 8)) (h : ∀ b ∈ bs, b.toNat < 0x80) :
    Pure.isUtf8 bs = true := by
  induction bs with
  | nil => rfl
  | cons b r ih =>
    rw [Pure.isUtf8_cons_ascii (h b List.mem_cons_self)]
    exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx))

private theorem fl_spF_bounds {sp : BitVec 64} (hal : sp.toNat % 16 = 0) (hge : 176 ≤ sp.toNat) :
    (sp - 176#64).toNat = sp.toNat - 176 ∧
    (sp - 176#64 + 0x08#64).toNat + 16 ≤ 2 ^ 64 ∧
    (sp - 176#64 + 0x18#64) ≠ 0#64 ∧
    (sp - 176#64 + 0x18#64).toNat % 8 = 0 ∧
    (sp - 176#64 + 0x18#64).toNat + 16 ≤ 2 ^ 64 ∧
    (sp - 176#64 + 0x30#64).toNat + 16 ≤ 2 ^ 64 ∧
    (sp - 176#64 + 0x40#64).toNat + 32 ≤ 2 ^ 64 := by
  have hsp_lt : sp.toNat < 2 ^ 64 := sp.isLt
  have hsub : (sp - 176#64).toNat = sp.toNat - 176 := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by simpa using hge))]; rfl
  have hbnd : (sp - 176#64).toNat + 176 < 2 ^ 64 := by omega
  have hadd : ∀ (k : Nat), k ≤ 176 → (sp - 176#64 + BitVec.ofNat 64 k).toNat = (sp - 176#64).toNat + k := by
    intro k hk
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have h08 : (sp - 176#64 + 0x08#64).toNat = (sp - 176#64).toNat + 8 := hadd 8 (by decide)
  have h18 : (sp - 176#64 + 0x18#64).toNat = (sp - 176#64).toNat + 24 := hadd 24 (by decide)
  have h30 : (sp - 176#64 + 0x30#64).toNat = (sp - 176#64).toNat + 48 := hadd 48 (by decide)
  have h40 : (sp - 176#64 + 0x40#64).toNat = (sp - 176#64).toNat + 64 := hadd 64 (by decide)
  refine ⟨hsub, by omega, ?_, by omega, by omega, by omega, by omega⟩
  intro h0
  have hz : (sp - 176#64 + 0x18#64).toNat = 0 := by rw [h0]; rfl
  omega

private abbrev flHiCs (rb0 rb : MachineRegs) : Prop :=
  rb.x26 = rb0.x26 ∧ rb.x27 = rb0.x27 ∧ rb.x28 = rb0.x28 ∧
  rb.simd.v8.truncate 64 = rb0.simd.v8.truncate 64 ∧
  rb.simd.v9.truncate 64 = rb0.simd.v9.truncate 64 ∧
  rb.simd.v10.truncate 64 = rb0.simd.v10.truncate 64 ∧
  rb.simd.v11.truncate 64 = rb0.simd.v11.truncate 64 ∧
  rb.simd.v12.truncate 64 = rb0.simd.v12.truncate 64 ∧
  rb.simd.v13.truncate 64 = rb0.simd.v13.truncate 64 ∧
  rb.simd.v14.truncate 64 = rb0.simd.v14.truncate 64 ∧
  rb.simd.v15.truncate 64 = rb0.simd.v15.truncate 64

private theorem flHiCs_refl (rb0 : MachineRegs) : flHiCs rb0 rb0 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private theorem flHiCs_step {rb0 rbPrev rbPre rbPost rbNorm : MachineRegs}
    (h : flHiCs rb0 rbPrev)
    (hcs : CalleeSavedPreservedFor .sysv rbPre rbPost := by assumption)
    (hx26 : rbNorm.x26 = rbPrev.x26 := by rfl)
    (hx27 : rbNorm.x27 = rbPrev.x27 := by rfl)
    (hx28 : rbNorm.x28 = rbPrev.x28 := by rfl)
    (hd8p : rbPre.simd.v8 = rbPrev.simd.v8 := by rfl)
    (hd9p : rbPre.simd.v9 = rbPrev.simd.v9 := by rfl)
    (hd10p : rbPre.simd.v10 = rbPrev.simd.v10 := by rfl)
    (hd11p : rbPre.simd.v11 = rbPrev.simd.v11 := by rfl)
    (hd12p : rbPre.simd.v12 = rbPrev.simd.v12 := by rfl)
    (hd13p : rbPre.simd.v13 = rbPrev.simd.v13 := by rfl)
    (hd14p : rbPre.simd.v14 = rbPrev.simd.v14 := by rfl)
    (hd15p : rbPre.simd.v15 = rbPrev.simd.v15 := by rfl)
    (hd8n : rbNorm.simd.v8 = rbPost.simd.v8 := by rfl)
    (hd9n : rbNorm.simd.v9 = rbPost.simd.v9 := by rfl)
    (hd10n : rbNorm.simd.v10 = rbPost.simd.v10 := by rfl)
    (hd11n : rbNorm.simd.v11 = rbPost.simd.v11 := by rfl)
    (hd12n : rbNorm.simd.v12 = rbPost.simd.v12 := by rfl)
    (hd13n : rbNorm.simd.v13 = rbPost.simd.v13 := by rfl)
    (hd14n : rbNorm.simd.v14 = rbPost.simd.v14 := by rfl)
    (hd15n : rbNorm.simd.v15 = rbPost.simd.v15 := by rfl) :
    flHiCs rb0 rbNorm := by
  dsimp only [CalleeSavedPreservedFor] at hcs
  dsimp only [flHiCs]
  rw [hx26, hx27, hx28, hd8n, hd9n, hd10n, hd11n, hd12n, hd13n, hd14n, hd15n]
  exact ⟨h.1, h.2.1, h.2.2.1,
    hcs.d8_eq.trans (by rw [hd8p]; exact h.2.2.2.1),
    hcs.d9_eq.trans (by rw [hd9p]; exact h.2.2.2.2.1),
    hcs.d10_eq.trans (by rw [hd10p]; exact h.2.2.2.2.2.1),
    hcs.d11_eq.trans (by rw [hd11p]; exact h.2.2.2.2.2.2.1),
    hcs.d12_eq.trans (by rw [hd12p]; exact h.2.2.2.2.2.2.2.1),
    hcs.d13_eq.trans (by rw [hd13p]; exact h.2.2.2.2.2.2.2.2.1),
    hcs.d14_eq.trans (by rw [hd14p]; exact h.2.2.2.2.2.2.2.2.2.1),
    hcs.d15_eq.trans (by rw [hd15p]; exact h.2.2.2.2.2.2.2.2.2.2)⟩

private theorem flHiCs_next {rb0 rbPrev rbPre rbPost : MachineRegs}
    (h : flHiCs rb0 rbPrev)
    (hcs : CalleeSavedPreservedFor .sysv rbPre rbPost := by assumption)
    (hx26 : rbPre.x26 = rbPrev.x26 := by rfl)
    (hx27 : rbPre.x27 = rbPrev.x27 := by rfl)
    (hx28 : rbPre.x28 = rbPrev.x28 := by rfl)
    (hd8p : rbPre.simd.v8 = rbPrev.simd.v8 := by rfl)
    (hd9p : rbPre.simd.v9 = rbPrev.simd.v9 := by rfl)
    (hd10p : rbPre.simd.v10 = rbPrev.simd.v10 := by rfl)
    (hd11p : rbPre.simd.v11 = rbPrev.simd.v11 := by rfl)
    (hd12p : rbPre.simd.v12 = rbPrev.simd.v12 := by rfl)
    (hd13p : rbPre.simd.v13 = rbPrev.simd.v13 := by rfl)
    (hd14p : rbPre.simd.v14 = rbPrev.simd.v14 := by rfl)
    (hd15p : rbPre.simd.v15 = rbPrev.simd.v15 := by rfl) :
    flHiCs rb0 { rbPre with simd := rbPost.simd } :=
  flHiCs_step h hcs hx26 hx27 hx28 hd8p hd9p hd10p hd11p hd12p hd13p hd14p hd15p

private abbrev flSavedRegs (spF : BitVec 64) (rb0 : MachineRegs) : SepProp :=
  ptsTo (spF + 0x60#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
  ptsTo (spF + 0x70#64) .full (leBytes64 rb0.x25) ∗ ptsToUninit (spF + 0x78#64) 8 ∗
  ptsTo (spF + 0x80#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
  ptsTo (spF + 0x90#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
  ptsTo (spF + 0xa0#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)

private theorem fl_split_frame176 (spF : BitVec 64) :
    ptsToUninit spF 176 =
      (ptsToUninit spF 8 ∗ ptsToUninit (spF + 0x08#64) 16 ∗
       ptsToUninit (spF + 0x18#64) 16 ∗ ptsToUninit (spF + 0x28#64) 8 ∗
       ptsToUninit (spF + 0x30#64) 16 ∗ ptsToUninit (spF + 0x40#64) 32 ∗
       ptsToUninit (spF + 0x60#64) 16 ∗ ptsToUninit (spF + 0x70#64) 8 ∗
       ptsToUninit (spF + 0x78#64) 8 ∗ ptsToUninit (spF + 0x80#64) 16 ∗
       ptsToUninit (spF + 0x90#64) 16 ∗ ptsToUninit (spF + 0xa0#64) 16) := by
  have step : ∀ (k m n : Nat), m + n ≤ 2 ^ 64 →
      ptsToUninit (spF + BitVec.ofNat 64 k) (m + n) =
        (ptsToUninit (spF + BitVec.ofNat 64 k) m ∗ ptsToUninit (spF + BitVec.ofNat 64 (k + m)) n) := by
    intro k m n hmn
    rw [ptsToUninit_split _ m n hmn, BitVec.add_assoc]
    congr 2; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]
  have h0 := ptsToUninit_split spF 8 168 (by decide)
  have h1 := step 0x08 16 152 (by decide); have h2 := step 0x18 16 136 (by decide)
  have h3 := step 0x28 8 128 (by decide); have h4 := step 0x30 16 112 (by decide)
  have h5 := step 0x40 32 80 (by decide); have h6 := step 0x60 16 64 (by decide)
  have h7 := step 0x70 8 56 (by decide); have h8 := step 0x78 8 48 (by decide)
  have h9 := step 0x80 16 32 (by decide); have h10 := step 0x90 16 16 (by decide)
  rw [h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]

private theorem fl_reclaim_u64 (a v : BitVec 64) : ptsToU64 a .full v ⊢ |==> ptsToUninit a 8 := by
  simpa [ptsToU64, leBytes64_length] using ptsTo_uninit_of_full a (leBytes64 v)

private theorem fl_reclaim_pair (a v0 v1 : BitVec 64) :
    ptsTo a .full (leBytes64 v0 ++ leBytes64 v1) ⊢ |==> ptsToUninit a 16 := by
  rw [← rustRawVec_ptsToU64_pair_eq]; exact ptsToU64_pair_reclaim_uninit a v0 v1

private theorem fl_bupd_sepConj {P₁ P₂ Q₁ Q₂ : SepProp}
    (h1 : P₁ ⊢ |==> Q₁) (h2 : P₂ ⊢ |==> Q₂) : (P₁ ∗ P₂) ⊢ |==> (Q₁ ∗ Q₂) :=
  Entails.trans (sepConj_mono h1 h2) (bupd_sepConj Q₁ Q₂)

private theorem fl_bv_aa (x : BitVec 64) {a b c : BitVec 64} (h : a + b = c := by rfl) :
    x + a + b = x + c := by rw [BitVec.add_assoc, h]

private theorem fl_bv_as (x : BitVec 64) {a b c : BitVec 64} (h : a - b = c := by rfl) :
    x + a - b = x + c := by rw [← h, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem fl_bv_asa (x : BitVec 64) {a b c d : BitVec 64} (h : a - b = c + d := by rfl) :
    x + a - b = x + c + d := by
  rw [BitVec.add_assoc, ← h, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem fl_reclaim_chunkOut_some (p a b c d : BitVec 64) :
    ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b ∗
    ptsToU64 (p + 16#64) .full c ∗ ptsToU64 (p + 24#64) .full d ⊢ |==> ptsToUninit p 32 := by
  have h1 := ptsToU64_pair_reclaim_uninit p a b
  have h2 := ptsToU64_pair_reclaim_uninit (p + 16#64) c d
  have ha24 : p + 16#64 + 8#64 = p + 24#64 := fl_bv_aa p
  rw [ha24] at h2
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToU64 p .full a ∗ ptsToU64 (p + 8#64) .full b) ∗
    (ptsToU64 (p + 16#64) .full c ∗ ptsToU64 (p + 24#64) .full d)) ?_
  refine Entails.trans (fl_bupd_sepConj h1 h2) (bupd_mono ?_)
  rw [ptsToUninit_split p 16 16 (by decide)]; exact Entails.refl _

private theorem fl_reclaim_chunkOut_none (p a : BitVec 64) :
    ptsToU64 p .full a ∗ ptsToUninit (p + 8#64) 24 ⊢ |==> ptsToUninit p 32 := by
  refine Entails.trans (sepConj_mono (fl_reclaim_u64 p a) (Entails.refl _))
    (Entails.trans (bupd_frame_r _ _) (bupd_mono ?_))
  rw [ptsToUninit_split p 8 24 (by decide)]; exact Entails.refl _

private theorem fl_reclaim_frame176 (spF : BitVec 64) (rb0 : MachineRegs) :
    ptsToUninit spF 8 ∗ ptsToUninit (spF + 0x08#64) 16 ∗
    ptsToUninit (spF + 0x18#64) 16 ∗ ptsToUninit (spF + 0x28#64) 8 ∗
    ptsToUninit (spF + 0x30#64) 16 ∗ ptsToUninit (spF + 0x40#64) 32 ∗
    ptsTo (spF + 0x60#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
    ptsTo (spF + 0x70#64) .full (leBytes64 rb0.x25) ∗ ptsToUninit (spF + 0x78#64) 8 ∗
    ptsTo (spF + 0x80#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
    ptsTo (spF + 0x90#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
    ptsTo (spF + 0xa0#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19)
    ⊢ |==> ptsToUninit spF 176 := by
  have hs := fl_bupd_sepConj (fl_reclaim_pair (spF + 0x60#64) rb0.x29 rb0.x30)
    (fl_bupd_sepConj (fl_reclaim_u64 (spF + 0x70#64) rb0.x25)
      (fl_bupd_sepConj (bupd_intro (ptsToUninit (spF + 0x78#64) 8))
        (fl_bupd_sepConj (fl_reclaim_pair (spF + 0x80#64) rb0.x24 rb0.x23)
          (fl_bupd_sepConj (fl_reclaim_pair (spF + 0x90#64) rb0.x22 rb0.x21)
            (fl_reclaim_pair (spF + 0xa0#64) rb0.x20 rb0.x19)))))
  refine Entails.trans (by sep_perm : _ ⊢
    (ptsToUninit spF 8 ∗ ptsToUninit (spF + 0x08#64) 16 ∗
     ptsToUninit (spF + 0x18#64) 16 ∗ ptsToUninit (spF + 0x28#64) 8 ∗
     ptsToUninit (spF + 0x30#64) 16 ∗ ptsToUninit (spF + 0x40#64) 32) ∗
    (ptsTo (spF + 0x60#64) .full (leBytes64 rb0.x29 ++ leBytes64 rb0.x30) ∗
     ptsTo (spF + 0x70#64) .full (leBytes64 rb0.x25) ∗ ptsToUninit (spF + 0x78#64) 8 ∗
     ptsTo (spF + 0x80#64) .full (leBytes64 rb0.x24 ++ leBytes64 rb0.x23) ∗
     ptsTo (spF + 0x90#64) .full (leBytes64 rb0.x22 ++ leBytes64 rb0.x21) ∗
     ptsTo (spF + 0xa0#64) .full (leBytes64 rb0.x20 ++ leBytes64 rb0.x19))) ?_
  dsimp only [ptsToU64] at hs
  refine Entails.trans (sepConj_mono_right _ hs) (Entails.trans (bupd_frame_l _ _) (bupd_mono ?_))
  rw [fl_split_frame176 spF]; sep_perm

/-- Shared epilogue at `+0x1a0`: restores callee-saved registers, reclaims the 176-byte stack frame,
    and returns to `rb0.x30`. -/
private theorem fl_epilogue_1a0 {onExit : ProcessOutcome → Prop} {plC : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {rb0 rb : MachineRegs} {stackRem : Nat} {R : SepProp}
    (_hcode : ctx ⊢ CodeAtomLoaded flCanonAtom plC)
    (_hsp_al : rb0.sp.toNat % 16 = 0) (_hsp_ge : 176 ≤ rb0.sp.toNat)
    (hsp_eq : rb.sp = rb0.sp - 176#64) (hcs_hi : flHiCs rb0 rb) :
    Reaches onExit (plC.atomAddr flCanonAtom.id + 0x1a0#64)
      (ctx ∗ regsOwn rb ∗
       ptsToUninit (rb0.sp - 176#64) 8 ∗ ptsToUninit (rb0.sp - 176#64 + 0x08#64) 16 ∗
       ptsToUninit (rb0.sp - 176#64 + 0x18#64) 16 ∗ ptsToUninit (rb0.sp - 176#64 + 0x28#64) 8 ∗
       ptsToUninit (rb0.sp - 176#64 + 0x30#64) 16 ∗ ptsToUninit (rb0.sp - 176#64 + 0x40#64) 32 ∗
       flSavedRegs (rb0.sp - 176#64) rb0 ∗ StackBelow (rb0.sp - 176#64) stackRem ∗ R)
      (fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
        regsOwn rb' ∗ StackBelow rb0.sp (176 + stackRem) ∗ R) := by
  dsimp only [flSavedRegs]
  norm_regs
  conv => arg 3; rw [hsp_eq]
  sym_steps to 0x1b8
  sym_bupd fl_reclaim_frame176 (rb0.sp - 176#64) rb0
  sym_stack_free
  rcases hcs_hi with ⟨hx26, hx27, hx28, hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
  sym_bind_regs rbRet
  have hcs : CalleeSavedPreserved rb0 rbRet := by
    subst rbRet
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hx26, hx27, hx28, rfl, rfl,
      hd8, hd9, hd10, hd11, hd12, hd13, hd14, hd15⟩
  sym_ret

/-! ## 5. Fast `Cow::Borrowed` Proofs (`fromUtf8LossyValid_atom_ok` & `fromUtf8LossyAscii_atom_ok`) -/

private theorem fl_borrowed_core_canon_ok {onExit : ProcessOutcome → Prop} {plC : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx]
    {block : BitVec 64 → Nat → SepProp} {sretPtr srcPtr : BitVec 64}
    {dqSrc : Dfrac} {bs : List (BitVec 8)} {maxReq : Nat} {T : SepProp}
    (hcode : ctx ⊢ CodeAtomLoaded flCanonAtom plC)
    (hven : ∀ off, plC.veneerAt flCanonAtom.id off = none)
    (hutf8 : Pure.isUtf8 bs = true)
    (hsret_nz : sretPtr ≠ 0#64) (hsret_al : sretPtr.toNat % 8 = 0)
    (hsret_bnd : sretPtr.toNat + 24 ≤ 2 ^ 64)
    (hsrc_nz : srcPtr ≠ 0#64) (hsrc_bnd : srcPtr.toNat + bs.length ≤ 2 ^ 64)
    (hlen_lt : bs.length < 2 ^ 63)
    (hnext_call : ∀ (outPtr iterPtr : BitVec 64),
      outPtr.toNat + 32 ≤ 2 ^ 64 → iterPtr.toNat + 16 ≤ 2 ^ 64 →
      AbiCallOk onExit (plC.symAddr flSymUtf8Chunks) ctx
        { stackNeed := 0
          pre := fun rb =>
            ⌜rb.x8 = outPtr ∧ rb.x0 = iterPtr⌝ ∗
            ptsToUninit outPtr 32 ∗ ptsToU64 iterPtr .full srcPtr ∗
            ptsToU64 (iterPtr + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
            ptsTo srcPtr dqSrc bs ∗ T
          post := fun _ _ =>
            ptsTo srcPtr dqSrc bs ∗ T ∗ utf8ChunksNextOut outPtr iterPtr srcPtr bs }) :
    AbiCallOk onExit (plC.atomAddr flCanonAtom.id) ctx
      { stackNeed := 176
        pre := fun rb =>
          ⌜rb.x8 = sretPtr ∧ rb.x0 = srcPtr ∧ rb.x1 = BitVec.ofNat 64 bs.length⌝ ∗
          ptsToUninit sretPtr 24 ∗ ptsTo srcPtr dqSrc bs ∗ T
        post := fun _ _ =>
          T ∗ RustCowStrAt block sretPtr false 0
            (if bs.isEmpty then 1#64 else srcPtr) bs dqSrc maxReq } := by
  apply AbiCallOk.of_exact_stack
  intro rb0 hsp
  dsimp only []
  apply Reaches.assert_pure
    (φ := rb0.x8 = sretPtr ∧ rb0.x0 = srcPtr ∧ rb0.x1 = BitVec.ofNat 64 bs.length) (by sep_frame)
  rintro ⟨hx8, hx0, hx1⟩
  sym_stack_alloc 176
  obtain ⟨_, hit_bnd, _, _, _, _, hout_bnd⟩ := fl_spF_bounds hsp hsp_bound
  sep_rw [fl_split_frame176 (rb0.sp - 176#64)]
  norm_regs
  conv => arg 3; rw [hx8, hx0, hx1]
  sym_steps to 0x030
  have ha40 : rb0.sp - 176#64 + 0x60#64 - 0x20#64 = rb0.sp - 176#64 + 0x40#64 := fl_bv_as _
  have ha10 : rb0.sp - 176#64 + 0x08#64 + 8#64 = rb0.sp - 176#64 + 0x10#64 := fl_bv_aa _
  conv => arg 3; rw [ha40]
  sep_rw [← rustRawVec_ptsToU64_pair_eq (rb0.sp - 176#64 + 0x08#64) srcPtr (BitVec.ofNat 64 bs.length)]
  conv => arg 3; rw [ha10]
  have hnext0 := hnext_call (rb0.sp - 176#64 + 0x40#64) (rb0.sp - 176#64 + 0x08#64) hout_bnd hit_bnd
  have _hv030 : plC.veneerAt flCanonAtom.id 48 = none := hven 48
  have hpre_next : rb0.sp - 176#64 + 0x40#64 = rb0.sp - 176#64 + 0x40#64 ∧
      rb0.sp - 176#64 + 0x08#64 = rb0.sp - 176#64 + 0x08#64 := ⟨rfl, rfl⟩
  sym_call hnext0
  have hvalid : Pure.ValidUtf8 bs := (Pure.validUtf8_iff_isUtf8 bs).mpr hutf8
  have hsret_split : ptsToUninit sretPtr 24 =
      (ptsToUninit sretPtr 8 ∗ ptsToUninit (sretPtr + 8#64) 16) := by
    rw [ptsToUninit_split sretPtr 8 16 (by decide)]
  by_cases hbs : bs = []
  · subst hbs
    have hout_eq : utf8ChunksNextOut (rb0.sp - 176#64 + 0x40#64) (rb0.sp - 176#64 + 0x08#64) srcPtr [] =
        (ptsToU64 (rb0.sp - 176#64 + 0x08#64) .full srcPtr ∗
         ptsToU64 (rb0.sp - 176#64 + 0x08#64 + 8#64) .full 0#64 ∗
         ptsToU64 (rb0.sp - 176#64 + 0x40#64) .full 0#64 ∗
         ptsToUninit (rb0.sp - 176#64 + 0x40#64 + 8#64) 24) := rfl
    sep_rw [hout_eq]
    sym_steps to 0x038
    sym_branch hcbz
    sep_rw [hsret_split]
    sym_steps to 0x1a0
    sep_rw [← rustRawVec_ptsToU64_pair_eq (sretPtr + 8#64) 1#64 0#64]
    have ha16 : sretPtr + 8#64 + 8#64 = sretPtr + 16#64 := fl_bv_aa sretPtr
    conv => arg 3; rw [ha16]
    sym_bupd ptsToU64_pair_reclaim_uninit (rb0.sp - 176#64 + 0x08#64) srcPtr 0#64
    sym_bupd fl_reclaim_chunkOut_none (rb0.sp - 176#64 + 0x40#64) 0#64
    have hcow : ptsToU64 sretPtr .full 0xffffffffffffffff#64 ∗
        ptsToU64 (sretPtr + 8#64) .full 1#64 ∗
        ptsToU64 (sretPtr + 16#64) .full 0#64 ∗ ptsTo srcPtr dqSrc [] ⊢
        RustCowStrAt block sretPtr false 0 1#64 [] dqSrc maxReq := by
      unfold RustCowStrAt; simp only [Bool.false_eq_true, ↓reduceIte, List.length_nil]
      rw [ptsTo_nil, ptsTo_nil]
      exact pure_sepConj_intro_left ⟨hvalid, hsret_nz, hsret_al, hsret_bnd, by decide, by decide, by decide⟩ (by sep_frame)
    sep_apply hcow
    sym_bind_regs rbE
    have h_ep := fl_epilogue_1a0 (onExit := onExit) (stackRem := 0)
      (R := T ∗ RustCowStrAt block sretPtr false 0 1#64 [] dqSrc maxReq)
      hcode hsp hsp_bound rfl (flHiCs_step (rbNorm := rbE) (flHiCs_refl rb0))
    dsimp only [flSavedRegs] at h_ep
    simp only [List.isEmpty_nil, ↓reduceIte]
    rw [Nat.add_zero] at h_ep
    exact Reaches.mono_pre (by sep_frame) h_ep
  · have hnext := Pure.utf8ChunkNext_of_isUtf8 hbs hutf8
    have hout_eq : utf8ChunksNextOut (rb0.sp - 176#64 + 0x40#64) (rb0.sp - 176#64 + 0x08#64) srcPtr bs =
        (ptsToU64 (rb0.sp - 176#64 + 0x08#64) .full (srcPtr + BitVec.ofNat 64 bs.length) ∗
         ptsToU64 (rb0.sp - 176#64 + 0x08#64 + 8#64) .full 0#64 ∗
         ptsToU64 (rb0.sp - 176#64 + 0x40#64) .full srcPtr ∗
         ptsToU64 (rb0.sp - 176#64 + 0x40#64 + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
         ptsToU64 (rb0.sp - 176#64 + 0x40#64 + 16#64) .full (srcPtr + BitVec.ofNat 64 bs.length) ∗
         ptsToU64 (rb0.sp - 176#64 + 0x40#64 + 24#64) .full 0#64) := by
      unfold utf8ChunksNextOut; rw [hnext]; simp
    sep_rw [hout_eq]
    sym_steps to 0x038
    sym_branch hcbz
    · exfalso; exact hsrc_nz (beq_iff_eq.mp hcbz)
    · sym_steps to 0x044
      sym_branch hinv0
      sep_rw [hsret_split]
      sym_steps to 0x1a0
      sep_rw [← rustRawVec_ptsToU64_pair_eq (sretPtr + 8#64) srcPtr (BitVec.ofNat 64 bs.length)]
      have ha16 : sretPtr + 8#64 + 8#64 = sretPtr + 16#64 := fl_bv_aa sretPtr
      conv => arg 3; rw [ha16]
      sym_bupd ptsToU64_pair_reclaim_uninit (rb0.sp - 176#64 + 0x08#64) (srcPtr + BitVec.ofNat 64 bs.length) 0#64
      sym_bupd fl_reclaim_chunkOut_some (rb0.sp - 176#64 + 0x40#64) srcPtr (BitVec.ofNat 64 bs.length)
        (srcPtr + BitVec.ofNat 64 bs.length) 0#64
      have hne_emp : bs.isEmpty = false := List.isEmpty_eq_false_iff.mpr hbs
      have hcow : ptsToU64 sretPtr .full 0xffffffffffffffff#64 ∗
          ptsToU64 (sretPtr + 8#64) .full srcPtr ∗
          ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 bs.length) ∗ ptsTo srcPtr dqSrc bs ⊢
          RustCowStrAt block sretPtr false 0 srcPtr bs dqSrc maxReq := by
        unfold RustCowStrAt; simp only [Bool.false_eq_true, ↓reduceIte]
        exact pure_sepConj_intro_left ⟨hvalid, hsret_nz, hsret_al, hsret_bnd, hsrc_nz, hsrc_bnd, hlen_lt⟩ (by sep_frame)
      sep_apply hcow
      sym_bind_regs rbE
      have h_ep := fl_epilogue_1a0 (onExit := onExit) (stackRem := 0)
        (R := T ∗ RustCowStrAt block sretPtr false 0 srcPtr bs dqSrc maxReq)
        hcode hsp hsp_bound rfl (flHiCs_step (rbNorm := rbE) (flHiCs_refl rb0))
      dsimp only [flSavedRegs] at h_ep
      simp only [hne_emp, Bool.false_eq_true, ↓reduceIte]
      rw [Nat.add_zero] at h_ep
      exact Reaches.mono_pre (by sep_frame) h_ep

/-- Zero-allocation `Cow::Borrowed` verification of `String::from_utf8_lossy` on valid UTF-8. -/
theorem fromUtf8LossyValid_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {t : FromUtf8LossyTargets} {atom : CodeAtom}
    (hok : FromUtf8LossyAtomOk t atom) (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr srcPtr tabAddr zeroAddr : BitVec 64)
    (dqSrc dqTab dqZero : Dfrac) (bs : List (BitVec 8))
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hnext : ∀ (outPtr iterPtr : BitVec 64),
      AbiCallOk onExit (pl.resolveTarget t.utf8ChunksNext 0) ctx
        (utf8ChunksNextSpec outPtr iterPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (fromUtf8LossyValidSpec block sretPtr srcPtr tabAddr zeroAddr dqSrc dqTab dqZero bs maxReq) := by
  let plC := flCanonPlacement pl atom.id t
  have hcodeC : ctx ⊢ CodeAtomLoaded flCanonAtom plC := by
    rw [← fl_canon_loaded_eq pl t atom hok hven]; exact hcode
  have hbase_eq : pl.atomAddr atom.id = plC.atomAddr flCanonAtom.id := by
    simp [plC, flCanonPlacement, flCanonAtom]
  have hsym_eq : plC.symAddr flSymUtf8Chunks = pl.resolveTarget t.utf8ChunksNext 0 := by
    simp [plC, flCanonPlacement]
  rw [hbase_eq]
  intro rb0 stackAvail hsp hst
  dsimp only [fromUtf8LossyValidSpec]
  apply Reaches.assert_pure
    (φ := rb0.x8 = sretPtr ∧ rb0.x0 = srcPtr ∧ rb0.x1 = BitVec.ofNat 64 bs.length ∧
      Pure.isUtf8 bs = true ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      srcPtr ≠ 0#64 ∧ srcPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 63 ∧
      tabAddr.toNat + 256 ≤ 2 ^ 64 ∧ zeroAddr.toNat + 1 ≤ 2 ^ 64) (by sep_frame)
  rintro ⟨hx8, hx0, hx1, hutf8, hsret_nz, hsret_al, hsret_bnd, hsrc_nz, hsrc_bnd, hlen_lt, htab, hzero⟩
  have hcore := fl_borrowed_core_canon_ok (block := block) (dqSrc := dqSrc) (maxReq := maxReq)
    (T := ptsTo tabAddr dqTab Pure.utf8WidthTabBytes ∗ ptsTo zeroAddr dqZero [0#8])
    hcodeC (fun _ => by simp [plC, flCanonPlacement, flCanonAtom])
    hutf8 hsret_nz hsret_al hsret_bnd hsrc_nz hsrc_bnd hlen_lt
    (fun outPtr iterPtr hout hit => by
      rw [hsym_eq]
      exact AbiCallOk.conseq (Nat.le_refl 0)
        (fun rb => by
          dsimp only [utf8ChunksNextSpec]
          refine pure_sepConj_elim_left (φ := rb.x8 = outPtr ∧ rb.x0 = iterPtr) fun ⟨h8, h0⟩ => ?_
          have hp : rb.x8 = outPtr ∧ rb.x0 = iterPtr ∧ bs.length < 2 ^ 63 ∧
              srcPtr.toNat + bs.length ≤ 2 ^ 64 ∧ outPtr.toNat + 32 ≤ 2 ^ 64 ∧
              iterPtr.toNat + 16 ≤ 2 ^ 64 ∧ tabAddr.toNat + 256 ≤ 2 ^ 64 ∧
              zeroAddr.toNat + 1 ≤ 2 ^ 64 := ⟨h8, h0, hlen_lt, hsrc_bnd, hout, hit, htab, hzero⟩
          exact Entails.trans (pure_sepConj_intro_left hp (Entails.refl _)) (by sep_perm))
        (fun _ _ => by dsimp only [utf8ChunksNextSpec]; sep_perm)
        (hnext outPtr iterPtr))
    rb0 stackAvail hsp hst
  refine Reaches.mono_pre ?_ (Reaches.mono_post (fun _ => ?_) hcore)
  · have hp : rb0.x8 = sretPtr ∧ rb0.x0 = srcPtr ∧ rb0.x1 = BitVec.ofNat 64 bs.length := ⟨hx8, hx0, hx1⟩
    dsimp only []
    exact Entails.trans (pure_sepConj_intro_left hp (Entails.refl _)) (by sep_frame)
  · dsimp only []
    exact sepConj_mono_right _ (sepExists_mono fun _ => by sep_frame)

/-- Zero-allocation, zero-table `Cow::Borrowed` verification of `String::from_utf8_lossy` on pure ASCII. -/
theorem fromUtf8LossyAscii_atom_ok {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {t : FromUtf8LossyTargets} {atom : CodeAtom}
    (hok : FromUtf8LossyAtomOk t atom) (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (block : BitVec 64 → Nat → SepProp)
    (sretPtr srcPtr : BitVec 64) (dqSrc : Dfrac) (bs : List (BitVec 8))
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ)
    (hnext : ∀ (outPtr iterPtr : BitVec 64),
      AbiCallOk onExit (pl.resolveTarget t.utf8ChunksNext 0) ctx
        (utf8ChunksNextAsciiSpec outPtr iterPtr srcPtr dqSrc bs)) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (fromUtf8LossyAsciiSpec block sretPtr srcPtr dqSrc bs maxReq) := by
  let plC := flCanonPlacement pl atom.id t
  have hcodeC : ctx ⊢ CodeAtomLoaded flCanonAtom plC := by
    rw [← fl_canon_loaded_eq pl t atom hok hven]; exact hcode
  have hbase_eq : pl.atomAddr atom.id = plC.atomAddr flCanonAtom.id := by
    simp [plC, flCanonPlacement, flCanonAtom]
  have hsym_eq : plC.symAddr flSymUtf8Chunks = pl.resolveTarget t.utf8ChunksNext 0 := by
    simp [plC, flCanonPlacement]
  rw [hbase_eq]
  intro rb0 stackAvail hsp hst
  dsimp only [fromUtf8LossyAsciiSpec]
  apply Reaches.assert_pure
    (φ := rb0.x8 = sretPtr ∧ rb0.x0 = srcPtr ∧ rb0.x1 = BitVec.ofNat 64 bs.length ∧
      (∀ b ∈ bs, b.toNat < 0x80) ∧
      sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
      srcPtr ≠ 0#64 ∧ srcPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 63) (by sep_frame)
  rintro ⟨hx8, hx0, hx1, hascii, hsret_nz, hsret_al, hsret_bnd, hsrc_nz, hsrc_bnd, hlen_lt⟩
  have hcore := fl_borrowed_core_canon_ok (block := block) (dqSrc := dqSrc) (maxReq := maxReq) (T := emp)
    hcodeC (fun _ => by simp [plC, flCanonPlacement, flCanonAtom])
    (fl_isUtf8_of_ascii bs hascii) hsret_nz hsret_al hsret_bnd hsrc_nz hsrc_bnd hlen_lt
    (fun outPtr iterPtr hout hit => by
      rw [hsym_eq]
      exact AbiCallOk.conseq (Nat.le_refl 0)
        (fun rb => by
          dsimp only [utf8ChunksNextAsciiSpec]
          refine pure_sepConj_elim_left (φ := rb.x8 = outPtr ∧ rb.x0 = iterPtr) fun ⟨h8, h0⟩ => ?_
          have hp : rb.x8 = outPtr ∧ rb.x0 = iterPtr ∧ (∀ b ∈ bs, b.toNat < 0x80) ∧
              bs.length < 2 ^ 63 ∧ srcPtr.toNat + bs.length ≤ 2 ^ 64 ∧
              outPtr.toNat + 32 ≤ 2 ^ 64 ∧ iterPtr.toNat + 16 ≤ 2 ^ 64 :=
            ⟨h8, h0, hascii, hlen_lt, hsrc_bnd, hout, hit⟩
          exact Entails.trans (pure_sepConj_intro_left hp (Entails.refl _)) (by simp only [sepConj_emp]; sep_perm))
        (fun _ _ => by dsimp only [utf8ChunksNextAsciiSpec]; simp only [emp_sepConj]; sep_perm)
        (hnext outPtr iterPtr))
    rb0 stackAvail hsp hst
  refine Reaches.mono_pre ?_ (Reaches.mono_post (fun _ => ?_) hcore)
  · have hp : rb0.x8 = sretPtr ∧ rb0.x0 = srcPtr ∧ rb0.x1 = BitVec.ofNat 64 bs.length := ⟨hx8, hx0, hx1⟩
    dsimp only []
    exact Entails.trans (pure_sepConj_intro_left hp (Entails.refl _)) (by simp only [sepConj_emp]; sep_frame)
  · dsimp only []
    exact sepConj_mono_right _ (sepExists_mono fun _ => by simp only [emp_sepConj]; sep_frame)

/-! ## 6. Modular Owned-Path Helpers & Full `fromUtf8Lossy_atom_ok` -/

private theorem fl_src_split {srcPtr : BitVec 64} {dq : Dfrac} {bs : List (BitVec 8)} {off : Nat}
    (hoff : off ≤ bs.length) (hbnd : srcPtr.toNat + bs.length ≤ 2 ^ 64) :
    ptsTo srcPtr dq bs =
      (ptsTo srcPtr dq (bs.take off) ∗ ptsTo (srcPtr + BitVec.ofNat 64 off) dq (bs.drop off)) := by
  have h1 : bs = bs.take off ++ bs.drop off := (List.take_append_drop off bs).symm
  have hlen : (bs.take off).length = off := by simp [List.length_take]; omega
  conv => lhs; rw [h1]
  rw [ptsTo_append (by rw [List.length_take, List.length_drop]; omega), hlen]

private theorem fl_src_drop_bnd {srcPtr : BitVec 64} {bs : List (BitVec 8)} {off : Nat}
    (hoff : off ≤ bs.length) (hbnd : srcPtr.toNat + bs.length ≤ 2 ^ 64) :
    (srcPtr + BitVec.ofNat 64 off).toNat + (bs.drop off).length ≤ 2 ^ 64 := by
  have hdrop : (bs.drop off).length = bs.length - off := List.length_drop
  by_cases hlt : srcPtr.toNat + off < 2 ^ 64
  · have hoff_lt : off < 2 ^ 64 := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hoff_lt,
      Nat.mod_eq_of_lt hlt, hdrop]; omega
  · have hnil : (bs.drop off).length = 0 := by rw [hdrop]; omega
    have hlt64 := (srcPtr + BitVec.ofNat 64 off).isLt
    rw [hnil]; omega

private theorem fl_write_replacement_bytes {bufPtr : BitVec 64} {cap : Nat} {acc : List (BitVec 8)}
    {block : BitVec 64 → Nat → SepProp} {maxReq : Nat}
    (hcap : 0 < cap) (hfit : acc.length + 3 ≤ cap) (hreq : cap ≤ maxReq)
    (hne : bufPtr ≠ 0#64) (hal : bufPtr.toNat % 16 = 0)
    (hva : bufPtr.toNat + cap ≤ USER_VA_LIMIT) :
    ptsTo bufPtr .full acc ∗
    ptsTo (bufPtr + BitVec.ofNat 64 acc.length) .full [0xef#8, 0xbf#8] ∗
    ptsTo (bufPtr + BitVec.ofNat 64 acc.length + 2#64) .full [0xbd#8] ∗
    ptsToUninit (bufPtr + BitVec.ofNat 64 (acc.length + 3)) (cap - (acc.length + 3)) ∗
    block bufPtr cap ⊢
      RustVecU8BufOwn block cap bufPtr (acc ++ Pure.utf8ReplacementBytes) maxReq := by
  have hrep : ptsTo (bufPtr + BitVec.ofNat 64 acc.length) .full [0xef#8, 0xbf#8] ∗
      ptsTo (bufPtr + BitVec.ofNat 64 acc.length + 2#64) .full [0xbd#8] =
      ptsTo (bufPtr + BitVec.ofNat 64 acc.length) .full Pure.utf8ReplacementBytes := by
    change _ = ptsTo (bufPtr + BitVec.ofNat 64 acc.length) .full ([0xef#8, 0xbf#8] ++ [0xbd#8])
    rw [ptsTo_append (by decide)]; rfl
  refine Entails.trans (by sep_perm : _ ⊢
    ptsTo bufPtr .full acc ∗
    (ptsTo (bufPtr + BitVec.ofNat 64 acc.length) .full [0xef#8, 0xbf#8] ∗
     ptsTo (bufPtr + BitVec.ofNat 64 acc.length + 2#64) .full [0xbd#8]) ∗
    ptsToUninit (bufPtr + BitVec.ofNat 64 (acc.length + 3)) (cap - (acc.length + 3)) ∗
    block bufPtr cap) ?_
  rw [hrep]
  simpa [Pure.utf8ReplacementBytes_length, Nat.one_mul] using
    RustVecBufOwn.extend_bytes (block := block) (elemSize := 1) (cap := cap) (ptr := bufPtr)
      (bs := acc) (extra := Pure.utf8ReplacementBytes) (maxReq := maxReq)
      hcap (by simpa [Pure.utf8ReplacementBytes_length]) (by simpa) hne hal (by simpa)

private theorem fl_split_spare3 (p : BitVec 64) (n : Nat) (h3 : 3 ≤ n) (hn : n < 2 ^ 64) :
    ptsToUninit p n =
      (ptsToUninit p 2 ∗ ptsToUninit (p + 2#64) 1 ∗ ptsToUninit (p + 3#64) (n - 3)) := by
  have hn2 : n = 2 + (n - 2) := by omega
  have h1 : ptsToUninit p n = (ptsToUninit p 2 ∗ ptsToUninit (p + 2#64) (n - 2)) := by
    conv => lhs; rw [hn2, ptsToUninit_split p 2 (n - 2) (by omega)]
  have hn3 : n - 2 = 1 + (n - 3) := by omega
  have h2 : ptsToUninit (p + 2#64) (n - 2) =
      (ptsToUninit (p + 2#64) 1 ∗ ptsToUninit (p + 2#64 + 1#64) (n - 3)) := by
    conv => lhs; rw [hn3, ptsToUninit_split (p + 2#64) 1 (n - 3) (by omega)]
  have ha : p + 2#64 + 1#64 = p + 3#64 := fl_bv_aa p
  rw [h1, h2, ha]

private theorem fl_bv64_lt_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    decide (BitVec.ofNat 64 a < BitVec.ofNat 64 b) = decide (a < b) := by
  have ha' : (BitVec.ofNat 64 a).toNat = a := Nat.mod_eq_of_lt ha
  have hb' : (BitVec.ofNat 64 b).toNat = b := Nat.mod_eq_of_lt hb
  by_cases h : a < b <;> simp [BitVec.lt_def, ha', hb', h]

private theorem fl_bv64_le_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    decide (BitVec.ofNat 64 a ≤ BitVec.ofNat 64 b) = decide (a ≤ b) := by
  have ha' : (BitVec.ofNat 64 a).toNat = a := Nat.mod_eq_of_lt ha
  have hb' : (BitVec.ofNat 64 b).toNat = b := Nat.mod_eq_of_lt hb
  by_cases h : a ≤ b <;> simp [BitVec.le_def, ha', hb', h]

private theorem fl_bv64_sub {a b : Nat} (hle : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]
  omega

private theorem fl_bv64_add (a b : Nat) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

private theorem fl_rawVec_unpack {block : BitVec 64 → Nat → SepProp}
    {selfPtr bufPtr : BitVec 64} {cap : Nat} {acc : List (BitVec 8)} {maxReq : Nat}
    (hcap : 0 < cap) :
    RustRawVecAt block 1 selfPtr cap bufPtr acc maxReq ⊢
      ⌜acc.length ≤ cap ∧ cap ≤ maxReq ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
        bufPtr.toNat + cap ≤ USER_VA_LIMIT ∧ bufPtr.toNat + cap ≤ 2 ^ 64⌝ ∗
      ptsToU64 selfPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
      ptsTo bufPtr .full acc ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 acc.length) (cap - acc.length) ∗
      block bufPtr cap := by
  unfold RustRawVecAt; rw [RustVecBufOwn.pos_eq hcap]
  refine pure_sepConj_elim_left fun _ => ?_
  refine Entails.trans (by sep_perm : _ ⊢
      ⌜acc.length ≤ 1 * cap ∧ 1 * cap ≤ maxReq ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat < 2 ^ 63 ∧
        (0 < cap → bufPtr.toNat % 16 = 0 ∧ bufPtr.toNat + 1 * cap ≤ USER_VA_LIMIT ∧
          bufPtr.toNat + 1 * cap ≤ 2 ^ 64)⌝ ∗
      (ptsToU64 selfPtr .full (BitVec.ofNat 64 cap) ∗ ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
       ptsTo bufPtr .full acc ∗
       ptsToUninit (bufPtr + BitVec.ofNat 64 acc.length) (1 * cap - acc.length) ∗
       block bufPtr (1 * cap)))
    (pure_sepConj_elim_left fun ⟨hlen, hreq, hne, _, hok⟩ => ?_)
  obtain ⟨hal, hva, hbnd⟩ := hok hcap
  simp only [Nat.one_mul] at hlen hreq hal hva hbnd ⊢
  have hp : acc.length ≤ cap ∧ cap ≤ maxReq ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
      bufPtr.toNat + cap ≤ USER_VA_LIMIT ∧ bufPtr.toNat + cap ≤ 2 ^ 64 :=
    ⟨hlen, hreq, hne, hal, hva, hbnd⟩
  exact Entails.trans (pure_sepConj_intro_left hp (Entails.refl _)) (by sep_perm)

private theorem fl_rawVec_pack {block : BitVec 64 → Nat → SepProp}
    {selfPtr bufPtr : BitVec 64} {cap : Nat} {acc : List (BitVec 8)} {maxReq : Nat}
    (hself_nz : selfPtr ≠ 0#64) (hself_al : selfPtr.toNat % 8 = 0)
    (hself_bnd : selfPtr.toNat + 16 ≤ 2 ^ 64) :
    ptsToU64 selfPtr .full (BitVec.ofNat 64 cap) ∗
    ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
    RustVecU8BufOwn block cap bufPtr acc maxReq ⊢
      RustRawVecAt block 1 selfPtr cap bufPtr acc maxReq :=
  pure_sepConj_intro_left ⟨hself_nz, hself_al, hself_bnd⟩ (Entails.refl _)

private theorem fl_rawVec_repack {block : BitVec 64 → Nat → SepProp}
    {selfPtr bufPtr : BitVec 64} {cap : Nat} {acc : List (BitVec 8)} {maxReq : Nat}
    (hself_nz : selfPtr ≠ 0#64) (hself_al : selfPtr.toNat % 8 = 0)
    (hself_bnd : selfPtr.toNat + 16 ≤ 2 ^ 64)
    (hcap : 0 < cap) (hlen : acc.length ≤ cap) (hreq : cap ≤ maxReq)
    (hne : bufPtr ≠ 0#64) (hal : bufPtr.toNat % 16 = 0)
    (hva : bufPtr.toNat + cap ≤ USER_VA_LIMIT) (hbnd : bufPtr.toNat + cap ≤ 2 ^ 64) :
    ptsToU64 selfPtr .full (BitVec.ofNat 64 cap) ∗
    ptsToU64 (selfPtr + 8#64) .full bufPtr ∗
    ptsTo bufPtr .full acc ∗
    ptsToUninit (bufPtr + BitVec.ofNat 64 acc.length) (cap - acc.length) ∗
    block bufPtr cap ⊢
      RustRawVecAt block 1 selfPtr cap bufPtr acc maxReq := by
  refine Entails.trans ?_ (fl_rawVec_pack hself_nz hself_al hself_bnd)
  dsimp only [RustVecU8BufOwn]
  rw [RustVecBufOwn.pos_eq hcap]
  have hlt63 : bufPtr.toNat < 2 ^ 63 := AtomSep.ABI.Rust.user_va_lt_two_pow_63 hva
  have hp : acc.length ≤ 1 * cap ∧ 1 * cap ≤ maxReq ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat < 2 ^ 63 ∧
      (0 < cap → bufPtr.toNat % 16 = 0 ∧ bufPtr.toNat + 1 * cap ≤ USER_VA_LIMIT ∧
        bufPtr.toNat + 1 * cap ≤ 2 ^ 64) :=
    ⟨by simpa, by simpa, hne, hlt63, fun _ => ⟨hal, by simpa, by simpa⟩⟩
  refine Entails.trans (pure_sepConj_intro_left hp (Entails.refl _)) ?_
  simp only [Nat.one_mul]; sep_perm

private structure FlCtx {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {t : FromUtf8LossyTargets}
    (ops : FromUtf8LossyOps B onExit pl t) (plC : LinkPlacement)
    (ctx : SepProp) (rb0 : MachineRegs) (sretPtr srcPtr : BitVec 64)
    (bs : List (BitVec 8)) : Prop where
  code : ctx ⊢ CodeAtomLoaded flCanonAtom plC
  ops_ctx : ctx ⊢ ops.rawVec.Ctx
  ven : ∀ o, plC.veneerAt flCanonAtom.id o = none
  sym_uc : plC.symAddr flSymUtf8Chunks = pl.resolveTarget t.utf8ChunksNext 0
  sym_mc : plC.symAddr flSymMemcpy = pl.resolveTarget t.memcpy 0
  sym_dr : plC.symAddr flSymDoReserve = pl.resolveTarget t.doReserve 0
  sp_al : rb0.sp.toNat % 16 = 0
  sp_ge : 176 ≤ rb0.sp.toNat
  sret_nz : sretPtr ≠ 0#64
  sret_al : sretPtr.toNat % 8 = 0
  sret_bnd : sretPtr.toNat + 24 ≤ 2 ^ 64
  src_nz : srcPtr ≠ 0#64
  src_bnd : srcPtr.toNat + bs.length ≤ 2 ^ 64
  len_lt : bs.length < 2 ^ 63
  tab_bnd : ops.tabAddr.toNat + 256 ≤ 2 ^ 64
  zero_bnd : ops.zeroAddr.toNat + 1 ≤ 2 ^ 64

private abbrev flOwnedPost {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {t : FromUtf8LossyTargets}
    (ops : FromUtf8LossyOps B onExit pl t) (rb0 : MachineRegs)
    (sretPtr srcPtr : BitVec 64) (dqSrc : Dfrac) (bs : List (BitVec 8))
    (finalSt : LossyLoopState B) (maxReq : Nat) : BitVec 64 → SepProp :=
  fun pc' => ⌜pc' = rb0.x30⌝ ∗ ∃ₛ rb', ⌜CalleeSavedPreserved rb0 rb'⌝ ∗
    regsOwn rb' ∗
    StackBelow rb0.sp (176 + Nat.max ops.rawVec.allocStackNeed ops.reserveStackNeed) ∗
    (ptsTo ops.tabAddr ops.dqTab Pure.utf8WidthTabBytes ∗
     ptsTo ops.zeroAddr ops.dqZero [0#8] ∗
     ptsTo srcPtr dqSrc bs ∗
     (∃ₛ finalBuf : BitVec 64,
       RustCowStrAt ops.rawVec.Block sretPtr true finalSt.cap finalBuf
         (Pure.fromUtf8LossyBytes bs) dqSrc maxReq) ∗
     ops.rawVec.Heap finalSt.budget)

private abbrev flLoopState {B : Type} {onExit : ProcessOutcome → Prop}
    {pl : LinkPlacement} {t : FromUtf8LossyTargets}
    (ops : FromUtf8LossyOps B onExit pl t) (ctx : SepProp) (rb0 rb : MachineRegs)
    (sretPtr srcPtr : BitVec 64) (dqSrc : Dfrac) (bs : List (BitVec 8))
    (off : Nat) (acc : List (BitVec 8)) (cap : Nat) (bufPtr : BitVec 64)
    (lenSlot : Nat) (bCur : B) (maxReq : Nat) : SepProp :=
  ctx ∗ regsOwn rb ∗
  ptsToUninit sretPtr 24 ∗
  ptsToUninit (rb0.sp - 176#64) 8 ∗
  ptsToUninit (rb0.sp - 176#64 + 0x08#64) 16 ∗
  RustRawVecAt ops.rawVec.Block 1 (rb0.sp - 176#64 + 0x18#64) cap bufPtr acc maxReq ∗
  ptsToU64 (rb0.sp - 176#64 + 0x28#64) .full (BitVec.ofNat 64 lenSlot) ∗
  ptsToU64 (rb0.sp - 176#64 + 0x30#64) .full (srcPtr + BitVec.ofNat 64 off) ∗
  ptsToU64 (rb0.sp - 176#64 + 0x38#64) .full (BitVec.ofNat 64 (bs.drop off).length) ∗
  ptsToUninit (rb0.sp - 176#64 + 0x40#64) 32 ∗
  flSavedRegs (rb0.sp - 176#64) rb0 ∗
  StackBelow (rb0.sp - 176#64) (Nat.max ops.rawVec.allocStackNeed ops.reserveStackNeed) ∗
  ptsTo srcPtr dqSrc bs ∗
  ptsTo ops.tabAddr ops.dqTab Pure.utf8WidthTabBytes ∗
  ptsTo ops.zeroAddr ops.dqZero [0#8] ∗
  ops.rawVec.Heap bCur

/-- Owned-path exit block at `+0x178` (`ldur q0; ldr x8; str q0; str x8; b +0x1a0`). -/
private theorem fl_owned_exit_178 {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plC : LinkPlacement} {t : FromUtf8LossyTargets} {ctx : SepProp} [SepPersistent ctx]
    {ops : FromUtf8LossyOps B onExit pl t} {rb0 rb : MachineRegs}
    {sretPtr srcPtr bufPtr : BitVec 64} {dqSrc : Dfrac} {bs acc : List (BitVec 8)}
    {off cap maxReq : Nat} {bCur : B}
    (hc : FlCtx ops plC ctx rb0 sretPtr srcPtr bs)
    (hcap_pos : 0 < cap) (hcap_le : cap ≤ 2 ^ 62)
    (hacc_final : acc = Pure.fromUtf8LossyBytes bs)
    (hsp_rb : rb.sp = rb0.sp - 176#64) (hx19 : rb.x19 = sretPtr) (hcs_hi : flHiCs rb0 rb) :
    Reaches onExit (plC.atomAddr flCanonAtom.id + 0x178#64)
      (ctx ∗ regsOwn rb ∗
       ptsToUninit sretPtr 24 ∗ ptsToUninit (rb0.sp - 176#64) 8 ∗
       ptsToUninit (rb0.sp - 176#64 + 0x08#64) 16 ∗
       RustRawVecAt ops.rawVec.Block 1 (rb0.sp - 176#64 + 0x18#64) cap bufPtr acc maxReq ∗
       ptsToU64 (rb0.sp - 176#64 + 0x28#64) .full (BitVec.ofNat 64 acc.length) ∗
       ptsToU64 (rb0.sp - 176#64 + 0x30#64) .full (srcPtr + BitVec.ofNat 64 off) ∗
       ptsToU64 (rb0.sp - 176#64 + 0x30#64 + 8#64) .full 0#64 ∗
       ptsToU64 (rb0.sp - 176#64 + 0x40#64) .full 0#64 ∗
       ptsToUninit (rb0.sp - 176#64 + 0x40#64 + 8#64) 24 ∗
       flSavedRegs (rb0.sp - 176#64) rb0 ∗
       StackBelow (rb0.sp - 176#64) (Nat.max ops.rawVec.allocStackNeed ops.reserveStackNeed) ∗
       ptsTo srcPtr dqSrc bs ∗
       ptsTo ops.tabAddr ops.dqTab Pure.utf8WidthTabBytes ∗
       ptsTo ops.zeroAddr ops.dqZero [0#8] ∗ ops.rawVec.Heap bCur)
      (flOwnedPost ops rb0 sretPtr srcPtr dqSrc bs ⟨cap, acc.length, bCur⟩ maxReq) := by
  have _hcode := hc.code
  sep_apply fl_rawVec_unpack hcap_pos
  apply Reaches.assert_pure
    (φ := acc.length ≤ cap ∧ cap ≤ maxReq ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
      bufPtr.toNat + cap ≤ USER_VA_LIMIT ∧ bufPtr.toNat + cap ≤ 2 ^ 64) (by sep_frame)
  rintro ⟨hacc_le, hcap_req, hbuf_nz, hbuf_al, hbuf_va, hbuf_64⟩
  have hsret_split : ptsToUninit sretPtr 24 =
      (ptsToUninit sretPtr 16 ∗ ptsToUninit (sretPtr + 16#64) 8) :=
    ptsToUninit_split sretPtr 16 8 (by decide)
  sep_rw [hsret_split]
  sep_rw [rustRawVec_ptsToU64_pair_eq (rb0.sp - 176#64 + 0x18#64) (BitVec.ofNat 64 cap) bufPtr]
  norm_regs
  conv => arg 3; rw [hsp_rb, hx19]
  sym_steps to 0x1a0
  conv => arg 3; rw [AtomSep.Pure.leBytes128_append64 bufPtr (BitVec.ofNat 64 cap)]
  sep_rw [← rustRawVec_ptsToU64_pair_eq sretPtr (BitVec.ofNat 64 cap) bufPtr]
  sym_bupd ptsToU64_pair_reclaim_uninit (rb0.sp - 176#64 + 0x30#64) (srcPtr + BitVec.ofNat 64 off) 0#64
  sym_bupd fl_reclaim_chunkOut_none (rb0.sp - 176#64 + 0x40#64) 0#64
  sym_bupd fl_reclaim_pair (rb0.sp - 176#64 + 0x18#64) (BitVec.ofNat 64 cap) bufPtr
  sym_bupd fl_reclaim_u64 (rb0.sp - 176#64 + 0x28#64) (BitVec.ofNat 64 acc.length)
  have hcow : ptsToU64 sretPtr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (sretPtr + 8#64) .full bufPtr ∗
      ptsToU64 (sretPtr + 16#64) .full (BitVec.ofNat 64 acc.length) ∗
      ptsTo bufPtr .full acc ∗
      ptsToUninit (bufPtr + BitVec.ofNat 64 acc.length) (cap - acc.length) ∗
      ops.rawVec.Block bufPtr cap ⊢
      ∃ₛ finalBuf : BitVec 64,
        RustCowStrAt ops.rawVec.Block sretPtr true cap finalBuf
          (Pure.fromUtf8LossyBytes bs) dqSrc maxReq := by
    refine Entails.trans ?_ (sepExists_intro
      (fun b => RustCowStrAt ops.rawVec.Block sretPtr true cap b (Pure.fromUtf8LossyBytes bs) dqSrc maxReq)
      bufPtr)
    rw [← hacc_final]; unfold RustCowStrAt; simp only [↓reduceIte]
    refine pure_sepConj_intro_left (by omega : cap < 2 ^ 63) ?_
    refine Entails.trans ?_ (rustStringAtPtr_of_vecU8 (hacc_final ▸ Pure.validUtf8_fromUtf8LossyBytes bs))
    unfold RustVecU8AtPtr RustVecAtPtr
    refine pure_sepConj_intro_left ⟨hc.sret_nz, hc.sret_al, hc.sret_bnd, by omega⟩ ?_
    rw [RustVecBufOwn.pos_eq hcap_pos]
    have hlt63 : bufPtr.toNat < 2 ^ 63 := AtomSep.ABI.Rust.user_va_lt_two_pow_63 hbuf_va
    have hp : acc.length ≤ 1 * cap ∧ 1 * cap ≤ maxReq ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat < 2 ^ 63 ∧
        (0 < cap → bufPtr.toNat % 16 = 0 ∧ bufPtr.toNat + 1 * cap ≤ USER_VA_LIMIT ∧
          bufPtr.toNat + 1 * cap ≤ 2 ^ 64) :=
      ⟨by simpa, by simpa, hbuf_nz, hlt63, fun _ => ⟨hbuf_al, by simpa, by simpa⟩⟩
    refine Entails.trans (pure_sepConj_intro_left hp (Entails.refl _)) ?_
    simp only [Nat.one_mul]; sep_perm
  sep_apply hcow
  sym_bind_regs rbE
  have h_ep := fl_epilogue_1a0 (onExit := onExit)
    (stackRem := Nat.max ops.rawVec.allocStackNeed ops.reserveStackNeed)
    (R := ptsTo srcPtr dqSrc bs ∗ ptsTo ops.tabAddr ops.dqTab Pure.utf8WidthTabBytes ∗
          ptsTo ops.zeroAddr ops.dqZero [0#8] ∗ ops.rawVec.Heap bCur ∗
          ∃ₛ finalBuf : BitVec 64,
            RustCowStrAt ops.rawVec.Block sretPtr true cap finalBuf
              (Pure.fromUtf8LossyBytes bs) dqSrc maxReq)
    hc.code hc.sp_al hc.sp_ge rfl (show flHiCs rb0 rbE from hcs_hi)
  exact Reaches.mono_pre (by sep_frame) (Reaches.mono_post (fun _ =>
    sepConj_mono_right _ (sepExists_mono fun _ => by dsimp only [flOwnedPost]; sep_frame)) h_ep)

/-- Owned-path replacement write at `+0x12c..+0x144` (`strh w24; strb w23; str x20; b +0x0cc`). -/
private theorem fl_owned_rep_12c {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plC : LinkPlacement} {t : FromUtf8LossyTargets} {ctx : SepProp} [SepPersistent ctx]
    {ops : FromUtf8LossyOps B onExit pl t} {rb0 rb : MachineRegs}
    {sretPtr srcPtr buf2 : BitVec 64} {dqSrc : Dfrac} {bs acc1 : List (BitVec 8)}
    {offNext cap2 maxReq : Nat} {b2 : B} {post : BitVec 64 → SepProp}
    (hc : FlCtx ops plC ctx rb0 sretPtr srcPtr bs)
    (hcap2_pos : 0 < cap2) (hfit2 : acc1.length + 3 ≤ cap2) (hcap2_le : cap2 ≤ 2 ^ 62)
    (hsp : rb.sp = rb0.sp - 176#64) (hx29 : rb.x29 = rb0.sp - 176#64 + 0x60#64)
    (hx19 : rb.x19 = sretPtr) (hx20 : rb.x20 = BitVec.ofNat 64 acc1.length)
    (hx23 : rb.x23 = 0xbd#64) (hx24 : rb.x24 = 0xbfef#64) (hcs_hi : flHiCs rb0 rb)
    (hcont : ∀ rbN : MachineRegs,
      rbN.sp = rb0.sp - 176#64 → rbN.x29 = rb0.sp - 176#64 + 0x60#64 → rbN.x19 = sretPtr →
      rbN.x20 = BitVec.ofNat 64 (acc1 ++ Pure.utf8ReplacementBytes).length →
      rbN.x23 = 0xbd#64 → rbN.x24 = 0xbfef#64 → flHiCs rb0 rbN →
      Reaches onExit (plC.atomAddr flCanonAtom.id + 0x0cc#64)
        (flLoopState ops ctx rb0 rbN sretPtr srcPtr dqSrc bs offNext
          (acc1 ++ Pure.utf8ReplacementBytes) cap2 buf2 (acc1 ++ Pure.utf8ReplacementBytes).length b2 maxReq)
        post) :
    Reaches onExit (plC.atomAddr flCanonAtom.id + 0x12c#64)
      (flLoopState ops ctx rb0 rb sretPtr srcPtr dqSrc bs offNext acc1 cap2 buf2 acc1.length b2 maxReq)
      post := by
  have _hcode := hc.code
  obtain ⟨_, _, hsp18_nz, hsp18_al, hsp18_bnd, _, _⟩ := fl_spF_bounds hc.sp_al hc.sp_ge
  have ha20 : rb0.sp - 176#64 + 0x18#64 + 8#64 = rb0.sp - 176#64 + 0x20#64 := fl_bv_aa _
  dsimp only [flLoopState]
  sep_apply fl_rawVec_unpack hcap2_pos
  apply Reaches.assert_pure
    (φ := acc1.length ≤ cap2 ∧ cap2 ≤ maxReq ∧ buf2 ≠ 0#64 ∧ buf2.toNat % 16 = 0 ∧
      buf2.toNat + cap2 ≤ USER_VA_LIMIT ∧ buf2.toNat + cap2 ≤ 2 ^ 64) (by sep_frame)
  rintro ⟨_, hcap2_req, hbuf2_nz, hbuf2_al, hbuf2_va, _⟩
  conv => arg 3; rw [ha20]
  sep_rw [fl_split_spare3 (buf2 + BitVec.ofNat 64 acc1.length) (cap2 - acc1.length) (by omega) (by omega)]
  have ha_rep2 : buf2 + BitVec.ofNat 64 acc1.length + 2#64 =
      buf2 + BitVec.ofNat 64 (acc1.length + 2) := by rw [BitVec.add_assoc, fl_bv64_add]
  have ha_rep3 : buf2 + BitVec.ofNat 64 acc1.length + 3#64 =
      buf2 + BitVec.ofNat 64 (acc1.length + 3) := by rw [BitVec.add_assoc, fl_bv64_add]
  conv => arg 3; rw [ha_rep2, ha_rep3]
  norm_regs
  conv => arg 3; rw [hsp, hx20, hx23, hx24]
  sym_steps to 0x0cc
  have hle16 : Arm64.leBytes16 (BitVec.truncate 16 (0xbfef#64)) = [0xef#8, 0xbf#8] := by decide
  have hle8 : [BitVec.truncate 8 (0xbd#64)] = [0xbd#8] := by decide
  have hsub_rep : cap2 - acc1.length - 3 = cap2 - (acc1.length + 3) := Nat.sub_sub _ _ _
  conv => arg 3; rw [← ha_rep2, hle16, hle8, hsub_rep]
  sep_apply fl_write_replacement_bytes (block := ops.rawVec.Block) (maxReq := maxReq)
    hcap2_pos hfit2 hcap2_req hbuf2_nz hbuf2_al hbuf2_va
  conv => arg 3; rw [← ha20]
  sep_apply fl_rawVec_pack hsp18_nz hsp18_al hsp18_bnd
  have hadd3 : BitVec.ofNat 64 acc1.length + 3#64 =
      BitVec.ofNat 64 (acc1 ++ Pure.utf8ReplacementBytes).length := by
    rw [List.length_append, Pure.utf8ReplacementBytes_length, fl_bv64_add]
  conv => arg 3; rw [hadd3]
  sym_bind_regs rbN
  exact Reaches.mono_pre (by dsimp only [flLoopState]; sep_frame)
    (hcont rbN rfl hx29 hx19 (by simp [rbN]) rfl rfl hcs_hi)

/-- Owned-path post-`v` merge at `+0x110` (updates `x20`, checks `inv == 0`, optionally reserves + writes U+FFFD). -/
private theorem fl_owned_after_v_110 {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plC : LinkPlacement} {t : FromUtf8LossyTargets} {ctx : SepProp} [SepPersistent ctx]
    {ops : FromUtf8LossyOps B onExit pl t} {rb0 rb1 : MachineRegs}
    {sretPtr srcPtr buf1 : BitVec 64} {dqSrc : Dfrac} {bs acc v inv : List (BitVec 8)}
    {offNext cap1 maxReq : Nat} {b1 : B} {post : BitVec 64 → SepProp}
    (hc : FlCtx ops plC ctx rb0 sretPtr srcPtr bs)
    (hcap1_pos : 0 < cap1) (hcap1_le : cap1 ≤ 2 ^ 62) (hinv_lt : inv.length < 2 ^ 64)
    (hres2 : inv.isEmpty = false → lossyReserveOk ops.rawVec b1 cap1 (acc.length + v.length) 3 maxReq)
    (hsp1 : rb1.sp = rb0.sp - 176#64) (hx29_1 : rb1.x29 = rb0.sp - 176#64 + 0x60#64)
    (hx19_1 : rb1.x19 = sretPtr) (hx20_1 : rb1.x20 = BitVec.ofNat 64 acc.length)
    (hx22_1 : rb1.x22 = BitVec.ofNat 64 v.length) (hx23_1 : rb1.x23 = 0xbd#64)
    (hx24_1 : rb1.x24 = 0xbfef#64) (hx25_1 : rb1.x25 = BitVec.ofNat 64 inv.length)
    (hcs1_hi : flHiCs rb0 rb1)
    (hcont_nil : inv.isEmpty = true → ∀ rbN : MachineRegs,
      rbN.sp = rb0.sp - 176#64 → rbN.x29 = rb0.sp - 176#64 + 0x60#64 → rbN.x19 = sretPtr →
      rbN.x20 = BitVec.ofNat 64 (acc ++ v).length → rbN.x23 = 0xbd#64 → rbN.x24 = 0xbfef#64 →
      flHiCs rb0 rbN →
      Reaches onExit (plC.atomAddr flCanonAtom.id + 0x0cc#64)
        (flLoopState ops ctx rb0 rbN sretPtr srcPtr dqSrc bs offNext (acc ++ v) cap1 buf1 (acc ++ v).length b1 maxReq)
        post)
    (hcont_rep : inv.isEmpty = false →
      ∀ (buf2 : BitVec 64) (rbN : MachineRegs),
        0 < lossyReserveCap cap1 (acc.length + v.length) 3 →
        lossyReserveCap cap1 (acc.length + v.length) 3 ≤ 2 ^ 62 →
        rbN.sp = rb0.sp - 176#64 → rbN.x29 = rb0.sp - 176#64 + 0x60#64 → rbN.x19 = sretPtr →
        rbN.x20 = BitVec.ofNat 64 ((acc ++ v) ++ Pure.utf8ReplacementBytes).length →
        rbN.x23 = 0xbd#64 → rbN.x24 = 0xbfef#64 → flHiCs rb0 rbN →
        Reaches onExit (plC.atomAddr flCanonAtom.id + 0x0cc#64)
          (flLoopState ops ctx rb0 rbN sretPtr srcPtr dqSrc bs offNext
            ((acc ++ v) ++ Pure.utf8ReplacementBytes)
            (lossyReserveCap cap1 (acc.length + v.length) 3) buf2
            ((acc ++ v) ++ Pure.utf8ReplacementBytes).length
            (lossyReserveBudget ops.rawVec b1 cap1 (acc.length + v.length) 3) maxReq)
          post) :
    Reaches onExit (plC.atomAddr flCanonAtom.id + 0x110#64)
      (flLoopState ops ctx rb0 rb1 sretPtr srcPtr dqSrc bs offNext (acc ++ v) cap1 buf1 acc.length b1 maxReq)
      post := by
  have _hcode := hc.code
  obtain ⟨_, _, hsp18_nz, hsp18_al, hsp18_bnd, _, _⟩ := fl_spF_bounds hc.sp_al hc.sp_ge
  have ha20 : rb0.sp - 176#64 + 0x18#64 + 8#64 = rb0.sp - 176#64 + 0x20#64 := fl_bv_aa _
  have hlen1 : (acc ++ v).length = acc.length + v.length := List.length_append
  dsimp only [flLoopState]
  norm_regs
  conv => arg 3; rw [hsp1, hx20_1, hx22_1, hx25_1]
  sym_steps to 0x118
  conv => arg 3; rw [fl_bv64_add]
  sym_branch hinv_z
  · have hinv_e : inv.isEmpty = true := List.isEmpty_iff_length_eq_zero.mpr (by
      have := congrArg BitVec.toNat (beq_iff_eq.mp hinv_z)
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hinv_lt] at this; exact this)
    sym_bind_regs rbN
    exact Reaches.mono_pre (by dsimp only [flLoopState]; rw [← hlen1]; sep_frame)
      (hcont_nil hinv_e rbN rfl hx29_1 hx19_1 (by simp [rbN, hlen1]) hx23_1 hx24_1 hcs1_hi)
  · have hinv_ne : inv.isEmpty = false := by
      cases inv with
      | nil => exfalso; simp at hinv_z
      | cons _ _ => rfl
    sep_apply fl_rawVec_unpack hcap1_pos
    apply Reaches.assert_pure
      (φ := (acc ++ v).length ≤ cap1 ∧ cap1 ≤ maxReq ∧ buf1 ≠ 0#64 ∧ buf1.toNat % 16 = 0 ∧
        buf1.toNat + cap1 ≤ USER_VA_LIMIT ∧ buf1.toNat + cap1 ≤ 2 ^ 64) (by sep_frame)
    rintro ⟨hacc1_le, hcap1_req, hbuf1_nz, hbuf1_al, hbuf1_va, hbuf1_64⟩
    sym_steps to 0x128
    have hsub2 : BitVec.ofNat 64 cap1 - BitVec.ofNat 64 (acc.length + v.length) =
        BitVec.ofNat 64 (cap1 - (acc.length + v.length)) := fl_bv64_sub (by omega) (by omega)
    conv => arg 3; rw [hsub2]
    let cap2 := lossyReserveCap cap1 (acc.length + v.length) 3
    let b2 := lossyReserveBudget ops.rawVec b1 cap1 (acc.length + v.length) 3
    sym_branch hls2
    · rw [fl_bv64_le_iff (by omega) (by decide)] at hls2
      have hlt2 : cap1 < acc.length + v.length + 3 := by have := of_decide_eq_true hls2; omega
      have hcap2_eq : cap2 = Pure.rawVecGrowCap cap1 (acc.length + v.length + 3) := by
        simp [cap2, lossyReserveCap, hlt2]
      have hb2_eq : b2 = ops.rawVec.afterGrow b1 1 cap1 cap2 := by
        simp [b2, lossyReserveBudget, hlt2, hcap2_eq]
      rcases hres2 hinv_ne hlt2 with ⟨hc2_req, hc2_62, hc2_can⟩
      have hc2_ge := (rawVecGrowCap_bounds cap1 (acc.length + v.length + 3)).1
      sep_apply fl_rawVec_repack (block := ops.rawVec.Block) hsp18_nz hsp18_al hsp18_bnd
        hcap1_pos hacc1_le hcap1_req hbuf1_nz hbuf1_al hbuf1_va hbuf1_64
      sym_steps to 0x16c
      have hdr_ok : AbiCallOk onExit (plC.symAddr flSymDoReserve) ctx
          { crateDoReserveU8PoolSpec ops.rawVec (rb0.sp - 176#64 + 0x18#64) buf1 cap1 (acc ++ v) b1 maxReq with
            stackNeed := ops.reserveStackNeed } := by
        rw [hc.sym_dr]; exact AbiCallOk.mono_ctx hc.ops_ctx (ops.do_reserve_ok _ _ _ _ _ _)
      have h3_toNat : (BitVec.zeroExtend 64 (BitVec.truncate 32 3#64)).toNat = 3 := rfl
      have harg_sum : (BitVec.ofNat 64 (acc.length + v.length)).toNat +
          (BitVec.zeroExtend 64 (BitVec.truncate 32 3#64)).toNat = acc.length + v.length + 3 := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), h3_toNat]
      have _hv16c : plC.veneerAt flCanonAtom.id 364 = none := hc.ven 364
      have hreq_dr : Pure.rawVecGrowCap cap1 ((BitVec.ofNat 64 (acc.length + v.length)).toNat +
          (BitVec.zeroExtend 64 (BitVec.truncate 32 3#64)).toNat) ≤ maxReq := by rw [harg_sum]; exact hc2_req
      have h62_dr : Pure.rawVecGrowCap cap1 ((BitVec.ofNat 64 (acc.length + v.length)).toNat +
          (BitVec.zeroExtend 64 (BitVec.truncate 32 3#64)).toNat) ≤ 2 ^ 62 := by rw [harg_sum]; exact hc2_62
      have hcan_dr : ops.rawVec.CanGrow b1 1 1 cap1 (Pure.rawVecGrowCap cap1
          ((BitVec.ofNat 64 (acc.length + v.length)).toNat +
           (BitVec.zeroExtend 64 (BitVec.truncate 32 3#64)).toNat)) := by rw [harg_sum]; exact hc2_can
      sym_call hdr_ok; sym_open_inv as ⟨buf2⟩
      have hgrow_eq : Pure.rawVecGrowCap cap1 ((BitVec.ofNat 64 (acc.length + v.length)).toNat +
          (BitVec.zeroExtend 64 (BitVec.truncate 32 3#64)).toNat) = cap2 := by rw [harg_sum, hcap2_eq]
      conv => arg 3; rw [hgrow_eq, ← hb2_eq]
      sym_steps to 0x12c
      sym_bind_regs rb2
      have hrep := fl_owned_rep_12c (rb := rb2) hc (by omega) (by omega) (by omega)
        rfl (by simp [rb2, hx29_1]) (by simp [rb2, hx19_1]) (by simp [rb2, hlen1])
        (by simp [rb2, hx23_1]) (by simp [rb2, hx24_1]) (flHiCs_step (rbNorm := rb2) hcs1_hi)
        (fun rbN => hcont_rep hinv_ne buf2 rbN (by omega) (by omega))
      exact Reaches.mono_pre (by dsimp only [flLoopState, cap2, b2]; rw [← hlen1]; sep_frame) hrep
    · rw [fl_bv64_le_iff (by omega) (by decide)] at hls2
      have hnot2 : ¬ cap1 < acc.length + v.length + 3 := by have := of_decide_eq_false hls2; omega
      have hcap2_eq : cap2 = cap1 := by simp [cap2, lossyReserveCap, hnot2]
      have hb2_eq : b2 = b1 := by simp [b2, lossyReserveBudget, hnot2]
      sep_apply fl_rawVec_repack (block := ops.rawVec.Block) hsp18_nz hsp18_al hsp18_bnd
        hcap1_pos hacc1_le hcap1_req hbuf1_nz hbuf1_al hbuf1_va hbuf1_64
      sym_bind_regs rb2
      have hrep := fl_owned_rep_12c (rb := rb2) hc (by omega) (by omega) (by omega)
        rfl (by simp [rb2, hx29_1]) (by simp [rb2, hx19_1]) (by simp [rb2, hlen1])
        (by simp [rb2, hx23_1]) (by simp [rb2, hx24_1]) (show flHiCs rb0 rb2 from hcs1_hi)
        (fun rbN => hcont_rep hinv_ne buf1 rbN (by omega) (by omega))
      dsimp only [cap2, b2] at hcap2_eq hb2_eq
      dsimp only [flLoopState] at hrep
      rw [hcap2_eq, hb2_eq] at hrep
      exact Reaches.mono_pre (by rw [← hlen1]; sep_frame) hrep

/-- Owned-path `memcpy` of `v` at `+0x0fc..+0x110`, jumping directly into `fl_owned_after_v_110`. -/
private theorem fl_owned_memcpy_0fc {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plC : LinkPlacement} {t : FromUtf8LossyTargets} {ctx : SepProp} [SepPersistent ctx]
    {ops : FromUtf8LossyOps B onExit pl t} {rb0 rbM : MachineRegs}
    {sretPtr srcPtr buf1 : BitVec 64} {dqSrc : Dfrac} {bs acc v inv : List (BitVec 8)}
    {off offNext cap1 maxReq : Nat} {b1 : B} {post : BitVec 64 → SepProp}
    (hc : FlCtx ops plC ctx rb0 sretPtr srcPtr bs)
    (hoff : off ≤ bs.length) (hv_le : v.length ≤ (bs.drop off).length)
    (hv_take : (bs.drop off).take v.length = v)
    (hcap1_pos : 0 < cap1) (hcap1_le : cap1 ≤ 2 ^ 62) (hfit1 : acc.length + v.length ≤ cap1)
    (hspM : rbM.sp = rb0.sp - 176#64) (hx29M : rbM.x29 = rb0.sp - 176#64 + 0x60#64)
    (hx19M : rbM.x19 = sretPtr) (hx20M : rbM.x20 = BitVec.ofNat 64 acc.length)
    (hx21M : rbM.x21 = srcPtr + BitVec.ofNat 64 off)
    (hx22M : rbM.x22 = BitVec.ofNat 64 v.length) (hx23M : rbM.x23 = 0xbd#64)
    (hx24M : rbM.x24 = 0xbfef#64) (hx25M : rbM.x25 = BitVec.ofNat 64 inv.length)
    (hcsM_hi : flHiCs rb0 rbM)
    (hcont : ∀ rb1 : MachineRegs,
      rb1.sp = rb0.sp - 176#64 → rb1.x29 = rb0.sp - 176#64 + 0x60#64 → rb1.x19 = sretPtr →
      rb1.x20 = BitVec.ofNat 64 acc.length → rb1.x22 = BitVec.ofNat 64 v.length →
      rb1.x23 = 0xbd#64 → rb1.x24 = 0xbfef#64 → rb1.x25 = BitVec.ofNat 64 inv.length →
      flHiCs rb0 rb1 →
      Reaches onExit (plC.atomAddr flCanonAtom.id + 0x110#64)
        (flLoopState ops ctx rb0 rb1 sretPtr srcPtr dqSrc bs offNext (acc ++ v) cap1 buf1 acc.length b1 maxReq)
        post) :
    Reaches onExit (plC.atomAddr flCanonAtom.id + 0x0fc#64)
      (flLoopState ops ctx rb0 rbM sretPtr srcPtr dqSrc bs offNext acc cap1 buf1 acc.length b1 maxReq)
      post := by
  have _hcode := hc.code
  obtain ⟨_, _, hsp18_nz, hsp18_al, hsp18_bnd, _, _⟩ := fl_spF_bounds hc.sp_al hc.sp_ge
  have ha20 : rb0.sp - 176#64 + 0x18#64 + 8#64 = rb0.sp - 176#64 + 0x20#64 := fl_bv_aa _
  have hrem_len : (bs.drop off).length = bs.length - off := List.length_drop
  have hrem_bnd : (srcPtr + BitVec.ofNat 64 off).toNat + (bs.drop off).length ≤ 2 ^ 64 :=
    fl_src_drop_bnd hoff hc.src_bnd
  dsimp only [flLoopState]
  sep_apply fl_rawVec_unpack hcap1_pos
  apply Reaches.assert_pure
    (φ := acc.length ≤ cap1 ∧ cap1 ≤ maxReq ∧ buf1 ≠ 0#64 ∧ buf1.toNat % 16 = 0 ∧
      buf1.toNat + cap1 ≤ USER_VA_LIMIT ∧ buf1.toNat + cap1 ≤ 2 ^ 64) (by sep_frame)
  rintro ⟨_, hcap1_req, hbuf1_nz, hbuf1_al, hbuf1_va, _⟩
  conv => arg 3; rw [ha20]
  norm_regs
  conv => arg 3; rw [hspM, hx29M, hx19M, hx20M, hx21M, hx22M, hx23M, hx24M, hx25M]
  sym_steps to 0x10c
  have hsp_split : ptsToUninit (buf1 + BitVec.ofNat 64 acc.length) (cap1 - acc.length) =
      (ptsToUninit (buf1 + BitVec.ofNat 64 acc.length) v.length ∗
       ptsToUninit (buf1 + BitVec.ofNat 64 (acc.length + v.length)) (cap1 - (acc.length + v.length))) := by
    have ha_av : buf1 + BitVec.ofNat 64 acc.length + BitVec.ofNat 64 v.length =
        buf1 + BitVec.ofNat 64 (acc.length + v.length) := by rw [BitVec.add_assoc, fl_bv64_add]
    rw [show cap1 - acc.length = v.length + (cap1 - (acc.length + v.length)) by omega,
      ptsToUninit_split _ v.length (cap1 - (acc.length + v.length)) (by omega), ha_av]
  sep_rw [hsp_split]
  sep_rw [fl_src_split (dq := dqSrc) hoff hc.src_bnd]
  have hsrc_v : ptsTo (srcPtr + BitVec.ofNat 64 off) dqSrc (bs.drop off) =
      (ptsTo (srcPtr + BitVec.ofNat 64 off) dqSrc v ∗
       ptsTo (srcPtr + BitVec.ofNat 64 off + BitVec.ofNat 64 v.length) dqSrc ((bs.drop off).drop v.length)) := by
    simpa [hv_take] using fl_src_split (dq := dqSrc) (bs := bs.drop off) (off := v.length) hv_le hrem_bnd
  sep_rw [hsrc_v]
  have hmc_ok : AbiCallOk onExit (plC.symAddr flSymMemcpy) ctx (memcpyUninitSpec dqSrc v) := by
    rw [hc.sym_mc]; exact AbiCallOk.mono_ctx hc.ops_ctx (ops.memcpy_ok dqSrc v)
  have hv_toNat : v.length = (BitVec.ofNat 64 v.length).toNat := by
    have := hc.len_lt; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have _hv10c : plC.veneerAt flCanonAtom.id 268 = none := hc.ven 268
  have hpre_mc : v.length = (BitVec.ofNat 64 v.length).toNat ∧
      (buf1 + BitVec.ofNat 64 acc.length).toNat + (BitVec.ofNat 64 v.length).toNat ≤ 2 ^ 64 ∧
      (srcPtr + BitVec.ofNat 64 off).toNat + (BitVec.ofNat 64 v.length).toNat ≤ 2 ^ 64 := by
    refine ⟨hv_toNat, ?_, ?_⟩
    · have hlim : USER_VA_LIMIT < 2 ^ 64 := by decide
      rw [← hv_toNat, BitVec.toNat_add, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
    · rw [← hv_toNat]; omega
  sym_call hmc_ok
  sep_rw [← hsrc_v]
  sep_rw [← fl_src_split (dq := dqSrc) hoff hc.src_bnd]
  have hext := RustVecBufOwn.extend_bytes (block := ops.rawVec.Block) (elemSize := 1)
    (cap := cap1) (ptr := buf1) (bs := acc) (extra := v) (maxReq := maxReq)
    hcap1_pos (by simpa) (by simpa) hbuf1_nz hbuf1_al (by simpa)
  simp only [Nat.one_mul] at hext
  sep_apply hext
  conv => arg 3; rw [← ha20]
  sep_apply fl_rawVec_pack hsp18_nz hsp18_al hsp18_bnd
  sym_bind_regs rb1
  exact Reaches.mono_pre (by dsimp only [flLoopState]; sep_frame)
    (hcont rb1 rfl rfl rfl rfl rfl rfl rfl rfl (flHiCs_step (rbNorm := rb1) hcsM_hi))

/-- Owned-path loop at `+0x0cc` by strong induction on `(bs.drop off).length`. -/
private theorem fl_owned_loop_0cc {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plC : LinkPlacement} {t : FromUtf8LossyTargets} {ctx : SepProp} [SepPersistent ctx]
    {ops : FromUtf8LossyOps B onExit pl t} {rb0 : MachineRegs}
    {sretPtr srcPtr : BitVec 64} {dqSrc : Dfrac} {bs : List (BitVec 8)} {maxReq : Nat}
    (hc : FlCtx ops plC ctx rb0 sretPtr srcPtr bs) :
    ∀ (remLen off : Nat) (acc : List (BitVec 8)) (cap : Nat) (bufPtr : BitVec 64)
      (bCur : B) (rb : MachineRegs),
      remLen = (bs.drop off).length → off ≤ bs.length →
      0 < cap → cap ≤ 2 ^ 62 →
      acc ++ Pure.fromUtf8LossyBytes (bs.drop off) = Pure.fromUtf8LossyBytes bs →
      lossyLoopCanRun ops.rawVec ⟨cap, acc.length, bCur⟩ (bs.drop off) maxReq →
      rb.sp = rb0.sp - 176#64 → rb.x29 = rb0.sp - 176#64 + 0x60#64 → rb.x19 = sretPtr →
      rb.x20 = BitVec.ofNat 64 acc.length → rb.x23 = 0xbd#64 → rb.x24 = 0xbfef#64 →
      flHiCs rb0 rb →
      Reaches onExit (plC.atomAddr flCanonAtom.id + 0x0cc#64)
        (flLoopState ops ctx rb0 rb sretPtr srcPtr dqSrc bs off acc cap bufPtr acc.length bCur maxReq)
        (flOwnedPost ops rb0 sretPtr srcPtr dqSrc bs
          (lossyLoopFinalState ops.rawVec ⟨cap, acc.length, bCur⟩ (bs.drop off)) maxReq) := by
  have _hcode := hc.code
  obtain ⟨_, _, hsp18_nz, hsp18_al, hsp18_bnd, hsp30_bnd, hsp40_bnd⟩ := fl_spF_bounds hc.sp_al hc.sp_ge
  have ha40 : rb0.sp - 176#64 + 0x60#64 - 0x20#64 = rb0.sp - 176#64 + 0x40#64 := fl_bv_as _
  have ha48 : rb0.sp - 176#64 + 0x60#64 - 0x18#64 = rb0.sp - 176#64 + 0x40#64 + 8#64 := fl_bv_asa _
  have ha58 : rb0.sp - 176#64 + 0x60#64 - 0x08#64 = rb0.sp - 176#64 + 0x40#64 + 24#64 := fl_bv_asa _
  have ha38 : rb0.sp - 176#64 + 0x30#64 + 8#64 = rb0.sp - 176#64 + 0x38#64 := fl_bv_aa _
  intro remLen
  induction remLen using Nat.strongRecOn with
  | ind remLen ih =>
    intro off acc cap bufPtr bCur rb hremLen hoff hcap_pos hcap_le hacc_eq hcan
      hsp_rb hx29 hx19 hx20 hx23 hx24 hcs_hi
    let rem := bs.drop off
    have hrem_len : rem.length = bs.length - off := List.length_drop
    have hrem_lt63 : rem.length < 2 ^ 63 := by have := hc.len_lt; omega
    have hrem_bnd : (srcPtr + BitVec.ofNat 64 off).toNat + rem.length ≤ 2 ^ 64 :=
      fl_src_drop_bnd hoff hc.src_bnd
    have hnext_ok : AbiCallOk onExit (plC.symAddr flSymUtf8Chunks) ctx
        (utf8ChunksNextSpec (rb0.sp - 176#64 + 0x40#64) (rb0.sp - 176#64 + 0x30#64)
          (srcPtr + BitVec.ofNat 64 off) ops.tabAddr ops.zeroAddr dqSrc ops.dqTab ops.dqZero rem) := by
      rw [hc.sym_uc]; exact AbiCallOk.mono_ctx hc.ops_ctx (ops.utf8_chunks_next_ok _ _ _ dqSrc rem)
    dsimp only [flLoopState]
    norm_regs
    conv => arg 3; rw [hsp_rb, hx29, hx19, hx20, hx23, hx24]
    sym_steps to 0x0d4
    conv => arg 3; rw [ha40]
    sep_rw [fl_src_split hoff hc.src_bnd]
    have _hv0d4 : plC.veneerAt flCanonAtom.id 212 = none := hc.ven 212
    have hpre_uc : rb0.sp - 176#64 + 0x40#64 = rb0.sp - 176#64 + 0x40#64 ∧
        rb0.sp - 176#64 + 0x30#64 = rb0.sp - 176#64 + 0x30#64 ∧
        rem.length < 2 ^ 63 ∧ (srcPtr + BitVec.ofNat 64 off).toNat + rem.length ≤ 2 ^ 64 ∧
        (rb0.sp - 176#64 + 0x40#64).toNat + 32 ≤ 2 ^ 64 ∧
        (rb0.sp - 176#64 + 0x30#64).toNat + 16 ≤ 2 ^ 64 ∧
        ops.tabAddr.toNat + 256 ≤ 2 ^ 64 ∧ ops.zeroAddr.toNat + 1 ≤ 2 ^ 64 :=
      ⟨rfl, rfl, hrem_lt63, hrem_bnd, hsp40_bnd, hsp30_bnd, hc.tab_bnd, hc.zero_bnd⟩
    sym_call hnext_ok
    have hcsU_hi := flHiCs_next hcs_hi
    sep_rw [← fl_src_split (dq := dqSrc) hoff hc.src_bnd]
    cases hnext : Pure.utf8ChunkNext rem with
    | none =>
      have hrem_nil : rem = [] := Pure.utf8ChunkNext_eq_none_iff.mp hnext
      have hout_eq : utf8ChunksNextOut (rb0.sp - 176#64 + 0x40#64) (rb0.sp - 176#64 + 0x30#64)
          (srcPtr + BitVec.ofNat 64 off) rem =
          (ptsToU64 (rb0.sp - 176#64 + 0x30#64) .full (srcPtr + BitVec.ofNat 64 off) ∗
           ptsToU64 (rb0.sp - 176#64 + 0x30#64 + 8#64) .full 0#64 ∗
           ptsToU64 (rb0.sp - 176#64 + 0x40#64) .full 0#64 ∗
           ptsToUninit (rb0.sp - 176#64 + 0x40#64 + 8#64) 24) := by unfold utf8ChunksNextOut; rw [hnext]
      rw [lossyLoopFinalState_none ops.rawVec _ hnext]
      sep_rw [hout_eq]
      sym_steps to 0x0dc
      sym_branch hcbz
      sym_bind_regs rbEx
      have hex := fl_owned_exit_178 (rb := rbEx) (bufPtr := bufPtr) (dqSrc := dqSrc) (off := off)
        (maxReq := maxReq) (bCur := bCur) hc hcap_pos hcap_le
        (by simpa [rem, hrem_nil, Pure.fromUtf8LossyBytes_nil] using hacc_eq) rfl rfl
        (show flHiCs rb0 rbEx from hcsU_hi)
      exact Reaches.mono_pre (by sep_frame) hex
    | some triple =>
      rcases triple with ⟨v, inv, rest⟩
      have hrem_ne : rem ≠ [] := fun h0 => by rw [h0, Pure.utf8ChunkNext_nil] at hnext; cases hnext
      have hrem_pos : 0 < rem.length := List.length_pos_iff.mpr hrem_ne
      have hremPtr_nz : srcPtr + BitVec.ofNat 64 off ≠ 0#64 := by
        intro h0; have h0n := congrArg BitVec.toNat h0; have := hc.src_bnd; have := hc.len_lt
        have hsrc_pos : 0 < srcPtr.toNat := by
          cases h : srcPtr.toNat with
          | zero => exfalso; exact hc.src_nz (BitVec.eq_of_toNat_eq (by simpa using h))
          | succ _ => omega
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at h0n
        change _ = 0 at h0n; omega
      have hrest_lt := Pure.utf8ChunkNext_rest_length_lt hnext
      have hrest_lt' : rest.length < remLen := by rw [hremLen]; exact hrest_lt
      have hconcat := Pure.utf8ChunkNext_concat hnext
      have hlens : v.length + inv.length + rest.length = rem.length := by
        simpa [List.length_append, Nat.add_assoc] using congrArg List.length hconcat
      let offNext := off + (v.length + inv.length)
      have hoff_next : offNext ≤ bs.length := by dsimp only [offNext]; omega
      have hv_le_drop : v.length ≤ (bs.drop off).length := by
        change v.length ≤ rem.length; omega
      have hdrop_next : bs.drop offNext = rest := by
        have h1 : bs.drop offNext = rem.drop (v.length + inv.length) := by simp [offNext, rem, List.drop_drop]
        rw [h1, ← hconcat, List.drop_left' (by simp)]
      have hv_drop : (bs.drop off).take v.length = v := by
        change rem.take v.length = v; rw [← hconcat, List.append_assoc, List.take_left' rfl]
      have hout_eq : utf8ChunksNextOut (rb0.sp - 176#64 + 0x40#64) (rb0.sp - 176#64 + 0x30#64)
          (srcPtr + BitVec.ofNat 64 off) rem =
          (ptsToU64 (rb0.sp - 176#64 + 0x30#64) .full (srcPtr + BitVec.ofNat 64 off + BitVec.ofNat 64 (v.length + inv.length)) ∗
           ptsToU64 (rb0.sp - 176#64 + 0x30#64 + 8#64) .full (BitVec.ofNat 64 rest.length) ∗
           ptsToU64 (rb0.sp - 176#64 + 0x40#64) .full (srcPtr + BitVec.ofNat 64 off) ∗
           ptsToU64 (rb0.sp - 176#64 + 0x40#64 + 8#64) .full (BitVec.ofNat 64 v.length) ∗
           ptsToU64 (rb0.sp - 176#64 + 0x40#64 + 16#64) .full (srcPtr + BitVec.ofNat 64 off + BitVec.ofNat 64 v.length) ∗
           ptsToU64 (rb0.sp - 176#64 + 0x40#64 + 24#64) .full (BitVec.ofNat 64 inv.length)) := by
        unfold utf8ChunksNextOut; rw [hnext]
      rw [lossyLoopFinalState_some ops.rawVec _ hnext]
      rw [lossyLoopCanRun_some ops.rawVec _ maxReq hnext] at hcan
      dsimp only [] at hcan ⊢
      rcases hcan with ⟨hres1_ok, hcan_after_v⟩
      sep_rw [hout_eq]
      have hiter_adv : srcPtr + BitVec.ofNat 64 off + BitVec.ofNat 64 (v.length + inv.length) =
          srcPtr + BitVec.ofNat 64 offNext := by rw [BitVec.add_assoc, fl_bv64_add]
      conv => arg 3; rw [ha38, hiter_adv]
      sep_apply fl_rawVec_unpack hcap_pos
      apply Reaches.assert_pure
        (φ := acc.length ≤ cap ∧ cap ≤ maxReq ∧ bufPtr ≠ 0#64 ∧ bufPtr.toNat % 16 = 0 ∧
          bufPtr.toNat + cap ≤ USER_VA_LIMIT ∧ bufPtr.toNat + cap ≤ 2 ^ 64) (by sep_frame)
      rintro ⟨hacc_le, hcap_req, hbuf_nz, hbuf_al, hbuf_va, hbuf_64⟩
      sym_steps to 0x0dc
      sym_branch hcbz
      · exfalso; exact hremPtr_nz (beq_iff_eq.mp hcbz)
      · sym_steps to 0x0f4
        sym_bupd fl_reclaim_chunkOut_some (rb0.sp - 176#64 + 0x40#64) (srcPtr + BitVec.ofNat 64 off)
          (BitVec.ofNat 64 v.length) (srcPtr + BitVec.ofNat 64 off + BitVec.ofNat 64 v.length)
          (BitVec.ofNat 64 inv.length)
        sep_apply fl_rawVec_repack (block := ops.rawVec.Block) hsp18_nz hsp18_al hsp18_bnd
          hcap_pos hacc_le hcap_req hbuf_nz hbuf_al hbuf_va hbuf_64
        have hsub1 : BitVec.ofNat 64 cap - BitVec.ofNat 64 acc.length = BitVec.ofNat 64 (cap - acc.length) :=
          fl_bv64_sub hacc_le (by omega)
        conv => arg 3; rw [hsub1]
        let cap1 := lossyReserveCap cap acc.length v.length
        let b1 := lossyReserveBudget ops.rawVec bCur cap acc.length v.length
        have hstep_eq := Pure.fromUtf8LossyBytes_step hnext
        have hlen1 : (acc ++ v).length = acc.length + v.length := List.length_append
        have hgo_110 : ∀ (buf1 : BitVec 64) (rb1 : MachineRegs),
            0 < cap1 → cap1 ≤ 2 ^ 62 →
            rb1.sp = rb0.sp - 176#64 → rb1.x29 = rb0.sp - 176#64 + 0x60#64 → rb1.x19 = sretPtr →
            rb1.x20 = BitVec.ofNat 64 acc.length → rb1.x22 = BitVec.ofNat 64 v.length →
            rb1.x23 = 0xbd#64 → rb1.x24 = 0xbfef#64 → rb1.x25 = BitVec.ofNat 64 inv.length →
            flHiCs rb0 rb1 →
            Reaches onExit (plC.atomAddr flCanonAtom.id + 0x110#64)
              (flLoopState ops ctx rb0 rb1 sretPtr srcPtr dqSrc bs offNext (acc ++ v) cap1 buf1 acc.length b1 maxReq)
              (flOwnedPost ops rb0 sretPtr srcPtr dqSrc bs
                (lossyLoopFinalState ops.rawVec
                  (if inv.isEmpty then ⟨cap1, acc.length + v.length, b1⟩
                   else ⟨lossyReserveCap cap1 (acc.length + v.length) 3, acc.length + v.length + 3,
                         lossyReserveBudget ops.rawVec b1 cap1 (acc.length + v.length) 3⟩) rest) maxReq) := by
          intro buf1 rb1 hc1p hc1l h1 h2 h3 h4 h5 h6 h7 h8 h9
          refine fl_owned_after_v_110 hc hc1p hc1l (by omega)
            (fun hne => by simp only [hne, Bool.false_eq_true, ↓reduceIte] at hcan_after_v; exact hcan_after_v.1)
            h1 h2 h3 h4 h5 h6 h7 h8 h9 ?_ ?_
          · intro he rbN hs1 hs2 hs3 hs4 hs5 hs6 hcsN
            simp only [he, ↓reduceIte] at hcan_after_v hstep_eq ⊢
            conv => arg 4; rw [← hdrop_next, ← hlen1]
            exact ih rest.length hrest_lt' offNext (acc ++ v) cap1 buf1 b1 rbN
              (by rw [hdrop_next]) hoff_next hc1p hc1l
              (by rw [hdrop_next]; simpa [rem, List.append_assoc, hstep_eq] using hacc_eq)
              (by rw [hdrop_next, hlen1]; exact hcan_after_v) hs1 hs2 hs3 hs4 hs5 hs6 hcsN
          · intro hne buf2 rbN hc2p hc2l hs1 hs2 hs3 hs4 hs5 hs6 hcsN
            simp only [hne, Bool.false_eq_true, ↓reduceIte] at hcan_after_v hstep_eq ⊢
            have hlen2 : ((acc ++ v) ++ Pure.utf8ReplacementBytes).length = acc.length + v.length + 3 := by
              simp [Pure.utf8ReplacementBytes_length, Nat.add_assoc]
            conv => arg 4; rw [← hdrop_next, ← hlen2]
            exact ih rest.length hrest_lt' offNext ((acc ++ v) ++ Pure.utf8ReplacementBytes)
              (lossyReserveCap cap1 (acc.length + v.length) 3) buf2
              (lossyReserveBudget ops.rawVec b1 cap1 (acc.length + v.length) 3) rbN
              (by rw [hdrop_next]) hoff_next hc2p hc2l
              (by rw [hdrop_next]; simpa [rem, List.append_assoc, hstep_eq] using hacc_eq)
              (by rw [hdrop_next, hlen2]; exact hcan_after_v.2) hs1 hs2 hs3 hs4 hs5 hs6 hcsN
        sym_branch hhi1
        · rw [fl_bv64_lt_iff (by omega) (by omega)] at hhi1
          have hlt1 : cap < acc.length + v.length := by have := of_decide_eq_true hhi1; omega
          have hcap1_eq : cap1 = Pure.rawVecGrowCap cap (acc.length + v.length) := by
            simp [cap1, lossyReserveCap, hlt1]
          have hb1_eq : b1 = ops.rawVec.afterGrow bCur 1 cap cap1 := by
            simp [b1, lossyReserveBudget, hlt1, hcap1_eq]
          rcases hres1_ok hlt1 with ⟨hc1_req, hc1_62, hc1_can⟩
          have hc1_ge := (rawVecGrowCap_bounds cap (acc.length + v.length)).1
          sym_steps to 0x154
          have hdr_ok : AbiCallOk onExit (plC.symAddr flSymDoReserve) ctx
              { crateDoReserveU8PoolSpec ops.rawVec (rb0.sp - 176#64 + 0x18#64) bufPtr cap acc bCur maxReq with
                stackNeed := ops.reserveStackNeed } := by
            rw [hc.sym_dr]; exact AbiCallOk.mono_ctx hc.ops_ctx (ops.do_reserve_ok _ _ _ _ _ _)
          have harg_sum : (BitVec.ofNat 64 acc.length).toNat + (BitVec.ofNat 64 v.length).toNat =
              acc.length + v.length := by
            rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
          have _hv154 : plC.veneerAt flCanonAtom.id 340 = none := hc.ven 340
          have hreq_dr : Pure.rawVecGrowCap cap ((BitVec.ofNat 64 acc.length).toNat +
              (BitVec.ofNat 64 v.length).toNat) ≤ maxReq := by rw [harg_sum]; exact hc1_req
          have h62_dr : Pure.rawVecGrowCap cap ((BitVec.ofNat 64 acc.length).toNat +
              (BitVec.ofNat 64 v.length).toNat) ≤ 2 ^ 62 := by rw [harg_sum]; exact hc1_62
          have hcan_dr : ops.rawVec.CanGrow bCur 1 1 cap
              (Pure.rawVecGrowCap cap ((BitVec.ofNat 64 acc.length).toNat + (BitVec.ofNat 64 v.length).toNat)) := by
            rw [harg_sum]; exact hc1_can
          sym_call hdr_ok; sym_open_inv as ⟨buf1⟩
          have hcsR_hi := flHiCs_next hcsU_hi
          have hgrow_eq : Pure.rawVecGrowCap cap
              ((BitVec.ofNat 64 acc.length).toNat + (BitVec.ofNat 64 v.length).toNat) = cap1 := by
            rw [harg_sum, hcap1_eq]
          conv => arg 3; rw [hgrow_eq, ← hb1_eq]
          sym_steps to 0x0fc
          sym_bind_regs rbM
          have hmc := fl_owned_memcpy_0fc (rbM := rbM) hc hoff hv_le_drop hv_drop (by omega) (by omega) (by omega)
            rfl rfl rfl rfl rfl rfl rfl rfl rfl (show flHiCs rb0 rbM from hcsR_hi)
            (hgo_110 buf1 · (by omega) (by omega))
          exact Reaches.mono_pre (by dsimp only [flLoopState]; rw [← hdrop_next]; sep_frame) hmc
        · rw [fl_bv64_lt_iff (by omega) (by omega)] at hhi1
          have hnot1 : ¬ cap < acc.length + v.length := by have := of_decide_eq_false hhi1; omega
          have hcap1_eq : cap1 = cap := by simp [cap1, lossyReserveCap, hnot1]
          have hb1_eq : b1 = bCur := by simp [b1, lossyReserveBudget, hnot1]
          sym_branch hvz
          · have hv0 : v = [] := List.eq_nil_of_length_eq_zero (by
              have := congrArg BitVec.toNat (beq_iff_eq.mp hvz)
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this)
            sym_bind_regs rb1
            have h110 := hgo_110 bufPtr rb1 (by omega) (by omega) rfl rfl rfl rfl rfl rfl rfl rfl
              (show flHiCs rb0 rb1 from hcsU_hi)
            exact Reaches.mono_pre (by dsimp only [flLoopState]; rw [hcap1_eq, hb1_eq, hv0, List.append_nil, ← hdrop_next]; sep_frame) h110
          · sym_bind_regs rbM
            have hmc := fl_owned_memcpy_0fc (rbM := rbM) hc hoff hv_le_drop hv_drop (by omega) (by omega) (by omega)
              rfl rfl rfl rfl rfl rfl rfl rfl rfl (show flHiCs rb0 rbM from hcsU_hi)
              (hgo_110 bufPtr · (by omega) (by omega))
            exact Reaches.mono_pre (by dsimp only [flLoopState]; rw [hcap1_eq, hb1_eq, ← hdrop_next]; sep_frame) hmc

/-- First replacement write + loop entry at `+0x0a8..+0x0cc`. -/
private theorem fl_owned_first_rep_0a8 {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plC : LinkPlacement} {t : FromUtf8LossyTargets} {ctx : SepProp} [SepPersistent ctx]
    {ops : FromUtf8LossyOps B onExit pl t} {rb0 rbA8 : MachineRegs}
    {sretPtr srcPtr buf1 : BitVec 64} {dqSrc : Dfrac} {bs v0 inv0 rest0 : List (BitVec 8)}
    {cap1 maxReq : Nat} {b1 : B}
    (hc : FlCtx ops plC ctx rb0 sretPtr srcPtr bs)
    (hnext0 : Pure.utf8ChunkNext bs = some (v0, inv0, rest0))
    (hinv0_ne : inv0 ≠ [])
    (hc1_pos : 0 < cap1) (hc1_le : cap1 ≤ 2 ^ 62) (hc1_fit : v0.length + 3 ≤ cap1)
    (hcan_loop : lossyLoopCanRun ops.rawVec ⟨cap1, v0.length + 3, b1⟩ rest0 maxReq)
    (hspA8 : rbA8.sp = rb0.sp - 176#64) (hx29A8 : rbA8.x29 = rb0.sp - 176#64 + 0x60#64)
    (hx19A8 : rbA8.x19 = sretPtr) (hx1A8 : rbA8.x1 = BitVec.ofNat 64 v0.length)
    (hx23A8 : rbA8.x23 = buf1) (hcsA8_hi : flHiCs rb0 rbA8) :
    Reaches onExit (plC.atomAddr flCanonAtom.id + 0x0a8#64)
      (ctx ∗ regsOwn rbA8 ∗
       ptsToUninit sretPtr 24 ∗ ptsToUninit (rb0.sp - 176#64) 8 ∗
       ptsToU64 (rb0.sp - 176#64 + 0x08#64) .full (srcPtr + BitVec.ofNat 64 (v0.length + inv0.length)) ∗
       ptsToU64 (rb0.sp - 176#64 + 0x08#64 + 8#64) .full (BitVec.ofNat 64 rest0.length) ∗
       RustRawVecAt ops.rawVec.Block 1 (rb0.sp - 176#64 + 0x18#64) cap1 buf1 v0 maxReq ∗
       ptsToU64 (rb0.sp - 176#64 + 0x28#64) .full (BitVec.ofNat 64 v0.length) ∗
       ptsToUninit (rb0.sp - 176#64 + 0x30#64) 16 ∗ ptsToUninit (rb0.sp - 176#64 + 0x40#64) 32 ∗
       flSavedRegs (rb0.sp - 176#64) rb0 ∗
       StackBelow (rb0.sp - 176#64) (Nat.max ops.rawVec.allocStackNeed ops.reserveStackNeed) ∗
       ptsTo srcPtr dqSrc bs ∗
       ptsTo ops.tabAddr ops.dqTab Pure.utf8WidthTabBytes ∗
       ptsTo ops.zeroAddr ops.dqZero [0#8] ∗ ops.rawVec.Heap b1)
      (flOwnedPost ops rb0 sretPtr srcPtr dqSrc bs
        (lossyLoopFinalState ops.rawVec ⟨cap1, v0.length + 3, b1⟩ rest0) maxReq) := by
  have _hcode := hc.code
  obtain ⟨_, _, hsp18_nz, hsp18_al, hsp18_bnd, _, _⟩ := fl_spF_bounds hc.sp_al hc.sp_ge
  have ha30 : rb0.sp - 176#64 + 0x28#64 + 8#64 = rb0.sp - 176#64 + 0x30#64 := fl_bv_aa _
  have ha38 : rb0.sp - 176#64 + 0x30#64 + 8#64 = rb0.sp - 176#64 + 0x38#64 := fl_bv_aa _
  have hconcat0 := Pure.utf8ChunkNext_concat hnext0
  have hlens0 : v0.length + inv0.length + rest0.length = bs.length := by
    simpa [List.length_append, Nat.add_assoc] using congrArg List.length hconcat0
  have hdrop0 : bs.drop (v0.length + inv0.length) = rest0 := by
    rw [← hconcat0, List.drop_left' (by simp)]
  have hstep0 := Pure.fromUtf8LossyBytes_step hnext0
  have hinv0_emp : inv0.isEmpty = false := List.isEmpty_eq_false_iff.mpr hinv0_ne
  simp only [hinv0_emp, Bool.false_eq_true, ↓reduceIte] at hstep0
  sep_apply fl_rawVec_unpack hc1_pos
  apply Reaches.assert_pure
    (φ := v0.length ≤ cap1 ∧ cap1 ≤ maxReq ∧ buf1 ≠ 0#64 ∧ buf1.toNat % 16 = 0 ∧
      buf1.toNat + cap1 ≤ USER_VA_LIMIT ∧ buf1.toNat + cap1 ≤ 2 ^ 64) (by sep_frame)
  rintro ⟨_, hc1_req, hbuf1_nz, hbuf1_al, hbuf1_va, _⟩
  sep_rw [fl_split_spare3 (buf1 + BitVec.ofNat 64 v0.length) (cap1 - v0.length) (by omega) (by omega)]
  have ha_v2 : buf1 + BitVec.ofNat 64 v0.length + 2#64 =
      buf1 + BitVec.ofNat 64 (v0.length + 2) := by rw [BitVec.add_assoc, fl_bv64_add]
  have ha_v3 : buf1 + BitVec.ofNat 64 v0.length + 3#64 =
      buf1 + BitVec.ofNat 64 (v0.length + 3) := by rw [BitVec.add_assoc, fl_bv64_add]
  conv => arg 3; rw [ha_v2, ha_v3]
  sep_rw [rustRawVec_ptsToU64_pair_eq (rb0.sp - 176#64 + 0x08#64)
    (srcPtr + BitVec.ofNat 64 (v0.length + inv0.length)) (BitVec.ofNat 64 rest0.length)]
  have h30_split : ptsToUninit (rb0.sp - 176#64 + 0x30#64) 16 =
      (ptsToUninit (rb0.sp - 176#64 + 0x30#64) 8 ∗ ptsToUninit (rb0.sp - 176#64 + 0x38#64) 8) := by
    rw [ptsToUninit_split _ 8 8 (by decide), ha38]
  sep_rw [h30_split]
  sym_bupd fl_reclaim_u64 (rb0.sp - 176#64 + 0x28#64) (BitVec.ofNat 64 v0.length)
  have h28_30 : ptsToUninit (rb0.sp - 176#64 + 0x28#64) 8 ∗ ptsToUninit (rb0.sp - 176#64 + 0x30#64) 8 =
      ptsToUninit (rb0.sp - 176#64 + 0x28#64) 16 := by
    rw [ptsToUninit_split _ 8 8 (by decide), ha30]
  sep_rw [h28_30]
  norm_regs
  conv => arg 3; rw [hspA8, hx1A8, hx23A8]
  sym_steps to 0x0cc
  have hle16 : Arm64.leBytes16 (BitVec.truncate 16 (BitVec.zeroExtend 64 (BitVec.truncate 32 0xbfef#64))) =
      [0xef#8, 0xbf#8] := by decide
  have hle8 : [BitVec.truncate 8 (BitVec.zeroExtend 64 (BitVec.truncate 32 0xbd#64))] = [0xbd#8] := by decide
  have hsub_rep : cap1 - v0.length - 3 = cap1 - (v0.length + 3) := Nat.sub_sub _ _ _
  conv => arg 3; rw [← ha_v2, hle16, hle8, hsub_rep]
  sep_apply fl_write_replacement_bytes (block := ops.rawVec.Block) (maxReq := maxReq)
    hc1_pos hc1_fit hc1_req hbuf1_nz hbuf1_al hbuf1_va
  sep_apply fl_rawVec_pack hsp18_nz hsp18_al hsp18_bnd
  sep_rw [← rustRawVec_ptsToU64_pair_eq (rb0.sp - 176#64 + 0x28#64)
    (BitVec.ofNat 64 v0.length + 3#64) (srcPtr + BitVec.ofNat 64 (v0.length + inv0.length))]
  conv => arg 3; rw [ha30]
  sym_bupd fl_reclaim_pair (rb0.sp - 176#64 + 0x08#64)
    (srcPtr + BitVec.ofNat 64 (v0.length + inv0.length)) (BitVec.ofNat 64 rest0.length)
  have hlen_v0r : (v0 ++ Pure.utf8ReplacementBytes).length = v0.length + 3 := by
    simp [Pure.utf8ReplacementBytes_length]
  have hadd3 : BitVec.ofNat 64 v0.length + 3#64 =
      BitVec.ofNat 64 (v0 ++ Pure.utf8ReplacementBytes).length := by rw [hlen_v0r, fl_bv64_add]
  conv => arg 3; rw [hadd3]
  sym_bind_regs rbLoop
  have hloop := fl_owned_loop_0cc (dqSrc := dqSrc) (maxReq := maxReq) hc
    rest0.length (v0.length + inv0.length) (v0 ++ Pure.utf8ReplacementBytes)
    cap1 buf1 b1 rbLoop (by rw [hdrop0]) (by omega) hc1_pos hc1_le
    (by rw [hdrop0]; simpa [List.append_assoc] using hstep0.symm)
    (by rw [hdrop0, hlen_v0r]; exact hcan_loop)
    rfl (by simp [rbLoop, hx29A8]) (by simp [rbLoop, hx19A8])
    (by simp [rbLoop]) (by simp [rbLoop]) (by simp [rbLoop])
    (show flHiCs rb0 rbLoop from hcsA8_hi)
  dsimp only [flLoopState] at hloop
  rw [hdrop0] at hloop
  conv => arg 4; rw [← hlen_v0r]
  exact Reaches.mono_pre (by sep_frame) hloop

/-- Post-first-`v0` reserve check at `+0x094` (optionally calls `do_reserve_and_handle(..., 3)` at `+0x1ec`). -/
private theorem fl_owned_after_v0_094 {B : Type} {onExit : ProcessOutcome → Prop}
    {pl plC : LinkPlacement} {t : FromUtf8LossyTargets} {ctx : SepProp} [SepPersistent ctx]
    {ops : FromUtf8LossyOps B onExit pl t} {rb0 rb94 : MachineRegs}
    {sretPtr srcPtr buf0 : BitVec 64} {dqSrc : Dfrac} {bs v0 inv0 rest0 : List (BitVec 8)}
    {maxReq : Nat} {b0 : B}
    (hc : FlCtx ops plC ctx rb0 sretPtr srcPtr bs)
    (hnext0 : Pure.utf8ChunkNext bs = some (v0, inv0, rest0))
    (hinv0_ne : inv0 ≠ []) (hlen_pos : 0 < bs.length) (hlen_62 : bs.length ≤ 2 ^ 62)
    (hres0_ok : lossyReserveOk ops.rawVec b0 bs.length v0.length 3 maxReq)
    (hcan_loop : lossyLoopCanRun ops.rawVec
      ⟨lossyReserveCap bs.length v0.length 3, v0.length + 3,
       lossyReserveBudget ops.rawVec b0 bs.length v0.length 3⟩ rest0 maxReq)
    (hsp94 : rb94.sp = rb0.sp - 176#64) (hx29_94 : rb94.x29 = rb0.sp - 176#64 + 0x60#64)
    (hx19_94 : rb94.x19 = sretPtr) (hx8_94 : rb94.x8 = 0#64)
    (hx20_94 : rb94.x20 = BitVec.ofNat 64 v0.length) (hx22_94 : rb94.x22 = BitVec.ofNat 64 bs.length)
    (hx23_94 : rb94.x23 = buf0) (hcs94_hi : flHiCs rb0 rb94) :
    Reaches onExit (plC.atomAddr flCanonAtom.id + 0x094#64)
      (ctx ∗ regsOwn rb94 ∗
       ptsToUninit sretPtr 24 ∗ ptsToUninit (rb0.sp - 176#64) 8 ∗
       ptsToU64 (rb0.sp - 176#64 + 0x08#64) .full (srcPtr + BitVec.ofNat 64 (v0.length + inv0.length)) ∗
       ptsToU64 (rb0.sp - 176#64 + 0x08#64 + 8#64) .full (BitVec.ofNat 64 rest0.length) ∗
       RustRawVecAt ops.rawVec.Block 1 (rb0.sp - 176#64 + 0x18#64) bs.length buf0 v0 maxReq ∗
       ptsToU64 (rb0.sp - 176#64 + 0x28#64) .full 0#64 ∗
       ptsToUninit (rb0.sp - 176#64 + 0x30#64) 16 ∗ ptsToUninit (rb0.sp - 176#64 + 0x40#64) 32 ∗
       flSavedRegs (rb0.sp - 176#64) rb0 ∗
       StackBelow (rb0.sp - 176#64) (Nat.max ops.rawVec.allocStackNeed ops.reserveStackNeed) ∗
       ptsTo srcPtr dqSrc bs ∗
       ptsTo ops.tabAddr ops.dqTab Pure.utf8WidthTabBytes ∗
       ptsTo ops.zeroAddr ops.dqZero [0#8] ∗ ops.rawVec.Heap b0)
      (flOwnedPost ops rb0 sretPtr srcPtr dqSrc bs
        (lossyLoopFinalState ops.rawVec
          ⟨lossyReserveCap bs.length v0.length 3, v0.length + 3,
           lossyReserveBudget ops.rawVec b0 bs.length v0.length 3⟩ rest0) maxReq) := by
  have _hcode := hc.code
  obtain ⟨_, _, hsp18_nz, hsp18_al, hsp18_bnd, _, _⟩ := fl_spF_bounds hc.sp_al hc.sp_ge
  have ha20 : rb0.sp - 176#64 + 0x18#64 + 8#64 = rb0.sp - 176#64 + 0x20#64 := fl_bv_aa _
  have ha28 : rb0.sp - 176#64 + 0x20#64 + 8#64 = rb0.sp - 176#64 + 0x28#64 := fl_bv_aa _
  have hlens0 : v0.length + inv0.length + rest0.length = bs.length := by
    simpa [List.length_append, Nat.add_assoc] using congrArg List.length (Pure.utf8ChunkNext_concat hnext0)
  have hinv0_pos : 0 < inv0.length := List.length_pos_iff.mpr hinv0_ne
  let cap1 := lossyReserveCap bs.length v0.length 3
  let b1 := lossyReserveBudget ops.rawVec b0 bs.length v0.length 3
  norm_regs
  conv => arg 3; rw [hsp94, hx8_94, hx20_94, hx22_94, hx23_94]
  sym_steps to 0x0a4
  have hsub0 : BitVec.ofNat 64 bs.length - BitVec.ofNat 64 v0.length =
      BitVec.ofNat 64 (bs.length - v0.length) := fl_bv64_sub (by omega) (by omega)
  conv => arg 3; rw [hsub0]
  sym_branch hls0
  · rw [fl_bv64_le_iff (by omega) (by decide)] at hls0
    have hlt0 : bs.length < v0.length + 3 := by have := of_decide_eq_true hls0; omega
    have hcap1_eq : cap1 = Pure.rawVecGrowCap bs.length (v0.length + 3) := by
      simp [cap1, lossyReserveCap, hlt0]
    have hb1_eq : b1 = ops.rawVec.afterGrow b0 1 bs.length cap1 := by
      simp [b1, lossyReserveBudget, hlt0, hcap1_eq]
    rcases hres0_ok hlt0 with ⟨hc1_req, hc1_62, hc1_can⟩
    have hc1_ge := (rawVecGrowCap_bounds bs.length (v0.length + 3)).1
    sym_steps to 0x1f4
    have hdr_ok : AbiCallOk onExit (plC.symAddr flSymDoReserve) ctx
        { crateDoReserveU8PoolSpec ops.rawVec (rb0.sp - 176#64 + 0x18#64) buf0 bs.length v0 b0 maxReq with
          stackNeed := ops.reserveStackNeed } := by
      rw [hc.sym_dr]; exact AbiCallOk.mono_ctx hc.ops_ctx (ops.do_reserve_ok _ _ _ _ _ _)
    have h3_toNat : (BitVec.zeroExtend 64 (BitVec.truncate 32 3#64)).toNat = 3 := rfl
    have harg_sum : (BitVec.ofNat 64 v0.length).toNat +
        (BitVec.zeroExtend 64 (BitVec.truncate 32 3#64)).toNat = v0.length + 3 := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), h3_toNat]
    have _hv1f4 : plC.veneerAt flCanonAtom.id 500 = none := hc.ven 500
    have hreq_dr : Pure.rawVecGrowCap bs.length ((BitVec.ofNat 64 v0.length).toNat +
        (BitVec.zeroExtend 64 (BitVec.truncate 32 3#64)).toNat) ≤ maxReq := by rw [harg_sum]; exact hc1_req
    have h62_dr : Pure.rawVecGrowCap bs.length ((BitVec.ofNat 64 v0.length).toNat +
        (BitVec.zeroExtend 64 (BitVec.truncate 32 3#64)).toNat) ≤ 2 ^ 62 := by rw [harg_sum]; exact hc1_62
    have hcan_dr : ops.rawVec.CanGrow b0 1 1 bs.length (Pure.rawVecGrowCap bs.length
        ((BitVec.ofNat 64 v0.length).toNat +
         (BitVec.zeroExtend 64 (BitVec.truncate 32 3#64)).toNat)) := by rw [harg_sum]; exact hc1_can
    sym_call hdr_ok; sym_open_inv as ⟨buf1⟩
    have hcsR_hi := flHiCs_next hcs94_hi
    have hgrow_eq : Pure.rawVecGrowCap bs.length ((BitVec.ofNat 64 v0.length).toNat +
        (BitVec.zeroExtend 64 (BitVec.truncate 32 3#64)).toNat) = cap1 := by rw [harg_sum, hcap1_eq]
    conv => arg 3; rw [hgrow_eq, ← hb1_eq]
    sep_apply fl_rawVec_unpack (by omega : 0 < cap1)
    apply Reaches.assert_pure
      (φ := v0.length ≤ cap1 ∧ cap1 ≤ maxReq ∧ buf1 ≠ 0#64 ∧ buf1.toNat % 16 = 0 ∧
        buf1.toNat + cap1 ≤ USER_VA_LIMIT ∧ buf1.toNat + cap1 ≤ 2 ^ 64) (by sep_frame)
    rintro ⟨hv0_le1, _, hbuf1_nz, hbuf1_al, hbuf1_va, hbuf1_64⟩
    conv => arg 3; rw [ha20, ← ha28]
    sep_rw [rustRawVec_ptsToU64_pair_eq (rb0.sp - 176#64 + 0x20#64) buf1 (BitVec.ofNat 64 v0.length)]
    sym_steps to 0x0a8
    sep_rw [← rustRawVec_ptsToU64_pair_eq (rb0.sp - 176#64 + 0x20#64) buf1 (BitVec.ofNat 64 v0.length)]
    conv => arg 3; rw [ha28, ← ha20]
    sep_apply fl_rawVec_repack (block := ops.rawVec.Block) hsp18_nz hsp18_al hsp18_bnd (by omega)
      hv0_le1 (by omega) hbuf1_nz hbuf1_al hbuf1_va hbuf1_64
    sym_bind_regs rbA8
    have ha8 := fl_owned_first_rep_0a8 (rbA8 := rbA8) (buf1 := buf1) (dqSrc := dqSrc)
      (maxReq := maxReq) hc hnext0 hinv0_ne
      (by omega) (by omega) (by omega) hcan_loop
      rfl (by simp [rbA8, hx29_94]) (by simp [rbA8, hx19_94]) rfl rfl
      (flHiCs_step (rbNorm := rbA8) hcs94_hi)
    exact Reaches.mono_pre (by sep_frame) ha8
  · rw [fl_bv64_le_iff (by omega) (by decide)] at hls0
    have hnot0 : ¬ bs.length < v0.length + 3 := by have := of_decide_eq_false hls0; omega
    have hcap1_eq : cap1 = bs.length := by simp [cap1, lossyReserveCap, hnot0]
    have hb1_eq : b1 = b0 := by simp [b1, lossyReserveBudget, hnot0]
    sym_bind_regs rbA8
    have ha8 := fl_owned_first_rep_0a8 (rbA8 := rbA8) (buf1 := buf0) (dqSrc := dqSrc)
      (maxReq := maxReq) hc hnext0 hinv0_ne
      (by omega) (by omega) (by omega) hcan_loop
      rfl (by simp [rbA8, hx29_94]) (by simp [rbA8, hx19_94]) rfl rfl
      (show flHiCs rb0 rbA8 from hcs94_hi)
    dsimp only [cap1, b1] at hcap1_eq hb1_eq
    rw [hcap1_eq, hb1_eq] at ha8 ⊢
    exact Reaches.mono_pre (by sep_frame) ha8

/-- Full pool-polymorphic verification of `String::from_utf8_lossy` covering BOTH `Cow::Borrowed`
    (valid UTF-8, zero allocations) and `Cow::Owned` (invalid UTF-8, returning `RustCowStrAt` with
    `Pure.fromUtf8LossyBytes bs` and `Pure.ValidUtf8`). -/
theorem fromUtf8Lossy_atom_ok {B : Type} {onExit : ProcessOutcome → Prop} {pl : LinkPlacement}
    {ctx : SepProp} [SepPersistent ctx] {t : FromUtf8LossyTargets} {atom : CodeAtom}
    (ops : FromUtf8LossyOps B onExit pl t)
    (hok : FromUtf8LossyAtomOk t atom)
    (hcode : ctx ⊢ CodeAtomLoaded atom pl)
    (hops_ctx : ctx ⊢ ops.rawVec.Ctx)
    (hven : ∀ off, pl.veneerAt atom.id off = none)
    (sretPtr srcPtr : BitVec 64) (dqSrc : Dfrac) (bs : List (BitVec 8)) (b : B)
    (maxReq : Nat := Mallocng.Pure.MAX_MALLOC_REQ) :
    AbiCallOk onExit (pl.atomAddr atom.id) ctx
      (fromUtf8LossySpec ops sretPtr srcPtr dqSrc bs b maxReq) := by
  by_cases hutf8 : Pure.isUtf8 bs = true
  · have hvalid := fromUtf8LossyValid_atom_ok hok hcode hven ops.rawVec.Block
      sretPtr srcPtr ops.tabAddr ops.zeroAddr dqSrc ops.dqTab ops.dqZero bs maxReq
      (fun outPtr iterPtr => AbiCallOk.mono_ctx hops_ctx (ops.utf8_chunks_next_ok outPtr iterPtr srcPtr dqSrc bs))
    refine AbiCallOk.conseq
      (by dsimp only [fromUtf8LossySpec, fromUtf8LossyValidSpec, AbiSpec.frame]; exact Nat.le_add_right _ _)
      (fun rb => ?_) (fun _ _ => ?_)
      (AbiCallOk.frame (ops.rawVec.Heap b) hvalid)
    · dsimp only [fromUtf8LossySpec, fromUtf8LossyValidSpec, AbiSpec.frame]
      refine pure_sepConj_elim_left (φ := rb.x8 = sretPtr ∧ rb.x0 = srcPtr ∧
        rb.x1 = BitVec.ofNat 64 bs.length ∧ sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧
        sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ srcPtr ≠ 0#64 ∧ srcPtr.toNat + bs.length ≤ 2 ^ 64 ∧
        bs.length < 2 ^ 63 ∧ ops.tabAddr.toNat + 256 ≤ 2 ^ 64 ∧ ops.zeroAddr.toNat + 1 ≤ 2 ^ 64 ∧
        fromUtf8LossyCanRun ops.rawVec b bs maxReq)
        fun ⟨hx8, hx0, hx1, hsnz, hsal, hsb, hnz, hbnd, hlt, htb, hzb, _⟩ => ?_
      have hp : rb.x8 = sretPtr ∧ rb.x0 = srcPtr ∧ rb.x1 = BitVec.ofNat 64 bs.length ∧
          Pure.isUtf8 bs = true ∧ sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧
          sretPtr.toNat + 24 ≤ 2 ^ 64 ∧ srcPtr ≠ 0#64 ∧ srcPtr.toNat + bs.length ≤ 2 ^ 64 ∧
          bs.length < 2 ^ 63 ∧ ops.tabAddr.toNat + 256 ≤ 2 ^ 64 ∧ ops.zeroAddr.toNat + 1 ≤ 2 ^ 64 :=
        ⟨hx8, hx0, hx1, hutf8, hsnz, hsal, hsb, hnz, hbnd, hlt, htb, hzb⟩
      exact Entails.trans (pure_sepConj_intro_left hp (Entails.refl _)) (by sep_perm)
    · dsimp only [fromUtf8LossySpec, fromUtf8LossyValidSpec, AbiSpec.frame]
      simp only [hutf8, ↓reduceIte]; sep_perm
  · have hutf8_f : Pure.isUtf8 bs = false := Bool.eq_false_iff.mpr hutf8
    let plC := flCanonPlacement pl atom.id t
    have hcodeC : ctx ⊢ CodeAtomLoaded flCanonAtom plC := by
      rw [← fl_canon_loaded_eq pl t atom hok hven]; exact hcode
    have hbase_eq : pl.atomAddr atom.id = plC.atomAddr flCanonAtom.id := by
      simp [plC, flCanonPlacement, flCanonAtom]
    have hvenC : ∀ o, plC.veneerAt flCanonAtom.id o = none := fun _ => by
      simp [plC, flCanonPlacement, flCanonAtom]
    have hsym_uc : plC.symAddr flSymUtf8Chunks = pl.resolveTarget t.utf8ChunksNext 0 := by
      rw [LinkPlacement.resolveTarget_zero]; rfl
    have hsym_shim : plC.symAddr flSymNoAllocShim =
        pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc35___rust_no_alloc_shim_is_unstable_v2" := by
      change pl.targetBase t.noAllocShim = _
      rw [← LinkPlacement.resolveTarget_zero, ops.no_alloc_shim_target_eq]
    have hsym_alloc : plC.symAddr flSymRustAlloc =
        pl.symAddr "_RNvCs1njKG4L9aB3_7___rustc12___rust_alloc" := by
      change pl.targetBase t.rustAlloc = _
      rw [← LinkPlacement.resolveTarget_zero, ops.rust_alloc_target_eq]
    have hsym_mc : plC.symAddr flSymMemcpy = pl.resolveTarget t.memcpy 0 := by
      rw [LinkPlacement.resolveTarget_zero]; rfl
    have hsym_dr : plC.symAddr flSymDoReserve = pl.resolveTarget t.doReserve 0 := by
      rw [LinkPlacement.resolveTarget_zero]; rfl
    rw [hbase_eq]
    apply AbiCallOk.of_exact_stack
    intro rb0 hsp_al
    dsimp only [fromUtf8LossySpec]
    simp only [hutf8_f, Bool.false_eq_true, ↓reduceIte]
    apply Reaches.assert_pure
      (φ := rb0.x8 = sretPtr ∧ rb0.x0 = srcPtr ∧ rb0.x1 = BitVec.ofNat 64 bs.length ∧
        sretPtr ≠ 0#64 ∧ sretPtr.toNat % 8 = 0 ∧ sretPtr.toNat + 24 ≤ 2 ^ 64 ∧
        srcPtr ≠ 0#64 ∧ srcPtr.toNat + bs.length ≤ 2 ^ 64 ∧ bs.length < 2 ^ 63 ∧
        ops.tabAddr.toNat + 256 ≤ 2 ^ 64 ∧ ops.zeroAddr.toNat + 1 ≤ 2 ^ 64 ∧
        fromUtf8LossyCanRun ops.rawVec b bs maxReq) (by sep_frame)
    rintro ⟨hx8, hx0, hx1, hsret_nz, hsret_al, hsret_bnd, hsrc_nz, hsrc_bnd, hlen_lt,
      htab_bnd, hzero_bnd, hcan⟩
    have hbs_ne : bs ≠ [] := fun h0 => by subst h0; exact absurd rfl hutf8
    have hbs_pos : 0 < bs.length := List.length_pos_iff.mpr hbs_ne
    cases hnext0 : Pure.utf8ChunkNext bs with
    | none => exact absurd (Pure.utf8ChunkNext_eq_none_iff.mp hnext0) hbs_ne
    | some triple =>
      rcases triple with ⟨v0, inv0, rest0⟩
      have hinv0_ne : inv0 ≠ [] := fun h0 => hutf8 ((Pure.utf8ChunkNext_invalid_nil_iff hnext0).mp h0)
      have hinv0_pos : 0 < inv0.length := List.length_pos_iff.mpr hinv0_ne
      have hconcat0 := Pure.utf8ChunkNext_concat hnext0
      have hlens0 : v0.length + inv0.length + rest0.length = bs.length := by
        simpa [List.length_append, Nat.add_assoc] using congrArg List.length hconcat0
      have hv0_lt : v0.length < bs.length := by omega
      have hv0_take : bs.take v0.length = v0 := by rw [← hconcat0, List.append_assoc, List.take_left' rfl]
      have hfinal_eq : fromUtf8LossyFinalState ops.rawVec b bs =
          lossyLoopFinalState ops.rawVec
            ⟨lossyReserveCap bs.length v0.length 3, v0.length + 3,
             lossyReserveBudget ops.rawVec (ops.rawVec.afterAlloc b bs.length) bs.length v0.length 3⟩
            rest0 := by simp [fromUtf8LossyFinalState, hutf8_f, hnext0]
      simp only [fromUtf8LossyCanRun, hutf8_f, Bool.false_eq_true, ↓reduceIte, hnext0] at hcan
      rcases hcan with ⟨hlen_req, hlen_62, hcan_alloc, hres0_ok, hcan_loop⟩
      rw [hfinal_eq]
      sym_stack_alloc 176
      obtain ⟨_, hsp08_bnd, hsp18_nz, hsp18_al, hsp18_bnd, _, hsp40_bnd⟩ := fl_spF_bounds hsp_al hsp_bound
      have hc : FlCtx ops plC ctx rb0 sretPtr srcPtr bs :=
        ⟨hcodeC, hops_ctx, hvenC, hsym_uc, hsym_mc, hsym_dr, hsp_al, hsp_bound,
         hsret_nz, hsret_al, hsret_bnd, hsrc_nz, hsrc_bnd, hlen_lt, htab_bnd, hzero_bnd⟩
      have ha10 : rb0.sp - 176#64 + 0x08#64 + 8#64 = rb0.sp - 176#64 + 0x10#64 := fl_bv_aa _
      have ha40 : rb0.sp - 176#64 + 0x60#64 - 0x20#64 = rb0.sp - 176#64 + 0x40#64 := fl_bv_as _
      have ha48 : rb0.sp - 176#64 + 0x60#64 - 0x18#64 = rb0.sp - 176#64 + 0x40#64 + 8#64 := fl_bv_asa _
      have ha58 : rb0.sp - 176#64 + 0x60#64 - 0x08#64 = rb0.sp - 176#64 + 0x40#64 + 24#64 := fl_bv_asa _
      sep_rw [fl_split_frame176 (rb0.sp - 176#64)]
      norm_regs
      conv => arg 3; rw [hx8, hx0, hx1]
      sym_steps to 0x030
      conv => arg 3; rw [ha40]
      sep_rw [← rustRawVec_ptsToU64_pair_eq (rb0.sp - 176#64 + 0x08#64) srcPtr (BitVec.ofNat 64 bs.length)]
      conv => arg 3; rw [ha10]
      have hnext0_ok : AbiCallOk onExit (plC.symAddr flSymUtf8Chunks) ctx
          (utf8ChunksNextSpec (rb0.sp - 176#64 + 0x40#64) (rb0.sp - 176#64 + 0x08#64) srcPtr
            ops.tabAddr ops.zeroAddr dqSrc ops.dqTab ops.dqZero bs) := by
        rw [hsym_uc]; exact AbiCallOk.mono_ctx hops_ctx (ops.utf8_chunks_next_ok _ _ _ dqSrc bs)
      have _hv030 : plC.veneerAt flCanonAtom.id 48 = none := hvenC 48
      have hpre_uc0 : rb0.sp - 176#64 + 0x40#64 = rb0.sp - 176#64 + 0x40#64 ∧
          rb0.sp - 176#64 + 0x08#64 = rb0.sp - 176#64 + 0x08#64 ∧
          bs.length < 2 ^ 63 ∧ srcPtr.toNat + bs.length ≤ 2 ^ 64 ∧
          (rb0.sp - 176#64 + 0x40#64).toNat + 32 ≤ 2 ^ 64 ∧
          (rb0.sp - 176#64 + 0x08#64).toNat + 16 ≤ 2 ^ 64 ∧
          ops.tabAddr.toNat + 256 ≤ 2 ^ 64 ∧ ops.zeroAddr.toNat + 1 ≤ 2 ^ 64 :=
        ⟨rfl, rfl, hlen_lt, hsrc_bnd, hsp40_bnd, hsp08_bnd, htab_bnd, hzero_bnd⟩
      sym_call hnext0_ok
      have hcsU_hi := flHiCs_next (flHiCs_refl rb0)
      have hout0_eq : utf8ChunksNextOut (rb0.sp - 176#64 + 0x40#64) (rb0.sp - 176#64 + 0x08#64) srcPtr bs =
          (ptsToU64 (rb0.sp - 176#64 + 0x08#64) .full (srcPtr + BitVec.ofNat 64 (v0.length + inv0.length)) ∗
           ptsToU64 (rb0.sp - 176#64 + 0x08#64 + 8#64) .full (BitVec.ofNat 64 rest0.length) ∗
           ptsToU64 (rb0.sp - 176#64 + 0x40#64) .full srcPtr ∗
           ptsToU64 (rb0.sp - 176#64 + 0x40#64 + 8#64) .full (BitVec.ofNat 64 v0.length) ∗
           ptsToU64 (rb0.sp - 176#64 + 0x40#64 + 16#64) .full (srcPtr + BitVec.ofNat 64 v0.length) ∗
           ptsToU64 (rb0.sp - 176#64 + 0x40#64 + 24#64) .full (BitVec.ofNat 64 inv0.length)) := by
        unfold utf8ChunksNextOut; rw [hnext0]
      sep_rw [hout0_eq]
      sym_steps to 0x038
      sym_branch hcbz1
      · exfalso; exact hsrc_nz (beq_iff_eq.mp hcbz1)
      · sym_steps to 0x044
        sym_branch hcbz2
        · exfalso
          have h0n := congrArg BitVec.toNat (beq_iff_eq.mp hcbz2)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h0n
          change _ = 0 at h0n; omega
        · sym_branch hcbz3
          · exfalso
            have h0n := congrArg BitVec.toNat (beq_iff_eq.mp hcbz3)
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at h0n
            change _ = 0 at h0n; omega
          · sym_bupd fl_reclaim_chunkOut_some (rb0.sp - 176#64 + 0x40#64) srcPtr (BitVec.ofNat 64 v0.length)
              (srcPtr + BitVec.ofNat 64 v0.length) (BitVec.ofNat 64 inv0.length)
            have hshim_ok : AbiCallOk onExit (plC.symAddr flSymNoAllocShim) ctx rustNoAllocShimSpec := by
              rw [hsym_shim]; exact AbiCallOk.mono_ctx hops_ctx ops.rawVec.no_alloc_shim_ok
            have _hv04c : plC.veneerAt flCanonAtom.id 76 = none := hvenC 76
            sym_call hshim_ok
            have hcsSh_hi := flHiCs_next hcsU_hi
            sym_steps to 0x058
            have halloc_ok : AbiCallOk onExit (plC.symAddr flSymRustAlloc) ctx
                (rustAllocPoolSpec (ops.rawVec.Heap b) (fun req => ops.rawVec.Heap (ops.rawVec.afterAlloc b req))
                  ops.rawVec.Block (ops.rawVec.CanAlloc b) ops.rawVec.allocStackNeed) := by
              rw [hsym_alloc]; exact AbiCallOk.mono_ctx hops_ctx (ops.rawVec.rust_alloc_ok b)
            have hx0_toNat : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
            have hx1_toNat : (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat = 1 := rfl
            have _hv058 : plC.veneerAt flCanonAtom.id 88 = none := hvenC 88
            have hpre_alloc : 1 ≤ (BitVec.ofNat 64 bs.length).toNat ∧
                (BitVec.ofNat 64 bs.length).toNat ≤ 2 ^ 62 ∧
                (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ 16 ∧
                (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat ≤ (BitVec.ofNat 64 bs.length).toNat ∧
                ops.rawVec.CanAlloc b (BitVec.ofNat 64 bs.length).toNat
                  (BitVec.zeroExtend 64 (BitVec.truncate 32 1#64)).toNat := by
              rw [hx0_toNat, hx1_toNat]; exact ⟨hbs_pos, hlen_62, by decide, hbs_pos, hcan_alloc⟩
            sym_call halloc_ok
            have hcsA_hi := flHiCs_next hcsSh_hi
            conv => arg 3; rw [hx0_toNat]
            sym_bind_regs rbA
            apply Reaches.assert_pure
              (φ := rbA.x0 ≠ 0#64 ∧ rbA.x0.toNat % 16 = 0 ∧
                rbA.x0.toNat + bs.length ≤ USER_VA_LIMIT ∧ rbA.x0.toNat + bs.length ≤ 2 ^ 64)
              (by sep_frame)
            rintro ⟨hbuf0_nz, hbuf0_al, hbuf0_va, hbuf0_64⟩
            let buf0 := rbA.x0
            sym_steps to 0x05c
            sym_branch hbuf0_z
            · exfalso; exact hbuf0_nz (beq_iff_eq.mp hbuf0_z)
            · sym_steps to 0x070
              sym_branch hhi0
              · exfalso; rw [fl_bv64_lt_iff (by omega) (by omega)] at hhi0
                have := of_decide_eq_true hhi0; omega
              · sym_steps to 0x07c
                sep_rw [← rustRawVec_ptsToU64_pair_eq (rb0.sp - 176#64 + 0x18#64) (BitVec.ofNat 64 bs.length) buf0]
                sym_branch hv0z
                · have hv0_nil : v0 = [] := List.eq_nil_of_length_eq_zero (by
                    have := congrArg BitVec.toNat (beq_iff_eq.mp hv0z)
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this; exact this)
                  have hpack_empty : ptsToU64 (rb0.sp - 176#64 + 0x18#64) .full (BitVec.ofNat 64 bs.length) ∗
                      ptsToU64 (rb0.sp - 176#64 + 0x18#64 + 8#64) .full buf0 ∗
                      ptsToUninit buf0 bs.length ∗ ops.rawVec.Block buf0 bs.length ⊢
                      RustRawVecAt ops.rawVec.Block 1 (rb0.sp - 176#64 + 0x18#64) bs.length buf0 [] maxReq := by
                    refine Entails.trans ?_ (fl_rawVec_pack hsp18_nz hsp18_al hsp18_bnd)
                    have hbuf_of := RustVecBufOwn.of_alloc ops.rawVec.Block (elemSize := 1)
                      (cap := bs.length) (ptr := buf0) (maxReq := maxReq)
                      hbs_pos hbuf0_nz hbuf0_al (by simpa) (by simpa)
                    simp only [Nat.one_mul] at hbuf_of
                    exact sepConj_mono_right _ (sepConj_mono_right _ hbuf_of)
                  sep_apply hpack_empty
                  sym_bind_regs rb94
                  have h94 := fl_owned_after_v0_094 (rb94 := rb94) (buf0 := buf0) (dqSrc := dqSrc)
                    (maxReq := maxReq) hc hnext0 hinv0_ne hbs_pos hlen_62
                    hres0_ok hcan_loop rfl rfl rfl rfl rfl rfl rfl (show flHiCs rb0 rb94 from hcsA_hi)
                  dsimp only [flSavedRegs] at h94
                  exact Reaches.mono_pre (by rw [hv0_nil]; sep_frame) h94
                · sym_steps to 0x08c
                  have hbuf_split : ptsToUninit buf0 bs.length =
                      (ptsToUninit buf0 v0.length ∗
                       ptsToUninit (buf0 + BitVec.ofNat 64 v0.length) (bs.length - v0.length)) := by
                    have hlen_sp : bs.length = v0.length + (bs.length - v0.length) := by omega
                    conv => lhs; rw [hlen_sp, ptsToUninit_split buf0 v0.length (bs.length - v0.length) (by omega)]
                  sep_rw [hbuf_split]
                  have hsrc_v0 : ptsTo srcPtr dqSrc bs =
                      (ptsTo srcPtr dqSrc v0 ∗ ptsTo (srcPtr + BitVec.ofNat 64 v0.length) dqSrc (bs.drop v0.length)) := by
                    simpa [hv0_take] using fl_src_split (dq := dqSrc) (off := v0.length) (by omega) hsrc_bnd
                  sep_rw [hsrc_v0]
                  have hmc_ok : AbiCallOk onExit (plC.symAddr flSymMemcpy) ctx (memcpyUninitSpec dqSrc v0) := by
                    rw [hsym_mc]; exact AbiCallOk.mono_ctx hops_ctx (ops.memcpy_ok dqSrc v0)
                  have hv0_toNat : v0.length = (BitVec.ofNat 64 v0.length).toNat := by
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                  have _hv08c : plC.veneerAt flCanonAtom.id 140 = none := hvenC 140
                  have hpre_mc0 : v0.length = (BitVec.ofNat 64 v0.length).toNat ∧
                      buf0.toNat + (BitVec.ofNat 64 v0.length).toNat ≤ 2 ^ 64 ∧
                      srcPtr.toNat + (BitVec.ofNat 64 v0.length).toNat ≤ 2 ^ 64 := by
                    rw [← hv0_toNat]; exact ⟨rfl, by dsimp only [buf0]; omega, by omega⟩
                  sym_call hmc_ok
                  have hcsMc_hi := flHiCs_next hcsA_hi
                  sep_rw [← hsrc_v0]
                  sep_apply fl_rawVec_repack (block := ops.rawVec.Block) (acc := v0)
                    hsp18_nz hsp18_al hsp18_bnd hbs_pos (Nat.le_of_lt hv0_lt) hlen_req
                    hbuf0_nz hbuf0_al hbuf0_va hbuf0_64
                  sym_steps to 0x094
                  sym_bind_regs rb94
                  have h94 := fl_owned_after_v0_094 (rb94 := rb94) (buf0 := buf0) (dqSrc := dqSrc)
                    (maxReq := maxReq) hc hnext0 hinv0_ne hbs_pos hlen_62
                    hres0_ok hcan_loop rfl rfl rfl rfl rfl rfl rfl (show flHiCs rb0 rb94 from hcsMc_hi)
                  dsimp only [flSavedRegs] at h94
                  exact Reaches.mono_pre (by sep_frame) h94

end VerifiedLibraries.RustStd

end
