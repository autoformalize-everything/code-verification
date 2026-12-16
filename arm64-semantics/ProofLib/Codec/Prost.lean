/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Codec.ProstCore
public import ProofLib.Pure.Protobuf
public import ProofLib.Logic
public import ProofLib.Sep.Tactics
public import ProofLib.ABI.Sret
public import ProofLib.SymExec.Stepper
import ProofLib.IPM.Arm64

/-!
# Protobuf / `prost` Slice-Cursor, `BufMut`, & Loop-Invariant Steppers (`ProofLib.Codec.Prost`)

- **Layer / Role**: Untrusted proof infrastructure (`ProofLib:Proof`, zero `Iris` imports).
- **Purpose**: AArch64 `SepProp` specializations of the ISA-neutral protobuf spatial predicates,
  write-buffer combinators, and loop invariants in `ProofLib.Codec.ProstCore`, together with
  AAPCS64 V1 `AbiSpec` templates (`FrameX16` / `FrameX30`) matching `ProofLib.Pure.Protobuf`:
  1. **Read-Slice Cursors & Raw-Wire Windows**: `SliceCursorOwn`, `SliceWindowOwn`,
     `RustSliceRefCellOwn`, `PtrEndCellOwn`, `CursorCellOwn`, and `CursorCellByLayout`.
  2. **Write-Buffer Cursors**: `BufMutSliceOwn`, `VecHeaderOwn`, `VecBufMutOwn`, and
     `put_byte` / `put_slice` / `put_varint` / `put_key` / `put_len_delim` / `put_raw_len_delim`.
  3. **`prost::encoding` `AbiSpec` Templates & Loop Invariants**: `VarintLoopInv`,
     `decodeVarintSliceSpec`, `decodeVarintWindowSpec`, `decodeKeySpec`, `skipFieldSpec`,
     `skipFieldWithTagSpec`, `encodeVarintBufSpec`, `encodeVarintVecSpec`, and `ProtoDecodeLoopInv`.
-/

set_option autoImplicit false

public section

namespace AtomSep.Codec.Prost

open Arm64
open Arm64.Process
open AtomSep
open AtomSep.Pure.Protobuf

/-! ## Pure Address-Arithmetic Specialization -/

/-- Exact `(p + BitVec.ofNat 64 k).toNat` when `p.toNat + k ≤ USER_VA_LIMIT`. -/
theorem bv64_toNat_add_of_le_userVa {p : BitVec 64} {k : Nat}
    (h : p.toNat + k ≤ USER_VA_LIMIT) :
    (p + BitVec.ofNat 64 k).toNat = p.toNat + k :=
  bv64_toNat_add_of_le_va (by decide) h

/-! ## 1. Read-Slice Cursor (`SliceCursorOwn`), Window (`SliceWindowOwn`), & Memory Cursor Cells -/

/-- Remaining byte-slice cursor `[curPtr, endPtr)` holding fractional/persistent ownership `dq`
    of `rem` within the 48-bit Linux user VA space (`endPtr.toNat ≤ USER_VA_LIMIT`). -/
@[expose] def SliceCursorOwn (curPtr endPtr : BitVec 64) (dq : Dfrac)
    (rem : List (BitVec 8)) : SepProp :=
  ⌜curPtr.toNat + rem.length = endPtr.toNat ∧ endPtr.toNat ≤ USER_VA_LIMIT⌝ ∗
    ptsTo curPtr dq rem

instance sepPersistent_sliceCursorOwn_discarded (curPtr endPtr : BitVec 64)
    (rem : List (BitVec 8)) :
    SepPersistent (SliceCursorOwn curPtr endPtr .discarded rem) :=
  sliceCursorOwnG_discarded_pers curPtr endPtr rem

/-- Full-buffer prefix+remaining window `[basePtr, curPtr) ++ [curPtr, endPtr)` keeping
    `ptsTo basePtr dq (consumed ++ rem)` intact as a single byte slice so callers can hash or
    verify a MAC / signature over the exact wire bytes after decoding. -/
@[expose] def SliceWindowOwn (basePtr curPtr endPtr : BitVec 64) (dq : Dfrac)
    (consumed rem : List (BitVec 8)) : SepProp :=
  ⌜basePtr.toNat + consumed.length = curPtr.toNat ∧
    curPtr.toNat + rem.length = endPtr.toNat ∧
    endPtr.toNat ≤ USER_VA_LIMIT⌝ ∗
    ptsTo basePtr dq (consumed ++ rem)

instance sepPersistent_sliceWindowOwn_discarded (basePtr curPtr endPtr : BitVec 64)
    (consumed rem : List (BitVec 8)) :
    SepPersistent (SliceWindowOwn basePtr curPtr endPtr .discarded consumed rem) :=
  sliceWindowOwnG_discarded_pers basePtr curPtr endPtr consumed rem

/-- Memory-backed Rust `&mut &[u8]` fat-pointer cell `(curPtr, rem.length)` at `cellAddr` paired
    with `SliceCursorOwn curPtr endPtr dq rem`. -/
@[expose] def RustSliceRefCellOwn (cellAddr curPtr endPtr : BitVec 64) (dq : Dfrac)
    (rem : List (BitVec 8)) : SepProp :=
  ptsTo cellAddr .full (Arm64.leBytes64 curPtr ++ Arm64.leBytes64 (BitVec.ofNat 64 rem.length)) ∗
    SliceCursorOwn curPtr endPtr dq rem

/-- Memory-backed `[curPtr, endPtr)` pointer-pair cell at `cellAddr` paired with
    `SliceCursorOwn curPtr endPtr dq rem`. -/
@[expose] def PtrEndCellOwn (cellAddr curPtr endPtr : BitVec 64) (dq : Dfrac)
    (rem : List (BitVec 8)) : SepProp :=
  ptsTo cellAddr .full (Arm64.leBytes64 curPtr ++ Arm64.leBytes64 endPtr) ∗
    SliceCursorOwn curPtr endPtr dq rem

/-- Default `&mut &[u8]` (`[ptr, len]`) cursor cell ownership (`RustSliceRefCellOwn`). -/
@[expose] def CursorCellOwn (cellAddr curPtr endPtr : BitVec 64) (dq : Dfrac)
    (rem : List (BitVec 8)) : SepProp :=
  RustSliceRefCellOwn cellAddr curPtr endPtr dq rem

/-- Layout-parameterized 16-byte cursor cell ownership (`.ptrLen` vs. `.ptrEnd`). -/
@[expose] def CursorCellByLayout (layout : CursorCellLayout)
    (cellAddr curPtr endPtr : BitVec 64) (dq : Dfrac) (rem : List (BitVec 8)) : SepProp :=
  match layout with
  | .ptrLen => RustSliceRefCellOwn cellAddr curPtr endPtr dq rem
  | .ptrEnd => PtrEndCellOwn cellAddr curPtr endPtr dq rem

/-- Extract `curPtr = endPtr ↔ rem = []` from `SliceCursorOwn`. -/
theorem SliceCursorOwn.empty_iff (curPtr endPtr : BitVec 64) (dq : Dfrac)
    (rem : List (BitVec 8)) :
    SliceCursorOwn curPtr endPtr dq rem ⊢
      (⌜curPtr = endPtr ↔ rem = []⌝ ∗ SliceCursorOwn curPtr endPtr dq rem) :=
  SliceCursorOwnG.empty_iff curPtr endPtr dq rem

@[simp]
theorem SliceCursorOwn.nil_eq (curPtr endPtr : BitVec 64) (dq : Dfrac) :
    SliceCursorOwn curPtr endPtr dq [] =
      ⌜curPtr = endPtr ∧ endPtr.toNat ≤ USER_VA_LIMIT⌝ :=
  SliceCursorOwnG.nil_eq curPtr endPtr dq

/-- Propositional equality splitting `SliceCursorOwn` across `pref ++ rest`. -/
theorem SliceCursorOwn.advance_eq (curPtr endPtr : BitVec 64) (dq : Dfrac)
    (pref rest : List (BitVec 8)) :
    SliceCursorOwn curPtr endPtr dq (pref ++ rest) =
      (⌜curPtr.toNat + pref.length ≤ endPtr.toNat⌝ ∗
        ptsTo curPtr dq pref ∗
        SliceCursorOwn (curPtr + BitVec.ofNat 64 pref.length) endPtr dq rest) :=
  SliceCursorOwnG.advance_eq curPtr endPtr dq pref rest

/-- Advance `SliceCursorOwn` across `rem = pref ++ rest`, separating `ptsTo curPtr dq pref` from
    `SliceCursorOwn (curPtr + BitVec.ofNat 64 pref.length) endPtr dq rest`. -/
theorem SliceCursorOwn.advance {curPtr endPtr : BitVec 64} {dq : Dfrac}
    {rem pref rest : List (BitVec 8)} (hrem : rem = pref ++ rest) :
    SliceCursorOwn curPtr endPtr dq rem ⊢
      (⌜curPtr.toNat + pref.length ≤ endPtr.toNat⌝ ∗
        ptsTo curPtr dq pref ∗
        SliceCursorOwn (curPtr + BitVec.ofNat 64 pref.length) endPtr dq rest) :=
  SliceCursorOwnG.advance hrem

/-- Rejoin a separated prefix `ptsTo curPtr dq pref` with `SliceCursorOwn (curPtr + pref.length) endPtr dq rest`. -/
theorem SliceCursorOwn.rejoin {curPtr endPtr : BitVec 64} {dq : Dfrac}
    (pref rest : List (BitVec 8)) :
    (⌜curPtr.toNat + pref.length ≤ endPtr.toNat⌝ ∗
      ptsTo curPtr dq pref ∗
      SliceCursorOwn (curPtr + BitVec.ofNat 64 pref.length) endPtr dq rest) ⊢
      SliceCursorOwn curPtr endPtr dq (pref ++ rest) :=
  SliceCursorOwnG.rejoin pref rest

/-- Extract the head byte `ptsTo curPtr dq [b]` and strict bound `curPtr < endPtr` when
    `rem = b :: rest`. -/
theorem SliceCursorOwn.peek_byte {curPtr endPtr : BitVec 64} {dq : Dfrac}
    {rem : List (BitVec 8)} {b : BitVec 8} {rest : List (BitVec 8)}
    (hrem : rem = b :: rest) :
    SliceCursorOwn curPtr endPtr dq rem ⊢
      (⌜curPtr < endPtr ∧ curPtr.toNat + 1 ≤ endPtr.toNat⌝ ∗
        ptsTo curPtr dq [b] ∗
        SliceCursorOwn (curPtr + 1#64) endPtr dq rest) :=
  SliceCursorOwnG.peek_byte hrem

/-- Put back a peeked head byte `ptsTo curPtr dq [b]` into `SliceCursorOwn curPtr endPtr dq (b :: rest)`. -/
theorem SliceCursorOwn.unpeek_byte {curPtr endPtr : BitVec 64} {dq : Dfrac}
    (b : BitVec 8) (rest : List (BitVec 8)) :
    (⌜curPtr.toNat + 1 ≤ endPtr.toNat⌝ ∗
      ptsTo curPtr dq [b] ∗
      SliceCursorOwn (curPtr + 1#64) endPtr dq rest) ⊢
      SliceCursorOwn curPtr endPtr dq (b :: rest) :=
  SliceCursorOwnG.unpeek_byte b rest

/-- Propositional equality between `SliceWindowOwn basePtr basePtr endPtr dq [] buf` and
    `SliceCursorOwn basePtr endPtr dq buf`. -/
theorem SliceWindowOwn.init_eq (basePtr endPtr : BitVec 64) (dq : Dfrac)
    (buf : List (BitVec 8)) :
    SliceWindowOwn basePtr basePtr endPtr dq [] buf =
      SliceCursorOwn basePtr endPtr dq buf :=
  SliceWindowOwnG.init_eq basePtr endPtr dq buf

/-- Initialize a raw-wire window `SliceWindowOwn` at the start of `buf` (`consumed = []`). -/
theorem SliceWindowOwn.init (basePtr endPtr : BitVec 64) (dq : Dfrac)
    (buf : List (BitVec 8)) :
    SliceCursorOwn basePtr endPtr dq buf ⊢
      SliceWindowOwn basePtr basePtr endPtr dq [] buf :=
  SliceWindowOwnG.init basePtr endPtr dq buf

/-- Split `SliceWindowOwn` into its consumed prefix `ptsTo basePtr dq consumed` and active
    `SliceCursorOwn curPtr endPtr dq rem`. -/
theorem SliceWindowOwn.split_cursor (basePtr curPtr endPtr : BitVec 64) (dq : Dfrac)
    (consumed rem : List (BitVec 8)) :
    SliceWindowOwn basePtr curPtr endPtr dq consumed rem =
      (⌜basePtr.toNat + consumed.length = curPtr.toNat⌝ ∗
        ptsTo basePtr dq consumed ∗
        SliceCursorOwn curPtr endPtr dq rem) :=
  SliceWindowOwnG.split_cursor basePtr curPtr endPtr dq consumed rem

/-- Recombine `ptsTo basePtr dq consumed` and `SliceCursorOwn curPtr endPtr dq rem` back into
    `SliceWindowOwn basePtr curPtr endPtr dq consumed rem`. -/
theorem SliceWindowOwn.join_cursor (basePtr curPtr endPtr : BitVec 64) (dq : Dfrac)
    (consumed rem : List (BitVec 8)) :
    (⌜basePtr.toNat + consumed.length = curPtr.toNat⌝ ∗
      ptsTo basePtr dq consumed ∗
      SliceCursorOwn curPtr endPtr dq rem) ⊢
      SliceWindowOwn basePtr curPtr endPtr dq consumed rem :=
  SliceWindowOwnG.join_cursor basePtr curPtr endPtr dq consumed rem

/-- Rejoin `ptsTo basePtr dq consumed`, newly consumed `ptsTo curPtr dq taken`, and remaining
    `SliceCursorOwn (curPtr + taken.length) endPtr dq rest` into `SliceWindowOwn`. -/
theorem SliceWindowOwn.rejoin_step {basePtr curPtr endPtr : BitVec 64} {dq : Dfrac}
    {consumed rem taken rest : List (BitVec 8)}
    (hbase : basePtr.toNat + consumed.length = curPtr.toNat)
    (hcur : curPtr.toNat + rem.length = endPtr.toNat)
    (hva : endPtr.toNat ≤ USER_VA_LIMIT)
    (hrem : rem = taken ++ rest) :
    (ptsTo basePtr dq consumed ∗
      ptsTo curPtr dq taken ∗
      SliceCursorOwn (curPtr + BitVec.ofNat 64 taken.length) endPtr dq rest) ⊢
      SliceWindowOwn basePtr (curPtr + BitVec.ofNat 64 taken.length) endPtr dq
        (consumed ++ taken) rest :=
  SliceWindowOwnG.rejoin_step hbase hcur hva hrem

/-- Advance `SliceWindowOwn` across `rem = taken ++ rest`, growing `consumed` to
    `consumed ++ taken` while preserving `(consumed ++ taken) ++ rest = consumed ++ rem`
    and the underlying `ptsTo basePtr dq fullWireBytes` assertion. -/
theorem SliceWindowOwn.advance {basePtr curPtr endPtr : BitVec 64} {dq : Dfrac}
    {consumed rem taken rest : List (BitVec 8)} (hrem : rem = taken ++ rest) :
    SliceWindowOwn basePtr curPtr endPtr dq consumed rem ⊢
      (⌜(consumed ++ taken) ++ rest = consumed ++ rem ∧
          curPtr.toNat + taken.length ≤ endPtr.toNat⌝ ∗
        SliceWindowOwn basePtr (curPtr + BitVec.ofNat 64 taken.length) endPtr dq
          (consumed ++ taken) rest) :=
  SliceWindowOwnG.advance hrem

/-- Recover the intact full-buffer `ptsTo basePtr dq fullWireBytes` from `SliceWindowOwn` at any
    cursor position (`fullWireBytes = consumed ++ rem`). -/
theorem SliceWindowOwn.finish {basePtr curPtr endPtr : BitVec 64} {dq : Dfrac}
    {consumed rem fullWireBytes : List (BitVec 8)}
    (hfull : fullWireBytes = consumed ++ rem) :
    SliceWindowOwn basePtr curPtr endPtr dq consumed rem ⊢
      (⌜basePtr.toNat + consumed.length = curPtr.toNat ∧
          curPtr.toNat + rem.length = endPtr.toNat ∧
          basePtr.toNat + fullWireBytes.length = endPtr.toNat ∧
          endPtr.toNat ≤ USER_VA_LIMIT⌝ ∗
        ptsTo basePtr dq fullWireBytes) :=
  SliceWindowOwnG.finish hfull

/-- Recover `ptsTo basePtr dq fullWireBytes` when `SliceWindowOwn` reaches `endPtr` (`rem = []`). -/
theorem SliceWindowOwn.finish_eof (basePtr endPtr : BitVec 64) (dq : Dfrac)
    (fullWireBytes : List (BitVec 8)) :
    SliceWindowOwn basePtr endPtr endPtr dq fullWireBytes [] ⊢
      (⌜basePtr.toNat + fullWireBytes.length = endPtr.toNat ∧
          endPtr.toNat ≤ USER_VA_LIMIT⌝ ∗
        ptsTo basePtr dq fullWireBytes) :=
  SliceWindowOwnG.finish_eof basePtr endPtr dq fullWireBytes

/-! ### Sub-Slice Carving & Rejoining for Length-Delimited Records (`decodeLenDelim`) -/

/-- Carve a bounded sub-cursor `[curPtr, curPtr + fieldLen)` for nested length-delimited record
    decoding alongside the outer tail cursor `[curPtr + fieldLen, endPtr)`. -/
theorem SliceCursorOwn.carve_subslice {curPtr endPtr : BitVec 64} {dq : Dfrac}
    {rem payload outerRest : List (BitVec 8)} {fieldLen : Nat}
    (hrem : rem = payload ++ outerRest) (hlen : payload.length = fieldLen) :
    SliceCursorOwn curPtr endPtr dq rem ⊢
      (SliceCursorOwn curPtr (curPtr + BitVec.ofNat 64 fieldLen) dq payload ∗
        SliceCursorOwn (curPtr + BitVec.ofNat 64 fieldLen) endPtr dq outerRest) :=
  SliceCursorOwnG.carve_subslice hrem hlen

/-- Rejoin a nested sub-cursor `[curPtr, curPtr + payload.length)` with the outer tail cursor
    `[curPtr + payload.length, endPtr)`. -/
theorem SliceCursorOwn.rejoin_subslice {curPtr endPtr : BitVec 64} {dq : Dfrac}
    (payload outerRest : List (BitVec 8)) :
    (SliceCursorOwn curPtr (curPtr + BitVec.ofNat 64 payload.length) dq payload ∗
      SliceCursorOwn (curPtr + BitVec.ofNat 64 payload.length) endPtr dq outerRest) ⊢
      SliceCursorOwn curPtr endPtr dq (payload ++ outerRest) :=
  SliceCursorOwnG.rejoin_subslice payload outerRest

/-- Carve a nested `SliceWindowOwn` over `[curPtr, curPtr + fieldLen)` from an outer
    `SliceWindowOwn`, preserving `ptsTo basePtr dq consumed` and outer tail `[curPtr + fieldLen, endPtr)`. -/
theorem SliceWindowOwn.carve_subslice {basePtr curPtr endPtr : BitVec 64} {dq : Dfrac}
    {consumed rem payload outerRest : List (BitVec 8)} {fieldLen : Nat}
    (hrem : rem = payload ++ outerRest) (hlen : payload.length = fieldLen) :
    SliceWindowOwn basePtr curPtr endPtr dq consumed rem ⊢
      (⌜basePtr.toNat + consumed.length = curPtr.toNat⌝ ∗
        ptsTo basePtr dq consumed ∗
        SliceWindowOwn curPtr curPtr (curPtr + BitVec.ofNat 64 fieldLen) dq [] payload ∗
        SliceCursorOwn (curPtr + BitVec.ofNat 64 fieldLen) endPtr dq outerRest) :=
  SliceWindowOwnG.carve_subslice hrem hlen

/-- Rejoin a completed (or partially advanced) nested `SliceWindowOwn` over `[curPtr, curPtr + payload.length)`
    with `ptsTo basePtr dq consumed` and outer tail `SliceCursorOwn (curPtr + payload.length) endPtr dq outerRest`
    into `SliceWindowOwn basePtr (curPtr + payload.length) endPtr dq (consumed ++ payload) outerRest`. -/
theorem SliceWindowOwn.rejoin_subslice {basePtr curPtr innerCur endPtr : BitVec 64} {dq : Dfrac}
    {consumed innerConsumed innerRem payload outerRest : List (BitVec 8)}
    (hpay : innerConsumed ++ innerRem = payload) :
    (⌜basePtr.toNat + consumed.length = curPtr.toNat⌝ ∗
      ptsTo basePtr dq consumed ∗
      SliceWindowOwn curPtr innerCur (curPtr + BitVec.ofNat 64 payload.length)
        dq innerConsumed innerRem ∗
      SliceCursorOwn (curPtr + BitVec.ofNat 64 payload.length) endPtr dq outerRest) ⊢
      SliceWindowOwn basePtr (curPtr + BitVec.ofNat 64 payload.length) endPtr dq
        (consumed ++ payload) outerRest :=
  SliceWindowOwnG.rejoin_subslice hpay

/-- Split `RustSliceRefCellOwn` into paired `ptsToU64` fields (`curPtr` at `+0`, `rem.length` at `+8`). -/
theorem RustSliceRefCellOwn.split_u64 (cellAddr curPtr endPtr : BitVec 64) (dq : Dfrac)
    (rem : List (BitVec 8)) :
    RustSliceRefCellOwn cellAddr curPtr endPtr dq rem =
      (ptsToU64 cellAddr .full curPtr ∗
        ptsToU64 (cellAddr + 8#64) .full (BitVec.ofNat 64 rem.length) ∗
        SliceCursorOwn curPtr endPtr dq rem) :=
  RustSliceRefCellOwnG.split_u64 cellAddr curPtr endPtr dq rem

/-- Split `PtrEndCellOwn` into paired `ptsToU64` fields (`curPtr` at `+0`, `endPtr` at `+8`). -/
theorem PtrEndCellOwn.split_u64 (cellAddr curPtr endPtr : BitVec 64) (dq : Dfrac)
    (rem : List (BitVec 8)) :
    PtrEndCellOwn cellAddr curPtr endPtr dq rem =
      (ptsToU64 cellAddr .full curPtr ∗
        ptsToU64 (cellAddr + 8#64) .full endPtr ∗
        SliceCursorOwn curPtr endPtr dq rem) :=
  PtrEndCellOwnG.split_u64 cellAddr curPtr endPtr dq rem

/-! ## 2. Write-Buffer Cursor (`BufMutSliceOwn`) & `Vec<u8>` Output Buffer (`VecBufMutOwn`) -/

/-- Mutable output byte-buffer cursor over `[basePtr, basePtr + cap)` with `written` bytes
    initialized and `cap - written.length` uninitialized spare capacity. -/
@[expose] def BufMutSliceOwn (basePtr : BitVec 64) (written : List (BitVec 8))
    (cap : Nat) : SepProp :=
  ⌜written.length ≤ cap ∧ basePtr.toNat + cap ≤ USER_VA_LIMIT⌝ ∗
    ptsTo basePtr .full written ∗
    ptsToUninit (basePtr + BitVec.ofNat 64 written.length) (cap - written.length)

/-- Initialize `BufMutSliceOwn basePtr [] cap` from an uninitialized buffer `ptsToUninit basePtr cap`. -/
theorem BufMutSliceOwn.init {basePtr : BitVec 64} {cap : Nat}
    (hva : basePtr.toNat + cap ≤ USER_VA_LIMIT) :
    ptsToUninit basePtr cap ⊢ BufMutSliceOwn basePtr [] cap :=
  BufMutSliceOwnG.init hva

/-- Unpack `BufMutSliceOwn` into `ptsTo basePtr .full written`, spare `ptsToUninit`, and bounds. -/
theorem BufMutSliceOwn.finish (basePtr : BitVec 64) (written : List (BitVec 8)) (cap : Nat) :
    BufMutSliceOwn basePtr written cap ⊢
      (⌜written.length ≤ cap ∧ basePtr.toNat + cap ≤ USER_VA_LIMIT⌝ ∗
        ptsTo basePtr .full written ∗
        ptsToUninit (basePtr + BitVec.ofNat 64 written.length) (cap - written.length)) :=
  Entails.rfl

/-- Commit a newly written `chunk` at `basePtr + written.length` into `BufMutSliceOwn`. -/
theorem BufMutSliceOwn.commit_slice {basePtr : BitVec 64} {written chunk : List (BitVec 8)}
    {cap : Nat}
    (hcap : written.length + chunk.length ≤ cap)
    (hva : basePtr.toNat + cap ≤ USER_VA_LIMIT) :
    (ptsTo basePtr .full written ∗
      ptsTo (basePtr + BitVec.ofNat 64 written.length) .full chunk ∗
      ptsToUninit (basePtr + BitVec.ofNat 64 (written.length + chunk.length))
        (cap - (written.length + chunk.length))) ⊢
      BufMutSliceOwn basePtr (written ++ chunk) cap :=
  BufMutSliceOwnG.commit_slice hcap hva

/-- Carve `chunk.length` uninitialized bytes at `basePtr + written.length` with a closing wand
    producing `BufMutSliceOwn basePtr (written ++ chunk) cap` and exact remaining capacity
    `cap - (written.length + chunk.length)`. -/
theorem BufMutSliceOwn.put_slice {basePtr : BitVec 64} {written : List (BitVec 8)} {cap : Nat}
    (chunk : List (BitVec 8)) (hcap : written.length + chunk.length ≤ cap) :
    BufMutSliceOwn basePtr written cap ⊢
      (ptsToUninit (basePtr + BitVec.ofNat 64 written.length) chunk.length ∗
        (ptsTo (basePtr + BitVec.ofNat 64 written.length) .full chunk -∗
          (⌜(written ++ chunk).length = written.length + chunk.length ∧
              cap - (written ++ chunk).length = cap - (written.length + chunk.length)⌝ ∗
            BufMutSliceOwn basePtr (written ++ chunk) cap))) :=
  BufMutSliceOwnG.put_slice chunk hcap

/-- Append a single byte `b` (`written ++ [b]`, remaining capacity `cap - (written.length + 1)`). -/
theorem BufMutSliceOwn.put_byte {basePtr : BitVec 64} {written : List (BitVec 8)} {cap : Nat}
    (b : BitVec 8) (hcap : written.length + 1 ≤ cap) :
    BufMutSliceOwn basePtr written cap ⊢
      (ptsToUninit (basePtr + BitVec.ofNat 64 written.length) 1 ∗
        (ptsTo (basePtr + BitVec.ofNat 64 written.length) .full [b] -∗
          (⌜(written ++ [b]).length = written.length + 1 ∧
              cap - (written ++ [b]).length = cap - (written.length + 1)⌝ ∗
            BufMutSliceOwn basePtr (written ++ [b]) cap))) :=
  BufMutSliceOwnG.put_byte b hcap

/-- Append a canonical LEB128 varint `encodeVarint v` (`written ++ encodeVarint v`, remaining
    capacity `cap - (written.length + (encodeVarint v).length)`). -/
theorem BufMutSliceOwn.put_varint {basePtr : BitVec 64} {written : List (BitVec 8)} {cap : Nat}
    (v : BitVec 64) (hcap : written.length + (encodeVarint v).length ≤ cap) :
    BufMutSliceOwn basePtr written cap ⊢
      (ptsToUninit (basePtr + BitVec.ofNat 64 written.length) (encodeVarint v).length ∗
        (ptsTo (basePtr + BitVec.ofNat 64 written.length) .full (encodeVarint v) -∗
          (⌜(written ++ encodeVarint v).length = written.length + (encodeVarint v).length ∧
              cap - (written ++ encodeVarint v).length =
                cap - (written.length + (encodeVarint v).length)⌝ ∗
            BufMutSliceOwn basePtr (written ++ encodeVarint v) cap))) :=
  BufMutSliceOwnG.put_varint v hcap

/-- Variant of `BufMutSliceOwn.put_varint` requiring only worst-case 10-byte spare capacity
    (`written.length + 10 ≤ cap`). -/
theorem BufMutSliceOwn.put_varint_of_spare10 {basePtr : BitVec 64} {written : List (BitVec 8)}
    {cap : Nat} (v : BitVec 64) (hcap10 : written.length + 10 ≤ cap) :
    BufMutSliceOwn basePtr written cap ⊢
      (ptsToUninit (basePtr + BitVec.ofNat 64 written.length) (encodeVarint v).length ∗
        (ptsTo (basePtr + BitVec.ofNat 64 written.length) .full (encodeVarint v) -∗
          (⌜(written ++ encodeVarint v).length = written.length + (encodeVarint v).length ∧
              cap - (written ++ encodeVarint v).length =
                cap - (written.length + (encodeVarint v).length)⌝ ∗
            BufMutSliceOwn basePtr (written ++ encodeVarint v) cap))) :=
  BufMutSliceOwnG.put_varint_of_spare10 v hcap10

/-- Append a Protocol Buffers field key `encodeKey tag wt` (`written ++ encodeKey tag wt`,
    remaining capacity `cap - (written.length + (encodeKey tag wt).length)`). -/
theorem BufMutSliceOwn.put_key {basePtr : BitVec 64} {written : List (BitVec 8)} {cap : Nat}
    (tag : UInt32) (wt : WireType)
    (hcap : written.length + (encodeKey tag wt).length ≤ cap) :
    BufMutSliceOwn basePtr written cap ⊢
      (ptsToUninit (basePtr + BitVec.ofNat 64 written.length) (encodeKey tag wt).length ∗
        (ptsTo (basePtr + BitVec.ofNat 64 written.length) .full (encodeKey tag wt) -∗
          (⌜(written ++ encodeKey tag wt).length = written.length + (encodeKey tag wt).length ∧
              cap - (written ++ encodeKey tag wt).length =
                cap - (written.length + (encodeKey tag wt).length)⌝ ∗
            BufMutSliceOwn basePtr (written ++ encodeKey tag wt) cap))) :=
  BufMutSliceOwnG.put_key tag wt hcap

/-- Append a tagged length-delimited field `encodeTaggedLenDelim tag payload`
    (`written ++ encodeKey tag .lengthDelimited ++ encodeLenDelim payload`). -/
theorem BufMutSliceOwn.put_len_delim {basePtr : BitVec 64} {written : List (BitVec 8)} {cap : Nat}
    (tag : UInt32) (payload : List (BitVec 8))
    (hcap : written.length + (encodeTaggedLenDelim tag payload).length ≤ cap) :
    BufMutSliceOwn basePtr written cap ⊢
      (ptsToUninit (basePtr + BitVec.ofNat 64 written.length)
          (encodeTaggedLenDelim tag payload).length ∗
        (ptsTo (basePtr + BitVec.ofNat 64 written.length) .full
            (encodeTaggedLenDelim tag payload) -∗
          (⌜(written ++ encodeTaggedLenDelim tag payload).length =
                written.length + (encodeTaggedLenDelim tag payload).length ∧
              cap - (written ++ encodeTaggedLenDelim tag payload).length =
                cap - (written.length + (encodeTaggedLenDelim tag payload).length)⌝ ∗
            BufMutSliceOwn basePtr (written ++ encodeTaggedLenDelim tag payload) cap))) :=
  BufMutSliceOwnG.put_len_delim tag payload hcap

/-- Append an untagged length-delimited payload `encodeLenDelim payload`
    (`written ++ encodeLenDelim payload`). -/
theorem BufMutSliceOwn.put_raw_len_delim {basePtr : BitVec 64} {written : List (BitVec 8)}
    {cap : Nat} (payload : List (BitVec 8))
    (hcap : written.length + (encodeLenDelim payload).length ≤ cap) :
    BufMutSliceOwn basePtr written cap ⊢
      (ptsToUninit (basePtr + BitVec.ofNat 64 written.length) (encodeLenDelim payload).length ∗
        (ptsTo (basePtr + BitVec.ofNat 64 written.length) .full (encodeLenDelim payload) -∗
          (⌜(written ++ encodeLenDelim payload).length =
                written.length + (encodeLenDelim payload).length ∧
              cap - (written ++ encodeLenDelim payload).length =
                cap - (written.length + (encodeLenDelim payload).length)⌝ ∗
            BufMutSliceOwn basePtr (written ++ encodeLenDelim payload) cap))) :=
  BufMutSliceOwnG.put_raw_len_delim payload hcap

/-- 24-byte `Vec<u8>` header scalar fields at `vecAddr`. -/
@[expose] def VecHeaderOwn (layout : VecHeaderLayout) (vecAddr dataPtr : BitVec 64)
    (len cap : Nat) : SepProp :=
  match layout with
  | .rustCapPtrLen =>
      ptsToU64 vecAddr .full (BitVec.ofNat 64 cap) ∗
      ptsToU64 (vecAddr + 8#64) .full dataPtr ∗
      ptsToU64 (vecAddr + 16#64) .full (BitVec.ofNat 64 len)
  | .cPtrLenCap =>
      ptsToU64 vecAddr .full dataPtr ∗
      ptsToU64 (vecAddr + 8#64) .full (BitVec.ofNat 64 len) ∗
      ptsToU64 (vecAddr + 16#64) .full (BitVec.ofNat 64 cap)

/-- Pre-reserved `Vec<u8>` output buffer (`VecHeaderOwn` + `BufMutSliceOwn`). -/
@[expose] def VecBufMutOwn (vecAddr dataPtr : BitVec 64) (written : List (BitVec 8))
    (cap : Nat) (layout : VecHeaderLayout := .rustCapPtrLen) : SepProp :=
  ⌜vecAddr.toNat + 24 ≤ USER_VA_LIMIT⌝ ∗
    VecHeaderOwn layout vecAddr dataPtr written.length cap ∗
    BufMutSliceOwn dataPtr written cap

/-! ## 3. `VarintLoopInv`, `prost::encoding` `AbiSpec` Templates, & `ProtoDecodeLoopInv` -/

/-! ### 3.1 LEB128 Partial-Accumulator Loop Invariant (`VarintLoopInv`) -/

/-- Spatial LEB128 decoder loop invariant pairing `VarintLoopPure` with `SliceWindowOwn` so raw
    wire bytes `prevConsumed ++ rem₀` stay intact across multi-byte varint loops. -/
@[expose] def VarintLoopInv (basePtr startPtr curPtr endPtr : BitVec 64) (dq : Dfrac)
    (prevConsumed rem₀ taken rem : List (BitVec 8))
    (i shift : Nat) (acc : BitVec 64) : SepProp :=
  ⌜startPtr.toNat = basePtr.toNat + prevConsumed.length ∧
    curPtr = startPtr + BitVec.ofNat 64 i ∧
    VarintLoopPure rem₀ taken rem i shift acc⌝ ∗
    SliceWindowOwn basePtr curPtr endPtr dq (prevConsumed ++ taken) rem

/-- Initialize `VarintLoopInv` from `SliceWindowOwn` at `curPtr = startPtr`. -/
theorem VarintLoopInv.init {basePtr startPtr endPtr : BitVec 64} {dq : Dfrac}
    {prevConsumed rem₀ : List (BitVec 8)} :
    SliceWindowOwn basePtr startPtr endPtr dq prevConsumed rem₀ ⊢
      VarintLoopInv basePtr startPtr startPtr endPtr dq prevConsumed rem₀ [] rem₀ 0 0 0#64 :=
  VarintLoopInvG.init

/-! ### 3.2 Standard `prost::encoding` Function `AbiSpec` Templates (`FrameX16` / `FrameX30`) -/

/-- AAPCS64 `AbiSpec` for `prost::encoding::decode_varint(buf: &mut &[u8]) -> Result<u64, DecodeError>`. -/
@[expose] def decodeVarintSliceSpec (curPtr endPtr : BitVec 64) (dq : Dfrac)
    (rem : List (BitVec 8)) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => RustSliceRefCellOwn rb.x0 curPtr endPtr dq rem
  post := fun rb rb' =>
    (decodeVarint rem).casesOn
      (⌜rb'.x0 = 1#64⌝ ∗
        ∃ₛ (errTaken errRest : List (BitVec 8)),
          ⌜rem = errTaken ++ errRest⌝ ∗
          ptsTo curPtr dq errTaken ∗
          RustSliceRefCellOwn rb.x0 (curPtr + BitVec.ofNat 64 errTaken.length) endPtr dq errRest)
      (fun res =>
        let n := rem.length - res.2.length
        ⌜rb'.x0 = 0#64 ∧ rb'.x1 = res.1⌝ ∗
          ptsTo curPtr dq (rem.take n) ∗
          RustSliceRefCellOwn rb.x0 (curPtr + BitVec.ofNat 64 n) endPtr dq res.2)

theorem decodeVarintSliceSpec_frameX16 (curPtr endPtr : BitVec 64) (dq : Dfrac)
    (rem : List (BitVec 8)) (stackNeed : Nat := 0) :
    (decodeVarintSliceSpec curPtr endPtr dq rem stackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem decodeVarintSliceSpec_frameX30 (curPtr endPtr : BitVec 64) (dq : Dfrac)
    (rem : List (BitVec 8)) (stackNeed : Nat := 0) :
    (decodeVarintSliceSpec curPtr endPtr dq rem stackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Window-preserving `AbiSpec` companion for `decode_varint(&mut &[u8])` operating directly over
    `SliceWindowOwn basePtr curPtr endPtr dq consumed rem` so `ptsTo basePtr dq rawWireBytes`
    remains intact across both `Ok` and `Err` outcomes. -/
@[expose] def decodeVarintWindowSpec (basePtr curPtr endPtr : BitVec 64) (dq : Dfrac)
    (consumed rem : List (BitVec 8)) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ptsTo rb.x0 .full (Arm64.leBytes64 curPtr ++ Arm64.leBytes64 (BitVec.ofNat 64 rem.length)) ∗
      SliceWindowOwn basePtr curPtr endPtr dq consumed rem
  post := fun rb rb' =>
    (decodeVarint rem).casesOn
      (⌜rb'.x0 = 1#64⌝ ∗
        ∃ₛ (errTaken errRest : List (BitVec 8)),
          ⌜rem = errTaken ++ errRest⌝ ∗
          ptsTo rb.x0 .full
            (Arm64.leBytes64 (curPtr + BitVec.ofNat 64 errTaken.length) ++
              Arm64.leBytes64 (BitVec.ofNat 64 errRest.length)) ∗
          SliceWindowOwn basePtr (curPtr + BitVec.ofNat 64 errTaken.length) endPtr dq
            (consumed ++ errTaken) errRest)
      (fun res =>
        let n := rem.length - res.2.length
        ⌜rb'.x0 = 0#64 ∧ rb'.x1 = res.1⌝ ∗
          ptsTo rb.x0 .full
            (Arm64.leBytes64 (curPtr + BitVec.ofNat 64 n) ++
              Arm64.leBytes64 (BitVec.ofNat 64 res.2.length)) ∗
          SliceWindowOwn basePtr (curPtr + BitVec.ofNat 64 n) endPtr dq
            (consumed ++ rem.take n) res.2)

theorem decodeVarintWindowSpec_frameX16 (basePtr curPtr endPtr : BitVec 64) (dq : Dfrac)
    (consumed rem : List (BitVec 8)) (stackNeed : Nat := 0) :
    (decodeVarintWindowSpec basePtr curPtr endPtr dq consumed rem stackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem decodeVarintWindowSpec_frameX30 (basePtr curPtr endPtr : BitVec 64) (dq : Dfrac)
    (consumed rem : List (BitVec 8)) (stackNeed : Nat := 0) :
    (decodeVarintWindowSpec basePtr curPtr endPtr dq consumed rem stackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- Lift any `AbiCallOk` proof of `decodeVarintSliceSpec` to `decodeVarintWindowSpec`, preserving
    the caller's `SliceWindowOwn` prefix `consumed` automatically. -/
theorem decodeVarintWindow_of_slice {onExit : ProcessOutcome → Prop} {entry : BitVec 64}
    {ctx : SepProp} {basePtr curPtr endPtr : BitVec 64} {dq : Dfrac}
    {consumed rem : List (BitVec 8)} {stackNeed : Nat}
    (hok : AbiCallOk onExit entry ctx (decodeVarintSliceSpec curPtr endPtr dq rem stackNeed)) :
    AbiCallOk onExit entry ctx
      (decodeVarintWindowSpec basePtr curPtr endPtr dq consumed rem stackNeed) := by
  let R : SepProp :=
    ⌜basePtr.toNat + consumed.length = curPtr.toNat ∧
      curPtr.toNat + rem.length = endPtr.toNat ∧
      endPtr.toNat ≤ USER_VA_LIMIT⌝ ∗
      ptsTo basePtr dq consumed
  have hframed := AbiCallOk.frame R hok
  exact AbiCallOk.conseq
    (spec := (decodeVarintSliceSpec curPtr endPtr dq rem stackNeed).frame R)
    (Nat.le_refl _)
    (fun rb => decodeVarintWindow_pre_entailsG rb.x0 basePtr curPtr endPtr dq consumed rem)
    (fun rb rb' => decodeVarintWindow_post_entailsG rb.x0 basePtr curPtr endPtr rb'.x0 rb'.x1 dq consumed rem)
    hframed

/-- Register postcondition for a successful `decode_key` return under `abi`. -/
@[expose] def KeyOkRegs (abi : KeyReturnAbi) (rb' : MachineRegs)
    (tag : UInt32) (wt : WireType) : Prop :=
  KeyOkVals abi rb'.x0 rb'.x1 tag wt

/-- AAPCS64 `AbiSpec` for `prost::encoding::decode_key(buf: &mut &[u8]) -> Result<(u32, WireType), DecodeError>`. -/
@[expose] def decodeKeySpec (curPtr endPtr : BitVec 64) (dq : Dfrac)
    (rem : List (BitVec 8)) (stackNeed : Nat := 0)
    (abi : KeyReturnAbi := .resultTagWtPacked) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb => RustSliceRefCellOwn rb.x0 curPtr endPtr dq rem
  post := fun rb rb' =>
    (decodeKey rem).casesOn
      (⌜rb'.x0 = 1#64⌝ ∗
        ∃ₛ (errTaken errRest : List (BitVec 8)),
          ⌜rem = errTaken ++ errRest⌝ ∗
          ptsTo curPtr dq errTaken ∗
          RustSliceRefCellOwn rb.x0 (curPtr + BitVec.ofNat 64 errTaken.length) endPtr dq errRest)
      (fun res =>
        let tag := res.1
        let wt := res.2.1
        let rest := res.2.2
        let n := rem.length - rest.length
        ⌜KeyOkRegs abi rb' tag wt⌝ ∗
          ptsTo curPtr dq (rem.take n) ∗
          RustSliceRefCellOwn rb.x0 (curPtr + BitVec.ofNat 64 n) endPtr dq rest)

theorem decodeKeySpec_frameX16 (curPtr endPtr : BitVec 64) (dq : Dfrac)
    (rem : List (BitVec 8)) (stackNeed : Nat := 0)
    (abi : KeyReturnAbi := .resultTagWtPacked) :
    (decodeKeySpec curPtr endPtr dq rem stackNeed abi).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem decodeKeySpec_frameX30 (curPtr endPtr : BitVec 64) (dq : Dfrac)
    (rem : List (BitVec 8)) (stackNeed : Nat := 0)
    (abi : KeyReturnAbi := .resultTagWtPacked) :
    (decodeKeySpec curPtr endPtr dq rem stackNeed abi).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- AAPCS64 `AbiSpec` for bounded-depth field skipping (`AtomSep.Pure.Protobuf.skipField wt depth rem`). -/
@[expose] def skipFieldSpec (wt : WireType) (depth : Nat)
    (curPtr endPtr : BitVec 64) (dq : Dfrac) (rem : List (BitVec 8))
    (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜depth ≤ recursionLimit ∧
      rb.x0.setWidth 8 = wt.toCode ∧
      rb.x2 = BitVec.ofNat 64 depth⌝ ∗
      RustSliceRefCellOwn rb.x1 curPtr endPtr dq rem
  post := fun rb rb' =>
    (skipField wt depth rem).casesOn
      (⌜rb'.x0 ≠ 0#64⌝ ∗
        ∃ₛ (errTaken errRest : List (BitVec 8)),
          ⌜rem = errTaken ++ errRest⌝ ∗
          ptsTo curPtr dq errTaken ∗
          RustSliceRefCellOwn rb.x1 (curPtr + BitVec.ofNat 64 errTaken.length) endPtr dq errRest)
      (fun rest =>
        let n := rem.length - rest.length
        ⌜rb'.x0 = 0#64⌝ ∗
          ptsTo curPtr dq (rem.take n) ∗
          RustSliceRefCellOwn rb.x1 (curPtr + BitVec.ofNat 64 n) endPtr dq rest)

theorem skipFieldSpec_frameX16 (wt : WireType) (depth : Nat)
    (curPtr endPtr : BitVec 64) (dq : Dfrac) (rem : List (BitVec 8))
    (stackNeed : Nat := 0) :
    (skipFieldSpec wt depth curPtr endPtr dq rem stackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem skipFieldSpec_frameX30 (wt : WireType) (depth : Nat)
    (curPtr endPtr : BitVec 64) (dq : Dfrac) (rem : List (BitVec 8))
    (stackNeed : Nat := 0) :
    (skipFieldSpec wt depth curPtr endPtr dq rem stackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- AAPCS64 `AbiSpec` for `prost::encoding::skip_field(wt, tag, buf, ctx)` matching
    `AtomSep.Pure.Protobuf.skipFieldWithTag wt tag depth rem` (`depth ≤ 100`). -/
@[expose] def skipFieldWithTagSpec (wt : WireType) (tag : UInt32) (depth : Nat)
    (curPtr endPtr : BitVec 64) (dq : Dfrac) (rem : List (BitVec 8))
    (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜depth ≤ recursionLimit ∧
      rb.x0.setWidth 8 = wt.toCode ∧
      rb.x1.setWidth 32 = tag.toBitVec ∧
      rb.x3.setWidth 32 = BitVec.ofNat 32 depth⌝ ∗
      RustSliceRefCellOwn rb.x2 curPtr endPtr dq rem
  post := fun rb rb' =>
    (skipFieldWithTag wt tag depth rem).casesOn
      (⌜rb'.x0 ≠ 0#64⌝ ∗
        ∃ₛ (errTaken errRest : List (BitVec 8)),
          ⌜rem = errTaken ++ errRest⌝ ∗
          ptsTo curPtr dq errTaken ∗
          RustSliceRefCellOwn rb.x2 (curPtr + BitVec.ofNat 64 errTaken.length) endPtr dq errRest)
      (fun rest =>
        let n := rem.length - rest.length
        ⌜rb'.x0 = 0#64⌝ ∗
          ptsTo curPtr dq (rem.take n) ∗
          RustSliceRefCellOwn rb.x2 (curPtr + BitVec.ofNat 64 n) endPtr dq rest)

theorem skipFieldWithTagSpec_frameX16 (wt : WireType) (tag : UInt32) (depth : Nat)
    (curPtr endPtr : BitVec 64) (dq : Dfrac) (rem : List (BitVec 8))
    (stackNeed : Nat := 0) :
    (skipFieldWithTagSpec wt tag depth curPtr endPtr dq rem stackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem skipFieldWithTagSpec_frameX30 (wt : WireType) (tag : UInt32) (depth : Nat)
    (curPtr endPtr : BitVec 64) (dq : Dfrac) (rem : List (BitVec 8))
    (stackNeed : Nat := 0) :
    (skipFieldWithTagSpec wt tag depth curPtr endPtr dq rem stackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- AAPCS64 `AbiSpec` for encoding a canonical LEB128 varint `rb.x0` into a `BufMutSliceOwn`
    at write cursor `rb.x1 = basePtr + written.length`, returning the advanced write pointer in `rb'.x0`
    and `BufMutSliceOwn basePtr (written ++ encodeVarint rb.x0) cap`. -/
@[expose] def encodeVarintBufSpec (basePtr : BitVec 64) (written : List (BitVec 8))
    (cap : Nat) (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜rb.x1 = basePtr + BitVec.ofNat 64 written.length ∧
      written.length + (encodeVarint rb.x0).length ≤ cap⌝ ∗
      BufMutSliceOwn basePtr written cap
  post := fun rb rb' =>
    ⌜rb'.x0 = basePtr + BitVec.ofNat 64 (written.length + (encodeVarint rb.x0).length)⌝ ∗
      BufMutSliceOwn basePtr (written ++ encodeVarint rb.x0) cap

theorem encodeVarintBufSpec_frameX16 (basePtr : BitVec 64) (written : List (BitVec 8))
    (cap : Nat) (stackNeed : Nat := 0) :
    (encodeVarintBufSpec basePtr written cap stackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem encodeVarintBufSpec_frameX30 (basePtr : BitVec 64) (written : List (BitVec 8))
    (cap : Nat) (stackNeed : Nat := 0) :
    (encodeVarintBufSpec basePtr written cap stackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-- AAPCS64 `AbiSpec` for `encode_varint(val: u64, buf: &mut Vec<u8>)` over a pre-reserved
    `VecBufMutOwn rb.x1 dataPtr written cap layout`. -/
@[expose] def encodeVarintVecSpec (dataPtr : BitVec 64) (written : List (BitVec 8))
    (cap : Nat) (layout : VecHeaderLayout := .rustCapPtrLen)
    (stackNeed : Nat := 0) : AbiSpec where
  stackNeed := stackNeed
  pre := fun rb =>
    ⌜written.length + (encodeVarint rb.x0).length ≤ cap⌝ ∗
      VecBufMutOwn rb.x1 dataPtr written cap layout
  post := fun rb _rb' =>
    VecBufMutOwn rb.x1 dataPtr (written ++ encodeVarint rb.x0) cap layout

theorem encodeVarintVecSpec_frameX16 (dataPtr : BitVec 64) (written : List (BitVec 8))
    (cap : Nat) (layout : VecHeaderLayout := .rustCapPtrLen)
    (stackNeed : Nat := 0) :
    (encodeVarintVecSpec dataPtr written cap layout stackNeed).FrameX16 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem encodeVarintVecSpec_frameX30 (dataPtr : BitVec 64) (written : List (BitVec 8))
    (cap : Nat) (layout : VecHeaderLayout := .rustCapPtrLen)
    (stackNeed : Nat := 0) :
    (encodeVarintVecSpec dataPtr written cap layout stackNeed).FrameX30 :=
  ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩

/-! ### 3.3 Multi-Field Message Decoding Loop Invariant (`ProtoDecodeLoopInv`) -/

/-- Multi-field message decoding loop invariant coupling `stateOwn curState` with `SliceWindowOwn`. -/
@[expose] def ProtoDecodeLoopInv {S : Type}
    (stepField : S → UInt32 → WireType → List (BitVec 8) → Option (S × List (BitVec 8)))
    (stateOwn : S → SepProp)
    (basePtr curPtr endPtr : BitVec 64) (dq : Dfrac)
    (rawWireBytes consumed rem : List (BitVec 8))
    (initState curState : S) : SepProp :=
  ⌜rawWireBytes = consumed ++ rem ∧
    protoDecodeMessage stepField initState rawWireBytes =
      protoDecodeMessage stepField curState rem⌝ ∗
    stateOwn curState ∗
    SliceWindowOwn basePtr curPtr endPtr dq consumed rem

/-- Enter `ProtoDecodeLoopInv` at the beginning of a wire message (`consumed = []`, `rem = rawWireBytes`). -/
theorem ProtoDecodeLoopInv.init {S : Type}
    (stepField : S → UInt32 → WireType → List (BitVec 8) → Option (S × List (BitVec 8)))
    (stateOwn : S → SepProp)
    (basePtr endPtr : BitVec 64) (dq : Dfrac)
    (rawWireBytes : List (BitVec 8)) (initState : S) :
    (stateOwn initState ∗ SliceCursorOwn basePtr endPtr dq rawWireBytes) ⊢
      ProtoDecodeLoopInv stepField stateOwn basePtr basePtr endPtr dq
        rawWireBytes [] rawWireBytes initState initState :=
  ProtoDecodeLoopInvG.init stepField stateOwn basePtr endPtr dq rawWireBytes initState

/-- Advance `ProtoDecodeLoopInv` across one decoded field of arbitrary (possibly out-of-order) tag
    `tag` consuming `taken` wire bytes (`rem = taken ++ rest₂`), updating `stateOwn curState` to
    `stateOwn nextState` while preserving `rawWireBytes`. -/
theorem ProtoDecodeLoopInv.step_field {S : Type}
    {stepField : S → UInt32 → WireType → List (BitVec 8) → Option (S × List (BitVec 8))}
    (hstep : FieldStepNonIncreasing stepField)
    {stateOwn : S → SepProp}
    {basePtr curPtr endPtr : BitVec 64} {dq : Dfrac}
    {rawWireBytes consumed rem rest₁ taken rest₂ : List (BitVec 8)}
    {initState curState nextState : S} {tag : UInt32} {wt : WireType}
    (hrem : rem = taken ++ rest₂)
    (hk : decodeKey rem = some (tag, wt, rest₁))
    (hs : stepField curState tag wt rest₁ = some (nextState, rest₂)) :
    (ProtoDecodeLoopInv stepField stateOwn basePtr curPtr endPtr dq
        rawWireBytes consumed rem initState curState ∗
      (stateOwn curState -∗ stateOwn nextState)) ⊢
      ProtoDecodeLoopInv stepField stateOwn basePtr (curPtr + BitVec.ofNat 64 taken.length)
        endPtr dq rawWireBytes (consumed ++ taken) rest₂ initState nextState :=
  ProtoDecodeLoopInvG.step_field hstep hrem hk hs

/-- Last-wins scalar field transition for `ProtoDecodeLoopInv`: overwrites a scalar field via
    `setField curState val` (regardless of whether `tag` appeared earlier in the wire stream). -/
theorem ProtoDecodeLoopInv.step_scalar_last_wins {S α : Type}
    {stepField : S → UInt32 → WireType → List (BitVec 8) → Option (S × List (BitVec 8))}
    (hstep : FieldStepNonIncreasing stepField)
    {stateOwn : S → SepProp}
    {basePtr curPtr endPtr : BitVec 64} {dq : Dfrac}
    {rawWireBytes consumed rem rest₁ taken rest₂ : List (BitVec 8)}
    {initState curState : S} {tag : UInt32} {wt : WireType}
    (setField : S → α → S) (val : α)
    (hrem : rem = taken ++ rest₂)
    (hk : decodeKey rem = some (tag, wt, rest₁))
    (hs : stepField curState tag wt rest₁ = some (setField curState val, rest₂)) :
    (ProtoDecodeLoopInv stepField stateOwn basePtr curPtr endPtr dq
        rawWireBytes consumed rem initState curState ∗
      (stateOwn curState -∗ stateOwn (setField curState val))) ⊢
      ProtoDecodeLoopInv stepField stateOwn basePtr (curPtr + BitVec.ofNat 64 taken.length)
        endPtr dq rawWireBytes (consumed ++ taken) rest₂ initState (setField curState val) :=
  ProtoDecodeLoopInvG.step_scalar_last_wins hstep setField val hrem hk hs

/-- Repeated-field append transition for `ProtoDecodeLoopInv`: appends `elem` to `getList curState`
    (`getList curState ++ [elem]`) in wire arrival order. -/
theorem ProtoDecodeLoopInv.step_repeated_append {S α : Type}
    {stepField : S → UInt32 → WireType → List (BitVec 8) → Option (S × List (BitVec 8))}
    (hstep : FieldStepNonIncreasing stepField)
    {stateOwn : S → SepProp}
    {basePtr curPtr endPtr : BitVec 64} {dq : Dfrac}
    {rawWireBytes consumed rem rest₁ taken rest₂ : List (BitVec 8)}
    {initState curState : S} {tag : UInt32} {wt : WireType}
    (getList : S → List α) (setList : S → List α → S) (elem : α)
    (hrem : rem = taken ++ rest₂)
    (hk : decodeKey rem = some (tag, wt, rest₁))
    (hs : stepField curState tag wt rest₁ =
      some (setList curState (getList curState ++ [elem]), rest₂)) :
    (ProtoDecodeLoopInv stepField stateOwn basePtr curPtr endPtr dq
        rawWireBytes consumed rem initState curState ∗
      (stateOwn curState -∗ stateOwn (setList curState (getList curState ++ [elem])))) ⊢
      ProtoDecodeLoopInv stepField stateOwn basePtr (curPtr + BitVec.ofNat 64 taken.length)
        endPtr dq rawWireBytes (consumed ++ taken) rest₂
        initState (setList curState (getList curState ++ [elem])) :=
  ProtoDecodeLoopInvG.step_repeated_append hstep getList setList elem hrem hk hs

/-- Unknown-field skip transition for `ProtoDecodeLoopInv`: leaves `stateOwn curState` completely
    untouched while advancing `SliceWindowOwn` across the unknown key and skipped payload bytes. -/
theorem ProtoDecodeLoopInv.step_skip_unknown {S : Type}
    {stepField : S → UInt32 → WireType → List (BitVec 8) → Option (S × List (BitVec 8))}
    (hstep : FieldStepNonIncreasing stepField)
    {stateOwn : S → SepProp}
    {basePtr curPtr endPtr : BitVec 64} {dq : Dfrac}
    {rawWireBytes consumed rem rest₁ taken rest₂ : List (BitVec 8)}
    {initState curState : S} {tag : UInt32} {wt : WireType}
    (hrem : rem = taken ++ rest₂)
    (hk : decodeKey rem = some (tag, wt, rest₁))
    (hs : stepField curState tag wt rest₁ = some (curState, rest₂)) :
    ProtoDecodeLoopInv stepField stateOwn basePtr curPtr endPtr dq
      rawWireBytes consumed rem initState curState ⊢
      ProtoDecodeLoopInv stepField stateOwn basePtr (curPtr + BitVec.ofNat 64 taken.length)
        endPtr dq rawWireBytes (consumed ++ taken) rest₂ initState curState :=
  ProtoDecodeLoopInvG.step_skip_unknown hstep hrem hk hs

/-- Complete `ProtoDecodeLoopInv` when `curPtr = endPtr`: proves `rem = []`,
    `protoDecodeMessage stepField initState rawWireBytes = some curState`, and recovers the
    intact `ptsTo basePtr dq rawWireBytes` slice for downstream MAC / signature verification. -/
theorem ProtoDecodeLoopInv.finish_ok {S : Type}
    {stepField : S → UInt32 → WireType → List (BitVec 8) → Option (S × List (BitVec 8))}
    {stateOwn : S → SepProp}
    {basePtr curPtr endPtr : BitVec 64} {dq : Dfrac}
    {rawWireBytes consumed rem : List (BitVec 8)}
    {initState curState : S}
    (heof : curPtr = endPtr) :
    ProtoDecodeLoopInv stepField stateOwn basePtr curPtr endPtr dq
      rawWireBytes consumed rem initState curState ⊢
      (⌜rem = [] ∧
          rawWireBytes = consumed ∧
          protoDecodeMessage stepField initState rawWireBytes = some curState ∧
          basePtr.toNat + rawWireBytes.length = endPtr.toNat ∧
          endPtr.toNat ≤ USER_VA_LIMIT⌝ ∗
        stateOwn curState ∗
        ptsTo basePtr dq rawWireBytes) :=
  ProtoDecodeLoopInvG.finish_ok heof

/-- Exit `ProtoDecodeLoopInv` on a malformed field key (`rem ≠ []`, `decodeKey rem = none`),
    establishing `protoDecodeMessage stepField initState rawWireBytes = none` while still
    recovering the intact `ptsTo basePtr dq rawWireBytes` slice. -/
theorem ProtoDecodeLoopInv.finish_err_key {S : Type}
    {stepField : S → UInt32 → WireType → List (BitVec 8) → Option (S × List (BitVec 8))}
    {stateOwn : S → SepProp}
    {basePtr curPtr endPtr : BitVec 64} {dq : Dfrac}
    {rawWireBytes consumed rem : List (BitVec 8)}
    {initState curState : S}
    (hne : curPtr ≠ endPtr)
    (hk : decodeKey rem = none) :
    ProtoDecodeLoopInv stepField stateOwn basePtr curPtr endPtr dq
      rawWireBytes consumed rem initState curState ⊢
      (⌜protoDecodeMessage stepField initState rawWireBytes = none ∧
          basePtr.toNat + rawWireBytes.length = endPtr.toNat ∧
          endPtr.toNat ≤ USER_VA_LIMIT⌝ ∗
        stateOwn curState ∗
        ptsTo basePtr dq rawWireBytes) :=
  ProtoDecodeLoopInvG.finish_err_key hne hk

end AtomSep.Codec.Prost

end
