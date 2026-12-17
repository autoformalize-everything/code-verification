/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import ProofLib.Core.FastExec.Data
public import ProofLib.Core.FastExec.FastMem
public import ProofLib.Core.FastExec.PartialOverlay
meta import ProofLib.Core.FastExec.Data
meta import ProofLib.Core.FastExec.FastMem
meta import ProofLib.Core.FastExec.PartialOverlay

/-!
# Checkpoint Serialization & Elaboration-Time Constructor Macros (`ProofLib.Core.FastExec.CkptMacro`)

- **Layer / Role**: ISA-agnostic, zero-axiom checkpoint codec & term elaborator
  (`ProofLibFastExecCore`, zero target-ISA or `Iris` dependencies).
- **Purpose & Key Exports**:
  Constructing large `DirtyMap Cell`, `DirtyMap ByteTag`, `ByteTree`, `PartialMemTags`,
  `List (BitVec 8)`, and `R32` checkpoint values via ordinary Lean terms triggers heavy
  elaboration or kernel reduction. This module pairs:
  1. **Pure runtime encoders** producing compact, escape-free printable-ASCII string / chunk
     representations guaranteed to match the elaborator grammar:
     - `encodeHex`, `encodeHexChunks` (`List (BitVec 8)`)
     - `encodeR32Bv64`, `encodeR32Bv128`, `encodeR32RegTags`, `encodeR32VRegTags`
     - `encodeByteTree` (`ByteTree`, with `Chunk8.zero` and DAG-shared duplicate-node compression)
     - `encodeDirtyCells` (`DirtyMap Cell`, with sparse `Oct1` bitmasks and 1-char `(Perm × LinuxVmMeta)`)
     - `encodeDirtyTags` (`DirtyMap ByteTag`, with sparse `Oct1` bitmasks)
     - `encodePartialMemTags` (`PartialMemTags`, encoding `top` and all `MemTagLayer` variants)
  2. **Scoped elaboration-time term macros** (`scoped syntax` + `elab_rules`) parsing the exact
     encoded strings / string chunks directly into ground constructor-form Lean `Expr` trees
     with zero kernel reduction and shared constant subexpressions:
     - `fast_hex "..."`, `fast_hex_chunks [ "...", ... ]`
     - `fastexec_r32_bv64 "..."`, `fastexec_r32_bv128 "..."`
     - `fastexec_r32_reg_tags "..."`, `fastexec_r32_vreg_tags "..."`
     - `fastexec_byte_tree [ "...", ... ]`
     - `fastexec_dirty_cells [ "...", ... ]`
     - `fastexec_dirty_tags [ "...", ... ]`
     - `fastexec_partial_mem_tags [ "...", ... ]`
-/

set_option autoImplicit false

namespace ProofLib.Core.FastExec.CkptMacro

open AsmCore (LinuxVmMeta Perm)

public section

/-! ## 1. Pure Runtime Encoders -/

private def hexDigitChar (n : Nat) : Char :=
  match n &&& 0xf with
  | 0  => '0' | 1  => '1' | 2  => '2' | 3  => '3'
  | 4  => '4' | 5  => '5' | 6  => '6' | 7  => '7'
  | 8  => '8' | 9  => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _  => 'f'

private def pushHexByte (buf : String) (b : BitVec 8) : String :=
  let v := b.toNat
  (buf.push (hexDigitChar (v >>> 4))).push (hexDigitChar (v &&& 0xf))

private def pushHexNatSemi (buf : String) (n : Nat) : String := Id.run do
  if n == 0 then
    return (buf.push '0').push ';'
  let mut digits : Array Char := #[]
  let mut x := n
  while x > 0 do
    digits := digits.push (hexDigitChar (x &&& 0xf))
    x := x >>> 4
  let mut out := buf
  for i in [0:digits.size] do
    out := out.push digits[digits.size - 1 - i]!
  return out.push ';'

/-- Split a 7-bit ASCII string into contiguous chunks of at most `max 1 chunkBytes` bytes. -/
private def splitAsciiChunks (s : String) (chunkBytes : Nat) : List String := Id.run do
  let arr := s.toByteArray
  if arr.size == 0 then
    return []
  let step := if chunkBytes == 0 then 1 else chunkBytes
  let mut chunks : Array String := #[]
  let mut i := 0
  while i < arr.size do
    let stop := min (i + step) arr.size
    chunks := chunks.push (String.fromUTF8! (arr.extract i stop))
    i := stop
  return chunks.toList

private def r2Fold {α : Type} (f : String → α → String) (buf : String) (t : R2 α) : String :=
  f (f buf t.b0) t.b1

private def r4Fold {α : Type} (f : String → α → String) (buf : String) (t : R4 α) : String :=
  r2Fold f (r2Fold f buf t.b0) t.b1

private def r8Fold {α : Type} (f : String → α → String) (buf : String) (t : R8 α) : String :=
  r4Fold f (r4Fold f buf t.b0) t.b1

private def r16Fold {α : Type} (f : String → α → String) (buf : String) (t : R16 α) : String :=
  r8Fold f (r8Fold f buf t.b0) t.b1

private def r32Fold {α : Type} (f : String → α → String) (buf : String) (t : R32 α) : String :=
  r16Fold f (r16Fold f buf t.b0) t.b1

/-- Encode `bs : List (BitVec 8)` as a flat lowercase hexadecimal string (`2 * bs.length` chars). -/
def encodeHex (bs : List (BitVec 8)) : String := Id.run do
  let mut out := ""
  for b in bs do
    out := pushHexByte out b
  return out

/-- Encode `bs : List (BitVec 8)` as lowercase hexadecimal chunks of at most `chunkBytes` chars
    for `fast_hex_chunks`. -/
def encodeHexChunks (bs : List (BitVec 8)) (chunkBytes : Nat := 180) : List String :=
  splitAsciiChunks (encodeHex bs) chunkBytes

/-- Encode a 32-entry `R32 (BitVec 64)` bank as `;`-terminated lowercase hex literals in tree
    order (`0..31`) for `fastexec_r32_bv64`. -/
def encodeR32Bv64 (r : R32 (BitVec 64)) : String :=
  r32Fold (fun buf v => pushHexNatSemi buf v.toNat) "" r

/-- Encode a 32-entry `R32 (BitVec 128)` bank as `;`-terminated lowercase hex literals in tree
    order (`0..31`) for `fastexec_r32_bv128`. -/
def encodeR32Bv128 (r : R32 (BitVec 128)) : String :=
  r32Fold (fun buf v => pushHexNatSemi buf v.toNat) "" r

private def pushByteTag (buf : String) : ByteTag → String
  | .conc => buf.push 'C'
  | .unknown => buf.push 'U'
  | .relByte id idx off =>
    pushHexNatSemi (pushHexNatSemi (pushHexNatSemi (buf.push 'R') id) idx) off.toNat

private def pushByteTag8 (buf : String) (bs : ByteTag8) : String :=
  if bs.isAllConc then
    buf.push 'A'
  else if bs.isAllUnknown then
    buf.push 'X'
  else
    match bs.asRelPtr? with
    | some (id, off) => pushHexNatSemi (pushHexNatSemi (buf.push 'P') id) off.toNat
    | none =>
      let out := buf.push '8'
      let out := pushByteTag out bs.b0
      let out := pushByteTag out bs.b1
      let out := pushByteTag out bs.b2
      let out := pushByteTag out bs.b3
      let out := pushByteTag out bs.b4
      let out := pushByteTag out bs.b5
      pushByteTag (pushByteTag out bs.b6) bs.b7

private def pushRegTag (buf : String) : RegTag → String
  | .conc => buf.push 'C'
  | .unknown => buf.push 'U'
  | .relPtr id off => pushHexNatSemi (pushHexNatSemi (buf.push 'P') id) off.toNat
  | .negRelPtr id off => pushHexNatSemi (pushHexNatSemi (buf.push 'N') id) off.toNat
  | .bytes bt => pushByteTag8 (buf.push 'Y') bt

private def pushVRegTag (buf : String) : VRegTag → String
  | .conc => buf.push 'C'
  | .unknown => buf.push 'U'
  | .hiUnknown => buf.push 'H'
  | .bytes lo hi => pushByteTag8 (pushByteTag8 (buf.push 'Y') lo) hi

/-- Encode a 32-entry `R32 RegTag` bank in tree order (`0..31`) for `fastexec_r32_reg_tags`. -/
def encodeR32RegTags (r : R32 RegTag) : String :=
  r32Fold pushRegTag "" r

/-- Encode a 32-entry `R32 VRegTag` bank in tree order (`0..31`) for `fastexec_r32_vreg_tags`. -/
def encodeR32VRegTags (r : R32 VRegTag) : String :=
  r32Fold pushVRegTag "" r

private def pushByteTree (buf : String) : ByteTree → String
  | .empty => buf.push 'E'
  | .oct c =>
    if c == Chunk8.zero then
      buf.push 'Z'
    else
      let out := buf.push 'O'
      let out := pushHexByte out c.b0
      let out := pushHexByte out c.b1
      let out := pushHexByte out c.b2
      let out := pushHexByte out c.b3
      let out := pushHexByte out c.b4
      let out := pushHexByte out c.b5
      pushHexByte (pushHexByte out c.b6) c.b7
  | .chunk len bs => Id.run do
    let mut out :=
      if len == bs.length then
        pushHexNatSemi (buf.push 'K') len
      else
        pushHexNatSemi (pushHexNatSemi (buf.push 'C') len) bs.length
    for b in bs do
      out := pushHexByte out b
    return out
  | .node leftLen l r =>
    if l == r then
      pushByteTree (pushHexNatSemi (buf.push 'D') leftLen) l
    else
      let out := pushHexNatSemi (buf.push 'N') leftLen
      let out := pushByteTree out l
      pushByteTree out r

/-- Encode `bt : ByteTree` into ASCII chunks of at most `chunkBytes` bytes for
    `fastexec_byte_tree`. Compresses all-zero `Chunk8` leaves (`Z`) and identical sibling
    subtrees (`D`) while preserving exact constructor structure. -/
def encodeByteTree (bt : ByteTree) (chunkBytes : Nat := 180) : List String :=
  splitAsciiChunks (pushByteTree "" bt) chunkBytes

private def oct1IsNone {α : Type} : Oct1 α → Bool
  | .none => true
  | .branch _ _ _ _ _ _ _ _ => false

/-- Encode a sparse `Oct1 α` node:
    - `.none` → `'.'`
    - `.branch` with exactly 1 non-default child at index `k` → `'0' + k` followed by that child
    - `.branch` with 0 or ≥ 2 non-default children → `'B'`, 2-hex-digit mask, then occupied children. -/
private def pushOct1 {α : Type} (buf : String) (isDefault : α → Bool)
    (pushElem : String → α → String) : Oct1 α → String
  | .none => buf.push '.'
  | .branch c0 c1 c2 c3 c4 c5 c6 c7 =>
    let b0 := !(isDefault c0); let b1 := !(isDefault c1)
    let b2 := !(isDefault c2); let b3 := !(isDefault c3)
    let b4 := !(isDefault c4); let b5 := !(isDefault c5)
    let b6 := !(isDefault c6); let b7 := !(isDefault c7)
    let mask : Nat :=
      (if b0 then 1 else 0) ||| (if b1 then 2 else 0) |||
      (if b2 then 4 else 0) ||| (if b3 then 8 else 0) |||
      (if b4 then 16 else 0) ||| (if b5 then 32 else 0) |||
      (if b6 then 64 else 0) ||| (if b7 then 128 else 0)
    match mask with
    | 1   => pushElem (buf.push '0') c0
    | 2   => pushElem (buf.push '1') c1
    | 4   => pushElem (buf.push '2') c2
    | 8   => pushElem (buf.push '3') c3
    | 16  => pushElem (buf.push '4') c4
    | 32  => pushElem (buf.push '5') c5
    | 64  => pushElem (buf.push '6') c6
    | 128 => pushElem (buf.push '7') c7
    | _ =>
      let out := ((buf.push 'B').push (hexDigitChar (mask >>> 4))).push (hexDigitChar (mask &&& 0xf))
      let out := if b0 then pushElem out c0 else out
      let out := if b1 then pushElem out c1 else out
      let out := if b2 then pushElem out c2 else out
      let out := if b3 then pushElem out c3 else out
      let out := if b4 then pushElem out c4 else out
      let out := if b5 then pushElem out c5 else out
      let out := if b6 then pushElem out c6 else out
      if b7 then pushElem out c7 else out

private def pushPage4096 {α : Type} (pushVal : String → α → String)
    (buf : String) (pg : Page4096 α) : String :=
  pushOct1 buf oct1IsNone (fun b1 t1 =>
    pushOct1 b1 oct1IsNone (fun b2 t2 =>
      pushOct1 b2 oct1IsNone (fun b3 t3 =>
        pushOct1 b3 Option.isNone (fun b4 slot =>
          match slot with
          | some x => pushVal b4 x
          | none => b4) t3) t2) t1) pg

private def pushBucket {α : Type} (pushVal : String → α → String)
    (buf : String) (bkt : List (Nat × Page4096 α)) : String := Id.run do
  let mut out := pushHexNatSemi buf bkt.length
  for (page, pg) in bkt do
    out := pushPage4096 pushVal (pushHexNatSemi out page) pg
  return out

private def pushDirtyMap {α : Type} (pushVal : String → α → String)
    (buf : String) (dm : DirtyMap α) : String :=
  pushOct1 buf oct1IsNone (fun b1 t1 =>
    pushOct1 b1 oct1IsNone (fun b2 t2 =>
      pushOct1 b2 List.isEmpty (pushBucket pushVal) t2) t1) dm

/-- Bijective escape-free ASCII encoding of all 32 `(Perm × LinuxVmMeta)` combinations
    (`0..25` → `'A'..'Z'`, `26..31` → `'a'..'f'`). -/
private def permMetaChar (p : Perm) (v : LinuxVmMeta) : Char :=
  let code :=
    (if p.r then 1 else 0) |||
    (if p.w then 2 else 0) |||
    (if p.x then 4 else 0) |||
    (if v.lazyFree then 8 else 0) |||
    (if v.anon then 16 else 0)
  if code < 26 then Char.ofNat ('A'.toNat + code)
  else Char.ofNat ('a'.toNat + (code - 26))

private def pushCell (buf : String) : Cell → String
  | none => buf.push '-'
  | some (none, b) => pushHexByte (buf.push '_') b
  | some (some (p, v), b) => pushHexByte (buf.push (permMetaChar p v)) b

/-- Encode a sparse `DirtyMap Cell` into ASCII chunks of at most `chunkBytes` bytes for
    `fastexec_dirty_cells`. Empty `Oct1` subtrees and empty buckets collapse to single-byte tags. -/
def encodeDirtyCells (dm : DirtyMap Cell) (chunkBytes : Nat := 180) : List String :=
  splitAsciiChunks (pushDirtyMap pushCell "" dm) chunkBytes

/-- Encode a sparse `DirtyMap ByteTag` into ASCII chunks of at most `chunkBytes` bytes for
    `fastexec_dirty_tags`. Empty `Oct1` subtrees and empty buckets collapse to single-byte tags. -/
def encodeDirtyTags (dm : DirtyMap ByteTag) (chunkBytes : Nat := 180) : List String :=
  splitAsciiChunks (pushDirtyMap pushByteTag "" dm) chunkBytes

private def pushMemTagLayer (buf : String) : MemTagLayer → String
  | .uninitRange base len =>
    pushHexNatSemi (pushHexNatSemi (buf.push 'U') base.toNat) len
  | .clearRange base len =>
    pushHexNatSemi (pushHexNatSemi (buf.push 'C') base.toNat) len
  | .snapshot dm =>
    pushDirtyMap pushByteTag (buf.push 'S') dm

private def pushPartialMemTags (buf : String) (mt : PartialMemTags) : String := Id.run do
  let mut out := pushDirtyMap pushByteTag buf mt.top
  out := pushHexNatSemi out mt.layers.length
  for layer in mt.layers do
    out := pushMemTagLayer out layer
  return out

/-- Encode `mt : PartialMemTags` (both its sparse `top : DirtyMap ByteTag` and all `layers`) into
    ASCII chunks of at most `chunkBytes` bytes for `fastexec_partial_mem_tags`. -/
def encodePartialMemTags (mt : PartialMemTags) (chunkBytes : Nat := 180) : List String :=
  splitAsciiChunks (pushPartialMemTags "" mt) chunkBytes

/-! ## 2. Scoped Elaboration-Time Constructor Syntax -/

/-- Elaborate a flat lowercase/uppercase hex string directly into `List (BitVec 8)` constructors. -/
scoped syntax "fast_hex " str : term

/-- Elaborate a list of hex string chunks directly into `List (BitVec 8)` constructors. -/
scoped syntax "fast_hex_chunks " "[" str,*,? "]" : term

/-- Elaborate an `encodeR32Bv64` string directly into an `R32 (BitVec 64)` constructor tree. -/
scoped syntax "fastexec_r32_bv64 " str : term

/-- Elaborate an `encodeR32Bv128` string directly into an `R32 (BitVec 128)` constructor tree. -/
scoped syntax "fastexec_r32_bv128 " str : term

/-- Elaborate an `encodeR32RegTags` string directly into an `R32 RegTag` constructor tree. -/
scoped syntax "fastexec_r32_reg_tags " str : term

/-- Elaborate an `encodeR32VRegTags` string directly into an `R32 VRegTag` constructor tree. -/
scoped syntax "fastexec_r32_vreg_tags " str : term

/-- Elaborate `encodeByteTree` chunks directly into a `ByteTree` constructor DAG. -/
scoped syntax "fastexec_byte_tree " "[" str,*,? "]" : term

/-- Elaborate `encodeDirtyCells` chunks directly into a `DirtyMap Cell` constructor tree. -/
scoped syntax "fastexec_dirty_cells " "[" str,*,? "]" : term

/-- Elaborate `encodeDirtyTags` chunks directly into a `DirtyMap ByteTag` constructor tree. -/
scoped syntax "fastexec_dirty_tags " "[" str,*,? "]" : term

/-- Elaborate `encodePartialMemTags` chunks directly into a `PartialMemTags` constructor term. -/
scoped syntax "fastexec_partial_mem_tags " "[" str,*,? "]" : term

end

/-! ## 3. Elaboration-Time `Expr` Parsers & `elab_rules` -/

public meta section

open Lean Elab Term

private def twoPow64 : Nat := 1 <<< 64
private def twoPow128 : Nat := 1 <<< 128

private def bv8TyExpr : Expr := mkApp (mkConst ``BitVec) (mkNatLit 8)
private def bv64TyExpr : Expr := mkApp (mkConst ``BitVec) (mkNatLit 64)
private def bv128TyExpr : Expr := mkApp (mkConst ``BitVec) (mkNatLit 128)
private def natTyExpr : Expr := mkConst ``Nat

private def mkBoolExpr (b : Bool) : Expr :=
  mkConst (if b then ``Bool.true else ``Bool.false)

private def mkBVExpr (w val : Nat) : Expr :=
  mkApp2 (mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit val)

/-- Shared table of all 256 ground `BitVec.ofNat 8 k` expressions (`0..255`). -/
private def bv8Exprs : Array Expr :=
  Array.ofFn fun i : Fin 256 => mkBVExpr 8 i.val

private def nilBv8Expr : Expr := mkApp (mkConst ``List.nil [Level.zero]) bv8TyExpr
private def zeroChunk8Expr : Expr :=
  let z := bv8Exprs[0]!
  mkApp8 (mkConst ``Chunk8.mk) z z z z z z z z
private def zeroOctExpr : Expr := mkApp (mkConst ``ByteTree.oct) zeroChunk8Expr
private def emptyByteTreeExpr : Expr := mkConst ``ByteTree.empty

private def byteTagTyExpr : Expr := mkConst ``ByteTag
private def regTagTyExpr : Expr := mkConst ``RegTag
private def vregTagTyExpr : Expr := mkConst ``VRegTag
private def memTagLayerTyExpr : Expr := mkConst ``MemTagLayer
private def cellTyExpr : Expr := mkConst ``Cell

private def permTyExpr : Expr := mkConst ``AsmCore.Perm
private def vmMetaTyExpr : Expr := mkConst ``AsmCore.LinuxVmMeta
private def permVmTyExpr : Expr :=
  mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) permTyExpr vmMetaTyExpr
private def optPermVmTyExpr : Expr :=
  mkApp (mkConst ``Option [Level.zero]) permVmTyExpr
private def cellInnerTyExpr : Expr :=
  mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) optPermVmTyExpr bv8TyExpr

private def nonePermVmExpr : Expr :=
  mkApp (mkConst ``Option.none [Level.zero]) permVmTyExpr
private def noneCellExpr : Expr :=
  mkApp (mkConst ``Option.none [Level.zero]) cellInnerTyExpr
private def someNoneCellSlotExpr : Expr :=
  mkApp2 (mkConst ``Option.some [Level.zero]) cellTyExpr noneCellExpr

/-- Shared table of all 32 `Option.some (Perm × LinuxVmMeta) (p, v)` expressions (`0..31`). -/
private def somePermVmExprs : Array Expr :=
  Array.ofFn fun i : Fin 32 =>
    let code := i.val
    let pe := mkApp3 (mkConst ``AsmCore.Perm.mk)
      (mkBoolExpr ((code &&& 1) != 0))
      (mkBoolExpr ((code &&& 2) != 0))
      (mkBoolExpr ((code &&& 4) != 0))
    let ve := mkApp2 (mkConst ``AsmCore.LinuxVmMeta.mk)
      (mkBoolExpr ((code &&& 8) != 0))
      (mkBoolExpr ((code &&& 16) != 0))
    let pve := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero]) permTyExpr vmMetaTyExpr pe ve
    mkApp2 (mkConst ``Option.some [Level.zero]) permVmTyExpr pve

private def byteTagConcExpr : Expr := mkConst ``ByteTag.conc
private def byteTagUnknownExpr : Expr := mkConst ``ByteTag.unknown
private def someByteTagConcSlotExpr : Expr :=
  mkApp2 (mkConst ``Option.some [Level.zero]) byteTagTyExpr byteTagConcExpr
private def someByteTagUnknownSlotExpr : Expr :=
  mkApp2 (mkConst ``Option.some [Level.zero]) byteTagTyExpr byteTagUnknownExpr

private def byteTag8ConcExpr : Expr :=
  mkApp8 (mkConst ``ByteTag8.mk)
    byteTagConcExpr byteTagConcExpr byteTagConcExpr byteTagConcExpr
    byteTagConcExpr byteTagConcExpr byteTagConcExpr byteTagConcExpr

private def byteTag8UnknownExpr : Expr :=
  mkApp8 (mkConst ``ByteTag8.mk)
    byteTagUnknownExpr byteTagUnknownExpr byteTagUnknownExpr byteTagUnknownExpr
    byteTagUnknownExpr byteTagUnknownExpr byteTagUnknownExpr byteTagUnknownExpr

private def parseHexDigit (b : UInt8) : Option Nat :=
  let c := b.toNat
  if '0'.toNat ≤ c && c ≤ '9'.toNat then some (c - '0'.toNat)
  else if 'a'.toNat ≤ c && c ≤ 'f'.toNat then some (c - 'a'.toNat + 10)
  else if 'A'.toNat ≤ c && c ≤ 'F'.toNat then some (c - 'A'.toNat + 10)
  else none

private def parseHexByte (arr : ByteArray) (pos : Nat) : Except String (Nat × Nat) := do
  if pos + 2 > arr.size then
    throw s!"unexpected end of input expecting 2 hex digits at offset {pos}"
  let some hi := parseHexDigit (arr.get! pos)
    | throw s!"invalid hex digit '{Char.ofNat (arr.get! pos).toNat}' at offset {pos}"
  let some lo := parseHexDigit (arr.get! (pos + 1))
    | throw s!"invalid hex digit '{Char.ofNat (arr.get! (pos + 1)).toNat}' at offset {pos + 1}"
  return ((hi <<< 4) ||| lo, pos + 2)

private def parseHexNatSemi (arr : ByteArray) (pos : Nat) : Except String (Nat × Nat) := do
  let mut i := pos
  let mut acc : Nat := 0
  let mut sawDigit := false
  while i < arr.size do
    let b := arr.get! i
    i := i + 1
    if b == ';'.toNat.toUInt8 then
      if !sawDigit then
        throw s!"empty hex literal before ';' at offset {pos}"
      return (acc, i)
    match parseHexDigit b with
    | some d =>
      acc := (acc <<< 4) + d
      sawDigit := true
    | none =>
      throw s!"invalid hex digit '{Char.ofNat b.toNat}' at offset {i - 1}"
  throw s!"unterminated hex literal starting at offset {pos}"

private def parseHexBv64Semi (arr : ByteArray) (pos : Nat) : Except String (Expr × Nat) := do
  let (val, nextPos) ← parseHexNatSemi arr pos
  if val ≥ twoPow64 then
    throw s!"hex literal exceeds 64 bits at offset {pos}"
  return (mkBVExpr 64 val, nextPos)

private def parseHexBv128Semi (arr : ByteArray) (pos : Nat) : Except String (Expr × Nat) := do
  let (val, nextPos) ← parseHexNatSemi arr pos
  if val ≥ twoPow128 then
    throw s!"hex literal exceeds 128 bits at offset {pos}"
  return (mkBVExpr 128 val, nextPos)

private def parseHexBytesListExpr (arr : ByteArray) (pos count : Nat) :
    Except String (Expr × Nat) := do
  if pos + 2 * count > arr.size then
    throw s!"unexpected end of input expecting {count} hex bytes at offset {pos}"
  let mut bytes : Array Nat := Array.mkEmpty count
  let mut p := pos
  for _ in [0:count] do
    let (v, p') ← parseHexByte arr p
    bytes := bytes.push v
    p := p'
  let mut acc := nilBv8Expr
  for idx in [0:count] do
    let v := bytes[count - 1 - idx]!
    acc := mkApp3 (mkConst ``List.cons [Level.zero]) bv8TyExpr bv8Exprs[v]! acc
  return (acc, p)

private def parseFullHexListExpr (arr : ByteArray) : Except String Expr := do
  if arr.size % 2 != 0 then
    throw s!"hex string has odd byte length {arr.size}"
  let (e, _) ← parseHexBytesListExpr arr 0 (arr.size / 2)
  return e

private def mkR32Expr (ty : Expr) (elems : Array Expr) : Expr :=
  let r2 (i : Nat) : Expr := mkApp3 (mkConst ``R2.mk [Level.zero]) ty elems[i]! elems[i + 1]!
  let r4 (i : Nat) : Expr := mkApp3 (mkConst ``R4.mk [Level.zero]) ty (r2 i) (r2 (i + 2))
  let r8 (i : Nat) : Expr := mkApp3 (mkConst ``R8.mk [Level.zero]) ty (r4 i) (r4 (i + 4))
  let r16 (i : Nat) : Expr := mkApp3 (mkConst ``R16.mk [Level.zero]) ty (r8 i) (r8 (i + 8))
  mkApp3 (mkConst ``R32.mk [Level.zero]) ty (r16 0) (r16 16)

private def parseR32Expr (ty : Expr)
    (parseElem : ByteArray → Nat → Except String (Expr × Nat))
    (arr : ByteArray) (pos : Nat) : Except String (Expr × Nat) := do
  let mut elems : Array Expr := Array.mkEmpty 32
  let mut p := pos
  for _ in [0:32] do
    let (e, p') ← parseElem arr p
    elems := elems.push e
    p := p'
  return (mkR32Expr ty elems, p)

private def parseByteTagExpr (arr : ByteArray) (pos : Nat) : Except String (Expr × Nat) := do
  if pos ≥ arr.size then
    throw s!"unexpected end of input expecting ByteTag at offset {pos}"
  let c := Char.ofNat (arr.get! pos).toNat
  if c == 'C' then
    return (byteTagConcExpr, pos + 1)
  else if c == 'U' then
    return (byteTagUnknownExpr, pos + 1)
  else if c == 'R' then
    let (id, p1) ← parseHexNatSemi arr (pos + 1)
    let (idx, p2) ← parseHexNatSemi arr p1
    let (offE, p3) ← parseHexBv64Semi arr p2
    return (mkApp3 (mkConst ``ByteTag.relByte) (mkNatLit id) (mkNatLit idx) offE, p3)
  else
    throw s!"unexpected ByteTag tag '{c}' at offset {pos}"

private def parseByteTag8Expr (arr : ByteArray) (pos : Nat) : Except String (Expr × Nat) := do
  if pos ≥ arr.size then
    throw s!"unexpected end of input expecting ByteTag8 at offset {pos}"
  let c := Char.ofNat (arr.get! pos).toNat
  if c == 'A' then
    return (byteTag8ConcExpr, pos + 1)
  else if c == 'X' then
    return (byteTag8UnknownExpr, pos + 1)
  else if c == 'P' then
    let (id, p1) ← parseHexNatSemi arr (pos + 1)
    let (offE, p2) ← parseHexBv64Semi arr p1
    let idE := mkNatLit id
    let rb (j : Nat) : Expr := mkApp3 (mkConst ``ByteTag.relByte) idE (mkNatLit j) offE
    let e := mkApp8 (mkConst ``ByteTag8.mk)
      (rb 0) (rb 1) (rb 2) (rb 3) (rb 4) (rb 5) (rb 6) (rb 7)
    return (e, p2)
  else if c == '8' then
    let (b0, p1) ← parseByteTagExpr arr (pos + 1)
    let (b1, p2) ← parseByteTagExpr arr p1
    let (b2, p3) ← parseByteTagExpr arr p2
    let (b3, p4) ← parseByteTagExpr arr p3
    let (b4, p5) ← parseByteTagExpr arr p4
    let (b5, p6) ← parseByteTagExpr arr p5
    let (b6, p7) ← parseByteTagExpr arr p6
    let (b7, p8) ← parseByteTagExpr arr p7
    return (mkApp8 (mkConst ``ByteTag8.mk) b0 b1 b2 b3 b4 b5 b6 b7, p8)
  else
    throw s!"unexpected ByteTag8 tag '{c}' at offset {pos}"

private def parseRegTagExpr (arr : ByteArray) (pos : Nat) : Except String (Expr × Nat) := do
  if pos ≥ arr.size then
    throw s!"unexpected end of input expecting RegTag at offset {pos}"
  let c := Char.ofNat (arr.get! pos).toNat
  if c == 'C' then
    return (mkConst ``RegTag.conc, pos + 1)
  else if c == 'U' then
    return (mkConst ``RegTag.unknown, pos + 1)
  else if c == 'P' then
    let (id, p1) ← parseHexNatSemi arr (pos + 1)
    let (offE, p2) ← parseHexBv64Semi arr p1
    return (mkApp2 (mkConst ``RegTag.relPtr) (mkNatLit id) offE, p2)
  else if c == 'N' then
    let (id, p1) ← parseHexNatSemi arr (pos + 1)
    let (offE, p2) ← parseHexBv64Semi arr p1
    return (mkApp2 (mkConst ``RegTag.negRelPtr) (mkNatLit id) offE, p2)
  else if c == 'Y' then
    let (bs, p1) ← parseByteTag8Expr arr (pos + 1)
    return (mkApp (mkConst ``RegTag.bytes) bs, p1)
  else
    throw s!"unexpected RegTag tag '{c}' at offset {pos}"

private def parseVRegTagExpr (arr : ByteArray) (pos : Nat) : Except String (Expr × Nat) := do
  if pos ≥ arr.size then
    throw s!"unexpected end of input expecting VRegTag at offset {pos}"
  let c := Char.ofNat (arr.get! pos).toNat
  if c == 'C' then
    return (mkConst ``VRegTag.conc, pos + 1)
  else if c == 'U' then
    return (mkConst ``VRegTag.unknown, pos + 1)
  else if c == 'H' then
    return (mkConst ``VRegTag.hiUnknown, pos + 1)
  else if c == 'Y' then
    let (lo, p1) ← parseByteTag8Expr arr (pos + 1)
    let (hi, p2) ← parseByteTag8Expr arr p1
    return (mkApp2 (mkConst ``VRegTag.bytes) lo hi, p2)
  else
    throw s!"unexpected VRegTag tag '{c}' at offset {pos}"

private partial def parseByteTreeExpr (arr : ByteArray) (pos : Nat) :
    Except String (Expr × Nat) := do
  if pos ≥ arr.size then
    throw s!"unexpected end of input expecting ByteTree at offset {pos}"
  let c := Char.ofNat (arr.get! pos).toNat
  if c == 'E' then
    return (emptyByteTreeExpr, pos + 1)
  else if c == 'Z' then
    return (zeroOctExpr, pos + 1)
  else if c == 'O' then
    let (b0, p1) ← parseHexByte arr (pos + 1)
    let (b1, p2) ← parseHexByte arr p1
    let (b2, p3) ← parseHexByte arr p2
    let (b3, p4) ← parseHexByte arr p3
    let (b4, p5) ← parseHexByte arr p4
    let (b5, p6) ← parseHexByte arr p5
    let (b6, p7) ← parseHexByte arr p6
    let (b7, p8) ← parseHexByte arr p7
    let c8 := mkApp8 (mkConst ``Chunk8.mk)
      bv8Exprs[b0]! bv8Exprs[b1]! bv8Exprs[b2]! bv8Exprs[b3]!
      bv8Exprs[b4]! bv8Exprs[b5]! bv8Exprs[b6]! bv8Exprs[b7]!
    return (mkApp (mkConst ``ByteTree.oct) c8, p8)
  else if c == 'K' then
    let (len, p1) ← parseHexNatSemi arr (pos + 1)
    let (bsE, p2) ← parseHexBytesListExpr arr p1 len
    return (mkApp2 (mkConst ``ByteTree.chunk) (mkNatLit len) bsE, p2)
  else if c == 'C' then
    let (len, p1) ← parseHexNatSemi arr (pos + 1)
    let (count, p2) ← parseHexNatSemi arr p1
    let (bsE, p3) ← parseHexBytesListExpr arr p2 count
    return (mkApp2 (mkConst ``ByteTree.chunk) (mkNatLit len) bsE, p3)
  else if c == 'D' then
    let (leftLen, p1) ← parseHexNatSemi arr (pos + 1)
    let (subE, p2) ← parseByteTreeExpr arr p1
    return (mkApp3 (mkConst ``ByteTree.node) (mkNatLit leftLen) subE subE, p2)
  else if c == 'N' then
    let (leftLen, p1) ← parseHexNatSemi arr (pos + 1)
    let (lE, p2) ← parseByteTreeExpr arr p1
    let (rE, p3) ← parseByteTreeExpr arr p2
    return (mkApp3 (mkConst ``ByteTree.node) (mkNatLit leftLen) lE rE, p3)
  else
    throw s!"unexpected ByteTree tag '{c}' at offset {pos}"

private def parseOct1Expr (elemTy noneExpr defaultChildExpr : Expr)
    (parseChild : ByteArray → Nat → Except String (Expr × Nat))
    (arr : ByteArray) (pos : Nat) : Except String (Expr × Nat) := do
  if pos ≥ arr.size then
    throw s!"unexpected end of input expecting Oct1 node at offset {pos}"
  let c := Char.ofNat (arr.get! pos).toNat
  if c == '.' then
    return (noneExpr, pos + 1)
  else if '0' ≤ c && c ≤ '7' then
    let idx := c.toNat - '0'.toNat
    let (childE, nextPos) ← parseChild arr (pos + 1)
    let mut children : Array Expr := Array.replicate 8 defaultChildExpr
    children := children.set! idx childE
    let e := mkAppN (mkConst ``Oct1.branch)
      #[elemTy, children[0]!, children[1]!, children[2]!, children[3]!,
        children[4]!, children[5]!, children[6]!, children[7]!]
    return (e, nextPos)
  else if c == 'B' then
    let (mask, p1) ← parseHexByte arr (pos + 1)
    let mut children : Array Expr := Array.replicate 8 defaultChildExpr
    let mut p := p1
    for k in [0:8] do
      if (mask &&& (1 <<< k)) != 0 then
        let (childE, p') ← parseChild arr p
        children := children.set! k childE
        p := p'
    let e := mkAppN (mkConst ``Oct1.branch)
      #[elemTy, children[0]!, children[1]!, children[2]!, children[3]!,
        children[4]!, children[5]!, children[6]!, children[7]!]
    return (e, p)
  else
    throw s!"unexpected Oct1 tag '{c}' at offset {pos}"

/-- Precomputed per-level types and shared empty-subtree expressions for `DirtyMap α`. -/
private structure DirtyMapSchema where
  optElemTy : Expr
  optNoneE : Expr
  oct1OptTy : Expr
  oct1OptNoneE : Expr
  oct2PageTy : Expr
  oct2PageNoneE : Expr
  oct3PageTy : Expr
  oct3PageNoneE : Expr
  pageTy : Expr
  pageNoneE : Expr
  entryTy : Expr
  bktTy : Expr
  bktNilE : Expr
  oct1BktTy : Expr
  oct1BktNoneE : Expr
  oct2BktTy : Expr
  oct2BktNoneE : Expr
  dmNoneE : Expr

private def mkDirtyMapSchema (elemTy : Expr) : DirtyMapSchema :=
  let optElemTy := mkApp (mkConst ``Option [Level.zero]) elemTy
  let optNoneE := mkApp (mkConst ``Option.none [Level.zero]) elemTy
  let oct1OptTy := mkApp (mkConst ``Oct1) optElemTy
  let oct1OptNoneE := mkApp (mkConst ``Oct1.none) optElemTy
  let oct2PageTy := mkApp (mkConst ``Oct1) oct1OptTy
  let oct2PageNoneE := mkApp (mkConst ``Oct1.none) oct1OptTy
  let oct3PageTy := mkApp (mkConst ``Oct1) oct2PageTy
  let oct3PageNoneE := mkApp (mkConst ``Oct1.none) oct2PageTy
  let pageTy := mkApp (mkConst ``Page4096) elemTy
  let pageNoneE := mkApp (mkConst ``Oct1.none) oct3PageTy
  let entryTy := mkApp2 (mkConst ``Prod [Level.zero, Level.zero]) natTyExpr pageTy
  let bktTy := mkApp (mkConst ``List [Level.zero]) entryTy
  let bktNilE := mkApp (mkConst ``List.nil [Level.zero]) entryTy
  let oct1BktTy := mkApp (mkConst ``Oct1) bktTy
  let oct1BktNoneE := mkApp (mkConst ``Oct1.none) bktTy
  let oct2BktTy := mkApp (mkConst ``Oct1) oct1BktTy
  let oct2BktNoneE := mkApp (mkConst ``Oct1.none) oct1BktTy
  let dmNoneE := mkApp (mkConst ``Oct1.none) oct2BktTy
  { optElemTy, optNoneE, oct1OptTy, oct1OptNoneE, oct2PageTy, oct2PageNoneE,
    oct3PageTy, oct3PageNoneE, pageTy, pageNoneE, entryTy, bktTy, bktNilE,
    oct1BktTy, oct1BktNoneE, oct2BktTy, oct2BktNoneE, dmNoneE }

private def cellDirtySchema : DirtyMapSchema := mkDirtyMapSchema cellTyExpr
private def byteTagDirtySchema : DirtyMapSchema := mkDirtyMapSchema byteTagTyExpr

private def parsePage4096Expr (s : DirtyMapSchema)
    (parseSomeSlot : ByteArray → Nat → Except String (Expr × Nat))
    (arr : ByteArray) (pos : Nat) : Except String (Expr × Nat) :=
  parseOct1Expr s.oct3PageTy s.pageNoneE s.oct3PageNoneE (fun a1 p1 =>
    parseOct1Expr s.oct2PageTy s.oct3PageNoneE s.oct2PageNoneE (fun a2 p2 =>
      parseOct1Expr s.oct1OptTy s.oct2PageNoneE s.oct1OptNoneE (fun a3 p3 =>
        parseOct1Expr s.optElemTy s.oct1OptNoneE s.optNoneE parseSomeSlot a3 p3)
      a2 p2)
    a1 p1)
  arr pos

private def parseBucketExpr (s : DirtyMapSchema)
    (parseSomeSlot : ByteArray → Nat → Except String (Expr × Nat))
    (arr : ByteArray) (pos : Nat) : Except String (Expr × Nat) := do
  let (count, p0) ← parseHexNatSemi arr pos
  let mut entries : Array Expr := Array.mkEmpty count
  let mut p := p0
  for _ in [0:count] do
    let (page, p1) ← parseHexNatSemi arr p
    let (pgE, p2) ← parsePage4096Expr s parseSomeSlot arr p1
    let pairE := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero])
      natTyExpr s.pageTy (mkNatLit page) pgE
    entries := entries.push pairE
    p := p2
  let mut acc := s.bktNilE
  for idx in [0:count] do
    acc := mkApp3 (mkConst ``List.cons [Level.zero]) s.entryTy entries[count - 1 - idx]! acc
  return (acc, p)

private def parseDirtyMapExpr (s : DirtyMapSchema)
    (parseSomeSlot : ByteArray → Nat → Except String (Expr × Nat))
    (arr : ByteArray) (pos : Nat) : Except String (Expr × Nat) :=
  parseOct1Expr s.oct2BktTy s.dmNoneE s.oct2BktNoneE (fun a1 p1 =>
    parseOct1Expr s.oct1BktTy s.oct2BktNoneE s.oct1BktNoneE (fun a2 p2 =>
      parseOct1Expr s.bktTy s.oct1BktNoneE s.bktNilE (parseBucketExpr s parseSomeSlot) a2 p2)
    a1 p1)
  arr pos

private def decodePermMetaCode (b : UInt8) : Option Nat :=
  let c := b.toNat
  if 'A'.toNat ≤ c && c ≤ 'Z'.toNat then some (c - 'A'.toNat)
  else if 'a'.toNat ≤ c && c ≤ 'f'.toNat then some (26 + (c - 'a'.toNat))
  else none

private def parseSomeCellSlotExpr (arr : ByteArray) (pos : Nat) :
    Except String (Expr × Nat) := do
  if pos ≥ arr.size then
    throw s!"unexpected end of input expecting Cell at offset {pos}"
  let b := arr.get! pos
  if b == '-'.toNat.toUInt8 then
    return (someNoneCellSlotExpr, pos + 1)
  else if b == '_'.toNat.toUInt8 then
    let (byteVal, p1) ← parseHexByte arr (pos + 1)
    let inner := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero])
      optPermVmTyExpr bv8TyExpr nonePermVmExpr bv8Exprs[byteVal]!
    let cellE := mkApp2 (mkConst ``Option.some [Level.zero]) cellInnerTyExpr inner
    return (mkApp2 (mkConst ``Option.some [Level.zero]) cellTyExpr cellE, p1)
  else
    match decodePermMetaCode b with
    | some code =>
      let (byteVal, p1) ← parseHexByte arr (pos + 1)
      let inner := mkApp4 (mkConst ``Prod.mk [Level.zero, Level.zero])
        optPermVmTyExpr bv8TyExpr somePermVmExprs[code]! bv8Exprs[byteVal]!
      let cellE := mkApp2 (mkConst ``Option.some [Level.zero]) cellInnerTyExpr inner
      return (mkApp2 (mkConst ``Option.some [Level.zero]) cellTyExpr cellE, p1)
    | none =>
      throw s!"unexpected Cell metadata tag '{Char.ofNat b.toNat}' at offset {pos}"

private def parseSomeByteTagSlotExpr (arr : ByteArray) (pos : Nat) :
    Except String (Expr × Nat) := do
  if pos ≥ arr.size then
    throw s!"unexpected end of input expecting ByteTag slot at offset {pos}"
  let c := Char.ofNat (arr.get! pos).toNat
  if c == 'C' then
    return (someByteTagConcSlotExpr, pos + 1)
  else if c == 'U' then
    return (someByteTagUnknownSlotExpr, pos + 1)
  else
    let (tE, p1) ← parseByteTagExpr arr pos
    return (mkApp2 (mkConst ``Option.some [Level.zero]) byteTagTyExpr tE, p1)

private def parseMemTagLayerExpr (arr : ByteArray) (pos : Nat) :
    Except String (Expr × Nat) := do
  if pos ≥ arr.size then
    throw s!"unexpected end of input expecting MemTagLayer at offset {pos}"
  let c := Char.ofNat (arr.get! pos).toNat
  if c == 'U' then
    let (baseE, p1) ← parseHexBv64Semi arr (pos + 1)
    let (len, p2) ← parseHexNatSemi arr p1
    return (mkApp2 (mkConst ``MemTagLayer.uninitRange) baseE (mkNatLit len), p2)
  else if c == 'C' then
    let (baseE, p1) ← parseHexBv64Semi arr (pos + 1)
    let (len, p2) ← parseHexNatSemi arr p1
    return (mkApp2 (mkConst ``MemTagLayer.clearRange) baseE (mkNatLit len), p2)
  else if c == 'S' then
    let (dmE, p1) ← parseDirtyMapExpr byteTagDirtySchema parseSomeByteTagSlotExpr arr (pos + 1)
    return (mkApp (mkConst ``MemTagLayer.snapshot) dmE, p1)
  else
    throw s!"unexpected MemTagLayer tag '{c}' at offset {pos}"

private def parsePartialMemTagsExpr (arr : ByteArray) (pos : Nat) :
    Except String (Expr × Nat) := do
  let (topE, p1) ← parseDirtyMapExpr byteTagDirtySchema parseSomeByteTagSlotExpr arr pos
  let (count, p2) ← parseHexNatSemi arr p1
  let mut layers : Array Expr := Array.mkEmpty count
  let mut p := p2
  for _ in [0:count] do
    let (layerE, p') ← parseMemTagLayerExpr arr p
    layers := layers.push layerE
    p := p'
  let mut layersE := mkApp (mkConst ``List.nil [Level.zero]) memTagLayerTyExpr
  for idx in [0:count] do
    layersE := mkApp3 (mkConst ``List.cons [Level.zero])
      memTagLayerTyExpr layers[count - 1 - idx]! layersE
  return (mkApp2 (mkConst ``PartialMemTags.mk) topE layersE, p)

private def joinStrChunks (ss : Array (TSyntax `str)) : ByteArray :=
  (String.join (ss.toList.map TSyntax.getString)).toByteArray

private def runFullParser (macroName : String) (arr : ByteArray)
    (p : ByteArray → Nat → Except String (Expr × Nat)) : TermElabM Expr := do
  match p arr 0 with
  | .error msg => throwError "{macroName}: {msg}"
  | .ok (e, endPos) =>
    if endPos != arr.size then
      throwError "{macroName}: trailing data at byte offset {endPos} (total {arr.size} bytes)"
    return e

elab_rules : term
  | `(fast_hex $s:str) => do
    match parseFullHexListExpr s.getString.toByteArray with
    | .ok e => return e
    | .error msg => throwError "fast_hex: {msg}"
  | `(fast_hex_chunks [ $ss:str,* ]) => do
    match parseFullHexListExpr (joinStrChunks ss.getElems) with
    | .ok e => return e
    | .error msg => throwError "fast_hex_chunks: {msg}"
  | `(fastexec_r32_bv64 $s:str) =>
    runFullParser "fastexec_r32_bv64" s.getString.toByteArray
      (parseR32Expr bv64TyExpr parseHexBv64Semi)
  | `(fastexec_r32_bv128 $s:str) =>
    runFullParser "fastexec_r32_bv128" s.getString.toByteArray
      (parseR32Expr bv128TyExpr parseHexBv128Semi)
  | `(fastexec_r32_reg_tags $s:str) =>
    runFullParser "fastexec_r32_reg_tags" s.getString.toByteArray
      (parseR32Expr regTagTyExpr parseRegTagExpr)
  | `(fastexec_r32_vreg_tags $s:str) =>
    runFullParser "fastexec_r32_vreg_tags" s.getString.toByteArray
      (parseR32Expr vregTagTyExpr parseVRegTagExpr)
  | `(fastexec_byte_tree [ $ss:str,* ]) =>
    runFullParser "fastexec_byte_tree" (joinStrChunks ss.getElems) parseByteTreeExpr
  | `(fastexec_dirty_cells [ $ss:str,* ]) =>
    runFullParser "fastexec_dirty_cells" (joinStrChunks ss.getElems)
      (parseDirtyMapExpr cellDirtySchema parseSomeCellSlotExpr)
  | `(fastexec_dirty_tags [ $ss:str,* ]) =>
    runFullParser "fastexec_dirty_tags" (joinStrChunks ss.getElems)
      (parseDirtyMapExpr byteTagDirtySchema parseSomeByteTagSlotExpr)
  | `(fastexec_partial_mem_tags [ $ss:str,* ]) =>
    runFullParser "fastexec_partial_mem_tags" (joinStrChunks ss.getElems)
      parsePartialMemTagsExpr

end

/-! ## 4. Self-Contained Round-Trip Verification (`#guard` + kernel `rfl`) -/

section RoundTripTests

private def rtBytes : List (BitVec 8) :=
  [0x00#8, 0x01#8, 0x7f#8, 0x80#8, 0xde#8, 0xad#8, 0xbe#8, 0xef#8, 0xff#8]

#guard encodeHex [] == ""
#guard encodeHex rtBytes == "00017f80deadbeefff"
#guard encodeHexChunks [] == []
#guard encodeHexChunks rtBytes 6 == ["00017f", "80dead", "beefff"]

example : (fast_hex "") = ([] : List (BitVec 8)) := by rfl
example : (fast_hex "00017f80deadbeefff") = rtBytes := by rfl
example : (fast_hex_chunks []) = ([] : List (BitVec 8)) := by rfl
example : (fast_hex_chunks [""]) = ([] : List (BitVec 8)) := by rfl
example : (fast_hex_chunks ["00017f", "80dead", "beefff"]) = rtBytes := by rfl
example : (fast_hex_chunks ["00017f", "80dead", "beefff",]) = rtBytes := by rfl

private def rtBv64 : R32 (BitVec 64) :=
  R32.ofFn fun i =>
    match i.toNat with
    | 0 => 0#64
    | 1 => 1#64
    | 15 => 0xdeadbeefcafebabe#64
    | 31 => 0xffffffffffffffff#64
    | k => BitVec.ofNat 64 (k * 0x1001)

#guard encodeR32Bv64 (R32.const 0#64) ==
  "0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;"
#guard encodeR32Bv64 rtBv64 ==
  "0;1;2002;3003;4004;5005;6006;7007;8008;9009;a00a;b00b;c00c;d00d;e00e;deadbeefcafebabe;10010;11011;12012;13013;14014;15015;16016;17017;18018;19019;1a01a;1b01b;1c01c;1d01d;1e01e;ffffffffffffffff;"

example :
    (fastexec_r32_bv64 "0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;") =
      R32.const 0#64 := by
  rfl

example :
    (fastexec_r32_bv64 "0;1;2002;3003;4004;5005;6006;7007;8008;9009;a00a;b00b;c00c;d00d;e00e;deadbeefcafebabe;10010;11011;12012;13013;14014;15015;16016;17017;18018;19019;1a01a;1b01b;1c01c;1d01d;1e01e;ffffffffffffffff;") =
      rtBv64 := by
  rfl

private def rtBv128 : R32 (BitVec 128) :=
  R32.ofFn fun i =>
    match i.toNat with
    | 0 => 0#128
    | 1 => 0x0123456789abcdeffedcba9876543210#128
    | 31 => BitVec.ofNat 128 ((1 <<< 128) - 1)
    | k => BitVec.ofNat 128 (k * 0x10000000100000001)

#guard encodeR32Bv128 (R32.const 0#128) ==
  "0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;"
#guard encodeR32Bv128 rtBv128 ==
  "0;123456789abcdeffedcba9876543210;20000000200000002;30000000300000003;40000000400000004;50000000500000005;60000000600000006;70000000700000007;80000000800000008;90000000900000009;a0000000a0000000a;b0000000b0000000b;c0000000c0000000c;d0000000d0000000d;e0000000e0000000e;f0000000f0000000f;100000001000000010;110000001100000011;120000001200000012;130000001300000013;140000001400000014;150000001500000015;160000001600000016;170000001700000017;180000001800000018;190000001900000019;1a0000001a0000001a;1b0000001b0000001b;1c0000001c0000001c;1d0000001d0000001d;1e0000001e0000001e;ffffffffffffffffffffffffffffffff;"

example :
    (fastexec_r32_bv128 "0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;0;") =
      R32.const 0#128 := by
  rfl

example :
    (fastexec_r32_bv128 "0;123456789abcdeffedcba9876543210;20000000200000002;30000000300000003;40000000400000004;50000000500000005;60000000600000006;70000000700000007;80000000800000008;90000000900000009;a0000000a0000000a;b0000000b0000000b;c0000000c0000000c;d0000000d0000000d;e0000000e0000000e;f0000000f0000000f;100000001000000010;110000001100000011;120000001200000012;130000001300000013;140000001400000014;150000001500000015;160000001600000016;170000001700000017;180000001800000018;190000001900000019;1a0000001a0000001a;1b0000001b0000001b;1c0000001c0000001c;1d0000001d0000001d;1e0000001e0000001e;ffffffffffffffffffffffffffffffff;") =
      rtBv128 := by
  rfl

private def rtBt8Mixed : ByteTag8 :=
  ⟨.conc, .unknown, .relByte 3 2 0x40#64, .conc, .unknown, .relByte 7 5 0x1000#64, .conc, .unknown⟩

private def rtRegTags : R32 RegTag :=
  R32.ofFn fun i =>
    match i.toNat with
    | 0 => .conc
    | 1 => .unknown
    | 2 => .relPtr 0 0x100#64
    | 3 => .negRelPtr 5 0xfffffffffffffff0#64
    | 4 => .bytes ByteTag8.conc
    | 5 => .bytes ByteTag8.unknown
    | 6 => .bytes (ByteTag8.ofRelPtr 2 0x20#64)
    | 7 => .bytes rtBt8Mixed
    | _ => .conc

#guard encodeR32RegTags initRegTags == "CCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCC"
#guard encodeR32RegTags rtRegTags ==
  "CUP0;100;N5;fffffffffffffff0;YAYXYP2;20;Y8CUR3;2;40;CUR7;5;1000;CUCCCCCCCCCCCCCCCCCCCCCCCC"

example :
    (fastexec_r32_reg_tags "CCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCC") = initRegTags := by
  rfl

example :
    (fastexec_r32_reg_tags "CUP0;100;N5;fffffffffffffff0;YAYXYP2;20;Y8CUR3;2;40;CUR7;5;1000;CUCCCCCCCCCCCCCCCCCCCCCCCC") =
      rtRegTags := by
  rfl

private def rtVRegTags : R32 VRegTag :=
  R32.ofFn fun i =>
    match i.toNat with
    | 0 => .conc
    | 1 => .unknown
    | 2 => .hiUnknown
    | 3 => .bytes ByteTag8.conc ByteTag8.unknown
    | 4 => .bytes (ByteTag8.ofRelPtr 1 0x80#64) rtBt8Mixed
    | _ => .conc

#guard encodeR32VRegTags initVRegTags == "CCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCC"
#guard encodeR32VRegTags rtVRegTags ==
  "CUHYAXYP1;80;8CUR3;2;40;CUR7;5;1000;CUCCCCCCCCCCCCCCCCCCCCCCCCCCC"

example :
    (fastexec_r32_vreg_tags "CCCCCCCCCCCCCCCCCCCCCCCCCCCCCCCC") = initVRegTags := by
  rfl

example :
    (fastexec_r32_vreg_tags "CUHYAXYP1;80;8CUR3;2;40;CUR7;5;1000;CUCCCCCCCCCCCCCCCCCCCCCCCCCCC") =
      rtVRegTags := by
  rfl

private def rtByteTree : ByteTree :=
  .node 16
    (.node 8 (.oct Chunk8.zero)
      (.oct ⟨0x01#8, 0x23#8, 0x45#8, 0x67#8, 0x89#8, 0xab#8, 0xcd#8, 0xef#8⟩))
    (.node 8
      (.chunk 3 [0xde#8, 0xad#8, 0xbe#8])
      (.node 0 .empty (.chunk 5 [0x11#8, 0x22#8])))

#guard encodeByteTree .empty == ["E"]
#guard encodeByteTree (.oct Chunk8.zero) == ["Z"]
#guard encodeByteTree rtByteTree 24 ==
  ["N10;N8;ZO0123456789abcde", "fN8;K3;deadbeN0;EC5;2;11", "22"]
#guard encodeByteTree (ByteTree.zeroTree 4096) ==
  ["D800;D400;D200;D100;D80;D40;D20;D10;D8;Z"]

example : (fastexec_byte_tree ["E"]) = ByteTree.empty := by rfl
example : (fastexec_byte_tree ["Z"]) = ByteTree.oct Chunk8.zero := by rfl
example :
    (fastexec_byte_tree ["N10;N8;ZO0123456789abcde", "fN8;K3;deadbeN0;EC5;2;11", "22",]) =
      rtByteTree := by
  rfl
example :
    (fastexec_byte_tree ["D800;D400;D200;D100;D80;D40;D20;D10;D8;Z"]) =
      ByteTree.zeroTree 4096 := by
  rfl

private def rtDirtyCells : DirtyMap Cell :=
  let dm := (DirtyMap.empty : DirtyMap Cell)
  let dm := dm.set 0x0000000000000000#64 none
  let dm := dm.set 0x0000000000000001#64 (some (none, 0xaa#8))
  let dm := dm.set 0x0000000000000fff#64
    (some (some (Perm.protNone, { lazyFree := false, anon := true }), 0x00#8))
  let dm := dm.set 0x0000000000200007#64
    (some (some (Perm.ro, { lazyFree := false, anon := false }), 0x11#8))
  let dm := dm.set 0x00007fff00001234#64
    (some (some (Perm.rw, { lazyFree := false, anon := true }), 0x22#8))
  let dm := dm.set 0x00007fff00001235#64
    (some (some (Perm.rw, { lazyFree := true, anon := true }), 0x33#8))
  let dm := dm.set 0x0000000000401000#64
    (some (some (Perm.rx, { lazyFree := false, anon := false }), 0x44#8))
  dm.set 0xfffffffffffff800#64
    (some (some ({ r := true, w := true, x := true }, { lazyFree := true, anon := true }), 0xff#8))

private def rtAll32PermMetaCells : DirtyMap Cell :=
  let rec go (code : Nat) (dm : DirtyMap Cell) : DirtyMap Cell :=
    match code with
    | 0 => dm
    | n + 1 =>
      let p : Perm := { r := (n &&& 1) != 0, w := (n &&& 2) != 0, x := (n &&& 4) != 0 }
      let v : LinuxVmMeta := { lazyFree := (n &&& 8) != 0, anon := (n &&& 16) != 0 }
      go n (dm.set (BitVec.ofNat 64 (0x1000 + n)) (some (some (p, v), BitVec.ofNat 8 n)))
  go 32 DirtyMap.empty

private def rtErasedDirtyCells : DirtyMap Cell :=
  ((DirtyMap.empty : DirtyMap Cell).set 0x2000#64 none).erase 0x2000#64

#guard encodeDirtyCells (DirtyMap.empty : DirtyMap Cell) == ["."]
#guard encodeDirtyCells rtDirtyCells 32 ==
  ["B810B032;0;B8100B03-_aa777Q00200", ";0007B112;7fff00001;106B30T22b33",
   "401;0000F44771;fffffffffffff;400", "0fff"]
#guard encodeDirtyCells rtAll32PermMetaCells 48 ==
  ["0011;1;00B0fBffA00B01C02D03E04F05G06H07BffI08J09",
   "K0aL0bM0cN0dO0eP0fBffQ10R11S12T13U14V15W16X17Bff",
   "Y18Z19a1ab1bc1cd1de1ef1f"]
#guard encodeDirtyCells rtErasedDirtyCells == ["0021;2;000B00"]

example : (fastexec_dirty_cells ["."]) = (DirtyMap.empty : DirtyMap Cell) := by rfl
example :
    (fastexec_dirty_cells [
      "B810B032;0;B8100B03-_aa777Q00200",
      ";0007B112;7fff00001;106B30T22b33",
      "401;0000F44771;fffffffffffff;400",
      "0fff",
    ]) = rtDirtyCells := by
  rfl
example :
    (fastexec_dirty_cells [
      "0011;1;00B0fBffA00B01C02D03E04F05G06H07BffI08J09",
      "K0aL0bM0cN0dO0eP0fBffQ10R11S12T13U14V15W16X17Bff",
      "Y18Z19a1ab1bc1cd1de1ef1f",
    ]) = rtAll32PermMetaCells := by
  rfl
example : (fastexec_dirty_cells ["0021;2;000B00"]) = rtErasedDirtyCells := by rfl

private def rtDirtyTags : DirtyMap ByteTag :=
  let dm := (DirtyMap.empty : DirtyMap ByteTag)
  let dm := dm.set 0x0000000000000000#64 .conc
  let dm := dm.set 0x0000000000000003#64 .unknown
  let dm := dm.set 0x0000000000200010#64 (.relByte 0 0 0x0#64)
  let dm := dm.set 0x00007fff00001237#64 (.relByte 4 7 0xfffffffffffffff8#64)
  dm.set 0xfffffffffffff005#64 (.relByte 12 9 0x1234#64)

#guard encodeDirtyTags (DirtyMap.empty : DirtyMap ByteTag) == ["."]
#guard encodeDirtyTags rtDirtyTags 32 ==
  ["B810B032;0;000B09CU200;0020R0;0;", "0;1;7fff00001;1067R4;7;fffffffff",
   "ffffff8;771;fffffffffffff;0005Rc", ";9;1234;"]

example : (fastexec_dirty_tags ["."]) = (DirtyMap.empty : DirtyMap ByteTag) := by rfl
example :
    (fastexec_dirty_tags [
      "B810B032;0;000B09CU200;0020R0;0;",
      "0;1;7fff00001;1067R4;7;fffffffff",
      "ffffff8;771;fffffffffffff;0005Rc",
      ";9;1234;",
    ]) = rtDirtyTags := by
  rfl

private def rtPartialMemTags : PartialMemTags :=
  { top := rtDirtyTags
    layers := [
      .uninitRange 0x7fff00000000#64 0x4000,
      .clearRange 0x7fff00001000#64 0x1000,
      .snapshot ((DirtyMap.empty : DirtyMap ByteTag).set 0x400008#64 (.relByte 1 3 0x18#64)),
    ] }

#guard encodePartialMemTags PartialMemTags.empty == [".0;"]
#guard encodePartialMemTags rtPartialMemTags 32 ==
  ["B810B032;0;000B09CU200;0020R0;0;", "0;1;7fff00001;1067R4;7;fffffffff",
   "ffffff8;771;fffffffffffff;0005Rc", ";9;1234;3;U7fff00000000;4000;C7f",
   "ff00001000;1000;S0001;400;0010R1", ";3;18;"]

example : (fastexec_partial_mem_tags [".0;"]) = PartialMemTags.empty := by rfl
example :
    (fastexec_partial_mem_tags [
      "B810B032;0;000B09CU200;0020R0;0;",
      "0;1;7fff00001;1067R4;7;fffffffff",
      "ffffff8;771;fffffffffffff;0005Rc",
      ";9;1234;3;U7fff00000000;4000;C7f",
      "ff00001000;1000;S0001;400;0010R1",
      ";3;18;",
    ]) = rtPartialMemTags := by
  rfl

end RoundTripTests

end ProofLib.Core.FastExec.CkptMacro
