/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Lean.Elab.Term
public meta import Lean.Elab.Term.TermElabM
public meta import AsmCore.Surface.IncludeBytes

/-!
# Compile-Time SHA-256-Pinned File Elaborator `file_bytes%` (`AsmCore.Surface.FileBytes`)

- **Layer / Role**: `AsmCore` Trusted Surface Specification Support (`Role::Spec`, definitions and
  elaboration-time file loader only, 0 theorems).
- **Purpose & Key Exports**: Defines `elabFileBytes` and the `file_bytes% "path" sha256 "<hex>"`
  term elaborator in `namespace AsmCore.Process`, splicing the raw bytes of a binary file (after
  checking its SHA-256 digest) into a `List (BitVec 8)` term at elaboration time. Large files are
  packed into a balanced binary tree of 4 KiB little-endian `Nat` chunks decoded via `FileBytes.*`
  so `.olean` storage stays ~`1.07×` raw binary size and elaboration succeeds under default
  `maxRecDepth`.
-/

@[expose] public section

namespace AsmCore.Process

namespace FileBytes

/-- Unpack 8 little-endian bytes from `v : Nat` onto `tail`. -/
def unpack8 (v : Nat) (tail : List (BitVec 8)) : List (BitVec 8) :=
  BitVec.ofNat 8 v ::
  BitVec.ofNat 8 (Nat.div v 0x1_00) ::
  BitVec.ofNat 8 (Nat.div v 0x1_00_00) ::
  BitVec.ofNat 8 (Nat.div v 0x1_00_00_00) ::
  BitVec.ofNat 8 (Nat.div v 0x1_00_00_00_00) ::
  BitVec.ofNat 8 (Nat.div v 0x1_00_00_00_00_00) ::
  BitVec.ofNat 8 (Nat.div v 0x1_00_00_00_00_00_00) ::
  BitVec.ofNat 8 (Nat.div v 0x1_00_00_00_00_00_00_00) :: tail

/-- Split a `2 * n`-byte little-endian `Nat` (`base = 256 ^ n`) into low and high `n`-byte halves
    unpacked onto `tail`. -/
def unpackPair (f : Nat → List (BitVec 8) → List (BitVec 8)) (base : Nat)
    (v : Nat) (tail : List (BitVec 8)) : List (BitVec 8) :=
  f (Nat.mod v base) (f (Nat.div v base) tail)

def base8    : Nat := Nat.pow 256 8
def base16   : Nat := Nat.mul base8 base8
def base32   : Nat := Nat.mul base16 base16
def base64   : Nat := Nat.mul base32 base32
def base128  : Nat := Nat.mul base64 base64
def base256  : Nat := Nat.mul base128 base128
def base512  : Nat := Nat.mul base256 base256
def base1024 : Nat := Nat.mul base512 base512
def base2048 : Nat := Nat.mul base1024 base1024

def unpack16   : Nat → List (BitVec 8) → List (BitVec 8) := unpackPair unpack8    base8
def unpack32   : Nat → List (BitVec 8) → List (BitVec 8) := unpackPair unpack16   base16
def unpack64   : Nat → List (BitVec 8) → List (BitVec 8) := unpackPair unpack32   base32
def unpack128  : Nat → List (BitVec 8) → List (BitVec 8) := unpackPair unpack64   base64
def unpack256  : Nat → List (BitVec 8) → List (BitVec 8) := unpackPair unpack128  base128
def unpack512  : Nat → List (BitVec 8) → List (BitVec 8) := unpackPair unpack256  base256
def unpack1024 : Nat → List (BitVec 8) → List (BitVec 8) := unpackPair unpack512  base512
def unpack2048 : Nat → List (BitVec 8) → List (BitVec 8) := unpackPair unpack1024 base1024
def unpack4096 : Nat → List (BitVec 8) → List (BitVec 8) := unpackPair unpack2048 base2048

/-- Compose two byte-list builders (`a (b tail)`), keeping balanced-tree elaboration depth
    `O(log N)` without materializing intermediate lists. -/
def concat (a b : List (BitVec 8) → List (BitVec 8))
    (tail : List (BitVec 8)) : List (BitVec 8) :=
  a (b tail)

end FileBytes

meta section

open Lean Elab Term

namespace FileBytes

/-- Encode `bs[lo .. lo + len)` as a little-endian `Nat` using divide-and-conquer shifts
    (`O(len log len)`). -/
def encodeNatLE (bs : ByteArray) (lo len : Nat) : Nat :=
  if _ : len ≤ 8 then Id.run do
    let mut acc : Nat := 0
    for i in [0:len] do
      acc := (acc <<< 8) ||| (bs.get! (lo + len - 1 - i)).toNat
    return acc
  else
    let half := len / 2
    encodeNatLE bs lo half ||| (encodeNatLE bs (lo + half) (len - half) <<< (half * 8))
termination_by len

/-- Decoder constant for a power-of-two byte chunk size `8, 16, ..., 4096`. -/
def unpackFnName : Nat → Name
  | 4096 => ``unpack4096
  | 2048 => ``unpack2048
  | 1024 => ``unpack1024
  | 512  => ``unpack512
  | 256  => ``unpack256
  | 128  => ``unpack128
  | 64   => ``unpack64
  | 32   => ``unpack32
  | 16   => ``unpack16
  | _    => ``unpack8

/-- Encode `bs[lo .. lo + len)` (non-empty, `< 4096`, divisible by 8) as a chain of descending
    power-of-two chunks (`2048..8`). -/
def mkAlignedTail (bs : ByteArray) (lo len : Nat) : Expr := Id.run do
  let mut pos := lo
  let mut rem := len
  let mut acc? : Option Expr := none
  for step in [2048, 1024, 512, 256, 128, 64, 32, 16, 8] do
    if step ≤ rem then
      let leaf := mkApp (mkConst (unpackFnName step)) (mkNatLit (encodeNatLE bs pos step))
      acc? := some (match acc? with | none => leaf | some acc => mkApp2 (mkConst ``concat) acc leaf)
      pos := pos + step
      rem := rem - step
  return acc?.get!

/-- Encode `nChunks` 4 KiB chunks starting at `lo` plus `tailLen` (`< 4096`, divisible by 8)
    trailing bytes as a balanced binary tree. -/
def mkBalanced (bs : ByteArray) (lo nChunks tailLen : Nat) : Expr :=
  if _ : nChunks ≤ 1 then
    if nChunks == 0 then
      mkAlignedTail bs lo tailLen
    else
      let leaf := mkApp (mkConst ``unpack4096) (mkNatLit (encodeNatLE bs lo 4096))
      if tailLen == 0 then
        leaf
      else
        mkApp2 (mkConst ``concat) leaf (mkAlignedTail bs (lo + 4096) tailLen)
  else
    let left := nChunks / 2
    mkApp2 (mkConst ``concat)
      (mkBalanced bs lo left 0)
      (mkBalanced bs (lo + left * 4096) (nChunks - left) tailLen)
termination_by nChunks

/-- Build a compact `List (BitVec 8)` `Expr` for `bs` using balanced 4 KiB little-endian `Nat`
    chunks and at most 7 trailing literal `List.cons` bytes. -/
def toCompactListExpr (bs : ByteArray) : Expr :=
  let mainEnd := bs.size - (bs.size % 8)
  let tail := IncludeBytes.toListExpr (bs.extract mainEnd bs.size)
  if mainEnd == 0 then
    tail
  else
    mkApp (mkBalanced bs 0 (mainEnd / 4096) (mainEnd % 4096)) tail

end FileBytes

/-- Elaborate a binary file at `filePath` (relative to the current Lean file) into a compact
    `List (BitVec 8)` term after verifying its lowercase hex SHA-256 digest `expectedSha256`. -/
def elabFileBytes (filePath expectedSha256 : String) : TermElabM Expr := do
  let p : System.FilePath := filePath
  let dir := (System.FilePath.mk (← getFileName)).parent.getD "."
  let resolved := if p.isAbsolute then p else dir / p
  let bs ← IO.FS.readBinFile resolved
  let out ← IO.Process.output { cmd := "sha256sum", args := #[resolved.toString] }
  let actual := ((out.stdout.splitOn " ").headD "").trimAscii.toString
  if out.exitCode != 0 || actual != expectedSha256.toLower then
    throwError "file_bytes%: {resolved}: sha256 mismatch (expected {expectedSha256}, got {actual})"
  return FileBytes.toCompactListExpr bs

/-- `file_bytes% "path/to/file" sha256 "<64-char-hex>"`: splice the raw bytes of a file (verified
    against its SHA-256 digest) into a `List (BitVec 8)` term at elaboration time. -/
syntax (name := fileBytesLit) "file_bytes% " str ident str : term

@[term_elab fileBytesLit]
def elabFileBytesTerm : TermElab := fun stx _ => do
  match stx with
  | `(file_bytes% $p:str $kw:ident $h:str) =>
    if kw.getId != `sha256 then
      throwErrorAt kw "file_bytes%: expected 'sha256'"
    elabFileBytes p.getString h.getString
  | _ => throwUnsupportedSyntax

end

end AsmCore.Process
end
