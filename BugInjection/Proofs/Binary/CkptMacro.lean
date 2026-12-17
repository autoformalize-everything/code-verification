/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public meta import Lean
public import AsmCore.Linux.State
public meta import AsmCore.Linux.State
public import ProofLib.Core.FastExec.CkptMacro
public meta import ProofLib.Core.FastExec.CkptMacro

/-!
# Checkpoint Serialization & Constructor Macros (`BugInjection.Proofs.Binary.CkptMacro`)

Thin wrapper re-exporting `ProofLib.Core.FastExec.CkptMacro` under
`Symbolic.BugInjection.Disproofs.Impl.CkptMacro` (preserving `fast_hex`, `fast_hex_chunks`, and
all `fastexec_*` scoped macros so all `FastInputs.lean`, `SharedFastBlobs.lean`, and generated
`Ckpt*.lean` modules elaborate directly to constructor-form `Expr` trees), plus the compact
`ckpt_trace` codec for `List AsmCore.TraceEvent`.
-/

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.CkptMacro

public section

export ProofLib.Core.FastExec.CkptMacro (
  encodeHex
  encodeHexChunks
  encodeR32Bv64
  encodeR32Bv128
  encodeR32RegTags
  encodeR32VRegTags
  encodeByteTree
  encodeDirtyCells
  encodeDirtyTags
  encodePartialMemTags
)

private def traceHexDigitLower (n : Nat) : Char :=
  match n &&& 0xf with
  | 0  => '0' | 1  => '1' | 2  => '2' | 3  => '3'
  | 4  => '4' | 5  => '5' | 6  => '6' | 7  => '7'
  | 8  => '8' | 9  => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _  => 'f'

private def pushTraceAscii (buf : ByteArray) (s : String) : ByteArray :=
  buf ++ s.toByteArray

private def pushTraceByteHexLower (buf : ByteArray) (b : UInt8) : ByteArray :=
  let n := b.toNat
  let hi := (traceHexDigitLower (n / 16)).toNat.toUInt8
  let lo := (traceHexDigitLower (n % 16)).toNat.toUInt8
  (buf.push hi).push lo

/-- Split a UTF-8 `ByteArray` into chunks of at least `chunkBytes` bytes at UTF-8 codepoint
boundaries. -/
def splitTraceUtf8Chunks (ba : ByteArray) (chunkBytes : Nat := 200) : List String := Id.run do
  if ba.size == 0 then
    return [""]
  let mut out : Array String := #[]
  let mut start : Nat := 0
  while start < ba.size do
    let mut stop := Nat.min (start + chunkBytes) ba.size
    while stop < ba.size && (ba.get! stop &&& 0xc0) == 0x80 do
      stop := stop + 1
    out := out.push (String.fromUTF8! (ba.extract start stop))
    start := stop
  return out.toList

/-- Encode `List AsmCore.TraceEvent` into compact ASCII/UTF-8 bytes inverse to `ckpt_trace`. -/
def encodeTraceToBuf (evs : List AsmCore.TraceEvent) : ByteArray := Id.run do
  let mut buf := ByteArray.empty
  for ev in evs do
    match ev with
    | .writeByte .stdout b =>
      buf := pushTraceByteHexLower (buf.push 'O'.toNat.toUInt8) b.toNat.toUInt8
    | .writeByte .stderr b =>
      buf := pushTraceByteHexLower (buf.push 'E'.toNat.toUInt8) b.toNat.toUInt8
    | .writeByte (.fd fd) b =>
      let b1 := pushTraceAscii (buf.push 'F'.toNat.toUInt8) (toString fd.toNat ++ ";")
      buf := pushTraceByteHexLower b1 b.toNat.toUInt8
    | .fileChanged path =>
      let pb := path.toByteArray
      let b1 := pushTraceAscii (buf.push 'C'.toNat.toUInt8) (toString pb.size ++ ";")
      buf := b1 ++ pb
    | .readStdinByte b =>
      buf := pushTraceByteHexLower (buf.push 'I'.toNat.toUInt8) b.toNat.toUInt8
  return buf

/-- Encode `List AsmCore.TraceEvent` into string chunks for `ckpt_trace`. -/
def encodeTrace (evs : List AsmCore.TraceEvent) (chunkBytes : Nat := 200) : List String :=
  splitTraceUtf8Chunks (encodeTraceToBuf evs) chunkBytes

end

end Symbolic.BugInjection.Disproofs.Impl.CkptMacro

section ForwardEngineMacros

open Lean
open scoped ProofLib.Core.FastExec.CkptMacro

private meta def expandFastHex (s : TSyntax `str) : MacroM Term :=
  `(fast_hex $s)

private meta def expandFastHexChunks (ss : Syntax.TSepArray `str ",") : MacroM Term :=
  `(fast_hex_chunks [ $ss,* ])

private meta def expandR32Bv64 (s : TSyntax `str) : MacroM Term :=
  `(fastexec_r32_bv64 $s)

private meta def expandR32Bv128 (s : TSyntax `str) : MacroM Term :=
  `(fastexec_r32_bv128 $s)

private meta def expandR32RegTags (s : TSyntax `str) : MacroM Term :=
  `(fastexec_r32_reg_tags $s)

private meta def expandR32VRegTags (s : TSyntax `str) : MacroM Term :=
  `(fastexec_r32_vreg_tags $s)

private meta def expandByteTree (ss : Syntax.TSepArray `str ",") : MacroM Term :=
  `(fastexec_byte_tree [ $ss,* ])

private meta def expandDirtyCells (ss : Syntax.TSepArray `str ",") : MacroM Term :=
  `(fastexec_dirty_cells [ $ss,* ])

private meta def expandDirtyTags (ss : Syntax.TSepArray `str ",") : MacroM Term :=
  `(fastexec_dirty_tags [ $ss,* ])

private meta def expandPartialMemTags (ss : Syntax.TSepArray `str ",") : MacroM Term :=
  `(fastexec_partial_mem_tags [ $ss,* ])

end ForwardEngineMacros

namespace Symbolic.BugInjection.Disproofs.Impl.CkptMacro

public section

scoped syntax "fast_hex " str : term
scoped syntax "fast_hex_chunks " "[" str,*,? "]" : term
scoped syntax "fastexec_r32_bv64 " str : term
scoped syntax "fastexec_r32_bv128 " str : term
scoped syntax "fastexec_r32_reg_tags " str : term
scoped syntax "fastexec_r32_vreg_tags " str : term
scoped syntax "fastexec_byte_tree " "[" str,*,? "]" : term
scoped syntax "fastexec_dirty_cells " "[" str,*,? "]" : term
scoped syntax "fastexec_dirty_tags " "[" str,*,? "]" : term
scoped syntax "fastexec_partial_mem_tags " "[" str,*,? "]" : term
scoped syntax "fastexec_write_block " term:arg term:arg "[" str,*,? "]" "[" str,*,? "]" : term
scoped syntax "ckpt_trace " "[" str,*,? "]" : term

end

public meta section

open Lean Elab Term

macro_rules
  | `(fast_hex $s:str) => expandFastHex s
  | `(fast_hex_chunks [ $ss:str,* ]) => expandFastHexChunks ss
  | `(fastexec_r32_bv64 $s:str) => expandR32Bv64 s
  | `(fastexec_r32_bv128 $s:str) => expandR32Bv128 s
  | `(fastexec_r32_reg_tags $s:str) => expandR32RegTags s
  | `(fastexec_r32_vreg_tags $s:str) => expandR32VRegTags s
  | `(fastexec_byte_tree [ $ss:str,* ]) => expandByteTree ss
  | `(fastexec_dirty_cells [ $ss:str,* ]) => expandDirtyCells ss
  | `(fastexec_dirty_tags [ $ss:str,* ]) => expandDirtyTags ss
  | `(fastexec_partial_mem_tags [ $ss:str,* ]) => expandPartialMemTags ss

private def traceHexNib? (b : UInt8) : Option Nat :=
  let c := b.toNat
  if '0'.toNat ≤ c && c ≤ '9'.toNat then some (c - '0'.toNat)
  else if 'a'.toNat ≤ c && c ≤ 'f'.toNat then some (c - 'a'.toNat + 10)
  else if 'A'.toNat ≤ c && c ≤ 'F'.toNat then some (c - 'A'.toNat + 10)
  else none

private def parseTraceNatSemi (arr : ByteArray) (pos : Nat) : Except String (Nat × Nat) := do
  let mut i := pos
  let mut acc : Nat := 0
  let mut saw := false
  while i < arr.size do
    let b := arr.get! i
    i := i + 1
    if b == ';'.toNat.toUInt8 then
      if !saw then throw s!"expected decimal digit before ';' at byte {pos}"
      return (acc, i)
    if b < '0'.toNat.toUInt8 || b > '9'.toNat.toUInt8 then
      throw s!"invalid decimal digit at byte {i - 1}"
    acc := acc * 10 + (b.toNat - '0'.toNat)
    saw := true
  throw s!"unterminated decimal integer at byte {pos}"

private def parseTraceHexByte (arr : ByteArray) (pos : Nat) : Except String (Nat × Nat) := do
  if pos + 2 > arr.size then
    throw s!"truncated hex byte at offset {pos}"
  let some hi := traceHexNib? (arr.get! pos)
    | throw s!"invalid hex digit at offset {pos}"
  let some lo := traceHexNib? (arr.get! (pos + 1))
    | throw s!"invalid hex digit at offset {pos + 1}"
  return (16 * hi + lo, pos + 2)

private def mkTraceBvExpr (w val : Nat) : Expr :=
  mkApp2 (Lean.mkConst ``BitVec.ofNat) (mkNatLit w) (mkNatLit val)

private def parseTraceExpr (s : String) : Except String Expr := do
  let arr := s.toByteArray
  let writeByteFn := Lean.mkConst ``AsmCore.TraceEvent.writeByte
  let stdoutC := Lean.mkConst ``AsmCore.OutputStream.stdout
  let stderrC := Lean.mkConst ``AsmCore.OutputStream.stderr
  let fdC := Lean.mkConst ``AsmCore.OutputStream.fd
  let fileChangedFn := Lean.mkConst ``AsmCore.TraceEvent.fileChanged
  let readStdinByteFn := Lean.mkConst ``AsmCore.TraceEvent.readStdinByte
  let bv8Exprs : Array Expr := Array.ofFn fun i : Fin 256 => mkTraceBvExpr 8 i.val
  let mut evs : Array Expr := #[]
  let mut pos : Nat := 0
  while pos < arr.size do
    let tag := Char.ofNat (arr.get! pos).toNat
    if tag == 'O' then
      let (bv, p') ← parseTraceHexByte arr (pos + 1)
      pos := p'
      evs := evs.push (mkApp2 writeByteFn stdoutC bv8Exprs[bv]!)
    else if tag == 'E' then
      let (bv, p') ← parseTraceHexByte arr (pos + 1)
      pos := p'
      evs := evs.push (mkApp2 writeByteFn stderrC bv8Exprs[bv]!)
    else if tag == 'F' then
      let (fd, p1) ← parseTraceNatSemi arr (pos + 1)
      let (bv, p2) ← parseTraceHexByte arr p1
      pos := p2
      let stm := mkApp fdC (mkTraceBvExpr 64 fd)
      evs := evs.push (mkApp2 writeByteFn stm bv8Exprs[bv]!)
    else if tag == 'C' then
      let (plen, p1) ← parseTraceNatSemi arr (pos + 1)
      if p1 + plen > arr.size then
        throw s!"truncated fileChanged path at offset {p1}"
      let pstr := String.fromUTF8! (arr.extract p1 (p1 + plen))
      pos := p1 + plen
      evs := evs.push (mkApp fileChangedFn (mkStrLit pstr))
    else if tag == 'I' then
      let (bv, p') ← parseTraceHexByte arr (pos + 1)
      pos := p'
      evs := evs.push (mkApp readStdinByteFn bv8Exprs[bv]!)
    else
      throw s!"unexpected trace tag '{tag}' at offset {pos}"
  let evTy := Lean.mkConst ``AsmCore.TraceEvent
  let mut acc := mkApp (Lean.mkConst ``List.nil [Level.zero]) evTy
  for idx in [0:evs.size] do
    let e := evs[evs.size - 1 - idx]!
    acc := mkApp3 (Lean.mkConst ``List.cons [Level.zero]) evTy e acc
  return acc

elab_rules : term
  | `(fastexec_write_block $base $len [ $bs:str,* ] [ $tr:str,* ]) => do
    let bv8Ty := mkApp (Lean.mkConst ``BitVec) (mkNatLit 8)
    let bv64Ty := mkApp (Lean.mkConst ``BitVec) (mkNatLit 64)
    let natTy := Lean.mkConst ``Nat
    let baseE ← elabTerm base (some bv64Ty)
    let lenE ← elabTerm len (some natTy)
    let bsStx ← liftMacroM (expandFastHexChunks bs)
    let bsE ← elabTerm bsStx none
    let trStx ← liftMacroM (expandByteTree tr)
    let trE ← elabTerm trStx none
    let hMatch := mkApp (Lean.mkConst ``ProofLib.Core.FastExec.ByteTree.ofBytes_matches) bsE
    let hLen := mkApp2 (Lean.mkConst ``Eq.refl [Level.one]) natTy lenE
    let pMatch := mkApp2 (Lean.mkConst ``ProofLib.Core.FastExec.ByteTree.Matches) trE bsE
    let pLen := mkApp3 (Lean.mkConst ``Eq [Level.one]) natTy
      (mkApp2 (Lean.mkConst ``List.length [Level.zero]) bv8Ty bsE) lenE
    let hBoth := mkApp4 (Lean.mkConst ``And.intro) pMatch pLen hMatch hLen
    return mkApp5 (Lean.mkConst ``ProofLib.Core.FastExec.VmaLayer.writeBlock)
      baseE lenE bsE trE hBoth
  | `(ckpt_trace [ $ss:str,* ]) => do
    let joined := String.join (ss.getElems.toList.map TSyntax.getString)
    match parseTraceExpr joined with
    | .ok e => return e
    | .error msg => throwError "ckpt_trace: {msg}"

end

end Symbolic.BugInjection.Disproofs.Impl.CkptMacro
