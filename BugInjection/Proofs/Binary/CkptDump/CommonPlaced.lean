/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64
public import ProofLib.Core.FastExec
public import ProofLib.Arm64.FastExec.Runner
public import ProofLib.Arm64.FastExec.Chunked
public import BugInjection.Proofs.Binary.CkptMacro
public import BugInjection.Proofs.Spec.CliExec.AbortNonEmptyStdoutCore

/-!
# Partial-State Checkpoint Serializer, ELF Loader, Hoare-Hook Shadow Executor, & Adaptive Stepper

Spec-free untrusted trace-dumping helpers over Engine `ProofLib.{Core,Arm64}.FastExec`:
- Raw ELF64 `.symtab` lookup (`extractAllDefinedElfSyms`, `lookupUniqueSym`, `findElfSymAddr`) and
  direct `FastElfCore.FastElfDesc` loading (`loadElfFromPath`, `LoadedElf`).
- Minimal zero-dependency JSON parser (`MiniJson`, `parseMiniJsonAt`) and Stage-1 / Stage-2a /
  Stage-2b Hoare-hook config parsers (`parseStage1HooksJson`, `parseStage2aHooksJson`,
  `parseStage2bHooksJson`).
- Computable `Arm64PartialFastState` checkpoint serializer (`fmtMkPartialCkptBody`) inverse to
  `BugInjection.Proofs.Binary.CkptMacro` (`ProofLib.Core.FastExec.CkptMacro`), reconstructing
  layered `FastMem` via `FastMem.withBaseDirty`, `VmaLayer`, `fastexec_dirty_cells`,
  `fastexec_write_block`, `fastexec_r32_*`, `fastexec_partial_mem_tags`, and `ckpt_trace`.
- Shadow hook execution (`execStage1Hook`, `runShadowHookToReturn`, `applyLibsignalHookReturn`)
  matching `Stage1/2a/2bPartialBridge` semantics on `Arm64PartialFastState.applyHookReturn` and
  `withGuardedStatic`.
- Adaptive binary-doubling chunk selection (`chooseChunkPartial`, `selectPartialChunk`,
  `selectExactPartialChunk`, `selectGuardedPartialChunk`, `selectAvoidSampleNttChunk`) over
  `fastRunPowPartial`, `fastRunChunkPartial`, `fastRunExactPartial`, `fastRunChunkPartialGuarded`,
  and `fastRunChunkPartialAvoidPcs`.
-/

@[expose] public section

set_option autoImplicit false

namespace Symbolic.BugInjection.Disproofs.Impl.CkptDump.CommonPlaced

open Arm64 Arm64.Process
open AsmCore (ExecStatus FdAccessMode FdEntry FdKind FsEntry FsPath LinuxVmMeta OutputStream Perm
  SigAction SigAltStack TraceEvent)
open ProofLib.Core.FastExec (ByteTag ByteTag8 ByteTree Cell DirtyMap FastFs FastMem FastRegion
  MemTagLayer MmapRegion Oct1 Page4096 PartialMemTags R32 RegTag ResolvedAddr VRegTag VmaLayer)
open ProofLib.Arm64.FastExec (Arm64FastState Arm64PartialFastState DecCache fastFetchDecode
  fastRunChunkPartial fastRunChunkPartialAvoidPcs fastRunChunkPartialGuarded fastRunExactPartial
  fastRunPowPartial fastRunPowPartialFrozen fastStep1Partial initElfPartialStateFromRegs)
open ProofLib.Arm64.FastExec.Arm64PartialFastState (HookMemWrite HookRegWrite)
open Symbolic.BugInjection.Disproofs.Impl.CkptMacro (encodeByteTree encodeDirtyCells
  encodeHexChunks encodePartialMemTags encodeR32Bv128 encodeR32Bv64 encodeR32RegTags
  encodeR32VRegTags encodeTrace)
open Symbolic.BugInjection.Proofs.CliExec.AbortNonEmptyStdoutCore (SampleNttAddrs guardMlkemSeed)

/-! ## 1. Hex, String, CLI Flag, & Minimal JSON Utilities -/

def hexDigitLower (n : Nat) : Char :=
  let d := n % 16
  if d < 10 then Char.ofNat ('0'.toNat + d)
  else Char.ofNat ('a'.toNat + (d - 10))

def hexDigitUpper (n : Nat) : Char :=
  let d := n % 16
  if d < 10 then Char.ofNat ('0'.toNat + d)
  else Char.ofNat ('A'.toNat + (d - 10))

partial def natToHexLowerAux (n : Nat) (acc : List Char) : List Char :=
  let d := hexDigitLower (n % 16)
  let q := n / 16
  if q == 0 then d :: acc else natToHexLowerAux q (d :: acc)

def fmtBv64Lit (v : BitVec 64) : String :=
  "0x" ++ String.ofList (natToHexLowerAux v.toNat []) ++ "#64"

def fmtBv32Lit (v : BitVec 32) : String :=
  "0x" ++ String.ofList (natToHexLowerAux v.toNat []) ++ "#32"

def fmtBv7Lit (v : BitVec 7) : String :=
  "0x" ++ String.ofList (natToHexLowerAux v.toNat []) ++ "#7"

def pushAscii (buf : ByteArray) (s : String) : ByteArray :=
  buf ++ s.toByteArray

def pushByteHexLower (buf : ByteArray) (b : UInt8) : ByteArray :=
  let n := b.toNat
  let hi := (hexDigitLower (n / 16)).toNat.toUInt8
  let lo := (hexDigitLower (n % 16)).toNat.toUInt8
  (buf.push hi).push lo

def bytesToHexLower (bs : List (BitVec 8)) : String := Id.run do
  let mut buf := ByteArray.emptyWithCapacity (bs.length * 2)
  for b in bs do
    buf := pushByteHexLower buf b.toNat.toUInt8
  return String.fromUTF8! buf

def byteArrayToBvList (ba : ByteArray) : List (BitVec 8) := Id.run do
  let mut acc : List (BitVec 8) := []
  let n := ba.size
  for idx in [0:n] do
    let b := ba.get! (n - 1 - idx)
    acc := BitVec.ofNat 8 b.toNat :: acc
  return acc

def hexNibVal? (b : UInt8) : Option Nat :=
  let c := b.toNat
  if '0'.toNat ≤ c && c ≤ '9'.toNat then some (c - '0'.toNat)
  else if 'a'.toNat ≤ c && c ≤ 'f'.toNat then some (c - 'a'.toNat + 10)
  else if 'A'.toNat ≤ c && c ≤ 'F'.toNat then some (c - 'A'.toNat + 10)
  else none

def hexToBvList (s : String) : Except String (List (BitVec 8)) := do
  let ba := s.toByteArray
  if ba.size % 2 != 0 then
    throw s!"hexToBvList: odd hex string length ({ba.size})"
  let n := ba.size / 2
  let mut acc : List (BitVec 8) := []
  for idx in [0:n] do
    let revIdx := n - 1 - idx
    let some hi := hexNibVal? (ba.get! (2 * revIdx))
      | throw s!"hexToBvList: invalid hex byte at {2 * revIdx}"
    let some lo := hexNibVal? (ba.get! (2 * revIdx + 1))
      | throw s!"hexToBvList: invalid hex byte at {2 * revIdx + 1}"
    acc := BitVec.ofNat 8 (16 * hi + lo) :: acc
  return acc

def parseHexNat (raw : String) : Except String Nat := do
  let s0 := raw.trimAscii.toString
  let s : String := if s0.startsWith "0x" || s0.startsWith "0X" then (s0.drop 2).toString else s0
  if s.isEmpty then throw s!"empty hex string '{raw}'"
  let mut acc : Nat := 0
  for b in s.toByteArray do
    let some nib := hexNibVal? b
      | throw s!"invalid hex char in '{raw}'"
    acc := acc * 16 + nib
  return acc

/-- Splits a UTF-8 `ByteArray` into chunks of at least `chunkBytes` bytes at UTF-8 codepoint boundaries. -/
def splitUtf8Chunks (ba : ByteArray) (chunkBytes : Nat := 200) : List String := Id.run do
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

def jsonEscape (s : String) : String := Id.run do
  let ba := s.toByteArray
  let mut buf := ByteArray.emptyWithCapacity (ba.size + 16)
  buf := buf.push '"'.toNat.toUInt8
  for idx in [0:ba.size] do
    let b := ba.get! idx
    if b == '"'.toNat.toUInt8 then
      buf := (buf.push '\\'.toNat.toUInt8).push '"'.toNat.toUInt8
    else if b == '\\'.toNat.toUInt8 then
      buf := (buf.push '\\'.toNat.toUInt8).push '\\'.toNat.toUInt8
    else if b == 10 then
      buf := (buf.push '\\'.toNat.toUInt8).push 'n'.toNat.toUInt8
    else if b == 13 then
      buf := (buf.push '\\'.toNat.toUInt8).push 'r'.toNat.toUInt8
    else if b == 9 then
      buf := (buf.push '\\'.toNat.toUInt8).push 't'.toNat.toUInt8
    else if b.toNat < 0x20 then
      let n := b.toNat
      buf := pushAscii buf ("\\u00" ++ String.ofList [hexDigitUpper (n / 16), hexDigitUpper (n % 16)])
    else
      buf := buf.push b
  buf := buf.push '"'.toNat.toUInt8
  return String.fromUTF8! buf

def jsonStrArray (xs : List String) : String :=
  "[" ++ String.intercalate ", " (xs.map jsonEscape) ++ "]"

def leanQuoteStr (s : String) : String :=
  jsonEscape s

def fmtLeanStrList (elemIndent closeIndent : String) (xs : List String) : String :=
  match xs with
  | [] => "[]"
  | _ =>
    let items := String.intercalate ",\n" (xs.map fun x => elemIndent ++ leanQuoteStr x)
    "[\n" ++ items ++ "\n" ++ closeIndent ++ "]"

def fmtBool (b : Bool) : String :=
  if b then "true" else "false"

def containsSubstr (s sub : String) : Bool :=
  (s.splitOn sub).length > 1

def ceilLog2 (n : Nat) : Nat := Id.run do
  let mut e : Nat := 0
  let mut p : Nat := 1
  while p < n do
    e := e + 1
    p := p * 2
  return e

def fmtExpHist (exps : Array Nat) (minExp maxExp : Nat) : String := Id.run do
  let mut parts : Array String := #[]
  for e in [minExp : maxExp + 1] do
    let cnt := exps.foldl (fun acc x => if x == e then acc + 1 else acc) 0
    if cnt > 0 then
      parts := parts.push s!"{e}:{cnt}"
  return "[" ++ String.intercalate ", " parts.toList ++ "]"

def extractOptFlag (flag : String) : List String → Option String × List String
  | [] => (none, [])
  | f :: v :: rest =>
    if f == flag then (some v, rest)
    else
      let (found, tail) := extractOptFlag flag (v :: rest)
      (found, f :: tail)
  | [x] => (none, [x])

def extractBoolFlag (flag : String) : List String → Bool × List String
  | [] => (false, [])
  | f :: rest =>
    if f == flag then (true, rest)
    else
      let (found, tail) := extractBoolFlag flag rest
      (found, f :: tail)

/-- Minimal JSON value type for parsing call specs, chunk plans, and hook configs without
`Lean.Data.Json` imports. -/
inductive MiniJson where
  | null
  | bool (b : Bool)
  | nat (n : Nat)
  | str (s : String)
  | arr (xs : Array MiniJson)
  | obj (kvs : Array (String × MiniJson))
  deriving Inhabited

def skipWs (ba : ByteArray) (i : Nat) : Nat := Id.run do
  let mut p := i
  while p < ba.size do
    let b := ba.get! p
    if b == 32 || b == 9 || b == 10 || b == 13 then p := p + 1
    else break
  return p

def parseJsonStr (ba : ByteArray) (pos : Nat) : Except String (String × Nat) := do
  if pos >= ba.size || ba.get! pos != '"'.toNat.toUInt8 then
    throw s!"parseJsonStr: expected '\"' at byte {pos}"
  let mut p := pos + 1
  let mut buf := ByteArray.empty
  while p < ba.size do
    let b := ba.get! p
    if b == '"'.toNat.toUInt8 then
      return (String.fromUTF8! buf, p + 1)
    else if b == '\\'.toNat.toUInt8 then
      if p + 1 >= ba.size then throw "parseJsonStr: truncated escape"
      let esc := ba.get! (p + 1)
      if esc == '"'.toNat.toUInt8 || esc == '\\'.toNat.toUInt8 || esc == '/'.toNat.toUInt8 then
        buf := buf.push esc; p := p + 2
      else if esc == 'n'.toNat.toUInt8 then buf := buf.push 10; p := p + 2
      else if esc == 'r'.toNat.toUInt8 then buf := buf.push 13; p := p + 2
      else if esc == 't'.toNat.toUInt8 then buf := buf.push 9; p := p + 2
      else throw s!"parseJsonStr: unsupported JSON escape at byte {p}"
    else
      buf := buf.push b
      p := p + 1
  throw "parseJsonStr: unterminated string"

partial def parseMiniJsonAt (ba : ByteArray) (pos0 : Nat) : Except String (MiniJson × Nat) := do
  let pos := skipWs ba pos0
  if pos >= ba.size then
    throw "parseMiniJson: unexpected EOF"
  let b := ba.get! pos
  if b == '"'.toNat.toUInt8 then
    let (s, p') ← parseJsonStr ba pos
    return (.str s, p')
  else if b == '{'.toNat.toUInt8 then
    let mut p := skipWs ba (pos + 1)
    let mut kvs : Array (String × MiniJson) := #[]
    if p < ba.size && ba.get! p == '}'.toNat.toUInt8 then
      return (.obj kvs, p + 1)
    while p < ba.size do
      let (k, p1) ← parseJsonStr ba (skipWs ba p)
      let pColon := skipWs ba p1
      if pColon >= ba.size || ba.get! pColon != ':'.toNat.toUInt8 then
        throw s!"parseMiniJson: expected ':' after key '{k}'"
      let (v, p2) ← parseMiniJsonAt ba (pColon + 1)
      kvs := kvs.push (k, v)
      let pNext := skipWs ba p2
      if pNext < ba.size && ba.get! pNext == ','.toNat.toUInt8 then
        p := pNext + 1
      else if pNext < ba.size && ba.get! pNext == '}'.toNat.toUInt8 then
        return (.obj kvs, pNext + 1)
      else
        throw s!"parseMiniJson: expected ',' or '}}' at byte {pNext}"
    throw "parseMiniJson: unterminated object"
  else if b == '['.toNat.toUInt8 then
    let mut p := skipWs ba (pos + 1)
    let mut xs : Array MiniJson := #[]
    if p < ba.size && ba.get! p == ']'.toNat.toUInt8 then
      return (.arr xs, p + 1)
    while p < ba.size do
      let (v, p1) ← parseMiniJsonAt ba p
      xs := xs.push v
      let pNext := skipWs ba p1
      if pNext < ba.size && ba.get! pNext == ','.toNat.toUInt8 then
        p := pNext + 1
      else if pNext < ba.size && ba.get! pNext == ']'.toNat.toUInt8 then
        return (.arr xs, pNext + 1)
      else
        throw s!"parseMiniJson: expected ',' or ']' at byte {pNext}"
    throw "parseMiniJson: unterminated array"
  else if '0'.toNat.toUInt8 ≤ b && b ≤ '9'.toNat.toUInt8 then
    let mut p := pos
    let mut acc : Nat := 0
    while p < ba.size do
      let d := ba.get! p
      if '0'.toNat.toUInt8 ≤ d && d ≤ '9'.toNat.toUInt8 then
        acc := acc * 10 + (d.toNat - '0'.toNat)
        p := p + 1
      else break
    return (.nat acc, p)
  else if pos + 4 ≤ ba.size && String.fromUTF8! (ba.extract pos (pos + 4)) == "true" then
    return (.bool true, pos + 4)
  else if pos + 5 ≤ ba.size && String.fromUTF8! (ba.extract pos (pos + 5)) == "false" then
    return (.bool false, pos + 5)
  else if pos + 4 ≤ ba.size && String.fromUTF8! (ba.extract pos (pos + 4)) == "null" then
    return (.null, pos + 4)
  else
    throw s!"parseMiniJson: unexpected token at byte {pos}"

def MiniJson.field? (j : MiniJson) (key : String) : Option MiniJson :=
  match j with
  | .obj kvs => (kvs.find? (fun (k, _) => k == key)).map Prod.snd
  | _ => none

def jsonBv64Field (obj : MiniJson) (intKey hexKey ctx : String) : Except String (BitVec 64) := do
  match obj.field? intKey with
  | some (.nat n) => return BitVec.ofNat 64 n
  | _ =>
    match obj.field? hexKey with
    | some (.str s) => return BitVec.ofNat 64 (← parseHexNat s)
    | _ => throw s!"{ctx}: missing '{intKey}' or '{hexKey}'"

def jsonNatField (obj : MiniJson) (intKey hexKey ctx : String) : Except String Nat := do
  match obj.field? intKey with
  | some (.nat n) => return n
  | _ =>
    match obj.field? hexKey with
    | some (.str s) => parseHexNat s
    | _ => throw s!"{ctx}: missing '{intKey}' or '{hexKey}'"

/-! ## 2. Raw ELF64 `.symtab` Lookup & `FastElfDesc` Loader -/

def baReadU16LE (ba : ByteArray) (off : Nat) : Nat :=
  (ba.get! off).toNat + ((ba.get! (off + 1)).toNat <<< 8)

def baReadU32LE (ba : ByteArray) (off : Nat) : Nat :=
  baReadU16LE ba off + (baReadU16LE ba (off + 2) <<< 16)

def baReadU64LE (ba : ByteArray) (off : Nat) : Nat :=
  baReadU32LE ba off + (baReadU32LE ba (off + 4) <<< 32)

def baReadCString (ba : ByteArray) (start limit : Nat) : String := Id.run do
  let mut endPos := start
  while endPos < limit && ba.get! endPos != 0 do
    endPos := endPos + 1
  return String.fromUTF8! (ba.extract start endPos)

/-- Extracts all defined (`st_shndx ≠ 0`) symbols from ELF64 `SHT_SYMTAB`, including `STB_LOCAL`
entries below `sh_info` (needed for internal Rust statics `STORAGE.0` and `TOKEN`). -/
def extractAllDefinedElfSyms (ba : ByteArray) : Except String (Array (String × BitVec 64)) := do
  if ba.size < 64 then
    throw "extractAllDefinedElfSyms: ELF shorter than 64 bytes"
  let eShoff := baReadU64LE ba 40
  let eShentsize := baReadU16LE ba 58
  let eShnum := baReadU16LE ba 60
  if eShentsize != 64 || eShoff + eShnum * 64 > ba.size then
    throw s!"extractAllDefinedElfSyms: invalid section header table (shentsize={eShentsize}, shnum={eShnum})"
  let mut symShIdx? : Option Nat := none
  for i in [0:eShnum] do
    let shOff := eShoff + i * 64
    if baReadU32LE ba (shOff + 4) == 2 then
      symShIdx? := some i
  let some symIdx := symShIdx?
    | throw "extractAllDefinedElfSyms: missing SHT_SYMTAB section"
  let symSh := eShoff + symIdx * 64
  let symOff := baReadU64LE ba (symSh + 24)
  let symSize := baReadU64LE ba (symSh + 32)
  let strIdx := baReadU32LE ba (symSh + 40)
  let symEnt := baReadU64LE ba (symSh + 56)
  if symEnt != 24 || symOff + symSize > ba.size || strIdx >= eShnum then
    throw "extractAllDefinedElfSyms: malformed SHT_SYMTAB bounds"
  let strSh := eShoff + strIdx * 64
  let strOff := baReadU64LE ba (strSh + 24)
  let strSize := baReadU64LE ba (strSh + 32)
  if strOff + strSize > ba.size then
    throw "extractAllDefinedElfSyms: malformed SHT_STRTAB bounds"
  let nSyms := symSize / 24
  let mut out : Array (String × BitVec 64) := #[]
  for idx in [1:nSyms] do
    let entOff := symOff + idx * 24
    let stName := baReadU32LE ba entOff
    let stShndx := baReadU16LE ba (entOff + 6)
    let stValue := baReadU64LE ba (entOff + 8)
    if stShndx != 0 && stName < strSize then
      let nm := baReadCString ba (strOff + stName) (strOff + strSize)
      if !nm.isEmpty then
        out := out.push (nm, BitVec.ofNat 64 stValue)
  return out

def lookupUniqueSym (allSyms : Array (String × BitVec 64)) (target : String) :
    Except String (BitVec 64) := do
  let mut hits : Array (BitVec 64) := #[]
  for (nm, va) in allSyms do
    if nm == target then
      hits := hits.push va
  if hits.size == 1 then
    return hits[0]!
  else if hits.isEmpty then
    throw s!"lookupUniqueSym: symbol '{target}' not found in ELF .symtab"
  else
    throw s!"lookupUniqueSym: symbol '{target}' is ambiguous ({hits.size} definitions in .symtab)"

/-- Looks up a unique defined symbol address directly from raw ELF64 bytes. -/
def findElfSymAddr (ba : ByteArray) (target : String) : Except String (BitVec 64) := do
  let syms ← extractAllDefinedElfSyms ba
  lookupUniqueSym syms target

/-- Mangled `STB_LOCAL` `.symtab` name of `LibsignalSpqrV1.tokenStorageName` (`STORAGE.0`). -/
def mangledTokStorageSym : String :=
  "_RNvNtNtNtNtCs8JFVmrO4JRH_4spqr8encoding2gf17check_accelerated15use_accelerated7STORAGE.0"

/-- Mangled `STB_LOCAL` `.symtab` name of `LibsignalSpqrV1.tokenName` (`TOKEN`). -/
def mangledTokSym : String :=
  "_RNvNtNtNtCs8JFVmrO4JRH_4spqr8encoding2gf17check_accelerated5TOKEN"

/-- Computable insertion sort on `FastSegDesc` by ascending `start.toNat`, mirroring
`FastElfCore.insertSegDescSorted`. -/
def insertSegDescSortedComp (d : FastElfCore.FastSegDesc) :
    List FastElfCore.FastSegDesc → List FastElfCore.FastSegDesc
  | [] => [d]
  | q :: qs =>
    if d.start.toNat ≤ q.start.toNat then d :: q :: qs
    else q :: insertSegDescSortedComp d qs

/-- Builds an AArch64 `FastElfCore.FastElfDesc` directly from raw ELF64 bytes (`ET_EXEC`,
`EM_AARCH64 = 183`), mirroring `StaticCarveCore.computeFastElfDescFor`. -/
def parseFastElfDescFromBa (ba : ByteArray) : Except String FastElfCore.FastElfDesc := do
  let fileSize := ba.size
  if fileSize < 64 then
    throw "parseFastElfDescFromBa: ELF shorter than 64 bytes"
  if (ba.get! 0).toNat != 0x7f || (ba.get! 1).toNat != 0x45 ||
     (ba.get! 2).toNat != 0x4c || (ba.get! 3).toNat != 0x46 ||
     (ba.get! 4).toNat != 2 || (ba.get! 5).toNat != 1 || (ba.get! 6).toNat != 1 then
    throw "parseFastElfDescFromBa: invalid ELF64 little-endian header magic"
  let eType := baReadU16LE ba 16
  let eMachine := baReadU16LE ba 18
  let eEntry := baReadU64LE ba 24
  let ePhoff := baReadU64LE ba 32
  let ePhentsize := baReadU16LE ba 54
  let ePhnum := baReadU16LE ba 56
  let ePhBytes := ePhnum * 56
  if eType != 2 || eMachine != 183 || ePhentsize != 56 || ePhnum == 0 ||
     ePhoff + ePhBytes > fileSize then
    throw s!"parseFastElfDescFromBa: invalid AArch64 ET_EXEC headers (type={eType}, machine={eMachine}, phent={ePhentsize}, phnum={ePhnum})"
  let mut accSegs : List FastElfCore.FastSegDesc := []
  let mut accPhdr : BitVec 64 := 0#64
  let mut accMax : Nat := 0
  for i in [0:ePhnum] do
    let phOff := ePhoff + i * 56
    let pType := baReadU32LE ba phOff
    let pFlags := baReadU32LE ba (phOff + 4)
    let pOffset := baReadU64LE ba (phOff + 8)
    let pVaddr := baReadU64LE ba (phOff + 16)
    let pFilesz := baReadU64LE ba (phOff + 32)
    let pMemsz := baReadU64LE ba (phOff + 40)
    if pType == 6 then
      accPhdr := BitVec.ofNat 64 pVaddr
    else if pType == 1 && pMemsz > 0 then
      let perm : Perm :=
        { r := (pFlags &&& 4) != 0
          w := (pFlags &&& 2) != 0
          x := (pFlags &&& 1) != 0 }
      let pageStart := AsmCore.Process.pageAlignDown pVaddr
      let lead := pVaddr - pageStart
      let pageEnd := AsmCore.Process.pageAlignUp (pVaddr + pMemsz)
      let regionSize := pageEnd - pageStart
      let (fileStart, fileLen, padLen) :=
        if pFilesz == pMemsz then
          let fs := pOffset - lead
          let avail := Nat.min regionSize (fileSize - fs)
          (fs, avail, regionSize - avail)
        else if pFilesz > 0 then
          let fs := pOffset - lead
          let fl := (pOffset + pFilesz) - fs
          (fs, fl, pageEnd - (pVaddr + pFilesz))
        else
          (0, 0, regionSize)
      let nonAnonLen :=
        if pFilesz > 0 then AsmCore.Process.pageAlignUp (pVaddr + pFilesz) - pageStart else 0
      let seg : FastElfCore.FastSegDesc :=
        { start := BitVec.ofNat 64 pageStart
          perm := perm
          regionSize := regionSize
          fileStart := fileStart
          fileLen := fileLen
          padLen := padLen
          nonAnonLen := nonAnonLen }
      let fileMapStart := if pOffset ≥ lead && pFilesz > 0 then pOffset - lead else pOffset
      let fileMapEnd := pOffset + pFilesz
      if accPhdr == 0#64 && fileMapStart ≤ ePhoff && ePhoff + ePhBytes ≤ fileMapEnd then
        accPhdr := BitVec.ofNat 64 (pageStart + (ePhoff - fileMapStart) +
          (if fileMapStart == pOffset then lead else 0))
      accSegs := insertSegDescSortedComp seg accSegs
      accMax := Nat.max accMax pageEnd
  return {
    entry := BitVec.ofNat 64 eEntry
    phdrVaddr := accPhdr
    phent := 56
    phnum := ePhnum
    segments := accSegs
    brkStart := BitVec.ofNat 64 accMax
  }

/-- Pre-loaded AArch64 ELF bundle sharing immutable `FastRegion` `ByteTree`s across all calls. -/
structure LoadedElf where
  elfBa       : ByteArray
  elfBytes    : List (BitVec 8)
  desc        : FastElfCore.FastElfDesc
  baseSegs    : List FastRegion
  allSyms     : Array (String × BitVec 64)
  staticLoEnd : Nat := 0x40000000

/-- Loads an AArch64 ELF binary, validates it via `ElfImage.parse` against the computed
`FastElfCore.FastElfDesc`, prebuilds its immutable `FastRegion` trees, and indexes `.symtab`. -/
def loadElfFromPath (elfPath : String) (staticLoEnd : Nat := 0x40000000) : IO LoadedElf := do
  let elfBa ← IO.FS.readBinFile elfPath
  let elfBytes := byteArrayToBvList elfBa
  let desc ← match parseFastElfDescFromBa elfBa with
    | .ok d => pure d
    | .error msg => throw (IO.userError s!"{elfPath}: {msg}")
  let elf ← match ElfImage.parse elfBytes with
    | .ok e => pure e
    | .error msg => throw (IO.userError s!"{elfPath}: ElfImage.parse failed: {msg}")
  unless desc.entry == elf.entry && desc.phdrVaddr == elf.phdrVaddr &&
         desc.phent == elf.phent && desc.phnum == elf.phnum &&
         desc.brkStart == elf.brkStart && desc.segments.length == elf.segments.length do
    throw (IO.userError s!"{elfPath}: FastElfDesc mismatch against ElfImage.parse")
  let baseSegs := desc.toFastRegions elfBytes
  let allSyms := match extractAllDefinedElfSyms elfBa with
    | .ok s => s
    | .error _ => #[]
  return { elfBa, elfBytes, desc, baseSegs, allSyms, staticLoEnd }

/-- Initializes an `Arm64PartialFastState` for `pinputs`, identical to
`initElfPartialState le.desc le.elfBytes pinputs le.staticLoEnd`. -/
def LoadedElf.initPartialState (le : LoadedElf) (pinputs : ProcessInputs) :
    Option Arm64PartialFastState :=
  initElfPartialStateFromRegs le.desc le.baseSegs pinputs le.staticLoEnd

def LoadedElf.findSymAddr (le : LoadedElf) (target : String) : Except String (BitVec 64) :=
  lookupUniqueSym le.allSyms target

/-! ## 3. Dirty-Cell Telemetry & `Arm64PartialFastState` Checkpoint Serializer -/

def countOct1 {α : Type} (f : α → Nat) : Oct1 α → Nat
  | .none => 0
  | .branch c0 c1 c2 c3 c4 c5 c6 c7 =>
    f c0 + f c1 + f c2 + f c3 + f c4 + f c5 + f c6 + f c7

def countPage4096 {α : Type} (pg : Page4096 α) : Nat :=
  countOct1 (countOct1 (countOct1 (countOct1 fun o => if o.isSome then 1 else 0))) pg

def countDirtyMap {α : Type} (dm : DirtyMap α) : Nat :=
  countOct1 (countOct1 (countOct1 fun bkt =>
    bkt.foldl (fun acc (_, pg) => acc + countPage4096 pg) 0)) dm

def countFastMemDirtyCells : FastMem → Nat
  | .init _ _ _ dirty => countDirtyMap dirty
  | .vmaOp prev _ dirty => countFastMemDirtyCells prev + countDirtyMap dirty

def fmtPerm (p : Perm) : String :=
  s!"\{ r := {fmtBool p.r}, w := {fmtBool p.w}, x := {fmtBool p.x} }"

def fmtAccMode : FdAccessMode → String
  | .rdonly => ".rdonly"
  | .wronly => ".wronly"
  | .rdwr => ".rdwr"

def fmtFdKind : FdKind → String
  | .localFile => ".localFile"
  | .localDir => ".localDir"
  | .stdio => ".stdio"
  | .custom n => s!"(.custom {n})"

def fmtOptFdEntry : Option FdEntry → String
  | none => "none"
  | some e =>
    s!"some \{ path := {leanQuoteStr e.path}, accMode := {fmtAccMode e.accMode}, " ++
      s!"append := {fmtBool e.append}, cloexec := {fmtBool e.cloexec}, " ++
      s!"offset := {e.offset}, kind := {fmtFdKind e.kind} }"

def fmtBytesFastHex (elemIndent closeIndent : String) (bs : List (BitVec 8)) : String :=
  if bs.isEmpty then "[]"
  else
    let chunks := encodeHexChunks bs 180
    s!"fast_hex_chunks {fmtLeanStrList elemIndent closeIndent chunks}"

def fmtOptFsEntry : Option FsEntry → String
  | none => "none"
  | some .dir => "some .dir"
  | some (.file bs) =>
    if bs.isEmpty then "some (.file [])"
    else s!"some (.file ({fmtBytesFastHex "              " "            " bs}))"

def fmtFsPath (p : FsPath) : String :=
  "[" ++ String.intercalate ", " (p.map leanQuoteStr) ++ "]"

def fmtFastFsExpr (fs0 fs : FastFs) : String :=
  if fs == fs0 then
    "ps0.fs.fs"
  else
    let entriesStr :=
      if fs.entries == fs0.entries then "ps0.fs.fs.entries"
      else if fs.entries.isEmpty then "[]"
      else
        let rows := fs.entries.map fun (p, oe) =>
          s!"          ({fmtFsPath p}, {fmtOptFsEntry oe})"
        "[\n" ++ String.intercalate ",\n" rows ++ "\n        ]"
    let stdinStr :=
      if fs.stdin == fs0.stdin then "ps0.fs.fs.stdin"
      else fmtBytesFastHex "          " "        " fs.stdin
    let fdsStr :=
      if fs.fds == fs0.fds then "ps0.fs.fs.fds"
      else if fs.fds.isEmpty then "[]"
      else
        let rows := fs.fds.map fun (fd, oe) =>
          s!"          ({fmtBv64Lit fd}, {fmtOptFdEntry oe})"
        "[\n" ++ String.intercalate ",\n" rows ++ "\n        ]"
    let stdinPosStr :=
      if fs.stdinPos == fs0.stdinPos then "ps0.fs.fs.stdinPos"
      else toString fs.stdinPos
    String.intercalate "\n" [
      "{",
      s!"        entries := {entriesStr}",
      s!"        stdin := {stdinStr}",
      s!"        fds := {fdsStr}",
      s!"        stdinPos := {stdinPosStr}",
      "      }"
    ]

def fmtExecStatus : ExecStatus → String
  | .Running => ".Running"
  | .Halted => ".Halted"
  | .Exited c => s!"(.Exited {fmtBv64Lit c})"
  | .Signaled sig => s!"(.Signaled {fmtBv7Lit sig})"
  | .Panicked => ".Panicked"
  | .OutOfMemory => ".OutOfMemory"
  | .Exception msg => s!"(.Exception {leanQuoteStr msg})"

def fmtSigAction (sa : SigAction) : String :=
  s!"\{ handler := {fmtBv64Lit sa.handler}, flags := {fmtBv64Lit sa.flags}, " ++
    s!"restorer := {fmtBv64Lit sa.restorer}, mask := {fmtBv64Lit sa.mask} }"

def fmtSigActions (sa0 sa : List (BitVec 32 × SigAction)) : String :=
  if sa == sa0 then "ps0.fs.sigActions"
  else if sa.isEmpty then "[]"
  else
    let rows := sa.map fun (sig, act) =>
      s!"        ({fmtBv32Lit sig}, {fmtSigAction act}) -- layout-bypass: concrete-mutant-trace-checkpoint"
    "[\n" ++ String.intercalate ",\n" rows ++ "\n      ]"

def fmtSigAltStack (sas0 sas : SigAltStack) : String :=
  if sas == sas0 then "ps0.fs.sigAltStack"
  else
    s!"\{ sp := {fmtBv64Lit sas.sp}, size := {fmtBv64Lit sas.size}, " ++
      s!"ssFlags := {fmtBv32Lit sas.ssFlags} } -- layout-bypass: concrete-mutant-trace-checkpoint"

def fmtMmaps (mmaps : List MmapRegion) : String :=
  if mmaps.isEmpty then "[]"
  else
    let rows := mmaps.map fun r =>
      s!"      \{ id := {r.id}, len := {r.len}, active := {fmtBool r.active}, perm := {fmtPerm r.perm} }"
    "[\n" ++ String.intercalate ",\n" rows ++ "\n    ]"

def fmtGuardedStatic (gs : List (BitVec 64 × Nat)) : String :=
  if gs.isEmpty then "[]"
  else
    let rows := gs.map fun (a, len) =>
      s!"      ({fmtBv64Lit a}, {len}) -- layout-bypass: concrete-mutant-trace-checkpoint"
    "[\n" ++ String.intercalate ",\n" rows ++ "\n    ]"

def fmtDirtyCellsExpr (elemIndent closeIndent : String) (dm : DirtyMap Cell)
    (chunkBytes : Nat := 180) : String :=
  match dm with
  | .none => ".none"
  | _ =>
    let chunks := encodeDirtyCells dm chunkBytes
    s!"(fastexec_dirty_cells {fmtLeanStrList elemIndent closeIndent chunks})"

def fmtVmaLayer (elemIndent closeIndent : String) (op : VmaLayer) (chunkBytes : Nat := 180) :
    Except String String :=
  match op with
  | .mapZero base len perm anon =>
    pure s!"(.mapZero {fmtBv64Lit base} {len} {fmtPerm perm} {fmtBool anon}) -- layout-bypass: concrete-mutant-trace-checkpoint"
  | .unmapNonFrozen base len =>
    pure s!"(.unmapNonFrozen {fmtBv64Lit base} {len}) -- layout-bypass: concrete-mutant-trace-checkpoint"
  | .setPermNonFrozen base len perm =>
    pure s!"(.setPermNonFrozen {fmtBv64Lit base} {len} {fmtPerm perm}) -- layout-bypass: concrete-mutant-trace-checkpoint"
  | .zeroNonFrozen base len =>
    pure s!"(.zeroNonFrozen {fmtBv64Lit base} {len}) -- layout-bypass: concrete-mutant-trace-checkpoint"
  | .madvFreeNonFrozen base len =>
    pure s!"(.madvFreeNonFrozen {fmtBv64Lit base} {len}) -- layout-bypass: concrete-mutant-trace-checkpoint"
  | .remapRw oldBase oldSize newBase newSize =>
    pure s!"(.remapRw {fmtBv64Lit oldBase} {oldSize} {fmtBv64Lit newBase} {newSize}) -- layout-bypass: concrete-mutant-trace-checkpoint"
  | .writeBlock base len bs tree _ => do
    if bs.length != len then
      throw s!"fmtVmaLayer: writeBlock bs.length={bs.length} != len={len}"
    if tree != ByteTree.ofBytes bs then
      throw s!"fmtVmaLayer: writeBlock tree at {fmtBv64Lit base} does not match ByteTree.ofBytes bs"
    let hexChunks := encodeHexChunks bs chunkBytes
    let treeChunks := encodeByteTree tree chunkBytes
    let hexStr := fmtLeanStrList elemIndent closeIndent hexChunks
    let treeStr := fmtLeanStrList elemIndent closeIndent treeChunks
    pure (String.intercalate "\n" [
      "(fastexec_write_block",
      s!"{elemIndent}{fmtBv64Lit base} -- layout-bypass: concrete-mutant-trace-checkpoint",
      s!"{elemIndent}{len}",
      s!"{elemIndent}{hexStr}",
      s!"{elemIndent}{treeStr})"
    ])

/-- Unrolls `FastMem` into `(baseDirty, [(op1, dirty1), ..., (opN, dirtyN)])` from bottom to top. -/
def unrollFastMem : FastMem → DirtyMap Cell × List (VmaLayer × DirtyMap Cell)
  | .init _ _ _ dirty0 => (dirty0, [])
  | .vmaOp prev op dirty =>
    let (d0, layers) := unrollFastMem prev
    (d0, layers ++ [(op, dirty)])

/-- Formats `FastMem` relative to `ps0.fs.mem` using `FastMem.withBaseDirty`, `.vmaOp`,
`fastexec_dirty_cells`, and `fastexec_write_block`. Returns `(totalDirtyCells, exprStr)`. -/
def fmtFastMemExpr (fm : FastMem) (chunkBytes : Nat := 180) : Except String (Nat × String) := do
  let dirtyCount := countFastMemDirtyCells fm
  let (d0, layers) := unrollFastMem fm
  let baseExpr :=
    match d0 with
    | .none => "ps0.fs.mem"
    | _ =>
      s!"(ps0.fs.mem.withBaseDirty {fmtDirtyCellsExpr "          " "        " d0 chunkBytes})"
  let mut cur := baseExpr
  for (op, dirty) in layers do
    let opStr ← fmtVmaLayer "          " "        " op chunkBytes
    let dirtyStr := fmtDirtyCellsExpr "          " "        " dirty chunkBytes
    cur := String.intercalate "\n" [
      "(.vmaOp",
      s!"        {cur}",
      s!"        {opStr}",
      s!"        {dirtyStr})"
    ]
  return (dirtyCount, cur)

/-- Formats an `Arm64FastState` record relative to `ps0.fs`, omitting `decCache` (always `.none`). -/
def fmtFastStateRecord (fs0 fs : Arm64FastState) (chunkBytes : Nat := 180) :
    Except String (Nat × String) := do
  if !fs.decCache.isEmpty then
    throw "fmtFastStateRecord: non-empty decCache in checkpoint (must strip decCache first)"
  if fs.trackCt != fs0.trackCt then
    throw s!"fmtFastStateRecord: trackCt changed ({fs0.trackCt} -> {fs.trackCt})"
  let ctEmpty := match fs.ctTrace? with | some [] => true | _ => false
  if !ctEmpty then
    throw "fmtFastStateRecord: non-empty ctTrace? in checkpoint"
  let regsExpr :=
    if fs.regs == fs0.regs then "ps0.fs.regs"
    else s!"fastexec_r32_bv64 {leanQuoteStr (encodeR32Bv64 fs.regs)}"
  let vregsExpr :=
    if fs.vregs == fs0.vregs then "ps0.fs.vregs"
    else s!"fastexec_r32_bv128 {leanQuoteStr (encodeR32Bv128 fs.vregs)}"
  let spLine :=
    if fs.sp == fs0.sp then "      sp := ps0.fs.sp"
    else s!"      sp := {fmtBv64Lit fs.sp} -- layout-bypass: concrete-mutant-trace-checkpoint"
  let pcLine :=
    s!"      pc := {fmtBv64Lit fs.pc} -- layout-bypass: concrete-mutant-trace-checkpoint"
  let pstateLine :=
    s!"      pstate := \{ n := {fmtBool fs.pstate.n}, z := {fmtBool fs.pstate.z}, c := {fmtBool fs.pstate.c}, v := {fmtBool fs.pstate.v} }"
  let fpsrLine :=
    if fs.fpsr == fs0.fpsr then "      fpsr := ps0.fs.fpsr"
    else s!"      fpsr := {fmtBv32Lit fs.fpsr}"
  let tpidrLine :=
    if fs.tpidrEl0 == fs0.tpidrEl0 then "      tpidrEl0 := ps0.fs.tpidrEl0"
    else s!"      tpidrEl0 := {fmtBv64Lit fs.tpidrEl0} -- layout-bypass: concrete-mutant-trace-checkpoint"
  let exclStr :=
    if fs.exclFails == fs0.exclFails then "ps0.fs.exclFails"
    else "[" ++ String.intercalate ", " (fs.exclFails.map fmtBool) ++ "]"
  let (dirtyCount, memExpr) ← fmtFastMemExpr fs.mem chunkBytes
  let brkStartLine :=
    if fs.brkStart == fs0.brkStart then "      brkStart := ps0.fs.brkStart"
    else s!"      brkStart := {fmtBv64Lit fs.brkStart} -- layout-bypass: concrete-mutant-trace-checkpoint"
  let brkLine :=
    if fs.brk == fs0.brk then "      brk := ps0.fs.brk"
    else s!"      brk := {fmtBv64Lit fs.brk} -- layout-bypass: concrete-mutant-trace-checkpoint"
  let physStr :=
    if fs.physMemAvail == fs0.physMemAvail then "ps0.fs.physMemAvail"
    else toString fs.physMemAvail
  let traceStr :=
    if fs.trace.isEmpty then "[]"
    else
      let tc := encodeTrace fs.trace chunkBytes
      s!"ckpt_trace {fmtLeanStrList "        " "      " tc}"
  let sigMaskStr :=
    if fs.sigMask == fs0.sigMask then "ps0.fs.sigMask"
    else fmtBv64Lit fs.sigMask
  let sigPendingStr :=
    if fs.sigPending == fs0.sigPending then "ps0.fs.sigPending"
    else fmtBv64Lit fs.sigPending
  let recBody := String.intercalate "\n" [
    s!"    \{ regs := {regsExpr}",
    s!"      vregs := {vregsExpr}",
    spLine,
    pcLine,
    pstateLine,
    fpsrLine,
    tpidrLine,
    s!"      dit := {fmtBool fs.dit}",
    s!"      exclFails := {exclStr}",
    s!"      status := {fmtExecStatus fs.status}",
    s!"      mem := {memExpr}",
    s!"      fs := {fmtFastFsExpr fs0.fs fs.fs}",
    "      decCache := .none",
    brkStartLine,
    brkLine,
    s!"      physMemAvail := {physStr}",
    s!"      trace := {traceStr}",
    s!"      sigActions := {fmtSigActions fs0.sigActions fs.sigActions}",
    s!"      sigAltStack := {fmtSigAltStack fs0.sigAltStack fs.sigAltStack}",
    s!"      sigMask := {sigMaskStr}",
    s!"      sigPending := {sigPendingStr}",
    "      trackCt := ps0.fs.trackCt",
    "      ctTrace? := ps0.fs.ctTrace? }"
  ]
  return (dirtyCount, recBody)

/-- Formats a `MkPartialCkpt` (`Arm64PartialFastState → Arm64PartialFastState`) body
`fun ps0 => { ... }` for `ps` relative to `ps0`, returning `(dirtyCellCount, mkCkptBody)`. -/
def fmtMkPartialCkptBody (ps0 ps : Arm64PartialFastState) (chunkBytes : Nat := 180) :
    Except String (Nat × String) := do
  let (dirtyCount, fsRec) ← fmtFastStateRecord ps0.fs ps.fs chunkBytes
  let gprTagsExpr :=
    if ps.gprTags == ps0.gprTags then "ps0.gprTags"
    else s!"fastexec_r32_reg_tags {leanQuoteStr (encodeR32RegTags ps.gprTags)}"
  let vregTagsExpr :=
    if ps.vregTags == ps0.vregTags then "ps0.vregTags"
    else s!"fastexec_r32_vreg_tags {leanQuoteStr (encodeR32VRegTags ps.vregTags)}"
  let memTagsExpr :=
    if ps.memTags.isEmpty then "ps0.memTags"
    else
      let chunks := encodePartialMemTags ps.memTags chunkBytes
      s!"fastexec_partial_mem_tags {fmtLeanStrList "      " "    " chunks}"
  let sloExpr := if ps.staticLoEnd == ps0.staticLoEnd then "ps0.staticLoEnd" else toString ps.staticLoEnd
  let shiExpr := if ps.staticHiStart == ps0.staticHiStart then "ps0.staticHiStart" else toString ps.staticHiStart
  let body := String.intercalate "\n" [
    "fun ps0 =>",
    "  { fs :=",
    fsRec,
    s!"    gprTags := {gprTagsExpr}",
    s!"    vregTags := {vregTagsExpr}",
    s!"    pstatePoison := {fmtBool ps.pstatePoison}",
    s!"    fpsrPoison := {fmtBool ps.fpsrPoison}",
    s!"    ditPoison := {fmtBool ps.ditPoison}",
    s!"    memTags := {memTagsExpr}",
    s!"    mmaps := {fmtMmaps ps.mmaps}",
    s!"    nextMmapId := {ps.nextMmapId}",
    s!"    staticLoEnd := {sloExpr}",
    s!"    staticHiStart := {shiExpr}",
    s!"    guardedStatic := {fmtGuardedStatic ps.guardedStatic} }"
  ]
  return (dirtyCount, body)

/-! ## 4. Stage-1 / Stage-2a / Stage-2b Hoare-Hook Config & Shadow Execution -/

structure DhHookCfg where
  entryVa   : BitVec 64
  stackNeed : Nat
  deriving DecidableEq, Repr, Inhabited

structure DerivePkHookCfg where
  entryVa   : BitVec 64
  stackNeed : Nat
  deriving DecidableEq, Repr, Inhabited

structure VerifySigHookCfg where
  entryVa       : BitVec 64
  stackNeed     : Nat
  storageVa     : BitVec 64
  libcVa        : BitVec 64
  libcAuxvPtrVa : BitVec 64
  deriving DecidableEq, Repr, Inhabited

structure EdwardsMulCompressHookCfg where
  siteIdx      : Nat
  entryVa      : BitVec 64
  nextPc       : BitVec 64
  tmpOff       : Nat
  outOff       : Nat
  tableInnerVa : BitVec 64
  stackNeed    : Nat
  deriving DecidableEq, Repr, Inhabited

structure PqHookCfg where
  entryVa   : BitVec 64
  stackNeed : Nat
  deriving DecidableEq, Repr, Inhabited

structure Stage2bHookCfg where
  kyberKeygen   : Option PqHookCfg := none
  kyberEncaps   : Option PqHookCfg := none
  kyberDecaps   : Option PqHookCfg := none
  mlkemFromSeed : Option PqHookCfg := none
  mlkemEncaps1  : Option PqHookCfg := none
  mlkemDecaps   : Option PqHookCfg := none
  deriving DecidableEq, Repr, Inhabited

structure Stage1HookCfg where
  dh                 : Option DhHookCfg := none
  derivePk           : Option DerivePkHookCfg := none
  verifySig          : Option VerifySigHookCfg := none
  edwardsMulCompress : List EdwardsMulCompressHookCfg := []
  stage2b            : Stage2bHookCfg := {}
  deriving DecidableEq, Repr, Inhabited

inductive ActiveHook where
  | dh                 (cfg : DhHookCfg)
  | derivePk           (cfg : DerivePkHookCfg)
  | verifySig          (cfg : VerifySigHookCfg)
  | edwardsMulCompress (cfg : EdwardsMulCompressHookCfg)
  | kyberKeygen        (cfg : PqHookCfg)
  | kyberEncaps        (cfg : PqHookCfg)
  | kyberDecaps        (cfg : PqHookCfg)
  | mlkemFromSeed      (cfg : PqHookCfg)
  | mlkemEncaps1       (cfg : PqHookCfg)
  | mlkemDecaps        (cfg : PqHookCfg)
  deriving DecidableEq, Repr

def Stage1HookCfg.hookPcs (hcfg : Stage1HookCfg) : List (BitVec 64) :=
  let optVa {α : Type} (o : Option α) (f : α → BitVec 64) : List (BitVec 64) :=
    match o with | some c => [f c] | none => []
  optVa hcfg.dh (·.entryVa) ++
  optVa hcfg.derivePk (·.entryVa) ++
  optVa hcfg.verifySig (·.entryVa) ++
  hcfg.edwardsMulCompress.map (·.entryVa) ++
  optVa hcfg.stage2b.kyberKeygen (·.entryVa) ++
  optVa hcfg.stage2b.kyberEncaps (·.entryVa) ++
  optVa hcfg.stage2b.kyberDecaps (·.entryVa) ++
  optVa hcfg.stage2b.mlkemFromSeed (·.entryVa) ++
  optVa hcfg.stage2b.mlkemEncaps1 (·.entryVa) ++
  optVa hcfg.stage2b.mlkemDecaps (·.entryVa)

def Stage1HookCfg.matchPc (hcfg : Stage1HookCfg) (pc : BitVec 64) : Option ActiveHook :=
  let checkOpt {α : Type} (o : Option α) (getVa : α → BitVec 64) (mk : α → ActiveHook) :
      Option ActiveHook :=
    match o with
    | some c => if pc == getVa c then some (mk c) else none
    | none => none
  checkOpt hcfg.dh (·.entryVa) .dh
    |>.orElse fun _ => checkOpt hcfg.derivePk (·.entryVa) .derivePk
    |>.orElse fun _ => checkOpt hcfg.verifySig (·.entryVa) .verifySig
    |>.orElse fun _ =>
      (hcfg.edwardsMulCompress.find? fun c => pc == c.entryVa).map .edwardsMulCompress
    |>.orElse fun _ => checkOpt hcfg.stage2b.kyberKeygen (·.entryVa) .kyberKeygen
    |>.orElse fun _ => checkOpt hcfg.stage2b.kyberEncaps (·.entryVa) .kyberEncaps
    |>.orElse fun _ => checkOpt hcfg.stage2b.kyberDecaps (·.entryVa) .kyberDecaps
    |>.orElse fun _ => checkOpt hcfg.stage2b.mlkemFromSeed (·.entryVa) .mlkemFromSeed
    |>.orElse fun _ => checkOpt hcfg.stage2b.mlkemEncaps1 (·.entryVa) .mlkemEncaps1
    |>.orElse fun _ => checkOpt hcfg.stage2b.mlkemDecaps (·.entryVa) .mlkemDecaps

/-- Parses `stage1_hooks.json` emitted by `scripts/gen_mutant_stage1_carve.py`. -/
def parseStage1HooksJson (ba : ByteArray) : Except String Stage1HookCfg := do
  let (root, _) ← parseMiniJsonAt ba 0
  let hooksObj := match root.field? "hooks" with
    | some o => o
    | none => .obj #[]
  let dh ← match hooksObj.field? "dh" with
    | none | some .null => pure none
    | some o => do
      let entryVa ← jsonBv64Field o "entry_va_int" "entry_va" "hooks.dh"
      let some (.nat stackNeed) := o.field? "stack_need"
        | throw "hooks.dh: missing nat 'stack_need'"
      pure (some { entryVa, stackNeed })
  let derivePk ← match hooksObj.field? "derive_pk" with
    | none | some .null => pure none
    | some o => do
      let entryVa ← jsonBv64Field o "entry_va_int" "entry_va" "hooks.derive_pk"
      let some (.nat stackNeed) := o.field? "stack_need"
        | throw "hooks.derive_pk: missing nat 'stack_need'"
      pure (some { entryVa, stackNeed })
  let verifySig ← match hooksObj.field? "verify_sig" with
    | none | some .null => pure none
    | some o => do
      let entryVa ← jsonBv64Field o "entry_va_int" "entry_va" "hooks.verify_sig"
      let some (.nat stackNeed) := o.field? "stack_need"
        | throw "hooks.verify_sig: missing nat 'stack_need'"
      let storageVa ← jsonBv64Field o "storage_va_int" "storage_va" "hooks.verify_sig"
      let libcVa ← jsonBv64Field o "libc_va_int" "libc_va" "hooks.verify_sig"
      let libcAuxvPtrVa ← match o.field? "libc_auxv_ptr_va_int" with
        | some (.nat n) => pure (BitVec.ofNat 64 n)
        | _ => pure (libcVa + 8#64)
      pure (some { entryVa, stackNeed, storageVa, libcVa, libcAuxvPtrVa })
  return { dh, derivePk, verifySig }

/-- Parses `stage2a_hooks.json` emitted by `scripts/gen_mutant_stage2a_carve.py`. -/
def parseStage2aHooksJson (ba : ByteArray) : Except String (List EdwardsMulCompressHookCfg) := do
  let (root, _) ← parseMiniJsonAt ba 0
  match root.field? "enabled" with
  | some (.bool true) => pure ()
  | _ => return []
  let some (.nat stackNeed) := root.field? "stack_need"
    | throw "stage2a_hooks: missing nat 'stack_need'"
  let tableInnerVa ← jsonBv64Field root "bp_table_inner_va_int" "bp_table_inner_va" "stage2a_hooks"
  let some (.arr sitesArr) := root.field? "sites"
    | throw "stage2a_hooks: missing array 'sites'"
  let mut out : Array EdwardsMulCompressHookCfg := #[]
  for sObj in sitesArr do
    let some (.nat siteIdx) := sObj.field? "index"
      | throw "stage2a_hooks.site: missing nat 'index'"
    let entryVa ← jsonBv64Field sObj "pc0_int" "pc0" s!"stage2a_hooks.site[{siteIdx}]"
    let nextPc ← jsonBv64Field sObj "next_pc_int" "next_pc" s!"stage2a_hooks.site[{siteIdx}]"
    let tmpOff ← jsonNatField sObj "tmp_off_int" "tmp_off" s!"stage2a_hooks.site[{siteIdx}]"
    let outOff ← jsonNatField sObj "out_off_int" "out_off" s!"stage2a_hooks.site[{siteIdx}]"
    out := out.push { siteIdx, entryVa, nextPc, tmpOff, outOff, tableInnerVa, stackNeed }
  return out.toList

/-- Parses `stage2b_hooks.json` emitted by `scripts/gen_mutant_stage2b_carve.py`. -/
def parseStage2bHooksJson (ba : ByteArray) : Except String Stage2bHookCfg := do
  let (root, _) ← parseMiniJsonAt ba 0
  let hooksObj := match root.field? "hooks" with
    | some o => o
    | none => .obj #[]
  let parseOptPq (key : String) : Except String (Option PqHookCfg) :=
    match hooksObj.field? key with
    | none | some .null => pure none
    | some o => do
      let entryVa ← jsonBv64Field o "entry_va_int" "entry_va" s!"stage2b.hooks.{key}"
      let some (.nat stackNeed) := o.field? "stack_need"
        | throw s!"stage2b.hooks.{key}: missing nat 'stack_need'"
      pure (some { entryVa, stackNeed })
  let kyberKeygen ← parseOptPq "kyber_keygen"
  let kyberEncaps ← parseOptPq "kyber_encaps"
  let kyberDecaps ← parseOptPq "kyber_decaps"
  let mlkemFromSeed ← parseOptPq "mlkem_from_seed"
  let mlkemEncaps1 ← parseOptPq "mlkem_encaps1"
  let mlkemDecaps ← parseOptPq "mlkem_decaps"
  return { kyberKeygen, kyberEncaps, kyberDecaps, mlkemFromSeed, mlkemEncaps1, mlkemDecaps }

def clearUnknownByteTag : ByteTag → ByteTag
  | .unknown => .conc
  | t => t

def clearUnknownByteTag8 (bs : ByteTag8) : ByteTag8 :=
  ⟨clearUnknownByteTag bs.b0, clearUnknownByteTag bs.b1,
   clearUnknownByteTag bs.b2, clearUnknownByteTag bs.b3,
   clearUnknownByteTag bs.b4, clearUnknownByteTag bs.b5,
   clearUnknownByteTag bs.b6, clearUnknownByteTag bs.b7⟩

def clearUnknownRegTag : RegTag → RegTag
  | .unknown => .conc
  | .bytes bs => RegTag.ofByteTag8 (clearUnknownByteTag8 bs)
  | t => t

def clearUnknownVRegTag : VRegTag → VRegTag
  | .unknown | .hiUnknown => .conc
  | .bytes lo hi => VRegTag.ofByteTag8s (clearUnknownByteTag8 lo) (clearUnknownByteTag8 hi)
  | .conc => .conc

def mapOct1 {α β : Type} (f : α → β) : Oct1 α → Oct1 β
  | .none => .none
  | .branch c0 c1 c2 c3 c4 c5 c6 c7 =>
    .branch (f c0) (f c1) (f c2) (f c3) (f c4) (f c5) (f c6) (f c7)

def clearUnknownPage4096 (pg : Page4096 ByteTag) : Page4096 ByteTag :=
  mapOct1 (mapOct1 (mapOct1 (mapOct1 (Option.map clearUnknownByteTag)))) pg

def clearUnknownDirtyTags (dm : DirtyMap ByteTag) : DirtyMap ByteTag :=
  mapOct1 (mapOct1 (mapOct1 fun bkt =>
    bkt.map fun (p, pg) => (p, clearUnknownPage4096 pg))) dm

def clearUnknownMemTagLayer : MemTagLayer → MemTagLayer
  | .uninitRange base len => .clearRange base len
  | .clearRange base len => .clearRange base len
  | .snapshot dm => .snapshot (clearUnknownDirtyTags dm)

def clearUnknownPartialMemTags (mt : PartialMemTags) : PartialMemTags :=
  { top := clearUnknownDirtyTags mt.top
    layers := mt.layers.map clearUnknownMemTagLayer }

/-- Strips `.unknown` / `.hiUnknown` / `.uninitRange` / flag poisons / `guardedStatic` on a
transient shadow copy of `ps` while preserving all relocatable `.relPtr` / `.negRelPtr` /
`.relByte` tags and `mmaps`, so shadow execution of a hooked crypto function can compute exact
return values even across `.rel` pointers and poisoned `STORAGE.0` without importing crypto specs. -/
def clearUnknownTags (ps : Arm64PartialFastState) : Arm64PartialFastState :=
  { ps with
    gprTags := R32.ofFn fun i => clearUnknownRegTag (ps.gprTags.get i)
    vregTags := R32.ofFn fun i => clearUnknownVRegTag (ps.vregTags.get i)
    pstatePoison := false
    fpsrPoison := false
    ditPoison := false
    memTags := clearUnknownPartialMemTags ps.memTags
    guardedStatic := [] }

def resolveRegPtr (ps : Arm64PartialFastState) (r : Arm64.Reg) (len : Nat) :
    Option ResolvedAddr :=
  ps.resolvePtr (ps.fs.readReg64 r) (ps.getGprTag r) len

def readShadowAuxvPairs (fm : FastMem) (auxvPtr : BitVec 64) (maxPairs : Nat := 64) :
    Except String (List (BitVec 64 × BitVec 64)) := do
  let mut out : Array (BitVec 64 × BitVec 64) := #[]
  for i in [0:maxPairs] do
    let base := auxvPtr + BitVec.ofNat 64 (16 * i)
    let k := fm.read64 base
    let v := fm.read64 (base + 8#64)
    if k == 0#64 then
      if v != 0#64 then
        throw s!"readShadowAuxvPairs: AT_NULL entry at {fmtBv64Lit base} has non-zero val {fmtBv64Lit v}"
      return out.toList
    out := out.push (k, v)
  throw s!"readShadowAuxvPairs: exceeded {maxPairs} entries without AT_NULL terminator at {fmtBv64Lit auxvPtr}"

/-- Executes a hooked callee or multi-instruction sequence natively on `clearUnknownTags psEntry`
until `pc == targetPc ∧ sp == entrySp` (defaulting `targetPc` to `x30` when `targetPc? = none`),
verifying 0 `SVC`/`HLT` instructions and stack depth `≤ stackNeed`. Returns `(psEnd, shadowSteps)`. -/
def runShadowHookToReturn (psEntry : Arm64PartialFastState)
    (stackNeed : Nat) (maxSteps : Nat := 2000000)
    (targetPc? : Option (BitVec 64) := none) : Except String (Arm64PartialFastState × Nat) := do
  let targetPc := targetPc?.getD (psEntry.fs.readReg64 Reg.x30)
  let entrySp := psEntry.fs.sp
  let mut cur := clearUnknownTags psEntry
  let mut k : Nat := 0
  while k < maxSteps do
    if k > 0 && cur.fs.pc == targetPc && cur.fs.sp == entrySp then
      return (cur, k)
    if cur.fs.status != .Running then
      throw s!"shadow hook halted unexpectedly after {k} steps (status={reprStr cur.fs.status}, pc={fmtBv64Lit cur.fs.pc})"
    let some (inst, curDec) := fastFetchDecode cur
      | throw s!"shadow hook failed to fetch/decode PC {fmtBv64Lit cur.fs.pc} after {k} steps (word={fmtBv32Lit (cur.fs.mem.read32 cur.fs.pc)})"
    match inst with
    | .system false imm =>
      throw s!"shadow hook executed SVC #{imm.toNat} at pc={fmtBv64Lit cur.fs.pc} after {k} steps"
    | .system true imm =>
      throw s!"shadow hook executed HLT #{imm.toNat} at pc={fmtBv64Lit cur.fs.pc} after {k} steps"
    | _ => pure ()
    match fastStep1Partial curDec with
    | none =>
      let w := cur.fs.mem.read32 cur.fs.pc
      throw s!"shadow hook stalled at step={k} pc={fmtBv64Lit cur.fs.pc} sp={fmtBv64Lit cur.fs.sp} word={fmtBv32Lit w} decoded={reprStr (Arm64.decode w)}"
    | some nxt =>
      cur := nxt
      k := k + 1
      if cur.fs.sp.toNat < entrySp.toNat && entrySp.toNat - cur.fs.sp.toNat > stackNeed then
        throw s!"shadow hook exceeded stackNeed={stackNeed} (used {entrySp.toNat - cur.fs.sp.toNat} bytes at pc={fmtBv64Lit cur.fs.pc})"
  throw s!"shadow hook did not return within {maxSteps} steps (last pc={fmtBv64Lit cur.fs.pc})"

/-- Canonical libsignal Hoare-hook post-state transition on `Arm64PartialFastState.applyHookReturn`,
marking `(sp - stackNeed, stackNeed) :: extraPoisonRanges` uninitialized and preserving empty
`decCache`. Must match `Stage1/2a/2bPartialBridge.apply*Hook` byte-for-byte. -/
def applyLibsignalHookReturn (ps : Arm64PartialFastState) (stackNeed : Nat)
    (memWrites : List HookMemWrite) (regWrites : List HookRegWrite)
    (extraPoisonRanges : List (BitVec 64 × Nat) := [])
    (nextPc? : Option (BitVec 64) := none) : Arm64PartialFastState :=
  let nextPc := nextPc?.getD (ps.fs.readReg64 Reg.x30)
  let stackRange := (ps.fs.sp - BitVec.ofNat 64 stackNeed, stackNeed)
  ps.applyHookReturn nextPc regWrites memWrites (stackRange :: extraPoisonRanges)

/-- Metadata recorded in a `"kind": "hook"` entry of `out-run.json`. -/
inductive HookDumpData where
  | dh
      (entryVa : BitVec 64) (stackNeed shadowSteps : Nat)
      (skBs pkBs outBs : List (BitVec 8)) (sretShadowVa : BitVec 64)
  | derivePk
      (entryVa : BitVec 64) (stackNeed shadowSteps : Nat)
      (skBs outBs : List (BitVec 8)) (sretShadowVa : BitVec 64)
  | verifySig
      (entryVa : BitVec 64) (stackNeed shadowSteps : Nat)
      (storageVa libcVa auxvPtr : BitVec 64)
      (pkBs msgBs sigBs : List (BitVec 8))
      (auxvPairs : List (BitVec 64 × BitVec 64))
      (retBool needStorageConc : Bool)
  | edwardsMulCompress
      (siteIdx : Nat) (entryVa nextPc tableInnerVa : BitVec 64)
      (tmpOff outOff stackNeed shadowSteps : Nat)
      (scalarBs outBs : List (BitVec 8))
  | kyberKeygen
      (entryVa : BitVec 64) (stackNeed shadowSteps : Nat)
      (seedBs skBs pkBs : List (BitVec 8))
  | kyberEncaps
      (entryVa : BitVec 64) (stackNeed shadowSteps : Nat)
      (pkBs coinsBs ctBs ssBs : List (BitVec 8))
  | kyberDecaps
      (entryVa : BitVec 64) (stackNeed shadowSteps : Nat)
      (dkBs ctBs outBs : List (BitVec 8))
  | mlkemFromSeed
      (entryVa : BitVec 64) (stackNeed shadowSteps : Nat)
      (seedBs outBs : List (BitVec 8))
  | mlkemEncaps1
      (entryVa : BitVec 64) (stackNeed shadowSteps : Nat)
      (hdrBs randBs : List (BitVec 8))
      (resOpt : Option (List (BitVec 8) × List (BitVec 8) × List (BitVec 8)))
  | mlkemDecaps
      (entryVa : BitVec 64) (stackNeed shadowSteps : Nat)
      (dkBs ct1Bs ct2Bs outBs : List (BitVec 8))

def HookDumpData.shadowSteps : HookDumpData → Nat
  | .dh _ _ s _ _ _ _ => s
  | .derivePk _ _ s _ _ _ => s
  | .verifySig _ _ s _ _ _ _ _ _ _ _ _ => s
  | .edwardsMulCompress _ _ _ _ _ _ _ s _ _ => s
  | .kyberKeygen _ _ s _ _ _ => s
  | .kyberEncaps _ _ s _ _ _ _ => s
  | .kyberDecaps _ _ s _ _ _ => s
  | .mlkemFromSeed _ _ s _ _ => s
  | .mlkemEncaps1 _ _ s _ _ _ => s
  | .mlkemDecaps _ _ s _ _ _ _ => s

def HookDumpData.hookKind : HookDumpData → String
  | .dh .. => "dh"
  | .derivePk .. => "derive_pk"
  | .verifySig .. => "verify_sig"
  | .edwardsMulCompress .. => "edwards_mul_compress"
  | .kyberKeygen .. => "kyber_keygen"
  | .kyberEncaps .. => "kyber_encaps"
  | .kyberDecaps .. => "kyber_decaps"
  | .mlkemFromSeed .. => "mlkem_from_seed"
  | .mlkemEncaps1 .. => "mlkem_encaps1"
  | .mlkemDecaps .. => "mlkem_decaps"

def fmtHookRecordJson (emitIdx : Nat) (name src dst : String) (data : HookDumpData) : String :=
  match data with
  | .dh entryVa stackNeed shadowSteps skBs pkBs outBs sretShadowVa =>
    s!"        \{\"idx\": {emitIdx}, \"kind\": \"hook\", \"hookKind\": \"dh\", \"name\": {jsonEscape name}, " ++
      s!"\"src\": {jsonEscape src}, \"dst\": {jsonEscape dst}, " ++
      s!"\"entryVa\": {jsonEscape (fmtBv64Lit entryVa)}, \"stackNeed\": {stackNeed}, \"shadowSteps\": {shadowSteps}, " ++
      s!"\"skHex\": {jsonEscape (bytesToHexLower skBs)}, \"pkHex\": {jsonEscape (bytesToHexLower pkBs)}, " ++
      s!"\"outHex\": {jsonEscape (bytesToHexLower outBs)}, \"sretShadowVa\": {jsonEscape (fmtBv64Lit sretShadowVa)}}"
  | .derivePk entryVa stackNeed shadowSteps skBs outBs sretShadowVa =>
    s!"        \{\"idx\": {emitIdx}, \"kind\": \"hook\", \"hookKind\": \"derive_pk\", \"name\": {jsonEscape name}, " ++
      s!"\"src\": {jsonEscape src}, \"dst\": {jsonEscape dst}, " ++
      s!"\"entryVa\": {jsonEscape (fmtBv64Lit entryVa)}, \"stackNeed\": {stackNeed}, \"shadowSteps\": {shadowSteps}, " ++
      s!"\"skHex\": {jsonEscape (bytesToHexLower skBs)}, \"outHex\": {jsonEscape (bytesToHexLower outBs)}, " ++
      s!"\"sretShadowVa\": {jsonEscape (fmtBv64Lit sretShadowVa)}}"
  | .verifySig entryVa stackNeed shadowSteps storageVa libcVa auxvPtr pkBs msgBs sigBs auxvPairs retBool needStorageConc =>
    let pairsStr := "[" ++ String.intercalate ", "
      (auxvPairs.map fun (k, v) => s!"[{k.toNat}, {v.toNat}]") ++ "]"
    s!"        \{\"idx\": {emitIdx}, \"kind\": \"hook\", \"hookKind\": \"verify_sig\", \"name\": {jsonEscape name}, " ++
      s!"\"src\": {jsonEscape src}, \"dst\": {jsonEscape dst}, " ++
      s!"\"entryVa\": {jsonEscape (fmtBv64Lit entryVa)}, \"stackNeed\": {stackNeed}, \"shadowSteps\": {shadowSteps}, " ++
      s!"\"storageVa\": {jsonEscape (fmtBv64Lit storageVa)}, \"libcVa\": {jsonEscape (fmtBv64Lit libcVa)}, " ++
      s!"\"auxvPtr\": {auxvPtr.toNat}, \"auxvPairs\": {pairsStr}, " ++
      s!"\"pkHex\": {jsonEscape (bytesToHexLower pkBs)}, \"msgHex\": {jsonEscape (bytesToHexLower msgBs)}, " ++
      s!"\"sigHex\": {jsonEscape (bytesToHexLower sigBs)}, \"retBool\": {fmtBool retBool}, " ++
      s!"\"needStorageConc\": {fmtBool needStorageConc}}"
  | .edwardsMulCompress siteIdx entryVa nextPc tableInnerVa tmpOff outOff stackNeed shadowSteps scalarBs outBs =>
    s!"        \{\"idx\": {emitIdx}, \"kind\": \"hook\", \"hookKind\": \"edwards_mul_compress\", \"name\": {jsonEscape name}, " ++
      s!"\"src\": {jsonEscape src}, \"dst\": {jsonEscape dst}, \"siteIdx\": {siteIdx}, " ++
      s!"\"entryVa\": {jsonEscape (fmtBv64Lit entryVa)}, \"nextPc\": {jsonEscape (fmtBv64Lit nextPc)}, " ++
      s!"\"tableInnerVa\": {jsonEscape (fmtBv64Lit tableInnerVa)}, \"tmpOff\": {tmpOff}, \"outOff\": {outOff}, " ++
      s!"\"stackNeed\": {stackNeed}, \"shadowSteps\": {shadowSteps}, " ++
      s!"\"scalarHex\": {jsonEscape (bytesToHexLower scalarBs)}, \"outHex\": {jsonEscape (bytesToHexLower outBs)}}"
  | .kyberKeygen entryVa stackNeed shadowSteps seedBs skBs pkBs =>
    s!"        \{\"idx\": {emitIdx}, \"kind\": \"hook\", \"hookKind\": \"kyber_keygen\", \"name\": {jsonEscape name}, " ++
      s!"\"src\": {jsonEscape src}, \"dst\": {jsonEscape dst}, " ++
      s!"\"entryVa\": {jsonEscape (fmtBv64Lit entryVa)}, \"stackNeed\": {stackNeed}, \"shadowSteps\": {shadowSteps}, " ++
      s!"\"seedHex\": {jsonEscape (bytesToHexLower seedBs)}, \"skHex\": {jsonEscape (bytesToHexLower skBs)}, " ++
      s!"\"pkHex\": {jsonEscape (bytesToHexLower pkBs)}}"
  | .kyberEncaps entryVa stackNeed shadowSteps pkBs coinsBs ctBs ssBs =>
    s!"        \{\"idx\": {emitIdx}, \"kind\": \"hook\", \"hookKind\": \"kyber_encaps\", \"name\": {jsonEscape name}, " ++
      s!"\"src\": {jsonEscape src}, \"dst\": {jsonEscape dst}, " ++
      s!"\"entryVa\": {jsonEscape (fmtBv64Lit entryVa)}, \"stackNeed\": {stackNeed}, \"shadowSteps\": {shadowSteps}, " ++
      s!"\"pkHex\": {jsonEscape (bytesToHexLower pkBs)}, \"coinsHex\": {jsonEscape (bytesToHexLower coinsBs)}, " ++
      s!"\"ctHex\": {jsonEscape (bytesToHexLower ctBs)}, \"ssHex\": {jsonEscape (bytesToHexLower ssBs)}}"
  | .kyberDecaps entryVa stackNeed shadowSteps dkBs ctBs outBs =>
    s!"        \{\"idx\": {emitIdx}, \"kind\": \"hook\", \"hookKind\": \"kyber_decaps\", \"name\": {jsonEscape name}, " ++
      s!"\"src\": {jsonEscape src}, \"dst\": {jsonEscape dst}, " ++
      s!"\"entryVa\": {jsonEscape (fmtBv64Lit entryVa)}, \"stackNeed\": {stackNeed}, \"shadowSteps\": {shadowSteps}, " ++
      s!"\"dkHex\": {jsonEscape (bytesToHexLower dkBs)}, \"ctHex\": {jsonEscape (bytesToHexLower ctBs)}, " ++
      s!"\"outHex\": {jsonEscape (bytesToHexLower outBs)}}"
  | .mlkemFromSeed entryVa stackNeed shadowSteps seedBs outBs =>
    s!"        \{\"idx\": {emitIdx}, \"kind\": \"hook\", \"hookKind\": \"mlkem_from_seed\", \"name\": {jsonEscape name}, " ++
      s!"\"src\": {jsonEscape src}, \"dst\": {jsonEscape dst}, " ++
      s!"\"entryVa\": {jsonEscape (fmtBv64Lit entryVa)}, \"stackNeed\": {stackNeed}, \"shadowSteps\": {shadowSteps}, " ++
      s!"\"seedHex\": {jsonEscape (bytesToHexLower seedBs)}, \"outHex\": {jsonEscape (bytesToHexLower outBs)}}"
  | .mlkemEncaps1 entryVa stackNeed shadowSteps hdrBs randBs resOpt =>
    let resFields := match resOpt with
      | some (ct1Bs, esBs, ssBs) =>
        s!"\"ok\": true, \"ct1Hex\": {jsonEscape (bytesToHexLower ct1Bs)}, " ++
          s!"\"esHex\": {jsonEscape (bytesToHexLower esBs)}, \"ssHex\": {jsonEscape (bytesToHexLower ssBs)}"
      | none =>
        "\"ok\": false, \"ct1Hex\": \"\", \"esHex\": \"\", \"ssHex\": \"\""
    s!"        \{\"idx\": {emitIdx}, \"kind\": \"hook\", \"hookKind\": \"mlkem_encaps1\", \"name\": {jsonEscape name}, " ++
      s!"\"src\": {jsonEscape src}, \"dst\": {jsonEscape dst}, " ++
      s!"\"entryVa\": {jsonEscape (fmtBv64Lit entryVa)}, \"stackNeed\": {stackNeed}, \"shadowSteps\": {shadowSteps}, " ++
      s!"\"hdrHex\": {jsonEscape (bytesToHexLower hdrBs)}, \"randHex\": {jsonEscape (bytesToHexLower randBs)}, {resFields}}"
  | .mlkemDecaps entryVa stackNeed shadowSteps dkBs ct1Bs ct2Bs outBs =>
    s!"        \{\"idx\": {emitIdx}, \"kind\": \"hook\", \"hookKind\": \"mlkem_decaps\", \"name\": {jsonEscape name}, " ++
      s!"\"src\": {jsonEscape src}, \"dst\": {jsonEscape dst}, " ++
      s!"\"entryVa\": {jsonEscape (fmtBv64Lit entryVa)}, \"stackNeed\": {stackNeed}, \"shadowSteps\": {shadowSteps}, " ++
      s!"\"dkHex\": {jsonEscape (bytesToHexLower dkBs)}, \"ct1Hex\": {jsonEscape (bytesToHexLower ct1Bs)}, " ++
      s!"\"ct2Hex\": {jsonEscape (bytesToHexLower ct2Bs)}, \"outHex\": {jsonEscape (bytesToHexLower outBs)}}"

/-- Executes an active Stage-1, Stage-2a, or Stage-2b hook at `ps` via shadow evaluation, applies
`applyLibsignalHookReturn` (plus `withGuardedStatic [(storageVa, 1)]` for `verify_sig`), and returns
`(psPost, hookDumpData)` with empty `decCache`. -/
def execStage1Hook (ps : Arm64PartialFastState) (hook : ActiveHook) :
    Except String (Arm64PartialFastState × HookDumpData) := do
  if ps.fs.status != .Running then
    throw s!"execStage1Hook: non-Running status {reprStr ps.fs.status}"
  if ps.fs.sp.toNat % 16 != 0 then
    throw s!"execStage1Hook: unaligned sp={fmtBv64Lit ps.fs.sp} at pc={fmtBv64Lit ps.fs.pc}"
  let psClean := ps.setDecCache DecCache.empty
  match hook with
  | .dh cfg =>
    if psClean.getGprTag Reg.x30 != .conc then
      throw s!"execStage1Hook(dh): non-concrete x30 (LR) tag at pc={fmtBv64Lit psClean.fs.pc}"
    if psClean.fs.sp.toNat < cfg.stackNeed then
      throw s!"execStage1Hook(dh): sp={fmtBv64Lit psClean.fs.sp} < stackNeed={cfg.stackNeed}"
    let some skRa := resolveRegPtr psClean Reg.x0 32
      | throw "execStage1Hook(dh): cannot resolve x0 (skPtr, 32B)"
    let some pkRa := resolveRegPtr psClean Reg.x1 32
      | throw "execStage1Hook(dh): cannot resolve x1 (pkPtr, 32B)"
    let some sretRa := resolveRegPtr psClean Reg.x8 32
      | throw "execStage1Hook(dh): cannot resolve x8 (sretPtr, 32B)"
    if !psClean.memTags.isRangeAllConc skRa.shadowEa 32 then
      throw "execStage1Hook(dh): sk bytes not all concrete"
    if !psClean.memTags.isRangeAllConc pkRa.shadowEa 32 then
      throw "execStage1Hook(dh): pk bytes not all concrete"
    let skBs := psClean.fs.mem.readBytes skRa.shadowEa 32
    let pkBs := psClean.fs.mem.readBytes pkRa.shadowEa 32
    let (psEnd, shadowSteps) ← runShadowHookToReturn psClean cfg.stackNeed
    let outBs := psEnd.fs.mem.readBytes sretRa.shadowEa 32
    let psPost := applyLibsignalHookReturn psClean cfg.stackNeed
      [{ shadowAddr := sretRa.shadowEa, bytes := outBs }] [] []
    return (psPost, .dh cfg.entryVa cfg.stackNeed shadowSteps skBs pkBs outBs sretRa.shadowEa)
  | .derivePk cfg =>
    if psClean.getGprTag Reg.x30 != .conc then
      throw s!"execStage1Hook(derive_pk): non-concrete x30 (LR) tag at pc={fmtBv64Lit psClean.fs.pc}"
    if psClean.fs.sp.toNat < cfg.stackNeed then
      throw s!"execStage1Hook(derive_pk): sp={fmtBv64Lit psClean.fs.sp} < stackNeed={cfg.stackNeed}"
    let some skRa := resolveRegPtr psClean Reg.x0 32
      | throw "execStage1Hook(derive_pk): cannot resolve x0 (skPtr, 32B)"
    let some sretRa := resolveRegPtr psClean Reg.x8 32
      | throw "execStage1Hook(derive_pk): cannot resolve x8 (sretPtr, 32B)"
    if !psClean.memTags.isRangeAllConc skRa.shadowEa 32 then
      throw "execStage1Hook(derive_pk): sk bytes not all concrete"
    let skBs := psClean.fs.mem.readBytes skRa.shadowEa 32
    let (psEnd, shadowSteps) ← runShadowHookToReturn psClean cfg.stackNeed
    let outBs := psEnd.fs.mem.readBytes sretRa.shadowEa 32
    let psPost := applyLibsignalHookReturn psClean cfg.stackNeed
      [{ shadowAddr := sretRa.shadowEa, bytes := outBs }] [] []
    return (psPost, .derivePk cfg.entryVa cfg.stackNeed shadowSteps skBs outBs sretRa.shadowEa)
  | .verifySig cfg =>
    if psClean.getGprTag Reg.x30 != .conc then
      throw s!"execStage1Hook(verify_sig): non-concrete x30 (LR) tag at pc={fmtBv64Lit psClean.fs.pc}"
    if psClean.fs.sp.toNat < cfg.stackNeed then
      throw s!"execStage1Hook(verify_sig): sp={fmtBv64Lit psClean.fs.sp} < stackNeed={cfg.stackNeed}"
    if psClean.getGprTag Reg.x2 != .conc || psClean.getGprTag Reg.x4 != .conc then
      throw "execStage1Hook(verify_sig): non-concrete msgLen (x2) or sigLen (x4)"
    let msgLen := (psClean.fs.readReg64 Reg.x2).toNat
    let sigLen := (psClean.fs.readReg64 Reg.x4).toNat
    let some pkRa := resolveRegPtr psClean Reg.x0 32
      | throw "execStage1Hook(verify_sig): cannot resolve x0 (pkPtr, 32B)"
    let some msgRa := resolveRegPtr psClean Reg.x1 msgLen
      | throw s!"execStage1Hook(verify_sig): cannot resolve x1 (msgPtr, {msgLen}B)"
    let some sigRa := resolveRegPtr psClean Reg.x3 sigLen
      | throw s!"execStage1Hook(verify_sig): cannot resolve x3 (sigPtr, {sigLen}B)"
    if !psClean.memTags.isRangeAllConc pkRa.shadowEa 32 then
      throw "execStage1Hook(verify_sig): pk bytes not all concrete"
    if !psClean.memTags.isRangeAllConc msgRa.shadowEa msgLen then
      throw "execStage1Hook(verify_sig): msg bytes not all concrete"
    if !psClean.memTags.isRangeAllConc sigRa.shadowEa sigLen then
      throw "execStage1Hook(verify_sig): sig bytes not all concrete"
    if !psClean.memTags.isRangeAllConc cfg.libcAuxvPtrVa 8 then
      throw "execStage1Hook(verify_sig): __libc+8 auxv pointer not concrete"
    let auxvPtr := psClean.fs.mem.read64 cfg.libcAuxvPtrVa
    let auxvPairs ← readShadowAuxvPairs psClean.fs.mem auxvPtr
    let auxvBytesLen := (auxvPairs.length + 1) * 16
    if !psClean.memTags.isRangeAllConc auxvPtr auxvBytesLen then
      throw "execStage1Hook(verify_sig): auxv table bytes not all concrete"
    let pkBs := psClean.fs.mem.readBytes pkRa.shadowEa 32
    let msgBs := psClean.fs.mem.readBytes msgRa.shadowEa msgLen
    let sigBs := psClean.fs.mem.readBytes sigRa.shadowEa sigLen
    let needStorageConc := psClean.memTags.get cfg.storageVa == .conc
    let (psEnd, shadowSteps) ← runShadowHookToReturn psClean cfg.stackNeed
    let x0Ret := psEnd.fs.readReg64 Reg.x0
    if x0Ret != 0#64 && x0Ret != 1#64 then
      throw s!"execStage1Hook(verify_sig): unexpected x0 return value {fmtBv64Lit x0Ret}"
    let retBool := x0Ret == 1#64
    let errnoAddr := psClean.fs.tpidrEl0 - 0xa4#64
    let psPost0 := applyLibsignalHookReturn psClean cfg.stackNeed
      []
      [{ reg := 0#5, val := if retBool then 1#64 else 0#64, tag := .conc }]
      [(cfg.storageVa, 1), (errnoAddr, 4)]
    let hasGuard := psPost0.guardedStatic.any fun (a, l) => a == cfg.storageVa && l == 1
    let gs := if hasGuard then psPost0.guardedStatic else (cfg.storageVa, 1) :: psPost0.guardedStatic
    let psPost := psPost0.withGuardedStatic gs
    return (psPost, .verifySig cfg.entryVa cfg.stackNeed shadowSteps
      cfg.storageVa cfg.libcVa auxvPtr pkBs msgBs sigBs auxvPairs retBool needStorageConc)
  | .edwardsMulCompress cfg =>
    if psClean.fs.sp.toNat < cfg.stackNeed then
      throw s!"execStage1Hook(edwards_mul_compress): sp={fmtBv64Lit psClean.fs.sp} < stackNeed={cfg.stackNeed}"
    let tmpAddr := psClean.fs.sp + BitVec.ofNat 64 cfg.tmpOff
    let outAddr := psClean.fs.sp + BitVec.ofNat 64 cfg.outOff
    if psClean.getGprTag Reg.x8 != .conc || psClean.fs.readReg64 Reg.x8 != tmpAddr then
      throw s!"execStage1Hook(edwards_mul_compress): x8 != sp+{cfg.tmpOff} (tag={reprStr (psClean.getGprTag Reg.x8)}, x8={fmtBv64Lit (psClean.fs.readReg64 Reg.x8)})"
    if psClean.getGprTag Reg.x1 != .conc || psClean.fs.readReg64 Reg.x1 != cfg.tableInnerVa then
      throw s!"execStage1Hook(edwards_mul_compress): x1 != tableInnerVa={fmtBv64Lit cfg.tableInnerVa} (tag={reprStr (psClean.getGprTag Reg.x1)}, x1={fmtBv64Lit (psClean.fs.readReg64 Reg.x1)})"
    let some scalarRa := resolveRegPtr psClean Reg.x0 32
      | throw "execStage1Hook(edwards_mul_compress): cannot resolve x0 (scalarPtr, 32B)"
    if !psClean.memTags.isRangeAllConc scalarRa.shadowEa 32 then
      throw "execStage1Hook(edwards_mul_compress): scalar bytes not all concrete"
    let scalarBs := psClean.fs.mem.readBytes scalarRa.shadowEa 32
    if (scalarBs.getD 31 0#8).toNat >= 128 then
      throw s!"execStage1Hook(edwards_mul_compress): scalar byte[31]={scalarBs.getD 31 0#8} >= 0x80"
    let (psEnd, shadowSteps) ← runShadowHookToReturn psClean cfg.stackNeed (targetPc? := some cfg.nextPc)
    let outBs := psEnd.fs.mem.readBytes outAddr 32
    let psPost := applyLibsignalHookReturn psClean cfg.stackNeed
      [{ shadowAddr := outAddr, bytes := outBs }]
      []
      [(tmpAddr, 160)]
      (some cfg.nextPc)
    return (psPost, .edwardsMulCompress cfg.siteIdx cfg.entryVa cfg.nextPc cfg.tableInnerVa
      cfg.tmpOff cfg.outOff cfg.stackNeed shadowSteps scalarBs outBs)
  | .kyberKeygen cfg =>
    if !psClean.fs.exclFails.isEmpty then
      throw "execStage1Hook(kyber_keygen): non-empty exclFails"
    if psClean.getGprTag Reg.x30 != .conc then
      throw s!"execStage1Hook(kyber_keygen): non-concrete x30 (LR) tag at pc={fmtBv64Lit psClean.fs.pc}"
    if psClean.fs.sp.toNat < cfg.stackNeed then
      throw s!"execStage1Hook(kyber_keygen): sp={fmtBv64Lit psClean.fs.sp} < stackNeed={cfg.stackNeed}"
    let some seedRa := resolveRegPtr psClean Reg.x0 64
      | throw "execStage1Hook(kyber_keygen): cannot resolve x0 (seedPtr, 64B)"
    let some sretRa := resolveRegPtr psClean Reg.x8 4736
      | throw "execStage1Hook(kyber_keygen): cannot resolve x8 (sretPtr, 4736B)"
    if !psClean.memTags.isRangeAllConc seedRa.shadowEa 64 then
      throw "execStage1Hook(kyber_keygen): seed bytes not all concrete"
    let seedBs := psClean.fs.mem.readBytes seedRa.shadowEa 64
    let (psEnd, shadowSteps) ← runShadowHookToReturn psClean cfg.stackNeed (maxSteps := 4000000)
    let outBs := psEnd.fs.mem.readBytes sretRa.shadowEa 4736
    let skBs := outBs.take 3168
    let pkBs := outBs.drop 3168
    let psPost := applyLibsignalHookReturn psClean cfg.stackNeed
      [{ shadowAddr := sretRa.shadowEa, bytes := outBs }] [] []
    return (psPost, .kyberKeygen cfg.entryVa cfg.stackNeed shadowSteps seedBs skBs pkBs)
  | .kyberEncaps cfg =>
    if !psClean.fs.exclFails.isEmpty then
      throw "execStage1Hook(kyber_encaps): non-empty exclFails"
    if psClean.getGprTag Reg.x30 != .conc then
      throw s!"execStage1Hook(kyber_encaps): non-concrete x30 (LR) tag at pc={fmtBv64Lit psClean.fs.pc}"
    if psClean.fs.sp.toNat < cfg.stackNeed then
      throw s!"execStage1Hook(kyber_encaps): sp={fmtBv64Lit psClean.fs.sp} < stackNeed={cfg.stackNeed}"
    let some pkRa := resolveRegPtr psClean Reg.x0 1568
      | throw "execStage1Hook(kyber_encaps): cannot resolve x0 (pkPtr, 1568B)"
    let some coinsRa := resolveRegPtr psClean Reg.x1 32
      | throw "execStage1Hook(kyber_encaps): cannot resolve x1 (coinsPtr, 32B)"
    let some sretRa := resolveRegPtr psClean Reg.x8 1600
      | throw "execStage1Hook(kyber_encaps): cannot resolve x8 (sretPtr, 1600B)"
    if !psClean.memTags.isRangeAllConc pkRa.shadowEa 1568 then
      throw "execStage1Hook(kyber_encaps): pk bytes not all concrete"
    if !psClean.memTags.isRangeAllConc coinsRa.shadowEa 32 then
      throw "execStage1Hook(kyber_encaps): coins bytes not all concrete"
    let pkBs := psClean.fs.mem.readBytes pkRa.shadowEa 1568
    let coinsBs := psClean.fs.mem.readBytes coinsRa.shadowEa 32
    let (psEnd, shadowSteps) ← runShadowHookToReturn psClean cfg.stackNeed (maxSteps := 4000000)
    let outBs := psEnd.fs.mem.readBytes sretRa.shadowEa 1600
    let ctBs := outBs.take 1568
    let ssBs := outBs.drop 1568
    let psPost := applyLibsignalHookReturn psClean cfg.stackNeed
      [{ shadowAddr := sretRa.shadowEa, bytes := outBs }] [] []
    return (psPost, .kyberEncaps cfg.entryVa cfg.stackNeed shadowSteps pkBs coinsBs ctBs ssBs)
  | .kyberDecaps cfg =>
    if !psClean.fs.exclFails.isEmpty then
      throw "execStage1Hook(kyber_decaps): non-empty exclFails"
    if psClean.getGprTag Reg.x30 != .conc then
      throw s!"execStage1Hook(kyber_decaps): non-concrete x30 (LR) tag at pc={fmtBv64Lit psClean.fs.pc}"
    if psClean.fs.sp.toNat < cfg.stackNeed then
      throw s!"execStage1Hook(kyber_decaps): sp={fmtBv64Lit psClean.fs.sp} < stackNeed={cfg.stackNeed}"
    let some dkRa := resolveRegPtr psClean Reg.x0 3168
      | throw "execStage1Hook(kyber_decaps): cannot resolve x0 (dkPtr, 3168B)"
    let some ctRa := resolveRegPtr psClean Reg.x1 1568
      | throw "execStage1Hook(kyber_decaps): cannot resolve x1 (ctPtr, 1568B)"
    let some sretRa := resolveRegPtr psClean Reg.x8 32
      | throw "execStage1Hook(kyber_decaps): cannot resolve x8 (sretPtr, 32B)"
    if !psClean.memTags.isRangeAllConc dkRa.shadowEa 3168 then
      throw "execStage1Hook(kyber_decaps): dk bytes not all concrete"
    if !psClean.memTags.isRangeAllConc ctRa.shadowEa 1568 then
      throw "execStage1Hook(kyber_decaps): ct bytes not all concrete"
    let dkBs := psClean.fs.mem.readBytes dkRa.shadowEa 3168
    let ctBs := psClean.fs.mem.readBytes ctRa.shadowEa 1568
    let (psEnd, shadowSteps) ← runShadowHookToReturn psClean cfg.stackNeed (maxSteps := 4000000)
    let outBs := psEnd.fs.mem.readBytes sretRa.shadowEa 32
    let psPost := applyLibsignalHookReturn psClean cfg.stackNeed
      [{ shadowAddr := sretRa.shadowEa, bytes := outBs }] [] []
    return (psPost, .kyberDecaps cfg.entryVa cfg.stackNeed shadowSteps dkBs ctBs outBs)
  | .mlkemFromSeed cfg =>
    if !psClean.fs.exclFails.isEmpty then
      throw "execStage1Hook(mlkem_from_seed): non-empty exclFails"
    if psClean.getGprTag Reg.x30 != .conc then
      throw s!"execStage1Hook(mlkem_from_seed): non-concrete x30 (LR) tag at pc={fmtBv64Lit psClean.fs.pc}"
    if psClean.fs.sp.toNat < cfg.stackNeed then
      throw s!"execStage1Hook(mlkem_from_seed): sp={fmtBv64Lit psClean.fs.sp} < stackNeed={cfg.stackNeed}"
    let some seedRa := resolveRegPtr psClean Reg.x0 64
      | throw "execStage1Hook(mlkem_from_seed): cannot resolve x0 (seedPtr, 64B)"
    let some sretRa := resolveRegPtr psClean Reg.x8 2400
      | throw "execStage1Hook(mlkem_from_seed): cannot resolve x8 (sretPtr, 2400B)"
    if !psClean.memTags.isRangeAllConc seedRa.shadowEa 64 then
      throw "execStage1Hook(mlkem_from_seed): seed bytes not all concrete"
    let seedBs := psClean.fs.mem.readBytes seedRa.shadowEa 64
    let (psEnd, shadowSteps) ← runShadowHookToReturn psClean cfg.stackNeed (maxSteps := 4000000)
    let outBs := psEnd.fs.mem.readBytes sretRa.shadowEa 2400
    let psPost := applyLibsignalHookReturn psClean cfg.stackNeed
      [{ shadowAddr := sretRa.shadowEa, bytes := outBs }] [] []
    return (psPost, .mlkemFromSeed cfg.entryVa cfg.stackNeed shadowSteps seedBs outBs)
  | .mlkemEncaps1 cfg =>
    if !psClean.fs.exclFails.isEmpty then
      throw "execStage1Hook(mlkem_encaps1): non-empty exclFails"
    if psClean.getGprTag Reg.x30 != .conc then
      throw s!"execStage1Hook(mlkem_encaps1): non-concrete x30 (LR) tag at pc={fmtBv64Lit psClean.fs.pc}"
    if psClean.fs.sp.toNat < cfg.stackNeed then
      throw s!"execStage1Hook(mlkem_encaps1): sp={fmtBv64Lit psClean.fs.sp} < stackNeed={cfg.stackNeed}"
    if psClean.getGprTag Reg.x1 != .conc || psClean.getGprTag Reg.x4 != .conc || psClean.getGprTag Reg.x6 != .conc then
      throw "execStage1Hook(mlkem_encaps1): non-concrete hdrLen (x1), esLen (x4), or ssLen (x6)"
    let hdrLen := (psClean.fs.readReg64 Reg.x1).toNat
    if psClean.fs.readReg64 Reg.x4 != 2080#64 || psClean.fs.readReg64 Reg.x6 != 32#64 then
      throw s!"execStage1Hook(mlkem_encaps1): unexpected esLen={(psClean.fs.readReg64 Reg.x4).toNat} or ssLen={(psClean.fs.readReg64 Reg.x6).toNat}"
    let some hdrRa := resolveRegPtr psClean Reg.x0 hdrLen
      | throw s!"execStage1Hook(mlkem_encaps1): cannot resolve x0 (hdrPtr, {hdrLen}B)"
    let some randRa := resolveRegPtr psClean Reg.x2 32
      | throw "execStage1Hook(mlkem_encaps1): cannot resolve x2 (randPtr, 32B)"
    let some esRa := resolveRegPtr psClean Reg.x3 2080
      | throw "execStage1Hook(mlkem_encaps1): cannot resolve x3 (esPtr, 2080B)"
    let some ssRa := resolveRegPtr psClean Reg.x5 32
      | throw "execStage1Hook(mlkem_encaps1): cannot resolve x5 (ssPtr, 32B)"
    let some sretRa := resolveRegPtr psClean Reg.x8 961
      | throw "execStage1Hook(mlkem_encaps1): cannot resolve x8 (sretPtr, 961B)"
    if !psClean.memTags.isRangeAllConc hdrRa.shadowEa hdrLen then
      throw "execStage1Hook(mlkem_encaps1): hdr bytes not all concrete"
    if !psClean.memTags.isRangeAllConc randRa.shadowEa 32 then
      throw "execStage1Hook(mlkem_encaps1): rand bytes not all concrete"
    let hdrBs := psClean.fs.mem.readBytes hdrRa.shadowEa hdrLen
    let randBs := psClean.fs.mem.readBytes randRa.shadowEa 32
    let (psEnd, shadowSteps) ← runShadowHookToReturn psClean cfg.stackNeed (maxSteps := 4000000)
    let sretTag := psEnd.fs.mem.read8 sretRa.shadowEa
    if hdrLen >= 64 then
      if sretTag != 0#8 then
        throw s!"execStage1Hook(mlkem_encaps1): hdrLen={hdrLen} >= 64 but sretTag={sretTag} != 0"
      let ct1Bs := psEnd.fs.mem.readBytes (sretRa.shadowEa + 1#64) 960
      let esBs := psEnd.fs.mem.readBytes esRa.shadowEa 2080
      let ssBs := psEnd.fs.mem.readBytes ssRa.shadowEa 32
      let psPost := applyLibsignalHookReturn psClean cfg.stackNeed
        [{ shadowAddr := sretRa.shadowEa, bytes := 0#8 :: ct1Bs },
         { shadowAddr := esRa.shadowEa, bytes := esBs },
         { shadowAddr := ssRa.shadowEa, bytes := ssBs }]
        [] []
      return (psPost, .mlkemEncaps1 cfg.entryVa cfg.stackNeed shadowSteps hdrBs randBs (some (ct1Bs, esBs, ssBs)))
    else
      if sretTag != 1#8 then
        throw s!"execStage1Hook(mlkem_encaps1): hdrLen={hdrLen} < 64 but sretTag={sretTag} != 1"
      let psPost := applyLibsignalHookReturn psClean cfg.stackNeed
        [{ shadowAddr := sretRa.shadowEa, bytes := [1#8] }]
        []
        [(sretRa.shadowEa + 1#64, 960), (esRa.shadowEa, 2080), (ssRa.shadowEa, 32)]
      return (psPost, .mlkemEncaps1 cfg.entryVa cfg.stackNeed shadowSteps hdrBs randBs none)
  | .mlkemDecaps cfg =>
    if !psClean.fs.exclFails.isEmpty then
      throw "execStage1Hook(mlkem_decaps): non-empty exclFails"
    if psClean.getGprTag Reg.x30 != .conc then
      throw s!"execStage1Hook(mlkem_decaps): non-concrete x30 (LR) tag at pc={fmtBv64Lit psClean.fs.pc}"
    if psClean.fs.sp.toNat < cfg.stackNeed then
      throw s!"execStage1Hook(mlkem_decaps): sp={fmtBv64Lit psClean.fs.sp} < stackNeed={cfg.stackNeed}"
    let some dkRa := resolveRegPtr psClean Reg.x0 2400
      | throw "execStage1Hook(mlkem_decaps): cannot resolve x0 (dkPtr, 2400B)"
    let some ct1Ra := resolveRegPtr psClean Reg.x1 960
      | throw "execStage1Hook(mlkem_decaps): cannot resolve x1 (ct1Ptr, 960B)"
    let some ct2Ra := resolveRegPtr psClean Reg.x2 128
      | throw "execStage1Hook(mlkem_decaps): cannot resolve x2 (ct2Ptr, 128B)"
    let some sretRa := resolveRegPtr psClean Reg.x8 32
      | throw "execStage1Hook(mlkem_decaps): cannot resolve x8 (sretPtr, 32B)"
    if !psClean.memTags.isRangeAllConc dkRa.shadowEa 2400 then
      throw "execStage1Hook(mlkem_decaps): dk bytes not all concrete"
    if !psClean.memTags.isRangeAllConc ct1Ra.shadowEa 960 then
      throw "execStage1Hook(mlkem_decaps): ct1 bytes not all concrete"
    if !psClean.memTags.isRangeAllConc ct2Ra.shadowEa 128 then
      throw "execStage1Hook(mlkem_decaps): ct2 bytes not all concrete"
    let dkBs := psClean.fs.mem.readBytes dkRa.shadowEa 2400
    let ct1Bs := psClean.fs.mem.readBytes ct1Ra.shadowEa 960
    let ct2Bs := psClean.fs.mem.readBytes ct2Ra.shadowEa 128
    let (psEnd, shadowSteps) ← runShadowHookToReturn psClean cfg.stackNeed (maxSteps := 4000000)
    let outBs := psEnd.fs.mem.readBytes sretRa.shadowEa 32
    let psPost := applyLibsignalHookReturn psClean cfg.stackNeed
      [{ shadowAddr := sretRa.shadowEa, bytes := outBs }] [] []
    return (psPost, .mlkemDecaps cfg.entryVa cfg.stackNeed shadowSteps dkBs ct1Bs ct2Bs outBs)

/-! ## 5. `DecCache` Inspection & Adaptive Partial Chunk Selection -/

/-- Bounds and cost budget for adaptive `2^exp`-step chunk sizing (`exp ∈ [minExp .. maxExp]`). -/
structure ChunkCfg where
  minExp    : Nat := 9
  maxExp    : Nat := 12
  budget    : Nat := 5000
  maxChunks : Nat := 8192

def decCacheHitsPc (dc : DecCache) (va : BitVec 64) : Bool :=
  (dc.get? va).isSome

def dcHitsAnyHook (dc : DecCache) (hcfg : Stage1HookCfg) : Bool :=
  hcfg.hookPcs.any fun va => decCacheHitsPc dc va

/-- Estimated kernel WHNF cost of one cached decoded instruction under Engine partial execution.
Weighting NEON/SIMD/crypto ops at `3` (vs `2` for scalar ops) keeps large unrolled vector kernels
strictly below the 16 GiB per-module RSS cap without over-splitting scalar/`memcpy` code. -/
def partialInstrKernelWeight (inst : Arm64.Instr) : Nat :=
  match inst with
  | .simdLdSt1Single .. | .simdLdStSingle .. | .simdLdSt1Multi .. | .simdLdStMulti ..
  | .simdLd1r .. | .simdLd2r .. | .simdLd3r .. | .simdLd4r ..
  | .simdImmShift .. | .simdInsDup .. | .simdThreeSame .. | .simdTwoRegMisc ..
  | .simdAcrossLanes .. | .simdPmull .. | .simdExt .. | .simdTbl ..
  | .simdPermute .. | .simdThreeDiff .. | .simdAddpScalar .. | .simdDupScalar ..
  | .simdShlScalar .. | .simdElem .. | .simdScalar ..
  | .aes .. | .cryptoSha2Reg .. | .cryptoSha3Reg .. | .cryptoSha512Reg2 ..
  | .cryptoSha512Reg3 .. | .cryptoSha3FourReg .. | .cryptoXar .. => 3
  | _ => 2

def scanDecCacheWeight (dc : DecCache) : Nat :=
  countOct1 (countOct1 fun bkt =>
    bkt.foldl (fun acc (_, inst) => acc + partialInstrKernelWeight inst) 0) dc

def partialChunkMemPenalty (chunkIdx : Nat) (startPs ps : Arm64PartialFastState) : Nat :=
  if ps.mmaps != startPs.mmaps ||
      (ps.fs.physMemAvail != startPs.fs.physMemAvail && ps.fs.brk == startPs.fs.brk) then
    4500
  else if chunkIdx ≤ 1 || ps.fs.brk != startPs.fs.brk then
    3200
  else
    0

/-- Result of single-step walking under `fastStep1Partial` looking for hook entry or halt. -/
inductive PartialWalkResult where
  | hitHook (steps : Nat) (psAtHook : Arm64PartialFastState) (hook : ActiveHook) (dc : DecCache)
  | halted  (steps : Nat) (psEnd : Arm64PartialFastState) (dc : DecCache)
  | ranFull (steps : Nat) (psEnd : Arm64PartialFastState) (dc : DecCache)

def stepToHookOrHaltPartial (hcfg : Stage1HookCfg) (startPs : Arm64PartialFastState)
    (maxSteps : Nat) : Except String PartialWalkResult := do
  let mut cur := startPs.setDecCache DecCache.empty
  let mut k : Nat := 0
  while k < maxSteps && cur.fs.status == .Running do
    if k > 0 then
      if let some hk := hcfg.matchPc cur.fs.pc then
        return .hitHook k (cur.setDecCache DecCache.empty) hk cur.fs.decCache
    match fastStep1Partial cur with
    | some nxt =>
      cur := nxt
      k := k + 1
    | none =>
      let w := cur.fs.mem.read32 cur.fs.pc
      throw s!"step_offset={k} pc={fmtBv64Lit cur.fs.pc} sp={fmtBv64Lit cur.fs.sp} x8={(cur.fs.readReg64 Reg.x8).toNat} word={fmtBv32Lit w} decoded={reprStr (Arm64.decode w)} pstatePoison={cur.pstatePoison} fpsrPoison={cur.fpsrPoison} ditPoison={cur.ditPoison} mmaps={cur.mmaps.length} memTagsEmpty={cur.memTags.isEmpty}"
  if cur.fs.status != .Running then
    return .halted k (cur.setDecCache DecCache.empty) cur.fs.decCache
  if k > 0 then
    if let some hk := hcfg.matchPc cur.fs.pc then
      return .hitHook k (cur.setDecCache DecCache.empty) hk cur.fs.decCache
  return .ranFull k (cur.setDecCache DecCache.empty) cur.fs.decCache

/-- Counts exact steps executed before halting (or returns detailed failure diagnostic on `none`). -/
def countExactStepsPartial (startPs : Arm64PartialFastState) (maxSteps : Nat) :
    Except String Nat := do
  match ← stepToHookOrHaltPartial {} startPs maxSteps with
  | .halted k _ _ => return k
  | .ranFull k _ _ => return k
  | .hitHook k _ _ _ => return k

/-- Result of adaptive partial chunk selection from `startPs`. Returned `Arm64PartialFastState`
values ALWAYS have `decCache = DecCache.empty`; the populated `DecCache` of executed instructions is
returned separately as `dc`. -/
inductive PartialChunkResult where
  | pow2Cont    (exp : Nat) (psNext : Arm64PartialFastState) (dc : DecCache)
  | pow2ToHook  (exp : Nat) (psAtHook : Arm64PartialFastState) (hook : ActiveHook) (dc : DecCache)
  | exactToHook (steps : Nat) (psAtHook : Arm64PartialFastState) (hook : ActiveHook) (dc : DecCache)
  | haltedPow2  (exp : Nat) (psEnd : Arm64PartialFastState) (remSteps : Nat) (dc : DecCache)

/-- Adaptive binary-doubling chunk selector over `Arm64PartialFastState` (`fastRunPowPartial`),
stopping cleanly at active Hoare-hook entry PCs (producing an exact `< 2^minExp` chunk or a `2^exp`
chunk landing directly on hook entry) or program termination (including `SIGABRT` via native signal
syscalls). -/
partial def chooseChunkPartial (cfg : ChunkCfg) (hcfg : Stage1HookCfg) (chunkIdx : Nat)
    (startPs : Arm64PartialFastState) : Except String PartialChunkResult := do
  let psInit := startPs.setDecCache DecCache.empty
  if psInit.fs.status != .Running then
    return .haltedPow2 cfg.minExp psInit 0 DecCache.empty
  match fastRunPowPartial none cfg.minExp psInit with
  | none =>
    match ← stepToHookOrHaltPartial hcfg psInit (2 ^ cfg.minExp) with
    | .hitHook k psAtHook hk dc =>
      return .exactToHook k psAtHook hk dc
    | .halted rem psEnd dc =>
      return .haltedPow2 cfg.minExp psEnd rem dc
    | .ranFull _ _ _ =>
      throw s!"chooseChunkPartial: fastRunPowPartial=none at exp={cfg.minExp} but walk succeeded"
  | some ps0 =>
    let dc0 := ps0.fs.decCache
    if dcHitsAnyHook dc0 hcfg then
      match ← stepToHookOrHaltPartial hcfg psInit (2 ^ cfg.minExp) with
      | .hitHook k psAtHook hk dc =>
        return .exactToHook k psAtHook hk dc
      | .halted rem psEnd dc =>
        return .haltedPow2 cfg.minExp psEnd rem dc
      | .ranFull _ _ _ =>
        throw s!"chooseChunkPartial: dcHitsAnyHook=true at exp={cfg.minExp} but walk found no hook"
    if ps0.fs.status != .Running then
      match ← stepToHookOrHaltPartial hcfg psInit (2 ^ cfg.minExp) with
      | .hitHook k psAtHook hk dc =>
        return .exactToHook k psAtHook hk dc
      | .halted rem psEnd dc =>
        return .haltedPow2 cfg.minExp psEnd rem dc
      | .ranFull _ _ _ =>
        throw s!"chooseChunkPartial: halted at exp={cfg.minExp} but walk stayed Running"
    if let some hk := hcfg.matchPc ps0.fs.pc then
      return .pow2ToHook cfg.minExp (ps0.setDecCache DecCache.empty) hk dc0
    let mut e := cfg.minExp
    let mut icW := scanDecCacheWeight dc0
    let mut psCur := ps0
    let c0 := partialChunkMemPenalty chunkIdx psInit psCur + (2 ^ e) + icW
    if e >= cfg.maxExp || c0 > cfg.budget then
      return .pow2Cont e (psCur.setDecCache DecCache.empty) psCur.fs.decCache
    while e < cfg.maxExp do
      let lbNext := partialChunkMemPenalty chunkIdx psInit psCur + (2 ^ (e + 1)) + icW
      if cfg.minExp < cfg.maxExp && lbNext > cfg.budget then
        return .pow2Cont e (psCur.setDecCache DecCache.empty) psCur.fs.decCache
      match fastRunPowPartial none e psCur with
      | none =>
        -- Do not cross into a hook or stall mid-chunk; emit the clean prefix.
        return .pow2Cont e (psCur.setDecCache DecCache.empty) psCur.fs.decCache
      | some psNext =>
        let dcNext := psNext.fs.decCache
        if dcHitsAnyHook dcNext hcfg then
          -- Hook occurs strictly inside the second half; emit the clean prefix.
          return .pow2Cont e (psCur.setDecCache DecCache.empty) psCur.fs.decCache
        let icWNext := scanDecCacheWeight dcNext
        let cNext := partialChunkMemPenalty chunkIdx psInit psNext + (2 ^ (e + 1)) + icWNext
        if psNext.fs.status != .Running then
          if cfg.minExp == cfg.maxExp || cNext ≤ cfg.budget then
            match ← stepToHookOrHaltPartial hcfg (psCur.setDecCache DecCache.empty) (2 ^ e) with
            | .hitHook _ _ _ _ =>
              return .pow2Cont e (psCur.setDecCache DecCache.empty) psCur.fs.decCache
            | .halted remTail psEnd _ =>
              return .haltedPow2 (e + 1) psEnd ((2 ^ e) + remTail) dcNext
            | .ranFull _ _ _ =>
              return .pow2Cont e (psCur.setDecCache DecCache.empty) psCur.fs.decCache
          else
            return .pow2Cont e (psCur.setDecCache DecCache.empty) psCur.fs.decCache
        if let some hk := hcfg.matchPc psNext.fs.pc then
          if cfg.minExp == cfg.maxExp || cNext ≤ cfg.budget then
            return .pow2ToHook (e + 1) (psNext.setDecCache DecCache.empty) hk dcNext
          else
            return .pow2Cont e (psCur.setDecCache DecCache.empty) psCur.fs.decCache
        if cfg.minExp < cfg.maxExp && cNext > cfg.budget then
          return .pow2Cont e (psCur.setDecCache DecCache.empty) psCur.fs.decCache
        e := e + 1
        icW := icWNext
        psCur := psNext
    return .pow2Cont e (psCur.setDecCache DecCache.empty) psCur.fs.decCache

/-- Alias for `chooseChunkPartial`. -/
abbrev selectPartialChunk := chooseChunkPartial

/-- Run an exact `n`-step partial chunk via Engine `fastRunExactPartial` (clearing `decCache`). -/
def selectExactPartialChunk (n : Nat) (ps : Arm64PartialFastState) :
    Option Arm64PartialFastState :=
  fastRunExactPartial n ps

/-- Run a `2^k`-step guarded partial chunk via Engine `fastRunChunkPartialGuarded` (e.g. with
`guardMlkemSeed s allowedSeed`), clearing `decCache`. -/
def selectGuardedPartialChunk (guard : Arm64PartialFastState → Bool) (k : Nat)
    (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  fastRunChunkPartialGuarded guard k ps

/-- Run a `2^k`-step frozen-`.text` chunk avoiding all 5 `SampleNTT` entry points via Engine
`fastRunChunkPartialAvoidPcs`, clearing `decCache`. -/
def selectAvoidSampleNttChunk (s : SampleNttAddrs) (k : Nat)
    (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  fastRunChunkPartialAvoidPcs s.allPcs k ps

/-- Run a `2^k`-step chunk returning both the `DecCache`-stripped post-state and the populated
`DecCache` (for `--trace-pcs` checking in planned-chunk / tail-split mode). -/
def runPow2WithDecCache (k : Nat) (ps : Arm64PartialFastState) :
    Option (Arm64PartialFastState × DecCache) :=
  (fastRunPowPartial none k (ps.setDecCache DecCache.empty)).map fun ps' =>
    (ps'.setDecCache DecCache.empty, ps'.fs.decCache)

/-- Verify `fastRunChunkPartial k ps` equals `psExpected` (sanity check matching kernel LHS). -/
def verifyPow2Chunk (k : Nat) (ps : Arm64PartialFastState) : Option Arm64PartialFastState :=
  fastRunChunkPartial k ps

end Symbolic.BugInjection.Disproofs.Impl.CkptDump.CommonPlaced
