/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Lean.Data.Json
import Arm64.Trusted.ISA.Semantics
import Std.Data.HashMap

/-!
# SVE / SVE2 Batch Differential Evaluation CLI (`Arm64.Testing.Harness.SveEvalCli`)

- **Layer / Role**: Untrusted ISA test harness (`Lib::Testing`, `Role::Test`).
- **Purpose & Key Exports**: Provides `--eval-sve` batch execution of ARMv9 SVE / SVE2 test cases
  against the trusted Lean ISA semantics (`Arm64.decode`, `Arm64.execInstPure`, `Arm64.SveState`)
  at arbitrary architectural vector lengths (`VL = 16B, 32B, ..., 256B`). Uses the exact same
  three-region virtual memory map (`0x100000` RX code, `0x200000` RW data, `0x300000` RW stack with
  `SP = 0x308000`) as the freestanding QEMU AArch64 SVE2 runner in `tools/run-trusted-tests`.
- **Key Exports**:
  - `Arm64.Testing.Harness.SveEvalCli.evalSveTestCase`
  - `Arm64.Testing.Harness.SveEvalCli.runEvalSve`
-/

namespace Arm64.Testing.Harness.SveEvalCli

open Lean
open Arm64

private def sveCodeBase : BitVec 64 := 0x00100000#64
private def sveCodeSize : UInt64 := 0x10000
private def sveDataBase : BitVec 64 := 0x00200000#64
private def sveDataSize : UInt64 := 0x10000
private def sveStackBase : BitVec 64 := 0x00300000#64
private def sveStackSize : UInt64 := 0x10000
private def sveInitSp : BitVec 64 := 0x00308000#64
private def sveExitPc : BitVec 64 := 0x00dead00#64

private def hexDigitChar (n : Nat) : Char :=
  match n with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

private def hexNibble? (c : Char) : Option Nat :=
  if '0' ≤ c && c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c && c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c && c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

private def hex64 (bv : BitVec 64) : String := Id.run do
  let mut n := bv.toNat
  let mut chars : List Char := []
  for _ in [0:16] do
    chars := hexDigitChar (n % 16) :: chars
    n := n / 16
  return "0x" ++ String.ofList chars

private def hex32Raw (bv : BitVec 32) : String := Id.run do
  let mut n := bv.toNat
  let mut chars : List Char := []
  for _ in [0:8] do
    chars := hexDigitChar (n % 16) :: chars
    n := n / 16
  return String.ofList chars

private def parseNat (j : Json) : Nat :=
  match j.getNat? with
  | .ok n => n
  | .error _ =>
    match j.getStr? with
    | .ok s =>
      let s := s.trimAscii.toString
      if s.startsWith "0x" || s.startsWith "0X" then
        (s.drop 2).toString.toList.foldl (fun acc c =>
          acc * 16 + (hexNibble? c).getD 0) 0
      else
        s.toNat?.getD 0
    | .error _ => 0

private def parseHexBytes (raw : String) : Array UInt8 := Id.run do
  let s := raw.trimAscii.toString
  let body := if s.startsWith "0x" || s.startsWith "0X" then (s.drop 2).toString else s
  let chars := body.toList.toArray
  let count := chars.size / 2
  let mut out := Array.mkEmpty count
  for i in [0:count] do
    let hi := (hexNibble? chars[2 * i]!).getD 0
    let lo := (hexNibble? chars[2 * i + 1]!).getD 0
    out := out.push ((hi * 16 + lo).toUInt8)
  return out

private def bytesToHex (bs : Array UInt8) : String := Id.run do
  let mut chars : List Char := []
  for b in bs do
    let v := b.toNat
    chars := hexDigitChar (v % 16) :: hexDigitChar (v / 16) :: chars
  return String.ofList chars.reverse

private def hexBytesToBitVec (w : Nat) (bs : Array UInt8) : BitVec w := Id.run do
  let mut acc : Nat := 0
  let mut shift : Nat := 0
  for b in bs do
    acc := acc ||| (b.toNat <<< shift)
    shift := shift + 8
  return BitVec.ofNat w acc

private def bitVecToHexBytes {w : Nat} (bv : BitVec w) (nBytes : Nat) : String := Id.run do
  let mut v := bv.toNat
  let mut chars : List Char := []
  for _ in [0:nBytes] do
    let b := v % 256
    chars := hexDigitChar (b % 16) :: hexDigitChar (b / 16) :: chars
    v := v / 256
  return String.ofList chars.reverse

private def pstateToBits4 (ps : PState) : Nat :=
  (if ps.n then 8 else 0) +
  (if ps.z then 4 else 0) +
  (if ps.c then 2 else 0) +
  (if ps.v then 1 else 0)

private def buildInitialMem (words : Array (BitVec 32))
    (memInit : Array (BitVec 64 × Array UInt8)) : Mem Unit := Id.run do
  let mut codeBytes := ByteArray.emptyWithCapacity (words.size * 4)
  for w in words do
    codeBytes := codeBytes.push (w.extractLsb' 0 8).toNat.toUInt8
    codeBytes := codeBytes.push (w.extractLsb' 8 8).toNat.toUInt8
    codeBytes := codeBytes.push (w.extractLsb' 16 8).toNat.toUInt8
    codeBytes := codeBytes.push (w.extractLsb' 24 8).toNat.toUInt8
  let mut initMap : Std.HashMap UInt64 UInt8 := {}
  for (baseAddr, bytes) in memInit do
    for i in [0:bytes.size] do
      let a := UInt64.ofBitVec (baseAddr + BitVec.ofNat 64 i)
      initMap := initMap.insert a bytes[i]!
  let codeStart := UInt64.ofBitVec sveCodeBase
  let codeEnd := codeStart + sveCodeSize
  let dataStart := UInt64.ofBitVec sveDataBase
  let dataEnd := dataStart + sveDataSize
  let stackStart := UInt64.ofBitVec sveStackBase
  let stackEnd := stackStart + sveStackSize
  return ⟨fun addr =>
    let a := UInt64.ofBitVec addr
    if a >= codeStart && a < codeEnd then
      let off := (a - codeStart).toNat
      let b : BitVec 8 :=
        if h : off < codeBytes.size then BitVec.ofNat 8 (codeBytes[off].toNat) else 0#8
      some (some (Perm.rx, ()), b)
    else if (a >= dataStart && a < dataEnd) || (a >= stackStart && a < stackEnd) then
      let b : BitVec 8 :=
        match initMap[a]? with
        | some v => BitVec.ofNat 8 v.toNat
        | none   => 0#8
      some (some (Perm.rw, ()), b)
    else
      none⟩

private def execStatusError : ExecStatus → Option String
  | .Running        => none
  | .Halted         => some "halted"
  | .Exited code    => some s!"exited({code})"
  | .Signaled sig   => some s!"signaled({sig})"
  | .Panicked       => some "panicked"
  | .OutOfMemory    => some "out_of_memory"
  | .Exception msg  => some s!"exception({msg})"

private def stepLoop (rem : Nat) (st : CpuState Unit Unit) : CpuState Unit Unit × Option String :=
  match rem with
  | 0 =>
    if st.pc == sveExitPc then (st, none)
    else (st, some "step_limit_exceeded")
  | k + 1 =>
    if st.pc == sveExitPc then
      (st, none)
    else
      match execStatusError st.status with
      | some err => (st, some err)
      | none =>
        if st.pc.toNat % 4 != 0 || !st.mem.canExec st.pc 4 then
          (st, some s!"unmapped_or_unaligned_pc({hex64 st.pc})")
        else
          let word := st.mem.read32 st.pc
          match decode word with
          | none =>
            (st, some s!"decode_error(pc={hex64 st.pc}, word=0x{hex32Raw word})")
          | some inst =>
            stepLoop k (execInstPure inst st)

private def errorResultJson (name : String) (vlBytes : Nat) (msg : String) : Json :=
  Json.mkObj [
    ("name", Json.str name),
    ("vl_bytes", Lean.toJson vlBytes),
    ("gprs", Json.arr #[]),
    ("sp", Json.str (hex64 sveInitSp)),
    ("nzcv", Json.num 0),
    ("fpsr", Json.num 0),
    ("zregs", Json.arr #[]),
    ("pregs", Json.arr #[]),
    ("ffr", Json.str ""),
    ("mem_out", Json.arr #[]),
    ("error", Json.str msg)
  ]

/-- Evaluate a single JSON `SveTestCase` under Lean's trusted ARMv9 SVE/SVE2 ISA semantics
    and return the post-state `SveTestResult` JSON object. -/
public def evalSveTestCase (tc : Json) : Json := Id.run do
  let name := (tc.getObjValAs? String "name").toOption.getD "unnamed"
  let vlBytes := parseNat ((tc.getObjVal? "vl_bytes").toOption.getD (Json.num 16))
  if vlBytes < 16 || vlBytes > 256 || vlBytes % 16 != 0 then
    return errorResultJson name vlBytes s!"invalid vl_bytes={vlBytes} (must be multiple of 16 in 16..256)"
  let plBytes := vlBytes / 8
  let vlLen : BitVec 4 := BitVec.ofNat 4 (vlBytes / 16 - 1)
  let maxSteps :=
    match (tc.getObjVal? "max_steps").toOption with
    | some j => parseNat j
    | none   => 2000

  let wordsJson := (tc.getObjValAs? (Array Json) "words").toOption.getD #[]
  let words : Array (BitVec 32) := wordsJson.map fun w => BitVec.ofNat 32 (parseNat w)

  let mut memInit : Array (BitVec 64 × Array UInt8) := #[]
  if let .ok arr := tc.getObjValAs? (Array Json) "mem_init" then
    for item in arr do
      if let .ok pair := item.getArr? then
        if pair.size >= 2 then
          let addr := BitVec.ofNat 64 (parseNat pair[0]!)
          let hexStr := (pair[1]!.getStr?).toOption.getD ""
          memInit := memInit.push (addr, parseHexBytes hexStr)

  let mut memWatch : Array (BitVec 64 × Nat) := #[]
  if let .ok arr := tc.getObjValAs? (Array Json) "mem_watch" then
    for item in arr do
      if let .ok pair := item.getArr? then
        if pair.size >= 2 then
          let addr := BitVec.ofNat 64 (parseNat pair[0]!)
          let len := parseNat pair[1]!
          memWatch := memWatch.push (addr, len)

  let nzcv := parseNat ((tc.getObjVal? "nzcv").toOption.getD (Json.num 0))

  let mut st : CpuState Unit Unit := {
    pc := sveCodeBase
    sp := sveInitSp
    pstate := PState.ofBits4 (BitVec.ofNat 4 nzcv)
    fpsr := 0#32
    mem := buildInitialMem words memInit
    sve := SveState.ofVlLen vlLen
    status := .Running
    os := ()
  }

  -- X30 = exit return sentinel; apply initial X0..X29 overrides.
  st := st.writeReg64 (.gpr 30#5) sveExitPc
  if let .ok arr := tc.getObjValAs? (Array Json) "gprs" then
    for item in arr do
      if let .ok pair := item.getArr? then
        if pair.size >= 2 then
          let idx := parseNat pair[0]!
          let val := BitVec.ofNat 64 (parseNat pair[1]!)
          if idx < 30 then
            st := st.writeReg64 (.gpr (BitVec.ofNat 5 idx)) val

  -- Apply initial Z0..Z31 overrides (little-endian hex byte strings).
  if let .ok arr := tc.getObjValAs? (Array Json) "zregs" then
    for item in arr do
      if let .ok pair := item.getArr? then
        if pair.size >= 2 then
          let idx := parseNat pair[0]!
          let hexStr := (pair[1]!.getStr?).toOption.getD ""
          if idx < 32 then
            let bs := parseHexBytes hexStr
            st := st.writeZReg (BitVec.ofNat 5 idx) (hexBytesToBitVec 2048 bs)

  -- Apply initial P0..P15 overrides (little-endian hex byte strings).
  if let .ok arr := tc.getObjValAs? (Array Json) "pregs" then
    for item in arr do
      if let .ok pair := item.getArr? then
        if pair.size >= 2 then
          let idx := parseNat pair[0]!
          let hexStr := (pair[1]!.getStr?).toOption.getD ""
          if idx < 16 then
            let bs := parseHexBytes hexStr
            st := st.writePReg (BitVec.ofNat 4 idx) (hexBytesToBitVec 256 bs)

  -- Apply initial FFR (little-endian hex byte string).
  if let .ok ffrStr := tc.getObjValAs? String "ffr" then
    if !ffrStr.isEmpty then
      let bs := parseHexBytes ffrStr
      st := st.writeFfr (hexBytesToBitVec 256 bs)

  let (finalSt, errOpt) := stepLoop maxSteps st

  let mut gprsOut : Array Json := Array.mkEmpty 30
  for i in [0:30] do
    gprsOut := gprsOut.push (Json.str (hex64 (finalSt.readReg64 (.gpr (BitVec.ofNat 5 i)))))

  let mut zregsOut : Array Json := Array.mkEmpty 32
  for i in [0:32] do
    let zv := finalSt.readZReg (BitVec.ofNat 5 i)
    zregsOut := zregsOut.push (Json.str (bitVecToHexBytes zv vlBytes))

  let mut pregsOut : Array Json := Array.mkEmpty 16
  for i in [0:16] do
    let pv := finalSt.readPReg (BitVec.ofNat 4 i)
    pregsOut := pregsOut.push (Json.str (bitVecToHexBytes pv plBytes))

  let ffrOut := bitVecToHexBytes finalSt.readFfr plBytes

  let mut memOut : Array Json := Array.mkEmpty memWatch.size
  for (addr, len) in memWatch do
    let mut bs : Array UInt8 := Array.mkEmpty len
    for i in [0:len] do
      let b := finalSt.mem.read8 (addr + BitVec.ofNat 64 i)
      bs := bs.push b.toNat.toUInt8
    memOut := memOut.push (Json.str (bytesToHex bs))

  let errJson := match errOpt with
    | some msg => Json.str msg
    | none     => Json.null

  return Json.mkObj [
    ("name", Json.str name),
    ("vl_bytes", Lean.toJson vlBytes),
    ("gprs", Json.arr gprsOut),
    ("sp", Json.str (hex64 finalSt.sp)),
    ("nzcv", Lean.toJson (pstateToBits4 finalSt.pstate)),
    ("fpsr", Lean.toJson (finalSt.fpsr &&& fpsrMask).toNat),
    ("zregs", Json.arr zregsOut),
    ("pregs", Json.arr pregsOut),
    ("ffr", Json.str ffrOut),
    ("mem_out", Json.arr memOut),
    ("error", errJson)
  ]

/-- CLI entry point for `diff_eval --eval-sve [path]`.
    Accepts either a JSON array of `SveTestCase` objects (printing a JSON array of results) or
    newline-delimited JSON objects (printing one JSON result per line). -/
public def runEvalSve (input : String) : IO UInt32 := do
  let trimmed := input.trimAscii.toString
  if trimmed.isEmpty then
    IO.println "[]"
    return 0
  if trimmed.startsWith "[" then
    match Json.parse trimmed with
    | .error err =>
      IO.eprintln s!"Failed to parse SVE JSON array: {err}"
      return 1
    | .ok j =>
      match j.getArr? with
      | .ok arr =>
        let results := arr.map evalSveTestCase
        IO.println (Json.arr results).compress
        return 0
      | .error err =>
        IO.eprintln s!"Expected JSON array of SVE test cases: {err}"
        return 1
  else
    for rawLine in input.splitOn "\n" do
      let line := rawLine.trimAscii.toString
      if !line.isEmpty then
        match Json.parse line with
        | .error err =>
          IO.eprintln s!"Failed to parse SVE NDJSON line: {err}"
          return 1
        | .ok j =>
          IO.println (evalSveTestCase j).compress
    return 0

end Arm64.Testing.Harness.SveEvalCli
