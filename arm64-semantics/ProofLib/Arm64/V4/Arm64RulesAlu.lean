/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.ISA.Syntax
public import ProofLib.Arm64.V4.Arm64L0Machine

import Arm64.Trusted.ISA.Eval
import Arm64.Trusted.Linux.Effects
import ProofLib.Core.V4.Core.Eval
import ProofLib.Core.V4.WP.Algebra
import ProofLib.BV.BitOpsEval
import ProofLib.Effects.Theory
import ProofLib.Logic.Core

/-!
# AArch64 L0 → L1 Rules: Pure ALU, Shifts, Bitfields, Multiply/Divide, `MRS TPIDR_EL0`, & `Arm64Raw` Islands (`ProofLib.Arm64.V4.Arm64RulesAlu`)

Provides the kernel-reducible Cert 1 instruction checker `checkArm64AluInsn` and its dual-mode
(`.erased` + `.traced`) soundness theorem `checkArm64AluInsn_sound` for non-flag-setting AArch64
register-to-register ALU instructions, bitfields/extracts, wide moves, 1/2/3-source data-processing
operations, architectural no-ops, `MRS Xt, TPIDR_EL0`, and all 12 pure `Arm64Raw` islands.

- **Layer / Role**: AArch64 V4 L0 → L1 rule sub-module (`prooflib-arm64`, `Role::Proof`, `0 TCB`).
- **Key Exports**: `checkArm64AluInsn`, `checkArm64AluInsn_sound`.
-/

namespace ProofLib.Arm64.V4

open ProofLib.V4
open ProofLib.V4.L1
open _root_.Arm64

public section

/-! ## 1. Canonical Pure-Op Builder & Kernel-Reducible Checker (`checkArm64AluInsn`) -/

/-- True when `r` encodes the zero register (`XZR`/`WZR`, including `.gpr 31#5`). -/
@[expose] def arm64IsZr : Reg → Bool
  | .xzr => true
  | .gpr idx => idx == 31#5
  | .sp => false

/-- SSA reference during canonical pure-op construction: either an existing pre-instruction
    environment index `orig v` or the `idx`-th pushed result `pushed idx` (0-based). -/
inductive AluRef where
  | orig (v : VarId)
  | pushed (idx : Nat)
  deriving Repr

@[expose] section
deriving instance DecidableEq for AluRef
end

/-- Convert an `AluRef` into a concrete De Bruijn `VarId` at push depth `depth`. -/
@[expose] def AluRef.toVar (depth : Nat) : AluRef → VarId
  | .orig v => v + depth
  | .pushed idx => depth - 1 - idx

/-- Append one `Op.pure` instruction onto `ops`, returning the updated op list and a reference
    to its freshly pushed SSA result. -/
@[expose] def aluEmit (ops : List Op) (pop : CorePureOp) (args : List AluRef) :
    List Op × AluRef :=
  let d := ops.length
  (ops ++ [.pure pop (args.map (AluRef.toVar d))], .pushed d)

/-- Read an architectural register operand `r` at scalar width `w`, optionally permitting `SP`.
    Zero registers materialize `.const w 0`; `W64` registers reuse their existing SSA variable;
    narrower widths emit `.trunc .w64 w`. -/
@[expose] def aluReadReg (w : W) (allowSp : Bool) (r : Reg) (locMap : LocMap Arm64Loc)
    (ops : List Op) : Option (List Op × AluRef) :=
  if arm64IsZr r then
    some (aluEmit ops (.const w (BitVec.ofNat w.bits 0)) [])
  else
    let loc? := if allowSp then arm64RegOrSpLoc? r else arm64GprLoc? r
    match loc? with
    | none => none
    | some loc =>
        match @LocMap.lookup Arm64Loc arm64LocDecEq locMap loc with
        | none => none
        | some v =>
            match w with
            | .w64 => some (ops, .orig v)
            | .w8 | .w16 | .w32 => some (aluEmit ops (.trunc .w64 w) [.orig v])

/-- Apply an architectural shifted-register shift (`LSL`/`LSR`/`ASR`/`ROR`) at scalar width `w`. -/
@[expose] def aluApplyShift (w : W) (ops : List Op) (val : AluRef)
    (sh : ShiftType) (amt : Nat) : List Op × AluRef :=
  if amt == 0 then
    (ops, val)
  else
    let (ops, shV) := aluEmit ops (.const w (BitVec.ofNat w.bits amt)) []
    let bop : BinOp := match sh with
      | .LSL => .shl
      | .LSR => .lshr
      | .ASR => .ashr
      | .ROR => .ror
    aluEmit ops (.bin bop w) [val, shV]

/-- Read and sign- or zero-extend register `r` according to `ext` into width `dstW`. -/
@[expose] def aluExtendReg (dstW : W) (r : Reg) (ext : ExtendType)
    (locMap : LocMap Arm64Loc) (ops : List Op) : Option (List Op × AluRef) :=
  let (srcW, signed) : W × Bool := match ext with
    | .UXTB => (.w8, false)
    | .UXTH => (.w16, false)
    | .UXTW => (.w32, false)
    | .UXTX => (dstW, false)
    | .SXTB => (.w8, true)
    | .SXTH => (.w16, true)
    | .SXTW => (.w32, true)
    | .SXTX => (dstW, true)
  match aluReadReg srcW false r locMap ops with
  | none => none
  | some (ops, raw) =>
      if arm64WEq srcW dstW then
        some (ops, raw)
      else if signed then
        some (aluEmit ops (.sext srcW dstW) [raw])
      else
        some (aluEmit ops (.zext srcW dstW) [raw])

/-- Widen a `W32` result to 64 bits via `.zext .w32 .w64` so the top of the SSA stack always has
    type `.int .w64`, matching `Arm64Loc.x`. -/
@[expose] def aluFinishGpr (w : RegWidth) (ops : List Op) (res : AluRef) : List Op :=
  match w with
  | .W32 => (aluEmit ops (.zext .w32 .w64) [res]).1
  | .W64 => ops

/-- Emit canonical non-flag-setting logical op (`AND`/`BIC`/`ORR`/`ORN`/`EOR`/`EON`) on `lhs`, `rhs`. -/
@[expose] def aluLogicalCombine (w : RegWidth) (op : LogicalOp) (ops : List Op)
    (lhs rhs : AluRef) : Option (List Op) :=
  let iw := arm64RegWidthToW w
  match op with
  | .AND => some (aluFinishGpr w (aluEmit ops (.bin .and iw) [lhs, rhs]).1 (aluEmit ops (.bin .and iw) [lhs, rhs]).2)
  | .ORR => some (aluFinishGpr w (aluEmit ops (.bin .or iw) [lhs, rhs]).1 (aluEmit ops (.bin .or iw) [lhs, rhs]).2)
  | .EOR => some (aluFinishGpr w (aluEmit ops (.bin .xor iw) [lhs, rhs]).1 (aluEmit ops (.bin .xor iw) [lhs, rhs]).2)
  | .BIC =>
      let (ops, nr) := aluEmit ops (.un .not iw) [rhs]
      let (ops, res) := aluEmit ops (.bin .and iw) [lhs, nr]
      some (aluFinishGpr w ops res)
  | .ORN =>
      let (ops, nr) := aluEmit ops (.un .not iw) [rhs]
      let (ops, res) := aluEmit ops (.bin .or iw) [lhs, nr]
      some (aluFinishGpr w ops res)
  | .EON =>
      let (ops, nr) := aluEmit ops (.un .not iw) [rhs]
      let (ops, res) := aluEmit ops (.bin .xor iw) [lhs, nr]
      some (aluFinishGpr w ops res)
  | .ANDS | .BICS => none

/-- Emit canonical pure op list for `UBFM` / `SBFM` bitfield instructions (`W32` & `W64`). -/
@[expose] def aluBitfieldOps (w : RegWidth) (op : BitfieldOp) (rn : Reg)
    (immr imms : Nat) (locMap : LocMap Arm64Loc) : Option (List Op) :=
  let iw := arm64RegWidthToW w
  let N := iw.bits
  let r := immr % N
  let s := imms % N
  match op with
  | .BFM => none
  | .UBFM =>
      match aluReadReg iw false rn locMap [] with
      | none => none
      | some (ops, src) =>
          if s + 1 == N then
            let (ops, shV) := aluEmit ops (.const iw (BitVec.ofNat iw.bits r)) []
            let (ops, res) := aluEmit ops (.bin .lshr iw) [src, shV]
            some (aluFinishGpr w ops res)
          else if r > s && s + 1 == r then
            let (ops, shV) := aluEmit ops (.const iw (BitVec.ofNat iw.bits (N - r))) []
            let (ops, res) := aluEmit ops (.bin .shl iw) [src, shV]
            some (aluFinishGpr w ops res)
          else if s ≥ r then
            let len := s - r + 1
            let mask := BitVec.ofNat iw.bits (Nat.shiftLeft 1 len - 1)
            let (ops, base) :=
              if r == 0 then (ops, src)
              else
                let (ops, shV) := aluEmit ops (.const iw (BitVec.ofNat iw.bits r)) []
                aluEmit ops (.bin .lshr iw) [src, shV]
            let (ops, mV) := aluEmit ops (.const iw mask) []
            let (ops, res) := aluEmit ops (.bin .and iw) [base, mV]
            some (aluFinishGpr w ops res)
          else
            let len := s + 1
            let pos := N - r
            let mask := BitVec.ofNat iw.bits (Nat.shiftLeft 1 len - 1)
            let (ops, mV) := aluEmit ops (.const iw mask) []
            let (ops, masked) := aluEmit ops (.bin .and iw) [src, mV]
            let (ops, pV) := aluEmit ops (.const iw (BitVec.ofNat iw.bits pos)) []
            let (ops, res) := aluEmit ops (.bin .shl iw) [masked, pV]
            some (aluFinishGpr w ops res)
  | .SBFM =>
      match aluReadReg iw false rn locMap [] with
      | none => none
      | some (ops, src) =>
          if s + 1 == N then
            let (ops, shV) := aluEmit ops (.const iw (BitVec.ofNat iw.bits r)) []
            let (ops, res) := aluEmit ops (.bin .ashr iw) [src, shV]
            some (aluFinishGpr w ops res)
          else
            let shlAmt := N - 1 - s
            let ashrAmt := if s ≥ r then N - (s - r + 1) else r - s - 1
            let (ops, lV) := aluEmit ops (.const iw (BitVec.ofNat iw.bits shlAmt)) []
            let (ops, shifted) := aluEmit ops (.bin .shl iw) [src, lV]
            let (ops, rV) := aluEmit ops (.const iw (BitVec.ofNat iw.bits ashrAmt)) []
            let (ops, res) := aluEmit ops (.bin .ashr iw) [shifted, rV]
            some (aluFinishGpr w ops res)

/-- Emit canonical pure op list for `BFM` (`BFI` / `BFXIL`) bitfield insert (`W32` & `W64`). -/
@[expose] def aluBfmOps (w : RegWidth) (rd rn : Reg)
    (immr imms : Nat) (locMap : LocMap Arm64Loc) : Option (List Op) :=
  let iw := arm64RegWidthToW w
  let N := iw.bits
  let r := immr % N
  let s := imms % N
  match aluReadReg iw false rd locMap [] with
  | none => none
  | some (ops, dst) =>
      match aluReadReg iw false rn locMap ops with
      | none => none
      | some (ops, src) =>
          if s ≥ r then
            let len := s - r + 1
            let (ops, shifted) :=
              if r == 0 then (ops, src)
              else
                let (ops, shV) := aluEmit ops (.const iw (BitVec.ofNat iw.bits r)) []
                aluEmit ops (.bin .lshr iw) [src, shV]
            let (ops, res) := aluEmit ops (.insertBits iw 0 len) [dst, shifted]
            some (aluFinishGpr w ops res)
          else
            let len := s + 1
            let pos := N - r
            let (ops, res) := aluEmit ops (.insertBits iw pos len) [dst, src]
            some (aluFinishGpr w ops res)

/-- Emit canonical pure op list for `EXTR` (and `ROR #k` when `rn = rm`). -/
@[expose] def aluExtrOps (w : RegWidth) (rn rm : Reg) (lsb : Nat)
    (locMap : LocMap Arm64Loc) : Option (List Op) :=
  let iw := arm64RegWidthToW w
  let N := iw.bits
  let k := lsb % N
  if k == 0 then
    match aluReadReg iw false rm locMap [] with
    | none => none
    | some (ops, m) =>
        let (ops, c0) := aluEmit ops (.const iw (BitVec.ofNat iw.bits 0)) []
        let (ops, res) := aluEmit ops (.bin .ror iw) [m, c0]
        some (aluFinishGpr w ops res)
  else if rn == rm then
    match aluReadReg iw false rn locMap [] with
    | none => none
    | some (ops, n) =>
        let (ops, cK) := aluEmit ops (.const iw (BitVec.ofNat iw.bits k)) []
        let (ops, res) := aluEmit ops (.bin .ror iw) [n, cK]
        some (aluFinishGpr w ops res)
  else
    match aluReadReg iw false rn locMap [] with
    | none => none
    | some (ops, n) =>
        match aluReadReg iw false rm locMap ops with
        | none => none
        | some (ops, m) =>
            let (ops, cK) := aluEmit ops (.const iw (BitVec.ofNat iw.bits k)) []
            let (ops, lo) := aluEmit ops (.bin .lshr iw) [m, cK]
            let (ops, cNK) := aluEmit ops (.const iw (BitVec.ofNat iw.bits (N - k))) []
            let (ops, hi) := aluEmit ops (.bin .shl iw) [n, cNK]
            let (ops, res) := aluEmit ops (.bin .or iw) [lo, hi]
            some (aluFinishGpr w ops res)

/-- Emit canonical pure op list for 1-source bit ops (`RBIT`, `REV`, `REV32`, `REV16`, `CLZ`). -/
@[expose] def aluDataProc1Ops (w : RegWidth) (op : DataProc1Op) (rn : Reg)
    (locMap : LocMap Arm64Loc) : Option (List Op) :=
  let iw := arm64RegWidthToW w
  match aluReadReg iw false rn locMap [] with
  | none => none
  | some (ops, v) =>
      match op with
      | .RBIT =>
          let (ops, res) := aluEmit ops (.un .rbit iw) [v]
          some (aluFinishGpr w ops res)
      | .CLZ =>
          let (ops, res) := aluEmit ops (.un .clz iw) [v]
          some (aluFinishGpr w ops res)
      | .REV =>
          let (ops, res) := aluEmit ops (.un .bswap iw) [v]
          some (aluFinishGpr w ops res)
      | .REV32 =>
          match w with
          | .W32 =>
              let (ops, res) := aluEmit ops (.un .bswap .w32) [v]
              some (aluFinishGpr .W32 ops res)
          | .W64 =>
              let (ops, lo32) := aluEmit ops (.trunc .w64 .w32) [v]
              let (ops, loSw) := aluEmit ops (.un .bswap .w32) [lo32]
              let (ops, c32) := aluEmit ops (.const .w64 32#64) []
              let (ops, hi64) := aluEmit ops (.bin .lshr .w64) [v, c32]
              let (ops, hi32) := aluEmit ops (.trunc .w64 .w32) [hi64]
              let (ops, hiSw) := aluEmit ops (.un .bswap .w32) [hi32]
              let (ops, loExt) := aluEmit ops (.zext .w32 .w64) [loSw]
              let (ops, hiExt) := aluEmit ops (.zext .w32 .w64) [hiSw]
              let (ops, res) := aluEmit ops (.insertBits .w64 32 32) [loExt, hiExt]
              some (aluFinishGpr .W64 ops res)
      | .REV16 =>
          let maskVal : BitVec iw.bits := BitVec.ofNat iw.bits 0x00ff00ff00ff00ff
          let (ops, mask) := aluEmit ops (.const iw maskVal) []
          let (ops, eight) := aluEmit ops (.const iw (BitVec.ofNat iw.bits 8)) []
          let (ops, loB) := aluEmit ops (.bin .and iw) [v, mask]
          let (ops, loShl) := aluEmit ops (.bin .shl iw) [loB, eight]
          let (ops, hiShr) := aluEmit ops (.bin .lshr iw) [v, eight]
          let (ops, hiB) := aluEmit ops (.bin .and iw) [hiShr, mask]
          let (ops, res) := aluEmit ops (.bin .or iw) [loShl, hiB]
          some (aluFinishGpr w ops res)
      | .CLS => none

/-- Pure 128-bit constant produced by modified-immediate `MOVI` encodings (`immh = 0`, even `opc`)
    that do not read `rd`: `.8b`/`.16b`, `.1d`/`.2d`, `.2s`/`.4s`, and `.4h`/`.8h`. -/
@[expose] public def simdModImmConst? (q op : Bool) (immh : BitVec 4) (immb : BitVec 3)
    (opc : BitVec 5) (rn : VReg) : Option (BitVec 128) :=
  if immh != 0#4 || opc.getLsbD 0 then
    none
  else
    let imm8 : BitVec 8 := immb ++ rn
    let cmode := opc.extractLsb' 1 4
    let toVec128 (d64 : BitVec 64) : BitVec 128 :=
      if q then d64 ++ d64 else d64.zeroExtend 128
    if !op && cmode == 0b1110#4 then
      some (toVec128 (imm8 ++ imm8 ++ imm8 ++ imm8 ++ imm8 ++ imm8 ++ imm8 ++ imm8))
    else if op && cmode == 0b1110#4 then
      let b (i : Nat) : BitVec 8 := if imm8.getLsbD i then 0xff#8 else 0x00#8
      some (toVec128 (b 7 ++ b 6 ++ b 5 ++ b 4 ++ b 3 ++ b 2 ++ b 1 ++ b 0))
    else if !op && (cmode &&& 0b1001#4) == 0b0000#4 then
      let sh := (cmode.extractLsb' 1 2).toNat * 8
      let w32 : BitVec 32 := (imm8.zeroExtend 32) <<< sh
      some (toVec128 (w32 ++ w32))
    else if !op && (cmode &&& 0b1101#4) == 0b1000#4 then
      let sh := (cmode.extractLsb' 1 1).toNat * 8
      let h16 : BitVec 16 := (imm8.zeroExtend 16) <<< sh
      some (toVec128 (h16 ++ h16 ++ h16 ++ h16))
    else
      none

/-- Shared GPR-destination checker for non-flag-setting ALU instructions:
    - accepts `ops = []` when `rd` is `XZR`/`WZR` (architectural no-op);
    - rejects `rd = .sp` (handled by `Arm64RulesMem`);
    - checks `PreservedMap` and `retAddrDisjoint`, verifies `ops == expOps`, and binds `dst ↦ 0`. -/
@[expose] def arm64AluGprCheck (cc : CallConv Arm64Loc) (rd : Reg) (st : Arm64StepState)
    (ops : List Op) (expOps? : Option (List Op)) : Option Arm64StepState :=
  if arm64IsZr rd then
    if arm64OpsEq ops [] then some st else none
  else
    match arm64GprLoc? rd with
    | none => none
    | some dst =>
        if !@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap dst &&
            @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [dst] then
          match expOps? with
          | none => none
          | some expOps =>
              if arm64OpsEq ops expOps then
                some { st with
                  locMap := @LocMap.set Arm64Loc arm64LocDecEq
                    (LocMap.shift st.locMap ops.length) dst 0 }
              else none
        else none

/-- Kernel-reducible specialization of `checkIsaIslandOp arm64IslandSpec` that invokes the
    `@[expose]` AArch64 island classifiers directly without projecting through opaque
    `arm64IslandSpec`. -/
@[expose] def checkArm64IslandOp (lm : LeakModel) (insn : _root_.Arm64.Instr)
    (locMap : LocMap Arm64Loc) (op : Op) : Option (LocMap Arm64Loc) :=
  letI : DecidableEq Arm64Loc := arm64LocDecEq
  match arm64RawClassify insn, op with
  | some (r, inLocs, outLocs), .isaRaw r' argVars =>
      if r == r' && Arm64Loc.eligibleIslandLocs inLocs && Arm64Loc.eligibleIslandLocs outLocs then
        match arm64RawTable r, resolveLocs locMap inLocs with
        | some (_eff, timing, retTys), some expectedArgs =>
            if argVars == expectedArgs && outLocs.length == retTys.length then
              match lm, timing with
              | .traced, .varTime => none
              | _, _ => some (LocMap.pushLocs locMap outLocs)
            else none
        | _, _ => none
      else none
  | _, _ => none

/-- Decode pure constant `MOVI` encodings lowered directly to `.pure (.const128 c) []`:
    - `MOVI Vd.2D, #0` (`q = true, op = true, immh = 0#4, immb = 0#3, opc = 0x1c#5, rn = 0#5`) → `0#128`;
    - `MOVI Vd.16B, #imm8` (`q = true, op = false, immh = 0#4, opc = 0x1c#5`, `imm8 = immb ++ rn`)
      → 16-byte broadcast matching `Arm64.execInstPure`. -/
@[expose] def arm64MoviConst? (q op : Bool) (immh : BitVec 4) (immb : BitVec 3)
    (opc : BitVec 5) (rn : VReg) : Option (BitVec 128) :=
  if q && op && (immh == 0#4) && (immb == 0#3) && (opc == 0x1c#5) && (rn == 0#5) then
    some 0#128
  else if q && !op && (immh == 0#4) && (opc == 0x1c#5) then
    let imm8 : BitVec 8 := immb ++ rn
    let d64 : BitVec 64 := imm8 ++ imm8 ++ imm8 ++ imm8 ++ imm8 ++ imm8 ++ imm8 ++ imm8
    some (d64 ++ d64)
  else
    none

/-- Replicate an 8-bit immediate across all 16 byte lanes of a 128-bit vector
    (`MOVI Vd.16B, #imm8`), matching `Arm64.execInstPure`'s `d64 ++ d64` construction. -/
@[expose] def rep16Byte (b : BitVec 8) : BitVec 128 :=
  let d64 : BitVec 64 := b ++ b ++ b ++ b ++ b ++ b ++ b ++ b
  d64 ++ d64

/-- Decode pure constant AdvSIMD modified-immediate encodings (`MOVI`, `MVNI`, and in `.erased`
    mode vector `FMOV #imm8`) from `Instr.simdImmShift` with `immh = 0` into their exact 128-bit
    vector register value. Returns `none` for read-modify-write forms (`ORR`/`BIC`), `UNDEFINED`
    encodings, and (in `.traced` mode) variable-time vector `FMOV #imm8`. -/
@[expose] def arm64SimdModImmConst? (lm : LeakModel) (q op : Bool)
    (immb : BitVec 3) (opc : BitVec 5) (rn : VReg) : Option (BitVec 128) :=
  if opc.getLsbD 0 then
    none
  else
    let imm8 : BitVec 8 := immb ++ rn
    let cmode := opc.extractLsb' 1 4
    let packQ (d64 : BitVec 64) : BitVec 128 := if q then d64 ++ d64 else d64.zeroExtend 128
    if !op && cmode == 0b1110#4 then
      some (packQ (imm8 ++ imm8 ++ imm8 ++ imm8 ++ imm8 ++ imm8 ++ imm8 ++ imm8))
    else if op && cmode == 0b1110#4 then
      let b (i : Nat) : BitVec 8 := if imm8.getLsbD i then 0xff#8 else 0x00#8
      some (packQ (b 7 ++ b 6 ++ b 5 ++ b 4 ++ b 3 ++ b 2 ++ b 1 ++ b 0))
    else if !op && (cmode &&& 0b1001#4) == 0b0000#4 then
      let sh := (cmode.extractLsb' 1 2).toNat * 8
      let w32 : BitVec 32 := (imm8.zeroExtend 32) <<< sh
      some (packQ (w32 ++ w32))
    else if !op && (cmode &&& 0b1101#4) == 0b1000#4 then
      let sh := (cmode.extractLsb' 1 1).toNat * 8
      let h16 : BitVec 16 := (imm8.zeroExtend 16) <<< sh
      some (packQ (h16 ++ h16 ++ h16 ++ h16))
    else if !op && (cmode &&& 0b1110#4) == 0b1100#4 then
      some (packQ (AsmCore.advSimdExpandImm op cmode imm8))
    else if op && ((cmode &&& 0b1001#4) == 0b0000#4 || (cmode &&& 0b1101#4) == 0b1000#4 ||
        (cmode &&& 0b1110#4) == 0b1100#4) then
      some (packQ (~~~(AsmCore.advSimdExpandImm op cmode imm8)))
    else if cmode == 0b1111#4 && (!op || q) then
      match lm with
      | .erased => some (packQ (AsmCore.advSimdExpandImm op cmode imm8))
      | .traced => none
    else
      none

/-- Kernel-reducible Cert 1 checker for AArch64 pure ALU, shift, bitfield/extract, wide-move,
    multiply/divide, AdvSIMD modified-immediate constants, architectural no-op,
    `MRS Xt, TPIDR_EL0`, and pure `Arm64Raw` island instructions. -/
@[expose] def checkArm64AluInsn (lm : LeakModel) (cc : CallConv Arm64Loc)
    (insn : _root_.Arm64.Instr) (st : Arm64StepState) (ops : List Op) :
    Option Arm64StepState :=
  match insn with
  | .nop | .hint _ | .barrier _ _ =>
      if arm64OpsEq ops [] then some st else none
  | .sysReg true 0x5e82#15 rt =>
      arm64AluGprCheck cc rt st ops (some [.pure .tlsBase []])
  | .addSubImm w op rd rn imm12 shift12 =>
      let bop? : Option BinOp := match op with | .ADD => some .add | .SUB => some .sub | _ => none
      match bop? with
      | none => none
      | some bop =>
          let iw := arm64RegWidthToW w
          let exp? :=
            match aluReadReg iw true rn st.locMap [] with
            | none => none
            | some (b, lhs) =>
                let imm64 : BitVec 64 :=
                  if shift12 then (imm12.zeroExtend 64) <<< 12 else imm12.zeroExtend 64
                let (b, rhs) := aluEmit b (.const iw (imm64.truncate iw.bits)) []
                let (b, res) := aluEmit b (.bin bop iw) [lhs, rhs]
                some (aluFinishGpr w b res)
          arm64AluGprCheck cc rd st ops exp?
  | .addSubShift w op rd rn rm sh amt =>
      let bop? : Option BinOp := match op with | .ADD => some .add | .SUB => some .sub | _ => none
      match bop? with
      | none => none
      | some bop =>
          let iw := arm64RegWidthToW w
          let exp? :=
            match aluReadReg iw false rn st.locMap [] with
            | none => none
            | some (b, lhs) =>
                match aluReadReg iw false rm st.locMap b with
                | none => none
                | some (b, rhsRaw) =>
                    let (b, rhs) := aluApplyShift iw b rhsRaw sh amt
                    let (b, res) := aluEmit b (.bin bop iw) [lhs, rhs]
                    some (aluFinishGpr w b res)
          arm64AluGprCheck cc rd st ops exp?
  | .addSubExt w op rd rn rm ext amt =>
      let bop? : Option BinOp := match op with | .ADD => some .add | .SUB => some .sub | _ => none
      let iw := arm64RegWidthToW w
      match bop? with
      | none => none
      | some bop =>
          if decide (amt < iw.bits) then
            let exp? :=
              match aluReadReg iw true rn st.locMap [] with
              | none => none
              | some (b, lhs) =>
                  match aluExtendReg iw rm ext st.locMap b with
                  | none => none
                  | some (b, extV) =>
                      let (b, rhs) := aluApplyShift iw b extV .LSL amt
                      let (b, res) := aluEmit b (.bin bop iw) [lhs, rhs]
                      some (aluFinishGpr w b res)
            arm64AluGprCheck cc rd st ops exp?
          else none
  | .logicalImm w op rd rn mask =>
      match op with
      | .ANDS | .BICS => none
      | _ =>
          let iw := arm64RegWidthToW w
          let exp? :=
            match aluReadReg iw false rn st.locMap [] with
            | none => none
            | some (b, lhs) =>
                let (b, rhs) := aluEmit b (.const iw (mask.truncate iw.bits)) []
                aluLogicalCombine w op b lhs rhs
          arm64AluGprCheck cc rd st ops exp?
  | .logicalShift w op rd rn rm sh amt =>
      match op with
      | .ANDS | .BICS => none
      | _ =>
          let iw := arm64RegWidthToW w
          let exp? :=
            match aluReadReg iw false rn st.locMap [] with
            | none => none
            | some (b, lhs) =>
                match aluReadReg iw false rm st.locMap b with
                | none => none
                | some (b, rhsRaw) =>
                    let (b, rhs) := aluApplyShift iw b rhsRaw sh amt
                    aluLogicalCombine w op b lhs rhs
          arm64AluGprCheck cc rd st ops exp?
  | .dataProc2 w op rd rn rm =>
      let iw := arm64RegWidthToW w
      let bop : BinOp := match op with
        | .UDIV => .udiv
        | .SDIV => .sdiv
        | .LSLV => .shl
        | .LSRV => .lshr
        | .ASRV => .ashr
        | .RORV => .ror
      let exp? :=
        match aluReadReg iw false rn st.locMap [] with
        | none => none
        | some (b, lhs) =>
            match aluReadReg iw false rm st.locMap b with
            | none => none
            | some (b, rhs) =>
                let (b, res) := aluEmit b (.bin bop iw) [lhs, rhs]
                some (aluFinishGpr w b res)
      arm64AluGprCheck cc rd st ops exp?
  | .dataProc3 w op rd rn rm ra =>
      match op with
      | .MADD | .MSUB =>
          let iw := arm64RegWidthToW w
          let bop : BinOp := match op with | .MSUB => .sub | _ => .add
          let exp? :=
            match aluReadReg iw false rn st.locMap [] with
            | none => none
            | some (b, n) =>
                match aluReadReg iw false rm st.locMap b with
                | none => none
                | some (b, m) =>
                    match aluReadReg iw false ra st.locMap b with
                    | none => none
                    | some (b, a) =>
                        let (b, prod) := aluEmit b (.bin .mul iw) [n, m]
                        let (b, res) := aluEmit b (.bin bop iw) [a, prod]
                        some (aluFinishGpr w b res)
          arm64AluGprCheck cc rd st ops exp?
      | .SMADDL | .SMSUBL | .UMADDL | .UMSUBL =>
          match w with
          | .W64 =>
              let signed : Bool := match op with | .SMADDL | .SMSUBL => true | _ => false
              let bop : BinOp := match op with | .SMSUBL | .UMSUBL => .sub | _ => .add
              let extOp : CorePureOp := if signed then .sext .w32 .w64 else .zext .w32 .w64
              let exp? :=
                match aluReadReg .w32 false rn st.locMap [] with
                | none => none
                | some (b, n32) =>
                    match aluReadReg .w32 false rm st.locMap b with
                    | none => none
                    | some (b, m32) =>
                        let (b, n64) := aluEmit b extOp [n32]
                        let (b, m64) := aluEmit b extOp [m32]
                        match aluReadReg .w64 false ra st.locMap b with
                        | none => none
                        | some (b, a64) =>
                            let (b, prod) := aluEmit b (.bin .mul .w64) [n64, m64]
                            let (b, res) := aluEmit b (.bin bop .w64) [a64, prod]
                            some (aluFinishGpr .W64 b res)
              arm64AluGprCheck cc rd st ops exp?
          | .W32 => none
      | .SMULH | .UMULH =>
          match ops with
          | [islOp@(.isaRaw _ _)] =>
              match arm64RawClassify insn with
              | some (_, _, outLocs) =>
                  if @PreservedMap.disjointInReg Arm64Loc arm64LocDecEq st.savedMap outLocs &&
                      @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState outLocs then
                    match checkArm64IslandOp lm insn st.locMap islOp with
                    | some locMap' => some { st with locMap := locMap' }
                    | none => none
                  else none
              | none => none
          | _ =>
              match w with
              | .W64 =>
                  let bop : BinOp := match op with | .SMULH => .mulhS | _ => .mulhU
                  let exp? :=
                    match aluReadReg .w64 false rn st.locMap [] with
                    | none => none
                    | some (b, n) =>
                        match aluReadReg .w64 false rm st.locMap b with
                        | none => none
                        | some (b, m) =>
                            let (b, res) := aluEmit b (.bin bop .w64) [n, m]
                            some (aluFinishGpr .W64 b res)
                  arm64AluGprCheck cc rd st ops exp?
              | .W32 => none
  | .moveWide w op rd imm16 hw =>
      let iw := arm64RegWidthToW w
      let shifted64 : BitVec 64 := (imm16.zeroExtend 64) <<< hw
      let exp? :=
        match op with
        | .MOVZ =>
            let (b, res) := aluEmit [] (.const iw (shifted64.truncate iw.bits)) []
            some (aluFinishGpr w b res)
        | .MOVN =>
            let (b, res) := aluEmit [] (.const iw ((~~~shifted64).truncate iw.bits)) []
            some (aluFinishGpr w b res)
        | .MOVK =>
            if decide (hw + 16 ≤ iw.bits) then
              match aluReadReg iw false rd st.locMap [] with
              | none => none
              | some (b, base) =>
                  let (b, piece) := aluEmit b (.const iw (imm16.zeroExtend iw.bits)) []
                  let (b, res) := aluEmit b (.insertBits iw hw 16) [base, piece]
                  some (aluFinishGpr w b res)
            else none
      arm64AluGprCheck cc rd st ops exp?
  | .bitfield w op rd rn immr imms =>
      let exp? := match op with
        | .BFM => aluBfmOps w rd rn immr imms st.locMap
        | _ => aluBitfieldOps w op rn immr imms st.locMap
      arm64AluGprCheck cc rd st ops exp?
  | .extr w rd rn rm lsb =>
      arm64AluGprCheck cc rd st ops (aluExtrOps w rn rm lsb st.locMap)
  | .dataProc1 w op rd rn =>
      arm64AluGprCheck cc rd st ops (aluDataProc1Ops w op rn st.locMap)
  | .simdImmShift q op immh immb opc rn rd =>
      match (if immh == 0#4 then arm64SimdModImmConst? lm q op immb opc rn else none) with
      | some val =>
          let dst : Arm64Loc := Arm64Loc.ofVReg rd
          if !@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap dst &&
              @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [dst] then
            if arm64OpsEq ops [.pure (.const128 val) []] then
              some { st with
                locMap := @LocMap.set Arm64Loc arm64LocDecEq
                  (LocMap.shift st.locMap 1) dst 0 }
            else none
          else none
      | none =>
          match ops with
          | [islOp] =>
            match arm64RawClassify insn with
            | some (_, _, outLocs) =>
                if @PreservedMap.disjointInReg Arm64Loc arm64LocDecEq st.savedMap outLocs &&
                    @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState outLocs then
                  match checkArm64IslandOp lm insn st.locMap islOp with
                  | some locMap' => some { st with locMap := locMap' }
                  | none => none
                else none
            | none => none
          | _ => none
  | _ =>
      match ops with
      | [op] =>
          match arm64RawClassify insn with
          | some (_, _, outLocs) =>
              if @PreservedMap.disjointInReg Arm64Loc arm64LocDecEq st.savedMap outLocs &&
                  @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState outLocs then
                match checkArm64IslandOp lm insn st.locMap op with
                | some locMap' => some { st with locMap := locMap' }
                | none => none
              else none
          | none => none
      | _ => none

end -- public section

/-! ## 2. Pure-Op Sequence Evaluator & `AluRef` Soundness -/

private def allPureNonDiv : List Op → Bool
  | [] => true
  | .pure pop _ :: rest => !pop.isDiv && allPureNonDiv rest
  | _ => false

private def evalPureOps (symAddr : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) : List Op → List Val → List Val
  | [], env => env
  | .pure pop args :: rest, env =>
      evalPureOps symAddr ab tls rest
        (evalCorePureOp symAddr ab tls pop (envGetList env args) :: env)
  | _ :: rest, env => evalPureOps symAddr ab tls rest env

private theorem allPureNonDiv_append (xs ys : List Op) :
    allPureNonDiv (xs ++ ys) = (allPureNonDiv xs && allPureNonDiv ys) := by
  induction xs with
  | nil => simp [allPureNonDiv]
  | cons x rest ih =>
      cases x <;> simp [allPureNonDiv, ih, Bool.and_assoc]

private theorem evalPureOps_append (sym : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (xs ys : List Op) (env : List Val) :
    evalPureOps sym ab tls (xs ++ ys) env =
      evalPureOps sym ab tls ys (evalPureOps sym ab tls xs env) := by
  induction xs generalizing env with
  | nil => rfl
  | cons x rest ih =>
      cases x <;> simp [evalPureOps, ih]

private theorem wpOps_allPureNonDiv (lm : LeakModel) (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg)
    (ab : AllocaId → BitVec 64)
    (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
    (ops : List Op) (env : List Val) (k : List Val → AtomSep.SepProp)
    (hPure : allPureNonDiv ops = true) :
    wpOps arm64V4Arch lm envCtx cfg ab onExit ops env k =
      k (evalPureOps (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg) ops env) := by
  induction ops generalizing env with
  | nil => rfl
  | cons op rest ih =>
      cases op with
      | pure pop args =>
          simp only [allPureNonDiv, Bool.and_eq_true, Bool.not_eq_true'] at hPure
          simp only [wpOps, evalPureOps]
          rw [wpOp_pure_nonDiv_eq arm64V4Arch lm envCtx cfg ab onExit pop args env _ hPure.1]
          exact ih _ hPure.2
      | _ => simp [allPureNonDiv] at hPure

private def AluRef.wf (d : Nat) : AluRef → Prop
  | .orig _ => True
  | .pushed idx => idx < d

private def AluRef.eval (pushed env : List Val) : AluRef → Val
  | .orig v => envGet env v
  | .pushed idx => envGet pushed (pushed.length - 1 - idx)

private theorem envGet_append_right (xs ys : List Val) (v : Nat) :
    envGet (xs ++ ys) (v + xs.length) = envGet ys v := by
  unfold envGet
  have hlen : xs.length ≤ v + xs.length := Nat.le_add_left _ _
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right hlen, Nat.add_sub_cancel]

private theorem envGet_append_left (xs ys : List Val) {i : Nat} (hi : i < xs.length) :
    envGet (xs ++ ys) i = envGet xs i := by
  unfold envGet
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

private theorem AluRef.envGet_toVar {pushed env : List Val} {r : AluRef}
    (hwf : r.wf pushed.length) :
    envGet (pushed ++ env) (r.toVar pushed.length) = r.eval pushed env := by
  cases r with
  | orig v => exact envGet_append_right pushed env v
  | pushed idx =>
      simp only [AluRef.wf] at hwf
      have hlt : pushed.length - 1 - idx < pushed.length := by omega
      exact envGet_append_left pushed env hlt

private theorem AluRef.eval_cons_wf {v : Val} {pushed env : List Val} {r : AluRef}
    (hwf : r.wf pushed.length) :
    r.eval (v :: pushed) env = r.eval pushed env := by
  cases r with
  | orig _ => rfl
  | pushed idx =>
      simp only [AluRef.wf] at hwf
      simp only [AluRef.eval, List.length_cons]
      have heq : pushed.length + 1 - 1 - idx = (pushed.length - 1 - idx) + 1 := by omega
      rw [heq]
      rfl

private theorem AluRef.eval_cons_top (v : Val) (pushed env : List Val) :
    (AluRef.pushed pushed.length).eval (v :: pushed) env = v := by
  simp only [AluRef.eval, List.length_cons]
  have heq : pushed.length + 1 - 1 - pushed.length = 0 := by omega
  rw [heq]
  rfl

private theorem AluRef.wf_mono {d d' : Nat} (hle : d ≤ d') {r : AluRef} (h : r.wf d) :
    r.wf d' := by
  cases r with
  | orig _ => trivial
  | pushed idx => exact Nat.lt_of_lt_of_le h hle

private structure PureState (sym : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (env : List Val) (ops : List Op) (pushed : List Val) : Prop where
  pure : allPureNonDiv ops = true
  len : pushed.length = ops.length
  eval : evalPureOps sym ab tls ops env = pushed ++ env

private theorem pureState_nil (sym : SymId → BitVec 64) (ab : AllocaId → BitVec 64)
    (tls : BitVec 64) (env : List Val) :
    PureState sym ab tls env [] [] :=
  ⟨rfl, rfl, rfl⟩

private theorem pureState_emit {sym : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {env : List Val} {ops : List Op} {pushed : List Val}
    (hs : PureState sym ab tls env ops pushed)
    (pop : CorePureOp) (hNonDiv : pop.isDiv = false)
    (args : List AluRef) (hArgs : ∀ r ∈ args, r.wf ops.length) :
    let vNew := evalCorePureOp sym ab tls pop (args.map (AluRef.eval pushed env))
    PureState sym ab tls env (aluEmit ops pop args).1 (vNew :: pushed) ∧
      (aluEmit ops pop args).2.wf (aluEmit ops pop args).1.length ∧
      (aluEmit ops pop args).2.eval (vNew :: pushed) env = vNew ∧
      (∀ r : AluRef, r.wf ops.length →
        r.wf (aluEmit ops pop args).1.length ∧
        r.eval (vNew :: pushed) env = r.eval pushed env) := by
  dsimp only [aluEmit]
  have hArgsP : ∀ r ∈ args, r.wf pushed.length := by
    intro r hr; rw [hs.len]; exact hArgs r hr
  have hMap : envGetList (pushed ++ env) (args.map (AluRef.toVar ops.length)) =
      args.map (AluRef.eval pushed env) := by
    simp only [envGetList, List.map_map]
    apply List.map_congr_left
    intro r hr
    simp only [Function.comp, ← hs.len]
    exact AluRef.envGet_toVar (hArgsP r hr)
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · rw [allPureNonDiv_append, hs.pure]
      simp [allPureNonDiv, hNonDiv]
    · simp [hs.len]
    · rw [evalPureOps_append, hs.eval]
      simp only [evalPureOps, hMap]
      rfl
  · simp [AluRef.wf]
  · rw [← hs.len]
    exact AluRef.eval_cons_top _ pushed env
  · intro r hr
    refine ⟨?_, ?_⟩
    · exact AluRef.wf_mono (by simp [List.length_append]) hr
    · rw [← hs.len] at hr
      exact AluRef.eval_cons_wf hr

private theorem pureState_emit_val {sym ab tls env ops pushed}
    (hs : PureState sym ab tls env ops pushed)
    (pop : CorePureOp) (hNonDiv : pop.isDiv = false)
    (args : List AluRef) (hArgs : ∀ r ∈ args, r.wf ops.length)
    (v : Val) (hVal : evalCorePureOp sym ab tls pop (args.map (AluRef.eval pushed env)) = v) :
    PureState sym ab tls env (aluEmit ops pop args).1 (v :: pushed) ∧
      (aluEmit ops pop args).2.wf (aluEmit ops pop args).1.length ∧
      (aluEmit ops pop args).2.eval (v :: pushed) env = v ∧
      (∀ r : AluRef, r.wf ops.length →
        r.wf (aluEmit ops pop args).1.length ∧
        r.eval (v :: pushed) env = r.eval pushed env) := by
  rw [← hVal]
  exact pureState_emit hs pop hNonDiv args hArgs

private theorem readReg64_eq_of_isZr (s : _root_.Arm64.State) {r : Reg}
    (hz : arm64IsZr r = true) : s.readReg64 r = 0#64 := by
  cases r with
  | xzr => rfl
  | sp => simp [arm64IsZr] at hz
  | gpr idx => simp [arm64IsZr] at hz; simp [_root_.Arm64.CpuState.readReg64, hz]

private theorem readReg64_of_loc (s : _root_.Arm64.State) {allowSp : Bool} {r : Reg} {loc : Arm64Loc}
    (hz : arm64IsZr r = false)
    (hloc : (if allowSp then arm64RegOrSpLoc? r else arm64GprLoc? r) = some loc) :
    Arm64Loc.readLoc s loc = .int .w64 (s.readReg64 r) := by
  cases r with
  | xzr => simp [arm64IsZr] at hz
  | sp =>
      cases allowSp <;> simp [arm64RegOrSpLoc?, arm64GprLoc?] at hloc
      subst hloc; exact Arm64Loc.readLoc_sp_eq_readReg64 s
  | gpr idx =>
      have hloc' : arm64GprLoc? (.gpr idx) = some loc := by
        cases allowSp <;> simpa [arm64RegOrSpLoc?, arm64GprLoc?] using hloc
      simp only [arm64GprLoc?] at hloc'
      split at hloc'
      · rename_i hlt
        cases hloc'
        have hEq : BitVec.ofNat 5 idx.toNat = idx := by simp
        rw [Arm64Loc.readLoc_x_eq_readReg64, hEq]
      · cases hloc'

private theorem pureState_readReg {sym : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {env : List Val} {s : _root_.Arm64.State} {locMap : LocMap Arm64Loc}
    {ops ops' : List Op} {pushed : List Val} {w : W} {allowSp : Bool} {r : Reg} {ref : AluRef}
    (hs : PureState sym ab tls env ops pushed)
    (hMatch : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc locMap env s)
    (hRead : aluReadReg w allowSp r locMap ops = some (ops', ref)) :
    ∃ pushed', PureState sym ab tls env ops' pushed' ∧
      ref.wf ops'.length ∧
      ref.eval pushed' env = .int w ((s.readReg64 r).truncate w.bits) ∧
      (∀ q : AluRef, q.wf ops.length → q.wf ops'.length ∧ q.eval pushed' env = q.eval pushed env) := by
  unfold aluReadReg at hRead
  by_cases hz : arm64IsZr r = true
  · simp only [hz, ↓reduceIte, Option.some.injEq] at hRead
    rcases hRead with ⟨rfl, rfl⟩
    have hstep := pureState_emit hs (.const w (BitVec.ofNat w.bits 0)) rfl [] (by simp)
    refine ⟨_, hstep.1, hstep.2.1, ?_, hstep.2.2.2⟩
    exact hstep.2.2.1.trans (by simp [evalCorePureOp, readReg64_eq_of_isZr s hz])
  · have hzf : arm64IsZr r = false := by cases h : arm64IsZr r <;> simp_all
    simp only [hzf, Bool.false_eq_true, ↓reduceIte] at hRead
    cases hloc : (if allowSp then arm64RegOrSpLoc? r else arm64GprLoc? r) with
    | none => simp [hloc] at hRead
    | some loc =>
        simp only [hloc] at hRead
        cases hlu : @LocMap.lookup Arm64Loc arm64LocDecEq locMap loc with
        | none => simp [hlu] at hRead
        | some v =>
            simp only [hlu] at hRead
            have hVal : envGet env v = .int .w64 (s.readReg64 r) := by
              rw [← hMatch loc v hlu, readReg64_of_loc s hzf hloc]
            cases w with
            | w64 =>
                simp only [Option.some.injEq, Prod.mk.injEq] at hRead
                rcases hRead with ⟨rfl, rfl⟩
                refine ⟨pushed, hs, trivial, ?_, fun q hq => ⟨hq, rfl⟩⟩
                simpa [AluRef.eval, W.bits] using hVal
            | w8 =>
                simp only [Option.some.injEq] at hRead
                rcases hRead with ⟨rfl, rfl⟩
                have hstep := pureState_emit hs (.trunc .w64 .w8) rfl [.orig v] (by simp [AluRef.wf])
                refine ⟨_, hstep.1, hstep.2.1, ?_, hstep.2.2.2⟩
                have hArg : AluRef.eval pushed env (.orig v) = .int .w64 (s.readReg64 r) := hVal
                exact hstep.2.2.1.trans (by rw [List.map_cons, List.map_nil, hArg]; rfl)
            | w16 =>
                simp only [Option.some.injEq] at hRead
                rcases hRead with ⟨rfl, rfl⟩
                have hstep := pureState_emit hs (.trunc .w64 .w16) rfl [.orig v] (by simp [AluRef.wf])
                refine ⟨_, hstep.1, hstep.2.1, ?_, hstep.2.2.2⟩
                have hArg : AluRef.eval pushed env (.orig v) = .int .w64 (s.readReg64 r) := hVal
                exact hstep.2.2.1.trans (by rw [List.map_cons, List.map_nil, hArg]; rfl)
            | w32 =>
                simp only [Option.some.injEq] at hRead
                rcases hRead with ⟨rfl, rfl⟩
                have hstep := pureState_emit hs (.trunc .w64 .w32) rfl [.orig v] (by simp [AluRef.wf])
                refine ⟨_, hstep.1, hstep.2.1, ?_, hstep.2.2.2⟩
                have hArg : AluRef.eval pushed env (.orig v) = .int .w64 (s.readReg64 r) := hVal
                exact hstep.2.2.1.trans (by rw [List.map_cons, List.map_nil, hArg]; rfl)

private theorem bv_rotateRight_zero {n : Nat} (x : BitVec n) : x.rotateRight 0 = x := by
  ext i hi
  simp [hi]

private theorem shift32_zero (x : BitVec 32) (sh : ShiftType) : shift32 x sh 0 = x := by
  cases sh <;> ext i hi <;> simp [shift32, hi]

private theorem shift64_zero (x : BitVec 64) (sh : ShiftType) : shift64 x sh 0 = x := by
  cases sh <;> ext i hi <;> simp [shift64, hi]

private theorem ofNat_toNat_mod_bits {w : W} (hw : w = .w32 ∨ w = .w64) (amt : Nat) :
    (BitVec.ofNat w.bits amt).toNat % w.bits = amt % w.bits := by
  rcases hw with rfl | rfl <;> simp [W.bits] <;> omega

private theorem pureState_applyShift {sym : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {env : List Val} {ops : List Op} {pushed : List Val}
    {w : RegWidth} {valRef : AluRef} {x : BitVec (arm64RegWidthToW w).bits}
    (hs : PureState sym ab tls env ops pushed)
    (hWf : valRef.wf ops.length)
    (hVal : valRef.eval pushed env = .int (arm64RegWidthToW w) x)
    (sh : ShiftType) (amt : Nat) :
    let res := aluApplyShift (arm64RegWidthToW w) ops valRef sh amt
    ∃ pushed', PureState sym ab tls env res.1 pushed' ∧
      res.2.wf res.1.length ∧
      res.2.eval pushed' env = .int (arm64RegWidthToW w)
        (match w with
         | .W32 => shift32 x sh amt
         | .W64 => shift64 x sh amt) ∧
      (∀ q : AluRef, q.wf ops.length → q.wf res.1.length ∧ q.eval pushed' env = q.eval pushed env) := by
  dsimp only [aluApplyShift]
  by_cases hamt : (amt == 0) = true
  · simp only [hamt, ↓reduceIte]
    have h0 : amt = 0 := by simpa using hamt
    subst h0
    refine ⟨pushed, hs, hWf, ?_, fun q hq => ⟨hq, rfl⟩⟩
    cases w
    · exact hVal.trans (congrArg (Val.int .w32) (shift32_zero x sh).symm)
    · exact hVal.trans (congrArg (Val.int .w64) (shift64_zero x sh).symm)
  · simp only [hamt, Bool.false_eq_true, ↓reduceIte]
    have h1 := pureState_emit hs (.const (arm64RegWidthToW w) (BitVec.ofNat _ amt)) rfl [] (by simp)
    have hVal1 := h1.2.2.2 valRef hWf
    let bop : BinOp := match sh with | .LSL => .shl | .LSR => .lshr | .ASR => .ashr | .ROR => .ror
    have hNonDiv : (CorePureOp.bin bop (arm64RegWidthToW w)).isDiv = false := by
      cases sh <;> rfl
    have h2 := pureState_emit h1.1 (.bin bop (arm64RegWidthToW w)) hNonDiv
      [valRef, (aluEmit ops (.const (arm64RegWidthToW w) (BitVec.ofNat _ amt)) []).2]
      (by simp [hVal1.1, h1.2.1])
    refine ⟨_, h2.1, h2.2.1, ?_, ?_⟩
    · refine h2.2.2.1.trans ?_
      have hA0 : valRef.eval _ env = .int (arm64RegWidthToW w) x := hVal1.2.trans hVal
      have hA1 : (aluEmit ops (.const (arm64RegWidthToW w) (BitVec.ofNat _ amt)) []).2.eval _ env =
          .int (arm64RegWidthToW w) (BitVec.ofNat _ amt) := h1.2.2.1
      simp only [List.map_cons, List.map_nil] at hA0 hA1 ⊢
      rw [hA0, hA1]
      simp only [evalCorePureOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt_int]
      cases w with
      | W32 =>
          have hM32 : (BitVec.ofNat 32 amt).toNat % 32 = amt % 32 := ofNat_toNat_mod_bits (Or.inl rfl) amt
          cases sh <;> simp only [bop, evalBinOp, shift32, arm64RegWidthToW, W.bits, hM32] <;> rfl
      | W64 =>
          have hM64 : (BitVec.ofNat 64 amt).toNat % 64 = amt % 64 := ofNat_toNat_mod_bits (Or.inr rfl) amt
          cases sh <;> simp only [bop, evalBinOp, shift64, arm64RegWidthToW, W.bits, hM64] <;> rfl
    · intro q hq
      have hq1 := h1.2.2.2 q hq
      have hq2 := h2.2.2.2 q hq1.1
      exact ⟨hq2.1, hq2.2.trans hq1.2⟩

private theorem pureState_extendReg_step {sym : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {env : List Val} {s : _root_.Arm64.State} {locMap : LocMap Arm64Loc}
    {ops ops' : List Op} {pushed : List Val} {srcW dstW : W} {signed : Bool} {r : Reg} {ref : AluRef}
    (hs : PureState sym ab tls env ops pushed)
    (hMatch : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc locMap env s)
    (hStep : (match aluReadReg srcW false r locMap ops with
      | none => none
      | some (ops1, raw) =>
          if srcW == dstW then some (ops1, raw)
          else if signed then some (aluEmit ops1 (.sext srcW dstW) [raw])
          else some (aluEmit ops1 (.zext srcW dstW) [raw])) = some (ops', ref)) :
    ∃ pushed', PureState sym ab tls env ops' pushed' ∧
      ref.wf ops'.length ∧
      ref.eval pushed' env = .int dstW
        (if hEq : srcW = dstW then hEq ▸ ((s.readReg64 r).truncate srcW.bits)
         else if signed then ((s.readReg64 r).truncate srcW.bits).signExtend dstW.bits
         else ((s.readReg64 r).truncate srcW.bits).zeroExtend dstW.bits) ∧
      (∀ q : AluRef, q.wf ops.length → q.wf ops'.length ∧ q.eval pushed' env = q.eval pushed env) := by
  cases hR : aluReadReg srcW false r locMap ops with
  | none => simp [hR] at hStep
  | some p =>
      rcases p with ⟨ops1, raw⟩
      simp only [hR] at hStep
      rcases pureState_readReg hs hMatch hR with ⟨p1, hs1, hwf1, hev1, hpres1⟩
      by_cases hEq : srcW = dstW
      · subst hEq
        simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hStep
        rcases hStep with ⟨rfl, rfl⟩
        exact ⟨p1, hs1, hwf1, by simpa using hev1, hpres1⟩
      · have hNeB : (srcW == dstW) = false := by simp [beq_eq_false_iff_ne, hEq]
        simp only [hNeB, Bool.false_eq_true, ↓reduceIte] at hStep
        cases signed with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hStep
            rcases hStep with ⟨rfl, rfl⟩
            have h2 := pureState_emit hs1 (.zext srcW dstW) rfl [raw] (by simp [hwf1])
            refine ⟨_, h2.1, h2.2.1, ?_, fun q hq => by
              have hq1 := hpres1 q hq; have hq2 := h2.2.2.2 q hq1.1; exact ⟨hq2.1, hq2.2.trans hq1.2⟩⟩
            exact h2.2.2.1.trans (by
              simp [List.map_cons, List.map_nil, hev1, evalCorePureOp, argAt, Val.asInt_int, hEq])
        | true =>
            simp only [↓reduceIte, Option.some.injEq] at hStep
            rcases hStep with ⟨rfl, rfl⟩
            have h2 := pureState_emit hs1 (.sext srcW dstW) rfl [raw] (by simp [hwf1])
            refine ⟨_, h2.1, h2.2.1, ?_, fun q hq => by
              have hq1 := hpres1 q hq; have hq2 := h2.2.2.2 q hq1.1; exact ⟨hq2.1, hq2.2.trans hq1.2⟩⟩
            exact h2.2.2.1.trans (by
              simp [List.map_cons, List.map_nil, hev1, evalCorePureOp, argAt, Val.asInt_int, hEq])

private theorem pureState_extendReg {sym : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {env : List Val} {s : _root_.Arm64.State} {locMap : LocMap Arm64Loc}
    {ops ops' : List Op} {pushed : List Val} {w : RegWidth} {r : Reg} {ext : ExtendType} {ref : AluRef}
    (hs : PureState sym ab tls env ops pushed)
    (hMatch : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc locMap env s)
    (hExt : aluExtendReg (arm64RegWidthToW w) r ext locMap ops = some (ops', ref)) :
    let v := s.readReg64 r
    let ext64 : BitVec 64 := match ext with
      | .UXTB => (v.truncate 8).zeroExtend 64
      | .UXTH => (v.truncate 16).zeroExtend 64
      | .UXTW => (v.truncate 32).zeroExtend 64
      | .UXTX => v
      | .SXTB => (v.truncate 8).signExtend 64
      | .SXTH => (v.truncate 16).signExtend 64
      | .SXTW => (v.truncate 32).signExtend 64
      | .SXTX => v
    ∃ pushed', PureState sym ab tls env ops' pushed' ∧
      ref.wf ops'.length ∧
      ref.eval pushed' env = .int (arm64RegWidthToW w) (ext64.truncate (arm64RegWidthToW w).bits) ∧
      (∀ q : AluRef, q.wf ops.length → q.wf ops'.length ∧ q.eval pushed' env = q.eval pushed env) := by
  unfold aluExtendReg at hExt
  rcases pureState_extendReg_step hs hMatch hExt with ⟨p', hs', hwf', hev', hpres'⟩
  refine ⟨p', hs', hwf', hev'.trans ?_, hpres'⟩
  congr 1
  cases ext with
  | UXTB | UXTH | UXTW | UXTX =>
      cases w <;>
        simp only [arm64RegWidthToW, W.bits, ↓reduceDIte, reduceCtorEq, ↓reduceIte, Bool.false_eq_true] <;>
        (apply BitVec.eq_of_getLsbD_eq; intro i;
         by_cases hi : i < 32
         · simp [show i < 64 by omega, hi]
         · by_cases hi64 : i < 64 <;> simp [hi, hi64])
  | SXTB | SXTH | SXTW | SXTX =>
      cases w <;>
        simp only [arm64RegWidthToW, W.bits, ↓reduceDIte, reduceCtorEq, ↓reduceIte] <;>
        (apply BitVec.eq_of_getLsbD_eq; intro i;
         simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend];
         by_cases hi : i < 32
         · simp [show i < 64 by omega, hi]
         · by_cases hi64 : i < 64 <;> simp [hi, hi64])

private theorem pureState_finishGpr_of_top {sym : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {env : List Val} {ops : List Op} {pushed : List Val}
    {w : RegWidth} {res : BitVec (arm64RegWidthToW w).bits}
    (hs : PureState sym ab tls env ops pushed)
    (hTop : ∃ rest, pushed = .int (arm64RegWidthToW w) res :: rest) :
    let ref := AluRef.pushed (ops.length - 1)
    ∃ pushed', PureState sym ab tls env (aluFinishGpr w ops ref) pushed' ∧
      ∃ rest, pushed' = .int .w64 (res.zeroExtend 64) :: rest := by
  rcases hTop with ⟨rest, hP⟩
  have hPos : 0 < ops.length := by rw [← hs.len, hP]; simp
  cases w with
  | W64 =>
      refine ⟨pushed, hs, rest, ?_⟩
      rw [hP]
      congr 1
  | W32 =>
      have hwf : (AluRef.pushed (ops.length - 1)).wf ops.length := by
        simp [AluRef.wf]; omega
      have hstep := pureState_emit hs (.zext .w32 .w64) rfl [.pushed (ops.length - 1)] (by simp [hwf])
      refine ⟨_, hstep.1, pushed, ?_⟩
      have hev : (AluRef.pushed (ops.length - 1)).eval pushed env = .int .w32 res := by
        simp only [AluRef.eval, hs.len]
        have h0 : ops.length - 1 - (ops.length - 1) = 0 := by omega
        rw [h0, hP]; rfl
      show evalCorePureOp sym ab tls (.zext .w32 .w64)
          (List.map (AluRef.eval pushed env) [.pushed (ops.length - 1)]) :: pushed =
        .int .w64 (res.zeroExtend 64) :: pushed
      congr 1
      rw [List.map_cons, List.map_nil, hev]
      rfl

/-! ## 3. Generic Dual-Mode L0 → L1 Simulation Bridges -/

private def truncToRegWidth (w : RegWidth) (v : BitVec 64) : BitVec 64 :=
  match w with
  | .W32 => (v.truncate 32).zeroExtend 64
  | .W64 => v

private theorem arm64ApplyRegs_preserves_sp_of_eq (s : _root_.Arm64.State)
    (rb' : AtomSep.MachineRegs) (hsp : rb'.sp = s.sp) :
    (arm64ApplyRegs rb' s).sp = s.sp := by
  have h := arm64ApplyRegs_readLoc rb' s .sp
  simp only [Arm64Loc.readLoc, Arm64Loc.readMachineRegs, Val.int.injEq, heq_eq_eq, true_and] at h
  exact h.trans hsp

private theorem arm64ApplyRegs_writeReg_readLoc_eq (s : _root_.Arm64.State)
    (w : RegWidth) (rd : Reg) (dst : Arm64Loc) (res64 : BitVec 64)
    (hGpr : arm64GprLoc? rd = some dst) :
    ∀ l : Arm64Loc,
      Arm64Loc.readLoc (arm64ApplyRegs ((AtomSep.MachineRegs.ofState s).writeReg w rd res64) s) l =
        Arm64Loc.readLoc
          (Arm64Loc.writeLoc s dst (.int .w64 (truncToRegWidth w res64))) l := by
  intro l
  cases rd with
  | sp | xzr => simp [arm64GprLoc?] at hGpr
  | gpr idx =>
      simp only [arm64GprLoc?] at hGpr
      split at hGpr
      · rename_i hlt
        cases hGpr
        have hEq : BitVec.ofNat 5 idx.toNat = idx := by simp
        have hNe31 : (idx == 31#5) = false := by
          simp only [beq_eq_false_iff_ne, ne_eq]
          intro h
          have : idx.toNat = 31 := by rw [h]; rfl
          omega
        let resW : BitVec 64 := truncToRegWidth w res64
        have hWrite : (AtomSep.MachineRegs.ofState s).writeReg w (.gpr idx) res64 =
            (AtomSep.MachineRegs.ofState s).writeGpr idx resW := by
          cases w <;> rfl
        rw [arm64ApplyRegs_readLoc, hWrite]
        cases l with
        | x n =>
            simp only [Arm64Loc.readMachineRegs, Arm64Loc.readLoc, Arm64Loc.writeLoc, Val.as64,
              AtomSep.MachineRegs.readGpr_writeGpr, hNe31, Bool.false_eq_true, ↓reduceIte,
              _root_.Arm64.RegFile.read, _root_.Arm64.RegFile.write, hEq]
            by_cases hni : BitVec.ofNat 5 n.val = idx
            · simp [hni, resW]
            · have hrb := Arm64Loc.readMachineRegs_ofState s (.x n)
              simp only [Arm64Loc.readMachineRegs, Arm64Loc.readLoc, Val.int.injEq,
                heq_eq_eq, true_and] at hrb
              simp [hni, hrb, _root_.Arm64.RegFile.read]
        | sp =>
            have hspEq : ((AtomSep.MachineRegs.ofState s).writeGpr idx resW).sp =
                (AtomSep.MachineRegs.ofState s).sp := by
              unfold AtomSep.MachineRegs.writeGpr; split <;> rfl
            simp [Arm64Loc.readMachineRegs, Arm64Loc.readLoc, Arm64Loc.writeLoc, hspEq]
        | v n =>
            have hrb := Arm64Loc.readMachineRegs_ofState s (.v n)
            have hvEq : ((AtomSep.MachineRegs.ofState s).writeGpr idx resW).readVReg128 (BitVec.ofNat 5 n.val) =
                (AtomSep.MachineRegs.ofState s).readVReg128 (BitVec.ofNat 5 n.val) := by
              unfold AtomSep.MachineRegs.writeGpr; split <;> rfl
            simp only [Arm64Loc.readMachineRegs, Arm64Loc.readLoc, Arm64Loc.writeLoc, hvEq] at hrb ⊢
            exact hrb
        | flagN | flagZ | flagC | flagV =>
            have hpsEq : ((AtomSep.MachineRegs.ofState s).writeGpr idx resW).pstate = s.pstate := by
              unfold AtomSep.MachineRegs.writeGpr; split <;> rfl
            simp [Arm64Loc.readMachineRegs, Arm64Loc.readLoc, Arm64Loc.writeLoc, hpsEq]
      · cases hGpr

private theorem preservedMap_interp_congr {useTpidr : Bool} (fs : FrameState Arm64Loc) (pm : PreservedMap Arm64Loc)
    {s1 s2 : _root_.Arm64.State} (hEq : ∀ l, Arm64Loc.readLoc s1 l = Arm64Loc.readLoc s2 l) :
    PreservedMap.interp (arm64L0MachineOpt useTpidr) fs pm s1 =
      PreservedMap.interp (arm64L0MachineOpt useTpidr) fs pm s2 := by
  induction pm with
  | nil => rfl
  | cons p rest ih =>
      rcases p with ⟨l, st⟩
      cases st with
      | inReg =>
          simp only [PreservedMap.interp, PreservedMap.entryRes, ih]
          change (AtomSep.pure (Arm64Loc.readLoc s1 l = fs.savedPreserved l) ∗ _) =
            (AtomSep.pure (Arm64Loc.readLoc s2 l = fs.savedPreserved l) ∗ _)
          rw [hEq l]
      | spilled off w =>
          simp only [PreservedMap.interp, PreservedMap.entryRes, ih]

private theorem retAddrRes_congr {useTpidr : Bool} (cc : CallConv Arm64Loc) (fs : FrameState Arm64Loc)
    (retState : SavedLocState) {s1 s2 : _root_.Arm64.State}
    (hEq : ∀ l, Arm64Loc.readLoc s1 l = Arm64Loc.readLoc s2 l) :
    retAddrRes (arm64L0MachineOpt useTpidr) cc fs retState s1 =
      retAddrRes (arm64L0MachineOpt useTpidr) cc fs retState s2 := by
  unfold retAddrRes
  split
  · rfl
  · cases retState with
    | spilled _ _ => rfl
    | inReg =>
        change AtomSep.pure (Arm64Loc.readLoc s1 .x30 = .int .w64 fs.retAddr) =
          AtomSep.pure (Arm64Loc.readLoc s2 .x30 = .int .w64 fs.retAddr)
        rw [hEq .x30]

private theorem envMatches_congr (m : LocMap Arm64Loc) (env : List Val)
    {s1 s2 : _root_.Arm64.State} (hEq : ∀ l, Arm64Loc.readLoc s1 l = Arm64Loc.readLoc s2 l)
    (h : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc m env s1) :
    @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc m env s2 := by
  intro l v hlu
  rw [← hEq l]
  exact h l v hlu

/-- Core separation-logic lifting lemma: given a concrete single-step WP advancing `(s, tr)` to
    `(s', tr')` and a pure postcondition witness connecting `(s', env')` to `st'`, discharges
    `Arm64InsnSimOk`. -/
private theorem arm64_sim_of_step_wp
    {useTpidr : Bool}
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc nextPc : BitVec 64) (insn : Instr) (st st' : Arm64StepState) (ops : List Op)
    (hSpOff : st'.spOffset = st.spOffset)
    (hSaved : st'.savedMap = st.savedMap)
    (hRet : st'.retState = st.retState)
    (hStep : ∀ (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (fs : FrameState Arm64Loc)
      (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
      (env : List Val) (tr : List (AsmCore.Effect RegWidth)) (s : _root_.Arm64.State)
      (k : List Val → AtomSep.SepProp),
      @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s →
      s.sp = { fs with spOffset := st.spOffset }.currentSp →
      s.tpidrEl0 = cfg.tlsBase →
      (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc insn ∗
        arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
        PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
        retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
        wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc nextPc
        (∃ₛ s' : _root_.Arm64.State, ∃ₛ env' : List Val, ∃ₛ tr' : List (AsmCore.Effect RegWidth),
          L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
            st'.locMap st.savedMap st.retState env' tr' s' ∗
          k env')) :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc nextPc insn st st' ops := by
  intro envCtx cfg fs onExit env tr s k
  rw [hSpOff, hSaved, hRet]
  unfold l1Ctx L1StepRel
  change ((AtomSep.pers ctx ∗ (arm64L0MachineOpt useTpidr).ditCtx lm) ∗
    arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
    (AtomSep.pure (@LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq
        Arm64Loc.readLoc st.locMap env s ∧
      s.sp = { fs with spOffset := st.spOffset }.currentSp ∧
      s.tpidrEl0 = cfg.tlsBase) ∗
      arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
      PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
      retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s) ∗
    wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k) ⊢ _
  refine AtomSep.Entails.trans ?_
    (AtomSep.pure_sepConj_elim_left
      (φ := @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq
          Arm64Loc.readLoc st.locMap env s ∧
        s.sp = { fs with spOffset := st.spOffset }.currentSp ∧
        s.tpidrEl0 = cfg.tlsBase)
      (fun h => hStep envCtx cfg fs onExit env tr s k h.1 h.2.1 h.2.2))
  have hDrop : (AtomSep.pers ctx ∗ (arm64L0MachineOpt useTpidr).ditCtx lm) ⊢
      (arm64L0MachineOpt useTpidr).ditCtx lm :=
    AtomSep.sepConj_elim_right _ _
  refine AtomSep.Entails.trans (AtomSep.IPM.IpmLogic.sepConj_mono_left _ hDrop) ?_
  change ((arm64L0MachineOpt useTpidr).ditCtx lm ∗
    arm64ModeCtx lm ∗ arm64DecodedAt pc insn ∗
    (AtomSep.pure (@LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq
        Arm64Loc.readLoc st.locMap env s ∧
      s.sp = { fs with spOffset := st.spOffset }.currentSp ∧
      s.tpidrEl0 = cfg.tlsBase) ∗
      arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
      PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
      retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s) ∗
    wpOps arm64V4Arch lm envCtx cfg fs.ab onExit ops env k) ⊢ _
  sep_perm

/-- Assemble an `L1StepRel` postcondition + `k env'` inside `∃ₛ s', ∃ₛ env', ∃ₛ tr'`. -/
private theorem pack_l1StepRel_post {useTpidr : Bool} (lm : LeakModel) (cfg : Arm64CallCfg) (cc : CallConv Arm64Loc)
    (fs : FrameState Arm64Loc) (locMap' : LocMap Arm64Loc)
    (savedMap : PreservedMap Arm64Loc) (retState : SavedLocState)
    (s' : _root_.Arm64.State) (env' : List Val) (tr' : List (AsmCore.Effect RegWidth))
    (k : List Val → AtomSep.SepProp)
    (hMatch' : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc locMap' env' s')
    (hSp' : s'.sp = fs.currentSp)
    (hTls' : s'.tpidrEl0 = cfg.tlsBase) :
    ((arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr') ∗
      PreservedMap.interp (arm64L0MachineOpt useTpidr) fs savedMap s' ∗
      retAddrRes (arm64L0MachineOpt useTpidr) cc fs retState s' ∗ k env') ⊢
    (∃ₛ s'' : _root_.Arm64.State, ∃ₛ env'' : List Val, ∃ₛ tr'' : List (AsmCore.Effect RegWidth),
      L1StepRel (arm64L0MachineOpt useTpidr) lm cfg cc fs locMap' savedMap retState env'' tr'' s'' ∗ k env'') := by
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ s')
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ env')
  refine AtomSep.Entails.trans ?_ (AtomSep.sepExists_intro _ tr')
  unfold L1StepRel
  change ((arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr') ∗
      PreservedMap.interp (arm64L0MachineOpt useTpidr) fs savedMap s' ∗
      retAddrRes (arm64L0MachineOpt useTpidr) cc fs retState s' ∗ k env') ⊢
    ((AtomSep.pure (@LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq
        Arm64Loc.readLoc locMap' env' s' ∧ s'.sp = fs.currentSp ∧ s'.tpidrEl0 = cfg.tlsBase) ∗
      arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr' ∗
      PreservedMap.interp (arm64L0MachineOpt useTpidr) fs savedMap s' ∗
      retAddrRes (arm64L0MachineOpt useTpidr) cc fs retState s') ∗ k env')
  refine AtomSep.Entails.trans
    (AtomSep.pure_sepConj_intro_left
      (φ := @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq
        Arm64Loc.readLoc locMap' env' s' ∧ s'.sp = fs.currentSp ∧ s'.tpidrEl0 = cfg.tlsBase)
      ⟨hMatch', hSp', hTls'⟩ (AtomSep.Entails.refl _)) ?_
  sep_perm

/-- Generic simulation lemma for any single-step instruction whose `MachineRegs` remain unchanged
    (`NOP`, `HINT`, `BARRIER`, or `XZR`-destination ALU/`UDIV`/`SDIV`/`MRS`). -/
private theorem arm64_sim_noop_wp
    {useTpidr : Bool}
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (st : Arm64StepState)
    (hStepWp : ∀ (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
      (s : _root_.Arm64.State) (tr : List (AsmCore.Effect RegWidth)),
      ∃ tr',
        (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc insn ∗
          arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr) ⊢
        (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
          (arm64StateOwnOpt useTpidr (arm64ApplyRegs (AtomSep.MachineRegs.ofState s) s) ∗
            (arm64L0MachineOpt useTpidr).leakRes lm tr')) :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) insn st st [] := by
  refine arm64_sim_of_step_wp lm ctx cc pc (pc + 4#64) insn st st [] rfl rfl rfl ?_
  intro envCtx cfg fs onExit env tr s k hMatch hSp hTls
  let s' := arm64ApplyRegs (AtomSep.MachineRegs.ofState s) s
  have hReadEq : ∀ l, Arm64Loc.readLoc s' l = Arm64Loc.readLoc s l := by
    intro l; simp [s', arm64ApplyRegs_readLoc, Arm64Loc.readMachineRegs_ofState]
  rcases hStepWp onExit s tr with ⟨tr', hWp⟩
  have hPres := preservedMap_interp_congr (useTpidr := useTpidr) { fs with spOffset := st.spOffset } st.savedMap hReadEq
  have hRet := retAddrRes_congr (useTpidr := useTpidr) cc { fs with spOffset := st.spOffset } st.retState hReadEq
  have hStep := L0Machine.wpAtEffAt_frame (arm64L0MachineOpt useTpidr)
    (PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
      retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗ k env) hWp
  refine L0Machine.wpAtEffAt_conseq (arm64L0MachineOpt useTpidr) ?_ hStep ?_
  · simp only [wpOps]
    change _ ⊢ ((arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc insn ∗
      arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr) ∗
      PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
      retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗ k env)
    sep_perm
  · have hPost := pack_l1StepRel_post (useTpidr := useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
      st.locMap st.savedMap st.retState s' env tr' k
      (envMatches_congr st.locMap env (fun l => (hReadEq l).symm) hMatch)
      (by rw [arm64ApplyRegs_preserves_sp_of_eq s _ rfl, hSp])
      (by rw [arm64ApplyRegs_tpidr, hTls])
    rw [hPres, hRet] at hPost
    exact hPost

/-- Generic simulation lemma for any `isCtPureNoEff` architectural no-op. -/
private theorem arm64_sim_noop_step
    {useTpidr : Bool}
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (st : Arm64StepState)
    (heval : ∀ s : _root_.Arm64.State,
      AtomSep.evalPureInstr? pc insn (AtomSep.MachineRegs.ofState s) =
        some (pc + 4#64, AtomSep.MachineRegs.ofState s))
    (hpure : AtomSep.Effects.isCtPureNoEff insn = true)
    (hdit : ∀ s : _root_.Arm64.State, (execInstPure insn s).dit = s.dit) :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) insn st st [] :=
  arm64_sim_noop_wp lm ctx cc pc insn st fun onExit s tr =>
    ⟨tr ++ [.pc pc], arm64_step_pure_wp_opt useTpidr lm (heval s) hpure hdit (onExit := onExit) (tr := tr)⟩

/-- Unified single-GPR-write simulation bridge shared by all pure ALU rules, `UDIV`/`SDIV`,
    and `MRS Xt, TPIDR_EL0`. -/
private theorem arm64_sim_gpr_write_step
    {useTpidr : Bool}
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (w : RegWidth) (rd : Reg) (dst : Arm64Loc)
    (st : Arm64StepState) (ops : List Op)
    (resFn : _root_.Arm64.State → BitVec 64)
    (hGpr : arm64GprLoc? rd = some dst)
    (hNotSaved : @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap dst = false)
    (hRetDisj : @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [dst] = true)
    (hStepWp : ∀ (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
      (s : _root_.Arm64.State) (tr : List (AsmCore.Effect RegWidth)),
      ∃ tr',
        (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc insn ∗
          arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr) ⊢
        (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
          (arm64StateOwnOpt useTpidr (arm64ApplyRegs ((AtomSep.MachineRegs.ofState s).writeReg w rd (resFn s)) s) ∗
            (arm64L0MachineOpt useTpidr).leakRes lm tr'))
    (hOpsWp : ∀ (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
      (onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop)
      (env : List Val) (s : _root_.Arm64.State) (k : List Val → AtomSep.SepProp),
      @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s →
      s.tpidrEl0 = cfg.tlsBase →
      ∃ pushed rest,
        pushed.length = ops.length ∧
        pushed = .int .w64 (truncToRegWidth w (resFn s)) :: rest ∧
        (wpOps arm64V4Arch lm envCtx cfg ab onExit ops env k ⊢ k (pushed ++ env))) :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) insn st
      { st with locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap ops.length) dst 0 }
      ops := by
  refine arm64_sim_of_step_wp lm ctx cc pc (pc + 4#64) insn st _ ops rfl rfl rfl ?_
  intro envCtx cfg fs onExit env tr s k hMatch hSp hTls
  rcases hOpsWp envCtx cfg fs.ab onExit env s k hMatch hTls with ⟨pushed, rest, hLen, hHead, hWpEnt⟩
  let resW : BitVec 64 := truncToRegWidth w (resFn s)
  let s' := arm64ApplyRegs ((AtomSep.MachineRegs.ofState s).writeReg w rd (resFn s)) s
  let sW := Arm64Loc.writeLoc s dst (.int .w64 resW)
  have hReadEq : ∀ l, Arm64Loc.readLoc s' l = Arm64Loc.readLoc sW l :=
    arm64ApplyRegs_writeReg_readLoc_eq s w rd dst (resFn s) hGpr
  have hDstX : ∃ n : Fin 31, dst = .x n := by
    cases rd with
    | sp | xzr => simp [arm64GprLoc?] at hGpr
    | gpr idx =>
        simp only [arm64GprLoc?] at hGpr
        split at hGpr
        · cases hGpr; exact ⟨_, rfl⟩
        · cases hGpr
  have hSp' : s'.sp = { fs with spOffset := st.spOffset }.currentSp := by
    have h1 := hReadEq .sp
    rcases hDstX with ⟨n, rfl⟩
    simp only [sW, Arm64Loc.readLoc, Arm64Loc.writeLoc, Val.int.injEq, heq_eq_eq, true_and] at h1
    exact h1.trans hSp
  have hMatch' : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
      (@LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap ops.length) dst 0)
      (pushed ++ env) s' := by
    intro l v hlu
    rw [hReadEq l]
    by_cases hld : l = dst
    · subst hld
      rw [@LocMap.lookup_set_self Arm64Loc arm64LocDecEq] at hlu
      cases hlu
      have hty : (Val.int .w64 resW).ty = l.ty := by rcases hDstX with ⟨n, rfl⟩; rfl
      rw [Arm64Loc.readLoc_writeLoc_same s l _ hty, hHead]
      simp [envGet, resW]
    · rw [@LocMap.lookup_set_ne Arm64Loc arm64LocDecEq _ _ _ _ hld,
          @LocMap.lookup_shift Arm64Loc arm64LocDecEq] at hlu
      cases hlu0 : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap l with
      | none => simp [hlu0] at hlu
      | some v0 =>
          simp only [hlu0, Option.map_some, Option.some.injEq] at hlu
          subst hlu
          rw [Arm64Loc.readLoc_writeLoc_other s (Ne.symm hld), ← hLen, envGet_append_right]
          exact hMatch l v0 hlu0
  have hPresEq : PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s' =
      PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s :=
    (preservedMap_interp_congr { fs with spOffset := st.spOffset } st.savedMap hReadEq).trans
      (PreservedMap.interp_writeLoc_eq (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset }
        st.savedMap s dst (.int .w64 resW) hNotSaved)
  have hRetEq : retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s' =
      retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s :=
    (retAddrRes_congr cc { fs with spOffset := st.spOffset } st.retState hReadEq).trans
      (retAddrRes_writeLoc_eq (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset }
        st.retState s dst (.int .w64 resW) hRetDisj)
  rcases hStepWp onExit s tr with ⟨tr', hWp⟩
  have hStep := L0Machine.wpAtEffAt_frame (arm64L0MachineOpt useTpidr)
    (PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
      retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
      k (pushed ++ env)) hWp
  refine L0Machine.wpAtEffAt_conseq (arm64L0MachineOpt useTpidr) ?_ hStep ?_
  · refine AtomSep.Entails.trans
      (AtomSep.IPM.IpmLogic.sepConj_mono_right _
        (AtomSep.IPM.IpmLogic.sepConj_mono_right _
          (AtomSep.IPM.IpmLogic.sepConj_mono_right _
            (AtomSep.IPM.IpmLogic.sepConj_mono_right _
              (AtomSep.IPM.IpmLogic.sepConj_mono_right _
                (AtomSep.IPM.IpmLogic.sepConj_mono_right _
                  (AtomSep.IPM.IpmLogic.sepConj_mono_right _ hWpEnt))))))) ?_
    change (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc insn ∗
      arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
      PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
      retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
      k (pushed ++ env)) ⊢
      ((arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc insn ∗
        arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr) ∗
        PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
        retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
        k (pushed ++ env))
    sep_perm
  · have hPost := pack_l1StepRel_post (useTpidr := useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
      (@LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap ops.length) dst 0)
      st.savedMap st.retState s' (pushed ++ env) tr' k
      hMatch' hSp' (by rw [arm64ApplyRegs_tpidr, hTls])
    change ((arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr') ∗
      PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
      retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
      k (pushed ++ env)) ⊢ _
    rw [← hPresEq, ← hRetEq]
    exact hPost

/-- Master simulation lemma for any `isCtPureNoEff` instruction writing a single GPR `dst`. -/
private theorem arm64_sim_gpr_pure_step
    {useTpidr : Bool}
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (w : RegWidth) (rd : Reg) (dst : Arm64Loc)
    (st : Arm64StepState) (ops : List Op)
    (resFn : _root_.Arm64.State → BitVec 64)
    (hGpr : arm64GprLoc? rd = some dst)
    (hNotSaved : @PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap dst = false)
    (hRetDisj : @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [dst] = true)
    (heval : ∀ s : _root_.Arm64.State,
      AtomSep.evalPureInstr? pc insn (AtomSep.MachineRegs.ofState s) =
        some (pc + 4#64, (AtomSep.MachineRegs.ofState s).writeReg w rd (resFn s)))
    (hpure : AtomSep.Effects.isCtPureNoEff insn = true)
    (hdit : ∀ s : _root_.Arm64.State, (execInstPure insn s).dit = s.dit)
    (hOps : ∀ (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
      (env : List Val) (s : _root_.Arm64.State),
      @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s →
      ∃ pushed rest,
        PureState (arm64V4Arch.symAddr envCtx) ab cfg.tlsBase env ops pushed ∧
        pushed = .int .w64 (truncToRegWidth w (resFn s)) :: rest) :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) insn st
      { st with locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap ops.length) dst 0 }
      ops :=
  arm64_sim_gpr_write_step lm ctx cc pc insn w rd dst st ops resFn hGpr hNotSaved hRetDisj
    (fun onExit s tr => ⟨tr ++ [.pc pc], arm64_step_pure_wp_opt useTpidr lm (heval s) hpure hdit (onExit := onExit) (tr := tr)⟩)
    (fun envCtx cfg ab onExit env s k hMatch _ => by
      rcases hOps envCtx cfg ab env s hMatch with ⟨pushed, rest, hsP, hHead⟩
      refine ⟨pushed, rest, hsP.len, hHead, ?_⟩
      rw [wpOps_allPureNonDiv lm envCtx cfg ab onExit ops env k hsP.pure]
      change k (evalPureOps (arm64V4Arch.symAddr envCtx) ab cfg.tlsBase ops env) ⊢ k (pushed ++ env)
      rw [hsP.eval]
      exact AtomSep.Entails.refl _)

private theorem writeReg_isZr_eq (rb : AtomSep.MachineRegs) (w : RegWidth) {rd : Reg}
    (hz : arm64IsZr rd = true) (v : BitVec 64) :
    rb.writeReg w rd v = rb := by
  cases rd with
  | xzr => cases w <;> rfl
  | sp => simp [arm64IsZr] at hz
  | gpr idx =>
      simp only [arm64IsZr, beq_iff_eq] at hz
      subst hz
      cases w <;> simp [AtomSep.MachineRegs.writeReg, AtomSep.MachineRegs.writeReg64,
        AtomSep.MachineRegs.writeGpr]

/-- Simulation lemma for `MRS Xt, TPIDR_EL0` (`0x5e82#15`) via `arm64_step_mrs_tpidr_wp`. -/
private theorem arm64_sim_mrs_tpidr_step
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (rt : Reg) (st st' : Arm64StepState) (ops : List Op)
    (hChk : arm64AluGprCheck cc rt st ops (some [.pure .tlsBase []]) = some st') :
    Arm64InsnSimOk lm ctx cc pc (pc + 4#64) (.sysReg true 0x5e82#15 rt) st st' ops := by
  unfold arm64AluGprCheck at hChk
  by_cases hz : arm64IsZr rt = true
  · simp only [hz, ↓reduceIte] at hChk
    split at hChk <;> simp_all
    subst hChk
    refine arm64_sim_noop_wp (useTpidr := true) lm ctx cc pc (.sysReg true 0x5e82#15 rt) st fun onExit s tr => ?_
    have hWr : (AtomSep.MachineRegs.ofState s).writeReg64 rt s.tpidrEl0 = AtomSep.MachineRegs.ofState s := by
      simpa [AtomSep.MachineRegs.writeReg] using writeReg_isZr_eq (AtomSep.MachineRegs.ofState s) .W64 hz s.tpidrEl0
    have hStep := arm64_step_mrs_tpidr_wp lm (onExit := onExit) (pc := pc) (rt := rt) (s := s) (tr := tr)
    dsimp only at hStep
    rw [hWr] at hStep
    exact ⟨_, hStep⟩
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hChk
    cases hGpr : arm64GprLoc? rt with
    | none => simp [hGpr] at hChk
    | some dst =>
        simp only [hGpr, Bool.and_eq_true, Bool.not_eq_true'] at hChk
        split at hChk
        · rename_i hCond
          split at hChk
          · rename_i hOpsEq
            have hOps : ops = [.pure .tlsBase []] := by simpa using hOpsEq
            subst hOps; cases hChk
            refine arm64_sim_gpr_write_step (useTpidr := true) lm ctx cc pc (.sysReg true 0x5e82#15 rt) .W64 rt dst
              st [.pure .tlsBase []] (fun s => s.tpidrEl0) hGpr hCond.1 hCond.2
              (fun onExit s tr => ⟨_, arm64_step_mrs_tpidr_wp lm (onExit := onExit) (pc := pc) (rt := rt) (s := s) (tr := tr)⟩)
              (fun envCtx cfg ab onExit env s k _ hTls => by
                refine ⟨[.int .w64 s.tpidrEl0], [], rfl, rfl, ?_⟩
                rw [wpOps_allPureNonDiv _ _ _ _ _ _ _ _ rfl]
                change k (.int .w64 cfg.tlsBase :: env) ⊢ k (.int .w64 s.tpidrEl0 :: env)
                rw [hTls]
                exact AtomSep.Entails.refl _)
          · simp at hChk
        · simp at hChk

/-- Simulation lemma for `UDIV` / `SDIV` via `arm64_step_div_wp` (dual-mode `.erased` & `.traced`). -/
private theorem arm64_sim_div_step
    {useTpidr : Bool}
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (w : RegWidth) (op : DataProc2Op) (rd rn rm : Reg)
    (st st' : Arm64StepState) (ops : List Op)
    (hdiv : op = .UDIV ∨ op = .SDIV)
    (hChk : arm64AluGprCheck cc rd st ops
      (let iw := arm64RegWidthToW w
       let bop : BinOp := match op with | .UDIV => .udiv | _ => .sdiv
       match aluReadReg iw false rn st.locMap [] with
       | none => none
       | some (b, lhs) =>
           match aluReadReg iw false rm st.locMap b with
           | none => none
           | some (b, rhs) =>
               let (b, res) := aluEmit b (.bin bop iw) [lhs, rhs]
               some (aluFinishGpr w b res)) = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) (.dataProc2 w op rd rn rm) st st' ops := by
  unfold arm64AluGprCheck at hChk
  by_cases hz : arm64IsZr rd = true
  · simp only [hz, ↓reduceIte] at hChk
    split at hChk <;> simp_all
    subst hChk
    refine arm64_sim_noop_wp lm ctx cc pc (.dataProc2 w op rd rn rm) st fun onExit s tr => ?_
    have heval : AtomSep.evalPureInstr? pc (.dataProc2 w op rd rn rm) (AtomSep.MachineRegs.ofState s) =
        some (pc + 4#64, AtomSep.MachineRegs.ofState s) := by
      unfold AtomSep.evalPureInstr? AtomSep.evalDataProc2Pure
      rcases hdiv with rfl | rfl <;> cases w <;> simp only [writeReg_isZr_eq _ _ hz]
    exact ⟨_, arm64_step_div_wp_opt useTpidr lm hdiv heval (onExit := onExit) (tr := tr)⟩
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hChk
    have hGprDiv : ∀ (op' : DataProc2Op) (bop : BinOp)
        (hdiv' : op' = .UDIV ∨ op' = .SDIV)
        (hBop : bop = match op' with | .UDIV => .udiv | _ => .sdiv),
        (match arm64GprLoc? rd with
         | none => none
         | some dst =>
             if !(@PreservedMap.hasInReg Arm64Loc arm64LocDecEq st.savedMap dst) &&
                @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState [dst] then
               match (match aluReadReg (arm64RegWidthToW w) false rn st.locMap [] with
                 | none => none
                 | some (b, lhs) =>
                     match aluReadReg (arm64RegWidthToW w) false rm st.locMap b with
                     | none => none
                     | some (b, rhs) =>
                         let (b, res) := aluEmit b (.bin bop (arm64RegWidthToW w)) [lhs, rhs]
                         some (aluFinishGpr w b res)) with
               | none => none
               | some expOps =>
                   if arm64OpsEq ops expOps then
                     some { st with locMap := @LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap ops.length) dst 0 }
                   else none
             else none) = some st' →
        Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) (.dataProc2 w op' rd rn rm) st st' ops := by
      intro op' bop hdiv' hBop hC
      let iw := arm64RegWidthToW w
      have hBopDiv : bop.isDiv = true := by rcases hdiv' with rfl | rfl <;> subst hBop <;> rfl
      cases hGpr : arm64GprLoc? rd with
      | none => simp [hGpr] at hC
      | some dst =>
          simp only [hGpr, Bool.and_eq_true, Bool.not_eq_true'] at hC
          split at hC
          · rename_i hCond
            cases hR1 : aluReadReg iw false rn st.locMap [] with
            | none => simp [iw, hR1] at hC
            | some p1 =>
                rcases p1 with ⟨b1, lhs⟩; simp only [iw, hR1] at hC
                cases hR2 : aluReadReg iw false rm st.locMap b1 with
                | none => simp [iw, hR2] at hC
                | some p2 =>
                    rcases p2 with ⟨b2, rhs⟩
                    simp only [iw, hR2] at hC
                    split at hC
                    · rename_i hOpsEq
                      have hOps : ops = aluFinishGpr w (aluEmit b2 (.bin bop iw) [lhs, rhs]).1
                          (aluEmit b2 (.bin bop iw) [lhs, rhs]).2 := by simpa [iw] using hOpsEq
                      cases hC; subst hOps
                      let resFn : _root_.Arm64.State → BitVec 64 := fun s =>
                        (evalBinOp bop iw ((s.readReg64 rn).truncate iw.bits) ((s.readReg64 rm).truncate iw.bits)).zeroExtend 64
                      have hEvalDiv : ∀ s : _root_.Arm64.State,
                          AtomSep.evalPureInstr? pc (.dataProc2 w op' rd rn rm) (AtomSep.MachineRegs.ofState s) =
                            some (pc + 4#64, (AtomSep.MachineRegs.ofState s).writeReg w rd (resFn s)) := by
                        intro s
                        have hRn32 : ((AtomSep.MachineRegs.ofState s).readReg .W32 rn).truncate 32 = (s.readReg64 rn).truncate 32 := by
                          simp [AtomSep.MachineRegs.readReg_ofState, _root_.Arm64.CpuState.readReg, _root_.Arm64.CpuState.readReg32]
                        have hRm32 : ((AtomSep.MachineRegs.ofState s).readReg .W32 rm).truncate 32 = (s.readReg64 rm).truncate 32 := by
                          simp [AtomSep.MachineRegs.readReg_ofState, _root_.Arm64.CpuState.readReg, _root_.Arm64.CpuState.readReg32]
                        have hRn64 : (AtomSep.MachineRegs.ofState s).readReg .W64 rn = s.readReg64 rn := by
                          simp [AtomSep.MachineRegs.readReg_ofState, _root_.Arm64.CpuState.readReg]
                        have hRm64 : (AtomSep.MachineRegs.ofState s).readReg .W64 rm = s.readReg64 rm := by
                          simp [AtomSep.MachineRegs.readReg_ofState, _root_.Arm64.CpuState.readReg]
                        rcases hdiv' with rfl | rfl <;> subst hBop <;> cases w
                        · dsimp only [AtomSep.evalPureInstr?, AtomSep.evalDataProc2Pure, resFn, iw,
                            arm64RegWidthToW, W.bits, evalBinOp]
                          congr 2
                          rw [hRn32, hRm32]
                          by_cases h : (s.readReg64 rm).truncate 32 = 0#32
                          · simp only [h, beq_self_eq_true, BitVec.toNat_ofNat, Nat.zero_mod, ↓reduceIte]
                          · have hn : ((s.readReg64 rm).truncate 32).toNat ≠ 0 := fun hz => h (BitVec.eq_of_toNat_eq hz)
                            simp only [beq_iff_eq, h, hn, ↓reduceIte]
                        · dsimp only [AtomSep.evalPureInstr?, AtomSep.evalDataProc2Pure, resFn, iw,
                            arm64RegWidthToW, W.bits, evalBinOp]
                          congr 2
                          rw [hRn64, hRm64]
                          simp only [BitVec.truncate_eq_setWidth, BitVec.setWidth_eq]
                          by_cases h : s.readReg64 rm = 0#64
                          · simp only [h, beq_self_eq_true, BitVec.toNat_ofNat, Nat.zero_mod, ↓reduceIte]
                          · have hn : (s.readReg64 rm).toNat ≠ 0 := fun hz => h (BitVec.eq_of_toNat_eq hz)
                            simp only [beq_iff_eq, h, hn, ↓reduceIte]
                        · dsimp only [AtomSep.evalPureInstr?, AtomSep.evalDataProc2Pure, resFn, iw,
                            arm64RegWidthToW, W.bits, evalBinOp]
                          congr 2
                          rw [hRn32, hRm32]
                          by_cases h : (s.readReg64 rm).truncate 32 = 0#32
                          · simp only [h, beq_self_eq_true, BitVec.toInt_zero, ↓reduceIte]
                          · have hn : ((s.readReg64 rm).truncate 32).toInt ≠ 0 := fun hz => h (BitVec.eq_of_toInt_eq hz)
                            simp only [beq_iff_eq, h, hn, ↓reduceIte]
                        · dsimp only [AtomSep.evalPureInstr?, AtomSep.evalDataProc2Pure, resFn, iw,
                            arm64RegWidthToW, W.bits, evalBinOp]
                          congr 2
                          rw [hRn64, hRm64]
                          simp only [BitVec.truncate_eq_setWidth, BitVec.setWidth_eq]
                          by_cases h : s.readReg64 rm = 0#64
                          · simp only [h, beq_self_eq_true, BitVec.toInt_zero, ↓reduceIte]
                          · have hn : (s.readReg64 rm).toInt ≠ 0 := fun hz => h (BitVec.eq_of_toInt_eq hz)
                            simp only [beq_iff_eq, h, hn, ↓reduceIte]
                      refine arm64_sim_gpr_write_step lm ctx cc pc (.dataProc2 w op' rd rn rm) w rd dst
                        st _ resFn hGpr hCond.1 hCond.2
                        (fun onExit s tr => ⟨_, arm64_step_div_wp_opt useTpidr lm hdiv' (hEvalDiv s) (onExit := onExit) (tr := tr)⟩)
                        (fun envCtx cfg ab onExit env s k hMatch _ => by
                          rcases pureState_readReg (pureState_nil (arm64V4Arch.symAddr envCtx) ab cfg.tlsBase env) hMatch hR1
                            with ⟨pu1, hs1, hwf1, hev1, _⟩
                          rcases pureState_readReg hs1 hMatch hR2 with ⟨pu2, hs2, hwf2, hev2, hpres2⟩
                          have hLhs := hpres2 lhs hwf1
                          let resW : BitVec iw.bits :=
                            evalBinOp bop iw ((s.readReg64 rn).truncate iw.bits) ((s.readReg64 rm).truncate iw.bits)
                          let divOp : Op := .pure (.bin bop iw) ([lhs, rhs].map (AluRef.toVar b2.length))
                          have hArg0 : envGet (pu2 ++ env) (lhs.toVar b2.length) = .int iw ((s.readReg64 rn).truncate iw.bits) := by
                            rw [← hs2.len, AluRef.envGet_toVar (by rw [hs2.len]; exact hLhs.1), hLhs.2, hev1]
                          have hArg1 : envGet (pu2 ++ env) (rhs.toVar b2.length) = .int iw ((s.readReg64 rm).truncate iw.bits) := by
                            rw [← hs2.len, AluRef.envGet_toVar (by rw [hs2.len]; exact hwf2), hev2]
                          have hEvD : evalCorePureOp (arm64V4Arch.symAddr envCtx) ab (arm64V4Arch.tlsBase cfg)
                              (.bin bop iw) (envGetList (pu2 ++ env) ([lhs, rhs].map (AluRef.toVar b2.length))) =
                              .int iw resW := by
                            simp only [envGetList, List.map_cons, List.map_nil, hArg0, hArg1,
                              evalCorePureOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt_int]
                            rfl
                          cases w with
                          | W32 =>
                              have hOpsSplit : aluFinishGpr .W32 (aluEmit b2 (.bin bop iw) [lhs, rhs]).1
                                  (aluEmit b2 (.bin bop iw) [lhs, rhs]).2 = b2 ++ (divOp :: [.pure (.zext .w32 .w64) [0]]) := by
                                simp [aluFinishGpr, aluEmit, divOp, AluRef.toVar, List.append_assoc]
                              refine ⟨.int .w64 (resW.zeroExtend 64) :: .int .w32 resW :: pu2,
                                .int .w32 resW :: pu2, ?_, ?_, ?_⟩
                              · rw [hOpsSplit]; simp [hs2.len]
                              · simp [resFn, resW, iw, arm64RegWidthToW, W.bits, truncToRegWidth,
                                  BitVec.truncate_eq_setWidth, 
                                  BitVec.setWidth_setWidth_of_le]
                              · have hApp := wpOps_append arm64V4Arch lm envCtx cfg ab onExit
                                  b2 (divOp :: [.pure (.zext .w32 .w64) [0]]) env k
                                rw [hOpsSplit, hApp,
                                  wpOps_allPureNonDiv lm envCtx cfg ab onExit b2 env _ hs2.pure]
                                change wpOps arm64V4Arch lm envCtx cfg ab onExit (divOp :: [.pure (.zext .w32 .w64) [0]])
                                  (evalPureOps (arm64V4Arch.symAddr envCtx) ab cfg.tlsBase b2 env) k ⊢ _
                                rw [hs2.eval]
                                simp only [wpOps, wpOp, divOp, hBopDiv, ↓reduceIte]
                                rw [hEvD]
                                refine AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
                                simp only [envGetList, envGet, List.map_cons, List.map_nil,
                                  List.getD_cons_zero, evalCorePureOp, argAt, W.bits, iw, arm64RegWidthToW]
                                exact AtomSep.Entails.refl _
                          | W64 =>
                              have hOpsSplit : aluFinishGpr .W64 (aluEmit b2 (.bin bop iw) [lhs, rhs]).1
                                  (aluEmit b2 (.bin bop iw) [lhs, rhs]).2 = b2 ++ [divOp] := by
                                simp [aluFinishGpr, aluEmit, divOp, AluRef.toVar]
                              refine ⟨.int .w64 resW :: pu2, pu2, ?_, ?_, ?_⟩
                              · rw [hOpsSplit]; simp [hs2.len]
                              · simp [resFn, resW, iw, arm64RegWidthToW, W.bits, truncToRegWidth,
                                  ]
                              · have hApp := wpOps_append arm64V4Arch lm envCtx cfg ab onExit b2 [divOp] env k
                                rw [hOpsSplit, hApp,
                                  wpOps_allPureNonDiv lm envCtx cfg ab onExit b2 env _ hs2.pure]
                                change wpOps arm64V4Arch lm envCtx cfg ab onExit [divOp]
                                  (evalPureOps (arm64V4Arch.symAddr envCtx) ab cfg.tlsBase b2 env) k ⊢ _
                                rw [hs2.eval]
                                simp only [wpOps, wpOp, divOp, hBopDiv, ↓reduceIte]
                                rw [hEvD]
                                exact AtomSep.sepConj_elim_right _ _)
                    · simp at hC
          · simp at hC
    rcases hdiv with rfl | rfl
    · exact hGprDiv .UDIV .udiv (Or.inl rfl) rfl hChk
    · exact hGprDiv .SDIV .sdiv (Or.inr rfl) rfl hChk

/-- Concrete single-step WP for any non-DIT `SimdThreeSame` instruction in `.traced` mode via
    `AtomSep.ReachesEff.step_pure_instr_eff` + `AtomSep.EffStep.ct_zero`. -/
private theorem arm64_step_simdThreeSame_nonDit_traced_wp
    {useTpidr : Bool}
    {onExit : AsmCore.Process.ProcessOutcome → List (AsmCore.Effect RegWidth) → Prop}
    {pc : BitVec 64} {q u : Bool} {size : BitVec 2} {rm : VReg} {opcode : BitVec 5}
    {rn rd : VReg} {s : _root_.Arm64.State}
    {rb' : AtomSep.MachineRegs} {tr : List (AsmCore.Effect RegWidth)}
    (heval : AtomSep.evalPureInstr? pc (.simdThreeSame q u size rm opcode rn rd)
      (AtomSep.MachineRegs.ofState s) = some (pc + 4#64, rb'))
    (hNonDit : _root_.Arm64.simdThreeSameOpTiming q u size opcode = .nonDit)
    (hDitPresAll : ∀ st : _root_.Arm64.State,
      (execInstPure (.simdThreeSame q u size rm opcode rn rd) st).dit = st.dit) :
    let insn := Instr.simdThreeSame q u size rm opcode rn rd
    let s0 : _root_.Arm64.State := { s with pc := pc, status := .Running, dit := true }
    let effs := .pc pc :: instEffects s0 (execInstPure insn s0) insn
    (arm64ModeCtx .traced ∗ (arm64L0MachineOpt useTpidr).ditCtx .traced ∗ arm64DecodedAt pc insn ∗
      arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes .traced tr) ⊢
      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
        (arm64StateOwnOpt useTpidr (arm64ApplyRegs rb' s) ∗
          (arm64L0MachineOpt useTpidr).leakRes .traced (tr ++ effs)) := by
  intro insn s0 effs
  unfold arm64DecodedAt arm64ModeCtx arm64StateOwnOpt
  simp only [arm64L0MachineOpt_ditCtx_traced, arm64L0MachineOpt_leakRes_traced, arm64LeakInv]
  refine AtomSep.Entails.trans (by sep_perm : _ ⊢
    (∃ₛ word : BitVec 32,
      (⌜pc.toNat % 4 = 0 ∧ _root_.Arm64.decode word = some insn ∧
          (insn = .system false 0#16 → word = AtomSep.svc0InstrWord)⌝ ∗
        AtomSep.codeAt pc (AsmCore.leBytes32 word))) ∗
      AtomSep.pure (AsmCore.ctTrace? tr = some tr) ∗
      AtomSep.effectsIgnored ∗ AtomSep.ditOwn .discarded true ∗
      AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗
      AtomSep.ctTraceOwn tr) ?_
  rw [AtomSep.sepExists_sepConj_left]
  refine AtomSep.sepExists_elim fun word => ?_
  refine AtomSep.Entails.trans (by sep_perm : _ ⊢
    ⌜pc.toNat % 4 = 0 ∧ _root_.Arm64.decode word = some insn ∧
        (insn = .system false 0#16 → word = AtomSep.svc0InstrWord)⌝ ∗
      AtomSep.pure (AsmCore.ctTrace? tr = some tr) ∗
      AtomSep.codeAt pc (AsmCore.leBytes32 word) ∗
      AtomSep.effectsIgnored ∗ AtomSep.ditOwn .discarded true ∗
      AtomSep.regsOwn (AtomSep.MachineRegs.ofState s) ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗
      AtomSep.ctTraceOwn tr) ?_
  refine AtomSep.pure_sepConj_elim_left (φ := pc.toNat % 4 = 0 ∧ _root_.Arm64.decode word = some insn ∧
      (insn = .system false 0#16 → word = AtomSep.svc0InstrWord)) fun ⟨halign, hdec, _⟩ => ?_
  refine AtomSep.pure_sepConj_elim_left (φ := AsmCore.ctTrace? tr = some tr) fun hTrCt => ?_
  have hEffsEq : ∀ st : _root_.Arm64.State,
      st.dit = true → AtomSep.MachineRegs.ofState st = AtomSep.MachineRegs.ofState s →
      .pc pc :: instEffects st (execInstPure insn st) insn = effs := by
    intro st hdit hrb
    have hvEq : ∀ v : VReg, st.vregs.read v = s.vregs.read v := by
      intro v
      have h1 := Arm64Loc.readMachineRegs_ofState st (Arm64Loc.ofVReg v)
      have h2 := Arm64Loc.readMachineRegs_ofState s (Arm64Loc.ofVReg v)
      rw [hrb, h2] at h1
      simp only [Arm64Loc.ofVReg, Arm64Loc.readLoc_v_eq_readVReg128,
        BitVec.ofNat_toNat, BitVec.setWidth_eq, Val.v128.injEq,
        _root_.Arm64.CpuState.readVReg128] at h1
      exact h1.symm
    have hNotDit : _root_.Arm64.isDitCovered (.simdThreeSame q u size rm opcode rn rd) = false := by
      show (_root_.Arm64.simdThreeSameOpTiming q u size opcode == .ditSafe) = false
      rw [hNonDit]; rfl
    simp only [effs, s0, insn, instEffects, instEffectsBase, hNotDit,
      _root_.Arm64.nonDitDataVals, _root_.Arm64.vregWords, hvEq, hdit]
  have hNotDit : _root_.Arm64.isDitCovered (.simdThreeSame q u size rm opcode rn rd) = false := by
    show (_root_.Arm64.simdThreeSameOpTiming q u size opcode == .ditSafe) = false
    rw [hNonDit]; rfl
  have hNotVar : (_root_.Arm64.simdThreeSameOpTiming q u size opcode == .varTime) = false := by
    rw [hNonDit]; rfl
  have hCtEffs : AsmCore.ctTrace? effs = some effs := by
    simp [effs, insn, instEffects, instEffectsBase, hNotDit, hNotVar,
      _root_.Arm64.nonDitDataVals, _root_.Arm64.vregWords, AsmCore.ctTrace?, AsmCore.ctEffect?]
  have hSyscEffs : AsmCore.syscallTrace effs = [] := by
    simp [effs, insn, instEffects, instEffectsBase, hNotDit, hNotVar,
      _root_.Arm64.nonDitDataVals, _root_.Arm64.vregWords, AsmCore.syscallTrace]
  have hMemEffs : AsmCore.memAccessBytes effs = 0 := by
    simp [effs, insn, instEffects, instEffectsBase, hNotDit, hNotVar,
      _root_.Arm64.nonDitDataVals, _root_.Arm64.vregWords, AsmCore.memAccessBytes]
  have hEffStep : AtomSep.EffStep (fun d => d = effs) (fun d => d = true) id
      (AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn tr ∗ AtomSep.ditOwn .discarded true)
      (AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn (tr ++ effs) ∗ AtomSep.ditOwn .discarded true) :=
    AtomSep.EffStep.ct_zero
      (fun _ hd => by rw [hd]; exact hCtEffs)
      (fun _ hd => by rw [hd]; exact hSyscEffs)
      (fun _ hd => by rw [hd]; exact hMemEffs)
  have hStep := AtomSep.ReachesEff.step_pure_instr_eff (onExit := onExit)
    (nextPc := pc + 4#64) (rb' := rb') halign hdec (h_not_svc := by simp [insn]) hEffStep (by
      intro st hrun hpc hrb hdit
      have heval' : AtomSep.evalPureInstr? pc insn (AtomSep.MachineRegs.ofState st) =
          some (pc + 4#64, rb') := by
        rw [hrb]; exact heval
      have hS := AtomSep.evalPureInstr?_sound (s := st) hpc heval'
      have hDitPres : (execInstPure insn st).dit = st.dit := hDitPresAll st
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hDitPres⟩
      · rw [hS]; simp [hrun]
      · rw [hS]; simp
      · rw [hS]; simp [AtomSep.MachineRegs.ofState_setPC, AtomSep.MachineRegs.ofState_setDit,
          AtomSep.MachineRegs.ofState_applyToState]
      · exact hEffsEq st hdit hrb
      · rw [hS]; rfl
      · rw [hS]; rfl
      · rw [hS]; rfl
      · rw [hS]; rfl
      · rw [hS]; rfl
      · rw [hS]; rfl
      · rw [hS]; rfl
      · rw [hS]; rfl
      · rw [hS]; rfl
      · rw [hS]; rfl
      · rw [hS]; rfl
      · rw [hS]; rfl)
  have hTrApp : AsmCore.ctTrace? (tr ++ effs) = some (tr ++ effs) := by
    unfold AsmCore.ctTrace? at hTrCt hCtEffs ⊢
    simp [List.mapM_append, hTrCt, hCtEffs]
  have hWp := AtomSep.Effects.wpAtEff_of_reachesEff hStep
  have hWpF : ((AtomSep.codeAt pc (AsmCore.leBytes32 word) ∗
      (AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn tr ∗ AtomSep.ditOwn .discarded true) ∗
      AtomSep.regsOwn (AtomSep.MachineRegs.ofState s)) ∗
      arm64TpidrOwnOpt useTpidr s.tpidrEl0) ⊢
      AtomSep.Effects.WpAtEff onExit pc (fun pc' =>
        (⌜pc' = pc + 4#64⌝ ∗ ((AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn (tr ++ effs) ∗
          AtomSep.ditOwn .discarded true) ∗ AtomSep.regsOwn rb')) ∗
          arm64TpidrOwnOpt useTpidr s.tpidrEl0) :=
    AtomSep.Entails.trans (AtomSep.IPM.IpmLogic.sepConj_mono_left _ hWp)
      (AtomSep.Effects.wpAtEff_frame (arm64TpidrOwnOpt useTpidr s.tpidrEl0))
  refine AtomSep.Entails.trans ?_ (AtomSep.Effects.wpAtEff_mono (Q1 := fun pc' =>
    (⌜pc' = pc + 4#64⌝ ∗ ((AtomSep.effectsIgnored ∗ AtomSep.ctTraceOwn (tr ++ effs) ∗
      AtomSep.ditOwn .discarded true) ∗ AtomSep.regsOwn rb')) ∗
      arm64TpidrOwnOpt useTpidr s.tpidrEl0) ?_)
  · refine AtomSep.Entails.trans (by sep_perm) hWpF
  · intro pc'
    refine AtomSep.Entails.trans (by sep_perm : _ ⊢ ⌜pc' = pc + 4#64⌝ ∗
      (AtomSep.regsOwn rb' ∗ arm64TpidrOwnOpt useTpidr s.tpidrEl0 ∗ AtomSep.ctTraceOwn (tr ++ effs)) ∗
      (AtomSep.effectsIgnored ∗ AtomSep.ditOwn .discarded true)) ?_
    refine AtomSep.IPM.IpmLogic.sepConj_mono_right _ ?_
    refine AtomSep.Entails.trans (AtomSep.sepConj_elim_left _ _) ?_
    rw [← arm64ApplyRegs_ofState rb' s, ← arm64ApplyRegs_tpidr rb' s]
    refine AtomSep.Entails.trans (AtomSep.pure_sepConj_intro_left (φ := AsmCore.ctTrace? (tr ++ effs) = some (tr ++ effs)) hTrApp (AtomSep.Entails.refl _)) ?_
    change _ ⊢ ((AtomSep.regsOwn (AtomSep.MachineRegs.ofState (arm64ApplyRegs rb' s)) ∗
        arm64TpidrOwnOpt useTpidr (arm64ApplyRegs rb' s).tpidrEl0) ∗
      AtomSep.ctTraceOwn (tr ++ effs) ∗ ⌜AsmCore.ctTrace? (tr ++ effs) = some (tr ++ effs)⌝)
    sep_perm

/-- Every classified `Arm64Raw` island succeeds under `evalPureInstr?`, preserves `dit`, and has
    zero memory/syscall effects (plus `isCtPureNoEff` for `.ditSafe` islands and non-DIT
    `simdThreeSame` characterization for `.leakInputs` islands). -/
private theorem arm64Raw_evalPure_props {pc : BitVec 64} {insn : Instr}
    {r : RawId} {inLocs outLocs : List Arm64Loc} {eff : RawEffect} {timing : RawTiming}
    {retTys : List Ty} (rb : AtomSep.MachineRegs)
    (hCls : arm64RawClassify insn = some (r, inLocs, outLocs))
    (hTbl : arm64RawTable r = some (eff, timing, retTys)) :
    (∃ rb', AtomSep.evalPureInstr? pc insn rb = some (pc + 4#64, rb')) ∧
    (∀ st : _root_.Arm64.State, (execInstPure insn st).dit = st.dit) ∧
    AtomSep.Effects.isZeroMemNoSvc insn = true ∧
    (timing = .ditSafe → AtomSep.Effects.isCtPureNoEff insn = true) ∧
    (timing = .leakInputs →
      ∃ q u size rm opcode rn rd,
        insn = .simdThreeSame q u size rm opcode rn rd ∧
        _root_.Arm64.simdThreeSameOpTiming q u size opcode = .nonDit) := by
  have hCases := arm64RawClassify_cases hCls
  clear hCls
  rcases hCases with hCls | ⟨_, hSimd⟩
  · cases insn with
    | aes op rd rn =>
        simp only [arm64RawClassifyLegacy] at hCls
        cases op <;> simp only [Option.some.injEq, Prod.mk.injEq] at hCls <;>
          rcases hCls with ⟨rfl, _, _⟩ <;> simp [arm64RawTable, Arm64RawId.ofRawId?_toRawId] at hTbl <;>
          rcases hTbl with ⟨_, rfl, _⟩ <;>
          exact ⟨⟨_, by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalAesPure?]⟩,
            fun st => rfl, rfl, fun _ => rfl, (fun h => by cases h)⟩
    | simdPmull q is64 rm rn rd =>
        simp only [arm64RawClassifyLegacy] at hCls
        split at hCls
        · rename_i hq
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hq
          rcases hq with ⟨rfl, rfl⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hCls
          rcases hCls with ⟨rfl, _, _⟩
          simp [arm64RawTable, Arm64RawId.ofRawId?_toRawId] at hTbl
          rcases hTbl with ⟨_, rfl, _⟩
          exact ⟨⟨_, by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdPmullPure?]⟩,
            fun st => rfl, rfl, fun _ => rfl, (fun h => by cases h)⟩
        · cases hCls
    | cryptoSha3Reg opcode rm rn rd =>
        simp only [arm64RawClassifyLegacy] at hCls
        split at hCls
        · rename_i hop
          have hop' : opcode = 4#3 := by simpa using hop
          subst hop'
          simp only [Option.some.injEq, Prod.mk.injEq] at hCls
          rcases hCls with ⟨rfl, _, _⟩
          simp [arm64RawTable, Arm64RawId.ofRawId?_toRawId] at hTbl
          rcases hTbl with ⟨_, rfl, _⟩
          exact ⟨⟨_, by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalCryptoSha3RegPure?, evalCryptoSha3Reg, AtomSep.liftSimdResult?]; rfl⟩,
            fun st => by dsimp only [execInstPure, evalCryptoSha3Reg, applySimdResult]; rfl,
            rfl, fun _ => rfl, (fun h => by cases h)⟩
        · cases hCls
    | simdTwoRegMisc q u size opcode rn rd =>
        simp only [arm64RawClassifyLegacy] at hCls
        split at hCls
        · rename_i hc
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
          rcases hc with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hCls
          rcases hCls with ⟨rfl, _, _⟩
          simp [arm64RawTable, Arm64RawId.ofRawId?_toRawId] at hTbl
          rcases hTbl with ⟨_, rfl, _⟩
          exact ⟨⟨_, by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdTwoRegMiscPure?, evalSimdTwoRegMiscExt, evalSimdTwoRegMiscExtSatFlags, AtomSep.liftSimdSatResult?]; rfl⟩,
            fun st => by dsimp only [execInstPure, evalSimdTwoRegMiscExt, evalSimdTwoRegMiscExtSatFlags, applySimdSatResult]; rfl,
            rfl, fun _ => rfl, (fun h => by cases h)⟩
        · cases hCls
    | fpDataProc2 ftype rm opcode rn rd =>
        simp only [arm64RawClassifyLegacy] at hCls
        split at hCls
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          rcases hc with ⟨rfl, rfl⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hCls
          rcases hCls with ⟨rfl, _, _⟩
          simp [arm64RawTable, Arm64RawId.ofRawId?_toRawId] at hTbl
          rcases hTbl with ⟨_, rfl, _⟩
          exact ⟨⟨_, by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalFpDataProc2Pure?]; rfl⟩,
            fun st => rfl, rfl, (fun h => by cases h), (fun h => by cases h)⟩
        · cases hCls
    | fpDataProc1 ftype opcode rn rd =>
        simp only [arm64RawClassifyLegacy] at hCls
        split at hCls
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq] at hc
          rcases hc with ⟨rfl, rfl⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hCls
          rcases hCls with ⟨rfl, _, _⟩
          simp [arm64RawTable, Arm64RawId.ofRawId?_toRawId] at hTbl
          rcases hTbl with ⟨_, rfl, _⟩
          exact ⟨⟨_, by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalFpDataProc1Pure?]; rfl⟩,
            fun st => rfl, rfl, (fun h => by cases h), (fun h => by cases h)⟩
        · cases hCls
    | dataProc3 w op rd rn rm ra =>
        simp only [arm64RawClassifyLegacy] at hCls
        cases w <;> cases op <;> cases rd <;> cases rn <;> cases rm <;>
          try (simp at hCls; done)
        all_goals
          dsimp only at hCls
          split at hCls
          · split at hCls
            · split at hCls
              · simp only [Option.some.injEq, Prod.mk.injEq] at hCls
                rcases hCls with ⟨rfl, _, _⟩
                simp [arm64RawTable, Arm64RawId.ofRawId?_toRawId] at hTbl
                rcases hTbl with ⟨_, rfl, _⟩
                exact ⟨⟨_, by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalDataProc3Pure]⟩,
                  fun st => rfl, rfl, fun _ => rfl, (fun h => by cases h)⟩
              · cases hCls
            · cases hCls
          · cases hCls
    | simdThreeSame q u size rm opcode rn rd =>
        simp only [arm64RawClassifyLegacy] at hCls
        split at hCls
        · rename_i hc
          simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hc
          rcases hc with ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩
          simp only [Option.some.injEq, Prod.mk.injEq] at hCls
          rcases hCls with ⟨rfl, _, _⟩
          simp [arm64RawTable, Arm64RawId.ofRawId?_toRawId] at hTbl
          rcases hTbl with ⟨_, rfl, _⟩
          exact ⟨⟨_, by dsimp only [AtomSep.evalPureInstr?, AtomSep.evalSimdThreeSamePure?, evalSimdThreeSameExt, evalSimdThreeSameExtSatFlags, AtomSep.liftSimdSatResult?]; rfl⟩,
            fun st => by dsimp only [execInstPure, evalSimdThreeSameExt, evalSimdThreeSameExtSatFlags, applySimdSatResult]; rfl,
            rfl, (fun h => by cases h),
            fun _ => ⟨true, false, 0b00#2, rm, 0b00001#5, rn, rd, rfl, rfl⟩⟩
        · cases hCls
    | _ => simp [arm64RawClassifyLegacy] at hCls
  · have hGe := arm64RawSimdClassify_disjoint_legacy hSimd
    rw [arm64RawTable_of_ge_0x100 hGe] at hTbl
    rcases arm64RawSimd_evalPure_props (pc := pc) rb hSimd hTbl with
      ⟨hEval, hDit, hZero, hCt, _⟩
    refine ⟨hEval, hDit, hZero, hCt, fun hLeak => ?_⟩
    subst hLeak
    rcases arm64RawSimd_leakInputs_is_simdThreeSame hSimd hTbl with
      ⟨q, u, size, rm, opcode, rn, rd, hEq, hNotDit⟩
    subst hEq
    have hEff := arm64RawSimd_leakInputs_effs ({ os := {} } : _root_.Arm64.State) hSimd hTbl
    have hND : _root_.Arm64.simdThreeSameOpTiming q u size opcode = .nonDit := by
      cases ht : _root_.Arm64.simdThreeSameOpTiming q u size opcode with
      | nonDit => rfl
      | ditSafe =>
        have : (_root_.Arm64.simdThreeSameOpTiming q u size opcode == .ditSafe) = false := hNotDit
        rw [ht] at this; cases this
      | varTime =>
        simp only [instEffects, instEffectsBase, _root_.Arm64.nonDitDataVals, hNotDit, ht,
          Bool.and_false, Bool.false_eq_true, ↓reduceIte,
          show (OpTiming.varTime == OpTiming.varTime) = true from rfl] at hEff
        cases hEff
    exact ⟨q, u, size, rm, opcode, rn, rd, rfl, hND⟩

private theorem readLoc_writeLocs_of_same_regs (s1 s2 : _root_.Arm64.State)
    (hEq : ∀ l, Arm64Loc.readLoc s1 l = Arm64Loc.readLoc s2 l)
    (updates : List (Arm64Loc × Val)) :
    ∀ l, Arm64Loc.readLoc (Arm64Loc.writeLocs s1 updates) l =
      Arm64Loc.readLoc (Arm64Loc.writeLocs s2 updates) l := by
  induction updates generalizing s1 s2 with
  | nil => exact hEq
  | cons p rest ih =>
      rcases p with ⟨loc, v⟩
      apply ih
      intro l
      by_cases hll : loc = l
      · subst hll
        cases loc <;> simp [Arm64Loc.readLoc, Arm64Loc.writeLoc,
          _root_.Arm64.CpuState.writeVReg128,
          _root_.Arm64.RegFile.read, _root_.Arm64.RegFile.write,
          _root_.Arm64.VRegFile.read, _root_.Arm64.VRegFile.write]
      · rw [Arm64Loc.readLoc_writeLoc_other s1 hll, Arm64Loc.readLoc_writeLoc_other s2 hll]
        exact hEq l

/-- Zero-assumption soundness for all 12 `Arm64RawId` pure islands in both `.erased` and `.traced`
    modes (fail-closed on `.varTime` in `.traced`, directly proving `.ditSafe`, `.varTime` in
    `.erased`, and `.leakInputs` `simdSqadd16B`). -/
private theorem arm64_sim_island_step
    {useTpidr : Bool}
    (hRelIrrel : ∀ cfg1 cfg2 r ins outs, arm64RawRel cfg1 r ins outs → arm64RawRel cfg2 r ins outs)
    (hStepMk : ∀ cfg insn (s : _root_.Arm64.State),
      s.status = .Running → s.dit = true → cfg.ditEnabled = true →
      arm64RawStep cfg insn s
        { _root_.Arm64.execInstPure insn s with pc := s.pc, fpsr := s.fpsr }
        (.pc s.pc :: _root_.Arm64.instEffects s (_root_.Arm64.execInstPure insn s) insn))
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (st : Arm64StepState) (op : Op)
    (r : RawId) (inLocs outLocs : List Arm64Loc) (locMap' : LocMap Arm64Loc)
    (hCls : arm64RawClassify insn = some (r, inLocs, outLocs))
    (hDisj : @PreservedMap.disjointInReg Arm64Loc arm64LocDecEq st.savedMap outLocs = true)
    (hRetDisj : @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState outLocs = true)
    (hChk : @checkIsaIslandOp _ _ _ Arm64Loc _ arm64LocDecEq
      arm64IslandSpec lm insn st.locMap op = some locMap') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) insn st { st with locMap := locMap' } [op] := by
  unfold checkIsaIslandOp at hChk
  simp only [arm64IslandSpec_classify, arm64IslandSpec_eligibleLocs, arm64IslandSpec_table, hCls] at hChk
  cases op with
  | isaRaw r' argVars =>
      simp only [Bool.and_eq_true, beq_iff_eq] at hChk
      split at hChk
      · rename_i hCond1
        rcases hCond1 with ⟨⟨rfl, _hEligIn⟩, hEligOut⟩
        cases hTbl : arm64RawTable r with
        | none => simp [hTbl] at hChk
        | some tbl =>
            rcases tbl with ⟨eff, timing, retTys⟩
            simp only [hTbl] at hChk
            cases hRes : @resolveLocs Arm64Loc arm64LocDecEq st.locMap inLocs with
            | none => simp [hRes] at hChk
            | some expArgs =>
                simp only [hRes] at hChk
                split at hChk
                · rename_i hCond2
                  rcases hCond2 with ⟨rfl, hLenOut⟩
                  have hNoVarTime : lm = .traced → timing ≠ .varTime := by
                    intro hlm hvt; subst hlm hvt; simp at hChk
                  have hLocMap' : locMap' = @LocMap.pushLocs Arm64Loc arm64LocDecEq st.locMap outLocs := by
                    cases lm <;> cases timing <;> simp at hChk <;> exact hChk.symm
                  subst hLocMap'
                  refine arm64_sim_of_step_wp lm ctx cc pc (pc + 4#64) insn st _ [.isaRaw r argVars]
                    rfl rfl rfl ?_
                  intro envCtx cfg fs onExit env tr s k hMatch hSp hTls
                  rcases arm64Raw_evalPure_props (pc := pc) (AtomSep.MachineRegs.ofState s) hCls hTbl with
                    ⟨⟨rb', heval⟩, hdit, hzero, hditPure, hSqadd⟩
                  let s0 : _root_.Arm64.State := { s with pc := pc, status := .Running, dit := true }
                  let cfg0 : Arm64CallCfg := { cfg with ditEnabled := true }
                  have hRawStep : arm64RawStep cfg0 insn s0
                      { execInstPure insn s0 with pc := s0.pc, fpsr := s0.fpsr }
                      (.pc s0.pc :: instEffects s0 (execInstPure insn s0) insn) :=
                    hStepMk cfg0 insn s0 rfl rfl rfl
                  rcases arm64RawClassify_sound cfg0 insn r inLocs outLocs s0 _ _ hCls hRawStep with
                    ⟨outs, hRel0, hs0', _⟩
                  have hRead0 : ∀ l, Arm64Loc.readLoc s0 l = Arm64Loc.readLoc s l := by
                    intro l; cases l <;> rfl
                  have hInEq : inLocs.map (Arm64Loc.readLoc s0) = inLocs.map (Arm64Loc.readLoc s) :=
                    List.map_congr_left fun l _ => hRead0 l
                  have hRel : arm64RawRel cfg r (inLocs.map (Arm64Loc.readLoc s)) outs := by
                    rw [← hInEq]
                    exact hRelIrrel cfg0 cfg r _ outs hRel0
                  have hOutTys : outs.map Val.ty = outLocs.map Arm64Loc.ty := by
                    have h1 := arm64RawRel_tys cfg r _ outs eff timing retTys hTbl hRel
                    have h2 := arm64Island_classify_outTys insn r inLocs outLocs eff timing retTys
                      (by simpa [arm64IslandSpec_classify] using hCls)
                      (by simpa [arm64IslandSpec_table] using hTbl)
                    rw [h1, h2]
                  have hOutsLen : outs.length = retTys.length := by
                    have := congrArg List.length
                      (arm64RawRel_tys cfg r _ outs eff timing retTys hTbl hRel)
                    simpa using this
                  let s' := arm64ApplyRegs rb' s
                  let sW := Arm64Loc.writeLocs s (outLocs.zip outs)
                  have hReadEq : ∀ l, Arm64Loc.readLoc s' l = Arm64Loc.readLoc sW l := by
                    intro l
                    have hEvalS0 := AtomSep.evalPureInstr?_sound (s := s0) rfl (by exact heval)
                    have h1 : AtomSep.MachineRegs.ofState (execInstPure insn s0) = rb' := by
                      rw [hEvalS0]
                      simp [AtomSep.MachineRegs.ofState_setPC, AtomSep.MachineRegs.ofState_setDit,
                        AtomSep.MachineRegs.ofState_applyToState]
                    have h2 : Arm64Loc.readLoc (execInstPure insn s0) l =
                        Arm64Loc.readLoc { execInstPure insn s0 with pc := s0.pc, fpsr := s0.fpsr } l := by
                      cases l <;> rfl
                    rw [arm64ApplyRegs_readLoc, ← h1, Arm64Loc.readMachineRegs_ofState, h2, hs0']
                    exact readLoc_writeLocs_of_same_regs s0 s hRead0 (outLocs.zip outs) l
                  have hSp' : s'.sp = { fs with spOffset := st.spOffset }.currentSp := by
                    have h1 := hReadEq .sp
                    simp only [sW, Arm64Loc.readLoc, Val.int.injEq, heq_eq_eq, true_and] at h1
                    have hSpPres := arm64Island_eligible_preserves_sp s outLocs outs
                      (by simpa [arm64IslandSpec_eligibleLocs] using hEligOut)
                    rw [h1]
                    exact hSpPres.trans hSp
                  have hMatch' : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc
                      (@LocMap.pushLocs Arm64Loc arm64LocDecEq st.locMap outLocs) (outs.reverse ++ env) s' :=
                    envMatches_congr _ _ (fun l => (hReadEq l).symm)
                      (LocMap.envMatches_pushLocs_writeLocs (arm64L0MachineOpt useTpidr) hMatch outLocs outs hOutTys)
                  have hPresEq : PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s' =
                      PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s :=
                    (preservedMap_interp_congr { fs with spOffset := st.spOffset } st.savedMap hReadEq).trans
                      (PreservedMap.interp_writeLocs_eq (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset }
                        st.savedMap s outLocs outs hDisj)
                  have hRetEq : retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s' =
                      retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s :=
                    (retAddrRes_congr cc { fs with spOffset := st.spOffset } st.retState hReadEq).trans
                      (retAddrRes_writeLocs_eq (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset }
                        st.retState s outLocs outs hRetDisj)
                  have hWpEnt : wpOps arm64V4Arch lm envCtx cfg fs.ab onExit [.isaRaw r argVars] env k ⊢
                      k (outs.reverse ++ env) := by
                    simp only [wpOps, wpOp, arm64V4Arch_rawTable, arm64V4Arch_rawRel, hTbl]
                    have hArgsEq : envGetList env argVars = inLocs.map (Arm64Loc.readLoc s) :=
                      @resolveLocs_envMatches _root_.Arm64.State Arm64Loc arm64LocDecEq
                        Arm64Loc.readLoc st.locMap env s hMatch inLocs argVars hRes
                    rw [hArgsEq]
                    refine AtomSep.Entails.trans (AtomSep.sepConj_elim_right _ _) ?_
                    refine AtomSep.Entails.trans (AtomSep.sepForall_elim _ outs) ?_
                    exact AtomSep.Entails.trans
                      (AtomSep.pure_sepConj_intro_left (φ := arm64RawRel cfg r (inLocs.map (Arm64Loc.readLoc s)) outs ∧ outs.length = retTys.length) ⟨hRel, hOutsLen⟩ (AtomSep.Entails.refl _))
                      (by rw [AtomSep.sepConj_comm]; exact AtomSep.IPM.IpmLogic.sepImp_mp _ _)
                  have hStepCore : ∃ tr',
                      (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc insn ∗
                        arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr) ⊢
                      (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
                        (arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr') := by
                    cases timing with
                    | ditSafe =>
                        exact ⟨tr ++ [.pc pc], arm64_step_pure_wp_opt useTpidr lm heval (hditPure rfl) hdit⟩
                    | varTime =>
                        cases lm with
                        | traced => exact False.elim (hNoVarTime rfl rfl)
                        | erased => exact ⟨tr ++ [.pc pc], arm64_step_pure_erased_wp_opt useTpidr heval hzero hdit⟩
                    | leakInputs =>
                        cases lm with
                        | erased => exact ⟨tr ++ [.pc pc], arm64_step_pure_erased_wp_opt useTpidr heval hzero hdit⟩
                        | traced =>
                            rcases hSqadd rfl with ⟨q, u, size, rm, opcode, rn, rd, rfl, hNotDit⟩
                            exact ⟨_, arm64_step_simdThreeSame_nonDit_traced_wp heval hNotDit hdit⟩
                  rcases hStepCore with ⟨tr', hStepRaw⟩
                  have hStep := L0Machine.wpAtEffAt_frame (arm64L0MachineOpt useTpidr)
                    (PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                      retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                      k (outs.reverse ++ env)) hStepRaw
                  refine L0Machine.wpAtEffAt_conseq (arm64L0MachineOpt useTpidr) ?_ hStep ?_
                  · refine AtomSep.Entails.trans
                      (AtomSep.IPM.IpmLogic.sepConj_mono_right _
                        (AtomSep.IPM.IpmLogic.sepConj_mono_right _
                          (AtomSep.IPM.IpmLogic.sepConj_mono_right _
                            (AtomSep.IPM.IpmLogic.sepConj_mono_right _
                              (AtomSep.IPM.IpmLogic.sepConj_mono_right _
                                (AtomSep.IPM.IpmLogic.sepConj_mono_right _
                                  (AtomSep.IPM.IpmLogic.sepConj_mono_right _ hWpEnt))))))) ?_
                    change (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc insn ∗
                      arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                      PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                      retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                      k (outs.reverse ++ env)) ⊢
                      ((arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗ arm64DecodedAt pc insn ∗
                        arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr) ∗
                        PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                        retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                        k (outs.reverse ++ env))
                    sep_perm
                  · have hPost := pack_l1StepRel_post (useTpidr := useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
                      _ st.savedMap st.retState s' (outs.reverse ++ env) tr' k
                      hMatch' hSp' (by rw [arm64ApplyRegs_tpidr, hTls])
                    change ((arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr') ∗
                      PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                      retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                      k (outs.reverse ++ env)) ⊢ _
                    rw [← hPresEq, ← hRetEq]
                    exact hPost
                · cases hChk
      · cases hChk
  | _ => simp at hChk

/-! ## 4. Pure Bitvector Equivalence Lemmas -/

private theorem addWithCarry32_add (x y : BitVec 32) :
    (AsmCore.AddWithCarry32 x y false).1 = x + y := by
  simp only [AsmCore.AddWithCarry32, Bool.false_eq_true, ↓reduceIte, BitVec.zero_add]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, Nat.add_comm]

private theorem addWithCarry64_add (x y : BitVec 64) :
    (AsmCore.AddWithCarry64 x y false).1 = x + y := by
  simp only [AsmCore.AddWithCarry64, Bool.false_eq_true, ↓reduceIte, BitVec.zero_add]
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_add, Nat.add_comm]

private theorem addWithCarry32_sub (x y : BitVec 32) :
    (AsmCore.AddWithCarry32 x (~~~y) true).1 = x - y := by
  have h := evalSbb_not_carry .w32 x y true
  simp only [Bool.not_true, evalSbb_false, W.bits, ↓reduceIte] at h
  simp only [AsmCore.AddWithCarry32, ↓reduceIte]
  rw [h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat]
  omega

private theorem addWithCarry64_sub (x y : BitVec 64) :
    (AsmCore.AddWithCarry64 x (~~~y) true).1 = x - y := by
  have h := evalSbb_not_carry .w64 x y true
  simp only [Bool.not_true, evalSbb_false, W.bits, ↓reduceIte] at h
  simp only [AsmCore.AddWithCarry64, ↓reduceIte]
  rw [h]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.truncate_eq_setWidth, BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_setWidth,
    BitVec.toNat_ofNat]
  omega

private theorem evalAddSubNoCarry_val (w : RegWidth) (op : AddSubOp) (x y : BitVec 64)
    (hNoFlag : op = .ADD ∨ op = .SUB) :
    (AtomSep.evalAddSubNoCarry w op x y).2 = none ∧
    (AtomSep.evalAddSubNoCarry w op x y).1 =
      match w, op with
      | .W32, .ADD => (x.truncate 32 + y.truncate 32).zeroExtend 64
      | .W32, .SUB => (x.truncate 32 - y.truncate 32).zeroExtend 64
      | .W64, .ADD => x + y
      | .W64, .SUB => x - y
      | _, _ => 0#64 := by
  rcases hNoFlag with rfl | rfl <;> cases w <;>
    simp [AtomSep.evalAddSubNoCarry, 
      ]

private theorem bv_getLsbD_ge {n : Nat} (x : BitVec n) (i : Nat) (hi : n ≤ i) :
    x.getLsbD i = false := by
  cases h : x.getLsbD i with
  | false => rfl
  | true => exact absurd (BitVec.lt_of_getLsbD h) (by omega)

private theorem bv_eq_of_getLsbD {n : Nat} {a b : BitVec n}
    (h : ∀ i, i < n → a.getLsbD i = b.getLsbD i) : a = b :=
  BitVec.eq_of_getLsbD_eq h

private theorem evalLogicalPure_noFlag (w : RegWidth) (op : LogicalOp) (x y : BitVec 64)
    (hNoFlag : op ≠ .ANDS ∧ op ≠ .BICS) :
    (AtomSep.evalLogicalPure w op x y).2 = none ∧
    (AtomSep.evalLogicalPure w op x y).1 =
      let y' := match op with | .BIC | .ORN | .EON => ~~~(y.truncate (arm64RegWidthToW w).bits)
                              | _ => y.truncate (arm64RegWidthToW w).bits
      let x' := x.truncate (arm64RegWidthToW w).bits
      let res := match op with
        | .AND | .BIC => x' &&& y'
        | .ORR | .ORN => x' ||| y'
        | .EOR | .EON => x' ^^^ y'
        | _ => 0
      res.zeroExtend 64 := by
  rw [AtomSep.evalLogicalPure_eq w op x y default]
  cases op with
  | ANDS => exact absurd rfl hNoFlag.1
  | BICS => exact absurd rfl hNoFlag.2
  | AND =>
      unfold _root_.Arm64.evalLogical
      cases w with
      | W32 =>
          dsimp only [arm64RegWidthToW, W.bits]
          refine ⟨by simp, bv_eq_of_getLsbD fun i hi => ?_⟩
          by_cases h32 : i < 32
          · simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hi, h32, decide_true, Bool.true_and]
            refine BitVec.getLsbD_and.trans ?_
            symm; refine BitVec.getLsbD_and.trans ?_
            simp [h32]
          · simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
              hi, h32, decide_true, decide_false, Bool.true_and, Bool.false_and]
            exact (bv_getLsbD_ge _ i (by omega)).symm
      | W64 =>
          dsimp only [arm64RegWidthToW, W.bits]
          refine ⟨by simp, by simp only [BitVec.truncate_eq_setWidth, BitVec.setWidth_eq]; rfl⟩
  | BIC =>
      unfold _root_.Arm64.evalLogical
      cases w with
      | W32 =>
          dsimp only [arm64RegWidthToW, W.bits]
          refine ⟨by simp, bv_eq_of_getLsbD fun i hi => ?_⟩
          by_cases h32 : i < 32
          · simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hi, h32, decide_true, Bool.true_and]
            refine BitVec.getLsbD_and.trans ?_
            symm; refine BitVec.getLsbD_and.trans ?_
            congr 1
            · simp [h32]
            · exact BitVec.getLsbD_not.trans (by rw [BitVec.getLsbD_not]; simp [hi, h32])
          · simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
              hi, h32, decide_true, decide_false, Bool.true_and, Bool.false_and]
            exact (bv_getLsbD_ge _ i (by omega)).symm
      | W64 =>
          dsimp only [arm64RegWidthToW, W.bits]
          refine ⟨by simp, by simp only [BitVec.truncate_eq_setWidth, BitVec.setWidth_eq]; rfl⟩
  | ORR =>
      unfold _root_.Arm64.evalLogical
      cases w with
      | W32 =>
          dsimp only [arm64RegWidthToW, W.bits]
          refine ⟨by simp, bv_eq_of_getLsbD fun i hi => ?_⟩
          by_cases h32 : i < 32
          · simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hi, h32, decide_true, Bool.true_and]
            refine BitVec.getLsbD_or.trans ?_
            symm; refine BitVec.getLsbD_or.trans ?_
            simp [h32]
          · simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
              hi, h32, decide_true, decide_false, Bool.true_and, Bool.false_and]
            exact (bv_getLsbD_ge _ i (by omega)).symm
      | W64 =>
          dsimp only [arm64RegWidthToW, W.bits]
          refine ⟨by simp, by simp only [BitVec.truncate_eq_setWidth, BitVec.setWidth_eq]; rfl⟩
  | ORN =>
      unfold _root_.Arm64.evalLogical
      cases w with
      | W32 =>
          dsimp only [arm64RegWidthToW, W.bits]
          refine ⟨by simp, bv_eq_of_getLsbD fun i hi => ?_⟩
          by_cases h32 : i < 32
          · simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hi, h32, decide_true, Bool.true_and]
            refine BitVec.getLsbD_or.trans ?_
            symm; refine BitVec.getLsbD_or.trans ?_
            congr 1
            · simp [h32]
            · exact BitVec.getLsbD_not.trans (by rw [BitVec.getLsbD_not]; simp [hi, h32])
          · simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
              hi, h32, decide_true, decide_false, Bool.true_and, Bool.false_and]
            exact (bv_getLsbD_ge _ i (by omega)).symm
      | W64 =>
          dsimp only [arm64RegWidthToW, W.bits]
          refine ⟨by simp, by simp only [BitVec.truncate_eq_setWidth, BitVec.setWidth_eq]; rfl⟩
  | EOR =>
      unfold _root_.Arm64.evalLogical
      cases w with
      | W32 =>
          dsimp only [arm64RegWidthToW, W.bits]
          refine ⟨by simp, bv_eq_of_getLsbD fun i hi => ?_⟩
          by_cases h32 : i < 32
          · simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hi, h32, decide_true, Bool.true_and]
            refine BitVec.getLsbD_xor.trans ?_
            symm; refine BitVec.getLsbD_xor.trans ?_
            simp [h32]
          · simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
              hi, h32, decide_true, decide_false, Bool.true_and, Bool.false_and]
            exact (bv_getLsbD_ge _ i (by omega)).symm
      | W64 =>
          dsimp only [arm64RegWidthToW, W.bits]
          refine ⟨by simp, by simp only [BitVec.truncate_eq_setWidth, BitVec.setWidth_eq]; rfl⟩
  | EON =>
      unfold _root_.Arm64.evalLogical
      cases w with
      | W32 =>
          dsimp only [arm64RegWidthToW, W.bits]
          refine ⟨by simp, bv_eq_of_getLsbD fun i hi => ?_⟩
          by_cases h32 : i < 32
          · simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, hi, h32, decide_true, Bool.true_and]
            refine BitVec.getLsbD_xor.trans ?_
            symm; refine BitVec.getLsbD_xor.trans ?_
            congr 1
            · simp [h32]
            · exact BitVec.getLsbD_not.trans (by rw [BitVec.getLsbD_not]; simp [hi, h32])
          · simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
              hi, h32, decide_true, decide_false, Bool.true_and, Bool.false_and]
            exact (bv_getLsbD_ge _ i (by omega)).symm
      | W64 =>
          dsimp only [arm64RegWidthToW, W.bits]
          refine ⟨by simp, by simp only [BitVec.truncate_eq_setWidth, BitVec.setWidth_eq]; rfl⟩

private theorem testBit_pow2_sub_one (len k : Nat) :
    (Nat.shiftLeft 1 len - 1).testBit k = decide (k < len) := by
  have hShl : Nat.shiftLeft 1 len = 2 ^ len := by simp [Nat.shiftLeft_eq]
  rw [hShl]
  by_cases hlt : k < len
  · simp only [hlt, decide_true]
    rw [Nat.testBit_two_pow_sub_one]; simp [hlt]
  · simp only [hlt, decide_false]
    rw [Nat.testBit_two_pow_sub_one]; simp [hlt]

private theorem getLsbD_ffff64 (k : Nat) (hk : k < 64) :
    (0xffff#64).getLsbD k = decide (k < 16) := by
  have h : ∀ j : Fin 64, (0xffff#64).getLsbD j.val = decide (j.val < 16) := by decide
  exact h ⟨k, hk⟩

private theorem getLsbD_mask00ff32 (k : Nat) (hk : k < 32) :
    (0x00ff00ff#32).getLsbD k = decide (k % 16 < 8) := by
  have h : ∀ j : Fin 32, (0x00ff00ff#32).getLsbD j.val = decide (j.val % 16 < 8) := by decide
  exact h ⟨k, hk⟩

private theorem getLsbD_mask00ff64 (k : Nat) (hk : k < 64) :
    (0x00ff00ff00ff00ff#64).getLsbD k = decide (k % 16 < 8) := by
  have h : ∀ j : Fin 64, (0x00ff00ff00ff00ff#64).getLsbD j.val = decide (j.val % 16 < 8) := by decide
  exact h ⟨k, hk⟩

private theorem movk_eq_bvInsertBits (w : RegWidth) (old : BitVec 64) (imm16 : BitVec 16)
    (hw : Nat) (hBound : hw + 16 ≤ (arm64RegWidthToW w).bits) :
    (bvInsertBits hw 16 (old.truncate (arm64RegWidthToW w).bits)
      (imm16.zeroExtend (arm64RegWidthToW w).bits)).zeroExtend 64 =
    match w with
    | .W32 => (((old.truncate 32).zeroExtend 64 &&& ~~~(0xffff#64 <<< hw)) |||
        ((imm16.zeroExtend 64) <<< hw)).truncate 32 |>.zeroExtend 64
    | .W64 => (old &&& ~~~(0xffff#64 <<< hw)) ||| ((imm16.zeroExtend 64) <<< hw) := by
  cases w with
  | W32 =>
      congr 1
      refine bv_eq_of_getLsbD fun i hi => ?_
      simp only [arm64RegWidthToW, W.bits] at hi hBound ⊢
      rw [bvInsertBits_getLsbD hw 16 _ _ hi]
      simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
        BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
        hi, decide_true, Bool.true_and, show i < 64 by omega]
      by_cases hIn : hw ≤ i ∧ i < hw + 16
      · have h1 : ¬(i < hw) := by omega
        have h2 : i - hw < 16 := by omega
        have h3 : (0xffff#64).getLsbD (i - hw) = true := by
          rw [getLsbD_ffff64 (i - hw) (by omega)]; simp [h2]
        rw [h3]
        simp [hIn, h1, show i - hw < 32 by omega, show i - hw < 64 by omega]
      · simp only [hIn, ↓reduceIte]
        by_cases hlt : i < hw
        · simp [hlt]
        · have hge : ¬(i - hw < 16) := by omega
          have h3 : (0xffff#64).getLsbD (i - hw) = false := by
            rw [getLsbD_ffff64 (i - hw) (by omega)]; simp [hge]
          have h4 : imm16.getLsbD (i - hw) = false := bv_getLsbD_ge imm16 (i - hw) (by omega)
          rw [h3, h4]
          simp [hlt]
  | W64 =>
      refine bv_eq_of_getLsbD fun i hi => ?_
      simp only [arm64RegWidthToW, W.bits] at hi hBound ⊢
      simp only [zext_self .w64, BitVec.truncate_eq_setWidth]
      rw [bvInsertBits_getLsbD hw 16 _ _ hi]
      simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not,
        BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
      by_cases hIn : hw ≤ i ∧ i < hw + 16
      · have h1 : ¬(i < hw) := by omega
        have h2 : i - hw < 16 := by omega
        have h3 : (0xffff#64).getLsbD (i - hw) = true := by
          rw [getLsbD_ffff64 (i - hw) (by omega)]; simp [h2]
        rw [h3]
        simp [hIn, h1, show i - hw < 64 by omega]
      · simp only [hIn, ↓reduceIte]
        by_cases hlt : i < hw
        · simp [hlt]
        · have hge : ¬(i - hw < 16) := by omega
          have h3 : (0xffff#64).getLsbD (i - hw) = false := by
            rw [getLsbD_ffff64 (i - hw) (by omega)]; simp [hge]
          have h4 : imm16.getLsbD (i - hw) = false := bv_getLsbD_ge imm16 (i - hw) (by omega)
          rw [h3, h4]
          simp [hlt]

private theorem sbfm_two_shifts_eq {n : Nat} (hn : 0 < n) (x : BitVec n)
    (r s : Nat) (hr : r < n) (hs : s < n) :
    ((x <<< (n - 1 - s)).sshiftRight (if s ≥ r then n - (s - r + 1) else r - s - 1)).getLsbD
      = fun i =>
        if i < n then
          if s ≥ r then
            if i < s - r + 1 then x.getLsbD (i + r) else x.getLsbD s
          else
            let pos := n - r
            let len := s + 1
            if i < pos then false
            else if i < pos + len then x.getLsbD (i - pos)
            else x.getLsbD s
        else false := by
  funext i
  by_cases hi : i < n
  · simp only [hi, ↓reduceIte]
    rw [BitVec.getLsbD_sshiftRight]
    simp only [show ¬(n ≤ i) by omega, decide_false, Bool.not_false, Bool.true_and]
    by_cases hsr : s ≥ r
    · simp only [hsr, ↓reduceIte]
      by_cases h1 : i < s - r + 1
      · have hSum : n - (s - r + 1) + i < n := by omega
        simp only [h1, hSum, ↓reduceIte, BitVec.getLsbD_shiftLeft,
          show ¬(n - (s - r + 1) + i < n - 1 - s) by omega, decide_false, Bool.not_false,
          decide_true, Bool.true_and]
        congr 1; omega
      · have hSum : ¬(n - (s - r + 1) + i < n) := by omega
        simp only [h1, hSum, ↓reduceIte, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft,
          show n - 1 < n by omega, decide_true, Bool.true_and,
          show ¬(n - 1 < n - 1 - s) by omega, decide_false, Bool.not_false]
        congr 1; omega
    · simp only [hsr, ↓reduceIte]
      by_cases h1 : i < n - r
      · have hSum : r - s - 1 + i < n := by omega
        have hLt : r - s - 1 + i < n - 1 - s := by omega
        simp [h1, hSum, hLt]
      · by_cases h2 : i < n - r + (s + 1)
        · have hSum : r - s - 1 + i < n := by omega
          have hGe : ¬(r - s - 1 + i < n - 1 - s) := by omega
          simp only [h1, h2, hSum, ↓reduceIte, BitVec.getLsbD_shiftLeft, hGe, decide_false,
            Bool.not_false, decide_true, Bool.true_and]
          congr 1; omega
        · have hSum : ¬(r - s - 1 + i < n) := by omega
          simp only [h1, h2, hSum, ↓reduceIte, BitVec.msb_eq_getLsbD_last, BitVec.getLsbD_shiftLeft,
            show n - 1 < n by omega, decide_true, Bool.true_and,
            show ¬(n - 1 < n - 1 - s) by omega, decide_false, Bool.not_false]
          congr 1; omega
  · simp [hi, bv_getLsbD_ge _ _ (Nat.le_of_not_lt hi)]

private theorem extr_eq_ror_or_shift {n : Nat} (_hn : 0 < n) (x y : BitVec n) (k : Nat) (hk : k < n) :
    (((x ++ y) >>> k).truncate n) =
      if k = 0 then y.rotateRight 0
      else if x = y then x.rotateRight k
      else (y >>> k) ||| (x <<< (n - k)) := by
  refine bv_eq_of_getLsbD fun i hi => ?_
  have hkmod : k % n = k := Nat.mod_eq_of_lt hk
  simp only [BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append,
    hi, decide_true, Bool.true_and]
  by_cases hk0 : k = 0
  · subst hk0; simp [bv_rotateRight_zero, hi]
  · simp only [hk0, ↓reduceIte]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte]
      rw [BitVec.getLsbD_rotateRight]
      simp only [hi, decide_true, Bool.true_and, hkmod]
      by_cases hlt : i + k < n
      · have h1 : k + i < n := by omega
        have h2 : i < n - k := by omega
        simp [h1, h2]
      · have h1 : ¬(k + i < n) := by omega
        have h2 : ¬(i < n - k) := by omega
        have h3 : i - (n - k) = k + i - n := by omega
        simp [h1, h2, h3]
    · simp only [hxy, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight,
        BitVec.getLsbD_shiftLeft, hi, decide_true, Bool.true_and]
      by_cases hlt : i + k < n
      · have h1 : k + i < n := by omega
        have h2 : i < n - k := by omega
        simp [h1, h2]
      · have h1 : ¬(k + i < n) := by omega
        have h2 : ¬(i < n - k) := by omega
        have h3 : i - (n - k) = k + i - n := by omega
        have h4 : y.getLsbD (k + i) = false := bv_getLsbD_ge y (k + i) (by omega)
        simp [h1, h2, h3, h4]

private theorem bvClz_go_eq_loop {n : Nat} (v : BitVec n) (k : Nat) :
    bvClz.go v k = AsmCore.countLeadingZeros.loop v k := by
  induction k with
  | zero => rfl
  | succ k' ih => simp only [bvClz.go, AsmCore.countLeadingZeros.loop, ih]

private theorem bvClz_eq_countLeadingZeros {n : Nat} (v : BitVec n) :
    bvClz v = AsmCore.countLeadingZeros v :=
  bvClz_go_eq_loop v n

private theorem bvRbit_eq_reverseBits {n : Nat} (v : BitVec n) :
    bvRbit v = AsmCore.reverseBits v := by
  rw [AtomSep.BV.reverseBits_eq_reverse]
  refine bv_eq_of_getLsbD fun i hi => ?_
  rw [bvRbit_getLsbD v hi, BitVec.getLsbD_reverse, BitVec.getMsbD_eq_getLsbD]
  simp [hi]

private theorem bvBswap32_eq_rev32 (v : BitVec 64) :
    bvBswap .w32 (v.truncate 32) = (AsmCore.rev32_64 v).truncate 32 := by
  refine bv_eq_of_getLsbD fun i hi => ?_
  simp only [W.bits] at hi
  simp only [bvBswap, AsmCore.rev32_64, W.bits, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', Nat.sub_sub, hi, decide_true, Bool.true_and]
  have hByte : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
  rcases hByte with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [show i < 8 by omega, show 24 + i < 32 by omega]
  · simp [show ¬(i < 8) by omega, show i - 8 < 8 by omega, show 16 + (i - 8) < 32 by omega]
  · simp [show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, show i - 16 < 8 by omega,
      show 8 + (i - 16) < 32 by omega]
  · simp [show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
      show i - 24 < 8 by omega, show i - 24 < 32 by omega]

private theorem rev32_64_eq_insertBits (v : BitVec 64) :
    bvInsertBits 32 32
      ((bvBswap .w32 (v.truncate 32)).zeroExtend 64)
      ((bvBswap .w32 ((v >>> 32).truncate 32)).zeroExtend 64) = AsmCore.rev32_64 v := by
  refine bv_eq_of_getLsbD fun i hi => ?_
  rw [bvInsertBits_getLsbD 32 32 _ _ hi]
  simp only [bvBswap, AsmCore.rev32_64, W.bits, BitVec.zeroExtend_eq_setWidth, 
    BitVec.getLsbD_setWidth, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', BitVec.getLsbD_ushiftRight,
    Nat.sub_sub, hi, decide_true, Bool.true_and]
  have hByte :
      i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
      (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) := by omega
  rcases hByte with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [show ¬(32 ≤ i) by omega, show i < 8 by omega, show 24 + i < 32 by omega]
  · simp [show ¬(32 ≤ i) by omega, show ¬(i < 8) by omega, show i - 8 < 8 by omega,
      show 16 + (i - 8) < 32 by omega]
  · simp [show ¬(32 ≤ i) by omega, show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega,
      show i - 16 < 8 by omega, show 8 + (i - 16) < 32 by omega]
  · simp [show ¬(32 ≤ i) by omega, show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega,
      show ¬(i - 16 < 8) by omega, show i - 24 < 8 by omega, show i - 24 < 32 by omega]
  · simp [show 32 ≤ i by omega, show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega,
      show ¬(i - 16 < 8) by omega, show ¬(i - 24 < 8) by omega, show i - 32 < 8 by omega,
      show i - 32 < 64 by omega, show 24 + (i - 32) < 32 by omega]
    congr 1; omega
  · simp [show 32 ≤ i by omega, show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega,
      show ¬(i - 16 < 8) by omega, show ¬(i - 24 < 8) by omega, show ¬(i - 32 < 8) by omega,
      show i - 40 < 8 by omega, show i - 32 < 64 by omega,
      show 16 + (i - 40) < 32 by omega]
    congr 1; omega
  · simp [show 32 ≤ i by omega, show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega,
      show ¬(i - 16 < 8) by omega, show ¬(i - 24 < 8) by omega, show ¬(i - 32 < 8) by omega,
      show ¬(i - 40 < 8) by omega, show i - 48 < 8 by omega, 
      show i - 32 < 64 by omega, show 8 + (i - 48) < 32 by omega]
    congr 1; omega
  · simp [show 32 ≤ i by omega, show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega,
      show ¬(i - 16 < 8) by omega, show ¬(i - 24 < 8) by omega, show ¬(i - 32 < 8) by omega,
      show ¬(i - 40 < 8) by omega, show ¬(i - 48 < 8) by omega, show i - 56 < 8 by omega,
      show i - 32 < 64 by omega, show i - 56 < 32 by omega]

private theorem rev16_32_eq (v : BitVec 64) :
    (((v.truncate 32 &&& 0x00ff00ff#32) <<< 8) ||| ((v.truncate 32 >>> 8) &&& 0x00ff00ff#32)) =
      (AsmCore.rev16_64 v).truncate 32 := by
  refine bv_eq_of_getLsbD fun i hi => ?_
  simp only [AsmCore.rev16_64, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and,
    BitVec.getLsbD_ushiftRight, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth, BitVec.getLsbD_append,
    BitVec.getLsbD_extractLsb', Nat.sub_sub, hi, decide_true, Bool.true_and, getLsbD_mask00ff32 i hi]
  have hByte : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) := by omega
  rcases hByte with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [show i < 8 by omega, show i % 16 < 8 by omega, show 8 + i < 32 by omega]
  · rw [getLsbD_mask00ff32 (i - 8) (by omega)]
    simp [show ¬(i < 8) by omega, show i - 8 < 8 by omega, show ¬(i % 16 < 8) by omega,
      show (i - 8) % 16 < 8 by omega, show i - 8 < 32 by omega]
  · rw [getLsbD_mask00ff32 (i - 8) (by omega)]
    simp [show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, show i - 16 < 8 by omega,
      show i % 16 < 8 by omega, show ¬((i - 8) % 16 < 8) by omega, show 8 + i < 32 by omega]
    congr 1; omega
  · rw [getLsbD_mask00ff32 (i - 8) (by omega)]
    simp [show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
      show i - 24 < 8 by omega, show ¬(i % 16 < 8) by omega, show (i - 8) % 16 < 8 by omega,
      show i - 8 < 32 by omega]
    congr 1; omega

private theorem rev16_64_eq (v : BitVec 64) :
    (((v &&& 0x00ff00ff00ff00ff#64) <<< 8) ||| ((v >>> 8) &&& 0x00ff00ff00ff00ff#64)) =
      AsmCore.rev16_64 v := by
  refine bv_eq_of_getLsbD fun i hi => ?_
  simp only [AsmCore.rev16_64, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_and,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb', Nat.sub_sub,
    hi, decide_true, Bool.true_and, getLsbD_mask00ff64 i hi]
  have hByte :
      i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨
      (32 ≤ i ∧ i < 40) ∨ (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) := by omega
  rcases hByte with h | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [show i < 8 by omega, show i % 16 < 8 by omega]
  · rw [getLsbD_mask00ff64 (i - 8) (by omega)]
    simp [show ¬(i < 8) by omega, show i - 8 < 8 by omega, show ¬(i % 16 < 8) by omega,
      show (i - 8) % 16 < 8 by omega]
  · rw [getLsbD_mask00ff64 (i - 8) (by omega)]
    simp [show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, show i - 16 < 8 by omega,
      show i % 16 < 8 by omega, show ¬((i - 8) % 16 < 8) by omega]
    congr 1; omega
  · rw [getLsbD_mask00ff64 (i - 8) (by omega)]
    simp [show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
      show i - 24 < 8 by omega, show ¬(i % 16 < 8) by omega, show (i - 8) % 16 < 8 by omega]
    congr 1; omega
  · rw [getLsbD_mask00ff64 (i - 8) (by omega)]
    simp [show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
      show ¬(i - 24 < 8) by omega, show i - 32 < 8 by omega, show i % 16 < 8 by omega,
      show ¬((i - 8) % 16 < 8) by omega]
    congr 1; omega
  · rw [getLsbD_mask00ff64 (i - 8) (by omega)]
    simp [show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
      show ¬(i - 24 < 8) by omega, show ¬(i - 32 < 8) by omega, show i - 40 < 8 by omega,
      show ¬(i % 16 < 8) by omega, show (i - 8) % 16 < 8 by omega]
    congr 1; omega
  · rw [getLsbD_mask00ff64 (i - 8) (by omega)]
    simp [show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
      show ¬(i - 24 < 8) by omega, show ¬(i - 32 < 8) by omega, show ¬(i - 40 < 8) by omega,
      show i - 48 < 8 by omega, show i % 16 < 8 by omega, show ¬((i - 8) % 16 < 8) by omega]
    congr 1; omega
  · rw [getLsbD_mask00ff64 (i - 8) (by omega)]
    simp [show ¬(i < 8) by omega, show ¬(i - 8 < 8) by omega, show ¬(i - 16 < 8) by omega,
      show ¬(i - 24 < 8) by omega, show ¬(i - 32 < 8) by omega, show ¬(i - 40 < 8) by omega,
      show ¬(i - 48 < 8) by omega, show i - 56 < 8 by omega, show ¬(i % 16 < 8) by omega,
      show (i - 8) % 16 < 8 by omega]
    congr 1; omega

/-! ## 5. Main Soundness Theorem (`checkArm64AluInsn_sound`) -/

/-- Convenience wrapper proving `Arm64InsnSimOk` from `arm64AluGprCheck` for any `isCtPureNoEff`
    instruction writing a GPR with result `resFn`. -/
private theorem arm64AluGprCheck_sound
    {useTpidr : Bool}
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : Instr) (w : RegWidth) (rd : Reg)
    (st st' : Arm64StepState) (ops : List Op) (expOps? : Option (List Op))
    (resFn : _root_.Arm64.State → BitVec 64)
    (hChk : arm64AluGprCheck cc rd st ops expOps? = some st')
    (heval : ∀ s : _root_.Arm64.State,
      AtomSep.evalPureInstr? pc insn (AtomSep.MachineRegs.ofState s) =
        some (pc + 4#64, (AtomSep.MachineRegs.ofState s).writeReg w rd (resFn s)))
    (hpure : AtomSep.Effects.isCtPureNoEff insn = true)
    (hdit : ∀ s : _root_.Arm64.State, (execInstPure insn s).dit = s.dit)
    (hExp : ∀ expOps, expOps? = some expOps →
      ∀ (envCtx : Arm64EnvCtx) (cfg : Arm64CallCfg) (ab : AllocaId → BitVec 64)
        (env : List Val) (s : _root_.Arm64.State),
        @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc st.locMap env s →
        ∃ pushed rest,
          PureState (arm64V4Arch.symAddr envCtx) ab cfg.tlsBase env expOps pushed ∧
          pushed = .int .w64
            (match w with | .W32 => ((resFn s).truncate 32).zeroExtend 64 | .W64 => resFn s) :: rest) :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) insn st st' ops := by
  unfold arm64AluGprCheck at hChk
  by_cases hz : arm64IsZr rd = true
  · simp only [hz, ↓reduceIte, arm64OpsEq_iff] at hChk
    split at hChk <;> simp_all
    subst hChk
    exact arm64_sim_noop_step lm ctx cc pc insn st
      (fun s => by rw [heval s, writeReg_isZr_eq _ _ hz]) hpure hdit
  · simp only [hz, Bool.false_eq_true, ↓reduceIte] at hChk
    cases hGpr : arm64GprLoc? rd with
    | none => simp [hGpr] at hChk
    | some dst =>
        simp only [hGpr, Bool.and_eq_true, Bool.not_eq_true'] at hChk
        split at hChk
        · rename_i hCond
          rcases hCond with ⟨hNotSaved, hRetDisj⟩
          cases hExpOpt : expOps? with
          | none => simp [hExpOpt] at hChk
          | some expOps =>
              simp only [hExpOpt, arm64OpsEq_iff] at hChk
              split at hChk
              · rename_i hOpsEq
                subst hOpsEq
                cases hChk
                exact arm64_sim_gpr_pure_step lm ctx cc pc insn w rd dst st ops resFn
                  hGpr hNotSaved hRetDisj heval hpure hdit
                  (fun envCtx cfg ab env s hMatch => by
                    rcases hExp ops hExpOpt envCtx cfg ab env s hMatch with ⟨p, r, hs, hp⟩
                    exact ⟨p, r, hs, by unfold truncToRegWidth; cases w <;> exact hp⟩)
              · simp at hChk
        · simp at hChk

private theorem aluEmit_snd (b : List Op) (op : CorePureOp) (args : List AluRef) :
    (aluEmit b op args).2 = AluRef.pushed ((aluEmit b op args).1.length - 1) := by
  simp [aluEmit]

private theorem pureState_logicalCombine {sym : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {env : List Val} {ops expOps : List Op} {pushed : List Val}
    {w : RegWidth} {op : LogicalOp} {lhs rhs : AluRef}
    {x y : BitVec (arm64RegWidthToW w).bits}
    (hs : PureState sym ab tls env ops pushed)
    (hWfL : lhs.wf ops.length) (hWfR : rhs.wf ops.length)
    (hL : lhs.eval pushed env = .int (arm64RegWidthToW w) x)
    (hR : rhs.eval pushed env = .int (arm64RegWidthToW w) y)
    (hComb : aluLogicalCombine w op ops lhs rhs = some expOps) :
    (op ≠ .ANDS ∧ op ≠ .BICS) ∧
    ∃ pushed' rest,
      PureState sym ab tls env expOps pushed' ∧
      pushed' = .int .w64
        ((match op with
          | .AND => x &&& y
          | .ORR => x ||| y
          | .EOR => x ^^^ y
          | .BIC => x &&& ~~~y
          | .ORN => x ||| ~~~y
          | .EON => x ^^^ ~~~y
          | _ => 0).zeroExtend 64) :: rest := by
  have hDirect : ∀ (bop : BinOp),
      (CorePureOp.bin bop (arm64RegWidthToW w)).isDiv = false →
      ∃ pushed' rest,
        PureState sym ab tls env
          (aluFinishGpr w (aluEmit ops (.bin bop (arm64RegWidthToW w)) [lhs, rhs]).1
            (aluEmit ops (.bin bop (arm64RegWidthToW w)) [lhs, rhs]).2) pushed' ∧
        pushed' = .int .w64 ((evalBinOp bop (arm64RegWidthToW w) x y).zeroExtend 64) :: rest := by
    intro bop hNonDiv
    have h1 := pureState_emit hs (.bin bop (arm64RegWidthToW w)) hNonDiv [lhs, rhs] (by simp [hWfL, hWfR])
    have hFin := pureState_finishGpr_of_top (w := w) (res := evalBinOp bop (arm64RegWidthToW w) x y) h1.1
      ⟨pushed, by simp [evalCorePureOp, argAt, hL, hR, Val.asInt_int]⟩
    rcases hFin with ⟨p', hs', rest, hp'⟩
    rw [aluEmit_snd]
    exact ⟨p', rest, hs', hp'⟩
  have hInvert : ∀ (bop : BinOp),
      (CorePureOp.bin bop (arm64RegWidthToW w)).isDiv = false →
      ∃ pushed' rest,
        PureState sym ab tls env
          (let p1 := aluEmit ops (.un .not (arm64RegWidthToW w)) [rhs]
           let p2 := aluEmit p1.1 (.bin bop (arm64RegWidthToW w)) [lhs, p1.2]
           aluFinishGpr w p2.1 p2.2) pushed' ∧
        pushed' = .int .w64 ((evalBinOp bop (arm64RegWidthToW w) x (~~~y)).zeroExtend 64) :: rest := by
    intro bop hNonDiv
    have h1 := pureState_emit hs (.un .not (arm64RegWidthToW w)) rfl [rhs] (by simp [hWfR])
    have hL1 := h1.2.2.2 lhs hWfL
    have h2 := pureState_emit h1.1 (.bin bop (arm64RegWidthToW w)) hNonDiv
      [lhs, (aluEmit ops (.un .not (arm64RegWidthToW w)) [rhs]).2] (by simp [hL1.1, h1.2.1])
    have hFin := pureState_finishGpr_of_top (w := w) (res := evalBinOp bop (arm64RegWidthToW w) x (~~~y)) h2.1
      ⟨_, by
        simp only [List.map_cons, List.map_nil] at hL1 h1 ⊢
        rw [hL1.2, h1.2.2.1]
        simp only [evalCorePureOp, argAt, List.getD_cons_zero, List.getD_cons_succ, hL, hR, Val.asInt_int, evalUnOp]
        rfl⟩
    rcases hFin with ⟨p', hs', rest, hp'⟩
    dsimp only
    rw [aluEmit_snd (aluEmit ops (.un .not (arm64RegWidthToW w)) [rhs]).1]
    exact ⟨p', rest, hs', hp'⟩
  cases op with
  | ANDS | BICS => simp [aluLogicalCombine] at hComb
  | AND =>
      simp only [aluLogicalCombine, Option.some.injEq] at hComb; subst hComb
      exact ⟨⟨by decide, by decide⟩, hDirect .and rfl⟩
  | ORR =>
      simp only [aluLogicalCombine, Option.some.injEq] at hComb; subst hComb
      exact ⟨⟨by decide, by decide⟩, hDirect .or rfl⟩
  | EOR =>
      simp only [aluLogicalCombine, Option.some.injEq] at hComb; subst hComb
      exact ⟨⟨by decide, by decide⟩, hDirect .xor rfl⟩
  | BIC =>
      simp only [aluLogicalCombine, Option.some.injEq] at hComb; subst hComb
      exact ⟨⟨by decide, by decide⟩, hInvert .and rfl⟩
  | ORN =>
      simp only [aluLogicalCombine, Option.some.injEq] at hComb; subst hComb
      exact ⟨⟨by decide, by decide⟩, hInvert .or rfl⟩
  | EON =>
      simp only [aluLogicalCombine, Option.some.injEq] at hComb; subst hComb
      exact ⟨⟨by decide, by decide⟩, hInvert .xor rfl⟩

private theorem getLsbD_allOnes64 (i : Nat) (hi : i < 64) :
    (18446744073709551615#64).getLsbD i = true := by
  have h : (18446744073709551615#64) = BitVec.allOnes 64 := rfl
  rw [h, BitVec.getLsbD_allOnes]; simp [hi]

private theorem aluBitfieldOps_eval {sym : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {env : List Val} {s : _root_.Arm64.State} {locMap : LocMap Arm64Loc}
    {w : RegWidth} {op : BitfieldOp} {rn : Reg} {immr imms : Nat} {expOps : List Op}
    (hMatch : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc locMap env s)
    (hBf : aluBitfieldOps w op rn immr imms locMap = some expOps) :
    ∃ pushed rest,
      PureState sym ab tls env expOps pushed ∧
      pushed = .int .w64
        (match w with
         | .W32 => ((AsmCore.evalBitfield .W32 op (s.readReg .W32 .xzr) (s.readReg .W32 rn) immr imms).truncate 32).zeroExtend 64
         | .W64 => AsmCore.evalBitfield .W64 op (s.readReg .W64 .xzr) (s.readReg .W64 rn) immr imms) :: rest := by
  -- Note: for UBFM/SBFM, `evalBitfield` ignores `dst` completely.
  have hTarget :
      (match w with
       | .W32 => ((AsmCore.evalBitfield .W32 op (s.readReg .W32 .xzr) (s.readReg .W32 rn) immr imms).truncate 32).zeroExtend 64
       | .W64 => AsmCore.evalBitfield .W64 op (s.readReg .W64 .xzr) (s.readReg .W64 rn) immr imms) =
      truncToRegWidth w (AsmCore.evalBitfield w op (s.readReg w .xzr) (s.readReg w rn) immr imms) := by
    cases w <;> rfl
  rw [hTarget]
  unfold aluBitfieldOps at hBf
  let iw := arm64RegWidthToW w
  let N := iw.bits
  let r := immr % N
  let sf := imms % N
  have hrLt : r < N := Nat.mod_lt _ (W.bits_pos iw)
  have hsLt : sf < N := Nat.mod_lt _ (W.bits_pos iw)
  have hModR : (BitVec.ofNat iw.bits r).toNat % iw.bits = r := by
    rw [ofNat_toNat_mod_bits (by cases w <;> simp [iw, arm64RegWidthToW]), Nat.mod_eq_of_lt hrLt]
  have hUU : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := rfl
  have hUS : (BitfieldOp.UBFM == BitfieldOp.SBFM) = false := rfl
  have hSS : (BitfieldOp.SBFM == BitfieldOp.SBFM) = true := rfl
  have hSU : (BitfieldOp.SBFM == BitfieldOp.UBFM) = false := rfl
  cases op with
  | BFM => simp at hBf
  | UBFM =>
      cases hR : aluReadReg iw false rn locMap [] with
      | none =>
          have hR' : aluReadReg (arm64RegWidthToW w) false rn locMap [] = none := hR
          simp [hR'] at hBf
      | some p =>
          rcases p with ⟨b0, src⟩
          have hR' : aluReadReg (arm64RegWidthToW w) false rn locMap [] = some (b0, src) := hR
          simp only [hR'] at hBf
          rcases pureState_readReg (pureState_nil sym ab tls env) hMatch hR with ⟨p0, hs0, hwf0, hev0, _⟩
          have hFinish : ∀ {b' : List Op} {p' : List Val} {res : BitVec iw.bits}
              (hs' : PureState sym ab tls env b' p')
              (hTop : ∃ rest, p' = .int iw res :: rest)
              (hEqVal : res.zeroExtend 64 =
                truncToRegWidth w (AsmCore.evalBitfield w .UBFM (s.readReg w .xzr) (s.readReg w rn) immr imms)),
              ∃ pushed rest, PureState sym ab tls env (aluFinishGpr w b' (.pushed (b'.length - 1))) pushed ∧
                pushed = .int .w64
                  (truncToRegWidth w (AsmCore.evalBitfield w .UBFM (s.readReg w .xzr) (s.readReg w rn) immr imms)) :: rest := by
            intro b' p' res hs' hTop hEqVal
            rcases pureState_finishGpr_of_top (w := w) hs' hTop with ⟨pf, hsf, rest, hpf⟩
            exact ⟨pf, rest, hsf, hpf.trans (congrArg (· :: rest) (congrArg (Val.int .w64 : BitVec 64 → Val) hEqVal))⟩
          by_cases h1 : (sf + 1 == N) = true
          · have h1' : (imms % (arm64RegWidthToW w).bits + 1 == (arm64RegWidthToW w).bits) = true := h1
            simp only [h1', ↓reduceIte] at hBf
            cases hBf
            have hA := pureState_emit hs0 (.const iw (BitVec.ofNat iw.bits r)) rfl [] (by simp)
            have hS := hA.2.2.2 src hwf0
            have hB := pureState_emit hA.1 (.bin .lshr iw) rfl
              [src, (aluEmit b0 (.const iw (BitVec.ofNat iw.bits r)) []).2] (by simp [hS.1, hA.2.1])
            rw [aluEmit_snd _ (.bin .lshr iw)]
            refine hFinish hB.1 ⟨_, by
              simp only [List.map_cons, List.map_nil] at hS hA ⊢
              rw [hS.2, hA.2.2.1]
              simp only [evalCorePureOp, argAt, List.getD_cons_zero, List.getD_cons_succ, hev0, Val.asInt_int, evalBinOp, hModR]
              rfl⟩ ?_
            cases w <;> simp only [truncToRegWidth, AsmCore.evalBitfield, _root_.Arm64.CpuState.readReg,
              _root_.Arm64.CpuState.readReg32, iw, N, r, sf, arm64RegWidthToW, W.bits] at h1 ⊢
            · simp only [h1, hUU, Bool.true_and, ↓reduceIte, BitVec.truncate_eq_setWidth]
              congr 1; refine bv_eq_of_getLsbD fun i hi => ?_
              refine (BitVec.getLsbD_ushiftRight _ _ _).trans ?_
              simp only [BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, hi, show i < 64 by omega, decide_true, Bool.true_and]
              by_cases hlt : immr % 32 + i < 32
              · simp [hlt, show immr % 32 + i < 64 by omega]
              · simp [hlt]
            · simp [h1, hUU, BitVec.truncate_eq_setWidth, BitVec.setWidth_eq]; rfl
          · have h1' : ¬((imms % (arm64RegWidthToW w).bits + 1 == (arm64RegWidthToW w).bits) = true) := h1
            simp only [h1'] at hBf
            by_cases h2 : (r > sf && sf + 1 == r) = true
            · have h2' : (decide (immr % (arm64RegWidthToW w).bits > imms % (arm64RegWidthToW w).bits) &&
                  imms % (arm64RegWidthToW w).bits + 1 == immr % (arm64RegWidthToW w).bits) = true := h2
              simp only [h2', ↓reduceIte] at hBf
              cases hBf
              have hModNR : (BitVec.ofNat iw.bits (N - r)).toNat % iw.bits = N - r := by
                have hnr : N - r < N := by
                  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h2; omega
                rw [ofNat_toNat_mod_bits (by cases w <;> simp [iw, arm64RegWidthToW]), Nat.mod_eq_of_lt hnr]
              have hA := pureState_emit hs0 (.const iw (BitVec.ofNat iw.bits (N - r))) rfl [] (by simp)
              have hS := hA.2.2.2 src hwf0
              have hB := pureState_emit hA.1 (.bin .shl iw) rfl
                [src, (aluEmit b0 (.const iw (BitVec.ofNat iw.bits (N - r))) []).2] (by simp [hS.1, hA.2.1])
              rw [aluEmit_snd _ (.bin .shl iw)]
              refine hFinish hB.1 ⟨_, by
                simp only [List.map_cons, List.map_nil] at hS hA ⊢
                rw [hS.2, hA.2.2.1]
                simp only [evalCorePureOp, argAt, List.getD_cons_zero, List.getD_cons_succ, hev0, Val.asInt_int, evalBinOp, hModNR]
                rfl⟩ ?_
              cases w <;> simp only [truncToRegWidth, AsmCore.evalBitfield, _root_.Arm64.CpuState.readReg,
                _root_.Arm64.CpuState.readReg32, iw, N, r, sf, arm64RegWidthToW, W.bits] at h1 h2 ⊢
              · simp only [h1, h2, hUU, hUS, Bool.true_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                  BitVec.truncate_eq_setWidth]
                congr 1; refine bv_eq_of_getLsbD fun i hi => ?_
                refine (BitVec.getLsbD_shiftLeft _ _).trans ?_
                simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, hi, show i < 64 by omega, decide_true, Bool.true_and]
                by_cases hlt : i < 32 - immr % 32
                · simp [hlt]
                · simp [hlt, show i - (32 - immr % 32) < 32 by omega, show i - (32 - immr % 32) < 64 by omega]
              · simp [h1, h2, hUU, hUS, BitVec.truncate_eq_setWidth, BitVec.setWidth_eq]; rfl
            · have h2' : ¬((decide (immr % (arm64RegWidthToW w).bits > imms % (arm64RegWidthToW w).bits) &&
                  imms % (arm64RegWidthToW w).bits + 1 == immr % (arm64RegWidthToW w).bits) = true) := h2
              simp only [h2'] at hBf
              by_cases h3 : sf ≥ r
              · have h3' : imms % (arm64RegWidthToW w).bits ≥ immr % (arm64RegWidthToW w).bits := h3
                simp only [h3', ↓reduceIte] at hBf
                cases hBf
                let len := sf - r + 1
                let mask := BitVec.ofNat iw.bits (Nat.shiftLeft 1 len - 1)
                have hBase : ∃ p1 b1 ref1,
                    (if (immr % (arm64RegWidthToW w).bits == 0) = true then (b0, src)
                     else
                       let p := aluEmit b0 (.const (arm64RegWidthToW w) (BitVec.ofNat (arm64RegWidthToW w).bits (immr % (arm64RegWidthToW w).bits))) []
                       aluEmit p.1 (.bin .lshr (arm64RegWidthToW w)) [src, p.2]) = (b1, ref1) ∧
                    PureState sym ab tls env b1 p1 ∧
                    ref1.wf b1.length ∧
                    ref1.eval p1 env = .int iw (((s.readReg64 rn).truncate iw.bits) >>> r) := by
                  by_cases hr0 : (r == 0) = true
                  · have hrz : r = 0 := by simpa using hr0
                    have hr0' : (immr % (arm64RegWidthToW w).bits == 0) = true := hr0
                    refine ⟨p0, b0, src, by simp [hr0'], hs0, hwf0, ?_⟩
                    simp [hev0, hrz]
                  · have hr0' : ¬((immr % (arm64RegWidthToW w).bits == 0) = true) := hr0
                    have hA := pureState_emit hs0 (.const iw (BitVec.ofNat iw.bits r)) rfl [] (by simp)
                    have hS := hA.2.2.2 src hwf0
                    have hB := pureState_emit hA.1 (.bin .lshr iw) rfl
                      [src, (aluEmit b0 (.const iw (BitVec.ofNat iw.bits r)) []).2] (by simp [hS.1, hA.2.1])
                    refine ⟨_, _, _, by simp [hr0', iw, N, r], hB.1, hB.2.1, ?_⟩
                    rw [hB.2.2.1]
                    simp only [List.map_cons, List.map_nil] at hS hA ⊢
                    rw [hS.2, hA.2.2.1]
                    simp only [evalCorePureOp, argAt, List.getD_cons_zero, List.getD_cons_succ, hev0, Val.asInt_int, evalBinOp, hModR]
                rcases hBase with ⟨p1, b1, ref1, hB1Eq, hs1, hwf1, hev1⟩
                dsimp only at *
                rw [hB1Eq]
                have hM := pureState_emit hs1 (.const iw mask) rfl [] (by simp)
                have hR1 := hM.2.2.2 ref1 hwf1
                have hAnd := pureState_emit hM.1 (.bin .and iw) rfl
                  [ref1, (aluEmit b1 (.const iw mask) []).2] (by simp [hR1.1, hM.2.1])
                rw [aluEmit_snd _ (.bin .and iw)]
                refine hFinish hAnd.1 ⟨_, by
                  simp only [List.map_cons, List.map_nil] at hR1 hM ⊢
                  rw [hR1.2, hM.2.2.1]
                  simp only [evalCorePureOp, argAt, List.getD_cons_zero, List.getD_cons_succ, hev1, Val.asInt_int, evalBinOp]
                  rfl⟩ ?_
                cases w <;> simp only [truncToRegWidth, AsmCore.evalBitfield, _root_.Arm64.CpuState.readReg,
                  _root_.Arm64.CpuState.readReg32, iw, N, r, sf, arm64RegWidthToW, W.bits] at h1 h2 h3 ⊢
                · simp only [h1, h2, h3, hUU, hUS, Bool.true_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                    BitVec.truncate_eq_setWidth]
                  congr 1; refine bv_eq_of_getLsbD fun i hi => ?_
                  refine BitVec.getLsbD_and.trans ?_
                  refine (congrArg (· && mask.getLsbD i) (BitVec.getLsbD_ushiftRight _ _ _)).trans ?_
                  simp only [mask, len, r, sf, iw, N, arm64RegWidthToW, W.bits, BitVec.getLsbD_and,
                    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat,
                    hi, show i < 64 by omega, decide_true, Bool.true_and]
                  by_cases hlt : immr % 32 + i < 32
                  · simp [hlt, show immr % 32 + i < 64 by omega]
                  · simp [hlt]
                · simp only [h1, h2, h3, hUU, hUS, Bool.true_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                    zext_self .w64]
                  rfl
              · have h3' : ¬(imms % (arm64RegWidthToW w).bits ≥ immr % (arm64RegWidthToW w).bits) := h3
                simp only [h3', ↓reduceIte] at hBf
                cases hBf
                let len := sf + 1
                let pos := N - r
                let mask := BitVec.ofNat iw.bits (Nat.shiftLeft 1 len - 1)
                have hModPos : (BitVec.ofNat iw.bits pos).toNat % iw.bits = pos := by
                  have hpLt : pos < N := by omega
                  rw [ofNat_toNat_mod_bits (by cases w <;> simp [iw, arm64RegWidthToW]), Nat.mod_eq_of_lt hpLt]
                have hM := pureState_emit hs0 (.const iw mask) rfl [] (by simp)
                have hS := hM.2.2.2 src hwf0
                have hAnd := pureState_emit hM.1 (.bin .and iw) rfl
                  [src, (aluEmit b0 (.const iw mask) []).2] (by simp [hS.1, hM.2.1])
                have hP := pureState_emit hAnd.1 (.const iw (BitVec.ofNat iw.bits pos)) rfl [] (by simp)
                have hA1 := hP.2.2.2 _ hAnd.2.1
                let bAnd := (aluEmit (aluEmit b0 (.const iw mask) []).1 (.bin .and iw) [src, (aluEmit b0 (.const iw mask) []).2])
                have hShl := pureState_emit hP.1 (.bin .shl iw) rfl
                  [bAnd.2, (aluEmit bAnd.1 (.const iw (BitVec.ofNat iw.bits pos)) []).2] (by simp [bAnd, hA1.1, hP.2.1])
                rw [aluEmit_snd _ (.bin .shl iw)]
                refine hFinish hShl.1 ⟨_, by
                  simp only [bAnd, List.map_cons, List.map_nil] at hA1 hAnd hP hS hM ⊢
                  rw [hA1.2, hAnd.2.2.1, hP.2.2.1, hS.2, hM.2.2.1]
                  simp only [evalCorePureOp, argAt, List.getD_cons_zero, List.getD_cons_succ, hev0, Val.asInt_int, evalBinOp, hModPos]
                  rfl⟩ ?_
                cases w <;> simp only [truncToRegWidth, AsmCore.evalBitfield, _root_.Arm64.CpuState.readReg,
                  _root_.Arm64.CpuState.readReg32, iw, N, r, sf, arm64RegWidthToW, W.bits] at h1 h2 h3 ⊢
                · simp only [h1, h2, h3, hUU, hUS, Bool.true_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                    BitVec.truncate_eq_setWidth]
                  congr 1; refine bv_eq_of_getLsbD fun i hi => ?_
                  refine (BitVec.getLsbD_shiftLeft _ _).trans ?_
                  refine (congrArg (decide (i < 32) && !decide (i < pos) && ·) BitVec.getLsbD_and).trans ?_
                  simp only [mask, len, pos, r, sf, iw, N, arm64RegWidthToW, W.bits, BitVec.getLsbD_shiftLeft,
                    BitVec.getLsbD_and, BitVec.getLsbD_setWidth, BitVec.getLsbD_ofNat,
                    hi, show i < 64 by omega, decide_true, Bool.true_and]
                  by_cases hlt : i < 32 - immr % 32
                  · simp [hlt]
                  · simp [hlt, show i - (32 - immr % 32) < 32 by omega, show i - (32 - immr % 32) < 64 by omega]
                · simp only [h1, h2, h3, hUU, hUS, Bool.true_and, Bool.and_false, Bool.false_eq_true, ↓reduceIte,
                    zext_self .w64]
                  rfl
  | SBFM =>
      cases hR : aluReadReg iw false rn locMap [] with
      | none =>
          have hR' : aluReadReg (arm64RegWidthToW w) false rn locMap [] = none := hR
          simp [hR'] at hBf
      | some p =>
          rcases p with ⟨b0, src⟩
          have hR' : aluReadReg (arm64RegWidthToW w) false rn locMap [] = some (b0, src) := hR
          simp only [hR'] at hBf
          rcases pureState_readReg (pureState_nil sym ab tls env) hMatch hR with ⟨p0, hs0, hwf0, hev0, _⟩
          have hFinish : ∀ {b' : List Op} {p' : List Val} {res : BitVec iw.bits}
              (hs' : PureState sym ab tls env b' p')
              (hTop : ∃ rest, p' = .int iw res :: rest)
              (hEqVal : res.zeroExtend 64 =
                truncToRegWidth w (AsmCore.evalBitfield w .SBFM (s.readReg w .xzr) (s.readReg w rn) immr imms)),
              ∃ pushed rest, PureState sym ab tls env (aluFinishGpr w b' (.pushed (b'.length - 1))) pushed ∧
                pushed = .int .w64
                  (truncToRegWidth w (AsmCore.evalBitfield w .SBFM (s.readReg w .xzr) (s.readReg w rn) immr imms)) :: rest := by
            intro b' p' res hs' hTop hEqVal
            rcases pureState_finishGpr_of_top (w := w) hs' hTop with ⟨pf, hsf, rest, hpf⟩
            exact ⟨pf, rest, hsf, hpf.trans (congrArg (· :: rest) (congrArg (Val.int .w64 : BitVec 64 → Val) hEqVal))⟩
          by_cases h1 : (sf + 1 == N) = true
          · have h1' : (imms % (arm64RegWidthToW w).bits + 1 == (arm64RegWidthToW w).bits) = true := h1
            simp only [h1', ↓reduceIte] at hBf
            cases hBf
            have hA := pureState_emit hs0 (.const iw (BitVec.ofNat iw.bits r)) rfl [] (by simp)
            have hS := hA.2.2.2 src hwf0
            have hB := pureState_emit hA.1 (.bin .ashr iw) rfl
              [src, (aluEmit b0 (.const iw (BitVec.ofNat iw.bits r)) []).2] (by simp [hS.1, hA.2.1])
            rw [aluEmit_snd _ (.bin .ashr iw)]
            refine hFinish hB.1 ⟨_, by
              simp only [List.map_cons, List.map_nil] at hS hA ⊢
              rw [hS.2, hA.2.2.1]
              simp only [evalCorePureOp, argAt, List.getD_cons_zero, List.getD_cons_succ, hev0, Val.asInt_int, evalBinOp, hModR]
              rfl⟩ ?_
            cases w with
            | W32 =>
                dsimp only [iw, N, r, sf, arm64RegWidthToW, W.bits] at h1 ⊢
                simp [truncToRegWidth, AsmCore.evalBitfield, _root_.Arm64.CpuState.readReg,
                  _root_.Arm64.CpuState.readReg32, h1, hSS, hSU,
                  BitVec.truncate_eq_setWidth, BitVec.setWidth_setWidth_of_le]
            | W64 =>
                dsimp only [iw, N, r, sf, arm64RegWidthToW, W.bits] at h1 ⊢
                simp [truncToRegWidth, AsmCore.evalBitfield, _root_.Arm64.CpuState.readReg,
                  h1, hSS, hSU, BitVec.truncate_eq_setWidth, BitVec.setWidth_eq]
          · have h1' : ¬((imms % (arm64RegWidthToW w).bits + 1 == (arm64RegWidthToW w).bits) = true) := h1
            simp only [h1'] at hBf
            cases hBf
            let shlAmt := N - 1 - sf
            let ashrAmt := if sf ≥ r then N - (sf - r + 1) else r - sf - 1
            have hShlLt : shlAmt < N := by omega
            have hAshrLt : ashrAmt < N := by dsimp [ashrAmt]; split <;> omega
            have hModL : (BitVec.ofNat iw.bits shlAmt).toNat % iw.bits = shlAmt := by
              rw [ofNat_toNat_mod_bits (by cases w <;> simp [iw, arm64RegWidthToW]), Nat.mod_eq_of_lt hShlLt]
            have hModAr : (BitVec.ofNat iw.bits ashrAmt).toNat % iw.bits = ashrAmt := by
              rw [ofNat_toNat_mod_bits (by cases w <;> simp [iw, arm64RegWidthToW]), Nat.mod_eq_of_lt hAshrLt]
            have hL := pureState_emit hs0 (.const iw (BitVec.ofNat iw.bits shlAmt)) rfl [] (by simp)
            have hS := hL.2.2.2 src hwf0
            have hShl := pureState_emit hL.1 (.bin .shl iw) rfl
              [src, (aluEmit b0 (.const iw (BitVec.ofNat iw.bits shlAmt)) []).2] (by simp [hS.1, hL.2.1])
            have hAr := pureState_emit hShl.1 (.const iw (BitVec.ofNat iw.bits ashrAmt)) rfl [] (by simp)
            have hShl1 := hAr.2.2.2 _ hShl.2.1
            let bShl := aluEmit (aluEmit b0 (.const iw (BitVec.ofNat iw.bits shlAmt)) []).1 (.bin .shl iw)
              [src, (aluEmit b0 (.const iw (BitVec.ofNat iw.bits shlAmt)) []).2]
            have hAshr := pureState_emit hAr.1 (.bin .ashr iw) rfl
              [bShl.2, (aluEmit bShl.1 (.const iw (BitVec.ofNat iw.bits ashrAmt)) []).2] (by simp [bShl, hShl1.1, hAr.2.1])
            rw [aluEmit_snd _ (.bin .ashr iw)]
            refine hFinish hAshr.1 ⟨_, by
              simp only [bShl, List.map_cons, List.map_nil] at hShl1 hShl hAr hS hL ⊢
              rw [hShl1.2, hShl.2.2.1, hAr.2.2.1, hS.2, hL.2.2.1]
              simp only [evalCorePureOp, argAt, List.getD_cons_zero, List.getD_cons_succ, hev0, Val.asInt_int, evalBinOp, hModL, hModAr]
              rfl⟩ ?_
            have hTwo := sbfm_two_shifts_eq (W.bits_pos iw) ((s.readReg64 rn).truncate iw.bits) r sf hrLt hsLt
            cases w with
            | W32 =>
                simp only [truncToRegWidth, AsmCore.evalBitfield, _root_.Arm64.CpuState.readReg,
                  _root_.Arm64.CpuState.readReg32, iw, N, r, sf, arm64RegWidthToW, W.bits,
                  hSS, hSU, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
                  BitVec.truncate_eq_setWidth] at h1 hTwo ⊢
                simp only [h1, Bool.false_eq_true, ↓reduceIte]
                congr 1
                refine bv_eq_of_getLsbD fun i hi => ?_
                have hT := congrFun hTwo i
                simp only [hi, ↓reduceIte, shlAmt, ashrAmt, N, r, sf, iw, arm64RegWidthToW, W.bits] at hT ⊢
                rw [hT]
                by_cases hsr : imms % 32 ≥ immr % 32
                · simp only [hsr, ↓reduceIte, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
                    BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_not,
                    BitVec.getLsbD_ofNat, hi, decide_true,
                    Bool.true_and, show i < 64 by omega, testBit_pow2_sub_one,
                    show imms % 32 < 32 by omega, show imms % 32 < 64 by omega]
                  by_cases hlen : i < imms % 32 - immr % 32 + 1
                  · simp [hlen, show immr % 32 + i < 32 by omega, show immr % 32 + i < 64 by omega,
                      show i + immr % 32 = immr % 32 + i by omega]
                  · simp only [hlen, ↓reduceIte, decide_false, Bool.and_false, Bool.false_or,
                      Bool.not_false, Bool.and_true]
                    by_cases hbit : ((s.readReg64 rn).getLsbD (imms % 32)) = true <;>
                      simp [hbit, getLsbD_allOnes64 i (by omega)]
                · simp only [hsr, ↓reduceIte, BitVec.getLsbD_setWidth, BitVec.getLsbD_or,
                    BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, 
                    BitVec.getLsbD_ofNat, hi, decide_true,
                    Bool.true_and, show i < 64 by omega, testBit_pow2_sub_one,
                    show imms % 32 < 32 by omega, show imms % 32 < 64 by omega]
                  have hlt64 : ¬(32 - immr % 32 + (imms % 32 + 1) ≥ 64) := by omega
                  simp only [hlt64, ↓reduceIte, BitVec.getLsbD_not, BitVec.getLsbD_ofNat,
                    show i < 64 by omega, decide_true, Bool.true_and, testBit_pow2_sub_one]
                  by_cases hp : i < 32 - immr % 32
                  · simp [hp, show i < 32 - immr % 32 + (imms % 32 + 1) by omega]
                  · by_cases hpl : i < 32 - immr % 32 + (imms % 32 + 1)
                    · simp [hp, hpl, show i - (32 - immr % 32) < imms % 32 + 1 by omega,
                        show i - (32 - immr % 32) < 32 by omega, show i - (32 - immr % 32) < 64 by omega]
                    · simp only [hp, hpl, ↓reduceIte, decide_false, Bool.not_false, Bool.and_true,
                        show ¬(i - (32 - immr % 32) < imms % 32 + 1) by omega, Bool.and_false, Bool.false_or]
                      by_cases hbit : ((s.readReg64 rn).getLsbD (imms % 32)) = true <;>
                        simp [hbit, getLsbD_allOnes64 i (by omega)]
            | W64 =>
                simp only [truncToRegWidth, AsmCore.evalBitfield, _root_.Arm64.CpuState.readReg,
                  iw, N, r, sf, arm64RegWidthToW, W.bits, hSS, hSU, Bool.false_and, Bool.true_and, 
                  Bool.false_eq_true, ↓reduceIte, zext_self .w64] at h1 hTwo ⊢
                simp only [h1, Bool.false_eq_true, ↓reduceIte]
                refine bv_eq_of_getLsbD fun i hi => ?_
                have hT := congrFun hTwo i
                simp only [hi, ↓reduceIte, shlAmt, ashrAmt, N, r, sf, iw, arm64RegWidthToW, W.bits] at hT ⊢
                rw [hT]
                by_cases hsr : imms % 64 ≥ immr % 64
                · simp only [hsr, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_and,
                    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_not, BitVec.getLsbD_ofNat,
                    hi, decide_true, Bool.true_and, testBit_pow2_sub_one]
                  by_cases hlen : i < imms % 64 - immr % 64 + 1
                  · simp [hlen, show i + immr % 64 = immr % 64 + i by omega]
                  · simp only [hlen, ↓reduceIte, decide_false, Bool.and_false, Bool.false_or,
                      Bool.not_false, Bool.and_true]
                    by_cases hbit : ((s.readReg64 rn).getLsbD (imms % 64)) = true <;>
                      simp [hbit, getLsbD_allOnes64 i hi]
                · simp only [hsr, ↓reduceIte, BitVec.getLsbD_or, BitVec.getLsbD_and,
                    BitVec.getLsbD_shiftLeft, BitVec.getLsbD_ofNat, hi, decide_true,
                    Bool.true_and, testBit_pow2_sub_one]
                  by_cases htop : 64 - immr % 64 + (imms % 64 + 1) ≥ 64
                  · have hpl : i < 64 - immr % 64 + (imms % 64 + 1) := by omega
                    by_cases hp : i < 64 - immr % 64
                    · simp [htop, hp]
                    · simp [htop, hp, hpl, show i - (64 - immr % 64) < imms % 64 + 1 by omega,
                        show i - (64 - immr % 64) < 64 by omega]
                  · simp only [htop, ↓reduceIte, BitVec.getLsbD_not, BitVec.getLsbD_ofNat,
                      hi, decide_true, Bool.true_and, testBit_pow2_sub_one]
                    by_cases hp : i < 64 - immr % 64
                    · simp [hp, show i < 64 - immr % 64 + (imms % 64 + 1) by omega]
                    · by_cases hpl : i < 64 - immr % 64 + (imms % 64 + 1)
                      · simp [hp, hpl, show i - (64 - immr % 64) < imms % 64 + 1 by omega,
                          show i - (64 - immr % 64) < 64 by omega]
                      · simp only [hp, hpl, ↓reduceIte, decide_false, Bool.not_false, Bool.and_true,
                          show ¬(i - (64 - immr % 64) < imms % 64 + 1) by omega, Bool.and_false, Bool.false_or]
                        by_cases hbit : ((s.readReg64 rn).getLsbD (imms % 64)) = true <;>
                          simp [hbit, getLsbD_allOnes64 i hi]

private def addSubToBinOp : AddSubOp → BinOp
  | .ADD => .add
  | _ => .sub

private theorem check_addSubImm_sound {useTpidr : Bool} (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (w : RegWidth) (op : AddSubOp) (rd rn : Reg) (imm12 : BitVec 12) (shift12 : Bool)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkArm64AluInsn lm cc (.addSubImm w op rd rn imm12 shift12) st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) (.addSubImm w op rd rn imm12 shift12) st st' ops := by
  unfold checkArm64AluInsn at hChk
  dsimp only at hChk
  have hNF : op = .ADD ∨ op = .SUB := by
    cases op with | ADD => exact Or.inl rfl | SUB => exact Or.inr rfl | ADDS | SUBS => simp at hChk
  let imm64 : BitVec 64 := if shift12 then (imm12.zeroExtend 64) <<< 12 else imm12.zeroExtend 64
  have hChk' : arm64AluGprCheck cc rd st ops
      (match aluReadReg (arm64RegWidthToW w) true rn st.locMap [] with
       | none => none
       | some (ops0, lhs) =>
           let (ops1, rhs) := aluEmit ops0 (.const (arm64RegWidthToW w) (imm64.truncate (arm64RegWidthToW w).bits)) []
           let (ops2, res) := aluEmit ops1 (.bin (addSubToBinOp op) (arm64RegWidthToW w)) [lhs, rhs]
           some (aluFinishGpr w ops2 res)) = some st' := by
    rcases hNF with rfl | rfl <;> exact hChk
  have hPure : AtomSep.Effects.isCtPureNoEff (.addSubImm w op rd rn imm12 shift12) = true := by
    rcases hNF with rfl | rfl <;> rfl
  refine arm64AluGprCheck_sound lm ctx cc pc (.addSubImm w op rd rn imm12 shift12) w rd st st' ops _
    (fun s => (AtomSep.evalAddSubNoCarry w op ((AtomSep.MachineRegs.ofState s).readReg w rn) imm64).1)
    hChk'
    (fun s => by
      dsimp only [AtomSep.evalPureInstr?, AtomSep.evalAddSubImmPure]
      rw [(evalAddSubNoCarry_val w op _ imm64 hNF).1]
      rfl)
    hPure (fun s => by dsimp only [execInstPure, execAddSubImm]; split <;> rfl) ?_
  intro expOps hExp envCtx cfg ab env s hMatch
  cases hR : aluReadReg (arm64RegWidthToW w) true rn st.locMap [] with
  | none => simp [hR] at hExp
  | some p =>
      rcases p with ⟨b0, lhs⟩
      simp only [hR, Option.some.injEq] at hExp
      subst hExp
      rcases pureState_readReg (pureState_nil (arm64V4Arch.symAddr envCtx) ab cfg.tlsBase env) hMatch hR
        with ⟨p0, hs0, hwf0, hev0, _⟩
      have hC := pureState_emit hs0 (.const (arm64RegWidthToW w) (imm64.truncate _)) rfl [] (by simp)
      have hL := hC.2.2.2 lhs hwf0
      have hBin := pureState_emit hC.1 (.bin (addSubToBinOp op) (arm64RegWidthToW w)) (by cases op <;> rfl)
        [lhs, (aluEmit b0 (.const (arm64RegWidthToW w) (imm64.truncate _)) []).2] (by simp [hL.1, hC.2.1])
      rw [aluEmit_snd _ (.bin (addSubToBinOp op) (arm64RegWidthToW w))]
      rcases pureState_finishGpr_of_top (w := w) hBin.1 ⟨_, by
        simp only [List.map_cons, List.map_nil] at hL hC ⊢
        rw [hL.2, hC.2.2.1]
        simp only [evalCorePureOp, argAt, List.getD_cons_zero, List.getD_cons_succ, hev0, Val.asInt_int, evalBinOp]
        rfl⟩ with
        ⟨pf, hsf, rest, hpf⟩
      refine ⟨pf, rest, hsf, ?_⟩
      rw [hpf]
      have hV := (evalAddSubNoCarry_val w op ((AtomSep.MachineRegs.ofState s).readReg w rn) imm64 hNF).2
      rw [hV]
      rcases hNF with rfl | rfl <;>
        cases w <;> (simp [addSubToBinOp, AtomSep.MachineRegs.readReg_ofState,
          _root_.Arm64.CpuState.readReg, _root_.Arm64.CpuState.readReg32, arm64RegWidthToW, W.bits,
          BitVec.truncate_eq_setWidth, BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq]; rfl)

private theorem check_addSubShift_sound {useTpidr : Bool} (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (w : RegWidth) (op : AddSubOp) (rd rn rm : Reg) (sh : ShiftType) (amt : Nat)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkArm64AluInsn lm cc (.addSubShift w op rd rn rm sh amt) st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) (.addSubShift w op rd rn rm sh amt) st st' ops := by
  unfold checkArm64AluInsn at hChk
  dsimp only at hChk
  have hNF : op = .ADD ∨ op = .SUB := by
    cases op with | ADD => exact Or.inl rfl | SUB => exact Or.inr rfl | ADDS | SUBS => simp at hChk
  have hChk' : arm64AluGprCheck cc rd st ops
      (match aluReadReg (arm64RegWidthToW w) false rn st.locMap [] with
       | none => none
       | some (ops0, lhs) =>
           match aluReadReg (arm64RegWidthToW w) false rm st.locMap ops0 with
           | none => none
           | some (ops1, rhsRaw) =>
               let (ops2, rhs) := aluApplyShift (arm64RegWidthToW w) ops1 rhsRaw sh amt
               let (ops3, res) := aluEmit ops2 (.bin (addSubToBinOp op) (arm64RegWidthToW w)) [lhs, rhs]
               some (aluFinishGpr w ops3 res)) = some st' := by
    rcases hNF with rfl | rfl <;> exact hChk
  have hPure : AtomSep.Effects.isCtPureNoEff (.addSubShift w op rd rn rm sh amt) = true := by
    rcases hNF with rfl | rfl <;> rfl
  refine arm64AluGprCheck_sound lm ctx cc pc (.addSubShift w op rd rn rm sh amt) w rd st st' ops _
    (fun s => (AtomSep.evalAddSubNoCarry w op
      ((AtomSep.MachineRegs.ofState s).readReg w rn)
      (shiftVal w ((AtomSep.MachineRegs.ofState s).readReg w rm) sh amt)).1)
    hChk'
    (fun s => by
      dsimp only [AtomSep.evalPureInstr?, AtomSep.evalAddSubShiftPure]
      rw [(evalAddSubNoCarry_val w op _ _ hNF).1]
      rfl)
    hPure (fun s => by dsimp only [execInstPure, execAddSubShift]; split <;> rfl) ?_
  intro expOps hExp envCtx cfg ab env s hMatch
  cases hR1 : aluReadReg (arm64RegWidthToW w) false rn st.locMap [] with
  | none => simp [hR1] at hExp
  | some p1 =>
      rcases p1 with ⟨b1, lhs⟩
      simp only [hR1] at hExp
      cases hR2 : aluReadReg (arm64RegWidthToW w) false rm st.locMap b1 with
      | none => simp [hR2] at hExp
      | some p2 =>
          rcases p2 with ⟨b2, rhsRaw⟩
          simp only [hR2, Option.some.injEq] at hExp
          subst hExp
          rcases pureState_readReg (pureState_nil (arm64V4Arch.symAddr envCtx) ab cfg.tlsBase env) hMatch hR1
            with ⟨pu1, hs1, hwf1, hev1, _⟩
          rcases pureState_readReg hs1 hMatch hR2 with ⟨pu2, hs2, hwf2, hev2, hpres2⟩
          have hL1 := hpres2 lhs hwf1
          rcases pureState_applyShift hs2 hwf2 hev2 sh amt with ⟨pu3, hs3, hwf3, hev3, hpres3⟩
          have hL2 := hpres3 lhs hL1.1
          have hBin := pureState_emit hs3 (.bin (addSubToBinOp op) (arm64RegWidthToW w)) (by cases op <;> rfl)
            [lhs, (aluApplyShift (arm64RegWidthToW w) b2 rhsRaw sh amt).2] (by simp [hL2.1, hwf3])
          rw [aluEmit_snd]
          rcases pureState_finishGpr_of_top (w := w) hBin.1 ⟨_, by
            simp only [List.map_cons, List.map_nil]
            rw [hL2.2, hL1.2, hev1, hev3]
            simp only [evalCorePureOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt_int, evalBinOp]
            rfl⟩ with
            ⟨pf, hsf, rest, hpf⟩
          refine ⟨pf, rest, hsf, ?_⟩
          rw [hpf]
          have hV := (evalAddSubNoCarry_val w op
            ((AtomSep.MachineRegs.ofState s).readReg w rn)
            (shiftVal w ((AtomSep.MachineRegs.ofState s).readReg w rm) sh amt) hNF).2
          rw [hV]
          rcases hNF with rfl | rfl <;>
            cases w <;> (simp [addSubToBinOp, shiftVal, AtomSep.MachineRegs.readReg_ofState,
              _root_.Arm64.CpuState.readReg, _root_.Arm64.CpuState.readReg32,
              arm64RegWidthToW, W.bits, BitVec.truncate_eq_setWidth,
              BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq]; rfl)

private theorem check_addSubExt_sound {useTpidr : Bool} (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (w : RegWidth) (op : AddSubOp) (rd rn rm : Reg) (ext : ExtendType) (amt : Nat)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkArm64AluInsn lm cc (.addSubExt w op rd rn rm ext amt) st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) (.addSubExt w op rd rn rm ext amt) st st' ops := by
  unfold checkArm64AluInsn at hChk
  dsimp only at hChk
  have hNF : op = .ADD ∨ op = .SUB := by
    cases op with | ADD => exact Or.inl rfl | SUB => exact Or.inr rfl | ADDS | SUBS => simp at hChk
  have hChk' : (if decide (amt < (arm64RegWidthToW w).bits) = true then
      arm64AluGprCheck cc rd st ops
        (match aluReadReg (arm64RegWidthToW w) true rn st.locMap [] with
         | none => none
         | some (ops0, lhs) =>
             match aluExtendReg (arm64RegWidthToW w) rm ext st.locMap ops0 with
             | none => none
             | some (ops1, extV) =>
                 let (ops2, rhs) := aluApplyShift (arm64RegWidthToW w) ops1 extV .LSL amt
                 let (ops3, res) := aluEmit ops2 (.bin (addSubToBinOp op) (arm64RegWidthToW w)) [lhs, rhs]
                 some (aluFinishGpr w ops3 res))
      else none) = some st' := by
    rcases hNF with rfl | rfl <;> exact hChk
  have hPure : AtomSep.Effects.isCtPureNoEff (.addSubExt w op rd rn rm ext amt) = true := by
    rcases hNF with rfl | rfl <;> rfl
  split at hChk'
  · rename_i hAmtDec
    have hAmt : amt < (arm64RegWidthToW w).bits := of_decide_eq_true hAmtDec
    refine arm64AluGprCheck_sound lm ctx cc pc (.addSubExt w op rd rn rm ext amt) w rd st st' ops _
      (fun s => (AtomSep.evalAddSubNoCarry w op
        ((AtomSep.MachineRegs.ofState s).readReg w rn)
        (extendVal w ((AtomSep.MachineRegs.ofState s).readReg64 rm) ext amt)).1)
      hChk'
      (fun s => by
        dsimp only [AtomSep.evalPureInstr?, AtomSep.evalAddSubExtPure]
        rw [(evalAddSubNoCarry_val w op _ _ hNF).1]
        rfl)
      hPure (fun s => by dsimp only [execInstPure, execAddSubExt]; split <;> rfl) ?_
    intro expOps hExp envCtx cfg ab env s hMatch
    cases hR1 : aluReadReg (arm64RegWidthToW w) true rn st.locMap [] with
    | none => simp [hR1] at hExp
    | some p1 =>
        rcases p1 with ⟨b1, lhs⟩
        simp only [hR1] at hExp
        cases hR2 : aluExtendReg (arm64RegWidthToW w) rm ext st.locMap b1 with
        | none => simp [hR2] at hExp
        | some p2 =>
            rcases p2 with ⟨b2, extV⟩
            simp only [hR2, Option.some.injEq] at hExp
            subst hExp
            rcases pureState_readReg (pureState_nil (arm64V4Arch.symAddr envCtx) ab cfg.tlsBase env) hMatch hR1
              with ⟨pu1, hs1, hwf1, hev1, _⟩
            rcases pureState_extendReg hs1 hMatch hR2 with ⟨pu2, hs2, hwf2, hev2, hpres2⟩
            have hL1 := hpres2 lhs hwf1
            rcases pureState_applyShift hs2 hwf2 hev2 .LSL amt with ⟨pu3, hs3, hwf3, hev3, hpres3⟩
            have hL2 := hpres3 lhs hL1.1
            have hBin := pureState_emit hs3 (.bin (addSubToBinOp op) (arm64RegWidthToW w)) (by cases op <;> rfl)
              [lhs, (aluApplyShift (arm64RegWidthToW w) b2 extV .LSL amt).2] (by simp [hL2.1, hwf3])
            rw [aluEmit_snd]
            rcases pureState_finishGpr_of_top (w := w) hBin.1 ⟨_, by
              simp only [List.map_cons, List.map_nil]
              rw [hL2.2, hL1.2, hev1, hev3]
              simp only [evalCorePureOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt_int, evalBinOp]
              rfl⟩ with
              ⟨pf, hsf, rest, hpf⟩
            refine ⟨pf, rest, hsf, ?_⟩
            rw [hpf]
            have hV := (evalAddSubNoCarry_val w op
              ((AtomSep.MachineRegs.ofState s).readReg w rn)
              (extendVal w ((AtomSep.MachineRegs.ofState s).readReg64 rm) ext amt) hNF).2
            rw [hV]
            rcases hNF with rfl | rfl <;>
            · cases w with
              | W32 =>
                  have hMod32 : amt % 32 = amt := Nat.mod_eq_of_lt hAmt
                  have hSext8 : ∀ (x : BitVec 8), (x.signExtend 64).setWidth 32 = x.signExtend 32 := by
                    intro x; refine bv_eq_of_getLsbD fun i hi => ?_
                    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, BitVec.getLsbD_signExtend]
                    simp [hi, show i < 64 by omega]
                  have hSext16 : ∀ (x : BitVec 16), (x.signExtend 64).setWidth 32 = x.signExtend 32 := by
                    intro x; refine bv_eq_of_getLsbD fun i hi => ?_
                    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend, BitVec.getLsbD_signExtend]
                    simp [hi, show i < 64 by omega]
                  have hSext32 : ∀ (x : BitVec 32), (x.signExtend 64).setWidth 32 = x := by
                    intro x; refine bv_eq_of_getLsbD fun i hi => ?_
                    rw [BitVec.getLsbD_setWidth, BitVec.getLsbD_signExtend]
                    simp [hi, show i < 64 by omega]
                  cases ext <;>
                    (simp [addSubToBinOp, extendVal, shift32, hMod32, hSext8, hSext16, hSext32,
                      AtomSep.MachineRegs.readReg_ofState, AtomSep.MachineRegs.readReg64_ofState,
                      _root_.Arm64.CpuState.readReg, _root_.Arm64.CpuState.readReg32, arm64RegWidthToW, W.bits,
                      BitVec.truncate_eq_setWidth, BitVec.setWidth_setWidth_of_le,
                      BitVec.setWidth_shiftLeft_of_le, BitVec.setWidth_eq]; rfl)
              | W64 =>
                  have hMod64 : amt % 64 = amt := Nat.mod_eq_of_lt hAmt
                  cases ext <;>
                    (simp [addSubToBinOp, extendVal, shift64, hMod64,
                      AtomSep.MachineRegs.readReg_ofState, AtomSep.MachineRegs.readReg64_ofState,
                      _root_.Arm64.CpuState.readReg, arm64RegWidthToW, W.bits,
                      BitVec.truncate_eq_setWidth, BitVec.setWidth_eq]; rfl)
  · cases hChk'

private theorem check_logicalImm_sound {useTpidr : Bool} (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (w : RegWidth) (op : LogicalOp) (rd rn : Reg) (mask : BitVec 64)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkArm64AluInsn lm cc (.logicalImm w op rd rn mask) st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) (.logicalImm w op rd rn mask) st st' ops := by
  unfold checkArm64AluInsn at hChk
  dsimp only at hChk
  have hNF : op ≠ .ANDS ∧ op ≠ .BICS := by
    cases op with | ANDS | BICS => simp at hChk | _ => exact ⟨by decide, by decide⟩
  have hChk' : arm64AluGprCheck cc rd st ops
      (match aluReadReg (arm64RegWidthToW w) false rn st.locMap [] with
       | none => none
       | some (ops0, lhs) =>
           let (ops1, rhs) := aluEmit ops0 (.const (arm64RegWidthToW w) (mask.truncate (arm64RegWidthToW w).bits)) []
           aluLogicalCombine w op ops1 lhs rhs) = some st' := by
    cases op with
    | ANDS => exact absurd rfl hNF.1
    | BICS => exact absurd rfl hNF.2
    | _ => exact hChk
  have hPure : AtomSep.Effects.isCtPureNoEff (.logicalImm w op rd rn mask) = true := by
    cases op with
    | ANDS => exact absurd rfl hNF.1
    | BICS => exact absurd rfl hNF.2
    | _ => rfl
  refine arm64AluGprCheck_sound lm ctx cc pc (.logicalImm w op rd rn mask) w rd st st' ops _
    (fun s => (AtomSep.evalLogicalPure w op ((AtomSep.MachineRegs.ofState s).readReg w rn) mask).1)
    hChk'
    (fun s => by
      dsimp only [AtomSep.evalPureInstr?, AtomSep.evalLogicalImmPure]
      rw [(evalLogicalPure_noFlag w op _ mask hNF).1]
      rfl)
    hPure (fun s => by dsimp only [execInstPure, execLogicalImm]; split <;> rfl) ?_
  intro expOps hExp envCtx cfg ab env s hMatch
  cases hR : aluReadReg (arm64RegWidthToW w) false rn st.locMap [] with
  | none => simp [hR] at hExp
  | some p =>
      rcases p with ⟨b0, lhs⟩
      simp only [hR] at hExp
      rcases pureState_readReg (pureState_nil (arm64V4Arch.symAddr envCtx) ab cfg.tlsBase env) hMatch hR
        with ⟨p0, hs0, hwf0, hev0, _⟩
      have hC := pureState_emit hs0 (.const (arm64RegWidthToW w) (mask.truncate _)) rfl [] (by simp)
      have hL := hC.2.2.2 lhs hwf0
      rcases (pureState_logicalCombine hC.1 hL.1 hC.2.1 (hL.2.trans hev0)
        (hC.2.2.1.trans rfl) hExp).2 with ⟨pf, rest, hsf, hpf⟩
      refine ⟨pf, rest, hsf, ?_⟩
      rw [hpf]
      have hV := (evalLogicalPure_noFlag w op ((AtomSep.MachineRegs.ofState s).readReg w rn) mask hNF).2
      rw [hV]
      cases op with
      | ANDS => exact absurd rfl hNF.1
      | BICS => exact absurd rfl hNF.2
      | AND | BIC | ORR | ORN | EOR | EON =>
          cases w <;> simp [AtomSep.MachineRegs.readReg_ofState, _root_.Arm64.CpuState.readReg,
            _root_.Arm64.CpuState.readReg32, arm64RegWidthToW, W.bits,
            BitVec.truncate_eq_setWidth, BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq]

private theorem check_logicalShift_sound {useTpidr : Bool} (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (w : RegWidth) (op : LogicalOp) (rd rn rm : Reg) (sh : ShiftType) (amt : Nat)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkArm64AluInsn lm cc (.logicalShift w op rd rn rm sh amt) st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) (.logicalShift w op rd rn rm sh amt) st st' ops := by
  unfold checkArm64AluInsn at hChk
  dsimp only at hChk
  have hNF : op ≠ .ANDS ∧ op ≠ .BICS := by
    cases op with | ANDS | BICS => simp at hChk | _ => exact ⟨by decide, by decide⟩
  have hChk' : arm64AluGprCheck cc rd st ops
      (match aluReadReg (arm64RegWidthToW w) false rn st.locMap [] with
       | none => none
       | some (ops0, lhs) =>
           match aluReadReg (arm64RegWidthToW w) false rm st.locMap ops0 with
           | none => none
           | some (ops1, rhsRaw) =>
               let (ops2, rhs) := aluApplyShift (arm64RegWidthToW w) ops1 rhsRaw sh amt
               aluLogicalCombine w op ops2 lhs rhs) = some st' := by
    cases op with
    | ANDS => exact absurd rfl hNF.1
    | BICS => exact absurd rfl hNF.2
    | _ => exact hChk
  have hPure : AtomSep.Effects.isCtPureNoEff (.logicalShift w op rd rn rm sh amt) = true := by
    cases op with
    | ANDS => exact absurd rfl hNF.1
    | BICS => exact absurd rfl hNF.2
    | _ => rfl
  refine arm64AluGprCheck_sound lm ctx cc pc (.logicalShift w op rd rn rm sh amt) w rd st st' ops _
    (fun s => (AtomSep.evalLogicalPure w op
      ((AtomSep.MachineRegs.ofState s).readReg w rn)
      (shiftVal w ((AtomSep.MachineRegs.ofState s).readReg w rm) sh amt)).1)
    hChk'
    (fun s => by
      dsimp only [AtomSep.evalPureInstr?, AtomSep.evalLogicalShiftPure]
      rw [(evalLogicalPure_noFlag w op _ _ hNF).1]
      rfl)
    hPure (fun s => by dsimp only [execInstPure, execLogicalShift]; split <;> rfl) ?_
  intro expOps hExp envCtx cfg ab env s hMatch
  cases hR1 : aluReadReg (arm64RegWidthToW w) false rn st.locMap [] with
  | none => simp [hR1] at hExp
  | some p1 =>
      rcases p1 with ⟨b1, lhs⟩
      simp only [hR1] at hExp
      cases hR2 : aluReadReg (arm64RegWidthToW w) false rm st.locMap b1 with
      | none => simp [hR2] at hExp
      | some p2 =>
          rcases p2 with ⟨b2, rhsRaw⟩
          simp only [hR2] at hExp
          rcases pureState_readReg (pureState_nil (arm64V4Arch.symAddr envCtx) ab cfg.tlsBase env) hMatch hR1
            with ⟨pu1, hs1, hwf1, hev1, _⟩
          rcases pureState_readReg hs1 hMatch hR2 with ⟨pu2, hs2, hwf2, hev2, hpres2⟩
          have hL1 := hpres2 lhs hwf1
          rcases pureState_applyShift hs2 hwf2 hev2 sh amt with ⟨pu3, hs3, hwf3, hev3, hpres3⟩
          have hL2 := hpres3 lhs hL1.1
          rcases (pureState_logicalCombine hs3 hL2.1 hwf3 (hL2.2.trans (hL1.2.trans hev1))
            hev3 hExp).2 with ⟨pf, rest, hsf, hpf⟩
          refine ⟨pf, rest, hsf, ?_⟩
          rw [hpf]
          have hV := (evalLogicalPure_noFlag w op
            ((AtomSep.MachineRegs.ofState s).readReg w rn)
            (shiftVal w ((AtomSep.MachineRegs.ofState s).readReg w rm) sh amt) hNF).2
          rw [hV]
          cases op with
          | ANDS => exact absurd rfl hNF.1
          | BICS => exact absurd rfl hNF.2
          | AND | BIC | ORR | ORN | EOR | EON =>
              cases w <;> simp [shiftVal, AtomSep.MachineRegs.readReg_ofState,
                _root_.Arm64.CpuState.readReg, _root_.Arm64.CpuState.readReg32,
                arm64RegWidthToW, W.bits, BitVec.truncate_eq_setWidth, BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq]

private theorem check_dataProc2_sound {useTpidr : Bool} (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (w : RegWidth) (op : DataProc2Op) (rd rn rm : Reg)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkArm64AluInsn lm cc (.dataProc2 w op rd rn rm) st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) (.dataProc2 w op rd rn rm) st st' ops := by
  unfold checkArm64AluInsn at hChk
  let bop : BinOp := match op with
    | .LSLV => .shl | .LSRV => .lshr | .ASRV => .ashr | _ => .ror
  let shKind : ShiftType := match op with
    | .LSLV => .LSL | .LSRV => .LSR | .ASRV => .ASR | _ => .ROR
  cases op with
  | UDIV => exact arm64_sim_div_step lm ctx cc pc w .UDIV rd rn rm st st' ops (Or.inl rfl) hChk
  | SDIV => exact arm64_sim_div_step lm ctx cc pc w .SDIV rd rn rm st st' ops (Or.inr rfl) hChk
  | LSLV | LSRV | ASRV | RORV =>
      dsimp only at hChk
      refine arm64AluGprCheck_sound lm ctx cc pc _ w rd st st' ops _
        (fun s =>
          let rb := AtomSep.MachineRegs.ofState s
          let x := rb.readReg w rn
          let y := rb.readReg w rm
          match w with
          | .W32 => (shift32 (x.truncate 32) shKind (y.truncate 32).toNat).zeroExtend 64
          | .W64 => shift64 x shKind y.toNat)
        hChk (fun _ => by cases w <;> rfl) rfl (fun _ => rfl) ?_
      intro expOps hExp envCtx cfg ab env s hMatch
      cases hR1 : aluReadReg (arm64RegWidthToW w) false rn st.locMap [] with
      | none => simp [hR1] at hExp
      | some p1 =>
          rcases p1 with ⟨b1, lhs⟩
          simp only [hR1] at hExp
          cases hR2 : aluReadReg (arm64RegWidthToW w) false rm st.locMap b1 with
          | none => simp [hR2] at hExp
          | some p2 =>
              rcases p2 with ⟨b2, rhs⟩
              simp only [hR2, Option.some.injEq] at hExp
              subst hExp
              rcases pureState_readReg (pureState_nil (arm64V4Arch.symAddr envCtx) ab cfg.tlsBase env) hMatch hR1
                with ⟨pu1, hs1, hwf1, hev1, _⟩
              rcases pureState_readReg hs1 hMatch hR2 with ⟨pu2, hs2, hwf2, hev2, hpres2⟩
              have hL1 := hpres2 lhs hwf1
              have hBin := pureState_emit hs2 (.bin bop (arm64RegWidthToW w)) rfl [lhs, rhs] (by simp [hL1.1, hwf2])
              rw [aluEmit_snd _ (.bin bop (arm64RegWidthToW w))]
              rcases pureState_finishGpr_of_top (w := w) hBin.1 ⟨_, by
                simp only [List.map_cons, List.map_nil]
                rw [hL1.2, hev1, hev2]
                simp only [evalCorePureOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt_int, evalBinOp, bop]
                rfl⟩ with
                ⟨pf, hsf, rest, hpf⟩
              refine ⟨pf, rest, hsf, ?_⟩
              rw [hpf]
              cases w <;> (simp only [shift32, shift64, arm64RegWidthToW, W.bits, shKind,
                AtomSep.MachineRegs.readReg_ofState, _root_.Arm64.CpuState.readReg,
                _root_.Arm64.CpuState.readReg32, BitVec.truncate_eq_setWidth,
                BitVec.setWidth_setWidth_of_le (h := (by decide : 32 ≤ 64)), BitVec.setWidth_eq]; try rfl)

private theorem checkArm64IslandOp_eq (lm : LeakModel) (insn : _root_.Arm64.Instr)
    (locMap : LocMap Arm64Loc) (op : Op) :
    checkArm64IslandOp lm insn locMap op =
      @checkIsaIslandOp _ _ _ Arm64Loc _ arm64LocDecEq arm64IslandSpec lm insn locMap op := by
  letI : DecidableEq Arm64Loc := arm64LocDecEq
  dsimp only [checkArm64IslandOp, checkIsaIslandOp]
  rw [arm64IslandSpec_classify, arm64IslandSpec_eligibleLocs, arm64IslandSpec_table]
  cases arm64RawClassify insn with
  | none => rfl
  | some tup =>
      rcases tup with ⟨r, inLocs, outLocs⟩
      cases op with
      | isaRaw r' argVars =>
          dsimp only
          by_cases h1 : (r == r' && Arm64Loc.eligibleIslandLocs inLocs && Arm64Loc.eligibleIslandLocs outLocs) = true
          · simp only [h1, ↓reduceIte]
            cases arm64RawTable r with
            | none => rfl
            | some tbl =>
                rcases tbl with ⟨eff, timing, retTys⟩
                cases resolveLocs locMap inLocs with
                | none => rfl
                | some expectedArgs =>
                    dsimp only
                    by_cases h2 : (argVars == expectedArgs && outLocs.length == retTys.length) = true
                    · simp only [h2, ↓reduceIte]
                      cases lm <;> cases timing <;> rfl
                    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
          · simp only [h1, Bool.false_eq_true, ↓reduceIte]
      | _ => rfl

private theorem check_island_fallback_sound
    {useTpidr : Bool}
    (hRelIrrel : ∀ cfg1 cfg2 r ins outs, arm64RawRel cfg1 r ins outs → arm64RawRel cfg2 r ins outs)
    (hStepMk : ∀ cfg insn (s : _root_.Arm64.State),
      s.status = .Running → s.dit = true → cfg.ditEnabled = true →
      arm64RawStep cfg insn s
        { _root_.Arm64.execInstPure insn s with pc := s.pc, fpsr := s.fpsr }
        (.pc s.pc :: _root_.Arm64.instEffects s (_root_.Arm64.execInstPure insn s) insn))
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : _root_.Arm64.Instr) (st st' : Arm64StepState) (ops : List Op)
    (hChk : (match ops with
      | [op] =>
          match arm64RawClassify insn with
          | some (_, _, outLocs) =>
              if @PreservedMap.disjointInReg Arm64Loc arm64LocDecEq st.savedMap outLocs &&
                  @retAddrDisjoint Arm64Loc arm64LocDecEq (some .x30) cc st.retState outLocs then
                match checkArm64IslandOp lm insn st.locMap op with
                | some lm' => some { st with locMap := lm' }
                | none => none
              else none
          | none => none
      | _ => none) = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) insn st st' ops := by
  cases ops with
  | nil => simp at hChk
  | cons op rest =>
      cases rest with
      | cons _ _ => simp at hChk
      | nil =>
          cases hCls : arm64RawClassify insn with
          | none => simp [hCls] at hChk
          | some tup =>
              rcases tup with ⟨r, inLocs, outLocs⟩
              simp only [hCls, Bool.and_eq_true] at hChk
              split at hChk
              · rename_i hCond
                cases hIsl : checkArm64IslandOp lm insn st.locMap op with
                | none => simp [hIsl] at hChk
                | some lm' =>
                    simp only [hIsl, Option.some.injEq] at hChk
                    subst hChk
                    rw [checkArm64IslandOp_eq] at hIsl
                    exact arm64_sim_island_step hRelIrrel hStepMk lm ctx cc pc insn st op r inLocs outLocs lm'
                      hCls hCond.1 hCond.2 hIsl
              · simp at hChk

private theorem evalBinOp_mulhU_w64 (a b : BitVec 64) :
    evalBinOp .mulhU .w64 a b =
      ((a.zeroExtend 128 * b.zeroExtend 128) >>> 64).truncate 64 := by
  apply BitVec.eq_of_toNat_eq
  simp only [evalBinOp, W.bits, BitVec.toNat_ofNat, BitVec.truncate_eq_setWidth,
    BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_mul,
    Nat.shiftRight_eq_div_pow]
  have ha : a.toNat < 2 ^ 64 := a.isLt
  have hb : b.toNat < 2 ^ 64 := b.isLt
  have h1 : a.toNat % 2 ^ 128 = a.toNat := Nat.mod_eq_of_lt (by omega)
  have h2 : b.toNat % 2 ^ 128 = b.toNat := Nat.mod_eq_of_lt (by omega)
  have hmul : a.toNat * b.toNat < 2 ^ 128 := by
    calc a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 := Nat.mul_lt_mul'' ha hb
      _ = 2 ^ 128 := by decide
  rw [h1, h2, Nat.mod_eq_of_lt hmul]

private theorem evalBinOp_mulhS_w64 (a b : BitVec 64) :
    evalBinOp .mulhS .w64 a b =
      ((a.signExtend 128 * b.signExtend 128) >>> 64).truncate 64 := by
  have ha : a.signExtend 128 = BitVec.ofInt 128 a.toInt := by
    rw [← BitVec.toInt_signExtend_of_le (x := a) (v := 128) (by decide), BitVec.ofInt_toInt]
  have hb : b.signExtend 128 = BitVec.ofInt 128 b.toInt := by
    rw [← BitVec.toInt_signExtend_of_le (x := b) (v := 128) (by decide), BitVec.ofInt_toInt]
  rw [ha, hb, ← BitVec.ofInt_mul]
  apply BitVec.eq_of_toNat_eq
  simp only [evalBinOp, W.bits, BitVec.toNat_ofInt, BitVec.truncate_eq_setWidth,
    BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hdiv : ∀ x : Int,
      ((x / (2 ^ 64 : Int)) % ((2 ^ 64 : Nat) : Int)).toNat =
        ((x % ((2 ^ 128 : Nat) : Int)).toNat / 2 ^ 64) % 2 ^ 64 := by
    intro x
    omega
  exact hdiv (a.toInt * b.toInt)

private theorem check_dataProc3_sound
    {useTpidr : Bool}
    (hRelIrrel : ∀ cfg1 cfg2 r ins outs, arm64RawRel cfg1 r ins outs → arm64RawRel cfg2 r ins outs)
    (hStepMk : ∀ cfg insn (s : _root_.Arm64.State),
      s.status = .Running → s.dit = true → cfg.ditEnabled = true →
      arm64RawStep cfg insn s
        { _root_.Arm64.execInstPure insn s with pc := s.pc, fpsr := s.fpsr }
        (.pc s.pc :: _root_.Arm64.instEffects s (_root_.Arm64.execInstPure insn s) insn))
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (w : RegWidth) (op : DataProc3Op) (rd rn rm ra : Reg)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkArm64AluInsn lm cc (.dataProc3 w op rd rn rm ra) st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) (.dataProc3 w op rd rn rm ra) st st' ops := by
  unfold checkArm64AluInsn at hChk
  let addOp : BinOp := match op with
    | .MSUB | .SMSUBL | .UMSUBL => .sub | _ => .add
  let extOp : CorePureOp := match op with
    | .SMADDL | .SMSUBL => .sext .w32 .w64 | _ => .zext .w32 .w64
  let mulhOp : BinOp := match op with
    | .SMULH => .mulhS | _ => .mulhU
  cases op with
  | MADD | MSUB =>
      dsimp only at hChk
      refine arm64AluGprCheck_sound lm ctx cc pc _ w rd st st' ops _
        (fun s =>
          let rb := AtomSep.MachineRegs.ofState s
          match w with
          | .W32 => (match addOp with
              | .sub => (rb.readReg32 ra - rb.readReg32 rn * rb.readReg32 rm).zeroExtend 64
              | _ => (rb.readReg32 ra + rb.readReg32 rn * rb.readReg32 rm).zeroExtend 64)
          | .W64 => (match addOp with
              | .sub => rb.readReg64 ra - rb.readReg64 rn * rb.readReg64 rm
              | _ => rb.readReg64 ra + rb.readReg64 rn * rb.readReg64 rm))
        hChk (fun _ => by cases w <;> rfl) rfl (fun _ => rfl) ?_
      intro expOps hExp envCtx cfg ab env s hMatch
      cases hR1 : aluReadReg (arm64RegWidthToW w) false rn st.locMap [] with
      | none => simp [hR1] at hExp
      | some p1 =>
          rcases p1 with ⟨b1, n⟩; simp only [hR1] at hExp
          cases hR2 : aluReadReg (arm64RegWidthToW w) false rm st.locMap b1 with
          | none => simp [hR2] at hExp
          | some p2 =>
              rcases p2 with ⟨b2, m⟩; simp only [hR2] at hExp
              cases hR3 : aluReadReg (arm64RegWidthToW w) false ra st.locMap b2 with
              | none => simp [hR3] at hExp
              | some p3 =>
                  rcases p3 with ⟨b3, a⟩; simp only [hR3, Option.some.injEq] at hExp
                  subst hExp
                  rcases pureState_readReg (pureState_nil (arm64V4Arch.symAddr envCtx) ab cfg.tlsBase env) hMatch hR1
                    with ⟨pu1, hs1, hwf1, hev1, _⟩
                  rcases pureState_readReg hs1 hMatch hR2 with ⟨pu2, hs2, hwf2, hev2, hpres2⟩
                  rcases pureState_readReg hs2 hMatch hR3 with ⟨pu3, hs3, hwf3, hev3, hpres3⟩
                  have hN2 := hpres2 n hwf1
                  have hN3 := hpres3 n hN2.1
                  have hM3 := hpres3 m hwf2
                  have hMul := pureState_emit hs3 (.bin .mul (arm64RegWidthToW w)) rfl [n, m] (by simp [hN3.1, hM3.1])
                  have hA4 := hMul.2.2.2 a hwf3
                  have hAdd := pureState_emit hMul.1 (.bin addOp (arm64RegWidthToW w)) rfl
                    [a, (aluEmit b3 (.bin .mul (arm64RegWidthToW w)) [n, m]).2] (by simp [hA4.1, hMul.2.1])
                  rw [aluEmit_snd _ (.bin addOp (arm64RegWidthToW w))]
                  rcases pureState_finishGpr_of_top (w := w) hAdd.1 ⟨_, by
                    simp only [List.map_cons, List.map_nil] at hA4 hMul ⊢
                    rw [hA4.2, hev3, hMul.2.2.1]
                    rw [hN3.2, hN2.2, hev1, hM3.2, hev2]
                    simp only [evalCorePureOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt_int, evalBinOp, addOp]
                    rfl⟩ with ⟨pf, hsf, rest, hpf⟩
                  refine ⟨pf, rest, hsf, ?_⟩
                  rw [hpf]
                  cases w <;> (simp [AtomSep.MachineRegs.readReg32_ofState, AtomSep.MachineRegs.readReg64_ofState,
                    _root_.Arm64.CpuState.readReg32, arm64RegWidthToW, W.bits, addOp,
                    BitVec.truncate_eq_setWidth, BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq]; rfl)
  | SMADDL | SMSUBL | UMADDL | UMSUBL =>
      cases w with
      | W32 => simp at hChk
      | W64 =>
          dsimp only [extOp, addOp] at hChk ⊢
          refine arm64AluGprCheck_sound lm ctx cc pc _ .W64 rd st st' ops _
            (fun s =>
              let rb := AtomSep.MachineRegs.ofState s
              match extOp, addOp with
              | .sext _ _, .add => rb.readReg64 ra + (rb.readReg32 rn).signExtend 64 * (rb.readReg32 rm).signExtend 64
              | .sext _ _, .sub => rb.readReg64 ra - (rb.readReg32 rn).signExtend 64 * (rb.readReg32 rm).signExtend 64
              | _, .add => rb.readReg64 ra + (rb.readReg32 rn).zeroExtend 64 * (rb.readReg32 rm).zeroExtend 64
              | _, _ => rb.readReg64 ra - (rb.readReg32 rn).zeroExtend 64 * (rb.readReg32 rm).zeroExtend 64)
            hChk (fun _ => rfl) rfl (fun _ => rfl) ?_
          intro expOps hExp envCtx cfg ab env s hMatch
          cases hR1 : aluReadReg .w32 false rn st.locMap [] with
          | none => simp [hR1] at hExp
          | some p1 =>
              rcases p1 with ⟨b1, n32⟩; simp only [hR1] at hExp
              cases hR2 : aluReadReg .w32 false rm st.locMap b1 with
              | none => simp [hR2] at hExp
              | some p2 =>
                  rcases p2 with ⟨b2, m32⟩; simp only [hR2] at hExp
                  have hR3_eq := hExp
                  simp only [Bool.false_eq_true, ↓reduceIte] at hR3_eq
                  cases hR3 : aluReadReg .w64 false ra st.locMap
                      (aluEmit (aluEmit b2 extOp [n32]).1 extOp [m32]).1 with
                  | none =>
                      dsimp only [extOp] at hR3
                      simp [hR3] at hR3_eq
                  | some p3 =>
                      rcases p3 with ⟨b5, a64⟩
                      have hR3' := hR3
                      dsimp only [extOp] at hR3'
                      simp only [hR3', Option.some.injEq] at hR3_eq
                      subst hR3_eq
                      rcases pureState_readReg (pureState_nil (arm64V4Arch.symAddr envCtx) ab cfg.tlsBase env) hMatch hR1
                        with ⟨pu1, hs1, hwf1, hev1, _⟩
                      rcases pureState_readReg hs1 hMatch hR2 with ⟨pu2, hs2, hwf2, hev2, hpres2⟩
                      have hN2 := hpres2 n32 hwf1
                      have hE1 := pureState_emit hs2 extOp rfl [n32] (by simp [hN2.1])
                      have hM3 := hE1.2.2.2 m32 hwf2
                      have hE2 := pureState_emit hE1.1 extOp rfl [m32] (by simp [hM3.1])
                      have hN4 := hE2.2.2.2 _ hE1.2.1
                      rcases pureState_readReg hE2.1 hMatch hR3 with ⟨pu5, hs5, hwf5, hev5, hpres5⟩
                      have hN5 := hpres5 _ hN4.1
                      have hM5 := hpres5 _ hE2.2.1
                      have hMul := pureState_emit hs5 (.bin .mul .w64) rfl
                        [(aluEmit b2 extOp [n32]).2, (aluEmit (aluEmit b2 extOp [n32]).1 extOp [m32]).2]
                        (by simp [hN5.1, hM5.1])
                      have hA6 := hMul.2.2.2 a64 hwf5
                      have hAdd := pureState_emit hMul.1 (.bin addOp .w64) rfl
                        [a64, (aluEmit b5 (.bin .mul .w64)
                          [(aluEmit b2 extOp [n32]).2, (aluEmit (aluEmit b2 extOp [n32]).1 extOp [m32]).2]).2]
                        (by simp [hA6.1, hMul.2.1])
                      rw [aluEmit_snd _ (.bin addOp .w64)]
                      rcases pureState_finishGpr_of_top (w := .W64) hAdd.1 ⟨_, by
                        simp only [List.map_cons, List.map_nil] at hA6 hMul hN5 hN4 hE1 hN2 hM5 hE2 hM3 ⊢
                        rw [hA6.2, hev5, hMul.2.2.1]
                        rw [hN5.2, hN4.2, hE1.2.2.1, hM5.2, hE2.2.2.1]
                        rw [hM3.2, hN2.2, hev1, hev2]
                        simp only [evalCorePureOp, argAt, List.getD_cons_zero, List.getD_cons_succ,
                          Val.asInt_int, evalBinOp, extOp, addOp]
                        rfl⟩ with ⟨pf, hsf, rest, hpf⟩
                      refine ⟨pf, rest, hsf, ?_⟩
                      rw [hpf]
                      simp only [AtomSep.MachineRegs.readReg32_ofState, AtomSep.MachineRegs.readReg64_ofState,
                        _root_.Arm64.CpuState.readReg32, W.bits, extOp, addOp,
                        BitVec.truncate_eq_setWidth, BitVec.setWidth_eq]
                      rfl
  | SMULH | UMULH =>
      dsimp only at hChk
      split at hChk
      · exact check_island_fallback_sound hRelIrrel hStepMk lm ctx cc pc _ st st' _ hChk
      · cases w with
        | W32 => simp at hChk
        | W64 =>
            dsimp only [mulhOp] at hChk ⊢
            refine arm64AluGprCheck_sound lm ctx cc pc _ .W64 rd st st' ops _
              (fun s =>
                let rb := AtomSep.MachineRegs.ofState s
                match mulhOp with
                | .mulhS => (((rb.readReg64 rn).signExtend 128 * (rb.readReg64 rm).signExtend 128) >>> 64).truncate 64
                | _ => (((rb.readReg64 rn).zeroExtend 128 * (rb.readReg64 rm).zeroExtend 128) >>> 64).truncate 64)
              hChk (fun _ => rfl) rfl (fun _ => rfl) ?_
            intro expOps hExp envCtx cfg ab env s hMatch
            cases hR1 : aluReadReg .w64 false rn st.locMap [] with
            | none => simp [hR1] at hExp
            | some p1 =>
                rcases p1 with ⟨b1, n⟩; simp only [hR1] at hExp
                cases hR2 : aluReadReg .w64 false rm st.locMap b1 with
                | none => simp [hR2] at hExp
                | some p2 =>
                    rcases p2 with ⟨b2, m⟩; simp only [hR2, Option.some.injEq] at hExp
                    subst hExp
                    rcases pureState_readReg (pureState_nil (arm64V4Arch.symAddr envCtx) ab cfg.tlsBase env) hMatch hR1
                      with ⟨pu1, hs1, hwf1, hev1, _⟩
                    rcases pureState_readReg hs1 hMatch hR2 with ⟨pu2, hs2, hwf2, hev2, hpres2⟩
                    have hN2 := hpres2 n hwf1
                    have hMulh := pureState_emit hs2 (.bin mulhOp .w64) rfl [n, m]
                      (by simp [hN2.1, hwf2])
                    rw [aluEmit_snd _ (.bin mulhOp .w64)]
                    rcases pureState_finishGpr_of_top (w := .W64) hMulh.1 ⟨_, by
                      simp only [List.map_cons, List.map_nil] at hN2 hMulh ⊢
                      rw [hN2.2, hev1, hev2]
                      simp only [evalCorePureOp, argAt, List.getD_cons_zero, List.getD_cons_succ,
                        Val.asInt_int, mulhOp]
                      rfl⟩ with ⟨pf, hsf, rest, hpf⟩
                    refine ⟨pf, rest, hsf, ?_⟩
                    rw [hpf]
                    simp only [AtomSep.MachineRegs.readReg64_ofState, W.bits, mulhOp,
                      BitVec.truncate_eq_setWidth, BitVec.setWidth_eq]
                    first
                    | exact congrArg (fun x => Val.int .w64 x :: rest) (evalBinOp_mulhS_w64 _ _)
                    | exact congrArg (fun x => Val.int .w64 x :: rest) (evalBinOp_mulhU_w64 _ _)
private theorem check_moveWide_sound {useTpidr : Bool} (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (w : RegWidth) (op : MoveWideOp) (rd : Reg) (imm16 : BitVec 16) (hw : Nat)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkArm64AluInsn lm cc (.moveWide w op rd imm16 hw) st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) (.moveWide w op rd imm16 hw) st st' ops := by
  unfold checkArm64AluInsn at hChk
  let shifted64 : BitVec 64 := (imm16.zeroExtend 64) <<< hw
  cases op with
  | MOVZ =>
      dsimp only at hChk
      refine arm64AluGprCheck_sound lm ctx cc pc _ w rd st st' ops _
        (fun _ => shifted64) hChk (fun _ => rfl) rfl (fun _ => rfl) ?_
      intro expOps hExp envCtx cfg ab env s _
      simp only [Option.some.injEq] at hExp; subst hExp
      have hC := pureState_emit (pureState_nil (arm64V4Arch.symAddr envCtx) ab cfg.tlsBase env)
        (.const (arm64RegWidthToW w) (shifted64.truncate _)) rfl [] (by simp)
      have hRefEq : (aluEmit [] (.const (arm64RegWidthToW w) (shifted64.truncate _)) []).2 =
          .pushed ((aluEmit [] (.const (arm64RegWidthToW w) (shifted64.truncate _)) []).1.length - 1) := by
        simp [aluEmit]
      rw [hRefEq]
      rcases pureState_finishGpr_of_top (w := w) hC.1 ⟨[], by simp [evalCorePureOp]; rfl⟩ with
        ⟨pf, hsf, rest, hpf⟩
      refine ⟨pf, rest, hsf, ?_⟩
      rw [hpf]
      cases w <;> simp [arm64RegWidthToW, W.bits, shifted64]
  | MOVN =>
      dsimp only at hChk
      refine arm64AluGprCheck_sound lm ctx cc pc _ w rd st st' ops _
        (fun _ => ~~~shifted64) hChk (fun _ => rfl) rfl (fun _ => rfl) ?_
      intro expOps hExp envCtx cfg ab env s _
      simp only [Option.some.injEq] at hExp; subst hExp
      have hC := pureState_emit (pureState_nil (arm64V4Arch.symAddr envCtx) ab cfg.tlsBase env)
        (.const (arm64RegWidthToW w) ((~~~shifted64).truncate _)) rfl [] (by simp)
      have hRefEq : (aluEmit [] (.const (arm64RegWidthToW w) ((~~~shifted64).truncate _)) []).2 =
          .pushed ((aluEmit [] (.const (arm64RegWidthToW w) ((~~~shifted64).truncate _)) []).1.length - 1) := by
        simp [aluEmit]
      rw [hRefEq]
      rcases pureState_finishGpr_of_top (w := w) hC.1 ⟨[], by simp [evalCorePureOp]; rfl⟩ with
        ⟨pf, hsf, rest, hpf⟩
      refine ⟨pf, rest, hsf, ?_⟩
      rw [hpf]
      cases w <;> simp [arm64RegWidthToW, W.bits, shifted64]
  | MOVK =>
      dsimp only at hChk
      refine arm64AluGprCheck_sound lm ctx cc pc _ w rd st st' ops _
        (fun s => (((AtomSep.MachineRegs.ofState s).readReg w rd) &&& ~~~(0xffff#64 <<< hw)) ||| shifted64)
        hChk (fun _ => rfl) rfl (fun _ => rfl) ?_
      intro expOps hExp envCtx cfg ab env s hMatch
      split at hExp
      · rename_i hBoundDec
        have hBound : hw + 16 ≤ (arm64RegWidthToW w).bits := by simpa using hBoundDec
        cases hR : aluReadReg (arm64RegWidthToW w) false rd st.locMap [] with
        | none => simp [hR] at hExp
        | some p =>
            rcases p with ⟨b0, base⟩
            simp only [hR, Option.some.injEq] at hExp
            subst hExp
            rcases pureState_readReg (pureState_nil (arm64V4Arch.symAddr envCtx) ab cfg.tlsBase env) hMatch hR
              with ⟨p0, hs0, hwf0, hev0, _⟩
            have hC := pureState_emit hs0 (.const (arm64RegWidthToW w) (imm16.zeroExtend _)) rfl [] (by simp)
            have hB := hC.2.2.2 base hwf0
            have hIns := pureState_emit hC.1 (.insertBits (arm64RegWidthToW w) hw 16) rfl
              [base, (aluEmit b0 (.const (arm64RegWidthToW w) (imm16.zeroExtend _)) []).2]
              (by simp [hB.1, hC.2.1])
            rw [aluEmit_snd _ (.insertBits (arm64RegWidthToW w) hw 16)]
            rcases pureState_finishGpr_of_top (w := w) hIns.1 ⟨_, by
              simp only [List.map_cons, List.map_nil] at hB hC ⊢
              rw [hB.2, hev0, hC.2.2.1]
              simp only [evalCorePureOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt_int]
              rfl⟩ with
              ⟨pf, hsf, rest, hpf⟩
            refine ⟨pf, rest, hsf, ?_⟩
            rw [hpf]
            have hEq := movk_eq_bvInsertBits w (s.readReg64 rd) imm16 hw hBound
            cases w <;> (
              simp only [AtomSep.MachineRegs.readReg_ofState, _root_.Arm64.CpuState.readReg,
                _root_.Arm64.CpuState.readReg32, shifted64, arm64RegWidthToW, W.bits,
                BitVec.truncate_eq_setWidth,
                BitVec.setWidth_eq] at hEq ⊢
              rw [hEq])
      · cases hExp

private theorem bv_bfm_ge_w32 (d s : BitVec 64) (r sf : Nat) (hs : sf < 32) (hge : sf ≥ r) :
    (bvInsertBits 0 (sf - r + 1) (d.truncate 32) ((s.truncate 32) >>> r)).zeroExtend 64 =
      ((((d.truncate 32).zeroExtend 64 &&&
          ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 (sf - r + 1) - 1)) |||
        ((s.truncate 32).zeroExtend 64 >>> r &&&
          BitVec.ofNat 64 (Nat.shiftLeft 1 (sf - r + 1) - 1))).truncate 32).zeroExtend 64 := by
  have hsh : Nat.shiftLeft 1 (sf - r + 1) = 2 ^ (sf - r + 1) := by simp [Nat.shiftLeft_eq]
  rw [hsh]
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [bvInsertBits, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one, Nat.sub_zero]
  by_cases hi32 : i < 32
  · have hi64 : i < 64 := by omega
    by_cases hri : r + i < 32
    · have hri64 : r + i < 64 := by omega
      simp [hi32, hi64, hri, hri64]
    · have hlt : ¬ (i < sf - r + 1) := by omega
      simp [hi32, hi64, hlt]
  · simp [hi32]

private theorem bv_bfm_lt_w32 (d s : BitVec 64) (r sf : Nat) :
    (bvInsertBits (32 - r) (sf + 1) (d.truncate 32) (s.truncate 32)).zeroExtend 64 =
      ((((d.truncate 32).zeroExtend 64 &&&
          ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 (sf + 1) - 1) <<< (32 - r))) |||
        (((s.truncate 32).zeroExtend 64 &&&
          BitVec.ofNat 64 (Nat.shiftLeft 1 (sf + 1) - 1)) <<< (32 - r))).truncate 32).zeroExtend 64 := by
  have hsh : Nat.shiftLeft 1 (sf + 1) = 2 ^ (sf + 1) := by simp [Nat.shiftLeft_eq]
  rw [hsh]
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [bvInsertBits, BitVec.truncate_eq_setWidth, BitVec.getLsbD_setWidth,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ofNat, Nat.testBit_two_pow_sub_one]
  by_cases hi32 : i < 32
  · have hi64 : i < 64 := by omega
    by_cases hlt : i < 32 - r
    · simp [hi32, hi64, hlt]
    · have hsub32 : i - (32 - r) < 32 := by omega
      have hsub64 : i - (32 - r) < 64 := by omega
      simp [hi32, hi64, hlt, hsub32, hsub64]
  · simp [hi32]

private theorem bv_bfm_ge_w64 (d s : BitVec 64) (r sf : Nat) :
    bvInsertBits 0 (sf - r + 1) d (s >>> r) =
      (d &&& ~~~BitVec.ofNat 64 (Nat.shiftLeft 1 (sf - r + 1) - 1)) |||
        (s >>> r &&& BitVec.ofNat 64 (Nat.shiftLeft 1 (sf - r + 1) - 1)) := by
  have hsh : Nat.shiftLeft 1 (sf - r + 1) = 2 ^ (sf - r + 1) := by simp [Nat.shiftLeft_eq]
  rw [hsh]; simp [bvInsertBits]

private theorem bv_bfm_lt_w64 (d s : BitVec 64) (r sf : Nat) :
    bvInsertBits (64 - r) (sf + 1) d s =
      (d &&& ~~~(BitVec.ofNat 64 (Nat.shiftLeft 1 (sf + 1) - 1) <<< (64 - r))) |||
        ((s &&& BitVec.ofNat 64 (Nat.shiftLeft 1 (sf + 1) - 1)) <<< (64 - r)) := by
  have hsh : Nat.shiftLeft 1 (sf + 1) = 2 ^ (sf + 1) := by simp [Nat.shiftLeft_eq]
  rw [hsh]; simp [bvInsertBits]

private theorem aluBfmOps_eval {sym : SymId → BitVec 64} {ab : AllocaId → BitVec 64}
    {tls : BitVec 64} {env : List Val} {s : _root_.Arm64.State} {locMap : LocMap Arm64Loc}
    {w : RegWidth} {rd rn : Reg} {immr imms : Nat} {expOps : List Op}
    (hMatch : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq Arm64Loc.readLoc locMap env s)
    (hBf : aluBfmOps w rd rn immr imms locMap = some expOps) :
    ∃ pushed rest,
      PureState sym ab tls env expOps pushed ∧
      pushed = .int .w64
        (truncToRegWidth w (AsmCore.evalBitfield w .BFM (s.readReg w rd) (s.readReg w rn) immr imms)) :: rest := by
  unfold aluBfmOps at hBf
  let iw := arm64RegWidthToW w
  let N := iw.bits
  let r := immr % N
  let sf := imms % N
  have hrLt : r < N := Nat.mod_lt _ (W.bits_pos iw)
  have hsLt : sf < N := Nat.mod_lt _ (W.bits_pos iw)
  have hModR : (BitVec.ofNat iw.bits r).toNat % iw.bits = r := by
    rw [ofNat_toNat_mod_bits (by cases w <;> simp [iw, arm64RegWidthToW]), Nat.mod_eq_of_lt hrLt]
  cases hRd : aluReadReg iw false rd locMap [] with
  | none =>
      have hRd' : aluReadReg (arm64RegWidthToW w) false rd locMap [] = none := hRd
      simp [hRd'] at hBf
  | some p0 =>
      rcases p0 with ⟨b0, dst⟩
      have hRd' : aluReadReg (arm64RegWidthToW w) false rd locMap [] = some (b0, dst) := hRd
      simp only [hRd'] at hBf
      rcases pureState_readReg (pureState_nil sym ab tls env) hMatch hRd with ⟨pv0, hs0, hwf0, hev0, _⟩
      cases hRn : aluReadReg iw false rn locMap b0 with
      | none =>
          have hRn' : aluReadReg (arm64RegWidthToW w) false rn locMap b0 = none := hRn
          simp [hRn'] at hBf
      | some p1 =>
          rcases p1 with ⟨b1, src⟩
          have hRn' : aluReadReg (arm64RegWidthToW w) false rn locMap b0 = some (b1, src) := hRn
          simp only [hRn'] at hBf
          rcases pureState_readReg hs0 hMatch hRn with ⟨pv1, hs1, hwf1, hev1, hpres0⟩
          have hDst1 := hpres0 dst hwf0
          have hFinish : ∀ {b' : List Op} {p' : List Val} {res : BitVec iw.bits}
              (hs' : PureState sym ab tls env b' p')
              (hTop : ∃ rest, p' = .int iw res :: rest)
              (hEqVal : res.zeroExtend 64 =
                truncToRegWidth w (AsmCore.evalBitfield w .BFM (s.readReg w rd) (s.readReg w rn) immr imms)),
              ∃ pushed rest, PureState sym ab tls env (aluFinishGpr w b' (.pushed (b'.length - 1))) pushed ∧
                pushed = .int .w64
                  (truncToRegWidth w (AsmCore.evalBitfield w .BFM (s.readReg w rd) (s.readReg w rn) immr imms)) :: rest := by
            intro b' p' res hs' hTop hEqVal
            rcases pureState_finishGpr_of_top (w := w) hs' hTop with ⟨pf, hsf, rest, hpf⟩
            exact ⟨pf, rest, hsf, hpf.trans (congrArg (· :: rest) (congrArg (Val.int .w64 : BitVec 64 → Val) hEqVal))⟩
          have hBU : (BitfieldOp.BFM == BitfieldOp.UBFM) = false := rfl
          have hBS : (BitfieldOp.BFM == BitfieldOp.SBFM) = false := rfl
          have h32 : ∀ y : BitVec 32, (y.setWidth 64).setWidth 32 = y := fun y =>
            BitVec.setWidth_setWidth_of_le y (by omega)
          by_cases hge : sf ≥ r
          · have hge' : imms % (arm64RegWidthToW w).bits ≥ immr % (arm64RegWidthToW w).bits := hge
            simp only [hge', ↓reduceIte] at hBf
            by_cases hr0 : (r == 0) = true
            · have hr0' : (immr % (arm64RegWidthToW w).bits == 0) = true := hr0
              have hrEq : r = 0 := beq_iff_eq.mp hr0
              simp only [hr0', ↓reduceIte] at hBf
              cases hBf
              have hIns := pureState_emit hs1 (.insertBits iw 0 (sf - r + 1)) rfl [dst, src]
                (by simp [hDst1.1, hwf1])
              rw [aluEmit_snd _ (.insertBits iw 0 (sf - r + 1))]
              refine hFinish hIns.1 ⟨_, by
                simp only [List.map_cons, List.map_nil]
                rw [hDst1.2, hev0, hev1]
                simp only [evalCorePureOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt_int]
                rfl⟩ ?_
              cases w <;> simp only [truncToRegWidth, AsmCore.evalBitfield, _root_.Arm64.CpuState.readReg,
                _root_.Arm64.CpuState.readReg32, iw, N, r, sf, arm64RegWidthToW, W.bits,
                hBU, hBS, Bool.false_and] at hrLt hsLt hge hrEq ⊢
              · simp only [Bool.false_eq_true, ↓reduceIte, hrEq, Nat.zero_le, BitVec.ushiftRight_zero,
                  BitVec.truncate_eq_setWidth, h32]
                simpa only [hrEq, BitVec.ushiftRight_zero, BitVec.truncate_eq_setWidth] using
                  bv_bfm_ge_w32 (s.readReg64 rd) (s.readReg64 rn) (immr % 32) (imms % 32) hsLt hge
              · simp only [Bool.false_eq_true, ↓reduceIte, hrEq, Nat.zero_le, BitVec.ushiftRight_zero,
                  BitVec.truncate_eq_setWidth, BitVec.setWidth_eq]
                simpa only [hrEq, BitVec.ushiftRight_zero] using
                  bv_bfm_ge_w64 (s.readReg64 rd) (s.readReg64 rn) (immr % 64) (imms % 64)
            · have hr0' : (immr % (arm64RegWidthToW w).bits == 0) = false := by
                cases h : (immr % (arm64RegWidthToW w).bits == 0)
                · rfl
                · exact False.elim (hr0 h)
              simp only [hr0', Bool.false_eq_true, ↓reduceIte] at hBf
              cases hBf
              have hC := pureState_emit hs1 (.const iw (BitVec.ofNat iw.bits r)) rfl [] (by simp)
              have hDstC := hC.2.2.2 dst hDst1.1
              have hSrcC := hC.2.2.2 src hwf1
              have hSh := pureState_emit hC.1 (.bin .lshr iw) rfl
                [src, (aluEmit b1 (.const iw (BitVec.ofNat iw.bits r)) []).2] (by simp [hSrcC.1, hC.2.1])
              have hDstSh := hSh.2.2.2 dst hDstC.1
              have hIns := pureState_emit hSh.1 (.insertBits iw 0 (sf - r + 1)) rfl
                [dst, (aluEmit (aluEmit b1 (.const iw (BitVec.ofNat iw.bits r)) []).1 (.bin .lshr iw)
                  [src, (aluEmit b1 (.const iw (BitVec.ofNat iw.bits r)) []).2]).2]
                (by simp [hDstSh.1, hSh.2.1])
              rw [aluEmit_snd _ (.insertBits iw 0 (sf - r + 1))]
              refine hFinish hIns.1 ⟨_, by
                simp only [List.map_cons, List.map_nil] at hDstC hSrcC hDstSh hSh hC ⊢
                rw [hDstSh.2, hDstC.2, hDst1.2, hev0, hSh.2.2.1, hSrcC.2, hev1, hC.2.2.1]
                simp only [evalCorePureOp, argAt, List.getD_cons_zero, List.getD_cons_succ,
                  Val.asInt_int, evalBinOp, hModR]
                rfl⟩ ?_
              cases w <;> simp only [truncToRegWidth, AsmCore.evalBitfield, _root_.Arm64.CpuState.readReg,
                _root_.Arm64.CpuState.readReg32, iw, N, r, sf, arm64RegWidthToW, W.bits,
                hBU, hBS, Bool.false_and] at hrLt hsLt hge ⊢
              · simp only [Bool.false_eq_true, ↓reduceIte, hge,
                  BitVec.truncate_eq_setWidth, h32]
                have hGoal := bv_bfm_ge_w32 (s.readReg64 rd) (s.readReg64 rn) (immr % 32) (imms % 32) hsLt hge
                simp only [BitVec.truncate_eq_setWidth] at hGoal
                exact Eq.trans rfl hGoal
              · simp only [Bool.false_eq_true, ↓reduceIte, hge,
                  BitVec.truncate_eq_setWidth, BitVec.setWidth_eq]
                exact bv_bfm_ge_w64 (s.readReg64 rd) (s.readReg64 rn) (immr % 64) (imms % 64)
          · have hge' : ¬ (imms % (arm64RegWidthToW w).bits ≥ immr % (arm64RegWidthToW w).bits) := hge
            simp only [hge', ↓reduceIte] at hBf
            cases hBf
            have hIns := pureState_emit hs1 (.insertBits iw (N - r) (sf + 1)) rfl [dst, src]
              (by simp [hDst1.1, hwf1])
            rw [aluEmit_snd _ (.insertBits iw (N - r) (sf + 1))]
            refine hFinish hIns.1 ⟨_, by
              simp only [List.map_cons, List.map_nil]
              rw [hDst1.2, hev0, hev1]
              simp only [evalCorePureOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt_int]
              rfl⟩ ?_
            cases w <;> simp only [truncToRegWidth, AsmCore.evalBitfield, _root_.Arm64.CpuState.readReg,
              _root_.Arm64.CpuState.readReg32, iw, N, r, sf, arm64RegWidthToW, W.bits,
              hBU, hBS, Bool.false_and] at hrLt hsLt hge ⊢
            · simp only [Bool.false_eq_true, ↓reduceIte, hge,
                BitVec.truncate_eq_setWidth, h32]
              simpa only [BitVec.truncate_eq_setWidth] using
                bv_bfm_lt_w32 (s.readReg64 rd) (s.readReg64 rn) (immr % 32) (imms % 32)
            · simp only [Bool.false_eq_true, ↓reduceIte, hge,
                BitVec.truncate_eq_setWidth, BitVec.setWidth_eq]
              exact bv_bfm_lt_w64 (s.readReg64 rd) (s.readReg64 rn) (immr % 64) (imms % 64)

private theorem check_bitfield_sound {useTpidr : Bool} (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (w : RegWidth) (op : BitfieldOp) (rd rn : Reg) (immr imms : Nat)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkArm64AluInsn lm cc (.bitfield w op rd rn immr imms) st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) (.bitfield w op rd rn immr imms) st st' ops := by
  unfold checkArm64AluInsn at hChk
  refine arm64AluGprCheck_sound lm ctx cc pc _ w rd st st' ops _
    (fun s => AsmCore.evalBitfield w op ((AtomSep.MachineRegs.ofState s).readReg w rd)
      ((AtomSep.MachineRegs.ofState s).readReg w rn) immr imms)
    hChk (fun _ => rfl) rfl (fun _ => rfl) ?_
  intro expOps hExp envCtx cfg ab env s hMatch
  cases op with
  | BFM =>
      rcases aluBfmOps_eval (sym := arm64V4Arch.symAddr envCtx) (ab := ab) (tls := cfg.tlsBase) hMatch hExp with
        ⟨pf, rest, hsf, hpf⟩
      refine ⟨pf, rest, hsf, ?_⟩
      rw [hpf, AtomSep.MachineRegs.readReg_ofState, AtomSep.MachineRegs.readReg_ofState]
      cases w <;> rfl
  | UBFM =>
      have hBf := aluBitfieldOps_eval (sym := arm64V4Arch.symAddr envCtx) (ab := ab) (tls := cfg.tlsBase) hMatch hExp
      rcases hBf with ⟨pf, rest, hsf, hpf⟩
      refine ⟨pf, rest, hsf, ?_⟩
      rw [hpf]
      have hIndep : ∀ d1 d2,
          AsmCore.evalBitfield w .UBFM d1 (s.readReg w rn) immr imms =
          AsmCore.evalBitfield w .UBFM d2 (s.readReg w rn) immr imms := by
        intro d1 d2
        simp only [AsmCore.evalBitfield]
        repeat (first | rfl | split)
      rw [AtomSep.MachineRegs.readReg_ofState, AtomSep.MachineRegs.readReg_ofState,
        hIndep (s.readReg w rd) (s.readReg w .xzr)]
      cases w <;> rfl
  | SBFM =>
      have hBf := aluBitfieldOps_eval (sym := arm64V4Arch.symAddr envCtx) (ab := ab) (tls := cfg.tlsBase) hMatch hExp
      rcases hBf with ⟨pf, rest, hsf, hpf⟩
      refine ⟨pf, rest, hsf, ?_⟩
      rw [hpf]
      have hIndep : ∀ d1 d2,
          AsmCore.evalBitfield w .SBFM d1 (s.readReg w rn) immr imms =
          AsmCore.evalBitfield w .SBFM d2 (s.readReg w rn) immr imms := by
        intro d1 d2
        simp only [AsmCore.evalBitfield]
        repeat (first | rfl | split)
      rw [AtomSep.MachineRegs.readReg_ofState, AtomSep.MachineRegs.readReg_ofState,
        hIndep (s.readReg w rd) (s.readReg w .xzr)]
      cases w <;> rfl

private theorem reg_eq_of_beq {r1 r2 : Reg} (h : (r1 == r2) = true) : r1 = r2 := by
  cases r1 <;> cases r2
  · congr 1; exact eq_of_beq h
  all_goals first | rfl | cases h

private theorem check_extr_sound {useTpidr : Bool} (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (w : RegWidth) (rd rn rm : Reg) (lsb : Nat)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkArm64AluInsn lm cc (.extr w rd rn rm lsb) st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) (.extr w rd rn rm lsb) st st' ops := by
  unfold checkArm64AluInsn at hChk
  refine arm64AluGprCheck_sound lm ctx cc pc _ w rd st st' ops _
    (fun s =>
      let rb := AtomSep.MachineRegs.ofState s
      match w with
      | .W32 => ((rb.readReg32 rn ++ rb.readReg32 rm) >>> (lsb % 32)).truncate 32 |>.zeroExtend 64
      | .W64 => ((rb.readReg64 rn ++ rb.readReg64 rm) >>> (lsb % 64)).truncate 64)
    hChk (fun _ => by cases w <;> rfl) rfl (fun _ => rfl) ?_
  intro expOps hExp envCtx cfg ab env s hMatch
  unfold aluExtrOps at hExp
  dsimp only at hExp
  let iw := arm64RegWidthToW w
  let N := iw.bits
  let k := lsb % N
  have hkLt : k < N := Nat.mod_lt _ (W.bits_pos iw)
  have hModK : (BitVec.ofNat iw.bits k).toNat % iw.bits = k := by
    rw [ofNat_toNat_mod_bits (by cases w <;> simp [iw, arm64RegWidthToW]), Nat.mod_eq_of_lt hkLt]
  have hExtr := extr_eq_ror_or_shift (W.bits_pos iw)
    ((s.readReg64 rn).truncate iw.bits) ((s.readReg64 rm).truncate iw.bits) k hkLt
  by_cases hk0 : (k == 0) = true
  · have hk0' : (lsb % (arm64RegWidthToW w).bits == 0) = true := hk0
    simp only [hk0', ↓reduceIte] at hExp
    have hkz : k = 0 := by simpa using hk0
    cases hR : aluReadReg iw false rm st.locMap [] with
    | none =>
        have hR' : aluReadReg (arm64RegWidthToW w) false rm st.locMap [] = none := hR
        simp [hR'] at hExp
    | some p =>
        rcases p with ⟨b0, m⟩
        have hR' : aluReadReg (arm64RegWidthToW w) false rm st.locMap [] = some (b0, m) := hR
        simp only [hR', Option.some.injEq] at hExp; subst hExp
        rcases pureState_readReg (pureState_nil (arm64V4Arch.symAddr envCtx) ab cfg.tlsBase env) hMatch hR
          with ⟨p0, hs0, hwf0, hev0, _⟩
        have hC := pureState_emit hs0 (.const iw (BitVec.ofNat iw.bits 0)) rfl [] (by simp)
        have hM := hC.2.2.2 m hwf0
        have hRot := pureState_emit hC.1 (.bin .ror iw) rfl
          [m, (aluEmit b0 (.const iw (BitVec.ofNat iw.bits 0)) []).2] (by simp [hM.1, hC.2.1])
        rw [aluEmit_snd _ (.bin .ror iw)]
        rcases pureState_finishGpr_of_top (w := w) hRot.1 ⟨_, by
          simp only [List.map_cons, List.map_nil] at hM hC ⊢
          rw [hM.2, hev0, hC.2.2.1]
          simp only [evalCorePureOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt_int, evalBinOp]
          rfl⟩ with
          ⟨pf, hsf, rest, hpf⟩
        refine ⟨pf, rest, hsf, ?_⟩
        rw [hpf]
        simp only [hkz, ↓reduceIte] at hExtr
        have hkz' : lsb % (arm64RegWidthToW w).bits = 0 := hkz
        cases w <;> (
          simp only [iw, arm64RegWidthToW, W.bits,
            AtomSep.MachineRegs.readReg32_ofState, AtomSep.MachineRegs.readReg64_ofState,
            _root_.Arm64.CpuState.readReg32, BitVec.truncate_eq_setWidth,
            BitVec.setWidth_setWidth_of_le (h := (by decide : 32 ≤ 64)), BitVec.setWidth_eq,
            BitVec.toNat_ofNat, Nat.zero_mod] at hExtr hkz' ⊢
          rw [← hExtr, hkz']; rfl)
  · have hk0' : ¬((lsb % (arm64RegWidthToW w).bits == 0) = true) := hk0
    simp only [hk0', Bool.false_eq_true, ↓reduceIte] at hExp
    by_cases hEqReg : (rn == rm) = true
    · simp only [hEqReg, ↓reduceIte] at hExp
      have hReq : rn = rm := reg_eq_of_beq hEqReg
      subst hReq
      cases hR : aluReadReg iw false rn st.locMap [] with
      | none =>
          have hR' : aluReadReg (arm64RegWidthToW w) false rn st.locMap [] = none := hR
          simp [hR'] at hExp
      | some p =>
          rcases p with ⟨b0, n⟩
          have hR' : aluReadReg (arm64RegWidthToW w) false rn st.locMap [] = some (b0, n) := hR
          simp only [hR', Option.some.injEq] at hExp; subst hExp
          rcases pureState_readReg (pureState_nil (arm64V4Arch.symAddr envCtx) ab cfg.tlsBase env) hMatch hR
            with ⟨p0, hs0, hwf0, hev0, _⟩
          have hC := pureState_emit hs0 (.const iw (BitVec.ofNat iw.bits k)) rfl [] (by simp)
          have hN := hC.2.2.2 n hwf0
          have hRot := pureState_emit hC.1 (.bin .ror iw) rfl
            [n, (aluEmit b0 (.const iw (BitVec.ofNat iw.bits k)) []).2] (by simp [hN.1, hC.2.1])
          rw [aluEmit_snd _ (.bin .ror iw)]
          rcases pureState_finishGpr_of_top (w := w) hRot.1 ⟨_, by
            simp only [List.map_cons, List.map_nil] at hN hC ⊢
            rw [hN.2, hev0, hC.2.2.1]
            simp only [evalCorePureOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt_int, evalBinOp, hModK]
            rfl⟩ with
            ⟨pf, hsf, rest, hpf⟩
          refine ⟨pf, rest, hsf, ?_⟩
          rw [hpf]
          have hknz : k ≠ 0 := by simpa using hk0
          simp only [hknz, ↓reduceIte] at hExtr
          cases w <;> (
            simp only [iw, N, k, arm64RegWidthToW, W.bits,
              AtomSep.MachineRegs.readReg32_ofState, AtomSep.MachineRegs.readReg64_ofState,
              _root_.Arm64.CpuState.readReg32, BitVec.truncate_eq_setWidth,
              BitVec.setWidth_setWidth_of_le (h := (by decide : 32 ≤ 64)), BitVec.setWidth_eq] at hExtr ⊢
            rw [← hExtr]; rfl)
    · simp only [hEqReg, Bool.false_eq_true, ↓reduceIte] at hExp
      have hknz : k ≠ 0 := by simpa using hk0
      have hModNK : (BitVec.ofNat iw.bits (N - k)).toNat % iw.bits = N - k := by
        have hlt : N - k < N := by omega
        rw [ofNat_toNat_mod_bits (by cases w <;> simp [iw, arm64RegWidthToW]), Nat.mod_eq_of_lt hlt]
      cases hR1 : aluReadReg iw false rn st.locMap [] with
      | none =>
          have hR1' : aluReadReg (arm64RegWidthToW w) false rn st.locMap [] = none := hR1
          simp [hR1'] at hExp
      | some p1 =>
          rcases p1 with ⟨b1, n⟩
          have hR1' : aluReadReg (arm64RegWidthToW w) false rn st.locMap [] = some (b1, n) := hR1
          simp only [hR1'] at hExp
          cases hR2 : aluReadReg iw false rm st.locMap b1 with
          | none =>
              have hR2' : aluReadReg (arm64RegWidthToW w) false rm st.locMap b1 = none := hR2
              simp [hR2'] at hExp
          | some p2 =>
              rcases p2 with ⟨b2, m⟩
              have hR2' : aluReadReg (arm64RegWidthToW w) false rm st.locMap b1 = some (b2, m) := hR2
              simp only [hR2', Option.some.injEq] at hExp; subst hExp
              rcases pureState_readReg (pureState_nil (arm64V4Arch.symAddr envCtx) ab cfg.tlsBase env) hMatch hR1
                with ⟨pu1, hs1, hwf1, hev1, _⟩
              rcases pureState_readReg hs1 hMatch hR2 with ⟨pu2, hs2, hwf2, hev2, hpres2⟩
              have hN2 := hpres2 n hwf1
              let bCK := aluEmit b2 (.const iw (BitVec.ofNat iw.bits k)) []
              have hCK := pureState_emit_val hs2 (.const iw (BitVec.ofNat iw.bits k)) rfl [] (by simp)
                (.int iw (BitVec.ofNat iw.bits k)) rfl
              have hM3 := hCK.2.2.2 m hwf2
              have hN3 := hCK.2.2.2 n hN2.1
              let bLo := aluEmit bCK.1 (.bin .lshr iw) [m, bCK.2]
              have hLo := pureState_emit_val hCK.1 (.bin .lshr iw) rfl [m, bCK.2] (by simp [bCK, hM3.1, hCK.2.1])
                (.int iw ((s.readReg64 rm).truncate iw.bits >>> k)) (by
                  simp only [bCK, List.map_cons, List.map_nil] at hM3 hCK ⊢
                  rw [hM3.2, hev2, hCK.2.2.1]
                  simp only [evalCorePureOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt_int, evalBinOp, hModK])
              have hN4 := hLo.2.2.2 n hN3.1
              let bCNK := aluEmit bLo.1 (.const iw (BitVec.ofNat iw.bits (N - k))) []
              have hCNK := pureState_emit_val hLo.1 (.const iw (BitVec.ofNat iw.bits (N - k))) rfl [] (by simp)
                (.int iw (BitVec.ofNat iw.bits (N - k))) rfl
              have hLo5 := hCNK.2.2.2 bLo.2 hLo.2.1
              have hN5 := hCNK.2.2.2 n hN4.1
              let bHi := aluEmit bCNK.1 (.bin .shl iw) [n, bCNK.2]
              have hHi := pureState_emit_val hCNK.1 (.bin .shl iw) rfl [n, bCNK.2] (by simp [bCNK, bLo, bCK, hN5.1, hCNK.2.1])
                (.int iw ((s.readReg64 rn).truncate iw.bits <<< (N - k))) (by
                  simp only [bCNK, bLo, bCK, List.map_cons, List.map_nil] at hN5 hN4 hN3 hN2 hCNK ⊢
                  rw [hN5.2, hN4.2, hN3.2, hN2.2, hev1, hCNK.2.2.1]
                  simp only [evalCorePureOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt_int, evalBinOp, hModNK])
              have hLo6 := hHi.2.2.2 bLo.2 hLo5.1
              have hOr := pureState_emit_val hHi.1 (.bin .or iw) rfl [bLo.2, bHi.2] (by simp [bHi, bCNK, bLo, bCK, hLo6.1, hHi.2.1])
                (.int iw (((s.readReg64 rm).truncate iw.bits >>> k) ||| ((s.readReg64 rn).truncate iw.bits <<< (N - k)))) (by
                  simp only [bHi, bCNK, bLo, bCK, List.map_cons, List.map_nil] at hLo6 hLo5 hLo hHi ⊢
                  rw [hLo6.2, hLo5.2, hLo.2.2.1, hHi.2.2.1]
                  simp only [evalCorePureOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt_int, evalBinOp])
              rw [aluEmit_snd _ (.bin .or iw)]
              rcases pureState_finishGpr_of_top (w := w) hOr.1 ⟨_, rfl⟩ with ⟨pf, hsf, rest, hpf⟩
              refine ⟨pf, rest, hsf, ?_⟩
              rw [hpf]
              have hExtrGen : (((s.readReg64 rn).truncate iw.bits ++ (s.readReg64 rm).truncate iw.bits) >>> k).truncate iw.bits =
                  ((s.readReg64 rm).truncate iw.bits >>> k) ||| ((s.readReg64 rn).truncate iw.bits <<< (N - k)) := by
                rw [hExtr]
                simp only [hknz, ↓reduceIte]
                by_cases hxy : (s.readReg64 rn).truncate iw.bits = (s.readReg64 rm).truncate iw.bits
                · simp only [hxy, ↓reduceIte]
                  refine bv_eq_of_getLsbD fun i hi => ?_
                  rw [BitVec.getLsbD_rotateRight]
                  simp only [BitVec.getLsbD_or, BitVec.getLsbD_ushiftRight, BitVec.getLsbD_shiftLeft,
                    hi, decide_true, Bool.true_and]
                  have hkm : k % iw.bits = k := Nat.mod_eq_of_lt hkLt
                  by_cases hlt : i + k < N
                  · simp [hkm, N, show i < iw.bits - k by omega]
                  · have hge : ((s.readReg64 rm).truncate iw.bits).getLsbD (k + i) = false :=
                      bv_getLsbD_ge _ _ (by omega)
                    simp [hkm, N, hge, show ¬(i < iw.bits - k) by omega]
                · simp only [hxy, ↓reduceIte]; rfl
              cases w <;> (
                simp only [iw, N, k, arm64RegWidthToW, W.bits,
                  AtomSep.MachineRegs.readReg32_ofState, AtomSep.MachineRegs.readReg64_ofState,
                  _root_.Arm64.CpuState.readReg32, BitVec.truncate_eq_setWidth,
                  BitVec.setWidth_setWidth_of_le (h := (by decide : 32 ≤ 64)), BitVec.setWidth_eq] at hExtrGen ⊢
                rw [← hExtrGen]; rfl)

private theorem check_dataProc1_sound {useTpidr : Bool} (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (w : RegWidth) (op : DataProc1Op) (rd rn : Reg)
    (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkArm64AluInsn lm cc (.dataProc1 w op rd rn) st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) (.dataProc1 w op rd rn) st st' ops := by
  unfold checkArm64AluInsn at hChk
  cases op with
  | CLS =>
      have hNone : aluDataProc1Ops w .CLS rn st.locMap = none := by
        unfold aluDataProc1Ops
        dsimp only
        cases aluReadReg (arm64RegWidthToW w) false rn st.locMap [] with
        | none => rfl
        | some p => rcases p with ⟨_, _⟩; rfl
      exact arm64AluGprCheck_sound lm ctx cc pc _ w rd st st' ops _
        (fun s =>
          let v := (AtomSep.MachineRegs.ofState s).readReg w rn
          match w with
          | .W32 => BitVec.ofNat 64 (AsmCore.countLeadingSigns (v.truncate 32))
          | .W64 => BitVec.ofNat 64 (AsmCore.countLeadingSigns v))
        hChk (fun _ => by cases w <;> rfl) rfl (fun _ => rfl) (fun _ h => by rw [hNone] at h; cases h)
  | RBIT =>
      refine arm64AluGprCheck_sound lm ctx cc pc _ w rd st st' ops _
        (fun s =>
          let v := (AtomSep.MachineRegs.ofState s).readReg w rn
          match w with | .W32 => (AsmCore.reverseBits (v.truncate 32)).zeroExtend 64 | .W64 => AsmCore.reverseBits v)
        hChk (fun _ => by cases w <;> rfl) rfl (fun _ => rfl) ?_
      intro expOps hExp envCtx cfg ab env s hMatch
      unfold aluDataProc1Ops at hExp
      cases hR : aluReadReg (arm64RegWidthToW w) false rn st.locMap [] with
      | none => simp [hR] at hExp
      | some p =>
          rcases p with ⟨b0, v⟩; simp only [hR, Option.some.injEq] at hExp; subst hExp
          rcases pureState_readReg (pureState_nil (arm64V4Arch.symAddr envCtx) ab cfg.tlsBase env) hMatch hR
            with ⟨p0, hs0, hwf0, hev0, _⟩
          have h1 := pureState_emit hs0 (.un .rbit (arm64RegWidthToW w)) rfl [v] (by simp [hwf0])
          rw [aluEmit_snd _ (.un .rbit (arm64RegWidthToW w))]
          rcases pureState_finishGpr_of_top (w := w) h1.1 ⟨_, by
            simp only [List.map_cons, List.map_nil]
            rw [hev0]
            simp only [evalCorePureOp, argAt, List.getD_cons_zero, Val.asInt_int, evalUnOp]
            rfl⟩ with ⟨pf, hsf, rest, hpf⟩
          refine ⟨pf, rest, hsf, ?_⟩
          rw [hpf]
          cases w <;> simp [bvRbit_eq_reverseBits, AtomSep.MachineRegs.readReg_ofState,
            _root_.Arm64.CpuState.readReg, _root_.Arm64.CpuState.readReg32, arm64RegWidthToW, W.bits,
            BitVec.truncate_eq_setWidth, 
            BitVec.setWidth_setWidth_of_le, BitVec.setWidth_eq]
  | CLZ =>
      refine arm64AluGprCheck_sound lm ctx cc pc _ w rd st st' ops _
        (fun s =>
          let v := (AtomSep.MachineRegs.ofState s).readReg w rn
          match w with
          | .W32 => BitVec.ofNat 64 (AsmCore.countLeadingZeros (v.truncate 32))
          | .W64 => BitVec.ofNat 64 (AsmCore.countLeadingZeros v))
        hChk (fun _ => by cases w <;> rfl) rfl (fun _ => rfl) ?_
      intro expOps hExp envCtx cfg ab env s hMatch
      unfold aluDataProc1Ops at hExp
      cases hR : aluReadReg (arm64RegWidthToW w) false rn st.locMap [] with
      | none => simp [hR] at hExp
      | some p =>
          rcases p with ⟨b0, v⟩; simp only [hR, Option.some.injEq] at hExp; subst hExp
          rcases pureState_readReg (pureState_nil (arm64V4Arch.symAddr envCtx) ab cfg.tlsBase env) hMatch hR
            with ⟨p0, hs0, hwf0, hev0, _⟩
          have h1 := pureState_emit hs0 (.un .clz (arm64RegWidthToW w)) rfl [v] (by simp [hwf0])
          rw [aluEmit_snd _ (.un .clz (arm64RegWidthToW w))]
          rcases pureState_finishGpr_of_top (w := w) h1.1 ⟨_, by
            simp only [List.map_cons, List.map_nil]
            rw [hev0]
            simp only [evalCorePureOp, argAt, List.getD_cons_zero, Val.asInt_int, evalUnOp]
            rfl⟩ with ⟨pf, hsf, rest, hpf⟩
          refine ⟨pf, rest, hsf, ?_⟩
          rw [hpf]
          cases w with
          | W32 =>
              simp [bvClz_eq_countLeadingZeros, AtomSep.MachineRegs.readReg_ofState,
                _root_.Arm64.CpuState.readReg, _root_.Arm64.CpuState.readReg32,
                arm64RegWidthToW, W.bits, BitVec.truncate_eq_setWidth, BitVec.setWidth_setWidth_of_le]
          | W64 =>
              simp [bvClz_eq_countLeadingZeros, AtomSep.MachineRegs.readReg_ofState,
                _root_.Arm64.CpuState.readReg, arm64RegWidthToW, W.bits,
                BitVec.truncate_eq_setWidth, BitVec.setWidth_eq]
  | REV =>
      refine arm64AluGprCheck_sound lm ctx cc pc _ w rd st st' ops _
        (fun s =>
          let v := (AtomSep.MachineRegs.ofState s).readReg w rn
          match w with | .W32 => ((AsmCore.rev32_64 v).truncate 32).zeroExtend 64 | .W64 => AsmCore.rev64 v)
        hChk (fun _ => by cases w <;> rfl) rfl (fun _ => rfl) ?_
      intro expOps hExp envCtx cfg ab env s hMatch
      unfold aluDataProc1Ops at hExp
      cases hR : aluReadReg (arm64RegWidthToW w) false rn st.locMap [] with
      | none => simp [hR] at hExp
      | some p =>
          rcases p with ⟨b0, v⟩; simp only [hR, Option.some.injEq] at hExp; subst hExp
          rcases pureState_readReg (pureState_nil (arm64V4Arch.symAddr envCtx) ab cfg.tlsBase env) hMatch hR
            with ⟨p0, hs0, hwf0, hev0, _⟩
          have h1 := pureState_emit hs0 (.un .bswap (arm64RegWidthToW w)) rfl [v] (by simp [hwf0])
          rw [aluEmit_snd _ (.un .bswap (arm64RegWidthToW w))]
          rcases pureState_finishGpr_of_top (w := w) h1.1 ⟨_, by
            simp only [List.map_cons, List.map_nil]
            rw [hev0]
            simp only [evalCorePureOp, argAt, List.getD_cons_zero, Val.asInt_int, evalUnOp]
            rfl⟩ with ⟨pf, hsf, rest, hpf⟩
          refine ⟨pf, rest, hsf, ?_⟩
          rw [hpf]
          cases w with
          | W32 =>
              simp [AtomSep.MachineRegs.readReg_ofState, _root_.Arm64.CpuState.readReg,
                _root_.Arm64.CpuState.readReg32, arm64RegWidthToW, W.bits, BitVec.truncate_eq_setWidth,
                BitVec.setWidth_setWidth_of_le]
              congr 1
              have h1 := bvBswap32_eq_rev32 (((s.readReg64 rn).truncate 32).zeroExtend 64)
              simpa [BitVec.truncate_eq_setWidth, BitVec.setWidth_setWidth_of_le] using h1
          | W64 =>
              simp [bvBswap, AsmCore.rev64, AtomSep.MachineRegs.readReg_ofState,
                _root_.Arm64.CpuState.readReg, arm64RegWidthToW, W.bits,
                BitVec.truncate_eq_setWidth, BitVec.setWidth_eq]
  | REV32 =>
      refine arm64AluGprCheck_sound lm ctx cc pc _ w rd st st' ops _
        (fun s =>
          let v := (AtomSep.MachineRegs.ofState s).readReg w rn
          match w with | .W32 => ((AsmCore.rev32_64 v).truncate 32).zeroExtend 64 | .W64 => AsmCore.rev32_64 v)
        hChk (fun _ => by cases w <;> rfl) rfl (fun _ => rfl) ?_
      intro expOps hExp envCtx cfg ab env s hMatch
      unfold aluDataProc1Ops at hExp
      cases hR : aluReadReg (arm64RegWidthToW w) false rn st.locMap [] with
      | none => simp [hR] at hExp
      | some p =>
          rcases p with ⟨b0, v⟩; simp only [hR] at hExp
          rcases pureState_readReg (pureState_nil (arm64V4Arch.symAddr envCtx) ab cfg.tlsBase env) hMatch hR
            with ⟨p0, hs0, hwf0, hev0, _⟩
          cases w with
          | W32 =>
              simp only [Option.some.injEq] at hExp; subst hExp
              have h1 := pureState_emit hs0 (.un .bswap .w32) rfl [v] (by simp [hwf0])
              rw [aluEmit_snd _ (.un .bswap .w32)]
              rcases pureState_finishGpr_of_top (w := .W32) h1.1 ⟨_, by
                simp only [List.map_cons, List.map_nil]
                rw [hev0]
                simp only [evalCorePureOp, argAt, List.getD_cons_zero, arm64RegWidthToW, Val.asInt_int, evalUnOp]
                rfl⟩ with ⟨pf, hsf, rest, hpf⟩
              refine ⟨pf, rest, hsf, ?_⟩
              rw [hpf]
              simp [AtomSep.MachineRegs.readReg_ofState, _root_.Arm64.CpuState.readReg,
                _root_.Arm64.CpuState.readReg32, arm64RegWidthToW, W.bits, BitVec.truncate_eq_setWidth,
                BitVec.setWidth_setWidth_of_le]
              congr 1
              have h1 := bvBswap32_eq_rev32 (((s.readReg64 rn).truncate 32).zeroExtend 64)
              simpa [BitVec.truncate_eq_setWidth, BitVec.setWidth_setWidth_of_le] using h1
          | W64 =>
              simp only [Option.some.injEq] at hExp; subst hExp
              let xv := s.readReg64 rn
              have hev0' : v.eval p0 env = .int .w64 xv := by
                simpa [xv, arm64RegWidthToW, W.bits, BitVec.truncate_eq_setWidth, BitVec.setWidth_eq] using hev0
              let e1 := aluEmit b0 (.trunc .w64 .w32) [v]
              have h1 := pureState_emit_val hs0 (.trunc .w64 .w32) rfl [v] (by simp [hwf0])
                (.int .w32 (xv.truncate 32)) (by simp [evalCorePureOp, argAt, hev0', Val.asInt_int, BitVec.truncate_eq_setWidth])
              have hV1 := h1.2.2.2 v hwf0
              let e2 := aluEmit e1.1 (.un .bswap .w32) [e1.2]
              have h2 := pureState_emit_val h1.1 (.un .bswap .w32) rfl [e1.2] (by simp [e1, h1.2.1])
                (.int .w32 (bvBswap .w32 (xv.truncate 32))) (by simp [e1, evalCorePureOp, argAt, h1.2.2.1, Val.asInt_int, evalUnOp])
              have hV2 := h2.2.2.2 v hV1.1
              let e3 := aluEmit e2.1 (.const .w64 32#64) []
              have h3 := pureState_emit_val h2.1 (.const .w64 32#64) rfl [] (by simp) (.int .w64 32#64) rfl
              have hV3 := h3.2.2.2 v hV2.1
              have hLo3 := h3.2.2.2 e2.2 h2.2.1
              let e4 := aluEmit e3.1 (.bin .lshr .w64) [v, e3.2]
              have h4 := pureState_emit_val h3.1 (.bin .lshr .w64) rfl [v, e3.2] (by simp [e3, e2, e1, hV3.1, h3.2.1])
                (.int .w64 (xv >>> 32)) (by
                  simp only [e3, e2, e1, List.map_cons, List.map_nil] at hV3 hV2 hV1 h3 ⊢
                  rw [hV3.2, hV2.2, hV1.2, hev0', h3.2.2.1]
                  simp only [evalCorePureOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt_int, evalBinOp]
                  rfl)
              have hLo4 := h4.2.2.2 e2.2 hLo3.1
              let e5 := aluEmit e4.1 (.trunc .w64 .w32) [e4.2]
              have h5 := pureState_emit_val h4.1 (.trunc .w64 .w32) rfl [e4.2] (by simp [e4, e3, e2, e1, h4.2.1])
                (.int .w32 ((xv >>> 32).truncate 32)) (by
                  simp [e4, e3, e2, e1, evalCorePureOp, argAt, h4.2.2.1, Val.asInt_int, BitVec.truncate_eq_setWidth])
              have hLo5 := h5.2.2.2 e2.2 hLo4.1
              let e6 := aluEmit e5.1 (.un .bswap .w32) [e5.2]
              have h6 := pureState_emit_val h5.1 (.un .bswap .w32) rfl [e5.2] (by simp [e5, e4, e3, e2, e1, h5.2.1])
                (.int .w32 (bvBswap .w32 ((xv >>> 32).truncate 32))) (by
                  simp [e5, e4, e3, e2, e1, evalCorePureOp, argAt, h5.2.2.1, Val.asInt_int, evalUnOp])
              have hLo6 := h6.2.2.2 e2.2 hLo5.1
              let e7 := aluEmit e6.1 (.zext .w32 .w64) [e2.2]
              have h7 := pureState_emit_val h6.1 (.zext .w32 .w64) rfl [e2.2] (by simp [hLo6.1])
                (.int .w64 ((bvBswap .w32 (xv.truncate 32)).zeroExtend 64)) (by
                  simp only [e5, e4, e3, e2, e1, List.map_cons, List.map_nil] at hLo6 hLo5 hLo4 hLo3 h2 ⊢
                  rw [hLo6.2, hLo5.2, hLo4.2, hLo3.2, h2.2.2.1]
                  simp [evalCorePureOp, argAt, Val.asInt_int])
              have hHi7 := h7.2.2.2 e6.2 h6.2.1
              let e8 := aluEmit e7.1 (.zext .w32 .w64) [e6.2]
              have h8 := pureState_emit_val h7.1 (.zext .w32 .w64) rfl [e6.2] (by simp [hHi7.1])
                (.int .w64 ((bvBswap .w32 ((xv >>> 32).truncate 32)).zeroExtend 64)) (by
                  simp only [e6, e5, e4, e3, e2, e1, List.map_cons, List.map_nil] at hHi7 h6 ⊢
                  rw [hHi7.2, h6.2.2.1]
                  simp [evalCorePureOp, argAt, Val.asInt_int])
              have hLoE8 := h8.2.2.2 e7.2 h7.2.1
              have h9 := pureState_emit_val h8.1 (.insertBits .w64 32 32) rfl [e7.2, e8.2]
                (by simp [e8, e7, e6, e5, e4, e3, e2, e1, hLoE8.1, h8.2.1])
                (.int .w64 (AsmCore.rev32_64 xv)) (by
                  simp only [e8, e7, e6, e5, e4, e3, e2, e1, List.map_cons, List.map_nil] at hLoE8 h7 h8 ⊢
                  rw [hLoE8.2, h7.2.2.1, h8.2.2.1]
                  simp only [evalCorePureOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt_int]
                  exact congrArg (Val.int .w64) (rev32_64_eq_insertBits xv))
              rw [aluEmit_snd _ (.insertBits .w64 32 32)]
              rcases pureState_finishGpr_of_top (w := .W64) h9.1 ⟨_, rfl⟩ with ⟨pf, hsf, rest, hpf⟩
              refine ⟨pf, rest, hsf, ?_⟩
              rw [hpf]
              simp only [xv, AtomSep.MachineRegs.readReg_ofState, _root_.Arm64.CpuState.readReg]
              rfl
  | REV16 =>
      refine arm64AluGprCheck_sound lm ctx cc pc _ w rd st st' ops _
        (fun s =>
          let v := (AtomSep.MachineRegs.ofState s).readReg w rn
          match w with | .W32 => ((AsmCore.rev16_64 v).truncate 32).zeroExtend 64 | .W64 => AsmCore.rev16_64 v)
        hChk (fun _ => by cases w <;> rfl) rfl (fun _ => rfl) ?_
      intro expOps hExp envCtx cfg ab env s hMatch
      unfold aluDataProc1Ops at hExp
      cases hR : aluReadReg (arm64RegWidthToW w) false rn st.locMap [] with
      | none => simp [hR] at hExp
      | some p =>
          rcases p with ⟨b0, v⟩; simp only [hR, Option.some.injEq] at hExp; subst hExp
          rcases pureState_readReg (pureState_nil (arm64V4Arch.symAddr envCtx) ab cfg.tlsBase env) hMatch hR
            with ⟨p0, hs0, hwf0, hev0, _⟩
          let iw := arm64RegWidthToW w
          let maskVal : BitVec iw.bits := BitVec.ofNat iw.bits 0x00ff00ff00ff00ff
          let xv : BitVec iw.bits := (s.readReg64 rn).truncate iw.bits
          have hev0' : v.eval p0 env = .int iw xv := hev0
          have hMod8 : (BitVec.ofNat iw.bits 8).toNat % iw.bits = 8 := by
            cases w <;> decide
          let e1 := aluEmit b0 (.const iw maskVal) []
          have h1 := pureState_emit_val hs0 (.const iw maskVal) rfl [] (by simp) (.int iw maskVal) rfl
          have hV1 := h1.2.2.2 v hwf0
          let e2 := aluEmit e1.1 (.const iw (BitVec.ofNat iw.bits 8)) []
          have h2 := pureState_emit_val h1.1 (.const iw (BitVec.ofNat iw.bits 8)) rfl [] (by simp)
            (.int iw (BitVec.ofNat iw.bits 8)) rfl
          have hV2 := h2.2.2.2 v hV1.1
          have hM2 := h2.2.2.2 e1.2 h1.2.1
          let e3 := aluEmit e2.1 (.bin .and iw) [v, e1.2]
          have h3 := pureState_emit_val h2.1 (.bin .and iw) rfl [v, e1.2] (by simp [hV2.1, hM2.1])
            (.int iw (xv &&& maskVal)) (by
              simp only [e1, List.map_cons, List.map_nil] at hV2 hV1 hM2 h1 ⊢
              rw [hV2.2, hV1.2, hev0', hM2.2, h1.2.2.1]
              simp only [evalCorePureOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt_int, evalBinOp])
          have hV3 := h3.2.2.2 v hV2.1
          have hM3 := h3.2.2.2 e1.2 hM2.1
          have hE3 := h3.2.2.2 e2.2 h2.2.1
          let e4 := aluEmit e3.1 (.bin .shl iw) [e3.2, e2.2]
          have h4 := pureState_emit_val h3.1 (.bin .shl iw) rfl [e3.2, e2.2] (by simp [e3, e2, e1, h3.2.1, hE3.1])
            (.int iw ((xv &&& maskVal) <<< 8)) (by
              simp only [e3, e2, e1, List.map_cons, List.map_nil] at h3 hE3 h2 ⊢
              rw [h3.2.2.1, hE3.2, h2.2.2.1]
              simp only [evalCorePureOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt_int, evalBinOp, hMod8])
          have hV4 := h4.2.2.2 v hV3.1
          have hM4 := h4.2.2.2 e1.2 hM3.1
          have hE4 := h4.2.2.2 e2.2 hE3.1
          let e5 := aluEmit e4.1 (.bin .lshr iw) [v, e2.2]
          have h5 := pureState_emit_val h4.1 (.bin .lshr iw) rfl [v, e2.2] (by simp [hV4.1, hE4.1])
            (.int iw (xv >>> 8)) (by
              simp only [e3, e2, e1, List.map_cons, List.map_nil] at hV4 hV3 hV2 hV1 hE4 hE3 h2 ⊢
              rw [hV4.2, hV3.2, hV2.2, hV1.2, hev0', hE4.2, hE3.2, h2.2.2.1]
              simp only [evalCorePureOp, argAt, List.getD_cons_zero, List.getD_cons_succ, Val.asInt_int, evalBinOp, hMod8])
          have hM5 := h5.2.2.2 e1.2 hM4.1
          have hS5 := h5.2.2.2 e4.2 h4.2.1
          let e6 := aluEmit e5.1 (.bin .and iw) [e5.2, e1.2]
          have h6 := pureState_emit_val h5.1 (.bin .and iw) rfl [e5.2, e1.2] (by simp [e5, e4, e3, e2, e1, h5.2.1, hM5.1])
            (.int iw ((xv >>> 8) &&& maskVal)) (by
              simp only [e5, e4, e3, e2, e1, List.map_cons, List.map_nil] at h5 hM5 hM4 hM3 hM2 h1 ⊢
              rw [h5.2.2.1, hM5.2, hM4.2, hM3.2, hM2.2, h1.2.2.1]
              simp [evalCorePureOp, argAt, Val.asInt_int, evalBinOp])
          have hS6 := h6.2.2.2 e4.2 hS5.1
          have h7 := pureState_emit_val h6.1 (.bin .or iw) rfl [e4.2, e6.2] (by simp [e6, e5, e4, e3, e2, e1, hS6.1, h6.2.1])
            (.int iw (((xv &&& maskVal) <<< 8) ||| ((xv >>> 8) &&& maskVal))) (by
              simp only [e6, e5, e4, e3, e2, e1, List.map_cons, List.map_nil] at hS6 hS5 h4 h6 ⊢
              rw [hS6.2, hS5.2, h4.2.2.1, h6.2.2.1]
              simp [evalCorePureOp, argAt, Val.asInt_int, evalBinOp])
          rw [aluEmit_snd _ (.bin .or iw)]
          rcases pureState_finishGpr_of_top (w := w) h7.1 ⟨_, rfl⟩ with
            ⟨pf, hsf, rest, hpf⟩
          refine ⟨pf, rest, hsf, ?_⟩
          rw [hpf]
          cases w with
          | W32 =>
              simp only [AtomSep.MachineRegs.readReg_ofState, _root_.Arm64.CpuState.readReg,
                _root_.Arm64.CpuState.readReg32, arm64RegWidthToW, W.bits, xv, maskVal, iw,
                BitVec.truncate_eq_setWidth, 
                BitVec.setWidth_setWidth_of_le (h := (by decide : 32 ≤ 64))]
              have hRev := rev16_32_eq ((s.readReg64 rn).setWidth 32 |>.setWidth 64)
              simp only [BitVec.truncate_eq_setWidth, BitVec.setWidth_setWidth_of_le (h := (by decide : 32 ≤ 64))] at hRev
              exact congrArg (fun x => Val.int .w64 (BitVec.setWidth 64 x) :: rest) hRev
          | W64 =>
              simp only [AtomSep.MachineRegs.readReg_ofState, _root_.Arm64.CpuState.readReg,
                arm64RegWidthToW, W.bits, xv, maskVal, iw, zext_self .w64,
                BitVec.truncate_eq_setWidth]
              exact congrArg (fun x => Val.int .w64 x :: rest) (rev16_64_eq (s.readReg64 rn))

private theorem arm64ApplyRegs_writeVReg128_readLoc_eq (s : _root_.Arm64.State)
    (rd : VReg) (val : BitVec 128) :
    ∀ l : Arm64Loc,
      Arm64Loc.readLoc (arm64ApplyRegs ((AtomSep.MachineRegs.ofState s).writeVReg128 rd val) s) l =
        Arm64Loc.readLoc (Arm64Loc.writeLoc s (Arm64Loc.ofVReg rd) (.v128 val)) l := by
  intro l
  rw [arm64ApplyRegs_readLoc, ← AtomSep.MachineRegs.ofState_writeVReg128,
    Arm64Loc.readMachineRegs_ofState]
  have hEq : BitVec.ofNat 5 rd.toNat = rd := by simp
  simp [Arm64Loc.writeLoc, Arm64Loc.ofVReg, Val.as128, _root_.Arm64.CpuState.writeVReg128, hEq]

private theorem simdImmShift_immh0_dit (q op : Bool) (immb : BitVec 3) (opc : BitVec 5)
    (rn rd : VReg) (s : _root_.Arm64.State) :
    (_root_.Arm64.execInstPure (.simdImmShift q op 0#4 immb opc rn rd) s).dit = s.dit := by
  simp only [_root_.Arm64.execInstPure, beq_self_eq_true, ↓reduceIte]
  split
  · cases AsmCore.evalSimdModImmExt q op immb opc rn (s.readVReg128 rd) <;>
      simp [_root_.Arm64.applySimdResult, _root_.Arm64.CpuState.advancePC,
        _root_.Arm64.CpuState.writeVReg128]
  · repeat (first
      | split
      | simp [_root_.Arm64.CpuState.advancePC, _root_.Arm64.CpuState.writeVReg128]
      | (cases AsmCore.evalSimdModImmExt q op immb opc rn (s.readVReg128 rd) <;>
          simp [_root_.Arm64.applySimdResult, _root_.Arm64.CpuState.advancePC,
            _root_.Arm64.CpuState.writeVReg128]))

private theorem arm64SimdModImmConst_evalPure
    (pc : BitVec 64) (lm : LeakModel) (q op : Bool) (immb : BitVec 3) (opc : BitVec 5)
    (rn rd : VReg) (val : BitVec 128) (rb : AtomSep.MachineRegs)
    (hConst : arm64SimdModImmConst? lm q op immb opc rn = some val) :
    AtomSep.evalPureInstr? pc (.simdImmShift q op 0#4 immb opc rn rd) rb =
      some (pc + 4#64, rb.writeVReg128 rd val) := by
  unfold arm64SimdModImmConst? at hConst
  cases hLsb : opc.getLsbD 0 with
  | true => simp [hLsb] at hConst
  | false =>
      simp only [hLsb, Bool.false_eq_true, ↓reduceIte] at hConst
      change AtomSep.evalSimdImmShiftPure? pc q op 0#4 immb opc rn rd rb = _
      unfold AtomSep.evalSimdImmShiftPure?
      simp only [beq_self_eq_true, ↓reduceIte, hLsb, Bool.false_eq_true]
      split at hConst
      · rename_i h1
        simp only [h1, ↓reduceIte, Option.some.injEq] at hConst ⊢
        subst hConst; rfl
      · rename_i h1
        simp only [h1]
        split at hConst
        · rename_i h2
          simp only [h2, ↓reduceIte, Option.some.injEq] at hConst ⊢
          subst hConst; rfl
        · rename_i h2
          simp only [h2]
          split at hConst
          · rename_i h3
            simp only [h3, ↓reduceIte, Option.some.injEq] at hConst ⊢
            subst hConst; rfl
          · rename_i h3
            simp only [h3]
            split at hConst
            · rename_i h4
              simp only [h4, ↓reduceIte, Option.some.injEq] at hConst ⊢
              subst hConst; rfl
            · rename_i h4
              simp only [h4]
              unfold AtomSep.liftSimdResult? AsmCore.evalSimdModImmExt
              simp only [hLsb, Bool.false_eq_true, ↓reduceIte]
              split at hConst
              · rename_i h5
                simp only [Option.some.injEq] at hConst
                subst hConst
                simp only [Bool.and_eq_true] at h5
                simp only [h5.1, h5.2, Bool.or_true, Bool.true_or, Bool.and_true, ↓reduceIte]
              · split at hConst
                · rename_i h6
                  simp only [Option.some.injEq] at hConst
                  subst hConst
                  simp only [Bool.and_eq_true] at h6
                  simp only [h6.1, h6.2, Bool.not_true, Bool.false_and, Bool.false_eq_true,
                    ↓reduceIte, Bool.true_and]
                · split at hConst
                  · rename_i h7
                    cases lm with
                    | traced => cases hConst
                    | erased =>
                        simp only [Option.some.injEq] at hConst
                        subst hConst
                        simp only [Bool.and_eq_true, beq_iff_eq] at h7
                        rcases h7 with ⟨hCm, hOpQ⟩
                        cases op with
                        | false =>
                            simp only [hCm, Bool.not_false, beq_self_eq_true, Bool.or_true,
                              Bool.true_and, ↓reduceIte]
                        | true =>
                            simp only [Bool.not_true, Bool.false_or] at hOpQ
                            simp only [hCm, hOpQ, Bool.not_true, Bool.false_and,
                              Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.true_and]
                            rfl
                  · cases hConst

private theorem arm64SimdModImmConst_isCtPureNoEff_traced
    (q op : Bool) (immb : BitVec 3) (opc : BitVec 5) (rn rd : VReg) (val : BitVec 128)
    (hConst : arm64SimdModImmConst? .traced q op immb opc rn = some val) :
    AtomSep.Effects.isCtPureNoEff (.simdImmShift q op 0#4 immb opc rn rd) = true := by
  have hNot15 : (opc.extractLsb' 1 4 == 0b1111#4) = false := by
    cases h15 : (opc.extractLsb' 1 4 == 0b1111#4) with
    | false => rfl
    | true =>
        have hEq : opc.extractLsb' 1 4 = 0b1111#4 := beq_iff_eq.mp h15
        unfold arm64SimdModImmConst? at hConst
        cases hLsb : opc.getLsbD 0 with
        | true => simp [hLsb] at hConst
        | false =>
            simp only [hLsb, Bool.false_eq_true, ↓reduceIte] at hConst
            split at hConst
            · rename_i h; rw [hEq] at h; cases op <;> exact absurd h (by decide)
            · split at hConst
              · rename_i h; rw [hEq] at h; cases op <;> exact absurd h (by decide)
              · split at hConst
                · rename_i h; rw [hEq] at h; cases op <;> exact absurd h (by decide)
                · split at hConst
                  · rename_i h; rw [hEq] at h; cases op <;> exact absurd h (by decide)
                  · split at hConst
                    · rename_i h; rw [hEq] at h; cases op <;> exact absurd h (by decide)
                    · split at hConst
                      · rename_i h; rw [hEq] at h; cases op <;> exact absurd h (by decide)
                      · split at hConst
                        · cases hConst
                        · cases hConst
  have hO2 : opc.getLsbD 0 = false := by
    cases hLsb : opc.getLsbD 0 with
    | false => rfl
    | true => unfold arm64SimdModImmConst? at hConst; simp [hLsb] at hConst
  have h1 : AtomSep.Effects.isCtPureNoEff (.simdImmShift q op 0#4 immb opc rn rd) =
      _root_.Arm64.isDitCovered (.simdImmShift q op 0#4 immb opc rn rd) := Bool.and_true _
  rw [h1]
  simp only [_root_.Arm64.isDitCovered, _root_.Arm64.simdImmShiftOpTiming, hO2, bne, hNot15]
  rfl

private theorem check_simdImmShift_sound
    {useTpidr : Bool}
    (hRelIrrel : ∀ cfg1 cfg2 r ins outs, arm64RawRel cfg1 r ins outs → arm64RawRel cfg2 r ins outs)
    (hStepMk : ∀ cfg insn (s : _root_.Arm64.State),
      s.status = .Running → s.dit = true → cfg.ditEnabled = true →
      arm64RawStep cfg insn s
        { _root_.Arm64.execInstPure insn s with pc := s.pc, fpsr := s.fpsr }
        (.pc s.pc :: _root_.Arm64.instEffects s (_root_.Arm64.execInstPure insn s) insn))
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (q op : Bool) (immh : BitVec 4) (immb : BitVec 3)
    (opc : BitVec 5) (rn rd : VReg) (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkArm64AluInsn lm cc (.simdImmShift q op immh immb opc rn rd) st ops = some st') :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) (.simdImmShift q op immh immb opc rn rd) st st' ops := by
  unfold checkArm64AluInsn at hChk
  dsimp only at hChk
  cases h0 : (immh == 0#4) with
  | false =>
      simp only [h0, Bool.false_eq_true, ↓reduceIte] at hChk
      exact check_island_fallback_sound hRelIrrel hStepMk lm ctx cc pc _ st st' ops hChk
  | true =>
      have hImm0 : immh = 0#4 := beq_iff_eq.mp h0
      subst hImm0
      simp only [beq_self_eq_true, ↓reduceIte] at hChk
      cases hConst : arm64SimdModImmConst? lm q op immb opc rn with
      | none =>
          simp only [hConst] at hChk
          exact check_island_fallback_sound hRelIrrel hStepMk lm ctx cc pc _ st st' ops hChk
      | some val =>
          simp only [hConst] at hChk
          split at hChk
          · rename_i hGuard
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hGuard
            rcases hGuard with ⟨hNotSaved, hRetDisj⟩
            simp only [arm64OpsEq_iff] at hChk
            split at hChk
            · rename_i hOpsEq
              simp only [Option.some.injEq] at hChk
              subst hOpsEq hChk
              let dst : Arm64Loc := Arm64Loc.ofVReg rd
              refine arm64_sim_of_step_wp lm ctx cc pc (pc + 4#64)
                (.simdImmShift q op 0#4 immb opc rn rd) st _ [.pure (.const128 val) []]
                rfl rfl rfl ?_
              intro envCtx cfg fs onExit env tr s k hMatch hSp hTls
              let s' := arm64ApplyRegs ((AtomSep.MachineRegs.ofState s).writeVReg128 rd val) s
              let sW := Arm64Loc.writeLoc s dst (.v128 val)
              have hReadEq : ∀ l, Arm64Loc.readLoc s' l = Arm64Loc.readLoc sW l :=
                arm64ApplyRegs_writeVReg128_readLoc_eq s rd val
              have hSp' : s'.sp = { fs with spOffset := st.spOffset }.currentSp := by
                have h1 := hReadEq .sp
                simp only [sW, dst, Arm64Loc.ofVReg, Arm64Loc.readLoc, Arm64Loc.writeLoc,
                  Val.int.injEq, heq_eq_eq, true_and] at h1
                exact h1.trans hSp
              have hMatch' : @LocMap.EnvMatches _root_.Arm64.State Arm64Loc arm64LocDecEq
                  Arm64Loc.readLoc
                  (@LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) dst 0)
                  (.v128 val :: env) s' := by
                intro l v hlu
                rw [hReadEq l]
                by_cases hld : l = dst
                · subst hld
                  rw [@LocMap.lookup_set_self Arm64Loc arm64LocDecEq] at hlu
                  cases hlu
                  have hty : (Val.v128 val).ty = dst.ty := rfl
                  rw [Arm64Loc.readLoc_writeLoc_same s dst _ hty]
                  simp [envGet]
                · rw [@LocMap.lookup_set_ne Arm64Loc arm64LocDecEq _ _ _ _ hld,
                      @LocMap.lookup_shift Arm64Loc arm64LocDecEq] at hlu
                  cases hlu0 : @LocMap.lookup Arm64Loc arm64LocDecEq st.locMap l with
                  | none => simp [hlu0] at hlu
                  | some v0 =>
                      simp only [hlu0, Option.map_some, Option.some.injEq] at hlu
                      subst hlu
                      rw [Arm64Loc.readLoc_writeLoc_other s (Ne.symm hld)]
                      simpa [envGet] using hMatch l v0 hlu0
              have hPresEq : PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset }
                  st.savedMap s' =
                  PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset }
                  st.savedMap s :=
                (preservedMap_interp_congr { fs with spOffset := st.spOffset } st.savedMap hReadEq).trans
                  (PreservedMap.interp_writeLoc_eq (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset }
                    st.savedMap s dst (.v128 val) hNotSaved)
              have hRetEq : retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset }
                  st.retState s' =
                  retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset }
                  st.retState s :=
                (retAddrRes_congr cc { fs with spOffset := st.spOffset } st.retState hReadEq).trans
                  (retAddrRes_writeLoc_eq (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset }
                    st.retState s dst (.v128 val) hRetDisj)
              have hEval := arm64SimdModImmConst_evalPure pc lm q op immb opc rn rd val
                (AtomSep.MachineRegs.ofState s) hConst
              have hDit := simdImmShift_immh0_dit q op immb opc rn rd
              have hWp :
                  (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗
                    arm64DecodedAt pc (.simdImmShift q op 0#4 immb opc rn rd) ∗
                    arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr) ⊢
                  (arm64L0MachineOpt useTpidr).wpAtEffAt onExit pc (pc + 4#64)
                    (arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc])) := by
                cases lm with
                | erased =>
                    exact arm64_step_pure_erased_wp_opt useTpidr hEval rfl hDit
                | traced =>
                    have hCt := arm64SimdModImmConst_isCtPureNoEff_traced q op immb opc rn rd val hConst
                    exact arm64_step_pure_wp_opt useTpidr .traced hEval hCt hDit
              have hStep := L0Machine.wpAtEffAt_frame (arm64L0MachineOpt useTpidr)
                (PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                  retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                  k (.v128 val :: env)) hWp
              have hWpOps : wpOps arm64V4Arch lm envCtx cfg fs.ab onExit
                  [.pure (.const128 val) []] env k = k (.v128 val :: env) := by
                rw [wpOps_allPureNonDiv _ _ _ _ _ _ _ _ rfl]
                rfl
              refine L0Machine.wpAtEffAt_conseq (arm64L0MachineOpt useTpidr) ?_ hStep ?_
              · rw [hWpOps]
                change (arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗
                  arm64DecodedAt pc (.simdImmShift q op 0#4 immb opc rn rd) ∗
                  arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr ∗
                  PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                  retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                  k (.v128 val :: env)) ⊢
                  ((arm64ModeCtx lm ∗ (arm64L0MachineOpt useTpidr).ditCtx lm ∗
                    arm64DecodedAt pc (.simdImmShift q op 0#4 immb opc rn rd) ∗
                    arm64StateOwnOpt useTpidr s ∗ (arm64L0MachineOpt useTpidr).leakRes lm tr) ∗
                    PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                    retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                    k (.v128 val :: env))
                sep_perm
              · have hPost := pack_l1StepRel_post (useTpidr := useTpidr) lm cfg cc { fs with spOffset := st.spOffset }
                  (@LocMap.set Arm64Loc arm64LocDecEq (LocMap.shift st.locMap 1) dst 0)
                  st.savedMap st.retState s' (.v128 val :: env) (tr ++ [.pc pc]) k
                  hMatch' hSp' (by rw [arm64ApplyRegs_tpidr, hTls])
                change ((arm64StateOwnOpt useTpidr s' ∗ (arm64L0MachineOpt useTpidr).leakRes lm (tr ++ [.pc pc])) ∗
                  PreservedMap.interp (arm64L0MachineOpt useTpidr) { fs with spOffset := st.spOffset } st.savedMap s ∗
                  retAddrRes (arm64L0MachineOpt useTpidr) cc { fs with spOffset := st.spOffset } st.retState s ∗
                  k (.v128 val :: env)) ⊢ _
                rw [← hPresEq, ← hRetEq]
                exact hPost
            · cases hChk
          · cases hChk

/-- Parameterized soundness of `checkArm64AluInsn` over `arm64L0MachineOpt useTpidr`
    (parameterized by the two `Arm64Raw` opacity-bridge lemmas `hRelIrrel` and `hStepMk`). -/
public theorem checkArm64AluInsn_sound_auxOpt
    (useTpidr : Bool)
    (hRelIrrel : ∀ cfg1 cfg2 r ins outs, arm64RawRel cfg1 r ins outs → arm64RawRel cfg2 r ins outs)
    (hStepMk : ∀ cfg insn (s : _root_.Arm64.State),
      s.status = .Running → s.dit = true → cfg.ditEnabled = true →
      arm64RawStep cfg insn s
        { _root_.Arm64.execInstPure insn s with pc := s.pc, fpsr := s.fpsr }
        (.pc s.pc :: _root_.Arm64.instEffects s (_root_.Arm64.execInstPure insn s) insn))
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : _root_.Arm64.Instr) (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkArm64AluInsn lm cc insn st ops = some st')
    (hNoTp : useTpidr = false → insnUsesTpidr insn = false) :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) insn st st' ops := by
  cases insn with
  | nop =>
      simp only [checkArm64AluInsn] at hChk
      split at hChk <;> simp_all
      subst hChk
      exact arm64_sim_noop_step lm ctx cc pc .nop st (fun _ => rfl) rfl (fun _ => rfl)
  | hint imm =>
      simp only [checkArm64AluInsn] at hChk
      split at hChk <;> simp_all
      subst hChk
      exact arm64_sim_noop_step lm ctx cc pc (.hint imm) st (fun _ => rfl) rfl (fun _ => rfl)
  | barrier crm op2 =>
      simp only [checkArm64AluInsn] at hChk
      split at hChk <;> simp_all
      subst hChk
      exact arm64_sim_noop_step lm ctx cc pc (.barrier crm op2) st (fun _ => rfl) rfl (fun _ => rfl)
  | sysReg isRead sysRegCode rt =>
      cases isRead with
      | false =>
          unfold checkArm64AluInsn at hChk
          dsimp only at hChk
          exact check_island_fallback_sound hRelIrrel hStepMk lm ctx cc pc _ st st' ops hChk
      | true =>
          by_cases hCode : sysRegCode = 0x5e82#15
          · subst hCode
            cases useTpidr with
            | false =>
                have hTp := hNoTp rfl
                simp [insnUsesTpidr] at hTp
            | true =>
                simp only [checkArm64AluInsn] at hChk
                exact arm64_sim_mrs_tpidr_step lm ctx cc pc rt st st' ops hChk
          · exfalso
            unfold checkArm64AluInsn at hChk
            cases ops with
            | nil => simp [hCode] at hChk
            | cons op rest =>
                cases rest with
                | nil => simp [hCode, arm64RawClassify, arm64RawClassifyLegacy, arm64RawSimdClassify] at hChk
                | cons _ _ => simp [hCode] at hChk
  | addSubImm w op rd rn imm12 shift12 =>
      exact check_addSubImm_sound lm ctx cc pc w op rd rn imm12 shift12 st st' ops hChk
  | addSubShift w op rd rn rm sh amt =>
      exact check_addSubShift_sound lm ctx cc pc w op rd rn rm sh amt st st' ops hChk
  | addSubExt w op rd rn rm ext amt =>
      exact check_addSubExt_sound lm ctx cc pc w op rd rn rm ext amt st st' ops hChk
  | logicalImm w op rd rn mask =>
      exact check_logicalImm_sound lm ctx cc pc w op rd rn mask st st' ops hChk
  | logicalShift w op rd rn rm sh amt =>
      exact check_logicalShift_sound lm ctx cc pc w op rd rn rm sh amt st st' ops hChk
  | dataProc2 w op rd rn rm =>
      exact check_dataProc2_sound lm ctx cc pc w op rd rn rm st st' ops hChk
  | dataProc3 w op rd rn rm ra =>
      exact check_dataProc3_sound hRelIrrel hStepMk lm ctx cc pc w op rd rn rm ra st st' ops hChk
  | moveWide w op rd imm16 hw =>
      exact check_moveWide_sound lm ctx cc pc w op rd imm16 hw st st' ops hChk
  | bitfield w op rd rn immr imms =>
      exact check_bitfield_sound lm ctx cc pc w op rd rn immr imms st st' ops hChk
  | extr w rd rn rm lsb =>
      exact check_extr_sound lm ctx cc pc w rd rn rm lsb st st' ops hChk
  | dataProc1 w op rd rn =>
      exact check_dataProc1_sound lm ctx cc pc w op rd rn st st' ops hChk
  | simdImmShift q op immh immb opc rn rd =>
      exact check_simdImmShift_sound hRelIrrel hStepMk lm ctx cc pc q op immh immb opc rn rd st st' ops hChk
  | _ =>
      unfold checkArm64AluInsn at hChk
      dsimp only at hChk
      exact check_island_fallback_sound hRelIrrel hStepMk lm ctx cc pc _ st st' ops hChk

/-- Soundness of `checkArm64AluInsn` (parameterized by the two `Arm64Raw` opacity-bridge lemmas
    `hRelIrrel` and `hStepMk`, ready for a zero-assumption `checkArm64AluInsn_sound` wrapper once
    those lemmas are exposed in `Arm64Raw.lean`). -/
public theorem checkArm64AluInsn_sound_aux
    (hRelIrrel : ∀ cfg1 cfg2 r ins outs, arm64RawRel cfg1 r ins outs → arm64RawRel cfg2 r ins outs)
    (hStepMk : ∀ cfg insn (s : _root_.Arm64.State),
      s.status = .Running → s.dit = true → cfg.ditEnabled = true →
      arm64RawStep cfg insn s
        { _root_.Arm64.execInstPure insn s with pc := s.pc, fpsr := s.fpsr }
        (.pc s.pc :: _root_.Arm64.instEffects s (_root_.Arm64.execInstPure insn s) insn))
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : _root_.Arm64.Instr) (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkArm64AluInsn lm cc insn st ops = some st') :
    Arm64InsnSimOk lm ctx cc pc (pc + 4#64) insn st st' ops :=
  checkArm64AluInsn_sound_auxOpt true hRelIrrel hStepMk lm ctx cc pc insn st st' ops hChk (fun h => by cases h)

/-- Parameterized zero-assumption soundness theorem for `checkArm64AluInsn` over
    `arm64L0MachineOpt useTpidr` (all ALU, shift, bitfield, move-wide, MUL/UDIV/SDIV, NOP,
    `MRS TPIDR_EL0` when `useTpidr = true`, and pure `Arm64Raw` islands). -/
public theorem checkArm64AluInsn_soundOpt
    (useTpidr : Bool)
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : _root_.Arm64.Instr) (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkArm64AluInsn lm cc insn st ops = some st')
    (hNoTp : useTpidr = false → insnUsesTpidr insn = false) :
    Arm64InsnSimOkOpt useTpidr lm ctx cc pc (pc + 4#64) insn st st' ops :=
  checkArm64AluInsn_sound_auxOpt useTpidr arm64RawRel_cfg_irrel arm64RawStep_mk lm ctx cc pc insn st st' ops hChk hNoTp

/-- Zero-assumption soundness theorem for `checkArm64AluInsn` (all ALU, shift, bitfield,
    move-wide, MUL/UDIV/SDIV, NOP, `MRS TPIDR_EL0`, and pure `Arm64Raw` islands). -/
public theorem checkArm64AluInsn_sound
    (lm : LeakModel) (ctx : AtomSep.SepProp) (cc : CallConv Arm64Loc)
    (pc : BitVec 64) (insn : _root_.Arm64.Instr) (st st' : Arm64StepState) (ops : List Op)
    (hChk : checkArm64AluInsn lm cc insn st ops = some st') :
    Arm64InsnSimOk lm ctx cc pc (pc + 4#64) insn st st' ops :=
  checkArm64AluInsn_soundOpt true lm ctx cc pc insn st st' ops hChk (fun h => by cases h)

end ProofLib.Arm64.V4
