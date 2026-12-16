/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.FastExec.State
public import ProofLib.Arm64.FastExec.FastSimdPure

/-!
# AArch64 Partial Fast-Execution Fallback Engine (`ProofLib.Arm64.FastExec.EvalFallback`)

- **Layer / Role**: AArch64 fast-execution fallback layer (`ProofLibFastExecArm64`, `Role::Proof`).
- **Purpose & Key Exports**:
  1. **Tier 2 — Byte-Granular SIMD & Pure Non-Memory Footprint Fallback (`PureFootprint`,
     `pureFootprint`, `execInstPure_pureFootprint_sound`, `evalSimdBytePartial`,
     `evalPureFallbackPartial`, `evalPureFallbackPartial_sound`)**:
     Handles byte-granular per-lane provenance propagation for `simdInsDup` (all 6 variants:
     `DUP` general/element, `INS` general/element, `UMOV`, `SMOV`), `simdExt`, `simdThreeSame`
     register moves (`ORR Vd, Vn, Vn`) and self-zeroing idioms (`EOR`/`BIC Vd, Vn, Vn`),
     `simdDupScalar`, and scalar `FMOV` moves without requiring full-vector concreteness.
     Covers every remaining pure non-memory AArch64 instruction (all scalar FP, AdvSIMD,
     AES/SHA2/SHA3/PMULL, CRC32, `EXTR`, `ADC`/`SBC`, `CCMP`/`CCMN`, `dataProc1/2/3`,
     system-register moves, hints, barriers, `MSR DIT`, `UDF`, `BRK`, and all pure ALU/branch
     instructions) by evaluating `Arm64.execInstPure` on a lightweight register-only projection
     `toRegOnlyState` (zero memory closure allocation) with width-accurate low-4/8-byte
     concreteness checks (`vregTagLowBytesConc`, `regTagLowBytesConc`) so 64-bit D-register and
     32-bit S-register operations succeed on `.hiUnknown` vector tags, and copying back only the
     instruction's touched targets. Handles sticky `FPSR` updates (`orFpsrOnly`) even when
     `fpsrPoison = true` and proves soundness with zero unfolding of pure FP/crypto evaluators.
  2. **Tier 2.5 — Partial-State-Aware Atomics, Exclusives, RCpc, & `DC ZVA` (`evalAtomicPartial`,
     `evalAtomicPartial_sound`)**:
     Directly executes `LDAR`/`STLR`, `LDXR`/`LDAXR`, `STXR`/`STLXR`, `LDXP`/`STXP`, `CAS`/`CASP`,
     LSE `atomicRmw`, `LDAPR`, `LDAPUR`/`STLUR`, and `DC ZVA` via `resolveAddr` and
     `readMemPartial*`/`writeMemPartial*`, supporting active relocatable `mmap` regions and
     relocatable pointer tags.
  3. **Tier 3 — Rare Non-Temporal & SIMD Structure Memory Fallback (`evalSyncFallbackPartial`,
     `evalSyncFallbackPartial_sound`)**:
     Covers `LDNP`/`STNP`, `LDR (SIMD literal)`, `LDNP`/`STNP (SIMD)`, `ST1` single-element,
     `LD1`–`LD4`/`ST1`–`ST4` single- and multi-structure transfers, and `LD1R`–`LD4R` replicate
     loads over partial/relocatable memory states.
  4. **Unified Fallback Dispatcher (`evalFallbackPartial`, `evalFallbackPartial_sound`)**:
     Combines all three tiers into one single-step partial evaluator sound against
     `Arm64.execInstPure`, `KeepsFrozen`, and `inst ≠ .system false 0#16`.
-/

set_option autoImplicit false

public section

namespace ProofLib.Arm64.FastExec

open ProofLib.Core.FastExec

/-! ## 1. Lightweight Register-Only Projection & `PureFootprint` -/

/-- Lightweight register-only projection of `Arm64FastState` with empty memory and default OS
    state, used by Tier 2 pure non-memory evaluation to avoid constructing `FastMem.toMem` closures
    during kernel reduction. -/
@[expose] def Arm64FastState.toRegOnlyState (fs : Arm64FastState) : Arm64.State :=
  { regs      := ⟨fun i => fs.regs.get i⟩
    vregs     := ⟨fun i => fs.vregs.get i⟩
    sp        := fs.sp
    pc        := fs.pc
    pstate    := fs.pstate
    mem       := AsmCore.Mem.empty
    tpidrEl0  := fs.tpidrEl0
    fpsr      := fs.fpsr
    dit       := fs.dit
    exclFails := fs.exclFails
    status    := fs.status
    os        := default }

/-- Update `TPIDR_EL0` on `Arm64PartialFastState`, forcing the value to WHNF. -/
@[expose, inline] def Arm64PartialFastState.setTpidrEl0 (ps : Arm64PartialFastState)
    (tp : BitVec 64) : Arm64PartialFastState :=
  forceBv64 tp fun tp' => { ps with fs := { ps.fs with tpidrEl0 := tp' } }

/-- Consume one entry of the store-exclusive spurious-failure oracle `exclFails`. -/
@[expose, inline] def Arm64PartialFastState.stepExclOracle (ps : Arm64PartialFastState) :
    Arm64PartialFastState :=
  { ps with fs := ps.fs.withExclFails ps.fs.exclFails.tail }

theorem setTpidrEl0_agrees {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s) (tp : BitVec 64) :
    (ps.setTpidrEl0 tp).Agrees ρ { s with tpidrEl0 := tp } := by
  simp only [Arm64PartialFastState.setTpidrEl0, forceBv64_eq]
  exact { h with tpidrEl0 := rfl }

theorem stepExclOracle_agrees {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState} {s : Arm64.State}
    (h : ps.Agrees ρ s) :
    ps.stepExclOracle.Agrees ρ s.stepExclOracle := by
  simp only [Arm64PartialFastState.stepExclOracle, Arm64FastState.withExclFails,
    forceList_eq, Arm64.CpuState.stepExclOracle]
  exact { h with exclFails := congrArg List.tail h.exclFails }

@[simp] theorem setTpidrEl0_guardedStatic (ps : Arm64PartialFastState) (tp : BitVec 64) :
    (ps.setTpidrEl0 tp).guardedStatic = ps.guardedStatic := by
  simp [Arm64PartialFastState.setTpidrEl0, forceBv64_eq]

@[simp] theorem setTpidrEl0_fs_mem (ps : Arm64PartialFastState) (tp : BitVec 64) :
    (ps.setTpidrEl0 tp).fs.mem = ps.fs.mem := by
  simp [Arm64PartialFastState.setTpidrEl0, forceBv64_eq]

@[simp] theorem stepExclOracle_guardedStatic (ps : Arm64PartialFastState) :
    ps.stepExclOracle.guardedStatic = ps.guardedStatic := rfl

@[simp] theorem stepExclOracle_fs_mem (ps : Arm64PartialFastState) :
    ps.stepExclOracle.fs.mem = ps.fs.mem := by
  simp [Arm64PartialFastState.stepExclOracle, Arm64FastState.withExclFails, forceList_eq]

/-- Exact read/write register and flag footprint of a pure non-memory AArch64 instruction.
    `orFpsrOnly = true` marks instructions that only accumulate sticky bits via `orFpsr` without
    reading `s.fpsr` into any other architectural state, allowing execution even when
    `ps.fpsrPoison = true`. -/
structure PureFootprint where
  readGprs      : List Arm64.Reg := []
  readGprsLo32  : List Arm64.Reg := []
  writeGpr      : Option Arm64.Reg := none
  readVregs     : List (BitVec 5) := []
  readVregsLo64 : List (BitVec 5) := []
  readVregsLo32 : List (BitVec 5) := []
  writeVreg     : Option (BitVec 5) := none
  readFlags     : Bool := false
  writeFlags    : Bool := false
  readFpsr      : Bool := false
  writeFpsr     : Bool := false
  orFpsrOnly    : Bool := false
  writeTpidr    : Bool := false
  readDit       : Bool := false
  writeDit      : Bool := false
  deriving Repr, Inhabited

@[expose] section
deriving instance DecidableEq for PureFootprint
end

/-- Whether an `AddSubOp` writes `PSTATE` flags. -/
@[expose] def fpAddSubSetsFlags : Arm64.AddSubOp → Bool
  | .ADDS | .SUBS => true
  | .ADD  | .SUB  => false

/-- Whether a `LogicalOp` writes `PSTATE` flags. -/
@[expose] def fpLogicalSetsFlags : Arm64.LogicalOp → Bool
  | .ANDS | .BICS => true
  | _             => false

/-- Whether a `MoveWideOp` reads the previous value of `rd`. -/
@[expose] def moveWideReadsRd : Arm64.MoveWideOp → Bool
  | .MOVK => true
  | _     => false

/-- Footprint of a system-register move (`MRS`/`MSR`). -/
@[expose] def sysRegFootprint (isRead : Bool) (sysreg : BitVec 15) (rt : Arm64.Reg) :
    PureFootprint :=
  if sysreg == 0x5e82#15 then
    if isRead then { writeGpr := some rt } else { readGprs := [rt], writeTpidr := true }
  else if sysreg == 0x5a10#15 then
    if isRead then { writeGpr := some rt, readFlags := true }
    else { readGprs := [rt], writeFlags := true }
  else if sysreg == 0x5a20#15 then
    if isRead then { writeGpr := some rt } else { readGprs := [rt] }
  else if sysreg == 0x5a21#15 then
    if isRead then { writeGpr := some rt, readFpsr := true }
    else { readGprs := [rt], writeFpsr := true }
  else if sysreg == 0x5807#15 then
    if isRead then { writeGpr := some rt } else {}
  else if sysreg == 0x5a15#15 then
    if isRead then { writeGpr := some rt, readDit := true }
    else { readGprs := [rt], writeDit := true }
  else {}

/-- Footprint of `fmovGprVec` (GPR↔FP moves and integer↔FP conversions), using low-4/8-byte
    concreteness for S/D-register and 32-bit W-register sources. -/
@[expose] def fmovGprVecFootprint (sf : Bool) (ftype rmode : BitVec 2) (opcode : BitVec 3)
    (rn rd : BitVec 5) : PureFootprint :=
  if opcode == 0b110#3 then
    if !sf && ftype == 0b00#2 && rmode == 0b00#2 then
      { writeGpr := some (Arm64.Reg.fromZRBits rd), readVregsLo32 := [rn] }
    else if sf && ftype == 0b01#2 && rmode == 0b00#2 then
      { writeGpr := some (Arm64.Reg.fromZRBits rd), readVregsLo64 := [rn] }
    else if sf && ftype == 0b10#2 && rmode == 0b01#2 then
      { writeGpr := some (Arm64.Reg.fromZRBits rd), readVregs := [rn] }
    else {}
  else if opcode == 0b111#3 then
    if !sf && ftype == 0b00#2 && rmode == 0b00#2 then
      { readGprsLo32 := [Arm64.Reg.fromZRBits rn], writeVreg := some rd }
    else if sf && ftype == 0b01#2 && rmode == 0b00#2 then
      { readGprs := [Arm64.Reg.fromZRBits rn], writeVreg := some rd }
    else if sf && ftype == 0b10#2 && rmode == 0b01#2 then
      { readGprs := [Arm64.Reg.fromZRBits rn], readVregsLo64 := [rd], writeVreg := some rd }
    else {}
  else if opcode == 0b000#3 || opcode == 0b001#3 ||
      (rmode == 0b00#2 && (opcode == 0b100#3 || opcode == 0b101#3)) then
    if ftype == 0b00#2 then
      { writeGpr := some (Arm64.Reg.fromZRBits rd), readVregsLo32 := [rn],
        writeFpsr := true, orFpsrOnly := true }
    else if ftype == 0b01#2 then
      { writeGpr := some (Arm64.Reg.fromZRBits rd), readVregsLo64 := [rn],
        writeFpsr := true, orFpsrOnly := true }
    else {}
  else if rmode == 0b00#2 && (opcode == 0b010#3 || opcode == 0b011#3) then
    if ftype == 0b00#2 || ftype == 0b01#2 then
      if sf then
        { readGprs := [Arm64.Reg.fromZRBits rn], writeVreg := some rd,
          writeFpsr := true, orFpsrOnly := true }
      else
        { readGprsLo32 := [Arm64.Reg.fromZRBits rn], writeVreg := some rd,
          writeFpsr := true, orFpsrOnly := true }
    else {}
  else {}

/-- Footprint of `fpDataProc1` (1-source scalar FP), using low-4/8-byte concreteness for S/D regs. -/
@[expose] def fpDataProc1Footprint (ftype : BitVec 2) (opcode : BitVec 6) (rn rd : BitVec 5) :
    PureFootprint :=
  if opcode == 0b000000#6 || opcode == 0b000001#6 || opcode == 0b000010#6 then
    if ftype == 0b00#2 then { readVregsLo32 := [rn], writeVreg := some rd }
    else if ftype == 0b01#2 then { readVregsLo64 := [rn], writeVreg := some rd }
    else {}
  else if ftype == 0b00#2 && opcode == 0b000101#6 then
    { readVregsLo32 := [rn], writeVreg := some rd, writeFpsr := true, orFpsrOnly := true }
  else if ftype == 0b01#2 && opcode == 0b000100#6 then
    { readVregsLo64 := [rn], writeVreg := some rd, writeFpsr := true, orFpsrOnly := true }
  else if ftype == 0b11#2 && opcode == 0b000100#6 then
    { readVregsLo32 := [rn], writeVreg := some rd, writeFpsr := true, orFpsrOnly := true }
  else if ftype == 0b11#2 && opcode == 0b000101#6 then
    { readVregsLo32 := [rn], writeVreg := some rd, writeFpsr := true, orFpsrOnly := true }
  else if ftype == 0b00#2 && opcode == 0b000111#6 then
    { readVregsLo32 := [rn], writeVreg := some rd, writeFpsr := true, orFpsrOnly := true }
  else if ftype == 0b01#2 && opcode == 0b000111#6 then
    { readVregsLo64 := [rn], writeVreg := some rd, writeFpsr := true, orFpsrOnly := true }
  else if opcode == 0b000011#6 ||
      (opcode >= 0b001000#6 && opcode <= 0b001111#6 && opcode != 0b001101#6) then
    if ftype == 0b00#2 then
      { readVregsLo32 := [rn], writeVreg := some rd, writeFpsr := true, orFpsrOnly := true }
    else if ftype == 0b01#2 then
      { readVregsLo64 := [rn], writeVreg := some rd, writeFpsr := true, orFpsrOnly := true }
    else {}
  else {}

/-- Footprint of `fpFixedConv` (fixed-point ↔ scalar FP conversions), using low-4/8-byte checks. -/
@[expose] def fpFixedConvFootprint (sf : Bool) (ftype rmode : BitVec 2) (opcode : BitVec 3)
    (scale : BitVec 6) (rn rd : BitVec 5) : PureFootprint :=
  if !sf && scale.toNat < 32 then {}
  else if rmode == 0b11#2 && (opcode == 0b000#3 || opcode == 0b001#3) then
    if ftype == 0b00#2 then
      { writeGpr := some (Arm64.Reg.fromZRBits rd), readVregsLo32 := [rn],
        writeFpsr := true, orFpsrOnly := true }
    else if ftype == 0b01#2 then
      { writeGpr := some (Arm64.Reg.fromZRBits rd), readVregsLo64 := [rn],
        writeFpsr := true, orFpsrOnly := true }
    else {}
  else if rmode == 0b00#2 && (opcode == 0b010#3 || opcode == 0b011#3) then
    if ftype == 0b00#2 || ftype == 0b01#2 then
      if sf then
        { readGprs := [Arm64.Reg.fromZRBits rn], writeVreg := some rd,
          writeFpsr := true, orFpsrOnly := true }
      else
        { readGprsLo32 := [Arm64.Reg.fromZRBits rn], writeVreg := some rd,
          writeFpsr := true, orFpsrOnly := true }
    else {}
  else {}

/-- Footprint of `simdImmShift` (modified immediates & immediate shifts). Avoids reading `rd` on
    pure overwrites (`MOVI`, `SHL`, `USHLL`, `USHR`) and uses low-8-byte concreteness when `q = false`
    on non-narrowing shifts so `.hiUnknown` D-registers succeed. -/
@[expose] def simdImmShiftFootprint (q op : Bool) (immh : BitVec 4) (opc : BitVec 5)
    (rn rd : BitVec 5) : PureFootprint :=
  if immh == 0#4 then
    let cmode := opc.extractLsb' 1 4
    if !opc.getLsbD 0 && (
        (!op && cmode == 0b1110#4) ||
        (op && cmode == 0b1110#4) ||
        (!op && (cmode &&& 0b1001#4) == 0b0000#4) ||
        (!op && (cmode &&& 0b1101#4) == 0b1000#4)) then
      { writeVreg := some rd }
    else
      { readVregs := [rd], writeVreg := some rd }
  else if (!op && opc == 0b01010#5 && !(immh.getLsbD 3 && !q)) ||
      (op && opc == 0b10100#5 && !immh.getLsbD 3) ||
      (op && opc == 0b00000#5 && !(immh.getLsbD 3 && !q)) then
    if q then { readVregs := [rn], writeVreg := some rd }
    else { readVregsLo64 := [rn], writeVreg := some rd }
  else if op && (opc == 0b01000#5 || opc == 0b01010#5) && !(immh.getLsbD 3 && !q) then
    if q then { readVregs := [rn, rd], writeVreg := some rd }
    else { readVregsLo64 := [rn, rd], writeVreg := some rd }
  else
    { readVregs := [rn, rd], writeVreg := some rd, writeFpsr := true, orFpsrOnly := true }

/-- Footprint of `simdInsDup` (`DUP`, `INS`, `UMOV`, `SMOV`). Avoids reading `rd` on `DUP`. -/
@[expose] def simdInsDupFootprint (q op : Bool) (imm5 : BitVec 5) (imm4 : BitVec 4)
    (rn rd : BitVec 5) : PureFootprint :=
  if (imm5.extractLsb' 0 4) == 0#4 then {}
  else
    let esize : Nat :=
      if (imm5.extractLsb' 0 1) == 1#1 then 8
      else if (imm5.extractLsb' 0 2) == 2#2 then 16
      else if (imm5.extractLsb' 0 3) == 4#3 then 32
      else 64
    if !op && imm4 == 0b0001#4 && !(esize == 64 && !q) then
      { readGprs := [Arm64.Reg.fromZRBits rn], writeVreg := some rd }
    else if !op && imm4 == 0b0000#4 && !(esize == 64 && !q) then
      { readVregs := [rn], writeVreg := some rd }
    else if q && !op && imm4 == 0b0011#4 then
      { readGprs := [Arm64.Reg.fromZRBits rn], readVregs := [rd], writeVreg := some rd }
    else if !op && imm4 == 0b0111#4 && ((q && esize == 64) || (!q && esize < 64)) then
      { writeGpr := some (Arm64.Reg.fromZRBits rd), readVregs := [rn] }
    else if !op && imm4 == 0b0101#4 && ((q && esize < 64) || (!q && esize < 32)) then
      { writeGpr := some (Arm64.Reg.fromZRBits rd), readVregs := [rn] }
    else if q && op then
      { readVregs := [rn, rd], writeVreg := some rd }
    else {}

/-- Footprint of `simdThreeSame`. Avoids reading `rd` on all non-accumulating vector ops (core and
    extended) and checks only low-8-byte concreteness when `q = false` (`.hiUnknown`-safe). -/
@[expose] def simdThreeSameFootprint (q u : Bool) (size : BitVec 2) (rm : BitVec 5)
    (opcode : BitVec 5) (rn rd : BitVec 5) : PureFootprint :=
  if opcode == 0b00011#5 then
    if !u || size == 0b00#2 then
      if q then { readVregs := [rn, rm], writeVreg := some rd }
      else { readVregsLo64 := [rn, rm], writeVreg := some rd }
    else if u && size == 0b01#2 then
      if q then { readVregs := [rn, rm, rd], writeVreg := some rd }
      else { readVregsLo64 := [rn, rm, rd], writeVreg := some rd }
    else
      if q then { readVregs := [rn, rm, rd], writeVreg := some rd, writeFpsr := true, orFpsrOnly := true }
      else { readVregsLo64 := [rn, rm, rd], writeVreg := some rd, writeFpsr := true, orFpsrOnly := true }
  else if size == 0b11#2 && !q then {}
  else if opcode == 0b10000#5 || opcode == 0b10001#5 || opcode == 0b00111#5 ||
      opcode == 0b00110#5 || opcode == 0b01000#5 || (!u && opcode == 0b10111#5) then
    if q then { readVregs := [rn, rm], writeVreg := some rd }
    else { readVregsLo64 := [rn, rm], writeVreg := some rd }
  else if ((opcode == 0b00000#5 || opcode == 0b00010#5 || opcode == 0b00100#5 ||
      opcode == 0b01100#5 || opcode == 0b01101#5 || opcode == 0b01110#5 ||
      opcode == 0b10100#5 || opcode == 0b10101#5) && size != 0b11#2) ||
      opcode == 0b00001#5 || opcode == 0b00101#5 ||
      opcode == 0b01001#5 || opcode == 0b01010#5 || opcode == 0b01011#5 ||
      (!u && opcode == 0b10011#5 && size != 0b11#2) ||
      (u && opcode == 0b10011#5 && size == 0b00#2) ||
      (opcode == 0b10110#5 && (size == 0b01#2 || size == 0b10#2)) then
    if q then { readVregs := [rn, rm], writeVreg := some rd, writeFpsr := true, orFpsrOnly := true }
    else { readVregsLo64 := [rn, rm], writeVreg := some rd, writeFpsr := true, orFpsrOnly := true }
  else if (opcode == 0b01111#5 || opcode == 0b10010#5) && size != 0b11#2 then
    if q then { readVregs := [rn, rm, rd], writeVreg := some rd, writeFpsr := true, orFpsrOnly := true }
    else { readVregsLo64 := [rn, rm, rd], writeVreg := some rd, writeFpsr := true, orFpsrOnly := true }
  else {}

/-- Footprint of `simdTwoRegMisc`. Avoids reading `rd` on `REV64`, `REV32`, `CM* #0`, `NOT`,
    and `CNT`, and checks low-8-byte concreteness when `q = false`. -/
@[expose] def simdTwoRegMiscFootprint (q u : Bool) (size : BitVec 2) (opcode : BitVec 5)
    (rn rd : BitVec 5) : PureFootprint :=
  if (!u && opcode == 0b00000#5 && size != 0b11#2) ||
     (u && opcode == 0b00000#5 && decide (size.toNat < 2)) ||
     (!u && opcode == 0b01000#5 && !(size == 0b11#2 && !q)) ||
     (u && opcode == 0b01000#5 && !(size == 0b11#2 && !q)) ||
     (!u && opcode == 0b01001#5 && !(size == 0b11#2 && !q)) ||
     (u && opcode == 0b01001#5 && !(size == 0b11#2 && !q)) ||
     (!u && opcode == 0b01010#5 && !(size == 0b11#2 && !q)) ||
     (u && opcode == 0b00101#5 && size == 0b00#2) ||
     (!u && opcode == 0b00101#5 && size == 0b00#2) then
    if q then { readVregs := [rn], writeVreg := some rd }
    else { readVregsLo64 := [rn], writeVreg := some rd }
  else
    { readVregs := [rn, rd], writeVreg := some rd, writeFpsr := true, orFpsrOnly := true }

/-- Footprint of `simdAcrossLanes` (`UMAXV`, `SMAXV`, `UMINV`, `SMINV`, `ADDV`, `SADDLV`,
    `UADDLV`), using low-8-byte concreteness when `q = false`. -/
@[expose] def simdAcrossLanesFootprint (q u : Bool) (size : BitVec 2) (opcode : BitVec 5)
    (rn rd : BitVec 5) : PureFootprint :=
  if u && opcode == 0b01010#5 && !(size == 0b10#2 && !q) && size != 0b11#2 then
    if q then { readVregs := [rn], writeVreg := some rd }
    else { readVregsLo64 := [rn], writeVreg := some rd }
  else if opcode == 0b01100#5 || opcode == 0b11100#5 ||
      opcode == 0b01111#5 || opcode == 0b11111#5 then {}
  else if (size == 0b10#2 && !q) || size == 0b11#2 then {}
  else if opcode == 0b00011#5 || (!u && opcode == 0b11011#5) ||
      opcode == 0b01010#5 || opcode == 0b11010#5 then
    if q then { readVregs := [rn], writeVreg := some rd }
    else { readVregsLo64 := [rn], writeVreg := some rd }
  else {}

/-- Consecutive table registers `rn .. rn + len` read at full 128-bit width by `TBL`/`TBX`. -/
@[expose] def simdTblTableRegs (rn : BitVec 5) : BitVec 2 → List (BitVec 5)
  | 0#2 => [rn]
  | 1#2 => [rn, rn + 1#5]
  | 2#2 => [rn, rn + 1#5, rn + 2#5]
  | _   => [rn, rn + 1#5, rn + 2#5, rn + 3#5]

/-- Source SIMD register list for `TBL` / `TBX` over `len + 1` consecutive table registers. -/
@[expose] def simdTblReadRegs (rn rm rd : BitVec 5) (isTbx : Bool) : BitVec 2 → List (BitVec 5)
  | 0#2 => if isTbx then [rn, rm, rd] else [rn, rm]
  | 1#2 => if isTbx then [rn, rn + 1#5, rm, rd] else [rn, rn + 1#5, rm]
  | 2#2 => if isTbx then [rn, rn + 1#5, rn + 2#5, rm, rd] else [rn, rn + 1#5, rn + 2#5, rm]
  | _   => if isTbx then [rn, rn + 1#5, rn + 2#5, rn + 3#5, rm, rd]
           else [rn, rn + 1#5, rn + 2#5, rn + 3#5, rm]

/-- Source SIMD register list for `.simdScalar` (omitting `rd` on non-accumulating forms). -/
@[expose] def simdScalarReadRegs : Arm64.SimdScalarInstr → List (BitVec 5)
  | .shiftImm u _ _ opcode rn rd =>
    if opcode == 0b00010#5 || opcode == 0b00110#5 ||
       (u && (opcode == 0b01000#5 || opcode == 0b01010#5)) then [rd, rn]
    else [rn]
  | .threeSame _ _ rm _ rn _ => [rn, rm]
  | .threeDiff _ rm opcode rn rd => if opcode == 13#4 then [rn, rm] else [rd, rn, rm]
  | .twoRegMisc _ _ opcode rn rd => if opcode == 0b00011#5 then [rd, rn] else [rn]
  | .pairwise _ _ rn _ => [rn]

/-- Whether a `.simdScalar` instruction reads all 128 bits of its source (only 2D pairwise FP). -/
@[expose] def simdScalarNeedsFull128 : Arm64.SimdScalarInstr → Bool
  | .pairwise size _ _ _ => size.getLsbD 0
  | _ => false

/-- Destination SIMD register of a `.simdScalar` instruction. -/
@[expose] def simdScalarDstReg : Arm64.SimdScalarInstr → BitVec 5
  | .shiftImm _ _ _ _ _ rd => rd
  | .threeSame _ _ _ _ _ rd => rd
  | .threeDiff _ _ _ _ rd => rd
  | .twoRegMisc _ _ _ _ rd => rd
  | .pairwise _ _ _ rd => rd

/-- Footprint of `.simdScalar`, using low-8-byte concreteness for all scalar D/S/H/B forms. -/
@[expose] def simdScalarFootprint (op : Arm64.SimdScalarInstr) : PureFootprint :=
  if !Arm64.validSimdScalar op then {}
  else if simdScalarNeedsFull128 op then
    { readVregs := simdScalarReadRegs op
      writeVreg := some (simdScalarDstReg op)
      writeFpsr := true
      orFpsrOnly := true }
  else
    { readVregsLo64 := simdScalarReadRegs op
      writeVreg := some (simdScalarDstReg op)
      writeFpsr := true
      orFpsrOnly := true }

/-- Footprint of `.simdElem`. -/
@[expose] def simdElemFootprint (op : Arm64.SimdElemInstr) : PureFootprint :=
  let (rm, rn, rd) := op.regs
  { readVregs := [rd, rn, rm]
    writeVreg := some rd
    writeFpsr := true
    orFpsrOnly := true }

/-- Footprint of `fpDataProc2`, using low-4/8-byte concreteness for S/D regs. -/
@[expose] def fpDataProc2Footprint (ftype : BitVec 2) (rm : BitVec 5) (opcode : BitVec 4)
    (rn rd : BitVec 5) : PureFootprint :=
  if opcode <= 0b1000#4 then
    if ftype == 0b00#2 then
      { readVregsLo32 := [rn, rm], writeVreg := some rd, writeFpsr := true, orFpsrOnly := true }
    else if ftype == 0b01#2 then
      { readVregsLo64 := [rn, rm], writeVreg := some rd, writeFpsr := true, orFpsrOnly := true }
    else {}
  else {}

/-- Footprint of `fpCompare`, using low-4/8-byte concreteness for S/D regs. -/
@[expose] def fpCompareFootprint (ftype : BitVec 2) (rm : BitVec 5) (op : BitVec 2)
    (rn : BitVec 5) (opcode2 : BitVec 5) : PureFootprint :=
  if op == 0b00#2 &&
      (opcode2 == 0b00000#5 || opcode2 == 0b01000#5 ||
       opcode2 == 0b10000#5 || opcode2 == 0b11000#5) then
    if ftype == 0b00#2 then
      { readVregsLo32 := if opcode2.getLsbD 3 then [rn] else [rn, rm],
        writeFlags := true, writeFpsr := true, orFpsrOnly := true }
    else if ftype == 0b01#2 then
      { readVregsLo64 := if opcode2.getLsbD 3 then [rn] else [rn, rm],
        writeFlags := true, writeFpsr := true, orFpsrOnly := true }
    else {}
  else {}

/-- Footprint of `fpImm`. -/
@[expose] def fpImmFootprint (ftype : BitVec 2) (rd : BitVec 5) : PureFootprint :=
  if ftype == 0b00#2 || ftype == 0b01#2 then { writeVreg := some rd } else {}

/-- Footprint of `fpCondCompare`, using low-4/8-byte concreteness for S/D regs. -/
@[expose] def fpCondCompareFootprint (ftype : BitVec 2) (rm rn : BitVec 5) : PureFootprint :=
  if ftype == 0b00#2 then
    { readVregsLo32 := [rn, rm], readFlags := true, writeFlags := true,
      writeFpsr := true, orFpsrOnly := true }
  else if ftype == 0b01#2 then
    { readVregsLo64 := [rn, rm], readFlags := true, writeFlags := true,
      writeFpsr := true, orFpsrOnly := true }
  else {}

/-- Footprint of `fpCondSelect`, using low-4/8-byte concreteness for S/D regs. -/
@[expose] def fpCondSelectFootprint (ftype : BitVec 2) (rm rn rd : BitVec 5) : PureFootprint :=
  if ftype == 0b00#2 then
    { readVregsLo32 := [rn, rm], writeVreg := some rd, readFlags := true }
  else if ftype == 0b01#2 then
    { readVregsLo64 := [rn, rm], writeVreg := some rd, readFlags := true }
  else {}

/-- Footprint of `fpDataProc3`, using low-4/8-byte concreteness for S/D regs. -/
@[expose] def fpDataProc3Footprint (ftype : BitVec 2) (rm ra rn rd : BitVec 5) : PureFootprint :=
  if ftype == 0b00#2 then
    { readVregsLo32 := [rn, rm, ra], writeVreg := some rd, writeFpsr := true, orFpsrOnly := true }
  else if ftype == 0b01#2 then
    { readVregsLo64 := [rn, rm, ra], writeVreg := some rd, writeFpsr := true, orFpsrOnly := true }
  else {}

/-- Footprint of `simdPermute`, using low-8-byte concreteness when `q = false`. -/
@[expose] def simdPermuteFootprint (q : Bool) (size : BitVec 2) (rm : BitVec 5)
    (opcode : BitVec 3) (rn rd : BitVec 5) : PureFootprint :=
  if (opcode == 0b001#3 || opcode == 0b101#3 || opcode == 0b011#3 || opcode == 0b111#3) &&
      !(size == 0b11#2 && !q) then
    if q then { readVregs := [rn, rm], writeVreg := some rd }
    else { readVregsLo64 := [rn, rm], writeVreg := some rd }
  else if (opcode == 0b010#3 || opcode == 0b110#3) && !(size == 0b11#2 && !q) then
    if q then { readVregs := [rn, rm], writeVreg := some rd }
    else { readVregsLo64 := [rn, rm], writeVreg := some rd }
  else {}

/-- Footprint of `simdExt`. -/
@[expose] def simdExtFootprint (q : Bool) (rm : BitVec 5) (imm4 : BitVec 4) (rn rd : BitVec 5) :
    PureFootprint :=
  if !q && imm4.getLsbD 3 then {}
  else { readVregs := [rn, rm], writeVreg := some rd }

/-- Footprint of `simdDupScalar`. -/
@[expose] def simdDupScalarFootprint (imm5 rn rd : BitVec 5) : PureFootprint :=
  if imm5.extractLsb' 0 4 == 0#4 then {}
  else { readVregs := [rn], writeVreg := some rd }

/-- Footprint of `simdThreeDiff`. -/
@[expose] def simdThreeDiffFootprint (size : BitVec 2) (rm : BitVec 5) (opcode : BitVec 4)
    (rn rd : BitVec 5) : PureFootprint :=
  if !Arm64.validSimdThreeDiff size opcode then {}
  else { readVregs := [rd, rn, rm], writeVreg := some rd }

/-- Compute the exact `PureFootprint` of any pure non-memory AArch64 instruction (covering all 70
    non-memory constructors except `SVC #0`). Returns `none` for `SVC #0` and memory instructions. -/
@[expose] def pureFootprint : Arm64.Instr → Option PureFootprint
  -- Data processing (immediate & register)
  | .adr _ rd _ => some { writeGpr := some rd }
  | .addSubImm _ op rd rn _ _ =>
    some { readGprs := [rn], writeGpr := some rd, writeFlags := fpAddSubSetsFlags op }
  | .logicalImm _ op rd rn _ =>
    some { readGprs := [rn], writeGpr := some rd, writeFlags := fpLogicalSetsFlags op }
  | .moveWide _ op rd _ _ =>
    some { readGprs := if moveWideReadsRd op then [rd] else [], writeGpr := some rd }
  | .bitfield _ _ rd rn _ _ =>
    some { readGprs := [rd, rn], writeGpr := some rd }
  | .extr _ rd rn rm _ =>
    some { readGprs := [rn, rm], writeGpr := some rd }
  | .logicalShift _ op rd rn rm _ _ =>
    some { readGprs := [rn, rm], writeGpr := some rd, writeFlags := fpLogicalSetsFlags op }
  | .addSubShift _ op rd rn rm _ _ =>
    some { readGprs := [rn, rm], writeGpr := some rd, writeFlags := fpAddSubSetsFlags op }
  | .addSubExt _ op rd rn rm _ _ =>
    some { readGprs := [rn, rm], writeGpr := some rd, writeFlags := fpAddSubSetsFlags op }
  | .addSubCarry _ op rd rn rm =>
    some { readGprs := [rn, rm], writeGpr := some rd, readFlags := true,
           writeFlags := fpAddSubSetsFlags op }
  | .condCompareReg _ _ rn rm _ _ =>
    some { readGprs := [rn, rm], readFlags := true, writeFlags := true }
  | .condCompareImm _ _ rn _ _ _ =>
    some { readGprs := [rn], readFlags := true, writeFlags := true }
  | .condSelect _ _ rd rn rm _ =>
    some { readGprs := [rn, rm], writeGpr := some rd, readFlags := true }
  | .dataProc1 _ _ rd rn =>
    some { readGprs := [rn], writeGpr := some rd }
  | .dataProc2 _ _ rd rn rm =>
    some { readGprs := [rn, rm], writeGpr := some rd }
  | .dataProc3 _ _ rd rn rm ra =>
    some { readGprs := [rn, rm, ra], writeGpr := some rd }
  | .crc32 _ _ rd rn rm =>
    some { readGprs := [rn, rm], writeGpr := some rd }
  -- Control flow
  | .b _ => some {}
  | .bl _ => some { writeGpr := some Arm64.Reg.lr }
  | .bCond _ _ => some { readFlags := true }
  | .cbz _ _ rt _ => some { readGprs := [rt] }
  | .tbz _ _ rt _ _ => some { readGprs := [rt] }
  | .br rn => some { readGprs := [rn] }
  | .blr rn => some { readGprs := [rn], writeGpr := some Arm64.Reg.lr }
  | .ret rn => some { readGprs := [rn] }
  -- Misc / Hints / Barriers / System (excluding `SVC #0`)
  | .nop | .hint _ | .barrier _ _ | .prfm _ _ | .prfmLit _ _ | .udf _ => some {}
  | .msrDitImm _ => some { writeDit := true }
  | .sysReg isRead sysreg rt => some (sysRegFootprint isRead sysreg rt)
  | .system isHalt imm =>
    if isHalt || imm != 0#16 then some {} else none
  -- Scalar Floating-Point
  | .fmovGprVec sf ftype rmode opcode rn rd =>
    some (fmovGprVecFootprint sf ftype rmode opcode rn rd)
  | .fpDataProc1 ftype opcode rn rd =>
    some (fpDataProc1Footprint ftype opcode rn rd)
  | .fpDataProc2 ftype rm opcode rn rd =>
    some (fpDataProc2Footprint ftype rm opcode rn rd)
  | .fpCompare ftype rm op rn opcode2 =>
    some (fpCompareFootprint ftype rm op rn opcode2)
  | .fpImm ftype _ rd =>
    some (fpImmFootprint ftype rd)
  | .fpCondCompare ftype rm _ rn _ _ =>
    some (fpCondCompareFootprint ftype rm rn)
  | .fpCondSelect ftype rm _ rn rd =>
    some (fpCondSelectFootprint ftype rm rn rd)
  | .fpDataProc3 ftype _ rm _ ra rn rd =>
    some (fpDataProc3Footprint ftype rm ra rn rd)
  | .fpFixedConv sf ftype rmode opcode scale rn rd =>
    some (fpFixedConvFootprint sf ftype rmode opcode scale rn rd)
  -- AdvSIMD & Cryptographic Extensions
  | .simdImmShift q op immh _ opc rn rd =>
    some (simdImmShiftFootprint q op immh opc rn rd)
  | .simdInsDup q op imm5 imm4 rn rd =>
    some (simdInsDupFootprint q op imm5 imm4 rn rd)
  | .simdThreeSame q u size rm opcode rn rd =>
    some (simdThreeSameFootprint q u size rm opcode rn rd)
  | .simdTwoRegMisc q u size opcode rn rd =>
    some (simdTwoRegMiscFootprint q u size opcode rn rd)
  | .simdAcrossLanes q u size opcode rn rd =>
    some (simdAcrossLanesFootprint q u size opcode rn rd)
  | .simdPermute q size rm opcode rn rd =>
    some (simdPermuteFootprint q size rm opcode rn rd)
  | .simdExt q rm imm4 rn rd =>
    some (simdExtFootprint q rm imm4 rn rd)
  | .simdTbl q rm len isTbx rn rd =>
    if q then some { readVregs := simdTblReadRegs rn rm rd isTbx len, writeVreg := some rd }
    else
      some { readVregs := simdTblTableRegs rn len,
             readVregsLo64 := if isTbx then [rm, rd] else [rm],
             writeVreg := some rd }
  | .simdAddpScalar rn rd =>
    some { readVregs := [rn], writeVreg := some rd }
  | .simdDupScalar imm5 rn rd =>
    some (simdDupScalarFootprint imm5 rn rd)
  | .simdShlScalar _ rn rd =>
    some { readVregsLo64 := [rn], writeVreg := some rd }
  | .simdPmull q _ rm rn rd =>
    if q then some { readVregs := [rn, rm], writeVreg := some rd }
    else some { readVregsLo64 := [rn, rm], writeVreg := some rd }
  | .simdThreeDiff _ _ size rm opcode rn rd =>
    some (simdThreeDiffFootprint size rm opcode rn rd)
  | .aes _ vd vn =>
    some { readVregs := [vd, vn], writeVreg := some vd }
  | .cryptoSha2Reg _ rn rd =>
    some { readVregs := [rd, rn], writeVreg := some rd }
  | .cryptoSha3Reg _ rm rn rd =>
    some { readVregs := [rd, rn, rm], writeVreg := some rd }
  | .cryptoSha512Reg2 rn rd =>
    some { readVregs := [rd, rn], writeVreg := some rd }
  | .cryptoSha512Reg3 _ rm rn rd =>
    some { readVregs := [rd, rn, rm], writeVreg := some rd }
  | .cryptoSha3FourReg _ rm ra rn rd =>
    some { readVregs := [rn, rm, ra], writeVreg := some rd }
  | .cryptoXar rm _ rn rd =>
    some { readVregs := [rn, rm], writeVreg := some rd }
  | .simdFabdScalar is64 rm rn rd =>
    if is64 then
      some { readVregsLo64 := [rn, rm], writeVreg := some rd, writeFpsr := true, orFpsrOnly := true }
    else
      some { readVregsLo32 := [rn, rm], writeVreg := some rd, writeFpsr := true, orFpsrOnly := true }
  | .simdIntToFpScalar _ is64 rn rd =>
    if is64 then
      some { readVregsLo64 := [rn], writeVreg := some rd, writeFpsr := true, orFpsrOnly := true }
    else
      some { readVregsLo32 := [rn], writeVreg := some rd, writeFpsr := true, orFpsrOnly := true }
  | .simdFpToIntScalar _ is64 rn rd =>
    if is64 then
      some { readVregsLo64 := [rn], writeVreg := some rd, writeFpsr := true, orFpsrOnly := true }
    else
      some { readVregsLo32 := [rn], writeVreg := some rd, writeFpsr := true, orFpsrOnly := true }
  | .simdFmulElem2s _ rm rn rd =>
    some { readVregs := [rm], readVregsLo64 := [rn], writeVreg := some rd,
           writeFpsr := true, orFpsrOnly := true }
  | .simdFaddpScalar is64 rn rd =>
    if is64 then
      some { readVregs := [rn], writeVreg := some rd, writeFpsr := true, orFpsrOnly := true }
    else
      some { readVregsLo64 := [rn], writeVreg := some rd, writeFpsr := true, orFpsrOnly := true }
  | .simdElem op =>
    some (simdElemFootprint op)
  | .simdScalar op =>
    some (simdScalarFootprint op)
  | _ => none

/-! ## 2. Tier 2 Footprint Congruence & `evalPureFallbackPartial` -/

/-- Agreement between two architectural states `s1` and `s2` on all inputs read by `fp`. -/
@[expose] def FootprintAgrees (fp : PureFootprint) (s1 s2 : Arm64.State) : Prop :=
  s1.status = s2.status ∧
  s1.pc = s2.pc ∧
  s1.sp = s2.sp ∧
  s1.tpidrEl0 = s2.tpidrEl0 ∧
  (fp.readDit = true → s1.dit = s2.dit) ∧
  (∀ r ∈ fp.readGprs, s1.readReg64 r = s2.readReg64 r) ∧
  (∀ v ∈ fp.readVregs, s1.readVReg128 v = s2.readVReg128 v) ∧
  (fp.readFlags = true → s1.pstate = s2.pstate) ∧
  (fp.readFpsr = true → s1.fpsr = s2.fpsr) ∧
  (∀ r ∈ fp.readGprsLo32, s1.readReg32 r = s2.readReg32 r) ∧
  (∀ v ∈ fp.readVregsLo64, s1.readVReg64 v = s2.readVReg64 v) ∧
  (∀ v ∈ fp.readVregsLo32, s1.readVReg32 v = s2.readVReg32 v)

/-- Patch optional GPR target from `s1'` onto `s2`. -/
@[expose] def patchGpr (s1' s2 : Arm64.State) : Option Arm64.Reg → Arm64.State
  | none => s2
  | some r => s2.writeReg64 r (s1'.readReg64 r)

/-- Patch optional SIMD/FP register target from `s1'` onto `s2`. -/
@[expose] def patchVreg (s1' s2 : Arm64.State) : Option (BitVec 5) → Arm64.State
  | none => s2
  | some v => s2.writeVReg128 v (s1'.readVReg128 v)

/-- Apply all non-`orFpsrOnly` targets of `fp` from `s1'` onto `s2`. -/
@[expose] def patchFootprint (fp : PureFootprint) (s1' s2 : Arm64.State) : Arm64.State :=
  let t1 := patchGpr s1' s2 fp.writeGpr
  let t2 := patchVreg s1' t1 fp.writeVreg
  let t3 := if fp.writeFlags then t2.setPState s1'.pstate else t2
  let t4 := if fp.writeFpsr && !fp.orFpsrOnly then t3.setFpsr s1'.fpsr else t3
  let t5 := if fp.writeTpidr then { t4 with tpidrEl0 := s1'.tpidrEl0 } else t4
  let t6 := if fp.writeDit then t5.setDit s1'.dit else t5
  (t6.setPC s1'.pc).setStatus s1'.status

/-- Post-state relation proved by `execInstPure_pureFootprint_sound`: `s2'` is uniquely determined
    by patching `fp`'s targets from `s1'` onto `s2` (with sticky `fpsr` updated independently when
    `orFpsrOnly = true`), and memory is untouched. -/
@[expose] def FootprintPost (fp : PureFootprint) (s1 s2 s1' s2' : Arm64.State) : Prop :=
  s2' = (if fp.writeFpsr && fp.orFpsrOnly then
           { (patchFootprint fp s1' s2).setFpsr s2'.fpsr with sve := s2'.sve }
         else
           { patchFootprint fp s1' s2 with sve := s2'.sve }) ∧
  (fp.writeFpsr = true → fp.orFpsrOnly = true → s1.fpsr = s2.fpsr → s1'.fpsr = s2'.fpsr) ∧
  s2'.mem = s2.mem

private theorem readReg64_writeReg64_self (s : Arm64.State) (r : Arm64.Reg) (v : BitVec 64) :
    s.writeReg64 r ((s.writeReg64 r v).readReg64 r) = s.writeReg64 r v := by
  cases r with
  | gpr idx =>
    by_cases h31 : idx = 31#5
    · subst h31; simp [Arm64.CpuState.writeReg64]
    · have hb : (idx == 31#5) = false := beq_eq_false_iff_ne.mpr h31
      simp [Arm64.CpuState.writeReg64, Arm64.CpuState.readReg64, hb, Arm64.RegFile.read,
        Arm64.RegFile.write]
  | sp => simp [Arm64.CpuState.writeReg64, Arm64.CpuState.readReg64]
  | xzr => simp [Arm64.CpuState.writeReg64]

private theorem writeReg64_readReg64_eq (s1 s2 : Arm64.State) (r : Arm64.Reg) (v : BitVec 64) :
    s2.writeReg64 r ((s1.writeReg64 r v).readReg64 r) = s2.writeReg64 r v := by
  cases r with
  | gpr idx =>
    by_cases h31 : idx = 31#5
    · subst h31; simp [Arm64.CpuState.writeReg64]
    · have hb : (idx == 31#5) = false := beq_eq_false_iff_ne.mpr h31
      simp [Arm64.CpuState.writeReg64, Arm64.CpuState.readReg64, hb, Arm64.RegFile.read,
        Arm64.RegFile.write]
  | sp => simp [Arm64.CpuState.writeReg64, Arm64.CpuState.readReg64]
  | xzr => simp [Arm64.CpuState.writeReg64]

private theorem writeReg64_self_read (s : Arm64.State) (r : Arm64.Reg) :
    s.writeReg64 r (s.readReg64 r) = s := by
  cases r with
  | gpr idx =>
    by_cases h31 : idx = 31#5
    · subst h31; simp [Arm64.CpuState.writeReg64]
    · have hb : (idx == 31#5) = false := beq_eq_false_iff_ne.mpr h31
      apply Arm64.CpuState.ext <;> simp [Arm64.CpuState.writeReg64, Arm64.CpuState.readReg64, hb]
      apply Arm64.RegFile.ext
      funext i
      by_cases hi : i = idx
      · subst hi; simp [Arm64.RegFile.write, Arm64.RegFile.read]
      · simp [Arm64.RegFile.write, hi]
  | sp => apply Arm64.CpuState.ext <;> simp [Arm64.CpuState.writeReg64, Arm64.CpuState.readReg64]
  | xzr => rfl

private theorem writeVReg128_readVReg128_eq (s1 s2 : Arm64.State) (rd : BitVec 5) (v : BitVec 128) :
    s2.writeVReg128 rd ((s1.writeVReg128 rd v).readVReg128 rd) = s2.writeVReg128 rd v := by
  simp [Arm64.CpuState.writeVReg128, Arm64.CpuState.readVReg128, Arm64.VRegFile.read,
    Arm64.VRegFile.write]

private theorem vregFile_write_self_read (vf : Arm64.VRegFile) (rd : BitVec 5) :
    vf.write rd (vf.read rd) = vf := by
  apply Arm64.VRegFile.ext
  funext i
  by_cases hi : i = rd
  · subst hi; simp [Arm64.VRegFile.write, Arm64.VRegFile.read]
  · simp [Arm64.VRegFile.write, hi]

private theorem readReg32_congr {s1 s2 : Arm64.State} {r : Arm64.Reg}
    (h : s1.readReg64 r = s2.readReg64 r) : s1.readReg32 r = s2.readReg32 r := by
  simp [Arm64.CpuState.readReg32, h]

private theorem readReg_congr {s1 s2 : Arm64.State} {w : Arm64.Width} {r : Arm64.Reg}
    (h : s1.readReg64 r = s2.readReg64 r) : s1.readReg w r = s2.readReg w r := by
  cases w <;> simp [Arm64.CpuState.readReg, Arm64.CpuState.readReg32, h]

private theorem readVReg64_congr {s1 s2 : Arm64.State} {v : BitVec 5}
    (h : s1.readVReg128 v = s2.readVReg128 v) : s1.readVReg64 v = s2.readVReg64 v := by
  simp [Arm64.CpuState.readVReg64, h]

private theorem readVReg32_congr {s1 s2 : Arm64.State} {v : BitVec 5}
    (h : s1.readVReg128 v = s2.readVReg128 v) : s1.readVReg32 v = s2.readVReg32 v := by
  simp [Arm64.CpuState.readVReg32, h]

private theorem readVReg16_congr_lo32 {s1 s2 : Arm64.State} {v : BitVec 5}
    (h : s1.readVReg32 v = s2.readVReg32 v) : s1.readVReg16 v = s2.readVReg16 v := by
  ext i hi
  have h' := congrArg (fun x : BitVec 32 => x.getLsbD i) h
  have hi32 : i < 32 := by omega
  simpa [Arm64.CpuState.readVReg16, Arm64.CpuState.readVReg32, hi, hi32] using h'

private theorem fpPost_setPC {s1 s2 : Arm64.State} (hst : s1.status = s2.status)
    {rg rg32 : List Arm64.Reg} {rv rv64 rv32 : List (BitVec 5)} {rf rfp : Bool} (pc' : BitVec 64) :
    FootprintPost { readGprs := rg, readGprsLo32 := rg32, readVregs := rv, readVregsLo64 := rv64,
                    readVregsLo32 := rv32, readFlags := rf, readFpsr := rfp }
      s1 s2 (s1.setPC pc') (s2.setPC pc') := by
  refine ⟨?_, fun h => Bool.noConfusion h, rfl⟩
  apply Arm64.CpuState.ext <;> simp [patchFootprint, patchGpr, patchVreg,
    Arm64.CpuState.setPC, Arm64.CpuState.setStatus, hst]

private theorem fpPost_advancePC {s1 s2 : Arm64.State} (hst : s1.status = s2.status)
    (hpc : s1.pc = s2.pc) {rg rg32 : List Arm64.Reg} {rv rv64 rv32 : List (BitVec 5)}
    {rf rfp : Bool} :
    FootprintPost { readGprs := rg, readGprsLo32 := rg32, readVregs := rv, readVregsLo64 := rv64,
                    readVregsLo32 := rv32, readFlags := rf, readFpsr := rfp }
      s1 s2 s1.advancePC s2.advancePC := by
  simpa [Arm64.CpuState.advancePC, Arm64.CpuState.setPC, hpc] using
    fpPost_setPC (s1 := s1) (s2 := s2) hst (rg := rg) (rg32 := rg32) (rv := rv)
      (rv64 := rv64) (rv32 := rv32) (rf := rf) (rfp := rfp) (s2.pc + 4#64)

private theorem fpPost_setStatus {s1 s2 : Arm64.State} (hpc : s1.pc = s2.pc)
    {rg rg32 : List Arm64.Reg} {rv rv64 rv32 : List (BitVec 5)} {rf rfp : Bool}
    (st : AsmCore.ExecStatus) :
    FootprintPost { readGprs := rg, readGprsLo32 := rg32, readVregs := rv, readVregsLo64 := rv64,
                    readVregsLo32 := rv32, readFlags := rf, readFpsr := rfp }
      s1 s2 { s1 with status := st } { s2 with status := st } := by
  refine ⟨?_, fun h => Bool.noConfusion h, rfl⟩
  apply Arm64.CpuState.ext <;> simp [patchFootprint, patchGpr, patchVreg,
    Arm64.CpuState.setPC, Arm64.CpuState.setStatus, hpc]

private theorem fpPost_writeReg64_setPC {s1 s2 : Arm64.State} (hst : s1.status = s2.status)
    {rg rg32 : List Arm64.Reg} {rv rv64 rv32 : List (BitVec 5)} {rf rfp rdt : Bool}
    (rd : Arm64.Reg) (v pc' : BitVec 64) :
    FootprintPost { readGprs := rg, readGprsLo32 := rg32, writeGpr := some rd, readVregs := rv,
                    readVregsLo64 := rv64, readVregsLo32 := rv32,
                    readFlags := rf, readFpsr := rfp, readDit := rdt }
      s1 s2 ((s1.writeReg64 rd v).setPC pc') ((s2.writeReg64 rd v).setPC pc') := by
  refine ⟨?_, fun h => Bool.noConfusion h, rfl⟩
  simp only [patchFootprint, patchGpr, patchVreg, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
  have hread : ((s1.writeReg64 rd v).setPC pc').readReg64 rd = (s1.writeReg64 rd v).readReg64 rd := by
    cases rd <;> rfl
  rw [hread, writeReg64_readReg64_eq]
  apply Arm64.CpuState.ext <;> simp [Arm64.CpuState.writeReg64, Arm64.CpuState.setPC,
    Arm64.CpuState.setStatus, hst]

private theorem fpPost_writeReg64_advancePC {s1 s2 : Arm64.State} (hst : s1.status = s2.status)
    (hpc : s1.pc = s2.pc) {rg rg32 : List Arm64.Reg} {rv rv64 rv32 : List (BitVec 5)}
    {rf rfp rdt : Bool} (rd : Arm64.Reg) (v : BitVec 64) :
    FootprintPost { readGprs := rg, readGprsLo32 := rg32, writeGpr := some rd, readVregs := rv,
                    readVregsLo64 := rv64, readVregsLo32 := rv32,
                    readFlags := rf, readFpsr := rfp, readDit := rdt }
      s1 s2 (s1.writeReg64 rd v).advancePC (s2.writeReg64 rd v).advancePC := by
  have hpc1 : (s1.writeReg64 rd v).pc = s2.pc := hpc
  have hpc2 : (s2.writeReg64 rd v).pc = s2.pc := rfl
  simpa [Arm64.CpuState.advancePC, Arm64.CpuState.setPC, hpc1, hpc2] using
    fpPost_writeReg64_setPC (s1 := s1) (s2 := s2) hst (rg := rg) (rg32 := rg32) (rv := rv)
      (rv64 := rv64) (rv32 := rv32) (rf := rf) (rfp := rfp) (rdt := rdt) rd v (s2.pc + 4#64)

private theorem fpPost_writeReg_advancePC {s1 s2 : Arm64.State} (hst : s1.status = s2.status)
    (hpc : s1.pc = s2.pc) {rg rg32 : List Arm64.Reg} {rv rv64 rv32 : List (BitVec 5)}
    {rf rfp : Bool} (w : Arm64.Width) (rd : Arm64.Reg) (v : BitVec 64) :
    FootprintPost { readGprs := rg, readGprsLo32 := rg32, writeGpr := some rd, readVregs := rv,
                    readVregsLo64 := rv64, readVregsLo32 := rv32, readFlags := rf, readFpsr := rfp }
      s1 s2 (s1.writeReg w rd v).advancePC (s2.writeReg w rd v).advancePC := by
  unfold Arm64.CpuState.writeReg
  exact fpPost_writeReg64_advancePC hst hpc rd _

private theorem fpPost_writeReg32_advancePC {s1 s2 : Arm64.State} (hst : s1.status = s2.status)
    (hpc : s1.pc = s2.pc) {rg rg32 : List Arm64.Reg} {rv rv64 rv32 : List (BitVec 5)}
    {rf rfp : Bool} (rd : Arm64.Reg) (v : BitVec 32) :
    FootprintPost { readGprs := rg, readGprsLo32 := rg32, writeGpr := some rd, readVregs := rv,
                    readVregsLo64 := rv64, readVregsLo32 := rv32, readFlags := rf, readFpsr := rfp }
      s1 s2 (s1.writeReg32 rd v).advancePC (s2.writeReg32 rd v).advancePC :=
  fpPost_writeReg64_advancePC hst hpc rd (v.zeroExtend 64)

private theorem fpPost_writeReg_optPState_advancePC {s1 s2 : Arm64.State}
    (hst : s1.status = s2.status) (hpc : s1.pc = s2.pc)
    {rg : List Arm64.Reg} {rf : Bool} (wf : Bool)
    (w : Arm64.Width) (rd : Arm64.Reg) (v : BitVec 64) (optPs : Option Arm64.PState)
    (hwf : optPs.isSome = wf) :
    FootprintPost { readGprs := rg, writeGpr := some rd, readFlags := rf, writeFlags := wf }
      s1 s2
      (match optPs with | some ps => (s1.writeReg w rd v).setPState ps | none => s1.writeReg w rd v).advancePC
      (match optPs with | some ps => (s2.writeReg w rd v).setPState ps | none => s2.writeReg w rd v).advancePC := by
  cases optPs with
  | none =>
    simp only [Option.isSome_none] at hwf
    subst hwf
    exact fpPost_writeReg_advancePC hst hpc w rd v
  | some ps =>
    simp only [Option.isSome_some] at hwf
    subst hwf
    refine ⟨?_, fun h => Bool.noConfusion h, rfl⟩
    simp only [patchFootprint, patchGpr, patchVreg, ↓reduceIte, Bool.false_and, Bool.false_eq_true]
    have hread : ((s1.writeReg w rd v).setPState ps).advancePC.readReg64 rd =
        (s1.writeReg w rd v).readReg64 rd := by
      cases rd <;> rfl
    rw [hread]
    unfold Arm64.CpuState.writeReg
    rw [writeReg64_readReg64_eq]
    apply Arm64.CpuState.ext <;> simp [Arm64.CpuState.writeReg64, Arm64.CpuState.advancePC,
      Arm64.CpuState.setPC, Arm64.CpuState.setPState, Arm64.CpuState.setStatus, hst, hpc]

private theorem fpPost_setPState_advancePC {s1 s2 : Arm64.State} (hst : s1.status = s2.status)
    (hpc : s1.pc = s2.pc) {rg : List Arm64.Reg} {rf : Bool} (p' : Arm64.PState) :
    FootprintPost { readGprs := rg, readFlags := rf, writeFlags := true }
      s1 s2 (s1.setPState p').advancePC (s2.setPState p').advancePC := by
  refine ⟨?_, fun h => Bool.noConfusion h, rfl⟩
  apply Arm64.CpuState.ext <;> simp [patchFootprint, patchGpr, patchVreg,
    Arm64.CpuState.advancePC, Arm64.CpuState.setPC, Arm64.CpuState.setPState,
    Arm64.CpuState.setStatus, hst, hpc]

private theorem fpPost_writeVReg128_advancePC {s1 s2 : Arm64.State}
    (hst : s1.status = s2.status) (hpc : s1.pc = s2.pc)
    {rg rg32 : List Arm64.Reg} {rv rv64 rv32 : List (BitVec 5)} {rf : Bool}
    (rd : BitVec 5) (v : BitVec 128) :
    FootprintPost { readGprs := rg, readGprsLo32 := rg32, readVregs := rv, readVregsLo64 := rv64,
                    readVregsLo32 := rv32, writeVreg := some rd, readFlags := rf }
      s1 s2 (s1.writeVReg128 rd v).advancePC (s2.writeVReg128 rd v).advancePC := by
  refine ⟨?_, fun h => Bool.noConfusion h, rfl⟩
  simp only [patchFootprint, patchGpr, patchVreg, Bool.false_eq_true, ↓reduceIte, Bool.false_and]
  have hread : (s1.writeVReg128 rd v).advancePC.readVReg128 rd =
      (s1.writeVReg128 rd v).readVReg128 rd := rfl
  rw [hread, writeVReg128_readVReg128_eq]
  apply Arm64.CpuState.ext <;> simp [Arm64.CpuState.writeVReg128, Arm64.CpuState.advancePC,
    Arm64.CpuState.setPC, Arm64.CpuState.setStatus, hst, hpc]

private theorem fpPost_writeVReg64_advancePC {s1 s2 : Arm64.State}
    (hst : s1.status = s2.status) (hpc : s1.pc = s2.pc)
    {rg rg32 : List Arm64.Reg} {rv rv64 rv32 : List (BitVec 5)} {rf : Bool}
    (rd : BitVec 5) (v : BitVec 64) :
    FootprintPost { readGprs := rg, readGprsLo32 := rg32, readVregs := rv, readVregsLo64 := rv64,
                    readVregsLo32 := rv32, writeVreg := some rd, readFlags := rf }
      s1 s2 (s1.writeVReg64 rd v).advancePC (s2.writeVReg64 rd v).advancePC :=
  fpPost_writeVReg128_advancePC hst hpc rd (v.zeroExtend 128)

private theorem fpPost_writeVReg32_advancePC {s1 s2 : Arm64.State}
    (hst : s1.status = s2.status) (hpc : s1.pc = s2.pc)
    {rg rg32 : List Arm64.Reg} {rv rv64 rv32 : List (BitVec 5)} {rf : Bool}
    (rd : BitVec 5) (v : BitVec 32) :
    FootprintPost { readGprs := rg, readGprsLo32 := rg32, readVregs := rv, readVregsLo64 := rv64,
                    readVregsLo32 := rv32, writeVreg := some rd, readFlags := rf }
      s1 s2 (s1.writeVReg32 rd v).advancePC (s2.writeVReg32 rd v).advancePC :=
  fpPost_writeVReg128_advancePC hst hpc rd (v.zeroExtend 128)

private theorem fpPost_writeVReg128_orFpsr_advancePC {s1 s2 : Arm64.State}
    (hst : s1.status = s2.status) (hpc : s1.pc = s2.pc)
    {rg rg32 : List Arm64.Reg} {rv rv64 rv32 : List (BitVec 5)}
    (rd : BitVec 5) (v : BitVec 128) (fl : BitVec 32) :
    FootprintPost { readGprs := rg, readGprsLo32 := rg32, readVregs := rv, readVregsLo64 := rv64,
                    readVregsLo32 := rv32, writeVreg := some rd,
                    writeFpsr := true, orFpsrOnly := true }
      s1 s2 ((s1.writeVReg128 rd v).orFpsr fl).advancePC
      ((s2.writeVReg128 rd v).orFpsr fl).advancePC := by
  refine ⟨?_, ?_, rfl⟩
  · simp only [patchFootprint, patchGpr, patchVreg, Bool.and_self, Bool.not_true, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte]
    have hread : ((s1.writeVReg128 rd v).orFpsr fl).advancePC.readVReg128 rd =
        (s1.writeVReg128 rd v).readVReg128 rd := rfl
    rw [hread, writeVReg128_readVReg128_eq]
    apply Arm64.CpuState.ext <;> simp [Arm64.CpuState.writeVReg128, Arm64.CpuState.advancePC,
      Arm64.CpuState.setPC, Arm64.CpuState.orFpsr, Arm64.CpuState.setFpsr,
      Arm64.CpuState.setStatus, hst, hpc]
  · intro _ _ hfp
    simp [Arm64.CpuState.advancePC, Arm64.CpuState.orFpsr, Arm64.CpuState.writeVReg128, hfp]

private theorem fpPost_writeVReg64_orFpsr_advancePC {s1 s2 : Arm64.State}
    (hst : s1.status = s2.status) (hpc : s1.pc = s2.pc)
    {rg rg32 : List Arm64.Reg} {rv rv64 rv32 : List (BitVec 5)}
    (rd : BitVec 5) (v : BitVec 64) (fl : BitVec 32) :
    FootprintPost { readGprs := rg, readGprsLo32 := rg32, readVregs := rv, readVregsLo64 := rv64,
                    readVregsLo32 := rv32, writeVreg := some rd,
                    writeFpsr := true, orFpsrOnly := true }
      s1 s2 ((s1.writeVReg64 rd v).orFpsr fl).advancePC
      ((s2.writeVReg64 rd v).orFpsr fl).advancePC :=
  fpPost_writeVReg128_orFpsr_advancePC hst hpc rd (v.zeroExtend 128) fl

private theorem fpPost_writeVReg32_orFpsr_advancePC {s1 s2 : Arm64.State}
    (hst : s1.status = s2.status) (hpc : s1.pc = s2.pc)
    {rg rg32 : List Arm64.Reg} {rv rv64 rv32 : List (BitVec 5)}
    (rd : BitVec 5) (v : BitVec 32) (fl : BitVec 32) :
    FootprintPost { readGprs := rg, readGprsLo32 := rg32, readVregs := rv, readVregsLo64 := rv64,
                    readVregsLo32 := rv32, writeVreg := some rd,
                    writeFpsr := true, orFpsrOnly := true }
      s1 s2 ((s1.writeVReg32 rd v).orFpsr fl).advancePC
      ((s2.writeVReg32 rd v).orFpsr fl).advancePC :=
  fpPost_writeVReg128_orFpsr_advancePC hst hpc rd (v.zeroExtend 128) fl

private theorem fpPost_writeVReg16_orFpsr_advancePC {s1 s2 : Arm64.State}
    (hst : s1.status = s2.status) (hpc : s1.pc = s2.pc)
    {rg rg32 : List Arm64.Reg} {rv rv64 rv32 : List (BitVec 5)}
    (rd : BitVec 5) (v : BitVec 16) (fl : BitVec 32) :
    FootprintPost { readGprs := rg, readGprsLo32 := rg32, readVregs := rv, readVregsLo64 := rv64,
                    readVregsLo32 := rv32, writeVreg := some rd,
                    writeFpsr := true, orFpsrOnly := true }
      s1 s2 ((s1.writeVReg16 rd v).orFpsr fl).advancePC
      ((s2.writeVReg16 rd v).orFpsr fl).advancePC :=
  fpPost_writeVReg128_orFpsr_advancePC hst hpc rd (v.zeroExtend 128) fl

private theorem fpPost_writeReg64_orFpsr_advancePC {s1 s2 : Arm64.State}
    (hst : s1.status = s2.status) (hpc : s1.pc = s2.pc)
    {rg rg32 : List Arm64.Reg} {rv rv64 rv32 : List (BitVec 5)}
    (rd : Arm64.Reg) (v : BitVec 64) (fl : BitVec 32) :
    FootprintPost { readGprs := rg, readGprsLo32 := rg32, writeGpr := some rd, readVregs := rv,
                    readVregsLo64 := rv64, readVregsLo32 := rv32,
                    writeFpsr := true, orFpsrOnly := true }
      s1 s2 ((s1.writeReg64 rd v).orFpsr fl).advancePC
      ((s2.writeReg64 rd v).orFpsr fl).advancePC := by
  refine ⟨?_, ?_, rfl⟩
  · simp only [patchFootprint, patchGpr, patchVreg, Bool.and_self, Bool.not_true, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte]
    have hread : ((s1.writeReg64 rd v).orFpsr fl).advancePC.readReg64 rd =
        (s1.writeReg64 rd v).readReg64 rd := by
      cases rd <;> rfl
    rw [hread, writeReg64_readReg64_eq]
    apply Arm64.CpuState.ext <;> simp [Arm64.CpuState.writeReg64, Arm64.CpuState.advancePC,
      Arm64.CpuState.setPC, Arm64.CpuState.orFpsr, Arm64.CpuState.setFpsr,
      Arm64.CpuState.setStatus, hst, hpc]
  · intro _ _ hfp
    simp [Arm64.CpuState.advancePC, Arm64.CpuState.orFpsr, Arm64.CpuState.writeReg64, hfp]

private theorem fpPost_writeReg32_orFpsr_advancePC {s1 s2 : Arm64.State}
    (hst : s1.status = s2.status) (hpc : s1.pc = s2.pc)
    {rg rg32 : List Arm64.Reg} {rv rv64 rv32 : List (BitVec 5)}
    (rd : Arm64.Reg) (v : BitVec 32) (fl : BitVec 32) :
    FootprintPost { readGprs := rg, readGprsLo32 := rg32, writeGpr := some rd, readVregs := rv,
                    readVregsLo64 := rv64, readVregsLo32 := rv32,
                    writeFpsr := true, orFpsrOnly := true }
      s1 s2 ((s1.writeReg32 rd v).orFpsr fl).advancePC
      ((s2.writeReg32 rd v).orFpsr fl).advancePC :=
  fpPost_writeReg64_orFpsr_advancePC hst hpc rd (v.zeroExtend 64) fl

private theorem fpPost_setPState_orFpsr_advancePC {s1 s2 : Arm64.State}
    (hst : s1.status = s2.status) (hpc : s1.pc = s2.pc)
    {rv rv64 rv32 : List (BitVec 5)} {rf : Bool} (p' : Arm64.PState) (fl : BitVec 32) :
    FootprintPost { readVregs := rv, readVregsLo64 := rv64, readVregsLo32 := rv32,
                    readFlags := rf, writeFlags := true,
                    writeFpsr := true, orFpsrOnly := true }
      s1 s2 ((s1.setPState p').orFpsr fl).advancePC
      ((s2.setPState p').orFpsr fl).advancePC := by
  refine ⟨?_, ?_, rfl⟩
  · apply Arm64.CpuState.ext <;> simp [patchFootprint, patchGpr, patchVreg,
      Arm64.CpuState.advancePC, Arm64.CpuState.setPC, Arm64.CpuState.setPState,
      Arm64.CpuState.orFpsr, Arm64.CpuState.setFpsr, Arm64.CpuState.setStatus, hst, hpc]
  · intro _ _ hfp
    simp [Arm64.CpuState.advancePC, Arm64.CpuState.orFpsr, Arm64.CpuState.setPState, hfp]

private theorem fpPost_applySimdResult {s1 s2 : Arm64.State}
    (hst : s1.status = s2.status) (hpc : s1.pc = s2.pc)
    {rv : List (BitVec 5)} (rd : BitVec 5)
    (hrd : s1.readVReg128 rd = s2.readVReg128 rd)
    (r : Except String (BitVec 128)) :
    FootprintPost { readVregs := rv, writeVreg := some rd }
      s1 s2 (Arm64.applySimdResult s1 rd r) (Arm64.applySimdResult s2 rd r) := by
  cases r with
  | ok res => exact fpPost_writeVReg128_advancePC hst hpc rd res
  | error msg =>
    refine ⟨?_, fun h => Bool.noConfusion h, rfl⟩
    simp only [Arm64.applySimdResult, patchFootprint, patchGpr, patchVreg,
      Bool.false_eq_true, ↓reduceIte, Bool.false_and]
    have hread : ({ s1 with status := .Exception msg } : Arm64.State).readVReg128 rd =
        s2.readVReg128 rd := hrd
    rw [hread]
    apply Arm64.CpuState.ext <;> simp [Arm64.CpuState.writeVReg128, Arm64.CpuState.readVReg128,
      Arm64.CpuState.setPC, Arm64.CpuState.setStatus, vregFile_write_self_read, hpc]

private theorem fpPost_applySimdSatResult_ok {s1 s2 : Arm64.State}
    (hst : s1.status = s2.status) (hpc : s1.pc = s2.pc)
    {rv rv64 rv32 : List (BitVec 5)} (rd : BitVec 5)
    (res : BitVec 128) (satFlags : Option (BitVec 32)) :
    FootprintPost { readVregs := rv, readVregsLo64 := rv64, readVregsLo32 := rv32,
                    writeVreg := some rd, writeFpsr := true, orFpsrOnly := true }
      s1 s2 (Arm64.applySimdSatResult s1 rd (.ok res) satFlags)
      (Arm64.applySimdSatResult s2 rd (.ok res) satFlags) := by
  cases satFlags with
  | none =>
    refine ⟨?_, ?_, rfl⟩
    · simp only [Arm64.applySimdSatResult, patchFootprint, patchGpr, patchVreg,
        Bool.and_self, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      have hread : (s1.writeVReg128 rd res).advancePC.readVReg128 rd =
          (s1.writeVReg128 rd res).readVReg128 rd := rfl
      rw [hread, writeVReg128_readVReg128_eq]
      apply Arm64.CpuState.ext <;> simp [Arm64.CpuState.writeVReg128, Arm64.CpuState.advancePC,
        Arm64.CpuState.setPC, Arm64.CpuState.setFpsr, Arm64.CpuState.setStatus, hst, hpc]
    · intro _ _ hfp; exact hfp
  | some fl => exact fpPost_writeVReg128_orFpsr_advancePC hst hpc rd res fl

private theorem fpPost_applySimdSatResult {s1 s2 : Arm64.State}
    (hst : s1.status = s2.status) (hpc : s1.pc = s2.pc)
    {rv : List (BitVec 5)} (rd : BitVec 5)
    (hrd : s1.readVReg128 rd = s2.readVReg128 rd)
    (r : Except String (BitVec 128)) (satFlags : Option (BitVec 32)) :
    FootprintPost { readVregs := rv, writeVreg := some rd, writeFpsr := true, orFpsrOnly := true }
      s1 s2 (Arm64.applySimdSatResult s1 rd r satFlags)
      (Arm64.applySimdSatResult s2 rd r satFlags) := by
  cases r with
  | ok res => exact fpPost_applySimdSatResult_ok hst hpc rd res satFlags
  | error msg =>
    refine ⟨?_, ?_, rfl⟩
    · simp only [Arm64.applySimdSatResult, patchFootprint, patchGpr, patchVreg,
        Bool.and_self, Bool.not_true, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
      have hread : ({ s1 with status := .Exception msg } : Arm64.State).readVReg128 rd =
          s2.readVReg128 rd := hrd
      rw [hread]
      apply Arm64.CpuState.ext <;> simp [Arm64.CpuState.writeVReg128, Arm64.CpuState.readVReg128,
        Arm64.CpuState.setPC, Arm64.CpuState.setFpsr, Arm64.CpuState.setStatus,
        vregFile_write_self_read, hpc]
    · intro _ _ hfp; exact hfp

/-! ### Low-64 / Low-32 BitVec & SIMD Congruence Helpers -/

private theorem bv128_mask_getLsbD {n k : Nat} (hn : n ≤ 64) (_hk : k < 128) :
    ((1#128 <<< n) - 1#128 : BitVec 128).getLsbD k = decide (k < n) := by
  have h2_128 : 2 ^ 128 = 340282366920938463463374607431768211456 := rfl
  have h2_64 : 2 ^ 64 = 18446744073709551616 := rfl
  have hle64 : 2 ^ n ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) hn
  have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hlt128 : 2 ^ n < 2 ^ 128 := by omega
  have hpow : ((1#128 <<< n) - 1#128 : BitVec 128) = BitVec.ofNat 128 (2 ^ n - 1) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
    have h1 : 1 % 2 ^ 128 = 1 := by decide
    rw [h1, Nat.one_mul, Nat.mod_eq_of_lt hlt128, Nat.mod_eq_of_lt (show 2 ^ n - 1 < 2 ^ 128 by omega)]
    have heq : 2 ^ 128 - 1 + 2 ^ n = (2 ^ n - 1) + 2 ^ 128 := by omega
    rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  rw [hpow]
  simp only [BitVec.getLsbD, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show 2 ^ n - 1 < 2 ^ 128 by omega),
    Nat.testBit_eq_decide_div_mod_eq]
  by_cases hke : k < n
  · simp only [hke, decide_true]
    have hp : 2 ^ n = 2 ^ k * 2 ^ (n - k) := by rw [← Nat.pow_add]; congr 1; omega
    have h2k : 0 < 2 ^ k := Nat.two_pow_pos k
    have hdiv : (2 ^ n - 1) / 2 ^ k = 2 ^ (n - k) - 1 := by
      have h1 : 2 ^ n - 1 = 2 ^ k * (2 ^ (n - k) - 1) + (2 ^ k - 1) := by
        rw [Nat.mul_sub, Nat.mul_one, ← hp]
        have := Nat.two_pow_pos (n - k)
        have hle : 2 ^ k ≤ 2 ^ n := Nat.pow_le_pow_right (by omega) (by omega)
        omega
      rw [h1, Nat.mul_add_div h2k, Nat.div_eq_of_lt (by omega), Nat.add_zero]
    rw [hdiv]
    have heven : 2 ^ (n - k) % 2 = 0 := by
      have h1 : n - k = (n - k - 1) + 1 := by omega
      rw [h1, Nat.pow_succ]; omega
    have hge2 : 2 ≤ 2 ^ (n - k) := by
      have := Nat.pow_le_pow_right (n := 2) (by omega) (show 1 ≤ n - k by omega); omega
    simp [show (2 ^ (n - k) - 1) % 2 = 1 by omega]
  · simp only [hke, decide_false]
    have hpow2 : 2 ^ n ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) (by omega)
    have hdiv : (2 ^ n - 1) / 2 ^ k = 0 := Nat.div_eq_of_lt (by omega)
    simp [hdiv]

private theorem bv128_trunc64_and (a b : BitVec 128) :
    (a &&& b).truncate 64 = a.truncate 64 &&& b.truncate 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [BitVec.truncate, hk]

private theorem bv128_trunc64_or (a b : BitVec 128) :
    (a ||| b).truncate 64 = a.truncate 64 ||| b.truncate 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [BitVec.truncate, hk]

private theorem bv128_trunc64_xor (a b : BitVec 128) :
    (a ^^^ b).truncate 64 = a.truncate 64 ^^^ b.truncate 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [BitVec.truncate, hk]

private theorem bv128_trunc64_not (a : BitVec 128) :
    (~~~a).truncate 64 = ~~~(a.truncate 64) := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk; simp [BitVec.truncate, hk]

private theorem bv128_extractLsb'_eq_of_trunc64 {v1 v2 : BitVec 128}
    (ht : v1.truncate 64 = v2.truncate 64) {start len : Nat} (hb : start + len ≤ 64) :
    v1.extractLsb' start len = v2.extractLsb' start len := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_extractLsb', hk, decide_true, Bool.true_and]
  have h1 := congrArg (fun x : BitVec 64 => x.getLsbD (start + k)) ht
  simpa [BitVec.truncate, BitVec.getLsbD_setWidth, show start + k < 64 by omega] using h1

private theorem bv128_ofNat_toNat_eq_of_trunc64 {v1 v2 : BitVec 128}
    (ht : v1.truncate 64 = v2.truncate 64) {w : Nat} (hw : w ≤ 64) :
    BitVec.ofNat w v1.toNat = BitVec.ofNat w v2.toNat := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have h1 := congrArg (fun x : BitVec 64 => x.getLsbD k) ht
  simp only [BitVec.truncate, BitVec.getLsbD_setWidth, show k < 64 by omega, decide_true,
    Bool.true_and] at h1
  simp only [BitVec.getLsbD_ofNat, hk, decide_true, Bool.true_and, BitVec.testBit_toNat]
  exact h1

private theorem bv128_ofNat_shr32_eq_of_trunc64 {v1 v2 : BitVec 128}
    (ht : v1.truncate 64 = v2.truncate 64) :
    BitVec.ofNat 32 (v1 >>> 32).toNat = BitVec.ofNat 32 (v2 >>> 32).toNat := by
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  have h1 := congrArg (fun x : BitVec 64 => x.getLsbD (32 + k)) ht
  simp only [BitVec.truncate, BitVec.getLsbD_setWidth, show 32 + k < 64 by omega, decide_true,
    Bool.true_and] at h1
  simp only [BitVec.getLsbD_ofNat, hk, decide_true, Bool.true_and, BitVec.testBit_toNat,
    BitVec.getLsbD_ushiftRight]
  exact h1

private theorem bv128_getSimdLane_eq_of_trunc64 {v1 v2 : BitVec 128}
    (ht : v1.truncate 64 = v2.truncate 64) {esize idx : Nat}
    (hb : (idx + 1) * esize ≤ 64) :
    AsmCore.getSimdLane v1 esize idx = AsmCore.getSimdLane v2 esize idx := by
  have he64 : esize ≤ 64 := by
    have : 1 * esize ≤ (idx + 1) * esize := Nat.mul_le_mul_right esize (by omega)
    omega
  unfold AsmCore.getSimdLane
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight, bv128_mask_getLsbD he64 hk]
  by_cases hke : k < esize
  · simp only [hke, decide_true, Bool.and_true]
    have hlt64 : idx * esize + k < 64 := by
      have : idx * esize + esize = (idx + 1) * esize := by rw [Nat.succ_mul]
      omega
    have h1 := congrArg (fun x : BitVec 64 => x.getLsbD (idx * esize + k)) ht
    simp only [BitVec.truncate, BitVec.getLsbD_setWidth, hlt64, decide_true, Bool.true_and] at h1
    exact h1
  · simp [hke]

private theorem bv128_simdLowBits_eq_of_trunc64 {v1 v2 : BitVec 128}
    (ht : v1.truncate 64 = v2.truncate 64) {esize : Nat} (he : esize ≤ 64) :
    Arm64.simdLowBits esize v1 = Arm64.simdLowBits esize v2 := by
  have h := bv128_getSimdLane_eq_of_trunc64 ht (idx := 0) (esize := esize) (by omega)
  simpa [Arm64.simdLowBits, Arm64.simdLowMask, AsmCore.getSimdLane] using h

private theorem bv128_simdLowBits_shl_eq_of_trunc64 {v1 v2 : BitVec 128}
    (ht : v1.truncate 64 = v2.truncate 64) (sh : Nat) :
    Arm64.simdLowBits 64 (v1 <<< sh) = Arm64.simdLowBits 64 (v2 <<< sh) := by
  unfold Arm64.simdLowBits Arm64.simdLowMask
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, bv128_mask_getLsbD (Nat.le_refl 64) hk]
  by_cases hk64 : k < 64
  · simp only [hk64, decide_true, Bool.and_true, hk, Bool.true_and]
    by_cases hlt : k < sh
    · simp [hlt]
    · simp only [hlt, decide_false, Bool.not_false, Bool.true_and]
      have h1 := congrArg (fun x : BitVec 64 => x.getLsbD (k - sh)) ht
      simpa [BitVec.truncate, BitVec.getLsbD_setWidth, show k - sh < 64 by omega] using h1
  · simp [hk64]

private theorem bv128_simdLowBits_and_or_eq_of_trunc64 {v1 v2 : BitVec 128}
    (ht : v1.truncate 64 = v2.truncate 64) (m rhs : BitVec 128) :
    Arm64.simdLowBits 64 ((v1 &&& m) ||| rhs) = Arm64.simdLowBits 64 ((v2 &&& m) ||| rhs) := by
  unfold Arm64.simdLowBits Arm64.simdLowMask
  apply BitVec.eq_of_getLsbD_eq; intro k hk
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, bv128_mask_getLsbD (Nat.le_refl 64) hk]
  by_cases hk64 : k < 64
  · simp only [hk64, decide_true, Bool.and_true]
    have h1 := congrArg (fun x : BitVec 64 => x.getLsbD k) ht
    simp only [BitVec.truncate, BitVec.getLsbD_setWidth, hk64, decide_true, Bool.true_and] at h1
    rw [h1]
  · simp [hk64]

private theorem bv128_simdLaneUInt_eq_of_trunc64 {v1 v2 : BitVec 128}
    (ht : v1.truncate 64 = v2.truncate 64) {esize : Nat} (he : esize ≤ 64) :
    AsmCore.simdLaneUInt esize v1 = AsmCore.simdLaneUInt esize v2 := by
  unfold AsmCore.simdLaneUInt
  have h := bv128_simdLowBits_eq_of_trunc64 ht he
  unfold Arm64.simdLowBits Arm64.simdLowMask at h
  exact congrArg (fun x : BitVec 128 => Int.ofNat x.toNat) h

private theorem bv128_simdLaneSInt_eq_of_trunc64 {v1 v2 : BitVec 128}
    (ht : v1.truncate 64 = v2.truncate 64) {esize : Nat} (hpos : 0 < esize) (he : esize ≤ 64) :
    AsmCore.simdLaneSInt esize v1 = AsmCore.simdLaneSInt esize v2 := by
  unfold AsmCore.simdLaneSInt
  rw [bv128_simdLaneUInt_eq_of_trunc64 ht he]
  have hbit := congrArg (fun x : BitVec 64 => x.getLsbD (esize - 1)) ht
  simp only [BitVec.truncate, BitVec.getLsbD_setWidth, show esize - 1 < 64 by omega, decide_true,
    Bool.true_and] at hbit
  rw [hbit]

private theorem list_foldl_congr {α β : Type} (xs : List α) (init : β)
    {f1 f2 : β → α → β} (h : ∀ a ∈ xs, ∀ acc, f1 acc a = f2 acc a) :
    xs.foldl f1 init = xs.foldl f2 init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.foldl_cons, h x List.mem_cons_self init]
    exact ih _ fun a ha => h a (List.mem_cons_of_mem _ ha)

private theorem list_any_congr {α : Type} (xs : List α) {p1 p2 : α → Bool}
    (h : ∀ a ∈ xs, p1 a = p2 a) :
    xs.any p1 = xs.any p2 := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.any_cons, h x List.mem_cons_self]
    rw [ih fun a ha => h a (List.mem_cons_of_mem _ ha)]

private theorem forIn_range_congr {β : Type} (start stop : Nat) (init : β)
    {f1 f2 : Nat → β → Id (ForInStep β)}
    (h : ∀ i, start ≤ i → i < stop → ∀ acc, f1 i acc = f2 i acc) :
    (forIn (m := Id) [start:stop] init f1).run = (forIn (m := Id) [start:stop] init f2).run := by
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  have hgen : ∀ (xs : List Nat) (acc : β), (∀ i ∈ xs, start ≤ i ∧ i < stop) →
      (forIn (m := Id) xs acc f1).run = (forIn (m := Id) xs acc f2).run := by
    intro xs
    induction xs with
    | nil => intro acc _; rfl
    | cons x rest ih =>
      intro acc hxs
      have hx := hxs x List.mem_cons_self
      simp only [List.forIn_cons, h x hx.1 hx.2 acc, bind, Id.run]
      cases hstep : f2 x acc with
      | done b => rfl
      | yield b => exact ih b fun i hi => hxs i (List.mem_cons_of_mem _ hi)
  exact hgen _ init fun i hi => by
    rw [List.mem_range'] at hi
    obtain ⟨j, hj, rfl⟩ := hi
    dsimp only [Std.Legacy.Range.size] at hj
    omega

private theorem bv2_cases (x : BitVec 2) :
    x = 0b00#2 ∨ x = 0b01#2 ∨ x = 0b10#2 ∨ x = 0b11#2 := by
  rcases x with ⟨val, hlt⟩
  match val, hlt with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => exact Or.inr (Or.inr (Or.inr rfl))

private theorem bv2_esize_cases (size : BitVec 2) :
    8 <<< size.toNat = 8 ∨ 8 <<< size.toNat = 16 ∨ 8 <<< size.toNat = 32 ∨ 8 <<< size.toNat = 64 := by
  rcases size with ⟨val, hlt⟩
  match val, hlt with
  | 0, _ => exact Or.inl rfl
  | 1, _ => exact Or.inr (Or.inl rfl)
  | 2, _ => exact Or.inr (Or.inr (Or.inl rfl))
  | 3, _ => exact Or.inr (Or.inr (Or.inr rfl))

private theorem mapSimdLanes_false_eq_of_trunc64 {esize : Nat} {v1 v2 : BitVec 128}
    (hv : v1.truncate 64 = v2.truncate 64)
    (he : esize = 8 ∨ esize = 16 ∨ esize = 32 ∨ esize = 64)
    (f : BitVec 128 → BitVec 128) :
    AsmCore.mapSimdLanes false esize v1 f = AsmCore.mapSimdLanes false esize v2 f := by
  unfold AsmCore.mapSimdLanes
  simp only [Bool.false_eq_true, ↓reduceIte]
  apply forIn_range_congr
  intro i _ hi acc
  have hb : (i + 1) * esize ≤ 64 := by rcases he with rfl | rfl | rfl | rfl <;> omega
  have h1 : (v1 >>> (i * esize)) &&& ((1#128 <<< esize) - 1#128) = AsmCore.getSimdLane v1 esize i := rfl
  have h2 : (v2 >>> (i * esize)) &&& ((1#128 <<< esize) - 1#128) = AsmCore.getSimdLane v2 esize i := rfl
  rw [h1, h2, bv128_getSimdLane_eq_of_trunc64 hv hb]

private theorem zipSimdLanes_false_eq_of_trunc64 {esize : Nat} {vn1 vn2 vm1 vm2 : BitVec 128}
    (hn : vn1.truncate 64 = vn2.truncate 64) (hm : vm1.truncate 64 = vm2.truncate 64)
    (he : esize = 8 ∨ esize = 16 ∨ esize = 32 ∨ esize = 64)
    (f : BitVec 128 → BitVec 128 → BitVec 128) :
    AsmCore.zipSimdLanes false esize vn1 vm1 f = AsmCore.zipSimdLanes false esize vn2 vm2 f := by
  unfold AsmCore.zipSimdLanes
  simp only [Bool.false_eq_true, ↓reduceIte]
  apply forIn_range_congr
  intro i _ hi acc
  have hb : (i + 1) * esize ≤ 64 := by rcases he with rfl | rfl | rfl | rfl <;> omega
  have h1 : (vn1 >>> (i * esize)) &&& ((1#128 <<< esize) - 1#128) = AsmCore.getSimdLane vn1 esize i := rfl
  have h2 : (vm1 >>> (i * esize)) &&& ((1#128 <<< esize) - 1#128) = AsmCore.getSimdLane vm1 esize i := rfl
  have h3 : (vn2 >>> (i * esize)) &&& ((1#128 <<< esize) - 1#128) = AsmCore.getSimdLane vn2 esize i := rfl
  have h4 : (vm2 >>> (i * esize)) &&& ((1#128 <<< esize) - 1#128) = AsmCore.getSimdLane vm2 esize i := rfl
  rw [h1, h2, h3, h4, bv128_getSimdLane_eq_of_trunc64 hn hb, bv128_getSimdLane_eq_of_trunc64 hm hb]

private theorem anyZipSimdLane_false_eq_of_trunc64 {esize : Nat} {vn1 vn2 vm1 vm2 : BitVec 128}
    (hn : vn1.truncate 64 = vn2.truncate 64) (hm : vm1.truncate 64 = vm2.truncate 64)
    (he : esize = 8 ∨ esize = 16 ∨ esize = 32 ∨ esize = 64)
    (p : BitVec 128 → BitVec 128 → Bool) :
    Arm64.anyZipSimdLane false esize vn1 vm1 p = Arm64.anyZipSimdLane false esize vn2 vm2 p := by
  unfold Arm64.anyZipSimdLane
  simp only [Bool.false_eq_true, ↓reduceIte]
  apply list_any_congr
  intro i hi
  rw [List.mem_range] at hi
  have hb : (i + 1) * esize ≤ 64 := by rcases he with rfl | rfl | rfl | rfl <;> omega
  rw [bv128_getSimdLane_eq_of_trunc64 hn hb, bv128_getSimdLane_eq_of_trunc64 hm hb]

private theorem evalSimdThreeSameExt_false_eq_of_trunc64 (u : Bool) (size : BitVec 2)
    (opcode : BitVec 5) {vd1 vd2 vn1 vn2 vm1 vm2 : BitVec 128}
    (hd : vd1.truncate 64 = vd2.truncate 64)
    (hn : vn1.truncate 64 = vn2.truncate 64) (hm : vm1.truncate 64 = vm2.truncate 64) :
    AsmCore.evalSimdThreeSameExt false u size opcode vd1 vn1 vm1 =
    AsmCore.evalSimdThreeSameExt false u size opcode vd2 vn2 vm2 := by
  have he := bv2_esize_cases size
  unfold AsmCore.evalSimdThreeSameExt; dsimp only
  by_cases h1 : (opcode == 0b00011#5 && u && (size == 0b10#2 || size == 0b11#2)) = true
  · simp only [h1, Bool.false_eq_true, ↓reduceIte]
    by_cases hs : (size == 0b10#2) = true
    · simp only [hs, ↓reduceIte]; congr 1; congr 1
      simp only [bv128_trunc64_xor, bv128_trunc64_and, hd, hn, hm]
    · simp only [Bool.eq_false_iff.mpr hs, Bool.false_eq_true, ↓reduceIte]; congr 1; congr 1
      simp only [bv128_trunc64_xor, bv128_trunc64_and, bv128_trunc64_not, hd, hn, hm]
  · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : ((opcode == 0b00000#5 || opcode == 0b00010#5 || opcode == 0b00100#5) && size != 0b11#2) = true
    · simp only [h2, ↓reduceIte]; rw [zipSimdLanes_false_eq_of_trunc64 hn hm he]
    · simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : ((opcode == 0b00001#5 || opcode == 0b00101#5) && !(size == 0b11#2 && !false)) = true
      · simp only [h3, ↓reduceIte]; rw [zipSimdLanes_false_eq_of_trunc64 hn hm he]
      · simp only [Bool.eq_false_iff.mpr h3, Bool.false_eq_true, ↓reduceIte]
        by_cases h4 : (!(size == 0b11#2 && !false) &&
            (opcode == 0b01001#5 || opcode == 0b01010#5 || opcode == 0b01011#5)) = true
        · simp only [h4, ↓reduceIte]; rw [zipSimdLanes_false_eq_of_trunc64 hn hm he]
        · simp only [Bool.eq_false_iff.mpr h4, Bool.false_eq_true, ↓reduceIte]
          by_cases h5 : ((opcode == 0b01100#5 || opcode == 0b01101#5) && size != 0b11#2) = true
          · simp only [h5, ↓reduceIte]; rw [zipSimdLanes_false_eq_of_trunc64 hn hm he]
          · simp only [Bool.eq_false_iff.mpr h5, Bool.false_eq_true, ↓reduceIte]
            by_cases h6 : ((opcode == 0b01110#5 || opcode == 0b01111#5) && size != 0b11#2) = true
            · simp only [h6, ↓reduceIte]
              have hdiff := zipSimdLanes_false_eq_of_trunc64 hn hm he
                (fun a b =>
                  let v1 := if u then AsmCore.simdLaneUInt (8 <<< size.toNat) a else AsmCore.simdLaneSInt (8 <<< size.toNat) a
                  let v2 := if u then AsmCore.simdLaneUInt (8 <<< size.toNat) b else AsmCore.simdLaneSInt (8 <<< size.toNat) b
                  BitVec.ofNat 128 (v1 - v2).natAbs)
              rw [hdiff]
              by_cases hacc : opcode == 0b01111#5
              · simp only [hacc, ↓reduceIte]
                rw [zipSimdLanes_false_eq_of_trunc64 hd rfl he]
              · simp only [hacc, Bool.false_eq_true, ↓reduceIte]
            · simp only [Bool.eq_false_iff.mpr h6, Bool.false_eq_true, ↓reduceIte]
              by_cases h7 : (opcode == 0b10010#5 && size != 0b11#2) = true
              · simp only [h7, ↓reduceIte]
                have hprod := zipSimdLanes_false_eq_of_trunc64 hn hm he (fun a b => a * b)
                rw [hprod, zipSimdLanes_false_eq_of_trunc64 hd rfl he]
              · simp only [Bool.eq_false_iff.mpr h7, Bool.false_eq_true, ↓reduceIte]
                by_cases h8 : (opcode == 0b10011#5 && !u && size != 0b11#2) = true
                · simp only [h8, ↓reduceIte]; rw [zipSimdLanes_false_eq_of_trunc64 hn hm he]
                · simp only [Bool.eq_false_iff.mpr h8, Bool.false_eq_true, ↓reduceIte]
                  by_cases h9 : (opcode == 0b10011#5 && u && size == 0b00#2) = true
                  · simp only [h9, ↓reduceIte]; rw [zipSimdLanes_false_eq_of_trunc64 hn hm (Or.inl rfl)]
                  · simp only [Bool.eq_false_iff.mpr h9, Bool.false_eq_true, ↓reduceIte]
                    by_cases h10 : ((opcode == 0b10100#5 || opcode == 0b10101#5) && size != 0b11#2) = true
                    · simp only [h10, ↓reduceIte]
                      have hsz : size = 0b00#2 ∨ size = 0b01#2 ∨ size = 0b10#2 := by
                        rcases size with ⟨val, hlt⟩
                        match val, hlt with
                        | 0, _ => exact Or.inl rfl
                        | 1, _ => exact Or.inr (Or.inl rfl)
                        | 2, _ => exact Or.inr (Or.inr rfl)
                        | 3, _ => simp at h10
                      congr 1
                      apply list_foldl_congr
                      intro x hx acc
                      rw [List.mem_range] at hx
                      have h2j0 : (2 * (if x < 64 / (8 <<< size.toNat) / 2 then x else x - 64 / (8 <<< size.toNat) / 2) + 1) * (8 <<< size.toNat) ≤ 64 := by
                        rcases hsz with rfl | rfl | rfl <;>
                          (simp only [show 8 <<< (0b00#2).toNat = 8 from rfl, show 8 <<< (0b01#2).toNat = 16 from rfl,
                            show 8 <<< (0b10#2).toNat = 32 from rfl] at hx ⊢; split <;> omega)
                      have h2j1 : (2 * (if x < 64 / (8 <<< size.toNat) / 2 then x else x - 64 / (8 <<< size.toNat) / 2) + 1 + 1) * (8 <<< size.toNat) ≤ 64 := by
                        rcases hsz with rfl | rfl | rfl <;>
                          (simp only [show 8 <<< (0b00#2).toNat = 8 from rfl, show 8 <<< (0b01#2).toNat = 16 from rfl,
                            show 8 <<< (0b10#2).toNat = 32 from rfl] at hx ⊢; split <;> omega)
                      have hsrc_tr : (if x < 64 / (8 <<< size.toNat) / 2 then vn1 else vm1).truncate 64 =
                          (if x < 64 / (8 <<< size.toNat) / 2 then vn2 else vm2).truncate 64 := by
                        split <;> assumption
                      rw [bv128_getSimdLane_eq_of_trunc64 hsrc_tr h2j0,
                          bv128_getSimdLane_eq_of_trunc64 hsrc_tr h2j1]
                    · simp only [Bool.eq_false_iff.mpr h10, Bool.false_eq_true, ↓reduceIte]
                      by_cases h11 : (opcode == 0b10110#5 && (size == 0b01#2 || size == 0b10#2)) = true
                      · simp only [h11, ↓reduceIte]; rw [zipSimdLanes_false_eq_of_trunc64 hn hm he]
                      · simp only [Bool.eq_false_iff.mpr h11, Bool.false_eq_true, ↓reduceIte]

private theorem evalSimdThreeSameExtSatFlags_false_eq_of_trunc64 (u : Bool) (size : BitVec 2)
    (opcode : BitVec 5) {vn1 vn2 vm1 vm2 : BitVec 128}
    (hn : vn1.truncate 64 = vn2.truncate 64) (hm : vm1.truncate 64 = vm2.truncate 64) :
    Arm64.evalSimdThreeSameExtSatFlags false u size opcode vn1 vm1 =
    Arm64.evalSimdThreeSameExtSatFlags false u size opcode vn2 vm2 := by
  have he := bv2_esize_cases size
  unfold Arm64.evalSimdThreeSameExtSatFlags; dsimp only
  by_cases h1 : ((opcode == 0b00001#5 || opcode == 0b00101#5) && !(size == 0b11#2 && !false)) = true
  · simp only [h1, ↓reduceIte]; rw [anyZipSimdLane_false_eq_of_trunc64 hn hm he]
  · simp only [Bool.eq_false_iff.mpr h1, Bool.false_eq_true, ↓reduceIte]
    by_cases h2 : (!(size == 0b11#2 && !false) && (opcode == 0b01001#5 || opcode == 0b01011#5)) = true
    · simp only [h2, ↓reduceIte]; rw [anyZipSimdLane_false_eq_of_trunc64 hn hm he]
    · simp only [Bool.eq_false_iff.mpr h2, Bool.false_eq_true, ↓reduceIte]
      by_cases h3 : (opcode == 0b10110#5 && (size == 0b01#2 || size == 0b10#2)) = true
      · simp only [h3, ↓reduceIte]; rw [anyZipSimdLane_false_eq_of_trunc64 hn hm he]
      · simp only [Bool.eq_false_iff.mpr h3, Bool.false_eq_true, ↓reduceIte]

private theorem simdThreeSameExt_noReadRd_cases :
    ∀ (u : Bool) (size : BitVec 2) (opcode : BitVec 5),
      ((((opcode == 0b00000#5 || opcode == 0b00010#5 || opcode == 0b00100#5 ||
           opcode == 0b01100#5 || opcode == 0b01101#5 || opcode == 0b01110#5 ||
           opcode == 0b10100#5 || opcode == 0b10101#5) && size != 0b11#2) ||
         opcode == 0b00001#5 || opcode == 0b00101#5 ||
         opcode == 0b01001#5 || opcode == 0b01010#5 || opcode == 0b01011#5 ||
         (!u && opcode == 0b10011#5 && size != 0b11#2) ||
         (u && opcode == 0b10011#5 && size == 0b00#2) ||
         (opcode == 0b10110#5 && (size == 0b01#2 || size == 0b10#2))) = true) →
      (((opcode == 0b00000#5 || opcode == 0b00010#5 || opcode == 0b00100#5) && size != 0b11#2) ||
       (opcode == 0b00001#5 || opcode == 0b00101#5) ||
       (opcode == 0b01001#5 || opcode == 0b01010#5 || opcode == 0b01011#5) ||
       ((opcode == 0b01100#5 || opcode == 0b01101#5) && size != 0b11#2) ||
       ((opcode == 0b01110#5 || opcode == 0b01111#5) && size != 0b11#2) ||
       (opcode == 0b10010#5 && size != 0b11#2) ||
       (opcode == 0b10011#5 && !u && size != 0b11#2) ||
       (opcode == 0b10011#5 && u && size == 0b00#2) ||
       ((opcode == 0b10100#5 || opcode == 0b10101#5) && size != 0b11#2) ||
       (opcode == 0b10110#5 && (size == 0b01#2 || size == 0b10#2))) = true := by
  decide

private theorem evalSimdThreeSameExt_noReadRd (q u : Bool) (size : BitVec 2) (opcode : BitVec 5)
    (vd1 vd2 vn vm : BitVec 128)
    (hnotBit : (opcode == 0b00011#5) = false)
    (hnotSq : (size == 0b11#2 && !q) = false)
    (hcond :
      (((opcode == 0b00000#5 || opcode == 0b00010#5 || opcode == 0b00100#5 ||
         opcode == 0b01100#5 || opcode == 0b01101#5 || opcode == 0b01110#5 ||
         opcode == 0b10100#5 || opcode == 0b10101#5) && size != 0b11#2) ||
       opcode == 0b00001#5 || opcode == 0b00101#5 ||
       opcode == 0b01001#5 || opcode == 0b01010#5 || opcode == 0b01011#5 ||
       (!u && opcode == 0b10011#5 && size != 0b11#2) ||
       (u && opcode == 0b10011#5 && size == 0b00#2) ||
       (opcode == 0b10110#5 && (size == 0b01#2 || size == 0b10#2))) = true) :
    ∃ res, AsmCore.evalSimdThreeSameExt q u size opcode vd1 vn vm = .ok res ∧
           AsmCore.evalSimdThreeSameExt q u size opcode vd2 vn vm = .ok res := by
  unfold AsmCore.evalSimdThreeSameExt; dsimp only
  simp only [hnotBit, hnotSq, Bool.false_and, Bool.not_false, Bool.and_true, Bool.true_and,
    Bool.false_eq_true, ↓reduceIte]
  by_cases h2 : ((opcode == 0b00000#5 || opcode == 0b00010#5 || opcode == 0b00100#5) && size != 0b11#2) = true
  · simp only [h2, ↓reduceIte]; exact ⟨_, rfl, rfl⟩
  · have h2f : ((opcode == 0b00000#5 || opcode == 0b00010#5 || opcode == 0b00100#5) && size != 0b11#2) = false :=
      Bool.eq_false_iff.mpr h2
    simp only [h2f, Bool.false_eq_true, ↓reduceIte]
    by_cases h3 : (opcode == 0b00001#5 || opcode == 0b00101#5) = true
    · simp only [h3, ↓reduceIte]; exact ⟨_, rfl, rfl⟩
    · have h3f : (opcode == 0b00001#5 || opcode == 0b00101#5) = false := Bool.eq_false_iff.mpr h3
      simp only [h3f, Bool.false_eq_true, ↓reduceIte]
      by_cases h4 : (opcode == 0b01001#5 || opcode == 0b01010#5 || opcode == 0b01011#5) = true
      · simp only [h4, ↓reduceIte]; exact ⟨_, rfl, rfl⟩
      · have h4f : (opcode == 0b01001#5 || opcode == 0b01010#5 || opcode == 0b01011#5) = false :=
          Bool.eq_false_iff.mpr h4
        simp only [h4f, Bool.false_eq_true, ↓reduceIte]
        by_cases h5 : ((opcode == 0b01100#5 || opcode == 0b01101#5) && size != 0b11#2) = true
        · simp only [h5, ↓reduceIte]; exact ⟨_, rfl, rfl⟩
        · have h5f : ((opcode == 0b01100#5 || opcode == 0b01101#5) && size != 0b11#2) = false :=
            Bool.eq_false_iff.mpr h5
          simp only [h5f, Bool.false_eq_true, ↓reduceIte]
          by_cases h6 : ((opcode == 0b01110#5 || opcode == 0b01111#5) && size != 0b11#2) = true
          · have hne15 : (opcode == 0b01111#5) = false := by
              by_cases h15 : (opcode == 0b01111#5) = true
              · have heq := eq_of_beq h15; subst heq; simp at hcond
              · exact Bool.eq_false_iff.mpr h15
            simp only [h6, ↓reduceIte]
            simp only [hne15, Bool.false_eq_true, ↓reduceIte]
            exact ⟨_, rfl, rfl⟩
          · have h6f : ((opcode == 0b01110#5 || opcode == 0b01111#5) && size != 0b11#2) = false :=
              Bool.eq_false_iff.mpr h6
            simp only [h6f, Bool.false_eq_true, ↓reduceIte]
            by_cases h7 : (opcode == 0b10010#5 && size != 0b11#2) = true
            · exfalso
              have h18 : opcode = 0b10010#5 := eq_of_beq (Bool.and_eq_true _ _ |>.mp h7).1
              subst h18; simp at hcond
            · have h7f : (opcode == 0b10010#5 && size != 0b11#2) = false := Bool.eq_false_iff.mpr h7
              simp only [h7f, Bool.false_eq_true, ↓reduceIte]
              by_cases h8 : (opcode == 0b10011#5 && !u && size != 0b11#2) = true
              · simp only [h8, ↓reduceIte]; exact ⟨_, rfl, rfl⟩
              · have h8f : (opcode == 0b10011#5 && !u && size != 0b11#2) = false :=
                  Bool.eq_false_iff.mpr h8
                simp only [h8f, Bool.false_eq_true, ↓reduceIte]
                by_cases h9 : (opcode == 0b10011#5 && u && size == 0b00#2) = true
                · simp only [h9, ↓reduceIte]; exact ⟨_, rfl, rfl⟩
                · have h9f : (opcode == 0b10011#5 && u && size == 0b00#2) = false :=
                    Bool.eq_false_iff.mpr h9
                  simp only [h9f, Bool.false_eq_true, ↓reduceIte]
                  by_cases h10 : ((opcode == 0b10100#5 || opcode == 0b10101#5) && size != 0b11#2) = true
                  · simp only [h10, ↓reduceIte]; exact ⟨_, rfl, rfl⟩
                  · have h10f : ((opcode == 0b10100#5 || opcode == 0b10101#5) && size != 0b11#2) = false :=
                      Bool.eq_false_iff.mpr h10
                    simp only [h10f, Bool.false_eq_true, ↓reduceIte]
                    by_cases h11 : (opcode == 0b10110#5 && (size == 0b01#2 || size == 0b10#2)) = true
                    · simp only [h11, ↓reduceIte]; exact ⟨_, rfl, rfl⟩
                    · have h11f : (opcode == 0b10110#5 && (size == 0b01#2 || size == 0b10#2)) = false :=
                        Bool.eq_false_iff.mpr h11
                      exfalso
                      have hall := simdThreeSameExt_noReadRd_cases u size opcode hcond
                      simp [h2f, h3f, h4f, h5f, h6f, h7f, h8f, h9f, h10f, h11f] at hall

private theorem evalSimdThreeSameExt_acc_ok (q u : Bool) (size : BitVec 2) (opcode : BitVec 5)
    (vd vn vm : BitVec 128)
    (hcond : (opcode == 0b00011#5 && u && (size == 0b10#2 || size == 0b11#2)) = true ∨
             ((opcode == 0b01111#5 || opcode == 0b10010#5) && size != 0b11#2) = true) :
    ∃ res, AsmCore.evalSimdThreeSameExt q u size opcode vd vn vm = .ok res := by
  unfold AsmCore.evalSimdThreeSameExt; dsimp only
  rcases hcond with hbit | hacc
  · simp only [hbit, ↓reduceIte]; exact ⟨_, rfl⟩
  · have hsz : size != 0b11#2 := (Bool.and_eq_true _ _ |>.mp hacc).2
    have hop := (Bool.and_eq_true _ _ |>.mp hacc).1
    rcases Bool.or_eq_true _ _ |>.mp hop with h15 | h18
    · have := eq_of_beq h15; subst this; simp [hsz]
    · have := eq_of_beq h18; subst this; simp [hsz]

private theorem evalSimdThreeSameExt_invalid_err (q u : Bool) (size : BitVec 2) (opcode : BitVec 5)
    (vd1 vd2 vn1 vn2 vm1 vm2 : BitVec 128)
    (hnotBit : (opcode == 0b00011#5) = false)
    (hinv : (size == 0b11#2 && !q) = true ∨
      ((((opcode == 0b00000#5 || opcode == 0b00010#5 || opcode == 0b00100#5 ||
          opcode == 0b01100#5 || opcode == 0b01101#5 || opcode == 0b01110#5 ||
          opcode == 0b10100#5 || opcode == 0b10101#5) && size != 0b11#2) ||
        opcode == 0b00001#5 || opcode == 0b00101#5 ||
        opcode == 0b01001#5 || opcode == 0b01010#5 || opcode == 0b01011#5 ||
        (!u && opcode == 0b10011#5 && size != 0b11#2) ||
        (u && opcode == 0b10011#5 && size == 0b00#2) ||
        (opcode == 0b10110#5 && (size == 0b01#2 || size == 0b10#2))) = false ∧
       ((opcode == 0b01111#5 || opcode == 0b10010#5) && size != 0b11#2) = false)) :
    ∃ msg,
      AsmCore.evalSimdThreeSameExt q u size opcode vd1 vn1 vm1 = .error msg ∧
      AsmCore.evalSimdThreeSameExt q u size opcode vd2 vn2 vm2 = .error msg ∧
      Arm64.evalSimdThreeSameExtSatFlags q u size opcode vn1 vm1 = none ∧
      Arm64.evalSimdThreeSameExtSatFlags q u size opcode vn2 vm2 = none := by
  have h1 : (opcode == 0b00011#5 && u && (size == 0b10#2 || size == 0b11#2)) = false := by
    simp [hnotBit]
  have h2 : ((opcode == 0b00000#5 || opcode == 0b00010#5 || opcode == 0b00100#5) && size != 0b11#2) = false := by
    rcases hinv with hsq | ⟨hno, _⟩
    · have h3 : size = 0b11#2 := eq_of_beq (Bool.and_eq_true _ _ |>.mp hsq).1; subst h3; simp
    · cases hs : (size != 0b11#2) <;> cases ha : (opcode == 0b00000#5) <;>
        cases hb : (opcode == 0b00010#5) <;> cases hc : (opcode == 0b00100#5) <;> simp_all
  have h3 : ((opcode == 0b00001#5 || opcode == 0b00101#5) && !(size == 0b11#2 && !q)) = false := by
    rcases hinv with hsq | ⟨hno, _⟩
    · simp [hsq]
    · cases ha : (opcode == 0b00001#5) <;> cases hb : (opcode == 0b00101#5) <;> simp_all
  have h4 : (!(size == 0b11#2 && !q) &&
      (opcode == 0b01001#5 || opcode == 0b01010#5 || opcode == 0b01011#5)) = false := by
    rcases hinv with hsq | ⟨hno, _⟩
    · simp [hsq]
    · cases ha : (opcode == 0b01001#5) <;> cases hb : (opcode == 0b01010#5) <;>
        cases hc : (opcode == 0b01011#5) <;> simp_all
  have h4s : (!(size == 0b11#2 && !q) && (opcode == 0b01001#5 || opcode == 0b01011#5)) = false := by
    rcases hinv with hsq | ⟨hno, _⟩
    · simp [hsq]
    · cases ha : (opcode == 0b01001#5) <;> cases hc : (opcode == 0b01011#5) <;> simp_all
  have h5 : ((opcode == 0b01100#5 || opcode == 0b01101#5) && size != 0b11#2) = false := by
    rcases hinv with hsq | ⟨hno, _⟩
    · have h3' : size = 0b11#2 := eq_of_beq (Bool.and_eq_true _ _ |>.mp hsq).1; subst h3'; simp
    · cases hs : (size != 0b11#2) <;> cases ha : (opcode == 0b01100#5) <;>
        cases hb : (opcode == 0b01101#5) <;> simp_all
  have h6 : ((opcode == 0b01110#5 || opcode == 0b01111#5) && size != 0b11#2) = false := by
    rcases hinv with hsq | ⟨hno, hacc⟩
    · have h3' : size = 0b11#2 := eq_of_beq (Bool.and_eq_true _ _ |>.mp hsq).1; subst h3'; simp
    · cases hs : (size != 0b11#2) <;> cases ha : (opcode == 0b01110#5) <;>
        cases hb : (opcode == 0b01111#5) <;> simp_all
  have h7 : (opcode == 0b10010#5 && size != 0b11#2) = false := by
    rcases hinv with hsq | ⟨_, hacc⟩
    · have h3' : size = 0b11#2 := eq_of_beq (Bool.and_eq_true _ _ |>.mp hsq).1; subst h3'; simp
    · cases hs : (size != 0b11#2) <;> cases ha : (opcode == 0b10010#5) <;> simp_all
  have h8 : (opcode == 0b10011#5 && !u && size != 0b11#2) = false := by
    rcases hinv with hsq | ⟨hno, _⟩
    · have h3' : size = 0b11#2 := eq_of_beq (Bool.and_eq_true _ _ |>.mp hsq).1; subst h3'; simp
    · cases hu : u <;> cases hs : (size != 0b11#2) <;> cases ha : (opcode == 0b10011#5) <;> simp_all
  have h9 : (opcode == 0b10011#5 && u && size == 0b00#2) = false := by
    rcases hinv with hsq | ⟨hno, _⟩
    · have h3' : size = 0b11#2 := eq_of_beq (Bool.and_eq_true _ _ |>.mp hsq).1; subst h3'; simp
    · cases hu : u <;> cases hs : (size == 0b00#2) <;> cases ha : (opcode == 0b10011#5) <;> simp_all
  have h10 : ((opcode == 0b10100#5 || opcode == 0b10101#5) && size != 0b11#2) = false := by
    rcases hinv with hsq | ⟨hno, _⟩
    · have h3' : size = 0b11#2 := eq_of_beq (Bool.and_eq_true _ _ |>.mp hsq).1; subst h3'; simp
    · cases hs : (size != 0b11#2) <;> cases ha : (opcode == 0b10100#5) <;>
        cases hb : (opcode == 0b10101#5) <;> simp_all
  have h11 : (opcode == 0b10110#5 && (size == 0b01#2 || size == 0b10#2)) = false := by
    rcases hinv with hsq | ⟨hno, _⟩
    · have h3' : size = 0b11#2 := eq_of_beq (Bool.and_eq_true _ _ |>.mp hsq).1; subst h3'; simp
    · cases ha : (opcode == 0b10110#5) <;> cases h01 : (size == 0b01#2) <;>
        cases h10' : (size == 0b10#2) <;> simp_all
  unfold AsmCore.evalSimdThreeSameExt Arm64.evalSimdThreeSameExtSatFlags
  simp only [h1, h2, h3, h4, h4s, h5, h6, h7, h8, h9, h10, h11, Bool.false_eq_true, ↓reduceIte]
  cases AsmCore.simdThreeSameFpMnemonic u size opcode <;> exact ⟨_, rfl, rfl, trivial, trivial⟩

private theorem fpPost_sysReg {s1 s2 : Arm64.State} {isRead : Bool} {sysreg : BitVec 15}
    {rt : Arm64.Reg} (hag : FootprintAgrees (sysRegFootprint isRead sysreg rt) s1 s2) :
    FootprintPost (sysRegFootprint isRead sysreg rt) s1 s2
      (Arm64.execInstPure (.sysReg isRead sysreg rt) s1)
      (Arm64.execInstPure (.sysReg isRead sysreg rt) s2) := by
  obtain ⟨hst, hpc, _, htp, hdit, hg, _, hf, hfp, _, _, _⟩ := hag
  unfold sysRegFootprint at hdit hg hf hfp ⊢
  dsimp only [Arm64.execInstPure]
  by_cases h1 : sysreg == 0x5e82#15
  · simp only [h1, ↓reduceIte] at hg hf hfp ⊢
    cases isRead
    · simp only [Bool.false_eq_true, ↓reduceIte] at hg ⊢
      have hrt : s1.readReg64 rt = s2.readReg64 rt := hg rt (by simp)
      refine ⟨?_, fun h => Bool.noConfusion h, rfl⟩
      apply Arm64.CpuState.ext <;> simp [patchFootprint, patchGpr, patchVreg,
        Arm64.CpuState.advancePC, Arm64.CpuState.setPC, Arm64.CpuState.setStatus, hst, hpc, hrt]
    · simp only [↓reduceIte]
      rw [htp]
      exact fpPost_writeReg64_advancePC hst hpc rt s2.tpidrEl0
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hdit hg hf hfp ⊢
    by_cases h2 : sysreg == 0x5a10#15
    · simp only [h2, ↓reduceIte] at hg hf hfp ⊢
      cases isRead
      · simp only [Bool.false_eq_true, ↓reduceIte] at hg ⊢
        have hrt : s1.readReg64 rt = s2.readReg64 rt := hg rt (by simp)
        rw [hrt]
        exact fpPost_setPState_advancePC hst hpc _
      · simp only [↓reduceIte] at hf ⊢
        rw [hf trivial]
        exact fpPost_writeReg64_advancePC hst hpc rt _
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hdit hg hf hfp ⊢
      by_cases h3 : sysreg == 0x5a20#15
      · simp only [h3, ↓reduceIte] at hg hf hfp ⊢
        cases isRead
        · simp only [Bool.false_eq_true, ↓reduceIte] at hg ⊢
          have hrt : s1.readReg64 rt = s2.readReg64 rt := hg rt (by simp)
          rw [hrt]
          by_cases hz : s2.readReg64 rt == 0#64
          · simp only [hz, ↓reduceIte]; exact fpPost_advancePC hst hpc
          · simp only [hz, Bool.false_eq_true, ↓reduceIte]; exact fpPost_setStatus hpc _
        · simp only [↓reduceIte]
          exact fpPost_writeReg64_advancePC hst hpc rt 0#64
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hdit hg hf hfp ⊢
        by_cases h4 : sysreg == 0x5a21#15
        · simp only [h4, ↓reduceIte] at hg hf hfp ⊢
          cases isRead
          · simp only [Bool.false_eq_true, ↓reduceIte] at hg ⊢
            have hrt : s1.readReg64 rt = s2.readReg64 rt := hg rt (by simp)
            rw [hrt]
            refine ⟨?_, fun _ h => Bool.noConfusion h, rfl⟩
            apply Arm64.CpuState.ext <;> simp [patchFootprint, patchGpr, patchVreg,
              Arm64.CpuState.advancePC, Arm64.CpuState.setPC, Arm64.CpuState.setFpsr,
              Arm64.CpuState.setStatus, hst, hpc]
          · simp only [↓reduceIte] at hfp ⊢
            rw [hfp trivial]
            exact fpPost_writeReg64_advancePC hst hpc rt _
        · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hdit hg hf hfp ⊢
          by_cases h5 : sysreg == 0x5807#15
          · simp only [h5, ↓reduceIte] at hg hf hfp ⊢
            cases isRead
            · simp only [Bool.false_eq_true, ↓reduceIte]; exact fpPost_setStatus hpc _
            · simp only [↓reduceIte]; exact fpPost_writeReg64_advancePC hst hpc rt 4#64
          · simp only [h5, Bool.false_eq_true, ↓reduceIte] at hdit hg hf hfp ⊢
            by_cases h6 : sysreg == 0x5a15#15
            · simp only [h6, ↓reduceIte] at hdit hg hf hfp ⊢
              cases isRead
              · simp only [Bool.false_eq_true, ↓reduceIte] at hg ⊢
                have hrt : s1.readReg64 rt = s2.readReg64 rt := hg rt (by simp)
                rw [hrt]
                refine ⟨?_, fun h => Bool.noConfusion h, rfl⟩
                apply Arm64.CpuState.ext <;> simp [patchFootprint, patchGpr, patchVreg,
                  Arm64.CpuState.advancePC, Arm64.CpuState.setPC, Arm64.CpuState.setDit,
                  Arm64.CpuState.setStatus, hst, hpc]
              · simp only [↓reduceIte] at hdit ⊢
                rw [hdit trivial]
                exact fpPost_writeReg64_advancePC hst hpc rt _
            · simp only [h6, Bool.false_eq_true, ↓reduceIte]
              exact fpPost_setStatus hpc _

private theorem fpPost_fmovGprVec {s1 s2 : Arm64.State} {sf : Bool} {ftype rmode : BitVec 2}
    {opcode : BitVec 3} {rn rd : BitVec 5}
    (hag : FootprintAgrees (fmovGprVecFootprint sf ftype rmode opcode rn rd) s1 s2) :
    FootprintPost (fmovGprVecFootprint sf ftype rmode opcode rn rd) s1 s2
      (Arm64.execInstPure (.fmovGprVec sf ftype rmode opcode rn rd) s1)
      (Arm64.execInstPure (.fmovGprVec sf ftype rmode opcode rn rd) s2) := by
  obtain ⟨hst, hpc, _, _, _, hg, hv, _, _, hg32, hv64, hv32⟩ := hag
  unfold fmovGprVecFootprint at hg hv hg32 hv64 hv32 ⊢
  dsimp only [Arm64.execInstPure]
  by_cases h1 : opcode == 0b110#3
  · simp only [h1, ↓reduceIte] at hv hv64 hv32 ⊢
    by_cases hc1 : !sf && ftype == 0b00#2 && rmode == 0b00#2
    · simp only [hc1, ↓reduceIte] at hv32 ⊢
      rw [hv32 rn (by simp)]
      exact fpPost_writeReg32_advancePC hst hpc _ _
    · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hv hv64 ⊢
      by_cases hc2 : sf && ftype == 0b01#2 && rmode == 0b00#2
      · simp only [hc2, ↓reduceIte] at hv64 ⊢
        rw [hv64 rn (by simp)]
        exact fpPost_writeReg64_advancePC hst hpc _ _
      · simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hv ⊢
        by_cases hc3 : sf && ftype == 0b10#2 && rmode == 0b01#2
        · simp only [hc3, ↓reduceIte] at hv ⊢
          rw [hv rn (by simp)]
          exact fpPost_writeReg64_advancePC hst hpc _ _
        · simp only [hc3, Bool.false_eq_true, ↓reduceIte]
          exact fpPost_setStatus hpc _
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hg hv hg32 hv64 hv32 ⊢
    by_cases h2 : opcode == 0b111#3
    · simp only [h2, ↓reduceIte] at hg hg32 hv64 ⊢
      by_cases hc1 : !sf && ftype == 0b00#2 && rmode == 0b00#2
      · simp only [hc1, ↓reduceIte] at hg32 ⊢
        rw [hg32 (Arm64.Reg.fromZRBits rn) (by simp)]
        exact fpPost_writeVReg32_advancePC hst hpc rd _
      · simp only [hc1, Bool.false_eq_true, ↓reduceIte] at hg hv64 ⊢
        by_cases hc2 : sf && ftype == 0b01#2 && rmode == 0b00#2
        · simp only [hc2, ↓reduceIte] at hg ⊢
          rw [hg (Arm64.Reg.fromZRBits rn) (by simp)]
          exact fpPost_writeVReg64_advancePC hst hpc rd _
        · simp only [hc2, Bool.false_eq_true, ↓reduceIte] at hg hv64 ⊢
          by_cases hc3 : sf && ftype == 0b10#2 && rmode == 0b01#2
          · simp only [hc3, ↓reduceIte] at hg hv64 ⊢
            have hrn := hg (Arm64.Reg.fromZRBits rn) (by simp)
            have hrd : (s1.readVReg128 rd).truncate 64 = (s2.readVReg128 rd).truncate 64 :=
              hv64 rd (by simp)
            rw [hrn, hrd]
            exact fpPost_writeVReg128_advancePC hst hpc rd _
          · simp only [hc3, Bool.false_eq_true, ↓reduceIte]
            exact fpPost_setStatus hpc _
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hg hg32 hv64 hv32 ⊢
      by_cases h3 : opcode == 0b000#3 || opcode == 0b001#3
      · simp only [h3, Bool.true_or, ↓reduceIte] at hv64 hv32 ⊢
        by_cases hf0 : ftype == 0b00#2
        · simp only [hf0, ↓reduceIte] at hv32 ⊢
          rw [hv32 rn (by simp)]
          cases sf
          · simp only [Bool.not_false, Bool.true_and, ↓reduceIte]
            exact fpPost_writeReg32_orFpsr_advancePC hst hpc _ _ _
          · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, Bool.true_and, ↓reduceIte]
            exact fpPost_writeReg64_orFpsr_advancePC hst hpc _ _ _
        · simp only [hf0, Bool.false_eq_true, Bool.and_false, ↓reduceIte] at hv64 ⊢
          by_cases hf1 : ftype == 0b01#2
          · simp only [hf1, ↓reduceIte] at hv64 ⊢
            rw [hv64 rn (by simp)]
            cases sf
            · simp only [Bool.not_false, Bool.true_and, ↓reduceIte]
              exact fpPost_writeReg32_orFpsr_advancePC hst hpc _ _ _
            · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, Bool.true_and, ↓reduceIte]
              exact fpPost_writeReg64_orFpsr_advancePC hst hpc _ _ _
          · simp only [hf1, Bool.false_eq_true, Bool.and_false, ↓reduceIte]
            exact fpPost_setStatus hpc _
      · simp only [h3, Bool.false_eq_true, Bool.false_or, ↓reduceIte] at hg hg32 hv64 hv32 ⊢
        by_cases h4 : rmode == 0b00#2 && (opcode == 0b100#3 || opcode == 0b101#3)
        · simp only [h4, ↓reduceIte] at hv64 hv32 ⊢
          by_cases hf0 : ftype == 0b00#2
          · simp only [hf0, ↓reduceIte] at hv32 ⊢
            rw [hv32 rn (by simp)]
            cases sf
            · simp only [Bool.not_false, Bool.true_and, ↓reduceIte]
              exact fpPost_writeReg32_orFpsr_advancePC hst hpc _ _ _
            · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, Bool.true_and, ↓reduceIte]
              exact fpPost_writeReg64_orFpsr_advancePC hst hpc _ _ _
          · simp only [hf0, Bool.false_eq_true, Bool.and_false, ↓reduceIte] at hv64 ⊢
            by_cases hf1 : ftype == 0b01#2
            · simp only [hf1, ↓reduceIte] at hv64 ⊢
              rw [hv64 rn (by simp)]
              cases sf
              · simp only [Bool.not_false, Bool.true_and, ↓reduceIte]
                exact fpPost_writeReg32_orFpsr_advancePC hst hpc _ _ _
              · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, Bool.true_and, ↓reduceIte]
                exact fpPost_writeReg64_orFpsr_advancePC hst hpc _ _ _
            · simp only [hf1, Bool.false_eq_true, Bool.and_false, ↓reduceIte]
              exact fpPost_setStatus hpc _
        · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hg hg32 ⊢
          by_cases h5 : rmode == 0b00#2 && (opcode == 0b010#3 || opcode == 0b011#3)
          · simp only [h5, ↓reduceIte] at hg hg32 ⊢
            by_cases hf0 : ftype == 0b00#2
            · simp only [hf0, Bool.true_or, ↓reduceIte] at hg hg32 ⊢
              cases sf
              · simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hg32 ⊢
                rw [hg32 (Arm64.Reg.fromZRBits rn) (by simp)]
                exact fpPost_writeVReg32_orFpsr_advancePC hst hpc rd _ _
              · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, Bool.true_and, ↓reduceIte] at hg ⊢
                rw [hg (Arm64.Reg.fromZRBits rn) (by simp)]
                exact fpPost_writeVReg32_orFpsr_advancePC hst hpc rd _ _
            · simp only [hf0, Bool.false_eq_true, Bool.false_or, Bool.and_false, ↓reduceIte] at hg hg32 ⊢
              by_cases hf1 : ftype == 0b01#2
              · simp only [hf1, ↓reduceIte] at hg hg32 ⊢
                cases sf
                · simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hg32 ⊢
                  rw [hg32 (Arm64.Reg.fromZRBits rn) (by simp)]
                  exact fpPost_writeVReg64_orFpsr_advancePC hst hpc rd _ _
                · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, Bool.true_and, ↓reduceIte] at hg ⊢
                  rw [hg (Arm64.Reg.fromZRBits rn) (by simp)]
                  exact fpPost_writeVReg64_orFpsr_advancePC hst hpc rd _ _
              · simp only [hf1, Bool.false_eq_true, Bool.and_false, ↓reduceIte]
                exact fpPost_setStatus hpc _
          · simp only [h5, Bool.false_eq_true, ↓reduceIte]
            exact fpPost_setStatus hpc _

private theorem fpPost_fpDataProc1 {s1 s2 : Arm64.State} {ftype : BitVec 2} {opcode : BitVec 6}
    {rn rd : BitVec 5} (hag : FootprintAgrees (fpDataProc1Footprint ftype opcode rn rd) s1 s2) :
    FootprintPost (fpDataProc1Footprint ftype opcode rn rd) s1 s2
      (Arm64.execInstPure (.fpDataProc1 ftype opcode rn rd) s1)
      (Arm64.execInstPure (.fpDataProc1 ftype opcode rn rd) s2) := by
  obtain ⟨hst, hpc, _, _, _, _, _, _, _, _, hv64, hv32⟩ := hag
  unfold fpDataProc1Footprint at hv64 hv32 ⊢
  dsimp only [Arm64.execInstPure]
  by_cases h0 : opcode == 0b000000#6
  · simp only [h0, Bool.true_or, ↓reduceIte] at hv64 hv32 ⊢
    by_cases hf0 : ftype == 0b00#2
    · simp only [hf0, ↓reduceIte] at hv32 ⊢
      rw [hv32 rn (by simp)]
      exact fpPost_writeVReg32_advancePC hst hpc rd _
    · simp only [hf0, Bool.false_eq_true, ↓reduceIte] at hv64 ⊢
      by_cases hf1 : ftype == 0b01#2
      · simp only [hf1, ↓reduceIte] at hv64 ⊢
        rw [hv64 rn (by simp)]
        exact fpPost_writeVReg64_advancePC hst hpc rd _
      · simp only [hf1, Bool.false_eq_true, ↓reduceIte]
        exact fpPost_setStatus hpc _
  · simp only [h0, Bool.false_eq_true, Bool.false_or, ↓reduceIte] at hv64 hv32 ⊢
    by_cases h1 : opcode == 0b000001#6 || opcode == 0b000010#6
    · have hne5 : (opcode == 0b000101#6) = false := by
        cases h1' : (opcode == 0b000001#6) <;> simp [h1'] at h1
        · subst h1; decide
        · have heq := eq_of_beq h1'; subst heq; decide
      have hne4 : (opcode == 0b000100#6) = false := by
        cases h1' : (opcode == 0b000001#6) <;> simp [h1'] at h1
        · subst h1; decide
        · have heq := eq_of_beq h1'; subst heq; decide
      have hne7 : (opcode == 0b000111#6) = false := by
        cases h1' : (opcode == 0b000001#6) <;> simp [h1'] at h1
        · subst h1; decide
        · have heq := eq_of_beq h1'; subst heq; decide
      simp only [h1, hne5, hne4, hne7, Bool.and_false, Bool.false_eq_true, ↓reduceIte] at hv64 hv32 ⊢
      by_cases hf0 : ftype == 0b00#2
      · simp only [hf0, ↓reduceIte] at hv32 ⊢
        rw [hv32 rn (by simp)]
        exact fpPost_writeVReg32_advancePC hst hpc rd _
      · simp only [hf0, Bool.false_eq_true, ↓reduceIte] at hv64 ⊢
        by_cases hf1 : ftype == 0b01#2
        · simp only [hf1, ↓reduceIte] at hv64 ⊢
          rw [hv64 rn (by simp)]
          exact fpPost_writeVReg64_advancePC hst hpc rd _
        · simp only [hf1, Bool.false_eq_true, ↓reduceIte]
          exact fpPost_setStatus hpc _
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hv64 hv32 ⊢
      by_cases h2 : ftype == 0b00#2 && opcode == 0b000101#6
      · simp only [h2, ↓reduceIte] at hv32 ⊢
        rw [hv32 rn (by simp)]
        exact fpPost_writeVReg64_orFpsr_advancePC hst hpc rd _ _
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hv64 hv32 ⊢
        by_cases h3 : ftype == 0b01#2 && opcode == 0b000100#6
        · simp only [h3, ↓reduceIte] at hv64 ⊢
          rw [hv64 rn (by simp)]
          exact fpPost_writeVReg32_orFpsr_advancePC hst hpc rd _ _
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hv64 hv32 ⊢
          by_cases h3a : ftype == 0b11#2 && opcode == 0b000100#6
          · simp only [h3a, ↓reduceIte] at hv32 ⊢
            rw [readVReg16_congr_lo32 (hv32 rn (by simp))]
            exact fpPost_writeVReg32_orFpsr_advancePC hst hpc rd _ _
          · simp only [h3a, Bool.false_eq_true, ↓reduceIte] at hv64 hv32 ⊢
            by_cases h3b : ftype == 0b11#2 && opcode == 0b000101#6
            · simp only [h3b, ↓reduceIte] at hv32 ⊢
              rw [readVReg16_congr_lo32 (hv32 rn (by simp))]
              exact fpPost_writeVReg64_orFpsr_advancePC hst hpc rd _ _
            · simp only [h3b, Bool.false_eq_true, ↓reduceIte] at hv64 hv32 ⊢
              by_cases h3c : ftype == 0b00#2 && opcode == 0b000111#6
              · simp only [h3c, ↓reduceIte] at hv32 ⊢
                rw [hv32 rn (by simp)]
                exact fpPost_writeVReg16_orFpsr_advancePC hst hpc rd _ _
              · simp only [h3c, Bool.false_eq_true, ↓reduceIte] at hv64 hv32 ⊢
                by_cases h3d : ftype == 0b01#2 && opcode == 0b000111#6
                · simp only [h3d, ↓reduceIte] at hv64 ⊢
                  rw [hv64 rn (by simp)]
                  exact fpPost_writeVReg16_orFpsr_advancePC hst hpc rd _ _
                · simp only [h3d, Bool.false_eq_true, ↓reduceIte] at hv64 hv32 ⊢
                  by_cases h4 : opcode == 0b000011#6 ||
                      (opcode >= 0b001000#6 && opcode <= 0b001111#6 && opcode != 0b001101#6)
                  · simp only [h4, ↓reduceIte] at hv64 hv32 ⊢
                    by_cases hf0 : ftype == 0b00#2
                    · simp only [hf0, ↓reduceIte] at hv32 ⊢
                      rw [hv32 rn (by simp)]
                      exact fpPost_writeVReg32_orFpsr_advancePC hst hpc rd _ _
                    · simp only [hf0, Bool.false_eq_true, ↓reduceIte] at hv64 ⊢
                      by_cases hf1 : ftype == 0b01#2
                      · simp only [hf1, ↓reduceIte] at hv64 ⊢
                        rw [hv64 rn (by simp)]
                        exact fpPost_writeVReg64_orFpsr_advancePC hst hpc rd _ _
                      · simp only [hf1, Bool.false_eq_true, ↓reduceIte]
                        exact fpPost_setStatus hpc _
                  · simp only [h4, Bool.false_eq_true, ↓reduceIte]
                    exact fpPost_setStatus hpc _

private theorem fpPost_fpFixedConv {s1 s2 : Arm64.State} {sf : Bool} {ftype rmode : BitVec 2}
    {opcode : BitVec 3} {scale : BitVec 6} {rn rd : BitVec 5}
    (hag : FootprintAgrees (fpFixedConvFootprint sf ftype rmode opcode scale rn rd) s1 s2) :
    FootprintPost (fpFixedConvFootprint sf ftype rmode opcode scale rn rd) s1 s2
      (Arm64.execInstPure (.fpFixedConv sf ftype rmode opcode scale rn rd) s1)
      (Arm64.execInstPure (.fpFixedConv sf ftype rmode opcode scale rn rd) s2) := by
  obtain ⟨hst, hpc, _, _, _, hg, _, _, _, hg32, hv64, hv32⟩ := hag
  unfold fpFixedConvFootprint at hg hg32 hv64 hv32 ⊢
  dsimp only [Arm64.execInstPure]
  by_cases hs : (!sf && decide (scale.toNat < 32)) = true
  · simp only [hs, ↓reduceIte]
    exact fpPost_setStatus hpc _
  · have hsf : (!sf && decide (scale.toNat < 32)) = false := Bool.eq_false_iff.mpr hs
    simp only [hsf, Bool.false_eq_true, ↓reduceIte] at hg hg32 hv64 hv32 ⊢
    by_cases h1 : rmode == 0b11#2 && (opcode == 0b000#3 || opcode == 0b001#3)
    · simp only [h1, ↓reduceIte] at hv64 hv32 ⊢
      by_cases hf0 : ftype == 0b00#2
      · simp only [hf0, ↓reduceIte] at hv32 ⊢
        rw [hv32 rn (by simp)]
        cases sf
        · simp only [Bool.not_false, Bool.true_and, ↓reduceIte]
          exact fpPost_writeReg32_orFpsr_advancePC hst hpc _ _ _
        · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, Bool.true_and, ↓reduceIte]
          exact fpPost_writeReg64_orFpsr_advancePC hst hpc _ _ _
      · simp only [hf0, Bool.false_eq_true, Bool.and_false, ↓reduceIte] at hv64 ⊢
        by_cases hf1 : ftype == 0b01#2
        · simp only [hf1, ↓reduceIte] at hv64 ⊢
          rw [hv64 rn (by simp)]
          cases sf
          · simp only [Bool.not_false, Bool.true_and, ↓reduceIte]
            exact fpPost_writeReg32_orFpsr_advancePC hst hpc _ _ _
          · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, Bool.true_and, ↓reduceIte]
            exact fpPost_writeReg64_orFpsr_advancePC hst hpc _ _ _
        · simp only [hf1, Bool.false_eq_true, Bool.and_false, ↓reduceIte]
          exact fpPost_setStatus hpc _
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hg hg32 ⊢
      by_cases h2 : rmode == 0b00#2 && (opcode == 0b010#3 || opcode == 0b011#3)
      · simp only [h2, ↓reduceIte] at hg hg32 ⊢
        by_cases hf0 : ftype == 0b00#2
        · simp only [hf0, Bool.true_or, ↓reduceIte] at hg hg32 ⊢
          cases sf
          · simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hg32 ⊢
            rw [hg32 (Arm64.Reg.fromZRBits rn) (by simp)]
            exact fpPost_writeVReg32_orFpsr_advancePC hst hpc rd _ _
          · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, Bool.true_and, ↓reduceIte] at hg ⊢
            rw [hg (Arm64.Reg.fromZRBits rn) (by simp)]
            exact fpPost_writeVReg32_orFpsr_advancePC hst hpc rd _ _
        · simp only [hf0, Bool.false_eq_true, Bool.false_or, Bool.and_false, ↓reduceIte] at hg hg32 ⊢
          by_cases hf1 : ftype == 0b01#2
          · simp only [hf1, ↓reduceIte] at hg hg32 ⊢
            cases sf
            · simp only [Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hg32 ⊢
              rw [hg32 (Arm64.Reg.fromZRBits rn) (by simp)]
              exact fpPost_writeVReg64_orFpsr_advancePC hst hpc rd _ _
            · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, Bool.true_and, ↓reduceIte] at hg ⊢
              rw [hg (Arm64.Reg.fromZRBits rn) (by simp)]
              exact fpPost_writeVReg64_orFpsr_advancePC hst hpc rd _ _
          · simp only [hf1, Bool.false_eq_true, Bool.and_false, ↓reduceIte]
            exact fpPost_setStatus hpc _
      · simp only [h2, Bool.false_eq_true, ↓reduceIte]
        exact fpPost_setStatus hpc _

private theorem fpPost_simdImmShift {s1 s2 : Arm64.State} {q op : Bool} {immh : BitVec 4}
    {immb : BitVec 3} {opc rn rd : BitVec 5}
    (hag : FootprintAgrees (simdImmShiftFootprint q op immh opc rn rd) s1 s2) :
    FootprintPost (simdImmShiftFootprint q op immh opc rn rd) s1 s2
      (Arm64.execInstPure (.simdImmShift q op immh immb opc rn rd) s1)
      (Arm64.execInstPure (.simdImmShift q op immh immb opc rn rd) s2) := by
  obtain ⟨hst, hpc, _, _, _, _, hv, _, _, _, hv64, _⟩ := hag
  unfold simdImmShiftFootprint at hv hv64 ⊢
  dsimp only [Arm64.execInstPure]
  by_cases h0 : immh == 0#4
  · simp only [h0, ↓reduceIte] at hv ⊢
    by_cases hob : opc.getLsbD 0
    · simp only [hob, Bool.not_true, Bool.false_and, Bool.false_eq_true, ↓reduceIte] at hv ⊢
      have hrd := hv rd (by simp)
      rw [hrd]
      exact fpPost_applySimdResult hst hpc rd hrd _
    · simp only [hob, Bool.not_false, Bool.true_and, Bool.false_eq_true, ↓reduceIte] at hv ⊢
      by_cases hc1 : !op && opc.extractLsb' 1 4 == 0b1110#4
      · simp only [hc1, Bool.true_or, ↓reduceIte]; exact fpPost_writeVReg128_advancePC hst hpc rd _
      · simp only [hc1, Bool.false_eq_true, Bool.false_or, ↓reduceIte] at hv ⊢
        by_cases hc2 : op && opc.extractLsb' 1 4 == 0b1110#4
        · simp only [hc2, Bool.true_or, ↓reduceIte]; exact fpPost_writeVReg128_advancePC hst hpc rd _
        · simp only [hc2, Bool.false_eq_true, Bool.false_or, ↓reduceIte] at hv ⊢
          by_cases hc3 : !op && (opc.extractLsb' 1 4 &&& 0b1001#4) == 0b0000#4
          · simp only [hc3, Bool.true_or, ↓reduceIte]; exact fpPost_writeVReg128_advancePC hst hpc rd _
          · simp only [hc3, Bool.false_eq_true, Bool.false_or, ↓reduceIte] at hv ⊢
            by_cases hc4 : !op && (opc.extractLsb' 1 4 &&& 0b1101#4) == 0b1000#4
            · simp only [hc4, ↓reduceIte]; exact fpPost_writeVReg128_advancePC hst hpc rd _
            · simp only [hc4, Bool.false_eq_true, ↓reduceIte] at hv ⊢
              have hrd := hv rd (by simp)
              rw [hrd]
              exact fpPost_applySimdResult hst hpc rd hrd _
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hv hv64 ⊢
    let esize : Nat :=
      if (immh ++ immb).toNat >= 64 then 64
      else if (immh ++ immb).toNat >= 32 then 32
      else if (immh ++ immb).toNat >= 16 then 16
      else 8
    have hes : esize = 8 ∨ esize = 16 ∨ esize = 32 ∨ esize = 64 := by
      dsimp only [esize]; split; exact Or.inr (Or.inr (Or.inr rfl))
      split; exact Or.inr (Or.inr (Or.inl rfl))
      split; exact Or.inr (Or.inl rfl); exact Or.inl rfl
    by_cases h1 : !op && opc == 0b01010#5 && !(immh.getLsbD 3 && !q)
    · simp only [h1, Bool.true_or, ↓reduceIte] at hv hv64 ⊢
      cases q with
      | true =>
        simp only [↓reduceIte] at hv ⊢
        rw [hv rn (by simp)]
        exact fpPost_writeVReg128_advancePC hst hpc rd _
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hv64 ⊢
        rw [mapSimdLanes_false_eq_of_trunc64 (hv64 rn (by simp)) hes]
        exact fpPost_writeVReg128_advancePC hst hpc rd _
    · simp only [h1, Bool.false_eq_true, Bool.false_or, ↓reduceIte] at hv hv64 ⊢
      by_cases h2 : op && opc == 0b10100#5 && !immh.getLsbD 3
      · simp only [h2, Bool.true_or, ↓reduceIte] at hv hv64 ⊢
        cases q with
        | true =>
          simp only [↓reduceIte] at hv ⊢
          rw [hv rn (by simp)]
          exact fpPost_writeVReg128_advancePC hst hpc rd _
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hv64 ⊢
          have hrn : (s1.readVReg128 rn).truncate 64 = (s2.readVReg128 rn).truncate 64 := hv64 rn (by simp)
          rw [hrn]
          exact fpPost_writeVReg128_advancePC hst hpc rd _
      · simp only [h2, Bool.false_eq_true, Bool.false_or, ↓reduceIte] at hv hv64 ⊢
        by_cases h3 : op && opc == 0b00000#5 && !(immh.getLsbD 3 && !q)
        · simp only [h3, ↓reduceIte] at hv hv64 ⊢
          cases q with
          | true =>
            simp only [↓reduceIte] at hv ⊢
            rw [hv rn (by simp)]
            exact fpPost_writeVReg128_advancePC hst hpc rd _
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hv64 ⊢
            rw [mapSimdLanes_false_eq_of_trunc64 (hv64 rn (by simp)) hes]
            exact fpPost_writeVReg128_advancePC hst hpc rd _
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hv hv64 ⊢
          by_cases h4 : op && (opc == 0b01000#5 || opc == 0b01010#5) && !(immh.getLsbD 3 && !q)
          · simp only [h4, ↓reduceIte] at hv hv64 ⊢
            cases q with
            | true =>
              simp only [↓reduceIte] at hv ⊢
              rw [hv rn (by simp), hv rd (by simp)]
              exact fpPost_writeVReg128_advancePC hst hpc rd _
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hv64 ⊢
              rw [zipSimdLanes_false_eq_of_trunc64 (hv64 rn (by simp)) (hv64 rd (by simp)) hes]
              exact fpPost_writeVReg128_advancePC hst hpc rd _
          · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hv ⊢
            have hrn := hv rn (by simp)
            have hrd := hv rd (by simp)
            rw [hrn, hrd]
            exact fpPost_applySimdSatResult hst hpc rd hrd _ _

private theorem fpPost_simdInsDup {s1 s2 : Arm64.State} {q op : Bool} {imm5 : BitVec 5}
    {imm4 : BitVec 4} {rn rd : BitVec 5}
    (hag : FootprintAgrees (simdInsDupFootprint q op imm5 imm4 rn rd) s1 s2) :
    FootprintPost (simdInsDupFootprint q op imm5 imm4 rn rd) s1 s2
      (Arm64.execInstPure (.simdInsDup q op imm5 imm4 rn rd) s1)
      (Arm64.execInstPure (.simdInsDup q op imm5 imm4 rn rd) s2) := by
  obtain ⟨hst, hpc, _, _, _, hg, hv, _, _⟩ := hag
  unfold simdInsDupFootprint at hg hv ⊢
  dsimp only [Arm64.execInstPure]
  by_cases h0 : (imm5.extractLsb' 0 4) == 0#4
  · simp only [h0, ↓reduceIte]
    exact fpPost_setStatus hpc _
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hg hv ⊢
    generalize (if (imm5.extractLsb' 0 1) == 1#1 then 8
      else if (imm5.extractLsb' 0 2) == 2#2 then 16
      else if (imm5.extractLsb' 0 3) == 4#3 then 32 else 64) = esize at hg hv ⊢
    by_cases h1 : !op && imm4 == 0b0001#4 && !(esize == 64 && !q)
    · simp only [h1, ↓reduceIte] at hg ⊢
      rw [hg (Arm64.Reg.fromZRBits rn) (by simp)]
      exact fpPost_writeVReg128_advancePC hst hpc rd _
    · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hg hv ⊢
      by_cases h2 : !op && imm4 == 0b0000#4 && !(esize == 64 && !q)
      · simp only [h2, ↓reduceIte] at hv ⊢
        rw [hv rn (by simp)]
        exact fpPost_writeVReg128_advancePC hst hpc rd _
      · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hg hv ⊢
        by_cases h3 : q && !op && imm4 == 0b0011#4
        · simp only [h3, ↓reduceIte] at hg hv ⊢
          rw [hg (Arm64.Reg.fromZRBits rn) (by simp), hv rd (by simp)]
          exact fpPost_writeVReg128_advancePC hst hpc rd _
        · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hv ⊢
          by_cases h4 : !op && imm4 == 0b0111#4 && ((q && esize == 64) || (!q && decide (esize < 64)))
          · simp only [h4, ↓reduceIte] at hv ⊢
            rw [hv rn (by simp)]
            exact fpPost_writeReg_advancePC hst hpc _ _ _
          · simp only [h4, Bool.false_eq_true, ↓reduceIte] at hv ⊢
            by_cases h5 : !op && imm4 == 0b0101#4 &&
                ((q && decide (esize < 64)) || (!q && decide (esize < 32)))
            · simp only [h5, ↓reduceIte] at hv ⊢
              rw [hv rn (by simp)]
              exact fpPost_writeReg_advancePC hst hpc _ _ _
            · simp only [h5, Bool.false_eq_true, ↓reduceIte] at hv ⊢
              by_cases h6 : q && op
              · simp only [h6, ↓reduceIte] at hv ⊢
                rw [hv rn (by simp), hv rd (by simp)]
                exact fpPost_writeVReg128_advancePC hst hpc rd _
              · simp only [h6, Bool.false_eq_true, ↓reduceIte]
                exact fpPost_setStatus hpc _

private theorem fpPost_simdThreeSame {s1 s2 : Arm64.State} {q u : Bool} {size : BitVec 2}
    {rm opcode rn rd : BitVec 5}
    (hag : FootprintAgrees (simdThreeSameFootprint q u size rm opcode rn rd) s1 s2) :
    FootprintPost (simdThreeSameFootprint q u size rm opcode rn rd) s1 s2
      (Arm64.execInstPure (.simdThreeSame q u size rm opcode rn rd) s1)
      (Arm64.execInstPure (.simdThreeSame q u size rm opcode rn rd) s2) := by
  obtain ⟨hst, hpc, _, _, _, _, hv, _, _, _, hv64, _⟩ := hag
  unfold simdThreeSameFootprint at hv hv64 ⊢
  dsimp only [Arm64.execInstPure]
  have htruncQ_eq : ∀ a b : BitVec 128,
      (if q then a = b else a.truncate 64 = b.truncate 64) →
      (if q then a else (a.truncate 64).zeroExtend 128) =
      (if q then b else (b.truncate 64).zeroExtend 128) := by
    intro a b h; cases q <;> simp_all
  have he := bv2_esize_cases size
  by_cases h0 : opcode == 0b00011#5
  · simp only [h0, ↓reduceIte] at hv hv64 ⊢
    cases u with
    | false =>
      simp only [Bool.not_false, Bool.true_or, ↓reduceIte] at hv hv64 ⊢
      have hvn : if q then s1.readVReg128 rn = s2.readVReg128 rn
          else (s1.readVReg128 rn).truncate 64 = (s2.readVReg128 rn).truncate 64 := by
        cases q with
        | true => exact hv rn (by simp)
        | false => exact hv64 rn (by simp)
      have hvm : if q then s1.readVReg128 rm = s2.readVReg128 rm
          else (s1.readVReg128 rm).truncate 64 = (s2.readVReg128 rm).truncate 64 := by
        cases q with
        | true => exact hv rm (by simp)
        | false => exact hv64 rm (by simp)
      rcases bv2_cases size with rfl | rfl | rfl | rfl
      · simp only []
        rw [htruncQ_eq _ _ (by
          cases q with
          | true => simp only [↓reduceIte] at hvn hvm ⊢; rw [hvn, hvm]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hvn hvm ⊢
            rw [bv128_trunc64_and, bv128_trunc64_and, hvn, hvm])]
        cases q <;> exact fpPost_writeVReg128_advancePC hst hpc rd _
      · simp only []
        rw [htruncQ_eq _ _ (by
          cases q with
          | true => simp only [↓reduceIte] at hvn hvm ⊢; rw [hvn, hvm]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hvn hvm ⊢
            rw [bv128_trunc64_and, bv128_trunc64_and, bv128_trunc64_not, bv128_trunc64_not, hvn, hvm])]
        cases q <;> exact fpPost_writeVReg128_advancePC hst hpc rd _
      · simp only []
        rw [htruncQ_eq _ _ (by
          cases q with
          | true => simp only [↓reduceIte] at hvn hvm ⊢; rw [hvn, hvm]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hvn hvm ⊢
            rw [bv128_trunc64_or, bv128_trunc64_or, hvn, hvm])]
        cases q <;> exact fpPost_writeVReg128_advancePC hst hpc rd _
      · simp only []
        rw [htruncQ_eq _ _ (by
          cases q with
          | true => simp only [↓reduceIte] at hvn hvm ⊢; rw [hvn, hvm]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hvn hvm ⊢
            rw [bv128_trunc64_or, bv128_trunc64_or, bv128_trunc64_not, bv128_trunc64_not, hvn, hvm])]
        cases q <;> exact fpPost_writeVReg128_advancePC hst hpc rd _
    | true =>
      rcases bv2_cases size with rfl | rfl | rfl | rfl
      · simp only [Bool.not_true, Bool.false_or] at hv hv64 ⊢
        have hvn : if q then s1.readVReg128 rn = s2.readVReg128 rn
            else (s1.readVReg128 rn).truncate 64 = (s2.readVReg128 rn).truncate 64 := by
          cases q with | true => exact hv rn (by simp) | false => exact hv64 rn (by simp)
        have hvm : if q then s1.readVReg128 rm = s2.readVReg128 rm
            else (s1.readVReg128 rm).truncate 64 = (s2.readVReg128 rm).truncate 64 := by
          cases q with | true => exact hv rm (by simp) | false => exact hv64 rm (by simp)
        rw [htruncQ_eq _ _ (by
          cases q with
          | true => simp only [↓reduceIte] at hvn hvm ⊢; rw [hvn, hvm]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hvn hvm ⊢
            rw [bv128_trunc64_xor, bv128_trunc64_xor, hvn, hvm])]
        cases q <;> exact fpPost_writeVReg128_advancePC hst hpc rd _
      · simp only [Bool.not_true, Bool.false_or, Bool.true_and] at hv hv64 ⊢
        have hvn : if q then s1.readVReg128 rn = s2.readVReg128 rn
            else (s1.readVReg128 rn).truncate 64 = (s2.readVReg128 rn).truncate 64 := by
          cases q with | true => exact hv rn (by simp) | false => exact hv64 rn (by simp)
        have hvm : if q then s1.readVReg128 rm = s2.readVReg128 rm
            else (s1.readVReg128 rm).truncate 64 = (s2.readVReg128 rm).truncate 64 := by
          cases q with | true => exact hv rm (by simp) | false => exact hv64 rm (by simp)
        have hvd : if q then s1.readVReg128 rd = s2.readVReg128 rd
            else (s1.readVReg128 rd).truncate 64 = (s2.readVReg128 rd).truncate 64 := by
          cases q with | true => exact hv rd (by simp) | false => exact hv64 rd (by simp)
        rw [htruncQ_eq _ _ (by
          cases q with
          | true => simp only [↓reduceIte] at hvn hvm hvd ⊢; rw [hvn, hvm, hvd]
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hvn hvm hvd ⊢
            rw [bv128_trunc64_xor, bv128_trunc64_xor, bv128_trunc64_and, bv128_trunc64_and,
                bv128_trunc64_xor, bv128_trunc64_xor, hvn, hvm, hvd])]
        cases q <;> exact fpPost_writeVReg128_advancePC hst hpc rd _
      · simp only [Bool.not_true, Bool.false_or, Bool.true_and] at hv hv64 ⊢
        have hbit : (opcode == 0b00011#5 && true && (0b10#2 == 0b10#2 || 0b10#2 == 0b11#2)) = true := by
          simp [h0]
        obtain ⟨res, hres⟩ := evalSimdThreeSameExt_acc_ok q true 0b10#2 opcode
          (s2.readVReg128 rd) (s2.readVReg128 rn) (s2.readVReg128 rm) (Or.inl hbit)
        cases q with
        | true =>
          simp only [↓reduceIte] at hv ⊢
          rw [hv rn (by simp), hv rm (by simp), hv rd (by simp), hres]
          exact fpPost_applySimdSatResult_ok hst hpc rd res _
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hv64 ⊢
          rw [evalSimdThreeSameExt_false_eq_of_trunc64 true 0b10#2 opcode
                (hv64 rd (by simp)) (hv64 rn (by simp)) (hv64 rm (by simp)),
              evalSimdThreeSameExtSatFlags_false_eq_of_trunc64 true 0b10#2 opcode
                (hv64 rn (by simp)) (hv64 rm (by simp)), hres]
          exact fpPost_applySimdSatResult_ok hst hpc rd res _
      · simp only [Bool.not_true, Bool.false_or, Bool.true_and] at hv hv64 ⊢
        have hbit : (opcode == 0b00011#5 && true && (0b11#2 == 0b10#2 || 0b11#2 == 0b11#2)) = true := by
          simp [h0]
        obtain ⟨res, hres⟩ := evalSimdThreeSameExt_acc_ok q true 0b11#2 opcode
          (s2.readVReg128 rd) (s2.readVReg128 rn) (s2.readVReg128 rm) (Or.inl hbit)
        cases q with
        | true =>
          simp only [↓reduceIte] at hv ⊢
          rw [hv rn (by simp), hv rm (by simp), hv rd (by simp), hres]
          exact fpPost_applySimdSatResult_ok hst hpc rd res _
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hv64 ⊢
          rw [evalSimdThreeSameExt_false_eq_of_trunc64 true 0b11#2 opcode
                (hv64 rd (by simp)) (hv64 rn (by simp)) (hv64 rm (by simp)),
              evalSimdThreeSameExtSatFlags_false_eq_of_trunc64 true 0b11#2 opcode
                (hv64 rn (by simp)) (hv64 rm (by simp)), hres]
          exact fpPost_applySimdSatResult_ok hst hpc rd res _
  · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hv hv64 ⊢
    by_cases hsq : size == 0b11#2 && !q
    · simp only [hsq, ↓reduceIte]
      obtain ⟨msg, h1e, h2e, hf1, hf2⟩ := evalSimdThreeSameExt_invalid_err q u size opcode
        (s1.readVReg128 rd) (s2.readVReg128 rd) (s1.readVReg128 rn) (s2.readVReg128 rn)
        (s1.readVReg128 rm) (s2.readVReg128 rm) (Bool.eq_false_iff.mpr h0) (Or.inl hsq)
      rw [h1e, h2e, hf1, hf2]
      exact fpPost_setStatus hpc _
    · simp only [hsq, Bool.false_eq_true, ↓reduceIte] at hv hv64 ⊢
      have hzip_step : ∀ (f : BitVec 128 → BitVec 128 → BitVec 128),
          (if q then (∀ v ∈ [rn, rm], s1.readVReg128 v = s2.readVReg128 v)
           else (∀ v ∈ [rn, rm], s1.readVReg64 v = s2.readVReg64 v)) →
          AsmCore.zipSimdLanes q (8 <<< size.toNat) (s1.readVReg128 rn) (s1.readVReg128 rm) f =
          AsmCore.zipSimdLanes q (8 <<< size.toNat) (s2.readVReg128 rn) (s2.readVReg128 rm) f := by
        intro f hreg
        cases q with
        | true => rw [hreg rn (by simp), hreg rm (by simp)]
        | false => exact zipSimdLanes_false_eq_of_trunc64 (hreg rn (by simp)) (hreg rm (by simp)) he f
      by_cases h1 : opcode == 0b10000#5
      · simp only [h1, Bool.true_or, ↓reduceIte] at hv hv64 ⊢
        rw [hzip_step _ (by cases q with | true => exact hv | false => exact hv64)]
        cases q <;> exact fpPost_writeVReg128_advancePC hst hpc rd _
      · simp only [h1, Bool.false_eq_true, Bool.false_or, ↓reduceIte] at hv hv64 ⊢
        by_cases h2 : opcode == 0b10001#5
        · simp only [h2, Bool.true_or, ↓reduceIte] at hv hv64 ⊢
          rw [hzip_step _ (by cases q with | true => exact hv | false => exact hv64)]
          cases q <;> exact fpPost_writeVReg128_advancePC hst hpc rd _
        · simp only [h2, Bool.false_eq_true, Bool.false_or, ↓reduceIte] at hv hv64 ⊢
          by_cases h3 : opcode == 0b00111#5
          · simp only [h3, Bool.true_or, ↓reduceIte] at hv hv64 ⊢
            rw [hzip_step _ (by cases q with | true => exact hv | false => exact hv64)]
            cases q <;> exact fpPost_writeVReg128_advancePC hst hpc rd _
          · simp only [h3, Bool.false_eq_true, Bool.false_or, ↓reduceIte] at hv hv64 ⊢
            by_cases h4 : opcode == 0b00110#5
            · simp only [h4, Bool.true_or, ↓reduceIte] at hv hv64 ⊢
              rw [hzip_step _ (by cases q with | true => exact hv | false => exact hv64)]
              cases q <;> exact fpPost_writeVReg128_advancePC hst hpc rd _
            · simp only [h4, Bool.false_eq_true, Bool.false_or, ↓reduceIte] at hv hv64 ⊢
              by_cases h5 : opcode == 0b01000#5
              · simp only [h5, Bool.true_or, ↓reduceIte] at hv hv64 ⊢
                rw [hzip_step _ (by cases q with | true => exact hv | false => exact hv64)]
                cases q <;> exact fpPost_writeVReg128_advancePC hst hpc rd _
              · simp only [h5, Bool.false_eq_true, Bool.false_or, ↓reduceIte] at hv hv64 ⊢
                by_cases h6 : !u && opcode == 0b10111#5
                · simp only [h6, ↓reduceIte] at hv hv64 ⊢
                  cases q with
                  | true =>
                    simp only [↓reduceIte] at hv ⊢
                    rw [hv rn (by simp), hv rm (by simp)]
                    exact fpPost_writeVReg128_advancePC hst hpc rd _
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte] at hv64 ⊢
                    have hsz : size = 0b00#2 ∨ size = 0b01#2 ∨ size = 0b10#2 := by
                      rcases size with ⟨val, hlt⟩
                      match val, hlt with
                      | 0, _ => exact Or.inl rfl
                      | 1, _ => exact Or.inr (Or.inl rfl)
                      | 2, _ => exact Or.inr (Or.inr rfl)
                      | 3, _ => simp at hsq
                    have hloop :
                        (forIn (m := Id) [0:64 / (8 <<< size.toNat)] (0#128 : BitVec 128) fun i acc =>
                          pure (ForInStep.yield (acc |||
                            ((AsmCore.getSimdLane (if i < 64 / (8 <<< size.toNat) / 2 then s1.readVReg128 rn else s1.readVReg128 rm)
                                (8 <<< size.toNat) (2 * if i < 64 / (8 <<< size.toNat) / 2 then i else i - 64 / (8 <<< size.toNat) / 2) +
                              AsmCore.getSimdLane (if i < 64 / (8 <<< size.toNat) / 2 then s1.readVReg128 rn else s1.readVReg128 rm)
                                (8 <<< size.toNat) (2 * (if i < 64 / (8 <<< size.toNat) / 2 then i else i - 64 / (8 <<< size.toNat) / 2) + 1)) &&&
                              ((1#128 <<< (8 <<< size.toNat)) - 1#128)) <<< (i * (8 <<< size.toNat))))).run =
                        (forIn (m := Id) [0:64 / (8 <<< size.toNat)] (0#128 : BitVec 128) fun i acc =>
                          pure (ForInStep.yield (acc |||
                            ((AsmCore.getSimdLane (if i < 64 / (8 <<< size.toNat) / 2 then s2.readVReg128 rn else s2.readVReg128 rm)
                                (8 <<< size.toNat) (2 * if i < 64 / (8 <<< size.toNat) / 2 then i else i - 64 / (8 <<< size.toNat) / 2) +
                              AsmCore.getSimdLane (if i < 64 / (8 <<< size.toNat) / 2 then s2.readVReg128 rn else s2.readVReg128 rm)
                                (8 <<< size.toNat) (2 * (if i < 64 / (8 <<< size.toNat) / 2 then i else i - 64 / (8 <<< size.toNat) / 2) + 1)) &&&
                              ((1#128 <<< (8 <<< size.toNat)) - 1#128)) <<< (i * (8 <<< size.toNat))))).run := by
                      apply forIn_range_congr; intro k _ hlt acc
                      have h2j0 : (2 * (if k < 64 / (8 <<< size.toNat) / 2 then k else k - 64 / (8 <<< size.toNat) / 2) + 1) * (8 <<< size.toNat) ≤ 64 := by
                        rcases hsz with rfl | rfl | rfl <;>
                          (simp only [show 8 <<< (0b00#2).toNat = 8 from rfl, show 8 <<< (0b01#2).toNat = 16 from rfl,
                            show 8 <<< (0b10#2).toNat = 32 from rfl] at hlt ⊢; split <;> omega)
                      have h2j1 : (2 * (if k < 64 / (8 <<< size.toNat) / 2 then k else k - 64 / (8 <<< size.toNat) / 2) + 1 + 1) * (8 <<< size.toNat) ≤ 64 := by
                        rcases hsz with rfl | rfl | rfl <;>
                          (simp only [show 8 <<< (0b00#2).toNat = 8 from rfl, show 8 <<< (0b01#2).toNat = 16 from rfl,
                            show 8 <<< (0b10#2).toNat = 32 from rfl] at hlt ⊢; split <;> omega)
                      have hsrc_tr : (if k < 64 / (8 <<< size.toNat) / 2 then s1.readVReg128 rn else s1.readVReg128 rm).truncate 64 =
                          (if k < 64 / (8 <<< size.toNat) / 2 then s2.readVReg128 rn else s2.readVReg128 rm).truncate 64 := by
                        split; exact hv64 rn (by simp); exact hv64 rm (by simp)
                      rw [bv128_getSimdLane_eq_of_trunc64 hsrc_tr h2j0,
                          bv128_getSimdLane_eq_of_trunc64 hsrc_tr h2j1]
                    change FootprintPost _ s1 s2
                      (s1.writeVReg128 rd (forIn (m := Id) [0:64 / (8 <<< size.toNat)] (0#128 : BitVec 128) _).run).advancePC
                      (s2.writeVReg128 rd (forIn (m := Id) [0:64 / (8 <<< size.toNat)] (0#128 : BitVec 128) _).run).advancePC
                    rw [hloop]
                    exact fpPost_writeVReg128_advancePC hst hpc rd _
                · simp only [h6, Bool.false_eq_true, ↓reduceIte] at hv hv64 ⊢
                  by_cases hno :
                      (((opcode == 0b00000#5 || opcode == 0b00010#5 || opcode == 0b00100#5 ||
                         opcode == 0b01100#5 || opcode == 0b01101#5 || opcode == 0b01110#5 ||
                         opcode == 0b10100#5 || opcode == 0b10101#5) && size != 0b11#2) ||
                       opcode == 0b00001#5 || opcode == 0b00101#5 ||
                       opcode == 0b01001#5 || opcode == 0b01010#5 || opcode == 0b01011#5 ||
                       (!u && opcode == 0b10011#5 && size != 0b11#2) ||
                       (u && opcode == 0b10011#5 && size == 0b00#2) ||
                       (opcode == 0b10110#5 && (size == 0b01#2 || size == 0b10#2))) = true
                  · simp only [hno, ↓reduceIte] at hv hv64 ⊢
                    obtain ⟨res, hres1, hres2⟩ := evalSimdThreeSameExt_noReadRd q u size opcode
                      (s1.readVReg128 rd) (s2.readVReg128 rd) (s2.readVReg128 rn) (s2.readVReg128 rm)
                      (Bool.eq_false_iff.mpr h0) (Bool.eq_false_iff.mpr hsq) hno
                    cases q with
                    | true =>
                      simp only [↓reduceIte] at hv ⊢
                      rw [hv rn (by simp), hv rm (by simp), hres1, hres2]
                      exact fpPost_applySimdSatResult_ok hst hpc rd res _
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte] at hv64 ⊢
                      rw [evalSimdThreeSameExt_false_eq_of_trunc64 u size opcode (vd1 := s1.readVReg128 rd)
                            (vd2 := s1.readVReg128 rd) rfl (hv64 rn (by simp)) (hv64 rm (by simp)),
                          evalSimdThreeSameExtSatFlags_false_eq_of_trunc64 u size opcode
                            (hv64 rn (by simp)) (hv64 rm (by simp)), hres1, hres2]
                      exact fpPost_applySimdSatResult_ok hst hpc rd res _
                  · simp only [Bool.eq_false_iff.mpr hno, Bool.false_eq_true, ↓reduceIte] at hv hv64 ⊢
                    by_cases hacc : ((opcode == 0b01111#5 || opcode == 0b10010#5) && size != 0b11#2) = true
                    · simp only [hacc, ↓reduceIte] at hv hv64 ⊢
                      obtain ⟨res, hres⟩ := evalSimdThreeSameExt_acc_ok q u size opcode
                        (s2.readVReg128 rd) (s2.readVReg128 rn) (s2.readVReg128 rm) (Or.inr hacc)
                      cases q with
                      | true =>
                        simp only [↓reduceIte] at hv ⊢
                        rw [hv rn (by simp), hv rm (by simp), hv rd (by simp), hres]
                        exact fpPost_applySimdSatResult_ok hst hpc rd res _
                      | false =>
                        simp only [Bool.false_eq_true, ↓reduceIte] at hv64 ⊢
                        rw [evalSimdThreeSameExt_false_eq_of_trunc64 u size opcode
                              (hv64 rd (by simp)) (hv64 rn (by simp)) (hv64 rm (by simp)),
                            evalSimdThreeSameExtSatFlags_false_eq_of_trunc64 u size opcode
                              (hv64 rn (by simp)) (hv64 rm (by simp)), hres]
                        exact fpPost_applySimdSatResult_ok hst hpc rd res _
                    · simp only [Bool.eq_false_iff.mpr hacc, Bool.false_eq_true, ↓reduceIte]
                      obtain ⟨msg, h1e, h2e, hf1, hf2⟩ := evalSimdThreeSameExt_invalid_err q u size opcode
                        (s1.readVReg128 rd) (s2.readVReg128 rd) (s1.readVReg128 rn) (s2.readVReg128 rn)
                        (s1.readVReg128 rm) (s2.readVReg128 rm) (Bool.eq_false_iff.mpr h0)
                        (Or.inr ⟨Bool.eq_false_iff.mpr hno, Bool.eq_false_iff.mpr hacc⟩)
                      rw [h1e, h2e, hf1, hf2]
                      exact fpPost_setStatus hpc _

private theorem fpPost_simdTwoRegMisc {s1 s2 : Arm64.State} {q u : Bool} {size : BitVec 2}
    {opcode rn rd : BitVec 5}
    (hag : FootprintAgrees (simdTwoRegMiscFootprint q u size opcode rn rd) s1 s2) :
    FootprintPost (simdTwoRegMiscFootprint q u size opcode rn rd) s1 s2
      (Arm64.execInstPure (.simdTwoRegMisc q u size opcode rn rd) s1)
      (Arm64.execInstPure (.simdTwoRegMisc q u size opcode rn rd) s2) := by
  obtain ⟨hst, hpc, _, _, _, _, hv, _, _, _, hv64, _⟩ := hag
  unfold simdTwoRegMiscFootprint at hv hv64 ⊢
  dsimp only [Arm64.execInstPure]
  have he := bv2_esize_cases size
  by_cases h1 : !u && opcode == 0b00000#5 && size != 0b11#2
  · simp only [h1, Bool.true_or, ↓reduceIte] at hv hv64 ⊢
    cases q with
    | true =>
      simp only [↓reduceIte] at hv ⊢
      rw [hv rn (by simp)]
      exact fpPost_writeVReg128_advancePC hst hpc rd _
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hv64 ⊢
      have hrn : (s1.readVReg128 rn).truncate 64 = (s2.readVReg128 rn).truncate 64 := hv64 rn (by simp)
      rw [hrn]
      exact fpPost_writeVReg128_advancePC hst hpc rd _
  · simp only [h1, Bool.false_eq_true, Bool.false_or, ↓reduceIte] at hv hv64 ⊢
    by_cases h2 : (u && opcode == 0b00000#5 && decide (size.toNat < 2)) = true
    · simp only [h2, Bool.true_or, ↓reduceIte] at hv hv64 ⊢
      cases q with
      | true =>
        simp only [↓reduceIte] at hv ⊢
        rw [hv rn (by simp)]
        exact fpPost_writeVReg128_advancePC hst hpc rd _
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hv64 ⊢
        have hrn := hv64 rn (by simp)
        rw [bv128_extractLsb'_eq_of_trunc64 hrn (start := 0) (len := 32) (by omega),
            bv128_extractLsb'_eq_of_trunc64 hrn (start := 32) (len := 32) (by omega)]
        exact fpPost_writeVReg128_advancePC hst hpc rd _
    · have h2f : (u && opcode == 0b00000#5 && decide (size.toNat < 2)) = false :=
        Bool.eq_false_iff.mpr h2
      simp only [h2f, Bool.false_eq_true, Bool.false_or, ↓reduceIte] at hv hv64 ⊢
      have hmap_case : ∀ (f : BitVec 128 → BitVec 128),
          (if q then (∀ v ∈ [rn], s1.readVReg128 v = s2.readVReg128 v)
           else (∀ v ∈ [rn], s1.readVReg64 v = s2.readVReg64 v)) →
          AsmCore.mapSimdLanes q (8 <<< size.toNat) (s1.readVReg128 rn) f =
          AsmCore.mapSimdLanes q (8 <<< size.toNat) (s2.readVReg128 rn) f := by
        intro f hr
        cases q with
        | true => rw [hr rn (by simp)]
        | false => exact mapSimdLanes_false_eq_of_trunc64 (hr rn (by simp)) he f
      by_cases h3 : !u && opcode == 0b01000#5 && !(size == 0b11#2 && !q)
      · simp only [h3, Bool.true_or, ↓reduceIte] at hv hv64 ⊢
        rw [hmap_case _ (by cases q with | true => exact hv | false => exact hv64)]
        cases q <;> exact fpPost_writeVReg128_advancePC hst hpc rd _
      · simp only [h3, Bool.false_eq_true, Bool.false_or, ↓reduceIte] at hv hv64 ⊢
        by_cases h4 : u && opcode == 0b01000#5 && !(size == 0b11#2 && !q)
        · simp only [h4, Bool.true_or, ↓reduceIte] at hv hv64 ⊢
          rw [hmap_case _ (by cases q with | true => exact hv | false => exact hv64)]
          cases q <;> exact fpPost_writeVReg128_advancePC hst hpc rd _
        · simp only [h4, Bool.false_eq_true, Bool.false_or, ↓reduceIte] at hv hv64 ⊢
          by_cases h5 : !u && opcode == 0b01001#5 && !(size == 0b11#2 && !q)
          · simp only [h5, Bool.true_or, ↓reduceIte] at hv hv64 ⊢
            rw [hmap_case _ (by cases q with | true => exact hv | false => exact hv64)]
            cases q <;> exact fpPost_writeVReg128_advancePC hst hpc rd _
          · simp only [h5, Bool.false_eq_true, Bool.false_or, ↓reduceIte] at hv hv64 ⊢
            by_cases h6 : u && opcode == 0b01001#5 && !(size == 0b11#2 && !q)
            · simp only [h6, Bool.true_or, ↓reduceIte] at hv hv64 ⊢
              rw [hmap_case _ (by cases q with | true => exact hv | false => exact hv64)]
              cases q <;> exact fpPost_writeVReg128_advancePC hst hpc rd _
            · simp only [h6, Bool.false_eq_true, Bool.false_or, ↓reduceIte] at hv hv64 ⊢
              by_cases h7 : !u && opcode == 0b01010#5 && !(size == 0b11#2 && !q)
              · simp only [h7, Bool.true_or, ↓reduceIte] at hv hv64 ⊢
                rw [hmap_case _ (by cases q with | true => exact hv | false => exact hv64)]
                cases q <;> exact fpPost_writeVReg128_advancePC hst hpc rd _
              · simp only [h7, Bool.false_eq_true, Bool.false_or, ↓reduceIte] at hv hv64 ⊢
                by_cases h8 : u && opcode == 0b00101#5 && size == 0b00#2
                · simp only [h8, Bool.true_or, ↓reduceIte] at hv hv64 ⊢
                  cases q with
                  | true =>
                    simp only [↓reduceIte] at hv ⊢
                    rw [hv rn (by simp)]
                    exact fpPost_writeVReg128_advancePC hst hpc rd _
                  | false =>
                    simp only [Bool.false_eq_true, ↓reduceIte] at hv64 ⊢
                    have hrn : (s1.readVReg128 rn).truncate 64 = (s2.readVReg128 rn).truncate 64 := hv64 rn (by simp)
                    rw [bv128_trunc64_not, bv128_trunc64_not, hrn]
                    exact fpPost_writeVReg128_advancePC hst hpc rd _
                · simp only [h8, Bool.false_eq_true, Bool.false_or, ↓reduceIte] at hv hv64 ⊢
                  by_cases h9 : !u && opcode == 0b00101#5 && size == 0b00#2
                  · simp only [h9, ↓reduceIte] at hv hv64 ⊢
                    cases q with
                    | true =>
                      simp only [↓reduceIte] at hv ⊢
                      rw [hv rn (by simp)]
                      exact fpPost_writeVReg128_advancePC hst hpc rd _
                    | false =>
                      simp only [Bool.false_eq_true, ↓reduceIte] at hv64 ⊢
                      rw [mapSimdLanes_false_eq_of_trunc64 (hv64 rn (by simp)) (Or.inl rfl)]
                      exact fpPost_writeVReg128_advancePC hst hpc rd _
                  · simp only [h9, Bool.false_eq_true, ↓reduceIte] at hv ⊢
                    have hrn := hv rn (by simp)
                    have hrd := hv rd (by simp)
                    rw [hrn, hrd]
                    exact fpPost_applySimdSatResult hst hpc rd hrd _ _

private theorem fpPost_simdTbl {s1 s2 : Arm64.State} {q : Bool} {rm : BitVec 5} {len : BitVec 2}
    {isTbx : Bool} {rn rd : BitVec 5}
    (hag : FootprintAgrees
      (if q then { readVregs := simdTblReadRegs rn rm rd isTbx len, writeVreg := some rd }
       else { readVregs := simdTblTableRegs rn len,
              readVregsLo64 := if isTbx then [rm, rd] else [rm],
              writeVreg := some rd }) s1 s2) :
    FootprintPost
      (if q then { readVregs := simdTblReadRegs rn rm rd isTbx len, writeVreg := some rd }
       else { readVregs := simdTblTableRegs rn len,
              readVregsLo64 := if isTbx then [rm, rd] else [rm],
              writeVreg := some rd })
      s1 s2 (Arm64.execInstPure (.simdTbl q rm len isTbx rn rd) s1)
      (Arm64.execInstPure (.simdTbl q rm len isTbx rn rd) s2) := by
  obtain ⟨hst, hpc, _, _, _, _, hv, _, _, _, hv64, _⟩ := hag
  have htbl : ∀ i < 16 * (len.toNat + 1),
      s1.readVReg128 (rn + BitVec.ofNat 5 (i / 16)) =
      s2.readVReg128 (rn + BitVec.ofNat 5 (i / 16)) := by
    intro i hi
    apply hv
    cases q <;> rcases len with ⟨val, hlt⟩ <;>
    (simp only [BitVec.toNat_ofFin] at hi
     match val, hlt with
     | 0, _ =>
       have hd : i / 16 = 0 := by omega
       rw [hd]; cases isTbx <;> simp [simdTblReadRegs, simdTblTableRegs]
     | 1, _ =>
       have hd : i / 16 = 0 ∨ i / 16 = 1 := by omega
       rcases hd with h | h <;> rw [h] <;> cases isTbx <;> simp [simdTblReadRegs, simdTblTableRegs]
     | 2, _ =>
       have hd : i / 16 = 0 ∨ i / 16 = 1 ∨ i / 16 = 2 := by omega
       rcases hd with h | h | h <;> rw [h] <;> cases isTbx <;> simp [simdTblReadRegs, simdTblTableRegs]
     | 3, _ =>
       have hd : i / 16 = 0 ∨ i / 16 = 1 ∨ i / 16 = 2 ∨ i / 16 = 3 := by omega
       rcases hd with h | h | h | h <;> rw [h] <;> cases isTbx <;> simp [simdTblReadRegs, simdTblTableRegs])
  dsimp only [Arm64.execInstPure]
  cases q with
  | true =>
    simp only [↓reduceIte] at hv ⊢
    have hrm : s1.readVReg128 rm = s2.readVReg128 rm := by
      apply hv; rcases len with ⟨val, hlt⟩
      match val, hlt with | 0, _ | 1, _ | 2, _ | 3, _ => cases isTbx <;> simp [simdTblReadRegs]
    have htbx : isTbx = true → s1.readVReg128 rd = s2.readVReg128 rd := by
      intro h; subst h; apply hv; rcases len with ⟨val, hlt⟩
      match val, hlt with | 0, _ | 1, _ | 2, _ | 3, _ => simp [simdTblReadRegs]
    have hres :
        (forIn (m := Id) [0:16] (0#128 : BitVec 128) fun i acc =>
          let idx := ((s1.readVReg128 rm >>> (i * 8)) &&& 0xff#128).toNat
          let b : BitVec 128 :=
            if idx < 16 * (len.toNat + 1) then
              ((s1.readVReg128 (rn + BitVec.ofNat 5 (idx / 16))) >>> ((idx % 16) * 8)) &&& 0xff#128
            else if isTbx then (s1.readVReg128 rd >>> (i * 8)) &&& 0xff#128 else 0#128
          pure (ForInStep.yield (acc ||| (b <<< (i * 8))))).run =
        (forIn (m := Id) [0:16] (0#128 : BitVec 128) fun i acc =>
          let idx := ((s2.readVReg128 rm >>> (i * 8)) &&& 0xff#128).toNat
          let b : BitVec 128 :=
            if idx < 16 * (len.toNat + 1) then
              ((s2.readVReg128 (rn + BitVec.ofNat 5 (idx / 16))) >>> ((idx % 16) * 8)) &&& 0xff#128
            else if isTbx then (s2.readVReg128 rd >>> (i * 8)) &&& 0xff#128 else 0#128
          pure (ForInStep.yield (acc ||| (b <<< (i * 8))))).run := by
      apply forIn_range_congr; intro i _ _ acc
      dsimp only; rw [hrm]; split
      · rename_i hlt; rw [htbl _ hlt]
      · cases isTbx; rfl; simp [htbx rfl]
    change FootprintPost _ s1 s2
      (s1.writeVReg128 rd (forIn (m := Id) [0:16] (0#128 : BitVec 128) _).run).advancePC
      (s2.writeVReg128 rd (forIn (m := Id) [0:16] (0#128 : BitVec 128) _).run).advancePC
    rw [hres]
    exact fpPost_writeVReg128_advancePC hst hpc rd _
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hv64 ⊢
    have hrm64 : (s1.readVReg128 rm).truncate 64 = (s2.readVReg128 rm).truncate 64 := by
      apply hv64; cases isTbx <;> simp
    have htbx64 : isTbx = true → (s1.readVReg128 rd).truncate 64 = (s2.readVReg128 rd).truncate 64 := by
      intro h; subst h; apply hv64; simp
    have hbyteEq : ∀ {v1 v2 : BitVec 128}, v1.truncate 64 = v2.truncate 64 →
        ∀ i < 8, (v1 >>> (i * 8)) &&& 0xff#128 = (v2 >>> (i * 8)) &&& 0xff#128 := by
      intro v1 v2 ht i hi
      have h := bv128_getSimdLane_eq_of_trunc64 ht (esize := 8) (idx := i) (by omega)
      simpa [AsmCore.getSimdLane] using h
    have hres :
        (forIn (m := Id) [0:8] (0#128 : BitVec 128) fun i acc =>
          let idx := ((s1.readVReg128 rm >>> (i * 8)) &&& 0xff#128).toNat
          let b : BitVec 128 :=
            if idx < 16 * (len.toNat + 1) then
              ((s1.readVReg128 (rn + BitVec.ofNat 5 (idx / 16))) >>> ((idx % 16) * 8)) &&& 0xff#128
            else if isTbx then (s1.readVReg128 rd >>> (i * 8)) &&& 0xff#128 else 0#128
          pure (ForInStep.yield (acc ||| (b <<< (i * 8))))).run =
        (forIn (m := Id) [0:8] (0#128 : BitVec 128) fun i acc =>
          let idx := ((s2.readVReg128 rm >>> (i * 8)) &&& 0xff#128).toNat
          let b : BitVec 128 :=
            if idx < 16 * (len.toNat + 1) then
              ((s2.readVReg128 (rn + BitVec.ofNat 5 (idx / 16))) >>> ((idx % 16) * 8)) &&& 0xff#128
            else if isTbx then (s2.readVReg128 rd >>> (i * 8)) &&& 0xff#128 else 0#128
          pure (ForInStep.yield (acc ||| (b <<< (i * 8))))).run := by
      apply forIn_range_congr; intro i _ hi acc
      dsimp only; rw [hbyteEq hrm64 i hi]; split
      · rename_i hlt; rw [htbl _ hlt]
      · cases isTbx
        · rfl
        · simp [hbyteEq (htbx64 rfl) i hi]
    change FootprintPost _ s1 s2
      (s1.writeVReg128 rd (forIn (m := Id) [0:8] (0#128 : BitVec 128) _).run).advancePC
      (s2.writeVReg128 rd (forIn (m := Id) [0:8] (0#128 : BitVec 128) _).run).advancePC
    rw [hres]
    exact fpPost_writeVReg128_advancePC hst hpc rd _

private theorem zipSimdLanes_indep_vm (q : Bool) (esize : Nat) (vn vm1 vm2 : BitVec 128)
    (f : BitVec 128 → BitVec 128) :
    AsmCore.zipSimdLanes q esize vn vm1 (fun a _ => f a) =
    AsmCore.zipSimdLanes q esize vn vm2 (fun a _ => f a) := rfl

private theorem validSimdScalarShiftImm_opcode_cases :
    ∀ (u : Bool) (immh : BitVec 4) (opcode : BitVec 5),
      Arm64.validSimdScalarShiftImm u immh opcode = true →
      opcode = 0#5 ∨ opcode = 2#5 ∨ opcode = 4#5 ∨ opcode = 6#5 ∨
      opcode = 8#5 ∨ opcode = 10#5 ∨ opcode = 12#5 ∨ opcode = 14#5 ∨
      opcode = 16#5 ∨ opcode = 17#5 ∨ opcode = 18#5 ∨ opcode = 19#5 ∨
      opcode = 28#5 ∨ opcode = 31#5 := by
  decide

private theorem evalSimdScalarShiftImm_eq_ok (u : Bool) (immh : BitVec 4) (immb : BitVec 3)
    (opcode : BitVec 5) {vd1 vd2 vn1 vn2 : BitVec 128}
    (hval : Arm64.validSimdScalarShiftImm u immh opcode = true)
    (hn : vn1.truncate 64 = vn2.truncate 64)
    (hd : (opcode == 0b00010#5 || opcode == 0b00110#5 ||
           (u && (opcode == 0b01000#5 || opcode == 0b01010#5))) = true →
          vd1.truncate 64 = vd2.truncate 64) :
    ∃ res fl,
      Arm64.evalSimdScalarShiftImm u immh immb opcode vd1 vn1 = (.ok res, fl) ∧
      Arm64.evalSimdScalarShiftImm u immh immb opcode vd2 vn2 = (.ok res, fl) := by
  have hopc := validSimdScalarShiftImm_opcode_cases u immh opcode hval
  unfold Arm64.validSimdScalarShiftImm at hval
  simp only [Bool.and_eq_true] at hval
  obtain ⟨_, hval⟩ := hval
  let esize : Nat := if immh.getLsbD 3 then 64 else if immh.getLsbD 2 then 32
    else if immh.getLsbD 1 then 16 else 8
  have he64 : esize ≤ 64 := by
    dsimp only [esize]
    split
    · omega
    · split
      · omega
      · split <;> omega
  have hlow64n : Arm64.simdLowBits 64 vn1 = Arm64.simdLowBits 64 vn2 :=
    bv128_simdLowBits_eq_of_trunc64 hn (Nat.le_refl 64)
  have hlowEn : Arm64.simdLowBits esize vn1 = Arm64.simdLowBits esize vn2 :=
    bv128_simdLowBits_eq_of_trunc64 hn he64
  dsimp only [esize] at hlowEn
  rcases hopc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- 0#5
    unfold Arm64.evalSimdScalarShiftImm
    simp only [BitVec.toNat_ofNat, hlow64n]
    unfold AsmCore.evalSimdImmShiftNonZeroExt
    have hif1 : (((0#5 == 0b00000#5 || 0#5 == 0b00010#5 || 0#5 == 0b00100#5 || 0#5 == 0b00110#5) &&
        !(immh.getLsbD 3 && !true)) = true) := by cases immh.getLsbD 3 <;> rfl
    have hif2 : ((0#5 == 0b00010#5 || 0#5 == 0b00110#5) = false) := rfl
    simp only [hif1, hif2, Bool.false_eq_true, ↓reduceIte, Except.map]
    rw [zipSimdLanes_indep_vm _ _ _ (Arm64.simdLowBits 64 vd1) (Arm64.simdLowBits 64 vd2)]
    exact ⟨_, _, rfl, rfl⟩
  · -- 2#5
    have hd' := hd (by simp)
    have hlow64d := bv128_simdLowBits_eq_of_trunc64 hd' (Nat.le_refl 64)
    unfold Arm64.evalSimdScalarShiftImm
    simp only [BitVec.toNat_ofNat, hlow64n, hlow64d]
    unfold AsmCore.evalSimdImmShiftNonZeroExt
    have hif1 : (((2#5 == 0b00000#5 || 2#5 == 0b00010#5 || 2#5 == 0b00100#5 || 2#5 == 0b00110#5) &&
        !(immh.getLsbD 3 && !true)) = true) := by cases immh.getLsbD 3 <;> rfl
    simp only [hif1, ↓reduceIte, Except.map]
    exact ⟨_, _, rfl, rfl⟩
  · -- 4#5
    unfold Arm64.evalSimdScalarShiftImm
    simp only [BitVec.toNat_ofNat, hlow64n]
    unfold AsmCore.evalSimdImmShiftNonZeroExt
    have hif1 : (((4#5 == 0b00000#5 || 4#5 == 0b00010#5 || 4#5 == 0b00100#5 || 4#5 == 0b00110#5) &&
        !(immh.getLsbD 3 && !true)) = true) := by cases immh.getLsbD 3 <;> rfl
    have hif2 : ((4#5 == 0b00010#5 || 4#5 == 0b00110#5) = false) := rfl
    simp only [hif1, hif2, Bool.false_eq_true, ↓reduceIte, Except.map]
    rw [zipSimdLanes_indep_vm _ _ _ (Arm64.simdLowBits 64 vd1) (Arm64.simdLowBits 64 vd2)]
    exact ⟨_, _, rfl, rfl⟩
  · -- 6#5
    have hd' := hd (by simp)
    have hlow64d := bv128_simdLowBits_eq_of_trunc64 hd' (Nat.le_refl 64)
    unfold Arm64.evalSimdScalarShiftImm
    simp only [BitVec.toNat_ofNat, hlow64n, hlow64d]
    unfold AsmCore.evalSimdImmShiftNonZeroExt
    have hif1 : (((6#5 == 0b00000#5 || 6#5 == 0b00010#5 || 6#5 == 0b00100#5 || 6#5 == 0b00110#5) &&
        !(immh.getLsbD 3 && !true)) = true) := by cases immh.getLsbD 3 <;> rfl
    simp only [hif1, ↓reduceIte, Except.map]
    exact ⟨_, _, rfl, rfl⟩
  · -- 8#5
    cases u with
    | false => simp at hval
    | true =>
      have hd' := hd (by simp)
      unfold Arm64.evalSimdScalarShiftImm
      simp only [BitVec.toNat_ofNat, hlow64n, bv128_simdLowBits_and_or_eq_of_trunc64 hd']
      exact ⟨_, _, rfl, rfl⟩
  · -- 10#5
    cases u with
    | false => simp at hval
    | true =>
      have hd' := hd (by simp)
      unfold Arm64.evalSimdScalarShiftImm
      simp only [BitVec.toNat_ofNat, bv128_simdLowBits_shl_eq_of_trunc64 hn,
        bv128_simdLowBits_and_or_eq_of_trunc64 hd']
      exact ⟨_, _, rfl, rfl⟩
  · -- 12#5
    cases u with
    | false => simp at hval
    | true =>
      unfold Arm64.evalSimdScalarShiftImm
      simp only [BitVec.toNat_ofNat, hlowEn]
      unfold AsmCore.evalSimdImmShiftNonZeroExt
      have hf1 : (((12#5 == 0b00000#5 || 12#5 == 0b00010#5 || 12#5 == 0b00100#5 || 12#5 == 0b00110#5) &&
          !(immh.getLsbD 3 && !true)) = false) := rfl
      have ht2 : ((true && 12#5 == 0b01100#5 && !(immh.getLsbD 3 && !true)) = true) := by
        cases immh.getLsbD 3 <;> rfl
      simp only [hf1, ht2, Bool.false_eq_true, ↓reduceIte, Except.map]
      exact ⟨_, _, rfl, rfl⟩
  · -- 14#5
    unfold Arm64.evalSimdScalarShiftImm
    simp only [BitVec.toNat_ofNat, hlowEn]
    unfold AsmCore.evalSimdImmShiftNonZeroExt
    have hf1 : (((14#5 == 0b00000#5 || 14#5 == 0b00010#5 || 14#5 == 0b00100#5 || 14#5 == 0b00110#5) &&
        !(immh.getLsbD 3 && !true)) = false) := rfl
    have hf2 : ((u && 14#5 == 0b01100#5 && !(immh.getLsbD 3 && !true)) = false) := by cases u <;> rfl
    have ht3 : ((14#5 == 0b01110#5 && !(immh.getLsbD 3 && !true)) = true) := by
      cases immh.getLsbD 3 <;> rfl
    simp only [hf1, hf2, ht3, Bool.false_eq_true, ↓reduceIte, Except.map]
    exact ⟨_, _, rfl, rfl⟩
  · -- 16#5
    cases u with
    | false => simp at hval
    | true =>
      have hd3 : immh.getLsbD 3 = false := by simpa using hval
      have h2e : 2 * esize ≤ 64 := by
        dsimp only [esize]; rw [hd3]; simp only [Bool.false_eq_true, ↓reduceIte]
        split
        · omega
        · split <;> omega
      have hlow2n := bv128_simdLowBits_eq_of_trunc64 hn h2e
      dsimp only [esize] at hlow2n
      unfold Arm64.evalSimdScalarShiftImm
      simp only [BitVec.toNat_ofNat, hlow2n]
      unfold AsmCore.evalSimdImmShiftNonZeroExt
      have hf1 : (((16#5 == 0b00000#5 || 16#5 == 0b00010#5 || 16#5 == 0b00100#5 || 16#5 == 0b00110#5) &&
          !(immh.getLsbD 3 && !false)) = false) := rfl
      have hf2 : ((true && 16#5 == 0b01100#5 && !(immh.getLsbD 3 && !false)) = false) := rfl
      have hf3 : ((16#5 == 0b01110#5 && !(immh.getLsbD 3 && !false)) = false) := rfl
      have ht4 : (((16#5 == 0b10000#5 || 16#5 == 0b10001#5) && !immh.getLsbD 3) = true) := by
        rw [hd3]; decide
      simp only [hf1, hf2, hf3, ht4, Bool.false_eq_true, ↓reduceIte, Except.map]
      exact ⟨_, _, rfl, rfl⟩
  · -- 17#5
    cases u with
    | false => simp at hval
    | true =>
      have hd3 : immh.getLsbD 3 = false := by simpa using hval
      have h2e : 2 * esize ≤ 64 := by
        dsimp only [esize]; rw [hd3]; simp only [Bool.false_eq_true, ↓reduceIte]
        split
        · omega
        · split <;> omega
      have hlow2n := bv128_simdLowBits_eq_of_trunc64 hn h2e
      dsimp only [esize] at hlow2n
      unfold Arm64.evalSimdScalarShiftImm
      simp only [BitVec.toNat_ofNat, hlow2n]
      unfold AsmCore.evalSimdImmShiftNonZeroExt
      have hf1 : (((17#5 == 0b00000#5 || 17#5 == 0b00010#5 || 17#5 == 0b00100#5 || 17#5 == 0b00110#5) &&
          !(immh.getLsbD 3 && !false)) = false) := rfl
      have hf2 : ((true && 17#5 == 0b01100#5 && !(immh.getLsbD 3 && !false)) = false) := rfl
      have hf3 : ((17#5 == 0b01110#5 && !(immh.getLsbD 3 && !false)) = false) := rfl
      have ht4 : (((17#5 == 0b10000#5 || 17#5 == 0b10001#5) && !immh.getLsbD 3) = true) := by
        rw [hd3]; decide
      simp only [hf1, hf2, hf3, ht4, Bool.false_eq_true, ↓reduceIte, Except.map]
      exact ⟨_, _, rfl, rfl⟩
  · -- 18#5
    have hd3 : immh.getLsbD 3 = false := by simpa using hval
    have h2e : 2 * esize ≤ 64 := by
      dsimp only [esize]; rw [hd3]; simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · omega
      · split <;> omega
    have hlow2n := bv128_simdLowBits_eq_of_trunc64 hn h2e
    dsimp only [esize] at hlow2n
    unfold Arm64.evalSimdScalarShiftImm
    simp only [BitVec.toNat_ofNat, hlow2n]
    unfold AsmCore.evalSimdImmShiftNonZeroExt
    have hf1 : (((18#5 == 0b00000#5 || 18#5 == 0b00010#5 || 18#5 == 0b00100#5 || 18#5 == 0b00110#5) &&
        !(immh.getLsbD 3 && !false)) = false) := rfl
    have hf2 : ((u && 18#5 == 0b01100#5 && !(immh.getLsbD 3 && !false)) = false) := by cases u <;> rfl
    have hf3 : ((18#5 == 0b01110#5 && !(immh.getLsbD 3 && !false)) = false) := rfl
    have hf4 : (((18#5 == 0b10000#5 || 18#5 == 0b10001#5) && !immh.getLsbD 3) = false) := rfl
    have ht5 : (((18#5 == 0b10010#5 || 18#5 == 0b10011#5) && !immh.getLsbD 3) = true) := by
      rw [hd3]; decide
    simp only [hf1, hf2, hf3, hf4, ht5, Bool.false_eq_true, ↓reduceIte, Except.map]
    exact ⟨_, _, rfl, rfl⟩
  · -- 19#5
    have hd3 : immh.getLsbD 3 = false := by simpa using hval
    have h2e : 2 * esize ≤ 64 := by
      dsimp only [esize]; rw [hd3]; simp only [Bool.false_eq_true, ↓reduceIte]
      split
      · omega
      · split <;> omega
    have hlow2n := bv128_simdLowBits_eq_of_trunc64 hn h2e
    dsimp only [esize] at hlow2n
    unfold Arm64.evalSimdScalarShiftImm
    simp only [BitVec.toNat_ofNat, hlow2n]
    unfold AsmCore.evalSimdImmShiftNonZeroExt
    have hf1 : (((19#5 == 0b00000#5 || 19#5 == 0b00010#5 || 19#5 == 0b00100#5 || 19#5 == 0b00110#5) &&
        !(immh.getLsbD 3 && !false)) = false) := rfl
    have hf2 : ((u && 19#5 == 0b01100#5 && !(immh.getLsbD 3 && !false)) = false) := by cases u <;> rfl
    have hf3 : ((19#5 == 0b01110#5 && !(immh.getLsbD 3 && !false)) = false) := rfl
    have hf4 : (((19#5 == 0b10000#5 || 19#5 == 0b10001#5) && !immh.getLsbD 3) = false) := rfl
    have ht5 : (((19#5 == 0b10010#5 || 19#5 == 0b10011#5) && !immh.getLsbD 3) = true) := by
      rw [hd3]; decide
    simp only [hf1, hf2, hf3, hf4, ht5, Bool.false_eq_true, ↓reduceIte, Except.map]
    exact ⟨_, _, rfl, rfl⟩
  · -- 28#5
    have hge32 : ¬ (esize < 32) := by
      dsimp only [esize]
      cases hb3 : immh.getLsbD 3 <;> cases hb2 : immh.getLsbD 2 <;> simp_all
    dsimp only [esize] at hge32
    unfold Arm64.evalSimdScalarShiftImm
    simp only [BitVec.toNat_ofNat, hge32, ↓reduceIte]
    rw [bv128_ofNat_toNat_eq_of_trunc64 hn he64]
    exact ⟨_, _, rfl, rfl⟩
  · -- 31#5
    have hge32 : ¬ (esize < 32) := by
      dsimp only [esize]
      cases hb3 : immh.getLsbD 3 <;> cases hb2 : immh.getLsbD 2 <;> simp_all
    dsimp only [esize] at hge32
    unfold Arm64.evalSimdScalarShiftImm
    simp only [BitVec.toNat_ofNat, hge32, ↓reduceIte]
    have hfw : (if esize == 64 then Arm64.fpFormat64 else Arm64.fpFormat32).width ≤ 64 := by
      split <;> decide
    rw [bv128_ofNat_toNat_eq_of_trunc64 hn hfw]
    exact ⟨_, _, rfl, rfl⟩

private theorem simdScalarThreeSame_noReadRd_ok :
    ∀ (u : Bool) (size : BitVec 2) (opcode : BitVec 5),
      Arm64.validSimdScalarThreeSame u size opcode = true →
      (opcode == 1#5 || opcode == 5#5 || opcode == 9#5 || opcode == 10#5 || opcode == 11#5 || opcode == 22#5) = true →
      (opcode == 0b00011#5) = false ∧
      ((((opcode == 0b00000#5 || opcode == 0b00010#5 || opcode == 0b00100#5 ||
          opcode == 0b01100#5 || opcode == 0b01101#5 || opcode == 0b01110#5 ||
          opcode == 0b10100#5 || opcode == 0b10101#5) && size != 0b11#2) ||
        opcode == 0b00001#5 || opcode == 0b00101#5 ||
        opcode == 0b01001#5 || opcode == 0b01010#5 || opcode == 0b01011#5 ||
        (!u && opcode == 0b10011#5 && size != 0b11#2) ||
        (u && opcode == 0b10011#5 && size == 0b00#2) ||
        (opcode == 0b10110#5 && (size == 0b01#2 || size == 0b10#2))) = true) := by
  decide

private theorem evalSimdScalarThreeSame_eq_ok (u : Bool) (size : BitVec 2) (opcode : BitVec 5)
    (vd1 vd2 : BitVec 128) {vn1 vn2 vm1 vm2 : BitVec 128}
    (hval : Arm64.validSimdScalarThreeSame u size opcode = true)
    (hn : vn1.truncate 64 = vn2.truncate 64) (hm : vm1.truncate 64 = vm2.truncate 64) :
    ∃ res fl,
      Arm64.evalSimdScalarThreeSame u size opcode vd1 vn1 vm1 = (.ok res, fl) ∧
      Arm64.evalSimdScalarThreeSame u size opcode vd2 vn2 vm2 = (.ok res, fl) := by
  have he64 : 8 <<< size.toNat ≤ 64 := by
    rcases bv2_esize_cases size with h | h | h | h <;> omega
  have hfw : (if size.getLsbD 0 then Arm64.fpFormat64 else Arm64.fpFormat32).width ≤ 64 := by
    cases size.getLsbD 0 <;> decide
  have hlowN := bv128_simdLowBits_eq_of_trunc64 hn he64
  have hlowM := bv128_simdLowBits_eq_of_trunc64 hm he64
  have hfa := bv128_ofNat_toNat_eq_of_trunc64 hn hfw
  have hfb := bv128_ofNat_toNat_eq_of_trunc64 hm hfw
  unfold Arm64.evalSimdScalarThreeSame; dsimp only
  rw [hlowN, hlowM, hfa, hfb]
  have hval0 := hval
  unfold Arm64.validSimdScalarThreeSame at hval
  by_cases hsub : (opcode == 1#5 || opcode == 5#5 || opcode == 9#5 ||
      opcode == 10#5 || opcode == 11#5 || opcode == 22#5) = true
  · obtain ⟨hnotBit, hcond⟩ := simdScalarThreeSame_noReadRd_ok u size opcode hval0 hsub
    obtain ⟨res, hr1, hr2⟩ := evalSimdThreeSameExt_noReadRd true u size opcode
      (Arm64.simdLowBits (8 <<< size.toNat) vd1) (Arm64.simdLowBits (8 <<< size.toNat) vd2)
      (Arm64.simdLowBits (8 <<< size.toNat) vn2) (Arm64.simdLowBits (8 <<< size.toNat) vm2)
      hnotBit (by simp) hcond
    rcases opcode with ⟨ov, hlt⟩
    match ov, hlt with
    | 1, _ | 5, _ | 9, _ | 10, _ | 11, _ | 22, _ =>
      rw [hr1, hr2]; exact ⟨_, _, rfl, rfl⟩
    | 0, _ | 2, _ | 3, _ | 4, _ | 6, _ | 7, _ | 8, _ | 12, _ | 13, _ | 14, _ | 15, _
    | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 23, _ | 24, _ | 25, _ | 26, _
    | 27, _ | 28, _ | 29, _ | 30, _ | 31, _ => simp at hsub
  · rcases opcode with ⟨ov, hlt⟩
    match ov, hlt with
    | 1, _ | 5, _ | 9, _ | 10, _ | 11, _ | 22, _ => simp at hsub
    | 6, _ | 7, _ | 8, _ | 16, _ | 17, _ =>
      cases u <;> exact ⟨_, _, rfl, rfl⟩
    | 27, _ | 28, _ | 29, _ | 31, _ =>
      cases u <;> (first | exact ⟨_, _, rfl, rfl⟩ | simp at hval)
    | 0, _ | 2, _ | 3, _ | 4, _ | 12, _ | 13, _ | 14, _ | 15, _ | 18, _ | 19, _ | 20, _ | 21, _
    | 23, _ | 24, _ | 25, _ | 26, _ | 30, _ =>
      cases u <;> simp at hval

private theorem evalSimdScalarThreeDiff_eq_ok (size : BitVec 2) (opcode : BitVec 4)
    {vd1 vd2 vn1 vn2 vm1 vm2 : BitVec 128}
    (hval : Arm64.validSimdScalarThreeDiff size opcode = true)
    (hn : vn1.truncate 64 = vn2.truncate 64) (hm : vm1.truncate 64 = vm2.truncate 64)
    (hd : (opcode != 13#4) = true → vd1.truncate 64 = vd2.truncate 64) :
    ∃ res fl,
      Arm64.evalSimdScalarThreeDiff size opcode vd1 vn1 vm1 = (.ok res, fl) ∧
      Arm64.evalSimdScalarThreeDiff size opcode vd2 vn2 vm2 = (.ok res, fl) := by
  unfold Arm64.validSimdScalarThreeDiff at hval
  have hsz : size = 1#2 ∨ size = 2#2 := by
    rcases size with ⟨sv, hlt⟩
    match sv, hlt with
    | 1, _ => exact Or.inl rfl
    | 2, _ => exact Or.inr rfl
    | 0, _ | 3, _ => simp at hval
  have hepos : 0 < 8 <<< size.toNat := by rcases hsz with rfl | rfl <;> decide
  have he32 : 8 <<< size.toNat ≤ 32 := by rcases hsz with rfl | rfl <;> decide
  unfold Arm64.evalSimdScalarThreeDiff; dsimp only
  rw [bv128_simdLaneSInt_eq_of_trunc64 hn hepos (by omega),
      bv128_simdLaneSInt_eq_of_trunc64 hm hepos (by omega)]
  by_cases h13 : opcode == 13#4
  · simp only [h13, ↓reduceIte]; exact ⟨_, _, rfl, rfl⟩
  · simp only [h13, Bool.false_eq_true, ↓reduceIte]
    have hd' := hd (by simp [bne, h13])
    rw [bv128_simdLaneSInt_eq_of_trunc64 hd' (by omega) (by omega)]
    exact ⟨_, _, rfl, rfl⟩

private theorem evalSimdScalarTwoRegMisc_eq_ok (u : Bool) (size : BitVec 2) (opcode : BitVec 5)
    {vd1 vd2 vn1 vn2 : BitVec 128}
    (hval : Arm64.validSimdScalarTwoRegMisc u size opcode = true)
    (hn : vn1.truncate 64 = vn2.truncate 64)
    (hd : (opcode == 0b00011#5) = true → vd1.truncate 64 = vd2.truncate 64) :
    ∃ res fl,
      Arm64.evalSimdScalarTwoRegMisc u size opcode vd1 vn1 = (.ok res, fl) ∧
      Arm64.evalSimdScalarTwoRegMisc u size opcode vd2 vn2 = (.ok res, fl) := by
  have he64 : 8 <<< size.toNat ≤ 64 := by
    rcases bv2_esize_cases size with h | h | h | h <;> omega
  have hfw : (if size.getLsbD 0 then Arm64.fpFormat64 else Arm64.fpFormat32).width ≤ 64 := by
    cases size.getLsbD 0 <;> decide
  have hlowN := bv128_simdLowBits_eq_of_trunc64 hn he64
  have hfx := bv128_ofNat_toNat_eq_of_trunc64 hn hfw
  unfold Arm64.evalSimdScalarTwoRegMisc; dsimp only
  rw [hlowN, hfx]
  unfold Arm64.validSimdScalarTwoRegMisc at hval
  rcases opcode with ⟨ov, hlt⟩
  match ov, hlt with
  | 3, _ =>
    have hd' := hd rfl
    rw [bv128_simdLowBits_eq_of_trunc64 hd' he64]
    unfold AsmCore.evalSimdTwoRegMiscExt; dsimp only
    simp only [show ((⟨3, _⟩ : BitVec 5) == 0b00001#5) = false from rfl,
      show ((⟨3, _⟩ : BitVec 5) == 0b00010#5) = false from rfl,
      show ((⟨3, _⟩ : BitVec 5) == 0b00110#5) = false from rfl,
      show ((⟨3, _⟩ : BitVec 5) == 0b00011#5) = true from rfl,
      Bool.false_or, Bool.false_and, Bool.and_false, Bool.not_true, Bool.not_false, Bool.and_true,
      Bool.true_and, Bool.false_eq_true, ↓reduceIte, Except.map]
    exact ⟨_, _, rfl, rfl⟩
  | 7, _ =>
    unfold AsmCore.evalSimdTwoRegMiscExt; dsimp only
    simp only [show ((⟨7, _⟩ : BitVec 5) == 0b00001#5) = false from rfl,
      show ((⟨7, _⟩ : BitVec 5) == 0b00010#5) = false from rfl,
      show ((⟨7, _⟩ : BitVec 5) == 0b00110#5) = false from rfl,
      show ((⟨7, _⟩ : BitVec 5) == 0b00011#5) = false from rfl,
      show ((⟨7, _⟩ : BitVec 5) == 0b00100#5) = false from rfl,
      show ((⟨7, _⟩ : BitVec 5) == 0b00101#5) = false from rfl,
      show ((⟨7, _⟩ : BitVec 5) == 0b00111#5) = true from rfl,
      Bool.false_or, Bool.false_and, Bool.and_false, Bool.not_true, Bool.not_false, Bool.and_true,
      Bool.true_and, Bool.false_eq_true, ↓reduceIte, Except.map]
    unfold Arm64.evalSimdTwoRegMiscExtSatFlags; dsimp only
    simp only [show ((⟨7, _⟩ : BitVec 5) == 0b00011#5) = false from rfl,
      show ((⟨7, _⟩ : BitVec 5) == 0b00111#5) = true from rfl,
      Bool.false_and, Bool.not_true, Bool.and_false, Bool.not_false, Bool.and_true,
      Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, _, rfl, rfl⟩
  | 11, _ =>
    unfold AsmCore.evalSimdTwoRegMiscExt; dsimp only
    simp only [show ((⟨11, _⟩ : BitVec 5) == 0b00001#5) = false from rfl,
      show ((⟨11, _⟩ : BitVec 5) == 0b00010#5) = false from rfl,
      show ((⟨11, _⟩ : BitVec 5) == 0b00110#5) = false from rfl,
      show ((⟨11, _⟩ : BitVec 5) == 0b00011#5) = false from rfl,
      show ((⟨11, _⟩ : BitVec 5) == 0b00100#5) = false from rfl,
      show ((⟨11, _⟩ : BitVec 5) == 0b00101#5) = false from rfl,
      show ((⟨11, _⟩ : BitVec 5) == 0b00111#5) = false from rfl,
      show ((⟨11, _⟩ : BitVec 5) == 0b01011#5) = true from rfl,
      Bool.false_or, Bool.false_and, Bool.and_false, Bool.not_true, Bool.not_false, Bool.and_true,
      Bool.true_and, Bool.false_eq_true, ↓reduceIte, Except.map]
    unfold Arm64.evalSimdTwoRegMiscExtSatFlags; dsimp only
    simp only [show ((⟨11, _⟩ : BitVec 5) == 0b00011#5) = false from rfl,
      show ((⟨11, _⟩ : BitVec 5) == 0b00111#5) = false from rfl,
      show ((⟨11, _⟩ : BitVec 5) == 0b10010#5) = false from rfl,
      show ((⟨11, _⟩ : BitVec 5) == 0b10100#5) = false from rfl,
      Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    exact ⟨_, _, rfl, rfl⟩
  | 18, _ =>
    cases u with
    | false => simp at hval
    | true =>
      have hne3 : (size != 0b11#2) = true := by
        rcases size with ⟨sv, hlt2⟩; match sv, hlt2 with | 0, _ | 1, _ | 2, _ => rfl | 3, _ => simp at hval
      have h2e : 2 * (8 <<< size.toNat) ≤ 64 := by
        rcases size with ⟨sv, hlt2⟩
        match sv, hlt2 with
        | 0, _ | 1, _ | 2, _ => simp only [BitVec.toNat_ofFin]; decide
        | 3, _ => simp at hval
      rw [bv128_simdLowBits_eq_of_trunc64 hn h2e]
      unfold AsmCore.evalSimdTwoRegMiscExt; dsimp only
      simp only [hne3, Bool.and_true, Bool.false_or, Bool.false_and, Bool.and_false,
        Bool.false_eq_true, ↓reduceIte, Except.map,
        show ((⟨18, _⟩ : BitVec 5) == 0b00001#5) = false from rfl,
        show ((⟨18, _⟩ : BitVec 5) == 0b00010#5) = false from rfl,
        show ((⟨18, _⟩ : BitVec 5) == 0b00110#5) = false from rfl,
        show ((⟨18, _⟩ : BitVec 5) == 0b00011#5) = false from rfl,
        show ((⟨18, _⟩ : BitVec 5) == 0b00100#5) = false from rfl,
        show ((⟨18, _⟩ : BitVec 5) == 0b00101#5) = false from rfl,
        show ((⟨18, _⟩ : BitVec 5) == 0b00111#5) = false from rfl,
        show ((⟨18, _⟩ : BitVec 5) == 0b01011#5) = false from rfl,
        show ((⟨18, _⟩ : BitVec 5) == 0b01111#5) = false from rfl,
        show ((⟨18, _⟩ : BitVec 5) == 0b10010#5) = true from rfl]
      exact ⟨_, _, rfl, rfl⟩
  | 20, _ =>
    have hne3 : (size != 0b11#2) = true := by
      rcases size with ⟨sv, hlt2⟩; match sv, hlt2 with | 0, _ | 1, _ | 2, _ => rfl | 3, _ => cases u <;> simp at hval
    have h2e : 2 * (8 <<< size.toNat) ≤ 64 := by
      rcases size with ⟨sv, hlt2⟩
      match sv, hlt2 with
      | 0, _ | 1, _ | 2, _ => simp only [BitVec.toNat_ofFin]; decide
      | 3, _ => cases u <;> simp at hval
    rw [bv128_simdLowBits_eq_of_trunc64 hn h2e]
    unfold AsmCore.evalSimdTwoRegMiscExt; dsimp only
    simp only [hne3, Bool.and_true, Bool.false_or, Bool.false_and, Bool.and_false,
      Bool.false_eq_true, ↓reduceIte, Except.map,
      show ((⟨20, _⟩ : BitVec 5) == 0b00001#5) = false from rfl,
      show ((⟨20, _⟩ : BitVec 5) == 0b00010#5) = false from rfl,
      show ((⟨20, _⟩ : BitVec 5) == 0b00110#5) = false from rfl,
      show ((⟨20, _⟩ : BitVec 5) == 0b00011#5) = false from rfl,
      show ((⟨20, _⟩ : BitVec 5) == 0b00100#5) = false from rfl,
      show ((⟨20, _⟩ : BitVec 5) == 0b00101#5) = false from rfl,
      show ((⟨20, _⟩ : BitVec 5) == 0b00111#5) = false from rfl,
      show ((⟨20, _⟩ : BitVec 5) == 0b01011#5) = false from rfl,
      show ((⟨20, _⟩ : BitVec 5) == 0b01111#5) = false from rfl,
      show ((⟨20, _⟩ : BitVec 5) == 0b10010#5) = false from rfl,
      show ((⟨20, _⟩ : BitVec 5) == 0b10011#5) = false from rfl,
      show ((⟨20, _⟩ : BitVec 5) == 0b10100#5) = true from rfl]
    exact ⟨_, _, rfl, rfl⟩
  | 22, _ =>
    cases u with
    | false => simp at hval
    | true => rw [hn]; exact ⟨_, _, rfl, rfl⟩
  | 8, _ | 9, _ | 10, _ | 12, _ | 13, _ | 14, _ | 26, _ | 27, _ | 28, _ | 29, _ | 31, _ =>
    cases u <;> (first | exact ⟨_, _, rfl, rfl⟩ | simp at hval)
  | 0, _ | 1, _ | 2, _ | 4, _ | 5, _ | 6, _ | 15, _ | 16, _ | 17, _ | 19, _ | 21, _
  | 23, _ | 24, _ | 25, _ | 30, _ =>
    cases u <;> simp at hval

private theorem fpPost_simdScalar {s1 s2 : Arm64.State} {op : Arm64.SimdScalarInstr}
    (hag : FootprintAgrees (simdScalarFootprint op) s1 s2) :
    FootprintPost (simdScalarFootprint op) s1 s2
      (Arm64.execInstPure (.simdScalar op) s1)
      (Arm64.execInstPure (.simdScalar op) s2) := by
  obtain ⟨hst, hpc, _, _, _, _, hv, _, _, _, hv64, _⟩ := hag
  unfold simdScalarFootprint at hv hv64 ⊢
  dsimp only [Arm64.execInstPure]
  by_cases hval : Arm64.validSimdScalar op
  · simp only [hval, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hv hv64 ⊢
    cases op with
    | shiftImm u immh immb opcode rn rd =>
      simp only [simdScalarNeedsFull128, Bool.false_eq_true, ↓reduceIte, simdScalarDstReg] at hv64 ⊢
      have hrn : (s1.readVReg128 rn).truncate 64 = (s2.readVReg128 rn).truncate 64 := by
        apply hv64; simp only [simdScalarReadRegs]; split <;> simp
      have hrd : (opcode == 0b00010#5 || opcode == 0b00110#5 ||
          (u && (opcode == 0b01000#5 || opcode == 0b01010#5))) = true →
          (s1.readVReg128 rd).truncate 64 = (s2.readVReg128 rd).truncate 64 := by
        intro hc; apply hv64; simp [simdScalarReadRegs, hc]
      obtain ⟨res, fl, h1, h2⟩ := evalSimdScalarShiftImm_eq_ok u immh immb opcode
        (vd1 := s1.readVReg128 rd) (vd2 := s2.readVReg128 rd) hval hrn hrd
      simp only [Arm64.SimdScalarInstr.regs, Arm64.evalSimdScalar, hval, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, h1, h2]
      exact fpPost_applySimdSatResult_ok hst hpc rd res fl
    | threeSame u size rm opcode rn rd =>
      simp only [simdScalarNeedsFull128, Bool.false_eq_true, ↓reduceIte, simdScalarDstReg] at hv64 ⊢
      have hrn := hv64 rn (by simp [simdScalarReadRegs])
      have hrm := hv64 rm (by simp [simdScalarReadRegs])
      obtain ⟨res, fl, h1, h2⟩ := evalSimdScalarThreeSame_eq_ok u size opcode
        (s1.readVReg128 rd) (s2.readVReg128 rd) hval hrn hrm
      simp only [Arm64.SimdScalarInstr.regs, Arm64.evalSimdScalar, hval, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, h1, h2]
      exact fpPost_applySimdSatResult_ok hst hpc rd res fl
    | threeDiff size rm opcode rn rd =>
      simp only [simdScalarNeedsFull128, Bool.false_eq_true, ↓reduceIte, simdScalarDstReg] at hv64 ⊢
      have hrn : (s1.readVReg128 rn).truncate 64 = (s2.readVReg128 rn).truncate 64 := by
        apply hv64; simp only [simdScalarReadRegs]; split <;> simp
      have hrm : (s1.readVReg128 rm).truncate 64 = (s2.readVReg128 rm).truncate 64 := by
        apply hv64; simp only [simdScalarReadRegs]; split <;> simp
      have hrd : (opcode != 13#4) = true →
          (s1.readVReg128 rd).truncate 64 = (s2.readVReg128 rd).truncate 64 := by
        intro hne
        have hf : (opcode == 13#4) = false := by simpa [bne] using hne
        apply hv64; simp [simdScalarReadRegs, hf]
      obtain ⟨res, fl, h1, h2⟩ := evalSimdScalarThreeDiff_eq_ok size opcode
        (vd1 := s1.readVReg128 rd) (vd2 := s2.readVReg128 rd) hval hrn hrm hrd
      simp only [Arm64.SimdScalarInstr.regs, Arm64.evalSimdScalar, hval, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, h1, h2]
      exact fpPost_applySimdSatResult_ok hst hpc rd res fl
    | twoRegMisc u size opcode rn rd =>
      simp only [simdScalarNeedsFull128, Bool.false_eq_true, ↓reduceIte, simdScalarDstReg] at hv64 ⊢
      have hrn : (s1.readVReg128 rn).truncate 64 = (s2.readVReg128 rn).truncate 64 := by
        apply hv64; simp only [simdScalarReadRegs]; split <;> simp
      have hrd : (opcode == 0b00011#5) = true →
          (s1.readVReg128 rd).truncate 64 = (s2.readVReg128 rd).truncate 64 := by
        intro hc; apply hv64; simp [simdScalarReadRegs, hc]
      obtain ⟨res, fl, h1, h2⟩ := evalSimdScalarTwoRegMisc_eq_ok u size opcode
        (vd1 := s1.readVReg128 rd) (vd2 := s2.readVReg128 rd) hval hrn hrd
      simp only [Arm64.SimdScalarInstr.regs, Arm64.evalSimdScalar, hval, Bool.not_true,
        Bool.false_eq_true, ↓reduceIte, h1, h2]
      exact fpPost_applySimdSatResult_ok hst hpc rd res fl
    | pairwise size opcode rn rd =>
      simp only [simdScalarNeedsFull128, simdScalarDstReg] at hv hv64 ⊢
      by_cases hs0 : size.getLsbD 0 = true
      · simp only [hs0, ↓reduceIte] at hv ⊢
        have hrn := hv rn (by simp [simdScalarReadRegs])
        simp only [Arm64.SimdScalarInstr.regs, Arm64.evalSimdScalar, hval, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte]
        rw [hrn]
        unfold Arm64.evalSimdScalarPairwise
        dsimp only [Arm64.applySimdSatResult]
        exact fpPost_writeVReg128_orFpsr_advancePC hst hpc rd _ _
      · have hs0f : size.getLsbD 0 = false := Bool.eq_false_iff.mpr hs0
        simp only [hs0f, Bool.false_eq_true, ↓reduceIte] at hv64 ⊢
        have hrn := hv64 rn (by simp [simdScalarReadRegs])
        have hpw : Arm64.evalSimdScalarPairwise size opcode (s1.readVReg128 rn) =
            Arm64.evalSimdScalarPairwise size opcode (s2.readVReg128 rn) := by
          have heq0 : ∀ (b : Bool) (v1 v2 : BitVec 128), v1.truncate 64 = v2.truncate 64 →
              ((let e0 : BitVec 32 := BitVec.ofNat 32 v1.toNat
                let e1 : BitVec 32 := BitVec.ofNat 32 (v1 >>> 32).toNat
                let (r, flags) := match opcode.toNat with
                  | 0b01100 => Arm64.fpMinMax Arm64.fpFormat32 b true e0 e1
                  | _ => Arm64.fpMinMax Arm64.fpFormat32 b false e0 e1
                (Except.ok (BitVec.ofNat 128 r.toNat), some flags)) :
                Except String (BitVec 128) × Option (BitVec 32)) =
              (let e0 : BitVec 32 := BitVec.ofNat 32 v2.toNat
               let e1 : BitVec 32 := BitVec.ofNat 32 (v2 >>> 32).toNat
               let (r, flags) := match opcode.toNat with
                 | 0b01100 => Arm64.fpMinMax Arm64.fpFormat32 b true e0 e1
                 | _ => Arm64.fpMinMax Arm64.fpFormat32 b false e0 e1
               (Except.ok (BitVec.ofNat 128 r.toNat), some flags)) := fun b v1 v2 ht => by
            dsimp only
            rw [bv128_ofNat_toNat_eq_of_trunc64 ht (w := 32) (by decide),
                bv128_ofNat_shr32_eq_of_trunc64 ht]
          rcases bv2_cases size with rfl | rfl | rfl | rfl
          · exact heq0 true _ _ hrn
          · simp at hs0f
          · exact heq0 false _ _ hrn
          · simp at hs0f
        simp only [Arm64.SimdScalarInstr.regs, Arm64.evalSimdScalar, hval, Bool.not_true,
          Bool.false_eq_true, ↓reduceIte, hpw]
        unfold Arm64.evalSimdScalarPairwise
        dsimp only [Arm64.applySimdSatResult]
        exact fpPost_writeVReg128_orFpsr_advancePC hst hpc rd _ _
  · simp only [hval, Bool.not_false, ↓reduceIte]
    simp only [Arm64.evalSimdScalar, hval, Bool.not_false, ↓reduceIte, Arm64.applySimdSatResult]
    exact fpPost_setStatus hpc _

private theorem fpPost_simdAcrossLanes {s1 s2 : Arm64.State} {q u : Bool} {size : BitVec 2}
    {opcode rn rd : BitVec 5}
    (hag : FootprintAgrees (simdAcrossLanesFootprint q u size opcode rn rd) s1 s2) :
    FootprintPost (simdAcrossLanesFootprint q u size opcode rn rd) s1 s2
      (Arm64.execInstPure (.simdAcrossLanes q u size opcode rn rd) s1)
      (Arm64.execInstPure (.simdAcrossLanes q u size opcode rn rd) s2) := by
  obtain ⟨hst, hpc, _, _, _, _, hv, _, _, _, hv64, _⟩ := hag
  unfold simdAcrossLanesFootprint at hv hv64 ⊢
  dsimp only [Arm64.execInstPure]
  have hlane_eq_false : size = 0b00#2 ∨ size = 0b01#2 →
      (s1.readVReg128 rn).truncate 64 = (s2.readVReg128 rn).truncate 64 →
      ∀ i < 64 / (8 <<< size.toNat),
        (s1.readVReg128 rn >>> (i * (8 <<< size.toNat))) &&& ((1#128 <<< (8 <<< size.toNat)) - 1#128) =
        (s2.readVReg128 rn >>> (i * (8 <<< size.toNat))) &&& ((1#128 <<< (8 <<< size.toNat)) - 1#128) := by
    intro hsz hrn i hi
    have hb : (i + 1) * (8 <<< size.toNat) ≤ 64 := by
      rcases hsz with rfl | rfl <;>
        (simp only [show 8 <<< (0b00#2).toNat = 8 from rfl, show 8 <<< (0b01#2).toNat = 16 from rfl] at hi ⊢; omega)
    exact bv128_getSimdLane_eq_of_trunc64 hrn hb
  by_cases h1 : u && opcode == 0b01010#5 && !(size == 0b10#2 && !q) && size != 0b11#2
  · simp only [h1, ↓reduceIte] at hv hv64 ⊢
    cases q with
    | true =>
      simp only [↓reduceIte] at hv ⊢
      rw [hv rn (by simp)]
      exact fpPost_writeVReg128_advancePC hst hpc rd _
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hv64 ⊢
      have hsz : size = 0b00#2 ∨ size = 0b01#2 := by
        rcases size with ⟨sv, hlt⟩
        match sv, hlt with
        | 0, _ => exact Or.inl rfl | 1, _ => exact Or.inr rfl | 2, _ | 3, _ => simp at h1
      have hloop :
          (forIn (m := Id) [0:64 / (8 <<< size.toNat)] (0#128 : BitVec 128) fun i cur =>
            let lane := (s1.readVReg128 rn >>> (i * (8 <<< size.toNat))) &&& ((1#128 <<< (8 <<< size.toNat)) - 1#128)
            if BitVec.ult cur lane then pure (ForInStep.yield lane) else pure (ForInStep.yield cur)).run =
          (forIn (m := Id) [0:64 / (8 <<< size.toNat)] (0#128 : BitVec 128) fun i cur =>
            let lane := (s2.readVReg128 rn >>> (i * (8 <<< size.toNat))) &&& ((1#128 <<< (8 <<< size.toNat)) - 1#128)
            if BitVec.ult cur lane then pure (ForInStep.yield lane) else pure (ForInStep.yield cur)).run := by
        apply forIn_range_congr; intro i _ hi cur
        dsimp only; rw [hlane_eq_false hsz (hv64 rn (by simp)) i hi]
      change FootprintPost _ s1 s2
        (s1.writeVReg128 rd (forIn (m := Id) [0:64 / (8 <<< size.toNat)] (0#128 : BitVec 128) _).run).advancePC
        (s2.writeVReg128 rd (forIn (m := Id) [0:64 / (8 <<< size.toNat)] (0#128 : BitVec 128) _).run).advancePC
      rw [hloop]
      exact fpPost_writeVReg128_advancePC hst hpc rd _
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hv hv64 ⊢
    by_cases h2 : opcode == 0b01100#5 || opcode == 0b11100#5 ||
        opcode == 0b01111#5 || opcode == 0b11111#5
    · simp only [h2, ↓reduceIte]; exact fpPost_setStatus hpc _
    · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hv hv64 ⊢
      by_cases h3 : (size == 0b10#2 && !q) || size == 0b11#2
      · simp only [h3, ↓reduceIte]; exact fpPost_setStatus hpc _
      · simp only [h3, Bool.false_eq_true, ↓reduceIte] at hv hv64 ⊢
        by_cases h4 : opcode == 0b00011#5 || (!u && opcode == 0b11011#5)
        · simp only [h4, Bool.true_or, ↓reduceIte] at hv hv64 ⊢
          cases q with
          | true =>
            simp only [↓reduceIte] at hv ⊢
            rw [hv rn (by simp)]
            exact fpPost_writeVReg128_advancePC hst hpc rd _
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hv64 ⊢
            have hsz : size = 0b00#2 ∨ size = 0b01#2 := by
              rcases size with ⟨sv, hlt⟩
              match sv, hlt with
              | 0, _ => exact Or.inl rfl | 1, _ => exact Or.inr rfl | 2, _ | 3, _ => simp at h3
            have hloop :
                (forIn (m := Id) [0:64 / (8 <<< size.toNat)] (0#128 : BitVec 128) fun i acc =>
                  let lane := (s1.readVReg128 rn >>> (i * (8 <<< size.toNat))) &&& ((1#128 <<< (8 <<< size.toNat)) - 1#128)
                  let ext := if (opcode == 0b00011#5) && !u && (lane &&& (1#128 <<< (8 <<< size.toNat - 1))) != 0#128 then lane ||| ~~~((1#128 <<< (8 <<< size.toNat)) - 1#128) else lane
                  pure (ForInStep.yield (acc + ext))).run =
                (forIn (m := Id) [0:64 / (8 <<< size.toNat)] (0#128 : BitVec 128) fun i acc =>
                  let lane := (s2.readVReg128 rn >>> (i * (8 <<< size.toNat))) &&& ((1#128 <<< (8 <<< size.toNat)) - 1#128)
                  let ext := if (opcode == 0b00011#5) && !u && (lane &&& (1#128 <<< (8 <<< size.toNat - 1))) != 0#128 then lane ||| ~~~((1#128 <<< (8 <<< size.toNat)) - 1#128) else lane
                  pure (ForInStep.yield (acc + ext))).run := by
              apply forIn_range_congr; intro i _ hi acc
              dsimp only; rw [hlane_eq_false hsz (hv64 rn (by simp)) i hi]
            change FootprintPost _ s1 s2
              (s1.writeVReg128 rd ((forIn (m := Id) [0:64 / (8 <<< size.toNat)] (0#128 : BitVec 128) _).run &&& _)).advancePC
              (s2.writeVReg128 rd ((forIn (m := Id) [0:64 / (8 <<< size.toNat)] (0#128 : BitVec 128) _).run &&& _)).advancePC
            rw [hloop]
            exact fpPost_writeVReg128_advancePC hst hpc rd _
        · simp only [h4, Bool.false_eq_true, Bool.false_or, ↓reduceIte] at hv hv64 ⊢
          by_cases h5 : opcode == 0b01010#5 || opcode == 0b11010#5
          · simp only [h5, ↓reduceIte] at hv hv64 ⊢
            cases q with
            | true =>
              simp only [↓reduceIte] at hv ⊢
              rw [hv rn (by simp)]
              exact fpPost_writeVReg128_advancePC hst hpc rd _
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hv64 ⊢
              have hsz : size = 0b00#2 ∨ size = 0b01#2 := by
                rcases size with ⟨sv, hlt⟩
                match sv, hlt with
                | 0, _ => exact Or.inl rfl | 1, _ => exact Or.inr rfl | 2, _ | 3, _ => simp at h3
              have hrn := hv64 rn (by simp)
              have hinit : s1.readVReg128 rn &&& ((1#128 <<< (8 <<< size.toNat)) - 1#128) =
                  s2.readVReg128 rn &&& ((1#128 <<< (8 <<< size.toNat)) - 1#128) := by
                have h0' := hlane_eq_false hsz hrn 0 (by rcases hsz with rfl | rfl <;> decide)
                simpa using h0'
              have hloop :
                  (forIn (m := Id) [1:64 / (8 <<< size.toNat)] (s1.readVReg128 rn &&& ((1#128 <<< (8 <<< size.toNat)) - 1#128)) fun i cur =>
                    let lane := (s1.readVReg128 rn >>> (i * (8 <<< size.toNat))) &&& ((1#128 <<< (8 <<< size.toNat)) - 1#128)
                    let key (x : BitVec 128) : BitVec 128 := if u then x else x ^^^ (1#128 <<< (8 <<< size.toNat - 1))
                    let better := if opcode == 0b11010#5 then BitVec.ult (key lane) (key cur) else BitVec.ult (key cur) (key lane)
                    if better then pure (ForInStep.yield lane) else pure (ForInStep.yield cur)).run =
                  (forIn (m := Id) [1:64 / (8 <<< size.toNat)] (s2.readVReg128 rn &&& ((1#128 <<< (8 <<< size.toNat)) - 1#128)) fun i cur =>
                    let lane := (s2.readVReg128 rn >>> (i * (8 <<< size.toNat))) &&& ((1#128 <<< (8 <<< size.toNat)) - 1#128)
                    let key (x : BitVec 128) : BitVec 128 := if u then x else x ^^^ (1#128 <<< (8 <<< size.toNat - 1))
                    let better := if opcode == 0b11010#5 then BitVec.ult (key lane) (key cur) else BitVec.ult (key cur) (key lane)
                    if better then pure (ForInStep.yield lane) else pure (ForInStep.yield cur)).run := by
                rw [hinit]
                apply forIn_range_congr; intro i _ hi cur
                dsimp only; rw [hlane_eq_false hsz hrn i hi]
              change FootprintPost _ s1 s2
                (s1.writeVReg128 rd (forIn (m := Id) [1:64 / (8 <<< size.toNat)] _ _).run).advancePC
                (s2.writeVReg128 rd (forIn (m := Id) [1:64 / (8 <<< size.toNat)] _ _).run).advancePC
              rw [hloop]
              exact fpPost_writeVReg128_advancePC hst hpc rd _
          · simp only [h5, Bool.false_eq_true, ↓reduceIte]
            exact fpPost_setStatus hpc _

private theorem fpPost_simdPermute {s1 s2 : Arm64.State} {q : Bool} {size : BitVec 2}
    {rm : BitVec 5} {opcode : BitVec 3} {rn rd : BitVec 5}
    (hag : FootprintAgrees (simdPermuteFootprint q size rm opcode rn rd) s1 s2) :
    FootprintPost (simdPermuteFootprint q size rm opcode rn rd) s1 s2
      (Arm64.execInstPure (.simdPermute q size rm opcode rn rd) s1)
      (Arm64.execInstPure (.simdPermute q size rm opcode rn rd) s2) := by
  obtain ⟨hst, hpc, _, _, _, _, hv, _, _, _, hv64, _⟩ := hag
  unfold simdPermuteFootprint at hv hv64 ⊢
  dsimp only [Arm64.execInstPure]
  by_cases h1 : (opcode == 0b001#3 || opcode == 0b101#3 || opcode == 0b011#3 || opcode == 0b111#3) &&
      !(size == 0b11#2 && !q)
  · simp only [h1, ↓reduceIte] at hv hv64 ⊢
    cases q with
    | true =>
      simp only [↓reduceIte] at hv ⊢
      rw [hv rn (by simp), hv rm (by simp)]
      exact fpPost_writeVReg128_advancePC hst hpc rd _
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hv64 ⊢
      have hsz : size = 0b00#2 ∨ size = 0b01#2 ∨ size = 0b10#2 := by
        rcases size with ⟨sv, hlt⟩
        match sv, hlt with
        | 0, _ => exact Or.inl rfl | 1, _ => exact Or.inr (Or.inl rfl)
        | 2, _ => exact Or.inr (Or.inr rfl) | 3, _ => simp at h1
      have hrn := hv64 rn (by simp)
      have hrm := hv64 rm (by simp)
      by_cases ho1 : opcode == 0b001#3
      · simp only [ho1, ↓reduceIte]
        have hloop :
            (forIn (m := Id) [0:64 / (8 <<< size.toNat) / 2] (0#128 : BitVec 128) fun i acc =>
              let e0 := AsmCore.getSimdLane (s1.readVReg128 rn) (8 <<< size.toNat) (2 * i)
              let e1 := AsmCore.getSimdLane (s1.readVReg128 rm) (8 <<< size.toNat) (2 * i)
              pure (ForInStep.yield ((acc ||| e0 <<< (i * (8 <<< size.toNat))) ||| e1 <<< ((64 / (8 <<< size.toNat) / 2 + i) * (8 <<< size.toNat))))).run =
            (forIn (m := Id) [0:64 / (8 <<< size.toNat) / 2] (0#128 : BitVec 128) fun i acc =>
              let e0 := AsmCore.getSimdLane (s2.readVReg128 rn) (8 <<< size.toNat) (2 * i)
              let e1 := AsmCore.getSimdLane (s2.readVReg128 rm) (8 <<< size.toNat) (2 * i)
              pure (ForInStep.yield ((acc ||| e0 <<< (i * (8 <<< size.toNat))) ||| e1 <<< ((64 / (8 <<< size.toNat) / 2 + i) * (8 <<< size.toNat))))).run := by
          apply forIn_range_congr; intro i _ hi acc
          have hb : (2 * i + 1) * (8 <<< size.toNat) ≤ 64 := by
            rcases hsz with rfl | rfl | rfl <;>
              (simp only [show 8 <<< (0b00#2).toNat = 8 from rfl, show 8 <<< (0b01#2).toNat = 16 from rfl,
                show 8 <<< (0b10#2).toNat = 32 from rfl] at hi ⊢; omega)
          dsimp only; rw [bv128_getSimdLane_eq_of_trunc64 hrn hb, bv128_getSimdLane_eq_of_trunc64 hrm hb]
        change FootprintPost _ s1 s2
          (s1.writeVReg128 rd (forIn (m := Id) [0:64 / (8 <<< size.toNat) / 2] (0#128 : BitVec 128) _).run).advancePC
          (s2.writeVReg128 rd (forIn (m := Id) [0:64 / (8 <<< size.toNat) / 2] (0#128 : BitVec 128) _).run).advancePC
        rw [hloop]; exact fpPost_writeVReg128_advancePC hst hpc rd _
      · simp only [ho1, Bool.false_eq_true, ↓reduceIte]
        by_cases ho2 : opcode == 0b101#3
        · simp only [ho2, ↓reduceIte]
          have hloop :
              (forIn (m := Id) [0:64 / (8 <<< size.toNat) / 2] (0#128 : BitVec 128) fun i acc =>
                let e0 := AsmCore.getSimdLane (s1.readVReg128 rn) (8 <<< size.toNat) (2 * i + 1)
                let e1 := AsmCore.getSimdLane (s1.readVReg128 rm) (8 <<< size.toNat) (2 * i + 1)
                pure (ForInStep.yield ((acc ||| e0 <<< (i * (8 <<< size.toNat))) ||| e1 <<< ((64 / (8 <<< size.toNat) / 2 + i) * (8 <<< size.toNat))))).run =
              (forIn (m := Id) [0:64 / (8 <<< size.toNat) / 2] (0#128 : BitVec 128) fun i acc =>
                let e0 := AsmCore.getSimdLane (s2.readVReg128 rn) (8 <<< size.toNat) (2 * i + 1)
                let e1 := AsmCore.getSimdLane (s2.readVReg128 rm) (8 <<< size.toNat) (2 * i + 1)
                pure (ForInStep.yield ((acc ||| e0 <<< (i * (8 <<< size.toNat))) ||| e1 <<< ((64 / (8 <<< size.toNat) / 2 + i) * (8 <<< size.toNat))))).run := by
            apply forIn_range_congr; intro i _ hi acc
            have hb : (2 * i + 1 + 1) * (8 <<< size.toNat) ≤ 64 := by
              rcases hsz with rfl | rfl | rfl <;>
                (simp only [show 8 <<< (0b00#2).toNat = 8 from rfl, show 8 <<< (0b01#2).toNat = 16 from rfl,
                  show 8 <<< (0b10#2).toNat = 32 from rfl] at hi ⊢; omega)
            dsimp only; rw [bv128_getSimdLane_eq_of_trunc64 hrn hb, bv128_getSimdLane_eq_of_trunc64 hrm hb]
          change FootprintPost _ s1 s2
            (s1.writeVReg128 rd (forIn (m := Id) [0:64 / (8 <<< size.toNat) / 2] (0#128 : BitVec 128) _).run).advancePC
            (s2.writeVReg128 rd (forIn (m := Id) [0:64 / (8 <<< size.toNat) / 2] (0#128 : BitVec 128) _).run).advancePC
          rw [hloop]; exact fpPost_writeVReg128_advancePC hst hpc rd _
        · simp only [ho2, Bool.false_eq_true, ↓reduceIte]
          by_cases ho3 : opcode == 0b011#3
          · simp only [ho3, ↓reduceIte]
            have hloop :
                (forIn (m := Id) [0:64 / (8 <<< size.toNat) / 2] (0#128 : BitVec 128) fun i acc =>
                  let e0 := AsmCore.getSimdLane (s1.readVReg128 rn) (8 <<< size.toNat) i
                  let e1 := AsmCore.getSimdLane (s1.readVReg128 rm) (8 <<< size.toNat) i
                  pure (ForInStep.yield ((acc ||| e0 <<< (2 * i * (8 <<< size.toNat))) ||| e1 <<< ((2 * i + 1) * (8 <<< size.toNat))))).run =
                (forIn (m := Id) [0:64 / (8 <<< size.toNat) / 2] (0#128 : BitVec 128) fun i acc =>
                  let e0 := AsmCore.getSimdLane (s2.readVReg128 rn) (8 <<< size.toNat) i
                  let e1 := AsmCore.getSimdLane (s2.readVReg128 rm) (8 <<< size.toNat) i
                  pure (ForInStep.yield ((acc ||| e0 <<< (2 * i * (8 <<< size.toNat))) ||| e1 <<< ((2 * i + 1) * (8 <<< size.toNat))))).run := by
              apply forIn_range_congr; intro i _ hi acc
              have hb : (i + 1) * (8 <<< size.toNat) ≤ 64 := by
                rcases hsz with rfl | rfl | rfl <;>
                  (simp only [show 8 <<< (0b00#2).toNat = 8 from rfl, show 8 <<< (0b01#2).toNat = 16 from rfl,
                    show 8 <<< (0b10#2).toNat = 32 from rfl] at hi ⊢; omega)
              dsimp only; rw [bv128_getSimdLane_eq_of_trunc64 hrn hb, bv128_getSimdLane_eq_of_trunc64 hrm hb]
            change FootprintPost _ s1 s2
              (s1.writeVReg128 rd (forIn (m := Id) [0:64 / (8 <<< size.toNat) / 2] (0#128 : BitVec 128) _).run).advancePC
              (s2.writeVReg128 rd (forIn (m := Id) [0:64 / (8 <<< size.toNat) / 2] (0#128 : BitVec 128) _).run).advancePC
            rw [hloop]; exact fpPost_writeVReg128_advancePC hst hpc rd _
          · simp only [ho3, Bool.false_eq_true, ↓reduceIte]
            have hloop :
                (forIn (m := Id) [0:64 / (8 <<< size.toNat) / 2] (0#128 : BitVec 128) fun i acc =>
                  let e0 := AsmCore.getSimdLane (s1.readVReg128 rn) (8 <<< size.toNat) (64 / (8 <<< size.toNat) / 2 + i)
                  let e1 := AsmCore.getSimdLane (s1.readVReg128 rm) (8 <<< size.toNat) (64 / (8 <<< size.toNat) / 2 + i)
                  pure (ForInStep.yield ((acc ||| e0 <<< (2 * i * (8 <<< size.toNat))) ||| e1 <<< ((2 * i + 1) * (8 <<< size.toNat))))).run =
                (forIn (m := Id) [0:64 / (8 <<< size.toNat) / 2] (0#128 : BitVec 128) fun i acc =>
                  let e0 := AsmCore.getSimdLane (s2.readVReg128 rn) (8 <<< size.toNat) (64 / (8 <<< size.toNat) / 2 + i)
                  let e1 := AsmCore.getSimdLane (s2.readVReg128 rm) (8 <<< size.toNat) (64 / (8 <<< size.toNat) / 2 + i)
                  pure (ForInStep.yield ((acc ||| e0 <<< (2 * i * (8 <<< size.toNat))) ||| e1 <<< ((2 * i + 1) * (8 <<< size.toNat))))).run := by
              apply forIn_range_congr; intro i _ hi acc
              have hb : (64 / (8 <<< size.toNat) / 2 + i + 1) * (8 <<< size.toNat) ≤ 64 := by
                rcases hsz with rfl | rfl | rfl <;>
                  (simp only [show 8 <<< (0b00#2).toNat = 8 from rfl, show 8 <<< (0b01#2).toNat = 16 from rfl,
                    show 8 <<< (0b10#2).toNat = 32 from rfl] at hi ⊢; omega)
              dsimp only; rw [bv128_getSimdLane_eq_of_trunc64 hrn hb, bv128_getSimdLane_eq_of_trunc64 hrm hb]
            change FootprintPost _ s1 s2
              (s1.writeVReg128 rd (forIn (m := Id) [0:64 / (8 <<< size.toNat) / 2] (0#128 : BitVec 128) _).run).advancePC
              (s2.writeVReg128 rd (forIn (m := Id) [0:64 / (8 <<< size.toNat) / 2] (0#128 : BitVec 128) _).run).advancePC
            rw [hloop]; exact fpPost_writeVReg128_advancePC hst hpc rd _
  · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hv hv64 ⊢
    by_cases h2 : (opcode == 0b010#3 || opcode == 0b110#3) && !(size == 0b11#2 && !q)
    · simp only [h2, ↓reduceIte] at hv hv64 ⊢
      cases q with
      | true =>
        simp only [↓reduceIte] at hv ⊢
        rw [hv rn (by simp), hv rm (by simp)]
        exact fpPost_writeVReg128_advancePC hst hpc rd _
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hv64 ⊢
        have hsz : size = 0b00#2 ∨ size = 0b01#2 ∨ size = 0b10#2 := by
          rcases size with ⟨sv, hlt⟩
          match sv, hlt with
          | 0, _ => exact Or.inl rfl | 1, _ => exact Or.inr (Or.inl rfl)
          | 2, _ => exact Or.inr (Or.inr rfl) | 3, _ => simp at h2
        have hrn := hv64 rn (by simp)
        have hrm := hv64 rm (by simp)
        have hloop :
            (forIn (m := Id) [0:64 / (8 <<< size.toNat) / 2] (0#128 : BitVec 128) fun p acc =>
              let part := if opcode == 0b110#3 then 1 else 0
              pure (ForInStep.yield ((acc ||| AsmCore.getSimdLane (s1.readVReg128 rn) (8 <<< size.toNat) (2 * p + part) <<< (2 * p * (8 <<< size.toNat))) |||
                AsmCore.getSimdLane (s1.readVReg128 rm) (8 <<< size.toNat) (2 * p + part) <<< ((2 * p + 1) * (8 <<< size.toNat))))).run =
            (forIn (m := Id) [0:64 / (8 <<< size.toNat) / 2] (0#128 : BitVec 128) fun p acc =>
              let part := if opcode == 0b110#3 then 1 else 0
              pure (ForInStep.yield ((acc ||| AsmCore.getSimdLane (s2.readVReg128 rn) (8 <<< size.toNat) (2 * p + part) <<< (2 * p * (8 <<< size.toNat))) |||
                AsmCore.getSimdLane (s2.readVReg128 rm) (8 <<< size.toNat) (2 * p + part) <<< ((2 * p + 1) * (8 <<< size.toNat))))).run := by
          apply forIn_range_congr; intro p _ hp acc
          have hb : (2 * p + (if opcode == 0b110#3 then 1 else 0) + 1) * (8 <<< size.toNat) ≤ 64 := by
            rcases hsz with rfl | rfl | rfl <;>
              (simp only [show 8 <<< (0b00#2).toNat = 8 from rfl, show 8 <<< (0b01#2).toNat = 16 from rfl,
                show 8 <<< (0b10#2).toNat = 32 from rfl] at hp ⊢; split <;> omega)
          dsimp only; rw [bv128_getSimdLane_eq_of_trunc64 hrn hb, bv128_getSimdLane_eq_of_trunc64 hrm hb]
        change FootprintPost _ s1 s2
          (s1.writeVReg128 rd (forIn (m := Id) [0:64 / (8 <<< size.toNat) / 2] (0#128 : BitVec 128) _).run).advancePC
          (s2.writeVReg128 rd (forIn (m := Id) [0:64 / (8 <<< size.toNat) / 2] (0#128 : BitVec 128) _).run).advancePC
        rw [hloop]; exact fpPost_writeVReg128_advancePC hst hpc rd _
    · simp only [h2, Bool.false_eq_true, ↓reduceIte]
      exact fpPost_setStatus hpc _

/-- Core Tier 2 soundness theorem: for any instruction `inst` with `pureFootprint inst = some fp`,
    evaluating `Arm64.execInstPure inst` on two states `s1` and `s2` that agree on `fp`'s inputs
    yields matching updates on `fp`'s targets, preserves memory and all untouched state, and
    guarantees `inst ≠ .system false 0#16`. Pure SIMD/FP/crypto evaluators are never unfolded. -/
theorem execInstPure_pureFootprint_sound {inst : Arm64.Instr} {fp : PureFootprint}
    {s1 s2 : Arm64.State}
    (hfp : pureFootprint inst = some fp)
    (hag : FootprintAgrees fp s1 s2) :
    FootprintPost fp s1 s2 (Arm64.execInstPure inst s1) (Arm64.execInstPure inst s2) ∧
    inst ≠ .system false 0#16 := by
  have hnsvc : inst ≠ .system false 0#16 := by
    intro h; subst h; change none = some fp at hfp; cases hfp
  refine ⟨?_, hnsvc⟩
  cases inst with
  | adr page rd offset =>
    injection hfp with hfp; subst hfp
    obtain ⟨hst, hpc, _⟩ := hag
    dsimp only [Arm64.execInstPure]; rw [hpc]
    exact fpPost_writeReg64_advancePC hst hpc rd _
  | addSubImm w op rd rn imm12 shift12 =>
    injection hfp with hfp; subst hfp
    obtain ⟨hst, hpc, _, _, _, hg, _, _, _⟩ := hag
    dsimp only [Arm64.execInstPure, Arm64.execAddSubImm]
    rw [readReg_congr (hg rn (by simp))]
    exact fpPost_writeReg_optPState_advancePC hst hpc (fpAddSubSetsFlags op) w rd _ _
      (by cases op <;> cases w <;> rfl)
  | logicalImm w op rd rn mask =>
    injection hfp with hfp; subst hfp
    obtain ⟨hst, hpc, _, _, _, hg, _, _, _⟩ := hag
    dsimp only [Arm64.execInstPure, Arm64.execLogicalImm]
    rw [readReg_congr (hg rn (by simp))]
    have hlog : Arm64.evalLogical w op (s2.readReg w rn) mask s1.pstate =
        Arm64.evalLogical w op (s2.readReg w rn) mask s2.pstate := by
      cases w <;> rfl
    rw [hlog]
    exact fpPost_writeReg_optPState_advancePC hst hpc (fpLogicalSetsFlags op) w rd _ _
      (by cases op <;> cases w <;> rfl)
  | moveWide w op rd imm16 hw =>
    injection hfp with hfp; subst hfp
    obtain ⟨hst, hpc, _, _, _, hg, _, _, _⟩ := hag
    dsimp only [Arm64.execInstPure, Arm64.execMoveWide]
    cases op with
    | MOVZ => exact fpPost_writeReg_advancePC hst hpc w rd _
    | MOVN => exact fpPost_writeReg_advancePC hst hpc w rd _
    | MOVK =>
      rw [readReg_congr (hg rd (by simp [moveWideReadsRd]))]
      exact fpPost_writeReg_advancePC hst hpc w rd _
  | bitfield w op rd rn immr imms =>
    injection hfp with hfp; subst hfp
    obtain ⟨hst, hpc, _, _, _, hg, _, _, _⟩ := hag
    dsimp only [Arm64.execInstPure, Arm64.execBitfield]
    rw [readReg_congr (hg rd (by simp)), readReg_congr (hg rn (by simp))]
    exact fpPost_writeReg_advancePC hst hpc w rd _
  | extr w rd rn rm lsb =>
    injection hfp with hfp; subst hfp
    obtain ⟨hst, hpc, _, _, _, hg, _, _, _⟩ := hag
    dsimp only [Arm64.execInstPure]
    have hrn := hg rn (by simp)
    have hrm := hg rm (by simp)
    cases w with
    | W32 =>
      rw [readReg32_congr hrn, readReg32_congr hrm]
      exact fpPost_writeReg_advancePC hst hpc .W32 rd _
    | W64 =>
      rw [hrn, hrm]
      exact fpPost_writeReg_advancePC hst hpc .W64 rd _
  | logicalShift w op rd rn rm shift amount =>
    injection hfp with hfp; subst hfp
    obtain ⟨hst, hpc, _, _, _, hg, _, _, _⟩ := hag
    dsimp only [Arm64.execInstPure, Arm64.execLogicalShift]
    rw [readReg_congr (hg rn (by simp)), readReg_congr (hg rm (by simp))]
    have hlog : Arm64.evalLogical w op (s2.readReg w rn)
          (Arm64.shiftVal w (s2.readReg w rm) shift amount) s1.pstate =
        Arm64.evalLogical w op (s2.readReg w rn)
          (Arm64.shiftVal w (s2.readReg w rm) shift amount) s2.pstate := by
      cases w <;> rfl
    rw [hlog]
    exact fpPost_writeReg_optPState_advancePC hst hpc (fpLogicalSetsFlags op) w rd _ _
      (by cases op <;> cases w <;> rfl)
  | addSubShift w op rd rn rm shift amount =>
    injection hfp with hfp; subst hfp
    obtain ⟨hst, hpc, _, _, _, hg, _, _, _⟩ := hag
    dsimp only [Arm64.execInstPure, Arm64.execAddSubShift]
    rw [readReg_congr (hg rn (by simp)), readReg_congr (hg rm (by simp))]
    exact fpPost_writeReg_optPState_advancePC hst hpc (fpAddSubSetsFlags op) w rd _ _
      (by cases op <;> cases w <;> rfl)
  | addSubExt w op rd rn rm ext amount =>
    injection hfp with hfp; subst hfp
    obtain ⟨hst, hpc, _, _, _, hg, _, _, _⟩ := hag
    dsimp only [Arm64.execInstPure, Arm64.execAddSubExt]
    rw [readReg_congr (hg rn (by simp)), hg rm (by simp)]
    exact fpPost_writeReg_optPState_advancePC hst hpc (fpAddSubSetsFlags op) w rd _ _
      (by cases op <;> cases w <;> rfl)
  | addSubCarry w op rd rn rm =>
    injection hfp with hfp; subst hfp
    obtain ⟨hst, hpc, _, _, _, hg, _, hf, _⟩ := hag
    dsimp only [Arm64.execInstPure, Arm64.execAddSubCarry]
    rw [readReg_congr (hg rn (by simp)), readReg_congr (hg rm (by simp)), hf rfl]
    exact fpPost_writeReg_optPState_advancePC hst hpc (fpAddSubSetsFlags op) w rd _ _
      (by cases op <;> cases w <;> rfl)
  | condCompareReg w isSub rn rm nzcv cond =>
    injection hfp with hfp; subst hfp
    obtain ⟨hst, hpc, _, _, _, hg, _, hf, _⟩ := hag
    dsimp only [Arm64.execInstPure, Arm64.execCondCompare]
    rw [hf rfl]
    split
    · rw [readReg_congr (hg rn (by simp)), readReg_congr (hg rm (by simp))]
      cases isSub <;> cases w <;> exact fpPost_setPState_advancePC hst hpc _
    · exact fpPost_setPState_advancePC hst hpc _
  | condCompareImm w isSub rn imm5 nzcv cond =>
    injection hfp with hfp; subst hfp
    obtain ⟨hst, hpc, _, _, _, hg, _, hf, _⟩ := hag
    dsimp only [Arm64.execInstPure, Arm64.execCondCompare]
    rw [hf rfl]
    split
    · rw [readReg_congr (hg rn (by simp))]
      cases isSub <;> cases w <;> exact fpPost_setPState_advancePC hst hpc _
    · exact fpPost_setPState_advancePC hst hpc _
  | condSelect w op rd rn rm cond =>
    injection hfp with hfp; subst hfp
    obtain ⟨hst, hpc, _, _, _, hg, _, hf, _⟩ := hag
    dsimp only [Arm64.execInstPure, Arm64.execCondSelect]
    rw [hf rfl, readReg_congr (hg rn (by simp)), readReg_congr (hg rm (by simp))]
    exact fpPost_writeReg_advancePC hst hpc w rd _
  | dataProc1 w op rd rn =>
    injection hfp with hfp; subst hfp
    obtain ⟨hst, hpc, _, _, _, hg, _, _, _⟩ := hag
    dsimp only [Arm64.execInstPure, Arm64.execDataProc1]
    rw [readReg_congr (hg rn (by simp))]
    exact fpPost_writeReg_advancePC hst hpc w rd _
  | dataProc2 w op rd rn rm =>
    injection hfp with hfp; subst hfp
    obtain ⟨hst, hpc, _, _, _, hg, _, _, _⟩ := hag
    dsimp only [Arm64.execInstPure, Arm64.execDataProc2]
    rw [readReg_congr (hg rn (by simp)), readReg_congr (hg rm (by simp))]
    exact fpPost_writeReg_advancePC hst hpc w rd _
  | dataProc3 w op rd rn rm ra =>
    injection hfp with hfp; subst hfp
    obtain ⟨hst, hpc, _, _, _, hg, _, _, _⟩ := hag
    dsimp only [Arm64.execInstPure, Arm64.execDataProc3]
    have hrn := hg rn (by simp)
    have hrm := hg rm (by simp)
    have hra := hg ra (by simp)
    cases op with
    | MADD | MSUB =>
      cases w with
      | W32 =>
        rw [readReg32_congr hra, readReg32_congr hrn, readReg32_congr hrm]
        exact fpPost_writeReg_advancePC hst hpc .W32 rd _
      | W64 =>
        rw [hra, hrn, hrm]
        exact fpPost_writeReg_advancePC hst hpc .W64 rd _
    | SMADDL | SMSUBL | UMADDL | UMSUBL =>
      rw [readReg32_congr hrn, readReg32_congr hrm, hra]
      exact fpPost_writeReg_advancePC hst hpc w rd _
    | SMULH | UMULH =>
      rw [hrn, hrm]
      exact fpPost_writeReg_advancePC hst hpc w rd _
  | crc32 c sz rd rn rm =>
    injection hfp with hfp; subst hfp
    obtain ⟨hst, hpc, _, _, _, hg, _, _, _⟩ := hag
    dsimp only [Arm64.execInstPure]
    rw [readReg32_congr (hg rn (by simp)), hg rm (by simp)]
    exact fpPost_writeReg32_advancePC hst hpc rd _
  | b offset =>
    injection hfp with hfp; subst hfp
    obtain ⟨hst, hpc, _⟩ := hag
    dsimp only [Arm64.execInstPure]; rw [hpc]
    exact fpPost_setPC hst _
  | bl offset =>
    injection hfp with hfp; subst hfp
    obtain ⟨hst, hpc, _⟩ := hag
    dsimp only [Arm64.execInstPure]; rw [hpc]
    exact fpPost_writeReg64_setPC hst Arm64.Reg.lr _ _
  | bCond cond offset =>
    injection hfp with hfp; subst hfp
    obtain ⟨hst, hpc, _, _, _, _, _, hf, _⟩ := hag
    dsimp only [Arm64.execInstPure]; rw [hf rfl, hpc]
    split
    · exact fpPost_setPC hst _
    · exact fpPost_advancePC hst hpc
  | cbz w isNonZero rt offset =>
    injection hfp with hfp; subst hfp
    obtain ⟨hst, hpc, _, _, _, hg, _, _, _⟩ := hag
    dsimp only [Arm64.execInstPure]; rw [readReg_congr (hg rt (by simp)), hpc]
    by_cases hc : (if isNonZero then (s2.readReg w rt == 0#64) != true else s2.readReg w rt == 0#64) = true
    · simp only [hc, ↓reduceIte]; exact fpPost_setPC hst _
    · simp only [hc]; exact fpPost_advancePC hst hpc
  | tbz w isNonZero rt bitPos offset =>
    injection hfp with hfp; subst hfp
    obtain ⟨hst, hpc, _, _, _, hg, _, _, _⟩ := hag
    dsimp only [Arm64.execInstPure]; rw [hg rt (by simp), hpc]
    split
    · exact fpPost_setPC hst _
    · exact fpPost_advancePC hst hpc
  | br rn =>
    injection hfp with hfp; subst hfp
    obtain ⟨hst, _, _, _, _, hg, _, _, _⟩ := hag
    dsimp only [Arm64.execInstPure]; rw [hg rn (by simp)]
    exact fpPost_setPC hst _
  | blr rn =>
    injection hfp with hfp; subst hfp
    obtain ⟨hst, hpc, _, _, _, hg, _, _, _⟩ := hag
    dsimp only [Arm64.execInstPure]; rw [hg rn (by simp), hpc]
    exact fpPost_writeReg64_setPC hst Arm64.Reg.lr _ _
  | ret rn =>
    injection hfp with hfp; subst hfp
    obtain ⟨hst, _, _, _, _, hg, _, _, _⟩ := hag
    dsimp only [Arm64.execInstPure]; rw [hg rn (by simp)]
    exact fpPost_setPC hst _
  | nop | hint _ | barrier _ _ | prfm _ _ | prfmLit _ _ =>
    injection hfp with hfp; subst hfp
    obtain ⟨hst, hpc, _⟩ := hag
    exact fpPost_advancePC hst hpc
  | udf _ =>
    injection hfp with hfp; subst hfp
    obtain ⟨_, hpc, _⟩ := hag
    exact fpPost_setStatus hpc _
  | msrDitImm imm4 =>
    injection hfp with hfp; subst hfp
    obtain ⟨hst, hpc, _⟩ := hag
    refine ⟨?_, fun h => Bool.noConfusion h, rfl⟩
    apply Arm64.CpuState.ext <;> simp [Arm64.execInstPure, patchFootprint, patchGpr, patchVreg,
      Arm64.CpuState.advancePC, Arm64.CpuState.setPC, Arm64.CpuState.setDit,
      Arm64.CpuState.setStatus, hst, hpc]
  | sysReg isRead sysreg rt =>
    injection hfp with hfp; subst hfp
    exact fpPost_sysReg hag
  | system isHalt imm =>
    cases isHalt with
    | true =>
      change some {} = some fp at hfp
      injection hfp with hfp; subst hfp
      obtain ⟨_, hpc, _⟩ := hag
      dsimp only [Arm64.execInstPure]
      by_cases h1 : imm == 1#16
      · simp only [h1, ↓reduceIte]; exact fpPost_setStatus hpc _
      · simp only [h1, Bool.false_eq_true, ↓reduceIte]; exact fpPost_setStatus hpc _
    | false =>
      by_cases h0 : imm == 0#16
      · have heq := eq_of_beq h0; subst heq; exact absurd rfl hnsvc
      · have hne : (false || imm != 0#16) = true := by
          simp [bne, h0]
        change (if (false || imm != 0#16) = true then some {} else none) = some fp at hfp
        simp only [hne, ↓reduceIte, Option.some.injEq] at hfp
        subst hfp
        obtain ⟨_, hpc, _⟩ := hag
        dsimp only [Arm64.execInstPure]
        exact fpPost_setStatus hpc _
  | fmovGprVec sf ftype rmode opcode rn rd =>
    injection hfp with hfp; subst hfp
    exact fpPost_fmovGprVec hag
  | fpDataProc1 ftype opcode rn rd =>
    injection hfp with hfp; subst hfp
    exact fpPost_fpDataProc1 hag
  | fpDataProc2 ftype rm opcode rn rd =>
    injection hfp with hfp; subst hfp
    obtain ⟨hst, hpc, _, _, _, _, _, _, _, _, hv64, hv32⟩ := hag
    unfold fpDataProc2Footprint at hv64 hv32 ⊢
    dsimp only [Arm64.execInstPure]
    by_cases hop : opcode <= 0b1000#4
    · by_cases hf0 : ftype == 0b00#2
      · simp only [hop, hf0, ↓reduceIte] at hv32 ⊢
        rw [hv32 rn (by simp), hv32 rm (by simp)]
        exact fpPost_writeVReg32_orFpsr_advancePC hst hpc rd _ _
      · by_cases hf1 : ftype == 0b01#2
        · simp only [hop, hf0, hf1, Bool.false_eq_true, ↓reduceIte] at hv64 ⊢
          rw [hv64 rn (by simp), hv64 rm (by simp)]
          exact fpPost_writeVReg64_orFpsr_advancePC hst hpc rd _ _
        · simp only [hop, hf0, hf1, Bool.false_eq_true, ↓reduceIte]
          exact fpPost_setStatus hpc _
    · simp only [hop, ↓reduceIte]
      exact fpPost_setStatus hpc _
  | fpCompare ftype rm op rn opcode2 =>
    injection hfp with hfp; subst hfp
    obtain ⟨hst, hpc, _, _, _, _, _, _, _, _, hv64, hv32⟩ := hag
    unfold fpCompareFootprint at hv64 hv32 ⊢
    dsimp only [Arm64.execInstPure]
    by_cases hop : op == 0b00#2 &&
        (opcode2 == 0b00000#5 || opcode2 == 0b01000#5 ||
         opcode2 == 0b10000#5 || opcode2 == 0b11000#5)
    · by_cases hf0 : ftype == 0b00#2
      · simp only [hop, hf0, ↓reduceIte] at hv32 ⊢
        cases hwz : opcode2.getLsbD 3
        · simp only [hwz, Bool.false_eq_true, ↓reduceIte] at hv32 ⊢
          rw [hv32 rn (by simp), hv32 rm (by simp)]
          exact fpPost_setPState_orFpsr_advancePC hst hpc _ _
        · simp only [hwz, ↓reduceIte] at hv32 ⊢
          rw [hv32 rn (by simp)]
          exact fpPost_setPState_orFpsr_advancePC hst hpc _ _
      · by_cases hf1 : ftype == 0b01#2
        · simp only [hop, hf0, hf1, Bool.false_eq_true, ↓reduceIte] at hv64 ⊢
          cases hwz : opcode2.getLsbD 3
          · simp only [hwz, Bool.false_eq_true, ↓reduceIte] at hv64 ⊢
            rw [hv64 rn (by simp), hv64 rm (by simp)]
            exact fpPost_setPState_orFpsr_advancePC hst hpc _ _
          · simp only [hwz, ↓reduceIte] at hv64 ⊢
            rw [hv64 rn (by simp)]
            exact fpPost_setPState_orFpsr_advancePC hst hpc _ _
        · simp only [hop, hf0, hf1, Bool.false_eq_true, ↓reduceIte]
          exact fpPost_setStatus hpc _
    · simp only [hop, Bool.false_eq_true, ↓reduceIte]
      exact fpPost_setStatus hpc _
  | fpImm ftype imm8 rd =>
    injection hfp with hfp; subst hfp
    obtain ⟨hst, hpc, _⟩ := hag
    unfold fpImmFootprint
    dsimp only [Arm64.execInstPure]
    by_cases hf0 : ftype == 0b00#2
    · simp only [hf0, Bool.true_or, ↓reduceIte]
      exact fpPost_writeVReg32_advancePC hst hpc rd _
    · by_cases hf1 : ftype == 0b01#2
      · simp only [hf0, hf1, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        exact fpPost_writeVReg64_advancePC hst hpc rd _
      · simp only [hf0, hf1, Bool.false_or, Bool.false_eq_true, ↓reduceIte]
        exact fpPost_setStatus hpc _
  | fpCondCompare ftype rm cond rn op nzcv =>
    injection hfp with hfp; subst hfp
    obtain ⟨hst, hpc, _, _, _, _, _, hf, _, _, hv64, hv32⟩ := hag
    unfold fpCondCompareFootprint at hf hv64 hv32 ⊢
    dsimp only [Arm64.execInstPure]
    by_cases hf0 : ftype == 0b00#2
    · simp only [hf0, ↓reduceIte] at hf hv32 ⊢
      rw [hf trivial, hv32 rn (by simp), hv32 rm (by simp)]
      exact fpPost_setPState_orFpsr_advancePC hst hpc _ _
    · by_cases hf1 : ftype == 0b01#2
      · simp only [hf0, hf1, Bool.false_eq_true, ↓reduceIte] at hf hv64 ⊢
        rw [hf trivial, hv64 rn (by simp), hv64 rm (by simp)]
        exact fpPost_setPState_orFpsr_advancePC hst hpc _ _
      · simp only [hf0, hf1, Bool.false_eq_true, ↓reduceIte]
        exact fpPost_setStatus hpc _
  | fpCondSelect ftype rm cond rn rd =>
    injection hfp with hfp; subst hfp
    obtain ⟨hst, hpc, _, _, _, _, _, hf, _, _, hv64, hv32⟩ := hag
    unfold fpCondSelectFootprint at hf hv64 hv32 ⊢
    dsimp only [Arm64.execInstPure]
    by_cases hf0 : ftype == 0b00#2
    · simp only [hf0, ↓reduceIte] at hf hv32 ⊢
      rw [hf trivial, hv32 rn (by simp), hv32 rm (by simp)]
      exact fpPost_writeVReg32_advancePC hst hpc rd _
    · by_cases hf1 : ftype == 0b01#2
      · simp only [hf0, hf1, Bool.false_eq_true, ↓reduceIte] at hf hv64 ⊢
        rw [hf trivial, hv64 rn (by simp), hv64 rm (by simp)]
        exact fpPost_writeVReg64_advancePC hst hpc rd _
      · simp only [hf0, hf1, Bool.false_eq_true, ↓reduceIte]
        exact fpPost_setStatus hpc _
  | fpDataProc3 ftype o1 rm o0 ra rn rd =>
    injection hfp with hfp; subst hfp
    obtain ⟨hst, hpc, _, _, _, _, _, _, _, _, hv64, hv32⟩ := hag
    unfold fpDataProc3Footprint at hv64 hv32 ⊢
    dsimp only [Arm64.execInstPure]
    by_cases hf0 : ftype == 0b00#2
    · simp only [hf0, ↓reduceIte] at hv32 ⊢
      rw [hv32 rn (by simp), hv32 rm (by simp), hv32 ra (by simp)]
      exact fpPost_writeVReg32_orFpsr_advancePC hst hpc rd _ _
    · by_cases hf1 : ftype == 0b01#2
      · simp only [hf0, hf1, Bool.false_eq_true, ↓reduceIte] at hv64 ⊢
        rw [hv64 rn (by simp), hv64 rm (by simp), hv64 ra (by simp)]
        exact fpPost_writeVReg64_orFpsr_advancePC hst hpc rd _ _
      · simp only [hf0, hf1, Bool.false_eq_true, ↓reduceIte]
        exact fpPost_setStatus hpc _
  | fpFixedConv sf ftype rmode opcode scale rn rd =>
    injection hfp with hfp; subst hfp
    exact fpPost_fpFixedConv hag
  | simdImmShift q op immh immb opc rn rd =>
    injection hfp with hfp; subst hfp
    exact fpPost_simdImmShift hag
  | simdInsDup q op imm5 imm4 rn rd =>
    injection hfp with hfp; subst hfp
    exact fpPost_simdInsDup hag
  | simdThreeSame q u size rm opcode rn rd =>
    injection hfp with hfp; subst hfp
    exact fpPost_simdThreeSame hag
  | simdTwoRegMisc q u size opcode rn rd =>
    injection hfp with hfp; subst hfp
    exact fpPost_simdTwoRegMisc hag
  | simdAcrossLanes q u size opcode rn rd =>
    injection hfp with hfp; subst hfp
    exact fpPost_simdAcrossLanes hag
  | simdPermute q size rm opcode rn rd =>
    injection hfp with hfp; subst hfp
    exact fpPost_simdPermute hag
  | simdExt q rm imm4 rn rd =>
    injection hfp with hfp; subst hfp
    obtain ⟨hst, hpc, _, _, _, _, hv, _, _⟩ := hag
    unfold simdExtFootprint at hv ⊢
    dsimp only [Arm64.execInstPure]
    by_cases hu : !q && imm4.getLsbD 3
    · simp only [hu, ↓reduceIte]; exact fpPost_setStatus hpc _
    · simp only [hu, Bool.false_eq_true, ↓reduceIte] at hv ⊢
      rw [hv rn (by simp), hv rm (by simp)]
      cases q
      · exact fpPost_writeVReg64_advancePC hst hpc rd _
      · exact fpPost_writeVReg128_advancePC hst hpc rd _
  | simdTbl q rm len isTbx rn rd =>
    dsimp only [pureFootprint] at hfp
    cases q with
    | true =>
      simp only [↓reduceIte, Option.some.injEq] at hfp; subst hfp
      exact fpPost_simdTbl (q := true) hag
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfp; subst hfp
      exact fpPost_simdTbl (q := false) hag
  | simdAddpScalar rn rd =>
    injection hfp with hfp; subst hfp
    obtain ⟨hst, hpc, _, _, _, _, hv, _, _⟩ := hag
    dsimp only [Arm64.execInstPure]; rw [hv rn (by simp)]
    exact fpPost_writeVReg64_advancePC hst hpc rd _
  | simdDupScalar imm5 rn rd =>
    injection hfp with hfp; subst hfp
    obtain ⟨hst, hpc, _, _, _, _, hv, _, _⟩ := hag
    unfold simdDupScalarFootprint at hv ⊢
    dsimp only [Arm64.execInstPure]
    by_cases h0 : imm5.extractLsb' 0 4 == 0#4
    · simp only [h0, ↓reduceIte]; exact fpPost_setStatus hpc _
    · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hv ⊢
      rw [hv rn (by simp)]
      exact fpPost_writeVReg128_advancePC hst hpc rd _
  | simdShlScalar shift rn rd =>
    injection hfp with hfp; subst hfp
    obtain ⟨hst, hpc, _, _, _, _, _, _, _, _, hv64, _⟩ := hag
    dsimp only [Arm64.execInstPure]; rw [hv64 rn (by simp)]
    exact fpPost_writeVReg64_advancePC hst hpc rd _
  | simdPmull q is64 rm rn rd =>
    dsimp only [pureFootprint] at hfp
    cases q with
    | true =>
      simp only [↓reduceIte, Option.some.injEq] at hfp; subst hfp
      obtain ⟨hst, hpc, _, _, _, _, hv, _, _⟩ := hag
      dsimp only [Arm64.execInstPure]; rw [hv rn (by simp), hv rm (by simp)]
      exact fpPost_writeVReg128_advancePC hst hpc rd _
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfp; subst hfp
      obtain ⟨hst, hpc, _, _, _, _, _, _, _, _, hv64, _⟩ := hag
      dsimp only [Arm64.execInstPure, AsmCore.evalPmull]
      have hrn : (s1.readVReg128 rn).truncate 64 = (s2.readVReg128 rn).truncate 64 := hv64 rn (by simp)
      have hrm : (s1.readVReg128 rm).truncate 64 = (s2.readVReg128 rm).truncate 64 := hv64 rm (by simp)
      simp only [Bool.false_eq_true, ↓reduceIte, hrn, hrm]
      exact fpPost_writeVReg128_advancePC hst hpc rd _
  | simdThreeDiff q u size rm opcode rn rd =>
    injection hfp with hfp; subst hfp
    obtain ⟨hst, hpc, _, _, _, _, hv, _, _⟩ := hag
    unfold simdThreeDiffFootprint at hv ⊢
    dsimp only [Arm64.execInstPure]
    by_cases hvld : Arm64.validSimdThreeDiff size opcode
    · simp only [hvld, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hv ⊢
      rw [hv rd (by simp), hv rn (by simp), hv rm (by simp)]
      exact fpPost_writeVReg128_advancePC hst hpc rd _
    · simp only [hvld, Bool.not_false, ↓reduceIte]
      exact fpPost_setStatus hpc _
  | aes op vd vn =>
    injection hfp with hfp; subst hfp
    obtain ⟨hst, hpc, _, _, _, _, hv, _, _⟩ := hag
    dsimp only [Arm64.execInstPure]; rw [hv vd (by simp), hv vn (by simp)]
    exact fpPost_writeVReg128_advancePC hst hpc vd _
  | cryptoSha2Reg opcode rn rd =>
    injection hfp with hfp; subst hfp
    obtain ⟨hst, hpc, _, _, _, _, hv, _, _⟩ := hag
    have hrd := hv rd (by simp)
    dsimp only [Arm64.execInstPure]; rw [hrd, hv rn (by simp)]
    exact fpPost_applySimdResult hst hpc rd hrd _
  | cryptoSha3Reg opcode rm rn rd =>
    injection hfp with hfp; subst hfp
    obtain ⟨hst, hpc, _, _, _, _, hv, _, _⟩ := hag
    have hrd := hv rd (by simp)
    dsimp only [Arm64.execInstPure]; rw [hrd, hv rn (by simp), hv rm (by simp)]
    exact fpPost_applySimdResult hst hpc rd hrd _
  | cryptoSha512Reg2 rn rd =>
    injection hfp with hfp; subst hfp
    obtain ⟨hst, hpc, _, _, _, _, hv, _, _⟩ := hag
    dsimp only [Arm64.execInstPure]; rw [hv rd (by simp), hv rn (by simp)]
    exact fpPost_writeVReg128_advancePC hst hpc rd _
  | cryptoSha512Reg3 opcode rm rn rd =>
    injection hfp with hfp; subst hfp
    obtain ⟨hst, hpc, _, _, _, _, hv, _, _⟩ := hag
    dsimp only [Arm64.execInstPure]; rw [hv rd (by simp), hv rn (by simp), hv rm (by simp)]
    exact fpPost_writeVReg128_advancePC hst hpc rd _
  | cryptoSha3FourReg isBcax rm ra rn rd =>
    injection hfp with hfp; subst hfp
    obtain ⟨hst, hpc, _, _, _, _, hv, _, _⟩ := hag
    dsimp only [Arm64.execInstPure]; rw [hv rn (by simp), hv rm (by simp), hv ra (by simp)]
    exact fpPost_writeVReg128_advancePC hst hpc rd _
  | cryptoXar rm imm6 rn rd =>
    injection hfp with hfp; subst hfp
    obtain ⟨hst, hpc, _, _, _, _, hv, _, _⟩ := hag
    dsimp only [Arm64.execInstPure]; rw [hv rn (by simp), hv rm (by simp)]
    exact fpPost_writeVReg128_advancePC hst hpc rd _
  | simdFabdScalar is64 rm rn rd =>
    dsimp only [pureFootprint] at hfp
    cases is64 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfp; subst hfp
      obtain ⟨hst, hpc, _, _, _, _, _, _, _, _, _, hv32⟩ := hag
      dsimp only [Arm64.execInstPure]
      rw [hv32 rn (by simp), hv32 rm (by simp)]
      exact fpPost_writeVReg32_orFpsr_advancePC hst hpc rd _ _
    | true =>
      simp only [↓reduceIte, Option.some.injEq] at hfp; subst hfp
      obtain ⟨hst, hpc, _, _, _, _, _, _, _, _, hv64, _⟩ := hag
      dsimp only [Arm64.execInstPure]
      rw [hv64 rn (by simp), hv64 rm (by simp)]
      exact fpPost_writeVReg64_orFpsr_advancePC hst hpc rd _ _
  | simdIntToFpScalar unsigned is64 rn rd =>
    dsimp only [pureFootprint] at hfp
    cases is64 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfp; subst hfp
      obtain ⟨hst, hpc, _, _, _, _, _, _, _, _, _, hv32⟩ := hag
      dsimp only [Arm64.execInstPure]
      rw [hv32 rn (by simp)]
      exact fpPost_writeVReg32_orFpsr_advancePC hst hpc rd _ _
    | true =>
      simp only [↓reduceIte, Option.some.injEq] at hfp; subst hfp
      obtain ⟨hst, hpc, _, _, _, _, _, _, _, _, hv64, _⟩ := hag
      dsimp only [Arm64.execInstPure]
      rw [hv64 rn (by simp)]
      exact fpPost_writeVReg64_orFpsr_advancePC hst hpc rd _ _
  | simdFpToIntScalar unsigned is64 rn rd =>
    dsimp only [pureFootprint] at hfp
    cases is64 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfp; subst hfp
      obtain ⟨hst, hpc, _, _, _, _, _, _, _, _, _, hv32⟩ := hag
      dsimp only [Arm64.execInstPure]
      rw [hv32 rn (by simp)]
      exact fpPost_writeVReg32_orFpsr_advancePC hst hpc rd _ _
    | true =>
      simp only [↓reduceIte, Option.some.injEq] at hfp; subst hfp
      obtain ⟨hst, hpc, _, _, _, _, _, _, _, _, hv64, _⟩ := hag
      dsimp only [Arm64.execInstPure]
      rw [hv64 rn (by simp)]
      exact fpPost_writeVReg64_orFpsr_advancePC hst hpc rd _ _
  | simdFmulElem2s idx rm rn rd =>
    injection hfp with hfp; subst hfp
    obtain ⟨hst, hpc, _, _, _, _, hv, _, _, _, hv64, _⟩ := hag
    dsimp only [Arm64.execInstPure]
    rw [hv64 rn (by simp), hv rm (by simp)]
    exact fpPost_writeVReg64_orFpsr_advancePC hst hpc rd _ _
  | simdFaddpScalar is64 rn rd =>
    dsimp only [pureFootprint] at hfp
    cases is64 with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at hfp; subst hfp
      obtain ⟨hst, hpc, _, _, _, _, _, _, _, _, hv64, _⟩ := hag
      dsimp only [Arm64.execInstPure]
      rw [hv64 rn (by simp)]
      exact fpPost_writeVReg32_orFpsr_advancePC hst hpc rd _ _
    | true =>
      simp only [↓reduceIte, Option.some.injEq] at hfp; subst hfp
      obtain ⟨hst, hpc, _, _, _, _, hv, _, _⟩ := hag
      dsimp only [Arm64.execInstPure]
      rw [hv rn (by simp)]
      exact fpPost_writeVReg64_orFpsr_advancePC hst hpc rd _ _
  | simdElem op =>
    injection hfp with hfp; subst hfp
    obtain ⟨hst, hpc, _, _, _, _, hv, _, _⟩ := hag
    dsimp only [Arm64.execInstPure, simdElemFootprint] at hv ⊢
    have hrd := hv op.regs.2.2 (by simp)
    have hrn := hv op.regs.2.1 (by simp)
    have hrm := hv op.regs.1 (by simp)
    rw [hrd, hrn, hrm]
    exact fpPost_applySimdSatResult hst hpc op.regs.2.2 hrd _ _
  | simdScalar op =>
    injection hfp with hfp; subst hfp
    exact fpPost_simdScalar hag
  | _ => cases hfp

/-- Check that every GPR in `rs` has a concrete (`.conc`) tag in `ps`. -/
@[expose] def allGprsConc (ps : Arm64PartialFastState) : List Arm64.Reg → Bool
  | [] => true
  | r :: rest => (ps.getGprTag r).isConc && allGprsConc ps rest

/-- Check that every SIMD/FP register in `vs` has a concrete (`.conc`) tag in `ps`. -/
@[expose] def allVregsConc (ps : Arm64PartialFastState) : List (BitVec 5) → Bool
  | [] => true
  | v :: rest => (ps.getVRegTag v).isConc && allVregsConc ps rest

/-- Check that the low `n` bytes of a `ByteTag8` are concrete (`.conc`). -/
@[expose] def byteTag8LowBytesConc (bs : ByteTag8) : Nat → Bool
  | 0 => true
  | k + 1 => (bs.get k).isConc && byteTag8LowBytesConc bs k

/-- Helper for `regTagLowBytesConc` when `n > 0` without inline `match`. -/
@[expose] def regTagLowBytesConcPos (n : Nat) : RegTag → Bool
  | .conc => true
  | .bytes bs => byteTag8LowBytesConc bs n
  | _ => false

/-- Check that the low `n` bytes (`n ≤ 8`) of a 64-bit `RegTag` are concrete (`.conc`). -/
@[expose] def regTagLowBytesConc (t : RegTag) (n : Nat) : Bool :=
  if n == 0 then true else regTagLowBytesConcPos n t

/-- Helper for `vregTagLowBytesConc` when `1 ≤ n ≤ 8` (`.hiUnknown`-safe). -/
@[expose] def vregTagLowBytesConcLo (n : Nat) : VRegTag → Bool
  | .conc => true
  | .hiUnknown => true
  | .unknown => false
  | .bytes lo _ => byteTag8LowBytesConc lo n

/-- Helper for `vregTagLowBytesConc` when `n > 8`. -/
@[expose] def vregTagLowBytesConcHi (n : Nat) : VRegTag → Bool
  | .conc => true
  | .hiUnknown => false
  | .unknown => false
  | .bytes lo hi => lo.isAllConc && byteTag8LowBytesConc hi (n - 8)

/-- Check that the low `n` bytes (`n ≤ 16`) of a 128-bit `VRegTag` are concrete (`.conc`).
    In particular, `vregTagLowBytesConc t 8` and `vregTagLowBytesConc t 4` accept `.hiUnknown`
    tags so 64-bit D-register and 32-bit S-register operations succeed across callee-saved boundaries. -/
@[expose] def vregTagLowBytesConc (t : VRegTag) (n : Nat) : Bool :=
  if n == 0 then true
  else if n.ble 8 then vregTagLowBytesConcLo n t
  else vregTagLowBytesConcHi n t

/-- Check that bytes `[start, start + len)` of a 128-bit `VRegTag` are concrete (`.conc`). -/
@[expose] def vregTagRangeConc (t : VRegTag) (start : Nat) : Nat → Bool
  | 0 => true
  | rem + 1 => (t.getByte start).isConc && vregTagRangeConc t (start + 1) rem

/-- Build a canonical 64-bit `RegTag` from a per-byte provenance function `f : Nat → ByteTag`. -/
@[expose, inline] def fallbackRegTagOfFn (f : Nat → ByteTag) : RegTag :=
  RegTag.ofByteTag8 ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7⟩

/-- Build a canonical 128-bit `VRegTag` from a per-byte provenance function `f : Nat → ByteTag`. -/
@[expose, inline] def vregTagOfFn (f : Nat → ByteTag) : VRegTag :=
  VRegTag.ofByteTag8s
    ⟨f 0, f 1, f 2, f 3, f 4, f 5, f 6, f 7⟩
    ⟨f 8, f 9, f 10, f 11, f 12, f 13, f 14, f 15⟩

/-- Check that the low 32 bits (4 bytes) of every GPR in `rs` are concrete in `ps`. -/
@[expose] def allGprsLo32Conc (ps : Arm64PartialFastState) : List Arm64.Reg → Bool
  | [] => true
  | r :: rest => regTagLowBytesConc (ps.getGprTag r) 4 && allGprsLo32Conc ps rest

/-- Check that the low 64 bits (8 bytes) of every SIMD/FP register in `vs` are concrete in `ps`
    (accepting `.hiUnknown`). -/
@[expose] def allVregsLo64Conc (ps : Arm64PartialFastState) : List (BitVec 5) → Bool
  | [] => true
  | v :: rest => vregTagLowBytesConc (ps.getVRegTag v) 8 && allVregsLo64Conc ps rest

/-- Check that the low 32 bits (4 bytes) of every SIMD/FP register in `vs` are concrete in `ps`
    (accepting `.hiUnknown`). -/
@[expose] def allVregsLo32Conc (ps : Arm64PartialFastState) : List (BitVec 5) → Bool
  | [] => true
  | v :: rest => vregTagLowBytesConc (ps.getVRegTag v) 4 && allVregsLo32Conc ps rest

private theorem byteTag8LowBytesConc_get {bs : ByteTag8} :
    ∀ {n : Nat}, byteTag8LowBytesConc bs n = true → ∀ {j : Nat}, j < n → bs.get j = .conc
  | 0, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, h, j, hj => by
    simp only [byteTag8LowBytesConc, Bool.and_eq_true] at h
    by_cases hjk : j = k
    · subst hjk; exact (ByteTag.isConc_iff _).mp h.1
    · exact byteTag8LowBytesConc_get h.2 (by omega)

private theorem regTagLowBytesConc_byteTag {t : RegTag} {n : Nat}
    (h : regTagLowBytesConc t n = true) {j : Nat} (hj : j < n) (hj8 : j < 8) :
    t.byteTag j = .conc := by
  have hn : (n == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  simp only [regTagLowBytesConc, hn, Bool.false_eq_true, ↓reduceIte] at h
  cases t with
  | conc =>
    simp only [RegTag.byteTag, RegTag.toByteTag8, ByteTag8.conc]
    match j, hj8 with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  | bytes bs =>
    exact byteTag8LowBytesConc_get h hj
  | unknown | relPtr _ _ | negRelPtr _ _ =>
    simp [regTagLowBytesConcPos] at h

private theorem regTagLowBytesConc_eq_trunc32 {ρ : Nat → BitVec 64} {c a : BitVec 64}
    {t : RegTag} (hag : t.agrees ρ c a) (hc : regTagLowBytesConc t 4 = true) :
    a.truncate 32 = c.truncate 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.truncate, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  have hbyte := RegTag.agrees_byteTag hag (j := i / 8) (by omega)
  rw [regTagLowBytesConc_byteTag hc (j := i / 8) (by omega) (by omega)] at hbyte
  simp only [ByteTag.agrees] at hbyte
  have hbit := congrArg (fun x => x.getLsbD (i % 8)) hbyte
  simp only [BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega, decide_true, Bool.true_and,
    show 8 * (i / 8) + i % 8 = i by omega] at hbit
  exact hbit

private theorem vregTagLowBytesConc_getByte {t : VRegTag} {n : Nat}
    (h : vregTagLowBytesConc t n = true) {j : Nat} (hj : j < n) (hj16 : j < 16) :
    t.getByte j = .conc := by
  have hn0 : (n == 0) = false := beq_eq_false_iff_ne.mpr (by omega)
  simp only [vregTagLowBytesConc, hn0, Bool.false_eq_true, ↓reduceIte] at h
  by_cases hn8 : n.ble 8 = true
  · simp only [hn8, ↓reduceIte] at h
    have hle8 : n ≤ 8 := Nat.ble_eq.mp hn8
    have hj8 : j < 8 := by omega
    simp only [VRegTag.getByte, hj8, ↓reduceIte]
    cases t with
    | conc | hiUnknown =>
      simp only [VRegTag.lo8, ByteTag8.conc]
      match j, hj8 with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
    | unknown => simp [vregTagLowBytesConcLo] at h
    | bytes lo hi => exact byteTag8LowBytesConc_get h hj
  · have hn8f : n.ble 8 = false := Bool.eq_false_iff.mpr hn8
    simp only [hn8f, Bool.false_eq_true, ↓reduceIte] at h
    cases t with
    | conc =>
      by_cases hj8 : j < 8
      · simp only [VRegTag.getByte, hj8, ↓reduceIte, VRegTag.lo8, ByteTag8.conc]
        match j, hj8 with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
      · simp only [VRegTag.getByte, hj8, ↓reduceIte, VRegTag.hi8, ByteTag8.conc]
        have hj' : j - 8 < 8 := by omega
        match j - 8, hj' with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
    | unknown | hiUnknown => simp [vregTagLowBytesConcHi] at h
    | bytes lo hi =>
      simp only [vregTagLowBytesConcHi, Bool.and_eq_true] at h
      by_cases hj8 : j < 8
      · have hlo : lo = ByteTag8.conc := (ByteTag8.isAllConc_iff lo).mp h.1
        simp only [VRegTag.getByte, hj8, ↓reduceIte, VRegTag.lo8, hlo, ByteTag8.conc]
        match j, hj8 with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
      · simp only [VRegTag.getByte, hj8, ↓reduceIte, VRegTag.hi8]
        exact byteTag8LowBytesConc_get h.2 (by omega)

private theorem vregTagLowBytesConc_eq_trunc64 {ρ : Nat → BitVec 64} {c a : BitVec 128}
    {t : VRegTag} (hag : t.agrees ρ c a) (hc : vregTagLowBytesConc t 8 = true) :
    a.truncate 64 = c.truncate 64 := by
  have hb := (VRegTag.agrees_iff_bytes ρ c a t).mp hag
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.truncate, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  have hbyte := hb (i / 8) (by omega)
  rw [vregTagLowBytesConc_getByte hc (j := i / 8) (by omega) (by omega)] at hbyte
  simp only [ByteTag.agrees] at hbyte
  have hbit := congrArg (fun x => x.getLsbD (i % 8)) hbyte
  simp only [BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega, decide_true, Bool.true_and,
    show 8 * (i / 8) + i % 8 = i by omega] at hbit
  exact hbit

private theorem vregTagLowBytesConc_eq_trunc32 {ρ : Nat → BitVec 64} {c a : BitVec 128}
    {t : VRegTag} (hag : t.agrees ρ c a) (hc : vregTagLowBytesConc t 4 = true) :
    a.truncate 32 = c.truncate 32 := by
  have hb := (VRegTag.agrees_iff_bytes ρ c a t).mp hag
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.truncate, BitVec.getLsbD_setWidth, hi, decide_true, Bool.true_and]
  have hbyte := hb (i / 8) (by omega)
  rw [vregTagLowBytesConc_getByte hc (j := i / 8) (by omega) (by omega)] at hbyte
  simp only [ByteTag.agrees] at hbyte
  have hbit := congrArg (fun x => x.getLsbD (i % 8)) hbyte
  simp only [BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega, decide_true, Bool.true_and,
    show 8 * (i / 8) + i % 8 = i by omega] at hbit
  exact hbit

private theorem vregTagRangeConc_getByte {t : VRegTag} :
    ∀ {start len : Nat}, vregTagRangeConc t start len = true →
      ∀ {j : Nat}, start ≤ j → j < start + len → t.getByte j = .conc
  | _, 0, _, _, hlo, hhi => by omega
  | start, rem + 1, h, j, hlo, hhi => by
    simp only [vregTagRangeConc, Bool.and_eq_true] at h
    by_cases heq : j = start
    · subst heq; exact (ByteTag.isConc_iff _).mp h.1
    · exact vregTagRangeConc_getByte h.2 (by omega) (by omega)

private theorem fallbackRegTagOfFn_agrees {ρ : Nat → BitVec 64} {c a : BitVec 64}
    {f : Nat → ByteTag}
    (h : ∀ j < 8, (f j).agrees ρ (c.extractLsb' (8 * j) 8) (a.extractLsb' (8 * j) 8)) :
    (fallbackRegTagOfFn f).agrees ρ c a := by
  unfold fallbackRegTagOfFn
  rw [RegTag.agrees_ofByteTag8_iff]
  intro j hj
  match j, hj with
  | 0, _ => exact h 0 (by omega)
  | 1, _ => exact h 1 (by omega)
  | 2, _ => exact h 2 (by omega)
  | 3, _ => exact h 3 (by omega)
  | 4, _ => exact h 4 (by omega)
  | 5, _ => exact h 5 (by omega)
  | 6, _ => exact h 6 (by omega)
  | 7, _ => exact h 7 (by omega)

private theorem fallbackRegTagOfFn_idsLt {n : Nat} {f : Nat → ByteTag}
    (h : ∀ j < 8, (f j).idsLt n) :
    (fallbackRegTagOfFn f).idsLt n := by
  unfold fallbackRegTagOfFn
  apply Arm64PartialFastState.RegTag.idsLt_ofByteTag8
  intro j hj
  match j, hj with
  | 0, _ => exact h 0 (by omega)
  | 1, _ => exact h 1 (by omega)
  | 2, _ => exact h 2 (by omega)
  | 3, _ => exact h 3 (by omega)
  | 4, _ => exact h 4 (by omega)
  | 5, _ => exact h 5 (by omega)
  | 6, _ => exact h 6 (by omega)
  | 7, _ => exact h 7 (by omega)

private theorem vregTagOfFn_getByte (f : Nat → ByteTag) {j : Nat} (hj : j < 16) :
    (vregTagOfFn f).getByte j = f j := by
  unfold vregTagOfFn VRegTag.getByte
  rw [VRegTag.lo8_ofByteTag8s, VRegTag.hi8_ofByteTag8s]
  by_cases hj8 : j < 8
  · simp only [hj8, ↓reduceIte]
    match j, hj8 with | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => rfl
  · simp only [hj8, ↓reduceIte]
    have hj' : j - 8 < 8 := by omega
    match j, hj, hj8 with
    | 8, _, _ | 9, _, _ | 10, _, _ | 11, _, _ | 12, _, _ | 13, _, _ | 14, _, _ | 15, _, _ => rfl

private theorem vregTagOfFn_agrees {ρ : Nat → BitVec 64} {c a : BitVec 128}
    {f : Nat → ByteTag}
    (h : ∀ j < 16, (f j).agrees ρ (c.extractLsb' (8 * j) 8) (a.extractLsb' (8 * j) 8)) :
    (vregTagOfFn f).agrees ρ c a := by
  rw [VRegTag.agrees_iff_bytes]
  intro j hj
  rw [vregTagOfFn_getByte f hj]
  exact h j hj

private theorem vregTagOfFn_idsLt {n : Nat} {f : Nat → ByteTag}
    (h : ∀ j < 16, (f j).idsLt n) :
    (vregTagOfFn f).idsLt n := by
  unfold vregTagOfFn
  apply Arm64PartialFastState.VRegTag.idsLt_ofByteTag8s
  · intro j hj
    match j, hj with
    | 0, _ => exact h 0 (by omega)
    | 1, _ => exact h 1 (by omega)
    | 2, _ => exact h 2 (by omega)
    | 3, _ => exact h 3 (by omega)
    | 4, _ => exact h 4 (by omega)
    | 5, _ => exact h 5 (by omega)
    | 6, _ => exact h 6 (by omega)
    | 7, _ => exact h 7 (by omega)
  · intro j hj
    match j, hj with
    | 0, _ => exact h 8 (by omega)
    | 1, _ => exact h 9 (by omega)
    | 2, _ => exact h 10 (by omega)
    | 3, _ => exact h 11 (by omega)
    | 4, _ => exact h 12 (by omega)
    | 5, _ => exact h 13 (by omega)
    | 6, _ => exact h 14 (by omega)
    | 7, _ => exact h 15 (by omega)

private theorem vregTag_getByte_idsLt {n : Nat} {t : VRegTag} (h : t.idsLt n)
    {j : Nat} (hj : j < 16) : (t.getByte j).idsLt n := by
  unfold VRegTag.getByte
  by_cases hj8 : j < 8
  · simp only [hj8, ↓reduceIte]; exact h.1 j hj8
  · simp only [hj8, ↓reduceIte]; exact h.2 (j - 8) (by omega)

private theorem allGprsConc_iff (ps : Arm64PartialFastState) :
    ∀ rs : List Arm64.Reg, allGprsConc ps rs = true ↔ ∀ r ∈ rs, ps.getGprTag r = .conc
  | [] => by simp [allGprsConc]
  | r :: rest => by
    simp only [allGprsConc, Bool.and_eq_true, allGprsConc_iff, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      cases ht : ps.getGprTag r <;> simp [ht, RegTag.isConc] at h1 ⊢
    · rintro ⟨h1, h2⟩
      exact ⟨by simp [h1, RegTag.isConc], h2⟩

private theorem allVregsConc_iff (ps : Arm64PartialFastState) :
    ∀ vs : List (BitVec 5), allVregsConc ps vs = true ↔ ∀ v ∈ vs, ps.getVRegTag v = .conc
  | [] => by simp [allVregsConc]
  | v :: rest => by
    simp only [allVregsConc, Bool.and_eq_true, allVregsConc_iff, List.mem_cons, forall_eq_or_imp]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨?_, h2⟩
      cases ht : ps.getVRegTag v <;> simp [ht, VRegTag.isConc] at h1 ⊢
    · rintro ⟨h1, h2⟩
      exact ⟨by simp [h1, VRegTag.isConc], h2⟩

private theorem allGprsLo32Conc_iff (ps : Arm64PartialFastState) :
    ∀ rs : List Arm64.Reg,
      allGprsLo32Conc ps rs = true ↔ ∀ r ∈ rs, regTagLowBytesConc (ps.getGprTag r) 4 = true
  | [] => by simp [allGprsLo32Conc]
  | r :: rest => by
    simp [allGprsLo32Conc, allGprsLo32Conc_iff]

private theorem allVregsLo64Conc_iff (ps : Arm64PartialFastState) :
    ∀ vs : List (BitVec 5),
      allVregsLo64Conc ps vs = true ↔ ∀ v ∈ vs, vregTagLowBytesConc (ps.getVRegTag v) 8 = true
  | [] => by simp [allVregsLo64Conc]
  | v :: rest => by
    simp [allVregsLo64Conc, allVregsLo64Conc_iff]

private theorem allVregsLo32Conc_iff (ps : Arm64PartialFastState) :
    ∀ vs : List (BitVec 5),
      allVregsLo32Conc ps vs = true ↔ ∀ v ∈ vs, vregTagLowBytesConc (ps.getVRegTag v) 4 = true
  | [] => by simp [allVregsLo32Conc]
  | v :: rest => by
    simp [allVregsLo32Conc, allVregsLo32Conc_iff]

/-! ### 2.1 Byte-Granular SIMD & Scalar FP Move Partial Evaluators -/

/-- Fallback option combinator avoiding inline `match` inside `@[expose] def`. -/
@[expose, inline] def optOrElse {α : Type} : Option α → (Unit → Option α) → Option α
  | some a, _ => some a
  | none, f => f ()

/-- Byte-granular partial evaluator for all 6 `simdInsDup` variants (`DUP` general, `DUP` element,
    `INS` general, `INS` element, `UMOV`, and `SMOV`), propagating per-byte `ByteTag`s across GPRs
    and vector lanes without requiring full-vector `.conc`. Returns `none` on undefined encodings or
    when `SMOV`'s selected source lane contains a non-concrete byte. -/
@[expose] def evalSimdInsDupFallback (ps : Arm64PartialFastState) (q op : Bool)
    (imm5 : BitVec 5) (imm4 : BitVec 4) (rn rd : BitVec 5) : Option Arm64PartialFastState :=
  if (imm5.extractLsb' 0 4) == 0#4 then none
  else
    let msz : AsmCore.MemWidth :=
      if (imm5.extractLsb' 0 1) == 1#1 then .B8
      else if (imm5.extractLsb' 0 2) == 2#2 then .H16
      else if (imm5.extractLsb' 0 3) == 4#3 then .W32
      else .X64
    let eb : Nat := msz.bytes
    let esize : Nat := eb * 8
    let dstIdx : Nat :=
      if eb == 1 then imm5.toNat >>> 1
      else if eb == 2 then imm5.toNat >>> 2
      else if eb == 4 then imm5.toNat >>> 3
      else imm5.toNat >>> 4
    let totalB : Nat := if q then 16 else 8
    if !op && imm4 == 0b0001#4 && !(eb == 8 && !q) then
      -- DUP Vd.<T>, Wn/Xn (general)
      let srcReg := Arm64.Reg.fromZRBits rn
      let res := AsmCore.replicateSimdElem q msz (ps.fs.readReg64 srcReg)
      let srcBs := (ps.getGprTag srcReg).toByteTag8
      let vtag := vregTagOfFn fun i => if i < totalB then srcBs.get (i % eb) else .conc
      forceBv128 res fun res => some (ps.setVReg rd res vtag).advancePc
    else if !op && imm4 == 0b0000#4 && !(eb == 8 && !q) then
      -- DUP Vd.<T>, Vn.<Ts>[index] (element)
      let elem := (AsmCore.getSimdLane (ps.fs.readVReg rn) esize dstIdx).truncate 64
      let res := AsmCore.replicateSimdElem q msz elem
      let srcTag := ps.getVRegTag rn
      let baseOff := dstIdx * eb
      let vtag := vregTagOfFn fun i =>
        if i < totalB then srcTag.getByte (baseOff + i % eb) else .conc
      forceBv128 res fun res => some (ps.setVReg rd res vtag).advancePc
    else if q && !op && imm4 == 0b0011#4 then
      -- INS Vd.<Ts>[index], Wn/Xn (general)
      let srcReg := Arm64.Reg.fromZRBits rn
      let mask : BitVec 128 := (1#128 <<< esize) - 1#128
      let elem := ((ps.fs.readReg64 srcReg).zeroExtend 128) &&& mask
      let old := ps.fs.readVReg rd
      let res := (old &&& ~~~(mask <<< (dstIdx * esize))) ||| (elem <<< (dstIdx * esize))
      let srcBs := (ps.getGprTag srcReg).toByteTag8
      let dstTag := ps.getVRegTag rd
      let baseOff := dstIdx * eb
      let vtag := vregTagOfFn fun i =>
        if baseOff ≤ i && i < baseOff + eb then srcBs.get (i - baseOff) else dstTag.getByte i
      forceBv128 res fun res => some (ps.setVReg rd res vtag).advancePc
    else if !op && imm4 == 0b0111#4 && ((q && eb == 8) || (!q && eb < 8)) then
      -- UMOV Wd/Xd, Vn.<Ts>[index]
      let elem := (AsmCore.getSimdLane (ps.fs.readVReg rn) esize dstIdx).truncate 64
      let srcTag := ps.getVRegTag rn
      let baseOff := dstIdx * eb
      let rtag := fallbackRegTagOfFn fun i =>
        if i < eb then srcTag.getByte (baseOff + i) else .conc
      forceBv64 elem fun elem =>
        some (ps.setReg64 (Arm64.Reg.fromZRBits rd) elem rtag).advancePc
    else if !op && imm4 == 0b0101#4 && ((q && eb < 8) || (!q && eb < 4)) then
      -- SMOV Wd/Xd, Vn.<Ts>[index] (only the selected source lane must be concrete)
      let srcTag := ps.getVRegTag rn
      let baseOff := dstIdx * eb
      if !vregTagRangeConc srcTag baseOff eb then none
      else
        let elem := (AsmCore.getSimdLane (ps.fs.readVReg rn) esize dstIdx).truncate 64
        let signExt :=
          if elem.getLsbD (esize - 1) then elem ||| ~~~((1#64 <<< esize) - 1#64) else elem
        let res := if q then signExt else (signExt.truncate 32).zeroExtend 64
        forceBv64 res fun res =>
          some (ps.setReg64Conc (Arm64.Reg.fromZRBits rd) res).advancePc
    else if q && op then
      -- INS Vd.<Ts>[dstIdx], Vn.<Ts>[srcIdx] (element)
      let srcIdx : Nat :=
        if eb == 1 then imm4.toNat
        else if eb == 2 then imm4.toNat >>> 1
        else if eb == 4 then imm4.toNat >>> 2
        else imm4.toNat >>> 3
      let mask : BitVec 128 := (1#128 <<< esize) - 1#128
      let elem := AsmCore.getSimdLane (ps.fs.readVReg rn) esize srcIdx
      let old := ps.fs.readVReg rd
      let res := (old &&& ~~~(mask <<< (dstIdx * esize))) ||| (elem <<< (dstIdx * esize))
      let srcTag := ps.getVRegTag rn
      let dstTag := ps.getVRegTag rd
      let dstOff := dstIdx * eb
      let srcOff := srcIdx * eb
      let vtag := vregTagOfFn fun i =>
        if dstOff ≤ i && i < dstOff + eb then srcTag.getByte (srcOff + (i - dstOff))
        else dstTag.getByte i
      forceBv128 res fun res => some (ps.setVReg rd res vtag).advancePc
    else none

/-- Byte-granular partial evaluator for `simdExt` (`EXT Vd.<8B|16B>, Vn, Vm, #index`), shifting
    per-byte `ByteTag`s across `rn` and `rm` into `rd` without requiring concrete operands. -/
@[expose] def evalSimdExtFallback (ps : Arm64PartialFastState) (q : Bool) (rm : BitVec 5)
    (imm4 : BitVec 4) (rn rd : BitVec 5) : Option Arm64PartialFastState :=
  if !q && imm4.getLsbD 3 then none
  else
    let vn := ps.fs.readVReg rn
    let vm := ps.fs.readVReg rm
    let idx := imm4.toNat
    let tn := ps.getVRegTag rn
    let tm := ps.getVRegTag rm
    if q then
      let res128 : BitVec 128 := ((vm ++ vn) >>> (idx * 8)).truncate 128
      let vtag := vregTagOfFn fun i =>
        let src := i + idx
        if src < 16 then tn.getByte src else tm.getByte (src - 16)
      forceBv128 res128 fun res => some (ps.setVReg rd res vtag).advancePc
    else
      let res64 : BitVec 64 := (((vm.truncate 64) ++ (vn.truncate 64)) >>> (idx * 8)).truncate 64
      let vtag := vregTagOfFn fun i =>
        if i < 8 then
          let src := i + idx
          if src < 8 then tn.getByte src else tm.getByte (src - 8)
        else .conc
      forceBv128 (res64.zeroExtend 128) fun res => some (ps.setVReg rd res vtag).advancePc

/-- Partial evaluator for register-move (`ORR Vd, Vn, Vn`) and self-zeroing (`EOR`/`BIC Vd, Vn, Vn`)
    idioms in `simdThreeSame`, preserving arbitrary `VRegTag`s on moves and producing concrete
    `0#128` on self-zeroing even when `Vn` is `.unknown`, `.hiUnknown`, or `.bytes`. -/
@[expose] def evalSimdThreeSameFallback (ps : Arm64PartialFastState) (q u : Bool)
    (size : BitVec 2) (rm opcode rn rd : BitVec 5) : Option Arm64PartialFastState :=
  if opcode == 0b00011#5 && !u && size == 0b10#2 && rn == rm then
    let vn := ps.fs.readVReg rn
    let res := if q then vn else (vn.truncate 64).zeroExtend 128
    let vtag := if q then ps.getVRegTag rn
      else VRegTag.ofByteTag8s (ps.getVRegTag rn).lo8 ByteTag8.conc
    forceBv128 res fun res => some (ps.setVReg rd res vtag).advancePc
  else if opcode == 0b00011#5 && rn == rm &&
      ((u && size == 0b00#2) || (!u && size == 0b01#2)) then
    some (ps.setVReg rd 0#128 .conc).advancePc
  else none

/-- Byte-granular partial evaluator for scalar `DUP <V><d>, <Vn>.<T>[index]` (`simdDupScalar`). -/
@[expose] def evalSimdDupScalarFallback (ps : Arm64PartialFastState) (imm5 : BitVec 5)
    (rn rd : BitVec 5) : Option Arm64PartialFastState :=
  if imm5.extractLsb' 0 4 == 0#4 then none
  else
    let eb : Nat :=
      if imm5.getLsbD 0 then 1
      else if imm5.getLsbD 1 then 2
      else if imm5.getLsbD 2 then 4
      else 8
    let idx : Nat :=
      if imm5.getLsbD 0 then imm5.toNat >>> 1
      else if imm5.getLsbD 1 then imm5.toNat >>> 2
      else if imm5.getLsbD 2 then imm5.toNat >>> 3
      else imm5.toNat >>> 4
    let baseOff := idx * eb
    let res := AsmCore.evalSimdDupScalar imm5 (ps.fs.readVReg rn)
    let tn := ps.getVRegTag rn
    let vtag := vregTagOfFn fun i => if i < eb then tn.getByte (baseOff + i) else .conc
    forceBv128 res fun res => some (ps.setVReg rd res vtag).advancePc

/-- Byte-granular partial evaluator for scalar FP register moves (`FMOV Sd, Sn` and `FMOV Dd, Dn`). -/
@[expose] def evalFpDataProc1MovFallback (ps : Arm64PartialFastState) (ftype : BitVec 2)
    (opcode : BitVec 6) (rn rd : BitVec 5) : Option Arm64PartialFastState :=
  if opcode == 0b000000#6 then
    if ftype == 0b00#2 then
      let res := (ps.fs.readVReg32 rn).zeroExtend 128
      let tn := ps.getVRegTag rn
      let vtag := vregTagOfFn fun i => if i < 4 then tn.getByte i else .conc
      forceBv128 res fun res => some (ps.setVReg rd res vtag).advancePc
    else if ftype == 0b01#2 then
      let res := (ps.fs.readVReg64 rn).zeroExtend 128
      let vtag := VRegTag.ofByteTag8s (ps.getVRegTag rn).lo8 ByteTag8.conc
      forceBv128 res fun res => some (ps.setVReg rd res vtag).advancePc
    else none
  else none

/-- Fast byte-granular dispatcher run ahead of `evalPureFallbackWithFootprint` for SIMD/FP
    instructions that propagate per-byte provenance or self-zero without full concreteness. -/
@[expose] def evalSimdBytePartial (ps : Arm64PartialFastState) :
    Arm64.Instr → Option Arm64PartialFastState
  | .simdInsDup q op imm5 imm4 rn rd => evalSimdInsDupFallback ps q op imm5 imm4 rn rd
  | .simdExt q rm imm4 rn rd => evalSimdExtFallback ps q rm imm4 rn rd
  | .simdThreeSame q u size rm opcode rn rd =>
    evalSimdThreeSameFallback ps q u size rm opcode rn rd
  | .simdDupScalar imm5 rn rd => evalSimdDupScalarFallback ps imm5 rn rd
  | .fpDataProc1 ftype opcode rn rd => evalFpDataProc1MovFallback ps ftype opcode rn rd
  | _ => none

/-! ### 2.2 Bit- and Byte-Level Lemmas & Soundness of `evalSimdBytePartial` -/

private theorem bv_append_rep_getLsbD_fb {w1 w2 d : Nat} {a : BitVec w1} {b : BitVec w2}
    {val : BitVec 64} (hd : d ∣ w2)
    (ha : ∀ k, k < w1 → a.getLsbD k = val.getLsbD (k % d))
    (hb : ∀ k, k < w2 → b.getLsbD k = val.getLsbD (k % d))
    (k : Nat) (hk : k < w1 + w2) :
    (a ++ b).getLsbD k = val.getLsbD (k % d) := by
  rw [BitVec.getLsbD_append]
  by_cases hlt : k < w2
  · simp only [hlt, ↓reduceIte]; exact hb k hlt
  · simp only [hlt, ↓reduceIte]
    rw [ha (k - w2) (by omega)]
    rcases hd with ⟨m, rfl⟩
    have hmod : k % d = (k - d * m) % d := by
      have hstep : ((k - d * m) + d * m) % d = (k - d * m) % d := Nat.add_mul_mod_self_left _ _ _
      rwa [show (k - d * m) + d * m = k by omega] at hstep
    rw [hmod]

private theorem bv_trunc_rep_getLsbD_fb {d : Nat} (val : BitVec 64) (k : Nat) (hk : k < d) :
    (val.truncate d).getLsbD k = val.getLsbD (k % d) := by
  simp only [BitVec.truncate, BitVec.getLsbD_setWidth, hk, decide_true, Bool.true_and,
    Nat.mod_eq_of_lt hk]

private theorem replicateSimdElem_getLsbD_fb (q : Bool) (msz : AsmCore.MemWidth) (val : BitVec 64)
    (i : Nat) (hi : i < 128) :
    (AsmCore.replicateSimdElem q msz val).getLsbD i =
      (decide (i < (if q then 128 else 64)) && val.getLsbD (i % (msz.bytes * 8))) := by
  have hv64 : ∀ (v : BitVec 64) (d : Nat),
      (d ∣ 64) → (∀ k, k < 64 → v.getLsbD k = val.getLsbD (k % d)) →
      (if q then v ++ v else v.zeroExtend 128).getLsbD i =
        (decide (i < (if q then 128 else 64)) && val.getLsbD (i % d)) := by
    intro v d hd hv
    cases q
    · simp only [Bool.false_eq_true, ↓reduceIte, BitVec.zeroExtend, BitVec.getLsbD_setWidth]
      by_cases h64 : i < 64
      · simp only [h64, decide_true, Bool.true_and, hi]; exact hv i h64
      · simp only [h64, decide_false, Bool.false_and]
        rw [BitVec.getLsbD_of_ge v i (by omega), Bool.and_false]
    · simp only [↓reduceIte, hi, decide_true, Bool.true_and]
      exact bv_append_rep_getLsbD_fb hd hv hv i hi
  cases msz with
  | B8 =>
    unfold AsmCore.replicateSimdElem
    apply hv64 _ 8 (by decide)
    intro k hk
    have hb := bv_trunc_rep_getLsbD_fb (d := 8) val
    have h2 := bv_append_rep_getLsbD_fb (d := 8) (by decide) hb hb
    have h3 := bv_append_rep_getLsbD_fb (d := 8) (by decide) h2 hb
    have h4 := bv_append_rep_getLsbD_fb (d := 8) (by decide) h3 hb
    have h5 := bv_append_rep_getLsbD_fb (d := 8) (by decide) h4 hb
    have h6 := bv_append_rep_getLsbD_fb (d := 8) (by decide) h5 hb
    have h7 := bv_append_rep_getLsbD_fb (d := 8) (by decide) h6 hb
    exact bv_append_rep_getLsbD_fb (d := 8) (by decide) h7 hb k hk
  | H16 =>
    unfold AsmCore.replicateSimdElem
    apply hv64 _ 16 (by decide)
    intro k hk
    have hh := bv_trunc_rep_getLsbD_fb (d := 16) val
    have h2 := bv_append_rep_getLsbD_fb (d := 16) (by decide) hh hh
    have h3 := bv_append_rep_getLsbD_fb (d := 16) (by decide) h2 hh
    exact bv_append_rep_getLsbD_fb (d := 16) (by decide) h3 hh k hk
  | W32 =>
    unfold AsmCore.replicateSimdElem
    apply hv64 _ 32 (by decide)
    intro k hk
    have hw := bv_trunc_rep_getLsbD_fb (d := 32) val
    exact bv_append_rep_getLsbD_fb (d := 32) (by decide) hw hw k hk
  | X64 =>
    unfold AsmCore.replicateSimdElem
    apply hv64 _ 64 (by decide)
    intro k hk
    rw [Nat.mod_eq_of_lt hk]

private theorem foldl_range_const_getLsbD (esize n : Nat) (val : BitVec 64)
    (hes64 : esize ≤ 64) (hbound : n * esize ≤ 128) (i : Nat) (hi : i < 128) :
    let mask : BitVec 128 := (1#128 <<< esize) - 1#128
    let elem : BitVec 128 := (val.zeroExtend 128) &&& mask
    ((List.range n).foldl
      (fun acc j => acc ||| ((elem &&& mask) <<< (j * esize))) 0#128).getLsbD i =
      (decide (i < n * esize) && val.getLsbD (i % esize)) := by
  intro mask elem
  have hbit : ∀ k, k < 128 →
      (elem &&& mask).getLsbD k = (decide (k < esize) && val.getLsbD k) := by
    intro k hk
    simp only [elem, mask, BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.getLsbD_setWidth,
      bv128_mask_getLsbD hes64 hk]
    by_cases hlt : k < esize
    · have hk64 : k < 64 := by omega
      simp [hlt, hk64, hk]
    · simp [hlt]
  induction n with
  | zero =>
    simp only [List.range_zero, List.foldl_nil, Nat.zero_mul, Nat.not_lt_zero,
      decide_false, Bool.false_and, BitVec.getLsbD_zero]
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    rw [BitVec.getLsbD_or, ih (by rw [Nat.add_mul, Nat.one_mul] at hbound; omega),
      BitVec.getLsbD_shiftLeft]
    by_cases h1 : i < m * esize
    · have hlt2 : i < (m + 1) * esize := by rw [Nat.add_mul, Nat.one_mul]; omega
      simp [h1, hlt2, hi]
    · by_cases h2 : i < (m + 1) * esize
      · have hsub_lt : i - m * esize < esize := by
          rw [Nat.add_mul, Nat.one_mul] at h2; omega
        have hmod : i % esize = i - m * esize := by
          have hstep : ((i - m * esize) + m * esize) % esize = i - m * esize := by
            rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hsub_lt]
          rwa [show (i - m * esize) + m * esize = i by omega] at hstep
        rw [hbit (i - m * esize) (by omega)]
        simp [h1, h2, hi, hsub_lt, hmod]
      · have hsub_ge : ¬(i - m * esize < esize) := by
          rw [Nat.add_mul, Nat.one_mul] at h2; omega
        rw [hbit (i - m * esize) (by omega)]
        simp [h1, h2, hi, hsub_ge]

private theorem mapSimdLanes_const_eq_replicate (q : Bool) (msz : AsmCore.MemWidth)
    (val : BitVec 64) (hq : !(msz == .X64 && !q) = true) :
    let esize := msz.bytes * 8
    let mask : BitVec 128 := (1#128 <<< esize) - 1#128
    AsmCore.mapSimdLanes q esize 0#128 (fun _ => (val.zeroExtend 128) &&& mask) =
      AsmCore.replicateSimdElem q msz val := by
  have hcheck : ∀ (esize n : Nat),
      esize ≤ 64 → n * esize = (if q then 128 else 64) → esize = msz.bytes * 8 →
      AsmCore.mapSimdLanes q esize 0#128
        (fun _ => (val.zeroExtend 128) &&& ((1#128 <<< esize) - 1#128)) =
        (List.range n).foldl
          (fun acc j => acc ||| ((((val.zeroExtend 128) &&& ((1#128 <<< esize) - 1#128)) &&&
            ((1#128 <<< esize) - 1#128)) <<< (j * esize))) 0#128 →
      AsmCore.mapSimdLanes q esize 0#128
        (fun _ => (val.zeroExtend 128) &&& ((1#128 <<< esize) - 1#128)) =
        AsmCore.replicateSimdElem q msz val := by
    intro esize n hes64 hmul heq hfold
    have hbound : n * esize ≤ 128 := by rw [hmul]; cases q <;> decide
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [hfold, foldl_range_const_getLsbD esize n val hes64 hbound i hi,
      replicateSimdElem_getLsbD_fb q msz val i hi, hmul, heq]
  cases q <;> cases msz
  · exact hcheck 8 8 (by decide) rfl rfl (by
      dsimp only [AsmCore.mapSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl)
  · exact hcheck 16 4 (by decide) rfl rfl (by
      dsimp only [AsmCore.mapSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl)
  · exact hcheck 32 2 (by decide) rfl rfl (by
      dsimp only [AsmCore.mapSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl)
  · cases hq
  · exact hcheck 8 16 (by decide) rfl rfl (by
      dsimp only [AsmCore.mapSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl)
  · exact hcheck 16 8 (by decide) rfl rfl (by
      dsimp only [AsmCore.mapSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl)
  · exact hcheck 32 4 (by decide) rfl rfl (by
      dsimp only [AsmCore.mapSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl)
  · exact hcheck 64 2 (by decide) rfl rfl (by
      dsimp only [AsmCore.mapSimdLanes]; simp only [Std.Legacy.Range.forIn_eq_forIn_range']; rfl)

private theorem getSimdLane_eq_trunc64_and_mask (v : BitVec 128) (esize idx : Nat)
    (hes64 : esize ≤ 64) :
    (((AsmCore.getSimdLane v esize idx).truncate 64).zeroExtend 128) &&&
      ((1#128 <<< esize) - 1#128) = AsmCore.getSimdLane v esize idx := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [AsmCore.getSimdLane, BitVec.getLsbD_and, BitVec.zeroExtend, BitVec.truncate,
    BitVec.getLsbD_setWidth, bv128_mask_getLsbD hes64 hi]
  by_cases hlt : i < esize
  · have hi64 : i < 64 := by omega
    simp [hlt, hi64, hi]
  · simp [hlt]

private theorem extractByte_replicateSimdElem (q : Bool) (msz : AsmCore.MemWidth)
    (val : BitVec 64) {j : Nat} (hj : j < 16) :
    (AsmCore.replicateSimdElem q msz val).extractLsb' (8 * j) 8 =
      if j < (if q then 16 else 8) then val.extractLsb' (8 * (j % msz.bytes)) 8 else 0#8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
  rw [replicateSimdElem_getLsbD_fb q msz val (8 * j + b) (by omega)]
  by_cases hjt : j < (if q then 16 else 8)
  · simp only [hjt, ↓reduceIte, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
    have hlt_bits : 8 * j + b < (if q then 128 else 64) := by
      cases q <;> (simp only [↓reduceIte, Bool.false_eq_true] at hjt ⊢; omega)
    simp only [hlt_bits, decide_true, Bool.true_and]
    have hmod : (8 * j + b) % (msz.bytes * 8) = 8 * (j % msz.bytes) + b := by
      cases msz <;> (dsimp only [AsmCore.MemWidth.bytes]; omega)
    rw [hmod]
  · simp only [hjt, ↓reduceIte, BitVec.getLsbD_zero]
    have hge_bits : ¬(8 * j + b < (if q then 128 else 64)) := by
      cases q <;> (simp only [↓reduceIte, Bool.false_eq_true] at hjt ⊢; omega)
    simp [hge_bits]

private theorem extractByte_getSimdLane_trunc64 (v : BitVec 128) (eb idx : Nat)
    (heb : eb ≤ 8) (_hidx : idx * eb + eb ≤ 16) {j : Nat} (hj : j < 8) :
    ((AsmCore.getSimdLane v (eb * 8) idx).truncate 64).extractLsb' (8 * j) 8 =
      if j < eb then v.extractLsb' (8 * (idx * eb + j)) 8 else 0#8 := by
  have hmul : idx * (eb * 8) = 8 * (idx * eb) := by rw [← Nat.mul_assoc, Nat.mul_comm _ 8]
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
    BitVec.truncate, BitVec.getLsbD_setWidth, show 8 * j + b < 64 by omega,
    AsmCore.getSimdLane, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
    bv128_mask_getLsbD (by omega : eb * 8 ≤ 64) (by omega : 8 * j + b < 128)]
  by_cases hje : j < eb
  · simp only [hje, ↓reduceIte, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
      show 8 * j + b < eb * 8 by omega, Bool.and_true]
    rw [show idx * (eb * 8) + (8 * j + b) = 8 * (idx * eb + j) + b by omega]
  · simp only [hje, ↓reduceIte, BitVec.getLsbD_zero,
      show ¬(8 * j + b < eb * 8) by omega, decide_false, Bool.and_false]

private theorem extractByte_getSimdLane128 (v : BitVec 128) (eb idx : Nat)
    (heb : eb ≤ 8) (_hidx : idx * eb + eb ≤ 16) {j : Nat} (hj : j < 16) :
    (AsmCore.getSimdLane v (eb * 8) idx).extractLsb' (8 * j) 8 =
      if j < eb then v.extractLsb' (8 * (idx * eb + j)) 8 else 0#8 := by
  have hmul : idx * (eb * 8) = 8 * (idx * eb) := by rw [← Nat.mul_assoc, Nat.mul_comm _ 8]
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
    AsmCore.getSimdLane, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
    bv128_mask_getLsbD (by omega : eb * 8 ≤ 64) (by omega : 8 * j + b < 128)]
  by_cases hje : j < eb
  · simp only [hje, ↓reduceIte, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
      show 8 * j + b < eb * 8 by omega, Bool.and_true]
    rw [show idx * (eb * 8) + (8 * j + b) = 8 * (idx * eb + j) + b by omega]
  · simp only [hje, ↓reduceIte, BitVec.getLsbD_zero,
      show ¬(8 * j + b < eb * 8) by omega, decide_false, Bool.and_false]

private theorem extractByte_insLane (old elem : BitVec 128) (eb dstIdx : Nat)
    (heb : eb ≤ 8) (_hbound : dstIdx * eb + eb ≤ 16) {j : Nat} (hj : j < 16) :
    let esize := eb * 8
    let mask : BitVec 128 := (1#128 <<< esize) - 1#128
    (((old &&& ~~~(mask <<< (dstIdx * esize))) |||
        ((elem &&& mask) <<< (dstIdx * esize))).extractLsb' (8 * j) 8) =
      if dstIdx * eb ≤ j ∧ j < dstIdx * eb + eb then
        elem.extractLsb' (8 * (j - dstIdx * eb)) 8
      else old.extractLsb' (8 * j) 8 := by
  intro esize mask
  have hes64 : esize ≤ 64 := by dsimp only [esize]; omega
  have hmul : dstIdx * esize = 8 * (dstIdx * eb) := by
    dsimp only [esize]; rw [← Nat.mul_assoc, Nat.mul_comm _ 8]
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
    BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    show 8 * j + b < 128 by omega]
  by_cases hwin : dstIdx * eb ≤ j ∧ j < dstIdx * eb + eb
  · obtain ⟨hlo, hhi⟩ := hwin
    have hge : ¬(8 * j + b < dstIdx * esize) := by dsimp only [esize] at hmul ⊢; omega
    have hsub_lt : 8 * j + b - dstIdx * esize < esize := by dsimp only [esize] at hmul ⊢; omega
    have hsub_128 : 8 * j + b - dstIdx * esize < 128 := by omega
    simp only [hlo, hhi, and_self, ↓reduceIte, BitVec.getLsbD_extractLsb', hb, decide_true,
      Bool.true_and, hge, decide_false, Bool.not_false, mask, bv128_mask_getLsbD hes64 hsub_128,
      hsub_lt, Bool.not_true, Bool.and_false, Bool.false_or, Bool.and_true]
    rw [show 8 * j + b - dstIdx * esize = 8 * (j - dstIdx * eb) + b by omega]
  · simp only [hwin, ↓reduceIte]
    by_cases hge : 8 * j + b < dstIdx * esize
    · simp [hge, hb]
    · have hsub_ge : ¬(8 * j + b - dstIdx * esize < esize) := by
        dsimp only [esize] at hge hmul ⊢; omega
      have hsub_128 : 8 * j + b - dstIdx * esize < 128 := by omega
      simp [hge, hb, mask, bv128_mask_getLsbD hes64 hsub_128, hsub_ge]

private theorem extractByte_ext128 (vn vm : BitVec 128) (idx : Nat) (_hidx : idx < 16)
    {j : Nat} (hj : j < 16) :
    (((vm ++ vn) >>> (idx * 8)).truncate 128).extractLsb' (8 * j) 8 =
      if j + idx < 16 then vn.extractLsb' (8 * (j + idx)) 8
      else vm.extractLsb' (8 * (j + idx - 16)) 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
    BitVec.truncate, BitVec.getLsbD_setWidth, show 8 * j + b < 128 by omega,
    BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append]
  by_cases hlt : j + idx < 16
  · have hbits : idx * 8 + (8 * j + b) < 128 := by omega
    simp only [hlt, hbits, ↓reduceIte, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
    rw [show idx * 8 + (8 * j + b) = 8 * (j + idx) + b by omega]
  · have hbits : ¬(idx * 8 + (8 * j + b) < 128) := by omega
    simp only [hlt, hbits, ↓reduceIte, BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and]
    rw [show idx * 8 + (8 * j + b) - 128 = 8 * (j + idx - 16) + b by omega]

private theorem extractByte_ext64 (vn vm : BitVec 128) (idx : Nat) (hidx : idx < 8)
    {j : Nat} (hj : j < 16) :
    ((((((vm.truncate 64) ++ (vn.truncate 64)) >>> (idx * 8)).truncate 64).zeroExtend 128).extractLsb'
      (8 * j) 8) =
      if j < 8 then
        if j + idx < 8 then vn.extractLsb' (8 * (j + idx)) 8
        else vm.extractLsb' (8 * (j + idx - 8)) 8
      else 0#8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
    BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, show 8 * j + b < 128 by omega]
  by_cases hj8 : j < 8
  · simp only [hj8, ↓reduceIte, show 8 * j + b < 64 by omega, decide_true, Bool.true_and,
      BitVec.getLsbD_ushiftRight, BitVec.getLsbD_append]
    by_cases hlt : j + idx < 8
    · have hbits : idx * 8 + (8 * j + b) < 64 := by omega
      simp only [hlt, hbits, ↓reduceIte, BitVec.getLsbD_setWidth, decide_true, Bool.true_and,
        BitVec.getLsbD_extractLsb', hb]
      rw [show idx * 8 + (8 * j + b) = 8 * (j + idx) + b by omega]
    · have hbits : ¬(idx * 8 + (8 * j + b) < 64) := by omega
      have hsub : idx * 8 + (8 * j + b) - 64 < 64 := by omega
      simp only [hlt, hbits, hsub, ↓reduceIte, BitVec.getLsbD_setWidth, decide_true, Bool.true_and,
        BitVec.getLsbD_extractLsb', hb]
      rw [show idx * 8 + (8 * j + b) - 64 = 8 * (j + idx - 8) + b by omega]
  · simp only [hj8, ↓reduceIte, show ¬(8 * j + b < 64) by omega, decide_false, Bool.false_and,
      BitVec.getLsbD_zero]

private theorem smov_lane_eq_of_rangeConc {ρ : Nat → BitVec 64} {c a : BitVec 128}
    {t : VRegTag} (hag : t.agrees ρ c a) {eb dstIdx : Nat}
    (heb : eb ≤ 8) (hbound : dstIdx * eb + eb ≤ 16)
    (hc : vregTagRangeConc t (dstIdx * eb) eb = true) :
    AsmCore.getSimdLane a (eb * 8) dstIdx = AsmCore.getSimdLane c (eb * 8) dstIdx := by
  have hb := (VRegTag.agrees_iff_bytes ρ c a t).mp hag
  have hmul : dstIdx * (eb * 8) = 8 * (dstIdx * eb) := by rw [← Nat.mul_assoc, Nat.mul_comm _ 8]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [AsmCore.getSimdLane, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight,
    bv128_mask_getLsbD (by omega : eb * 8 ≤ 64) hi]
  by_cases hlt : i < eb * 8
  · simp only [hlt, decide_true, Bool.and_true]
    have hbyte := hb (dstIdx * eb + i / 8) (by omega)
    rw [vregTagRangeConc_getByte hc (by omega) (by omega)] at hbyte
    simp only [ByteTag.agrees] at hbyte
    have hbit := congrArg (fun x => x.getLsbD (i % 8)) hbyte
    simp only [BitVec.getLsbD_extractLsb', show i % 8 < 8 by omega, decide_true, Bool.true_and]
      at hbit
    have hidx_eq : 8 * (dstIdx * eb + i / 8) + i % 8 = dstIdx * (eb * 8) + i := by omega
    rw [hidx_eq] at hbit
    exact hbit
  · simp [hlt]

private theorem writeReg_fromZRBits_eq_writeReg64 (s : Arm64.State) (q : Bool) (rd : BitVec 5)
    (v : BitVec 64) :
    s.writeReg (if q then .W64 else .W32) (Arm64.Reg.fromZRBits rd) v =
      s.writeReg64 (Arm64.Reg.fromZRBits rd) (if q then v else (v.truncate 32).zeroExtend 64) := by
  cases q <;> rfl

private theorem evalSimdInsDupFallback_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    {q op : Bool} {imm5 : BitVec 5} {imm4 : BitVec 4} {rn rd : BitVec 5}
    (hag : ps.Agrees ρ s)
    (hstep : evalSimdInsDupFallback ps q op imm5 imm4 rn rd = some ps') :
    ps'.Agrees ρ (Arm64.execInstPure (.simdInsDup q op imm5 imm4 rn rd) s) ∧
    (Arm64.execInstPure (.simdInsDup q op imm5 imm4 rn rd) s).mem = s.mem := by
  unfold evalSimdInsDupFallback at hstep
  by_cases h0 : (imm5.extractLsb' 0 4 == 0#4) = true
  · simp [h0] at hstep
  · have h0f : (imm5.extractLsb' 0 4 == 0#4) = false := Bool.eq_false_iff.mpr h0
    simp only [h0f, Bool.false_eq_true, ↓reduceIte] at hstep
    -- Generalize the decoded lane parameters so all 6 variant guards match `hstep` syntactically.
    obtain ⟨msz, hmsz⟩ : ∃ m : AsmCore.MemWidth,
        (if (imm5.extractLsb' 0 1) == 1#1 then .B8
         else if (imm5.extractLsb' 0 2) == 2#2 then .H16
         else if (imm5.extractLsb' 0 3) == 4#3 then .W32
         else .X64) = m := ⟨_, rfl⟩
    rw [hmsz] at hstep
    obtain ⟨eb, heb⟩ : ∃ e : Nat, msz.bytes = e := ⟨_, rfl⟩
    rw [heb] at hstep
    obtain ⟨esize, hesize⟩ : ∃ e : Nat, eb * 8 = e := ⟨_, rfl⟩
    rw [hesize] at hstep
    obtain ⟨dstIdx, hdst⟩ : ∃ d : Nat,
        (if eb == 1 then imm5.toNat >>> 1
         else if eb == 2 then imm5.toNat >>> 2
         else if eb == 4 then imm5.toNat >>> 3
         else imm5.toNat >>> 4) = d := ⟨_, rfl⟩
    rw [hdst] at hstep
    have himm5_lt : imm5.toNat < 32 := imm5.isLt
    have himm4_lt : imm4.toNat < 16 := imm4.isLt
    have heb_cases :
        (msz = .B8 ∧ eb = 1 ∧ esize = 8 ∧ dstIdx = imm5.toNat >>> 1) ∨
        (msz = .H16 ∧ eb = 2 ∧ esize = 16 ∧ dstIdx = imm5.toNat >>> 2) ∨
        (msz = .W32 ∧ eb = 4 ∧ esize = 32 ∧ dstIdx = imm5.toNat >>> 3) ∨
        (msz = .X64 ∧ eb = 8 ∧ esize = 64 ∧ dstIdx = imm5.toNat >>> 4) := by
      cases msz with
      | B8 =>
        have h1 : eb = 1 := heb.symm
        have h2 : esize = 8 := by rw [← hesize, h1]
        have h3 : dstIdx = imm5.toNat >>> 1 := by rw [← hdst, h1]; rfl
        exact Or.inl ⟨rfl, h1, h2, h3⟩
      | H16 =>
        have h1 : eb = 2 := heb.symm
        have h2 : esize = 16 := by rw [← hesize, h1]
        have h3 : dstIdx = imm5.toNat >>> 2 := by rw [← hdst, h1]; rfl
        exact Or.inr (Or.inl ⟨rfl, h1, h2, h3⟩)
      | W32 =>
        have h1 : eb = 4 := heb.symm
        have h2 : esize = 32 := by rw [← hesize, h1]
        have h3 : dstIdx = imm5.toNat >>> 3 := by rw [← hdst, h1]; rfl
        exact Or.inr (Or.inr (Or.inl ⟨rfl, h1, h2, h3⟩))
      | X64 =>
        have h1 : eb = 8 := heb.symm
        have h2 : esize = 64 := by rw [← hesize, h1]
        have h3 : dstIdx = imm5.toNat >>> 4 := by rw [← hdst, h1]; rfl
        exact Or.inr (Or.inr (Or.inr ⟨rfl, h1, h2, h3⟩))
    have heb_le8 : eb ≤ 8 := by rcases heb_cases with ⟨_, h, _, _⟩ | ⟨_, h, _, _⟩ | ⟨_, h, _, _⟩ | ⟨_, h, _, _⟩ <;> omega
    have heb_pos : 0 < eb := by rcases heb_cases with ⟨_, h, _, _⟩ | ⟨_, h, _, _⟩ | ⟨_, h, _, _⟩ | ⟨_, h, _, _⟩ <;> omega
    have hdst_bound : dstIdx * eb + eb ≤ 16 := by
      rcases heb_cases with ⟨_, h1, _, h2⟩ | ⟨_, h1, _, h2⟩ | ⟨_, h1, _, h2⟩ | ⟨_, h1, _, h2⟩ <;>
        rw [h1, h2, Nat.shiftRight_eq_div_pow] <;> omega
    have hesize_exec :
        (if (imm5.extractLsb' 0 1) == 1#1 then 8
         else if (imm5.extractLsb' 0 2) == 2#2 then 16
         else if (imm5.extractLsb' 0 3) == 4#3 then 32
         else 64) = esize := by
      rw [← hesize, ← heb, ← hmsz]
      split
      · rfl
      · split
        · rfl
        · split <;> rfl
    have hdstIdx_exec :
        (if esize == 8 then imm5.toNat >>> 1
         else if esize == 16 then imm5.toNat >>> 2
         else if esize == 32 then imm5.toNat >>> 3
         else imm5.toNat >>> 4) = dstIdx := by
      rcases heb_cases with ⟨_, _, h2, h3⟩ | ⟨_, _, h2, h3⟩ | ⟨_, _, h2, h3⟩ | ⟨_, _, h2, h3⟩ <;>
        simp [h2, h3]
    have hexec_unfold :
        Arm64.execInstPure (.simdInsDup q op imm5 imm4 rn rd) s =
          let mask : BitVec 128 := (1#128 <<< esize) - 1#128
          if !op && imm4 == 0b0001#4 && !(esize == 64 && !q) then
            let elem := ((s.readReg64 (Arm64.Reg.fromZRBits rn)).zeroExtend 128) &&& mask
            let res := AsmCore.mapSimdLanes q esize 0#128 (fun _ => elem)
            (s.writeVReg128 rd res).advancePC
          else if !op && imm4 == 0b0000#4 && !(esize == 64 && !q) then
            let elem := AsmCore.getSimdLane (s.readVReg128 rn) esize dstIdx
            let res := AsmCore.mapSimdLanes q esize 0#128 (fun _ => elem)
            (s.writeVReg128 rd res).advancePC
          else if q && !op && imm4 == 0b0011#4 then
            let elem := ((s.readReg64 (Arm64.Reg.fromZRBits rn)).zeroExtend 128) &&& mask
            let old := s.readVReg128 rd
            let clearMask := ~~~(mask <<< (dstIdx * esize))
            let res := (old &&& clearMask) ||| (elem <<< (dstIdx * esize))
            (s.writeVReg128 rd res).advancePC
          else if !op && imm4 == 0b0111#4 && ((q && esize == 64) || (!q && esize < 64)) then
            let elem := (AsmCore.getSimdLane (s.readVReg128 rn) esize dstIdx).truncate 64
            let w : Arm64.Width := if q then .W64 else .W32
            (s.writeReg w (Arm64.Reg.fromZRBits rd) elem).advancePC
          else if !op && imm4 == 0b0101#4 && ((q && esize < 64) || (!q && esize < 32)) then
            let elem := (AsmCore.getSimdLane (s.readVReg128 rn) esize dstIdx).truncate 64
            let signExt :=
              if elem.getLsbD (esize - 1) then elem ||| ~~~((1#64 <<< esize) - 1#64) else elem
            let w : Arm64.Width := if q then .W64 else .W32
            (s.writeReg w (Arm64.Reg.fromZRBits rd) signExt).advancePC
          else if q && op then
            let srcIdx : Nat :=
              if esize == 8 then imm4.toNat
              else if esize == 16 then imm4.toNat >>> 1
              else if esize == 32 then imm4.toNat >>> 2
              else imm4.toNat >>> 3
            let elem := AsmCore.getSimdLane (s.readVReg128 rn) esize srcIdx
            let old := s.readVReg128 rd
            let clearMask := ~~~(mask <<< (dstIdx * esize))
            let res := (old &&& clearMask) ||| (elem <<< (dstIdx * esize))
            (s.writeVReg128 rd res).advancePC
          else
            { s with status := .Exception s!"unsupported AdvSIMD: simdInsDup (q={if q then 1 else 0} op={if op then 1 else 0} imm5={imm5.toNat} imm4={imm4.toNat}) — architecturally UNDEFINED" } := by
      dsimp only [Arm64.execInstPure]
      simp only [h0f, Bool.false_eq_true, ↓reduceIte, hesize_exec, hdstIdx_exec]
    have hcmp8 : (eb == 8) = (esize == 64) := by
      rcases heb_cases with ⟨_, h1, h2, _⟩ | ⟨_, h1, h2, _⟩ | ⟨_, h1, h2, _⟩ | ⟨_, h1, h2, _⟩ <;>
        simp [h1, h2]
    have hlt8 : decide (eb < 8) = decide (esize < 64) := by
      rcases heb_cases with ⟨_, h1, h2, _⟩ | ⟨_, h1, h2, _⟩ | ⟨_, h1, h2, _⟩ | ⟨_, h1, h2, _⟩ <;>
        simp [h1, h2]
    have hlt4 : decide (eb < 4) = decide (esize < 32) := by
      rcases heb_cases with ⟨_, h1, h2, _⟩ | ⟨_, h1, h2, _⟩ | ⟨_, h1, h2, _⟩ | ⟨_, h1, h2, _⟩ <;>
        simp [h1, h2]
    -- Variant 1: DUP general
    by_cases hv1 : (!op && imm4 == 0b0001#4 && !(eb == 8 && !q)) = true
    · simp only [hv1, ↓reduceIte, forceBv128_eq] at hstep
      injection hstep with hps'; subst hps'
      have hv1' : (!op && imm4 == 0b0001#4 && !(esize == 64 && !q)) = true := by
        simpa [hcmp8] using hv1
      have hqok : !(msz == .X64 && !q) = true := by
        have h' : !(eb == 8 && !q) = true := (Bool.and_eq_true _ _).mp hv1 |>.2
        rcases heb_cases with ⟨hm, _, _, _⟩ | ⟨hm, _, _, _⟩ | ⟨hm, _, _, _⟩ | ⟨hm, h1, _, _⟩
        · rw [hm]; rfl
        · rw [hm]; rfl
        · rw [hm]; rfl
        · rw [hm]; rw [h1] at h'; exact h'
      rw [hexec_unfold]
      simp only [hv1', ↓reduceIte]
      have hrep : AsmCore.mapSimdLanes q esize 0#128
          (fun _ => ((s.readReg64 (Arm64.Reg.fromZRBits rn)).zeroExtend 128) &&& ((1#128 <<< esize) - 1#128)) =
          AsmCore.replicateSimdElem q msz (s.readReg64 (Arm64.Reg.fromZRBits rn)) := by
        rw [← hesize, ← heb]
        exact mapSimdLanes_const_eq_replicate q msz (s.readReg64 (Arm64.Reg.fromZRBits rn)) hqok
      rw [hrep]
      have hrn := RegTag.agrees_toByteTag8 (hag.readReg64_agrees (Arm64.Reg.fromZRBits rn))
      have hids := Arm64PartialFastState.RegTag.idsLt_toByteTag8
        (hag.readReg64_idsLt (Arm64.Reg.fromZRBits rn))
      refine ⟨Arm64PartialFastState.advancePc_agrees
        (Arm64PartialFastState.setVReg_agrees hag rd ?_ ?_), rfl⟩
      · apply vregTagOfFn_agrees
        intro j hj
        rw [extractByte_replicateSimdElem q msz _ hj, extractByte_replicateSimdElem q msz _ hj, heb]
        by_cases hjt : j < (if q then 16 else 8)
        · simp only [hjt, ↓reduceIte]
          exact hrn (j % eb) (Nat.lt_of_lt_of_le (Nat.mod_lt j heb_pos) heb_le8)
        · simp [hjt, ByteTag.agrees]
      · apply vregTagOfFn_idsLt
        intro j hj
        by_cases hjt : j < (if q then 16 else 8)
        · simp only [hjt, ↓reduceIte]
          exact hids (j % eb) (Nat.lt_of_lt_of_le (Nat.mod_lt j heb_pos) heb_le8)
        · simp [hjt, ByteTag.idsLt]
    · have hv1f : (!op && imm4 == 0b0001#4 && !(eb == 8 && !q)) = false :=
        Bool.eq_false_iff.mpr hv1
      have hv1f' : (!op && imm4 == 0b0001#4 && !(esize == 64 && !q)) = false := by
        simpa [hcmp8] using hv1f
      simp only [hv1f, Bool.false_eq_true, ↓reduceIte] at hstep
      -- Variant 2: DUP element
      by_cases hv2 : (!op && imm4 == 0b0000#4 && !(eb == 8 && !q)) = true
      · simp only [hv2, ↓reduceIte, forceBv128_eq] at hstep
        injection hstep with hps'; subst hps'
        have hv2' : (!op && imm4 == 0b0000#4 && !(esize == 64 && !q)) = true := by
          simpa [hcmp8] using hv2
        have hqok : !(msz == .X64 && !q) = true := by
          have h' : !(eb == 8 && !q) = true := (Bool.and_eq_true _ _).mp hv2 |>.2
          rcases heb_cases with ⟨hm, _, _, _⟩ | ⟨hm, _, _, _⟩ | ⟨hm, _, _, _⟩ | ⟨hm, h1, _, _⟩
          · rw [hm]; rfl
          · rw [hm]; rfl
          · rw [hm]; rfl
          · rw [hm]; rw [h1] at h'; exact h'
        rw [hexec_unfold]
        simp only [hv1f', hv2', Bool.false_eq_true, ↓reduceIte]
        have hlane_eq : AsmCore.mapSimdLanes q esize 0#128
            (fun _ => AsmCore.getSimdLane (s.readVReg128 rn) esize dstIdx) =
            AsmCore.replicateSimdElem q msz
              ((AsmCore.getSimdLane (s.readVReg128 rn) esize dstIdx).truncate 64) := by
          rw [← hesize, ← heb, ← mapSimdLanes_const_eq_replicate q msz _ hqok]
          congr 1; funext _
          exact (getSimdLane_eq_trunc64_and_mask (s.readVReg128 rn) (msz.bytes * 8) dstIdx (by rw [heb]; omega)).symm
        rw [hlane_eq]
        have hvn := (VRegTag.agrees_iff_bytes ρ _ _ _).mp (hag.readVReg_agrees rn)
        have hids := hag.vregTagsIdsLt rn
        refine ⟨Arm64PartialFastState.advancePc_agrees
          (Arm64PartialFastState.setVReg_agrees hag rd ?_ ?_), rfl⟩
        · apply vregTagOfFn_agrees
          intro j hj
          rw [extractByte_replicateSimdElem q msz _ hj, extractByte_replicateSimdElem q msz _ hj, heb]
          by_cases hjt : j < (if q then 16 else 8)
          · simp only [hjt, ↓reduceIte]
            have hm_lt : j % eb < eb := Nat.mod_lt j heb_pos
            rw [← hesize,
                extractByte_getSimdLane_trunc64 _ eb dstIdx heb_le8 hdst_bound (by omega),
                extractByte_getSimdLane_trunc64 _ eb dstIdx heb_le8 hdst_bound (by omega)]
            simp only [hm_lt, ↓reduceIte]
            exact hvn (dstIdx * eb + j % eb) (by omega)
          · simp [hjt, ByteTag.agrees]
        · apply vregTagOfFn_idsLt
          intro j hj
          by_cases hjt : j < (if q then 16 else 8)
          · simp only [hjt, ↓reduceIte]
            have hm_lt : j % eb < eb := Nat.mod_lt j heb_pos
            exact vregTag_getByte_idsLt hids (by omega)
          · simp [hjt, ByteTag.idsLt]
      · have hv2f : (!op && imm4 == 0b0000#4 && !(eb == 8 && !q)) = false :=
          Bool.eq_false_iff.mpr hv2
        have hv2f' : (!op && imm4 == 0b0000#4 && !(esize == 64 && !q)) = false := by
          simpa [hcmp8] using hv2f
        simp only [hv2f, Bool.false_eq_true, ↓reduceIte] at hstep
        -- Variant 3: INS general
        by_cases hv3 : (q && !op && imm4 == 0b0011#4) = true
        · simp only [hv3, ↓reduceIte, forceBv128_eq] at hstep
          injection hstep with hps'; subst hps'
          rw [hexec_unfold]
          simp only [hv1f', hv2f', hv3, Bool.false_eq_true, ↓reduceIte]
          have hrn := RegTag.agrees_toByteTag8 (hag.readReg64_agrees (Arm64.Reg.fromZRBits rn))
          have hids_rn := Arm64PartialFastState.RegTag.idsLt_toByteTag8
            (hag.readReg64_idsLt (Arm64.Reg.fromZRBits rn))
          have hrd := (VRegTag.agrees_iff_bytes ρ _ _ _).mp (hag.readVReg_agrees rd)
          have hids_rd := hag.vregTagsIdsLt rd
          refine ⟨Arm64PartialFastState.advancePc_agrees
            (Arm64PartialFastState.setVReg_agrees hag rd ?_ ?_), rfl⟩
          · apply vregTagOfFn_agrees
            intro j hj
            rw [← hesize,
                extractByte_insLane (ps.fs.readVReg rd)
                  ((ps.fs.readReg64 (Arm64.Reg.fromZRBits rn)).zeroExtend 128) eb dstIdx
                  heb_le8 hdst_bound hj,
                extractByte_insLane (s.readVReg128 rd)
                  ((s.readReg64 (Arm64.Reg.fromZRBits rn)).zeroExtend 128) eb dstIdx
                  heb_le8 hdst_bound hj]
            by_cases hwin : dstIdx * eb ≤ j ∧ j < dstIdx * eb + eb
            · simp only [hwin.1, hwin.2, decide_true, Bool.and_self, and_self, ↓reduceIte]
              have hsub8 : j - dstIdx * eb < 8 := by omega
              have hze : ∀ v : BitVec 64,
                  (v.zeroExtend 128).extractLsb' (8 * (j - dstIdx * eb)) 8 =
                    v.extractLsb' (8 * (j - dstIdx * eb)) 8 := fun v => by
                apply BitVec.eq_of_getLsbD_eq; intro b hb
                simp [BitVec.zeroExtend, hb,
                  show 8 * (j - dstIdx * eb) + b < 64 by omega,
                  show 8 * (j - dstIdx * eb) + b < 128 by omega]
              rw [hze, hze]
              exact hrn (j - dstIdx * eb) hsub8
            · have hwinF : (decide (dstIdx * eb ≤ j) && decide (j < dstIdx * eb + eb)) = false := by
                simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
              simp only [hwinF, Bool.false_eq_true, hwin, ↓reduceIte]
              exact hrd j hj
          · apply vregTagOfFn_idsLt
            intro j hj
            by_cases hwin : dstIdx * eb ≤ j ∧ j < dstIdx * eb + eb
            · simp only [hwin.1, hwin.2, decide_true, Bool.and_self, ↓reduceIte]
              exact hids_rn (j - dstIdx * eb) (by omega)
            · have hwinF : (decide (dstIdx * eb ≤ j) && decide (j < dstIdx * eb + eb)) = false := by
                simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
              simp only [hwinF, Bool.false_eq_true, ↓reduceIte]
              exact vregTag_getByte_idsLt hids_rd hj
        · have hv3f : (q && !op && imm4 == 0b0011#4) = false := Bool.eq_false_iff.mpr hv3
          simp only [hv3f, Bool.false_eq_true, ↓reduceIte] at hstep
          -- Variant 4: UMOV
          by_cases hv4 : (!op && imm4 == 0b0111#4 && ((q && eb == 8) || (!q && eb < 8))) = true
          · simp only [hv4, ↓reduceIte, forceBv64_eq] at hstep
            injection hstep with hps'; subst hps'
            have hv4' : (!op && imm4 == 0b0111#4 && ((q && esize == 64) || (!q && esize < 64))) = true := by
              simpa [hcmp8, hlt8] using hv4
            rw [hexec_unfold]
            simp only [hv1f', hv2f', hv3f, hv4', Bool.false_eq_true, ↓reduceIte]
            rw [writeReg_fromZRBits_eq_writeReg64]
            have hval_eq : (if q then (AsmCore.getSimdLane (s.readVReg128 rn) esize dstIdx).truncate 64
                else (((AsmCore.getSimdLane (s.readVReg128 rn) esize dstIdx).truncate 64).truncate 32).zeroExtend 64) =
                (AsmCore.getSimdLane (s.readVReg128 rn) esize dstIdx).truncate 64 := by
              cases q with
              | true => rfl
              | false =>
                have heb_lt8 : eb < 8 := by
                  simp only [Bool.and_eq_true, Bool.false_and, Bool.false_or, decide_eq_true_eq] at hv4
                  exact hv4.2.2
                have hes32 : esize ≤ 32 := by
                  rcases heb_cases with ⟨_, h1, h2, _⟩ | ⟨_, h1, h2, _⟩ | ⟨_, h1, h2, _⟩ | ⟨_, h1, h2, _⟩ <;> omega
                apply BitVec.eq_of_getLsbD_eq; intro i hi
                simp only [BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, hi,
                  decide_true, Bool.true_and, AsmCore.getSimdLane, BitVec.getLsbD_and,
                  bv128_mask_getLsbD (by omega : esize ≤ 64) (by omega : i < 128)]
                by_cases h32 : i < 32
                · simp [h32, hi, bv128_mask_getLsbD (by omega : esize ≤ 64) (by omega : i < 128)]
                · simp [h32, show ¬(i < esize) by omega]
            rw [hval_eq]
            have hvn := (VRegTag.agrees_iff_bytes ρ _ _ _).mp (hag.readVReg_agrees rn)
            have hids := hag.vregTagsIdsLt rn
            refine ⟨Arm64PartialFastState.advancePc_agrees
              (Arm64PartialFastState.setReg64_agrees hag (Arm64.Reg.fromZRBits rd) ?_ ?_
                (fun hsp => by unfold Arm64.Reg.fromZRBits at hsp; split at hsp <;> cases hsp)), rfl⟩
            · apply fallbackRegTagOfFn_agrees
              intro j hj
              rw [← hesize,
                  extractByte_getSimdLane_trunc64 _ eb dstIdx heb_le8 hdst_bound hj,
                  extractByte_getSimdLane_trunc64 _ eb dstIdx heb_le8 hdst_bound hj]
              by_cases hje : j < eb
              · simp only [hje, ↓reduceIte]
                exact hvn (dstIdx * eb + j) (by omega)
              · simp [hje, ByteTag.agrees]
            · apply fallbackRegTagOfFn_idsLt
              intro j hj
              by_cases hje : j < eb
              · simp only [hje, ↓reduceIte]
                exact vregTag_getByte_idsLt hids (by omega)
              · simp [hje, ByteTag.idsLt]
          · have hv4f : (!op && imm4 == 0b0111#4 && ((q && eb == 8) || (!q && eb < 8))) = false :=
              Bool.eq_false_iff.mpr hv4
            have hv4f' : (!op && imm4 == 0b0111#4 && ((q && esize == 64) || (!q && esize < 64))) = false := by
              simpa [hcmp8, hlt8] using hv4f
            simp only [hv4f, Bool.false_eq_true, ↓reduceIte] at hstep
            -- Variant 5: SMOV
            by_cases hv5 : (!op && imm4 == 0b0101#4 && ((q && eb < 8) || (!q && eb < 4))) = true
            · simp only [hv5, ↓reduceIte] at hstep
              by_cases hrc : vregTagRangeConc (ps.getVRegTag rn) (dstIdx * eb) eb = true
              · simp only [hrc, Bool.not_true, Bool.false_eq_true, ↓reduceIte, forceBv64_eq] at hstep
                injection hstep with hps'; subst hps'
                have hv5' : (!op && imm4 == 0b0101#4 && ((q && esize < 64) || (!q && esize < 32))) = true := by
                  simpa [hlt8, hlt4] using hv5
                rw [hexec_unfold]
                simp only [hv1f', hv2f', hv3f, hv4f', hv5', Bool.false_eq_true, ↓reduceIte]
                rw [writeReg_fromZRBits_eq_writeReg64]
                have hlane : AsmCore.getSimdLane (s.readVReg128 rn) esize dstIdx =
                    AsmCore.getSimdLane (ps.fs.readVReg rn) esize dstIdx := by
                  rw [← hesize]
                  exact smov_lane_eq_of_rangeConc (hag.readVReg_agrees rn) heb_le8 hdst_bound hrc
                rw [hlane]
                exact ⟨Arm64PartialFastState.advancePc_agrees
                  (Arm64PartialFastState.setReg64Conc_agrees hag (Arm64.Reg.fromZRBits rd) _), rfl⟩
              · have hrcf : vregTagRangeConc (ps.getVRegTag rn) (dstIdx * eb) eb = false :=
                  Bool.eq_false_iff.mpr hrc
                simp [hrcf] at hstep
            · have hv5f : (!op && imm4 == 0b0101#4 && ((q && eb < 8) || (!q && eb < 4))) = false :=
                Bool.eq_false_iff.mpr hv5
              have hv5f' : (!op && imm4 == 0b0101#4 && ((q && esize < 64) || (!q && esize < 32))) = false := by
                simpa [hlt8, hlt4] using hv5f
              simp only [hv5f, Bool.false_eq_true, ↓reduceIte] at hstep
              -- Variant 6: INS element
              by_cases hv6 : (q && op) = true
              · simp only [hv6, ↓reduceIte, forceBv128_eq] at hstep
                obtain ⟨srcIdx, hsrc⟩ : ∃ idx : Nat,
                    (if eb == 1 then imm4.toNat
                     else if eb == 2 then imm4.toNat >>> 1
                     else if eb == 4 then imm4.toNat >>> 2
                     else imm4.toNat >>> 3) = idx := ⟨_, rfl⟩
                rw [hsrc] at hstep
                injection hstep with hps'; subst hps'
                rw [hexec_unfold]
                simp only [hv1f', hv2f', hv3f, hv4f', hv5f', hv6, Bool.false_eq_true, ↓reduceIte]
                have hsrcIdx_exec :
                    (if esize == 8 then imm4.toNat
                     else if esize == 16 then imm4.toNat >>> 1
                     else if esize == 32 then imm4.toNat >>> 2
                     else imm4.toNat >>> 3) = srcIdx := by
                  rw [← hsrc]
                  rcases heb_cases with ⟨_, h1, h2, _⟩ | ⟨_, h1, h2, _⟩ | ⟨_, h1, h2, _⟩ | ⟨_, h1, h2, _⟩ <;>
                    simp [h1, h2]
                have hsrc_bound : srcIdx * eb + eb ≤ 16 := by
                  rcases heb_cases with ⟨_, h1, _, _⟩ | ⟨_, h1, _, _⟩ | ⟨_, h1, _, _⟩ | ⟨_, h1, _, _⟩ <;>
                    (rw [← hsrc, h1]; simp [Nat.shiftRight_eq_div_pow]; omega)
                rw [hsrcIdx_exec]
                have hmask_idem : ∀ v : BitVec 128,
                    (AsmCore.getSimdLane v esize srcIdx &&& ((1#128 <<< esize) - 1#128)) =
                      AsmCore.getSimdLane v esize srcIdx := fun v => by
                  simp [AsmCore.getSimdLane, BitVec.and_assoc]
                have hvn := (VRegTag.agrees_iff_bytes ρ _ _ _).mp (hag.readVReg_agrees rn)
                have hids_rn := hag.vregTagsIdsLt rn
                have hrd := (VRegTag.agrees_iff_bytes ρ _ _ _).mp (hag.readVReg_agrees rd)
                have hids_rd := hag.vregTagsIdsLt rd
                refine ⟨Arm64PartialFastState.advancePc_agrees
                  (Arm64PartialFastState.setVReg_agrees hag rd ?_ ?_), rfl⟩
                · apply vregTagOfFn_agrees
                  intro j hj
                  rw [← hmask_idem (ps.fs.readVReg rn), ← hmask_idem (s.readVReg128 rn), ← hesize]
                  rw [extractByte_insLane (ps.fs.readVReg rd)
                        (AsmCore.getSimdLane (ps.fs.readVReg rn) (eb * 8) srcIdx) eb dstIdx
                        heb_le8 hdst_bound hj,
                      extractByte_insLane (s.readVReg128 rd)
                        (AsmCore.getSimdLane (s.readVReg128 rn) (eb * 8) srcIdx) eb dstIdx
                        heb_le8 hdst_bound hj]
                  by_cases hwin : dstIdx * eb ≤ j ∧ j < dstIdx * eb + eb
                  · simp only [hwin.1, hwin.2, decide_true, Bool.and_self, and_self, ↓reduceIte]
                    rw [extractByte_getSimdLane128 (ps.fs.readVReg rn) eb srcIdx heb_le8 hsrc_bound (by omega),
                        extractByte_getSimdLane128 (s.readVReg128 rn) eb srcIdx heb_le8 hsrc_bound (by omega)]
                    simp only [show j - dstIdx * eb < eb by omega, ↓reduceIte]
                    exact hvn (srcIdx * eb + (j - dstIdx * eb)) (by omega)
                  · have hwinF : (decide (dstIdx * eb ≤ j) && decide (j < dstIdx * eb + eb)) = false := by
                      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
                    simp only [hwinF, Bool.false_eq_true, hwin, ↓reduceIte]
                    exact hrd j hj
                · apply vregTagOfFn_idsLt
                  intro j hj
                  by_cases hwin : dstIdx * eb ≤ j ∧ j < dstIdx * eb + eb
                  · simp only [hwin.1, hwin.2, decide_true, Bool.and_self, ↓reduceIte]
                    exact vregTag_getByte_idsLt hids_rn (by omega)
                  · have hwinF : (decide (dstIdx * eb ≤ j) && decide (j < dstIdx * eb + eb)) = false := by
                      simp only [Bool.and_eq_false_iff, decide_eq_false_iff_not]; omega
                    simp only [hwinF, Bool.false_eq_true, ↓reduceIte]
                    exact vregTag_getByte_idsLt hids_rd hj
              · have hv6f : (q && op) = false := Bool.eq_false_iff.mpr hv6
                simp [hv6f] at hstep

private theorem fb_byteTag8_conc_idsLt (n : Nat) : ByteTag8.conc.idsLt n := by
  intro j hj
  match j, hj with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ => trivial

private theorem fb_vregTag_conc_idsLt (n : Nat) : VRegTag.conc.idsLt n :=
  ⟨fb_byteTag8_conc_idsLt n, fb_byteTag8_conc_idsLt n⟩

private theorem bv4_toNat_lt8 : ∀ x : BitVec 4, x.getLsbD 3 = false → x.toNat < 8 := by decide

private theorem evalSimdExtFallback_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    {q : Bool} {rm : BitVec 5} {imm4 : BitVec 4} {rn rd : BitVec 5}
    (hag : ps.Agrees ρ s)
    (hstep : evalSimdExtFallback ps q rm imm4 rn rd = some ps') :
    ps'.Agrees ρ (Arm64.execInstPure (.simdExt q rm imm4 rn rd) s) ∧
    (Arm64.execInstPure (.simdExt q rm imm4 rn rd) s).mem = s.mem := by
  unfold evalSimdExtFallback at hstep
  by_cases hbad : (!q && imm4.getLsbD 3) = true
  · simp only [hbad, ↓reduceIte] at hstep; cases hstep
  · have hbadF : (!q && imm4.getLsbD 3) = false := Bool.eq_false_iff.mpr hbad
    simp only [hbadF, Bool.false_eq_true, ↓reduceIte] at hstep
    have hvn := (VRegTag.agrees_iff_bytes ρ _ _ _).mp (hag.readVReg_agrees rn)
    have hvm := (VRegTag.agrees_iff_bytes ρ _ _ _).mp (hag.readVReg_agrees rm)
    have hids_n := hag.vregTagsIdsLt rn
    have hids_m := hag.vregTagsIdsLt rm
    have himm4_lt : imm4.toNat < 16 := imm4.isLt
    cases q with
    | true =>
      simp only [↓reduceIte, forceBv128_eq] at hstep
      injection hstep with hps'; subst hps'
      dsimp only [Arm64.execInstPure]
      simp only [hbadF, Bool.false_eq_true, ↓reduceIte]
      refine ⟨Arm64PartialFastState.advancePc_agrees
        (Arm64PartialFastState.setVReg_agrees hag rd ?_ ?_), rfl⟩
      · apply vregTagOfFn_agrees
        intro j hj
        rw [extractByte_ext128 _ _ imm4.toNat himm4_lt hj,
            extractByte_ext128 _ _ imm4.toNat himm4_lt hj]
        by_cases hlt : j + imm4.toNat < 16
        · simp only [hlt, ↓reduceIte]; exact hvn (j + imm4.toNat) hlt
        · simp only [hlt, ↓reduceIte]; exact hvm (j + imm4.toNat - 16) (by omega)
      · apply vregTagOfFn_idsLt
        intro j hj
        by_cases hlt : j + imm4.toNat < 16
        · simp only [hlt, ↓reduceIte]; exact vregTag_getByte_idsLt hids_n hlt
        · simp only [hlt, ↓reduceIte]; exact vregTag_getByte_idsLt hids_m (by omega)
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte, forceBv128_eq] at hstep
      injection hstep with hps'; subst hps'
      have hb3 : imm4.getLsbD 3 = false := by
        simpa [Bool.not_false, Bool.true_and] using hbadF
      have himm4_lt8 : imm4.toNat < 8 := bv4_toNat_lt8 imm4 hb3
      dsimp only [Arm64.execInstPure]
      simp only [hbadF, Bool.false_eq_true, ↓reduceIte]
      change (ps.setVReg rd _ _).advancePc.Agrees ρ ((s.writeVReg128 rd _).advancePC) ∧ _
      refine ⟨Arm64PartialFastState.advancePc_agrees
        (Arm64PartialFastState.setVReg_agrees hag rd ?_ ?_), rfl⟩
      · apply vregTagOfFn_agrees
        intro j hj
        rw [extractByte_ext64 _ _ imm4.toNat himm4_lt8 hj,
            extractByte_ext64 _ _ imm4.toNat himm4_lt8 hj]
        by_cases hj8 : j < 8
        · simp only [hj8, ↓reduceIte]
          by_cases hlt : j + imm4.toNat < 8
          · simp only [hlt, ↓reduceIte]; exact hvn (j + imm4.toNat) (by omega)
          · simp only [hlt, ↓reduceIte]; exact hvm (j + imm4.toNat - 8) (by omega)
        · simp [hj8, ByteTag.agrees]
      · apply vregTagOfFn_idsLt
        intro j hj
        by_cases hj8 : j < 8
        · simp only [hj8, ↓reduceIte]
          by_cases hlt : j + imm4.toNat < 8
          · simp only [hlt, ↓reduceIte]; exact vregTag_getByte_idsLt hids_n (by omega)
          · simp only [hlt, ↓reduceIte]; exact vregTag_getByte_idsLt hids_m (by omega)
        · simp [hj8, ByteTag.idsLt]

private theorem evalSimdThreeSameFallback_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    {q u : Bool} {size : BitVec 2} {rm opcode rn rd : BitVec 5}
    (hag : ps.Agrees ρ s)
    (hstep : evalSimdThreeSameFallback ps q u size rm opcode rn rd = some ps') :
    ps'.Agrees ρ (Arm64.execInstPure (.simdThreeSame q u size rm opcode rn rd) s) ∧
    (Arm64.execInstPure (.simdThreeSame q u size rm opcode rn rd) s).mem = s.mem := by
  unfold evalSimdThreeSameFallback at hstep
  by_cases hmov : (opcode == 0b00011#5 && !u && size == 0b10#2 && rn == rm) = true
  · simp only [hmov, ↓reduceIte, forceBv128_eq] at hstep
    injection hstep with hps'; subst hps'
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.not_eq_true'] at hmov
    obtain ⟨⟨⟨hopc, hu⟩, hsz⟩, hrnrm⟩ := hmov
    subst hopc hu hsz hrnrm
    dsimp only [Arm64.execInstPure]
    simp only [beq_self_eq_true, ↓reduceIte, BitVec.or_self]
    have hvn := hag.readVReg_agrees rn
    have hids := hag.vregTagsIdsLt rn
    cases q with
    | true =>
      simp only [↓reduceIte]
      exact ⟨Arm64PartialFastState.advancePc_agrees
        (Arm64PartialFastState.setVReg_agrees hag rd hvn hids), rfl⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hlo := (VRegTag.agrees_iff_halves ρ _ _ _).mp hvn |>.1
      have hze : ∀ v : BitVec 128,
          ((v.truncate 64).zeroExtend 128).extractLsb' 0 64 = v.extractLsb' 0 64 := fun v => by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp [BitVec.zeroExtend, BitVec.truncate, hi, show i < 128 by omega]
      have hhi : ∀ v : BitVec 128,
          ((v.truncate 64).zeroExtend 128).extractLsb' 64 64 = 0#64 := fun v => by
        apply BitVec.eq_of_getLsbD_eq; intro i hi
        simp [BitVec.zeroExtend, BitVec.truncate, show 64 + i < 128 by omega]
      refine ⟨Arm64PartialFastState.advancePc_agrees
        (Arm64PartialFastState.setVReg_agrees hag rd ?_ ?_), rfl⟩
      · rw [VRegTag.agrees_ofByteTag8s_iff, hze, hze, hhi, hhi]
        exact ⟨hlo, (ByteTag8.agrees_conc_iff ρ 0#64 0#64).mpr rfl⟩
      · exact Arm64PartialFastState.VRegTag.idsLt_ofByteTag8s hids.1 (fb_byteTag8_conc_idsLt _)
  · have hmovF : (opcode == 0b00011#5 && !u && size == 0b10#2 && rn == rm) = false :=
      Bool.eq_false_iff.mpr hmov
    simp only [hmovF, Bool.false_eq_true, ↓reduceIte] at hstep
    by_cases hzero : (opcode == 0b00011#5 && rn == rm &&
        ((u && size == 0b00#2) || (!u && size == 0b01#2))) = true
    · simp only [hzero, ↓reduceIte] at hstep
      injection hstep with hps'; subst hps'
      simp only [Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at hzero
      obtain ⟨⟨hopc, hrnrm⟩, hcase⟩ := hzero
      subst hopc hrnrm
      have htrunc0 : (if q then (0#128 : BitVec 128) else ((0#128 : BitVec 128).truncate 64).zeroExtend 128) = 0#128 := by
        cases q <;> rfl
      have hids : VRegTag.conc.idsLt ps.nextMmapId := fb_vregTag_conc_idsLt _
      rcases hcase with ⟨hu, hsz⟩ | ⟨hu, hsz⟩
      · subst hu hsz
        dsimp only [Arm64.execInstPure]
        simp only [beq_self_eq_true, ↓reduceIte, BitVec.xor_self, htrunc0]
        exact ⟨Arm64PartialFastState.advancePc_agrees
          (Arm64PartialFastState.setVReg_agrees hag rd (rfl : VRegTag.conc.agrees ρ 0#128 0#128) hids), rfl⟩
      · subst hu hsz
        have hbic : ∀ v : BitVec 128, v &&& ~~~v = 0#128 := fun v => by
          apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [hi]
        dsimp only [Arm64.execInstPure]
        simp only [beq_self_eq_true, ↓reduceIte, hbic, htrunc0]
        exact ⟨Arm64PartialFastState.advancePc_agrees
          (Arm64PartialFastState.setVReg_agrees hag rd (rfl : VRegTag.conc.agrees ρ 0#128 0#128) hids), rfl⟩
    · have hzeroF : (opcode == 0b00011#5 && rn == rm &&
          ((u && size == 0b00#2) || (!u && size == 0b01#2))) = false :=
        Bool.eq_false_iff.mpr hzero
      simp [hzeroF] at hstep

private theorem evalSimdDupScalarFallback_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    {imm5 rn rd : BitVec 5}
    (hag : ps.Agrees ρ s)
    (hstep : evalSimdDupScalarFallback ps imm5 rn rd = some ps') :
    ps'.Agrees ρ (Arm64.execInstPure (.simdDupScalar imm5 rn rd) s) ∧
    (Arm64.execInstPure (.simdDupScalar imm5 rn rd) s).mem = s.mem := by
  unfold evalSimdDupScalarFallback at hstep
  by_cases h0 : (imm5.extractLsb' 0 4 == 0#4) = true
  · simp only [h0, ↓reduceIte] at hstep; cases hstep
  · have h0f : (imm5.extractLsb' 0 4 == 0#4) = false := Bool.eq_false_iff.mpr h0
    simp only [h0f, Bool.false_eq_true, ↓reduceIte, forceBv128_eq] at hstep
    injection hstep with hps'; subst hps'
    dsimp only [Arm64.execInstPure]
    simp only [h0f, Bool.false_eq_true, ↓reduceIte]
    have hvn := (VRegTag.agrees_iff_bytes ρ _ _ _).mp (hag.readVReg_agrees rn)
    have hids := hag.vregTagsIdsLt rn
    have himm5_lt : imm5.toNat < 32 := imm5.isLt
    have hrun : ∀ (eb idx : Nat), eb ≤ 8 → idx * eb + eb ≤ 16 →
        (∀ v, AsmCore.evalSimdDupScalar imm5 v = AsmCore.getSimdLane v (eb * 8) idx) →
        (ps.setVReg rd (AsmCore.evalSimdDupScalar imm5 (ps.fs.readVReg rn))
          (vregTagOfFn fun i => if i < eb then (ps.getVRegTag rn).getByte (idx * eb + i) else .conc)).advancePc.Agrees ρ
          ((s.writeVReg128 rd (AsmCore.evalSimdDupScalar imm5 (s.readVReg128 rn))).advancePC) := by
      intro eb idx heb_le8 hbound heval
      refine Arm64PartialFastState.advancePc_agrees
        (Arm64PartialFastState.setVReg_agrees hag rd ?_ ?_)
      · apply vregTagOfFn_agrees
        intro j hj
        rw [heval, heval,
            extractByte_getSimdLane128 (ps.fs.readVReg rn) eb idx heb_le8 hbound hj,
            extractByte_getSimdLane128 (s.readVReg128 rn) eb idx heb_le8 hbound hj]
        by_cases hje : j < eb
        · simp only [hje, ↓reduceIte]; exact hvn (idx * eb + j) (by omega)
        · simp [hje, ByteTag.agrees]
      · apply vregTagOfFn_idsLt
        intro j hj
        by_cases hje : j < eb
        · simp only [hje, ↓reduceIte]; exact vregTag_getByte_idsLt hids (by omega)
        · simp [hje, ByteTag.idsLt]
    by_cases b0 : imm5.getLsbD 0 = true
    · simp only [b0, ↓reduceIte]
      refine ⟨hrun 1 (imm5.toNat >>> 1) (by omega)
        (by rw [Nat.shiftRight_eq_div_pow]; omega)
        (fun v => by unfold AsmCore.evalSimdDupScalar; simp only [b0, ↓reduceIte]), rfl⟩
    · have b0f : imm5.getLsbD 0 = false := Bool.eq_false_iff.mpr b0
      by_cases b1 : imm5.getLsbD 1 = true
      · simp only [b0f, b1, Bool.false_eq_true, ↓reduceIte]
        refine ⟨hrun 2 (imm5.toNat >>> 2) (by omega)
          (by rw [Nat.shiftRight_eq_div_pow]; omega)
          (fun v => by unfold AsmCore.evalSimdDupScalar; simp only [b0f, b1, Bool.false_eq_true, ↓reduceIte]), rfl⟩
      · have b1f : imm5.getLsbD 1 = false := Bool.eq_false_iff.mpr b1
        by_cases b2 : imm5.getLsbD 2 = true
        · simp only [b0f, b1f, b2, Bool.false_eq_true, ↓reduceIte]
          refine ⟨hrun 4 (imm5.toNat >>> 3) (by omega)
            (by rw [Nat.shiftRight_eq_div_pow]; omega)
            (fun v => by unfold AsmCore.evalSimdDupScalar; simp only [b0f, b1f, b2, Bool.false_eq_true, ↓reduceIte]), rfl⟩
        · have b2f : imm5.getLsbD 2 = false := Bool.eq_false_iff.mpr b2
          simp only [b0f, b1f, b2f, Bool.false_eq_true, ↓reduceIte]
          refine ⟨hrun 8 (imm5.toNat >>> 4) (by omega)
            (by rw [Nat.shiftRight_eq_div_pow]; omega)
            (fun v => by unfold AsmCore.evalSimdDupScalar; simp only [b0f, b1f, b2f, Bool.false_eq_true, ↓reduceIte]), rfl⟩

private theorem evalFpDataProc1MovFallback_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    {ftype : BitVec 2} {opcode : BitVec 6} {rn rd : BitVec 5}
    (hag : ps.Agrees ρ s)
    (hstep : evalFpDataProc1MovFallback ps ftype opcode rn rd = some ps') :
    ps'.Agrees ρ (Arm64.execInstPure (.fpDataProc1 ftype opcode rn rd) s) ∧
    (Arm64.execInstPure (.fpDataProc1 ftype opcode rn rd) s).mem = s.mem := by
  unfold evalFpDataProc1MovFallback at hstep
  by_cases hop : (opcode == 0b000000#6) = true
  · simp only [hop, ↓reduceIte] at hstep
    have hvn := hag.readVReg_agrees rn
    have hids := hag.vregTagsIdsLt rn
    by_cases hf0 : (ftype == 0b00#2) = true
    · simp only [hf0, ↓reduceIte, forceBv128_eq] at hstep
      injection hstep with hps'; subst hps'
      dsimp only [Arm64.execInstPure]
      simp only [hop, hf0, ↓reduceIte]
      have hvb := (VRegTag.agrees_iff_bytes ρ _ _ _).mp hvn
      have hext32 : ∀ (v : BitVec 128) (j : Nat), j < 16 →
          ((v.truncate 32).zeroExtend 128).extractLsb' (8 * j) 8 =
            if j < 4 then v.extractLsb' (8 * j) 8 else 0#8 := fun v j hj => by
        apply BitVec.eq_of_getLsbD_eq; intro b hb
        simp only [BitVec.getLsbD_extractLsb', hb, decide_true, Bool.true_and,
          BitVec.zeroExtend, BitVec.truncate, BitVec.getLsbD_setWidth, show 8 * j + b < 128 by omega]
        by_cases hj4 : j < 4
        · simp [hj4, show 8 * j + b < 32 by omega, hb]
        · simp [hj4, show ¬(8 * j + b < 32) by omega]
      change (ps.setVReg rd _ _).advancePc.Agrees ρ ((s.writeVReg128 rd _).advancePC) ∧ _
      refine ⟨Arm64PartialFastState.advancePc_agrees
        (Arm64PartialFastState.setVReg_agrees hag rd ?_ ?_), rfl⟩
      · apply vregTagOfFn_agrees
        intro j hj
        rw [show ps.fs.readVReg32 rn = (ps.fs.readVReg rn).truncate 32 from rfl,
            show s.readVReg32 rn = (s.readVReg128 rn).truncate 32 from rfl,
            hext32 _ j hj, hext32 _ j hj]
        by_cases hj4 : j < 4
        · simp only [hj4, ↓reduceIte]; exact hvb j hj
        · simp [hj4, ByteTag.agrees]
      · apply vregTagOfFn_idsLt
        intro j hj
        by_cases hj4 : j < 4
        · simp only [hj4, ↓reduceIte]; exact vregTag_getByte_idsLt hids hj
        · simp [hj4, ByteTag.idsLt]
    · have hf0f : (ftype == 0b00#2) = false := Bool.eq_false_iff.mpr hf0
      simp only [hf0f, Bool.false_eq_true, ↓reduceIte] at hstep
      by_cases hf1 : (ftype == 0b01#2) = true
      · simp only [hf1, ↓reduceIte, forceBv128_eq] at hstep
        injection hstep with hps'; subst hps'
        dsimp only [Arm64.execInstPure]
        simp only [hop, hf0f, hf1, Bool.false_eq_true, ↓reduceIte]
        have hlo := (VRegTag.agrees_iff_halves ρ _ _ _).mp hvn |>.1
        have hze : ∀ v : BitVec 128,
            ((v.truncate 64).zeroExtend 128).extractLsb' 0 64 = v.extractLsb' 0 64 := fun v => by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp [BitVec.zeroExtend, BitVec.truncate, hi, show i < 128 by omega]
        have hhi : ∀ v : BitVec 128,
            ((v.truncate 64).zeroExtend 128).extractLsb' 64 64 = 0#64 := fun v => by
          apply BitVec.eq_of_getLsbD_eq; intro i hi
          simp [BitVec.zeroExtend, BitVec.truncate, show 64 + i < 128 by omega]
        change (ps.setVReg rd _ _).advancePc.Agrees ρ ((s.writeVReg128 rd _).advancePC) ∧ _
        refine ⟨Arm64PartialFastState.advancePc_agrees
          (Arm64PartialFastState.setVReg_agrees hag rd ?_ ?_), rfl⟩
        · rw [VRegTag.agrees_ofByteTag8s_iff,
              show ps.fs.readVReg64 rn = (ps.fs.readVReg rn).truncate 64 from rfl,
              show s.readVReg64 rn = (s.readVReg128 rn).truncate 64 from rfl,
              hze, hze, hhi, hhi]
          exact ⟨hlo, (ByteTag8.agrees_conc_iff ρ 0#64 0#64).mpr rfl⟩
        · exact Arm64PartialFastState.VRegTag.idsLt_ofByteTag8s hids.1 (fb_byteTag8_conc_idsLt _)
      · have hf1f : (ftype == 0b01#2) = false := Bool.eq_false_iff.mpr hf1
        simp [hf1f] at hstep
  · have hopF : (opcode == 0b000000#6) = false := Bool.eq_false_iff.mpr hop
    simp [hopF] at hstep

private theorem fb_ite_opt_same {c : Prop} [Decidable c] {a b : Option Arm64PartialFastState}
    {ps ps' : Arm64PartialFastState}
    (ha : a = some ps' → ps'.fs.mem = ps.fs.mem ∧ ps'.guardedStatic = ps.guardedStatic)
    (hb : b = some ps' → ps'.fs.mem = ps.fs.mem ∧ ps'.guardedStatic = ps.guardedStatic)
    (h : (if c then a else b) = some ps') :
    ps'.fs.mem = ps.fs.mem ∧ ps'.guardedStatic = ps.guardedStatic := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte] at h; exact ha h
  · simp only [hc, ↓reduceIte] at h; exact hb h

private theorem evalSimdBytePartial_same {ps ps' : Arm64PartialFastState} {inst : Arm64.Instr}
    (hstep : evalSimdBytePartial ps inst = some ps') :
    ps'.fs.mem = ps.fs.mem ∧ ps'.guardedStatic = ps.guardedStatic := by
  cases inst with
  | simdInsDup q op imm5 imm4 rn rd =>
    change evalSimdInsDupFallback ps q op imm5 imm4 rn rd = some ps' at hstep
    unfold evalSimdInsDupFallback at hstep
    refine fb_ite_opt_same (fun h => by cases h) (fun h => ?_) hstep
    dsimp only at h
    refine fb_ite_opt_same (fun h => by rw [forceBv128_eq] at h; injection h with h'; subst h'; simp) (fun h => ?_) h
    refine fb_ite_opt_same (fun h => by rw [forceBv128_eq] at h; injection h with h'; subst h'; simp) (fun h => ?_) h
    refine fb_ite_opt_same (fun h => by rw [forceBv128_eq] at h; injection h with h'; subst h'; simp) (fun h => ?_) h
    refine fb_ite_opt_same (fun h => by rw [forceBv64_eq] at h; injection h with h'; subst h'; simp) (fun h => ?_) h
    refine fb_ite_opt_same (fun h => ?_) (fun h => ?_) h
    · exact fb_ite_opt_same (fun h => by cases h)
        (fun h => by rw [forceBv64_eq] at h; injection h with h'; subst h'; simp) h
    · exact fb_ite_opt_same
        (fun h => by rw [forceBv128_eq] at h; injection h with h'; subst h'; simp)
        (fun h => by cases h) h
  | simdExt q rm imm4 rn rd =>
    change evalSimdExtFallback ps q rm imm4 rn rd = some ps' at hstep
    unfold evalSimdExtFallback at hstep
    refine fb_ite_opt_same (fun h => by cases h) (fun h => ?_) hstep
    dsimp only at h
    exact fb_ite_opt_same
      (fun h => by rw [forceBv128_eq] at h; injection h with h'; subst h'; simp)
      (fun h => by rw [forceBv128_eq] at h; injection h with h'; subst h'; simp) h
  | simdThreeSame q u size rm opcode rn rd =>
    change evalSimdThreeSameFallback ps q u size rm opcode rn rd = some ps' at hstep
    unfold evalSimdThreeSameFallback at hstep
    refine fb_ite_opt_same
      (fun h => by dsimp only at h; rw [forceBv128_eq] at h; injection h with h'; subst h'; simp)
      (fun h => ?_) hstep
    exact fb_ite_opt_same
      (fun h => by injection h with h'; subst h'; simp)
      (fun h => by cases h) h
  | simdDupScalar imm5 rn rd =>
    change evalSimdDupScalarFallback ps imm5 rn rd = some ps' at hstep
    unfold evalSimdDupScalarFallback at hstep
    exact fb_ite_opt_same (fun h => by cases h)
      (fun h => by dsimp only at h; rw [forceBv128_eq] at h; injection h with h'; subst h'; simp) hstep
  | fpDataProc1 ftype opcode rn rd =>
    change evalFpDataProc1MovFallback ps ftype opcode rn rd = some ps' at hstep
    unfold evalFpDataProc1MovFallback at hstep
    refine fb_ite_opt_same (fun h => ?_) (fun h => by cases h) hstep
    refine fb_ite_opt_same
      (fun h => by dsimp only at h; rw [forceBv128_eq] at h; injection h with h'; subst h'; simp)
      (fun h => ?_) h
    exact fb_ite_opt_same
      (fun h => by dsimp only at h; rw [forceBv128_eq] at h; injection h with h'; subst h'; simp)
      (fun h => by cases h) h
  | _ => cases hstep

private theorem evalSimdBytePartial_guarded_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State} {inst : Arm64.Instr}
    (hag : ps.Agrees ρ s)
    (hstep : evalSimdBytePartial ps inst = some ps') :
    ps'.Agrees ρ (Arm64.execInstPure inst s) ∧
    s.mem.KeepsFrozen (Arm64.execInstPure inst s).mem ∧
    inst ≠ .system false 0#16 ∧
    ps'.guardedStatic = ps.guardedStatic ∧
    (GuardedStaticMapped ps →
      GuardedStaticMapped ps' ∧
      GuardedPreserved ps.guardedStatic s.mem (Arm64.execInstPure inst s).mem) := by
  obtain ⟨hfm, hgs⟩ := evalSimdBytePartial_same hstep
  have hgm_of : (Arm64.execInstPure inst s).mem = s.mem →
      GuardedStaticMapped ps →
        GuardedStaticMapped ps' ∧
        GuardedPreserved ps.guardedStatic s.mem (Arm64.execInstPure inst s).mem := fun hmem hgm =>
    ⟨guardedStaticMapped_of_same_perm hgs (fun _ _ hm => by rw [hfm]; exact hm) hgm,
     GuardedPreserved.of_eq hmem⟩
  cases inst with
  | simdInsDup q op imm5 imm4 rn rd =>
    obtain ⟨h1, h2⟩ := evalSimdInsDupFallback_sound hag hstep
    exact ⟨h1, (by rw [h2]; exact keepsFrozen_refl s.mem), (by intro h; cases h), hgs, hgm_of h2⟩
  | simdExt q rm imm4 rn rd =>
    obtain ⟨h1, h2⟩ := evalSimdExtFallback_sound hag hstep
    exact ⟨h1, (by rw [h2]; exact keepsFrozen_refl s.mem), (by intro h; cases h), hgs, hgm_of h2⟩
  | simdThreeSame q u size rm opcode rn rd =>
    obtain ⟨h1, h2⟩ := evalSimdThreeSameFallback_sound hag hstep
    exact ⟨h1, (by rw [h2]; exact keepsFrozen_refl s.mem), (by intro h; cases h), hgs, hgm_of h2⟩
  | simdDupScalar imm5 rn rd =>
    obtain ⟨h1, h2⟩ := evalSimdDupScalarFallback_sound hag hstep
    exact ⟨h1, (by rw [h2]; exact keepsFrozen_refl s.mem), (by intro h; cases h), hgs, hgm_of h2⟩
  | fpDataProc1 ftype opcode rn rd =>
    obtain ⟨h1, h2⟩ := evalFpDataProc1MovFallback_sound hag hstep
    exact ⟨h1, (by rw [h2]; exact keepsFrozen_refl s.mem), (by intro h; cases h), hgs, hgm_of h2⟩
  | _ => simp [evalSimdBytePartial] at hstep

private theorem evalSimdBytePartial_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State} {inst : Arm64.Instr}
    (hag : ps.Agrees ρ s)
    (hstep : evalSimdBytePartial ps inst = some ps') :
    ps'.Agrees ρ (Arm64.execInstPure inst s) ∧
    s.mem.KeepsFrozen (Arm64.execInstPure inst s).mem ∧
    inst ≠ .system false 0#16 := by
  obtain ⟨h1, h2, h3, _, _⟩ := evalSimdBytePartial_guarded_sound hag hstep
  exact ⟨h1, h2, h3⟩

/-- Copy and WHNF-force the optional GPR result from `s1'` into `ps`. -/
@[expose] def applyPureFootprintGpr (ps : Arm64PartialFastState) (s1' : Arm64.State) :
    Option Arm64.Reg → Arm64PartialFastState
  | none => ps
  | some r => ps.setReg64Conc r (s1'.readReg64 r)

/-- Copy and WHNF-force the optional SIMD/FP result from `s1'` into `ps`. -/
@[expose] def applyPureFootprintVreg (ps : Arm64PartialFastState) (s1' : Arm64.State) :
    Option (BitVec 5) → Arm64PartialFastState
  | none => ps
  | some v => ps.setVReg v (s1'.readVReg128 v) .conc

/-- Copy and WHNF-force all modified architectural fields listed in `fp` from `s1'` back into
    `ps`, leaving unrelated registers, memory, and relocatable `mmap` overlays untouched. -/
@[expose] def applyPureFootprint (ps : Arm64PartialFastState) (fp : PureFootprint)
    (s1' : Arm64.State) : Arm64PartialFastState :=
  let ps1 := applyPureFootprintGpr ps s1' fp.writeGpr
  let ps2 := applyPureFootprintVreg ps1 s1' fp.writeVreg
  let ps3 := if fp.writeFlags then ps2.setPState (canonPState s1'.pstate) else ps2
  let ps4 :=
    if fp.writeFpsr then
      if fp.orFpsrOnly && ps3.fpsrPoison then ps3.poisonFpsr
      else ps3.setFpsr s1'.fpsr
    else ps3
  let ps5 := if fp.writeTpidr then ps4.setTpidrEl0 s1'.tpidrEl0 else ps4
  let ps6 := if fp.writeDit then ps5.setDit s1'.dit else ps5
  (ps6.setPc s1'.pc).setStatus s1'.status

/-- Helper dispatching `evalPureFallbackPartial` on `Option PureFootprint` without inline `match`
    inside `@[expose] def`. -/
@[expose] def evalPureFallbackWithFootprint (ps : Arm64PartialFastState) (inst : Arm64.Instr) :
    Option PureFootprint → Option Arm64PartialFastState
  | none => none
  | some fp =>
    if allGprsConc ps fp.readGprs && allGprsLo32Conc ps fp.readGprsLo32 &&
       allVregsConc ps fp.readVregs && allVregsLo64Conc ps fp.readVregsLo64 &&
       allVregsLo32Conc ps fp.readVregsLo32 &&
       (!fp.readFlags || !ps.pstatePoison) && (!fp.readFpsr || !ps.fpsrPoison) &&
       (!fp.readDit || !ps.ditPoison) then
      let s1' := fastExecInstPure inst ps.fs.toRegOnlyState
      some (applyPureFootprint ps fp s1')
    else none

/-- Tier 2 partial evaluator for all pure non-memory AArch64 instructions. First tries byte-granular
    SIMD/FP move and self-zero evaluators (`evalSimdBytePartial`), then falls back to running
    `Arm64.execInstPure` on `ps.fs.toRegOnlyState` (zero memory closure overhead) with width-accurate
    concreteness checks (`readGprsLo32`, `readVregsLo64`, `readVregsLo32`) and copying back only
    `fp`'s targets. -/
@[expose] def evalPureFallbackPartial (ps : Arm64PartialFastState) (inst : Arm64.Instr) :
    Option Arm64PartialFastState :=
  optOrElse (evalSimdBytePartial ps inst) fun _ =>
    evalPureFallbackWithFootprint ps inst (pureFootprint inst)

private theorem toRegOnlyState_readReg64 (fs : Arm64FastState) (r : Arm64.Reg) :
    fs.toRegOnlyState.readReg64 r = fs.readReg64 r := by
  cases r with
  | gpr idx =>
    by_cases h31 : idx = 31#5
    · subst h31; simp [Arm64.CpuState.readReg64,
        Arm64FastState.readReg64]
    · have hb : (idx == 31#5) = false := beq_eq_false_iff_ne.mpr h31
      simp [Arm64FastState.toRegOnlyState, Arm64.CpuState.readReg64, Arm64FastState.readReg64,
        hb, Arm64.RegFile.read]
  | sp | xzr => rfl

private theorem toRegOnlyState_readVReg128 (fs : Arm64FastState) (v : BitVec 5) :
    fs.toRegOnlyState.readVReg128 v = fs.readVReg v := rfl

private theorem applyPureFootprintGpr_agrees {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s1' s : Arm64.State} (h : ps.Agrees ρ s) (w : Option Arm64.Reg) :
    (applyPureFootprintGpr ps s1' w).Agrees ρ (patchGpr s1' s w) := by
  cases w with
  | none => exact h
  | some r => exact Arm64PartialFastState.setReg64Conc_agrees h r (s1'.readReg64 r)

private theorem applyPureFootprintVreg_agrees {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s1' s : Arm64.State} (h : ps.Agrees ρ s) (w : Option (BitVec 5)) :
    (applyPureFootprintVreg ps s1' w).Agrees ρ (patchVreg s1' s w) := by
  cases w with
  | none => exact h
  | some v =>
    exact Arm64PartialFastState.setVReg_agrees h v (tag := .conc) rfl
      ⟨fun _ _ => by simp [VRegTag.lo8, ByteTag.idsLt],
       fun _ _ => by simp [VRegTag.hi8, ByteTag.idsLt]⟩

private theorem applyPureFootprint_same (ps : Arm64PartialFastState) (fp : PureFootprint)
    (s1' : Arm64.State) :
    (applyPureFootprint ps fp s1').fs.mem = ps.fs.mem ∧
    (applyPureFootprint ps fp s1').guardedStatic = ps.guardedStatic := by
  unfold applyPureFootprint
  let ps1 := applyPureFootprintGpr ps s1' fp.writeGpr
  have h1 : ps1.fs.mem = ps.fs.mem ∧ ps1.guardedStatic = ps.guardedStatic := by
    dsimp only [ps1]; cases fp.writeGpr <;> simp [applyPureFootprintGpr]
  let ps2 := applyPureFootprintVreg ps1 s1' fp.writeVreg
  have h2 : ps2.fs.mem = ps.fs.mem ∧ ps2.guardedStatic = ps.guardedStatic := by
    dsimp only [ps2]; cases fp.writeVreg <;> simp [applyPureFootprintVreg, h1.1, h1.2]
  let ps3 := if fp.writeFlags then ps2.setPState (canonPState s1'.pstate) else ps2
  have h3 : ps3.fs.mem = ps.fs.mem ∧ ps3.guardedStatic = ps.guardedStatic := by
    dsimp only [ps3]; cases fp.writeFlags <;> simp [h2.1, h2.2]
  let ps4 := if fp.writeFpsr then
      if fp.orFpsrOnly && ps3.fpsrPoison then ps3.poisonFpsr else ps3.setFpsr s1'.fpsr
    else ps3
  have h4 : ps4.fs.mem = ps.fs.mem ∧ ps4.guardedStatic = ps.guardedStatic := by
    dsimp only [ps4]
    cases fp.writeFpsr
    · exact h3
    · by_cases hb : (fp.orFpsrOnly && ps3.fpsrPoison) = true <;> simp [hb, h3.1, h3.2]
  let ps5 := if fp.writeTpidr then ps4.setTpidrEl0 s1'.tpidrEl0 else ps4
  have h5 : ps5.fs.mem = ps.fs.mem ∧ ps5.guardedStatic = ps.guardedStatic := by
    dsimp only [ps5]; cases fp.writeTpidr <;> simp [h4.1, h4.2]
  let ps6 := if fp.writeDit then ps5.setDit s1'.dit else ps5
  have h6 : ps6.fs.mem = ps.fs.mem ∧ ps6.guardedStatic = ps.guardedStatic := by
    dsimp only [ps6]; cases fp.writeDit <;> simp [h5.1, h5.2]
  change ((ps6.setPc s1'.pc).setStatus s1'.status).fs.mem = ps.fs.mem ∧
      ((ps6.setPc s1'.pc).setStatus s1'.status).guardedStatic = ps.guardedStatic
  exact ⟨by simp [h6.1], by simp [h6.2]⟩

/-- Guarded soundness of Tier 2 pure non-memory fallback evaluation against `Arm64.execInstPure`. -/
theorem evalPureFallbackPartial_guarded_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State} {inst : Arm64.Instr}
    (hag : ps.Agrees ρ s)
    (hstep : evalPureFallbackPartial ps inst = some ps') :
    ps'.Agrees ρ (Arm64.execInstPure inst s) ∧
    s.mem.KeepsFrozen (Arm64.execInstPure inst s).mem ∧
    inst ≠ .system false 0#16 ∧
    ps'.guardedStatic = ps.guardedStatic ∧
    (GuardedStaticMapped ps →
      GuardedStaticMapped ps' ∧
      GuardedPreserved ps.guardedStatic s.mem (Arm64.execInstPure inst s).mem) := by
  unfold evalPureFallbackPartial at hstep
  cases hbyte : evalSimdBytePartial ps inst with
  | some ps0 =>
    simp only [hbyte, optOrElse, Option.some.injEq] at hstep
    subst hstep
    exact evalSimdBytePartial_guarded_sound hag hbyte
  | none =>
    simp only [hbyte, optOrElse] at hstep
    cases hfp : pureFootprint inst with
    | none => simp [hfp, evalPureFallbackWithFootprint] at hstep
    | some fp =>
      simp only [hfp, evalPureFallbackWithFootprint, fastExecInstPure_eq] at hstep
      split at hstep
      · rename_i hguard
        injection hstep with hps'
        subst hps'
        simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at hguard
        obtain ⟨⟨⟨⟨⟨⟨⟨hg, hg32⟩, hv⟩, hv64⟩, hv32⟩, hfl⟩, hfpsr⟩, hdit⟩ := hguard
        have hgc := (allGprsConc_iff ps fp.readGprs).mp hg
        have hg32c := (allGprsLo32Conc_iff ps fp.readGprsLo32).mp hg32
        have hvc := (allVregsConc_iff ps fp.readVregs).mp hv
        have hv64c := (allVregsLo64Conc_iff ps fp.readVregsLo64).mp hv64
        have hv32c := (allVregsLo32Conc_iff ps fp.readVregsLo32).mp hv32
        have hfa : FootprintAgrees fp ps.fs.toRegOnlyState s := by
          refine ⟨hag.status.symm, hag.pc.symm, hag.sp.symm, hag.tpidrEl0.symm, ?_,
            ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
          · intro hrd
            rcases hdit with hfalse | hnp
            · rw [hrd] at hfalse; cases hfalse
            · exact (hag.dit hnp).symm
          · intro r hr
            rw [toRegOnlyState_readReg64]
            exact (hag.readReg64_eq_of_conc (hgc r hr)).symm
          · intro v hv'
            rw [toRegOnlyState_readVReg128]
            exact (hag.readVReg_eq_of_conc (hvc v hv')).symm
          · intro hrf
            rcases hfl with hfalse | hnp
            · rw [hrf] at hfalse; cases hfalse
            · exact (hag.pstate hnp).symm
          · intro hrfp
            rcases hfpsr with hfalse | hnp
            · rw [hrfp] at hfalse; cases hfalse
            · exact (hag.fpsr hnp).symm
          · intro r hr
            dsimp only [Arm64.CpuState.readReg32]
            rw [toRegOnlyState_readReg64]
            exact (regTagLowBytesConc_eq_trunc32 (hag.readReg64_agrees r) (hg32c r hr)).symm
          · intro v hv'
            dsimp only [Arm64.CpuState.readVReg64]
            rw [toRegOnlyState_readVReg128]
            exact (vregTagLowBytesConc_eq_trunc64 (hag.readVReg_agrees v) (hv64c v hv')).symm
          · intro v hv'
            dsimp only [Arm64.CpuState.readVReg32]
            rw [toRegOnlyState_readVReg128]
            exact (vregTagLowBytesConc_eq_trunc32 (hag.readVReg_agrees v) (hv32c v hv')).symm
        obtain ⟨⟨hpost, hor, hmem⟩, hnsvc⟩ := execInstPure_pureFootprint_sound hfp hfa
        obtain ⟨hfm, hgs⟩ := applyPureFootprint_same ps fp (Arm64.execInstPure inst ps.fs.toRegOnlyState)
        refine ⟨?_, (by rw [hmem]; exact keepsFrozen_refl s.mem), hnsvc, hgs, fun hgm =>
          ⟨guardedStaticMapped_of_same_perm hgs (fun _ _ hm => by rw [hfm]; exact hm) hgm,
           GuardedPreserved.of_eq hmem⟩⟩
        let s1' := Arm64.execInstPure inst ps.fs.toRegOnlyState
        let s2' := Arm64.execInstPure inst s
        have h1 : (applyPureFootprintGpr ps s1' fp.writeGpr).Agrees ρ
            (patchGpr s1' s fp.writeGpr) := applyPureFootprintGpr_agrees hag fp.writeGpr
        let ps2 := applyPureFootprintVreg (applyPureFootprintGpr ps s1' fp.writeGpr) s1' fp.writeVreg
        let t2 := patchVreg s1' (patchGpr s1' s fp.writeGpr) fp.writeVreg
        have h2 : ps2.Agrees ρ t2 := applyPureFootprintVreg_agrees h1 fp.writeVreg
        let ps3 := if fp.writeFlags then ps2.setPState (canonPState s1'.pstate) else ps2
        let t3 := if fp.writeFlags then t2.setPState s1'.pstate else t2
        have h3 : ps3.Agrees ρ t3 := by
          dsimp only [ps3, t3]
          cases fp.writeFlags
          · exact h2
          · simpa [canonPState_eq] using Arm64PartialFastState.setPState_agrees h2 s1'.pstate
        have hfpsrPoison_eq : ps3.fpsrPoison = ps.fpsrPoison := by
          have hp1 : (applyPureFootprintGpr ps s1' fp.writeGpr).fpsrPoison = ps.fpsrPoison := by
            cases hwg : fp.writeGpr with
            | none => rfl
            | some r =>
              cases r with
              | gpr idx =>
                simp only [applyPureFootprintGpr, Arm64PartialFastState.setReg64Conc,
                  Arm64PartialFastState.setReg64, RegTag.force_eq, forceR32_eq]
                cases (idx == 31#5) <;> rfl
              | sp | xzr => rfl
          have hp2 : ps2.fpsrPoison = ps.fpsrPoison := by
            dsimp only [ps2]
            cases fp.writeVreg with
            | none => exact hp1
            | some v =>
              simpa [applyPureFootprintVreg, Arm64PartialFastState.setVReg,
                VRegTag.force_eq, forceR32_eq] using hp1
          dsimp only [ps3]
          cases fp.writeFlags <;> simpa [Arm64PartialFastState.setPState] using hp2
        let ps4 := if fp.writeFpsr then
            if fp.orFpsrOnly && ps3.fpsrPoison then ps3.poisonFpsr else ps3.setFpsr s1'.fpsr
          else ps3
        let t4 := if fp.writeFpsr && !fp.orFpsrOnly then t3.setFpsr s1'.fpsr
          else if fp.writeFpsr && fp.orFpsrOnly then t3.setFpsr s2'.fpsr
          else t3
        have h4 : ps4.Agrees ρ t4 := by
          dsimp only [ps4, t4]
          cases hwf : fp.writeFpsr
          · exact h3
          · cases horf : fp.orFpsrOnly
            · simp only [Bool.not_false, Bool.and_self, Bool.false_and, Bool.false_eq_true,
                ↓reduceIte]
              exact Arm64PartialFastState.setFpsr_agrees h3 s1'.fpsr
            · simp only [Bool.not_true, Bool.and_false, Bool.and_self, Bool.true_and,
                Bool.false_eq_true, ↓reduceIte]
              cases hp : ps3.fpsrPoison
              · simp only [Bool.false_eq_true, ↓reduceIte]
                have hnp : ps.fpsrPoison = false := hfpsrPoison_eq ▸ hp
                have hfeq : s1'.fpsr = s2'.fpsr := hor hwf horf (hag.fpsr hnp).symm
                rw [hfeq]
                exact Arm64PartialFastState.setFpsr_agrees h3 s2'.fpsr
              · simp only [↓reduceIte]
                exact Arm64PartialFastState.poisonFpsr_agrees h3 s2'.fpsr
        let ps5 := if fp.writeTpidr then ps4.setTpidrEl0 s1'.tpidrEl0 else ps4
        let t5 := if fp.writeTpidr then { t4 with tpidrEl0 := s1'.tpidrEl0 } else t4
        have h5 : ps5.Agrees ρ t5 := by
          dsimp only [ps5, t5]
          cases fp.writeTpidr
          · exact h4
          · exact setTpidrEl0_agrees h4 s1'.tpidrEl0
        let ps6 := if fp.writeDit then ps5.setDit s1'.dit else ps5
        let t6 := if fp.writeDit then t5.setDit s1'.dit else t5
        have h6 : ps6.Agrees ρ t6 := by
          dsimp only [ps6, t6]
          cases fp.writeDit
          · exact h5
          · exact Arm64PartialFastState.setDit_agrees h5 s1'.dit
        have h7_raw := Arm64PartialFastState.setStatus_agrees
          (Arm64PartialFastState.setPc_agrees h6 s1'.pc) s1'.status
        have h7 : ((ps6.setPc s1'.pc).setStatus s1'.status).Agrees ρ
            { (t6.setPC s1'.pc).setStatus s1'.status with sve := s2'.sve } := { h7_raw with }
        have htarget : { (t6.setPC s1'.pc).setStatus s1'.status with sve := s2'.sve } = s2' := by
          dsimp only [t6, t5, t4, t3, t2, s2', s1']
          rw [hpost]
          cases hwf : fp.writeFpsr <;> cases horf : fp.orFpsrOnly <;>
            cases hwt : fp.writeTpidr <;> cases hwd : fp.writeDit <;>
            simp [patchFootprint, hwf, horf, hwt, hwd, Arm64.CpuState.setFpsr,
              Arm64.CpuState.setDit, Arm64.CpuState.setPC, Arm64.CpuState.setStatus]
        rwa [htarget] at h7
      · cases hstep

/-- Soundness of Tier 2 pure non-memory fallback evaluation against `Arm64.execInstPure`. -/
theorem evalPureFallbackPartial_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} {inst : Arm64.Instr}
    (hag : ps.Agrees ρ s)
    (hstep : evalPureFallbackPartial ps inst = some ps') :
    ps'.Agrees ρ (Arm64.execInstPure inst s) ∧
    s.mem.KeepsFrozen (Arm64.execInstPure inst s).mem ∧
    inst ≠ .system false 0#16 := by
  obtain ⟨h1, h2, h3, _, _⟩ := evalPureFallbackPartial_guarded_sound hag hstep
  exact ⟨h1, h2, h3⟩

/-! ## 3. Shared Partial Memory Helpers (Sized, SIMD, Alignment, & Multi-Offset) -/

/-- Strict option chaining helper avoiding inline `match` inside `@[expose] def`. -/
@[expose, inline] def optBind {α β : Type} : Option α → (α → Option β) → Option β
  | none, _ => none
  | some a, f => f a

private theorem optBind_eq_some {α β : Type} {o : Option α} {f : α → Option β} {b : β}
    (h : optBind o f = some b) : ∃ a, o = some a ∧ f a = some b := by
  cases o with
  | none => cases h
  | some a => exact ⟨a, rfl, h⟩

/-- Fast SP-alignment check mirroring `Arm64.checkRegSPAligned`. -/
@[expose, inline] def checkRegSPAlignedFast (ps : Arm64PartialFastState) : Arm64.Reg → Bool
  | .sp => (ps.fs.sp &&& 0b1111#64) == 0#64
  | _   => true

private theorem checkRegSPAlignedFast_eq {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) (r : Arm64.Reg) :
    checkRegSPAlignedFast ps r = Arm64.checkRegSPAligned s r := by
  cases r <;> simp [checkRegSPAlignedFast, Arm64.checkRegSPAligned, Arm64.CpuState.spAligned, h.sp]

/-- Shift a `ResolvedAddr` forward by `k` bytes within its resolved region or user VA range. -/
@[expose] def resolvedAddrAddOff (k : Nat) : ResolvedAddr → ResolvedAddr
  | .static a => .static (a + BitVec.ofNat 64 k)
  | .rel id off sa => .rel id (off + BitVec.ofNat 64 k) (sa + BitVec.ofNat 64 k)

private theorem resolvedAddrAddOff_shadowEa (k : Nat) (ra : ResolvedAddr) :
    (resolvedAddrAddOff k ra).shadowEa = ra.shadowEa + BitVec.ofNat 64 k := by
  cases ra <;> rfl

private theorem resolvedAddrAddOff_realEa (ρ : Nat → BitVec 64) (k : Nat) (ra : ResolvedAddr) :
    (resolvedAddrAddOff k ra).realEa ρ = ra.realEa ρ + BitVec.ofNat 64 k := by
  cases ra <;> simp [resolvedAddrAddOff, ResolvedAddr.realEa, BitVec.add_assoc]

private theorem resolvedAddrValid_of_mmaps_eq {ps1 ps2 : Arm64PartialFastState} {len : Nat}
    {ra : ResolvedAddr} (hm : ps1.mmaps = ps2.mmaps) (hv : ps1.ResolvedAddrValid len ra) :
    ps2.ResolvedAddrValid len ra := by
  cases ra <;> simpa [Arm64PartialFastState.ResolvedAddrValid, hm] using hv

private theorem resolvedAddrValid_addOff {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) {total k subLen : Nat} {ra : ResolvedAddr}
    (hval : ps.ResolvedAddrValid total ra) (hk : k + subLen ≤ total) (hpos : 0 < subLen) :
    ps.ResolvedAddrValid subLen (resolvedAddrAddOff k ra) := by
  cases ra with
  | static a =>
    obtain ⟨hlt, hle⟩ := hval
    have hva_lt : Arm64.USER_VA_LIMIT < 2 ^ 64 := by unfold Arm64.USER_VA_LIMIT; omega
    have hadd : (a + BitVec.ofNat 64 k).toNat = a.toNat + k := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have hk_lt : k < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hk_lt, Nat.mod_eq_of_lt (by omega)]
    exact ⟨by omega, by omega⟩
  | rel id off sa =>
    obtain ⟨hsa, r, hlu, hact, hoff⟩ := hval
    have hmem := lookupMmapRegion_mem hlu
    have hlen_le : r.len ≤ MAX_MMAP_LEN := (h.mmapsWf.1 r hmem.1).2.2.2
    have hmax_lt : MAX_MMAP_LEN < 2 ^ 64 := by unfold MAX_MMAP_LEN; omega
    have hadd : (off + BitVec.ofNat 64 k).toNat = off.toNat + k := by
      rw [BitVec.toNat_add, BitVec.toNat_ofNat]
      have hk_lt : k < 2 ^ 64 := by omega
      rw [Nat.mod_eq_of_lt hk_lt, Nat.mod_eq_of_lt (by omega)]
    refine ⟨?_, r, hlu, hact, by omega⟩
    rw [hsa, BitVec.add_assoc]

/-- Any low-12-bit mask agrees identically between `ra.realEa ρ` and `ra.shadowEa` because both
    static addresses (identical) and relocatable `mmap` bases (page-aligned) agree mod 4096. -/
private theorem resolvedAddr_and_low12_eq {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) {len : Nat} {ra : ResolvedAddr}
    (hval : ps.ResolvedAddrValid len ra) {mask : BitVec 64}
    (hmask : (mask &&& ~~~0xfff#64) = 0#64) :
    (ra.realEa ρ &&& mask) = (ra.shadowEa &&& mask) := by
  cases ra with
  | static a => rfl
  | rel id off sa =>
    obtain ⟨hsa, r, hlu, hact, _⟩ := hval
    obtain ⟨hrmem, hrid⟩ := lookupMmapRegion_mem hlu
    subst hrid
    have hid : r.id < MAX_MMAP_REGIONS := (h.mmapsWf.1 r hrmem).1
    have hsh_mod : (shadowBaseOfId r.id).toNat % AsmCore.PAGE_SIZE = 0 := shadowBaseOfId_mod_page hid
    have hreal_mod : (ρ r.id).toNat % AsmCore.PAGE_SIZE = 0 :=
      (h.placementOk.2.2.2.2.1 r hrmem hact).2.2.2.1
    have htag : (RegTag.relPtr r.id off).agrees ρ sa (ρ r.id + off) := ⟨hsa, rfl⟩
    have hand := RegTag.agrees_andImm (mask := mask)
      (fun id' _ heq => by
        injection heq with hid' _
        subst hid'
        exact ⟨hsh_mod, hreal_mod⟩)
      htag
    have hm_beq : (mask &&& ~~~0xfff#64 == 0#64) = true := beq_iff_eq.mpr hmask
    unfold RegTag.andImm at hand
    rw [hm_beq] at hand
    simpa [RegTag.agrees, ResolvedAddr.realEa, ResolvedAddr.shadowEa] using hand

private theorem resolvedAddr_isAligned_eq {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) {len : Nat} {ra : ResolvedAddr}
    (hval : ps.ResolvedAddrValid len ra) (sz : Arm64.MemWidth) :
    sz.isAligned (ra.realEa ρ) = sz.isAligned ra.shadowEa := by
  cases sz with
  | B8 => rfl
  | H16 =>
    simp only [AsmCore.MemWidth.isAligned]
    rw [resolvedAddr_and_low12_eq h hval (mask := 0b1#64) rfl]
  | W32 =>
    simp only [AsmCore.MemWidth.isAligned]
    rw [resolvedAddr_and_low12_eq h hval (mask := 0b11#64) rfl]
  | X64 =>
    simp only [AsmCore.MemWidth.isAligned]
    rw [resolvedAddr_and_low12_eq h hval (mask := 0b111#64) rfl]

private theorem resolvedAddr_pairAligned_eq {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) {len : Nat} {ra : ResolvedAddr}
    (hval : ps.ResolvedAddrValid len ra) (sz : Arm64.MemWidth) :
    let step : BitVec 64 := BitVec.ofNat 64 sz.bytes
    ((ra.realEa ρ &&& (step + step - 1#64)) != 0#64) =
    ((ra.shadowEa &&& (step + step - 1#64)) != 0#64) := by
  cases sz with
  | B8 =>
    dsimp only [AsmCore.MemWidth.bytes]
    rw [resolvedAddr_and_low12_eq h hval (mask := 1#64 + 1#64 - 1#64) rfl]
  | H16 =>
    dsimp only [AsmCore.MemWidth.bytes]
    rw [resolvedAddr_and_low12_eq h hval (mask := 2#64 + 2#64 - 1#64) rfl]
  | W32 =>
    dsimp only [AsmCore.MemWidth.bytes]
    rw [resolvedAddr_and_low12_eq h hval (mask := 4#64 + 4#64 - 1#64) rfl]
  | X64 =>
    dsimp only [AsmCore.MemWidth.bytes]
    rw [resolvedAddr_and_low12_eq h hval (mask := 8#64 + 8#64 - 1#64) rfl]

private theorem zeroExtend_128_eq_append (v : BitVec 64) : v.zeroExtend 128 = 0#64 ++ v := by
  apply BitVec.eq_of_toNat_eq
  have hv : v.toNat < 2 ^ 128 := Nat.lt_of_lt_of_le v.isLt (by decide)
  simp only [BitVec.toNat_setWidth, BitVec.toNat_append, BitVec.toNat_ofNat,
    Nat.zero_mod, Nat.zero_shiftLeft, Nat.zero_or, Nat.mod_eq_of_lt hv]

private theorem zeroExtend_zeroExtend_128 {w : Nat} (hw : w ≤ 64) (v : BitVec w) :
    v.zeroExtend 128 = (v.zeroExtend 64).zeroExtend 128 := by
  apply BitVec.eq_of_toNat_eq
  have hv64 : v.toNat < 2 ^ 64 := Nat.lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by omega) hw)
  have hv128 : v.toNat < 2 ^ 128 := Nat.lt_of_lt_of_le hv64 (by decide)
  simp [BitVec.toNat_setWidth, Nat.mod_eq_of_lt hv64, Nat.mod_eq_of_lt hv128]

private theorem extractLsb'_0_8_eq_truncate (v : BitVec 64) : v.extractLsb' 0 8 = v.truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [hi]

private theorem writeMemPartial1_mmaps {ps ps' : Arm64PartialFastState} {ra : ResolvedAddr}
    {val : BitVec 8} {tag : ByteTag} (hw : ps.writeMemPartial1 ra val tag = some ps') :
    ps'.mmaps = ps.mmaps ∧ ps'.nextMmapId = ps.nextMmapId := by
  unfold Arm64PartialFastState.writeMemPartial1 at hw
  dsimp only at hw
  split at hw
  · injection hw with hw; subst hw; simp [PartialMemTags.force_eq]
  · cases hw

private theorem writeMemPartial2_mmaps {ps ps' : Arm64PartialFastState} {ra : ResolvedAddr}
    {val : BitVec 16} {tag : RegTag} (hw : ps.writeMemPartial2 ra val tag = some ps') :
    ps'.mmaps = ps.mmaps ∧ ps'.nextMmapId = ps.nextMmapId := by
  unfold Arm64PartialFastState.writeMemPartial2 at hw
  dsimp only at hw
  split at hw
  · injection hw with hw; subst hw; simp [PartialMemTags.force_eq]
  · cases hw

private theorem writeMemPartial4_mmaps {ps ps' : Arm64PartialFastState} {ra : ResolvedAddr}
    {val : BitVec 32} {tag : RegTag} (hw : ps.writeMemPartial4 ra val tag = some ps') :
    ps'.mmaps = ps.mmaps ∧ ps'.nextMmapId = ps.nextMmapId := by
  unfold Arm64PartialFastState.writeMemPartial4 at hw
  dsimp only at hw
  split at hw
  · injection hw with hw; subst hw; simp [PartialMemTags.force_eq]
  · cases hw

private theorem writeMemPartial8_mmaps {ps ps' : Arm64PartialFastState} {ra : ResolvedAddr}
    {val : BitVec 64} {tag : RegTag} (hw : ps.writeMemPartial8 ra val tag = some ps') :
    ps'.mmaps = ps.mmaps ∧ ps'.nextMmapId = ps.nextMmapId := by
  unfold Arm64PartialFastState.writeMemPartial8 at hw
  dsimp only at hw
  split at hw
  · injection hw with hw; subst hw; simp [PartialMemTags.force_eq]
  · cases hw

private theorem writeMemPartial16_mmaps {ps ps' : Arm64PartialFastState} {ra : ResolvedAddr}
    {val : BitVec 128} {vt : VRegTag} (hw : ps.writeMemPartial16 ra val vt = some ps') :
    ps'.mmaps = ps.mmaps ∧ ps'.nextMmapId = ps.nextMmapId := by
  unfold Arm64PartialFastState.writeMemPartial16 at hw
  dsimp only at hw
  split at hw
  · injection hw with hw; subst hw; simp [PartialMemTags.force_eq]
  · cases hw

/-- Checked partial load of width `sz` (`B8`/`H16`/`W32`/`X64`), zero-extended to 64 bits with
    full `RegTag` provenance preserved. -/
@[expose] def readMemPartialSized (ps : Arm64PartialFastState) (ra : ResolvedAddr) :
    Arm64.MemWidth → Option (BitVec 64 × RegTag)
  | .B8  => optBind (ps.readMemPartial1 ra) fun p => some (p.1.zeroExtend 64, p.2)
  | .H16 => optBind (ps.readMemPartial2 ra) fun p => some (p.1.zeroExtend 64, p.2)
  | .W32 => optBind (ps.readMemPartial4 ra) fun p => some (p.1.zeroExtend 64, p.2)
  | .X64 => ps.readMemPartial8 ra

private theorem readMemPartialSized_sound {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) {sz : Arm64.MemWidth} {ra : ResolvedAddr}
    (hval : ps.ResolvedAddrValid sz.bytes ra) {v : BitVec 64} {t : RegTag}
    (hr : readMemPartialSized ps ra sz = some (v, t)) :
    s.mem.canRead (ra.realEa ρ) sz.bytes = true ∧
    t.agrees ρ v (s.mem.readSized sz false (ra.realEa ρ)) ∧
    t.idsLt ps.nextMmapId := by
  cases sz with
  | B8 =>
    obtain ⟨⟨v8, t'⟩, hr1, heq⟩ := optBind_eq_some hr
    injection heq with heq; cases heq
    exact Arm64PartialFastState.readMemPartial1_sound h hval hr1
  | H16 =>
    obtain ⟨⟨v16, t'⟩, hr2, heq⟩ := optBind_eq_some hr
    injection heq with heq; cases heq
    exact Arm64PartialFastState.readMemPartial2_sound h hval hr2
  | W32 =>
    obtain ⟨⟨v32, t'⟩, hr4, heq⟩ := optBind_eq_some hr
    injection heq with heq; cases heq
    exact Arm64PartialFastState.readMemPartial4_sound h hval hr4
  | X64 =>
    exact Arm64PartialFastState.readMemPartial8_sound h hval hr

/-- Checked partial store of width `sz` (`B8`/`H16`/`W32`/`X64`), propagating `RegTag` provenance
    into `memTags`. -/
@[expose] def writeMemPartialSized (ps : Arm64PartialFastState) (ra : ResolvedAddr)
    (val : BitVec 64) (tag : RegTag) : Arm64.MemWidth → Option Arm64PartialFastState
  | .B8  => ps.writeMemPartial1 ra (val.truncate 8) (tag.byteTag 0)
  | .H16 => ps.writeMemPartial2 ra (val.truncate 16) tag
  | .W32 => ps.writeMemPartial4 ra (val.truncate 32) tag
  | .X64 => ps.writeMemPartial8 ra val tag

private theorem writeMemPartialSized_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) {sz : Arm64.MemWidth} {ra : ResolvedAddr}
    (hval : ps.ResolvedAddrValid sz.bytes ra) {sv av : BitVec 64} {tag : RegTag}
    (htag : tag.agrees ρ sv av) (hids : tag.idsLt ps.nextMmapId)
    (hw : writeMemPartialSized ps ra sv tag sz = some ps') :
    s.mem.canWrite (ra.realEa ρ) sz.bytes = true ∧
    s.mem.KeepsFrozen (s.mem.writeSized sz (ra.realEa ρ) av) ∧
    ps'.Agrees ρ (s.setMem (s.mem.writeSized sz (ra.realEa ρ) av)) ∧
    ps'.mmaps = ps.mmaps ∧
    ps'.nextMmapId = ps.nextMmapId := by
  cases sz with
  | B8 =>
    have hbt : (tag.byteTag 0).agrees ρ (sv.truncate 8) (av.truncate 8) := by
      have h0 := RegTag.agrees_byteTag htag (j := 0) (by omega)
      simpa [extractLsb'_0_8_eq_truncate] using h0
    have hbi : (tag.byteTag 0).idsLt ps.nextMmapId :=
      Arm64PartialFastState.RegTag.idsLt_byteTag hids (by omega)
    obtain ⟨hcw, hkf, hag'⟩ := Arm64PartialFastState.writeMemPartial1_sound h hval hbt hbi hw
    obtain ⟨hm, hi⟩ := writeMemPartial1_mmaps hw
    exact ⟨hcw, hkf, hag', hm, hi⟩
  | H16 =>
    obtain ⟨hcw, hkf, hag'⟩ := Arm64PartialFastState.writeMemPartial2_sound h hval htag hids hw
    obtain ⟨hm, hi⟩ := writeMemPartial2_mmaps hw
    exact ⟨hcw, hkf, hag', hm, hi⟩
  | W32 =>
    obtain ⟨hcw, hkf, hag'⟩ := Arm64PartialFastState.writeMemPartial4_sound h hval htag hids hw
    obtain ⟨hm, hi⟩ := writeMemPartial4_mmaps hw
    exact ⟨hcw, hkf, hag', hm, hi⟩
  | X64 =>
    obtain ⟨hcw, hkf, hag'⟩ := Arm64PartialFastState.writeMemPartial8_sound h hval htag hids hw
    obtain ⟨hm, hi⟩ := writeMemPartial8_mmaps hw
    exact ⟨hcw, hkf, hag', hm, hi⟩

private theorem writeMemPartialSized_guarded {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) {sz : Arm64.MemWidth} {ra : ResolvedAddr}
    (hval : ps.ResolvedAddrValid sz.bytes ra) {sv av : BitVec 64} {tag : RegTag}
    (hw : writeMemPartialSized ps ra sv tag sz = some ps') :
    ps'.guardedStatic = ps.guardedStatic ∧
    (∀ a, ps'.fs.mem.perm a = ps.fs.mem.perm a) ∧
    (GuardedStaticMapped ps →
      GuardedPreserved ps.guardedStatic s.mem (s.mem.writeSized sz (ra.realEa ρ) av)) := by
  cases sz with
  | B8 => exact Arm64PartialFastState.writeMemPartial1_guarded h hval hw
  | H16 => exact Arm64PartialFastState.writeMemPartial2_guarded h hval hw
  | W32 => exact Arm64PartialFastState.writeMemPartial4_guarded h hval hw
  | X64 => exact Arm64PartialFastState.writeMemPartial8_guarded h hval hw

/-- Checked partial SIMD load of `SimdMemSize` (`B8`/`H16`/`S32`/`D64`/`Q128`), zero-extended
    to 128 bits with full `VRegTag` provenance preserved. -/
@[expose] def readMemPartialSimd (ps : Arm64PartialFastState) (ra : ResolvedAddr) :
    Arm64.SimdMemSize → Option (BitVec 128 × VRegTag)
  | .B8   => optBind (ps.readMemPartial1 ra) fun p => some (p.1.zeroExtend 128, VRegTag.ofLo64 p.2)
  | .H16  => optBind (ps.readMemPartial2 ra) fun p => some (p.1.zeroExtend 128, VRegTag.ofLo64 p.2)
  | .S32  => optBind (ps.readMemPartial4 ra) fun p => some (p.1.zeroExtend 128, VRegTag.ofLo64 p.2)
  | .D64  => optBind (ps.readMemPartial8 ra) fun p => some (p.1.zeroExtend 128, VRegTag.ofLo64 p.2)
  | .Q128 => ps.readMemPartial16 ra

private theorem vregTag_idsLt_ofLo64 {n : Nat} {t : RegTag} (h : t.idsLt n) :
    (VRegTag.ofLo64 t).idsLt n :=
  Arm64PartialFastState.VRegTag.idsLt_ofByteTag8s
    (Arm64PartialFastState.RegTag.idsLt_toByteTag8 h)
    (fun j _ => by simp [ByteTag8.get_conc, ByteTag.idsLt])

private theorem readMemPartialSimd_sound {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) {sz : Arm64.SimdMemSize} {ra : ResolvedAddr}
    (hval : ps.ResolvedAddrValid sz.bytes ra) {v : BitVec 128} {vt : VRegTag}
    (hr : readMemPartialSimd ps ra sz = some (v, vt)) :
    s.mem.canRead (ra.realEa ρ) sz.bytes = true ∧
    vt.agrees ρ v (s.mem.readSimdSized sz (ra.realEa ρ)) ∧
    vt.idsLt ps.nextMmapId := by
  cases sz with
  | B8 =>
    obtain ⟨⟨v8, t⟩, hr1, heq⟩ := optBind_eq_some hr
    injection heq with heq; cases heq
    obtain ⟨hcr, hag, hids⟩ := Arm64PartialFastState.readMemPartial1_sound h hval hr1
    refine ⟨hcr, ?_, vregTag_idsLt_ofLo64 hids⟩
    simp only [AsmCore.Mem.readSimdSized]
    rw [zeroExtend_zeroExtend_128 (by omega) v8, zeroExtend_zeroExtend_128 (by omega) (s.mem.read8 _),
      zeroExtend_128_eq_append, zeroExtend_128_eq_append]
    exact VRegTag.agrees_ofLo64 hag
  | H16 =>
    obtain ⟨⟨v16, t⟩, hr2, heq⟩ := optBind_eq_some hr
    injection heq with heq; cases heq
    obtain ⟨hcr, hag, hids⟩ := Arm64PartialFastState.readMemPartial2_sound h hval hr2
    refine ⟨hcr, ?_, vregTag_idsLt_ofLo64 hids⟩
    simp only [AsmCore.Mem.readSimdSized]
    rw [zeroExtend_zeroExtend_128 (by omega) v16, zeroExtend_zeroExtend_128 (by omega) (s.mem.read16 _),
      zeroExtend_128_eq_append, zeroExtend_128_eq_append]
    exact VRegTag.agrees_ofLo64 hag
  | S32 =>
    obtain ⟨⟨v32, t⟩, hr4, heq⟩ := optBind_eq_some hr
    injection heq with heq; cases heq
    obtain ⟨hcr, hag, hids⟩ := Arm64PartialFastState.readMemPartial4_sound h hval hr4
    refine ⟨hcr, ?_, vregTag_idsLt_ofLo64 hids⟩
    simp only [AsmCore.Mem.readSimdSized]
    rw [zeroExtend_zeroExtend_128 (by omega) v32, zeroExtend_zeroExtend_128 (by omega) (s.mem.read32 _),
      zeroExtend_128_eq_append, zeroExtend_128_eq_append]
    exact VRegTag.agrees_ofLo64 hag
  | D64 =>
    obtain ⟨⟨v64, t⟩, hr8, heq⟩ := optBind_eq_some hr
    injection heq with heq; cases heq
    obtain ⟨hcr, hag, hids⟩ := Arm64PartialFastState.readMemPartial8_sound h hval hr8
    refine ⟨hcr, ?_, vregTag_idsLt_ofLo64 hids⟩
    simp only [AsmCore.Mem.readSimdSized]
    rw [zeroExtend_128_eq_append, zeroExtend_128_eq_append]
    exact VRegTag.agrees_ofLo64 hag
  | Q128 =>
    exact Arm64PartialFastState.readMemPartial16_sound h hval hr

/-- Checked partial SIMD store of `SimdMemSize` (`B8`/`H16`/`S32`/`D64`/`Q128`), propagating
    `VRegTag` provenance into `memTags`. -/
@[expose] def writeMemPartialSimd (ps : Arm64PartialFastState) (ra : ResolvedAddr)
    (val : BitVec 128) (vt : VRegTag) : Arm64.SimdMemSize → Option Arm64PartialFastState
  | .B8   => ps.writeMemPartial1 ra (val.truncate 8) (vt.toLoRegTag.byteTag 0)
  | .H16  => ps.writeMemPartial2 ra (val.truncate 16) vt.toLoRegTag
  | .S32  => ps.writeMemPartial4 ra (val.truncate 32) vt.toLoRegTag
  | .D64  => ps.writeMemPartial8 ra (val.truncate 64) vt.toLoRegTag
  | .Q128 => ps.writeMemPartial16 ra val vt

private theorem truncate_extractLsb'_64 {w : Nat} (hw : w ≤ 64) (v : BitVec 128) :
    (v.extractLsb' 0 64).truncate w = v.truncate w := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hi64 : i < 64 := Nat.lt_of_lt_of_le hi hw
  simp [hi, hi64]

private theorem writeMemPartialSimd_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) {sz : Arm64.SimdMemSize} {ra : ResolvedAddr}
    (hval : ps.ResolvedAddrValid sz.bytes ra) {sv av : BitVec 128} {vt : VRegTag}
    (hvt : vt.agrees ρ sv av) (hids : vt.idsLt ps.nextMmapId)
    (hw : writeMemPartialSimd ps ra sv vt sz = some ps') :
    s.mem.canWrite (ra.realEa ρ) sz.bytes = true ∧
    s.mem.KeepsFrozen (s.mem.writeSimdSized sz (ra.realEa ρ) av) ∧
    ps'.Agrees ρ (s.setMem (s.mem.writeSimdSized sz (ra.realEa ρ) av)) ∧
    ps'.mmaps = ps.mmaps ∧
    ps'.nextMmapId = ps.nextMmapId := by
  have hlo : vt.toLoRegTag.agrees ρ (sv.extractLsb' 0 64) (av.extractLsb' 0 64) :=
    VRegTag.agrees_toLoRegTag hvt
  have hloIds : vt.toLoRegTag.idsLt ps.nextMmapId :=
    Arm64PartialFastState.RegTag.idsLt_ofByteTag8 hids.1
  cases sz with
  | B8 =>
    have hbt : (vt.toLoRegTag.byteTag 0).agrees ρ (sv.truncate 8) (av.truncate 8) := by
      have h0 := RegTag.agrees_byteTag hlo (j := 0) (by omega)
      rw [extractLsb'_0_8_eq_truncate, extractLsb'_0_8_eq_truncate,
        truncate_extractLsb'_64 (by omega : 8 ≤ 64),
        truncate_extractLsb'_64 (by omega : 8 ≤ 64)] at h0
      exact h0
    have hbi : (vt.toLoRegTag.byteTag 0).idsLt ps.nextMmapId :=
      Arm64PartialFastState.RegTag.idsLt_byteTag hloIds (by omega)
    obtain ⟨hcw, hkf, hag'⟩ := Arm64PartialFastState.writeMemPartial1_sound h hval hbt hbi hw
    obtain ⟨hm, hi⟩ := writeMemPartial1_mmaps hw
    exact ⟨hcw, hkf, hag', hm, hi⟩
  | H16 =>
    have hw' : ps.writeMemPartial2 ra ((sv.extractLsb' 0 64).truncate 16) vt.toLoRegTag = some ps' := by
      simpa [writeMemPartialSimd, truncate_extractLsb'_64 (by omega : 16 ≤ 64)] using hw
    obtain ⟨hcw, hkf, hag'⟩ := Arm64PartialFastState.writeMemPartial2_sound h hval hlo hloIds hw'
    rw [truncate_extractLsb'_64 (by omega : 16 ≤ 64)] at hkf hag'
    obtain ⟨hm, hi⟩ := writeMemPartial2_mmaps hw'
    exact ⟨hcw, hkf, hag', hm, hi⟩
  | S32 =>
    have hw' : ps.writeMemPartial4 ra ((sv.extractLsb' 0 64).truncate 32) vt.toLoRegTag = some ps' := by
      simpa [writeMemPartialSimd, truncate_extractLsb'_64 (by omega : 32 ≤ 64)] using hw
    obtain ⟨hcw, hkf, hag'⟩ := Arm64PartialFastState.writeMemPartial4_sound h hval hlo hloIds hw'
    rw [truncate_extractLsb'_64 (by omega : 32 ≤ 64)] at hkf hag'
    obtain ⟨hm, hi⟩ := writeMemPartial4_mmaps hw'
    exact ⟨hcw, hkf, hag', hm, hi⟩
  | D64 =>
    have hsv64 : sv.extractLsb' 0 64 = sv.truncate 64 := by
      simpa using truncate_extractLsb'_64 (by omega : 64 ≤ 64) sv
    have hav64 : av.extractLsb' 0 64 = av.truncate 64 := by
      simpa using truncate_extractLsb'_64 (by omega : 64 ≤ 64) av
    rw [hsv64, hav64] at hlo
    obtain ⟨hcw, hkf, hag'⟩ := Arm64PartialFastState.writeMemPartial8_sound h hval hlo hloIds hw
    obtain ⟨hm, hi⟩ := writeMemPartial8_mmaps hw
    exact ⟨hcw, hkf, hag', hm, hi⟩
  | Q128 =>
    obtain ⟨hcw, hkf, hag'⟩ := Arm64PartialFastState.writeMemPartial16_sound h hval hvt hids hw
    obtain ⟨hm, hi⟩ := writeMemPartial16_mmaps hw
    exact ⟨hcw, hkf, hag', hm, hi⟩

private theorem writeMemPartialSimd_guarded {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) {sz : Arm64.SimdMemSize} {ra : ResolvedAddr}
    (hval : ps.ResolvedAddrValid sz.bytes ra) {sv av : BitVec 128} {vt : VRegTag}
    (hw : writeMemPartialSimd ps ra sv vt sz = some ps') :
    ps'.guardedStatic = ps.guardedStatic ∧
    (∀ a, ps'.fs.mem.perm a = ps.fs.mem.perm a) ∧
    (GuardedStaticMapped ps →
      GuardedPreserved ps.guardedStatic s.mem (s.mem.writeSimdSized sz (ra.realEa ρ) av)) := by
  cases sz with
  | B8 => exact Arm64PartialFastState.writeMemPartial1_guarded h hval hw
  | H16 => exact Arm64PartialFastState.writeMemPartial2_guarded h hval hw
  | S32 => exact Arm64PartialFastState.writeMemPartial4_guarded h hval hw
  | D64 => exact Arm64PartialFastState.writeMemPartial8_guarded h hval hw
  | Q128 => exact Arm64PartialFastState.writeMemPartial16_guarded h hval hw

/-- Width-indexed GPR write with `SP` concreteness guard (`r = .sp` requires a concrete tag). -/
@[expose] def setRegWidthPartial (ps : Arm64PartialFastState) :
    Arm64.Width → Arm64.Reg → BitVec 64 → RegTag → Option Arm64PartialFastState
  | .W64, r, val, tag =>
    if r == .sp && !tag.isConc then none
    else some (ps.setReg64 r val tag)
  | .W32, r, val, tag =>
    if r == .sp && !tag.trunc32.isConc then none
    else some (ps.setReg32 r (val.truncate 32) tag)

private theorem regTag_eq_conc_of_isConc {t : RegTag} (h : t.isConc = true) : t = .conc := by
  cases t <;> simp [RegTag.isConc] at h ⊢

private theorem vregTag_eq_conc_of_isConc {t : VRegTag} (h : t.isConc = true) : t = .conc := by
  cases t <;> simp [VRegTag.isConc] at h ⊢

private theorem setRegWidthPartial_agrees {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) {w : Arm64.Width} {r : Arm64.Reg}
    {sv av : BitVec 64} {tag : RegTag}
    (htag : tag.agrees ρ sv av) (hids : tag.idsLt ps.nextMmapId)
    (hw : setRegWidthPartial ps w r sv tag = some ps') :
    ps'.Agrees ρ (s.writeReg w r av) ∧ ps'.nextMmapId = ps.nextMmapId := by
  cases w with
  | W64 =>
    dsimp only [setRegWidthPartial] at hw
    split at hw
    · cases hw
    · rename_i hok
      injection hw with hw; subst hw
      have hsp : r = .sp → tag = .conc := by
        intro hr; subst hr
        have hc : tag.isConc = true := by
          simpa [show (Arm64.Reg.sp == Arm64.Reg.sp) = true from rfl] using hok
        exact regTag_eq_conc_of_isConc hc
      refine ⟨Arm64PartialFastState.setReg64_agrees h r htag hids hsp, ?_⟩
      cases r with
      | gpr idx =>
        simp only [Arm64PartialFastState.setReg64, RegTag.force_eq, forceR32_eq]
        cases (idx == 31#5) <;> rfl
      | sp | xzr => rfl
  | W32 =>
    dsimp only [setRegWidthPartial] at hw
    split at hw
    · cases hw
    · rename_i hok
      injection hw with hw; subst hw
      have hsp : r = .sp → tag.trunc32 = .conc := by
        intro hr; subst hr
        have hc : tag.trunc32.isConc = true := by
          simpa [show (Arm64.Reg.sp == Arm64.Reg.sp) = true from rfl] using hok
        exact regTag_eq_conc_of_isConc hc
      refine ⟨Arm64PartialFastState.setReg64_agrees h r
        (RegTag.agrees_trunc32_zeroExtend htag)
        (Arm64PartialFastState.RegTag.idsLt_trunc32 hids) hsp, ?_⟩
      cases r with
      | gpr idx =>
        simp only [Arm64PartialFastState.setReg32, Arm64PartialFastState.setReg64,
          RegTag.force_eq, forceR32_eq]
        cases (idx == 31#5) <;> rfl
      | sp | xzr => rfl

private theorem setRegWidthPartial_same {ps ps' : Arm64PartialFastState} {w : Arm64.Width}
    {r : Arm64.Reg} {sv : BitVec 64} {tag : RegTag}
    (hw : setRegWidthPartial ps w r sv tag = some ps') :
    ps'.fs.mem = ps.fs.mem ∧ ps'.guardedStatic = ps.guardedStatic := by
  cases w with
  | W64 =>
    dsimp only [setRegWidthPartial] at hw
    split at hw
    · cases hw
    · injection hw with hw; subst hw; simp
  | W32 =>
    dsimp only [setRegWidthPartial] at hw
    split at hw
    · cases hw
    · injection hw with hw; subst hw; simp

/-- Sequential partial store of `k` SIMD registers (`vt, vt+1, ...`) of size `sz` starting at `ra`
    (shared by `DC ZVA`, `ST1` multi-structure, and `ST2`–`ST4` multi-structure). -/
@[expose] def storeSimdRegsPartial (sz : Arm64.SimdMemSize)
    (rdVal : BitVec 5 → BitVec 128) (rdTag : BitVec 5 → VRegTag) :
    Nat → BitVec 5 → ResolvedAddr → Arm64PartialFastState → Option Arm64PartialFastState
  | 0, _, _, ps => some ps
  | k + 1, vt, ra, ps =>
    optBind (writeMemPartialSimd ps ra (rdVal vt) (rdTag vt) sz) fun ps1 =>
      storeSimdRegsPartial sz rdVal rdTag k (vt + 1#5) (resolvedAddrAddOff sz.bytes ra) ps1

private theorem storeSimdRegsPartial_sound {ρ : Nat → BitVec 64} {sz : Arm64.SimdMemSize}
    {rdVal aRdVal : BitVec 5 → BitVec 128} {rdTag : BitVec 5 → VRegTag} :
    ∀ {k : Nat} {vt : BitVec 5} {ra : ResolvedAddr} {ps ps' : Arm64PartialFastState}
      {s : Arm64.State},
      ps.Agrees ρ s →
      ps.ResolvedAddrValid (k * sz.bytes) ra →
      (∀ v, (rdTag v).agrees ρ (rdVal v) (aRdVal v) ∧ (rdTag v).idsLt ps.nextMmapId) →
      storeSimdRegsPartial sz rdVal rdTag k vt ra ps = some ps' →
      s.mem.KeepsFrozen (Arm64.simdStoreRegs sz aRdVal k vt (ra.realEa ρ) s.mem) ∧
      ps'.Agrees ρ (s.setMem (Arm64.simdStoreRegs sz aRdVal k vt (ra.realEa ρ) s.mem)) ∧
      ps'.mmaps = ps.mmaps ∧
      ps'.nextMmapId = ps.nextMmapId
  | 0, _, _, _, _, _, h, _, _, hw => by
    injection hw with hw; subst hw
    exact ⟨keepsFrozen_refl _, h, rfl, rfl⟩
  | k + 1, vt, ra, ps, ps', s, h, hval, hrd, hw => by
    obtain ⟨ps1, h1, hrest⟩ := optBind_eq_some hw
    have hpos : 0 < sz.bytes := by cases sz <;> decide
    have hval0 : ps.ResolvedAddrValid sz.bytes ra := by
      have hle : 0 + sz.bytes ≤ (k + 1) * sz.bytes := by
        rw [Nat.zero_add, Nat.succ_mul]; exact Nat.le_add_left _ _
      have hsub := resolvedAddrValid_addOff h hval (k := 0) (subLen := sz.bytes) hle hpos
      cases ra <;> simpa [resolvedAddrAddOff] using hsub
    obtain ⟨_, hkf1, hag1, hm1, hids1⟩ :=
      writeMemPartialSimd_sound h hval0 (hrd vt).1 (hrd vt).2 h1
    cases k with
    | zero =>
      injection hrest with hrest; subst hrest
      exact ⟨hkf1, hag1, hm1, hids1⟩
    | succ k' =>
      have hposRest : 0 < (k' + 1) * sz.bytes := Nat.mul_pos (Nat.succ_pos _) hpos
      have hleRest : sz.bytes + (k' + 1) * sz.bytes ≤ (k' + 1 + 1) * sz.bytes := by
        rw [Nat.succ_mul (k' + 1), Nat.add_comm]; exact Nat.le_refl _
      have hvalRest : ps1.ResolvedAddrValid ((k' + 1) * sz.bytes) (resolvedAddrAddOff sz.bytes ra) :=
        resolvedAddrValid_of_mmaps_eq hm1.symm
          (resolvedAddrValid_addOff h hval (k := sz.bytes) (subLen := (k' + 1) * sz.bytes)
            hleRest hposRest)
      obtain ⟨hkf2, hag2, hm2, hids2⟩ :=
        storeSimdRegsPartial_sound hag1 hvalRest (fun v => ⟨(hrd v).1, hids1 ▸ (hrd v).2⟩) hrest
      simp only [Arm64.simdStoreRegs, resolvedAddrAddOff_realEa] at hkf2 hag2 ⊢
      exact ⟨keepsFrozen_trans hkf1 hkf2, hag2, hm2.trans hm1, hids2.trans hids1⟩

private theorem storeSimdRegsPartial_guarded {ρ : Nat → BitVec 64} {sz : Arm64.SimdMemSize}
    {rdVal aRdVal : BitVec 5 → BitVec 128} {rdTag : BitVec 5 → VRegTag} :
    ∀ {k : Nat} {vt : BitVec 5} {ra : ResolvedAddr} {ps ps' : Arm64PartialFastState}
      {s : Arm64.State},
      ps.Agrees ρ s →
      ps.ResolvedAddrValid (k * sz.bytes) ra →
      (∀ v, (rdTag v).agrees ρ (rdVal v) (aRdVal v) ∧ (rdTag v).idsLt ps.nextMmapId) →
      storeSimdRegsPartial sz rdVal rdTag k vt ra ps = some ps' →
      ps'.guardedStatic = ps.guardedStatic ∧
      (∀ a, ps'.fs.mem.perm a = ps.fs.mem.perm a) ∧
      (GuardedStaticMapped ps →
        GuardedPreserved ps.guardedStatic s.mem
          (Arm64.simdStoreRegs sz aRdVal k vt (ra.realEa ρ) s.mem))
  | 0, _, _, _, _, _, _, _, _, hw => by
    injection hw with hw; subst hw
    exact ⟨rfl, fun _ => rfl, fun _ => GuardedPreserved.refl _ _⟩
  | k + 1, vt, ra, ps, ps', s, h, hval, hrd, hw => by
    obtain ⟨ps1, h1, hrest⟩ := optBind_eq_some hw
    have hpos : 0 < sz.bytes := by cases sz <;> decide
    have hval0 : ps.ResolvedAddrValid sz.bytes ra := by
      have hle : 0 + sz.bytes ≤ (k + 1) * sz.bytes := by
        rw [Nat.zero_add, Nat.succ_mul]; exact Nat.le_add_left _ _
      have hsub := resolvedAddrValid_addOff h hval (k := 0) (subLen := sz.bytes) hle hpos
      cases ra <;> simpa [resolvedAddrAddOff] using hsub
    obtain ⟨_, _, hag1, hm1, hids1⟩ :=
      writeMemPartialSimd_sound h hval0 (hrd vt).1 (hrd vt).2 h1
    obtain ⟨hgs1, hperm1, hgp1⟩ :=
      writeMemPartialSimd_guarded h hval0 (av := aRdVal vt) h1
    cases k with
    | zero =>
      injection hrest with hrest; subst hrest
      exact ⟨hgs1, hperm1, hgp1⟩
    | succ k' =>
      have hposRest : 0 < (k' + 1) * sz.bytes := Nat.mul_pos (Nat.succ_pos _) hpos
      have hleRest : sz.bytes + (k' + 1) * sz.bytes ≤ (k' + 1 + 1) * sz.bytes := by
        rw [Nat.succ_mul (k' + 1), Nat.add_comm]; exact Nat.le_refl _
      have hvalRest : ps1.ResolvedAddrValid ((k' + 1) * sz.bytes) (resolvedAddrAddOff sz.bytes ra) :=
        resolvedAddrValid_of_mmaps_eq hm1.symm
          (resolvedAddrValid_addOff h hval (k := sz.bytes) (subLen := (k' + 1) * sz.bytes)
            hleRest hposRest)
      obtain ⟨hgs2, hperm2, hgp2⟩ :=
        storeSimdRegsPartial_guarded hag1 hvalRest (fun v => ⟨(hrd v).1, hids1 ▸ (hrd v).2⟩) hrest
      refine ⟨hgs2.trans hgs1, fun a => (hperm2 a).trans (hperm1 a), fun hgm => ?_⟩
      have hgm1 : GuardedStaticMapped ps1 :=
        guardedStaticMapped_of_same_perm hgs1 (fun a _ hm => by rw [hperm1 a]; exact hm) hgm
      have hp1 := hgp1 hgm
      have hp2 := hgp2 hgm1
      rw [hgs1] at hp2
      simp only [Arm64.simdStoreRegs, resolvedAddrAddOff_realEa] at hp2 ⊢
      exact GuardedPreserved.trans hp1 hp2

/-- Sequential partial load of `k` SIMD registers (`vt, vt+1, ...`) of size `sz` starting at `ra`
    (used by `LD1` multi-structure). -/
@[expose] def loadSimdRegsPartial (sz : Arm64.SimdMemSize) :
    Nat → BitVec 5 → ResolvedAddr → Arm64PartialFastState → Option Arm64PartialFastState
  | 0, _, _, ps => some ps
  | k + 1, vt, ra, ps =>
    optBind (readMemPartialSimd ps ra sz) fun p =>
      loadSimdRegsPartial sz k (vt + 1#5) (resolvedAddrAddOff sz.bytes ra) (ps.setVReg vt p.1 p.2)

private theorem loadSimdRegsPartial_sound {ρ : Nat → BitVec 64} {sz : Arm64.SimdMemSize} :
    ∀ {k : Nat} {vt : BitVec 5} {ra : ResolvedAddr} {ps ps' : Arm64PartialFastState}
      {s : Arm64.State},
      ps.Agrees ρ s →
      ps.ResolvedAddrValid (k * sz.bytes) ra →
      loadSimdRegsPartial sz k vt ra ps = some ps' →
      ps'.Agrees ρ (Arm64.simdLoadRegs sz s.mem k vt (ra.realEa ρ) s) ∧
      ps'.mmaps = ps.mmaps ∧
      ps'.nextMmapId = ps.nextMmapId
  | 0, _, _, _, _, _, h, _, hr => by
    injection hr with hr; subst hr
    exact ⟨h, rfl, rfl⟩
  | k + 1, vt, ra, ps, ps', s, h, hval, hr => by
    obtain ⟨⟨v, tag⟩, hr0, hrest⟩ := optBind_eq_some hr
    have hpos : 0 < sz.bytes := by cases sz <;> decide
    have hval0 : ps.ResolvedAddrValid sz.bytes ra := by
      have hle : 0 + sz.bytes ≤ (k + 1) * sz.bytes := by
        rw [Nat.zero_add, Nat.succ_mul]; exact Nat.le_add_left _ _
      have hsub := resolvedAddrValid_addOff h hval (k := 0) (subLen := sz.bytes) hle hpos
      cases ra <;> simpa [resolvedAddrAddOff] using hsub
    obtain ⟨_, hagv, hids⟩ := readMemPartialSimd_sound h hval0 hr0
    have hag1 := Arm64PartialFastState.setVReg_agrees h vt hagv hids
    have hm1 : (ps.setVReg vt v tag).mmaps = ps.mmaps := by
      simp [Arm64PartialFastState.setVReg, VRegTag.force_eq, forceR32_eq]
    have hids1 : (ps.setVReg vt v tag).nextMmapId = ps.nextMmapId := by
      simp [Arm64PartialFastState.setVReg, VRegTag.force_eq, forceR32_eq]
    cases k with
    | zero =>
      injection hrest with hrest; subst hrest
      exact ⟨hag1, hm1, hids1⟩
    | succ k' =>
      have hposRest : 0 < (k' + 1) * sz.bytes := Nat.mul_pos (Nat.succ_pos _) hpos
      have hleRest : sz.bytes + (k' + 1) * sz.bytes ≤ (k' + 1 + 1) * sz.bytes := by
        rw [Nat.succ_mul (k' + 1), Nat.add_comm]; exact Nat.le_refl _
      have hvalRest : (ps.setVReg vt v tag).ResolvedAddrValid ((k' + 1) * sz.bytes)
          (resolvedAddrAddOff sz.bytes ra) :=
        resolvedAddrValid_of_mmaps_eq hm1.symm
          (resolvedAddrValid_addOff h hval (k := sz.bytes) (subLen := (k' + 1) * sz.bytes)
            hleRest hposRest)
      obtain ⟨hag2, hm2, hids2⟩ := loadSimdRegsPartial_sound hag1 hvalRest hrest
      simp only [Arm64.simdLoadRegs, resolvedAddrAddOff_realEa] at hag2 ⊢
      exact ⟨hag2, hm2.trans hm1, hids2.trans hids1⟩

private theorem loadSimdRegsPartial_same {sz : Arm64.SimdMemSize} :
    ∀ {k : Nat} {vt : BitVec 5} {ra : ResolvedAddr} {ps ps' : Arm64PartialFastState},
      loadSimdRegsPartial sz k vt ra ps = some ps' →
      ps'.fs.mem = ps.fs.mem ∧ ps'.guardedStatic = ps.guardedStatic
  | 0, _, _, _, _, hr => by injection hr with hr; subst hr; exact ⟨rfl, rfl⟩
  | k + 1, vt, ra, ps, ps', hr => by
    obtain ⟨⟨v, tag⟩, _, hrest⟩ := optBind_eq_some hr
    obtain ⟨h1, h2⟩ := loadSimdRegsPartial_same hrest
    exact ⟨by simpa using h1, by simpa using h2⟩

private theorem simdLoadRegs_readReg64 (sz : Arm64.SimdMemSize) (m : AsmCore.Memory) :
    ∀ (k : Nat) (vt : BitVec 5) (ea : BitVec 64) (s : Arm64.State) (r : Arm64.Reg),
      (Arm64.simdLoadRegs sz m k vt ea s).readReg64 r = s.readReg64 r
  | 0, _, _, _, _ => rfl
  | k + 1, vt, ea, s, r => by
    simp only [Arm64.simdLoadRegs]
    exact simdLoadRegs_readReg64 sz m k (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes) _ r

private theorem simdLoadRegs_mem (sz : Arm64.SimdMemSize) (m : AsmCore.Memory) :
    ∀ (k : Nat) (vt : BitVec 5) (ea : BitVec 64) (s : Arm64.State),
      (Arm64.simdLoadRegs sz m k vt ea s).mem = s.mem
  | 0, _, _, _ => rfl
  | k + 1, vt, ea, s => by
    simp only [Arm64.simdLoadRegs]
    exact simdLoadRegs_mem sz m k (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes) _

/-- Post-index base register writeback + PC advance for SIMD structure loads/stores. -/
@[expose] def applySimdPostIdx (ps : Arm64PartialFastState) (postIdx : Bool)
    (rn : Arm64.Reg) (baseVal : BitVec 64) (baseTag : RegTag)
    (rm : BitVec 5) (total : Nat) : Option Arm64PartialFastState :=
  if !postIdx then some ps.advancePc
  else if rm == 31#5 then
    let inc := BitVec.ofNat 64 total
    let newTag := baseTag.addOff inc
    if rn == .sp && !newTag.isConc then none
    else some ((ps.setReg64 rn (baseVal + inc) newTag).advancePc)
  else
    let incReg := Arm64.Reg.fromZRBits rm
    if !(ps.getGprTag incReg).isConc then none
    else
      let inc := ps.fs.readReg64 incReg
      let newTag := baseTag.addOff inc
      if rn == .sp && !newTag.isConc then none
      else some ((ps.setReg64 rn (baseVal + inc) newTag).advancePc)

private theorem regTag_idsLt_addOff {n : Nat} {delta : BitVec 64} {t : RegTag} (h : t.idsLt n) :
    (t.addOff delta).idsLt n := by
  cases t with
  | conc | unknown | bytes _ => trivial
  | relPtr _ _ | negRelPtr _ _ => exact h

private theorem applySimdPostIdx_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} {m0 : AsmCore.Memory}
    (h : ps.Agrees ρ s) (hkf : m0.KeepsFrozen s.mem)
    {postIdx : Bool} {rn : Arm64.Reg}
    {baseVal actualBase incRegVal : BitVec 64} {baseTag : RegTag} {rm : BitVec 5} {total : Nat}
    (hincEq : incRegVal = s.readReg64 (Arm64.Reg.fromZRBits rm))
    (hb : baseTag.agrees ρ baseVal actualBase) (hbIds : baseTag.idsLt ps.nextMmapId)
    (hstep : applySimdPostIdx ps postIdx rn baseVal baseTag rm total = some ps') :
    let sFinal :=
      if postIdx then
        let inc := if rm == 31#5 then BitVec.ofNat 64 total else incRegVal
        (s.writeReg64 rn (actualBase + inc)).advancePC
      else s.advancePC
    ps'.Agrees ρ sFinal ∧ m0.KeepsFrozen sFinal.mem := by
  refine ⟨?_, by cases postIdx <;> exact hkf⟩
  unfold applySimdPostIdx at hstep
  cases postIdx with
  | false =>
    simp only [Bool.not_false, ↓reduceIte, Option.some.injEq] at hstep
    subst hstep
    exact Arm64PartialFastState.advancePc_agrees h
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
    by_cases h31 : rm == 31#5
    · simp only [h31, ↓reduceIte] at hstep ⊢
      split at hstep
      · cases hstep
      · rename_i hok
        injection hstep with hstep; subst hstep
        apply Arm64PartialFastState.advancePc_agrees
        apply Arm64PartialFastState.setReg64_agrees h rn
          (RegTag.agrees_addOff hb) (regTag_idsLt_addOff hbIds)
        intro hsp; subst hsp
        exact regTag_eq_conc_of_isConc (by simpa [show (Arm64.Reg.sp == Arm64.Reg.sp) = true from rfl] using hok)
    · simp only [h31, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
      split at hstep
      · cases hstep
      · rename_i hinc
        split at hstep
        · cases hstep
        · rename_i hok
          injection hstep with hstep; subst hstep
          have hc : ps.getGprTag (Arm64.Reg.fromZRBits rm) = .conc :=
            regTag_eq_conc_of_isConc (by simpa using hinc)
          have heq : incRegVal = ps.fs.readReg64 (Arm64.Reg.fromZRBits rm) :=
            hincEq.trans (h.readReg64_eq_of_conc hc)
          rw [heq]
          apply Arm64PartialFastState.advancePc_agrees
          apply Arm64PartialFastState.setReg64_agrees h rn
            (RegTag.agrees_addOff hb) (regTag_idsLt_addOff hbIds)
          intro hsp; subst hsp
          exact regTag_eq_conc_of_isConc (by simpa [show (Arm64.Reg.sp == Arm64.Reg.sp) = true from rfl] using hok)

private theorem applySimdPostIdx_same {ps ps' : Arm64PartialFastState} {postIdx : Bool}
    {rn : Arm64.Reg} {baseVal : BitVec 64} {baseTag : RegTag} {rm : BitVec 5} {total : Nat}
    (hstep : applySimdPostIdx ps postIdx rn baseVal baseTag rm total = some ps') :
    ps'.fs.mem = ps.fs.mem ∧ ps'.guardedStatic = ps.guardedStatic := by
  unfold applySimdPostIdx at hstep
  refine fb_ite_opt_same (fun h => by injection h with h'; subst h'; simp) (fun h => ?_) hstep
  refine fb_ite_opt_same (fun h => ?_) (fun h => ?_) h
  · dsimp only at h
    exact fb_ite_opt_same (fun h => by cases h)
      (fun h => by injection h with h'; subst h'; simp) h
  · dsimp only at h
    refine fb_ite_opt_same (fun h => by cases h) (fun h => ?_) h
    exact fb_ite_opt_same (fun h => by cases h)
      (fun h => by injection h with h'; subst h'; simp) h

private theorem guarded_of_same_mem {ps ps' : Arm64PartialFastState} {s s' : Arm64.State}
    (hgs : ps'.guardedStatic = ps.guardedStatic)
    (hperm : ∀ a, ps'.fs.mem.perm a = ps.fs.mem.perm a)
    (hmem : s'.mem = s.mem) :
    ps'.guardedStatic = ps.guardedStatic ∧
    (GuardedStaticMapped ps →
      GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem) :=
  ⟨hgs, fun hgm =>
    ⟨guardedStaticMapped_of_same_perm hgs (fun a _ hm => by rw [hperm a]; exact hm) hgm,
     GuardedPreserved.of_eq hmem⟩⟩

private theorem guarded_of_write_post {ps0 ps1 ps' : Arm64PartialFastState}
    {m0 m1 : AsmCore.Memory} {s' : Arm64.State}
    (hgs1 : ps1.guardedStatic = ps0.guardedStatic)
    (hperm1 : ∀ a, ps1.fs.mem.perm a = ps0.fs.mem.perm a)
    (hgp1 : GuardedStaticMapped ps0 → GuardedPreserved ps0.guardedStatic m0 m1)
    (hsame : ps'.fs.mem = ps1.fs.mem ∧ ps'.guardedStatic = ps1.guardedStatic)
    (hmem : s'.mem = m1) :
    ps'.guardedStatic = ps0.guardedStatic ∧
    (GuardedStaticMapped ps0 →
      GuardedStaticMapped ps' ∧ GuardedPreserved ps0.guardedStatic m0 s'.mem) :=
  ⟨hsame.2.trans hgs1, fun hgm =>
    ⟨guardedStaticMapped_of_same_perm (hsame.2.trans hgs1)
      (fun a _ hm => by rw [hsame.1, hperm1 a]; exact hm) hgm,
     hmem ▸ hgp1 hgm⟩⟩

private theorem guarded_write_trans {ps0 ps1 ps2 : Arm64PartialFastState}
    {m0 m1 m2 : AsmCore.Memory}
    (hgs1 : ps1.guardedStatic = ps0.guardedStatic)
    (hperm1 : ∀ a, ps1.fs.mem.perm a = ps0.fs.mem.perm a)
    (hgp1 : GuardedStaticMapped ps0 → GuardedPreserved ps0.guardedStatic m0 m1)
    (hgs2 : ps2.guardedStatic = ps1.guardedStatic)
    (hperm2 : ∀ a, ps2.fs.mem.perm a = ps1.fs.mem.perm a)
    (hgp2 : GuardedStaticMapped ps1 → GuardedPreserved ps1.guardedStatic m1 m2) :
    ps2.guardedStatic = ps0.guardedStatic ∧
    (∀ a, ps2.fs.mem.perm a = ps0.fs.mem.perm a) ∧
    (GuardedStaticMapped ps0 → GuardedPreserved ps0.guardedStatic m0 m2) :=
  ⟨hgs2.trans hgs1, fun a => (hperm2 a).trans (hperm1 a), fun hgm => by
    have hgm1 : GuardedStaticMapped ps1 :=
      guardedStaticMapped_of_same_perm hgs1 (fun a _ hm => by rw [hperm1 a]; exact hm) hgm
    have hp2 := hgp2 hgm1
    rw [hgs1] at hp2
    exact GuardedPreserved.trans (hgp1 hgm) hp2⟩

private theorem applySimdPostIdx_guarded_sound {ρ : Nat → BitVec 64}
    {ps0 ps ps' : Arm64PartialFastState} {s : Arm64.State} {m0 : AsmCore.Memory}
    (h : ps.Agrees ρ s) (hkf : m0.KeepsFrozen s.mem)
    (hgs : ps.guardedStatic = ps0.guardedStatic)
    (hperm : ∀ a, ps.fs.mem.perm a = ps0.fs.mem.perm a)
    (hgp : GuardedStaticMapped ps0 → GuardedPreserved ps0.guardedStatic m0 s.mem)
    {postIdx : Bool} {rn : Arm64.Reg}
    {baseVal actualBase incRegVal : BitVec 64} {baseTag : RegTag} {rm : BitVec 5} {total : Nat}
    (hincEq : incRegVal = s.readReg64 (Arm64.Reg.fromZRBits rm))
    (hb : baseTag.agrees ρ baseVal actualBase) (hbIds : baseTag.idsLt ps.nextMmapId)
    (hstep : applySimdPostIdx ps postIdx rn baseVal baseTag rm total = some ps') :
    let sFinal :=
      if postIdx then
        let inc := if rm == 31#5 then BitVec.ofNat 64 total else incRegVal
        (s.writeReg64 rn (actualBase + inc)).advancePC
      else s.advancePC
    ps'.Agrees ρ sFinal ∧ m0.KeepsFrozen sFinal.mem ∧
    ps'.guardedStatic = ps0.guardedStatic ∧
    (GuardedStaticMapped ps0 →
      GuardedStaticMapped ps' ∧ GuardedPreserved ps0.guardedStatic m0 sFinal.mem) := by
  obtain ⟨hag', hkf'⟩ := applySimdPostIdx_sound h hkf hincEq hb hbIds hstep
  have hsame := applySimdPostIdx_same hstep
  have hmem : (if postIdx then
        let inc := if rm == 31#5 then BitVec.ofNat 64 total else incRegVal
        (s.writeReg64 rn (actualBase + inc)).advancePC
      else s.advancePC).mem = s.mem := by cases postIdx <;> rfl
  obtain ⟨hgs', hgm'⟩ := guarded_of_write_post hgs hperm hgp hsame hmem
  exact ⟨hag', hkf', hgs', hgm'⟩

private theorem mem_write8_perm (m : AsmCore.Memory) (a0 a : BitVec 64) (v : BitVec 8) :
    (m.write8 a0 v).perm a = m.perm a := by
  unfold AsmCore.Mem.write8 AsmCore.Mem.perm
  by_cases heq : a = a0
  · subst heq
    cases hc : m.cells a with
    | none => simp
    | some cb => rcases cb with ⟨_ | ⟨p, vm⟩, b⟩ <;> simp
  · simp [heq]

private theorem mem_write16_perm (m : AsmCore.Memory) (a0 a : BitVec 64) (v : BitVec 16) :
    (m.write16 a0 v).perm a = m.perm a := by
  simp [AsmCore.Mem.write16, mem_write8_perm]

private theorem mem_write32_perm (m : AsmCore.Memory) (a0 a : BitVec 64) (v : BitVec 32) :
    (m.write32 a0 v).perm a = m.perm a := by
  simp [AsmCore.Mem.write32, mem_write8_perm]

private theorem mem_write64_perm (m : AsmCore.Memory) (a0 a : BitVec 64) (v : BitVec 64) :
    (m.write64 a0 v).perm a = m.perm a := by
  simp [AsmCore.Mem.write64, mem_write8_perm]

private theorem mem_write128_perm (m : AsmCore.Memory) (a0 a : BitVec 64) (v : BitVec 128) :
    (m.write128 a0 v).perm a = m.perm a := by
  simp [AsmCore.Mem.write128, mem_write64_perm]

private theorem mem_allPerm_congr {m1 m2 : AsmCore.Memory}
    (hp : ∀ a, m1.perm a = m2.perm a) (p : Option AsmCore.Perm → Bool) (a : BitVec 64) :
    ∀ n : Nat, m1.allPerm p a n = m2.allPerm p a n
  | 0 => rfl
  | n + 1 => by simp [AsmCore.Mem.allPerm, hp a, mem_allPerm_congr hp p (a + 1#64) n]

private theorem mem_writeSized_canWrite (m : AsmCore.Memory) (sz : Arm64.MemWidth)
    (a0 a : BitVec 64) (v : BitVec 64) (n : Nat) :
    (m.writeSized sz a0 v).canWrite a n = m.canWrite a n := by
  apply mem_allPerm_congr
  intro x
  cases sz <;> simp [AsmCore.Mem.writeSized, mem_write8_perm, mem_write16_perm,
    mem_write32_perm, mem_write64_perm]

private theorem mem_writeSimdSized_canWrite (m : AsmCore.Memory) (sz : Arm64.SimdMemSize)
    (a0 a : BitVec 64) (v : BitVec 128) (n : Nat) :
    (m.writeSimdSized sz a0 v).canWrite a n = m.canWrite a n := by
  apply mem_allPerm_congr
  intro x
  cases sz <;> simp [AsmCore.Mem.writeSimdSized, mem_write8_perm, mem_write16_perm,
    mem_write32_perm, mem_write64_perm, mem_write128_perm]

/-- Register write width corresponding to a memory access width (`X64 ↦ W64`, others `↦ W32`). -/
@[expose] def memWidthToRegWidth : Arm64.MemWidth → Arm64.Width
  | .X64 => .W64
  | _    => .W32

/-- Pair memory access width for `LDNP`/`STNP` (`X64 ↦ X64`, others `↦ W32`). -/
@[expose] def ldnpMemWidth : Arm64.MemWidth → Arm64.MemWidth
  | .X64 => .X64
  | _    => .W32

/-! ## 4. Tier 2.5 — Partial-State-Aware Atomics, Exclusives, RCpc, & `DC ZVA` -/

/-- Shared partial evaluator for naturally-aligned single-register atomic/exclusive loads
    (`LDAR*`, `LDXR*`/`LDAXR*`, `LDAPR*`). -/
@[expose] def evalAlignedLoadPartial (ps : Arm64PartialFastState) (sz : Arm64.MemWidth)
    (rn rt : Arm64.Reg) : Option Arm64PartialFastState :=
  if !checkRegSPAlignedFast ps rn then
    some (ps.setStatus (.Exception "SP alignment fault"))
  else
    optBind (ps.resolveAddr (ps.fs.readReg64 rn) (ps.getGprTag rn) 0#64 sz.bytes) fun ra =>
      if !sz.isAligned ra.shadowEa then
        some (ps.setStatus (.Exception "alignment fault"))
      else
        optBind (readMemPartialSized ps ra sz) fun p =>
          optBind (setRegWidthPartial ps (memWidthToRegWidth sz) rt p.1 p.2) fun ps1 =>
            some ps1.advancePc

/-- Shared partial evaluator for naturally-aligned single-register atomic stores (`STLR*`). -/
@[expose] def evalAlignedStorePartial (ps : Arm64PartialFastState) (sz : Arm64.MemWidth)
    (rn rt : Arm64.Reg) : Option Arm64PartialFastState :=
  if !checkRegSPAlignedFast ps rn then
    some (ps.setStatus (.Exception "SP alignment fault"))
  else
    optBind (ps.resolveAddr (ps.fs.readReg64 rn) (ps.getGprTag rn) 0#64 sz.bytes) fun ra =>
      if !sz.isAligned ra.shadowEa then
        some (ps.setStatus (.Exception "alignment fault"))
      else
        optBind (writeMemPartialSized ps ra (ps.fs.readReg64 rt) (ps.getGprTag rt) sz) fun ps1 =>
          some ps1.advancePc

/-- Truncate a 64-bit register value to `sz` bytes (zero-extended) for `CAS` comparison. -/
@[expose] def maskCasExpected (val : BitVec 64) : Arm64.MemWidth → BitVec 64
  | .B8  => (val.truncate 8).zeroExtend 64
  | .H16 => (val.truncate 16).zeroExtend 64
  | .W32 => (val.truncate 32).zeroExtend 64
  | .X64 => val

/-- Sign-extend a zero-extended `sz`-byte value in `BitVec 64` for signed `LDAPURS*`. -/
@[expose] def signExtendFromMemWidth (val : BitVec 64) : Arm64.MemWidth → BitVec 64
  | .B8  => (val.truncate 8).signExtend 64
  | .H16 => (val.truncate 16).signExtend 64
  | .W32 => (val.truncate 32).signExtend 64
  | .X64 => val

/-- Tier 2.5 partial evaluator for all 11 atomic, exclusive, RCpc, and `DC ZVA` instructions.
    Operates directly through `resolveAddr` and `readMemPartial*`/`writeMemPartial*`, supporting
    active relocatable `mmap` regions and `.relPtr` addresses. -/
@[expose] def evalAtomicPartial (ps : Arm64PartialFastState) :
    Arm64.Instr → Option Arm64PartialFastState
  | .ldarStlr sz isLoad rn rt =>
    if isLoad then evalAlignedLoadPartial ps sz rn rt
    else evalAlignedStorePartial ps sz rn rt
  | .ldxr sz _ rn rt =>
    evalAlignedLoadPartial ps sz rn rt
  | .ldapr sz rn rt =>
    evalAlignedLoadPartial ps sz rn rt
  | .stxr sz _ rs rn rt =>
    if !checkRegSPAlignedFast ps rn then
      some (ps.setStatus (.Exception "SP alignment fault"))
    else
      optBind (ps.resolveAddr (ps.fs.readReg64 rn) (ps.getGprTag rn) 0#64 sz.bytes) fun ra =>
        if !sz.isAligned ra.shadowEa then
          some (ps.setStatus (.Exception "alignment fault"))
        else if ps.fs.exclFails.headD false then
          if ps.fs.mem.fastCanWrite ra.shadowEa sz.bytes then
            some ((ps.stepExclOracle.setReg64Conc rs 1#64).advancePc)
          else none
        else
          optBind (writeMemPartialSized ps ra (ps.fs.readReg64 rt) (ps.getGprTag rt) sz) fun ps1 =>
            some ((ps1.stepExclOracle.setReg64Conc rs 0#64).advancePc)
  | .ldxp sz _ rn rt rt2 =>
    if !checkRegSPAlignedFast ps rn then
      some (ps.setStatus (.Exception "SP alignment fault"))
    else
      optBind (ps.resolveAddr (ps.fs.readReg64 rn) (ps.getGprTag rn) 0#64 (2 * sz.bytes)) fun ra =>
        let step : BitVec 64 := BitVec.ofNat 64 sz.bytes
        if (ra.shadowEa &&& (step + step - 1#64)) != 0#64 then
          some (ps.setStatus (.Exception "alignment fault"))
        else if !ps.fs.mem.fastCanRead ra.shadowEa (2 * sz.bytes) then none
        else
          optBind (readMemPartialSized ps ra sz) fun p1 =>
            optBind (readMemPartialSized ps (resolvedAddrAddOff sz.bytes ra) sz) fun p2 =>
              let w := memWidthToRegWidth sz
              optBind (setRegWidthPartial ps w rt p1.1 p1.2) fun ps1 =>
                optBind (setRegWidthPartial ps1 w rt2 p2.1 p2.2) fun ps2 =>
                  some ps2.advancePc
  | .stxp sz _ rs rn rt rt2 =>
    if !checkRegSPAlignedFast ps rn then
      some (ps.setStatus (.Exception "SP alignment fault"))
    else
      optBind (ps.resolveAddr (ps.fs.readReg64 rn) (ps.getGprTag rn) 0#64 (2 * sz.bytes)) fun ra =>
        let step : BitVec 64 := BitVec.ofNat 64 sz.bytes
        if (ra.shadowEa &&& (step + step - 1#64)) != 0#64 then
          some (ps.setStatus (.Exception "alignment fault"))
        else if !ps.fs.mem.fastCanWrite ra.shadowEa (2 * sz.bytes) then none
        else if ps.fs.exclFails.headD false then
          some ((ps.stepExclOracle.setReg64Conc rs 1#64).advancePc)
        else
          optBind (writeMemPartialSized ps ra (ps.fs.readReg64 rt) (ps.getGprTag rt) sz) fun ps1 =>
            optBind (writeMemPartialSized ps1 (resolvedAddrAddOff sz.bytes ra)
                (ps.fs.readReg64 rt2) (ps.getGprTag rt2) sz) fun ps2 =>
              some ((ps2.stepExclOracle.setReg64Conc rs 0#64).advancePc)
  | .cas sz _ _ rs rn rt =>
    if !checkRegSPAlignedFast ps rn then
      some (ps.setStatus (.Exception "SP alignment fault"))
    else
      optBind (ps.resolveAddr (ps.fs.readReg64 rn) (ps.getGprTag rn) 0#64 sz.bytes) fun ra =>
        if !sz.isAligned ra.shadowEa then
          some (ps.setStatus (.Exception "alignment fault"))
        else if !ps.fs.mem.fastCanWrite ra.shadowEa sz.bytes then none
        else
          optBind (readMemPartialSized ps ra sz) fun pOld =>
            if !((ps.getGprTag rs).isConc && pOld.2.isConc) then none
            else
              let expected := maskCasExpected (ps.fs.readReg64 rs) sz
              let w := memWidthToRegWidth sz
              if pOld.1 == expected then
                optBind (writeMemPartialSized ps ra (ps.fs.readReg64 rt) (ps.getGprTag rt) sz) fun ps1 =>
                  optBind (setRegWidthPartial ps1 w rs pOld.1 .conc) fun ps2 =>
                    some ps2.advancePc
              else
                optBind (setRegWidthPartial ps w rs pOld.1 .conc) fun ps1 =>
                  some ps1.advancePc
  | .casp sz _ _ rs rs2 rn rt rt2 =>
    if !checkRegSPAlignedFast ps rn then
      some (ps.setStatus (.Exception "SP alignment fault"))
    else
      optBind (ps.resolveAddr (ps.fs.readReg64 rn) (ps.getGprTag rn) 0#64 (2 * sz.bytes)) fun ra =>
        let step : BitVec 64 := BitVec.ofNat 64 sz.bytes
        if (ra.shadowEa &&& (step + step - 1#64)) != 0#64 then
          some (ps.setStatus (.Exception "alignment fault"))
        else if !(ps.fs.mem.fastCanRead ra.shadowEa (2 * sz.bytes) &&
                  ps.fs.mem.fastCanWrite ra.shadowEa (2 * sz.bytes)) then none
        else
          optBind (readMemPartialSized ps ra sz) fun p1 =>
            optBind (readMemPartialSized ps (resolvedAddrAddOff sz.bytes ra) sz) fun p2 =>
              if !((ps.getGprTag rs).isConc && (ps.getGprTag rs2).isConc &&
                   p1.2.isConc && p2.2.isConc) then none
              else
                let w := memWidthToRegWidth sz
                let cmp := (p1.1 == ps.fs.readReg w rs) && (p2.1 == ps.fs.readReg w rs2)
                if cmp then
                  optBind (writeMemPartialSized ps ra (ps.fs.readReg64 rt) (ps.getGprTag rt) sz) fun ps1 =>
                    optBind (writeMemPartialSized ps1 (resolvedAddrAddOff sz.bytes ra)
                        (ps.fs.readReg64 rt2) (ps.getGprTag rt2) sz) fun ps2 =>
                      optBind (setRegWidthPartial ps2 w rs p1.1 .conc) fun ps3 =>
                        optBind (setRegWidthPartial ps3 w rs2 p2.1 .conc) fun ps4 =>
                          some ps4.advancePc
                else
                  optBind (setRegWidthPartial ps w rs p1.1 .conc) fun ps1 =>
                    optBind (setRegWidthPartial ps1 w rs2 p2.1 .conc) fun ps2 =>
                      some ps2.advancePc
  | .atomicRmw op sz _ _ rs rn rt =>
    if !checkRegSPAlignedFast ps rn then
      some (ps.setStatus (.Exception "SP alignment fault"))
    else
      optBind (ps.resolveAddr (ps.fs.readReg64 rn) (ps.getGprTag rn) 0#64 sz.bytes) fun ra =>
        if !sz.isAligned ra.shadowEa then
          some (ps.setStatus (.Exception "alignment fault"))
        else
          optBind (readMemPartialSized ps ra sz) fun pOld =>
            if !((ps.getGprTag rs).isConc && pOld.2.isConc) then none
            else
              let newVal := Arm64.evalAtomicOp op sz pOld.1 (ps.fs.readReg64 rs)
              let w := memWidthToRegWidth sz
              optBind (writeMemPartialSized ps ra newVal .conc sz) fun ps1 =>
                optBind (setRegWidthPartial ps1 w rt pOld.1 .conc) fun ps2 =>
                  some ps2.advancePc
  | .ldapurStlur sz opc rn rt offset =>
    if !checkRegSPAlignedFast ps rn then
      some (ps.setStatus (.Exception "SP alignment fault"))
    else
      optBind (ps.resolveAddr (ps.fs.readReg64 rn) (ps.getGprTag rn) offset sz.bytes) fun ra =>
        if !sz.isAligned ra.shadowEa then
          some (ps.setStatus (.Exception "alignment fault"))
        else if opc == 0#2 then
          optBind (writeMemPartialSized ps ra (ps.fs.readReg64 rt) (ps.getGprTag rt) sz) fun ps1 =>
            some ps1.advancePc
        else
          optBind (readMemPartialSized ps ra sz) fun p =>
            if opc == 1#2 then
              let w := memWidthToRegWidth sz
              optBind (setRegWidthPartial ps w rt p.1 p.2) fun ps1 =>
                some ps1.advancePc
            else if !p.2.isConc then none
            else
              let sext := signExtendFromMemWidth p.1 sz
              let w : Arm64.Width := if opc == 2#2 then .W64 else .W32
              optBind (setRegWidthPartial ps w rt sext .conc) fun ps1 =>
                some ps1.advancePc
  | .dcZva rt =>
    let baseVal := ps.fs.readReg64 rt
    let baseTag := ps.getGprTag rt
    let eaVal := baseVal &&& ~~~63#64
    let eaTag := baseTag.andImm (~~~63#64)
    optBind (ps.resolvePtr eaVal eaTag 64) fun ra =>
      if !ps.fs.mem.fastCanWrite ra.shadowEa 64 then none
      else
        optBind (storeSimdRegsPartial .Q128 (fun _ => 0#128) (fun _ => .conc) 4 0#5 ra ps) fun ps1 =>
          some ps1.advancePc
  | _ => none

private theorem evalAlignedLoadPartial_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State} {sz : Arm64.MemWidth} {rn rt : Arm64.Reg}
    (hag : ps.Agrees ρ s)
    (hstep : evalAlignedLoadPartial ps sz rn rt = some ps') :
    let s' :=
      if !Arm64.checkRegSPAligned s rn then
        s.setStatus (.Exception "SP alignment fault")
      else
        let ea := s.readReg64 rn
        if !sz.isAligned ea then
          s.setStatus (.Exception "alignment fault")
        else if !s.mem.canRead ea sz.bytes then
          s.setStatus (.Exception "permission fault")
        else
          (s.writeReg (memWidthToRegWidth sz) rt (s.mem.readSized sz false ea)).advancePC
    ps'.Agrees ρ s' ∧ s.mem.KeepsFrozen s'.mem ∧
    ps'.guardedStatic = ps.guardedStatic ∧
    (GuardedStaticMapped ps →
      GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem) := by
  unfold evalAlignedLoadPartial at hstep
  rw [checkRegSPAlignedFast_eq hag rn] at hstep
  by_cases hsp : Arm64.checkRegSPAligned s rn
  · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
    obtain ⟨ra, hra, hstep⟩ := optBind_eq_some hstep
    obtain ⟨_, hre, hval⟩ := Arm64PartialFastState.resolveAddr_sound hra (hag.readReg64_agrees rn)
    simp only [BitVec.add_zero] at hre
    rw [← hre, resolvedAddr_isAligned_eq hag hval sz]
    by_cases hal : sz.isAligned ra.shadowEa
    · simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
      obtain ⟨⟨v, t⟩, hr, hstep⟩ := optBind_eq_some hstep
      obtain ⟨ps1, hw, hstep⟩ := optBind_eq_some hstep
      injection hstep with hstep; subst hstep
      obtain ⟨hcr, htv, hids⟩ := readMemPartialSized_sound hag hval hr
      obtain ⟨hfm, hgs⟩ := setRegWidthPartial_same hw
      simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨Arm64PartialFastState.advancePc_agrees (setRegWidthPartial_agrees hag htv hids hw).1,
        keepsFrozen_refl _, guarded_of_same_mem (by simpa using hgs) (fun _ => by simp [hfm]) rfl⟩
    · simp only [hal, Bool.not_false, ↓reduceIte, Option.some.injEq] at hstep ⊢
      subst hstep
      exact ⟨Arm64PartialFastState.setStatus_agrees hag _, keepsFrozen_refl _,
        guarded_of_same_mem rfl (fun _ => rfl) rfl⟩
  · simp only [hsp, Bool.not_false, ↓reduceIte, Option.some.injEq] at hstep ⊢
    subst hstep
    exact ⟨Arm64PartialFastState.setStatus_agrees hag _, keepsFrozen_refl _,
      guarded_of_same_mem rfl (fun _ => rfl) rfl⟩

private theorem evalAlignedStorePartial_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State} {sz : Arm64.MemWidth} {rn rt : Arm64.Reg}
    (hag : ps.Agrees ρ s)
    (hstep : evalAlignedStorePartial ps sz rn rt = some ps') :
    let s' :=
      if !Arm64.checkRegSPAligned s rn then
        s.setStatus (.Exception "SP alignment fault")
      else
        let ea := s.readReg64 rn
        if !sz.isAligned ea then
          s.setStatus (.Exception "alignment fault")
        else if !s.mem.canWrite ea sz.bytes then
          s.setStatus (.Exception "permission fault")
        else
          (s.setMem (s.mem.writeSized sz ea (s.readReg64 rt))).advancePC
    ps'.Agrees ρ s' ∧ s.mem.KeepsFrozen s'.mem ∧
    ps'.guardedStatic = ps.guardedStatic ∧
    (GuardedStaticMapped ps →
      GuardedStaticMapped ps' ∧ GuardedPreserved ps.guardedStatic s.mem s'.mem) := by
  unfold evalAlignedStorePartial at hstep
  rw [checkRegSPAlignedFast_eq hag rn] at hstep
  by_cases hsp : Arm64.checkRegSPAligned s rn
  · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
    obtain ⟨ra, hra, hstep⟩ := optBind_eq_some hstep
    obtain ⟨_, hre, hval⟩ := Arm64PartialFastState.resolveAddr_sound hra (hag.readReg64_agrees rn)
    simp only [BitVec.add_zero] at hre
    rw [← hre, resolvedAddr_isAligned_eq hag hval sz]
    by_cases hal : sz.isAligned ra.shadowEa
    · simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
      obtain ⟨ps1, hw, hstep⟩ := optBind_eq_some hstep
      injection hstep with hstep; subst hstep
      obtain ⟨hcw, hkf, hag1, _, _⟩ :=
        writeMemPartialSized_sound hag hval (hag.readReg64_agrees rt) (hag.readReg64_idsLt rt) hw
      obtain ⟨hgs1, hperm1, hgp1⟩ := writeMemPartialSized_guarded hag hval (av := s.readReg64 rt) hw
      simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨Arm64PartialFastState.advancePc_agrees hag1, hkf,
        guarded_of_write_post hgs1 hperm1 hgp1 ⟨rfl, rfl⟩ rfl⟩
    · simp only [hal, Bool.not_false, ↓reduceIte, Option.some.injEq] at hstep ⊢
      subst hstep
      exact ⟨Arm64PartialFastState.setStatus_agrees hag _, keepsFrozen_refl _,
        guarded_of_same_mem rfl (fun _ => rfl) rfl⟩
  · simp only [hsp, Bool.not_false, ↓reduceIte, Option.some.injEq] at hstep ⊢
    subst hstep
    exact ⟨Arm64PartialFastState.setStatus_agrees hag _, keepsFrozen_refl _,
      guarded_of_same_mem rfl (fun _ => rfl) rfl⟩

private theorem readReg_eq_of_conc {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) (w : Arm64.Width) {r : Arm64.Reg}
    (hc : ps.getGprTag r = .conc) :
    s.readReg w r = ps.fs.readReg w r := by
  have hr := h.readReg64_eq_of_conc hc
  cases w <;> simp [Arm64.CpuState.readReg, Arm64.CpuState.readReg32,
    Arm64FastState.readReg, Arm64FastState.readReg32, hr]

private theorem signExtendFromMemWidth_eq (m : AsmCore.Memory) (ea : BitVec 64)
    (sz : Arm64.MemWidth) :
    signExtendFromMemWidth (m.readSized sz false ea) sz = m.readSized sz true ea := by
  cases sz with
  | B8 =>
    simp only [signExtendFromMemWidth, AsmCore.Mem.readSized, Bool.false_eq_true, ↓reduceIte]
    congr 1; apply BitVec.eq_of_toNat_eq; simp
  | H16 =>
    simp only [signExtendFromMemWidth, AsmCore.Mem.readSized, Bool.false_eq_true, ↓reduceIte]
    congr 1; apply BitVec.eq_of_toNat_eq; simp
  | W32 =>
    simp only [signExtendFromMemWidth, AsmCore.Mem.readSized, Bool.false_eq_true, ↓reduceIte]
    congr 1; apply BitVec.eq_of_toNat_eq; simp
  | X64 => rfl

/-- Guarded soundness of Tier 2.5 partial atomic/exclusive/RCpc/`DC ZVA` evaluation. -/
theorem evalAtomicPartial_guarded_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} {inst : Arm64.Instr}
    (hag : ps.Agrees ρ s)
    (hstep : evalAtomicPartial ps inst = some ps') :
    ps'.Agrees ρ (Arm64.execInstPure inst s) ∧
    s.mem.KeepsFrozen (Arm64.execInstPure inst s).mem ∧
    inst ≠ .system false 0#16 ∧
    ps'.guardedStatic = ps.guardedStatic ∧
    (GuardedStaticMapped ps →
      GuardedStaticMapped ps' ∧
      GuardedPreserved ps.guardedStatic s.mem (Arm64.execInstPure inst s).mem) := by
  have hnsvc : inst ≠ .system false 0#16 := by
    intro h; subst h; cases hstep
  have hmain : ps'.Agrees ρ (Arm64.execInstPure inst s) ∧
      s.mem.KeepsFrozen (Arm64.execInstPure inst s).mem ∧
      ps'.guardedStatic = ps.guardedStatic ∧
      (GuardedStaticMapped ps →
        GuardedStaticMapped ps' ∧
        GuardedPreserved ps.guardedStatic s.mem (Arm64.execInstPure inst s).mem) := by
    cases inst with
    | ldarStlr sz isLoad rn rt =>
      dsimp only [evalAtomicPartial] at hstep
      dsimp only [Arm64.execInstPure]
      cases isLoad
      · simp only [Bool.false_eq_true, ↓reduceIte] at hstep ⊢
        exact evalAlignedStorePartial_sound hag hstep
      · simp only [↓reduceIte] at hstep ⊢
        cases sz <;> exact evalAlignedLoadPartial_sound hag hstep
    | ldxr sz acq rn rt =>
      cases sz <;> exact evalAlignedLoadPartial_sound hag hstep
    | ldapr sz rn rt =>
      cases sz <;> exact evalAlignedLoadPartial_sound hag hstep
    | stxr sz rel rs rn rt =>
      dsimp only [evalAtomicPartial] at hstep
      dsimp only [Arm64.execInstPure]
      rw [checkRegSPAlignedFast_eq hag rn] at hstep
      by_cases hsp : Arm64.checkRegSPAligned s rn
      · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
        obtain ⟨ra, hra, hstep⟩ := optBind_eq_some hstep
        obtain ⟨_, hre, hval⟩ := Arm64PartialFastState.resolveAddr_sound hra (hag.readReg64_agrees rn)
        simp only [BitVec.add_zero] at hre
        rw [← hre, resolvedAddr_isAligned_eq hag hval sz]
        by_cases hal : sz.isAligned ra.shadowEa
        · simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
          have hexcl : s.exclWillFail = ps.fs.exclFails.headD false := by
            simp [Arm64.CpuState.exclWillFail, hag.exclFails]
          rw [hexcl]
          by_cases hf : ps.fs.exclFails.headD false
          · simp only [hf, ↓reduceIte] at hstep ⊢
            split at hstep
            · rename_i hcw
              injection hstep with hstep; subst hstep
              have hscw := hag.resolvedAddr_canWrite hval hcw
              simp only [hscw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              have h1 : (s.stepExclOracle.writeReg .W32 rs 1#64) =
                  (s.stepExclOracle.writeReg64 rs 1#64) := rfl
              rw [h1]
              exact ⟨Arm64PartialFastState.advancePc_agrees
                (Arm64PartialFastState.setReg64Conc_agrees (stepExclOracle_agrees hag) rs 1#64),
                keepsFrozen_refl _, guarded_of_same_mem (by simp) (fun _ => by simp) rfl⟩
            · cases hstep
          · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
            obtain ⟨ps1, hw, hstep⟩ := optBind_eq_some hstep
            injection hstep with hstep; subst hstep
            obtain ⟨hcw, hkf, hag1, _, _⟩ :=
              writeMemPartialSized_sound hag hval (hag.readReg64_agrees rt) (hag.readReg64_idsLt rt) hw
            obtain ⟨hgs1, hperm1, hgp1⟩ :=
              writeMemPartialSized_guarded hag hval (av := s.readReg64 rt) hw
            simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hcomm : s.stepExclOracle.setMem (s.mem.writeSized sz (ra.realEa ρ) (s.readReg64 rt)) =
                (s.setMem (s.mem.writeSized sz (ra.realEa ρ) (s.readReg64 rt))).stepExclOracle := rfl
            have h0 : ∀ t : Arm64.State, t.writeReg .W32 rs 0#64 = t.writeReg64 rs 0#64 := fun _ => rfl
            rw [hcomm, h0]
            exact ⟨Arm64PartialFastState.advancePc_agrees
              (Arm64PartialFastState.setReg64Conc_agrees (stepExclOracle_agrees hag1) rs 0#64),
              hkf, guarded_of_write_post hgs1 hperm1 hgp1 ⟨by simp, by simp⟩ rfl⟩
        · simp only [hal, Bool.not_false, ↓reduceIte, Option.some.injEq] at hstep ⊢
          subst hstep
          exact ⟨Arm64PartialFastState.setStatus_agrees hag _, keepsFrozen_refl _,
            guarded_of_same_mem rfl (fun _ => rfl) rfl⟩
      · simp only [hsp, Bool.not_false, ↓reduceIte, Option.some.injEq] at hstep ⊢
        subst hstep
        exact ⟨Arm64PartialFastState.setStatus_agrees hag _, keepsFrozen_refl _,
          guarded_of_same_mem rfl (fun _ => rfl) rfl⟩
    | ldxp sz acq rn rt rt2 =>
      dsimp only [evalAtomicPartial] at hstep
      dsimp only [Arm64.execInstPure]
      rw [checkRegSPAlignedFast_eq hag rn] at hstep
      by_cases hsp : Arm64.checkRegSPAligned s rn
      · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
        obtain ⟨ra, hra, hstep⟩ := optBind_eq_some hstep
        obtain ⟨_, hre, hval⟩ := Arm64PartialFastState.resolveAddr_sound hra (hag.readReg64_agrees rn)
        simp only [BitVec.add_zero] at hre
        rw [← hre, resolvedAddr_pairAligned_eq hag hval sz]
        by_cases hal : ((ra.shadowEa &&& (BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes - 1#64)) != 0#64) = true
        · simp only [hal, ↓reduceIte, Option.some.injEq] at hstep ⊢
          subst hstep
          exact ⟨Arm64PartialFastState.setStatus_agrees hag _, keepsFrozen_refl _,
            guarded_of_same_mem rfl (fun _ => rfl) rfl⟩
        · simp only [hal] at hstep ⊢
          by_cases hcr : ps.fs.mem.fastCanRead ra.shadowEa (2 * sz.bytes)
          · simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
            obtain ⟨⟨v1, t1⟩, hr1, hstep⟩ := optBind_eq_some hstep
            obtain ⟨⟨v2, t2⟩, hr2, hstep⟩ := optBind_eq_some hstep
            obtain ⟨ps1, hw1, hstep⟩ := optBind_eq_some hstep
            obtain ⟨ps2, hw2, hstep⟩ := optBind_eq_some hstep
            injection hstep with hstep; subst hstep
            have hscr := (hag.resolvedAddr_canRead hval hcr).1
            simp only [hscr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hpos : 0 < sz.bytes := by cases sz <;> decide
            have hv0 : ps.ResolvedAddrValid sz.bytes ra := by
              have hsub := resolvedAddrValid_addOff hag hval (k := 0) (subLen := sz.bytes) (by omega) hpos
              cases ra <;> simpa [resolvedAddrAddOff] using hsub
            have hv1 := resolvedAddrValid_addOff hag hval (k := sz.bytes) (subLen := sz.bytes) (by omega) hpos
            obtain ⟨_, ht1, hi1⟩ := readMemPartialSized_sound hag hv0 hr1
            obtain ⟨_, ht2, hi2⟩ := readMemPartialSized_sound hag hv1 hr2
            rw [resolvedAddrAddOff_realEa] at ht2
            obtain ⟨hag1, hids1⟩ := setRegWidthPartial_agrees hag ht1 hi1 hw1
            obtain ⟨hag2, _⟩ := setRegWidthPartial_agrees hag1 ht2 (hids1 ▸ hi2) hw2
            obtain ⟨hfm1, hgs1⟩ := setRegWidthPartial_same hw1
            obtain ⟨hfm2, hgs2⟩ := setRegWidthPartial_same hw2
            cases sz <;> exact ⟨Arm64PartialFastState.advancePc_agrees hag2, keepsFrozen_refl _,
              guarded_of_same_mem (by simp [hgs2, hgs1]) (fun _ => by simp [hfm2, hfm1]) rfl⟩
          · simp only [hcr, Bool.not_false, ↓reduceIte] at hstep; cases hstep
      · simp only [hsp, Bool.not_false, ↓reduceIte, Option.some.injEq] at hstep ⊢
        subst hstep
        exact ⟨Arm64PartialFastState.setStatus_agrees hag _, keepsFrozen_refl _,
          guarded_of_same_mem rfl (fun _ => rfl) rfl⟩
    | stxp sz rel rs rn rt rt2 =>
      dsimp only [evalAtomicPartial] at hstep
      dsimp only [Arm64.execInstPure]
      rw [checkRegSPAlignedFast_eq hag rn] at hstep
      by_cases hsp : Arm64.checkRegSPAligned s rn
      · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
        obtain ⟨ra, hra, hstep⟩ := optBind_eq_some hstep
        obtain ⟨_, hre, hval⟩ := Arm64PartialFastState.resolveAddr_sound hra (hag.readReg64_agrees rn)
        simp only [BitVec.add_zero] at hre
        rw [← hre, resolvedAddr_pairAligned_eq hag hval sz]
        by_cases hal : ((ra.shadowEa &&& (BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes - 1#64)) != 0#64) = true
        · simp only [hal, ↓reduceIte, Option.some.injEq] at hstep ⊢
          subst hstep
          exact ⟨Arm64PartialFastState.setStatus_agrees hag _, keepsFrozen_refl _,
            guarded_of_same_mem rfl (fun _ => rfl) rfl⟩
        · simp only [hal] at hstep ⊢
          by_cases hcw : ps.fs.mem.fastCanWrite ra.shadowEa (2 * sz.bytes)
          · simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
            have hscw := hag.resolvedAddr_canWrite hval hcw
            simp only [hscw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hexcl : s.exclWillFail = ps.fs.exclFails.headD false := by
              simp [Arm64.CpuState.exclWillFail, hag.exclFails]
            rw [hexcl]
            by_cases hf : ps.fs.exclFails.headD false
            · simp only [hf, ↓reduceIte, Option.some.injEq] at hstep ⊢
              subst hstep
              have h1 : (s.stepExclOracle.writeReg .W32 rs 1#64) =
                  (s.stepExclOracle.writeReg64 rs 1#64) := rfl
              rw [h1]
              exact ⟨Arm64PartialFastState.advancePc_agrees
                (Arm64PartialFastState.setReg64Conc_agrees (stepExclOracle_agrees hag) rs 1#64),
                keepsFrozen_refl _, guarded_of_same_mem (by simp) (fun _ => by simp) rfl⟩
            · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
              obtain ⟨ps1, hw1, hstep⟩ := optBind_eq_some hstep
              obtain ⟨ps2, hw2, hstep⟩ := optBind_eq_some hstep
              injection hstep with hstep; subst hstep
              have hpos : 0 < sz.bytes := by cases sz <;> decide
              have hv0 : ps.ResolvedAddrValid sz.bytes ra := by
                have hsub := resolvedAddrValid_addOff hag hval (k := 0) (subLen := sz.bytes) (by omega) hpos
                cases ra <;> simpa [resolvedAddrAddOff] using hsub
              obtain ⟨_, hkf1, hag1, hm1, hids1⟩ :=
                writeMemPartialSized_sound hag hv0 (hag.readReg64_agrees rt) (hag.readReg64_idsLt rt) hw1
              obtain ⟨hgs1, hperm1, hgp1⟩ :=
                writeMemPartialSized_guarded hag hv0 (av := s.readReg64 rt) hw1
              have hv1 : ps1.ResolvedAddrValid sz.bytes (resolvedAddrAddOff sz.bytes ra) :=
                resolvedAddrValid_of_mmaps_eq hm1.symm
                  (resolvedAddrValid_addOff hag hval (k := sz.bytes) (subLen := sz.bytes) (by omega) hpos)
              obtain ⟨_, hkf2, hag2, _, _⟩ :=
                writeMemPartialSized_sound hag1 hv1 (hag.readReg64_agrees rt2)
                  (hids1 ▸ hag.readReg64_idsLt rt2) hw2
              obtain ⟨hgs2, hperm2, hgp2⟩ :=
                writeMemPartialSized_guarded hag1 hv1 (av := s.readReg64 rt2) hw2
              rw [resolvedAddrAddOff_realEa] at hkf2 hag2 hgp2
              obtain ⟨hgs12, hperm12, hgp12⟩ := guarded_write_trans hgs1 hperm1 hgp1 hgs2 hperm2 hgp2
              have hcomm : s.stepExclOracle.setMem
                    ((s.mem.writeSized sz (ra.realEa ρ) (s.readReg64 rt)).writeSized sz
                      (ra.realEa ρ + BitVec.ofNat 64 sz.bytes) (s.readReg64 rt2)) =
                  ((s.setMem (s.mem.writeSized sz (ra.realEa ρ) (s.readReg64 rt))).setMem
                    ((s.mem.writeSized sz (ra.realEa ρ) (s.readReg64 rt)).writeSized sz
                      (ra.realEa ρ + BitVec.ofNat 64 sz.bytes) (s.readReg64 rt2))).stepExclOracle := rfl
              have h0 : ∀ t : Arm64.State, t.writeReg .W32 rs 0#64 = t.writeReg64 rs 0#64 := fun _ => rfl
              rw [hcomm, h0]
              exact ⟨Arm64PartialFastState.advancePc_agrees
                (Arm64PartialFastState.setReg64Conc_agrees (stepExclOracle_agrees hag2) rs 0#64),
                keepsFrozen_trans hkf1 hkf2,
                guarded_of_write_post hgs12 hperm12 hgp12 ⟨by simp, by simp⟩ rfl⟩
          · simp only [hcw, Bool.not_false, ↓reduceIte] at hstep; cases hstep
      · simp only [hsp, Bool.not_false, ↓reduceIte, Option.some.injEq] at hstep ⊢
        subst hstep
        exact ⟨Arm64PartialFastState.setStatus_agrees hag _, keepsFrozen_refl _,
          guarded_of_same_mem rfl (fun _ => rfl) rfl⟩
    | cas sz acq rel rs rn rt =>
      dsimp only [evalAtomicPartial] at hstep
      dsimp only [Arm64.execInstPure]
      rw [checkRegSPAlignedFast_eq hag rn] at hstep
      by_cases hsp : Arm64.checkRegSPAligned s rn
      · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
        obtain ⟨ra, hra, hstep⟩ := optBind_eq_some hstep
        obtain ⟨_, hre, hval⟩ := Arm64PartialFastState.resolveAddr_sound hra (hag.readReg64_agrees rn)
        simp only [BitVec.add_zero] at hre
        rw [← hre, resolvedAddr_isAligned_eq hag hval sz]
        by_cases hal : sz.isAligned ra.shadowEa
        · simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
          by_cases hcw : ps.fs.mem.fastCanWrite ra.shadowEa sz.bytes
          · simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
            obtain ⟨⟨vOld, tOld⟩, hr, hstep⟩ := optBind_eq_some hstep
            obtain ⟨hcr, htOld, _⟩ := readMemPartialSized_sound hag hval hr
            have hscw := hag.resolvedAddr_canWrite hval hcw
            simp only [hcr, hscw, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            by_cases hconc : ((ps.getGprTag rs).isConc && tOld.isConc) = true
            · simp only [hconc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
              obtain ⟨hcRs, hcOld⟩ := (Bool.and_eq_true _ _).mp hconc
              have hrs : s.readReg64 rs = ps.fs.readReg64 rs :=
                hag.readReg64_eq_of_conc (regTag_eq_conc_of_isConc hcRs)
              have hold : s.mem.readSized sz false (ra.realEa ρ) = vOld := by
                rw [regTag_eq_conc_of_isConc hcOld] at htOld; exact htOld
              cases sz <;>
                (rw [hold, hrs]
                 split at hstep
                 · rename_i hcmp
                   dsimp only [maskCasExpected] at hcmp
                   simp only [hcmp, ↓reduceIte]
                   obtain ⟨ps1, hw, hstep⟩ := optBind_eq_some hstep
                   obtain ⟨ps2, hreg, hstep⟩ := optBind_eq_some hstep
                   injection hstep with hstep; subst hstep
                   obtain ⟨_, hkf, hag1, _, _⟩ :=
                     writeMemPartialSized_sound hag hval (hag.readReg64_agrees rt) (hag.readReg64_idsLt rt) hw
                   obtain ⟨hgs1, hperm1, hgp1⟩ :=
                     writeMemPartialSized_guarded hag hval (av := s.readReg64 rt) hw
                   have hag2 := (setRegWidthPartial_agrees hag1 (tag := .conc) rfl trivial hreg).1
                   obtain ⟨hfm2, hgs2⟩ := setRegWidthPartial_same hreg
                   exact ⟨Arm64PartialFastState.advancePc_agrees hag2, hkf,
                     guarded_of_write_post hgs1 hperm1 hgp1 ⟨by simp [hfm2], by simp [hgs2]⟩ rfl⟩
                 · rename_i hcmp
                   dsimp only [maskCasExpected] at hcmp
                   simp only [hcmp]
                   obtain ⟨ps1, hreg, hstep⟩ := optBind_eq_some hstep
                   injection hstep with hstep; subst hstep
                   have hag1 := (setRegWidthPartial_agrees hag (tag := .conc) rfl trivial hreg).1
                   obtain ⟨hfm1, hgs1⟩ := setRegWidthPartial_same hreg
                   exact ⟨Arm64PartialFastState.advancePc_agrees hag1, keepsFrozen_refl _,
                     guarded_of_same_mem (by simp [hgs1]) (fun _ => by simp [hfm1]) rfl⟩)
            · simp only [hconc, Bool.not_false, ↓reduceIte] at hstep; cases hstep
          · simp only [hcw, Bool.not_false, ↓reduceIte] at hstep; cases hstep
        · simp only [hal, Bool.not_false, ↓reduceIte, Option.some.injEq] at hstep ⊢
          subst hstep
          exact ⟨Arm64PartialFastState.setStatus_agrees hag _, keepsFrozen_refl _,
            guarded_of_same_mem rfl (fun _ => rfl) rfl⟩
      · simp only [hsp, Bool.not_false, ↓reduceIte, Option.some.injEq] at hstep ⊢
        subst hstep
        exact ⟨Arm64PartialFastState.setStatus_agrees hag _, keepsFrozen_refl _,
          guarded_of_same_mem rfl (fun _ => rfl) rfl⟩
    | casp sz acq rel rs rs2 rn rt rt2 =>
      dsimp only [evalAtomicPartial] at hstep
      dsimp only [Arm64.execInstPure]
      rw [checkRegSPAlignedFast_eq hag rn] at hstep
      by_cases hsp : Arm64.checkRegSPAligned s rn
      · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
        obtain ⟨ra, hra, hstep⟩ := optBind_eq_some hstep
        obtain ⟨_, hre, hval⟩ := Arm64PartialFastState.resolveAddr_sound hra (hag.readReg64_agrees rn)
        simp only [BitVec.add_zero] at hre
        rw [← hre, resolvedAddr_pairAligned_eq hag hval sz]
        by_cases hal : ((ra.shadowEa &&& (BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes - 1#64)) != 0#64) = true
        · simp only [hal, ↓reduceIte, Option.some.injEq] at hstep ⊢
          subst hstep
          exact ⟨Arm64PartialFastState.setStatus_agrees hag _, keepsFrozen_refl _,
            guarded_of_same_mem rfl (fun _ => rfl) rfl⟩
        · simp only [hal] at hstep ⊢
          by_cases hcrw : (ps.fs.mem.fastCanRead ra.shadowEa (2 * sz.bytes) &&
              ps.fs.mem.fastCanWrite ra.shadowEa (2 * sz.bytes)) = true
          · simp only [hcrw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
            obtain ⟨hcr, hcw⟩ := (Bool.and_eq_true _ _).mp hcrw
            have hscr := (hag.resolvedAddr_canRead hval hcr).1
            have hscw := hag.resolvedAddr_canWrite hval hcw
            simp only [hscr, hscw, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨⟨v1, t1⟩, hr1, hstep⟩ := optBind_eq_some hstep
            obtain ⟨⟨v2, t2⟩, hr2, hstep⟩ := optBind_eq_some hstep
            by_cases hconc : ((ps.getGprTag rs).isConc && (ps.getGprTag rs2).isConc &&
                t1.isConc && t2.isConc) = true
            · simp only [hconc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
              simp only [Bool.and_eq_true] at hconc
              obtain ⟨⟨⟨hcRs, hcRs2⟩, hc1⟩, hc2⟩ := hconc
              have hpos : 0 < sz.bytes := by cases sz <;> decide
              have hv0 : ps.ResolvedAddrValid sz.bytes ra := by
                have hsub := resolvedAddrValid_addOff hag hval (k := 0) (subLen := sz.bytes) (by omega) hpos
                cases ra <;> simpa [resolvedAddrAddOff] using hsub
              have hv1 := resolvedAddrValid_addOff hag hval (k := sz.bytes) (subLen := sz.bytes) (by omega) hpos
              obtain ⟨_, ht1, _⟩ := readMemPartialSized_sound hag hv0 hr1
              obtain ⟨_, ht2, _⟩ := readMemPartialSized_sound hag hv1 hr2
              rw [resolvedAddrAddOff_realEa] at ht2
              have hv1eq : s.mem.readSized sz false (ra.realEa ρ) = v1 := by
                rw [regTag_eq_conc_of_isConc hc1] at ht1; exact ht1
              have hv2eq : s.mem.readSized sz false (ra.realEa ρ + BitVec.ofNat 64 sz.bytes) = v2 := by
                rw [regTag_eq_conc_of_isConc hc2] at ht2; exact ht2
              cases sz <;>
                (rw [hv1eq, hv2eq,
                   readReg_eq_of_conc hag _ (regTag_eq_conc_of_isConc hcRs),
                   readReg_eq_of_conc hag _ (regTag_eq_conc_of_isConc hcRs2)]
                 split at hstep
                 · rename_i hcmp
                   dsimp only [memWidthToRegWidth] at hcmp
                   simp only [hcmp, ↓reduceIte]
                   obtain ⟨ps1, hw1, hstep⟩ := optBind_eq_some hstep
                   obtain ⟨ps2, hw2, hstep⟩ := optBind_eq_some hstep
                   obtain ⟨ps3, hreg1, hstep⟩ := optBind_eq_some hstep
                   obtain ⟨ps4, hreg2, hstep⟩ := optBind_eq_some hstep
                   injection hstep with hstep; subst hstep
                   obtain ⟨_, hkf1, hag1, hm1, hids1⟩ :=
                     writeMemPartialSized_sound hag hv0 (hag.readReg64_agrees rt) (hag.readReg64_idsLt rt) hw1
                   obtain ⟨hgs1, hperm1, hgp1⟩ :=
                     writeMemPartialSized_guarded hag hv0 (av := s.readReg64 rt) hw1
                   obtain ⟨_, hkf2, hag2, _, _⟩ :=
                     writeMemPartialSized_sound hag1 (resolvedAddrValid_of_mmaps_eq hm1.symm hv1)
                       (hag.readReg64_agrees rt2) (hids1 ▸ hag.readReg64_idsLt rt2) hw2
                   obtain ⟨hgs2, hperm2, hgp2⟩ :=
                     writeMemPartialSized_guarded hag1 (resolvedAddrValid_of_mmaps_eq hm1.symm hv1)
                       (av := s.readReg64 rt2) hw2
                   rw [resolvedAddrAddOff_realEa] at hkf2 hag2 hgp2
                   obtain ⟨hgs12, hperm12, hgp12⟩ := guarded_write_trans hgs1 hperm1 hgp1 hgs2 hperm2 hgp2
                   have hag3 := (setRegWidthPartial_agrees hag2 (tag := .conc) rfl trivial hreg1).1
                   have hag4 := (setRegWidthPartial_agrees hag3 (tag := .conc) rfl trivial hreg2).1
                   obtain ⟨hfm3, hgs3⟩ := setRegWidthPartial_same hreg1
                   obtain ⟨hfm4, hgs4⟩ := setRegWidthPartial_same hreg2
                   exact ⟨Arm64PartialFastState.advancePc_agrees hag4, keepsFrozen_trans hkf1 hkf2,
                     guarded_of_write_post hgs12 hperm12 hgp12
                       ⟨by simp [hfm4, hfm3], by simp [hgs4, hgs3]⟩ rfl⟩
                 · rename_i hcmp
                   dsimp only [memWidthToRegWidth] at hcmp
                   simp only [hcmp]
                   obtain ⟨ps1, hreg1, hstep⟩ := optBind_eq_some hstep
                   obtain ⟨ps2, hreg2, hstep⟩ := optBind_eq_some hstep
                   injection hstep with hstep; subst hstep
                   have hag1 := (setRegWidthPartial_agrees hag (tag := .conc) rfl trivial hreg1).1
                   have hag2 := (setRegWidthPartial_agrees hag1 (tag := .conc) rfl trivial hreg2).1
                   obtain ⟨hfm1, hgs1⟩ := setRegWidthPartial_same hreg1
                   obtain ⟨hfm2, hgs2⟩ := setRegWidthPartial_same hreg2
                   exact ⟨Arm64PartialFastState.advancePc_agrees hag2, keepsFrozen_refl _,
                     guarded_of_same_mem (by simp [hgs2, hgs1]) (fun _ => by simp [hfm2, hfm1]) rfl⟩)
            · simp only [hconc, Bool.not_false, ↓reduceIte] at hstep; cases hstep
          · simp only [hcrw, Bool.not_false, ↓reduceIte] at hstep; cases hstep
      · simp only [hsp, Bool.not_false, ↓reduceIte, Option.some.injEq] at hstep ⊢
        subst hstep
        exact ⟨Arm64PartialFastState.setStatus_agrees hag _, keepsFrozen_refl _,
          guarded_of_same_mem rfl (fun _ => rfl) rfl⟩
    | atomicRmw op sz acq rel rs rn rt =>
      dsimp only [evalAtomicPartial] at hstep
      dsimp only [Arm64.execInstPure]
      rw [checkRegSPAlignedFast_eq hag rn] at hstep
      by_cases hsp : Arm64.checkRegSPAligned s rn
      · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
        obtain ⟨ra, hra, hstep⟩ := optBind_eq_some hstep
        obtain ⟨_, hre, hval⟩ := Arm64PartialFastState.resolveAddr_sound hra (hag.readReg64_agrees rn)
        simp only [BitVec.add_zero] at hre
        rw [← hre, resolvedAddr_isAligned_eq hag hval sz]
        by_cases hal : sz.isAligned ra.shadowEa
        · simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
          obtain ⟨⟨vOld, tOld⟩, hr, hstep⟩ := optBind_eq_some hstep
          by_cases hconc : ((ps.getGprTag rs).isConc && tOld.isConc) = true
          · simp only [hconc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
            obtain ⟨hcRs, hcOld⟩ := (Bool.and_eq_true _ _).mp hconc
            obtain ⟨ps1, hw, hstep⟩ := optBind_eq_some hstep
            obtain ⟨ps2, hreg, hstep⟩ := optBind_eq_some hstep
            injection hstep with hstep; subst hstep
            obtain ⟨hcr, htOld, _⟩ := readMemPartialSized_sound hag hval hr
            have hrs : s.readReg64 rs = ps.fs.readReg64 rs :=
              hag.readReg64_eq_of_conc (regTag_eq_conc_of_isConc hcRs)
            have hold : s.mem.readSized sz false (ra.realEa ρ) = vOld := by
              rw [regTag_eq_conc_of_isConc hcOld] at htOld; exact htOld
            obtain ⟨hcw, hkf, hag1, _, _⟩ :=
              writeMemPartialSized_sound hag hval (tag := .conc) rfl trivial hw
            obtain ⟨hgs1, hperm1, hgp1⟩ :=
              writeMemPartialSized_guarded hag hval (av := Arm64.evalAtomicOp op sz vOld (ps.fs.readReg64 rs)) hw
            simp only [hcr, hcw, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            rw [hold, hrs]
            have hag2 := (setRegWidthPartial_agrees hag1 (tag := .conc) rfl trivial hreg).1
            obtain ⟨hfm2, hgs2⟩ := setRegWidthPartial_same hreg
            cases sz <;> exact ⟨Arm64PartialFastState.advancePc_agrees hag2, hkf,
              guarded_of_write_post hgs1 hperm1 hgp1 ⟨by simp [hfm2], by simp [hgs2]⟩ rfl⟩
          · simp only [hconc, Bool.not_false, ↓reduceIte] at hstep; cases hstep
        · simp only [hal, Bool.not_false, ↓reduceIte, Option.some.injEq] at hstep ⊢
          subst hstep
          exact ⟨Arm64PartialFastState.setStatus_agrees hag _, keepsFrozen_refl _,
            guarded_of_same_mem rfl (fun _ => rfl) rfl⟩
      · simp only [hsp, Bool.not_false, ↓reduceIte, Option.some.injEq] at hstep ⊢
        subst hstep
        exact ⟨Arm64PartialFastState.setStatus_agrees hag _, keepsFrozen_refl _,
          guarded_of_same_mem rfl (fun _ => rfl) rfl⟩
    | ldapurStlur sz opc rn rt offset =>
      dsimp only [evalAtomicPartial] at hstep
      dsimp only [Arm64.execInstPure]
      rw [checkRegSPAlignedFast_eq hag rn] at hstep
      by_cases hsp : Arm64.checkRegSPAligned s rn
      · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
        obtain ⟨ra, hra, hstep⟩ := optBind_eq_some hstep
        obtain ⟨_, hre, hval⟩ := Arm64PartialFastState.resolveAddr_sound hra (hag.readReg64_agrees rn)
        rw [← hre, resolvedAddr_isAligned_eq hag hval sz]
        by_cases hal : sz.isAligned ra.shadowEa
        · simp only [hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
          by_cases h0 : opc == 0#2
          · simp only [h0, ↓reduceIte] at hstep ⊢
            obtain ⟨ps1, hw, hstep⟩ := optBind_eq_some hstep
            injection hstep with hstep; subst hstep
            obtain ⟨hcw, hkf, hag1, _, _⟩ :=
              writeMemPartialSized_sound hag hval (hag.readReg64_agrees rt) (hag.readReg64_idsLt rt) hw
            obtain ⟨hgs1, hperm1, hgp1⟩ :=
              writeMemPartialSized_guarded hag hval (av := s.readReg64 rt) hw
            simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            exact ⟨Arm64PartialFastState.advancePc_agrees hag1, hkf,
              guarded_of_write_post hgs1 hperm1 hgp1 ⟨rfl, rfl⟩ rfl⟩
          · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
            obtain ⟨⟨v, t⟩, hr, hstep⟩ := optBind_eq_some hstep
            obtain ⟨hcr, htv, hids⟩ := readMemPartialSized_sound hag hval hr
            simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            by_cases h1 : opc == 1#2
            · simp only [h1, ↓reduceIte] at hstep ⊢
              obtain ⟨ps1, hreg, hstep⟩ := optBind_eq_some hstep
              injection hstep with hstep; subst hstep
              have hag1 := (setRegWidthPartial_agrees hag htv hids hreg).1
              obtain ⟨hfm1, hgs1⟩ := setRegWidthPartial_same hreg
              cases sz <;> exact ⟨Arm64PartialFastState.advancePc_agrees hag1, keepsFrozen_refl _,
                guarded_of_same_mem (by simp [hgs1]) (fun _ => by simp [hfm1]) rfl⟩
            · simp only [h1, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
              by_cases hc : t.isConc
              · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
                obtain ⟨ps1, hreg, hstep⟩ := optBind_eq_some hstep
                injection hstep with hstep; subst hstep
                have hveq : s.mem.readSized sz false (ra.realEa ρ) = v := by
                  rw [regTag_eq_conc_of_isConc hc] at htv; exact htv
                have hsext : signExtendFromMemWidth v sz = s.mem.readSized sz true (ra.realEa ρ) := by
                  rw [← hveq, signExtendFromMemWidth_eq]
                obtain ⟨hfm1, hgs1⟩ := setRegWidthPartial_same hreg
                by_cases h2 : opc == 2#2
                · simp only [h2, ↓reduceIte] at hreg ⊢
                  rw [← hsext]
                  exact ⟨Arm64PartialFastState.advancePc_agrees
                    (setRegWidthPartial_agrees hag (tag := .conc) rfl trivial hreg).1,
                    keepsFrozen_refl _,
                    guarded_of_same_mem (by simp [hgs1]) (fun _ => by simp [hfm1]) rfl⟩
                · simp only [h2, Bool.false_eq_true, ↓reduceIte] at hreg ⊢
                  rw [← hsext]
                  exact ⟨Arm64PartialFastState.advancePc_agrees
                    (setRegWidthPartial_agrees hag (tag := .conc) rfl trivial hreg).1,
                    keepsFrozen_refl _,
                    guarded_of_same_mem (by simp [hgs1]) (fun _ => by simp [hfm1]) rfl⟩
              · simp only [hc, Bool.not_false, ↓reduceIte] at hstep; cases hstep
        · simp only [hal, Bool.not_false, ↓reduceIte, Option.some.injEq] at hstep ⊢
          subst hstep
          exact ⟨Arm64PartialFastState.setStatus_agrees hag _, keepsFrozen_refl _,
            guarded_of_same_mem rfl (fun _ => rfl) rfl⟩
      · simp only [hsp, Bool.not_false, ↓reduceIte, Option.some.injEq] at hstep ⊢
        subst hstep
        exact ⟨Arm64PartialFastState.setStatus_agrees hag _, keepsFrozen_refl _,
          guarded_of_same_mem rfl (fun _ => rfl) rfl⟩
    | dcZva rt =>
      dsimp only [evalAtomicPartial] at hstep
      dsimp only [Arm64.execInstPure]
      obtain ⟨ra, hra, hstep⟩ := optBind_eq_some hstep
      have halign : ∀ id off, ps.getGprTag rt = .relPtr id off →
          (shadowBaseOfId id).toNat % AsmCore.PAGE_SIZE = 0 ∧ (ρ id).toNat % AsmCore.PAGE_SIZE = 0 := by
        intro id off hrel
        have hra' : ps.resolvePtr (ps.fs.readReg64 rt &&& ~~~63#64)
            ((RegTag.relPtr id off).andImm (~~~63#64)) 64 = some ra := by
          simpa [hrel] using hra
        have hmask0 : (~~~63#64 &&& ~~~0xfff#64 == 0#64) = false := rfl
        have hmask1 : ((~~~(~~~63#64)) &&& ~~~0xfff#64 == 0#64) = true := rfl
        simp only [Arm64PartialFastState.resolvePtr, RegTag.andImm, hmask0, hmask1,
          Bool.false_eq_true, ↓reduceIte, resolveTaggedPtr] at hra'
        cases hlu : lookupMmapRegion ps.mmaps id with
        | none => rw [hlu] at hra'; cases hra'
        | some r =>
          rw [hlu] at hra'
          simp only [resolveTaggedRelOpt] at hra'
          split at hra'
          · rename_i hcond
            obtain ⟨hrmem, hrid⟩ := lookupMmapRegion_mem hlu
            subst hrid
            have hact : r.active = true := by
              simp only [MmapRegion.containsOff, Bool.and_eq_true] at hcond; exact hcond.1.1
            exact ⟨shadowBaseOfId_mod_page (hag.mmapsWf.1 r hrmem).1,
              (hag.placementOk.2.2.2.2.1 r hrmem hact).2.2.2.1⟩
          · cases hra'
      have heaTag := RegTag.agrees_andImm (mask := ~~~63#64) halign (hag.readReg64_agrees rt)
      obtain ⟨_, hre, hval⟩ := Arm64PartialFastState.resolvePtr_sound hra heaTag
      rw [← hre]
      by_cases hcw : ps.fs.mem.fastCanWrite ra.shadowEa 64
      · simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
        obtain ⟨ps1, hst, hstep⟩ := optBind_eq_some hstep
        injection hstep with hstep; subst hstep
        have hscw := hag.resolvedAddr_canWrite hval hcw
        simp only [hscw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hval4 : ps.ResolvedAddrValid (4 * Arm64.SimdMemSize.Q128.bytes) ra := hval
        have hzero : ∀ _ : BitVec 5, VRegTag.conc.agrees ρ 0#128 0#128 ∧
            VRegTag.conc.idsLt ps.nextMmapId :=
          fun _ => ⟨by simp [VRegTag.agrees], ⟨fun _ _ => by simp [VRegTag.lo8, ByteTag.idsLt],
            fun _ _ => by simp [VRegTag.hi8, ByteTag.idsLt]⟩⟩
        obtain ⟨hkf, hag1, _, _⟩ := storeSimdRegsPartial_sound (aRdVal := fun _ => 0#128) hag hval4
          hzero hst
        obtain ⟨hgs1, hperm1, hgp1⟩ := storeSimdRegsPartial_guarded (aRdVal := fun _ => 0#128) hag hval4
          hzero hst
        exact ⟨Arm64PartialFastState.advancePc_agrees hag1, hkf,
          guarded_of_write_post hgs1 hperm1 hgp1 ⟨rfl, rfl⟩ rfl⟩
      · simp only [hcw, Bool.not_false, ↓reduceIte] at hstep; cases hstep
    | _ => cases hstep
  exact ⟨hmain.1, hmain.2.1, hnsvc, hmain.2.2⟩

/-- Soundness of Tier 2.5 partial atomic/exclusive/RCpc/`DC ZVA` evaluation. -/
theorem evalAtomicPartial_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} {inst : Arm64.Instr}
    (hag : ps.Agrees ρ s)
    (hstep : evalAtomicPartial ps inst = some ps') :
    ps'.Agrees ρ (Arm64.execInstPure inst s) ∧
    s.mem.KeepsFrozen (Arm64.execInstPure inst s).mem ∧
    inst ≠ .system false 0#16 := by
  obtain ⟨h1, h2, h3, _, _⟩ := evalAtomicPartial_guarded_sound hag hstep
  exact ⟨h1, h2, h3⟩

/-! ## 5. Tier 3 — Rare Non-Temporal & SIMD Structure Memory Fallback -/

/-- Check that `k` consecutive SIMD registers starting at `vt` (mod 32) all have `.conc` tags. -/
@[expose] def simdConsecConc (ps : Arm64PartialFastState) : Nat → BitVec 5 → Bool
  | 0, _ => true
  | k + 1, vt => (ps.getVRegTag vt).isConc && simdConsecConc ps k (vt + 1#5)

private theorem simdConsecConc_sound {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) :
    ∀ {k : Nat} {vt : BitVec 5}, simdConsecConc ps k vt = true →
      ∀ j < k, s.readVReg128 (vt + BitVec.ofNat 5 j) = ps.fs.readVReg (vt + BitVec.ofNat 5 j)
  | 0, _, _, _, hj => absurd hj (Nat.not_lt_zero _)
  | k + 1, vt, hc, j, hj => by
    simp only [simdConsecConc, Bool.and_eq_true] at hc
    cases j with
    | zero =>
      simpa using h.readVReg_eq_of_conc (vregTag_eq_conc_of_isConc hc.1)
    | succ j' =>
      have hstep : vt + BitVec.ofNat 5 (j' + 1) = (vt + 1#5) + BitVec.ofNat 5 j' := by
        rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
      rw [hstep]
      exact simdConsecConc_sound h hc.2 j' (Nat.lt_of_succ_lt_succ hj)

/-- Helper evaluating `st1SinglePost` / `simdLdSt1Single` element width without inline `match`. -/
@[expose] def simdLdSt1Width (opcode : BitVec 3) (size : BitVec 2) : Arm64.MemWidth :=
  let opcHi := opcode.extractLsb' 1 2
  if opcHi == 0#2 then .B8
  else if opcHi == 1#2 then .H16
  else if (size.extractLsb' 0 1) == 0#1 then .W32
  else .X64

/-- Tier 3 partial evaluator for the 14 rare non-temporal and AdvSIMD structure load/store
    instructions (`LDNP`/`STNP`, `LDR (SIMD lit)`, `LDNP`/`STNP (SIMD)`, `ST1`/`LD1`–`LD4`/
    `ST2`–`ST4` single & multi-structure, `LD1R`–`LD4R`). Uses `resolveAddr` and
    `readMemPartial*`/`writeMemPartial*`, supporting active relocatable `mmap` regions. -/
@[expose] def evalSyncFallbackPartial (ps : Arm64PartialFastState) :
    Arm64.Instr → Option Arm64PartialFastState
  | .ldnp sz rn rt rt2 offset =>
    if !checkRegSPAlignedFast ps rn then
      some (ps.setStatus (.Exception "SP alignment fault"))
    else
      let msz := ldnpMemWidth sz
      let w := memWidthToRegWidth sz
      optBind (ps.resolveAddr (ps.fs.readReg64 rn) (ps.getGprTag rn) offset (2 * msz.bytes)) fun ra =>
        optBind (readMemPartialSized ps ra msz) fun p1 =>
          optBind (readMemPartialSized ps (resolvedAddrAddOff msz.bytes ra) msz) fun p2 =>
            optBind (setRegWidthPartial ps w rt p1.1 p1.2) fun ps1 =>
              optBind (setRegWidthPartial ps1 w rt2 p2.1 p2.2) fun ps2 =>
                some ps2.advancePc
  | .stnp sz rn rt rt2 offset =>
    if !checkRegSPAlignedFast ps rn then
      some (ps.setStatus (.Exception "SP alignment fault"))
    else
      let msz := ldnpMemWidth sz
      optBind (ps.resolveAddr (ps.fs.readReg64 rn) (ps.getGprTag rn) offset (2 * msz.bytes)) fun ra =>
        if !ps.fs.mem.fastCanWrite ra.shadowEa (2 * msz.bytes) then none
        else
          optBind (writeMemPartialSized ps ra (ps.fs.readReg64 rt) (ps.getGprTag rt) msz) fun ps1 =>
            optBind (writeMemPartialSized ps1 (resolvedAddrAddOff msz.bytes ra)
                (ps.fs.readReg64 rt2) (ps.getGprTag rt2) msz) fun ps2 =>
              some ps2.advancePc
  | .ldrSimdLit sz vt offset =>
    optBind (ps.resolvePtr (ps.fs.pc + offset) .conc sz.bytes) fun ra =>
      optBind (readMemPartialSimd ps ra sz) fun p =>
        some ((ps.setVReg vt p.1 p.2).advancePc)
  | .ldnpSimd sz vt1 vt2 rn offset =>
    if !checkRegSPAlignedFast ps rn then
      some (ps.setStatus (.Exception "SP alignment fault"))
    else
      optBind (ps.resolveAddr (ps.fs.readReg64 rn) (ps.getGprTag rn) offset (2 * sz.bytes)) fun ra =>
        optBind (readMemPartialSimd ps ra sz) fun p1 =>
          optBind (readMemPartialSimd ps (resolvedAddrAddOff sz.bytes ra) sz) fun p2 =>
            some (((ps.setVReg vt1 p1.1 p1.2).setVReg vt2 p2.1 p2.2).advancePc)
  | .stnpSimd sz vt1 vt2 rn offset =>
    if !checkRegSPAlignedFast ps rn then
      some (ps.setStatus (.Exception "SP alignment fault"))
    else
      optBind (ps.resolveAddr (ps.fs.readReg64 rn) (ps.getGprTag rn) offset (2 * sz.bytes)) fun ra =>
        if !ps.fs.mem.fastCanWrite ra.shadowEa (2 * sz.bytes) then none
        else
          optBind (writeMemPartialSimd ps ra (ps.fs.readVReg vt1) (ps.getVRegTag vt1) sz) fun ps1 =>
            optBind (writeMemPartialSimd ps1 (resolvedAddrAddOff sz.bytes ra)
                (ps.fs.readVReg vt2) (ps.getVRegTag vt2) sz) fun ps2 =>
              some ps2.advancePc
  | .st1SinglePost q rm opcode sBit size rn vt =>
    let validSt1 :=
      (opcode == 0b000#3) ||
      (opcode == 0b010#3 && (size.extractLsb' 0 1) == 0#1) ||
      (opcode == 0b100#3 && (size == 0b00#2 || (size == 0b01#2 && !sBit)))
    if !validSt1 then
      some (ps.setStatus (.Exception s!"unsupported AdvSIMD: st1SinglePost (q={if q then 1 else 0} opcode={opcode.toNat} S={if sBit then 1 else 0} size={size.toNat}) — architecturally UNDEFINED or invalid ST1 single-structure encoding"))
    else if !checkRegSPAlignedFast ps rn then
      some (ps.setStatus (.Exception "SP alignment fault"))
    else if !(ps.getVRegTag vt).isConc then none
    else
      let msz := simdLdSt1Width opcode size
      let idx := Arm64.simdLdSt1SingleLaneIdx q opcode sBit size
      let baseVal := ps.fs.readReg64 rn
      let baseTag := ps.getGprTag rn
      optBind (ps.resolveAddr baseVal baseTag 0#64 msz.bytes) fun ra =>
        let v := ps.fs.readVReg vt
        let laneVal : BitVec 64 := (v >>> (idx * (msz.bytes * 8))).truncate 64
        optBind (writeMemPartialSized ps ra laneVal .conc msz) fun ps1 =>
          applySimdPostIdx ps1 true rn baseVal baseTag rm msz.bytes
  | .simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt =>
    if !Arm64.validSimdLdSt1Single opcode sBit size then
      some (ps.setStatus (.Exception s!"unsupported AdvSIMD: simdLdSt1Single (isLoad={if isLoad then 1 else 0} q={if q then 1 else 0} opcode={opcode.toNat} S={if sBit then 1 else 0} size={size.toNat}) — architecturally UNDEFINED"))
    else if !checkRegSPAlignedFast ps rn then
      some (ps.setStatus (.Exception "SP alignment fault"))
    else if !(ps.getVRegTag vt).isConc then none
    else
      let msz := simdLdSt1Width opcode size
      let idx := Arm64.simdLdSt1SingleLaneIdx q opcode sBit size
      let baseVal := ps.fs.readReg64 rn
      let baseTag := ps.getGprTag rn
      optBind (ps.resolveAddr baseVal baseTag 0#64 msz.bytes) fun ra =>
        if isLoad then
          optBind (readMemPartialSized ps ra msz) fun p =>
            if !p.2.isConc then none
            else
              let v' := Arm64.setSimdLane (ps.fs.readVReg vt) (msz.bytes * 8) idx (p.1.zeroExtend 128)
              applySimdPostIdx (ps.setVReg vt v' .conc) postIdx rn baseVal baseTag rm msz.bytes
        else
          let lane := (Arm64.getSimdLane (ps.fs.readVReg vt) (msz.bytes * 8) idx).truncate 64
          optBind (writeMemPartialSized ps ra lane .conc msz) fun ps1 =>
            applySimdPostIdx ps1 postIdx rn baseVal baseTag rm msz.bytes
  | .simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt =>
    if !Arm64.validSimdLdStSingle scale sBit size || !(selem == 2 || selem == 3 || selem == 4) then
      some (ps.setStatus (.Exception s!"unsupported AdvSIMD: simdLdStSingle (isLoad={if isLoad then 1 else 0} q={if q then 1 else 0} selem={selem} scale={scale.toNat} S={if sBit then 1 else 0} size={size.toNat}) — architecturally UNDEFINED"))
    else if !checkRegSPAlignedFast ps rn then
      some (ps.setStatus (.Exception "SP alignment fault"))
    else if !simdConsecConc ps selem vt then none
    else
      let msz := Arm64.simdLdStSingleWidth scale size
      let idx := Arm64.simdLdStSingleLaneIdx q scale sBit size
      let total := selem * msz.bytes
      let esize := msz.bytes * 8
      let baseVal := ps.fs.readReg64 rn
      let baseTag := ps.getGprTag rn
      optBind (ps.resolveAddr baseVal baseTag 0#64 total) fun ra =>
        if isLoad then
          if !ps.fs.mem.fastCanRead ra.shadowEa total then none
          else
            optBind (readMemPartialSized ps ra msz) fun p0 =>
              optBind (readMemPartialSized ps (resolvedAddrAddOff msz.bytes ra) msz) fun p1 =>
                if !(p0.2.isConc && p1.2.isConc) then none
                else
                  let ps1 := (ps.setVReg vt
                      (Arm64.setSimdLane (ps.fs.readVReg vt) esize idx (p0.1.zeroExtend 128)) .conc).setVReg
                      (vt + 1#5)
                      (Arm64.setSimdLane (ps.fs.readVReg (vt + 1#5)) esize idx (p1.1.zeroExtend 128)) .conc
                  if selem == 2 then
                    applySimdPostIdx ps1 postIdx rn baseVal baseTag rm total
                  else
                    optBind (readMemPartialSized ps (resolvedAddrAddOff (2 * msz.bytes) ra) msz) fun p2 =>
                      if !p2.2.isConc then none
                      else
                        let ps2 := ps1.setVReg (vt + 2#5)
                          (Arm64.setSimdLane (ps.fs.readVReg (vt + 2#5)) esize idx (p2.1.zeroExtend 128)) .conc
                        if selem == 3 then
                          applySimdPostIdx ps2 postIdx rn baseVal baseTag rm total
                        else
                          optBind (readMemPartialSized ps (resolvedAddrAddOff (3 * msz.bytes) ra) msz) fun p3 =>
                            if !p3.2.isConc then none
                            else
                              let ps3 := ps2.setVReg (vt + 3#5)
                                (Arm64.setSimdLane (ps.fs.readVReg (vt + 3#5)) esize idx (p3.1.zeroExtend 128)) .conc
                              applySimdPostIdx ps3 postIdx rn baseVal baseTag rm total
        else
          if !ps.fs.mem.fastCanWrite ra.shadowEa total then none
          else
            let l0 := (Arm64.getSimdLane (ps.fs.readVReg vt) esize idx).truncate 64
            let l1 := (Arm64.getSimdLane (ps.fs.readVReg (vt + 1#5)) esize idx).truncate 64
            optBind (writeMemPartialSized ps ra l0 .conc msz) fun ps1 =>
              optBind (writeMemPartialSized ps1 (resolvedAddrAddOff msz.bytes ra) l1 .conc msz) fun ps2 =>
                if selem == 2 then
                  applySimdPostIdx ps2 postIdx rn baseVal baseTag rm total
                else
                  let l2 := (Arm64.getSimdLane (ps.fs.readVReg (vt + 2#5)) esize idx).truncate 64
                  optBind (writeMemPartialSized ps2 (resolvedAddrAddOff (2 * msz.bytes) ra) l2 .conc msz) fun ps3 =>
                    if selem == 3 then
                      applySimdPostIdx ps3 postIdx rn baseVal baseTag rm total
                    else
                      let l3 := (Arm64.getSimdLane (ps.fs.readVReg (vt + 3#5)) esize idx).truncate 64
                      optBind (writeMemPartialSized ps3 (resolvedAddrAddOff (3 * msz.bytes) ra) l3 .conc msz) fun ps4 =>
                        applySimdPostIdx ps4 postIdx rn baseVal baseTag rm total
  | .simdLdSt1Multi isLoad q _ nregs rn postIdx rm vt =>
    if !checkRegSPAlignedFast ps rn then
      some (ps.setStatus (.Exception "SP alignment fault"))
    else
      let sz := Arm64.SimdMemSize.ofQ q
      let total := nregs * sz.bytes
      let baseVal := ps.fs.readReg64 rn
      let baseTag := ps.getGprTag rn
      if nregs == 0 then
        applySimdPostIdx ps postIdx rn baseVal baseTag rm 0
      else
        optBind (ps.resolveAddr baseVal baseTag 0#64 total) fun ra =>
          if isLoad then
            if !ps.fs.mem.fastCanRead ra.shadowEa total then none
            else
              optBind (loadSimdRegsPartial sz nregs vt ra ps) fun ps1 =>
                applySimdPostIdx ps1 postIdx rn baseVal baseTag rm total
          else
            if !ps.fs.mem.fastCanWrite ra.shadowEa total then none
            else
              optBind (storeSimdRegsPartial sz ps.fs.readVReg ps.getVRegTag nregs vt ra ps) fun ps1 =>
                applySimdPostIdx ps1 postIdx rn baseVal baseTag rm total
  | .simdLdStMulti isLoad q size selem rn postIdx rm vt =>
    if (size == 3#2 && !q) || !(selem == 2 || selem == 3 || selem == 4) then
      some (ps.setStatus (.Exception s!"unsupported AdvSIMD: simdLdStMulti (isLoad={if isLoad then 1 else 0} q={if q then 1 else 0} size={size.toNat} selem={selem}) — architecturally UNDEFINED"))
    else if !checkRegSPAlignedFast ps rn then
      some (ps.setStatus (.Exception "SP alignment fault"))
    else
      let sz := Arm64.SimdMemSize.ofQ q
      let total := selem * sz.bytes
      let baseVal := ps.fs.readReg64 rn
      let baseTag := ps.getGprTag rn
      optBind (ps.resolveAddr baseVal baseTag 0#64 total) fun ra =>
        if isLoad then
          if !ps.fs.mem.fastCanRead ra.shadowEa total then none
          else
            optBind (readMemPartialSimd ps ra sz) fun p0 =>
              optBind (readMemPartialSimd ps (resolvedAddrAddOff sz.bytes ra) sz) fun p1 =>
                if !(p0.2.isConc && p1.2.isConc) then none
                else if selem == 2 then
                  let ps1 := (ps.setVReg vt
                      (Arm64.simdDeinterleaveReg q size 2 0 p0.1 p1.1 0#128 0#128) .conc).setVReg
                      (vt + 1#5)
                      (Arm64.simdDeinterleaveReg q size 2 1 p0.1 p1.1 0#128 0#128) .conc
                  applySimdPostIdx ps1 postIdx rn baseVal baseTag rm total
                else
                  optBind (readMemPartialSimd ps (resolvedAddrAddOff (2 * sz.bytes) ra) sz) fun p2 =>
                    if !p2.2.isConc then none
                    else if selem == 3 then
                      let ps1 := ((ps.setVReg vt
                          (Arm64.simdDeinterleaveReg q size 3 0 p0.1 p1.1 p2.1 0#128) .conc).setVReg
                          (vt + 1#5)
                          (Arm64.simdDeinterleaveReg q size 3 1 p0.1 p1.1 p2.1 0#128) .conc).setVReg
                          (vt + 2#5)
                          (Arm64.simdDeinterleaveReg q size 3 2 p0.1 p1.1 p2.1 0#128) .conc
                      applySimdPostIdx ps1 postIdx rn baseVal baseTag rm total
                    else
                      optBind (readMemPartialSimd ps (resolvedAddrAddOff (3 * sz.bytes) ra) sz) fun p3 =>
                        if !p3.2.isConc then none
                        else
                          let ps1 := (((ps.setVReg vt
                              (Arm64.simdDeinterleaveReg q size 4 0 p0.1 p1.1 p2.1 p3.1) .conc).setVReg
                              (vt + 1#5)
                              (Arm64.simdDeinterleaveReg q size 4 1 p0.1 p1.1 p2.1 p3.1) .conc).setVReg
                              (vt + 2#5)
                              (Arm64.simdDeinterleaveReg q size 4 2 p0.1 p1.1 p2.1 p3.1) .conc).setVReg
                              (vt + 3#5)
                              (Arm64.simdDeinterleaveReg q size 4 3 p0.1 p1.1 p2.1 p3.1) .conc
                          applySimdPostIdx ps1 postIdx rn baseVal baseTag rm total
        else
          if !ps.fs.mem.fastCanWrite ra.shadowEa total || !simdConsecConc ps selem vt then none
          else
            let chunkFn := Arm64.simdInterleaveChunk q size selem vt ps.fs.readVReg
            optBind (storeSimdRegsPartial sz chunkFn (fun _ => .conc) selem vt ra ps) fun ps1 =>
              applySimdPostIdx ps1 postIdx rn baseVal baseTag rm total
  | .simdLd1r q size rn postIdx rm vt =>
    if !checkRegSPAlignedFast ps rn then
      some (ps.setStatus (.Exception "SP alignment fault"))
    else
      let msz := Arm64.MemWidth.ofBits size
      let baseVal := ps.fs.readReg64 rn
      let baseTag := ps.getGprTag rn
      optBind (ps.resolveAddr baseVal baseTag 0#64 msz.bytes) fun ra =>
        optBind (readMemPartialSized ps ra msz) fun p =>
          if !p.2.isConc then none
          else
            let res := fastMapSimdLanes q (msz.bytes * 8) 0#128 (fun _ => p.1.zeroExtend 128)
            applySimdPostIdx (ps.setVReg vt res .conc) postIdx rn baseVal baseTag rm msz.bytes
  | .simdLd2r q size rn postIdx rm vt =>
    if !checkRegSPAlignedFast ps rn then
      some (ps.setStatus (.Exception "SP alignment fault"))
    else
      let msz := Arm64.MemWidth.ofBits size
      let total := 2 * msz.bytes
      let baseVal := ps.fs.readReg64 rn
      let baseTag := ps.getGprTag rn
      optBind (ps.resolveAddr baseVal baseTag 0#64 total) fun ra =>
        if !ps.fs.mem.fastCanRead ra.shadowEa total then none
        else
          optBind (readMemPartialSized ps ra msz) fun p0 =>
            optBind (readMemPartialSized ps (resolvedAddrAddOff msz.bytes ra) msz) fun p1 =>
              if !(p0.2.isConc && p1.2.isConc) then none
              else
                let ps1 := (ps.setVReg vt (Arm64.replicateSimdElem q msz p0.1) .conc).setVReg
                  (vt + 1#5) (Arm64.replicateSimdElem q msz p1.1) .conc
                applySimdPostIdx ps1 postIdx rn baseVal baseTag rm total
  | .simdLd3r q size rn postIdx rm vt =>
    if !checkRegSPAlignedFast ps rn then
      some (ps.setStatus (.Exception "SP alignment fault"))
    else
      let msz := Arm64.MemWidth.ofBits size
      let total := 3 * msz.bytes
      let baseVal := ps.fs.readReg64 rn
      let baseTag := ps.getGprTag rn
      optBind (ps.resolveAddr baseVal baseTag 0#64 total) fun ra =>
        if !ps.fs.mem.fastCanRead ra.shadowEa total then none
        else
          optBind (readMemPartialSized ps ra msz) fun p0 =>
            optBind (readMemPartialSized ps (resolvedAddrAddOff msz.bytes ra) msz) fun p1 =>
              optBind (readMemPartialSized ps (resolvedAddrAddOff (2 * msz.bytes) ra) msz) fun p2 =>
                if !(p0.2.isConc && p1.2.isConc && p2.2.isConc) then none
                else
                  let ps1 := ((ps.setVReg vt (Arm64.replicateSimdElem q msz p0.1) .conc).setVReg
                    (vt + 1#5) (Arm64.replicateSimdElem q msz p1.1) .conc).setVReg
                    (vt + 2#5) (Arm64.replicateSimdElem q msz p2.1) .conc
                  applySimdPostIdx ps1 postIdx rn baseVal baseTag rm total
  | .simdLd4r q size rn postIdx rm vt =>
    if !checkRegSPAlignedFast ps rn then
      some (ps.setStatus (.Exception "SP alignment fault"))
    else
      let msz := Arm64.MemWidth.ofBits size
      let total := 4 * msz.bytes
      let baseVal := ps.fs.readReg64 rn
      let baseTag := ps.getGprTag rn
      optBind (ps.resolveAddr baseVal baseTag 0#64 total) fun ra =>
        if !ps.fs.mem.fastCanRead ra.shadowEa total then none
        else
          optBind (readMemPartialSized ps ra msz) fun p0 =>
            optBind (readMemPartialSized ps (resolvedAddrAddOff msz.bytes ra) msz) fun p1 =>
              optBind (readMemPartialSized ps (resolvedAddrAddOff (2 * msz.bytes) ra) msz) fun p2 =>
                optBind (readMemPartialSized ps (resolvedAddrAddOff (3 * msz.bytes) ra) msz) fun p3 =>
                  if !(p0.2.isConc && p1.2.isConc && p2.2.isConc && p3.2.isConc) then none
                  else
                    let ps1 := (((ps.setVReg vt (Arm64.replicateSimdElem q msz p0.1) .conc).setVReg
                      (vt + 1#5) (Arm64.replicateSimdElem q msz p1.1) .conc).setVReg
                      (vt + 2#5) (Arm64.replicateSimdElem q msz p2.1) .conc).setVReg
                      (vt + 3#5) (Arm64.replicateSimdElem q msz p3.1) .conc
                    applySimdPostIdx ps1 postIdx rn baseVal baseTag rm total
  | _ => none

private theorem vregTag_conc_idsLt (n : Nat) : VRegTag.conc.idsLt n :=
  ⟨fun _ _ => by simp [VRegTag.lo8, ByteTag.idsLt],
   fun _ _ => by simp [VRegTag.hi8, ByteTag.idsLt]⟩

private theorem step_add_step_eq (n : Nat) :
    BitVec.ofNat 64 n + BitVec.ofNat 64 n = BitVec.ofNat 64 (2 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem step_add3_eq (n : Nat) :
    BitVec.ofNat 64 n + BitVec.ofNat 64 n + BitVec.ofNat 64 n = BitVec.ofNat 64 (3 * n) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  have h3 : 3 * n = n + n + n := by omega
  rw [h3]; omega

private theorem setVReg_nextMmapId (ps : Arm64PartialFastState) (v : BitVec 5)
    (val : BitVec 128) (t : VRegTag) : (ps.setVReg v val t).nextMmapId = ps.nextMmapId := by
  simp [Arm64PartialFastState.setVReg, VRegTag.force_eq, forceR32_eq]

private theorem setVRegConc_agrees {ρ : Nat → BitVec 64} {ps : Arm64PartialFastState}
    {s : Arm64.State} (h : ps.Agrees ρ s) (v : BitVec 5) (val : BitVec 128) :
    (ps.setVReg v val .conc).Agrees ρ (s.writeVReg128 v val) :=
  Arm64PartialFastState.setVReg_agrees h v (tag := .conc) rfl (vregTag_conc_idsLt _)

private theorem simdInterleaveChunk_congr {q : Bool} {size : BitVec 2} {selem : Nat} {vt : BitVec 5}
    {f g : BitVec 5 → BitVec 128}
    (hselem : 0 < selem)
    (heq : ∀ j < selem, f (vt + BitVec.ofNat 5 j) = g (vt + BitVec.ofNat 5 j)) :
    ∀ r, Arm64.simdInterleaveChunk q size selem vt f r =
         Arm64.simdInterleaveChunk q size selem vt g r := by
  intro r
  unfold Arm64.simdInterleaveChunk
  dsimp only
  have hfold : ∀ (xs : List Nat) (init : BitVec 128),
      xs.foldl (fun acc j =>
        let idx := (r - vt).toNat * ((if q then 128 else 64) / (8 <<< size.toNat)) + j
        let e := idx / selem
        let sIdx := idx % selem
        let regVal := f (vt + BitVec.ofNat 5 sIdx)
        let lane := Arm64.getSimdLane regVal (8 <<< size.toNat) e
        acc ||| (lane <<< (j * (8 <<< size.toNat)))) init =
      xs.foldl (fun acc j =>
        let idx := (r - vt).toNat * ((if q then 128 else 64) / (8 <<< size.toNat)) + j
        let e := idx / selem
        let sIdx := idx % selem
        let regVal := g (vt + BitVec.ofNat 5 sIdx)
        let lane := Arm64.getSimdLane regVal (8 <<< size.toNat) e
        acc ||| (lane <<< (j * (8 <<< size.toNat)))) init := by
    intro xs
    induction xs with
    | nil => intro _; rfl
    | cons x rest ih =>
      intro init
      simp only [List.foldl_cons]
      have hmod : ((r - vt).toNat * ((if q then 128 else 64) / (8 <<< size.toNat)) + x) % selem < selem :=
        Nat.mod_lt _ hselem
      rw [heq _ hmod]
      exact ih _
  exact hfold _ _

private theorem evalSync_simdLdStSingle_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    {isLoad q postIdx : Bool} {selem : Nat} {rm : BitVec 5}
    {scale : BitVec 2} {sBit : Bool} {size : BitVec 2} {rn : Arm64.Reg} {vt : BitVec 5}
    (hag : ps.Agrees ρ s)
    (hstep : evalSyncFallbackPartial ps
      (.simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt) = some ps') :
    ps'.Agrees ρ (Arm64.execInstPure
      (.simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt) s) ∧
    s.mem.KeepsFrozen (Arm64.execInstPure
      (.simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt) s).mem ∧
    ps'.guardedStatic = ps.guardedStatic ∧
    (GuardedStaticMapped ps →
      GuardedStaticMapped ps' ∧
      GuardedPreserved ps.guardedStatic s.mem
        (Arm64.execInstPure (.simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt) s).mem) := by
  dsimp only [evalSyncFallbackPartial] at hstep
  dsimp only [Arm64.execInstPure]
  by_cases hbad : (!Arm64.validSimdLdStSingle scale sBit size ||
      !(selem == 2 || selem == 3 || selem == 4)) = true
  · simp only [hbad, ↓reduceIte, Option.some.injEq] at hstep ⊢
    subst hstep
    exact ⟨Arm64PartialFastState.setStatus_agrees hag _, keepsFrozen_refl _,
      guarded_of_same_mem rfl (fun _ => rfl) rfl⟩
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
    have hsel : selem = 2 ∨ selem = 3 ∨ selem = 4 := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hbad
      have h := hbad.2
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
      by_cases h2 : selem = 2
      · exact Or.inl h2
      · by_cases h3 : selem = 3
        · exact Or.inr (Or.inl h3)
        · by_cases h4 : selem = 4
          · exact Or.inr (Or.inr h4)
          · exfalso; simp [h2, h3, h4] at h
    rw [checkRegSPAlignedFast_eq hag rn] at hstep
    by_cases hsp : Arm64.checkRegSPAligned s rn
    · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
      by_cases hvc : simdConsecConc ps selem vt
      · simp only [hvc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
        obtain ⟨ra, hra, hstep⟩ := optBind_eq_some hstep
        obtain ⟨_, hre, hval⟩ := Arm64PartialFastState.resolveAddr_sound hra (hag.readReg64_agrees rn)
        simp only [BitVec.add_zero] at hre
        rw [← hre]
        generalize Arm64.simdLdStSingleWidth scale size = msz at hstep hval ⊢
        have hpos : 0 < msz.bytes := by cases msz <;> decide
        have hvEq : ∀ j < selem, s.readVReg128 (vt + BitVec.ofNat 5 j) =
            ps.fs.readVReg (vt + BitVec.ofNat 5 j) := simdConsecConc_sound hag hvc
        cases isLoad
        · simp only [Bool.false_eq_true, ↓reduceIte] at hstep ⊢
          by_cases hcw : ps.fs.mem.fastCanWrite ra.shadowEa (selem * msz.bytes)
          · simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
            have hscw := hag.resolvedAddr_canWrite hval hcw
            simp only [hscw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨ps1, hw0, hstep⟩ := optBind_eq_some hstep
            obtain ⟨ps2, hw1, hstep⟩ := optBind_eq_some hstep
            have hvr0 : s.readVReg128 vt = ps.fs.readVReg vt := by
              simpa using hvEq 0 (by omega)
            have hvr1 : s.readVReg128 (vt + 1#5) = ps.fs.readVReg (vt + 1#5) :=
              hvEq 1 (by omega)
            have hval0 : ps.ResolvedAddrValid msz.bytes ra := by
              have hsub := resolvedAddrValid_addOff hag hval (k := 0) (subLen := msz.bytes)
                (by rcases hsel with rfl | rfl | rfl <;> omega) hpos
              cases ra <;> simpa [resolvedAddrAddOff] using hsub
            obtain ⟨_, hkf0, hag1, hm1, hids0⟩ :=
              writeMemPartialSized_sound hag hval0 (tag := .conc) rfl trivial hw0
            obtain ⟨hgs0, hperm0, hgp0⟩ :=
              writeMemPartialSized_guarded hag hval0
                (av := (Arm64.getSimdLane (ps.fs.readVReg vt) (msz.bytes * 8)
                  (Arm64.simdLdStSingleLaneIdx q scale sBit size)).truncate 64) hw0
            have hval1 := resolvedAddrValid_of_mmaps_eq hm1.symm
              (resolvedAddrValid_addOff hag hval (k := msz.bytes) (subLen := msz.bytes)
                (by rcases hsel with rfl | rfl | rfl <;> omega) hpos)
            obtain ⟨_, hkf1, hag2, hm2, hids1⟩ :=
              writeMemPartialSized_sound hag1 hval1 (tag := .conc) rfl trivial hw1
            obtain ⟨hgs1, hperm1, hgp1⟩ :=
              writeMemPartialSized_guarded hag1 hval1
                (av := (Arm64.getSimdLane (ps.fs.readVReg (vt + 1#5)) (msz.bytes * 8)
                  (Arm64.simdLdStSingleLaneIdx q scale sBit size)).truncate 64) hw1
            rw [resolvedAddrAddOff_realEa] at hkf1 hag2 hgp1
            obtain ⟨hgs01, hperm01, hgp01⟩ := guarded_write_trans hgs0 hperm0 hgp0 hgs1 hperm1 hgp1
            rw [hvr0, hvr1]
            rcases hsel with rfl | rfl | rfl
            · simp only [beq_self_eq_true, ↓reduceIte] at hstep
              exact applySimdPostIdx_guarded_sound hag2 (keepsFrozen_trans hkf0 hkf1)
                hgs01 hperm01 hgp01 rfl
                (hre ▸ hag.readReg64_agrees rn) ((hids1.trans hids0) ▸ hag.readReg64_idsLt rn) hstep
            · simp only [show (3 == 2) = false from rfl, beq_self_eq_true,
                Bool.false_eq_true, ↓reduceIte] at hstep ⊢
              obtain ⟨ps3, hw2, hstep⟩ := optBind_eq_some hstep
              have hvr2 : s.readVReg128 (vt + 2#5) = ps.fs.readVReg (vt + 2#5) := hvEq 2 (by omega)
              have hval2 := resolvedAddrValid_of_mmaps_eq (hm2.trans hm1).symm
                (resolvedAddrValid_addOff hag hval (k := 2 * msz.bytes) (subLen := msz.bytes) (by omega) hpos)
              obtain ⟨_, hkf2, hag3, _, hids2⟩ :=
                writeMemPartialSized_sound hag2 hval2 (tag := .conc) rfl trivial hw2
              obtain ⟨hgs2, hperm2, hgp2⟩ :=
                writeMemPartialSized_guarded hag2 hval2
                  (av := (Arm64.getSimdLane (ps.fs.readVReg (vt + 2#5)) (msz.bytes * 8)
                    (Arm64.simdLdStSingleLaneIdx q scale sBit size)).truncate 64) hw2
              rw [resolvedAddrAddOff_realEa, ← step_add_step_eq] at hkf2 hag3 hgp2
              rw [← BitVec.add_assoc] at hkf2 hag3 hgp2
              obtain ⟨hgs02, hperm02, hgp02⟩ :=
                guarded_write_trans hgs01 hperm01 hgp01 hgs2 hperm2 hgp2
              rw [hvr2]
              exact applySimdPostIdx_guarded_sound hag3
                (keepsFrozen_trans (keepsFrozen_trans hkf0 hkf1) hkf2)
                hgs02 hperm02 hgp02 rfl
                (hre ▸ hag.readReg64_agrees rn)
                ((hids2.trans (hids1.trans hids0)) ▸ hag.readReg64_idsLt rn) hstep
            · simp only [show (4 == 2) = false from rfl, show (4 == 3) = false from rfl,
                Bool.false_eq_true, ↓reduceIte] at hstep ⊢
              obtain ⟨ps3, hw2, hstep⟩ := optBind_eq_some hstep
              obtain ⟨ps4, hw3, hstep⟩ := optBind_eq_some hstep
              have hvr2 : s.readVReg128 (vt + 2#5) = ps.fs.readVReg (vt + 2#5) := hvEq 2 (by omega)
              have hvr3 : s.readVReg128 (vt + 3#5) = ps.fs.readVReg (vt + 3#5) := hvEq 3 (by omega)
              have hval2 := resolvedAddrValid_of_mmaps_eq (hm2.trans hm1).symm
                (resolvedAddrValid_addOff hag hval (k := 2 * msz.bytes) (subLen := msz.bytes) (by omega) hpos)
              obtain ⟨_, hkf2, hag3, hm3, hids2⟩ :=
                writeMemPartialSized_sound hag2 hval2 (tag := .conc) rfl trivial hw2
              obtain ⟨hgs2, hperm2, hgp2⟩ :=
                writeMemPartialSized_guarded hag2 hval2
                  (av := (Arm64.getSimdLane (ps.fs.readVReg (vt + 2#5)) (msz.bytes * 8)
                    (Arm64.simdLdStSingleLaneIdx q scale sBit size)).truncate 64) hw2
              have hval3 := resolvedAddrValid_of_mmaps_eq (hm3.trans (hm2.trans hm1)).symm
                (resolvedAddrValid_addOff hag hval (k := 3 * msz.bytes) (subLen := msz.bytes) (by omega) hpos)
              obtain ⟨_, hkf3, hag4, _, hids3⟩ :=
                writeMemPartialSized_sound hag3 hval3 (tag := .conc) rfl trivial hw3
              obtain ⟨hgs3, hperm3, hgp3⟩ :=
                writeMemPartialSized_guarded hag3 hval3
                  (av := (Arm64.getSimdLane (ps.fs.readVReg (vt + 3#5)) (msz.bytes * 8)
                    (Arm64.simdLdStSingleLaneIdx q scale sBit size)).truncate 64) hw3
              rw [resolvedAddrAddOff_realEa, ← step_add_step_eq] at hkf2 hag3 hgp2
              simp only [resolvedAddrAddOff_realEa, ← step_add_step_eq, ← step_add3_eq] at hkf3 hag4 hgp3
              rw [hvr2, hvr3]
              simp only [BitVec.add_assoc] at hkf2 hag3 hkf3 hag4 hgp2 hgp3 ⊢
              obtain ⟨hgs02, hperm02, hgp02⟩ :=
                guarded_write_trans hgs01 hperm01 hgp01 hgs2 hperm2 hgp2
              obtain ⟨hgs03, hperm03, hgp03⟩ :=
                guarded_write_trans hgs02 hperm02 hgp02 hgs3 hperm3 hgp3
              exact applySimdPostIdx_guarded_sound hag4
                (keepsFrozen_trans (keepsFrozen_trans (keepsFrozen_trans hkf0 hkf1) hkf2) hkf3)
                hgs03 hperm03 hgp03 rfl
                (hre ▸ hag.readReg64_agrees rn)
                ((hids3.trans (hids2.trans (hids1.trans hids0))) ▸ hag.readReg64_idsLt rn) hstep
          · simp only [hcw, Bool.not_false, ↓reduceIte] at hstep; cases hstep
        · simp only [↓reduceIte] at hstep ⊢
          by_cases hcr : ps.fs.mem.fastCanRead ra.shadowEa (selem * msz.bytes)
          · simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
            have hscr := (hag.resolvedAddr_canRead hval hcr).1
            simp only [hscr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            obtain ⟨⟨v0, t0⟩, hr0, hstep⟩ := optBind_eq_some hstep
            obtain ⟨⟨v1, t1⟩, hr1, hstep⟩ := optBind_eq_some hstep
            by_cases hc01 : (t0.isConc && t1.isConc) = true
            · simp only [hc01, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
              obtain ⟨hc0, hc1⟩ := (Bool.and_eq_true _ _).mp hc01
              have hval0 : ps.ResolvedAddrValid msz.bytes ra := by
                have hsub := resolvedAddrValid_addOff hag hval (k := 0) (subLen := msz.bytes)
                  (by rcases hsel with rfl | rfl | rfl <;> omega) hpos
                cases ra <;> simpa [resolvedAddrAddOff] using hsub
              have hval1 := resolvedAddrValid_addOff hag hval (k := msz.bytes) (subLen := msz.bytes)
                (by rcases hsel with rfl | rfl | rfl <;> omega) hpos
              obtain ⟨_, ht0, _⟩ := readMemPartialSized_sound hag hval0 hr0
              obtain ⟨_, ht1, _⟩ := readMemPartialSized_sound hag hval1 hr1
              rw [resolvedAddrAddOff_realEa] at ht1
              have he0 : s.mem.readSized msz false (ra.realEa ρ) = v0 := by
                rw [regTag_eq_conc_of_isConc hc0] at ht0; exact ht0
              have he1 : s.mem.readSized msz false (ra.realEa ρ + BitVec.ofNat 64 msz.bytes) = v1 := by
                rw [regTag_eq_conc_of_isConc hc1] at ht1; exact ht1
              have hvr0 : s.readVReg128 vt = ps.fs.readVReg vt := by
                simpa using hvEq 0 (by omega)
              have hvr1 : s.readVReg128 (vt + 1#5) = ps.fs.readVReg (vt + 1#5) :=
                hvEq 1 (by omega)
              have hag1 := setVRegConc_agrees
                (setVRegConc_agrees hag vt
                  (Arm64.setSimdLane (ps.fs.readVReg vt) (msz.bytes * 8)
                    (Arm64.simdLdStSingleLaneIdx q scale sBit size) (v0.zeroExtend 128)))
                (vt + 1#5)
                (Arm64.setSimdLane (ps.fs.readVReg (vt + 1#5)) (msz.bytes * 8)
                  (Arm64.simdLdStSingleLaneIdx q scale sBit size) (v1.zeroExtend 128))
              rw [he0, he1, hvr0, hvr1]
              rcases hsel with rfl | rfl | rfl
              · simp only [beq_self_eq_true, ↓reduceIte] at hstep
                exact applySimdPostIdx_guarded_sound hag1 (keepsFrozen_refl _)
                  (by simp) (fun _ => by simp) (fun _ => GuardedPreserved.refl _ _) rfl
                  (hre ▸ hag.readReg64_agrees rn)
                  (by simp only [setVReg_nextMmapId]; exact hag.readReg64_idsLt rn) hstep
              · simp only [show (3 == 2) = false from rfl, beq_self_eq_true,
                  Bool.false_eq_true, ↓reduceIte] at hstep ⊢
                obtain ⟨⟨v2, t2⟩, hr2, hstep⟩ := optBind_eq_some hstep
                by_cases hc2 : t2.isConc
                · simp only [hc2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
                  have hval2 := resolvedAddrValid_addOff hag hval (k := 2 * msz.bytes) (subLen := msz.bytes) (by omega) hpos
                  obtain ⟨_, ht2, _⟩ := readMemPartialSized_sound hag hval2 hr2
                  rw [resolvedAddrAddOff_realEa, ← step_add_step_eq] at ht2
                  have he2 : s.mem.readSized msz false (ra.realEa ρ + BitVec.ofNat 64 msz.bytes + BitVec.ofNat 64 msz.bytes) = v2 := by
                    rw [BitVec.add_assoc]; rw [regTag_eq_conc_of_isConc hc2] at ht2; exact ht2
                  have hvr2 : s.readVReg128 (vt + 2#5) = ps.fs.readVReg (vt + 2#5) := hvEq 2 (by omega)
                  rw [he2, hvr2]
                  have hag2 := setVRegConc_agrees hag1 (vt + 2#5)
                    (Arm64.setSimdLane (ps.fs.readVReg (vt + 2#5)) (msz.bytes * 8)
                      (Arm64.simdLdStSingleLaneIdx q scale sBit size) (v2.zeroExtend 128))
                  exact applySimdPostIdx_guarded_sound hag2 (keepsFrozen_refl _)
                    (by simp) (fun _ => by simp) (fun _ => GuardedPreserved.refl _ _) rfl
                    (hre ▸ hag.readReg64_agrees rn)
                    (by simp only [setVReg_nextMmapId]; exact hag.readReg64_idsLt rn) hstep
                · simp only [hc2, Bool.not_false, ↓reduceIte] at hstep; cases hstep
              · simp only [show (4 == 2) = false from rfl, show (4 == 3) = false from rfl,
                  Bool.false_eq_true, ↓reduceIte] at hstep ⊢
                obtain ⟨⟨v2, t2⟩, hr2, hstep⟩ := optBind_eq_some hstep
                by_cases hc2 : t2.isConc
                · simp only [hc2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
                  obtain ⟨⟨v3, t3⟩, hr3, hstep⟩ := optBind_eq_some hstep
                  by_cases hc3 : t3.isConc
                  · simp only [hc3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
                    have hval2 := resolvedAddrValid_addOff hag hval (k := 2 * msz.bytes) (subLen := msz.bytes) (by omega) hpos
                    have hval3 := resolvedAddrValid_addOff hag hval (k := 3 * msz.bytes) (subLen := msz.bytes) (by omega) hpos
                    obtain ⟨_, ht2, _⟩ := readMemPartialSized_sound hag hval2 hr2
                    obtain ⟨_, ht3, _⟩ := readMemPartialSized_sound hag hval3 hr3
                    rw [resolvedAddrAddOff_realEa, ← step_add_step_eq] at ht2
                    rw [resolvedAddrAddOff_realEa, ← step_add3_eq] at ht3
                    have he2 : s.mem.readSized msz false (ra.realEa ρ + BitVec.ofNat 64 msz.bytes + BitVec.ofNat 64 msz.bytes) = v2 := by
                      rw [BitVec.add_assoc]; rw [regTag_eq_conc_of_isConc hc2] at ht2; exact ht2
                    have he3 : s.mem.readSized msz false (ra.realEa ρ + BitVec.ofNat 64 msz.bytes + BitVec.ofNat 64 msz.bytes + BitVec.ofNat 64 msz.bytes) = v3 := by
                      rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc (BitVec.ofNat 64 msz.bytes)]
                      rw [regTag_eq_conc_of_isConc hc3] at ht3; exact ht3
                    have hvr2 : s.readVReg128 (vt + 2#5) = ps.fs.readVReg (vt + 2#5) := hvEq 2 (by omega)
                    have hvr3 : s.readVReg128 (vt + 3#5) = ps.fs.readVReg (vt + 3#5) := hvEq 3 (by omega)
                    rw [he2, he3, hvr2, hvr3]
                    have hag2 := setVRegConc_agrees hag1 (vt + 2#5)
                      (Arm64.setSimdLane (ps.fs.readVReg (vt + 2#5)) (msz.bytes * 8)
                        (Arm64.simdLdStSingleLaneIdx q scale sBit size) (v2.zeroExtend 128))
                    have hag3 := setVRegConc_agrees hag2 (vt + 3#5)
                      (Arm64.setSimdLane (ps.fs.readVReg (vt + 3#5)) (msz.bytes * 8)
                        (Arm64.simdLdStSingleLaneIdx q scale sBit size) (v3.zeroExtend 128))
                    exact applySimdPostIdx_guarded_sound hag3 (keepsFrozen_refl _)
                      (by simp) (fun _ => by simp) (fun _ => GuardedPreserved.refl _ _) rfl
                      (hre ▸ hag.readReg64_agrees rn)
                      (by simp only [setVReg_nextMmapId]; exact hag.readReg64_idsLt rn) hstep
                  · simp only [hc3, Bool.not_false, ↓reduceIte] at hstep; cases hstep
                · simp only [hc2, Bool.not_false, ↓reduceIte] at hstep; cases hstep
            · simp only [hc01, Bool.not_false, ↓reduceIte] at hstep; cases hstep
          · simp only [hcr, Bool.not_false, ↓reduceIte] at hstep; cases hstep
      · simp only [hvc, Bool.not_false, ↓reduceIte] at hstep; cases hstep
    · simp only [hsp, Bool.not_false, ↓reduceIte, Option.some.injEq] at hstep ⊢
      subst hstep
      exact ⟨Arm64PartialFastState.setStatus_agrees hag _, keepsFrozen_refl _,
        guarded_of_same_mem rfl (fun _ => rfl) rfl⟩

private theorem evalSync_simdLdStMulti_sound {ρ : Nat → BitVec 64}
    {ps ps' : Arm64PartialFastState} {s : Arm64.State}
    {isLoad q : Bool} {size : BitVec 2} {selem : Nat} {rn : Arm64.Reg}
    {postIdx : Bool} {rm vt : BitVec 5}
    (hag : ps.Agrees ρ s)
    (hstep : evalSyncFallbackPartial ps
      (.simdLdStMulti isLoad q size selem rn postIdx rm vt) = some ps') :
    ps'.Agrees ρ (Arm64.execInstPure
      (.simdLdStMulti isLoad q size selem rn postIdx rm vt) s) ∧
    s.mem.KeepsFrozen (Arm64.execInstPure
      (.simdLdStMulti isLoad q size selem rn postIdx rm vt) s).mem ∧
    ps'.guardedStatic = ps.guardedStatic ∧
    (GuardedStaticMapped ps →
      GuardedStaticMapped ps' ∧
      GuardedPreserved ps.guardedStatic s.mem
        (Arm64.execInstPure (.simdLdStMulti isLoad q size selem rn postIdx rm vt) s).mem) := by
  dsimp only [evalSyncFallbackPartial] at hstep
  dsimp only [Arm64.execInstPure]
  by_cases hbad : ((size == 3#2 && !q) || !(selem == 2 || selem == 3 || selem == 4)) = true
  · simp only [hbad, ↓reduceIte, Option.some.injEq] at hstep ⊢
    subst hstep
    exact ⟨Arm64PartialFastState.setStatus_agrees hag _, keepsFrozen_refl _,
      guarded_of_same_mem rfl (fun _ => rfl) rfl⟩
  · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
    have hsel : selem = 2 ∨ selem = 3 ∨ selem = 4 := by
      simp only [Bool.or_eq_true, Bool.not_eq_true', not_or] at hbad
      have h := hbad.2
      simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne] at h
      by_cases h2 : selem = 2
      · exact Or.inl h2
      · by_cases h3 : selem = 3
        · exact Or.inr (Or.inl h3)
        · by_cases h4 : selem = 4
          · exact Or.inr (Or.inr h4)
          · exfalso; simp [h2, h3, h4] at h
    rw [checkRegSPAlignedFast_eq hag rn] at hstep
    by_cases hsp : Arm64.checkRegSPAligned s rn
    · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
      obtain ⟨ra, hra, hstep⟩ := optBind_eq_some hstep
      obtain ⟨_, hre, hval⟩ := Arm64PartialFastState.resolveAddr_sound hra (hag.readReg64_agrees rn)
      simp only [BitVec.add_zero] at hre
      rw [← hre]
      generalize Arm64.SimdMemSize.ofQ q = sz at hstep hval ⊢
      have hpos : 0 < sz.bytes := by cases sz <;> decide
      cases isLoad
      · simp only [Bool.false_eq_true, ↓reduceIte] at hstep ⊢
        by_cases hguard : (!ps.fs.mem.fastCanWrite ra.shadowEa (selem * sz.bytes) ||
            !simdConsecConc ps selem vt) = true
        · simp only [hguard, ↓reduceIte] at hstep; cases hstep
        · simp only [hguard, Bool.false_eq_true, ↓reduceIte] at hstep
          have hcw : ps.fs.mem.fastCanWrite ra.shadowEa (selem * sz.bytes) = true := by
            revert hguard; cases ps.fs.mem.fastCanWrite ra.shadowEa (selem * sz.bytes) <;> simp
          have hvc : simdConsecConc ps selem vt = true := by
            revert hguard; cases simdConsecConc ps selem vt <;> simp
          obtain ⟨ps1, hst, hstep⟩ := optBind_eq_some hstep
          have hscw := hag.resolvedAddr_canWrite hval hcw
          simp only [hscw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          have hchunk : ∀ r, Arm64.simdInterleaveChunk q size selem vt s.readVReg128 r =
              Arm64.simdInterleaveChunk q size selem vt ps.fs.readVReg r :=
            simdInterleaveChunk_congr (by rcases hsel with rfl | rfl | rfl <;> omega)
              (simdConsecConc_sound hag hvc)
          obtain ⟨hkf, hag1, _, hids1⟩ := storeSimdRegsPartial_sound
            (aRdVal := Arm64.simdInterleaveChunk q size selem vt s.readVReg128) hag hval
            (fun r => ⟨by simp [VRegTag.agrees, hchunk r], vregTag_conc_idsLt _⟩) hst
          obtain ⟨hgs1, hperm1, hgp1⟩ := storeSimdRegsPartial_guarded
            (aRdVal := Arm64.simdInterleaveChunk q size selem vt s.readVReg128) hag hval
            (fun r => ⟨by simp [VRegTag.agrees, hchunk r], vregTag_conc_idsLt _⟩) hst
          exact applySimdPostIdx_guarded_sound hag1 hkf hgs1 hperm1 hgp1 rfl
            (hre ▸ hag.readReg64_agrees rn) (hids1 ▸ hag.readReg64_idsLt rn) hstep
      · simp only [↓reduceIte] at hstep ⊢
        by_cases hcr : ps.fs.mem.fastCanRead ra.shadowEa (selem * sz.bytes)
        · simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
          have hscr := (hag.resolvedAddr_canRead hval hcr).1
          simp only [hscr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨⟨c0, t0⟩, hr0, hstep⟩ := optBind_eq_some hstep
          obtain ⟨⟨c1, t1⟩, hr1, hstep⟩ := optBind_eq_some hstep
          by_cases hc01 : (t0.isConc && t1.isConc) = true
          · simp only [hc01, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
            obtain ⟨hc0, hc1⟩ := (Bool.and_eq_true _ _).mp hc01
            have hval0 : ps.ResolvedAddrValid sz.bytes ra := by
              have hsub := resolvedAddrValid_addOff hag hval (k := 0) (subLen := sz.bytes)
                (by rcases hsel with rfl | rfl | rfl <;> omega) hpos
              cases ra <;> simpa [resolvedAddrAddOff] using hsub
            have hval1 := resolvedAddrValid_addOff hag hval (k := sz.bytes) (subLen := sz.bytes)
              (by rcases hsel with rfl | rfl | rfl <;> omega) hpos
            obtain ⟨_, ht0, _⟩ := readMemPartialSimd_sound hag hval0 hr0
            obtain ⟨_, ht1, _⟩ := readMemPartialSimd_sound hag hval1 hr1
            rw [resolvedAddrAddOff_realEa] at ht1
            have he0 : s.mem.readSimdSized sz (ra.realEa ρ) = c0 := by
              rw [vregTag_eq_conc_of_isConc hc0] at ht0; exact ht0
            have he1 : s.mem.readSimdSized sz (ra.realEa ρ + BitVec.ofNat 64 sz.bytes) = c1 := by
              rw [vregTag_eq_conc_of_isConc hc1] at ht1; exact ht1
            rw [he0, he1]
            rcases hsel with rfl | rfl | rfl
            · simp only [beq_self_eq_true, ↓reduceIte] at hstep
              have hag1 := setVRegConc_agrees
                (setVRegConc_agrees hag vt (Arm64.simdDeinterleaveReg q size 2 0 c0 c1 0#128 0#128))
                (vt + 1#5) (Arm64.simdDeinterleaveReg q size 2 1 c0 c1 0#128 0#128)
              exact applySimdPostIdx_guarded_sound hag1 (keepsFrozen_refl _)
                (by simp) (fun _ => by simp) (fun _ => GuardedPreserved.refl _ _) rfl
                (hre ▸ hag.readReg64_agrees rn)
                (by simp only [setVReg_nextMmapId]; exact hag.readReg64_idsLt rn) hstep
            · simp only [show (3 == 2) = false from rfl, beq_self_eq_true,
                Bool.false_eq_true, ↓reduceIte] at hstep ⊢
              obtain ⟨⟨c2, t2⟩, hr2, hstep⟩ := optBind_eq_some hstep
              by_cases hc2 : t2.isConc
              · simp only [hc2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
                have hval2 := resolvedAddrValid_addOff hag hval (k := 2 * sz.bytes) (subLen := sz.bytes) (by omega) hpos
                obtain ⟨_, ht2, _⟩ := readMemPartialSimd_sound hag hval2 hr2
                rw [resolvedAddrAddOff_realEa, ← step_add_step_eq] at ht2
                have he2 : s.mem.readSimdSized sz (ra.realEa ρ + BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes) = c2 := by
                  rw [BitVec.add_assoc]; rw [vregTag_eq_conc_of_isConc hc2] at ht2; exact ht2
                rw [he2]
                have hag1 := setVRegConc_agrees
                  (setVRegConc_agrees
                    (setVRegConc_agrees hag vt (Arm64.simdDeinterleaveReg q size 3 0 c0 c1 c2 0#128))
                    (vt + 1#5) (Arm64.simdDeinterleaveReg q size 3 1 c0 c1 c2 0#128))
                  (vt + 2#5) (Arm64.simdDeinterleaveReg q size 3 2 c0 c1 c2 0#128)
                exact applySimdPostIdx_guarded_sound hag1 (keepsFrozen_refl _)
                  (by simp) (fun _ => by simp) (fun _ => GuardedPreserved.refl _ _) rfl
                  (hre ▸ hag.readReg64_agrees rn)
                  (by simp only [setVReg_nextMmapId]; exact hag.readReg64_idsLt rn) hstep
              · simp only [hc2, Bool.not_false, ↓reduceIte] at hstep; cases hstep
            · simp only [show (4 == 2) = false from rfl, show (4 == 3) = false from rfl,
                Bool.false_eq_true, ↓reduceIte] at hstep ⊢
              obtain ⟨⟨c2, t2⟩, hr2, hstep⟩ := optBind_eq_some hstep
              by_cases hc2 : t2.isConc
              · simp only [hc2, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
                obtain ⟨⟨c3, t3⟩, hr3, hstep⟩ := optBind_eq_some hstep
                by_cases hc3 : t3.isConc
                · simp only [hc3, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
                  have hval2 := resolvedAddrValid_addOff hag hval (k := 2 * sz.bytes) (subLen := sz.bytes) (by omega) hpos
                  have hval3 := resolvedAddrValid_addOff hag hval (k := 3 * sz.bytes) (subLen := sz.bytes) (by omega) hpos
                  obtain ⟨_, ht2, _⟩ := readMemPartialSimd_sound hag hval2 hr2
                  obtain ⟨_, ht3, _⟩ := readMemPartialSimd_sound hag hval3 hr3
                  rw [resolvedAddrAddOff_realEa, ← step_add_step_eq] at ht2
                  rw [resolvedAddrAddOff_realEa, ← step_add3_eq] at ht3
                  have he2 : s.mem.readSimdSized sz (ra.realEa ρ + BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes) = c2 := by
                    rw [BitVec.add_assoc]; rw [vregTag_eq_conc_of_isConc hc2] at ht2; exact ht2
                  have he3 : s.mem.readSimdSized sz (ra.realEa ρ + BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes + BitVec.ofNat 64 sz.bytes) = c3 := by
                    rw [BitVec.add_assoc, BitVec.add_assoc, ← BitVec.add_assoc (BitVec.ofNat 64 sz.bytes)]
                    rw [vregTag_eq_conc_of_isConc hc3] at ht3; exact ht3
                  rw [he2, he3]
                  have hag1 := setVRegConc_agrees
                    (setVRegConc_agrees
                      (setVRegConc_agrees
                        (setVRegConc_agrees hag vt (Arm64.simdDeinterleaveReg q size 4 0 c0 c1 c2 c3))
                        (vt + 1#5) (Arm64.simdDeinterleaveReg q size 4 1 c0 c1 c2 c3))
                      (vt + 2#5) (Arm64.simdDeinterleaveReg q size 4 2 c0 c1 c2 c3))
                    (vt + 3#5) (Arm64.simdDeinterleaveReg q size 4 3 c0 c1 c2 c3)
                  exact applySimdPostIdx_guarded_sound hag1 (keepsFrozen_refl _)
                    (by simp) (fun _ => by simp) (fun _ => GuardedPreserved.refl _ _) rfl
                    (hre ▸ hag.readReg64_agrees rn)
                    (by simp only [setVReg_nextMmapId]; exact hag.readReg64_idsLt rn) hstep
                · simp only [hc3, Bool.not_false, ↓reduceIte] at hstep; cases hstep
              · simp only [hc2, Bool.not_false, ↓reduceIte] at hstep; cases hstep
          · simp only [hc01, Bool.not_false, ↓reduceIte] at hstep; cases hstep
        · simp only [hcr, Bool.not_false, ↓reduceIte] at hstep; cases hstep
    · simp only [hsp, Bool.not_false, ↓reduceIte, Option.some.injEq] at hstep ⊢
      subst hstep
      exact ⟨Arm64PartialFastState.setStatus_agrees hag _, keepsFrozen_refl _,
        guarded_of_same_mem rfl (fun _ => rfl) rfl⟩

/-- Guarded soundness of Tier 3 rare non-temporal and SIMD structure memory evaluation. -/
theorem evalSyncFallbackPartial_guarded_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} {inst : Arm64.Instr}
    (hag : ps.Agrees ρ s)
    (hstep : evalSyncFallbackPartial ps inst = some ps') :
    ps'.Agrees ρ (Arm64.execInstPure inst s) ∧
    s.mem.KeepsFrozen (Arm64.execInstPure inst s).mem ∧
    inst ≠ .system false 0#16 ∧
    ps'.guardedStatic = ps.guardedStatic ∧
    (GuardedStaticMapped ps →
      GuardedStaticMapped ps' ∧
      GuardedPreserved ps.guardedStatic s.mem (Arm64.execInstPure inst s).mem) := by
  have hnsvc : inst ≠ .system false 0#16 := by
    intro h; subst h; cases hstep
  have hmain : ps'.Agrees ρ (Arm64.execInstPure inst s) ∧
      s.mem.KeepsFrozen (Arm64.execInstPure inst s).mem ∧
      ps'.guardedStatic = ps.guardedStatic ∧
      (GuardedStaticMapped ps →
        GuardedStaticMapped ps' ∧
        GuardedPreserved ps.guardedStatic s.mem (Arm64.execInstPure inst s).mem) := by
    cases inst with
    | ldnp sz rn rt rt2 offset =>
      dsimp only [evalSyncFallbackPartial] at hstep
      dsimp only [Arm64.execInstPure, Arm64.execLdp, Arm64.checkAddrSPAligned,
        Arm64.AddrMode.baseReg, Arm64.evalAddrMode]
      rw [checkRegSPAlignedFast_eq hag rn] at hstep
      by_cases hsp : Arm64.checkRegSPAligned s rn
      · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
        obtain ⟨ra, hra, hstep⟩ := optBind_eq_some hstep
        obtain ⟨⟨v1, t1⟩, hr1, hstep⟩ := optBind_eq_some hstep
        obtain ⟨⟨v2, t2⟩, hr2, hstep⟩ := optBind_eq_some hstep
        obtain ⟨ps1, hw1, hstep⟩ := optBind_eq_some hstep
        obtain ⟨ps2, hw2, hstep⟩ := optBind_eq_some hstep
        injection hstep with hstep; subst hstep
        obtain ⟨_, hre, hval⟩ := Arm64PartialFastState.resolveAddr_sound hra (hag.readReg64_agrees rn)
        have hpos : 0 < (ldnpMemWidth sz).bytes := by cases sz <;> decide
        have hv0 : ps.ResolvedAddrValid (ldnpMemWidth sz).bytes ra := by
          have hsub := resolvedAddrValid_addOff hag hval (k := 0) (by omega) hpos
          cases ra <;> simpa [resolvedAddrAddOff] using hsub
        have hv1 := resolvedAddrValid_addOff hag hval
          (k := (ldnpMemWidth sz).bytes) (subLen := (ldnpMemWidth sz).bytes) (by omega) hpos
        obtain ⟨hcr1, ht1, hi1⟩ := readMemPartialSized_sound hag hv0 hr1
        obtain ⟨hcr2, ht2, hi2⟩ := readMemPartialSized_sound hag hv1 hr2
        rw [resolvedAddrAddOff_realEa] at hcr2 ht2
        obtain ⟨hag1, hids1⟩ := setRegWidthPartial_agrees hag ht1 hi1 hw1
        obtain ⟨hag2, _⟩ := setRegWidthPartial_agrees hag1 ht2 (hids1 ▸ hi2) hw2
        obtain ⟨hfm1, hgs1⟩ := setRegWidthPartial_same hw1
        obtain ⟨hfm2, hgs2⟩ := setRegWidthPartial_same hw2
        cases sz <;>
          (dsimp only [ldnpMemWidth, memWidthToRegWidth, AsmCore.MemWidth.bytes] at hcr1 hcr2 hag2 ⊢;
           rw [← hre]
           simp only [hcr1, hcr2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
           exact ⟨Arm64PartialFastState.advancePc_agrees hag2, keepsFrozen_refl _,
             guarded_of_same_mem (by simp [hgs2, hgs1]) (fun _ => by simp [hfm2, hfm1]) rfl⟩)
      · simp only [hsp, Bool.not_false, ↓reduceIte, Option.some.injEq] at hstep ⊢
        subst hstep
        exact ⟨Arm64PartialFastState.setStatus_agrees hag _, keepsFrozen_refl _,
          guarded_of_same_mem rfl (fun _ => rfl) rfl⟩
    | stnp sz rn rt rt2 offset =>
      dsimp only [evalSyncFallbackPartial] at hstep
      dsimp only [Arm64.execInstPure, Arm64.execStp, Arm64.checkAddrSPAligned,
        Arm64.AddrMode.baseReg, Arm64.evalAddrMode]
      rw [checkRegSPAlignedFast_eq hag rn] at hstep
      by_cases hsp : Arm64.checkRegSPAligned s rn
      · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
        obtain ⟨ra, hra, hstep⟩ := optBind_eq_some hstep
        by_cases hcw : ps.fs.mem.fastCanWrite ra.shadowEa (2 * (ldnpMemWidth sz).bytes)
        · simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
          obtain ⟨ps1, hw1, hstep⟩ := optBind_eq_some hstep
          obtain ⟨ps2, hw2, hstep⟩ := optBind_eq_some hstep
          injection hstep with hstep; subst hstep
          obtain ⟨_, hre, hval⟩ := Arm64PartialFastState.resolveAddr_sound hra (hag.readReg64_agrees rn)
          have hpos : 0 < (ldnpMemWidth sz).bytes := by cases sz <;> decide
          have hv0 : ps.ResolvedAddrValid (ldnpMemWidth sz).bytes ra := by
            have hsub := resolvedAddrValid_addOff hag hval (k := 0) (by omega) hpos
            cases ra <;> simpa [resolvedAddrAddOff] using hsub
          have hv1 := resolvedAddrValid_addOff hag hval
            (k := (ldnpMemWidth sz).bytes) (subLen := (ldnpMemWidth sz).bytes) (by omega) hpos
          obtain ⟨hcw1, hkf1, hag1, hm1, hids1⟩ :=
            writeMemPartialSized_sound hag hv0 (hag.readReg64_agrees rt) (hag.readReg64_idsLt rt) hw1
          obtain ⟨hgs1, hperm1, hgp1⟩ :=
            writeMemPartialSized_guarded hag hv0 (av := s.readReg64 rt) hw1
          obtain ⟨hcw2, hkf2, hag2, _, _⟩ :=
            writeMemPartialSized_sound hag1 (resolvedAddrValid_of_mmaps_eq hm1.symm hv1)
              (hag.readReg64_agrees rt2) (hids1 ▸ hag.readReg64_idsLt rt2) hw2
          obtain ⟨hgs2, hperm2, hgp2⟩ :=
            writeMemPartialSized_guarded hag1 (resolvedAddrValid_of_mmaps_eq hm1.symm hv1)
              (av := s.readReg64 rt2) hw2
          rw [resolvedAddrAddOff_realEa] at hcw2 hkf2 hag2 hgp2
          obtain ⟨hgs12, hperm12, hgp12⟩ := guarded_write_trans hgs1 hperm1 hgp1 hgs2 hperm2 hgp2
          have hcw2' : s.mem.canWrite (ra.realEa ρ +
              BitVec.ofNat 64 (ldnpMemWidth sz).bytes) (ldnpMemWidth sz).bytes = true := by
            simpa [Arm64.CpuState.setMem, mem_writeSized_canWrite] using hcw2
          cases sz <;>
            (dsimp only [ldnpMemWidth, AsmCore.MemWidth.bytes] at hcw1 hcw2' hkf1 hkf2 hag2 hgp12 ⊢;
             rw [← hre]
             simp only [hcw1, hcw2', Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
             exact ⟨Arm64PartialFastState.advancePc_agrees hag2, keepsFrozen_trans hkf1 hkf2,
               guarded_of_write_post hgs12 hperm12 hgp12 ⟨rfl, rfl⟩ rfl⟩)
        · simp only [hcw, Bool.not_false, ↓reduceIte] at hstep; cases hstep
      · simp only [hsp, Bool.not_false, ↓reduceIte, Option.some.injEq] at hstep ⊢
        subst hstep
        exact ⟨Arm64PartialFastState.setStatus_agrees hag _, keepsFrozen_refl _,
          guarded_of_same_mem rfl (fun _ => rfl) rfl⟩
    | ldrSimdLit sz vt offset =>
      dsimp only [evalSyncFallbackPartial] at hstep
      dsimp only [Arm64.execInstPure]
      obtain ⟨ra, hra, hstep⟩ := optBind_eq_some hstep
      obtain ⟨⟨v, t⟩, hr, hstep⟩ := optBind_eq_some hstep
      injection hstep with hstep; subst hstep
      obtain ⟨_, hre, hval⟩ := Arm64PartialFastState.resolvePtr_sound (ρ := ρ)
        (actualAddr := s.pc + offset) hra (by simp [RegTag.agrees, hag.pc])
      obtain ⟨hcr, htv, hids⟩ := readMemPartialSimd_sound hag hval hr
      rw [← hre]
      simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      exact ⟨Arm64PartialFastState.advancePc_agrees (Arm64PartialFastState.setVReg_agrees hag vt htv hids),
        keepsFrozen_refl _, guarded_of_same_mem (by simp) (fun _ => by simp) rfl⟩
    | ldnpSimd sz vt1 vt2 rn offset =>
      dsimp only [evalSyncFallbackPartial] at hstep
      dsimp only [Arm64.execInstPure]
      rw [checkRegSPAlignedFast_eq hag rn] at hstep
      by_cases hsp : Arm64.checkRegSPAligned s rn
      · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
        obtain ⟨ra, hra, hstep⟩ := optBind_eq_some hstep
        obtain ⟨⟨v1, t1⟩, hr1, hstep⟩ := optBind_eq_some hstep
        obtain ⟨⟨v2, t2⟩, hr2, hstep⟩ := optBind_eq_some hstep
        injection hstep with hstep; subst hstep
        obtain ⟨_, hre, hval⟩ := Arm64PartialFastState.resolveAddr_sound hra (hag.readReg64_agrees rn)
        have hpos : 0 < sz.bytes := by cases sz <;> decide
        have hv0 : ps.ResolvedAddrValid sz.bytes ra := by
          have hsub := resolvedAddrValid_addOff hag hval (k := 0) (subLen := sz.bytes) (by omega) hpos
          cases ra <;> simpa [resolvedAddrAddOff] using hsub
        have hv1 := resolvedAddrValid_addOff hag hval (k := sz.bytes) (subLen := sz.bytes) (by omega) hpos
        obtain ⟨hcr1, ht1, hi1⟩ := readMemPartialSimd_sound hag hv0 hr1
        obtain ⟨hcr2, ht2, hi2⟩ := readMemPartialSimd_sound hag hv1 hr2
        rw [resolvedAddrAddOff_realEa] at hcr2 ht2
        rw [← hre]
        simp only [hcr1, hcr2, Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hag1 := Arm64PartialFastState.setVReg_agrees hag vt1 ht1 hi1
        have hag2 := Arm64PartialFastState.setVReg_agrees hag1 vt2 ht2 (setVReg_nextMmapId ps vt1 v1 t1 ▸ hi2)
        exact ⟨Arm64PartialFastState.advancePc_agrees hag2, keepsFrozen_refl _,
          guarded_of_same_mem (by simp) (fun _ => by simp) rfl⟩
      · simp only [hsp, Bool.not_false, ↓reduceIte, Option.some.injEq] at hstep ⊢
        subst hstep
        exact ⟨Arm64PartialFastState.setStatus_agrees hag _, keepsFrozen_refl _,
          guarded_of_same_mem rfl (fun _ => rfl) rfl⟩
    | stnpSimd sz vt1 vt2 rn offset =>
      dsimp only [evalSyncFallbackPartial] at hstep
      dsimp only [Arm64.execInstPure]
      rw [checkRegSPAlignedFast_eq hag rn] at hstep
      by_cases hsp : Arm64.checkRegSPAligned s rn
      · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
        obtain ⟨ra, hra, hstep⟩ := optBind_eq_some hstep
        by_cases hcw : ps.fs.mem.fastCanWrite ra.shadowEa (2 * sz.bytes)
        · simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
          obtain ⟨ps1, hw1, hstep⟩ := optBind_eq_some hstep
          obtain ⟨ps2, hw2, hstep⟩ := optBind_eq_some hstep
          injection hstep with hstep; subst hstep
          obtain ⟨_, hre, hval⟩ := Arm64PartialFastState.resolveAddr_sound hra (hag.readReg64_agrees rn)
          have hpos : 0 < sz.bytes := by cases sz <;> decide
          have hv0 : ps.ResolvedAddrValid sz.bytes ra := by
            have hsub := resolvedAddrValid_addOff hag hval (k := 0) (subLen := sz.bytes) (by omega) hpos
            cases ra <;> simpa [resolvedAddrAddOff] using hsub
          have hv1 := resolvedAddrValid_addOff hag hval (k := sz.bytes) (subLen := sz.bytes) (by omega) hpos
          obtain ⟨hcw1, hkf1, hag1, hm1, hids1⟩ :=
            writeMemPartialSimd_sound hag hv0 (hag.readVReg_agrees vt1) (hag.vregTagsIdsLt vt1) hw1
          obtain ⟨hgs1, hperm1, hgp1⟩ :=
            writeMemPartialSimd_guarded hag hv0 (av := s.readVReg128 vt1) hw1
          obtain ⟨hcw2, hkf2, hag2, _, _⟩ :=
            writeMemPartialSimd_sound hag1 (resolvedAddrValid_of_mmaps_eq hm1.symm hv1)
              (hag.readVReg_agrees vt2) (hids1 ▸ hag.vregTagsIdsLt vt2) hw2
          obtain ⟨hgs2, hperm2, hgp2⟩ :=
            writeMemPartialSimd_guarded hag1 (resolvedAddrValid_of_mmaps_eq hm1.symm hv1)
              (av := s.readVReg128 vt2) hw2
          rw [resolvedAddrAddOff_realEa] at hcw2 hkf2 hag2 hgp2
          obtain ⟨hgs12, hperm12, hgp12⟩ := guarded_write_trans hgs1 hperm1 hgp1 hgs2 hperm2 hgp2
          have hcw2' : s.mem.canWrite (ra.realEa ρ + BitVec.ofNat 64 sz.bytes) sz.bytes = true := by
            simpa [Arm64.CpuState.setMem, mem_writeSimdSized_canWrite] using hcw2
          rw [← hre]
          simp only [hcw1, hcw2', Bool.and_self, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          exact ⟨Arm64PartialFastState.advancePc_agrees hag2, keepsFrozen_trans hkf1 hkf2,
            guarded_of_write_post hgs12 hperm12 hgp12 ⟨rfl, rfl⟩ rfl⟩
        · simp only [hcw, Bool.not_false, ↓reduceIte] at hstep; cases hstep
      · simp only [hsp, Bool.not_false, ↓reduceIte, Option.some.injEq] at hstep ⊢
        subst hstep
        exact ⟨Arm64PartialFastState.setStatus_agrees hag _, keepsFrozen_refl _,
          guarded_of_same_mem rfl (fun _ => rfl) rfl⟩
    | st1SinglePost q rm opcode sBit size rn vt =>
      dsimp only [evalSyncFallbackPartial] at hstep
      dsimp only [Arm64.execInstPure]
      by_cases hvld : ((opcode == 0b000#3) ||
          (opcode == 0b010#3 && (size.extractLsb' 0 1) == 0#1) ||
          (opcode == 0b100#3 && (size == 0b00#2 || (size == 0b01#2 && !sBit)))) = true
      · simp only [hvld, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
        rw [checkRegSPAlignedFast_eq hag rn] at hstep
        by_cases hsp : Arm64.checkRegSPAligned s rn
        · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
          by_cases hvc : (ps.getVRegTag vt).isConc
          · simp only [hvc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
            obtain ⟨ra, hra, hstep⟩ := optBind_eq_some hstep
            obtain ⟨ps1, hw, hstep⟩ := optBind_eq_some hstep
            obtain ⟨_, hre, hval⟩ := Arm64PartialFastState.resolveAddr_sound hra (hag.readReg64_agrees rn)
            simp only [BitVec.add_zero] at hre
            have hvEq : s.readVReg128 vt = ps.fs.readVReg vt :=
              hag.readVReg_eq_of_conc (vregTag_eq_conc_of_isConc hvc)
            obtain ⟨hcw, hkf, hag1, _, hids1⟩ :=
              writeMemPartialSized_sound hag hval (tag := .conc) rfl trivial hw
            obtain ⟨hgs1, hperm1, hgp1⟩ :=
              writeMemPartialSized_guarded hag hval
                (av := (ps.fs.readVReg vt >>> (Arm64.simdLdSt1SingleLaneIdx q opcode sBit size *
                  ((simdLdSt1Width opcode size).bytes * 8))).truncate 64) hw
            have hpost := applySimdPostIdx_guarded_sound hag1 hkf hgs1 hperm1 hgp1 rfl
              (hre ▸ hag.readReg64_agrees rn) (hids1 ▸ hag.readReg64_idsLt rn) hstep
            have hmsz_bytes :
                (if opcode.extractLsb' 1 2 == 0#2 then 1
                 else if opcode.extractLsb' 1 2 == 1#2 then 2
                 else if size.extractLsb' 0 1 == 0#1 then 4 else 8) =
                (simdLdSt1Width opcode size).bytes := by
              unfold simdLdSt1Width
              by_cases h0 : opcode.extractLsb' 1 2 == 0#2
              · simp [h0]
              · by_cases h1 : opcode.extractLsb' 1 2 == 1#2
                · simp [h0, h1]
                · by_cases h2 : size.extractLsb' 0 1 == 0#1 <;> simp [h0, h1, h2]
            rw [← hre, hmsz_bytes, hvEq]
            simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
            have hpair :
                (if opcode.extractLsb' 1 2 == 0#2 then
                   (s.mem.write8 (ra.realEa ρ) ((ps.fs.readVReg vt >>> (((if q then 1 else 0) <<< 3 ||| (if sBit then 1 else 0) <<< 2 ||| size.toNat) * 8)).truncate 8), 1#64)
                 else if opcode.extractLsb' 1 2 == 1#2 then
                   (s.mem.write16 (ra.realEa ρ) ((ps.fs.readVReg vt >>> (((if q then 1 else 0) <<< 2 ||| (if sBit then 1 else 0) <<< 1 ||| (size.extractLsb' 1 1).toNat) * 16)).truncate 16), 2#64)
                 else if size.extractLsb' 0 1 == 0#1 then
                   (s.mem.write32 (ra.realEa ρ) ((ps.fs.readVReg vt >>> (((if q then 1 else 0) <<< 1 ||| (if sBit then 1 else 0)) * 32)).truncate 32), 4#64)
                 else
                   (s.mem.write64 (ra.realEa ρ) ((ps.fs.readVReg vt >>> ((if q then 1 else 0) * 64)).truncate 64), 8#64)) =
                (s.mem.writeSized (simdLdSt1Width opcode size) (ra.realEa ρ)
                  ((ps.fs.readVReg vt >>> (Arm64.simdLdSt1SingleLaneIdx q opcode sBit size * ((simdLdSt1Width opcode size).bytes * 8))).truncate 64),
                 BitVec.ofNat 64 (simdLdSt1Width opcode size).bytes) := by
              unfold simdLdSt1Width Arm64.simdLdSt1SingleLaneIdx
              by_cases h0 : opcode.extractLsb' 1 2 == 0#2
              · simp only [h0, ↓reduceIte, AsmCore.Mem.writeSized, AsmCore.MemWidth.bytes]
                congr 1; congr 1; apply BitVec.eq_of_toNat_eq; simp
              · by_cases h1 : opcode.extractLsb' 1 2 == 1#2
                · simp only [h0, h1, Bool.false_eq_true, ↓reduceIte, AsmCore.Mem.writeSized, AsmCore.MemWidth.bytes]
                  congr 1; congr 1; apply BitVec.eq_of_toNat_eq; simp
                · by_cases h2 : size.extractLsb' 0 1 == 0#1
                  · simp only [h0, h1, h2, Bool.false_eq_true, ↓reduceIte, AsmCore.Mem.writeSized, AsmCore.MemWidth.bytes]
                    congr 1; congr 1; apply BitVec.eq_of_toNat_eq; simp
                  · simp only [h0, h1, h2, Bool.false_eq_true, ↓reduceIte, AsmCore.Mem.writeSized, AsmCore.MemWidth.bytes]
            rw [hpair]
            simp only [↓reduceIte] at hpost
            exact hpost
          · simp only [hvc, Bool.not_false, ↓reduceIte] at hstep; cases hstep
        · simp only [hsp, Bool.not_false, ↓reduceIte, Option.some.injEq] at hstep ⊢
          subst hstep
          exact ⟨Arm64PartialFastState.setStatus_agrees hag _, keepsFrozen_refl _,
            guarded_of_same_mem rfl (fun _ => rfl) rfl⟩
      · simp only [hvld, Bool.not_false, ↓reduceIte, Option.some.injEq] at hstep ⊢
        subst hstep
        exact ⟨Arm64PartialFastState.setStatus_agrees hag _, keepsFrozen_refl _,
          guarded_of_same_mem rfl (fun _ => rfl) rfl⟩
    | simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt =>
      dsimp only [evalSyncFallbackPartial] at hstep
      dsimp only [Arm64.execInstPure]
      by_cases hvld : Arm64.validSimdLdSt1Single opcode sBit size
      · simp only [hvld, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
        rw [checkRegSPAlignedFast_eq hag rn] at hstep
        by_cases hsp : Arm64.checkRegSPAligned s rn
        · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
          by_cases hvc : (ps.getVRegTag vt).isConc
          · simp only [hvc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
            obtain ⟨ra, hra, hstep⟩ := optBind_eq_some hstep
            obtain ⟨_, hre, hval⟩ := Arm64PartialFastState.resolveAddr_sound hra (hag.readReg64_agrees rn)
            simp only [BitVec.add_zero] at hre
            have hvEq : s.readVReg128 vt = ps.fs.readVReg vt :=
              hag.readVReg_eq_of_conc (vregTag_eq_conc_of_isConc hvc)
            have hmsz :
                (if opcode.extractLsb' 1 2 == 0#2 then Arm64.MemWidth.B8
                 else if opcode.extractLsb' 1 2 == 1#2 then .H16
                 else if size.extractLsb' 0 1 == 0#1 then .W32 else .X64) =
                simdLdSt1Width opcode size := rfl
            rw [hmsz, ← hre, hvEq]
            cases isLoad
            · simp only [Bool.false_eq_true, ↓reduceIte] at hstep ⊢
              obtain ⟨ps1, hw, hstep⟩ := optBind_eq_some hstep
              obtain ⟨hcw, hkf, hag1, _, hids1⟩ :=
                writeMemPartialSized_sound hag hval (tag := .conc) rfl trivial hw
              obtain ⟨hgs1, hperm1, hgp1⟩ :=
                writeMemPartialSized_guarded hag hval
                  (av := (Arm64.getSimdLane (ps.fs.readVReg vt) ((simdLdSt1Width opcode size).bytes * 8)
                    (Arm64.simdLdSt1SingleLaneIdx q opcode sBit size)).truncate 64) hw
              simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              exact applySimdPostIdx_guarded_sound hag1 hkf hgs1 hperm1 hgp1 rfl
                (hre ▸ hag.readReg64_agrees rn) (hids1 ▸ hag.readReg64_idsLt rn) hstep
            · simp only [↓reduceIte] at hstep ⊢
              obtain ⟨⟨v, t⟩, hr, hstep⟩ := optBind_eq_some hstep
              by_cases htc : t.isConc
              · simp only [htc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
                obtain ⟨hcr, htv, _⟩ := readMemPartialSized_sound hag hval hr
                have hveq : s.mem.readSized (simdLdSt1Width opcode size) false (ra.realEa ρ) = v := by
                  rw [regTag_eq_conc_of_isConc htc] at htv; exact htv
                simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hveq]
                have hag1 := setVRegConc_agrees hag vt
                  (Arm64.setSimdLane (ps.fs.readVReg vt) ((simdLdSt1Width opcode size).bytes * 8)
                    (Arm64.simdLdSt1SingleLaneIdx q opcode sBit size) (v.zeroExtend 128))
                exact applySimdPostIdx_guarded_sound hag1 (keepsFrozen_refl _)
                  (by simp) (fun _ => by simp) (fun _ => GuardedPreserved.refl _ _) rfl
                  (hre ▸ hag.readReg64_agrees rn)
                  (by simp only [setVReg_nextMmapId]; exact hag.readReg64_idsLt rn) hstep
              · simp only [htc, Bool.not_false, ↓reduceIte] at hstep; cases hstep
          · simp only [hvc, Bool.not_false, ↓reduceIte] at hstep; cases hstep
        · simp only [hsp, Bool.not_false, ↓reduceIte, Option.some.injEq] at hstep ⊢
          subst hstep
          exact ⟨Arm64PartialFastState.setStatus_agrees hag _, keepsFrozen_refl _,
            guarded_of_same_mem rfl (fun _ => rfl) rfl⟩
      · simp only [hvld, Bool.not_false, ↓reduceIte, Option.some.injEq] at hstep ⊢
        subst hstep
        exact ⟨Arm64PartialFastState.setStatus_agrees hag _, keepsFrozen_refl _,
          guarded_of_same_mem rfl (fun _ => rfl) rfl⟩
    | simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt =>
      exact evalSync_simdLdStSingle_sound hag hstep
    | simdLdSt1Multi isLoad q size nregs rn postIdx rm vt =>
      dsimp only [evalSyncFallbackPartial] at hstep
      dsimp only [Arm64.execInstPure]
      rw [checkRegSPAlignedFast_eq hag rn] at hstep
      by_cases hsp : Arm64.checkRegSPAligned s rn
      · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
        cases nregs with
        | zero =>
          simp only [beq_self_eq_true, ↓reduceIte] at hstep
          have hpost := applySimdPostIdx_guarded_sound hag (keepsFrozen_refl _)
            rfl (fun _ => rfl) (fun _ => GuardedPreserved.refl _ _) rfl
            (hag.readReg64_agrees rn) (hag.readReg64_idsLt rn) hstep
          cases isLoad <;>
            (simp only [Nat.zero_mul, AsmCore.Mem.canRead, AsmCore.Mem.canWrite,
               AsmCore.Mem.allPerm, AsmCore.Mem.allMetaReadable, Bool.and_self,
               Bool.not_true, Bool.false_eq_true, ↓reduceIte, Arm64.simdLoadRegs,
               Arm64.simdStoreRegs, Arm64.CpuState.setMem];
             exact hpost)
        | succ n' =>
          simp only [show (n' + 1 == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte] at hstep
          obtain ⟨ra, hra, hstep⟩ := optBind_eq_some hstep
          obtain ⟨_, hre, hval⟩ := Arm64PartialFastState.resolveAddr_sound hra (hag.readReg64_agrees rn)
          simp only [BitVec.add_zero] at hre
          rw [← hre]
          cases isLoad
          · simp only [Bool.false_eq_true, ↓reduceIte] at hstep ⊢
            by_cases hcw : ps.fs.mem.fastCanWrite ra.shadowEa ((n' + 1) * (Arm64.SimdMemSize.ofQ q).bytes)
            · simp only [hcw, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
              obtain ⟨ps1, hst, hstep⟩ := optBind_eq_some hstep
              have hscw := hag.resolvedAddr_canWrite hval hcw
              simp only [hscw, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              obtain ⟨hkf, hag1, _, hids1⟩ := storeSimdRegsPartial_sound hag hval
                (fun v => ⟨hag.readVReg_agrees v, hag.vregTagsIdsLt v⟩) hst
              obtain ⟨hgs1, hperm1, hgp1⟩ := storeSimdRegsPartial_guarded hag hval
                (fun v => ⟨hag.readVReg_agrees v, hag.vregTagsIdsLt v⟩) hst
              exact applySimdPostIdx_guarded_sound hag1 hkf hgs1 hperm1 hgp1 rfl
                (hre ▸ hag.readReg64_agrees rn) (hids1 ▸ hag.readReg64_idsLt rn) hstep
            · simp only [hcw, Bool.not_false, ↓reduceIte] at hstep; cases hstep
          · simp only [↓reduceIte] at hstep ⊢
            by_cases hcr : ps.fs.mem.fastCanRead ra.shadowEa ((n' + 1) * (Arm64.SimdMemSize.ofQ q).bytes)
            · simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
              obtain ⟨ps1, hld, hstep⟩ := optBind_eq_some hstep
              have hscr := (hag.resolvedAddr_canRead hval hcr).1
              simp only [hscr, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
              obtain ⟨hag1, _, hids1⟩ := loadSimdRegsPartial_sound hag hval hld
              obtain ⟨hfm1, hgs1⟩ := loadSimdRegsPartial_same hld
              have hmem1 := simdLoadRegs_mem (Arm64.SimdMemSize.ofQ q) s.mem (n' + 1) vt (ra.realEa ρ) s
              have hkf : s.mem.KeepsFrozen
                  (Arm64.simdLoadRegs (Arm64.SimdMemSize.ofQ q) s.mem (n' + 1) vt (ra.realEa ρ) s).mem := by
                rw [hmem1]; exact keepsFrozen_refl _
              exact applySimdPostIdx_guarded_sound hag1 hkf hgs1 (fun _ => by rw [hfm1])
                (fun _ => GuardedPreserved.of_eq hmem1)
                (simdLoadRegs_readReg64 _ _ _ _ _ _ _).symm
                (hre ▸ hag.readReg64_agrees rn) (hids1 ▸ hag.readReg64_idsLt rn) hstep
            · simp only [hcr, Bool.not_false, ↓reduceIte] at hstep; cases hstep
      · simp only [hsp, Bool.not_false, ↓reduceIte, Option.some.injEq] at hstep ⊢
        subst hstep
        exact ⟨Arm64PartialFastState.setStatus_agrees hag _, keepsFrozen_refl _,
          guarded_of_same_mem rfl (fun _ => rfl) rfl⟩
    | simdLdStMulti isLoad q size selem rn postIdx rm vt =>
      exact evalSync_simdLdStMulti_sound hag hstep
    | simdLd1r q size rn postIdx rm vt =>
      dsimp only [evalSyncFallbackPartial] at hstep
      dsimp only [Arm64.execInstPure]
      rw [checkRegSPAlignedFast_eq hag rn] at hstep
      by_cases hsp : Arm64.checkRegSPAligned s rn
      · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
        obtain ⟨ra, hra, hstep⟩ := optBind_eq_some hstep
        obtain ⟨⟨v, t⟩, hr, hstep⟩ := optBind_eq_some hstep
        by_cases htc : t.isConc
        · simp only [htc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
          obtain ⟨_, hre, hval⟩ := Arm64PartialFastState.resolveAddr_sound hra (hag.readReg64_agrees rn)
          simp only [BitVec.add_zero] at hre
          obtain ⟨hcr, htv, _⟩ := readMemPartialSized_sound hag hval hr
          have hveq : s.mem.readSized (Arm64.MemWidth.ofBits size) false (ra.realEa ρ) = v := by
            rw [regTag_eq_conc_of_isConc htc] at htv; exact htv
          rw [← hre]
          simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hveq]
          rw [fastMapSimdLanes_eq] at hstep
          have hag1 := setVRegConc_agrees hag vt
            (Arm64.mapSimdLanes q ((Arm64.MemWidth.ofBits size).bytes * 8) 0#128 (fun _ => v.zeroExtend 128))
          exact applySimdPostIdx_guarded_sound hag1 (keepsFrozen_refl _)
            (by simp) (fun _ => by simp) (fun _ => GuardedPreserved.refl _ _) rfl
            (hre ▸ hag.readReg64_agrees rn)
            (by simp only [setVReg_nextMmapId]; exact hag.readReg64_idsLt rn) hstep
        · simp only [htc, Bool.not_false, ↓reduceIte] at hstep; cases hstep
      · simp only [hsp, Bool.not_false, ↓reduceIte, Option.some.injEq] at hstep ⊢
        subst hstep
        exact ⟨Arm64PartialFastState.setStatus_agrees hag _, keepsFrozen_refl _,
          guarded_of_same_mem rfl (fun _ => rfl) rfl⟩
    | simdLd2r q size rn postIdx rm vt =>
      dsimp only [evalSyncFallbackPartial] at hstep
      dsimp only [Arm64.execInstPure]
      rw [checkRegSPAlignedFast_eq hag rn] at hstep
      by_cases hsp : Arm64.checkRegSPAligned s rn
      · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
        obtain ⟨ra, hra, hstep⟩ := optBind_eq_some hstep
        generalize Arm64.MemWidth.ofBits size = msz at hra hstep ⊢
        by_cases hcr : ps.fs.mem.fastCanRead ra.shadowEa (2 * msz.bytes)
        · simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
          obtain ⟨⟨v0, t0⟩, hr0, hstep⟩ := optBind_eq_some hstep
          obtain ⟨⟨v1, t1⟩, hr1, hstep⟩ := optBind_eq_some hstep
          by_cases hc : (t0.isConc && t1.isConc) = true
          · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
            obtain ⟨hc0, hc1⟩ := (Bool.and_eq_true _ _).mp hc
            obtain ⟨_, hre, hval⟩ := Arm64PartialFastState.resolveAddr_sound hra (hag.readReg64_agrees rn)
            simp only [BitVec.add_zero] at hre
            have hpos : 0 < msz.bytes := by cases msz <;> decide
            have hval0 : ps.ResolvedAddrValid msz.bytes ra := by
              have hsub := resolvedAddrValid_addOff hag hval (k := 0) (subLen := msz.bytes) (by omega) hpos
              cases ra <;> simpa [resolvedAddrAddOff] using hsub
            have hval1 := resolvedAddrValid_addOff hag hval (k := msz.bytes) (subLen := msz.bytes) (by omega) hpos
            have hscr := (hag.resolvedAddr_canRead hval hcr).1
            obtain ⟨_, ht0, _⟩ := readMemPartialSized_sound hag hval0 hr0
            obtain ⟨_, ht1, _⟩ := readMemPartialSized_sound hag hval1 hr1
            rw [resolvedAddrAddOff_realEa] at ht1
            have he0 : s.mem.readSized msz false (ra.realEa ρ) = v0 := by
              rw [regTag_eq_conc_of_isConc hc0] at ht0; exact ht0
            have he1 : s.mem.readSized msz false (ra.realEa ρ + BitVec.ofNat 64 msz.bytes) = v1 := by
              rw [regTag_eq_conc_of_isConc hc1] at ht1; exact ht1
            rw [← hre]
            simp only [hscr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, he0, he1]
            have hag1 := setVRegConc_agrees
              (setVRegConc_agrees hag vt (Arm64.replicateSimdElem q msz v0))
              (vt + 1#5) (Arm64.replicateSimdElem q msz v1)
            exact applySimdPostIdx_guarded_sound hag1 (keepsFrozen_refl _)
              (by simp) (fun _ => by simp) (fun _ => GuardedPreserved.refl _ _) rfl
              (hre ▸ hag.readReg64_agrees rn)
              (by simp only [setVReg_nextMmapId]; exact hag.readReg64_idsLt rn) hstep
          · simp only [hc, Bool.not_false, ↓reduceIte] at hstep; cases hstep
        · simp only [hcr, Bool.not_false, ↓reduceIte] at hstep; cases hstep
      · simp only [hsp, Bool.not_false, ↓reduceIte, Option.some.injEq] at hstep ⊢
        subst hstep
        exact ⟨Arm64PartialFastState.setStatus_agrees hag _, keepsFrozen_refl _,
          guarded_of_same_mem rfl (fun _ => rfl) rfl⟩
    | simdLd3r q size rn postIdx rm vt =>
      dsimp only [evalSyncFallbackPartial] at hstep
      dsimp only [Arm64.execInstPure]
      rw [checkRegSPAlignedFast_eq hag rn] at hstep
      by_cases hsp : Arm64.checkRegSPAligned s rn
      · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
        obtain ⟨ra, hra, hstep⟩ := optBind_eq_some hstep
        generalize Arm64.MemWidth.ofBits size = msz at hra hstep ⊢
        by_cases hcr : ps.fs.mem.fastCanRead ra.shadowEa (3 * msz.bytes)
        · simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
          obtain ⟨⟨v0, t0⟩, hr0, hstep⟩ := optBind_eq_some hstep
          obtain ⟨⟨v1, t1⟩, hr1, hstep⟩ := optBind_eq_some hstep
          obtain ⟨⟨v2, t2⟩, hr2, hstep⟩ := optBind_eq_some hstep
          by_cases hc : (t0.isConc && t1.isConc && t2.isConc) = true
          · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
            simp only [Bool.and_eq_true] at hc
            obtain ⟨⟨hc0, hc1⟩, hc2⟩ := hc
            obtain ⟨_, hre, hval⟩ := Arm64PartialFastState.resolveAddr_sound hra (hag.readReg64_agrees rn)
            simp only [BitVec.add_zero] at hre
            have hpos : 0 < msz.bytes := by cases msz <;> decide
            have hval0 : ps.ResolvedAddrValid msz.bytes ra := by
              have hsub := resolvedAddrValid_addOff hag hval (k := 0) (subLen := msz.bytes) (by omega) hpos
              cases ra <;> simpa [resolvedAddrAddOff] using hsub
            have hval1 := resolvedAddrValid_addOff hag hval (k := msz.bytes) (subLen := msz.bytes) (by omega) hpos
            have hval2 := resolvedAddrValid_addOff hag hval (k := 2 * msz.bytes) (subLen := msz.bytes) (by omega) hpos
            have hscr := (hag.resolvedAddr_canRead hval hcr).1
            obtain ⟨_, ht0, _⟩ := readMemPartialSized_sound hag hval0 hr0
            obtain ⟨_, ht1, _⟩ := readMemPartialSized_sound hag hval1 hr1
            obtain ⟨_, ht2, _⟩ := readMemPartialSized_sound hag hval2 hr2
            rw [resolvedAddrAddOff_realEa] at ht1
            rw [resolvedAddrAddOff_realEa, ← step_add_step_eq] at ht2
            have he0 : s.mem.readSized msz false (ra.realEa ρ) = v0 := by
              rw [regTag_eq_conc_of_isConc hc0] at ht0; exact ht0
            have he1 : s.mem.readSized msz false (ra.realEa ρ + BitVec.ofNat 64 msz.bytes) = v1 := by
              rw [regTag_eq_conc_of_isConc hc1] at ht1; exact ht1
            have he2 : s.mem.readSized msz false (ra.realEa ρ + (BitVec.ofNat 64 msz.bytes + BitVec.ofNat 64 msz.bytes)) = v2 := by
              rw [regTag_eq_conc_of_isConc hc2] at ht2; exact ht2
            rw [← hre]
            simp only [hscr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, he0, he1, he2]
            have hag1 := setVRegConc_agrees
              (setVRegConc_agrees
                (setVRegConc_agrees hag vt (Arm64.replicateSimdElem q msz v0))
                (vt + 1#5) (Arm64.replicateSimdElem q msz v1))
              (vt + 2#5) (Arm64.replicateSimdElem q msz v2)
            exact applySimdPostIdx_guarded_sound hag1 (keepsFrozen_refl _)
              (by simp) (fun _ => by simp) (fun _ => GuardedPreserved.refl _ _) rfl
              (hre ▸ hag.readReg64_agrees rn)
              (by simp only [setVReg_nextMmapId]; exact hag.readReg64_idsLt rn) hstep
          · simp only [hc, Bool.not_false, ↓reduceIte] at hstep; cases hstep
        · simp only [hcr, Bool.not_false, ↓reduceIte] at hstep; cases hstep
      · simp only [hsp, Bool.not_false, ↓reduceIte, Option.some.injEq] at hstep ⊢
        subst hstep
        exact ⟨Arm64PartialFastState.setStatus_agrees hag _, keepsFrozen_refl _,
          guarded_of_same_mem rfl (fun _ => rfl) rfl⟩
    | simdLd4r q size rn postIdx rm vt =>
      dsimp only [evalSyncFallbackPartial] at hstep
      dsimp only [Arm64.execInstPure]
      rw [checkRegSPAlignedFast_eq hag rn] at hstep
      by_cases hsp : Arm64.checkRegSPAligned s rn
      · simp only [hsp, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep ⊢
        obtain ⟨ra, hra, hstep⟩ := optBind_eq_some hstep
        generalize Arm64.MemWidth.ofBits size = msz at hra hstep ⊢
        by_cases hcr : ps.fs.mem.fastCanRead ra.shadowEa (4 * msz.bytes)
        · simp only [hcr, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
          obtain ⟨⟨v0, t0⟩, hr0, hstep⟩ := optBind_eq_some hstep
          obtain ⟨⟨v1, t1⟩, hr1, hstep⟩ := optBind_eq_some hstep
          obtain ⟨⟨v2, t2⟩, hr2, hstep⟩ := optBind_eq_some hstep
          obtain ⟨⟨v3, t3⟩, hr3, hstep⟩ := optBind_eq_some hstep
          by_cases hc : (t0.isConc && t1.isConc && t2.isConc && t3.isConc) = true
          · simp only [hc, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hstep
            simp only [Bool.and_eq_true] at hc
            obtain ⟨⟨⟨hc0, hc1⟩, hc2⟩, hc3⟩ := hc
            obtain ⟨_, hre, hval⟩ := Arm64PartialFastState.resolveAddr_sound hra (hag.readReg64_agrees rn)
            simp only [BitVec.add_zero] at hre
            have hpos : 0 < msz.bytes := by cases msz <;> decide
            have hval0 : ps.ResolvedAddrValid msz.bytes ra := by
              have hsub := resolvedAddrValid_addOff hag hval (k := 0) (subLen := msz.bytes) (by omega) hpos
              cases ra <;> simpa [resolvedAddrAddOff] using hsub
            have hval1 := resolvedAddrValid_addOff hag hval (k := msz.bytes) (subLen := msz.bytes) (by omega) hpos
            have hval2 := resolvedAddrValid_addOff hag hval (k := 2 * msz.bytes) (subLen := msz.bytes) (by omega) hpos
            have hval3 := resolvedAddrValid_addOff hag hval (k := 3 * msz.bytes) (subLen := msz.bytes) (by omega) hpos
            have hscr := (hag.resolvedAddr_canRead hval hcr).1
            obtain ⟨_, ht0, _⟩ := readMemPartialSized_sound hag hval0 hr0
            obtain ⟨_, ht1, _⟩ := readMemPartialSized_sound hag hval1 hr1
            obtain ⟨_, ht2, _⟩ := readMemPartialSized_sound hag hval2 hr2
            obtain ⟨_, ht3, _⟩ := readMemPartialSized_sound hag hval3 hr3
            rw [resolvedAddrAddOff_realEa] at ht1
            rw [resolvedAddrAddOff_realEa, ← step_add_step_eq] at ht2
            rw [resolvedAddrAddOff_realEa, ← step_add3_eq] at ht3
            have he0 : s.mem.readSized msz false (ra.realEa ρ) = v0 := by
              rw [regTag_eq_conc_of_isConc hc0] at ht0; exact ht0
            have he1 : s.mem.readSized msz false (ra.realEa ρ + BitVec.ofNat 64 msz.bytes) = v1 := by
              rw [regTag_eq_conc_of_isConc hc1] at ht1; exact ht1
            have he2 : s.mem.readSized msz false (ra.realEa ρ + (BitVec.ofNat 64 msz.bytes + BitVec.ofNat 64 msz.bytes)) = v2 := by
              rw [regTag_eq_conc_of_isConc hc2] at ht2; exact ht2
            have he3 : s.mem.readSized msz false (ra.realEa ρ + (BitVec.ofNat 64 msz.bytes + BitVec.ofNat 64 msz.bytes + BitVec.ofNat 64 msz.bytes)) = v3 := by
              rw [regTag_eq_conc_of_isConc hc3] at ht3; exact ht3
            rw [← hre]
            simp only [hscr, Bool.not_true, Bool.false_eq_true, ↓reduceIte, BitVec.add_zero, he0, he1, he2, he3]
            have hag1 := setVRegConc_agrees
              (setVRegConc_agrees
                (setVRegConc_agrees
                  (setVRegConc_agrees hag vt (Arm64.replicateSimdElem q msz v0))
                  (vt + 1#5) (Arm64.replicateSimdElem q msz v1))
                (vt + 2#5) (Arm64.replicateSimdElem q msz v2))
              (vt + 3#5) (Arm64.replicateSimdElem q msz v3)
            exact applySimdPostIdx_guarded_sound hag1 (keepsFrozen_refl _)
              (by simp) (fun _ => by simp) (fun _ => GuardedPreserved.refl _ _) rfl
              (hre ▸ hag.readReg64_agrees rn)
              (by simp only [setVReg_nextMmapId]; exact hag.readReg64_idsLt rn) hstep
          · simp only [hc, Bool.not_false, ↓reduceIte] at hstep; cases hstep
        · simp only [hcr, Bool.not_false, ↓reduceIte] at hstep; cases hstep
      · simp only [hsp, Bool.not_false, ↓reduceIte, Option.some.injEq] at hstep ⊢
        subst hstep
        exact ⟨Arm64PartialFastState.setStatus_agrees hag _, keepsFrozen_refl _,
          guarded_of_same_mem rfl (fun _ => rfl) rfl⟩
    | _ => cases hstep
  exact ⟨hmain.1, hmain.2.1, hnsvc, hmain.2.2⟩

/-- Soundness of Tier 3 rare non-temporal and SIMD structure memory evaluation. -/
theorem evalSyncFallbackPartial_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} {inst : Arm64.Instr}
    (hag : ps.Agrees ρ s)
    (hstep : evalSyncFallbackPartial ps inst = some ps') :
    ps'.Agrees ρ (Arm64.execInstPure inst s) ∧
    s.mem.KeepsFrozen (Arm64.execInstPure inst s).mem ∧
    inst ≠ .system false 0#16 := by
  obtain ⟨h1, h2, h3, _, _⟩ := evalSyncFallbackPartial_guarded_sound hag hstep
  exact ⟨h1, h2, h3⟩

/-! ## 6. Unified Fallback Dispatcher (`evalFallbackPartial` & `evalFallbackPartial_sound`) -/

/-- Unified partial fast-execution fallback covering 95 of 104 `Arm64.Instr` constructors
    (every instruction outside `SVC #0` and the 9 hot Tier 1 load/store instructions):
    1. Tier 2 pure non-memory footprint fallback (`evalPureFallbackPartial`, 70 constructors);
    2. Tier 2.5 partial-state-aware atomics, exclusives, RCpc, & `DC ZVA` (`evalAtomicPartial`,
       11 constructors);
    3. Tier 3 rare non-temporal & AdvSIMD structure memory (`evalSyncFallbackPartial`, 14
       constructors). -/
@[expose] def evalFallbackPartial (ps : Arm64PartialFastState) (inst : Arm64.Instr) :
    Option Arm64PartialFastState :=
  optOrElse (evalPureFallbackPartial ps inst) fun _ =>
    optOrElse (evalAtomicPartial ps inst) fun _ =>
      evalSyncFallbackPartial ps inst

/-- Guarded unified soundness of `evalFallbackPartial` against `Arm64.execInstPure`, `KeepsFrozen`,
    `inst ≠ .system false 0#16`, `guardedStatic`, `GuardedStaticMapped`, and `GuardedPreserved`. -/
theorem evalFallbackPartial_guarded_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} {inst : Arm64.Instr}
    (hag : ps.Agrees ρ s)
    (hstep : evalFallbackPartial ps inst = some ps') :
    ps'.Agrees ρ (Arm64.execInstPure inst s) ∧
    s.mem.KeepsFrozen (Arm64.execInstPure inst s).mem ∧
    inst ≠ .system false 0#16 ∧
    ps'.guardedStatic = ps.guardedStatic ∧
    (GuardedStaticMapped ps →
      GuardedStaticMapped ps' ∧
      GuardedPreserved ps.guardedStatic s.mem (Arm64.execInstPure inst s).mem) := by
  unfold evalFallbackPartial at hstep
  cases h1 : evalPureFallbackPartial ps inst with
  | some ps1 =>
    rw [h1] at hstep
    injection hstep with hstep; subst hstep
    exact evalPureFallbackPartial_guarded_sound hag h1
  | none =>
    rw [h1] at hstep
    dsimp only [optOrElse] at hstep
    cases h2 : evalAtomicPartial ps inst with
    | some ps2 =>
      rw [h2] at hstep
      injection hstep with hstep; subst hstep
      exact evalAtomicPartial_guarded_sound hag h2
    | none =>
      rw [h2] at hstep
      dsimp only [optOrElse] at hstep
      exact evalSyncFallbackPartial_guarded_sound hag hstep

/-- Unified soundness of `evalFallbackPartial` against `Arm64.execInstPure`, `KeepsFrozen`, and
    `inst ≠ .system false 0#16`. -/
theorem evalFallbackPartial_sound {ρ : Nat → BitVec 64} {ps ps' : Arm64PartialFastState}
    {s : Arm64.State} {inst : Arm64.Instr}
    (hag : ps.Agrees ρ s)
    (hstep : evalFallbackPartial ps inst = some ps') :
    ps'.Agrees ρ (Arm64.execInstPure inst s) ∧
    s.mem.KeepsFrozen (Arm64.execInstPure inst s).mem ∧
    inst ≠ .system false 0#16 := by
  obtain ⟨h1, h2, h3, _, _⟩ := evalFallbackPartial_guarded_sound hag hstep
  exact ⟨h1, h2, h3⟩

end ProofLib.Arm64.FastExec
