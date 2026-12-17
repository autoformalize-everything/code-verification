/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.ISA.Syntax
public import Arm64.Trusted.SystemISA.State

/-!
# Privileged AArch64 System Instruction Syntax (`Arm64.Trusted.SystemISA.Syntax`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions only,
  0 theorems).
- **Purpose & Key Exports**: Defines privileged/system A64 instruction AST (`SystemInstr`) covering
  `MRS` / `MSR (register)`, `MSR <PStateField>, #imm4` (`SPSel`, `DAIFSet`, `DAIFClr`, `DIT`),
  `ERET`, exception-generating instructions (`SVC`, `HVC`, `SMC`, `BRK`), `SYS` maintenance
  operations (`TLBI`, `IC`, `DC`, `AT`), hint/wait operations (`NOP`, `YIELD`, `WFE`, `WFI`,
  `SEV`, `SEVL`), memory barriers (`CLREX`, `DSB`, `DMB`, `ISB`), and delegation of
  general-purpose, SIMD/FP, and load/store instructions to `Arm64.Instr`.
-/

@[expose] public section

namespace Arm64

namespace SystemISA

/-- `PSTATE` immediate operand field in `MSR <pstatefield>, #<imm4>` (`MSR_SI_pstate`). -/
inductive PStateField where
  /-- `SPSel` (`op1 = 000, op2 = 101`, `min_EL = EL1`): sets `PSTATE.SP := imm4[0]`. -/
  | SPSel
  /-- `DAIFSet` (`op1 = 011, op2 = 110`, gated by `AArch64_CheckDAIFAccess`): ORs `imm4[3:0]` into `DAIF`. -/
  | DAIFSet
  /-- `DAIFClr` (`op1 = 011, op2 = 111`, gated by `AArch64_CheckDAIFAccess`): clears `imm4[3:0]` in `DAIF`. -/
  | DAIFClr
  /-- `DIT` (`op1 = 011, op2 = 010`, `min_EL = EL0`, `FEAT_DIT`): sets `PSTATE.DIT := imm4[0]`. -/
  | DIT
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Classification of `SYS #<op1>, <Cn>, <Cm>, #<op2>{, <Xt>}` maintenance operations (`SysOp` in ASL). -/
inductive SysMaintKind where
  /-- TLB invalidation (`TLBI`, `CRn ∈ {0b1000, 0b1001}`). -/
  | tlbi
  /-- Instruction cache maintenance (`IC`, `CRn = 0b0111, CRm ∈ {0b0001, 0b0101}`). -/
  | ic
  /-- Data cache maintenance (`DC`, `CRn = 0b0111`). -/
  | dc
  /-- Address translation (`AT`, `CRn = 0b0111, CRm ∈ {0b1000, 0b1001}`). -/
  | at
  /-- Other `SYS` encodings (`op0 = 0b01`). -/
  | other
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Evaluated `SYS` maintenance transaction forwarded to `SystemBus.sysMaint`. -/
structure SysMaintOp where
  kind : SysMaintKind
  op1  : BitVec 3
  crn  : BitVec 4
  crm  : BitVec 4
  op2  : BitVec 3
  arg  : BitVec 64
  deriving DecidableEq, Repr, Inhabited, BEq

/-- True when `op` is `DC ZVA, Xt` (`op1 = 011, CRn = 0111, CRm = 0100, op2 = 001`). -/
@[inline] def SysMaintOp.isDcZva (op : SysMaintOp) : Bool :=
  op.kind == .dc && op.op1 == 0b011#3 && op.crn == 0b0111#4 &&
  op.crm == 0b0100#4 && op.op2 == 0b001#3

/-- Minimum Exception level required to execute a `SYS` instruction (`op1`-encoded privilege per
    ARMv8-A `SYS_CR_systeminstrs` / `SysOp`). -/
@[inline] def sysMaintMinEL (op1 : BitVec 3) : ExceptionLevel :=
  match op1.toNat with
  | 0 | 1 | 2 => .EL1
  | 3         => .EL0
  | 4 | 5     => .EL2
  | 6         => .EL3
  | _         => .EL1

/-- Architectural `HINT` / wait / event instruction (`0xd503201f | (imm7 << 5)`). -/
inductive SysHintOp where
  /-- `NOP` (`imm7 = 0`). -/
  | nop
  /-- `YIELD` (`imm7 = 1`). -/
  | yield
  /-- `WFE` (`imm7 = 2`). -/
  | wfe
  /-- `WFI` (`imm7 = 3`). -/
  | wfi
  /-- `SEV` (`imm7 = 4`). -/
  | sev
  /-- `SEVL` (`imm7 = 5`). -/
  | sevl
  /-- Unallocated or NOP-compatible hint (`imm7 ∉ {0..5}`). -/
  | other (imm7 : BitVec 7)
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Architectural barrier / exclusive-monitor clear operation (`0xd503301f | (crm << 8) | (op2 << 5)`). -/
inductive SysBarrierOp where
  /-- `CLREX {#imm4}` (`op2 = 0b010`): clears the local exclusive monitor. -/
  | clrex
  /-- `DSB <option>` (`op2 = 0b100`): data synchronization barrier. -/
  | dsb
  /-- `DMB <option>` (`op2 = 0b101`): data memory barrier. -/
  | dmb
  /-- `ISB {#imm4}` (`op2 = 0b110`): instruction synchronization barrier. -/
  | isb
  deriving DecidableEq, Repr, Inhabited, BEq

/-- Privileged/system AArch64 A64 instruction AST, delegating general-purpose, SIMD/FP, and
    load/store instructions to `Arm64.Instr`. -/
inductive SystemInstr where
  /-- `MRS <Xt>, <SysRegId>` (`MRS_RS_systemmove`). -/
  | mrs (rt : Reg) (reg : SysRegId)
  /-- `MSR <SysRegId>, <Xt>` (`MSR_SR_systemmove`). -/
  | msrReg (reg : SysRegId) (rt : Reg)
  /-- `MSR <PStateField>, #<imm4>` (`MSR_SI_pstate`). -/
  | msrImm (field : PStateField) (imm4 : BitVec 4)
  /-- `ERET` (`0xd69f03e0`, `ERET_64E_branch_reg`). -/
  | eret
  /-- `SVC #<imm16>` (`SVC_EX_exception`, `0xd4000001 | (imm16 << 5)`). -/
  | svc (imm16 : BitVec 16)
  /-- `HVC #<imm16>` (`HVC_EX_exception`, `0xd4000002 | (imm16 << 5)`). -/
  | hvc (imm16 : BitVec 16)
  /-- `SMC #<imm16>` (`SMC_EX_exception`, `0xd4000003 | (imm16 << 5)`). -/
  | smc (imm16 : BitVec 16)
  /-- `BRK #<imm16>` (`BRK_EX_exception`, `0xd4200000 | (imm16 << 5)`). -/
  | brk (imm16 : BitVec 16)
  /-- `SYS #<op1>, <Cn>, <Cm>, #<op2>{, <Xt>}` (`TLBI`, `IC`, `DC`, `AT`, `SYS_CR_systeminstrs`). -/
  | sys (kind : SysMaintKind) (op1 : BitVec 3) (crn crm : BitVec 4) (op2 : BitVec 3) (rt : Reg)
  /-- `HINT` / wait / event instructions (`NOP`, `YIELD`, `WFE`, `WFI`, `SEV`, `SEVL`, ...). -/
  | hint (op : SysHintOp)
  /-- Barriers and exclusive-monitor clear (`CLREX`, `DSB`, `DMB`, `ISB`). -/
  | barrier (op : SysBarrierOp) (crm : BitVec 4)
  /-- General-purpose, SIMD/FP, SVE, and load/store instruction delegated to `Arm64.Instr`. -/
  | base (inst : Arm64.Instr)
  deriving DecidableEq, Repr, Inhabited

/-- True when `inst : Arm64.Instr` accesses FP, AdvSIMD, cryptographic, or SVE state and is
    therefore subject to `AArch64.CheckFPAdvSIMDEnabled()` (`CPACR_EL1.FPEN`, `EC = 0x07`).
    Exhaustive over `Arm64.Instr` (no wildcard) so newly added constructors must be classified. -/
def isSimdFpInstr : Arm64.Instr → Bool
  | .ldrSimd .. | .strSimd .. | .ldrSimdLit .. | .ldpSimd .. | .stpSimd ..
  | .ldnpSimd .. | .stnpSimd .. | .st1SinglePost .. | .simdLdSt1Single ..
  | .simdLdStSingle .. | .simdLdSt1Multi .. | .simdLdStMulti ..
  | .simdLd1r .. | .simdLd2r .. | .simdLd3r .. | .simdLd4r ..
  | .fmovGprVec .. | .fpDataProc1 .. | .fpDataProc2 .. | .fpCompare ..
  | .fpImm .. | .fpCondCompare .. | .fpCondSelect .. | .fpDataProc3 .. | .fpFixedConv ..
  | .simdImmShift .. | .simdInsDup .. | .simdThreeSame .. | .simdTwoRegMisc ..
  | .simdAcrossLanes .. | .simdPermute .. | .simdExt .. | .simdTbl ..
  | .simdAddpScalar .. | .simdDupScalar .. | .simdShlScalar .. | .simdPmull ..
  | .simdThreeDiff .. | .aes .. | .cryptoSha2Reg .. | .cryptoSha3Reg ..
  | .cryptoSha512Reg2 .. | .cryptoSha512Reg3 .. | .cryptoSha3FourReg .. | .cryptoXar ..
  | .simdFabdScalar .. | .simdIntToFpScalar .. | .simdFpToIntScalar ..
  | .simdFmulElem2s .. | .simdFaddpScalar .. | .simdElem .. | .simdScalar ..
  | .sve .. => true
  | .adr .. | .addSubImm .. | .logicalImm .. | .moveWide .. | .bitfield .. | .extr ..
  | .b .. | .bl .. | .bCond .. | .cbz .. | .tbz .. | .br .. | .blr .. | .ret ..
  | .nop | .hint .. | .barrier .. | .sysReg .. | .msrDitImm .. | .dcZva ..
  | .system .. | .udf ..
  | .logicalShift .. | .addSubShift .. | .addSubExt .. | .addSubCarry ..
  | .condCompareReg .. | .condCompareImm .. | .condSelect ..
  | .dataProc1 .. | .dataProc2 .. | .dataProc3 .. | .crc32 ..
  | .ldr .. | .ldrLit .. | .str .. | .ldp .. | .stp .. | .ldnp .. | .stnp ..
  | .ldarStlr .. | .ldxr .. | .stxr .. | .ldxp .. | .stxp ..
  | .cas .. | .casp .. | .atomicRmw .. | .ldapr .. | .ldapurStlur ..
  | .prfm .. | .prfmLit .. => false

end SystemISA

export SystemISA (
  PStateField
  SysMaintKind
  SysMaintOp
  SysHintOp
  SysBarrierOp
  SystemInstr
)

end Arm64
