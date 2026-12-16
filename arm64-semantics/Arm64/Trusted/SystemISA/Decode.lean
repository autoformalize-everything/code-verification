/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.ISA.Decode
public import Arm64.Trusted.SystemISA.Syntax

/-!
# Privileged AArch64 System 32-Bit Instruction Decoder (`Arm64.Trusted.SystemISA.Decode`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions only,
  0 theorems).
- **Purpose & Key Exports**: `Arm64.SystemISA.decode` (`Arm64.decodeSystem`), mapping 32-bit
  little-endian A64 instruction words to `Option SystemInstr`. Decodes privileged and system A64
  encodings per ARM's A64 XML/ASL specification (`ISA_A64_xml_A_profile-2026-06`) and delegates
  general-purpose, SIMD/FP, SVE, and load/store words to `Arm64.decode`.
-/

@[expose] public section

namespace Arm64

namespace SystemISA

/-- Classify a `SYS #<op1>, <Cn>, <Cm>, #<op2>` instruction into `TLBI`, `IC`, `DC`, `AT`, or
    `other` following ARM ASL `SysOp(op1, CRn, CRm, op2)` (`shared_pseudocode.xml`). -/
def classifySysMaint (op1 : BitVec 3) (crn crm : BitVec 4) (op2 : BitVec 3) : SysMaintKind :=
  if crn == 0b1000#4 || crn == 0b1001#4 then
    .tlbi
  else if crn == 0b0111#4 then
    if crm == 0b1000#4 || crm == 0b1001#4 then
      .at
    else if (op1 == 0b000#3 && (crm == 0b0001#4 || crm == 0b0101#4) && op2 == 0b000#3) ||
            (op1 == 0b011#3 && crm == 0b0101#4 && op2 == 0b001#3) then
      .ic
    else if crm == 0b0100#4 || crm == 0b0110#4 || crm == 0b1010#4 || crm == 0b1011#4 ||
            crm == 0b1100#4 || crm == 0b1101#4 || crm == 0b1110#4 || crm == 0b1111#4 then
      .dc
    else
      .other
  else
    .other

/-- Decode a 7-bit `CRm:op2` hint immediate (`0xd503201f | (imm7 << 5)`) into `SysHintOp`. -/
@[inline] def decodeHintImm (imm7 : BitVec 7) : SysHintOp :=
  match imm7.toNat with
  | 0 => .nop
  | 1 => .yield
  | 2 => .wfe
  | 3 => .wfi
  | 4 => .sev
  | 5 => .sevl
  | _ => .other imm7

/-- Decode a 32-bit little-endian A64 instruction word into `Option SystemInstr`, returning `none`
    for permanently undefined (`UDF`) or unallocated/unmodeled encodings so `SystemStep` takes an
    architectural Undefined Instruction exception (`EC = 0x00`). -/
def decode (w : BitVec 32) : Option SystemInstr :=
  -- 1. ERET (`ERET_64E_branch_reg`: exact word `0xd69f03e0`)
  if w == 0xd69f03e0#32 then
    some .eret

  -- 2. Exception generation (`SVC`, `HVC`, `SMC`, `BRK`)
  else if (w &&& 0xffe0001f#32) == 0xd4000001#32 then
    some (.svc (w.extractLsb' 5 16))
  else if (w &&& 0xffe0001f#32) == 0xd4000002#32 then
    some (.hvc (w.extractLsb' 5 16))
  else if (w &&& 0xffe0001f#32) == 0xd4000003#32 then
    some (.smc (w.extractLsb' 5 16))
  else if (w &&& 0xffe0001f#32) == 0xd4200000#32 then
    some (.brk (w.extractLsb' 5 16))

  -- 3. `MRS <Xt>, <SysRegId>` (`MRS_RS_systemmove`: `(w & 0xfff00000) == 0xd5300000`)
  else if (w &&& 0xfff00000#32) == 0xd5300000#32 then
    let reg := SysRegId.ofSys15 (w.extractLsb' 5 15)
    let rt := Reg.fromZRBits (w.extractLsb' 0 5)
    some (.mrs rt reg)

  -- 4. `MSR <SysRegId>, <Xt>` (`MSR_SR_systemmove`: `(w & 0xfff00000) == 0xd5100000`)
  else if (w &&& 0xfff00000#32) == 0xd5100000#32 then
    let reg := SysRegId.ofSys15 (w.extractLsb' 5 15)
    let rt := Reg.fromZRBits (w.extractLsb' 0 5)
    some (.msrReg reg rt)

  -- 5. `MSR <PStateField>, #<imm4>` (`MSR_SI_pstate`: `(w & 0xfff8f01f) == 0xd500401f`)
  else if (w &&& 0xfff8f01f#32) == 0xd500401f#32 then
    let op1 : BitVec 3 := w.extractLsb' 16 3
    let imm4 : BitVec 4 := w.extractLsb' 8 4
    let op2 : BitVec 3 := w.extractLsb' 5 3
    if op1 == 0b000#3 && op2 == 0b101#3 then
      some (.msrImm .SPSel imm4)
    else if op1 == 0b011#3 && op2 == 0b110#3 then
      some (.msrImm .DAIFSet imm4)
    else if op1 == 0b011#3 && op2 == 0b111#3 then
      some (.msrImm .DAIFClr imm4)
    else if op1 == 0b011#3 && op2 == 0b010#3 then
      some (.msrImm .DIT imm4)
    else
      none

  -- 6. `SYS` / maintenance ops (`TLBI`, `IC`, `DC`, `AT`: `(w & 0xfff80000) == 0xd5080000`)
  else if (w &&& 0xfff80000#32) == 0xd5080000#32 then
    let op1 : BitVec 3 := w.extractLsb' 16 3
    let crn : BitVec 4 := w.extractLsb' 12 4
    let crm : BitVec 4 := w.extractLsb' 8 4
    let op2 : BitVec 3 := w.extractLsb' 5 3
    let rt := Reg.fromZRBits (w.extractLsb' 0 5)
    some (.sys (classifySysMaint op1 crn crm op2) op1 crn crm op2 rt)

  -- 7. `HINT` / wait / event ops (`NOP`, `YIELD`, `WFE`, `WFI`, `SEV`, `SEVL`, ...:
  --    `(w & 0xfffff01f) == 0xd503201f`)
  else if (w &&& 0xfffff01f#32) == 0xd503201f#32 then
    some (.hint (decodeHintImm (w.extractLsb' 5 7)))

  -- 8. Barriers & exclusive-monitor clear (`CLREX`, `DSB`, `DMB`, `ISB`:
  --    `(w & 0xfffff01f) == 0xd503301f`)
  else if (w &&& 0xfffff01f#32) == 0xd503301f#32 then
    let crm : BitVec 4 := w.extractLsb' 8 4
    let op2 : BitVec 3 := w.extractLsb' 5 3
    match op2.toNat with
    | 2 => some (.barrier .clrex crm)
    | 4 => some (.barrier .dsb crm)
    | 5 => some (.barrier .dmb crm)
    | 6 => some (.barrier .isb crm)
    | _ => none

  -- 9. Delegate all general-purpose, SIMD/FP, SVE, and load/store encodings to `Arm64.decode`,
  --    filtering out `.udf` so permanently undefined words trigger architectural Undefined (`EC = 0x00`).
  else
    match Arm64.decode w with
    | some (.udf _) => none
    | some inst     => some (.base inst)
    | none          => none

end SystemISA

/-- Decode a 32-bit little-endian A64 word into `Option SystemInstr` (`SystemISA.decode`). -/
abbrev decodeSystem := SystemISA.decode

end Arm64
