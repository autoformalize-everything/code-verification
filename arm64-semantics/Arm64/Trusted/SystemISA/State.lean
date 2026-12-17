/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.ISA.State

/-!
# Privileged AArch64 System CPU State (`Arm64.Trusted.SystemISA.State`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions only,
  0 theorems).
- **Purpose & Key Exports**: OS- and SoC-independent privileged AArch64 CPU core state:
  - `ExceptionLevel` (`EL0`, `EL1`, `EL2`, `EL3`) and `ExceptionMode` (`EL0t`, `EL1t`, `EL1h`,
    `EL2t`, `EL2h`, `EL3t`, `EL3h`), matching ARM ASL `PSTATE.EL`, `PSTATE.SP`, and `ELFromSPSR`.
  - `DaifFlags` (`d a i f : Bool`, 4-bit `PSTATE.[D,A,I,F]` mask at `DAIF[9:6]` / `SPSR_ELx[9:6]`).
  - `SysRegId` (`op0 : BitVec 2`, `op1 : BitVec 3`, `crn : BitVec 4`, `crm : BitVec 4`,
    `op2 : BitVec 3`) with named system register constants and `op1` minimum privilege
    `SysRegId.minEL`.
  - `SystemCpuState`: core registers, banked `EL0`–`EL2` stack pointers and exception/control
    registers, active stack-pointer helpers (`activeSP` / `writeActiveSP`), and `EL0t` projection
    and embedding helpers (`ofUserCpuState` / `toUserCpuState`).
-/

@[expose] public section

namespace Arm64

namespace SystemISA

/-- Architectural AArch64 Exception level (`PSTATE.EL : bits(2)`). -/
inductive ExceptionLevel where
  | EL0
  | EL1
  | EL2
  | EL3
  deriving DecidableEq, Repr, Inhabited, BEq

namespace ExceptionLevel

/-- Encode `ExceptionLevel` as its architectural 2-bit `PSTATE.EL` field (`00..11`). -/
@[inline] def toBits : ExceptionLevel → BitVec 2
  | .EL0 => 0b00#2
  | .EL1 => 0b01#2
  | .EL2 => 0b10#2
  | .EL3 => 0b11#2

/-- Decode a 2-bit `PSTATE.EL` value into `ExceptionLevel`. -/
@[inline] def ofBits (b : BitVec 2) : ExceptionLevel :=
  match b.toNat with
  | 0 => .EL0
  | 1 => .EL1
  | 2 => .EL2
  | _ => .EL3

/-- Numeric privilege rank (`0` for `EL0` through `3` for `EL3`). -/
@[inline] def toNat : ExceptionLevel → Nat
  | .EL0 => 0
  | .EL1 => 1
  | .EL2 => 2
  | .EL3 => 3

/-- Boolean privilege comparison `a ≤ b`. -/
@[inline] def le (a b : ExceptionLevel) : Bool :=
  a.toNat ≤ b.toNat

/-- Boolean strict privilege comparison `a < b`. -/
@[inline] def lt (a b : ExceptionLevel) : Bool :=
  a.toNat < b.toNat

instance : LE ExceptionLevel where
  le a b := a.toNat ≤ b.toNat

instance : LT ExceptionLevel where
  lt a b := a.toNat < b.toNat

instance (a b : ExceptionLevel) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.toNat ≤ b.toNat))

instance (a b : ExceptionLevel) : Decidable (a < b) :=
  inferInstanceAs (Decidable (a.toNat < b.toNat))

end ExceptionLevel

/-- Combined AArch64 `(PSTATE.EL, PSTATE.SP)` mode encoded in `SPSR_ELx.M[4:0]` (`M[4] = 0`). -/
inductive ExceptionMode where
  | EL0t
  | EL1t
  | EL1h
  | EL2t
  | EL2h
  | EL3t
  | EL3h
  deriving DecidableEq, Repr, Inhabited, BEq

namespace ExceptionMode

/-- Decompose an `ExceptionMode` into `(el, spsel)`. -/
@[inline] def toElSp : ExceptionMode → ExceptionLevel × Bool
  | .EL0t => (.EL0, false)
  | .EL1t => (.EL1, false)
  | .EL1h => (.EL1, true)
  | .EL2t => (.EL2, false)
  | .EL2h => (.EL2, true)
  | .EL3t => (.EL3, false)
  | .EL3h => (.EL3, true)

/-- Construct an `ExceptionMode` from `(el, spsel)` (`EL0` always selects `SP_EL0`, i.e. `EL0t`). -/
@[inline] def ofElSp (el : ExceptionLevel) (spsel : Bool) : ExceptionMode :=
  match el, spsel with
  | .EL0, _     => .EL0t
  | .EL1, false => .EL1t
  | .EL1, true  => .EL1h
  | .EL2, false => .EL2t
  | .EL2, true  => .EL2h
  | .EL3, false => .EL3t
  | .EL3, true  => .EL3h

/-- Encode `(el, spsel)` as the 5-bit AArch64 `SPSR_ELx.M[4:0]` field (`M[4] = 0`, `M[3:2] = EL`,
    `M[1] = 0`, `M[0] = SP` with `SP = 0` at `EL0`). -/
@[inline] def encodeM5 (el : ExceptionLevel) (spsel : Bool) : BitVec 5 :=
  let spBit : BitVec 5 := if el != .EL0 && spsel then 1#5 else 0#5
  ((el.toBits.zeroExtend 5) <<< 2) ||| spBit

/-- Decode `SPSR_ELx.M[4:0]` per ARM ASL `ELFromSPSR`: valid in AArch64-only state iff
    `M[4] == 0` (AArch64), `M[1] == 0`, and `!(EL == EL0 && M[0] == 1)`. -/
@[inline] def decodeM5 (m : BitVec 5) : Option (ExceptionLevel × Bool) :=
  if m.getLsbD 4 || m.getLsbD 1 then
    none
  else
    let el := ExceptionLevel.ofBits (m.extractLsb' 2 2)
    let sp := m.getLsbD 0
    if el == .EL0 && sp then
      none
    else
      some (el, sp)

end ExceptionMode

/-- Architectural asynchronous exception mask flags `PSTATE.[D, A, I, F]`.
    In the 4-bit `DAIF` immediate and `SPSR_ELx[9:6]` / `DAIF[9:6]`, bit 3 is `D` (Debug),
    bit 2 is `A` (SError), bit 1 is `I` (IRQ), and bit 0 is `F` (FIQ). -/
@[ext]
structure DaifFlags where
  d : Bool := false
  a : Bool := false
  i : Bool := false
  f : Bool := false
  deriving DecidableEq, Repr, Inhabited, BEq

namespace DaifFlags

/-- All asynchronous exception masks cleared (`0b0000`). -/
def unmasked : DaifFlags := { d := false, a := false, i := false, f := false }

/-- All asynchronous exception masks set (`0b1111`, entered on `AArch64.TakeException`). -/
def allMasked : DaifFlags := { d := true, a := true, i := true, f := true }

/-- Pack `(d, a, i, f)` into a 4-bit vector `D:A:I:F` (`bit 3 = d`, ..., `bit 0 = f`). -/
@[inline] def toBits4 (x : DaifFlags) : BitVec 4 :=
  (if x.d then 0b1000#4 else 0#4) |||
  (if x.a then 0b0100#4 else 0#4) |||
  (if x.i then 0b0010#4 else 0#4) |||
  (if x.f then 0b0001#4 else 0#4)

/-- Unpack a 4-bit vector `D:A:I:F` (`bit 3 = d`, ..., `bit 0 = f`) into `DaifFlags`. -/
@[inline] def ofBits4 (b : BitVec 4) : DaifFlags :=
  { d := b.getLsbD 3
    a := b.getLsbD 2
    i := b.getLsbD 1
    f := b.getLsbD 0 }

/-- Format `DaifFlags` as the 64-bit `DAIF` system-register value (`bits[9:6] = D:A:I:F`). -/
@[inline] def toReg64 (x : DaifFlags) : BitVec 64 :=
  (x.toBits4.zeroExtend 64) <<< 6

/-- Extract `DaifFlags` from a 64-bit `DAIF` / `SPSR_ELx` value (`bits[9:6] = D:A:I:F`). -/
@[inline] def ofReg64 (v : BitVec 64) : DaifFlags :=
  ofBits4 (v.extractLsb' 6 4)

/-- Apply `MSR DAIFSet, #imm4` (`PSTATE.[D,A,I,F] |= imm4[3:0]`). -/
@[inline] def applySet (x : DaifFlags) (imm4 : BitVec 4) : DaifFlags :=
  ofBits4 (x.toBits4 ||| imm4)

/-- Apply `MSR DAIFClr, #imm4` (`PSTATE.[D,A,I,F] &= ~imm4[3:0]`). -/
@[inline] def applyClr (x : DaifFlags) (imm4 : BitVec 4) : DaifFlags :=
  ofBits4 (x.toBits4 &&& ~~~imm4)

end DaifFlags

/-- AArch64 System register coordinate `(op0, op1, CRn, CRm, op2)` (`MRS` / `MSR (register)`). -/
@[ext]
structure SysRegId where
  op0 : BitVec 2
  op1 : BitVec 3
  crn : BitVec 4
  crm : BitVec 4
  op2 : BitVec 3
  deriving DecidableEq, Repr, Inhabited, BEq

namespace SysRegId

/-- Decode the 15-bit `o0:op1:CRn:CRm:op2` field (`bits[19:5]`) of `MRS` / `MSR (register)`,
    where `sys_op0 = '1' :: o0` (`op0 ∈ {2, 3}`). -/
@[inline] def ofSys15 (sys15 : BitVec 15) : SysRegId :=
  { op0 := if sys15.getLsbD 14 then 3#2 else 2#2
    op1 := sys15.extractLsb' 11 3
    crn := sys15.extractLsb' 7 4
    crm := sys15.extractLsb' 3 4
    op2 := sys15.extractLsb' 0 3 }

/-- Encode `SysRegId` (with `op0 ∈ {2, 3}`) into the 15-bit `o0:op1:CRn:CRm:op2` instruction field. -/
@[inline] def toSys15 (r : SysRegId) : BitVec 15 :=
  let o0 : BitVec 1 := r.op0.extractLsb' 0 1
  o0 ++ r.op1 ++ r.crn ++ r.crm ++ r.op2

/-- Pack `(op0, op1, crn, crm, op2)` into a 16-bit coordinate key. -/
@[inline] def toBits16 (r : SysRegId) : BitVec 16 :=
  r.op0 ++ r.op1 ++ r.crn ++ r.crm ++ r.op2

-- Named AArch64 system register constants (`ISA_A64_xml_A_profile-2026-06`)

/-- `SCTLR_EL1` (`S3_0_C1_C0_0`): System Control Register (EL1). -/
def SCTLR_EL1 : SysRegId := ⟨3#2, 0#3, 1#4, 0#4, 0#3⟩
/-- `CPACR_EL1` (`S3_0_C1_C0_2`): Architectural Feature Access Control Register (EL1). -/
def CPACR_EL1 : SysRegId := ⟨3#2, 0#3, 1#4, 0#4, 2#3⟩
/-- `TTBR0_EL1` (`S3_0_C2_C0_0`): Translation Table Base Register 0 (EL1). -/
def TTBR0_EL1 : SysRegId := ⟨3#2, 0#3, 2#4, 0#4, 0#3⟩
/-- `TTBR1_EL1` (`S3_0_C2_C0_1`): Translation Table Base Register 1 (EL1). -/
def TTBR1_EL1 : SysRegId := ⟨3#2, 0#3, 2#4, 0#4, 1#3⟩
/-- `TCR_EL1` (`S3_0_C2_C0_2`): Translation Control Register (EL1). -/
def TCR_EL1 : SysRegId := ⟨3#2, 0#3, 2#4, 0#4, 2#3⟩
/-- `MAIR_EL1` (`S3_0_C10_C2_0`): Memory Attribute Indirection Register (EL1). -/
def MAIR_EL1 : SysRegId := ⟨3#2, 0#3, 10#4, 2#4, 0#3⟩
/-- `VBAR_EL1` (`S3_0_C12_C0_0`): Vector Base Address Register (EL1). -/
def VBAR_EL1 : SysRegId := ⟨3#2, 0#3, 12#4, 0#4, 0#3⟩
/-- `ESR_EL1` (`S3_0_C5_C2_0`): Exception Syndrome Register (EL1). -/
def ESR_EL1 : SysRegId := ⟨3#2, 0#3, 5#4, 2#4, 0#3⟩
/-- `FAR_EL1` (`S3_0_C6_C0_0`): Fault Address Register (EL1). -/
def FAR_EL1 : SysRegId := ⟨3#2, 0#3, 6#4, 0#4, 0#3⟩
/-- `ELR_EL1` (`S3_0_C4_C0_1`): Exception Link Register (EL1). -/
def ELR_EL1 : SysRegId := ⟨3#2, 0#3, 4#4, 0#4, 1#3⟩
/-- `SPSR_EL1` (`S3_0_C4_C0_0`): Saved Program Status Register (EL1). -/
def SPSR_EL1 : SysRegId := ⟨3#2, 0#3, 4#4, 0#4, 0#3⟩
/-- `SP_EL0` (`S3_0_C4_C1_0`): Stack Pointer (EL0), accessible at `EL1` and above. -/
def SP_EL0 : SysRegId := ⟨3#2, 0#3, 4#4, 1#4, 0#3⟩
/-- `SP_EL1` (`S3_4_C4_C1_0`): Stack Pointer (EL1), accessible at `EL2` and above. -/
def SP_EL1 : SysRegId := ⟨3#2, 4#3, 4#4, 1#4, 0#3⟩
/-- `TPIDR_EL0` (`S3_3_C13_C0_2`): EL0 Read/Write Software Thread ID Register. -/
def TPIDR_EL0 : SysRegId := ⟨3#2, 3#3, 13#4, 0#4, 2#3⟩
/-- `TPIDR_EL1` (`S3_0_C13_C0_4`): EL1 Software Thread ID Register. -/
def TPIDR_EL1 : SysRegId := ⟨3#2, 0#3, 13#4, 0#4, 4#3⟩
/-- `CurrentEL` (`S3_0_C4_C2_2`): Current Exception Level (`bits[3:2] = PSTATE.EL`). -/
def CurrentEL : SysRegId := ⟨3#2, 0#3, 4#4, 2#4, 2#3⟩
/-- `DAIF` (`S3_3_C4_C2_1`): Interrupt Mask Bits (`bits[9:6] = D:A:I:F`). -/
def DAIF : SysRegId := ⟨3#2, 3#3, 4#4, 2#4, 1#3⟩
/-- `NZCV` (`S3_3_C4_C2_0`): Condition Flags (`bits[31:28] = N:Z:C:V`). -/
def NZCV : SysRegId := ⟨3#2, 3#3, 4#4, 2#4, 0#3⟩
/-- `FPCR` (`S3_3_C4_C4_0`): Floating-point Control Register. -/
def FPCR : SysRegId := ⟨3#2, 3#3, 4#4, 4#4, 0#3⟩
/-- `FPSR` (`S3_3_C4_C4_1`): Floating-point Status Register. -/
def FPSR : SysRegId := ⟨3#2, 3#3, 4#4, 4#4, 1#3⟩
/-- `SPSel` (`S3_0_C4_C2_0`): Stack Pointer Select (`bit[0] = PSTATE.SP`). -/
def SPSel : SysRegId := ⟨3#2, 0#3, 4#4, 2#4, 0#3⟩
/-- `CNTFRQ_EL0` (`S3_3_C14_C0_0`): Counter-timer Frequency Register. -/
def CNTFRQ_EL0 : SysRegId := ⟨3#2, 3#3, 14#4, 0#4, 0#3⟩
/-- `CNTVCT_EL0` (`S3_3_C14_C0_2`): Counter-timer Virtual Count Register. -/
def CNTVCT_EL0 : SysRegId := ⟨3#2, 3#3, 14#4, 0#4, 2#3⟩
/-- `CNTV_CTL_EL0` (`S3_3_C14_C3_1`): Counter-timer Virtual Timer Control Register. -/
def CNTV_CTL_EL0 : SysRegId := ⟨3#2, 3#3, 14#4, 3#4, 1#3⟩
/-- `CNTV_CVAL_EL0` (`S3_3_C14_C3_2`): Counter-timer Virtual Timer CompareValue Register. -/
def CNTV_CVAL_EL0 : SysRegId := ⟨3#2, 3#3, 14#4, 3#4, 2#3⟩
/-- `HCR_EL2` (`S3_4_C1_C1_0`): Hypervisor Configuration Register. -/
def HCR_EL2 : SysRegId := ⟨3#2, 4#3, 1#4, 1#4, 0#3⟩
/-- `CPTR_EL2` (`S3_4_C1_C1_2`): Architectural Feature Trap Register (EL2). -/
def CPTR_EL2 : SysRegId := ⟨3#2, 4#3, 1#4, 1#4, 2#3⟩
/-- `CNTHCTL_EL2` (`S3_4_C14_C1_0`): Counter-timer Hypervisor Control Register. -/
def CNTHCTL_EL2 : SysRegId := ⟨3#2, 4#3, 14#4, 1#4, 0#3⟩
/-- `CNTVOFF_EL2` (`S3_4_C14_C0_3`): Counter-timer Virtual Offset Register. -/
def CNTVOFF_EL2 : SysRegId := ⟨3#2, 4#3, 14#4, 0#4, 3#3⟩
/-- `SCTLR_EL2` (`S3_4_C1_C0_0`): System Control Register (EL2). -/
def SCTLR_EL2 : SysRegId := ⟨3#2, 4#3, 1#4, 0#4, 0#3⟩
/-- `ELR_EL2` (`S3_4_C4_C0_1`): Exception Link Register (EL2). -/
def ELR_EL2 : SysRegId := ⟨3#2, 4#3, 4#4, 0#4, 1#3⟩
/-- `SPSR_EL2` (`S3_4_C4_C0_0`): Saved Program Status Register (EL2). -/
def SPSR_EL2 : SysRegId := ⟨3#2, 4#3, 4#4, 0#4, 0#3⟩
/-- `CTR_EL0` (`S3_3_C0_C0_1`): Cache Type Register. -/
def CTR_EL0 : SysRegId := ⟨3#2, 3#3, 0#4, 0#4, 1#3⟩
/-- `DCZID_EL0` (`S3_3_C0_C0_7`): Data Cache Zero ID Register. -/
def DCZID_EL0 : SysRegId := ⟨3#2, 3#3, 0#4, 0#4, 7#3⟩
/-- `DIT` (`S3_3_C4_C2_5`): Data Independent Timing (`bit[24] = PSTATE.DIT`). -/
def DIT : SysRegId := ⟨3#2, 3#3, 4#4, 2#4, 5#3⟩

/-- Minimum Exception level encoded by `op1` (`000/001/010/111 -> EL1`, `011 -> EL0`,
    `100/101 -> EL2`, `110 -> EL3`). Fixed violations (`el < minEL`) raise `UNDEFINED` (`EC = 0x00`);
    configurable traps on `op1 = 011` registers (such as `DAIF` at `EL0` under `SCTLR_EL1.UMA = 0`)
    raise `EC = 0x18` in the evaluator. -/
@[inline] def minEL (r : SysRegId) : ExceptionLevel :=
  match r.op1.toNat with
  | 0 | 1 | 2 => .EL1
  | 3         => .EL0
  | 4 | 5     => .EL2
  | 6         => .EL3
  | _         => .EL1

/-- True when `MSR <SysRegId>, Xt` is architecturally forbidden at `el` because the register is
    read-only (e.g., `CurrentEL`, `CTR_EL0`, `DCZID_EL0`, `CNTVCT_EL0`, and `CNTFRQ_EL0` below `EL3`). -/
@[inline] def isReadOnlyAt (r : SysRegId) (el : ExceptionLevel) : Bool :=
  r == CurrentEL || r == CTR_EL0 || r == DCZID_EL0 || r == CNTVCT_EL0 ||
  (r == CNTFRQ_EL0 && el != .EL3)

end SysRegId

/-- Privileged AArch64 CPU core state (`EL0`–`EL2`/`EL3`), keeping MMU, GIC, timer, and peripheral
    policy outside the CPU core behind `SystemBus`.

    `hcrEl2` is banked for `EL2` register reads/writes during boot handoff; `HCR_EL2.TGE` and
    `HCR_EL2.IMO` virtualization routing are not modeled, and exceptions taken above `EL1` fail
    closed in `ExecStatus.Exception`. -/
@[ext]
structure SystemCpuState where
  regs      : RegFile := RegFile.empty
  vregs     : VRegFile := VRegFile.empty
  pc        : BitVec 64 := 0#64
  pstate    : PState := PState.zero
  fpsr      : BitVec 32 := 0#32
  fpcr      : BitVec 32 := 0#32
  dit       : Bool := false
  /-- `PSTATE.IL` Illegal Execution state flag (`SPSR_ELx[20]`). Set by an illegal `ERET` (or
      restored from `SPSR_ELx[20]` on a legal `ERET`); checked after the PC-alignment check and a
      successful instruction fetch (both higher priority) but before decode via
      `AArch64_CheckIllegalState` (`EC = 0x0e`), and cleared on exception entry. -/
  il        : Bool := false
  sve       : SveState := SveState.empty
  exclLocal : Bool := false
  exclFails : List Bool := []
  el        : ExceptionLevel := .EL0
  spsel     : Bool := false
  daif      : DaifFlags := DaifFlags.unmasked
  spEl0     : BitVec 64 := 0#64
  spEl1     : BitVec 64 := 0#64
  spEl2     : BitVec 64 := 0#64
  vbarEl1   : BitVec 64 := 0#64
  elrEl1    : BitVec 64 := 0#64
  spsrEl1   : BitVec 64 := 0#64
  esrEl1    : BitVec 64 := 0#64
  farEl1    : BitVec 64 := 0#64
  tpidrEl0  : BitVec 64 := 0#64
  tpidrEl1  : BitVec 64 := 0#64
  cpacrEl1  : BitVec 64 := 0#64
  elrEl2    : BitVec 64 := 0#64
  spsrEl2   : BitVec 64 := 0#64
  hcrEl2    : BitVec 64 := 0#64
  status    : ExecStatus := .Running

instance : Inhabited SystemCpuState := ⟨{}⟩

namespace SystemCpuState

/-- Active architectural stack pointer `SP{64}()` selected by `(el, spsel)`:
    `spEl0` when `el == .EL0 || !spsel`, else `spEl1` at `EL1` and `spEl2` at `EL2`.
    `EL3` has no banked `SP_EL3` in this `EL0`–`EL2` core (`stepSystem?` / `SystemStep` /
    `execSystemInst` fail closed at `EL3`), so `.EL3` never aliases `spEl2`. -/
@[inline] def activeSP (s : SystemCpuState) : BitVec 64 :=
  if s.el == .EL0 || !s.spsel then
    s.spEl0
  else
    match s.el with
    | .EL0 => s.spEl0
    | .EL1 => s.spEl1
    | .EL2 => s.spEl2
    | .EL3 => 0#64

/-- Write the active architectural stack pointer `SP{64}()` selected by `(el, spsel)`.
    At unmodeled `EL3h` (`el == .EL3 && spsel`), leaves state unchanged rather than aliasing
    `spEl2`. -/
@[inline] def writeActiveSP (s : SystemCpuState) (val : BitVec 64) : SystemCpuState :=
  if s.el == .EL0 || !s.spsel then
    { s with spEl0 := val }
  else
    match s.el with
    | .EL0 => { s with spEl0 := val }
    | .EL1 => { s with spEl1 := val }
    | .EL2 => { s with spEl2 := val }
    | .EL3 => s

/-- Read a 64-bit general-purpose register (`X0..X30`, active `SP`, or `XZR`). -/
@[inline] def readReg64 (s : SystemCpuState) (r : Reg) : BitVec 64 :=
  match r with
  | .gpr idx => if idx == 31#5 then 0#64 else s.regs.read idx
  | .sp      => s.activeSP
  | .xzr     => 0#64

/-- Write a 64-bit general-purpose register (`X0..X30`, active `SP`, or `XZR`). -/
@[inline] def writeReg64 (s : SystemCpuState) (r : Reg) (val : BitVec 64) : SystemCpuState :=
  match r with
  | .gpr idx => { s with regs := if idx == 31#5 then s.regs else s.regs.write idx val }
  | .sp      => s.writeActiveSP val
  | .xzr     => s

/-- Read the low 32 bits of a general-purpose register (`W0..W30`, active `WSP`, or `WZR`). -/
@[inline] def readReg32 (s : SystemCpuState) (r : Reg) : BitVec 32 :=
  (s.readReg64 r).truncate 32

/-- Write a 32-bit value to a general-purpose register, zero-extending to 64 bits. -/
@[inline] def writeReg32 (s : SystemCpuState) (r : Reg) (val : BitVec 32) : SystemCpuState :=
  s.writeReg64 r (val.zeroExtend 64)

/-- Read register `r` at width `w` (`W32` zero-extended to 64 bits, or `W64`). -/
@[inline] def readReg (s : SystemCpuState) (w : Width) (r : Reg) : BitVec 64 :=
  match w with
  | .W32 => (s.readReg32 r).zeroExtend 64
  | .W64 => s.readReg64 r

/-- Write register `r` at width `w` (`W32` truncates and zero-extends; `W64` writes 64 bits). -/
@[inline] def writeReg (s : SystemCpuState) (w : Width) (r : Reg) (val : BitVec 64) : SystemCpuState :=
  s.writeReg64 r (match w with | .W32 => (val.truncate 32).zeroExtend 64 | .W64 => val)

/-- Read a 128-bit SIMD/FP register (`V0..V31` / `Q0..Q31`). -/
@[inline] def readVReg128 (s : SystemCpuState) (idx : BitVec 5) : BitVec 128 :=
  s.vregs.read idx

/-- Write a 128-bit SIMD/FP register (`V0..V31` / `Q0..Q31`), zeroing upper SVE bits `[VL-1:128]`. -/
@[inline] def writeVReg128 (s : SystemCpuState) (idx : BitVec 5) (val : BitVec 128) : SystemCpuState :=
  { s with
    vregs := s.vregs.write idx val
    sve   := s.sve.clearZHigh idx }

/-- Read scalable vector register `Z[idx]`, masked to `[VL-1:0]`. -/
def readZReg (s : SystemCpuState) (idx : BitVec 5) : BitVec 2048 :=
  let lo : BitVec 2048 := (s.vregs.read idx).zeroExtend 2048
  let hi : BitVec 2048 := (s.sve.zHigh.read idx).zeroExtend 2048 <<< 128
  (hi ||| lo) &&& s.sve.zMask

/-- Write scalable vector register `Z[idx]`, masking to `[VL-1:0]`. -/
def writeZReg (s : SystemCpuState) (idx : BitVec 5) (val : BitVec 2048) : SystemCpuState :=
  let masked := val &&& s.sve.zMask
  { s with
    vregs := s.vregs.write idx (masked.truncate 128)
    sve   := { s.sve with zHigh := s.sve.zHigh.write idx ((masked >>> 128).truncate 1920) } }

/-- Read predicate register `P[idx]`, masked to `[PL-1:0]`. -/
@[inline] def readPReg (s : SystemCpuState) (idx : BitVec 4) : BitVec 256 :=
  s.sve.readPReg idx

/-- Write predicate register `P[idx]`, zeroing `[255:PL]`. -/
@[inline] def writePReg (s : SystemCpuState) (idx : BitVec 4) (val : BitVec 256) : SystemCpuState :=
  { s with sve := s.sve.writePReg idx val }

/-- Advance `PC` by 4 bytes (`s.pc + 4`). -/
@[inline] def advancePC (s : SystemCpuState) : SystemCpuState :=
  { s with pc := s.pc + 4#64 }

/-- Set `PC` to `newPC`. -/
@[inline] def setPC (s : SystemCpuState) (newPC : BitVec 64) : SystemCpuState :=
  { s with pc := newPC }

/-- Set execution status. -/
@[inline] def setStatus (s : SystemCpuState) (st : ExecStatus) : SystemCpuState :=
  { s with status := st }

/-- Whether the next non-faulting store-exclusive will spuriously fail (`s.exclFails.headD false`). -/
@[inline] def exclWillFail (s : SystemCpuState) : Bool :=
  s.exclFails.headD false

/-- Consume one store-exclusive spurious-failure oracle decision (`s.exclFails.tail`). -/
@[inline] def stepExclOracle (s : SystemCpuState) : SystemCpuState :=
  { s with exclFails := s.exclFails.tail }

/-- Architectural 16-byte stack-pointer alignment check (`CheckSPAlignment()` in ARM ASL). -/
@[inline] def spAligned (s : SystemCpuState) : Bool :=
  (s.activeSP &&& 0b1111#64) == 0#64

/-- Project pure user-visible CPU core registers (with active `SP` and empty memory) to
    `Arm64.CpuState Unit Unit` for delegating non-memory ALU/branch/SIMD/FP evaluation. -/
def toPureCpuState (s : SystemCpuState) : CpuState Unit Unit :=
  { regs      := s.regs
    vregs     := s.vregs
    sp        := s.activeSP
    pc        := s.pc
    pstate    := s.pstate
    mem       := Mem.empty
    tpidrEl0  := s.tpidrEl0
    fpsr      := s.fpsr
    dit       := s.dit
    exclFails := s.exclFails
    sve       := s.sve
    status    := s.status
    os        := () }

/-- Write back pure register/PC/flag/SIMD updates from `Arm64.CpuState Unit Unit` into `s`,
    preserving privileged banked registers and routing `s'.sp` into the active stack pointer. -/
def applyPureCpuState (s : SystemCpuState) (s' : CpuState Unit Unit) : SystemCpuState :=
  let s1 := s.writeActiveSP s'.sp
  { s1 with
    regs      := s'.regs
    vregs     := s'.vregs
    pc        := s'.pc
    pstate    := s'.pstate
    tpidrEl0  := s'.tpidrEl0
    fpsr      := s'.fpsr
    dit       := s'.dit
    exclFails := s'.exclFails
    sve       := s'.sve
    status    := s'.status }

/-- Embed a user-space (`EL0t`) `Arm64.CpuState Unit Unit` into `SystemCpuState` with FP/AdvSIMD
    and SVE enabled (`CPACR_EL1.FPEN = 0b11`, `CPACR_EL1.ZEN = 0b11`, i.e. `0x00330000`, matching
    user-space `Arm64.Step`, which executes FP/SIMD/SVE without access traps), `FPCR = 0`,
    unmasked `DAIF`, and optional exclusive-monitor
    tag `exclLocal` (defaulting to `true` so single-step `STXR*`/`STXP` matches user-space `Step`). -/
def ofUserCpuState (u : CpuState Unit Unit) (vbarEl1 : BitVec 64 := 0#64)
    (exclLocal : Bool := true) : SystemCpuState :=
  { regs      := u.regs
    vregs     := u.vregs
    pc        := u.pc
    pstate    := u.pstate
    fpsr      := u.fpsr
    fpcr      := 0#32
    dit       := u.dit
    sve       := u.sve
    exclLocal := exclLocal
    exclFails := u.exclFails
    el        := .EL0
    spsel     := false
    daif      := DaifFlags.unmasked
    spEl0     := u.sp
    vbarEl1   := vbarEl1
    tpidrEl0  := u.tpidrEl0
    cpacrEl1  := 0x00330000#64
    status    := u.status }

/-- Project an `EL0t` `(SystemCpuState, Mem Unit)` pair back to user-space `CpuState Unit Unit`. -/
def toUserCpuState (s : SystemCpuState) (mem : Mem Unit) : CpuState Unit Unit :=
  { regs      := s.regs
    vregs     := s.vregs
    sp        := s.activeSP
    pc        := s.pc
    pstate    := s.pstate
    mem       := mem
    tpidrEl0  := s.tpidrEl0
    fpsr      := s.fpsr
    dit       := s.dit
    exclFails := s.exclFails
    sve       := s.sve
    status    := s.status
    os        := () }

end SystemCpuState

end SystemISA

export SystemISA (
  ExceptionLevel
  ExceptionMode
  DaifFlags
  SysRegId
  SystemCpuState
)

end Arm64
