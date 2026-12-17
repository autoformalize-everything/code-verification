/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.ISA.Memory
public import Arm64.Trusted.ISA.Eval
public import Arm64.Trusted.SystemISA.State
public import Arm64.Trusted.SystemISA.Syntax

/-!
# Privileged AArch64 System Bus, Exception Entry/Return, & Evaluator (`Arm64.Trusted.SystemISA.Eval`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, `CoreInitOnly`, definitions only,
  0 theorems).
- **Purpose & Key Exports**:
  - `BusResult`, `SysAccessResult`, `SysMaintResult`, and `SystemBus Hw`: abstract CPU-to-interconnect
    interface (`fetch`, `load`, `store`, `readSysReg`, `writeSysReg`, `sysMaint`, `hvcCall`,
    `pendingIrq`) plus `SystemBus.flatMem` over `Mem Unit`.
  - Architectural ARMv8-A exception entry (`takeException`, `exceptionVectorOffset`, `packSPSR`,
    `packESR`, `sysAccessTrapIss`, matching `AArch64_TakeException`, `GetPSRFromPSTATE`, and
    `AArch64_ReportException`) and exception return (`execEret`, `illegalExceptionReturn`, matching
    `AArch64_ExceptionReturn`, `IllegalExceptionReturn`, and `SetPSTATEFromPSR` including
    `PSTATE.IL`).
  - Single-instruction evaluator `execSystemInst` distinguishing `UNDEFINED` (`EC = 0x00`) on fixed
    privilege/read-only/unallocated encodings from configurable `AArch64_SystemAccessTrap`
    (`EC = 0x18`), `CPACR_EL1.ZEN` SVE traps (`EC = 0x19`), and `CPACR_EL1.FPEN` traps
    (`EC = 0x07`), routing memory accesses through
    `bus.load` / `bus.store` (`DABORT` with `FAR_EL1` on `.fault`), and delegating pure
    register/SIMD/FP operations to `Arm64.execInstPure`.
-/

@[expose] public section

namespace Arm64

namespace SystemISA

/-! ## Abstract System Bus Interface -/

/-- Result of a `SystemBus` instruction-fetch, load, or store transaction:
    - `.ok val`: transaction succeeded with payload `val`;
    - `.fault (esrIss, far)`: memory or translation fault with 25-bit `ESR_EL1.ISS` syndrome and
      64-bit faulting virtual address `FAR_EL1`. -/
inductive BusResult (α : Type) where
  | ok (val : α)
  | fault (info : BitVec 25 × BitVec 64)
  deriving DecidableEq, Repr, BEq

/-- Result of a `SystemBus` system-register transaction:
    - `.ok val`: access succeeded;
    - `.trapSys18`: configurable system-access trap to `EL1` (`AArch64_SystemAccessTrap`,
      `EC = 0x18`, e.g., `SCTLR_EL1.UCT`/`UCI` or `CNTKCTL_EL1`);
    - `.undef`: unallocated or architecturally `UNDEFINED` encoding (`EC = 0x00`). -/
inductive SysAccessResult (α : Type) where
  | ok (val : α)
  | trapSys18
  | undef
  deriving DecidableEq, Repr, BEq

/-- Result of a `SystemBus.sysMaint` (`TLBI`, `IC`, `DC`, `AT`) transaction:
    - `.ok val`: maintenance operation succeeded;
    - `.trapSys18`: configurable system-access trap to `EL1` (`AArch64_SystemAccessTrap`,
      `EC = 0x18`, e.g., `SCTLR_EL1.DZE = 0` on `DC ZVA` or `SCTLR_EL1.UCI = 0` at `EL0`);
    - `.undef`: unallocated, prohibited (`DCZID_EL0.DZP = 1`), or architecturally `UNDEFINED`
      encoding (`EC = 0x00`);
    - `.dabort (esrIss, far)`: synchronous Data Abort (`EC = 0x24`/`0x25`, `FAR_EL1 = far`)
      from a VA-based cache maintenance fault (e.g., unwritable/unmapped `DC ZVA` target). -/
inductive SysMaintResult (α : Type) where
  | ok (val : α)
  | trapSys18
  | undef
  | dabort (info : BitVec 25 × BitVec 64)
  deriving DecidableEq, Repr, BEq

/-- Abstract CPU-to-system interconnect parameterizing privileged CPU core execution over external
    hardware `Hw` (flat memory, MMU page tables, interrupt controller, timer, MMIO peripherals, or
    hypervisor firmware). -/
structure SystemBus (Hw : Type) where
  /-- Fetch a 32-bit little-endian instruction word at virtual address `pc` and privilege `el`. -/
  fetch : BitVec 64 → ExceptionLevel → Hw → BusResult (BitVec 32)
  /-- Load a little-endian `MemWidth` (`1`/`2`/`4`/`8` bytes, zero-extended to 64 bits) at `addr`,
      returning `(val, hw')` so MMIO reads may update peripheral state. -/
  load : BitVec 64 → MemWidth → ExceptionLevel → Hw → BusResult (BitVec 64 × Hw)
  /-- Store the low `1`/`2`/`4`/`8` bytes of `val` in little-endian order at `addr`. -/
  store : BitVec 64 → MemWidth → BitVec 64 → ExceptionLevel → Hw → BusResult Hw
  /-- Read an external system register not banked inside `SystemCpuState` (e.g., MMU or generic
      timer registers), returning `.ok`, `.trapSys18` (`EC = 0x18`), or `.undef` (`EC = 0x00`). -/
  readSysReg : SysRegId → ExceptionLevel → Hw → SysAccessResult (BitVec 64 × Hw) :=
    fun _ _ _ => .undef
  /-- Write an external system register not banked inside `SystemCpuState`, returning `.ok`,
      `.trapSys18` (`EC = 0x18`), or `.undef` (`EC = 0x00`). -/
  writeSysReg : SysRegId → BitVec 64 → ExceptionLevel → Hw → SysAccessResult Hw :=
    fun _ _ _ _ => .undef
  /-- Execute a `SYS` maintenance operation (`TLBI`, `IC`, `DC`, `AT`, including `DC ZVA`),
      returning `.ok`, `.trapSys18` (`EC = 0x18`), `.undef` (`EC = 0x00`), or `.dabort`
      (`EC = 0x24`/`0x25`, `FAR_EL1`). Defaults to `.undef` on `DC ZVA` (fail-closed unless
      explicitly implemented) and on unallocated `SYS` encodings (`SysMaintKind.other`, which are
      `UNDEFINED` per ASL `SysOp` / `AArch64.SysInstr`), and `.ok hw` on other `TLBI`/`IC`/`DC`/`AT`
      maintenance ops. -/
  sysMaint : SysMaintOp → ExceptionLevel → Hw → SysMaintResult Hw :=
    fun op _ hw => if op.isDcZva || op.kind == .other then .undef else .ok hw
  /-- Optional external hypervisor / firmware hook for `HVC #imm16` at `EL1+` (e.g., PSCI);
      returning `none` falls back to fail-closed unhandled `HVC`. -/
  hvcCall : BitVec 16 → SystemCpuState → Hw → Option (SystemCpuState × Hw) := fun _ _ _ => none
  /-- True when an asynchronous physical `IRQ` is asserted toward the CPU core. -/
  pendingIrq : Hw → Bool := fun _ => false

namespace SystemBus

/-- Zero `n` consecutive 8-byte doublewords starting at `ea` in `Mem Unit`, reporting a write
    level-0 Translation fault (`DFSC = 0b000100 = 0x04`, `WnR = 1`) with `FAR = regval` (per ARM ASL
    `AArch64_DataMemZero`) if any word in the block is not writable. -/
def memZeroWords64 (ea regval : BitVec 64) (n : Nat) (m : Mem Unit) : BusResult (Mem Unit) :=
  match n with
  | 0 => .ok m
  | k + 1 =>
    if m.canWrite ea 8 then
      memZeroWords64 (ea + 8#64) regval k (m.writeSized .X64 ea 0#64)
    else
      .fault (0x44#25, regval)

/-- Canonical flat architectural memory bus over `Mem Unit`, checking `canExec`/`canRead`/`canWrite`,
    exposing read-only `DCZID_EL0 = 4` (64-byte `DC ZVA` granule), zeroing 64-byte blocks on
    `DC ZVA` via `sysMaint` (other `TLBI`/`IC`/`DC`/`AT` ops are `NOP`s; unallocated
    `SysMaintKind.other` encodings are `UNDEFINED`), and reporting every access failure as a
    level-0 Translation fault (`IFSC`/`DFSC = 0b000100 = 0x04`, `WnR = bit 6` on stores) with the
    faulting virtual address as `FAR`. -/
def flatMem : SystemBus (Mem Unit) where
  fetch pc _el m :=
    if m.canExec pc 4 then .ok (m.read32 pc)
    else .fault (0x04#25, pc)
  load addr sz _el m :=
    if m.canRead addr sz.bytes then .ok (m.readSized sz false addr, m)
    else .fault (0x04#25, addr)
  store addr sz val _el m :=
    if m.canWrite addr sz.bytes then .ok (m.writeSized sz addr val)
    else .fault (0x44#25, addr)
  readSysReg reg _el m :=
    if reg == SysRegId.DCZID_EL0 then .ok (4#64, m) else .undef
  sysMaint op _el m :=
    if op.isDcZva then
      let ea := op.arg &&& ~~~63#64
      match memZeroWords64 ea op.arg 8 m with
      | .ok m' => .ok m'
      | .fault info => .dabort info
    else if op.kind == .other then
      .undef
    else
      .ok m
  pendingIrq _ := false

end SystemBus

/-! ## ARMv8-A Exception Syndromes, Vector Offsets, Entry (`takeException`), and Return (`execEret`) -/

/-- Vector entry offset selector within a 4-entry `0x200`-byte exception vector group
    (`AArch64.TakeException` in ARM ASL). -/
inductive ExceptionVectorKind where
  /-- Synchronous exception (`+ 0x000`). -/
  | sync
  /-- Physical IRQ (`+ 0x080`). -/
  | irq
  /-- Physical FIQ (`+ 0x100`). -/
  | fiq
  /-- System Error (`SError`, `+ 0x180`). -/
  | serror
  deriving DecidableEq, Repr, Inhabited, BEq

namespace ExceptionClass

/-- `0x00`: Unknown / Uncategorized reason (`Undefined()`). -/
def uncategorized : BitVec 6 := 0x00#6
/-- `0x07`: Access to SVE, Advanced SIMD, or floating-point trapped by `CPACR_EL1.FPEN`. -/
def simdFpTrap    : BitVec 6 := 0x07#6
/-- `0x0e`: Illegal Execution state. -/
def illegalState  : BitVec 6 := 0x0e#6
/-- `0x15`: `SVC` instruction execution in AArch64 state. -/
def svc64         : BitVec 6 := 0x15#6
/-- `0x16`: `HVC` instruction execution in AArch64 state. -/
def hvc64         : BitVec 6 := 0x16#6
/-- `0x17`: `SMC` instruction execution in AArch64 state. -/
def smc64         : BitVec 6 := 0x17#6
/-- `0x18`: Trapped `MSR`, `MRS`, or `System` instruction execution in AArch64 state. -/
def sysRegTrap    : BitVec 6 := 0x18#6
/-- `0x19`: Access to SVE functionality trapped by `CPACR_EL1.ZEN` (`SVEAccessTrap`). -/
def sveTrap       : BitVec 6 := 0x19#6
/-- `0x20`: Instruction Abort from a lower Exception level. -/
def iabortLowerEL : BitVec 6 := 0x20#6
/-- `0x21`: Instruction Abort taken without a change in Exception level. -/
def iabortSameEL  : BitVec 6 := 0x21#6
/-- `0x22`: PC alignment fault exception. -/
def pcAlignment   : BitVec 6 := 0x22#6
/-- `0x24`: Data Abort from a lower Exception level. -/
def dabortLowerEL : BitVec 6 := 0x24#6
/-- `0x25`: Data Abort taken without a change in Exception level. -/
def dabortSameEL  : BitVec 6 := 0x25#6
/-- `0x26`: SP alignment fault exception. -/
def spAlignment   : BitVec 6 := 0x26#6
/-- `0x2f`: `SError` interrupt. -/
def serror        : BitVec 6 := 0x2f#6
/-- `0x3c`: `BRK` instruction execution in AArch64 state. -/
def brk64         : BitVec 6 := 0x3c#6

end ExceptionClass

/-- Compute the 11-bit byte offset from `VBAR_ELx[63:11]:0^11` per ARM ASL `AArch64.TakeException`:
    - Origin group:
      - `0x000`: current EL with `SP_EL0` (`targetEL == fromEL && !fromSPSel`)
      - `0x200`: current EL with `SP_ELx` (`targetEL == fromEL && fromSPSel`)
      - `0x400`: lower EL using AArch64 (`fromEL < targetEL && !lowerAArch32`)
      - `0x600`: lower EL using AArch32 (`fromEL < targetEL && lowerAArch32`)
    - Kind offset: `+ 0x00` (`sync`), `+ 0x80` (`irq`), `+ 0x100` (`fiq`), `+ 0x180` (`serror`). -/
def exceptionVectorOffset (fromEL targetEL : ExceptionLevel) (fromSPSel : Bool)
    (kind : ExceptionVectorKind) (lowerAArch32 : Bool := false) : BitVec 64 :=
  let groupBase : BitVec 64 :=
    if fromEL.lt targetEL then
      if lowerAArch32 then 0x600#64 else 0x400#64
    else if fromSPSel then
      0x200#64
    else
      0x000#64
  let kindOff : BitVec 64 :=
    match kind with
    | .sync   => 0x000#64
    | .irq    => 0x080#64
    | .fiq    => 0x100#64
    | .serror => 0x180#64
  groupBase + kindOff

/-- Pack `PState` condition flags `N, Z, C, V` into bits `[31:28]` of a 64-bit register (`NZCV` / `SPSR_ELx`). -/
@[inline] def packNZCV64 (ps : PState) : BitVec 64 :=
  (if ps.n then 1#64 <<< 31 else 0#64) |||
  (if ps.z then 1#64 <<< 30 else 0#64) |||
  (if ps.c then 1#64 <<< 29 else 0#64) |||
  (if ps.v then 1#64 <<< 28 else 0#64)

/-- Pack current `PSTATE` into a 64-bit `SPSR_ELx` value (`GetPSRFromPSTATE` in ARM ASL):
    `NZCV` at `[31:28]`, `DIT` at `[24]`, `IL` at `[20]`, `DAIF` at `[9:6]`, `nRW = 0` at `[4]`,
    `EL` at `[3:2]`, and `SP` at `[0]` (`0` at `EL0`). -/
def packSPSR (cpu : SystemCpuState) : BitVec 64 :=
  let nzcv := packNZCV64 cpu.pstate
  let ditBit : BitVec 64 := if cpu.dit then 1#64 <<< 24 else 0#64
  let ilBit : BitVec 64 := if cpu.il then 1#64 <<< 20 else 0#64
  let daifBits := cpu.daif.toReg64
  let modeBits : BitVec 64 := (ExceptionMode.encodeM5 cpu.el cpu.spsel).zeroExtend 64
  nzcv ||| ditBit ||| ilBit ||| daifBits ||| modeBits

/-- Pack `(ec, il, iss)` into a 64-bit `ESR_ELx` value (`AArch64.ReportException` in ARM ASL:
    `ec` at `[31:26]`, `il` at `[25]`, `iss` at `[24:0]`). -/
@[inline] def packESR (ec : BitVec 6) (iss : BitVec 25 := 0#25) (il : Bool := true) : BitVec 64 :=
  let ecBits : BitVec 64 := (ec.zeroExtend 64) <<< 26
  let ilBit  : BitVec 64 := if il then 1#64 <<< 25 else 0#64
  let issBits : BitVec 64 := iss.zeroExtend 64
  ecBits ||| ilBit ||| issBits

/-- Encode the 5-bit register field (`0..31`) of `Reg` for trap syndrome reporting. -/
@[inline] def regIndexBits (r : Reg) : BitVec 5 :=
  match r with
  | .gpr idx => idx
  | .sp | .xzr => 31#5

/-- Construct the 25-bit `ISS` syndrome for `EC = 0x18` (`AArch64.SystemAccessTrapSyndrome` in ASL:
    `Op0[21:20]`, `Op2[19:17]`, `Op1[16:14]`, `CRn[13:10]`, `Rt[9:5]`, `CRm[4:1]`, `Direction[0]`). -/
@[inline] def sysAccessTrapIss (op0 : BitVec 2) (op1 : BitVec 3) (crn crm : BitVec 4)
    (op2 : BitVec 3) (rt : Reg) (isRead : Bool) : BitVec 25 :=
  let dir : BitVec 1 := if isRead then 1#1 else 0#1
  0#3 ++ op0 ++ op2 ++ op1 ++ crn ++ regIndexBits rt ++ crm ++ dir

/-- Architectural ARMv8-A exception entry to `EL1` (`AArch64_TakeException` in ARM ASL):
    - Computes `offset := exceptionVectorOffset cpu.el .EL1 (cpu.el != .EL0 && cpu.spsel) kind`.
    - Saves `preferredReturn` into `ELR_EL1` and `packSPSR cpu` into `SPSR_EL1`.
    - For non-IRQ/FIQ exceptions, records `packESR ec iss` in `ESR_EL1` and optional `far?` in
      `FAR_EL1`.
    - Sets `DAIF := 0b1111`, `SPSel := true`, `EL := .EL1`, `IL := false` (`PSTATE.IL = '0'`),
      and branches to `(VBAR_EL1 & ~0x7ff) + offset`. Also clears `exclLocal` (an architecturally
      permitted implementation clear of the local exclusive monitor; `ClearExclusiveLocal` is
      mandated on `AArch64_ExceptionReturn`).
    - `HCR_EL2.TGE` routing is not modeled; fails closed if `cpu.el` is above `EL1`
      (`UInt(target_el) < UInt(PSTATE.EL)`). -/
def takeException (cpu : SystemCpuState) (kind : ExceptionVectorKind)
    (preferredReturn : BitVec 64) (ec : BitVec 6 := 0#6) (iss : BitVec 25 := 0#25)
    (far? : Option (BitVec 64) := none) : SystemCpuState :=
  if ExceptionLevel.lt .EL1 cpu.el then
    cpu.setStatus (.Exception "exception taken from EL2/EL3 without EL2/EL3 vector base")
  else
    let fromSPSel := cpu.el != .EL0 && cpu.spsel
    let offset := exceptionVectorOffset cpu.el .EL1 fromSPSel kind
    let spsr := packSPSR cpu
    let vbarBase := cpu.vbarEl1 &&& ~~~0x7ff#64
    let reportSyndrome := kind != .irq && kind != .fiq
    { cpu with
      pc        := vbarBase + offset
      el        := .EL1
      spsel     := true
      daif      := DaifFlags.allMasked
      il        := false
      exclLocal := false
      elrEl1    := preferredReturn
      spsrEl1   := spsr
      esrEl1    := if reportSyndrome then packESR ec iss else cpu.esrEl1
      farEl1    := match far? with
                   | some far => if reportSyndrome then far else cpu.farEl1
                   | none => cpu.farEl1 }

/-- Enter an asynchronous `IRQ` exception to `EL1h` (`preferredReturn = cpu.pc`, `offset + 0x80`). -/
@[inline] def takeIrqException (cpu : SystemCpuState) : SystemCpuState :=
  takeException cpu .irq cpu.pc

/-- Enter a synchronous Illegal Execution State exception (`AArch64_CheckIllegalState`,
    `EC = 0x0e`, `ISS = 0`, `preferredReturn = cpu.pc`). -/
@[inline] def takeIllegalStateException (cpu : SystemCpuState) : SystemCpuState :=
  takeException cpu .sync cpu.pc ExceptionClass.illegalState 0#25 none

/-- Enter a synchronous Undefined Instruction exception (`EC = 0x00`, `preferredReturn = cpu.pc`). -/
@[inline] def takeUndefException (cpu : SystemCpuState) : SystemCpuState :=
  takeException cpu .sync cpu.pc ExceptionClass.uncategorized 0#25 none

/-- Enter a synchronous PC alignment fault exception (`EC = 0x22`, `FAR_EL1 = cpu.pc`). -/
@[inline] def takePcAlignException (cpu : SystemCpuState) : SystemCpuState :=
  takeException cpu .sync cpu.pc ExceptionClass.pcAlignment 0#25 (some cpu.pc)

/-- Enter a synchronous SP alignment fault exception (`EC = 0x26`). -/
@[inline] def takeSpAlignException (cpu : SystemCpuState) : SystemCpuState :=
  takeException cpu .sync cpu.pc ExceptionClass.spAlignment 0#25 none

/-- Enter a synchronous Instruction Abort (`EC = 0x20` from `EL0`, `0x21` from `EL1`, `FAR_EL1 = far`). -/
@[inline] def takeIAbortException (cpu : SystemCpuState) (iss : BitVec 25) (far : BitVec 64) :
    SystemCpuState :=
  let ec := if cpu.el == .EL0 then ExceptionClass.iabortLowerEL else ExceptionClass.iabortSameEL
  takeException cpu .sync cpu.pc ec iss (some far)

/-- Enter a synchronous Data Abort (`EC = 0x24` from `EL0`, `0x25` from `EL1`, `FAR_EL1 = far`). -/
@[inline] def takeDAbortException (cpu : SystemCpuState) (iss : BitVec 25) (far : BitVec 64) :
    SystemCpuState :=
  let ec := if cpu.el == .EL0 then ExceptionClass.dabortLowerEL else ExceptionClass.dabortSameEL
  takeException cpu .sync cpu.pc ec iss (some far)

/-- Enter a synchronous `CPACR_EL1.ZEN` SVE access trap (`SVEAccessTrap`, `EC = 0x19`, `ISS = 0`,
    `preferredReturn = cpu.pc`). -/
@[inline] def takeSveTrap (cpu : SystemCpuState) : SystemCpuState :=
  takeException cpu .sync cpu.pc ExceptionClass.sveTrap 0#25 none

/-- Enter a synchronous `CPACR_EL1.FPEN` trap (`EC = 0x07`, `CV:COND = 0b11110` at `ISS[24:20]`). -/
@[inline] def takeSimdFpTrap (cpu : SystemCpuState) : SystemCpuState :=
  takeException cpu .sync cpu.pc ExceptionClass.simdFpTrap 0x1e00000#25 none

/-- Enter a synchronous system-register / `SYS` access trap (`EC = 0x18`). -/
@[inline] def takeSysRegTrap (cpu : SystemCpuState) (reg : SysRegId) (rt : Reg) (isRead : Bool) :
    SystemCpuState :=
  let iss := sysAccessTrapIss reg.op0 reg.op1 reg.crn reg.crm reg.op2 rt isRead
  takeException cpu .sync cpu.pc ExceptionClass.sysRegTrap iss none

/-- Check whether `SPSR_ELx` encodes an illegal exception return from `sourceEL` per ARM ASL
    `IllegalExceptionReturn`: rejects AArch32 (`M[4] = 1`), reserved `M[1] = 1`, `EL0h` (`M[3:0] = 0001`),
    and privilege elevation (`targetEL > sourceEL`). -/
@[inline] def illegalExceptionReturn (sourceEL : ExceptionLevel) (spsr : BitVec 64) :
    Option (ExceptionLevel × Bool) :=
  match ExceptionMode.decodeM5 (spsr.truncate 5) with
  | none => none
  | some (targetEL, targetSP) =>
    if sourceEL.lt targetEL then none else some (targetEL, targetSP)

/-- Architectural `ERET` (`AArch64_ExceptionReturn` & `SetPSTATEFromPSR` in ARM ASL):
    - At `EL0`: `ERET` is `UNDEFINED` (`takeUndefException`, `EC = 0x00`).
    - At `EL1` / `EL2`: selects `(ELR_EL1, SPSR_EL1)` or `(ELR_EL2, SPSR_EL2)`:
      - If `SPSR` encodes an illegal return state (`illegalExceptionReturn = none`; `HCR_EL2.TGE`
        not modeled), sets `PSTATE.IL := true`, keeps current `EL` and `SPSel`, reinstates
        `NZCV`/`DAIF`/`DIT`, clears `exclLocal`, and branches to `ELR_ELx` (trapping via
        `AArch64_CheckIllegalState` with `EC = 0x0e` on the next step).
      - On a legal return, sets `PSTATE.IL := spsr[20]`, restores `PC`, `EL`, `SPSel`, `NZCV`,
        `DAIF`, and `DIT`, and clears `exclLocal`.
    - At `EL3`: fails closed (`.Exception "ERET at EL3 without ELR_EL3/SPSR_EL3"`). -/
def execEret (cpu : SystemCpuState) : SystemCpuState :=
  match cpu.el with
  | .EL0 =>
    takeUndefException cpu
  | .EL1 =>
    let targetPC := cpu.elrEl1
    let spsr := cpu.spsrEl1
    match illegalExceptionReturn .EL1 spsr with
    | none =>
      { cpu with
        pc        := targetPC
        il        := true
        pstate    := PState.ofBits4 (spsr.extractLsb' 28 4)
        daif      := DaifFlags.ofReg64 spsr
        dit       := spsr.getLsbD 24
        exclLocal := false }
    | some (targetEL, targetSP) =>
      { cpu with
        pc        := targetPC
        el        := targetEL
        spsel     := if targetEL == .EL0 then false else targetSP
        il        := spsr.getLsbD 20
        pstate    := PState.ofBits4 (spsr.extractLsb' 28 4)
        daif      := DaifFlags.ofReg64 spsr
        dit       := spsr.getLsbD 24
        exclLocal := false }
  | .EL2 =>
    let targetPC := cpu.elrEl2
    let spsr := cpu.spsrEl2
    match illegalExceptionReturn .EL2 spsr with
    | none =>
      { cpu with
        pc        := targetPC
        il        := true
        pstate    := PState.ofBits4 (spsr.extractLsb' 28 4)
        daif      := DaifFlags.ofReg64 spsr
        dit       := spsr.getLsbD 24
        exclLocal := false }
    | some (targetEL, targetSP) =>
      { cpu with
        pc        := targetPC
        el        := targetEL
        spsel     := if targetEL == .EL0 then false else targetSP
        il        := spsr.getLsbD 20
        pstate    := PState.ofBits4 (spsr.extractLsb' 28 4)
        daif      := DaifFlags.ofReg64 spsr
        dit       := spsr.getLsbD 24
        exclLocal := false }
  | .EL3 =>
    cpu.setStatus (.Exception "ERET at EL3 without ELR_EL3/SPSR_EL3")

/-! ## `CPACR_EL1.{FPEN, ZEN}`, System Register Access, and Bus-Routed Memory Execution -/

/-- Check `CPACR_EL1.FPEN` (`bits[21:20]`) per ARM ASL `AArch64.CheckFPEnabled()`:
    - At `EL0` / `EL1`: `x0` traps both `EL0` and `EL1`; `01` traps `EL0` and permits `EL1`;
      `11` permits both `EL0` and `EL1`.
    - At `EL2` / `EL3`: `CPACR_EL1` does not trap. -/
@[inline] def fpEnabledAt (cpu : SystemCpuState) : Bool :=
  match cpu.el with
  | .EL2 | .EL3 => true
  | .EL1 =>
    let fpen := cpu.cpacrEl1.extractLsb' 20 2
    fpen.getLsbD 0
  | .EL0 =>
    let fpen := cpu.cpacrEl1.extractLsb' 20 2
    fpen == 0b11#2

/-- Check `CPACR_EL1.ZEN` (`bits[17:16]`) per ARM ASL `CheckSVEEnabled()` (evaluated before the
    `FPEN` check for SVE instructions):
    - At `EL0` / `EL1`: `x0` traps both `EL0` and `EL1`; `01` traps `EL0` and permits `EL1`;
      `11` permits both `EL0` and `EL1`.
    - At `EL2` / `EL3`: `CPACR_EL1` does not trap. -/
@[inline] def sveEnabledAt (cpu : SystemCpuState) : Bool :=
  match cpu.el with
  | .EL2 | .EL3 => true
  | .EL1 =>
    let zen := cpu.cpacrEl1.extractLsb' 16 2
    zen.getLsbD 0
  | .EL0 =>
    let zen := cpu.cpacrEl1.extractLsb' 16 2
    zen == 0b11#2

/-- Sign- or zero-extend a loaded 64-bit bus word from `MemWidth` (`B8`, `H16`, `W32`, `X64`). -/
@[inline] def extendLoadedWord (sz : MemWidth) (signed : Bool) (raw : BitVec 64) : BitVec 64 :=
  match sz with
  | .B8 =>
    let b := raw.truncate 8
    if signed then b.signExtend 64 else b.zeroExtend 64
  | .H16 =>
    let h := raw.truncate 16
    if signed then h.signExtend 64 else h.zeroExtend 64
  | .W32 =>
    let w := raw.truncate 32
    if signed then w.signExtend 64 else w.zeroExtend 64
  | .X64 => raw

/-- Load a `SimdMemSize` (`B8`, `H16`, `S32`, `D64`, or two-word little-endian `Q128`) through `bus.load`. -/
def busLoadSimd {Hw : Type} (bus : SystemBus Hw) (ea : BitVec 64) (sz : SimdMemSize)
    (el : ExceptionLevel) (hw : Hw) : BusResult (BitVec 128 × Hw) :=
  match sz with
  | .B8 =>
    match bus.load ea .B8 el hw with
    | .ok (v, hw1) => .ok (((v.truncate 8).zeroExtend 128), hw1)
    | .fault f => .fault f
  | .H16 =>
    match bus.load ea .H16 el hw with
    | .ok (v, hw1) => .ok (((v.truncate 16).zeroExtend 128), hw1)
    | .fault f => .fault f
  | .S32 =>
    match bus.load ea .W32 el hw with
    | .ok (v, hw1) => .ok (((v.truncate 32).zeroExtend 128), hw1)
    | .fault f => .fault f
  | .D64 =>
    match bus.load ea .X64 el hw with
    | .ok (v, hw1) => .ok ((v.zeroExtend 128), hw1)
    | .fault f => .fault f
  | .Q128 =>
    match bus.load ea .X64 el hw with
    | .fault f => .fault f
    | .ok (lo, hw1) =>
      match bus.load (ea + 8#64) .X64 el hw1 with
      | .fault f => .fault f
      | .ok (hi, hw2) => .ok (hi ++ lo, hw2)

/-- Store a `SimdMemSize` (`B8`, `H16`, `S32`, `D64`, or two-word little-endian `Q128`) through `bus.store`. -/
def busStoreSimd {Hw : Type} (bus : SystemBus Hw) (ea : BitVec 64) (sz : SimdMemSize)
    (val : BitVec 128) (el : ExceptionLevel) (hw : Hw) : BusResult Hw :=
  match sz with
  | .B8  => bus.store ea .B8 (val.truncate 64) el hw
  | .H16 => bus.store ea .H16 (val.truncate 64) el hw
  | .S32 => bus.store ea .W32 (val.truncate 64) el hw
  | .D64 => bus.store ea .X64 (val.truncate 64) el hw
  | .Q128 =>
    match bus.store ea .X64 (val.extractLsb' 0 64) el hw with
    | .fault f => .fault f
    | .ok hw1 => bus.store (ea + 8#64) .X64 (val.extractLsb' 64 64) el hw1

/-- Load `n` consecutive SIMD registers (`Vt, Vt+1, ...`) of size `sz` starting at `ea`. -/
def busSimdLoadRegs {Hw : Type} (bus : SystemBus Hw) (sz : SimdMemSize) (n : Nat)
    (vt : BitVec 5) (ea : BitVec 64) (el : ExceptionLevel) (cpu : SystemCpuState) (hw : Hw) :
    BusResult (SystemCpuState × Hw) :=
  match n with
  | 0 => .ok (cpu, hw)
  | k + 1 =>
    match busLoadSimd bus ea sz el hw with
    | .fault f => .fault f
    | .ok (v, hw1) =>
      let cpu1 := cpu.writeVReg128 vt v
      busSimdLoadRegs bus sz k (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes) el cpu1 hw1

/-- Store `n` consecutive SIMD chunks `getVal (vt + i)` of size `sz` starting at `ea`. -/
def busSimdStoreRegs {Hw : Type} (bus : SystemBus Hw) (sz : SimdMemSize)
    (getVal : BitVec 5 → BitVec 128) (n : Nat) (vt : BitVec 5) (ea : BitVec 64)
    (el : ExceptionLevel) (hw : Hw) : BusResult Hw :=
  match n with
  | 0 => .ok hw
  | k + 1 =>
    match busStoreSimd bus ea sz (getVal vt) el hw with
    | .fault f => .fault f
    | .ok hw1 =>
      busSimdStoreRegs bus sz getVal k (vt + 1#5) (ea + BitVec.ofNat 64 sz.bytes) el hw1

/-- Read a core-banked system register if owned by `SystemCpuState`, or `none` to delegate to `bus.readSysReg`. -/
def readCoreSysReg? (cpu : SystemCpuState) (reg : SysRegId) : Option (BitVec 64) :=
  if reg == SysRegId.CPACR_EL1 then some cpu.cpacrEl1
  else if reg == SysRegId.VBAR_EL1 then some cpu.vbarEl1
  else if reg == SysRegId.ESR_EL1 then some cpu.esrEl1
  else if reg == SysRegId.FAR_EL1 then some cpu.farEl1
  else if reg == SysRegId.ELR_EL1 then some cpu.elrEl1
  else if reg == SysRegId.SPSR_EL1 then some cpu.spsrEl1
  else if reg == SysRegId.SP_EL0 then some cpu.spEl0
  else if reg == SysRegId.SP_EL1 then some cpu.spEl1
  else if reg == SysRegId.TPIDR_EL0 then some cpu.tpidrEl0
  else if reg == SysRegId.TPIDR_EL1 then some cpu.tpidrEl1
  else if reg == SysRegId.CurrentEL then some ((cpu.el.toBits.zeroExtend 64) <<< 2)
  else if reg == SysRegId.DAIF then some cpu.daif.toReg64
  else if reg == SysRegId.NZCV then some (packNZCV64 cpu.pstate)
  else if reg == SysRegId.FPCR then some (cpu.fpcr.zeroExtend 64)
  else if reg == SysRegId.FPSR then some (cpu.fpsr.zeroExtend 64)
  else if reg == SysRegId.SPSel then some (if cpu.spsel then 1#64 else 0#64)
  else if reg == SysRegId.DIT then some (if cpu.dit then 1#64 <<< 24 else 0#64)
  else if reg == SysRegId.HCR_EL2 then some cpu.hcrEl2
  else if reg == SysRegId.ELR_EL2 then some cpu.elrEl2
  else if reg == SysRegId.SPSR_EL2 then some cpu.spsrEl2
  else none

/-- Write a core-banked system register if owned by `SystemCpuState`, or `none` to delegate to `bus.writeSysReg`. -/
def writeCoreSysReg? (cpu : SystemCpuState) (reg : SysRegId) (val : BitVec 64) :
    Option SystemCpuState :=
  if reg == SysRegId.CPACR_EL1 then some { cpu with cpacrEl1 := val }
  else if reg == SysRegId.VBAR_EL1 then some { cpu with vbarEl1 := val }
  else if reg == SysRegId.ESR_EL1 then some { cpu with esrEl1 := val }
  else if reg == SysRegId.FAR_EL1 then some { cpu with farEl1 := val }
  else if reg == SysRegId.ELR_EL1 then some { cpu with elrEl1 := val }
  else if reg == SysRegId.SPSR_EL1 then some { cpu with spsrEl1 := val }
  else if reg == SysRegId.SP_EL0 then some { cpu with spEl0 := val }
  else if reg == SysRegId.SP_EL1 then some { cpu with spEl1 := val }
  else if reg == SysRegId.TPIDR_EL0 then some { cpu with tpidrEl0 := val }
  else if reg == SysRegId.TPIDR_EL1 then some { cpu with tpidrEl1 := val }
  else if reg == SysRegId.DAIF then some { cpu with daif := DaifFlags.ofReg64 val }
  else if reg == SysRegId.NZCV then some { cpu with pstate := PState.ofBits4 (val.extractLsb' 28 4) }
  else if reg == SysRegId.FPCR then some { cpu with fpcr := val.truncate 32 }
  else if reg == SysRegId.FPSR then some { cpu with fpsr := val.truncate 32 &&& fpsrMask }
  else if reg == SysRegId.SPSel then some { cpu with spsel := val.getLsbD 0 }
  else if reg == SysRegId.DIT then some { cpu with dit := val.getLsbD 24 }
  else if reg == SysRegId.HCR_EL2 then some { cpu with hcrEl2 := val }
  else if reg == SysRegId.ELR_EL2 then some { cpu with elrEl2 := val }
  else if reg == SysRegId.SPSR_EL2 then some { cpu with spsrEl2 := val }
  else none

/-- True when a `SimdScalarInstr` evaluates an IEEE-754 floating-point operation under `FPCR == 0`. -/
def isSimdScalarFpRoundingOp : SimdScalarInstr → Bool
  | .shiftImm _ _ _ opcode _ _ => opcode == 0b11100#5 || opcode == 0b11111#5
  | .threeSame u _ _ opcode _ _ =>
    if u then opcode == 0b11100#5 || opcode == 0b11101#5
    else opcode == 0b11011#5 || opcode == 0b11100#5 || opcode == 0b11111#5
  | .threeDiff .. => false
  | .twoRegMisc u _ opcode _ _ =>
    (u && opcode == 0b10110#5) ||
    opcode == 0b11010#5 || opcode == 0b11011#5 || opcode == 0b11100#5 || opcode == 0b11101#5 ||
    opcode == 0b01100#5 || opcode == 0b01101#5 ||
    (!u && (opcode == 0b01110#5 || opcode == 0b11111#5))
  | .pairwise .. => true

/-- True when a `SveInstr` evaluates an IEEE-754 floating-point operation under `FPCR == 0`. -/
def isSveFpRoundingOp : SveInstr → Bool
  | .fpBinUnpred .. | .fpBinPred .. | .fpBinImmPred ..
  | .fpMlaPred .. | .fpMlaIdx .. | .fpCmpVec .. | .fpCmpZero .. | .fpReduce .. => true
  | .fpUnaryPred _ op .. => op != .fabs && op != .fneg
  | _ => false

/-- True when `inst : Arm64.Instr` is an IEEE-754 floating-point operation requiring `FPCR == 0`. -/
def isFpRoundingInstr : Arm64.Instr → Bool
  | .fmovGprVec _ _ _ opcode _ _ => opcode != 0b110#3 && opcode != 0b111#3
  | .fpDataProc1 _ opcode _ _ => opcode != 0b000000#6 && opcode != 0b000001#6 && opcode != 0b000010#6
  | .fpDataProc2 .. | .fpCompare .. | .fpCondCompare .. | .fpDataProc3 .. | .fpFixedConv ..
  | .simdIntToFpScalar .. | .simdFpToIntScalar .. | .simdFabdScalar ..
  | .simdFmulElem2s .. | .simdFaddpScalar .. => true
  | .simdElem (.fp ..) => true
  | .simdScalar op => isSimdScalarFpRoundingOp op
  | .sve op => isSveFpRoundingOp op
  | _ => false

/-- Check `CheckSPAlignment()` when register `r` is `SP`. -/
@[inline] def sysCheckRegSPAligned (cpu : SystemCpuState) (r : Reg) : Bool :=
  match r with
  | .sp => cpu.spAligned
  | _   => true

/-- Check `CheckSPAlignment()` on the base register of `addr : AddrMode`. -/
@[inline] def sysCheckAddrSPAligned (cpu : SystemCpuState) (addr : AddrMode) : Bool :=
  sysCheckRegSPAligned cpu addr.baseReg

/-- Compute `(effectiveAddress, optionalWriteback)` on `SystemCpuState`. -/
@[inline] def sysEvalAddrMode (cpu : SystemCpuState) (addr : AddrMode) :
    BitVec 64 × Option (Reg × BitVec 64) :=
  evalAddrMode cpu.toPureCpuState addr

/-- Execute a single-register GP load through `bus.load`. -/
def execSysLdr {Hw : Type} (bus : SystemBus Hw) (w : RegWidth) (sz : MemWidth) (signed : Bool)
    (rt : Reg) (addr : AddrMode) (cpu : SystemCpuState) (hw : Hw) : SystemCpuState × Hw :=
  match sysCheckAddrSPAligned cpu addr with
  | false => (takeSpAlignException cpu, hw)
  | true =>
    let (ea, wb) := sysEvalAddrMode cpu addr
    match bus.load ea sz cpu.el hw with
    | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
    | .ok (raw, hw1) =>
      let val := extendLoadedWord sz signed raw
      let cpu1 := match wb with | some (base, newBase) => cpu.writeReg64 base newBase | none => cpu
      ((cpu1.writeReg w rt val).advancePC, hw1)

/-- Execute a single-register GP store through `bus.store`. -/
def execSysStr {Hw : Type} (bus : SystemBus Hw) (sz : MemWidth) (rt : Reg) (addr : AddrMode)
    (cpu : SystemCpuState) (hw : Hw) : SystemCpuState × Hw :=
  match sysCheckAddrSPAligned cpu addr with
  | false => (takeSpAlignException cpu, hw)
  | true =>
    let (ea, wb) := sysEvalAddrMode cpu addr
    let val := cpu.readReg64 rt
    match bus.store ea sz val cpu.el hw with
    | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
    | .ok hw1 =>
      let cpu1 := match wb with | some (base, newBase) => cpu.writeReg64 base newBase | none => cpu
      (cpu1.advancePC, hw1)

/-- Execute a GP register-pair load (`LDP` / `LDPSW` / `LDNP`) through `bus.load`. -/
def execSysLdp {Hw : Type} (bus : SystemBus Hw) (w : RegWidth) (signed : Bool)
    (rt1 rt2 : Reg) (addr : AddrMode) (cpu : SystemCpuState) (hw : Hw) : SystemCpuState × Hw :=
  if !sysCheckAddrSPAligned cpu addr then
    (takeSpAlignException cpu, hw)
  else
    let (ea, wb) := sysEvalAddrMode cpu addr
    let stepBytes : BitVec 64 := if signed then 4#64 else match w with | .W32 => 4#64 | .W64 => 8#64
    let sz : MemWidth := if signed then .W32 else match w with | .W32 => .W32 | .W64 => .X64
    match bus.load ea sz cpu.el hw with
    | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
    | .ok (raw1, hw1) =>
      match bus.load (ea + stepBytes) sz cpu.el hw1 with
      | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
      | .ok (raw2, hw2) =>
        let v1 := extendLoadedWord sz signed raw1
        let v2 := extendLoadedWord sz signed raw2
        let outW : RegWidth := if signed then .W64 else w
        let cpu1 := match wb with | some (base, newBase) => cpu.writeReg64 base newBase | none => cpu
        (((cpu1.writeReg outW rt1 v1).writeReg outW rt2 v2).advancePC, hw2)

/-- Execute a GP register-pair store (`STP` / `STNP`) through `bus.store`. -/
def execSysStp {Hw : Type} (bus : SystemBus Hw) (w : RegWidth) (rt1 rt2 : Reg) (addr : AddrMode)
    (cpu : SystemCpuState) (hw : Hw) : SystemCpuState × Hw :=
  if !sysCheckAddrSPAligned cpu addr then
    (takeSpAlignException cpu, hw)
  else
    let (ea, wb) := sysEvalAddrMode cpu addr
    let stepBytes : BitVec 64 := match w with | .W32 => 4#64 | .W64 => 8#64
    let sz : MemWidth := match w with | .W32 => .W32 | .W64 => .X64
    let v1 := cpu.readReg64 rt1
    let v2 := cpu.readReg64 rt2
    match bus.store ea sz v1 cpu.el hw with
    | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
    | .ok hw1 =>
      match bus.store (ea + stepBytes) sz v2 cpu.el hw1 with
      | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
      | .ok hw2 =>
        let cpu1 := match wb with | some (base, newBase) => cpu.writeReg64 base newBase | none => cpu
        (cpu1.advancePC, hw2)

/-- True when `op : SveInstr` is a Group B SVE memory load/store instruction.
    Exhaustive over `SveInstr` (no wildcard) so future SVE load/store constructors fail to compile
    unless explicitly classified rather than silently bypassing `SystemBus`. -/
def isSveMemInstr : SveInstr → Bool
  | .ldrZ .. | .strZ .. | .ldrP .. | .strP ..
  | .ld1Imm .. | .ld1Reg .. | .st1Imm .. | .st1Reg ..
  | .ld1r .. | .ld1rqImm .. | .ld1rqReg ..
  | .ldNImm .. | .ldNReg .. | .stNImm .. | .stNReg ..
  | .ld1GatherScalarVec .. | .ld1GatherVecImm ..
  | .st1ScatterScalarVec .. | .st1ScatterVecImm .. => true
  -- Pure non-memory SVE/SVE2 instructions (Groups A, C–F, and prefetch `.prf`)
  | .rdvl .. | .addvl .. | .addpl .. | .cntElem .. | .incDecScalar .. | .incDecVec ..
  | .cntp .. | .incDecPScalar .. | .incDecPVec .. | .ptrue .. | .pfalse .. | .ptest ..
  | .whileCmp .. | .cterm .. | .predLogic .. | .predSel .. | .predUnpk .. | .predRev ..
  | .predPermute .. | .pfirst .. | .pnext .. | .predBrk .. | .predBrkp .. | .predBrkn ..
  | .setffr | .wrffr .. | .rdffr .. | .prf ..
  | .intBinUnpred .. | .intBinImm .. | .bitBinUnpred .. | .bitBinImm .. | .intBinPred ..
  | .intUnaryPred .. | .intMlaPred .. | .intDotVec .. | .intDotIdx ..
  | .shiftImmPred .. | .shiftImmUnpred .. | .shiftVecPred .. | .shiftWide .. | .sraImm ..
  | .intCmpVec .. | .intCmpImm .. | .intCmpWide .. | .dupImm .. | .dupm .. | .dupGpr ..
  | .dupElem .. | .index .. | .cpyImm .. | .cpyGpr .. | .cpySimd .. | .movprfxUnpred ..
  | .movprfxPred .. | .selVec .. | .permuteVec .. | .extDes .. | .extCon ..
  | .tbl1 .. | .tbl2 .. | .tbx .. | .splice .. | .revVec .. | .unpkVec .. | .compact ..
  | .insrGpr .. | .insrSimd .. | .lastGpr .. | .lastSimd .. | .clastVec .. | .clastGpr ..
  | .clastSimd .. | .intReduce .. | .adr ..
  | .sve2WideBin .. | .sve2WideMla .. | .sve2Adalp .. | .sve2MulUnpred .. | .sve2Indexed ..
  | .sve2ShiftNarrow .. | .sve2AddSubNarrow .. | .sve2ExtractNarrow .. | .sve2BitTernary ..
  | .sve2Xar ..
  | .fpBinUnpred .. | .fpBinPred .. | .fpBinImmPred .. | .fpUnaryPred .. | .fpMlaPred ..
  | .fpMlaIdx .. | .fpCmpVec .. | .fpCmpZero .. | .fpDupImm .. | .fpCpyImm ..
  | .fpReduce .. => false

/-- Execute a `SYS` maintenance operation (`TLBI`, `IC`, `DC`, `AT`, including `DC ZVA`) through
    `bus.sysMaint`, checking `sysMaintMinEL` and mapping `.trapSys18`, `.undef`, and `.dabort`. -/
def execSysMaint {Hw : Type} (bus : SystemBus Hw) (kind : SysMaintKind)
    (op1 : BitVec 3) (crn crm : BitVec 4) (op2 : BitVec 3) (rt : Reg)
    (cpu : SystemCpuState) (hw : Hw) : SystemCpuState × Hw :=
  if cpu.el.lt (sysMaintMinEL op1) then
    (takeUndefException cpu, hw)
  else
    let op : SysMaintOp :=
      { kind := kind, op1 := op1, crn := crn, crm := crm, op2 := op2, arg := cpu.readReg64 rt }
    match bus.sysMaint op cpu.el hw with
    | .ok hw1 => (cpu.advancePC, hw1)
    | .trapSys18 =>
      let iss := sysAccessTrapIss 0b01#2 op1 crn crm op2 rt false
      (takeException cpu .sync cpu.pc ExceptionClass.sysRegTrap iss none, hw)
    | .undef =>
      (takeUndefException cpu, hw)
    | .dabort (iss, far) =>
      (takeDAbortException cpu iss far, hw)

/-- Execute a delegated `Arm64.Instr` on `(cpu, hw)` after `CPACR_EL1.ZEN` (SVE) and
    `CPACR_EL1.FPEN` have been verified,
    routing all memory accesses through `bus.load` / `bus.store` and pure operations through
    `Arm64.execInstPure`. -/
def execBaseInst {Hw : Type} (bus : SystemBus Hw) (inst : Arm64.Instr)
    (cpu : SystemCpuState) (hw : Hw) : SystemCpuState × Hw :=
  if isFpRoundingInstr inst && cpu.fpcr != 0#32 then
    (cpu.setStatus (.Exception "unsupported non-zero FPCR"), hw)
  else
    match inst with
    -- GP single & pair loads/stores
    | .ldr w sz signed rt addr => execSysLdr bus w sz signed rt addr cpu hw
    | .ldrLit w signed rt offset =>
      let sz : MemWidth := if signed then .W32 else match w with | .W32 => .W32 | .W64 => .X64
      let ea := cpu.pc + offset
      match bus.load ea sz cpu.el hw with
      | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
      | .ok (raw, hw1) =>
        let outW : RegWidth := if signed then .W64 else w
        ((cpu.writeReg outW rt (extendLoadedWord sz signed raw)).advancePC, hw1)
    | .str sz rt addr => execSysStr bus sz rt addr cpu hw
    | .ldp w signed rt1 rt2 addr => execSysLdp bus w signed rt1 rt2 addr cpu hw
    | .stp w rt1 rt2 addr => execSysStp bus w rt1 rt2 addr cpu hw
    | .ldnp sz rn rt rt2 offset =>
      execSysLdp bus (match sz with | .X64 => .W64 | _ => .W32) false rt rt2 (.Offset rn offset) cpu hw
    | .stnp sz rn rt rt2 offset =>
      execSysStp bus (match sz with | .X64 => .W64 | _ => .W32) rt rt2 (.Offset rn offset) cpu hw

    -- Ordered, exclusive, and LSE atomic loads/stores (`DFSC = 0x21` on natural-alignment fault)
    | .ldarStlr sz isLoad rn rt =>
      if !sysCheckRegSPAligned cpu rn then
        (takeSpAlignException cpu, hw)
      else
        let ea := cpu.readReg64 rn
        if !sz.isAligned ea then
          (takeDAbortException cpu (if isLoad then 0x21#25 else 0x61#25) ea, hw)
        else if isLoad then
          match bus.load ea sz cpu.el hw with
          | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
          | .ok (val, hw1) =>
            let w : Width := match sz with | .X64 => .W64 | _ => .W32
            ((cpu.writeReg w rt val).advancePC, hw1)
        else
          match bus.store ea sz (cpu.readReg64 rt) cpu.el hw with
          | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
          | .ok hw1 => (cpu.advancePC, hw1)

    | .ldxr sz _acq rn rt =>
      if !sysCheckRegSPAligned cpu rn then
        (takeSpAlignException cpu, hw)
      else
        let ea := cpu.readReg64 rn
        if !sz.isAligned ea then
          (takeDAbortException cpu 0x21#25 ea, hw)
        else
          match bus.load ea sz cpu.el hw with
          | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
          | .ok (val, hw1) =>
            let w : Width := match sz with | .X64 => .W64 | _ => .W32
            (({ (cpu.writeReg w rt val) with exclLocal := true }).advancePC, hw1)

    | .stxr sz _rel rs rn rt =>
      if !sysCheckRegSPAligned cpu rn then
        (takeSpAlignException cpu, hw)
      else
        let ea := cpu.readReg64 rn
        if !sz.isAligned ea then
          (takeDAbortException cpu 0x61#25 ea, hw)
        else if !cpu.exclLocal then
          ((cpu.writeReg .W32 rs 1#64).advancePC, hw)
        else
          let cpuCleared := { cpu with exclLocal := false }
          if cpuCleared.exclWillFail then
            (((cpuCleared.stepExclOracle).writeReg .W32 rs 1#64).advancePC, hw)
          else
            match bus.store ea sz (cpuCleared.readReg64 rt) cpuCleared.el hw with
            | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
            | .ok hw1 =>
              (((cpuCleared.stepExclOracle).writeReg .W32 rs 0#64).advancePC, hw1)

    | .ldxp sz _acq rn rt rt2 =>
      if !sysCheckRegSPAligned cpu rn then
        (takeSpAlignException cpu, hw)
      else
        let ea := cpu.readReg64 rn
        let step : BitVec 64 := BitVec.ofNat 64 sz.bytes
        if (ea &&& (step + step - 1#64)) != 0#64 then
          (takeDAbortException cpu 0x21#25 ea, hw)
        else
          match bus.load ea sz cpu.el hw with
          | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
          | .ok (v1, hw1) =>
            match bus.load (ea + step) sz cpu.el hw1 with
            | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
            | .ok (v2, hw2) =>
              let w : Width := match sz with | .X64 => .W64 | _ => .W32
              let cpu1 := (cpu.writeReg w rt v1).writeReg w rt2 v2
              (({ cpu1 with exclLocal := true }).advancePC, hw2)

    | .stxp sz _rel rs rn rt rt2 =>
      if !sysCheckRegSPAligned cpu rn then
        (takeSpAlignException cpu, hw)
      else
        let ea := cpu.readReg64 rn
        let step : BitVec 64 := BitVec.ofNat 64 sz.bytes
        if (ea &&& (step + step - 1#64)) != 0#64 then
          (takeDAbortException cpu 0x61#25 ea, hw)
        else if !cpu.exclLocal then
          ((cpu.writeReg .W32 rs 1#64).advancePC, hw)
        else
          let cpuCleared := { cpu with exclLocal := false }
          if cpuCleared.exclWillFail then
            (((cpuCleared.stepExclOracle).writeReg .W32 rs 1#64).advancePC, hw)
          else
            match bus.store ea sz (cpuCleared.readReg64 rt) cpuCleared.el hw with
            | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
            | .ok hw1 =>
              match bus.store (ea + step) sz (cpuCleared.readReg64 rt2) cpuCleared.el hw1 with
              | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
              | .ok hw2 =>
                (((cpuCleared.stepExclOracle).writeReg .W32 rs 0#64).advancePC, hw2)

    | .cas sz _acq _rel rs rn rt =>
      if !sysCheckRegSPAligned cpu rn then
        (takeSpAlignException cpu, hw)
      else
        let ea := cpu.readReg64 rn
        if !sz.isAligned ea then
          (takeDAbortException cpu 0x61#25 ea, hw)
        else
          match bus.load ea sz cpu.el hw with
          | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
          | .ok (old, hw1) =>
            let rsv := cpu.readReg64 rs
            let expected : BitVec 64 :=
              match sz with
              | .B8  => (rsv.truncate 8).zeroExtend 64
              | .H16 => (rsv.truncate 16).zeroExtend 64
              | .W32 => (rsv.truncate 32).zeroExtend 64
              | .X64 => rsv
            let writeVal := if old == expected then cpu.readReg64 rt else old
            match bus.store ea sz writeVal cpu.el hw1 with
            | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
            | .ok hw2 =>
              let w : Width := match sz with | .X64 => .W64 | _ => .W32
              ((cpu.writeReg w rs old).advancePC, if old == expected then hw2 else hw1)

    | .casp sz _acq _rel rs rs2 rn rt rt2 =>
      if !sysCheckRegSPAligned cpu rn then
        (takeSpAlignException cpu, hw)
      else
        let ea := cpu.readReg64 rn
        let step : BitVec 64 := BitVec.ofNat 64 sz.bytes
        if (ea &&& (step + step - 1#64)) != 0#64 then
          (takeDAbortException cpu 0x61#25 ea, hw)
        else
          match bus.load ea sz cpu.el hw with
          | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
          | .ok (old1, hw1) =>
            match bus.load (ea + step) sz cpu.el hw1 with
            | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
            | .ok (old2, hw2) =>
              let w : Width := match sz with | .X64 => .W64 | _ => .W32
              let cmp := old1 == cpu.readReg w rs && old2 == cpu.readReg w rs2
              let v1 := if cmp then cpu.readReg64 rt else old1
              let v2 := if cmp then cpu.readReg64 rt2 else old2
              match bus.store ea sz v1 cpu.el hw2 with
              | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
              | .ok hw3 =>
                match bus.store (ea + step) sz v2 cpu.el hw3 with
                | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
                | .ok hw4 =>
                  (((cpu.writeReg w rs old1).writeReg w rs2 old2).advancePC,
                   if cmp then hw4 else hw2)

    | .atomicRmw op sz _acq _rel rs rn rt =>
      if !sysCheckRegSPAligned cpu rn then
        (takeSpAlignException cpu, hw)
      else
        let ea := cpu.readReg64 rn
        if !sz.isAligned ea then
          (takeDAbortException cpu 0x61#25 ea, hw)
        else
          match bus.load ea sz cpu.el hw with
          | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
          | .ok (old, hw1) =>
            let new := evalAtomicOp op sz old (cpu.readReg64 rs)
            match bus.store ea sz new cpu.el hw1 with
            | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
            | .ok hw2 =>
              let w : Width := match sz with | .X64 => .W64 | _ => .W32
              ((cpu.writeReg w rt old).advancePC, hw2)

    | .ldapr sz rn rt =>
      if !sysCheckRegSPAligned cpu rn then
        (takeSpAlignException cpu, hw)
      else
        let ea := cpu.readReg64 rn
        if !sz.isAligned ea then
          (takeDAbortException cpu 0x21#25 ea, hw)
        else
          match bus.load ea sz cpu.el hw with
          | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
          | .ok (val, hw1) =>
            let w : Width := match sz with | .X64 => .W64 | _ => .W32
            ((cpu.writeReg w rt val).advancePC, hw1)

    | .ldapurStlur sz opc rn rt offset =>
      if !sysCheckRegSPAligned cpu rn then
        (takeSpAlignException cpu, hw)
      else
        let ea := cpu.readReg64 rn + offset
        if !sz.isAligned ea then
          (takeDAbortException cpu (if opc == 0#2 then 0x61#25 else 0x21#25) ea, hw)
        else if opc == 0#2 then
          match bus.store ea sz (cpu.readReg64 rt) cpu.el hw with
          | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
          | .ok hw1 => (cpu.advancePC, hw1)
        else
          match bus.load ea sz cpu.el hw with
          | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
          | .ok (raw, hw1) =>
            if opc == 1#2 then
              let w : Width := match sz with | .X64 => .W64 | _ => .W32
              ((cpu.writeReg w rt raw).advancePC, hw1)
            else if opc == 2#2 then
              ((cpu.writeReg .W64 rt (extendLoadedWord sz true raw)).advancePC, hw1)
            else
              ((cpu.writeReg .W32 rt (extendLoadedWord sz true raw)).advancePC, hw1)

    -- SIMD/FP loads & stores
    | .ldrSimd sz vt addr =>
      if !sysCheckAddrSPAligned cpu addr then
        (takeSpAlignException cpu, hw)
      else
        let (ea, wb) := sysEvalAddrMode cpu addr
        match busLoadSimd bus ea sz cpu.el hw with
        | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
        | .ok (val, hw1) =>
          let cpu1 := match wb with | some (base, newBase) => cpu.writeReg64 base newBase | none => cpu
          ((cpu1.writeVReg128 vt val).advancePC, hw1)

    | .strSimd sz vt addr =>
      if !sysCheckAddrSPAligned cpu addr then
        (takeSpAlignException cpu, hw)
      else
        let (ea, wb) := sysEvalAddrMode cpu addr
        match busStoreSimd bus ea sz (cpu.readVReg128 vt) cpu.el hw with
        | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
        | .ok hw1 =>
          let cpu1 := match wb with | some (base, newBase) => cpu.writeReg64 base newBase | none => cpu
          (cpu1.advancePC, hw1)

    | .ldrSimdLit sz vt offset =>
      let ea := cpu.pc + offset
      match busLoadSimd bus ea sz cpu.el hw with
      | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
      | .ok (val, hw1) => ((cpu.writeVReg128 vt val).advancePC, hw1)

    | .ldpSimd sz vt1 vt2 addr =>
      if !sysCheckAddrSPAligned cpu addr then
        (takeSpAlignException cpu, hw)
      else
        let (ea, wb) := sysEvalAddrMode cpu addr
        let step : BitVec 64 := BitVec.ofNat 64 sz.bytes
        match busLoadSimd bus ea sz cpu.el hw with
        | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
        | .ok (v1, hw1) =>
          match busLoadSimd bus (ea + step) sz cpu.el hw1 with
          | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
          | .ok (v2, hw2) =>
            let cpu1 := match wb with | some (base, newBase) => cpu.writeReg64 base newBase | none => cpu
            (((cpu1.writeVReg128 vt1 v1).writeVReg128 vt2 v2).advancePC, hw2)

    | .stpSimd sz vt1 vt2 addr =>
      if !sysCheckAddrSPAligned cpu addr then
        (takeSpAlignException cpu, hw)
      else
        let (ea, wb) := sysEvalAddrMode cpu addr
        let step : BitVec 64 := BitVec.ofNat 64 sz.bytes
        match busStoreSimd bus ea sz (cpu.readVReg128 vt1) cpu.el hw with
        | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
        | .ok hw1 =>
          match busStoreSimd bus (ea + step) sz (cpu.readVReg128 vt2) cpu.el hw1 with
          | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
          | .ok hw2 =>
            let cpu1 := match wb with | some (base, newBase) => cpu.writeReg64 base newBase | none => cpu
            (cpu1.advancePC, hw2)

    | .ldnpSimd sz vt1 vt2 rn offset =>
      if !sysCheckRegSPAligned cpu rn then
        (takeSpAlignException cpu, hw)
      else
        let ea := cpu.readReg64 rn + offset
        let step : BitVec 64 := BitVec.ofNat 64 sz.bytes
        match busLoadSimd bus ea sz cpu.el hw with
        | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
        | .ok (v1, hw1) =>
          match busLoadSimd bus (ea + step) sz cpu.el hw1 with
          | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
          | .ok (v2, hw2) =>
            (((cpu.writeVReg128 vt1 v1).writeVReg128 vt2 v2).advancePC, hw2)

    | .stnpSimd sz vt1 vt2 rn offset =>
      if !sysCheckRegSPAligned cpu rn then
        (takeSpAlignException cpu, hw)
      else
        let ea := cpu.readReg64 rn + offset
        let step : BitVec 64 := BitVec.ofNat 64 sz.bytes
        match busStoreSimd bus ea sz (cpu.readVReg128 vt1) cpu.el hw with
        | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
        | .ok hw1 =>
          match busStoreSimd bus (ea + step) sz (cpu.readVReg128 vt2) cpu.el hw1 with
          | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
          | .ok hw2 => (cpu.advancePC, hw2)

    | .st1SinglePost q rm opcode sBit size rn vt =>
      if !validSimdLdSt1Single opcode sBit size then
        (takeUndefException cpu, hw)
      else if !sysCheckRegSPAligned cpu rn then
        (takeSpAlignException cpu, hw)
      else
        let opcHi := opcode.extractLsb' 1 2
        let msz : MemWidth :=
          if opcHi == 0#2 then .B8
          else if opcHi == 1#2 then .H16
          else if size.extractLsb' 0 1 == 0#1 then .W32
          else .X64
        let idx := simdLdSt1SingleLaneIdx q opcode sBit size
        let ea := cpu.readReg64 rn
        let lane := (getSimdLane (cpu.readVReg128 vt) (msz.bytes * 8) idx).truncate 64
        match bus.store ea msz lane cpu.el hw with
        | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
        | .ok hw1 =>
          let inc := if rm == 31#5 then BitVec.ofNat 64 msz.bytes else cpu.readReg64 (Reg.fromZRBits rm)
          ((cpu.writeReg64 rn (ea + inc)).advancePC, hw1)

    | .simdLdSt1Single isLoad q postIdx rm opcode sBit size rn vt =>
      if !validSimdLdSt1Single opcode sBit size then
        (takeUndefException cpu, hw)
      else if !sysCheckRegSPAligned cpu rn then
        (takeSpAlignException cpu, hw)
      else
        let opcHi := opcode.extractLsb' 1 2
        let msz : MemWidth :=
          if opcHi == 0#2 then .B8
          else if opcHi == 1#2 then .H16
          else if size.extractLsb' 0 1 == 0#1 then .W32
          else .X64
        let idx := simdLdSt1SingleLaneIdx q opcode sBit size
        let ea := cpu.readReg64 rn
        let inc := if rm == 31#5 then BitVec.ofNat 64 msz.bytes else cpu.readReg64 (Reg.fromZRBits rm)
        if isLoad then
          match bus.load ea msz cpu.el hw with
          | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
          | .ok (raw, hw1) =>
            let elem := raw.zeroExtend 128
            let v' := setSimdLane (cpu.readVReg128 vt) (msz.bytes * 8) idx elem
            let cpu1 := cpu.writeVReg128 vt v'
            (if postIdx then (cpu1.writeReg64 rn (ea + inc)).advancePC else cpu1.advancePC, hw1)
        else
          let lane := (getSimdLane (cpu.readVReg128 vt) (msz.bytes * 8) idx).truncate 64
          match bus.store ea msz lane cpu.el hw with
          | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
          | .ok hw1 =>
            (if postIdx then (cpu.writeReg64 rn (ea + inc)).advancePC else cpu.advancePC, hw1)

    | .simdLdStSingle isLoad q postIdx selem rm scale sBit size rn vt =>
      if !validSimdLdStSingle scale sBit size || !(selem == 2 || selem == 3 || selem == 4) then
        (takeUndefException cpu, hw)
      else if !sysCheckRegSPAligned cpu rn then
        (takeSpAlignException cpu, hw)
      else
        let msz := simdLdStSingleWidth scale size
        let idx := simdLdStSingleLaneIdx q scale sBit size
        let ea := cpu.readReg64 rn
        let step := BitVec.ofNat 64 msz.bytes
        let total := selem * msz.bytes
        let finish (cpu' : SystemCpuState) : SystemCpuState :=
          if postIdx then
            let inc := if rm == 31#5 then BitVec.ofNat 64 total else cpu.readReg64 (Reg.fromZRBits rm)
            (cpu'.writeReg64 rn (ea + inc)).advancePC
          else cpu'.advancePC
        let esize := msz.bytes * 8
        if isLoad then
          match bus.load ea msz cpu.el hw with
          | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
          | .ok (r0, hw1) =>
            match bus.load (ea + step) msz cpu.el hw1 with
            | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
            | .ok (r1, hw2) =>
              let cpu1 := (cpu.writeVReg128 vt (setSimdLane (cpu.readVReg128 vt) esize idx (r0.zeroExtend 128))).writeVReg128
                (vt + 1#5) (setSimdLane (cpu.readVReg128 (vt + 1#5)) esize idx (r1.zeroExtend 128))
              if selem == 2 then
                (finish cpu1, hw2)
              else
                match bus.load (ea + step + step) msz cpu.el hw2 with
                | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
                | .ok (r2, hw3) =>
                  let cpu2 := cpu1.writeVReg128 (vt + 2#5)
                    (setSimdLane (cpu.readVReg128 (vt + 2#5)) esize idx (r2.zeroExtend 128))
                  if selem == 3 then
                    (finish cpu2, hw3)
                  else
                    match bus.load (ea + step + step + step) msz cpu.el hw3 with
                    | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
                    | .ok (r3, hw4) =>
                      let cpu3 := cpu2.writeVReg128 (vt + 3#5)
                        (setSimdLane (cpu.readVReg128 (vt + 3#5)) esize idx (r3.zeroExtend 128))
                      (finish cpu3, hw4)
        else
          let l0 := (getSimdLane (cpu.readVReg128 vt) esize idx).truncate 64
          let l1 := (getSimdLane (cpu.readVReg128 (vt + 1#5)) esize idx).truncate 64
          match bus.store ea msz l0 cpu.el hw with
          | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
          | .ok hw1 =>
            match bus.store (ea + step) msz l1 cpu.el hw1 with
            | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
            | .ok hw2 =>
              if selem == 2 then
                (finish cpu, hw2)
              else
                let l2 := (getSimdLane (cpu.readVReg128 (vt + 2#5)) esize idx).truncate 64
                match bus.store (ea + step + step) msz l2 cpu.el hw2 with
                | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
                | .ok hw3 =>
                  if selem == 3 then
                    (finish cpu, hw3)
                  else
                    let l3 := (getSimdLane (cpu.readVReg128 (vt + 3#5)) esize idx).truncate 64
                    match bus.store (ea + step + step + step) msz l3 cpu.el hw3 with
                    | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
                    | .ok hw4 => (finish cpu, hw4)

    | .simdLdSt1Multi isLoad q _size nregs rn postIdx rm vt =>
      if !sysCheckRegSPAligned cpu rn then
        (takeSpAlignException cpu, hw)
      else
        let sz := SimdMemSize.ofQ q
        let ea := cpu.readReg64 rn
        let total := nregs * sz.bytes
        let finish (cpu' : SystemCpuState) : SystemCpuState :=
          if postIdx then
            let inc := if rm == 31#5 then BitVec.ofNat 64 total else cpu.readReg64 (Reg.fromZRBits rm)
            (cpu'.writeReg64 rn (ea + inc)).advancePC
          else cpu'.advancePC
        if isLoad then
          match busSimdLoadRegs bus sz nregs vt ea cpu.el cpu hw with
          | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
          | .ok (cpu1, hw1) => (finish cpu1, hw1)
        else
          match busSimdStoreRegs bus sz cpu.readVReg128 nregs vt ea cpu.el hw with
          | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
          | .ok hw1 => (finish cpu, hw1)

    | .simdLdStMulti isLoad q size selem rn postIdx rm vt =>
      if (size == 3#2 && !q) || !(selem == 2 || selem == 3 || selem == 4) then
        (takeUndefException cpu, hw)
      else if !sysCheckRegSPAligned cpu rn then
        (takeSpAlignException cpu, hw)
      else
        let sz := SimdMemSize.ofQ q
        let ea := cpu.readReg64 rn
        let step := BitVec.ofNat 64 sz.bytes
        let total := selem * sz.bytes
        let finish (cpu' : SystemCpuState) : SystemCpuState :=
          if postIdx then
            let inc := if rm == 31#5 then BitVec.ofNat 64 total else cpu.readReg64 (Reg.fromZRBits rm)
            (cpu'.writeReg64 rn (ea + inc)).advancePC
          else cpu'.advancePC
        if isLoad then
          match busLoadSimd bus ea sz cpu.el hw with
          | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
          | .ok (c0, hw1) =>
            match busLoadSimd bus (ea + step) sz cpu.el hw1 with
            | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
            | .ok (c1, hw2) =>
              if selem == 2 then
                let cpu1 := (cpu.writeVReg128 vt (simdDeinterleaveReg q size 2 0 c0 c1 0#128 0#128)).writeVReg128
                  (vt + 1#5) (simdDeinterleaveReg q size 2 1 c0 c1 0#128 0#128)
                (finish cpu1, hw2)
              else
                match busLoadSimd bus (ea + step + step) sz cpu.el hw2 with
                | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
                | .ok (c2, hw3) =>
                  if selem == 3 then
                    let cpu1 := ((cpu.writeVReg128 vt (simdDeinterleaveReg q size 3 0 c0 c1 c2 0#128)).writeVReg128
                      (vt + 1#5) (simdDeinterleaveReg q size 3 1 c0 c1 c2 0#128)).writeVReg128
                      (vt + 2#5) (simdDeinterleaveReg q size 3 2 c0 c1 c2 0#128)
                    (finish cpu1, hw3)
                  else
                    match busLoadSimd bus (ea + step + step + step) sz cpu.el hw3 with
                    | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
                    | .ok (c3, hw4) =>
                      let cpu1 := (((cpu.writeVReg128 vt (simdDeinterleaveReg q size 4 0 c0 c1 c2 c3)).writeVReg128
                        (vt + 1#5) (simdDeinterleaveReg q size 4 1 c0 c1 c2 c3)).writeVReg128
                        (vt + 2#5) (simdDeinterleaveReg q size 4 2 c0 c1 c2 c3)).writeVReg128
                        (vt + 3#5) (simdDeinterleaveReg q size 4 3 c0 c1 c2 c3)
                      (finish cpu1, hw4)
        else
          match busSimdStoreRegs bus sz (simdInterleaveChunk q size selem vt cpu.readVReg128) selem vt ea cpu.el hw with
          | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
          | .ok hw1 => (finish cpu, hw1)

    | .simdLd1r q size rn postIdx rm vt =>
      if !sysCheckRegSPAligned cpu rn then
        (takeSpAlignException cpu, hw)
      else
        let msz := MemWidth.ofBits size
        let ea := cpu.readReg64 rn
        match bus.load ea msz cpu.el hw with
        | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
        | .ok (raw, hw1) =>
          let elem := raw.zeroExtend 128
          let res := mapSimdLanes q (msz.bytes * 8) 0#128 (fun _ => elem)
          let cpu1 := cpu.writeVReg128 vt res
          if postIdx then
            let inc := if rm == 31#5 then BitVec.ofNat 64 msz.bytes else cpu.readReg64 (Reg.fromZRBits rm)
            ((cpu1.writeReg64 rn (ea + inc)).advancePC, hw1)
          else
            (cpu1.advancePC, hw1)

    | .simdLd2r q size rn postIdx rm vt =>
      if !sysCheckRegSPAligned cpu rn then
        (takeSpAlignException cpu, hw)
      else
        let msz := MemWidth.ofBits size
        let step := BitVec.ofNat 64 msz.bytes
        let total := 2 * msz.bytes
        let ea := cpu.readReg64 rn
        match bus.load ea msz cpu.el hw with
        | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
        | .ok (r0, hw1) =>
          match bus.load (ea + step) msz cpu.el hw1 with
          | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
          | .ok (r1, hw2) =>
            let cpu1 := (cpu.writeVReg128 vt (replicateSimdElem q msz r0)).writeVReg128
              (vt + 1#5) (replicateSimdElem q msz r1)
            if postIdx then
              let inc := if rm == 31#5 then BitVec.ofNat 64 total else cpu.readReg64 (Reg.fromZRBits rm)
              ((cpu1.writeReg64 rn (ea + inc)).advancePC, hw2)
            else
              (cpu1.advancePC, hw2)

    | .simdLd3r q size rn postIdx rm vt =>
      if !sysCheckRegSPAligned cpu rn then
        (takeSpAlignException cpu, hw)
      else
        let msz := MemWidth.ofBits size
        let step := BitVec.ofNat 64 msz.bytes
        let total := 3 * msz.bytes
        let ea := cpu.readReg64 rn
        match bus.load ea msz cpu.el hw with
        | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
        | .ok (r0, hw1) =>
          match bus.load (ea + step) msz cpu.el hw1 with
          | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
          | .ok (r1, hw2) =>
            match bus.load (ea + step + step) msz cpu.el hw2 with
            | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
            | .ok (r2, hw3) =>
              let cpu1 := ((cpu.writeVReg128 vt (replicateSimdElem q msz r0)).writeVReg128
                (vt + 1#5) (replicateSimdElem q msz r1)).writeVReg128
                (vt + 2#5) (replicateSimdElem q msz r2)
              if postIdx then
                let inc := if rm == 31#5 then BitVec.ofNat 64 total else cpu.readReg64 (Reg.fromZRBits rm)
                ((cpu1.writeReg64 rn (ea + inc)).advancePC, hw3)
              else
                (cpu1.advancePC, hw3)

    | .simdLd4r q size rn postIdx rm vt =>
      if !sysCheckRegSPAligned cpu rn then
        (takeSpAlignException cpu, hw)
      else
        let msz := MemWidth.ofBits size
        let step := BitVec.ofNat 64 msz.bytes
        let total := 4 * msz.bytes
        let ea := cpu.readReg64 rn
        match bus.load ea msz cpu.el hw with
        | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
        | .ok (r0, hw1) =>
          match bus.load (ea + step) msz cpu.el hw1 with
          | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
          | .ok (r1, hw2) =>
            match bus.load (ea + step + step) msz cpu.el hw2 with
            | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
            | .ok (r2, hw3) =>
              match bus.load (ea + step + step + step) msz cpu.el hw3 with
              | .fault (iss, far) => (takeDAbortException cpu iss far, hw)
              | .ok (r3, hw4) =>
                let cpu1 := (((cpu.writeVReg128 vt (replicateSimdElem q msz r0)).writeVReg128
                  (vt + 1#5) (replicateSimdElem q msz r1)).writeVReg128
                  (vt + 2#5) (replicateSimdElem q msz r2)).writeVReg128
                  (vt + 3#5) (replicateSimdElem q msz r3)
                if postIdx then
                  let inc := if rm == 31#5 then BitVec.ofNat 64 total else cpu.readReg64 (Reg.fromZRBits rm)
                  ((cpu1.writeReg64 rn (ea + inc)).advancePC, hw4)
                else
                  (cpu1.advancePC, hw4)

    | .dcZva rt =>
      execSysMaint bus .dc 0b011#3 0b0111#4 0b0100#4 0b001#3 rt cpu hw

    | .sve op =>
      if isSveMemInstr op then
        (cpu.setStatus (.Exception "SVE memory operation not modeled in SystemISA"), hw)
      else
        (cpu.applyPureCpuState (Arm64.execInstPure (.sve op) cpu.toPureCpuState), hw)

    -- System-decoded instructions: `SystemISA.decode` emits dedicated `SystemInstr` variants
    -- (and maps `.udf` to `none`), so fail closed if passed directly via `.base` rather than
    -- allowing them to bypass `execSystemInst` / `SystemBus`.
    | .nop | .hint .. | .barrier .. | .sysReg .. | .msrDitImm ..
    | .system .. | .udf .. =>
      (cpu.setStatus (.Exception "system instruction must execute via SystemInstr, not .base"), hw)

    -- Pure GP ALU, branches, shifts, bitfields, CRC32, prefetch, scalar FP, and AdvSIMD/crypto.
    -- Exhaustive over `Arm64.Instr` (no wildcard) so any future memory-touching constructor fails
    -- to compile until explicitly routed through `SystemBus`.
    | .adr .. | .addSubImm .. | .logicalImm .. | .moveWide .. | .bitfield .. | .extr ..
    | .b .. | .bl .. | .bCond .. | .cbz .. | .tbz .. | .br .. | .blr .. | .ret ..
    | .logicalShift .. | .addSubShift .. | .addSubExt .. | .addSubCarry ..
    | .condCompareReg .. | .condCompareImm .. | .condSelect ..
    | .dataProc1 .. | .dataProc2 .. | .dataProc3 .. | .crc32 ..
    | .prfm .. | .prfmLit ..
    | .fmovGprVec .. | .fpDataProc1 .. | .fpDataProc2 .. | .fpCompare ..
    | .fpImm .. | .fpCondCompare .. | .fpCondSelect .. | .fpDataProc3 .. | .fpFixedConv ..
    | .simdImmShift .. | .simdInsDup .. | .simdThreeSame .. | .simdTwoRegMisc ..
    | .simdAcrossLanes .. | .simdPermute .. | .simdExt .. | .simdTbl ..
    | .simdAddpScalar .. | .simdDupScalar .. | .simdShlScalar .. | .simdPmull ..
    | .simdThreeDiff .. | .aes .. | .cryptoSha2Reg .. | .cryptoSha3Reg ..
    | .cryptoSha512Reg2 .. | .cryptoSha512Reg3 .. | .cryptoSha3FourReg .. | .cryptoXar ..
    | .simdFabdScalar .. | .simdIntToFpScalar .. | .simdFpToIntScalar ..
    | .simdFmulElem2s .. | .simdFaddpScalar .. | .simdElem .. | .simdScalar .. =>
      (cpu.applyPureCpuState (Arm64.execInstPure inst cpu.toPureCpuState), hw)

/-- Execute one decoded `SystemInstr` over `(cpu, hw)` parameterized by `bus : SystemBus Hw`.
    Fails closed at unmodeled `EL3` (no `SP_EL3`, `ELR_EL3`, `SPSR_EL3`, or `VBAR_EL3`). -/
def execSystemInst {Hw : Type} (bus : SystemBus Hw) (inst : SystemInstr)
    (cpu : SystemCpuState) (hw : Hw) : SystemCpuState × Hw :=
  if cpu.el = .EL3 then
    (cpu.setStatus (.Exception "EL3 execution not modeled in SystemISA"), hw)
  else
  match inst with
  | .mrs rt reg =>
    if cpu.el.lt reg.minEL then
      (takeUndefException cpu, hw)
    else if reg == SysRegId.SP_EL0 && !cpu.spsel then
      (takeUndefException cpu, hw)
    else if reg == SysRegId.DAIF && cpu.el == .EL0 then
      (takeSysRegTrap cpu reg rt true, hw)
    else if (reg == SysRegId.FPCR || reg == SysRegId.FPSR) && !fpEnabledAt cpu then
      (takeSimdFpTrap cpu, hw)
    else
      match readCoreSysReg? cpu reg with
      | some val => ((cpu.writeReg64 rt val).advancePC, hw)
      | none =>
        match bus.readSysReg reg cpu.el hw with
        | .ok (val, hw1) => ((cpu.writeReg64 rt val).advancePC, hw1)
        | .trapSys18 => (takeSysRegTrap cpu reg rt true, hw)
        | .undef => (takeUndefException cpu, hw)

  | .msrReg reg rt =>
    if cpu.el.lt reg.minEL || reg.isReadOnlyAt cpu.el then
      (takeUndefException cpu, hw)
    else if reg == SysRegId.SP_EL0 && !cpu.spsel then
      (takeUndefException cpu, hw)
    else if reg == SysRegId.DAIF && cpu.el == .EL0 then
      (takeSysRegTrap cpu reg rt false, hw)
    else if (reg == SysRegId.FPCR || reg == SysRegId.FPSR) && !fpEnabledAt cpu then
      (takeSimdFpTrap cpu, hw)
    else
      let val := cpu.readReg64 rt
      match writeCoreSysReg? cpu reg val with
      | some cpu1 => (cpu1.advancePC, hw)
      | none =>
        match bus.writeSysReg reg val cpu.el hw with
        | .ok hw1 => (cpu.advancePC, hw1)
        | .trapSys18 => (takeSysRegTrap cpu reg rt false, hw)
        | .undef => (takeUndefException cpu, hw)

  | .msrImm field imm4 =>
    match field with
    | .SPSel =>
      if cpu.el == .EL0 then
        (takeUndefException cpu, hw)
      else
        (({ cpu with spsel := imm4.getLsbD 0 }).advancePC, hw)
    | .DAIFSet =>
      if cpu.el == .EL0 then
        let iss := sysAccessTrapIss 0b00#2 0b011#3 0b0100#4 imm4 0b110#3 .xzr false
        (takeException cpu .sync cpu.pc ExceptionClass.sysRegTrap iss none, hw)
      else
        (({ cpu with daif := cpu.daif.applySet imm4 }).advancePC, hw)
    | .DAIFClr =>
      if cpu.el == .EL0 then
        let iss := sysAccessTrapIss 0b00#2 0b011#3 0b0100#4 imm4 0b111#3 .xzr false
        (takeException cpu .sync cpu.pc ExceptionClass.sysRegTrap iss none, hw)
      else
        (({ cpu with daif := cpu.daif.applyClr imm4 }).advancePC, hw)
    | .DIT =>
      (({ cpu with dit := imm4.getLsbD 0 }).advancePC, hw)

  | .eret =>
    (execEret cpu, hw)

  | .svc imm16 =>
    (takeException cpu .sync (cpu.pc + 4#64) ExceptionClass.svc64 (imm16.zeroExtend 25) none, hw)

  | .hvc imm16 =>
    if cpu.el == .EL0 then
      (takeUndefException cpu, hw)
    else
      match bus.hvcCall imm16 cpu hw with
      | some res => res
      | none => (cpu.setStatus (.Exception "unhandled HVC"), hw)

  | .smc _imm16 =>
    if cpu.el == .EL0 then
      (takeUndefException cpu, hw)
    else
      (cpu.setStatus (.Exception "unhandled SMC"), hw)

  | .brk imm16 =>
    (takeException cpu .sync cpu.pc ExceptionClass.brk64 (imm16.zeroExtend 25) none, hw)

  | .sys kind op1 crn crm op2 rt =>
    execSysMaint bus kind op1 crn crm op2 rt cpu hw

  | .hint _ =>
    (cpu.advancePC, hw)

  | .barrier op _crm =>
    match op with
    | .clrex => (({ cpu with exclLocal := false }).advancePC, hw)
    | .dsb | .dmb | .isb => (cpu.advancePC, hw)

  | .base baseInst =>
    if (match baseInst with | .sve .. => true | _ => false) && !sveEnabledAt cpu then
      (takeSveTrap cpu, hw)
    else if isSimdFpInstr baseInst && !fpEnabledAt cpu then
      (takeSimdFpTrap cpu, hw)
    else
      execBaseInst bus baseInst cpu hw

end SystemISA

export SystemISA (
  BusResult
  SysAccessResult
  SysMaintResult
  SystemBus
  ExceptionVectorKind
  takeException
  execEret
  execSystemInst
)

end Arm64
