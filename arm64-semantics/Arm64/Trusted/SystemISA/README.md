# `Arm64/Trusted/SystemISA/`: Privileged AArch64 System CPU Core ISA

This directory defines the OS- and SoC-independent privileged AArch64 CPU core Trusted Computing
Base (`Role::Spec`, `CoreInitOnly`, definitions only, zero theorems). MMU translation tables,
interrupt-controller distribution, timers, and MMIO peripherals stay outside the CPU core behind the
abstract `SystemBus` interface.

## Modeling Scope & Fail-Closed Boundaries

- **`EL0`–`EL2` CPU core state:** Models `PSTATE.{EL, SP, NZCV, DAIF, DIT, IL}`, banked `SP_EL0`,
  `SP_EL1`, `SP_EL2`, `EL1` exception/control registers (`VBAR_EL1`, `ELR_EL1`, `SPSR_EL1`,
  `ESR_EL1`, `FAR_EL1`, `TPIDR_EL0`, `TPIDR_EL1`, `CPACR_EL1`), and `EL2` boot/return registers
  (`ELR_EL2`, `SPSR_EL2`, `HCR_EL2`).
- **`EL2` virtualization & `EL3` boundaries:** `HCR_EL2` is banked for `EL2` register reads and
  writes during boot handoff (`EL2 -> EL1` `ERET`), while `HCR_EL2.TGE` and `HCR_EL2.IMO` exception
  routing are not modeled (exceptions taken at `EL2` fail closed in `ExecStatus.Exception`). `EL3`
  execution (`SP_EL3`, `ELR_EL3`, `SPSR_EL3`, `VBAR_EL3`) is not modeled and fails closed in
  `stepSystem?` / `SystemStep` / `execSystemInst` before fetch or stack-pointer access.
- **`UNDEFINED` (`EC = 0x00`) vs. configurable system-access traps (`EC = 0x18`):** Fixed `op1`
  privilege violations (`el < minEL`), writes to read-only/unallocated system-register encodings,
  `SP_EL0` accesses when `SPSel = 0`, and `.undef` bus responses raise `EC = 0x00`; configurable
  traps (`EL0` `DAIF` under `SCTLR_EL1.UMA = 0` and `.trapSys18` bus responses such as
  `SCTLR_EL1.DZE`/`UCT`/`UCI` or `CNTKCTL_EL1`) raise `EC = 0x18`. All `SYS` maintenance operations
  (including `DC ZVA`) route through `SystemBus.sysMaint` (`SysMaintResult`), allowing buses to
  enforce `SCTLR_EL1.DZE`, `DCZID_EL0.{DZP,BS}` granule sizing, and VA `DABORT`s; the default
  `sysMaint` and `SystemBus.flatMem` treat unallocated `SYS` encodings (`SysMaintKind.other`) as
  `UNDEFINED`.
- **`CPACR_EL1` access traps:** SVE instructions check `CPACR_EL1.ZEN` first (`CheckSVEEnabled`,
  `EC = 0x19`), then `CPACR_EL1.FPEN` (`EC = 0x07`); other FP/AdvSIMD instructions check only
  `FPEN`. `SystemCpuState.ofUserCpuState` enables both (`CPACR_EL1 = 0x00330000`).
- **Synchronous exception priority in `stepSystem?` / `SystemStep`:** `EL3` fail-closed, `IRQ`,
  `PC` alignment (`EC = 0x22`), Instruction Abort (`EC = 0x20`/`0x21`), `PSTATE.IL` Illegal
  Execution state (`EC = 0x0e`), `UNDEFINED` decode (`EC = 0x00`), then instruction execution.

## Which file to read for X

| Need | File |
|---|---|
| `ExceptionLevel`, `ExceptionMode`, `DaifFlags`, `SysRegId` (and `minEL`), `SystemCpuState` (`activeSP`, `il`) | [`State.lean`](State.lean) |
| Privileged/system instruction AST (`SystemInstr`, `PStateField`, `SysMaintKind`, `SysMaintOp`, `SysHintOp`, `SysBarrierOp`) | [`Syntax.lean`](Syntax.lean) |
| 32-bit instruction decoder (`SystemISA.decode` / `decodeSystem`) delegating GP/SIMD/FP/load-store encodings to `Arm64.decode` | [`Decode.lean`](Decode.lean) |
| `BusResult`, `SysAccessResult`, `SysMaintResult`, `SystemBus`, `SystemBus.flatMem`, `takeException`, `execEret`, `execSystemInst` | [`Eval.lean`](Eval.lean) |
| `SystemStep`, `stepSystem?`, `SystemSteps`, `SystemStepsUntil`, `SystemStepReaches` | [`Semantics.lean`](Semantics.lean) |
| Privileged AArch64 System ISA umbrella (`import Arm64.Trusted.SystemISA`) | [`../SystemISA.lean`](../SystemISA.lean) |
