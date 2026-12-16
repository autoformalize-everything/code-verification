/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process
public import ProofLib.Effects.Theory
public import ProofLib.Testing.Effects.Specs

/-!
# Soundness & Counterexample Checks for Effect Traces (`ProofLib.Testing.Effects.Soundness`)

Fixture parse witnesses and positive/negative soundness checks built over `ProofLib.Effects.Theory`:
1. Kernel-verified `ElfImage.parse` witnesses for `catCBytes`, `catRsBytes`, and `ctUpperBytes`.
2. Negative checks for differing read chunk sizes, `.varTime` non-reflexivity, tagged
   `UDIV`/`SDIV` `.divOp` public/secret/opcode checks, floating-point `.varTime` rejection,
   secret-length `mmap`, same-`(nr, args)` `readv`/`openat` pointing to different user memory,
   and unmodeled syscalls.
-/

set_option autoImplicit false

public section

namespace ProofLib.Testing.Effects

open Arm64 Arm64.Process AtomSep.Effects

/-! ## 1. Kernel-Verified `ElfImage.parse` Checks for Demo Binaries -/

/-- `cat_c.elf` parses cleanly as a well-formed static AArch64 `ET_EXEC` ELF64 image. -/
theorem catC_parse_isOk : (ElfImage.parse catCBytes).isOk = true := by
  decide +kernel

/-- `cat_rs.elf` parses cleanly as a well-formed static AArch64 `ET_EXEC` ELF64 image. -/
theorem catRs_parse_isOk : (ElfImage.parse catRsBytes).isOk = true := by
  decide +kernel

/-- `ct_upper.elf` parses cleanly as a well-formed static AArch64 `ET_EXEC` ELF64 image. -/
theorem ctUpper_parse_isOk : (ElfImage.parse ctUpperBytes).isOk = true := by
  decide +kernel

/-- Negative sanity check: two `cat` executions producing the same final 64-byte `stdout` but
    reading with different chunk sizes (`32` bytes vs `64` bytes) have distinct `syscallTrace`s. -/
theorem cat_diff_chunk_size_not_syscallEquiv :
    let bs32 := List.replicate 32 0x41#8
    let bs64 := List.replicate 64 0x41#8
    let tr64 : List Effect :=
      [ .syscall (.read 0#32 64 64#64), .syscall (.write 1#32 (some bs64) 64#64),
        .syscall (.read 0#32 64 0#64), .syscall (.exit 0#64) ]
    let tr32 : List Effect :=
      [ .syscall (.read 0#32 32 32#64), .syscall (.write 1#32 (some bs32) 32#64),
        .syscall (.read 0#32 32 32#64), .syscall (.write 1#32 (some bs32) 32#64),
        .syscall (.read 0#32 32 0#64), .syscall (.exit 0#64) ]
    syscallTrace tr64 ≠ syscallTrace tr32 := by
  decide

/-- Negative sanity check: `.varTime` never compares CT-equivalent to anything, not even itself,
    while remaining invisible to `syscallTrace` and `memAccessBytes`. -/
theorem varTime_not_ctTraceEquiv_self :
    ¬ ctTraceEquiv [Effect.varTime] [Effect.varTime] ∧
    syscallTrace [Effect.varTime] = [] ∧
    memAccessBytes [Effect.varTime] = 0 := by
  refine ⟨?_, rfl, rfl⟩
  rintro ⟨t, h, _⟩
  simp [ctTrace?, ctEffect?] at h

/-- Positive sanity check: `UDIV` on equal public operands compares CT-equivalent (and 32-bit
    `UDIV` ignores upper 32 bits of the 64-bit registers), while `.divOp` is invisible to
    `syscallTrace` and `memAccessBytes`. -/
theorem divOp_public_operands_ctTraceEquiv :
    let s1 : State := ({ os := {} } : State).writeReg64 .x1 0x0000_0001_0000_0064#64 |>.writeReg64 .x2 7#64
    let s2 : State := ({ os := {} } : State).writeReg64 .x1 0x0000_0002_0000_0064#64 |>.writeReg64 .x2 7#64
    let eff1 := instEffects s1 s1 (.dataProc2 .W32 .UDIV .x0 .x1 .x2)
    let eff2 := instEffects s2 s2 (.dataProc2 .W32 .UDIV .x0 .x1 .x2)
    ctTraceEquiv eff1 eff2 ∧
    syscallTrace eff1 = [] ∧
    memAccessBytes eff1 = 0 := by
  refine ⟨⟨[.divOp .W32 false 100#64 7#64], by decide, by decide⟩, rfl, rfl⟩

/-- Negative sanity check: `UDIV` on differing (secret) operands fails `ctTraceEquiv`, and `UDIV`
    vs `SDIV` (or 32-bit vs 64-bit `UDIV`) on identical operands also fail `ctTraceEquiv`. -/
theorem udiv_secret_and_opcode_not_ctTraceEquiv :
    let s1 : State := ({ os := {} } : State).writeReg64 .x1 100#64 |>.writeReg64 .x2 7#64
    let s2 : State := ({ os := {} } : State).writeReg64 .x1 101#64 |>.writeReg64 .x2 7#64
    let udiv64_1 := instEffects s1 s1 (.dataProc2 .W64 .UDIV .x0 .x1 .x2)
    let udiv64_2 := instEffects s2 s2 (.dataProc2 .W64 .UDIV .x0 .x1 .x2)
    let sdiv64_1 := instEffects s1 s1 (.dataProc2 .W64 .SDIV .x0 .x1 .x2)
    let udiv32_1 := instEffects s1 s1 (.dataProc2 .W32 .UDIV .x0 .x1 .x2)
    ¬ ctTraceEquiv udiv64_1 udiv64_2 ∧
    ¬ ctTraceEquiv udiv64_1 sdiv64_1 ∧
    ¬ ctTraceEquiv udiv64_1 udiv32_1 := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨t, h1, h2⟩; exact absurd (h1.trans h2.symm) (by decide)
  · rintro ⟨t, h1, h2⟩; exact absurd (h1.trans h2.symm) (by decide)
  · rintro ⟨t, h1, h2⟩; exact absurd (h1.trans h2.symm) (by decide)

/-- Negative sanity check: floating-point arithmetic (`FADD`/`FDIV`) emits `.varTime` and fails
    `ctTraceEquiv` regardless of `PSTATE.DIT`. -/
theorem fp_not_ctTraceEquiv_self (s s' : State) :
    let eff := instEffects s s' (.fpDataProc2 0b01#2 1#5 0b0010#4 0#5 0#5)
    ¬ ctTraceEquiv eff eff := by
  intro eff
  rintro ⟨t, h, _⟩
  cases hd : s.dit <;> simp [eff, instEffects, instEffectsBase, nonDitDataVals, hd, ctTrace?, ctEffect?] at h

/-- Negative sanity check: two `mmap` `SVC #0` transitions differing only in the length argument
    (`X1`) have identical empty `syscallTrace`s (`[]`), yet fail `ctTraceEquiv` because
    `linuxSvcEffects` records `.svcObs 222 [a0..a5, ret]`. -/
theorem mmap_secret_len_not_ctTraceEquiv :
    let s1 : State := ({ os := {} } : State).writeReg64 .x8 222#64 |>.writeReg64 .x1 4096#64
    let s2 : State := ({ os := {} } : State).writeReg64 .x8 222#64 |>.writeReg64 .x1 8192#64
    let tr1 := linuxSvcEffects s1 s1
    let tr2 := linuxSvcEffects s2 s2
    syscallTrace tr1 = syscallTrace tr2 ∧ ¬ ctTraceEquiv tr1 tr2 := by
  refine ⟨by decide, ?_⟩
  rintro ⟨t, h1, h2⟩
  exact absurd (h1.trans h2.symm) (by decide)

/-- Negative sanity check: two `readv(0, iov, 1)` calls with **identical** `(nr, X0..X5)` whose
    `iov` pointer points to different `iov_base` addresses (`0x2000` vs `0x3000`) have identical
    logical `syscallTrace`s (`[.read 0 64 64]`), yet fail `ctTraceEquiv` because `linuxSvcEffects`
    dereferences the `struct iovec` array into `.svcObs` and per-segment `.memWrite`. -/
theorem readv_same_args_diff_iov_not_ctTraceEquiv :
    let iovPtr : BitVec 64 := 0x1000#64
    let mem1 : Memory := (Mem.empty.mapZero iovPtr 64)
      |>.writeBytes iovPtr (leBytes64 0x2000#64 ++ leBytes64 64#64)
    let mem2 : Memory := (Mem.empty.mapZero iovPtr 64)
      |>.writeBytes iovPtr (leBytes64 0x3000#64 ++ leBytes64 64#64)
    let baseS (m : Memory) : State :=
      ({ mem := m, os := {} } : State)
        |>.writeReg64 .x8 65#64 |>.writeReg64 .x0 0#64 |>.writeReg64 .x1 iovPtr |>.writeReg64 .x2 1#64
    let s1 := baseS mem1
    let s2 := baseS mem2
    let s1' := s1.writeReg64 .x0 64#64
    let s2' := s2.writeReg64 .x0 64#64
    let tr1 := linuxSvcEffects s1 s1'
    let tr2 := linuxSvcEffects s2 s2'
    syscallTrace tr1 = syscallTrace tr2 ∧ ¬ ctTraceEquiv tr1 tr2 := by
  refine ⟨by decide, ?_⟩
  rintro ⟨t, h1, h2⟩
  exact absurd (h1.trans h2.symm) (by decide)

/-- Negative sanity check: two `openat(-100, pathPtr, 0, 0)` calls with **identical** `(nr, X0..X5)`
    pointing to different NUL-terminated paths (`"a"` vs `"b"`) fail both `syscallTrace` equality
    and `ctTraceEquiv`. -/
theorem openat_same_args_diff_path_not_ctTraceEquiv :
    let pathPtr : BitVec 64 := 0x1000#64
    let mem1 : Memory := (Mem.empty.mapZero pathPtr 16)
      |>.writeBytes pathPtr [0x61#8, 0#8]
    let mem2 : Memory := (Mem.empty.mapZero pathPtr 16)
      |>.writeBytes pathPtr [0x62#8, 0#8]
    let baseS (m : Memory) : State :=
      ({ mem := m, os := {} } : State)
        |>.writeReg64 .x8 56#64 |>.writeReg64 .x0 (-100#64) |>.writeReg64 .x1 pathPtr
    let tr1 := linuxSvcEffects (baseS mem1) (baseS mem1)
    let tr2 := linuxSvcEffects (baseS mem2) (baseS mem2)
    syscallTrace tr1 ≠ syscallTrace tr2 ∧ ¬ ctTraceEquiv tr1 tr2 := by
  refine ⟨by decide, ?_⟩
  rintro ⟨t, h1, h2⟩
  exact absurd (h1.trans h2.symm) (by decide)

/-- Negative sanity check: an unrecognized syscall (`nr = 999`) whose pointed-to memory is
    unknown emits `.varTime` and fails `ctTraceEquiv` even against itself. -/
theorem unmodeled_svc_not_ctTraceEquiv_self :
    let s : State := ({ os := {} } : State).writeReg64 .x8 999#64
    let tr := linuxSvcEffects s s
    ¬ ctTraceEquiv tr tr := by
  intro s tr
  rintro ⟨t, h, _⟩
  have hnone : ctTrace? tr = none := by decide
  rw [hnone] at h
  cases h

/-- `.nonDit` is retained by `ctEffect?` / `ctTrace?` while remaining invisible to `syscallTrace`
    and `memAccessBytes`. -/
theorem nonDit_invisible_to_syscall_and_mem (xs : List (BitVec 64)) :
    ctEffect? (Effect.nonDit xs) = some (Effect.nonDit xs) ∧
    syscallTrace [Effect.nonDit xs] = [] ∧
    memAccessBytes [Effect.nonDit xs] = 0 :=
  ⟨rfl, rfl, rfl⟩

/-- Negative & positive `PSTATE.DIT` load check (GoFetch / DMP): loading a secret byte (`0x61` vs
    `0x62`) from a public address fails `ctTraceEquiv` when `PSTATE.DIT = false` (because `.nonDit`
    records the loaded value), and succeeds when `PSTATE.DIT = true` (emitting only `.memRead`). -/
theorem ldrb_dit0_secret_not_ctTraceEquiv_and_dit1_ctTraceEquiv :
    let ea : BitVec 64 := 0x1000#64
    let inst := Instr.ldr .W32 .B8 false (.gpr 11#5) (.Offset (.gpr 10#5) 0#64)
    let mkS (dit : Bool) (b : BitVec 8) : State :=
      ({ mem := (Mem.empty.mapZero ea 16).writeBytes ea [b], os := {} } : State)
        |>.writeReg64 .x10 ea |>.setDit dit
    let s0a := mkS false 0x61#8
    let s0b := mkS false 0x62#8
    let s1a := mkS true 0x61#8
    let s1b := mkS true 0x62#8
    let eff0a := instEffects s0a (execInstPure inst s0a) inst
    let eff0b := instEffects s0b (execInstPure inst s0b) inst
    let eff1a := instEffects s1a (execInstPure inst s1a) inst
    let eff1b := instEffects s1b (execInstPure inst s1b) inst
    ¬ ctTraceEquiv eff0a eff0b ∧ ctTraceEquiv eff1a eff1b := by
  refine ⟨?_, ⟨[.memRead 0x1000#64 1], by decide +kernel, by decide +kernel⟩⟩
  rintro ⟨t, h1, h2⟩
  exact absurd (h1.trans h2.symm) (by decide +kernel)

/-- Negative & positive `PSTATE.DIT` ALU check: `SUB` on differing (secret) operands fails
    `ctTraceEquiv` when `PSTATE.DIT = false`, passes on equal (public) operands when
    `PSTATE.DIT = false`, and passes on differing (secret) operands when `PSTATE.DIT = true`. -/
theorem alu_dit0_vs_dit1_ctTraceEquiv :
    let inst := Instr.addSubImm .W32 .SUB (.gpr 12#5) (.gpr 11#5) 0x61#12 false
    let mkS (dit : Bool) (v : BitVec 64) : State :=
      ({ os := {} } : State).writeReg64 .x11 v |>.setDit dit
    let s0a := mkS false 0x61#64
    let s0b := mkS false 0x62#64
    let s1a := mkS true 0x61#64
    let s1b := mkS true 0x62#64
    ¬ ctTraceEquiv (instEffects s0a (execInstPure inst s0a) inst)
                   (instEffects s0b (execInstPure inst s0b) inst) ∧
    ctTraceEquiv (instEffects s0a (execInstPure inst s0a) inst)
                 (instEffects s0a (execInstPure inst s0a) inst) ∧
    ctTraceEquiv (instEffects s1a (execInstPure inst s1a) inst)
                 (instEffects s1b (execInstPure inst s1b) inst) := by
  refine ⟨?_, ⟨[.nonDit [0x61#64]], by decide, by decide⟩, ⟨[], by decide, by decide⟩⟩
  rintro ⟨t, h1, h2⟩
  exact absurd (h1.trans h2.symm) (by decide)

/-- `MSR DIT, #1` executed at `PSTATE.DIT = false` sets `s'.dit = true` and emits no `.nonDit`
    leakage (`instEffects = []`). -/
theorem msrDitImm_sets_dit_and_emits_no_nonDit (s : State) :
    let inst := Instr.msrDitImm 1#4
    let s' := execInstPure inst (s.setDit false)
    s'.dit = true ∧ instEffects (s.setDit false) s' inst = [] := by
  refine ⟨by simp [execInstPure, CpuState.advancePC, CpuState.setDit],
    by simp [instEffects, instEffectsBase, nonDitDataVals, CpuState.setDit]⟩

/-- Conditional branch to the fallthrough address (`CBZ X0, .+4`) still distinguishes taken vs
    not-taken via `Effect.branch` even under `PSTATE.DIT = 1`, while remaining invisible to
    `syscallTrace` and `memAccessBytes`. -/
theorem cbz_fallthrough_secret_not_ctTraceEquiv :
    let inst := Instr.cbz .W64 false .x0 4#64
    let s0 : State := ({ pc := 0x1000#64, os := {} } : State).writeReg64 .x0 0#64 |>.setDit true
    let s1 : State := ({ pc := 0x1000#64, os := {} } : State).writeReg64 .x0 1#64 |>.setDit true
    let s0' := execInstPure inst s0
    let s1' := execInstPure inst s1
    let eff0 := instEffects s0 s0' inst
    let eff1 := instEffects s1 s1' inst
    s0'.pc = s1'.pc ∧
    ¬ ctTraceEquiv eff0 eff1 ∧
    syscallTrace eff0 = [] ∧
    memAccessBytes eff0 = 0 := by
  refine ⟨by decide, ?_, rfl, rfl⟩
  rintro ⟨t, h1, h2⟩
  exact absurd (h1.trans h2.symm) (by decide)

/-- `MRS XZR, NZCV` logs the source `NZCV` flags rather than the discarded `XZR` result (`0`),
    so reading secret flags into `XZR` fails `ctTraceEquiv` even at `PSTATE.DIT = 1`.
    Unmodeled system registers fail closed to `.varTime`. -/
theorem mrs_xzr_nzcv_and_unknown_sysreg_sound :
    let mrsNzcv := Instr.sysReg true 0x5a10#15 .xzr
    let mrsUnk := Instr.sysReg true 0x7fff#15 .x0
    let s0 : State := ({ os := {} } : State).setPState { n := false, z := false, c := false, v := false } |>.setDit true
    let s1 : State := ({ os := {} } : State).setPState { n := false, z := true,  c := false, v := false } |>.setDit true
    ¬ ctTraceEquiv (instEffects s0 (execInstPure mrsNzcv s0) mrsNzcv)
                   (instEffects s1 (execInstPure mrsNzcv s1) mrsNzcv) ∧
    ¬ ctTraceEquiv (instEffects s0 s0 mrsUnk) (instEffects s0 s0 mrsUnk) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨t, h1, h2⟩; exact absurd (h1.trans h2.symm) (by decide)
  · rintro ⟨t, h1, _⟩
    have hn : ctTrace? (instEffects
        (({ os := {} } : State).setPState { n := false, z := false, c := false, v := false } |>.setDit true)
        (({ os := {} } : State).setPState { n := false, z := false, c := false, v := false } |>.setDit true)
        (.sysReg true 0x7fff#15 .x0)) = none := by decide
    rw [hn] at h1; cases h1

/-- Register-offset load `LDR X0, [X1, X2]` with cancelling `(base, index)` pairs summing to the
    same effective address `0x1000` fails `ctTraceEquiv` under `PSTATE.DIT = 0` and passes under
    `PSTATE.DIT = 1`. -/
theorem ldr_regOffset_cancelling_secrets_dit0_vs_dit1 :
    let ea : BitVec 64 := 0x1000#64
    let inst := Instr.ldr .W64 .X64 false .x0 (.RegOffset .x1 .x2 .UXTX 0)
    let mkS (dit : Bool) (b idx : BitVec 64) : State :=
      ({ mem := Mem.empty.mapZero ea 16, os := {} } : State)
        |>.writeReg64 .x1 b |>.writeReg64 .x2 idx |>.setDit dit
    let s0a := mkS false 0x1000#64 0#64
    let s0b := mkS false 0x0ff0#64 0x10#64
    let s1a := mkS true  0x1000#64 0#64
    let s1b := mkS true  0x0ff0#64 0x10#64
    ¬ ctTraceEquiv (instEffects s0a (execInstPure inst s0a) inst)
                   (instEffects s0b (execInstPure inst s0b) inst) ∧
    ctTraceEquiv (instEffects s1a (execInstPure inst s1a) inst)
                 (instEffects s1b (execInstPure inst s1b) inst) := by
  refine ⟨?_, ⟨[.memRead 0x1000#64 8], by decide +kernel, by decide +kernel⟩⟩
  rintro ⟨t, h1, h2⟩
  exact absurd (h1.trans h2.symm) (by decide +kernel)

/-- AdvSIMD post-index register stride `Xm` (`ST1 {V0.B}[0], [X1], X2`) is recorded in `.nonDit`
    when `PSTATE.DIT = 0`, rejecting secret-dependent post-index strides. -/
theorem simd_postIdx_rm_secret_dit0_not_ctTraceEquiv :
    let ea : BitVec 64 := 0x1000#64
    let inst := Instr.st1SinglePost false 2#5 0b000#3 false 0b00#2 .x1 0#5
    let mkS (stride : BitVec 64) : State :=
      ({ mem := Mem.empty.mapZero ea 16, os := {} } : State)
        |>.writeReg64 .x1 ea |>.writeReg64 .x2 stride |>.setDit false
    let sa := mkS 1#64
    let sb := mkS 2#64
    ¬ ctTraceEquiv (instEffects sa (execInstPure inst sa) inst)
                   (instEffects sb (execInstPure inst sb) inst) := by
  intro ea inst mkS sa sb
  rintro ⟨t, h1, h2⟩
  exact absurd (h1.trans h2.symm) (by decide +kernel)

/-- Spuriously failing `STXR` (`exclFails = [true]`) charges 0 bytes to `memAccessBytes`, still
    exposes the target address via `.memWrite ea 0`, and logs the source register `rt` under
    `PSTATE.DIT = 0` rather than stale memory contents. -/
theorem stxr_spurious_fail_zero_bytes_and_logs_rt :
    let ea : BitVec 64 := 0x1000#64
    let inst := Instr.stxr .X64 false .x3 .x1 .x2
    let mkS (dit : Bool) (val : BitVec 64) : State :=
      ({ mem := Mem.empty.mapZero ea 16, exclFails := [true], os := {} } : State)
        |>.writeReg64 .x1 ea |>.writeReg64 .x2 val |>.setDit dit
    let s0a := mkS false 0xaa#64
    let s0b := mkS false 0xbb#64
    let s1a := mkS true  0xaa#64
    memAccessBytes (instEffects s1a (execInstPure inst s1a) inst) = 0 ∧
    instEffects s1a (execInstPure inst s1a) inst = [.memWrite ea 0] ∧
    ¬ ctTraceEquiv (instEffects s0a (execInstPure inst s0a) inst)
                   (instEffects s0b (execInstPure inst s0b) inst) := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  rintro ⟨t, h1, h2⟩
  exact absurd (h1.trans h2.symm) (by decide +kernel)

/-- `fcntl` (25) and `ioctl` (29) allowlist only modeled commands and fail closed to `.varTime`
    on unmodeled commands (such as `F_GETLK = 5`, `FIONBIO = 0x5421`, or a succeeding `TCSETS`). -/
theorem fcntl_ioctl_allowlist_fail_closed :
    let mkSvc (nr : BitVec 64) (cmd : BitVec 64) : State :=
      ({ os := {} } : State).writeReg64 .x8 nr |>.writeReg64 .x1 cmd
    let fGetfd := mkSvc 25#64 1#64
    let fGetlk := mkSvc 25#64 5#64
    let ioFioclex := mkSvc 29#64 0x5451#64
    let ioFionbio := mkSvc 29#64 0x5421#64
    let ioTcgets := mkSvc 29#64 0x5401#64
    let ioTiocgwinsz := mkSvc 29#64 0x5413#64
    let ioTcsets := mkSvc 29#64 0x5402#64
    let retEnotty := ioTcsets.writeReg64 .x0 (-25#64)
    let retOkTcsets := ioTcsets.writeReg64 .x0 0#64
    let retOkTcgets := ioTcgets.writeReg64 .x0 0#64
    let retOkWinsz := ioTiocgwinsz.writeReg64 .x0 0#64
    (ctTrace? (linuxSvcEffects fGetfd fGetfd)).isSome = true ∧
    ctTrace? (linuxSvcEffects fGetlk fGetlk) = none ∧
    (ctTrace? (linuxSvcEffects ioFioclex ioFioclex)).isSome = true ∧
    ctTrace? (linuxSvcEffects ioFionbio ioFionbio) = none ∧
    (ctTrace? (linuxSvcEffects ioTcgets retOkTcgets)).isSome = true ∧
    (ctTrace? (linuxSvcEffects ioTiocgwinsz retOkWinsz)).isSome = true ∧
    (ctTrace? (linuxSvcEffects ioTcsets retEnotty)).isSome = true ∧
    ctTrace? (linuxSvcEffects ioTcsets retOkTcsets) = none := by
  decide

end ProofLib.Testing.Effects

end
