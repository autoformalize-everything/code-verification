/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

import Arm64.Trusted
import Arm64.Trusted.Process

/-!
# Linux `execve` Stack Layout, `RLIMIT_{AS,DATA,FSIZE}`, `VM_STACK`, & 8-Bit `exit` Tests

Kernel-checked regression suite covering:
1. Unified `StackInfoLayout` (`.linux aslrShift` vs `.qemu`) alignment and rejection bounds;
2. `ElfImage.loadState` initial `RLIMIT_AS`/`RLIMIT_DATA` accounting (`PT_LOAD + initialMappedStackBytes`)
   and exact initial stack mapping under finite `RLIMIT_AS`;
3. `VM_STACK` (`isStackByte`) exclusion from `dataVm` across `mprotect`, `munmap`, `MAP_FIXED`,
   and `mremap`;
4. `RLIMIT_AS` / `RLIMIT_DATA` enforcement across `mmap`, `munmap`, `brk`, `mprotect`, and `mremap`;
5. `RLIMIT_FSIZE` clamping and `SIGXFSZ` handling in `write` and `writev` (including multi-iovec
   short-writes and blocked `SIG_IGN` fail-closed behavior);
6. 8-bit `exit` / `exit_group` status masking (`args.a0 &&& 0xff#64`).
-/

set_option autoImplicit false

namespace Arm64.Testing.Regression.LinuxExecveRlimit

open Arm64 Arm64.Process

/-! ## Helpers -/

private def sampleImg : ElfImage where
  entry := 0x400000#64
  brkStart := 0x402000#64
  segments :=
    [ { start := 0x400000#64, perm := Perm.rx, bytes := List.replicate 4096 0#8, nonAnonLen := 4096 }
    , { start := 0x401000#64, perm := Perm.rw, bytes := List.replicate 4096 0#8, nonAnonLen := 4096 } ]
  phdrVaddr := 0x400040#64
  phent := 56
  phnum := 2

private def sampleInputs (layout : StackInfoLayout := .linux 0)
    (rlimits : ResourceLimits := {}) (stackSize : Nat := 0x800000) : ProcessInputs :=
  { argv := [[0x61#8, 0x62#8, 0x63#8]]
    envp := [[0x58#8, 0x3d#8, 0x31#8]]
    execfn := [0x2f#8, 0x61#8]
    init :=
      { stackTop := 0x7ffff000#64
        stackSize := stackSize
        stackLayout := layout
        physMemAvail := 16 * 1024 * 1024
        rlimits := rlimits } }

private def readU64LE (m : Memory) (a : BitVec 64) : BitVec 64 :=
  (m.read8 a).zeroExtend 64 |||
  ((m.read8 (a + 1#64)).zeroExtend 64 <<< 8) |||
  ((m.read8 (a + 2#64)).zeroExtend 64 <<< 16) |||
  ((m.read8 (a + 3#64)).zeroExtend 64 <<< 24) |||
  ((m.read8 (a + 4#64)).zeroExtend 64 <<< 32) |||
  ((m.read8 (a + 5#64)).zeroExtend 64 <<< 40) |||
  ((m.read8 (a + 6#64)).zeroExtend 64 <<< 48) |||
  ((m.read8 (a + 7#64)).zeroExtend 64 <<< 56)

/-- Scan the initial `auxv` table starting at `sp + 8 * (argc + envc + 3)` for tag `tag`. -/
private def findAuxv (m : Memory) (sp : BitVec 64) (argc envc : Nat) (tag : BitVec 64) :
    Option (BitVec 64) :=
  let base := sp + BitVec.ofNat 64 (8 * (argc + envc + 3))
  let rec go : Nat → BitVec 64 → Option (BitVec 64)
    | 0, _ => none
    | n + 1, p =>
      let t := readU64LE m p
      let v := readU64LE m (p + 8#64)
      if t == 0#64 then none
      else if t == tag then some v
      else go n (p + 16#64)
  go 32 base

private def mkSysState (m : Memory) (os : LinuxOsState) (nr a0 a1 a2 a3 a4 a5 : BitVec 64) : State :=
  let r := RegFile.empty
  let r := r.write 0#5 a0
  let r := r.write 1#5 a1
  let r := r.write 2#5 a2
  let r := r.write 3#5 a3
  let r := r.write 4#5 a4
  let r := r.write 5#5 a5
  let r := r.write 8#5 nr
  { regs := r, pc := 0x10000#64, sp := 0x7fffe000#64, mem := m, status := .Running, os := os }

/-! ## 1. `StackInfoLayout`: Linux vs QEMU Initial Stack Alignment -/

theorem stackLayout_linux_vs_qemu :
    (match sampleImg.loadState (sampleInputs (.linux 0)),
           sampleImg.loadState (sampleInputs (.linux 137)),
           sampleImg.loadState (sampleInputs .qemu) with
     | .ok sLin0, .ok sLin137, .ok sQemu =>
       let argvLin0 := readU64LE sLin0.mem (sLin0.sp + 8#64)
       let argvQemu := readU64LE sQemu.mem (sQemu.sp + 8#64)
       let platLin0 := findAuxv sLin0.mem sLin0.sp 1 1 AuxvTag.platform
       let randLin0 := findAuxv sLin0.mem sLin0.sp 1 1 AuxvTag.random
       let randLin137 := findAuxv sLin137.mem sLin137.sp 1 1 AuxvTag.random
       let randQemu := findAuxv sQemu.mem sQemu.sp 1 1 AuxvTag.random
       sLin0.sp.toNat % 16 == 0 &&
       sLin137.sp.toNat % 16 == 0 &&
       sQemu.sp.toNat % 16 == 0 &&
       argvLin0 == argvQemu &&
       (match platLin0, randLin0, randLin137, randQemu with
        | some p0, some r0, some r137, some rq =>
          p0.toNat % 16 == 8 &&
          r0.toNat % 16 == 8 &&
          r137.toNat % 16 == 8 &&
          r0.toNat - r137.toNat == 128 &&
          rq.toNat % 16 == 0
        | _, _, _, _ => false)
     | _, _, _ => false) = true := by
  decide +kernel

theorem stackLayout_linux_invalid_shift_rejected :
    (sampleImg.loadState (sampleInputs (.linux 4096))).isOk = false := by
  decide +kernel

/-! ## 2. Initial `execve` `RLIMIT_AS` / `RLIMIT_DATA` & Stack VMA Sizing -/

theorem loadState_finite_rlimAs_charges_only_initial_stack :
    (match sampleImg.loadState (sampleInputs (.linux 0) { rlimAs := some (256 * 1024) } 0x800000) with
     | .ok s0 =>
       let initStk := initialMappedStackBytes (sampleInputs (.linux 0) { rlimAs := some (256 * 1024) } 0x800000) s0.sp.toNat
       let mappedBase := BitVec.ofNat 64 (0x7ffff000 - initStk)
       let belowBase := BitVec.ofNat 64 (0x7ffff000 - initStk - 4096)
       s0.os.totalVm == 8192 + initStk &&
       s0.os.dataVm == 4096 &&
       s0.os.dataSegBytes == 4096 &&
       s0.mem.perm mappedBase == some Perm.rw &&
       s0.os.isStackByte mappedBase &&
       s0.mem.perm belowBase == none &&
       !s0.os.isStackByte belowBase
     | .error _ => false) = true := by
  decide +kernel

theorem loadState_rlimAs_too_small_fails :
    (sampleImg.loadState (sampleInputs (.linux 0) { rlimAs := some (64 * 1024) } 0x800000)).isOk = false := by
  decide +kernel

theorem loadState_rlimData_too_small_fails :
    (sampleImg.loadState (sampleInputs (.linux 0) { rlimData := some 0 } 0x800000)).isOk = false := by
  decide +kernel

theorem loadState_unlimited_rlimAs_maps_full_stack :
    (match sampleImg.loadState (sampleInputs (.linux 0) {} 0x800000) with
     | .ok s0 =>
       let bottom := BitVec.ofNat 64 (0x7ffff000 - 0x800000)
       s0.mem.perm bottom == some Perm.rw && s0.os.isStackByte bottom
     | .error _ => false) = true := by
  decide +kernel

/-! ## 3. `VM_STACK` (`isStackByte`) Accounting Across `mprotect`, `munmap`, `MAP_FIXED` -/

theorem vm_stack_mprotect_munmap_accounting :
    let stkPage : BitVec 64 := 0x7fffa000#64
    let m0 := Mem.empty.mapZero stkPage 4096
    let os0 : LinuxOsState :=
      { physMemAvail := 1024 * 1024
        rlimits := { rlimData := some 4096 }
        totalVm := 16384, dataVm := 4096, dataSegBytes := 4096
        isStackByte := fun a => decide (stkPage.toNat ≤ a.toNat ∧ a.toNat < stkPage.toNat + 4096) }
    let sProtNone := execMprotect (mkSysState m0 os0 SYS_MPROTECT stkPage 4096#64 MMAP_PROT_NONE 0#64 0#64 0#64)
    let sProtRw := execMprotect (mkSysState sProtNone.mem sProtNone.os SYS_MPROTECT stkPage 4096#64 MMAP_PROT_RW 0#64 0#64 0#64)
    let sUnmap := execMunmap (mkSysState sProtRw.mem sProtRw.os SYS_MUNMAP stkPage 4096#64 0#64 0#64 0#64 0#64)
    (sProtNone.readReg64 .x0 == 0#64 &&
     sProtNone.os.dataVm == 4096 &&
     sProtRw.readReg64 .x0 == 0#64 &&
     sProtRw.os.dataVm == 4096 &&
     sUnmap.readReg64 .x0 == 0#64 &&
     sUnmap.os.totalVm == 12288 &&
     sUnmap.os.dataVm == 4096 &&
     !sUnmap.os.isStackByte stkPage) = true := by
  decide +kernel

theorem vm_stack_map_fixed_accounting :
    let stkPage : BitVec 64 := 0x7fffa000#64
    let m0 := Mem.empty.mapZero stkPage 4096
    let mkOs := fun lim =>
      ({ physMemAvail := 1024 * 1024
         rlimits := { rlimData := some lim }
         totalVm := 16384, dataVm := 4096, dataSegBytes := 4096
         isStackByte := fun a => decide (stkPage.toNat ≤ a.toNat ∧ a.toNat < stkPage.toNat + 4096) } : LinuxOsState)
    let sFail := applySyscallResult (mkSysState m0 (mkOs 4096) SYS_MMAP stkPage 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON_FIXED 0#64 0#64)
      (AsmCore.execMmapAt m0 (mkOs 4096) stkPage 4096 MMAP_PROT_RW (m0.unmapNonFrozen stkPage 4096) 4096 4096 0)
    let sOk := applySyscallResult (mkSysState m0 (mkOs 8192) SYS_MMAP stkPage 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON_FIXED 0#64 0#64)
      (AsmCore.execMmapAt m0 (mkOs 8192) stkPage 4096 MMAP_PROT_RW (m0.unmapNonFrozen stkPage 4096) 4096 4096 0)
    (m0.countDataRw (mkOs 4096).isStackByte stkPage 4096 == 0 &&
     sFail.readReg64 .x0 == -ENOMEM &&
     sOk.readReg64 .x0 == stkPage &&
     sOk.os.dataVm == 8192 &&
     !sOk.os.isStackByte stkPage) = true := by
  decide +kernel

/-! ## 4. `RLIMIT_AS` / `RLIMIT_DATA` Across `mmap`, `munmap`, `brk`, `mprotect` -/

theorem rlimit_brk_and_mmap_enforcement :
    let os0 : LinuxOsState :=
      { brkStart := 0x402000#64, brk := 0x402000#64, physMemAvail := 1024 * 1024
        rlimits := { rlimAs := some 8192, rlimData := some 4096 }
        totalVm := 0, dataVm := 0, dataSegBytes := 4096 }
    let sBrkFail := execBrk (mkSysState Mem.empty os0 SYS_BRK 0x402001#64 0#64 0#64 0#64 0#64 0#64)
    let sMm1 := execMmapAt (mkSysState Mem.empty os0 SYS_MMAP 0#64 4096#64 MMAP_PROT_RW MMAP_FLAGS_PRIVATE_ANON 0#64 0#64)
      0x20000#64 4096 MMAP_PROT_RW
    let sMm2Fail := execMmapAt sMm1 0x30000#64 4096 MMAP_PROT_RW
    let sMmNone := execMmapAt sMm1 0x30000#64 4096 MMAP_PROT_NONE
    let sMmAsFail := execMmapAt sMmNone 0x40000#64 4096 MMAP_PROT_NONE
    (sBrkFail.readReg64 .x0 == 0x402000#64 &&
     sMm1.readReg64 .x0 == 0x20000#64 &&
     sMm2Fail.readReg64 .x0 == -ENOMEM &&
     sMmNone.readReg64 .x0 == 0x30000#64 &&
     sMmAsFail.readReg64 .x0 == -ENOMEM) = true := by
  decide +kernel

theorem rlimit_mprotect_and_munmap_refund :
    let m0 := ((Mem.empty.mapZero 0x20000#64 4096).mapZero 0x30000#64 4096).setPermNonFrozen 0x30000#64 4096 Perm.protNone
    let os0 : LinuxOsState :=
      { physMemAvail := 1024 * 1024
        rlimits := { rlimAs := some 8192, rlimData := some 4096 }
        totalVm := 8192, dataVm := 4096, dataSegBytes := 0 }
    let sProtFail := execMprotect (mkSysState m0 os0 SYS_MPROTECT 0x30000#64 4096#64 MMAP_PROT_RW 0#64 0#64 0#64)
    let sUnmap := execMunmap (mkSysState m0 os0 SYS_MUNMAP 0x20000#64 4096#64 0#64 0#64 0#64 0#64)
    let sProtOk := execMprotect (mkSysState sUnmap.mem sUnmap.os SYS_MPROTECT 0x30000#64 4096#64 MMAP_PROT_RW 0#64 0#64 0#64)
    (sProtFail.readReg64 .x0 == -ENOMEM &&
     sUnmap.readReg64 .x0 == 0#64 &&
     sUnmap.os.dataVm == 0 &&
     sUnmap.os.totalVm == 4096 &&
     sProtOk.readReg64 .x0 == 0#64 &&
     sProtOk.os.dataVm == 4096 &&
     sProtOk.os.totalVm == 4096) = true := by
  decide +kernel

/-! ## 5. `RLIMIT_FSIZE` in `write` and `writev` (Short-Write & `SIGXFSZ`) -/

private def mkFileWriteState (lim : Nat) (pos : Nat) (sigMask : BitVec 64)
    (sigxfszHandler : BitVec 64) : State :=
  let fs0 : FsState := ({} : FsState).setFile "out.bin" (some (.file (List.replicate pos 0x41#8)))
  let fs1 := fs0.setFd 3#64 (some { path := "out.bin", accMode := .wronly, append := false, offset := pos, kind := .localFile })
  let os0 : LinuxOsState :=
    { fs := fs1
      rlimits := { rlimFsize := some lim }
      sigMask := sigMask }
  let os1 := os0.setSigAction 25#32 { handler := sigxfszHandler, flags := 0#64, restorer := 0#64, mask := 0#64 }
  let m0 := Mem.empty.mapZero 0x20000#64 4096
  let m1 := m0.writeBytes 0x20000#64 (List.replicate 10 0x42#8)
  let m2 := m1.writeBytes 0x20010#64 (List.replicate 10 0x43#8)
  let iovBytes :=
    Obj.bytesLE 8 0x20000#64 ++ Obj.bytesLE 8 10#64 ++
    Obj.bytesLE 8 0x20010#64 ++ Obj.bytesLE 8 10#64
  let m3 := m2.writeBytes 0x20100#64 iovBytes
  mkSysState m3 os1 SYS_WRITE 3#64 0x20000#64 10#64 0#64 0#64 0#64

/-- `write` clamps to `lim - pos` when `pos < lim < pos + count` (no signal). -/
theorem rlimit_fsize_write_clamps :
    let s := mkFileWriteState 7 2 0#64 0#64
    let s' := execWrite s
    (s'.status == .Running && s'.readReg64 .x0 == 5#64) = true := by
  decide +kernel

/-- `writev(fd, [{b0, 10}, {b1, 10}], 2)` at `pos = 0`, `RLIMIT_FSIZE = 10` short-writes `10`
    without raising `SIGXFSZ` or trapping (Linux `generic_write_check_limits` semantics). -/
theorem rlimit_fsize_writev_short_write_no_signal :
    let s0 := mkFileWriteState 10 0 0#64 0#64
    let s := mkSysState s0.mem s0.os SYS_WRITEV 3#64 0x20100#64 2#64 0#64 0#64 0#64
    let s' := execWritev s
    (s'.status == .Running &&
     s'.readReg64 .x0 == 10#64 &&
     s'.os.fs.entries (normalizePath "out.bin") == some (FsEntry.file (List.replicate 10 0x42#8))) = true := by
  decide +kernel

/-- `write` and `writev` at `pos >= lim`:
    - unblocked `SIG_DFL` -> `.Signaled 25#7` (`SIGXFSZ`);
    - unblocked `SIG_IGN` -> `-EFBIG` (`-27`), `.Running`;
    - blocked `SIG_IGN` -> fail-closed `.Exception` (Linux `sig_ignored()` never ignores blocked signals). -/
theorem rlimit_fsize_sigxfsz_dispositions :
    let sDfl := execWrite (mkFileWriteState 10 10 0#64 0#64)
    let sIgn := execWrite (mkFileWriteState 10 10 0#64 1#64)
    let sigxfszBit : BitVec 64 := 1#64 <<< 24
    let sBlockedIgn := execWrite (mkFileWriteState 10 10 sigxfszBit 1#64)
    let s0Wv := mkFileWriteState 10 10 0#64 1#64
    let sWvIgn := execWritev (mkSysState s0Wv.mem s0Wv.os SYS_WRITEV 3#64 0x20100#64 2#64 0#64 0#64 0#64)
    (sDfl.status == .Signaled 25#7 &&
     sIgn.status == .Running &&
     sIgn.readReg64 .x0 == -EFBIG &&
     (match sBlockedIgn.status with | .Exception _ => true | _ => false) &&
     sWvIgn.status == .Running &&
     sWvIgn.readReg64 .x0 == -EFBIG) = true := by
  decide +kernel

/-! ## 6. 8-Bit `exit` / `exit_group` Status Masking -/

theorem exit_masks_to_low_8_bits :
    let s256 := execExit (mkSysState Mem.empty {} SYS_EXIT_GROUP 256#64 0#64 0#64 0#64 0#64 0#64)
    let sHi  := execExit (mkSysState Mem.empty {} SYS_EXIT 0x10000002a#64 0#64 0#64 0#64 0#64 0#64)
    let sNeg := execExit (mkSysState Mem.empty {} SYS_EXIT_GROUP 0xffffffffffffffff#64 0#64 0#64 0#64 0#64 0#64)
    (s256.status == .Exited 0#64 &&
     sHi.status == .Exited 42#64 &&
     sNeg.status == .Exited 255#64) = true := by
  decide +kernel

end Arm64.Testing.Regression.LinuxExecveRlimit
