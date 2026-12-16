/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.SyscallFsDefs
public import ProofLib.Core.ModelFsHelpers
import ProofLib.Core.Model
import ProofLib.Core.ModelOracleSyscallsCore
import ProofLib.Core.ModelInteractiveSyscallsCore

/-!
# Raw Non-Deterministic, `fcntl`, `fstat`, & `lseek` Syscall Soundness (`ProofLib.Core.ModelOracleSyscalls`)

- **Layer / Role**: Internal engine syscall model (`ProofLib:Proof`, imported **privately** by
  `ProofLib.Logic.Core` with zero `Iris` or `Model` leakage into public `ProofLib.Logic`).
- **Purpose**: Wraps the architecture-neutral `LinuxSyscallStep` rules in
  `ProofLib.Core.ModelOracleSyscallsCore` into AArch64 `RawStepAt4` soundness theorems against
  `Syscall.standard` for non-deterministic syscalls (`SYS_getrandom`, `SYS_clock_gettime`) and
  descriptor-control / metadata / seek syscalls (`SYS_fcntl`, `SYS_fstat`, `SYS_lseek`).
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace AtomSep

open Arm64 Arm64.Process

/-! ## 1. `SYS_getrandom` (`278`) -/

/-- `SYS_getrandom` (`278`) with `0 < rb.x1.toNat ≤ MAX_RW_COUNT` into uninitialized
    `fragPtsToUninit rb.x0 rb.x1.toNat`, non-deterministically writing `rb.x1.toNat` bytes
    and returning `rb.x1` in `x0`. -/
theorem step_sys_getrandom_uninit_raw {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_GETRANDOM)
    (hflags_mask : rb.x2.truncate 32 &&& ~~~GRND_KNOWN_MASK = 0#32)
    (hflags_excl :
      rb.x2.truncate 32 &&& (GRND_RANDOM ||| GRND_INSECURE) ≠ (GRND_RANDOM ||| GRND_INSECURE))
    (hcount : rb.x1.toNat ≤ MAX_RW_COUNT)
    (hpos : 0 < rb.x1.toNat := by omega) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit rb.x0 rb.x1.toNat))
      iprop(∃ bytes : List (BitVec 8), ⌜bytes.length = rb.x1.toNat⌝ ∗
            ownFrag (fragRegs { rb with x0 := rb.x1 }) ∗
            ownFrag (fragPtsTo rb.x0 (.own 1) bytes)) := by
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_fragPtsToUninit, ownFrag_op]; exact .rfl)
    hnr (fun _ _ hx8 hs' => (syscall_standard_of_find hx8 rfl).mp hs')
    (linuxStep_getrandom_uninit hflags_mask hflags_excl hcount hpos)
    (by rintro ret fPost ⟨rfl, bytes, hlen, rfl⟩
        refine Iris.BI.exists_intro_trans bytes (pure_sep_intro_l hlen ?_)
        simp only [ofLinux_fragPtsTo, ownFrag_op]; exact .rfl)

/-- `SYS_getrandom` (`278`) with `0 < rb.x1.toNat ≤ MAX_RW_COUNT` overwriting initialized
    `fragPtsTo rb.x0 (.own 1) oldBytes`. -/
theorem step_sys_getrandom_raw {pc : BitVec 64} {rb : MachineRegs}
    {oldBytes : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_GETRANDOM)
    (hflags_mask : rb.x2.truncate 32 &&& ~~~GRND_KNOWN_MASK = 0#32)
    (hflags_excl :
      rb.x2.truncate 32 &&& (GRND_RANDOM ||| GRND_INSECURE) ≠ (GRND_RANDOM ||| GRND_INSECURE))
    (hcount : rb.x1.toNat ≤ MAX_RW_COUNT) (hlen : oldBytes.length = rb.x1.toNat)
    (hpos : 0 < rb.x1.toNat := by omega) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo rb.x0 (.own 1) oldBytes))
      iprop(∃ bytes : List (BitVec 8), ⌜bytes.length = rb.x1.toNat⌝ ∗
            ownFrag (fragRegs { rb with x0 := rb.x1 }) ∗
            ownFrag (fragPtsTo rb.x0 (.own 1) bytes)) := by
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_fragPtsTo, ownFrag_op]; exact .rfl)
    hnr (fun _ _ hx8 hs' => (syscall_standard_of_find hx8 rfl).mp hs')
    (linuxStep_getrandom hflags_mask hflags_excl hcount hlen hpos)
    (by rintro ret fPost ⟨rfl, bytes, hlen', rfl⟩
        refine Iris.BI.exists_intro_trans bytes (pure_sep_intro_l hlen' ?_)
        simp only [ofLinux_fragPtsTo, ownFrag_op]; exact .rfl)

/-- `SYS_getrandom` (`278`) with `count = 0` (`rb.x1 = 0#64`) and `rb.x0.toNat ≤ USER_VA_LIMIT`,
    returning `0#64` in `x0` without touching memory. -/
theorem step_sys_getrandom_zero_raw {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_GETRANDOM)
    (hflags_mask : rb.x2.truncate 32 &&& ~~~GRND_KNOWN_MASK = 0#32)
    (hflags_excl :
      rb.x2.truncate 32 &&& (GRND_RANDOM ||| GRND_INSECURE) ≠ (GRND_RANDOM ||| GRND_INSECURE))
    (hcount0 : rb.x1 = 0#64)
    (hva : rb.x0.toNat ≤ USER_VA_LIMIT := by omega) :
    RawStepAt4 0xd4000001#32 pc
      (ownFrag (fragRegs rb))
      (ownFrag (fragRegs { rb with x0 := 0#64 })) := by
  refine rawStepAt4_of_linuxSyscallStep_eq (fPre := {}) halign
    (by simp only [ofLinux_unit, ownFrag_op, ownFrag_unit]; exact Iris.BI.sep_emp.mpr)
    hnr (fun _ _ hx8 hs' => (syscall_standard_of_find hx8 rfl).mp hs')
    (linuxStep_getrandom_zero hflags_mask hflags_excl hcount0 hva)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_unit, ownFrag_op, ownFrag_unit]
        exact Iris.BI.sep_emp.mp)

/-! ## 2. `SYS_clock_gettime` (`113`) -/

/-- `SYS_clock_gettime` (`113`) into uninitialized `fragPtsToUninit rb.x1 16` for valid static
    POSIX clock IDs `0..7` (`W0`), non-deterministically writing an encoded `Timespec`
    and returning `0#64` in `x0`. -/
theorem step_sys_clock_gettime_uninit_raw {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_CLOCK_GETTIME)
    (hclk : (rb.x0.truncate 32).toNat ≤ 7) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit rb.x1 16))
      iprop(∃ ts : Timespec, ownFrag (fragRegs { rb with x0 := 0#64 }) ∗
            ownFrag (fragPtsTo rb.x1 (.own 1) (encodeTimespec ts))) := by
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_fragPtsToUninit, ownFrag_op]; exact .rfl)
    hnr (fun _ _ hx8 hs' => (syscall_standard_of_find hx8 rfl).mp hs')
    (linuxStep_clock_gettime_uninit hclk)
    (by rintro ret fPost ⟨rfl, ts, rfl⟩
        refine Iris.BI.exists_intro_trans ts ?_
        simp only [ofLinux_fragPtsTo, ownFrag_op]; exact .rfl)

/-- `SYS_clock_gettime` (`113`) overwriting initialized 16-byte `fragPtsTo rb.x1 (.own 1) oldBytes`. -/
theorem step_sys_clock_gettime_raw {pc : BitVec 64} {rb : MachineRegs}
    {oldBytes : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_CLOCK_GETTIME)
    (hclk : (rb.x0.truncate 32).toNat ≤ 7) (hlen : oldBytes.length = 16) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsTo rb.x1 (.own 1) oldBytes))
      iprop(∃ ts : Timespec, ownFrag (fragRegs { rb with x0 := 0#64 }) ∗
            ownFrag (fragPtsTo rb.x1 (.own 1) (encodeTimespec ts))) := by
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_fragPtsTo, ownFrag_op]; exact .rfl)
    hnr (fun _ _ hx8 hs' => (syscall_standard_of_find hx8 rfl).mp hs')
    (linuxStep_clock_gettime hclk hlen)
    (by rintro ret fPost ⟨rfl, ts, rfl⟩
        refine Iris.BI.exists_intro_trans ts ?_
        simp only [ofLinux_fragPtsTo, ownFrag_op]; exact .rfl)

/-! ## 3. `SYS_fcntl` (`25`) -/

/-- `SYS_fcntl` (`25`) with `cmd = F_GETFD` (`1`) on an open `.localFile` or `.localDir` descriptor,
    preserving `fragFdOwn fd dq desc` for any fraction `dq` and returning `FD_CLOEXEC` (`0`/`1`). -/
theorem step_sys_fcntl_getfd_raw {pc : BitVec 64} {rb : MachineRegs}
    {fd : BitVec 64} {dq : Iris.DFrac} {desc : FdEntry}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_FCNTL)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_pos : 0 < fd.toNat) (hfd_lt : fd.toNat < 2 ^ 31)
    (hcmd : rb.x1.truncate 32 = F_GETFD_W32)
    (hkind : desc.kind = .localFile ∨ desc.kind = .localDir) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragFdOwn fd dq desc))
      iprop(ownFrag (fragRegs { rb with x0 := if desc.cloexec then 1#64 else 0#64 }) ∗
            ownFrag (fragFdOwn fd dq desc)) := by
  have _ := hfd_pos
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_fragFdOwn, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_fcntl_getfd hfd hfd_lt hcmd (hkind.elim Or.inl (fun h => Or.inr (Or.inl h))))
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_fragFdOwn, ownFrag_op]; exact .rfl)

/-- `SYS_fcntl` (`25`) with `cmd = F_SETFD` (`2`) on an open `.localFile` or `.localDir` descriptor,
    updating `cloexec := (rb.x2 &&& 1#64) != 0#64` and returning `0#64` in `x0`. -/
theorem step_sys_fcntl_setfd_raw {pc : BitVec 64} {rb : MachineRegs}
    {fd : BitVec 64} {desc : FdEntry}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_FCNTL)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_pos : 0 < fd.toNat) (hfd_lt : fd.toNat < 2 ^ 31)
    (hcmd : rb.x1.truncate 32 = F_SETFD_W32)
    (hkind : desc.kind = .localFile ∨ desc.kind = .localDir) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragFdOwn fd (.own 1) desc))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗
            ownFrag (fragFdOwn fd (.own 1) { desc with cloexec := (rb.x2 &&& 1#64) != 0#64 })) := by
  have _ := hfd_pos
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_fragFdOwn, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_fcntl_setfd hfd hfd_lt hcmd (hkind.elim Or.inl (fun h => Or.inr (Or.inl h))))
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_fragFdOwn, ownFrag_op]; exact .rfl)

/-- `SYS_fcntl` (`25`) with `cmd = F_GETFL` (`3`) on an open `.localFile` or `.localDir`
    descriptor (`fd ≠ 0#64`), preserving `fragFdOwn fd dq desc` for any fraction `dq`
    and returning `AsmCore.fdStatusFlags arm64Abi desc` in `x0`. -/
theorem step_sys_fcntl_getfl_raw {pc : BitVec 64} {rb : MachineRegs}
    {fd : BitVec 64} {dq : Iris.DFrac} {desc : FdEntry}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_FCNTL)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hcmd : rb.x1.truncate 32 = AsmCore.F_GETFL_W32)
    (hkind : desc.kind = .localFile ∨ desc.kind = .localDir) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragFdOwn fd dq desc))
      iprop(ownFrag (fragRegs { rb with x0 := AsmCore.fdStatusFlags arm64Abi desc }) ∗
            ownFrag (fragFdOwn fd dq desc)) := by
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_fragFdOwn, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_fcntl_getfl hfd hfd_lt hcmd hkind)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_fragFdOwn, ownFrag_op]; exact .rfl)

/-- `SYS_fcntl` (`25`) with `cmd = F_GETFL` (`3`) on an open `.stdio` descriptor (`fd ≠ 0#64`),
    preserving `fragFdOwn fd dq desc` and returning a non-negative 32-bit status flags word
    (`ret.toNat < 2 ^ 31` and `(ret.truncate 32).msb = false`) in `x0`. -/
theorem step_sys_fcntl_getfl_stdio_fd_raw {pc : BitVec 64} {rb : MachineRegs}
    {fd : BitVec 64} {dq : Iris.DFrac} {desc : FdEntry}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_FCNTL)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hcmd : rb.x1.truncate 32 = AsmCore.F_GETFL_W32)
    (hkind : desc.kind = .stdio) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragFdOwn fd dq desc))
      iprop(∃ ret : BitVec 64, ⌜ret.toNat < 2 ^ 31 ∧ (ret.truncate 32).msb = false⌝ ∗
            ownFrag (fragRegs { rb with x0 := ret }) ∗ ownFrag (fragFdOwn fd dq desc)) := by
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_fragFdOwn, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_fcntl_getfl_stdio_fd hfd hfd_lt hcmd hkind (by decide))
    (by rintro ret fPost ⟨hlt, hmsb, rfl⟩
        simp only [ofLinux_fragFdOwn, ownFrag_op]
        exact Iris.BI.exists_intro_trans ret
          (Iris.BI.emp_sep.mpr.trans (Iris.BI.sep_mono (Iris.BI.pure_intro ⟨hlt, hmsb⟩) .rfl)))

/-- `SYS_fcntl` (`25`) with `cmd = F_GETFL` (`3`) on open interactive `stdin` (`W0 = 0`),
    preserving `fragStdinInteractive` and returning a non-negative 32-bit status flags word in `x0`. -/
theorem step_sys_fcntl_getfl_stdio_raw {pc : BitVec 64} {rb : MachineRegs}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {allBytes : Option (List (BitVec 8))}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_FCNTL)
    (hfd : rb.x0.truncate 32 = 0#32)
    (hopen : (closed &&& 1#3) = 0#3 := by decide)
    (hcmd : rb.x1.truncate 32 = AsmCore.F_GETFL_W32) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗
            ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes))
      iprop(∃ ret : BitVec 64, ⌜ret.toNat < 2 ^ 31 ∧ (ret.truncate 32).msb = false⌝ ∗
            ownFrag (fragRegs { rb with x0 := ret }) ∗
            ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes)) := by
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_fragStdinInteractive, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_fcntl_getfl_stdin hfd hopen hcmd (by decide))
    (by rintro ret fPost ⟨hlt, hmsb, rfl⟩
        simp only [ofLinux_fragStdinInteractive, ownFrag_op]
        exact Iris.BI.exists_intro_trans ret
          (Iris.BI.emp_sep.mpr.trans (Iris.BI.sep_mono (Iris.BI.pure_intro ⟨hlt, hmsb⟩) .rfl)))

/-- `SYS_fcntl` (`25`) with `cmd = F_GETFL` (`3`) on open interactive `.pipe` `stdin` (`W0 = 0`),
    preserving `fragStdinInteractive` and returning exact `0#64` in `x0`. -/
theorem step_sys_fcntl_getfl_stdio_pipe_raw {pc : BitVec 64} {rb : MachineRegs}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kOut kErr : StdioKind} {closed : BitVec 3} {allBytes : Option (List (BitVec 8))}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_FCNTL)
    (hfd : rb.x0.truncate 32 = 0#32)
    (hopen : (closed &&& 1#3) = 0#3 := by decide)
    (hcmd : rb.x1.truncate 32 = AsmCore.F_GETFL_W32) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗
            ownFrag (fragStdinInteractive pos avail queue .pipe kOut kErr closed allBytes))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗
            ownFrag (fragStdinInteractive pos avail queue .pipe kOut kErr closed allBytes)) := by
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_fragStdinInteractive, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_fcntl_getfl_stdin_pipe hfd hopen hcmd)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_fragStdinInteractive, ownFrag_op]; exact .rfl)

/-- `SYS_fcntl` (`25`) on a negative 32-bit descriptor (`W0 <s 0`), returning `-EBADF` in `x0`. -/
theorem step_sys_fcntl_neg_ebadf_raw {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_FCNTL)
    (hneg : (rb.x0.truncate 32).slt 0#32 = true) :
    RawStepAt4 0xd4000001#32 pc
      (ownFrag (fragRegs rb)) (ownFrag (fragRegs { rb with x0 := -EBADF })) := by
  refine rawStepAt4_of_linuxSyscallStep_eq (fPre := {}) halign
    (by simp only [ofLinux_unit, ownFrag_op, ownFrag_unit]; exact Iris.BI.sep_emp.mpr)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_fcntl_neg_ebadf hneg)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_unit, ownFrag_op, ownFrag_unit]
        exact Iris.BI.sep_emp.mp)

/-! ## 4. `SYS_fstat` (`80`) -/

/-- `SYS_fstat` (`80`) on an open `.localFile` or `.localDir` descriptor (`fd ≠ 0#64`) into
    uninitialized `fragPtsToUninit rb.x1 128`, writing `encodeLinuxStat entry` (where `.localDir`
    synthesizes `FsEntry.dir` and `.localFile` reads `entries`) and returning `0#64`
    (note: `execFstat` intentionally fails closed on `.stdio` descriptors). -/
theorem step_sys_fstat_file_uninit_raw {pc : BitVec 64} {rb : MachineRegs}
    {fd : BitVec 64} {dqFd dqFs : Iris.DFrac} {desc : FdEntry}
    {entries : FsPath → Option FsEntry}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_FSTAT)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_pos : 0 < fd.toNat) (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localFile ∨ desc.kind = .localDir) :
    let entry :=
      if desc.kind == .localDir then FsEntry.dir
      else (({ entries := entries } : FsState).files desc.path).getD (.file [])
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragFdOwn fd dqFd desc) ∗
            ownFrag (fragFsEntries dqFs entries) ∗ ownFrag (fragPtsToUninit rb.x1 128))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗ ownFrag (fragFdOwn fd dqFd desc) ∗
            ownFrag (fragFsEntries dqFs entries) ∗
            ownFrag (fragPtsTo rb.x1 (.own 1) (encodeLinuxStat entry))) := by
  have _ := hfd_pos
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragFdOwn, ofLinux_fragFsEntries,
          ofLinux_fragPtsToUninit, ownFrag_op]
        exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_fstat_file_uninit hfd hfd_lt hkind)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragFdOwn, ofLinux_fragFsEntries,
          ofLinux_fragPtsTo, ownFrag_op]
        exact .rfl)

/-- `SYS_fstat` (`80`) overwriting initialized 128-byte `fragPtsTo rb.x1 (.own 1) oldBytes`. -/
theorem step_sys_fstat_file_raw {pc : BitVec 64} {rb : MachineRegs}
    {fd : BitVec 64} {dqFd dqFs : Iris.DFrac} {desc : FdEntry}
    {entries : FsPath → Option FsEntry} {oldBytes : List (BitVec 8)}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_FSTAT)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_pos : 0 < fd.toNat) (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localFile ∨ desc.kind = .localDir) (hlen : oldBytes.length = 128) :
    let entry :=
      if desc.kind == .localDir then FsEntry.dir
      else (({ entries := entries } : FsState).files desc.path).getD (.file [])
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragFdOwn fd dqFd desc) ∗
            ownFrag (fragFsEntries dqFs entries) ∗ ownFrag (fragPtsTo rb.x1 (.own 1) oldBytes))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗ ownFrag (fragFdOwn fd dqFd desc) ∗
            ownFrag (fragFsEntries dqFs entries) ∗
            ownFrag (fragPtsTo rb.x1 (.own 1) (encodeLinuxStat entry))) := by
  have _ := hfd_pos
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragFdOwn, ofLinux_fragFsEntries,
          ofLinux_fragPtsTo, ownFrag_op]
        exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_fstat_file hfd hfd_lt hkind hlen)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragFdOwn, ofLinux_fragFsEntries,
          ofLinux_fragPtsTo, ownFrag_op]
        exact .rfl)

/-- `SYS_fstat` (`80`) on a negative 32-bit descriptor (`W0 <s 0`), returning `-EBADF` in `x0`. -/
theorem step_sys_fstat_neg_ebadf_raw {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_FSTAT)
    (hneg : (rb.x0.truncate 32).slt 0#32 = true) :
    RawStepAt4 0xd4000001#32 pc
      (ownFrag (fragRegs rb)) (ownFrag (fragRegs { rb with x0 := -EBADF })) := by
  refine rawStepAt4_of_linuxSyscallStep_eq (fPre := {}) halign
    (by simp only [ofLinux_unit, ownFrag_op, ownFrag_unit]; exact Iris.BI.sep_emp.mpr)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_fstat_neg_ebadf hneg)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_unit, ownFrag_op, ownFrag_unit]
        exact Iris.BI.sep_emp.mp)

/-! ## 5. `SYS_lseek` (`62`) -/

/-- `SYS_lseek` (`62`) with `whence = SEEK_SET` (`0`) on an open `.localFile` descriptor,
    setting `offset := rb.x1.toNat` (`rb.x1.toNat < FS_SAFE_MAX_FILESIZE`) without requiring
    `fragFsEntries`. -/
theorem step_sys_lseek_set_raw {pc : BitVec 64} {rb : MachineRegs}
    {fd : BitVec 64} {desc : FdEntry}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_LSEEK)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_pos : 0 < fd.toNat) (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localFile) (hwhence : rb.x2.truncate 32 = SEEK_SET_W32)
    (hoff : rb.x1.toNat < FS_SAFE_MAX_FILESIZE) :
    let newPos := rb.x1.toNat
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragFdOwn fd (.own 1) desc))
      iprop(ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 newPos }) ∗
            ownFrag (fragFdOwn fd (.own 1) { desc with offset := newPos })) := by
  have _ := hfd_pos
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_fragFdOwn, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_lseek_set hfd hfd_lt hkind hwhence hoff)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_fragFdOwn, ownFrag_op]; exact .rfl)

/-- `SYS_lseek` (`62`) with `whence = SEEK_CUR` (`1`) on an open `.localFile` descriptor,
    updating `offset := ((desc.offset : Int) + rb.x1.toInt).toNat` below `FS_SAFE_MAX_FILESIZE`
    without requiring `fragFsEntries`. -/
theorem step_sys_lseek_cur_raw {pc : BitVec 64} {rb : MachineRegs}
    {fd : BitVec 64} {desc : FdEntry}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_LSEEK)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_pos : 0 < fd.toNat) (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localFile) (hwhence : rb.x2.truncate 32 = SEEK_CUR_W32)
    (hnew_nonneg : 0 ≤ (desc.offset : Int) + rb.x1.toInt)
    (hnew_lt : (desc.offset : Int) + rb.x1.toInt < (FS_SAFE_MAX_FILESIZE : Int)) :
    let newPos := ((desc.offset : Int) + rb.x1.toInt).toNat
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragFdOwn fd (.own 1) desc))
      iprop(ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 newPos }) ∗
            ownFrag (fragFdOwn fd (.own 1) { desc with offset := newPos })) := by
  have _ := hfd_pos
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_fragFdOwn, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_lseek_cur hfd hfd_lt hkind hwhence hnew_nonneg hnew_lt)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_fragFdOwn, ownFrag_op]; exact .rfl)

/-- Unified `SYS_lseek` (`62`) on an open `.localFile` descriptor across `SEEK_SET` (`0`),
    `SEEK_CUR` (`1`), and `SEEK_END` (`2`) below `FS_SAFE_MAX_FILESIZE`, updating
    `offset := ((base : Int) + rb.x1.toInt).toNat` and returning `BitVec.ofNat 64 newPos` in `x0`
    (note: `execLseek` intentionally fails closed with `.Exception` on
    `SEEK_END`/`SEEK_DATA`/`SEEK_HOLE` on `.localDir`, in-bounds `SEEK_DATA`/`SEEK_HOLE`,
    unmodeled descriptor kinds, and offsets `≥ FS_SAFE_MAX_FILESIZE`). -/
theorem step_sys_lseek_file_raw {pc : BitVec 64} {rb : MachineRegs}
    {fd : BitVec 64} {dqFs : Iris.DFrac} {desc : FdEntry}
    {entries : FsPath → Option FsEntry} {base : Nat}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_LSEEK)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_pos : 0 < fd.toNat) (hfd_lt : fd.toNat < 2 ^ 31) (hkind : desc.kind = .localFile)
    (hbase : lseekBaseOffset entries desc (rb.x2.truncate 32) = some base)
    (hnew_nonneg : 0 ≤ (base : Int) + rb.x1.toInt)
    (hnew_lt : (base : Int) + rb.x1.toInt < (FS_SAFE_MAX_FILESIZE : Int)) :
    let newPos := ((base : Int) + rb.x1.toInt).toNat
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragFdOwn fd (.own 1) desc) ∗
            ownFrag (fragFsEntries dqFs entries))
      iprop(ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 newPos }) ∗
            ownFrag (fragFdOwn fd (.own 1) { desc with offset := newPos }) ∗
            ownFrag (fragFsEntries dqFs entries)) := by
  have _ := hfd_pos
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragFdOwn, ofLinux_fragFsEntries, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_lseek_file hfd hfd_lt hkind hbase hnew_nonneg hnew_lt)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragFdOwn, ofLinux_fragFsEntries, ownFrag_op]; exact .rfl)

/-- `SYS_lseek` (`62`) with `whence = SEEK_END` (`2`) on an open `.localFile` descriptor,
    updating `offset := ((fileLen : Int) + rb.x1.toInt).toNat` below `FS_SAFE_MAX_FILESIZE`
    against `fragFsEntries dqFs entries`. -/
theorem step_sys_lseek_end_raw {pc : BitVec 64} {rb : MachineRegs}
    {fd : BitVec 64} {dqFs : Iris.DFrac} {desc : FdEntry} {entries : FsPath → Option FsEntry}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_LSEEK)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_pos : 0 < fd.toNat) (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localFile) (hwhence : rb.x2.truncate 32 = SEEK_END_W32)
    (hnew_nonneg :
      0 ≤ ((({ entries := entries } : FsState).fileBytes desc.path).length : Int) + rb.x1.toInt)
    (hnew_lt :
      ((({ entries := entries } : FsState).fileBytes desc.path).length : Int) + rb.x1.toInt <
        (FS_SAFE_MAX_FILESIZE : Int)) :
    let fileLen := (({ entries := entries } : FsState).fileBytes desc.path).length
    let newPos := ((fileLen : Int) + rb.x1.toInt).toNat
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragFdOwn fd (.own 1) desc) ∗
            ownFrag (fragFsEntries dqFs entries))
      iprop(ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 newPos }) ∗
            ownFrag (fragFdOwn fd (.own 1) { desc with offset := newPos }) ∗
            ownFrag (fragFsEntries dqFs entries)) := by
  have _ := hfd_pos
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragFdOwn, ofLinux_fragFsEntries, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_lseek_end hfd hfd_lt hkind hwhence hnew_nonneg hnew_lt)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragFdOwn, ofLinux_fragFsEntries, ownFrag_op]; exact .rfl)

/-- `SYS_lseek` (`62`) on a negative 32-bit descriptor (`W0 <s 0`), returning `-EBADF` in `x0`. -/
theorem step_sys_lseek_neg_ebadf_raw {pc : BitVec 64} {rb : MachineRegs}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_LSEEK)
    (hneg : (rb.x0.truncate 32).slt 0#32 = true) :
    RawStepAt4 0xd4000001#32 pc
      (ownFrag (fragRegs rb)) (ownFrag (fragRegs { rb with x0 := -EBADF })) := by
  refine rawStepAt4_of_linuxSyscallStep_eq (fPre := {}) halign
    (by simp only [ofLinux_unit, ownFrag_op, ownFrag_unit]; exact Iris.BI.sep_emp.mpr)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_lseek_neg_ebadf hneg)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_unit, ownFrag_op, ownFrag_unit]
        exact Iris.BI.sep_emp.mp)

/-- `SYS_lseek` (`62`) with `whence = SEEK_SET` (`0`) on an open `.localDir` descriptor,
    setting `offset := rb.x1.toNat` (`rb.x1.toNat < 2 ^ 63`) without requiring
    `fragFsEntries`. -/
theorem step_sys_lseek_dir_set_raw {pc : BitVec 64} {rb : MachineRegs}
    {fd : BitVec 64} {desc : FdEntry}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_LSEEK)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localDir) (hwhence : rb.x2.truncate 32 = SEEK_SET_W32)
    (hoff : rb.x1.toNat < 2 ^ 63) :
    let newPos := rb.x1.toNat
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragFdOwn fd (.own 1) desc))
      iprop(ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 newPos }) ∗
            ownFrag (fragFdOwn fd (.own 1) { desc with offset := newPos })) := by
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_fragFdOwn, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_lseek_dir_set hfd hfd_lt hkind hwhence hoff)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_fragFdOwn, ownFrag_op]; exact .rfl)

/-- `SYS_lseek` (`62`) with `whence = SEEK_CUR` (`1`) on an open `.localDir` descriptor,
    updating `offset := ((desc.offset : Int) + rb.x1.toInt).toNat` below `2 ^ 63` without
    requiring `fragFsEntries`. -/
theorem step_sys_lseek_dir_cur_raw {pc : BitVec 64} {rb : MachineRegs}
    {fd : BitVec 64} {desc : FdEntry}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_LSEEK)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localDir) (hwhence : rb.x2.truncate 32 = SEEK_CUR_W32)
    (hnew_nonneg : 0 ≤ (desc.offset : Int) + rb.x1.toInt)
    (hnew_lt : (desc.offset : Int) + rb.x1.toInt < 2 ^ 63) :
    let newPos := ((desc.offset : Int) + rb.x1.toInt).toNat
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragFdOwn fd (.own 1) desc))
      iprop(ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 newPos }) ∗
            ownFrag (fragFdOwn fd (.own 1) { desc with offset := newPos })) := by
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_fragFdOwn, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_lseek_dir_cur hfd hfd_lt hkind hwhence hnew_nonneg hnew_lt)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_fragFdOwn, ownFrag_op]; exact .rfl)

/-- `SYS_lseek` (`62`) returning `-EINVAL` on an open `.localDir` descriptor (negative `SEEK_SET`
    offset, negative or `≥ 2^63` `SEEK_CUR` result, or unknown `whence ∉ 0..4`), preserving
    `fragFdOwn fd dq desc` for any fraction `dq`. -/
theorem step_sys_lseek_dir_einval_raw {pc : BitVec 64} {rb : MachineRegs}
    {fd : BitVec 64} {dq : Iris.DFrac} {desc : FdEntry}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_LSEEK)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localDir)
    (hbad :
      (rb.x2.truncate 32 = SEEK_SET_W32 ∧ rb.x1.toInt < 0) ∨
      (rb.x2.truncate 32 = SEEK_CUR_W32 ∧
        ((desc.offset : Int) + rb.x1.toInt < 0 ∨ (desc.offset : Int) + rb.x1.toInt ≥ 2 ^ 63)) ∨
      (rb.x2.truncate 32 ≠ 0#32 ∧ rb.x2.truncate 32 ≠ 1#32 ∧
       rb.x2.truncate 32 ≠ 2#32 ∧ rb.x2.truncate 32 ≠ 3#32 ∧
       rb.x2.truncate 32 ≠ 4#32)) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragFdOwn fd dq desc))
      iprop(ownFrag (fragRegs { rb with x0 := -EINVAL }) ∗
            ownFrag (fragFdOwn fd dq desc)) := by
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_fragFdOwn, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_lseek_dir_einval hfd hfd_lt hkind hbad)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_fragFdOwn, ownFrag_op]; exact .rfl)

/-- `SYS_lseek` (`62`) with `whence = SEEK_SET` (`0`) on an open `.localFile` or `.localDir`
    descriptor, setting `offset := rb.x1.toNat` (`rb.x1.toNat < FS_SAFE_MAX_FILESIZE`). -/
theorem step_sys_lseek_set_or_dir_raw {pc : BitVec 64} {rb : MachineRegs}
    {fd : BitVec 64} {desc : FdEntry}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_LSEEK)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localFile ∨ desc.kind = .localDir)
    (hwhence : rb.x2.truncate 32 = SEEK_SET_W32)
    (hoff : rb.x1.toNat < FS_SAFE_MAX_FILESIZE) :
    let newPos := rb.x1.toNat
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragFdOwn fd (.own 1) desc))
      iprop(ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 newPos }) ∗
            ownFrag (fragFdOwn fd (.own 1) { desc with offset := newPos })) := by
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_fragFdOwn, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_lseek_set_or_dir hfd hfd_lt hkind hwhence hoff)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_fragFdOwn, ownFrag_op]; exact .rfl)

/-- `SYS_lseek` (`62`) with `whence = SEEK_CUR` (`1`) on an open `.localFile` or `.localDir`
    descriptor, updating `offset := ((desc.offset : Int) + rb.x1.toInt).toNat` below
    `FS_SAFE_MAX_FILESIZE`. -/
theorem step_sys_lseek_cur_or_dir_raw {pc : BitVec 64} {rb : MachineRegs}
    {fd : BitVec 64} {desc : FdEntry}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_LSEEK)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .localFile ∨ desc.kind = .localDir)
    (hwhence : rb.x2.truncate 32 = SEEK_CUR_W32)
    (hnew_nonneg : 0 ≤ (desc.offset : Int) + rb.x1.toInt)
    (hnew_lt : (desc.offset : Int) + rb.x1.toInt < (FS_SAFE_MAX_FILESIZE : Int)) :
    let newPos := ((desc.offset : Int) + rb.x1.toInt).toNat
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragFdOwn fd (.own 1) desc))
      iprop(ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 newPos }) ∗
            ownFrag (fragFdOwn fd (.own 1) { desc with offset := newPos })) := by
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_fragFdOwn, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_lseek_cur_or_dir hfd hfd_lt hkind hwhence hnew_nonneg hnew_lt)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_fragFdOwn, ownFrag_op]; exact .rfl)

end AtomSep
