/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Syscalls.Fs.Fcntl
public import AsmCore.Syscalls.Fs.Ioctl
public import AsmCore.Syscalls.Fs.Stat
public import ProofLib.Core.SyscallFsDefs
public import ProofLib.Core.ModelFsHelpers
import ProofLib.Core.ModelInteractiveSyscallsCore
import ProofLib.Core.ModelOracleSyscallsCore
import ProofLib.Core.ModelReadvCore

/-!
# Raw Linux AArch64 Interactive `.stdio` & Vectored `readv` Soundness (`ProofLib.Core.ModelInteractiveSyscalls`)

- **Layer / Role**: Internal engine syscall model (`ProofLib:Proof`, imported privately by `ProofLib.Logic.Core`).
- **Purpose**: Delegates `RawStepAt4` soundness for `SYS_ioctl` (`29`), `SYS_fstat` (`80`),
  `SYS_lseek` (`62`), `SYS_close` (`57`), `SYS_fcntl` (`25`), dup'd `SYS_read` (`63`), and
  2-segment `SYS_readv` (`65`) to `ProofLib.Core.ModelInteractiveSyscallsCore`,
  `ProofLib.Core.ModelOracleSyscallsCore`, and `ProofLib.Core.ModelReadvCore`.
-/

set_option autoImplicit false

public section

local stepindex Nat

namespace AtomSep

open AsmCore Arm64 Arm64.Process

private theorem arm64_encodeStat_file_length_congr (bs1 bs2 : List (BitVec 8))
    (hlen : bs1.length = bs2.length) :
    arm64SyscallEnv.abi.encodeStat (.file bs1) = arm64SyscallEnv.abi.encodeStat (.file bs2) := by
  simp [arm64SyscallEnv, Arm64.arm64Abi, encodeLinuxStat, AsmCore.encodeGenericStat, hlen]

/-! ## 1. `SYS_ioctl` (`29`) on `.stdio` -/

theorem step_sys_ioctl_stdio_non_tty_0_raw {pc : BitVec 64} {rb : MachineRegs}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {allBytes : Option (List (BitVec 8))}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_IOCTL) (hfd : rb.x0.truncate 32 = 0#32)
    (hopen : (closed &&& 1#3) = 0#3 := by decide)
    (hnot_tty : kIn = .pipe ∨ kIn = .regFile)
    (hcmd : isTtyOnlyIoctl (rb.x1.truncate 32) = true) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes))
      iprop(ownFrag (fragRegs { rb with x0 := -ENOTTY }) ∗
        ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes)) := by
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_fragStdinInteractive, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_ioctl_stdio_non_tty_0 hfd hopen hnot_tty hcmd)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_fragStdinInteractive, ownFrag_op]; exact .rfl)

theorem step_sys_ioctl_stdio_tty_winsize_0_raw {pc : BitVec 64} {rb : MachineRegs}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kOut kErr : StdioKind} {closed : BitVec 3} {allBytes : Option (List (BitVec 8))}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_IOCTL) (hfd : rb.x0.truncate 32 = 0#32)
    (hopen : (closed &&& 1#3) = 0#3 := by decide)
    (hcmd : rb.x1.truncate 32 = TIOCGWINSZ_W32) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragStdinInteractive pos avail queue .tty kOut kErr closed allBytes) ∗
        ownFrag (fragPtsToUninit rb.x2 8))
      iprop(∃ w : TtyWinsize, ownFrag (fragRegs { rb with x0 := 0#64 }) ∗
        ownFrag (fragStdinInteractive pos avail queue .tty kOut kErr closed allBytes) ∗
        ownFrag (fragPtsTo rb.x2 (.own 1) w.toBytes)) := by
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragStdinInteractive, ofLinux_fragPtsToUninit, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_ioctl_stdio_tty_winsize_0 hfd hopen hcmd)
    (by rintro ret fPost ⟨w, rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragStdinInteractive, ofLinux_fragPtsTo, ownFrag_op]
        exact Iris.BI.exists_intro_trans w .rfl)

theorem step_sys_ioctl_stdio_tty_tcgets_0_raw {pc : BitVec 64} {rb : MachineRegs}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kOut kErr : StdioKind} {closed : BitVec 3} {allBytes : Option (List (BitVec 8))}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_IOCTL) (hfd : rb.x0.truncate 32 = 0#32)
    (hopen : (closed &&& 1#3) = 0#3 := by decide)
    (hcmd : rb.x1.truncate 32 = TCGETS_W32) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragStdinInteractive pos avail queue .tty kOut kErr closed allBytes) ∗
        ownFrag (fragPtsToUninit rb.x2 36))
      iprop(∃ t : TtyTermios, ownFrag (fragRegs { rb with x0 := 0#64 }) ∗
        ownFrag (fragStdinInteractive pos avail queue .tty kOut kErr closed allBytes) ∗
        ownFrag (fragPtsTo rb.x2 (.own 1) t.toBytes)) := by
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragStdinInteractive, ofLinux_fragPtsToUninit, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_ioctl_stdio_tty_tcgets_0 hfd hopen hcmd)
    (by rintro ret fPost ⟨t, rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragStdinInteractive, ofLinux_fragPtsTo, ownFrag_op]
        exact Iris.BI.exists_intro_trans t .rfl)

theorem step_sys_ioctl_stdio_non_tty_fd_raw {pc : BitVec 64} {rb : MachineRegs}
    {fd : BitVec 64} {dq : Iris.DFrac} {desc : FdEntry}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {allBytes : Option (List (BitVec 8))}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_IOCTL)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd) (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .stdio)
    (hnot_tty : (if desc.accMode.canRead then kIn else if fd == 2#64 then kErr else kOut) = .pipe ∨
      (if desc.accMode.canRead then kIn else if fd == 2#64 then kErr else kOut) = .regFile)
    (hcmd : isTtyOnlyIoctl (rb.x1.truncate 32) = true) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragFdOwn fd dq desc) ∗
        ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes))
      iprop(ownFrag (fragRegs { rb with x0 := -ENOTTY }) ∗ ownFrag (fragFdOwn fd dq desc) ∗
        ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes)) := by
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragFdOwn, ofLinux_fragStdinInteractive, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_ioctl_stdio_non_tty_fd hfd hfd_lt hkind hnot_tty hcmd)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragFdOwn, ofLinux_fragStdinInteractive, ownFrag_op]; exact .rfl)

theorem step_sys_ioctl_stdio_tty_winsize_fd_raw {pc : BitVec 64} {rb : MachineRegs}
    {fd : BitVec 64} {dq : Iris.DFrac} {desc : FdEntry}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {allBytes : Option (List (BitVec 8))}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_IOCTL)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd) (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .stdio)
    (htty : (if desc.accMode.canRead then kIn else if fd == 2#64 then kErr else kOut) = .tty)
    (hcmd : rb.x1.truncate 32 = TIOCGWINSZ_W32) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragFdOwn fd dq desc) ∗
        ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes) ∗
        ownFrag (fragPtsToUninit rb.x2 8))
      iprop(∃ w : TtyWinsize, ownFrag (fragRegs { rb with x0 := 0#64 }) ∗ ownFrag (fragFdOwn fd dq desc) ∗
        ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes) ∗
        ownFrag (fragPtsTo rb.x2 (.own 1) w.toBytes)) := by
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragFdOwn, ofLinux_fragStdinInteractive,
          ofLinux_fragPtsToUninit, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_ioctl_stdio_tty_winsize_fd hfd hfd_lt hkind htty hcmd)
    (by rintro ret fPost ⟨w, rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragFdOwn, ofLinux_fragStdinInteractive,
          ofLinux_fragPtsTo, ownFrag_op]
        exact Iris.BI.exists_intro_trans w .rfl)

theorem step_sys_ioctl_stdio_tty_tcgets_fd_raw {pc : BitVec 64} {rb : MachineRegs}
    {fd : BitVec 64} {dq : Iris.DFrac} {desc : FdEntry}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {allBytes : Option (List (BitVec 8))}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_IOCTL)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd) (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .stdio)
    (htty : (if desc.accMode.canRead then kIn else if fd == 2#64 then kErr else kOut) = .tty)
    (hcmd : rb.x1.truncate 32 = TCGETS_W32) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragFdOwn fd dq desc) ∗
        ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes) ∗
        ownFrag (fragPtsToUninit rb.x2 36))
      iprop(∃ t : TtyTermios, ownFrag (fragRegs { rb with x0 := 0#64 }) ∗ ownFrag (fragFdOwn fd dq desc) ∗
        ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes) ∗
        ownFrag (fragPtsTo rb.x2 (.own 1) t.toBytes)) := by
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragFdOwn, ofLinux_fragStdinInteractive,
          ofLinux_fragPtsToUninit, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_ioctl_stdio_tty_tcgets_fd hfd hfd_lt hkind htty hcmd)
    (by rintro ret fPost ⟨t, rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragFdOwn, ofLinux_fragStdinInteractive,
          ofLinux_fragPtsTo, ownFrag_op]
        exact Iris.BI.exists_intro_trans t .rfl)

/-! ## 2. `SYS_fstat` (`80`) on `.stdio` -/

theorem step_sys_fstat_stdio_0_uninit_raw {pc : BitVec 64} {rb : MachineRegs}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {allBytes : Option (List (BitVec 8))}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_FSTAT) (hfd : rb.x0.truncate 32 = 0#32)
    (hopen : (closed &&& 1#3) = 0#3 := by decide) :
    let statBytes := match kIn with
      | .regFile => encodeLinuxStat (.file (List.replicate (pos + avail.length + queue.flatten.length) 0#8))
      | k => encodeGenericStdioStat k
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes) ∗
        ownFrag (fragPtsToUninit rb.x1 128))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗
        ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes) ∗
        ownFrag (fragPtsTo rb.x1 (.own 1) statBytes)) := by
  intro statBytes
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragStdinInteractive, ofLinux_fragPtsToUninit, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_fstat_stdio_0_uninit hfd hopen rfl arm64_encodeStat_file_length_congr)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragStdinInteractive, ofLinux_fragPtsTo, ownFrag_op]; exact .rfl)

theorem step_sys_fstat_stdio_fd_uninit_raw {pc : BitVec 64} {rb : MachineRegs}
    {fd : BitVec 64} {dq : Iris.DFrac} {desc : FdEntry}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {allBytes : Option (List (BitVec 8))}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_FSTAT)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd) (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .stdio) :
    let k := if desc.accMode.canRead then kIn else if fd == 2#64 then kErr else kOut
    let statBytes := match k with
      | .regFile => encodeLinuxStat (.file (List.replicate (pos + avail.length + queue.flatten.length) 0#8))
      | k' => encodeGenericStdioStat k'
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragFdOwn fd dq desc) ∗
        ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes) ∗
        ownFrag (fragPtsToUninit rb.x1 128))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗ ownFrag (fragFdOwn fd dq desc) ∗
        ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes) ∗
        ownFrag (fragPtsTo rb.x1 (.own 1) statBytes)) := by
  intro k statBytes
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragFdOwn, ofLinux_fragStdinInteractive,
          ofLinux_fragPtsToUninit, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_fstat_stdio_fd_uninit hfd hfd_lt hkind rfl arm64_encodeStat_file_length_congr)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragFdOwn, ofLinux_fragStdinInteractive,
          ofLinux_fragPtsTo, ownFrag_op]; exact .rfl)

/-! ## 3. `SYS_lseek` (`62`) on `.stdio` -/

theorem step_sys_lseek_stdio_espipe_0_raw {pc : BitVec 64} {rb : MachineRegs}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {allBytes : Option (List (BitVec 8))}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_LSEEK) (hfd : rb.x0.truncate 32 = 0#32)
    (hopen : (closed &&& 1#3) = 0#3 := by decide)
    (hnot_reg : kIn = .pipe ∨ kIn = .tty) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes))
      iprop(ownFrag (fragRegs { rb with x0 := -ESPIPE }) ∗
        ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes)) := by
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_fragStdinInteractive, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_lseek_stdio_espipe_0 hfd hopen hnot_reg)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_fragStdinInteractive, ownFrag_op]; exact .rfl)

theorem step_sys_lseek_stdio_espipe_fd_raw {pc : BitVec 64} {rb : MachineRegs}
    {fd : BitVec 64} {dq : Iris.DFrac} {desc : FdEntry}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {allBytes : Option (List (BitVec 8))}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_LSEEK)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd) (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .stdio)
    (hnot_reg : (if desc.accMode.canRead then kIn else if fd == 2#64 then kErr else kOut) = .pipe ∨
      (if desc.accMode.canRead then kIn else if fd == 2#64 then kErr else kOut) = .tty) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragFdOwn fd dq desc) ∗
        ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes))
      iprop(ownFrag (fragRegs { rb with x0 := -ESPIPE }) ∗ ownFrag (fragFdOwn fd dq desc) ∗
        ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes)) := by
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragFdOwn, ofLinux_fragStdinInteractive, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_lseek_stdio_espipe_fd hfd hfd_lt hkind hnot_reg)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragFdOwn, ofLinux_fragStdinInteractive, ownFrag_op]; exact .rfl)

theorem step_sys_lseek_stdio_regfile_cur_0_raw {pc : BitVec 64} {rb : MachineRegs}
    {pos off : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kOut kErr : StdioKind} {closed : BitVec 3} {allBytes : Option (List (BitVec 8))}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_LSEEK) (hfd : rb.x0.truncate 32 = 0#32)
    (hopen : (closed &&& 1#3) = 0#3 := by decide)
    (hwhence : rb.x2.truncate 32 = SEEK_CUR_W32) (hoff : rb.x1.toInt = (off : Int))
    (hin_bounds : off ≤ avail.length + queue.flatten.length)
    (hsafe : pos + off < FS_SAFE_MAX_FILESIZE) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragStdinInteractive pos avail queue .regFile kOut kErr closed allBytes))
      iprop(ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 (pos + off) }) ∗
        ownFrag (fragStdinInteractive (pos + off) ((avail ++ queue.flatten).drop off) [] .regFile kOut kErr closed allBytes)) := by
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_fragStdinInteractive, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_lseek_stdio_regfile_cur_0 hfd hopen hwhence hoff hin_bounds hsafe)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_fragStdinInteractive, ownFrag_op]; exact .rfl)

theorem step_sys_lseek_stdio_regfile_cur_dup_raw {pc : BitVec 64} {rb : MachineRegs}
    {fd : BitVec 64} {desc : FdEntry}
    {pos off : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kOut kErr : StdioKind} {closed : BitVec 3} {allBytes : Option (List (BitVec 8))}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_LSEEK)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_3 : 3 ≤ fd.toNat) (hfd_lt : fd.toNat < FsState.maxOpenFds)
    (hkind : desc.kind = .stdio) (hread : desc.accMode.canRead = true)
    (hwhence : rb.x2.truncate 32 = SEEK_CUR_W32) (hoff : rb.x1.toInt = (off : Int))
    (hin_bounds : off ≤ avail.length + queue.flatten.length)
    (hsafe : pos + off < FS_SAFE_MAX_FILESIZE) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragFdOwn fd (.own 1) desc) ∗
        ownFrag (fragStdinInteractive pos avail queue .regFile kOut kErr closed allBytes))
      iprop(ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 (pos + off) }) ∗
        ownFrag (fragFdOwn fd (.own 1) { desc with offset := pos + off }) ∗
        ownFrag (fragStdinInteractive (pos + off) ((avail ++ queue.flatten).drop off) [] .regFile kOut kErr closed allBytes)) := by
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragFdOwn, ofLinux_fragStdinInteractive, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_lseek_stdio_regfile_cur_dup hfd hfd_3 hfd_lt hkind hread hwhence hoff hin_bounds hsafe)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragFdOwn, ofLinux_fragStdinInteractive, ownFrag_op]; exact .rfl)

theorem step_sys_lseek_stdio_regfile_cur_0_back_raw {pc : BitVec 64} {rb : MachineRegs}
    {pos off : Nat} {avail allBytes : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kOut kErr : StdioKind} {closed : BitVec 3}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_LSEEK) (hfd : rb.x0.truncate 32 = 0#32)
    (hopen : (closed &&& 1#3) = 0#3 := by decide)
    (hwhence : rb.x2.truncate 32 = SEEK_CUR_W32) (hoff : rb.x1.toInt = -(off : Int))
    (hin_bounds : off ≤ pos)
    (hsafe : pos < FS_SAFE_MAX_FILESIZE) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragStdinInteractive pos avail queue .regFile kOut kErr closed (some allBytes)))
      iprop(ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 (pos - off) }) ∗
        ownFrag (fragStdinInteractive (pos - off) (allBytes.drop (pos - off)) [] .regFile kOut kErr closed (some allBytes))) := by
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_fragStdinInteractive, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_lseek_stdio_regfile_cur_0_back hfd hopen hwhence hoff hin_bounds hsafe)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_fragStdinInteractive, ownFrag_op]; exact .rfl)

theorem step_sys_lseek_stdio_regfile_cur_dup_back_raw {pc : BitVec 64} {rb : MachineRegs}
    {fd : BitVec 64} {desc : FdEntry}
    {pos off : Nat} {avail allBytes : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kOut kErr : StdioKind} {closed : BitVec 3}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_LSEEK)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_3 : 3 ≤ fd.toNat) (hfd_lt : fd.toNat < FsState.maxOpenFds)
    (hkind : desc.kind = .stdio) (hread : desc.accMode.canRead = true)
    (hwhence : rb.x2.truncate 32 = SEEK_CUR_W32) (hoff : rb.x1.toInt = -(off : Int))
    (hin_bounds : off ≤ pos)
    (hsafe : pos < FS_SAFE_MAX_FILESIZE) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragFdOwn fd (.own 1) desc) ∗
        ownFrag (fragStdinInteractive pos avail queue .regFile kOut kErr closed (some allBytes)))
      iprop(ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 (pos - off) }) ∗
        ownFrag (fragFdOwn fd (.own 1) { desc with offset := pos - off }) ∗
        ownFrag (fragStdinInteractive (pos - off) (allBytes.drop (pos - off)) [] .regFile kOut kErr closed (some allBytes))) := by
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragFdOwn, ofLinux_fragStdinInteractive, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_lseek_stdio_regfile_cur_dup_back hfd hfd_3 hfd_lt hkind hread hwhence hoff hin_bounds hsafe)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragFdOwn, ofLinux_fragStdinInteractive, ownFrag_op]; exact .rfl)

/-! ## 4. `SYS_close` (`57`) on `.stdio` -/

theorem step_sys_close_stdio_0_raw {pc : BitVec 64} {rb : MachineRegs}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {allBytes : Option (List (BitVec 8))}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_CLOSE) (hfd : rb.x0.truncate 32 = 0#32)
    (hopen : (closed &&& 1#3) = 0#3 := by decide) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗
        ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr (closed ||| 1#3) allBytes)) := by
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_fragStdinInteractive, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_close_stdio_0 hfd hopen)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_fragStdinInteractive, ownFrag_op]; exact .rfl)

theorem step_sys_close_stdio_12_raw {pc : BitVec 64} {rb : MachineRegs}
    {fd : BitVec 64} {desc : FdEntry}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {evs : List StdioChannelEvent}
    {allBytes : Option (List (BitVec 8))}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_CLOSE)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd) (hfd12 : fd = 1#64 ∨ fd = 2#64)
    (hkind : desc.kind = .stdio) (hnot_read : desc.accMode.canRead = false) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragFdOwn fd (.own 1) desc) ∗
        ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes) ∗
        ownFrag (fragChannelTrace evs))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗
        ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr (closed ||| (1#3 <<< fd.toNat)) allBytes) ∗
        ownFrag (fragChannelTrace evs)) := by
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragFdOwn, ofLinux_fragStdinInteractive,
          ofLinux_fragChannelTrace, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_close_stdio_12 hfd hfd12 hkind hnot_read)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragStdinInteractive, ofLinux_fragChannelTrace, ownFrag_op]; exact .rfl)

theorem step_sys_close_stdio_dup_raw {pc : BitVec 64} {rb : MachineRegs}
    {fd : BitVec 64} {desc : FdEntry}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {allBytes : Option (List (BitVec 8))}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_CLOSE)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hrange : 3 ≤ fd.toNat ∧ fd.toNat < FsState.maxOpenFds)
    (hkind : desc.kind = .stdio) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragFdOwn fd (.own 1) desc) ∗
        ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗ ownFrag (fragFdCredit 1) ∗
        ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes)) := by
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragFdOwn, ofLinux_fragStdinInteractive, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_close_stdio_dup hfd hrange hkind)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragFdCredit, ofLinux_fragStdinInteractive, ownFrag_op]; exact .rfl)

/-! ## 5. `SYS_fcntl` (`25`) on `.stdio` -/

theorem step_sys_fcntl_stdio_getfd_raw {pc : BitVec 64} {rb : MachineRegs}
    {fd : BitVec 64} {dq : Iris.DFrac} {desc : FdEntry}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_FCNTL)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd) (hfd_lt : fd.toNat < 2 ^ 31)
    (hcmd : rb.x1.truncate 32 = F_GETFD_W32) (hkind : desc.kind = .stdio) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragFdOwn fd dq desc))
      iprop(ownFrag (fragRegs { rb with x0 := if desc.cloexec then 1#64 else 0#64 }) ∗
        ownFrag (fragFdOwn fd dq desc)) := by
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_fragFdOwn, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_fcntl_getfd hfd hfd_lt hcmd (.inr (.inr hkind)))
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_fragFdOwn, ownFrag_op]; exact .rfl)

theorem step_sys_fcntl_stdio_setfd_raw {pc : BitVec 64} {rb : MachineRegs}
    {fd : BitVec 64} {desc : FdEntry}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_FCNTL)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd) (hfd_lt : fd.toNat < 2 ^ 31)
    (hcmd : rb.x1.truncate 32 = F_SETFD_W32) (hkind : desc.kind = .stdio) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragFdOwn fd (.own 1) desc))
      iprop(ownFrag (fragRegs { rb with x0 := 0#64 }) ∗
        ownFrag (fragFdOwn fd (.own 1) { desc with cloexec := (rb.x2 &&& 1#64) != 0#64 })) := by
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_fragFdOwn, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_fcntl_setfd hfd hfd_lt hcmd (.inr (.inr hkind)))
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_fragFdOwn, ownFrag_op]; exact .rfl)

theorem step_sys_fcntl_dupfd_stdin_from3_raw {pc : BitVec 64} {rb : MachineRegs}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {allBytes : Option (List (BitVec 8))}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_FCNTL) (hfd : rb.x0.truncate 32 = 0#32)
    (hopen : (closed &&& 1#3) = 0#3 := by decide)
    (hcmd : rb.x1.truncate 32 = F_DUPFD_W32 ∨ rb.x1.truncate 32 = F_DUPFD_CLOEXEC_W32)
    (harg : rb.x2 = 3#64) :
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragFdCredit 1) ∗
        ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes))
      iprop(∃ newFd : BitVec 64, ∃ off0 : Nat,
        ⌜3 ≤ newFd.toNat ∧ newFd.toNat < FsState.maxOpenFds ∧ off0 ≤ allBytes.elim pos List.length⌝ ∗
        ownFrag (fragRegs { rb with x0 := newFd }) ∗
        ownFrag (fragFdOwn newFd (.own 1)
          { stdioStdinFd off0 with cloexec := rb.x1.truncate 32 == F_DUPFD_CLOEXEC_W32 }) ∗
        ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes)) := by
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragFdCredit, ofLinux_fragStdinInteractive, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_fcntl_dupfd_stdin_from3 hfd hopen hcmd harg)
    (by
      rintro ret fPost ⟨newFd, off0, hret, h3, hlt, hoff0, hf⟩
      subst hret hf
      refine Iris.BI.exists_intro_trans ret (Iris.BI.exists_intro_trans off0 ?_)
      simp only [ofLinux_op, ofLinux_fragFdOwn, ofLinux_fragStdinInteractive, ownFrag_op]
      exact Iris.BI.emp_sep.mpr.trans (Iris.BI.sep_mono (Iris.BI.pure_intro ⟨h3, hlt, hoff0⟩) .rfl))

/-! ## 6. Dup'd Interactive `SYS_read` (`63`) & 2-Segment `SYS_readv` (`65`) -/

theorem step_sys_read_stdio_dup_interactive_clamped_raw {pc : BitVec 64} {rb : MachineRegs}
    {fd : BitVec 64} {desc : FdEntry}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {evs : List StdioChannelEvent}
    {allBytes : Option (List (BitVec 8))}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_READ)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd) (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .stdio) (hread : desc.accMode.canRead = true)
    (hzero : rb.x2.toNat = 0 → rb.x1.toNat ≤ USER_VA_LIMIT := by omega) :
    let n := min rb.x2.toNat MAX_RW_COUNT
    let res := interactiveReadStep avail queue n
    let chunk := res.1
    let avail' := res.2.1
    let queue' := res.2.2
    let newOff := if (avail.isEmpty && decide (n > 0)) && queue.isEmpty then desc.offset else pos + chunk.length
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗ ownFrag (fragPtsToUninit rb.x1 rb.x2.toNat) ∗
        ownFrag (fragFdOwn fd (.own 1) desc) ∗
        ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes) ∗
        ownFrag (fragChannelTrace evs))
      iprop(ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 chunk.length }) ∗
        ownFrag (fragPtsTo rb.x1 (.own 1) chunk) ∗
        ownFrag (fragPtsToUninit (rb.x1 + BitVec.ofNat 64 chunk.length) (rb.x2.toNat - chunk.length)) ∗
        ownFrag (fragFdOwn fd (.own 1) { desc with offset := newOff }) ∗
        ownFrag (fragStdinInteractive (pos + chunk.length) avail' queue' kIn kOut kErr closed allBytes) ∗
        ownFrag (fragChannelTrace (evs ++ chunk.map .stdinByte))) := by
  intro n res chunk avail' queue' newOff
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragPtsToUninit, ofLinux_fragFdOwn,
          ofLinux_fragStdinInteractive, ofLinux_fragChannelTrace, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_read_stdio_dup_interactive_clamped (bufLen := rb.x2.toNat)
      hfd hfd_lt hkind hread rfl hzero)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragPtsToUninit, ofLinux_fragFdOwn,
          ofLinux_fragStdinInteractive, ofLinux_fragChannelTrace, ownFrag_op]; exact .rfl)

theorem step_sys_readv2_stdin_interactive_raw {pc : BitVec 64} {rb : MachineRegs}
    {dqIov : Iris.DFrac} {b0 b1 : BitVec 64} {l0 l1 : Nat}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {evs : List StdioChannelEvent}
    {allBytes : Option (List (BitVec 8))}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_READV) (hfd : rb.x0.truncate 32 = 0#32)
    (hopen : (closed &&& 1#3) = 0#3 := by decide)
    (hvlen : (rb.x2.truncate 32).toNat = 2)
    (hvec_va : rb.x1.toNat + 32 ≤ USER_VA_LIMIT)
    (htotal : l0 + l1 ≤ MAX_RW_COUNT)
    (hz0 : l0 = 0 → b0.toNat ≤ USER_VA_LIMIT := by omega)
    (hz1 : l1 = 0 → b1.toNat ≤ USER_VA_LIMIT := by omega) :
    let res := interactiveReadv2Step avail queue l0 l1
    let c0 := res.1
    let c1 := res.2.1
    let avail' := res.2.2.1
    let queue' := res.2.2.2
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗
        ownFrag (fragPtsTo rb.x1 dqIov (encodeIovecLens [(b0, l0), (b1, l1)])) ∗
        ownFrag (fragPtsToUninit b0 l0) ∗ ownFrag (fragPtsToUninit b1 l1) ∗
        ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes) ∗
        ownFrag (fragChannelTrace evs))
      iprop(ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 (c0.length + c1.length) }) ∗
        ownFrag (fragPtsTo rb.x1 dqIov (encodeIovecLens [(b0, l0), (b1, l1)])) ∗
        ownFrag (fragPtsTo b0 (.own 1) c0) ∗
        ownFrag (fragPtsToUninit (b0 + BitVec.ofNat 64 c0.length) (l0 - c0.length)) ∗
        ownFrag (fragPtsTo b1 (.own 1) c1) ∗
        ownFrag (fragPtsToUninit (b1 + BitVec.ofNat 64 c1.length) (l1 - c1.length)) ∗
        ownFrag (fragStdinInteractive (pos + c0.length + c1.length) avail' queue' kIn kOut kErr closed allBytes) ∗
        ownFrag (fragChannelTrace (evs ++ (c0 ++ c1).map .stdinByte))) := by
  intro res c0 c1 avail' queue'
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragPtsToUninit,
          ofLinux_fragStdinInteractive, ofLinux_fragChannelTrace, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_readv2_stdin_interactive hfd hopen hvlen hvec_va htotal hz0 hz1)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragPtsToUninit,
          ofLinux_fragStdinInteractive, ofLinux_fragChannelTrace, ownFrag_op]; exact .rfl)

theorem step_sys_readv2_stdio_dup_interactive_raw {pc : BitVec 64} {rb : MachineRegs}
    {fd : BitVec 64} {desc : FdEntry}
    {dqIov : Iris.DFrac} {b0 b1 : BitVec 64} {l0 l1 : Nat}
    {pos : Nat} {avail : List (BitVec 8)} {queue : List (List (BitVec 8))}
    {kIn kOut kErr : StdioKind} {closed : BitVec 3} {evs : List StdioChannelEvent}
    {allBytes : Option (List (BitVec 8))}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_READV)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd) (hfd_lt : fd.toNat < 2 ^ 31)
    (hkind : desc.kind = .stdio) (hread : desc.accMode.canRead = true)
    (hvlen : (rb.x2.truncate 32).toNat = 2)
    (hvec_va : rb.x1.toNat + 32 ≤ USER_VA_LIMIT)
    (htotal : l0 + l1 ≤ MAX_RW_COUNT)
    (hz0 : l0 = 0 → b0.toNat ≤ USER_VA_LIMIT := by omega)
    (hz1 : l1 = 0 → b1.toNat ≤ USER_VA_LIMIT := by omega) :
    let res := interactiveReadv2Step avail queue l0 l1
    let c0 := res.1
    let c1 := res.2.1
    let avail' := res.2.2.1
    let queue' := res.2.2.2
    let newOff := if decide (l0 + l1 = 0) || ((avail.isEmpty && decide (l0 > 0)) && queue.isEmpty)
                  then desc.offset else pos + c0.length + c1.length
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗
        ownFrag (fragPtsTo rb.x1 dqIov (encodeIovecLens [(b0, l0), (b1, l1)])) ∗
        ownFrag (fragPtsToUninit b0 l0) ∗ ownFrag (fragPtsToUninit b1 l1) ∗
        ownFrag (fragFdOwn fd (.own 1) desc) ∗
        ownFrag (fragStdinInteractive pos avail queue kIn kOut kErr closed allBytes) ∗
        ownFrag (fragChannelTrace evs))
      iprop(ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 (c0.length + c1.length) }) ∗
        ownFrag (fragPtsTo rb.x1 dqIov (encodeIovecLens [(b0, l0), (b1, l1)])) ∗
        ownFrag (fragPtsTo b0 (.own 1) c0) ∗
        ownFrag (fragPtsToUninit (b0 + BitVec.ofNat 64 c0.length) (l0 - c0.length)) ∗
        ownFrag (fragPtsTo b1 (.own 1) c1) ∗
        ownFrag (fragPtsToUninit (b1 + BitVec.ofNat 64 c1.length) (l1 - c1.length)) ∗
        ownFrag (fragFdOwn fd (.own 1) { desc with offset := newOff }) ∗
        ownFrag (fragStdinInteractive (pos + c0.length + c1.length) avail' queue' kIn kOut kErr closed allBytes) ∗
        ownFrag (fragChannelTrace (evs ++ (c0 ++ c1).map .stdinByte))) := by
  intro res c0 c1 avail' queue' newOff
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragPtsToUninit, ofLinux_fragFdOwn,
          ofLinux_fragStdinInteractive, ofLinux_fragChannelTrace, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_readv2_stdio_dup_interactive hfd hfd_lt hkind hread hvlen hvec_va htotal hz0 hz1)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragPtsToUninit, ofLinux_fragFdOwn,
          ofLinux_fragStdinInteractive, ofLinux_fragChannelTrace, ownFrag_op]; exact .rfl)

theorem step_sys_readv2_file_raw {pc : BitVec 64} {rb : MachineRegs}
    {fd : BitVec 64} {dqFs dqIov : Iris.DFrac} {desc : FdEntry}
    {entries : FsPath → Option FsEntry} {content : List (BitVec 8)}
    {b0 b1 : BitVec 64} {l0 l1 : Nat}
    (halign : pc.toNat % 4 = 0) (hnr : rb.x8 = SYS_READV)
    (hfd : (rb.x0.truncate 32).zeroExtend 64 = fd)
    (hfd_3 : 3 ≤ fd.toNat) (hfd_lt : fd.toNat < FsState.maxOpenFds)
    (hkind : desc.kind = .localFile) (hread : desc.accMode.canRead = true)
    (hpath : (normalizePath desc.path).isEmpty = false)
    (hfile : entries (normalizePath desc.path) = some (.file content))
    (hvlen : (rb.x2.truncate 32).toNat = 2)
    (hvec_va : rb.x1.toNat + 32 ≤ USER_VA_LIMIT)
    (htotal : l0 + l1 ≤ MAX_RW_COUNT)
    (hlfs : desc.offset + (l0 + l1) ≤ MAX_LFS_FILESIZE)
    (hz0 : l0 = 0 → b0.toNat ≤ USER_VA_LIMIT := by omega)
    (hz1 : l1 = 0 → b1.toNat ≤ USER_VA_LIMIT := by omega) :
    let c0 := (content.drop desc.offset).take l0
    let c1 := (content.drop (desc.offset + c0.length)).take l1
    RawStepAt4 0xd4000001#32 pc
      iprop(ownFrag (fragRegs rb) ∗
        ownFrag (fragPtsTo rb.x1 dqIov (encodeIovecLens [(b0, l0), (b1, l1)])) ∗
        ownFrag (fragPtsToUninit b0 l0) ∗ ownFrag (fragPtsToUninit b1 l1) ∗
        ownFrag (fragFdOwn fd (.own 1) desc) ∗ ownFrag (fragFsEntries dqFs entries))
      iprop(ownFrag (fragRegs { rb with x0 := BitVec.ofNat 64 (c0.length + c1.length) }) ∗
        ownFrag (fragPtsTo rb.x1 dqIov (encodeIovecLens [(b0, l0), (b1, l1)])) ∗
        ownFrag (fragPtsTo b0 (.own 1) c0) ∗
        ownFrag (fragPtsToUninit (b0 + BitVec.ofNat 64 c0.length) (l0 - c0.length)) ∗
        ownFrag (fragPtsTo b1 (.own 1) c1) ∗
        ownFrag (fragPtsToUninit (b1 + BitVec.ofNat 64 c1.length) (l1 - c1.length)) ∗
        ownFrag (fragFdOwn fd (.own 1) { desc with offset := desc.offset + c0.length + c1.length }) ∗
        ownFrag (fragFsEntries dqFs entries)) := by
  intro c0 c1
  refine rawStepAt4_of_linuxSyscallStep_eq halign
    (by simp only [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragPtsToUninit, ofLinux_fragFdOwn,
          ofLinux_fragFsEntries, ownFrag_op]; exact .rfl)
    hnr (syscall_standard_det_dispatch rfl fun _ => rfl)
    (linuxStep_readv2_file hfd hfd_3 hfd_lt hkind hread hpath hfile hvlen hvec_va htotal hlfs hz0 hz1)
    (by rintro ret fPost ⟨rfl, rfl⟩
        simp only [ofLinux_op, ofLinux_fragPtsTo, ofLinux_fragPtsToUninit, ofLinux_fragFdOwn,
          ofLinux_fragFsEntries, ownFrag_op]; exact .rfl)

end AtomSep
