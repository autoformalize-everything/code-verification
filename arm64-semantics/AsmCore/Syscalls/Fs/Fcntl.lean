/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Syscalls.Common

/-!
# Linux `fcntl` Syscall (`AsmCore.Syscalls.Fs.Fcntl`)

Models the Linux `fcntl` syscall (`fs/fcntl.c:590`, `include/uapi/asm-generic/fcntl.h:111`) for
`F_DUPFD` (`0`), `F_GETFD` (`1`), `F_SETFD` (`2`, `FD_CLOEXEC = 1`), `F_GETFL` (`3`), and
`F_DUPFD_CLOEXEC` (`1030`).
-/

@[expose] public section

namespace AsmCore

/-- Linux `fcntl.h` commands `F_DUPFD` (`0`), `F_GETFD` (`1`), `F_SETFD` (`2`), `F_GETFL` (`3`),
    and `F_DUPFD_CLOEXEC` (`1030`, `include/uapi/linux/fcntl.h:22`). -/
def F_DUPFD_W32         : BitVec 32 := 0#32
def F_GETFD_W32         : BitVec 32 := 1#32
def F_SETFD_W32         : BitVec 32 := 2#32
def F_GETFL_W32         : BitVec 32 := 3#32
def F_DUPFD_CLOEXEC_W32 : BitVec 32 := 1030#32

/-- Linux file status flags returned by `fcntl(fd, F_GETFL)` (`fs/fcntl.c`) for `.localFile` and
    `.localDir` descriptors: access mode (`O_RDONLY = 0`, `O_WRONLY = 1`, `O_RDWR = 2`),
    `O_APPEND` (`0x400`), and `abi.oLargefile` (`fs/open.c` `force_o_largefile()`). -/
def fdStatusFlags (abi : SyscallAbi) (desc : FdEntry) : BitVec 64 :=
  let accBits : BitVec 64 :=
    match desc.accMode with
    | .rdonly => 0#64
    | .wronly => 1#64
    | .rdwr   => 2#64
  let appBits : BitVec 64 := if desc.append then 0x400#64 else 0#64
  let largeBits : BitVec 64 := if desc.kind == .stdio then 0#64 else abi.oLargefile
  accBits ||| appBits ||| largeBits

/-- Linux file status flags returned by `fcntl(fd, F_GETFL)` (`fs/fcntl.c`) on a `.stdio`
    descriptor:
    - `.pipe`: access mode only (`O_RDONLY = 0`, `O_WRONLY = 1`, `O_RDWR = 2`, no `O_APPEND` or
      `O_LARGEFILE`);
    - `.tty` / `.regFile`: the stream's configured non-negative status flags (`stdinFlags` /
      `stdoutFlags` / `stderrFlags`), or `accBits ||| abi.oLargefile` when `none`. -/
def stdioStatusFlags (abi : SyscallAbi) (fs : FsState) (fd : BitVec 64) (desc : FdEntry) : BitVec 64 :=
  let accBits : BitVec 64 :=
    match desc.accMode with
    | .rdonly => 0#64
    | .wronly => 1#64
    | .rdwr   => 2#64
  match fs.stdioKindOf fd desc with
  | .pipe => accBits
  | .tty | .regFile =>
    let override? :=
      if desc.accMode.canRead then fs.stdinFlags
      else if fd == 2#64 then fs.stderrFlags
      else fs.stdoutFlags
    match override? with
    | some fl => fl.zeroExtend 64
    | none    => accBits ||| abi.oLargefile

/-- `fcntl(fd, cmd, arg)`: models `F_GETFD` (`1`), `F_SETFD` (`2`, updating
    `FdEntry.cloexec := (arg &&& 1) != 0`), `F_DUPFD` (`0`) / `F_DUPFD_CLOEXEC` (`1030`, truncating
    `arg` to 32 bits as in `fs/fcntl.c` `f_dupfd`, modeled on readable `stdin` `.stdio` descriptors
    which share `FsState.stdinPos`, and trapping fail-closed on `.localFile`, `.localDir`, and
    writable `.stdio`), and `F_GETFL` (`3`, returning `stdioStatusFlags` on `.stdio` and
    `fdStatusFlags` on `.localFile`/`.localDir`), faulting on all other descriptor kinds or
    commands. -/
def execFcntl (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  let rawFd := args.a0.truncate 32
  let cmd   := args.a1.truncate 32
  let arg   := args.a2
  if rawFd.slt 0#32 then SyscallResult.retVal mem os (-EBADF)
  else
    let fd := rawFd.zeroExtend 64
    match os.fs.fds fd with
    | none =>
      if fd < 3#64 && !os.fs.isStdioClosed fd then SyscallResult.trap mem os "unmodeled stdio fd"
      else SyscallResult.retVal mem os (-EBADF)
    | some desc =>
      if !(desc.kind == .localFile || desc.kind == .localDir || desc.kind == .stdio) then
        SyscallResult.trap mem os "unmodeled non-file fd"
      else if cmd == F_GETFD_W32 then
        SyscallResult.retVal mem os (if desc.cloexec then 1#64 else 0#64)
      else if cmd == F_SETFD_W32 then
        let fs' := os.fs.setFd fd (some { desc with cloexec := (arg &&& 1#64) != 0#64 })
        SyscallResult.retVal mem (os.setFs fs') 0#64
      else if cmd == F_DUPFD_W32 || cmd == F_DUPFD_CLOEXEC_W32 then
        if !(desc.kind == .stdio && desc.accMode.canRead) then
          SyscallResult.trap mem os "unmodeled F_DUPFD on non-stdin fd"
        else
          let minFd := (arg.truncate 32).toNat
          if minFd ≥ FsState.maxOpenFds then
            SyscallResult.retVal mem os (-EINVAL)
          else
            match os.fs.allocFdFrom minFd with
            | none => SyscallResult.retVal mem os (-EMFILE)
            | some newFd =>
              let fs' := os.fs.setFd newFd (some { desc with cloexec := cmd == F_DUPFD_CLOEXEC_W32 })
              SyscallResult.retVal mem (os.setFs fs') newFd
      else if cmd == F_GETFL_W32 then
        let flags := if desc.kind == .stdio then stdioStatusFlags abi os.fs fd desc else fdStatusFlags abi desc
        SyscallResult.retVal mem os flags
      else SyscallResult.trap mem os "unmodeled fcntl cmd"

end AsmCore
