/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Syscalls.Common

/-!
# Linux `fstat` Syscall (`AsmCore.Syscalls.Fs.Stat`)

Models Linux `fstat` (`fs/stat.c` `newfstat`) parameterized by `SyscallAbi.encodeStat` for the
architecture-specific `struct stat` layout (e.g., 128-byte `include/uapi/asm-generic/stat.h`).
-/

@[expose] public section

namespace AsmCore

/-- Serialize a 128-byte little-endian `asm-generic` Linux `struct stat`
    (`include/uapi/asm-generic/stat.h:24`, `fs/stat.c:405` `cp_new_stat`). Regular files report
    mode `0644` (`0x81a4`), `st_nlink = 1`, byte length `st_size`, and 512-byte sector count
    `st_blocks`; permission bits are metadata only and permission checks are not modeled. Directory
    entries synthesize fixed metadata (`st_mode = 0x41ed` for `0755`, `st_nlink = 2`, `st_size = 0`,
    `st_blocks = 0`) independent of directory contents or filesystem. -/
def encodeGenericStat (e : FsEntry) : List (BitVec 8) :=
  let (mode, nlink, sz, blks) := match e with
    | .file bs => (0x81a4#32, 1#32, BitVec.ofNat 64 bs.length, BitVec.ofNat 64 ((bs.length + 511) / 512))
    | .dir     => (0x41ed#32, 2#32, 0#64, 0#64)
  leBytes64 0#64 ++ leBytes64 1#64 ++ leBytes32 mode ++ leBytes32 nlink ++
  leBytes32 0#32 ++ leBytes32 0#32 ++ leBytes64 0#64 ++ leBytes64 0#64 ++
  leBytes64 sz ++ leBytes32 4096#32 ++ leBytes32 0#32 ++ leBytes64 blks ++
  List.replicate 56 0#8

/-- Serialize a 128-byte little-endian `asm-generic` Linux `struct stat` for non-regular
    standard streams (`StdioKind.pipe`: `S_IFIFO | 0600 = 0x1180`; `StdioKind.tty`:
    `S_IFCHR | 0620 = 0x2190`). -/
def encodeGenericStdioStat (k : StdioKind) : List (BitVec 8) :=
  let mode : BitVec 32 := match k with
    | .pipe    => 0x1180#32
    | .tty     => 0x2190#32
    | .regFile => 0x81a4#32
  leBytes64 0#64 ++ leBytes64 1#64 ++ leBytes32 mode ++ leBytes32 1#32 ++
  leBytes32 0#32 ++ leBytes32 0#32 ++ leBytes64 0#64 ++ leBytes64 0#64 ++
  leBytes64 0#64 ++ leBytes32 4096#32 ++ leBytes32 0#32 ++ leBytes64 0#64 ++
  List.replicate 56 0#8

/-- Execute `fstat(fd, statbuf)` (`fs/stat.c:525` `newfstat`). Models `.localFile`, `.localDir`,
    and `.stdio` descriptors (`.pipe`, `.tty`, `.regFile`), returning `-EBADF` on closed fds and
    raising `.Exception` on unmodeled `.custom` descriptors. -/
def execFstat (abi : SyscallAbi) (args : SyscallArgs) (mem : Memory) (os : LinuxOsState) : SyscallResult :=
  let rawFd   := args.a0.truncate 32
  let statbuf := args.a1
  if rawFd.slt 0#32 then SyscallResult.retVal mem os (-EBADF)
  else
    let fd := rawFd.zeroExtend 64
    match os.fs.fds fd with
    | none =>
      if fd < 3#64 && !os.fs.isStdioClosed fd then SyscallResult.trap mem os "unmodeled stdio fd"
      else SyscallResult.retVal mem os (-EBADF)
    | some desc =>
      if desc.kind == .stdio then
        let statBytes := match os.fs.stdioKindOf fd desc with
          | .regFile => abi.encodeStat (.file os.fs.allStdin)
          | k        => encodeGenericStdioStat k
        if !mem.canWrite statbuf statBytes.length then
          SyscallResult.retVal mem os EFAULT_RET
        else SyscallResult.retVal (mem.writeBytes statbuf statBytes) os 0#64
      else if desc.kind != .localFile && desc.kind != .localDir then
        SyscallResult.trap mem os "unmodeled non-file fd"
      else
        let entry := if desc.kind == .localDir then .dir else (os.fs.files desc.path).getD (.file [])
        let statBytes := abi.encodeStat entry
        if !mem.canWrite statbuf statBytes.length then
          SyscallResult.retVal mem os EFAULT_RET
        else SyscallResult.retVal (mem.writeBytes statbuf statBytes) os 0#64

end AsmCore
