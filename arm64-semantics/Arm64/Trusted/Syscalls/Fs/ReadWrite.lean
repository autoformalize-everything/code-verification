/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Syscalls.Fs.ReadWrite
public import Arm64.Trusted.Syscalls.Include.Uapi

/-!
# Linux VFS Read, Write, and Seek Syscalls (`Arm64.Trusted.Syscalls.Fs.ReadWrite`)

Linux AArch64 syscall numbers (`SYS_LSEEK = 62`, `SYS_READ = 63`, `SYS_WRITE = 64`,
`SYS_PREAD64 = 67`) and `State`-level adapters delegating to `AsmCore.Syscalls.Fs.ReadWrite`.
-/

@[expose] public section

namespace Arm64

/-- Linux AArch64 `__NR_lseek` (`62`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_LSEEK : BitVec 64 := 62#64

/-- Linux AArch64 `__NR_read` (`63`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_READ : BitVec 64 := 63#64

/-- Linux AArch64 `__NR_write` (`64`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_WRITE : BitVec 64 := 64#64

/-- Linux AArch64 `__NR_pread64` (`67`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_PREAD64 : BitVec 64 := 67#64

export AsmCore (writeFileBytes FS_SAFE_MAX_FILESIZE)

namespace FsState
export AsmCore.FsState (fileBytes writePos)
end FsState

/-- Cooperative full-slice `read` (`SYS_READ = 63`) and `pread64` (`SYS_PREAD64 = 67`). -/
def execReadCommon (s : State) (useExplicitPos : Bool) : State :=
  applySyscallResult s (AsmCore.execReadCommon arm64Abi (arm64Args s) s.mem s.os useExplicitPos)

/-- `read(fd, buf, count)` (`SYS_READ = 63`). -/
def execRead (s : State) : State :=
  applySyscallResult s (AsmCore.execRead arm64Abi (arm64Args s) s.mem s.os)

/-- `write(fd, buf, count)` (`SYS_WRITE = 64`). -/
def execWrite (s : State) : State :=
  applySyscallResult s (AsmCore.execWrite arm64Abi (arm64Args s) s.mem s.os)

/-- `lseek(fd, offset, whence)` (`SYS_LSEEK = 62`). -/
def execLseek (s : State) : State :=
  applySyscallResult s (AsmCore.execLseek arm64Abi (arm64Args s) s.mem s.os)

/-- `pread64(fd, buf, count, pos)` (`SYS_PREAD64 = 67`). -/
def execPread64 (s : State) : State :=
  applySyscallResult s (AsmCore.execPread64 arm64Abi (arm64Args s) s.mem s.os)

end Arm64
