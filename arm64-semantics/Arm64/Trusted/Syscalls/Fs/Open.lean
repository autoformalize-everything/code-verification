/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Syscalls.Fs.Open
public import Arm64.Trusted.Syscalls.Include.Uapi

/-!
# Linux VFS Path Resolution, `openat`, & `close` Syscalls (`Arm64.Trusted.Syscalls.Fs.Open`)

Linux AArch64 syscall numbers (`SYS_OPENAT = 56`, `SYS_CLOSE = 57`), re-exports of shared path
resolution helpers from `AsmCore.Syscalls.Fs.Open`, and AArch64 adapters (`OPENAT_KNOWN_MASK`,
`checkOpenFlags`, `openatPure`, `applyOpenVerdict`, `execOpenat`, `execClose`).
-/

@[expose] public section

namespace Arm64

/-- Linux AArch64 `__NR_openat` (`56`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_OPENAT : BitVec 64 := 56#64

/-- Linux AArch64 `__NR_close` (`57`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_CLOSE : BitVec 64 := 57#64

export AsmCore (
  AT_FDCWD_W32 O_CREAT_W32 O_EXCL_W32 O_NOCTTY_W32 O_TRUNC_W32
  O_APPEND_W32 O_NONBLOCK_W32 O_CLOEXEC_W32
  FsResolve readCStringAux readCString
  hasTrailingSlash endsWithSlashDot trailingDir trailingNormSlash
  resolveCwdPath ancestorWalkErrno? strictAncestorWalkErrno?
  O_CREAT_OWNER_RW_MASK OpenVerdict
)

namespace FsResolve
export AsmCore.FsResolve (ok errno trap)
end FsResolve

namespace OpenVerdict
export AsmCore.OpenVerdict (opened errno trap)
end OpenVerdict

/-- Mask of modeled Linux AArch64 `openat` flags. -/
abbrev OPENAT_KNOWN_MASK : BitVec 32 := AsmCore.openatKnownMask arm64Abi

/-- Validate Linux AArch64 `openat` flags before copying the user pathname. -/
abbrev checkOpenFlags (flags : BitVec 32) : Option OpenVerdict :=
  AsmCore.checkOpenFlags arm64Abi flags

/-- Pure working-directory `openat` decision tree for Linux AArch64. -/
abbrev openatPure (fs : FsState) (dfd : BitVec 32) (rawPath : String)
    (flags : BitVec 32) (mode : BitVec 32 := 0o666#32) : OpenVerdict :=
  AsmCore.openatPure arm64Abi fs dfd rawPath flags mode

/-- Apply an `OpenVerdict` to AArch64 `State`. -/
def applyOpenVerdict (s : State) (v : OpenVerdict) : State :=
  applySyscallResult s (AsmCore.applyOpenVerdict s.mem s.os v)

/-- `openat(dfd, filename, flags, mode)` (`SYS_OPENAT = 56`). -/
def execOpenat (s : State) : State :=
  applySyscallResult s (AsmCore.execOpenat arm64Abi (arm64Args s) s.mem s.os)

/-- `close(fd)` (`SYS_CLOSE = 57`). -/
def execClose (s : State) : State :=
  applySyscallResult s (AsmCore.execClose arm64Abi (arm64Args s) s.mem s.os)

end Arm64
