/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process
public import ProofLib.Core.SyscallFsDefsCore

/-!
# AArch64-Specific VFS & `stat` Syscall Payload Helpers (`ProofLib.Core.SyscallFsDefs`)

- **Layer / Role**: Untrusted pure helper library (`ProofLib:Proof`, zero `Iris` imports).
- **Purpose**: Re-exports architecture-neutral VFS/vectored-I/O helpers from
  `ProofLib.Core.SyscallFsDefsCore` and adds AArch64 UAPI-specific helpers (`length_encodeLinuxStat`,
  `OPEN_AUX_MASK`).
-/

set_option autoImplicit false

public section

namespace AtomSep

open Arm64 Arm64.Process

@[simp] theorem length_encodeLinuxStat (e : FsEntry) :
    (encodeLinuxStat e).length = 128 := by
  cases e <;> simp [encodeLinuxStat, AsmCore.encodeGenericStat, leBytes64, leBytes32]

/-- Auxiliary non-mode `openat` flag bits (`O_CLOEXEC`, `O_LARGEFILE`, `O_NOCTTY`, `O_NONBLOCK`, `O_NOFOLLOW`). -/
@[expose] def OPEN_AUX_MASK : BitVec 32 :=
  openAuxMaskAbi arm64Abi

/-- Pure lookup verdict for `AT_FDCWD` read-only `openat` (`!O_CREAT`) on `entries` and NUL-free
    `pathBytes`: `.ok (some bs)` for an existing regular file, `.ok none` for an existing directory,
    `.errno err` for `ENAMETOOLONG` / `ENOENT` / `ENOTDIR`, and `.trap msg` for paths outside the
    working-directory tree (leading `'/'` or `".."` climbing above CWD). -/
@[expose] def openatRdonlyLookup (entries : FsPath → Option FsEntry) (pathBytes : List (BitVec 8)) :
    AsmCore.FsResolve (Option (List (BitVec 8))) :=
  if pathBytes.length ≥ PATH_MAX then .errno ENAMETOOLONG
  else
    let rawPath := cStringOfBytes pathBytes
    match AsmCore.resolveCwdPath AT_FDCWD_W32 rawPath with
    | .trap msg => .trap msg
    | .errno err => .errno err
    | .ok segs =>
      let fs : FsState := { entries := entries }
      match AsmCore.strictAncestorWalkErrno? fs rawPath with
      | some err => .errno err
      | none =>
        if ((AsmCore.splitSlash rawPath).filter (!·.isEmpty)).getLast?.any (·.length > NAME_MAX) then
          .errno ENAMETOOLONG
        else
          match fs.getEntry segs with
          | none => .errno ENOENT
          | some .dir => .ok none
          | some (.file bs) =>
            if AsmCore.trailingDir rawPath then .errno ENOTDIR
            else .ok (some bs)

end AtomSep
