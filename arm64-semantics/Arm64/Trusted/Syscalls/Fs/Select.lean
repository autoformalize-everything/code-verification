/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Syscalls.Fs.Select
public import Arm64.Trusted.Syscalls.Include.Uapi

/-!
# Standard-Descriptor `ppoll` Probe (`Arm64.Trusted.Syscalls.Fs.Select`)

Linux AArch64 syscall number (`SYS_PPOLL = 73`), re-exports of `POLLNVAL` and `ppoll` helpers,
and `State`-level adapter delegating to `AsmCore.Syscalls.Fs.Select`.
-/

@[expose] public section

namespace Arm64

/-- Linux AArch64 `__NR_ppoll` (`73`, `include/uapi/asm-generic/unistd.h`). -/
def SYS_PPOLL : BitVec 64 := 73#64

export AsmCore (
  POLLNVAL evalPpollEntries allPpollReventsWritable anyPpollReventsWritable
)

/-- `ppoll(ufds, nfds, tsp, sigmask, sigsetsize)` (`SYS_PPOLL = 73`). -/
def execPpoll (s : State) : State :=
  applySyscallResult s (AsmCore.execPpoll arm64Abi (arm64Args s) s.mem s.os)

namespace Syscall

/-- Single-entry dispatch table for `ppoll` (`73`). -/
def pollTable : List (BitVec 64 × SyscallRel) :=
  [(SYS_PPOLL, SvcRel.ofFn execPpoll)]

/-- Bundle permitting `ppoll` (`73`) for startup `POLLNVAL` probing on `fd ∈ {0, 1, 2}`
    (always reports `revents = 0` on open `.stdio`/`.localFile` fds; `POLLHUP`/`POLLERR` are not
    modeled). -/
def poll : SyscallRel := dispatch pollTable

end Syscall

end Arm64
