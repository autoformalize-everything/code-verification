/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Syscalls.Include.Errno
public import Arm64.Trusted.Linux.State

/-!
# Linux UAPI Error Numbers (`Arm64.Trusted.Syscalls.Include.Errno`)

Re-exports Linux errno constants from `AsmCore.Syscalls.Include.Errno` under `Arm64`.
-/

@[expose] public section

namespace Arm64
export AsmCore (
  EPERM ENOENT ESRCH ENXIO EBADF ENOMEM EEXIST ENOTDIR EISDIR
  EINVAL EMFILE ENOTTY EFBIG ESPIPE ENAMETOOLONG EFAULT_RET
)
end Arm64
