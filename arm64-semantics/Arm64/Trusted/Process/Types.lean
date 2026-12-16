/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import AsmCore.Process.Types
public import Arm64.Trusted.Linux.Program
public import Arm64.Trusted.Pure.Align
public import Arm64.Trusted.Pure.Bytes

/-!
# ELF Process Types (`Arm64.Trusted.Process.Types`)

- **Layer / Role**: `Arm64` Trusted Computing Base (`Role::Spec`, definitions only, 0 theorems).
- **Purpose & Key Exports**: Re-exports shared ELF64 process types from `AsmCore.Process.Types`
  (`Snapshot.Region`, `Snapshot.cellAt`, `Snapshot.loadCellAt`, `AuxvTag`, `AuxvConfig`,
  `ProcessInit`, `ProcessInputs`, `ElfImage`, `ProcessOutcome`) under `Arm64` / `Arm64.Process`,
  and provides AArch64 `State`-level `ProcessOutcome` projections (`ofState`, `ofSignal`,
  `ofTerminated?`).
-/

@[expose] public section

namespace Arm64.Snapshot
export AsmCore.Snapshot (Region cellAt loadCellAt)
end Arm64.Snapshot

namespace Arm64.Process

export AsmCore.Process (
  AuxvConfig defaultStackTop defaultStackSize StackInfoLayout SveVl
  ProcessInit ProcessInputs ElfImage ProcessOutcome
)
export AsmCore (StdioKind TtyWinsize TtyTermios defaultTermiosCc)

namespace AuxvTag
export AsmCore.Process.AuxvTag (
  null phdr phent phnum pagesz base flags entry
  uid euid gid egid platform hwcap clktck secure random hwcap2 execfn
)
end AuxvTag

namespace SveVl
export AsmCore.Process.SveVl (toVlLen bits bytes)
end SveVl

namespace ProcessInputs
export AsmCore.Process.ProcessInputs (
  auxv stackTop stackSize stackLayout physMemAvail rlimits exclFails sveVl ofStrings
)
end ProcessInputs

namespace ProcessOutcome

export AsmCore.Process.ProcessOutcome (
  traceStreamBytes ofOsState ofOsSignal ofStatusOs? fileBytes?
)

/-- Project the observable `ProcessOutcome` from a terminated `.Exited code` state `sf`. -/
def ofState (code : BitVec 64) (sf : State) : ProcessOutcome :=
  { exitCode := code
    signal   := none
    stdout   := traceStreamBytes .stdout sf.trace
    stderr   := traceStreamBytes .stderr sf.trace
    fs       := sf.fs }

/-- Project the observable `ProcessOutcome` from a signal-terminated `.Signaled sig` state `sf`,
    reporting shell status `128 + sig.toNat` and `signal := some sig.toNat`. -/
def ofSignal (sig : BitVec 7) (sf : State) : ProcessOutcome :=
  { exitCode := BitVec.ofNat 64 (128 + sig.toNat)
    signal   := some sig.toNat
    stdout   := traceStreamBytes .stdout sf.trace
    stderr   := traceStreamBytes .stderr sf.trace
    fs       := sf.fs }

/-- Extract `some ProcessOutcome` if `sf` has terminated via `.Exited` or `.Signaled`, or `none`
    otherwise. -/
def ofTerminated? (sf : State) : Option ProcessOutcome :=
  match sf.status with
  | .Exited code  => some (ofState code sf)
  | .Signaled sig => some (ofSignal sig sf)
  | _             => none

end ProcessOutcome

end Arm64.Process
