/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.IPM.Arm64
public import ProofLib.Logic.Syscalls
public import ProofLib.Logic.SyscallsCore

/-!
# AArch64 `SyscallArch` Instance (`ProofLib.Logic.SyscallArchInst`)

- **Layer / Role**: Untrusted verification infrastructure (`ProofLib:Proof`, zero `Iris` imports).
- **Purpose**: Exposes the canonical `SyscallArch AtomSep.SepProp` instance separately from
  `ProofLib.Logic.Syscalls` so IPM syntax does not leak into non-IPM modules importing
  `ProofLib.Logic.Syscalls`.
-/

set_option autoImplicit false

public section

namespace AtomSep

open Arm64 Arm64.Process

/-- Canonical `SyscallArch` instance for AArch64 `AtomSep.SepProp`. -/
@[reducible] instance instSyscallArchAtomSep : SyscallArch SepProp where
  Cfg := ProcessOutcome → Prop
  Regs := MachineRegs
  reaches := Reaches
  codeAt := codeAt
  regsOwn := regsOwn
  syscallBytes := leBytes32 svc0InstrWord
  syscallInsnLen := 4#64
  afterRet := fun rb _ ret => { rb with x0 := ret }
  reaches_frame := fun {_ _ _ F _} h => Reaches.frame F h
  reaches_trans := Reaches.trans
  reaches_mono_pre := Reaches.mono_pre
  reaches_mono_post := Reaches.mono_post
  reaches_pure_left := Reaches.pure_left
  reaches_exists_left := Reaches.exists_left
  reaches_or_left := Reaches.or_left

end AtomSep
