/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Arm64Abi
public import ProofLib.ABI.V2

/-!
# Shared AAPCS64 `CallConv` Table (`VerifiedLibraries.Mallocng.Proofs.CcTable`)

Immutable calling-convention descriptors (`ccId*`, `cc*`, `mallocngCallConvs`) shared by
`v4_mode = "synth"` generated certificates (`AllocMetaV4`, `LibcFreeV4`, `AllocSlotV4`,
`NontrivialFreeV4`) and `ShallowHelpers` (`Role::Proof`, `0 TCB`). Kept separate from
`ShallowHelpers` so edits to proof helpers never invalidate generated certificate shards.
-/

set_option autoImplicit false

namespace VerifiedLibraries.Mallocng.CcTable

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 ProofLib.V4 ProofLib.Arm64.V4

public section

@[expose] def ccId0_1 : CallConvId := 0
@[expose] def ccId1_1 : CallConvId := 1
@[expose] def ccId1_0 : CallConvId := 2
@[expose] def ccId2_1 : CallConvId := 3
@[expose] def ccId3_1 : CallConvId := 4
@[expose] def ccId4_1 : CallConvId := 5
@[expose] def ccId6_1 : CallConvId := 6
@[expose] def ccId2_2 : CallConvId := 7

@[expose] def cc0_1 : CallConv Arm64Loc := aapcs64CallConv 0 1 0 0 false
@[expose] def cc1_1 : CallConv Arm64Loc := aapcs64CallConv 1 1 0 0 false
@[expose] def cc1_0 : CallConv Arm64Loc := aapcs64CallConv 1 0 0 0 false
@[expose] def cc2_1 : CallConv Arm64Loc := aapcs64CallConv 2 1 0 0 false
@[expose] def cc3_1 : CallConv Arm64Loc := aapcs64CallConv 3 1 0 0 false
@[expose] def cc4_1 : CallConv Arm64Loc := aapcs64CallConv 4 1 0 0 false
@[expose] def cc6_1 : CallConv Arm64Loc := aapcs64CallConv 6 1 0 0 false
@[expose] def cc2_2 : CallConv Arm64Loc := aapcs64CallConv 2 2 0 0 false

/-- Shared V4 `CallConvTable` covering all `VerifiedLibraries/Mallocng` atoms and callees,
    including `(2, 2)` for `nontrivial_free`'s `(x0, x1)` struct return. -/
@[expose] def mallocngCallConvs : CallConvTable Arm64Loc where
  lookup
    | 0 => some cc0_1 | 1 => some cc1_1 | 2 => some cc1_0 | 3 => some cc2_1
    | 4 => some cc3_1 | 5 => some cc4_1 | 6 => some cc6_1 | 7 => some cc2_2
    | _ => none

theorem callConvToCallSig?_cc0_1 (sn : Nat) :
    callConvToCallSig? cc0_1 sn .sysv = some (CallSig.c 0 1 sn .sysv) := rfl
theorem callConvToCallSig?_cc1_1 (sn : Nat) :
    callConvToCallSig? cc1_1 sn .sysv = some (CallSig.c 1 1 sn .sysv) := rfl
theorem callConvToCallSig?_cc1_0 (sn : Nat) :
    callConvToCallSig? cc1_0 sn .sysv = some (CallSig.c 1 0 sn .sysv) := rfl
theorem callConvToCallSig?_cc2_1 (sn : Nat) :
    callConvToCallSig? cc2_1 sn .sysv = some (CallSig.c 2 1 sn .sysv) := rfl
theorem callConvToCallSig?_cc3_1 (sn : Nat) :
    callConvToCallSig? cc3_1 sn .sysv = some (CallSig.c 3 1 sn .sysv) := rfl
theorem callConvToCallSig?_cc4_1 (sn : Nat) :
    callConvToCallSig? cc4_1 sn .sysv = some (CallSig.c 4 1 sn .sysv) := rfl
theorem callConvToCallSig?_cc6_1 (sn : Nat) :
    callConvToCallSig? cc6_1 sn .sysv = some (CallSig.c 6 1 sn .sysv) := rfl
theorem callConvToCallSig?_cc2_2 (sn : Nat) :
    callConvToCallSig? cc2_2 sn .sysv = some (CallSig.c 2 2 sn .sysv) := rfl

end

end VerifiedLibraries.Mallocng.CcTable
