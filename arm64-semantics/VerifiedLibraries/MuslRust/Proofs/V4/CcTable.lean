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
# Shared AAPCS64 `CallConv` Table (`VerifiedLibraries.MuslRust.Proofs.V4.CcTable`)

Immutable calling-convention descriptors (`cc0_0`..`cc7_1`, `muslCcTable`) shared by
generated `arm64-decompile` certificates (`Generated/*Decomp.lean`, `Generated/*V4.lean`)
and `ShallowHelpers` (`Role::Proof`, `0 TCB`). Kept separate from `ShallowHelpers` so edits
to proof helpers never invalidate generated certificate builds.
-/

set_option autoImplicit false

namespace VerifiedLibraries.MuslRust.V4

open Arm64 Arm64.Process AtomSep AtomSep.ABI.V2 ProofLib.V4 ProofLib.Arm64.V4

public section

@[expose] def cc0_0 : CallConv Arm64Loc := aapcs64CallConv 0 0 0 0 false
@[expose] def cc0_1 : CallConv Arm64Loc := aapcs64CallConv 0 1 0 0 false
@[expose] def cc1_0 : CallConv Arm64Loc := aapcs64CallConv 1 0 0 0 false
@[expose] def cc1_1 : CallConv Arm64Loc := aapcs64CallConv 1 1 0 0 false
@[expose] def cc2_0 : CallConv Arm64Loc := aapcs64CallConv 2 0 0 0 false
@[expose] def cc2_1 : CallConv Arm64Loc := aapcs64CallConv 2 1 0 0 false
@[expose] def cc3_0 : CallConv Arm64Loc := aapcs64CallConv 3 0 0 0 false
@[expose] def cc3_1 : CallConv Arm64Loc := aapcs64CallConv 3 1 0 0 false
@[expose] def cc4_0 : CallConv Arm64Loc := aapcs64CallConv 4 0 0 0 false
@[expose] def cc4_1 : CallConv Arm64Loc := aapcs64CallConv 4 1 0 0 false
@[expose] def cc5_1 : CallConv Arm64Loc := aapcs64CallConv 5 1 0 0 false
@[expose] def cc6_1 : CallConv Arm64Loc := aapcs64CallConv 6 1 0 0 false
@[expose] def cc7_1 : CallConv Arm64Loc := aapcs64CallConv 7 1 0 0 false

@[expose] def muslCcTable : CallConvTable Arm64Loc where
  lookup
    | 0 => some cc0_0
    | 1 => some cc0_1
    | 2 => some cc1_0
    | 3 => some cc1_1
    | 4 => some cc2_0
    | 5 => some cc2_1
    | 6 => some cc3_0
    | 7 => some cc3_1
    | 8 => some cc4_0
    | 9 => some cc4_1
    | 10 => some cc5_1
    | 11 => some cc6_1
    | 12 => some cc7_1
    | _ => none

theorem callConvToCallSig?_cc0_0 (sn : Nat) :
    callConvToCallSig? cc0_0 sn .sysv = some (CallSig.c 0 0 sn .sysv) := rfl
theorem callConvToCallSig?_cc0_1 (sn : Nat) :
    callConvToCallSig? cc0_1 sn .sysv = some (CallSig.c 0 1 sn .sysv) := rfl
theorem callConvToCallSig?_cc1_0 (sn : Nat) :
    callConvToCallSig? cc1_0 sn .sysv = some (CallSig.c 1 0 sn .sysv) := rfl
theorem callConvToCallSig?_cc1_1 (sn : Nat) :
    callConvToCallSig? cc1_1 sn .sysv = some (CallSig.c 1 1 sn .sysv) := rfl
theorem callConvToCallSig?_cc2_0 (sn : Nat) :
    callConvToCallSig? cc2_0 sn .sysv = some (CallSig.c 2 0 sn .sysv) := rfl
theorem callConvToCallSig?_cc2_1 (sn : Nat) :
    callConvToCallSig? cc2_1 sn .sysv = some (CallSig.c 2 1 sn .sysv) := rfl
theorem callConvToCallSig?_cc3_0 (sn : Nat) :
    callConvToCallSig? cc3_0 sn .sysv = some (CallSig.c 3 0 sn .sysv) := rfl
theorem callConvToCallSig?_cc3_1 (sn : Nat) :
    callConvToCallSig? cc3_1 sn .sysv = some (CallSig.c 3 1 sn .sysv) := rfl
theorem callConvToCallSig?_cc4_0 (sn : Nat) :
    callConvToCallSig? cc4_0 sn .sysv = some (CallSig.c 4 0 sn .sysv) := rfl
theorem callConvToCallSig?_cc4_1 (sn : Nat) :
    callConvToCallSig? cc4_1 sn .sysv = some (CallSig.c 4 1 sn .sysv) := rfl
theorem callConvToCallSig?_cc5_1 (sn : Nat) :
    callConvToCallSig? cc5_1 sn .sysv = some (CallSig.c 5 1 sn .sysv) := rfl
theorem callConvToCallSig?_cc6_1 (sn : Nat) :
    callConvToCallSig? cc6_1 sn .sysv = some (CallSig.c 6 1 sn .sysv) := rfl
theorem callConvToCallSig?_cc7_1 (sn : Nat) :
    callConvToCallSig? cc7_1 sn .sysv = some (CallSig.c 7 1 sn .sysv) := rfl

end

end VerifiedLibraries.MuslRust.V4
