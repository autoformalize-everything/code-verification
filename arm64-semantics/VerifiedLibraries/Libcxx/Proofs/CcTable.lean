/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper

/-!
# Immutable AAPCS64 Calling Convention Table (`VerifiedLibraries.Libcxx`)

Separated from `ShallowHelpers.lean` so proof-helper edits never invalidate generated
`v4_mode = "synth"` certificate shards (`Generated/StringCoreV4.lean`).
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.Libcxx

open AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4

@[expose] def lcxxCc0_0 : CallConv Arm64Loc := aapcs64CallConv 0 0 0 0 false
@[expose] def lcxxCc1_0 : CallConv Arm64Loc := aapcs64CallConv 1 0 0 0 false
@[expose] def lcxxCc1_1 : CallConv Arm64Loc := aapcs64CallConv 1 1 0 0 false
@[expose] def lcxxCc2_0 : CallConv Arm64Loc := aapcs64CallConv 2 0 0 0 false
@[expose] def lcxxCc2_1 : CallConv Arm64Loc := aapcs64CallConv 2 1 0 0 false
@[expose] def lcxxCc3_0 : CallConv Arm64Loc := aapcs64CallConv 3 0 0 0 false
@[expose] def lcxxCc3_1 : CallConv Arm64Loc := aapcs64CallConv 3 1 0 0 false
@[expose] def lcxxCc4_1 : CallConv Arm64Loc := aapcs64CallConv 4 1 0 0 false
@[expose] def lcxxCc8_0 : CallConv Arm64Loc := aapcs64CallConv 8 0 0 0 false

@[expose] def libcxxCcTable : CallConvTable Arm64Loc where
  lookup
    | 0 => some lcxxCc0_0
    | 1 => some lcxxCc1_0
    | 2 => some lcxxCc1_1
    | 3 => some lcxxCc2_0
    | 4 => some lcxxCc2_1
    | 5 => some lcxxCc3_0
    | 6 => some lcxxCc3_1
    | 7 => some lcxxCc4_1
    | 8 => some lcxxCc8_0
    | _ => none

@[simp] theorem callConvToCallSig?_lcxxCc0_0 (sn : Nat) :
    callConvToCallSig? lcxxCc0_0 sn .sysv = some (CallSig.c 0 0 sn .sysv) := rfl
@[simp] theorem callConvToCallSig?_lcxxCc1_0 (sn : Nat) :
    callConvToCallSig? lcxxCc1_0 sn .sysv = some (CallSig.c 1 0 sn .sysv) := rfl
@[simp] theorem callConvToCallSig?_lcxxCc1_1 (sn : Nat) :
    callConvToCallSig? lcxxCc1_1 sn .sysv = some (CallSig.c 1 1 sn .sysv) := rfl
@[simp] theorem callConvToCallSig?_lcxxCc2_0 (sn : Nat) :
    callConvToCallSig? lcxxCc2_0 sn .sysv = some (CallSig.c 2 0 sn .sysv) := rfl
@[simp] theorem callConvToCallSig?_lcxxCc2_1 (sn : Nat) :
    callConvToCallSig? lcxxCc2_1 sn .sysv = some (CallSig.c 2 1 sn .sysv) := rfl
@[simp] theorem callConvToCallSig?_lcxxCc3_0 (sn : Nat) :
    callConvToCallSig? lcxxCc3_0 sn .sysv = some (CallSig.c 3 0 sn .sysv) := rfl
@[simp] theorem callConvToCallSig?_lcxxCc3_1 (sn : Nat) :
    callConvToCallSig? lcxxCc3_1 sn .sysv = some (CallSig.c 3 1 sn .sysv) := rfl
@[simp] theorem callConvToCallSig?_lcxxCc4_1 (sn : Nat) :
    callConvToCallSig? lcxxCc4_1 sn .sysv = some (CallSig.c 4 1 sn .sysv) := rfl
@[simp] theorem callConvToCallSig?_lcxxCc8_0 (sn : Nat) :
    callConvToCallSig? lcxxCc8_0 sn .sysv = some (CallSig.c 8 0 sn .sysv) := rfl

end VerifiedLibraries.Libcxx

end
