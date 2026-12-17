/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Arm64.V4.Upper

/-!
# Immutable AAPCS64 Calling Convention Table (`VerifiedLibraries.CxxAbi`)

Separated from `ShallowHelpers.lean` so proof-helper edits never invalidate generated
ProofLib V4 certificate shards.
-/

set_option autoImplicit false

public section

namespace VerifiedLibraries.CxxAbi.V4

open AtomSep.ABI.V2
open ProofLib.V4 ProofLib.Arm64.V4

@[expose] def cc0_0 : CallConvId := 0
@[expose] def cc0_1 : CallConvId := 1
@[expose] def cc1_0 : CallConvId := 2
@[expose] def cc1_1 : CallConvId := 3
@[expose] def cc2_1 : CallConvId := 4

@[expose] def cxxAbiCcEntries : List (CallConvId × CallConv Arm64Loc) :=
  [ (cc0_0, aapcs64CallConv 0 0 0 0 false)
  , (cc0_1, aapcs64CallConv 0 1 0 0 false)
  , (cc1_0, aapcs64CallConv 1 0 0 0 false)
  , (cc1_1, aapcs64CallConv 1 1 0 0 false)
  , (cc2_1, aapcs64CallConv 2 1 0 0 false) ]

@[expose] def cxxAbiCcTable : CallConvTable Arm64Loc :=
  arm64CallConvTableOf cxxAbiCcEntries

@[simp] theorem callConvToCallSig?_aapcs64_c (nArgs nRets stackNeed : Nat)
    (hA : nArgs ≤ 2) (hR : nRets ≤ 1) :
    callConvToCallSig? (aapcs64CallConv nArgs nRets 0 0 false) stackNeed .sysv =
      some (CallSig.c nArgs nRets stackNeed .sysv) := by
  have h1 : nArgs = 0 ∨ nArgs = 1 ∨ nArgs = 2 := by omega
  have h2 : nRets = 0 ∨ nRets = 1 := by omega
  rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl <;> rfl

theorem aapcs64Preserved_subset_aapcs64CallConv (nArgs nRets : Nat) :
    ∀ l ∈ Arm64Loc.aapcs64Preserved, l ∈ (aapcs64CallConv nArgs nRets 0 0 false).preservedLocs :=
  fun _ hl => hl

end VerifiedLibraries.CxxAbi.V4

end
