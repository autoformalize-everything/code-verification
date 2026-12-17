/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import Arm64.Trusted.Process
public import ProofLib.Core.SyscallDefsCore

/-!
# AArch64-Specific Syscall Payload & TBI Helpers (`ProofLib.Core.SyscallDefs`)

- **Layer / Role**: Untrusted pure helper library (`ProofLib:Proof`, zero `Iris` imports).
- **Purpose**: Re-exports architecture-neutral syscall helpers from `ProofLib.Core.SyscallDefsCore`
  and adds AArch64 UAPI-specific definitions (`Arm64.SIGABRT_BIT`, `evalRtSigactionUpdate`,
  `ValidSigAltStackSet`, and `untaggedAddr` user-VA simplifications).
-/

set_option autoImplicit false

public section

namespace Arm64

/-- Compatibility alias for `Arm64.SIGABRT_MASK` (`sigmask(SIGABRT) = 1 << 5 = 0x20#64`). -/
abbrev SIGABRT_BIT : BitVec 64 := SIGABRT_MASK

end Arm64

namespace AtomSep

open Arm64

/-- Kernel `SigAction` recorded by `execRtSigaction` from a 32-byte `struct k_sigaction` buffer `actBs`. -/
@[expose] def evalRtSigactionUpdate (actBs : List (BitVec 8)) : SigAction :=
  evalRtSigactionUpdateAbi UAPI_SA_FLAGS actBs

/-- Validity of a non-null 24-byte `stack_t` update buffer `ussBs` against current `(sas, sp)`. -/
@[expose] def ValidSigAltStackSet (sas : SigAltStack) (sp : BitVec 64) (ussBs : List (BitVec 8)) : Prop :=
  ValidSigAltStackSetAbi MINSIGSTKSZ sas sp ussBs

/-! ## `untaggedAddr` Canonical User-VA Simplification -/

@[simp] theorem untaggedAddr_of_le_userVaLimit {x : BitVec 64}
    (h : x.toNat ≤ USER_VA_LIMIT) :
    untaggedAddr x = x := by
  have hlt56 : x.toNat < 2 ^ 56 :=
    Nat.lt_of_le_of_lt h (show USER_VA_LIMIT < 2 ^ 56 by decide)
  unfold untaggedAddr
  split
  · rfl
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_and]
    change x.toNat &&& (2 ^ 56 - 1) = x.toNat
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt56]

@[simp] theorem untaggedAddr_of_lt_userVaLimit {x : BitVec 64}
    (h : x.toNat < USER_VA_LIMIT) :
    untaggedAddr x = x :=
  untaggedAddr_of_le_userVaLimit (Nat.le_of_lt h)

end AtomSep
