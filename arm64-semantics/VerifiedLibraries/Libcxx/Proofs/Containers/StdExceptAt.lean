/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Logic
public import ProofLib.Core.ObjUnit

import ProofLib.BV.Solve
import ProofLib.Sep.Tactics

set_option autoImplicit false

/-!
# LLVM `libc++` `<stdexcept>` Object & `__libcpp_refstring` Representations (`VerifiedLibraries.Libcxx.Proofs.Containers.StdExceptAt`)

- **Layer / Role**: Untrusted reusable C++ standard library proof infrastructure (`VerifiedLibraries:Proof`).
- **Target ABI**: LLVM `22.1.8` `libc++` on little-endian AArch64 (`stdexcept.cpp`).
- **Heap `__libcpp_refstring` Layout (`LibcppRefstringAt`)**:
  - `raw := msgPtr - 24#64` is a `bs.length + 25`-byte heap allocation (`block raw (bs.length + 25)`).
  - `[raw + 0..7] = bs.length` (`__len`), `[raw + 8..15] = bs.length` (`__cap`),
    `[raw + 16..19] = rc` (`0#32` = 1 owner, `k` = `k + 1` owners, i.e. `[msgPtr - 8]`),
    `[raw + 20..23]` = 4 alignment padding bytes (`ptsToUninit`),
    `[msgPtr .. msgPtr + bs.length]` = `bs ++ [0#8]`.
- **16-Byte Exception Object Layouts (`RuntimeErrorAt`, `LogicErrorAt`)**:
  - `[objPtr + 0..7] = pl.symAddr "_ZTVSt13runtime_error" + 16#64` (or `"_ZTVSt11logic_error" + 16#64`),
  - `[objPtr + 8..15] = msgPtr` (pointer to `__libcpp_refstring` NUL-terminated payload).
-/

public section

namespace VerifiedLibraries.Libcxx

open Arm64 AtomSep AtomSep.ObjLink

/-! ## 1. Internal Uninit-Merging Helper -/

private theorem ptsToU64_pair_to_uninit16 (addr w0 w1 : BitVec 64) :
    (ptsToU64 addr .full w0 ∗ ptsToU64 (addr + 8#64) .full w1) ⊢ |==> ptsToUninit addr 16 := by
  unfold ptsToU64
  refine Entails.trans
    (sepConj_mono (ptsTo_uninit_of_full addr _) (ptsTo_uninit_of_full (addr + 8#64) _)) ?_
  simp only [Arm64.leBytes64, List.length_cons, List.length_nil]
  refine Entails.trans (bupd_sepConj _ _) (bupd_mono ?_)
  rw [← ptsToUninit_add (by omega)]
  exact Entails.rfl

/-! ## 2. `__libcpp_refstring`, `std::runtime_error`, and `std::logic_error` Predicates -/

/-- Owning heap representation of LLVM `libc++`'s refcounted `__libcpp_refstring` backing
    `std::runtime_error` and `std::logic_error`:
    - `raw := msgPtr - 24#64` is a `bs.length + 25`-byte heap allocation (`block raw (bs.length + 25)`).
    - `[raw + 0..7] = bs.length`, `[raw + 8..15] = bs.length`, `[raw + 16..19] = rc` (`0#32` = 1 owner,
      `k` = `k + 1` owners), `[raw + 20..23]` = 4 padding bytes, `[msgPtr .. msgPtr + bs.length]` = `bs ++ [0#8]`. -/
@[expose] def LibcppRefstringAt (block : BitVec 64 → Nat → SepProp)
    (msgPtr : BitVec 64) (rc : BitVec 32) (bs : List (BitVec 8)) : SepProp :=
  ⌜msgPtr - 24#64 ≠ 0#64 ∧ (msgPtr - 24#64).toNat % 16 = 0 ∧ 0#8 ∉ bs ∧
    (msgPtr - 24#64).toNat + (bs.length + 25) ≤ USER_VA_LIMIT ∧
    (msgPtr - 24#64).toNat + (bs.length + 25) ≤ 2 ^ 64⌝ ∗
  ptsToU64 (msgPtr - 24#64) .full (BitVec.ofNat 64 bs.length) ∗
  ptsToU64 (msgPtr - 24#64 + 8#64) .full (BitVec.ofNat 64 bs.length) ∗
  ptsToU32 (msgPtr - 24#64 + 16#64) .full rc ∗
  ptsToUninit (msgPtr - 24#64 + 20#64) 4 ∗
  ptsTo msgPtr .full (bs ++ [0#8]) ∗
  block (msgPtr - 24#64) (bs.length + 25)

/-- Owning 16-byte `std::runtime_error` object layout at `objPtr`:
    - `[objPtr + 0..7] = pl.symAddr "_ZTVSt13runtime_error" + 16#64` (vptr)
    - `[objPtr + 8..15] = msgPtr` (pointer to `__libcpp_refstring` payload `raw + 24`). -/
@[expose] def RuntimeErrorAt (pl : LinkPlacement) (objPtr msgPtr : BitVec 64) : SepProp :=
  ptsToU64 objPtr .full (pl.symAddr "_ZTVSt13runtime_error" + 16#64) ∗
  ptsToU64 (objPtr + 8#64) .full msgPtr

/-- Owning 16-byte `std::logic_error` object layout at `objPtr`:
    - `[objPtr + 0..7] = pl.symAddr "_ZTVSt11logic_error" + 16#64` (vptr)
    - `[objPtr + 8..15] = msgPtr` (pointer to `__libcpp_refstring` payload `raw + 24`). -/
@[expose] def LogicErrorAt (pl : LinkPlacement) (objPtr msgPtr : BitVec 64) : SepProp :=
  ptsToU64 objPtr .full (pl.symAddr "_ZTVSt11logic_error" + 16#64) ∗
  ptsToU64 (objPtr + 8#64) .full msgPtr

/-! ## 3. Typeclass Instances & Conversion Lemmas -/

instance sepNoStop_libcppRefstringAt (block : BitVec 64 → Nat → SepProp)
    [∀ p n, SepNoStop (block p n)]
    (msgPtr : BitVec 64) (rc : BitVec 32) (bs : List (BitVec 8)) :
    SepNoStop (LibcppRefstringAt block msgPtr rc bs) := by
  unfold LibcppRefstringAt; infer_instance

instance sepNoStop_runtimeErrorAt (pl : LinkPlacement) (objPtr msgPtr : BitVec 64) :
    SepNoStop (RuntimeErrorAt pl objPtr msgPtr) := by
  unfold RuntimeErrorAt; infer_instance

instance sepNoStop_logicErrorAt (pl : LinkPlacement) (objPtr msgPtr : BitVec 64) :
    SepNoStop (LogicErrorAt pl objPtr msgPtr) := by
  unfold LogicErrorAt; infer_instance

/-- The `__libcpp_refstring` refcount slot `msgPtr - 24 + 16` equals `msgPtr + (-8)`. -/
theorem libcppRefstring_rc_addr (msgPtr : BitVec 64) :
    msgPtr - 24#64 + 16#64 = msgPtr + 0xfffffffffffffff8#64 := by
  bv_omega

/-- Convert a 16-byte `RuntimeErrorAt` object slot back into `ptsToUninit objPtr 16`. -/
theorem runtimeErrorAt_to_uninit16 (pl : LinkPlacement) (objPtr msgPtr : BitVec 64) :
    RuntimeErrorAt pl objPtr msgPtr ⊢ |==> ptsToUninit objPtr 16 :=
  ptsToU64_pair_to_uninit16 objPtr (pl.symAddr "_ZTVSt13runtime_error" + 16#64) msgPtr

/-- Convert a 16-byte `LogicErrorAt` object slot back into `ptsToUninit objPtr 16`. -/
theorem logicErrorAt_to_uninit16 (pl : LinkPlacement) (objPtr msgPtr : BitVec 64) :
    LogicErrorAt pl objPtr msgPtr ⊢ |==> ptsToUninit objPtr 16 :=
  ptsToU64_pair_to_uninit16 objPtr (pl.symAddr "_ZTVSt11logic_error" + 16#64) msgPtr

end VerifiedLibraries.Libcxx

end
