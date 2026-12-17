/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib
public import VerifiedLibraries.MuslRust.Proofs.Contracts
public import VerifiedLibraries.RustStd.Proofs.Pure.StdoutPure
public import VerifiedLibraries.RustStd.Proofs.Fmt.Memrchr
public import VerifiedLibraries.RustStd.Proofs.Io.UnixStdout
public import VerifiedLibraries.RustStd.Generated.RustStdAtoms

/-!
# `StdoutLock::write_all` Contract & Layout Helpers (`Io.StdoutLockBase`)

Defines the `RefCell<LineWriter<StdoutRaw>>` memory predicate (`stdoutRefCellWriter`),
the `<StdoutLock as Write>::write_all` contract (`stdoutLockWriteAllSpec`), and shared
alignment/offset lemmas used by `Io.StdoutLock`, `Io.StdoutBufBase`, and the V4 WP proofs.
-/

set_option autoImplicit false

@[expose] public section

namespace VerifiedLibraries.RustStd

open Arm64 Arm64.Process AtomSep AtomSep.ObjLink
open VerifiedLibraries.MuslRust

/-! ## `RefCell<LineWriter<StdoutRaw>>` Layout & `<StdoutLock as Write>::write_all` Spec -/

/-- Unborrowed `RefCell<LineWriter<StdoutRaw>>` inside `ReentrantLock` at `reentrantPtr`
    (`[+0x10] = 0#64` borrow count, `[+0x18..+0x31)` `LineWriter` fields, plus heap buffer). -/
def stdoutRefCellWriter (reentrantPtr cap bufPtr : BitVec 64)
    (bufBytes : List (BitVec 8)) : SepProp :=
  ptsToU64 (reentrantPtr + 0x10#64) .full 0#64 ∗
  bufWriterStdoutFields (reentrantPtr + 0x18#64) cap bufPtr bufBytes.length ∗
  bufWriterStdoutBuf cap bufPtr bufBytes

abbrev stdoutLockWriteAllSym : String :=
  "_RNvXsi_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_all"

abbrev memrchrSym : String := "_RNvNtNtCs2kXltWtc1W_4core5slice6memchr7memrchr"
abbrev flushBufSym : String :=
  "_RNvMs_NtNtNtCsiKaSbYLw9fL_3std2io8buffered9bufwriterINtB4_9BufWriterNtNtB8_5stdio9StdoutRawE9flush_bufBa_"
abbrev unixStdoutWriteAllSym : String :=
  "_RNvYNtNtNtNtCsiKaSbYLw9fL_3std3sys5stdio4unix6StdoutNtNtBa_2io5Write9write_allBa_"

/-- Contract for `<StdoutLock as Write>::write_all(lockPtr, strPtr, bs.length)`:
    updates `(outBytes, bufBytes)` according to `Pure.lineWriterStep outBytes bufBytes bs`
    and returns `x0 = 0#64` (`Ok(())`). -/
def stdoutLockWriteAllSpec (lockPtr : BitVec 64) (ldq : Dfrac)
    (reentrantPtr cap bufPtr strPtr : BitVec 64) (dq : Dfrac)
    (bs bufBytes outBytes : List (BitVec 8)) : AbiSpec where
  stackNeed := 208
  pre := fun rb =>
    ⌜rb.x0 = lockPtr ∧
      rb.x1 = strPtr ∧
      rb.x2 = BitVec.ofNat 64 bs.length ∧
      lockPtr.toNat % 8 = 0 ∧
      reentrantPtr.toNat % 8 = 0 ∧
      reentrantPtr.toNat + 56 ≤ 2 ^ 64 ∧
      bufPtr.toNat + cap.toNat ≤ 2 ^ 64 ∧
      strPtr.toNat + bs.length ≤ 2 ^ 64 ∧
      cap.toNat < syscallErrThreshold.toNat ∧
      bufBytes.length + bs.length < cap.toNat⌝ ∗
    ptsToU64 lockPtr ldq reentrantPtr ∗
    ptsTo strPtr dq bs ∗
    stdoutRefCellWriter reentrantPtr cap bufPtr bufBytes ∗
    stdoutStream outBytes
  post := fun _ rb' =>
    let res := Pure.lineWriterStep outBytes bufBytes bs
    ⌜rb'.x0 = 0#64⌝ ∗
    ptsToU64 lockPtr ldq reentrantPtr ∗
    ptsTo strPtr dq bs ∗
    stdoutRefCellWriter reentrantPtr cap bufPtr res.2 ∗
    stdoutStream res.1

#derive_abi_frames stdoutLockWriteAllSpec

abbrev lockWriteAllAtom :=
  rNvXsi_NtNtCsiKaSbYLw9fL_3std2io5stdioNtB5_10StdoutLockNtB7_5Write9write_allAtom

theorem stdout_reaches_pure_4th {onExit : ProcessOutcome → Prop} {pc : BitVec 64}
    {A B C R : SepProp} {φ : Prop} {post : BitVec 64 → SepProp}
    (hk : φ → Reaches onExit pc (A ∗ B ∗ C ∗ R) post) :
    Reaches onExit pc (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ R)) post := by
  have heq : (A ∗ B ∗ C ∗ (⌜φ⌝ ∗ R)) = (⌜φ⌝ ∗ (A ∗ B ∗ C ∗ R)) := by ac_rfl
  rw [heq]
  exact Reaches.pure_left hk

theorem stdout_rl_off_20 (r : BitVec 64) : r + 0x18#64 + 0x8#64 = r + 0x20#64 := by
  rw [BitVec.add_assoc]; rfl
theorem stdout_rl_off_28 (r : BitVec 64) : r + 0x18#64 + 0x10#64 = r + 0x28#64 := by
  rw [BitVec.add_assoc]; rfl
theorem stdout_rl_off_30 (r : BitVec 64) : r + 0x18#64 + 0x18#64 = r + 0x30#64 := by
  rw [BitVec.add_assoc]; rfl

theorem stdout_reentrant_align_bounds {r : BitVec 64}
    (halign : r.toNat % 8 = 0) (hbound : r.toNat + 56 ≤ 2 ^ 64) :
    (r + 0x10#64).toNat % 8 = 0 ∧
    (r + 0x18#64).toNat % 8 = 0 ∧
    (r + 0x20#64).toNat % 8 = 0 ∧
    (r + 0x28#64).toNat % 8 = 0 ∧
    (r + 0x18#64).toNat + 25 ≤ 2 ^ 64 := by
  have h10 : (r + 0x10#64).toNat = r.toNat + 16 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change r.toNat + 16 < 2 ^ 64; omega)]; rfl
  have h18 : (r + 0x18#64).toNat = r.toNat + 24 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change r.toNat + 24 < 2 ^ 64; omega)]; rfl
  have h20 : (r + 0x20#64).toNat = r.toNat + 32 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change r.toNat + 32 < 2 ^ 64; omega)]; rfl
  have h28 : (r + 0x28#64).toNat = r.toNat + 40 := by
    rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by change r.toNat + 40 < 2 ^ 64; omega)]; rfl
  omega

end VerifiedLibraries.RustStd

end
