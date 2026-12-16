/-
Copyright 2026 Google LLC

All code is licensed under the Apache License, Version 2.0 (the "Apache 2.0"); you may not use this file except in compliance with the Apache 2.0 license. You may obtain a copy of the License at https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software distributed under the License is distributed on an "AS IS" BASIS, WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied. See the License for the specific language governing permissions and
limitations under the License.
-/

module

public import ProofLib.Core.ObjUnit
import ProofLib.BVCore

/-!
# Clang / LLVM KCFI Pre-Function Type-Hash Predicates (`ProofLib.Object.Kcfi`)

- **Layer / Role**: `ProofLib` untrusted object-linking helper (`Role::Proof`, `0` TCB).
- **Purpose & Key Exports**:
  - `KcfiTagAt fnAddr hash prefixBytes`: persistent ownership (`SepPersistent`) of the 4-byte
    little-endian KCFI type-hash word stored `prefixBytes` (default `4`) bytes before function
    entry `fnAddr` in read-execute (`Perm.rx`) memory.
  - `codeAtomLoaded_kcfiTag`: derives `|==> KcfiTagAt (pl.atomAddr atom.id + entryOff) hash`
    directly from `CodeAtomLoaded atom pl` using `codeAtomLoaded_word_noReloc` +
    `codeAt_to_ptsTo_discarded`, requiring zero TCB changes or ELF-specific assumptions.
  - `kcfiTagAt_eq_ptsTo_add_neg4`: rewrites `KcfiTagAt fnAddr hash` to
    `ptsTo (fnAddr + (-4#64)) .discarded (Arm64.leBytes32 hash)` for direct consumption by
    `LDUR w16, [xN, #-4]` (`wp_erased_load` / `sym_step`).
-/

set_option autoImplicit false

namespace AtomSep.ObjLink

open AtomSep

public section

/-- Persistent ownership of the 4-byte little-endian KCFI type-hash word stored `prefixBytes`
    bytes before function entry `fnAddr` (`4` under stock `-fsanitize=kcfi`; `4 + 4 * M` when
    combined with `-fpatchable-function-entry=N,M`). -/
@[expose] def KcfiTagAt (fnAddr : BitVec 64) (hash : BitVec 32) (prefixBytes : Nat := 4) :
    SepProp :=
  ptsTo (fnAddr - BitVec.ofNat 64 prefixBytes) .discarded (Arm64.leBytes32 hash)

instance instSepPersistentKcfiTagAt (fnAddr : BitVec 64) (hash : BitVec 32)
    (prefixBytes : Nat) : SepPersistent (KcfiTagAt fnAddr hash prefixBytes) := by
  unfold KcfiTagAt
  infer_instance

/-- Rewrite `KcfiTagAt fnAddr hash` (default `prefixBytes = 4`) to the `fnAddr + (-4#64)` form
    produced by lifting `LDUR w16, [xN, #-4]`. -/
theorem kcfiTagAt_eq_ptsTo_add_neg4 (fnAddr : BitVec 64) (hash : BitVec 32) :
    KcfiTagAt fnAddr hash =
      ptsTo (fnAddr + 0xfffffffffffffffc#64) .discarded (Arm64.leBytes32 hash) := by
  unfold KcfiTagAt
  have hAddr : fnAddr - BitVec.ofNat 64 4 = fnAddr + 0xfffffffffffffffc#64 := by bv_omega
  rw [hAddr]

/-- Rewrite `KcfiTagAt fnAddr hash prefixBytes` to `ptsTo (fnAddr + (-prefixBytes))`. -/
theorem kcfiTagAt_eq_ptsTo_add_neg (fnAddr : BitVec 64) (hash : BitVec 32) (prefixBytes : Nat) :
    KcfiTagAt fnAddr hash prefixBytes =
      ptsTo (fnAddr + (0#64 - BitVec.ofNat 64 prefixBytes)) .discarded (Arm64.leBytes32 hash) := by
  unfold KcfiTagAt
  have hAddr : fnAddr - BitVec.ofNat 64 prefixBytes =
      fnAddr + (0#64 - BitVec.ofNat 64 prefixBytes) := by bv_omega
  rw [hAddr]

/-- Derive persistent `KcfiTagAt` directly from `CodeAtomLoaded atom pl` via a `bupd` ghost step
    (`codeAt_to_ptsTo_discarded`), checking via `decide` that the 4-byte prefix word at
    `entryOff - prefixBytes` is in-bounds, 4-byte aligned, unrelocated, and equals `hash`. -/
theorem codeAtomLoaded_kcfiTag {atom : CodeAtom} {pl : LinkPlacement}
    {entryOff : Nat} {hash : BitVec 32} (prefixBytes : Nat := 4)
    (hge : prefixBytes ≤ entryOff := by decide)
    (hoff_align : (entryOff - prefixBytes) % 4 = 0 := by decide)
    (hoff_bound : (entryOff - prefixBytes) + 4 ≤ atom.bytes.length := by decide)
    (hnone : relocSiteAt atom.relocs (entryOff - prefixBytes) = none := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hhash : Arm64.word32OfBytesLE atom.bytes (entryOff - prefixBytes) = hash := by decide) :
    CodeAtomLoaded atom pl ⊢
      |==> KcfiTagAt (pl.atomAddr atom.id + BitVec.ofNat 64 entryOff) hash prefixBytes := by
  have hWord := codeAtomLoaded_word_noReloc (atom := atom) (pl := pl)
    (off := entryOff - prefixBytes) hoff_align hoff_bound hnone halign_atom
  have hAddr :
      (pl.atomAddr atom.id + BitVec.ofNat 64 entryOff) - BitVec.ofNat 64 prefixBytes =
        pl.atomAddr atom.id + BitVec.ofNat 64 (entryOff - prefixBytes) := by
    have h1 : BitVec.ofNat 64 entryOff =
        BitVec.ofNat 64 (entryOff - prefixBytes) + BitVec.ofNat 64 prefixBytes := by
      rw [← BitVec.ofNat_add, Nat.sub_add_cancel hge]
    rw [h1]
    bv_omega
  unfold KcfiTagAt
  rw [hAddr, ← hhash]
  refine Entails.trans hWord ?_
  refine pure_sepConj_elim_left fun _ => ?_
  exact codeAt_to_ptsTo_discarded _ _

/-- Derive `CodeAtomLoaded atom pl ⊢ |==> (CodeAtomLoaded atom pl ∗ KcfiTagAt ...)` while
    retaining `CodeAtomLoaded atom pl` (since `CodeAtomLoaded` is persistent). -/
theorem codeAtomLoaded_dup_kcfiTag {atom : CodeAtom} {pl : LinkPlacement}
    {entryOff : Nat} {hash : BitVec 32} (prefixBytes : Nat := 4)
    (hge : prefixBytes ≤ entryOff := by decide)
    (hoff_align : (entryOff - prefixBytes) % 4 = 0 := by decide)
    (hoff_bound : (entryOff - prefixBytes) + 4 ≤ atom.bytes.length := by decide)
    (hnone : relocSiteAt atom.relocs (entryOff - prefixBytes) = none := by decide)
    (halign_atom : Nat.max atom.align 4 % 4 = 0 := by decide)
    (hhash : Arm64.word32OfBytesLE atom.bytes (entryOff - prefixBytes) = hash := by decide) :
    CodeAtomLoaded atom pl ⊢
      |==> (CodeAtomLoaded atom pl ∗
        KcfiTagAt (pl.atomAddr atom.id + BitVec.ofNat 64 entryOff) hash prefixBytes) := by
  have hDup : CodeAtomLoaded atom pl ⊢ (CodeAtomLoaded atom pl ∗ CodeAtomLoaded atom pl) :=
    Entails.of_eq (pers_dup (CodeAtomLoaded atom pl))
  refine Entails.trans hDup ?_
  refine Entails.trans
    (sepConj_mono_right (CodeAtomLoaded atom pl)
      (codeAtomLoaded_kcfiTag (entryOff := entryOff) (hash := hash) prefixBytes
        hge hoff_align hoff_bound hnone halign_atom hhash)) ?_
  exact bupd_frame_l _ _

end -- public section

end AtomSep.ObjLink
